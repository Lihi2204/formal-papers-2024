module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13914.MartingaleDifferences

import PaperLib.Probability.Martingale.Transform.Isometry

/-!
# Predictable Quadratic Variation and Concentration of Triangle-Matching Size

This module completes the Section 6 martingale-concentration argument of `arXiv:2405.13914v1` and
establishes the `n^{3/2} q^{3/2}` concentration of the maximum triangle-matching size `s(G(n, q))`
when `n⁻¹ log n ≪ q ≪ n^{-2/3}`:

1. **Freedman's martingale inequality (two-sided counterexample and repaired prefactor)**:
   a Rademacher counterexample `freedman_unscaled_two_sided_counterexample` showing that the
   un-doubled two-sided tail bound fails at `n = 1, r = 1, t = 1, σ² = 2`, together with the sharp
   repaired two-sided inequality `measureReal_abs_martingale_sub_ge_le` with prefactor `2`.
2. **Backwards-degree tail bounds (`\mathcal{N}_j`)**:
   exact `Bin((v : ℕ), q)` backwards-degree law, multiplicative Chernoff single-vertex and prefix
   union bounds, and superpolynomial decay `isSuperpolyDecay_not_isBackwardsRegular` and
   `isSuperpolyDecay_exists_not_isBackwardsRegular` when `n⁻¹ log n ≪ q`.
3. **Predictable quadratic variation bound**:
   non-asymptotic conditional step-variance inequality
   `integral_sq_vertexExposureMartingale_sub_splicePrefix_le` and superpolynomial tail decay
   `isSuperpolyDecay_predictableQuadVariation_ge` for `ℙ(V_n ≥ 4 n³ q³)`.
4. **Concentration of `s(G(n, q))` and intended-domain witness**:
   `concentration_maxTriangleMatchingSize` (`|s(G(n, q)) - 𝔼[s(G(n, q))]| = O_p(n^{3/2} q^{3/2})`)
   and its instantiation `concentration_maxTriangleMatchingSize_witnessProb` on `witnessProb`.

## Main declarations

- `Papers.«arxiv-2405.13914».freedman_unscaled_two_sided_counterexample`,
  `Papers.«arxiv-2405.13914».measureReal_abs_martingale_sub_ge_le`
- `Papers.«arxiv-2405.13914».hasLaw_card_backwardsNeighbors_binomialRandom`,
  `Papers.«arxiv-2405.13914».measureReal_card_backwardsNeighbors_gt_le_exp`,
  `Papers.«arxiv-2405.13914».isSuperpolyDecay_not_isBackwardsRegular`,
  `Papers.«arxiv-2405.13914».isSuperpolyDecay_exists_not_isBackwardsRegular`
- `Papers.«arxiv-2405.13914».integral_sq_vertexExposureMartingale_sub_splicePrefix_le`,
  `Papers.«arxiv-2405.13914».isSuperpolyDecay_predictableQuadVariation_ge`
- `Papers.«arxiv-2405.13914».concentration_maxTriangleMatchingSize`,
  `Papers.«arxiv-2405.13914».concentration_maxTriangleMatchingSize_witnessProb`

## Source correspondence

- Section 6 (Lemma 6.1 `\label{Freedman}`, `\label{VVV}`, `\label{PPP}`):
  `freedman_unscaled_two_sided_counterexample`, `measureReal_abs_martingale_sub_ge_le`.
- Section 6 (Observation 6.4 `\label{obs:degrees:ok}`):
  `hasLaw_card_backwardsNeighbors_binomialRandom`,
  `measureReal_card_backwardsNeighbors_gt_le_exp`,
  `measureReal_not_isBackwardsRegular_splicePrefix_le_exp`,
  `isSuperpolyDecay_not_isBackwardsRegular`, `isSuperpolyDecay_exists_not_isBackwardsRegular`.
- Section 6 (Lemma 6.3 `\label{lem:V_n}`):
  `integral_sq_vertexExposureMartingale_sub_splicePrefix_le`,
  `isSuperpolyDecay_predictableQuadVariation_ge`.
- Section 2 & Section 6 (Theorem 2.2 `\label{main1'}`):
  `concentration_maxTriangleMatchingSize`, `concentration_maxTriangleMatchingSize_witnessProb`.

## Formalization notes

- In `arXiv:2405.13914v1`, Section 6, Lemma 6.1 (`\label{Freedman}`, display `\eqref{PPP}`), the
  two-sided tail bound `ℙ(|X_n - X_0| ≥ t) ≤ exp(-t² / (2σ² + r t)) + ℙ(V_n ≥ σ²)` omits the
  standard factor of `2` in front of the exponential term when passing from the one-sided Freedman
  inequality to `|X_n - X_0| ≥ t`: for a one-step symmetric Rademacher martingale (`X_0 = 0`,
  `X_1 ∈ {-1, 1}` with probability `1 / 2` each, `r = 1`, `V_1 = 1`) at `t = 1` and `σ² = 2`, the
  left-hand side equals `1` whereas `exp(-1 / 5) + 0 < 1`
  (`freedman_unscaled_two_sided_counterexample`). Restoring the factor `2` yields
  `measureReal_abs_martingale_sub_ge_le`, and adjusting the constant `c(ε)` accordingly leaves the
  statement of Theorem 2.2 (`concentration_maxTriangleMatchingSize`) unchanged.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Freedman's inequality: two-sided Rademacher counterexample and repaired bound -/

/-- Counterexample showing that the un-doubled two-sided Freedman display
`ℙ(|X_n - X_0| ≥ t) ≤ exp(-t² / (2σ² + r t)) + ℙ(V_n ≥ σ²)` fails at `n = 1`, `r = 1`, `t = 1`,
and `σ² = 2` on the symmetric fair-coin walk over `Bool`. -/
theorem freedman_unscaled_two_sided_counterexample :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Martingale X ℱ μ ∧
      (∀ ω, |X 1 ω - X 0 ω| ≤ 1) ∧
      (∀ ω, predictableQuadVariation X ℱ μ 1 ω = 1) ∧
      Real.exp (-(1 : ℝ) ^ 2 / (2 * 2 + 1 * 1)) +
        μ.real {ω | 2 ≤ predictableQuadVariation X ℱ μ 1 ω} <
        μ.real {ω | 1 ≤ |X 1 ω - X 0 ω|} := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have hV1 : ∀ b, predictableQuadVariation fairCoinWalk fairCoinFiltration μ 1 b = 1 := fun b ↦ by
    rw [predictableQuadVariation_succ, predictableQuadVariation_zero, zero_add]
    have hsq : (fun ω' : Bool ↦ ‖fairCoinWalk 1 ω' - fairCoinWalk 0 ω'‖ ^ 2) =
        fun _ ↦ (1 : ℝ) := by ext ω'; cases ω' <;> simp
    rw [hsq, condExp_const (fairCoinFiltration.le 0) (1 : ℝ)]
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, inferInstance, martingale_fairCoinWalk,
    fun b ↦ by cases b <;> simp, hV1, ?_⟩
  have hemp : {ω : Bool | 2 ≤ predictableQuadVariation fairCoinWalk fairCoinFiltration μ 1 ω} =
      ∅ := by ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, hV1 b]; norm_num
  have huniv : {ω : Bool | 1 ≤ |fairCoinWalk 1 ω - fairCoinWalk 0 ω|} = Set.univ := by
    ext b; cases b <;> simp
  rw [hemp, measureReal_empty, add_zero, huniv, probReal_univ]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- **Two-sided finite-horizon Freedman inequality**: for any discrete-time martingale `X` on a
probability space with increments bounded almost surely by `r > 0` up to horizon `n`, and any
`t > 0`, `σ_sq > 0`,
`μ.real {ω | t ≤ |X n ω - X 0 ω|} ≤ 2 * exp (-t² / (2 * σ_sq + r * t)) + μ.real {ω | σ_sq ≤ V_n}`.
-/
theorem measureReal_abs_martingale_sub_ge_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hbdd : ∀ k < n, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ r)
    {t σ_sq : ℝ} (ht : 0 < t) (hσ : 0 < σ_sq) :
    μ.real {ω | t ≤ |X n ω - X 0 ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * σ_sq + r * t)) +
        μ.real {ω | σ_sq ≤ predictableQuadVariation X ℱ μ n ω} := by
  let τ : Ω → WithTop ℕ := fun _ ↦ (n : WithTop ℕ)
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_const ℱ n
  let M : ℕ → Ω → ℝ := martingaleTransform (stoppingIndicator τ) X
  have hM_mg : Martingale M ℱ μ :=
    hX.martingaleTransform_of_bdd (R := fun _ ↦ 1) hτ.stronglyMeasurable_stoppingIndicator_succ
      fun k ↦ ae_of_all _ fun ω ↦ by
        simpa only [Real.norm_eq_abs] using norm_stoppingIndicator_le_one τ (k + 1) ω
  have hM0 : M 0 =ᵐ[μ] 0 := ae_of_all _ fun ω ↦ martingaleTransform_zero (stoppingIndicator τ) X ω
  have hM_step_lt : ∀ {k : ℕ}, k < n → ∀ ω, M (k + 1) ω - M k ω = X (k + 1) ω - X k ω := by
    intro k hk ω
    have hlt : (k : WithTop ℕ) < τ ω := WithTop.coe_lt_coe.mpr hk
    simp [M, martingaleTransform_succ, stoppingIndicator_succ, hlt]
  have hM_bdd : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ r := fun k ↦ by
    by_cases hk : k < n
    · filter_upwards [hbdd k hk] with ω hω
      rwa [hM_step_lt hk ω]
    · refine ae_of_all _ fun ω ↦ ?_
      have hnlt : ¬ ((k : WithTop ℕ) < τ ω) := by simp [τ, hk]
      simp [M, martingaleTransform_succ, stoppingIndicator_succ, hnlt, hr.le]
  have hMn : ∀ ω, M n ω = X n ω - X 0 ω := fun ω ↦ by
    have hst := stoppedProcess_eq_add_martingaleTransform X τ n ω
    rw [stoppedProcess_eq_of_le (u := X) (i := n) (le_rfl : (n : WithTop ℕ) ≤ τ ω)] at hst
    dsimp only [M]
    linarith
  have hVn : ∀ ω, predictableQuadVariation M ℱ μ n ω = predictableQuadVariation X ℱ μ n ω := by
    intro ω
    rw [predictableQuadVariation_def, predictableQuadVariation_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hfn : (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) =
        fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 := by
      ext ω'; rw [hM_step_lt (Finset.mem_range.mp hk) ω']
    rw [hfn]
  have hsub : {ω | t ≤ |X n ω - X 0 ω|} ⊆
      {ω | ∃ m : ℕ, t ≤ |M m ω| ∧ predictableQuadVariation M ℱ μ m ω ≤ σ_sq} ∪
        {ω | σ_sq ≤ predictableQuadVariation X ℱ μ n ω} := by
    intro ω hω
    by_cases hle : predictableQuadVariation X ℱ μ n ω ≤ σ_sq
    · exact Or.inl ⟨n, by rwa [hMn ω], by rwa [hVn ω]⟩
    · exact Or.inr (le_of_not_ge hle)
  have hfreed := hM_mg.measureReal_exists_abs_ge_and_predictableQuadVariation_le hM0 hr.le hM_bdd
    ht.le hσ
  have hexp_le : Real.exp (-t ^ 2 / (2 * (σ_sq + r * t / 3))) ≤
      Real.exp (-t ^ 2 / (2 * σ_sq + r * t)) := by
    refine Real.exp_le_exp.mpr ?_
    have hden1 : 0 < 2 * (σ_sq + r * t / 3) := by positivity
    have hden_le : 2 * (σ_sq + r * t / 3) ≤ 2 * σ_sq + r * t := by nlinarith
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg t) hden1 hden_le
    simpa only [neg_div] using neg_le_neg hdiv
  calc
    μ.real {ω | t ≤ |X n ω - X 0 ω|}
      ≤ μ.real ({ω | ∃ m : ℕ, t ≤ |M m ω| ∧ predictableQuadVariation M ℱ μ m ω ≤ σ_sq} ∪
          {ω | σ_sq ≤ predictableQuadVariation X ℱ μ n ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ m : ℕ, t ≤ |M m ω| ∧ predictableQuadVariation M ℱ μ m ω ≤ σ_sq} +
          μ.real {ω | σ_sq ≤ predictableQuadVariation X ℱ μ n ω} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (σ_sq + r * t / 3))) +
          μ.real {ω | σ_sq ≤ predictableQuadVariation X ℱ μ n ω} := by linarith
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * σ_sq + r * t)) +
          μ.real {ω | σ_sq ≤ predictableQuadVariation X ℱ μ n ω} := by linarith

/-! ### 2. Backwards-degree Chernoff and superpolynomial tail bounds -/

/-- Under `G(Fin n, q)`, the number of backwards neighbors `#(backwardsNeighbors G v)` of `v` has
exact binomial law `Bin((v : ℕ), q)`. -/
theorem hasLaw_card_backwardsNeighbors_binomialRandom {n : ℕ} (v : Fin n) (q : unitInterval) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ #(backwardsNeighbors G v)) Bin((v : ℕ), q)
      G(Fin n, q) := by
  classical
  let W := {u : Fin n // (u : ℕ) < (v : ℕ) + 1}
  let vW : W := ⟨v, Nat.lt_succ_self (v : ℕ)⟩
  have hcardW : Fintype.card W - 1 = (v : ℕ) := by
    have heqv : W ≃ Fin ((v : ℕ) + 1) :=
      { toFun := fun u ↦ ⟨(u.1 : ℕ), u.2⟩
        invFun := fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 v.isLt⟩, k.2⟩
        left_inv := fun u ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun k ↦ Fin.ext rfl }
    rw [Fintype.card_congr heqv, Fintype.card_fin, Nat.add_sub_cancel]
  have hlawW₀ := hasLaw_degree_binomialRandom vW q
  rw [hcardW] at hlawW₀
  have hlaw_pref : HasLaw (SimpleGraph.comap (Subtype.val : W → Fin n)) G(W, q) G(Fin n, q) :=
    ⟨(measurable_comap _).aemeasurable, map_comap_binomialRandom Subtype.val_injective q⟩
  have hcomp := hlawW₀.comp hlaw_pref
  refine hcomp.congr (Eventually.of_forall fun G ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun (u : W) _ ↦ u.1)
    (fun (u : W) hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun (u : Fin n) hu ↦ ?_)).symm
  · have hadj : G.Adj v u.1 :=
      ((SimpleGraph.comap Subtype.val G).mem_neighborFinset vW u).mp hu
    have hne : (u.1 : ℕ) ≠ (v : ℕ) := fun h ↦ G.ne_of_adj hadj (Fin.ext h.symm)
    exact mem_backwardsNeighbors.mpr ⟨by have := u.2; omega, hadj.symm⟩
  · obtain ⟨hlt, hadj⟩ := mem_backwardsNeighbors.mp hu
    exact ⟨⟨u, by omega⟩,
      ((SimpleGraph.comap Subtype.val G).mem_neighborFinset vW ⟨u, by omega⟩).mpr hadj.symm, rfl⟩

/-- Single-vertex multiplicative Chernoff bound for backwards neighbors: for every `v : Fin n` and
every `q : unitInterval`,
`(G(Fin n, q)).real {G | 3 * q * n < #(backwardsNeighbors G v)} ≤ exp (- q * n)`. -/
theorem measureReal_card_backwardsNeighbors_gt_le_exp {n : ℕ} (v : Fin n) (q : unitInterval) :
    (G(Fin n, q)).real
      {G : SimpleGraph (Fin n) | 3 * (q : ℝ) * (n : ℝ) < (#(backwardsNeighbors G v) : ℝ)} ≤
      Real.exp (-(q : ℝ) * (n : ℝ)) := by
  rcases (unitInterval.nonneg q).eq_or_lt with hq0 | hq_pos
  · have hq_eq : q = 0 := Subtype.ext hq0.symm
    subst hq_eq
    have hemp : {G : SimpleGraph (Fin n) |
        3 * ((0 : unitInterval) : ℝ) * (n : ℝ) < (#(backwardsNeighbors G v) : ℝ)} =
        {G : SimpleGraph (Fin n) | 0 < (#(backwardsNeighbors G v) : ℝ)} := by
      ext G; simp
    rw [hemp, binomialRandom_zero, measureReal_def,
      Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
    simp
  · rcases Nat.eq_zero_or_pos (v : ℕ) with hv0 | hv_pos
    · have hemp : {G : SimpleGraph (Fin n) |
          3 * (q : ℝ) * (n : ℝ) < (#(backwardsNeighbors G v) : ℝ)} = ∅ := by
        ext G
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hbn : backwardsNeighbors G v = ∅ := by ext u; simp [hv0]
        rw [hbn, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) hq_pos.le) (Nat.cast_nonneg n)
      rw [hemp, measureReal_empty]
      exact (Real.exp_pos _).le
    · set m : ℝ := ((v : ℕ) : ℝ)
      have hm_pos : 0 < m := Nat.cast_pos.mpr hv_pos
      have hm_le : m ≤ (n : ℝ) := Nat.cast_le.mpr v.isLt.le
      set δ : ℝ := 3 * (n : ℝ) / m - 1
      have hδ2 : 2 ≤ δ := by
        dsimp only [δ]; rw [le_sub_iff_add_le, le_div_iff₀ hm_pos]; linarith
      have hδ0 : 0 ≤ δ := by linarith
      have hthresh : (1 + δ) * ((q : ℝ) * m) = 3 * (q : ℝ) * (n : ℝ) := by
        dsimp only [δ]; field_simp [hm_pos.ne']; ring
      have hsub : {G : SimpleGraph (Fin n) |
            3 * (q : ℝ) * (n : ℝ) < (#(backwardsNeighbors G v) : ℝ)} ⊆
          {G : SimpleGraph (Fin n) |
            (1 + δ) * ((q : ℝ) * m) ≤ (#(backwardsNeighbors G v) : ℝ)} := by
        intro G hG; rw [Set.mem_ofPred_eq, hthresh]; exact hG.le
      have hchern := measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial
        (hasLaw_card_backwardsNeighbors_binomialRandom v q) hδ0
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hchern.trans ?_)
      refine Real.exp_le_exp.mpr ?_
      have hden_pos : 0 < 2 + 2 * δ / 3 := by positivity
      have hden_le : 2 + 2 * δ / 3 ≤ 2 * δ := by linarith
      have hqm_δ : 2 * (q : ℝ) * (n : ℝ) ≤ (q : ℝ) * m * δ := by
        have h1 : (q : ℝ) * m * δ = (q : ℝ) * (3 * (n : ℝ) - m) := by
          dsimp only [δ]; field_simp [hm_pos.ne']
        rw [h1]; nlinarith
      have hdiv : (q : ℝ) * (n : ℝ) ≤ ((q : ℝ) * m) * δ ^ 2 / (2 + 2 * δ / 3) := by
        rw [le_div_iff₀ hden_pos]
        calc
          (q : ℝ) * (n : ℝ) * (2 + 2 * δ / 3)
            ≤ (q : ℝ) * (n : ℝ) * (2 * δ) :=
              mul_le_mul_of_nonneg_left hden_le (mul_nonneg hq_pos.le (Nat.cast_nonneg n))
          _ = (2 * (q : ℝ) * (n : ℝ)) * δ := by ring
          _ ≤ ((q : ℝ) * m * δ) * δ := mul_le_mul_of_nonneg_right hqm_δ hδ0
          _ = ((q : ℝ) * m) * δ ^ 2 := by ring
      calc
        -((q : ℝ) * ((v : ℕ) : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3)
          = -(((q : ℝ) * m) * δ ^ 2 / (2 + 2 * δ / 3)) := by dsimp only [m]; ring
        _ ≤ -((q : ℝ) * (n : ℝ)) := neg_le_neg hdiv
        _ = -(q : ℝ) * (n : ℝ) := by ring

/-- Conditional step failure of `IsBackwardsRegular i q` given `IsBackwardsRegular (i - 1) q F`:
`(G(Fin n, q)).real {H | ¬ IsBackwardsRegular i q (splicePrefix (i - 1) F H)} ≤ exp (- q * n)`. -/
theorem measureReal_not_isBackwardsRegular_splicePrefix_le_exp {n i : ℕ} (hi : 1 ≤ i ∧ i ≤ n)
    {q : unitInterval} {F : SimpleGraph (Fin n)} (hF : IsBackwardsRegular (i - 1) q F) :
    (G(Fin n, q)).real
      {H : SimpleGraph (Fin n) | ¬ IsBackwardsRegular i q (splicePrefix (i - 1) F H)} ≤
      Real.exp (-(q : ℝ) * (n : ℝ)) := by
  let v₀ : Fin n := ⟨i - 1, by omega⟩
  have hsub : {H : SimpleGraph (Fin n) | ¬ IsBackwardsRegular i q (splicePrefix (i - 1) F H)} ⊆
      {H : SimpleGraph (Fin n) | 3 * (q : ℝ) * (n : ℝ) < (#(backwardsNeighbors H v₀) : ℝ)} := by
    intro H hH
    rw [Set.mem_ofPred_eq, isBackwardsRegular_def, not_forall] at hH
    obtain ⟨v, hv⟩ := hH
    rw [not_imp, not_le] at hv
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hv.1) with hlt | heq
    · rw [backwardsNeighbors_splicePrefix_of_lt hlt] at hv
      exact False.elim (((isBackwardsRegular_def (i - 1) q F).mp hF v hlt).not_gt hv.2)
    · have hv_eq : v = v₀ := Fin.ext heq
      rw [hv_eq, backwardsNeighbors_splicePrefix_of_le (by simp [v₀])] at hv
      exact hv.2
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_card_backwardsNeighbors_gt_le_exp v₀ q)

/-- Union-bound exponential estimate on the failure of `IsBackwardsRegular j q` for any `j : ℕ`:
`(G(Fin n, q)).real {G | ¬ IsBackwardsRegular j q G} ≤ n * exp (- q * n)`. -/
theorem measureReal_not_isBackwardsRegular_le_exp (n j : ℕ) (q : unitInterval) :
    (G(Fin n, q)).real {G : SimpleGraph (Fin n) | ¬ IsBackwardsRegular j q G} ≤
      (n : ℝ) * Real.exp (-(q : ℝ) * (n : ℝ)) := by
  have hsub : {G : SimpleGraph (Fin n) | ¬ IsBackwardsRegular j q G} ⊆
      ⋃ v ∈ (Finset.univ : Finset (Fin n)),
        {G : SimpleGraph (Fin n) | 3 * (q : ℝ) * (n : ℝ) < (#(backwardsNeighbors G v) : ℝ)} := by
    intro G hG
    rw [Set.mem_ofPred_eq, isBackwardsRegular_def, not_forall] at hG
    obtain ⟨v, hv⟩ := hG
    rw [not_imp, not_le] at hv
    exact Set.mem_biUnion (Finset.mem_univ v) hv.2
  calc
    (G(Fin n, q)).real {G | ¬ IsBackwardsRegular j q G}
      ≤ (G(Fin n, q)).real (⋃ v ∈ (Finset.univ : Finset (Fin n)),
          {G : SimpleGraph (Fin n) | 3 * (q : ℝ) * (n : ℝ) < (#(backwardsNeighbors G v) : ℝ)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ v ∈ (Finset.univ : Finset (Fin n)),
          (G(Fin n, q)).real
            {G : SimpleGraph (Fin n) | 3 * (q : ℝ) * (n : ℝ) < (#(backwardsNeighbors G v) : ℝ)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ (Finset.univ : Finset (Fin n)), Real.exp (-(q : ℝ) * (n : ℝ)) :=
        Finset.sum_le_sum fun v _ ↦ measureReal_card_backwardsNeighbors_gt_le_exp v q
    _ = (n : ℝ) * Real.exp (-(q : ℝ) * (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- When `n⁻¹ log n = o(q n)`, `exp (- q n * n)` has superpolynomial decay. -/
theorem isSuperpolyDecay_exp_neg_mul_natCast {q : ℕ → unitInterval}
    (hq_low : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ))) :
    IsSuperpolyDecay (fun n ↦ Real.exp (-(q n : ℝ) * (n : ℝ))) := by
  have heq : (fun n : ℕ ↦ Real.exp (-(q n : ℝ) * (n : ℝ))) =
      fun n ↦ Real.exp (-((q n : ℝ) * (n : ℝ))) := by ext n; ring_nf
  rw [heq]
  refine isSuperpolyDecay_exp_neg fun C hC ↦ ?_
  have hc_inv : 0 < C⁻¹ := inv_pos.mpr hC
  filter_upwards [hq_low.bound hc_inv, eventually_ge_atTop 2] with n hbound hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hn_pos),
    abs_of_pos hlog_pos, abs_of_nonneg (unitInterval.nonneg (q n))] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (mul_nonneg hC.le hn_pos.le)
  have h1 : C * (n : ℝ) * ((n : ℝ)⁻¹ * Real.log (n : ℝ)) = C * Real.log (n : ℝ) := by
    field_simp [hn_pos.ne']
  have h2 : C * (n : ℝ) * (C⁻¹ * (q n : ℝ)) = (q n : ℝ) * (n : ℝ) := by
    field_simp [hC.ne']
  linarith

/-- **Superpolynomial decay of backwards-degree irregularity**: when `n⁻¹ log n ≪ q`, for every
prefix index sequence `j : ℕ → ℕ`,
`(G(Fin n, q n)).real {G | ¬ IsBackwardsRegular (j n) (q n) G}` decays superpolynomially. -/
theorem isSuperpolyDecay_not_isBackwardsRegular {q : ℕ → unitInterval}
    (hq_low : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (j : ℕ → ℕ) :
    IsSuperpolyDecay (fun n ↦
      (G(Fin n, q n)).real
        {G : SimpleGraph (Fin n) | ¬ IsBackwardsRegular (j n) (q n) G}) := by
  refine ((isSuperpolyDecay_exp_neg_mul_natCast hq_low).mul_natCast).of_eventually_abs_le ?_
  filter_upwards [eventually_ge_atTop 0] with n _
  rw [abs_of_nonneg measureReal_nonneg,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le)]
  exact measureReal_not_isBackwardsRegular_le_exp n (j n) (q n)

/-- **Uniform superpolynomial decay of backwards-degree irregularity across all steps `i ≤ n`**:
when `n⁻¹ log n ≪ q`, `(G(Fin n, q n)).real {G | ∃ i ≤ n, ¬ IsBackwardsRegular i (q n) G}` has
superpolynomial decay. -/
theorem isSuperpolyDecay_exists_not_isBackwardsRegular {q : ℕ → unitInterval}
    (hq_low : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ))) :
    IsSuperpolyDecay (fun n ↦
      (G(Fin n, q n)).real
        {G : SimpleGraph (Fin n) | ∃ i ≤ n, ¬ IsBackwardsRegular i (q n) G}) := by
  have heq : ∀ n : ℕ,
      {G : SimpleGraph (Fin n) | ∃ i ≤ n, ¬ IsBackwardsRegular i (q n) G} =
        {G : SimpleGraph (Fin n) | ¬ IsBackwardsRegular n (q n) G} := by
    intro n; ext G; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi, hni⟩ hGn ↦ hni (hGn.anti hi), fun hGn ↦ ⟨n, le_rfl, hGn⟩⟩
  simp_rw [heq]
  exact isSuperpolyDecay_not_isBackwardsRegular hq_low id

/-! ### 3. Predictable quadratic variation tail bound -/

/-- Non-asymptotic conditional step-variance upper bound: for `1 ≤ i ≤ n` and any `F` satisfying
`IsBackwardsRegular (i - 1) q F`, the conditional expectation of `(X_i - X_{i - 1})²` over the
`(i - 1)`-prefix fiber of `F` is at most `3 n² q³ + (7 n² q³)² + exp (- q n)`. -/
theorem integral_sq_vertexExposureMartingale_sub_splicePrefix_le {n i : ℕ}
    (hi : 1 ≤ i ∧ i ≤ n) {q : unitInterval} {F : SimpleGraph (Fin n)}
    (hF : IsBackwardsRegular (i - 1) q F) :
    ∫ H, (vertexExposureMartingale n q i (splicePrefix (i - 1) F H) -
        vertexExposureMartingale n q (i - 1) (splicePrefix (i - 1) F H)) ^ 2
      ∂G(Fin n, q) ≤
      3 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 + (7 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3) ^ 2 +
        Real.exp (-(q : ℝ) * (n : ℝ)) := by
  let S₁ : Set (SimpleGraph (Fin n)) := {H | HasStepTriangle i q (splicePrefix (i - 1) F H)}
  let S₂ : Set (SimpleGraph (Fin n)) :=
    {H | ¬ IsBackwardsRegular i q (splicePrefix (i - 1) F H)}
  have hpt : ∀ H : SimpleGraph (Fin n),
      (vertexExposureMartingale n q i (splicePrefix (i - 1) F H) -
        vertexExposureMartingale n q (i - 1) (splicePrefix (i - 1) F H)) ^ 2 ≤
      S₁.indicator (1 : SimpleGraph (Fin n) → ℝ) H +
        (7 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3) ^ 2 +
        S₂.indicator (1 : SimpleGraph (Fin n) → ℝ) H := by
    intro H
    set G' := splicePrefix (i - 1) F H
    have h1_nn : 0 ≤ S₁.indicator (1 : SimpleGraph (Fin n) → ℝ) H :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h2_nn : 0 ≤ S₂.indicator (1 : SimpleGraph (Fin n) → ℝ) H :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hsq_le_one : (vertexExposureMartingale n q i G' -
        vertexExposureMartingale n q (i - 1) G') ^ 2 ≤ 1 := by
      have habs := abs_vertexExposureMartingale_sub_le_one hi.1 q G'
      nlinarith [sq_abs (vertexExposureMartingale n q i G' -
        vertexExposureMartingale n q (i - 1) G'), abs_nonneg (vertexExposureMartingale n q i G' -
        vertexExposureMartingale n q (i - 1) G')]
    by_cases hS2 : H ∈ S₂
    · rw [Set.indicator_of_mem hS2, Pi.one_apply]
      nlinarith [sq_nonneg (7 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3)]
    · by_cases hS1 : H ∈ S₁
      · rw [Set.indicator_of_mem hS1, Pi.one_apply]
        nlinarith [sq_nonneg (7 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3)]
      · have hreg : IsBackwardsRegular i q G' := not_not.mp hS2
        have habs := abs_vertexExposureMartingale_sub_le_of_not_hasStepTriangle hi hreg hS1
        have h7_nn : 0 ≤ 7 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 := by
          positivity [unitInterval.nonneg q]
        have hsq : (vertexExposureMartingale n q i G' -
            vertexExposureMartingale n q (i - 1) G') ^ 2 ≤
            (7 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        linarith
  have hint := integral_mono (μ := G(Fin n, q)) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_indicator_one (Set.toFinite _).measurableSet,
    integral_indicator_one (Set.toFinite _).measurableSet] at hint
  simp only [integral_const, probReal_univ, one_smul] at hint
  exact hint.trans (add_le_add (add_le_add (measureReal_hasStepTriangle_splicePrefix_le hi hF)
    le_rfl) (measureReal_not_isBackwardsRegular_splicePrefix_le_exp hi hF))

/-- **Superpolynomial tail decay of the predictable quadratic variation `V_n`**: when
`n⁻¹ log n ≪ q ≪ n^{-2/3}`, `(G(Fin n, q n)).real {G | 4 * n³ * q³ ≤ V_n(G)}` decays
superpolynomially. -/
theorem isSuperpolyDecay_predictableQuadVariation_ge {q : ℕ → unitInterval}
    (hq_low : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_up : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    IsSuperpolyDecay (fun n ↦
      (G(Fin n, q n)).real {G : SimpleGraph (Fin n) |
        4 * (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 ≤
          predictableQuadVariation (vertexExposureMartingale n (q n))
            (vertexExposureFiltration n) G(Fin n, q n) n G}) := by
  refine (isSuperpolyDecay_not_isBackwardsRegular hq_low id).of_eventually_abs_le ?_
  have hlog1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hexp_dec := isSuperpolyDecay_exp_neg_mul_natCast hq_low 2 (by norm_num)
  filter_upwards [hq_low.bound zero_lt_one, hq_up.bound (by positivity : (0 : ℝ) < 1 / 8),
    hlog1, hexp_dec, eventually_ge_atTop 4] with n hlow hup hlg hexp hn4
  rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hq_nn : 0 ≤ (q n : ℝ) := unitInterval.nonneg (q n)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul, abs_of_pos (inv_pos.mpr hn_pos),
    abs_of_pos (by linarith), abs_of_nonneg hq_nn] at hlow
  have hinv_le_q : (n : ℝ)⁻¹ ≤ (q n : ℝ) := by
    calc (n : ℝ)⁻¹ = (n : ℝ)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (n : ℝ)⁻¹ * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlg (inv_nonneg.mpr hn_pos.le)
      _ ≤ (q n : ℝ) := hlow
  have hq_pos : 0 < (q n : ℝ) := (inv_pos.mpr hn_pos).trans_le hinv_le_q
  have hn2q3_pos : 0 < (n : ℝ) ^ 2 * (q n : ℝ) ^ 3 := by positivity
  have hinv_le_n2q3 : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ 2 * (q n : ℝ) ^ 3 := by
    have hcube := pow_le_pow_left₀ (inv_nonneg.mpr hn_pos.le) hinv_le_q 3
    calc (n : ℝ)⁻¹ = (n : ℝ) ^ 2 * ((n : ℝ)⁻¹) ^ 3 := by field_simp [hn_pos.ne']
      _ ≤ (n : ℝ) ^ 2 * (q n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hcube (sq_nonneg _)
  have hexp_le : Real.exp (-(q n : ℝ) * (n : ℝ)) ≤ (1 / 4) * ((n : ℝ) ^ 2 * (q n : ℝ) ^ 3) := by
    rw [abs_of_pos (Real.exp_pos _), Real.rpow_neg hn_pos.le, Real.rpow_ofNat] at hexp
    have h4n : 4 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hinv2 : ((n : ℝ) ^ 2)⁻¹ ≤ (1 / 4) * (n : ℝ)⁻¹ := by
      have h := inv_anti₀ (by positivity) h4n
      have heq : (4 * (n : ℝ))⁻¹ = (1 / 4) * (n : ℝ)⁻¹ := by ring
      exact h.trans_eq heq
    exact hexp.trans (hinv2.trans (mul_le_mul_of_nonneg_left hinv_le_n2q3 (by norm_num)))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq_nn,
    abs_of_pos (Real.rpow_pos_of_pos hn_pos _)] at hup
  have h49_le : (7 * (n : ℝ) ^ 2 * (q n : ℝ) ^ 3) ^ 2 ≤
      (1 / 4) * ((n : ℝ) ^ 2 * (q n : ℝ) ^ 3) := by
    have hcube := pow_le_pow_left₀ hq_nn hup 3
    have hrpow3 : ((1 / 8 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 =
        (1 / 512) * ((n : ℝ) ^ 2)⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 3, ← Real.rpow_mul hn_pos.le]
      have hexp_eq : -(2 / 3 : ℝ) * (3 : ℕ) = -2 := by norm_num
      rw [hexp_eq, Real.rpow_neg hn_pos.le, Real.rpow_ofNat]
      norm_num
    rw [hrpow3] at hcube
    have hn2q3_le : (n : ℝ) ^ 2 * (q n : ℝ) ^ 3 ≤ 1 / 512 := by
      have hmul := mul_le_mul_of_nonneg_left hcube (sq_nonneg (n : ℝ))
      have hsimp : (n : ℝ) ^ 2 * ((1 / 512) * ((n : ℝ) ^ 2)⁻¹) = 1 / 512 := by
        field_simp [hn_pos.ne']
      exact hmul.trans_eq hsimp
    nlinarith
  let μ := G(Fin n, q n)
  let X := vertexExposureMartingale n (q n)
  have hae_step : ∀ k ∈ Finset.range n,
      μ[fun G' ↦ ‖X (k + 1) G' - X k G'‖ ^ 2 | vertexExposureFiltration n k] =ᵐ[μ]
        fun G ↦ ∫ H, (X (k + 1) (splicePrefix k G H) - X k (splicePrefix k G H)) ^ 2 ∂μ := by
    intro k _
    have hfn : (fun G' : SimpleGraph (Fin n) ↦ ‖X (k + 1) G' - X k G'‖ ^ 2) =
        fun G' ↦ (X (k + 1) G' - X k G') ^ 2 := by
      ext G'; rw [Real.norm_eq_abs, sq_abs]
    rw [hfn]
    exact condExp_vertexExposureFiltration_ae_eq (q n) k _
  have hae_all : ∀ᵐ G ∂μ, ∀ k ∈ Finset.range n,
      μ[fun G' ↦ ‖X (k + 1) G' - X k G'‖ ^ 2 | vertexExposureFiltration n k] G =
        ∫ H, (X (k + 1) (splicePrefix k G H) - X k (splicePrefix k G H)) ^ 2 ∂μ :=
    (ae_ball_iff (Finset.finite_toSet _).countable).mpr hae_step
  have hae_sub : ({G : SimpleGraph (Fin n) |
      4 * (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 ≤
        predictableQuadVariation X (vertexExposureFiltration n) μ n G} : Set _) ≤ᵐ[μ]
      {G : SimpleGraph (Fin n) | ¬ IsBackwardsRegular n (q n) G} := by
    filter_upwards [hae_all] with G hG_ae hV hreg
    rw [predictableQuadVariation_def] at hV
    have hsum_eq : (∑ k ∈ Finset.range n,
          μ[fun G' ↦ ‖X (k + 1) G' - X k G'‖ ^ 2 | vertexExposureFiltration n k] G) =
        ∑ k ∈ Finset.range n,
          ∫ H, (X (k + 1) (splicePrefix k G H) - X k (splicePrefix k G H)) ^ 2 ∂μ :=
      Finset.sum_congr rfl hG_ae
    rw [hsum_eq] at hV
    have hterm_le : ∀ k ∈ Finset.range n,
        ∫ H, (X (k + 1) (splicePrefix k G H) - X k (splicePrefix k G H)) ^ 2 ∂μ ≤
          (7 / 2) * ((n : ℝ) ^ 2 * (q n : ℝ) ^ 3) := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hstep := integral_sq_vertexExposureMartingale_sub_splicePrefix_le
        (i := k + 1) ⟨by omega, by omega⟩ (hreg.anti hk_lt.le)
      change ∫ H, (X (k + 1) (splicePrefix k G H) - X k (splicePrefix k G H)) ^ 2 ∂μ ≤ _ at hstep
      linarith
    have hsum_le : (∑ k ∈ Finset.range n,
          ∫ H, (X (k + 1) (splicePrefix k G H) - X k (splicePrefix k G H)) ^ 2 ∂μ) ≤
        (7 / 2) * ((n : ℝ) ^ 3 * (q n : ℝ) ^ 3) := by
      calc
        (∑ k ∈ Finset.range n,
            ∫ H, (X (k + 1) (splicePrefix k G H) - X k (splicePrefix k G H)) ^ 2 ∂μ)
          ≤ ∑ _k ∈ Finset.range n, (7 / 2) * ((n : ℝ) ^ 2 * (q n : ℝ) ^ 3) :=
            Finset.sum_le_sum hterm_le
        _ = (n : ℝ) * ((7 / 2) * ((n : ℝ) ^ 2 * (q n : ℝ) ^ 3)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (7 / 2) * ((n : ℝ) ^ 3 * (q n : ℝ) ^ 3) := by ring
    have hn3q3_pos : 0 < (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 := by positivity
    linarith
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub)

/-! ### 4. Concentration of `maxTriangleMatchingSize` in `G(Fin n, q)` -/

/-- **Uniform-constant concentration of the maximum triangle-matching size `s(G(n, q))`**: for
every `ε > 0`, there exists `c = c(ε) > 0` (independent of `q`) such that for every sequence
`q : ℕ → unitInterval` satisfying `n⁻¹ log n ≪ q ≪ n^{-2/3}`, eventually
`ℙ(|s(G(n, q)) - 𝔼[s(G(n, q))]| ≥ c n^{3/2} q^{3/2}) ≤ ε`. -/
theorem exists_const_concentration_maxTriangleMatchingSize {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ → unitInterval},
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)) →
      (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) →
      ∀ᶠ n : ℕ in atTop,
        (G(Fin n, q n)).real {G : SimpleGraph (Fin n) |
          c * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) ≤
            |(maxTriangleMatchingSize G : ℝ) -
              ∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, q n)|} ≤ ε := by
  let L : ℝ := max 1 (Real.log (4 / ε))
  have hL_ge : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge
  let c : ℝ := 3 * √L
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun {q} hq_low hq_up ↦ ?_⟩
  have hexp_L : 2 * Real.exp (-L) ≤ ε / 2 := by
    have hlog_le : Real.log (4 / ε) ≤ L := le_max_right _ _
    have hneg : -L ≤ Real.log (ε / 4) := by
      have h1 : -Real.log (4 / ε) = Real.log (ε / 4) := by
        rw [← Real.log_inv, inv_div]
      linarith
    have hexp := (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log (by positivity))
    linarith
  have hV_tendsto := (isSuperpolyDecay_predictableQuadVariation_ge hq_low hq_up).tendsto_zero
  have hV_ev : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, q n)).real {G : SimpleGraph (Fin n) |
        4 * (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 ≤
          predictableQuadVariation (vertexExposureMartingale n (q n))
            (vertexExposureFiltration n) G(Fin n, q n) n G} ≤ ε / 2 := by
    filter_upwards [hV_tendsto.eventually (ge_mem_nhds (half_pos hε))] with n hn using hn
  have hlog_M : ∀ᶠ n : ℕ in atTop, max 1 c ≤ Real.log (n : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 1 c)
  filter_upwards [hq_low.bound zero_lt_one, hlog_M, hV_ev, eventually_ge_atTop 2] with
    n hlow hlg hV hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq_nn : 0 ≤ (q n : ℝ) := unitInterval.nonneg (q n)
  have hlog_pos : 0 < Real.log (n : ℝ) := (zero_lt_one.trans_le (le_max_left 1 c)).trans_le hlg
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul, abs_of_pos (inv_pos.mpr hn_pos),
    abs_of_pos hlog_pos, abs_of_nonneg hq_nn] at hlow
  have hnq_ge : max 1 c ≤ (n : ℝ) * (q n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlow hn_pos.le
    have hsimp : (n : ℝ) * ((n : ℝ)⁻¹ * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hnq_one : 1 ≤ (n : ℝ) * (q n : ℝ) := (le_max_left 1 c).trans hnq_ge
  have hq_pos : 0 < (q n : ℝ) := by nlinarith
  set t : ℝ := c * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)
  set σ_sq : ℝ := 4 * (n : ℝ) ^ 3 * (q n : ℝ) ^ 3
  have ht_pos : 0 < t := by positivity
  have hσ_pos : 0 < σ_sq := by positivity
  have hrpow_prod : (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) =
      ((n : ℝ) * (q n : ℝ)) ^ ((3 : ℝ) / 2) :=
    (Real.mul_rpow hn_pos.le hq_nn).symm
  have hrpow_sq : (((n : ℝ) * (q n : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 =
      (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    have hexp_eq : ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) := by norm_num
    rw [hexp_eq, Real.rpow_natCast, mul_pow]
  have ht_le_n3q3 : t ≤ (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 := by
    have hc_le_rpow : c ≤ ((n : ℝ) * (q n : ℝ)) ^ ((3 : ℝ) / 2) := by
      calc c ≤ (n : ℝ) * (q n : ℝ) := (le_max_right 1 c).trans hnq_ge
        _ = ((n : ℝ) * (q n : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((n : ℝ) * (q n : ℝ)) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hnq_one (by norm_num)
    calc t = c * ((n : ℝ) * (q n : ℝ)) ^ ((3 : ℝ) / 2) := by
          dsimp only [t]; rw [mul_assoc, hrpow_prod]
      _ ≤ (((n : ℝ) * (q n : ℝ)) ^ ((3 : ℝ) / 2)) *
            (((n : ℝ) * (q n : ℝ)) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hc_le_rpow (by positivity)
      _ = (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 := by rw [← sq, hrpow_sq]
  have ht_sq : t ^ 2 = 9 * L * ((n : ℝ) ^ 3 * (q n : ℝ) ^ 3) := by
    have hc_sq : c ^ 2 = 9 * L := by
      dsimp only [c]; rw [mul_pow, Real.sq_sqrt hL_pos.le]; ring
    calc t ^ 2 = c ^ 2 * (((n : ℝ) * (q n : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 := by
          dsimp only [t]; rw [mul_assoc, hrpow_prod, mul_pow]
      _ = 9 * L * ((n : ℝ) ^ 3 * (q n : ℝ) ^ 3) := by rw [hc_sq, hrpow_sq]
  have hexp_term : 2 * Real.exp (-t ^ 2 / (2 * σ_sq + 1 * t)) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)).trans hexp_L
    have hden_pos : 0 < 2 * σ_sq + 1 * t := by positivity
    have hden_le : 2 * σ_sq + 1 * t ≤ 9 * ((n : ℝ) ^ 3 * (q n : ℝ) ^ 3) := by
      dsimp only [σ_sq]; linarith
    have hL_div : L ≤ t ^ 2 / (2 * σ_sq + 1 * t) := by
      rw [le_div_iff₀ hden_pos, ht_sq]
      nlinarith
    simpa only [neg_div] using neg_le_neg hL_div
  have hev_eq : {G : SimpleGraph (Fin n) |
        t ≤ |(maxTriangleMatchingSize G : ℝ) -
          ∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, q n)|} =
      {G : SimpleGraph (Fin n) |
        t ≤ |vertexExposureMartingale n (q n) n G - vertexExposureMartingale n (q n) 0 G|} := by
    ext G; simp [vertexExposureMartingale_self, vertexExposureMartingale_zero]
  rw [hev_eq]
  have hfreed := measureReal_abs_martingale_sub_ge_le
    (martingale_vertexExposureMartingale n (q n)) (n := n) zero_lt_one
    (fun k _ ↦ ae_of_all _ (abs_vertexExposureMartingale_succ_sub_le_one n (q n) k))
    ht_pos hσ_pos
  linarith

/-- **Concentration of the maximum triangle-matching size `s(G(n, q))`**: when
`n⁻¹ log n ≪ q ≪ n^{-2/3}`, for every `ε > 0` there exists `c > 0` such that eventually
`ℙ(|s(G(n, q)) - 𝔼[s(G(n, q))]| ≥ c n^{3/2} q^{3/2}) ≤ ε`. -/
theorem concentration_maxTriangleMatchingSize {q : ℕ → unitInterval}
    (hq_low : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_up : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (G(Fin n, q n)).real {G : SimpleGraph (Fin n) |
        c * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) ≤
          |(maxTriangleMatchingSize G : ℝ) -
            ∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, q n)|} ≤ ε := by
  obtain ⟨c, hc, h⟩ := exists_const_concentration_maxTriangleMatchingSize hε
  exact ⟨c, hc, h hq_low hq_up⟩

/-- Intended-domain non-vacuity specialization of `concentration_maxTriangleMatchingSize` to the
explicit power-law sequence `witnessProb = powerLawProb (4 / 5)`. -/
theorem concentration_maxTriangleMatchingSize_witnessProb {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (G(Fin n, witnessProb n)).real {G : SimpleGraph (Fin n) |
        c * (n : ℝ) ^ ((3 : ℝ) / 2) * (witnessProb n : ℝ) ^ ((3 : ℝ) / 2) ≤
          |(maxTriangleMatchingSize G : ℝ) -
            ∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, witnessProb n)|} ≤ ε :=
  concentration_maxTriangleMatchingSize inv_mul_log_isLittleO_witnessProb
    witnessProb_isLittleO_rpow_neg_two_thirds hε

end Papers.arxiv_2405_13914
