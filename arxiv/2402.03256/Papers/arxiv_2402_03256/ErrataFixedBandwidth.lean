module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Huang, Vishal Gupta,
   "Decision-Focused Learning with Directional Gradients", arXiv:2402.03256 (v4),
   https://arxiv.org/abs/2402.03256. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03256.Witnesses

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fixed-Bandwidth Counterexample for Excess Regret Bounds

Genuine-carrier counterexample disproving both parts of `\label{thm:ExcessRegret}`
(`1_Main.tex:650-673`) when the PGB smoothing bandwidth `h < 1 / L` is held fixed independently
of the sample size `n`, for Michael Huang and Vishal Gupta, *Decision-Focused Learning with
Directional Gradients* (`arXiv:2402.03256v4`).

## Main declarations

* `Papers.«arxiv-2402.03256».errata_excessRegret_fixed_h_counterexample`: on `Ω = ℝ`, `d = 1`,
  `μ = logisticMeasure 0 1`, `X = id`, `Y ≡ 1`, `Z = closedBall 0 1` (`B = 1`), `L = 1`, `ν = 3`,
  fixed `h = 4 / 5 < 1 / L`, and `ℱ = {x ↦ 1000 * x, x ↦ x + 1 / 20}`, every boundedness,
  smoothness, polyhedral, and VC-subgraph hypothesis holds, yet for arbitrarily large `n` the
  expected excess regret of the empirical PGB minimizer stays bounded below by `1 / 82`, exceeding
  both the general and polyhedral asymptotic bounds.

## Source correspondence

Read against `1_Main.tex` (`arXiv:2402.03256v4`):

* `\label{thm:ExcessRegret}` (`1_Main.tex:650-673`): `errata_excessRegret_fixed_h_counterexample`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv-2402.03256/README.md`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2402_03256

/-! ### Rademacher $L^2$ upper bound for a pair of 1D square-integrable predictors -/

section FixedBandwidthHelpers

private lemma expect_sign_pair_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (𝔼 σ : Fin n → ℤˣ, ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ)) = 0 := by
  let flip : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
    { toFun := fun σ ↦ Function.update σ i (-σ i)
      invFun := fun σ ↦ Function.update σ i (-σ i)
      left_inv := fun σ ↦ by
        ext k
        by_cases hk : k = i
        · subst hk; simp [Function.update_self]
        · simp [Function.update_of_ne hk]
      right_inv := fun σ ↦ by
        ext k
        by_cases hk : k = i
        · subst hk; simp [Function.update_self]
        · simp [Function.update_of_ne hk] }
  have hneg : (𝔼 σ : Fin n → ℤˣ, ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ)) =
      -(𝔼 σ : Fin n → ℤˣ, ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ)) := by
    rw [← Finset.expect_neg_distrib]
    refine Fintype.expect_equiv flip _ _ fun σ ↦ ?_
    simp only [flip, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hij.symm,
      Units.val_neg, Int.cast_neg, neg_mul, neg_neg]
  linarith

private lemma expect_rademacher_sq_eq_sum_sq (n : ℕ) (a : Fin n → ℝ) :
    (𝔼 σ : Fin n → ℤˣ, (∑ i : Fin n, ((σ i : ℤ) : ℝ) * a i) ^ 2) = ∑ i : Fin n, a i ^ 2 := by
  have hexpand : ∀ σ : Fin n → ℤˣ,
      (∑ i : Fin n, ((σ i : ℤ) : ℝ) * a i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ) * (a i * a j) := fun σ ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexpand, Finset.expect_sum_comm, ← Finset.expect_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · have hsq1 : (𝔼 σ : Fin n → ℤˣ, ((σ i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) = 1 := by
      have hconst : (fun σ : Fin n → ℤˣ ↦ ((σ i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) = fun _ ↦ 1 := by
        ext σ
        rcases Int.units_eq_one_or (σ i) with h | h <;> rw [h] <;> norm_num
      rw [hconst, Finset.expect_const Finset.univ_nonempty]
    rw [hsq1, one_mul, sq]
  · intro j _ hji
    rw [expect_sign_pair_zero (Ne.symm hji), zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma expect_sq_le_sq_expect {ι : Type*} [Fintype ι] [Nonempty ι] (Z : ι → ℝ) :
    (𝔼 σ : ι, Z σ) ^ 2 ≤ 𝔼 σ : ι, Z σ ^ 2 := by
  set m : ℝ := 𝔼 σ : ι, Z σ
  have hnn : 0 ≤ 𝔼 σ : ι, (Z σ - m) ^ 2 :=
    Finset.expect_nonneg fun σ _ ↦ sq_nonneg _
  have hexpand : (𝔼 σ : ι, (Z σ - m) ^ 2) = (𝔼 σ : ι, Z σ ^ 2) - m ^ 2 := by
    have hpt : (fun σ : ι ↦ (Z σ - m) ^ 2) = fun σ ↦ Z σ ^ 2 - 2 * m * Z σ + m ^ 2 := by
      ext σ; ring
    rw [hpt, Finset.expect_add_distrib, Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
    change (𝔼 σ : ι, Z σ ^ 2) - 2 * m * m + m ^ 2 = (𝔼 σ : ι, Z σ ^ 2) - m ^ 2
    ring
  linarith

private lemma integral_sq_le_sq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → ℝ} (hu : Integrable u P)
    (hu2 : Integrable (fun ω ↦ u ω ^ 2) P) :
    (∫ ω, u ω ∂P) ^ 2 ≤ ∫ ω, u ω ^ 2 ∂P := by
  set m : ℝ := ∫ ω, u ω ∂P
  have hint_sub : Integrable (fun ω ↦ (u ω - m) ^ 2) P := by
    have hpt : (fun ω ↦ (u ω - m) ^ 2) = fun ω ↦ u ω ^ 2 - 2 * m * u ω + m ^ 2 := by
      ext ω; ring
    rw [hpt]
    exact (hu2.sub (hu.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have hnn : 0 ≤ ∫ ω, (u ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∫ ω, (u ω - m) ^ 2 ∂P = (∫ ω, u ω ^ 2 ∂P) - m ^ 2 := by
    have hpt : (fun ω ↦ (u ω - m) ^ 2) = fun ω ↦ u ω ^ 2 - 2 * m * u ω + m ^ 2 := by
      ext ω; ring
    have h1 := integral_add (hu2.sub (hu.const_mul (2 * m))) (integrable_const (m ^ 2))
    have h2 := integral_sub hu2 (hu.const_mul (2 * m))
    simp only [Pi.sub_apply] at h1 h2
    rw [hpt, h1, h2, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, u ω ^ 2 ∂P) - 2 * m * m + m ^ 2 = (∫ ω, u ω ^ 2 ∂P) - m ^ 2
    ring
  linarith

private lemma multivariatePopulationRademacherComplexity_pair_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (f₀ f₁ : α → EuclideanSpace ℝ (Fin 1)) (hf₀_m : Measurable f₀) (hf₁_m : Measurable f₁)
    (hf₀_int : Integrable (fun a ↦ f₀ a 0 ^ 2) P)
    (hf₁_int : Integrable (fun a ↦ f₁ a 0 ^ 2) P) :
    multivariatePopulationRademacherComplexity (Fin n) P ({f₀, f₁} : Set _) ≤
      (√(∫ a, f₀ a 0 ^ 2 ∂P) + √(∫ a, f₁ a 0 ^ 2 ∂P)) / √(n : ℝ) := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbound_one : ∀ (f : α → EuclideanSpace ℝ (Fin 1)),
      Measurable f → Integrable (fun a ↦ f a 0 ^ 2) P →
      let g : (Fin n → α) → ℝ :=
        fun x ↦ 𝔼 σ : Fin n → ℤˣ, |(n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * f (x i) 0|
      Integrable g Pn ∧ ∫ x, g x ∂Pn ≤ √(∫ a, f a 0 ^ 2 ∂P) / √(n : ℝ) := by
    intro f hf_m hf_int g
    have hf_sq_m : Measurable (fun a ↦ f a 0 ^ 2) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp hf_m).pow_const 2
    let u : (Fin n → α) → ℝ := fun x ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, f (x i) 0 ^ 2
    have hu_meas : Measurable u := measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦ hf_sq_m.comp (measurable_pi_apply i))
    have hu_int : Integrable u Pn :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        MeasureTheory.integrable_comp_eval (i := i) hf_int).const_mul ((n : ℝ)⁻¹ ^ 2)
    have hu_eq : ∫ x, u x ∂Pn = (n : ℝ)⁻¹ * ∫ a, f a 0 ^ 2 ∂P := by
      have hterm : ∀ i : Fin n, ∫ x : Fin n → α, f (x i) 0 ^ 2 ∂Pn = ∫ a, f a 0 ^ 2 ∂P := by
        intro i
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
        rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
          hf_sq_m.aestronglyMeasurable]
      dsimp only [u]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        MeasureTheory.integrable_comp_eval (i := i) hf_int,
        Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hg_le_sqrt : ∀ x : Fin n → α, g x ≤ √(u x) := fun x ↦ by
      have hsq := expect_sq_le_sq_expect
        (fun σ : Fin n → ℤˣ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * f (x i) 0|)
      have hrhs_eq : (𝔼 σ : Fin n → ℤˣ,
          |(n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * f (x i) 0| ^ 2) = u x := by
        have hpt : ∀ σ : Fin n → ℤˣ,
            |(n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * f (x i) 0| ^ 2 =
              (n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, ((σ i : ℤ) : ℝ) * f (x i) 0) ^ 2 := fun σ ↦ by
          rw [sq_abs, mul_pow]
        simp_rw [hpt]
        rw [← Finset.mul_expect, expect_rademacher_sq_eq_sum_sq]
      rw [hrhs_eq] at hsq
      exact Real.le_sqrt_of_sq_le hsq
    have hsqrt_int : Integrable (fun x ↦ √(u x)) Pn := by
      refine (integrable_const (1 : ℝ) |>.add hu_int).mono'
        (hu_meas.sqrt.aestronglyMeasurable) (ae_of_all Pn fun x ↦ ?_)
      have hux_nn : 0 ≤ u x := by dsimp [u]; positivity
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hsq_le : √(u x) ^ 2 ≤ (1 + u x) ^ 2 := by
        rw [Real.sq_sqrt hux_nn]
        nlinarith [sq_nonneg (u x)]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg zero_le_one hux_nn)).mp hsq_le
    have hg_meas : Measurable g := by
      dsimp only [g]
      rw [show (fun x : Fin n → α ↦
          𝔼 σ : Fin n → ℤˣ, |(n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * f (x i) 0|) =
          fun x ↦ (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ * ∑ σ : Fin n → ℤˣ,
            |(n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * f (x i) 0| from by
        ext x; rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun σ _ ↦
        continuous_abs.measurable.comp (measurable_const.mul
          (Finset.measurable_sum Finset.univ fun i _ ↦
            measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
              (hf_m.comp (measurable_pi_apply i))))))
    have hg_int : Integrable g Pn := hsqrt_int.mono' hg_meas.aestronglyMeasurable
      (ae_of_all Pn fun x ↦ by
        have hg_nn : 0 ≤ g x := Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
        rw [Real.norm_of_nonneg hg_nn]
        exact hg_le_sqrt x)
    have hsqrt_sq : (∫ x, √(u x) ∂Pn) ^ 2 ≤ ∫ x, u x ∂Pn := by
      have hu_eq2 : (fun x ↦ √(u x) ^ 2) = u :=
        funext fun x ↦ Real.sq_sqrt (by dsimp [u]; positivity)
      have hu2_int : Integrable (fun x ↦ √(u x) ^ 2) Pn := by simpa only [hu_eq2] using hu_int
      simpa only [hu_eq2] using integral_sq_le_sq_integral hsqrt_int hu2_int
    have hsqrt_le : ∫ x, √(u x) ∂Pn ≤ √(∫ a, f a 0 ^ 2 ∂P) / √(n : ℝ) := by
      have h1 : ∫ x, √(u x) ∂Pn ≤ √((n : ℝ)⁻¹ * ∫ a, f a 0 ^ 2 ∂P) :=
        Real.le_sqrt_of_sq_le (hsqrt_sq.trans_eq hu_eq)
      refine h1.trans_eq ?_
      rw [Real.sqrt_mul (inv_nonneg.mpr hn_pos.le), Real.sqrt_inv, inv_mul_eq_div]
    exact ⟨hg_int, (integral_mono hg_int hsqrt_int hg_le_sqrt).trans hsqrt_le⟩
  obtain ⟨hg₀_int, hg₀_le⟩ := hbound_one f₀ hf₀_m hf₀_int
  obtain ⟨hg₁_int, hg₁_le⟩ := hbound_one f₁ hf₁_m hf₁_int
  let g₀ (x : Fin n → α) : ℝ :=
    𝔼 σ : Fin n → ℤˣ, |(n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * f₀ (x i) 0|
  let g₁ (x : Fin n → α) : ℝ :=
    𝔼 σ : Fin n → ℤˣ, |(n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * f₁ (x i) 0|
  have hpt_rad : ∀ x : Fin n → α,
      multivariateEmpiricalRademacherComplexity ({f₀, f₁} : Set _) x ≤ g₀ x + g₁ x := fun x ↦ by
    let _ := Classical.decEq (Fin n); let _ := Classical.decEq (Fin 1)
    rw [multivariateEmpiricalRademacherComplexity_def]
    let e : (Fin n → ℤˣ) ≃ (Fin n → Fin 1 → ℤˣ) :=
      { toFun := fun σ i _ ↦ σ i
        invFun := fun σ i ↦ σ i 0
        left_inv := fun _ ↦ rfl
        right_inv := fun σ ↦ by ext i j; fin_cases j; rfl }
    have hsup_le : ∀ σ : Fin n → ℤˣ,
        sSup ((fun f : α → EuclideanSpace ℝ (Fin 1) ↦
          (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ∑ j, ((e σ i j : ℤ) : ℝ) * f (x i) j) ''
          {f₀, f₁}) ≤
          |(n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * f₀ (x i) 0| +
            |(n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * f₁ (x i) 0| := fun σ ↦ by
      have himg : (fun f : α → EuclideanSpace ℝ (Fin 1) ↦
          (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ∑ j, ((e σ i j : ℤ) : ℝ) * f (x i) j) ''
          {f₀, f₁} =
          {(n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * f₀ (x i) 0,
           (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * f₁ (x i) 0} := by
        simp only [Set.image_insert_eq, Set.image_singleton, Fintype.card_fin, Fin.sum_univ_one]
        rfl
      rw [himg, csSup_pair]
      exact max_le (le_add_of_le_of_nonneg (le_abs_self _) (abs_nonneg _))
        (le_add_of_nonneg_of_le (abs_nonneg _) (le_abs_self _))
    rw [← Fintype.expect_equiv e
      (fun σ ↦ sSup ((fun f : α → EuclideanSpace ℝ (Fin 1) ↦
        (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ∑ j, ((e σ i j : ℤ) : ℝ) * f (x i) j) '' {f₀, f₁}))
      _ (fun _ ↦ rfl)]
    calc (𝔼 σ : Fin n → ℤˣ, sSup ((fun f : α → EuclideanSpace ℝ (Fin 1) ↦
          (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ∑ j, ((e σ i j : ℤ) : ℝ) * f (x i) j) '' {f₀, f₁}))
        ≤ 𝔼 σ : Fin n → ℤˣ,
            (|(n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * f₀ (x i) 0| +
             |(n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * f₁ (x i) 0|) :=
          Finset.expect_le_expect fun σ _ ↦ hsup_le σ
      _ = g₀ x + g₁ x := by
          dsimp only [g₀, g₁]
          rw [Finset.expect_add_distrib]
          congr 1 <;>
            · simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi,
                Finset.prod_const, Finset.card_univ]
              congr 1
              · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                ext; simp
  have hrad_meas : Measurable (multivariateEmpiricalRademacherComplexity ({f₀, f₁} : Set _) :
      (Fin n → α) → ℝ) :=
    measurable_multivariateEmpiricalRademacherComplexity ((Set.countable_singleton f₁).insert f₀)
      (by rintro f (rfl | rfl) <;> assumption)
  have hrad_nn : ∀ x : Fin n → α,
      0 ≤ multivariateEmpiricalRademacherComplexity ({f₀, f₁} : Set _) x := fun x ↦ by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine multivariateEmpiricalRademacherComplexity_nonneg
      ⟨Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ max ‖f₀ (x i)‖ ‖f₁ (x i)‖), ?_⟩
    rintro f (hf | hf) i
    · rw [hf]
      exact (le_max_left _ _).trans (Finset.le_sup'
        (fun j : Fin n ↦ max ‖f₀ (x j)‖ ‖f₁ (x j)‖) (Finset.mem_univ i))
    · rw [hf]
      exact (le_max_right _ _).trans (Finset.le_sup'
        (fun j : Fin n ↦ max ‖f₀ (x j)‖ ‖f₁ (x j)‖) (Finset.mem_univ i))
  have hrad_int : Integrable (multivariateEmpiricalRademacherComplexity ({f₀, f₁} : Set _) :
      (Fin n → α) → ℝ) Pn :=
    (hg₀_int.add hg₁_int).mono' hrad_meas.aestronglyMeasurable (ae_of_all Pn fun x ↦ by
      rw [Real.norm_of_nonneg (hrad_nn x)]
      exact hpt_rad x)
  rw [multivariatePopulationRademacherComplexity_def]
  calc ∫ x : Fin n → α, multivariateEmpiricalRademacherComplexity ({f₀, f₁} : Set _) x ∂Pn
      ≤ ∫ x : Fin n → α, (g₀ x + g₁ x) ∂Pn :=
        integral_mono hrad_int (hg₀_int.add hg₁_int) hpt_rad
    _ = ∫ x, g₀ x ∂Pn + ∫ x, g₁ x ∂Pn := by
        simpa only [Pi.add_apply] using integral_add hg₀_int hg₁_int
    _ ≤ √(∫ a, f₀ a 0 ^ 2 ∂P) / √(n : ℝ) + √(∫ a, f₁ a 0 ^ 2 ∂P) / √(n : ℝ) :=
        add_le_add hg₀_le hg₁_le
    _ = (√(∫ a, f₀ a 0 ^ 2 ∂P) + √(∫ a, f₁ a 0 ^ 2 ∂P)) / √(n : ℝ) := by ring

end FixedBandwidthHelpers

/-! ### Fixed-bandwidth counterexample for `thm:ExcessRegret` (i)-(ii) -/

section CounterexampleFixedBandwidth

private lemma logisticMeasure_singleton_zero (x : ℝ) :
    TauCeti.Probability.logisticMeasure 0 1 ({x} : Set ℝ) = 0 := by
  rw [TauCeti.Probability.logisticMeasure_eq_withDensity,
    withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ (by simp)

private lemma logisticMeasure_Iio_eq_sigmoid (x : ℝ) :
    TauCeti.Probability.logisticMeasure 0 1 (Iio x) = ENNReal.ofReal (Real.sigmoid x) := by
  have hIic : TauCeti.Probability.logisticMeasure 0 1 (Iic x) =
      ENNReal.ofReal (Real.sigmoid x) := by
    simpa [sub_zero, div_one] using TauCeti.Probability.logisticMeasure_Iic zero_lt_one 0 x
  have hdiff : Iic x = Iio x ∪ {x} := (Iio_union_right).symm
  have hdisj : Disjoint (Iio x) {x} := Set.disjoint_singleton_right.mpr (lt_irrefl x)
  rw [← hIic, hdiff, measure_union hdisj (measurableSet_singleton x),
    logisticMeasure_singleton_zero x, add_zero]

private lemma pgbLoss_ball1_four_fifths_eq (u : ℝ) :
    pgbLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) (4 / 5)
      (eucl1Equiv u) (eucl1Equiv 1) = (|u - 4 / 5| - |u|) / (4 / 5) := by
  rw [pgbLoss_apply, valueObj_closedBall_zero zero_lt_one,
    show (eucl1Equiv u - (4 / 5 : ℝ) • eucl1Equiv 1) = eucl1Equiv (u - 4 / 5) from by
      ext i; fin_cases i; simp,
    valueObj_closedBall_zero zero_lt_one]
  change (-1 * |u| - -1 * |u - 4 / 5|) / (4 / 5) = (|u - 4 / 5| - |u|) / (4 / 5)
  ring

private lemma pgbLoss_ball1_four_fifths_ge_seven_eighths {u : ℝ} (hu : u ≤ 1 / 20) :
    (7 / 8 : ℝ) ≤ pgbLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) (4 / 5)
      (eucl1Equiv u) (eucl1Equiv 1) := by
  rw [pgbLoss_ball1_four_fifths_eq]
  rcases le_total u 0 with hu0 | hu0
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos hu0]
    norm_num
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg hu0]
    linarith

private lemma pgbLoss_ball1_four_fifths_nonneg {u : ℝ} (hu : u ≤ 2 / 5) :
    0 ≤ pgbLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) (4 / 5)
      (eucl1Equiv u) (eucl1Equiv 1) := by
  rw [pgbLoss_ball1_four_fifths_eq]
  rcases le_total u 0 with hu0 | hu0
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos hu0]
    norm_num
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg hu0]
    linarith

private abbrev fbMu : Measure ℝ := TauCeti.Probability.logisticMeasure 0 1

private lemma fbMu_isProb : IsProbabilityMeasure fbMu :=
  TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0

private def fbF0 : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ eucl1Equiv (1000 * x)

private def fbF1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ eucl1Equiv (x + 1 / 20)

private def fbClass : Set (ℝ → EuclideanSpace ℝ (Fin 1)) := {fbF0, fbF1}

private def fbEnv : ℝ → ℝ := fun x ↦ 1000 * |x| + 1

private def fbZ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1

private def fbPi : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  polyhedralPolicy (vPoly 1)

private def fbG0 (x : ℝ) : ℝ := pgbLoss fbZ (4 / 5) (fbF0 x) (eucl1Equiv 1)

private def fbG1 (x : ℝ) : ℝ := pgbLoss fbZ (4 / 5) (fbF1 x) (eucl1Equiv 1)

private def fbFhat (n : ℕ) (ωs : Fin n → ℝ) : ℝ → EuclideanSpace ℝ (Fin 1) :=
  if ((n : ℝ)⁻¹ * ∑ i : Fin n, fbG0 (ωs i)) ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, fbG1 (ωs i))
  then fbF0 else fbF1

private lemma fbF0_meas : Measurable fbF0 :=
  eucl1Equiv.measurable.comp (continuous_const.mul continuous_id).measurable

private lemma fbF1_meas : Measurable fbF1 :=
  eucl1Equiv.measurable.comp (continuous_id.add continuous_const).measurable

private lemma fb_condDensity :
    @HasLipschitzLogCondDensity ℝ ℝ _ 1 fbMu
      (by have : IsProbabilityMeasure fbMu := fbMu_isProb; exact inferInstance)
      id (fun _ ↦ eucl1Equiv 1) fbClass 1 := by
  have : IsProbabilityMeasure fbMu := fbMu_isProb
  refine ⟨zero_lt_one, ?_⟩
  rintro f (rfl | rfl)
  · let g₀ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun t ↦ TauCeti.Probability.logisticPDFReal 0 1000 (t 0)
    have hm₀ : Measurable (fun u : ℝ ↦ 1000 * u) :=
      (continuous_const.mul continuous_id).measurable
    have haff₀ : fbMu.map (fun u : ℝ ↦ 1000 * u) =
        TauCeti.Probability.logisticMeasure 0 1000 := by
      have h := TauCeti.Probability.map_affine_logisticMeasure 0 1
        (a := 0) (b := 1000) (by norm_num)
      simpa [fbMu] using h
    have hmap₀ : fbMu.map (fun ω ↦ fbF0 (id ω)) =
        (volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
          (fun t ↦ ENNReal.ofReal (g₀ t)) := by
      have hcomp : (fun ω ↦ fbF0 (id ω)) = eucl1Equiv ∘ (fun u : ℝ ↦ 1000 * u) := rfl
      rw [hcomp, ← Measure.map_map eucl1Equiv.measurable hm₀, haff₀,
        map_logisticMeasure_eucl1Equiv]
    have hg₀_lip : IsLipschitzLogDensity 1 g₀ := by
      have h_lip := isLipschitzLogDensity_logisticPDFReal (m := 0) (by norm_num : (0 : ℝ) < 1000)
      refine ⟨zero_lt_one, h_lip.2.1, fun t t' ↦ (h_lip.2.2 t t').trans ?_⟩
      nlinarith [norm_nonneg (t - t')]
    have hcd := condDistrib_const_withDensity (μ := fbMu) (eucl1Equiv 1) rfl fbF0_meas hmap₀
    refine ⟨fun _ ↦ g₀, ?_⟩
    filter_upwards [hcd] with y hy
    exact ⟨hg₀_lip, hy⟩
  · let g₁ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun t ↦ TauCeti.Probability.logisticPDFReal (1 / 20) 1 (t 0)
    have hm₁ : Measurable (fun u : ℝ ↦ u + 1 / 20) :=
      (continuous_id.add continuous_const).measurable
    have haff₁ : fbMu.map (fun u : ℝ ↦ u + 1 / 20) =
        TauCeti.Probability.logisticMeasure (1 / 20) 1 := by
      have h := TauCeti.Probability.map_affine_logisticMeasure 0 1
        (a := 1 / 20) (b := 1) one_ne_zero
      simpa [fbMu, add_comm] using h
    have hmap₁ : fbMu.map (fun ω ↦ fbF1 (id ω)) =
        (volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
          (fun t ↦ ENNReal.ofReal (g₁ t)) := by
      have hcomp : (fun ω ↦ fbF1 (id ω)) = eucl1Equiv ∘ (fun u : ℝ ↦ u + 1 / 20) := rfl
      rw [hcomp, ← Measure.map_map eucl1Equiv.measurable hm₁, haff₁,
        map_logisticMeasure_eucl1Equiv]
    have hg₁_lip : IsLipschitzLogDensity 1 g₁ := by
      simpa only [one_div_one] using
        isLipschitzLogDensity_logisticPDFReal zero_lt_one (m := 1 / 20)
    have hcd := condDistrib_const_withDensity (μ := fbMu) (eucl1Equiv 1) rfl fbF1_meas hmap₁
    refine ⟨fun _ ↦ g₁, ?_⟩
    filter_upwards [hcd] with y hy
    exact ⟨hg₁_lip, hy⟩

private lemma fb_expectedDecisionLoss_f0 :
    expectedDecisionLoss fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbF0 = 0 := by
  have : IsProbabilityMeasure fbMu := fbMu_isProb
  rw [expectedDecisionLoss_apply]
  have hpt : (fun ω ↦ trueDecisionLoss fbPi (fbF0 (id ω)) (eucl1Equiv 1)) =
      fun ω ↦ (-1 : ℝ) + 2 * (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    change trueDecisionLoss (polyhedralPolicy (vPoly 1)) (eucl1Equiv (1000 * ω))
      (eucl1Equiv 1) = _
    rw [trueDecisionLoss_vPoly zero_lt_one (1000 * ω) 1, mul_one]
    by_cases hω : ω < 0
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hω)]
      split_ifs <;> linarith
    · rw [Set.indicator_of_notMem (Set.mem_Iio.not.mpr hω)]
      split_ifs <;> linarith
  have hind_int : Integrable (fun ω ↦ 2 * (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ω) fbMu :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iio).const_mul 2
  have hmeas_real : fbMu.real (Iio (0 : ℝ)) = 1 / 2 := by
    rw [measureReal_def]
    dsimp only [fbMu]
    rw [logisticMeasure_Iio_eq_sigmoid, ENNReal.toReal_ofReal (Real.sigmoid_nonneg 0),
      Real.sigmoid_zero]
    norm_num
  rw [hpt, integral_add (integrable_const (-1)) hind_int, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul,
    show (fun ω ↦ (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ω) = (Iio 0).indicator 1 from rfl,
    integral_indicator_one measurableSet_Iio, hmeas_real]
  norm_num

private lemma fb_expectedDecisionLoss_f1 :
    expectedDecisionLoss fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbF1 ≤ -(1 / 41 : ℝ) := by
  have : IsProbabilityMeasure fbMu := fbMu_isProb
  rw [expectedDecisionLoss_apply]
  have hpt : (fun ω ↦ trueDecisionLoss fbPi (fbF1 (id ω)) (eucl1Equiv 1)) =
      fun ω ↦ (-1 : ℝ) + 2 * (Iio (-1 / 20 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    change trueDecisionLoss (polyhedralPolicy (vPoly 1)) (eucl1Equiv (ω + 1 / 20))
      (eucl1Equiv 1) = _
    rw [trueDecisionLoss_vPoly zero_lt_one (ω + 1 / 20) 1, mul_one]
    by_cases hω : ω < -1 / 20
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hω)]
      split_ifs <;> linarith
    · rw [Set.indicator_of_notMem (Set.mem_Iio.not.mpr hω)]
      split_ifs <;> linarith
  have hind_int :
      Integrable (fun ω ↦ 2 * (Iio (-1 / 20 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ω) fbMu :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iio).const_mul 2
  have hmeas_real : fbMu.real (Iio (-1 / 20 : ℝ)) = Real.sigmoid (-1 / 20) := by
    rw [measureReal_def]
    dsimp only [fbMu]
    rw [logisticMeasure_Iio_eq_sigmoid, ENNReal.toReal_ofReal (Real.sigmoid_nonneg _)]
  have hsig_le : Real.sigmoid (-1 / 20) ≤ 20 / 41 := by
    rw [Real.sigmoid_def, show (-(-1 / 20 : ℝ)) = 1 / 20 by ring]
    have hexp_ge : (21 / 20 : ℝ) ≤ Real.exp (1 / 20) := by
      linarith [Real.add_one_le_exp (1 / 20 : ℝ)]
    calc (1 + Real.exp (1 / 20))⁻¹ ≤ (41 / 20 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 20 / 41 := by norm_num
  rw [hpt, integral_add (integrable_const (-1)) hind_int, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul,
    show (fun ω ↦ (Iio (-1 / 20 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ω) =
      (Iio (-1 / 20 : ℝ)).indicator 1 from rfl,
    integral_indicator_one measurableSet_Iio, hmeas_real]
  linarith

private lemma fbG0_meas : Measurable fbG0 := by
  have hZ := hasBoundedFeasibleSet_closedBall zero_lt_one
  have hVcont := continuous_valueObj hZ.1 hZ.2.1
  have heq : fbG0 = fun x ↦
      (valueObj fbZ (fbF0 x) - valueObj fbZ (fbF0 x - (4 / 5 : ℝ) • eucl1Equiv 1)) / (4 / 5) := by
    ext x; exact pgbLoss_apply fbZ (4 / 5) _ _
  rw [heq]
  exact ((hVcont.measurable.comp fbF0_meas).sub
    (hVcont.measurable.comp (fbF0_meas.sub measurable_const))).div_const (4 / 5)

private lemma fbG1_meas : Measurable fbG1 := by
  have hZ := hasBoundedFeasibleSet_closedBall zero_lt_one
  have hVcont := continuous_valueObj hZ.1 hZ.2.1
  have heq : fbG1 = fun x ↦
      (valueObj fbZ (fbF1 x) - valueObj fbZ (fbF1 x - (4 / 5 : ℝ) • eucl1Equiv 1)) / (4 / 5) := by
    ext x; exact pgbLoss_apply fbZ (4 / 5) _ _
  rw [heq]
  exact ((hVcont.measurable.comp fbF1_meas).sub
    (hVcont.measurable.comp (fbF1_meas.sub measurable_const))).div_const (4 / 5)

private lemma fbG0_bdd (x : ℝ) : fbG0 x ∈ Icc (-1 : ℝ) 1 :=
  ⟨pgbLoss_closedBall_ge zero_lt_one (by norm_num : (0 : ℝ) < 4 / 5) (Or.inl rfl) (1000 * x),
   pgbLoss_closedBall_le zero_lt_one (by norm_num : (0 : ℝ) < 4 / 5) (Or.inl rfl) (1000 * x)⟩

private lemma fbG1_bdd (x : ℝ) : fbG1 x ∈ Icc (-1 : ℝ) 1 :=
  ⟨pgbLoss_closedBall_ge zero_lt_one (by norm_num : (0 : ℝ) < 4 / 5) (Or.inl rfl) (x + 1 / 20),
   pgbLoss_closedBall_le zero_lt_one (by norm_num : (0 : ℝ) < 4 / 5) (Or.inl rfl) (x + 1 / 20)⟩

private lemma fb_integral_pgb_f0 : ∫ x, fbG0 x ∂fbMu ≤ 1 / 2499 := by
  have : IsProbabilityMeasure fbMu := fbMu_isProb
  have hg₀_int : Integrable fbG0 fbMu := Integrable.of_bound fbG0_meas.aestronglyMeasurable 1
    (ae_of_all fbMu fun x ↦ (Real.norm_eq_abs _).trans_le (abs_le.mpr (fbG0_bdd x)))
  let u₀ : ℝ → ℝ := fun x ↦ 1 - 2 * (Ioi (1 / 1250 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x
  have hu₀_int : Integrable u₀ fbMu :=
    (integrable_const 1).sub
      (((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul 2)
  have hpt₀ : ∀ x, fbG0 x ≤ u₀ x := fun x ↦ by
    dsimp only [u₀, fbG0]
    by_cases hx : 1 / 1250 < x
    · have hge : (4 / 5 : ℝ) ≤ (1000 * x) * 1 := by linarith
      have heq : pgbLoss fbZ (4 / 5) (fbF0 x) (eucl1Equiv 1) = -1 :=
        pgbLoss_closedBall_of_ge zero_lt_one (by norm_num) (Or.inl rfl) hge
      simp only [heq, Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
      norm_num
    · simp only [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx), mul_zero, sub_zero]
      exact (fbG0_bdd x).2
  have hmeas_ioi : (1249 / 2499 : ℝ) ≤ fbMu.real (Ioi (1 / 1250 : ℝ)) := by
    rw [show Ioi (1 / 1250 : ℝ) = (Iic (1 / 1250 : ℝ))ᶜ from Set.compl_Iic.symm,
      measureReal_compl measurableSet_Iic, probReal_univ, measureReal_def]
    dsimp only [fbMu]
    rw [TauCeti.Probability.logisticMeasure_Iic zero_lt_one 0 (1 / 1250), sub_zero, div_one,
      ENNReal.toReal_ofReal (Real.sigmoid_nonneg _), ← Real.sigmoid_neg, Real.sigmoid_def,
      neg_neg]
    have hexp_neg : (1249 / 1250 : ℝ) ≤ Real.exp (-1 / 1250) := by
      linarith [Real.add_one_le_exp (-1 / 1250 : ℝ)]
    have hexp_le : Real.exp (1 / 1250) ≤ 1250 / 1249 := by
      rw [show (1 / 1250 : ℝ) = -(-1 / 1250) by ring, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
    calc (1249 / 2499 : ℝ) = (1 + 1250 / 1249 : ℝ)⁻¹ := by norm_num
      _ ≤ (1 + Real.exp (1 / 1250))⁻¹ := inv_anti₀ (by positivity) (by linarith)
  calc ∫ x, fbG0 x ∂fbMu ≤ ∫ x, u₀ x ∂fbMu := integral_mono hg₀_int hu₀_int hpt₀
    _ = 1 - 2 * fbMu.real (Ioi (1 / 1250 : ℝ)) := by
        dsimp only [u₀]
        rw [integral_sub (integrable_const 1)
            (((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul 2),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
          show (fun x ↦ (Ioi (1 / 1250 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x) =
            (Ioi (1 / 1250 : ℝ)).indicator 1 from rfl,
          integral_indicator_one measurableSet_Ioi]
    _ ≤ 1 - 2 * (1249 / 2499) := by linarith
    _ = 1 / 2499 := by norm_num

private lemma fb_integral_pgb_f1 : (9 / 752 : ℝ) ≤ ∫ x, fbG1 x ∂fbMu := by
  have : IsProbabilityMeasure fbMu := fbMu_isProb
  have hg₁_int : Integrable fbG1 fbMu := Integrable.of_bound fbG1_meas.aestronglyMeasurable 1
    (ae_of_all fbMu fun x ↦ (Real.norm_eq_abs _).trans_le (abs_le.mpr (fbG1_bdd x)))
  let l₁ : ℝ → ℝ := fun x ↦
    (7 / 8 : ℝ) * (Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x -
      (Ioi (7 / 20 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x
  have hl₁_int : Integrable l₁ fbMu :=
    (((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul _).sub
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
  have hpt₁ : ∀ x, l₁ x ≤ fbG1 x := fun x ↦ by
    dsimp only [l₁, fbG1, fbF1, fbZ]
    by_cases hx0 : x ≤ 0
    · have hx_not : ¬ (7 / 20 : ℝ) < x := not_lt.mpr (by linarith)
      simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hx0),
        Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx_not), mul_one, sub_zero]
      exact pgbLoss_ball1_four_fifths_ge_seven_eighths (by linarith)
    · by_cases hx7 : x ≤ 7 / 20
      · have hx_not : ¬ (7 / 20 : ℝ) < x := not_lt.mpr hx7
        simp only [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hx0),
          Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx_not), mul_zero, sub_zero]
        exact pgbLoss_ball1_four_fifths_nonneg (by linarith)
      · have hx_gt : (7 / 20 : ℝ) < x := lt_of_not_ge hx7
        simp only [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hx0),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hx_gt), mul_zero, zero_sub]
        exact (fbG1_bdd x).1
  have hmeas_iic0 : fbMu.real (Iic (0 : ℝ)) = 1 / 2 := by
    rw [measureReal_def]
    dsimp only [fbMu]
    rw [TauCeti.Probability.logisticMeasure_Iic zero_lt_one 0 0, sub_zero, div_one,
      ENNReal.toReal_ofReal (Real.sigmoid_nonneg 0), Real.sigmoid_zero]
    norm_num
  have hmeas_ioi7 : fbMu.real (Ioi (7 / 20 : ℝ)) ≤ 20 / 47 := by
    rw [show Ioi (7 / 20 : ℝ) = (Iic (7 / 20 : ℝ))ᶜ from Set.compl_Iic.symm,
      measureReal_compl measurableSet_Iic, probReal_univ, measureReal_def]
    dsimp only [fbMu]
    rw [TauCeti.Probability.logisticMeasure_Iic zero_lt_one 0 (7 / 20), sub_zero, div_one,
      ENNReal.toReal_ofReal (Real.sigmoid_nonneg _), ← Real.sigmoid_neg, Real.sigmoid_def,
      neg_neg]
    have hexp7 : (27 / 20 : ℝ) ≤ Real.exp (7 / 20) := by
      linarith [Real.add_one_le_exp (7 / 20 : ℝ)]
    calc (1 + Real.exp (7 / 20))⁻¹ ≤ (47 / 20 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 20 / 47 := by norm_num
  have hl₁_eval : ∫ x, l₁ x ∂fbMu = (7 / 8 : ℝ) * fbMu.real (Iic 0) - fbMu.real (Ioi (7 / 20)) :=
    by
      dsimp only [l₁]
      rw [integral_sub (((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul _)
          ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi),
        integral_const_mul,
        show (fun x ↦ (Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x) = (Iic 0).indicator 1 from rfl,
        show (fun x ↦ (Ioi (7 / 20 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x) =
          (Ioi (7 / 20 : ℝ)).indicator 1 from rfl,
        integral_indicator_one measurableSet_Iic, integral_indicator_one measurableSet_Ioi]
  calc (9 / 752 : ℝ) = (7 / 8 : ℝ) * (1 / 2) - 20 / 47 := by norm_num
    _ ≤ (7 / 8 : ℝ) * fbMu.real (Iic 0) - fbMu.real (Ioi (7 / 20)) := by linarith
    _ = ∫ x, l₁ x ∂fbMu := hl₁_eval.symm
    _ ≤ ∫ x, fbG1 x ∂fbMu := integral_mono hl₁_int hg₁_int hpt₁

private lemma fb_rad_le {n : ℕ} (hn : 0 < n) :
    multivariatePopulationRademacherComplexity (Fin n) (fbMu.map id) fbClass ≤
      3004 / √(n : ℝ) := by
  have : IsProbabilityMeasure fbMu := fbMu_isProb
  rw [Measure.map_id]
  have hf₀_sq : Integrable (fun x ↦ fbF0 x 0 ^ 2) fbMu := by
    have heq : (fun x ↦ fbF0 x 0 ^ 2) = fun x : ℝ ↦ 1000000 * x ^ 2 := by
      ext x; change (1000 * x) ^ 2 = 1000000 * x ^ 2; ring
    rw [heq]
    exact (TauCeti.Probability.integrable_pow_logisticMeasure 0 1 2).const_mul _
  have hf₁_sq : Integrable (fun x ↦ fbF1 x 0 ^ 2) fbMu := by
    have heq : (fun x ↦ fbF1 x 0 ^ 2) = fun x : ℝ ↦ x ^ 2 + (1 / 10 : ℝ) * x + 1 / 400 := by
      ext x; change (x + 1 / 20) ^ 2 = x ^ 2 + (1 / 10) * x + 1 / 400; ring
    rw [heq]
    exact ((TauCeti.Probability.integrable_pow_logisticMeasure 0 1 2).add
      ((TauCeti.Probability.integrable_id_logisticMeasure 0 1).const_mul _)).add
      (integrable_const _)
  have hpair := multivariatePopulationRademacherComplexity_pair_le fbMu hn fbF0 fbF1 fbF0_meas
    fbF1_meas hf₀_sq hf₁_sq
  have hpi2 : Real.pi ^ 2 / 3 ≤ 16 / 3 := by
    have := Real.pi_lt_four
    nlinarith [Real.pi_pos]
  have h0_le : √(∫ x, fbF0 x 0 ^ 2 ∂fbMu) ≤ 3000 := by
    have heq : (fun x ↦ fbF0 x 0 ^ 2) = fun x : ℝ ↦ 1000000 * x ^ 2 := by
      ext x; change (1000 * x) ^ 2 = 1000000 * x ^ 2; ring
    rw [heq, integral_const_mul]
    dsimp only [fbMu]
    rw [TauCeti.Probability.integral_sq_logisticMeasure zero_lt_one 0,
      zero_pow (by norm_num), zero_add, one_pow, mul_one]
    calc √(1000000 * (Real.pi ^ 2 / 3)) ≤ √(1000000 * 9) := Real.sqrt_le_sqrt (by linarith)
      _ = 3000 := by
          rw [show (1000000 * 9 : ℝ) = 3000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1_le : √(∫ x, fbF1 x 0 ^ 2 ∂fbMu) ≤ 4 := by
    have heq : (fun x ↦ fbF1 x 0 ^ 2) = fun x : ℝ ↦ x ^ 2 + (1 / 10 : ℝ) * x + 1 / 400 := by
      ext x; change (x + 1 / 20) ^ 2 = x ^ 2 + (1 / 10) * x + 1 / 400; ring
    have h_int : ∫ x, fbF1 x 0 ^ 2 ∂fbMu = Real.pi ^ 2 / 3 + 1 / 400 := by
      have hint2 := TauCeti.Probability.integrable_pow_logisticMeasure 0 1 2
      have hint1 : Integrable (fun x : ℝ ↦ (1 / 10 : ℝ) * x) fbMu := by
        simpa only [id_eq] using
          (TauCeti.Probability.integrable_id_logisticMeasure 0 1).const_mul (1 / 10 : ℝ)
      have hadd1 := integral_add (hint2.add hint1) (integrable_const (1 / 400 : ℝ))
      have hadd2 := integral_add hint2 hint1
      simp only [Pi.add_apply] at hadd1 hadd2
      rw [heq]
      dsimp only [fbMu]
      rw [hadd1, hadd2, integral_const_mul,
        TauCeti.Probability.integral_sq_logisticMeasure zero_lt_one 0,
        TauCeti.Probability.integral_id_logisticMeasure zero_lt_one 0, integral_const,
        probReal_univ, smul_eq_mul]
      ring
    rw [h_int]
    calc √(Real.pi ^ 2 / 3 + 1 / 400) ≤ √16 := Real.sqrt_le_sqrt (by linarith)
      _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact hpair.trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

private lemma fb_excessRegret_ge {n : ℕ} (hn_ge : 600000 ≤ n) :
    (1 / 82 : ℝ) ≤
      ∫ ωs, excessRegret fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbClass (fbFhat n ωs)
        ∂(Measure.pi fun _ : Fin n ↦ fbMu) := by
  have : IsProbabilityMeasure fbMu := fbMu_isProb
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) hn_ge
  have hn_ge_real : (600000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  let Pn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ fbMu
  have hZ : HasBoundedFeasibleSet fbZ 1 := hasBoundedFeasibleSet_closedBall zero_lt_one
  have hY_bnd : HasUnitBoundedResponse fbMu (fun _ ↦ eucl1Equiv 1) :=
    Eventually.of_forall fun _ ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      simp
  have hvt : IsVertexTieBreakPolicy fbZ fbPi :=
    (isVertexTieBreakPolicy_def fbZ fbPi).mpr ⟨2, inferInstance, vPoly 1,
      vPoly_injective zero_lt_one, (closedBall_zero_extremePoints zero_lt_one).symm, rfl⟩
  have hπ_plug : IsPlugInPolicy fbZ fbPi := hvt.isPlugInPolicy hZ.1 hZ.2.1
  have hπ_meas : Measurable fbPi := hvt.measurable
  have hf_meas : ∀ f ∈ fbClass, Measurable f := by
    rintro f (rfl | rfl)
    · exact fbF0_meas
    · exact fbF1_meas
  have hemp₀_meas : Measurable (fun ωs : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i, fbG0 (ωs i)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      fbG0_meas.comp (measurable_pi_apply i))
  have hemp₁_meas : Measurable (fun ωs : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i, fbG1 (ωs i)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      fbG1_meas.comp (measurable_pi_apply i))
  have hfhat_meas : AEStronglyMeasurable
      (fun ωs ↦ expectedDecisionLoss fbMu id (fun _ ↦ eucl1Equiv 1) fbPi (fbFhat n ωs)) Pn := by
    have heq :
        (fun ωs : Fin n → ℝ ↦
          expectedDecisionLoss fbMu id (fun _ ↦ eucl1Equiv 1) fbPi (fbFhat n ωs)) =
        fun ωs ↦ if ((n : ℝ)⁻¹ * ∑ i, fbG0 (ωs i)) ≤ ((n : ℝ)⁻¹ * ∑ i, fbG1 (ωs i))
          then expectedDecisionLoss fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbF0
          else expectedDecisionLoss fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbF1 := by
      ext ωs; dsimp only [fbFhat]; split_ifs <;> rfl
    rw [heq]
    exact (Measurable.ite (measurableSet_le hemp₀_meas hemp₁_meas)
      measurable_const measurable_const).aestronglyMeasurable
  have hinf_le :
      sInf (expectedDecisionLoss fbMu id (fun _ ↦ eucl1Equiv 1) fbPi '' fbClass) ≤
        -(1 / 41 : ℝ) := by
    have hbd : BddBelow (expectedDecisionLoss fbMu id (fun _ ↦ eucl1Equiv 1) fbPi '' fbClass) :=
      ⟨-1, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ (abs_le.mp (abs_expectedDecisionLoss_le hZ measurable_id
        measurable_const hY_bnd hπ_plug hπ_meas (hf_meas f hf))).1⟩
    exact (csInf_le hbd (mem_image_of_mem _ (Or.inr rfl))).trans fb_expectedDecisionLoss_f1
  have hreg_f₀ : (1 / 41 : ℝ) ≤
      excessRegret fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbClass fbF0 := by
    rw [excessRegret_apply, fb_expectedDecisionLoss_f0]
    linarith
  have hgap : (1 / 100 : ℝ) < ∫ x, fbG1 x ∂fbMu - ∫ x, fbG0 x ∂fbMu := by
    linarith [fb_integral_pgb_f0, fb_integral_pgb_f1]
  have hhoeff_err :
      (1 - (-1 : ℝ)) * √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (n : ℝ))) ≤ 1 / 300 := by
    have hlog8 : Real.log (2 / (1 / 4 : ℝ)) ≤ 3 := by
      rw [show (2 / (1 / 4 : ℝ)) = 8 by norm_num]
      have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
        have h2 := Real.exp_one_gt_d9
        rw [show Real.exp (3 : ℝ) = Real.exp (((3 : ℕ) : ℝ) * 1) by norm_num, Real.exp_nat_mul]
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
        calc (8 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      exact (Real.log_le_log (by norm_num) hexp3).trans_eq (Real.log_exp 3)
    have hdiv : Real.log (2 / (1 / 4 : ℝ)) / (2 * (n : ℝ)) ≤ 1 / 360000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hlog8, hn_ge_real]
    have hsqrt : √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (n : ℝ))) ≤ 1 / 600 := by
      calc √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (n : ℝ))) ≤ √(1 / 360000) :=
            Real.sqrt_le_sqrt hdiv
        _ = 1 / 600 := by
            rw [show (1 / 360000 : ℝ) = (1 / 600) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  let A₀ : Set (Fin n → ℝ) :=
    {ωs | |empiricalExpectation ωs fbG0 - ∫ x, fbG0 x ∂fbMu| ≤ 1 / 300}
  let A₁ : Set (Fin n → ℝ) :=
    {ωs | |empiricalExpectation ωs fbG1 - ∫ x, fbG1 x ∂fbMu| ≤ 1 / 300}
  have hA₀_prob : 3 / 4 ≤ Pn.real A₀ := by
    have hh0 := measureReal_abs_empiricalExpectation_sub_integral_le_ge_hoeffding
      (P := fbMu) hn fbG0_meas (by norm_num : (-1 : ℝ) ≤ 1) (ae_of_all fbMu fbG0_bdd)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    refine (by norm_num : (3 / 4 : ℝ) ≤ 1 - 1 / 4).trans (hh0.trans (measureReal_mono ?_))
    intro ωs hωs
    simp only [Set.mem_ofPred_eq] at hωs ⊢
    exact hωs.trans hhoeff_err
  have hA₁_prob : 3 / 4 ≤ Pn.real A₁ := by
    have hh1' := measureReal_abs_empiricalExpectation_sub_integral_le_ge_hoeffding
      (P := fbMu) hn fbG1_meas (by norm_num : (-1 : ℝ) ≤ 1) (ae_of_all fbMu fbG1_bdd)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    refine (by norm_num : (3 / 4 : ℝ) ≤ 1 - 1 / 4).trans (hh1'.trans (measureReal_mono ?_))
    intro ωs hωs
    simp only [Set.mem_ofPred_eq] at hωs ⊢
    exact hωs.trans hhoeff_err
  have hm_A₀ : MeasurableSet A₀ :=
    measurableSet_le (continuous_abs.measurable.comp
      ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        fbG0_meas.comp (measurable_pi_apply i))).sub measurable_const)) measurable_const
  have hm_A₁ : MeasurableSet A₁ :=
    measurableSet_le (continuous_abs.measurable.comp
      ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        fbG1_meas.comp (measurable_pi_apply i))).sub measurable_const)) measurable_const
  have h_inter_prob : (1 / 2 : ℝ) ≤ Pn.real (A₀ ∩ A₁) := by
    have hsub : Pn.real (A₀ ∩ A₁)ᶜ ≤ Pn.real A₀ᶜ + Pn.real A₁ᶜ := by
      rw [Set.compl_inter]
      exact measureReal_union_le _ _
    rw [measureReal_compl hm_A₀, measureReal_compl hm_A₁, probReal_univ] at hsub
    have hcompl := measureReal_compl (μ := Pn) (hm_A₀.inter hm_A₁)
    rw [probReal_univ] at hcompl
    linarith [hA₀_prob, hA₁_prob, hsub, hcompl]
  have hfhat_mem : ∀ ωs, fbFhat n ωs ∈ fbClass := fun ωs ↦ by
    dsimp only [fbFhat]; split_ifs <;> simp [fbClass]
  have hreg_nn : ∀ ωs,
      0 ≤ excessRegret fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbClass (fbFhat n ωs) := fun ωs ↦
    excessRegret_nonneg fbMu id (fun _ ↦ eucl1Equiv 1) fbPi (fun g hg ↦ (abs_le.mp
      (abs_expectedDecisionLoss_le hZ measurable_id measurable_const hY_bnd hπ_plug hπ_meas
        (hf_meas g hg))).1) (hfhat_mem ωs)
  have hreg_int : Integrable
      (fun ωs ↦ excessRegret fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbClass (fbFhat n ωs)) Pn := by
    refine Integrable.of_bound
      ((hfhat_meas.sub aestronglyMeasurable_const) : AEStronglyMeasurable
        (fun ωs ↦ excessRegret fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbClass (fbFhat n ωs)) Pn)
      2 (ae_of_all Pn fun ωs ↦ ?_)
    have hle := excessRegret_le_two_mul_B fbMu id (fun _ ↦ eucl1Equiv 1) fbPi (fun g hg ↦
      abs_expectedDecisionLoss_le hZ measurable_id measurable_const hY_bnd hπ_plug hπ_meas
        (hf_meas g hg)) (hfhat_mem ωs)
    rw [Real.norm_eq_abs, abs_of_nonneg (hreg_nn ωs)]
    linarith
  have h_inter_reg : ∀ ωs ∈ A₀ ∩ A₁,
      (1 / 41 : ℝ) ≤ excessRegret fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbClass (fbFhat n ωs) := by
    rintro ωs ⟨hω₀, hω₁⟩
    simp only [A₀, A₁, Set.mem_ofPred_eq, abs_le] at hω₀ hω₁
    have hemp_lt : ((n : ℝ)⁻¹ * ∑ i : Fin n, fbG0 (ωs i)) <
        ((n : ℝ)⁻¹ * ∑ i : Fin n, fbG1 (ωs i)) := by
      have h0_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, fbG0 (ωs i) = empiricalExpectation ωs fbG0 := by
        rw [empiricalExpectation_def, Fintype.card_fin]
      have h1_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, fbG1 (ωs i) = empiricalExpectation ωs fbG1 := by
        rw [empiricalExpectation_def, Fintype.card_fin]
      rw [h0_eq, h1_eq]
      linarith [hω₀.2, hω₁.1, hgap]
    have hfhat_f₀ : fbFhat n ωs = fbF0 := by
      dsimp only [fbFhat]
      simp only [hemp_lt.le, ↓reduceIte]
    rw [hfhat_f₀]
    exact hreg_f₀
  have hind_le : ∀ ωs, (1 / 41 : ℝ) * (A₀ ∩ A₁).indicator (fun _ ↦ (1 : ℝ)) ωs ≤
      excessRegret fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbClass (fbFhat n ωs) := fun ωs ↦ by
    by_cases hωs : ωs ∈ A₀ ∩ A₁
    · simp only [Set.indicator_of_mem hωs, mul_one]
      exact h_inter_reg ωs hωs
    · simp only [Set.indicator_of_notMem hωs, mul_zero]
      exact hreg_nn ωs
  have hind_int : Integrable (fun ωs ↦ (1 / 41 : ℝ) * (A₀ ∩ A₁).indicator (fun _ ↦ (1 : ℝ)) ωs)
      Pn := ((integrable_const (1 : ℝ)).indicator (hm_A₀.inter hm_A₁)).const_mul _
  have h1 := integral_mono hind_int hreg_int hind_le
  rw [integral_const_mul,
    show (fun ωs ↦ (A₀ ∩ A₁).indicator (fun _ ↦ (1 : ℝ)) ωs) = (A₀ ∩ A₁).indicator 1 from rfl,
    integral_indicator_one (hm_A₀.inter hm_A₁)] at h1
  linarith [h1, h_inter_prob]

/-- Counterexample showing that holding the PGB bandwidth `h < 1 / L` fixed independently of `n`
prevents vanishing excess regret on both general and polyhedral feasible sets: on the 1D logistic
model (`μ = logisticMeasure 0 1`, `B = 1`, `L = 1`, `ν = 3`, `h = 4 / 5`) with a two-predictor
affine class `ℱ = {x ↦ 1000 * x, x ↦ x + 1 / 20}`, for every `C > 0` there exist arbitrarily large
`n` and a Borel-measurable empirical PGB minimizer `fhat` whose expected excess regret exceeds both
the general and polyhedral asymptotic bounds. -/
theorem errata_excessRegret_fixed_h_counterexample :
    ∀ C : ℝ, 0 < C →
      ∃ (n ν : ℕ) (_ : 0 < n) (B L h : ℝ)
        (ℱ : Set (ℝ → EuclideanSpace ℝ (Fin 1)))
        (E : ℝ → ℝ)
        (fhat : (Fin n → ℝ) → ℝ → EuclideanSpace ℝ (Fin 1)),
        let μ : Measure ℝ := TauCeti.Probability.logisticMeasure 0 1
        let X : ℝ → ℝ := id
        let Y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ eucl1Equiv 1
        let Z : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 B
        let π : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := polyhedralPolicy (vPoly B)
        IsProbabilityMeasure μ ∧
          HasBoundedFeasibleSet Z B ∧
          TauCeti.IsConvexPolyhedron Z ∧
          Measurable X ∧
          Measurable Y ∧
          HasUnitBoundedResponse μ Y ∧
          ℱ.Nonempty ∧
          @HasLipschitzLogCondDensity ℝ ℝ _ 1 μ
            (by
              have : IsProbabilityMeasure μ :=
                TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
              exact inferInstance)
            X Y ℱ L ∧
          HasBoundedVCLinearSubgraphDim ℱ ν ∧
          IsPlugInPolicy Z π ∧
          IsVertexTieBreakPolicy Z π ∧
          Measurable π ∧
          HasCountablePointwiseDenseVec ℱ ∧
          (∀ f ∈ ℱ, Measurable f) ∧
          Integrable (fun ω ↦ E (X ω)) μ ∧
          (∀ f ∈ ℱ, ∀ a, ‖f a‖ ≤ E a) ∧
          (∀ a, ∃ C, ∀ f ∈ ℱ, ‖f a‖ ≤ C) ∧
          Integrable (multivariateEmpiricalRademacherComplexity ℱ)
            (Measure.pi fun _ : Fin n ↦ μ.map X) ∧
          0 < h ∧ h < 1 / L ∧
          (∀ ωs, fhat ωs ∈ ℱ) ∧
          (∀ ωs, ∀ f ∈ ℱ,
            (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fhat ωs (X (ωs i))) (Y (ωs i)) ≤
              (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) ∧
          AEStronglyMeasurable
            (fun ωs ↦ expectedDecisionLoss μ X Y π (fhat ωs))
            (Measure.pi fun _ : Fin n ↦ μ) ∧
          C * (√(B ^ 3 * L *
            multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ) +
            B / √(n : ℝ)) <
            ∫ ωs, excessRegret μ X Y π ℱ (fhat ωs) ∂(Measure.pi fun _ : Fin n ↦ μ) ∧
          C * B * √((ν : ℝ) * Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1) / (n : ℝ)) <
            ∫ ωs, excessRegret μ X Y π ℱ (fhat ωs) ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  intro C hC
  let M₀ : ℕ := Nat.ceil (3005 * (164 * (C + 1)) ^ 2) + 1
  have hM₀_pos : 0 < M₀ := Nat.succ_pos _
  let n : ℕ := max 600000 (M₀ ^ 2)
  have hn_ge_600k : 600000 ≤ n := le_max_left _ _
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) hn_ge_600k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : IsProbabilityMeasure fbMu := fbMu_isProb
  have hZ : HasBoundedFeasibleSet fbZ 1 := hasBoundedFeasibleSet_closedBall zero_lt_one
  have hZpoly : TauCeti.IsConvexPolyhedron fbZ := closedBall_zero_isConvexPolyhedron 1
  have hY_bnd : HasUnitBoundedResponse fbMu (fun _ ↦ eucl1Equiv 1) :=
    Eventually.of_forall fun _ ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      simp
  have hf_meas : ∀ f ∈ fbClass, Measurable f := by
    rintro f (rfl | rfl)
    · exact fbF0_meas
    · exact fbF1_meas
  have hℱ_fin : fbClass.Finite := Set.Finite.insert _ (Set.finite_singleton _)
  have hvc : HasBoundedVCLinearSubgraphDim fbClass 3 := by
    classical
    refine hasBoundedVCLinearSubgraphDim_of_card_le_three ({fbF0, fbF1} : Finset _) ?_
      (by simp [fbClass])
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hvt : IsVertexTieBreakPolicy fbZ fbPi :=
    (isVertexTieBreakPolicy_def fbZ fbPi).mpr ⟨2, inferInstance, vPoly 1,
      vPoly_injective zero_lt_one, (closedBall_zero_extremePoints zero_lt_one).symm, rfl⟩
  have hπ_plug : IsPlugInPolicy fbZ fbPi := hvt.isPlugInPolicy hZ.1 hZ.2.1
  have hπ_meas : Measurable fbPi := hvt.measurable
  have hsep : HasCountablePointwiseDenseVec fbClass :=
    HasCountablePointwiseDenseVec.of_countable hℱ_fin.countable
  have hE_int : Integrable (fun ω ↦ fbEnv (id ω)) fbMu :=
    ((TauCeti.Probability.integrable_id_logisticMeasure 0 1).abs.const_mul 1000).add
      (integrable_const 1)
  have hf_env : ∀ f ∈ fbClass, ∀ a, ‖f a‖ ≤ fbEnv a := by
    rintro f (rfl | rfl) a
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      change |1000 * a| ≤ 1000 * |a| + 1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
      linarith
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      change |a + 1 / 20| ≤ 1000 * |a| + 1
      calc |a + 1 / 20| ≤ |a| + |1 / 20| := abs_add_le a (1 / 20)
        _ = |a| + 1 / 20 := by norm_num
        _ ≤ 1000 * |a| + 1 := by linarith [abs_nonneg a]
  have hfhat_mem : ∀ ωs, fbFhat n ωs ∈ fbClass := fun ωs ↦ by
    dsimp only [fbFhat]; split_ifs <;> simp [fbClass]
  have hfhat_min : ∀ ωs, ∀ f ∈ fbClass,
      (n : ℝ)⁻¹ * ∑ i, pgbLoss fbZ (4 / 5) (fbFhat n ωs (id (ωs i))) (eucl1Equiv 1) ≤
        (n : ℝ)⁻¹ * ∑ i, pgbLoss fbZ (4 / 5) (f (id (ωs i))) (eucl1Equiv 1) := by
    intro ωs f hf
    dsimp only [fbFhat]
    split_ifs with hle
    · rcases hf with rfl | rfl
      · exact le_rfl
      · exact hle
    · rcases hf with rfl | rfl
      · exact (not_le.mp hle).le
      · exact le_rfl
  have hemp₀_meas : Measurable (fun ωs : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i, fbG0 (ωs i)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      fbG0_meas.comp (measurable_pi_apply i))
  have hemp₁_meas : Measurable (fun ωs : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i, fbG1 (ωs i)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      fbG1_meas.comp (measurable_pi_apply i))
  have hfhat_meas : AEStronglyMeasurable
      (fun ωs ↦ expectedDecisionLoss fbMu id (fun _ ↦ eucl1Equiv 1) fbPi (fbFhat n ωs))
      (Measure.pi fun _ : Fin n ↦ fbMu) := by
    have heq :
        (fun ωs : Fin n → ℝ ↦
          expectedDecisionLoss fbMu id (fun _ ↦ eucl1Equiv 1) fbPi (fbFhat n ωs)) =
        fun ωs ↦ if ((n : ℝ)⁻¹ * ∑ i, fbG0 (ωs i)) ≤ ((n : ℝ)⁻¹ * ∑ i, fbG1 (ωs i))
          then expectedDecisionLoss fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbF0
          else expectedDecisionLoss fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbF1 := by
      ext ωs; dsimp only [fbFhat]; split_ifs <;> rfl
    rw [heq]
    exact (Measurable.ite (measurableSet_le hemp₀_meas hemp₁_meas)
      measurable_const measurable_const).aestronglyMeasurable
  have hM₀_le_sqrt : (M₀ : ℝ) ≤ √(n : ℝ) := by
    have hsq : (M₀ : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast le_max_right (600000 : ℕ) (M₀ ^ 2)
    calc (M₀ : ℝ) = √((M₀ : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg M₀)).symm
      _ ≤ √(n : ℝ) := Real.sqrt_le_sqrt hsq
  have hM₀_ge : 3005 * (164 * (C + 1)) ^ 2 ≤ (M₀ : ℝ) := by
    have hceil := Nat.le_ceil (3005 * (164 * (C + 1)) ^ 2)
    have hle : (Nat.ceil (3005 * (164 * (C + 1)) ^ 2) : ℝ) ≤ M₀ := by
      dsimp [M₀]; exact_mod_cast Nat.le_succ _
    exact hceil.trans hle
  have hrad_nn : 0 ≤ multivariatePopulationRademacherComplexity (Fin n) (fbMu.map id) fbClass := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [Measure.map_id, multivariatePopulationRademacherComplexity_def]
    refine integral_nonneg fun x ↦ multivariateEmpiricalRademacherComplexity_nonneg
      ⟨1000 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |x i|) + 1, ?_⟩
    rintro f hf i
    refine (hf_env f hf (x i)).trans ?_
    dsimp [fbEnv]
    have hsup := Finset.le_sup' (fun j : Fin n ↦ |x j|) (Finset.mem_univ i)
    nlinarith
  have h_lhs_ge := fb_excessRegret_ge hn_ge_600k
  have hrad_le := fb_rad_le hn
  have h1 : C * √((1 : ℝ) ^ 3 * 1 *
      multivariatePopulationRademacherComplexity (Fin n) (fbMu.map id) fbClass) < 1 / 164 := by
    have hlt : 3004 / √(n : ℝ) < 1 / (164 * C) ^ 2 := by
      have hinv : 1 / √(n : ℝ) ≤ 1 / (3005 * (164 * (C + 1)) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (hM₀_ge.trans hM₀_le_sqrt)
      have hlt2 : 3004 / (3005 * (164 * (C + 1)) ^ 2) < 1 / (164 * C) ^ 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg C]
      calc 3004 / √(n : ℝ) = 3004 * (1 / √(n : ℝ)) := by ring
        _ ≤ 3004 * (1 / (3005 * (164 * (C + 1)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = 3004 / (3005 * (164 * (C + 1)) ^ 2) := by ring
        _ < 1 / (164 * C) ^ 2 := hlt2
    have hsqrt : √((1 : ℝ) ^ 3 * 1 *
        multivariatePopulationRademacherComplexity (Fin n) (fbMu.map id) fbClass) <
        1 / (164 * C) := by
      calc √((1 : ℝ) ^ 3 * 1 *
            multivariatePopulationRademacherComplexity (Fin n) (fbMu.map id) fbClass)
          ≤ √(3004 / √(n : ℝ)) := Real.sqrt_le_sqrt (by simpa using hrad_le)
        _ < √(1 / (164 * C) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
        _ = 1 / (164 * C) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
    calc C * √((1 : ℝ) ^ 3 * 1 *
          multivariatePopulationRademacherComplexity (Fin n) (fbMu.map id) fbClass)
        < C * (1 / (164 * C)) := mul_lt_mul_of_pos_left hsqrt hC
      _ = 1 / 164 := by field_simp [hC.ne']
  have h2 : C * ((1 : ℝ) / √(n : ℝ)) < 1 / 164 := by
    have h164 : (164 * (C + 1)) ≤ √(n : ℝ) := by
      have : 164 * (C + 1) ≤ 3005 * (164 * (C + 1)) ^ 2 := by nlinarith [hC]
      exact this.trans (hM₀_ge.trans hM₀_le_sqrt)
    have hdiv : 1 / √(n : ℝ) < 1 / (164 * C) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith [h164])
    calc C * ((1 : ℝ) / √(n : ℝ)) < C * (1 / (164 * C)) := mul_lt_mul_of_pos_left hdiv hC
      _ = 1 / 164 := by field_simp [hC.ne']
  have hbound1 :
      C * (√((1 : ℝ) ^ 3 * 1 *
          multivariatePopulationRademacherComplexity (Fin n) (fbMu.map id) fbClass) +
        (1 : ℝ) / √(n : ℝ)) <
        ∫ ωs, excessRegret fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbClass (fbFhat n ωs)
          ∂(Measure.pi fun _ : Fin n ↦ fbMu) := by
    linarith [h_lhs_ge, h1, h2]
  have hbound2 :
      C * 1 * √((3 : ℕ) * Real.log (((fbZ.extremePoints ℝ).ncard : ℝ) + 1) / (n : ℝ)) <
        ∫ ωs, excessRegret fbMu id (fun _ ↦ eucl1Equiv 1) fbPi fbClass (fbFhat n ωs)
          ∂(Measure.pi fun _ : Fin n ↦ fbMu) := by
    have hncard : (fbZ.extremePoints ℝ).ncard = 2 := by
      dsimp only [fbZ]
      rw [closedBall_zero_extremePoints zero_lt_one,
        Set.ncard_range_of_injective (vPoly_injective zero_lt_one), Nat.card_fin]
    have hlog3 : Real.log (((fbZ.extremePoints ℝ).ncard : ℝ) + 1) ≤ 2 := by
      rw [hncard]; norm_num
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hdiv : ((3 : ℕ) : ℝ) * Real.log (((fbZ.extremePoints ℝ).ncard : ℝ) + 1) / (n : ℝ) <
        1 / (164 * C) ^ 2 := by
      have h1_le_M₀ : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀_pos
      have hM₀_le_n : (M₀ : ℝ) ≤ (n : ℝ) := by
        have hsq_le : (M₀ : ℝ) ≤ (M₀ : ℝ) ^ 2 := by nlinarith
        have hsq_n : (M₀ : ℝ) ^ 2 ≤ (n : ℝ) := by
          exact_mod_cast le_max_right (600000 : ℕ) (M₀ ^ 2)
        exact hsq_le.trans hsq_n
      have hle_num : ((3 : ℕ) : ℝ) * Real.log (((fbZ.extremePoints ℝ).ncard : ℝ) + 1) ≤ 6 := by
        norm_num; linarith
      calc ((3 : ℕ) : ℝ) * Real.log (((fbZ.extremePoints ℝ).ncard : ℝ) + 1) / (n : ℝ)
          ≤ 6 / (n : ℝ) := div_le_div_of_nonneg_right hle_num hn_pos.le
        _ ≤ 6 / (3005 * (164 * (C + 1)) ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (hM₀_ge.trans hM₀_le_n)
        _ < 1 / (164 * C) ^ 2 := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg C]
    have hsqrt : √(((3 : ℕ) : ℝ) * Real.log (((fbZ.extremePoints ℝ).ncard : ℝ) + 1) / (n : ℝ)) <
        1 / (164 * C) := by
      calc √(((3 : ℕ) : ℝ) * Real.log (((fbZ.extremePoints ℝ).ncard : ℝ) + 1) / (n : ℝ))
          < √(1 / (164 * C) ^ 2) := Real.sqrt_lt_sqrt (by
            refine div_nonneg (mul_nonneg (by positivity) ?_) hn_pos.le
            exact Real.log_nonneg (by linarith)) hdiv
        _ = 1 / (164 * C) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
    have hlt_rhs :
        C * 1 * √(((3 : ℕ) : ℝ) * Real.log (((fbZ.extremePoints ℝ).ncard : ℝ) + 1) / (n : ℝ)) <
          1 / 82 := by
      calc C * 1 * √(((3 : ℕ) : ℝ) * Real.log (((fbZ.extremePoints ℝ).ncard : ℝ) + 1) / (n : ℝ))
          < C * 1 * (1 / (164 * C)) := by
            rw [mul_one]; exact mul_lt_mul_of_pos_left hsqrt hC
        _ = 1 / 164 := by field_simp [hC.ne']
        _ < 1 / 82 := by norm_num
    exact hlt_rhs.trans_le h_lhs_ge
  have hrad_int : Integrable (multivariateEmpiricalRademacherComplexity fbClass)
      (Measure.pi fun _ : Fin n ↦ fbMu.map id) :=
    integrable_multivariateEmpiricalRademacherComplexity_of_envelope measurable_id hsep hf_meas
      hE_int hf_env
  refine ⟨n, 3, hn, 1, 1, 4 / 5, fbClass, fbEnv, fbFhat n, fbMu_isProb, hZ, hZpoly,
    measurable_id, measurable_const, hY_bnd, ⟨fbF0, Or.inl rfl⟩, ?_, hvc, hπ_plug, hvt, hπ_meas,
    hsep, hf_meas, hE_int, hf_env, (fun a ↦ ⟨fbEnv a, fun f hf ↦ hf_env f hf a⟩), hrad_int,
    by norm_num, by norm_num, hfhat_mem, hfhat_min, hfhat_meas, hbound1, hbound2⟩
  convert fb_condDensity

end CounterexampleFixedBandwidth

end Papers.arxiv_2402_03256

end
