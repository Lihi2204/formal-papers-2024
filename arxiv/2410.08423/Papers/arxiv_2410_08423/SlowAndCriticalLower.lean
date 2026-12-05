module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngwoo Kwon, Qian Qin, Guanyang Wang,
   Yuchen Wei, "A phase transition in sampling from Restricted Boltzmann Machines",
   arXiv:2410.08423, https://arxiv.org/abs/2410.08423, DOI: https://doi.org/10.1214/25-aap2265.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08423.DynamicSystem
public import Papers.arxiv_2410_08423.RBMAndHoeffding

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential Slow Mixing Below Criticality and Polynomial Lower Bound at Criticality

Lower bounds on total-variation convergence and mixing time of the homogeneous RBM auxiliary
binomial Markov chain `gibbsKernel c n` (`K_{c,n}`) in the supercritical interaction regime
`c < cStar` and at the critical threshold `c = cStar` of `arXiv:2410.08423` under standard Lean
axioms:

1. **Exponential Slow Mixing Below Criticality** (`Section 4`): when `c < cStar`, the fixed point
   `fixedPoint c` (`x_c^*`) is linearly repelling (`(m_c)'(x_c^*) < -1`), so trajectories started
   in `[0, x_c^* - ε]` and `[x_c^* + ε, 1]` oscillate between opposite basins with exponentially
   small escape probability, yielding `exists_slow_mixing_tv_lower` and `tau_slow_mixing`.
2. **Polynomial Lower Bound at Criticality** (`Section 5.1` and `Appendix B.2.1`): at `c = cStar`,
   combining two-step Hoeffding concentration (`gibbsKernel_sq_abs_ge_le`) with non-expansiveness
   of `(dynMap cStar)^[2]` gives `gibbsKernel_cStar_even_abs_ge_le`. Pairing this with `1 / (2 t)`
   repulsion on `criticalNhds` bounds crossings from `min(Ω_n ∩ N)` and `max(Ω_n ∩ N)`
   (`gibbsKernel_cStar_even_min_max_tail_le`), yielding `eventually_critical_even_tv_ge_quarter`
   and `tau_critical_lower`.

## Main declarations

- `Papers.arxiv_2410_08423.exists_slow_mixing_tv_lower`, `tau_slow_mixing`
- `Papers.arxiv_2410_08423.gibbsKernel_sq_abs_ge_le`, `gibbsKernel_cStar_even_abs_ge_le`
- `Papers.arxiv_2410_08423.criticalNhdsRadius`, `criticalNhds`, `omegaCriticalNhds`,
  `omegaCriticalNhds_min_max_of_gt`, `eventually_omegaCriticalNhds_min_max`
- `Papers.arxiv_2410_08423.gibbsKernel_cStar_even_min_ge_fixedPoint_le`,
  `gibbsKernel_cStar_even_max_le_fixedPoint_le`, `gibbsKernel_cStar_even_min_max_tail_le`
- `Papers.arxiv_2410_08423.eventually_critical_even_tv_ge_quarter`, `tau_critical_lower`

## Source correspondence

- `RBMv0.tex` (`arXiv:2410.08423v1`):
  - `\label{sec:smallc}`, `\label{ine:exp}` (lines 461–559):
    `exists_slow_mixing_tv_lower`.
  - `\label{eq:slowmix}` (lines 249–252, 561–569): `tau_slow_mixing`.
  - `\label{lem:k2t}`, `\label{app:criticalc-proofs}` (lines 582–589,
    1639–1679): `gibbsKernel_sq_abs_ge_le`, `gibbsKernel_cStar_even_abs_ge_le`.
  - `\label{lem:s-+}` (lines 594–626): `criticalNhdsRadius`, `criticalNhds`, `omegaCriticalNhds`,
    `omegaCriticalNhds_min_max_of_gt`, `eventually_omegaCriticalNhds_min_max`,
    `gibbsKernel_cStar_even_min_ge_fixedPoint_le`, `gibbsKernel_cStar_even_max_le_fixedPoint_le`,
    `gibbsKernel_cStar_even_min_max_tail_le`.
  - `\label{pro:exp-critical}` (lines 629–658): `eventually_critical_even_tv_ge_quarter`.
  - `\label{eq:thresholdmix}` (lines 255–258, 660–667): `tau_critical_lower`.

## Formalization notes

All definitions and statements hold verbatim as printed in `RBMv0.tex`.
-/

public section

namespace Papers.arxiv_2410_08423

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Finite-state Markov kernel transition and total-variation helpers -/

private instance instIsMarkovKernelKernelPow {S : Type*} [MeasurableSpace S]
    (K : Kernel S S) [IsMarkovKernel K] (t : ℕ) : IsMarkovKernel (K ^ t) :=
  Nat.rec (inferInstanceAs (IsMarkovKernel Kernel.id))
    (fun t _ ↦ by rw [← Nat.add_one, Nat.add_comm, Kernel.pow_add, pow_one]; infer_instance) t

private lemma kernel_pow_zero_apply {S : Type*} [MeasurableSpace S]
    (K : Kernel S S) (x : S) : (K ^ 0) x = Measure.dirac x := by
  rw [pow_zero]; change Kernel.id x = _; rw [Kernel.id_apply]
private lemma kernel_pow_succ_apply {S : Type*} [MeasurableSpace S]
    (K : Kernel S S) (t : ℕ) (x : S) : (K ^ (t + 1)) x = K ∘ₘ ((K ^ t) x) := by
  rw [Nat.add_comm, Kernel.pow_add, pow_one, Kernel.comp_apply]
private lemma dirac_measureReal_of_notMem {S : Type*} [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (x : S) {B : Set S} (hx : x ∉ B) :
    (Measure.dirac x).real B = 0 := by
  rw [Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_of_notMem hx, ENNReal.toReal_zero]
private lemma comp_measureReal_eq_sum {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (M : Kernel S S) [IsMarkovKernel M]
    (μ : Measure S) [IsFiniteMeasure μ] (B : Set S) :
    (M ∘ₘ μ).real B = ∑ y : S, μ.real {y} * (M y).real B := by
  rw [Measure.real,
    Measure.bind_apply MeasurableSet.of_discrete (Kernel.measurable _).aemeasurable,
    lintegral_fintype,
    ENNReal.toReal_sum fun y _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [ENNReal.toReal_mul, mul_comm]; rfl

private lemma comp_measureReal_le_add_compl {S : Type*} [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (M : Kernel S S) [IsMarkovKernel M]
    (μ : Measure S) [IsProbabilityMeasure μ] {A B : Set S} {δ : ℝ} (hδ : 0 ≤ δ)
    (hAB : ∀ y ∈ A, (M y).real B ≤ δ) :
    (M ∘ₘ μ).real B ≤ δ + μ.real Aᶜ := by
  classical
  let _ := Fintype.ofFinite S
  rw [comp_measureReal_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : S ↦ y ∈ A)]
  have h1 : (∑ y ∈ Finset.univ.filter (fun y : S ↦ y ∈ A), μ.real {y} * (M y).real B) ≤ δ :=
    (Finset.sum_le_sum fun y hy ↦
      mul_le_mul_of_nonneg_left (hAB y (Finset.mem_filter.mp hy).2) measureReal_nonneg).trans
      ((Finset.sum_mul _ _ _).symm.trans_le
        ((mul_le_mul_of_nonneg_right
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg) hδ).trans_eq
          (by rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul])))
  have h2 :
      (∑ y ∈ Finset.univ.filter (fun y : S ↦ y ∉ A), μ.real {y} * (M y).real B) ≤ μ.real Aᶜ :=
    (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      ((measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ) measureReal_nonneg).trans_eq
      (by simp only [mul_one, sum_measureReal_singleton]; congr 1; ext y; simp)
  linarith

private lemma one_sub_compl_le_two_mul_sup_probTvDist {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (μ : S → Measure S)
    [∀ x, IsProbabilityMeasure (μ x)] (π : Measure S) [IsProbabilityMeasure π]
    (x₁ x₂ : S) {E₁ E₂ : Set S} (hdisj : E₁ ⊆ E₂ᶜ) :
    1 - (μ x₁).real E₁ᶜ - (μ x₂).real E₂ᶜ ≤
      2 * Finset.univ.sup' Finset.univ_nonempty (fun x : S ↦ probTvDist (μ x) π) := by
  have hsup1 := Finset.le_sup' (fun x : S ↦ probTvDist (μ x) π) (Finset.mem_univ x₁)
  have hsup2 := Finset.le_sup' (fun x : S ↦ probTvDist (μ x) π) (Finset.mem_univ x₂)
  have htri : probTvDist (μ x₁) (μ x₂) ≤ probTvDist (μ x₁) π + probTvDist (μ x₂) π :=
    (probTvDist_triangle (μ x₁) π (μ x₂)).trans_eq (by rw [probTvDist_comm π (μ x₂)])
  have hev : (μ x₁).real E₁ - (μ x₂).real E₁ ≤ probTvDist (μ x₁) (μ x₂) :=
    (le_abs_self _).trans
      (abs_measureReal_sub_le_probTvDist (μ x₁) (μ x₂) MeasurableSet.of_discrete)
  have hc1 : (μ x₁).real E₁ᶜ = 1 - (μ x₁).real E₁ :=
    probReal_compl_eq_one_sub MeasurableSet.of_discrete
  have hc2 : (μ x₂).real E₁ ≤ (μ x₂).real E₂ᶜ := measureReal_mono hdisj
  linarith

/-! ### 2. Exponential slow mixing when `c < cStar` -/

private lemma exists_repelling_interval_of_lt_cStar {c : ℝ} (hc : c < cStar) :
    ∃ κ > 1, ∃ ε > 0,
      ε < fixedPoint c ∧ ε < 1 - fixedPoint c ∧
      (∀ y : ℝ, fixedPoint c + ε ≤ y → dynMap c y ≤ fixedPoint c - κ * ε) ∧
      (∀ y : ℝ, y ≤ fixedPoint c - ε → fixedPoint c + κ * ε ≤ dynMap c y) := by
  have hc_neg : c < 0 := hc.trans cStar_neg; let x₀ := fixedPoint c
  obtain ⟨hx₀0, hx₀1⟩ := fixedPoint_mem_Ioo c
  have hd_lt : deriv (dynMap c) x₀ < -1 := deriv_dynMap_fixedPoint_lt_neg_one hc
  let κ : ℝ := (1 - deriv (dynMap c) x₀) / 2; have hκ_gt1 : 1 < κ := by dsimp [κ]; linarith
  have hcont : Continuous (deriv (dynMap c)) := by rw [funext (deriv_dynMap c)]; fun_prop
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x₀))
    ((-1 - deriv (dynMap c) x₀) / 2) (by linarith)
  let ε : ℝ := min (δ₁ / 2) (min (x₀ / 2) ((1 - x₀) / 2))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hε_x₀ : ε < x₀ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hε_1x₀ : ε < 1 - x₀ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hderiv_le : ∀ z ∈ Set.Icc (x₀ - ε) (x₀ + ε), deriv (dynMap c) z ≤ -κ := fun z hz ↦ by
    have hε_δ : ε ≤ δ₁ / 2 := min_le_left _ _
    have hlt := hδ₁ (show dist z x₀ < δ₁ by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    rw [Real.dist_eq, abs_lt] at hlt; dsimp [κ]; linarith
  have hmvt : ∀ a b : ℝ, x₀ - ε ≤ a → b ≤ x₀ + ε → a ≤ b →
      dynMap c b - dynMap c a ≤ -κ * (b - a) := fun a b ha hb hab ↦
    (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le (continuous_dynMap c).continuousOn
      (fun z _ ↦ (hasDerivAt_dynMap c z).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ hderiv_le z ⟨by linarith [(interior_subset hz).1],
        by linarith [(interior_subset hz).2]⟩)
      a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  have hanti : Antitone (dynMap c) := (dynMap_strictAnti_of_neg hc_neg).antitone
  have hfp : dynMap c x₀ = x₀ := dynMap_fixedPoint c
  refine ⟨κ, hκ_gt1, ε, hε_pos, hε_x₀, hε_1x₀, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · linarith [hmvt x₀ (x₀ + ε) (by linarith) le_rfl (by linarith), hanti hy]
  · linarith [hmvt (x₀ - ε) x₀ le_rfl (by linarith) (by linarith), hanti hy]

/-- When `c < cStar`, there exists `ψ_c > 0` such that for all `n ≥ 1` and `t ≥ 0`,
`max_{x ∈ Ω_n} ‖K_{c,n}^t(x, ·) - π_{c,n}‖_{TV} ≥ 1/2 - 2 t exp(-ψ_c n)` (`Proposition 8`). -/
theorem exists_slow_mixing_tv_lower {c : ℝ} (hc : c < cStar) :
    ∃ ψ_c > 0, ∀ n : ℕ, 0 < n → ∀ t : ℕ,
      1 / 2 - 2 * (t : ℝ) * Real.exp (-ψ_c * (n : ℝ)) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun x : OmegaState n ↦
          probTvDist ((gibbsKernel c n ^ t) x) (gibbsStationary c n)) := by
  obtain ⟨κ, hκ_gt1, ε, hε_pos, hε_x₀, hε_1x₀, hmap_plus, hmap_minus⟩ :=
    exists_repelling_interval_of_lt_cStar hc
  let x₀ := fixedPoint c
  let ψ_c : ℝ := 2 * (κ - 1) ^ 2 * ε ^ 2
  have hκ1_pos : 0 < κ - 1 := sub_pos.mpr hκ_gt1
  have hψ_pos : 0 < ψ_c := by dsimp [ψ_c]; positivity
  refine ⟨ψ_c, hψ_pos, fun n hn t ↦ ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let K := gibbsKernel c n; let π := gibbsStationary c n
  let x_minus : OmegaState n := ofFinGrid n 0
  let x_plus : OmegaState n := ofFinGrid n ⟨n, Nat.lt_succ_self n⟩
  let A_minus : Set (OmegaState n) := {z | (z : ℝ) ≤ x₀ - ε}
  let A_plus : Set (OmegaState n) := {z | x₀ + ε ≤ (z : ℝ)}
  let δ : ℝ := 2 * Real.exp (-ψ_c * (n : ℝ))
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hexp_eq : -2 * (n : ℝ) * ((κ - 1) * ε) ^ 2 = -ψ_c * (n : ℝ) := by dsimp [ψ_c]; ring
  have hstep_plus : ∀ y ∈ A_plus, (K y).real A_minusᶜ ≤ δ := fun y hy ↦ by
    have hsub : A_minusᶜ ⊆ {z : OmegaState n | (κ - 1) * ε ≤ |(z : ℝ) - dynMap c y|} := by
      intro z hz; change ¬ ((z : ℝ) ≤ x₀ - ε) at hz
      exact (by linarith [not_le.mp hz, hmap_plus (y : ℝ) hy] :
        (κ - 1) * ε ≤ (z : ℝ) - dynMap c y).trans (le_abs_self _)
    exact (measureReal_mono hsub).trans
      ((gibbsKernel_abs_ge_le hn c y (mul_pos hκ1_pos hε_pos).le).trans_eq
        (by dsimp [δ]; rw [hexp_eq]))
  have hstep_minus : ∀ y ∈ A_minus, (K y).real A_plusᶜ ≤ δ := fun y hy ↦ by
    have hsub : A_plusᶜ ⊆ {z : OmegaState n | (κ - 1) * ε ≤ |(z : ℝ) - dynMap c y|} := by
      intro z hz; change ¬ (x₀ + ε ≤ (z : ℝ)) at hz
      exact (by linarith [not_le.mp hz, hmap_minus (y : ℝ) hy] :
        (κ - 1) * ε ≤ -((z : ℝ) - dynMap c y)).trans (neg_le_abs _)
    exact (measureReal_mono hsub).trans
      ((gibbsKernel_abs_ge_le hn c y (mul_pos hκ1_pos hε_pos).le).trans_eq
        (by dsimp [δ]; rw [hexp_eq]))
  let P : ℕ → ℝ := fun m ↦
    if Even m then ((K ^ m) x_minus).real A_minusᶜ + ((K ^ m) x_plus).real A_plusᶜ
    else ((K ^ m) x_minus).real A_plusᶜ + ((K ^ m) x_plus).real A_minusᶜ
  have hP_le : ∀ m : ℕ, P m ≤ 4 * (m : ℝ) * Real.exp (-ψ_c * (n : ℝ)) := fun m ↦ by
    induction m with
    | zero =>
      have hx_minus_mem : x_minus ∈ A_minus := by
        change ((ofFinGrid n 0 : OmegaState n) : ℝ) ≤ x₀ - ε
        simp only [coe_ofFinGrid, Fin.val_zero, CharP.cast_eq_zero, zero_div]; linarith
      have hx_plus_mem : x_plus ∈ A_plus := by
        change x₀ + ε ≤ ((ofFinGrid n ⟨n, Nat.lt_succ_self n⟩ : OmegaState n) : ℝ)
        simp only [coe_ofFinGrid, div_self hn0]; linarith
      have h0m : ((K ^ 0) x_minus).real A_minusᶜ = 0 := by
        rw [kernel_pow_zero_apply]
        exact dirac_measureReal_of_notMem _ (Set.notMem_compl_iff.mpr hx_minus_mem)
      have h0p : ((K ^ 0) x_plus).real A_plusᶜ = 0 := by
        rw [kernel_pow_zero_apply]
        exact dirac_measureReal_of_notMem _ (Set.notMem_compl_iff.mpr hx_plus_mem)
      dsimp [P]; rw [h0m, h0p]; norm_num
    | succ m ih =>
      by_cases hm : Even m
      · have hm1 : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
        have h1 : ((K ^ (m + 1)) x_minus).real A_plusᶜ ≤ δ + ((K ^ m) x_minus).real A_minusᶜ := by
          rw [kernel_pow_succ_apply]
          exact comp_measureReal_le_add_compl K ((K ^ m) x_minus) hδ_nn hstep_minus
        have h2 : ((K ^ (m + 1)) x_plus).real A_minusᶜ ≤ δ + ((K ^ m) x_plus).real A_plusᶜ := by
          rw [kernel_pow_succ_apply]
          exact comp_measureReal_le_add_compl K ((K ^ m) x_plus) hδ_nn hstep_plus
        dsimp [P] at ih ⊢; rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h] at ih
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm1]; push_cast; dsimp [δ] at h1 h2; linarith
      · have hm1 : Even (m + 1) := Nat.even_add_one.mpr hm
        have h1 : ((K ^ (m + 1)) x_minus).real A_minusᶜ ≤ δ + ((K ^ m) x_minus).real A_plusᶜ := by
          rw [kernel_pow_succ_apply]
          exact comp_measureReal_le_add_compl K ((K ^ m) x_minus) hδ_nn hstep_plus
        have h2 : ((K ^ (m + 1)) x_plus).real A_plusᶜ ≤ δ + ((K ^ m) x_plus).real A_minusᶜ := by
          rw [kernel_pow_succ_apply]
          exact comp_measureReal_le_add_compl K ((K ^ m) x_plus) hδ_nn hstep_minus
        dsimp [P] at ih ⊢; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm] at ih
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hm1 h]; push_cast; dsimp [δ] at h1 h2; linarith
  have hPt := hP_le t
  by_cases ht_even : Even t
  · have hdisj : A_minus ⊆ A_plusᶜ := fun z hz hzp ↦ by
      change (z : ℝ) ≤ x₀ - ε at hz; change x₀ + ε ≤ (z : ℝ) at hzp; linarith
    have htv := one_sub_compl_le_two_mul_sup_probTvDist (fun x ↦ (K ^ t) x) π x_minus x_plus hdisj
    dsimp [P] at hPt; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_even h] at hPt; linarith
  · have hdisj : A_plus ⊆ A_minusᶜ := fun z hz hzm ↦ by
      change x₀ + ε ≤ (z : ℝ) at hz; change (z : ℝ) ≤ x₀ - ε at hzm; linarith
    have htv := one_sub_compl_le_two_mul_sup_probTvDist (fun x ↦ (K ^ t) x) π x_minus x_plus hdisj
    dsimp [P] at hPt; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_even] at hPt; linarith

/-- Exponential mixing-time lower bound when `c < cStar`: there exists `ψ_c > 0` such that
`exp(ψ_c n) / 8 ≤ τ(K_{c,n})` for all `n ≥ 1` (`Theorem 2`). -/
theorem tau_slow_mixing {c : ℝ} (hc : c < cStar) :
    ∃ ψ_c > 0, ∀ n : ℕ, 1 ≤ n →
      Real.exp (ψ_c * (n : ℝ)) / 8 ≤ (tau (gibbsKernel c n) (gibbsStationary c n) : ℝ) := by
  obtain ⟨ψ_c, hψ_pos, htv⟩ := exists_slow_mixing_tv_lower hc
  refine ⟨ψ_c, hψ_pos, fun n hn ↦ ?_⟩
  let u : ℝ := Real.exp (ψ_c * (n : ℝ)) / 8
  let t₀ : ℕ := ⌊u⌋₊
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have ht₀_le : (t₀ : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have hprod : 2 * (t₀ : ℝ) * Real.exp (-ψ_c * (n : ℝ)) ≤ 1 / 4 := by
    calc
      2 * (t₀ : ℝ) * Real.exp (-ψ_c * (n : ℝ))
        ≤ 2 * u * Real.exp (-ψ_c * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = (1 / 4) * (Real.exp (ψ_c * (n : ℝ)) * Real.exp (-(ψ_c * (n : ℝ)))) := by
          dsimp [u]; rw [show -ψ_c * (n : ℝ) = -(ψ_c * (n : ℝ)) by ring]; ring
      _ = 1 / 4 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hsup_ge : 1 / 4 ≤ Finset.univ.sup' Finset.univ_nonempty (fun x : OmegaState n ↦
      probTvDist ((gibbsKernel c n ^ t₀) x) (gibbsStationary c n)) := by
    linarith [htv n (Nat.pos_of_ne_zero (by omega)) t₀]
  obtain ⟨x, _, hx_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : OmegaState n ↦
    probTvDist ((gibbsKernel c n ^ t₀) x) (gibbsStationary c n))
  have htau : t₀ + 1 ≤ tau (gibbsKernel c n) (gibbsStationary c n) :=
    succ_le_tau_gibbsKernel_of_le c n ⟨x, hx_eq ▸ hsup_ge⟩
  have hlt : u < ((t₀ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one u
  exact hlt.le.trans (by exact_mod_cast htau)

/-! ### 3. Two-step and even-step critical deviation bounds (`c = cStar`) -/

/-- Two-step concentration bound around `(dynMap c)^[2] x` for `gibbsKernel c n` (`n > 0`,
`ε > 0`). -/
theorem gibbsKernel_sq_abs_ge_le {n : ℕ} (hn : 0 < n) (c : ℝ) (x : OmegaState n)
    {ε : ℝ} (hε : 0 < ε) :
    ((gibbsKernel c n ^ 2) x).real
        {x' : OmegaState n | ε ≤ |(x' : ℝ) - (dynMap c)^[2] x|} ≤
      4 * Real.exp (-(32 * (n : ℝ) * ε ^ 2) / (|c| + 4) ^ 2) := by
  have hc4_pos : 0 < |c| + 4 := by positivity
  let η : ℝ := 4 * ε / (|c| + 4)
  have hη_pos : 0 < η := div_pos (by positivity) hc4_pos
  let δ : ℝ := 2 * Real.exp (-2 * (n : ℝ) * η ^ 2)
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  let A : Set (OmegaState n) := {x₁ | |(x₁ : ℝ) - dynMap c x| < η}
  let B : Set (OmegaState n) := {x₂ | ε ≤ |(x₂ : ℝ) - (dynMap c)^[2] x|}
  have hK2 : (gibbsKernel c n ^ 2) x = gibbsKernel c n ∘ₘ (gibbsKernel c n x) := by
    change (gibbsKernel c n ^ (1 + 1)) x = _
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply]
  have hstep : ∀ x₁ ∈ A, (gibbsKernel c n x₁).real B ≤ δ := fun x₁ hx₁ ↦ by
    have hsub : B ⊆ {x₂ : OmegaState n | η ≤ |(x₂ : ℝ) - dynMap c x₁|} := by
      intro x₂ hx₂
      change ε ≤ |(x₂ : ℝ) - (dynMap c)^[2] x| at hx₂
      rw [Function.iterate_succ_apply', Function.iterate_one] at hx₂
      have hlip : |dynMap c x₁ - dynMap c (dynMap c x)| ≤ (|c| / 4) * η :=
        (abs_dynMap_sub_le c x₁ (dynMap c x)).trans
          (mul_le_mul_of_nonneg_left (le_of_lt hx₁) (by positivity))
      have hsum_η : η + (|c| / 4) * η = ε := by dsimp [η]; field_simp [hc4_pos.ne']; ring
      have htri := abs_sub_le (x₂ : ℝ) (dynMap c x₁) (dynMap c (dynMap c x))
      change η ≤ |(x₂ : ℝ) - dynMap c x₁|
      linarith
    exact (measureReal_mono hsub).trans (gibbsKernel_abs_ge_le hn c x₁ hη_pos.le)
  have hAc : (gibbsKernel c n x).real Aᶜ ≤ δ := by
    have heq : Aᶜ = {x₁ : OmegaState n | η ≤ |(x₁ : ℝ) - dynMap c x|} := by ext x₁; simp [A]
    rw [heq]; exact gibbsKernel_abs_ge_le hn c x hη_pos.le
  have hcomp : ((gibbsKernel c n ^ 2) x).real B ≤ δ + δ := by
    rw [hK2]
    linarith [comp_measureReal_le_add_compl (gibbsKernel c n) (gibbsKernel c n x) hδ_nn hstep,
      hAc]
  refine hcomp.trans_eq ?_
  have hexp : -2 * (n : ℝ) * η ^ 2 = -(32 * (n : ℝ) * ε ^ 2) / (|c| + 4) ^ 2 := by
    dsimp [η]; field_simp [hc4_pos.ne']; ring
  dsimp [δ]; rw [hexp]; ring

/-- At the critical parameter `cStar`, for all `n > 0`, `t ≥ 0`, `x ∈ Ω_n`, and `ε > 0`,
`K_{c_⋆,n}^{2t}(x, {x' : |x' - m_{c_⋆}^{2t}(x)| ≥ ε}) ≤ 4 t exp(-32 n ε² / ((|c_⋆| + 4)² t²))`
(`Lemma 9`). -/
theorem gibbsKernel_cStar_even_abs_ge_le {n : ℕ} (hn : 0 < n) (t : ℕ) (x : OmegaState n)
    {ε : ℝ} (hε : 0 < ε) :
    ((gibbsKernel cStar n ^ (2 * t)) x).real
        {x' : OmegaState n | ε ≤ |(x' : ℝ) - (dynMap cStar)^[2 * t] x|} ≤
      4 * (t : ℝ) * Real.exp (-(32 * (n : ℝ) * ε ^ 2) / ((|cStar| + 4) ^ 2 * (t : ℝ) ^ 2)) := by
  have hc4_pos : 0 < |cStar| + 4 := by positivity
  let K2 : Kernel (OmegaState n) (OmegaState n) := gibbsKernel cStar n ^ (2 : ℕ)
  have hpos : ∀ (m : ℕ) {ε : ℝ}, 0 < ε →
      ((gibbsKernel cStar n ^ (2 * (m + 1))) x).real
          {x' : OmegaState n | ε ≤ |(x' : ℝ) - (dynMap cStar)^[2 * (m + 1)] x|} ≤
        4 * ((m + 1 : ℕ) : ℝ) *
          Real.exp (-(32 * (n : ℝ) * ε ^ 2) / ((|cStar| + 4) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
    intro m; induction m with
    | zero => intro ε hε; simpa using gibbsKernel_sq_abs_ge_le hn cStar x hε
    | succ m ih =>
      intro ε hε
      let k : ℕ := m + 1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp [k]; positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by dsimp [k]; positivity
      let δ_step : ℝ := ε / ((k + 1 : ℕ) : ℝ)
      have hδ_pos : 0 < δ_step := div_pos hε hk1_pos
      let E : ℝ :=
        Real.exp (-(32 * (n : ℝ) * ε ^ 2) / ((|cStar| + 4) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2))
      have hE_nn : 0 ≤ 4 * E := by dsimp [E]; positivity
      let A : Set (OmegaState n) :=
        {x₁ | |(x₁ : ℝ) - (dynMap cStar)^[2 * k] x| < (k : ℝ) * δ_step}
      let B : Set (OmegaState n) := {x₂ | ε ≤ |(x₂ : ℝ) - (dynMap cStar)^[2 * (k + 1)] x|}
      have hK_split :
          (gibbsKernel cStar n ^ (2 * (k + 1))) x =
            K2 ∘ₘ ((gibbsKernel cStar n ^ (2 * k)) x) := by
        dsimp [K2]; rw [show 2 * (k + 1) = 2 + 2 * k by ring, Kernel.pow_add, Kernel.comp_apply]
      have hstep : ∀ x₁ ∈ A, (K2 x₁).real B ≤ 4 * E := fun x₁ hx₁ ↦ by
        have hsub : B ⊆ {x₂ : OmegaState n | δ_step ≤ |(x₂ : ℝ) - (dynMap cStar)^[2] x₁|} := by
          intro x₂ hx₂
          change ε ≤ |(x₂ : ℝ) - (dynMap cStar)^[2 * (k + 1)] x| at hx₂
          rw [show 2 * (k + 1) = 2 + 2 * k by ring, Function.iterate_add_apply] at hx₂
          have hnonexp :
              |(dynMap cStar)^[2] x₁ - (dynMap cStar)^[2] ((dynMap cStar)^[2 * k] x)| ≤
                (k : ℝ) * δ_step :=
            (abs_dynMap_cStar_sq_sub_le (x₁ : ℝ) _).trans (le_of_lt hx₁)
          have hsum_δ : (k : ℝ) * δ_step + δ_step = ε := by
            dsimp [δ_step]
            have hcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
            field_simp [hk1_pos.ne']; linarith
          have htri := abs_sub_le (x₂ : ℝ) ((dynMap cStar)^[2] x₁)
            ((dynMap cStar)^[2] ((dynMap cStar)^[2 * k] x))
          change δ_step ≤ |(x₂ : ℝ) - (dynMap cStar)^[2] x₁|; linarith
        refine (measureReal_mono hsub).trans
          ((gibbsKernel_sq_abs_ge_le hn cStar x₁ hδ_pos).trans_eq ?_)
        dsimp [E, δ_step]; congr 2; field_simp [hc4_pos.ne', hk1_pos.ne']
      have hAc : ((gibbsKernel cStar n ^ (2 * k)) x).real Aᶜ ≤ 4 * (k : ℝ) * E := by
        have heq : Aᶜ =
            {x₁ : OmegaState n | (k : ℝ) * δ_step ≤ |(x₁ : ℝ) - (dynMap cStar)^[2 * k] x|} := by
          ext x₁; simp [A]
        rw [heq]; refine (ih (mul_pos hk_pos hδ_pos)).trans_eq ?_
        dsimp [E, δ_step, k]; congr 2; field_simp [hc4_pos.ne', hk_pos.ne', hk1_pos.ne']
      have hcomp :
          ((gibbsKernel cStar n ^ (2 * (k + 1))) x).real B ≤ 4 * E + 4 * (k : ℝ) * E := by
        rw [hK_split]
        have hc :=
          comp_measureReal_le_add_compl K2 ((gibbsKernel cStar n ^ (2 * k)) x) hE_nn hstep
        linarith
      refine hcomp.trans_eq ?_
      change 4 * E + 4 * (k : ℝ) * E = 4 * ((k + 1 : ℕ) : ℝ) * E
      rw [Nat.cast_add k 1, Nat.cast_one]; ring
  cases t with
  | zero =>
    simp only [Function.iterate_zero_apply, kernel_pow_zero_apply,
      CharP.cast_eq_zero, mul_zero, zero_mul]
    rw [dirac_measureReal_of_notMem x (by simp [not_le.mpr hε])]
  | succ m => exact hpos m hε

/-! ### 4. Critical neighborhood, extremal grid states, and polynomial lower bound -/

/-- Radius `δ > 0` of a symmetric open neighborhood `(x_{c_⋆}^* - δ, x_{c_⋆}^* + δ) ⊆ (0, 1)` of
`fixedPoint cStar` on which even iterates of `dynMap cStar` satisfy the `1 / (2 t)` lower
bound. -/
noncomputable def criticalNhdsRadius : ℝ :=
  min exists_nhds_dynMap_cStar_even_lower.choose
    (min (fixedPoint cStar) (1 - fixedPoint cStar))

lemma criticalNhdsRadius_def :
    criticalNhdsRadius =
      min exists_nhds_dynMap_cStar_even_lower.choose
        (min (fixedPoint cStar) (1 - fixedPoint cStar)) := (rfl)

/-- Strict positivity of `criticalNhdsRadius`. -/
theorem criticalNhdsRadius_pos : 0 < criticalNhdsRadius := by
  rw [criticalNhdsRadius_def]
  obtain ⟨hx0, hx1⟩ := fixedPoint_mem_Ioo cStar
  exact lt_min exists_nhds_dynMap_cStar_even_lower.choose_spec.1 (lt_min hx0 (sub_pos.mpr hx1))

/-- Symmetric open neighborhood `N = (x_{c_⋆}^* - δ, x_{c_⋆}^* + δ)` of `fixedPoint cStar`. -/
noncomputable def criticalNhds : Set ℝ :=
  Set.Ioo (fixedPoint cStar - criticalNhdsRadius) (fixedPoint cStar + criticalNhdsRadius)

lemma criticalNhds_def :
    criticalNhds =
      Set.Ioo (fixedPoint cStar - criticalNhdsRadius) (fixedPoint cStar + criticalNhdsRadius) :=
  (rfl)

/-- Every point `x ∈ criticalNhds` satisfies the `1 / (2 t)` even-iterate repulsion bound at
`cStar`. -/
theorem dynMap_cStar_even_lower_of_mem_criticalNhds {x : ℝ} (hx : x ∈ criticalNhds)
    {t : ℕ} (ht : 1 ≤ t) :
    |x - fixedPoint cStar| / (2 * (t : ℝ)) ≤ |(dynMap cStar)^[2 * t] x - fixedPoint cStar| := by
  have hle : criticalNhdsRadius ≤ exists_nhds_dynMap_cStar_even_lower.choose := by
    rw [criticalNhdsRadius_def]; exact min_le_left _ _
  exact exists_nhds_dynMap_cStar_even_lower.choose_spec.2 x
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ t ht

/-- Finite intersection `Ω_n ∩ N` of the grid state space `OmegaState n` with `criticalNhds`. -/
noncomputable def omegaCriticalNhds (n : ℕ) : Finset (OmegaState n) := by
  classical
  exact Finset.univ.filter fun x : OmegaState n ↦ (x : ℝ) ∈ criticalNhds

@[simp, grind =] lemma mem_omegaCriticalNhds {n : ℕ} {x : OmegaState n} :
    x ∈ omegaCriticalNhds n ↔ (x : ℝ) ∈ criticalNhds := by
  classical
  simp [omegaCriticalNhds]

private lemma exists_omegaState_mem_Ioo {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hn : (0 : ℝ) < (n : ℝ)) (hgap : 1 / (n : ℝ) < b - a) :
    ∃ z : OmegaState n, a < (z : ℝ) ∧ (z : ℝ) < b := by
  let u : ℝ := a * (n : ℝ)
  let j : ℕ := ⌊u⌋₊ + 1
  have hj_gt : a < (j : ℝ) / (n : ℝ) := (lt_div_iff₀ hn).mpr <| by
    have hlt : u < (j : ℝ) := by dsimp [j]; push_cast; exact Nat.lt_floor_add_one u
    dsimp [u] at hlt; linarith
  have hj_lt : (j : ℝ) / (n : ℝ) < b := by
    have hle : (j : ℝ) ≤ u + 1 := by
      dsimp [j]; push_cast; linarith [Nat.floor_le (mul_nonneg ha hn.le)]
    have hdiv : (j : ℝ) / (n : ℝ) ≤ a + 1 / (n : ℝ) :=
      (div_le_div_of_nonneg_right hle hn.le).trans_eq (by dsimp [u]; field_simp [hn.ne'])
    linarith
  have hj_le : j ≤ n := Nat.le_of_lt <| by
    exact_mod_cast (div_lt_one hn).mp (hj_lt.trans_le hb)
  refine ⟨ofFinGrid n ⟨j, Nat.lt_succ_of_le hj_le⟩, ?_, ?_⟩ <;> simpa [coe_ofFinGrid]

/-- Whenever `2 / criticalNhdsRadius < n`, `Ω_n ∩ N` is nonempty and its minimum `x_-` and maximum
`x_+` straddle `fixedPoint cStar` at distance strictly exceeding `criticalNhdsRadius / 2`. -/
theorem omegaCriticalNhds_min_max_of_gt {n : ℕ} (hn_gt : 2 / criticalNhdsRadius < (n : ℝ)) :
    ∃ hne : (omegaCriticalNhds n).Nonempty,
      let x_minus := (omegaCriticalNhds n).min' hne
      let x_plus := (omegaCriticalNhds n).max' hne
      (x_minus : ℝ) < fixedPoint cStar ∧
        fixedPoint cStar < (x_plus : ℝ) ∧
        criticalNhdsRadius / 2 < |(x_minus : ℝ) - fixedPoint cStar| ∧
        criticalNhdsRadius / 2 < |(x_plus : ℝ) - fixedPoint cStar| := by
  let δ := criticalNhdsRadius
  let x₀ := fixedPoint cStar
  have hδ_pos : 0 < δ := criticalNhdsRadius_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := (div_pos (by norm_num) hδ_pos).trans hn_gt
  have hinv_lt : 1 / (n : ℝ) < δ / 2 := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num)]
    linarith [(div_lt_iff₀ hδ_pos).mp hn_gt]
  have hδ_x₀ : δ ≤ x₀ := by
    dsimp [δ, x₀]; rw [criticalNhdsRadius_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ_1x₀ : δ ≤ 1 - x₀ := by
    dsimp [δ, x₀]; rw [criticalNhdsRadius_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨z_minus, hzm1, hzm2⟩ := exists_omegaState_mem_Ioo (a := x₀ - δ) (b := x₀ - δ / 2)
    (by linarith) (by linarith) hn_pos (by linarith)
  obtain ⟨z_plus, hzp1, hzp2⟩ := exists_omegaState_mem_Ioo (a := x₀ + δ / 2) (b := x₀ + δ)
    (by linarith) (by linarith) hn_pos (by linarith)
  have hz_minus_mem : z_minus ∈ omegaCriticalNhds n :=
    mem_omegaCriticalNhds.mpr (by rw [criticalNhds_def]; exact ⟨hzm1, by linarith⟩)
  have hz_plus_mem : z_plus ∈ omegaCriticalNhds n :=
    mem_omegaCriticalNhds.mpr (by rw [criticalNhds_def]; exact ⟨by linarith, hzp2⟩)
  let hne : (omegaCriticalNhds n).Nonempty := ⟨z_minus, hz_minus_mem⟩
  refine ⟨hne, ?_⟩
  dsimp only
  have hmin_le : (((omegaCriticalNhds n).min' hne : OmegaState n) : ℝ) ≤ (z_minus : ℝ) :=
    Subtype.coe_le_coe.mpr (Finset.min'_le (omegaCriticalNhds n) z_minus hz_minus_mem)
  have hmax_ge : (z_plus : ℝ) ≤ (((omegaCriticalNhds n).max' hne : OmegaState n) : ℝ) :=
    Subtype.coe_le_coe.mpr (Finset.le_max' (omegaCriticalNhds n) z_plus hz_plus_mem)
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · exact (by linarith : δ / 2 < -((((omegaCriticalNhds n).min' hne : OmegaState n) : ℝ) - x₀))
      |>.trans_le (neg_le_abs _)
  · exact (by linarith : δ / 2 < (((omegaCriticalNhds n).max' hne : OmegaState n) : ℝ) - x₀)
      |>.trans_le (le_abs_self _)

/-- Eventual nonemptiness and straddling bounds for `min(Ω_n ∩ N)` and `max(Ω_n ∩ N)`. -/
theorem eventually_omegaCriticalNhds_min_max :
    ∀ᶠ n : ℕ in atTop, ∃ hne : (omegaCriticalNhds n).Nonempty,
      let x_minus := (omegaCriticalNhds n).min' hne
      let x_plus := (omegaCriticalNhds n).max' hne
      (x_minus : ℝ) < fixedPoint cStar ∧
        fixedPoint cStar < (x_plus : ℝ) ∧
        criticalNhdsRadius / 2 < |(x_minus : ℝ) - fixedPoint cStar| ∧
        criticalNhdsRadius / 2 < |(x_plus : ℝ) - fixedPoint cStar| := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2 / criticalNhdsRadius))] with n hn
  exact omegaCriticalNhds_min_max_of_gt hn

private lemma critical_crossing_rpow_bound {n : ℕ} (hn : 0 < n) (x : OmegaState n)
    {d : ℝ} (hd : 0 < d) {γ : ℝ} {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : (t : ℝ) ≤ (n : ℝ) ^ γ)
    {S : Set (OmegaState n)}
    (hS : S ⊆ {x' : OmegaState n | d / (2 * (t : ℝ)) ≤ |(x' : ℝ) - (dynMap cStar)^[2 * t] x|}) :
    ((gibbsKernel cStar n ^ (2 * t)) x).real S ≤
      4 * (n : ℝ) ^ γ *
        Real.exp (-(8 * (n : ℝ) ^ (1 - 4 * γ) * d ^ 2) / (|cStar| + 4) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hc4_pos : 0 < |cStar| + 4 := by positivity
  have hk2t := (measureReal_mono hS).trans
    (gibbsKernel_cStar_even_abs_ge_le hn t x (div_pos hd (by positivity)))
  have ht4_le : (t : ℝ) ^ 4 ≤ (n : ℝ) ^ (4 * γ) := by
    calc
      (t : ℝ) ^ 4 ≤ ((n : ℝ) ^ γ) ^ (4 : ℕ) := pow_le_pow_left₀ ht_pos.le ht₂ 4
      _ = ((n : ℝ) ^ γ) ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast ((n : ℝ) ^ γ) 4).symm
      _ = (n : ℝ) ^ (4 * γ) := by rw [← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
  have hrpow_le : (n : ℝ) ^ (1 - 4 * γ) ≤ (n : ℝ) / (t : ℝ) ^ 4 := by
    rw [Real.rpow_sub hn_pos, Real.rpow_one]
    exact div_le_div_of_nonneg_left hn_pos.le (by positivity) ht4_le
  have hexp_le :
      -(32 * (n : ℝ) * (d / (2 * (t : ℝ))) ^ 2) / ((|cStar| + 4) ^ 2 * (t : ℝ) ^ 2) ≤
        -(8 * (n : ℝ) ^ (1 - 4 * γ) * d ^ 2) / (|cStar| + 4) ^ 2 := by
    have halg : -(32 * (n : ℝ) * (d / (2 * (t : ℝ))) ^ 2) / ((|cStar| + 4) ^ 2 * (t : ℝ) ^ 2) =
        -(8 * ((n : ℝ) / (t : ℝ) ^ 4) * d ^ 2) / (|cStar| + 4) ^ 2 := by
      field_simp [hc4_pos.ne', ht_pos.ne']; ring
    rw [halg]
    have hmul : 8 * (n : ℝ) ^ (1 - 4 * γ) * d ^ 2 ≤ 8 * ((n : ℝ) / (t : ℝ) ^ 4) * d ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (by norm_num)) (sq_nonneg d)
    exact div_le_div_of_nonneg_right (neg_le_neg hmul) (by positivity)
  exact hk2t.trans (mul_le_mul (by linarith) (Real.exp_le_exp.mpr hexp_le)
    (Real.exp_pos _).le (by positivity))

/-- Upper bound on the probability that `2 t` critical steps from `x_- = min(Ω_n ∩ N)` cross above
`fixedPoint cStar` when `1 ≤ t ≤ n^γ`. -/
theorem gibbsKernel_cStar_even_min_ge_fixedPoint_le {n : ℕ} (hn : 0 < n)
    (hne : (omegaCriticalNhds n).Nonempty)
    (hmin : (((omegaCriticalNhds n).min' hne : OmegaState n) : ℝ) < fixedPoint cStar)
    {γ : ℝ} {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : (t : ℝ) ≤ (n : ℝ) ^ γ) :
    let x_minus := (omegaCriticalNhds n).min' hne
    ((gibbsKernel cStar n ^ (2 * t)) x_minus).real
        {x' : OmegaState n | fixedPoint cStar ≤ (x' : ℝ)} ≤
      4 * (n : ℝ) ^ γ * Real.exp
        (-(8 * (n : ℝ) ^ (1 - 4 * γ) * |(x_minus : ℝ) - fixedPoint cStar| ^ 2) /
          (|cStar| + 4) ^ 2) := by
  let x_minus := (omegaCriticalNhds n).min' hne; let x₀ := fixedPoint cStar
  have hx_mem := mem_omegaCriticalNhds.mp (Finset.min'_mem (omegaCriticalNhds n) hne)
  have hm_le : (dynMap cStar)^[2 * t] x_minus ≤ x₀ := by
    rw [Function.iterate_mul]
    exact ((monotone_dynMap_sq cStar).iterate t hmin.le).trans_eq
      (by rw [← Function.iterate_mul, iterate_dynMap_fixedPoint])
  have hrep := dynMap_cStar_even_lower_of_mem_criticalNhds hx_mem ht₁
  rw [abs_of_nonpos (sub_nonpos.mpr hm_le)] at hrep
  refine critical_crossing_rpow_bound hn x_minus (abs_pos.mpr (sub_ne_zero.mpr hmin.ne))
    ht₁ ht₂ fun x' hx' ↦ ?_
  change x₀ ≤ (x' : ℝ) at hx'
  exact (by linarith : |(x_minus : ℝ) - x₀| / (2 * (t : ℝ)) ≤
    (x' : ℝ) - (dynMap cStar)^[2 * t] x_minus).trans (le_abs_self _)

/-- Upper bound on the probability that `2 t` critical steps from `x_+ = max(Ω_n ∩ N)` cross below
`fixedPoint cStar` when `1 ≤ t ≤ n^γ`. -/
theorem gibbsKernel_cStar_even_max_le_fixedPoint_le {n : ℕ} (hn : 0 < n)
    (hne : (omegaCriticalNhds n).Nonempty)
    (hmax : fixedPoint cStar < (((omegaCriticalNhds n).max' hne : OmegaState n) : ℝ))
    {γ : ℝ} {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : (t : ℝ) ≤ (n : ℝ) ^ γ) :
    let x_plus := (omegaCriticalNhds n).max' hne
    ((gibbsKernel cStar n ^ (2 * t)) x_plus).real
        {x' : OmegaState n | (x' : ℝ) ≤ fixedPoint cStar} ≤
      4 * (n : ℝ) ^ γ * Real.exp
        (-(8 * (n : ℝ) ^ (1 - 4 * γ) * |(x_plus : ℝ) - fixedPoint cStar| ^ 2) /
          (|cStar| + 4) ^ 2) := by
  let x_plus := (omegaCriticalNhds n).max' hne; let x₀ := fixedPoint cStar
  have hx_mem := mem_omegaCriticalNhds.mp (Finset.max'_mem (omegaCriticalNhds n) hne)
  have hm_ge : x₀ ≤ (dynMap cStar)^[2 * t] x_plus := by
    rw [Function.iterate_mul]
    exact (show x₀ = ((dynMap cStar)^[2])^[t] x₀ by
      rw [← Function.iterate_mul, iterate_dynMap_fixedPoint]).trans_le
      ((monotone_dynMap_sq cStar).iterate t hmax.le)
  have hrep := dynMap_cStar_even_lower_of_mem_criticalNhds hx_mem ht₁
  rw [abs_of_nonneg (sub_nonneg.mpr hm_ge)] at hrep
  refine critical_crossing_rpow_bound hn x_plus (abs_pos.mpr (sub_ne_zero.mpr hmax.ne'))
    ht₁ ht₂ fun x' hx' ↦ ?_
  change (x' : ℝ) ≤ x₀ at hx'
  exact (by linarith : |(x_plus : ℝ) - x₀| / (2 * (t : ℝ)) ≤
    -((x' : ℝ) - (dynMap cStar)^[2 * t] x_plus)).trans (neg_le_abs _)

/-- Combined crossing tail bounds from `x_- = min(Ω_n ∩ N)` and `x_+ = max(Ω_n ∩ N)` at `cStar`
for `1 ≤ t ≤ n^γ` (`Lemma 10`). -/
theorem gibbsKernel_cStar_even_min_max_tail_le {n : ℕ} (hn : 0 < n)
    (hne : (omegaCriticalNhds n).Nonempty)
    (hmin : (((omegaCriticalNhds n).min' hne : OmegaState n) : ℝ) < fixedPoint cStar)
    (hmax : fixedPoint cStar < (((omegaCriticalNhds n).max' hne : OmegaState n) : ℝ))
    {γ : ℝ} {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : (t : ℝ) ≤ (n : ℝ) ^ γ) :
    let x_minus := (omegaCriticalNhds n).min' hne; let x_plus := (omegaCriticalNhds n).max' hne
    ((gibbsKernel cStar n ^ (2 * t)) x_minus).real
        {x' : OmegaState n | fixedPoint cStar ≤ (x' : ℝ)} ≤
      4 * (n : ℝ) ^ γ * Real.exp
        (-(8 * (n : ℝ) ^ (1 - 4 * γ) * |(x_minus : ℝ) - fixedPoint cStar| ^ 2) /
          (|cStar| + 4) ^ 2) ∧
    ((gibbsKernel cStar n ^ (2 * t)) x_plus).real
        {x' : OmegaState n | (x' : ℝ) ≤ fixedPoint cStar} ≤
      4 * (n : ℝ) ^ γ * Real.exp
        (-(8 * (n : ℝ) ^ (1 - 4 * γ) * |(x_plus : ℝ) - fixedPoint cStar| ^ 2) /
          (|cStar| + 4) ^ 2) :=
  ⟨gibbsKernel_cStar_even_min_ge_fixedPoint_le hn hne hmin ht₁ ht₂,
    gibbsKernel_cStar_even_max_le_fixedPoint_le hn hne hmax ht₁ ht₂⟩

/-- At `c = cStar`, for every `γ ∈ (0, 1/4)`, for all sufficiently large `n` and every `t : ℕ`
with `t ≤ n^γ`, `max_{x ∈ Ω_n} ‖K_{c_⋆,n}^{2t}(x, ·) - π_{c_⋆,n}‖_{TV} ≥ 1/4` (`Proposition 11`). -/
theorem eventually_critical_even_tv_ge_quarter {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ γ →
      1 / 4 ≤ Finset.univ.sup' Finset.univ_nonempty (fun x : OmegaState n ↦
        probTvDist ((gibbsKernel cStar n ^ (2 * t)) x) (gibbsStationary cStar n)) := by
  let δ := criticalNhdsRadius; have hδ_pos : 0 < δ := criticalNhdsRadius_pos
  have hc4_pos : 0 < |cStar| + 4 := by positivity
  let β : ℝ := 1 - 4 * γ; have hβ_pos : 0 < β := by dsimp [β]; linarith [hγ.2]
  let a : ℝ := 2 * δ ^ 2 / (|cStar| + 4) ^ 2; have ha_pos : 0 < a := by dsimp [a]; positivity
  have htend_u : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ_pos).comp tendsto_natCast_atTop_atTop
  have htend_zero :
      Tendsto (fun n : ℕ ↦ 8 * ((Real.exp (a * (n : ℝ) ^ β) / ((n : ℝ) ^ β) ^ (γ / β))⁻¹))
        atTop (𝓝 (8 * 0)) :=
    tendsto_const_nhds.mul
      ((tendsto_exp_mul_div_rpow_atTop (γ / β) a ha_pos).inv_tendsto_atTop.comp htend_u)
  rw [mul_zero] at htend_zero
  filter_upwards [eventually_ge_atTop 1, eventually_omegaCriticalNhds_min_max,
    htend_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn1 hminmax hsmall
  obtain ⟨hne, hmin_lt, hmax_gt, hmin_dist, hmax_dist⟩ := hminmax
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let x_minus := (omegaCriticalNhds n).min' hne; let x_plus := (omegaCriticalNhds n).max' hne
  let E₁ : Set (OmegaState n) := {x' | (x' : ℝ) < fixedPoint cStar}
  let E₂ : Set (OmegaState n) := {x' | fixedPoint cStar < (x' : ℝ)}
  have hdisj : E₁ ⊆ E₂ᶜ := fun x' hx₁ hx₂ ↦ by
    change (x' : ℝ) < fixedPoint cStar at hx₁
    change fixedPoint cStar < (x' : ℝ) at hx₂; linarith
  have hE₁c : E₁ᶜ = {x' : OmegaState n | fixedPoint cStar ≤ (x' : ℝ)} := by ext x'; simp [E₁]
  have hE₂c : E₂ᶜ = {x' : OmegaState n | (x' : ℝ) ≤ fixedPoint cStar} := by ext x'; simp [E₂]
  intro t ht_le
  have htv := one_sub_compl_le_two_mul_sup_probTvDist
    (fun x ↦ (gibbsKernel cStar n ^ (2 * t)) x) (gibbsStationary cStar n) x_minus x_plus hdisj
  rw [hE₁c, hE₂c] at htv
  cases t with
  | zero =>
    have hm0 : ((gibbsKernel cStar n ^ (2 * 0)) x_minus).real
        {x' : OmegaState n | fixedPoint cStar ≤ (x' : ℝ)} = 0 := by
      rw [Nat.mul_zero, kernel_pow_zero_apply]
      exact dirac_measureReal_of_notMem _ (not_le.mpr hmin_lt)
    have hp0 : ((gibbsKernel cStar n ^ (2 * 0)) x_plus).real
        {x' : OmegaState n | (x' : ℝ) ≤ fixedPoint cStar} = 0 := by
      rw [Nat.mul_zero, kernel_pow_zero_apply]
      exact dirac_measureReal_of_notMem _ (not_le.mpr hmax_gt)
    rw [hm0, hp0] at htv; linarith
  | succ m =>
    have ht1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hb_minus := gibbsKernel_cStar_even_min_ge_fixedPoint_le hn_pos hne hmin_lt ht1 ht_le
    have hb_plus := gibbsKernel_cStar_even_max_le_fixedPoint_le hn_pos hne hmax_gt ht1 ht_le
    have hexp_bound {z : ℝ} (hz : δ / 2 < z) :
        Real.exp (-(8 * (n : ℝ) ^ (1 - 4 * γ) * z ^ 2) / (|cStar| + 4) ^ 2) ≤
          Real.exp (-a * (n : ℝ) ^ β) := by
      refine Real.exp_le_exp.mpr ?_
      have hz2 : (δ / 2) ^ 2 ≤ z ^ 2 := sq_le_sq' (by linarith) hz.le
      have hnum : 2 * δ ^ 2 * (n : ℝ) ^ β ≤ 8 * (n : ℝ) ^ (1 - 4 * γ) * z ^ 2 := by
        dsimp [β]; nlinarith [Real.rpow_nonneg hn_real_pos.le (1 - 4 * γ)]
      exact (div_le_div_of_nonneg_right (neg_le_neg hnum)
        (by positivity : 0 ≤ (|cStar| + 4) ^ 2)).trans_eq (by dsimp [a]; ring)
    have htail_m :=
      hb_minus.trans (mul_le_mul_of_nonneg_left (hexp_bound hmin_dist) (by positivity))
    have htail_p :=
      hb_plus.trans (mul_le_mul_of_nonneg_left (hexp_bound hmax_dist) (by positivity))
    have hrewrite :
        8 * (n : ℝ) ^ γ * Real.exp (-a * (n : ℝ) ^ β) =
          8 * ((Real.exp (a * (n : ℝ) ^ β) / ((n : ℝ) ^ β) ^ (γ / β))⁻¹) := by
      have hrpow_eq : ((n : ℝ) ^ β) ^ (γ / β) = (n : ℝ) ^ γ := by
        rw [← Real.rpow_mul hn_real_pos.le, mul_div_cancel₀ _ hβ_pos.ne']
      rw [hrpow_eq, inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_mul]; ring
    linarith

/-- Polynomial mixing-time lower bound at criticality (`c = cStar`): for every `γ ∈ (0, 1/4)`,
`2 n^γ ≤ τ(K_{c_⋆,n})` for all sufficiently large `n` (`Theorem 2`). -/
theorem tau_critical_lower {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∀ᶠ n : ℕ in atTop,
      2 * (n : ℝ) ^ γ ≤ (tau (gibbsKernel cStar n) (gibbsStationary cStar n) : ℝ) := by
  obtain ⟨hγ0, hγ14⟩ := hγ
  let γ' : ℝ := (γ + 1 / 4) / 2
  have hγ'_mem : γ' ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
    ⟨by dsimp [γ']; linarith, by dsimp [γ']; linarith⟩
  have hdiff_pos : 0 < γ' - γ := by dsimp [γ']; linarith
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (γ' - γ)) atTop atTop :=
    (tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, eventually_critical_even_tv_ge_quarter hγ'_mem,
    htend.eventually (eventually_ge_atTop 2)] with n hn1 htv hgap
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrpow_ge1 : 1 ≤ (n : ℝ) ^ γ := Real.one_le_rpow (by exact_mod_cast hn1) hγ0.le
  have hrpow_mul : 2 * (n : ℝ) ^ γ ≤ (n : ℝ) ^ γ' := by
    have hsplit : (n : ℝ) ^ γ' = (n : ℝ) ^ γ * (n : ℝ) ^ (γ' - γ) := by
      rw [← Real.rpow_add hn_pos, add_sub_cancel]
    rw [hsplit]; nlinarith
  let t₀ : ℕ := ⌊(n : ℝ) ^ γ'⌋₊
  have hsup_ge := htv t₀ (Nat.floor_le (by positivity))
  obtain ⟨x, _, hx_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : OmegaState n ↦
    probTvDist ((gibbsKernel cStar n ^ (2 * t₀)) x) (gibbsStationary cStar n))
  have htau : 2 * t₀ + 1 ≤ tau (gibbsKernel cStar n) (gibbsStationary cStar n) :=
    succ_le_tau_gibbsKernel_of_le cStar n ⟨x, hx_eq ▸ hsup_ge⟩
  have ht₀_gt : (n : ℝ) ^ γ' < (t₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have htau_cast : ((2 * t₀ + 1 : ℕ) : ℝ) ≤
      (tau (gibbsKernel cStar n) (gibbsStationary cStar n) : ℝ) := by exact_mod_cast htau
  push_cast at htau_cast; linarith

end Papers.arxiv_2410_08423
