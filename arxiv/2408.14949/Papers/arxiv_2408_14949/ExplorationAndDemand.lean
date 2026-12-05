module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin W Cripps, "The Asymptotic Cost of
   Complexity", arXiv:2408.14949 (v1), https://arxiv.org/abs/2408.14949. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14949.HolderRates
public import Papers.arxiv_2408_14949.TaskAllocation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Exploring a Space of Alternatives and Information Demand FOC

Formalizes Sections 2.2 and 5.2 (Proposition 6, `\label{fgg}`, Hölder $L^1$–$L^\infty$
interpolation `\label{hh}`, bathtub level-set maximizer, and uniform exploration regret rate)
and Section 6 (information demand first-order condition) of Martin W. Cripps,
*"The Asymptotic Cost of Complexity"* (`arXiv:2408.14949v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_14949.explorationPayoff`,
  `Papers.arxiv_2408_14949.optimalExplorationPayoff`,
  `Papers.arxiv_2408_14949.tvDensity_le_two_mul_hellinger`,
  `Papers.arxiv_2408_14949.l1NormDiff_ge_holder_lInf`,
  `Papers.arxiv_2408_14949.exists_optimal_exploration_set`,
  `Papers.arxiv_2408_14949.proposition_6`: exploration problem, Hölder $L^1$–$L^\infty$
  interpolation (`\label{hh}`), bathtub level-set maximizer, and Proposition 6 (`\label{fgg}`).
* `Papers.arxiv_2408_14949.infoDemandValue`,
  `Papers.arxiv_2408_14949.optimalInfoDemand`,
  `Papers.arxiv_2408_14949.infoDemandValue_le_optimal`: Section 6 information-demand FOC
  maximization and global concavity optimality.

## Source correspondence

From Martin W. Cripps, *"The Asymptotic Cost of Complexity"*, `arXiv:2408.14949v1`:

* Section 2.2 (lines 213–235) & Section 5.2 (lines 708–763, Appendix A.7 lines 1400–1544):
  `explorationPayoff`, `optimalExplorationPayoff`, `tvDensity_le_two_mul_hellinger`,
  `l1NormDiff_ge_holder_lInf`, `exists_optimal_exploration_set`, `proposition_6`.
* Section 6 (lines 781–795): `infoDemandValue`, `optimalInfoDemand`,
  `infoDemandValue_le_optimal`.
-/

public section

open Filter Function MeasureTheory Real Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2408_14949

/-! ### 1. Exploring a Space of Alternatives (Sections 2.2 & 5.2, Proposition 6) -/

section Exploration

/-- Normalized exploration payoff `d⁻¹ ∫_D p dν` for a subset `D ⊆ [0, 1]` of alternatives. -/
@[expose] noncomputable def explorationPayoff {M : ℝ} (d : ℝ) (p : BoundedDensity 0 1 M)
    (D : Set (Set.Icc (0 : ℝ) 1)) : ℝ :=
  d⁻¹ * ∫ x in D, p x ∂(intervalLebesgue 0 1)

theorem explorationPayoff_def {M : ℝ} (d : ℝ) (p : BoundedDensity 0 1 M)
    (D : Set (Set.Icc (0 : ℝ) 1)) :
    explorationPayoff d p D = d⁻¹ * ∫ x in D, p x ∂(intervalLebesgue 0 1) := rfl

/-- Full-information optimal exploration payoff `sup { d⁻¹ ∫_D p dν : ν(D) = d }`. -/
@[expose] noncomputable def optimalExplorationPayoff {M : ℝ} (d : ℝ) (p : BoundedDensity 0 1 M) :
    ℝ :=
  sSup {r : ℝ | ∃ D : Set (Set.Icc (0 : ℝ) 1),
    MeasurableSet D ∧ (intervalLebesgue 0 1).real D = d ∧ r = explorationPayoff d p D}

theorem optimalExplorationPayoff_def {M : ℝ} (d : ℝ) (p : BoundedDensity 0 1 M) :
    optimalExplorationPayoff d p =
      sSup {r : ℝ | ∃ D : Set (Set.Icc (0 : ℝ) 1),
        MeasurableSet D ∧ (intervalLebesgue 0 1).real D = d ∧ r = explorationPayoff d p D} := rfl

/-- Total variation $L^1(\nu)$ distance between two bounded densities is bounded above by
`2 * h(p, q)` (`\label{fgg}` step 2, line 1438). -/
theorem tvDensity_le_two_mul_hellinger {a b M : ℝ} (hab : a < b) (p q : BoundedDensity a b M) :
    ∫ x : Set.Icc a b, |p x - q x| ∂(intervalLebesgue a b) ≤ 2 * hellingerDistDensity p q := by
  let ν₀ := intervalLebesgue a b
  have hM : 0 < M := p.pos_M hab
  have hbd_sq : ∀ (d : BoundedDensity a b M) (x : Set.Icc a b),
      |Real.sqrt (d x)| ≤ Real.sqrt (max M 0) := fun d x ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((d.upper_bound_coe x).trans (le_max_left M 0))
  let B := Real.sqrt (max M 0)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hu_int : Integrable (fun x ↦ (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) ν₀ :=
    (integrable_const ((2 * B) ^ 2)).mono'
      ((p.measurable_toFun.sqrt.sub q.measurable_toFun.sqrt).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        linarith [abs_sub (Real.sqrt (p x)) (Real.sqrt (q x)), hbd_sq p x, hbd_sq q x])
  have hv_int : Integrable (fun x ↦ (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2) ν₀ :=
    (integrable_const ((2 * B) ^ 2)).mono'
      ((p.measurable_toFun.sqrt.add q.measurable_toFun.sqrt).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        linarith [abs_add_le (Real.sqrt (p x)) (Real.sqrt (q x)), hbd_sq p x, hbd_sq q x])
  have hpq_eq : (fun x : Set.Icc a b ↦ |p x - q x|) =
      fun x ↦ |Real.sqrt (p x) - Real.sqrt (q x)| * (Real.sqrt (p x) + Real.sqrt (q x)) := by
    ext x
    have hdiff : p x - q x =
        (Real.sqrt (p x) - Real.sqrt (q x)) * (Real.sqrt (p x) + Real.sqrt (q x)) := by
      nlinarith [Real.sq_sqrt (p.nonneg hab x), Real.sq_sqrt (q.nonneg hab x)]
    rw [hdiff, abs_mul,
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hv_le4 : ∫ x : Set.Icc a b, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ∂ν₀ ≤ 4 := by
    have hpt : ∀ x : Set.Icc a b,
        (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ≤ 2 * (p x + q x) := fun x ↦ by
      nlinarith [sq_nonneg (Real.sqrt (p x) - Real.sqrt (q x)),
        Real.sq_sqrt (p.nonneg hab x), Real.sq_sqrt (q.nonneg hab x)]
    calc ∫ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ∂ν₀
        ≤ ∫ x, 2 * (p x + q x) ∂ν₀ :=
          integral_mono hv_int ((p.integrable.add q.integrable).const_mul 2) hpt
      _ = 2 * ((∫ x, p x ∂ν₀) + (∫ x, q x ∂ν₀)) := by
          rw [integral_const_mul, integral_add p.integrable q.integrable]
      _ = 4 := by rw [p.integral_eq_one_coe, q.integral_eq_one_coe]; norm_num
  have hcs :
      (∫ x : Set.Icc a b, |p x - q x| ∂ν₀) ^ 2 ≤
        (∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂ν₀) *
          (∫ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ∂ν₀) := by
    rw [hpq_eq]
    have h1 : (∫ x, |Real.sqrt (p x) - Real.sqrt (q x)| *
        (Real.sqrt (p x) + Real.sqrt (q x)) ∂ν₀) ^ 2 ≤
        (∫ x, |Real.sqrt (p x) - Real.sqrt (q x)| ^ 2 ∂ν₀) *
          (∫ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ∂ν₀) := by
      let f := fun x : Set.Icc a b ↦ |Real.sqrt (p x) - Real.sqrt (q x)|
      let g := fun x : Set.Icc a b ↦ Real.sqrt (p x) + Real.sqrt (q x)
      have hf2 : Integrable (fun x ↦ f x ^ 2) ν₀ := by simpa only [f, sq_abs] using hu_int
      have hfg : Integrable (fun x ↦ f x * g x) ν₀ := by
        rw [← hpq_eq]; exact (p.integrable.sub q.integrable).abs
      set A := ∫ x, f x ^ 2 ∂ν₀; set C := ∫ x, g x ^ 2 ∂ν₀; set D := ∫ x, f x * g x ∂ν₀
      rcases (integral_nonneg fun _ ↦ sq_nonneg (g _)).eq_or_lt with hC0 | hC_pos
      · have hg_ae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
          hv_int).mp hC0.symm
        have hD0 : D = 0 := by
          dsimp [D]
          rw [integral_congr_ae (hg_ae.mono fun x hx ↦ by
            have hxg : g x = 0 := sq_eq_zero_iff.mp hx
            exact mul_eq_zero_of_right _ hxg)]
          simp
        dsimp [C]; rw [hD0, ← hC0]; simp
      · have hq : 0 ≤ C ^ 2 * A - 2 * C * D * D + D ^ 2 * C := by
          have heq : (fun x ↦ (C * f x - D * g x) ^ 2) =
              fun x ↦ C ^ 2 * f x ^ 2 - 2 * C * D * (f x * g x) + D ^ 2 * g x ^ 2 := by ext x; ring
          calc 0 ≤ ∫ x, (C * f x - D * g x) ^ 2 ∂ν₀ := integral_nonneg fun _ ↦ sq_nonneg _
            _ = C ^ 2 * A - 2 * C * D * D + D ^ 2 * C := by
              rw [heq,
                integral_add (f := fun x ↦ C ^ 2 * f x ^ 2 - 2 * C * D * (f x * g x))
                  (g := fun x ↦ D ^ 2 * g x ^ 2)
                  ((hf2.const_mul _).sub (hfg.const_mul _)) (hv_int.const_mul _),
                integral_sub (f := fun x ↦ C ^ 2 * f x ^ 2)
                  (g := fun x ↦ 2 * C * D * (f x * g x))
                  (hf2.const_mul _) (hfg.const_mul _),
                integral_const_mul, integral_const_mul, integral_const_mul]
        linarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ C * (A * C - D ^ 2)) hC_pos]
    simpa only [sq_abs] using h1
  calc ∫ x : Set.Icc a b, |p x - q x| ∂ν₀
      ≤ Real.sqrt ((∫ x : Set.Icc a b, |p x - q x| ∂ν₀) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
    _ ≤ Real.sqrt (hellingerSqDensity p q * 4) :=
        Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_left hv_le4
          (hellingerSqDensity_nonneg p q)))
    _ = 2 * hellingerDistDensity p q := by
        rw [Real.sqrt_mul (hellingerSqDensity_nonneg p q), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num), ← hellingerDistDensity_def]; ring

private lemma holder_bump_integral {α lam M₀ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hM₀ : 0 < M₀)
    {w : ℝ} (hw : w = (M₀ / (2 * lam)) ^ (1 / α)) :
    ∫ y in (0 : ℝ)..w, (M₀ - 2 * lam * y ^ α) =
      (α * (2 * lam) ^ (-(1 / α)) / (α + 1)) * M₀ ^ ((1 + α) / α) := by
  have hw_pos : 0 < w := by rw [hw]; exact Real.rpow_pos_of_pos (by positivity) _
  have h1 : ∫ y in (0 : ℝ)..w, (M₀ - 2 * lam * y ^ α) =
      (∫ _ in (0 : ℝ)..w, M₀) - 2 * lam * (∫ y in (0 : ℝ)..w, y ^ α) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α)).const_mul _),
      intervalIntegral.integral_const_mul]
  rw [h1, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    integral_rpow (Or.inl (by linarith : -1 < α)), Real.zero_rpow (by linarith : α + 1 ≠ 0),
    sub_zero]
  have hw_pow : w ^ (α + 1) = (M₀ / (2 * lam)) * w := by
    calc w ^ (α + 1) = w ^ (1 + α) := by ring_nf
      _ = w ^ (1 : ℝ) * w ^ α := Real.rpow_add hw_pos 1 α
      _ = w * ((M₀ / (2 * lam)) ^ (1 / α)) ^ α := by rw [Real.rpow_one, hw]
      _ = (M₀ / (2 * lam)) * w := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one, mul_comm]
  rw [hw_pow]
  have halg : w * M₀ - 2 * lam * (M₀ / (2 * lam) * w / (α + 1)) =
      (α / (α + 1)) * M₀ * w := by
    field_simp [hlam.ne', (by linarith : α + 1 ≠ 0)]; ring
  rw [halg, hw, Real.div_rpow hM₀.le (by positivity : 0 ≤ 2 * lam),
    div_eq_mul_inv (M₀ ^ (1 / α)) ((2 * lam) ^ (1 / α)),
    ← Real.rpow_neg (by positivity : 0 ≤ 2 * lam) (1 / α)]
  rw [show α / (α + 1) * M₀ * (M₀ ^ (1 / α) * (2 * lam) ^ (-(1 / α))) =
      (α * (2 * lam) ^ (-(1 / α)) / (α + 1)) * (M₀ ^ (1 : ℝ) * M₀ ^ (1 / α)) by
    rw [Real.rpow_one]; ring]
  rw [← Real.rpow_add hM₀, show 1 + 1 / α = (1 + α) / α by field_simp [hα.ne']; ring]

/-- Hölder $L^1$–$L^\infty$ interpolation bound (`\label{hh}`, lines 1405–1433): if `p, q` are
continuous `α`-Hölder densities on `[0, 1]` with constant `lam > 0`, then
`‖p - q‖₁ ≥ (α (2 lam)^(-1/α) / (α + 1)) ‖p - q‖_∞^((1 + α)/α)`. -/
theorem l1NormDiff_ge_holder_lInf {M α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (p q : BoundedDensity 0 1 M)
    (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_hol : ∀ x y : Set.Icc (0 : ℝ) 1, |p x - p y| ≤ lam * |(x : ℝ) - (y : ℝ)| ^ α)
    (hq_hol : ∀ x y : Set.Icc (0 : ℝ) 1, |q x - q y| ≤ lam * |(x : ℝ) - (y : ℝ)| ^ α) :
    (α * (2 * lam) ^ (-(1 / α)) / (α + 1)) *
      (sSup ((fun x ↦ |p x - q x|) '' Set.univ)) ^ ((1 + α) / α) ≤
        ∫ x : Set.Icc (0 : ℝ) 1, |p x - q x| ∂(intervalLebesgue 0 1) := by
  let δ : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ |p x - q x|
  have hδ_cont : Continuous δ := (hp_cont.sub hq_cont).abs
  have hδ_hol : ∀ x y : Set.Icc (0 : ℝ) 1, |δ x - δ y| ≤ 2 * lam * |(x : ℝ) - (y : ℝ)| ^ α :=
    fun x y ↦ by
      have h1 : |δ x - δ y| ≤ |(p x - q x) - (p y - q y)| := abs_abs_sub_abs_le _ _
      have h2 : |(p x - q x) - (p y - q y)| ≤ |p x - p y| + |q x - q y| := by
        rw [sub_sub_sub_comm]
        exact abs_sub _ _
      linarith [hp_hol x y, hq_hol x y]
  obtain ⟨x_max, _, hx_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hδ_cont.continuousOn
  have hsup_eq : sSup (δ '' Set.univ) = δ x_max :=
    le_antisymm
      (csSup_le (Set.univ_nonempty.image δ) (by rintro _ ⟨x, _, rfl⟩; exact hx_max trivial))
      (le_csSup ⟨δ x_max, by rintro _ ⟨x, _, rfl⟩; exact hx_max trivial⟩ ⟨x_max, trivial, rfl⟩)
  rw [show (fun x ↦ |p x - q x|) = δ from rfl, hsup_eq]
  rcases (abs_nonneg (p x_max - q x_max)).eq_or_lt with h0 | hpos
  · have hδ0 : δ x_max = 0 := h0.symm
    rw [hδ0, Real.zero_rpow (by positivity), mul_zero]
    exact integral_nonneg fun _ ↦ abs_nonneg _
  · have hint_diff : ∫ x : Set.Icc (0 : ℝ) 1, (p x - q x) ∂(intervalLebesgue 0 1) = 0 := by
      rw [integral_sub p.integrable q.integrable, p.integral_eq_one_coe, q.integral_eq_one_coe,
        sub_self]
    have hex_zero : ∃ x₀ : Set.Icc (0 : ℝ) 1, δ x₀ = 0 := by
      by_contra hno
      push Not at hno
      have hne0 : ∀ x : Set.Icc (0 : ℝ) 1, p x - q x ≠ 0 := fun x hx ↦
        hno x (by simp [δ, hx])
      have hsame_sign : (∀ x, 0 < p x - q x) ∨ (∀ x, p x - q x < 0) := by
        by_cases h0_pos : 0 < p ⟨0, left_mem_Icc.mpr zero_le_one⟩ -
            q ⟨0, left_mem_Icc.mpr zero_le_one⟩
        · left; intro x; by_contra hle; push Not at hle
          have hlt : p x - q x < 0 := lt_of_le_of_ne hle (hne0 x)
          have hconn : IsPreconnected (Set.univ : Set (Set.Icc (0 : ℝ) 1)) :=
            isPreconnected_univ
          obtain ⟨z, _, hz⟩ := hconn.intermediate_value₂ trivial trivial
            (hp_cont.sub hq_cont).continuousOn continuousOn_const hlt.le h0_pos.le
          exact hne0 z hz
        · right; intro x; push Not at h0_pos
          have h0_neg : p ⟨0, left_mem_Icc.mpr zero_le_one⟩ -
              q ⟨0, left_mem_Icc.mpr zero_le_one⟩ < 0 :=
            lt_of_le_of_ne h0_pos (hne0 _)
          by_contra hge; push Not at hge
          have hgt : 0 < p x - q x := lt_of_le_of_ne hge (hne0 x).symm
          obtain ⟨z, _, hz⟩ := isPreconnected_univ.intermediate_value₂ trivial trivial
            (hp_cont.sub hq_cont).continuousOn continuousOn_const h0_neg.le hgt.le
          exact hne0 z hz
      rcases hsame_sign with hall_pos | hall_neg
      · have hpos_int : 0 < ∫ x : Set.Icc (0 : ℝ) 1, (p x - q x) ∂(intervalLebesgue 0 1) := by
          refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ (hall_pos x).le)
            (p.integrable.sub q.integrable)).mpr ?_
          have hsupp : Function.support (fun x : Set.Icc (0 : ℝ) 1 ↦ p x - q x) = Set.univ := by
            ext x; simp [(hall_pos x).ne']
          rw [hsupp, intervalLebesgue_univ]; norm_num
        linarith
      · have hint_qp : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ q x - p x)
            (intervalLebesgue 0 1) := q.integrable.sub p.integrable
        have hneg_int : 0 < ∫ x : Set.Icc (0 : ℝ) 1, (q x - p x) ∂(intervalLebesgue 0 1) := by
          refine (integral_pos_iff_support_of_nonneg_ae
            (ae_of_all _ fun x ↦ show 0 ≤ q x - p x by linarith [hall_neg x]) hint_qp).mpr ?_
          have hsupp : Function.support (fun x : Set.Icc (0 : ℝ) 1 ↦ q x - p x) = Set.univ := by
            ext x; simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
            linarith [hall_neg x]
          rw [hsupp, intervalLebesgue_univ]; norm_num
        have : ∫ x : Set.Icc (0 : ℝ) 1, (q x - p x) ∂(intervalLebesgue 0 1) =
            -(∫ x : Set.Icc (0 : ℝ) 1, (p x - q x) ∂(intervalLebesgue 0 1)) := by
          rw [← integral_neg]; congr 1 with x; ring
        linarith
    obtain ⟨x₀, hx₀⟩ := hex_zero
    set M₀ := δ x_max
    have hM₀ : 0 < M₀ := hpos
    set w := (M₀ / (2 * lam)) ^ (1 / α)
    have hw_pos : 0 < w := Real.rpow_pos_of_pos (by positivity) _
    have hw_le_dist : w ≤ |(x_max : ℝ) - (x₀ : ℝ)| := by
      have h1 : M₀ ≤ 2 * lam * |(x_max : ℝ) - (x₀ : ℝ)| ^ α := by
        have h := hδ_hol x_max x₀
        rw [hx₀, sub_zero, abs_of_nonneg hM₀.le] at h
        exact h
      have h2 : M₀ / (2 * lam) ≤ |(x_max : ℝ) - (x₀ : ℝ)| ^ α :=
        (div_le_iff₀ (by positivity : 0 < 2 * lam)).mpr (by linarith)
      calc w = (M₀ / (2 * lam)) ^ (1 / α) := rfl
        _ ≤ (|(x_max : ℝ) - (x₀ : ℝ)| ^ α) ^ (1 / α) :=
            Real.rpow_le_rpow (by positivity) h2 (by positivity)
        _ = |(x_max : ℝ) - (x₀ : ℝ)| := by
            rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hα.ne', Real.rpow_one]
    let δ_ext : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then δ ⟨t, ht⟩ else 0
    have hint_eq_Icc :
        ∫ x : Set.Icc (0 : ℝ) 1, δ x ∂(intervalLebesgue 0 1) =
          ∫ t in (0 : ℝ)..1, δ_ext t := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
        intervalLebesgue_def]
      have hsub_eq :
          ∫ x : Set.Icc (0 : ℝ) 1, δ x ∂(Measure.comap Subtype.val volume) =
            ∫ x : Set.Icc (0 : ℝ) 1, δ_ext (x : ℝ) ∂(Measure.comap Subtype.val volume) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          simp only [δ_ext, dite_eq_left x.2, Subtype.coe_eta])
      rw [hsub_eq, integral_subtype_comap measurableSet_Icc δ_ext]
    have hδ_ext_cont : ContinuousOn δ_ext (Set.Icc (0 : ℝ) 1) := by
      have hclamp : Continuous (fun t : ℝ ↦ (⟨max 0 (min 1 t),
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : Set.Icc (0 : ℝ) 1)) :=
        Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
      have hcont_f : Continuous (fun t : ℝ ↦ δ ⟨max 0 (min 1 t),
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩) := hδ_cont.comp hclamp
      refine hcont_f.continuousOn.congr fun t ht ↦ ?_
      dsimp only [δ_ext]
      rw [dite_eq_left ht]
      congr 1; apply Subtype.ext; dsimp
      rw [min_eq_right ht.2, max_eq_right ht.1]
    have hδ_ext_int : IntervalIntegrable δ_ext volume 0 1 :=
      hδ_ext_cont.intervalIntegrable_of_Icc zero_le_one
    have hδ_ext_nn : ∀ t : ℝ, 0 ≤ δ_ext t := fun t ↦ by
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · simp only [δ_ext, dite_eq_left ht]; exact abs_nonneg _
      · simp only [δ_ext, dite_eq_right ht]; exact le_rfl
    rw [hint_eq_Icc]
    rcases le_total (x₀ : ℝ) (x_max : ℝ) with hle | hle
    · have hw_le_x : w ≤ (x_max : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hw_le_dist
        linarith [x₀.2.1]
      have hsub1 : ∫ t in ((x_max : ℝ) - w)..(x_max : ℝ), δ_ext t ≤ ∫ t in (0 : ℝ)..1, δ_ext t :=
        intervalIntegral.integral_mono_interval (by linarith) (by linarith) x_max.2.2
          (ae_of_all _ hδ_ext_nn) hδ_ext_int
      have hsub2 :
          ∫ y in (0 : ℝ)..w, (M₀ - 2 * lam * y ^ α) ≤
            ∫ t in ((x_max : ℝ) - w)..(x_max : ℝ), δ_ext t := by
        have hcomp : ∫ y in (0 : ℝ)..w, δ_ext ((x_max : ℝ) - y) =
            ∫ t in ((x_max : ℝ) - w)..(x_max : ℝ), δ_ext t := by
          simp [intervalIntegral.integral_comp_sub_left]
        have hcomp_int : IntervalIntegrable (fun y ↦ δ_ext ((x_max : ℝ) - y)) volume 0 w := by
          refine (hδ_ext_cont.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦ ?_)
            |>.intervalIntegrable_of_Icc hw_pos.le
          change (x_max : ℝ) - y ∈ Set.Icc (0 : ℝ) 1
          exact ⟨by linarith [hy.2], by linarith [hy.1, x_max.2.2]⟩
        rw [← hcomp]
        refine intervalIntegral.integral_mono_on hw_pos.le
          (intervalIntegrable_const.sub
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _))
          hcomp_int ?_
        intro y hy
        have hmem : (x_max : ℝ) - y ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [hy.2], by linarith [hy.1, x_max.2.2]⟩
        dsimp only [δ_ext]
        rw [dite_eq_left hmem]
        have hhol := hδ_hol x_max ⟨(x_max : ℝ) - y, hmem⟩
        have habs_y : |(x_max : ℝ) - ((x_max : ℝ) - y)| = y := by
          rw [sub_sub_cancel, abs_of_nonneg hy.1]
        rw [habs_y] at hhol
        linarith [le_abs_self (δ x_max - δ ⟨(x_max : ℝ) - y, hmem⟩)]
      exact (holder_bump_integral hα hlam hM₀ rfl).symm.trans_le (hsub2.trans hsub1)
    · have hw_le_1x : w ≤ 1 - (x_max : ℝ) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hw_le_dist
        linarith [x₀.2.2]
      have hsub1 : ∫ t in (x_max : ℝ)..((x_max : ℝ) + w), δ_ext t ≤ ∫ t in (0 : ℝ)..1, δ_ext t :=
        intervalIntegral.integral_mono_interval x_max.2.1 (by linarith) (by linarith)
          (ae_of_all _ hδ_ext_nn) hδ_ext_int
      have hsub2 :
          ∫ y in (0 : ℝ)..w, (M₀ - 2 * lam * y ^ α) ≤
            ∫ t in (x_max : ℝ)..((x_max : ℝ) + w), δ_ext t := by
        have hcomp : ∫ y in (0 : ℝ)..w, δ_ext ((x_max : ℝ) + y) =
            ∫ t in (x_max : ℝ)..((x_max : ℝ) + w), δ_ext t := by
          simp [intervalIntegral.integral_comp_add_left]
        have hcomp_int : IntervalIntegrable (fun y ↦ δ_ext ((x_max : ℝ) + y)) volume 0 w := by
          refine (hδ_ext_cont.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦ ?_)
            |>.intervalIntegrable_of_Icc hw_pos.le
          change (x_max : ℝ) + y ∈ Set.Icc (0 : ℝ) 1
          exact ⟨by linarith [hy.1, x_max.2.1], by linarith [hy.2]⟩
        rw [← hcomp]
        refine intervalIntegral.integral_mono_on hw_pos.le
          (intervalIntegrable_const.sub
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _))
          hcomp_int ?_
        intro y hy
        have hmem : (x_max : ℝ) + y ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [hy.1, x_max.2.1], by linarith [hy.2]⟩
        dsimp only [δ_ext]
        rw [dite_eq_left hmem]
        have hhol := hδ_hol x_max ⟨(x_max : ℝ) + y, hmem⟩
        have habs_y : |(x_max : ℝ) - ((x_max : ℝ) + y)| = y := by
          rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hy.1]
        rw [habs_y] at hhol
        linarith [le_abs_self (δ x_max - δ ⟨(x_max : ℝ) + y, hmem⟩)]
      exact (holder_bump_integral hα hlam hM₀ rfl).symm.trans_le (hsub2.trans hsub1)

private lemma neyman_pearson_setIntegral_le {M : ℝ} (p : BoundedDensity 0 1 M) (c : ℝ)
    {D₁ D₂ : Set (Set.Icc (0 : ℝ) 1)} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hmeas_eq : (intervalLebesgue 0 1).real D₁ = (intervalLebesgue 0 1).real D₂)
    (hge : ∀ x ∈ D₁ \ D₂, c ≤ p x) (hle : ∀ x ∈ D₂ \ D₁, p x ≤ c) :
    ∫ x in D₂, p x ∂(intervalLebesgue 0 1) ≤ ∫ x in D₁, p x ∂(intervalLebesgue 0 1) := by
  let ν₀ := intervalLebesgue 0 1
  have h1 : ∫ x in D₁, p x ∂ν₀ = (∫ x in D₁ ∩ D₂, p x ∂ν₀) + ∫ x in D₁ \ D₂, p x ∂ν₀ := by
    rw [← setIntegral_union disjoint_inf_sdiff (hD₁.diff hD₂)
      p.integrable.integrableOn p.integrable.integrableOn, Set.inter_union_sdiff]
  have h2 : ∫ x in D₂, p x ∂ν₀ = (∫ x in D₁ ∩ D₂, p x ∂ν₀) + ∫ x in D₂ \ D₁, p x ∂ν₀ := by
    rw [inter_comm D₁ D₂, ← setIntegral_union disjoint_inf_sdiff (hD₂.diff hD₁)
      p.integrable.integrableOn p.integrable.integrableOn, Set.inter_union_sdiff]
  have hm1 : ν₀.real (D₁ \ D₂) = ν₀.real (D₂ \ D₁) := by
    have hmD₁ : ν₀.real D₁ = ν₀.real (D₁ ∩ D₂) + ν₀.real (D₁ \ D₂) := by
      rw [← measureReal_union disjoint_inf_sdiff (hD₁.diff hD₂), Set.inter_union_sdiff]
    have hmD₂ : ν₀.real D₂ = ν₀.real (D₁ ∩ D₂) + ν₀.real (D₂ \ D₁) := by
      rw [inter_comm D₁ D₂, ← measureReal_union disjoint_inf_sdiff (hD₂.diff hD₁),
        Set.inter_union_sdiff]
    linarith
  have hi_ge : c * ν₀.real (D₁ \ D₂) ≤ ∫ x in D₁ \ D₂, p x ∂ν₀ := by
    calc c * ν₀.real (D₁ \ D₂) = ∫ _ in D₁ \ D₂, c ∂ν₀ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in D₁ \ D₂, p x ∂ν₀ :=
          setIntegral_mono_on (integrable_const c).integrableOn p.integrable.integrableOn
            (hD₁.diff hD₂) hge
  have hi_le : ∫ x in D₂ \ D₁, p x ∂ν₀ ≤ c * ν₀.real (D₂ \ D₁) := by
    calc ∫ x in D₂ \ D₁, p x ∂ν₀ ≤ ∫ _ in D₂ \ D₁, c ∂ν₀ :=
          setIntegral_mono_on p.integrable.integrableOn (integrable_const c).integrableOn
            (hD₂.diff hD₁) hle
      _ = c * ν₀.real (D₂ \ D₁) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [hm1] at hi_ge
  change ∫ x in D₂, p x ∂ν₀ ≤ ∫ x in D₁, p x ∂ν₀
  linarith

/-- Existence of a measurable bathtub level set `D* ⊆ [0, 1]` of measure `d ∈ (0, 1)` achieving
`optimalExplorationPayoff d p` for any continuous bounded density `p` (line 738 & line 1488). -/
theorem exists_optimal_exploration_set {M d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (p : BoundedDensity 0 1 M) (hp_cont : Continuous p) :
    ∃ D : Set (Set.Icc (0 : ℝ) 1), MeasurableSet D ∧
      (intervalLebesgue 0 1).real D = d ∧
      optimalExplorationPayoff d p = explorationPayoff d p D := by
  let ν₀ := intervalLebesgue 0 1
  have hν₀_fin : ∀ S : Set (Set.Icc (0 : ℝ) 1), ν₀ S ≠ ∞ := fun S ↦
    measure_ne_top (intervalLebesgue 0 1) S
  have hM : 0 < M := p.pos_M zero_lt_one
  let S_c : Set ℝ := {c : ℝ | d ≤ ν₀.real {x : Set.Icc (0 : ℝ) 1 | c ≤ p x}}
  have hS_ne : S_c.Nonempty := ⟨0, by
    have huniv : {x : Set.Icc (0 : ℝ) 1 | (0 : ℝ) ≤ p x} = Set.univ := by
      ext x; simp [p.nonneg zero_lt_one x]
    change d ≤ ν₀.real {x : Set.Icc (0 : ℝ) 1 | (0 : ℝ) ≤ p x}
    rw [huniv]; dsimp [ν₀]; rw [intervalLebesgue_real_univ_of_le zero_le_one]; linarith⟩
  have hS_bdd : BddAbove S_c := ⟨M + 1, fun c hc ↦ by
    by_contra hgt; push Not at hgt
    have hemp : {x : Set.Icc (0 : ℝ) 1 | c ≤ p x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      linarith [p.upper_bound_coe x]
    change d ≤ ν₀.real {x | c ≤ p x} at hc
    rw [hemp, measureReal_empty] at hc; linarith⟩
  let c : ℝ := sSup S_c
  have hc_ge : d ≤ ν₀.real {x : Set.Icc (0 : ℝ) 1 | c ≤ p x} := by
    have hseq : ∀ k : ℕ, ∃ c_k ∈ S_c, c - 1 / ((k : ℝ) + 1) ≤ c_k := fun k ↦ by
      have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨c_k, hc_k, hlt⟩ := exists_lt_of_lt_csSup hS_ne (show c - 1 / ((k : ℝ) + 1) < c by
        linarith)
      exact ⟨c_k, hc_k, hlt.le⟩
    choose c_k hc_k_mem hc_k_ge using hseq
    have hmono : ∀ k : ℕ, d ≤ ν₀.real {x : Set.Icc (0 : ℝ) 1 | c - 1 / ((k : ℝ) + 1) ≤ p x} :=
      fun k ↦ (hc_k_mem k).trans (measureReal_mono (fun x hx ↦ (hc_k_ge k).trans hx) (hν₀_fin _))
    have hinter : {x : Set.Icc (0 : ℝ) 1 | c ≤ p x} =
        ⋂ k : ℕ, {x : Set.Icc (0 : ℝ) 1 | c - 1 / ((k : ℝ) + 1) ≤ p x} := by
      ext x; simp only [Set.mem_ofPred_eq, mem_iInter]
      refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
      · have hposk : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        linarith
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
        have hk1 : 1 / ((k : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hε).mp hk
          linarith
        linarith [h k]
    have htend : Tendsto (fun k : ℕ ↦
        ν₀.real {x : Set.Icc (0 : ℝ) 1 | c - 1 / ((k : ℝ) + 1) ≤ p x}) atTop
        (nhds (ν₀.real {x : Set.Icc (0 : ℝ) 1 | c ≤ p x})) := by
      rw [hinter]
      have htend_m : Tendsto (fun k : ℕ ↦
          ν₀ {x : Set.Icc (0 : ℝ) 1 | c - 1 / ((k : ℝ) + 1) ≤ p x}) atTop
          (nhds (ν₀ (⋂ k : ℕ, {x : Set.Icc (0 : ℝ) 1 | c - 1 / ((k : ℝ) + 1) ≤ p x}))) := by
        refine tendsto_measure_iInter_atTop
          (fun k ↦ (hp_cont.measurable measurableSet_Ici).nullMeasurableSet)
          (fun i j hij x hx ↦ ?_) ⟨0, hν₀_fin _⟩
        have h1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
        change c - 1 / ((j : ℝ) + 1) ≤ p x at hx
        change c - 1 / ((i : ℝ) + 1) ≤ p x
        linarith
      exact (ENNReal.continuousAt_toReal (hν₀_fin _)).tendsto.comp htend_m
    exact ge_of_tendsto' htend hmono
  have hc_lt_le : ν₀.real {x : Set.Icc (0 : ℝ) 1 | c < p x} ≤ d := by
    have hunion : {x : Set.Icc (0 : ℝ) 1 | c < p x} =
        ⋃ k : ℕ, {x : Set.Icc (0 : ℝ) 1 | c + 1 / ((k : ℝ) + 1) ≤ p x} := by
      ext x; simp only [Set.mem_ofPred_eq, mem_iUnion]
      refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · obtain ⟨k, hk⟩ := exists_nat_gt (1 / (p x - c))
        refine ⟨k, ?_⟩
        have hk1 : 1 / ((k : ℝ) + 1) ≤ p x - c := by
          rw [div_le_iff₀ (by positivity)]
          have := (div_lt_iff₀ (sub_pos.mpr h)).mp hk
          linarith
        linarith
      · have hposk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    have hle_k : ∀ k : ℕ, ν₀.real {x : Set.Icc (0 : ℝ) 1 | c + 1 / ((k : ℝ) + 1) ≤ p x} ≤ d := by
      intro k; by_contra hgt; push Not at hgt
      have hmem : c + 1 / ((k : ℝ) + 1) ∈ S_c := hgt.le
      have := le_csSup hS_bdd hmem
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have htend : Tendsto (fun k : ℕ ↦
        ν₀.real {x : Set.Icc (0 : ℝ) 1 | c + 1 / ((k : ℝ) + 1) ≤ p x}) atTop
        (nhds (ν₀.real (⋃ k : ℕ, {x : Set.Icc (0 : ℝ) 1 | c + 1 / ((k : ℝ) + 1) ≤ p x}))) := by
      have htend_m : Tendsto (fun k : ℕ ↦
          ν₀ {x : Set.Icc (0 : ℝ) 1 | c + 1 / ((k : ℝ) + 1) ≤ p x}) atTop
          (nhds (ν₀ (⋃ k : ℕ, {x : Set.Icc (0 : ℝ) 1 | c + 1 / ((k : ℝ) + 1) ≤ p x}))) :=
        tendsto_measure_iUnion_atTop fun i j hij x hx ↦ by
          have h1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
          change c + 1 / ((i : ℝ) + 1) ≤ p x at hx
          change c + 1 / ((j : ℝ) + 1) ≤ p x
          linarith
      exact (ENNReal.continuousAt_toReal (hν₀_fin _)).tendsto.comp htend_m
    rw [hunion]
    exact le_of_tendsto' htend hle_k
  let A_gt : Set (Set.Icc (0 : ℝ) 1) := {x | c < p x}
  let A_eq : Set (Set.Icc (0 : ℝ) 1) := {x | p x = c}
  let g : ℝ → ℝ := fun s ↦ ν₀.real (A_gt ∪ (A_eq ∩ {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ s}))
  have hg_cont : Continuous g := by
    refine Metric.continuous_iff.mpr fun s ε hε ↦ ⟨ε, hε, fun s' hs' ↦ ?_⟩
    rw [Real.dist_eq] at hs' ⊢
    have hdiff_le : ∀ u v : ℝ, u ≤ v → g v - g u ≤ v - u := fun u v huv ↦ by
      have hsub : A_gt ∪ (A_eq ∩ {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ v}) ⊆
          (A_gt ∪ (A_eq ∩ {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ u})) ∪
            {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Icc u v} := by
        rintro x (hx | ⟨hxeq, hxv⟩)
        · exact Or.inl (Or.inl hx)
        · rcases le_total (x : ℝ) u with hxu | hux
          · exact Or.inl (Or.inr ⟨hxeq, hxu⟩)
          · exact Or.inr ⟨hux, hxv⟩
      have h1 := measureReal_mono hsub (hν₀_fin _)
      have h2 := measureReal_union_le
        (μ := ν₀)
        (A_gt ∪ (A_eq ∩ {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ u}))
        {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Icc u v}
      have h3 : ν₀.real {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Icc u v} ≤ v - u := by
        rw [measureReal_def]
        have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
          MeasurableEmbedding.subtype_coe measurableSet_Icc
        dsimp [ν₀]
        rw [intervalLebesgue_def, hemb.comap_apply]
        have himg :
            Subtype.val '' {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Icc u v} ⊆ Set.Icc u v := by
          rintro _ ⟨x, hx, rfl⟩; exact hx
        calc (volume (Subtype.val '' {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Icc u v})).toReal
            ≤ (volume (Set.Icc u v)).toReal := ENNReal.toReal_mono (by simp) (measure_mono himg)
          _ = v - u := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
      change ν₀.real (A_gt ∪ (A_eq ∩ {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ v})) -
          ν₀.real (A_gt ∪ (A_eq ∩ {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ u})) ≤ v - u
      linarith
    rcases le_total s s' with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono (by
        rintro x (hx | ⟨h1, h2⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨h1, h2.trans hle⟩) (hν₀_fin _)))]
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hs'
      linarith [hdiff_le s s' hle]
    · rw [abs_of_nonpos (sub_nonpos.mpr (measureReal_mono (by
        rintro x (hx | ⟨h1, h2⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨h1, h2.trans hle⟩) (hν₀_fin _))),
        neg_sub]
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hs'
      linarith [hdiff_le s' s hle]
  have hg0 : g 0 ≤ d := by
    have hsub : A_gt ∪ (A_eq ∩ {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ 0}) ⊆
        A_gt ∪ {⟨0, left_mem_Icc.mpr zero_le_one⟩} := by
      rintro x (hx | ⟨_, hx0⟩)
      · exact Or.inl hx
      · right; ext; exact le_antisymm hx0 x.2.1
    have hzero : ν₀.real ({⟨0, left_mem_Icc.mpr zero_le_one⟩} : Set (Set.Icc (0 : ℝ) 1)) = 0 := by
      rw [measureReal_def]
      have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Icc
      dsimp [ν₀]
      rw [intervalLebesgue_def, hemb.comap_apply, Set.image_singleton, Real.volume_singleton]
      simp
    linarith [measureReal_mono hsub (hν₀_fin _),
      measureReal_union_le (μ := ν₀) A_gt {⟨0, left_mem_Icc.mpr zero_le_one⟩}]
  have hg1 : d ≤ g 1 := by
    have heq : A_gt ∪ (A_eq ∩ {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ 1}) =
        {x : Set.Icc (0 : ℝ) 1 | c ≤ p x} := by
      ext x; simp only [A_gt, A_eq, mem_union, mem_inter_iff, Set.mem_ofPred_eq, x.2.2, and_true]
      exact ⟨fun h ↦ h.elim le_of_lt Eq.ge, fun h ↦ lt_or_eq_of_le h |>.imp_right Eq.symm⟩
    dsimp [g]; rw [heq]; exact hc_ge
  obtain ⟨s_star, _, hs_star⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨hg0, hg1⟩
  let D_star : Set (Set.Icc (0 : ℝ) 1) :=
    A_gt ∪ (A_eq ∩ {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ s_star})
  have hD_meas : MeasurableSet D_star :=
    (hp_cont.measurable measurableSet_Ioi).union
      ((hp_cont.measurable (measurableSet_singleton c)).inter
        (measurable_subtype_coe measurableSet_Iic))
  refine ⟨D_star, hD_meas, hs_star, ?_⟩
  refine le_antisymm ?_ (le_csSup ⟨d⁻¹ * M, by
    rintro _ ⟨D, hDm, hDd, rfl⟩
    rw [explorationPayoff_def]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd0.le)
    calc ∫ x in D, p x ∂ν₀ ≤ ∫ _ in D, M ∂ν₀ :=
          setIntegral_mono_on p.integrable.integrableOn (integrable_const M).integrableOn hDm
            fun x _ ↦ p.upper_bound_coe x
      _ = M * ν₀.real D := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (by
          calc ν₀.real D ≤ ν₀.real Set.univ := measureReal_mono (subset_univ D) (hν₀_fin _)
            _ = 1 := by dsimp [ν₀]; rw [intervalLebesgue_real_univ_of_le zero_le_one]; norm_num)
          hM.le
      _ = M := mul_one M⟩ ⟨D_star, hD_meas, hs_star, rfl⟩)
  refine csSup_le ⟨explorationPayoff d p D_star, D_star, hD_meas, hs_star, rfl⟩ ?_
  rintro _ ⟨D, hDm, hDd, rfl⟩
  rw [explorationPayoff_def, explorationPayoff_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd0.le)
  refine neyman_pearson_setIntegral_le p c hD_meas hDm (hs_star.trans hDd.symm) ?_ ?_
  · rintro x ⟨hx1, _⟩
    rcases hx1 with hgt | ⟨heq, _⟩
    · exact hgt.le
    · exact heq.ge
  · rintro x ⟨_, hnot⟩
    by_contra hgt; push Not at hgt
    exact hnot (Or.inl hgt)

/-- **Proposition 6 (`\label{fgg}`, optimal exploration regret rate)**: for `M > 1`,
`0 < α ≤ 1`, `lam > 0`, and `n : ℕ`, with $r = n + \alpha$, there exists a constant `C > 0`
(dependent only on `M, α, lam, n`, independent of `d`) such that for every `0 < d < 1` and
`t ≥ 1` there is a measurable strategy `D_t` choosing subsets of `[0, 1]` of Lebesgue measure `d`
satisfying
- for `n = 0`: `E_p[M_p - explorationPayoff d p (D_t(X^t))] ≤ d⁻¹ C t^(-α² / ((1 + 2α)(1 + α)))`,
- for `n > 0`: `E_p[M_p - explorationPayoff d p (D_t(X^t))] ≤ d⁻¹ C t^(-r / (2(1 + 2r)))`,
uniformly over all `p ∈ holderDensitySet M α lam n`. -/
theorem proposition_6 {M α lam : ℝ} (hM : 1 < M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (n : ℕ) :
    ∃ C > 0, ∀ {d : ℝ}, 0 < d → d < 1 → ∀ t : ℕ, 1 ≤ t →
      ∃ D_t : (Fin t → Set.Icc (0 : ℝ) 1) → Set (Set.Icc (0 : ℝ) 1),
        (∀ xs, MeasurableSet (D_t xs)) ∧
        (∀ xs, (intervalLebesgue 0 1).real (D_t xs) = d) ∧
        ∀ p ∈ holderDensitySet M α lam n,
          Integrable (fun xs ↦ optimalExplorationPayoff d p - explorationPayoff d p (D_t xs))
            (p.iidMeasure t) ∧
          (n = 0 →
            ∫ xs, (optimalExplorationPayoff d p - explorationPayoff d p (D_t xs))
              ∂(p.iidMeasure t) ≤
                d⁻¹ * C * (t : ℝ) ^ (-(α ^ 2 / ((1 + 2 * α) * (1 + α))))) ∧
          (0 < n →
            ∫ xs, (optimalExplorationPayoff d p - explorationPayoff d p (D_t xs))
              ∂(p.iidMeasure t) ≤
                d⁻¹ * C *
                  (t : ℝ) ^ (-(((n : ℝ) + α) / (2 * (1 + 2 * ((n : ℝ) + α)))))) := by
  let P := holderDensitySet M α lam n
  have hP_ne : P.Nonempty := holderDensitySet_nonempty hM.le hα hlam.le n
  obtain ⟨C₄, hC₄, hup₄⟩ := proposition_4_upper hM.le hα hα1 hlam.le n
  let r : ℝ := (n : ℝ) + α
  have hr : 0 < r := by positivity
  let α' : ℝ := if n = 0 then α else 1
  have hα'0 : 0 < α' := by dsimp [α']; split_ifs <;> linarith
  have hα'1 : α' ≤ 1 := by dsimp [α']; split_ifs <;> linarith
  let γ : ℝ := (1 + α') / α'
  have hγ_gt1 : 1 < γ := by
    dsimp [γ]; rw [one_lt_div hα'0]; linarith
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
  let κ : ℝ := α' * (2 * lam) ^ (-(1 / α')) / (α' + 1)
  have hκ_pos : 0 < κ := by positivity
  let C : ℝ := 4 * (2 / κ) ^ (1 / γ) * (C₄ + 1) ^ (1 / (2 * γ))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {d} hd0 hd1 t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  let δ : ℝ := (t : ℝ) ^ (-(r / (1 + 2 * r)))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos ht_pos _
  have hkl_fin : klCoveringNumber (δ / Real.sqrt (2 * M)) P ≠ ⊤ := by
    obtain ⟨_, _, ε₃, hε₃, hup3⟩ := klCoveringNumber_holder_upper hM.le hα hα1 hlam.le n
    let δ₀ := δ / Real.sqrt (2 * M)
    have hδ₀ : 0 < δ₀ := by positivity
    rcases lt_or_ge δ₀ ε₃ with hlt3 | _
    · exact (hup3 δ₀ hδ₀ hlt3).1
    · have hδ' : 0 < min δ₀ (ε₃ / 2) := lt_min hδ₀ (by positivity)
      have hne3 := (hup3 _ hδ' ((min_le_right _ _).trans_lt (by linarith))).1
      have hmono : klCoveringNumber δ₀ P ≤ klCoveringNumber (min δ₀ (ε₃ / 2)) P := by
        rw [klCoveringNumber_def, klCoveringNumber_def]
        exact le_iInf fun S ↦ le_iInf fun hSP ↦ le_iInf fun hcov ↦
          iInf_le_of_le S (iInf_le_of_le hSP (iInf_le _ fun q hq ↦
            let ⟨c, hcS, hd⟩ := hcov q hq
            ⟨c, hcS, hd.trans (min_le_left _ _)⟩))
      exact ne_top_of_le_ne_top hne3 hmono
  obtain ⟨G, hGP, _, hG_cov⟩ := exists_finset_klCover hkl_fin
  have hG_ne : G.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hP_ne
    obtain ⟨g₀, hg₀, _⟩ := hG_cov p₀ hp₀
    exact ⟨g₀, hg₀⟩
  let m : ℕ := G.card
  have hm_pos : 0 < m := hG_ne.card_pos
  let g : Fin m → BoundedDensity 0 1 M := fun k ↦ (G.equivFin.symm k).1
  have hg_mem : ∀ k : Fin m, g k ∈ P := fun k ↦ hGP (G.equivFin.symm k).2
  have hg_cont : ∀ k : Fin m, Continuous (g k) := fun k ↦ by
    have hcd := (hg_mem k).2.2.2.1.continuousOn
    have heq : (g k : Set.Icc (0 : ℝ) 1 → ℝ) =
        (Set.Icc (0 : ℝ) 1).domRestrict (densityExt (g k)) := by
      ext x; exact (densityExt_of_mem (g k) x.2).symm
    rw [heq]; exact continuousOn_iff_continuous_domRestrict.mp hcd
  have hopt_k : ∀ k : Fin m, ∃ D : Set (Set.Icc (0 : ℝ) 1),
      MeasurableSet D ∧ (intervalLebesgue 0 1).real D = d ∧
        optimalExplorationPayoff d (g k) = explorationPayoff d (g k) D :=
    fun k ↦ exists_optimal_exploration_set hd0 hd1 (g k) (hg_cont k)
  choose D_k hD_k_meas hD_k_vol hD_k_opt using hopt_k
  have hex_est : ∃ est : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
      Measurable est ∧ (∀ xs, est xs ∈ P) ∧
        ∀ p ∈ P, expectedHellingerRisk p t est ≤ (C₄ + 1) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) := by
    have h4 := hup₄ t ht
    have hne4 : {r_val : ℝ | ∃ est : (Fin t → Set.Icc (0 : ℝ) 1) → BoundedDensity 0 1 M,
        Measurable est ∧ (∀ xs, est xs ∈ P) ∧
          r_val = sSup ((fun p ↦ expectedHellingerRisk p t est) '' P)}.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hP_ne
      exact ⟨_, fun _ ↦ p₀, measurable_const, fun _ ↦ hp₀, rfl⟩
    have hrpow_pos : (0 : ℝ) < (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) := Real.rpow_pos_of_pos ht_pos _
    have hlt_inf : minimaxRiskSet P t < (C₄ + 1) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) := by
      have h4' : minimaxRiskSet P t ≤ C₄ * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) := h4
      linarith
    rw [minimaxRiskSet_def] at hlt_inf
    obtain ⟨r_val, ⟨est, hm, hmem, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne4 hlt_inf
    refine ⟨est, hm, hmem, fun p hp ↦ ?_⟩
    have hle_sup : expectedHellingerRisk p t est ≤
        sSup ((fun q ↦ expectedHellingerRisk q t est) '' P) :=
      le_csSup ⟨2, by rintro _ ⟨q, _, rfl⟩; exact expectedHellingerRisk_le_two zero_lt_one q t est⟩
        ⟨p, hp, rfl⟩
    exact hle_sup.trans hr_lt.le
  obtain ⟨est, hest_meas, hest_mem, hest_risk⟩ := hex_est
  classical
  let snap : BoundedDensity 0 1 M → Fin m := fun q ↦
    if h : ∃ i : ℕ, ∃ hi : i < m, dist q (g ⟨i, hi⟩) ≤ δ then
      ⟨Nat.find h, (Nat.find_spec h).1⟩
    else ⟨0, hm_pos⟩
  have hsnap_meas : Measurable snap := by
    refine measurable_to_countable' fun k ↦ ?_
    have hball_meas : ∀ j : Fin m, MeasurableSet {q : BoundedDensity 0 1 M | dist q (g j) ≤ δ} :=
      fun j ↦ (isClosed_le (continuous_id.dist continuous_const) continuous_const).measurableSet
    have hball_lt_meas : ∀ j : Fin m,
        MeasurableSet {q : BoundedDensity 0 1 M | δ < dist q (g j)} := fun j ↦ by
      have heq_set : {q : BoundedDensity 0 1 M | δ < dist q (g j)} =
          {q : BoundedDensity 0 1 M | dist q (g j) ≤ δ}ᶜ := by
        ext q; simp [not_le]
      rw [heq_set]
      exact (hball_meas j).compl
    have heq : snap ⁻¹' {k} =
        if k = ⟨0, hm_pos⟩ then
          ({q : BoundedDensity 0 1 M | dist q (g k) ≤ δ} ∩
              ⋂ j : Fin m, {q : BoundedDensity 0 1 M | j < k → δ < dist q (g j)}) ∪
            ⋂ j : Fin m, {q : BoundedDensity 0 1 M | δ < dist q (g j)}
        else
          {q : BoundedDensity 0 1 M | dist q (g k) ≤ δ} ∩
            ⋂ j : Fin m, {q : BoundedDensity 0 1 M | j < k → δ < dist q (g j)} := by
      ext q; simp only [snap, mem_preimage, mem_singleton_iff]
      by_cases hk0 : k = ⟨0, hm_pos⟩
      · rw [ite_eq_left hk0]
        by_cases hex : ∃ i : ℕ, ∃ hi : i < m, dist q (g ⟨i, hi⟩) ≤ δ
        · rw [dite_eq_left hex]
          have hfind0 : (⟨Nat.find hex, (Nat.find_spec hex).1⟩ : Fin m) = k ↔
              dist q (g k) ≤ δ ∧ ∀ j : Fin m, j < k → δ < dist q (g j) := by
            subst hk0
            have hn0 : (0 : ℕ) < m := hm_pos
            simp only [Fin.ext_iff, Nat.find_eq_iff]
            exact ⟨fun ⟨⟨hi, hd⟩, _⟩ ↦ ⟨hd, fun j hj ↦ by exact absurd hj (by
                change j.1 < 0 at hj; omega)⟩,
              fun ⟨hd, _⟩ ↦ ⟨⟨hn0, hd⟩, fun n hn ↦ by omega⟩⟩
          rw [hfind0]
          have hno : ¬ (∀ i : Fin m, δ < dist q (g i)) := by
            intro hno; obtain ⟨i, hi, hid⟩ := hex; exact not_le_of_gt (hno ⟨i, hi⟩) hid
          simp [hno]
        · rw [dite_eq_right hex]
          have hno : ∀ j : Fin m, δ < dist q (g j) := fun j ↦ by
            by_contra hle; exact hex ⟨j.1, j.2, not_lt.mp hle⟩
          simp [hk0, hno]
      · rw [ite_eq_right hk0]
        by_cases hex : ∃ i : ℕ, ∃ hi : i < m, dist q (g ⟨i, hi⟩) ≤ δ
        · rw [dite_eq_left hex]
          have hfind : (⟨Nat.find hex, (Nat.find_spec hex).1⟩ : Fin m) = k ↔
              dist q (g k) ≤ δ ∧ ∀ j : Fin m, j < k → δ < dist q (g j) := by
            simp only [Fin.ext_iff, Nat.find_eq_iff]
            constructor
            · rintro ⟨⟨hi, hd⟩, hmin⟩
              refine ⟨by convert hd, fun j hj ↦ ?_⟩
              by_contra hle
              exact hmin j.1 hj ⟨j.2, not_lt.mp hle⟩
            · rintro ⟨hd, hmin⟩
              refine ⟨⟨k.2, hd⟩, fun n hn ⟨hn_lt, hdn⟩ ↦ ?_⟩
              exact not_le_of_gt (hmin ⟨n, hn_lt⟩ hn) hdn
          simpa [mem_inter_iff, Set.mem_ofPred_eq, mem_iInter] using hfind
        · rw [dite_eq_right hex]
          have hnot_ball : ¬ dist q (g k) ≤ δ := fun hd ↦ hex ⟨k.1, k.2, hd⟩
          simp [Ne.symm hk0, hnot_ball]
    have hlt_inter_meas :
        MeasurableSet (⋂ j : Fin m, {q : BoundedDensity 0 1 M | j < k → δ < dist q (g j)}) := by
      refine MeasurableSet.iInter fun j ↦ ?_
      by_cases hjk : j < k
      · simpa [hjk] using hball_lt_meas j
      · have : {q : BoundedDensity 0 1 M | j < k → δ < dist q (g j)} = Set.univ := by
          ext q; simp [hjk]
        rw [this]
        exact MeasurableSet.univ
    rw [heq]
    split_ifs
    · exact ((hball_meas k).inter hlt_inter_meas).union (MeasurableSet.iInter hball_lt_meas)
    · exact (hball_meas k).inter hlt_inter_meas
  have hsnap_dist : ∀ q ∈ P, dist q (g (snap q)) ≤ δ := by
    intro q hq
    obtain ⟨g₀, hg₀_mem, hg₀_dist⟩ := hG_cov q hq
    let k₀ : Fin m := G.equivFin ⟨g₀, hg₀_mem⟩
    have hk₀ : dist q (g k₀) ≤ δ := by
      have hg₀_eq : g k₀ = g₀ := by dsimp [g, k₀]; simp
      rw [hg₀_eq]
      have hle_kl : hellingerDistDensity q g₀ ≤ klDistDensity q g₀ :=
        hellingerDistDensity_le_klDistDensity zero_lt_one q g₀
      have hM_ge1 : 1 ≤ M := q.one_le_M_zero_one
      have hsq2M : 1 ≤ Real.sqrt (2 * M) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      calc dist q g₀ = hellingerDistDensity q g₀ := rfl
        _ ≤ klDistDensity q g₀ := hle_kl
        _ ≤ δ / Real.sqrt (2 * M) := hg₀_dist
        _ ≤ δ / 1 := div_le_div_of_nonneg_left hδ_pos.le zero_lt_one hsq2M
        _ = δ := div_one δ
    have hex : ∃ i : ℕ, ∃ hi : i < m, dist q (g ⟨i, hi⟩) ≤ δ := ⟨k₀.1, k₀.2, hk₀⟩
    dsimp [snap]; rw [dite_eq_left hex]; exact (Nat.find_spec hex).2
  let D_t : (Fin t → Set.Icc (0 : ℝ) 1) → Set (Set.Icc (0 : ℝ) 1) :=
    fun xs ↦ D_k (snap (est xs))
  refine ⟨D_t, fun xs ↦ hD_k_meas _, fun xs ↦ hD_k_vol _, fun p hp ↦ ?_⟩
  have hp_cont : Continuous p := by
    have hcd := hp.2.2.2.1.continuousOn
    have heq : (p : Set.Icc (0 : ℝ) 1 → ℝ) =
        (Set.Icc (0 : ℝ) 1).domRestrict (densityExt p) := by
      ext x; exact (densityExt_of_mem p x.2).symm
    rw [heq]; exact continuousOn_iff_continuous_domRestrict.mp hcd
  let supDiff : Fin m → ℝ := fun k ↦ sSup ((fun x ↦ |p x - g k x|) '' Set.univ)
  have hsup_nn : ∀ k : Fin m, 0 ≤ supDiff k := fun k ↦
    le_trans (abs_nonneg _) (le_csSup ⟨2 * M, by
      rintro _ ⟨x, _, rfl⟩
      linarith [abs_sub (p x) (g k x), abs_of_nonneg (p.nonneg zero_lt_one x),
        abs_of_nonneg ((g k).nonneg zero_lt_one x), p.upper_bound_coe x, (g k).upper_bound_coe x]⟩
      ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, trivial, rfl⟩)
  have hsup_le_2M : ∀ k : Fin m, supDiff k ≤ 2 * M := fun k ↦
    csSup_le (Set.univ_nonempty.image _) fun _ ⟨x, _, hx⟩ ↦ hx ▸ by
      linarith [abs_sub (p x) (g k x), abs_of_nonneg (p.nonneg zero_lt_one x),
        abs_of_nonneg ((g k).nonneg zero_lt_one x), p.upper_bound_coe x, (g k).upper_bound_coe x]
  have hreg_nonneg : ∀ xs, 0 ≤ optimalExplorationPayoff d p - explorationPayoff d p (D_t xs) := by
    intro xs
    have hle : explorationPayoff d p (D_t xs) ≤ optimalExplorationPayoff d p := by
      rw [optimalExplorationPayoff_def]
      refine le_csSup ⟨d⁻¹ * M, ?_⟩ ⟨D_t xs, hD_k_meas _, hD_k_vol _, rfl⟩
      rintro _ ⟨D, hDm, hDd, rfl⟩
      rw [explorationPayoff_def]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd0.le)
      calc ∫ x in D, p x ∂(intervalLebesgue 0 1)
          ≤ ∫ _ in D, M ∂(intervalLebesgue 0 1) :=
            setIntegral_mono_on p.integrable.integrableOn (integrable_const M).integrableOn hDm
              fun x _ ↦ p.upper_bound_coe x
        _ = M * (intervalLebesgue 0 1).real D := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left (by
            calc (intervalLebesgue 0 1).real D ≤ (intervalLebesgue 0 1).real Set.univ :=
                  measureReal_mono (subset_univ D)
              _ = 1 := by rw [intervalLebesgue_real_univ_of_le zero_le_one]; norm_num)
            (zero_le_one.trans hM.le)
        _ = M := mul_one M
    linarith
  have hreg_le_sup : ∀ xs,
      optimalExplorationPayoff d p - explorationPayoff d p (D_t xs) ≤
        2 * (d⁻¹ * supDiff (snap (est xs))) := by
    intro xs
    let k := snap (est xs)
    have hsup_bdd : BddAbove ((fun x ↦ |p x - g k x|) '' Set.univ) :=
      ⟨2 * M, by
        rintro _ ⟨x, _, rfl⟩
        linarith [abs_sub (p x) (g k x), abs_of_nonneg (p.nonneg zero_lt_one x),
          abs_of_nonneg ((g k).nonneg zero_lt_one x), p.upper_bound_coe x, (g k).upper_bound_coe x]⟩
    have hpt_bd : ∀ x : Set.Icc (0 : ℝ) 1, |p x - g k x| ≤ supDiff k :=
      fun x ↦ le_csSup hsup_bdd ⟨x, trivial, rfl⟩
    have hdiff_set : ∀ D : Set (Set.Icc (0 : ℝ) 1), MeasurableSet D →
        (intervalLebesgue 0 1).real D = d →
        |explorationPayoff d p D - explorationPayoff d (g k) D| ≤ d⁻¹ * supDiff k := by
      intro D hDm hDd
      rw [explorationPayoff_def, explorationPayoff_def, ← mul_sub, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hd0.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd0.le)
      calc |∫ x in D, p x ∂(intervalLebesgue 0 1) - ∫ x in D, g k x ∂(intervalLebesgue 0 1)|
          = |∫ x in D, (p x - g k x) ∂(intervalLebesgue 0 1)| := by
            rw [← integral_sub p.integrable.integrableOn (g k).integrable.integrableOn]
        _ ≤ ∫ x in D, |p x - g k x| ∂(intervalLebesgue 0 1) := abs_integral_le_integral_abs
        _ ≤ ∫ _ in D, supDiff k ∂(intervalLebesgue 0 1) :=
            setIntegral_mono_on (p.integrable.sub (g k).integrable).abs.integrableOn
              (integrable_const (supDiff k)).integrableOn hDm fun x _ ↦ hpt_bd x
        _ = supDiff k * (intervalLebesgue 0 1).real D := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ supDiff k * 1 := mul_le_mul_of_nonneg_left (by
            calc (intervalLebesgue 0 1).real D ≤ (intervalLebesgue 0 1).real Set.univ :=
                  measureReal_mono (subset_univ D)
              _ = 1 := by rw [intervalLebesgue_real_univ_of_le zero_le_one]; norm_num)
            (hsup_nn k)
        _ = supDiff k := mul_one _
    have hMp_le : optimalExplorationPayoff d p ≤
        explorationPayoff d (g k) (D_k k) + d⁻¹ * supDiff k := by
      rw [optimalExplorationPayoff_def]
      refine csSup_le ⟨explorationPayoff d p (D_k k), D_k k, hD_k_meas k, hD_k_vol k, rfl⟩ ?_
      rintro _ ⟨D, hDm, hDd, rfl⟩
      have h1 : explorationPayoff d p D ≤ explorationPayoff d (g k) D + d⁻¹ * supDiff k := by
        linarith [le_abs_self (explorationPayoff d p D - explorationPayoff d (g k) D),
          hdiff_set D hDm hDd]
      have h2 : explorationPayoff d (g k) D ≤ optimalExplorationPayoff d (g k) := by
        rw [optimalExplorationPayoff_def]
        exact le_csSup ⟨d⁻¹ * M, by
          rintro _ ⟨D', hDm', hDd', rfl⟩
          rw [explorationPayoff_def]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd0.le)
          calc ∫ x in D', g k x ∂(intervalLebesgue 0 1)
              ≤ ∫ _ in D', M ∂(intervalLebesgue 0 1) :=
                setIntegral_mono_on (g k).integrable.integrableOn (integrable_const M).integrableOn
                  hDm' fun x _ ↦ (g k).upper_bound_coe x
            _ = M * (intervalLebesgue 0 1).real D' := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ M * 1 := mul_le_mul_of_nonneg_left (by
                calc (intervalLebesgue 0 1).real D' ≤ (intervalLebesgue 0 1).real Set.univ :=
                      measureReal_mono (subset_univ D')
                  _ = 1 := by rw [intervalLebesgue_real_univ_of_le zero_le_one]; norm_num)
                (zero_le_one.trans hM.le)
            _ = M := mul_one M⟩ ⟨D, hDm, hDd, rfl⟩
      rw [hD_k_opt k] at h2
      linarith
    have hgk_le : explorationPayoff d (g k) (D_k k) ≤
        explorationPayoff d p (D_k k) + d⁻¹ * supDiff k := by
      linarith [neg_le_abs (explorationPayoff d p (D_k k) - explorationPayoff d (g k) (D_k k)),
        hdiff_set (D_k k) (hD_k_meas k) (hD_k_vol k)]
    have htotal : optimalExplorationPayoff d p ≤
        explorationPayoff d p (D_k k) + 2 * (d⁻¹ * supDiff k) := by
      linarith [hMp_le, hgk_le]
    exact sub_le_iff_le_add'.mpr htotal
  have hreg_meas : Measurable
      (fun xs ↦ optimalExplorationPayoff d p - explorationPayoff d p (D_t xs)) := by
    have hcomp : (fun xs ↦ explorationPayoff d p (D_t xs)) =
        (fun k : Fin m ↦ explorationPayoff d p (D_k k)) ∘ (snap ∘ est) := rfl
    refine measurable_const.sub ?_
    rw [hcomp]
    exact (measurable_of_finite _).comp (hsnap_meas.comp hest_meas)
  have hint_reg : Integrable
      (fun xs ↦ optimalExplorationPayoff d p - explorationPayoff d p (D_t xs))
      (p.iidMeasure t) := by
    refine (integrable_const (2 * (d⁻¹ * (2 * M)))).mono' hreg_meas.aestronglyMeasurable ?_
    filter_upwards with xs
    rw [Real.norm_of_nonneg (hreg_nonneg xs)]
    exact (hreg_le_sup xs).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hsup_le_2M (snap (est xs))) (inv_nonneg.mpr hd0.le))
        zero_le_two)
  refine ⟨hint_reg, ?_⟩
  have hmain_rate :
      ∫ xs, (optimalExplorationPayoff d p - explorationPayoff d p (D_t xs)) ∂(p.iidMeasure t) ≤
        d⁻¹ * C * (t : ℝ) ^ (-(r / (γ * (1 + 2 * r)))) := by
    have hhol_α' : ∀ q ∈ P, ∀ x y : Set.Icc (0 : ℝ) 1,
        |q x - q y| ≤ lam * |(x : ℝ) - (y : ℝ)| ^ α' := by
      intro q hq x y
      by_cases hn0 : n = 0
      · have hα'_eq : α' = α := by simp [α', hn0]
        rw [hα'_eq]
        have h := hq.2.2.2.2.2 x.1 x.2 y.1 y.2
        simp only [hn0, iteratedDerivWithin_zero, densityExt_of_mem _ x.2,
          densityExt_of_mem _ y.2] at h
        exact h
      · have hα'_eq : α' = 1 := by simp [α', hn0]
        rw [hα'_eq, Real.rpow_one]
        have hlip := isHolderDensityFn_lipschitz_of_one_le hq (by omega) x.2 y.2
        simpa only [densityExt_of_mem _ x.2, densityExt_of_mem _ y.2] using hlip
    have hpt_pow : ∀ xs,
        (supDiff (snap (est xs))) ^ (2 * γ) ≤
          (2 / κ) ^ 2 * (2 * hellingerSqDensity p (est xs) + 2 * δ ^ 2) := by
      intro xs
      let k := snap (est xs)
      have hk_nn := hsup_nn k
      have hinterp := l1NormDiff_ge_holder_lInf hα'0 hlam p (g k) hp_cont (hg_cont k)
        (hhol_α' p hp) (hhol_α' (g k) (hg_mem k))
      have htv := tvDensity_le_two_mul_hellinger zero_lt_one p (g k)
      have hsup_γ : (supDiff k) ^ γ ≤ (2 / κ) * dist p (g k) := by
        have h1 : κ * (supDiff k) ^ γ ≤ 2 * dist p (g k) := hinterp.trans htv
        calc (supDiff k) ^ γ = (κ * (supDiff k) ^ γ) / κ := by field_simp [hκ_pos.ne']
          _ ≤ (2 * dist p (g k)) / κ := div_le_div_of_nonneg_right h1 hκ_pos.le
          _ = (2 / κ) * dist p (g k) := by ring
      have hdist_tri : dist p (g k) ≤ dist p (est xs) + δ :=
        (dist_triangle p (est xs) (g k)).trans
          (add_le_add_right (hsnap_dist (est xs) (hest_mem xs)) _)
      have hdist_sq : dist p (g k) ^ 2 ≤ 2 * hellingerSqDensity p (est xs) + 2 * δ ^ 2 := by
        calc dist p (g k) ^ 2 ≤ (dist p (est xs) + δ) ^ 2 :=
              pow_le_pow_left₀ dist_nonneg hdist_tri 2
          _ ≤ 2 * dist p (est xs) ^ 2 + 2 * δ ^ 2 := by nlinarith [sq_nonneg (dist p (est xs) - δ)]
          _ = 2 * hellingerSqDensity p (est xs) + 2 * δ ^ 2 := by
              rw [show dist p (est xs) = hellingerDistDensity p (est xs) from rfl,
                hellingerDistDensity_sq]
      calc (supDiff k) ^ (2 * γ)
          = ((supDiff k) ^ γ) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast ((supDiff k) ^ γ) 2, ← Real.rpow_mul hk_nn]
            norm_num [mul_comm]
        _ ≤ ((2 / κ) * dist p (g k)) ^ 2 :=
            pow_le_pow_left₀ (Real.rpow_nonneg hk_nn _) hsup_γ 2
        _ = (2 / κ) ^ 2 * dist p (g k) ^ 2 := by ring
        _ ≤ (2 / κ) ^ 2 * (2 * hellingerSqDensity p (est xs) + 2 * δ ^ 2) :=
            mul_le_mul_of_nonneg_left hdist_sq (by positivity)
    let q_exp : ℝ := 2 * γ
    have hq_gt1 : 1 < q_exp := by dsimp [q_exp]; linarith
    have hq_pos : 0 < q_exp := zero_lt_one.trans hq_gt1
    have hsup_meas : Measurable (fun xs ↦ supDiff (snap (est xs))) :=
      (measurable_of_finite supDiff).comp (hsnap_meas.comp hest_meas)
    have hsup_int : Integrable (fun xs ↦ supDiff (snap (est xs))) (p.iidMeasure t) := by
      refine (integrable_const (2 * M)).mono' hsup_meas.aestronglyMeasurable ?_
      filter_upwards with xs
      rw [Real.norm_of_nonneg (hsup_nn _)]
      exact hsup_le_2M _
    have hsup_pow_int :
        Integrable (fun xs ↦ (supDiff (snap (est xs))) ^ q_exp) (p.iidMeasure t) := by
      refine (integrable_const ((2 * M) ^ q_exp)).mono'
        (hsup_meas.pow_const q_exp).aestronglyMeasurable ?_
      filter_upwards with xs
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hsup_nn _) _)]
      exact Real.rpow_le_rpow (hsup_nn _) (hsup_le_2M _) hq_pos.le
    set m_sup := ∫ xs, supDiff (snap (est xs)) ∂(p.iidMeasure t)
    have hm_nn : 0 ≤ m_sup := integral_nonneg fun xs ↦ hsup_nn _
    have hjensen : m_sup ^ q_exp ≤ ∫ xs, (supDiff (snap (est xs))) ^ q_exp ∂(p.iidMeasure t) := by
      rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
      · rw [← hm0, Real.zero_rpow hq_pos.ne']
        exact integral_nonneg fun _ ↦ Real.rpow_nonneg (hsup_nn _) _
      · have hpt_tan : ∀ xs,
            m_sup ^ q_exp + q_exp * m_sup ^ (q_exp - 1) * (supDiff (snap (est xs)) - m_sup) ≤
              (supDiff (snap (est xs))) ^ q_exp := fun xs ↦ by
          have hy_nn := hsup_nn (snap (est xs))
          have ht := rpow_ge_tangent_one (div_nonneg hy_nn hm_pos.le) hq_gt1.le
          have hmul := mul_le_mul_of_nonneg_left ht (Real.rpow_pos_of_pos hm_pos q_exp).le
          rw [Real.div_rpow hy_nn hm_pos.le,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hm_pos q_exp).ne'] at hmul
          have hpow1 : m_sup ^ q_exp * (q_exp * (supDiff (snap (est xs)) / m_sup - 1)) =
              q_exp * m_sup ^ (q_exp - 1) * (supDiff (snap (est xs)) - m_sup) := by
            have h1 : m_sup ^ q_exp = m_sup ^ (q_exp - 1) * m_sup := by
              conv_rhs => rhs; rw [← Real.rpow_one m_sup]
              rw [← Real.rpow_add hm_pos, sub_add_cancel]
            rw [h1]; field_simp [hm_pos.ne']
          linarith
        have hint_tan := integral_mono ((integrable_const (m_sup ^ q_exp)).add
          ((hsup_int.sub (integrable_const m_sup)).const_mul (q_exp * m_sup ^ (q_exp - 1))))
          hsup_pow_int hpt_tan
        have hlin_int :
            ∫ x : Fin t → Set.Icc (0 : ℝ) 1,
                (m_sup ^ q_exp +
                  q_exp * m_sup ^ (q_exp - 1) * (supDiff (snap (est x)) - m_sup))
                ∂(p.iidMeasure t) = m_sup ^ q_exp := by
          have hadd := integral_add (integrable_const (m_sup ^ q_exp))
            ((hsup_int.sub (integrable_const m_sup)).const_mul (q_exp * m_sup ^ (q_exp - 1)))
          change ∫ x : Fin t → Set.Icc (0 : ℝ) 1,
              (m_sup ^ q_exp +
                q_exp * m_sup ^ (q_exp - 1) * (supDiff (snap (est x)) - m_sup))
              ∂(p.iidMeasure t) =
            (∫ _ : Fin t → Set.Icc (0 : ℝ) 1, m_sup ^ q_exp ∂(p.iidMeasure t)) +
              ∫ x : Fin t → Set.Icc (0 : ℝ) 1,
                q_exp * m_sup ^ (q_exp - 1) * (supDiff (snap (est x)) - m_sup)
                ∂(p.iidMeasure t) at hadd
          rw [hadd, integral_const_mul, integral_sub hsup_int (integrable_const m_sup)]
          simp [m_sup]
        exact hlin_int.symm.trans_le hint_tan
    have hE_pow_le :
        ∫ xs, (supDiff (snap (est xs))) ^ q_exp ∂(p.iidMeasure t) ≤
          (2 / κ) ^ 2 * (4 * (C₄ + 1) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r)))) := by
      have hint_rhs :
          ∫ xs, (2 / κ) ^ 2 * (2 * hellingerSqDensity p (est xs) + 2 * δ ^ 2) ∂(p.iidMeasure t) =
            (2 / κ) ^ 2 * (2 * expectedHellingerRisk p t est + 2 * δ ^ 2) := by
        rw [integral_const_mul, integral_add
          ((integrable_hellingerSq_comp zero_lt_one p (p.iidMeasure t) hest_meas).const_mul 2)
          (integrable_const _), integral_const_mul, expectedHellingerRisk_def]
        simp only [integral_const, probReal_univ, one_smul]
      have hδ_sq : δ ^ 2 = (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) := by
        dsimp [δ]; rw [← Real.rpow_natCast ((t : ℝ) ^ (-(r / (1 + 2 * r)))) 2,
          ← Real.rpow_mul ht_pos.le]; push_cast; congr 1; ring
      have hrisk_p := hest_risk p hp
      have hint_maj : Integrable (fun xs ↦ (2 / κ) ^ 2 *
          (2 * hellingerSqDensity p (est xs) + 2 * δ ^ 2)) (p.iidMeasure t) :=
        (((integrable_hellingerSq_comp zero_lt_one p (p.iidMeasure t) hest_meas).const_mul 2).add
          (integrable_const (2 * δ ^ 2))).const_mul ((2 / κ) ^ 2)
      have h1 := integral_mono hsup_pow_int hint_maj hpt_pow
      rw [hint_rhs] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hδ_sq]
      calc 2 * expectedHellingerRisk p t est + 2 * (t : ℝ) ^ (-(2 * r / (1 + 2 * r)))
          ≤ 2 * ((C₄ + 1) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r)))) +
              2 * ((C₄ + 1) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r)))) :=
            add_le_add (mul_le_mul_of_nonneg_left hrisk_p (by norm_num))
              (mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (Real.rpow_pos_of_pos ht_pos _).le (by linarith))
                (by norm_num))
        _ = 4 * (C₄ + 1) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))) := by ring
    have hm_le : 2 * m_sup ≤ C * (t : ℝ) ^ (-(r / (γ * (1 + 2 * r)))) := by
      have h1 : m_sup ≤
          ((2 / κ) ^ 2 * (4 * (C₄ + 1) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))))) ^ (1 / q_exp) := by
        calc m_sup = (m_sup ^ q_exp) ^ (1 / q_exp) := by
              rw [← Real.rpow_mul hm_nn, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
          _ ≤ (∫ xs, (supDiff (snap (est xs))) ^ q_exp ∂(p.iidMeasure t)) ^ (1 / q_exp) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hm_nn _) hjensen (by positivity)
          _ ≤ ((2 / κ) ^ 2 * (4 * (C₄ + 1) * (t : ℝ) ^ (-(2 * r / (1 + 2 * r))))) ^ (1 / q_exp) :=
              Real.rpow_le_rpow (integral_nonneg fun xs ↦ Real.rpow_nonneg (hsup_nn _) _)
                hE_pow_le (by positivity)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 / κ) 2, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul ht_pos.le] at h1
      have h4_le : (4 : ℝ) ^ (1 / q_exp) ≤ 2 := by
        calc (4 : ℝ) ^ (1 / q_exp) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_div_le_one_div_of_le (by norm_num)
                (by dsimp [q_exp]; linarith))
          _ = 2 := by
              rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
      have hexp_t : -(2 * r / (1 + 2 * r)) * (1 / q_exp) = -(r / (γ * (1 + 2 * r))) := by
        dsimp [q_exp]; field_simp [hγ_pos.ne', (by positivity : 1 + 2 * r ≠ 0)]
      have hexp_k : ((2 : ℕ) : ℝ) * (1 / q_exp) = 1 / γ := by
        dsimp [q_exp]; field_simp [hγ_pos.ne']
      rw [hexp_t, hexp_k] at h1
      have hm1 := mul_le_mul_of_nonneg_left h1 zero_le_two
      refine hm1.trans ?_
      dsimp [C, q_exp]
      rw [Real.mul_rpow (by positivity) (by positivity)]
      calc 2 * ((2 / κ) ^ (1 / γ) * ((4 : ℝ) ^ (1 / (2 * γ)) * (C₄ + 1) ^ (1 / (2 * γ)) *
            (t : ℝ) ^ (-(r / (γ * (1 + 2 * r))))))
          ≤ 2 * ((2 / κ) ^ (1 / γ) * (2 * (C₄ + 1) ^ (1 / (2 * γ)) *
            (t : ℝ) ^ (-(r / (γ * (1 + 2 * r)))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h4_le (by positivity)) (by positivity)) (by positivity))
              zero_le_two
        _ = 4 * (2 / κ) ^ (1 / γ) * (C₄ + 1) ^ (1 / (2 * γ)) *
              (t : ℝ) ^ (-(r / (γ * (1 + 2 * r)))) := by ring
    calc ∫ xs, (optimalExplorationPayoff d p - explorationPayoff d p (D_t xs)) ∂(p.iidMeasure t)
        ≤ ∫ xs, 2 * (d⁻¹ * supDiff (snap (est xs))) ∂(p.iidMeasure t) :=
          integral_mono hint_reg ((hsup_int.const_mul d⁻¹).const_mul 2) hreg_le_sup
      _ = 2 * (d⁻¹ * m_sup) := by rw [integral_const_mul, integral_const_mul]
      _ = d⁻¹ * (2 * m_sup) := by ring
      _ ≤ d⁻¹ * (C * (t : ℝ) ^ (-(r / (γ * (1 + 2 * r))))) :=
          mul_le_mul_of_nonneg_left hm_le (inv_nonneg.mpr hd0.le)
      _ = d⁻¹ * C * (t : ℝ) ^ (-(r / (γ * (1 + 2 * r)))) := by ring
  constructor
  · intro hn0
    refine hmain_rate.trans_eq ?_
    have hα'_eq : α' = α := by simp [α', hn0]
    have hr_eq : r = α := by simp [r, hn0]
    have hγ_eq : γ = (1 + α) / α := by simp [γ, hα'_eq]
    rw [hr_eq, hγ_eq]
    congr 2
    field_simp [hα.ne', (by positivity : 1 + 2 * α ≠ 0), (by positivity : 1 + α ≠ 0)]
  · intro hn_pos
    refine hmain_rate.trans_eq ?_
    have hα'_eq : α' = 1 := by simp [α', hn_pos.ne']
    have hγ_eq : γ = 2 := by dsimp [γ]; rw [hα'_eq]; norm_num
    rw [hγ_eq]

end Exploration

/-! ### 2. Information Demand First-Order Condition (Section 6) -/

section InformationDemand

/-- Net expected payoff `1 - K t^(-2r / (1 + 2r)) - π t` when committing to `t` samples at
unit price `π` (Section 6, line 789). -/
@[expose] noncomputable def infoDemandValue (K r pi t : ℝ) : ℝ :=
  1 - K * t ^ (-(2 * r / (1 + 2 * r))) - pi * t

/-- Definitional unfolding of `infoDemandValue`. -/
theorem infoDemandValue_def (K r pi t : ℝ) :
    infoDemandValue K r pi t = 1 - K * t ^ (-(2 * r / (1 + 2 * r))) - pi * t := rfl

/-- Optimal sample demand `t*(π) = ((2 r K / (1 + 2 r)) π⁻¹)^((1 + 2 r) / (1 + 4 r))` solving
the Section 6 first-order condition `d/dt [1 - K t^(-2r/(1+2r)) - π t] = 0`. -/
@[expose] noncomputable def optimalInfoDemand (K r pi : ℝ) : ℝ :=
  ((2 * r * K / (1 + 2 * r)) * pi⁻¹) ^ ((1 + 2 * r) / (1 + 4 * r))

/-- Definitional unfolding of `optimalInfoDemand`. -/
theorem optimalInfoDemand_def (K r pi : ℝ) :
    optimalInfoDemand K r pi =
      ((2 * r * K / (1 + 2 * r)) * pi⁻¹) ^ ((1 + 2 * r) / (1 + 4 * r)) := rfl

/-- Global concavity optimality of `optimalInfoDemand K r pi`: for all `K > 0`, `r > 0`, `pi > 0`,
and any sample size `t > 0`,
`infoDemandValue K r pi t ≤ infoDemandValue K r pi (optimalInfoDemand K r pi)`. -/
theorem infoDemandValue_le_optimal {K r pi t : ℝ} (hK : 0 < K) (hr : 0 < r) (hpi : 0 < pi)
    (ht : 0 < t) :
    infoDemandValue K r pi t ≤ infoDemandValue K r pi (optimalInfoDemand K r pi) := by
  let a : ℝ := 2 * r / (1 + 2 * r)
  have ha_pos : 0 < a := by positivity
  let t_star := optimalInfoDemand K r pi
  have ht_star_pos : 0 < t_star := Real.rpow_pos_of_pos (by positivity) _
  have hconv_one : ∀ u : ℝ, 0 < u → 1 - a * (u - 1) ≤ u ^ (-a) := by
    intro u hu
    have hdiff : ∀ s : ℝ, 0 < s → HasDerivAt (fun x : ℝ ↦ x ^ (-a)) (-a * s ^ (-a - 1)) s :=
      fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    rcases le_total 1 u with h1u | hu1
    · rcases eq_or_lt_of_le h1u with rfl | hlt
      · simp
      · obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-a))
          (fun x ↦ -a * x ^ (-a - 1)) hlt
          (ContinuousOn.rpow_const continuousOn_id
            fun x hx ↦ Or.inl (zero_lt_one.trans_le hx.1).ne')
          (fun x hx ↦ hdiff x (zero_lt_one.trans hx.1))
        have hslope : u ^ (-a) - 1 = -a * c ^ (-a - 1) * (u - 1) := by
          rw [hmc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]; simp
        have hc_le1 : c ^ (-a - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hc.1.le (by linarith)
        have hmul_a : a * c ^ (-a - 1) ≤ a := mul_le_of_le_one_right ha_pos.le hc_le1
        nlinarith [sub_pos.mpr hlt]
    · rcases eq_or_lt_of_le hu1 with rfl | hlt
      · simp
      · obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-a))
          (fun x ↦ -a * x ^ (-a - 1)) hlt
          (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hu.trans_le hx.1).ne')
          (fun x hx ↦ hdiff x (hu.trans hx.1))
        have hslope : 1 - u ^ (-a) = -a * c ^ (-a - 1) * (1 - u) := by
          rw [hmc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]; simp
        have hc_ge1 : 1 ≤ c ^ (-a - 1) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hu.trans hc.1) hc.2.le (by linarith)
        have hmul_a : a ≤ a * c ^ (-a - 1) := le_mul_of_one_le_right ha_pos.le hc_ge1
        nlinarith [sub_pos.mpr hlt]
  have htan := hconv_one (t / t_star) (div_pos ht ht_star_pos)
  have hmul := mul_le_mul_of_nonneg_left htan (Real.rpow_pos_of_pos ht_star_pos (-a)).le
  rw [Real.div_rpow ht.le ht_star_pos.le,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos ht_star_pos (-a)).ne'] at hmul
  have hfoc : K * a * t_star ^ (-a - 1) = pi := by
    have hexp : ((1 + 2 * r) / (1 + 4 * r)) * (-a - 1) = -1 := by
      dsimp [a]; field_simp [(by positivity : 1 + 2 * r ≠ 0), (by positivity : 1 + 4 * r ≠ 0)]; ring
    dsimp [t_star, optimalInfoDemand]
    rw [← Real.rpow_mul (by positivity), hexp, Real.rpow_neg_one, mul_inv, inv_inv]
    have hKa : K * a = 2 * r * K / (1 + 2 * r) := by dsimp [a]; ring
    rw [hKa]
    field_simp [(by positivity : 2 * r * K / (1 + 2 * r) ≠ 0)]
  have hterm : t_star ^ (-a) * (1 - a * (t / t_star - 1)) =
      t_star ^ (-a) - a * t_star ^ (-a - 1) * (t - t_star) := by
    have h1 : t_star ^ (-a) = t_star ^ (-a - 1) * t_star := by
      conv_rhs => rhs; rw [← Real.rpow_one t_star]
      rw [← Real.rpow_add ht_star_pos, sub_add_cancel]
    rw [h1]; field_simp [ht_star_pos.ne']
  rw [hterm] at hmul
  have hK_mul := mul_le_mul_of_nonneg_left hmul hK.le
  rw [infoDemandValue_def, infoDemandValue_def]
  change 1 - K * t ^ (-a) - pi * t ≤ 1 - K * t_star ^ (-a) - pi * t_star
  nlinarith [hfoc]

end InformationDemand

end Papers.arxiv_2408_14949
