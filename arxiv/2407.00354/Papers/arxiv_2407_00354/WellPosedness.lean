module

public import Papers.arxiv_2407_00354.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall

/-!
# Global Well-Posedness and Semi-Explicit Representation (`arXiv:2407.00354`)

Establishes the semi-explicit exponential representation, support conservation, differentiation
under the integral, uniqueness, and global existence in $C(\mathbb{R}_+; L^1(\mathbb{R}))$ for the
nonlocal phenotype selection Cauchy problem (`\label{selection11}`, `\label{star}`).

## Main declarations

- `Papers.arxiv_2407_00354.semiExplicit_formula`, `Papers.arxiv_2407_00354.support_conservation`:
  every selection solution with $c_0 \ge 0$ obeys $u(t, x) = u_0(x)\exp(\int_0^t G(x, \rho(s))\,ds)$
  and preserves $\{x \mid u(t, x) > 0\} = \{x \mid u_0(x) > 0\}$.
- `Papers.arxiv_2407_00354.hasDerivAt_integral_mul`, `Papers.arxiv_2407_00354.hasDerivAt_totalMass`:
  differentiation under the integral against bounded measurable test functions and total mass.
- `Papers.arxiv_2407_00354.selectionSolution_unique`: global uniqueness of selection solutions for
  $c_0 \ge 0$ and bounded $b, d$.
- `Papers.arxiv_2407_00354.exists_selectionSolution`,
  `Papers.arxiv_2407_00354.existsUnique_selectionSolution`,
  `Papers.arxiv_2407_00354.existsUnique_selectionSolution_of_assume1`: global existence and
  uniqueness on $[0, \infty)$ via iterated Picard contraction on $C([0, T], \mathbb{R})$ and
  interval gluing.

## Source correspondence

`main.tex` (Sections 1–2):
- `\label{selection11}` (lines 128–135, 192):
  `Papers.arxiv_2407_00354.existsUnique_selectionSolution`,
  `Papers.arxiv_2407_00354.existsUnique_selectionSolution_of_assume1`,
  `Papers.arxiv_2407_00354.selectionSolution_unique`,
  `Papers.arxiv_2407_00354.exists_selectionSolution`.
- `\label{star}` (lines 193–195, 326–329): `Papers.arxiv_2407_00354.semiExplicit_formula`,
  `Papers.arxiv_2407_00354.support_conservation`.
- `\label{eq3}` (lines 221–223): `Papers.arxiv_2407_00354.hasDerivAt_integral_mul`,
  `Papers.arxiv_2407_00354.hasDerivAt_totalMass`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped intervalIntegral NNReal Topology

namespace Papers.arxiv_2407_00354

/-! ### 1. Semi-Explicit Formula, Support Conservation, and Integral Derivative -/

section SemiExplicitAndDerivative

private lemma exp_sub_abs_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a - b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hab
      Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
    have hcb : Real.exp c ≤ Real.exp (max a b) :=
      Real.exp_le_exp.mpr (hc.2.le.trans (le_max_right _ _))
    have hdiff : Real.exp b - Real.exp a = Real.exp c * (b - a) := by
      have hb0 : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      rw [hslope, div_mul_cancel₀ _ hb0]
    rw [abs_sub_comm a b, abs_sub_comm (Real.exp a) (Real.exp b), hdiff, abs_mul,
      abs_of_pos (Real.exp_pos c)]
    exact mul_le_mul_of_nonneg_right hcb (abs_nonneg _)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hba
      Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
    have hca : Real.exp c ≤ Real.exp (max a b) :=
      Real.exp_le_exp.mpr (hc.2.le.trans (le_max_left _ _))
    have hdiff : Real.exp a - Real.exp b = Real.exp c * (a - b) := by
      have ha0 : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
      rw [hslope, div_mul_cancel₀ _ ha0]
    rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos c)]
    exact mul_le_mul_of_nonneg_right hca (abs_nonneg _)

private lemma exp_sub_linear_le {b d a₁ a₂ q₁ q₂ b_M d_M T A B : ℝ}
    (hbM : 0 ≤ b_M) (hb : |b| ≤ b_M) (hd : 0 ≤ d) (hdM : d ≤ d_M)
    (ha₁ : 0 ≤ a₁) (ha₁T : a₁ ≤ T) (hq₁ : 0 ≤ q₁)
    (ha₂ : 0 ≤ a₂) (ha₂T : a₂ ≤ T) (hq₂ : 0 ≤ q₂)
    (hA : |a₁ - a₂| ≤ A) (hB : |q₁ - q₂| ≤ B) :
    |Real.exp (b * a₁ - d * q₁) - Real.exp (b * a₂ - d * q₂)| ≤
      Real.exp (b_M * T) * (b_M * A + d_M * B) := by
  have hdM_nn : 0 ≤ d_M := hd.trans hdM
  have h1 : b * a₁ - d * q₁ ≤ b_M * T := by
    have hbm : b * a₁ ≤ b_M * T :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) ha₁).trans (mul_le_mul hb ha₁T ha₁ hbM)
    linarith [mul_nonneg hd hq₁]
  have h2 : b * a₂ - d * q₂ ≤ b_M * T := by
    have hbm : b * a₂ ≤ b_M * T :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) ha₂).trans (mul_le_mul hb ha₂T ha₂ hbM)
    linarith [mul_nonneg hd hq₂]
  refine (exp_sub_abs_le _ _).trans (mul_le_mul (Real.exp_le_exp.mpr (max_le h1 h2)) ?_
    (abs_nonneg _) (Real.exp_pos _).le)
  calc |b * a₁ - d * q₁ - (b * a₂ - d * q₂)|
      = |b * (a₁ - a₂) - d * (q₁ - q₂)| := by ring_nf
    _ ≤ |b * (a₁ - a₂)| + |d * (q₁ - q₂)| := abs_sub _ _
    _ = |b| * |a₁ - a₂| + d * |q₁ - q₂| := by rw [abs_mul, abs_mul, abs_of_nonneg hd]
    _ ≤ b_M * A + d_M * B :=
        add_le_add (mul_le_mul hb hA (abs_nonneg _) hbM) (mul_le_mul hdM hB (abs_nonneg _) hdM_nn)

private lemma continuousOn_intervalIntegral_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) : ContinuousOn (fun t ↦ ∫ s in 0..t, g s) (Ici 0) := by
  intro t ht
  have hT : 0 ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hint : IntervalIntegrable g volume 0 (t + 1) :=
    (hg.mono (fun s hs ↦ mem_Ici.mpr (by rw [uIcc_of_le hT] at hs; exact hs.1))).intervalIntegrable
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint
    (left_mem_uIcc (a := (0 : ℝ)) (b := t + 1))
  rw [uIcc_of_le hT] at hprim
  have hnhds : Icc 0 (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t := by
    rw [mem_nhdsWithin]
    exact ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun s hs ↦ ⟨mem_Ici.mp hs.2, hs.1.le⟩⟩
  exact (hprim t ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds

private lemma intervalIntegral_fitness_split (b d : ℝ → ℝ) (c₀ x : ℝ) {r : ℝ → ℝ}
    {a t : ℝ} (h1 : IntervalIntegrable (fun s ↦ 1 / (1 + c₀ * r s)) volume a t)
    (h2 : IntervalIntegrable r volume a t) :
    ∫ s in a..t, fitness b d c₀ x (r s) =
      b x * (∫ s in a..t, 1 / (1 + c₀ * r s)) - d x * (∫ s in a..t, r s) := by
  have heq : (fun s ↦ fitness b d c₀ x (r s)) =
      fun s ↦ b x * (1 / (1 + c₀ * r s)) - d x * r s := by
    ext s
    rw [fitness_def, mul_one_div]
  rw [heq, intervalIntegral.integral_sub (h1.const_mul (b x)) (h2.const_mul (d x)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **Semi-explicit representation**: every selection solution with `c₀ ≥ 0` satisfies
`u t x = u₀ x * exp (∫ s in 0..t, fitness b d c₀ x (totalMass u s))` for all `t ≥ 0` and `x`. -/
theorem semiExplicit_formula {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hc₀ : 0 ≤ c₀) (hu : IsSelectionSolution b d c₀ u₀ u) :
    ∀ t ≥ 0, ∀ x, u t x = u₀ x * Real.exp (∫ s in 0..t, fitness b d c₀ x (totalMass u s)) := by
  have hρ_cont : ContinuousOn (totalMass u) (Ici 0) := hu.continuousOn_totalMass
  intro t ht x
  let g : ℝ → ℝ := fun s ↦ fitness b d c₀ x (totalMass u s)
  have hg_cont : ContinuousOn g (Ici 0) := by
    have heq : g = fun s ↦ b x / (1 + c₀ * totalMass u s) - d x * totalMass u s :=
      funext fun s ↦ fitness_def b d c₀ x (totalMass u s)
    rw [heq]
    exact (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul hρ_cont))
      fun s hs ↦ by dsimp; nlinarith [totalMass_nonneg (hu.nonneg (mem_Ici.mp hs))]).sub
      (continuousOn_const.mul hρ_cont)
  let G : ℝ → ℝ := fun s ↦ ∫ σ in 0..s, g σ
  let w : ℝ → ℝ := fun s ↦ u s x * Real.exp (-G s)
  have hG_cont : ContinuousOn G (Ici 0) := continuousOn_intervalIntegral_of_continuousOn hg_cont
  have hw_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt w 0 s := by
    intro s hs
    have hs1 : 0 ≤ s + 1 := by linarith [mem_Ioi.mp hs]
    have hG_at : HasDerivAt G (g s) s := by
      have hint : IntervalIntegrable g volume 0 (s + 1) :=
        (hg_cont.mono (fun σ hσ ↦ mem_Ici.mpr (by
          rw [uIcc_of_le hs1] at hσ; exact hσ.1))).intervalIntegrable
      have h_sub : uIcc 0 s ⊆ uIcc 0 (s + 1) := by
        rw [uIcc_of_le (mem_Ioi.mp hs).le, uIcc_of_le hs1]
        exact Icc_subset_Icc_right (by linarith)
      exact intervalIntegral.integral_hasDerivAt_right (hint.mono_set h_sub)
        ((hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs)
        ((hg_cont.mono Ioi_subset_Ici_self).continuousAt (Ioi_mem_nhds (mem_Ioi.mp hs)))
    have hexp_at : HasDerivAt (fun σ ↦ Real.exp (-G σ)) (Real.exp (-G s) * (-g s)) s :=
      (hG_at.neg).exp
    convert (hu.hasDerivAt_pos x hs).mul hexp_at using 1
    ring
  have hw_cont0 : ContinuousWithinAt w (Ici 0) 0 :=
    (hu.continuousWithinAt_zero x).mul (Real.continuous_exp.continuousAt.comp_continuousWithinAt
      (hG_cont 0 self_mem_Ici).neg)
  have hw_cont : ContinuousOn w (Icc 0 t) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hlt
    · exact hw_cont0.mono Icc_subset_Ici_self
    · exact (hw_deriv s hlt).continuousAt.continuousWithinAt
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [hu.initial x, intervalIntegral.integral_same, Real.exp_zero, mul_one]
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope w (fun _ ↦ 0) ht_pos hw_cont
      fun s hs ↦ hw_deriv s hs.1
    have hwt : w t = w 0 := by
      have ht0 : t - 0 ≠ 0 := sub_ne_zero.mpr ht_pos.ne'
      have heq0 : (w t - w 0) / (t - 0) = 0 := hslope.symm
      rw [div_eq_zero_iff] at heq0
      exact sub_eq_zero.mp (heq0.resolve_right ht0)
    have hw0 : w 0 = u₀ x := by
      simp only [w, G, hu.initial x, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
        mul_one]
    have hexp : Real.exp (-G t) * Real.exp (G t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc u t x = w t * Real.exp (G t) := by dsimp [w]; rw [mul_assoc, hexp, mul_one]
      _ = w 0 * Real.exp (G t) := by rw [hwt]
      _ = u₀ x * Real.exp (G t) := by rw [hw0]

/-- Split exponential representation in terms of the two mass integrals
`∫ s in 0..t, 1 / (1 + c₀ * totalMass u s)` and `∫ s in 0..t, totalMass u s`. -/
theorem semiExplicit_formula_split {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hc₀ : 0 ≤ c₀) (hu : IsSelectionSolution b d c₀ u₀ u) :
    ∀ t ≥ 0, ∀ x, u t x = u₀ x * Real.exp
      (b x * (∫ s in 0..t, 1 / (1 + c₀ * totalMass u s)) -
        d x * (∫ s in 0..t, totalMass u s)) := by
  intro t ht x
  have hρ_cont : ContinuousOn (totalMass u) (Ici 0) := hu.continuousOn_totalMass
  have hsub : uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have h1 : IntervalIntegrable (fun s ↦ 1 / (1 + c₀ * totalMass u s)) volume 0 t :=
    ((continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul hρ_cont))
      fun s hs ↦ by
        dsimp
        nlinarith [totalMass_nonneg (hu.nonneg (mem_Ici.mp hs))]).mono hsub).intervalIntegrable
  have h2 : IntervalIntegrable (totalMass u) volume 0 t := (hρ_cont.mono hsub).intervalIntegrable
  rw [semiExplicit_formula hc₀ hu t ht x, intervalIntegral_fitness_split b d c₀ x h1 h2]

/-- **Support conservation**: for `c₀ ≥ 0`, `{x | 0 < u t x} = {x | 0 < u₀ x}` for all `t ≥ 0`. -/
theorem support_conservation {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hc₀ : 0 ≤ c₀) (hu : IsSelectionSolution b d c₀ u₀ u) :
    ∀ t ≥ 0, {x : ℝ | 0 < u t x} = {x : ℝ | 0 < u₀ x} := by
  intro t ht
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [semiExplicit_formula hc₀ hu t ht x]
  exact mul_pos_iff_of_pos_right (Real.exp_pos _)

/-- Pointwise exponential upper bound `u t x ≤ u₀ x * exp (b_M * T)` for `t ∈ [0, T]` when
`c₀ ≥ 0`, `b ≤ b_M` (`0 ≤ b_M`), and `0 ≤ d`. -/
theorem solution_le_exp_mul {b d : ℝ → ℝ} {c₀ b_M T : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hc₀ : 0 ≤ c₀) (hbM : 0 ≤ b_M) (hb : ∀ x, b x ≤ b_M) (hd : ∀ x, 0 ≤ d x)
    (hu : IsSelectionSolution b d c₀ u₀ u) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    u t x ≤ u₀ x * Real.exp (b_M * T) := by
  rw [semiExplicit_formula hc₀ hu t ht.1 x]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hu.nonneg_initial x)
  have hρ_cont : ContinuousOn (totalMass u) (Ici 0) := hu.continuousOn_totalMass
  have hsub : uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht.1]; exact Icc_subset_Ici_self
  have hg_cont : ContinuousOn (fun s ↦ fitness b d c₀ x (totalMass u s)) (Ici 0) := by
    have heq : (fun s ↦ fitness b d c₀ x (totalMass u s)) =
        fun s ↦ b x / (1 + c₀ * totalMass u s) - d x * totalMass u s :=
      funext fun s ↦ fitness_def b d c₀ x (totalMass u s)
    rw [heq]
    exact (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul hρ_cont))
      fun s hs ↦ by dsimp; nlinarith [totalMass_nonneg (hu.nonneg (mem_Ici.mp hs))]).sub
      (continuousOn_const.mul hρ_cont)
  have hle : ∫ s in 0..t, fitness b d c₀ x (totalMass u s) ≤ ∫ _ in (0 : ℝ)..t, b_M := by
    refine intervalIntegral.integral_mono_on ht.1 (hg_cont.mono hsub).intervalIntegrable
      intervalIntegrable_const fun s hs ↦ ?_
    exact fitness_le_of_nonneg hc₀ (totalMass_nonneg (hu.nonneg hs.1)) (hd x) hbM (hb x)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  exact hle.trans (mul_comm t b_M ▸ mul_le_mul_of_nonneg_left ht.2 hbM)

/-- Differentiation under the integral for `s ↦ ∫ x, ψ x * u s x` at every `t > 0` against any
bounded measurable test function `ψ`. -/
theorem hasDerivAt_integral_mul {b d ψ : ℝ → ℝ} {c₀ b_M d_M M_ψ : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hc₀ : 0 ≤ c₀) (hb_meas : AEStronglyMeasurable b volume)
    (hd_meas : AEStronglyMeasurable d volume) (hbM : 0 ≤ b_M) (hb : ∀ x, |b x| ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) (hdM : ∀ x, d x ≤ d_M)
    (hu : IsSelectionSolution b d c₀ u₀ u)
    (hψ_meas : AEStronglyMeasurable ψ volume) (hψ_bdd : ∀ x, |ψ x| ≤ M_ψ)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x ↦ ψ x * (fitness b d c₀ x (totalMass u t) * u t x)) volume ∧
      HasDerivAt (fun s ↦ ∫ x, ψ x * u s x)
        (∫ x, ψ x * (fitness b d c₀ x (totalMass u t) * u t x)) t := by
  have hcomp : IsCompact (Icc (0 : ℝ) (t + 1)) := isCompact_Icc
  obtain ⟨R₀, hR₀⟩ := hcomp.bddAbove_image (hu.continuousOn_totalMass.mono fun _ h ↦ h.1)
  set R := max R₀ 0
  have hR : ∀ s ∈ Icc (0 : ℝ) (t + 1), totalMass u s ≤ R := fun s hs ↦
    (hR₀ (mem_image_of_mem _ hs)).trans (le_max_left _ _)
  have h_nbhd : Ioo (t / 2) (t + 1) ∈ 𝓝 t := IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩
  have h_meas_s : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ ψ x * u s x) volume := by
    filter_upwards [h_nbhd] with s hs
    exact hψ_meas.mul (hu.integrable (by linarith [hs.1])).aestronglyMeasurable
  have h_int_t : Integrable (fun x ↦ ψ x * u t x) volume :=
    (hu.integrable ht.le).bdd_mul hψ_meas (Eventually.of_forall hψ_bdd)
  have hfit_meas_t : AEStronglyMeasurable
      (fun x ↦ ψ x * (fitness b d c₀ x (totalMass u t) * u t x)) volume := by
    have heq : (fun x ↦ ψ x * (fitness b d c₀ x (totalMass u t) * u t x)) =
        fun x ↦ (ψ x * (b x * (1 / (1 + c₀ * totalMass u t)) - d x * totalMass u t)) * u t x := by
      ext x; rw [fitness_def]; ring
    rw [heq]
    exact (hψ_meas.mul ((hb_meas.mul_const _).sub (hd_meas.mul_const _))).mul
      (hu.integrable ht.le).aestronglyMeasurable
  let bound : ℝ → ℝ :=
    fun x ↦ |M_ψ| * (b_M + d_M * R) * Real.exp (b_M * (t + 1)) * u₀ x
  have hbound_int : Integrable bound volume := hu.integrable_initial.const_mul _
  have h_bound : ∀ᵐ x ∂volume, ∀ s ∈ Ioo (t / 2) (t + 1),
      ‖ψ x * (fitness b d c₀ x (totalMass u s) * u s x)‖ ≤ bound x := by
    refine Eventually.of_forall fun x s hs ↦ ?_
    have hs_icc : s ∈ Icc (0 : ℝ) (t + 1) := ⟨by linarith [hs.1], hs.2.le⟩
    have hρ_s : 0 ≤ totalMass u s := totalMass_nonneg (hu.nonneg hs_icc.1)
    have hd_abs : ∀ y, |d y| ≤ d_M := fun y ↦ by rw [abs_of_nonneg (hd_nn y)]; exact hdM y
    have hfit_le : |fitness b d c₀ x (totalMass u s)| ≤ b_M + d_M * R := by
      refine (abs_fitness_le_of_bounds hc₀ hρ_s (hb x) (hd_abs x)).trans ?_
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hR s hs_icc) ((hd_nn x).trans (hdM x)))
    have hu_le : |u s x| ≤ u₀ x * Real.exp (b_M * (t + 1)) := by
      rw [abs_of_nonneg (hu.nonneg hs_icc.1 x)]
      exact solution_le_exp_mul hc₀ hbM (fun y ↦ (le_abs_self _).trans (hb y)) hd_nn hu hs_icc x
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |ψ x| * (|fitness b d c₀ x (totalMass u s)| * |u s x|)
        ≤ |M_ψ| * ((b_M + d_M * R) * (u₀ x * Real.exp (b_M * (t + 1)))) :=
          mul_le_mul ((hψ_bdd x).trans (le_abs_self _))
            (mul_le_mul hfit_le hu_le (abs_nonneg _)
              (add_nonneg hbM (mul_nonneg ((hd_nn x).trans (hdM x)) (le_max_right _ _))))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
      _ = bound x := by ring
  have h_diff : ∀ᵐ x ∂volume, ∀ s ∈ Ioo (t / 2) (t + 1),
      HasDerivAt (fun σ ↦ ψ x * u σ x) (ψ x * (fitness b d c₀ x (totalMass u s) * u s x)) s := by
    refine Eventually.of_forall fun x s hs ↦ ?_
    exact (hu.hasDerivAt_pos x (by linarith [hs.1])).const_mul (ψ x)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) h_nbhd h_meas_s
    h_int_t hfit_meas_t h_bound hbound_int h_diff

/-- Time derivative of total population mass `totalMass u t` for `t > 0`. -/
theorem hasDerivAt_totalMass {b d : ℝ → ℝ} {c₀ b_M d_M : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hc₀ : 0 ≤ c₀) (hb_meas : AEStronglyMeasurable b volume)
    (hd_meas : AEStronglyMeasurable d volume) (hbM : 0 ≤ b_M) (hb : ∀ x, |b x| ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) (hdM : ∀ x, d x ≤ d_M)
    (hu : IsSelectionSolution b d c₀ u₀ u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (totalMass u) (∫ x, fitness b d c₀ x (totalMass u t) * u t x) t := by
  have h := (hasDerivAt_integral_mul (ψ := fun _ ↦ (1 : ℝ)) (M_ψ := 1) hc₀ hb_meas hd_meas
    hbM hb hd_nn hdM hu aestronglyMeasurable_const (fun _ ↦ by norm_num) ht).2
  have heq : totalMass u = fun s ↦ ∫ x, u s x := funext (totalMass_def u)
  rw [heq]
  simpa only [totalMass_def, one_mul] using h

end SemiExplicitAndDerivative

/-! ### 2. Uniqueness and Iterated Picard Global Existence -/

section WellPosedness

/-- **Uniqueness**: any two selection solutions with `c₀ ≥ 0`, bounded `b, d`, and common initial
data `u₀` agree for all `t ≥ 0` and all `x : ℝ`. -/
theorem selectionSolution_unique {b d : ℝ → ℝ} {c₀ b_M d_M : ℝ} {u₀ : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ} (hc₀ : 0 ≤ c₀) (hb : ∀ x, |b x| ≤ b_M) (hd : ∀ x, |d x| ≤ d_M)
    (hu₁ : IsSelectionSolution b d c₀ u₀ u₁) (hu₂ : IsSelectionSolution b d c₀ u₀ u₂) :
    ∀ t ≥ 0, ∀ x, u₁ t x = u₂ t x := by
  have h_agree_on : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Icc (0 : ℝ) T, ∀ x, u₁ t x = u₂ t x := by
    intro T hT
    have hcomp : IsCompact (Icc (0 : ℝ) T) := isCompact_Icc
    obtain ⟨R₁, hR₁⟩ := hcomp.bddAbove_image (hu₁.continuousOn_totalMass.mono fun _ h ↦ h.1)
    obtain ⟨R₂, hR₂⟩ := hcomp.bddAbove_image (hu₂.continuousOn_totalMass.mono fun _ h ↦ h.1)
    set R := max (max R₁ R₂) 0
    set M₀ := ∫ x, u₀ x
    set B := b_M + d_M * R
    have hR : ∀ s ∈ Icc (0 : ℝ) T, totalMass u₁ s ≤ R ∧ totalMass u₂ s ≤ R := fun s hs ↦
      ⟨(hR₁ (mem_image_of_mem _ hs)).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (hR₂ (mem_image_of_mem _ hs)).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    have hB_nn : 0 ≤ B := by
      have hx0 : 0 ≤ b_M := (abs_nonneg _).trans (hb 0)
      have hd0 : 0 ≤ d_M := (abs_nonneg _).trans (hd 0)
      exact add_nonneg hx0 (mul_nonneg hd0 (le_max_right _ _))
    set K := M₀ * Real.exp (B * T) * (c₀ * b_M + d_M)
    have hK_nn : 0 ≤ K := by
      have hm0 : 0 ≤ M₀ := integral_nonneg hu₁.nonneg_initial
      have hcb : 0 ≤ c₀ * b_M + d_M :=
        add_nonneg (mul_nonneg hc₀ ((abs_nonneg _).trans (hb 0))) ((abs_nonneg _).trans (hd 0))
      exact mul_nonneg (mul_nonneg hm0 (Real.exp_pos _).le) hcb
    have hφ_cont : ContinuousOn (fun t ↦ |totalMass u₁ t - totalMass u₂ t|) (Icc 0 T) :=
      ((hu₁.continuousOn_totalMass.mono Icc_subset_Ici_self).sub
        (hu₂.continuousOn_totalMass.mono Icc_subset_Ici_self)).abs
    have h_gron : ∀ t ∈ Icc (0 : ℝ) T,
        |totalMass u₁ t - totalMass u₂ t| ≤
          0 + K * ∫ s in 0..t, |totalMass u₁ s - totalMass u₂ s| := by
      intro t ht
      rw [zero_add]
      have hpt : ∀ x, |u₁ t x - u₂ t x| ≤
          u₀ x * (Real.exp (B * T) * ((c₀ * b_M + d_M) *
            ∫ s in 0..t, |totalMass u₁ s - totalMass u₂ s|)) := by
        intro x
        rw [semiExplicit_formula hc₀ hu₁ t ht.1 x, semiExplicit_formula hc₀ hu₂ t ht.1 x, ← mul_sub,
          abs_mul, abs_of_nonneg (hu₁.nonneg_initial x)]
        refine mul_le_mul_of_nonneg_left ?_ (hu₁.nonneg_initial x)
        let f₁ : ℝ → ℝ := fun s ↦ fitness b d c₀ x (totalMass u₁ s)
        let f₂ : ℝ → ℝ := fun s ↦ fitness b d c₀ x (totalMass u₂ s)
        have hf_int : ∀ u' : ℝ → ℝ → ℝ, IsSelectionSolution b d c₀ u₀ u' →
            IntervalIntegrable (fun s ↦ fitness b d c₀ x (totalMass u' s)) volume 0 t := by
          intro u' hu'
          have heq : (fun s ↦ fitness b d c₀ x (totalMass u' s)) =
              fun s ↦ b x / (1 + c₀ * totalMass u' s) - d x * totalMass u' s :=
            funext fun s ↦ fitness_def b d c₀ x (totalMass u' s)
          rw [heq]
          have hsub : uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht.1]; exact Icc_subset_Ici_self
          exact ((continuousOn_const.div (continuousOn_const.add
            (continuousOn_const.mul hu'.continuousOn_totalMass))
            fun s hs ↦ by
              dsimp; nlinarith [totalMass_nonneg (hu'.nonneg (mem_Ici.mp hs))]).sub
            (continuousOn_const.mul hu'.continuousOn_totalMass) |>.mono hsub).intervalIntegrable
        have hf1_int := hf_int u₁ hu₁
        have hf2_int := hf_int u₂ hu₂
        have hmax : max (∫ s in 0..t, f₁ s) (∫ s in 0..t, f₂ s) ≤ B * T := by
          have hdM_nn : 0 ≤ d_M := (abs_nonneg _).trans (hd 0)
          refine max_le ?_ ?_
          · have h1 := intervalIntegral.integral_mono_on ht.1 hf1_int intervalIntegrable_const
              fun s hs ↦ (le_abs_self _).trans <|
                (abs_fitness_le_of_bounds hc₀ (totalMass_nonneg (hu₁.nonneg hs.1)) (hb x)
                  (hd x)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
                    (hR s ⟨hs.1, hs.2.trans ht.2⟩).1 hdM_nn))
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
            exact h1.trans (mul_comm t B ▸ mul_le_mul_of_nonneg_left ht.2 hB_nn)
          · have h2 := intervalIntegral.integral_mono_on ht.1 hf2_int intervalIntegrable_const
              fun s hs ↦ (le_abs_self _).trans <|
                (abs_fitness_le_of_bounds hc₀ (totalMass_nonneg (hu₂.nonneg hs.1)) (hb x)
                  (hd x)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
                    (hR s ⟨hs.1, hs.2.trans ht.2⟩).2 hdM_nn))
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
            exact h2.trans (mul_comm t B ▸ mul_le_mul_of_nonneg_left ht.2 hB_nn)
        refine (exp_sub_abs_le _ _).trans (mul_le_mul (Real.exp_le_exp.mpr hmax) ?_ (abs_nonneg _)
          (Real.exp_pos _).le)
        rw [← intervalIntegral.integral_sub hf1_int hf2_int]
        refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
        have hsub_icc : uIcc 0 t ⊆ Icc 0 T := by
          rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
        have hdiff_le : ∫ s in 0..t, |f₁ s - f₂ s| ≤
            ∫ s in 0..t, (c₀ * b_M + d_M) * |totalMass u₁ s - totalMass u₂ s| := by
          refine intervalIntegral.integral_mono_on ht.1 (hf1_int.sub hf2_int).abs
            ((hφ_cont.mono hsub_icc).intervalIntegrable.const_mul _)
            fun s hs ↦ abs_fitness_sub_le hc₀ (totalMass_nonneg (hu₁.nonneg hs.1))
              (totalMass_nonneg (hu₂.nonneg hs.1)) (hb x) (hd x)
        simpa only [intervalIntegral.integral_const_mul] using hdiff_le
      calc |totalMass u₁ t - totalMass u₂ t|
          = |∫ x, (u₁ t x - u₂ t x)| := by
            rw [totalMass_def, totalMass_def,
              ← integral_sub (hu₁.integrable ht.1) (hu₂.integrable ht.1)]
        _ ≤ ∫ x, |u₁ t x - u₂ t x| := by
            simp_rw [← Real.norm_eq_abs]
            exact norm_integral_le_integral_norm _
        _ ≤ ∫ x, u₀ x * (Real.exp (B * T) * ((c₀ * b_M + d_M) *
              ∫ s in 0..t, |totalMass u₁ s - totalMass u₂ s|)) :=
            integral_mono ((hu₁.integrable ht.1).sub (hu₂.integrable ht.1)).abs
              (hu₁.integrable_initial.mul_const _) hpt
        _ = K * ∫ s in 0..t, |totalMass u₁ s - totalMass u₂ s| := by
            rw [integral_mul_const]
            ring
    have hzero := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK_nn h_gron
    intro t ht x
    have hIcc : ∀ s ∈ Icc (0 : ℝ) t, totalMass u₁ s = totalMass u₂ s := fun s hs ↦ by
      have hle := hzero s ⟨hs.1, hs.2.trans ht.2⟩
      rw [zero_mul] at hle
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    rw [semiExplicit_formula hc₀ hu₁ t ht.1 x, semiExplicit_formula hc₀ hu₂ t ht.1 x]
    congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [hIcc s hs]
  exact fun t ht x ↦ h_agree_on t ht t ⟨ht, le_rfl⟩ x

private noncomputable def evalPicard (b d : ℝ → ℝ) (c₀ : ℝ) (u₀ r : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, u₀ x * Real.exp (b x * (∫ s in 0..t, 1 / (1 + c₀ * max (r s) 0)) -
    d x * (∫ s in 0..t, max (r s) 0))

private lemma exp_picard_integrable {b d u₀ r : ℝ → ℝ} {c₀ b_M T : ℝ}
    (hc₀ : 0 ≤ c₀) (hb_meas : AEStronglyMeasurable b volume)
    (hd_meas : AEStronglyMeasurable d volume) (hbM : 0 ≤ b_M) (hb : ∀ x, |b x| ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) (hu₀_int : Integrable u₀ volume)
    (hr_cont : Continuous r) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun x ↦ u₀ x * Real.exp (b x * (∫ s in 0..t, 1 / (1 + c₀ * max (r s) 0)) -
      d x * (∫ s in 0..t, max (r s) 0))) volume := by
  have hc1 : Continuous (fun s ↦ 1 / (1 + c₀ * max (r s) 0)) :=
    Continuous.div continuous_const (continuous_const.add (continuous_const.mul
      (hr_cont.max continuous_const))) fun s ↦ by dsimp; nlinarith [le_max_right (r s) 0]
  have h1_int : 0 ≤ ∫ s in 0..t, 1 / (1 + c₀ * max (r s) 0) :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ by positivity
  have h1_le : ∫ s in 0..t, 1 / (1 + c₀ * max (r s) 0) ≤ T := by
    have hle := intervalIntegral.integral_mono_on ht.1 (hc1.intervalIntegrable 0 t (μ := volume))
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      fun s _ ↦ div_le_one_of_le₀ (by nlinarith [le_max_right (r s) 0]) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle
    exact hle.trans ht.2
  have h2_int : 0 ≤ ∫ s in 0..t, max (r s) 0 :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ le_max_right _ _
  have h_meas : AEStronglyMeasurable
      (fun x ↦ Real.exp (b x * (∫ s in 0..t, 1 / (1 + c₀ * max (r s) 0)) -
        d x * (∫ s in 0..t, max (r s) 0))) volume :=
    Real.continuous_exp.comp_aestronglyMeasurable ((hb_meas.mul_const _).sub (hd_meas.mul_const _))
  refine hu₀_int.mul_bdd (c := Real.exp (b_M * T)) h_meas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hb_mul : b x * (∫ s in 0..t, 1 / (1 + c₀ * max (r s) 0)) ≤ b_M * T :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) h1_int).trans (mul_le_mul (hb x) h1_le h1_int hbM)
  linarith [mul_nonneg (hd_nn x) h2_int]

private lemma evalPicard_sub_le {b d u₀ r₁ r₂ : ℝ → ℝ} {c₀ b_M d_M T : ℝ}
    (hc₀ : 0 ≤ c₀) (hb_meas : AEStronglyMeasurable b volume)
    (hd_meas : AEStronglyMeasurable d volume) (hbM : 0 ≤ b_M) (hb : ∀ x, |b x| ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) (hdM : ∀ x, d x ≤ d_M)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_int : Integrable u₀ volume)
    (hr₁_cont : Continuous r₁) (hr₂_cont : Continuous r₂) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |evalPicard b d c₀ u₀ r₁ t - evalPicard b d c₀ u₀ r₂ t| ≤
      ((∫ x, u₀ x) * Real.exp (b_M * T) * (c₀ * b_M + d_M)) *
        ∫ s in 0..t, |r₁ s - r₂ s| := by
  have hint₁ := exp_picard_integrable hc₀ hb_meas hd_meas hbM hb hd_nn hu₀_int hr₁_cont ht
  have hint₂ := exp_picard_integrable hc₀ hb_meas hd_meas hbM hb hd_nn hu₀_int hr₂_cont ht
  have hc1 : ∀ r : ℝ → ℝ, Continuous r →
      Continuous (fun s ↦ 1 / (1 + c₀ * max (r s) 0)) := fun r hr ↦
    Continuous.div continuous_const (continuous_const.add (continuous_const.mul
      (hr.max continuous_const))) fun s ↦ by dsimp; nlinarith [le_max_right (r s) 0]
  have h1_nn : ∀ r : ℝ → ℝ, 0 ≤ ∫ s in 0..t, 1 / (1 + c₀ * max (r s) 0) := fun r ↦
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ by positivity
  have h1_le : ∀ r : ℝ → ℝ, Continuous r → ∫ s in 0..t, 1 / (1 + c₀ * max (r s) 0) ≤ T := by
    intro r hr
    have hle := intervalIntegral.integral_mono_on ht.1
      ((hc1 r hr).intervalIntegrable 0 t (μ := volume))
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      fun s _ ↦ div_le_one_of_le₀ (by nlinarith [le_max_right (r s) 0]) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle
    exact hle.trans ht.2
  have h2_nn : ∀ r : ℝ → ℝ, 0 ≤ ∫ s in 0..t, max (r s) 0 := fun r ↦
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ le_max_right _ _
  have hA : |(∫ s in 0..t, 1 / (1 + c₀ * max (r₁ s) 0)) -
      (∫ s in 0..t, 1 / (1 + c₀ * max (r₂ s) 0))| ≤ c₀ * ∫ s in 0..t, |r₁ s - r₂ s| := by
    rw [← intervalIntegral.integral_sub ((hc1 r₁ hr₁_cont).intervalIntegrable 0 t (μ := volume))
      ((hc1 r₂ hr₂_cont).intervalIntegrable 0 t (μ := volume))]
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
    have hle := intervalIntegral.integral_mono_on ht.1
      (((hc1 r₁ hr₁_cont).sub (hc1 r₂ hr₂_cont)).abs.intervalIntegrable 0 t (μ := volume))
      (((hr₁_cont.sub hr₂_cont).abs.const_mul c₀).intervalIntegrable 0 t (μ := volume))
      fun s _ ↦ by
        dsimp only [Pi.sub_apply]
        have hs1 : 0 < 1 + c₀ * max (r₁ s) 0 := by nlinarith [le_max_right (r₁ s) 0]
        have hs2 : 0 < 1 + c₀ * max (r₂ s) 0 := by nlinarith [le_max_right (r₂ s) 0]
        have hden1 : 1 ≤ (1 + c₀ * max (r₁ s) 0) * (1 + c₀ * max (r₂ s) 0) := by
          have p1 : 0 ≤ c₀ * max (r₁ s) 0 := mul_nonneg hc₀ (le_max_right _ _)
          have p2 : 0 ≤ c₀ * max (r₂ s) 0 := mul_nonneg hc₀ (le_max_right _ _)
          nlinarith [mul_nonneg p1 p2]
        have hsub : 1 / (1 + c₀ * max (r₁ s) 0) - 1 / (1 + c₀ * max (r₂ s) 0) =
            c₀ * (max (r₂ s) 0 - max (r₁ s) 0) /
              ((1 + c₀ * max (r₁ s) 0) * (1 + c₀ * max (r₂ s) 0)) := by
          field_simp; ring
        rw [hsub, abs_div, abs_mul, abs_of_pos (mul_pos hs1 hs2), abs_of_nonneg hc₀, abs_sub_comm]
        exact (div_le_self (mul_nonneg hc₀ (abs_nonneg _)) hden1).trans
          (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) hc₀)
    simpa only [Pi.sub_apply, intervalIntegral.integral_const_mul] using hle
  have hB : |(∫ s in 0..t, max (r₁ s) 0) - (∫ s in 0..t, max (r₂ s) 0)| ≤
      ∫ s in 0..t, |r₁ s - r₂ s| := by
    rw [← intervalIntegral.integral_sub
      ((hr₁_cont.max continuous_const).intervalIntegrable 0 t (μ := volume))
      ((hr₂_cont.max continuous_const).intervalIntegrable 0 t (μ := volume))]
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
    exact intervalIntegral.integral_mono_on ht.1
      (((hr₁_cont.max continuous_const).sub
        (hr₂_cont.max continuous_const)).abs.intervalIntegrable 0 t (μ := volume))
      ((hr₁_cont.sub hr₂_cont).abs.intervalIntegrable 0 t (μ := volume))
      fun s _ ↦ abs_max_sub_max_le_abs _ _ _
  have hpt : ∀ x, |u₀ x * Real.exp (b x * (∫ s in 0..t, 1 / (1 + c₀ * max (r₁ s) 0)) -
        d x * (∫ s in 0..t, max (r₁ s) 0)) -
      u₀ x * Real.exp (b x * (∫ s in 0..t, 1 / (1 + c₀ * max (r₂ s) 0)) -
        d x * (∫ s in 0..t, max (r₂ s) 0))| ≤
      u₀ x * (Real.exp (b_M * T) * ((c₀ * b_M + d_M) * ∫ s in 0..t, |r₁ s - r₂ s|)) := by
    intro x
    rw [← mul_sub, abs_mul, abs_of_nonneg (hu₀_nn x)]
    refine mul_le_mul_of_nonneg_left ?_ (hu₀_nn x)
    refine (exp_sub_linear_le hbM (hb x) (hd_nn x) (hdM x) (h1_nn r₁) (h1_le r₁ hr₁_cont)
      (h2_nn r₁) (h1_nn r₂) (h1_le r₂ hr₂_cont) (h2_nn r₂) hA hB).trans_eq ?_
    ring_nf
  rw [evalPicard, evalPicard, ← integral_sub hint₁ hint₂]
  have hnorm : |∫ x, (u₀ x * Real.exp (b x * (∫ s in 0..t, 1 / (1 + c₀ * max (r₁ s) 0)) -
        d x * (∫ s in 0..t, max (r₁ s) 0)) -
      u₀ x * Real.exp (b x * (∫ s in 0..t, 1 / (1 + c₀ * max (r₂ s) 0)) -
        d x * (∫ s in 0..t, max (r₂ s) 0)))| ≤
      ∫ x, |u₀ x * Real.exp (b x * (∫ s in 0..t, 1 / (1 + c₀ * max (r₁ s) 0)) -
        d x * (∫ s in 0..t, max (r₁ s) 0)) -
      u₀ x * Real.exp (b x * (∫ s in 0..t, 1 / (1 + c₀ * max (r₂ s) 0)) -
        d x * (∫ s in 0..t, max (r₂ s) 0))| := by
    simp_rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  refine hnorm.trans ?_
  refine (integral_mono (hint₁.sub hint₂).abs (hu₀_int.mul_const _) hpt).trans_eq ?_
  rw [integral_mul_const]
  ring

private lemma integral_abs_exp_sub_le {b d u₀ r : ℝ → ℝ} {c₀ b_M d_M T R t₁ t₂ : ℝ}
    (hc₀ : 0 ≤ c₀) (hbM : 0 ≤ b_M) (hb : ∀ x, |b x| ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) (hdM : ∀ x, d x ≤ d_M)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_int : Integrable u₀ volume)
    (hr_cont : ContinuousOn r (Icc 0 T)) (hr_nn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ r s)
    (hr_bdd : ∀ s ∈ Icc (0 : ℝ) T, r s ≤ R) (ht₁ : t₁ ∈ Icc (0 : ℝ) T) (ht₂ : t₂ ∈ Icc (0 : ℝ) T)
    (hint₁ : Integrable (fun x ↦ u₀ x * Real.exp
      (b x * (∫ s in 0..t₁, 1 / (1 + c₀ * r s)) - d x * (∫ s in 0..t₁, r s))) volume)
    (hint₂ : Integrable (fun x ↦ u₀ x * Real.exp
      (b x * (∫ s in 0..t₂, 1 / (1 + c₀ * r s)) - d x * (∫ s in 0..t₂, r s))) volume) :
    ∫ x, |u₀ x * Real.exp
        (b x * (∫ s in 0..t₁, 1 / (1 + c₀ * r s)) - d x * (∫ s in 0..t₁, r s)) -
      u₀ x * Real.exp
        (b x * (∫ s in 0..t₂, 1 / (1 + c₀ * r s)) - d x * (∫ s in 0..t₂, r s))| ≤
      (∫ x, u₀ x) * Real.exp (b_M * T) * (b_M + d_M * R) * |t₁ - t₂| := by
  have hc1_cont : ContinuousOn (fun s ↦ 1 / (1 + c₀ * r s)) (Icc 0 T) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul hr_cont))
      fun s hs ↦ by dsimp; nlinarith [hr_nn s hs]
  have hc1_int : ∀ v ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s ↦ 1 / (1 + c₀ * r s)) volume 0 v := fun v hv ↦
    (hc1_cont.mono (by rw [uIcc_of_le hv.1]; exact Icc_subset_Icc_right hv.2)).intervalIntegrable
  have hr_int : ∀ v ∈ Icc (0 : ℝ) T, IntervalIntegrable r volume 0 v := fun v hv ↦
    (hr_cont.mono (by rw [uIcc_of_le hv.1]; exact Icc_subset_Icc_right hv.2)).intervalIntegrable
  have h1_nn : ∀ v ∈ Icc (0 : ℝ) T, 0 ≤ ∫ s in 0..v, 1 / (1 + c₀ * r s) := fun v hv ↦
    intervalIntegral.integral_nonneg hv.1 fun s hs ↦ by
      have hnn := hr_nn s ⟨hs.1, hs.2.trans hv.2⟩
      positivity
  have h1_le : ∀ v ∈ Icc (0 : ℝ) T, ∫ s in 0..v, 1 / (1 + c₀ * r s) ≤ T := fun v hv ↦ by
    have hle := intervalIntegral.integral_mono_on hv.1 (hc1_int v hv)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun s hs ↦ by
        have hnn := hr_nn s ⟨hs.1, hs.2.trans hv.2⟩
        exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle
    exact hle.trans hv.2
  have h2_nn : ∀ v ∈ Icc (0 : ℝ) T, 0 ≤ ∫ s in 0..v, r s := fun v hv ↦
    intervalIntegral.integral_nonneg hv.1 fun s hs ↦ hr_nn s ⟨hs.1, hs.2.trans hv.2⟩
  have hmem_uIoc : ∀ {s}, s ∈ uIoc t₂ t₁ → s ∈ Icc (0 : ℝ) T := fun hs ↦ by
    rcases mem_uIoc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [ht₁.1, ht₂.1], by linarith [ht₁.2, ht₂.2]⟩
  have hA : |(∫ s in 0..t₁, 1 / (1 + c₀ * r s)) - (∫ s in 0..t₂, 1 / (1 + c₀ * r s))| ≤
      |t₁ - t₂| := by
    rw [intervalIntegral.integral_interval_sub_left (hc1_int t₁ ht₁) (hc1_int t₂ ht₂)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
      (a := t₂) (b := t₁) (f := fun s ↦ 1 / (1 + c₀ * r s)) fun s hs ↦ by
      have hnn := hr_nn s (hmem_uIoc hs)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    simpa only [Real.norm_eq_abs, one_mul] using hnorm
  have hB : |(∫ s in 0..t₁, r s) - (∫ s in 0..t₂, r s)| ≤ R * |t₁ - t₂| := by
    rw [intervalIntegral.integral_interval_sub_left (hr_int t₁ ht₁) (hr_int t₂ ht₂)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := R)
      (a := t₂) (b := t₁) (f := r) fun s hs ↦ by
      have hs_icc := hmem_uIoc hs
      rw [Real.norm_eq_abs, abs_of_nonneg (hr_nn s hs_icc)]
      exact hr_bdd s hs_icc
    simpa only [Real.norm_eq_abs] using hnorm
  have hpt : ∀ x, |u₀ x * Real.exp
        (b x * (∫ s in 0..t₁, 1 / (1 + c₀ * r s)) - d x * (∫ s in 0..t₁, r s)) -
      u₀ x * Real.exp
        (b x * (∫ s in 0..t₂, 1 / (1 + c₀ * r s)) - d x * (∫ s in 0..t₂, r s))| ≤
      u₀ x * (Real.exp (b_M * T) * ((b_M + d_M * R) * |t₁ - t₂|)) := fun x ↦ by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hu₀_nn x)]
    refine mul_le_mul_of_nonneg_left ?_ (hu₀_nn x)
    refine (exp_sub_linear_le hbM (hb x) (hd_nn x) (hdM x) (h1_nn t₁ ht₁) (h1_le t₁ ht₁)
      (h2_nn t₁ ht₁) (h1_nn t₂ ht₂) (h1_le t₂ ht₂) (h2_nn t₂ ht₂) hA hB).trans_eq ?_
    ring
  refine (integral_mono (hint₁.sub hint₂).abs (hu₀_int.mul_const _) hpt).trans_eq ?_
  rw [integral_mul_const]
  ring

private noncomputable def picardOp {b d u₀ : ℝ → ℝ} {c₀ b_M d_M T : ℝ}
    (hT : 0 ≤ T) (hc₀ : 0 ≤ c₀) (hb_meas : AEStronglyMeasurable b volume)
    (hd_meas : AEStronglyMeasurable d volume) (hbM : 0 ≤ b_M) (hb : ∀ x, |b x| ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) (hdM : ∀ x, d x ≤ d_M)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_int : Integrable u₀ volume)
    (ρ : C(Icc 0 T, ℝ)) : C(Icc 0 T, ℝ) where
  toFun t := evalPicard b d c₀ u₀ (IccExtend hT ρ) t.1
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨R₀, hR₀⟩ :=
      (isCompact_univ : IsCompact (univ : Set (Icc (0 : ℝ) T))).bddAbove_image
        ρ.continuous.abs.continuousOn
    set R := max R₀ 0
    have hR : ∀ s : ℝ, |IccExtend hT ρ s| ≤ R := fun s ↦ by
      change |ρ (projIcc 0 T hT s)| ≤ R
      exact (hR₀ (mem_image_of_mem _ (mem_univ _))).trans (le_max_left _ _)
    have hr_cont : Continuous (IccExtend hT ρ) := (ContinuousMap.IccExtend hT ρ).continuous
    have hdM_nn : 0 ≤ d_M := (hd_nn 0).trans (hdM 0)
    set L := (∫ x, u₀ x) * Real.exp (b_M * T) * (b_M + d_M * R)
    have hL_nn : 0 ≤ L :=
      mul_nonneg (mul_nonneg (integral_nonneg hu₀_nn) (Real.exp_pos _).le)
        (add_nonneg hbM (mul_nonneg hdM_nn (le_max_right _ _)))
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun {s} hs ↦ ?_⟩
    have hdist : |s.1 - t.1| < ε / (L + 1) := by
      simpa only [Real.dist_eq, Subtype.dist_eq] using hs
    have hints := exp_picard_integrable hc₀ hb_meas hd_meas hbM hb hd_nn hu₀_int hr_cont s.2
    have hintt := exp_picard_integrable hc₀ hb_meas hd_meas hbM hb hd_nn hu₀_int hr_cont t.2
    have hnorm : |evalPicard b d c₀ u₀ (IccExtend hT ρ) s.1 -
        evalPicard b d c₀ u₀ (IccExtend hT ρ) t.1| ≤ L * |s.1 - t.1| := by
      rw [evalPicard, evalPicard, ← integral_sub hints hintt]
      have habs : |∫ x, (u₀ x * Real.exp
            (b x * (∫ σ in 0..s.1, 1 / (1 + c₀ * max (IccExtend hT ρ σ) 0)) -
              d x * (∫ σ in 0..s.1, max (IccExtend hT ρ σ) 0)) -
          u₀ x * Real.exp
            (b x * (∫ σ in 0..t.1, 1 / (1 + c₀ * max (IccExtend hT ρ σ) 0)) -
              d x * (∫ σ in 0..t.1, max (IccExtend hT ρ σ) 0)))| ≤
          ∫ x, |u₀ x * Real.exp
            (b x * (∫ σ in 0..s.1, 1 / (1 + c₀ * max (IccExtend hT ρ σ) 0)) -
              d x * (∫ σ in 0..s.1, max (IccExtend hT ρ σ) 0)) -
          u₀ x * Real.exp
            (b x * (∫ σ in 0..t.1, 1 / (1 + c₀ * max (IccExtend hT ρ σ) 0)) -
              d x * (∫ σ in 0..t.1, max (IccExtend hT ρ σ) 0))| := by
        simp_rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      exact habs.trans (integral_abs_exp_sub_le hc₀ hbM hb hd_nn hdM hu₀_nn hu₀_int
        (hr_cont.max continuous_const).continuousOn (fun _ _ ↦ le_max_right _ _)
        (fun σ _ ↦ max_le ((le_abs_self _).trans (hR σ)) (le_max_right R₀ 0))
        s.2 t.2 hints hintt)
    change |evalPicard b d c₀ u₀ (IccExtend hT ρ) s.1 -
        evalPicard b d c₀ u₀ (IccExtend hT ρ) t.1| < ε
    refine hnorm.trans_lt ?_
    calc L * |s.1 - t.1| ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdist.le hL_nn
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (lt_add_one L)
          (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma iterate_picardOp_le {b d u₀ : ℝ → ℝ} {c₀ b_M d_M T : ℝ}
    (hT : 0 ≤ T) (hc₀ : 0 ≤ c₀) (hb_meas : AEStronglyMeasurable b volume)
    (hd_meas : AEStronglyMeasurable d volume) (hbM : 0 ≤ b_M) (hb : ∀ x, |b x| ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) (hdM : ∀ x, d x ≤ d_M)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_int : Integrable u₀ volume)
    (n : ℕ) (y z : C(Icc 0 T, ℝ)) (t : Icc (0 : ℝ) T) :
    dist ((picardOp hT hc₀ hb_meas hd_meas hbM hb hd_nn hdM hu₀_nn hu₀_int)^[n] y t)
      ((picardOp hT hc₀ hb_meas hd_meas hbM hb hd_nn hdM hu₀_nn hu₀_int)^[n] z t) ≤
      (((∫ x, u₀ x) * Real.exp (b_M * T) * (c₀ * b_M + d_M)) * t.1) ^ n /
        (n.factorial : ℝ) * dist y z := by
  set op := picardOp hT hc₀ hb_meas hd_meas hbM hb hd_nn hdM hu₀_nn hu₀_int
  set L := (∫ x, u₀ x) * Real.exp (b_M * T) * (c₀ * b_M + d_M)
  have hL_nn : 0 ≤ L := by
    have hdM_nn : 0 ≤ d_M := (hd_nn 0).trans (hdM 0)
    exact mul_nonneg (mul_nonneg (integral_nonneg hu₀_nn) (Real.exp_pos _).le)
      (add_nonneg (mul_nonneg hc₀ hbM) hdM_nn)
  induction n generalizing t with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul] using ContinuousMap.dist_apply_le_dist t
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hyn_cont : Continuous (IccExtend hT (op^[n] y)) :=
      (ContinuousMap.IccExtend hT (op^[n] y)).continuous
    have hzn_cont : Continuous (IccExtend hT (op^[n] z)) :=
      (ContinuousMap.IccExtend hT (op^[n] z)).continuous
    have hstep := evalPicard_sub_le hc₀ hb_meas hd_meas hbM hb hd_nn hdM hu₀_nn hu₀_int
      hyn_cont hzn_cont t.2
    change |evalPicard b d c₀ u₀ (IccExtend hT (op^[n] y)) t.1 -
        evalPicard b d c₀ u₀ (IccExtend hT (op^[n] z)) t.1| ≤ _
    calc |evalPicard b d c₀ u₀ (IccExtend hT (op^[n] y)) t.1 -
          evalPicard b d c₀ u₀ (IccExtend hT (op^[n] z)) t.1|
        ≤ L * ∫ s in 0..t.1, |IccExtend hT (op^[n] y) s - IccExtend hT (op^[n] z) s| := hstep
      _ ≤ L * ∫ s in 0..t.1, (L * s) ^ n / (n.factorial : ℝ) * dist y z := by
          refine mul_le_mul_of_nonneg_left ?_ hL_nn
          have hcont_rhs : Continuous (fun s : ℝ ↦ (L * s) ^ n / (n.factorial : ℝ) * dist y z) :=
            (((continuous_const.mul continuous_id).pow n).div_const _).mul continuous_const
          refine intervalIntegral.integral_mono_on t.2.1
            ((hyn_cont.sub hzn_cont).abs.intervalIntegrable 0 t.1 (μ := volume))
            (hcont_rhs.intervalIntegrable 0 t.1 (μ := volume)) fun s hs ↦ ?_
          have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
          rw [IccExtend_of_mem hT _ hsT, IccExtend_of_mem hT _ hsT, ← Real.dist_eq]
          exact ih ⟨s, hsT⟩
      _ = (L * t.1) ^ (n + 1) / ((n + 1).factorial : ℝ) * dist y z := by
          have hpull : ∫ s in 0..t.1, (L * s) ^ n / (n.factorial : ℝ) * dist y z =
              L ^ n * dist y z / (n.factorial : ℝ) * ∫ s in 0..t.1, s ^ n := by
            rw [← intervalIntegral.integral_const_mul]
            congr 1; ext s; rw [mul_pow]; ring
          rw [hpull, integral_pow, zero_pow n.succ_ne_zero, sub_zero, Nat.factorial_succ]
          push_cast
          have hpow : (L * t.1) ^ (n + 1) = L * L ^ n * t.1 ^ (n + 1) := by
            rw [mul_pow, pow_succ' L n, mul_assoc]
          have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          rw [hpow]
          field_simp

private lemma exists_fixedPt_picardOp {b d u₀ : ℝ → ℝ} {c₀ b_M d_M T : ℝ}
    (hT : 0 ≤ T) (hc₀ : 0 ≤ c₀) (hb_meas : AEStronglyMeasurable b volume)
    (hd_meas : AEStronglyMeasurable d volume) (hbM : 0 ≤ b_M) (hb : ∀ x, |b x| ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) (hdM : ∀ x, d x ≤ d_M)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_int : Integrable u₀ volume) :
    ∃ ρ : C(Icc 0 T, ℝ),
      Function.IsFixedPt
        (picardOp hT hc₀ hb_meas hd_meas hbM hb hd_nn hdM hu₀_nn hu₀_int) ρ := by
  set op := picardOp hT hc₀ hb_meas hd_meas hbM hb hd_nn hdM hu₀_nn hu₀_int
  set L := (∫ x, u₀ x) * Real.exp (b_M * T) * (c₀ * b_M + d_M)
  have hL_nn : 0 ≤ L := by
    have hdM_nn : 0 ≤ d_M := (hd_nn 0).trans (hdM 0)
    exact mul_nonneg (mul_nonneg (integral_nonneg hu₀_nn) (Real.exp_pos _).le)
      (add_nonneg (mul_nonneg hc₀ hbM) hdM_nn)
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop (L * T)).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  have h0 : 0 ≤ (L * T) ^ n / (n.factorial : ℝ) := by positivity
  have hC : ContractingWith ((L * T) ^ n / (n.factorial : ℝ)).toNNReal (op^[n]) := by
    refine ⟨Real.toNNReal_lt_one.mpr hn, LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
    rw [Real.coe_toNNReal _ h0, ContinuousMap.dist_le (by positivity)]
    intro t
    refine (iterate_picardOp_le hT hc₀ hb_meas hd_meas hbM hb hd_nn hdM hu₀_nn hu₀_int
      n y z t).trans ?_
    have h1 : 0 ≤ L * t.1 := mul_nonneg hL_nn t.2.1
    have h2 : L * t.1 ≤ L * T := mul_le_mul_of_nonneg_left t.2.2 hL_nn
    gcongr
  exact ⟨_, hC.isFixedPt_fixedPoint_iterate⟩

private lemma fixedPt_nonneg {b d u₀ : ℝ → ℝ} {c₀ b_M d_M T : ℝ}
    {hT : 0 ≤ T} {hc₀ : 0 ≤ c₀} {hb_meas : AEStronglyMeasurable b volume}
    {hd_meas : AEStronglyMeasurable d volume} {hbM : 0 ≤ b_M} {hb : ∀ x, |b x| ≤ b_M}
    {hd_nn : ∀ x, 0 ≤ d x} {hdM : ∀ x, d x ≤ d_M}
    {hu₀_nn : ∀ x, 0 ≤ u₀ x} {hu₀_int : Integrable u₀ volume}
    {ρ : C(Icc 0 T, ℝ)}
    (hρ : Function.IsFixedPt
      (picardOp hT hc₀ hb_meas hd_meas hbM hb hd_nn hdM hu₀_nn hu₀_int) ρ) :
    ∀ t : Icc (0 : ℝ) T, 0 ≤ ρ t := by
  intro t
  have heq : ρ t = evalPicard b d c₀ u₀ (IccExtend hT ρ) t.1 := by
    conv_lhs => rw [← hρ]
    rfl
  rw [heq, evalPicard]
  exact integral_nonneg fun x ↦ mul_nonneg (hu₀_nn x) (Real.exp_pos _).le

private lemma fixedPt_eq_on_min {b d u₀ : ℝ → ℝ} {c₀ b_M d_M T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hc₀ : 0 ≤ c₀) (hb_meas : AEStronglyMeasurable b volume)
    (hd_meas : AEStronglyMeasurable d volume) (hbM : 0 ≤ b_M) (hb : ∀ x, |b x| ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) (hdM : ∀ x, d x ≤ d_M)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_int : Integrable u₀ volume)
    {ρ₁ : C(Icc 0 T₁, ℝ)} {ρ₂ : C(Icc 0 T₂, ℝ)}
    (hρ₁ : Function.IsFixedPt
      (picardOp hT₁ hc₀ hb_meas hd_meas hbM hb hd_nn hdM hu₀_nn hu₀_int) ρ₁)
    (hρ₂ : Function.IsFixedPt
      (picardOp hT₂ hc₀ hb_meas hd_meas hbM hb hd_nn hdM hu₀_nn hu₀_int) ρ₂) :
    ∀ t ∈ Icc (0 : ℝ) (min T₁ T₂), IccExtend hT₁ ρ₁ t = IccExtend hT₂ ρ₂ t := by
  set T := min T₁ T₂
  set K := (∫ x, u₀ x) * Real.exp (b_M * T) * (c₀ * b_M + d_M)
  have hK_nn : 0 ≤ K := by
    have hdM_nn : 0 ≤ d_M := (hd_nn 0).trans (hdM 0)
    exact mul_nonneg (mul_nonneg (integral_nonneg hu₀_nn) (Real.exp_pos _).le)
      (add_nonneg (mul_nonneg hc₀ hbM) hdM_nn)
  have hr1_cont : Continuous (IccExtend hT₁ ρ₁) := (ContinuousMap.IccExtend hT₁ ρ₁).continuous
  have hr2_cont : Continuous (IccExtend hT₂ ρ₂) := (ContinuousMap.IccExtend hT₂ ρ₂).continuous
  have hφ_cont : ContinuousOn (fun t ↦ |IccExtend hT₁ ρ₁ t - IccExtend hT₂ ρ₂ t|) (Icc 0 T) :=
    (hr1_cont.sub hr2_cont).abs.continuousOn
  have hgron : ∀ t ∈ Icc (0 : ℝ) T,
      |IccExtend hT₁ ρ₁ t - IccExtend hT₂ ρ₂ t| ≤
        0 + K * ∫ s in 0..t, |IccExtend hT₁ ρ₁ s - IccExtend hT₂ ρ₂ s| := by
    intro t ht
    rw [zero_add]
    have ht1 : t ∈ Icc (0 : ℝ) T₁ := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have ht2 : t ∈ Icc (0 : ℝ) T₂ := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have heq1 : IccExtend hT₁ ρ₁ t = evalPicard b d c₀ u₀ (IccExtend hT₁ ρ₁) t := by
      rw [IccExtend_of_mem hT₁ _ ht1]
      conv_lhs => rw [← hρ₁]
      rfl
    have heq2 : IccExtend hT₂ ρ₂ t = evalPicard b d c₀ u₀ (IccExtend hT₂ ρ₂) t := by
      rw [IccExtend_of_mem hT₂ _ ht2]
      conv_lhs => rw [← hρ₂]
      rfl
    rw [heq1, heq2]
    exact evalPicard_sub_le hc₀ hb_meas hd_meas hbM hb hd_nn hdM hu₀_nn hu₀_int
      hr1_cont hr2_cont ht
  have hzero := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK_nn hgron
  intro t ht
  have hle := hzero t ht
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

private lemma l1_norm_sub_eq_integral_abs {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    ‖hf.toL1 f - hg.toL1 g‖ = ∫ x, |f x - g x| := by
  rw [← Integrable.toL1_sub f g hf hg, Integrable.norm_toL1_eq_lintegral_norm,
    ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hf.sub hg).norm.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [Real.norm_eq_abs]

private lemma global_exp_integrable {b d u₀ r : ℝ → ℝ} {c₀ b_M t : ℝ}
    (ht : 0 ≤ t) (hc₀ : 0 ≤ c₀) (hb_meas : AEStronglyMeasurable b volume)
    (hd_meas : AEStronglyMeasurable d volume) (hbM : 0 ≤ b_M) (hb : ∀ x, |b x| ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) (hu₀_int : Integrable u₀ volume)
    (hr_cont : ContinuousOn r (Ici 0)) (hr_nn : ∀ s ≥ 0, 0 ≤ r s) :
    Integrable (fun x ↦ u₀ x * Real.exp (b x * (∫ s in 0..t, 1 / (1 + c₀ * r s)) -
      d x * (∫ s in 0..t, r s))) volume := by
  have hsub : uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have hc1_cont : ContinuousOn (fun s ↦ 1 / (1 + c₀ * r s)) (Ici 0) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul hr_cont))
      fun s hs ↦ by dsimp; nlinarith [hr_nn s (mem_Ici.mp hs)]
  have h1_nn : 0 ≤ ∫ s in 0..t, 1 / (1 + c₀ * r s) :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ by
      have hnn := hr_nn s hs.1
      positivity
  have h1_le : ∫ s in 0..t, 1 / (1 + c₀ * r s) ≤ t := by
    have hle := intervalIntegral.integral_mono_on ht (hc1_cont.mono hsub).intervalIntegrable
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun s hs ↦ by
        have hnn := hr_nn s hs.1
        exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle
    exact hle
  have h2_nn : 0 ≤ ∫ s in 0..t, r s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ hr_nn s hs.1
  have h_meas : AEStronglyMeasurable
      (fun x ↦ Real.exp (b x * (∫ s in 0..t, 1 / (1 + c₀ * r s)) -
        d x * (∫ s in 0..t, r s))) volume :=
    Real.continuous_exp.comp_aestronglyMeasurable ((hb_meas.mul_const _).sub (hd_meas.mul_const _))
  refine hu₀_int.mul_bdd (c := Real.exp (b_M * t)) h_meas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hb_mul : b x * (∫ s in 0..t, 1 / (1 + c₀ * r s)) ≤ b_M * t :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) h1_nn).trans (mul_le_mul (hb x) h1_le h1_nn hbM)
  linarith [mul_nonneg (hd_nn x) h2_nn]

private lemma global_exp_continuous_lp {b d u₀ r : ℝ → ℝ} {c₀ b_M d_M : ℝ}
    (hc₀ : 0 ≤ c₀) (hbM : 0 ≤ b_M) (hb : ∀ x, |b x| ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) (hdM : ∀ x, d x ≤ d_M)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_int : Integrable u₀ volume)
    (hr_cont : ContinuousOn r (Ici 0)) (hr_nn : ∀ s ≥ 0, 0 ≤ r s)
    (h_int : ∀ t ≥ 0, Integrable (fun x ↦ u₀ x * Real.exp
      (b x * (∫ s in 0..t, 1 / (1 + c₀ * r s)) - d x * (∫ s in 0..t, r s))) volume) :
    Continuous (fun t : Ici (0 : ℝ) ↦ (h_int t.1 t.2).toL1 (fun x ↦ u₀ x * Real.exp
      (b x * (∫ s in 0..t.1, 1 / (1 + c₀ * r s)) - d x * (∫ s in 0..t.1, r s)))) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set T := t₀.1 + 1
  obtain ⟨R₀, hR₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image
    ((hr_cont.mono fun x (hx : x ∈ Icc 0 T) ↦ mem_Ici.mpr hx.1).abs)
  set R := max R₀ 0
  have hR : ∀ s ∈ Icc (0 : ℝ) T, |r s| ≤ R := fun s hs ↦
    (hR₀ (mem_image_of_mem _ hs)).trans (le_max_left _ _)
  have hdM_nn : 0 ≤ d_M := (hd_nn 0).trans (hdM 0)
  set L := (∫ x, u₀ x) * Real.exp (b_M * T) * (b_M + d_M * R)
  have hL_nn : 0 ≤ L :=
    mul_nonneg (mul_nonneg (integral_nonneg hu₀_nn) (Real.exp_pos _).le)
      (add_nonneg hbM (mul_nonneg hdM_nn (le_max_right _ _)))
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), fun {t} ht ↦ ?_⟩
  have hdist : |t.1 - t₀.1| < min 1 (ε / (L + 1)) := by
    simpa only [Real.dist_eq, Subtype.dist_eq] using ht
  have ht1 : t.1 ∈ Icc (0 : ℝ) T :=
    ⟨t.2, by linarith [(abs_sub_lt_iff.mp (hdist.trans_le (min_le_left _ _))).1]⟩
  have ht0 : t₀.1 ∈ Icc (0 : ℝ) T := ⟨t₀.2, by linarith⟩
  have hdist_le :
      dist ((h_int t.1 t.2).toL1 _) ((h_int t₀.1 t₀.2).toL1 _) ≤ L * |t.1 - t₀.1| := by
    rw [dist_eq_norm, l1_norm_sub_eq_integral_abs (h_int t.1 t.2) (h_int t₀.1 t₀.2)]
    exact integral_abs_exp_sub_le hc₀ hbM hb hd_nn hdM hu₀_nn hu₀_int
      (hr_cont.mono fun _ h ↦ h.1) (fun s hs ↦ hr_nn s hs.1)
      (fun s hs ↦ (le_abs_self _).trans (hR s hs)) ht1 ht0 (h_int t.1 t.2) (h_int t₀.1 t₀.2)
  refine hdist_le.trans_lt ?_
  have hlt : |t.1 - t₀.1| < ε / (L + 1) := hdist.trans_le (min_le_right _ _)
  calc L * |t.1 - t₀.1| ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hlt.le hL_nn
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (lt_add_one L)
        (div_pos hε (by linarith))
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- **Global existence**: for `c₀ ≥ 0`, measurable bounded `b, d` (`0 ≤ d`), and nonnegative
`u₀ ∈ L¹(ℝ)`, there exists a global selection solution `u` defined for all `t ≥ 0`. -/
theorem exists_selectionSolution {b d : ℝ → ℝ} {c₀ b_M d_M : ℝ} {u₀ : ℝ → ℝ}
    (hc₀ : 0 ≤ c₀) (hb_meas : AEStronglyMeasurable b volume)
    (hd_meas : AEStronglyMeasurable d volume) (hbM : 0 ≤ b_M) (hb : ∀ x, |b x| ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) (hdM : ∀ x, d x ≤ d_M)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_int : Integrable u₀ volume) :
    ∃ u : ℝ → ℝ → ℝ, IsSelectionSolution b d c₀ u₀ u := by
  let ρN : ∀ N : ℕ, C(Icc (0 : ℝ) (N : ℝ), ℝ) := fun N ↦
    Classical.choose (exists_fixedPt_picardOp (Nat.cast_nonneg N) hc₀ hb_meas hd_meas hbM hb hd_nn
      hdM hu₀_nn hu₀_int)
  have hρN : ∀ N : ℕ, Function.IsFixedPt
      (picardOp (Nat.cast_nonneg N) hc₀ hb_meas hd_meas hbM hb hd_nn hdM hu₀_nn hu₀_int)
      (ρN N) := fun N ↦
    Classical.choose_spec (exists_fixedPt_picardOp (Nat.cast_nonneg N) hc₀ hb_meas hd_meas hbM hb
      hd_nn hdM hu₀_nn hu₀_int)
  let ρ : ℝ → ℝ := fun t ↦
    if ht : 0 ≤ t then ρN (Nat.ceil t) ⟨t, ht, Nat.le_ceil t⟩ else ∫ x, u₀ x
  have hρ_eq : ∀ (N : ℕ) {t : ℝ}, 0 ≤ t → t ≤ (N : ℝ) →
      ρ t = IccExtend (Nat.cast_nonneg N) (ρN N) t := by
    intro N t ht htN
    simp only [ρ, ht, ↓reduceDIte]
    have hmem : t ∈ Icc (0 : ℝ) (min ((Nat.ceil t : ℕ) : ℝ) (N : ℝ)) :=
      ⟨ht, le_min (Nat.le_ceil t) htN⟩
    have heq := fixedPt_eq_on_min (Nat.cast_nonneg _) (Nat.cast_nonneg N) hc₀ hb_meas hd_meas hbM
      hb hd_nn hdM hu₀_nn hu₀_int (hρN (Nat.ceil t)) (hρN N) t hmem
    rwa [IccExtend_of_mem (Nat.cast_nonneg _) _ ⟨ht, Nat.le_ceil t⟩] at heq
  have hρ_nn : ∀ t ≥ 0, 0 ≤ ρ t := by
    intro t ht
    simp only [ρ, ht, ↓reduceDIte]
    exact fixedPt_nonneg (hρN (Nat.ceil t)) _
  have hρ_cont : ContinuousOn ρ (Ici 0) := by
    intro t ht
    set N := Nat.ceil (t + 1)
    have htN : t < (N : ℝ) := lt_of_lt_of_le (lt_add_one t) (Nat.le_ceil (t + 1))
    have hmem : Iio (N : ℝ) ∈ 𝓝[Ici (0 : ℝ)] t :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htN)
    have hcongr : ρ =ᶠ[𝓝[Ici (0 : ℝ)] t] IccExtend (Nat.cast_nonneg N) (ρN N) := by
      filter_upwards [hmem, self_mem_nhdsWithin] with s hs_lt hs_ici
      exact hρ_eq N (mem_Ici.mp hs_ici) hs_lt.le
    exact (((ContinuousMap.IccExtend (Nat.cast_nonneg N)
      (ρN N)).continuous.continuousAt.continuousWithinAt).congr_of_eventuallyEq hcongr
      (hρ_eq N (mem_Ici.mp ht) htN.le))
  have hc1_cont : ContinuousOn (fun s ↦ 1 / (1 + c₀ * ρ s)) (Ici 0) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul hρ_cont))
      fun s hs ↦ by dsimp; nlinarith [hρ_nn s (mem_Ici.mp hs)]
  let u : ℝ → ℝ → ℝ := fun t x ↦
    u₀ x * Real.exp (b x * (∫ s in 0..t, 1 / (1 + c₀ * ρ s)) - d x * (∫ s in 0..t, ρ s))
  have h_nonneg : ∀ t ≥ 0, ∀ x, 0 ≤ u t x := fun _ _ x ↦
    mul_nonneg (hu₀_nn x) (Real.exp_pos _).le
  have h_int : ∀ t ≥ 0, Integrable (u t) volume := fun t ht ↦
    global_exp_integrable ht hc₀ hb_meas hd_meas hbM hb hd_nn hu₀_int hρ_cont hρ_nn
  have hmass : ∀ t ≥ 0, totalMass u t = ρ t := by
    intro t ht
    set N := Nat.ceil t
    have hρt : ρ t = IccExtend (Nat.cast_nonneg N) (ρN N) t := hρ_eq N ht (Nat.le_ceil t)
    have hfix : IccExtend (Nat.cast_nonneg N) (ρN N) t =
        evalPicard b d c₀ u₀ (IccExtend (Nat.cast_nonneg N) (ρN N)) t := by
      rw [IccExtend_of_mem (Nat.cast_nonneg N) _ ⟨ht, Nat.le_ceil t⟩]
      conv_lhs => rw [← hρN N]
      rfl
    rw [hρt, hfix, evalPicard, totalMass_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hcongr1 : ∫ s in 0..t, 1 / (1 + c₀ * ρ s) =
        ∫ s in 0..t, 1 / (1 + c₀ * max (IccExtend (Nat.cast_nonneg N) (ρN N) s) 0) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hsr : ρ s = IccExtend (Nat.cast_nonneg N) (ρN N) s :=
        hρ_eq N hs.1 (hs.2.trans (Nat.le_ceil t))
      rw [← hsr, max_eq_left (hρ_nn s hs.1)]
    have hcongr2 : ∫ s in 0..t, ρ s =
        ∫ s in 0..t, max (IccExtend (Nat.cast_nonneg N) (ρN N) s) 0 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hsr : ρ s = IccExtend (Nat.cast_nonneg N) (ρN N) s :=
        hρ_eq N hs.1 (hs.2.trans (Nat.le_ceil t))
      rw [← hsr, max_eq_left (hρ_nn s hs.1)]
    simp only [u, hcongr1, hcongr2]
  have h_cont : Continuous (fun t : Ici (0 : ℝ) ↦ (h_int t.1 t.2).toL1 (u t.1)) :=
    global_exp_continuous_lp hc₀ hbM hb hd_nn hdM hu₀_nn hu₀_int hρ_cont hρ_nn h_int
  have h_init : ∀ x, u 0 x = u₀ x := fun x ↦ by
    simp only [u, intervalIntegral.integral_same, mul_zero, sub_zero, Real.exp_zero, mul_one]
  have h_cont0 : ∀ x, ContinuousWithinAt (fun t ↦ u t x) (Ici 0) 0 := fun x ↦ by
    have h1 := continuousOn_intervalIntegral_of_continuousOn hc1_cont 0 self_mem_Ici
    have h2 := continuousOn_intervalIntegral_of_continuousOn hρ_cont 0 self_mem_Ici
    exact continuousWithinAt_const.mul
      (Real.continuous_exp.continuousAt.comp_continuousWithinAt
        ((continuousWithinAt_const.mul h1).sub (continuousWithinAt_const.mul h2)))
  have h_deriv : ∀ x, ∀ t > 0,
      HasDerivAt (fun s ↦ u s x) (fitness b d c₀ x (totalMass u t) * u t x) t := by
    intro x t ht
    have ht1 : 0 ≤ t + 1 := by linarith
    have hsub : uIcc 0 t ⊆ uIcc 0 (t + 1) := by
      rw [uIcc_of_le ht.le, uIcc_of_le ht1]
      exact Icc_subset_Icc_right (by linarith)
    have hsub_ici : uIcc 0 (t + 1) ⊆ Ici 0 := by rw [uIcc_of_le ht1]; exact Icc_subset_Ici_self
    have hc1_deriv : HasDerivAt (fun s ↦ ∫ σ in 0..s, 1 / (1 + c₀ * ρ σ))
        (1 / (1 + c₀ * ρ t)) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hc1_cont.mono (hsub.trans hsub_ici)).intervalIntegrable)
        ((hc1_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
        ((hc1_cont.mono Ioi_subset_Ici_self).continuousAt (Ioi_mem_nhds ht))
    have hρ_deriv : HasDerivAt (fun s ↦ ∫ σ in 0..s, ρ σ) (ρ t) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hρ_cont.mono (hsub.trans hsub_ici)).intervalIntegrable)
        ((hρ_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
        ((hρ_cont.mono Ioi_subset_Ici_self).continuousAt (Ioi_mem_nhds ht))
    have hexp := ((hc1_deriv.const_mul (b x)).sub (hρ_deriv.const_mul (d x))).exp
    have hprod := hexp.const_mul (u₀ x)
    convert hprod using 1
    rw [hmass t ht.le, fitness_def]
    dsimp [u]
    ring
  exact ⟨u, IsSelectionSolution.mk h_nonneg h_int h_cont h_init h_cont0 h_deriv⟩

/-- **Global existence and uniqueness** of selection solutions for `c₀ ≥ 0`, measurable bounded
`b, d` (`0 ≤ d`), and nonnegative integrable initial data `u₀`. -/
theorem existsUnique_selectionSolution {b d : ℝ → ℝ} {c₀ b_M d_M : ℝ} {u₀ : ℝ → ℝ}
    (hc₀ : 0 ≤ c₀) (hb_meas : AEStronglyMeasurable b volume)
    (hd_meas : AEStronglyMeasurable d volume) (hbM : 0 ≤ b_M) (hb : ∀ x, |b x| ≤ b_M)
    (hd_nn : ∀ x, 0 ≤ d x) (hdM : ∀ x, d x ≤ d_M)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_int : Integrable u₀ volume) :
    ∃ u : ℝ → ℝ → ℝ, IsSelectionSolution b d c₀ u₀ u ∧
      ∀ v : ℝ → ℝ → ℝ, IsSelectionSolution b d c₀ u₀ v → ∀ t ≥ 0, ∀ x, v t x = u t x := by
  obtain ⟨u, hu⟩ := exists_selectionSolution hc₀ hb_meas hd_meas hbM hb hd_nn hdM hu₀_nn hu₀_int
  have hd_abs : ∀ x, |d x| ≤ d_M := fun x ↦ by rw [abs_of_nonneg (hd_nn x)]; exact hdM x
  exact ⟨u, hu, fun v hv t ht x ↦ selectionSolution_unique hc₀ hb hd_abs hv hu t ht x⟩

/-- **Global existence and uniqueness under paper assumption `\label{assume1}`**:
`c₀ = 1`, continuous uniformly bounded positive rates `0 < b_m < b x < b_M` and
`0 < d_m < d x < d_M`, and `u₀ ≥ 0` integrable. -/
theorem existsUnique_selectionSolution_of_assume1 {b d : ℝ → ℝ}
    {b_m b_M d_m d_M : ℝ} {u₀ : ℝ → ℝ}
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_int : Integrable u₀ volume) :
    ∃ u : ℝ → ℝ → ℝ, IsSelectionSolution b d 1 u₀ u ∧
      ∀ v : ℝ → ℝ → ℝ, IsSelectionSolution b d 1 u₀ v → ∀ t ≥ 0, ∀ x, v t x = u t x := by
  have hb_abs : ∀ x, |b x| ≤ b_M := fun x ↦ by
    have hpos : 0 < b x := hbm.trans (hb_lower x)
    rw [abs_of_pos hpos]
    exact (hb_upper x).le
  have hbM_nn : 0 ≤ b_M := (hbm.trans (hb_lower 0)).le.trans (hb_upper 0).le
  have hd_nn : ∀ x, 0 ≤ d x := fun x ↦ (hdm.trans (hd_lower x)).le
  exact existsUnique_selectionSolution zero_le_one hb_cont.aestronglyMeasurable
    hd_cont.aestronglyMeasurable hbM_nn hb_abs hd_nn (fun x ↦ (hd_upper x).le) hu₀_nn hu₀_int

end WellPosedness

end Papers.arxiv_2407_00354
