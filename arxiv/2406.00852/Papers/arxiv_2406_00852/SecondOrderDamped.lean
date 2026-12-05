module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Dang-Khoa Nguyen, "Tikhonov
   regularization of monotone operator flows not only ensures strong convergence of the
   trajectories but also speeds up the vanishing of the residuals", arXiv:2406.00852,
   https://arxiv.org/abs/2406.00852, DOI: https://doi.org/10.1016/j.jco.2026.102029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2406_00852.Defs
public import Papers.arxiv_2406_00852.TikhonovRates
public import Papers.arxiv_2406_00852.TimeRescaling

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2406_00852.AnchoredRescaling

/-!
# Second-Order Damped Monotone Operator Flows and Fast OGDA Borderline Convergence

Equivalence between second-order monotone operator flows with vanishing damping $\alpha / s$ and
first-order anchored Tikhonov flows (`prop:connection`), repaired asymptotic convergence rates and
strong convergence to the anchored nearest-point projection (`thm:second-order`), explicit
counterexamples to the printed supercritical $s^\alpha$ denominator and unconditional Part (iii)
convergence claim, strong convergence in the Fast OGDA borderline case $s\dot{\beta}(s) =
(\alpha - 2)\beta(s)$ (`rem33`), and an infinite-dimensional $\ell^2(\mathbb{N})$ non-vacuity
witness (`arXiv:2406.00852`, `main.tex`, Section 3).

## Main declarations

- **Second-order to first-order anchored equivalence (`prop:connection`)**:
  `isSecondOrderDampedSol_iff_isAnchoredTikhonovSol`,
  `existsUnique_isSecondOrderDampedSol_of_lipschitzWith`.
- **Elasticity growth bridge and ODE power-law characterization**:
  `pow_le_of_coe_lt_betaInfIndex`, `tendsto_inv_mul_and_integral_of_neg_one_lt_betaInfIndex`,
  `eq_const_mul_rpow_of_mul_derivWithin_eq`.
- **Repaired `thm:second-order` and Fast OGDA borderline (`rem33`)**:
  `secondOrderDamped_tendsto_zero_and_nearestPointProj`,
  `secondOrderDamped_rates_and_tendsto_of_betaIndex`, `fastOGDA_borderline_rates_and_tendsto`,
  `fastOGDA_rpow_alpha_sub_two_rates_and_tendsto`, `fastOGDA_const_alpha_two_rates_and_tendsto`.
- **Counterexamples and $\ell^2(\mathbb{N})$ witness**:
  `secondOrderDamped_supercritical_rate_counterexample`,
  `secondOrderDamped_unconditional_conv_counterexample`,
  `secondOrderDamped_lp_nat_two_nonvacuity_witness`.

## Source correspondence

Anchored to `main.tex` (`\label{sec3}`, lines `1257–1370`):

- `\label{prop:connection}` (`\label{ds:second-order}`, `\label{ds:first-order}`):
  `isSecondOrderDampedSol_iff_isAnchoredTikhonovSol` and
  `existsUnique_isSecondOrderDampedSol_of_lipschitzWith`.
- `\label{thm:second-order}`: `secondOrderDamped_tendsto_zero_and_nearestPointProj` and
  `secondOrderDamped_rates_and_tendsto_of_betaIndex`.
- `\label{rem33}` (`\label{ds:fast-OGDA}`): `eq_const_mul_rpow_of_mul_derivWithin_eq`,
  `fastOGDA_borderline_rates_and_tendsto`, `fastOGDA_rpow_alpha_sub_two_rates_and_tendsto`,
  and `fastOGDA_const_alpha_two_rates_and_tendsto`.

See `README.md#formalization-notes` for notes on Theorem 3.2
(`secondOrderDamped_rates_and_tendsto_of_betaIndex`,
`secondOrderDamped_tendsto_zero_and_nearestPointProj`, and the accompanying counterexamples).
-/

public section

namespace Papers.arxiv_2406_00852

open Asymptotics Filter MeasureTheory MonotoneEquation Set
open scoped Topology InnerProductSpace NNReal

/-! ### Section 1: Connection to Anchored Tikhonov Flow and Existence/Uniqueness -/

section ConnectionAndExistence

private lemma ae_restrict_Ici_of_forall_Ioo {P : ℝ → Prop} {s₀ : ℝ}
    (h : ∀ n : ℕ, ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo s₀ (s₀ + n + 1)), P s) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici s₀), P s := by
  rw [← MeasureTheory.restrict_Ioi_eq_restrict_Ici, ae_restrict_iff' measurableSet_Ioi]
  have hall : ∀ᵐ s ∂MeasureTheory.volume,
      ∀ n : ℕ, s ∈ Set.Ioo s₀ (s₀ + n + 1) → P s := by
    rw [ae_all_iff]
    intro n
    exact (ae_restrict_iff' measurableSet_Ioo).mp (h n)
  filter_upwards [hall] with s hs_all (hs_gt : s₀ < s)
  obtain ⟨n, hn⟩ := exists_nat_gt (s - s₀ - 1)
  exact hs_all n ⟨hs_gt, by linarith⟩

private lemma derivWithin_eq_deriv_of_differentiableAt_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s₀ s : ℝ} (hs : s₀ < s) (hf : DifferentiableAt ℝ f s) :
    derivWithin f (Set.Ici s₀) s = deriv f s :=
  hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici s₀ s hs.le)

private lemma contDiffOn_differentiableAt_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s₀ s : ℝ} (hf : ContDiffOn ℝ 1 f (Set.Ici s₀))
    (hs : s₀ < s) : DifferentiableAt ℝ f s :=
  (hf.differentiableOn one_ne_zero s hs.le).differentiableAt (Ici_mem_nhds hs)

private lemma deriv_eq_derivWithin_of_contDiffOn_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s₀ s : ℝ} (hf : ContDiffOn ℝ 1 f (Set.Ici s₀))
    (hs : s₀ < s) : deriv f s = derivWithin f (Set.Ici s₀) s :=
  (derivWithin_eq_deriv_of_differentiableAt_Ioi hs
    (contDiffOn_differentiableAt_Ioi hf hs)).symm

private lemma absolutelyContinuousOnInterval_of_eqOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b) (heq : ∀ t ∈ Set.Icc a b, f t = g t) :
    AbsolutelyContinuousOnInterval f a b := by
  refine (MonotoneEquation.absolutelyContinuousOnInterval_iff_exists_integral_eq hab).mpr
    ⟨deriv g, hg.intervalIntegrable_deriv, fun t ht ↦ ?_⟩
  rw [heq t ht, heq a ⟨le_rfl, hab⟩, hg.integral_deriv_eq_sub_of_mem_Icc ht]
  abel

/-- **Proposition `prop:connection`**: for $s_0 > 0$, $\alpha > 1$, and
$\beta \in C^1([s_0, +\infty); \mathbb{R})$, a trajectory $z : [s_0, +\infty) \to H$ is a strong
global solution of the second-order damped system
$$\ddot{z}(s) + \frac{\alpha}{s} \dot{z}(s) + \beta(s) \frac{d}{ds} M(z(s)) +
\left(\dot{\beta}(s) + \frac{\beta(s)}{s}\right) M(z(s)) = 0, \qquad
z(s_0) = z_0,\ \dot{z}(s_0) = \dot{z}_0,$$
if and only if it is a strong global solution of the first-order anchored Tikhonov system
$$\dot{z}(s) + \beta(s) M(z(s)) + \frac{\alpha - 1}{s} (z(s) - v) = 0, \qquad
z(s_0) = z_0,$$
with anchor point $v = z_0 + \frac{s_0}{\alpha - 1}(\dot{z}_0 + \beta(s_0) M(z_0))$. -/
theorem isSecondOrderDampedSol_iff_isAnchoredTikhonovSol
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {α : ℝ} {β : ℝ → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀) (hα : 1 < α)
    (hβ : ContDiffOn ℝ 1 β (Set.Ici s₀)) {z₀ z'₀ : H} {z : ℝ → H} :
    IsSecondOrderDampedSol M α β s₀ z₀ z'₀ z ↔
      IsAnchoredTikhonovSol M β (fun s ↦ (α - 1) / s)
        (z₀ + (s₀ / (α - 1)) • (z'₀ + β s₀ • M z₀)) s₀ z₀ z := by
  let δ : ℝ → ℝ := fun s ↦ (α - 1) / s
  let v : H := z₀ + (s₀ / (α - 1)) • (z'₀ + β s₀ • M z₀)
  have hα1 : α - 1 ≠ 0 := by linarith
  have hδ_cd : ContDiffOn ℝ 1 δ (Set.Ici s₀) :=
    contDiffOn_const.div contDiffOn_id fun s hs ↦ (hs₀.trans_le hs).ne'
  have hβ_cont : ContinuousOn β (Set.Ici s₀) := hβ.continuousOn
  have hδ_cont : ContinuousOn δ (Set.Ici s₀) := hδ_cd.continuousOn
  constructor
  · rintro ⟨hz0, hz'0, hz_ac, hw_ac, hMz_ac, hode⟩
    let w : ℝ → H := derivWithin z (Set.Ici s₀)
    let y : ℝ → H := fun s ↦ s • w s + (s * β s) • M (z s) + (α - 1) • z s
    have hy_ac : ∀ S ≥ s₀, AbsolutelyContinuousOnInterval y s₀ S := fun S hS ↦ by
      have hsub : uIcc s₀ S ⊆ Set.Ici s₀ := by
        rw [uIcc_of_le hS]; exact Icc_subset_Ici_self
      have hid_ac : AbsolutelyContinuousOnInterval id s₀ S :=
        contDiffOn_id.absolutelyContinuousOnInterval
      have hsβ_ac : AbsolutelyContinuousOnInterval (fun s ↦ s * β s) s₀ S :=
        ((contDiffOn_id.mul hβ).mono hsub).absolutelyContinuousOnInterval
      have hconst_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ α - 1) s₀ S :=
        contDiffOn_const.absolutelyContinuousOnInterval
      exact ((hid_ac.smul (hw_ac S hS)).add (hsβ_ac.smul (hMz_ac S hS))).add
        (hconst_ac.smul (hz_ac S hS))
    have hy_deriv_zero : ∀ S ≥ s₀,
        ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo s₀ S), deriv y s = 0 := by
      intro S hS
      have hsub : Set.Ioo s₀ S ⊆ Set.Ici s₀ := fun _ hx ↦ hx.1.le
      have hode_sub : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo s₀ S),
          deriv w s + (α / s) • w s + β s • deriv (fun u ↦ M (z u)) s +
            (derivWithin β (Set.Ici s₀) s + β s / s) • M (z s) = 0 :=
        ae_restrict_of_ae_restrict_of_subset hsub hode
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        (hz_ac S hS).ae_differentiableAt_Ioo, (hw_ac S hS).ae_differentiableAt_Ioo,
        (hMz_ac S hS).ae_differentiableAt_Ioo, hode_sub] with s hs hz_d hw_d hMz_d hs_ode
      have hs_pos : 0 < s := hs₀.trans hs.1
      have hβ_d : DifferentiableAt ℝ β s := contDiffOn_differentiableAt_Ioi hβ hs.1
      have h1 : HasDerivAt (fun u ↦ u • w u) (s • deriv w s + (1 : ℝ) • w s) s :=
        (hasDerivAt_id s).smul hw_d.hasDerivAt
      have hsβ_d : HasDerivAt (fun u ↦ u * β u) (1 * β s + s * deriv β s) s :=
        (hasDerivAt_id s).mul hβ_d.hasDerivAt
      have h2 : HasDerivAt (fun u ↦ (u * β u) • M (z u))
          ((s * β s) • deriv (fun u ↦ M (z u)) s + (1 * β s + s * deriv β s) • M (z s)) s :=
        hsβ_d.smul hMz_d.hasDerivAt
      have h3 : HasDerivAt (fun u ↦ (α - 1) • z u) ((α - 1) • deriv z s) s :=
        (hasDerivAt_const s (α - 1)).smul hz_d.hasDerivAt |>.congr_deriv (by
          rw [zero_smul, add_zero])
      have hy_d_eq : deriv y s =
          (s • deriv w s + (1 : ℝ) • w s) +
            ((s * β s) • deriv (fun u ↦ M (z u)) s + (1 * β s + s * deriv β s) • M (z s)) +
            (α - 1) • deriv z s :=
        ((h1.add h2).add h3).deriv
      have hdz : deriv z s = w s := (derivWithin_eq_deriv_of_differentiableAt_Ioi hs.1 hz_d).symm
      have hdβ : deriv β s = derivWithin β (Set.Ici s₀) s :=
        deriv_eq_derivWithin_of_contDiffOn_Ioi hβ hs.1
      rw [hy_d_eq, hdz, hdβ]
      have hrew : (s • deriv w s + (1 : ℝ) • w s) +
            ((s * β s) • deriv (fun u ↦ M (z u)) s +
              (1 * β s + s * derivWithin β (Set.Ici s₀) s) • M (z s)) +
            (α - 1) • w s =
          s • (deriv w s + (α / s) • w s + β s • deriv (fun u ↦ M (z u)) s +
            (derivWithin β (Set.Ici s₀) s + β s / s) • M (z s)) := by
        simp only [smul_add, smul_smul]
        have hwa : (1 : ℝ) • w s + (α - 1) • w s = (s * (α / s)) • w s := by
          rw [← add_smul]
          congr 1
          field_simp [hs_pos.ne']
          ring
        have hma : (1 * β s + s * derivWithin β (Set.Ici s₀) s) • M (z s) =
            (s * (derivWithin β (Set.Ici s₀) s + β s / s)) • M (z s) := by
          congr 1
          field_simp [hs_pos.ne']
          ring
        rw [← hwa, ← hma]
        abel
      rw [hrew, hs_ode, smul_zero]
    have hy_const : ∀ s ≥ s₀, y s = (α - 1) • v := fun s hs ↦ by
      have hint : ∫ u in s₀..s, deriv y u = 0 := by
        rw [intervalIntegral.integral_of_le hs, restrict_Ioc_eq_restrict_Icc,
          ← restrict_Ioo_eq_restrict_Icc]
        exact integral_eq_zero_of_ae (hy_deriv_zero s hs)
      have hdiff := (hy_ac s hs).integral_deriv_eq_sub
      rw [hint] at hdiff
      have hys : y s = y s₀ := sub_eq_zero.mp hdiff.symm
      have hy0 : y s₀ = (α - 1) • v := by
        dsimp only [y, w, v]
        rw [hz0, hz'0, smul_add (α - 1), smul_smul, mul_div_cancel₀ _ hα1, smul_add, smul_smul]
        abel
      exact hys.trans hy0
    refine ⟨hz0, hz_ac, hMz_ac, ae_restrict_Ici_of_forall_Ioo fun n ↦ ?_⟩
    have hS : s₀ ≤ s₀ + n + 1 := by linarith
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (hz_ac _ hS).ae_differentiableAt_Ioo] with s hs hz_d
    have hs_pos : 0 < s := hs₀.trans hs.1
    have hys := hy_const s hs.1.le
    dsimp only [y, w] at hys
    rw [derivWithin_eq_deriv_of_differentiableAt_Ioi hs.1 hz_d] at hys
    have hzero : s • deriv z s + (s * β s) • M (z s) + (α - 1) • (z s - v) = 0 := by
      have h1 : s • deriv z s + (s * β s) • M (z s) + (α - 1) • (z s - v) =
          (s • deriv z s + (s * β s) • M (z s) + (α - 1) • z s) - (α - 1) • v := by
        rw [smul_sub]; abel
      rw [h1, hys, sub_self]
    have hmul := congrArg (s⁻¹ • ·) hzero
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_zero,
      inv_mul_cancel₀ hs_pos.ne', one_smul] at hmul
    have hs_inv1 : s⁻¹ * (s * β s) = β s := by field_simp [hs_pos.ne']
    have hs_inv2 : s⁻¹ * (α - 1) = δ s := by dsimp only [δ]; ring
    rw [hs_inv1, hs_inv2] at hmul
    exact hmul
  · intro hz
    obtain ⟨hz0, hz_ac, hMz_ac, _⟩ := isAnchoredTikhonovSol_iff.mp hz
    let w : ℝ → H := fun s ↦ -(β s • M (z s) + δ s • (z s - v))
    have hdw_eq : ∀ s ≥ s₀, derivWithin z (Set.Ici s₀) s = w s := fun s hs ↦
      hz.derivWithin_Ici hβ_cont hδ_cont hs
    have hw0 : derivWithin z (Set.Ici s₀) s₀ = z'₀ := by
      rw [hdw_eq s₀ le_rfl]
      dsimp only [w, δ, v]
      rw [hz0, sub_add_cancel_left, smul_neg, smul_smul]
      have hmul : (α - 1) / s₀ * (s₀ / (α - 1)) = 1 := by
        field_simp [hs₀.ne', hα1]
      rw [hmul, one_smul]
      abel
    have hw_ac_aux : ∀ S ≥ s₀, AbsolutelyContinuousOnInterval w s₀ S := fun S hS ↦ by
      have hsub : uIcc s₀ S ⊆ Set.Ici s₀ := by
        rw [uIcc_of_le hS]; exact Icc_subset_Ici_self
      have hβ_ac : AbsolutelyContinuousOnInterval β s₀ S :=
        (hβ.mono hsub).absolutelyContinuousOnInterval
      have hδ_ac : AbsolutelyContinuousOnInterval δ s₀ S :=
        (hδ_cd.mono hsub).absolutelyContinuousOnInterval
      have hz_sub_ac : AbsolutelyContinuousOnInterval (fun s ↦ z s - v) s₀ S :=
        (hz_ac S hS).sub
          ((LipschitzWith.const v).lipschitzOnWith (s := uIcc s₀ S)).absolutelyContinuousOnInterval
      exact ((hβ_ac.smul (hMz_ac S hS)).add (hδ_ac.smul hz_sub_ac)).neg
    have hw_ac : ∀ S ≥ s₀,
        AbsolutelyContinuousOnInterval (derivWithin z (Set.Ici s₀)) s₀ S := fun S hS ↦
      absolutelyContinuousOnInterval_of_eqOn hS (hw_ac_aux S hS)
        fun s hs ↦ hdw_eq s hs.1
    refine ⟨hz0, hw0, hz_ac, hw_ac, hMz_ac, ae_restrict_Ici_of_forall_Ioo fun n ↦ ?_⟩
    have hS : s₀ ≤ s₀ + n + 1 := by linarith
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (hMz_ac _ hS).ae_differentiableAt_Ioo] with s hs hMz_d
    have hs_pos : 0 < s := hs₀.trans hs.1
    have hβ_d : DifferentiableAt ℝ β s := contDiffOn_differentiableAt_Ioi hβ hs.1
    have hδ_d : HasDerivAt δ (-((α - 1) / s ^ 2)) s := by
      have hd := (hasDerivAt_const s (α - 1)).div (hasDerivAt_id s) hs_pos.ne'
      refine hd.congr_deriv ?_
      simp only [zero_mul, zero_sub, id_eq]; ring
    have hz_d : HasDerivAt z (w s) s := by
      simpa only [w] using hz.hasDerivAt hβ_cont hδ_cont hs.1
    have hw_eq_ev : derivWithin z (Set.Ici s₀) =ᶠ[𝓝 s] w := by
      filter_upwards [Ici_mem_nhds hs.1] with u hu using hdw_eq u hu
    have h1 : HasDerivAt (fun u ↦ β u • M (z u))
        (β s • deriv (fun u ↦ M (z u)) s + deriv β s • M (z s)) s :=
      hβ_d.hasDerivAt.smul hMz_d.hasDerivAt
    have h2 : HasDerivAt (fun u ↦ δ u • (z u - v))
        (δ s • w s + (-((α - 1) / s ^ 2)) • (z s - v)) s :=
      hδ_d.smul (hz_d.sub_const v)
    have hwd_eq : deriv w s =
        -(β s • deriv (fun u ↦ M (z u)) s + deriv β s • M (z s) +
          (δ s • w s + (-((α - 1) / s ^ 2)) • (z s - v))) :=
      (h1.add h2).neg.deriv
    have hd_w : deriv (derivWithin z (Set.Ici s₀)) s = deriv w s := hw_eq_ev.deriv_eq
    have hdβ : deriv β s = derivWithin β (Set.Ici s₀) s :=
      deriv_eq_derivWithin_of_contDiffOn_Ioi hβ hs.1
    have hdzv : (-((α - 1) / s ^ 2)) • (z s - v) =
        (1 / s) • w s + (β s / s) • M (z s) := by
      have hws : δ s • (z s - v) = -(w s + β s • M (z s)) := by
        dsimp only [w]; abel
      have hneg : (-((α - 1) / s ^ 2)) • (z s - v) = (-(s⁻¹)) • (δ s • (z s - v)) := by
        rw [smul_smul]; congr 1; dsimp only [δ]; field_simp [hs_pos.ne']
      rw [hneg, hws, smul_neg, neg_smul, neg_neg, smul_add, smul_smul, one_div]
      congr 1; field_simp [hs_pos.ne']
    rw [hd_w, hwd_eq, hdw_eq s hs.1.le, hdβ, hdzv]
    dsimp only [δ]
    have hadd : (α / s) • w s = (1 / s) • w s + ((α - 1) / s) • w s := by
      rw [← add_smul]; congr 1; field_simp [hs_pos.ne']; ring
    rw [hadd, add_smul (derivWithin β (Set.Ici s₀) s) (β s / s) (M (z s))]
    abel

/-- Global Cauchy–Lipschitz existence and uniqueness on $[s_0, +\infty)$ for the second-order
damped monotone operator flow when $M$ is Lipschitz and $\beta \in C^1([s_0, +\infty))$. -/
theorem existsUnique_isSecondOrderDampedSol_of_lipschitzWith
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : ℝ≥0} {M : H → H} {α : ℝ} {β : ℝ → ℝ} {s₀ : ℝ}
    (hs₀ : 0 < s₀) (hα : 1 < α) (hM : LipschitzWith K M)
    (hβ : ContDiffOn ℝ 1 β (Set.Ici s₀)) (z₀ z'₀ : H) :
    ∃ z : ℝ → H, IsSecondOrderDampedSol M α β s₀ z₀ z'₀ z ∧
      ∀ z' : ℝ → H, IsSecondOrderDampedSol M α β s₀ z₀ z'₀ z' → Set.EqOn z' z (Set.Ici s₀) := by
  have hδ_cont : ContinuousOn (fun s ↦ (α - 1) / s) (Set.Ici s₀) :=
    continuousOn_const.div continuousOn_id fun s hs ↦ (hs₀.trans_le hs).ne'
  obtain ⟨z, hz, huniq⟩ := existsUnique_isAnchoredTikhonovSol_of_lipschitzWith hM hβ.continuousOn
    hδ_cont (z₀ + (s₀ / (α - 1)) • (z'₀ + β s₀ • M z₀)) z₀
  have hiff := fun z' ↦
    isSecondOrderDampedSol_iff_isAnchoredTikhonovSol (M := M) hs₀ hα hβ (z₀ := z₀) (z'₀ := z'₀)
      (z := z')
  exact ⟨z, (hiff z).mpr hz, fun z' hz' ↦ huniq z' ((hiff z').mp hz')⟩

end ConnectionAndExistence

/-! ### Section 2: Elasticity Growth Bridge and Power-Law ODE Characterization -/

section ElasticityBridge

/-- Lower power-law bound from the elasticity index: if $s_0 > 0$,
$\beta \in C^1([s_0, +\infty); \mathbb{R}_{++})$, and $(c : \overline{\mathbb{R}}) < \beta_i$,
then there exists $r > c$ such that $\beta(s_0)(s / s_0)^r \le \beta(s)$ for all $s \ge s_0$. -/
theorem pow_le_of_coe_lt_betaInfIndex {s₀ c : ℝ} {β : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hc : (c : EReal) < betaInfIndex s₀ β) :
    ∃ r : ℝ, c < r ∧ ∀ s ≥ s₀, β s₀ * (s / s₀) ^ r ≤ β s := by
  obtain ⟨r, hr_gt, hle⟩ := exists_gt_forall_ge_of_coe_lt_sInf_Ici
    (by simpa only [betaInfIndex_def] using hc)
  refine ⟨r, hr_gt, fun s hs ↦ ?_⟩
  let g : ℝ → ℝ := fun u ↦ Real.log (β u) - r * Real.log u
  have hg_cont : ContinuousOn g (Set.Ici s₀) :=
    (hβ_cd.continuousOn.log fun u hu ↦ (hβ_pos u hu).ne').sub
      (continuousOn_const.mul (continuousOn_id.log fun u hu ↦ (hs₀.trans_le hu).ne'))
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Ici s₀)) := by
    rw [interior_Ici]
    intro u (hu : s₀ < u)
    have hβ_d := (contDiffOn_differentiableAt_Ioi hβ_cd hu).log (hβ_pos u hu.le).ne'
    have hl_d := (differentiableAt_id.log (hs₀.trans hu).ne').const_mul r
    exact (hβ_d.sub hl_d).differentiableWithinAt
  have hg_mono : MonotoneOn g (Set.Ici s₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici s₀) hg_cont hg_diff ?_
    rw [interior_Ici]
    intro u (hu : s₀ < u)
    have hu_pos : 0 < u := hs₀.trans hu
    have hβ_d := contDiffOn_differentiableAt_Ioi hβ_cd hu
    have hd_logβ : HasDerivAt (fun x ↦ Real.log (β x)) (deriv β u / β u) u :=
      hβ_d.hasDerivAt.log (hβ_pos u hu.le).ne'
    have hd_logu : HasDerivAt (fun x ↦ r * Real.log x) (r * u⁻¹) u :=
      (Real.hasDerivAt_log hu_pos.ne').const_mul r
    have hg_d : deriv g u = deriv β u / β u - r * u⁻¹ := (hd_logβ.sub hd_logu).deriv
    rw [hg_d, deriv_eq_derivWithin_of_contDiffOn_Ioi hβ_cd hu]
    have hru := hle u hu.le
    rw [le_div_iff₀ (hβ_pos u hu.le)] at hru
    have hdiff_nn : 0 ≤ u * derivWithin β (Set.Ici s₀) u - r * β u := sub_nonneg.mpr hru
    have hrew : derivWithin β (Set.Ici s₀) u / β u - r * u⁻¹ =
        (u * derivWithin β (Set.Ici s₀) u - r * β u) / (u * β u) := by
      field_simp [hu_pos.ne', (hβ_pos u hu.le).ne']
    rw [hrew]
    exact div_nonneg hdiff_nn (mul_pos hu_pos (hβ_pos u hu.le)).le
  have hg_le : g s₀ ≤ g s := hg_mono le_rfl hs hs
  have hs_pos : 0 < s := hs₀.trans_le hs
  have hlog_le : Real.log (β s₀ * (s / s₀) ^ r) ≤ Real.log (β s) := by
    rw [Real.log_mul (hβ_pos s₀ le_rfl).ne' (Real.rpow_pos_of_pos (div_pos hs_pos hs₀) r).ne',
      Real.log_rpow (div_pos hs_pos hs₀), Real.log_div hs_pos.ne' hs₀.ne']
    dsimp only [g] at hg_le
    linarith
  exact (Real.log_le_log_iff (mul_pos (hβ_pos s₀ le_rfl)
    (Real.rpow_pos_of_pos (div_pos hs_pos hs₀) r)) (hβ_pos s hs)).mp hlog_le

/-- If $s_0 > 0$, $\beta \in C^1([s_0, +\infty); \mathbb{R}_{++})$, and $-1 < \beta_i$, then
$\frac{1}{s \beta(s)} \to 0$ and $\int_{s_0}^s \beta(u)\,du \to +\infty$ as $s \to +\infty$. -/
theorem tendsto_inv_mul_and_integral_of_neg_one_lt_betaInfIndex {s₀ : ℝ} {β : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hbi : (-1 : EReal) < betaInfIndex s₀ β) :
    Tendsto (fun s ↦ 1 / (s * β s)) atTop (𝓝 0) ∧
      Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop := by
  obtain ⟨r, hr_gt, hle⟩ := pow_le_of_coe_lt_betaInfIndex hs₀ hβ_cd hβ_pos
    (by rw [EReal.coe_neg, EReal.coe_one]; exact hbi)
  have hr1 : 0 < r + 1 := by linarith
  let k : ℝ := β s₀ / s₀ ^ r
  have hk_pos : 0 < k := div_pos (hβ_pos s₀ le_rfl) (Real.rpow_pos_of_pos hs₀ r)
  have hk_le : ∀ s ≥ s₀, k * s ^ r ≤ β s := fun s hs ↦ by
    have hs_pos : 0 < s := hs₀.trans_le hs
    have heq : β s₀ * (s / s₀) ^ r = k * s ^ r := by
      dsimp only [k]; rw [Real.div_rpow hs_pos.le hs₀.le]; ring
    exact heq ▸ hle s hs
  refine ⟨?_, ?_⟩
  · have hlim0 : Tendsto (fun s : ℝ ↦ k⁻¹ * s ^ (-(r + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hr1).const_mul k⁻¹
    refine squeeze_zero' ?_ ?_ hlim0
    · filter_upwards [eventually_ge_atTop s₀] with s hs
      have hs_pos := hs₀.trans_le hs
      have hβs := hβ_pos s hs
      positivity
    filter_upwards [eventually_ge_atTop s₀] with s hs
    have hs_pos : 0 < s := hs₀.trans_le hs
    have hprod_pos : 0 < k * s ^ (r + 1) := mul_pos hk_pos (Real.rpow_pos_of_pos hs_pos _)
    have hprod_le : k * s ^ (r + 1) ≤ s * β s := by
      calc k * s ^ (r + 1) = s * (k * s ^ r) := by
            rw [Real.rpow_add hs_pos, Real.rpow_one]; ring
        _ ≤ s * β s := mul_le_mul_of_nonneg_left (hk_le s hs) hs_pos.le
    rw [one_div]
    calc (s * β s)⁻¹ ≤ (k * s ^ (r + 1))⁻¹ := inv_anti₀ hprod_pos hprod_le
      _ = k⁻¹ * s ^ (-(r + 1)) := by rw [Real.rpow_neg hs_pos.le, mul_inv]
  · have hpow_top : Tendsto (fun s : ℝ ↦ k * (s ^ (r + 1) - s₀ ^ (r + 1)) / (r + 1))
        atTop atTop := by
      have h1 := ((tendsto_rpow_atTop hr1).atTop_add
        (tendsto_const_nhds (x := -(s₀ ^ (r + 1))))).atTop_mul_const
        (div_pos hk_pos hr1)
      exact h1.congr fun s ↦ by ring
    refine tendsto_atTop_mono' atTop ?_ hpow_top
    filter_upwards [eventually_ge_atTop s₀] with s hs
    have hcont_pow : ContinuousOn (fun u : ℝ ↦ k * u ^ (r + 1) / (r + 1)) (uIcc s₀ s) := by
      rw [uIcc_of_le hs]
      exact (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun u (hu : u ∈ Set.Icc s₀ s) ↦ Or.inl (hs₀.trans_le hu.1).ne')).div_const _
    have hint_sub : ∫ u in s₀..s, k * u ^ r =
        k * s ^ (r + 1) / (r + 1) - k * s₀ ^ (r + 1) / (r + 1) := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_pow (fun u hu ↦ ?_)
        ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun u (hu : u ∈ uIcc s₀ s) ↦ by
            rw [uIcc_of_le hs] at hu
            exact Or.inl (hs₀.trans_le hu.1).ne')).intervalIntegrable)
      rw [min_eq_left hs] at hu
      have hu_pos : 0 < u := hs₀.trans_le hu.1.le
      have hd :=
        ((Real.hasDerivAt_rpow_const (p := r + 1) (Or.inl hu_pos.ne')).const_mul k).div_const
          (r + 1)
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      have hsub : r + 1 - 1 = r := by ring
      rw [hsub]
      field_simp [hr1.ne']
    have hint_k : ∫ u in s₀..s, k * u ^ r =
        k * (s ^ (r + 1) - s₀ ^ (r + 1)) / (r + 1) := by
      rw [hint_sub]
      ring
    rw [← hint_k]
    refine intervalIntegral.integral_mono_on hs ?_ ?_ fun u hu ↦ hk_le u hu.1
    · exact (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ by
        rw [uIcc_of_le hs] at hu
        exact Or.inl (hs₀.trans_le hu.1).ne')).intervalIntegrable
    · exact (hβ_cd.continuousOn.mono (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)
        ).intervalIntegrable

/-- Exact power-law ODE characterization (`rem33`): if $s_0 > 0$,
$\beta \in C^1([s_0, +\infty); \mathbb{R})$, and $s \dot{\beta}(s) = (\alpha - 2) \beta(s)$
for all $s \ge s_0$, then $\beta(s) = \frac{\beta(s_0)}{s_0^{\alpha - 2}} s^{\alpha - 2}$
for all $s \ge s_0$. -/
theorem eq_const_mul_rpow_of_mul_derivWithin_eq {s₀ α : ℝ} {β : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀))
    (hβ_eq : ∀ s ≥ s₀, s * derivWithin β (Set.Ici s₀) s = (α - 2) * β s) :
    ∀ s ≥ s₀, β s = (β s₀ / s₀ ^ (α - 2)) * s ^ (α - 2) := by
  let p : ℝ := α - 2
  let h : ℝ → ℝ := fun u ↦ u ^ (-p) * β u
  have hh_cd : ContDiffOn ℝ 1 h (Set.Ici s₀) :=
    (contDiffOn_id.rpow_const_of_ne fun u hu ↦ (hs₀.trans_le hu).ne').mul hβ_cd
  have hh_const : ∀ s ≥ s₀, h s = h s₀ := fun s hs ↦ by
    have hsub : uIcc s₀ s ⊆ Set.Ici s₀ := by
      rw [uIcc_of_le hs]; exact Icc_subset_Ici_self
    have hh_ac : AbsolutelyContinuousOnInterval h s₀ s :=
      (hh_cd.mono hsub).absolutelyContinuousOnInterval
    have hint_zero : ∫ u in s₀..s, deriv h u = 0 := by
      rw [intervalIntegral.integral_of_le hs, restrict_Ioc_eq_restrict_Icc,
        ← restrict_Ioo_eq_restrict_Icc]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu_pos : 0 < u := hs₀.trans hu.1
      have hpow_d := Real.hasDerivAt_rpow_const (p := -p) (Or.inl hu_pos.ne')
      have hβ_d := (contDiffOn_differentiableAt_Ioi hβ_cd hu.1).hasDerivAt
      have hh_d : deriv h u = (-p * u ^ (-p - 1)) * β u + u ^ (-p) * deriv β u :=
        (hpow_d.mul hβ_d).deriv
      rw [Pi.zero_apply, hh_d, deriv_eq_derivWithin_of_contDiffOn_Ioi hβ_cd hu.1,
        Real.rpow_sub hu_pos, Real.rpow_one]
      have heq_u := hβ_eq u hu.1.le
      have hrew : -p * (u ^ (-p) / u) * β u + u ^ (-p) * derivWithin β (Set.Ici s₀) u =
          (u ^ (-p) / u) * (u * derivWithin β (Set.Ici s₀) u - p * β u) := by
        field_simp [hu_pos.ne']; ring
      rw [hrew, heq_u, sub_self, mul_zero]
    have hdiff := hh_ac.integral_deriv_eq_sub
    rw [hint_zero] at hdiff
    exact sub_eq_zero.mp hdiff.symm
  intro s hs
  have hs_pos : 0 < s := hs₀.trans_le hs
  have h1 := congrArg (fun x ↦ s ^ p * x) (hh_const s hs)
  dsimp only [h] at h1
  rw [← mul_assoc, Real.rpow_neg hs_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hs_pos p).ne',
    one_mul, Real.rpow_neg hs₀.le] at h1
  rw [h1]
  ring

end ElasticityBridge

/-! ### Section 3: Repaired Theorem `thm:second-order` and Fast OGDA Borderline (`rem33`) -/

section SecondOrderRatesAndFastOGDA

/-- Repaired general strong-convergence statement (`thm:second-order` Part (iii)) on an
arbitrary real Hilbert space: under $s_0 > 0$, $\alpha > 1$, $\beta \in C^1([s_0, +\infty);
\mathbb{R}_{++})$ satisfying $\frac{1}{s \beta(s)} \to 0$, $\int_{s_0}^{+\infty} \beta = +\infty$,
and either bounded variation of $\frac{1}{s\beta(s)}$ or logarithmic-derivative decay
$\frac{1}{s\beta(s)}|1 + \frac{s\dot{\beta}(s)}{\beta(s)}| \to 0$, every solution $z$ of the
second-order damped system satisfies $\|M(z(s))\| \to 0$ and
$z(s) \to \pi_{\mathrm{zer}\,M}\bigl(z_0 + \frac{s_0}{\alpha - 1}(\dot{z}_0 +
\beta(s_0) M(z_0))\bigr)$ strongly as $s \to +\infty$. -/
theorem secondOrderDamped_tendsto_zero_and_nearestPointProj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {α : ℝ} {β : ℝ → ℝ} {s₀ : ℝ} {z₀ z'₀ : H} {z : ℝ → H}
    (hs₀ : 0 < s₀) (hα : 1 < α) (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hlim_sβ : Tendsto (fun s ↦ 1 / (s * β s)) atTop (𝓝 0))
    (hdiv_β : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop)
    (hz : IsSecondOrderDampedSol M α β s₀ z₀ z'₀ z)
    (hcond : IntegrableOn (fun s ↦ |derivWithin (fun u ↦ 1 / (u * β u)) (Set.Ici s₀) s|)
        (Set.Ici s₀) volume ∨
      Tendsto (fun s ↦ |1 + s * derivWithin β (Set.Ici s₀) s / β s| / (s * β s))
        atTop (𝓝 0)) :
    Tendsto (fun s ↦ ‖M (z s)‖) atTop (𝓝 0) ∧
      Tendsto z atTop
        (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M)
          (z₀ + (s₀ / (α - 1)) • (z'₀ + β s₀ • M z₀)))) := by
  have hα1 : 0 < α - 1 := by linarith
  have hreg := isRescaledTikhonovReg_alpha_div_s hs₀ hα1 hβ_cd hβ_pos hlim_sβ hdiv_β
  have hy := (isSecondOrderDampedSol_iff_isAnchoredTikhonovSol hs₀ hα hβ_cd).mp hz
  have hcond_anch :
      IntegrableOn (fun s ↦ |derivWithin (fun u ↦ ((α - 1) / u) / β u) (Set.Ici s₀) s|)
        (Set.Ici s₀) volume ∨
      Tendsto (fun s ↦ (1 / β s) *
        |derivWithin (fun u ↦ (α - 1) / u) (Set.Ici s₀) s / ((α - 1) / s) -
          derivWithin β (Set.Ici s₀) s / β s|) atTop (𝓝 0) := by
    rcases hcond with hBV | hlim
    · refine Or.inl ?_
      have heq_fn : (fun u ↦ ((α - 1) / u) / β u) = fun u ↦ (α - 1) * (1 / (u * β u)) := by
        funext u; ring
      have hcongr : ∀ s ∈ Set.Ici s₀,
          |derivWithin (fun u ↦ ((α - 1) / u) / β u) (Set.Ici s₀) s| =
            (α - 1) * |derivWithin (fun u ↦ 1 / (u * β u)) (Set.Ici s₀) s| := fun s hs ↦ by
        have hd_inv : DifferentiableWithinAt ℝ (fun u ↦ 1 / (u * β u)) (Set.Ici s₀) s := by
          have hd_id : DifferentiableWithinAt ℝ id (Set.Ici s₀) s := differentiableWithinAt_id
          have hd_β : DifferentiableWithinAt ℝ β (Set.Ici s₀) s :=
            hβ_cd.differentiableOn one_ne_zero s hs
          exact (differentiableWithinAt_const 1).div (hd_id.mul hd_β)
            (mul_pos (hs₀.trans_le hs) (hβ_pos s hs)).ne'
        rw [heq_fn, derivWithin_const_mul (α - 1) hd_inv, abs_mul, abs_of_pos hα1]
      exact IntegrableOn.congr_fun (hBV.const_mul (α - 1))
        (fun s hs ↦ (hcongr s hs).symm) measurableSet_Ici
    · refine Or.inr ?_
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop s₀] with s hs
      have hs_pos : 0 < s := hs₀.trans_le hs
      have hβs := hβ_pos s hs
      have hd_δ : derivWithin (fun u ↦ (α - 1) / u) (Set.Ici s₀) s = -(α - 1) / s ^ 2 := by
        have hd : HasDerivWithinAt (fun u ↦ (α - 1) / u) (-(α - 1) / s ^ 2) (Set.Ici s₀) s :=
          (((hasDerivAt_const s (α - 1)).div (hasDerivAt_id s) hs_pos.ne').congr_deriv
            (by simp)).hasDerivWithinAt
        exact hd.derivWithin (uniqueDiffOn_Ici s₀ s hs)
      rw [hd_δ]
      have h1 : (-(α - 1) / s ^ 2) / ((α - 1) / s) - derivWithin β (Set.Ici s₀) s / β s =
          -(1 + s * derivWithin β (Set.Ici s₀) s / β s) / s := by
        field_simp [hs_pos.ne', hα1.ne', hβs.ne']; ring
      rw [h1, abs_div, abs_neg, abs_of_pos hs_pos]
      field_simp [hs_pos.ne', hβs.ne']
  exact anchoredTikhonov_tendsto_zero_and_nearestPointProj hM hcont hne hreg hy hcond_anch

/-- **Repaired Theorem `thm:second-order`**: for $s_0 > 0$, $\alpha > 1$, continuous monotone
$M : H \to H$ on a real Hilbert space with nonempty zero set, $\beta \in C^1([s_0, +\infty);
\mathbb{R}_{++})$, and any solution $z$ of the second-order damped system:
1. if $\alpha - 2 < \beta_i$, then
   $\|\dot{z}(s)\| = \mathcal{O}(\beta(s) / s^{\alpha - 1})$ and
   $\|M(z(s))\| = \mathcal{O}(1 / s^{\alpha - 1})$ as $s \to +\infty$ (repairing the printed
   $s^\alpha$ denominators);
2. if $-1 < \beta_i \le \beta_s < \alpha - 2$ or $s\dot{\beta}(s)/\beta(s) = \alpha - 2$ for
   all $s \ge s_0$, then $\|\dot{z}(s)\| = \mathcal{O}(1 / s)$ and
   $\|M(z(s))\| = \mathcal{O}(1 / (s \beta(s)))$ as $s \to +\infty$;
3. $z(s)$ converges strongly to
   $\pi_{\mathrm{zer}\,M}\bigl(z_0 + \frac{s_0}{\alpha - 1}(\dot{z}_0 +
   \beta(s_0) M(z_0))\bigr)$ as $s \to +\infty$. -/
theorem secondOrderDamped_rates_and_tendsto_of_betaIndex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {α : ℝ} {β : ℝ → ℝ} {s₀ : ℝ} {z₀ z'₀ : H} {z : ℝ → H}
    (hs₀ : 0 < s₀) (hα : 1 < α) (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hz : IsSecondOrderDampedSol M α β s₀ z₀ z'₀ z)
    (hidx : ((α - 2 : ℝ) : EReal) < betaInfIndex s₀ β ∨
      (((-1 : EReal) < betaInfIndex s₀ β ∧
        betaSupIndex s₀ β < ((α - 2 : ℝ) : EReal)) ∨
      (∀ s ≥ s₀, s * derivWithin β (Set.Ici s₀) s / β s = α - 2))) :
    (((α - 2 : ℝ) : EReal) < betaInfIndex s₀ β →
      (fun s ↦ ‖derivWithin z (Set.Ici s₀) s‖) =O[atTop] (fun s ↦ β s / s ^ (α - 1)) ∧
      (fun s ↦ ‖M (z s)‖) =O[atTop] (fun s ↦ 1 / s ^ (α - 1))) ∧
    ((((-1 : EReal) < betaInfIndex s₀ β ∧ betaSupIndex s₀ β < ((α - 2 : ℝ) : EReal)) ∨
        (∀ s ≥ s₀, s * derivWithin β (Set.Ici s₀) s / β s = α - 2)) →
      (fun s ↦ ‖derivWithin z (Set.Ici s₀) s‖) =O[atTop] (fun s ↦ 1 / s) ∧
      (fun s ↦ ‖M (z s)‖) =O[atTop] (fun s ↦ 1 / (s * β s))) ∧
    Tendsto z atTop
      (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M)
        (z₀ + (s₀ / (α - 1)) • (z'₀ + β s₀ • M z₀)))) := by
  have hα1 : 0 < α - 1 := by linarith
  have hneg1_lt_bi : (-1 : EReal) < betaInfIndex s₀ β := by
    rcases hidx with hsup | ⟨hsub, _⟩ | hconst
    · have h1 : (-1 : EReal) < ((α - 2 : ℝ) : EReal) := by
        rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by rfl, EReal.coe_lt_coe_iff]; linarith
      exact h1.trans hsup
    · exact hsub
    · obtain ⟨hinf, _⟩ := sInf_eq_coe_and_sSup_eq_coe_Ici_iff.mpr hconst
      have hbi_eq : betaInfIndex s₀ β = ((α - 2 : ℝ) : EReal) := by
        simpa only [betaInfIndex_def] using hinf
      rw [hbi_eq, show (-1 : EReal) = ((-1 : ℝ) : EReal) by rfl, EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨hlim_sβ, hdiv_β⟩ :=
    tendsto_inv_mul_and_integral_of_neg_one_lt_betaInfIndex hs₀ hβ_cd hβ_pos hneg1_lt_bi
  have hy := (isSecondOrderDampedSol_iff_isAnchoredTikhonovSol hs₀ hα hβ_cd).mp hz
  have hidx_anch : (((α - 1) - 1 : ℝ) : EReal) < betaInfIndex s₀ β ∨
      (((-1 - (α - 1) : ℝ) : EReal) < betaInfIndex s₀ β ∧
        betaSupIndex s₀ β < (((α - 1) - 1 : ℝ) : EReal)) ∨
      (betaInfIndex s₀ β = (((α - 1) - 1 : ℝ) : EReal) ∧
        betaSupIndex s₀ β = (((α - 1) - 1 : ℝ) : EReal)) := by
    have hsub1 : (α - 1) - 1 = α - 2 := by ring
    have hneg_lt : ((-1 - (α - 1) : ℝ) : EReal) < (-1 : EReal) := by
      rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by rfl, EReal.coe_lt_coe_iff]; linarith
    rcases hidx with hsup | ⟨hsub_lo, hsub_hi⟩ | hconst
    · exact Or.inl (by rwa [hsub1])
    · exact Or.inr (Or.inl ⟨hneg_lt.trans hsub_lo, by rwa [hsub1]⟩)
    · obtain ⟨hinf, hsup⟩ := sInf_eq_coe_and_sSup_eq_coe_Ici_iff.mpr hconst
      refine Or.inr (Or.inr ⟨?_, ?_⟩) <;> rw [hsub1]
      · simpa only [betaInfIndex_def] using hinf
      · simpa only [betaSupIndex_def] using hsup
  obtain ⟨h1, h2, htend⟩ := anchoredTikhonov_alpha_div_s_rates_and_tendsto hs₀ hα1 hM hcont hne
    hβ_cd hβ_pos hlim_sβ hdiv_β hy hidx_anch
  refine ⟨fun hsup ↦ ?_, fun hsub_or_const ↦ ?_, htend⟩
  · exact h1 (Or.inl (by rwa [show (α - 1) - 1 = α - 2 by ring]))
  · rcases hsub_or_const with ⟨hsub_lo, hsub_hi⟩ | hconst
    · have hneg_lt : ((-1 - (α - 1) : ℝ) : EReal) < (-1 : EReal) := by
        rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by rfl, EReal.coe_lt_coe_iff]; linarith
      exact h2 ⟨hneg_lt.trans hsub_lo, by rwa [show (α - 1) - 1 = α - 2 by ring]⟩
    · obtain ⟨hinf, hsup⟩ := sInf_eq_coe_and_sSup_eq_coe_Ici_iff.mpr hconst
      have hbi : betaInfIndex s₀ β = (((α - 1) - 1 : ℝ) : EReal) := by
        rw [show (α - 1) - 1 = α - 2 by ring]; simpa only [betaInfIndex_def] using hinf
      have hbs : betaSupIndex s₀ β = (((α - 1) - 1 : ℝ) : EReal) := by
        rw [show (α - 1) - 1 = α - 2 by ring]; simpa only [betaSupIndex_def] using hsup
      obtain ⟨hv, hm⟩ := h1 (Or.inr ⟨hbi, hbs⟩)
      have hβ_pow := eq_const_mul_rpow_of_mul_derivWithin_eq hs₀ hβ_cd fun s hs ↦ by
        have heq := hconst s hs
        rw [div_eq_iff (hβ_pos s hs).ne'] at heq
        exact heq
      have hβ0_pos : 0 < β s₀ := hβ_pos s₀ le_rfl
      have hc_pos : 0 < β s₀ / s₀ ^ (α - 2) := div_pos hβ0_pos (Real.rpow_pos_of_pos hs₀ _)
      have hv_O : (fun s ↦ β s / s ^ (α - 1)) =O[atTop] (fun s ↦ 1 / s) := by
        refine IsBigO.of_bound (β s₀ / s₀ ^ (α - 2)) ?_
        filter_upwards [eventually_ge_atTop s₀] with s hs
        have hs_pos : 0 < s := hs₀.trans_le hs
        rw [hβ_pow s hs]
        have hrpow_div : s ^ (α - 2) / s ^ (α - 1) = 1 / s := by
          rw [← Real.rpow_sub hs_pos, show (α - 2) - (α - 1) = -1 by ring,
            Real.rpow_neg_one, one_div]
        rw [mul_div_assoc, hrpow_div,
          Real.norm_of_nonneg (mul_nonneg hc_pos.le (div_nonneg zero_le_one hs_pos.le)),
          Real.norm_of_nonneg (div_nonneg zero_le_one hs_pos.le)]
      have hm_O : (fun s ↦ 1 / s ^ (α - 1)) =O[atTop] (fun s ↦ 1 / (s * β s)) := by
        refine IsBigO.of_bound (β s₀ / s₀ ^ (α - 2)) ?_
        filter_upwards [eventually_ge_atTop s₀] with s hs
        have hs_pos : 0 < s := hs₀.trans_le hs
        rw [hβ_pow s hs]
        have hsβ_eq : s * ((β s₀ / s₀ ^ (α - 2)) * s ^ (α - 2)) =
            (β s₀ / s₀ ^ (α - 2)) * s ^ (α - 1) := by
          have hr : s * s ^ (α - 2) = s ^ (α - 1) := by
            rw [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add hs_pos, Real.rpow_one]
          rw [← mul_left_comm, hr]
        rw [hsβ_eq, Real.norm_of_nonneg (div_nonneg zero_le_one (Real.rpow_pos_of_pos hs_pos _).le),
          Real.norm_of_nonneg (div_nonneg zero_le_one
            (mul_pos hc_pos (Real.rpow_pos_of_pos hs_pos _)).le)]
        exact le_of_eq (by field_simp [hc_pos.ne', (Real.rpow_pos_of_pos hs_pos (α - 1)).ne'])
      exact ⟨hv.trans hv_O, hm.trans hm_O⟩

/-- **Remark `rem33` (Fast OGDA borderline convergence)**: if $s_0 > 0$, $\alpha > 1$,
$\beta \in C^1([s_0, +\infty); \mathbb{R}_{++})$ satisfies $s \dot{\beta}(s) =
(\alpha - 2) \beta(s)$ on $[s_0, +\infty)$, and $z$ solves the Fast OGDA dynamics, then
$\|\dot{z}(s)\| = \mathcal{O}(1 / s)$, $\|M(z(s))\| = \mathcal{O}(1 / (s \beta(s)))$, and
$z(s) \to \pi_{\mathrm{zer}\,M}\bigl(z_0 + \frac{s_0}{\alpha - 1}(\dot{z}_0 +
\beta(s_0) M(z_0))\bigr)$ strongly as $s \to +\infty$. -/
theorem fastOGDA_borderline_rates_and_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {α : ℝ} {β : ℝ → ℝ} {s₀ : ℝ} {z₀ z'₀ : H} {z : ℝ → H}
    (hs₀ : 0 < s₀) (hα : 1 < α) (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_eq : ∀ s ≥ s₀, s * derivWithin β (Set.Ici s₀) s = (α - 2) * β s)
    (hz : IsFastOGDASol M α β s₀ z₀ z'₀ z) :
    (fun s ↦ ‖derivWithin z (Set.Ici s₀) s‖) =O[atTop] (fun s ↦ 1 / s) ∧
      (fun s ↦ ‖M (z s)‖) =O[atTop] (fun s ↦ 1 / (s * β s)) ∧
      Tendsto z atTop
        (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M)
          (z₀ + (s₀ / (α - 1)) • (z'₀ + β s₀ • M z₀)))) := by
  have hz2 := (isFastOGDASol_iff_isSecondOrderDampedSol_of_mul_derivWithin_eq hs₀ hβ_eq).mp hz
  have hratio : ∀ s ≥ s₀, s * derivWithin β (Set.Ici s₀) s / β s = α - 2 := fun s hs ↦ by
    rw [div_eq_iff (hβ_pos s hs).ne']
    exact hβ_eq s hs
  obtain ⟨_, h2, htend⟩ := secondOrderDamped_rates_and_tendsto_of_betaIndex hs₀ hα hM hcont hne
    hβ_cd hβ_pos hz2 (Or.inr (Or.inr hratio))
  obtain ⟨hv, hm⟩ := h2 (Or.inr hratio)
  exact ⟨hv, hm, htend⟩

/-- Explicit power-law Fast OGDA borderline corollary (`rem33`): for $s_0 > 0$, $\alpha > 1$,
$\beta_0 > 0$, and $\beta(s) = \beta_0 s^{\alpha - 2}$, every solution $z$ of Fast OGDA satisfies
$\|\dot{z}(s)\| = \mathcal{O}(1 / s)$, $\|M(z(s))\| = \mathcal{O}(1 / s^{\alpha - 1})$, and
$z(s) \to \pi_{\mathrm{zer}\,M}\bigl(z_0 + \frac{s_0}{\alpha - 1}(\dot{z}_0 +
\beta_0 s_0^{\alpha - 2} M(z_0))\bigr)$ strongly. -/
theorem fastOGDA_rpow_alpha_sub_two_rates_and_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {α β₀ s₀ : ℝ} {z₀ z'₀ : H} {z : ℝ → H}
    (hs₀ : 0 < s₀) (hα : 1 < α) (hβ₀ : 0 < β₀)
    (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hz : IsFastOGDASol M α (fun s ↦ β₀ * s ^ (α - 2)) s₀ z₀ z'₀ z) :
    (fun s ↦ ‖derivWithin z (Set.Ici s₀) s‖) =O[atTop] (fun s ↦ 1 / s) ∧
      (fun s ↦ ‖M (z s)‖) =O[atTop] (fun s ↦ 1 / s ^ (α - 1)) ∧
      Tendsto z atTop
        (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M)
          (z₀ + (s₀ / (α - 1)) • (z'₀ + (β₀ * s₀ ^ (α - 2)) • M z₀)))) := by
  let β : ℝ → ℝ := fun s ↦ β₀ * s ^ (α - 2)
  have hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀) :=
    contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun s hs ↦ (hs₀.trans_le hs).ne')
  have hβ_pos : ∀ s ≥ s₀, 0 < β s := fun s hs ↦
    mul_pos hβ₀ (Real.rpow_pos_of_pos (hs₀.trans_le hs) _)
  have hβ_eq : ∀ s ≥ s₀, s * derivWithin β (Set.Ici s₀) s = (α - 2) * β s := fun s hs ↦ by
    have hs_pos : 0 < s := hs₀.trans_le hs
    have hd : HasDerivWithinAt β (β₀ * ((α - 2) * s ^ (α - 2 - 1))) (Set.Ici s₀) s :=
      ((Real.hasDerivAt_rpow_const (p := α - 2) (Or.inl hs_pos.ne')).const_mul β₀
        ).hasDerivWithinAt
    rw [hd.derivWithin (uniqueDiffOn_Ici s₀ s hs)]
    dsimp only [β]
    rw [Real.rpow_sub hs_pos, Real.rpow_one]
    field_simp [hs_pos.ne']
  obtain ⟨hv, hm, htend⟩ := fastOGDA_borderline_rates_and_tendsto hs₀ hα hM hcont hne hβ_cd
    hβ_pos hβ_eq hz
  have hm_O : (fun s ↦ 1 / (s * β s)) =O[atTop] (fun s ↦ 1 / s ^ (α - 1)) := by
    refine IsBigO.of_bound β₀⁻¹ ?_
    filter_upwards [eventually_ge_atTop s₀] with s hs
    have hs_pos : 0 < s := hs₀.trans_le hs
    have hr : s * β s = β₀ * s ^ (α - 1) := by
      dsimp only [β]
      rw [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add hs_pos, Real.rpow_one]; ring
    rw [hr, Real.norm_of_nonneg (div_nonneg zero_le_one
        (mul_pos hβ₀ (Real.rpow_pos_of_pos hs_pos _)).le),
      Real.norm_of_nonneg (div_nonneg zero_le_one (Real.rpow_pos_of_pos hs_pos _).le)]
    exact le_of_eq (by field_simp [hβ₀.ne', (Real.rpow_pos_of_pos hs_pos (α - 1)).ne'])
  exact ⟨hv, hm.trans hm_O, htend⟩

/-- Constant-$\beta$, $\alpha = 2$ Fast OGDA specialization (`rem33`): for $s_0 > 0$, $\beta_0 > 0$,
and $\beta \equiv \beta_0$, every solution $z$ of Fast OGDA with $\alpha = 2$ satisfies
$\|\dot{z}(s)\| = \mathcal{O}(1 / s)$, $\|M(z(s))\| = \mathcal{O}(1 / s)$, and
$z(s) \to \pi_{\mathrm{zer}\,M}(z_0 + s_0(\dot{z}_0 + \beta_0 M(z_0)))$ strongly. -/
theorem fastOGDA_const_alpha_two_rates_and_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {β₀ s₀ : ℝ} {z₀ z'₀ : H} {z : ℝ → H}
    (hs₀ : 0 < s₀) (hβ₀ : 0 < β₀)
    (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hz : IsFastOGDASol M 2 (fun _ ↦ β₀) s₀ z₀ z'₀ z) :
    (fun s ↦ ‖derivWithin z (Set.Ici s₀) s‖) =O[atTop] (fun s ↦ 1 / s) ∧
      (fun s ↦ ‖M (z s)‖) =O[atTop] (fun s ↦ 1 / s) ∧
      Tendsto z atTop
        (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M)
          (z₀ + s₀ • (z'₀ + β₀ • M z₀)))) := by
  have hz' : IsFastOGDASol M 2 (fun s ↦ β₀ * s ^ ((2 : ℝ) - 2)) s₀ z₀ z'₀ z := by
    simpa only [sub_self, Real.rpow_zero, mul_one] using hz
  obtain ⟨hv, hm, htend⟩ := fastOGDA_rpow_alpha_sub_two_rates_and_tendsto hs₀ one_lt_two hβ₀
    hM hcont hne hz'
  refine ⟨hv, by simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using hm,
    by simpa only [show (2 : ℝ) - 1 = 1 by norm_num, div_one, sub_self, Real.rpow_zero,
      mul_one] using htend⟩

end SecondOrderRatesAndFastOGDA

/-! ### Section 4: Counterexamples and Infinite-Dimensional Non-Vacuity Witness -/

section CounterexamplesAndWitness

private lemma isAnchoredTikhonovSol_of_hasDerivAt_Ici_sec3
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : ℝ≥0} {M : H → H} {β δ : ℝ → ℝ} {v : H} {s₀ : ℝ} {y₀ : H} {y : ℝ → H}
    (hM_lip : LipschitzWith K M) (hβ_cont : ContinuousOn β (Set.Ici s₀))
    (hδ_cont : ContinuousOn δ (Set.Ici s₀)) (hy0 : y s₀ = y₀)
    (hderiv : ∀ s ≥ s₀, HasDerivAt y (-(β s • M (y s) + δ s • (y s - v))) s) :
    IsAnchoredTikhonovSol M β δ v s₀ y₀ y := by
  have hy_cont : ContinuousOn y (Set.Ici s₀) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn (fun s ↦ -(β s • M (y s) + δ s • (y s - v))) (Set.Ici s₀) :=
    ((hβ_cont.smul (hM_lip.continuous.comp_continuousOn hy_cont)).add
      (hδ_cont.smul (hy_cont.sub continuousOn_const))).neg
  have hy_ac : ∀ S ≥ s₀, AbsolutelyContinuousOnInterval y s₀ S := fun S hS ↦ by
    refine (MonotoneEquation.absolutelyContinuousOnInterval_iff_exists_integral_eq hS).mpr
      ⟨_, (hF_cont.mono (by rw [uIcc_of_le hS]; exact Icc_subset_Ici_self)).intervalIntegrable,
        fun s hs ↦ ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (by rw [uIcc_of_le hs.1]; exact hy_cont.mono Icc_subset_Ici_self)
      (fun u hu ↦ (hderiv u (by rw [min_eq_left hs.1] at hu; exact hu.1.le)).hasDerivWithinAt)
      ((hF_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Ici_self)).intervalIntegrable)
    rw [hftc, add_sub_cancel]
  refine ⟨hy0, hy_ac, fun S hS ↦ hM_lip.comp_absolutelyContinuousOnInterval (hy_ac S hS), ?_⟩
  rw [← restrict_Ioi_eq_restrict_Ici, ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun s (hs : s₀ < s) ↦ by rw [(hderiv s hs.le).deriv]; abel

/-- **Counterexample to the printed $s^\alpha$ denominators in `thm:second-order` Part (i)**:
on `EuclideanSpace ℝ (Fin 2)` with $M = \mathrm{planarRot}$, $s_0 = 1$, $\alpha = 2$,
$\beta(s) = s$, $z_0 = (1, 0)$, and $\dot{z}_0 = (-1, -1)$, all hypotheses of Part (i) hold with
$\alpha - 2 = 0 < 1 = \beta_i = \beta_s$, yet the explicit solution
$z(s) = (s^{-1}\cos((s^2 - 1)/2), -s^{-1}\sin((s^2 - 1)/2))$ satisfies
$\|\dot{z}(s)\| \ge 1$ and $\|M(z(s))\| = 1 / s$ for all $s \ge 1$, refuting both printed bounds
$\|\dot{z}(s)\| = \mathcal{O}(\beta(s) / s^\alpha)$ and
$\|M(z(s))\| = \mathcal{O}(1 / s^\alpha)$. -/
theorem secondOrderDamped_supercritical_rate_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let z₀ : H := WithLp.toLp 2 ![1, 0]
    let z'₀ : H := WithLp.toLp 2 ![-1, -1]
    let z : ℝ → H := fun s ↦
      WithLp.toLp 2 ![s⁻¹ * Real.cos ((s ^ 2 - 1) / 2),
        -(s⁻¹ * Real.sin ((s ^ 2 - 1) / 2))]
    IsMonotoneOperator planarRot ∧
      Continuous planarRot ∧
      (MonotoneEquation.zeroSet planarRot).Nonempty ∧
      ContDiffOn ℝ 1 (id : ℝ → ℝ) (Set.Ici 1) ∧
      (∀ s ≥ (1 : ℝ), 0 < id s) ∧
      betaInfIndex 1 id = ((1 : ℝ) : EReal) ∧
      betaSupIndex 1 id = ((1 : ℝ) : EReal) ∧
      (((2 - 2 : ℝ) : EReal) < betaInfIndex 1 id) ∧
      IsSecondOrderDampedSol planarRot 2 id 1 z₀ z'₀ z ∧
      ¬ ((fun s ↦ ‖derivWithin z (Set.Ici 1) s‖) =O[atTop] (fun s ↦ id s / s ^ (2 : ℝ))) ∧
      ¬ ((fun s ↦ ‖planarRot (z s)‖) =O[atTop] (fun s ↦ 1 / s ^ (2 : ℝ))) := by
  intro H z₀ z'₀ z
  let e₀ : H := WithLp.toLp 2 ![1, 0]
  let e₁ : H := WithLp.toLp 2 ![0, 1]
  have hidx_pt : ∀ s ≥ (1 : ℝ), s * derivWithin id (Set.Ici 1) s / id s = 1 := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hd : derivWithin id (Set.Ici 1) s = 1 :=
      (hasDerivAt_id s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 s hs)
    rw [hd, id_eq, mul_one, div_self hs_pos.ne']
  obtain ⟨hinf_raw, hsup_raw⟩ := sInf_eq_coe_and_sSup_eq_coe_Ici_iff.mpr hidx_pt
  have hinf : betaInfIndex 1 id = ((1 : ℝ) : EReal) := by
    simpa only [betaInfIndex_def] using hinf_raw
  have hsup : betaSupIndex 1 id = ((1 : ℝ) : EReal) := by
    simpa only [betaSupIndex_def] using hsup_raw
  have hlt : ((2 - 2 : ℝ) : EReal) < betaInfIndex 1 id := by
    rw [hinf, EReal.coe_lt_coe_iff]; norm_num
  have hz_basis : z = fun s ↦
      (s⁻¹ * Real.cos ((s ^ 2 - 1) / 2)) • e₀ +
        (-(s⁻¹ * Real.sin ((s ^ 2 - 1) / 2))) • e₁ := by
    funext s; ext i
    fin_cases i <;> simp [H, z, e₀, e₁]
  have hz_deriv : ∀ s ≥ (1 : ℝ),
      HasDerivAt z (-(id s • planarRot (z s) + ((2 - 1 : ℝ) / s) • (z s - 0))) s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hd_θ : HasDerivAt (fun u : ℝ ↦ (u ^ 2 - 1) / 2) s s := by
      convert (((hasDerivAt_pow 2 s).sub_const 1).div_const 2) using 1; ring
    have hd_inv : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-s⁻¹ ^ 2) s := by
      simpa [inv_pow] using hasDerivAt_inv hs_pos.ne'
    have hd_c₀ := hd_inv.mul ((Real.hasDerivAt_cos _).comp s hd_θ)
    have hd_c₁ := (hd_inv.mul ((Real.hasDerivAt_sin _).comp s hd_θ)).neg
    have hd_z : HasDerivAt z
        ((-s⁻¹ ^ 2 * Real.cos ((s ^ 2 - 1) / 2) +
            s⁻¹ * (-Real.sin ((s ^ 2 - 1) / 2) * s)) • e₀ +
          -(-s⁻¹ ^ 2 * Real.sin ((s ^ 2 - 1) / 2) +
            s⁻¹ * (Real.cos ((s ^ 2 - 1) / 2) * s)) • e₁) s := by
      rw [hz_basis]; exact (hd_c₀.smul_const e₀).add (hd_c₁.smul_const e₁)
    refine hd_z.congr_deriv ?_
    ext i
    fin_cases i
    · simp [H, z, e₀, e₁, planarRot_apply]
      norm_num
      field_simp [hs_pos.ne']
    · simp [H, z, e₀, e₁, planarRot_apply]
      field_simp [hs_pos.ne']; ring
  have hδ_cont : ContinuousOn (fun s : ℝ ↦ (2 - 1 : ℝ) / s) (Set.Ici 1) :=
    continuousOn_const.div continuousOn_id fun s hs ↦ (lt_of_lt_of_le zero_lt_one hs).ne'
  have hz_anch : IsAnchoredTikhonovSol planarRot id (fun s ↦ (2 - 1 : ℝ) / s) 0 1 z₀ z :=
    isAnchoredTikhonovSol_of_hasDerivAt_Ici_sec3 lipschitzWith_planarRot continuousOn_id
      hδ_cont (by ext i; fin_cases i <;> simp [z, z₀]) hz_deriv
  have hv0 : z₀ + ((1 : ℝ) / (2 - 1)) • (z'₀ + id (1 : ℝ) • planarRot z₀) = 0 := by
    ext i
    fin_cases i
    · simp [H, z₀, z'₀, planarRot_apply, PiLp.add_apply, PiLp.smul_apply]
      norm_num
    · simp [H, z₀, z'₀, planarRot_apply, PiLp.add_apply, PiLp.smul_apply]
  have hz_sol : IsSecondOrderDampedSol planarRot 2 id 1 z₀ z'₀ z :=
    (isSecondOrderDampedSol_iff_isAnchoredTikhonovSol zero_lt_one one_lt_two contDiffOn_id).mpr
      (by simpa only [hv0] using hz_anch)
  have hnorm_z : ∀ s ≥ (1 : ℝ), ‖z s‖ = s⁻¹ := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hsq : ‖z s‖ ^ 2 = (s⁻¹) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, z, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, neg_sq]
      nlinarith [Real.cos_sq_add_sin_sq ((s ^ 2 - 1) / 2)]
    nlinarith [norm_nonneg (z s), inv_pos.mpr hs_pos]
  have hvel_ge_one : ∀ s ≥ (1 : ℝ), 1 ≤ ‖derivWithin z (Set.Ici 1) s‖ := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    rw [hz_anch.derivWithin_Ici continuousOn_id hδ_cont hs, sub_zero, norm_neg]
    have horth : ⟪id s • planarRot (z s), ((2 - 1 : ℝ) / s) • z s⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, inner_planarRot_self, mul_zero, mul_zero]
    have hpyth : ‖id s • planarRot (z s) + ((2 - 1 : ℝ) / s) • z s‖ ^ 2 =
        ‖id s • planarRot (z s)‖ ^ 2 + ‖((2 - 1 : ℝ) / s) • z s‖ ^ 2 := by
      rw [norm_add_sq_real, horth]; ring
    have h1_norm : ‖id s • planarRot (z s)‖ = 1 := by
      rw [norm_smul, norm_planarRot, hnorm_z s hs, id_eq, Real.norm_of_nonneg hs_pos.le,
        mul_inv_cancel₀ hs_pos.ne']
    have hge_sq : 1 ≤ ‖id s • planarRot (z s) + ((2 - 1 : ℝ) / s) • z s‖ ^ 2 := by
      rw [hpyth, h1_norm]; nlinarith [sq_nonneg ‖((2 - 1 : ℝ) / s) • z s‖]
    nlinarith [norm_nonneg (id s • planarRot (z s) + ((2 - 1 : ℝ) / s) • z s)]
  have hnot_vel : ¬ ((fun s ↦ ‖derivWithin z (Set.Ici 1) s‖) =O[atTop]
      (fun s ↦ id s / s ^ (2 : ℝ))) := by
    intro hO
    have hlim0 : Tendsto (fun s : ℝ ↦ id s / s ^ (2 : ℝ)) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
      rw [id_eq, Real.rpow_two, sq]; field_simp [hs_pos.ne']
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto (hO.trans_tendsto hlim0)
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs using hvel_ge_one s hs)
    linarith
  have hnot_op : ¬ ((fun s ↦ ‖planarRot (z s)‖) =O[atTop] (fun s ↦ 1 / s ^ (2 : ℝ))) := by
    intro hO
    obtain ⟨C, hC⟩ := isBigO_iff.mp hO
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp hC
    let s : ℝ := max (max 1 S₀) (C + 1)
    have hs1 : (1 : ℝ) ≤ s := (le_max_left 1 S₀).trans (le_max_left _ _)
    have hsS₀ : S₀ ≤ s := (le_max_right 1 S₀).trans (le_max_left _ _)
    have hsC : C + 1 ≤ s := le_max_right _ _
    have hs_pos : 0 < s := by linarith
    have hbd := hS₀ s hsS₀
    rw [norm_planarRot, hnorm_z s hs1, Real.rpow_two, Real.norm_of_nonneg (inv_pos.mpr hs_pos).le,
      Real.norm_of_nonneg (div_nonneg zero_le_one (sq_nonneg s))] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd (sq_pos_of_pos hs_pos).le
    have hlhs : s ^ 2 * s⁻¹ = s := by field_simp [hs_pos.ne']
    have hrhs : s ^ 2 * (C * (1 / s ^ 2)) = C := by field_simp [hs_pos.ne']
    rw [hlhs, hrhs] at hmul
    linarith
  exact ⟨isMonotoneOperator_planarRot, lipschitzWith_planarRot.continuous,
    ⟨0, by simp [MonotoneEquation.mem_zeroSet_iff, planarRot_apply]⟩,
    contDiffOn_id, fun s hs ↦ lt_of_lt_of_le zero_lt_one hs, hinf, hsup, hlt,
    hz_sol, hnot_vel, hnot_op⟩

/-- **Counterexample to the unconditional Part (iii) convergence statement in `thm:second-order`**:
on $\mathbb{R}$ with $M = \mathrm{id}$, $s_0 = 2$, $\alpha = 2$, and positive $C^1$ weight
$\beta(s) = \frac{(s - 1) e^{-s}}{s(1 + e^{-s})}$, the trajectory $z(s) = 1 + e^{-s}$ satisfies
`IsSecondOrderDampedSol` with anchor $v = 1$, yet $\pi_{\mathrm{zer}\,M}(1) = 0$ while
$z(s) \to 1 \ne 0$ as $s \to +\infty$. -/
theorem secondOrderDamped_unconditional_conv_counterexample :
    let β : ℝ → ℝ := fun s ↦ ((s - 1) * Real.exp (-s)) / (s * (1 + Real.exp (-s)))
    let z : ℝ → ℝ := fun s ↦ 1 + Real.exp (-s)
    let z₀ : ℝ := z 2
    let z'₀ : ℝ := -Real.exp (-2)
    IsMonotoneOperator (id : ℝ → ℝ) ∧
      Continuous (id : ℝ → ℝ) ∧
      (MonotoneEquation.zeroSet (id : ℝ → ℝ)).Nonempty ∧
      ContDiffOn ℝ 1 β (Set.Ici 2) ∧
      (∀ s ≥ (2 : ℝ), 0 < β s) ∧
      IsSecondOrderDampedSol (id : ℝ → ℝ) 2 β 2 z₀ z'₀ z ∧
      z₀ + ((2 : ℝ) / (2 - 1)) • (z'₀ + β 2 • id z₀) = 1 ∧
      Metric.nearestPointProj (MonotoneEquation.zeroSet (id : ℝ → ℝ)) 1 = 0 ∧
      Tendsto z atTop (𝓝 1) ∧
      ¬ Tendsto z atTop
        (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet (id : ℝ → ℝ))
          (z₀ + ((2 : ℝ) / (2 - 1)) • (z'₀ + β 2 • id z₀)))) := by
  intro β z z₀ z'₀
  have hM : IsMonotoneOperator (id : ℝ → ℝ) := isMonotoneOperator_iff.mpr fun x y ↦ by
    simp only [id_eq, RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg (x - y)]
  have hlip : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id
  have hzero_eq : MonotoneEquation.zeroSet (id : ℝ → ℝ) = {0} := by
    ext x; simp [MonotoneEquation.mem_zeroSet_iff]
  have hne : (MonotoneEquation.zeroSet (id : ℝ → ℝ)).Nonempty :=
    ⟨0, by simp [MonotoneEquation.mem_zeroSet_iff]⟩
  have hproj0 : Metric.nearestPointProj (MonotoneEquation.zeroSet (id : ℝ → ℝ)) 1 = 0 := by
    have hmem :
        Metric.nearestPointProj (MonotoneEquation.zeroSet (id : ℝ → ℝ)) 1 ∈ ({0} : Set ℝ) := by
      simpa only [hzero_eq] using nearestPointProj_zeroSet_mem hM continuous_id hne 1
    exact Set.mem_singleton_iff.mp hmem
  have hden_pos : ∀ s ≥ (2 : ℝ), 0 < s * (1 + Real.exp (-s)) := fun s hs ↦
    mul_pos (by linarith) (add_pos zero_lt_one (Real.exp_pos _))
  have hβ_cd : ContDiffOn ℝ 1 β (Set.Ici 2) :=
    ((contDiffOn_id.sub contDiffOn_const).mul contDiffOn_id.neg.exp).div
      (contDiffOn_id.mul (contDiffOn_const.add contDiffOn_id.neg.exp))
      fun s hs ↦ (hden_pos s hs).ne'
  have hβ_pos : ∀ s ≥ (2 : ℝ), 0 < β s := fun s hs ↦
    div_pos (mul_pos (by linarith) (Real.exp_pos _)) (hden_pos s hs)
  have hz_deriv : ∀ s ≥ (2 : ℝ),
      HasDerivAt z (-(β s • id (z s) + ((2 - 1 : ℝ) / s) • (z s - 1))) s := fun s hs ↦ by
    have hs_pos : 0 < s := by linarith
    have he_pos : 0 < 1 + Real.exp (-s) := add_pos zero_lt_one (Real.exp_pos _)
    have hd : HasDerivAt z (-Real.exp (-s)) s := by
      have hd1 := (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s).neg.exp
      exact hd1.congr_deriv (by simp)
    refine hd.congr_deriv ?_
    dsimp only [β, z, id_eq]
    rw [smul_eq_mul, smul_eq_mul]
    field_simp [hs_pos.ne', he_pos.ne']
    ring
  have hδ_cont : ContinuousOn (fun s : ℝ ↦ (2 - 1 : ℝ) / s) (Set.Ici 2) :=
    continuousOn_const.div continuousOn_id fun s hs ↦
      (by linarith [Set.mem_Ici.mp hs] : (0 : ℝ) < s).ne'
  have hz_anch : IsAnchoredTikhonovSol (id : ℝ → ℝ) β (fun s ↦ (2 - 1 : ℝ) / s) 1 2 z₀ z :=
    isAnchoredTikhonovSol_of_hasDerivAt_Ici_sec3 hlip hβ_cd.continuousOn hδ_cont rfl hz_deriv
  have hv_eq : z₀ + ((2 : ℝ) / (2 - 1)) • (z'₀ + β 2 • id z₀) = 1 := by
    dsimp only [z₀, z'₀, z, id_eq]
    have hpos1 : (0 : ℝ) < 1 + Real.exp (-2) := by positivity
    have hβ2 : β 2 * (1 + Real.exp (-2)) = Real.exp (-2) / 2 := by
      dsimp only [β]
      field_simp [hpos1.ne']
      ring
    simp only [smul_eq_mul, hβ2]
    ring
  have hz_sol : IsSecondOrderDampedSol (id : ℝ → ℝ) 2 β 2 z₀ z'₀ z :=
    (isSecondOrderDampedSol_iff_isAnchoredTikhonovSol zero_lt_two one_lt_two hβ_cd).mpr
      (by simpa only [hv_eq] using hz_anch)
  have hz_lim : Tendsto z atTop (𝓝 1) := by
    have h0 : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have hnot_lim : ¬ Tendsto z atTop
      (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet (id : ℝ → ℝ))
        (z₀ + ((2 : ℝ) / (2 - 1)) • (z'₀ + β 2 • id z₀)))) := by
    rw [hv_eq, hproj0]
    intro h0
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hz_lim h0
    norm_num at h10
  exact ⟨hM, continuous_id, hne, hβ_cd, hβ_pos, hz_sol, hv_eq, hproj0, hz_lim, hnot_lim⟩

/-- Non-vacuity witness on the infinite-dimensional real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`:
with shifted $2\times 2$ block rotation `M = skewShiftedLp a` ($a \ne 0$), initial position
$z_0 = 0 \ne a$, initial velocity $\dot{z}_0 = a$, $s_0 = 1$, and $\alpha = 2$, both
supercritical `secondOrderDamped_rates_and_tendsto_of_betaIndex` ($\beta(s) = s$) and borderline
`fastOGDA_const_alpha_two_rates_and_tendsto` ($\beta \equiv 1$) apply jointly and produce global
solutions converging strongly to $a$. -/
theorem secondOrderDamped_lp_nat_two_nonvacuity_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (a : lp (fun _ : ℕ ↦ ℝ) 2) (z₁ z₂ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2),
        a ≠ 0 ∧
        IsSecondOrderDampedSol (skewShiftedLp a) 2 id 1 0 a z₁ ∧
        (fun s ↦ ‖derivWithin z₁ (Set.Ici 1) s‖) =O[atTop] (fun s ↦ id s / s ^ (2 - 1 : ℝ)) ∧
        (fun s ↦ ‖skewShiftedLp a (z₁ s)‖) =O[atTop] (fun s ↦ 1 / s ^ (2 - 1 : ℝ)) ∧
        Tendsto z₁ atTop (𝓝 a) ∧
        IsFastOGDASol (skewShiftedLp a) 2 (fun _ ↦ 1) 1 0 a z₂ ∧
        (fun s ↦ ‖derivWithin z₂ (Set.Ici 1) s‖) =O[atTop] (fun s ↦ 1 / s) ∧
        (fun s ↦ ‖skewShiftedLp a (z₂ s)‖) =O[atTop] (fun s ↦ 1 / s) ∧
        Tendsto z₂ atTop (𝓝 a) := by
  refine ⟨MonotoneEquation.not_finiteDimensional_lp_nat_two, ?_⟩
  let a : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    have hcoord : (a : ℕ → ℝ) 0 = 1 := by simp [a, lp.single_apply]
    have hcoord0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 = 0 := rfl
    rw [h0] at hcoord; linarith
  have hM := isMonotoneOperator_skewShiftedLp a
  have hlip := lipschitzWith_skewShiftedLp a
  have hcont : Continuous (skewShiftedLp a) := hlip.continuous
  have hzero_set := zeroSet_skewShiftedLp a
  have hne : (MonotoneEquation.zeroSet (skewShiftedLp a)).Nonempty :=
    ⟨a, hzero_set ▸ Set.mem_singleton a⟩
  have hproj : ∀ v : lp (fun _ : ℕ ↦ ℝ) 2,
      Metric.nearestPointProj (MonotoneEquation.zeroSet (skewShiftedLp a)) v = a := fun v ↦ by
    have hmem :
        Metric.nearestPointProj (MonotoneEquation.zeroSet (skewShiftedLp a)) v ∈
          ({a} : Set _) := by
      simpa only [hzero_set] using nearestPointProj_zeroSet_mem hM hcont hne v
    exact Set.mem_singleton_iff.mp hmem
  obtain ⟨z₁, hz₁, -⟩ := existsUnique_isSecondOrderDampedSol_of_lipschitzWith
    zero_lt_one one_lt_two hlip (contDiffOn_id (s := Set.Ici (1 : ℝ))) (0 : lp _ 2) a
  have hidx_pt : ∀ s ≥ (1 : ℝ), s * derivWithin id (Set.Ici 1) s / id s = 1 := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hd : derivWithin id (Set.Ici 1) s = 1 :=
      (hasDerivAt_id s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 s hs)
    rw [hd, id_eq, mul_one, div_self hs_pos.ne']
  obtain ⟨hinf_raw, _⟩ := sInf_eq_coe_and_sSup_eq_coe_Ici_iff.mpr hidx_pt
  have hbi_lt : ((2 - 2 : ℝ) : EReal) < betaInfIndex 1 id := by
    have hinf : betaInfIndex 1 id = ((1 : ℝ) : EReal) := by
      simpa only [betaInfIndex_def] using hinf_raw
    rw [hinf, EReal.coe_lt_coe_iff]; norm_num
  obtain ⟨h1_rates, _, hz₁_tend⟩ := secondOrderDamped_rates_and_tendsto_of_betaIndex zero_lt_one
    one_lt_two hM hcont hne contDiffOn_id (fun s hs ↦ lt_of_lt_of_le zero_lt_one hs) hz₁
    (Or.inl hbi_lt)
  obtain ⟨hz₁_vel, hz₁_op⟩ := h1_rates hbi_lt
  obtain ⟨z₂, hz₂_so, -⟩ := existsUnique_isSecondOrderDampedSol_of_lipschitzWith
    zero_lt_one one_lt_two hlip (contDiffOn_const (c := (1 : ℝ))) (0 : lp _ 2) a
  have hconst_eq : ∀ s ≥ (1 : ℝ), s * derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici 1) s =
      ((2 : ℝ) - 2) * 1 := fun s hs ↦ by
    have hd : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (Set.Ici 1) s :=
      (hasDerivAt_const s (1 : ℝ)).hasDerivWithinAt
    rw [hd.derivWithin (uniqueDiffOn_Ici 1 s hs), mul_zero, sub_self, zero_mul]
  have hz₂_ogda : IsFastOGDASol (skewShiftedLp a) 2 (fun _ ↦ 1) 1 0 a z₂ :=
    (isFastOGDASol_iff_isSecondOrderDampedSol_of_mul_derivWithin_eq zero_lt_one hconst_eq).mpr
      hz₂_so
  obtain ⟨hz₂_vel, hz₂_op, hz₂_tend⟩ := fastOGDA_const_alpha_two_rates_and_tendsto zero_lt_one
    zero_lt_one hM hcont hne hz₂_ogda
  exact ⟨a, z₁, z₂, ha_ne, hz₁, hz₁_vel, hz₁_op, by simpa only [hproj _] using hz₁_tend,
    hz₂_ogda, hz₂_vel, hz₂_op, by simpa only [hproj _] using hz₂_tend⟩

end CounterexamplesAndWitness

end Papers.arxiv_2406_00852
