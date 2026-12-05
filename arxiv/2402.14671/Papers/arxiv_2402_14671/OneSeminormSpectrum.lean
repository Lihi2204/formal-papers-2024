module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, L. Oger, J.R. Partington,
   "Linear isometries of Hol(D)", arXiv:2402.14671, https://arxiv.org/abs/2402.14671, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Papers.arxiv_2402_14671.OneSeminorm

import PaperLib.Dynamics.Complex.BlaschkeProduct
import PaperLib.Dynamics.Ergodic.UniqueErgodicity
import PaperLib.Topology.Instances.AddCircle
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Spectra of Single-Seminorm Linear Isometries of $\mathrm{Hol}(\mathbb{D})$

Formalization of Section 5.2 of Chalendar--Oger--Partington, *Linear isometries of
$\mathrm{Hol}(\mathbb{D})$* (`arXiv:2402.14671`, `main.tex`,
lines 910--946), determining the point spectrum and spectrum of the single-seminorm isometric
weighted composition operators `blaschkeWeightedCompOp hr0 u hAr β`:

1. **Case 1 ($A = 0$)**: `blaschkeWeightedCompOp_eq_rotIsoOp` reduces
   `blaschkeWeightedCompOp hr0 u hAr β` directly to `rotIsoOp u β`.
2. **Case 2 ($A \ne 0$), empty point spectrum**:
   `pointSpectrum_blaschkeWeightedCompOp_eq_empty` establishes `pointSpectrum W = ∅` via
   seminorm preservation on $\overline{B}(0, r)$ (forcing $|\mu| = 1$) and exterior expansion
   `Complex.one_lt_norm_blaschkeProduct` on $\lVert z \rVert = (r + 1)/2$.
3. **Case 2 ($A \ne 0$), periodic $\beta$**: `blaschkeIterateProd`, `blaschkeIterateProdHol`,
   `blaschkeWeightedCompOp_pow_of_pow_eq_one`, and
   `spectrum_blaschkeWeightedCompOp_of_isPeriodicRotation` prove
   $\sigma(W) = \{\mu \in \mathbb{C} \mid \mu^N \in m_N(\mathbb{D})\}$ for
   $N = \mathrm{orderOf}\,\beta \ge 1$.
4. **Case 2 ($A \ne 0$), aperiodic $\beta$**:
   - `pow_mul_blaschkeProduct_zero_mem_spectrum`: $\{\beta^n B_{u,A}(0) \mid n \in \mathbb{N}\}
     \subseteq \sigma(W)$.
   - `dense_pow_mul_blaschkeProduct_zero_sphere`: density in
     `Metric.sphere 0 ‖blaschkeProduct u A 0‖` (collapsing to `{0}` when `0 ∈ A`).
   - `circleAverage_log_norm_blaschkeDilated`, `exp_circleAverage_log_norm_blaschkeDilated`,
     and `tendsto_exp_circleAverage_log_norm_blaschkeDilated`: Jensen's radial integral on
     $r < R < 1$ equals $|A| \log(R / r)$, with exponential limit $r^{-|A|}$ as $R \to 1^-$.
   - `spectrum_blaschkeWeightedCompOp_subset_ball`: $\sigma(W) \subseteq B(0, r^{-|A|})$ via
     Kronecker--Weyl unique ergodicity (`AddCircle.tendstoUniformly_cesaro_add_left`), maximum
     modulus, and Neumann resolvents.
5. **Concrete witnesses**: non-vacuity and sharpness for boundary zero $A = \{1/2\}$ ($r = 1/2$),
   periodic $N = 1$ ($A = \{0\}, \beta = 1$), and aperiodic $0 \in A$.

## Main declarations

- `Papers.arxiv_2402_14671.blaschkeWeightedCompOp_eq_rotIsoOp`
- `Papers.arxiv_2402_14671.pointSpectrum_blaschkeWeightedCompOp_eq_empty`
- `Papers.arxiv_2402_14671.blaschkeIterateProd`,
  `Papers.arxiv_2402_14671.blaschkeIterateProdHol`,
  `Papers.arxiv_2402_14671.blaschkeWeightedCompOp_pow_of_pow_eq_one`,
  `Papers.arxiv_2402_14671.spectrum_blaschkeWeightedCompOp_of_isPeriodicRotation`
- `Papers.arxiv_2402_14671.pow_mul_blaschkeProduct_zero_mem_spectrum`,
  `Papers.arxiv_2402_14671.dense_pow_mul_blaschkeProduct_zero_sphere`,
  `Papers.arxiv_2402_14671.circleAverage_log_norm_blaschkeDilated`,
  `Papers.arxiv_2402_14671.exp_circleAverage_log_norm_blaschkeDilated`,
  `Papers.arxiv_2402_14671.tendsto_exp_circleAverage_log_norm_blaschkeDilated`,
  `Papers.arxiv_2402_14671.spectrum_blaschkeWeightedCompOp_subset_ball`
- `Papers.arxiv_2402_14671.oneSeminormSpectrum_aperiodic_half_witness`,
  `Papers.arxiv_2402_14671.oneSeminormSpectrum_periodic_one_witness`,
  `Papers.arxiv_2402_14671.oneSeminormSpectrum_aperiodic_zero_witness`

## Source correspondence

- `main.tex` (`arXiv:2402.14671`, Section 5.2, lines 910--946):
  - Case 1 ($A = 0$, line 916): `blaschkeWeightedCompOp_eq_rotIsoOp`.
  - Case 2 ($A \ne 0$, line 918): `pointSpectrum_blaschkeWeightedCompOp_eq_empty`.
  - Case 2 periodic (lines 922--926): `blaschkeIterateProd`, `blaschkeIterateProdHol`,
    `blaschkeWeightedCompOp_pow_of_pow_eq_one`,
    `spectrum_blaschkeWeightedCompOp_of_isPeriodicRotation`.
  - Case 2 aperiodic (lines 928--945): `pow_mul_blaschkeProduct_zero_mem_spectrum`,
    `dense_pow_mul_blaschkeProduct_zero_sphere`, `circleAverage_log_norm_blaschkeDilated`,
    `exp_circleAverage_log_norm_blaschkeDilated`,
    `tendsto_exp_circleAverage_log_norm_blaschkeDilated`,
    `spectrum_blaschkeWeightedCompOp_subset_ball`.

## Formalization Notes

- In `main.tex` line 922, the periodic subcase states "$N \in \mathbb{N}$, $N \ge 2$",
  omitting the $N = 1$ periodic rotation $\beta = 1$. The minimal period
  $N = \mathrm{orderOf}\,\beta \ge 1$ and $\sigma(W) = \{\mu \in \mathbb{C} \mid \mu^N \in
  m_N(\mathbb{D})\}$ hold for all $N \ge 1$ (including $N = 1$, where $m_1(z) = B(z / r)$).
- In `main.tex` lines 931--935, the aperiodic Jensen calculation writes $m(z) = B(z / r)$ and
  states that "$m$ is well defined in $\overline{\mathbb{D}}$" so that $M_1 = M$. However, if
  $B$ has a zero $a \in A$ with $\lVert a \rVert = r$ (e.g. $r = 1/2$, $A = \{1/2\}$), the
  denominator $1 - \overline{a} (z / r)$ vanishes at $z = r / \overline{a} = 1 \in
  \partial\mathbb{D}$, giving a pole on $\partial\mathbb{D}$. Evaluating Jensen's formula on
  every subcircle $\lVert z \rVert = R \in (r, 1)$ avoids $\partial\mathbb{D}$ and yields
  $M_R = (R / r)^{|A|}$ with $\lim_{R \to 1^-} M_R = r^{-|A|}$.
-/

public section

namespace Papers.arxiv_2402_14671

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate

/-! ### 1. Case 1 (`A = 0`): reduction to `rotIsoOp` -/

/-- **Case 1 of Section 5.2**: when `A = 0`, `blaschkeWeightedCompOp hr0 u hAr β` equals the
rotation isometry `rotIsoOp u β`. -/
theorem blaschkeWeightedCompOp_eq_rotIsoOp {r : ℝ} (hr0 : 0 < r) (u : Circle)
    (hAr : ∀ a ∈ (0 : Multiset ℂ), ‖a‖ ≤ r) (β : Circle) :
    blaschkeWeightedCompOp hr0 u hAr β = rotIsoOp u β :=
  blaschkeWeightedCompOp_zero_multiset hr0 u hAr β

/-! ### 2. Case 2 (`A ≠ 0`): empty point spectrum -/

private lemma exists_mem_sphere_norm_eq_discSeminorm_os {r s : ℝ} (hs : 0 < s) (hsr : s < r)
    (f : HolOpenDisk r) :
    ∃ z₀ ∈ sphere (0 : ℂ) s, ‖extendDisc f z₀‖ = discSeminorm hs.le hsr f := by
  have hne : (sphere (0 : ℂ) s).Nonempty := ⟨(s : ℂ), by simp [abs_of_pos hs]⟩
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖extendDisc f z‖) (sphere (0 : ℂ) s) :=
    continuous_norm.comp_continuousOn <| (differentiableOn_extendDisc f).continuousOn.mono
      (sphere_subset_closedBall.trans (closedBall_subset_ball hsr))
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_sphere (0 : ℂ) s).exists_isMaxOn hne hcont
  refine ⟨z₀, hz₀, le_antisymm (norm_apply_le_discSeminorm hs.le hsr f
    (sphere_subset_closedBall hz₀)) ?_⟩
  rw [discSeminorm_le_iff hs.le hsr]
  intro z hz
  have hcl : DiffContOnCl ℂ (extendDisc f) (ball (0 : ℂ) s) :=
    ((differentiableOn_extendDisc f).mono
      (by rw [closure_ball 0 hs.ne']; exact closedBall_subset_ball hsr)).diffContOnCl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl (fun ξ hξ ↦ ?_)
    (by rw [closure_ball 0 hs.ne']; exact hz)
  rw [frontier_ball 0 hs.ne'] at hξ
  exact hmax hξ

private lemma discSeminorm_pos_of_ne_zero {r s : ℝ} (hs : 0 < s) (hsr : s < r)
    {f : HolOpenDisk r} (hf : f ≠ 0) : 0 < discSeminorm hs.le hsr f := by
  by_contra hle
  push Not at hle
  have hzero : discSeminorm hs.le hsr f = 0 := le_antisymm hle (apply_nonneg _ _)
  have hev : extendDisc f =ᶠ[𝓝 (0 : ℂ)] extendDisc (0 : HolOpenDisk r) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hs)] with z hz
    have hnorm : ‖extendDisc f z‖ ≤ 0 :=
      hzero ▸ norm_apply_le_discSeminorm hs.le hsr f (ball_subset_closedBall hz)
    rw [extendDisc_zero, norm_le_zero_iff.mp hnorm]
  exact hf (eq_of_eventuallyEq_ball (mem_ball_self (hs.trans hsr)) hev)

private lemma circle_mul_mem_ball {β : Circle} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (β : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
  exact mem_ball_zero_iff.mp hz

private lemma circle_pow_mul_mem_ball (β : Circle) (j : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (β : ℂ) ^ j * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
  exact mem_ball_zero_iff.mp hz

private lemma circle_pow_mul_mem_closedBall (β : Circle) (j : ℕ) {z : ℂ} {R : ℝ}
    (hz : z ∈ closedBall (0 : ℂ) R) : (β : ℂ) ^ j * z ∈ closedBall (0 : ℂ) R := by
  rw [mem_closedBall_zero_iff, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
  exact mem_closedBall_zero_iff.mp hz

/-- **Case 2 of Section 5.2 — empty point spectrum**: whenever `0 < r < 1`,
`Complex.IsUnitDiscBlaschkeZeros A`, `∀ a ∈ A, ‖a‖ ≤ r`, and `A ≠ 0`, the operator
`blaschkeWeightedCompOp hr0 u hAr β` has empty point spectrum. -/
theorem pointSpectrum_blaschkeWeightedCompOp_eq_empty {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (u : Circle) {A : Multiset ℂ} (hA : Complex.IsUnitDiscBlaschkeZeros A)
    (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (hAne : A ≠ 0) (β : Circle) :
    pointSpectrum (blaschkeWeightedCompOp hr0 u hAr β) = ∅ := by
  ext μ
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨f, hf0, hTf⟩
  let W := blaschkeWeightedCompOp hr0 u hAr β
  have hr_pos_sn : 0 < discSeminorm hr0.le hr1 f := discSeminorm_pos_of_ne_zero hr0 hr1 hf0
  have hnorm_eq : discSeminorm hr0.le hr1 f = ‖μ‖ * discSeminorm hr0.le hr1 f := by
    calc discSeminorm hr0.le hr1 f
        = discSeminorm hr0.le hr1 (W f) :=
          (preserves_one_discSeminorm_of_blaschke_weightedComp hr0 hr1 u hA hAr β f).symm
      _ = discSeminorm hr0.le hr1 (μ • f) := by rw [hTf]
      _ = ‖μ‖ * discSeminorm hr0.le hr1 f := map_smul_eq_mul _ μ f
  have hμ_norm : ‖μ‖ = 1 := mul_right_cancel₀ hr_pos_sn.ne' (by linarith [hnorm_eq])
  let s : ℝ := (r + 1) / 2
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hrs : r < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  have hs_pos_sn : 0 < discSeminorm hs0.le hs1 f := discSeminorm_pos_of_ne_zero hs0 hs1 hf0
  obtain ⟨w₀, hw₀_sph, hw₀_max⟩ := exists_mem_sphere_norm_eq_discSeminorm_os hs0 hs1 f
  let z₀ : ℂ := ((β⁻¹ : Circle) : ℂ) * w₀
  have hz₀_sph : z₀ ∈ sphere (0 : ℂ) s := by
    rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, one_mul]
    exact mem_sphere_zero_iff_norm.mp hw₀_sph
  have hz₀_cb : z₀ ∈ closedBall (0 : ℂ) s := sphere_subset_closedBall hz₀_sph
  have hz₀_b1 : z₀ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hs1 hz₀_cb
  have hβz₀ : (β : ℂ) * z₀ = w₀ := by
    dsimp only [z₀]; rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  have hz₀_div_gt : 1 < ‖z₀ / r‖ := by
    rw [norm_div, mem_sphere_zero_iff_norm.mp hz₀_sph, Complex.norm_of_nonneg hr0.le,
      one_lt_div hr0]
    exact hrs
  have hden : ∀ a ∈ A, starRingEnd ℂ a * (z₀ / r) ≠ 1 := fun a ha hmul ↦ by
    have hlt : ‖starRingEnd ℂ a * (z₀ / r)‖ < 1 := by
      rw [norm_mul, norm_conj, norm_div, mem_sphere_zero_iff_norm.mp hz₀_sph,
        Complex.norm_of_nonneg hr0.le]
      calc ‖a‖ * (s / r) ≤ r * (s / r) := mul_le_mul_of_nonneg_right (hAr a ha) (by positivity)
        _ = s := mul_div_cancel₀ _ hr0.ne'
        _ < 1 := hs1
    rw [hmul, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hB_gt : 1 < ‖blaschkeProduct u A (z₀ / r)‖ :=
    one_lt_norm_blaschkeProduct u hA hAne hz₀_div_gt hden
  have hpos_w₀ : 0 < ‖extendDisc f w₀‖ := hw₀_max ▸ hs_pos_sn
  have hstrict : discSeminorm hs0.le hs1 f < ‖extendDisc (W f) z₀‖ := by
    rw [blaschkeWeightedCompOp_apply hr0 u hAr β f hz₀_b1, hβz₀, norm_mul, ← hw₀_max]
    exact lt_mul_of_one_lt_left hpos_w₀ hB_gt
  have hle_rhs : ‖extendDisc (W f) z₀‖ ≤ discSeminorm hs0.le hs1 f := by
    have heq_pt : extendDisc (W f) z₀ = μ * extendDisc f z₀ := by
      have := congrArg (extendDisc · z₀) hTf
      rwa [extendDisc_smul] at this
    rw [heq_pt, norm_mul, hμ_norm, one_mul]
    exact norm_apply_le_discSeminorm hs0.le hs1 f hz₀_cb
  exact absurd (hstrict.trans_le hle_rhs) (lt_irrefl _)

/-! ### 3. Case 2 (`A ≠ 0`): periodic rotation `β` -/

/-- The `N`-step product symbol `m_N(z) = ∏ j < N, B_{u, A}((β^j * z) / r)`. -/
@[expose] noncomputable def blaschkeIterateProd (r : ℝ) (u : Circle) (A : Multiset ℂ)
    (β : Circle) (N : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range N, Complex.blaschkeProduct u A ((β : ℂ) ^ j * z / r)

theorem blaschkeIterateProd_def (r : ℝ) (u : Circle) (A : Multiset ℂ) (β : Circle) (N : ℕ)
    (z : ℂ) :
    blaschkeIterateProd r u A β N z =
      ∏ j ∈ Finset.range N, Complex.blaschkeProduct u A ((β : ℂ) ^ j * z / r) := rfl

@[simp, grind =]
theorem blaschkeIterateProd_apply (r : ℝ) (u : Circle) (A : Multiset ℂ) (β : Circle) (N : ℕ)
    (z : ℂ) :
    blaschkeIterateProd r u A β N z =
      ∏ j ∈ Finset.range N, Complex.blaschkeProduct u A ((β : ℂ) ^ j * z / r) := rfl

theorem differentiableOn_blaschkeIterateProd {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (β : Circle) (N : ℕ) :
    DifferentiableOn ℂ (blaschkeIterateProd r u A β N) (ball (0 : ℂ) 1) := by
  have hfac : ∀ j : ℕ, DifferentiableOn ℂ
      (fun z : ℂ ↦ blaschkeProduct u A ((β : ℂ) ^ j * z / r)) (ball (0 : ℂ) 1) := fun j ↦
    (differentiableOn_blaschkeProduct_div hr0 u hAr).comp
      ((differentiable_const ((β : ℂ) ^ j)).mul differentiable_id).differentiableOn
      fun _ hz ↦ circle_pow_mul_mem_ball β j hz
  have hprod : DifferentiableOn ℂ
      (∏ j ∈ Finset.range N, fun z : ℂ ↦ blaschkeProduct u A ((β : ℂ) ^ j * z / r))
      (ball (0 : ℂ) 1) :=
    DifferentiableOn.finsetProd (𝕜 := ℂ) fun j _ ↦ hfac j
  rw [Finset.prod_fn] at hprod
  exact hprod

/-- Holomorphic `HolUnitDisc` bundle for `blaschkeIterateProd r u A β N`. -/
@[expose] noncomputable def blaschkeIterateProdHol {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (β : Circle) (N : ℕ) : HolUnitDisc :=
  ofDisc (blaschkeIterateProd r u A β N) (differentiableOn_blaschkeIterateProd hr0 u hAr β N)

theorem blaschkeIterateProdHol_def {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (β : Circle) (N : ℕ) :
    blaschkeIterateProdHol hr0 u hAr β N =
      ofDisc (blaschkeIterateProd r u A β N)
        (differentiableOn_blaschkeIterateProd hr0 u hAr β N) :=
  rfl

@[simp, grind =]
theorem extendDisc_blaschkeIterateProdHol {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (β : Circle) (N : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    extendDisc (blaschkeIterateProdHol hr0 u hAr β N) z = blaschkeIterateProd r u A β N z :=
  extendDisc_ofDisc_of_mem _ _ hz

private lemma rot_iterate_eq (β : Circle) (j : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (extendDisc ((β : ℂ) • monom 1 1))^[j] z = (β : ℂ) ^ j * z := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmaps : (extendDisc ((β : ℂ) • monom 1 1))^[j] z ∈ ball (0 : ℂ) 1 :=
      (mapsTo_rot β).iterate j hz
    rw [ih] at hmaps
    rw [Function.iterate_succ_apply', ih, extendDisc_smul, extendDisc_monom 1 hmaps, pow_one,
      pow_succ']
    ring

private lemma blaschkeWeightedCompOp_pow_apply {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (β : Circle) (n : ℕ) (f : HolUnitDisc)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    extendDisc (((blaschkeWeightedCompOp hr0 u hAr β) ^ n) f) z =
      blaschkeIterateProd r u A β n z * extendDisc f ((β : ℂ) ^ n * z) := by
  rw [blaschkeWeightedCompOp_def, weightedCompOp_pow_apply _ _ (mapsTo_rot β) n f hz,
    rot_iterate_eq β n hz, blaschkeIterateProd_apply]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [rot_iterate_eq β j hz,
    extendDisc_blaschkeDilatedHol hr0 u hAr (circle_pow_mul_mem_ball β j hz)]

/-- When `β ^ N = 1`, `(blaschkeWeightedCompOp hr0 u hAr β) ^ N` equals multiplication by
`blaschkeIterateProdHol hr0 u hAr β N`. -/
theorem blaschkeWeightedCompOp_pow_of_pow_eq_one {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) {β : Circle} {N : ℕ} (hβ : β ^ N = 1) :
    (blaschkeWeightedCompOp hr0 u hAr β) ^ N = mulOp (blaschkeIterateProdHol hr0 u hAr β N) := by
  ext1 f
  refine HolOpenDisk.ext_ball fun z hz ↦ ?_
  rw [blaschkeWeightedCompOp_pow_apply hr0 u hAr β N f hz, mulOp_apply, extendDisc_mul,
    extendDisc_blaschkeIterateProdHol hr0 u hAr β N hz]
  have hβc : (β : ℂ) ^ N = 1 := by rw [← Circle.coe_pow, hβ, Circle.coe_one]
  rw [hβc, one_mul]

private lemma algebraMap_sub_mulOp_eq {m : HolUnitDisc} (c : ℂ) :
    algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) c - mulOp m =
      mulOp (c • (1 : HolUnitDisc) - m) := by
  ext1 f
  rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, mulOp_apply,
    mulOp_apply, sub_mul, smul_mul_assoc, one_mul]

private lemma taylorCoeff_smul_hol {c : ℂ} (f : HolUnitDisc) (j : ℕ) :
    ProbabilityTheory.taylorCoeff j (c • f) = c * ProbabilityTheory.taylorCoeff j f := by
  simp only [ProbabilityTheory.taylorCoeff_def, ← extendDisc_def]
  have hev : extendDisc (c • f) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ c * extendDisc f z :=
    Filter.Eventually.of_forall fun z ↦ extendDisc_smul c f z
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma taylorCoeff_blaschkeWeightedCompOp {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (β : Circle) (f : HolUnitDisc) (j : ℕ) :
    ProbabilityTheory.taylorCoeff j (blaschkeWeightedCompOp hr0 u hAr β f) =
      ∑ i ∈ Finset.range (j + 1),
        ProbabilityTheory.taylorCoeff i (blaschkeDilatedHol hr0 u hAr) *
          ((β : ℂ) ^ (j - i) * ProbabilityTheory.taylorCoeff (j - i) f) := by
  have hTeq : blaschkeWeightedCompOp hr0 u hAr β f =
      blaschkeDilatedHol hr0 u hAr * compOp ((β : ℂ) • monom 1 1) (mapsTo_rot β) f := rfl
  rw [hTeq, taylorCoeff_mul zero_lt_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hcomp_eq : compOp ((β : ℂ) • monom 1 1) (mapsTo_rot β) f =
      ofDisc (fun z ↦ extendDisc f ((β : ℂ) * z))
        ((differentiableOn_extendDisc f).comp
          ((differentiable_const (β : ℂ)).mul differentiable_id).differentiableOn
          fun z hz ↦ circle_mul_mem_ball hz) :=
    HolOpenDisk.ext_ball fun z hz ↦ by
      rw [compOp_apply _ (mapsTo_rot β) f hz, extendDisc_ofDisc_of_mem _ _ hz, extendDisc_smul,
        extendDisc_monom 1 hz, pow_one]
  rw [hcomp_eq]
  exact taylorCoeff_comp_smul zero_lt_one f (Circle.norm_coe β).le (j - i)

private lemma taylorCoeff_sub_op_step {r : ℝ} (hr0 : 0 < r) (u : Circle) {A : Multiset ℂ}
    (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (β : Circle) (μ : ℂ) (f : HolUnitDisc) (m : ℕ)
    (hzero : ∀ i < m, ProbabilityTheory.taylorCoeff i f = 0) :
    ProbabilityTheory.taylorCoeff m
        ((algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ -
          blaschkeWeightedCompOp hr0 u hAr β) f) =
      (μ - blaschkeProduct u A 0 * (β : ℂ) ^ m) * ProbabilityTheory.taylorCoeff m f := by
  rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
    ProbabilityTheory.taylorCoeff_sub zero_lt_one, taylorCoeff_smul_hol,
    taylorCoeff_blaschkeWeightedCompOp hr0 u hAr β f m, Finset.sum_range_succ']
  have htail : ∑ i ∈ Finset.range m,
      ProbabilityTheory.taylorCoeff (i + 1) (blaschkeDilatedHol hr0 u hAr) *
        ((β : ℂ) ^ (m - (i + 1)) * ProbabilityTheory.taylorCoeff (m - (i + 1)) f) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [hzero (m - (i + 1)) (by have := Finset.mem_range.mp hi; omega), mul_zero, mul_zero]
  have h0_c : ProbabilityTheory.taylorCoeff 0 (blaschkeDilatedHol hr0 u hAr) =
      blaschkeProduct u A 0 := by
    rw [ProbabilityTheory.taylorCoeff_def, iteratedDeriv_zero, ← extendDisc_def,
      extendDisc_blaschkeDilatedHol hr0 u hAr (mem_ball_self zero_lt_one), zero_div,
      Nat.factorial_zero, Nat.cast_one, div_one]
  rw [htail, zero_add, Nat.sub_zero, h0_c]
  ring

private lemma not_bijective_sub_pow_mul_blaschkeProduct_zero {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (β : Circle) (k : ℕ)
    (hB0 : blaschkeProduct u A 0 ≠ 0) (hdiff : ∀ j < k, (β : ℂ) ^ k ≠ (β : ℂ) ^ j) :
    ¬ Function.Bijective
        (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) ((β : ℂ) ^ k * blaschkeProduct u A 0) -
          blaschkeWeightedCompOp hr0 u hAr β) := by
  intro hu
  let T := blaschkeWeightedCompOp hr0 u hAr β
  let μ : ℂ := (β : ℂ) ^ k * blaschkeProduct u A 0
  obtain ⟨f, hf⟩ := hu.2 (monom 1 k)
  have hcoeff : ∀ j < k, ProbabilityTheory.taylorCoeff j f = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjk
      have hT_c := congrArg (ProbabilityTheory.taylorCoeff j) hf
      rw [taylorCoeff_sub_op_step hr0 u hAr β μ f j (fun i hi ↦ ih i hi (hi.trans hjk)),
        taylorCoeff_monom zero_lt_one, ite_eq_right_iff.mpr (fun heq ↦ False.elim (hjk.ne heq))]
        at hT_c
      have hne : μ - blaschkeProduct u A 0 * (β : ℂ) ^ j ≠ 0 := fun h0 ↦ by
        have hmul0 : ((β : ℂ) ^ k - (β : ℂ) ^ j) * blaschkeProduct u A 0 = 0 := by
          dsimp only [μ] at h0; linear_combination h0
        rcases mul_eq_zero.mp hmul0 with hsub | hB
        · exact hdiff j hjk (sub_eq_zero.mp hsub)
        · exact hB0 hB
      exact (mul_eq_zero.mp hT_c).resolve_left hne
  have hT_c := congrArg (ProbabilityTheory.taylorCoeff k) hf
  rw [taylorCoeff_sub_op_step hr0 u hAr β μ f k hcoeff, taylorCoeff_monom zero_lt_one,
    ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne rfl))] at hT_c
  have h01 : (0 : ℂ) = 1 := by dsimp only [μ] at hT_c; linear_combination hT_c
  exact zero_ne_one h01

private lemma lagrange_basis_hol (z₀ : ℂ) (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hz₀_ne : z₀ ≠ 0)
    {β : Circle} {N : ℕ} (hN : IsPrimitiveRoot β N) :
    ∃ h : HolUnitDisc, extendDisc h z₀ = 1 ∧
      ∀ j ∈ Finset.Ico 1 N, extendDisc h ((β : ℂ) ^ j * z₀) = 0 := by
  let denom : ℂ := ∏ j ∈ Finset.Ico 1 N, (z₀ - (β : ℂ) ^ j * z₀)
  have hden_ne : denom ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj hzero ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjN : j < N := (Finset.mem_Ico.mp hj).2
    have hβj : (β : ℂ) ^ j = 1 := by
      have h1 : (1 - (β : ℂ) ^ j) * z₀ = 0 := by linear_combination hzero
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hz₀_ne)).symm
    exact hN.pow_ne_one_of_pos_of_lt (by omega) hjN
      (Circle.coe_eq_one.mp (by rw [Circle.coe_pow]; exact hβj))
  let p : ℂ → ℂ := fun z ↦ (∏ j ∈ Finset.Ico 1 N, (z - (β : ℂ) ^ j * z₀)) / denom
  have hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1) := by
    have hpoly : Differentiable ℂ (fun z : ℂ ↦ ∏ j ∈ Finset.Ico 1 N, (z - (β : ℂ) ^ j * z₀)) := by
      rw [← Finset.prod_fn]
      exact Differentiable.finsetProd (𝕜 := ℂ) fun j _ ↦
        differentiable_id.sub (differentiable_const _)
    exact (hpoly.div_const denom).differentiableOn
  refine ⟨ofDisc p hp_diff, ?_, fun j hj ↦ ?_⟩
  · rw [extendDisc_ofDisc_of_mem _ _ hz₀]; exact div_self hden_ne
  · rw [extendDisc_ofDisc_of_mem _ _ (circle_pow_mul_mem_ball β j hz₀)]
    dsimp only [p]
    rw [Finset.prod_eq_zero hj (sub_self _), zero_div]

/-- **Case 2 of Section 5.2 — periodic `β`**: for `0 < r` and a periodic rotation `β : Circle`
with minimal period `N = orderOf β` (`0 < N`), the spectrum of
`blaschkeWeightedCompOp hr0 u hAr β` is
`{μ : ℂ | ∃ z ∈ ball 0 1, μ ^ N = blaschkeIterateProd r u A β N z}`, uniformly covering
`N = 1` (`β = 1`) and `N ≥ 2`. -/
theorem spectrum_blaschkeWeightedCompOp_of_isPeriodicRotation {r : ℝ} (hr0 : 0 < r)
    (u : Circle) {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) {β : Circle}
    (hβ : IsPeriodicRotation β) :
    let N := orderOf β
    0 < N ∧ β ^ N = 1 ∧
      spectrum ℂ (blaschkeWeightedCompOp hr0 u hAr β) =
        {μ : ℂ | ∃ z ∈ ball (0 : ℂ) 1, μ ^ N = blaschkeIterateProd r u A β N z} := by
  intro N
  have hfin : IsOfFinOrder β := by
    obtain ⟨M, hM0, hM1⟩ := hβ; exact isOfFinOrder_iff_pow_eq_one.mpr ⟨M, hM0, hM1⟩
  have hN_pos : 0 < N := hfin.orderOf_pos
  have hN_pow : β ^ N = 1 := pow_orderOf_eq_one β
  have hprim : IsPrimitiveRoot β N := IsPrimitiveRoot.orderOf β
  let T := blaschkeWeightedCompOp hr0 u hAr β
  let mN := blaschkeIterateProdHol hr0 u hAr β N
  have hTN : T ^ N = mulOp mN := blaschkeWeightedCompOp_pow_of_pow_eq_one hr0 u hAr hN_pow
  refine ⟨hN_pos, hN_pow, ?_⟩
  ext μ
  rw [spectrum.mem_iff]
  constructor
  · intro hnot_unit
    by_contra hnot_mem
    have hunit_pow : IsUnit (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) (μ ^ N) - T ^ N) := by
      rw [hTN, algebraMap_sub_mulOp_eq, isUnit_mulOp_iff]
      intro z hz hzero
      rw [extendDisc_sub, extendDisc_smul, extendDisc_one hz, mul_one,
        extendDisc_blaschkeIterateProdHol hr0 u hAr β N hz, sub_eq_zero] at hzero
      exact hnot_mem ⟨z, hz, hzero⟩
    obtain ⟨U, hU⟩ := hunit_pow
    let P : HolUnitDisc →L[ℂ] HolUnitDisc := ∑ j ∈ Finset.range N, (μ ^ (N - 1 - j)) • T ^ j
    have hTP : (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) * P =
        algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) (μ ^ N) - T ^ N := by
      ext1 f
      have hP_eval : P f = ∑ j ∈ Finset.range N, (μ ^ (N - 1 - j)) • (T ^ j) f := by
        dsimp only [P]; simp only [sum_apply, smul_apply]
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply,
        Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hP_eval, sub_apply,
        Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, Finset.smul_sum, map_sum]
      have hterm1 : ∀ j ∈ Finset.range N,
          μ • (μ ^ (N - 1 - j)) • (T ^ j) f = (μ ^ (N - j)) • (T ^ j) f := fun j hj ↦ by
        have hjN : j < N := Finset.mem_range.mp hj
        rw [smul_smul, ← pow_succ', show N - 1 - j + 1 = N - j by omega]
      have hterm2 : ∀ j ∈ Finset.range N,
          T ((μ ^ (N - 1 - j)) • (T ^ j) f) = (μ ^ (N - 1 - j)) • (T ^ (j + 1)) f :=
        fun j _ ↦ by
          rw [map_smul, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
            ← pow_succ']
      rw [Finset.sum_congr rfl hterm1, Finset.sum_congr rfl hterm2]
      let g : ℕ → HolUnitDisc := fun j ↦ (μ ^ (N - j)) • (T ^ j) f
      have hmatch2 : ∀ j ∈ Finset.range N,
          (μ ^ (N - 1 - j)) • (T ^ (j + 1)) f = g (j + 1) := fun j hj ↦ by
        have hjN : j < N := Finset.mem_range.mp hj
        dsimp only [g]; rw [show N - (j + 1) = N - 1 - j by omega]
      rw [Finset.sum_congr rfl hmatch2]
      have htele_sum : ∑ j ∈ Finset.range N, g j - ∑ j ∈ Finset.range N, g (j + 1) =
          g 0 - g N := by
        rw [← Finset.sum_sub_distrib]
        clear hterm1 hterm2 hmatch2
        induction N with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; abel
      rw [htele_sum]
      dsimp only [g]
      rw [Nat.sub_zero, pow_zero, Nat.sub_self, pow_zero, one_smul, one_apply_eq_self]
    have hcomm_TP : (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) * P =
        P * (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) := by
      rw [mul_sub, sub_mul, Algebra.commutes]
      congr 1
      dsimp only [P]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      congr 1
      rw [← pow_succ', ← pow_succ]
    have hPT : P * (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) =
        algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) (μ ^ N) - T ^ N :=
      hcomm_TP.symm.trans hTP
    have hcomm_PU : P * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) =
        (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * P := by
      have hcomm_T : T * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) =
          (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T := by
        have hTU' : T * (↑U : HolUnitDisc →L[ℂ] HolUnitDisc) =
            (↑U : HolUnitDisc →L[ℂ] HolUnitDisc) * T := by
          rw [hU, mul_sub, sub_mul, Algebra.commutes, ← pow_succ, ← pow_succ']
        calc T * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)
            = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) *
                (↑U : HolUnitDisc →L[ℂ] HolUnitDisc) *
                (T * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) := by rw [U.inv_mul, one_mul]
          _ = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) *
                (T * (↑U : HolUnitDisc →L[ℂ] HolUnitDisc)) *
                (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) := by
              rw [hTU']; simp only [mul_assoc]
          _ = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T *
                ((↑U : HolUnitDisc →L[ℂ] HolUnitDisc) *
                  (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) := by simp only [mul_assoc]
          _ = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T := by rw [U.mul_inv, mul_one]
      have hcomm_pow : ∀ j : ℕ, T ^ j * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) =
          (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T ^ j := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          calc T ^ (j + 1) * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)
              = T * (T ^ j * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) := by
                rw [pow_succ', mul_assoc]
            _ = T * ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T ^ j) := by rw [ih]
            _ = (T * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) * T ^ j := by rw [mul_assoc]
            _ = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (T * T ^ j) := by
                rw [hcomm_T, mul_assoc]
            _ = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T ^ (j + 1) := by rw [← pow_succ']
      dsimp only [P]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hcomm_pow j]
    have h1 : (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) *
        (P * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) = 1 := by
      rw [← mul_assoc, hTP, ← hU, U.mul_inv]
    have h2 : (P * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) *
        (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) = 1 := by
      calc (P * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) *
            (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T)
          = ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * P) *
              (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) := by rw [hcomm_PU]
        _ = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) *
              (P * (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T)) := by rw [mul_assoc]
        _ = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (↑U : HolUnitDisc →L[ℂ] HolUnitDisc) := by
            rw [hPT, hU]
        _ = 1 := U.inv_mul
    exact hnot_unit ⟨⟨algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T,
      P * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc), h1, h2⟩, rfl⟩
  · rintro ⟨z₀, hz₀, hμ_eq⟩ hu
    rw [isUnit_iff_bijective] at hu
    by_cases hμ0 : μ = 0
    · subst hμ0
      rw [zero_pow hN_pos.ne'] at hμ_eq
      obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hμ_eq.symm
      let z₁ : ℂ := (β : ℂ) ^ j * z₀
      have hz₁ : z₁ ∈ ball (0 : ℂ) 1 := circle_pow_mul_mem_ball β j hz₀
      obtain ⟨f, hf⟩ := hu.2 (1 : HolUnitDisc)
      have h1 := congrArg (extendDisc · z₁) hf
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, zero_smul,
        zero_sub, extendDisc_neg, blaschkeWeightedCompOp_apply hr0 u hAr β f hz₁,
        extendDisc_one hz₁] at h1
      change -(blaschkeProduct u A (z₁ / r) * extendDisc f ((β : ℂ) * z₁)) = 1 at h1
      rw [show z₁ / r = (β : ℂ) ^ j * z₀ / r from rfl, hj0, zero_mul, neg_zero] at h1
      exact zero_ne_one h1
    · by_cases hz₀0 : z₀ = 0
      · subst hz₀0
        have hmN0 : blaschkeIterateProd r u A β N 0 = (blaschkeProduct u A 0) ^ N := by
          simp [blaschkeIterateProd, zero_div, Finset.prod_const, Finset.card_range]
        rw [hmN0] at hμ_eq
        have hB0_ne : blaschkeProduct u A 0 ≠ 0 := fun hB0 ↦ by
          rw [hB0, zero_pow hN_pos.ne'] at hμ_eq
          exact hμ0 ((pow_eq_zero_iff hN_pos.ne').mp hμ_eq)
        have hratio_pow : (μ / blaschkeProduct u A 0) ^ N = 1 := by
          rw [div_pow, hμ_eq, div_self (pow_ne_zero N hB0_ne)]
        have hprimC : IsPrimitiveRoot (β : ℂ) N :=
          hprim.map_of_injective (f := Circle.coeHom) Circle.coe_injective
        have : NeZero N := ⟨hN_pos.ne'⟩
        obtain ⟨k, hkN, hk⟩ := hprimC.eq_pow_of_pow_eq_one hratio_pow
        have hμk : μ = (β : ℂ) ^ k * blaschkeProduct u A 0 := by
          rw [hk, div_mul_cancel₀ _ hB0_ne]
        subst hμk
        exact not_bijective_sub_pow_mul_blaschkeProduct_zero hr0 u hAr β k hB0_ne
          (fun j hj hpow ↦ hj.ne (hprimC.pow_inj (hj.trans hkN) hkN hpow.symm)) hu
      · obtain ⟨h, hh0, hh_van⟩ := lagrange_basis_hol z₀ hz₀ hz₀0 hprim
        obtain ⟨f, hf⟩ := hu.2 h
        let b : ℕ → ℂ := fun j ↦ blaschkeProduct u A ((β : ℂ) ^ j * z₀ / r)
        let c : ℕ → ℂ := fun j ↦ μ ^ (N - 1 - j) * ∏ i ∈ Finset.range j, b i
        let g : ℕ → ℂ := fun j ↦
          (μ ^ (N - j) * ∏ i ∈ Finset.range j, b i) * extendDisc f ((β : ℂ) ^ j * z₀)
        have htele : ∑ j ∈ Finset.range N, c j *
            extendDisc ((algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) f)
              ((β : ℂ) ^ j * z₀) = 0 := by
          have hterm : ∀ j ∈ Finset.range N,
              c j * extendDisc ((algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) f)
                ((β : ℂ) ^ j * z₀) = g j - g (j + 1) := fun j hj ↦ by
            have hjN : j < N := Finset.mem_range.mp hj
            have hzj := circle_pow_mul_mem_ball β j hz₀
            rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
              extendDisc_sub, extendDisc_smul, blaschkeWeightedCompOp_apply hr0 u hAr β f hzj,
              show (β : ℂ) * ((β : ℂ) ^ j * z₀) = (β : ℂ) ^ (j + 1) * z₀ by rw [pow_succ']; ring]
            change c j * (μ * extendDisc f ((β : ℂ) ^ j * z₀) -
              b j * extendDisc f ((β : ℂ) ^ (j + 1) * z₀)) = g j - g (j + 1)
            have hμ_pow : μ ^ (N - 1 - j) * μ = μ ^ (N - j) := by
              rw [← pow_succ, show N - 1 - j + 1 = N - j by omega]
            dsimp only [c, g]
            rw [Finset.prod_range_succ, show N - (j + 1) = N - 1 - j by omega]
            calc (μ ^ (N - 1 - j) * ∏ i ∈ Finset.range j, b i) *
                  (μ * extendDisc f ((β : ℂ) ^ j * z₀) -
                    b j * extendDisc f ((β : ℂ) ^ (j + 1) * z₀))
                = ((μ ^ (N - 1 - j) * μ) * ∏ i ∈ Finset.range j, b i) *
                    extendDisc f ((β : ℂ) ^ j * z₀) -
                  (μ ^ (N - 1 - j) * ((∏ i ∈ Finset.range j, b i) * b j)) *
                    extendDisc f ((β : ℂ) ^ (j + 1) * z₀) := by ring
              _ = _ := by rw [hμ_pow]
          have htele_sum : ∑ j ∈ Finset.range N, (g j - g (j + 1)) = g 0 - g N := by
            clear hterm
            induction N with
            | zero => simp
            | succ m ih => rw [Finset.sum_range_succ, ih]; ring
          rw [Finset.sum_congr rfl hterm, htele_sum]
          dsimp only [g]
          have hβN : (β : ℂ) ^ N = 1 := by rw [← Circle.coe_pow, hN_pow, Circle.coe_one]
          have hprodN : ∏ i ∈ Finset.range N, b i = μ ^ N := by
            simpa [b, blaschkeIterateProd] using hμ_eq.symm
          simp only [Nat.sub_zero, Finset.range_zero, Finset.prod_empty, mul_one, pow_zero,
            one_mul, Nat.sub_self, hβN, hprodN]
          exact sub_self _
        have hsum_h : ∑ j ∈ Finset.range N, c j * extendDisc h ((β : ℂ) ^ j * z₀) =
            μ ^ (N - 1) := by
          rw [Finset.sum_eq_single 0]
          · simp [c, hh0]
          · intro j hj hj0
            rw [hh_van j (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0, Finset.mem_range.mp hj⟩),
              mul_zero]
          · intro h0_not; exact False.elim (h0_not (Finset.mem_range.mpr hN_pos))
        have heq_sums : ∑ j ∈ Finset.range N, c j *
            extendDisc ((algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) f)
              ((β : ℂ) ^ j * z₀) =
            ∑ j ∈ Finset.range N, c j * extendDisc h ((β : ℂ) ^ j * z₀) := by rw [hf]
        rw [htele, hsum_h] at heq_sums
        exact pow_ne_zero (N - 1) hμ0 heq_sums.symm

/-! ### 4. Case 2 (`A ≠ 0`): aperiodic rotation `β` -/

/-- **Case 2 of Section 5.2 (aperiodic orbital inclusion)**: if `β : Circle` is aperiodic, then
`(β : ℂ) ^ n * blaschkeProduct u A 0 ∈ spectrum ℂ (blaschkeWeightedCompOp hr0 u hAr β)` for all
`n : ℕ`. -/
theorem pow_mul_blaschkeProduct_zero_mem_spectrum {r : ℝ} (hr0 : 0 < r) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) {β : Circle} (hβ : IsAperiodicRotation β)
    (n : ℕ) :
    (β : ℂ) ^ n * blaschkeProduct u A 0 ∈ spectrum ℂ (blaschkeWeightedCompOp hr0 u hAr β) := by
  rw [spectrum.mem_iff, isUnit_iff_bijective]
  by_cases hB0 : blaschkeProduct u A 0 = 0
  · intro hu
    obtain ⟨f, hf⟩ := hu.2 (1 : HolUnitDisc)
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have h1 := congrArg (extendDisc · 0) hf
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, extendDisc_sub,
      extendDisc_smul, blaschkeWeightedCompOp_apply hr0 u hAr β f h0, extendDisc_one h0,
      zero_div, hB0, mul_zero, zero_mul, zero_mul, sub_self] at h1
    exact zero_ne_one h1
  · refine not_bijective_sub_pow_mul_blaschkeProduct_zero hr0 u hAr β n hB0 fun j hj hpow ↦ ?_
    have hpow_c : β ^ n = β ^ j := Circle.coe_injective (by simpa using hpow)
    have hdiff_pow : β ^ (n - j) = 1 := by
      rw [← mul_right_inj (β ^ j), ← pow_add, add_comm j (n - j), Nat.sub_add_cancel hj.le,
        mul_one, hpow_c]
    exact hβ (n - j) (Nat.sub_pos_of_lt hj) hdiff_pow

/-- **Density on `sphere 0 ‖blaschkeProduct u A 0‖`** (`main.tex` line 945): for an aperiodic
rotation `β : Circle`, the forward orbit `{(β : ℂ) ^ n * blaschkeProduct u A 0 | n : ℕ}` is dense
in `Metric.sphere (0 : ℂ) ‖blaschkeProduct u A 0‖`. -/
theorem dense_pow_mul_blaschkeProduct_zero_sphere (u : Circle) (A : Multiset ℂ) {β : Circle}
    (hβ : IsAperiodicRotation β) :
    closure {μ : ℂ | ∃ n : ℕ, μ = (β : ℂ) ^ n * blaschkeProduct u A 0} =
      Metric.sphere (0 : ℂ) ‖blaschkeProduct u A 0‖ := by
  let c : ℂ := blaschkeProduct u A 0
  have hset_eq : {μ : ℂ | ∃ n : ℕ, μ = (β : ℂ) ^ n * c} =
      Set.range (fun n : ℕ ↦ (β : ℂ) ^ n * c) := by ext x; simp [eq_comm]
  rw [hset_eq]
  by_cases hc0 : c = 0
  · simp only [hc0, mul_zero]
    rw [show ‖c‖ = 0 by rw [hc0, norm_zero], Metric.sphere_zero]
    have hrange : Set.range (fun _ : ℕ ↦ (0 : ℂ)) = ({0} : Set ℂ) := by ext x; simp
    rw [hrange, isClosed_singleton.closure_eq]
  · have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
    let α : AddCircle (1 : ℝ) := e.symm β
    have hα_ord : addOrderOf α = 0 := (isAperiodicRotation_iff_addOrderOf_eq_zero β).mp hβ
    have hdense_add : Dense (Set.range (fun n : ℕ ↦ (0 : AddCircle (1 : ℝ)) + n • α)) :=
      AddCircle.denseRange_add_nsmul_iff_addOrderOf_eq_zero.mpr hα_ord 0
    have he_eq : AddCircle.toCircle α = β := by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero α]
      exact e.apply_symm_apply β
    have hdense_circle : Dense (Set.range (fun n : ℕ ↦ β ^ n)) := by
      have hcomp : DenseRange (fun n : ℕ ↦ e ((0 : AddCircle (1 : ℝ)) + n • α)) :=
        e.surjective.denseRange.comp hdense_add e.continuous
      refine hcomp.mono ?_
      rintro _ ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      change β ^ n = e (0 + n • α)
      rw [zero_add, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_nsmul, he_eq]
    let f : Circle → sphere (0 : ℂ) ‖c‖ := fun v ↦
      ⟨(v : ℂ) * c, mem_sphere_zero_iff_norm.mpr (by rw [norm_mul, Circle.norm_coe, one_mul])⟩
    have hf_cont : Continuous f := (continuous_subtype_val.mul continuous_const).subtype_mk _
    have hf_surj : Surjective f := by
      rintro ⟨w, hw⟩
      have hw_div : ‖w / c‖ = 1 := by
        rw [norm_div, mem_sphere_zero_iff_norm.mp hw, div_self (norm_ne_zero_iff.mpr hc0)]
      exact ⟨⟨w / c, mem_sphere_zero_iff_norm.mpr hw_div⟩, Subtype.ext (div_mul_cancel₀ w hc0)⟩
    have hdense_sph : DenseRange (fun n : ℕ ↦ f (β ^ n)) :=
      hf_surj.denseRange.comp hdense_circle hf_cont
    have hcl_sub :
        closure (Set.range (fun n : ℕ ↦ (β : ℂ) ^ n * c)) =
          Subtype.val '' closure (Set.range (fun n : ℕ ↦ f (β ^ n))) := by
      have himg : Set.range (fun n : ℕ ↦ (β : ℂ) ^ n * c) =
          Subtype.val '' Set.range (fun n : ℕ ↦ f (β ^ n)) := by ext w; simp [f]
      rw [himg]
      have hclosed : IsClosed (sphere (0 : ℂ) ‖c‖) := isClosed_sphere
      exact hclosed.isClosedEmbedding_subtypeVal.closure_image_eq _
    rw [hcl_sub, hdense_sph.closure_range]
    ext w
    exact ⟨fun ⟨v, _, hv⟩ ↦ hv ▸ v.2, fun hw ↦ ⟨⟨w, hw⟩, mem_univ _, rfl⟩⟩

private lemma one_sub_conj_div_ne_zero {r R : ℝ} (hr0 : 0 < r) (hR1 : R < 1) {a z : ℂ}
    (ha : ‖a‖ ≤ r) (hz : z ∈ closedBall (0 : ℂ) R) :
    1 - (starRingEnd ℂ a / r) * z ≠ 0 := by
  intro hzero
  have hlt : ‖(starRingEnd ℂ a / r) * z‖ < 1 := by
    rw [norm_mul, norm_div, norm_conj, Complex.norm_of_nonneg hr0.le]
    calc (‖a‖ / r) * ‖z‖ ≤ 1 * ‖z‖ :=
          mul_le_mul_of_nonneg_right ((div_le_one hr0).mpr ha) (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ ≤ R := mem_closedBall_zero_iff.mp hz
      _ < 1 := hR1
  rw [(sub_eq_zero.mp hzero).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma blaschkeProduct_div_ne_zero_sphere {r R : ℝ} (hr0 : 0 < r) (hrR : r < R)
    (hR1 : R < 1) (u : Circle) {B : Multiset ℂ} (hBr : ∀ a ∈ B, ‖a‖ ≤ r)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) R) : blaschkeProduct u B (z / r) ≠ 0 := by
  intro h0
  by_cases hBne : B = 0
  · rw [hBne, blaschkeProduct_zero] at h0; exact Circle.coe_ne_zero u h0
  · have hgt : 1 < ‖z / r‖ := by
      rw [norm_div, mem_sphere_zero_iff_norm.mp hz, Complex.norm_of_nonneg hr0.le, one_lt_div hr0]
      exact hrR
    have hden : ∀ a ∈ B, starRingEnd ℂ a * (z / r) ≠ 1 := fun a ha hmul ↦
      one_sub_conj_div_ne_zero hr0 hR1 (hBr a ha) (sphere_subset_closedBall hz)
        (by rw [show 1 - (starRingEnd ℂ a / r) * z = 1 - starRingEnd ℂ a * (z / r) by ring,
          hmul, sub_self])
    have h1 := one_lt_norm_blaschkeProduct u
      (fun a ha ↦ (hBr a ha).trans_lt (hrR.trans hR1)) hBne hgt hden
    rw [h0, norm_zero] at h1
    linarith

private lemma continuousOn_blaschkeProduct_div_sphere {r R : ℝ} (hr0 : 0 < r)
    (hR1 : R < 1) (u : Circle) {B : Multiset ℂ} (hBr : ∀ a ∈ B, ‖a‖ ≤ r) :
    ContinuousOn (fun z : ℂ ↦ blaschkeProduct u B (z / r)) (sphere (0 : ℂ) R) := by
  have hmaps : MapsTo (fun z : ℂ ↦ z / r) (sphere (0 : ℂ) R)
      {w : ℂ | ∀ a ∈ B, starRingEnd ℂ a * w ≠ 1} := fun z hz a ha hmul ↦
    one_sub_conj_div_ne_zero hr0 hR1 (hBr a ha) (sphere_subset_closedBall hz)
      (by rw [show 1 - (starRingEnd ℂ a / r) * z = 1 - starRingEnd ℂ a * (z / r) by ring,
        hmul, sub_self])
  exact (analyticOnNhd_blaschkeProduct u B).continuousOn.comp
    (continuous_id.div_const (r : ℂ)).continuousOn hmaps

private lemma circleIntegrable_log_blaschkeProduct_div {r R : ℝ} (hr0 : 0 < r) (hrR : r < R)
    (hR1 : R < 1) (u : Circle) {B : Multiset ℂ} (hBr : ∀ a ∈ B, ‖a‖ ≤ r) :
    CircleIntegrable (fun z ↦ Real.log ‖blaschkeProduct u B (z / r)‖) 0 R := by
  refine ContinuousOn.circleIntegrable' ?_
  rw [abs_of_pos (hr0.trans hrR)]
  exact ContinuousOn.log (continuousOn_blaschkeProduct_div_sphere hr0 hR1 u hBr).norm
    fun z hz ↦ norm_ne_zero_iff.mpr (blaschkeProduct_div_ne_zero_sphere hr0 hrR hR1 u hBr hz)

private lemma circleAverage_log_norm_blaschkeFactor_div {r R : ℝ} (hr0 : 0 < r) (hrR : r < R)
    (hR1 : R < 1) {a : ℂ} (ha : ‖a‖ ≤ r) :
    Real.circleAverage (fun z ↦ Real.log ‖blaschkeFactor a (z / r)‖) 0 R = Real.log (R / r) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hR_pos : 0 < R := hr0.trans hrR
  have hfactor : ∀ z : ℂ, blaschkeFactor a (z / r) =
      ((r : ℂ)⁻¹ * (z - (r : ℂ) * a)) / (1 - (starRingEnd ℂ a / r) * z) := fun z ↦ by
    rw [blaschkeFactor_def]; field_simp [hr_ne]
  have heq_sph : EqOn (fun z ↦ Real.log ‖blaschkeFactor a (z / r)‖)
      (fun z ↦ Real.log (r⁻¹) + Real.log ‖z - (r : ℂ) * a‖ -
        Real.log ‖1 - (starRingEnd ℂ a / r) * z‖) (sphere (0 : ℂ) |R|) := by
    intro z hz
    rw [abs_of_pos hR_pos] at hz
    have hz_cb := sphere_subset_closedBall hz
    have hden_ne := one_sub_conj_div_ne_zero hr0 hR1 ha hz_cb
    have hnum_ne : z - (r : ℂ) * a ≠ 0 := fun h0 ↦ by
      have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
      have hza : ‖z‖ = r * ‖a‖ := by
        rw [sub_eq_zero.mp h0, norm_mul, Complex.norm_of_nonneg hr0.le]
      have hle : r * ‖a‖ ≤ r * r := mul_le_mul_of_nonneg_left ha hr0.le
      have hrr : r * r ≤ r := mul_le_of_le_one_right hr0.le (hrR.trans hR1).le
      linarith
    dsimp only
    rw [hfactor z, norm_div, norm_mul, norm_inv, Complex.norm_of_nonneg hr0.le,
      Real.log_div (mul_ne_zero (inv_ne_zero hr0.ne') (norm_ne_zero_iff.mpr hnum_ne))
        (norm_ne_zero_iff.mpr hden_ne),
      Real.log_mul (inv_ne_zero hr0.ne') (norm_ne_zero_iff.mpr hnum_ne)]
  rw [Real.circleAverage_congr_sphere heq_sph]
  have hint_const : CircleIntegrable (fun _ : ℂ ↦ Real.log (r⁻¹)) 0 R :=
    circleIntegrable_const _ 0 R
  have hint_num : CircleIntegrable (fun z : ℂ ↦ Real.log ‖z - (r : ℂ) * a‖) 0 R :=
    circleIntegrable_log_norm_sub_const R
  have hint_den :
      CircleIntegrable (fun z : ℂ ↦ Real.log ‖1 - (starRingEnd ℂ a / r) * z‖) 0 R := by
    refine ContinuousOn.circleIntegrable' ?_
    rw [abs_of_pos hR_pos]
    exact ContinuousOn.log
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.norm
      fun z hz ↦
        norm_ne_zero_iff.mpr (one_sub_conj_div_ne_zero hr0 hR1 ha (sphere_subset_closedBall hz))
  change Real.circleAverage
      (((fun _ ↦ Real.log r⁻¹) + fun z ↦ Real.log ‖z - (r : ℂ) * a‖) -
        fun z ↦ Real.log ‖1 - (starRingEnd ℂ a / r) * z‖) 0 R = Real.log (R / r)
  rw [Real.circleAverage_sub (hint_const.add hint_num) hint_den,
    Real.circleAverage_add hint_const hint_num, Real.circleAverage_const]
  have hmem_cb : (r : ℂ) * a ∈ closedBall (0 : ℂ) |R| := by
    rw [mem_closedBall_zero_iff, abs_of_pos hR_pos, norm_mul, Complex.norm_of_nonneg hr0.le]
    calc r * ‖a‖ ≤ r * r := mul_le_mul_of_nonneg_left ha hr0.le
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right (hrR.trans hR1).le hr0.le
      _ = r := one_mul r
      _ ≤ R := hrR.le
  rw [circleAverage_log_norm_sub_const_of_mem_closedBall hmem_cb]
  have hden_analytic : AnalyticOnNhd ℂ (fun z : ℂ ↦ 1 - (starRingEnd ℂ a / r) * z)
      (closedBall (0 : ℂ) |R|) :=
    fun z _ ↦ analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hden_avg :
      Real.circleAverage (fun z ↦ Real.log ‖1 - (starRingEnd ℂ a / r) * z‖) 0 R = 0 := by
    rw [AnalyticOnNhd.circleAverage_log_norm_of_ne_zero hden_analytic (fun u hu ↦ by
      rw [abs_of_pos hR_pos] at hu; exact one_sub_conj_div_ne_zero hr0 hR1 ha hu)]
    simp
  rw [hden_avg, sub_zero, Real.log_inv, neg_add_eq_sub, Real.log_div hR_pos.ne' hr0.ne']

/-- **Jensen circle-average formula (`main.tex` lines 930--941)**: for `0 < r < R < 1`,
`Real.circleAverage (fun z ↦ Real.log ‖blaschkeProduct u A (z / r)‖) 0 R` equals
`A.card * Real.log (R / r)`. -/
theorem circleAverage_log_norm_blaschkeDilated {r R : ℝ} (hr0 : 0 < r) (hrR : r < R) (hR1 : R < 1)
    (u : Circle) {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) :
    Real.circleAverage (fun z ↦ Real.log ‖blaschkeProduct u A (z / r)‖) 0 R =
      (A.card : ℝ) * Real.log (R / r) := by
  have hR_pos : 0 < R := hr0.trans hrR
  induction A using Multiset.induction_on with
  | empty =>
    simp only [blaschkeProduct_zero, Circle.norm_coe, Real.log_one, Multiset.card_zero,
      Nat.cast_zero, zero_mul]
    exact Real.circleAverage_const 0 0 R
  | cons a s ih =>
    have ha_rad : ‖a‖ ≤ r := hAr a (Multiset.mem_cons_self a s)
    have hs_rad : ∀ b ∈ s, ‖b‖ ≤ r := fun b hb ↦ hAr b (Multiset.mem_cons_of_mem hb)
    have heq_sph : EqOn (fun z ↦ Real.log ‖blaschkeProduct u (a ::ₘ s) (z / r)‖)
        (fun z ↦ Real.log ‖blaschkeFactor a (z / r)‖ +
          Real.log ‖blaschkeProduct u s (z / r)‖) (sphere (0 : ℂ) |R|) := fun z hz ↦ by
      rw [abs_of_pos hR_pos] at hz
      have hm_ne := blaschkeProduct_div_ne_zero_sphere hr0 hrR hR1 u hAr hz
      dsimp only
      rw [blaschkeProduct_cons] at hm_ne ⊢
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul hm_ne))
        (norm_ne_zero_iff.mpr (right_ne_zero_of_mul hm_ne))]
    have hint_f : CircleIntegrable (fun z ↦ Real.log ‖blaschkeFactor a (z / r)‖) 0 R := by
      have hint1 := circleIntegrable_log_blaschkeProduct_div hr0 hrR hR1 (1 : Circle)
        (fun b hb ↦ by rw [Multiset.mem_singleton.mp hb]; exact ha_rad)
      simpa [blaschkeProduct_singleton] using hint1
    rw [Real.circleAverage_congr_sphere heq_sph,
      show (fun z ↦ Real.log ‖blaschkeFactor a (z / r)‖ +
          Real.log ‖blaschkeProduct u s (z / r)‖) =
        (fun z ↦ Real.log ‖blaschkeFactor a (z / r)‖) +
        (fun z ↦ Real.log ‖blaschkeProduct u s (z / r)‖) from rfl,
      Real.circleAverage_add hint_f
        (circleIntegrable_log_blaschkeProduct_div hr0 hrR hR1 u hs_rad),
      circleAverage_log_norm_blaschkeFactor_div hr0 hrR hR1 ha_rad, ih hs_rad]
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- Exponential form of `circleAverage_log_norm_blaschkeDilated`: for `0 < r < R < 1`,
`Real.exp (Real.circleAverage (fun z ↦ Real.log ‖blaschkeProduct u A (z / r)‖) 0 R)` equals
`(R / r) ^ A.card`. -/
theorem exp_circleAverage_log_norm_blaschkeDilated {r R : ℝ} (hr0 : 0 < r) (hrR : r < R)
    (hR1 : R < 1) (u : Circle) {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) :
    Real.exp (Real.circleAverage (fun z ↦ Real.log ‖blaschkeProduct u A (z / r)‖) 0 R) =
      (R / r) ^ A.card := by
  rw [circleAverage_log_norm_blaschkeDilated hr0 hrR hR1 u hAr, Real.exp_nat_mul,
    Real.exp_log (div_pos (hr0.trans hrR) hr0)]

/-- **Limit of the Jensen radius bound as `R → 1⁻`** (`main.tex` lines 929--941):
`exp (circleAverage (fun z ↦ Real.log ‖blaschkeProduct u A (z / r)‖) 0 R) → r ^ (-(A.card : ℤ))`
along `𝓝[<] 1`. -/
theorem tendsto_exp_circleAverage_log_norm_blaschkeDilated {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (u : Circle) {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) :
    Tendsto
      (fun R ↦
        Real.exp (Real.circleAverage (fun z ↦ Real.log ‖blaschkeProduct u A (z / r)‖) 0 R))
      (𝓝[<] 1) (𝓝 (r ^ (-(A.card : ℤ)))) := by
  have hlim : Tendsto (fun R : ℝ ↦ (R / r) ^ A.card) (𝓝[<] 1) (𝓝 (r ^ (-(A.card : ℤ)))) := by
    have hbase : Tendsto (fun R : ℝ ↦ R / r) (𝓝[<] 1) (𝓝 (1 / r)) :=
      ((continuousAt_id (x := (1 : ℝ))).div_const r).continuousWithinAt.tendsto
    have hpow := hbase.pow A.card
    rwa [one_div, inv_pow, ← zpow_natCast, ← zpow_neg] at hpow
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hr1] with R ⟨hrR, hR1⟩
  exact (exp_circleAverage_log_norm_blaschkeDilated hr0 hrR hR1 u hAr).symm

private lemma exists_radius_and_bound_of_ge_zpow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs1 : s < 1) {μ : ℂ} (hμ : r ^ (-(d : ℤ)) ≤ ‖μ‖) :
    ∃ (R c : ℝ), max s r < R ∧ R < 1 ∧ 0 < c ∧ c < ‖μ‖ ∧ (R / r) ^ d < c := by
  let R : ℝ := (max s r + 1) / 2
  have hR_gt : max s r < R := by dsimp only [R]; linarith [max_lt hs1 hr1]
  have hR_lt1 : R < 1 := by dsimp only [R]; linarith [max_lt hs1 hr1]
  have hR_pos : 0 < R := hr0.trans ((le_max_right s r).trans_lt hR_gt)
  have hR_pow_lt : (R / r) ^ d < r ^ (-(d : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_right hR_lt1 hr0)
      (div_nonneg hR_pos.le hr0.le) hd.ne'
  let c : ℝ := ((R / r) ^ d + r ^ (-(d : ℤ))) / 2
  have hc_gt : (R / r) ^ d < c := by dsimp only [c]; linarith
  exact ⟨R, c, hR_gt, hR_lt1, lt_of_le_of_lt (pow_nonneg (div_nonneg hR_pos.le hr0.le) d) hc_gt,
    by dsimp only [c]; linarith [hR_pow_lt, hμ], hc_gt⟩

private lemma blaschkeIterateProd_bound_of_aperiodic {r : ℝ} (hr0 : 0 < r)
    (u : Circle) {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) {β : Circle}
    (hβ : IsAperiodicRotation β) {R c : ℝ} (hrR : r < R) (hR1 : R < 1) (hc_pos : 0 < c)
    (hRc : (R / r) ^ A.card < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖blaschkeIterateProd r u A β n z‖ ≤ c ^ n := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hR_pos : 0 < R := hr0.trans hrR
  have hlog_lt : (A.card : ℝ) * Real.log (R / r) < Real.log c := by
    rw [← Real.log_pow]; exact Real.log_lt_log (pow_pos (div_pos hR_pos hr0) A.card) hRc
  have hm_ne := fun {z : ℂ} (hz : z ∈ sphere (0 : ℂ) R) ↦
    blaschkeProduct_div_ne_zero_sphere hr0 hrR hR1 u hAr hz
  have hm_cont_sph := continuousOn_blaschkeProduct_div_sphere hr0 hR1 u hAr
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let α : AddCircle (1 : ℝ) := e.symm β
  have hα_ord : addOrderOf α = 0 := (isAperiodicRotation_iff_addOrderOf_eq_zero β).mp hβ
  have he_α : AddCircle.toCircle α = β := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero α]; exact e.apply_symm_apply β
  let F : C(AddCircle (1 : ℝ), ℝ) :=
    { toFun := fun x ↦ Real.log ‖blaschkeProduct u A ((R : ℂ) * (AddCircle.toCircle x : ℂ) / r)‖
      continuous_toFun := by
        have hmap_sph : Continuous (fun x : AddCircle (1 : ℝ) ↦
            (R : ℂ) * (AddCircle.toCircle x : ℂ)) :=
          continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)
        have hmem_sph : ∀ x : AddCircle (1 : ℝ),
            (R : ℂ) * (AddCircle.toCircle x : ℂ) ∈ sphere (0 : ℂ) R := fun x ↦ by
          rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_of_nonneg hR_pos.le,
            Circle.norm_coe, mul_one]
        exact (hm_cont_sph.comp_continuous hmap_sph hmem_sph).norm.log
          fun x ↦ norm_ne_zero_iff.mpr (hm_ne (hmem_sph x)) }
  have hint_eq : (∫ x : AddCircle (1 : ℝ), F x ∂AddCircle.haarAddCircle) =
      (A.card : ℝ) * Real.log (R / r) := by
    have hhaar := AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ))
      (fun z : ℂ ↦ Real.log ‖blaschkeProduct u A (z / r)‖) 0 R
    have hF_eq : (fun x : AddCircle (1 : ℝ) ↦ F x) =
        fun x ↦
          Real.log ‖blaschkeProduct u A (((R : ℂ) * (AddCircle.toCircle x : ℂ) + 0) / r)‖ := by
      ext x; simp [F]
    rw [hF_eq, hhaar, circleAverage_log_norm_blaschkeDilated hr0 hrR hR1 u hAr]
  have hces := AddCircle.tendstoUniformly_cesaro_add_left hα_ord F
  rw [hint_eq, Metric.tendstoUniformly_iff] at hces
  let ε : ℝ := Real.log c - (A.card : ℝ) * Real.log (R / r)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hces ε (sub_pos.mpr hlog_lt))
  refine ⟨max N₀ 1, fun n hn z hz ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hn)
  have hdiff : DiffContOnCl ℂ (blaschkeIterateProd r u A β n) (ball (0 : ℂ) R) :=
    ((differentiableOn_blaschkeIterateProd hr0 u hAr β n).mono
      (by rw [closure_ball 0 hR_pos.ne']; exact closedBall_subset_ball hR1)).diffContOnCl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff (fun ζ hζ ↦ ?_)
    (by rw [closure_ball 0 hR_pos.ne']; exact hz)
  rw [frontier_ball 0 hR_pos.ne'] at hζ
  let ζ₀ : Circle := ⟨ζ / R, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, mem_sphere_zero_iff_norm.mp hζ, Complex.norm_of_nonneg hR_pos.le,
      div_self hR_pos.ne'])⟩
  let x : AddCircle (1 : ℝ) := e.symm ζ₀
  have hx_coe : (R : ℂ) * (AddCircle.toCircle x : ℂ) = ζ := by
    have hx_to : AddCircle.toCircle x = ζ₀ := by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero x]; exact e.apply_symm_apply ζ₀
    rw [hx_to]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR_pos.ne')
  have hces_x := hN₀ n (le_trans (le_max_left N₀ 1) hn) x
  rw [Real.dist_eq, abs_lt] at hces_x
  have hsum_le : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, F (x + k • α) ≤ Real.log c := by
    linarith [hces_x.2, show (A.card : ℝ) * Real.log (R / r) + ε = Real.log c by simp [ε]]
  have hsum_mul : ∑ k ∈ Finset.range n, F (x + k • α) ≤ n * Real.log c := by
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    calc ∑ k ∈ Finset.range n, F (x + k • α)
        = n * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, F (x + k • α)) := by field_simp [hn_r.ne']
      _ ≤ n * Real.log c := mul_le_mul_of_nonneg_left hsum_le hn_r.le
  have hF_term : ∀ k ∈ Finset.range n,
      Real.log ‖blaschkeProduct u A ((β : ℂ) ^ k * ζ / r)‖ = F (x + k • α) := fun k _ ↦ by
    change _ = Real.log ‖blaschkeProduct u A ((R : ℂ) * (AddCircle.toCircle (x + k • α) : ℂ) / r)‖
    have hcirc :
        (AddCircle.toCircle (x + k • α) : ℂ) = (β : ℂ) ^ k * (AddCircle.toCircle x : ℂ) := by
      rw [AddCircle.toCircle_add, AddCircle.toCircle_nsmul, he_α, Circle.coe_mul, Circle.coe_pow]
      ring
    rw [hcirc, show (R : ℂ) * ((β : ℂ) ^ k * (AddCircle.toCircle x : ℂ)) =
        (β : ℂ) ^ k * ((R : ℂ) * (AddCircle.toCircle x : ℂ)) from by ring, hx_coe]
  have hnorm_pos : ∀ k ∈ Finset.range n, 0 < ‖blaschkeProduct u A ((β : ℂ) ^ k * ζ / r)‖ :=
    fun k _ ↦ norm_pos_iff.mpr (hm_ne (by
      rw [mem_sphere_zero_iff_norm, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
      exact mem_sphere_zero_iff_norm.mp hζ))
  have hlog_le : Real.log ‖blaschkeIterateProd r u A β n ζ‖ ≤ Real.log (c ^ n) := by
    rw [blaschkeIterateProd_apply, norm_prod, Real.log_prod (fun k hk ↦ (hnorm_pos k hk).ne'),
      Finset.sum_congr rfl hF_term, Real.log_pow]
    exact hsum_mul
  have hprod_pos : 0 < ‖blaschkeIterateProd r u A β n ζ‖ := by
    rw [blaschkeIterateProd_apply, norm_prod]; exact Finset.prod_pos hnorm_pos
  exact (Real.log_le_log_iff hprod_pos (pow_pos hc_pos n)).mp hlog_le

private lemma resolvent_data_on_closedBall {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (hAne : A ≠ 0) {β : Circle}
    (hβ : IsAperiodicRotation β) {μ : ℂ} (hμ : r ^ (-(A.card : ℤ)) ≤ ‖μ‖) {s : ℝ} (hs1 : s < 1) :
    ∃ (R c : ℝ) (N₀ : ℕ) (hR0 : 0 ≤ R) (hR1 : R < 1),
      s < R ∧ r < R ∧ 0 < c ∧ c < ‖μ‖ ∧
      ∀ (f : HolUnitDisc) (n : ℕ), N₀ ≤ n → ∀ z ∈ closedBall (0 : ℂ) R,
        ‖μ⁻¹ ^ (n + 1) * extendDisc (((blaschkeWeightedCompOp hr0 u hAr β) ^ n) f) z‖ ≤
          (‖μ‖⁻¹ * discSeminorm hR0 hR1 f) * (c / ‖μ‖) ^ n := by
  obtain ⟨R, c, hsR, hR1, hc_pos, hc_lt, hRc⟩ :=
    exists_radius_and_bound_of_ge_zpow hr0 hr1 (Multiset.card_pos.mpr hAne) hs1 hμ
  have hrR : r < R := (le_max_right s r).trans_lt hsR
  have hR0 : 0 ≤ R := (hr0.trans hrR).le
  obtain ⟨N₀, hN₀⟩ := blaschkeIterateProd_bound_of_aperiodic hr0 u hAr hβ hrR hR1 hc_pos hRc
  refine ⟨R, c, N₀, hR0, hR1, (le_max_left s r).trans_lt hsR, hrR, hc_pos, hc_lt, ?_⟩
  intro f n hn z hz
  rw [norm_mul, norm_pow, norm_inv,
    blaschkeWeightedCompOp_pow_apply hr0 u hAr β n f (closedBall_subset_ball hR1 hz), norm_mul]
  have hprod : ‖blaschkeIterateProd r u A β n z‖ * ‖extendDisc f ((β : ℂ) ^ n * z)‖ ≤
      c ^ n * discSeminorm hR0 hR1 f :=
    mul_le_mul (hN₀ n hn z hz) (norm_apply_le_discSeminorm hR0 hR1 f
      (circle_pow_mul_mem_closedBall β n hz)) (norm_nonneg _) (pow_nonneg hc_pos.le n)
  calc ‖μ‖⁻¹ ^ (n + 1) * (‖blaschkeIterateProd r u A β n z‖ * ‖extendDisc f ((β : ℂ) ^ n * z)‖)
      ≤ ‖μ‖⁻¹ ^ (n + 1) * (c ^ n * discSeminorm hR0 hR1 f) :=
        mul_le_mul_of_nonneg_left hprod (pow_nonneg (inv_nonneg.mpr (hc_pos.trans hc_lt).le) _)
    _ = (‖μ‖⁻¹ * discSeminorm hR0 hR1 f) * (c / ‖μ‖) ^ n := by
        rw [pow_succ', div_pow, inv_pow]; ring

private lemma continuous_series_resolvent {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (u : Circle)
    {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (hAne : A ≠ 0) {β : Circle}
    (hβ : IsAperiodicRotation β) {μ : ℂ} (hμ : r ^ (-(A.card : ℤ)) ≤ ‖μ‖) :
    ∃ R_op : HolUnitDisc →L[ℂ] HolUnitDisc,
      (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ -
          blaschkeWeightedCompOp hr0 u hAr β) * R_op = 1 ∧
      R_op * (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ -
          blaschkeWeightedCompOp hr0 u hAr β) = 1 := by
  let T := blaschkeWeightedCompOp hr0 u hAr β
  have h_inv_gt : 1 < r ^ (-(A.card : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact one_lt_pow₀ ((one_lt_inv₀ hr0).mpr hr1) (Multiset.card_pos.mpr hAne).ne'
  have hμ_ne : μ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (h_inv_gt.trans_le hμ))
  let resFun : HolUnitDisc → ℂ → ℂ :=
    fun f z ↦ ∑' n : ℕ, μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) f) z
  have hterm_summable : ∀ (f : HolUnitDisc) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      Summable (fun n : ℕ ↦ μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) f) z) := fun f z hz ↦ by
    obtain ⟨R, c, N₀, hR0, hR1, hzR, _, hc_pos, hc_lt, hbd⟩ :=
      resolvent_data_on_closedBall hr0 hr1 u hAr hAne hβ hμ (mem_ball_zero_iff.mp hz)
    have hsum_maj : Summable (fun n : ℕ ↦ (‖μ‖⁻¹ * discSeminorm hR0 hR1 f) * (c / ‖μ‖) ^ n) :=
      (summable_geometric_of_lt_one (div_nonneg hc_pos.le (norm_nonneg μ))
        ((div_lt_one (hc_pos.trans hc_lt)).mpr hc_lt)).mul_left _
    refine Summable.of_norm_bounded_eventually (E := ℂ) hsum_maj ?_
    rw [Nat.cofinite_eq_atTop, eventually_atTop]
    exact ⟨N₀, fun n hn ↦ hbd f n hn z (mem_closedBall_zero_iff.mpr hzR.le)⟩
  have hres_diff : ∀ f : HolUnitDisc, DifferentiableOn ℂ (resFun f) (ball (0 : ℂ) 1) := by
    intro f z₀ hz₀
    obtain ⟨R, c, N₀, hR0, hR1, hz₀R, hrR, hc_pos, hc_lt, hbd⟩ :=
      resolvent_data_on_closedBall hr0 hr1 u hAr hAne hβ hμ (mem_ball_zero_iff.mp hz₀)
    have hsum_maj : Summable (fun n : ℕ ↦ (‖μ‖⁻¹ * discSeminorm hR0 hR1 f) * (c / ‖μ‖) ^ n) :=
      (summable_geometric_of_lt_one (div_nonneg hc_pos.le (norm_nonneg μ))
        ((div_lt_one (hc_pos.trans hc_lt)).mpr hc_lt)).mul_left _
    have hunif : TendstoUniformlyOn
        (fun N z ↦ ∑ n ∈ Finset.range N, μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) f) z)
        (resFun f) atTop (closedBall (0 : ℂ) R) :=
      tendstoUniformlyOn_tsum_nat_eventually hsum_maj
        (eventually_atTop.mpr ⟨N₀, fun n hn z hz ↦ hbd f n hn z hz⟩)
    have hdiff_ps : ∀ N : ℕ, DifferentiableOn ℂ
        (fun z ↦ ∑ n ∈ Finset.range N, μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) f) z)
        (ball (0 : ℂ) R) := fun N ↦
      DifferentiableOn.fun_sum fun n _ ↦
        ((differentiableOn_extendDisc ((T ^ n) f)).mono (ball_subset_ball hR1.le)).const_mul _
    have hdiff_ballR : DifferentiableOn ℂ (resFun f) (ball (0 : ℂ) R) :=
      (hunif.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall hdiff_ps) isOpen_ball
    exact (hdiff_ballR.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr hz₀R))).differentiableWithinAt
  let R_lm : HolUnitDisc →ₗ[ℂ] HolUnitDisc :=
    { toFun := fun f ↦ ofDisc (resFun f) (hres_diff f)
      map_add' := fun f g ↦ HolOpenDisk.ext_ball fun z hz ↦ by
        rw [extendDisc_add, extendDisc_ofDisc_of_mem _ _ hz, extendDisc_ofDisc_of_mem _ _ hz,
          extendDisc_ofDisc_of_mem _ _ hz]
        dsimp only [resFun]
        have hadd : (fun n : ℕ ↦ μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) (f + g)) z) =
            fun n ↦ μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) f) z +
              μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) g) z := by
          ext n; rw [map_add, extendDisc_add, mul_add]
        rw [hadd, (hterm_summable f hz).tsum_add (hterm_summable g hz)]
      map_smul' := fun a f ↦ HolOpenDisk.ext_ball fun z hz ↦ by
        rw [RingHom.id_apply, extendDisc_smul, extendDisc_ofDisc_of_mem _ _ hz,
          extendDisc_ofDisc_of_mem _ _ hz]
        dsimp only [resFun]
        have hsmul : (fun n : ℕ ↦ μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) (a • f)) z) =
            fun n ↦ a * (μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) f) z) := by
          ext n; rw [map_smul, extendDisc_smul]; ring
        rw [hsmul, tsum_mul_left] }
  have hcont : Continuous R_lm := by
    refine continuous_of_forall_discExhaustionSeminorm_le R_lm fun k ↦ ?_
    obtain ⟨R, c, N₀, hR0, hR1, hsR, _, hc_pos, hc_lt, hbd⟩ :=
      resolvent_data_on_closedBall hr0 hr1 u hAr hAne hβ hμ (discExhaustionRadius_lt_one k)
    obtain ⟨m, hm⟩ := (tendsto_discExhaustionRadius.eventually (lt_mem_nhds hR1)).exists
    let m₁ : ℕ+ := m.succPNat
    have hm₁ : R ≤ discExhaustionRadius m₁ := hm.le
    let b_R : ℝ := discSeminorm hR0 hR1 (blaschkeDilatedHol hr0 u hAr)
    have hb_R_nonneg : 0 ≤ b_R := apply_nonneg _ _
    have hpow_le_b : ∀ n : ℕ, ∀ z ∈ closedBall (0 : ℂ) R,
        ‖blaschkeIterateProd r u A β n z‖ ≤ b_R ^ n := fun n z hz ↦ by
      rw [blaschkeIterateProd_apply, norm_prod]
      have hfac_le : ∀ j ∈ Finset.range n,
          ‖blaschkeProduct u A ((β : ℂ) ^ j * z / r)‖ ≤ b_R := fun j _ ↦ by
        have hβjz_cb := circle_pow_mul_mem_closedBall β j hz
        rw [← extendDisc_blaschkeDilatedHol hr0 u hAr (closedBall_subset_ball hR1 hβjz_cb)]
        exact norm_apply_le_discSeminorm hR0 hR1 _ hβjz_cb
      calc ∏ j ∈ Finset.range n, ‖blaschkeProduct u A ((β : ℂ) ^ j * z / r)‖
          ≤ ∏ _j ∈ Finset.range n, b_R :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac_le
        _ = b_R ^ n := by rw [Finset.prod_const, Finset.card_range]
    have hq_nonneg : 0 ≤ c / ‖μ‖ := div_nonneg hc_pos.le (norm_nonneg μ)
    have hq_lt : c / ‖μ‖ < 1 := (div_lt_one (hc_pos.trans hc_lt)).mpr hc_lt
    let C_head : ℝ := ∑ n ∈ Finset.range N₀, ‖μ‖⁻¹ ^ (n + 1) * b_R ^ n
    let C_tail : ℝ := ‖μ‖⁻¹ * (1 - c / ‖μ‖)⁻¹
    let C_tot : ℝ := C_head + C_tail
    have hC_nonneg : 0 ≤ C_tot := add_nonneg
      (Finset.sum_nonneg fun n _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _)
        (pow_nonneg hb_R_nonneg _))
      (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (sub_pos.mpr hq_lt).le))
    refine ⟨m₁, ⟨C_tot, hC_nonneg⟩, fun f ↦ ?_⟩
    rw [discExhaustionSeminorm_apply, discSeminorm_le_iff]
    intro z hz
    have hzR : z ∈ closedBall (0 : ℂ) R := closedBall_subset_closedBall hsR.le hz
    have hzb : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hR1 hzR
    change ‖extendDisc (R_lm f) z‖ ≤ C_tot * discExhaustionSeminorm m₁ f
    rw [show extendDisc (R_lm f) z = resFun f z from extendDisc_ofDisc_of_mem _ _ hzb]
    have hsum_maj : Summable (fun n : ℕ ↦ (‖μ‖⁻¹ * discSeminorm hR0 hR1 f) * (c / ‖μ‖) ^ n) :=
      (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left _
    have hsum_norm : Summable (fun n : ℕ ↦ ‖μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) f) z‖) := by
      refine Summable.of_norm_bounded_eventually hsum_maj ?_
      rw [Nat.cofinite_eq_atTop, eventually_atTop]
      exact ⟨N₀, fun n hn ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd f n hn z hzR⟩
    have hle_sum : ‖resFun f z‖ ≤ ∑' n : ℕ, ‖μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) f) z‖ :=
      norm_tsum_le_tsum_norm hsum_norm
    rw [← hsum_norm.sum_add_tsum_nat_add N₀] at hle_sum
    have hhead_le : ∑ n ∈ Finset.range N₀, ‖μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) f) z‖ ≤
        C_head * discSeminorm hR0 hR1 f := by
      dsimp only [C_head]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [norm_mul, norm_pow, norm_inv, blaschkeWeightedCompOp_pow_apply hr0 u hAr β n f hzb,
        norm_mul]
      calc ‖μ‖⁻¹ ^ (n + 1) *
            (‖blaschkeIterateProd r u A β n z‖ * ‖extendDisc f ((β : ℂ) ^ n * z)‖)
          ≤ ‖μ‖⁻¹ ^ (n + 1) * (b_R ^ n * discSeminorm hR0 hR1 f) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hpow_le_b n z hzR)
                (norm_apply_le_discSeminorm hR0 hR1 f (circle_pow_mul_mem_closedBall β n hzR))
                (norm_nonneg _) (pow_nonneg hb_R_nonneg n))
              (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _)
        _ = ‖μ‖⁻¹ ^ (n + 1) * b_R ^ n * discSeminorm hR0 hR1 f := by ring
    have htail_le : ∑' n : ℕ, ‖μ⁻¹ ^ (n + N₀ + 1) * extendDisc ((T ^ (n + N₀)) f) z‖ ≤
        C_tail * discSeminorm hR0 hR1 f := by
      have hmaj2 : ∀ n : ℕ, ‖μ⁻¹ ^ (n + N₀ + 1) * extendDisc ((T ^ (n + N₀)) f) z‖ ≤
          (‖μ‖⁻¹ * discSeminorm hR0 hR1 f) * (c / ‖μ‖) ^ n := fun n ↦
        (hbd f (n + N₀) (Nat.le_add_left N₀ n) z hzR).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq_nonneg hq_lt.le (Nat.le_add_right n N₀))
          (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (apply_nonneg _ _)))
      refine (((summable_nat_add_iff N₀).mpr hsum_norm).tsum_le_tsum hmaj2 hsum_maj).trans_eq ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt]
      dsimp only [C_tail]; ring
    have hsn_mono : discSeminorm hR0 hR1 f ≤ discExhaustionSeminorm m₁ f := by
      rw [discExhaustionSeminorm_apply]
      exact discSeminorm_mono hR0 (discExhaustionRadius_lt_one m₁) hm₁ f
    calc ‖resFun f z‖
        ≤ ∑ n ∈ Finset.range N₀, ‖μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) f) z‖ +
            ∑' n : ℕ, ‖μ⁻¹ ^ (n + N₀ + 1) * extendDisc ((T ^ (n + N₀)) f) z‖ := hle_sum
      _ ≤ C_head * discSeminorm hR0 hR1 f + C_tail * discSeminorm hR0 hR1 f :=
          add_le_add hhead_le htail_le
      _ = C_tot * discSeminorm hR0 hR1 f := by dsimp only [C_tot]; ring
      _ ≤ C_tot * discExhaustionSeminorm m₁ f := mul_le_mul_of_nonneg_left hsn_mono hC_nonneg
  let R_op : HolUnitDisc →L[ℂ] HolUnitDisc := { toLinearMap := R_lm, cont := hcont }
  have h_apply : ∀ (f : HolUnitDisc) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      extendDisc (R_op f) z = ∑' n : ℕ, μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) f) z :=
    fun f z hz ↦ extendDisc_ofDisc_of_mem _ _ hz
  have h_shift_T : ∀ (f : HolUnitDisc) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      extendDisc (T (R_op f)) z = ∑' n : ℕ, μ⁻¹ ^ (n + 1) * extendDisc ((T ^ (n + 1)) f) z :=
    fun f z hz ↦ by
      rw [blaschkeWeightedCompOp_apply hr0 u hAr β (R_op f) hz,
        h_apply f (circle_mul_mem_ball hz), ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hTn : (T ^ (n + 1)) f = T ((T ^ n) f) := by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [hTn, blaschkeWeightedCompOp_apply hr0 u hAr β ((T ^ n) f) hz]; ring
  have h_mul_μ : ∀ (f : HolUnitDisc) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      μ * extendDisc (R_op f) z =
        extendDisc f z + ∑' n : ℕ, μ⁻¹ ^ (n + 1) * extendDisc ((T ^ (n + 1)) f) z :=
    fun f z hz ↦ by
      rw [h_apply f hz, ← tsum_mul_left]
      have hterm : (fun n : ℕ ↦ μ * (μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) f) z)) =
          fun n : ℕ ↦ μ⁻¹ ^ n * extendDisc ((T ^ n) f) z := by
        ext n; rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hμ_ne, one_mul]
      have hsum0 : Summable (fun n : ℕ ↦ μ⁻¹ ^ n * extendDisc ((T ^ n) f) z) := by
        rw [← hterm]; exact (hterm_summable f hz).mul_left μ
      rw [hterm, hsum0.tsum_eq_zero_add, pow_zero, pow_zero, one_mul, one_apply_eq_self]
  refine ⟨R_op, ?_, ?_⟩
  · ext1 f
    refine HolOpenDisk.ext_ball fun z hz ↦ ?_
    change extendDisc ((algebraMap ℂ _ μ - T) (R_op f)) z = extendDisc f z
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, extendDisc_sub,
      extendDisc_smul, h_mul_μ f hz, h_shift_T f hz, add_sub_cancel_right]
  · ext1 f
    refine HolOpenDisk.ext_ball fun z hz ↦ ?_
    change extendDisc (R_op ((algebraMap ℂ _ μ - T) f)) z = extendDisc f z
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, map_sub,
      map_smul, extendDisc_sub, extendDisc_smul, h_mul_μ f hz, h_apply (T f) hz]
    have h_R_T : (∑' n : ℕ, μ⁻¹ ^ (n + 1) * extendDisc ((T ^ n) (T f)) z) =
        ∑' n : ℕ, μ⁻¹ ^ (n + 1) * extendDisc ((T ^ (n + 1)) f) z :=
      tsum_congr fun n ↦ by
        rw [show (T ^ n) (T f) = (T ^ (n + 1)) f from by
          rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]]
    rw [h_R_T, add_sub_cancel_right]

/-- **Case 2 of Section 5.2 (aperiodic spectral radius bound, `main.tex` lines 928--944)**:
if `0 < r < 1`, `A ≠ 0`, `∀ a ∈ A, ‖a‖ ≤ r`, and `β : Circle` is aperiodic, then
`spectrum ℂ (blaschkeWeightedCompOp hr0 u hAr β) ⊆ Metric.ball (0 : ℂ) (r ^ (-(A.card : ℤ)))`. -/
theorem spectrum_blaschkeWeightedCompOp_subset_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (u : Circle) {A : Multiset ℂ} (hAr : ∀ a ∈ A, ‖a‖ ≤ r) (hAne : A ≠ 0) {β : Circle}
    (hβ : IsAperiodicRotation β) :
    spectrum ℂ (blaschkeWeightedCompOp hr0 u hAr β) ⊆
      Metric.ball (0 : ℂ) (r ^ (-(A.card : ℤ))) := by
  intro μ hμ
  by_contra hnot
  rw [mem_ball_zero_iff, not_lt] at hnot
  obtain ⟨R_op, hL, hR⟩ := continuous_series_resolvent hr0 hr1 u hAr hAne hβ hnot
  exact (spectrum.mem_iff.mp hμ) ⟨⟨algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ -
    blaschkeWeightedCompOp hr0 u hAr β, R_op, hL, hR⟩, rfl⟩

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

/-- **Concrete aperiodic witness with boundary zero `a = 1 / 2 = r`**: at `r = 1 / 2`, `u = 1`,
`A = {(1 / 2 : ℂ)}`, and `β = Circle.exp (2 * π * √2)`, `W` satisfies all hypotheses (noting
`‖1 / 2‖ = r`), `pointSpectrum W = ∅`, `{β^n * (-1/2)}` is dense in `sphere 0 (1/2)` inside
`spectrum ℂ W`, and `spectrum ℂ W ⊆ ball 0 2` (so `2 ∉ spectrum ℂ W`). -/
theorem oneSeminormSpectrum_aperiodic_half_witness :
    let hr0 : (0 : ℝ) < 1 / 2 := by norm_num
    let A : Multiset ℂ := {(1 / 2 : ℂ)}
    let hAr : ∀ a ∈ A, ‖a‖ ≤ 1 / 2 := fun a ha ↦ by rw [Multiset.mem_singleton.mp ha]; norm_num
    let β : Circle := Circle.exp (2 * Real.pi * Real.sqrt 2)
    let W := blaschkeWeightedCompOp hr0 1 hAr β
    Complex.IsUnitDiscBlaschkeZeros A ∧ A ≠ 0 ∧ IsAperiodicRotation β ∧
      pointSpectrum W = ∅ ∧
      {μ : ℂ | ∃ n : ℕ, μ = (β : ℂ) ^ n * (-(1 / 2 : ℂ))} ⊆ spectrum ℂ W ∧
      closure {μ : ℂ | ∃ n : ℕ, μ = (β : ℂ) ^ n * (-(1 / 2 : ℂ))} = sphere (0 : ℂ) (1 / 2) ∧
      spectrum ℂ W ⊆ ball (0 : ℂ) 2 ∧ (2 : ℂ) ∉ spectrum ℂ W := by
  intro hr0 A hAr β W
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hA : Complex.IsUnitDiscBlaschkeZeros A := by
    rw [isUnitDiscBlaschkeZeros_singleton]; norm_num
  have hAne : A ≠ 0 := Multiset.singleton_ne_zero _
  have hβ : IsAperiodicRotation β :=
    (isAperiodicRotation_exp_iff (Real.sqrt 2)).mpr irrational_sqrt_two
  have hB0 : blaschkeProduct 1 A 0 = -(1 / 2 : ℂ) := by
    simp [A, blaschkeProduct_singleton, blaschkeFactor_apply_zero]
  have hsub_ball : spectrum ℂ W ⊆ ball (0 : ℂ) 2 := by
    have hr_pow : (1 / 2 : ℝ) ^ (-(A.card : ℤ)) = 2 := by simp [A]
    simpa only [hr_pow] using spectrum_blaschkeWeightedCompOp_subset_ball hr0 hr1 1 hAr hAne hβ
  refine ⟨hA, hAne, hβ, pointSpectrum_blaschkeWeightedCompOp_eq_empty hr0 hr1 1 hA hAr hAne β,
    ?_, ?_, hsub_ball, fun h2 ↦ ?_⟩
  · rintro μ ⟨n, rfl⟩
    rw [← hB0]
    exact pow_mul_blaschkeProduct_zero_mem_spectrum hr0 1 hAr hβ n
  · have hd := dense_pow_mul_blaschkeProduct_zero_sphere 1 A hβ
    rwa [hB0, norm_neg, norm_div, norm_one, Complex.norm_ofNat] at hd
  · have h2_in := hsub_ball h2
    rw [mem_ball_zero_iff, Complex.norm_ofNat] at h2_in
    linarith

/-- **Concrete periodic `N = 1` sharpness witness**: at `r = 1 / 2`, `u = 1`, `A = {0}`, `β = 1`,
`orderOf β = 1`, `pointSpectrum W = ∅`, and `spectrum ℂ W = ball 0 2`. -/
theorem oneSeminormSpectrum_periodic_one_witness :
    let hr0 : (0 : ℝ) < 1 / 2 := by norm_num
    let A : Multiset ℂ := {(0 : ℂ)}
    let hAr : ∀ a ∈ A, ‖a‖ ≤ 1 / 2 := fun a ha ↦ by
      rw [Multiset.mem_singleton.mp ha, norm_zero]; norm_num
    let W := blaschkeWeightedCompOp hr0 1 hAr 1
    IsPeriodicRotation (1 : Circle) ∧ orderOf (1 : Circle) = 1 ∧
      pointSpectrum W = ∅ ∧ spectrum ℂ W = ball (0 : ℂ) 2 := by
  intro hr0 A hAr W
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hA : Complex.IsUnitDiscBlaschkeZeros A := by
    rw [isUnitDiscBlaschkeZeros_singleton, norm_zero]; exact zero_lt_one
  have hAne : A ≠ 0 := Multiset.singleton_ne_zero _
  have hβ : IsPeriodicRotation (1 : Circle) := ⟨1, zero_lt_one, pow_one 1⟩
  have hord : orderOf (1 : Circle) = 1 := orderOf_one
  have hspec := spectrum_blaschkeWeightedCompOp_of_isPeriodicRotation hr0 1 hAr hβ
  have hspec_eq : spectrum ℂ W = {μ : ℂ | ∃ z ∈ ball (0 : ℂ) 1, μ = 2 * z} := by
    have h1 := hspec.2.2
    simp only [hord, pow_one] at h1
    rw [h1]
    ext μ
    refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
    simp [blaschkeIterateProd, A, blaschkeProduct_singleton, blaschkeFactor_zero, mul_comm]
  have hball_eq : {μ : ℂ | ∃ z ∈ ball (0 : ℂ) 1, μ = 2 * z} = ball (0 : ℂ) 2 := by
    ext μ; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]; linarith [mem_ball_zero_iff.mp hz]
    · intro hμ
      refine ⟨μ / 2, ?_, by ring⟩
      rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]; linarith [mem_ball_zero_iff.mp hμ]
  exact ⟨hβ, hord, pointSpectrum_blaschkeWeightedCompOp_eq_empty hr0 hr1 1 hA hAr hAne 1,
    hspec_eq.trans hball_eq⟩

/-- **Concrete aperiodic `0 ∈ A` witness**: at `r = 1 / 2`, `u = 1`, `A = {0}`,
`β = Circle.exp (2 * π * √2)`, `(0 : ℂ) ∉ pointSpectrum W`, `0 ∈ spectrum ℂ W`, and the orbit
closure degenerates to `{0}`. -/
theorem oneSeminormSpectrum_aperiodic_zero_witness :
    let hr0 : (0 : ℝ) < 1 / 2 := by norm_num
    let A : Multiset ℂ := {(0 : ℂ)}
    let hAr : ∀ a ∈ A, ‖a‖ ≤ 1 / 2 := fun a ha ↦ by
      rw [Multiset.mem_singleton.mp ha, norm_zero]; norm_num
    let β : Circle := Circle.exp (2 * Real.pi * Real.sqrt 2)
    let W := blaschkeWeightedCompOp hr0 1 hAr β
    (0 : ℂ) ∉ pointSpectrum W ∧ (0 : ℂ) ∈ spectrum ℂ W ∧
      closure {μ : ℂ | ∃ n : ℕ, μ = (β : ℂ) ^ n * blaschkeProduct 1 A 0} = ({0} : Set ℂ) := by
  intro hr0 A hAr β W
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hA : Complex.IsUnitDiscBlaschkeZeros A := by
    rw [isUnitDiscBlaschkeZeros_singleton, norm_zero]; exact zero_lt_one
  have hAne : A ≠ 0 := Multiset.singleton_ne_zero _
  have hβ : IsAperiodicRotation β :=
    (isAperiodicRotation_exp_iff (Real.sqrt 2)).mpr irrational_sqrt_two
  have hpt : (0 : ℂ) ∉ pointSpectrum W := by
    rw [pointSpectrum_blaschkeWeightedCompOp_eq_empty hr0 hr1 1 hA hAr hAne β]
    exact notMem_empty 0
  have h0_mem : (0 : ℂ) ∈ spectrum ℂ W := by
    have h := pow_mul_blaschkeProduct_zero_mem_spectrum hr0 1 hAr hβ 0
    rwa [pow_zero, one_mul, show blaschkeProduct 1 A 0 = 0 by
      simp [A, blaschkeProduct_singleton]] at h
  have hcl :
      closure {μ : ℂ | ∃ n : ℕ, μ = (β : ℂ) ^ n * blaschkeProduct 1 A 0} = ({0} : Set ℂ) := by
    have hB0 : blaschkeProduct 1 A 0 = 0 := by simp [A, blaschkeProduct_singleton]
    simp [hB0]
  exact ⟨hpt, h0_mem, hcl⟩

end Papers.arxiv_2402_14671

end
