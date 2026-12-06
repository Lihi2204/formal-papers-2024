module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2405_11680.AttractorsAndErgodic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Autonomous and Unforced Regimes (`arXiv:2405.11680v1`)

This module formalizes the unforced skew-product regime $\sigma = 0$ from Section 3 of Ashwin,
Newman, and Römer (`arXiv:2405.11680v1`):

1. **Product dynamics when $\sigma = 0$**: decoupling of $G_{\beta,0}$ into the product
   $f_\beta \times g$, invariance and distance formulas for horizontal invariant circles
   $\{x_0\} \times \mathbb{S}^1$, basin characterization, ergodic invariant product measures
   $\delta_{x_0} \otimes \mathbb{P}$, and the explicit fiber Lyapunov exponent
   $\lambda_{\beta,0}(\delta_{x_0} \otimes \mathbb{P}) = \ln f'(x_0)$.
2. **Numerical enclosure of $a_0$ at $\alpha = 2$**: rigorous proof that $2.33 < a_0 < 2.34$
   (enclosing $a_0 \approx 2.33112$).
3. **Symmetric autonomous regime ($\beta = \sigma = 0$)**: local attractors
   $\mathcal{A}^\pm = \{\pm a_0\} \times \mathbb{S}^1$, their basins $(0, \infty) \times
   \mathbb{S}^1$ and $(-\infty, 0) \times \mathbb{S}^1$, shared boundary
   $\mathcal{C} = \{0\} \times \mathbb{S}^1$, and its edge-state property.
4. **General unforced regime ($\sigma = 0$, $\alpha > 1$)**: bistable regime
   $|\beta| < \beta^*$, saddle-node collisions at $\beta = \pm\beta^*$ with loss of local
   attractor stability, global attractors for $|\beta| > \beta^*$, and Lyapunov exponent signs
   across all fixed-point branches.

## Source correspondence

* Section 3 (pp. 7–8, Figure 1): product reduction at $\sigma = 0$, symmetric case
  $\beta = \sigma = 0$ ($a_0 \approx 2.33112$), and double-fold hysteresis items 1–3 for
  $|\beta| < \beta^*$, $\beta = \pm\beta^*$, and $|\beta| > \beta^*$.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Topology
open scoped Papers.arxiv_2405_11680

namespace Papers.arxiv_2405_11680

/-! ### Product dynamics when $\sigma = 0$ -/

/-- When $\sigma = 0$, the fiber map $f_{\beta,0,\theta}$ reduces to the unforced map
$f_\beta$. -/
@[simp]
lemma fiberMap_sigma_zero (α β : ℝ) (θ : Circle2Pi) (x : ℝ) :
    fiberMap α β 0 θ x = unforcedMap α β x := by
  simp [fiberMap_def]

/-- When $\sigma = 0$, the skew-product $G_{\beta,0}$ splits as the product map
$f_\beta \times g$. -/
theorem skewMap_sigma_zero (α β : ℝ) :
    skewMap α β 0 = Prod.map (unforcedMap α β) triplingMap := by
  ext p <;> simp [skewMap_def]

/-- Pointwise evaluation of $G_{\beta,0}$ as $(f_\beta(x), g(\theta))$. -/
@[simp]
lemma skewMap_sigma_zero_apply (α β : ℝ) (p : ℝ × Circle2Pi) :
    skewMap α β 0 p = (unforcedMap α β p.1, triplingMap p.2) := by
  simp [skewMap_def]

/-- When $\sigma = 0$, the forward fiber cocycle reduces to autonomous iteration $f_\beta^n$. -/
@[simp]
lemma fiberIter_sigma_zero (α β : ℝ) (θ : Circle2Pi) (n : ℕ) (x : ℝ) :
    fiberIter α β 0 θ n x = (unforcedMap α β)^[n] x := by
  induction n with
  | zero => simp
  | succ k ih => rw [fiberIter_succ, ih, fiberMap_sigma_zero, iterate_succ_apply']

/-- Iterate formula $G_{\beta,0}^n(x, \theta) = (f_\beta^n(x), g^n(\theta))$ for all $n \ge 0$. -/
theorem skewMap_sigma_zero_iterate (α β : ℝ) (n : ℕ) (x : ℝ) (θ : Circle2Pi) :
    (skewMap α β 0)^[n] (x, θ) = ((unforcedMap α β)^[n] x, triplingMap^[n] θ) := by
  rw [skewMap_iterate, fiberIter_sigma_zero]

/-- Any fixed point $x_0$ of $f_\beta$ yields a compact invariant circle
$\{x_0\} \times \mathbb{S}^1$ for $G_{\beta,0}$. -/
theorem isInvariantSet_singleton_prod_univ {α β x₀ : ℝ} (hfix : unforcedMap α β x₀ = x₀) :
    IsInvariantSet (skewMap α β 0) (({x₀} : Set ℝ) ×ˢ (Set.univ : Set Circle2Pi)) := by
  refine ⟨⟨(x₀, 0), rfl, mem_univ 0⟩, isCompact_singleton.prod isCompact_univ, ?_⟩
  ext ⟨x, θ⟩
  simp only [mem_image, mem_prod, mem_singleton_iff, mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨y, θ', hy, hp⟩
    rw [hy, skewMap_sigma_zero_apply, hfix, Prod.mk.injEq] at hp
    exact hp.1.symm
  · rintro hx
    obtain ⟨θ', rfl⟩ := triplingMap_surjective θ
    exact ⟨x₀, θ', rfl, by simp [hfix, hx]⟩

/-- Distance from $(x, \theta)$ to a horizontal fiber $\{x_0\} \times \mathbb{S}^1$ is
$|x - x_0|$. -/
lemma infDist_singleton_prod_univ (x₀ x : ℝ) (θ : Circle2Pi) :
    Metric.infDist (x, θ) (({x₀} : Set ℝ) ×ˢ (Set.univ : Set Circle2Pi)) = |x - x₀| := by
  rw [infDist_prod_univ (singleton_nonempty x₀) x θ, Metric.infDist_singleton, Real.dist_eq]

/-- A point $(x, \theta)$ lies in the $G_{\beta,0}$-basin of $\{x_0\} \times \mathbb{S}^1$ iff
$f_\beta^n(x) \to x_0$. -/
theorem mem_basinOfAttraction_singleton_prod_univ_iff {α β x₀ : ℝ} {p : ℝ × Circle2Pi} :
    p ∈ basinOfAttraction (skewMap α β 0) (({x₀} : Set ℝ) ×ˢ (Set.univ : Set Circle2Pi)) ↔
      Tendsto (fun n : ℕ ↦ (unforcedMap α β)^[n] p.1) atTop (𝓝 x₀) := by
  rcases p with ⟨x, θ⟩
  have heq : ∀ n : ℕ,
      Metric.infDist ((skewMap α β 0)^[n] (x, θ))
          (({x₀} : Set ℝ) ×ˢ (Set.univ : Set Circle2Pi)) =
        dist ((unforcedMap α β)^[n] x) x₀ := fun n ↦ by
    rw [skewMap_sigma_zero_iterate, infDist_singleton_prod_univ, Real.dist_eq]
  rw [mem_basinOfAttraction_iff]
  simp_rw [heq]
  exact tendsto_iff_dist_tendsto_zero.symm

private lemma semiconj_prodMk_triplingMap_skewMap {α β x₀ : ℝ}
    (hfix : unforcedMap α β x₀ = x₀) :
    Semiconj (Prod.mk x₀) triplingMap (skewMap α β 0) := by
  intro θ
  simp [hfix]

private lemma measurePreserving_prodMk_circleProbMeasure (x₀ : ℝ) :
    MeasurePreserving (Prod.mk x₀) circleProbMeasure
      ((Measure.dirac x₀).prod circleProbMeasure) :=
  ⟨measurable_prodMk_left, (Measure.dirac_prod x₀).symm⟩

/-- For any fixed point $x_0$ of $f_\beta$, the product measure $\delta_{x_0} \otimes \mathbb{P}$
is ergodic for $G_{\beta,0}$. -/
theorem ergodic_dirac_prod_circleProbMeasure {α β x₀ : ℝ} (hfix : unforcedMap α β x₀ = x₀) :
    Ergodic (skewMap α β 0) ((Measure.dirac x₀).prod circleProbMeasure) :=
  (measurePreserving_prodMk_circleProbMeasure x₀).ergodic_of_ergodic_semiconj
    ergodic_triplingMap (measurable_skewMap α β 0) (semiconj_prodMk_triplingMap_skewMap hfix)

/-- For any fixed point $x_0$ of $f_\beta$, $\delta_{x_0} \otimes \mathbb{P}$ is
$G_{\beta,0}$-invariant. -/
theorem measurePreserving_dirac_prod_circleProbMeasure {α β x₀ : ℝ}
    (hfix : unforcedMap α β x₀ = x₀) :
    MeasurePreserving (skewMap α β 0)
      ((Measure.dirac x₀).prod circleProbMeasure)
      ((Measure.dirac x₀).prod circleProbMeasure) :=
  (ergodic_dirac_prod_circleProbMeasure hfix).toMeasurePreserving

/-- The $\theta$-marginal of $\delta_{x_0} \otimes \mathbb{P}$ is $\mathbb{P}$. -/
lemma map_snd_dirac_prod_circleProbMeasure (x₀ : ℝ) :
    ((Measure.dirac x₀).prod circleProbMeasure).map Prod.snd = circleProbMeasure := by
  rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- The fiber Lyapunov exponent of $\delta_{x_0} \otimes \mathbb{P}$ equals $\ln f'(x_0)$. -/
theorem fiberLE_dirac_prod_eq (α x₀ : ℝ) :
    fiberLE α ((Measure.dirac x₀).prod circleProbMeasure) = Real.log (fiberDeriv α x₀) := by
  have hm : Measurable (fun p : ℝ × Circle2Pi ↦ Real.log (fiberDeriv α p.1)) :=
    Real.measurable_log.comp ((continuous_fiberDeriv α).comp continuous_fst).measurable
  rw [fiberLE_def, Measure.dirac_prod,
    integral_map measurable_prodMk_left.aemeasurable hm.aestronglyMeasurable]
  simp

/-! ### Numerical enclosure for $a_0$ at $\alpha = 2$ -/

private lemma sub_cube_div_three_le_arctan {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 3 ≤ Real.arctan t := by
  let f : ℝ → ℝ := fun s ↦ Real.arctan s - (s - s ^ 3 / 3)
  have hderiv : ∀ s : ℝ, HasDerivAt f (s ^ 4 / (1 + s ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 3) (1 - s ^ 2) s := by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (s ^ 2) s := by
        convert (hasDerivAt_pow 3 s).div_const 3 using 1
        ring
      exact (hasDerivAt_id' s).sub hp
    have hden : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    convert (Real.hasDerivAt_arctan s).sub h1 using 1
    field_simp [hden]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s _ ↦ ?_
    rw [(hderiv s).deriv]
    positivity
  have h0 : f 0 = 0 := by simp [f]
  have hle : f 0 ≤ f t := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  rw [h0] at hle
  dsimp [f] at hle
  linarith

private lemma arctan_le_taylor_five {t : ℝ} (ht : 0 ≤ t) :
    Real.arctan t ≤ t - t ^ 3 / 3 + t ^ 5 / 5 := by
  let g : ℝ → ℝ := fun s ↦ s - s ^ 3 / 3 + s ^ 5 / 5 - Real.arctan s
  have hderiv : ∀ s : ℝ, HasDerivAt g (s ^ 6 / (1 + s ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 3 + u ^ 5 / 5) (1 - s ^ 2 + s ^ 4) s := by
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (s ^ 2) s := by
        convert (hasDerivAt_pow 3 s).div_const 3 using 1
        ring
      have h5 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 5) (s ^ 4) s := by
        convert (hasDerivAt_pow 5 s).div_const 5 using 1
        ring
      exact ((hasDerivAt_id' s).sub h3).add h5
    have hden : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    convert h1.sub (Real.hasDerivAt_arctan s) using 1
    field_simp [hden]
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s _ ↦ ?_
    rw [(hderiv s).deriv]
    positivity
  have h0 : g 0 = 0 := by simp [g]
  have hle : g 0 ≤ g t := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  rw [h0] at hle
  dsimp [g] at hle
  linarith

/-- For $\alpha = 2$, the positive symmetric fixed point satisfies $2.33 < a_0 < 2.34$. -/
theorem symAttrPt_two_bounds : 2.33 < symAttrPt 2 ∧ symAttrPt 2 < 2.34 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have ha_ge : critPt 2 ≤ symAttrPt 2 := by
    rw [symAttrPt_def]; exact critPt_le_unforcedAttrPlus h2 0
  have ha_fix : unforcedMap 2 0 (symAttrPt 2) = symAttrPt 2 := unforcedMap_zero_symAttrPt h2
  have hgap_a : fixedGap 2 (symAttrPt 2) = 0 := by
    rw [fixedGap_def]
    rw [unforcedMap_def] at ha_fix
    linarith
  have h_inv_233 : Real.arctan (2.33 : ℝ) = Real.pi / 2 - Real.arctan (100 / 233) := by
    rw [show (2.33 : ℝ) = ((100 : ℝ) / 233)⁻¹ by norm_num,
      Real.arctan_inv_of_pos (by norm_num)]
  have h_ub_233 := arctan_le_taylor_five (t := (100 : ℝ) / 233) (by norm_num)
  norm_num at h_ub_233
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hgap_233 : fixedGap 2 2.33 < 0 := by
    rw [fixedGap_def, h_inv_233]
    linarith
  have h_inv_234 : Real.arctan (2.34 : ℝ) = Real.pi / 2 - Real.arctan (50 / 117) := by
    rw [show (2.34 : ℝ) = ((50 : ℝ) / 117)⁻¹ by norm_num,
      Real.arctan_inv_of_pos (by norm_num)]
  have h_lb_234 := sub_cube_div_three_le_arctan (t := (50 : ℝ) / 117) (by norm_num)
  norm_num at h_lb_234
  have hpi_lt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hgap_234 : 0 < fixedGap 2 2.34 := by
    rw [fixedGap_def, h_inv_234]
    linarith
  have h_lt : (2.33 : ℝ) < symAttrPt 2 := by
    by_contra hle
    push Not at hle
    have hmono := (strictMonoOn_fixedGap_Ici h2).monotoneOn ha_ge
      (by rw [mem_Ici, critPt_two]; norm_num) hle
    linarith
  have h_gt : symAttrPt 2 < 2.34 := by
    by_contra hle
    push Not at hle
    have hmono := (strictMonoOn_fixedGap_Ici h2).monotoneOn
      (by rw [mem_Ici, critPt_two]; norm_num) ha_ge hle
    linarith
  exact ⟨h_lt, h_gt⟩

/-! ### Shared local-attractor and basin helpers for horizontal fibers -/

private lemma isLocalAttractor_singleton_unforcedAttrPlus {α β : ℝ} (hα : 1 < α)
    (hβ : -critParam α < β) :
    IsLocalAttractor (skewMap α β 0)
      (({unforcedAttrPlus α β} : Set ℝ) ×ˢ (Set.univ : Set Circle2Pi)) := by
  let a := unforcedAttrPlus α β
  let A : Set (ℝ × Circle2Pi) := ({a} : Set ℝ) ×ˢ (Set.univ : Set Circle2Pi)
  have hA_inv : IsInvariantSet (skewMap α β 0) A :=
    isInvariantSet_singleton_prod_univ (unforcedMap_unforcedAttrPlus hα hβ.le)
  have ha_gt : critPt α < a := critPt_lt_unforcedAttrPlus hα hβ
  let U : Set (ℝ × Circle2Pi) := Set.Ioo (critPt α) (a + 1) ×ˢ (Set.univ : Set Circle2Pi)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hAU : A ⊆ U := by
    rintro ⟨x, θ⟩ ⟨hx, _⟩
    rw [mem_singleton_iff] at hx
    subst hx
    exact ⟨⟨ha_gt, by linarith⟩, mem_univ θ⟩
  have hU_nhds : U ∈ 𝓝ˢ A := hU_open.mem_nhdsSet.mpr hAU
  let l : ℕ → ℝ := fun n ↦ (unforcedMap α β)^[n] (critPt α)
  let u : ℕ → ℝ := fun n ↦ (unforcedMap α β)^[n] (a + 1)
  have hmono_iter : ∀ n : ℕ, Monotone ((unforcedMap α β)^[n]) :=
    fun n ↦ (strictMono_unforcedMap (by linarith) β).monotone.iterate n
  have hfix_a : ∀ n : ℕ, (unforcedMap α β)^[n] a = a :=
    fun n ↦ iterate_fixed (unforcedMap_unforcedAttrPlus hα hβ.le) n
  have hl_le_a : ∀ n : ℕ, l n ≤ a := fun n ↦ by
    simpa [l, hfix_a n] using hmono_iter n ha_gt.le
  have ha_le_u : ∀ n : ℕ, a ≤ u n := fun n ↦ by
    simpa [u, hfix_a n] using hmono_iter n (by linarith : a ≤ a + 1)
  have hl_tend : Tendsto l atTop (𝓝 a) := by
    rcases le_or_gt β (critParam α) with hβ2 | hβ2
    · exact tendsto_iterate_unforcedMap_Ioi_repeller hα hβ hβ2
        (unforcedRepeller_lt_critPt hα hβ hβ2)
    · exact tendsto_iterate_unforcedMap_of_gt_critParam hα hβ2 (critPt α)
  have hu_tend : Tendsto u atTop (𝓝 a) :=
    tendsto_iterate_unforcedMap_of_ge hα hβ.le (by linarith : a ≤ a + 1)
  refine ⟨hA_inv, U, hU_nhds, hA_inv, fun n ↦ u n - l n,
    fun n ↦ by linarith [hl_le_a n, ha_le_u n], ?_, ?_⟩
  · simpa using hu_tend.sub hl_tend
  · rintro ⟨x, θ⟩ ⟨⟨hx1, hx2⟩, _⟩ n
    rw [skewMap_sigma_zero_iterate, infDist_singleton_prod_univ]
    have h1 : l n ≤ (unforcedMap α β)^[n] x := hmono_iter n hx1.le
    have h2 : (unforcedMap α β)^[n] x ≤ u n := hmono_iter n hx2.le
    exact abs_sub_le_iff.mpr ⟨by linarith [hl_le_a n], by linarith [ha_le_u n]⟩

private lemma basinOfAttraction_singleton_unforcedAttrPlus {α β : ℝ} (hα : 1 < α)
    (hβ1 : -critParam α < β) (hβ2 : β ≤ critParam α) :
    basinOfAttraction (skewMap α β 0)
        (({unforcedAttrPlus α β} : Set ℝ) ×ˢ (Set.univ : Set Circle2Pi)) =
      Set.Ioi (unforcedRepeller α β) ×ˢ (Set.univ : Set Circle2Pi) := by
  ext ⟨x, θ⟩
  simp only [mem_basinOfAttraction_singleton_prod_univ_iff, mem_prod, mem_Ioi, mem_univ, and_true]
  constructor
  · intro htend
    by_contra hx
    push Not at hx
    have hle : ∀ n : ℕ, (unforcedMap α β)^[n] x ≤ unforcedRepeller α β := fun n ↦ by
      have hfix := iterate_fixed (unforcedMap_unforcedRepeller hα ⟨hβ1.le, hβ2⟩) n
      have hmono := (strictMono_unforcedMap (zero_lt_one.trans hα) β).monotone.iterate n
      exact (hmono hx).trans_eq hfix
    have hlim : unforcedAttrPlus α β ≤ unforcedRepeller α β :=
      le_of_tendsto htend (Eventually.of_forall hle)
    exact (unforcedRepeller_lt_unforcedAttrPlus hα hβ1).not_ge hlim
  · intro hx
    exact tendsto_iterate_unforcedMap_Ioi_repeller hα hβ1 hβ2 hx

private lemma frontier_Ioi_prod_univ (r : ℝ) :
    frontier (Set.Ioi r ×ˢ (Set.univ : Set Circle2Pi)) =
      ({r} : Set ℝ) ×ˢ (Set.univ : Set Circle2Pi) := by
  rw [frontier_prod_eq, frontier_univ, prod_empty, empty_union, closure_univ, frontier_Ioi]

private lemma frontier_Iio_prod_univ (r : ℝ) :
    frontier (Set.Iio r ×ˢ (Set.univ : Set Circle2Pi)) =
      ({r} : Set ℝ) ×ˢ (Set.univ : Set Circle2Pi) := by
  rw [frontier_prod_eq, frontier_univ, prod_empty, empty_union, closure_univ, frontier_Iio]

/-! ### Symmetric autonomous regime ($\beta = \sigma = 0$) -/

/-- Upper symmetric attractor $\mathcal{A}^+ = \{a_0\} \times \mathbb{S}^1$ at
$\beta = \sigma = 0$. -/
noncomputable def symAttrPlusSet (α : ℝ) : Set (ℝ × Circle2Pi) :=
  {symAttrPt α} ×ˢ (Set.univ : Set Circle2Pi)

/-- Definitional unfolding of `symAttrPlusSet`. -/
lemma symAttrPlusSet_def (α : ℝ) :
    symAttrPlusSet α = {symAttrPt α} ×ˢ (Set.univ : Set Circle2Pi) := by rfl

@[simp, grind =]
lemma mem_symAttrPlusSet_iff {α : ℝ} {p : ℝ × Circle2Pi} :
    p ∈ symAttrPlusSet α ↔ p.1 = symAttrPt α := by
  simp [symAttrPlusSet]

/-- Lower symmetric attractor $\mathcal{A}^- = \{-a_0\} \times \mathbb{S}^1$ at
$\beta = \sigma = 0$. -/
noncomputable def symAttrMinusSet (α : ℝ) : Set (ℝ × Circle2Pi) :=
  {-symAttrPt α} ×ˢ (Set.univ : Set Circle2Pi)

/-- Definitional unfolding of `symAttrMinusSet`. -/
lemma symAttrMinusSet_def (α : ℝ) :
    symAttrMinusSet α = {-symAttrPt α} ×ˢ (Set.univ : Set Circle2Pi) := by rfl

@[simp, grind =]
lemma mem_symAttrMinusSet_iff {α : ℝ} {p : ℝ × Circle2Pi} :
    p ∈ symAttrMinusSet α ↔ p.1 = -symAttrPt α := by
  simp [symAttrMinusSet]

/-- Symmetric basin boundary / edge state $\mathcal{C} = \{0\} \times \mathbb{S}^1$ at
$\beta = \sigma = 0$. -/
def symEdgeSet : Set (ℝ × Circle2Pi) :=
  ({0} : Set ℝ) ×ˢ (Set.univ : Set Circle2Pi)

/-- Definitional unfolding of `symEdgeSet`. -/
lemma symEdgeSet_def :
    symEdgeSet = ({0} : Set ℝ) ×ˢ (Set.univ : Set Circle2Pi) := by rfl

@[simp, grind =]
lemma mem_symEdgeSet_iff {p : ℝ × Circle2Pi} : p ∈ symEdgeSet ↔ p.1 = 0 := by
  simp [symEdgeSet]

/-- Image of a horizontal fiber $\{x_0\} \times \mathbb{S}^1$ under the reflection conjugacy
$\iota(x, \theta) = (-x, \theta + \pi)$ is $\{-x_0\} \times \mathbb{S}^1$. -/
lemma conjInvolution_image_singleton_prod_univ (x₀ : ℝ) :
    conjInvolution '' (({x₀} : Set ℝ) ×ˢ (Set.univ : Set Circle2Pi)) =
      ({-x₀} : Set ℝ) ×ˢ (Set.univ : Set Circle2Pi) := by
  ext ⟨x, θ⟩
  simp only [mem_image, mem_prod, mem_singleton_iff, mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨y, θ', rfl, hp⟩
    rw [conjInvolution_apply, Prod.mk.injEq] at hp
    exact hp.1.symm
  · rintro rfl
    exact ⟨x₀, θ - circlePi, rfl, by simp [conjInvolution_apply]⟩

/-- For $\alpha > 1$, $\mathcal{A}^+ = \{a_0\} \times \mathbb{S}^1$ is a local attractor for
$G_{0,0}$. -/
theorem isLocalAttractor_symAttrPlusSet {α : ℝ} (hα : 1 < α) :
    IsLocalAttractor (skewMap α 0 0) (symAttrPlusSet α) := by
  rw [symAttrPlusSet_def, symAttrPt_def]
  exact isLocalAttractor_singleton_unforcedAttrPlus hα (neg_lt_zero.mpr (critParam_pos hα))

/-- For $\alpha > 1$, $\mathcal{A}^- = \{-a_0\} \times \mathbb{S}^1$ is a local attractor for
$G_{0,0}$. -/
theorem isLocalAttractor_symAttrMinusSet {α : ℝ} (hα : 1 < α) :
    IsLocalAttractor (skewMap α 0 0) (symAttrMinusSet α) := by
  have hconj : conjInvolution '' symAttrPlusSet α = symAttrMinusSet α :=
    conjInvolution_image_singleton_prod_univ (symAttrPt α)
  rw [← hconj, ← isLocalAttractor_conjInvolution_iff]
  simpa only [neg_zero] using isLocalAttractor_symAttrPlusSet hα

/-- The basin of attraction of $\mathcal{A}^+$ under $G_{0,0}$ is
$(0, \infty) \times \mathbb{S}^1$. -/
theorem basinOfAttraction_symAttrPlusSet {α : ℝ} (hα : 1 < α) :
    basinOfAttraction (skewMap α 0 0) (symAttrPlusSet α) =
      Set.Ioi 0 ×ˢ (Set.univ : Set Circle2Pi) := by
  have hb := basinOfAttraction_singleton_unforcedAttrPlus hα
    (neg_lt_zero.mpr (critParam_pos hα)) (critParam_pos hα).le
  simpa only [symAttrPlusSet_def, symAttrPt_def, unforcedRepeller_zero hα] using hb

/-- The basin of attraction of $\mathcal{A}^-$ under $G_{0,0}$ is
$(-\infty, 0) \times \mathbb{S}^1$. -/
theorem basinOfAttraction_symAttrMinusSet {α : ℝ} (hα : 1 < α) :
    basinOfAttraction (skewMap α 0 0) (symAttrMinusSet α) =
      Set.Iio 0 ×ˢ (Set.univ : Set Circle2Pi) := by
  have hconj : conjInvolution '' symAttrPlusSet α = symAttrMinusSet α :=
    conjInvolution_image_singleton_prod_univ (symAttrPt α)
  rw [← hconj, basinOfAttraction_conjInvolution, neg_zero, basinOfAttraction_symAttrPlusSet hα]
  ext ⟨x, θ⟩
  simp only [mem_image, mem_prod, mem_Ioi, mem_Iio, mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨y, θ', hy, hp⟩
    rw [conjInvolution_apply, Prod.mk.injEq] at hp
    linarith
  · intro hx
    exact ⟨-x, θ - circlePi, neg_pos.mpr hx, by simp [conjInvolution_apply]⟩

/-- The basin boundary of $\mathcal{A}^+$ under $G_{0,0}$ is $\mathcal{C} = \{0\} \times
\mathbb{S}^1$. -/
theorem frontier_basinOfAttraction_symAttrPlusSet {α : ℝ} (hα : 1 < α) :
    frontier (basinOfAttraction (skewMap α 0 0) (symAttrPlusSet α)) = symEdgeSet := by
  rw [basinOfAttraction_symAttrPlusSet hα, frontier_Ioi_prod_univ, symEdgeSet_def]

/-- The basin boundary of $\mathcal{A}^-$ under $G_{0,0}$ is $\mathcal{C} = \{0\} \times
\mathbb{S}^1$. -/
theorem frontier_basinOfAttraction_symAttrMinusSet {α : ℝ} (hα : 1 < α) :
    frontier (basinOfAttraction (skewMap α 0 0) (symAttrMinusSet α)) = symEdgeSet := by
  rw [basinOfAttraction_symAttrMinusSet hα, frontier_Iio_prod_univ, symEdgeSet_def]

/-- For $\alpha > 1$, $\mathcal{C} = \{0\} \times \mathbb{S}^1$ is an edge state on the shared
basin boundary of $\mathcal{A}^\pm$ under $G_{0,0}$. -/
theorem isEdgeStateOn_symEdgeSet {α : ℝ} (hα : 1 < α) :
    IsEdgeStateOn (skewMap α 0 0)
      (frontier (basinOfAttraction (skewMap α 0 0) (symAttrPlusSet α))) symEdgeSet := by
  rw [frontier_basinOfAttraction_symAttrPlusSet hα]
  exact isEdgeStateOn_self (isInvariantSet_singleton_prod_univ (by simp [unforcedMap_def]))

/-! ### General unforced regime ($\sigma = 0$, $\alpha > 1$) -/

/-- Upper attractor fiber $\mathcal{A}^+_\beta = \{a^+_\beta\} \times \mathbb{S}^1$ for the
unforced system. -/
noncomputable def unforcedAttrPlusSet (α β : ℝ) : Set (ℝ × Circle2Pi) :=
  {unforcedAttrPlus α β} ×ˢ (Set.univ : Set Circle2Pi)

/-- Definitional unfolding of `unforcedAttrPlusSet`. -/
lemma unforcedAttrPlusSet_def (α β : ℝ) :
    unforcedAttrPlusSet α β = {unforcedAttrPlus α β} ×ˢ (Set.univ : Set Circle2Pi) := by rfl

@[simp, grind =]
lemma mem_unforcedAttrPlusSet_iff {α β : ℝ} {p : ℝ × Circle2Pi} :
    p ∈ unforcedAttrPlusSet α β ↔ p.1 = unforcedAttrPlus α β := by
  simp [unforcedAttrPlusSet]

/-- Lower attractor fiber $\mathcal{A}^-_\beta = \{a^-_\beta\} \times \mathbb{S}^1$ for the
unforced system. -/
noncomputable def unforcedAttrMinusSet (α β : ℝ) : Set (ℝ × Circle2Pi) :=
  {unforcedAttrMinus α β} ×ˢ (Set.univ : Set Circle2Pi)

/-- Definitional unfolding of `unforcedAttrMinusSet`. -/
lemma unforcedAttrMinusSet_def (α β : ℝ) :
    unforcedAttrMinusSet α β = {unforcedAttrMinus α β} ×ˢ (Set.univ : Set Circle2Pi) := by rfl

@[simp, grind =]
lemma mem_unforcedAttrMinusSet_iff {α β : ℝ} {p : ℝ × Circle2Pi} :
    p ∈ unforcedAttrMinusSet α β ↔ p.1 = unforcedAttrMinus α β := by
  simp [unforcedAttrMinusSet]

/-- Repelling edge-state fiber $\mathcal{C}_\beta = \{r_\beta\} \times \mathbb{S}^1$ for the
unforced system. -/
noncomputable def unforcedEdgeSet (α β : ℝ) : Set (ℝ × Circle2Pi) :=
  {unforcedRepeller α β} ×ˢ (Set.univ : Set Circle2Pi)

/-- Definitional unfolding of `unforcedEdgeSet`. -/
lemma unforcedEdgeSet_def (α β : ℝ) :
    unforcedEdgeSet α β = {unforcedRepeller α β} ×ˢ (Set.univ : Set Circle2Pi) := by rfl

@[simp, grind =]
lemma mem_unforcedEdgeSet_iff {α β : ℝ} {p : ℝ × Circle2Pi} :
    p ∈ unforcedEdgeSet α β ↔ p.1 = unforcedRepeller α β := by
  simp [unforcedEdgeSet]

@[simp]
lemma unforcedAttrPlusSet_zero (α : ℝ) : unforcedAttrPlusSet α 0 = symAttrPlusSet α := by
  simp [unforcedAttrPlusSet_def, symAttrPlusSet_def, symAttrPt_def]

@[simp]
lemma unforcedAttrMinusSet_zero (α : ℝ) : unforcedAttrMinusSet α 0 = symAttrMinusSet α := by
  simp [unforcedAttrMinusSet_def, symAttrMinusSet_def]

@[simp]
lemma unforcedEdgeSet_zero {α : ℝ} (hα : 1 < α) : unforcedEdgeSet α 0 = symEdgeSet := by
  simp [unforcedEdgeSet_def, symEdgeSet_def, unforcedRepeller_zero hα]

lemma conjInvolution_image_unforcedAttrPlusSet (α β : ℝ) :
    conjInvolution '' unforcedAttrPlusSet α (-β) = unforcedAttrMinusSet α β := by
  rw [unforcedAttrPlusSet_def, conjInvolution_image_singleton_prod_univ,
    ← unforcedAttrMinus_def, unforcedAttrMinusSet_def]

lemma conjInvolution_image_unforcedAttrMinusSet (α β : ℝ) :
    conjInvolution '' unforcedAttrMinusSet α (-β) = unforcedAttrPlusSet α β := by
  rw [unforcedAttrMinusSet_def, conjInvolution_image_singleton_prod_univ,
    ← unforcedAttrPlus_eq_neg_unforcedAttrMinus, unforcedAttrPlusSet_def]

lemma conjInvolution_image_unforcedEdgeSet {α β : ℝ} (hα : 1 < α)
    (hβ : β ∈ Set.Icc (-critParam α) (critParam α)) :
    conjInvolution '' unforcedEdgeSet α (-β) = unforcedEdgeSet α β := by
  rw [unforcedEdgeSet_def, conjInvolution_image_singleton_prod_univ, unforcedRepeller_neg hα hβ,
    neg_neg, unforcedEdgeSet_def]

/-- For $\alpha > 1$, the critical threshold $\beta^*$ is positive, the branches $a^+_\beta$,
$a^-_\beta$, and $r_\beta$ are continuous on $[-\beta^*, \infty)$, $(-\infty, \beta^*]$, and
$[-\beta^*, \beta^*]$, $a^\pm_\beta$ are strictly increasing, and $r_\beta$ is strictly
decreasing. -/
theorem unforced_branches_regularity {α : ℝ} (hα : 1 < α) :
    0 < critParam α ∧
      ContinuousOn (unforcedAttrPlus α) (Set.Ici (-critParam α)) ∧
      ContinuousOn (unforcedAttrMinus α) (Set.Iic (critParam α)) ∧
      ContinuousOn (unforcedRepeller α) (Set.Icc (-critParam α) (critParam α)) ∧
      StrictMonoOn (unforcedAttrPlus α) (Set.Ici (-critParam α)) ∧
      StrictMonoOn (unforcedAttrMinus α) (Set.Iic (critParam α)) ∧
      StrictAntiOn (unforcedRepeller α) (Set.Icc (-critParam α) (critParam α)) :=
  ⟨critParam_pos hα, continuousOn_unforcedAttrPlus hα, continuousOn_unforcedAttrMinus hα,
    continuousOn_unforcedRepeller hα, strictMonoOn_unforcedAttrPlus hα,
    strictMonoOn_unforcedAttrMinus hα, strictAntiOn_unforcedRepeller hα⟩

/-- For $\alpha > 1$ and $\beta > -\beta^*$, $\mathcal{A}^+_\beta = \{a^+_\beta\} \times
\mathbb{S}^1$ is a local attractor for $G_{\beta,0}$. -/
theorem isLocalAttractor_unforcedAttrPlusSet_sigma_zero {α β : ℝ} (hα : 1 < α)
    (hβ : -critParam α < β) :
    IsLocalAttractor (skewMap α β 0) (unforcedAttrPlusSet α β) :=
  isLocalAttractor_singleton_unforcedAttrPlus hα hβ

/-- For $\alpha > 1$ and $\beta < \beta^*$, $\mathcal{A}^-_\beta = \{a^-_\beta\} \times
\mathbb{S}^1$ is a local attractor for $G_{\beta,0}$. -/
theorem isLocalAttractor_unforcedAttrMinusSet_sigma_zero {α β : ℝ} (hα : 1 < α)
    (hβ : β < critParam α) :
    IsLocalAttractor (skewMap α β 0) (unforcedAttrMinusSet α β) := by
  rw [← conjInvolution_image_unforcedAttrPlusSet]
  exact (isLocalAttractor_conjInvolution_iff α β 0 (unforcedAttrPlusSet α (-β))).mp
    (isLocalAttractor_unforcedAttrPlusSet_sigma_zero hα (by linarith))

/-- For $\alpha > 1$ and $-\beta^* < \beta \le \beta^*$, the basin of $\mathcal{A}^+_\beta$
under $G_{\beta,0}$ is $(r_\beta, \infty) \times \mathbb{S}^1$. -/
theorem basinOfAttraction_unforcedAttrPlusSet_sigma_zero {α β : ℝ} (hα : 1 < α)
    (hβ1 : -critParam α < β) (hβ2 : β ≤ critParam α) :
    basinOfAttraction (skewMap α β 0) (unforcedAttrPlusSet α β) =
      Set.Ioi (unforcedRepeller α β) ×ˢ (Set.univ : Set Circle2Pi) :=
  basinOfAttraction_singleton_unforcedAttrPlus hα hβ1 hβ2

/-- For $\alpha > 1$ and $-\beta^* \le \beta < \beta^*$, the basin of $\mathcal{A}^-_\beta$
under $G_{\beta,0}$ is $(-\infty, r_\beta) \times \mathbb{S}^1$. -/
theorem basinOfAttraction_unforcedAttrMinusSet_sigma_zero {α β : ℝ} (hα : 1 < α)
    (hβ1 : -critParam α ≤ β) (hβ2 : β < critParam α) :
    basinOfAttraction (skewMap α β 0) (unforcedAttrMinusSet α β) =
      Set.Iio (unforcedRepeller α β) ×ˢ (Set.univ : Set Circle2Pi) := by
  rw [← conjInvolution_image_unforcedAttrPlusSet, basinOfAttraction_conjInvolution,
    basinOfAttraction_unforcedAttrPlusSet_sigma_zero hα (by linarith) (by linarith),
    unforcedRepeller_neg hα ⟨hβ1, hβ2.le⟩]
  ext ⟨x, θ⟩
  simp only [mem_image, mem_prod, mem_Ioi, mem_Iio, mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨y, θ', hy, hp⟩
    rw [conjInvolution_apply, Prod.mk.injEq] at hp
    linarith
  · intro hx
    exact ⟨-x, θ - circlePi, by linarith, by simp [conjInvolution_apply]⟩

/-- For $\alpha > 1$ and $-\beta^* < \beta \le \beta^*$, the basin boundary of
$\mathcal{A}^+_\beta$ under $G_{\beta,0}$ is $\mathcal{C}_\beta$. -/
theorem frontier_basin_unforcedAttrPlusSet_sigma_zero {α β : ℝ} (hα : 1 < α)
    (hβ1 : -critParam α < β) (hβ2 : β ≤ critParam α) :
    frontier (basinOfAttraction (skewMap α β 0) (unforcedAttrPlusSet α β)) =
      unforcedEdgeSet α β := by
  rw [basinOfAttraction_unforcedAttrPlusSet_sigma_zero hα hβ1 hβ2, frontier_Ioi_prod_univ,
    unforcedEdgeSet_def]

/-- For $\alpha > 1$ and $-\beta^* \le \beta < \beta^*$, the basin boundary of
$\mathcal{A}^-_\beta$ under $G_{\beta,0}$ is $\mathcal{C}_\beta$. -/
theorem frontier_basin_unforcedAttrMinusSet_sigma_zero {α β : ℝ} (hα : 1 < α)
    (hβ1 : -critParam α ≤ β) (hβ2 : β < critParam α) :
    frontier (basinOfAttraction (skewMap α β 0) (unforcedAttrMinusSet α β)) =
      unforcedEdgeSet α β := by
  rw [basinOfAttraction_unforcedAttrMinusSet_sigma_zero hα hβ1 hβ2, frontier_Iio_prod_univ,
    unforcedEdgeSet_def]

/-- For $\alpha > 1$ and $-\beta^* < \beta < \beta^*$, $\mathcal{C}_\beta$ is an edge state on
the shared basin boundary of $\mathcal{A}^\pm_\beta$ under $G_{\beta,0}$. -/
theorem isEdgeStateOn_unforcedEdgeSet_sigma_zero {α β : ℝ} (hα : 1 < α)
    (hβ1 : -critParam α < β) (hβ2 : β < critParam α) :
    IsEdgeStateOn (skewMap α β 0)
      (frontier (basinOfAttraction (skewMap α β 0) (unforcedAttrPlusSet α β)))
      (unforcedEdgeSet α β) := by
  rw [frontier_basin_unforcedAttrPlusSet_sigma_zero hα hβ1 hβ2.le]
  exact isEdgeStateOn_self
    (isInvariantSet_singleton_prod_univ (unforcedMap_unforcedRepeller hα ⟨hβ1.le, hβ2.le⟩))

/-- At the lower saddle-node $\beta = -\beta^*$, $\mathcal{A}^+_{-\beta^*}$ and
$\mathcal{C}_{-\beta^*}$ collide at $\{x^*\} \times \mathbb{S}^1$. -/
theorem unforcedAttrPlusSet_neg_critParam_eq_unforcedEdgeSet {α : ℝ} (hα : 1 < α) :
    unforcedAttrPlusSet α (-critParam α) = unforcedEdgeSet α (-critParam α) := by
  rw [unforcedAttrPlusSet_def, unforcedEdgeSet_def, unforcedAttrPlus_neg_critParam hα,
    unforcedRepeller_neg_critParam hα]

/-- At the lower saddle-node $\beta = -\beta^*$, $\mathcal{A}^+_{-\beta^*}$ is not a local
attractor for $G_{-\beta^*,0}$. -/
theorem not_isLocalAttractor_unforcedAttrPlusSet_neg_critParam {α : ℝ} (hα : 1 < α) :
    ¬ IsLocalAttractor (skewMap α (-critParam α) 0) (unforcedAttrPlusSet α (-critParam α)) := by
  rintro ⟨_, U, hU_nhds, _, φ, _, hφ_lim, hbound⟩
  have ha_lt : unforcedAttrMinus α (-critParam α) < critPt α :=
    (unforcedAttrMinus_lt_neg_critPt hα (by linarith [critParam_pos hα])).trans
      (by linarith [critPt_pos hα])
  have hmemA : (critPt α, (0 : Circle2Pi)) ∈ unforcedAttrPlusSet α (-critParam α) := by
    simp [unforcedAttrPlus_neg_critParam hα]
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_nhdsSet_iff_forall.mp hU_nhds (critPt α, (0 : Circle2Pi)) hmemA)
  let ε : ℝ := min (δ / 2) ((critPt α - unforcedAttrMinus α (-critParam α)) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr ha_lt))
  let x : ℝ := critPt α - ε
  have hx_U : (x, (0 : Circle2Pi)) ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
    have hdx : |x - critPt α| = ε := by
      rw [show x - critPt α = -ε by ring, abs_neg, abs_of_pos hε_pos]
    rw [hdx]
    exact max_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)) hδ_pos
  have hx_gt : unforcedAttrMinus α (-critParam α) < x := by
    have : ε ≤ (critPt α - unforcedAttrMinus α (-critParam α)) / 2 := min_le_right _ _
    linarith
  have hstep : ∀ y ∈ Set.Ioo (unforcedAttrMinus α (-critParam α)) (critPt α),
      unforcedAttrMinus α (-critParam α) < unforcedMap α (-critParam α) y ∧
        unforcedMap α (-critParam α) y < y := by
    intro y hy
    refine ⟨?_, ?_⟩
    · calc unforcedAttrMinus α (-critParam α)
          = unforcedMap α (-critParam α) (unforcedAttrMinus α (-critParam α)) :=
            (unforcedMap_unforcedAttrMinus hα (by linarith [critParam_pos hα])).symm
        _ < unforcedMap α (-critParam α) y :=
            strictMono_unforcedMap (by linarith) (-critParam α) hy.1
    · have hgap : -critParam α < fixedGap α y := by
        rcases le_or_gt y (-critPt α) with hy_le | hy_gt
        · have ha_gap : fixedGap α (unforcedAttrMinus α (-critParam α)) = -critParam α := by
            have hfix := unforcedMap_unforcedAttrMinus (β := -critParam α) hα
              (by linarith [critParam_pos hα])
            rw [unforcedMap_def] at hfix
            rw [fixedGap_def]
            linarith
          rw [← ha_gap]
          exact strictMonoOn_fixedGap_Iic hα (unforcedAttrMinus_le_neg_critPt hα _) hy_le hy.1
        · rw [← fixedGap_critPt α]
          exact strictAntiOn_fixedGap_Icc hα ⟨hy_gt.le, hy.2.le⟩
            ⟨by linarith [critPt_pos hα], le_rfl⟩ hy.2
      linarith [sub_self_eq_beta_sub_fixedGap α (-critParam α) y]
  have horb : ∀ n : ℕ,
      unforcedAttrMinus α (-critParam α) < (unforcedMap α (-critParam α))^[n] x ∧
        (unforcedMap α (-critParam α))^[n] x ≤ x := by
    intro n
    induction n with
    | zero => exact ⟨hx_gt, le_rfl⟩
    | succ k ih =>
      rw [iterate_succ_apply']
      have hk_lt : (unforcedMap α (-critParam α))^[k] x < critPt α := by linarith [ih.2]
      have hs := hstep _ ⟨ih.1, hk_lt⟩
      exact ⟨hs.1, hs.2.le.trans ih.2⟩
  have hlower : ∀ n : ℕ, ε ≤ φ n := fun n ↦ by
    have hbn := hbound (x, (0 : Circle2Pi)) hx_U n
    rw [skewMap_sigma_zero_iterate, unforcedAttrPlusSet_def, unforcedAttrPlus_neg_critParam hα,
      infDist_singleton_prod_univ] at hbn
    have hle_crit : (unforcedMap α (-critParam α))^[n] x ≤ x := (horb n).2
    have habs : ε ≤ |(unforcedMap α (-critParam α))^[n] x - critPt α| := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    exact habs.trans hbn
  have hlim_le : ε ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hφ_lim (Eventually.of_forall hlower)
  linarith

/-- For $\alpha > 1$ and $\beta < -\beta^*$, $\mathcal{A}^-_\beta$ is a global attractor for
$G_{\beta,0}$. -/
theorem isGlobalAttractor_unforcedAttrMinusSet_sigma_zero {α β : ℝ} (hα : 1 < α)
    (hβ : β < -critParam α) :
    IsGlobalAttractor (skewMap α β 0) (unforcedAttrMinusSet α β) := by
  refine ⟨isLocalAttractor_unforcedAttrMinusSet_sigma_zero hα (by linarith [critParam_pos hα]),
    Set.eq_univ_iff_forall.mpr fun p ↦ ?_⟩
  rw [unforcedAttrMinusSet_def, mem_basinOfAttraction_singleton_prod_univ_iff]
  exact tendsto_iterate_unforcedMap_of_lt_neg_critParam hα hβ p.1

/-- At the upper saddle-node $\beta = \beta^*$, $\mathcal{A}^-_{\beta^*}$ and
$\mathcal{C}_{\beta^*}$ collide at $\{-x^*\} \times \mathbb{S}^1$. -/
theorem unforcedAttrMinusSet_critParam_eq_unforcedEdgeSet {α : ℝ} (hα : 1 < α) :
    unforcedAttrMinusSet α (critParam α) = unforcedEdgeSet α (critParam α) := by
  rw [unforcedAttrMinusSet_def, unforcedEdgeSet_def, unforcedAttrMinus_critParam hα,
    unforcedRepeller_critParam hα]

/-- At the upper saddle-node $\beta = \beta^*$, $\mathcal{A}^-_{\beta^*}$ is not a local
attractor for $G_{\beta^*,0}$. -/
theorem not_isLocalAttractor_unforcedAttrMinusSet_critParam {α : ℝ} (hα : 1 < α) :
    ¬ IsLocalAttractor (skewMap α (critParam α) 0) (unforcedAttrMinusSet α (critParam α)) := by
  rw [← conjInvolution_image_unforcedAttrPlusSet, ← isLocalAttractor_conjInvolution_iff]
  exact not_isLocalAttractor_unforcedAttrPlusSet_neg_critParam hα

/-- For $\alpha > 1$ and $\beta > \beta^*$, $\mathcal{A}^+_\beta$ is a global attractor for
$G_{\beta,0}$. -/
theorem isGlobalAttractor_unforcedAttrPlusSet_sigma_zero {α β : ℝ} (hα : 1 < α)
    (hβ : critParam α < β) :
    IsGlobalAttractor (skewMap α β 0) (unforcedAttrPlusSet α β) := by
  refine ⟨isLocalAttractor_unforcedAttrPlusSet_sigma_zero hα (by linarith [critParam_pos hα]),
    Set.eq_univ_iff_forall.mpr fun p ↦ ?_⟩
  rw [unforcedAttrPlusSet_def, mem_basinOfAttraction_singleton_prod_univ_iff]
  exact tendsto_iterate_unforcedMap_of_gt_critParam hα hβ p.1

/-! ### Fiber Lyapunov exponent signs for unforced invariant measures ($\sigma = 0$) -/

/-- For $\alpha > 1$, the fiber Lyapunov exponent of $\delta_{x_0} \otimes \mathbb{P}$ is
negative iff $|x_0| > x^*$. -/
theorem fiberLE_dirac_prod_lt_zero_iff {α x₀ : ℝ} (hα : 1 < α) :
    fiberLE α ((Measure.dirac x₀).prod circleProbMeasure) < 0 ↔ critPt α < |x₀| := by
  rw [fiberLE_dirac_prod_eq, Real.log_neg_iff (fiberDeriv_pos (by linarith) x₀),
    fiberDeriv_lt_one_iff hα]

/-- For $\alpha > 1$, the fiber Lyapunov exponent of $\delta_{x_0} \otimes \mathbb{P}$ is
positive iff $|x_0| < x^*$. -/
theorem fiberLE_dirac_prod_pos_iff {α x₀ : ℝ} (hα : 1 < α) :
    0 < fiberLE α ((Measure.dirac x₀).prod circleProbMeasure) ↔ |x₀| < critPt α := by
  rw [fiberLE_dirac_prod_eq, Real.log_pos_iff (fiberDeriv_pos (by linarith) x₀).le,
    one_lt_fiberDeriv_iff hα]

/-- For $\alpha > 1$, the fiber Lyapunov exponent of $\delta_{x_0} \otimes \mathbb{P}$
vanishes iff $|x_0| = x^*$. -/
theorem fiberLE_dirac_prod_eq_zero_iff {α x₀ : ℝ} (hα : 1 < α) :
    fiberLE α ((Measure.dirac x₀).prod circleProbMeasure) = 0 ↔ |x₀| = critPt α := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((fiberLE_dirac_prod_pos_iff hα).mpr hlt).ne' h
    · exact ((fiberLE_dirac_prod_lt_zero_iff hα).mpr hgt).ne h
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((fiberLE_dirac_prod_lt_zero_iff hα).mp hlt).ne' h
    · exact ((fiberLE_dirac_prod_pos_iff hα).mp hgt).ne h

/-- For $\alpha > 1$ and $\beta > -\beta^*$, the fiber Lyapunov exponent along
$\mathcal{A}^+_\beta$ is strictly negative. -/
theorem fiberLE_dirac_unforcedAttrPlus_neg {α β : ℝ} (hα : 1 < α) (hβ : -critParam α < β) :
    fiberLE α ((Measure.dirac (unforcedAttrPlus α β)).prod circleProbMeasure) < 0 := by
  rw [fiberLE_dirac_prod_lt_zero_iff hα]
  exact (critPt_lt_unforcedAttrPlus hα hβ).trans_le (le_abs_self _)

/-- For $\alpha > 1$ and $\beta < \beta^*$, the fiber Lyapunov exponent along
$\mathcal{A}^-_\beta$ is strictly negative. -/
theorem fiberLE_dirac_unforcedAttrMinus_neg {α β : ℝ} (hα : 1 < α) (hβ : β < critParam α) :
    fiberLE α ((Measure.dirac (unforcedAttrMinus α β)).prod circleProbMeasure) < 0 := by
  rw [fiberLE_dirac_prod_lt_zero_iff hα]
  have hlt := unforcedAttrMinus_lt_neg_critPt hα hβ
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- At the upper saddle-node coordinate $x^*$, the fiber Lyapunov exponent of
$\delta_{x^*} \otimes \mathbb{P}$ is $0$. -/
theorem fiberLE_dirac_critPt_eq_zero {α : ℝ} (hα : 1 < α) :
    fiberLE α ((Measure.dirac (critPt α)).prod circleProbMeasure) = 0 := by
  rw [fiberLE_dirac_prod_eq_zero_iff hα, abs_of_pos (critPt_pos hα)]

/-- At the lower saddle-node coordinate $-x^*$, the fiber Lyapunov exponent of
$\delta_{-x^*} \otimes \mathbb{P}$ is $0$. -/
theorem fiberLE_dirac_neg_critPt_eq_zero {α : ℝ} (hα : 1 < α) :
    fiberLE α ((Measure.dirac (-critPt α)).prod circleProbMeasure) = 0 := by
  rw [fiberLE_dirac_prod_eq_zero_iff hα, abs_neg, abs_of_pos (critPt_pos hα)]

/-- At $\beta = -\beta^*$, the fiber Lyapunov exponent at the saddle-node $(x^*, -\beta^*)$ is
$0$. -/
theorem fiberLE_dirac_unforcedAttrPlus_neg_critParam_eq_zero {α : ℝ} (hα : 1 < α) :
    fiberLE α ((Measure.dirac (unforcedAttrPlus α (-critParam α))).prod circleProbMeasure) =
      0 := by
  simpa [unforcedAttrPlus_neg_critParam hα] using fiberLE_dirac_critPt_eq_zero hα

/-- At $\beta = \beta^*$, the fiber Lyapunov exponent at the saddle-node $(-x^*, \beta^*)$ is
$0$. -/
theorem fiberLE_dirac_unforcedAttrMinus_critParam_eq_zero {α : ℝ} (hα : 1 < α) :
    fiberLE α ((Measure.dirac (unforcedAttrMinus α (critParam α))).prod circleProbMeasure) =
      0 := by
  simpa [unforcedAttrMinus_critParam hα] using fiberLE_dirac_neg_critPt_eq_zero hα

/-- For $\alpha > 1$ and $|\beta| < \beta^*$, the fiber Lyapunov exponent along the repelling
edge state $\mathcal{C}_\beta$ is strictly positive. -/
theorem fiberLE_dirac_unforcedRepeller_pos {α β : ℝ} (hα : 1 < α)
    (hβ1 : -critParam α < β) (hβ2 : β < critParam α) :
    0 < fiberLE α ((Measure.dirac (unforcedRepeller α β)).prod circleProbMeasure) := by
  rw [fiberLE_dirac_prod_pos_iff hα]
  exact abs_lt.mpr ⟨neg_critPt_lt_unforcedRepeller hα hβ1.le hβ2,
    unforcedRepeller_lt_critPt hα hβ1 hβ2.le⟩

end Papers.arxiv_2405_11680
