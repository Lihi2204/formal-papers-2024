module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoxi Liu, Mattia Magnabosco, Yicheng Xia,
   "On the existence of $L^p$-Optimal Transport maps for norms on $\mathbb{R}^N$",
   arXiv:2410.22576 (v1), https://arxiv.org/abs/2410.22576v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22576.CylinderLike
public import Papers.arxiv_2410_22576.SecondaryVariational
public import Papers.arxiv_2410_22576.StrictConvexity

/-!
# Section 5: Proof of the Main Result (Theorem 5.1, Corollary 5.2, and Remark 5.3)

This module formalizes Section 5 (`\section{Proof of the main result}`, `main.tex` lines 578–693)
of Guoxi Liu, Mattia Magnabosco, and Yicheng Xia, *On the existence of $L^p$-Optimal Transport maps
for norms on $\mathbb{R}^N$* (`arXiv:2410.22576v1`).

## Main declarations

- **Composition with strictly convex functions and diagonal concentration**:
  `strictMonoOn_of_monotoneOn_of_strictConvexOn`, `convexOn_comp_of_monotoneOn`,
  `mem_strictConvexitySet_comp_of_ne`, `measure_exists_mem_support_shiftedCondKernel_ne_eq_zero`,
  `shiftedPairMeasure_ne_comp_eq_zero`, `subsingleton_support_of_prod_offDiag_eq_zero`, and
  `isInducedByMap_of_shiftedPairMeasure_offDiag_eq_zero`.
- **Lebesgue density contradiction**: `inner_sub_gt_half_norm_sq_of_mem_ball`,
  `dist_sq_shift_add_lt`,
  `measure_pos_shiftedCondKernel_inter_eq_zero_of_isSecondOrderCyclicallyMonotone`, and
  `shiftedPairMeasure_prod_eq_zero_of_isSecondOrderCyclicallyMonotone`.
- **Main uniqueness and Monge map theorems**:
  `isInducedByMap_of_isSecondOrderCyclicallyMonotone_of_isPartitionCylinderLike`,
  `existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isPartitionCylinderLike`,
  `existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLike`,
  `existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLike_of_hasFiniteMoment_two`,
  `existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLike_of_isCompact_support`,
  `exists_isKantorovichOptimalTransportMap_of_isCylinderLike`,
  `existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLikeNorm_rpow`,
  `existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLikeNorm_rpow_of_two_le`,
  `exists_isKantorovichOptimalTransportMap_of_isCylinderLikeNorm_rpow`, and
  `exists_isKantorovichOptimalTransportMap_of_isCylinderLikeNorm_rpow_of_two_le`.

## Source correspondence

- **Section 5 (`main.tex` lines 582–665, Theorem 5.1 `\label{theorem: CylinderLike}`)**:
  `existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLike` (and its finite second
  moment and compact support forms) and `exists_isKantorovichOptimalTransportMap_of_isCylinderLike`.
- **Section 5 (`main.tex` lines 672–675, Corollary 5.2
  `\label{cor: cylinderLikeMainApplication}`)**:
  `existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLikeNorm_rpow`,
  `existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLikeNorm_rpow_of_two_le`,
  `exists_isKantorovichOptimalTransportMap_of_isCylinderLikeNorm_rpow`, and
  `exists_isKantorovichOptimalTransportMap_of_isCylinderLikeNorm_rpow_of_two_le`.
- **Section 5 (`main.tex` lines 678–688, Remark 5.3)**:
  `existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isPartitionCylinderLike` and
  `exists_isKantorovichOptimalTransportMap_of_isPartitionCylinderLike`.

## Formalization Notes

- Unamended Theorem 5.1 and Corollary 5.2 ($1 < p < 2$) omit finiteness of the secondary Euclidean
  cost on $\Pi_1(\mu, \nu)$. The theorems here enforce the sharp finite-secondary-cost,
  finite-second-moment, compact-support, and $2 \le p < \infty$ conditions; see
  `Papers/arxiv_2410_22576/Counterexample.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22576

/-! ### 1. Convexity, Strict Monotonicity, and Strict Convexity Set of $h = f \circ g$ -/

/-- A function $f : [0, \infty) \to \mathbb{R}$ that is non-decreasing (`MonotoneOn f (Ici 0)`)
and strictly convex on $[0, \infty)$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_of_monotoneOn_of_strictConvexOn {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Ici 0)) (hf_strict : StrictConvexOn ℝ (Ici 0) f) :
    StrictMonoOn f (Ici 0) := by
  intro a ha b hb hab
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  let m : ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hm : m ∈ Ici (0 : ℝ) := convex_Ici 0 ha hb hhalf.le hhalf.le hsum
  have hfa_le : f a ≤ f m := hf_mono ha hm (by dsimp [m]; linarith)
  have hfm_lt : f m < (1 / 2 : ℝ) * f a + (1 / 2 : ℝ) * f b := by
    simpa only [m, smul_eq_mul] using hf_strict.2 ha hb hab.ne hhalf hhalf hsum
  linarith

/-- If $f : [0, \infty) \to \mathbb{R}$ is non-decreasing and convex on $[0, \infty)$ and
$g : \mathbb{R}^N \to [0, \infty)$ is convex and non-negative, then $h = f \circ g$ is convex on
$\mathbb{R}^N$. -/
theorem convexOn_comp_of_monotoneOn {N : ℕ} {f : ℝ → ℝ} {g : Euclid N → ℝ}
    (hf_mono : MonotoneOn f (Ici 0)) (hf_cvx : ConvexOn ℝ (Ici 0) f)
    (hg_cvx : ConvexOn ℝ univ g) (hg_nn : ∀ x, 0 ≤ g x) :
    ConvexOn ℝ univ (fun x : Euclid N ↦ f (g x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb : a • g x + b • g y ∈ Ici (0 : ℝ) := convex_Ici 0 (hg_nn x) (hg_nn y) ha hb hab
  exact (hf_mono (hg_nn _) hcomb (hg_cvx.2 trivial trivial ha hb hab)).trans
    (hf_cvx.2 (hg_nn x) (hg_nn y) ha hb hab)

/-- If $f : [0, \infty) \to \mathbb{R}$ is non-decreasing and strictly convex on
$[0, \infty)$ and $g : \mathbb{R}^N \to [0, \infty)$ is convex and non-negative, then every
pair $(x, y) \in \mathbb{R}^N \times \mathbb{R}^N$ with $g(x) \neq g(y)$ belongs to
$H_{f \circ g}$. -/
theorem mem_strictConvexitySet_comp_of_ne {N : ℕ} {f : ℝ → ℝ} {g : Euclid N → ℝ}
    (hf_mono : MonotoneOn f (Ici 0)) (hf_strict : StrictConvexOn ℝ (Ici 0) f)
    (hg_cvx : ConvexOn ℝ univ g) (hg_nn : ∀ x, 0 ≤ g x) {x y : Euclid N} (hne : g x ≠ g y) :
    (x, y) ∈ strictConvexitySet (fun z : Euclid N ↦ f (g z)) := by
  rw [mk_mem_strictConvexitySet_iff]; intro t ht
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hsum : t + (1 - t) = 1 := add_sub_cancel t 1
  have hcomb : t • g x + (1 - t) • g y ∈ Ici (0 : ℝ) :=
    convex_Ici 0 (hg_nn x) (hg_nn y) ht.1.le ht1.le hsum
  have h1 := hf_mono (hg_nn _) hcomb (hg_cvx.2 trivial trivial ht.1.le ht1.le hsum)
  have h2 : f (t • g x + (1 - t) • g y) < t * f (g x) + (1 - t) * f (g y) := by
    simpa only [smul_eq_mul] using hf_strict.2 (hg_nn x) (hg_nn y) hne ht.1 ht1 hsum
  exact h1.trans_lt h2

/-- Let $f : [0, \infty) \to [0, \infty)$ be non-decreasing and strictly convex, let
$g : \mathbb{R}^N \to [0, \infty)$ be convex and non-negative, and let
$\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ satisfy $\mu \ll \mathscr{L}^N$ and finite transport
cost for $c(x, y) = f(g(y - x))$. Then for any optimal plan $\pi \in \Pi_1(\mu, \nu)$ and
$\mu$-almost every $z \in \mathbb{R}^N$, the support of $\tilde{\pi}_z$ contains no pair $x, y$
with $g(x) \neq g(y)$. -/
theorem measure_exists_mem_support_shiftedCondKernel_ne_eq_zero {N : ℕ}
    {f : ℝ → ℝ} {g : Euclid N → ℝ} (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    (hf_mono : MonotoneOn f (Ici 0)) (hf_strict : StrictConvexOn ℝ (Ici 0) f)
    (hg_cvx : ConvexOn ℝ univ g) (hg_nn : ∀ x, 0 ≤ g x)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν ≠ ∞)
    {π : Measure (Euclid N × Euclid N)} [IsFiniteMeasure π]
    (hπ : π ∈ optimalPlans (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν) :
    μ {z : Euclid N | ∃ x ∈ (shiftedCondKernel π z).support,
      ∃ y ∈ (shiftedCondKernel π z).support, g x ≠ g y} = 0 := by
  have hh_cvx := convexOn_comp_of_monotoneOn hf_mono hf_strict.convexOn hg_cvx hg_nn
  have hsub : {z : Euclid N | ∃ x ∈ (shiftedCondKernel π z).support,
        ∃ y ∈ (shiftedCondKernel π z).support, g x ≠ g y} ⊆
      {z : Euclid N | ∃ x ∈ (shiftedCondKernel π z).support,
        ∃ y ∈ (shiftedCondKernel π z).support,
          (x, y) ∈ strictConvexitySet (fun w : Euclid N ↦ f (g w))} :=
    fun _ ⟨x, hx, y, hy, hne⟩ ↦
      ⟨x, hx, y, hy, mem_strictConvexitySet_comp_of_ne hf_mono hf_strict hg_cvx hg_nn hne⟩
  exact measure_mono_null hsub
    (measure_exists_mem_support_shiftedCondKernel_strictConvexitySet_eq_zero
      hh_cvx (fun z ↦ hf_nn (g z) (hg_nn z)) hμ hfin hπ)

/-- Let $f : [0, \infty) \to [0, \infty)$ be non-decreasing and strictly convex, let
$g : \mathbb{R}^N \to [0, \infty)$ be convex and non-negative, and let
$\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ satisfy $\mu \ll \mathscr{L}^N$ and finite transport
cost for $c(x, y) = f(g(y - x))$. Then for any optimal plan $\pi \in \Pi_1(\mu, \nu)$, the
correlation measure $\gamma$ assigns zero measure to
$L = \{(x, y) \in \mathbb{R}^N \times \mathbb{R}^N \colon g(x) \neq g(y)\}$. -/
theorem shiftedPairMeasure_ne_comp_eq_zero {N : ℕ}
    {f : ℝ → ℝ} {g : Euclid N → ℝ} (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    (hf_mono : MonotoneOn f (Ici 0)) (hf_strict : StrictConvexOn ℝ (Ici 0) f)
    (hg_cvx : ConvexOn ℝ univ g) (hg_nn : ∀ x, 0 ≤ g x)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν ≠ ∞)
    {π : Measure (Euclid N × Euclid N)} [IsFiniteMeasure π]
    (hπ : π ∈ optimalPlans (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν) :
    shiftedPairMeasure μ π {p : Euclid N × Euclid N | g p.1 ≠ g p.2} = 0 := by
  have hh_cvx := convexOn_comp_of_monotoneOn hf_mono hf_strict.convexOn hg_cvx hg_nn
  refine measure_mono_null (fun ⟨x, y⟩ hne ↦
    mem_strictConvexitySet_comp_of_ne hf_mono hf_strict hg_cvx hg_nn hne) ?_
  exact shiftedPairMeasure_strictConvexitySet_eq_zero
    hh_cvx (fun z ↦ hf_nn (g z) (hg_nn z)) hμ hfin hπ

/-! ### 2. Off-Diagonal Vanishing of $\gamma$ Implies Map-Induction -/

/-- If the product measure $\rho \times \rho$ of a finite Borel measure $\rho$ on $\mathbb{R}^N$
assigns zero mass to the off-diagonal $\{(x, y) \colon x \neq y\}$, then the support of $\rho$
contains at most one point. -/
theorem subsingleton_support_of_prod_offDiag_eq_zero {N : ℕ}
    (ρ : Measure (Euclid N)) [IsFiniteMeasure ρ]
    (h0 : (ρ.prod ρ) {p : Euclid N × Euclid N | p.1 ≠ p.2} = 0) :
    ρ.support.Subsingleton := by
  intro x hx y hy; by_contra hne
  let r : ℝ := dist x y / 2
  have hr0 : 0 < r := half_pos (dist_pos.mpr hne)
  have hx_pos : 0 < ρ (Metric.ball x r) := (Measure.mem_support_iff_forall x).mp hx _
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))
  have hy_pos : 0 < ρ (Metric.ball y r) := (Measure.mem_support_iff_forall y).mp hy _
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))
  have hsub : Metric.ball x r ×ˢ Metric.ball y r ⊆ {p : Euclid N × Euclid N | p.1 ≠ p.2} := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩ (rfl : u = v)
    have h1 : dist u x < r := Metric.mem_ball.mp hu
    have h2 : dist u y < r := Metric.mem_ball.mp hv
    have h3 : dist x y ≤ dist u x + dist u y := by rw [dist_comm u x]; exact dist_triangle x u y
    dsimp [r] at h1 h2; linarith
  have hprod_zero := measure_mono_null hsub h0
  rw [Measure.prod_prod, mul_eq_zero] at hprod_zero
  exact hprod_zero.elim hx_pos.ne' hy_pos.ne'

/-- If $\gamma = \int (\tilde{\pi}_z \times \tilde{\pi}_z) \, \mathrm{d}\mu(z)$ is concentrated on
the diagonal $\{(x, y) \in \mathbb{R}^N \times \mathbb{R}^N \colon x = y\}$, then the coupling
$\pi$ is induced by a measurable map. -/
theorem isInducedByMap_of_shiftedPairMeasure_offDiag_eq_zero {N : ℕ}
    {μ ν : Measure (Euclid N)} {π : Measure (Euclid N × Euclid N)} [IsFiniteMeasure π]
    (hπ : TauCeti.IsCoupling π μ ν)
    (h0 : shiftedPairMeasure μ π {p : Euclid N × Euclid N | p.1 ≠ p.2} = 0) :
    IsInducedByMap μ π := by
  have hmeas_ne : MeasurableSet {p : Euclid N × Euclid N | p.1 ≠ p.2} :=
    (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
  have hm : Measurable (fun z : Euclid N ↦
      ((shiftedCondKernel π z).prod (shiftedCondKernel π z)) {p | p.1 ≠ p.2}) :=
    (Measure.measurable_coe hmeas_ne).comp (measurable_shiftedCondKernel_prod π)
  rw [shiftedPairMeasure_apply μ π hmeas_ne, lintegral_eq_zero_iff hm] at h0
  refine isInducedByMap_of_ae_subsingleton_support_shiftedCondKernel hπ ?_
  filter_upwards [h0] with z hz using subsingleton_support_of_prod_offDiag_eq_zero _ hz

/-! ### 3. Inner Product Bound, Euclidean Distance Decrease, and Lebesgue Density Contradiction -/

/-- If $\bar{x} \neq \bar{y}$ and $\delta \le \|\bar{x} - \bar{y}\| / 4$, then for all
$x \in B_\delta(\bar{x})$ and $y \in B_\delta(\bar{y})$,
$\langle \bar{x} - \bar{y}, x - y \rangle > \|\bar{x} - \bar{y}\|^2 / 2$. -/
theorem inner_sub_gt_half_norm_sq_of_mem_ball {N : ℕ} {xbar ybar x y : Euclid N}
    (hne : xbar ≠ ybar) {δ : ℝ} (hδ : δ ≤ ‖xbar - ybar‖ / 4)
    (hx : x ∈ Metric.ball xbar δ) (hy : y ∈ Metric.ball ybar δ) :
    ‖xbar - ybar‖ ^ 2 / 2 < ⟪xbar - ybar, x - y⟫ := by
  let vbar : Euclid N := xbar - ybar
  have hv_pos : 0 < ‖vbar‖ := norm_sub_pos_iff.mpr hne
  have hx_lt : ‖x - xbar‖ < ‖vbar‖ / 4 :=
    (by simpa [Metric.mem_ball, dist_eq_norm] using hx : ‖x - xbar‖ < δ).trans_le hδ
  have hy_lt : ‖y - ybar‖ < ‖vbar‖ / 4 :=
    (by simpa [Metric.mem_ball, dist_eq_norm] using hy : ‖y - ybar‖ < δ).trans_le hδ
  have hdecomp : x - y = vbar + (x - xbar) - (y - ybar) := by dsimp [vbar]; abel
  have hinner_eq : ⟪vbar, x - y⟫ = ‖vbar‖ ^ 2 + ⟪vbar, x - xbar⟫ - ⟪vbar, y - ybar⟫ := by
    rw [hdecomp, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq]
  have h1 := neg_le_of_abs_le (abs_real_inner_le_norm vbar (x - xbar))
  have h2 := (le_abs_self _).trans (abs_real_inner_le_norm vbar (y - ybar))
  have h3 := mul_lt_mul_of_pos_left hx_lt hv_pos
  have h4 := mul_lt_mul_of_pos_left hy_lt hv_pos
  linarith

/-- For $z, x, y, \bar{v} \in \mathbb{R}^N$ and $\varepsilon \in (0, 1 / 2]$, if
$\langle \bar{v}, x - y \rangle > \|\bar{v}\|^2 / 2$, then
$$d_{eu}^2(z + \varepsilon \bar{v}, z + x) + d_{eu}^2(z, z + \varepsilon \bar{v} + y) <
  d_{eu}^2(z, z + x) + d_{eu}^2(z + \varepsilon \bar{v}, z + \varepsilon \bar{v} + y).$$ -/
theorem dist_sq_shift_add_lt {N : ℕ} {z x y vbar : Euclid N} {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (hinner : ‖vbar‖ ^ 2 / 2 < ⟪vbar, x - y⟫) :
    dist (z + ε • vbar) (z + x) ^ 2 + dist z (z + ε • vbar + y) ^ 2 <
      dist z (z + x) ^ 2 + dist (z + ε • vbar) (z + ε • vbar + y) ^ 2 := by
  have hd1 : dist (z + ε • vbar) (z + x) = ‖x - ε • vbar‖ := by
    rw [dist_comm, dist_eq_norm]; congr 1; abel
  have hd2 : dist z (z + ε • vbar + y) = ‖y + ε • vbar‖ := by
    rw [dist_comm, dist_eq_norm]; congr 1; abel
  have hd3 : dist z (z + x) = ‖x‖ := by rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
  have hd4 : dist (z + ε • vbar) (z + ε • vbar + y) = ‖y‖ := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
  rw [hd1, hd2, hd3, hd4, norm_sub_sq_real, norm_add_sq_real,
    inner_smul_right, inner_smul_right, real_inner_comm vbar x, real_inner_comm vbar y,
    norm_smul, Real.norm_of_nonneg hε0.le, mul_pow]
  have hsub : ⟪vbar, x⟫ - ⟪vbar, y⟫ = ⟪vbar, x - y⟫ := (inner_sub_right vbar x y).symm
  have hle : ε * ‖vbar‖ ^ 2 ≤ ‖vbar‖ ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right hε (sq_nonneg ‖vbar‖); linarith
  nlinarith

/-- One-sided convex interpolation for directional shifts: if $g$ is convex on $\mathbb{R}^N$,
$0 < \eta \le \epsilon$, and $g(x + \epsilon v) \le g(x)$, then $g(x + \eta v) \le g(x)$. -/
private lemma le_add_smul_of_convexOn {N : ℕ} {g : Euclid N → ℝ}
    (hg : ConvexOn ℝ univ g) {x v : Euclid N} {ε η : ℝ}
    (hη0 : 0 < η) (hηε : η ≤ ε) (hle : g (x + ε • v) ≤ g x) :
    g (x + η • v) ≤ g x := by
  have hε0 : 0 < ε := hη0.trans_le hηε
  let t : ℝ := η / ε
  have ht0 : 0 ≤ t := div_nonneg hη0.le hε0.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hε0).mpr hηε)
  have hcomb : (1 - t) • x + t • (x + ε • v) = x + η • v := by
    rw [smul_add, sub_smul, one_smul, ← smul_assoc, smul_eq_mul, div_mul_cancel₀ η hε0.ne']; abel
  have hcvx := hg.2 (x := x) (y := x + ε • v) trivial trivial ht1 ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hcvx; rw [hcomb] at hcvx; nlinarith

/-- Let $f : [0, \infty) \to \mathbb{R}$ be strictly increasing on $[0, \infty)$ and
$g : \mathbb{R}^N \to [0, \infty)$ be convex and non-negative. If $\mu \ll \mathscr{L}^N$ and a
coupling $\pi \in \mathsf{Adm}(\mu, \nu)$ is concentrated on a Borel set $\Gamma$ satisfying
second-order cyclical monotonicity for $c(x, y) = f(g(y - x))$, then for any Borel sets
$B_1, B_2 \subseteq \mathbb{R}^N$, vector $\bar{v} \in \mathbb{R}^N$, and $\epsilon > 0$
such that $g(x - \epsilon \bar{v}) \le g(x)$ on $B_1$, $g(y + \epsilon \bar{v}) \le g(y)$
on $B_2$, and $\langle \bar{v}, x - y \rangle > \|\bar{v}\|^2 / 2$ on $B_1 \times B_2$,
the set $F = \{z \in \mathbb{R}^N \colon \tilde{\pi}_z(B_1) > 0 \wedge \tilde{\pi}_z(B_2) > 0\}$
has $\mu(F) = 0$. -/
theorem measure_pos_shiftedCondKernel_inter_eq_zero_of_isSecondOrderCyclicallyMonotone {N : ℕ}
    {f : ℝ → ℝ} {g : Euclid N → ℝ}
    (hf_mono : StrictMonoOn f (Ici 0)) (hg_cvx : ConvexOn ℝ univ g) (hg_nn : ∀ x, 0 ≤ g x)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] (hμ : μ ≪ (volume : Measure (Euclid N)))
    {π : Measure (Euclid N × Euclid N)} [IsFiniteMeasure π] (hπ : TauCeti.IsCoupling π μ ν)
    {Γ : Set (Euclid N × Euclid N)} (hΓm : MeasurableSet Γ)
    (hΓc : IsSecondOrderCyclicallyMonotone (fun z ↦ f (g (z.2 - z.1))) Γ) (hπΓ : π Γᶜ = 0)
    {B₁ B₂ : Set (Euclid N)} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    {vbar : Euclid N} {ε : ℝ} (hε : 0 < ε)
    (hg₁ : ∀ x ∈ B₁, g (x - ε • vbar) ≤ g x) (hg₂ : ∀ y ∈ B₂, g (y + ε • vbar) ≤ g y)
    (hinner : ∀ x ∈ B₁, ∀ y ∈ B₂, ‖vbar‖ ^ 2 / 2 < ⟪vbar, x - y⟫) :
    μ {z : Euclid N | 0 < shiftedCondKernel π z B₁ ∧ 0 < shiftedCondKernel π z B₂} = 0 := by
  let F : Set (Euclid N) :=
    {z : Euclid N | 0 < shiftedCondKernel π z B₁ ∧ 0 < shiftedCondKernel π z B₂}
  let G : Set (Euclid N) :=
    {z : Euclid N | 0 < shiftedCondKernel π z (B₁ ∩ {u | (z, z + u) ∈ Γ}) ∧
      0 < shiftedCondKernel π z (B₂ ∩ {u | (z, z + u) ∈ Γ})}
  have hGm : MeasurableSet G :=
    (measurableSet_lt measurable_const (measurable_shiftedCondKernel_inter_section π hB₁ hΓm)).inter
      (measurableSet_lt measurable_const (measurable_shiftedCondKernel_inter_section π hB₂ hΓm))
  have haeΓ : ∀ᵐ z ∂μ, ∀ᵐ w ∂(π.condKernel z), (z, w) ∈ Γ := by
    have hπ_ae : ∀ᵐ p ∂π, p ∈ Γ := ae_iff.mpr hπΓ
    rw [← hπ.compProd_condKernel] at hπ_ae; exact Measure.ae_ae_of_ae_compProd hπ_ae
  have hFG : F ≤ᵐ[μ] G := by
    filter_upwards [haeΓ] with z hz hFz
    have hcompl_zero : shiftedCondKernel π z {u | (z, z + u) ∈ Γ}ᶜ = 0 := by
      rw [shiftedCondKernel_apply_preimage]
      exact measure_mono_null (fun w hw ↦ by simpa [add_sub_cancel] using hw) (ae_iff.mp hz)
    have hinter_eq (B : Set (Euclid N)) :
        shiftedCondKernel π z (B ∩ {u | (z, z + u) ∈ Γ}) = shiftedCondKernel π z B := by
      refine le_antisymm (measure_mono inter_subset_left) ?_
      calc shiftedCondKernel π z B
          ≤ shiftedCondKernel π z (B ∩ {u | (z, z + u) ∈ Γ}) +
              shiftedCondKernel π z {u | (z, z + u) ∈ Γ}ᶜ := by
            refine (measure_mono fun u hu ↦ ?_).trans (measure_union_le _ _)
            by_cases huΓ : (z, z + u) ∈ Γ
            · exact Or.inl ⟨hu, huΓ⟩
            · exact Or.inr huΓ
        _ = shiftedCondKernel π z (B ∩ {u | (z, z + u) ∈ Γ}) := by rw [hcompl_zero, add_zero]
    change 0 < shiftedCondKernel π z (B₁ ∩ {u | (z, z + u) ∈ Γ}) ∧
      0 < shiftedCondKernel π z (B₂ ∩ {u | (z, z + u) ∈ Γ})
    rwa [hinter_eq B₁, hinter_eq B₂]
  suffices hG0 : μ G = 0 from measure_mono_null_ae hFG hG0
  by_contra hGpos
  have hGvol : 0 < volume G := pos_iff_ne_zero.mpr fun h0 ↦ hGpos (hμ h0)
  obtain ⟨zbar, -, z, ⟨hzG, -⟩, η, ⟨hη0, hη_lt⟩, hz'G, -⟩ :=
    exists_densityPoint_and_shift_mem_inter_ball hGm.nullMeasurableSet hGvol
      zero_lt_one vbar (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2))
  have hηε : η ≤ ε := hη_lt.le.trans (min_le_left _ _)
  have hη_half : η ≤ 1 / 2 := hη_lt.le.trans (min_le_right _ _)
  obtain ⟨x, hxB₁, hzxΓ⟩ := nonempty_of_measure_ne_zero hzG.1.ne'
  obtain ⟨y, hyB₂, hzyΓ⟩ := nonempty_of_measure_ne_zero hz'G.2.ne'
  have hgx : g (x - η • vbar) ≤ g x := by
    have h1 := hg₁ x hxB₁; rw [sub_eq_add_neg, ← smul_neg] at h1 ⊢
    exact le_add_smul_of_convexOn hg_cvx hη0 hηε h1
  have hgy : g (y + η • vbar) ≤ g y := le_add_smul_of_convexOn hg_cvx hη0 hηε (hg₂ y hyB₂)
  have hfx : f (g (x - η • vbar)) ≤ f (g x) := hf_mono.monotoneOn (hg_nn _) (hg_nn _) hgx
  have hfy : f (g (y + η • vbar)) ≤ f (g y) := hf_mono.monotoneOn (hg_nn _) (hg_nn _) hgy
  have h1 : (z + x) - z = x := add_sub_cancel_left z x
  have h2 : (z + η • vbar + y) - (z + η • vbar) = y := add_sub_cancel_left (z + η • vbar) y
  have h3 : (z + η • vbar + y) - z = y + η • vbar := by abel
  have h4 : (z + x) - (z + η • vbar) = x - η • vbar := by abel
  have hprim := hΓc.primary_le hzxΓ hzyΓ; dsimp at hprim
  have hprim' : f (g x) + f (g y) ≤ f (g (y + η • vbar)) + f (g (x - η • vbar)) := by
    simpa only [h1, h2, h3, h4] using hprim
  have heq : f (g ((z + x) - z)) + f (g ((z + η • vbar + y) - (z + η • vbar))) =
      f (g ((z + η • vbar + y) - z)) + f (g ((z + x) - (z + η • vbar))) := by
    rw [h1, h2, h3, h4]; linarith
  have hsec := hΓc.secondary_le hzxΓ hzyΓ heq
  have hdist_lt := dist_sq_shift_add_lt (z := z) hη0 hη_half (hinner x hxB₁ y hyB₂)
  linarith

/-- Under the hypotheses of
`measure_pos_shiftedCondKernel_inter_eq_zero_of_isSecondOrderCyclicallyMonotone`,
the correlation measure $\gamma$ assigns zero measure to $B_1 \times B_2$. -/
theorem shiftedPairMeasure_prod_eq_zero_of_isSecondOrderCyclicallyMonotone {N : ℕ}
    {f : ℝ → ℝ} {g : Euclid N → ℝ}
    (hf_mono : StrictMonoOn f (Ici 0)) (hg_cvx : ConvexOn ℝ univ g) (hg_nn : ∀ x, 0 ≤ g x)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] (hμ : μ ≪ (volume : Measure (Euclid N)))
    {π : Measure (Euclid N × Euclid N)} [IsFiniteMeasure π] (hπ : TauCeti.IsCoupling π μ ν)
    {Γ : Set (Euclid N × Euclid N)} (hΓm : MeasurableSet Γ)
    (hΓc : IsSecondOrderCyclicallyMonotone (fun z ↦ f (g (z.2 - z.1))) Γ) (hπΓ : π Γᶜ = 0)
    {B₁ B₂ : Set (Euclid N)} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    {vbar : Euclid N} {ε : ℝ} (hε : 0 < ε)
    (hg₁ : ∀ x ∈ B₁, g (x - ε • vbar) ≤ g x) (hg₂ : ∀ y ∈ B₂, g (y + ε • vbar) ≤ g y)
    (hinner : ∀ x ∈ B₁, ∀ y ∈ B₂, ‖vbar‖ ^ 2 / 2 < ⟪vbar, x - y⟫) :
    shiftedPairMeasure μ π (B₁ ×ˢ B₂) = 0 := by
  have hF := measure_pos_shiftedCondKernel_inter_eq_zero_of_isSecondOrderCyclicallyMonotone
    hf_mono hg_cvx hg_nn hμ hπ hΓm hΓc hπΓ hB₁ hB₂ hε hg₁ hg₂ hinner
  have hm : Measurable (fun z : Euclid N ↦
      shiftedCondKernel π z B₁ * shiftedCondKernel π z B₂) :=
    (measurable_shiftedCondKernel_apply π hB₁).mul (measurable_shiftedCondKernel_apply π hB₂)
  rw [shiftedPairMeasure_prod μ π hB₁ hB₂, lintegral_eq_zero_iff hm]
  have hF_ae : ∀ᵐ z ∂μ, z ∉ {z : Euclid N |
      0 < shiftedCondKernel π z B₁ ∧ 0 < shiftedCondKernel π z B₂} :=
    compl_mem_ae_iff.mpr (by simpa only [compl_compl] using hF)
  filter_upwards [hF_ae] with z hz
  change shiftedCondKernel π z B₁ * shiftedCondKernel π z B₂ = 0
  rw [mul_eq_zero]; by_contra hmul; push Not at hmul
  exact hz ⟨pos_iff_ne_zero.mpr hmul.1, pos_iff_ne_zero.mpr hmul.2⟩

/-! ### 4. Concentration-to-Map Theorem, Theorem 5.1, Remark 5.3, and Corollary 5.2 -/

/-- Let $f : [0, \infty) \to [0, \infty)$ be non-decreasing and strictly convex, and let
$g : \mathbb{R}^N \to [0, \infty)$ satisfy `IsPartitionCylinderLike A g`. If
$\mu \ll \mathscr{L}^N$, $\mathscr{C}(\mu, \nu) < \infty$, and $\pi \in \Pi_1(\mu, \nu)$ is
concentrated on a Borel set $\Gamma$ satisfying second-order cyclical monotonicity for
$c(x, y) = f(g(y - x))$, then $\pi$ is induced by a map. -/
theorem isInducedByMap_of_isSecondOrderCyclicallyMonotone_of_isPartitionCylinderLike {N : ℕ}
    {f : ℝ → ℝ} {A : ℕ → Set (Euclid N)} {g : Euclid N → ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hf_mono : MonotoneOn f (Ici 0))
    (hf_strict : StrictConvexOn ℝ (Ici 0) f) (hg : IsPartitionCylinderLike A g)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν ≠ ∞)
    {π : Measure (Euclid N × Euclid N)}
    (hπ : π ∈ optimalPlans (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν)
    {Γ : Set (Euclid N × Euclid N)} (hΓm : MeasurableSet Γ)
    (hΓc : IsSecondOrderCyclicallyMonotone (fun z ↦ f (g (z.2 - z.1))) Γ) (hπΓ : π Γᶜ = 0) :
    IsInducedByMap μ π := by
  have hπ_opt := mem_optimalPlans_iff.mp hπ
  have : IsProbabilityMeasure π := hπ_opt.toIsCoupling.isProbabilityMeasure
  have hf_smono := strictMonoOn_of_monotoneOn_of_strictConvexOn hf_mono hf_strict
  refine isInducedByMap_of_shiftedPairMeasure_offDiag_eq_zero hπ_opt.toIsCoupling ?_
  let L : Set (Euclid N × Euclid N) := {p | g p.1 ≠ g p.2}
  let S (i j : ℕ) : Set (Euclid N × Euclid N) :=
    {p | p.1 ∈ A i ∧ p.2 ∈ A j ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}
  have hL_zero : shiftedPairMeasure μ π L = 0 :=
    shiftedPairMeasure_ne_comp_eq_zero hf_nn hf_mono hf_strict hg.convexOn hg.nonneg hμ hfin hπ
  have hS_zero (i j : ℕ) : shiftedPairMeasure μ π (S i j) = 0 := by
    have hex_eps_δ (p : Euclid N × Euclid N) :
        ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), (p ∈ S i j → δ ≤ ‖p.1 - p.2‖ / 4) ∧
          (p ∈ S i j → ∀ x ∈ Metric.ball p.1 δ ∩ A i, g (x - ε • (p.1 - p.2)) ≤ g x) ∧
          (p ∈ S i j → ∀ y ∈ Metric.ball p.2 δ ∩ A j, g (y + ε • (p.1 - p.2)) ≤ g y) := by
      by_cases hp : p ∈ S i j
      · rcases hp with ⟨hp1, hp2, hp_ne, hp_eq⟩
        obtain ⟨ε, hε0, δ₀, hδ₀0, hx, hy⟩ :=
          hg.exists_eps_delta i j p.1 hp1 p.2 hp2 hp_ne hp_eq
        let δ : ℝ := min δ₀ (‖p.1 - p.2‖ / 4)
        have hδ0 : 0 < δ := lt_min hδ₀0 (div_pos (norm_sub_pos_iff.mpr hp_ne) (by norm_num))
        refine ⟨ε, hε0, δ, hδ0, fun _ ↦ min_le_right _ _,
          fun _ x hx' ↦ hx x ⟨Metric.ball_subset_ball (min_le_left _ _) hx'.1, hx'.2⟩,
          fun _ y hy' ↦ hy y ⟨Metric.ball_subset_ball (min_le_left _ _) hy'.1, hy'.2⟩⟩
      · exact ⟨1, zero_lt_one, 1, zero_lt_one,
          fun hp' ↦ absurd hp' hp, fun hp' ↦ absurd hp' hp, fun hp' ↦ absurd hp' hp⟩
    choose ε hε0 δ hδ0 hδ_le hδ_x hδ_y using hex_eps_δ
    let U (p : Euclid N × Euclid N) : Set (Euclid N × Euclid N) :=
      Metric.ball p.1 (δ p) ×ˢ Metric.ball p.2 (δ p)
    have hU_nhds (p : Euclid N × Euclid N) (_ : p ∈ S i j) : U p ∈ 𝓝[S i j] p :=
      mem_nhdsWithin_of_mem_nhds ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self (hδ0 p), Metric.mem_ball_self (hδ0 p)⟩)
    obtain ⟨t, htsub, ht_count, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hU_nhds
    let B₁ (p : Euclid N × Euclid N) : Set (Euclid N) := Metric.ball p.1 (δ p) ∩ A i
    let B₂ (p : Euclid N × Euclid N) : Set (Euclid N) := Metric.ball p.2 (δ p) ∩ A j
    have hsub : S i j ⊆ ⋃ p ∈ t, (B₁ p ×ˢ B₂ p) := fun q hq ↦ by
      obtain ⟨p, hpt, hqp1, hqp2⟩ := mem_iUnion₂.mp (hcov hq)
      exact mem_iUnion₂.mpr ⟨p, hpt, ⟨hqp1, hq.1⟩, ⟨hqp2, hq.2.1⟩⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff ht_count).mpr fun p hpt ↦ ?_)
    have hpS : p ∈ S i j := htsub hpt
    exact shiftedPairMeasure_prod_eq_zero_of_isSecondOrderCyclicallyMonotone
      hf_smono hg.convexOn hg.nonneg hμ hπ_opt.toIsCoupling hΓm hΓc hπΓ
      (measurableSet_ball.inter (hg.measurableSet_piece i))
      (measurableSet_ball.inter (hg.measurableSet_piece j))
      (hε0 p) (hδ_x p hpS) (hδ_y p hpS)
      (fun x hx y hy ↦ inner_sub_gt_half_norm_sq_of_mem_ball hpS.2.2.1 (hδ_le p hpS) hx.1 hy.1)
  have hoff_sub : {p : Euclid N × Euclid N | p.1 ≠ p.2} ⊆ L ∪ ⋃ (i : ℕ) (j : ℕ), S i j := by
    intro p hp; by_cases hgp : g p.1 = g p.2
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hg.iUnion_eq_univ.symm ▸ mem_univ p.1)
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hg.iUnion_eq_univ.symm ▸ mem_univ p.2)
      exact Or.inr (mem_iUnion₂.mpr ⟨i, j, hi, hj, hp, hgp⟩)
    · exact Or.inl hgp
  refine measure_mono_null hoff_sub (measure_union_null hL_zero ?_)
  exact measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ hS_zero i j

/-- Specialization of
`isInducedByMap_of_isSecondOrderCyclicallyMonotone_of_isPartitionCylinderLike` to cylinder-like
convex functions `IsCylinderLike g`. -/
theorem isInducedByMap_of_isSecondOrderCyclicallyMonotone_of_isCylinderLike {N : ℕ}
    {f : ℝ → ℝ} {g : Euclid N → ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hf_mono : MonotoneOn f (Ici 0))
    (hf_strict : StrictConvexOn ℝ (Ici 0) f) (hg : IsCylinderLike g)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν ≠ ∞)
    {π : Measure (Euclid N × Euclid N)}
    (hπ : π ∈ optimalPlans (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν)
    {Γ : Set (Euclid N × Euclid N)} (hΓm : MeasurableSet Γ)
    (hΓc : IsSecondOrderCyclicallyMonotone (fun z ↦ f (g (z.2 - z.1))) Γ) (hπΓ : π Γᶜ = 0) :
    IsInducedByMap μ π :=
  isInducedByMap_of_isSecondOrderCyclicallyMonotone_of_isPartitionCylinderLike
    hf_nn hf_mono hf_strict hg.isPartitionCylinderLike hμ hfin hπ hΓm hΓc hπΓ

/-- Let $f : [0, \infty) \to [0, \infty)$ be non-decreasing and strictly convex, and let
$g : \mathbb{R}^N \to [0, \infty)$ satisfy `IsPartitionCylinderLike A g`. Consider
$c(x, y) = f(g(y - x))$, and let $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ with
$\mu \ll \mathscr{L}^N$, $\mathscr{C}(\mu, \nu) < \infty$, and finite secondary Euclidean cost for
some plan in $\Pi_1(\mu, \nu)$. Then $\Pi_2(\mu, \nu)$ has a unique element and it is induced by a
map. -/
theorem existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isPartitionCylinderLike {N : ℕ}
    {f : ℝ → ℝ} {A : ℕ → Set (Euclid N)} {g : Euclid N → ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hf_mono : MonotoneOn f (Ici 0))
    (hf_strict : StrictConvexOn ℝ (Ici 0) f) (hg : IsPartitionCylinderLike A g)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν ≠ ∞)
    (hsq_fin : ∃ σ ∈ optimalPlans (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν,
      ∫⁻ z, euclideanSqCost z ∂σ ≠ ∞) :
    let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (f (g (z.2 - z.1)))
    (∃! π, π ∈ secondaryOptimalPlans c μ ν) ∧
      ∀ π ∈ secondaryOptimalPlans c μ ν, IsInducedByMap μ π := by
  intro c
  let c_real : Euclid N × Euclid N → ℝ := fun z ↦ f (g (z.2 - z.1))
  have hh_cvx := convexOn_comp_of_monotoneOn hf_mono hf_strict.convexOn hg.convexOn hg.nonneg
  have hc_real_cont : Continuous c_real :=
    (continuous_of_convexOn_univ hh_cvx).comp (continuous_snd.sub continuous_fst)
  have hc_real_nn : ∀ z, 0 ≤ c_real z := fun z ↦ hf_nn (g (z.2 - z.1)) (hg.nonneg _)
  refine existsUnique_and_isInducedByMap_of_convex
    (secondaryOptimalPlans_nonempty_of_continuous μ ν
      (ENNReal.continuous_ofReal.comp hc_real_cont))
    (fun π₁ hπ₁ π₂ hπ₂ ↦ midpoint_mem_secondaryOptimalPlans hπ₁ hπ₂) (fun π hπ ↦ ?_)
  rcases mem_secondaryOptimalPlans_iff.mp hπ with ⟨hπ_opt, hπ_sec⟩
  obtain ⟨σ, hσ_opt, hσ_sq⟩ := hsq_fin
  obtain ⟨Γ, hΓm, hπΓ, hΓc⟩ :=
    exists_isSecondOrderCyclicallyMonotone_of_mem_secondaryOptimalPlans
      hc_real_cont hc_real_nn hπ ((mem_optimalPlans_iff.mp hπ_opt).lintegral_eq ▸ hfin)
      (ne_top_of_le_ne_top hσ_sq (hπ_sec σ hσ_opt))
  exact isInducedByMap_of_isSecondOrderCyclicallyMonotone_of_isPartitionCylinderLike
    hf_nn hf_mono hf_strict hg hμ hfin hπ_opt hΓm hΓc hπΓ

/-- Existence of a Borel measurable Monge optimal transport map
$T : \mathbb{R}^N \to \mathbb{R}^N$ for cost $c(x, y) = f(g(y - x))$, where
$f : [0, \infty) \to [0, \infty)$ is non-decreasing and strictly convex,
$g : \mathbb{R}^N \to [0, \infty)$ satisfies `IsPartitionCylinderLike A g`,
$\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ satisfy $\mu \ll \mathscr{L}^N$ and
$\mathscr{C}(\mu, \nu) < \infty$, and some optimal plan in $\Pi_1(\mu, \nu)$ has finite
secondary Euclidean cost. -/
theorem exists_isKantorovichOptimalTransportMap_of_isPartitionCylinderLike {N : ℕ}
    {f : ℝ → ℝ} {A : ℕ → Set (Euclid N)} {g : Euclid N → ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hf_mono : MonotoneOn f (Ici 0))
    (hf_strict : StrictConvexOn ℝ (Ici 0) f) (hg : IsPartitionCylinderLike A g)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν ≠ ∞)
    (hsq_fin : ∃ σ ∈ optimalPlans (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν,
      ∫⁻ z, euclideanSqCost z ∂σ ≠ ∞) :
    let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (f (g (z.2 - z.1)))
    ∃ T : Euclid N → Euclid N, Measurable T ∧
      TauCeti.IsKantorovichOptimalTransportMap c μ ν T := by
  intro c
  have hh_cvx := convexOn_comp_of_monotoneOn hf_mono hf_strict.convexOn hg.convexOn hg.nonneg
  have hc_meas : Measurable c := (ENNReal.continuous_ofReal.comp
    ((continuous_of_convexOn_univ hh_cvx).comp (continuous_snd.sub continuous_fst))).measurable
  obtain ⟨⟨π, hπ, -⟩, hmap⟩ :=
    existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isPartitionCylinderLike
      hf_nn hf_mono hf_strict hg hμ hfin hsq_fin
  obtain ⟨T, hTm, -, hTopt⟩ :=
    exists_isKantorovichOptimalTransportMap_of_isInducedByMap hc_meas
      (mem_secondaryOptimalPlans_iff.mp hπ).1 (hmap π hπ)
  exact ⟨T, hTm, hTopt⟩

/-- Let $f : [0, \infty) \to [0, \infty)$ be non-decreasing and strictly convex, let
$g : \mathbb{R}^N \to [0, \infty)$ be a cylinder-like convex function, and consider the cost
function $c(x, y) = f(g(y - x))$. Let $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ with
$\mu \ll \mathscr{L}^N$ satisfy $\mathscr{C}(\mu, \nu) < \infty$ and suppose some optimal plan
in $\Pi_1(\mu, \nu)$ has finite secondary Euclidean cost. Then $\Pi_2(\mu, \nu)$ has a unique
element and it is induced by a map. -/
theorem existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLike {N : ℕ}
    {f : ℝ → ℝ} {g : Euclid N → ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hf_mono : MonotoneOn f (Ici 0))
    (hf_strict : StrictConvexOn ℝ (Ici 0) f) (hg : IsCylinderLike g)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν ≠ ∞)
    (hsq_fin : ∃ σ ∈ optimalPlans (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν,
      ∫⁻ z, euclideanSqCost z ∂σ ≠ ∞) :
    let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (f (g (z.2 - z.1)))
    (∃! π, π ∈ secondaryOptimalPlans c μ ν) ∧
      ∀ π ∈ secondaryOptimalPlans c μ ν, IsInducedByMap μ π :=
  existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isPartitionCylinderLike
    hf_nn hf_mono hf_strict hg.isPartitionCylinderLike hμ hfin hsq_fin

/-- Existence of a Borel measurable Monge optimal transport map
$T : \mathbb{R}^N \to \mathbb{R}^N$ for cost $c(x, y) = f(g(y - x))$, where
$f : [0, \infty) \to [0, \infty)$ is non-decreasing and strictly convex,
$g : \mathbb{R}^N \to [0, \infty)$ is a cylinder-like convex function,
$\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ satisfy $\mu \ll \mathscr{L}^N$ and
$\mathscr{C}(\mu, \nu) < \infty$, and some optimal plan in $\Pi_1(\mu, \nu)$ has finite
secondary Euclidean cost. -/
theorem exists_isKantorovichOptimalTransportMap_of_isCylinderLike {N : ℕ}
    {f : ℝ → ℝ} {g : Euclid N → ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hf_mono : MonotoneOn f (Ici 0))
    (hf_strict : StrictConvexOn ℝ (Ici 0) f) (hg : IsCylinderLike g)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν ≠ ∞)
    (hsq_fin : ∃ σ ∈ optimalPlans (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν,
      ∫⁻ z, euclideanSqCost z ∂σ ≠ ∞) :
    let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (f (g (z.2 - z.1)))
    ∃ T : Euclid N → Euclid N, Measurable T ∧
      TauCeti.IsKantorovichOptimalTransportMap c μ ν T := by
  intro c
  have hh_cvx := convexOn_comp_of_monotoneOn hf_mono hf_strict.convexOn hg.convexOn hg.nonneg
  have hc_meas : Measurable c := (ENNReal.continuous_ofReal.comp
    ((continuous_of_convexOn_univ hh_cvx).comp (continuous_snd.sub continuous_fst))).measurable
  obtain ⟨⟨π, hπ, -⟩, hmap⟩ :=
    existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLike
      hf_nn hf_mono hf_strict hg hμ hfin hsq_fin
  obtain ⟨T, hTm, -, hTopt⟩ :=
    exists_isKantorovichOptimalTransportMap_of_isInducedByMap hc_meas
      (mem_secondaryOptimalPlans_iff.mp hπ).1 (hmap π hπ)
  exact ⟨T, hTm, hTopt⟩

/-! ### 5. Finite Moment and Compact Support Specializations & Corollary 5.2 -/

/-- For any probability measures $\mu, \nu \in \mathscr{P}_2(\mathbb{R}^N)$ with finite second
moment, every coupling $\sigma \in \mathsf{Adm}(\mu, \nu)$ has finite Euclidean squared-distance
cost $\int d_{eu}^2(x, y) \, \mathrm{d}\sigma(x, y) < \infty$. -/
theorem lintegral_euclideanSqCost_ne_top_of_hasFiniteMoment {N : ℕ}
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ]
    (hμ_mom : TauCeti.HasFiniteMoment 2 μ) (hν_mom : TauCeti.HasFiniteMoment 2 ν)
    {σ : Measure (Euclid N × Euclid N)} (hσ : TauCeti.IsCoupling σ μ ν) :
    ∫⁻ z, euclideanSqCost z ∂σ ≠ ∞ := by
  have : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  have hint : Integrable (fun z : Euclid N × Euclid N ↦ ‖z.1 - z.2‖ ^ 2) σ :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
      (hσ.fst_eq.symm ▸ hμ_mom) (hσ.snd_eq.symm ▸ hν_mom)
  have heq : ∫⁻ z, euclideanSqCost z ∂σ = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂σ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun z ↦ by rw [euclideanSqCost_def, dist_eq_norm]
  rw [heq]; exact ENNReal.ofReal_ne_top

/-- Any compactly supported probability measure on $\mathbb{R}^N$ has finite $p$-th moment for
every $p \in [0, \infty]$. -/
theorem hasFiniteMoment_of_isCompact_support {N : ℕ} (p : ℝ≥0∞)
    {μ : Measure (Euclid N)} [IsProbabilityMeasure μ] (hK : IsCompact μ.support) :
    TauCeti.HasFiniteMoment p μ :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : Euclid N)
    hK.isBounded Measure.support_mem_ae

/-- Monotonicity of finite moments on $\mathbb{R}^N$: for $p \le q$ and a finite measure $\mu$,
$\mathrm{HasFiniteMoment}\;q\;\mu \implies \mathrm{HasFiniteMoment}\;p\;\mu$. -/
theorem hasFiniteMoment_mono {N : ℕ} {p q : ℝ≥0∞} (hpq : p ≤ q)
    {μ : Measure (Euclid N)} [IsFiniteMeasure μ] (h : TauCeti.HasFiniteMoment q μ) :
    TauCeti.HasFiniteMoment p μ := by
  rcases TauCeti.hasFiniteMoment_def.mp h with ⟨x, hx⟩
  exact TauCeti.hasFiniteMoment_def.mpr ⟨x, hx.mono_exponent hpq⟩

/-- For $c(x, y) = f(g(y - x))$ with $f : [0, \infty) \to [0, \infty)$ non-decreasing and
strictly convex, $g : \mathbb{R}^N \to [0, \infty)$ cylinder-like, and marginals
$\mu, \nu \in \mathscr{P}_2(\mathbb{R}^N)$ satisfying $\mu \ll \mathscr{L}^N$ and
$\mathscr{C}(\mu, \nu) < \infty$, the secondary variational cost is automatically finite on
$\Pi_1(\mu, \nu)$, so $\Pi_2(\mu, \nu)$ has a unique element and it is induced by a map. -/
theorem
    existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLike_of_hasFiniteMoment_two
    {N : ℕ} {f : ℝ → ℝ} {g : Euclid N → ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hf_mono : MonotoneOn f (Ici 0))
    (hf_strict : StrictConvexOn ℝ (Ici 0) f) (hg : IsCylinderLike g)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν ≠ ∞)
    (hμ_mom : TauCeti.HasFiniteMoment 2 μ) (hν_mom : TauCeti.HasFiniteMoment 2 ν) :
    let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (f (g (z.2 - z.1)))
    (∃! π, π ∈ secondaryOptimalPlans c μ ν) ∧
      ∀ π ∈ secondaryOptimalPlans c μ ν, IsInducedByMap μ π := by
  intro c
  have hh_cvx := convexOn_comp_of_monotoneOn hf_mono hf_strict.convexOn hg.convexOn hg.nonneg
  have hc_cont : Continuous c := ENNReal.continuous_ofReal.comp
    ((continuous_of_convexOn_univ hh_cvx).comp (continuous_snd.sub continuous_fst))
  obtain ⟨σ, hσ⟩ := optimalPlans_nonempty_of_continuous μ ν hc_cont
  exact existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLike
    hf_nn hf_mono hf_strict hg hμ hfin
    ⟨σ, hσ, lintegral_euclideanSqCost_ne_top_of_hasFiniteMoment hμ_mom hν_mom
      (mem_optimalPlans_iff.mp hσ).toIsCoupling⟩

/-- For $c(x, y) = f(g(y - x))$ with $f : [0, \infty) \to [0, \infty)$ non-decreasing and
strictly convex, $g : \mathbb{R}^N \to [0, \infty)$ cylinder-like, and compactly supported
marginals $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ satisfying $\mu \ll \mathscr{L}^N$ and
$\mathscr{C}(\mu, \nu) < \infty$, $\Pi_2(\mu, \nu)$ has a unique element and it is induced by a
map. -/
theorem
    existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLike_of_isCompact_support
    {N : ℕ} {f : ℝ → ℝ} {g : Euclid N → ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hf_mono : MonotoneOn f (Ici 0))
    (hf_strict : StrictConvexOn ℝ (Ici 0) f) (hg : IsCylinderLike g)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν ≠ ∞)
    (hμK : IsCompact μ.support) (hνK : IsCompact ν.support) :
    let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (f (g (z.2 - z.1)))
    (∃! π, π ∈ secondaryOptimalPlans c μ ν) ∧
      ∀ π ∈ secondaryOptimalPlans c μ ν, IsInducedByMap μ π :=
  existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLike_of_hasFiniteMoment_two
    hf_nn hf_mono hf_strict hg hμ hfin
    (hasFiniteMoment_of_isCompact_support 2 hμK) (hasFiniteMoment_of_isCompact_support 2 hνK)

/-- Let $\|\cdot\|$ be a cylinder-like norm on $\mathbb{R}^N$ and $1 < p < \infty$. Consider
$c(x, y) = \|y - x\|^p$ and let $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ be Borel probability
measures with finite $p$-th order moment on $\mathbb{R}^N$ (with finite second moments)
such that $\mu \ll \mathscr{L}^N$. Then $\mathscr{C}(\mu, \nu) < \infty$ and $\Pi_2(\mu, \nu)$
has a unique element which is induced by a map. -/
theorem existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLikeNorm_rpow {N : ℕ}
    {p_norm : Seminorm ℝ (Euclid N)} (hp_norm : IsCylinderLikeNorm p_norm) {p : ℝ} (hp : 1 < p)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν)
    (hμ_mom2 : TauCeti.HasFiniteMoment 2 μ) (hν_mom2 : TauCeti.HasFiniteMoment 2 ν) :
    let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (p_norm (z.2 - z.1) ^ p)
    TauCeti.transportCost c μ ν ≠ ∞ ∧
      (∃! π, π ∈ secondaryOptimalPlans c μ ν) ∧
      ∀ π ∈ secondaryOptimalPlans c μ ν, IsInducedByMap μ π := by
  intro c
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hfin : TauCeti.transportCost c μ ν ≠ ∞ :=
    transportCost_seminorm_rpow_ne_top_of_hasFiniteMoment p_norm hp0 hμ_mom hν_mom
  have hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ t ^ p := fun t ht ↦ Real.rpow_nonneg ht p
  have hf_mono : MonotoneOn (fun t : ℝ ↦ t ^ p) (Ici 0) :=
    fun a ha b _ hab ↦ Real.rpow_le_rpow ha hab hp0.le
  exact ⟨hfin,
    existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLike_of_hasFiniteMoment_two
      hf_nn hf_mono (strictConvexOn_rpow hp) hp_norm.isCylinderLike hμ hfin hμ_mom2 hν_mom2⟩

/-- For a cylinder-like norm $\|\cdot\|$ on $\mathbb{R}^N$ and $2 \le p < \infty$, finite $p$-th
order moments of $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ with $\mu \ll \mathscr{L}^N$
automatically imply finite second moments, so for $c(x, y) = \|y - x\|^p$ we have
$\mathscr{C}(\mu, \nu) < \infty$ and $\Pi_2(\mu, \nu)$ has a unique element which is induced by a
map. -/
theorem
    existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLikeNorm_rpow_of_two_le
    {N : ℕ} {p_norm : Seminorm ℝ (Euclid N)} (hp_norm : IsCylinderLikeNorm p_norm)
    {p : ℝ} (hp : 2 ≤ p)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (p_norm (z.2 - z.1) ^ p)
    TauCeti.transportCost c μ ν ≠ ∞ ∧
      (∃! π, π ∈ secondaryOptimalPlans c μ ν) ∧
      ∀ π ∈ secondaryOptimalPlans c μ ν, IsInducedByMap μ π := by
  have hp1 : 1 < p := by linarith
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  exact existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLikeNorm_rpow
    hp_norm hp1 hμ hμ_mom hν_mom
    (hasFiniteMoment_mono h2le hμ_mom) (hasFiniteMoment_mono h2le hν_mom)

/-- Existence of a Borel measurable Monge optimal transport map
$T : \mathbb{R}^N \to \mathbb{R}^N$ for $c(x, y) = \|y - x\|^p$, where $\|\cdot\|$ is a
cylinder-like norm on $\mathbb{R}^N$, $1 < p < \infty$, and
$\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ have finite $p$-th order moments, finite second
moments, and satisfy $\mu \ll \mathscr{L}^N$. -/
theorem exists_isKantorovichOptimalTransportMap_of_isCylinderLikeNorm_rpow {N : ℕ}
    {p_norm : Seminorm ℝ (Euclid N)} (hp_norm : IsCylinderLikeNorm p_norm) {p : ℝ} (hp : 1 < p)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν)
    (hμ_mom2 : TauCeti.HasFiniteMoment 2 μ) (hν_mom2 : TauCeti.HasFiniteMoment 2 ν) :
    let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (p_norm (z.2 - z.1) ^ p)
    ∃ T : Euclid N → Euclid N, Measurable T ∧
      TauCeti.IsKantorovichOptimalTransportMap c μ ν T := by
  intro c
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc_cont : Continuous c := ENNReal.continuous_ofReal.comp
    (((continuous_of_convexOn_univ (convexOn_univ_seminorm p_norm)).comp
      (continuous_snd.sub continuous_fst)).rpow_const fun _ ↦ Or.inr hp0.le)
  obtain ⟨-, ⟨π, hπ, -⟩, hmap⟩ :=
    existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLikeNorm_rpow
      hp_norm hp hμ hμ_mom hν_mom hμ_mom2 hν_mom2
  obtain ⟨T, hTm, -, hTopt⟩ :=
    exists_isKantorovichOptimalTransportMap_of_isInducedByMap hc_cont.measurable
      (mem_secondaryOptimalPlans_iff.mp hπ).1 (hmap π hπ)
  exact ⟨T, hTm, hTopt⟩

/-- Existence of a Borel measurable Monge optimal transport map
$T : \mathbb{R}^N \to \mathbb{R}^N$ for $c(x, y) = \|y - x\|^p$, where $\|\cdot\|$ is a
cylinder-like norm on $\mathbb{R}^N$, $2 \le p < \infty$, and
$\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ have finite $p$-th order moments and satisfy
$\mu \ll \mathscr{L}^N$. -/
theorem exists_isKantorovichOptimalTransportMap_of_isCylinderLikeNorm_rpow_of_two_le {N : ℕ}
    {p_norm : Seminorm ℝ (Euclid N)} (hp_norm : IsCylinderLikeNorm p_norm) {p : ℝ} (hp : 2 ≤ p)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ (volume : Measure (Euclid N)))
    (hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (p_norm (z.2 - z.1) ^ p)
    ∃ T : Euclid N → Euclid N, Measurable T ∧
      TauCeti.IsKantorovichOptimalTransportMap c μ ν T := by
  have hp1 : 1 < p := by linarith
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  exact exists_isKantorovichOptimalTransportMap_of_isCylinderLikeNorm_rpow
    hp_norm hp1 hμ hμ_mom hν_mom
    (hasFiniteMoment_mono h2le hμ_mom) (hasFiniteMoment_mono h2le hν_mom)

end Papers.arxiv_2410_22576
