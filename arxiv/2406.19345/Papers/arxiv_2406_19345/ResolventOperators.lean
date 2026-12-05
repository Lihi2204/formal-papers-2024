module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oday Hazaimah, "A Third Order Dynamical System for Mixed Variational Inequalities",
arXiv:2406.19345 (v1), https://arxiv.org/abs/2406.19345. Original paper copyright (c) 2024 Oday
Hazaimah, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2406_19345.MixedVariational

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Projection Inequalities, Proximal Resolvents, Forward–Backward Contraction, and Decay

Formalization of projection inequalities, the proximal resolvent variational inequality,
forward–backward fixed-point solvability, and continuous-time exponential decay definitions
(`main.tex`, `arXiv:2406.19345v1`, Section 2, lines 251–274):

1. **Orthogonal projection inequalities**: obtuse-angle variational characterization and firm
   nonexpansiveness of `Metric.nearestPointProj C`.
2. **Proximal resolvent variational inequality and maximal-monotone bridge**: repaired extended-real
   and `toReal` variational inequalities for `TauCeti.proximalMap φ τ`, converse characterization,
   maximal monotonicity of `TauCeti.subdifferential (innerₗ H) φ`, agreement with
   `MonotoneOperator.resolvent`, and counterexamples for the reversed sign and uncoupled parameter.
3. **Forward–backward fixed-point reformulation and Banach contraction**: `forwardBackwardMap`,
   repaired fixed-point characterization of `IsMVISolution`, counterexamples for the reversed
   inequality and uncoupled step, Lipschitz continuity, strict contraction under strong monotonicity
   and Lipschitz continuity, and unique MVI solvability.
4. **Trajectory convergence and exponential decay**: `ConvergesToSolutionSet`,
   `HasPositionExpDecay`, and `HasThirdOrderExpDecay`, together with asymptotic convergence
   corollaries as $t \to +\infty$.

## Main declarations

- `Papers.arxiv_2406_19345.nearestPointProj_mem_of_isClosed_convex`,
  `Papers.arxiv_2406_19345.inner_sub_nearestPointProj_le_zero`,
  `Papers.arxiv_2406_19345.eq_nearestPointProj_iff`,
  `Papers.arxiv_2406_19345.isFirmlyNonexpansive_nearestPointProj`,
  `Papers.arxiv_2406_19345.norm_nearestPointProj_sub_sq_le`,
  `Papers.arxiv_2406_19345.isMVISolution_id_charIndicator_iff`
- `Papers.arxiv_2406_19345.inner_sub_proximalMap_add_le_toReal`,
  `Papers.arxiv_2406_19345.resolvent_variational_inequality`,
  `Papers.arxiv_2406_19345.eq_proximalMap_iff_variational_inequality`,
  `Papers.arxiv_2406_19345.isMaximalMonotone_subdifferential`,
  `Papers.arxiv_2406_19345.proximalMap_eq_resolvent_subdifferential`,
  `Papers.arxiv_2406_19345.proximalMap_one_eq_resolvent_subdifferential`,
  `Papers.arxiv_2406_19345.resolvent_lemma_sign_counterexample`,
  `Papers.arxiv_2406_19345.resolvent_lemma_step_coupling_counterexample`
- `Papers.arxiv_2406_19345.forwardBackwardMap`,
  `Papers.arxiv_2406_19345.forwardBackwardMap_def`,
  `Papers.arxiv_2406_19345.forwardBackwardMap_apply`,
  `Papers.arxiv_2406_19345.eq_forwardBackwardMap_iff_isMVISolution`,
  `Papers.arxiv_2406_19345.isMVISolution_iff_fixedPoint_proximalMap`,
  `Papers.arxiv_2406_19345.isMVISolution_iff_fixedPoint_proximalMap_one`,
  `Papers.arxiv_2406_19345.kinder_proposition_sign_counterexample`,
  `Papers.arxiv_2406_19345.kinder_proposition_step_coupling_counterexample`,
  `Papers.arxiv_2406_19345.lipschitzWith_forwardBackwardMap`,
  `Papers.arxiv_2406_19345.le_of_isStronglyMonotoneOperator_of_lipschitzWith`,
  `Papers.arxiv_2406_19345.one_sub_two_mul_add_sq_nonneg`,
  `Papers.arxiv_2406_19345.sqrt_one_sub_two_mul_add_sq_lt_one`,
  `Papers.arxiv_2406_19345.norm_forwardBackwardMap_sub_le`,
  `Papers.arxiv_2406_19345.existsUnique_fixedPoint_forwardBackwardMap`,
  `Papers.arxiv_2406_19345.existsUnique_isMVISolution_of_step`,
  `Papers.arxiv_2406_19345.existsUnique_isMVISolution_of_stronglyMonotone_lipschitz`
- `Papers.arxiv_2406_19345.ConvergesToSolutionSet`,
  `Papers.arxiv_2406_19345.convergesToSolutionSet_def`,
  `Papers.arxiv_2406_19345.convergesToSolutionSet_iff`,
  `Papers.arxiv_2406_19345.convergesToSolutionSet_of_tendsto`,
  `Papers.arxiv_2406_19345.HasPositionExpDecay`,
  `Papers.arxiv_2406_19345.hasPositionExpDecay_def`,
  `Papers.arxiv_2406_19345.hasPositionExpDecay_iff`,
  `Papers.arxiv_2406_19345.HasPositionExpDecay.tendsto_atTop`,
  `Papers.arxiv_2406_19345.HasPositionExpDecay.hasThirdOrderExpDecay`,
  `Papers.arxiv_2406_19345.HasThirdOrderExpDecay`,
  `Papers.arxiv_2406_19345.hasThirdOrderExpDecay_def`,
  `Papers.arxiv_2406_19345.hasThirdOrderExpDecay_iff`,
  `Papers.arxiv_2406_19345.HasThirdOrderExpDecay.tendsto_atTop`,
  `Papers.arxiv_2406_19345.HasThirdOrderExpDecay.convergesToSolutionSet`

## Source correspondence

Read against `main.tex` (`arXiv:2406.19345v1`, Section 2,
lines 251–274):

- `\label{proj}` (lines 251–252): `inner_sub_nearestPointProj_le_zero`, `eq_nearestPointProj_iff`,
  `isFirmlyNonexpansive_nearestPointProj`, `norm_nearestPointProj_sub_sq_le`.
- `\label{resolventlemma}` (lines 206–208, 227, 254–259): `resolvent_variational_inequality`,
  `inner_sub_proximalMap_add_le_toReal`, `eq_proximalMap_iff_variational_inequality`,
  `isMaximalMonotone_subdifferential`, `proximalMap_eq_resolvent_subdifferential`,
  `proximalMap_one_eq_resolvent_subdifferential`, `resolvent_lemma_sign_counterexample`,
  `resolvent_lemma_step_coupling_counterexample`.
- `\label{Kinder-proposition}` (lines 261–264): `forwardBackwardMap`,
  `eq_forwardBackwardMap_iff_isMVISolution`, `isMVISolution_iff_fixedPoint_proximalMap`,
  `isMVISolution_iff_fixedPoint_proximalMap_one`, `kinder_proposition_sign_counterexample`,
  `kinder_proposition_step_coupling_counterexample`, `lipschitzWith_forwardBackwardMap`,
  `norm_forwardBackwardMap_sub_le`, `existsUnique_fixedPoint_forwardBackwardMap`,
  `existsUnique_isMVISolution_of_stronglyMonotone_lipschitz`.
- Trajectory convergence and exponential stability (lines 265–272): `ConvergesToSolutionSet`,
  `convergesToSolutionSet_of_tendsto`, `HasPositionExpDecay`, `HasThirdOrderExpDecay`,
  `HasThirdOrderExpDecay.tendsto_atTop`, `HasThirdOrderExpDecay.convergesToSolutionSet`.

## Formalization Notes

- **Resolvent variational inequality (`\label{resolventlemma}`, lines 254–259)**: The manuscript
  writes $\langle x - J_\varphi(x), y - J_\varphi(x) \rangle + \varrho\varphi(y) -
  \varrho\varphi(J_\varphi(x)) \le 0$ with reversed sign on the $\varphi$ terms and without linking
  $\varrho > 0$ to the resolvent step size $\tau$. Both discrepancies are refuted on
  $\varphi(z) = \frac{1}{2}\|z\|^2$ (`resolvent_lemma_sign_counterexample`,
  `resolvent_lemma_step_coupling_counterexample`) and repaired in
  `resolvent_variational_inequality` and `eq_proximalMap_iff_variational_inequality`.
- **Fixed-point characterization (`\label{Kinder-proposition}`, lines 261–264)**: The manuscript
  writes $\langle T x, y - x \rangle + \varphi(x) - \varphi(y) \le 0 \iff
  x = J_\varphi(x - \lambda T(x))$ with reversed inequality relative to `\label{MVI}` and uncoupled
  step $\lambda$. Both discrepancies are refuted on $\varphi(z) = \frac{1}{2}\|z\|^2, T \equiv 1$
  (`kinder_proposition_sign_counterexample`, `kinder_proposition_step_coupling_counterexample`) and
  repaired in `eq_forwardBackwardMap_iff_isMVISolution` and
  `isMVISolution_iff_fixedPoint_proximalMap`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_19345

/-! ### 1. Orthogonal Projection Properties -/

section ProjectionProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a nonempty closed convex subset $C \subseteq H$ of a complete real inner product space,
`Metric.nearestPointProj C x` belongs to $C$. -/
theorem nearestPointProj_mem_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_cl : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x ∈ C := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_cl hC_conv]
    exact mem_univ x
  exact Metric.nearestPointProj_mem_of_mem_unpSet hunp

/-- **Obtuse-angle variational inequality for the orthogonal projection**: for any nonempty closed
convex subset $C \subseteq H$, $x \in H$, and $z \in C$,
$\langle x - \Pi_C(x), z - \Pi_C(x) \rangle \le 0$. -/
theorem inner_sub_nearestPointProj_le_zero {C : Set H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : Convex ℝ C) (x : H) {z : H} (hz : z ∈ C) :
    ⟪x - Metric.nearestPointProj C x, z - Metric.nearestPointProj C x⟫_ℝ ≤ 0 := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_cl hC_conv]
    exact mem_univ x
  have hmem : Metric.nearestPointProj C x ∈ Metric.metricProjSet C x := by
    rw [Metric.metricProjSet_eq_singleton_of_mem_unpSet hunp]
    exact mem_singleton _
  exact ((Metric.mem_metricProjSet_iff_inner_le_zero hC_conv).mp hmem).2 z hz

/-- **Variational characterization of the orthogonal projection**: for nonempty closed convex
$C \subseteq H$, $p = \Pi_C(x)$ if and only if $p \in C$ and
$\langle x - p, z - p \rangle \le 0$ for all $z \in C$. -/
theorem eq_nearestPointProj_iff {C : Set H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : Convex ℝ C) {x p : H} :
    p = Metric.nearestPointProj C x ↔ p ∈ C ∧ ∀ z ∈ C, ⟪x - p, z - p⟫_ℝ ≤ 0 := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_cl hC_conv]
    exact mem_univ x
  rw [← mem_singleton_iff, ← Metric.metricProjSet_eq_singleton_of_mem_unpSet hunp,
    Metric.mem_metricProjSet_iff_inner_le_zero hC_conv]

/-- **Firm nonexpansiveness of the orthogonal projection**: for any nonempty closed convex subset
$C \subseteq H$, `Metric.nearestPointProj C` is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_nearestPointProj {C : Set H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : Convex ℝ C) : IsFirmlyNonexpansive (Metric.nearestPointProj C) := by
  rw [isFirmlyNonexpansive_iff]
  intro x y
  set px := Metric.nearestPointProj C x
  set py := Metric.nearestPointProj C y
  have h1 := inner_sub_nearestPointProj_le_zero hC_ne hC_cl hC_conv x
    (nearestPointProj_mem_of_isClosed_convex hC_ne hC_cl hC_conv y)
  have h2 := inner_sub_nearestPointProj_le_zero hC_ne hC_cl hC_conv y
    (nearestPointProj_mem_of_isClosed_convex hC_ne hC_cl hC_conv x)
  have hinner : 0 ≤ ⟪px - py, (x - px) - (y - py)⟫_ℝ := by
    have hrew : ⟪px - py, (x - px) - (y - py)⟫_ℝ =
        -⟪x - px, py - px⟫_ℝ - ⟪y - py, px - py⟫_ℝ := by
      have hsub1 : px - py = -(py - px) := by abel
      rw [inner_sub_right, real_inner_comm (px - py) (y - py)]
      nth_rw 1 [hsub1]
      rw [inner_neg_left, real_inner_comm (py - px) (x - px)]
    linarith
  rw [show x - y = (px - py) + ((x - px) - (y - py)) by abel, norm_add_sq_real]
  linarith

/-- **Quadratic projection inequality**: for nonempty closed convex $C \subseteq H$ and all
$x, y \in H$, $\|\Pi_C(x) - \Pi_C(y)\|^2 \le \|x - y\|^2 - \|(x - \Pi_C(x)) - (y - \Pi_C(y))\|^2$.
-/
theorem norm_nearestPointProj_sub_sq_le {C : Set H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : Convex ℝ C) (x y : H) :
    ‖Metric.nearestPointProj C x - Metric.nearestPointProj C y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 -
        ‖(x - Metric.nearestPointProj C x) - (y - Metric.nearestPointProj C y)‖ ^ 2 := by
  linarith [isFirmlyNonexpansive_iff.mp
    (isFirmlyNonexpansive_nearestPointProj hC_ne hC_cl hC_conv) x y]

/-- Concrete Hilbert-space realization: for any nonempty closed convex subset $C \subseteq H$,
the unique solution of the mixed variational inequality for the identity operator $T = \mathrm{id}$
and `VariationalAnalysis.charIndicator C` is the minimum-norm projection
`Metric.nearestPointProj C 0`. -/
theorem isMVISolution_id_charIndicator_iff {C : Set H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : Convex ℝ C) {xStar : H} :
    IsMVISolution id (VariationalAnalysis.charIndicator C) xStar ↔
      xStar = Metric.nearestPointProj C 0 := by
  rw [isMVISolution_charIndicator_iff, GameTheory.isVariationalInequalitySol_iff,
    eq_nearestPointProj_iff hC_ne hC_cl hC_conv]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [id_eq, zero_sub, inner_neg_left, neg_nonpos]

end ProjectionProperties

/-! ### 2. Proximal Resolvent Variational Inequality and Maximal-Monotone Bridge -/

section ResolventLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal} {τ : ℝ≥0}

/-- **Resolvent variational inequality (`toReal` form)**: for proper lower semicontinuous $\varphi$
with convex real epigraph, $\tau > 0$, $x \in H$, and $y \in H$ with $\varphi(y) \ne \top$,
$\langle x - \mathrm{prox}_{\tau \varphi}(x), y - \mathrm{prox}_{\tau \varphi}(x) \rangle +
\tau \varphi(\mathrm{prox}_{\tau \varphi}(x)) - \tau \varphi(y) \le 0$. -/
theorem inner_sub_proximalMap_add_le_toReal (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (x : H) {y : H} (hy : φ y ≠ ⊤) :
    ⟪x - TauCeti.proximalMap φ τ x, y - TauCeti.proximalMap φ τ x⟫_ℝ +
      (τ : ℝ) * (φ (TauCeti.proximalMap φ τ x)).toReal - (τ : ℝ) * (φ y).toReal ≤ 0 := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x) hy
  rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm] at hsub
  have hmul := mul_le_mul_of_nonneg_left hsub hτ_pos.le
  have hcancel : (τ : ℝ) * ((τ : ℝ)⁻¹ *
      ⟪x - TauCeti.proximalMap φ τ x, y - TauCeti.proximalMap φ τ x⟫_ℝ) =
      ⟪x - TauCeti.proximalMap φ τ x, y - TauCeti.proximalMap φ τ x⟫_ℝ :=
    mul_inv_cancel_left₀ hτ_pos.ne' _
  linarith

/-- **Resolvent variational inequality (`EReal` form)**: for proper lower semicontinuous $\varphi$
with convex real epigraph, $\tau > 0$, and all $x, y \in H$,
$\langle x - \mathrm{prox}_{\tau \varphi}(x), y - \mathrm{prox}_{\tau \varphi}(x) \rangle +
\tau \varphi(\mathrm{prox}_{\tau \varphi}(x)) \le \tau \varphi(y)$. -/
theorem resolvent_variational_inequality (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (x y : H) :
    ((⟪x - TauCeti.proximalMap φ τ x, y - TauCeti.proximalMap φ τ x⟫_ℝ : ℝ) : EReal) +
        ((τ : ℝ) : EReal) * φ (TauCeti.proximalMap φ τ x) ≤
      ((τ : ℝ) : EReal) * φ y := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  rcases eq_or_ne (φ y) ⊤ with hy | hy
  · rw [hy, EReal.coe_mul_top_of_pos hτ_pos]
    exact le_top
  · have hp_top := TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hτ x
    have hineq := inner_sub_proximalMap_add_le_toReal hφ hconv hlsc hτ x hy
    rw [← EReal.coe_toReal hp_top (hφ.ne_bot _), ← EReal.coe_toReal hy (hφ.ne_bot y),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- **Variational inequality characterization of `proximalMap`**: under the Hilbert proximal
hypotheses and $\tau > 0$, $u = \mathrm{prox}_{\tau \varphi}(x)$ if and only if
$\varphi(u) \ne \top$ and $\langle x - u, y - u \rangle + \tau \varphi(u) - \tau \varphi(y) \le 0$
for every $y$ with $\varphi(y) \ne \top$. -/
theorem eq_proximalMap_iff_variational_inequality (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) {x u : H} :
    u = TauCeti.proximalMap φ τ x ↔
      φ u ≠ ⊤ ∧ ∀ y : H, φ y ≠ ⊤ →
        ⟪x - u, y - u⟫_ℝ + (τ : ℝ) * (φ u).toReal - (τ : ℝ) * (φ y).toReal ≤ 0 := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hτ]
  rcases eq_or_ne (φ u) ⊤ with hu | hu
  · simp [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ H) hu, hu]
  · rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hφ.ne_bot hu]
    refine ⟨fun h ↦ ⟨hu, fun y hy ↦ ?_⟩, fun ⟨_, h⟩ y hy ↦ ?_⟩
    · have hsub := h y hy
      rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm] at hsub
      have hmul := mul_le_mul_of_nonneg_left hsub hτ_pos.le
      have hcancel : (τ : ℝ) * ((τ : ℝ)⁻¹ * ⟪x - u, y - u⟫_ℝ) = ⟪x - u, y - u⟫_ℝ :=
        mul_inv_cancel_left₀ hτ_pos.ne' _
      linarith
    · rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm]
      have hle : (τ : ℝ) * (φ u).toReal + ⟪x - u, y - u⟫_ℝ ≤ (τ : ℝ) * (φ y).toReal := by
        linarith [h y hy]
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hτ_pos.le)
      have h1 : (τ : ℝ)⁻¹ * ((τ : ℝ) * (φ u).toReal + ⟪x - u, y - u⟫_ℝ) =
          (φ u).toReal + (τ : ℝ)⁻¹ * ⟪x - u, y - u⟫_ℝ := by
        rw [mul_add, inv_mul_cancel_left₀ hτ_pos.ne']
      have h2 : (τ : ℝ)⁻¹ * ((τ : ℝ) * (φ y).toReal) = (φ y).toReal :=
        inv_mul_cancel_left₀ hτ_pos.ne' _
      linarith

/-- **Rockafellar's maximal monotonicity of the convex subdifferential on a Hilbert space**: if
$\varphi : H \to \overline{\mathbb{R}}$ is proper, lower semicontinuous, and has convex real
epigraph on a complete real inner product space $H$, then `TauCeti.subdifferential (innerₗ H) φ` is
maximally monotone. -/
theorem isMaximalMonotone_subdifferential (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ) :
    MonotoneOperator.IsMaximalMonotone (TauCeti.subdifferential (innerₗ H) φ) := by
  refine (MonotoneOperator.isSetMonotone_subdifferential φ).isMaximalMonotone_of_surjective_id_add
    fun y ↦ ⟨TauCeti.proximalMap φ 1 y, ?_⟩
  simpa using TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc zero_lt_one y

/-- Agreement between `TauCeti.proximalMap φ τ` and the maximal-monotone operator resolvent
`MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) φ) (τ : ℝ)` for $\tau > 0$. -/
theorem proximalMap_eq_resolvent_subdifferential (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (x : H) :
    TauCeti.proximalMap φ τ x =
      MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) φ) (τ : ℝ) x := by
  rw [(isMaximalMonotone_subdifferential hφ hconv hlsc).eq_resolvent_iff_mem
    (NNReal.coe_pos.mpr hτ)]
  exact TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x

/-- Unit-step specialization: `TauCeti.proximalMap φ 1 x` equals the canonical resolvent
`MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) φ) 1 x`. -/
theorem proximalMap_one_eq_resolvent_subdifferential (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (x : H) :
    TauCeti.proximalMap φ 1 x =
      MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) φ) 1 x := by
  simpa using proximalMap_eq_resolvent_subdifferential hφ hconv hlsc zero_lt_one x

/-- Counterexample refuting the reversed-sign resolvent inequality
$\langle x - J_\varphi(x), y - J_\varphi(x) \rangle + \varrho\varphi(y) -
\varrho\varphi(J_\varphi(x)) \le 0$ on the proper lower semicontinuous convex function
$\varphi(z) = \frac{1}{2}\|z\|^2$ on $\mathbb{R}$ at $\tau = \varrho = 1$, $x = y = 2$. -/
theorem resolvent_lemma_sign_counterexample :
    let φ : ℝ → EReal := fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)
    TauCeti.IsProper φ ∧
      Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous φ ∧
      ¬ (⟪(2 : ℝ) - TauCeti.proximalMap φ 1 2, (2 : ℝ) - TauCeti.proximalMap φ 1 2⟫_ℝ +
          1 * (φ 2).toReal - 1 * (φ (TauCeti.proximalMap φ 1 2)).toReal ≤ 0) := by
  intro φ
  refine ⟨TauCeti.isProper_half_norm_sq, TauCeti.convex_epigraph_half_norm_sq,
    TauCeti.lowerSemicontinuous_half_norm_sq, ?_⟩
  have hprox : TauCeti.proximalMap φ 1 (2 : ℝ) = 1 := by
    rw [TauCeti.proximalMap_half_norm_sq]
    norm_num
  rw [hprox]
  dsimp [φ]
  simp only [starRingEnd_apply, star_trivial]
  norm_num

/-- Counterexample showing that even with the repaired sign
$\langle x - \mathrm{prox}_{\tau\varphi}(x), y - \mathrm{prox}_{\tau\varphi}(x) \rangle +
\varrho\varphi(\mathrm{prox}_{\tau\varphi}(x)) - \varrho\varphi(y) \le 0$, the multiplier
$\varrho$ must match the resolvent step $\tau$: on $\varphi(z) = \frac{1}{2}\|z\|^2$ with
$\tau = 1$, $\varrho = 3$, $x = 2$, $y = 0$, the left-hand side equals $1/2 > 0$. -/
theorem resolvent_lemma_step_coupling_counterexample :
    let φ : ℝ → EReal := fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)
    TauCeti.IsProper φ ∧
      Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous φ ∧
      ¬ (⟪(2 : ℝ) - TauCeti.proximalMap φ 1 2, (0 : ℝ) - TauCeti.proximalMap φ 1 2⟫_ℝ +
          3 * (φ (TauCeti.proximalMap φ 1 2)).toReal - 3 * (φ 0).toReal ≤ 0) := by
  intro φ
  refine ⟨TauCeti.isProper_half_norm_sq, TauCeti.convex_epigraph_half_norm_sq,
    TauCeti.lowerSemicontinuous_half_norm_sq, ?_⟩
  have hprox : TauCeti.proximalMap φ 1 (2 : ℝ) = 1 := by
    rw [TauCeti.proximalMap_half_norm_sq]
    norm_num
  rw [hprox]
  dsimp [φ]
  simp only [starRingEnd_apply, star_trivial]
  norm_num

end ResolventLemma

/-! ### 3. Forward–Backward Fixed-Point Reformulation and Contraction Solvability -/

section ForwardBackwardDef

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]

/-- The *forward–backward splitting map* $x \mapsto \mathrm{prox}_{\tau \varphi}(x - \lambda T(x))$
associated with an operator $T : H \to H$, a regularizer $\varphi : H \to \overline{\mathbb{R}}$,
proximal parameter $\tau \in \mathbb{R}_{\ge 0}$, and forward step $\lambda \in \mathbb{R}$. -/
noncomputable def forwardBackwardMap (T : H → H) (φ : H → EReal) (τ : ℝ≥0) (lam : ℝ) (x : H) : H :=
  TauCeti.proximalMap φ τ (x - lam • T x)

/-- Function-level definitional formula for `forwardBackwardMap`. -/
theorem forwardBackwardMap_def (T : H → H) (φ : H → EReal) (τ : ℝ≥0) (lam : ℝ) :
    forwardBackwardMap T φ τ lam = fun x ↦ TauCeti.proximalMap φ τ (x - lam • T x) :=
  rfl

/-- Pointwise evaluation formula for `forwardBackwardMap`. -/
@[simp, grind =]
theorem forwardBackwardMap_apply (T : H → H) (φ : H → EReal) (τ : ℝ≥0) (lam : ℝ) (x : H) :
    forwardBackwardMap T φ τ lam x = TauCeti.proximalMap φ τ (x - lam • T x) :=
  rfl

end ForwardBackwardDef

section ForwardBackwardTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a nontrivial real inner product space, any $\mu$-strongly monotone and $L$-Lipschitz operator
satisfies $\mu \le L$. -/
theorem le_of_isStronglyMonotoneOperator_of_lipschitzWith [Nontrivial H] {μ : ℝ} {L : ℝ≥0}
    {T : H → H} (hμ : IsStronglyMonotoneOperator μ T) (hL : LipschitzWith L T) :
    μ ≤ (L : ℝ) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have h1 : μ * ‖x - y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ := isStronglyMonotoneOperator_iff.mp hμ x y
  have h2 : ⟪T x - T y, x - y⟫_ℝ ≤ ‖T x - T y‖ * ‖x - y‖ := real_inner_le_norm _ _
  have hL_norm : ‖T x - T y‖ ≤ (L : ℝ) * ‖x - y‖ :=
    (lipschitzWith_iff_forall_norm_sub_le.mp hL) x y
  have h3 : ‖T x - T y‖ * ‖x - y‖ ≤ (L : ℝ) * ‖x - y‖ ^ 2 := by
    have hl := mul_le_mul_of_nonneg_right hL_norm hpos.le
    linarith [show (L : ℝ) * ‖x - y‖ * ‖x - y‖ = (L : ℝ) * ‖x - y‖ ^ 2 by ring]
  exact le_of_mul_le_mul_right (h1.trans (h2.trans h3)) (sq_pos_of_pos hpos)

/-- On a nontrivial real inner product space, if $T$ is $\mu$-strongly monotone and $L$-Lipschitz
and $\lambda \ge 0$, then $0 \le 1 - 2 \lambda \mu + \lambda^2 L^2$. -/
theorem one_sub_two_mul_add_sq_nonneg [Nontrivial H] {μ lam : ℝ} {L : ℝ≥0} {T : H → H}
    (hμ : IsStronglyMonotoneOperator μ T) (hL : LipschitzWith L T) (hlam : 0 ≤ lam) :
    0 ≤ 1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2 := by
  have hμL : μ ≤ (L : ℝ) := le_of_isStronglyMonotoneOperator_of_lipschitzWith hμ hL
  have hmul : 2 * lam * μ ≤ 2 * lam * (L : ℝ) :=
    mul_le_mul_of_nonneg_left hμL (mul_nonneg zero_le_two hlam)
  nlinarith [sq_nonneg (1 - lam * (L : ℝ))]

/-- If $L > 0$, $\lambda > 0$, $\lambda < 2 \mu / L^2$, and
$0 \le 1 - 2 \lambda \mu + \lambda^2 L^2$, then the forward–backward contraction factor satisfies
$\sqrt{1 - 2 \lambda \mu + \lambda^2 L^2} < 1$. -/
theorem sqrt_one_sub_two_mul_add_sq_lt_one {μ lam : ℝ} {L : ℝ≥0} (hL_pos : 0 < L)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 2 * μ / (L : ℝ) ^ 2)
    (hnonneg : 0 ≤ 1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2) :
    Real.sqrt (1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2) < 1 := by
  have hL_real : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL_pos
  have hlt : lam * (L : ℝ) ^ 2 < 2 * μ := (lt_div_iff₀ (sq_pos_of_pos hL_real)).mp hlam_lt
  have hrad_lt : 1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2 < 1 := by
    nlinarith [mul_lt_mul_of_pos_left hlt hlam_pos]
  simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hnonneg hrad_lt

variable [CompleteSpace H] {φ : H → EReal} {τ : ℝ≥0}

/-- **Scaled forward–backward fixed-point characterization**: for proper lower semicontinuous
$\varphi$ with convex real epigraph on a Hilbert space and $\tau > 0$,
$x = \mathrm{prox}_{\tau \varphi}(x - \lambda T(x))$ if and only if $x$ solves the scaled MVI
`IsMVISolution ((lam / (τ : ℝ)) • T) φ x`. -/
theorem eq_forwardBackwardMap_iff_isMVISolution (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) {T : H → H} {lam : ℝ} {x : H} :
    x = forwardBackwardMap T φ τ lam x ↔ IsMVISolution ((lam / (τ : ℝ)) • T) φ x := by
  rw [forwardBackwardMap_apply,
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hτ,
    isMVISolution_iff_neg_mem_subdifferential]
  have hvec : ((τ : ℝ)⁻¹ • (x - lam • T x - x)) = -(((lam / (τ : ℝ)) • T) x) := by
    rw [show x - lam • T x - x = -(lam • T x) by abel, smul_neg, smul_smul, Pi.smul_apply,
      div_eq_inv_mul]
  rw [hvec]

/-- **Fixed-point characterization of mixed variational inequalities**: for proper lower
semicontinuous $\varphi$ with convex real epigraph on a Hilbert space and $\tau > 0$, $x$ solves
`IsMVISolution T φ x` if and only if $x = \mathrm{prox}_{\tau \varphi}(x - \tau T(x))$. -/
theorem isMVISolution_iff_fixedPoint_proximalMap (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) {T : H → H} {x : H} :
    IsMVISolution T φ x ↔ x = TauCeti.proximalMap φ τ (x - (τ : ℝ) • T x) := by
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hτ).ne'
  have heq := eq_forwardBackwardMap_iff_isMVISolution hφ hconv hlsc hτ (T := T) (lam := (τ : ℝ))
    (x := x)
  rw [div_self hτ_ne, one_smul, forwardBackwardMap_apply] at heq
  exact heq.symm

/-- **Unit-step fixed-point characterization**: $x$ solves `IsMVISolution T φ x` if and only if
$x = \mathrm{prox}_{\varphi}(x - T(x))$ (`τ = 1`). -/
theorem isMVISolution_iff_fixedPoint_proximalMap_one (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    {T : H → H} {x : H} :
    IsMVISolution T φ x ↔ x = TauCeti.proximalMap φ 1 (x - T x) := by
  simpa using isMVISolution_iff_fixedPoint_proximalMap hφ hconv hlsc zero_lt_one (T := T) (x := x)

/-- Counterexample refuting the reversed-sign inequality
$\langle T(x), y - x \rangle + \varphi(x) - \varphi(y) \le 0$ for fixed points of
$\mathrm{prox}_{\varphi}(x - T(x))$: for $\varphi(z) = \frac{1}{2}\|z\|^2$ and $T \equiv 1$ on
$\mathbb{R}$, $x = -1$ is a fixed point and MVI solution, yet at $y = 0$ the expression equals
$3/2 > 0$. -/
theorem kinder_proposition_sign_counterexample :
    let φ : ℝ → EReal := fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)
    let T : ℝ → ℝ := fun _ ↦ 1
    (-1 : ℝ) = forwardBackwardMap T φ 1 1 (-1) ∧
      IsMVISolution T φ (-1) ∧
      ¬ (⟪T (-1), (0 : ℝ) - (-1)⟫_ℝ + (φ (-1)).toReal - (φ 0).toReal ≤ 0) := by
  intro φ T
  have hfix : (-1 : ℝ) = forwardBackwardMap T φ 1 1 (-1) := by
    rw [forwardBackwardMap_apply, TauCeti.proximalMap_half_norm_sq]
    dsimp [T]
    norm_num
  refine ⟨hfix, ?_, ?_⟩
  · exact (isMVISolution_iff_fixedPoint_proximalMap_one TauCeti.isProper_half_norm_sq
      TauCeti.convex_epigraph_half_norm_sq TauCeti.lowerSemicontinuous_half_norm_sq).mpr
      (by simpa only [forwardBackwardMap_apply, one_smul] using hfix)
  · dsimp [φ, T]
    simp only [starRingEnd_apply, star_trivial]
    norm_num

/-- Counterexample showing that $x = \mathrm{prox}_{\tau\varphi}(x - \lambda T(x))$ need not solve
`IsMVISolution T φ x` when $\lambda \ne \tau$: for $\varphi(z) = \frac{1}{2}\|z\|^2$, $T \equiv 1$,
$\tau = 1$, and $\lambda = 2$, $x = -2$ is a fixed point while `IsMVISolution T φ (-2)` fails at
$y = -1$. -/
theorem kinder_proposition_step_coupling_counterexample :
    let φ : ℝ → EReal := fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)
    let T : ℝ → ℝ := fun _ ↦ 1
    (-2 : ℝ) = forwardBackwardMap T φ 1 2 (-2) ∧ ¬ IsMVISolution T φ (-2) := by
  intro φ T
  refine ⟨?_, ?_⟩
  · rw [forwardBackwardMap_apply, TauCeti.proximalMap_half_norm_sq]
    dsimp [T]
    norm_num
  · intro hmvi
    have hcoe := (isMVISolution_coe_iff (T := T) (f := fun z : ℝ ↦ ‖z‖ ^ 2 / 2)).mp hmvi (-1)
    dsimp [T] at hcoe
    simp only [starRingEnd_apply, star_trivial] at hcoe
    norm_num at hcoe

/-- If $T : H \to H$ is $L$-Lipschitz, then `forwardBackwardMap T φ τ lam` is
$(1 + |\lambda| L)$-Lipschitz. -/
theorem lipschitzWith_forwardBackwardMap (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) {L : ℝ≥0} {T : H → H} (hT : LipschitzWith L T) (lam : ℝ) :
    LipschitzWith (1 + ‖lam‖₊ * L) (forwardBackwardMap T φ τ lam) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hprox : ‖forwardBackwardMap T φ τ lam x - forwardBackwardMap T φ τ lam y‖ ≤
      ‖(x - lam • T x) - (y - lam • T y)‖ := by
    have hd := (TauCeti.lipschitzWith_proximalMap hφ hconv hlsc hτ).dist_le_mul
      (x - lam • T x) (y - lam • T y)
    simpa only [forwardBackwardMap_apply, NNReal.coe_one, one_mul, dist_eq_norm] using hd
  have hT_norm : ‖T x - T y‖ ≤ (L : ℝ) * ‖x - y‖ :=
    (lipschitzWith_iff_forall_norm_sub_le.mp hT) x y
  calc ‖forwardBackwardMap T φ τ lam x - forwardBackwardMap T φ τ lam y‖
      ≤ ‖(x - y) - lam • (T x - T y)‖ := by
        refine hprox.trans_eq (congrArg norm ?_)
        rw [smul_sub]
        abel
    _ ≤ ‖x - y‖ + ‖lam • (T x - T y)‖ := norm_sub_le _ _
    _ = ‖x - y‖ + |lam| * ‖T x - T y‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖x - y‖ + |lam| * ((L : ℝ) * ‖x - y‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hT_norm (abs_nonneg lam)) _
    _ = ((1 + ‖lam‖₊ * L : ℝ≥0) : ℝ) * ‖x - y‖ := by
        push_cast
        rw [Real.norm_eq_abs]
        ring

/-- **Forward–backward contraction estimate**: if $T$ is $\mu$-strongly monotone and $L$-Lipschitz
and $\lambda \ge 0$, then for $\tau > 0$ and all $x, y \in H$,
$\|G(x) - G(y)\| \le \sqrt{1 - 2 \lambda \mu + \lambda^2 L^2}\, \|x - y\|$ where
$G = \text{`forwardBackwardMap T φ τ lam`}$. -/
theorem norm_forwardBackwardMap_sub_le (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) {μ lam : ℝ} {L : ℝ≥0} {T : H → H} (hμ : IsStronglyMonotoneOperator μ T)
    (hL : LipschitzWith L T) (hlam : 0 ≤ lam) (x y : H) :
    ‖forwardBackwardMap T φ τ lam x - forwardBackwardMap T φ τ lam y‖ ≤
      Real.sqrt (1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2) * ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hprox : ‖forwardBackwardMap T φ τ lam x - forwardBackwardMap T φ τ lam y‖ ≤
        ‖(x - y) - lam • (T x - T y)‖ := by
      have hd := (TauCeti.lipschitzWith_proximalMap hφ hconv hlsc hτ).dist_le_mul
        (x - lam • T x) (y - lam • T y)
      have h1 : ‖forwardBackwardMap T φ τ lam x - forwardBackwardMap T φ τ lam y‖ ≤
          ‖(x - lam • T x) - (y - lam • T y)‖ := by
        simpa only [forwardBackwardMap_apply, NNReal.coe_one, one_mul, dist_eq_norm] using hd
      refine h1.trans_eq (congrArg norm ?_)
      rw [smul_sub]
      abel
    have hinner : μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, T x - T y⟫_ℝ := by
      rw [real_inner_comm]
      exact isStronglyMonotoneOperator_iff.mp hμ x y
    have hL_norm : ‖T x - T y‖ ≤ (L : ℝ) * ‖x - y‖ :=
      (lipschitzWith_iff_forall_norm_sub_le.mp hL) x y
    have hnorm_T : ‖T x - T y‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
      have h := mul_self_le_mul_self (norm_nonneg _) hL_norm
      linarith [show ((L : ℝ) * ‖x - y‖) * ((L : ℝ) * ‖x - y‖) = (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 by ring,
        sq ‖T x - T y‖]
    have hsq : ‖(x - y) - lam • (T x - T y)‖ ^ 2 ≤
        (1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2) * ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [mul_le_mul_of_nonneg_left hinner (mul_nonneg zero_le_two hlam),
        mul_le_mul_of_nonneg_left hnorm_T (sq_nonneg lam)]
    have hrad_nn : 0 ≤ 1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2 :=
      nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hsq)
        (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy))
    have hsq' : ‖(x - y) - lam • (T x - T y)‖ ^ 2 ≤
        (Real.sqrt (1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2) * ‖x - y‖) ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt hrad_nn]
    exact hprox.trans ((abs_le_of_sq_le_sq' hsq'
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2)

/-- **Banach contraction fixed-point existence and uniqueness for `forwardBackwardMap`**: if $T$ is
$\mu$-strongly monotone and $L$-Lipschitz with $L > 0$, $\tau > 0$, and $0 < \lambda < 2 \mu / L^2$,
then `forwardBackwardMap T φ τ lam` admits a unique fixed point in $H$. -/
theorem existsUnique_fixedPoint_forwardBackwardMap (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) {μ lam : ℝ} {L : ℝ≥0} {T : H → H} (hμ : IsStronglyMonotoneOperator μ T)
    (hL : LipschitzWith L T) (hL_pos : 0 < L) (hlam_pos : 0 < lam)
    (hlam_lt : lam < 2 * μ / (L : ℝ) ^ 2) :
    ∃! xStar : H, forwardBackwardMap T φ τ lam xStar = xStar := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · exact ⟨0, Subsingleton.elim _ _, fun y _ ↦ Subsingleton.elim y 0⟩
  · let q : ℝ≥0 := ⟨Real.sqrt (1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2), Real.sqrt_nonneg _⟩
    have hq_lt : q < 1 := by
      exact_mod_cast sqrt_one_sub_two_mul_add_sq_lt_one hL_pos hlam_pos hlam_lt
        (one_sub_two_mul_add_sq_nonneg hμ hL hlam_pos.le)
    have hlip : LipschitzWith q (forwardBackwardMap T φ τ lam) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simp only [q, dist_eq_norm]
        exact norm_forwardBackwardMap_sub_le hφ hconv hlsc hτ hμ hL hlam_pos.le x y
    have hcontr : ContractingWith q (forwardBackwardMap T φ τ lam) := ⟨hq_lt, hlip⟩
    obtain ⟨xStar, hxStar, -, -⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
    refine ⟨xStar, hxStar, fun y hy ↦ ?_⟩
    exact (hcontr.eq_or_edist_eq_top_of_fixedPoints hy hxStar).resolve_right (edist_ne_top y xStar)

/-- **Existence and uniqueness of MVI solutions at a contraction step $\tau = \lambda$**: if
$\tau > 0$, $(\tau : \mathbb{R}) = \lambda$, and $\lambda < 2 \mu / L^2$ for $\mu$-strongly monotone
and $L$-Lipschitz $T$ ($L > 0$), then $(T, \varphi)$ admits a unique MVI solution. -/
theorem existsUnique_isMVISolution_of_step (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) {μ lam : ℝ} {L : ℝ≥0} {T : H → H} (hμ : IsStronglyMonotoneOperator μ T)
    (hL : LipschitzWith L T) (hL_pos : 0 < L) (hτ_eq : (τ : ℝ) = lam)
    (hlam_lt : lam < 2 * μ / (L : ℝ) ^ 2) :
    ∃! xStar : H, IsMVISolution T φ xStar := by
  have hlam_pos : 0 < lam := hτ_eq ▸ NNReal.coe_pos.mpr hτ
  obtain ⟨xStar, hxStar, huniq⟩ :=
    existsUnique_fixedPoint_forwardBackwardMap hφ hconv hlsc hτ hμ hL hL_pos hlam_pos hlam_lt
  have hiff : ∀ x : H, IsMVISolution T φ x ↔ forwardBackwardMap T φ τ lam x = x := fun x ↦ by
    rw [← hτ_eq, forwardBackwardMap_apply, eq_comm]
    exact isMVISolution_iff_fixedPoint_proximalMap hφ hconv hlsc hτ
  exact ⟨xStar, (hiff xStar).mpr hxStar, fun y hy ↦ huniq y ((hiff y).mp hy)⟩

/-- **Global existence and uniqueness of MVI solutions for strongly monotone Lipschitz operators**:
on a complete real inner product space, if $\varphi$ is proper, lower semicontinuous, and has convex
real epigraph, and $T$ is $\mu$-strongly monotone ($\mu > 0$) and $L$-Lipschitz ($L > 0$), then
there exists a unique $x^* \in H$ solving `IsMVISolution T φ xStar`. -/
theorem existsUnique_isMVISolution_of_stronglyMonotone_lipschitz (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    {μ : ℝ} {L : ℝ≥0} {T : H → H} (hμ : IsStronglyMonotoneOperator μ T) (hμ_pos : 0 < μ)
    (hL : LipschitzWith L T) (hL_pos : 0 < L) :
    ∃! xStar : H, IsMVISolution T φ xStar := by
  have hL_real : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL_pos
  have hstep_pos : 0 < μ / (L : ℝ) ^ 2 := div_pos hμ_pos (sq_pos_of_pos hL_real)
  let τ₀ : ℝ≥0 := ⟨μ / (L : ℝ) ^ 2, hstep_pos.le⟩
  have hτ₀ : 0 < τ₀ := NNReal.coe_pos.mp hstep_pos
  have hlt : μ / (L : ℝ) ^ 2 < 2 * μ / (L : ℝ) ^ 2 := by
    rw [div_lt_div_iff_of_pos_right (sq_pos_of_pos hL_real)]
    linarith
  exact existsUnique_isMVISolution_of_step hφ hconv hlsc hτ₀ hμ hL hL_pos rfl hlt

end ForwardBackwardTheory

/-! ### 4. Trajectory Convergence to the Solution Set and Exponential Decay -/

section TrajectoryConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A continuous-time trajectory $x : \mathbb{R} \to H$ *converges to the MVI solution set*
`mviSolutionSet T φ` as $t \to +\infty$ if `mviSolutionSet T φ` is nonempty and
$\mathrm{infDist}(x(t), \mathrm{mviSolutionSet}\; T\; \varphi) \to 0$. -/
def ConvergesToSolutionSet (T : H → H) (φ : H → EReal) (x : ℝ → H) : Prop :=
  (mviSolutionSet T φ).Nonempty ∧
    Tendsto (fun t ↦ Metric.infDist (x t) (mviSolutionSet T φ)) atTop (𝓝 0)

/-- Definitional equality for `ConvergesToSolutionSet`. -/
theorem convergesToSolutionSet_def (T : H → H) (φ : H → EReal) (x : ℝ → H) :
    ConvergesToSolutionSet T φ x =
      ((mviSolutionSet T φ).Nonempty ∧
        Tendsto (fun t ↦ Metric.infDist (x t) (mviSolutionSet T φ)) atTop (𝓝 0)) := by
  rfl

/-- Unfolding characterization of `ConvergesToSolutionSet`. -/
@[simp, grind =]
theorem convergesToSolutionSet_iff {T : H → H} {φ : H → EReal} {x : ℝ → H} :
    ConvergesToSolutionSet T φ x ↔
      (mviSolutionSet T φ).Nonempty ∧
        Tendsto (fun t ↦ Metric.infDist (x t) (mviSolutionSet T φ)) atTop (𝓝 0) :=
  Iff.rfl

/-- If $x(t) \to x^*$ as $t \to +\infty$ for some MVI solution $x^*$, then $x$ converges to
`mviSolutionSet T φ`. -/
theorem convergesToSolutionSet_of_tendsto {T : H → H} {φ : H → EReal} {xStar : H} {x : ℝ → H}
    (hsol : IsMVISolution T φ xStar) (hx : Tendsto x atTop (𝓝 xStar)) :
    ConvergesToSolutionSet T φ x := by
  rw [convergesToSolutionSet_iff]
  refine ⟨⟨xStar, mem_mviSolutionSet_iff.mpr hsol⟩,
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun t ↦ Metric.infDist_le_dist_of_mem (mem_mviSolutionSet_iff.mpr hsol)) ?_⟩
  exact tendsto_iff_dist_tendsto_zero.mp hx

end TrajectoryConvergence

section PositionExpDecay

variable {H : Type*} [NormedAddCommGroup H]

private lemma tendsto_of_norm_sub_le_mul_exp {xStar : H} {C η t₀ : ℝ} {x : ℝ → H} (hη : 0 < η)
    (hbound : ∀ t : ℝ, t₀ ≤ t → ‖x t - xStar‖ ≤ C * Real.exp (-η * (t - t₀))) :
    Tendsto x atTop (𝓝 xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hshift : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  have hneg : Tendsto (fun t : ℝ ↦ -η * (t - t₀)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hη) hshift
  have hexp : Tendsto (fun t : ℝ ↦ C * Real.exp (-η * (t - t₀))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul C
  exact squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg (x t - xStar))
    ((eventually_ge_atTop t₀).mono hbound) hexp

/-- First-order position-norm exponential decay toward $x^*$ from initial time $t_0$:
$\|x(t) - x^*\| \le \rho \|x(t_0) - x^*\| e^{-\eta (t - t_0)}$ for all $t \ge t_0$. -/
def HasPositionExpDecay (xStar : H) (ρ η t₀ : ℝ) (x : ℝ → H) : Prop :=
  ∀ t : ℝ, t₀ ≤ t → ‖x t - xStar‖ ≤ ρ * ‖x t₀ - xStar‖ * Real.exp (-η * (t - t₀))

/-- Definitional equality for `HasPositionExpDecay`. -/
theorem hasPositionExpDecay_def (xStar : H) (ρ η t₀ : ℝ) (x : ℝ → H) :
    HasPositionExpDecay xStar ρ η t₀ x =
      (∀ t : ℝ, t₀ ≤ t → ‖x t - xStar‖ ≤ ρ * ‖x t₀ - xStar‖ * Real.exp (-η * (t - t₀))) := by
  rfl

/-- Unfolding characterization of `HasPositionExpDecay`. -/
@[simp, grind =]
theorem hasPositionExpDecay_iff {xStar : H} {ρ η t₀ : ℝ} {x : ℝ → H} :
    HasPositionExpDecay xStar ρ η t₀ x ↔
      ∀ t : ℝ, t₀ ≤ t → ‖x t - xStar‖ ≤ ρ * ‖x t₀ - xStar‖ * Real.exp (-η * (t - t₀)) :=
  Iff.rfl

/-- Any trajectory satisfying `HasPositionExpDecay` with rate $\eta > 0$ converges to $x^*$ as
$t \to +\infty$. -/
theorem HasPositionExpDecay.tendsto_atTop {xStar : H} {ρ η t₀ : ℝ} {x : ℝ → H} (hη : 0 < η)
    (hdec : HasPositionExpDecay xStar ρ η t₀ x) :
    Tendsto x atTop (𝓝 xStar) :=
  tendsto_of_norm_sub_le_mul_exp hη hdec

end PositionExpDecay

section ThirdOrderExpDecay

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Third-order state-norm exponential decay toward $x^*$ from initial time $t_0$:
$\|x(t) - x^*\| \le \rho \sqrt{\|x(t_0) - x^*\|^2 + \|\dot{x}(t_0)\|^2 + \|\ddot{x}(t_0)\|^2}
e^{-\eta (t - t_0)}$ for all $t \ge t_0$. -/
def HasThirdOrderExpDecay (xStar : H) (ρ η t₀ : ℝ) (x : ℝ → H) : Prop :=
  ∀ t : ℝ, t₀ ≤ t →
    ‖x t - xStar‖ ≤
      ρ * Real.sqrt (‖x t₀ - xStar‖ ^ 2 + ‖deriv x t₀‖ ^ 2 + ‖deriv (deriv x) t₀‖ ^ 2) *
        Real.exp (-η * (t - t₀))

/-- Definitional equality for `HasThirdOrderExpDecay`. -/
theorem hasThirdOrderExpDecay_def (xStar : H) (ρ η t₀ : ℝ) (x : ℝ → H) :
    HasThirdOrderExpDecay xStar ρ η t₀ x =
      (∀ t : ℝ, t₀ ≤ t →
        ‖x t - xStar‖ ≤
          ρ * Real.sqrt (‖x t₀ - xStar‖ ^ 2 + ‖deriv x t₀‖ ^ 2 + ‖deriv (deriv x) t₀‖ ^ 2) *
            Real.exp (-η * (t - t₀))) := by
  rfl

/-- Unfolding characterization of `HasThirdOrderExpDecay`. -/
@[simp, grind =]
theorem hasThirdOrderExpDecay_iff {xStar : H} {ρ η t₀ : ℝ} {x : ℝ → H} :
    HasThirdOrderExpDecay xStar ρ η t₀ x ↔
      ∀ t : ℝ, t₀ ≤ t →
        ‖x t - xStar‖ ≤
          ρ * Real.sqrt (‖x t₀ - xStar‖ ^ 2 + ‖deriv x t₀‖ ^ 2 + ‖deriv (deriv x) t₀‖ ^ 2) *
            Real.exp (-η * (t - t₀)) :=
  Iff.rfl

/-- Position-norm exponential decay with $\rho \ge 0$ implies `HasThirdOrderExpDecay` with the same
constants $(\rho, \eta, t_0)$. -/
theorem HasPositionExpDecay.hasThirdOrderExpDecay {xStar : H} {ρ η t₀ : ℝ} {x : ℝ → H}
    (hρ : 0 ≤ ρ) (hdec : HasPositionExpDecay xStar ρ η t₀ x) :
    HasThirdOrderExpDecay xStar ρ η t₀ x := by
  intro t ht
  refine (hdec t ht).trans ?_
  have hle_sqrt : ‖x t₀ - xStar‖ ≤
      Real.sqrt (‖x t₀ - xStar‖ ^ 2 + ‖deriv x t₀‖ ^ 2 + ‖deriv (deriv x) t₀‖ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (x t₀ - xStar))]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖deriv x t₀‖, sq_nonneg ‖deriv (deriv x) t₀‖])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_sqrt hρ) (Real.exp_nonneg _)

/-- Any trajectory satisfying `HasThirdOrderExpDecay` with rate $\eta > 0$ converges to $x^*$ as
$t \to +\infty$. -/
theorem HasThirdOrderExpDecay.tendsto_atTop {xStar : H} {ρ η t₀ : ℝ} {x : ℝ → H} (hη : 0 < η)
    (hdec : HasThirdOrderExpDecay xStar ρ η t₀ x) :
    Tendsto x atTop (𝓝 xStar) :=
  tendsto_of_norm_sub_le_mul_exp hη hdec

end ThirdOrderExpDecay

section ThirdOrderSolutionSet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Any trajectory satisfying `HasThirdOrderExpDecay` toward an MVI solution $x^*$ with rate
$\eta > 0$ converges to `mviSolutionSet T φ`. -/
theorem HasThirdOrderExpDecay.convergesToSolutionSet {T : H → H} {φ : H → EReal} {xStar : H}
    {ρ η t₀ : ℝ} {x : ℝ → H} (hsol : IsMVISolution T φ xStar) (hη : 0 < η)
    (hdec : HasThirdOrderExpDecay xStar ρ η t₀ x) :
    ConvergesToSolutionSet T φ x :=
  convergesToSolutionSet_of_tendsto hsol (hdec.tendsto_atTop hη)

end ThirdOrderSolutionSet

end Papers.arxiv_2406_19345
