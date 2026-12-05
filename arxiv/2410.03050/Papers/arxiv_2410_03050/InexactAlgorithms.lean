module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Romero, Damián Fernández, and Germán
   Ariel Torres, "Enhancing sharp augmented Lagrangian methods with smoothing techniques for
   nonlinear programming", arXiv:2410.03050 (v1), https://arxiv.org/abs/2410.03050. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Formalization license: Apache-2.0.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03050.PrimalStationarity

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Convergence of Fixed- and Varying-Smoothing Inexact Sharp Augmented Lagrangian Algorithms

Stopping-criterion characterizations, cluster-point shift equivalences, $C^1$ continuity of
Lagrangian derivative operators, smoothing-ratio and smoothing-parameter bounds, global
convergence to KKT or infeasibility-stationary points for both the fixed-smoothing and
varying-smoothing inexact sharp augmented Lagrangian methods, and concrete $\mathbb{R}^2$
non-vacuity witnesses under standard Lean axioms.

## Main declarations

- **Stopping criterion & cluster-point helpers**: `Papers.arxiv_2410_03050.kktResidual_nonneg`,
  `Papers.arxiv_2410_03050.approx_kkt_of_kktResidual_le`,
  `Papers.arxiv_2410_03050.kktResidual_eq_zero_iff`,
  `Papers.arxiv_2410_03050.mapClusterPt_atTop_iff_subseq`,
  `Papers.arxiv_2410_03050.mapClusterPt_shift_iff`,
  `Papers.arxiv_2410_03050.mapClusterPt_atTop_iff_subseq_succ`,
  `Papers.arxiv_2410_03050.continuous_adjoint_fderiv_apply`,
  `Papers.arxiv_2410_03050.tendsto_adjoint_fderiv_apply`.
- **Fixed-smoothing method**:
  `Papers.arxiv_2410_03050.fixedSmooth_eventually_norm_h_div_t_le_of_isBounded_r`,
  `Papers.arxiv_2410_03050.fixedSmooth_tendsto_h_zero_of_isBounded_r`,
  `Papers.arxiv_2410_03050.fixedSmooth_isNLPStationary_of_isBounded_r`,
  `Papers.arxiv_2410_03050.fixedSmooth_isInfeasibilityStationary_of_unbounded_r`,
  `Papers.arxiv_2410_03050.fixedSmooth_stationary_dichotomy`.
- **Varying-smoothing method & smoothing-ratio bounds**:
  `Papers.arxiv_2410_03050.abs_deriv_barrierAugLag_le_iff`,
  `Papers.arxiv_2410_03050.varyingSmooth_norm_h_div_t_le`,
  `Papers.arxiv_2410_03050.varyingSmooth_eventually_two_mul_eps_lt_r`,
  `Papers.arxiv_2410_03050.varyingSmooth_t_succ_le`,
  `Papers.arxiv_2410_03050.varyingSmooth_isBounded_norm_h_div_t`,
  `Papers.arxiv_2410_03050.varyingSmooth_isBounded_inv_t_smul_h_succ`,
  `Papers.arxiv_2410_03050.varyingSmooth_isBounded_t_of_isBounded_h`,
  `Papers.arxiv_2410_03050.varyingSmooth_isNLPStationary_of_isBounded_r`,
  `Papers.arxiv_2410_03050.varyingSmooth_isInfeasibilityStationary_of_unbounded_r`,
  `Papers.arxiv_2410_03050.varyingSmooth_stationary_dichotomy`.
- **Planar non-vacuity witnesses**: `Papers.arxiv_2410_03050.planarHalfNormSq`,
  `Papers.arxiv_2410_03050.planarAffineCon`, `Papers.arxiv_2410_03050.planarInfeasCon`,
  `Papers.arxiv_2410_03050.exists_planar_bounded_fixed_and_varying_witness`,
  `Papers.arxiv_2410_03050.exists_planar_unbounded_fixed_and_varying_witness`.

## Source correspondence

Corresponds to `paper_ROMERO.tex` (`arXiv:2410.03050v1`),
lines 438–665: Subsection 3.1 (lines 438–550, proposition at
lines 505–548) and Subsection 3.2 (lines 552–665,
`\label{h_k/t_k y t_k acotadas}` at lines 610–623, proposition at lines 627–664).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_03050

open Filter Optimization Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

section StoppingAndClusterHelpers
variable {n m : ℕ}
local notation "Rn" => EuclideanSpace ℝ (Fin n)
local notation "Rm" => EuclideanSpace ℝ (Fin m)

/-- Nonnegativity of the stopping-criterion KKT residual `kktResidual`. -/
theorem kktResidual_nonneg (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) (r : ℝ) (x : Rn) (t : ℝ) :
    0 ≤ kktResidual f h lam r x t := by rw [kktResidual_apply]; exact Real.sqrt_nonneg _

/-- Approximate KKT stationarity implied by `kktResidual f h lam r x t ≤ tol` for $t > 0$. -/
theorem approx_kkt_of_kktResidual_le {f : Rn → ℝ} {h : Rn → Rm} {x : Rn}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm) (r : ℝ)
    {t tol : ℝ} (ht : 0 < t) (hres : kktResidual f h lam r x t ≤ tol) :
    ‖∇ (fun y ↦ nlpLagrangian f h y (lam + (r / t) • h x)) x‖ ≤ tol ∧ ‖h x‖ ≤ tol := by
  rw [← smoothAugLagPrimalGrad_eq_gradient_nlpLagrangian hf hh lam r ht]
  rw [kktResidual_apply] at hres
  exact ⟨(Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖h x‖])).trans hres,
    (Real.le_sqrt_of_sq_le
      (by linarith [sq_nonneg ‖smoothAugLagPrimalGrad f h lam r x t‖])).trans hres⟩

/-- For $t > 0$, `kktResidual f h lam r x t = 0` holds iff `x` is KKT-stationary with multiplier
`lam + (r / t) • h x`. -/
theorem kktResidual_eq_zero_iff {f : Rn → ℝ} {h : Rn → Rm} {x : Rn}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm) (r : ℝ)
    {t : ℝ} (ht : 0 < t) :
    kktResidual f h lam r x t = 0 ↔ IsNLPStationaryWith f h x (lam + (r / t) • h x) := by
  rw [kktResidual_apply, Real.sqrt_eq_zero (by positivity),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    norm_eq_zero, norm_eq_zero, smoothAugLagPrimalGrad_eq_gradient_nlpLagrangian hf hh lam r ht,
    isNLPStationaryWith_iff]

/-- Sequential characterization of cluster points along `atTop` in a pseudometric space. -/
theorem mapClusterPt_atTop_iff_subseq {X : Type*} [PseudoMetricSpace X] {xBar : X} {x : ℕ → X} :
    MapClusterPt xBar atTop x ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xBar) := by
  refine ⟨fun hclus ↦ ?_, fun ⟨φ, hφ, htend⟩ ↦
    MapClusterPt.of_comp hφ.tendsto_atTop htend.mapClusterPt⟩
  obtain ⟨φ, hφ, hdist⟩ := Filter.extraction_forall_of_frequently fun j : ℕ ↦
    hclus.frequently (Metric.ball_mem_nhds xBar (by positivity : (0 : ℝ) < 1 / (j + 1)))
  refine ⟨φ, hφ, Metric.tendsto_nhds.2 fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  exact Filter.eventually_atTop.2 ⟨N, fun j hj ↦ (hdist j).trans (lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)) hN)⟩

/-- Shifting a sequence by one index preserves `MapClusterPt` along `atTop`. -/
theorem mapClusterPt_shift_iff {X : Type*} [TopologicalSpace X] {xBar : X} {x : ℕ → X} :
    MapClusterPt xBar atTop (fun k ↦ x (k + 1)) ↔ MapClusterPt xBar atTop x := by
  rw [← Function.comp_def x (· + 1), mapClusterPt_comp, Filter.map_add_atTop_eq_nat]

/-- Cluster points along `atTop` are limits of shifted subsequences `j ↦ x (φ j + 1)`. -/
theorem mapClusterPt_atTop_iff_subseq_succ {X : Type*} [PseudoMetricSpace X] {xBar : X}
    {x : ℕ → X} : MapClusterPt xBar atTop x ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ x (φ j + 1)) atTop (𝓝 xBar) := by
  rw [← mapClusterPt_shift_iff, mapClusterPt_atTop_iff_subseq]; rfl

private lemma continuous_gradient_of_contDiff {f : Rn → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (∇ f) :=
  (InnerProductSpace.toDual ℝ Rn).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

/-- Joint continuity of `(x, w) ↦ (fderiv ℝ h x).adjoint w` when `h` is $C^1$. -/
theorem continuous_adjoint_fderiv_apply {h : Rn → Rm} (hh : ContDiff ℝ 1 h) :
    Continuous (fun p : Rn × Rm ↦ (fderiv ℝ h p.1).adjoint p.2) :=
  ((ContinuousLinearMap.adjoint.continuous.comp
    (hh.continuous_fderiv one_ne_zero)).comp continuous_fst).clm_apply continuous_snd

/-- Filter-limit rule for `(fderiv ℝ h (u i)).adjoint (w i)` when `h` is $C^1$. -/
theorem tendsto_adjoint_fderiv_apply {ι : Type*} {l : Filter ι} {h : Rn → Rm}
    (hh : ContDiff ℝ 1 h) {u : ι → Rn} {w : ι → Rm} {xBar : Rn} {wBar : Rm}
    (hu : Tendsto u l (𝓝 xBar)) (hw : Tendsto w l (𝓝 wBar)) :
    Tendsto (fun i ↦ (fderiv ℝ h (u i)).adjoint (w i)) l (𝓝 ((fderiv ℝ h xBar).adjoint wBar)) :=
  (continuous_adjoint_fderiv_apply hh).continuousAt.tendsto.comp (hu.prodMk_nhds hw)

private lemma isBounded_range_of_eventually_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} {B : ℝ} (h : ∀ᶠ k in atTop, ‖u k‖ ≤ B) : Bornology.IsBounded (Set.range u) := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 h
  refine (((Set.finite_lt_nat K).image u).isBounded.union
    (Metric.isBounded_closedBall (x := (0 : E)) (r := B))).subset ?_
  rintro _ ⟨k, rfl⟩; rcases lt_or_ge k K with hk | hk
  · exact Or.inl ⟨k, hk, rfl⟩
  · exact Or.inr (by simpa [mem_closedBall_zero_iff] using hK k hk)

private lemma tendsto_h_zero_of_eventually_contraction {h : Rn → Rm} {τ : ℝ}
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1) {x : ℕ → Rn} {k₀ : ℕ}
    (hcontr : ∀ k ≥ k₀, ‖h (x (k + 1))‖ ≤ τ * ‖h (x k)‖) :
    Tendsto (fun k ↦ h (x k)) atTop (𝓝 0) := by
  have hpow : ∀ d : ℕ, ‖h (x (d + k₀))‖ ≤ τ ^ d * ‖h (x k₀)‖ := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      calc ‖h (x (d + 1 + k₀))‖ = ‖h (x ((d + k₀) + 1))‖ := by ring_nf
        _ ≤ τ * ‖h (x (d + k₀))‖ := hcontr (d + k₀) (Nat.le_add_left k₀ d)
        _ ≤ τ * (τ ^ d * ‖h (x k₀)‖) := mul_le_mul_of_nonneg_left ih hτ_pos.le
        _ = τ ^ (d + 1) * ‖h (x k₀)‖ := by ring
  exact tendsto_zero_iff_norm_tendsto_zero.2 ((tendsto_add_atTop_iff_nat k₀).1
    (squeeze_zero (fun _ ↦ norm_nonneg _) hpow (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hτ_pos.le hτ_lt).mul_const ‖h (x k₀)‖)))

private lemma isNLPStationary_of_bounded_penalty_core {f : Rn → ℝ} {h : Rn → Rm}
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) {lamMin lamMax τ γ : ℝ}
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1) (hγ : 1 < γ) {ε : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ}
    {lamBar : ℕ → Rm} (hr0 : 0 < r 0) (hε_tend : Tendsto ε atTop (𝓝 0))
    (hlamBar : ∀ k, lamBar k ∈ multiplierBox lamMin lamMax) (ht_pos : ∀ k, 0 < t (k + 1))
    (hgrad : ∀ k, ‖smoothAugLagPrimalGrad f h (lamBar k) (r k) (x (k + 1)) (t (k + 1))‖ ≤ ε k)
    (hr_succ : ∀ k, r (k + 1) = if ‖h (x (k + 1))‖ ≤ τ * ‖h (x k)‖ then r k else γ * r k)
    {xBar : Rn} (hclus : MapClusterPt xBar atTop x) (hr_bdd : Bornology.IsBounded (Set.range r))
    (B : ℝ) (hu_bdd : ∀ᶠ k in atTop, ‖(t (k + 1))⁻¹ • h (x (k + 1))‖ ≤ B) :
    IsNLPStationary f h xBar := by
  have hf_diff := hf.differentiable one_ne_zero; have hh_diff := hh.differentiable one_ne_zero
  obtain ⟨k₀, hk₀⟩ := (isBounded_penalty_iff_eventually_const h hγ hr0 hr_succ).1 hr_bdd
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.1 hu_bdd
  obtain ⟨φ, hφ, hx_tend⟩ := mapClusterPt_atTop_iff_subseq_succ.1 hclus
  let K : ℕ := max k₀ k₁; let ψ : ℕ → ℕ := fun j ↦ φ (j + K)
  have hψ_mono : StrictMono ψ := hφ.comp (strictMono_id.add_const K)
  have hψ_ge : ∀ j, K ≤ ψ j := fun j ↦ le_trans (Nat.le_add_left K j) (hφ.id_le _)
  have hx_ψ : Tendsto (fun j ↦ x (ψ j + 1)) atTop (𝓝 xBar) :=
    (tendsto_add_atTop_iff_nat K).2 hx_tend
  have hh_xBar : h xBar = 0 := tendsto_nhds_unique ((hh.continuous.tendsto xBar).comp hx_ψ)
    ((tendsto_h_zero_of_eventually_contraction hτ_pos hτ_lt fun k hk ↦ (hk₀ k hk).2).comp
      ((tendsto_add_atTop_nat 1).comp hψ_mono.tendsto_atTop))
  let u : ℕ → Rm := fun j ↦ (t (ψ j + 1))⁻¹ • h (x (ψ j + 1))
  obtain ⟨ξ, _, α, hα, hu_α⟩ := (isCompact_closedBall (0 : Rm) B).tendsto_subseq fun j ↦ by
    rw [mem_closedBall_zero_iff]; exact hk₁ (ψ j) ((le_max_right k₀ k₁).trans (hψ_ge j))
  obtain ⟨lamLim, _, β, hβ, hlam_β⟩ :=
    (isCompact_multiplierBox lamMin lamMax).tendsto_subseq fun i ↦ hlamBar (ψ (α i))
  let κ : ℕ → ℕ := fun l ↦ ψ (α (β l))
  have hκ_mono : StrictMono κ := hψ_mono.comp (hα.comp hβ)
  have hx_κ : Tendsto (fun l ↦ x (κ l + 1)) atTop (𝓝 xBar) :=
    hx_ψ.comp (hα.comp hβ).tendsto_atTop
  have hw_κ : Tendsto (fun l ↦ lamBar (κ l) + (r (κ l) / t (κ l + 1)) • h (x (κ l + 1)))
      atTop (𝓝 (lamLim + (r k₀) • ξ)) := by
    refine hlam_β.add ?_
    have heq : (fun l ↦ (r (κ l) / t (κ l + 1)) • h (x (κ l + 1))) =
        fun l ↦ (r k₀) • u (α (β l)) := funext fun l ↦ by
      rw [(hk₀ (κ l) ((le_max_left k₀ k₁).trans (hψ_ge (α (β l))))).1, div_eq_mul_inv, mul_smul]
    rw [heq]; exact (hu_α.comp hβ.tendsto_atTop).const_smul (r k₀)
  have hgrad_lim : Tendsto
      (fun l ↦ smoothAugLagPrimalGrad f h (lamBar (κ l)) (r (κ l)) (x (κ l + 1)) (t (κ l + 1)))
      atTop (𝓝 (∇ f xBar + (fderiv ℝ h xBar).adjoint (lamLim + (r k₀) • ξ))) := by
    have heq : (fun l ↦ smoothAugLagPrimalGrad f h (lamBar (κ l)) (r (κ l))
        (x (κ l + 1)) (t (κ l + 1))) =
        fun l ↦ ∇ f (x (κ l + 1)) + (fderiv ℝ h (x (κ l + 1))).adjoint
          (lamBar (κ l) + (r (κ l) / t (κ l + 1)) • h (x (κ l + 1))) := funext fun l ↦
      smoothAugLagPrimalGrad_eq (hf_diff _) (hh_diff _) _ _ (ht_pos (κ l))
    rw [heq]; exact (((continuous_gradient_of_contDiff hf).tendsto xBar).comp hx_κ).add
      (tendsto_adjoint_fderiv_apply hh hx_κ hw_κ)
  have hgrad_zero : Tendsto
      (fun l ↦ smoothAugLagPrimalGrad f h (lamBar (κ l)) (r (κ l)) (x (κ l + 1)) (t (κ l + 1)))
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun l ↦ hgrad (κ l)) (hε_tend.comp hκ_mono.tendsto_atTop))
  rw [isNLPStationary_iff]
  exact ⟨lamLim + (r k₀) • ξ, (isNLPStationaryWith_iff_gradient (hf_diff xBar) (hh_diff xBar) _).2
    ⟨tendsto_nhds_unique hgrad_lim hgrad_zero, hh_xBar⟩⟩

private lemma isInfeasibilityStationary_of_unbounded_penalty_core {f : Rn → ℝ} {h : Rn → Rm}
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) {lamMin lamMax : ℝ} {ε : ℕ → ℝ} {x : ℕ → Rn}
    {t r : ℕ → ℝ} {lamBar : ℕ → Rm} (hr_pos : ∀ k, 0 < r k) (hr_tend : Tendsto r atTop atTop)
    (hε_tend : Tendsto ε atTop (𝓝 0)) (hlamBar : ∀ k, lamBar k ∈ multiplierBox lamMin lamMax)
    (ht_pos : ∀ k, 0 < t (k + 1))
    (hgrad : ∀ k, ‖smoothAugLagPrimalGrad f h (lamBar k) (r k) (x (k + 1)) (t (k + 1))‖ ≤ ε k)
    {xBar : Rn} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx_φ : Tendsto (fun j ↦ x (φ j + 1)) atTop (𝓝 xBar))
    (B : ℝ) (ht_bdd : ∀ᶠ j in atTop, t (φ j + 1) ≤ B) :
    IsInfeasibilityStationary h xBar := by
  have hf_diff := hf.differentiable one_ne_zero; have hh_diff := hh.differentiable one_ne_zero
  let θ : ℕ → ℝ := fun j ↦ t (φ j + 1) / r (φ j)
  have hθ_nonneg : ∀ j, 0 ≤ θ j := fun j ↦ div_nonneg (ht_pos (φ j)).le (hr_pos (φ j)).le
  have hinv_r : Tendsto (fun j ↦ (r (φ j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hr_tend.comp hφ.tendsto_atTop)
  have hθ_zero : Tendsto θ atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall hθ_nonneg) ?_
      (by simpa using hinv_r.const_mul B)
    filter_upwards [ht_bdd] with j hj; dsimp only [θ]; rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hj (inv_nonneg.2 (hr_pos (φ j)).le)
  obtain ⟨Mlam, hMlam⟩ := (isBounded_multiplierBox (m := m) lamMin lamMax).exists_norm_le
  have hθ_lam : Tendsto (fun j ↦ θ j • lamBar (φ j)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (by simpa using hθ_zero.mul_const (max Mlam 0)))
    rw [norm_smul, Real.norm_of_nonneg (hθ_nonneg j)]
    exact mul_le_mul_of_nonneg_left
      ((hMlam _ (hlamBar (φ j))).trans (le_max_left Mlam 0)) (hθ_nonneg j)
  let scaled : ℕ → Rn := fun j ↦
    θ j • smoothAugLagPrimalGrad f h (lamBar (φ j)) (r (φ j)) (x (φ j + 1)) (t (φ j + 1))
  have hscaled_eq : scaled = fun j ↦ θ j • ∇ f (x (φ j + 1)) +
      (fderiv ℝ h (x (φ j + 1))).adjoint (θ j • lamBar (φ j) + h (x (φ j + 1))) :=
    funext fun j ↦ by
      have ht_ne : t (φ j + 1) ≠ 0 := (ht_pos (φ j)).ne'
      have hr_ne : r (φ j) ≠ 0 := (hr_pos (φ j)).ne'
      have hcancel : θ j * (r (φ j) / t (φ j + 1)) = 1 := by dsimp only [θ]; field_simp
      dsimp only [scaled]
      rw [smoothAugLagPrimalGrad_eq (hf_diff _) (hh_diff _) _ _ (ht_pos (φ j)), smul_add,
        ← ContinuousLinearMap.map_smul, smul_add, smul_smul, hcancel, one_smul]
  have hscaled_lim : Tendsto scaled atTop (𝓝 ((fderiv ℝ h xBar).adjoint (h xBar))) := by
    rw [hscaled_eq, show (fderiv ℝ h xBar).adjoint (h xBar) =
      (0 : Rn) + (fderiv ℝ h xBar).adjoint ((0 : Rm) + h xBar) by simp]
    have h1 : Tendsto (fun j ↦ θ j • ∇ f (x (φ j + 1))) atTop (𝓝 0) := by
      simpa using hθ_zero.smul (((continuous_gradient_of_contDiff hf).tendsto xBar).comp hx_φ)
    exact h1.add (tendsto_adjoint_fderiv_apply hh hx_φ
      (hθ_lam.add ((hh.continuous.tendsto xBar).comp hx_φ)))
  have hscaled_zero : Tendsto scaled atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (by simpa using hθ_zero.mul (hε_tend.comp hφ.tendsto_atTop)))
    dsimp only [scaled]; rw [norm_smul, Real.norm_of_nonneg (hθ_nonneg j)]
    exact mul_le_mul_of_nonneg_left (hgrad (φ j)) (hθ_nonneg j)
  exact (isInfeasibilityStationary_iff_adjoint (hh_diff xBar)).2
    (tendsto_nhds_unique hscaled_lim hscaled_zero)

end StoppingAndClusterHelpers

section FixedSmoothingConvergence
variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin n)} {t r : ℕ → ℝ} {lam lamBar : ℕ → EuclideanSpace ℝ (Fin m)}

private lemma fixedSmooth_t_pos
    (hseq : IsFixedSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar) (k : ℕ) : 0 < t k := by
  rw [isFixedSmoothSeq_def] at hseq
  rcases hseq with ⟨_, _, _, _, ht0, _, _, _, hs_pos, _, _, ht_succ, _, _, _⟩
  cases k with
  | zero => exact ht0
  | succ k =>
    rw [ht_succ k]
    exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hs_pos k)))

/-- Along `IsFixedSmoothSeq`, boundedness of `{r_k}` implies that eventually `r_k` is constant and
`‖h (x (k + 1))‖ / t (k + 1) ≤ τ`. -/
theorem fixedSmooth_eventually_norm_h_div_t_le_of_isBounded_r
    (hseq : IsFixedSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar)
    (hr_bdd : Bornology.IsBounded (Set.range r)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, r k = r k₀ ∧ ‖h (x (k + 1))‖ / t (k + 1) ≤ τ := by
  have ht1 : ∀ k, 0 < t (k + 1) := fun k ↦ fixedSmooth_t_pos hseq (k + 1)
  rw [isFixedSmoothSeq_def] at hseq
  rcases hseq with ⟨_, hτ_pos, _, hγ, _, hr0, _, _, _, _, _, ht_succ, _, _, hr_succ⟩
  obtain ⟨k₀, hk₀⟩ := (isBounded_penalty_iff_eventually_const h hγ hr0 hr_succ).1 hr_bdd
  refine ⟨k₀, fun k hk ↦ ⟨(hk₀ k hk).1, (div_le_iff₀ (ht1 k)).2 ?_⟩⟩
  have hle_t : ‖h (x k)‖ ≤ t (k + 1) := by
    rw [ht_succ k]; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (s k)])
  exact ((hk₀ k hk).2).trans (mul_le_mul_of_nonneg_left hle_t hτ_pos.le)

/-- Along `IsFixedSmoothSeq`, boundedness of `{r_k}` implies `h (x k) → 0`. -/
theorem fixedSmooth_tendsto_h_zero_of_isBounded_r
    (hseq : IsFixedSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar)
    (hr_bdd : Bornology.IsBounded (Set.range r)) : Tendsto (fun k ↦ h (x k)) atTop (𝓝 0) := by
  rw [isFixedSmoothSeq_def] at hseq
  rcases hseq with ⟨_, hτ_pos, hτ_lt, hγ, _, hr0, _, _, _, _, _, _, _, _, hr_succ⟩
  obtain ⟨k₀, hk₀⟩ := (isBounded_penalty_iff_eventually_const h hγ hr0 hr_succ).1 hr_bdd
  exact tendsto_h_zero_of_eventually_contraction hτ_pos hτ_lt fun k hk ↦ (hk₀ k hk).2

/-- Every cluster point of `{x^k}` generated by `IsFixedSmoothSeq` with bounded penalty sequence
`{r_k}` is a KKT-stationary point of $\min \{f(x) \mid h(x) = 0\}$. -/
theorem fixedSmooth_isNLPStationary_of_isBounded_r (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hseq : IsFixedSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar)
    {xBar : EuclideanSpace ℝ (Fin n)} (hclus : MapClusterPt xBar atTop x)
    (hr_bdd : Bornology.IsBounded (Set.range r)) : IsNLPStationary f h xBar := by
  obtain ⟨k₀, hk₀⟩ := fixedSmooth_eventually_norm_h_div_t_le_of_isBounded_r hseq hr_bdd
  have ht1 : ∀ k, 0 < t (k + 1) := fun k ↦ fixedSmooth_t_pos hseq (k + 1)
  rw [isFixedSmoothSeq_def] at hseq
  rcases hseq with ⟨_, hτ_pos, hτ_lt, hγ, _, hr0, _, hε_tend, _, _, hlamBar, _, hgrad, _, hr_succ⟩
  refine isNLPStationary_of_bounded_penalty_core hf hh hτ_pos hτ_lt hγ hr0 hε_tend hlamBar ht1
    hgrad hr_succ hclus hr_bdd τ (Filter.eventually_atTop.2 ⟨k₀, fun k hk ↦ ?_⟩)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (ht1 k), inv_mul_eq_div]
  exact (hk₀ k hk).2

/-- Every cluster point of `{x^k}` generated by `IsFixedSmoothSeq` with unbounded `{r_k}` and
bounded `{h(x^k)}` is stationary for minimizing `‖h x‖ ^ 2`. -/
theorem fixedSmooth_isInfeasibilityStationary_of_unbounded_r
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hseq : IsFixedSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar)
    {xBar : EuclideanSpace ℝ (Fin n)} (hclus : MapClusterPt xBar atTop x)
    (hr_unbdd : ¬ Bornology.IsBounded (Set.range r))
    (hh_bdd : Bornology.IsBounded (Set.range (fun k ↦ h (x k)))) :
    IsInfeasibilityStationary h xBar := by
  have ht_pos : ∀ k, 0 < t k := fixedSmooth_t_pos hseq
  obtain ⟨φ, hφ, hx_φ⟩ := mapClusterPt_atTop_iff_subseq_succ.1 hclus
  rw [isFixedSmoothSeq_def] at hseq
  rcases hseq with
    ⟨_, _, _, hγ, _, hr0, _, hε_tend, hs_pos, hs_bdd, hlamBar, ht_succ, hgrad, _, hr_succ⟩
  obtain ⟨Mh, hMh⟩ := hh_bdd.exists_norm_le; obtain ⟨Ms, hMs⟩ := hs_bdd.exists_norm_le
  refine isInfeasibilityStationary_of_unbounded_penalty_core hf hh
    (fun k ↦ ((penalty_pos_and_monotone h hγ hr0 hr_succ).1 k).2)
    (tendsto_penalty_atTop_of_not_isBounded h hγ hr0 hr_succ hr_unbdd) hε_tend hlamBar
    (fun k ↦ ht_pos (k + 1)) hgrad hφ hx_φ (Real.sqrt (Mh ^ 2 + Ms ^ 2))
    (Filter.Eventually.of_forall fun j ↦ ?_)
  rw [ht_succ (φ j)]
  have hsφ : s (φ j) ≤ Ms := by
    simpa [Real.norm_of_nonneg (hs_pos (φ j)).le] using hMs _ ⟨φ j, rfl⟩
  exact Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hMh _ ⟨φ j, rfl⟩) 2)
    (pow_le_pow_left₀ (hs_pos (φ j)).le hsφ 2))

/-- Every cluster point of `{x^k}` generated by `IsFixedSmoothSeq` with bounded `{h(x^k)}` is
either a KKT-stationary point of $\min \{f(x) \mid h(x) = 0\}$ or stationary for minimizing
`‖h x‖ ^ 2`. -/
theorem fixedSmooth_stationary_dichotomy (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hseq : IsFixedSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar)
    {xBar : EuclideanSpace ℝ (Fin n)} (hclus : MapClusterPt xBar atTop x)
    (hh_bdd : Bornology.IsBounded (Set.range (fun k ↦ h (x k)))) :
    IsNLPStationary f h xBar ∨ IsInfeasibilityStationary h xBar := by
  by_cases hr : Bornology.IsBounded (Set.range r)
  · exact Or.inl (fixedSmooth_isNLPStationary_of_isBounded_r hf hh hseq hclus hr)
  · exact Or.inr (fixedSmooth_isInfeasibilityStationary_of_unbounded_r hf hh hseq hclus hr hh_bdd)

end FixedSmoothingConvergence

section VaryingSmoothingConvergence
variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin n)} {t r : ℕ → ℝ} {lam lamBar : ℕ → EuclideanSpace ℝ (Fin m)}

private lemma varyingSmooth_t_pos
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar) (k : ℕ) : 0 < t k := by
  rw [isVaryingSmoothSeq_def] at hseq
  rcases hseq with ⟨_, _, _, _, ht0, _, _, _, _, _, _, ht_succ, _, _, _⟩
  cases k with | zero => exact ht0 | succ k => exact ht_succ k

private lemma varyingSmooth_primalGrad_le (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar) (k : ℕ) :
    ‖smoothAugLagPrimalGrad f h (lamBar k) (r k) (x (k + 1)) (t (k + 1))‖ ≤ ε k := by
  rw [isVaryingSmoothSeq_def] at hseq
  rcases hseq with ⟨_, _, _, _, _, _, _, _, _, _, _, ht_succ, hgrad, _, _⟩
  exact norm_smoothAugLagPrimalGrad_le_of_norm_gradient_barrierAugLagReal_le
    (hf _) (hh _) (lamBar k) (r k) (s k) (ht_succ k) (hgrad k)

/-- Exact two-sided ratio characterization of
$|\frac{\partial \hat{L}^s_{\lambda, r}}{\partial t}(x, t)| \le \varepsilon$ for $r > 0$ and
$t > 0$. -/
theorem abs_deriv_barrierAugLag_le_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin m))
    {r : ℝ} (hr : 0 < r) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) (ε : ℝ) :
    |deriv (fun τ ↦ barrierAugLagReal f h lam r s (WithLp.toLp 2 (x, τ))) t| ≤ ε ↔
      1 - 2 * ε / r ≤ (‖h x‖ ^ 2 + s ^ 2) / t ^ 2 ∧
        (‖h x‖ ^ 2 + s ^ 2) / t ^ 2 ≤ 1 + 2 * ε / r := by
  let Q : ℝ := (‖h x‖ ^ 2 + s ^ 2) / t ^ 2
  rw [deriv_barrierAugLagReal_snd f h lam r s x ht, abs_le]
  have hr2 : 0 < r / 2 := by positivity
  refine ⟨fun ⟨hlow, hhigh⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlow, hhigh⟩ ↦ ⟨?_, ?_⟩⟩
  · have hdiv : 1 - Q ≤ ε / (r / 2) := (le_div_iff₀' hr2).2 hhigh
    rw [show ε / (r / 2) = 2 * ε / r by field_simp] at hdiv; linarith
  · have hdiv : (-ε) / (r / 2) ≤ 1 - Q := (div_le_iff₀' hr2).2 hlow
    rw [show (-ε) / (r / 2) = -(2 * ε / r) by field_simp] at hdiv; linarith
  · have hdiv : -(2 * ε / r) ≤ 1 - Q := by linarith
    rw [show -(2 * ε / r) = (-ε) / (r / 2) by field_simp] at hdiv; exact (div_le_iff₀' hr2).1 hdiv
  · have hdiv : 1 - Q ≤ 2 * ε / r := by linarith
    rw [show 2 * ε / r = ε / (r / 2) by field_simp] at hdiv; exact (le_div_iff₀' hr2).1 hdiv

private lemma varyingSmooth_sq_ratio_bounds (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar) (k : ℕ) :
    1 - 2 * ε k / r k ≤ (‖h (x (k + 1))‖ ^ 2 + (s k) ^ 2) / (t (k + 1)) ^ 2 ∧
      (‖h (x (k + 1))‖ ^ 2 + (s k) ^ 2) / (t (k + 1)) ^ 2 ≤ 1 + 2 * ε k / r k := by
  rw [isVaryingSmoothSeq_def] at hseq
  rcases hseq with ⟨_, _, _, hγ, _, hr0, _, _, _, _, _, ht_succ, hgrad, _, hr_succ⟩
  have hr_pos : 0 < r k := ((penalty_pos_and_monotone h hγ hr0 hr_succ).1 k).2
  exact (abs_deriv_barrierAugLag_le_iff f h (lamBar k) hr_pos (s k) (x (k + 1))
    (ht_succ k) (ε k)).1 (abs_deriv_barrierAugLagReal_le_of_norm_gradient_barrierAugLagReal_le
      (hf _) (hh _) (lamBar k) (r k) (s k) (ht_succ k) (hgrad k))

/-- Pointwise upper bound `‖h (x (k + 1))‖ / t (k + 1) ≤ √(1 + 2 ε_k / r_k)` along
`IsVaryingSmoothSeq`. -/
theorem varyingSmooth_norm_h_div_t_le (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar) (k : ℕ) :
    ‖h (x (k + 1))‖ / t (k + 1) ≤ Real.sqrt (1 + 2 * ε k / r k) := by
  refine Real.le_sqrt_of_sq_le ?_; rw [div_pow]
  exact (div_le_div_of_nonneg_right (by linarith [sq_nonneg (s k)]) (sq_nonneg _)).trans
    (varyingSmooth_sq_ratio_bounds hf hh hseq k).2

/-- Eventually `2 * ε k < r k` along any `IsVaryingSmoothSeq`. -/
theorem varyingSmooth_eventually_two_mul_eps_lt_r
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar) :
    ∀ᶠ k in atTop, 2 * ε k < r k := by
  rw [isVaryingSmoothSeq_def] at hseq
  rcases hseq with ⟨_, _, _, hγ, _, hr0, _, hε_tend, _, _, _, _, _, _, hr_succ⟩
  have hr_ge : ∀ k, r 0 ≤ r k := fun k ↦ ((penalty_pos_and_monotone h hγ hr0 hr_succ).1 k).1
  filter_upwards [(tendsto_order.1 hε_tend).2 (r 0 / 2) (by positivity)] with k hk
  linarith [hr_ge k]

/-- Pointwise upper bound on $t_{k+1}$ along `IsVaryingSmoothSeq` when $2 \varepsilon_k < r_k$. -/
theorem varyingSmooth_t_succ_le (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar)
    {k : ℕ} (hk : 2 * ε k < r k) :
    t (k + 1) ≤ Real.sqrt ((‖h (x (k + 1))‖ ^ 2 + (s k) ^ 2) / (1 - 2 * ε k / r k)) := by
  have hlow := (varyingSmooth_sq_ratio_bounds hf hh hseq k).1
  rw [isVaryingSmoothSeq_def] at hseq
  rcases hseq with ⟨_, _, _, hγ, _, hr0, _, _, _, _, _, ht_succ, _, _, hr_succ⟩
  have hr_pos : 0 < r k := ((penalty_pos_and_monotone h hγ hr0 hr_succ).1 k).2
  have hden_pos : 0 < 1 - 2 * ε k / r k := sub_pos.2 ((div_lt_one hr_pos).2 hk)
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hden_pos).2
    ((le_div_iff₀ (sq_pos_of_pos (ht_succ k))).1 hlow))

private lemma varyingSmooth_t_succ_le_of_eps_lt
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar)
    {k : ℕ} {Mh Ms : ℝ} (hεk : ε k < r 0 / 4) (hhk : ‖h (x (k + 1))‖ ≤ Mh)
    (hsk : ‖s k‖ ≤ Ms) : t (k + 1) ≤ Real.sqrt (2 * (Mh ^ 2 + Ms ^ 2)) := by
  have ht_le := fun hk ↦ varyingSmooth_t_succ_le hf hh hseq (k := k) hk
  rw [isVaryingSmoothSeq_def] at hseq
  rcases hseq with ⟨_, _, _, hγ, _, hr0, _, _, hs_pos, _, _, _, _, _, hr_succ⟩
  have hr_ge : r 0 ≤ r k := ((penalty_pos_and_monotone h hγ hr0 hr_succ).1 k).1
  have hden : (1 / 2 : ℝ) ≤ 1 - 2 * ε k / r k := by
    have hdiv : 2 * ε k / r k ≤ 1 / 2 :=
      (div_le_iff₀ (lt_of_lt_of_le hr0 hr_ge)).2 (by linarith)
    linarith
  have hsk' : s k ≤ Ms := by simpa [Real.norm_of_nonneg (hs_pos k).le] using hsk
  have hnum : ‖h (x (k + 1))‖ ^ 2 + (s k) ^ 2 ≤ Mh ^ 2 + Ms ^ 2 :=
    add_le_add (pow_le_pow_left₀ (norm_nonneg _) hhk 2) (pow_le_pow_left₀ (hs_pos k).le hsk' 2)
  refine (ht_le (by linarith)).trans (Real.sqrt_le_sqrt ?_)
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans (by linarith)

/-- Unconditional boundedness of the scalar ratio sequence `k ↦ ‖h (x k)‖ / t k` along
`IsVaryingSmoothSeq`. -/
theorem varyingSmooth_isBounded_norm_h_div_t (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar) :
    Bornology.IsBounded (Set.range (fun k ↦ ‖h (x k)‖ / t k)) := by
  have hratio := varyingSmooth_norm_h_div_t_le hf hh hseq
  have ht_pos : ∀ k, 0 < t k := varyingSmooth_t_pos hseq
  rw [isVaryingSmoothSeq_def] at hseq
  rcases hseq with ⟨_, _, _, hγ, _, hr0, hε_anti, _, _, _, _, _, hgrad, _, hr_succ⟩
  have hr_ge : ∀ k, r 0 ≤ r k := fun k ↦ ((penalty_pos_and_monotone h hγ hr0 hr_succ).1 k).1
  refine isBounded_iff_forall_norm_le.2
    ⟨max (‖h (x 0)‖ / t 0) (Real.sqrt (1 + 2 * ε 0 / r 0)), ?_⟩
  rintro _ ⟨k, rfl⟩; rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (ht_pos k).le)]
  cases k with
  | zero => exact le_max_left _ _
  | succ k =>
    have hεk_nonneg : 0 ≤ ε k := (norm_nonneg _).trans (hgrad k)
    have hdiv_le : 2 * ε k / r k ≤ 2 * ε 0 / r 0 :=
      (div_le_div_of_nonneg_left (by positivity) hr0 (hr_ge k)).trans
        (div_le_div_of_nonneg_right (by linarith [hε_anti (Nat.zero_le k)]) hr0.le)
    exact ((hratio k).trans (Real.sqrt_le_sqrt (by linarith))).trans (le_max_right _ _)

/-- Unconditional boundedness of the vector ratio sequence `k ↦ (t (k + 1))⁻¹ • h (x (k + 1))`
along `IsVaryingSmoothSeq`. -/
theorem varyingSmooth_isBounded_inv_t_smul_h_succ
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar) :
    Bornology.IsBounded (Set.range (fun k ↦ (t (k + 1))⁻¹ • h (x (k + 1)))) := by
  obtain ⟨B, hB⟩ := (varyingSmooth_isBounded_norm_h_div_t hf hh hseq).exists_norm_le
  have ht1 : ∀ k, 0 < t (k + 1) := fun k ↦ varyingSmooth_t_pos hseq (k + 1)
  refine isBounded_iff_forall_norm_le.2 ⟨B, ?_⟩; rintro _ ⟨k, rfl⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (ht1 k), inv_mul_eq_div]
  simpa [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (ht1 k).le)] using hB _ ⟨k + 1, rfl⟩

/-- Along `IsVaryingSmoothSeq`, boundedness of `{h(x^k)}` implies boundedness of `{t_k}`. -/
theorem varyingSmooth_isBounded_t_of_isBounded_h
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar)
    (hh_bdd : Bornology.IsBounded (Set.range (fun k ↦ h (x k)))) :
    Bornology.IsBounded (Set.range t) := by
  have ht_pos : ∀ k, 0 < t k := varyingSmooth_t_pos hseq
  have hseq' := hseq; rw [isVaryingSmoothSeq_def] at hseq'
  rcases hseq' with ⟨_, _, _, _, _, hr0, _, hε_tend, _, hs_bdd, _, _, _, _, _⟩
  obtain ⟨Mh, hMh⟩ := hh_bdd.exists_norm_le; obtain ⟨Ms, hMs⟩ := hs_bdd.exists_norm_le
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 hε_tend).2 (r 0 / 4) (by positivity))
  refine isBounded_range_of_eventually_norm_le (B := Real.sqrt (2 * (Mh ^ 2 + Ms ^ 2)))
    (Filter.eventually_atTop.2 ⟨K + 1, fun k hk ↦ ?_⟩)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  rw [Real.norm_of_nonneg (ht_pos (j + 1)).le]
  exact varyingSmooth_t_succ_le_of_eps_lt hf hh hseq (hK j (by omega))
    (hMh _ ⟨j + 1, rfl⟩) (hMs _ ⟨j, rfl⟩)

/-- Every cluster point of `{x^k}` generated by `IsVaryingSmoothSeq` with bounded penalty sequence
`{r_k}` is a KKT-stationary point of $\min \{f(x) \mid h(x) = 0\}$. -/
theorem varyingSmooth_isNLPStationary_of_isBounded_r (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar)
    {xBar : EuclideanSpace ℝ (Fin n)} (hclus : MapClusterPt xBar atTop x)
    (hr_bdd : Bornology.IsBounded (Set.range r)) : IsNLPStationary f h xBar := by
  have hf_diff := hf.differentiable one_ne_zero; have hh_diff := hh.differentiable one_ne_zero
  obtain ⟨B, hB⟩ :=
    (varyingSmooth_isBounded_inv_t_smul_h_succ hf_diff hh_diff hseq).exists_norm_le
  have hprimal := varyingSmooth_primalGrad_le hf_diff hh_diff hseq
  rw [isVaryingSmoothSeq_def] at hseq
  rcases hseq with
    ⟨_, hτ_pos, hτ_lt, hγ, _, hr0, _, hε_tend, _, _, hlamBar, ht_succ, _, _, hr_succ⟩
  exact isNLPStationary_of_bounded_penalty_core hf hh hτ_pos hτ_lt hγ hr0 hε_tend hlamBar ht_succ
    hprimal hr_succ hclus hr_bdd B (Filter.Eventually.of_forall fun k ↦ hB _ ⟨k, rfl⟩)

/-- Every cluster point of `{x^k}` generated by `IsVaryingSmoothSeq` with unbounded `{r_k}` is
stationary for minimizing `‖h x‖ ^ 2` (with no boundedness assumption on `{h(x^k)}`). -/
theorem varyingSmooth_isInfeasibilityStationary_of_unbounded_r
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar)
    {xBar : EuclideanSpace ℝ (Fin n)} (hclus : MapClusterPt xBar atTop x)
    (hr_unbdd : ¬ Bornology.IsBounded (Set.range r)) :
    IsInfeasibilityStationary h xBar := by
  have hf_diff := hf.differentiable one_ne_zero; have hh_diff := hh.differentiable one_ne_zero
  have hprimal := varyingSmooth_primalGrad_le hf_diff hh_diff hseq
  obtain ⟨φ, hφ, hx_φ⟩ := mapClusterPt_atTop_iff_subseq_succ.1 hclus
  have hseq' := hseq; rw [isVaryingSmoothSeq_def] at hseq'
  rcases hseq' with ⟨_, _, _, hγ, _, hr0, _, hε_tend, _, hs_bdd, hlamBar, ht_succ, _, _, hr_succ⟩
  obtain ⟨hpos_mono, _⟩ := penalty_pos_and_monotone h hγ hr0 hr_succ
  obtain ⟨Ms, hMs⟩ := hs_bdd.exists_norm_le
  have hh_norm_tend : Tendsto (fun j ↦ ‖h (x (φ j + 1))‖) atTop (𝓝 ‖h xBar‖) :=
    ((hh.continuous.tendsto xBar).comp hx_φ).norm
  refine isInfeasibilityStationary_of_unbounded_penalty_core hf hh (fun k ↦ (hpos_mono k).2)
    (tendsto_penalty_atTop_of_not_isBounded h hγ hr0 hr_succ hr_unbdd) hε_tend hlamBar ht_succ
    hprimal hφ hx_φ (Real.sqrt (2 * ((‖h xBar‖ + 1) ^ 2 + Ms ^ 2))) ?_
  filter_upwards [(tendsto_order.1 hh_norm_tend).2 (‖h xBar‖ + 1) (by linarith),
    (tendsto_order.1 (hε_tend.comp hφ.tendsto_atTop)).2 (r 0 / 4) (by positivity)] with j hhj hεj
  exact varyingSmooth_t_succ_le_of_eps_lt hf_diff hh_diff hseq hεj hhj.le (hMs _ ⟨φ j, rfl⟩)

/-- Every cluster point of `{x^k}` generated by `IsVaryingSmoothSeq` is unconditionally either a
KKT-stationary point of $\min \{f(x) \mid h(x) = 0\}$ or stationary for minimizing `‖h x‖ ^ 2`. -/
theorem varyingSmooth_stationary_dichotomy (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar)
    {xBar : EuclideanSpace ℝ (Fin n)} (hclus : MapClusterPt xBar atTop x) :
    IsNLPStationary f h xBar ∨ IsInfeasibilityStationary h xBar := by
  by_cases hr : Bornology.IsBounded (Set.range r)
  · exact Or.inl (varyingSmooth_isNLPStationary_of_isBounded_r hf hh hseq hclus hr)
  · exact Or.inr (varyingSmooth_isInfeasibilityStationary_of_unbounded_r hf hh hseq hclus hr)

end VaryingSmoothingConvergence

section PlanarNonVacuityWitnesses
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- Planar quadratic objective $f(x_0, x_1) = \frac{1}{2}(x_0^2 + x_1^2)$ on $\mathbb{R}^2$. -/
noncomputable def planarHalfNormSq (x : E2) : ℝ := (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2)

/-- Definitional unfolding of `planarHalfNormSq`. -/
theorem planarHalfNormSq_def :
    planarHalfNormSq = fun x : E2 ↦ (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) := by rfl

@[simp, grind =] theorem planarHalfNormSq_apply (x : E2) :
    planarHalfNormSq x = (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) := by rfl

/-- Feasible affine constraint $h(x_0, x_1) = x_0 - 1$ from $\mathbb{R}^2$ to $\mathbb{R}^1$. -/
def planarAffineCon (x : E2) : E1 := WithLp.toLp 2 (fun _ ↦ x 0 - 1)

/-- Definitional unfolding of `planarAffineCon`. -/
theorem planarAffineCon_def :
    planarAffineCon = fun x : E2 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 - 1) := by rfl

@[simp, grind =] theorem planarAffineCon_apply (x : E2) (i : Fin 1) :
    planarAffineCon x i = x 0 - 1 := by rfl

/-- Everywhere-infeasible smooth constraint $h(x_0, x_1) = x_0^2 + x_1^2 + 1$ from $\mathbb{R}^2$
to $\mathbb{R}^1$. -/
def planarInfeasCon (x : E2) : E1 := WithLp.toLp 2 (fun _ ↦ (x 0) ^ 2 + (x 1) ^ 2 + 1)

/-- Definitional unfolding of `planarInfeasCon`. -/
theorem planarInfeasCon_def :
    planarInfeasCon = fun x : E2 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (x 0) ^ 2 + (x 1) ^ 2 + 1) :=
  by rfl

@[simp, grind =] theorem planarInfeasCon_apply (x : E2) (i : Fin 1) :
    planarInfeasCon x i = (x 0) ^ 2 + (x 1) ^ 2 + 1 := by rfl

private lemma planarHalfNormSq_eq_half_norm_sq :
    planarHalfNormSq = fun x : E2 ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  ext x; simp [planarHalfNormSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma contDiff_planarHalfNormSq {k : WithTop ℕ∞} : ContDiff ℝ k planarHalfNormSq := by
  rw [planarHalfNormSq_eq_half_norm_sq]; exact contDiff_const.mul (contDiff_norm_sq ℝ)

private lemma hasGradientAt_planarHalfNormSq (x : E2) : HasGradientAt planarHalfNormSq x x := by
  have hp := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  rw [planarHalfNormSq_eq_half_norm_sq, hasGradientAt_iff_hasFDerivAt]
  convert hp using 1; ext v; simp

private lemma differentiable_planarHalfNormSq : Differentiable ℝ planarHalfNormSq :=
  fun x ↦ (hasGradientAt_planarHalfNormSq x).differentiableAt

private lemma contDiff_planarAffineCon {k : WithTop ℕ∞} : ContDiff ℝ k planarAffineCon :=
  (contDiff_piLp 2).2 fun _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const

private lemma differentiable_planarAffineCon : Differentiable ℝ planarAffineCon :=
  (contDiff_planarAffineCon (k := 1)).differentiable one_ne_zero

private lemma adjoint_fderiv_planarAffineCon (x : E2) (w : E1) :
    (fderiv ℝ planarAffineCon x).adjoint w = (w 0) • WithLp.toLp 2 ![1, 0] := by
  rw [adjoint_fderiv_eq_sum_gradient (differentiable_planarAffineCon x) w, Fin.sum_univ_one]
  have heq : (fun y : E2 ↦ planarAffineCon y 0) = fun y ↦ y 0 - 1 := rfl
  have hclm : InnerProductSpace.toDual ℝ E2 (WithLp.toLp 2 ![1, 0]) =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
    ext v; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hg : HasGradientAt (fun y : E2 ↦ planarAffineCon y 0) (WithLp.toLp 2 ![1, 0]) x := by
    rw [heq, hasGradientAt_iff_hasFDerivAt, hclm]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const 1
  rw [hg.gradient]

private lemma contDiff_planarInfeasCon {k : WithTop ℕ∞} : ContDiff ℝ k planarInfeasCon :=
  (contDiff_piLp 2).2 fun _ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).add contDiff_const

private lemma differentiable_planarInfeasCon : Differentiable ℝ planarInfeasCon :=
  (contDiff_planarInfeasCon (k := 1)).differentiable one_ne_zero

private lemma adjoint_fderiv_planarInfeasCon (x : E2) (w : E1) :
    (fderiv ℝ planarInfeasCon x).adjoint w = (2 * w 0) • x := by
  rw [adjoint_fderiv_eq_sum_gradient (differentiable_planarInfeasCon x) w, Fin.sum_univ_one]
  have heq : (fun y : E2 ↦ planarInfeasCon y 0) = fun y ↦ ‖y‖ ^ 2 + 1 := by
    ext y; simp [planarInfeasCon_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hg : HasGradientAt (fun y : E2 ↦ planarInfeasCon y 0) ((2 : ℝ) • x) x := by
    rw [heq, hasGradientAt_iff_hasFDerivAt]
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (1 : ℝ) using 1
    ext v; simp [InnerProductSpace.toDual_apply_apply, two_smul]
  rw [hg.gradient, smul_smul, mul_comm]

private lemma exists_fixed_and_varying_of_unit_barrier {h : E2 → E1} (hh : Differentiable ℝ h)
    {lamMin lamMax : ℝ} (hlu : lamMin < lamMax) {ε : ℕ → ℝ} (hε_anti : Antitone ε)
    (hε_tend : Tendsto ε atTop (𝓝 0)) {x : ℕ → E2} {r : ℕ → ℝ} (hr0 : 0 < r 0)
    (hr_step : ∀ k, r (k + 1) =
      if ‖h (x (k + 1))‖ ≤ (1 / 2 : ℝ) * ‖h (x k)‖ then r k else 2 * r k)
    {lamBar : ℕ → E1} (hlamBar : ∀ k, lamBar k ∈ multiplierBox lamMin lamMax)
    (hprimal : ∀ (k : ℕ) {t : ℝ}, 1 ≤ t →
      ‖smoothAugLagPrimalGrad planarHalfNormSq h (lamBar k) (r k) (x (k + 1)) t‖ ≤ ε k) :
    ∃ (s tFixed tVary : ℕ → ℝ) (lamFixed lamVary : ℕ → E1),
      IsFixedSmoothSeq planarHalfNormSq h lamMin lamMax (1 / 2) 2 ε s x tFixed r lamFixed lamBar ∧
      IsVaryingSmoothSeq planarHalfNormSq h lamMin lamMax (1 / 2) 2 ε s x tVary r
        lamVary lamBar := by
  let s : ℕ → ℝ := fun _ ↦ 1
  let tFixed : ℕ → ℝ := fun k ↦ Nat.rec 1 (fun j _ ↦ Real.sqrt (‖h (x j)‖ ^ 2 + (s j) ^ 2)) k
  let tVary : ℕ → ℝ := fun k ↦ Nat.rec 1 (fun j _ ↦ Real.sqrt (‖h (x (j + 1))‖ ^ 2 + (s j) ^ 2)) k
  let lamFixed : ℕ → E1 := fun k ↦
    Nat.rec 0 (fun j _ ↦ lamBar j + (r j / tFixed (j + 1)) • h (x (j + 1))) k
  let lamVary : ℕ → E1 := fun k ↦
    Nat.rec 0 (fun j _ ↦ lamBar j + (r j / tVary (j + 1)) • h (x (j + 1))) k
  have hs_bdd : Bornology.IsBounded (Set.range s) :=
    isBounded_iff_forall_norm_le.2 ⟨1, by rintro _ ⟨_, rfl⟩; simp [s]⟩
  refine ⟨s, tFixed, tVary, lamFixed, lamVary, ?_, ?_⟩
  · rw [isFixedSmoothSeq_def]
    refine ⟨hlu, by norm_num, by norm_num, by norm_num, zero_lt_one, hr0, hε_anti, hε_tend,
      fun _ ↦ zero_lt_one, hs_bdd, hlamBar, fun _ ↦ rfl, fun k ↦ ?_, fun _ ↦ rfl, hr_step⟩
    exact hprimal k (Real.le_sqrt_of_sq_le (by dsimp only [s]; linarith [sq_nonneg ‖h (x k)‖]))
  · rw [isVaryingSmoothSeq_def]
    refine ⟨hlu, by norm_num, by norm_num, by norm_num, zero_lt_one, hr0, hε_anti, hε_tend,
      fun _ ↦ zero_lt_one, hs_bdd, hlamBar,
      fun k ↦ Real.sqrt_pos.2 (by dsimp only [s]; positivity), fun k ↦ ?_, fun _ ↦ rfl, hr_step⟩
    have htV_pos : 0 < tVary (k + 1) := Real.sqrt_pos.2 (by dsimp only [s]; positivity)
    have htV_sq : (tVary (k + 1)) ^ 2 = ‖h (x (k + 1))‖ ^ 2 + (s k) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hgrad_sq := norm_sq_gradient_barrierAugLagReal
      (differentiable_planarHalfNormSq (x (k + 1))) (hh (x (k + 1))) (lamBar k) (r k) (s k) htV_pos
    have hzero : 1 - (‖h (x (k + 1))‖ ^ 2 + (s k) ^ 2) / (tVary (k + 1)) ^ 2 = 0 := by
      rw [htV_sq, sub_eq_zero, div_self (by dsimp only [s]; positivity)]
    rw [hzero, mul_zero, zero_pow two_ne_zero, add_zero] at hgrad_sq
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hgrad_sq]
    exact hprimal k (Real.le_sqrt_of_sq_le
      (by dsimp only [s]; linarith [sq_nonneg ‖h (x (k + 1))‖]))

/-- Explicit non-constant $\mathbb{R}^2$ witness satisfying all hypotheses of both fixed- and
varying-smoothing global convergence under bounded penalty parameters and converging to the KKT
point $(1, 0)$ of $\min \{\frac{1}{2}(x_0^2 + x_1^2) \mid x_0 - 1 = 0\}$. -/
theorem exists_planar_bounded_fixed_and_varying_witness :
    ContDiff ℝ 2 planarHalfNormSq ∧ ContDiff ℝ 2 planarAffineCon ∧
    ∃ (lamMin lamMax τ γ : ℝ) (ε s : ℕ → ℝ) (x : ℕ → E2) (tFixed tVary r : ℕ → ℝ)
      (lamFixed lamVary lamBar : ℕ → E1) (xBar : E2),
      (∀ k, planarAffineCon (x k) ≠ 0) ∧ MapClusterPt xBar atTop x ∧
      Bornology.IsBounded (Set.range r) ∧
      IsFixedSmoothSeq planarHalfNormSq planarAffineCon lamMin lamMax τ γ ε s x tFixed r
        lamFixed lamBar ∧
      IsVaryingSmoothSeq planarHalfNormSq planarAffineCon lamMin lamMax τ γ ε s x tVary r
        lamVary lamBar ∧
      IsNLPStationary planarHalfNormSq planarAffineCon xBar := by
  refine ⟨contDiff_planarHalfNormSq, contDiff_planarAffineCon, ?_⟩
  let ε : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ k
  let xBar : E2 := WithLp.toLp 2 ![1, 0]; let d₀ : E2 := WithLp.toLp 2 ![1, 1]
  let x : ℕ → E2 := fun k ↦ xBar + ((1 / 4 : ℝ) ^ k) • d₀
  let r : ℕ → ℝ := fun _ ↦ 1; let lamBar : ℕ → E1 := fun _ ↦ WithLp.toLp 2 ![-1]
  have hnorm_h : ∀ k, ‖planarAffineCon (x k)‖ = (1 / 4 : ℝ) ^ k := fun k ↦
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
      (by simp [EuclideanSpace.real_norm_sq_eq, x, xBar, d₀])
  have hh_ne : ∀ k, planarAffineCon (x k) ≠ 0 := fun k h0 ↦ by
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    rw [← hnorm_h k, h0, norm_zero] at hpos; exact lt_irrefl 0 hpos
  have hcontr : ∀ k, ‖planarAffineCon (x (k + 1))‖ ≤ (1 / 2 : ℝ) * ‖planarAffineCon (x k)‖ :=
    fun k ↦ by
      rw [hnorm_h, hnorm_h, pow_succ']; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k]
  have hprimal : ∀ (k : ℕ) {t : ℝ}, 1 ≤ t →
      ‖smoothAugLagPrimalGrad planarHalfNormSq planarAffineCon (lamBar k) (r k) (x (k + 1)) t‖ ≤
        ε k := fun k {t} ht1 ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    rw [smoothAugLagPrimalGrad_eq (differentiable_planarHalfNormSq _)
      (differentiable_planarAffineCon _) _ _ ht_pos,
      (hasGradientAt_planarHalfNormSq (x (k + 1))).gradient, adjoint_fderiv_planarAffineCon]
    have hinv : 1 / t ≤ 1 := div_le_one_of_le₀ ht1 ht_pos.le
    have hpk1 : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := pow_succ' _ k
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [x, xBar, d₀, lamBar, r, planarAffineCon_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
      zero_add]
    rw [show 1 + (1 / 4 : ℝ) ^ (k + 1) + (-1 + 1 / t * (1 + (1 / 4 : ℝ) ^ (k + 1) - 1)) =
      (1 + 1 / t) * (1 / 4 : ℝ) ^ (k + 1) by ring, hpk1]
    have hc0_le : (1 + 1 / t) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) ≤
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k]
    have hc0_sq := pow_le_pow_left₀ (by positivity) hc0_le 2; dsimp only [ε]; nlinarith
  obtain ⟨s, tFixed, tVary, lamFixed, lamVary, hfixed, hvary⟩ :=
    exists_fixed_and_varying_of_unit_barrier differentiable_planarAffineCon
      (by norm_num : (-2 : ℝ) < 2) (pow_right_anti₀ (by norm_num) (by norm_num))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) zero_lt_one
      (fun k ↦ (ite_eq_left_iff.2 fun hnot ↦ absurd (hcontr k) hnot).symm)
      (fun _ ↦ by rw [mem_multiplierBox_iff]; intro i; fin_cases i; simp [lamBar]; norm_num)
      hprimal
  have hx_tend : Tendsto x atTop (𝓝 xBar) := by
    simpa [x] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).smul_const d₀).const_add xBar
  have hr_bdd : Bornology.IsBounded (Set.range r) :=
    isBounded_iff_forall_norm_le.2 ⟨1, by rintro _ ⟨_, rfl⟩; simp [r]⟩
  exact ⟨-2, 2, 1 / 2, 2, ε, s, x, tFixed, tVary, r, lamFixed, lamVary, lamBar, xBar,
    hh_ne, hx_tend.mapClusterPt, hr_bdd, hfixed, hvary,
    fixedSmooth_isNLPStationary_of_isBounded_r contDiff_planarHalfNormSq contDiff_planarAffineCon
      hfixed hx_tend.mapClusterPt hr_bdd⟩

/-- Explicit non-constant $\mathbb{R}^2$ witness on the infeasible constraint
$h(x_0, x_1) = x_0^2 + x_1^2 + 1$ with unbounded penalty sequence $r_k = 2^k$, satisfying all
hypotheses of both fixed- and varying-smoothing global convergence and converging to the
infeasibility-stationary origin $(0, 0)$. -/
theorem exists_planar_unbounded_fixed_and_varying_witness :
    ContDiff ℝ 2 planarHalfNormSq ∧ ContDiff ℝ 2 planarInfeasCon ∧
    (∀ y : E2, planarInfeasCon y ≠ 0) ∧
    ∃ (lamMin lamMax τ γ : ℝ) (ε s : ℕ → ℝ) (x : ℕ → E2) (tFixed tVary r : ℕ → ℝ)
      (lamFixed lamVary lamBar : ℕ → E1),
      (∀ k, x k ≠ 0) ∧ MapClusterPt 0 atTop x ∧ ¬ Bornology.IsBounded (Set.range r) ∧
      Bornology.IsBounded (Set.range (fun k ↦ planarInfeasCon (x k))) ∧
      IsFixedSmoothSeq planarHalfNormSq planarInfeasCon lamMin lamMax τ γ ε s x tFixed r
        lamFixed lamBar ∧
      IsVaryingSmoothSeq planarHalfNormSq planarInfeasCon lamMin lamMax τ γ ε s x tVary r
        lamVary lamBar ∧
      IsInfeasibilityStationary planarInfeasCon 0 := by
  have hinfeas : ∀ y : E2, planarInfeasCon y ≠ 0 := fun y hy ↦ by
    have h0 : planarInfeasCon y 0 = 0 := by simp [hy]
    rw [planarInfeasCon_apply] at h0; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  refine ⟨contDiff_planarHalfNormSq, contDiff_planarInfeasCon, hinfeas, ?_⟩
  let ε : ℕ → ℝ := fun k ↦ 5 * (1 / 4 : ℝ) ^ k
  let v₀ : E2 := WithLp.toLp 2 ![1 / 4, 1 / 4]
  let x : ℕ → E2 := fun k ↦ ((1 / 8 : ℝ) ^ k) • v₀
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k; let lamBar : ℕ → E1 := fun _ ↦ 0
  have hv₀_sq : ‖v₀‖ ^ 2 = 1 / 8 := by
    simp [v₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hv₀_le : ‖v₀‖ ≤ 1 := le_of_sq_le_sq (by rw [hv₀_sq]; norm_num) zero_le_one
  have hx_ne : ∀ k, x k ≠ 0 := fun k hk ↦ by
    have hpos : (0 : ℝ) < (1 / 8 : ℝ) ^ k * (1 / 4) := by positivity
    exact hpos.ne' (by simpa [x, v₀] using (show x k 0 = 0 by simp [hk]).symm)
  have hx_norm : ∀ k, ‖x k‖ ≤ (1 / 8 : ℝ) ^ k := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hv₀_le
  have hx_sq_le : ∀ k, ‖x k‖ ^ 2 ≤ 1 / 8 := fun k ↦ by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), hv₀_sq]
    have hp : (1 / 8 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) k]
  have hnorm_h : ∀ k, ‖planarInfeasCon (x k)‖ = ‖x k‖ ^ 2 + 1 := fun k ↦
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
      (by simp [EuclideanSpace.real_norm_sq_eq, planarInfeasCon_apply, Fin.sum_univ_two])
  have hr_step : ∀ k, r (k + 1) =
      if ‖planarInfeasCon (x (k + 1))‖ ≤ (1 / 2 : ℝ) * ‖planarInfeasCon (x k)‖ then r k
      else 2 * r k := fun k ↦ by
    rw [ite_eq_right_iff.2 fun hle ↦ by
      rw [hnorm_h, hnorm_h] at hle; linarith [sq_nonneg ‖x (k + 1)‖, hx_sq_le k]]
    dsimp only [r]; rw [pow_succ']
  have hr_unbdd : ¬ Bornology.IsBounded (Set.range r) := fun hbdd ↦
    not_bddAbove_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) hbdd.bddAbove
  have hh_bdd : Bornology.IsBounded (Set.range (fun k ↦ planarInfeasCon (x k))) :=
    isBounded_iff_forall_norm_le.2 ⟨2, by
      rintro _ ⟨k, rfl⟩; rw [hnorm_h k]; linarith [hx_sq_le k]⟩
  have hprimal : ∀ (k : ℕ) {t : ℝ}, 1 ≤ t →
      ‖smoothAugLagPrimalGrad planarHalfNormSq planarInfeasCon (lamBar k) (r k) (x (k + 1)) t‖ ≤
        ε k := fun k {t} ht1 ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    rw [smoothAugLagPrimalGrad_eq (differentiable_planarHalfNormSq _)
      (differentiable_planarInfeasCon _) _ _ ht_pos,
      (hasGradientAt_planarHalfNormSq (x (k + 1))).gradient, adjoint_fderiv_planarInfeasCon,
      zero_add]
    have hval0 : ((r k / t) • planarInfeasCon (x (k + 1))) 0 =
        (r k / t) * (‖x (k + 1)‖ ^ 2 + 1) := by
      simp [planarInfeasCon_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [hval0, show x (k + 1) + (2 * ((r k / t) * (‖x (k + 1)‖ ^ 2 + 1))) • x (k + 1) =
      (1 + 2 * (r k / t) * (‖x (k + 1)‖ ^ 2 + 1)) • x (k + 1) by rw [add_smul, one_smul]; ring_nf,
      norm_smul, Real.norm_of_nonneg (by dsimp only [r]; positivity)]
    have hrt : r k / t ≤ (2 : ℝ) ^ k := by dsimp only [r]; exact div_le_self (by positivity) ht1
    have hcoef : 1 + 2 * (r k / t) * (‖x (k + 1)‖ ^ 2 + 1) ≤ 5 * (2 : ℝ) ^ k := by
      have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
      have hmul : (r k / t) * (‖x (k + 1)‖ ^ 2 + 1) ≤ (2 : ℝ) ^ k * 2 :=
        mul_le_mul hrt (by linarith [hx_sq_le (k + 1)]) (by positivity) (by positivity)
      linarith
    have hx_le : ‖x (k + 1)‖ ≤ (1 / 8 : ℝ) ^ k :=
      (hx_norm (k + 1)).trans (pow_right_anti₀ (by norm_num) (by norm_num) (Nat.le_succ k))
    calc (1 + 2 * (r k / t) * (‖x (k + 1)‖ ^ 2 + 1)) * ‖x (k + 1)‖
        ≤ (5 * (2 : ℝ) ^ k) * (1 / 8 : ℝ) ^ k :=
          mul_le_mul hcoef hx_le (norm_nonneg _) (by positivity)
      _ = ε k := by dsimp only [ε]; rw [mul_assoc, ← mul_pow]; norm_num
  obtain ⟨s, tFixed, tVary, lamFixed, lamVary, hfixed, hvary⟩ :=
    exists_fixed_and_varying_of_unit_barrier differentiable_planarInfeasCon
      (by norm_num : (-1 : ℝ) < 1)
      (fun _ _ hab ↦ mul_le_mul_of_nonneg_left
        (pow_right_anti₀ (by norm_num) (by norm_num) hab) (by norm_num))
      (by simpa [ε] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).const_mul 5) zero_lt_one hr_step
      (fun _ ↦ by rw [mem_multiplierBox_iff]; intro i; fin_cases i; simp [lamBar]) hprimal
  have hx_tend : Tendsto x atTop (𝓝 0) := by
    simpa [x] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num)).smul_const v₀
  exact ⟨-1, 1, 1 / 2, 2, ε, s, x, tFixed, tVary, r, lamFixed, lamVary, lamBar,
    hx_ne, hx_tend.mapClusterPt, hr_unbdd, hh_bdd, hfixed, hvary,
    varyingSmooth_isInfeasibilityStationary_of_unbounded_r contDiff_planarHalfNormSq
      contDiff_planarInfeasCon hvary hx_tend.mapClusterPt hr_unbdd⟩

end PlanarNonVacuityWitnesses

end Papers.arxiv_2410_03050
