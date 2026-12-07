module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roussel Desmond Nzoyem, David A. W. Barton,
   Tom Deakin, "Neural Context Flows for Meta-Learning of Dynamical Systems", arXiv:2405.02154
   (v6), https://arxiv.org/abs/2405.02154v6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2405_02154.ProximalStep

import PaperLib.Dynamics.Hyperbolic.CenterStableManifoldExt
import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
import PaperLib.Optimization.VariationalAnalysis.AnalyticKL
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Almost-Sure Second-Order Convergence of Proximal Alternating Minimization

This module proves global Kurdyka–Łojasiewicz critical-point convergence and almost-sure
second-order stationarity of exact Proximal Alternating Minimization (`IsExactPamSeq`) for `C²`
bi-smooth nonconvex objectives (`arXiv:2405.02154v6`), together with smooth errata counterexamples,
a joint non-vacuity witness, and `L¹`-regularization non-smoothness theorems under standard Lean
axioms:

- `pam_sufficient_decrease`, `antitone_isExactPamSeq`, `isBounded_of_isExactPamSeq_coercive`:
  monotonic energy decrease with squared-step dissipation `(β / 2) * ‖z_{q+1} - z_q‖²` and a priori
  trajectory boundedness for coercive objectives.
- `exists_lipschitzOnWith_gradient_of_isBounded`, `tendsto_criticalPoint_of_isExactPamSeq_kl`:
  bounded-set Lipschitz continuity of `∇ Φ` for `C²` objectives on finite-dimensional Hilbert spaces
  and finite-length global convergence `∑ ‖z_{q+1} - z_q‖ < ∞`, `z_q → z_*` with `∇ Φ z_* = 0` under
  the subdifferential Kurdyka–Łojasiewicz (`KL`) property.
- `theorem_convergence`, `theorem_convergence_ncf`, `theorem_convergence_coercive_analytic`:
  almost-sure convergence to second-order stationary points (`IsSecondOrderStationary Φ z_*`) for
  bounded exact `PAM` trajectories (`IsExactPamSeq`) of `C²` bi-smooth KL objectives with `L < β`
  under any initialization distribution `ν ≪ μ` (`ν ≪ volume` on the Neural Context Flow
  parameter-context product space), plus unconditional almost-sure convergence for coercive
  real-analytic objectives.
- `counterexample_alg1_zero_xi_init_saddle`, `counterexample_pam_beta_eq_L_no_minimizer`,
  `counterexample_inner_gd_large_lr_diverges`, `exists_nontrivial_pam_second_order_witness`:
  smooth counterexamples for the initialization/hyperparameter omissions in `alg:ncf_proximal` and
  a nontrivial strict-saddle witness satisfying all hypotheses simultaneously.
- `not_differentiableAt_metaLoss_of_differentiableAt`,
  `not_differentiableAt_metaLossOnDataset_of_differentiableAt`,
  `not_isBiSmooth_and_not_contDiff_metaLoss`, `not_isBiSmooth_and_not_contDiff_metaLossOnDataset`:
  explicit theorems showing that the `L¹`-regularized NCF objectives fail differentiability at any
  context vector with a zero coordinate and fail both `IsBiSmooth` and `ContDiff ℝ 2` whenever
  `lam1 > 0` and `d_ξ > 0`.

## Main declarations

- `pam_sufficient_decrease`, `antitone_isExactPamSeq`, `isBounded_of_isExactPamSeq_coercive`.
- `exists_lipschitzOnWith_gradient_of_isBounded`, `tendsto_criticalPoint_of_isExactPamSeq_kl`.
- `theorem_convergence`, `theorem_convergence_ncf`, `theorem_convergence_coercive_analytic`.
- `counterexample_alg1_zero_xi_init_saddle`, `counterexample_pam_beta_eq_L_no_minimizer`,
  `counterexample_inner_gd_large_lr_diverges`, `exists_nontrivial_pam_second_order_witness`.
- `not_differentiableAt_metaLoss_of_differentiableAt`,
  `not_differentiableAt_metaLossOnDataset_of_differentiableAt`,
  `not_isBiSmooth_and_not_contDiff_metaLoss`, `not_isBiSmooth_and_not_contDiff_metaLossOnDataset`.

## Source correspondence

- `the:convergence`, `alg:ncf_proximal`, `app:convproximal`
  (`main.tex`, lines 503–580, 611–613, 1312–1326):
  `pam_sufficient_decrease`, `isBounded_of_isExactPamSeq_coercive`,
  `exists_lipschitzOnWith_gradient_of_isBounded`, `tendsto_criticalPoint_of_isExactPamSeq_kl`,
  `theorem_convergence`, `theorem_convergence_ncf`, `theorem_convergence_coercive_analytic`.

## Formalization Notes

- In `alg:ncf_proximal` line 3 (`main.tex` line 557), context vectors are deterministically
  initialized at `ξ_0 = 0` while only `θ_0` is randomized, whereas `the:convergence` (`main.tex`
  line 539) requires a joint random initialization `(θ_0, ξ_0)` absolutely continuous with respect
  to full-space Lebesgue measure (`counterexample_alg1_zero_xi_init_saddle`).
- In `alg:ncf_proximal` line 4 (`main.tex` line 558), the proximity weight allows `β ≥ L` rather
  than strict `L < β`; at `β = L` the proximal subproblem can be unbounded below with no minimizer
  (`counterexample_pam_beta_eq_L_no_minimizer`).
- In `alg:ncf_proximal` line 4 (`main.tex` line 558), inner gradient-descent step sizes only specify
  `η_θ, η_ξ > 0` without `η < 2 / (β + L)`; large positive step sizes diverge exponentially even
  when initialized at the previous iterate (`counterexample_inner_gd_large_lr_diverges`).
- `the:convergence` (`main.tex` line 539) is stated for `alg:ncf_proximal`'s finite inner
  gradient-descent loops (`IsInnerGdPamSeq`, terminating "Until converges" with no vanishing
  tolerance) and omits global `C²` regularity of `L` (needed for `C¹` invertibility of `pamStep`
  and Hessian linearization). The proved convergence theorems formalize the exact-PAM idealization
  (`IsExactPamSeq`) with explicit `ContDiff ℝ 2` hypothesis `hΦ` (alongside single-step inner-GD
  contraction `dist_isInnerGdPamSeq_prox_le`).
- `main.tex` lines 531 and 1325 claim that `alg:ncf_proximal` / `the:convergence` handle
  non-smooth `L¹` regularization (`(λ₁ / d_ξ) ‖ξ^e‖₁` in `eq:loss`), whereas `IsBiSmooth` and
  `ContDiff ℝ 2` force the smooth regime `λ₁ = 0` (`not_isBiSmooth_and_not_contDiff_metaLoss`,
  `not_isBiSmooth_and_not_contDiff_metaLossOnDataset`).
-/

public section
namespace Papers.arxiv_2405_02154

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal

/-! ### Sufficient decrease and coercivity boundedness -/

section SufficientDecreaseAndCoercivity
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Two-block sufficient decrease for any exact `PAM` sequence `(θ_q, ξ_q)`: each outer step
decreases `L` by at least `(β / 2) * ‖z_{q+1} - z_q‖²` in the joint `ℓ²` product norm. -/
theorem pam_sufficient_decrease {L : E₁ → E₂ → ℝ} {β : ℝ} {θ : ℕ → E₁} {ξ : ℕ → E₂}
    (hseq : IsExactPamSeq L β θ ξ) (q : ℕ) :
    L (θ (q + 1)) (ξ (q + 1)) +
        (β / 2) * ‖WithLp.toLp 2 (θ (q + 1), ξ (q + 1)) - WithLp.toLp 2 (θ q, ξ q)‖ ^ 2 ≤
      L (θ q) (ξ q) := by
  obtain ⟨hθ, hξ⟩ := isExactPamSeq_iff.mp hseq q
  have h1 := hθ.apply_add_le
  have h2 := hξ.apply_add_le
  have hnorm : ‖WithLp.toLp 2 (θ (q + 1), ξ (q + 1)) - WithLp.toLp 2 (θ q, ξ q)‖ ^ 2 =
      ‖θ (q + 1) - θ q‖ ^ 2 + ‖ξ (q + 1) - ξ q‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq]
    exact WithLp.prod_inner_apply _ _
  rw [hnorm]
  linarith

/-- Objective values `q ↦ L (θ q) (ξ q)` are nonincreasing along any exact `PAM` sequence with
`0 ≤ β`. -/
theorem antitone_isExactPamSeq {L : E₁ → E₂ → ℝ} {β : ℝ} {θ : ℕ → E₁} {ξ : ℕ → E₂}
    (hβ : 0 ≤ β) (hseq : IsExactPamSeq L β θ ξ) : Antitone (fun q ↦ L (θ q) (ξ q)) :=
  antitone_nat_of_succ_le fun q ↦ by
    have hdesc := pam_sufficient_decrease hseq q
    have hnn : 0 ≤ (β / 2) *
        ‖WithLp.toLp 2 (θ (q + 1), ξ (q + 1)) - WithLp.toLp 2 (θ q, ξ q)‖ ^ 2 :=
      mul_nonneg (div_nonneg hβ zero_le_two) (sq_nonneg _)
    linarith

/-- Coercivity implies boundedness of every exact `PAM` trajectory when `0 ≤ β`: if `Φ(z) → +∞` as
`‖z‖ → ∞` (`Bornology.cobounded`), then `{z_q | q ∈ ℕ}` is bounded. -/
theorem isBounded_of_isExactPamSeq_coercive {L : E₁ → E₂ → ℝ} {β : ℝ} {θ : ℕ → E₁} {ξ : ℕ → E₂}
    (hβ : 0 ≤ β)
    (hcoerc : Tendsto (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2)
      (Bornology.cobounded (WithLp 2 (E₁ × E₂))) atTop)
    (hseq : IsExactPamSeq L β θ ξ) :
    Bornology.IsBounded (Set.range fun q ↦ WithLp.toLp 2 (θ q, ξ q)) := by
  let Φ : WithLp 2 (E₁ × E₂) → ℝ := fun z ↦ L z.ofLp.1 z.ofLp.2
  have hcob : {z : WithLp 2 (E₁ × E₂) | L (θ 0) (ξ 0) + 1 ≤ Φ z} ∈
      Bornology.cobounded (WithLp 2 (E₁ × E₂)) :=
    (Filter.tendsto_atTop.mp hcoerc) (L (θ 0) (ξ 0) + 1)
  have hbdd_compl : Bornology.IsBounded
      {z : WithLp 2 (E₁ × E₂) | L (θ 0) (ξ 0) + 1 ≤ Φ z}ᶜ :=
    Bornology.isBounded_compl_iff.mpr hcob
  refine hbdd_compl.subset ?_
  rintro _ ⟨q, rfl⟩
  change ¬ (L (θ 0) (ξ 0) + 1 ≤ L (θ q) (ξ q))
  linarith [antitone_isExactPamSeq hβ hseq (Nat.zero_le q)]

private lemma norm_fst_le_withLp (z : WithLp 2 (E₁ × E₂)) : ‖z.fst‖ ≤ ‖z‖ := by
  have hsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq]; exact (WithLp.prod_inner_apply z z).symm
  nlinarith [sq_nonneg ‖z.snd‖, norm_nonneg z.fst, norm_nonneg z]

private lemma norm_snd_le_withLp (z : WithLp 2 (E₁ × E₂)) : ‖z.snd‖ ≤ ‖z‖ := by
  have hsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq]; exact (WithLp.prod_inner_apply z z).symm
  nlinarith [sq_nonneg ‖z.fst‖, norm_nonneg z.snd, norm_nonneg z]

private lemma norm_withLp_le_add_fst_snd (z : WithLp 2 (E₁ × E₂)) : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  have hsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq]; exact (WithLp.prod_inner_apply z z).symm
  nlinarith [mul_nonneg (norm_nonneg z.fst) (norm_nonneg z.snd), norm_nonneg z.fst,
    norm_nonneg z.snd, norm_nonneg z]

end SufficientDecreaseAndCoercivity

/-! ### Bounded-set gradient Lipschitzness and global Kurdyka–Łojasiewicz convergence -/

section GlobalKLConvergence
variable {E₁ E₂ H : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- On a finite-dimensional real Hilbert space, the gradient `∇ Φ` of any `C²` function `Φ : H → ℝ`
is Lipschitz on every bounded subset `S ⊆ H`. -/
theorem exists_lipschitzOnWith_gradient_of_isBounded {Φ : H → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    {S : Set H} (hbdd : Bornology.IsBounded S) : ∃ K : ℝ≥0, LipschitzOnWith K (∇ Φ) S := by
  obtain ⟨R, hR_sub⟩ := hbdd.subset_closedBall (0 : H)
  let R₀ : ℝ := max R 0
  have hS_sub : S ⊆ closedBall (0 : H) R₀ :=
    hR_sub.trans (closedBall_subset_closedBall (le_max_left R 0))
  have hg_cd : ContDiff ℝ 1 (∇ Φ) := hΦ.gradient_right (by norm_num)
  have hfderiv_cont : Continuous (fderiv ℝ (∇ Φ)) := hg_cd.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : H) R₀).exists_bound_of_continuousOn
    hfderiv_cont.continuousOn
  let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hlip_ball : LipschitzOnWith K (∇ Φ) (closedBall (0 : H) R₀) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hg_cd.differentiable one_ne_zero x) (fun x hx ↦ ?_) (convex_closedBall 0 R₀)
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC x hx).trans (le_max_left C 0)
  exact ⟨K, hlip_ball.mono hS_sub⟩

/-- Global finite-length critical-point convergence of bounded exact `PAM` sequences on
finite-dimensional real Hilbert spaces under the subdifferential Kurdyka–Łojasiewicz property. -/
theorem tendsto_criticalPoint_of_isExactPamSeq_kl {L : E₁ → E₂ → ℝ} {β L_lip : ℝ}
    {θ : ℕ → E₁} {ξ : ℕ → E₂}
    (hΦ_cd : ContDiff ℝ 1 (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2))
    (hlip_bdd : ∀ S : Set (WithLp 2 (E₁ × E₂)), Bornology.IsBounded S →
      ∃ K : ℝ≥0, LipschitzOnWith K (∇ (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2)) S)
    (hL : IsBiSmooth L L_lip) (hβ_pos : 0 < β) (hβ : L_lip ≤ β)
    (hkl : VariationalAnalysis.IsSubdiffKLFun
      (fun z : WithLp 2 (E₁ × E₂) ↦ ((L z.ofLp.1 z.ofLp.2 : ℝ) : EReal)))
    (hseq : IsExactPamSeq L β θ ξ)
    (hbdd : Bornology.IsBounded (Set.range fun q ↦ WithLp.toLp 2 (θ q, ξ q))) :
    Summable (fun q ↦ ‖WithLp.toLp 2 (θ (q + 1), ξ (q + 1)) - WithLp.toLp 2 (θ q, ξ q)‖) ∧
      ∃ z_star : WithLp 2 (E₁ × E₂),
        Tendsto (fun q ↦ WithLp.toLp 2 (θ q, ξ q)) atTop (𝓝 z_star) ∧
        ∇ (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2) z_star = 0 := by
  let Z := WithLp 2 (E₁ × E₂)
  let Φ : Z → ℝ := fun z ↦ L z.ofLp.1 z.ofLp.2
  let φ : Z → EReal := fun z ↦ (Φ z : EReal)
  let z : ℕ → Z := fun q ↦ WithLp.toLp 2 (θ q, ξ q)
  obtain ⟨_, hL₁, hL₂⟩ := isBiSmooth_iff.mp hL
  have hΦ_diff : ∀ w : Z, DifferentiableAt ℝ Φ w := fun w ↦ hΦ_cd.differentiable one_ne_zero w
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Z)
  let R₀ : ℝ := max R 0
  have hz_norm : ∀ q : ℕ, ‖z q‖ ≤ R₀ := fun q ↦
    mem_closedBall_zero_iff.mp
      (closedBall_subset_closedBall (le_max_left R 0) (hR (mem_range_self q)))
  obtain ⟨K, hK_lip⟩ := hlip_bdd (closedBall (0 : Z) (2 * R₀)) isBounded_closedBall
  have hH1 : ∃ a > (0 : ℝ), ∀ q, φ (z (q + 1)) + ((a * ‖z (q + 1) - z q‖ ^ 2 : ℝ) : EReal) ≤
      φ (z q) := by
    refine ⟨β / 2, half_pos hβ_pos, fun q ↦ ?_⟩
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact pam_sufficient_decrease hseq q
  have hH2 : ∃ b > (0 : ℝ), ∀ q, ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (q + 1)),
      ‖w‖ ≤ b * ‖z (q + 1) - z q‖ := by
    refine ⟨(K : ℝ) + 2 * β, by linarith [K.coe_nonneg], fun q ↦ ?_⟩
    refine ⟨fderiv ℝ Φ (z (q + 1)), ?_, ?_⟩
    · rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hΦ_cd.contDiffAt]
      exact mem_singleton _
    · rw [← toDual_gradient (𝕜 := ℝ) (f := Φ) (x := z (q + 1)), LinearIsometryEquiv.norm_map]
      let m : Z := WithLp.toLp 2 (θ (q + 1), ξ q)
      have hz_mem : z (q + 1) ∈ closedBall (0 : Z) (2 * R₀) := by
        rw [mem_closedBall_zero_iff]
        linarith [hz_norm (q + 1), le_max_right R 0]
      have hm_mem : m ∈ closedBall (0 : Z) (2 * R₀) := by
        rw [mem_closedBall_zero_iff]
        calc ‖m‖ ≤ ‖θ (q + 1)‖ + ‖ξ q‖ := norm_withLp_le_add_fst_snd m
          _ ≤ ‖z (q + 1)‖ + ‖z q‖ :=
              add_le_add (norm_fst_le_withLp (z (q + 1))) (norm_snd_le_withLp (z q))
          _ ≤ 2 * R₀ := by linarith [hz_norm (q + 1), hz_norm q]
      obtain ⟨hp₁, hp₂⟩ := isExactPamSeq_iff.mp hseq q
      have hg₁ := (isProxStep_iff_gradient_add_smul_eq_zero (hL₁ (ξ q)).1 (hL₁ (ξ q)).2 hβ
        (θ q) (θ (q + 1))).mp hp₁
      have hg₂ := (isProxStep_iff_gradient_add_smul_eq_zero (hL₂ (θ (q + 1))).1
        (hL₂ (θ (q + 1))).2 hβ (ξ q) (ξ (q + 1))).mp hp₂
      have hm_fst : ‖(∇ Φ m).fst‖ ≤ β * ‖z (q + 1) - z q‖ := by
        rw [congrArg WithLp.fst (gradient_joint_eq_toLp (hΦ_diff m))]
        change ‖∇ (fun u ↦ L u (ξ q)) (θ (q + 1))‖ ≤ _
        rw [eq_neg_of_add_eq_zero_left hg₁, norm_neg, norm_smul, Real.norm_of_nonneg hβ_pos.le]
        exact mul_le_mul_of_nonneg_left (norm_fst_le_withLp (z (q + 1) - z q)) hβ_pos.le
      have hz_snd : ‖(∇ Φ (z (q + 1))).snd‖ ≤ β * ‖z (q + 1) - z q‖ := by
        rw [congrArg WithLp.snd (gradient_joint_eq_toLp (hΦ_diff (z (q + 1))))]
        change ‖∇ (fun v ↦ L (θ (q + 1)) v) (ξ (q + 1))‖ ≤ _
        rw [eq_neg_of_add_eq_zero_left hg₂, norm_neg, norm_smul, Real.norm_of_nonneg hβ_pos.le]
        exact mul_le_mul_of_nonneg_left (norm_snd_le_withLp (z (q + 1) - z q)) hβ_pos.le
      have hdiff_zm : ‖z (q + 1) - m‖ ≤ ‖z (q + 1) - z q‖ := by
        have hsq : ‖z (q + 1) - m‖ ^ 2 = ‖ξ (q + 1) - ξ q‖ ^ 2 := by
          simp only [← real_inner_self_eq_norm_sq]; rw [WithLp.prod_inner_apply]
          change ⟪θ (q + 1) - θ (q + 1), _⟫_ℝ + ⟪ξ (q + 1) - ξ q, ξ (q + 1) - ξ q⟫_ℝ = _
          simp
        rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
        exact norm_snd_le_withLp (z (q + 1) - z q)
      have hlip_step : ‖∇ Φ (z (q + 1)) - ∇ Φ m‖ ≤ (K : ℝ) * ‖z (q + 1) - z q‖ := by
        have hd := hK_lip.dist_le_mul (z (q + 1)) hz_mem m hm_mem
        rw [dist_eq_norm, dist_eq_norm] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left hdiff_zm K.coe_nonneg)
      have hz_fst : ‖(∇ Φ (z (q + 1))).fst‖ ≤ ((K : ℝ) + β) * ‖z (q + 1) - z q‖ := by
        calc ‖(∇ Φ (z (q + 1))).fst‖
            = ‖(∇ Φ (z (q + 1)) - ∇ Φ m).fst + (∇ Φ m).fst‖ :=
              congrArg norm (by rw [WithLp.sub_fst, sub_add_cancel])
          _ ≤ ‖(∇ Φ (z (q + 1)) - ∇ Φ m).fst‖ + ‖(∇ Φ m).fst‖ := norm_add_le _ _
          _ ≤ ‖∇ Φ (z (q + 1)) - ∇ Φ m‖ + ‖(∇ Φ m).fst‖ := add_le_add (norm_fst_le_withLp _) le_rfl
          _ ≤ (K : ℝ) * ‖z (q + 1) - z q‖ + β * ‖z (q + 1) - z q‖ := add_le_add hlip_step hm_fst
          _ = ((K : ℝ) + β) * ‖z (q + 1) - z q‖ := by ring
      calc ‖∇ Φ (z (q + 1))‖
          ≤ ‖(∇ Φ (z (q + 1))).fst‖ + ‖(∇ Φ (z (q + 1))).snd‖ := norm_withLp_le_add_fst_snd _
        _ ≤ ((K : ℝ) + β) * ‖z (q + 1) - z q‖ + β * ‖z (q + 1) - z q‖ := add_le_add hz_fst hz_snd
        _ = ((K : ℝ) + 2 * β) * ‖z (q + 1) - z q‖ := by ring
  have hH3 : ∀ (x : Z) (σ : ℕ → ℕ), StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
      φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x).toReal) := by
    intro x σ _ hlim; refine ⟨EReal.coe_ne_top _, ?_⟩
    simp only [φ, EReal.toReal_coe]
    exact (hΦ_cd.continuous.tendsto x).comp hlim
  obtain ⟨_, _, hsumm, z_star, hz_lim, hsub_zero⟩ :=
    PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent
      (fun _ ↦ EReal.coe_ne_bot _) hkl hbdd (fun _ ↦ EReal.coe_ne_top _) hH1 hH2 hH3
  rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hΦ_cd.contDiffAt,
    mem_singleton_iff, ← toDual_gradient (𝕜 := ℝ) (f := Φ) (x := z_star),
    eq_comm, EmbeddingLike.map_eq_zero_iff] at hsub_zero
  exact ⟨hsumm, z_star, hz_lim, hsub_zero⟩

end GlobalKLConvergence

/-! ### Almost-sure convergence to second-order stationary points -/

section AlmostSureSecondOrderConvergence
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace (WithLp 2 (E₁ × E₂))] [BorelSpace (WithLp 2 (E₁ × E₂))]

/-- Almost-sure second-order convergence of Proximal Alternating Minimization: on finite-dimensional
real Hilbert spaces `E₁`, `E₂`, for any initialization measure `ν ≪ μ` (`μ` an additive Haar
measure), `ν`-almost every initialization `z₀` whose exact `PAM` trajectory (`L_lip < β`) is
bounded has summable step lengths and converges to a second-order stationary point of `Φ`. -/
theorem theorem_convergence {ν μ : Measure (WithLp 2 (E₁ × E₂))} [μ.IsAddHaarMeasure] (hν : ν ≪ μ)
    {L : E₁ → E₂ → ℝ} {β L_lip : ℝ}
    (hΦ : ContDiff ℝ 2 (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2))
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β)
    (hkl : VariationalAnalysis.IsSubdiffKLFun
      (fun z : WithLp 2 (E₁ × E₂) ↦ ((L z.ofLp.1 z.ofLp.2 : ℝ) : EReal))) :
    ∀ᵐ z₀ ∂ν, ∀ (θ : ℕ → E₁) (ξ : ℕ → E₂),
      WithLp.toLp 2 (θ 0, ξ 0) = z₀ → IsExactPamSeq L β θ ξ →
      Bornology.IsBounded (Set.range fun q ↦ WithLp.toLp 2 (θ q, ξ q)) →
      Summable (fun q ↦ ‖WithLp.toLp 2 (θ (q + 1), ξ (q + 1)) - WithLp.toLp 2 (θ q, ξ q)‖) ∧
        ∃ z_star : WithLp 2 (E₁ × E₂),
          Tendsto (fun q ↦ WithLp.toLp 2 (θ q, ξ q)) atTop (𝓝 z_star) ∧
          IsSecondOrderStationary (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2) z_star := by
  let Z := WithLp 2 (E₁ × E₂); let Φ : Z → ℝ := fun z ↦ L z.ofLp.1 z.ofLp.2
  let F : Z → Z := pamStep L β hL hβ
  have hnull : μ {z₀ : Z | ∃ p ∈ {p : Z | F p = p ∧ ∃ (v : Z) (lam : ℝ),
      v ≠ 0 ∧ fderiv ℝ F p v = lam • v ∧ 1 < |lam|},
      Tendsto (fun q ↦ F^[q] z₀) atTop (𝓝 p)} = 0 :=
    Dynamics.addHaar_tendsto_realUnstableFixedPoints_eq_zero μ (contDiff_pamStep hL hβ hΦ)
      (isUnit_fderiv_pamStep hL hβ hΦ)
  have hae : ∀ᵐ z₀ ∂ν, z₀ ∉ {z₀ : Z | ∃ p ∈ {p : Z | F p = p ∧ ∃ (v : Z) (lam : ℝ),
      v ≠ 0 ∧ fderiv ℝ F p v = lam • v ∧ 1 < |lam|},
      Tendsto (fun q ↦ F^[q] z₀) atTop (𝓝 p)} := compl_mem_ae_iff.mpr (hν hnull)
  filter_upwards [hae] with z₀ hz₀ θ ξ hinit hseq hbdd
  obtain ⟨hsumm, z_star, hz_lim, hcrit⟩ := tendsto_criticalPoint_of_isExactPamSeq_kl
    (hΦ.of_le one_le_two) (fun _ hS ↦ exists_lipschitzOnWith_gradient_of_isBounded hΦ hS)
    hL (lt_of_le_of_lt (isBiSmooth_iff.mp hL).1 hβ) hβ.le hkl hseq hbdd
  refine ⟨hsumm, z_star, hz_lim, ?_⟩
  by_contra hnot2
  obtain ⟨w, lam, hw_ne, heig, hlam_gt1⟩ :=
    exists_real_unstable_eigenvector_pamStep_of_not_secondOrder hL hβ hΦ hcrit hnot2
  have hfp : F z_star = z_star := (pamStep_eq_self_iff_gradient_eq_zero hL hβ
    ((hΦ.differentiable (by norm_num)).differentiableAt (x := z_star))).mpr hcrit
  have horb : Tendsto (fun q ↦ F^[q] z₀) atTop (𝓝 z_star) :=
    hz_lim.congr fun q ↦ by rw [isExactPamSeq_eq_iterate_pamStep hL hβ hseq q, hinit]
  exact hz₀ ⟨z_star, ⟨hfp, w, lam, hw_ne, heig, lt_of_lt_of_le hlam_gt1 (le_abs_self lam)⟩, horb⟩

/-- Unconditional almost-sure second-order convergence of `PAM` for coercive real-analytic
bi-smooth objectives (`L_lip < β`): every trajectory is automatically bounded and satisfies the
subdifferential `KL` property, so `ν`-almost every initialization `z₀` (`ν ≪ μ`) converges with
summable step lengths to a second-order stationary point. -/
theorem theorem_convergence_coercive_analytic {ν μ : Measure (WithLp 2 (E₁ × E₂))}
    [μ.IsAddHaarMeasure] (hν : ν ≪ μ) {L : E₁ → E₂ → ℝ} {β L_lip : ℝ}
    (hana : AnalyticOnNhd ℝ (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2) Set.univ)
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β)
    (hcoerc : Tendsto (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2)
      (Bornology.cobounded (WithLp 2 (E₁ × E₂))) atTop) :
    ∀ᵐ z₀ ∂ν,
      (Summable (fun q ↦
          ‖(pamStep L β hL hβ)^[q + 1] z₀ - (pamStep L β hL hβ)^[q] z₀‖) ∧
        ∃ z_star : WithLp 2 (E₁ × E₂),
          Tendsto (fun q ↦ (pamStep L β hL hβ)^[q] z₀) atTop (𝓝 z_star) ∧
          IsSecondOrderStationary (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2) z_star) ∧
      ∀ (θ : ℕ → E₁) (ξ : ℕ → E₂),
        WithLp.toLp 2 (θ 0, ξ 0) = z₀ → IsExactPamSeq L β θ ξ →
        Summable (fun q ↦ ‖WithLp.toLp 2 (θ (q + 1), ξ (q + 1)) - WithLp.toLp 2 (θ q, ξ q)‖) ∧
          ∃ z_star : WithLp 2 (E₁ × E₂),
            Tendsto (fun q ↦ WithLp.toLp 2 (θ q, ξ q)) atTop (𝓝 z_star) ∧
            IsSecondOrderStationary (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2) z_star := by
  have hΦ : ContDiff ℝ 2 (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2) := hana.contDiff
  have hkl : VariationalAnalysis.IsSubdiffKLFun
      (fun z : WithLp 2 (E₁ × E₂) ↦ ((L z.ofLp.1 z.ofLp.2 : ℝ) : EReal)) :=
    VariationalAnalysis.isSubdiffKLFun_of_analyticOnNhd hana
  have hβ_nonneg : 0 ≤ β := (lt_of_le_of_lt (isBiSmooth_iff.mp hL).1 hβ).le
  filter_upwards [theorem_convergence hν hΦ hL hβ hkl] with z₀ hz₀
  have hall : ∀ (θ : ℕ → E₁) (ξ : ℕ → E₂), WithLp.toLp 2 (θ 0, ξ 0) = z₀ →
      IsExactPamSeq L β θ ξ →
      Summable (fun q ↦ ‖WithLp.toLp 2 (θ (q + 1), ξ (q + 1)) - WithLp.toLp 2 (θ q, ξ q)‖) ∧
        ∃ z_star : WithLp 2 (E₁ × E₂),
          Tendsto (fun q ↦ WithLp.toLp 2 (θ q, ξ q)) atTop (𝓝 z_star) ∧
          IsSecondOrderStationary (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2) z_star :=
    fun θ ξ hinit hseq ↦
      hz₀ θ ξ hinit hseq (isBounded_of_isExactPamSeq_coercive hβ_nonneg hcoerc hseq)
  refine ⟨?_, hall⟩
  let θ₀ : ℕ → E₁ := fun q ↦ ((pamStep L β hL hβ)^[q] z₀).fst
  let ξ₀ : ℕ → E₂ := fun q ↦ ((pamStep L β hL hβ)^[q] z₀).snd
  have hpair : ∀ q : ℕ, WithLp.toLp 2 (θ₀ q, ξ₀ q) = (pamStep L β hL hβ)^[q] z₀ := fun q ↦ by
    apply WithLp.ofLp_injective 2; rfl
  have hseq₀ : IsExactPamSeq L β θ₀ ξ₀ := (isExactPamSeq_iff_pamStep L β hL hβ θ₀ ξ₀).mpr fun q ↦ by
    rw [hpair (q + 1), hpair q, Function.iterate_succ_apply']
  simpa [hpair] using hall θ₀ ξ₀ (hpair 0) hseq₀

end AlmostSureSecondOrderConvergence

/-- Specialization of almost-sure second-order `PAM` convergence to the Neural Context Flow
parameter-context space `ℝ^{d_θ} × (ℝ^{d_ξ})^m` under any initialization law `ν ≪ volume`
(including `ν = volume` via `Measure.AbsolutelyContinuous.rfl`). -/
theorem theorem_convergence_ncf {d_θ d_ξ m : ℕ}
    {ν : Measure (WithLp 2 (EuclideanSpace ℝ (Fin d_θ) ×
      PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ))))}
    (hν : ν ≪ volume)
    {L : EuclideanSpace ℝ (Fin d_θ) →
      PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) → ℝ}
    {β L_lip : ℝ}
    (hΦ : ContDiff ℝ 2 (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d_θ) ×
      PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ))) ↦ L z.ofLp.1 z.ofLp.2))
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β)
    (hkl : VariationalAnalysis.IsSubdiffKLFun (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d_θ) ×
      PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ))) ↦
      ((L z.ofLp.1 z.ofLp.2 : ℝ) : EReal))) :
    ∀ᵐ z₀ ∂ν, ∀ (θ : ℕ → EuclideanSpace ℝ (Fin d_θ))
      (ξ : ℕ → PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ))),
      WithLp.toLp 2 (θ 0, ξ 0) = z₀ →
      IsExactPamSeq L β θ ξ →
      Bornology.IsBounded (Set.range fun q ↦ WithLp.toLp 2 (θ q, ξ q)) →
      Summable (fun q ↦ ‖WithLp.toLp 2 (θ (q + 1), ξ (q + 1)) - WithLp.toLp 2 (θ q, ξ q)‖) ∧
        ∃ z_star : WithLp 2 (EuclideanSpace ℝ (Fin d_θ) ×
            PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ))),
          Tendsto (fun q ↦ WithLp.toLp 2 (θ q, ξ q)) atTop (𝓝 z_star) ∧
          IsSecondOrderStationary (fun z ↦ L z.ofLp.1 z.ofLp.2) z_star :=
  theorem_convergence hν hΦ hL hβ hkl

/-! ### Smooth errata counterexamples and joint non-vacuity witness -/

section ErrataCounterexamplesAndWitnesses

private lemma hasGradientAt_real_of_hasDerivAt {g : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt g d x) :
    HasGradientAt g d x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h.hasFDerivAt.congr_fderiv ?_
  ext
  simp [InnerProductSpace.toDual_apply_apply, mul_comm]

private lemma saddleCos_props :
    let L : ℝ → ℝ → ℝ := fun θ ξ ↦ (1 / 2) * θ ^ 2 + (1 / 2) * ξ ^ 2 + 2 * Real.cos ξ
    let Φ : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ L z.ofLp.1 z.ofLp.2
    AnalyticOnNhd ℝ Φ Set.univ ∧
      IsBiSmooth L 3 ∧
      Tendsto Φ (Bornology.cobounded (WithLp 2 (ℝ × ℝ))) atTop ∧
      ¬ IsSecondOrderStationary Φ 0 := by
  let L : ℝ → ℝ → ℝ := fun θ ξ ↦ (1 / 2) * θ ^ 2 + (1 / 2) * ξ ^ 2 + 2 * Real.cos ξ
  let Φ : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ L z.ofLp.1 z.ofLp.2
  have hgrad₁ : ∀ (ξ u : ℝ), HasGradientAt (fun x ↦ L x ξ) u u := fun ξ u ↦ by
    refine hasGradientAt_real_of_hasDerivAt ?_
    have hd := (((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).add_const
      ((1 / 2 : ℝ) * ξ ^ 2)).add_const (2 * Real.cos ξ)
    exact hd.congr_deriv (by ring)
  have hgrad₂ : ∀ (θ v : ℝ), HasGradientAt (fun y ↦ L θ y) (v - 2 * Real.sin v) v := fun θ v ↦ by
    refine hasGradientAt_real_of_hasDerivAt ?_
    have hd := (((hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ)).const_add
      ((1 / 2 : ℝ) * θ ^ 2)).add ((Real.hasDerivAt_cos v).const_mul 2)
    exact hd.congr_deriv (by ring)
  have hana : AnalyticOnNhd ℝ Φ Set.univ := fun z _ ↦ by
    let fstL := WithLp.fstL 2 ℝ ℝ ℝ
    let sndL := WithLp.sndL 2 ℝ ℝ ℝ
    have hcos : AnalyticAt ℝ (fun w : WithLp 2 (ℝ × ℝ) ↦ Real.cos (sndL w)) z :=
      (Real.analyticAt_cos (x := sndL z)).compContinuousLinearMap
    exact ((analyticAt_const.mul ((fstL.analyticAt z).pow 2)).add
      (analyticAt_const.mul ((sndL.analyticAt z).pow 2))).add (analyticAt_const.mul hcos)
  have hbi : IsBiSmooth L 3 := by
    rw [isBiSmooth_iff]
    refine ⟨by norm_num, fun ξ ↦ ⟨fun u ↦ (hgrad₁ ξ u).differentiableAt, fun u₁ u₂ ↦ ?_⟩,
      fun θ ↦ ⟨fun v ↦ (hgrad₂ θ v).differentiableAt, fun v₁ v₂ ↦ ?_⟩⟩
    · rw [(hgrad₁ ξ u₁).gradient, (hgrad₁ ξ u₂).gradient]
      linarith [norm_nonneg (u₁ - u₂)]
    · rw [(hgrad₂ θ v₁).gradient, (hgrad₂ θ v₂).gradient]
      have hsin : ‖Real.sin v₁ - Real.sin v₂‖ ≤ ‖v₁ - v₂‖ := by
        simpa [dist_eq_norm] using Real.lipschitzWith_sin.dist_le_mul v₁ v₂
      rw [show (v₁ - 2 * Real.sin v₁) - (v₂ - 2 * Real.sin v₂) =
        (v₁ - v₂) - 2 * (Real.sin v₁ - Real.sin v₂) by ring]
      calc ‖(v₁ - v₂) - 2 * (Real.sin v₁ - Real.sin v₂)‖
          ≤ ‖v₁ - v₂‖ + ‖2 * (Real.sin v₁ - Real.sin v₂)‖ := norm_sub_le _ _
        _ = ‖v₁ - v₂‖ + 2 * ‖Real.sin v₁ - Real.sin v₂‖ := by rw [norm_mul]; norm_num
        _ ≤ 3 * ‖v₁ - v₂‖ := by linarith
  have hcoerc : Tendsto Φ (Bornology.cobounded (WithLp 2 (ℝ × ℝ))) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    let R_M : ℝ := Real.sqrt (max 0 (2 * (M + 2))) + 1
    have hnorm : {z : WithLp 2 (ℝ × ℝ) | R_M ≤ ‖z‖} ∈
        Bornology.cobounded (WithLp 2 (ℝ × ℝ)) :=
      (Filter.tendsto_atTop.mp tendsto_norm_cobounded_atTop) R_M
    filter_upwards [hnorm] with z (hz : R_M ≤ ‖z‖)
    have hsq : z.fst ^ 2 + z.snd ^ 2 = ‖z‖ ^ 2 := by
      have h := (WithLp.prod_inner_apply (𝕜 := ℝ) z z).symm
      simpa [← real_inner_self_eq_norm_sq, sq] using h
    have hz_ge : Real.sqrt (max 0 (2 * (M + 2))) ≤ ‖z‖ := by dsimp [R_M] at hz; linarith
    have hnorm_sq : 2 * (M + 2) ≤ ‖z‖ ^ 2 :=
      (le_max_right 0 _).trans ((Real.sqrt_le_left (norm_nonneg z)).mp hz_ge)
    have hcos_lb : -1 ≤ Real.cos z.snd := Real.neg_one_le_cos z.snd
    change M ≤ (1 / 2) * z.fst ^ 2 + (1 / 2) * z.snd ^ 2 + 2 * Real.cos z.snd
    linarith
  have hnot2 : ¬ IsSecondOrderStationary Φ 0 := by
    rw [isSecondOrderStationary_iff]
    rintro ⟨_, hpsd⟩
    let e₂ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 1)
    let γ : ℝ → WithLp 2 (ℝ × ℝ) := fun t ↦ t • e₂
    have hγ0 : γ 0 = 0 := zero_smul ℝ e₂
    have hcurve : HasDerivAt γ e₂ 0 := by
      simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const e₂
    have hcd2 : ContDiff ℝ 2 Φ := hana.contDiff
    have hgrad_c := ((hγ0.symm ▸ hcd2.contDiffAt : ContDiffAt ℝ 2 Φ (γ 0))).hasDerivAt_gradient_comp
      hcurve
    rw [hγ0] at hgrad_c
    have hd_snd : HasDerivAt (fun t : ℝ ↦ (∇ Φ (γ t)).snd)
        ((TauCeti.hessianOperator Φ 0 e₂).snd) 0 :=
      (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hgrad_c
    have hfun_eq : (fun t : ℝ ↦ (∇ Φ (γ t)).snd) = fun t ↦ t - 2 * Real.sin t := by
      ext t
      have hdiff := (hcd2.differentiable (by norm_num)).differentiableAt (x := γ t)
      rw [congrArg WithLp.snd (gradient_joint_eq_toLp hdiff)]
      have hg := (hgrad₂ (γ t).ofLp.1 (γ t).ofLp.2).gradient
      simpa [γ, e₂] using hg
    have hd_explicit : HasDerivAt (fun t : ℝ ↦ t - 2 * Real.sin t) (-1 : ℝ) 0 := by
      have hd := (hasDerivAt_id (0 : ℝ)).sub ((Real.hasDerivAt_sin 0).const_mul 2)
      exact hd.congr_deriv (by simp; norm_num)
    rw [hfun_eq] at hd_snd
    have hsnd_val : (TauCeti.hessianOperator Φ 0 e₂).snd = -1 := hd_snd.unique hd_explicit
    have hquad : ⟪TauCeti.hessianOperator Φ 0 e₂, e₂⟫_ℝ = -1 := by
      rw [WithLp.prod_inner_apply]
      change ⟪(TauCeti.hessianOperator Φ 0 e₂).fst, (0 : ℝ)⟫_ℝ +
        ⟪(TauCeti.hessianOperator Φ 0 e₂).snd, (1 : ℝ)⟫_ℝ = -1
      simp [hsnd_val]
    linarith [hpsd e₂]
  exact ⟨hana, hbi, hcoerc, hnot2⟩

/-- Counterexample to deterministic zero-context initialization (`ξ_0 = 0` with random `θ_0`):
`L(θ, ξ) = (1 / 2) θ² + (1 / 2) ξ² + 2 cos ξ` is real-analytic (`IsSubdiffKLFun`), coercive, and
`3`-bi-smooth (`β = 4 > 3`), yet for every `θ₀ : ℝ` the exact `PAM` trajectory starting at `(θ₀, 0)`
converges to the strict saddle `0` (`¬ IsSecondOrderStationary Φ 0`). -/
theorem counterexample_alg1_zero_xi_init_saddle :
    let L : ℝ → ℝ → ℝ := fun θ ξ ↦ (1 / 2) * θ ^ 2 + (1 / 2) * ξ ^ 2 + 2 * Real.cos ξ
    let Φ : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ L z.ofLp.1 z.ofLp.2
    AnalyticOnNhd ℝ Φ Set.univ ∧
      VariationalAnalysis.IsSubdiffKLFun (fun z ↦ (Φ z : EReal)) ∧
      Tendsto Φ (Bornology.cobounded (WithLp 2 (ℝ × ℝ))) atTop ∧
      IsBiSmooth L 3 ∧
      ¬ IsSecondOrderStationary Φ 0 ∧
      ∀ (θ₀ : ℝ) (θ ξ : ℕ → ℝ),
        θ 0 = θ₀ → ξ 0 = 0 → IsExactPamSeq L 4 θ ξ →
        Tendsto (fun q ↦ WithLp.toLp 2 (θ q, ξ q)) atTop (𝓝 (0 : WithLp 2 (ℝ × ℝ))) := by
  obtain ⟨hana, hbi, hcoerc, hnot2⟩ := saddleCos_props
  refine ⟨hana, VariationalAnalysis.isSubdiffKLFun_of_analyticOnNhd hana, hcoerc, hbi, hnot2, ?_⟩
  intro θ₀ θ ξ hθ0 hξ0 hseq
  obtain ⟨_, hbi₁, hbi₂⟩ := isBiSmooth_iff.mp hbi
  let L : ℝ → ℝ → ℝ := fun u v ↦ (1 / 2) * u ^ 2 + (1 / 2) * v ^ 2 + 2 * Real.cos v
  let θ_exp : ℕ → ℝ := fun q ↦ (4 / 5 : ℝ) ^ q * θ₀
  let ξ_exp : ℕ → ℝ := fun _ ↦ 0
  have hseq_exp : IsExactPamSeq L 4 θ_exp ξ_exp := by
    rw [isExactPamSeq_iff]
    intro q
    refine ⟨(isProxStep_iff_gradient_add_smul_eq_zero (hbi₁ 0).1 (hbi₁ 0).2
      (by norm_num) (θ_exp q) (θ_exp (q + 1))).mpr ?_,
      (isProxStep_iff_gradient_add_smul_eq_zero (hbi₂ (θ_exp (q + 1))).1
      (hbi₂ (θ_exp (q + 1))).2 (by norm_num) 0 0).mpr ?_⟩
    · have hg : HasGradientAt (fun u : ℝ ↦ L u 0) (θ_exp (q + 1)) (θ_exp (q + 1)) := by
        refine hasGradientAt_real_of_hasDerivAt ?_
        have hd := (((hasDerivAt_pow 2 (θ_exp (q + 1))).const_mul (1 / 2 : ℝ)).add_const
          ((1 / 2 : ℝ) * 0 ^ 2)).add_const (2 * Real.cos 0)
        exact hd.congr_deriv (by ring)
      rw [hg.gradient]; dsimp [θ_exp]; ring
    · have hg : HasGradientAt (fun v : ℝ ↦ L (θ_exp (q + 1)) v) 0 0 := by
        refine hasGradientAt_real_of_hasDerivAt ?_
        have hd := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).const_add
          ((1 / 2 : ℝ) * (θ_exp (q + 1)) ^ 2)).add ((Real.hasDerivAt_cos 0).const_mul 2)
        exact hd.congr_deriv (by simp)
      rw [sub_self, smul_zero, add_zero]; exact hg.gradient
  have hβ : (3 : ℝ) < 4 := by norm_num
  have heq : ∀ q : ℕ, WithLp.toLp 2 (θ q, ξ q) = WithLp.toLp 2 (θ_exp q, ξ_exp q) := fun q ↦ by
    rw [isExactPamSeq_eq_iterate_pamStep hbi hβ hseq q,
      isExactPamSeq_eq_iterate_pamStep hbi hβ hseq_exp q, hθ0, hξ0]
    simp [θ_exp, ξ_exp]
  have hlim_θ : Tendsto θ_exp atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (4 / 5 : ℝ) < 1)
    simpa [θ_exp, zero_mul] using hp.mul_const θ₀
  have hlim_pair : Tendsto (fun q ↦ WithLp.toLp 2 (θ_exp q, ξ_exp q)) atTop
      (𝓝 (0 : WithLp 2 (ℝ × ℝ))) := by
    let toLpE := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap
    rw [← map_zero toLpE]
    exact (toLpE.continuous.tendsto (0 : ℝ × ℝ)).comp (hlim_θ.prodMk_nhds tendsto_const_nhds)
  exact hlim_pair.congr fun q ↦ (heq q).symm

/-- Counterexample to allowing equality `β = L_lip` (`β ≥ L_lip` instead of strict `L_lip < β`):
for the `1`-bi-smooth real-analytic objective `L(θ, ξ) = -(1 / 2) θ² + (1 / 2) ξ²` with `β = 1`,
whenever `θ₀ ≠ 0`, the `θ`-proximal subproblem has no global minimizer at all. -/
theorem counterexample_pam_beta_eq_L_no_minimizer :
    let L : ℝ → ℝ → ℝ := fun θ ξ ↦ -(1 / 2) * θ ^ 2 + (1 / 2) * ξ ^ 2
    ContDiff ℝ ⊤ (fun z : WithLp 2 (ℝ × ℝ) ↦ L z.ofLp.1 z.ofLp.2) ∧ IsBiSmooth L 1 ∧
      ∀ (θ₀ ξ₀ : ℝ), θ₀ ≠ 0 → ¬ ∃ θ₁ : ℝ, IsProxStep (fun u ↦ L u ξ₀) 1 θ₀ θ₁ := by
  let L : ℝ → ℝ → ℝ := fun θ ξ ↦ -(1 / 2) * θ ^ 2 + (1 / 2) * ξ ^ 2
  have hgrad₁ : ∀ (ξ u : ℝ), HasGradientAt (fun x ↦ L x ξ) (-u) u := fun ξ u ↦
    hasGradientAt_real_of_hasDerivAt (((hasDerivAt_pow 2 u).const_mul (-(1 / 2 : ℝ))).add_const
      ((1 / 2 : ℝ) * ξ ^ 2) |>.congr_deriv (by ring))
  have hgrad₂ : ∀ (θ v : ℝ), HasGradientAt (fun y ↦ L θ y) v v := fun θ v ↦
    hasGradientAt_real_of_hasDerivAt (((hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ)).const_add
      (-(1 / 2 : ℝ) * θ ^ 2) |>.congr_deriv (by ring))
  refine ⟨?_, isBiSmooth_iff.mpr ?_, fun θ₀ ξ₀ hθ₀ ⟨θ₁, hprox⟩ ↦ ?_⟩
  · let fstL := WithLp.fstL 2 ℝ ℝ ℝ; let sndL := WithLp.sndL 2 ℝ ℝ ℝ
    exact (contDiff_const.mul (fstL.contDiff.pow 2)).add (contDiff_const.mul (sndL.contDiff.pow 2))
  · refine ⟨zero_le_one, fun ξ ↦ ⟨fun u ↦ (hgrad₁ ξ u).differentiableAt, fun u₁ u₂ ↦ ?_⟩,
      fun θ ↦ ⟨fun v ↦ (hgrad₂ θ v).differentiableAt, fun v₁ v₂ ↦ ?_⟩⟩
    · rw [(hgrad₁ ξ u₁).gradient, (hgrad₁ ξ u₂).gradient,
        show -u₁ - -u₂ = -(u₁ - u₂) by ring, norm_neg, one_mul]
    · rw [(hgrad₂ θ v₁).gradient, (hgrad₂ θ v₂).gradient, one_mul]
  · have hineq := isProxStep_iff.mp hprox (θ₁ + θ₀)
    simp only [Real.norm_eq_abs, sq_abs] at hineq
    linarith [sq_pos_of_ne_zero hθ₀]

/-- Counterexample to omitting the inner gradient-descent step-size upper bound `η < 2 / (β + L)`:
for the `1`-bi-smooth convex objective `L(θ, ξ) = (1 / 2) θ² + (1 / 2) ξ²` with `β = 2 > 1` and
learning rate `η = 1 > 2 / (2 + 1)`, the inner gradient-descent iterates initialized at the
previous iterate `θ_prev = 1` (`ξ = 0`) satisfy `u_k = 2 / 3 + (-2)^k / 3` and diverge to infinity.
-/
theorem counterexample_inner_gd_large_lr_diverges :
    let L : ℝ → ℝ → ℝ := fun θ ξ ↦ (1 / 2) * θ ^ 2 + (1 / 2) * ξ ^ 2
    let G : ℝ → ℝ := fun u ↦ L u 0 + (2 / 2) * ‖u - 1‖ ^ 2
    let step : ℝ → ℝ := fun u ↦ u - (1 : ℝ) • ∇ G u
    IsBiSmooth L 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧
      (∀ k : ℕ, step^[k] 1 = 2 / 3 + (-2 : ℝ) ^ k / 3) ∧
      Tendsto (fun k : ℕ ↦ ‖step^[k] 1‖) atTop atTop ∧
      ¬ ∃ u_star : ℝ, Tendsto (fun k : ℕ ↦ step^[k] 1) atTop (𝓝 u_star) := by
  let L : ℝ → ℝ → ℝ := fun θ ξ ↦ (1 / 2) * θ ^ 2 + (1 / 2) * ξ ^ 2
  let G : ℝ → ℝ := fun u ↦ L u 0 + (2 / 2) * ‖u - 1‖ ^ 2
  let step : ℝ → ℝ := fun u ↦ u - (1 : ℝ) • ∇ G u
  have hgrad₁ : ∀ (ξ u : ℝ), HasGradientAt (fun x ↦ L x ξ) u u := fun ξ u ↦
    hasGradientAt_real_of_hasDerivAt (((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).add_const
      ((1 / 2 : ℝ) * ξ ^ 2) |>.congr_deriv (by ring))
  have hgrad₂ : ∀ (θ v : ℝ), HasGradientAt (fun y ↦ L θ y) v v := fun θ v ↦
    hasGradientAt_real_of_hasDerivAt (((hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ)).const_add
      ((1 / 2 : ℝ) * θ ^ 2) |>.congr_deriv (by ring))
  have hbi : IsBiSmooth L 1 := isBiSmooth_iff.mpr ⟨zero_le_one,
    fun ξ ↦ ⟨fun u ↦ (hgrad₁ ξ u).differentiableAt, fun u₁ u₂ ↦ by
      rw [(hgrad₁ ξ u₁).gradient, (hgrad₁ ξ u₂).gradient, one_mul]⟩,
    fun θ ↦ ⟨fun v ↦ (hgrad₂ θ v).differentiableAt, fun v₁ v₂ ↦ by
      rw [(hgrad₂ θ v₁).gradient, (hgrad₂ θ v₂).gradient, one_mul]⟩⟩
  have hG_eq : G = fun u : ℝ ↦ (3 / 2) * u ^ 2 + (-2) * u + 1 := by
    ext u; simp only [G, L, Real.norm_eq_abs, sq_abs]; ring
  have hgradG : ∀ u : ℝ, ∇ G u = 3 * u - 2 := fun u ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ (3 / 2) * x ^ 2 + (-2) * x + 1) (3 * u - 2) u :=
      ((((hasDerivAt_pow 2 u).const_mul (3 / 2 : ℝ)).add
        ((hasDerivAt_id u).const_mul (-2))).add_const 1).congr_deriv (by ring)
    rw [hG_eq]; exact (hasGradientAt_real_of_hasDerivAt hd).gradient
  have hform : ∀ k : ℕ, step^[k] 1 = 2 / 3 + (-2 : ℝ) ^ k / 3 := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih => rw [Function.iterate_succ_apply', ih]; dsimp [step]; rw [hgradG]; ring
  have hdiv : Tendsto (fun k : ℕ ↦ ‖step^[k] 1‖) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    have hpow := (Filter.tendsto_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))) (3 * max M 0 + 3)
    filter_upwards [hpow] with k hk
    rw [hform k, Real.norm_eq_abs]
    rcases Nat.even_or_odd k with hev | hodd
    · rw [hev.neg_pow, abs_of_nonneg (by positivity)]; linarith [le_max_left M 0]
    · rw [hodd.neg_pow, abs_of_nonpos (by linarith [le_max_right M 0])]; linarith [le_max_left M 0]
  refine ⟨hbi, by norm_num, zero_lt_one, hform, hdiv, ?_⟩
  rintro ⟨u_star, hconv⟩; exact not_tendsto_atTop_of_tendsto_nhds hconv.norm hdiv

/-- Joint non-vacuity witness for `theorem_convergence` and `theorem_convergence_coercive_analytic`:
there exist a real-analytic coercive `3`-bi-smooth objective `L : ℝ → ℝ → ℝ` (`β = 4 > 3`) with a
genuine strict saddle at `0` (`∇ Φ 0 = 0`, `¬ IsSecondOrderStationary Φ 0`) such that for Lebesgue
almost every `z₀ : WithLp 2 (ℝ × ℝ)`, the `PAM` orbit `(pamStep L 4 hL hβ)^[q] z₀` has summable
step lengths and converges to a nonzero second-order stationary point `z_star ≠ 0`. -/
theorem exists_nontrivial_pam_second_order_witness :
    ∃ (L : ℝ → ℝ → ℝ) (hL : IsBiSmooth L 3) (hβ : (3 : ℝ) < 4),
      let Φ : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ L z.ofLp.1 z.ofLp.2
      AnalyticOnNhd ℝ Φ Set.univ ∧
        Tendsto Φ (Bornology.cobounded (WithLp 2 (ℝ × ℝ))) atTop ∧
        ∇ Φ 0 = 0 ∧ ¬ IsSecondOrderStationary Φ 0 ∧
        ∀ᵐ z₀ ∂(volume : Measure (WithLp 2 (ℝ × ℝ))),
          Summable (fun q ↦
            ‖(pamStep L 4 hL hβ)^[q + 1] z₀ - (pamStep L 4 hL hβ)^[q] z₀‖) ∧
          ∃ z_star : WithLp 2 (ℝ × ℝ), z_star ≠ 0 ∧
            Tendsto (fun q ↦ (pamStep L 4 hL hβ)^[q] z₀) atTop (𝓝 z_star) ∧
            IsSecondOrderStationary Φ z_star := by
  obtain ⟨hana, hbi, hcoerc, hnot2⟩ := saddleCos_props
  let L : ℝ → ℝ → ℝ := fun θ ξ ↦ (1 / 2) * θ ^ 2 + (1 / 2) * ξ ^ 2 + 2 * Real.cos ξ
  let Φ : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ L z.ofLp.1 z.ofLp.2
  have hβ : (3 : ℝ) < 4 := by norm_num
  have hcd2 : ContDiff ℝ 2 Φ := hana.contDiff
  have hcrit0 : ∇ Φ 0 = 0 := by
    rw [gradient_joint_eq_toLp ((hcd2.differentiable (by norm_num)).differentiableAt (x := 0))]
    have hg₁ : HasGradientAt (fun u : ℝ ↦ L u 0) 0 0 :=
      hasGradientAt_real_of_hasDerivAt ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul
        (1 / 2 : ℝ)).add_const ((1 / 2 : ℝ) * 0 ^ 2)).add_const (2 * Real.cos 0) |>.congr_deriv
        (by ring))
    have hg₂ : HasGradientAt (fun v : ℝ ↦ L 0 v) 0 0 :=
      hasGradientAt_real_of_hasDerivAt ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul
        (1 / 2 : ℝ)).const_add ((1 / 2 : ℝ) * 0 ^ 2)).add ((Real.hasDerivAt_cos 0).const_mul 2)
        |>.congr_deriv (by simp))
    change WithLp.toLp 2 (∇ (fun u : ℝ ↦ L u 0) 0, ∇ (fun v : ℝ ↦ L 0 v) 0) = 0
    rw [hg₁.gradient, hg₂.gradient]; rfl
  refine ⟨L, hbi, hβ, hana, hcoerc, hcrit0, hnot2, ?_⟩
  filter_upwards [theorem_convergence_coercive_analytic Measure.AbsolutelyContinuous.rfl
    hana hbi hβ hcoerc] with z₀ hz₀
  obtain ⟨hsumm, z_star, hlim, hsec⟩ := hz₀.1
  refine ⟨hsumm, z_star, ?_, hlim, hsec⟩
  rintro rfl; exact hnot2 hsec

end ErrataCounterexamplesAndWitnesses

/-! ### Non-smoothness of the `L¹`-regularized NCF objective (`λ₁ > 0`, `d_ξ > 0`) -/

section L1RegularizationNonSmoothness

private lemma not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
  intro h
  have h1 : HasDerivWithinAt (fun t : ℝ ↦ |t|) 1 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr
      (fun t ht ↦ abs_of_nonneg (Set.mem_Ici.mp ht)) abs_zero
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ |t|) (-1) (Set.Iic 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Iic 0)).neg.congr
      (fun t ht ↦ abs_of_nonpos (Set.mem_Iic.mp ht)) (by simp)
  have hd1 := h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hd1' := h1.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hd2 := h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
  have hd2' := h2.derivWithin (uniqueDiffWithinAt_Iic 0)
  linarith

private lemma not_differentiableAt_add_sum_l1Norm {m d_ξ : ℕ}
    {g : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) → ℝ}
    {c : ℝ} (hc : 0 < c) (e₀ : Fin m) (k₀ : Fin d_ξ)
    {ξ₀ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ))}
    (hξ₀ : ξ₀.ofLp e₀ k₀ = 0) (hg : DifferentiableAt ℝ g ξ₀) :
    ¬ DifferentiableAt ℝ
      (fun ξ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) ↦
        g ξ + c * ∑ e : Fin m, EuclideanSpace.l1Norm (ξ.ofLp e)) ξ₀ := by
  classical
  intro hdiff
  let v : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) :=
    WithLp.toLp 2 fun e ↦ if e = e₀ then EuclideanSpace.single k₀ (1 : ℝ) else 0
  let γ : ℝ → PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) := fun t ↦ ξ₀ + t • v
  have hγ0 : γ 0 = ξ₀ := by simp [γ]
  have hγ_diff : DifferentiableAt ℝ γ 0 :=
    (differentiableAt_const ξ₀).add ((differentiableAt_id).smul_const v)
  have hsub : DifferentiableAt ℝ
      (fun ξ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) ↦
        c * ∑ e : Fin m, EuclideanSpace.l1Norm (ξ.ofLp e)) ξ₀ := by
    have heq : (fun ξ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) ↦
          c * ∑ e : Fin m, EuclideanSpace.l1Norm (ξ.ofLp e)) =
        fun ξ ↦ (g ξ + c * ∑ e : Fin m, EuclideanSpace.l1Norm (ξ.ofLp e)) - g ξ := by
      ext ξ; ring
    rw [heq]; exact hdiff.sub hg
  have hsub0 : DifferentiableAt ℝ
      (fun ξ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) ↦
        c * ∑ e : Fin m, EuclideanSpace.l1Norm (ξ.ofLp e)) (γ 0) := by
    simpa only [hγ0] using hsub
  have hcomp : DifferentiableAt ℝ
      (fun t : ℝ ↦ c * ∑ e : Fin m, EuclideanSpace.l1Norm ((γ t).ofLp e)) 0 :=
    hsub0.comp 0 hγ_diff
  let C₀ : ℝ :=
    (∑ e ∈ Finset.univ.erase e₀, EuclideanSpace.l1Norm (ξ₀.ofLp e)) +
      ∑ k ∈ Finset.univ.erase k₀, |ξ₀.ofLp e₀ k|
  have hγ_coord : ∀ t e k, ((γ t).ofLp e).ofLp k =
      (ξ₀.ofLp e).ofLp k + t * (if e = e₀ then if k = k₀ then 1 else 0 else 0) := by
    intro t e k
    dsimp only [γ, v]
    rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases he : e = e₀
    · subst he
      simp [EuclideanSpace.single, PiLp.single_apply]
    · simp [he]
  have hsum_eq : ∀ t : ℝ, ∑ e : Fin m, EuclideanSpace.l1Norm ((γ t).ofLp e) = C₀ + |t| := by
    intro t
    have he0 : EuclideanSpace.l1Norm ((γ t).ofLp e₀) =
        (∑ k ∈ Finset.univ.erase k₀, |ξ₀.ofLp e₀ k|) + |t| := by
      rw [EuclideanSpace.l1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      have h0 : ((γ t).ofLp e₀).ofLp k₀ = t := by
        rw [hγ_coord]
        simp [hξ₀]
      have hrest : ∑ k ∈ Finset.univ.erase k₀, |((γ t).ofLp e₀).ofLp k| =
          ∑ k ∈ Finset.univ.erase k₀, |ξ₀.ofLp e₀ k| := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
        rw [hγ_coord]
        change |(ξ₀.ofLp e₀) k + t * (if e₀ = e₀ then if k = k₀ then 1 else 0 else 0)| =
          |(ξ₀.ofLp e₀) k|
        simp [hne]
      change |((γ t).ofLp e₀).ofLp k₀| +
          ∑ k ∈ Finset.univ.erase k₀, |((γ t).ofLp e₀).ofLp k| = _
      rw [h0, hrest]; ring
    have hother : ∑ e ∈ Finset.univ.erase e₀, EuclideanSpace.l1Norm ((γ t).ofLp e) =
        ∑ e ∈ Finset.univ.erase e₀, EuclideanSpace.l1Norm (ξ₀.ofLp e) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
      have hcoord : (γ t).ofLp e = ξ₀.ofLp e := by
        ext k
        change ((γ t).ofLp e).ofLp k = (ξ₀.ofLp e).ofLp k
        rw [hγ_coord]; simp [hne]
      rw [hcoord]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), he0, hother]
    dsimp only [C₀]; ring
  have habs_eq : (fun t : ℝ ↦ |t|) =
      fun t ↦ c⁻¹ * (c * ∑ e : Fin m, EuclideanSpace.l1Norm ((γ t).ofLp e)) - C₀ := by
    ext t; rw [hsum_eq t]; field_simp [hc.ne']; ring
  exact not_differentiableAt_abs_zero (by rw [habs_eq]; exact (hcomp.const_mul c⁻¹).sub_const C₀)

private lemma differentiableAt_mse_sum {m S p N d d_ξ d_θ : ℕ}
    {lam2 : ℝ} {t_grid : Fin N → ℝ}
    {x_hat : (Fin m → EuclideanSpace ℝ (Fin d_ξ)) →
      Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d)}
    {y_ref : Fin m → Fin S → Fin N → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin d_θ)}
    {ξ₀ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ))}
    (hhat : ∀ e i j n, DifferentiableAt ℝ
      (fun ξ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) ↦
        x_hat ξ.ofLp e i j (t_grid n)) ξ₀) :
    DifferentiableAt ℝ
      (fun ξ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) ↦
        ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
          (((N : ℝ) * d)⁻¹ *
            ∑ n : Fin N, ‖x_hat ξ.ofLp e i j (t_grid n) - y_ref e i n‖ ^ 2 +
            (lam2 / d_θ) * ‖θ‖ ^ 2)) ξ₀ := by
  have hterm : ∀ e i j, DifferentiableAt ℝ
      (fun ξ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) ↦
        ((N : ℝ) * d)⁻¹ *
          ∑ n : Fin N, ‖x_hat ξ.ofLp e i j (t_grid n) - y_ref e i n‖ ^ 2 +
          (lam2 / d_θ) * ‖θ‖ ^ 2) ξ₀ := fun e i j ↦ by
    refine (DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun n _ ↦ ?_) _).add
      (differentiableAt_const _)
    have hnorm : (fun ξ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) ↦
        ‖x_hat ξ.ofLp e i j (t_grid n) - y_ref e i n‖ ^ 2) =
        fun ξ ↦ ∑ k : Fin d,
          ((EuclideanSpace.proj (𝕜 := ℝ) k) (x_hat ξ.ofLp e i j (t_grid n)) -
            y_ref e i n k) ^ 2 := by
      ext ξ; rw [EuclideanSpace.real_norm_sq_eq]; rfl
    rw [hnorm]
    refine DifferentiableAt.fun_sum fun k _ ↦
      DifferentiableAt.fun_pow (((EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp ξ₀
        (hhat e i j n)).sub_const _) 2
  exact DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun e _ ↦
    DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hterm e i j) _

private lemma metaLoss_eq_mse_add_l1 {m S p N d d_ξ d_θ : ℕ}
    (hm : 0 < m) (hS : 0 < S) (hp : 0 < p) (lam1 lam2 : ℝ) (t_grid : Fin N → ℝ)
    (x_hat : Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d))
    (x_true : Fin m → Fin S → ℝ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ)) :
    metaLoss m S p N d d_ξ d_θ lam1 lam2 t_grid x_hat x_true ξ θ =
      ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
        (((N : ℝ) * d)⁻¹ *
          ∑ n : Fin N, ‖x_hat e i j (t_grid n) - x_true e i (t_grid n)‖ ^ 2 +
          (lam2 / d_θ) * ‖θ‖ ^ 2) +
        (lam1 / ((m : ℝ) * d_ξ)) * ∑ e : Fin m, EuclideanSpace.l1Norm (ξ e) := by
  simp only [metaLoss_apply, innerLoss_apply]
  have hsum : ∀ e : Fin m, ∑ _i : Fin S, ∑ _j : Fin p,
      ((lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e)) =
      (S : ℝ) * p * ((lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e)) := fun e ↦ by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
        (((N : ℝ) * d)⁻¹ * ∑ n : Fin N, ‖x_hat e i j (t_grid n) - x_true e i (t_grid n)‖ ^ 2 +
          (lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e) + (lam2 / d_θ) * ‖θ‖ ^ 2)
      = ((m : ℝ) * S * p)⁻¹ *
          ((∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
            (((N : ℝ) * d)⁻¹ *
              ∑ n : Fin N, ‖x_hat e i j (t_grid n) - x_true e i (t_grid n)‖ ^ 2 +
              (lam2 / d_θ) * ‖θ‖ ^ 2)) +
            ∑ e : Fin m, ∑ _i : Fin S, ∑ _j : Fin p,
              ((lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e))) := by
          congr 1
          simp only [Finset.sum_add_distrib]
          ring
    _ = ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
          (((N : ℝ) * d)⁻¹ *
            ∑ n : Fin N, ‖x_hat e i j (t_grid n) - x_true e i (t_grid n)‖ ^ 2 +
            (lam2 / d_θ) * ‖θ‖ ^ 2) +
          (lam1 / ((m : ℝ) * d_ξ)) * ∑ e : Fin m, EuclideanSpace.l1Norm (ξ e) := by
          simp_rw [hsum, ← Finset.mul_sum]
          rw [mul_add, ← mul_assoc, ← mul_assoc]
          congr 1
          have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          have hS' : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
          have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
          by_cases hd : (d_ξ : ℝ) = 0
          · simp [hd]
          · field_simp [hm', hS', hp', hd]

private lemma metaLossOnDataset_eq_mse_add_l1 {m S N d : ℕ} (D : TrajectoryDataset m S N d)
    {p d_ξ d_θ : ℕ} (hm : 0 < m) (hS : 0 < S) (hp : 0 < p) (lam1 lam2 : ℝ)
    (x_hat : Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ)) :
    metaLossOnDataset D p d_ξ d_θ lam1 lam2 x_hat ξ θ =
      ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
        (((N : ℝ) * d)⁻¹ *
          ∑ n : Fin N, ‖x_hat e i j (D.timeGrid n) - D.trajectories e i n‖ ^ 2 +
          (lam2 / d_θ) * ‖θ‖ ^ 2) +
        (lam1 / ((m : ℝ) * d_ξ)) * ∑ e : Fin m, EuclideanSpace.l1Norm (ξ e) := by
  simp only [metaLossOnDataset_apply]
  have hsum : ∀ e : Fin m, ∑ _i : Fin S, ∑ _j : Fin p,
      ((lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e)) =
      (S : ℝ) * p * ((lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e)) := fun e ↦ by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
        (((N : ℝ) * d)⁻¹ * ∑ n : Fin N, ‖x_hat e i j (D.timeGrid n) - D.trajectories e i n‖ ^ 2 +
          (lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e) + (lam2 / d_θ) * ‖θ‖ ^ 2)
      = ((m : ℝ) * S * p)⁻¹ *
          ((∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
            (((N : ℝ) * d)⁻¹ *
              ∑ n : Fin N, ‖x_hat e i j (D.timeGrid n) - D.trajectories e i n‖ ^ 2 +
              (lam2 / d_θ) * ‖θ‖ ^ 2)) +
            ∑ e : Fin m, ∑ _i : Fin S, ∑ _j : Fin p,
              ((lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e))) := by
          congr 1; simp only [Finset.sum_add_distrib]; ring
    _ = ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
          (((N : ℝ) * d)⁻¹ *
            ∑ n : Fin N, ‖x_hat e i j (D.timeGrid n) - D.trajectories e i n‖ ^ 2 +
            (lam2 / d_θ) * ‖θ‖ ^ 2) +
          (lam1 / ((m : ℝ) * d_ξ)) * ∑ e : Fin m, EuclideanSpace.l1Norm (ξ e) := by
          simp_rw [hsum, ← Finset.mul_sum]
          rw [mul_add, ← mul_assoc, ← mul_assoc]
          congr 1
          have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          have hS' : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
          have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
          by_cases hd : (d_ξ : ℝ) = 0
          · simp [hd]
          · field_simp [hm', hS', hp', hd]

/-- Non-differentiability of `L¹`-regularized `metaLoss` at any context vector `ξ₀` with a zero
coordinate (in particular `ξ₀ = 0`), even when candidate trajectories `x_hat` depend differentiably
on `ξ`, whenever `m, S, p, d_ξ > 0` and `lam1 > 0`. -/
theorem not_differentiableAt_metaLoss_of_differentiableAt {m S p N d d_ξ d_θ : ℕ}
    (hm : 0 < m) (hS : 0 < S) (hp : 0 < p) (hdξ : 0 < d_ξ)
    {lam1 : ℝ} (hlam1 : 0 < lam1) (lam2 : ℝ) (t_grid : Fin N → ℝ)
    (x_hat : (Fin m → EuclideanSpace ℝ (Fin d_ξ)) →
      Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d))
    (x_true : Fin m → Fin S → ℝ → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d_θ)) (e₀ : Fin m) (k₀ : Fin d_ξ)
    {ξ₀ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ))}
    (hξ₀ : ξ₀.ofLp e₀ k₀ = 0)
    (hhat : ∀ e i j n, DifferentiableAt ℝ
      (fun ξ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) ↦
        x_hat ξ.ofLp e i j (t_grid n)) ξ₀) :
    ¬ DifferentiableAt ℝ
      (fun ξ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) ↦
        metaLoss m S p N d d_ξ d_θ lam1 lam2 t_grid (x_hat ξ.ofLp) x_true ξ.ofLp θ) ξ₀ := by
  have heq : (fun ξ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) ↦
        metaLoss m S p N d d_ξ d_θ lam1 lam2 t_grid (x_hat ξ.ofLp) x_true ξ.ofLp θ) =
      fun ξ ↦ ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
        (((N : ℝ) * d)⁻¹ *
          ∑ n : Fin N, ‖x_hat ξ.ofLp e i j (t_grid n) - x_true e i (t_grid n)‖ ^ 2 +
          (lam2 / d_θ) * ‖θ‖ ^ 2) +
        (lam1 / ((m : ℝ) * d_ξ)) * ∑ e : Fin m, EuclideanSpace.l1Norm (ξ.ofLp e) :=
    funext fun ξ ↦ metaLoss_eq_mse_add_l1 hm hS hp lam1 lam2 t_grid (x_hat ξ.ofLp) x_true ξ.ofLp θ
  rw [heq]
  have hc : 0 < lam1 / ((m : ℝ) * d_ξ) := by positivity
  exact not_differentiableAt_add_sum_l1Norm hc e₀ k₀ hξ₀ (differentiableAt_mse_sum hhat)

/-- Non-differentiability of `L¹`-regularized `metaLossOnDataset` at any context vector `ξ₀` with a
zero coordinate (in particular `ξ₀ = 0`), even when candidate trajectories `x_hat` depend
differentiably on `ξ`, whenever `m, S, p, d_ξ > 0` and `lam1 > 0`. -/
theorem not_differentiableAt_metaLossOnDataset_of_differentiableAt {m S p N d d_ξ d_θ : ℕ}
    (D : TrajectoryDataset m S N d) (hm : 0 < m) (hS : 0 < S) (hp : 0 < p) (hdξ : 0 < d_ξ)
    {lam1 : ℝ} (hlam1 : 0 < lam1) (lam2 : ℝ)
    (x_hat : (Fin m → EuclideanSpace ℝ (Fin d_ξ)) →
      Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d_θ)) (e₀ : Fin m) (k₀ : Fin d_ξ)
    {ξ₀ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ))}
    (hξ₀ : ξ₀.ofLp e₀ k₀ = 0)
    (hhat : ∀ e i j n, DifferentiableAt ℝ
      (fun ξ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) ↦
        x_hat ξ.ofLp e i j (D.timeGrid n)) ξ₀) :
    ¬ DifferentiableAt ℝ
      (fun ξ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) ↦
        metaLossOnDataset D p d_ξ d_θ lam1 lam2 (x_hat ξ.ofLp) ξ.ofLp θ) ξ₀ := by
  have heq : (fun ξ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ)) ↦
        metaLossOnDataset D p d_ξ d_θ lam1 lam2 (x_hat ξ.ofLp) ξ.ofLp θ) =
      fun ξ ↦ ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
        (((N : ℝ) * d)⁻¹ *
          ∑ n : Fin N, ‖x_hat ξ.ofLp e i j (D.timeGrid n) - D.trajectories e i n‖ ^ 2 +
          (lam2 / d_θ) * ‖θ‖ ^ 2) +
        (lam1 / ((m : ℝ) * d_ξ)) * ∑ e : Fin m, EuclideanSpace.l1Norm (ξ.ofLp e) :=
    funext fun ξ ↦ metaLossOnDataset_eq_mse_add_l1 D hm hS hp lam1 lam2 (x_hat ξ.ofLp) ξ.ofLp θ
  rw [heq]
  have hc : 0 < lam1 / ((m : ℝ) * d_ξ) := by positivity
  exact not_differentiableAt_add_sum_l1Norm hc e₀ k₀ hξ₀ (differentiableAt_mse_sum hhat)

/-- Whenever `0 < m, S, p, d_ξ` and `0 < lam1`, the `L¹`-regularized NCF objective `metaLoss`
fails differentiability in `ξ` at `ξ = 0`, fails `IsBiSmooth` for every `L_lip`, and fails
`ContDiff ℝ 2` on the joint parameter-context space. -/
theorem not_isBiSmooth_and_not_contDiff_metaLoss {m S p N d d_ξ d_θ : ℕ}
    (hm : 0 < m) (hS : 0 < S) (hp : 0 < p) (hdξ : 0 < d_ξ)
    {lam1 : ℝ} (hlam1 : 0 < lam1) (lam2 L_lip : ℝ) (t_grid : Fin N → ℝ)
    (x_hat : Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d))
    (x_true : Fin m → Fin S → ℝ → EuclideanSpace ℝ (Fin d)) :
    let Zξ := PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ))
    let L : EuclideanSpace ℝ (Fin d_θ) → Zξ → ℝ := fun θ ξ ↦
      metaLoss m S p N d d_ξ d_θ lam1 lam2 t_grid x_hat x_true ξ.ofLp θ
    (∀ θ₀ : EuclideanSpace ℝ (Fin d_θ), ¬ DifferentiableAt ℝ (fun ξ ↦ L θ₀ ξ) 0) ∧
      ¬ IsBiSmooth L L_lip ∧
      ¬ ContDiff ℝ 2
        (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d_θ) × Zξ) ↦ L z.ofLp.1 z.ofLp.2) := by
  let Zξ := PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ))
  let L : EuclideanSpace ℝ (Fin d_θ) → Zξ → ℝ := fun θ ξ ↦
    metaLoss m S p N d d_ξ d_θ lam1 lam2 t_grid x_hat x_true ξ.ofLp θ
  have hnd : ∀ θ₀ : EuclideanSpace ℝ (Fin d_θ), ¬ DifferentiableAt ℝ (fun ξ ↦ L θ₀ ξ) 0 :=
    fun θ₀ ↦ not_differentiableAt_metaLoss_of_differentiableAt hm hS hp hdξ hlam1 lam2 t_grid
      (fun _ ↦ x_hat) x_true θ₀ ⟨0, hm⟩ ⟨0, hdξ⟩ (by simp) fun _ _ _ _ ↦ differentiableAt_const _
  refine ⟨hnd, fun hbi ↦ hnd 0 (((isBiSmooth_iff.mp hbi).2.2 0).1 0), fun hcd ↦ hnd 0 ?_⟩
  let ι : Zξ → WithLp 2 (EuclideanSpace ℝ (Fin d_θ) × Zξ) := fun ξ ↦ WithLp.toLp 2 (0, ξ)
  let eProd := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d_θ)) Zξ).symm
  have hι : DifferentiableAt ℝ ι 0 :=
    eProd.toContinuousLinearMap.differentiableAt.comp 0
      ((differentiableAt_const _).prodMk differentiableAt_id)
  exact ((hcd.differentiable (by norm_num)).differentiableAt.comp 0 hι)

/-- Whenever `0 < m, S, p, d_ξ` and `0 < lam1`, the `L¹`-regularized dataset objective
`metaLossOnDataset` fails differentiability in `ξ` at `ξ = 0`, fails `IsBiSmooth` for every
`L_lip`, and fails `ContDiff ℝ 2` on the joint parameter-context space. -/
theorem not_isBiSmooth_and_not_contDiff_metaLossOnDataset {m S p N d d_ξ d_θ : ℕ}
    (D : TrajectoryDataset m S N d) (hm : 0 < m) (hS : 0 < S) (hp : 0 < p) (hdξ : 0 < d_ξ)
    {lam1 : ℝ} (hlam1 : 0 < lam1) (lam2 L_lip : ℝ)
    (x_hat : Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d)) :
    let Zξ := PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ))
    let L : EuclideanSpace ℝ (Fin d_θ) → Zξ → ℝ := fun θ ξ ↦
      metaLossOnDataset D p d_ξ d_θ lam1 lam2 x_hat ξ.ofLp θ
    (∀ θ₀ : EuclideanSpace ℝ (Fin d_θ), ¬ DifferentiableAt ℝ (fun ξ ↦ L θ₀ ξ) 0) ∧
      ¬ IsBiSmooth L L_lip ∧
      ¬ ContDiff ℝ 2
        (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d_θ) × Zξ) ↦ L z.ofLp.1 z.ofLp.2) := by
  let Zξ := PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d_ξ))
  let L : EuclideanSpace ℝ (Fin d_θ) → Zξ → ℝ := fun θ ξ ↦
    metaLossOnDataset D p d_ξ d_θ lam1 lam2 x_hat ξ.ofLp θ
  have hnd : ∀ θ₀ : EuclideanSpace ℝ (Fin d_θ), ¬ DifferentiableAt ℝ (fun ξ ↦ L θ₀ ξ) 0 :=
    fun θ₀ ↦ not_differentiableAt_metaLossOnDataset_of_differentiableAt D hm hS hp hdξ hlam1 lam2
      (fun _ ↦ x_hat) θ₀ ⟨0, hm⟩ ⟨0, hdξ⟩ (by simp) fun _ _ _ _ ↦ differentiableAt_const _
  refine ⟨hnd, fun hbi ↦ hnd 0 (((isBiSmooth_iff.mp hbi).2.2 0).1 0), fun hcd ↦ hnd 0 ?_⟩
  let ι : Zξ → WithLp 2 (EuclideanSpace ℝ (Fin d_θ) × Zξ) := fun ξ ↦ WithLp.toLp 2 (0, ξ)
  let eProd := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d_θ)) Zξ).symm
  have hι : DifferentiableAt ℝ ι 0 :=
    eProd.toContinuousLinearMap.differentiableAt.comp 0
      ((differentiableAt_const _).prodMk differentiableAt_id)
  exact ((hcd.differentiable (by norm_num)).differentiableAt.comp 0 hι)

end L1RegularizationNonSmoothness

end Papers.arxiv_2405_02154
end
