module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Ghosh, Włodzimierz Zwonek,
   "Holomorphic retracts in the Lie ball and the tetrablock", arXiv:2406.18396 (v1),
   https://arxiv.org/abs/2406.18396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18396.IndicatrixUniqueness
public import Papers.arxiv_2406_18396.TetrablockBasic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Kobayashi–Royden Indicatrix at the Origin and Linear Retracts in $I_{\mathbb{E}}(0)$

This module formalizes Subsection 4.3 (*"Linear retracts in $I_{\mathbb{E}}(0)$"*) of Gargi Ghosh
and Włodzimierz Zwonek, *"Holomorphic retracts in the Lie ball and the tetrablock"*
(`arXiv:2406.18396v1`), together with tautness of $\mathbb{E}$ and the Abouhajar–White–Young
formula for the infinitesimal Kobayashi–Royden metric and extremal complex geodesics of
$\mathbb{E}$ at $0$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_18396.isTautSet_tetrablock`,
  `Papers.arxiv_2406_18396.exists_isComplexGeodesic_tetrablock_zero_of_norm_eq_one`,
  `Papers.arxiv_2406_18396.kobayashiMetric_tetrablock_zero`,
  `Papers.arxiv_2406_18396.kobayashiIndicatrix_tetrablock_zero`,
  `Papers.arxiv_2406_18396.tetrablockClosedIndicatrix`,
  `Papers.arxiv_2406_18396.closure_kobayashiIndicatrix_tetrablock_zero`.
* `Papers.arxiv_2406_18396.tetrablock_estimate_one`,
  `Papers.arxiv_2406_18396.tetrablock_estimate_two`.
* `Papers.arxiv_2406_18396.tetrablockPlaneSubspace`,
  `Papers.arxiv_2406_18396.tetrablockSlopeSubspace`,
  `Papers.arxiv_2406_18396.tetrablockPlaneRetraction`,
  `Papers.arxiv_2406_18396.tetrablockSlopeRetraction`,
  `Papers.arxiv_2406_18396.tetrablock_closedIndicatrix_linearRetract_subspace`,
  `Papers.arxiv_2406_18396.tetrablock_indicatrix_linearRetract_up_to_linearAut`,
  `Papers.arxiv_2406_18396.eq_tetrablockSlopeRetraction_of_lt_one`.

## Source correspondence

* `main.tex`: Subsection 4.3 (`lines 739–819`), including
  Lemma 4.3 (`\label{Lemma estimate}`, lines 751–756), Lemma 4.4 (`\label{linret}`,
  lines 775–777), and Remark 4.5 (lines 808–819), plus line 827.

## Formalization Notes

None in this module.
-/

public section

open Filter Function Metric Set Topology
open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2406_18396

/-! ### 1. Connectedness and Tautness of the Tetrablock -/

section Tautness

private lemma fin3_eq' {x y : Fin 3 → ℂ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i; fin_cases i <;> assumption

/-- `tetrablockLeftInv₁ ω` is holomorphic on `ball (0 : Fin 3 → ℂ) 1` whenever `‖ω‖ ≤ 1`. -/
theorem differentiableOn_tetrablockLeftInv₁_ball {ω : ℂ} (hω : ‖ω‖ ≤ 1) :
    DifferentiableOn ℂ (tetrablockLeftInv₁ ω) (ball (0 : Fin 3 → ℂ) 1) := fun x hx ↦ by
  have hd0 : DifferentiableAt ℂ (fun y : Fin 3 → ℂ ↦ y 0 - ω * y 2) x :=
    (differentiableAt_apply 0 x).sub ((differentiableAt_const ω).mul (differentiableAt_apply 2 x))
  have hd1 : DifferentiableAt ℂ (fun y : Fin 3 → ℂ ↦ 1 - ω * y 1) x :=
    (differentiableAt_const 1).sub ((differentiableAt_const ω).mul (differentiableAt_apply 1 x))
  have hd_ne : 1 - ω * x 1 ≠ 0 := fun h0 ↦ by
    have hx1 : ‖x 1‖ < 1 := (norm_le_pi_norm x 1).trans_lt (mem_ball_zero_iff.mp hx)
    have h1 : ‖ω * x 1‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul] at h1; nlinarith [norm_nonneg ω, norm_nonneg (x 1)]
  rw [show tetrablockLeftInv₁ ω = fun y ↦ (y 0 - ω * y 2) * (1 - ω * y 1)⁻¹ by
    ext y; simp [tetrablockLeftInv₁_apply, div_eq_mul_inv]]
  exact (hd0.fun_mul (hd1.fun_inv hd_ne)).differentiableWithinAt

/-- `tetrablockLeftInv₂ ω` is holomorphic on `ball (0 : Fin 3 → ℂ) 1` whenever `‖ω‖ ≤ 1`. -/
theorem differentiableOn_tetrablockLeftInv₂_ball {ω : ℂ} (hω : ‖ω‖ ≤ 1) :
    DifferentiableOn ℂ (tetrablockLeftInv₂ ω) (ball (0 : Fin 3 → ℂ) 1) := fun x hx ↦ by
  have hd0 : DifferentiableAt ℂ (fun y : Fin 3 → ℂ ↦ y 1 - ω * y 2) x :=
    (differentiableAt_apply 1 x).sub ((differentiableAt_const ω).mul (differentiableAt_apply 2 x))
  have hd1 : DifferentiableAt ℂ (fun y : Fin 3 → ℂ ↦ 1 - ω * y 0) x :=
    (differentiableAt_const 1).sub ((differentiableAt_const ω).mul (differentiableAt_apply 0 x))
  have hd_ne : 1 - ω * x 0 ≠ 0 := fun h0 ↦ by
    have hx0 : ‖x 0‖ < 1 := (norm_le_pi_norm x 0).trans_lt (mem_ball_zero_iff.mp hx)
    have h1 : ‖ω * x 0‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul] at h1; nlinarith [norm_nonneg ω, norm_nonneg (x 0)]
  rw [show tetrablockLeftInv₂ ω = fun y ↦ (y 1 - ω * y 2) * (1 - ω * y 0)⁻¹ by
    ext y; simp [tetrablockLeftInv₂_apply, div_eq_mul_inv]]
  exact (hd0.fun_mul (hd1.fun_inv hd_ne)).differentiableWithinAt

/-- The tetrablock $\mathbb{E}$ is a taut domain (`IsTautSet tetrablock`). -/
theorem isTautSet_tetrablock : IsTautSet tetrablock := by
  intro φ hφ
  rw [or_iff_not_imp_right]
  intro hnot_div
  push Not at hnot_div
  obtain ⟨K, hKT, hKcpt, r₀, hr₀_pos, hr₀_lt, hfreq⟩ := hnot_div
  have hfreq' : ∃ᶠ m in atTop, ∃ ζ ∈ closedBall (0 : ℂ) r₀, φ m ζ ∈ K :=
    hfreq.mono fun m hm ↦ by
      obtain ⟨_, ⟨ζ, hζ, rfl⟩, hyK⟩ := Set.not_disjoint_iff.mp hm
      exact ⟨ζ, hζ, hyK⟩
  obtain ⟨α, hα, hα_hit⟩ := Filter.extraction_of_frequently_atTop hfreq'
  choose ζ_seq hζ_mem hφ_memK using hα_hit
  have hball_taut : IsTautSet (ball (0 : Fin 3 → ℂ) 1) :=
    isTautSet_of_isBounded_convex isOpen_ball (convex_ball 0 1) isBounded_ball
  have hφ_ball : ∀ n, Complex.IsHolomorphicDisc (ball (0 : Fin 3 → ℂ) 1) (φ (α n)) :=
    fun n ↦ ⟨(hφ (α n)).1, (hφ (α n)).2.mono_right tetrablock_subset_ball⟩
  rcases hball_taut (fun n ↦ φ (α n)) hφ_ball with ⟨ψ, g, hψ, hg_ball, hg_unif⟩ | hdiv
  · obtain ⟨ζ₀, hζ₀_cl, θ, hθ, hζ_tend⟩ := (isCompact_closedBall (0 : ℂ) r₀).tendsto_subseq
      (x := fun k ↦ ζ_seq (ψ k)) fun k ↦ hζ_mem (ψ k)
    have hζ₀_ball : ζ₀ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr₀_lt hζ₀_cl
    have heval₀ : Tendsto (fun j ↦ φ (α (ψ (θ j))) (ζ_seq (ψ (θ j)))) atTop (𝓝 (g ζ₀)) := by
      have hunif_r₀ := Metric.tendstoUniformlyOn_iff.mp (hg_unif r₀ hr₀_pos hr₀_lt)
      have hg_cont : ContinuousAt g ζ₀ :=
        (hg_ball.1.differentiableAt (isOpen_ball.mem_nhds hζ₀_ball)).continuousAt
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hunif_r₀ (ε / 2) (half_pos hε))
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
        ((hg_cont.tendsto.comp hζ_tend).eventually (ball_mem_nhds (g ζ₀) (half_pos hε)))
      obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (hθ.tendsto_atTop.eventually_ge_atTop N₁)
      refine ⟨max N₂ N₃, fun j hj ↦ ?_⟩
      have hd1 := hN₁ (θ j) (hN₃ j (le_trans (le_max_right _ _) hj))
        (ζ_seq (ψ (θ j))) (hζ_mem (ψ (θ j)))
      have hd2 : dist (g (ζ_seq (ψ (θ j)))) (g ζ₀) < ε / 2 :=
        hN₂ j (le_trans (le_max_left _ _) hj)
      calc dist (φ (α (ψ (θ j))) (ζ_seq (ψ (θ j)))) (g ζ₀)
          ≤ dist (φ (α (ψ (θ j))) (ζ_seq (ψ (θ j)))) (g (ζ_seq (ψ (θ j)))) +
              dist (g (ζ_seq (ψ (θ j)))) (g ζ₀) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by rw [dist_comm] at hd1; linarith
        _ = ε := add_halves ε
    have hgζ₀_tet : g ζ₀ ∈ tetrablock := hKT (hKcpt.isClosed.mem_of_tendsto heval₀
      (Eventually.of_forall fun j ↦ hφ_memK (ψ (θ j))))
    refine ⟨α ∘ ψ, g, hα.comp hψ, ⟨hg_ball.1, fun ζ hζ ↦ ?_⟩, hg_unif⟩
    rw [mem_tetrablock_iff_forall_unitCircle]
    have hgζ_ball : g ζ ∈ ball (0 : Fin 3 → ℂ) 1 := hg_ball.2 hζ
    have hgζ_1 : ‖g ζ 1‖ < 1 := (norm_le_pi_norm (g ζ) 1).trans_lt (mem_ball_zero_iff.mp hgζ_ball)
    refine ⟨hgζ_1, fun ω hω ↦ ?_⟩
    let h : ℂ → ℂ := tetrablockLeftInv₁ ω ∘ g
    have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
      (differentiableOn_tetrablockLeftInv₁_ball hω.le).comp hg_ball.1 hg_ball.2
    have hh_le : ∀ ξ ∈ ball (0 : ℂ) 1, ‖h ξ‖ ≤ 1 := fun ξ hξ ↦ by
      have hξ_lt : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
      let r_ξ : ℝ := (1 + ‖ξ‖) / 2
      have hr_pos : 0 < r_ξ := by dsimp [r_ξ]; linarith [norm_nonneg ξ]
      have hr_lt : r_ξ < 1 := by dsimp [r_ξ]; linarith
      have hpt : Tendsto (fun k ↦ φ (α (ψ k)) ξ) atTop (𝓝 (g ξ)) :=
        (hg_unif r_ξ hr_pos hr_lt).tendsto_at
          (mem_closedBall_zero_iff.mpr (by dsimp [r_ξ]; linarith))
      have hcont : ContinuousAt (fun x : Fin 3 → ℂ ↦ ‖tetrablockLeftInv₁ ω x‖) (g ξ) :=
        ((differentiableOn_tetrablockLeftInv₁_ball hω.le).differentiableAt
          (isOpen_ball.mem_nhds (hg_ball.2 hξ))).continuousAt.norm
      exact le_of_tendsto (hcont.tendsto.comp hpt) (Eventually.of_forall fun k ↦
        ((mem_tetrablock_iff_forall_unitCircle.mp ((hφ (α (ψ k))).2 hξ)).2 ω hω).le)
    have hh_ζ₀ : ‖h ζ₀‖ < 1 :=
      (mem_tetrablock_iff_forall_unitCircle.mp hgζ₀_tet).2 ω hω
    rcases lt_or_eq_of_le (hh_le ζ hζ) with hlt | heq
    · exact hlt
    · exfalso
      have hmax : IsMaxOn (norm ∘ h) (ball (0 : ℂ) 1) ζ := fun ξ hξ ↦ by
        change ‖h ξ‖ ≤ ‖h ζ‖
        rw [heq]
        exact hh_le ξ hξ
      have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
        (convex_ball 0 1).isPreconnected isOpen_ball hh_diff hζ hmax hζ₀_ball
      change ‖h ζ₀‖ = ‖h ζ‖ at hconst
      linarith
  · exfalso
    obtain ⟨n, hn⟩ := (hdiv K (hKT.trans tetrablock_subset_ball) hKcpt r₀ hr₀_pos hr₀_lt).exists
    exact Set.disjoint_left.mp hn ⟨ζ_seq n, hζ_mem n, rfl⟩ (hφ_memK n)

end Tautness

/-! ### 2. Extremal Geodesics Through $0$ and the Kobayashi–Royden Indicatrix $I_{\mathbb{E}}(0)$ -/

section KobayashiIndicatrixZero

/-- Normalized Abouhajar–White–Young rational extremal disc at the origin for parameters
$r_1, r_2 \ge 0$, $r_1 + r_2 = 1$, and $\|\beta\| \le 1$. -/
noncomputable def awyBaseGeodesic (β : ℂ) (r₁ r₂ : ℝ) (ζ : ℂ) : Fin 3 → ℂ :=
  let d : ℂ := 1 - β * (r₂ : ℂ) * ζ
  ![β * (r₁ : ℂ) * ζ / d, (r₁ : ℂ) * ζ / d, (-(r₂ : ℂ) * ζ + β * ζ ^ 2) / d]

/-- Definitional unfolding of `awyBaseGeodesic`. -/
lemma awyBaseGeodesic_def (β : ℂ) (r₁ r₂ : ℝ) (ζ : ℂ) :
    awyBaseGeodesic β r₁ r₂ ζ =
      let d : ℂ := 1 - β * (r₂ : ℂ) * ζ
      ![β * (r₁ : ℂ) * ζ / d, (r₁ : ℂ) * ζ / d, (-(r₂ : ℂ) * ζ + β * ζ ^ 2) / d] := by rfl

private lemma awy_denom_ne_zero {β ζ : ℂ} {r₂ : ℝ} (hβ : ‖β‖ ≤ 1) (hr₂_nn : 0 ≤ r₂)
    (hr₂_le : r₂ ≤ 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    1 - β * (r₂ : ℂ) * ζ ≠ 0 := fun h0 ↦ by
  have h1 : ‖β * (r₂ : ℂ) * ζ‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂_nn] at h1
  have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have hprod_le : ‖β‖ * r₂ ≤ 1 := (mul_le_of_le_one_left hr₂_nn hβ).trans hr₂_le
  nlinarith [norm_nonneg β, norm_nonneg ζ]

private lemma norm_sq_blashke_diff {A w : ℂ} :
    ‖1 - conj A * w‖ ^ 2 - ‖A - w‖ ^ 2 = (1 - ‖A‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

/-- Normalized Abouhajar–White–Young rational extremal disc specification for $r_1, r_2 \ge 0$,
$r_1 + r_2 = 1$, and $\|\beta\| \le 1$. -/
theorem awyBaseGeodesic_spec {β : ℂ} {r₁ r₂ : ℝ} (hβ : ‖β‖ ≤ 1)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hsum : r₁ + r₂ = 1) :
    Complex.IsHolomorphicDisc tetrablock (awyBaseGeodesic β r₁ r₂) ∧
      IsNormalizedLeftInverse tetrablock (awyBaseGeodesic β r₁ r₂) (tetrablockLeftInv₂ 1) ∧
      awyBaseGeodesic β r₁ r₂ 0 = 0 ∧
      deriv (awyBaseGeodesic β r₁ r₂) 0 = ![β * (r₁ : ℂ), (r₁ : ℂ), -(r₂ : ℂ)] := by
  have hr₂_le : r₂ ≤ 1 := by linarith
  have hden_diff : Differentiable ℂ (fun ζ : ℂ ↦ 1 - β * (r₂ : ℂ) * ζ) :=
    (differentiable_const 1).sub ((differentiable_const (β * (r₂ : ℂ))).mul differentiable_id)
  have hg_at : ∀ ζ ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (awyBaseGeodesic β r₁ r₂) ζ :=
    fun ζ hζ ↦ by
      have hd_ne := awy_denom_ne_zero hβ hr₂ hr₂_le hζ
      rw [differentiableAt_pi]
      intro i; fin_cases i
      · exact (((differentiableAt_const (β * (r₁ : ℂ))).mul differentiableAt_id).div
          (hden_diff.differentiableAt) hd_ne)
      · exact (((differentiableAt_const (r₁ : ℂ)).mul differentiableAt_id).div
          (hden_diff.differentiableAt) hd_ne)
      · exact ((((differentiableAt_const (-(r₂ : ℂ))).mul differentiableAt_id).add
          ((differentiableAt_const β).mul (differentiableAt_id.pow 2))).div
          (hden_diff.differentiableAt) hd_ne)
  have hg_diff : DifferentiableOn ℂ (awyBaseGeodesic β r₁ r₂) (ball (0 : ℂ) 1) :=
    fun ζ hζ ↦ (hg_at ζ hζ).differentiableWithinAt
  have hg_maps : MapsTo (awyBaseGeodesic β r₁ r₂) (ball (0 : ℂ) 1) tetrablock := fun ζ hζ ↦ by
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hd_ne := awy_denom_ne_zero hβ hr₂ hr₂_le hζ
    have hd_ge : 1 - r₂ * ‖ζ‖ ≤ ‖1 - β * (r₂ : ℂ) * ζ‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (β * (r₂ : ℂ) * ζ)
      rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂] at htri
      have hle : ‖β‖ * r₂ * ‖ζ‖ ≤ r₂ * ‖ζ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr₂ hβ) (norm_nonneg ζ)
      linarith
    rw [mem_tetrablock_iff_forall_unitCircle]
    refine ⟨?_, fun ω hω ↦ ?_⟩
    · simp only [awyBaseGeodesic, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁,
        div_lt_one (norm_pos_iff.mpr hd_ne)]
      have hlt : r₁ * ‖ζ‖ < 1 - r₂ * ‖ζ‖ := by
        have h1 : (r₁ + r₂) * ‖ζ‖ < 1 := by rwa [hsum, one_mul]
        linarith
      exact hlt.trans_le hd_ge
    · simp only [awyBaseGeodesic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hden_b : ∀ b : ℂ, ‖b‖ ≤ 1 → 1 - (b * (r₂ : ℂ) + ω * (r₁ : ℂ)) * ζ ≠ 0 :=
        fun b hb h0 ↦ by
          have h1 : ‖(b * (r₂ : ℂ) + ω * (r₁ : ℂ)) * ζ‖ = 1 := by
            rw [← sub_eq_zero.mp h0, norm_one]
          have hsum_b : ‖b * (r₂ : ℂ) + ω * (r₁ : ℂ)‖ ≤ 1 := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂,
              Complex.norm_real, Real.norm_of_nonneg hr₁, hω, one_mul]
            nlinarith
          rw [norm_mul] at h1
          nlinarith [norm_nonneg ζ]
      have hden2_ne : 1 - (β * (r₂ : ℂ) + ω * (r₁ : ℂ)) * ζ ≠ 0 := hden_b β hβ
      let H : ℂ → ℂ := fun b ↦
        (b * ((r₁ : ℂ) - ω * ζ) + ω * (r₂ : ℂ)) / (1 - (b * (r₂ : ℂ) + ω * (r₁ : ℂ)) * ζ)
      have hquot_eq : (β * (r₁ : ℂ) * ζ / (1 - β * (r₂ : ℂ) * ζ) -
            ω * ((-(r₂ : ℂ) * ζ + β * ζ ^ 2) / (1 - β * (r₂ : ℂ) * ζ))) /
          (1 - ω * ((r₁ : ℂ) * ζ / (1 - β * (r₂ : ℂ) * ζ))) = ζ * H β := by
        have hden_eq : 1 - ω * ((r₁ : ℂ) * ζ / (1 - β * (r₂ : ℂ) * ζ)) =
            (1 - (β * (r₂ : ℂ) + ω * (r₁ : ℂ)) * ζ) / (1 - β * (r₂ : ℂ) * ζ) := by
          rw [mul_div_assoc', one_sub_div hd_ne]; congr 1; ring
        have hnum_eq : β * (r₁ : ℂ) * ζ / (1 - β * (r₂ : ℂ) * ζ) -
            ω * ((-(r₂ : ℂ) * ζ + β * ζ ^ 2) / (1 - β * (r₂ : ℂ) * ζ)) =
            (ζ * (β * ((r₁ : ℂ) - ω * ζ) + ω * (r₂ : ℂ))) / (1 - β * (r₂ : ℂ) * ζ) := by
          rw [mul_div_assoc', ← sub_div]; congr 1; ring
        rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hd_ne, mul_div_assoc]
      rw [hquot_eq, norm_mul]
      have hH_cl : DifferentiableOn ℂ H (closedBall (0 : ℂ) 1) :=
        DifferentiableOn.div
          (((differentiable_id.mul_const ((r₁ : ℂ) - ω * ζ)).add_const
            (ω * (r₂ : ℂ))).differentiableOn)
          (((differentiable_const 1).sub (((differentiable_id.mul_const (r₂ : ℂ)).add_const
            (ω * (r₁ : ℂ))).mul_const ζ)).differentiableOn)
          fun b hb ↦ hden_b b (mem_closedBall_zero_iff.mp hb)
      have hH_dc : DiffContOnCl ℂ H (ball (0 : ℂ) 1) :=
        ⟨hH_cl.mono ball_subset_closedBall,
          hH_cl.continuousOn.mono closure_ball_subset_closedBall⟩
      have hH_front : ∀ b ∈ frontier (ball (0 : ℂ) 1), ‖H b‖ ≤ 1 := fun b hb ↦ by
        rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hb
        have hb_conj : b * conj b = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hb, one_pow, Complex.ofReal_one]
        have hω_conj : ω * conj ω = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
        let A : ℂ := b * (r₁ : ℂ) + ω * (r₂ : ℂ)
        let w : ℂ := ω * b * ζ
        have hA_le : ‖A‖ ≤ 1 := by
          dsimp [A]; refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, hb, hω, one_mul, one_mul, Complex.norm_real,
            Real.norm_of_nonneg hr₁, Complex.norm_real, Real.norm_of_nonneg hr₂, hsum]
        have hw_lt : ‖w‖ < 1 := by
          dsimp [w]; rw [norm_mul, norm_mul, hω, hb, one_mul, one_mul]; exact hζ_lt
        have hnum_eq : b * ((r₁ : ℂ) - ω * ζ) + ω * (r₂ : ℂ) = A - w := by dsimp [A, w]; ring
        have hden_eq : 1 - (b * (r₂ : ℂ) + ω * (r₁ : ℂ)) * ζ = 1 - conj A * w := by
          calc 1 - (b * (r₂ : ℂ) + ω * (r₁ : ℂ)) * ζ
              = 1 - ((b * conj b) * (r₁ : ℂ) * ω * ζ + (ω * conj ω) * (r₂ : ℂ) * b * ζ) := by
                rw [hb_conj, hω_conj]; ring
            _ = 1 - conj A * w := by
                dsimp [A, w]; simp only [map_add, map_mul, Complex.conj_ofReal]; ring
        have hden_pos : 0 < ‖1 - conj A * w‖ := by
          rw [← hden_eq]; exact norm_pos_iff.mpr (hden_b b hb.le)
        dsimp [H]; rw [hnum_eq, hden_eq, norm_div, div_le_one hden_pos]
        have hid := norm_sq_blashke_diff (A := A) (w := w)
        nlinarith [mul_nonneg (by nlinarith [norm_nonneg A] : 0 ≤ 1 - ‖A‖ ^ 2)
          (by nlinarith [norm_nonneg w] : 0 ≤ 1 - ‖w‖ ^ 2), norm_nonneg (A - w)]
      have hH_β : ‖H β‖ ≤ 1 :=
        Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hH_dc hH_front
          (by rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]; exact hβ)
      exact (mul_le_of_le_one_right (norm_nonneg ζ) hH_β).trans_lt hζ_lt
  have hF_diff : DifferentiableOn ℂ (tetrablockLeftInv₂ 1) tetrablock :=
    (differentiableOn_tetrablockLeftInv₂_ball norm_one.le).mono tetrablock_subset_ball
  have hF_maps : MapsTo (tetrablockLeftInv₂ 1) tetrablock (ball (0 : ℂ) 1) := fun x hx ↦
    mem_ball_zero_iff.mpr ((mem_tetrablock_iff_forall_closedUnitDisc_fst.mp hx).2 1 norm_one.le)
  have hF_id : EqOn (tetrablockLeftInv₂ 1 ∘ awyBaseGeodesic β r₁ r₂) id (ball (0 : ℂ) 1) :=
    fun ζ hζ ↦ by
      have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      have hd_ne := awy_denom_ne_zero hβ hr₂ hr₂_le hζ
      have h1βζ_ne : 1 - β * ζ ≠ 0 := fun h0 ↦ by
        have h1 : ‖β * ζ‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
        rw [norm_mul] at h1; nlinarith [norm_nonneg β, norm_nonneg ζ]
      have hsum_c : (r₁ : ℂ) + (r₂ : ℂ) = 1 := by exact_mod_cast hsum
      change tetrablockLeftInv₂ 1 (awyBaseGeodesic β r₁ r₂ ζ) = ζ
      simp only [tetrablockLeftInv₂_apply, awyBaseGeodesic, one_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hden_eq : 1 - β * (r₁ : ℂ) * ζ / (1 - β * (r₂ : ℂ) * ζ) =
          (1 - β * ζ) / (1 - β * (r₂ : ℂ) * ζ) := by
        rw [one_sub_div hd_ne]
        congr 1
        linear_combination -(β * ζ) * hsum_c
      have hnum_eq : (r₁ : ℂ) * ζ / (1 - β * (r₂ : ℂ) * ζ) -
          (-(r₂ : ℂ) * ζ + β * ζ ^ 2) / (1 - β * (r₂ : ℂ) * ζ) =
          ζ * (1 - β * ζ) / (1 - β * (r₂ : ℂ) * ζ) := by
        rw [← sub_div]
        congr 1
        linear_combination ζ * hsum_c
      rw [hden_eq, hnum_eq, div_div_div_cancel_right₀ hd_ne, mul_div_cancel_right₀ _ h1βζ_ne]
  have hg_der : HasDerivAt (awyBaseGeodesic β r₁ r₂) ![β * (r₁ : ℂ), (r₁ : ℂ), -(r₂ : ℂ)] 0 := by
    rw [hasDerivAt_pi]
    have hd0 : HasDerivAt (fun ζ : ℂ ↦ 1 - β * (r₂ : ℂ) * ζ) (-β * (r₂ : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (β * (r₂ : ℂ))).const_sub 1
    intro i; fin_cases i
    · change HasDerivAt (fun ζ : ℂ ↦ β * (r₁ : ℂ) * ζ / (1 - β * (r₂ : ℂ) * ζ)) (β * (r₁ : ℂ)) 0
      convert (((hasDerivAt_id (0 : ℂ)).const_mul (β * (r₁ : ℂ))).fun_div hd0 (by simp))
        using 1 <;> simp
    · change HasDerivAt (fun ζ : ℂ ↦ (r₁ : ℂ) * ζ / (1 - β * (r₂ : ℂ) * ζ)) (r₁ : ℂ) 0
      convert (((hasDerivAt_id (0 : ℂ)).const_mul (r₁ : ℂ)).fun_div hd0 (by simp))
        using 1 <;> simp
    · change HasDerivAt (fun ζ : ℂ ↦ (-(r₂ : ℂ) * ζ + β * ζ ^ 2) / (1 - β * (r₂ : ℂ) * ζ))
        (-(r₂ : ℂ)) 0
      have hnum : HasDerivAt (fun ζ : ℂ ↦ -(r₂ : ℂ) * ζ + β * ζ ^ 2) (-(r₂ : ℂ)) 0 :=
        (((hasDerivAt_id (0 : ℂ)).const_mul (-(r₂ : ℂ))).fun_add
          (((hasDerivAt_id (0 : ℂ)).pow 2).const_mul β)).congr_deriv (by simp)
      exact (hnum.fun_div hd0 (by simp)).congr_deriv (by simp)
  exact ⟨⟨hg_diff, hg_maps⟩, ⟨hF_diff, hF_maps, hF_id⟩,
    fin3_eq' (by simp [awyBaseGeodesic]) (by simp [awyBaseGeodesic]) (by simp [awyBaseGeodesic]),
    hg_der.deriv⟩

private lemma exists_unit_phase_mul_real (z : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u * (‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · subst hz; exact ⟨1, norm_one, by simp⟩
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine ⟨z / (‖z‖ : ℂ), by simp [div_self hpos.ne'], ?_⟩
    exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hpos.ne')

private lemma exists_isComplexGeodesic_tetrablock_zero_of_fst_le_snd {z : Fin 3 → ℂ}
    (hle : ‖z 0‖ ≤ ‖z 1‖) (hsum : ‖z 1‖ + ‖z 2‖ = 1) :
    ∃ (g : ℂ → Fin 3 → ℂ) (F : (Fin 3 → ℂ) → ℂ),
      Complex.IsHolomorphicDisc tetrablock g ∧
      IsNormalizedLeftInverse tetrablock g F ∧
      IsComplexGeodesic tetrablock g ∧
      g 0 = 0 ∧ deriv g 0 = z := by
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := exists_unit_phase_mul_real (z 1)
  obtain ⟨v, hv, hv_eq⟩ := exists_unit_phase_mul_real (-z 2)
  have hu₁_ne : u₁ ≠ 0 := norm_pos_iff.mp (hu₁ ▸ zero_lt_one)
  let u₀ : ℂ := v / u₁
  have hu₀ : ‖u₀‖ = 1 := by dsimp [u₀]; rw [norm_div, hv, hu₁, div_one]
  have hu₀_ne : u₀ ≠ 0 := norm_pos_iff.mp (hu₀ ▸ zero_lt_one)
  let S := tetrablockScaleAut hu₀_ne hu₁_ne
  have hS_mem : ∀ x, S x ∈ tetrablock ↔ x ∈ tetrablock :=
    fun x ↦ tetrablockScaleAut_mem_tetrablock_iff hu₀ hu₁
  have hS_symm_maps : MapsTo S.symm tetrablock tetrablock := fun x hx ↦ by
    rw [← hS_mem, S.apply_symm_apply]; exact hx
  let r₁ : ℝ := ‖z 1‖
  let r₂ : ℝ := ‖z 2‖
  let β : ℂ := if r₁ = 0 then 0 else (u₀⁻¹ * z 0) / (r₁ : ℂ)
  have hβ : ‖β‖ ≤ 1 := by
    dsimp [β]; split_ifs with hr₁0
    · simp
    · have hp : 0 < r₁ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr₁0)
      rw [norm_div, norm_mul, norm_inv, hu₀, inv_one, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hp.le]
      exact (div_le_one hp).mpr hle
  obtain ⟨hg₀_disc, hF₀_norm, hg₀_0, hg₀_der⟩ :=
    awyBaseGeodesic_spec hβ (norm_nonneg (z 1)) (norm_nonneg (z 2)) hsum
  have hSz : S ![β * (r₁ : ℂ), (r₁ : ℂ), -(r₂ : ℂ)] = z := by
    refine fin3_eq' ?_ ?_ ?_
    · simp only [S, tetrablockScaleAut_apply, Matrix.cons_val_zero, β]
      split_ifs with hr₁0
      · have hz0 : z 0 = 0 := norm_le_zero_iff.mp (hle.trans hr₁0.le)
        simp [hr₁0, hz0]
      · have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁0
        field_simp [hu₀_ne, hr₁_ne]
    · simp only [S, tetrablockScaleAut_apply, Matrix.cons_val_one, Matrix.cons_val_zero, r₁]
      exact hu₁_eq
    · simp only [S, tetrablockScaleAut_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, r₂]
      have huv : u₀ * u₁ = v := div_mul_cancel₀ v hu₁_ne
      have hv_eq' : v * (-(‖z 2‖ : ℂ)) = z 2 := by
        have h := congrArg Neg.neg hv_eq
        rw [norm_neg, neg_neg, ← mul_neg] at h; exact h
      rw [huv, ← norm_neg (z 2)]; simpa [norm_neg] using hv_eq'
  let g : ℂ → Fin 3 → ℂ := S ∘ awyBaseGeodesic β r₁ r₂
  let F : (Fin 3 → ℂ) → ℂ := tetrablockLeftInv₂ 1 ∘ S.symm
  have hg_disc : Complex.IsHolomorphicDisc tetrablock g :=
    ⟨S.differentiable.differentiableOn.comp hg₀_disc.1 (mapsTo_univ _ _),
      fun ζ hζ ↦ (hS_mem _).mpr (hg₀_disc.2 hζ)⟩
  have hF_norm : IsNormalizedLeftInverse tetrablock g F :=
    ⟨hF₀_norm.1.comp S.symm.differentiable.differentiableOn hS_symm_maps,
      hF₀_norm.2.1.comp hS_symm_maps,
      fun ζ hζ ↦ by dsimp [F, g]; rw [S.symm_apply_apply]; exact hF₀_norm.2.2 hζ⟩
  have hg₀_at : HasDerivAt (awyBaseGeodesic β r₁ r₂) ![β * (r₁ : ℂ), (r₁ : ℂ), -(r₂ : ℂ)] 0 := by
    rw [← hg₀_der]
    exact (hg₀_disc.1.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
  have hg_der : HasDerivAt g (S ![β * (r₁ : ℂ), (r₁ : ℂ), -(r₂ : ℂ)]) 0 :=
    S.hasFDerivAt.comp_hasDerivAt 0 hg₀_at
  exact ⟨g, F, hg_disc, hF_norm, ⟨hg_disc, F, hF_norm.isLeftInverse⟩,
    by dsimp [g, r₁, r₂]; rw [hg₀_0, map_zero], hg_der.deriv.trans hSz⟩

/-- **Abouhajar–White–Young Complex Geodesics Through $0$**: for every tangent vector
$z \in \mathbb{C}^3$ with $\max\{\|z_0\| + \|z_2\|, \|z_1\| + \|z_2\|\} = 1$, there exist a
complex geodesic $g : \mathbb{D} \to \mathbb{E}$ and a normalized left inverse
$F : \mathbb{E} \to \mathbb{D}$ with $g(0) = 0$ and $g'(0) = z$. -/
theorem exists_isComplexGeodesic_tetrablock_zero_of_norm_eq_one {z : Fin 3 → ℂ}
    (hz : max (‖z 0‖ + ‖z 2‖) (‖z 1‖ + ‖z 2‖) = 1) :
    ∃ (g : ℂ → Fin 3 → ℂ) (F : (Fin 3 → ℂ) → ℂ),
      Complex.IsHolomorphicDisc tetrablock g ∧
      IsNormalizedLeftInverse tetrablock g F ∧
      IsComplexGeodesic tetrablock g ∧
      g 0 = 0 ∧ deriv g 0 = z := by
  rcases le_total ‖z 0‖ ‖z 1‖ with hle | hle
  · have hsum : ‖z 1‖ + ‖z 2‖ = 1 := by
      rwa [max_eq_right (by linarith)] at hz
    exact exists_isComplexGeodesic_tetrablock_zero_of_fst_le_snd hle hsum
  · let z' : Fin 3 → ℂ := tetrablockSwapAut z
    have hle' : ‖z' 0‖ ≤ ‖z' 1‖ := by simpa [z'] using hle
    have hsum' : ‖z' 1‖ + ‖z' 2‖ = 1 := by
      have hmax : max (‖z 0‖ + ‖z 2‖) (‖z 1‖ + ‖z 2‖) = ‖z 0‖ + ‖z 2‖ :=
        max_eq_left (by linarith)
      simpa [z', hmax] using hz
    obtain ⟨g₀, F₀, hg₀_disc, hF₀_norm, -, hg₀_0, hg₀_der⟩ :=
      exists_isComplexGeodesic_tetrablock_zero_of_fst_le_snd hle' hsum'
    let g : ℂ → Fin 3 → ℂ := tetrablockSwapAut ∘ g₀
    let F : (Fin 3 → ℂ) → ℂ := F₀ ∘ tetrablockSwapAut
    have hswap_maps : MapsTo tetrablockSwapAut tetrablock tetrablock :=
      fun _ hx ↦ tetrablockSwapAut_mem_tetrablock_iff.mpr hx
    have hg_disc : Complex.IsHolomorphicDisc tetrablock g :=
      ⟨tetrablockSwapAut.differentiable.differentiableOn.comp hg₀_disc.1 (mapsTo_univ _ _),
        hswap_maps.comp hg₀_disc.2⟩
    have hF_norm : IsNormalizedLeftInverse tetrablock g F :=
      ⟨hF₀_norm.1.comp tetrablockSwapAut.differentiable.differentiableOn hswap_maps,
        hF₀_norm.2.1.comp hswap_maps,
        fun ζ hζ ↦ by
          change F₀ (tetrablockSwapAut (tetrablockSwapAut (g₀ ζ))) = ζ
          have hinv : tetrablockSwapAut (tetrablockSwapAut (g₀ ζ)) = g₀ ζ :=
            fin3_eq' rfl rfl rfl
          rw [hinv]
          exact hF₀_norm.2.2 hζ⟩
    have hg₀_at : HasDerivAt g₀ z' 0 := by
      rw [← hg₀_der]
      exact (hg₀_disc.1.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hg_der : HasDerivAt g (tetrablockSwapAut z') 0 :=
      tetrablockSwapAut.hasFDerivAt.comp_hasDerivAt 0 hg₀_at
    have hzz : tetrablockSwapAut z' = z := fin3_eq' rfl rfl rfl
    exact ⟨g, F, hg_disc, hF_norm, ⟨hg_disc, F, hF_norm.isLeftInverse⟩,
      by simp [g, hg₀_0], hg_der.deriv.trans hzz⟩

private lemma kobayashiMetric_tetrablock_zero_ge_fst (z : Fin 3 → ℂ) :
    ‖z 0‖ + ‖z 2‖ ≤ Complex.kobayashiMetric tetrablock 0 z := by
  obtain ⟨u₀, hu₀, hu₀_eq⟩ := exists_unit_phase_mul_real (z 0)
  obtain ⟨u₂, hu₂, hu₂_eq⟩ := exists_unit_phase_mul_real (z 2)
  have hu₂_ne : u₂ ≠ 0 := norm_pos_iff.mp (hu₂ ▸ zero_lt_one)
  let ω : ℂ := -(u₀ / u₂)
  have hω : ‖ω‖ = 1 := by dsimp [ω]; rw [norm_neg, norm_div, hu₀, hu₂, div_one]
  have halign : ‖z 0 - ω * z 2‖ = ‖z 0‖ + ‖z 2‖ := by
    have hmul : z 0 - ω * z 2 = ((‖z 0‖ + ‖z 2‖ : ℝ) : ℂ) * u₀ := by
      conv_lhs => rw [← hu₀_eq, ← hu₂_eq]
      dsimp [ω]
      rw [Complex.ofReal_add]
      field_simp [hu₂_ne]
      ring
    rw [hmul, norm_mul, hu₀, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hF_diff : DifferentiableOn ℂ (tetrablockLeftInv₁ ω) tetrablock :=
    (differentiableOn_tetrablockLeftInv₁_ball hω.le).mono tetrablock_subset_ball
  have hF_maps : MapsTo (tetrablockLeftInv₁ ω) tetrablock (ball (0 : ℂ) 1) := fun x hx ↦
    mem_ball_zero_iff.mpr ((mem_tetrablock_iff_forall_unitCircle.mp hx).2 ω hω)
  have hle := Complex.kobayashiMetric_comp_le isOpen_tetrablock zero_mem_tetrablock hF_diff
    hF_maps z
  have hF0 : tetrablockLeftInv₁ ω 0 = 0 := by simp [tetrablockLeftInv₁_apply]
  let L : (Fin 3 → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0 -
      ω • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2
  have hF_der : HasFDerivAt (tetrablockLeftInv₁ ω) L 0 := by
    rw [show tetrablockLeftInv₁ ω = fun x : Fin 3 → ℂ ↦ (x 0 - ω * x 2) * (1 - ω * x 1)⁻¹ by
      ext x; simp [tetrablockLeftInv₁_apply, div_eq_mul_inv]]
    have hn : HasFDerivAt (fun x : Fin 3 → ℂ ↦ x 0 - ω * x 2) L 0 := L.hasFDerivAt
    have hd : HasFDerivAt (fun x : Fin 3 → ℂ ↦ 1 - ω * x 1)
        (-(ω • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1)) 0 := by
      simpa using (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1).hasFDerivAt
        (x := (0 : Fin 3 → ℂ))).const_mul ω).const_sub 1
    have hd_inv := (hasFDerivAt_inv' (by simp : (1 - ω * (0 : Fin 3 → ℂ) 1) ≠ 0)).comp 0 hd
    exact (hn.fun_mul hd_inv).congr_fderiv (by ext v; simp)
  rw [hF0, hF_der.fderiv, Complex.kobayashiMetric_ball_zero_one_complex
    (mem_ball_self zero_lt_one)] at hle
  simpa [L, halign] using hle

/-- **Abouhajar–White–Young Formula (`main.tex:742`)**: for every $z \in \mathbb{C}^3$,
$\kappa_{\mathbb{E}}(0; z) = \max\{\|z_0\| + \|z_2\|, \|z_1\| + \|z_2\|\}$. -/
theorem kobayashiMetric_tetrablock_zero (z : Fin 3 → ℂ) :
    Complex.kobayashiMetric tetrablock 0 z = max (‖z 0‖ + ‖z 2‖) (‖z 1‖ + ‖z 2‖) := by
  let m : ℝ := max (‖z 0‖ + ‖z 2‖) (‖z 1‖ + ‖z 2‖)
  have hm_nn : 0 ≤ m := le_trans (by positivity) (le_max_left _ _)
  have hlow : m ≤ Complex.kobayashiMetric tetrablock 0 z := by
    refine max_le (kobayashiMetric_tetrablock_zero_ge_fst z) ?_
    have hswap_maps : MapsTo tetrablockSwapAut tetrablock tetrablock :=
      fun _ hx ↦ tetrablockSwapAut_mem_tetrablock_iff.mpr hx
    have hle := Complex.kobayashiMetric_comp_le isOpen_tetrablock zero_mem_tetrablock
      tetrablockSwapAut.differentiable.differentiableOn hswap_maps z
    rw [map_zero, tetrablockSwapAut.fderiv] at hle
    exact (kobayashiMetric_tetrablock_zero_ge_fst (tetrablockSwapAut z)).trans hle
  rcases eq_or_lt_of_le hm_nn with hm_zero | hm_pos
  · have hz_zero : z = 0 := by
      have h02 : ‖z 0‖ + ‖z 2‖ ≤ 0 := (le_max_left _ _).trans hm_zero.symm.le
      have h12 : ‖z 1‖ + ‖z 2‖ ≤ 0 := (le_max_right _ _).trans hm_zero.symm.le
      exact fin3_eq' (norm_le_zero_iff.mp (by linarith [norm_nonneg (z 2)]))
        (norm_le_zero_iff.mp (by linarith [norm_nonneg (z 2)]))
        (norm_le_zero_iff.mp (by linarith [norm_nonneg (z 0)]))
    subst hz_zero
    rw [Complex.kobayashiMetric_zero zero_mem_tetrablock]
    simp
  · refine le_antisymm ?_ hlow
    let z₁ : Fin 3 → ℂ := (m : ℂ)⁻¹ • z
    have hz₁_norm : max (‖z₁ 0‖ + ‖z₁ 2‖) (‖z₁ 1‖ + ‖z₁ 2‖) = 1 := by
      simp only [z₁, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hm_pos.le, ← mul_add]
      rw [← mul_max_of_nonneg _ _ (inv_nonneg.mpr hm_pos.le)]
      exact inv_mul_cancel₀ hm_pos.ne'
    obtain ⟨g, -, hg_disc, -, -, hg0, hg_der⟩ :=
      exists_isComplexGeodesic_tetrablock_zero_of_norm_eq_one hz₁_norm
    have hle1 : Complex.kobayashiMetric tetrablock 0 z₁ ≤ 1 := by
      rw [Complex.kobayashiMetric_def]
      refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩
        ⟨zero_lt_one, g, hg_disc.1, hg_disc.2, hg0, by simpa using hg_der⟩
    have hz_eq : z = (m : ℂ) • z₁ := by
      ext i; simp [z₁, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hm_pos.ne')]
    conv_lhs => rw [hz_eq]
    rw [Complex.kobayashiMetric_smul (isOpen_tetrablock.mem_nhds zero_mem_tetrablock),
      Complex.norm_real, Real.norm_of_nonneg hm_pos.le]
    exact mul_le_of_le_one_right hm_pos.le hle1

/-- **Kobayashi–Royden Indicatrix of $\mathbb{E}$ at $0$ (`main.tex:742`)**:
$I_{\mathbb{E}}(0) = \{z \in \mathbb{C}^3 : \max\{\|z_0\| + \|z_2\|, \|z_1\| + \|z_2\|\} < 1\}$. -/
theorem kobayashiIndicatrix_tetrablock_zero :
    kobayashiIndicatrix tetrablock 0 =
      {z : Fin 3 → ℂ | max (‖z 0‖ + ‖z 2‖) (‖z 1‖ + ‖z 2‖) < 1} := by
  ext z
  rw [mem_kobayashiIndicatrix_iff, kobayashiMetric_tetrablock_zero, Set.mem_ofPred_eq]

/-- The compact closed indicatrix
$K := \overline{I_{\mathbb{E}}(0)} = \{z \in \mathbb{C}^3 : \kappa_{\mathbb{E}}(0; z) \le 1\}$
(`main.tex:772`). -/
def tetrablockClosedIndicatrix : Set (Fin 3 → ℂ) :=
  {z : Fin 3 → ℂ | max (‖z 0‖ + ‖z 2‖) (‖z 1‖ + ‖z 2‖) ≤ 1}

/-- Definitional unfolding of `tetrablockClosedIndicatrix`. -/
lemma tetrablockClosedIndicatrix_def :
    tetrablockClosedIndicatrix =
      {z : Fin 3 → ℂ | max (‖z 0‖ + ‖z 2‖) (‖z 1‖ + ‖z 2‖) ≤ 1} := by rfl

@[simp, grind =]
lemma mem_tetrablockClosedIndicatrix_iff {z : Fin 3 → ℂ} :
    z ∈ tetrablockClosedIndicatrix ↔ max (‖z 0‖ + ‖z 2‖) (‖z 1‖ + ‖z 2‖) ≤ 1 := by rfl

/-- `kobayashiIndicatrix tetrablock 0` is open in `Fin 3 → ℂ`. -/
theorem isOpen_kobayashiIndicatrix_tetrablock_zero :
    IsOpen (kobayashiIndicatrix tetrablock 0) := by
  rw [kobayashiIndicatrix_tetrablock_zero]
  exact isOpen_lt (by fun_prop) continuous_const

/-- `tetrablockClosedIndicatrix` is closed in `Fin 3 → ℂ`. -/
theorem isClosed_tetrablockClosedIndicatrix : IsClosed tetrablockClosedIndicatrix := by
  rw [tetrablockClosedIndicatrix_def]
  exact isClosed_le (by fun_prop) continuous_const

/-- The closure of `kobayashiIndicatrix tetrablock 0` equals `tetrablockClosedIndicatrix`. -/
theorem closure_kobayashiIndicatrix_tetrablock_zero :
    closure (kobayashiIndicatrix tetrablock 0) = tetrablockClosedIndicatrix := by
  refine Subset.antisymm
    (closure_minimal (fun z hz ↦ by
      rw [kobayashiIndicatrix_tetrablock_zero, Set.mem_ofPred_eq] at hz
      exact hz.le) isClosed_tetrablockClosedIndicatrix)
    fun z hz ↦ mem_closure_iff_nhds.mpr fun U hU ↦ ?_
  have hlim : Tendsto (fun t : ℝ ↦ t • z) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) • z)) :=
    (continuous_id.smul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [one_smul] at hlim
  obtain ⟨t, htU, ht0, ht1⟩ := ((hlim.eventually hU).and (Ico_mem_nhdsLT zero_lt_one)).exists
  refine ⟨t • z, htU, ?_⟩
  rw [kobayashiIndicatrix_tetrablock_zero, Set.mem_ofPred_eq]
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht0, ← mul_add]
  rw [← mul_max_of_nonneg _ _ ht0]
  exact (mul_le_of_le_one_right ht0 hz).trans_lt ht1

end KobayashiIndicatrixZero

/-! ### 3. Technical Unit-Disc Estimates (Lemma 4.3) -/

section LemmaEstimate

private noncomputable def cayleyUnitCircle (s : ℝ) : ℂ :=
  ((1 - s ^ 2 : ℝ) + 2 * Complex.I * (s : ℂ)) / ((1 + s ^ 2 : ℝ) : ℂ)

private lemma cayleyUnitCircle_norm (s : ℝ) : ‖cayleyUnitCircle s‖ = 1 := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hsq : ‖((1 - s ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (s : ℂ)‖ ^ 2 = (1 + s ^ 2) ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
    ring
  have hnum : ‖((1 - s ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (s : ℂ)‖ = 1 + s ^ 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hpos.le]
  dsimp [cayleyUnitCircle]
  rw [norm_div, hnum, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']

private lemma cayleyUnitCircle_sub_one (s : ℝ) :
    cayleyUnitCircle s - 1 =
      (-2 * (s ^ 2 : ℂ) + 2 * Complex.I * (s : ℂ)) / ((1 + s ^ 2 : ℝ) : ℂ) := by
  have hne : ((1 + s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  dsimp [cayleyUnitCircle]
  rw [div_sub_one hne, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow]
  congr 1
  ring

/-- **Lemma 4.3, Equation (4.1) (`\label{equation-1}`, `main.tex:753`)**: for
$\alpha \in \mathbb{C}$, $\|1 + \alpha(\lambda - 1)\| \le 1$ for all $\|\lambda\| \le 1$ if and
only if $\alpha \in [0, 1]$ (`\alpha \in Complex.ofReal '' Icc 0 1`). -/
theorem tetrablock_estimate_one {α : ℂ} :
    (∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 + α * (z - 1)‖ ≤ 1) ↔ α ∈ Complex.ofReal '' Icc (0 : ℝ) 1 := by
  constructor
  · intro h
    let a : ℝ := α.re; let b : ℝ := α.im
    have hquad : ∀ s : ℝ, s ^ 2 * (a ^ 2 + b ^ 2 - a) - b * s ≤ 0 := fun s ↦ by
      have hpos : 0 < 1 + s ^ 2 := by positivity
      have hne : ((1 + s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hs := h (cayleyUnitCircle s) (cayleyUnitCircle_norm s).le
      rw [cayleyUnitCircle_sub_one, show 1 + α * ((-2 * (s ^ 2 : ℂ) + 2 * Complex.I * (s : ℂ)) /
          ((1 + s ^ 2 : ℝ) : ℂ)) =
          (((1 + s ^ 2 : ℝ) : ℂ) + α * (-2 * (s ^ 2 : ℂ) + 2 * Complex.I * (s : ℂ))) /
            ((1 + s ^ 2 : ℝ) : ℂ) by field_simp [hne],
        norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_le_one hpos] at hs
      have hsq : ‖((1 + s ^ 2 : ℝ) : ℂ) + α * (-2 * (s ^ 2 : ℂ) + 2 * Complex.I * (s : ℂ))‖ ^ 2 ≤
          (1 + s ^ 2) ^ 2 := by
        nlinarith [norm_nonneg (((1 + s ^ 2 : ℝ) : ℂ) +
          α * (-2 * (s ^ 2 : ℂ) + 2 * Complex.I * (s : ℂ)))]
      have hid : ‖((1 + s ^ 2 : ℝ) : ℂ) + α * (-2 * (s ^ 2 : ℂ) + 2 * Complex.I * (s : ℂ))‖ ^ 2 -
          (1 + s ^ 2) ^ 2 = 4 * (1 + s ^ 2) * (s ^ 2 * (a ^ 2 + b ^ 2 - a) - b * s) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          show ((s ^ 2 : ℂ)).re = s ^ 2 by norm_cast, show ((s ^ 2 : ℂ)).im = 0 by norm_cast,
          show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num, a, b]; ring
      nlinarith
    have ha_bd : a ^ 2 + b ^ 2 ≤ a := by linarith [hquad 1, hquad (-1)]
    have ha_nn : 0 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b]
    have ha_le1 : a ≤ 1 := by nlinarith [sq_nonneg b]
    let c : ℝ := a - (a ^ 2 + b ^ 2)
    have hc_nn : 0 ≤ c := by dsimp [c]; linarith
    have hc1_pos : 0 < c + 1 := by linarith
    have hs0 := hquad (-b / (2 * (c + 1)))
    rw [show (-b / (2 * (c + 1))) ^ 2 * (a ^ 2 + b ^ 2 - a) - b * (-b / (2 * (c + 1))) =
        b ^ 2 * (c + 2) / (4 * (c + 1) ^ 2) by dsimp [c]; field_simp [hc1_pos.ne']; ring] at hs0
    have hnum_le : b ^ 2 * (c + 2) ≤ 0 :=
      (div_le_iff₀ (by positivity : 0 < 4 * (c + 1) ^ 2)).mp hs0 |>.trans_eq (zero_mul _)
    have hb0 : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg b))
    exact ⟨a, ⟨ha_nn, ha_le1⟩, Complex.ext rfl (by simpa [b] using hb0.symm)⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩ z hz
    rw [show (1 : ℂ) + (t : ℂ) * (z - 1) = ((1 - t : ℝ) : ℂ) + (t : ℂ) * z by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht0]
    nlinarith [norm_nonneg z]

/-- **Lemma 4.3, Equation (4.2) (`\label{equation-2}`, `main.tex:754`)**: for
$\alpha, \beta \in \mathbb{C}$,
$\|1 + \alpha(\lambda - 1)\| + \|\beta(\lambda - 1)\| \le 1$ for all $\|\lambda\| \le 1$ if and
only if $\alpha \in [0, 1]$ and $\beta = 0$. -/
theorem tetrablock_estimate_two {α β : ℂ} :
    (∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 + α * (z - 1)‖ + ‖β * (z - 1)‖ ≤ 1) ↔
      α ∈ Complex.ofReal '' Icc (0 : ℝ) 1 ∧ β = 0 := by
  constructor
  · intro h
    have hα : α ∈ Complex.ofReal '' Icc (0 : ℝ) 1 :=
      tetrablock_estimate_one.mp fun z hz ↦
        (le_add_of_nonneg_right (norm_nonneg _)).trans (h z hz)
    refine ⟨hα, ?_⟩
    rcases hα with ⟨a, ⟨ha0, ha1⟩, rfl⟩
    have hs_ineq : ∀ s : ℝ, 0 < s → ‖β‖ ≤ (a * (1 - a) + ‖β‖ ^ 2) * s := fun s hs_pos ↦ by
      have hpos : 0 < 1 + s ^ 2 := by positivity
      have hne : ((1 + s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hs := h (cayleyUnitCircle s) (cayleyUnitCircle_norm s).le
      rw [cayleyUnitCircle_sub_one, norm_mul] at hs
      have h1_eq : 1 + (a : ℂ) * ((-2 * (s ^ 2 : ℂ) + 2 * Complex.I * (s : ℂ)) /
          ((1 + s ^ 2 : ℝ) : ℂ)) =
          (((1 + s ^ 2 : ℝ) : ℂ) + (a : ℂ) * (-2 * (s ^ 2 : ℂ) + 2 * Complex.I * (s : ℂ))) /
            ((1 + s ^ 2 : ℝ) : ℂ) := by
        field_simp [hne]
      have h2_norm : ‖(-2 * (s ^ 2 : ℂ) + 2 * Complex.I * (s : ℂ)) / ((1 + s ^ 2 : ℝ) : ℂ)‖ =
          2 * s * Real.sqrt (1 + s ^ 2) / (1 + s ^ 2) := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        congr 1
        have hsq : ‖-2 * (s ^ 2 : ℂ) + 2 * Complex.I * (s : ℂ)‖ ^ 2 =
            (2 * s * Real.sqrt (1 + s ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le]
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
            Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            show ((s ^ 2 : ℂ)).re = s ^ 2 by norm_cast,
            show ((s ^ 2 : ℂ)).im = 0 by norm_cast,
            show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
          ring
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]
      rw [h1_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, h2_norm] at hs
      have hm := (div_le_one hpos).mp (by
        rwa [← mul_div_assoc, ← add_div] at hs)
      let N : ℝ := ‖((1 + s ^ 2 : ℝ) : ℂ) + (a : ℂ) * (-2 * (s ^ 2 : ℂ) + 2 * Complex.I * (s : ℂ))‖
      have hN_nn : 0 ≤ N := norm_nonneg _
      have hrhs_nn : 0 ≤ (1 + s ^ 2) - 2 * ‖β‖ * s * Real.sqrt (1 + s ^ 2) := by
        linarith [hN_nn, hm]
      have hN_le : N ≤ (1 + s ^ 2) - 2 * ‖β‖ * s * Real.sqrt (1 + s ^ 2) := by
        dsimp [N]; linarith
      have hN_sq : N ^ 2 = (1 + s ^ 2) ^ 2 - 4 * a * (1 - a) * s ^ 2 * (1 + s ^ 2) := by
        dsimp [N]
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          show ((s ^ 2 : ℂ)).re = s ^ 2 by norm_cast,
          show ((s ^ 2 : ℂ)).im = 0 by norm_cast,
          show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
        ring
      have hsq_le : N ^ 2 ≤ ((1 + s ^ 2) - 2 * ‖β‖ * s * Real.sqrt (1 + s ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hN_nn hN_le 2
      have hrhs_sq : ((1 + s ^ 2) - 2 * ‖β‖ * s * Real.sqrt (1 + s ^ 2)) ^ 2 =
          (1 + s ^ 2) ^ 2 - 4 * ‖β‖ * s * (1 + s ^ 2) * Real.sqrt (1 + s ^ 2) +
            4 * ‖β‖ ^ 2 * s ^ 2 * (1 + s ^ 2) := by
        calc ((1 + s ^ 2) - 2 * ‖β‖ * s * Real.sqrt (1 + s ^ 2)) ^ 2
            = (1 + s ^ 2) ^ 2 - 4 * ‖β‖ * s * (1 + s ^ 2) * Real.sqrt (1 + s ^ 2) +
                4 * ‖β‖ ^ 2 * s ^ 2 * (Real.sqrt (1 + s ^ 2)) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hpos.le]
      rw [hN_sq, hrhs_sq] at hsq_le
      have hfac : 4 * s * (1 + s ^ 2) *
          (‖β‖ * Real.sqrt (1 + s ^ 2) - (a * (1 - a) + ‖β‖ ^ 2) * s) ≤ 0 := by linarith
      have hdiv_pos : 0 < 4 * s * (1 + s ^ 2) := by positivity
      have hsqrt_ge : 1 ≤ Real.sqrt (1 + s ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith [sq_nonneg s])
      have hstep : ‖β‖ * Real.sqrt (1 + s ^ 2) ≤ (a * (1 - a) + ‖β‖ ^ 2) * s := by nlinarith
      nlinarith [norm_nonneg β]
    by_contra hβ0
    have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
    let M : ℝ := a * (1 - a) + ‖β‖ ^ 2
    have hM_nn : 0 ≤ M := add_nonneg (mul_nonneg ha0 (sub_nonneg.mpr ha1)) (sq_nonneg _)
    have hM1_pos : 0 < M + 1 := by linarith
    have htest := hs_ineq (‖β‖ / (2 * (M + 1))) (by positivity)
    have hrhs_lt : M * (‖β‖ / (2 * (M + 1))) < ‖β‖ := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    dsimp [M] at hrhs_lt
    linarith
  · rintro ⟨hα, rfl⟩ z hz
    simpa using tetrablock_estimate_one.mpr hα z hz

end LemmaEstimate

/-! ### 4. Two-Dimensional Linear Retracts in $K$ and $I_{\mathbb{E}}(0)$ (Lemma 4.4) -/

section LinearRetractsIndicatrix

/-- The horizontal coordinate plane $\mathbb{C}^2 \times \{0\} \subseteq \mathbb{C}^3$. -/
def tetrablockPlaneSubspace : Submodule ℂ (Fin 3 → ℂ) :=
  LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2)

@[simp, grind =]
lemma mem_tetrablockPlaneSubspace_iff {z : Fin 3 → ℂ} :
    z ∈ tetrablockPlaneSubspace ↔ z 2 = 0 := by rfl

/-- The two-dimensional subspace $\mathrm{span}_{\mathbb{C}}\{(0, 0, 1), (1, t, 0)\}$ for
$t \in \mathbb{R}$. -/
noncomputable def tetrablockSlopeSubspace (t : ℝ) : Submodule ℂ (Fin 3 → ℂ) :=
  Submodule.span ℂ ({![0, 0, 1], ![1, (t : ℂ), 0]} : Set (Fin 3 → ℂ))

/-- Canonical linear retraction $R(z_0, z_1, z_2) = (z_0, z_1, 0)$ onto
$\mathbb{C}^2 \times \{0\}$ (`main.tex:816`). -/
noncomputable def tetrablockPlaneRetraction : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ match i with
    | 0 => ContinuousLinearMap.proj 0
    | 1 => ContinuousLinearMap.proj 1
    | 2 => 0

@[simp, grind =]
lemma tetrablockPlaneRetraction_apply (z : Fin 3 → ℂ) :
    tetrablockPlaneRetraction z = ![z 0, z 1, 0] := fin3_eq' rfl rfl rfl

/-- Canonical linear retraction $R_t(z_0, z_1, z_2) = (z_0, t z_0, z_2)$ onto
`tetrablockSlopeSubspace t` (`main.tex:817`). -/
noncomputable def tetrablockSlopeRetraction (t : ℝ) : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ match i with
    | 0 => ContinuousLinearMap.proj 0
    | 1 => (t : ℂ) • ContinuousLinearMap.proj 0
    | 2 => ContinuousLinearMap.proj 2

@[simp, grind =]
lemma tetrablockSlopeRetraction_apply (t : ℝ) (z : Fin 3 → ℂ) :
    tetrablockSlopeRetraction t z = ![z 0, (t : ℂ) * z 0, z 2] := fin3_eq' rfl rfl rfl

private lemma finrank_tetrablockPlaneSubspace :
    Module.finrank ℂ tetrablockPlaneSubspace = 2 := by
  let e : (Fin 2 → ℂ) ≃ₗ[ℂ] tetrablockPlaneSubspace :=
    { toFun := fun c ↦ ⟨![c 0, c 1, 0], rfl⟩
      invFun := fun z ↦ ![z.1 0, z.1 1]
      map_add' := fun _ _ ↦ Subtype.ext (fin3_eq' (by simp) (by simp) (by simp))
      map_smul' := fun _ _ ↦ Subtype.ext (fin3_eq' (by simp) (by simp) (by simp))
      left_inv := fun c ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun z ↦ Subtype.ext (fin3_eq' rfl rfl (z.2 : z.1 2 = 0).symm) }
  exact e.finrank_eq.symm.trans (Module.finrank_fin_fun ℂ)

@[simp, grind =]
lemma mem_tetrablockSlopeSubspace_iff {t : ℝ} {z : Fin 3 → ℂ} :
    z ∈ tetrablockSlopeSubspace t ↔ z 1 = (t : ℂ) * z 0 := by
  rw [tetrablockSlopeSubspace, Submodule.mem_span_pair]
  exact ⟨by rintro ⟨a, b, rfl⟩; simp [mul_comm],
    fun hz ↦ ⟨z 2, z 0, fin3_eq' (by simp) (by simp [hz, mul_comm]) (by simp)⟩⟩

private lemma finrank_tetrablockSlopeSubspace (t : ℝ) :
    Module.finrank ℂ (tetrablockSlopeSubspace t) = 2 := by
  let e : (Fin 2 → ℂ) ≃ₗ[ℂ] tetrablockSlopeSubspace t :=
    { toFun := fun c ↦ ⟨![c 0, (t : ℂ) * c 0, c 1], mem_tetrablockSlopeSubspace_iff.mpr rfl⟩
      invFun := fun z ↦ ![z.1 0, z.1 2]
      map_add' := fun _ _ ↦ Subtype.ext (fin3_eq' (by simp) (by simp [mul_add]) (by simp))
      map_smul' := fun _ _ ↦ Subtype.ext (fin3_eq' (by simp) (by simp; ring) (by simp))
      left_inv := fun c ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun z ↦ Subtype.ext (fin3_eq' rfl
        (mem_tetrablockSlopeSubspace_iff.mp z.2).symm rfl) }
  exact e.finrank_eq.symm.trans (Module.finrank_fin_fun ℂ)

private lemma ball_half_subset_tetrablockClosedIndicatrix :
    ball (0 : Fin 3 → ℂ) (1 / 2) ⊆ tetrablockClosedIndicatrix := fun z hz ↦ by
  rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hz
  rw [mem_tetrablockClosedIndicatrix_iff]
  exact max_le (by linarith [hz 0, hz 2]) (by linarith [hz 1, hz 2])

private lemma closedIndicatrix_retraction_global {V : Submodule ℂ (Fin 3 → ℂ)}
    {R : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}
    (hR : IsLinearRetractionOn tetrablockClosedIndicatrix R)
    (hR_im : R '' tetrablockClosedIndicatrix = (V : Set (Fin 3 → ℂ)) ∩ tetrablockClosedIndicatrix) :
    (∀ v, R (R v) = R v) ∧ (∀ v, R v = v ↔ v ∈ V) := by
  have hscale : ∀ v : Fin 3 → ℂ, ∃ c : ℝ, 0 < c ∧ ((c : ℂ) • v) ∈ tetrablockClosedIndicatrix :=
    fun v ↦ by
      let c : ℝ := 1 / (4 * (‖v‖ + 1))
      have hc_pos : 0 < c := by positivity
      refine ⟨c, hc_pos, ball_half_subset_tetrablockClosedIndicatrix ?_⟩
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      dsimp [c]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith [norm_nonneg v]
  refine ⟨fun v ↦ ?_, fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩⟩
  · obtain ⟨c, hc_pos, hcv⟩ := hscale v
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hidem := hR.2 ((c : ℂ) • v) hcv
    rw [map_smul, map_smul] at hidem
    exact smul_right_injective _ hc_ne hidem
  · obtain ⟨c, hc_pos, hcv⟩ := hscale v
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have him : ((c : ℂ) • v) ∈ R '' tetrablockClosedIndicatrix :=
      ⟨(c : ℂ) • v, hcv, by rw [map_smul, hv]⟩
    rw [hR_im] at him
    have hm := V.smul_mem (c : ℂ)⁻¹ him.1
    rwa [inv_smul_smul₀ hc_ne] at hm
  · obtain ⟨c, hc_pos, hcv⟩ := hscale v
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have him : ((c : ℂ) • v) ∈ R '' tetrablockClosedIndicatrix := by
      rw [hR_im]; exact ⟨V.smul_mem _ hv, hcv⟩
    rcases him with ⟨w, hw, hw_eq⟩
    have hfix : R ((c : ℂ) • v) = (c : ℂ) • v := by rw [← hw_eq, hR.2 w hw]
    rw [map_smul] at hfix
    exact smul_right_injective _ hc_ne hfix

private lemma eq_slopeSubspace_of_normalized {V : Submodule ℂ (Fin 3 → ℂ)}
    (hV_dim : Module.finrank ℂ V = 2) (hV_ne : V ≠ tetrablockPlaneSubspace)
    {R : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}
    (hR : IsLinearRetractionOn tetrablockClosedIndicatrix R)
    (hR_im : R '' tetrablockClosedIndicatrix = (V : Set (Fin 3 → ℂ)) ∩ tetrablockClosedIndicatrix)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht_mem : (![1, (t : ℂ), 0] : Fin 3 → ℂ) ∈ V) :
    V = tetrablockSlopeSubspace t := by
  obtain ⟨_, hfix_iff⟩ := closedIndicatrix_retraction_global hR hR_im
  have hRt : R ![1, (t : ℂ), 0] = ![1, (t : ℂ), 0] := hfix_iff _ |>.mpr ht_mem
  let a : Fin 3 → ℂ := R ![1, 0, 0]
  let b : Fin 3 → ℂ := R ![0, 1, 0]
  have ha2 : a 2 = 0 := by
    have hbd : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 + a 0 * (z - 1)‖ + ‖a 2 * (z - 1)‖ ≤ 1 := fun z hz ↦ by
      have hzK : (![z, (t : ℂ), 0] : Fin 3 → ℂ) ∈ tetrablockClosedIndicatrix := by
        rw [mem_tetrablockClosedIndicatrix_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, norm_zero, add_zero, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact max_le hz ht.2
      have hRz : R ![z, (t : ℂ), 0] = ![1, (t : ℂ), 0] + (z - 1) • a := by
        have hdecomp : (![z, (t : ℂ), 0] : Fin 3 → ℂ) = ![1, (t : ℂ), 0] + (z - 1) • ![1, 0, 0] :=
          fin3_eq' (by simp) (by simp) (by simp)
        rw [hdecomp, map_add, map_smul, hRt]
      have hRK := hR.1 hzK
      rw [hRz, mem_tetrablockClosedIndicatrix_iff] at hRK
      have h02 := (le_max_left _ _).trans hRK
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (z - 1)] using h02
    exact (tetrablock_estimate_two.mp hbd).2
  have hb2 : b 2 = 0 := by
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · have hbd : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 + b 1 * (z - 1)‖ + ‖b 2 * (z - 1)‖ ≤ 1 := fun z hz ↦ by
        have hzK : (![1, z, 0] : Fin 3 → ℂ) ∈ tetrablockClosedIndicatrix := by
          rw [mem_tetrablockClosedIndicatrix_iff]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, norm_one, norm_zero, add_zero]
          exact max_le le_rfl hz
        have hRz : R ![1, z, 0] = ![1, 1, 0] + (z - 1) • b := by
          have hdecomp : (![1, z, 0] : Fin 3 → ℂ) = ![1, 1, 0] + (z - 1) • ![0, 1, 0] :=
            fin3_eq' (by simp) (by simp) (by simp)
          rw [hdecomp, map_add, map_smul]
          simpa using congrArg (· + (z - 1) • b) hRt
        have hRK := hR.1 hzK
        rw [hRz, mem_tetrablockClosedIndicatrix_iff] at hRK
        have h12 := (le_max_right _ _).trans hRK
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (z - 1)] using h12
      exact (tetrablock_estimate_two.mp hbd).2
    · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
      have hz_plus : (![1, 1, 0] : Fin 3 → ℂ) ∈ tetrablockClosedIndicatrix := by
        rw [mem_tetrablockClosedIndicatrix_iff]; norm_num
      have hz_minus :
          (![1, ((2 * t - 1 : ℝ) : ℂ), 0] : Fin 3 → ℂ) ∈ tetrablockClosedIndicatrix := by
        rw [mem_tetrablockClosedIndicatrix_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, norm_one, norm_zero, add_zero, Complex.norm_real, Real.norm_eq_abs]
        exact max_le le_rfl (abs_le.mpr ⟨by linarith [ht.1], by linarith⟩)
      have hRp : R ![1, 1, 0] = ![1, (t : ℂ), 0] + ((1 - t : ℝ) : ℂ) • b := by
        have hd : (![1, 1, 0] : Fin 3 → ℂ) = ![1, (t : ℂ), 0] + ((1 - t : ℝ) : ℂ) • ![0, 1, 0] :=
          fin3_eq' (by simp) (by simp) (by simp)
        rw [hd, map_add, map_smul, hRt]
      have hRm : R ![1, ((2 * t - 1 : ℝ) : ℂ), 0] =
          ![1, (t : ℂ), 0] - ((1 - t : ℝ) : ℂ) • b := by
        have hd : (![1, ((2 * t - 1 : ℝ) : ℂ), 0] : Fin 3 → ℂ) =
            ![1, (t : ℂ), 0] - ((1 - t : ℝ) : ℂ) • ![0, 1, 0] :=
          fin3_eq' (by simp) (by simp; ring) (by simp)
        rw [hd, map_sub, map_smul, hRt]
      have hp := (le_max_left _ _).trans (mem_tetrablockClosedIndicatrix_iff.mp (hR.1 hz_plus))
      have hm := (le_max_left _ _).trans (mem_tetrablockClosedIndicatrix_iff.mp (hR.1 hz_minus))
      rw [hRp] at hp; rw [hRm] at hm
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_add, zero_sub, norm_neg,
        smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t_pos.le] at hp hm
      have htri : 2 ≤ ‖1 + ((1 - t : ℝ) : ℂ) * b 0‖ + ‖1 - ((1 - t : ℝ) : ℂ) * b 0‖ := by
        have h := norm_add_le (1 + ((1 - t : ℝ) : ℂ) * b 0) (1 - ((1 - t : ℝ) : ℂ) * b 0)
        rwa [show (1 + ((1 - t : ℝ) : ℂ) * b 0) + (1 - ((1 - t : ℝ) : ℂ) * b 0) = 2 by ring,
          show ‖(2 : ℂ)‖ = 2 by norm_num] at h
      have h0 : ‖b 2‖ ≤ 0 := by nlinarith
      exact norm_le_zero_iff.mp h0
  let W₂₃ : Submodule ℂ (Fin 3 → ℂ) :=
    LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0)
  have hW₂₃_dim : Module.finrank ℂ W₂₃ = 2 := by
    let e : (Fin 2 → ℂ) ≃ₗ[ℂ] W₂₃ :=
      { toFun := fun c ↦ ⟨![0, c 0, c 1], rfl⟩
        invFun := fun z ↦ ![z.1 1, z.1 2]
        map_add' := fun _ _ ↦ Subtype.ext (fin3_eq' (by simp) (by simp) (by simp))
        map_smul' := fun _ _ ↦ Subtype.ext (fin3_eq' (by simp) (by simp) (by simp))
        left_inv := fun c ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun z ↦ Subtype.ext (fin3_eq' (z.2 : z.1 0 = 0).symm rfl rfl) }
    exact e.finrank_eq.symm.trans (Module.finrank_fin_fun ℂ)
  have hinf_pos : 0 < Module.finrank ℂ ↥(V ⊓ W₂₃) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W₂₃
    have hsup : Module.finrank ℂ ↥(V ⊔ W₂₃) ≤ 3 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)
    omega
  obtain ⟨v, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hinf_pos
  have hv_V : v.1 ∈ V := v.2.1
  have hv0 : v.1 0 = 0 := v.2.2
  have hv2_ne : v.1 2 ≠ 0 := fun hv2 ↦ hV_ne <| by
    have hv1_ne : v.1 1 ≠ 0 := fun hv1 ↦ hv_ne (Subtype.ext (fin3_eq' hv0 hv1 hv2))
    have he1_V : (![0, 1, 0] : Fin 3 → ℂ) ∈ V := by
      have hv_eq : (v.1 1)⁻¹ • v.1 = ![0, 1, 0] :=
        fin3_eq' (by simp [hv0]) (inv_mul_cancel₀ hv1_ne) (by simp [hv2])
      exact hv_eq ▸ V.smul_mem (v.1 1)⁻¹ hv_V
    have he0_V : (![1, 0, 0] : Fin 3 → ℂ) ∈ V := by
      have hd : (![1, 0, 0] : Fin 3 → ℂ) = ![1, (t : ℂ), 0] - (t : ℂ) • ![0, 1, 0] :=
        fin3_eq' (by simp) (by simp) (by simp)
      exact hd ▸ V.sub_mem ht_mem (V.smul_mem (t : ℂ) he1_V)
    have hle : tetrablockPlaneSubspace ≤ V := fun z hz ↦ by
      have hd : z = z 0 • ![1, 0, 0] + z 1 • ![0, 1, 0] :=
        fin3_eq' (by simp) (by simp) (by simp [mem_tetrablockPlaneSubspace_iff.mp hz])
      exact hd ▸ V.add_mem (V.smul_mem _ he0_V) (V.smul_mem _ he1_V)
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (finrank_tetrablockPlaneSubspace.trans hV_dim.symm)).symm
  let c : Fin 3 → ℂ := R ![0, 0, 1]
  have hv_decomp : v.1 = v.1 1 • ![0, 1, 0] + v.1 2 • ![0, 0, 1] :=
    fin3_eq' (by simp [hv0]) (by simp) (by simp)
  have hRv : v.1 = v.1 1 • b + v.1 2 • c := by
    have h := (hfix_iff v.1).mpr hv_V
    conv_lhs at h => rw [hv_decomp, map_add, map_smul, map_smul]
    exact h.symm
  have hc2 : c 2 = 1 := by
    have h2 := congrFun hRv 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb2, mul_zero, zero_add] at h2
    exact mul_left_cancel₀ hv2_ne (h2.symm.trans (mul_one _).symm)
  have he2_K : (![0, 0, 1] : Fin 3 → ℂ) ∈ tetrablockClosedIndicatrix := by
    rw [mem_tetrablockClosedIndicatrix_iff]; norm_num
  have hcK : max (‖c 0‖ + ‖c 2‖) (‖c 1‖ + ‖c 2‖) ≤ 1 :=
    mem_tetrablockClosedIndicatrix_iff.mp (hR.1 he2_K)
  rw [hc2, norm_one] at hcK
  have hc0 : c 0 = 0 :=
    norm_le_zero_iff.mp (by linarith [(le_max_left _ _).trans hcK, norm_nonneg (c 0)])
  have hc1 : c 1 = 0 :=
    norm_le_zero_iff.mp (by linarith [(le_max_right _ _).trans hcK, norm_nonneg (c 1)])
  have he2_V : (![0, 0, 1] : Fin 3 → ℂ) ∈ V :=
    (hfix_iff ![0, 0, 1]).mp (fin3_eq' hc0 hc1 hc2)
  have hle : tetrablockSlopeSubspace t ≤ V := by
    rw [tetrablockSlopeSubspace, Submodule.span_le]
    rintro x (rfl | rfl)
    · exact he2_V
    · exact ht_mem
  exact (Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_tetrablockSlopeSubspace t).trans hV_dim.symm)).symm

private lemma eq_span_one_alpha_of_mem {V : Submodule ℂ (Fin 3 → ℂ)}
    (hV_dim : Module.finrank ℂ V = 2) (hV_ne : V ≠ tetrablockPlaneSubspace)
    {R : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}
    (hR : IsLinearRetractionOn tetrablockClosedIndicatrix R)
    (hR_im : R '' tetrablockClosedIndicatrix = (V : Set (Fin 3 → ℂ)) ∩ tetrablockClosedIndicatrix)
    {α : ℂ} (hα : ‖α‖ ≤ 1) (h1α_V : (![1, α, 0] : Fin 3 → ℂ) ∈ V) :
    V = Submodule.span ℂ ({![0, 0, 1], ![1, α, 0]} : Set (Fin 3 → ℂ)) := by
  have hscale_K : ∀ {ω : ℂ} (hω : ‖ω‖ = 1) (z : Fin 3 → ℂ),
      tetrablockScaleAut one_ne_zero (norm_pos_iff.mp (hω ▸ zero_lt_one)) z ∈
        tetrablockClosedIndicatrix ↔ z ∈ tetrablockClosedIndicatrix := fun {ω} hω z ↦ by
    simp [mem_tetrablockClosedIndicatrix_iff, tetrablockScaleAut_apply, hω]
  obtain ⟨ω₀, hω₀, hω₀_eq⟩ := exists_unit_phase_mul_real α
  have hω₀_ne : ω₀ ≠ 0 := norm_pos_iff.mp (hω₀ ▸ zero_lt_one)
  let ω : ℂ := ω₀⁻¹
  have hω : ‖ω‖ = 1 := by dsimp [ω]; rw [norm_inv, hω₀, inv_one]
  have hω_ne : ω ≠ 0 := inv_ne_zero hω₀_ne
  have hωα : ω * α = (‖α‖ : ℂ) := by
    conv_lhs => rw [← hω₀_eq]
    exact inv_mul_cancel_left₀ hω₀_ne (‖α‖ : ℂ)
  let S := tetrablockScaleAut one_ne_zero hω_ne
  let V' : Submodule ℂ (Fin 3 → ℂ) := Submodule.map S.toLinearEquiv.toLinearMap V
  let R' : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
    (S : _ →L[ℂ] _).comp (R.comp (S.symm : _ →L[ℂ] _))
  have hS_symm_K : ∀ z, S.symm z ∈ tetrablockClosedIndicatrix ↔
      z ∈ tetrablockClosedIndicatrix := fun z ↦ by
    rw [← hscale_K hω (S.symm z), S.apply_symm_apply]
  have hR' : IsLinearRetractionOn tetrablockClosedIndicatrix R' :=
    ⟨fun z hz ↦ (hscale_K hω _).mpr (hR.1 ((hS_symm_K z).mpr hz)),
      fun z hz ↦ by dsimp [R']; rw [S.symm_apply_apply, hR.2 (S.symm z) ((hS_symm_K z).mpr hz)]⟩
  have hR'_im : R' '' tetrablockClosedIndicatrix =
      (V' : Set (Fin 3 → ℂ)) ∩ tetrablockClosedIndicatrix := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, rfl⟩
      have hRw : R (S.symm w) ∈ (V : Set _) ∩ tetrablockClosedIndicatrix :=
        hR_im ▸ mem_image_of_mem R ((hS_symm_K w).mpr hw)
      exact ⟨⟨R (S.symm w), hRw.1, rfl⟩, (hscale_K hω _).mpr hRw.2⟩
    · rintro ⟨⟨v₀, hv₀, rfl⟩, hzK⟩
      have hv₀_im : v₀ ∈ R '' tetrablockClosedIndicatrix := by
        rw [hR_im]; exact ⟨hv₀, (hscale_K hω v₀).mp hzK⟩
      rcases hv₀_im with ⟨w₀, hw₀, rfl⟩
      exact ⟨S w₀, (hscale_K hω w₀).mpr hw₀, by dsimp [R']; rw [S.symm_apply_apply]⟩
  have hV'_dim : Module.finrank ℂ V' = 2 := (S.toLinearEquiv.finrank_map_eq V).trans hV_dim
  have hV'_ne : V' ≠ tetrablockPlaneSubspace := fun heq ↦ hV_ne <| by
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hSz : S z ∈ tetrablockPlaneSubspace := heq ▸ ⟨z, hz, rfl⟩
      rw [mem_tetrablockPlaneSubspace_iff] at hSz ⊢
      simp only [S, tetrablockScaleAut_apply, one_mul, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_eq_zero] at hSz
      exact hSz.resolve_left hω_ne
    · have hSz : S z ∈ V' := by
        rw [heq, mem_tetrablockPlaneSubspace_iff]
        simp [S, mem_tetrablockPlaneSubspace_iff.mp hz]
      rcases hSz with ⟨v₀, hv₀, hv₀_eq⟩
      rwa [← S.injective hv₀_eq]
  have ht_mem : (![1, (‖α‖ : ℂ), 0] : Fin 3 → ℂ) ∈ V' :=
    ⟨![1, α, 0], h1α_V, fin3_eq' (by simp [S]) (by simp [S, hωα]) (by simp [S])⟩
  have hV'_eq := eq_slopeSubspace_of_normalized hV'_dim hV'_ne hR' hR'_im ⟨norm_nonneg α, hα⟩ ht_mem
  ext z
  have hz_iff : z ∈ V ↔ S z ∈ V' :=
    ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨v₀, hv₀, h⟩ ↦ S.injective h ▸ hv₀⟩
  rw [hz_iff, hV'_eq, mem_tetrablockSlopeSubspace_iff, Submodule.mem_span_pair]
  simp only [S, tetrablockScaleAut_apply, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun h ↦ ⟨z 2, z 0, fin3_eq' (by simp) ?_ (by simp)⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      smul_eq_mul, mul_zero, zero_add]
    exact (mul_left_cancel₀ hω_ne (by linear_combination h - z 0 * hωα)).symm
  · rintro ⟨c₁, c₂, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_zero, mul_one, zero_add]
    linear_combination c₂ * hωα

/-- **Lemma 4.4 (`\label{linret}`, `main.tex:775–777`)**: let $V \subseteq \mathbb{C}^3$ be a
two-dimensional $\mathbb{C}$-linear subspace and let $R : K \to V \cap K$ be a linear retraction on
$K = \overline{I_{\mathbb{E}}(0)}$. Then $V$ is either $\mathbb{C}^2 \times \{0\}$,
$\mathrm{span}_{\mathbb{C}}\{(0, 0, 1), (1, \alpha, 0)\}$ for some $\|\alpha\| \le 1$, or
$\mathrm{span}_{\mathbb{C}}\{(0, 0, 1), (\alpha, 1, 0)\}$ for some $\|\alpha\| \le 1$. -/
theorem tetrablock_closedIndicatrix_linearRetract_subspace {V : Submodule ℂ (Fin 3 → ℂ)}
    (hV_dim : Module.finrank ℂ V = 2) {R : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}
    (hR : IsLinearRetractionOn tetrablockClosedIndicatrix R)
    (hR_im : R '' tetrablockClosedIndicatrix = (V : Set (Fin 3 → ℂ)) ∩ tetrablockClosedIndicatrix) :
    V = tetrablockPlaneSubspace ∨
      (∃ α : ℂ, ‖α‖ ≤ 1 ∧ V = Submodule.span ℂ ({![0, 0, 1], ![1, α, 0]} : Set (Fin 3 → ℂ))) ∨
      (∃ α : ℂ, ‖α‖ ≤ 1 ∧ V = Submodule.span ℂ ({![0, 0, 1], ![α, 1, 0]} : Set (Fin 3 → ℂ))) := by
  by_cases hV_eq : V = tetrablockPlaneSubspace
  · exact Or.inl hV_eq
  · refine Or.inr ?_
    have hinf_pos : 0 < Module.finrank ℂ ↥(V ⊓ tetrablockPlaneSubspace) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq V tetrablockPlaneSubspace
      have hsup : Module.finrank ℂ ↥(V ⊔ tetrablockPlaneSubspace) ≤ 3 :=
        (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)
      have hp := finrank_tetrablockPlaneSubspace
      omega
    obtain ⟨u, hu_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hinf_pos
    have hu_V : u.1 ∈ V := u.2.1
    have hu2 : u.1 2 = 0 := u.2.2
    rcases le_total ‖u.1 1‖ ‖u.1 0‖ with hle | hle
    · left
      have hu0_ne : u.1 0 ≠ 0 := fun h0 ↦ hu_ne <| Subtype.ext <| fin3_eq' h0
        (norm_le_zero_iff.mp (hle.trans (by simp [h0]))) hu2
      let α : ℂ := u.1 1 / u.1 0
      have hα : ‖α‖ ≤ 1 := by
        dsimp [α]; rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hu0_ne)).mpr hle
      have h1α_V : (![1, α, 0] : Fin 3 → ℂ) ∈ V := by
        have heq : (u.1 0)⁻¹ • u.1 = ![1, α, 0] :=
          fin3_eq' (inv_mul_cancel₀ hu0_ne) (div_eq_inv_mul _ _).symm (by simp [hu2])
        exact heq ▸ V.smul_mem (u.1 0)⁻¹ hu_V
      exact ⟨α, hα, eq_span_one_alpha_of_mem hV_dim hV_eq hR hR_im hα h1α_V⟩
    · right
      let W := Submodule.map tetrablockSwapAut.toLinearEquiv.toLinearMap V
      let R_swap : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
        (tetrablockSwapAut : _ →L[ℂ] _).comp (R.comp (tetrablockSwapAut : _ →L[ℂ] _))
      have hswap_K : ∀ z, tetrablockSwapAut z ∈ tetrablockClosedIndicatrix ↔
          z ∈ tetrablockClosedIndicatrix := fun z ↦ by
        simp [mem_tetrablockClosedIndicatrix_iff, max_comm]
      have hR_swap : IsLinearRetractionOn tetrablockClosedIndicatrix R_swap :=
        ⟨fun z hz ↦ (hswap_K _).mpr (hR.1 ((hswap_K z).mpr hz)),
          fun z hz ↦ by
            change tetrablockSwapAut (R (tetrablockSwapAut
              (tetrablockSwapAut (R (tetrablockSwapAut z))))) =
              tetrablockSwapAut (R (tetrablockSwapAut z))
            have hinv : tetrablockSwapAut (tetrablockSwapAut (R (tetrablockSwapAut z))) =
                R (tetrablockSwapAut z) := fin3_eq' rfl rfl rfl
            rw [hinv, hR.2 _ ((hswap_K z).mpr hz)]⟩
      have hR_swap_im : R_swap '' tetrablockClosedIndicatrix =
          (W : Set (Fin 3 → ℂ)) ∩ tetrablockClosedIndicatrix := by
        ext z
        refine ⟨?_, ?_⟩
        · rintro ⟨w, hw, rfl⟩
          have hRw : R (tetrablockSwapAut w) ∈ (V : Set _) ∩ tetrablockClosedIndicatrix :=
            hR_im ▸ mem_image_of_mem R ((hswap_K w).mpr hw)
          exact ⟨⟨R (tetrablockSwapAut w), hRw.1, rfl⟩, (hswap_K _).mpr hRw.2⟩
        · rintro ⟨⟨v₀, hv₀, rfl⟩, hzK⟩
          have hv₀_im : v₀ ∈ R '' tetrablockClosedIndicatrix := by
            rw [hR_im]; exact ⟨hv₀, (hswap_K v₀).mp hzK⟩
          rcases hv₀_im with ⟨w₀, hw₀, rfl⟩
          refine ⟨tetrablockSwapAut w₀, (hswap_K w₀).mpr hw₀, ?_⟩
          change tetrablockSwapAut (R (tetrablockSwapAut (tetrablockSwapAut w₀))) =
            tetrablockSwapAut (R w₀)
          have hinv : tetrablockSwapAut (tetrablockSwapAut w₀) = w₀ := fin3_eq' rfl rfl rfl
          rw [hinv]
      have hW_dim : Module.finrank ℂ W = 2 :=
        (tetrablockSwapAut.toLinearEquiv.finrank_map_eq V).trans hV_dim
      have hW_ne : W ≠ tetrablockPlaneSubspace := fun heq ↦ hV_eq <| by
        ext z
        refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · have hsz : tetrablockSwapAut z ∈ tetrablockPlaneSubspace := heq ▸ ⟨z, hz, rfl⟩
          simpa [mem_tetrablockPlaneSubspace_iff] using hsz
        · have hsz : tetrablockSwapAut z ∈ W := by
            rw [heq, mem_tetrablockPlaneSubspace_iff]
            exact mem_tetrablockPlaneSubspace_iff.mp hz
          rcases hsz with ⟨v₀, hv₀, h⟩
          rwa [← tetrablockSwapAut.injective h]
      have hu1_ne : u.1 1 ≠ 0 := fun h1 ↦ hu_ne <| Subtype.ext <| fin3_eq'
        (norm_le_zero_iff.mp (hle.trans (by simp [h1]))) h1 hu2
      let α : ℂ := u.1 0 / u.1 1
      have hα : ‖α‖ ≤ 1 := by
        dsimp [α]; rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hu1_ne)).mpr hle
      have h1α_W : (![1, α, 0] : Fin 3 → ℂ) ∈ W := by
        refine ⟨(u.1 1)⁻¹ • u.1, V.smul_mem _ hu_V, ?_⟩
        exact fin3_eq' (inv_mul_cancel₀ hu1_ne) (div_eq_inv_mul _ _).symm (by simp [hu2])
      have hW_eq := eq_span_one_alpha_of_mem hW_dim hW_ne hR_swap hR_swap_im hα h1α_W
      refine ⟨α, hα, ?_⟩
      ext z
      have hz_iff : z ∈ V ↔ tetrablockSwapAut z ∈ W :=
        ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨v₀, hv₀, h⟩ ↦ tetrablockSwapAut.injective h ▸ hv₀⟩
      rw [hz_iff, hW_eq, Submodule.mem_span_pair, Submodule.mem_span_pair]
      refine ⟨?_, ?_⟩
      · rintro ⟨c₁, c₂, hc⟩
        exact ⟨c₁, c₂, fin3_eq' (congrFun hc 1) (congrFun hc 0) (congrFun hc 2)⟩
      · rintro ⟨c₁, c₂, rfl⟩
        exact ⟨c₁, c₂, fin3_eq' (by simp) (by simp) (by simp)⟩

/-- Every continuous $\mathbb{C}$-linear retraction on `kobayashiIndicatrix tetrablock 0` onto
`(V : Set _) ∩ kobayashiIndicatrix tetrablock 0` extends to a linear retraction on
`tetrablockClosedIndicatrix` onto `(V : Set _) ∩ tetrablockClosedIndicatrix`. -/
theorem isLinearRetractionOn_closedIndicatrix_of_openIndicatrix {V : Submodule ℂ (Fin 3 → ℂ)}
    {R : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}
    (hR : IsLinearRetractionOn (kobayashiIndicatrix tetrablock 0) R)
    (hR_im : R '' kobayashiIndicatrix tetrablock 0 =
      (V : Set (Fin 3 → ℂ)) ∩ kobayashiIndicatrix tetrablock 0) :
    IsLinearRetractionOn tetrablockClosedIndicatrix R ∧
      R '' tetrablockClosedIndicatrix =
        (V : Set (Fin 3 → ℂ)) ∩ tetrablockClosedIndicatrix := by
  have hmaps_K : MapsTo R tetrablockClosedIndicatrix tetrablockClosedIndicatrix := by
    rw [← closure_kobayashiIndicatrix_tetrablock_zero]
    exact hR.1.closure R.continuous
  have h0_ind : (0 : Fin 3 → ℂ) ∈ kobayashiIndicatrix tetrablock 0 := by
    rw [kobayashiIndicatrix_tetrablock_zero]; norm_num
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.mp isOpen_kobayashiIndicatrix_tetrablock_zero 0 h0_ind
  have hscale : ∀ v : Fin 3 → ℂ, ∃ c : ℝ, 0 < c ∧
      ((c : ℂ) • v) ∈ kobayashiIndicatrix tetrablock 0 := fun v ↦ by
    let c : ℝ := δ / (2 * (‖v‖ + 1))
    have hc_pos : 0 < c := by positivity
    refine ⟨c, hc_pos, hball ?_⟩
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    dsimp [c]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hidem_all : ∀ v : Fin 3 → ℂ, R (R v) = R v := fun v ↦ by
    obtain ⟨c, hc_pos, hcv⟩ := hscale v
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have h := hR.2 ((c : ℂ) • v) hcv
    rw [map_smul, map_smul] at h
    exact smul_right_injective _ hc_ne h
  refine ⟨⟨hmaps_K, fun z _ ↦ hidem_all z⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hzK, rfl⟩
    obtain ⟨c, hc_pos, hcz⟩ := hscale z
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hRcz : R ((c : ℂ) • z) ∈ (V : Set _) ∩ kobayashiIndicatrix tetrablock 0 :=
      hR_im ▸ mem_image_of_mem R hcz
    have hRz_V : R z ∈ V := by
      have hm := V.smul_mem (c : ℂ)⁻¹ hRcz.1
      rwa [map_smul, inv_smul_smul₀ hc_ne] at hm
    exact ⟨hRz_V, hmaps_K hzK⟩
  · rintro z ⟨hzV, hzK⟩
    obtain ⟨c, hc_pos, hcz⟩ := hscale z
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hcz_im : ((c : ℂ) • z) ∈ R '' kobayashiIndicatrix tetrablock 0 := by
      rw [hR_im]; exact ⟨V.smul_mem _ hzV, hcz⟩
    rcases hcz_im with ⟨w, hw, hw_eq⟩
    have hfix : R ((c : ℂ) • z) = (c : ℂ) • z := by rw [← hw_eq, hR.2 w hw]
    rw [map_smul] at hfix
    exact ⟨z, hzK, smul_right_injective _ hc_ne hfix⟩

/-- **Remark 4.5, Part 1 (`main.tex:816`)**: `tetrablockPlaneRetraction` is a linear retraction on
`kobayashiIndicatrix tetrablock 0` onto `𝔻² × {0}`. -/
theorem isLinearRetractionOn_tetrablockPlaneRetraction :
    IsLinearRetractionOn (kobayashiIndicatrix tetrablock 0) tetrablockPlaneRetraction ∧
      tetrablockPlaneRetraction '' kobayashiIndicatrix tetrablock 0 =
        (tetrablockPlaneSubspace : Set (Fin 3 → ℂ)) ∩ kobayashiIndicatrix tetrablock 0 := by
  have hmaps : MapsTo tetrablockPlaneRetraction (kobayashiIndicatrix tetrablock 0)
      (kobayashiIndicatrix tetrablock 0) := fun z hz ↦ by
    rw [kobayashiIndicatrix_tetrablock_zero, Set.mem_ofPred_eq] at hz ⊢
    simp only [tetrablockPlaneRetraction_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_zero, add_zero]
    exact max_lt ((le_add_of_nonneg_right (norm_nonneg _)).trans_lt ((le_max_left _ _).trans_lt hz))
      ((le_add_of_nonneg_right (norm_nonneg _)).trans_lt ((le_max_right _ _).trans_lt hz))
  refine ⟨⟨hmaps, fun z _ ↦ fin3_eq' rfl rfl rfl⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨by simp [tetrablockPlaneRetraction_apply], hmaps hz⟩
  · rintro z ⟨hzV, hz⟩
    exact ⟨z, hz, fin3_eq' rfl rfl (mem_tetrablockPlaneSubspace_iff.mp hzV).symm⟩

/-- **Remark 4.5, Part 2 (`main.tex:817`)**: for every $t \in [0, 1]$,
`tetrablockSlopeRetraction t` is a linear retraction on `kobayashiIndicatrix tetrablock 0` onto
`V_t = (tetrablockSlopeSubspace t : Set _) ∩ kobayashiIndicatrix tetrablock 0`. -/
theorem isLinearRetractionOn_tetrablockSlopeRetraction {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLinearRetractionOn (kobayashiIndicatrix tetrablock 0) (tetrablockSlopeRetraction t) ∧
      tetrablockSlopeRetraction t '' kobayashiIndicatrix tetrablock 0 =
        (tetrablockSlopeSubspace t : Set (Fin 3 → ℂ)) ∩ kobayashiIndicatrix tetrablock 0 := by
  have hmaps : MapsTo (tetrablockSlopeRetraction t) (kobayashiIndicatrix tetrablock 0)
      (kobayashiIndicatrix tetrablock 0) := fun z hz ↦ by
    rw [kobayashiIndicatrix_tetrablock_zero, Set.mem_ofPred_eq] at hz ⊢
    simp only [tetrablockSlopeRetraction_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    have h02 : ‖z 0‖ + ‖z 2‖ < 1 := (le_max_left _ _).trans_lt hz
    exact max_lt h02 (by nlinarith [ht.2, norm_nonneg (z 0)])
  refine ⟨⟨hmaps, fun z _ ↦ fin3_eq' rfl rfl rfl⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨mem_tetrablockSlopeSubspace_iff.mpr rfl, hmaps hz⟩
  · rintro z ⟨hzV, hz⟩
    exact ⟨z, hz, fin3_eq' rfl (mem_tetrablockSlopeSubspace_iff.mp hzV).symm rfl⟩

/-- **Remark 4.5 (`main.tex:808–819`)**: every two-dimensional linear retract
$(V : \mathrm{Set}\,\mathbb{C}^3) \cap I_{\mathbb{E}}(0)$ of $I_{\mathbb{E}}(0)$ is mapped by a
$\mathbb{C}$-linear automorphism $L$ of $\mathbb{E}$ onto either $\mathbb{D}^2 \times \{0\}$
(`(tetrablockPlaneSubspace : Set _) ∩ kobayashiIndicatrix tetrablock 0`) or $V_t$
(`(tetrablockSlopeSubspace t : Set _) ∩ kobayashiIndicatrix tetrablock 0`) for some
$t \in [0, 1]$. -/
theorem tetrablock_indicatrix_linearRetract_up_to_linearAut {V : Submodule ℂ (Fin 3 → ℂ)}
    (hV_dim : Module.finrank ℂ V = 2)
    (hret : IsLinearRetractOn (kobayashiIndicatrix tetrablock 0)
      ((V : Set (Fin 3 → ℂ)) ∩ kobayashiIndicatrix tetrablock 0)) :
    ∃ L : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ),
      (∀ z, L z ∈ tetrablock ↔ z ∈ tetrablock) ∧
      (Submodule.map L.toLinearEquiv.toLinearMap V = tetrablockPlaneSubspace ∨
        ∃ t ∈ Icc (0 : ℝ) 1,
          Submodule.map L.toLinearEquiv.toLinearMap V = tetrablockSlopeSubspace t) := by
  obtain ⟨R, hR, hR_im⟩ := hret
  obtain ⟨hRK, hRK_im⟩ := isLinearRetractionOn_closedIndicatrix_of_openIndicatrix hR hR_im
  rcases tetrablock_closedIndicatrix_linearRetract_subspace hV_dim hRK hRK_im with
    rfl | ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩
  · refine ⟨ContinuousLinearEquiv.refl ℂ (Fin 3 → ℂ), fun _ ↦ Iff.rfl, Or.inl ?_⟩
    ext z; simp
  · obtain ⟨ω₀, hω₀, hω₀_eq⟩ := exists_unit_phase_mul_real α
    have hω₀_ne : ω₀ ≠ 0 := norm_pos_iff.mp (hω₀ ▸ zero_lt_one)
    let ω : ℂ := ω₀⁻¹
    have hω : ‖ω‖ = 1 := by simp [ω, hω₀]
    have hω_ne : ω ≠ 0 := inv_ne_zero hω₀_ne
    have hωα : ω * α = (‖α‖ : ℂ) := by
      conv_lhs => rw [← hω₀_eq]
      exact inv_mul_cancel_left₀ hω₀_ne (‖α‖ : ℂ)
    let L := tetrablockScaleAut one_ne_zero hω_ne
    refine ⟨L, fun _ ↦ tetrablockScaleAut_mem_tetrablock_iff norm_one hω,
      Or.inr ⟨‖α‖, ⟨norm_nonneg α, hα⟩, ?_⟩⟩
    ext z; rw [mem_tetrablockSlopeSubspace_iff]
    simp only [Submodule.mem_map, Submodule.mem_span_pair, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv]
    refine ⟨?_, fun hz ↦ ⟨(ω⁻¹ * z 2) • ![0, 0, 1] + z 0 • ![1, α, 0],
      ⟨ω⁻¹ * z 2, z 0, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨c₁, c₂, rfl⟩, rfl⟩
      simp only [L, tetrablockScaleAut_apply, one_mul, Pi.add_apply, Pi.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero, mul_one, zero_add]
      linear_combination c₂ * hωα
    · refine fin3_eq' (by simp [L, tetrablockScaleAut_apply]) ?_ ?_
      · simp only [L, tetrablockScaleAut_apply, one_mul, Pi.add_apply, Pi.smul_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, mul_zero, zero_add]
        linear_combination z 0 * hωα - hz
      · simp [L, tetrablockScaleAut_apply, mul_inv_cancel_left₀ hω_ne]
  · obtain ⟨ω₀, hω₀, hω₀_eq⟩ := exists_unit_phase_mul_real α
    have hω₀_ne : ω₀ ≠ 0 := norm_pos_iff.mp (hω₀ ▸ zero_lt_one)
    let ω : ℂ := ω₀⁻¹
    have hω : ‖ω‖ = 1 := by simp [ω, hω₀]
    have hω_ne : ω ≠ 0 := inv_ne_zero hω₀_ne
    have hωα : ω * α = (‖α‖ : ℂ) := by
      conv_lhs => rw [← hω₀_eq]
      exact inv_mul_cancel_left₀ hω₀_ne (‖α‖ : ℂ)
    let S := tetrablockScaleAut one_ne_zero hω_ne
    let L := tetrablockSwapAut.trans S
    refine ⟨L, fun z ↦ (tetrablockScaleAut_mem_tetrablock_iff norm_one hω).trans
      tetrablockSwapAut_mem_tetrablock_iff, Or.inr ⟨‖α‖, ⟨norm_nonneg α, hα⟩, ?_⟩⟩
    ext z; rw [mem_tetrablockSlopeSubspace_iff]
    simp only [Submodule.mem_map, Submodule.mem_span_pair, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv]
    refine ⟨?_, fun hz ↦ ⟨(ω⁻¹ * z 2) • ![0, 0, 1] + z 0 • ![α, 1, 0],
      ⟨ω⁻¹ * z 2, z 0, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨c₁, c₂, rfl⟩, rfl⟩
      simp only [L, S, ContinuousLinearEquiv.trans_apply, tetrablockScaleAut_apply,
        tetrablockSwapAut_apply, one_mul, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, mul_zero, mul_one, zero_add]
      linear_combination c₂ * hωα
    · refine fin3_eq' (by simp [L, S, tetrablockScaleAut_apply, tetrablockSwapAut_apply]) ?_ ?_
      · simp only [L, S, ContinuousLinearEquiv.trans_apply, tetrablockScaleAut_apply,
          tetrablockSwapAut_apply, one_mul, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, smul_eq_mul, mul_zero, zero_add]
        linear_combination z 0 * hωα - hz
      · simp [L, S, tetrablockScaleAut_apply, tetrablockSwapAut_apply,
          mul_inv_cancel_left₀ hω_ne]

/-- **Uniqueness of the linear retraction onto $V_t$ for $t \in [0, 1)$ (`main.tex:827`)**: if
$0 \le t < 1$ and $R$ is any continuous $\mathbb{C}$-linear retraction on
`kobayashiIndicatrix tetrablock 0` with image
`(tetrablockSlopeSubspace t : Set _) ∩ kobayashiIndicatrix tetrablock 0`, then
$R = \mathrm{tetrablockSlopeRetraction}\,t$. -/
theorem eq_tetrablockSlopeRetraction_of_lt_one {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    {R : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}
    (hR : IsLinearRetractionOn (kobayashiIndicatrix tetrablock 0) R)
    (hR_im : R '' kobayashiIndicatrix tetrablock 0 =
      (tetrablockSlopeSubspace t : Set (Fin 3 → ℂ)) ∩ kobayashiIndicatrix tetrablock 0) :
    R = tetrablockSlopeRetraction t := by
  obtain ⟨hRK, hRK_im⟩ := isLinearRetractionOn_closedIndicatrix_of_openIndicatrix hR hR_im
  obtain ⟨hidem, hfix_iff⟩ := closedIndicatrix_retraction_global hRK hRK_im
  have hRt : R ![1, (t : ℂ), 0] = ![1, (t : ℂ), 0] :=
    (hfix_iff _).mpr (mem_tetrablockSlopeSubspace_iff.mpr (by simp))
  have he2 : R ![0, 0, 1] = ![0, 0, 1] :=
    (hfix_iff _).mpr (mem_tetrablockSlopeSubspace_iff.mpr (by simp))
  let b : Fin 3 → ℂ := R ![0, 1, 0]
  have hb_V : b ∈ tetrablockSlopeSubspace t := (hfix_iff b).mp (hidem ![0, 1, 0])
  have hb1 : b 1 = (t : ℂ) * b 0 := mem_tetrablockSlopeSubspace_iff.mp hb_V
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hz_plus : (![1, 1, 0] : Fin 3 → ℂ) ∈ tetrablockClosedIndicatrix := by
    rw [mem_tetrablockClosedIndicatrix_iff]; norm_num
  have hz_minus : (![1, ((2 * t - 1 : ℝ) : ℂ), 0] : Fin 3 → ℂ) ∈ tetrablockClosedIndicatrix := by
    rw [mem_tetrablockClosedIndicatrix_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, norm_one, norm_zero, add_zero, Complex.norm_real, Real.norm_eq_abs]
    exact max_le le_rfl (abs_le.mpr ⟨by linarith [ht.1], by linarith⟩)
  have hRp : R ![1, 1, 0] = ![1, (t : ℂ), 0] + ((1 - t : ℝ) : ℂ) • b := by
    have hd : (![1, 1, 0] : Fin 3 → ℂ) = ![1, (t : ℂ), 0] + ((1 - t : ℝ) : ℂ) • ![0, 1, 0] :=
      fin3_eq' (by simp) (by simp) (by simp)
    rw [hd, map_add, map_smul, hRt]
  have hRm : R ![1, ((2 * t - 1 : ℝ) : ℂ), 0] =
      ![1, (t : ℂ), 0] - ((1 - t : ℝ) : ℂ) • b := by
    have hd : (![1, ((2 * t - 1 : ℝ) : ℂ), 0] : Fin 3 → ℂ) =
        ![1, (t : ℂ), 0] - ((1 - t : ℝ) : ℂ) • ![0, 1, 0] :=
      fin3_eq' (by simp) (by simp; ring) (by simp)
    rw [hd, map_sub, map_smul, hRt]
  have hp := (le_max_left _ _).trans (mem_tetrablockClosedIndicatrix_iff.mp (hRK.1 hz_plus))
  have hm := (le_max_left _ _).trans (mem_tetrablockClosedIndicatrix_iff.mp (hRK.1 hz_minus))
  rw [hRp] at hp; rw [hRm] at hm
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, zero_add, zero_sub, norm_neg, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg h1t_pos.le] at hp hm
  let x : ℂ := ((1 - t : ℝ) : ℂ) * b 0
  have h2_nn : 0 ≤ (1 - t) * ‖b 2‖ := mul_nonneg h1t_pos.le (norm_nonneg (b 2))
  have hp1 : ‖1 + x‖ ≤ 1 := by change ‖1 + x‖ + _ ≤ 1 at hp; linarith
  have hm1 : ‖1 - x‖ ≤ 1 := by change ‖1 - x‖ + _ ≤ 1 at hm; linarith
  have hpar : 2 + 2 * ‖x‖ ^ 2 = ‖1 + x‖ ^ 2 + ‖1 - x‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]; ring
  have hx0 : x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by nlinarith [norm_nonneg (1 + x), norm_nonneg (1 - x)]) (sq_nonneg _)))
  have hb0 : b 0 = 0 :=
    (mul_eq_zero.mp hx0).resolve_left (Complex.ofReal_ne_zero.mpr h1t_pos.ne')
  have hb2 : b 2 = 0 := by
    change ‖1 + x‖ + (1 - t) * ‖b 2‖ ≤ 1 at hp
    rw [hx0, add_zero, norm_one] at hp; exact norm_le_zero_iff.mp (by nlinarith)
  have hb_zero : b = 0 := fin3_eq' hb0 (by rw [hb1, hb0, mul_zero]; rfl) hb2
  have he0 : R ![1, 0, 0] = ![1, (t : ℂ), 0] := by
    have hd : (![1, 0, 0] : Fin 3 → ℂ) = ![1, (t : ℂ), 0] - (t : ℂ) • ![0, 1, 0] :=
      fin3_eq' (by simp) (by simp) (by simp)
    rw [hd, map_sub, map_smul, hRt]
    change ![1, (t : ℂ), 0] - (t : ℂ) • b = ![1, (t : ℂ), 0]; rw [hb_zero, smul_zero, sub_zero]
  apply ContinuousLinearMap.ext; intro z
  conv_lhs => rw [show z = z 0 • ![1, 0, 0] + z 1 • ![0, 1, 0] + z 2 • ![0, 0, 1] from
    fin3_eq' (by simp) (by simp) (by simp)]
  rw [map_add, map_add, map_smul, map_smul, map_smul, he0, show R ![0, 1, 0] = b from rfl,
    hb_zero, he2]
  exact fin3_eq' (by simp) (by simp [mul_comm]) (by simp)

end LinearRetractsIndicatrix

end Papers.arxiv_2406_18396
