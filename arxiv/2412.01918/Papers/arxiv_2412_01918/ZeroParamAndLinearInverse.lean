module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Jerome, "Linear Reduction and
   Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains",
   arXiv:2412.01918 (v1), https://arxiv.org/abs/2412.01918. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_2412_01918.ConvexDirichletIso
public import Papers.arxiv_2412_01918.ConvexDirichletRegularity
public import Papers.arxiv_2412_01918.DriftDiffusionMap
public import Papers.arxiv_2412_01918.NarrowConvexSobolev

import Papers.arxiv_2412_01918.MonotoneSurjectivity
import PaperLib.Analysis.Sobolev.Duality.Riesz
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Zero-Parameter Solvability on Narrow Convex Domains

This module formalizes Section 3.2 (`Proposition 3.1`, eq. `(13)`) of Joseph W. Jerome,
*Linear Reduction and Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex
Domains* (`arXiv:2412.01918v1`), under standard Lean axioms:

* `zeroParamWidthThreshold`, `zeroParamWidthThreshold_pos`, and `sq_zeroParamWidthThreshold`: the
  explicit width threshold
  $d_0 = \sqrt{\frac{4}{\|D\|_{L^\infty} + \|a_u\|_{L^\infty}} \min(d_n/c_n, d_p/c_p)}$
  (eq. `(13)`).
* `dirichletLaplacianCLEOfBounded` and `dirichletLaplacianCLEOfBounded_apply`: the continuous
  linear isomorphism $-\Delta_D : H^1_0(\Omega) \simeqL[ℝ] H^{-1}(\Omega)$ on any bounded open
  subset $\Omega \subset \mathbb{R}^N$ ($N \in \{2, 3\}$).
* `existsUnique_zeroParam_solution`: unique existence of $h_0 \in \mathcal{H}$ solving
  $F(h_0, 0) = 0$ when $\Omega$ has width $d < d_0$ (`Proposition 3.1`), proved by decoupling into
  $-\Delta \rho_0 = D + \Delta a_u$ (`convexDirichletLaplacianCLE`) and two coercive
  monotone-plus-strongly-continuous convection-diffusion equations in $H^1_0(\Omega)$
  (`surjective_add_monotone_stronglyContinuous`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2412_01918

/-! ### Section 1: Explicit Width Threshold $d_0$ (`Proposition 3.1`, eq. `(13)`) -/

section ZeroParamThreshold

variable {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}

/-- Explicit width threshold $d_0$ from eq. `(13)` of `Proposition 3.1`:
$$d_0^2 = \frac{4}{\|D\|_{L^\infty} + \|a_u\|_{L^\infty}}
  \min\left(\frac{d_n}{c_n}, \frac{d_p}{c_p}\right)$$
(with positive fallback $1$ in the degenerate case $\|D\|_{L^\infty} + \|a_u\|_{L^\infty} = 0$
where the drift-coercivity constraint imposes no upper bound on $d$). -/
def zeroParamWidthThreshold (P : DriftDiffusionParams N Omega) : ℝ :=
  let denom : ℝ := ‖P.D‖ +
    (eLpNorm (TauCeti.Wkp.value 2 P.au) ∞
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal
  if denom = 0 then 1
  else Real.sqrt ((4 / denom) * min (P.dn / P.cn) (P.dp / P.cp))

/-- Positivity of `zeroParamWidthThreshold P`. -/
theorem zeroParamWidthThreshold_pos (P : DriftDiffusionParams N Omega) :
    0 < zeroParamWidthThreshold P := by
  dsimp only [zeroParamWidthThreshold]
  split_ifs with h0
  · exact zero_lt_one
  · have hden_nn : 0 ≤ ‖P.D‖ +
        (eLpNorm (TauCeti.Wkp.value 2 P.au) ∞
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal :=
      add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
    have hden_pos : 0 < ‖P.D‖ +
        (eLpNorm (TauCeti.Wkp.value 2 P.au) ∞
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal :=
      lt_of_le_of_ne hden_nn (Ne.symm h0)
    have hr1 : 0 < P.dn / P.cn := div_pos P.hd_n P.hc_n
    have hr2 : 0 < P.dp / P.cp := div_pos P.hd_p P.hc_p
    have hmin : 0 < min (P.dn / P.cn) (P.dp / P.cp) := lt_min hr1 hr2
    exact Real.sqrt_pos.2 (mul_pos (div_pos (by norm_num) hden_pos) hmin)

/-- Exact squared threshold identity (eq. `(13)`) whenever
$\|D\|_{L^\infty(\Omega)} + \|a_u\|_{L^\infty(\Omega)} > 0$. -/
theorem sq_zeroParamWidthThreshold (P : DriftDiffusionParams N Omega)
    (hpos : 0 < ‖P.D‖ +
      (eLpNorm (TauCeti.Wkp.value 2 P.au) ∞
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal) :
    (zeroParamWidthThreshold P) ^ 2 =
      (4 / (‖P.D‖ +
        (eLpNorm (TauCeti.Wkp.value 2 P.au) ∞
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal)) *
        min (P.dn / P.cn) (P.dp / P.cp) := by
  dsimp only [zeroParamWidthThreshold]
  split_ifs with h0
  · exact absurd h0 hpos.ne'
  · have hr1 : 0 < P.dn / P.cn := div_pos P.hd_n P.hc_n
    have hr2 : 0 < P.dp / P.cp := div_pos P.hd_p P.hc_p
    exact Real.sq_sqrt (mul_nonneg (div_nonneg (by norm_num) hpos.le) (le_min hr1.le hr2.le))

/-- Degenerate-case identity `zeroParamWidthThreshold P = 1` when
$\|D\|_{L^\infty(\Omega)} + \|a_u\|_{L^\infty(\Omega)} = 0$. -/
theorem zeroParamWidthThreshold_eq_one (P : DriftDiffusionParams N Omega)
    (hzero : ‖P.D‖ +
      (eLpNorm (TauCeti.Wkp.value 2 P.au) ∞
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal = 0) :
    zeroParamWidthThreshold P = 1 := by
  change (if ‖P.D‖ +
      (eLpNorm (TauCeti.Wkp.value 2 P.au) ∞
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal = 0 then 1
    else Real.sqrt ((4 / _) * min (P.dn / P.cn) (P.dp / P.cp))) = 1
  exact ite_eq_left hzero

private lemma coercivity_gap_pos_of_lt_d0 (P : DriftDiffusionParams N Omega)
    {d_diff c d : ℝ} (hd_diff : 0 < d_diff) (hc : 0 < c)
    (hmin : min (P.dn / P.cn) (P.dp / P.cp) ≤ d_diff / c)
    (hd_pos : 0 < d) (hd_lt : d < zeroParamWidthThreshold P) :
    0 < d_diff - (c * d ^ 2 / 4) * ‖P.D‖ := by
  set denom : ℝ := ‖P.D‖ +
    (eLpNorm (TauCeti.Wkp.value 2 P.au) ∞
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal
  have hD_le : ‖P.D‖ ≤ denom := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hden_nn : 0 ≤ denom := (norm_nonneg _).trans hD_le
  by_cases h0 : denom = 0
  · have hD0 : ‖P.D‖ = 0 := le_antisymm (h0 ▸ hD_le) (norm_nonneg _)
    simp [hD0, hd_diff]
  · have hden_pos : 0 < denom := lt_of_le_of_ne hden_nn (Ne.symm h0)
    have hdsq : d ^ 2 < (zeroParamWidthThreshold P) ^ 2 :=
      sq_lt_sq.2 (by rwa [abs_of_pos hd_pos, abs_of_pos (zeroParamWidthThreshold_pos P)])
    rw [sq_zeroParamWidthThreshold P hden_pos] at hdsq
    have h1 : d ^ 2 < (4 / denom) * (d_diff / c) :=
      lt_of_lt_of_le hdsq (mul_le_mul_of_nonneg_left hmin (div_nonneg (by norm_num) hden_pos.le))
    have hscale : 0 < c * denom / 4 := by positivity
    have h2 : (c * denom / 4) * d ^ 2 < (c * denom / 4) * ((4 / denom) * (d_diff / c)) :=
      mul_lt_mul_of_pos_left h1 hscale
    have hcancel : (c * denom / 4) * ((4 / denom) * (d_diff / c)) = d_diff := by
      field_simp [hden_pos.ne', hc.ne']
    rw [hcancel] at h2
    have h3 : (c * d ^ 2 / 4) * ‖P.D‖ ≤ (c * denom / 4) * d ^ 2 := by
      have : (c * d ^ 2 / 4) * ‖P.D‖ ≤ (c * d ^ 2 / 4) * denom :=
        mul_le_mul_of_nonneg_left hD_le (by positivity)
      linarith [show (c * d ^ 2 / 4) * denom = (c * denom / 4) * d ^ 2 by ring]
    linarith

end ZeroParamThreshold

/-! ### Section 2: Bounded-Domain Dirichlet Laplacian Isomorphism on $H^1_0(\Omega)$ -/

section BoundedDirichletLaplacian

private lemma slab_of_isBounded_succ {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∃ R : ℝ, 0 < R ∧
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        x (0 : Fin (d + 1)) ∈ Icc (-R) R := by
  obtain ⟨R, hR, hsub⟩ := hbdd.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin (d + 1)))
  refine ⟨R, hR, fun x hx ↦ ?_⟩
  have hdist : dist (x (0 : Fin (d + 1))) 0 ≤ R :=
    (PiLp.dist_apply_le x 0 0).trans (Metric.mem_ball.1 (hsub hx)).le
  rw [Real.dist_eq, sub_zero, abs_le] at hdist
  exact hdist

private noncomputable def boundedSlabRadius {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) : ℝ :=
  Classical.choose (slab_of_isBounded_succ hbdd)

private lemma boundedSlabRadius_spec {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      x (0 : Fin (d + 1)) ∈ Icc (-boundedSlabRadius hbdd) (boundedSlabRadius hbdd) :=
  (Classical.choose_spec (slab_of_isBounded_succ hbdd)).2

/-- Continuous linear isomorphism $-\Delta_D : H^1_0(\Omega) \simeqL[ℝ] H^{-1}(\Omega)$ on any
bounded open subset $\Omega \subset \mathbb{R}^N$ ($N \in \{2, 3\}$). -/
def dirichletLaplacianCLEOfBounded {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    TauCeti.W1p0 volume Omega 2 ≃L[ℝ] StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
  match N, hN with
  | 2, _ => TauCeti.W1p0.dirichletLaplacianCLE (d := 1) (boundedSlabRadius_spec hbdd)
  | 3, _ => TauCeti.W1p0.dirichletLaplacianCLE (d := 2) (boundedSlabRadius_spec hbdd)

/-- Weak-form action of `dirichletLaplacianCLEOfBounded` against test functions in $H^1_0(\Omega)$.
-/
lemma dirichletLaplacianCLEOfBounded_apply {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (u v : TauCeti.W1p0 volume Omega 2) :
    dirichletLaplacianCLEOfBounded hN hbdd u v =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  rcases hN with rfl | rfl
  · exact TauCeti.W1p0.dirichletLaplacianCLE_apply (d := 1) (boundedSlabRadius_spec hbdd) u v
  · exact TauCeti.W1p0.dirichletLaplacianCLE_apply (d := 2) (boundedSlabRadius_spec hbdd) u v

end BoundedDirichletLaplacian

/-! ### Section 3: Unique Zero-Parameter Solution at $\lambda = 0$ (`Proposition 3.1`) -/

section ZeroParamExistenceUniqueness

private instance instFactOneLeFourZ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma holderTriple_four_four_two_Z : ENNReal.HolderTriple 4 4 2 := ⟨by
  change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
    ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num⟩

private lemma holderTriple_two_two_one_Z : ENNReal.HolderTriple 2 2 1 := ⟨by
  change ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((1 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
    ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num⟩

private lemma integrable_inner_of_memLp_Z {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_Z
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)

private def driftFluxCLM {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (s : ℝ) (u₀ : TauCeti.Wkp volume Omega 2 2) :
    TauCeti.W1p0 volume Omega 2 →L[ℝ] StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
  let fluxL : TauCeti.W1p0 volume Omega 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
    ((lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).flip
      (wkp2GradL4L hN hbdd hconv u₀)).comp
      (s • ((w1pValueL4L hN hbdd hconv).comp
        (TauCeti.w1p0Submodule volume Omega 2).subtypeL))
  (TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2).comp
    ((ContinuousLinearMap.inr ℝ _ _).comp fluxL)

private lemma driftFluxCLM_apply {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (s : ℝ) (u₀ : TauCeti.Wkp volume Omega 2 2)
    (σ φ : TauCeti.W1p0 volume Omega 2) :
    driftFluxCLM hN hbdd hconv s u₀ σ φ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪(s * TauCeti.W1p.value (σ : TauCeti.W1p volume Omega 2) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  change TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2
      (0, lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
        (s • w1pValueL4L hN hbdd hconv (σ : TauCeti.W1p volume Omega 2))
        (wkp2GradL4L hN hbdd hconv u₀)) φ = _
  exact divergencePairing_zero_snd_apply _ _
    (lp4SmulL2_drift_ae hN hbdd hconv s (σ : TauCeti.W1p volume Omega 2) u₀) φ

private lemma driftFluxCLM_norm_le_l4 {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (s : ℝ) (u₀ : TauCeti.Wkp volume Omega 2 2)
    (σ : TauCeti.W1p0 volume Omega 2) :
    ‖driftFluxCLM hN hbdd hconv s u₀ σ‖ ≤
      ‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ *
        |s| * ‖wkp2GradL4L hN hbdd hconv u₀‖ *
        (eLpNorm (TauCeti.W1p.value (σ : TauCeti.W1p volume Omega 2)) 4
          (volume.restrict (Omega : Set _))).toReal := by
  have h0 : ‖lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
        (s • w1pValueL4L hN hbdd hconv (σ : TauCeti.W1p volume Omega 2))
        (wkp2GradL4L hN hbdd hconv u₀)‖ ≤
      |s| * (eLpNorm (TauCeti.W1p.value (σ : TauCeti.W1p volume Omega 2)) 4
          (volume.restrict (Omega : Set _))).toReal *
        ‖wkp2GradL4L hN hbdd hconv u₀‖ := by
    have hle := norm_lp4SmulL2_le (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
      (s • w1pValueL4L hN hbdd hconv (σ : TauCeti.W1p volume Omega 2))
      (wkp2GradL4L hN hbdd hconv u₀)
    have hv : ‖w1pValueL4L hN hbdd hconv (σ : TauCeti.W1p volume Omega 2)‖ =
        (eLpNorm (TauCeti.W1p.value (σ : TauCeti.W1p volume Omega 2)) 4
          (volume.restrict (Omega : Set _))).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (w1pValueL4L_apply_ae hN hbdd hconv _)]
    rwa [norm_smul, Real.norm_eq_abs, hv] at hle
  have hdiv : ‖driftFluxCLM hN hbdd hconv s u₀ σ‖ ≤
      ‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ *
        ‖lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
          (s • w1pValueL4L hN hbdd hconv (σ : TauCeti.W1p volume Omega 2))
          (wkp2GradL4L hN hbdd hconv u₀)‖ :=
    norm_divergencePairing_zero_snd _
  exact (hdiv.trans (mul_le_mul_of_nonneg_left h0 (norm_nonneg _))).trans_eq (by ring)

private def convDiffFluxCLM {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (d_diff s : ℝ) (u₀ : TauCeti.Wkp volume Omega 2 2) :
    TauCeti.W1p0 volume Omega 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  d_diff • (TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule volume Omega 2).subtypeL) +
    ((lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).flip
      (wkp2GradL4L hN hbdd hconv u₀)).comp
      (s • ((w1pValueL4L hN hbdd hconv).comp
        (TauCeti.w1p0Submodule volume Omega 2).subtypeL))

private def convDiffOp {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (d_diff s : ℝ) (u₀ : TauCeti.Wkp volume Omega 2 2) :
    TauCeti.W1p0 volume Omega 2 →L[ℝ] StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
  (TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2).comp
    ((ContinuousLinearMap.inr ℝ _ _).comp (convDiffFluxCLM hN hbdd hconv d_diff s u₀))

private lemma convDiffOp_eq {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (d_diff s : ℝ) (u₀ : TauCeti.Wkp volume Omega 2 2) (σ : TauCeti.W1p0 volume Omega 2) :
    convDiffOp hN hbdd hconv d_diff s u₀ σ =
      TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2
        (0, d_diff • TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2) +
          lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
            (s • w1pValueL4L hN hbdd hconv (σ : TauCeti.W1p volume Omega 2))
            (wkp2GradL4L hN hbdd hconv u₀)) := by
  simp only [convDiffOp, convDiffFluxCLM, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.inr_apply, Submodule.subtypeL_apply, TauCeti.W1p.gradientL_apply]

private lemma convDiffOp_apply {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (d_diff s : ℝ) (u₀ : TauCeti.Wkp volume Omega 2 2)
    (σ φ : TauCeti.W1p0 volume Omega 2) :
    convDiffOp hN hbdd hconv d_diff s u₀ σ φ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪d_diff • TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2) x +
            (s * TauCeti.W1p.value (σ : TauCeti.W1p volume Omega 2) x) •
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  rw [convDiffOp_eq]
  refine divergencePairing_zero_snd_apply _ _ ?_ φ
  exact (Lp.coeFn_add _ _).trans ((Lp.coeFn_smul d_diff
    (TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2))).fun_add
    (lp4SmulL2_drift_ae hN hbdd hconv s (σ : TauCeti.W1p volume Omega 2) u₀))

private lemma convDiffOp_quad_lower_bound {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) {d_diff s d : ℝ}
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hgap : 0 < d_diff - (|s| * d ^ 2 / 4) * ‖P.D‖)
    {u₀ : TauCeti.Wkp volume Omega 2 2}
    (hu₀ : wkpLaplacian u₀ = -P.dopingL2 hbdd) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ σ : TauCeti.W1p0 volume Omega 2,
      κ * ‖σ‖ ^ 2 ≤ convDiffOp hN hbdd hconv d_diff s u₀ σ σ := by
  have : NeZero N := ⟨by omega⟩
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  let cP : ℝ := d / Real.sqrt 2
  have hcP_nn : 0 ≤ cP := by positivity
  let α : ℝ := d_diff - (|s| * d ^ 2 / 4) * ‖P.D‖
  refine ⟨α / (cP ^ 2 + 1), by positivity, fun σ ↦ ?_⟩
  let σ₁ : TauCeti.W1p volume Omega 2 := σ
  have h1 : convDiffOp hN hbdd hconv d_diff s u₀ σ σ =
      d_diff * ‖TauCeti.W1p.gradient σ₁‖ ^ 2 +
        (s / 2) * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x,
            (2 * TauCeti.W1p.value σ₁ x) • TauCeti.W1p.gradient σ₁ x⟫_ℝ := by
    rw [convDiffOp_apply]
    have hint1 : Integrable (fun x ↦
        ⟪d_diff • TauCeti.W1p.gradient σ₁ x, TauCeti.W1p.gradient σ₁ x⟫_ℝ)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
      integrable_inner_of_memLp_Z ((Lp.memLp (TauCeti.W1p.gradient σ₁)).const_smul d_diff)
        (Lp.memLp (TauCeti.W1p.gradient σ₁))
    have hint2 : Integrable (fun x ↦
        ⟪(s * TauCeti.W1p.value σ₁ x) • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x,
          TauCeti.W1p.gradient σ₁ x⟫_ℝ)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
      have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_Z
      have hprod : MemLp
          (fun x ↦ (s * TauCeti.W1p.value σ₁ x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x) 2
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
        ((memLp_value_l4_of_convex hN hbdd hconv σ₁).const_mul s).smul
          (memLp_grad_wkp2_l4 hN hbdd hconv u₀)
      exact integrable_inner_of_memLp_Z hprod (Lp.memLp (TauCeti.W1p.gradient σ₁))
    have hsplit : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪d_diff • TauCeti.W1p.gradient σ₁ x +
            (s * TauCeti.W1p.value σ₁ x) •
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x,
          TauCeti.W1p.gradient σ₁ x⟫_ℝ =
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ⟪d_diff • TauCeti.W1p.gradient σ₁ x, TauCeti.W1p.gradient σ₁ x⟫_ℝ) +
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ⟪(s * TauCeti.W1p.value σ₁ x) •
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x,
            TauCeti.W1p.gradient σ₁ x⟫_ℝ) := by
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_add_left]
    rw [hsplit]
    have hlead : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪d_diff • TauCeti.W1p.gradient σ₁ x, TauCeti.W1p.gradient σ₁ x⟫_ℝ =
        d_diff * ‖TauCeti.W1p.gradient σ₁‖ ^ 2 := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hdrift : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪(s * TauCeti.W1p.value σ₁ x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x,
          TauCeti.W1p.gradient σ₁ x⟫_ℝ =
        (s / 2) * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x,
            (2 * TauCeti.W1p.value σ₁ x) • TauCeti.W1p.gradient σ₁ x⟫_ℝ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_smul_left, RCLike.conj_to_real, inner_smul_right, real_inner_comm]
      ring
    rw [hlead, hdrift]
  have hibp := setIntegral_inner_gradient_mul_self_wkp2_w1p0 hN hbdd hconv u₀ σ
  have hD_int : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      wkpLaplacian u₀ x * (TauCeti.W1p.value σ₁ x) ^ 2 =
      - ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        (P.D : EuclideanSpace ℝ (Fin N) → ℝ) x * (TauCeti.W1p.value σ₁ x) ^ 2 := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    have hlap_ae : (wkpLaplacian u₀ : EuclideanSpace ℝ (Fin N) → ℝ)
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ -(P.D : EuclideanSpace ℝ (Fin N) → ℝ) x := by
      rw [hu₀]
      filter_upwards [Lp.coeFn_neg (P.dopingL2 hbdd), P.dopingL2_apply_ae hbdd] with x hneg hD
      rw [hneg, Pi.neg_apply, hD]
    filter_upwards [hlap_ae] with x hx
    rw [hx]; ring
  have hdrift_bound : |(s / 2) * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      (P.D : EuclideanSpace ℝ (Fin N) → ℝ) x * (TauCeti.W1p.value σ₁ x) ^ 2| ≤
      (|s| * d ^ 2 / 4) * ‖P.D‖ * ‖TauCeti.W1p.gradient σ₁‖ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hval_sq_int : Integrable (fun x ↦ (TauCeti.W1p.value σ₁ x) ^ 2)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
      have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_Z
      have hm := (Lp.memLp (TauCeti.W1p.value σ₁)).norm.integrable_mul
        (Lp.memLp (TauCeti.W1p.value σ₁)).norm
      refine hm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply, Real.norm_eq_abs, ← sq, sq_abs]
    have hD_ae := MeasureTheory.Lp.ae_norm_le_norm_top P.D
    have hD_le_ae : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
        |(P.D : EuclideanSpace ℝ (Fin N) → ℝ) x * (TauCeti.W1p.value σ₁ x) ^ 2| ≤
          ‖P.D‖ * (TauCeti.W1p.value σ₁ x) ^ 2 := by
      filter_upwards [hD_ae] with x hx
      rw [abs_mul, abs_of_nonneg (sq_nonneg (TauCeti.W1p.value σ₁ x)), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    have habs_int : |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        (P.D : EuclideanSpace ℝ (Fin N) → ℝ) x * (TauCeti.W1p.value σ₁ x) ^ 2| ≤
        ‖P.D‖ * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          (TauCeti.W1p.value σ₁ x) ^ 2 := by
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono_ae
        ((hval_sq_int.const_mul ‖P.D‖).mono'
          ((Lp.aestronglyMeasurable P.D).mul hval_sq_int.aestronglyMeasurable).norm
          (by
            filter_upwards [hD_le_ae] with x hx
            simpa only [Real.norm_eq_abs, abs_abs] using hx))
        (hval_sq_int.const_mul ‖P.D‖) hD_le_ae)
    have hval_sq_eq : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        (TauCeti.W1p.value σ₁ x) ^ 2 = ‖TauCeti.W1p.value σ₁‖ ^ 2 := by
      rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value σ₁)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, sq_abs]
    have hpoinc := poincare_l2_le_width_div_sqrt_two hwidth σ
    have hpoinc_sq : ‖TauCeti.W1p.value σ₁‖ ^ 2 ≤
        (d ^ 2 / 2) * ‖TauCeti.W1p.gradient σ₁‖ ^ 2 := by
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hpoinc
      have h2 : (d / Real.sqrt 2 * ‖TauCeti.W1p.gradient σ₁‖) ^ 2 =
          (d ^ 2 / 2) * ‖TauCeti.W1p.gradient σ₁‖ ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      exact hsq.trans_eq h2
    calc (|s| / 2) * |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            (P.D : EuclideanSpace ℝ (Fin N) → ℝ) x * (TauCeti.W1p.value σ₁ x) ^ 2|
        ≤ (|s| / 2) * (‖P.D‖ * ‖TauCeti.W1p.value σ₁‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (habs_int.trans_eq (by rw [hval_sq_eq])) (by positivity)
      _ ≤ (|s| / 2) * (‖P.D‖ * ((d ^ 2 / 2) * ‖TauCeti.W1p.gradient σ₁‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpoinc_sq (norm_nonneg _)) (by positivity)
      _ = (|s| * d ^ 2 / 4) * ‖P.D‖ * ‖TauCeti.W1p.gradient σ₁‖ ^ 2 := by ring
  have hcoerc_grad : α * ‖TauCeti.W1p.gradient σ₁‖ ^ 2 ≤
      convDiffOp hN hbdd hconv d_diff s u₀ σ σ := by
    rw [h1, hibp, hD_int, neg_neg]
    have habs := neg_abs_le ((s / 2) * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      (P.D : EuclideanSpace ℝ (Fin N) → ℝ) x * (TauCeti.W1p.value σ₁ x) ^ 2)
    dsimp only [α]
    nlinarith [sq_nonneg ‖TauCeti.W1p.gradient σ₁‖]
  have hnorm_sq : ‖σ‖ ^ 2 ≤ (cP ^ 2 + 1) * ‖TauCeti.W1p.gradient σ₁‖ ^ 2 := by
    change ‖σ₁‖ ^ 2 ≤ _
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, add_mul, one_mul]
    have hpoinc := poincare_l2_le_width_div_sqrt_two hwidth σ
    have hpsq : ‖TauCeti.W1p.value σ₁‖ ^ 2 ≤ cP ^ 2 * ‖TauCeti.W1p.gradient σ₁‖ ^ 2 := by
      have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hpoinc
      rwa [mul_pow] at this
    linarith
  have hdiv : (α / (cP ^ 2 + 1)) * ‖σ‖ ^ 2 ≤ α * ‖TauCeti.W1p.gradient σ₁‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hnorm_sq hgap.le).trans_eq (by ring)
  exact hdiv.trans hcoerc_grad

private def diffOpCLM {N : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin N))) (d_diff : ℝ) :
    TauCeti.W1p0 volume Omega 2 →L[ℝ] StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
  (TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2).comp
    ((ContinuousLinearMap.inr ℝ _ _).comp
      (d_diff • (TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule volume Omega 2).subtypeL)))

private lemma diffOpCLM_eq {N : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin N))) (d_diff : ℝ)
    (σ : TauCeti.W1p0 volume Omega 2) :
    diffOpCLM Omega d_diff σ =
      TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2
        (0, d_diff • TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2)) := by
  simp only [diffOpCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    smul_apply, Submodule.subtypeL_apply, TauCeti.W1p.gradientL_apply]

private lemma driftFluxCLM_eq {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (s : ℝ) (u₀ : TauCeti.Wkp volume Omega 2 2) (σ : TauCeti.W1p0 volume Omega 2) :
    driftFluxCLM hN hbdd hconv s u₀ σ =
      TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2
        (0, lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
          (s • w1pValueL4L hN hbdd hconv (σ : TauCeti.W1p volume Omega 2))
          (wkp2GradL4L hN hbdd hconv u₀)) := by
  simp only [driftFluxCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.flip_apply, smul_apply, Submodule.subtypeL_apply]

private lemma convDiffOp_eq_diff_add_drift {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (d_diff s : ℝ) (u₀ : TauCeti.Wkp volume Omega 2 2) :
    (fun σ ↦ convDiffOp hN hbdd hconv d_diff s u₀ σ) =
      (fun σ ↦ diffOpCLM Omega d_diff σ) + (fun σ ↦ driftFluxCLM hN hbdd hconv s u₀ σ) := by
  ext1 σ
  let dP := TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2
  have hsum : ((0 : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))),
      d_diff • TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2) +
        lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
          (s • w1pValueL4L hN hbdd hconv (σ : TauCeti.W1p volume Omega 2))
          (wkp2GradL4L hN hbdd hconv u₀)) =
      (0, d_diff • TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2)) +
      (0, lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
        (s • w1pValueL4L hN hbdd hconv (σ : TauCeti.W1p volume Omega 2))
        (wkp2GradL4L hN hbdd hconv u₀)) :=
    Prod.ext (zero_add (0 : Lp ℝ 2 _)).symm rfl
  exact (convDiffOp_eq hN hbdd hconv d_diff s u₀ σ).trans
    (((congrArg dP hsum).trans (dP.map_add _ _)).trans
      (congrArg₂ (· + ·) (diffOpCLM_eq Omega d_diff σ).symm
        (driftFluxCLM_eq hN hbdd hconv s u₀ σ).symm))

private lemma diffOpCLM_mono {N : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin N)))
    {d_diff : ℝ} (hd_diff : 0 < d_diff) :
    IsMonotoneOp (fun σ ↦ diffOpCLM Omega d_diff σ) :=
  isMonotoneOp_of_continuousLinearMap (diffOpCLM Omega d_diff) fun σ ↦ by
    have heval : diffOpCLM Omega d_diff σ σ =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ⟪d_diff • TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
      rw [diffOpCLM_eq]
      exact divergencePairing_zero_snd_apply _ _ (Lp.coeFn_smul d_diff _) σ
    rw [heval]
    have hsq : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪d_diff • TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2) x,
          TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2) x⟫_ℝ =
        d_diff * ‖TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2)‖ ^ 2 := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    rw [hsq]
    exact mul_nonneg hd_diff.le (sq_nonneg _)

private lemma driftFluxCLM_stronglyContinuous {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (s : ℝ) (u₀ : TauCeti.Wkp volume Omega 2 2) :
    IsStronglyContinuousOp (fun σ ↦ driftFluxCLM hN hbdd hconv s u₀ σ) :=
  (isStronglyContinuousOp_iff _).2 fun σSeq σ hweak ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim := tendsto_l4_of_tendsto_weak_w1p0 hN hbdd hconv hweak
    let C_u : ℝ :=
      ‖TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Omega) 2 2‖ *
        |s| * ‖wkp2GradL4L hN hbdd hconv u₀‖
    have hlim' := hlim.const_mul C_u
    rw [mul_zero] at hlim'
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim'
    have hsub : driftFluxCLM hN hbdd hconv s u₀ (σSeq n) -
          driftFluxCLM hN hbdd hconv s u₀ σ =
        driftFluxCLM hN hbdd hconv s u₀ (σSeq n - σ) :=
      ((driftFluxCLM hN hbdd hconv s u₀).map_sub (σSeq n) σ).symm
    have hv : TauCeti.W1p.value
          ((σSeq n - σ : TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2) =
        TauCeti.W1p.value (σSeq n : TauCeti.W1p volume Omega 2) -
          TauCeti.W1p.value (σ : TauCeti.W1p volume Omega 2) := by
      simp only [← TauCeti.W1p.valueL_apply]
      exact (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)).map_sub
        (σSeq n : TauCeti.W1p volume Omega 2) (σ : TauCeti.W1p volume Omega 2)
    rw [hsub]
    refine (driftFluxCLM_norm_le_l4 hN hbdd hconv s u₀ (σSeq n - σ)).trans_eq ?_
    exact congrArg (fun v : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ↦
      C_u * (eLpNorm (v : EuclideanSpace ℝ (Fin N) → ℝ) 4
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal) hv

private lemma existsUnique_convDiff_solution {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) {d_diff s d : ℝ}
    (hd_diff : 0 < d_diff)
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hgap : 0 < d_diff - (|s| * d ^ 2 / 4) * ‖P.D‖)
    {u₀ : TauCeti.Wkp volume Omega 2 2}
    (hu₀ : wkpLaplacian u₀ = -P.dopingL2 hbdd)
    (rhs : StrongDual ℝ (TauCeti.W1p0 volume Omega 2)) :
    ∃! σ₀ : TauCeti.W1p0 volume Omega 2,
      convDiffOp hN hbdd hconv d_diff s u₀ σ₀ = rhs := by
  let hquad := convDiffOp_quad_lower_bound hN hbdd hconv P hwidth hgap hu₀
  let κ : ℝ := Classical.choose hquad
  have hκ_pos : 0 < κ := (Classical.choose_spec hquad).1
  have hκ : ∀ σ : TauCeti.W1p0 volume Omega 2,
      κ * ‖σ‖ ^ 2 ≤ convDiffOp hN hbdd hconv d_diff s u₀ σ σ :=
    (Classical.choose_spec hquad).2
  have hL_coerc : IsCoerciveOp (fun σ ↦ convDiffOp hN hbdd hconv d_diff s u₀ σ) :=
    (isCoerciveOp_iff _).2 fun M ↦ by
      refine ⟨max 1 (M / κ + 1), by positivity, fun σ hσ ↦ ?_⟩
      have hM_le : M ≤ κ * ‖σ‖ := by
        have h1 : M / κ + 1 ≤ ‖σ‖ := (le_max_right _ _).trans hσ
        have h2 : M / κ ≤ ‖σ‖ := by linarith
        exact ((div_le_iff₀ hκ_pos).1 h2).trans_eq (mul_comm _ _)
      calc M * ‖σ‖ ≤ (κ * ‖σ‖) * ‖σ‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)
        _ = κ * ‖σ‖ ^ 2 := by ring
        _ ≤ convDiffOp hN hbdd hconv d_diff s u₀ σ σ := hκ σ
  let hsurj := surjective_add_monotone_stronglyContinuous
    (surjective_inclusionInDoubleDual_w1p0 Omega)
    (convDiffOp_eq_diff_add_drift hN hbdd hconv d_diff s u₀)
    (diffOpCLM_mono Omega hd_diff) (diffOpCLM Omega d_diff).continuous
    (driftFluxCLM_stronglyContinuous hN hbdd hconv s u₀)
    hL_coerc rhs
  let σ₀ : TauCeti.W1p0 volume Omega 2 := Classical.choose hsurj
  have hσ₀ : convDiffOp hN hbdd hconv d_diff s u₀ σ₀ = rhs := Classical.choose_spec hsurj
  refine ⟨σ₀, hσ₀, fun σ₁ hσ₁ ↦ ?_⟩
  have hdiff0 : convDiffOp hN hbdd hconv d_diff s u₀ (σ₁ - σ₀) = 0 :=
    ((convDiffOp hN hbdd hconv d_diff s u₀).map_sub σ₁ σ₀).trans
      (sub_eq_zero.2 (hσ₁.trans hσ₀.symm))
  have hnorm0 : κ * ‖σ₁ - σ₀‖ ^ 2 ≤ 0 := by
    calc κ * ‖σ₁ - σ₀‖ ^ 2 ≤ convDiffOp hN hbdd hconv d_diff s u₀ (σ₁ - σ₀) (σ₁ - σ₀) :=
          hκ (σ₁ - σ₀)
      _ = 0 := congrArg (fun ℓ : StrongDual ℝ (TauCeti.W1p0 volume Omega 2) ↦ ℓ (σ₁ - σ₀)) hdiff0
  have hsq0 : ‖σ₁ - σ₀‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hnorm0 hκ_pos) (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))

private lemma pointwise_conv_f2_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (d_n c_n : ℝ) (gσ ga_n gu : E) (vσ va_n : ℝ) :
    (d_n • gσ + ((-c_n) * vσ) • gu) + (d_n • ga_n + ((-c_n) * va_n) • gu) =
      d_n • (gσ + ga_n) - (c_n * (vσ + va_n)) • gu := by
  rw [smul_add, neg_mul, neg_mul, neg_smul, neg_smul, mul_add, add_smul]
  abel

private lemma pointwise_conv_f3_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (d_p c_p : ℝ) (gτ ga_p gu : E) (vτ va_p : ℝ) :
    (d_p • gτ + (c_p * vτ) • gu) + (d_p • ga_p + (c_p * va_p) • gu) =
      d_p • (gτ + ga_p) + (c_p * (vτ + va_p)) • gu := by
  rw [smul_add, mul_add, add_smul]
  abel

private lemma addGroup_neg_add_cancel {V : Type*} [AddCommGroup V] (a b : V) :
    -(a + b) + b = -a := by
  abel

private lemma addGroup_neg_eq_add_neg {V : Type*} [AddCommGroup V] (a b : V) :
    -a = -(a + b) + b := by
  abel

private lemma integral_conv_sub_add_ae_eq {N : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (d_diff c_diff : ℝ)
    {g₁ g₂ gsum gu gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {v₁ v₂ vsum : EuclideanSpace ℝ (Fin N) → ℝ}
    (hint₁ : Integrable (fun x ↦ ⟪d_diff • g₁ x + ((-c_diff) * v₁ x) • gu x, gφ x⟫_ℝ) μ)
    (hint₂ : Integrable (fun x ↦ ⟪d_diff • g₂ x + ((-c_diff) * v₂ x) • gu x, gφ x⟫_ℝ) μ)
    (hg_add : gsum =ᵐ[μ] g₁ + g₂) (hv_add : vsum =ᵐ[μ] v₁ + v₂) :
    (∫ x, ⟪d_diff • g₁ x + ((-c_diff) * v₁ x) • gu x, gφ x⟫_ℝ ∂μ) +
      (∫ x, ⟪d_diff • g₂ x + ((-c_diff) * v₂ x) • gu x, gφ x⟫_ℝ ∂μ) =
    ∫ x, ⟪d_diff • gsum x - (c_diff * vsum x) • gu x, gφ x⟫_ℝ ∂μ := by
  refine (integral_add hint₁ hint₂).symm.trans (integral_congr_ae ?_)
  filter_upwards [hg_add, hv_add] with x hxg hxv
  rw [hxg, hxv, Pi.add_apply, Pi.add_apply, ← inner_add_left]
  exact congrArg (fun z ↦ ⟪z, gφ x⟫_ℝ)
    (pointwise_conv_f2_add d_diff c_diff (g₁ x) (g₂ x) (gu x) (v₁ x) (v₂ x))

private lemma integral_conv_add_add_ae_eq {N : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (d_diff c_diff : ℝ)
    {g₁ g₂ gsum gu gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {v₁ v₂ vsum : EuclideanSpace ℝ (Fin N) → ℝ}
    (hint₁ : Integrable (fun x ↦ ⟪d_diff • g₁ x + (c_diff * v₁ x) • gu x, gφ x⟫_ℝ) μ)
    (hint₂ : Integrable (fun x ↦ ⟪d_diff • g₂ x + (c_diff * v₂ x) • gu x, gφ x⟫_ℝ) μ)
    (hg_add : gsum =ᵐ[μ] g₁ + g₂) (hv_add : vsum =ᵐ[μ] v₁ + v₂) :
    (∫ x, ⟪d_diff • g₁ x + (c_diff * v₁ x) • gu x, gφ x⟫_ℝ ∂μ) +
      (∫ x, ⟪d_diff • g₂ x + (c_diff * v₂ x) • gu x, gφ x⟫_ℝ ∂μ) =
    ∫ x, ⟪d_diff • gsum x + (c_diff * vsum x) • gu x, gφ x⟫_ℝ ∂μ := by
  refine (integral_add hint₁ hint₂).symm.trans (integral_congr_ae ?_)
  filter_upwards [hg_add, hv_add] with x hxg hxv
  rw [hxg, hxv, Pi.add_apply, Pi.add_apply, ← inner_add_left]
  exact congrArg (fun z ↦ ⟪z, gφ x⟫_ℝ)
    (pointwise_conv_f3_add d_diff c_diff (g₁ x) (g₂ x) (gu x) (v₁ x) (v₂ x))

private lemma zeroParam_f2_sum_eq {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega)
    (ρ₀ : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)
    (σ τ φ : TauCeti.W1p0 volume Omega 2) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ⟪P.dn • TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2) x +
          ((-P.cn) * TauCeti.W1p.value (σ : TauCeti.W1p volume Omega 2) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
              ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au)) x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) +
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ⟪P.dn • TauCeti.W1p.gradient P.an x +
          ((-P.cn) * TauCeti.W1p.value P.an x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
              ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au)) x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) =
    driftDiffusionF2 hN hbdd hconv P (ρ₀, σ, τ) φ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let u₀ : TauCeti.Wkp volume Omega 2 2 := (ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_Z
  have hint_σ : Integrable (fun x ↦
      ⟪P.dn • TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2) x +
        ((-P.cn) * TauCeti.W1p.value (σ : TauCeti.W1p volume Omega 2) x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ :=
    integrable_inner_of_memLp_Z
      (((Lp.memLp (TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2))).const_smul P.dn).add
        (((memLp_value_l4_of_convex hN hbdd hconv
          (σ : TauCeti.W1p volume Omega 2)).const_mul (-P.cn)).smul
          (memLp_grad_wkp2_l4 hN hbdd hconv u₀)))
      (Lp.memLp (TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2)))
  have hint_a : Integrable (fun x ↦
      ⟪P.dn • TauCeti.W1p.gradient P.an x +
        ((-P.cn) * TauCeti.W1p.value P.an x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ :=
    integrable_inner_of_memLp_Z
      (((Lp.memLp (TauCeti.W1p.gradient P.an)).const_smul P.dn).add
        (((memLp_value_l4_of_convex hN hbdd hconv P.an).const_mul (-P.cn)).smul
          (memLp_grad_wkp2_l4 hN hbdd hconv u₀)))
      (Lp.memLp (TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2)))
  have hadd_g : TauCeti.W1p.gradient ((σ : TauCeti.W1p volume Omega 2) + P.an) =
      TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2) + TauCeti.W1p.gradient P.an :=
    w1p_gradient_add _ _
  have hadd_v : TauCeti.W1p.value ((σ : TauCeti.W1p volume Omega 2) + P.an) =
      TauCeti.W1p.value (σ : TauCeti.W1p volume Omega 2) + TauCeti.W1p.value P.an :=
    w1p_value_add _ _
  have hg_ae : (TauCeti.W1p.gradient ((σ : TauCeti.W1p volume Omega 2) + P.an) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[μ] (TauCeti.W1p.gradient (σ : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) +
        (TauCeti.W1p.gradient P.an :
          EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) := by
    rw [hadd_g]; exact Lp.coeFn_add _ _
  have hv_ae : (TauCeti.W1p.value ((σ : TauCeti.W1p volume Omega 2) + P.an) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[μ] (TauCeti.W1p.value (σ : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin N) → ℝ) +
        (TauCeti.W1p.value P.an : EuclideanSpace ℝ (Fin N) → ℝ) := by
    rw [hadd_v]; exact Lp.coeFn_add _ _
  exact (integral_conv_sub_add_ae_eq P.dn P.cn hint_σ hint_a hg_ae hv_ae).trans
    (driftDiffusionF2_apply hN hbdd hconv P (ρ₀, σ, τ) φ).symm

private lemma zeroParam_f3_sum_eq {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega)
    (ρ₀ : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)
    (σ τ ψ : TauCeti.W1p0 volume Omega 2) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ⟪P.dp • TauCeti.W1p.gradient (τ : TauCeti.W1p volume Omega 2) x +
          (P.cp * TauCeti.W1p.value (τ : TauCeti.W1p volume Omega 2) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
              ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au)) x,
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ) +
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ⟪P.dp • TauCeti.W1p.gradient P.ap x +
          (P.cp * TauCeti.W1p.value P.ap x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
              ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au)) x,
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ) =
    driftDiffusionF3 hN hbdd hconv P (ρ₀, σ, τ) ψ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let u₀ : TauCeti.Wkp volume Omega 2 2 := (ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_Z
  have hint_τ : Integrable (fun x ↦
      ⟪P.dp • TauCeti.W1p.gradient (τ : TauCeti.W1p volume Omega 2) x +
        (P.cp * TauCeti.W1p.value (τ : TauCeti.W1p volume Omega 2) x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x,
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ :=
    integrable_inner_of_memLp_Z
      (((Lp.memLp (TauCeti.W1p.gradient (τ : TauCeti.W1p volume Omega 2))).const_smul P.dp).add
        (((memLp_value_l4_of_convex hN hbdd hconv
          (τ : TauCeti.W1p volume Omega 2)).const_mul P.cp).smul
          (memLp_grad_wkp2_l4 hN hbdd hconv u₀)))
      (Lp.memLp (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2)))
  have hint_a : Integrable (fun x ↦
      ⟪P.dp • TauCeti.W1p.gradient P.ap x +
        (P.cp * TauCeti.W1p.value P.ap x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x,
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ :=
    integrable_inner_of_memLp_Z
      (((Lp.memLp (TauCeti.W1p.gradient P.ap)).const_smul P.dp).add
        (((memLp_value_l4_of_convex hN hbdd hconv P.ap).const_mul P.cp).smul
          (memLp_grad_wkp2_l4 hN hbdd hconv u₀)))
      (Lp.memLp (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2)))
  have hadd_g : TauCeti.W1p.gradient ((τ : TauCeti.W1p volume Omega 2) + P.ap) =
      TauCeti.W1p.gradient (τ : TauCeti.W1p volume Omega 2) + TauCeti.W1p.gradient P.ap :=
    w1p_gradient_add _ _
  have hadd_v : TauCeti.W1p.value ((τ : TauCeti.W1p volume Omega 2) + P.ap) =
      TauCeti.W1p.value (τ : TauCeti.W1p volume Omega 2) + TauCeti.W1p.value P.ap :=
    w1p_value_add _ _
  have hg_ae : (TauCeti.W1p.gradient ((τ : TauCeti.W1p volume Omega 2) + P.ap) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[μ] (TauCeti.W1p.gradient (τ : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) +
        (TauCeti.W1p.gradient P.ap :
          EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) := by
    rw [hadd_g]; exact Lp.coeFn_add _ _
  have hv_ae : (TauCeti.W1p.value ((τ : TauCeti.W1p volume Omega 2) + P.ap) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[μ] (TauCeti.W1p.value (τ : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin N) → ℝ) +
        (TauCeti.W1p.value P.ap : EuclideanSpace ℝ (Fin N) → ℝ) := by
    rw [hadd_v]; exact Lp.coeFn_add _ _
  exact (integral_conv_add_add_ae_eq P.dp P.cp hint_τ hint_a hg_ae hv_ae).trans
    (driftDiffusionF3_apply hN hbdd hconv P (ρ₀, σ, τ) ψ).symm

private def convRhsCLM {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (d_diff s : ℝ) (a : TauCeti.W1p volume Omega 2) (u₀ : TauCeti.Wkp volume Omega 2 2) :
    StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
  -TauCeti.W1p0.divergencePairing 2 2
    (0, d_diff • TauCeti.W1p.gradient a +
      lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
        (s • w1pValueL4L hN hbdd hconv a)
        (wkp2GradL4L hN hbdd hconv u₀))

private lemma convRhsCLM_apply {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (d_diff s : ℝ) (a : TauCeti.W1p volume Omega 2) (u₀ : TauCeti.Wkp volume Omega 2 2)
    (φ : TauCeti.W1p0 volume Omega 2) :
    convRhsCLM hN hbdd hconv d_diff s a u₀ φ =
      - ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪d_diff • TauCeti.W1p.gradient a x +
            (s * TauCeti.W1p.value a x) •
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  change (-TauCeti.W1p0.divergencePairing 2 2
    (0, d_diff • TauCeti.W1p.gradient a +
      lp4SmulL2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
        (s • w1pValueL4L hN hbdd hconv a)
        (wkp2GradL4L hN hbdd hconv u₀))) φ = _
  rw [neg_apply]
  refine congrArg Neg.neg (divergencePairing_zero_snd_apply _ _ ?_ φ)
  exact (Lp.coeFn_add _ _).trans ((Lp.coeFn_smul d_diff (TauCeti.W1p.gradient a)).fun_add
    (lp4SmulL2_drift_ae hN hbdd hconv s a u₀))

private lemma zeroParam_rho_unique {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega)
    {ρ ρ₀ : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2}
    (hρ : -wkpLaplacian ((ρ : TauCeti.Wkp volume Omega 2 2) + P.au) = P.dopingL2 hbdd)
    (hρ₀ : convexDirichletLaplacianCLE hN hne hbdd hconv ρ₀ =
      P.dopingL2 hbdd + wkpLaplacian P.au) :
    ρ = ρ₀ := by
  apply (convexDirichletLaplacianCLE hN hne hbdd hconv).injective
  rw [hρ₀, convexDirichletLaplacianCLE_apply]
  have hadd := wkpLaplacian_add (ρ : TauCeti.Wkp volume Omega 2 2) P.au
  rw [hadd] at hρ
  calc -wkpLaplacian (ρ : TauCeti.Wkp volume Omega 2 2)
      = -(wkpLaplacian (ρ : TauCeti.Wkp volume Omega 2 2) + wkpLaplacian P.au) +
          wkpLaplacian P.au := addGroup_neg_eq_add_neg _ _
    _ = P.dopingL2 hbdd + wkpLaplacian P.au := by rw [hρ]

private lemma zeroParam_f2_iff {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega)
    (ρ₀ : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)
    (σ τ : TauCeti.W1p0 volume Omega 2) :
    driftDiffusionF2 hN hbdd hconv P (ρ₀, σ, τ) = 0 ↔
      convDiffOp hN hbdd hconv P.dn (-P.cn)
          ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) σ =
        convRhsCLM hN hbdd hconv P.dn (-P.cn) P.an
          ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) := by
  have heval : ∀ φ : TauCeti.W1p0 volume Omega 2,
      convDiffOp hN hbdd hconv P.dn (-P.cn)
          ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) σ φ -
        convRhsCLM hN hbdd hconv P.dn (-P.cn) P.an
          ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) φ =
      driftDiffusionF2 hN hbdd hconv P (ρ₀, σ, τ) φ := fun φ ↦ by
    have hL := convDiffOp_apply hN hbdd hconv P.dn (-P.cn)
      ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) σ φ
    have hR := convRhsCLM_apply hN hbdd hconv P.dn (-P.cn) P.an
      ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) φ
    have hS := zeroParam_f2_sum_eq hN hbdd hconv P ρ₀ σ τ φ
    linarith
  constructor
  · intro hF2
    refine ContinuousLinearMap.ext fun φ ↦ ?_
    have h0 : driftDiffusionF2 hN hbdd hconv P (ρ₀, σ, τ) φ = 0 :=
      (congrArg (fun ℓ ↦ ℓ φ) hF2).trans (by simp)
    change convDiffOp hN hbdd hconv P.dn (-P.cn)
        ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) σ φ =
      convRhsCLM hN hbdd hconv P.dn (-P.cn) P.an
        ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) φ
    linarith [heval φ]
  · intro hconv_eq
    refine ContinuousLinearMap.ext fun φ ↦ ?_
    have h0 : convDiffOp hN hbdd hconv P.dn (-P.cn)
          ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) σ φ =
        convRhsCLM hN hbdd hconv P.dn (-P.cn) P.an
          ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) φ :=
      congrArg (fun ℓ ↦ ℓ φ) hconv_eq
    change driftDiffusionF2 hN hbdd hconv P (ρ₀, σ, τ) φ = 0
    linarith [heval φ]

private lemma zeroParam_f3_iff {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega)
    (ρ₀ : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2)
    (σ τ : TauCeti.W1p0 volume Omega 2) :
    driftDiffusionF3 hN hbdd hconv P (ρ₀, σ, τ) = 0 ↔
      convDiffOp hN hbdd hconv P.dp P.cp
          ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) τ =
        convRhsCLM hN hbdd hconv P.dp P.cp P.ap
          ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) := by
  have heval : ∀ ψ : TauCeti.W1p0 volume Omega 2,
      convDiffOp hN hbdd hconv P.dp P.cp
          ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) τ ψ -
        convRhsCLM hN hbdd hconv P.dp P.cp P.ap
          ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) ψ =
      driftDiffusionF3 hN hbdd hconv P (ρ₀, σ, τ) ψ := fun ψ ↦ by
    have hL := convDiffOp_apply hN hbdd hconv P.dp P.cp
      ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) τ ψ
    have hR := convRhsCLM_apply hN hbdd hconv P.dp P.cp P.ap
      ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) ψ
    have hS := zeroParam_f3_sum_eq hN hbdd hconv P ρ₀ σ τ ψ
    linarith
  constructor
  · intro hF3
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    have h0 : driftDiffusionF3 hN hbdd hconv P (ρ₀, σ, τ) ψ = 0 :=
      (congrArg (fun ℓ ↦ ℓ ψ) hF3).trans (by simp)
    change convDiffOp hN hbdd hconv P.dp P.cp
        ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) τ ψ =
      convRhsCLM hN hbdd hconv P.dp P.cp P.ap
        ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) ψ
    linarith [heval ψ]
  · intro hconv_eq
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    have h0 : convDiffOp hN hbdd hconv P.dp P.cp
          ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) τ ψ =
        convRhsCLM hN hbdd hconv P.dp P.cp P.ap
          ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) ψ :=
      congrArg (fun ℓ ↦ ℓ ψ) hconv_eq
    change driftDiffusionF3 hN hbdd hconv P (ρ₀, σ, τ) ψ = 0
    linarith [heval ψ]

private lemma prod3_eq_zero {A B C : Type*} [Zero A] [Zero B] [Zero C]
    {a : A} {b : B} {c : C} (ha : a = 0) (hb : b = 0) (hc : c = 0) :
    ((a, b, c) : A × B × C) = 0 := by
  subst ha hb hc; rfl

private lemma zeroParam_f1_eq_zero {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega)
    (hlap : -wkpLaplacian ((h.1 : TauCeti.Wkp volume Omega 2 2) + P.au) = P.dopingL2 hbdd) :
    driftDiffusionF1 hbdd P h 0 = 0 := by
  rw [driftDiffusionF1_apply hbdd P h 0, zero_smul, add_zero, sub_eq_zero]
  exact hlap

/-- Unique existence of the zero-parameter steady state $h_0 = (\rho_0, \sigma_0, \tau_0) \in
\mathcal{H}$ solving $F(h_0, 0) = 0$ on a nonempty bounded open convex domain
$\Omega \subset \mathbb{R}^N$ ($N \in \{2, 3\}$) of width $0 < d < d_0$ (`Proposition 3.1`,
eq. `(13)`). -/
theorem existsUnique_zeroParam_solution {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (P : DriftDiffusionParams N Omega) {d : ℝ}
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd_lt : d < zeroParamWidthThreshold P) :
    ∃! h₀ : DriftDiffusionState N Omega,
      driftDiffusionF hN hbdd hconv P h₀ 0 = 0 := by
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  let lapIso := convexDirichletLaplacianCLE hN hne hbdd hconv
  let f₁ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
    P.dopingL2 hbdd + wkpLaplacian P.au
  let ρ₀ : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2 := lapIso.symm f₁
  have hρ₀_lap : lapIso ρ₀ = f₁ := lapIso.apply_symm_apply f₁
  have hu₀_lap : wkpLaplacian ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) =
      -P.dopingL2 hbdd := by
    have h1 : -wkpLaplacian (ρ₀ : TauCeti.Wkp volume Omega 2 2) = f₁ := by
      rw [← convexDirichletLaplacianCLE_apply hN hne hbdd hconv ρ₀]
      exact hρ₀_lap
    have h2 : wkpLaplacian (ρ₀ : TauCeti.Wkp volume Omega 2 2) =
        -(P.dopingL2 hbdd + wkpLaplacian P.au) :=
      neg_eq_iff_eq_neg.1 h1
    rw [wkpLaplacian_add, h2]
    exact addGroup_neg_add_cancel (P.dopingL2 hbdd) (wkpLaplacian P.au)
  have hgap_n : 0 < P.dn - (|-P.cn| * d ^ 2 / 4) * ‖P.D‖ := by
    rw [abs_neg, abs_of_pos P.hc_n]
    exact coercivity_gap_pos_of_lt_d0 P P.hd_n P.hc_n (min_le_left _ _) hd_pos hd_lt
  have hgap_p : 0 < P.dp - (|P.cp| * d ^ 2 / 4) * ‖P.D‖ := by
    rw [abs_of_pos P.hc_p]
    exact coercivity_gap_pos_of_lt_d0 P P.hd_p P.hc_p (min_le_right _ _) hd_pos hd_lt
  let hex_n := existsUnique_convDiff_solution hN hbdd hconv P P.hd_n hwidth hgap_n hu₀_lap
    (convRhsCLM hN hbdd hconv P.dn (-P.cn) P.an
      ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au))
  let σ₀ : TauCeti.W1p0 volume Omega 2 := Classical.choose hex_n
  have hσ₀_eq : convDiffOp hN hbdd hconv P.dn (-P.cn)
        ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) σ₀ =
      convRhsCLM hN hbdd hconv P.dn (-P.cn) P.an
        ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) :=
    (Classical.choose_spec hex_n).1
  have hσ₀_uniq : ∀ σ, convDiffOp hN hbdd hconv P.dn (-P.cn)
        ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) σ =
      convRhsCLM hN hbdd hconv P.dn (-P.cn) P.an
        ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) → σ = σ₀ :=
    (Classical.choose_spec hex_n).2
  let hex_p := existsUnique_convDiff_solution hN hbdd hconv P P.hd_p hwidth hgap_p hu₀_lap
    (convRhsCLM hN hbdd hconv P.dp P.cp P.ap
      ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au))
  let τ₀ : TauCeti.W1p0 volume Omega 2 := Classical.choose hex_p
  have hτ₀_eq : convDiffOp hN hbdd hconv P.dp P.cp
        ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) τ₀ =
      convRhsCLM hN hbdd hconv P.dp P.cp P.ap
        ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) :=
    (Classical.choose_spec hex_p).1
  have hτ₀_uniq : ∀ τ, convDiffOp hN hbdd hconv P.dp P.cp
        ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) τ =
      convRhsCLM hN hbdd hconv P.dp P.cp P.ap
        ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) → τ = τ₀ :=
    (Classical.choose_spec hex_p).2
  have hF1_sol : -wkpLaplacian ((ρ₀ : TauCeti.Wkp volume Omega 2 2) + P.au) = P.dopingL2 hbdd := by
    rw [hu₀_lap, neg_neg]
  refine ⟨(ρ₀, σ₀, τ₀), ?_, ?_⟩
  · exact prod3_eq_zero
      (zeroParam_f1_eq_zero hbdd P (ρ₀, σ₀, τ₀) hF1_sol)
      ((zeroParam_f2_iff hN hbdd hconv P ρ₀ σ₀ τ₀).2 hσ₀_eq)
      ((zeroParam_f3_iff hN hbdd hconv P ρ₀ σ₀ τ₀).2 hτ₀_eq)
  · rintro ⟨ρ, σ, τ⟩ hF
    have hF1 : driftDiffusionF1 hbdd P (ρ, σ, τ) 0 = 0 := congrArg Prod.fst hF
    have hF2 : driftDiffusionF2 hN hbdd hconv P (ρ, σ, τ) = 0 :=
      congrArg (fun g : DriftDiffusionCodomain N Omega ↦ g.2.1) hF
    have hF3 : driftDiffusionF3 hN hbdd hconv P (ρ, σ, τ) = 0 :=
      congrArg (fun g : DriftDiffusionCodomain N Omega ↦ g.2.2) hF
    rw [driftDiffusionF1_apply, zero_smul, add_zero, sub_eq_zero] at hF1
    have hρ_eq : ρ = ρ₀ := zeroParam_rho_unique hN hne hbdd hconv P hF1 hρ₀_lap
    subst hρ_eq
    have hσ_eq : σ = σ₀ := hσ₀_uniq σ ((zeroParam_f2_iff hN hbdd hconv P ρ₀ σ τ).1 hF2)
    have hτ_eq : τ = τ₀ := hτ₀_uniq τ ((zeroParam_f3_iff hN hbdd hconv P ρ₀ σ τ).1 hF3)
    rw [hσ_eq, hτ_eq]

end ZeroParamExistenceUniqueness


end Papers.arxiv_2412_01918
