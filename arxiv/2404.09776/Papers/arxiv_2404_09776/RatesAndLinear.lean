module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Kangkang Deng, Hui Zhang, "A
   cut-and-project perspective for linearized Bregman iterations", arXiv:2404.09776,
   https://arxiv.org/abs/2404.09776, DOI: https://doi.org/10.1093/imanum/drag022. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09776.AlgorithmDescent
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.FirstOrder.DescentRecurrence
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Sublinear and Linear Convergence Rates

Section 4.3 of `arXiv:2404.09776` (`N-LBreI.tex`, L677–823)
under standard Lean axioms in `namespace Papers.arxiv_2404_09776`:
- `infBregmanDist`, `quadSublinearRate`, `thrate_antitone`, `thrate_sublinear`,
  `thrate_sublinear_smooth`, `thrate` (`Theorem \ref{thrate}`, L678–768).
- `HasBregmanGrowth`, `HasBregmanGrowthOn`, `HasQuadraticGrowth`,
  `hasQuadraticGrowth_of_hasBregmanGrowth`, `pl_ineq_of_hasQuadraticGrowth`,
  `linconv_of_trajectory_bregmanGrowth`, `mainth01` (`Theorem \ref{mainth01}`, L775–823).

Errata: `\eqref{sublinear0}` (L687) omits `^ 2` on `ν`, formalized with `4 * ν ^ 2 * c₀`
(`exists_sublinear_smooth_erratum_counterexample`); `\eqref{Bregcond}` (L778) leaves quantifiers
over `x, x* ∈ ∂ω(x)` implicit, made explicit in `HasBregmanGrowth`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2404_09776

/-! ### Infimal Bregman Distance -/

section InfimalBregmanDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Infimal Bregman distance `\inf_{y \in C} D_\omega^{x^*}(y, x)` from `(x, xStar)` to `C`. -/
@[expose] noncomputable def infBregmanDist (ω : E → ℝ) (C : Set E) (x xStar : E) : ℝ :=
  sInf ((fun y ↦ bregmanDist ω xStar y x) '' C)

/-- Definitional unfolding of `infBregmanDist`. -/
theorem infBregmanDist_def (ω : E → ℝ) (C : Set E) (x xStar : E) :
    infBregmanDist ω C x xStar = sInf ((fun y ↦ bregmanDist ω xStar y x) '' C) := rfl

/-- The infimal Bregman distance to the empty set is `0`. -/
@[simp, grind =] theorem infBregmanDist_empty (ω : E → ℝ) (x xStar : E) :
    infBregmanDist ω ∅ x xStar = 0 := by simp [infBregmanDist_def]

/-- Lower boundedness of `{D_ω^{x*}(y, x) | y ∈ C}` whenever `xStar ∈ ∂ω(x)`. -/
theorem bddBelow_bregmanDist_image (ω : E → ℝ) (C : Set E) {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) : BddBelow ((fun y ↦ bregmanDist ω xStar y x) '' C) :=
  ⟨0, by rintro _ ⟨y, _, rfl⟩; exact bregmanDist_nonneg_of_mem_subdiff ω hx⟩

/-- Nonnegativity of `infBregmanDist` whenever `xStar ∈ ∂ω(x)`. -/
theorem infBregmanDist_nonneg (ω : E → ℝ) (C : Set E) {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) : 0 ≤ infBregmanDist ω C x xStar :=
  Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ bregmanDist_nonneg_of_mem_subdiff ω hx

/-- Pointwise upper bound `infBregmanDist ω C x xStar ≤ D_ω^{x*}(y, x)` for `y ∈ C`. -/
theorem infBregmanDist_le (ω : E → ℝ) {C : Set E} {x xStar y : E}
    (hx : xStar ∈ bregmanSubdiff ω x) (hy : y ∈ C) :
    infBregmanDist ω C x xStar ≤ bregmanDist ω xStar y x :=
  csInf_le (bddBelow_bregmanDist_image ω C hx) ⟨y, hy, rfl⟩

/-- Lower bound characterization for `infBregmanDist` over a nonempty set `C`. -/
theorem le_infBregmanDist (ω : E → ℝ) {C : Set E} (hC : C.Nonempty) {x xStar : E} {r : ℝ}
    (hr : ∀ y ∈ C, r ≤ bregmanDist ω xStar y x) : r ≤ infBregmanDist ω C x xStar :=
  le_csInf (hC.image _) fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hr y hy

/-- Vanishing of `infBregmanDist ω C x xStar` when `x ∈ C` and `xStar ∈ ∂ω(x)`. -/
theorem infBregmanDist_eq_zero_of_mem (ω : E → ℝ) {C : Set E} {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) (hxC : x ∈ C) : infBregmanDist ω C x xStar = 0 :=
  le_antisymm ((infBregmanDist_le ω hx hxC).trans_eq (bregmanDist_self ω xStar x))
    (infBregmanDist_nonneg ω C hx)

/-- Euclidean distance lower bound `μ / 2 * infDist x C ^ 2 ≤ infBregmanDist ω C x xStar`. -/
theorem half_mul_infDist_sq_le_infBregmanDist {μ : ℝ} {ω : E → ℝ} (hμ : 0 ≤ μ)
    (hω : StrongConvexOn Set.univ μ ω) {C : Set E} (hCne : C.Nonempty) {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) :
    μ / 2 * Metric.infDist x C ^ 2 ≤ infBregmanDist ω C x xStar := by
  refine le_infBregmanDist ω hCne fun y hy ↦ ?_
  have hdist : Metric.infDist x C ≤ ‖y - x‖ :=
    (Metric.infDist_le_dist_of_mem hy).trans_eq (by rw [dist_eq_norm, norm_sub_rev])
  have hsq : Metric.infDist x C ^ 2 ≤ ‖y - x‖ ^ 2 := by
    nlinarith [Metric.infDist_nonneg (x := x) (s := C)]
  exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans
    (bregmanDist_ge_half_mul_norm_sq hω hx)

/-- Strict positivity of `infBregmanDist ω C x xStar` outside a nonempty closed set `C`. -/
theorem infBregmanDist_pos_of_notMem {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    {x xStar : E} (hx : xStar ∈ bregmanSubdiff ω x) (hxnot : x ∉ C) :
    0 < infBregmanDist ω C x xStar := by
  have h := (hCcl.notMem_iff_infDist_pos hCne).mp hxnot
  exact lt_of_lt_of_le (by positivity) (half_mul_infDist_sq_le_infBregmanDist hμ.le hω hCne hx)

/-- Zero characterization of `infBregmanDist` for a nonempty closed set `C`. -/
theorem infBregmanDist_eq_zero_iff {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    {x xStar : E} (hx : xStar ∈ bregmanSubdiff ω x) :
    infBregmanDist ω C x xStar = 0 ↔ x ∈ C :=
  ⟨fun h0 ↦ by_contra fun hn ↦ by linarith [infBregmanDist_pos_of_notMem hμ hω hCne hCcl hx hn],
    infBregmanDist_eq_zero_of_mem ω hx⟩

section FiniteDimInfimalOptSet

variable [FiniteDimensional ℝ E]

/-- One-step descent `\eqref{desc01}` of `infBregmanDist` to `optSet f` for exact dual steps
or `t_k = μ / L`. -/
theorem infBregmanDist_succ_le_of_mem_optSet_isDualSol_or_eq {μ L : ℝ} {ω f : E → ℝ}
    (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ}
    (htk : IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k = μ / L) :
    infBregmanDist ω (optSet f) (x (k + 1)) (xStar (k + 1)) ≤
      infBregmanDist ω (optSet f) (x k) (xStar k) - μ / (2 * L ^ 2) * ‖gradient f (x k)‖ ^ 2 :=
  le_sub_iff_add_le.mpr <| le_infBregmanDist ω hne fun y hy ↦ by
    linarith [infBregmanDist_le ω (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq (k + 1)) hy,
      bregmanDist_succ_le_of_mem_optSet_isDualSol_or_eq hμ hω hf hL hseq htk hy]

/-- One-step non-increase of `infBregmanDist` to `optSet f`. -/
theorem infBregmanDist_succ_le_of_mem_optSet {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ}
    (htk : IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k ∈ Set.Icc 0 (2 * μ / L)) :
    infBregmanDist ω (optSet f) (x (k + 1)) (xStar (k + 1)) ≤
      infBregmanDist ω (optSet f) (x k) (xStar k) :=
  le_infBregmanDist ω hne fun _ hy ↦
    (infBregmanDist_le ω (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq (k + 1)) hy).trans
      (bregmanDist_succ_le_of_mem_optSet hμ hω hf hL hseq htk hy)

/-- Monotone non-increase (`Antitone`) of `k ↦ infBregmanDist ω (optSet f) (x k) (xStar k)`. -/
theorem antitone_infBregmanDist_of_mem_optSet {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar)
    (hstep : ∀ k : ℕ, IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k ∈ Set.Icc 0 (2 * μ / L)) :
    Antitone fun k : ℕ ↦ infBregmanDist ω (optSet f) (x k) (xStar k) :=
  antitone_nat_of_succ_le fun k ↦
    infBregmanDist_succ_le_of_mem_optSet hμ hω hf hL hne hseq (hstep k)

end FiniteDimInfimalOptSet

end InfimalBregmanDist

/-! ### Theorem `thrate`: Monotonicity and Sublinear Convergence Rates -/

section SublinearConvergence

/-- Repaired sublinear rate multiplier `τ * (2 * μ - L * τ) * μ / (4 * ν ^ 2 * c₀)` from
`\eqref{sublinear0}` (fixing the missing square on `ν` in `N-LBreI.tex:687`). -/
@[expose] noncomputable def quadSublinearRate (μ L ν c₀ τ : ℝ) : ℝ :=
  τ * (2 * μ - L * τ) * μ / (4 * ν ^ 2 * c₀)

/-- Definitional unfolding of `quadSublinearRate`. -/
theorem quadSublinearRate_def (μ L ν c₀ τ : ℝ) :
    quadSublinearRate μ L ν c₀ τ = τ * (2 * μ - L * τ) * μ / (4 * ν ^ 2 * c₀) := rfl

/-- Evaluation formula for `quadSublinearRate`. -/
@[simp, grind =] theorem quadSublinearRate_apply (μ L ν c₀ τ : ℝ) :
    quadSublinearRate μ L ν c₀ τ = τ * (2 * μ - L * τ) * μ / (4 * ν ^ 2 * c₀) := rfl

/-- Nonnegativity of `quadSublinearRate` for `τ ∈ Set.Icc 0 (2 * μ / L)`. -/
theorem quadSublinearRate_nonneg {μ L ν c₀ τ : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) (hc₀ : 0 ≤ c₀)
    (hτ : τ ∈ Set.Icc 0 (2 * μ / L)) : 0 ≤ quadSublinearRate μ L ν c₀ τ :=
  div_nonneg (mul_nonneg (mul_nonneg hτ.1 (by linarith [(le_div_iff₀ hL).mp hτ.2])) hμ)
    (by positivity)

/-- Strict positivity of `quadSublinearRate` for `τ ∈ Set.Ioo 0 (2 * μ / L)` and `ν, c₀ > 0`. -/
theorem quadSublinearRate_pos {μ L ν c₀ τ : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hν : 0 < ν)
    (hc₀ : 0 < c₀) (hτ : τ ∈ Set.Ioo 0 (2 * μ / L)) : 0 < quadSublinearRate μ L ν c₀ τ :=
  div_pos (mul_pos (mul_pos hτ.1 (by linarith [(lt_div_iff₀ hL).mp hτ.2])) hμ) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma sub_optVal_le_norm_gradient_mul_norm {L : ℝ} {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hL : IsGradientLipschitz L f) {x z : E} (hz : z ∈ optSet f) :
    f x - optVal f ≤ ‖gradient f x‖ * ‖z - x‖ := by
  have htan := hf.add_inner_le_of_hasFDerivAt (hL.hasLipschitzGrad.hasFDerivAt x) z
  have hle : f x - optVal f ≤ ⟪gradient f x, x - z⟫_ℝ := by
    rw [show x - z = -(z - x) by abel, inner_neg_right]
    linarith [(optVal_eq_of_mem_optSet hz).symm]
  rw [norm_sub_rev z x]
  exact hle.trans (real_inner_le_norm _ _)

/-- Core step inequality `\eqref{term1}` in the proof of Theorem `\ref{thrate}`. -/
theorem bregmanDist_step_sub_le {L : ℝ} {ω f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ} (htk : 0 ≤ t k) (y : E) :
    t k * (f (x (k + 1)) - f y) - L * t k / 2 * ‖x (k + 1) - x k‖ ^ 2 ≤
      bregmanDist ω (xStar k) y (x k) - bregmanDist ω (xStar (k + 1)) y (x (k + 1)) -
        bregmanDist ω (xStar k) (x (k + 1)) (x k) := by
  have h3 := bregmanDist_three_point ω (xStar (k + 1)) (xStar k) y (x (k + 1)) (x k)
  have hconv := hf.add_inner_le_of_hasFDerivAt (hL.hasLipschitzGrad.hasFDerivAt (x k)) y
  have hsm := hL.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq (x k) (x (k + 1))
  have hlin : ⟪gradient f (x k), y - x (k + 1)⟫_ℝ ≤
      f y - f (x (k + 1)) + L / 2 * ‖x (k + 1) - x k‖ ^ 2 := by
    rw [show y - x (k + 1) = (y - x k) - (x (k + 1) - x k) by abel, inner_sub_right]; linarith
  have hneg : ⟪xStar k - xStar (k + 1), y - x (k + 1)⟫_ℝ =
      t k * ⟪gradient f (x k), y - x (k + 1)⟫_ℝ := by
    rw [show xStar k - xStar (k + 1) = t k • gradient f (x k) by rw [hseq.step_dual k]; abel,
      real_inner_smul_left]
  linarith [mul_le_mul_of_nonneg_left hlin htk]

/-- One-step objective difference bound `\eqref{more7}` for `0 ≤ t k`. -/
theorem mul_sub_succ_le_of_isCutProjectSeq {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ} (htk : 0 ≤ t k) :
    t k * (f (x (k + 1)) - f (x k)) ≤ (L * t k / 2 - μ) * ‖x (k + 1) - x k‖ ^ 2 := by
  have hterm := bregmanDist_step_sub_le hf hL hseq htk (x k); rw [bregmanDist_self] at hterm
  have h1 := bregmanDist_ge_half_mul_norm_sq hω
    (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq k) (p := x (k + 1))
  have h2 := bregmanDist_ge_half_mul_norm_sq hω
    (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq (k + 1)) (p := x k)
  rw [norm_sub_rev (x k) (x (k + 1))] at h2; linarith

/-- **Theorem `\ref{thrate}` (Part 1, monotonicity)**: `k ↦ f (x k)` is `Antitone` when
`∀ k, t k ∈ Set.Ioc 0 (2 * μ / L)`. -/
theorem thrate_antitone {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω)
    (hf : ConvexOn ℝ Set.univ f) (hL : IsGradientLipschitz L f) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) (ht : ∀ k : ℕ, t k ∈ Set.Ioc 0 (2 * μ / L)) :
    Antitone fun k : ℕ ↦ f (x k) := antitone_nat_of_succ_le fun k ↦ by
  have h7 := mul_sub_succ_le_of_isCutProjectSeq hμ hω hf hL hseq (ht k).1.le
  have hle : L * t k / 2 - μ ≤ 0 := by linarith [(le_div_iff₀ hL.pos).mp (ht k).2]
  linarith [nonpos_of_mul_nonpos_right
    (h7.trans (mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _))) (ht k).1]

/-- **Theorem `\ref{thrate}` (Part 2, `\eqref{sublinear}`)**: when `∀ k, t k ∈ Set.Ioc 0 (μ / L)`
and `(optSet f).Nonempty`, `f (x (T + 1)) - optVal f ≤ c₀ / ∑ k ∈ range (T + 1), t k`. -/
theorem thrate_sublinear {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω)
    (hf : ConvexOn ℝ Set.univ f) (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty)
    {t : ℕ → ℝ} {x xStar : ℕ → E} (hseq : IsCutProjectSeq ω f t x xStar)
    (ht : ∀ k : ℕ, t k ∈ Set.Ioc 0 (μ / L)) (T : ℕ) : f (x (T + 1)) - optVal f ≤
      infBregmanDist ω (optSet f) (x 0) (xStar 0) / ∑ k ∈ Finset.range (T + 1), t k := by
  have hanti := thrate_antitone hμ hω hf hL hseq fun k ↦
    ⟨(ht k).1, (ht k).2.trans (div_le_div_of_nonneg_right (by linarith) hL.pos.le)⟩
  have hS := Finset.sum_pos (fun k (_ : k ∈ Finset.range (T + 1)) ↦ (ht k).1)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
  refine (le_div_iff₀ hS).mpr (le_infBregmanDist ω hne fun y hy ↦ ?_)
  have hfy : f y = optVal f := (optVal_eq_of_mem_optSet hy).symm
  have hstep (k : ℕ) : t k * (f (x (k + 1)) - f y) ≤
      bregmanDist ω (xStar k) y (x k) - bregmanDist ω (xStar (k + 1)) y (x (k + 1)) := by
    have hterm := bregmanDist_step_sub_le hf hL hseq (ht k).1.le y
    have hsc := bregmanDist_ge_half_mul_norm_sq hω
      (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq k) (p := x (k + 1))
    linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith [(le_div_iff₀ hL.pos).mp (ht k).2] :
      L * t k / 2 - μ / 2 ≤ 0) (sq_nonneg ‖x (k + 1) - x k‖)]
  have hsum := (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq
    (Finset.sum_range_sub' (fun k ↦ bregmanDist ω (xStar k) y (x k)) (T + 1))
  have hmono : (f (x (T + 1)) - optVal f) * ∑ k ∈ Finset.range (T + 1), t k ≤
      ∑ k ∈ Finset.range (T + 1), t k * (f (x (k + 1)) - f y) := by
    rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (by linarith [hanti (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]) (ht k).1.le
  linarith [bregmanDist_nonneg_of_mem_subdiff ω
    (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq (T + 1)) (p := y)]

/-- Convergence `f (x k) → optVal f` whenever the step-size partial sums diverge to `+∞`. -/
theorem tendsto_apply_optVal_of_tendsto_sum {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) (ht : ∀ k : ℕ, t k ∈ Set.Ioc 0 (μ / L))
    (hsum : Tendsto (fun T : ℕ ↦ ∑ k ∈ Finset.range (T + 1), t k) atTop atTop) :
    Tendsto (fun k : ℕ ↦ f (x k)) atTop (𝓝 (optVal f)) := by
  have hsub : Tendsto (fun k : ℕ ↦ f (x k) - optVal f) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp <| squeeze_zero
      (fun T ↦ sub_optVal_nonneg_of_nonempty hne (x (T + 1)))
      (thrate_sublinear hμ hω hf hL hne hseq ht) (tendsto_const_nhds.div_atTop hsum)
  simpa using hsub.add_const (optVal f)

/-- Convergence `f (x k) → optVal f` for a constant step size `t k = c ∈ Set.Ioc 0 (μ / L)`. -/
theorem tendsto_apply_optVal_of_const_step {μ L c : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) (hc : c ∈ Set.Ioc 0 (μ / L)) (ht : ∀ k : ℕ, t k = c) :
    Tendsto (fun k : ℕ ↦ f (x k)) atTop (𝓝 (optVal f)) :=
  tendsto_apply_optVal_of_tendsto_sum hμ hω hf hL hne hseq (fun k ↦ (ht k) ▸ hc) <| by
    simpa [ht, Finset.sum_const, nsmul_eq_mul] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_mul_const hc.1

/-- One-step gradient-norm decrease `\eqref{more8}` when `ω` is `ν`-gradient-Lipschitz and
`t k ∈ Set.Ioo 0 (2 * μ / L)`. -/
theorem sub_succ_le_mul_norm_gradient_sq {μ L ν : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hν : IsGradientLipschitz ν ω) {t : ℕ → ℝ}
    {x xStar : ℕ → E} (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ}
    (htk : t k ∈ Set.Ioo 0 (2 * μ / L)) : f (x (k + 1)) - f (x k) ≤
      -(t k * (2 * μ - L * t k) / (2 * ν ^ 2)) * ‖gradient f (x k)‖ ^ 2 := by
  have hgrad (j : ℕ) : xStar j = gradient ω (x j) := by
    have hm := mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq j
    rwa [bregmanSubdiff_eq_singleton_gradient (UniformConvexOn.convexOn hω fun _ ↦ by positivity)
      (hν.hasLipschitzGrad.hasFDerivAt (x j)).differentiableAt, mem_singleton_iff] at hm
  have hnorm : t k * ‖gradient f (x k)‖ ≤ ν * ‖x (k + 1) - x k‖ := by
    have hlip := hν.hasLipschitzGrad.lipschitz (x k) (x (k + 1))
    rw [← hgrad k, ← hgrad (k + 1), show xStar k - xStar (k + 1) = t k • gradient f (x k)
      by rw [hseq.step_dual k]; abel, norm_smul, Real.norm_of_nonneg htk.1.le,
      norm_sub_rev (x k) (x (k + 1))] at hlip
    exact hlip
  have hdiv : (t k) ^ 2 / ν ^ 2 * ‖gradient f (x k)‖ ^ 2 ≤ ‖x (k + 1) - x k‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hν.pos)]
    nlinarith [mul_self_le_mul_self (mul_nonneg htk.1.le (norm_nonneg _)) hnorm]
  have hcomb := (mul_sub_succ_le_of_isCutProjectSeq hμ hω hf hL hseq htk.1.le).trans
    (mul_le_mul_of_nonpos_left hdiv (by linarith [(lt_div_iff₀ hL.pos).mp htk.2]))
  rw [show (L * t k / 2 - μ) * ((t k) ^ 2 / ν ^ 2 * ‖gradient f (x k)‖ ^ 2) =
      t k * (-(t k * (2 * μ - L * t k) / (2 * ν ^ 2)) * ‖gradient f (x k)‖ ^ 2) by
    field_simp [htk.1.ne', hν.pos.ne']; ring] at hcomb
  exact le_of_mul_le_mul_left hcomb htk.1

/-- Gradient lower bound `\eqref{more0}` along Algorithm `\ref{ITS}`. -/
theorem mul_sub_optVal_sq_le_infBregmanDist_mul_norm_gradient_sq {μ L : ℝ} {ω f : E → ℝ}
    (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) (ht : ∀ k : ℕ, t k ∈ Set.Icc 0 (2 * μ / L)) (k : ℕ) :
    μ / 2 * (f (x k) - optVal f) ^ 2 ≤
      infBregmanDist ω (optSet f) (x 0) (xStar 0) * ‖gradient f (x k)‖ ^ 2 := by
  have hmul : ∀ y ∈ optSet f, μ / 2 * (f (x k) - optVal f) ^ 2 ≤
      ‖gradient f (x k)‖ ^ 2 * bregmanDist ω (xStar 0) y (x 0) := fun y hy ↦ by
    have hsq : (f (x k) - optVal f) ^ 2 ≤ ‖gradient f (x k)‖ ^ 2 * ‖y - x k‖ ^ 2 := by
      nlinarith [mul_self_le_mul_self (sub_optVal_nonneg_of_nonempty hne (x k))
        (sub_optVal_le_norm_gradient_mul_norm hf hL hy)]
    have hbreg := (bregmanDist_ge_half_mul_norm_sq hω
      (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq k) (p := y)).trans
      (antitone_bregmanDist_of_mem_optSet hμ hω hf hL hseq (fun j ↦ Or.inr (ht j)) hy k.zero_le)
    linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ μ / 2),
      mul_le_mul_of_nonneg_left hbreg (sq_nonneg ‖gradient f (x k)‖)]
  rcases eq_or_lt_of_le (sq_nonneg ‖gradient f (x k)‖) with h0 | hpos
  · obtain ⟨y, hy⟩ := hne; have h1 := hmul y hy; rw [← h0] at h1 ⊢; linarith
  · exact (div_le_iff₀ hpos).mp <| le_infBregmanDist ω hne fun y hy ↦
      (div_le_iff₀ hpos).mpr (by linarith [hmul y hy])

/-- Quadratic descent step `\eqref{more1}` with `quadSublinearRate` (with `4 * ν ^ 2 * c₀`). -/
theorem quadSublinearRate_mul_sq_le_sub {μ L ν : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hν : IsGradientLipschitz ν ω) (hne : (optSet f).Nonempty)
    {t : ℕ → ℝ} {x xStar : ℕ → E} (hseq : IsCutProjectSeq ω f t x xStar)
    (ht : ∀ k : ℕ, t k ∈ Set.Ioo 0 (2 * μ / L)) (k : ℕ) :
    quadSublinearRate μ L ν (infBregmanDist ω (optSet f) (x 0) (xStar 0)) (t k) *
        (f (x k) - optVal f) ^ 2 ≤ (f (x k) - optVal f) - (f (x (k + 1)) - optVal f) := by
  let c₀ : ℝ := infBregmanDist ω (optSet f) (x 0) (xStar 0)
  rcases (infBregmanDist_nonneg ω (optSet f) hseq.init).eq_or_lt with hc0 | hc0_pos
  · have hlt := thrate_antitone hμ hω hf hL hseq (fun j ↦ Ioo_subset_Ioc_self (ht j)) k.le_succ
    simp [← hc0]; linarith
  · have hmore8 := sub_succ_le_mul_norm_gradient_sq hμ hω hf hL hν hseq (ht k)
    have hmore0 := mul_sub_optVal_sq_le_infBregmanDist_mul_norm_gradient_sq hμ hω hf hL hne hseq
      (fun j ↦ Ioo_subset_Icc_self (ht j)) k
    have hgrad_lb : μ / (2 * c₀) * (f (x k) - optVal f) ^ 2 ≤ ‖gradient f (x k)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * c₀)]; linarith
    have hmul := mul_le_mul_of_nonneg_left hgrad_lb (div_nonneg (mul_nonneg (ht k).1.le
      (by linarith [(lt_div_iff₀ hL.pos).mp (ht k).2])) (by positivity) :
        0 ≤ t k * (2 * μ - L * t k) / (2 * ν ^ 2))
    rw [show t k * (2 * μ - L * t k) / (2 * ν ^ 2) * (μ / (2 * c₀) * (f (x k) - optVal f) ^ 2) =
      quadSublinearRate μ L ν c₀ (t k) * (f (x k) - optVal f) ^ 2 by
      rw [quadSublinearRate_apply]; field_simp [hν.pos.ne', hc0_pos.ne']; ring] at hmul
    linarith

private lemma quad_descent_variable_le_anchored {Δ h : ℕ → ℝ} (hΔ : ∀ k : ℕ, 0 ≤ Δ k)
    (hanti : Antitone Δ) (hh : ∀ k : ℕ, 0 ≤ h k)
    (hstep : ∀ k : ℕ, h k * (Δ k) ^ 2 ≤ Δ k - Δ (k + 1)) (T : ℕ) :
    Δ (T + 1) ≤ Δ 0 / (1 + Δ 0 * ∑ k ∈ Finset.range (T + 1), h k) := by
  have hden : 0 < 1 + Δ 0 * ∑ k ∈ Finset.range (T + 1), h k := by
    linarith [mul_nonneg (hΔ 0) (Finset.sum_nonneg (s := Finset.range (T + 1)) fun k _ ↦ hh k)]
  rcases (hΔ (T + 1)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact div_nonneg (hΔ 0) hden.le
  · have hpos_le (k : ℕ) (hk : k ≤ T + 1) : 0 < Δ k := hpos.trans_le (hanti hk)
    have hpos0 := hpos_le 0 (Nat.zero_le _)
    have htele (k : ℕ) (hk : k ∈ Finset.range (T + 1)) : h k ≤ 1 / Δ (k + 1) - 1 / Δ k := by
      have hdk := hpos_le k (Nat.le_of_lt (Finset.mem_range.mp hk))
      have hdk1 := hpos_le (k + 1) (Finset.mem_range.mp hk)
      have hmul : h k ≤ h k * (Δ k / Δ (k + 1)) := by
        simpa using mul_le_mul_of_nonneg_left ((one_le_div hdk1).mpr (hanti k.le_succ)) (hh k)
      have hdiv := div_le_div_of_nonneg_right (hstep k) (mul_pos hdk hdk1).le
      rw [show h k * (Δ k) ^ 2 / (Δ k * Δ (k + 1)) = h k * (Δ k / Δ (k + 1)) by
          field_simp [hdk.ne', hdk1.ne'], show (Δ k - Δ (k + 1)) / (Δ k * Δ (k + 1)) =
          1 / Δ (k + 1) - 1 / Δ k by field_simp [hdk.ne', hdk1.ne']] at hdiv
      linarith
    have hm := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum htele).trans_eq
      (Finset.sum_range_sub (fun k ↦ 1 / Δ k) (T + 1))) hpos0.le
    rw [mul_sub, mul_one_div, mul_one_div, div_self hpos0.ne'] at hm
    have hinv : 1 + Δ 0 * ∑ k ∈ Finset.range (T + 1), h k ≤ Δ 0 / Δ (T + 1) := by linarith
    rw [le_div_iff₀ hden]; rw [le_div_iff₀ hpos] at hinv; linarith

/-- **Theorem `\ref{thrate}` (Part 3, `\eqref{sublinear0}` with repaired `4 * ν ^ 2 * c₀`)**. -/
theorem thrate_sublinear_smooth {μ L ν : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hν : IsGradientLipschitz ν ω) (hne : (optSet f).Nonempty)
    {t : ℕ → ℝ} {x xStar : ℕ → E} (hseq : IsCutProjectSeq ω f t x xStar)
    (ht : ∀ k : ℕ, t k ∈ Set.Ioo 0 (2 * μ / L)) (T : ℕ) :
    f (x (T + 1)) - optVal f ≤ (f (x 0) - optVal f) / (1 + (f (x 0) - optVal f) *
      ∑ k ∈ Finset.range (T + 1),
        quadSublinearRate μ L ν (infBregmanDist ω (optSet f) (x 0) (xStar 0)) (t k)) :=
  quad_descent_variable_le_anchored (fun k ↦ sub_optVal_nonneg_of_nonempty hne (x k))
    (fun _ _ hij ↦ sub_le_sub_right
      (thrate_antitone hμ hω hf hL hseq (fun k ↦ Ioo_subset_Ioc_self (ht k)) hij) _)
    (fun k ↦ quadSublinearRate_nonneg hμ.le hL.pos (infBregmanDist_nonneg ω (optSet f) hseq.init)
      (Ioo_subset_Icc_self (ht k)))
    (quadSublinearRate_mul_sq_le_sub hμ hω hf hL hν hne hseq ht) T

/-- **Theorem `\ref{thrate}`** (packaged): combines `thrate_antitone`, `\eqref{sublinear}`, and
repaired `\eqref{sublinear0}`. -/
theorem thrate {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω)
    (hf : ConvexOn ℝ Set.univ f) (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty)
    {t : ℕ → ℝ} {x xStar : ℕ → E} (hseq : IsCutProjectSeq ω f t x xStar) :
    ((∀ k : ℕ, t k ∈ Set.Ioc 0 (2 * μ / L)) → Antitone fun k : ℕ ↦ f (x k)) ∧
      ((∀ k : ℕ, t k ∈ Set.Ioc 0 (μ / L)) → ∀ T : ℕ, f (x (T + 1)) - optVal f ≤
        infBregmanDist ω (optSet f) (x 0) (xStar 0) / ∑ k ∈ Finset.range (T + 1), t k) ∧
      (∀ {ν : ℝ}, IsGradientLipschitz ν ω → (∀ k : ℕ, t k ∈ Set.Ioo 0 (2 * μ / L)) →
        ∀ T : ℕ, f (x (T + 1)) - optVal f ≤ (f (x 0) - optVal f) /
          (1 + (f (x 0) - optVal f) * ∑ k ∈ Finset.range (T + 1),
            quadSublinearRate μ L ν (infBregmanDist ω (optSet f) (x 0) (xStar 0)) (t k))) :=
  ⟨thrate_antitone hμ hω hf hL hseq, thrate_sublinear hμ hω hf hL hne hseq,
    fun hν ht T ↦ thrate_sublinear_smooth hμ hω hf hL hν hne hseq ht T⟩

end SublinearConvergence

/-! ### Growth Conditions and Theorem `mainth01` (Linear Convergence) -/

section BregmanGrowthDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bregman distance growth condition `\eqref{Bregcond}`: `0 < γ` and
`γ * infBregmanDist ω (optSet f) x xStar ≤ f x - optVal f` for all `x` and `xStar ∈ ∂ω(x)`. -/
@[expose] noncomputable def HasBregmanGrowth (ω f : E → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ x xStar : E, xStar ∈ bregmanSubdiff ω x →
    γ * infBregmanDist ω (optSet f) x xStar ≤ f x - optVal f

/-- Definitional unfolding of `HasBregmanGrowth`. -/
theorem hasBregmanGrowth_def (ω f : E → ℝ) (γ : ℝ) : HasBregmanGrowth ω f γ =
    (0 < γ ∧ ∀ x xStar : E, xStar ∈ bregmanSubdiff ω x →
      γ * infBregmanDist ω (optSet f) x xStar ≤ f x - optVal f) := rfl

/-- Characterization of `HasBregmanGrowth`. -/
@[simp, grind =] theorem hasBregmanGrowth_iff {ω f : E → ℝ} {γ : ℝ} : HasBregmanGrowth ω f γ ↔
    0 < γ ∧ ∀ x xStar : E, xStar ∈ bregmanSubdiff ω x →
      γ * infBregmanDist ω (optSet f) x xStar ≤ f x - optVal f := Iff.rfl

/-- Positivity of `γ` in `HasBregmanGrowth`. -/
theorem HasBregmanGrowth.pos {ω f : E → ℝ} {γ : ℝ} (h : HasBregmanGrowth ω f γ) : 0 < γ := h.1

/-- Pointwise Bregman growth bound from `HasBregmanGrowth`. -/
theorem HasBregmanGrowth.bound {ω f : E → ℝ} {γ : ℝ} (h : HasBregmanGrowth ω f γ) {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) :
    γ * infBregmanDist ω (optSet f) x xStar ≤ f x - optVal f := h.2 x xStar hx

/-- Subset-restricted Bregman distance growth condition on `xStar ∈ ∂ω(x) ∩ S`. -/
@[expose] noncomputable def HasBregmanGrowthOn (ω f : E → ℝ) (S : Set E) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ x xStar : E, xStar ∈ bregmanSubdiff ω x → xStar ∈ S →
    γ * infBregmanDist ω (optSet f) x xStar ≤ f x - optVal f

/-- Definitional unfolding of `HasBregmanGrowthOn`. -/
theorem hasBregmanGrowthOn_def (ω f : E → ℝ) (S : Set E) (γ : ℝ) :
    HasBregmanGrowthOn ω f S γ = (0 < γ ∧ ∀ x xStar : E, xStar ∈ bregmanSubdiff ω x →
      xStar ∈ S → γ * infBregmanDist ω (optSet f) x xStar ≤ f x - optVal f) := rfl

/-- Characterization of `HasBregmanGrowthOn`. -/
@[simp, grind =] theorem hasBregmanGrowthOn_iff {ω f : E → ℝ} {S : Set E} {γ : ℝ} :
    HasBregmanGrowthOn ω f S γ ↔ 0 < γ ∧ ∀ x xStar : E, xStar ∈ bregmanSubdiff ω x →
      xStar ∈ S → γ * infBregmanDist ω (optSet f) x xStar ≤ f x - optVal f := Iff.rfl

/-- Positivity of `γ` in `HasBregmanGrowthOn`. -/
theorem HasBregmanGrowthOn.pos {ω f : E → ℝ} {S : Set E} {γ : ℝ}
    (h : HasBregmanGrowthOn ω f S γ) : 0 < γ := h.1

/-- Pointwise Bregman growth bound on `S` from `HasBregmanGrowthOn`. -/
theorem HasBregmanGrowthOn.bound {ω f : E → ℝ} {S : Set E} {γ : ℝ}
    (h : HasBregmanGrowthOn ω f S γ) {x xStar : E} (hx : xStar ∈ bregmanSubdiff ω x)
    (hxS : xStar ∈ S) : γ * infBregmanDist ω (optSet f) x xStar ≤ f x - optVal f :=
  h.2 x xStar hx hxS

/-- Global `HasBregmanGrowth` restricts to `HasBregmanGrowthOn` on any `S`. -/
theorem HasBregmanGrowth.hasBregmanGrowthOn {ω f : E → ℝ} {γ : ℝ}
    (h : HasBregmanGrowth ω f γ) (S : Set E) : HasBregmanGrowthOn ω f S γ :=
  ⟨h.pos, fun _ _ hx _ ↦ h.bound hx⟩

/-- Equivalence between `HasBregmanGrowth ω f γ` and `HasBregmanGrowthOn ω f Set.univ γ`. -/
theorem hasBregmanGrowth_iff_hasBregmanGrowthOn_univ {ω f : E → ℝ} {γ : ℝ} :
    HasBregmanGrowth ω f γ ↔ HasBregmanGrowthOn ω f Set.univ γ :=
  ⟨fun h ↦ h.hasBregmanGrowthOn Set.univ, fun h ↦ ⟨h.pos, fun _ _ hx ↦ h.bound hx trivial⟩⟩

end BregmanGrowthDefs

section QuadraticGrowthDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Quadratic growth condition `\eqref{QGcond}`: `0 < η` and
`η / 2 * Metric.infDist x (optSet f) ^ 2 ≤ f x - optVal f` for all `x : E`. -/
@[expose] noncomputable def HasQuadraticGrowth (f : E → ℝ) (η : ℝ) : Prop :=
  0 < η ∧ ∀ x : E, η / 2 * Metric.infDist x (optSet f) ^ 2 ≤ f x - optVal f

/-- Definitional unfolding of `HasQuadraticGrowth`. -/
theorem hasQuadraticGrowth_def (f : E → ℝ) (η : ℝ) : HasQuadraticGrowth f η =
    (0 < η ∧ ∀ x : E, η / 2 * Metric.infDist x (optSet f) ^ 2 ≤ f x - optVal f) := rfl

/-- Characterization of `HasQuadraticGrowth`. -/
@[simp, grind =] theorem hasQuadraticGrowth_iff {f : E → ℝ} {η : ℝ} : HasQuadraticGrowth f η ↔
    0 < η ∧ ∀ x : E, η / 2 * Metric.infDist x (optSet f) ^ 2 ≤ f x - optVal f := Iff.rfl

/-- Positivity of `η` in `HasQuadraticGrowth`. -/
theorem HasQuadraticGrowth.pos {f : E → ℝ} {η : ℝ} (h : HasQuadraticGrowth f η) : 0 < η := h.1

/-- Pointwise quadratic growth bound from `HasQuadraticGrowth`. -/
theorem HasQuadraticGrowth.bound {f : E → ℝ} {η : ℝ} (h : HasQuadraticGrowth f η) (x : E) :
    η / 2 * Metric.infDist x (optSet f) ^ 2 ≤ f x - optVal f := h.2 x

end QuadraticGrowthDefs

section FiniteDimLinearConv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A globally convex real function on a finite-dimensional space has nonempty subdifferential. -/
theorem nonempty_bregmanSubdiff_of_convexOn {ω : E → ℝ} (hω : ConvexOn ℝ Set.univ ω) (x : E) :
    (bregmanSubdiff ω x).Nonempty := by
  have hep : Convex ℝ {p : E × ℝ | (ω p.1 : EReal) ≤ (p.2 : EReal)} := by
    convert TauCeti.convexOn_iff_convex_epigraph_ite.mp hω using 3 with p; simp
  have hdom : {z : E | (ω z : EReal) ≠ ⊤} = Set.univ := by ext z; simp [EReal.coe_ne_top]
  obtain ⟨xStar, hxStar⟩ := TauCeti.nonempty_subdifferential_of_mem_interior hep
    (fun _ ↦ EReal.coe_ne_bot _) (by rw [hdom, interior_univ]; exact mem_univ x)
  exact ⟨xStar, mem_bregmanSubdiff_iff_mem_subdifferential_coe.mpr hxStar⟩

/-- **Quadratic growth `\eqref{desc001}` from Bregman distance growth**. -/
theorem hasQuadraticGrowth_of_hasBregmanGrowth {μ γ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hne : (optSet f).Nonempty)
    (hbg : HasBregmanGrowth ω f γ) : HasQuadraticGrowth f (γ * μ) := by
  refine ⟨mul_pos hbg.pos hμ, fun x ↦ ?_⟩
  obtain ⟨xStar, hxStar⟩ := nonempty_bregmanSubdiff_of_convexOn
    (UniformConvexOn.convexOn hω (fun _ ↦ by positivity)) x
  have h1 := mul_le_mul_of_nonneg_left
    (half_mul_infDist_sq_le_infBregmanDist hμ.le hω hne hxStar) hbg.pos.le
  linarith [hbg.bound hxStar, show γ * μ / 2 * Metric.infDist x (optSet f) ^ 2 =
    γ * (μ / 2 * Metric.infDist x (optSet f) ^ 2) by ring]

/-- Pointwise Polyak–Łojasiewicz inequality (squared form) from pointwise quadratic growth. -/
theorem pl_ineq_sq_at {L η : ℝ} {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) (hη : 0 ≤ η) {x : E}
    (hqg : η / 2 * Metric.infDist x (optSet f) ^ 2 ≤ f x - optVal f) :
    η / 2 * (f x - optVal f) ≤ ‖gradient f x‖ ^ 2 := by
  obtain ⟨z, hzm, hzd⟩ :=
    (isClosed_optSet hL.hasLipschitzGrad.continuous).exists_infDist_eq_dist hne x
  have hnn := sub_optVal_nonneg_of_nonempty hne x
  have hcs := (sub_optVal_le_norm_gradient_mul_norm hf hL hzm (x := x)).trans_eq
    (by rw [norm_sub_rev z x, ← dist_eq_norm, ← hzd])
  have hsq : (f x - optVal f) ^ 2 ≤ ‖gradient f x‖ ^ 2 * Metric.infDist x (optSet f) ^ 2 := by
    nlinarith [mul_self_le_mul_self hnn hcs]
  rcases hnn.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact sq_nonneg _
  · refine le_of_mul_le_mul_right ?_ hpos
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ η / 2),
      mul_le_mul_of_nonneg_left hqg (sq_nonneg ‖gradient f x‖)]

/-- Pointwise Polyak–Łojasiewicz inequality `\eqref{PL0}` from pointwise quadratic growth. -/
theorem pl_ineq_at {L η : ℝ} {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) (hη : 0 ≤ η) {x : E}
    (hqg : η / 2 * Metric.infDist x (optSet f) ^ 2 ≤ f x - optVal f) :
    Real.sqrt (η / 2) * Real.sqrt (f x - optVal f) ≤ ‖gradient f x‖ := by
  have hrt := Real.sqrt_le_sqrt (pl_ineq_sq_at hf hL hne hη hqg)
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at hrt

/-- Global Polyak–Łojasiewicz inequality (squared form) from `HasQuadraticGrowth`. -/
theorem pl_ineq_sq_of_hasQuadraticGrowth {L η : ℝ} {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty)
    (hqg : HasQuadraticGrowth f η) (x : E) : η / 2 * (f x - optVal f) ≤ ‖gradient f x‖ ^ 2 :=
  pl_ineq_sq_at hf hL hne hqg.pos.le (hqg.bound x)

/-- Global Polyak–Łojasiewicz inequality `\eqref{PL0}` from `HasQuadraticGrowth`. -/
theorem pl_ineq_of_hasQuadraticGrowth {L η : ℝ} {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty)
    (hqg : HasQuadraticGrowth f η) (x : E) :
    Real.sqrt (η / 2) * Real.sqrt (f x - optVal f) ≤ ‖gradient f x‖ :=
  pl_ineq_at hf hL hne hqg.pos.le (hqg.bound x)

/-- One-step linear contraction of `infBregmanDist` at step `k` from pointwise Bregman growth. -/
theorem linconv_step_of_bregmanGrowth {μ L γ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) {k : ℕ}
    (htk : IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k = μ / L) (hγ : 0 ≤ γ)
    (hgrowth : γ * infBregmanDist ω (optSet f) (x k) (xStar k) ≤ f (x k) - optVal f) :
    infBregmanDist ω (optSet f) (x (k + 1)) (xStar (k + 1)) ≤
      (1 - (μ * γ / (2 * L)) ^ 2) * infBregmanDist ω (optSet f) (x k) (xStar k) := by
  have hdesc := infBregmanDist_succ_le_of_mem_optSet_isDualSol_or_eq hμ hω hf hL hne hseq htk
  have hqg : γ * μ / 2 * Metric.infDist (x k) (optSet f) ^ 2 ≤ f (x k) - optVal f := by
    have h1 := half_mul_infDist_sq_le_infBregmanDist hμ.le hω hne
      (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq k)
    linarith [mul_le_mul_of_nonneg_left h1 hγ]
  have hgrad := (mul_le_mul_of_nonneg_left hgrowth (by positivity : 0 ≤ γ * μ / 2)).trans
    (pl_ineq_sq_at hf hL hne (mul_nonneg hγ hμ.le) hqg)
  have hm := mul_le_mul_of_nonneg_left hgrad
    (by have := hL.pos; positivity : 0 ≤ μ / (2 * L ^ 2))
  rw [show μ / (2 * L ^ 2) * (γ * μ / 2 * (γ * infBregmanDist ω (optSet f) (x k) (xStar k))) =
    (μ * γ / (2 * L)) ^ 2 * infBregmanDist ω (optSet f) (x k) (xStar k) by
    field_simp [hL.pos.ne']] at hm
  linarith

private lemma traj_infBregmanDist_nonneg {μ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar) (j : ℕ) :
    0 ≤ infBregmanDist ω (optSet f) (x j) (xStar j) :=
  infBregmanDist_nonneg ω (optSet f) (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq j)

/-- Trajectory-level linear convergence (`\eqref{linconv1}`) assuming Bregman growth along
`(x, x*)`. -/
theorem linconv_of_trajectory_bregmanGrowth {μ L γ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar)
    (hstep : ∀ k : ℕ, IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k = μ / L) (hγ : 0 ≤ γ)
    (hgrowth : ∀ k : ℕ, γ * infBregmanDist ω (optSet f) (x k) (xStar k) ≤ f (x k) - optVal f)
    (k : ℕ) : infBregmanDist ω (optSet f) (x k) (xStar k) ≤
      (1 - (μ * γ / (2 * L)) ^ 2) ^ k * infBregmanDist ω (optSet f) (x 0) (xStar 0) := by
  simpa only [Nat.sub_zero] using Optimization.linear_descent_le_pow (γ := (μ * γ / (2 * L)) ^ 2)
    (k₀ := 0) (k := k) (Δ := fun j ↦ infBregmanDist ω (optSet f) (x j) (xStar j))
    (fun j _ ↦ traj_infBregmanDist_nonneg hμ hω hseq j) (fun j _ ↦ by
      linarith [linconv_step_of_bregmanGrowth hμ hω hf hL hne hseq (hstep j) hγ (hgrowth j)])
    (Nat.zero_le k)

/-- Automatic contraction bound `μ * γ / (2 * L) ≤ 1` when `x 0 ∉ optSet f`. -/
theorem le_one_of_trajectory_bregmanGrowth {μ L γ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar)
    (hstep : ∀ k : ℕ, IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k = μ / L) (hγ : 0 ≤ γ)
    (hgrowth : ∀ k : ℕ, γ * infBregmanDist ω (optSet f) (x k) (xStar k) ≤ f (x k) - optVal f)
    (hx0 : x 0 ∉ optSet f) : μ * γ / (2 * L) ≤ 1 := by
  have hsq1 : (μ * γ / (2 * L)) ^ 2 ≤ 1 := Optimization.le_one_of_linear_descent
    (fun j _ ↦ traj_infBregmanDist_nonneg hμ hω hseq j) (fun j _ ↦ by
      linarith [linconv_step_of_bregmanGrowth hμ hω hf hL hne hseq (hstep j) hγ (hgrowth j)])
    (infBregmanDist_pos_of_notMem hμ hω hne
      (isClosed_optSet hL.hasLipschitzGrad.continuous) hseq.init hx0)
  by_contra! hlt; nlinarith

/-- Linear convergence (`\eqref{linconv1}`) under `HasBregmanGrowthOn ω f S γ` when
`∀ k, xStar k ∈ S`. -/
theorem linconv_of_hasBregmanGrowthOn {μ L γ : ℝ} {ω f : E → ℝ} {S : Set E} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar)
    (hstep : ∀ k : ℕ, IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k = μ / L)
    (hbg : HasBregmanGrowthOn ω f S γ) (hS : ∀ k : ℕ, xStar k ∈ S) (k : ℕ) :
    infBregmanDist ω (optSet f) (x k) (xStar k) ≤
      (1 - (μ * γ / (2 * L)) ^ 2) ^ k * infBregmanDist ω (optSet f) (x 0) (xStar 0) :=
  linconv_of_trajectory_bregmanGrowth hμ hω hf hL hne hseq hstep hbg.pos.le
    (fun j ↦ hbg.bound (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq j) (hS j)) k

/-- **Theorem `\ref{mainth01}` (Linear convergence, `\eqref{linconv1}`)**: under exact dual steps
or constant `μ / L` and `HasBregmanGrowth ω f γ`, `d_k ≤ (1 - (μ * γ / (2 * L)) ^ 2) ^ k * d₀`. -/
theorem mainth01 {μ L γ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω)
    (hf : ConvexOn ℝ Set.univ f) (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty)
    {t : ℕ → ℝ} {x xStar : ℕ → E} (hseq : IsCutProjectSeq ω f t x xStar)
    (hstep : ∀ k : ℕ, IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k = μ / L)
    (hbg : HasBregmanGrowth ω f γ) (k : ℕ) :
    infBregmanDist ω (optSet f) (x k) (xStar k) ≤
      (1 - (μ * γ / (2 * L)) ^ 2) ^ k * infBregmanDist ω (optSet f) (x 0) (xStar 0) :=
  linconv_of_hasBregmanGrowthOn hμ hω hf hL hne hseq hstep (hbg.hasBregmanGrowthOn Set.univ)
    (fun _ ↦ trivial) k

/-- Limit `infBregmanDist ω (optSet f) (x k) (xStar k) → 0` under trajectory Bregman growth. -/
theorem tendsto_infBregmanDist_of_trajectory_bregmanGrowth {μ L γ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar)
    (hstep : ∀ k : ℕ, IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k = μ / L) (hγ : 0 < γ)
    (hgrowth : ∀ k : ℕ, γ * infBregmanDist ω (optSet f) (x k) (xStar k) ≤ f (x k) - optVal f) :
    Tendsto (fun k : ℕ ↦ infBregmanDist ω (optSet f) (x k) (xStar k)) atTop (𝓝 0) := by
  by_cases hx0 : x 0 ∈ optSet f
  · have h0 (k : ℕ) : infBregmanDist ω (optSet f) (x k) (xStar k) = 0 := by
      have h1 := linconv_of_trajectory_bregmanGrowth hμ hω hf hL hne hseq hstep hγ.le hgrowth k
      rw [infBregmanDist_eq_zero_of_mem ω hseq.init hx0, mul_zero] at h1
      exact le_antisymm h1 (traj_infBregmanDist_nonneg hμ hω hseq k)
    simp [h0]
  · have hle1 := le_one_of_trajectory_bregmanGrowth hμ hω hf hL hne hseq hstep hγ.le hgrowth hx0
    have hpos : 0 < μ * γ / (2 * L) := div_pos (mul_pos hμ hγ) (by linarith [hL.pos])
    have hr_nn : 0 ≤ 1 - (μ * γ / (2 * L)) ^ 2 := by nlinarith
    have hr_lt : 1 - (μ * γ / (2 * L)) ^ 2 < 1 := by nlinarith [sq_pos_of_pos hpos]
    exact squeeze_zero (traj_infBregmanDist_nonneg hμ hω hseq)
      (linconv_of_trajectory_bregmanGrowth hμ hω hf hL hne hseq hstep hγ.le hgrowth) <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const
        (infBregmanDist ω (optSet f) (x 0) (xStar 0))

/-- Convergence `Metric.infDist (x k) (optSet f) → 0` under trajectory Bregman growth. -/
theorem tendsto_infDist_optSet_of_trajectory_bregmanGrowth {μ L γ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar)
    (hstep : ∀ k : ℕ, IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k = μ / L) (hγ : 0 < γ)
    (hgrowth : ∀ k : ℕ, γ * infBregmanDist ω (optSet f) (x k) (xStar k) ≤ f (x k) - optVal f) :
    Tendsto (fun k : ℕ ↦ Metric.infDist (x k) (optSet f)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun k ↦ 2 / μ * infBregmanDist ω (optSet f) (x k) (xStar k)) atTop (𝓝 0) :=
    by simpa using (tendsto_infBregmanDist_of_trajectory_bregmanGrowth
      hμ hω hf hL hne hseq hstep hγ hgrowth).const_mul (2 / μ)
  have hsq : Tendsto (fun k ↦ Metric.infDist (x k) (optSet f) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by
      have h1 := half_mul_infDist_sq_le_infBregmanDist hμ.le hω hne
        (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq k)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / μ)
      linarith [show 2 / μ * (μ / 2 * Metric.infDist (x k) (optSet f) ^ 2) =
        Metric.infDist (x k) (optSet f) ^ 2 by field_simp [hμ.ne']]) hdiv
  simpa only [Real.sqrt_sq Metric.infDist_nonneg, Real.sqrt_zero] using hsq.sqrt

/-- Convergence `Metric.infDist (x k) (optSet f) → 0` under `HasBregmanGrowth ω f γ`. -/
theorem tendsto_infDist_optSet_of_hasBregmanGrowth {μ L γ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hL : IsGradientLipschitz L f) (hne : (optSet f).Nonempty) {t : ℕ → ℝ} {x xStar : ℕ → E}
    (hseq : IsCutProjectSeq ω f t x xStar)
    (hstep : ∀ k : ℕ, IsDualSol ω L f (x k) (xStar k) (t k) ∨ t k = μ / L)
    (hbg : HasBregmanGrowth ω f γ) :
    Tendsto (fun k : ℕ ↦ Metric.infDist (x k) (optSet f)) atTop (𝓝 0) :=
  tendsto_infDist_optSet_of_trajectory_bregmanGrowth hμ hω hf hL hne hseq hstep hbg.pos
    (fun k ↦ hbg.bound (mem_bregmanSubdiff_of_isCutProjectSeq hμ hω hseq k))

end FiniteDimLinearConv

/-! ### Counterexample to Missing `ν ^ 2` in `\eqref{sublinear0}` -/

section SublinearErratumCounterexample

/-- **Counterexample to the un-squared denominator `4 * ν * c₀` in `\eqref{sublinear0}`
(`N-LBreI.tex:687`)**: `ω(u) = 5 * u^2` (`μ = ν = 10`), `f(u) = u^2 / 2` (`L = 1`), `t_k = 1`,
`x_0 = 1`, `x*_0 = 10` gives `f(x_1) - f̄ = 81 / 200 > 20 / 59`. -/
theorem exists_sublinear_smooth_erratum_counterexample :
    let ω : ℝ → ℝ := fun u ↦ 5 * u ^ 2; let f : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let μ : ℝ := 10; let ν : ℝ := 10; let L : ℝ := 1; let t : ℕ → ℝ := fun _ ↦ 1
    let x : ℕ → ℝ := fun k ↦ (9 / 10 : ℝ) ^ k; let xStar : ℕ → ℝ := fun k ↦ 10 * (9 / 10 : ℝ) ^ k
    0 < μ ∧ StrongConvexOn Set.univ μ ω ∧ IsGradientLipschitz ν ω ∧
      ConvexOn ℝ Set.univ f ∧ IsGradientLipschitz L f ∧ (optSet f).Nonempty ∧
      IsCutProjectSeq ω f t x xStar ∧ (∀ k : ℕ, t k ∈ Set.Ioo 0 (2 * μ / L)) ∧
      (f (x 0) - optVal f) / (1 + (f (x 0) - optVal f) * (t 0 * (2 * μ - L * t 0) * μ /
        (4 * ν * infBregmanDist ω (optSet f) (x 0) (xStar 0)))) < f (x 1) - optVal f := by
  intro ω f μ ν L t x xStar
  have hbase := TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
  have hf_eq : f = fun u : ℝ ↦ ‖u‖ ^ 2 / 2 := by ext u; simp [f]
  have hf_hd (u : ℝ) : HasFDerivAt f ((InnerProductSpace.toDual ℝ ℝ) u) u := by
    rw [hf_eq]; exact (hbase.hasFDerivAt u).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hf_grad : gradient f = id :=
    funext fun u ↦ (hasGradientAt_iff_hasFDerivAt.mpr (hf_hd u)).gradient
  have hf_lip : IsGradientLipschitz L f := by
    rw [isGradientLipschitz_iff, hf_grad, hf_eq]; exact ⟨zero_lt_one, hbase⟩
  have hf_conv : ConvexOn ℝ Set.univ f := UniformConvexOn.convexOn
    (strongConvexOn_of_forall_add_inner_add_half_le (μ := 1)
      (fun u ↦ (hf_hd u).differentiableAt) fun u v ↦ by
        rw [hf_grad]; simp [f]; linarith [show 0 ≤ (u - v) ^ 2 by positivity])
    (fun _ ↦ by positivity)
  have hω_hd (u : ℝ) : HasFDerivAt ω ((InnerProductSpace.toDual ℝ ℝ) (10 * u)) u := by
    rw [show ω = (10 : ℝ) • f by ext v; simp [ω, f, smul_eq_mul]; ring]
    exact ((hf_hd u).const_smul (10 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
  have hω_grad : gradient ω = fun u ↦ 10 * u :=
    funext fun u ↦ (hasGradientAt_iff_hasFDerivAt.mpr (hω_hd u)).gradient
  have hω_sc : StrongConvexOn Set.univ μ ω :=
    strongConvexOn_of_forall_add_inner_add_half_le (fun u ↦ (hω_hd u).differentiableAt)
      fun u v ↦ by rw [hω_grad]; simp [ω, μ]; linarith
  have hω_lip : IsGradientLipschitz ν ω := isGradientLipschitz_of_differentiable (by norm_num)
    (fun u ↦ (hω_hd u).differentiableAt) fun u v ↦ by
      rw [hω_grad]; simp only [Real.norm_eq_abs, ν]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
  have hopt_set : optSet f = {0} := by
    ext y; simp only [mem_optSet_iff, mem_singleton_iff, f]
    exact ⟨fun h ↦ by have := h 0; norm_num at this; nlinarith [sq_nonneg y],
      fun h v ↦ by rw [h]; norm_num; positivity⟩
  have h0_mem : (0 : ℝ) ∈ optSet f := by rw [hopt_set]; rfl
  have hopt_val : optVal f = 0 := by simpa [f] using optVal_eq_of_mem_optSet h0_mem
  have hsub (k : ℕ) : xStar k ∈ bregmanSubdiff ω (x k) := mem_bregmanSubdiff_iff.mpr fun v ↦ by
    simp only [ω, x, xStar, RCLike.inner_apply, conj_trivial]
    linarith [show 0 ≤ 5 * (v - (9 / 10 : ℝ) ^ k) ^ 2 by positivity]
  have hseq : IsCutProjectSeq ω f t x xStar := ⟨hsub 0, fun k ↦ by
    have hd : xStar (k + 1) = xStar k - t k • gradient f (x k) := by
      rw [hf_grad]; simp only [xStar, x, t, id_eq, smul_eq_mul, one_mul, pow_succ]; ring
    exact ⟨hd ▸ eq_gradient_fenchelConj_of_mem_bregmanSubdiff (by norm_num) hω_sc (hsub _), hd⟩⟩
  have hc0 : infBregmanDist ω (optSet f) (x 0) (xStar 0) = 5 := by
    rw [hopt_set, infBregmanDist_def, Set.image_singleton, csInf_singleton]
    simp [bregmanDist_apply, ω, x, xStar]; norm_num
  refine ⟨by norm_num, hω_sc, hω_lip, hf_conv, hf_lip, ⟨0, h0_mem⟩, hseq,
    fun _ ↦ ⟨by norm_num, by norm_num [t, μ, L]⟩, ?_⟩
  rw [hopt_val, hc0]; simp only [f, x, t, μ, ν, L, pow_zero, pow_one]; norm_num

end SublinearErratumCounterexample

end Papers.arxiv_2404_09776
