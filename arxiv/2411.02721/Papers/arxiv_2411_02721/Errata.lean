module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Differentiability and Approximation of Probability Functions under Gaussian Mixture
   Models", arXiv:2411.02721, https://arxiv.org/abs/2411.02721. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02721.RadialFunction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counterexamples and Verified Repairs for Source Discrepancies

Genuine-carrier counterexamples and verified repairs for the five discrepancies in
`Differentiability_Gaussian_Mixture_Models.tex` (`arXiv:2411.02721`):

1. **Erratum 1 (`\label{eqeta0}` vs Section 2.1)**: `L_cexᵀ * L_cex ≠ L_cex * L_cexᵀ`,
   while `covMat _ () = L_cex * L_cexᵀ` preserves `ξ = z(c) + R L(c) Θ`.
2. **Erratum 2 (Proposition 1 `\label{prop:econtinua}`)**: discontinuity of `x ↦ e_c(x, v)` at a
   `z`-uniform Slater point without `x`-continuity (`g_disc`) or `ξ`-convexity (`g_ncvx`); repaired
   in `continuousAt_radialProb_of_isUniformSlaterAt`.
3. **Erratum 3 (Lemma 1 `\label{formula_gradient_rho}`)**: missing minus sign in `∇_x ρ_c(x, v)`.
4. **Erratum 4 (Theorem 3 Claim 2 `\label{ineqxast}`)**: normalizing constant `c₀` and `γ₀` vs
   `γ₀⁻¹`, counterexample to `\eqref{ineqxast}`, and the repaired Claim 2 upper bound.
5. **Erratum 5 (Section 5 `\label{Section_Nume}`)**: chain-rule denominator `2^{2δ - 2}` vs printed
   `2^{2δ}` in `∇Φ(x)`, failure of global `‖∇_x g‖ ≤ 2 exp(‖ξ‖)`, and local `HasExpGrowthAt`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set Filter
open scoped Topology InnerProductSpace Matrix ENNReal

namespace Papers.arxiv_2411_02721

/-! ### 1. Erratum 1: Cholesky Transpose Convention (`\label{eqeta0}` vs Section 2.1) -/

section Erratum1

/-- Explicit `2 × 2` lower-triangular Cholesky factor with positive diagonal for Erratum 1. -/
def L_cex : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]

/-- Definitional unfolding of `L_cex`. -/
theorem L_cex_def : L_cex = !![1, 0; 1, 1] := by rw [L_cex]

/-- **Erratum 1 (Counterexample)**: `L_cex` is lower-triangular with positive diagonal and both
`L_cex * L_cexᵀ` and `L_cexᵀ * L_cex` are positive definite, yet `L_cexᵀ * L_cex ≠ L_cex * L_cexᵀ`.
-/
theorem erratum1_cholesky_transpose_counterexample :
    (L_cex 0 1 = 0 ∧ 0 < L_cex 0 0 ∧ 0 < L_cex 1 1) ∧
      (L_cex * L_cexᵀ).PosDef ∧ (L_cexᵀ * L_cex).PosDef ∧
      L_cexᵀ * L_cex ≠ L_cex * L_cexᵀ := by
  have hinv : L_cex * !![(1 : ℝ), 0; -1, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L_cex_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hinvT : L_cexᵀ * !![(1 : ℝ), -1; 0, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L_cex_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hinj1 : Function.Injective L_cex.vecMul := fun u v h ↦ by
    simpa [Matrix.vecMul_vecMul, hinv] using congr_arg (· ᵥ* !![(1 : ℝ), 0; -1, 1]) h
  have hinj2 : Function.Injective L_cexᵀ.vecMul := fun u v h ↦ by
    simpa [Matrix.vecMul_vecMul, hinvT] using congr_arg (· ᵥ* !![(1 : ℝ), -1; 0, 1]) h
  refine ⟨by simp [L_cex_def], ?_, ?_, fun h ↦ ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self L_cex hinj1
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.PosDef.mul_conjTranspose_self L_cexᵀ hinj2
  · have h00 := congr_fun (congr_fun h 0) 0
    simp only [L_cex_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h00
    norm_num at h00

/-- **Erratum 1 (Repair)**: `covMat (fun _ ↦ L_cex) () = L_cex * L_cexᵀ` preserves
`ξ = z(c) + R L(c) Θ`. -/
theorem erratum1_cholesky_repair (z : Unit → EuclideanSpace ℝ (Fin 2)) :
    covMat (fun _ : Unit ↦ L_cex) () = L_cex * L_cexᵀ ∧
      multivariateGaussian (z ()) (covMat (fun _ : Unit ↦ L_cex) ()) =
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod
          (TauCeti.Probability.chiMeasure 2 1)).map
          (fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
            z () + p.2 • L_cex.toEuclideanLin (p.1 : _)) := by
  refine ⟨covMat_apply _ (), ?_⟩
  rw [covMat_apply]
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    multivariateGaussian_mul_transpose_eq_map_uniformSphere_chi (z ()) L_cex

end Erratum1

/-! ### 2. Erratum 2: Proposition 1 (`\label{prop:econtinua}`) Missing Continuity & Convexity -/

section Erratum2

private lemma chiMeasure_one_Icc_eq_integral :
    (TauCeti.Probability.chiMeasure 1 1).real (Icc (0 : ℝ) 1) =
      ∫ r in Ioc (0 : ℝ) 1, TauCeti.Probability.chiPDFReal 1 1 r := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure 1 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (by norm_num) one_pos
  have h := integral_chiMeasure_finrank_eq_Ioi (E := EuclideanSpace ℝ (Fin 1))
    ((Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)))
  simp only [finrank_euclideanSpace_fin, Nat.cast_one, smul_eq_mul,
    integral_indicator measurableSet_Icc, setIntegral_const, mul_one] at h
  rw [h]
  simp_rw [show ∀ r : ℝ,
      TauCeti.Probability.chiPDFReal 1 1 r * (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) r =
        (Icc (0 : ℝ) 1).indicator (TauCeti.Probability.chiPDFReal 1 1) r from fun r ↦ by
    by_cases hr : r ∈ Icc (0 : ℝ) 1 <;> simp [hr]]
  rw [setIntegral_indicator measurableSet_Icc, show Ioi (0 : ℝ) ∩ Icc (0 : ℝ) 1 = Ioc (0 : ℝ) 1 by
    ext r; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.le, h2⟩⟩]

private lemma chiMeasure_one_Icc_lt_one :
    (TauCeti.Probability.chiMeasure 1 1).real (Icc (0 : ℝ) 1) < 1 := by
  rw [chiMeasure_one_Icc_eq_integral]
  have hint : IntegrableOn (TauCeti.Probability.chiPDFReal 1 1) (Ioi (0 : ℝ)) := by
    simpa only [Nat.cast_one] using integrableOn_chiPDFReal_Ioi (m := 1)
  have hsub2 : Ioi (1 : ℝ) ⊆ Ioi (0 : ℝ) := fun _ hr ↦ zero_lt_one.trans hr
  have hsplit : (∫ r in Ioc (0 : ℝ) 1, TauCeti.Probability.chiPDFReal 1 1 r) +
      (∫ r in Ioi (1 : ℝ), TauCeti.Probability.chiPDFReal 1 1 r) = 1 := by
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    rw [← setIntegral_union hdisj measurableSet_Ioi (hint.mono_set fun _ h ↦ h.1)
      (hint.mono_set hsub2), Ioc_union_Ioi_eq_Ioi zero_le_one]
    simpa only [Nat.cast_one] using integral_chiPDFReal_Ioi (m := 1)
  have htail_pos : 0 < ∫ r in Ioi (1 : ℝ), TauCeti.Probability.chiPDFReal 1 1 r := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun r ↦ TauCeti.Probability.chiPDFReal_nonneg 1 1 r)
      (hint.mono_set hsub2)]
    have hsupp : Ioi (1 : ℝ) ⊆ Function.support (TauCeti.Probability.chiPDFReal 1 1) ∩ Ioi 1 :=
      fun r hr ↦ ⟨Function.mem_support.mpr
        ((TauCeti.Probability.chiPDFReal_pos_iff one_pos one_pos).mpr (zero_lt_one.trans hr)).ne',
        hr⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsupp)
  linarith

private lemma norm_ray_unit_one (v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) {r : ℝ} (hr : 0 < r) :
    ‖(0 : EuclideanSpace ℝ (Fin 1)) +
      r • (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (v : _)‖ = r := by
  have hlin : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (v : _) = (v : _) := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [zero_add, hlin, norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp v.2,
    mul_one]

private lemma radialProb_one_eq_one_of_nonpos
    {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} {v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1}
    (hle : ∀ r > (0 : ℝ), g x (0 + r • (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (v : _)) ≤ 0) :
    radialProb (fun _ : Unit ↦ 0) (fun _ ↦ 1) g () x v = 1 := by
  rw [radialProb_apply, show Ioi (0 : ℝ) ∩
    {r : ℝ | g x (0 + r • (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (v : _)) ≤ 0} = Ioi 0 by
      ext r; simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, and_iff_left_iff_imp]; exact hle r]
  simpa only [Nat.cast_one] using integral_chiPDFReal_Ioi (m := 1)

private lemma radialProb_one_eq_Icc_of_iff
    {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} {v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1}
    (hiff : ∀ r > (0 : ℝ),
      g x (0 + r • (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (v : _)) ≤ 0 ↔ r ≤ 1) :
    radialProb (fun _ : Unit ↦ 0) (fun _ ↦ 1) g () x v =
      (TauCeti.Probability.chiMeasure 1 1).real (Icc (0 : ℝ) 1) := by
  rw [radialProb_apply, chiMeasure_one_Icc_eq_integral, show Ioi (0 : ℝ) ∩
    {r : ℝ | g x (0 + r • (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (v : _)) ≤ 0} = Ioc 0 1 by
      ext r; simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioc]
      exact and_congr_right (hiff r)]
  simp only [Nat.cast_one]

private lemma not_continuousAt_zero_of_const_pos {f : EuclideanSpace ℝ (Fin 1) → ℝ} {c : ℝ}
    (h0 : f 0 = 1) (hc : c < 1) (hpos : ∀ x : EuclideanSpace ℝ (Fin 1), 0 < x 0 → f x = c) :
    ¬ ContinuousAt f 0 := by
  intro hcont
  let seq : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ((k : ℝ) + 1)⁻¹)
  have hseq : Tendsto seq atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [Metric.tendsto_nhds] at hinv ⊢
    intro ε hε; filter_upwards [hinv ε hε] with k hk
    rw [dist_zero_right, EuclideanSpace.norm_eq]
    simpa [seq, Real.dist_eq, Real.sqrt_sq_eq_abs] using hk
  have hlim1 : Tendsto (fun k : ℕ ↦ f (seq k)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, h0] using hcont.tendsto.comp hseq
  have hlimc : Tendsto (fun k : ℕ ↦ f (seq k)) atTop (𝓝 c) := by
    simp_rw [show ∀ k : ℕ, f (seq k) = c from fun k ↦
      hpos (seq k) (by change (0 : ℝ) < ((k : ℝ) + 1)⁻¹; positivity)]
    exact tendsto_const_nhds
  exact hc.ne (tendsto_nhds_unique hlimc hlim1)

/-- Discontinuous-in-`x` constraint `g_disc(x, ξ) = if x = 0 then -1 else ‖ξ‖ - 1`. -/
def g_disc (x ξ : EuclideanSpace ℝ (Fin 1)) : ℝ := if x = 0 then -1 else ‖ξ‖ - 1

/-- Evaluation formula for `g_disc`. -/
@[simp] theorem g_disc_apply (x ξ : EuclideanSpace ℝ (Fin 1)) :
    g_disc x ξ = if x = 0 then -1 else ‖ξ‖ - 1 := by rw [g_disc]

/-- **Erratum 2a (Counterexample — missing `x`-continuity in Proposition 1)**:
`g_disc` is jointly measurable, convex in `ξ` for all `x`, and `z`-uniform Slater at `0` with
bounded parameters, yet `x ↦ e_c(x, v)` jumps from `1` to `(chiMeasure 1 1).real (Icc 0 1) < 1`. -/
theorem erratum2_discontinuous_counterexample :
    let z : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let L : Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    Measurable z ∧ Measurable L ∧ BoundedMixtureParams z L ∧
      Measurable (Function.uncurry g_disc) ∧ (∀ x, ConvexOn ℝ Set.univ (g_disc x)) ∧
      IsUniformSlaterAt (Measure.dirac ()) z g_disc 0 ∧
      (∀ v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, radialProb z L g_disc () 0 v = 1) ∧
      (∀ v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ x ≠ 0,
        radialProb z L g_disc () x v =
          (TauCeti.Probability.chiMeasure 1 1).real (Icc (0 : ℝ) 1)) ∧
      (TauCeti.Probability.chiMeasure 1 1).real (Icc (0 : ℝ) 1) < 1 ∧
      (∀ v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ¬ ContinuousAt (fun x ↦ radialProb z L g_disc () x v) 0) := by
  intro z L
  have hval0 : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, radialProb z L g_disc () 0 v = 1 :=
    fun v ↦ radialProb_one_eq_one_of_nonpos fun _ _ ↦ by simp [g_disc_apply]
  have hval_ne : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ x ≠ 0,
      radialProb z L g_disc () x v =
        (TauCeti.Probability.chiMeasure 1 1).real (Icc (0 : ℝ) 1) := fun v x hx ↦
    radialProb_one_eq_Icc_of_iff fun r hr ↦ by
      rw [g_disc_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx, norm_ray_unit_one v hr]
      exact sub_nonpos
  refine ⟨measurable_const, measurable_const, (boundedMixtureParams_iff).mpr
    ⟨‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ + 1, by positivity,
      fun _ ↦ by simp [z, L]⟩, ?_, ?_, (isUniformSlaterAt_iff).mpr
    ⟨Set.univ, isOpen_univ, mem_univ _, 1 / 2, by norm_num, Filter.Eventually.of_forall fun _ x _ ↦
      by by_cases hx : x = 0 <;> (simp [z, hx]; norm_num)⟩, hval0, hval_ne,
    chiMeasure_one_Icc_lt_one, fun v ↦ not_continuousAt_zero_of_const_pos (hval0 v)
      chiMeasure_one_Icc_lt_one fun x hx ↦ hval_ne v x fun h0 ↦ by simp [h0] at hx⟩
  · rw [show Function.uncurry g_disc = fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      if p.1 = 0 then (-1 : ℝ) else ‖p.2‖ - 1 by ext ⟨x, ξ⟩; exact g_disc_apply x ξ]
    exact Measurable.ite (isClosed_eq continuous_fst continuous_const).measurableSet
      measurable_const ((continuous_norm.comp continuous_snd).measurable.sub measurable_const)
  · intro x; by_cases hx : x = 0
    · rw [show g_disc x = fun _ ↦ (-1 : ℝ) by ext ξ; simp [hx]]
      exact convexOn_const (-1 : ℝ) convex_univ
    · rw [show g_disc x = fun ξ ↦ ‖ξ‖ + (-1 : ℝ) by ext ξ; simp [hx, sub_eq_add_neg]]
      exact convexOn_univ_norm.add (convexOn_const (-1 : ℝ) convex_univ)

/-- Jointly continuous nonconvex constraint `g_ncvx(x, ξ) = min (‖ξ‖ - 1) (x 0)`. -/
def g_ncvx (x ξ : EuclideanSpace ℝ (Fin 1)) : ℝ := min (‖ξ‖ - 1) (x 0)

/-- Evaluation formula for `g_ncvx`. -/
@[simp] theorem g_ncvx_apply (x ξ : EuclideanSpace ℝ (Fin 1)) :
    g_ncvx x ξ = min (‖ξ‖ - 1) (x 0) := by rw [g_ncvx]

/-- **Erratum 2b (Counterexample — missing convexity in Proposition 1)**:
`g_ncvx` is jointly continuous and `z`-uniform Slater at `0`, yet fails convexity in `ξ` at `0` and
has `e_c(0, v) = 1` whereas `e_c(x, v) = (chiMeasure 1 1).real (Icc 0 1) < 1` for `x 0 > 0`. -/
theorem erratum2_nonconvex_counterexample :
    let z : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let L : Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    Continuous (Function.uncurry g_ncvx) ∧ ¬ ConvexOn ℝ Set.univ (g_ncvx 0) ∧
      IsUniformSlaterAt (Measure.dirac ()) z g_ncvx 0 ∧
      (∀ v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, radialProb z L g_ncvx () 0 v = 1) ∧
      (∀ v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
        0 < x 0 → radialProb z L g_ncvx () x v =
          (TauCeti.Probability.chiMeasure 1 1).real (Icc (0 : ℝ) 1)) ∧
      (TauCeti.Probability.chiMeasure 1 1).real (Icc (0 : ℝ) 1) < 1 ∧
      (∀ v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ¬ ContinuousAt (fun x ↦ radialProb z L g_ncvx () x v) 0) := by
  intro z L
  have hval0 : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, radialProb z L g_ncvx () 0 v = 1 :=
    fun v ↦ radialProb_one_eq_one_of_nonpos fun _ _ ↦ by
      simp only [g_ncvx_apply, PiLp.zero_apply]; exact min_le_right _ _
  have hval_pos : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
      0 < x 0 → radialProb z L g_ncvx () x v =
        (TauCeti.Probability.chiMeasure 1 1).real (Icc (0 : ℝ) 1) := fun v x hx ↦
    radialProb_one_eq_Icc_of_iff fun r hr ↦ by
      rw [g_ncvx_apply, norm_ray_unit_one v hr, min_le_iff]
      exact ⟨fun h ↦ h.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith),
        fun _ ↦ Or.inl (by linarith)⟩
  refine ⟨?_, ?_, (isUniformSlaterAt_iff).mpr ⟨Set.univ, isOpen_univ, mem_univ _, 1 / 2,
    by norm_num, Filter.Eventually.of_forall fun _ x _ ↦ by
      simp only [g_ncvx_apply, z, norm_zero, zero_sub]
      exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩, hval0, hval_pos,
    chiMeasure_one_Icc_lt_one, fun v ↦ not_continuousAt_zero_of_const_pos (hval0 v)
      chiMeasure_one_Icc_lt_one (hval_pos v)⟩
  · rw [show Function.uncurry g_ncvx = fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      min (‖p.2‖ - 1) (p.1 0) by ext ⟨x, ξ⟩; exact g_ncvx_apply x ξ]
    exact ((continuous_norm.comp continuous_snd).sub continuous_const).min
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_fst)
  · intro hcvx
    let ξ₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
    have hineq := hcvx.2 (mem_univ (0 : EuclideanSpace ℝ (Fin 1))) (mem_univ ξ₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hnorm2 : ‖ξ₂‖ = 2 := by rw [EuclideanSpace.norm_eq]; simp [ξ₂]
    have hnorm_mid : ‖(1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) + (1 / 2 : ℝ) • ξ₂‖ = 1 := by
      rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (by norm_num), hnorm2]; norm_num
    simp only [g_ncvx_apply, PiLp.zero_apply, norm_zero, hnorm2, hnorm_mid, smul_eq_mul] at hineq
    norm_num at hineq

end Erratum2

/-! ### 3. Erratum 3: Lemma 1 (`\label{formula_gradient_rho}`) Missing Minus Sign -/

section Erratum3

/-- Affine constraint `g_lin(x, ξ) = x₀ + ξ₀ - 1` on `ℝ¹ × ℝ¹` for Erratum 3. -/
def g_lin (x ξ : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0 + ξ 0 - 1

/-- Evaluation formula for `g_lin`. -/
@[simp] theorem g_lin_apply (x ξ : EuclideanSpace ℝ (Fin 1)) :
    g_lin x ξ = x 0 + ξ 0 - 1 := by rw [g_lin]

/-- Positive unit direction `1 ∈ S⁰ ⊂ ℝ¹`. -/
def unitVec1 : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩

/-- Evaluation of the `0`-th coordinate of `unitVec1`. -/
@[simp] theorem unitVec1_apply_zero :
    (unitVec1 : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
  rw [unitVec1]

private lemma hasFDerivAt_proj_zero (x₀ : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)))
        (unitVec1 : EuclideanSpace ℝ (Fin 1))) x₀ := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
      fun y ↦ inner ℝ (unitVec1 : EuclideanSpace ℝ (Fin 1)) y by
    ext y; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)))
    (unitVec1 : EuclideanSpace ℝ (Fin 1))).hasFDerivAt

/-- **Erratum 3 (Counterexample and Repair — missing minus sign in
`\eqref{formula_gradient_rho}`)**:
For `g_lin(x, ξ) = x₀ + ξ₀ - 1` at `x₀ = 0, v = 1`, `ρ_c(0, 1) = 1` and `∇_x ρ_c(0, 1) = -1`
(both directly and via `gradient_radialRadius_toReal_eq`), whereas `+∇_x g / ⟨∇_z g, L v⟩ = +1`. -/
theorem erratum3_missing_minus_sign_counterexample :
    let z : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let L : Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let v := unitVec1
    let r₀ := (radialRadius z L g_lin () 0 v).toReal
    let grad_x := gradient (fun y ↦ g_lin y (z () + r₀ • (L ()).toEuclideanLin (v : _))) 0
    let denom := inner ℝ (gradient (g_lin 0) (z () + r₀ • (L ()).toEuclideanLin (v : _)))
      ((L ()).toEuclideanLin (v : _))
    ContDiff ℝ 1 (Function.uncurry g_lin) ∧ (∀ x, ConvexOn ℝ Set.univ (g_lin x)) ∧
      IsUniformSlaterAt (Measure.dirac ()) z g_lin 0 ∧ (v, ()) ∈ finDirSet z L g_lin 0 ∧
      r₀ = 1 ∧
      gradient (fun x ↦ (radialRadius z L g_lin () x v).toReal) 0 =
        -(v : EuclideanSpace ℝ (Fin 1)) ∧
      gradient (fun x ↦ (radialRadius z L g_lin () x v).toReal) 0 = (-denom⁻¹) • grad_x ∧
      (denom⁻¹) • grad_x = (v : EuclideanSpace ℝ (Fin 1)) ∧
      gradient (fun x ↦ (radialRadius z L g_lin () x v).toReal) 0 ≠ (denom⁻¹) • grad_x := by
  intro z L v r₀ grad_x denom
  have hlin_v : (L ()).toEuclideanLin (v : _) = (v : _) := by ext i; simp [L, Matrix.toEuclideanLin]
  have hcd : ContDiff ℝ 1 (Function.uncurry g_lin) := by
    rw [show Function.uncurry g_lin =
      fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.1 +
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.2 - 1 by ext ⟨x, ξ⟩; exact g_lin_apply x ξ]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd)).sub contDiff_const
  have hcvx : ∀ x, ConvexOn ℝ Set.univ (g_lin x) := fun x ↦
    ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b _ _ hab ↦ le_of_eq (by
      simp only [g_lin_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc x 0 + (a * ξ₁ 0 + b * ξ₂ 0) - 1
          = (a + b) * (x 0 - 1) + (a * ξ₁ 0 + b * ξ₂ 0) := by rw [hab]; ring
        _ = a * (x 0 + ξ₁ 0 - 1) + b * (x 0 + ξ₂ 0 - 1) := by ring)⟩
  have hball_lt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2), x 0 < 1 / 2 := fun x hx ↦ by
    have h1 : ‖x‖ < 1 / 2 := by simpa only [mem_ball_zero_iff] using hx
    have h2 : |x 0| = ‖x‖ := by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    linarith [(abs_lt.mp (by linarith : |x 0| < 1 / 2)).2]
  have hfin : (v, ()) ∈ finDirSet z L g_lin 0 :=
    (mem_finDirSet_iff).mpr ⟨2, by norm_num, by simp [g_lin_apply, z, hlin_v, v]⟩
  have hrad : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 < 1 →
      (radialRadius z L g_lin () x v).toReal = 1 - x 0 := fun x hx ↦ by
    have hset : {r : ℝ | 0 ≤ r ∧ g_lin x (z () + r • (L ()).toEuclideanLin (v : _)) ≤ 0} =
        Icc (0 : ℝ) (1 - x 0) := by
      ext r; simp only [mem_ofPred_eq, mem_Icc, g_lin_apply, z, hlin_v, zero_add, PiLp.smul_apply,
        smul_eq_mul, v, unitVec1_apply_zero, mul_one]
      exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, _⟩ ↦ ⟨h1, by linarith⟩⟩
    rw [show radialRadius z L g_lin () x v = ENNReal.ofReal (1 - x 0) by
      rw [radialRadius_apply, hset]
      exact le_antisymm (sSup_le fun _ ⟨_, ⟨_, hr⟩, he⟩ ↦ he ▸ ENNReal.ofReal_le_ofReal hr)
        (le_sSup ⟨1 - x 0, ⟨by linarith, le_rfl⟩, rfl⟩), ENNReal.toReal_ofReal (by linarith)]
  have hgrad_direct : gradient (fun x ↦ (radialRadius z L g_lin () x v).toReal) 0 =
      -(v : EuclideanSpace ℝ (Fin 1)) := by
    have hev : (fun x ↦ (radialRadius z L g_lin () x v).toReal) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 1))]
        fun x ↦ 1 - x 0 :=
      Filter.Eventually.mono
        (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) (by norm_num : (0 : ℝ) < 1 / 2))
        fun x hx ↦ hrad x (by linarith [hball_lt x hx])
    have hgd : HasGradientAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 - x 0)
        (-(v : EuclideanSpace ℝ (Fin 1))) 0 := hasGradientAt_iff_hasFDerivAt.mpr (by
      simpa only [map_neg] using (hasFDerivAt_proj_zero 0).const_sub (1 : ℝ))
    rw [hev.gradient_eq, hgd.gradient]
  have hunsigned : (denom⁻¹) • grad_x = (v : EuclideanSpace ℝ (Fin 1)) := by
    have hgx : grad_x = (v : EuclideanSpace ℝ (Fin 1)) := by
      dsimp only [grad_x]
      rw [show (fun y ↦ g_lin y (z () + r₀ • (L ()).toEuclideanLin (v : _))) =
        fun y ↦ y 0 + (z () + r₀ • (L ()).toEuclideanLin (v : _)) 0 - 1 by ext y; simp]
      exact (hasGradientAt_iff_hasFDerivAt.mpr
        (((hasFDerivAt_proj_zero 0).add_const _).sub_const (1 : ℝ))).gradient
    have hgz : gradient (g_lin 0) (z () + r₀ • (L ()).toEuclideanLin (v : _)) =
        (v : EuclideanSpace ℝ (Fin 1)) := by
      rw [show g_lin 0 = fun ξ ↦ (0 : EuclideanSpace ℝ (Fin 1)) 0 + ξ 0 - 1 by ext ξ; simp]
      exact (hasGradientAt_iff_hasFDerivAt.mpr
        (((hasFDerivAt_proj_zero _).const_add _).sub_const (1 : ℝ))).gradient
    have hdenom : denom = 1 := by
      dsimp only [denom]
      rw [hgz, hlin_v, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.2, one_pow]
    rw [hdenom, inv_one, one_smul, hgx]
  refine ⟨hcd, hcvx, (isUniformSlaterAt_iff).mpr ⟨ball 0 (1 / 2), isOpen_ball,
    mem_ball_self (by norm_num), 1 / 4, by norm_num, Filter.Eventually.of_forall fun _ x hx ↦ by
      simp only [g_lin_apply, z, PiLp.zero_apply]; linarith [hball_lt x hx]⟩,
    hfin, by simpa only [r₀, PiLp.zero_apply, sub_zero] using hrad 0 (by simp), hgrad_direct,
    gradient_radialRadius_toReal_eq hcd hcvx (by simp [g_lin_apply, z]) hfin, hunsigned, fun h ↦ ?_⟩
  rw [hgrad_direct, hunsigned] at h
  have h0 := congr_fun (congr_arg WithLp.ofLp h) 0; simp [v] at h0; norm_num at h0

end Erratum3

/-! ### 4. Erratum 4: Theorem 3 Claim 2 (`\label{ineqxast}`) Constants `c₀` and `γ₀⁻¹` -/

section Erratum4

/-- **Erratum 4a (Constants comparison)**: For `m = 2`, `(2^(m/2 - 1) Γ(m/2))⁻¹ = 1` (matching
`chiPDFReal 2 1`) whereas `2 π^(m/2) / Γ(m/2) = 2 π > 1`; and for `γ₀ = 1/10`, `γ₀ < γ₀⁻¹`. -/
theorem erratum4_constants_counterexample :
    ((2 : ℝ) ^ ((2 : ℝ) / 2 - 1) * Real.Gamma ((2 : ℝ) / 2))⁻¹ = 1 ∧
      2 * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2) = 2 * Real.pi ∧
      ((2 : ℝ) ^ ((2 : ℝ) / 2 - 1) * Real.Gamma ((2 : ℝ) / 2))⁻¹ <
        2 * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2) ∧
      (∀ r > (0 : ℝ), TauCeti.Probability.chiPDFReal 2 1 r =
        ((2 : ℝ) ^ ((2 : ℝ) / 2 - 1) * Real.Gamma ((2 : ℝ) / 2))⁻¹ *
          r ^ ((2 : ℝ) - 1) * Real.exp (-r ^ 2 / 2)) ∧
      (1 / 10 : ℝ) < (1 / 10 : ℝ)⁻¹ := by
  have htrue : ((2 : ℝ) ^ ((2 : ℝ) / 2 - 1) * Real.Gamma ((2 : ℝ) / 2))⁻¹ = 1 := by
    norm_num [Real.Gamma_one]
  have hpaper : 2 * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2) = 2 * Real.pi := by
    norm_num [Real.Gamma_one]
  refine ⟨htrue, hpaper, ?_, fun r hr ↦ by rw [chiPDFReal_one_eq_div (by norm_num) hr, one_div],
    by norm_num⟩
  rw [htrue, hpaper]; linarith [Real.pi_gt_three]

/-- **Erratum 4b (Repaired Claim 2 inequality `\label{ineqxast}`)**: Using
`(2^(m/2 - 1) Γ(m/2))⁻¹` and `γ₀⁻¹` yields the valid upper bound on
`χ_m(r) * (‖∇_x g‖ / |⟨∇_z g, L v⟩|)`. -/
theorem erratum4_claim2_bound_repair {m : ℕ} [NeZero m] {r γ₀ a b η₀ g_val denom norm_grad_x : ℝ}
    (hr : 0 < r) (hγ₀ : 0 < γ₀) (hglt : g_val < -γ₀) (hdenom : -g_val / r ≤ denom)
    (hgrad_nonneg : 0 ≤ norm_grad_x) (hgrad_le : norm_grad_x ≤ a * Real.exp (b * (η₀ + r * η₀))) :
    TauCeti.Probability.chiPDFReal m 1 r * (norm_grad_x / |denom|) ≤
      a * ((2 : ℝ) ^ ((m : ℝ) / 2 - 1) * Real.Gamma ((m : ℝ) / 2))⁻¹ * γ₀⁻¹ *
        Real.exp (b * η₀) * r ^ m * Real.exp (-r ^ 2 / 2) * Real.exp (b * η₀ * r) := by
  have hγr_pos : 0 < γ₀ / r := div_pos hγ₀ hr
  have hdenom_gt : γ₀ / r < denom :=
    lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith) hr) hdenom
  have hinv_le : (|denom|)⁻¹ ≤ γ₀⁻¹ * r := by
    rw [abs_of_pos (hγr_pos.trans hdenom_gt), show γ₀⁻¹ * r = (γ₀ / r)⁻¹ by field_simp]
    exact (inv_le_inv₀ (hγr_pos.trans hdenom_gt) hγr_pos).mpr hdenom_gt.le
  have hchi : TauCeti.Probability.chiPDFReal m 1 r =
      ((2 : ℝ) ^ ((m : ℝ) / 2 - 1) * Real.Gamma ((m : ℝ) / 2))⁻¹ *
        r ^ ((m : ℝ) - 1) * Real.exp (-r ^ 2 / 2) := by
    rw [chiPDFReal_one_eq_div (Nat.cast_pos.mpr (NeZero.pos m)) hr, one_div]
  have hr_pow : r ^ ((m : ℝ) - 1) * r = r ^ m := by
    rw [← Real.rpow_add_one hr.ne', sub_add_cancel, Real.rpow_natCast]
  have hexp : Real.exp (b * (η₀ + r * η₀)) = Real.exp (b * η₀) * Real.exp (b * η₀ * r) := by
    rw [← Real.exp_add]; congr 1; ring
  calc TauCeti.Probability.chiPDFReal m 1 r * (norm_grad_x / |denom|)
      = TauCeti.Probability.chiPDFReal m 1 r * (norm_grad_x * (|denom|)⁻¹) := by rw [div_eq_mul_inv]
    _ ≤ TauCeti.Probability.chiPDFReal m 1 r * (a * Real.exp (b * (η₀ + r * η₀)) * (γ₀⁻¹ * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hgrad_le hinv_le (inv_nonneg.mpr (abs_nonneg _))
            (hgrad_nonneg.trans hgrad_le)) (TauCeti.Probability.chiPDFReal_nonneg m 1 r)
    _ = a * ((2 : ℝ) ^ ((m : ℝ) / 2 - 1) * Real.Gamma ((m : ℝ) / 2))⁻¹ * γ₀⁻¹ *
          Real.exp (b * η₀) * r ^ m * Real.exp (-r ^ 2 / 2) * Real.exp (b * η₀ * r) := by
          rw [hchi, hexp, ← hr_pow]; ring

/-- **Erratum 4c (Counterexample to the printed inequality `\eqref{ineqxast}`)**:
At `m = 2, r = 1, γ₀ = 1/100, a = 1, b = 1/10, η₀ = 1, g_val = -1/50, denom = 1/50`,
and `norm_grad_x = 1`, `χ₂(1) * 50 = 50 exp(-1/2)` strictly exceeds the printed bound in
`\eqref{ineqxast}`, while satisfying `erratum4_claim2_bound_repair`. -/
theorem erratum4_ineqxast_counterexample :
    let c₀_paper : ℝ := 2 * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2)
    let c₀_true : ℝ := ((2 : ℝ) ^ ((2 : ℝ) / 2 - 1) * Real.Gamma ((2 : ℝ) / 2))⁻¹
    1 * c₀_paper * (1 / 100 : ℝ) * Real.exp ((1 / 10 : ℝ) * 1) * (1 : ℝ) ^ (2 : ℕ) *
        Real.exp (-(1 : ℝ) ^ 2 / 2) * Real.exp ((1 / 10 : ℝ) * 1 * 1) <
      TauCeti.Probability.chiPDFReal (2 : ℕ) 1 1 * (1 / |(1 / 50 : ℝ)|) ∧
    TauCeti.Probability.chiPDFReal (2 : ℕ) 1 1 * (1 / |(1 / 50 : ℝ)|) ≤
      1 * c₀_true * (1 / 100 : ℝ)⁻¹ * Real.exp ((1 / 10 : ℝ) * 1) * (1 : ℝ) ^ (2 : ℕ) *
        Real.exp (-(1 : ℝ) ^ 2 / 2) * Real.exp ((1 / 10 : ℝ) * 1 * 1) := by
  intro c₀_paper c₀_true
  have hchi1 : TauCeti.Probability.chiPDFReal (2 : ℕ) 1 1 = Real.exp (-1 / 2) := by
    rw [chiPDFReal_one_eq_div (by norm_num) one_pos]; norm_num [Real.Gamma_one]
  refine ⟨?_, by
    simpa only [Nat.cast_ofNat] using (erratum4_claim2_bound_repair (m := 2) (r := 1)
      (γ₀ := 1 / 100) (a := 1) (b := 1 / 10) (η₀ := 1) (g_val := -1 / 50) (denom := 1 / 50)
      (norm_grad_x := 1) one_pos (by norm_num) (by norm_num) (by norm_num) zero_le_one
      (by rw [one_mul]; exact Real.one_le_exp (by norm_num)))⟩
  rw [hchi1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 50)]
  have hexp_comb : Real.exp ((1 / 10 : ℝ) * 1) * Real.exp ((1 / 10 : ℝ) * 1 * 1) =
      Real.exp (1 / 5) := by rw [← Real.exp_add]; norm_num
  have hexp_lt : Real.exp (1 / 5 : ℝ) < 3 := by
    linarith [Real.exp_le_exp.mpr (show (1 / 5 : ℝ) ≤ 1 by norm_num), Real.exp_one_lt_d9]
  have hcoeff : 2 * Real.pi * (1 / 100 : ℝ) * Real.exp (1 / 5) < 50 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four, Real.exp_pos (1 / 5 : ℝ)]
  rw [show c₀_paper = 2 * Real.pi by dsimp only [c₀_paper]; norm_num [Real.Gamma_one],
    show 1 * (2 * Real.pi) * (1 / 100) * Real.exp ((1 / 10) * 1) * 1 ^ 2 *
      Real.exp (-1 ^ 2 / 2) * Real.exp ((1 / 10) * 1 * 1) =
      (2 * Real.pi * (1 / 100) * Real.exp (1 / 5)) * Real.exp (-1 / 2) by
        rw [← hexp_comb]; ring,
    show Real.exp (-1 / 2) * (1 / (1 / 50 : ℝ)) = 50 * Real.exp (-1 / 2) by
      norm_num; ring]
  exact mul_lt_mul_of_pos_right hcoeff (Real.exp_pos _)

end Erratum4

/-! ### 5. Erratum 5: Section 5 (`\label{Section_Nume}`) `∇Φ` Prefactor & Global Exp Growth -/

section Erratum5

private lemma hasFDerivAt_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) ((2 : ℝ) • x)) x := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ y y) _ x :=
    (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    (real_inner_self_eq_norm_sq y).symm)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    id_eq, real_inner_smul_left, real_inner_comm x v]
  ring

/-- **Erratum 5a (Chain-rule repair for `∇Φ` in Section 5)**:
Differentiating `x ↦ (Γ(2δ) / (2^(2δ - 1) Γ(δ)²)) (1 - c²)^(δ - 1) F((‖x‖² + 2) / (1 - c²))`
produces `2x / (1 - c²)`, leaving `2^(2δ - 2)` in the denominator (not `2^(2δ)`). -/
theorem erratum5_grad_prefactor_repair {n : ℕ} {δ c f_val : ℝ} (hc : |c| < 1)
    {F : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : HasDerivAt F f_val ((‖x‖ ^ 2 + 2) / (1 - c ^ 2))) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦
        (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 1) * Real.Gamma δ ^ 2)) *
          (1 - c ^ 2) ^ (δ - 1) * F ((‖y‖ ^ 2 + 2) / (1 - c ^ 2))) x =
      ((Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 2) * Real.Gamma δ ^ 2)) *
        (1 - c ^ 2) ^ (δ - 2) * f_val) • x := by
  have hc_ne : 1 - c ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hc]
  have hu : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2 + 2) / (1 - c ^ 2))
      ((1 - c ^ 2)⁻¹ • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) ((2 : ℝ) • x))) x :=
    (((hasFDerivAt_norm_sq x).add_const (2 : ℝ)).const_smul (1 - c ^ 2)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_inv_mul])
  let pref : ℝ := (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 1) * Real.Gamma δ ^ 2)) *
    (1 - c ^ 2) ^ (δ - 1)
  have hcomp : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ pref * F ((‖y‖ ^ 2 + 2) / (1 - c ^ 2)))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        ((pref * f_val * ((1 - c ^ 2)⁻¹ * 2)) • x)) x := by
    refine (((hF.hasFDerivAt.comp x hu).const_smul pref).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    ring
  rw [(hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient]; congr 1
  have h2pow : (2 : ℝ) ^ (2 * δ - 1) = (2 : ℝ) ^ (2 * δ - 2) * 2 := by
    rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  have hcpow : (1 - c ^ 2) ^ (δ - 1) = (1 - c ^ 2) ^ (δ - 2) * (1 - c ^ 2) := by
    rw [← Real.rpow_add_one hc_ne]; congr 1; ring
  dsimp only [pref]; rw [h2pow, hcpow]; field_simp [hc_ne]

/-- **Erratum 5b (Counterexample to the printed `2^{2δ}` prefactor in Section 5)**:
For `δ = 1`, `c = 0`, and `F(t) = 1 - exp(-t/2)` at `x = (1, 0) ∈ ℝ²`, `2^(2δ) ≠ 2^(2δ - 2)`,
`2^(2δ) ≠ 2^(2δ - 1)`, and the true gradient disagrees with the printed `2^(2δ)` expression. -/
theorem erratum5_grad_prefactor_counterexample :
    let δ : ℝ := 1
    let c : ℝ := 0
    let F : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t / 2)
    let f : ℝ → ℝ := fun t ↦ (1 / 2) * Real.exp (-t / 2)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (2 : ℝ) ^ (2 * δ) ≠ (2 : ℝ) ^ (2 * δ - 2) ∧ (2 : ℝ) ^ (2 * δ) ≠ (2 : ℝ) ^ (2 * δ - 1) ∧
      gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ - 1) * Real.Gamma δ ^ 2)) *
            (1 - c ^ 2) ^ (δ - 1) * F ((‖y‖ ^ 2 + 2) / (1 - c ^ 2))) x ≠
        ((Real.Gamma (2 * δ) / ((2 : ℝ) ^ (2 * δ) * Real.Gamma δ ^ 2)) *
          (1 - c ^ 2) ^ (δ - 2) * f ((‖x‖ ^ 2 + 2) / (1 - c ^ 2))) • x := by
  intro δ c F f x
  have hF : HasDerivAt F (f ((‖x‖ ^ 2 + 2) / (1 - c ^ 2))) ((‖x‖ ^ 2 + 2) / (1 - c ^ 2)) := by
    let t₀ := (‖x‖ ^ 2 + 2) / (1 - c ^ 2)
    have hlin : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) t₀ :=
      (((hasDerivAt_id t₀).const_mul (-1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp only [id_eq]; ring)).congr_deriv (by ring)
    exact (hlin.exp.const_sub (1 : ℝ)).congr_deriv (by dsimp only [f, t₀]; ring)
  have htrue := erratum5_grad_prefactor_repair (δ := δ) (c := c) (by dsimp only [c]; norm_num) hF
  refine ⟨by dsimp only [δ]; norm_num, by dsimp only [δ]; norm_num, ?_⟩
  rw [htrue]; intro heq
  have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
  have hG2 : Real.Gamma (2 * δ) = 1 := by
    dsimp only [δ]; simpa only [mul_one, show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_one] using
      Real.Gamma_add_one (one_ne_zero : (1 : ℝ) ≠ 0)
  have hfx_pos : 0 < f (‖x‖ ^ 2 + 2) := by dsimp only [f]; positivity
  simp only [PiLp.smul_apply, smul_eq_mul, hG2, show Real.Gamma δ = 1 from Real.Gamma_one,
    show x 0 = 1 by simp [x], mul_one] at h0
  dsimp only [δ, c] at h0; norm_num at h0; linarith

/-- Section 5 numerical-example constraint `g_num(x, ξ) = ‖ξ‖² - ‖x‖² - 2`. -/
def g_num {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖ξ‖ ^ 2 - ‖x‖ ^ 2 - 2

/-- Evaluation formula for `g_num`. -/
@[simp] theorem g_num_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin 2)) :
    g_num x ξ = ‖ξ‖ ^ 2 - ‖x‖ ^ 2 - 2 := by rw [g_num]

/-- Partial gradient of `g_num(x, ξ) = ‖ξ‖² - ‖x‖² - 2` with respect to `x`: `∇_x g_num = -2x`. -/
theorem gradient_g_num {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ g_num y ξ) x = (-2 : ℝ) • x := by
  have h : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ g_num y ξ) ((-2 : ℝ) • x) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ g_num y ξ) = fun y ↦ ‖ξ‖ ^ 2 - ‖y‖ ^ 2 - 2 by
      ext y; exact g_num_apply y ξ]
    exact hasGradientAt_iff_hasFDerivAt.mpr (by
      simpa only [neg_smul, map_neg] using
        ((hasFDerivAt_norm_sq x).const_sub (‖ξ‖ ^ 2)).sub_const (2 : ℝ))
  exact h.gradient

/-- **Erratum 5c (Counterexample to the claimed global bound in Section 5)**:
At `x = (3, 0)` (`‖x‖ = 3`) and `ξ = 0`, `‖∇_x g(x, ξ)‖ = 6 > 2 = 2 exp(‖ξ‖)`. -/
theorem erratum5_global_exp_growth_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    let ξ : EuclideanSpace ℝ (Fin 2) := 0
    ‖x‖ = 3 ∧
      ‖gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ‖ ^ 2 - ‖y‖ ^ 2 - 2) x‖ = 6 ∧
      2 * Real.exp ‖ξ‖ <
        ‖gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ‖ ^ 2 - ‖y‖ ^ 2 - 2) x‖ := by
  intro x ξ
  have hnorm_x : ‖x‖ = 3 := by rw [EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_two]
  have hnorm_grad :
      ‖gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ‖ ^ 2 - ‖y‖ ^ 2 - 2) x‖ = 6 := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ‖ ^ 2 - ‖y‖ ^ 2 - 2) = fun y ↦ g_num y ξ by
      ext y; exact (g_num_apply y ξ).symm, gradient_g_num, norm_smul, hnorm_x]
    norm_num
  refine ⟨hnorm_x, hnorm_grad, ?_⟩; rw [hnorm_grad]; simp [ξ]; norm_num

/-- **Erratum 5d (Repair — local exponential growth `HasExpGrowthAt`)**:
`g_num(x, ξ) = ‖ξ‖² - ‖x‖² - 2` satisfies `HasExpGrowthAt` at every `x̄ ∈ ℝ^n`. -/
theorem erratum5_local_exp_growth_repair {n : ℕ} (xBar : EuclideanSpace ℝ (Fin n)) :
    HasExpGrowthAt (g_num (n := n)) xBar := by
  rw [hasExpGrowthAt_iff]
  refine ⟨1, one_pos, 2 * (‖xBar‖ + 1), by positivity, 1, one_pos, fun x hx ξ ↦ ?_⟩
  rw [gradient_g_num, norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num]
  have hdist : ‖x - xBar‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hx
  have htri : ‖x‖ ≤ ‖x - xBar‖ + ‖xBar‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - xBar) xBar
  have hexp : (1 : ℝ) ≤ Real.exp (1 * ‖ξ‖) := Real.one_le_exp (by positivity)
  nlinarith [norm_nonneg xBar]

end Erratum5

end Papers.arxiv_2411_02721
