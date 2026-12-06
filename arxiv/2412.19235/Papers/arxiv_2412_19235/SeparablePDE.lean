module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy A. Es'kin, Alexey O. Malkhanov,
   Mikhail E. Smorkalov, "Are Two Hidden Layers Still Enough for the Physics-Informed Neural
   Networks?", arXiv:2412.19235, https://arxiv.org/abs/2412.19235, DOI:
   https://doi.org/10.1016/j.jcp.2025.114085. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_19235.DeterministicInit
public import Papers.arxiv_2412_19235.LossWeighting

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Separable 2D PINNs, Allen–Cahn Dissipation, and Advection Well-Posedness (`arXiv:2412.19235v1`)

Formalization of Section 5 (*Training of strictly deterministic initialized neural networks for
solving PDE*) of Vasiliy A. Es'kin, Alexey O. Malkhanov, and Mikhail E. Smorkalov, *Are Two Hidden
Layers Still Enough for the Physics-Informed Neural Networks?* (`arXiv:2412.19235v1`,
`Eskin_tinyPINN_2024_arxiv.tex`), under standard Lean axioms:

1. **Two-dimensional SPINN grid factorization, universal approximation, and PDE initializations**:
   Cartesian grid evaluation matrix `spinnGridEval`, exact rank-`r` matrix-product factorization
   `spinnGridEval S tGrid xGrid = V * Wᵀ` and bridge to `NeuralNetwork.SeparableANN.gridMatrix2D`,
   uniform approximation of any continuous bivariate field on `[t₀, t₁] × [x₀, x₁]` by a
   `SeparablePINN2D r N_t N_x` (`exists_separablePINN2D_approx_Icc`), deterministic SPINN and PIDD
   Allen–Cahn output-weight formulas (`allenCahnInitTimeWeight`, `allenCahnInitSpaceWeight`,
   `allenCahnPIDDWeight`) with exact resonant derivative matching, and single-step reset positivity
   of relative-residual weights (`emaTrajectory_reset_one_step`).
2. **One-dimensional Allen–Cahn phase-field equation**: cubic reaction `allenCahnReaction`,
   quartic double-well potential `allenCahnPotential` (`dW/du = 5 u³ - 5 u`, equilibria `{0, ±1}`),
   diffusivity `allenCahnDiffusivity = 1 / 10000`, residual `allenCahnResidual`, initial profile
   `allenCahnInit(x) = x² cos(π x)` (even symmetry, periodic endpoint values `-1`, and opposite
   initial endpoint slopes `±2` so the classical periodic `C¹` boundary condition holds on positive
   times `t ∈ (0, T]` under parabolic smoothing), periodic solution predicate
   `IsAllenCahnPeriodicSol` with steady-state solutions `u ≡ 0, ±1`, and the exact Ginzburg–Landau
   free-energy dissipation identity `d/dt E[u(t)] = -∫_{-1}^1 (∂_t u(t, x))² dx ≤ 0` for
   `allenCahnEnergy`.
3. **One-dimensional linear advection equation**: `advectionResidual`, periodic IBVP predicate
   `IsAdvectionIBVPSol` on `[0, T] × [0, 2π]`, exact traveling-wave solution
   `advectionExact c t x = sin(x - c t)` (including benchmark speed `c = 80, T = 1`), zero
   `NeuralNetwork.pinnLoss`, exact rank-`2` separable trigonometric decomposition, spatial
   `L²([0, 2π])` norm conservation, and global uniqueness on `[0, T] × [0, 2π]`.

## Main declarations

- **2D SPINN & PDE initializations**: `Papers.arxiv_2412_19235.spinnGridEval`,
  `Papers.arxiv_2412_19235.spinnGridEval_eq_gridMatrix2D`,
  `Papers.arxiv_2412_19235.spinnGridEval_eq_mulTranspose`,
  `Papers.arxiv_2412_19235.exists_separablePINN2D_approx_Icc`,
  `Papers.arxiv_2412_19235.allenCahnInitTimeWeight`,
  `Papers.arxiv_2412_19235.allenCahnInitSpaceWeight`,
  `Papers.arxiv_2412_19235.allenCahnPIDDWeight`,
  `Papers.arxiv_2412_19235.resonant_allenCahnInitTimeWeight`,
  `Papers.arxiv_2412_19235.resonant_allenCahnInitSpaceWeight`,
  `Papers.arxiv_2412_19235.resonant_allenCahnPIDDWeight`,
  `Papers.arxiv_2412_19235.emaTrajectory_reset_one_step`.
- **Allen–Cahn equation**: `Papers.arxiv_2412_19235.allenCahnReaction`,
  `Papers.arxiv_2412_19235.allenCahnPotential`, `Papers.arxiv_2412_19235.allenCahnDiffusivity`,
  `Papers.arxiv_2412_19235.hasDerivAt_allenCahnPotential`,
  `Papers.arxiv_2412_19235.allenCahnReaction_eq_zero_iff`,
  `Papers.arxiv_2412_19235.allenCahnResidual`, `Papers.arxiv_2412_19235.allenCahnInit`,
  `Papers.arxiv_2412_19235.allenCahnInit_even`, `Papers.arxiv_2412_19235.allenCahnInit_endpoints`,
  `Papers.arxiv_2412_19235.hasDerivAt_allenCahnInit`,
  `Papers.arxiv_2412_19235.deriv_allenCahnInit_endpoints`,
  `Papers.arxiv_2412_19235.IsAllenCahnPeriodicSol`,
  `Papers.arxiv_2412_19235.isAllenCahnPeriodicSol_const_iff`,
  `Papers.arxiv_2412_19235.allenCahnEnergy`,
  `Papers.arxiv_2412_19235.hasDerivAt_allenCahnEnergy`,
  `Papers.arxiv_2412_19235.allenCahnEnergy_dissipation`.
- **Linear advection equation**: `Papers.arxiv_2412_19235.advectionResidual`,
  `Papers.arxiv_2412_19235.IsAdvectionIBVPSol`, `Papers.arxiv_2412_19235.advectionExact`,
  `Papers.arxiv_2412_19235.isAdvectionIBVPSol_advectionExact`,
  `Papers.arxiv_2412_19235.isAdvectionIBVPSol_advection_eighty`,
  `Papers.arxiv_2412_19235.advectionExact_separable_rank_two`,
  `Papers.arxiv_2412_19235.advection_spatial_L2_conserved`,
  `Papers.arxiv_2412_19235.eqOn_advectionExact_of_isAdvectionIBVPSol`.

## Source correspondence

From `Eskin_tinyPINN_2024_arxiv.tex`:

- Section 5.1, Suggestion 11 (Eqs. (60)–(61), lines 1963–1983): `spinnGridEval`,
  `spinnGridEval_eq_gridMatrix2D`, `spinnGridEval_eq_mulTranspose`,
  `exists_separablePINN2D_approx_Icc`.
- Section 5.2 & 5.4.1, Examples 21 & 22 (Eq. (62), lines 1984–2047):
  `allenCahnInitTimeWeight`, `allenCahnInitSpaceWeight`, `allenCahnPIDDWeight`,
  `emaTrajectory_reset_one_step`, `allenCahnReaction`, `allenCahnPotential`,
  `allenCahnDiffusivity`, `allenCahnResidual`, `allenCahnInit`, `deriv_allenCahnInit_endpoints`,
  `IsAllenCahnPeriodicSol`, `allenCahnEnergy`, `hasDerivAt_allenCahnEnergy`,
  `allenCahnEnergy_dissipation`.
- Section 5.4.2, Example 23 (Eq. (63), lines 2048–2063): `advectionResidual`,
  `IsAdvectionIBVPSol`, `advectionExact`, `isAdvectionIBVPSol_advectionExact`,
  `isAdvectionIBVPSol_advection_eighty`, `advectionExact_separable_rank_two`,
  `advection_spatial_L2_conserved`, `eqOn_advectionExact_of_isAdvectionIBVPSol`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2412_19235

/-! ### Shared Bivariate Calculus and Parametric Interval-Integral Helpers -/

section BivariateHelpers

private lemma hasDerivAt_sq {f : ℝ → ℝ} {a x : ℝ} (hf : HasDerivAt f a x) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f x * a) x := by
  convert hf.mul hf using 1
  · ext s; exact sq (f s)
  · ring

private lemma hasDerivAt_fst_of_contDiff {u : ℝ → ℝ → ℝ} {k : WithTop ℕ∞}
    (hu : ContDiff ℝ k (Function.uncurry u)) (hk : k ≠ 0) (t x : ℝ) :
    HasDerivAt (fun τ ↦ u τ x) (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t := by
  have hd := (hu.contDiffAt (x := (t, x))).differentiableAt hk
  have hinj : HasDerivAt (fun τ : ℝ ↦ (τ, x)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact hd.hasFDerivAt.comp_hasDerivAt t hinj

private lemma hasDerivAt_snd_of_contDiff {u : ℝ → ℝ → ℝ} {k : WithTop ℕ∞}
    (hu : ContDiff ℝ k (Function.uncurry u)) (hk : k ≠ 0) (t x : ℝ) :
    HasDerivAt (fun ξ ↦ u t ξ) (fderiv ℝ (Function.uncurry u) (t, x) (0, 1)) x := by
  have hd := (hu.contDiffAt (x := (t, x))).differentiableAt hk
  have hinj : HasDerivAt (fun ξ : ℝ ↦ (t, ξ)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)
  exact hd.hasFDerivAt.comp_hasDerivAt x hinj

private lemma contDiff_deriv_snd {u : ℝ → ℝ → ℝ} {m n : ℕ}
    (hu : ContDiff ℝ m (Function.uncurry u)) (hnm : n + 1 ≤ m) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ u p.1 ξ) p.2) := by
  have h1 : ContDiff ℝ m (Function.uncurry fun (p : ℝ × ℝ) (ξ : ℝ) ↦ u p.1 ξ) :=
    hu.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hf := h1.fderiv_apply (m := (m : WithTop ℕ∞)) (n := (n : WithTop ℕ∞))
    (g := Prod.snd) (k := fun _ ↦ (1 : ℝ)) contDiff_snd contDiff_const (by exact_mod_cast hnm)
  have heq : (fun p : ℝ × ℝ ↦ (fderiv ℝ (fun ξ ↦ u p.1 ξ) p.2) 1) =
      fun p ↦ deriv (fun ξ ↦ u p.1 ξ) p.2 := funext fun _ ↦ by simp
  rwa [heq] at hf

private lemma contDiff_deriv_fst {u : ℝ → ℝ → ℝ} {m n : ℕ}
    (hu : ContDiff ℝ m (Function.uncurry u)) (hnm : n + 1 ≤ m) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u τ p.2) p.1) := by
  have hswap : ContDiff ℝ m (Function.uncurry fun x t ↦ u t x) :=
    hu.comp (contDiff_snd.prodMk contDiff_fst)
  exact (contDiff_deriv_snd hswap hnm).comp (contDiff_snd.prodMk contDiff_fst)

private lemma hasDerivAt_mixed_partial_eq {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t x : ℝ) :
    HasDerivAt (fun τ ↦ deriv (fun ξ ↦ u τ ξ) x)
      (deriv (fun ξ ↦ deriv (fun τ ↦ u τ ξ) t) x) t := by
  let U := Function.uncurry u
  let H := fderiv ℝ (fderiv ℝ U) (t, x)
  have hsymm : H (1, 0) (0, 1) = H (0, 1) (1, 0) :=
    (hu.contDiffAt (x := (t, x))).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  have hU_fderiv : DifferentiableAt ℝ (fderiv ℝ U) (t, x) :=
    ((hu.contDiffAt (x := (t, x))).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  let eval01 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let eval10 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hd_tx : HasDerivAt (fun τ ↦ deriv (fun ξ ↦ u τ ξ) x) (H (1, 0) (0, 1)) t := by
    have heq : (fun τ ↦ deriv (fun ξ ↦ u τ ξ) x) = (eval01 ∘ fderiv ℝ U) ∘ fun τ ↦ (τ, x) :=
      funext fun τ ↦ (hasDerivAt_snd_of_contDiff hu two_ne_zero τ x).deriv
    rw [heq]
    have hinj : HasDerivAt (fun τ : ℝ ↦ (τ, x)) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    exact ((eval01.hasFDerivAt.comp (t, x) hU_fderiv.hasFDerivAt).comp_hasDerivAt t
      hinj).congr_deriv rfl
  have hd_xt : HasDerivAt (fun ξ ↦ deriv (fun τ ↦ u τ ξ) t) (H (0, 1) (1, 0)) x := by
    have heq : (fun ξ ↦ deriv (fun τ ↦ u τ ξ) t) = (eval10 ∘ fderiv ℝ U) ∘ fun ξ ↦ (t, ξ) :=
      funext fun ξ ↦ (hasDerivAt_fst_of_contDiff hu two_ne_zero t ξ).deriv
    rw [heq]
    have hinj : HasDerivAt (fun ξ : ℝ ↦ (t, ξ)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)
    exact ((eval10.hasFDerivAt.comp (t, x) hU_fderiv.hasFDerivAt).comp_hasDerivAt x
      hinj).congr_deriv rfl
  rwa [hsymm, ← hd_xt.deriv] at hd_tx

private lemma hasDerivAt_intervalIntegral_of_contDiff {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (a b t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in a..b, f τ x)
      (∫ x in a..b, deriv (fun τ ↦ f τ x) t) t := by
  have hfd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    Filter.univ_mem (a := a) (b := b) (x₀ := t) hf.contDiffOn).hasDerivAt
  have hclm : ∀ x : ℝ,
      fderiv ℝ (fun τ ↦ f τ x) t = (deriv (fun τ ↦ f τ x) t) • ContinuousLinearMap.id ℝ ℝ :=
    fun x ↦ ContinuousLinearMap.ext_ring (by simp)
  refine hfd.congr_deriv ?_
  simp_rw [hclm, intervalIntegral.integral_smul_const, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, mul_one]

private lemma eq_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {a b x y : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    f y = f x := by
  have hle := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ ↦ 0) (C := 0) (fun t ht ↦ (hf t ht).hasDerivWithinAt) (fun _ _ ↦ by simp) hx hy
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle

end BivariateHelpers

/-! ### 1. 2D SPINN Grid Factorization, Universal Approximation, and PDE Initializations -/

section SPINN2D

/-- Cartesian grid evaluation matrix `U ∈ ℝ^{M_t × M_x}` with entries
`U a b = S.eval (tGrid a) (xGrid b)` for `S : SeparablePINN2D r N_t N_x`. -/
@[expose] noncomputable def spinnGridEval {r N_t N_x M_t M_x : ℕ} (S : SeparablePINN2D r N_t N_x)
    (tGrid : Fin M_t → ℝ) (xGrid : Fin M_x → ℝ) : Matrix (Fin M_t) (Fin M_x) ℝ :=
  fun a b ↦ S.eval (tGrid a) (xGrid b)

lemma spinnGridEval_def {r N_t N_x M_t M_x : ℕ} (S : SeparablePINN2D r N_t N_x)
    (tGrid : Fin M_t → ℝ) (xGrid : Fin M_x → ℝ) :
    spinnGridEval S tGrid xGrid = fun a b ↦ S.eval (tGrid a) (xGrid b) := rfl

@[simp, grind =]
lemma spinnGridEval_apply {r N_t N_x M_t M_x : ℕ} (S : SeparablePINN2D r N_t N_x)
    (tGrid : Fin M_t → ℝ) (xGrid : Fin M_x → ℝ) (a : Fin M_t) (b : Fin M_x) :
    spinnGridEval S tGrid xGrid a b = S.eval (tGrid a) (xGrid b) := rfl

/-- Exact bridge identifying `spinnGridEval S` with `S.toSeparableANN.gridMatrix2D Real.sigmoid`. -/
theorem spinnGridEval_eq_gridMatrix2D {r N_t N_x M_t M_x : ℕ} (S : SeparablePINN2D r N_t N_x)
    (tGrid : Fin M_t → ℝ) (xGrid : Fin M_x → ℝ) :
    spinnGridEval S tGrid xGrid = S.toSeparableANN.gridMatrix2D Real.sigmoid tGrid xGrid := by
  ext a b
  rw [spinnGridEval_apply, NeuralNetwork.SeparableANN.gridMatrix2D_apply,
    S.eval2D_toSeparableANN]

/-- Tensor-product matrix factorization `spinnGridEval S tGrid xGrid = V * Wᵀ`, reducing `M_t * M_x`
two-dimensional evaluations to `M_t + M_x` univariate network forward passes plus a rank-`r`
matrix product. -/
theorem spinnGridEval_eq_mulTranspose {r N_t N_x M_t M_x : ℕ} (S : SeparablePINN2D r N_t N_x)
    (tGrid : Fin M_t → ℝ) (xGrid : Fin M_x → ℝ) :
    spinnGridEval S tGrid xGrid =
      Matrix.of (fun a j ↦ (S.v j).eval (tGrid a)) *
        (Matrix.of fun b j ↦ (S.w j).eval (xGrid b)).transpose := by
  ext a b
  simp [SeparablePINN2D.eval_def, Matrix.mul_apply]

private lemma extract_body_singleHiddenPINN {r : ℕ} (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1)
    (hout : Φ.outDim = r) (hlen : Φ.length = 2) :
    ∃ (M : ℕ) (basis : Fin r → SingleHiddenPINN M),
      ∀ (t : ℝ) (j : Fin r),
        Φ.realizeAt Real.sigmoid hin hout (fun _ ↦ t) j = (basis j).eval t := by
  rcases Φ with ⟨m, n, c⟩
  dsimp at hin hout; subst hin; subst hout
  cases c with
  | single L =>
    simp only [NeuralNetwork.ANN.length_mk, NeuralNetwork.ANNChain.length_single] at hlen
    omega
  | cons L₁ tail =>
    cases tail with
    | single L₂ =>
      refine ⟨_, fun j ↦ ⟨fun k ↦ L₁.weight k 0, L₁.bias, fun k ↦ L₂.weight j k, L₂.bias j⟩,
        fun t j ↦ ?_⟩
      simp only [NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
        NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
        NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        NeuralNetwork.multidimAct_apply, Fin.sum_univ_one, SingleHiddenPINN.eval_mk]
    | cons L₂ tail' =>
      have hge := tail'.one_le_length
      simp only [NeuralNetwork.ANN.length_mk, NeuralNetwork.ANNChain.length_cons] at hlen
      omega

/-- **2D SPINN Universal Approximation on Rectangles**: every continuous bivariate function
`u : ℝ → ℝ → ℝ` on `[t₀, t₁] × [x₀, x₁]` can be uniformly approximated within any `ε > 0` by a
rank-`r` two-dimensional separable sigmoid PINN `SeparablePINN2D r N_t N_x`. -/
theorem exists_separablePINN2D_approx_Icc {t₀ t₁ x₀ x₁ ε : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Set.Icc t₀ t₁ ×ˢ Set.Icc x₀ x₁)) (hε : 0 < ε) :
    ∃ (r N_t N_x : ℕ) (S : SeparablePINN2D r N_t N_x),
      ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Set.Icc x₀ x₁, |S.eval t x - u t x| < ε := by
  let emb : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ vec2 p.1 p.2
  let proj : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun z ↦ (z 0, z 1)
  have hemb_cont : Continuous emb := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
    have hpi : Continuous (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) :=
      continuous_pi <| Fin.cases continuous_fst <| Fin.cases continuous_snd fun i ↦ Fin.elim0 i
    exact e.symm.continuous.comp hpi
  have hproj_cont : Continuous proj :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  let box : Set (ℝ × ℝ) := Set.Icc t₀ t₁ ×ˢ Set.Icc x₀ x₁
  let K : Set (EuclideanSpace ℝ (Fin 2)) := emb '' box
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hemb_cont
  have hmaps : Set.MapsTo proj K box := by rintro _ ⟨⟨t, x⟩, htx, rfl⟩; exact htx
  have hf_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ u (z 0) (z 1)) K :=
    hu.comp hproj_cont.continuousOn hmaps
  obtain ⟨r, S₀, hlen, happrox⟩ :=
    NeuralNetwork.exists_separableANN_sigmoid_approx_compact (by norm_num : 0 < 2) hK hf_cont hε
  obtain ⟨N_t, v, hv⟩ :=
    extract_body_singleHiddenPINN (S₀.body 0) (S₀.body_inDim 0) (S₀.body_outDim 0) (hlen 0)
  obtain ⟨N_x, w, hw⟩ :=
    extract_body_singleHiddenPINN (S₀.body 1) (S₀.body_inDim 1) (S₀.body_outDim 1) (hlen 1)
  refine ⟨r, N_t, N_x, ⟨v, w⟩, fun t ht x hx ↦ ?_⟩
  have hmem : vec2 t x ∈ K := ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  have heval : (SeparablePINN2D.mk v w).eval t x = S₀.evalEuclid Real.sigmoid (vec2 t x) := by
    rw [SeparablePINN2D.eval_mk, NeuralNetwork.SeparableANN.evalEuclid_apply,
      NeuralNetwork.SeparableANN.eval_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.prod_univ_two, NeuralNetwork.SeparableANN.coordEval_def,
      NeuralNetwork.SeparableANN.coordEval_def]
    change (v j).eval t * (w j).eval x =
      (S₀.body 0).realizeAt Real.sigmoid (S₀.body_inDim 0) (S₀.body_outDim 0) (fun _ ↦ t) j *
        (S₀.body 1).realizeAt Real.sigmoid (S₀.body_inDim 1) (S₀.body_outDim 1) (fun _ ↦ x) j
    rw [hv t j, hw x j]
  rw [heval]
  simpa [vec2_zero, vec2_one] using happrox (vec2 t x) hmem

/-- Temporal output-layer initialization weight
`2 (Δt / Δζ) (0.0001 u₀''(x_k) - 5 u₀(x_k)³ + 5 u₀(x_k))` for the 2D SPINN temporal basis networks
in the Allen–Cahn benchmark. -/
@[expose] noncomputable def allenCahnInitTimeWeight (Δt Δζ : ℝ) (u0 : ℝ → ℝ) (x_k : ℝ) : ℝ :=
  2 * (Δt / Δζ) * ((1 / 10000) * iteratedDeriv 2 u0 x_k - 5 * (u0 x_k) ^ 3 + 5 * u0 x_k)

lemma allenCahnInitTimeWeight_def (Δt Δζ : ℝ) (u0 : ℝ → ℝ) (x_k : ℝ) :
    allenCahnInitTimeWeight Δt Δζ u0 x_k =
      2 * (Δt / Δζ) *
        ((1 / 10000) * iteratedDeriv 2 u0 x_k - 5 * (u0 x_k) ^ 3 + 5 * u0 x_k) := rfl

/-- Spatial output-layer initialization weight `2 (Δx / Δζ) u₀'(x_k)` for the 2D SPINN spatial
basis networks in the Allen–Cahn benchmark. -/
@[expose] noncomputable def allenCahnInitSpaceWeight (Δx Δζ : ℝ) (u0 : ℝ → ℝ) (x_k : ℝ) : ℝ :=
  2 * (Δx / Δζ) * deriv u0 x_k

lemma allenCahnInitSpaceWeight_def (Δx Δζ : ℝ) (u0 : ℝ → ℝ) (x_k : ℝ) :
    allenCahnInitSpaceWeight Δx Δζ u0 x_k = 2 * (Δx / Δζ) * deriv u0 x_k := rfl

/-- Physics-informed data-driven (PIDD) Allen–Cahn output-layer weight
`(Δx / (2 κ_k Δζ)) (0.0001 u₀''(x_k) - 5 u_{jk}³ + 5 u_{jk})`. -/
@[expose] noncomputable def allenCahnPIDDWeight (Δx κ_k Δζ : ℝ) (u0 : ℝ → ℝ) (x_k u_jk : ℝ) : ℝ :=
  (Δx / (2 * κ_k * Δζ)) * ((1 / 10000) * iteratedDeriv 2 u0 x_k - 5 * u_jk ^ 3 + 5 * u_jk)

lemma allenCahnPIDDWeight_def (Δx κ_k Δζ : ℝ) (u0 : ℝ → ℝ) (x_k u_jk : ℝ) :
    allenCahnPIDDWeight Δx κ_k Δζ u0 x_k u_jk =
      (Δx / (2 * κ_k * Δζ)) * ((1 / 10000) * iteratedDeriv 2 u0 x_k - 5 * u_jk ^ 3 + 5 * u_jk) :=
  rfl

/-- Exact resonant derivative matching for `allenCahnInitTimeWeight` when `Δt ≠ 0` and `Δζ ≠ 0`. -/
theorem resonant_allenCahnInitTimeWeight {Δt Δζ : ℝ} (hΔt : Δt ≠ 0) (hΔζ : Δζ ≠ 0)
    (u0 : ℝ → ℝ) (x_k : ℝ) :
    (Δζ / (2 * Δt)) * allenCahnInitTimeWeight Δt Δζ u0 x_k =
      (1 / 10000) * iteratedDeriv 2 u0 x_k - 5 * (u0 x_k) ^ 3 + 5 * u0 x_k := by
  rw [allenCahnInitTimeWeight_def]; field_simp [hΔt, hΔζ]

/-- Exact resonant derivative matching for `allenCahnInitSpaceWeight` when `Δx ≠ 0` and `Δζ ≠ 0`. -/
theorem resonant_allenCahnInitSpaceWeight {Δx Δζ : ℝ} (hΔx : Δx ≠ 0) (hΔζ : Δζ ≠ 0)
    (u0 : ℝ → ℝ) (x_k : ℝ) :
    (Δζ / (2 * Δx)) * allenCahnInitSpaceWeight Δx Δζ u0 x_k = deriv u0 x_k := by
  rw [allenCahnInitSpaceWeight_def]; field_simp [hΔx, hΔζ]

/-- Exact neighbor-summed (`κ_k`) derivative matching for `allenCahnPIDDWeight` when `Δx ≠ 0`,
`κ_k ≠ 0`, and `Δζ ≠ 0`. -/
theorem resonant_allenCahnPIDDWeight {Δx κ_k Δζ : ℝ} (hΔx : Δx ≠ 0) (hκ : κ_k ≠ 0)
    (hΔζ : Δζ ≠ 0) (u0 : ℝ → ℝ) (x_k u_jk : ℝ) :
    (2 * Δζ / Δx) * κ_k * allenCahnPIDDWeight Δx κ_k Δζ u0 x_k u_jk =
      (1 / 10000) * iteratedDeriv 2 u0 x_k - 5 * u_jk ^ 3 + 5 * u_jk := by
  rw [allenCahnPIDDWeight_def]; field_simp [hΔx, hκ, hΔζ]

/-- Periodic per-step RR-weight reset: resetting `emaTrajectory` to `v₀ = 1` at each step yields
`γ + (1 - γ) * obs 0` after one update, which is strictly positive whenever `0 < γ ≤ 1` and
`0 ≤ obs 0` (preventing stagnation near zero denominator weights). -/
theorem emaTrajectory_reset_one_step {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {obs : ℕ → ℝ}
    (hobs : 0 ≤ obs 0) :
    emaTrajectory γ 1 obs 1 = γ + (1 - γ) * obs 0 ∧ 0 < emaTrajectory γ 1 obs 1 := by
  have heq : emaTrajectory γ 1 obs 1 = γ + (1 - γ) * obs 0 := by
    rw [emaTrajectory_succ, emaTrajectory_zero, mul_one]
  exact ⟨heq, by rw [heq]; linarith [mul_nonneg (sub_nonneg.mpr hγ1) hobs]⟩

end SPINN2D

/-! ### 2. One-Dimensional Allen–Cahn Phase-Field Equation and Free-Energy Dissipation -/

section AllenCahn

/-- Cubic bistable reaction term `5 u³ - 5 u` of the Allen–Cahn equation. -/
@[expose] def allenCahnReaction (u : ℝ) : ℝ := 5 * u ^ 3 - 5 * u
lemma allenCahnReaction_def (u : ℝ) : allenCahnReaction u = 5 * u ^ 3 - 5 * u := rfl
@[simp, grind =] lemma allenCahnReaction_apply (u : ℝ) :
    allenCahnReaction u = 5 * u ^ 3 - 5 * u := rfl

/-- Quartic Ginzburg–Landau double-well potential `(5 / 4) (u² - 1)²` whose derivative is
`allenCahnReaction`. -/
@[expose] noncomputable def allenCahnPotential (u : ℝ) : ℝ := (5 / 4) * (u ^ 2 - 1) ^ 2
lemma allenCahnPotential_def (u : ℝ) : allenCahnPotential u = (5 / 4) * (u ^ 2 - 1) ^ 2 := rfl

/-- Benchmark diffusivity `0.0001 = 1 / 10000` in the Allen–Cahn equation. -/
@[expose] noncomputable def allenCahnDiffusivity : ℝ := 1 / 10000
lemma allenCahnDiffusivity_def : allenCahnDiffusivity = 1 / 10000 := rfl

/-- `allenCahnPotential` is everywhere nonnegative and vanishes iff `u = 1 ∨ u = -1`. -/
theorem allenCahnPotential_nonneg_and_eq_zero_iff (u : ℝ) :
    0 ≤ allenCahnPotential u ∧ (allenCahnPotential u = 0 ↔ u = 1 ∨ u = -1) := by
  rw [allenCahnPotential_def]
  refine ⟨by positivity, ?_⟩
  rw [mul_eq_zero, or_iff_right (by norm_num : (5 / 4 : ℝ) ≠ 0), sq_eq_zero_iff, sub_eq_zero,
    show (1 : ℝ) = 1 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg]
  norm_num

/-- Exact derivative `HasDerivAt allenCahnPotential (allenCahnReaction u) u`. -/
theorem hasDerivAt_allenCahnPotential (u : ℝ) :
    HasDerivAt allenCahnPotential (allenCahnReaction u) u := by
  rw [funext allenCahnPotential_def]
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * u) u :=
    ((hasDerivAt_sq (hasDerivAt_id' u)).sub_const 1).congr_deriv (by ring)
  exact ((hasDerivAt_sq hsq).const_mul (5 / 4)).congr_deriv (by rw [allenCahnReaction_def]; ring)

/-- Homogeneous equilibria of `allenCahnReaction`: `5 u³ - 5 u = 0 ↔ u = 0 ∨ u = 1 ∨ u = -1`. -/
theorem allenCahnReaction_eq_zero_iff (u : ℝ) :
    allenCahnReaction u = 0 ↔ u = 0 ∨ u = 1 ∨ u = -1 := by
  rw [allenCahnReaction_def, show 5 * u ^ 3 - 5 * u = 5 * u * ((u - 1) * (u + 1)) by ring,
    mul_eq_zero, mul_eq_zero, or_iff_right (by norm_num : (5 : ℝ) ≠ 0), mul_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg]

/-- Pointwise Allen–Cahn PDE residual `∂_t u(t, x) - α ∂_{xx} u(t, x) + 5 u(t, x)³ - 5 u(t, x)`. -/
@[expose] noncomputable def allenCahnResidual (α : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun τ ↦ u τ x) t - α * iteratedDeriv 2 (fun ξ ↦ u t ξ) x + allenCahnReaction (u t x)

lemma allenCahnResidual_def (α : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    allenCahnResidual α u t x =
      deriv (fun τ ↦ u τ x) t - α * iteratedDeriv 2 (fun ξ ↦ u t ξ) x +
        allenCahnReaction (u t x) := rfl

/-- Benchmark initial profile `u(0, x) = x² cos(π x)` on `[-1, 1]` for the Allen–Cahn equation. -/
@[expose] noncomputable def allenCahnInit (x : ℝ) : ℝ := x ^ 2 * Real.cos (Real.pi * x)
lemma allenCahnInit_def (x : ℝ) : allenCahnInit x = x ^ 2 * Real.cos (Real.pi * x) := rfl

/-- Even symmetry `allenCahnInit (-x) = allenCahnInit x`. -/
theorem allenCahnInit_even (x : ℝ) : allenCahnInit (-x) = allenCahnInit x := by
  rw [allenCahnInit_def, allenCahnInit_def, neg_sq, mul_neg, Real.cos_neg]

/-- Periodic value compatibility at `x = ±1`: `allenCahnInit (-1) = allenCahnInit 1 = -1`. -/
theorem allenCahnInit_endpoints :
    allenCahnInit (-1) = -1 ∧ allenCahnInit 1 = -1 ∧ allenCahnInit (-1) = allenCahnInit 1 := by
  have h1 : allenCahnInit 1 = -1 := by rw [allenCahnInit_def]; simp [Real.cos_pi]
  have hm1 : allenCahnInit (-1) = -1 := by rw [allenCahnInit_even, h1]
  exact ⟨hm1, h1, hm1.trans h1.symm⟩

/-- Exact spatial derivative `HasDerivAt` of `allenCahnInit`. -/
theorem hasDerivAt_allenCahnInit (x : ℝ) :
    HasDerivAt allenCahnInit
      (2 * x * Real.cos (Real.pi * x) - Real.pi * x ^ 2 * Real.sin (Real.pi * x)) x := by
  rw [funext allenCahnInit_def]
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x :=
    (hasDerivAt_sq (hasDerivAt_id' x)).congr_deriv (mul_one _)
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x :=
    ((hasDerivAt_id' x).const_mul Real.pi).congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s))
      (-Real.sin (Real.pi * x) * Real.pi) x := (Real.hasDerivAt_cos _).comp x hlin
  exact (h1.mul h2).congr_deriv (by ring)

/-- Opposite endpoint slopes `deriv allenCahnInit (-1) = 2` and `deriv allenCahnInit 1 = -2` at
`t = 0`. -/
theorem deriv_allenCahnInit_endpoints :
    deriv allenCahnInit (-1) = 2 ∧ deriv allenCahnInit 1 = -2 ∧
      deriv allenCahnInit (-1) ≠ deriv allenCahnInit 1 := by
  have hm1 : deriv allenCahnInit (-1) = 2 := by
    rw [(hasDerivAt_allenCahnInit (-1)).deriv]
    simp [mul_neg, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
  have h1 : deriv allenCahnInit 1 = -2 := by
    rw [(hasDerivAt_allenCahnInit 1).deriv]
    simp [Real.cos_pi, Real.sin_pi]
  exact ⟨hm1, h1, by rw [hm1, h1]; norm_num⟩

/-- Classical periodic solution predicate for the 1D Allen–Cahn equation on
`t ∈ (0, T], x ∈ [-1, 1]`. -/
@[expose] def IsAllenCahnPeriodicSol (α T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ioc 0 T, (∀ x ∈ Set.Icc (-1) 1, DifferentiableAt ℝ (fun τ ↦ u τ x) t) ∧
    ContDiff ℝ 2 (u t)) ∧
  (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Set.Icc (-1) 1, allenCahnResidual α u t x = 0) ∧
  (∀ t ∈ Set.Ioc 0 T, u t (-1) = u t 1) ∧
  ∀ t ∈ Set.Ioc 0 T, deriv (fun ξ ↦ u t ξ) (-1) = deriv (fun ξ ↦ u t ξ) 1

/-- For `0 < T`, a spatially and temporally constant state `u ≡ c` solves `IsAllenCahnPeriodicSol`
if and only if `c ∈ {0, 1, -1}`, and achieves zero `NeuralNetwork.physicsLoss` on any collocation
grid in `(0, T] × [-1, 1]`. -/
theorem isAllenCahnPeriodicSol_const_iff {α T : ℝ} (hT : 0 < T) (c : ℝ) :
    (IsAllenCahnPeriodicSol α T (fun _ _ ↦ c) ↔ c = 0 ∨ c = 1 ∨ c = -1) ∧
      ((c = 0 ∨ c = 1 ∨ c = -1) → ∀ {ι : Type*} [Fintype ι] (pts : ι → ℝ × ℝ),
        (∀ i, pts i ∈ Set.Ioc 0 T ×ˢ Set.Icc (-1) 1) →
        NeuralNetwork.physicsLoss
          (fun w p ↦ allenCahnResidual α (Function.curry w) p.1 p.2) 0 pts
          (fun _ : ℝ × ℝ ↦ c) = 0) := by
  have hc_res : ∀ t x : ℝ, allenCahnResidual α (fun _ _ ↦ c) t x = allenCahnReaction c :=
    fun t x ↦ by
      rw [allenCahnResidual_def, iteratedDeriv_succ, iteratedDeriv_one]
      simp
  refine ⟨⟨fun h ↦ ?_, fun hc ↦ ?_⟩, fun hc ι _ pts _ ↦ ?_⟩
  · have hmem : T ∈ Set.Ioc 0 T ∧ (0 : ℝ) ∈ Set.Icc (-1) 1 := ⟨⟨hT, le_rfl⟩, by norm_num⟩
    have hz := h.2.1 T hmem.1 0 hmem.2
    rwa [hc_res, allenCahnReaction_eq_zero_iff] at hz
  · refine ⟨fun _ _ ↦ ⟨fun _ _ ↦ differentiableAt_const c, contDiff_const⟩,
      fun t _ x _ ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
    rw [hc_res, allenCahnReaction_eq_zero_iff]; exact hc
  · refine NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ pts fun i ↦ ?_
    change allenCahnResidual α (fun _ _ ↦ c) (pts i).1 (pts i).2 = 0
    rw [hc_res, allenCahnReaction_eq_zero_iff]; exact hc

/-- Ginzburg–Landau free-energy functional
`E[v] = ∫_{-1}^1 ((α / 2) (v'(x))² + (5 / 4) (v(x)² - 1)²) dx`. -/
@[expose] noncomputable def allenCahnEnergy (α : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, ((α / 2) * (deriv v x) ^ 2 + allenCahnPotential (v x))

lemma allenCahnEnergy_def (α : ℝ) (v : ℝ → ℝ) :
    allenCahnEnergy α v =
      ∫ x in (-1 : ℝ)..1, ((α / 2) * (deriv v x) ^ 2 + allenCahnPotential (v x)) := rfl

/-- Exact Ginzburg–Landau free-energy orbital derivative identity: along any `C³` spatially periodic
solution of `allenCahnResidual α u t x = 0` on `[-1, 1]`,
`d/dt allenCahnEnergy α (u t) = -∫_{-1}^1 (∂_t u(t, x))² dx`. -/
theorem hasDerivAt_allenCahnEnergy {α t : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hpde : ∀ x ∈ Set.Icc (-1) 1, allenCahnResidual α u t x = 0)
    (hper_val : ∀ τ : ℝ, u τ (-1) = u τ 1)
    (hper_slope : deriv (fun ξ ↦ u t ξ) (-1) = deriv (fun ξ ↦ u t ξ) 1) :
    HasDerivAt (fun τ ↦ allenCahnEnergy α (u τ))
      (-∫ x in (-1 : ℝ)..1, (deriv (fun τ ↦ u τ x) t) ^ 2) t := by
  have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu.of_le (by norm_num)
  let F : ℝ → ℝ → ℝ :=
    fun τ x ↦ (α / 2) * (deriv (fun ξ ↦ u τ ξ) x) ^ 2 + allenCahnPotential (u τ x)
  have hux_c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ u p.1 ξ) p.2) :=
    contDiff_deriv_snd hu (by norm_num)
  have hF_c1 : ContDiff ℝ 1 (Function.uncurry F) := by
    have hF_c2 : ContDiff ℝ 2 (Function.uncurry F) := by
      change ContDiff ℝ 2 fun p : ℝ × ℝ ↦
        (α / 2) * (deriv (fun ξ ↦ u p.1 ξ) p.2) ^ 2 + (5 / 4) * ((u p.1 p.2) ^ 2 - 1) ^ 2
      exact (contDiff_const.mul (hux_c2.pow 2)).add
        (contDiff_const.mul (((hu2.pow 2).sub contDiff_const).pow 2))
    exact hF_c2.of_le (by norm_num)
  have hd_int := hasDerivAt_intervalIntegral_of_contDiff hF_c1 (-1) 1 t
  let ψ : ℝ → ℝ := fun x ↦ deriv (fun τ ↦ u τ x) t
  let φ : ℝ → ℝ := fun x ↦ α * deriv (fun ξ ↦ u t ξ) x
  have hpt : ∀ x : ℝ, deriv (fun τ ↦ F τ x) t =
      φ x * deriv ψ x + allenCahnReaction (u t x) * ψ x := fun x ↦ by
    have h_ut : HasDerivAt (fun τ ↦ u τ x) (ψ x) t :=
      (hasDerivAt_fst_of_contDiff hu2 two_ne_zero t x).congr_deriv
        (hasDerivAt_fst_of_contDiff hu2 two_ne_zero t x).deriv.symm
    have h_pot : HasDerivAt (allenCahnPotential ∘ fun τ ↦ u τ x)
        (allenCahnReaction (u t x) * ψ x) t :=
      (hasDerivAt_allenCahnPotential (u t x)).comp t h_ut
    have h_ux : HasDerivAt (fun τ ↦ deriv (fun ξ ↦ u τ ξ) x) (deriv ψ x) t :=
      hasDerivAt_mixed_partial_eq hu2 t x
    have h_grad : HasDerivAt (fun τ ↦ (α / 2) * (deriv (fun ξ ↦ u τ ξ) x) ^ 2)
        (φ x * deriv ψ x) t :=
      ((hasDerivAt_sq h_ux).const_mul (α / 2)).congr_deriv (by dsimp [φ]; ring)
    exact (h_grad.add h_pot).deriv
  have hut_c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u τ p.2) p.1) :=
    contDiff_deriv_fst hu (by norm_num)
  have hψ_c2 : ContDiff ℝ 2 ψ := hut_c2.comp (contDiff_const.prodMk contDiff_id)
  have hφ_c2 : ContDiff ℝ 2 φ :=
    contDiff_const.mul (hux_c2.comp (contDiff_const.prodMk contDiff_id))
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (α * iteratedDeriv 2 (u t) x) x := fun x ↦ by
    have hd1 : HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x :=
      (((hux_c2.comp (contDiff_const.prodMk contDiff_id)).contDiffAt).differentiableAt
        two_ne_zero).hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hd1.const_mul α
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (deriv ψ x) x := fun x ↦
    ((hψ_c2.contDiffAt).differentiableAt two_ne_zero).hasDerivAt
  have hφ'_eq : deriv φ = fun x ↦ α * iteratedDeriv 2 (u t) x :=
    funext fun x ↦ (hφ_deriv x).deriv
  have hφ'_cont : Continuous (fun x ↦ α * iteratedDeriv 2 (u t) x) :=
    hφ'_eq ▸ hφ_c2.continuous_deriv (by norm_num)
  have hψ'_cont : Continuous (deriv ψ) := hψ_c2.continuous_deriv (by norm_num)
  have hut_cont : Continuous (u t) := hu2.continuous.comp (continuous_const.prodMk continuous_id)
  have hreact_cont : Continuous (fun x ↦ allenCahnReaction (u t x) * ψ x) := by
    have hr : Continuous (fun x ↦ allenCahnReaction (u t x)) := by
      simp_rw [allenCahnReaction_def]
      exact (continuous_const.mul (hut_cont.pow 3)).sub (continuous_const.mul hut_cont)
    exact hr.mul hψ_c2.continuous
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (-1 : ℝ)) (b := 1)
    (fun x _ ↦ hφ_deriv x) (fun x _ ↦ hψ_deriv x)
    (hφ'_cont.intervalIntegrable _ _) (hψ'_cont.intervalIntegrable _ _)
  have hbnd : φ 1 * ψ 1 - φ (-1) * ψ (-1) = 0 := by
    have hφ_per : φ (-1) = φ 1 := by dsimp [φ]; rw [hper_slope]
    have hψ_per : ψ (-1) = ψ 1 := by
      dsimp [ψ]
      rw [show (fun τ ↦ u τ (-1)) = fun τ ↦ u τ 1 from funext hper_val]
    rw [hφ_per, hψ_per, sub_self]
  rw [hbnd, zero_sub] at hibp
  have hint1 : IntervalIntegrable (fun x ↦ φ x * deriv ψ x) MeasureTheory.volume (-1) 1 :=
    (Continuous.mul hφ_c2.continuous hψ'_cont).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x ↦ -(α * iteratedDeriv 2 (u t) x * ψ x))
      MeasureTheory.volume (-1) 1 :=
    (Continuous.neg (Continuous.mul hφ'_cont hψ_c2.continuous)).intervalIntegrable _ _
  refine hd_int.congr_deriv ?_
  simp_rw [hpt]
  rw [intervalIntegral.integral_add hint1 (hreact_cont.intervalIntegrable _ _),
    hibp, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_add hint2 (hreact_cont.intervalIntegrable _ _),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  intro x hx
  have hp := hpde x hx
  rw [allenCahnResidual_def] at hp
  dsimp only [ψ]
  linear_combination (deriv (fun τ ↦ u τ x) t) * hp

/-- **Ginzburg–Landau Free-Energy Nonnegativity and Dissipation Theorem**: for `0 ≤ α` and any `C³`
periodic solution of `allenCahnResidual α u t x = 0` on `[-1, 1]`, `0 ≤ allenCahnEnergy α (u t)`,
`HasDerivAt` equals `-∫_{-1}^1 (∂_t u(t, x))² dx`, and
`deriv (fun τ ↦ allenCahnEnergy α (u τ)) t ≤ 0`. -/
theorem allenCahnEnergy_dissipation {α t : ℝ} (hα : 0 ≤ α) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hpde : ∀ x ∈ Set.Icc (-1) 1, allenCahnResidual α u t x = 0)
    (hper_val : ∀ τ : ℝ, u τ (-1) = u τ 1)
    (hper_slope : deriv (fun ξ ↦ u t ξ) (-1) = deriv (fun ξ ↦ u t ξ) 1) :
    0 ≤ allenCahnEnergy α (u t) ∧
      HasDerivAt (fun τ ↦ allenCahnEnergy α (u τ))
        (-∫ x in (-1 : ℝ)..1, (deriv (fun τ ↦ u τ x) t) ^ 2) t ∧
      deriv (fun τ ↦ allenCahnEnergy α (u τ)) t ≤ 0 := by
  have hd := hasDerivAt_allenCahnEnergy hu hpde hper_val hper_slope
  have hnonneg_E : 0 ≤ allenCahnEnergy α (u t) := by
    rw [allenCahnEnergy_def]
    refine intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ ?_
    exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (allenCahnPotential_nonneg_and_eq_zero_iff (u t x)).1
  have hnonpos : deriv (fun τ ↦ allenCahnEnergy α (u τ)) t ≤ 0 := by
    rw [hd.deriv, Right.neg_nonpos_iff]
    exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  exact ⟨hnonneg_E, hd, hnonpos⟩

end AllenCahn

/-! ### 3. One-Dimensional Linear Advection Equation, `L²` Conservation, and Uniqueness -/

section Advection

/-- Pointwise residual `∂_t u(t, x) + c ∂_x u(t, x)` of the 1D linear advection equation. -/
@[expose] noncomputable def advectionResidual (c : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun τ ↦ u τ x) t + c * deriv (fun ξ ↦ u t ξ) x

lemma advectionResidual_def (c : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    advectionResidual c u t x = deriv (fun τ ↦ u τ x) t + c * deriv (fun ξ ↦ u t ξ) x := rfl

/-- Classical periodic initial-boundary-value problem solution predicate on `[0, T] × [0, 2π]` for
`∂_t u + c ∂_x u = 0`, `u(0, x) = sin x`, and `u(t, 0) = u(t, 2π)`. -/
@[expose] def IsAdvectionIBVPSol (c T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry u) ∧
    (∀ x ∈ Set.Icc 0 (2 * Real.pi), u 0 x = Real.sin x) ∧
    (∀ t ∈ Set.Icc 0 T, u t 0 = u t (2 * Real.pi)) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 (2 * Real.pi), advectionResidual c u t x = 0

/-- Exact traveling-wave solution `u(t, x) = sin(x - c t)` of the periodic advection IBVP. -/
@[expose] noncomputable def advectionExact (c t x : ℝ) : ℝ := Real.sin (x - c * t)

lemma advectionExact_def (c t x : ℝ) : advectionExact c t x = Real.sin (x - c * t) := rfl

@[simp, grind =]
lemma advectionExact_apply (c t x : ℝ) : advectionExact c t x = Real.sin (x - c * t) := rfl

/-- Exact rank-`2` separable trigonometric decomposition
`sin(x - c t) = cos(c t) sin x + (-sin(c t)) cos x`. -/
theorem advectionExact_separable_rank_two (c t x : ℝ) :
    advectionExact c t x = Real.cos (c * t) * Real.sin x + (-Real.sin (c * t)) * Real.cos x := by
  rw [advectionExact_def, Real.sin_sub]; ring

private lemma advectionResidual_advectionExact (c t x : ℝ) :
    advectionResidual c (advectionExact c) t x = 0 := by
  have hlin_t : HasDerivAt (fun τ ↦ x - c * τ) (-c) t :=
    ((hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)
  have ht_d := (Real.hasDerivAt_sin (x - c * t)).comp t hlin_t
  have hlin_x : HasDerivAt (fun ξ ↦ ξ - c * t) 1 x := (hasDerivAt_id' x).sub_const (c * t)
  have hx_d := (Real.hasDerivAt_sin (x - c * t)).comp x hlin_x
  rw [advectionResidual_def]
  change deriv (Real.sin ∘ fun τ ↦ x - c * τ) t +
    c * deriv (Real.sin ∘ fun ξ ↦ ξ - c * t) x = 0
  rw [ht_d.deriv, hx_d.deriv]; ring

/-- For all `c T : ℝ`, `advectionExact c` solves `IsAdvectionIBVPSol c T`. -/
theorem isAdvectionIBVPSol_advectionExact (c T : ℝ) :
    IsAdvectionIBVPSol c T (advectionExact c) := by
  have hcd : ContDiff ℝ 1 (Function.uncurry (advectionExact c)) :=
    Real.contDiff_sin.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
  refine ⟨hcd, fun x _ ↦ by simp, fun t _ ↦ ?_, fun t _ x _ ↦
    advectionResidual_advectionExact c t x⟩
  simp only [advectionExact_apply, zero_sub]
  rw [show 2 * Real.pi - c * t = -(c * t) + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- Benchmark instantiation at transport speed `c = 80` and horizon `T = 1`, together with zero
composite `NeuralNetwork.pinnLoss` on any collocation and initial-condition grids. -/
theorem isAdvectionIBVPSol_advection_eighty {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]
    (w_p w_b : ℝ) (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ × ℝ)
    (hb : ∀ j, (pts_b j).1 = 0) :
    IsAdvectionIBVPSol 80 1 (advectionExact 80) ∧
      NeuralNetwork.pinnLoss w_p w_b
        (fun w p ↦ advectionResidual 80 (Function.curry w) p.1 p.2) 0
        id (fun p ↦ Real.sin p.2) pts_p pts_b (Function.uncurry (advectionExact 80)) = 0 := by
  refine ⟨isAdvectionIBVPSol_advectionExact 80 1, ?_⟩
  have hp0 : ∀ i : ι_p,
      advectionResidual 80 (advectionExact 80) (pts_p i).1 (pts_p i).2 = 0 :=
    fun i ↦ advectionResidual_advectionExact 80 (pts_p i).1 (pts_p i).2
  have hb0 : ∀ j : ι_b, advectionExact 80 (pts_b j).1 (pts_b j).2 = Real.sin (pts_b j).2 :=
    fun j ↦ by rw [hb j]; simp
  rw [NeuralNetwork.pinnLoss_def,
    NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ pts_p hp0,
    NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ pts_b hb0,
    mul_zero, mul_zero, add_zero]

/-- Spatial `L²([0, 2π])` conservation: for `0 ≤ T` and any `C¹` solution of
`advectionResidual c u = 0` on `[0, T] × [0, 2π]` with `u(t, 0) = u(t, 2π)`,
`∫_0^{2π} u(t, x)² dx = ∫_0^{2π} u(0, x)² dx` for all `t ∈ [0, T]`. -/
theorem advection_spatial_L2_conserved {c T : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hpde : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 (2 * Real.pi), advectionResidual c u t x = 0)
    (hper : ∀ t ∈ Set.Icc 0 T, u t 0 = u t (2 * Real.pi))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), (u t x) ^ 2) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), (u 0 x) ^ 2 := by
  let E : ℝ → ℝ := fun τ ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), (u τ x) ^ 2
  have hsq_c1 : ContDiff ℝ 1 (Function.uncurry fun τ x ↦ (u τ x) ^ 2) := hu.pow 2
  have hdE : ∀ s ∈ Set.Icc 0 T, HasDerivAt E 0 s := fun s hs ↦ by
    have hd_int := hasDerivAt_intervalIntegral_of_contDiff hsq_c1 0 (2 * Real.pi) s
    refine hd_int.congr_deriv ?_
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hcongr : Set.EqOn (fun x ↦ deriv (fun τ ↦ (u τ x) ^ 2) s)
        (fun x ↦ -c * (2 * u s x * deriv (u s) x)) (Set.uIcc 0 (2 * Real.pi)) := by
      rw [Set.uIcc_of_le h2pi]
      intro x hx
      have hut : HasDerivAt (fun τ ↦ u τ x) (deriv (fun τ ↦ u τ x) s) s :=
        (hasDerivAt_fst_of_contDiff hu one_ne_zero s x).congr_deriv
          (hasDerivAt_fst_of_contDiff hu one_ne_zero s x).deriv.symm
      have hsq_d : deriv (fun τ ↦ (u τ x) ^ 2) s = 2 * u s x * deriv (fun τ ↦ u τ x) s :=
        (hasDerivAt_sq hut).deriv
      have hp := hpde s hs x hx
      rw [advectionResidual_def] at hp
      dsimp only
      rw [hsq_d]; linear_combination 2 * u s x * hp
    rw [intervalIntegral.integral_congr hcongr]
    have hprim : ∀ x ∈ Set.uIcc 0 (2 * Real.pi),
        HasDerivAt (fun ξ ↦ -c * (u s ξ) ^ 2) (-c * (2 * u s x * deriv (u s) x)) x := fun x _ ↦ by
      have hux : HasDerivAt (u s) (deriv (u s) x) x :=
        (hasDerivAt_snd_of_contDiff hu one_ne_zero s x).congr_deriv
          (hasDerivAt_snd_of_contDiff hu one_ne_zero s x).deriv.symm
      exact ((hasDerivAt_sq hux).const_mul (-c)).congr_deriv (by ring)
    have hcont_ux : Continuous (deriv (u s)) :=
      (contDiff_deriv_snd hu le_rfl).continuous.comp (continuous_const.prodMk continuous_id)
    have hcont_u : Continuous (u s) :=
      hu.continuous.comp (continuous_const.prodMk continuous_id)
    have hint : IntervalIntegrable (fun x ↦ -c * (2 * u s x * deriv (u s) x))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((continuous_const.mul hcont_u).mul hcont_ux)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint, hper s hs, sub_self]
  exact eq_of_hasDerivAt_zero_Icc hdE ⟨le_rfl, hT⟩ ht

private lemma eq_zero_on_Icc_of_integral_eq_zero {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    (hint : (∫ x in a..b, g x) = 0) {x : ℝ} (hx : x ∈ Set.Icc a b) : g x = 0 := by
  let G : ℝ → ℝ := fun y ↦ ∫ s in a..y, g s
  have hG_zero : ∀ y ∈ Set.Icc a b, G y = 0 := fun y hy ↦ by
    have h1 : 0 ≤ G y :=
      intervalIntegral.integral_nonneg hy.1 fun s hs ↦ hg_nonneg s ⟨hs.1, hs.2.trans hy.2⟩
    have h2 : 0 ≤ ∫ s in y..b, g s :=
      intervalIntegral.integral_nonneg hy.2 fun s hs ↦ hg_nonneg s ⟨hy.1.trans hs.1, hs.2⟩
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) a y)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) y b)
    linarith
  have hd1 : HasDerivWithinAt G (g x) (Set.Icc a b) x :=
    (intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) a x)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x))
      hg_cont.continuousAt).hasDerivWithinAt
  have hd2 : HasDerivWithinAt G 0 (Set.Icc a b) x :=
    (hasDerivWithinAt_const x (Set.Icc a b) (0 : ℝ)).congr (fun y hy ↦ hG_zero y hy) (hG_zero x hx)
  exact (hd1.derivWithin (uniqueDiffOn_Icc hab x hx)).symm.trans
    (hd2.derivWithin (uniqueDiffOn_Icc hab x hx))

/-- **Global Uniqueness for the Periodic Linear Advection IBVP**: for `0 ≤ T` and any speed `c : ℝ`,
every `IsAdvectionIBVPSol c T u` coincides identically with `advectionExact c` throughout
`[0, T] × [0, 2π]`. -/
theorem eqOn_advectionExact_of_isAdvectionIBVPSol {c T : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ → ℝ}
    (hu : IsAdvectionIBVPSol c T u) {t x : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hx : x ∈ Set.Icc 0 (2 * Real.pi)) : u t x = advectionExact c t x := by
  have hex := isAdvectionIBVPSol_advectionExact c T
  let w : ℝ → ℝ → ℝ := fun s ξ ↦ u s ξ - advectionExact c s ξ
  have hw_c1 : ContDiff ℝ 1 (Function.uncurry w) := hu.1.sub hex.1
  have hw_per : ∀ s ∈ Set.Icc 0 T, w s 0 = w s (2 * Real.pi) := fun s hs ↦ by
    dsimp only [w]; rw [hu.2.2.1 s hs, hex.2.2.1 s hs]
  have hw_pde : ∀ s ∈ Set.Icc 0 T, ∀ ξ ∈ Set.Icc 0 (2 * Real.pi),
      advectionResidual c w s ξ = 0 := fun s hs ξ hξ ↦ by
    have hut := hasDerivAt_fst_of_contDiff hu.1 one_ne_zero s ξ
    have hvt := hasDerivAt_fst_of_contDiff hex.1 one_ne_zero s ξ
    have hux := hasDerivAt_snd_of_contDiff hu.1 one_ne_zero s ξ
    have hvx := hasDerivAt_snd_of_contDiff hex.1 one_ne_zero s ξ
    have hwt : deriv (fun τ ↦ w τ ξ) s =
        deriv (fun τ ↦ u τ ξ) s - deriv (fun τ ↦ advectionExact c τ ξ) s :=
      (hut.sub hvt).deriv.trans (by rw [hut.deriv, hvt.deriv])
    have hwx : deriv (w s) ξ = deriv (u s) ξ - deriv (advectionExact c s) ξ :=
      (hux.sub hvx).deriv.trans (by rw [hux.deriv, hvx.deriv])
    have hp1 := hu.2.2.2 s hs ξ hξ
    have hp2 := hex.2.2.2 s hs ξ hξ
    rw [advectionResidual_def] at hp1 hp2 ⊢
    rw [hwt, hwx]; linear_combination hp1 - hp2
  have hL2 := advection_spatial_L2_conserved hT hw_c1 hw_pde hw_per ht
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h0_int : (∫ ξ in (0 : ℝ)..(2 * Real.pi), (w 0 ξ) ^ 2) = 0 := by
    have hcongr : Set.EqOn (fun ξ ↦ (w 0 ξ) ^ 2) (fun _ ↦ 0) (Set.uIcc 0 (2 * Real.pi)) := by
      rw [Set.uIcc_of_le h2pi_pos.le]
      intro ξ hξ; dsimp only [w]; rw [hu.2.1 ξ hξ, hex.2.1 ξ hξ, sub_self, sq, zero_mul]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [h0_int] at hL2
  have hcont_g : Continuous (fun ξ ↦ (w t ξ) ^ 2) :=
    (hw_c1.continuous.comp (continuous_const.prodMk continuous_id)).pow 2
  have hsq0 := eq_zero_on_Icc_of_integral_eq_zero h2pi_pos hcont_g (fun _ _ ↦ sq_nonneg _) hL2 hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

end Advection

end Papers.arxiv_2412_19235
