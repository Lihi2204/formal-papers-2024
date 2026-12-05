module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Strniša, Mitja Jančič, Gregor Kosec,
   "Numerical analysis of small-strain elasto-plastic deformation using local Radial Basis
   Function approximation with Picard iteration", arXiv:2405.04970 (v1),
   https://arxiv.org/abs/2405.04970v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NonlinearEquations.PicardNewton
public import Papers.arxiv_2405_04970.ReturnMapping

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Constant-Stiffness Picard Iteration and Elasto-Plastic Witnesses

Formalization of the continuum equilibrium residual, incremental load-stepping, global
constant-stiffness Picard iteration equivalence, Banach contraction Q-linear convergence,
a posteriori stopping-criterion displacement error bounds, and joint non-vacuity witnesses for
return mapping and global Picard equilibrium from Strniša, Jančič, and Kosec
(`arXiv:2405.04970v1`, Sec. 2, 4.1, 4.3, 5).

## Main declarations
- Continuum residual and incremental loading: `equilibriumResidual`, `cumulativeLoad`,
  `uniformLoadStep`, `boundaryStressResidual`, `boundaryTractionResidual`,
  `elastoPlasticLoadResidual`, `elastoPlasticInternalForce`.
- Constant-stiffness Picard theory and matrix bridge: `elastoPlastic_incremental_iff_picardStep`,
  `elastoPlastic_incremental_iff_picardNext`, `elastoPlastic_incremental_eq_picardMap`,
  `elastoPlastic_picardIter_elastic_regime_const`, `elastoPlastic_picard_one_step_of_admissible`,
  `elastoPlastic_picardIter_tendsto`, `elastoPlastic_picardIter_convergesQLinearlyTo`,
  `elastoPlastic_norm_sub_le_of_residual_le`, `elastoPlastic_picardIter_error_bound_of_stopping`,
  `matrixInternalForce`, `matrixLoadResidual`, `elastoPlastic_matrix_incremental_iff_picardStep`,
  `elastoPlastic_matrix_incremental_iff_picardNext`.
- Benchmark witnesses: `benchmarkShearPicardOp`, `benchmarkShearPlasticForce`,
  `exists_benchmark_returnMap_consistency_witness`,
  `exists_benchmark_picard_plastic_equilibrium_witness`.

## Source correspondence
- `paper_plasticity_2d.tex` (`arXiv:2405.04970v1`):
  - Section 2, `\label{eq: div_free_iter}` (lines 259–277; `\vec{r}` for `\delta\vec{r}` on
    line 264): `equilibriumResidual`, `cumulativeLoad`, `uniformLoadStep`,
    `boundaryStressResidual`, `boundaryTractionResidual`, `elastoPlasticLoadResidual`,
    `elastoPlasticInternalForce`.
  - Section 2, `\label{alg:adapt}` (lines 316–354): `elastoPlastic_incremental_iff_picardStep`,
    `elastoPlastic_incremental_iff_picardNext`, `elastoPlastic_incremental_eq_picardMap`,
    `elastoPlastic_picardIter_elastic_regime_const`, `elastoPlastic_picard_one_step_of_admissible`,
    `elastoPlastic_picardIter_tendsto`, `elastoPlastic_picardIter_convergesQLinearlyTo`,
    `elastoPlastic_norm_sub_le_of_residual_le`, `elastoPlastic_picardIter_error_bound_of_stopping`,
    `matrixInternalForce`, `matrixLoadResidual`.
  - Section 4.1 (line 574), Section 4.3 (lines 759–763), and Section 5 Table 5 (lines 837–856):
    `benchmarkShearPicardOp`, `benchmarkShearPlasticForce`,
    `exists_benchmark_returnMap_consistency_witness`,
    `exists_benchmark_picard_plastic_equilibrium_witness`.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_04970

open Filter Matrix NumericalAnalysis.NonlinearEquations Set PaperLib.Analysis.PDE
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

/-! ### 1. Global Constant-Stiffness Picard Iteration and Incremental Load-Stepping -/

section GlobalPicardIteration

/-- Continuum body-force residual $-\nabla \cdot \sigma(x)$. -/
def equilibriumResidual {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := -divMatrix σ x

theorem equilibriumResidual_def {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : equilibriumResidual σ x = -divMatrix σ x := rfl

/-- Continuum equilibrium residual vanishes iff the stress tensor is divergence-free. -/
theorem equilibriumResidual_eq_zero_iff {d : ℕ}
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    equilibriumResidual σ x = 0 ↔ divMatrix σ x = 0 := by rw [equilibriumResidual_def, neg_eq_zero]

/-- Equilibrium residual of a $C^2$ Hooke stress field equals $-\mathcal{N}_{\lambda,\mu}(u)$. -/
theorem equilibriumResidual_hookeStressField {d : ℕ} (lam μ : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) :
    equilibriumResidual (Elasticity.hookeStressField lam μ u) x = -navierCauchyOp lam μ u x := by
  rw [equilibriumResidual_def, divMatrix_hookeStressField_eq_navierCauchyOp lam μ hu]

/-- Cumulative partial load $\sum_{m < i} \delta\sigma_m$ applied up to load step $i$. -/
def cumulativeLoad {α : Type*} [AddCommMonoid α] (δσ : ℕ → α) (i : ℕ) : α :=
  ∑ m ∈ Finset.range i, δσ m

/-- Uniform partial load increment $\delta\sigma = \sigma_{\mathrm{load}} / N_{\mathrm{load}}$. -/
def uniformLoadStep {α : Type*} [AddCommGroup α] [Module ℝ α] (σLoad : α) (nLoad : ℕ) : α :=
  (1 / (nLoad : ℝ)) • σLoad

/-- Summing $N_{\mathrm{load}}$ uniform partial load steps recovers the prescribed total load. -/
theorem cumulativeLoad_uniformLoadStep {α : Type*} [AddCommGroup α] [Module ℝ α] (σLoad : α)
    {nLoad : ℕ} (hn : nLoad ≠ 0) :
    cumulativeLoad (fun _ ↦ uniformLoadStep σLoad nLoad) nLoad = σLoad := by
  rw [cumulativeLoad, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ nLoad,
    uniformLoadStep, smul_smul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn), one_smul]

/-- Incremental boundary stress residual $\sigma_{\mathrm{load}, i} - \sigma_i^j$. -/
def boundaryStressResidual (σLoad σj : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  σLoad - σj

/-- Incremental boundary traction residual $t_{\mathrm{load}, i} - \sigma_i^j n$. -/
def boundaryTractionResidual (tLoad : EuclideanSpace ℝ (Fin 2)) (σj : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := tLoad - σj.toEuclideanLin n

/-- Boundary traction residual vanishes iff $\sigma_i^j n = t_{\mathrm{load}}$. -/
theorem boundaryTractionResidual_eq_zero_iff (tLoad : EuclideanSpace ℝ (Fin 2))
    (σj : Matrix (Fin 2) (Fin 2) ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    boundaryTractionResidual tLoad σj n = 0 ↔ σj.toEuclideanLin n = tLoad := by
  rw [boundaryTractionResidual, sub_eq_zero, eq_comm]

/-- Global incremental out-of-balance load residual $f_{\mathrm{load}} - R_{\mathrm{nl}}(u)$. -/
def elastoPlasticLoadResidual {E : Type*} [Sub E] (R_nl : E → E) (f_load u : E) : E :=
  f_load - R_nl u

theorem elastoPlasticLoadResidual_def {E : Type*} [Sub E] (R_nl : E → E) (f_load u : E) :
    elastoPlasticLoadResidual R_nl f_load u = f_load - R_nl u := rfl

section ConstantStiffnessPicard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal nodal force vector $R_{\mathrm{nl}}(u) = K_{\mathrm{el}} u - f_{\mathrm{pl}}(u)$. -/
def elastoPlasticInternalForce (K_el : E →L[ℝ] E) (f_pl : E → E) (u : E) : E := K_el u - f_pl u

theorem elastoPlasticInternalForce_def (K_el : E →L[ℝ] E) (f_pl : E → E) (u : E) :
    elastoPlasticInternalForce K_el f_pl u = K_el u - f_pl u := rfl

/-- Global out-of-balance load residual equals the negated quasilinear Picard residual. -/
theorem elastoPlasticLoadResidual_eq_neg_quasilinearResidual (K_el : E →L[ℝ] E) (f_pl : E → E)
    (f_load u : E) : elastoPlasticLoadResidual (elastoPlasticInternalForce K_el f_pl) f_load u =
      -quasilinearResidual (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v) u := by
  rw [elastoPlasticLoadResidual_def, elastoPlasticInternalForce_def, quasilinearResidual_apply]
  abel

/-- **Incremental-vs-total Picard equivalence (step predicate)**. -/
theorem elastoPlastic_incremental_iff_picardStep (K_el : E →L[ℝ] E) (f_pl : E → E)
    (f_load u δu : E) :
    K_el δu = elastoPlasticLoadResidual (elastoPlasticInternalForce K_el f_pl) f_load u ↔
      IsPicardStep (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v) u δu := by
  rw [isPicardStep_iff, elastoPlasticLoadResidual_eq_neg_quasilinearResidual]

/-- **Incremental-vs-total Picard equivalence (next-iterate predicate)**. -/
theorem elastoPlastic_incremental_iff_picardNext (K_el : E →L[ℝ] E) (f_pl : E → E)
    (f_load u δu : E) :
    K_el δu = elastoPlasticLoadResidual (elastoPlasticInternalForce K_el f_pl) f_load u ↔
      IsPicardNext (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v) u (u + δu) := by
  rw [elastoPlastic_incremental_iff_picardStep, isPicardNext_add_iff_isPicardStep]

/-- Incremental elastic correction
$u + K_{\mathrm{el}}^{-1}(f_{\mathrm{load}} - R_{\mathrm{nl}}(u))$ equals `picardMap`. -/
theorem elastoPlastic_incremental_eq_picardMap (K_el : E ≃L[ℝ] E) (f_pl : E → E) (f_load u : E) :
    u + K_el.symm (elastoPlasticLoadResidual (elastoPlasticInternalForce K_el f_pl) f_load u) =
      picardMap (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v) u := by
  rw [elastoPlasticLoadResidual_def, elastoPlasticInternalForce_def, picardMap_apply]
  change u + K_el.symm (f_load - (K_el u - f_pl u)) = K_el.symm (f_load + f_pl u)
  rw [show f_load - (K_el u - f_pl u) = (f_load + f_pl u) - K_el u by abel, map_sub,
    K_el.symm_apply_apply]; abel

/-- **One-step termination in the purely elastic regime** ($f_{\mathrm{pl}} \equiv 0$). -/
theorem elastoPlastic_picardIter_elastic_regime_const (K_el : E ≃L[ℝ] E) (f_load u₀ : E) :
    (∀ k : ℕ, 0 < k → picardIter (fun _ ↦ K_el) (fun _ ↦ f_load) u₀ k = K_el.symm f_load) ∧
    elastoPlasticLoadResidual (elastoPlasticInternalForce (K_el : E →L[ℝ] E) (fun _ ↦ 0))
      f_load (picardIter (fun _ ↦ K_el) (fun _ ↦ f_load) u₀ 1) = 0 := by
  refine ⟨fun k hk ↦ picardIter_const_of_pos K_el f_load u₀ hk, ?_⟩
  rw [picardIter_const_of_pos K_el f_load u₀ Nat.one_pos, elastoPlasticLoadResidual_def,
    elastoPlasticInternalForce_def]; simp

/-- **One-step termination for an elastically admissible trial state**. -/
theorem elastoPlastic_picard_one_step_of_admissible (K_el : E ≃L[ℝ] E) (f_pl : E → E)
    (f_load u₀ : E) (hu₀ : f_pl u₀ = 0) (hu₁ : f_pl (K_el.symm f_load) = 0) :
    let iter := picardIter (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v) u₀
    (∀ k : ℕ, 0 < k → iter k = K_el.symm f_load) ∧
    elastoPlasticLoadResidual (elastoPlasticInternalForce (K_el : E →L[ℝ] E) f_pl) f_load
      (iter 1) = 0 ∧ ∀ ε_tol : ℝ, 0 < ε_tol → ‖elastoPlasticLoadResidual
        (elastoPlasticInternalForce (K_el : E →L[ℝ] E) f_pl) f_load (iter 1)‖ < ε_tol := by
  intro iter
  have h1 : iter 1 = K_el.symm f_load := by
    simp [iter, picardIter_succ, picardIter_zero, picardMap_apply, hu₀]
  have hres : elastoPlasticLoadResidual (elastoPlasticInternalForce (K_el : E →L[ℝ] E) f_pl)
      f_load (iter 1) = 0 := by
    rw [h1, elastoPlasticLoadResidual_def, elastoPlasticInternalForce_def, hu₁, sub_zero]; simp
  refine ⟨fun k hk ↦ ?_, hres, fun ε hε ↦ by simpa [hres] using hε⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction m with
  | zero => exact h1
  | succ m ih =>
    have ih' := ih Nat.succ_pos'; dsimp only [iter] at ih' ⊢
    rw [Nat.succ_eq_add_one, picardIter_succ, picardMap_apply, ih', hu₁, add_zero]

private lemma quasilinearResidual_eq_zero_of_internalForce {K_el : E →L[ℝ] E} {f_pl : E → E}
    {f_load uStar : E} (heq : elastoPlasticInternalForce K_el f_pl uStar = f_load) :
    quasilinearResidual (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v) uStar = 0 := by
  rw [quasilinearResidual_apply]; rw [elastoPlasticInternalForce_def] at heq
  rw [eq_add_of_sub_eq heq, sub_self]

/-- **Topological convergence of constant-stiffness Picard iteration**. -/
theorem elastoPlastic_picardIter_tendsto {K_el : E ≃L[ℝ] E} {f_pl : E → E} {f_load : E}
    {s : Set E} {K : ℝ≥0} (hs : MapsTo (picardMap (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v)) s s)
    (hlip : LipschitzOnWith K (picardMap (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v)) s)
    (hK : (K : ℝ) < 1) {uStar : E} (huStar : uStar ∈ s)
    (heq : elastoPlasticInternalForce (K_el : E →L[ℝ] E) f_pl uStar = f_load) {u₀ : E}
    (hu₀ : u₀ ∈ s) :
    Tendsto (picardIter (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v) u₀) atTop (𝓝 uStar) :=
  tendsto_picardIter_of_lipschitzOnWith hs hlip hK huStar
    (quasilinearResidual_eq_zero_of_internalForce heq) hu₀

/-- **Q-linear convergence of constant-stiffness Picard iteration**. -/
theorem elastoPlastic_picardIter_convergesQLinearlyTo {K_el : E ≃L[ℝ] E} {f_pl : E → E}
    {f_load : E} {s : Set E} {K : ℝ≥0}
    (hs : MapsTo (picardMap (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v)) s s)
    (hlip : LipschitzOnWith K (picardMap (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v)) s)
    (hK0 : 0 < (K : ℝ)) (hK1 : (K : ℝ) < 1) {uStar : E} (huStar : uStar ∈ s)
    (heq : elastoPlasticInternalForce (K_el : E →L[ℝ] E) f_pl uStar = f_load) {u₀ : E}
    (hu₀ : u₀ ∈ s) : Optimization.ConvergesQLinearlyTo
      (picardIter (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v) u₀) uStar (K : ℝ) :=
  convergesQLinearlyTo_picardIter hs hlip hK0 hK1 huStar
    (quasilinearResidual_eq_zero_of_internalForce heq) hu₀

/-- **A posteriori displacement error bound from residual stopping criterion**. -/
theorem elastoPlastic_norm_sub_le_of_residual_le {K_el : E ≃L[ℝ] E} {f_pl : E → E}
    {f_load : E} {s : Set E} {K : ℝ≥0}
    (hlip : LipschitzOnWith K (picardMap (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v)) s)
    (hK : (K : ℝ) < 1) {uStar : E} (huStar : uStar ∈ s)
    (heq : elastoPlasticInternalForce (K_el : E →L[ℝ] E) f_pl uStar = f_load) {u : E} (hu : u ∈ s)
    {ε_tol : ℝ} (hres : ‖elastoPlasticInternalForce (K_el : E →L[ℝ] E) f_pl u - f_load‖ ≤ ε_tol) :
    ‖u - uStar‖ ≤ (‖((K_el.symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖ / (1 - (K : ℝ))) * ε_tol := by
  let G := picardMap (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v)
  have hfix : G uStar = uStar := picardMap_eq_self_iff_quasilinearResidual_eq_zero.mpr
    (quasilinearResidual_eq_zero_of_internalForce heq)
  have hGu_sub : G u - u = K_el.symm (f_load - elastoPlasticInternalForce K_el f_pl u) := by
    dsimp only [G]; rw [picardMap_apply, elastoPlasticInternalForce_def]
    change K_el.symm (f_load + f_pl u) - u = K_el.symm (f_load - (K_el u - f_pl u))
    rw [show f_load - (K_el u - f_pl u) = (f_load + f_pl u) - K_el u by abel, map_sub,
      K_el.symm_apply_apply]
  have hstep_norm : ‖G u - u‖ ≤ ‖((K_el.symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖ * ε_tol := by
    rw [hGu_sub]; have hres' := (norm_sub_rev _ _).trans_le hres
    calc ‖((K_el.symm : E ≃L[ℝ] E) : E →L[ℝ] E) (f_load - elastoPlasticInternalForce K_el f_pl u)‖
        ≤ ‖((K_el.symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖ *
            ‖f_load - elastoPlasticInternalForce K_el f_pl u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hres' (norm_nonneg _)
  have htri : ‖u - uStar‖ ≤ ‖G u - u‖ + ‖G u - uStar‖ :=
    calc ‖u - uStar‖ = ‖(u - G u) + (G u - uStar)‖ := by abel_nf
      _ ≤ ‖u - G u‖ + ‖G u - uStar‖ := norm_add_le _ _
      _ = ‖G u - u‖ + ‖G u - uStar‖ := by rw [norm_sub_rev]
  have hlip_u : ‖G u - uStar‖ ≤ (K : ℝ) * ‖u - uStar‖ := by
    rw [show G u - uStar = G u - G uStar by rw [hfix]]; exact hlip.norm_sub_le hu huStar
  rw [mul_comm, ← mul_div_assoc]; exact (le_div_iff₀ (sub_pos.mpr hK)).mpr (by linarith)

/-- Stopping-criterion displacement error bound directly along `picardIter`. -/
theorem elastoPlastic_picardIter_error_bound_of_stopping {K_el : E ≃L[ℝ] E} {f_pl : E → E}
    {f_load : E} {s : Set E} {K : ℝ≥0}
    (hs : MapsTo (picardMap (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v)) s s)
    (hlip : LipschitzOnWith K (picardMap (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v)) s)
    (hK : (K : ℝ) < 1) {uStar : E} (huStar : uStar ∈ s)
    (heq : elastoPlasticInternalForce (K_el : E →L[ℝ] E) f_pl uStar = f_load)
    {u₀ : E} (hu₀ : u₀ ∈ s) (j : ℕ) {ε_tol : ℝ}
    (hstop : ‖elastoPlasticInternalForce (K_el : E →L[ℝ] E) f_pl
      (picardIter (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v) u₀ j) - f_load‖ < ε_tol) :
    ‖picardIter (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v) u₀ j - uStar‖ ≤
      (‖((K_el.symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖ / (1 - (K : ℝ))) * ε_tol :=
  elastoPlastic_norm_sub_le_of_residual_le hlip hK huStar heq
    (picardIter_mem_of_mapsTo hs hu₀ j) hstop.le

end ConstantStiffnessPicard

section MatrixPicardBridge

/-- Finite-dimensional matrix internal nodal force $K_{\mathrm{el}} u - f_{\mathrm{pl}}(u)$. -/
def matrixInternalForce {I : Type*} [Fintype I] (K_el : Matrix I I ℝ)
    (f_pl : (I → ℝ) → (I → ℝ)) (u : I → ℝ) : I → ℝ := K_el *ᵥ u - f_pl u

/-- Finite-dimensional matrix incremental load residual $f_{\mathrm{load}} - R_{\mathrm{nl}}(u)$. -/
def matrixLoadResidual {I : Type*} (R_nl : (I → ℝ) → (I → ℝ)) (f_load u : I → ℝ) : I → ℝ :=
  f_load - R_nl u

/-- Matrix load residual equals the negated finite-dimensional quasilinear residual. -/
theorem matrixLoadResidual_eq_neg_matrixQuasilinearResidual {I : Type*} [Fintype I]
    (K_el : Matrix I I ℝ) (f_pl : (I → ℝ) → (I → ℝ)) (f_load u : I → ℝ) :
    matrixLoadResidual (matrixInternalForce K_el f_pl) f_load u =
      -matrixQuasilinearResidual (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v) u := by
  rw [matrixLoadResidual, matrixInternalForce, matrixQuasilinearResidual_apply]; abel

/-- Matrix incremental Picard step equivalence for
$K_{\mathrm{el}} \delta u = f_{\mathrm{load}} - R_{\mathrm{nl}}(u)$. -/
theorem elastoPlastic_matrix_incremental_iff_picardStep {I : Type*} [Fintype I]
    (K_el : Matrix I I ℝ) (f_pl : (I → ℝ) → (I → ℝ)) (f_load u δu : I → ℝ) :
    K_el *ᵥ δu = matrixLoadResidual (matrixInternalForce K_el f_pl) f_load u ↔
      IsMatrixPicardStep (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v) u δu := by
  rw [isMatrixPicardStep_iff, matrixLoadResidual_eq_neg_matrixQuasilinearResidual]

/-- Matrix incremental versus total-update Picard equivalence. -/
theorem elastoPlastic_matrix_incremental_iff_picardNext {I : Type*} [Fintype I]
    (K_el : Matrix I I ℝ) (f_pl : (I → ℝ) → (I → ℝ)) (f_load u δu : I → ℝ) :
    K_el *ᵥ δu = matrixLoadResidual (matrixInternalForce K_el f_pl) f_load u ↔
      IsMatrixPicardNext (fun _ ↦ K_el) (fun v ↦ f_load + f_pl v) u (u + δu) := by
  rw [elastoPlastic_matrix_incremental_iff_picardStep,
    isMatrixPicardNext_add_iff_isMatrixPicardStep]

end MatrixPicardBridge

end GlobalPicardIteration

/-! ### 2. Joint Non-Vacuity Witnesses on Benchmark Steel Parameters -/

section BenchmarkWitnesses

/-- Constant-stiffness elastic operator $K_{\mathrm{el}} = 2\mu\,\mathrm{id}$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def benchmarkShearPicardOp : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ (2 * benchmarkShearModulus) * v i)
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm]
      invFun := fun v ↦ WithLp.toLp 2 (fun i ↦ (2 * benchmarkShearModulus)⁻¹ * v i)
      left_inv := fun _ ↦ by ext i; change (2 * benchmarkShearModulus)⁻¹ *
        ((2 * benchmarkShearModulus) * _) = _; field_simp [benchmarkShearModulus_pos.ne']
      right_inv := fun _ ↦ by ext i; change (2 * benchmarkShearModulus) *
        ((2 * benchmarkShearModulus)⁻¹ * _) = _; field_simp [benchmarkShearModulus_pos.ne'] }

@[simp, grind =] lemma benchmarkShearPicardOp_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    benchmarkShearPicardOp v i = (2 * benchmarkShearModulus) * v i := rfl

@[simp, grind =] lemma benchmarkShearPicardOp_symm_apply
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    benchmarkShearPicardOp.symm v i = (2 * benchmarkShearModulus)⁻¹ * v i := rfl

/-- Plastic relaxation force on `EuclideanSpace ℝ (Fin 2)` governed by $3\mu / (3\mu + H)$. -/
def benchmarkShearPlasticForce (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let α :=
    (3 * benchmarkShearModulus) / (3 * benchmarkShearModulus + benchmarkLinearHardeningSlope)
  WithLp.toLp 2
    ![α * max 0 (2 * benchmarkShearModulus * u 0 - benchmarkYieldStress / Real.sqrt 3), 0]

private lemma abs_max_zero_sub_max_zero (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma strictComp_of_pos_zero {Δγ Φ : ℝ} (hΔ : 0 < Δγ) (hΦ : Φ = 0) :
    Elasticity.IsStrictPlasticComplementarity Δγ Φ :=
  (Elasticity.isStrictPlasticComplementarity_iff _ _).mpr ⟨hΔ.le, by rw [hΦ, mul_zero],
    ⟨fun _ ↦ hΦ, fun _ ↦ hΔ⟩, ⟨fun h ↦ absurd h hΔ.ne', fun h ↦ absurd h (by rw [hΦ]; simp)⟩⟩

/-- **Joint local return-mapping witness on the steel benchmark parameters**. -/
theorem exists_benchmark_returnMap_consistency_witness :
    ∃ (ε σTrial : Matrix (Fin 3) (Fin 3) ℝ) (ΔγLin ΔγSyn : ℝ),
      ε.IsSymm ∧ σTrial = Elasticity.hookeStress benchmarkLameFirst benchmarkShearModulus ε ∧
      IsPlasticYielding σTrial benchmarkYieldStress ∧
      ΔγLin = returnMapNewtonIter (vonMisesStress σTrial) benchmarkShearModulus 0
        benchmarkLinearHardening (fun _ ↦ benchmarkLinearHardeningSlope) 1 ∧
      returnMapResidual (vonMisesStress σTrial) benchmarkShearModulus 0
        benchmarkLinearHardening ΔγLin = 0 ∧
      Elasticity.hookeStress benchmarkLameFirst benchmarkShearModulus
          (updatedElasticStrain benchmarkShearModulus ΔγLin ε σTrial) =
        updatedStress benchmarkShearModulus ΔγLin σTrial ∧
      updatedElasticStrain benchmarkShearModulus ΔγLin ε σTrial +
          updatedPlasticStrain ΔγLin 0 σTrial = ε + 0 ∧
      (updatedPlasticStrain ΔγLin 0 σTrial - 0).trace = 0 ∧
      Real.sqrt (2 / 3 : ℝ) * ‖updatedPlasticStrain ΔγLin 0 σTrial - 0‖ = ΔγLin ∧
      Elasticity.IsStrictPlasticComplementarity ΔγLin (vonMisesYield
        (updatedStress benchmarkShearModulus ΔγLin σTrial) (benchmarkLinearHardening (0 + ΔγLin))) ∧
      0 < ΔγSyn ∧ ΔγSyn < 1 / 100 ∧ returnMapResidual (vonMisesStress σTrial)
        benchmarkShearModulus 0 syntheticHardening ΔγSyn = 0 ∧
      Elasticity.IsStrictPlasticComplementarity ΔγSyn (vonMisesYield
        (updatedStress benchmarkShearModulus ΔγSyn σTrial) (syntheticHardening (0 + ΔγSyn))) := by
  let ε2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 500, -(1 / 500)]
  let ε := planeStrainEmbed ε2
  let σTrial := Elasticity.hookeStress benchmarkLameFirst benchmarkShearModulus ε
  have hε : ε.IsSymm := isSymm_planeStrainEmbed (Matrix.isSymm_diagonal _)
  have hvms_sq : vonMisesStress σTrial ^ 2 = 12 * (benchmarkShearModulus * (1 / 500)) ^ 2 := by
    have hσ_eq : σTrial = planeStrainStress3D benchmarkLameFirst benchmarkShearModulus ε2 := rfl
    rw [vonMisesStress_def, Real.sq_sqrt (by positivity),
      show σTrial 0 0 = 2 * benchmarkShearModulus * (1 / 500) by
        rw [hσ_eq, planeStrainStress3D_00]; simp [ε2, Matrix.diagonal]; ring,
      show σTrial 1 1 = -(2 * benchmarkShearModulus * (1 / 500)) by
        rw [hσ_eq, planeStrainStress3D_11]; simp [ε2, Matrix.diagonal]; ring,
      show σTrial 2 2 = 0 by
        rw [hσ_eq, planeStrainStress3D_22, Matrix.trace, Fin.sum_univ_two]
        simp [ε2, Matrix.diagonal],
      show σTrial 0 1 = 0 by rw [hσ_eq, planeStrainStress3D_01]; simp [ε2, Matrix.diagonal],
      show σTrial 0 2 = 0 from planeStrainStress3D_02 _ _ _,
      show σTrial 1 2 = 0 from planeStrainStress3D_12 _ _ _]; ring
  have hσy0 : benchmarkYieldStress = 24 / 100 := rfl
  have hvms_gt : benchmarkYieldStress < vonMisesStress σTrial := by
    rw [hσy0, ← sq_lt_sq₀ (by norm_num) (vonMisesStress_nonneg _), hvms_sq,
      benchmarkShearModulus_eq]; norm_num
  have hvms_lt : vonMisesStress σTrial < 8 / 13 := by
    rw [← sq_lt_sq₀ (vonMisesStress_nonneg _) (by norm_num), hvms_sq, benchmarkShearModulus_eq]
    norm_num
  have hμ := benchmarkShearModulus_pos; have hH := benchmarkLinearHardeningSlope_pos
  let ΔγLin := returnMapNewtonIter (vonMisesStress σTrial) benchmarkShearModulus 0
    benchmarkLinearHardening (fun _ ↦ benchmarkLinearHardeningSlope) 1
  have hLin_res := returnMapResidual_newtonIter_linearHardening_one (vonMisesStress σTrial)
    (μ := benchmarkShearModulus) (εpBar := 0) (σy0 := benchmarkYieldStress) (by linarith)
  have hLin_pos : 0 < ΔγLin := by
    rw [show ΔγLin = (vonMisesStress σTrial - (benchmarkYieldStress +
      benchmarkLinearHardeningSlope * 0)) / (3 * benchmarkShearModulus +
        benchmarkLinearHardeningSlope) from returnMapNewtonIter_linearHardening_one _ _ _ _ _]
    exact div_pos (by linarith) (by linarith)
  let ΔγSyn := returnMapRoot (vonMisesStress σTrial) benchmarkShearModulus 0 syntheticHardening
  have hSyn0 : syntheticHardening 0 = benchmarkYieldStress := by
    have hk := syntheticHardening_knot 0
    rwa [show ((0 : Fin 11) : ℝ) / 1000 = 0 by norm_num,
      show syntheticHardeningValues 0 = benchmarkYieldStress by
        rw [syntheticHardeningValues_def]; simp [hσy0]; norm_num] at hk
  have hSyn_res := returnMapResidual_returnMapRoot hμ le_rfl syntheticHardening (by rwa [hSyn0])
  have hSyn_bounds := returnMapRoot_pos_and_le hμ le_rfl syntheticHardening (by rwa [hSyn0])
    (returnMapRoot_nonneg syntheticHardening) hSyn_res
  have hSyn_lt : ΔγSyn < 1 / 100 := lt_of_le_of_lt hSyn_bounds.2 <| by
    rw [hSyn0, hσy0, benchmarkShearModulus_eq, div_lt_iff₀ (by norm_num)]; linarith
  exact ⟨ε, σTrial, ΔγLin, ΔγSyn, hε, rfl,
    (isPlasticYielding_iff_lt_vonMisesStress _ _).mpr hvms_gt, rfl, hLin_res,
    hookeStress_updatedElasticStrain_eq _ hμ.ne' ε,
    updatedElasticStrain_add_updatedPlasticStrain _ hμ.ne' ε 0,
    trace_updatedPlasticStrain_sub _ 0 σTrial,
    sqrt_two_div_three_mul_norm_updatedPlasticStrain_sub hLin_pos.le 0
      (Elasticity.isSymm_hookeStress hε) (lt_trans benchmarkYieldStress_pos hvms_gt),
    strictComp_of_pos_zero hLin_pos (vonMisesYield_updatedStress_eq_zero hμ.le hLin_pos.le
      (instIsIsotropicHardeningCurveBenchmarkLinear.pos_of_nonneg (by linarith)) hLin_res),
    hSyn_bounds.1, hSyn_lt, hSyn_res, strictComp_of_pos_zero hSyn_bounds.1
      (vonMisesYield_updatedStress_eq_zero hμ.le hSyn_bounds.1.le
        (instIsIsotropicHardeningCurveSynthetic.pos_of_nonneg (by linarith [hSyn_bounds.1]))
        hSyn_res)⟩

/-- **Joint global constant-stiffness Picard equilibrium witness on the steel benchmark** with
contraction factor $K = 3\mu / (3\mu + H) = 315000 / 315013 < 1$. -/
theorem exists_benchmark_picard_plastic_equilibrium_witness :
    ∃ (f_load uStar : EuclideanSpace ℝ (Fin 2)), benchmarkShearPlasticForce uStar ≠ 0 ∧
      elastoPlasticInternalForce (benchmarkShearPicardOp : _ →L[ℝ] _)
        benchmarkShearPlasticForce uStar = f_load ∧
      Optimization.ConvergesQLinearlyTo (picardIter (fun _ ↦ benchmarkShearPicardOp)
          (fun v ↦ f_load + benchmarkShearPlasticForce v) 0) uStar (315000 / 315013) ∧
      ∀ j : ℕ, ∀ ε_tol : ℝ, ‖elastoPlasticInternalForce (benchmarkShearPicardOp : _ →L[ℝ] _)
          benchmarkShearPlasticForce (picardIter (fun _ ↦ benchmarkShearPicardOp)
            (fun v ↦ f_load + benchmarkShearPlasticForce v) 0 j) - f_load‖ < ε_tol →
        ‖picardIter (fun _ ↦ benchmarkShearPicardOp)
            (fun v ↦ f_load + benchmarkShearPlasticForce v) 0 j - uStar‖ ≤
          (‖(benchmarkShearPicardOp.symm :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ /
            (1 - (315000 / 315013 : ℝ))) * ε_tol := by
  let α :=
    (3 * benchmarkShearModulus) / (3 * benchmarkShearModulus + benchmarkLinearHardeningSlope)
  have hα_val : α = 315000 / 315013 := by
    dsimp only [α]; rw [benchmarkShearModulus_eq, benchmarkLinearHardeningSlope_def]; norm_num
  let σbar := benchmarkYieldStress / Real.sqrt 3
  have hσbar_pos : 0 < σbar := div_pos benchmarkYieldStress_pos (Real.sqrt_pos.mpr (by norm_num))
  let f_load : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * σbar, 0]
  let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 * benchmarkShearModulus /
    benchmarkLinearHardeningSlope + 2) * σbar / (2 * benchmarkShearModulus), 0]
  have hμ2_pos : 0 < 2 * benchmarkShearModulus := mul_pos two_pos benchmarkShearModulus_pos
  have huStar_excess : 2 * benchmarkShearModulus * uStar 0 - σbar =
      (3 * benchmarkShearModulus / benchmarkLinearHardeningSlope + 1) * σbar := by
    change 2 * benchmarkShearModulus * ((3 * benchmarkShearModulus /
      benchmarkLinearHardeningSlope + 2) * σbar / (2 * benchmarkShearModulus)) - σbar = _
    rw [mul_div_cancel₀ _ hμ2_pos.ne']; ring
  have hexcess_pos : 0 < 2 * benchmarkShearModulus * uStar 0 - σbar := by
    rw [huStar_excess]; exact mul_pos (by positivity [benchmarkShearModulus_pos,
      benchmarkLinearHardeningSlope_pos]) hσbar_pos
  have hfpl_ne : benchmarkShearPlasticForce uStar ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    change α * max 0 (2 * benchmarkShearModulus * uStar 0 - σbar) = 0 at h00
    rw [max_eq_right hexcess_pos.le, hα_val] at h00; linarith
  have heq_root : elastoPlasticInternalForce (benchmarkShearPicardOp : _ →L[ℝ] _)
      benchmarkShearPlasticForce uStar = f_load := by
    ext i; fin_cases i
    · change (2 * benchmarkShearModulus) * uStar 0 -
        α * max 0 (2 * benchmarkShearModulus * uStar 0 - σbar) = 2 * σbar
      rw [max_eq_right hexcess_pos.le, huStar_excess]
      have halg : α * (3 * benchmarkShearModulus / benchmarkLinearHardeningSlope + 1) =
          3 * benchmarkShearModulus / benchmarkLinearHardeningSlope := by
        dsimp only [α]; have hden : 3 * benchmarkShearModulus + benchmarkLinearHardeningSlope ≠ 0 :=
          by linarith [benchmarkShearModulus_pos, benchmarkLinearHardeningSlope_pos]
        field_simp [benchmarkLinearHardeningSlope_pos.ne', hden]
      change 2 * benchmarkShearModulus * ((3 * benchmarkShearModulus /
          benchmarkLinearHardeningSlope + 2) * σbar / (2 * benchmarkShearModulus)) -
        α * ((3 * benchmarkShearModulus / benchmarkLinearHardeningSlope + 1) * σbar) = 2 * σbar
      rw [mul_div_cancel₀ _ hμ2_pos.ne', ← mul_assoc, halg]; ring
    · change (2 * benchmarkShearModulus) * (0 : ℝ) - 0 = 0; ring
  let G :=
    picardMap (fun _ ↦ benchmarkShearPicardOp) (fun v ↦ f_load + benchmarkShearPlasticForce v)
  have hlip : LipschitzOnWith (315000 / 315013 : ℝ≥0) G Set.univ := by
    refine LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ ?_
    rw [show (((315000 / 315013 : ℝ≥0) : ℝ)) = 315000 / 315013 by norm_num, dist_eq_norm,
      dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hcoord0 : (G u - G v) 0 = α * (max 0 (2 * benchmarkShearModulus * u 0 - σbar) -
        max 0 (2 * benchmarkShearModulus * v 0 - σbar)) / (2 * benchmarkShearModulus) := by
      dsimp only [G, α, σbar]
      simp [picardMap_apply, benchmarkShearPlasticForce, f_load, div_eq_inv_mul]; ring
    have hcoord1 : (G u - G v) 1 = 0 := by
      dsimp only [G]; simp [picardMap_apply, benchmarkShearPlasticForce, f_load]
    have hmax_lip : |max 0 (2 * benchmarkShearModulus * u 0 - σbar) -
        max 0 (2 * benchmarkShearModulus * v 0 - σbar)| ≤
        2 * benchmarkShearModulus * |u 0 - v 0| := (abs_max_zero_sub_max_zero _ _).trans <| by
      rw [show (2 * benchmarkShearModulus * u 0 - σbar) - (2 * benchmarkShearModulus * v 0 - σbar)
          = (2 * benchmarkShearModulus) * (u 0 - v 0) by ring, abs_mul, abs_of_pos hμ2_pos]
    have h0_bound : |(G u - G v) 0| ≤ (315000 / 315013 : ℝ) * |u 0 - v 0| := by
      rw [hcoord0, abs_div, abs_mul, hα_val, abs_of_pos (by norm_num), abs_of_pos hμ2_pos,
        div_le_iff₀ hμ2_pos]
      linarith [mul_le_mul_of_nonneg_left hmax_lip (by norm_num : (0 : ℝ) ≤ 315000 / 315013)]
    have h0_sq := (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (by norm_num) (abs_nonneg (u 0 - v 0)))).mpr h0_bound
    simp only [sq_abs, mul_pow] at h0_sq
    rw [← show (u - v) 0 = u 0 - v 0 from rfl] at h0_sq
    rw [hcoord1]; nlinarith [sq_nonneg ((u - v) 1)]
  exact ⟨f_load, uStar, hfpl_ne, heq_root,
    elastoPlastic_picardIter_convergesQLinearlyTo (mapsTo_univ _ _) hlip (by norm_num) (by norm_num)
      (mem_univ uStar) heq_root (mem_univ 0),
    fun j _ hj ↦ elastoPlastic_picardIter_error_bound_of_stopping (mapsTo_univ _ _) hlip
      (by norm_num) (mem_univ uStar) heq_root (mem_univ 0) j hj⟩

end BenchmarkWitnesses

end Papers.arxiv_2405_04970

end
