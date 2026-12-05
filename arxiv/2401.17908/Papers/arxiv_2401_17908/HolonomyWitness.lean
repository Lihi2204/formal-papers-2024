module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, "Duality of quantum
   geometries", arXiv:2401.17908 (v1), https://arxiv.org/abs/2401.17908. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17908.HolonomyAndCurvature
public import Papers.arxiv_2401_17908.QuantumExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Non-Degenerate Intended-Domain Witness and Infinitesimal Holonomy Counterexample

This module constructs a genuine non-degenerate two-parameter quantum manifold on
`GnsHilbert 2 = ℂ² ⊗ ℂ²` with the non-commutative von Neumann algebra `leftMatrixVonNeumann 2`,
cyclic and separating wave vector `Ω` for non-uniform weights `(1/3, 2/3)`, nontrivial modular
metric operator `T = ρ^(1/4) ⊗ ρ^(-1/4) ≠ 1` fixing `Ω` and satisfying one-parameter modular
invariance, and a two-parameter unitary magnetic-phase connection with nonzero holonomy
`H_{01} ≠ 0` and nonzero curvature on `σ_x ⊗ I`. It provides both a joint satisfiability witness
for the paper's main theorems and a compiling counterexample demonstrating that omitting the
factor `-(i / ℏ)` in the second-order open-rectangle and closed-loop holonomy expansions fails
for Jan Naudts, *Duality of quantum geometries* (`arXiv:2401.17908v1`). All results are proved
under standard Lean axioms.

## Main declarations

- `nonUnifWeights`, `modularMetricOp`, `modularMetricOp_one_ne_one`,
  `isStrictlyPositive_modularMetricOp`, `rpow_modularMetricOp_one`,
  `modularMetricOp_modular_mem`, `magManifold`.
- `magPhase`, `magUnitary`, `magGen`, `magConnection`, `isUnitaryConnection_magConnection`,
  `vectorPotential_magConnection_zero`, `vectorPotential_magConnection_one`,
  `hasLinearVectorPotential_magConnection`, `composedTransportDiff_magConnection`,
  `holonomyOp_magConnection`, `holonomyOp_magConnection_ne_zero`,
  `curvatureOp_magConnection_ne_zero`.
- `intended_domain_joint_witness`, `erratum_prop10_1_missing_factor`.

## Source correspondence

- Joint non-vacuity witness for `sect:tanop`, `sect:qc:dualdef`, `sect:dualcon`,
  `prop:existalpha`, `sect:vecpot`, `sect:forcefield`, `sect:infhol`, `field:curv:prop`,
  `dualop:prop:rel`, and `inf:prop:duallyflat` in
  `alpha_arxiv_v3.tex` (`arXiv:2401.17908v1`).
- Counterexample to the missing `-(i / ℏ)` factor in `infhol:prop:exp` (`qg:H:exp`) and
  `infholclosloop`: `erratum_prop10_1_missing_factor`.

## Formalization Notes

See `README.md#formalization-notes` for full documentation of the `infhol:prop:exp`
(`qg:H:exp`) and `infholclosloop` factor discrepancy and repair.
-/

public section

open Asymptotics Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2401_17908

/-! ### 1. Non-Uniform Weights and Nontrivial Modular Metric Operator on `GnsHilbert 2` -/

section ModularMetric

private noncomputable abbrev stdBasis2 :
    OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
  EuclideanSpace.basisFun (Fin 2) ℂ

/-- Strictly positive non-uniform probability weights `(1/3, 2/3)` on `Fin 2`. -/
noncomputable def nonUnifWeights : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]

private lemma nonUnifWeights_pos (i : Fin 2) : 0 < nonUnifWeights i := by
  fin_cases i <;> simp [nonUnifWeights]

private lemma nonUnifWeights_nonneg (i : Fin 2) : 0 ≤ nonUnifWeights i :=
  (nonUnifWeights_pos i).le

private lemma nonUnifWeights_sum : ∑ i : Fin 2, nonUnifWeights i = 1 := by
  rw [Fin.sum_univ_two]; norm_num [nonUnifWeights]

private lemma rpow_apply_of_eigenvec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsStrictlyPositive T) {c : ℝ} (hc : 0 < c)
    {v : H} (hv : T v = (c : ℂ) • v) (r : ℝ) :
    CFC.rpow T r v = ((c ^ r : ℝ) : ℂ) • v := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hT.nonneg]
  let f : ℝ → ℝ := fun x ↦ x ^ r
  let g : ℝ → ℝ := dslope f c
  have hspec : spectrum ℝ T ⊆ Set.Ioi 0 :=
    (CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mp hT).2
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)
  have hf_diff : DifferentiableAt ℝ f c :=
    (Real.hasDerivAt_rpow_const (Or.inl hc.ne')).differentiableAt
  have hg_cont : ContinuousOn g (spectrum ℝ T) :=
    ((continuousOn_dslope (Ioi_mem_nhds hc)).mpr ⟨hf_cont, hf_diff⟩).mono hspec
  have hfg : f = fun x ↦ g x * (x - c) + c ^ r := by
    funext x
    have hslope := sub_smul_dslope f c x
    simp only [smul_eq_mul, f] at hslope
    linarith
  have hTsa : IsSelfAdjoint T := hT.isSelfAdjoint
  have hcfc : cfc f T = cfc g T * (T - algebraMap ℝ (H →L[ℂ] H) c) +
      algebraMap ℝ (H →L[ℂ] H) (c ^ r) := by
    nth_rw 1 [hfg]
    rw [cfc_add .., cfc_mul .., cfc_sub .., cfc_id' .., cfc_const .., cfc_const ..]
  have halg : ∀ a : ℝ, (algebraMap ℝ (H →L[ℂ] H) a) v = (a : ℂ) • v := fun a ↦ by
    rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, Complex.coe_smul]
  rw [hcfc, add_apply, mul_apply_eq_comp, sub_apply, halg c, halg (c ^ r), hv, sub_self,
    map_zero, zero_add]

/-- One-parameter Tomita–Takesaki modular operator `T^r = ρ^(r/4) ⊗ ρ^(-r/4)` on `GnsHilbert 2`
for `nonUnifWeights`. -/
noncomputable def modularMetricOp (r : ℝ) : GnsHilbert 2 →L[ℂ] GnsHilbert 2 :=
  HilbertTensor.mapL
    (spectralCLM stdBasis2 (fun i ↦ ((nonUnifWeights i ^ (r / 4) : ℝ) : ℂ)))
    (spectralCLM stdBasis2 (fun i ↦ ((nonUnifWeights i ^ (-(r / 4)) : ℝ) : ℂ)))

/-- Action of `modularMetricOp r` on standard basis pure tensors `e_i ⊗ e_j`. -/
theorem modularMetricOp_tmul (r : ℝ) (i j : Fin 2) :
    modularMetricOp r
        (HilbertTensor.tmul ℂ (EuclideanSpace.basisFun (Fin 2) ℂ i)
          (EuclideanSpace.basisFun (Fin 2) ℂ j)) =
      (((nonUnifWeights i ^ (r / 4) * nonUnifWeights j ^ (-(r / 4)) : ℝ) : ℂ)) •
        HilbertTensor.tmul ℂ (EuclideanSpace.basisFun (Fin 2) ℂ i)
          (EuclideanSpace.basisFun (Fin 2) ℂ j) := by
  rw [modularMetricOp, HilbertTensor.mapL_tmul, spectralCLM_apply_basis, spectralCLM_apply_basis,
    HilbertTensor.smul_tmul', HilbertTensor.tmul_smul, smul_smul, ← Complex.ofReal_mul, mul_comm]

/-- `modularMetricOp 0` is the identity operator. -/
@[simp]
theorem modularMetricOp_zero : modularMetricOp 0 = 1 :=
  gns_hom_ext_basis stdBasis2 fun i j ↦ by
    change modularMetricOp 0 (HilbertTensor.tmul ℂ (EuclideanSpace.basisFun (Fin 2) ℂ i)
      (EuclideanSpace.basisFun (Fin 2) ℂ j)) = _
    rw [modularMetricOp_tmul]; simp

/-- Multiplicative one-parameter group law for `modularMetricOp`. -/
theorem modularMetricOp_mul (r s : ℝ) :
    modularMetricOp r * modularMetricOp s = modularMetricOp (r + s) := by
  refine gns_hom_ext_basis stdBasis2 fun i j ↦ ?_
  rw [mul_apply_eq_comp, modularMetricOp_tmul, map_smul, modularMetricOp_tmul, smul_smul,
    modularMetricOp_tmul, ← Complex.ofReal_mul]
  congr 2
  have hi := nonUnifWeights_pos i
  have hj := nonUnifWeights_pos j
  calc nonUnifWeights i ^ (s / 4) * nonUnifWeights j ^ (-(s / 4)) *
        (nonUnifWeights i ^ (r / 4) * nonUnifWeights j ^ (-(r / 4)))
      = (nonUnifWeights i ^ (r / 4) * nonUnifWeights i ^ (s / 4)) *
          (nonUnifWeights j ^ (-(r / 4)) * nonUnifWeights j ^ (-(s / 4))) := by ring
    _ = nonUnifWeights i ^ ((r + s) / 4) * nonUnifWeights j ^ (-((r + s) / 4)) := by
          rw [← Real.rpow_add hi, ← Real.rpow_add hj, add_div, ← neg_add, ← add_div]

/-- Every `modularMetricOp r` is self-adjoint. -/
theorem adjoint_modularMetricOp (r : ℝ) : (modularMetricOp r).adjoint = modularMetricOp r := by
  rw [modularMetricOp, HilbertTensor.adjoint_mapL, adjoint_spectralCLM, adjoint_spectralCLM]
  congr 1 <;> congr 1 <;> funext i <;> simp

/-- Every `modularMetricOp r` is invertible with inverse `modularMetricOp (-r)`. -/
theorem isUnit_modularMetricOp (r : ℝ) : IsUnit (modularMetricOp r) :=
  ⟨⟨modularMetricOp r, modularMetricOp (-r),
    by rw [modularMetricOp_mul, add_neg_cancel, modularMetricOp_zero],
    by rw [modularMetricOp_mul, neg_add_cancel, modularMetricOp_zero]⟩, rfl⟩

/-- Every `modularMetricOp r` is strictly positive. -/
theorem isStrictlyPositive_modularMetricOp (r : ℝ) : IsStrictlyPositive (modularMetricOp r) := by
  rw [CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self]
  refine ⟨modularMetricOp (r / 2), isUnit_modularMetricOp (r / 2), ?_⟩
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_modularMetricOp, modularMetricOp_mul,
    add_halves]

/-- `modularMetricOp 1` is genuinely nontrivial (`≠ 1`). -/
theorem modularMetricOp_one_ne_one : modularMetricOp 1 ≠ 1 := by
  intro h
  have h01 := congrArg
    (fun A : GnsHilbert 2 →L[ℂ] GnsHilbert 2 ↦
      (⟪HilbertTensor.tmul ℂ (EuclideanSpace.basisFun (Fin 2) ℂ 0)
          (EuclideanSpace.basisFun (Fin 2) ℂ 1),
        A (HilbertTensor.tmul ℂ (EuclideanSpace.basisFun (Fin 2) ℂ 0)
          (EuclideanSpace.basisFun (Fin 2) ℂ 1))⟫_ℂ).re) h
  rw [modularMetricOp_tmul, inner_smul_right, one_apply_eq_self, HilbertTensor.inner_tmul,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal] at h01
  simp only [↓reduceIte, mul_one, Complex.ofReal_re, Complex.one_re] at h01
  have hpow := congrArg (fun y : ℝ ↦ y ^ (4 : ℕ)) h01
  have h4 : ∀ (x : ℝ), 0 ≤ x → ∀ q : ℝ, (x ^ q) ^ (4 : ℕ) = x ^ (4 * q) := fun x hx q ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm q (4 : ℕ)]; norm_cast
  rw [mul_pow, h4 _ (nonUnifWeights_nonneg 0), h4 _ (nonUnifWeights_nonneg 1), one_pow] at hpow
  norm_num [nonUnifWeights, Real.rpow_one, Real.rpow_neg_one] at hpow

/-- Every `modularMetricOp r` fixes the GNS wave vector for `nonUnifWeights`. -/
theorem modularMetricOp_gnsWaveVec (r : ℝ) :
    modularMetricOp r (gnsWaveVec (EuclideanSpace.basisFun (Fin 2) ℂ) nonUnifWeights) =
      gnsWaveVec (EuclideanSpace.basisFun (Fin 2) ℂ) nonUnifWeights := by
  rw [gnsWaveVec_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, modularMetricOp_tmul, ← Real.rpow_add (nonUnifWeights_pos i), add_neg_cancel,
    Real.rpow_zero, Complex.ofReal_one, one_smul]

/-- Functional-calculus real powers of `modularMetricOp 1` coincide with `modularMetricOp r`. -/
theorem rpow_modularMetricOp_one (r : ℝ) :
    CFC.rpow (modularMetricOp 1) r = modularMetricOp r := by
  refine gns_hom_ext_basis stdBasis2 fun i j ↦ ?_
  have hi := nonUnifWeights_pos i
  have hj := nonUnifWeights_pos j
  have hpos : 0 < nonUnifWeights i ^ ((1 : ℝ) / 4) * nonUnifWeights j ^ (-((1 : ℝ) / 4)) :=
    mul_pos (Real.rpow_pos_of_pos hi _) (Real.rpow_pos_of_pos hj _)
  rw [rpow_apply_of_eigenvec (isStrictlyPositive_modularMetricOp 1) hpos
    (modularMetricOp_tmul 1 i j) r, modularMetricOp_tmul,
    Real.mul_rpow (Real.rpow_nonneg hi.le _) (Real.rpow_nonneg hj.le _),
    ← Real.rpow_mul hi.le, ← Real.rpow_mul hj.le,
    show (1 : ℝ) / 4 * r = r / 4 by ring, show -((1 : ℝ) / 4) * r = -(r / 4) by ring]

private lemma spectralCLM_rpow_mul_neg (a : ℝ) :
    spectralCLM stdBasis2 (fun i ↦ ((nonUnifWeights i ^ a : ℝ) : ℂ)) *
        spectralCLM stdBasis2 (fun i ↦ ((nonUnifWeights i ^ (-a) : ℝ) : ℂ)) = 1 := by
  refine ContinuousLinearMap.coe_injective (stdBasis2.toBasis.ext fun i ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, mul_apply_eq_comp,
    spectralCLM_apply_basis, map_smul, smul_smul, one_apply_eq_self, ← Complex.ofReal_mul]
  rw [← Real.rpow_add (nonUnifWeights_pos i), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one,
    one_smul]

/-- One-parameter modular invariance of `leftMatrixVonNeumann 2` under `modularMetricOp 1`. -/
theorem modularMetricOp_modular_mem (lam : ℝ) {X : GnsHilbert 2 →L[ℂ] GnsHilbert 2}
    (hX : X ∈ leftMatrixVonNeumann 2) :
    CFC.rpow (modularMetricOp 1) lam * star X * CFC.rpow (modularMetricOp 1) (-lam) ∈
      leftMatrixVonNeumann 2 := by
  obtain ⟨B, rfl⟩ := mem_leftMatrixVonNeumann_iff.mp hX
  let clm := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  let L₁ := spectralCLM stdBasis2 (fun i ↦ ((nonUnifWeights i ^ (lam / 4) : ℝ) : ℂ))
  let L₂ := spectralCLM stdBasis2 (fun i ↦ ((nonUnifWeights i ^ (-(lam / 4)) : ℝ) : ℂ))
  rw [rpow_modularMetricOp_one lam, rpow_modularMetricOp_one (-lam),
    ContinuousLinearMap.star_eq_adjoint, adjoint_leftRep, mem_leftMatrixVonNeumann_iff]
  refine ⟨clm.symm (L₁ * clm Bᴴ * L₂), ?_⟩
  have hmod_neg : modularMetricOp (-lam) = HilbertTensor.mapL L₂ L₁ := by
    simp only [modularMetricOp, L₁, L₂, neg_div, neg_neg]
  have hleft : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      leftRep 2 M = HilbertTensor.mapL (clm M) (ContinuousLinearMap.id ℂ _) := fun M ↦
    leftRep_eq_mapL 2 M
  have hL₂L₁ : L₂ * L₁ = 1 := by
    simpa only [L₁, L₂, neg_neg] using spectralCLM_rpow_mul_neg (-(lam / 4))
  rw [modularMetricOp, hmod_neg, hleft Bᴴ, hleft (clm.symm (L₁ * clm Bᴴ * L₂)),
    clm.apply_symm_apply]
  change HilbertTensor.mapL L₁ L₂ * HilbertTensor.mapL (clm Bᴴ) 1 *
      HilbertTensor.mapL L₂ L₁ = HilbertTensor.mapL (L₁ * clm Bᴴ * L₂) 1
  rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, mul_one, hL₂L₁]

/-- Non-degenerate 2-parameter quantum manifold on `GnsHilbert 2 = ℂ² ⊗ ℂ²` with non-commutative
von Neumann algebra `leftMatrixVonNeumann 2`, cyclic and separating wave vector for
`nonUnifWeights`, and nontrivial modular metric operator `modularMetricOp 1 ≠ 1`. -/
noncomputable def magManifold : QuantumManifold (GnsHilbert 2) 2 where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  convex_domain := convex_univ
  algebra _ := leftMatrixVonNeumann 2
  waveVec _ := gnsWaveVec stdBasis2 nonUnifWeights
  metricOp _ := modularMetricOp 1
  norm_waveVec _ _ := norm_gnsWaveVec stdBasis2 nonUnifWeights_nonneg nonUnifWeights_sum
  isStrictlyPositive_metricOp _ _ := isStrictlyPositive_modularMetricOp 1
  metricOp_waveVec _ _ := modularMetricOp_gnsWaveVec 1
  isCyclic_waveVec _ _ := isCyclic_gnsWaveVec stdBasis2 nonUnifWeights_pos

/-- The parameter domain of `magManifold` is all of `ℝ²`. -/
@[simp]
theorem magManifold_domain : magManifold.domain = Set.univ := by simp [magManifold]

/-- Every point of `ℝ²` belongs to `magManifold.domain`. -/
theorem magManifold_mem_domain (θ : EuclideanSpace ℝ (Fin 2)) : θ ∈ magManifold.domain :=
  Set.mem_univ θ

/-- The von Neumann algebra of `magManifold` at every point is `leftMatrixVonNeumann 2`. -/
@[simp]
theorem magManifold_algebra (θ : EuclideanSpace ℝ (Fin 2)) :
    magManifold.algebra θ = leftMatrixVonNeumann 2 := by simp [magManifold]

/-- The wave vector of `magManifold` at every point is the GNS vector for `nonUnifWeights`. -/
@[simp]
theorem magManifold_waveVec (θ : EuclideanSpace ℝ (Fin 2)) :
    magManifold.waveVec θ = gnsWaveVec (EuclideanSpace.basisFun (Fin 2) ℂ) nonUnifWeights := by
  simp [magManifold, stdBasis2]

/-- The metric operator of `magManifold` at every point is `modularMetricOp 1`. -/
@[simp]
theorem magManifold_metricOp (θ : EuclideanSpace ℝ (Fin 2)) :
    magManifold.metricOp θ = modularMetricOp 1 := by simp [magManifold]

end ModularMetric

/-! ### 2. Two-Parameter Unitary Magnetic-Phase Connection with Nonzero Holonomy -/

section MagneticConnection

private noncomputable def basisProj (a b : Fin 2) : GnsHilbert 2 →L[ℂ] GnsHilbert 2 :=
  HilbertTensor.mapL
    (ContinuousLinearMap.smulRight (innerSL ℂ (stdBasis2 a)) (stdBasis2 a))
    (ContinuousLinearMap.smulRight (innerSL ℂ (stdBasis2 b)) (stdBasis2 b))

private lemma basisProj_tmul (a b i j : Fin 2) :
    basisProj a b (HilbertTensor.tmul ℂ (stdBasis2 i) (stdBasis2 j)) =
      if i = a ∧ j = b then HilbertTensor.tmul ℂ (stdBasis2 a) (stdBasis2 b) else 0 := by
  rw [basisProj, HilbertTensor.mapL_tmul]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    orthonormal_iff_ite.mp stdBasis2.orthonormal]
  split_ifs with h1 h2 h3 h4 <;> simp_all

/-- Real line integral `∫ u in s..t, γ(u)_0 * γ'(u)_1` generating the magnetic-phase connection. -/
noncomputable def magPhase (γ : ParamPath magManifold) (t s : ℝ) : ℝ :=
  ∫ u in s..t, γ u 0 * deriv γ.toFun u 1

private lemma continuousOn_magPhaseIntegrand (γ : ParamPath magManifold) :
    ContinuousOn (fun u : ℝ ↦ γ u 0 * deriv γ.toFun u 1) γ.dom := by
  have hc0 : ContinuousOn (fun u : ℝ ↦ γ u 0) γ.dom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      γ.contDiffOn.continuousOn
  have hc1 : ContinuousOn (fun u : ℝ ↦ deriv γ.toFun u 1) γ.dom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
      (γ.contDiffOn.deriv_of_isOpen γ.isOpen_dom (m := 1) (by simp)).continuousOn
  exact hc0.mul hc1

private lemma hasDerivAt_magPhase (γ : ParamPath magManifold) {t : ℝ} (ht : t ∈ γ.dom) :
    HasDerivAt (fun u : ℝ ↦ magPhase γ u t) (γ t 0 * deriv γ.toFun t 1) t := by
  have hcOn := continuousOn_magPhaseIntegrand γ
  exact intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
    (hcOn.stronglyMeasurableAtFilter γ.isOpen_dom t ht)
    (hcOn.continuousAt (γ.isOpen_dom.mem_nhds ht))

/-- One-parameter unitary operator `diag(e^(-iα), e^(iα)) ⊗ diag(e^(iα), e^(-iα))` on
`GnsHilbert 2`, fixing every diagonal pure tensor `e_i ⊗ e_i`. -/
noncomputable def magUnitary (α : ℝ) : GnsHilbert 2 →L[ℂ] GnsHilbert 2 :=
  HilbertTensor.mapL
    (spectralCLM stdBasis2 ![Complex.exp (-(Complex.I * α)), Complex.exp (Complex.I * α)])
    (spectralCLM stdBasis2 ![Complex.exp (Complex.I * α), Complex.exp (-(Complex.I * α))])

/-- Hermitian generator `σ_z ⊗ I - I ⊗ σ_z` of `magUnitary`. -/
noncomputable def magGen : GnsHilbert 2 →L[ℂ] GnsHilbert 2 :=
  leftRep 2 (Matrix.diagonal ![(1 : ℂ), -1]) - rightRep 2 (Matrix.diagonal ![(1 : ℂ), -1])

private lemma magUnitary_tmul (α : ℝ) (i j : Fin 2) :
    magUnitary α (HilbertTensor.tmul ℂ (stdBasis2 i) (stdBasis2 j)) =
      (![Complex.exp (-(Complex.I * α)), Complex.exp (Complex.I * α)] i *
        ![Complex.exp (Complex.I * α), Complex.exp (-(Complex.I * α))] j) •
        HilbertTensor.tmul ℂ (stdBasis2 i) (stdBasis2 j) := by
  rw [magUnitary, HilbertTensor.mapL_tmul, spectralCLM_apply_basis, spectralCLM_apply_basis,
    HilbertTensor.smul_tmul', HilbertTensor.tmul_smul, smul_smul, mul_comm]

private lemma magUnitary_eq_proj (α : ℝ) :
    magUnitary α = basisProj 0 0 + basisProj 1 1 +
      Complex.exp (-(2 * Complex.I * α)) • basisProj 0 1 +
      Complex.exp (2 * Complex.I * α) • basisProj 1 0 := by
  refine gns_hom_ext_basis stdBasis2 fun i j ↦ ?_
  rw [magUnitary_tmul]
  simp only [add_apply, smul_apply, basisProj_tmul]
  fin_cases i <;> fin_cases j <;> simp [← Complex.exp_add] <;> ring_nf

private lemma magGen_eq_proj :
    magGen = (2 : ℂ) • basisProj 0 1 + (-2 : ℂ) • basisProj 1 0 := by
  refine gns_hom_ext_basis stdBasis2 fun i j ↦ ?_
  have hdiag : ∀ (d : Fin 2 → ℂ) (k : Fin 2),
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal d) (stdBasis2 k) =
        d k • stdBasis2 k := fun d k ↦ by
    ext r; simp only [Matrix.toEuclideanCLM_apply_apply, stdBasis2, EuclideanSpace.basisFun_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Matrix.diagonal_apply]
    fin_cases k <;> fin_cases r <;> simp
  simp only [magGen, sub_apply, leftRep_tmul, rightRep_tmul, hdiag, HilbertTensor.smul_tmul',
    HilbertTensor.tmul_smul, add_apply, smul_apply, basisProj_tmul]
  fin_cases i <;> fin_cases j <;> simp <;> module

private lemma magUnitary_zero : magUnitary 0 = 1 :=
  gns_hom_ext_basis stdBasis2 fun i j ↦ by
    rw [magUnitary_tmul]; fin_cases i <;> fin_cases j <;> simp

private lemma magUnitary_mul (α β : ℝ) : magUnitary α * magUnitary β = magUnitary (α + β) := by
  refine gns_hom_ext_basis stdBasis2 fun i j ↦ ?_
  rw [mul_apply_eq_comp, magUnitary_tmul, map_smul, magUnitary_tmul, smul_smul, magUnitary_tmul]
  fin_cases i <;> fin_cases j <;> simp [← Complex.exp_add] <;> ring_nf

private lemma adjoint_magUnitary (α : ℝ) : (magUnitary α).adjoint = magUnitary (-α) := by
  rw [magUnitary, HilbertTensor.adjoint_mapL, adjoint_spectralCLM, adjoint_spectralCLM, magUnitary]
  congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;>
    simp [RCLike.star_def, ← Complex.exp_conj, Complex.conj_I]

private lemma magUnitary_gnsWaveVec (α : ℝ) :
    magUnitary α (gnsWaveVec stdBasis2 nonUnifWeights) =
      gnsWaveVec stdBasis2 nonUnifWeights := by
  rw [gnsWaveVec_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, magUnitary_tmul]
  fin_cases i <;> simp [← Complex.exp_add]

private lemma magUnitary_conj_mem (α : ℝ) {X : GnsHilbert 2 →L[ℂ] GnsHilbert 2}
    (hX : X ∈ leftMatrixVonNeumann 2) :
    magUnitary α * X * magUnitary (-α) ∈ leftMatrixVonNeumann 2 := by
  obtain ⟨B, rfl⟩ := mem_leftMatrixVonNeumann_iff.mp hX
  let clm := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  let U₁ := spectralCLM stdBasis2 ![Complex.exp (-(Complex.I * α)), Complex.exp (Complex.I * α)]
  let U₂ := spectralCLM stdBasis2 ![Complex.exp (Complex.I * α), Complex.exp (-(Complex.I * α))]
  have hneg : magUnitary (-α) = HilbertTensor.mapL U₂ U₁ := by
    simp only [magUnitary, U₁, U₂, Complex.ofReal_neg, mul_neg, neg_neg]
  have hleft : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      leftRep 2 M = HilbertTensor.mapL (clm M) (ContinuousLinearMap.id ℂ _) := fun M ↦
    leftRep_eq_mapL 2 M
  have hU₂U₁ : U₂ * U₁ = 1 := ContinuousLinearMap.coe_injective (stdBasis2.toBasis.ext fun i ↦ by
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, mul_apply_eq_comp,
      U₁, U₂, spectralCLM_apply_basis, map_smul, smul_smul, one_apply_eq_self]
    fin_cases i <;> simp [← Complex.exp_add])
  rw [mem_leftMatrixVonNeumann_iff]
  refine ⟨clm.symm (U₁ * clm B * U₂), ?_⟩
  rw [magUnitary, hneg, hleft B, hleft (clm.symm (U₁ * clm B * U₂)), clm.apply_symm_apply]
  change HilbertTensor.mapL U₁ U₂ * HilbertTensor.mapL (clm B) 1 *
      HilbertTensor.mapL U₂ U₁ = HilbertTensor.mapL (U₁ * clm B * U₂) 1
  rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, mul_one, hU₂U₁]

private lemma hasDerivAt_magUnitary_zero :
    HasDerivAt magUnitary ((-Complex.I) • magGen) 0 := by
  have h1 : HasDerivAt (fun α : ℝ ↦ Complex.exp (-(2 * Complex.I * (α : ℂ))))
      (-(2 * Complex.I)) 0 := by
    have ha : HasDerivAt (fun α : ℝ ↦ -(2 * Complex.I) * (α : ℂ)) (-(2 * Complex.I)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (-(2 * Complex.I))
    have heq : (fun α : ℝ ↦ Complex.exp (-(2 * Complex.I * (α : ℂ)))) =
        fun α : ℝ ↦ Complex.exp (-(2 * Complex.I) * (α : ℂ)) :=
      funext fun α ↦ by congr 1; ring
    rw [heq]; simpa using ha.cexp
  have h2 : HasDerivAt (fun α : ℝ ↦ Complex.exp (2 * Complex.I * (α : ℂ))) (2 * Complex.I) 0 := by
    have ha : HasDerivAt (fun α : ℝ ↦ (2 * Complex.I) * (α : ℂ)) (2 * Complex.I) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (2 * Complex.I)
    simpa using ha.cexp
  have hsum := ((hasDerivAt_const (0 : ℝ) (basisProj 0 0 + basisProj 1 1)).fun_add
    (h1.smul_const (basisProj 0 1))).fun_add (h2.smul_const (basisProj 1 0))
  rw [show magUnitary = fun α : ℝ ↦ basisProj 0 0 + basisProj 1 1 +
      Complex.exp (-(2 * Complex.I * α)) • basisProj 0 1 +
      Complex.exp (2 * Complex.I * α) • basisProj 1 0 from funext magUnitary_eq_proj]
  convert hsum using 1
  rw [magGen_eq_proj, zero_add, smul_add, smul_smul, smul_smul]
  congr 2 <;> ring

private lemma contDiff_magUnitary : ContDiff ℝ ⊤ magUnitary := by
  rw [show magUnitary = fun α : ℝ ↦ basisProj 0 0 + basisProj 1 1 +
      Complex.exp (-(2 * Complex.I * α)) • basisProj 0 1 +
      Complex.exp (2 * Complex.I * α) • basisProj 1 0 from funext magUnitary_eq_proj]
  have hofReal : ContDiff ℝ ⊤ (fun α : ℝ ↦ (α : ℂ)) := Complex.ofRealCLM.contDiff
  have he1 : ContDiff ℝ ⊤ (fun α : ℝ ↦ Complex.exp (-(2 * Complex.I * (α : ℂ)))) :=
    Complex.contDiff_exp.comp ((contDiff_const.mul hofReal).neg)
  have he2 : ContDiff ℝ ⊤ (fun α : ℝ ↦ Complex.exp (2 * Complex.I * (α : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul hofReal)
  exact (contDiff_const.add (he1.smul contDiff_const)).add (he2.smul contDiff_const)

/-- Unitary two-parameter magnetic-phase quantum connection on `magManifold`. -/
noncomputable def magConnection : QuantumConnection magManifold where
  transport γ t s := magUnitary (magPhase γ t s)
  transport_self γ t _ := by simp [magPhase, magUnitary_zero]
  transport_mul_symm γ t s _ _ := by
    rw [magUnitary_mul, magPhase, magPhase, intervalIntegral.integral_symm s t, add_neg_cancel,
      magUnitary_zero]
  conj_mem_algebra γ t s _ _ X hX := by
    rw [magPhase, magPhase, intervalIntegral.integral_symm s t]
    exact magUnitary_conj_mem (∫ u in s..t, γ u 0 * deriv γ.toFun u 1) hX
  transport_waveVec γ _ _ _ _ := magUnitary_gnsWaveVec _
  adjoint_transport_waveVec γ _ _ _ _ := by
    rw [adjoint_magUnitary]; exact magUnitary_gnsWaveVec _

/-- Parallel transport of `magConnection` equals `magUnitary (magPhase γ t s)`. -/
@[simp]
theorem magConnection_transport (γ : ParamPath magManifold) (t s : ℝ) :
    magConnection.transport γ t s = magUnitary (magPhase γ t s) := by simp [magConnection]

/-- `magConnection` is a unitary quantum connection. -/
theorem isUnitaryConnection_magConnection : IsUnitaryConnection magConnection := by
  rw [isUnitaryConnection_def]; intro γ t s _ _
  rw [magConnection_transport, magConnection_transport, adjoint_magUnitary, magPhase, magPhase,
    intervalIntegral.integral_symm s t]

private lemma magPhase_coordPath_zero (θ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    magPhase (coordPath magManifold (magManifold_mem_domain θ) 0) s 0 = 0 := by
  have hfun : (fun u : ℝ ↦
      (coordPath magManifold (magManifold_mem_domain θ) 0) u 0 *
        deriv (coordPath magManifold (magManifold_mem_domain θ) 0).toFun u 1) =
      fun _ ↦ 0 := funext fun u ↦ by
    rw [deriv_coordPath, coordVec_apply]; simp
  rw [magPhase, hfun, intervalIntegral.integral_zero]

private lemma magPhase_coordPath_one (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    magPhase (coordPath magManifold (magManifold_mem_domain θ) 1) t 0 = t * θ 0 := by
  have hfun : (fun u : ℝ ↦
      (coordPath magManifold (magManifold_mem_domain θ) 1) u 0 *
        deriv (coordPath magManifold (magManifold_mem_domain θ) 1).toFun u 1) =
      fun _ ↦ θ 0 := funext fun u ↦ by
    rw [coordPath_apply, deriv_coordPath, PiLp.add_apply, PiLp.smul_apply, coordVec_apply,
      coordVec_apply]
    simp
  rw [magPhase, hfun, intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- The `0`-th component of the quantum vector potential of `magConnection` vanishes. -/
theorem vectorPotential_magConnection_zero (ℏ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    vectorPotential magConnection ℏ 0 θ = 0 := by
  rw [vectorPotential_of_mem magConnection ℏ 0 (magManifold_mem_domain θ)]
  have htr : (fun t : ℝ ↦
      magConnection.transport (coordPath magManifold (magManifold_mem_domain θ) 0) t 0) =
      fun _ ↦ 1 := funext fun t ↦ by
    rw [magConnection_transport, magPhase_coordPath_zero, magUnitary_zero]
  rw [htr, deriv_const, smul_zero]

/-- The `1`-st component of the quantum vector potential of `magConnection` is
`(ℏ * θ 0) • magGen`. -/
theorem vectorPotential_magConnection_one (ℏ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    vectorPotential magConnection ℏ 1 θ = ((ℏ * θ 0 : ℝ) : ℂ) • magGen := by
  rw [vectorPotential_of_mem magConnection ℏ 1 (magManifold_mem_domain θ)]
  have htr : (fun t : ℝ ↦
      magConnection.transport (coordPath magManifold (magManifold_mem_domain θ) 1) t 0) =
      fun t ↦ magUnitary (t * θ 0) := funext fun t ↦ by
    rw [magConnection_transport, magPhase_coordPath_one]
  have hlin : HasDerivAt (fun t : ℝ ↦ t * θ 0) (θ 0) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (θ 0)
  have h0 : HasDerivAt magUnitary ((-Complex.I) • magGen) ((0 : ℝ) * θ 0) := by
    simpa only [zero_mul] using hasDerivAt_magUnitary_zero
  have hcomp : HasDerivAt (fun t : ℝ ↦ magUnitary (t * θ 0)) (θ 0 • ((-Complex.I) • magGen)) 0 := by
    simpa only [Function.comp_def] using h0.scomp (0 : ℝ) hlin
  rw [htr, hcomp.deriv, ← Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  rw [Complex.ofReal_mul]
  calc Complex.I * (ℏ : ℂ) * (θ 0 : ℂ) * -Complex.I
      = -(Complex.I * Complex.I) * ((ℏ : ℂ) * (θ 0 : ℂ)) := by ring
    _ = (ℏ : ℂ) * (θ 0 : ℂ) := by rw [Complex.I_mul_I]; ring

/-- `magConnection` satisfies Assumption (A5) (`HasLinearVectorPotential`) for every `ℏ ≠ 0`. -/
theorem hasLinearVectorPotential_magConnection {ℏ : ℝ} (hℏ : ℏ ≠ 0) :
    HasLinearVectorPotential magConnection ℏ := by
  rw [hasLinearVectorPotential_def]; intro γ t ht
  have hph0 : magPhase γ t t = 0 := by simp [magPhase]
  have h0 : HasDerivAt magUnitary ((-Complex.I) • magGen) (magPhase γ t t) := by
    rw [hph0]; exact hasDerivAt_magUnitary_zero
  have hcomp : HasDerivAt (fun u : ℝ ↦ magUnitary (magPhase γ u t))
      ((γ t 0 * deriv γ.toFun t 1) • ((-Complex.I) • magGen)) t := by
    simpa only [Function.comp_def] using
      HasDerivAt.scomp (h := fun u : ℝ ↦ magPhase γ u t) t h0 (hasDerivAt_magPhase γ ht)
  have htr : (fun u : ℝ ↦ magConnection.transport γ u t) =
      fun u ↦ magUnitary (magPhase γ u t) := funext fun u ↦ magConnection_transport γ u t
  rw [htr]
  convert hcomp using 1
  rw [Fin.sum_univ_two, vectorPotential_magConnection_zero, vectorPotential_magConnection_one,
    smul_zero, zero_add, smul_smul, smul_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  field_simp [hℏc]

/-- Exact open-rectangle transport difference for `magConnection` in directions `(0, 1)`. -/
theorem composedTransportDiff_magConnection (θ : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    composedTransportDiff magConnection θ 0 1 s t =
      magUnitary (t * θ 0) - magUnitary (t * (θ 0 + s)) := by
  rw [composedTransportDiff_of_mem magConnection 0 1 (magManifold_mem_domain _)
    (magManifold_mem_domain _) (magManifold_mem_domain _)]
  rw [magConnection_transport, magConnection_transport, magConnection_transport,
    magConnection_transport, magPhase_coordPath_zero, magPhase_coordPath_zero,
    magPhase_coordPath_one, magPhase_coordPath_one, magUnitary_zero, one_mul, mul_one]
  congr 3
  simp [coordVec_apply]

/-- Explicit holonomy operator `H_{01}(θ) = -ℏ • magGen` for `magConnection`. -/
theorem holonomyOp_magConnection (ℏ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    holonomyOp magConnection ℏ 0 1 θ = (-(ℏ : ℂ)) • magGen := by
  have hinner : ∀ s : ℝ, deriv (fun t : ℝ ↦ composedTransportDiff magConnection θ 0 1 s t) 0 =
      (s : ℂ) • (Complex.I • magGen) := fun s ↦ by
    have hfun : (fun t : ℝ ↦ composedTransportDiff magConnection θ 0 1 s t) =
        fun t ↦ magUnitary (t * θ 0) - magUnitary (t * (θ 0 + s)) :=
      funext fun t ↦ composedTransportDiff_magConnection θ s t
    have h1 : HasDerivAt (fun t : ℝ ↦ magUnitary (t * θ 0))
        (θ 0 • ((-Complex.I) • magGen)) 0 := by
      have hl : HasDerivAt (fun t : ℝ ↦ t * θ 0) (θ 0) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (θ 0)
      have h0 : HasDerivAt magUnitary ((-Complex.I) • magGen) ((0 : ℝ) * θ 0) := by
        simpa only [zero_mul] using hasDerivAt_magUnitary_zero
      simpa only [Function.comp_def] using h0.scomp (0 : ℝ) hl
    have h2 : HasDerivAt (fun t : ℝ ↦ magUnitary (t * (θ 0 + s)))
        ((θ 0 + s) • ((-Complex.I) • magGen)) 0 := by
      have hl : HasDerivAt (fun t : ℝ ↦ t * (θ 0 + s)) (θ 0 + s) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (θ 0 + s)
      have h0 : HasDerivAt magUnitary ((-Complex.I) • magGen) ((0 : ℝ) * (θ 0 + s)) := by
        simpa only [zero_mul] using hasDerivAt_magUnitary_zero
      simpa only [Function.comp_def] using h0.scomp (0 : ℝ) hl
    rw [hfun, (h1.fun_sub h2).deriv, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul,
      smul_smul, ← sub_smul, Complex.ofReal_add]
    congr 1; ring
  have houter : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • (Complex.I • magGen))
      (Complex.I • magGen) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).smul_const (Complex.I • magGen)
  rw [holonomyOp_def, show (fun s : ℝ ↦ deriv (fun t : ℝ ↦
      composedTransportDiff magConnection θ 0 1 s t) 0) =
      fun s : ℝ ↦ (s : ℂ) • (Complex.I • magGen) from funext hinner, houter.deriv, smul_smul]
  congr 1
  calc Complex.I * (ℏ : ℂ) * Complex.I = (Complex.I * Complex.I) * (ℏ : ℂ) := by ring
    _ = -(ℏ : ℂ) := by rw [Complex.I_mul_I]; ring

private lemma magGen_ne_zero : magGen ≠ 0 := by
  intro h
  have h01 := congrArg
    (fun A : GnsHilbert 2 →L[ℂ] GnsHilbert 2 ↦
      ⟪HilbertTensor.tmul ℂ (stdBasis2 0) (stdBasis2 1),
        A (HilbertTensor.tmul ℂ (stdBasis2 0) (stdBasis2 1))⟫_ℂ) h
  rw [magGen_eq_proj, add_apply, smul_apply, smul_apply, basisProj_tmul, basisProj_tmul] at h01
  simp only [and_self, zero_ne_one, false_and, ↓reduceIte, smul_zero, add_zero, zero_apply,
    inner_zero_right] at h01
  rw [inner_smul_right, HilbertTensor.inner_tmul,
    orthonormal_iff_ite.mp stdBasis2.orthonormal,
    orthonormal_iff_ite.mp stdBasis2.orthonormal] at h01
  norm_num at h01

/-- For every `ℏ ≠ 0`, `magConnection` has nonzero holonomy operator `H_{01}(θ) ≠ 0`. -/
theorem holonomyOp_magConnection_ne_zero {ℏ : ℝ} (hℏ : ℏ ≠ 0) (θ : EuclideanSpace ℝ (Fin 2)) :
    holonomyOp magConnection ℏ 0 1 θ ≠ 0 := by
  rw [holonomyOp_magConnection]
  intro h
  exact magGen_ne_zero ((smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr hℏ)))

/-- For every `ℏ ≠ 0`, `magConnection` has nonzero curvature on the constant observable
`σ_x ⊗ I`. -/
theorem curvatureOp_magConnection_ne_zero {ℏ : ℝ} (hℏ : ℏ ≠ 0) (θ : EuclideanSpace ℝ (Fin 2)) :
    curvatureOp magConnection ℏ 0 1
      (fun _ ↦ leftRep 2 (Matrix.of ![![(0 : ℂ), 1], ![1, 0]])) θ ≠ 0 := by
  let X : EuclideanSpace ℝ (Fin 2) → (GnsHilbert 2 →L[ℂ] GnsHilbert 2) :=
    fun _ ↦ leftRep 2 (Matrix.of ![![(0 : ℂ), 1], ![1, 0]])
  have hcd_diff : DifferentiableAt ℝ
      (fun t : ℝ ↦ vectorPotential magConnection ℏ 1 (θ + t • coordVec 2 0)) 0 := by
    have hf : (fun t : ℝ ↦ vectorPotential magConnection ℏ 1 (θ + t • coordVec 2 0)) =
        fun t : ℝ ↦ ((ℏ * (θ 0 + t) : ℝ) : ℂ) • magGen := funext fun t ↦ by
      rw [vectorPotential_magConnection_one]; simp [coordVec_apply]
    rw [hf]
    exact ((((hasDerivAt_id (0 : ℝ)).const_add (θ 0)).const_mul ℏ).ofReal_comp.smul_const
      magGen).differentiableAt
  have hcd_diff0 : DifferentiableAt ℝ
      (fun t : ℝ ↦ vectorPotential magConnection ℏ 0 (θ + t • coordVec 2 1)) 0 := by
    have hf : (fun t : ℝ ↦ vectorPotential magConnection ℏ 0 (θ + t • coordVec 2 1)) =
        fun _ ↦ 0 := funext fun _ ↦ vectorPotential_magConnection_zero ℏ _
    rw [hf]; exact differentiableAt_const _
  have hgap : holonomyOp magConnection ℏ 0 1 θ = forceFieldTensor magConnection ℏ 0 1 θ -
      (Complex.I / ℏ) •
        commutator (vectorPotential magConnection ℏ 0 θ) (vectorPotential magConnection ℏ 1 θ) := by
    rw [holonomyOp_magConnection, forceFieldTensor_def, vectorPotential_magConnection_zero,
      commutator_def, zero_mul, mul_zero, sub_self, smul_zero, sub_zero, coordDeriv_def,
      coordDeriv_def]
    have h0 : (fun t : ℝ ↦ vectorPotential magConnection ℏ 0 (θ + t • coordVec 2 1)) =
        fun _ ↦ 0 := funext fun _ ↦ vectorPotential_magConnection_zero ℏ _
    have h1 : (fun t : ℝ ↦ vectorPotential magConnection ℏ 1 (θ + t • coordVec 2 0)) =
        fun t : ℝ ↦ ((ℏ * (θ 0 + t) : ℝ) : ℂ) • magGen := funext fun t ↦ by
      rw [vectorPotential_magConnection_one]; simp [coordVec_apply]
    have hd1 : HasDerivAt (fun t : ℝ ↦ ((ℏ * (θ 0 + t) : ℝ) : ℂ) • magGen)
        ((ℏ : ℂ) • magGen) 0 := by
      have ha : HasDerivAt (fun t : ℝ ↦ ℏ * (θ 0 + t)) ℏ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (θ 0)).const_mul ℏ
      exact ha.ofReal_comp.smul_const magGen
    rw [h0, deriv_const, h1, hd1.deriv, zero_sub, neg_smul]
  have hcurv := curvatureOp_mul_I_hbar_of_gap magConnection hℏ 0 1 (X := X)
    contDiff_const.contDiffAt hcd_diff hcd_diff0 hgap
  intro hR0
  rw [hR0, smul_zero, holonomyOp_magConnection, commutator_smul_left] at hcurv
  have hcomm0 : commutator magGen (X θ) = 0 :=
    (smul_eq_zero.mp hcurv.symm).resolve_left (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hℏ))
  have hv := congrArg
    (fun A : GnsHilbert 2 →L[ℂ] GnsHilbert 2 ↦
      ⟪HilbertTensor.tmul ℂ (stdBasis2 1) (stdBasis2 0),
        A (HilbertTensor.tmul ℂ (stdBasis2 0) (stdBasis2 0))⟫_ℂ) hcomm0
  have hX0 : X θ (HilbertTensor.tmul ℂ (stdBasis2 0) (stdBasis2 0)) =
      HilbertTensor.tmul ℂ (stdBasis2 1) (stdBasis2 0) := by
    rw [leftRep_tmul]; congr 1
    ext r; fin_cases r <;> simp [stdBasis2, Matrix.mulVec, dotProduct]
  rw [commutator_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hX0, magGen_eq_proj,
    add_apply, smul_apply, smul_apply, basisProj_tmul, basisProj_tmul, add_apply, smul_apply,
    smul_apply, basisProj_tmul, basisProj_tmul] at hv
  simp only [one_ne_zero, zero_ne_one, and_false, false_and, and_self, ↓reduceIte, smul_zero,
    zero_add, add_zero, map_zero, sub_zero, zero_apply, inner_zero_right] at hv
  rw [inner_smul_right, HilbertTensor.inner_tmul,
    orthonormal_iff_ite.mp stdBasis2.orthonormal,
    orthonormal_iff_ite.mp stdBasis2.orthonormal] at hv
  norm_num at hv

end MagneticConnection

/-! ### 3. Joint Intended-Domain Witness and Infinitesimal Holonomy Counterexample -/

section WitnessAndCounterexample

private lemma contDiffAt_composedTransportDiff_mag (θ : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ 2
      (fun st : ℝ × ℝ ↦ composedTransportDiff magConnection θ 0 1 st.1 st.2) (0, 0) := by
  have heq : (fun st : ℝ × ℝ ↦ composedTransportDiff magConnection θ 0 1 st.1 st.2) =
      fun st : ℝ × ℝ ↦ magUnitary (st.2 * θ 0) - magUnitary (st.2 * (θ 0 + st.1)) :=
    funext fun st ↦ composedTransportDiff_magConnection θ st.1 st.2
  rw [heq]
  have h1 : ContDiff ℝ ⊤ (fun st : ℝ × ℝ ↦ magUnitary (st.2 * θ 0)) :=
    contDiff_magUnitary.comp (contDiff_snd.mul contDiff_const)
  have h2 : ContDiff ℝ ⊤ (fun st : ℝ × ℝ ↦ magUnitary (st.2 * (θ 0 + st.1))) :=
    contDiff_magUnitary.comp (contDiff_snd.mul (contDiff_const.add contDiff_fst))
  exact ((h1.sub h2).of_le (by simp)).contDiffAt

/-- Joint non-vacuity witness on the genuine non-commutative 2-parameter quantum manifold
`magManifold` (`GnsHilbert 2`, `leftMatrixVonNeumann 2`): the metric operator `T_θ` is nontrivial
(`≠ 1`), the wave vector is cyclic and separating, one-parameter modular invariance holds for all
`λ ∈ ℝ` (yielding both `dualConnection` and `alphaConnection`), `magConnection` is unitary and
satisfies Assumption (A5), and both the holonomy operator `H_{01}`, its dual `H^★_{01}`, and the
curvature on `σ_x ⊗ I` are nonzero. -/
theorem intended_domain_joint_witness :
    let hmod : ∀ ⦃θ⦄, θ ∈ magManifold.domain → ∀ (lam : ℝ), ∀ ⦃X⦄,
        X ∈ magManifold.algebra θ →
        CFC.rpow (magManifold.metricOp θ) lam * star X *
          CFC.rpow (magManifold.metricOp θ) (-lam) ∈ magManifold.algebra θ :=
      fun _ _ lam _ hX ↦ by
        rw [magManifold_algebra, magManifold_metricOp]
        exact modularMetricOp_modular_mem lam (by rwa [← magManifold_algebra])
    let hmod2 : ∀ ⦃θ⦄, θ ∈ magManifold.domain → ∀ ⦃X⦄, X ∈ magManifold.algebra θ →
        CFC.rpow (magManifold.metricOp θ) (-2) * star X * (magManifold.metricOp θ) ^ 2 ∈
          magManifold.algebra θ := fun θ hθ X hX ↦ by
      rw [← rpow_two_eq_sq (magManifold.isStrictlyPositive_metricOp hθ)]
      simpa only [neg_neg] using hmod hθ (-2) hX
    magManifold.metricOp 0 ≠ 1 ∧
      (magManifold.algebra 0).IsSeparatingVector (magManifold.waveVec 0) ∧
      IsUnitaryConnection magConnection ∧
      HasLinearVectorPotential magConnection 1 ∧
      IsDualConnection (alphaConnection magConnection isUnitaryConnection_magConnection hmod 0)
        (alphaConnection magConnection isUnitaryConnection_magConnection hmod 0) ∧
      holonomyOp magConnection 1 0 1 0 ≠ 0 ∧
      holonomyOp (dualConnection magConnection hmod2) 1 0 1 0 ≠ 0 ∧
      curvatureOp magConnection 1 0 1
        (fun _ ↦ leftRep 2 (Matrix.of ![![(0 : ℂ), 1], ![1, 0]])) 0 ≠ 0 := by
  intro hmod hmod2
  have hT_cont : ∀ᶠ φ in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ContinuousAt (fun ψ ↦ CFC.rpow (magManifold.metricOp ψ) (-2)) φ :=
    Eventually.of_forall fun _ ↦ continuousAt_const
  have hcd := contDiffAt_composedTransportDiff_mag 0
  have hD_t : ∀ᶠ s in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (fun t : ℝ ↦ composedTransportDiff magConnection 0 0 1 s t) 0 := by
    refine Eventually.of_forall fun s ↦ ?_
    have heq : (fun t : ℝ ↦ composedTransportDiff magConnection 0 0 1 s t) =
        fun t : ℝ ↦ magUnitary 0 - magUnitary (t * s) := funext fun t ↦ by
      rw [composedTransportDiff_magConnection]; simp
    rw [heq]
    exact (differentiableAt_const _).sub
      ((contDiff_magUnitary.differentiable (by simp)).differentiableAt.comp 0
        (differentiableAt_id.mul (differentiableAt_const s)))
  have hD_st : DifferentiableAt ℝ
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦ composedTransportDiff magConnection 0 0 1 s t) 0) 0 := by
    have heq : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ composedTransportDiff magConnection 0 0 1 s t) 0) =
        fun s : ℝ ↦ (s : ℂ) • (Complex.I • magGen) := funext fun s ↦ by
      have hfun : (fun t : ℝ ↦ composedTransportDiff magConnection 0 0 1 s t) =
          fun t ↦ 1 - magUnitary (t * s) := funext fun t ↦ by
        rw [composedTransportDiff_magConnection]; simp [magUnitary_zero]
      have hl : HasDerivAt (fun t : ℝ ↦ t * s) s 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const s
      have h0 : HasDerivAt magUnitary ((-Complex.I) • magGen) ((0 : ℝ) * s) := by
        simpa only [zero_mul] using hasDerivAt_magUnitary_zero
      have hc : HasDerivAt (fun t : ℝ ↦ magUnitary (t * s)) (s • ((-Complex.I) • magGen)) 0 := by
        simpa only [Function.comp_def] using h0.scomp (0 : ℝ) hl
      rw [hfun, ((hasDerivAt_const (0 : ℝ) _).fun_sub hc).deriv, zero_sub, ← Complex.coe_smul,
        smul_smul, ← neg_smul, mul_neg, neg_neg, smul_smul]
    rw [heq]
    exact (((hasDerivAt_id (0 : ℝ)).ofReal_comp).smul_const (Complex.I • magGen)).differentiableAt
  have hiff := holonomyOp_dual_eq_zero_iff magConnection (dualConnection magConnection hmod2)
    isUnitaryConnection_magConnection (isDualConnection_dualConnection magConnection hmod2)
    1 0 1 (magManifold_mem_domain 0) hT_cont hD_t hD_st
  have hHne := holonomyOp_magConnection_ne_zero (one_ne_zero : (1 : ℝ) ≠ 0) 0
  refine ⟨?_, ?_, isUnitaryConnection_magConnection,
    hasLinearVectorPotential_magConnection one_ne_zero,
    isSelfDual_alphaConnection_zero magConnection isUnitaryConnection_magConnection hmod,
    hHne, fun h0 ↦ hHne (hiff.mp h0),
    curvatureOp_magConnection_ne_zero (one_ne_zero : (1 : ℝ) ≠ 0) 0⟩
  · rw [magManifold_metricOp]; exact modularMetricOp_one_ne_one
  · rw [magManifold_algebra, magManifold_waveVec]
    exact isSeparating_gnsWaveVec stdBasis2 nonUnifWeights_pos

private lemma not_st_smul_isLittleO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : E} (hv : v ≠ 0) :
    ¬ ((fun st : ℝ × ℝ ↦ ((st.1 * st.2 : ℝ) : ℂ) • v) =o[𝓝 ((0 : ℝ), (0 : ℝ))]
      (fun st : ℝ × ℝ ↦ ‖st‖ ^ 2)) := by
  intro ho
  have hbound := ho.bound (half_pos (norm_pos_iff.mpr hv))
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨δ, hδ, hball⟩ := hbound
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ
  have hmem : dist (r, r) ((0 : ℝ), (0 : ℝ)) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hr_pos, max_self]
    exact half_lt_self hδ
  have hle := hball hmem
  have hnorm_st : ‖((r : ℝ), (r : ℝ))‖ = r := by
    rw [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hr_pos, max_self]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hr_pos hr_pos),
    Real.norm_of_nonneg (sq_nonneg _), hnorm_st, sq] at hle
  nlinarith [mul_pos hr_pos hr_pos, norm_pos_iff.mpr hv]

/-- Counterexample showing that omitting the factor `-(i / ℏ)` in the second-order open-rectangle
and closed-loop holonomy expansions fails on the genuine 2-parameter unitary quantum connection
`magConnection` (with `H_{01}(0) ≠ 0`): neither `composedTransportDiff - s t H_{01}` nor
`closedLoopTransport - (1 + s t H_{01})` is `o(‖(s, t)‖²)`, whereas both repaired expansions
with coefficient `-(i / ℏ)` hold. -/
theorem erratum_prop10_1_missing_factor :
    IsUnitaryConnection magConnection ∧
      HasLinearVectorPotential magConnection 1 ∧
      holonomyOp magConnection 1 0 1 0 ≠ 0 ∧
      ((fun st : ℝ × ℝ ↦ composedTransportDiff magConnection 0 0 1 st.1 st.2 -
          ((-(Complex.I / (1 : ℝ))) * (st.1 : ℂ) * (st.2 : ℂ)) •
            holonomyOp magConnection 1 0 1 0) =o[𝓝 ((0 : ℝ), (0 : ℝ))]
        (fun st : ℝ × ℝ ↦ ‖st‖ ^ 2)) ∧
      ((fun st : ℝ × ℝ ↦ closedLoopTransport magConnection 0 0 1 st.1 st.2 -
          (1 + ((-(Complex.I / (1 : ℝ))) * (st.1 : ℂ) * (st.2 : ℂ)) •
            holonomyOp magConnection 1 0 1 0)) =o[𝓝 ((0 : ℝ), (0 : ℝ))]
        (fun st : ℝ × ℝ ↦ ‖st‖ ^ 2)) ∧
      ¬ ((fun st : ℝ × ℝ ↦ composedTransportDiff magConnection 0 0 1 st.1 st.2 -
          ((st.1 * st.2 : ℝ) : ℂ) • holonomyOp magConnection 1 0 1 0) =o[𝓝 ((0 : ℝ), (0 : ℝ))]
        (fun st : ℝ × ℝ ↦ ‖st‖ ^ 2)) ∧
      ¬ ((fun st : ℝ × ℝ ↦ closedLoopTransport magConnection 0 0 1 st.1 st.2 -
          (1 + ((st.1 * st.2 : ℝ) : ℂ) • holonomyOp magConnection 1 0 1 0))
        =o[𝓝 ((0 : ℝ), (0 : ℝ))] (fun st : ℝ × ℝ ↦ ‖st‖ ^ 2)) := by
  have hcd := contDiffAt_composedTransportDiff_mag 0
  have hexp_open := composedTransportDiff_expansion magConnection one_ne_zero 0 1 0 hcd
  have hcont_p : ContinuousAt
      (fun s : ℝ ↦ magConnection.transport
        (coordPath magManifold (magManifold_mem_domain 0) 0) 0 s) 0 := by
    have heq : (fun s : ℝ ↦
        magConnection.transport (coordPath magManifold (magManifold_mem_domain 0) 0) 0 s) =
        fun _ ↦ 1 := funext fun s ↦ by
      rw [magConnection_transport, magPhase, intervalIntegral.integral_symm, ← magPhase,
        magPhase_coordPath_zero, neg_zero, magUnitary_zero]
    rw [heq]; exact continuousAt_const
  have hcont_q : ContinuousAt (fun st : ℝ × ℝ ↦
      @dite _ ((0 : EuclideanSpace ℝ (Fin 2)) + st.1 • coordVec 2 0 ∈ magManifold.domain)
        (Classical.propDecidable _)
        (fun hs ↦ magConnection.transport (coordPath magManifold hs 1) 0 st.2)
        (fun _ ↦ 1)) (0, 0) := by
    have heq : (fun st : ℝ × ℝ ↦
        @dite _ ((0 : EuclideanSpace ℝ (Fin 2)) + st.1 • coordVec 2 0 ∈ magManifold.domain)
          (Classical.propDecidable _)
          (fun hs ↦ magConnection.transport (coordPath magManifold hs 1) 0 st.2)
          (fun _ ↦ 1)) = fun st : ℝ × ℝ ↦ magUnitary (-(st.2 * st.1)) := funext fun st ↦ by
      simp only [magManifold_mem_domain, ↓reduceDIte, magConnection_transport]
      rw [magPhase, intervalIntegral.integral_symm, ← magPhase, magPhase_coordPath_one]
      simp [coordVec_apply]
    rw [heq]
    exact (contDiff_magUnitary.continuous.comp
      ((continuous_snd.mul continuous_fst).neg)).continuousAt
  have hexp_loop := closedLoopTransport_expansion magConnection one_ne_zero 0 1
    (magManifold_mem_domain 0) hcd hcont_p hcont_q
  have hHne := holonomyOp_magConnection_ne_zero (one_ne_zero : (1 : ℝ) ≠ 0) 0
  have hcoeff_ne : (1 + Complex.I / (1 : ℝ)) • holonomyOp magConnection 1 0 1 0 ≠ 0 := by
    intro h
    have hc0 : (1 : ℂ) + Complex.I / ((1 : ℝ) : ℂ) = 0 :=
      (smul_eq_zero.mp h).resolve_right hHne
    have hre := congrArg Complex.re hc0
    simp at hre
  have hdiff_id : ∀ (f : ℝ × ℝ → GnsHilbert 2 →L[ℂ] GnsHilbert 2) (st : ℝ × ℝ),
      (f st - ((-(Complex.I / (1 : ℝ))) * (st.1 : ℂ) * (st.2 : ℂ)) •
          holonomyOp magConnection 1 0 1 0) -
        (f st - ((st.1 * st.2 : ℝ) : ℂ) • holonomyOp magConnection 1 0 1 0) =
      ((st.1 * st.2 : ℝ) : ℂ) •
        ((1 + Complex.I / (1 : ℝ)) • holonomyOp magConnection 1 0 1 0) := fun f st ↦ by
    rw [sub_sub_sub_cancel_left, smul_smul, ← sub_smul]
    congr 1
    rw [Complex.ofReal_mul]; ring
  refine ⟨isUnitaryConnection_magConnection, hasLinearVectorPotential_magConnection one_ne_zero,
    hHne, hexp_open, hexp_loop, ?_, ?_⟩
  · intro hfalse
    have hsub := hexp_open.sub hfalse
    rw [show (fun st : ℝ × ℝ ↦ (composedTransportDiff magConnection 0 0 1 st.1 st.2 -
          ((-(Complex.I / (1 : ℝ))) * (st.1 : ℂ) * (st.2 : ℂ)) •
            holonomyOp magConnection 1 0 1 0) -
          (composedTransportDiff magConnection 0 0 1 st.1 st.2 -
            ((st.1 * st.2 : ℝ) : ℂ) • holonomyOp magConnection 1 0 1 0)) =
        fun st : ℝ × ℝ ↦ ((st.1 * st.2 : ℝ) : ℂ) •
          ((1 + Complex.I / (1 : ℝ)) • holonomyOp magConnection 1 0 1 0) from
      funext (hdiff_id fun st ↦ composedTransportDiff magConnection 0 0 1 st.1 st.2)] at hsub
    exact not_st_smul_isLittleO hcoeff_ne hsub
  · intro hfalse
    have hsub := hexp_loop.sub hfalse
    have hloop_id : ∀ st : ℝ × ℝ,
        (closedLoopTransport magConnection 0 0 1 st.1 st.2 -
          (1 + ((-(Complex.I / (1 : ℝ))) * (st.1 : ℂ) * (st.2 : ℂ)) •
            holonomyOp magConnection 1 0 1 0)) -
        (closedLoopTransport magConnection 0 0 1 st.1 st.2 -
          (1 + ((st.1 * st.2 : ℝ) : ℂ) • holonomyOp magConnection 1 0 1 0)) =
        ((st.1 * st.2 : ℝ) : ℂ) •
          ((1 + Complex.I / (1 : ℝ)) • holonomyOp magConnection 1 0 1 0) := fun st ↦ by
      rw [sub_sub_sub_cancel_left, add_sub_add_left_eq_sub, smul_smul, ← sub_smul]
      congr 1; rw [Complex.ofReal_mul]; ring
    rw [show (fun st : ℝ × ℝ ↦ _ - _) = _ from funext hloop_id] at hsub
    exact not_st_smul_isLittleO hcoeff_ne hsub

end WitnessAndCounterexample

end Papers.arxiv_2401_17908
