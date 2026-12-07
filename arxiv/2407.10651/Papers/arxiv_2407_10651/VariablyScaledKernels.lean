module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca Audone, Francesco Della Santa,
   Emma Perracchione, Sandra Pieraccini, "A Recipe for Learning Variably Scaled Kernels via
   Discontinuous Neural Networks", arXiv:2407.10651v3, https://arxiv.org/abs/2407.10651v3, DOI:
   https://doi.org/10.1016/j.cam.2025.116653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.KernelOperations
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.NumericalAnalysis.Approximation.Kernel

import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic

/-!
# Variably Scaled Kernels, Scattered-Data Interpolation, and Native-Space Isometries

This module formalizes the geometric, algebraic, and functional-analytic foundations of
scattered-data interpolation via Variably Scaled Kernels (VSKs) from Sections 2 and 3 of
G. Audone, F. Della Santa, E. Perracchione, and S. Pieraccini,
*A Recipe for Learning Variably Scaled Kernels via Discontinuous Neural Networks*
(`arXiv:2407.10651v3`):

1. **Euclidean Feature Augmentation (`VariablyScaledKernel`)**:
   the Euclidean $\ell^2$ product space `AugSpace d m`, its explicit linear isometry equivalence
   `augSpaceEquiv` with $\mathbb{R}^{d+m}$, the Pythagorean squared-distance identity
   `norm_augSpace_sub_sq`, augmented product domains `augDomain`, the scalar $m = 1$ identification
   `scalarToEuclid1`, and injective graph lifts `vskGraph` and `vskScalarGraph`.
2. **Radial Kernels and Scattered-Data Interpolation (`VariablyScaledKernel`)**:
   radial basis kernels `radialKernel` and `radialKernelOn`, diagonal Cauchy--Schwarz bounds for
   positive-semidefinite kernels, collocation matrices `collocMatrix`, positive definiteness of
   the collocation matrix and its inverse under strict positive definiteness, unique solvability
   for `interpCoeffs`, nodal exactness and vector/linearity properties of `kernelInterpolant`, and
   generalized interpolation by linearly independent continuous linear functionals via Riesz
   representers `rieszRep`.
3. **Variably Scaled Kernels, Native-Space Isometries, and Regularity Transfer
   (`VariablyScaledKernel`)**:
   pulled-back VSKs `vskKernel` and `vskScalarKernel`, preservation of strict positive
   definiteness, VSK collocation systems and projection/pullback equivalence with augmented
   scattered-data interpolation (`vskInterpolant_eq_augmented_kernelInterpolant` and grid
   evaluation), the Bozzini--Lenarduzzi--Rossini--Schaback native-space linear isometry
   equivalences (`vskNativeSpaceIsometryEquiv` and `vskKolmogorovPullbackEquiv`), continuity
   preservation for continuous scaling functions, and exact jump-discontinuity transfer on
   $\mathbb{R}$ for a Gaussian kernel paired with a Heaviside step scaling function.

## Main declarations

* `VariablyScaledKernel.AugSpace`, `VariablyScaledKernel.augSpaceEquiv`,
  `VariablyScaledKernel.norm_augSpace_sub_sq`, `VariablyScaledKernel.augDomain`,
  `VariablyScaledKernel.scalarToEuclid1`, `VariablyScaledKernel.vskGraph`,
  `VariablyScaledKernel.vskGraph_injective`, `VariablyScaledKernel.vskScalarGraph`,
  `VariablyScaledKernel.vskScalarGraph_injective`,
  `VariablyScaledKernel.norm_vskScalarGraph_sub_sq`.
* `VariablyScaledKernel.radialKernel`, `VariablyScaledKernel.radialKernelOn`,
  `VariablyScaledKernel.abs_apply_le_sqrt_mul_self_of_posSemidef`,
  `VariablyScaledKernel.abs_apply_le_of_posSemidef_of_diag_eq`,
  `VariablyScaledKernel.collocMatrix`, `VariablyScaledKernel.collocMatrix_posDef`,
  `VariablyScaledKernel.collocMatrix_isUnit`, `VariablyScaledKernel.collocMatrix_inv_posDef`,
  `VariablyScaledKernel.interpCoeffs`, `VariablyScaledKernel.eq_interpCoeffs_iff`,
  `VariablyScaledKernel.kernelInterpolant`, `VariablyScaledKernel.kernelInterpolant_apply_node`,
  `VariablyScaledKernel.kernelInterpolant_eq_nodalForm`, `VariablyScaledKernel.rieszRep`,
  `VariablyScaledKernel.posDef_rieszRep_gramMatrix`,
  `VariablyScaledKernel.existsUnique_mem_span_rieszRep_apply_eq`.
* `VariablyScaledKernel.vskKernel`, `VariablyScaledKernel.vskScalarKernel`,
  `VariablyScaledKernel.vskScalarKernel_eq_vskKernel`,
  `VariablyScaledKernel.vskKernel_isStrictlyPosDef`,
  `VariablyScaledKernel.vskScalarKernel_isStrictlyPosDef`,
  `VariablyScaledKernel.vskCollocMatrix`, `VariablyScaledKernel.vskCoeffs`,
  `VariablyScaledKernel.vskInterpolant`, `VariablyScaledKernel.vskScalarCollocMatrix`,
  `VariablyScaledKernel.vskScalarCoeffs`, `VariablyScaledKernel.vskScalarInterpolant`,
  `VariablyScaledKernel.vskInterpolant_eq_augmented_kernelInterpolant`,
  `VariablyScaledKernel.vskScalarInterpolant_grid_eq`,
  `VariablyScaledKernel.vskNativeSpaceIsometryEquiv`,
  `VariablyScaledKernel.vskKolmogorovPullbackEquiv`,
  `VariablyScaledKernel.continuous_vskKernel`, `VariablyScaledKernel.continuous_vskInterpolant`,
  `VariablyScaledKernel.not_continuous_vskScalarKernel_gaussian_step`,
  `VariablyScaledKernel.discontinuity_locus_vskScalarInterpolant_gaussian_step`.

## Source correspondence

Corresponds to `arXiv:2407.10651v3` (declarations live in
`Papers.arxiv_2407_10651.VariablyScaledKernel`):
- Section 2 (Eqs. (1)–(2)):
  `radialKernel`, `radialKernelOn`, `collocMatrix`, `interpCoeffs`, `eq_interpCoeffs_iff`,
  `kernelInterpolant`, `kernelInterpolant_apply_node`, `kernelInterpolant_eq_nodalForm`,
  `rieszRep`, `posDef_rieszRep_gramMatrix`, `existsUnique_mem_span_rieszRep_apply_eq`.
- Section 3 (Eqs. (3)–(6)):
  `AugSpace`, `augSpaceEquiv`, `norm_augSpace_sub_sq`, `augDomain`, `scalarToEuclid1`,
  `vskGraph`, `vskScalarGraph`, `norm_vskScalarGraph_sub_sq`, `vskKernel`, `vskScalarKernel`,
  `vskKernel_isStrictlyPosDef`, `vskScalarKernel_isStrictlyPosDef`, `vskCollocMatrix`,
  `vskCoeffs`, `vskInterpolant`, `vskScalarCollocMatrix`, `vskScalarCoeffs`,
  `vskScalarInterpolant`, `vskInterpolant_eq_augmented_kernelInterpolant`,
  `vskScalarInterpolant_grid_eq`.
- Native-space isometry (Bozzini et al., 2015, Theorem 2):
  `vskNativeSpaceIsometryEquiv`, `vskNativeSpaceIsometryEquiv_apply`,
  `vskKolmogorovPullbackEquiv`, `vskKolmogorovPullbackEquiv_apply`.
- Remark 3.1:
  `continuous_vskKernel`, `continuous_vskInterpolant`, `continuous_vskScalarKernel`,
  `continuous_vskScalarInterpolant`, `not_continuous_vskScalarKernel_gaussian_step`,
  `not_continuous_vskScalarInterpolant_gaussian_step`,
  `discontinuity_locus_vskScalarKernel_gaussian_step`,
  `discontinuity_locus_vskScalarInterpolant_gaussian_step`.
-/

@[expose] public section

open Matrix Set Function Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2407_10651.VariablyScaledKernel

/-! ### 1. Euclidean Domains and Feature Augmentation -/

/-- The augmented Euclidean space $\mathbb{R}^d \times \mathbb{R}^m$ equipped with the $\ell^2$
product norm and inner product. -/
abbrev AugSpace (d m : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))

/-- Linear isometry equivalence identifying `AugSpace d m` with `EuclideanSpace ℝ (Fin (d + m))`
by concatenating coordinates via `Fin.addCases`. -/
noncomputable def augSpaceEquiv (d m : ℕ) :
    AugSpace d m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + m)) where
  toFun p := WithLp.toLp 2 (Fin.addCases (fun i ↦ p.ofLp.1 i) (fun j ↦ p.ofLp.2 j))
  invFun w := WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ w (Fin.castAdd m i)),
     WithLp.toLp 2 (fun j ↦ w (Fin.natAdd d j)))
  map_add' p q := by ext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp
  map_smul' c p := by ext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp
  left_inv p := by
    apply WithLp.ofLp_injective; refine Prod.ext ?_ ?_ <;> ext i <;> simp
  right_inv w := by ext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add, WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp

@[simp, grind =]
theorem augSpaceEquiv_apply (d m : ℕ) (p : AugSpace d m) (k : Fin (d + m)) :
    augSpaceEquiv d m p k = Fin.addCases (fun i ↦ p.ofLp.1 i) (fun j ↦ p.ofLp.2 j) k := rfl

@[simp, grind =]
theorem augSpaceEquiv_symm_apply (d m : ℕ) (w : EuclideanSpace ℝ (Fin (d + m))) :
    (augSpaceEquiv d m).symm w =
      WithLp.toLp 2
        (WithLp.toLp 2 (fun i ↦ w (Fin.castAdd m i)),
         WithLp.toLp 2 (fun j ↦ w (Fin.natAdd d j))) := rfl

/-- Squared-distance Pythagorean identity in `AugSpace d m`:
$\|(x, u) - (z, v)\|_2^2 = \|x - z\|_2^2 + \|u - v\|_2^2$. -/
theorem norm_augSpace_sub_sq {d m : ℕ} (x z : EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin m)) :
    ‖(WithLp.toLp 2 (x, u) : AugSpace d m) - WithLp.toLp 2 (z, v)‖ ^ 2 =
      ‖x - z‖ ^ 2 + ‖u - v‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- Augmented product domain $\tilde{\Omega} = \Omega \times \Sigma \subseteq \mathbb{R}^d \times
\mathbb{R}^m$ inside `AugSpace d m`. -/
def augDomain {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (S : Set (EuclideanSpace ℝ (Fin m))) : Set (AugSpace d m) :=
  {p | p.ofLp.1 ∈ Ω ∧ p.ofLp.2 ∈ S}

/-- Definitional unfolding of `augDomain`. -/
theorem augDomain_def {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (S : Set (EuclideanSpace ℝ (Fin m))) :
    augDomain Ω S = {p | p.ofLp.1 ∈ Ω ∧ p.ofLp.2 ∈ S} := rfl

@[simp, grind =]
theorem mem_augDomain_iff {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin m))} {p : AugSpace d m} :
    p ∈ augDomain Ω S ↔ p.ofLp.1 ∈ Ω ∧ p.ofLp.2 ∈ S := Iff.rfl

/-- First-coordinate projection $\tilde{\Omega} = \Omega \times \Sigma \to \Omega$ sending an
augmented domain point $(x, u)$ to $x \in \Omega$. -/
def augProj {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin m))} (u : augDomain Ω S) : Ω :=
  ⟨u.1.ofLp.1, (mem_augDomain_iff.mp u.2).1⟩

/-- Definitional unfolding of `augProj`. -/
theorem augProj_def {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin m))} (u : augDomain Ω S) :
    augProj u = ⟨u.1.ofLp.1, (mem_augDomain_iff.mp u.2).1⟩ := rfl

@[simp, grind =]
theorem coe_augProj {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin m))} (u : augDomain Ω S) :
    (augProj u : EuclideanSpace ℝ (Fin d)) = u.1.ofLp.1 := rfl

/-- Linear isometry equivalence identifying $\mathbb{R}$ with the $1$-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def scalarToEuclid1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun c := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ c)
  invFun v := v 0
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  left_inv _ := by simp
  right_inv v := by ext i; rw [Subsingleton.elim i 0]; simp
  norm_map' c := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs, sq_abs]; simp

/-- Definitional unfolding of `scalarToEuclid1`. -/
theorem scalarToEuclid1_def (c : ℝ) :
    scalarToEuclid1 c = (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ c) := rfl

@[simp, grind =]
theorem scalarToEuclid1_apply (c : ℝ) (i : Fin 1) : scalarToEuclid1 c i = c := rfl

@[simp, grind =]
theorem scalarToEuclid1_symm_apply (v : EuclideanSpace ℝ (Fin 1)) :
    scalarToEuclid1.symm v = v 0 := rfl

/-- The Euclidean norm of `scalarToEuclid1 c` equals $|c|$. -/
theorem norm_scalarToEuclid1 (c : ℝ) : ‖scalarToEuclid1 c‖ = |c| := by simp

/-- Distance preservation for `scalarToEuclid1`: $\|c_1 - c_2\|_{\mathbb{R}^1} = |c_1 - c_2|$. -/
theorem norm_scalarToEuclid1_sub (c₁ c₂ : ℝ) :
    ‖scalarToEuclid1 c₁ - scalarToEuclid1 c₂‖ = |c₁ - c₂| := by
  rw [← map_sub, norm_scalarToEuclid1]

section AugGraph

variable {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {S : Set (EuclideanSpace ℝ (Fin m))}

/-- Feature-augmentation graph map $\Omega \to \tilde{\Omega}$ sending $x \in \Omega$ to
$\tilde{x} = (x, \bar{f}(x)) \in \Omega \times \Sigma$. -/
def vskGraph (fBar : Ω → S) (x : Ω) : augDomain Ω S :=
  ⟨WithLp.toLp 2 (x.1, (fBar x).1), x.2, (fBar x).2⟩

/-- Definitional unfolding of `vskGraph`. -/
theorem vskGraph_def (fBar : Ω → S) (x : Ω) :
    vskGraph fBar x = ⟨WithLp.toLp 2 (x.1, (fBar x).1), x.2, (fBar x).2⟩ := rfl

@[simp, grind =]
theorem coe_vskGraph (fBar : Ω → S) (x : Ω) :
    (vskGraph fBar x : AugSpace d m) = WithLp.toLp 2 (x.1, (fBar x).1) := rfl

@[simp, grind =]
theorem augProj_vskGraph (fBar : Ω → S) (x : Ω) : augProj (vskGraph fBar x) = x := rfl

/-- The feature-augmentation graph map `vskGraph fBar` is injective for every scaling function
`fBar`. -/
theorem vskGraph_injective (fBar : Ω → S) : Function.Injective (vskGraph fBar) := fun _ _ hxz ↦
  Subtype.ext (congrArg WithLp.fst (congrArg Subtype.val hxz))

/-- Squared Euclidean distance between augmented graph points in `AugSpace d m`. -/
theorem norm_vskGraph_sub_sq (fBar : Ω → S) (x z : Ω) :
    ‖(vskGraph fBar x).1 - (vskGraph fBar z).1‖ ^ 2 =
      ‖x.1 - z.1‖ ^ 2 + ‖(fBar x).1 - (fBar z).1‖ ^ 2 :=
  norm_augSpace_sub_sq x.1 z.1 (fBar x).1 (fBar z).1

/-- Continuity of `vskGraph fBar` whenever the scaling function `fBar` is continuous. -/
theorem continuous_vskGraph {fBar : Ω → S} (hfBar : Continuous fBar) :
    Continuous (vskGraph fBar) := by
  refine Continuous.subtype_mk ?_ _
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).symm
  exact L.continuous.comp (continuous_subtype_val.prodMk (continuous_subtype_val.comp hfBar))

end AugGraph

section ScalarAugGraph

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Scalar ($m = 1$, $\Sigma = \mathbb{R}$) feature-augmentation graph map sending $x \in \Omega$
to $(x, \bar{f}(x)) \in \Omega \times \mathbb{R}^1$. -/
noncomputable def vskScalarGraph (fBar : Ω → ℝ) (x : Ω) : augDomain (m := 1) Ω Set.univ :=
  ⟨WithLp.toLp 2 (x.1, scalarToEuclid1 (fBar x)), x.2, trivial⟩

/-- Definitional unfolding of `vskScalarGraph`. -/
theorem vskScalarGraph_def (fBar : Ω → ℝ) (x : Ω) :
    vskScalarGraph fBar x = ⟨WithLp.toLp 2 (x.1, scalarToEuclid1 (fBar x)), x.2, trivial⟩ := rfl

@[simp, grind =]
theorem coe_vskScalarGraph (fBar : Ω → ℝ) (x : Ω) :
    (vskScalarGraph fBar x : AugSpace d 1) = WithLp.toLp 2 (x.1, scalarToEuclid1 (fBar x)) := rfl

@[simp, grind =]
theorem augProj_vskScalarGraph (fBar : Ω → ℝ) (x : Ω) :
    augProj (vskScalarGraph fBar x) = x := rfl

/-- `vskScalarGraph` agrees with `vskGraph` along `scalarToEuclid1`. -/
theorem vskScalarGraph_eq_vskGraph (fBar : Ω → ℝ) :
    vskScalarGraph fBar =
      vskGraph (S := (Set.univ : Set (EuclideanSpace ℝ (Fin 1))))
        (fun x ↦ ⟨scalarToEuclid1 (fBar x), trivial⟩) := rfl

/-- The scalar feature-augmentation graph map `vskScalarGraph fBar` is injective for every
`fBar : Ω → ℝ`. -/
theorem vskScalarGraph_injective (fBar : Ω → ℝ) : Function.Injective (vskScalarGraph fBar) := by
  rw [vskScalarGraph_eq_vskGraph]; exact vskGraph_injective _

/-- Squared Euclidean distance between scalar-augmented graph points:
$\|\tilde{x} - \tilde{z}\|_2^2 = \|x - z\|_2^2 + (\bar{f}(x) - \bar{f}(z))^2$. -/
theorem norm_vskScalarGraph_sub_sq (fBar : Ω → ℝ) (x z : Ω) :
    ‖(vskScalarGraph fBar x).1 - (vskScalarGraph fBar z).1‖ ^ 2 =
      ‖x.1 - z.1‖ ^ 2 + (fBar x - fBar z) ^ 2 := by
  rw [vskScalarGraph_eq_vskGraph, norm_vskGraph_sub_sq, norm_scalarToEuclid1_sub, sq_abs]

/-- Continuity of `vskScalarGraph fBar` whenever `fBar : Ω → ℝ` is continuous. -/
theorem continuous_vskScalarGraph {fBar : Ω → ℝ} (hfBar : Continuous fBar) :
    Continuous (vskScalarGraph fBar) := by
  rw [vskScalarGraph_eq_vskGraph]
  exact continuous_vskGraph ((scalarToEuclid1.continuous.comp hfBar).subtype_mk fun _ ↦ trivial)

end ScalarAugGraph

/-! ### 2. Radial Kernels and Standard Scattered-Data Interpolation -/

section RadialKernels

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Radial kernel $\kappa_\varepsilon(x, z) = \phi(\varepsilon \|x - z\|)$ associated with a
radial basis profile $\phi : \mathbb{R} \to \mathbb{R}$ and shape parameter $\varepsilon \in
\mathbb{R}$. -/
def radialKernel (ϕ : ℝ → ℝ) (ε : ℝ) (x z : E) : ℝ := ϕ (ε * ‖x - z‖)

/-- Definitional unfolding of `radialKernel`. -/
theorem radialKernel_def (ϕ : ℝ → ℝ) (ε : ℝ) (x z : E) :
    radialKernel ϕ ε x z = ϕ (ε * ‖x - z‖) := rfl

@[simp, grind =]
theorem radialKernel_self (ϕ : ℝ → ℝ) (ε : ℝ) (x : E) :
    radialKernel ϕ ε x x = ϕ 0 := by simp [radialKernel]

/-- Every radial kernel is symmetric. -/
theorem radialKernel_symm (ϕ : ℝ → ℝ) (ε : ℝ) (x z : E) :
    radialKernel ϕ ε x z = radialKernel ϕ ε z x := by
  rw [radialKernel, radialKernel, norm_sub_rev]

/-- Joint continuity of `radialKernel ϕ ε` on $E \times E$ when $\phi$ is continuous. -/
theorem continuous_radialKernel {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ) (ε : ℝ) :
    Continuous (Function.uncurry (radialKernel ϕ ε (E := E))) :=
  hϕ.comp (continuous_const.mul (continuous_fst.sub continuous_snd).norm)

/-- Restriction of `radialKernel ϕ ε` to a subset $S \subseteq E$. -/
def radialKernelOn (S : Set E) (ϕ : ℝ → ℝ) (ε : ℝ) (x z : S) : ℝ :=
  radialKernel ϕ ε x.1 z.1

/-- Definitional unfolding of `radialKernelOn`. -/
theorem radialKernelOn_def (S : Set E) (ϕ : ℝ → ℝ) (ε : ℝ) (x z : S) :
    radialKernelOn S ϕ ε x z = radialKernel ϕ ε x.1 z.1 := rfl

@[simp, grind =]
theorem radialKernelOn_apply (S : Set E) (ϕ : ℝ → ℝ) (ε : ℝ) (x z : S) :
    radialKernelOn S ϕ ε x z = radialKernel ϕ ε x.1 z.1 := rfl

/-- Symmetry of `radialKernelOn`. -/
theorem radialKernelOn_symm (S : Set E) (ϕ : ℝ → ℝ) (ε : ℝ) (x z : S) :
    radialKernelOn S ϕ ε x z = radialKernelOn S ϕ ε z x :=
  radialKernel_symm ϕ ε x.1 z.1

/-- Joint continuity of `radialKernelOn S ϕ ε` when $\phi$ is continuous. -/
theorem continuous_radialKernelOn (S : Set E) {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ) (ε : ℝ) :
    Continuous (Function.uncurry (radialKernelOn S ϕ ε)) :=
  (continuous_radialKernel hϕ ε).comp
    (continuous_subtype_val.prodMap continuous_subtype_val)

end RadialKernels

section DiagonalCauchySchwarz

/-- Diagonal Cauchy--Schwarz inequality for positive-semidefinite real kernels:
$|\kappa(x, z)| \le \sqrt{\kappa(x, x)\,\kappa(z, z)}$. -/
theorem abs_apply_le_sqrt_mul_self_of_posSemidef {X : Type*} {κ : X → X → ℝ}
    (hκ : Matrix.PosSemidef κ) (x z : X) :
    |κ x z| ≤ √(κ x x * κ z z) := by
  have hx0 : 0 ≤ κ x x := hκ.diag_nonneg
  have hnorm_x : ‖hκ.kolmogorovFeature x‖ = √(κ x x) := by
    rw [← Real.sqrt_sq (norm_nonneg (hκ.kolmogorovFeature x)), hκ.norm_kolmogorovFeature_sq]; rfl
  have hnorm_z : ‖hκ.kolmogorovFeature z‖ = √(κ z z) := by
    rw [← Real.sqrt_sq (norm_nonneg (hκ.kolmogorovFeature z)), hκ.norm_kolmogorovFeature_sq]; rfl
  calc
    |κ x z| = |⟪hκ.kolmogorovFeature x, hκ.kolmogorovFeature z⟫_ℝ| := by
      rw [hκ.inner_kolmogorovFeature]
    _ ≤ ‖hκ.kolmogorovFeature x‖ * ‖hκ.kolmogorovFeature z‖ := abs_real_inner_le_norm _ _
    _ = √(κ x x) * √(κ z z) := by rw [hnorm_x, hnorm_z]
    _ = √(κ x x * κ z z) := (Real.sqrt_mul hx0 (κ z z)).symm

/-- Any positive-semidefinite real kernel with constant diagonal $\kappa(x, x) = c$ satisfies
$|\kappa(x, z)| \le c$ everywhere. -/
theorem abs_apply_le_of_posSemidef_of_diag_eq {X : Type*} {κ : X → X → ℝ} {c : ℝ}
    (hκ : Matrix.PosSemidef κ) (hdiag : ∀ x, κ x x = c) (x z : X) :
    |κ x z| ≤ c := by
  have hc : 0 ≤ c := hdiag x ▸ hκ.diag_nonneg
  calc
    |κ x z| ≤ √(κ x x * κ z z) := abs_apply_le_sqrt_mul_self_of_posSemidef hκ x z
    _ = √(c ^ 2) := by rw [hdiag x, hdiag z, sq]
    _ = c := Real.sqrt_sq hc

/-- Every positive-semidefinite radial kernel satisfies $|\kappa_\varepsilon(x, z)| \le \phi(0)$. -/
theorem abs_radialKernel_le_self_of_posSemidef {E : Type*} [SeminormedAddCommGroup E]
    {ϕ : ℝ → ℝ} {ε : ℝ} (hκ : Matrix.PosSemidef (radialKernel ϕ ε (E := E))) (x z : E) :
    |radialKernel ϕ ε x z| ≤ ϕ 0 :=
  abs_apply_le_of_posSemidef_of_diag_eq hκ (radialKernel_self ϕ ε) x z

end DiagonalCauchySchwarz

section StandardInterpolation

variable {X : Type*}

/-- The $n \times n$ kernel collocation (interpolation) matrix $\mathsf{K}_{ik} = \kappa(x_i, x_k)$
at nodes $x : \mathrm{Fin}\,n \to X$. -/
def collocMatrix (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ κ (x i) (x k)

/-- Definitional unfolding of `collocMatrix`. -/
theorem collocMatrix_def (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) :
    collocMatrix κ x = Matrix.of fun i k ↦ κ (x i) (x k) := rfl

@[simp, grind =]
theorem collocMatrix_apply (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (i k : Fin n) :
    collocMatrix κ x i k = κ (x i) (x k) := rfl

/-- Symmetry of `collocMatrix` when $\kappa$ is symmetric. -/
theorem collocMatrix_isSymm {κ : X → X → ℝ} (hsymm : ∀ u v, κ u v = κ v u) {n : ℕ}
    (x : Fin n → X) : (collocMatrix κ x).IsSymm := by
  ext i k; simp [hsymm (x k) (x i)]

/-- For a strictly positive-definite kernel $\kappa$ and pairwise distinct nodes $x$, the
collocation matrix `collocMatrix κ x` is positive definite. -/
theorem collocMatrix_posDef {κ : X → X → ℝ} (hκ : Matrix.IsStrictlyPosDef κ) {n : ℕ}
    {x : Fin n → X} (hx : Function.Injective x) :
    (collocMatrix κ x).PosDef :=
  hκ.posDef_submatrix hx

/-- For a strictly positive-definite kernel $\kappa$ and pairwise distinct nodes $x$, the
collocation matrix `collocMatrix κ x` is invertible. -/
theorem collocMatrix_isUnit {κ : X → X → ℝ} (hκ : Matrix.IsStrictlyPosDef κ) {n : ℕ}
    {x : Fin n → X} (hx : Function.Injective x) :
    IsUnit (collocMatrix κ x) :=
  (collocMatrix_posDef hκ hx).isUnit

/-- For a strictly positive-definite kernel $\kappa$ and pairwise distinct nodes $x$, the inverse
collocation matrix `(collocMatrix κ x)⁻¹` is positive definite. -/
theorem collocMatrix_inv_posDef {κ : X → X → ℝ} (hκ : Matrix.IsStrictlyPosDef κ) {n : ℕ}
    {x : Fin n → X} (hx : Function.Injective x) :
    (collocMatrix κ x)⁻¹.PosDef :=
  (collocMatrix_posDef hκ hx).inv

/-- Nonnegativity of the quadratic form $v^{\mathsf{T}} \mathsf{K}^{-1} v \ge 0$ for a strictly
positive-definite kernel on distinct nodes. -/
theorem dotProduct_collocMatrix_inv_mulVec_nonneg {κ : X → X → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) {n : ℕ} {x : Fin n → X} (hx : Function.Injective x)
    (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ ((collocMatrix κ x)⁻¹ *ᵥ v) := by
  simpa using (collocMatrix_inv_posDef hκ hx).posSemidef.dotProduct_mulVec_nonneg v

/-- Strict positivity of the quadratic form $v^{\mathsf{T}} \mathsf{K}^{-1} v > 0$ for nonzero $v$
and a strictly positive-definite kernel on distinct nodes. -/
theorem dotProduct_collocMatrix_inv_mulVec_pos {κ : X → X → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) {n : ℕ} {x : Fin n → X} (hx : Function.Injective x)
    {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ ((collocMatrix κ x)⁻¹ *ᵥ v) := by
  simpa using (collocMatrix_inv_posDef hκ hx).dotProduct_mulVec_pos hv

/-- Right inverse identity $\mathsf{K}\,\mathsf{K}^{-1} = I$ for `collocMatrix`. -/
theorem collocMatrix_mul_inv {κ : X → X → ℝ} (hκ : Matrix.IsStrictlyPosDef κ) {n : ℕ}
    {x : Fin n → X} (hx : Function.Injective x) :
    collocMatrix κ x * (collocMatrix κ x)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (collocMatrix_posDef hκ hx).det_pos.ne')

/-- Left inverse identity $\mathsf{K}^{-1}\mathsf{K} = I$ for `collocMatrix`. -/
theorem collocMatrix_inv_mul {κ : X → X → ℝ} (hκ : Matrix.IsStrictlyPosDef κ) {n : ℕ}
    {x : Fin n → X} (hx : Function.Injective x) :
    (collocMatrix κ x)⁻¹ * collocMatrix κ x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (collocMatrix_posDef hκ hx).det_pos.ne')

/-- Symmetry of `collocMatrix` for any strictly positive-definite kernel. -/
theorem collocMatrix_transpose_of_isStrictlyPosDef {κ : X → X → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) {n : ℕ} (x : Fin n → X) :
    (collocMatrix κ x)ᵀ = collocMatrix κ x :=
  (Matrix.isHermitian_iff_isSymm.mp (hκ.isHermitian.submatrix x)).eq

/-- Symmetry of `(collocMatrix κ x)⁻¹` for a strictly positive-definite kernel on distinct
nodes. -/
theorem collocMatrix_inv_transpose_of_isStrictlyPosDef {κ : X → X → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) {n : ℕ} {x : Fin n → X} (hx : Function.Injective x) :
    ((collocMatrix κ x)⁻¹)ᵀ = (collocMatrix κ x)⁻¹ :=
  (Matrix.isHermitian_iff_isSymm.mp (collocMatrix_inv_posDef hκ hx).isHermitian).eq

/-- Scattered-data interpolation coefficient vector $\boldsymbol{c} = \mathsf{K}^{-1}
\boldsymbol{f}$ at nodes $x : \mathrm{Fin}\,n \to X$. -/
noncomputable def interpCoeffs (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (f : X → ℝ) :
    Fin n → ℝ :=
  (collocMatrix κ x)⁻¹ *ᵥ (fun i ↦ f (x i))

/-- Definitional unfolding of `interpCoeffs`. -/
theorem interpCoeffs_def (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (f : X → ℝ) :
    interpCoeffs κ x f = (collocMatrix κ x)⁻¹ *ᵥ (fun i ↦ f (x i)) := rfl

/-- Under strict positive definiteness and distinct nodes, `interpCoeffs κ x f` solves the linear
collocation system $\mathsf{K}\boldsymbol{c} = \boldsymbol{f}$. -/
theorem collocMatrix_mulVec_interpCoeffs {κ : X → X → ℝ} (hκ : Matrix.IsStrictlyPosDef κ)
    {n : ℕ} {x : Fin n → X} (hx : Function.Injective x) (f : X → ℝ) :
    collocMatrix κ x *ᵥ interpCoeffs κ x f = fun i ↦ f (x i) := by
  rw [interpCoeffs, Matrix.mulVec_mulVec, collocMatrix_mul_inv hκ hx, Matrix.one_mulVec]

/-- Unique characterization of `interpCoeffs κ x f` as the solution of $\mathsf{K}\boldsymbol{c} =
\boldsymbol{f}$. -/
theorem eq_interpCoeffs_iff {κ : X → X → ℝ} (hκ : Matrix.IsStrictlyPosDef κ) {n : ℕ}
    {x : Fin n → X} (hx : Function.Injective x) (f : X → ℝ) (c : Fin n → ℝ) :
    c = interpCoeffs κ x f ↔ collocMatrix κ x *ᵥ c = fun i ↦ f (x i) := by
  refine ⟨fun hc ↦ hc ▸ collocMatrix_mulVec_interpCoeffs hκ hx f, fun hsys ↦ ?_⟩
  rw [interpCoeffs, ← hsys, Matrix.mulVec_mulVec, collocMatrix_inv_mul hκ hx, Matrix.one_mulVec]

/-- Unique solvability of the collocation linear system $\mathsf{K}\boldsymbol{c} =
\boldsymbol{f}$. -/
theorem existsUnique_collocMatrix_mulVec_eq {κ : X → X → ℝ} (hκ : Matrix.IsStrictlyPosDef κ)
    {n : ℕ} {x : Fin n → X} (hx : Function.Injective x) (f : X → ℝ) :
    ∃! c : Fin n → ℝ, collocMatrix κ x *ᵥ c = fun i ↦ f (x i) :=
  ⟨interpCoeffs κ x f, collocMatrix_mulVec_interpCoeffs hκ hx f,
    fun _ hc ↦ (eq_interpCoeffs_iff hκ hx f _).mpr hc⟩

@[simp, grind =]
theorem interpCoeffs_zero (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) :
    interpCoeffs κ x (0 : X → ℝ) = 0 :=
  Matrix.mulVec_zero (collocMatrix κ x)⁻¹

/-- Additivity of `interpCoeffs` in the target function $f$. -/
theorem interpCoeffs_add (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (f g : X → ℝ) :
    interpCoeffs κ x (f + g) = interpCoeffs κ x f + interpCoeffs κ x g :=
  Matrix.mulVec_add (collocMatrix κ x)⁻¹ (fun i ↦ f (x i)) (fun i ↦ g (x i))

/-- Subtraction linearity of `interpCoeffs` in the target function $f$. -/
theorem interpCoeffs_sub (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (f g : X → ℝ) :
    interpCoeffs κ x (f - g) = interpCoeffs κ x f - interpCoeffs κ x g :=
  Matrix.mulVec_sub (collocMatrix κ x)⁻¹ (fun i ↦ f (x i)) (fun i ↦ g (x i))

/-- Scalar homogeneity of `interpCoeffs` in the target function $f$. -/
theorem interpCoeffs_smul (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (a : ℝ) (f : X → ℝ) :
    interpCoeffs κ x (a • f) = a • interpCoeffs κ x f :=
  Matrix.mulVec_smul (collocMatrix κ x)⁻¹ a (fun i ↦ f (x i))

/-- `interpCoeffs` depends on $f$ only through its nodal values $f(x_i)$. -/
theorem interpCoeffs_congr (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) {f g : X → ℝ}
    (hfg : ∀ i, f (x i) = g (x i)) : interpCoeffs κ x f = interpCoeffs κ x g := by
  rw [interpCoeffs, interpCoeffs, funext hfg]

/-- Scattered-data kernel interpolant $P_f(z) = \sum_{k=0}^{n-1} c_k \kappa(z, x_k)$ associated
with kernel $\kappa$, nodes $x$, and target function $f$. -/
noncomputable def kernelInterpolant (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (f : X → ℝ)
    (z : X) : ℝ :=
  ∑ k : Fin n, interpCoeffs κ x f k * κ z (x k)

/-- Definitional unfolding of `kernelInterpolant`. -/
theorem kernelInterpolant_def (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (f : X → ℝ) (z : X) :
    kernelInterpolant κ x f z = ∑ k : Fin n, interpCoeffs κ x f k * κ z (x k) := rfl

/-- Exact nodal interpolation $P_f(x_i) = f(x_i)$ for a strictly positive-definite kernel on
pairwise distinct nodes. -/
@[simp]
theorem kernelInterpolant_apply_node {κ : X → X → ℝ} (hκ : Matrix.IsStrictlyPosDef κ)
    {n : ℕ} {x : Fin n → X} (hx : Function.Injective x) (f : X → ℝ) (i : Fin n) :
    kernelInterpolant κ x f (x i) = f (x i) := by
  calc
    kernelInterpolant κ x f (x i)
      = ∑ k : Fin n, collocMatrix κ x i k * interpCoeffs κ x f k :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    _ = (collocMatrix κ x *ᵥ interpCoeffs κ x f) i := rfl
    _ = f (x i) := congrFun (collocMatrix_mulVec_interpCoeffs hκ hx f) i

/-- Nodal vector representation $P_f(z) = \boldsymbol{\kappa}(z)^{\mathsf{T}} \mathsf{K}^{-1}
\boldsymbol{f}$ of the kernel interpolant. -/
theorem kernelInterpolant_eq_nodalForm (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (f : X → ℝ)
    (z : X) :
    kernelInterpolant κ x f z =
      dotProduct (fun k ↦ κ z (x k)) ((collocMatrix κ x)⁻¹ *ᵥ (fun i ↦ f (x i))) := by
  simp only [kernelInterpolant, interpCoeffs, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

@[simp, grind =]
theorem kernelInterpolant_zero (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) :
    kernelInterpolant κ x (0 : X → ℝ) = 0 := by ext z; simp [kernelInterpolant]

/-- Additivity of `kernelInterpolant` in the target function $f$. -/
theorem kernelInterpolant_add (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (f g : X → ℝ) :
    kernelInterpolant κ x (f + g) = kernelInterpolant κ x f + kernelInterpolant κ x g := by
  ext z; simp [kernelInterpolant, interpCoeffs_add, add_mul, Finset.sum_add_distrib]

/-- Subtraction linearity of `kernelInterpolant` in the target function $f$. -/
theorem kernelInterpolant_sub (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (f g : X → ℝ) :
    kernelInterpolant κ x (f - g) = kernelInterpolant κ x f - kernelInterpolant κ x g := by
  ext z; simp [kernelInterpolant, interpCoeffs_sub, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `kernelInterpolant` in the target function $f$. -/
theorem kernelInterpolant_smul (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) (a : ℝ) (f : X → ℝ) :
    kernelInterpolant κ x (a • f) = a • kernelInterpolant κ x f := by
  ext z; simp [kernelInterpolant, interpCoeffs_smul, Finset.mul_sum, mul_assoc]

/-- `kernelInterpolant` depends on $f$ only through its nodal values $f(x_i)$. -/
theorem kernelInterpolant_congr (κ : X → X → ℝ) {n : ℕ} (x : Fin n → X) {f g : X → ℝ}
    (hfg : ∀ i, f (x i) = g (x i)) : kernelInterpolant κ x f = kernelInterpolant κ x g := by
  ext z; simp [kernelInterpolant, interpCoeffs_congr κ x hfg]

end StandardInterpolation

section FunctionalInterpolation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Riesz representer in $H$ of the $i$-th continuous linear functional $\chi_i \in H^*$. -/
noncomputable def rieszRep {n : ℕ} (χ : Fin n → (H →L[ℝ] ℝ)) (i : Fin n) : H :=
  (InnerProductSpace.toDual ℝ H).symm (χ i)

/-- Definitional unfolding of `rieszRep`. -/
theorem rieszRep_def {n : ℕ} (χ : Fin n → (H →L[ℝ] ℝ)) (i : Fin n) :
    rieszRep χ i = (InnerProductSpace.toDual ℝ H).symm (χ i) := rfl

@[simp, grind =]
theorem inner_rieszRep_left {n : ℕ} (χ : Fin n → (H →L[ℝ] ℝ)) (i : Fin n) (p : H) :
    ⟪rieszRep χ i, p⟫_ℝ = χ i p := by simp [rieszRep]

@[simp, grind =]
theorem inner_rieszRep_right {n : ℕ} (χ : Fin n → (H →L[ℝ] ℝ)) (i : Fin n) (p : H) :
    ⟪p, rieszRep χ i⟫_ℝ = χ i p := by rw [real_inner_comm, inner_rieszRep_left]

/-- Linearly independent continuous linear functionals $\chi_1, \dots, \chi_n \in H^*$ have
linearly independent Riesz representers in $H$. -/
theorem linearIndependent_rieszRep {n : ℕ} {χ : Fin n → (H →L[ℝ] ℝ)}
    (hχ : LinearIndependent ℝ χ) : LinearIndependent ℝ (rieszRep χ) := by
  rw [Fintype.linearIndependent_iff] at hχ ⊢
  intro c hc; apply hχ c
  simpa [rieszRep, map_sum, map_smul] using congrArg (InnerProductSpace.toDual ℝ H) hc

/-- For linearly independent continuous linear functionals $\chi_1, \dots, \chi_n$ on a real
Hilbert space $H$, the Gram matrix $(\langle r_i, r_k \rangle_H)_{i,k}$ of their Riesz representers
is positive definite. -/
theorem posDef_rieszRep_gramMatrix {n : ℕ} {χ : Fin n → (H →L[ℝ] ℝ)}
    (hχ : LinearIndependent ℝ χ) :
    (Matrix.of fun i k ↦ ⟪rieszRep χ i, rieszRep χ k⟫_ℝ).PosDef := by
  have hli := linearIndependent_rieszRep hχ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc ↦ ?_
  · ext i k; simp only [conjTranspose_apply, of_apply, star_trivial]; exact real_inner_comm _ _
  · have hsum_ne : ∑ i : Fin n, c i • rieszRep χ i ≠ 0 := fun h0 ↦
      hc (funext (Fintype.linearIndependent_iff.mp hli c h0))
    have hquad : star c ⬝ᵥ ((Matrix.of fun i k ↦ ⟪rieszRep χ i, rieszRep χ k⟫_ℝ) *ᵥ c) =
        ‖∑ i : Fin n, c i • rieszRep χ i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [dotProduct, mulVec, of_apply, Pi.star_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [hquad]
    exact sq_pos_of_pos (norm_pos_iff.mpr hsum_ne)

/-- **Generalized functional interpolation**: for linearly independent continuous linear
functionals $\chi_1, \dots, \chi_n \in H^*$ on a real Hilbert space $H$ and any $f \in H$, there
exists a unique $p \in \mathrm{span}_{\mathbb{R}}\{r_1, \dots, r_n\}$ satisfying $\chi_i(p) =
\chi_i(f)$ for all $i$. -/
theorem existsUnique_mem_span_rieszRep_apply_eq {n : ℕ} {χ : Fin n → (H →L[ℝ] ℝ)}
    (hχ : LinearIndependent ℝ χ) (f : H) :
    ∃! p ∈ Submodule.span ℝ (Set.range (rieszRep χ)), ∀ i, χ i p = χ i f := by
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ ⟪rieszRep χ i, rieszRep χ k⟫_ℝ
  have hG : G.PosDef := posDef_rieszRep_gramMatrix hχ
  have hG_inv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  let c : Fin n → ℝ := G⁻¹ *ᵥ (fun i ↦ χ i f)
  let p : H := ∑ k : Fin n, c k • rieszRep χ k
  have hp_mem : p ∈ Submodule.span ℝ (Set.range (rieszRep χ)) :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hp_interp : ∀ i, χ i p = χ i f := fun i ↦ by
    calc
      χ i p = ∑ k : Fin n, c k * χ i (rieszRep χ k) := by simp [p, map_sum, map_smul]
      _ = ∑ k : Fin n, G i k * c k :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp [G]; rw [← inner_rieszRep_left, real_inner_comm, mul_comm]
      _ = (G *ᵥ c) i := rfl
      _ = ((G * G⁻¹) *ᵥ (fun j ↦ χ j f)) i := by rw [Matrix.mulVec_mulVec]
      _ = χ i f := by rw [hG_inv, Matrix.one_mulVec]
  refine ⟨p, ⟨hp_mem, hp_interp⟩, fun q ⟨hq_mem, hq_interp⟩ ↦ ?_⟩
  have hdiff_mem : q - p ∈ Submodule.span ℝ (Set.range (rieszRep χ)) :=
    Submodule.sub_mem _ hq_mem hp_mem
  have horth : ∀ u ∈ Submodule.span ℝ (Set.range (rieszRep χ)), ⟪u, q - p⟫_ℝ = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      rw [inner_rieszRep_left, map_sub, hq_interp i, hp_interp i, sub_self]
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
    | smul _ _ _ h₁ => rw [real_inner_smul_left, h₁, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (q - p) hdiff_mem))

end FunctionalInterpolation

/-! ### 3. Variably Scaled Kernels, Projection Identity, and Native-Space Isometries -/

section VSKDefs

variable {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {S : Set (EuclideanSpace ℝ (Fin m))}

/-- Variably Scaled Kernel $\kappa_{\bar{f}}(x, z) = \kappa((x, \bar{f}(x)), (z, \bar{f}(z)))$
on $\Omega$ induced by a kernel $\kappa$ on $\tilde{\Omega} = \Omega \times \Sigma$ and a scaling
function $\bar{f} : \Omega \to \Sigma$. -/
def vskKernel (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S) (x z : Ω) : ℝ :=
  κ (vskGraph fBar x) (vskGraph fBar z)

/-- Definitional unfolding of `vskKernel`. -/
theorem vskKernel_def (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S) (x z : Ω) :
    vskKernel κ fBar x z = κ (vskGraph fBar x) (vskGraph fBar z) := rfl

@[simp, grind =]
theorem vskKernel_apply (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S) (x z : Ω) :
    vskKernel κ fBar x z = κ (vskGraph fBar x) (vskGraph fBar z) := rfl

/-- Positive semidefiniteness of $\kappa$ on $\tilde{\Omega}$ transfers to `vskKernel κ fBar`. -/
theorem vskKernel_posSemidef {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hκ : Matrix.PosSemidef κ) (fBar : Ω → S) : Matrix.PosSemidef (vskKernel κ fBar) :=
  hκ.submatrix (vskGraph fBar)

/-- Strict positive definiteness of $\kappa$ on $\tilde{\Omega}$ transfers to
`vskKernel κ fBar` for every scaling function $\bar{f}$. -/
theorem vskKernel_isStrictlyPosDef {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S) :
    Matrix.IsStrictlyPosDef (vskKernel κ fBar) :=
  hκ.comp_injective (vskGraph_injective fBar)

/-- VSK collocation matrix $\mathsf{K}_{\bar{f}} = (\kappa(\tilde{x}_i, \tilde{x}_k))_{i,k}$ at
nodes $x : \mathrm{Fin}\,n \to \Omega$. -/
def vskCollocMatrix (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) : Matrix (Fin n) (Fin n) ℝ :=
  collocMatrix (vskKernel κ fBar) x

/-- Definitional unfolding of `vskCollocMatrix`. -/
theorem vskCollocMatrix_def (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) : vskCollocMatrix κ fBar x = collocMatrix (vskKernel κ fBar) x := rfl

@[simp, grind =]
theorem vskCollocMatrix_apply (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (i k : Fin n) :
    vskCollocMatrix κ fBar x i k = κ (vskGraph fBar (x i)) (vskGraph fBar (x k)) := rfl

/-- `vskCollocMatrix` coincides with the standard collocation matrix of $\kappa$ at the augmented
nodes $\tilde{x}_i = (x_i, \bar{f}(x_i))$. -/
theorem vskCollocMatrix_eq_augmented_collocMatrix (κ : augDomain Ω S → augDomain Ω S → ℝ)
    (fBar : Ω → S) {n : ℕ} (x : Fin n → Ω) :
    vskCollocMatrix κ fBar x = collocMatrix κ (vskGraph fBar ∘ x) := rfl

/-- Positive definiteness of `vskCollocMatrix` on distinct nodes. -/
theorem vskCollocMatrix_posDef {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) : (vskCollocMatrix κ fBar x).PosDef :=
  collocMatrix_posDef (vskKernel_isStrictlyPosDef hκ fBar) hx

/-- Invertibility of `vskCollocMatrix` on distinct nodes. -/
theorem vskCollocMatrix_isUnit {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) : IsUnit (vskCollocMatrix κ fBar x) :=
  collocMatrix_isUnit (vskKernel_isStrictlyPosDef hκ fBar) hx

/-- Positive definiteness of `(vskCollocMatrix κ fBar x)⁻¹` on distinct nodes. -/
theorem vskCollocMatrix_inv_posDef {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) : (vskCollocMatrix κ fBar x)⁻¹.PosDef :=
  collocMatrix_inv_posDef (vskKernel_isStrictlyPosDef hκ fBar) hx

/-- Coefficient vector $\boldsymbol{c} = \mathsf{K}_{\bar{f}}^{-1} \boldsymbol{f}$ of the VSK
interpolant. -/
noncomputable def vskCoeffs (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ) : Fin n → ℝ :=
  interpCoeffs (vskKernel κ fBar) x f

/-- Definitional unfolding of `vskCoeffs`. -/
theorem vskCoeffs_def (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ) :
    vskCoeffs κ fBar x f = interpCoeffs (vskKernel κ fBar) x f := rfl

/-- Explicit inverse-matrix formula for `vskCoeffs`. -/
theorem vskCoeffs_eq_inv_mulVec (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ) :
    vskCoeffs κ fBar x f = (vskCollocMatrix κ fBar x)⁻¹ *ᵥ (fun i ↦ f (x i)) := rfl

/-- Unique characterization of `vskCoeffs` as the solution of $\mathsf{K}_{\bar{f}}
\boldsymbol{c} = \boldsymbol{f}$. -/
theorem eq_vskCoeffs_iff {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) (f : Ω → ℝ) (c : Fin n → ℝ) :
    c = vskCoeffs κ fBar x f ↔ vskCollocMatrix κ fBar x *ᵥ c = fun i ↦ f (x i) :=
  eq_interpCoeffs_iff (vskKernel_isStrictlyPosDef hκ fBar) hx f c

/-- `vskCoeffs` solves the VSK linear system $\mathsf{K}_{\bar{f}}\boldsymbol{c} =
\boldsymbol{f}$. -/
theorem vskCollocMatrix_mulVec_vskCoeffs {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) (f : Ω → ℝ) :
    vskCollocMatrix κ fBar x *ᵥ vskCoeffs κ fBar x f = fun i ↦ f (x i) :=
  collocMatrix_mulVec_interpCoeffs (vskKernel_isStrictlyPosDef hκ fBar) hx f

/-- Variably Scaled Kernel interpolant $P_f^{\bar{f}}(z) = \sum_{k=0}^{n-1} c_k
\kappa_{\bar{f}}(z, x_k)$ on $\Omega$. -/
noncomputable def vskInterpolant (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ) (z : Ω) : ℝ :=
  kernelInterpolant (vskKernel κ fBar) x f z

/-- Bridge identity expressing `vskInterpolant` as `kernelInterpolant` of `vskKernel κ fBar`. -/
theorem vskInterpolant_def (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ) :
    vskInterpolant κ fBar x f = kernelInterpolant (vskKernel κ fBar) x f := rfl

/-- Expansion of `vskInterpolant` in terms of `vskCoeffs` and augmented kernel evaluations
$\kappa(\tilde{z}, \tilde{x}_k)$. -/
theorem vskInterpolant_apply (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ) (z : Ω) :
    vskInterpolant κ fBar x f z =
      ∑ k : Fin n, vskCoeffs κ fBar x f k * κ (vskGraph fBar z) (vskGraph fBar (x k)) := rfl

/-- Exact nodal interpolation $P_f^{\bar{f}}(x_i) = f(x_i)$ for `vskInterpolant`. -/
@[simp]
theorem vskInterpolant_apply_node {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S) {n : ℕ} {x : Fin n → Ω}
    (hx : Function.Injective x) (f : Ω → ℝ) (i : Fin n) :
    vskInterpolant κ fBar x f (x i) = f (x i) :=
  kernelInterpolant_apply_node (vskKernel_isStrictlyPosDef hκ fBar) hx f i

/-- **VSK projection/pullback identity**: the VSK interpolant $P_f^{\bar{f}}(z)$ coincides with
the standard kernel interpolant on $\tilde{\Omega}$ at the augmented nodes $\tilde{x}_i$ evaluated
at $\tilde{z} = (z, \bar{f}(z))$ for `f ∘ augProj`. -/
theorem vskInterpolant_eq_augmented_kernelInterpolant (κ : augDomain Ω S → augDomain Ω S → ℝ)
    (fBar : Ω → S) {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ) (z : Ω) :
    vskInterpolant κ fBar x f z =
      kernelInterpolant κ (vskGraph fBar ∘ x) (f ∘ augProj) (vskGraph fBar z) := rfl

/-- General augmented-extension form of the VSK projection identity: for any $\tilde{f} :
\tilde{\Omega} \to \mathbb{R}$ matching $f$ on the augmented nodes $\tilde{x}_i$,
$P_f^{\bar{f}}(z) = P_{\tilde{f}}(\tilde{z})$. -/
theorem vskInterpolant_eq_augmented_kernelInterpolant_of_eq
    (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S) {n : ℕ}
    (x : Fin n → Ω) (f : Ω → ℝ) {fTilde : augDomain Ω S → ℝ}
    (hfTilde : ∀ i, fTilde (vskGraph fBar (x i)) = f (x i)) (z : Ω) :
    vskInterpolant κ fBar x f z =
      kernelInterpolant κ (vskGraph fBar ∘ x) fTilde (vskGraph fBar z) := by
  rw [vskInterpolant_eq_augmented_kernelInterpolant,
    kernelInterpolant_congr κ (vskGraph fBar ∘ x) fun i ↦ (hfTilde i).symm]

/-- Evaluation of `vskInterpolant` at a discrete evaluation grid $\Xi : \mathrm{Fin}\,N \to
\Omega$. -/
theorem vskInterpolant_grid_eq (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n N : ℕ} (x : Fin n → Ω) (Ξ : Fin N → Ω) (f : Ω → ℝ) (k : Fin N) :
    vskInterpolant κ fBar x f (Ξ k) =
      kernelInterpolant κ (vskGraph fBar ∘ x) (f ∘ augProj) (vskGraph fBar (Ξ k)) ∧
      vskInterpolant κ fBar x f (Ξ k) =
        ∑ i : Fin n, vskCoeffs κ fBar x f i *
          κ (vskGraph fBar (Ξ k)) (vskGraph fBar (x i)) := ⟨rfl, rfl⟩

@[simp, grind =]
theorem vskInterpolant_zero (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) : vskInterpolant κ fBar x (0 : Ω → ℝ) = 0 :=
  kernelInterpolant_zero (vskKernel κ fBar) x

/-- Additivity of `vskInterpolant` in $f$. -/
theorem vskInterpolant_add (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (f g : Ω → ℝ) :
    vskInterpolant κ fBar x (f + g) =
      vskInterpolant κ fBar x f + vskInterpolant κ fBar x g :=
  kernelInterpolant_add (vskKernel κ fBar) x f g

/-- Subtraction linearity of `vskInterpolant` in $f$. -/
theorem vskInterpolant_sub (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (f g : Ω → ℝ) :
    vskInterpolant κ fBar x (f - g) =
      vskInterpolant κ fBar x f - vskInterpolant κ fBar x g :=
  kernelInterpolant_sub (vskKernel κ fBar) x f g

/-- Scalar homogeneity of `vskInterpolant` in $f$. -/
theorem vskInterpolant_smul (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) (a : ℝ) (f : Ω → ℝ) :
    vskInterpolant κ fBar x (a • f) = a • vskInterpolant κ fBar x f :=
  kernelInterpolant_smul (vskKernel κ fBar) x a f

/-- `vskInterpolant` depends on $f$ only through its nodal values $f(x_i)$. -/
theorem vskInterpolant_congr (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    {n : ℕ} (x : Fin n → Ω) {f g : Ω → ℝ} (hfg : ∀ i, f (x i) = g (x i)) :
    vskInterpolant κ fBar x f = vskInterpolant κ fBar x g :=
  kernelInterpolant_congr (vskKernel κ fBar) x hfg

end VSKDefs

section ScalarVSKDefs

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

section ScalarVSKExplicit

variable (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)

/-- Scalar ($m = 1$, $\Sigma = \mathbb{R}$) Variably Scaled Kernel $\kappa_{\bar{f}}(x, z) =
\kappa((x, \bar{f}(x)), (z, \bar{f}(z)))$ induced by $\bar{f} : \Omega \to \mathbb{R}$. -/
noncomputable def vskScalarKernel (fBar : Ω → ℝ) (x z : Ω) : ℝ :=
  κ (vskScalarGraph fBar x) (vskScalarGraph fBar z)

/-- Definitional unfolding of `vskScalarKernel`. -/
theorem vskScalarKernel_def (fBar : Ω → ℝ) (x z : Ω) :
    vskScalarKernel κ fBar x z = κ (vskScalarGraph fBar x) (vskScalarGraph fBar z) := rfl

@[simp, grind =]
theorem vskScalarKernel_apply (fBar : Ω → ℝ) (x z : Ω) :
    vskScalarKernel κ fBar x z = κ (vskScalarGraph fBar x) (vskScalarGraph fBar z) := rfl

/-- `vskScalarKernel` is the specialization of `vskKernel` along `scalarToEuclid1`. -/
theorem vskScalarKernel_eq_vskKernel (fBar : Ω → ℝ) :
    vskScalarKernel κ fBar =
      vskKernel κ (fun x ↦ ⟨scalarToEuclid1 (fBar x), trivial⟩) := rfl

/-- Scalar ($m = 1$) VSK collocation matrix $\mathsf{K}_{\bar{f}}$ for $\bar{f} : \Omega \to
\mathbb{R}$. -/
noncomputable def vskScalarCollocMatrix (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) :
    Matrix (Fin n) (Fin n) ℝ :=
  collocMatrix (vskScalarKernel κ fBar) x

/-- Definitional unfolding of `vskScalarCollocMatrix`. -/
theorem vskScalarCollocMatrix_def (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) :
    vskScalarCollocMatrix κ fBar x = collocMatrix (vskScalarKernel κ fBar) x := rfl

@[simp, grind =]
theorem vskScalarCollocMatrix_apply (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (i k : Fin n) :
    vskScalarCollocMatrix κ fBar x i k =
      κ (vskScalarGraph fBar (x i)) (vskScalarGraph fBar (x k)) := rfl

/-- Bridge equating `vskScalarCollocMatrix` with `vskCollocMatrix`. -/
theorem vskScalarCollocMatrix_eq_vskCollocMatrix (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) :
    vskScalarCollocMatrix κ fBar x =
      vskCollocMatrix κ (fun z ↦ ⟨scalarToEuclid1 (fBar z), trivial⟩) x := rfl

/-- Scalar ($m = 1$) VSK interpolation coefficient vector. -/
noncomputable def vskScalarCoeffs (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ) :
    Fin n → ℝ :=
  interpCoeffs (vskScalarKernel κ fBar) x f

/-- Definitional unfolding of `vskScalarCoeffs`. -/
theorem vskScalarCoeffs_def (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ) :
    vskScalarCoeffs κ fBar x f = interpCoeffs (vskScalarKernel κ fBar) x f := rfl

/-- Bridge equating `vskScalarCoeffs` with `vskCoeffs`. -/
theorem vskScalarCoeffs_eq_vskCoeffs (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ) :
    vskScalarCoeffs κ fBar x f =
      vskCoeffs κ (fun z ↦ ⟨scalarToEuclid1 (fBar z), trivial⟩) x f := rfl

/-- Scalar ($m = 1$) VSK interpolant $P_f^{\bar{f}}(z)$ for $\bar{f} : \Omega \to \mathbb{R}$. -/
noncomputable def vskScalarInterpolant (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ)
    (z : Ω) : ℝ :=
  kernelInterpolant (vskScalarKernel κ fBar) x f z

/-- Definitional bridge equating `vskScalarInterpolant` with `kernelInterpolant` of
`vskScalarKernel`. -/
theorem vskScalarInterpolant_def (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ) :
    vskScalarInterpolant κ fBar x f = kernelInterpolant (vskScalarKernel κ fBar) x f := rfl

/-- Bridge equating `vskScalarInterpolant` with `vskInterpolant`. -/
theorem vskScalarInterpolant_eq_vskInterpolant (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω)
    (f : Ω → ℝ) :
    vskScalarInterpolant κ fBar x f =
      vskInterpolant κ (fun z ↦ ⟨scalarToEuclid1 (fBar z), trivial⟩) x f := rfl

/-- Expansion of `vskScalarInterpolant` in terms of `vskScalarCoeffs` and augmented kernel
evaluations. -/
theorem vskScalarInterpolant_apply (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ) (z : Ω) :
    vskScalarInterpolant κ fBar x f z =
      ∑ k : Fin n, vskScalarCoeffs κ fBar x f k *
        κ (vskScalarGraph fBar z) (vskScalarGraph fBar (x k)) := rfl

/-- Projection equivalence $P_f^{\bar{f}}(z) = P_f(\tilde{z})$ for `vskScalarInterpolant`. -/
theorem vskScalarInterpolant_eq_augmented_kernelInterpolant (fBar : Ω → ℝ) {n : ℕ}
    (x : Fin n → Ω) (f : Ω → ℝ) (z : Ω) :
    vskScalarInterpolant κ fBar x f z =
      kernelInterpolant κ (vskScalarGraph fBar ∘ x) (f ∘ augProj) (vskScalarGraph fBar z) := rfl

/-- Projection equivalence in $\mathbb{R}^{d+1}$ and evaluation at a discrete grid $\Xi =
\{\xi_k\}_{k=0}^{N-1}$ for the scalar ($m = 1$) VSK interpolant:
$P_f^{\bar{f}}(\xi_k) = P_f(\tilde{\xi}_k) = \sum_{i=0}^{n-1} c_i \kappa(\tilde{\xi}_k,
\tilde{x}_i)$. -/
theorem vskScalarInterpolant_grid_eq (fBar : Ω → ℝ) {n N : ℕ} (x : Fin n → Ω) (Ξ : Fin N → Ω)
    (f : Ω → ℝ) (k : Fin N) :
    vskScalarInterpolant κ fBar x f (Ξ k) =
      kernelInterpolant κ (vskScalarGraph fBar ∘ x) (f ∘ augProj)
        (vskScalarGraph fBar (Ξ k)) ∧
      vskScalarInterpolant κ fBar x f (Ξ k) =
        ∑ i : Fin n, vskScalarCoeffs κ fBar x f i *
          κ (vskScalarGraph fBar (Ξ k)) (vskScalarGraph fBar (x i)) := ⟨rfl, rfl⟩

@[simp, grind =]
theorem vskScalarInterpolant_zero (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) :
    vskScalarInterpolant κ fBar x (0 : Ω → ℝ) = 0 :=
  kernelInterpolant_zero (vskScalarKernel κ fBar) x

/-- Additivity of `vskScalarInterpolant` in $f$. -/
theorem vskScalarInterpolant_add (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (f g : Ω → ℝ) :
    vskScalarInterpolant κ fBar x (f + g) =
      vskScalarInterpolant κ fBar x f + vskScalarInterpolant κ fBar x g :=
  kernelInterpolant_add (vskScalarKernel κ fBar) x f g

/-- Subtraction linearity of `vskScalarInterpolant` in $f$. -/
theorem vskScalarInterpolant_sub (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (f g : Ω → ℝ) :
    vskScalarInterpolant κ fBar x (f - g) =
      vskScalarInterpolant κ fBar x f - vskScalarInterpolant κ fBar x g :=
  kernelInterpolant_sub (vskScalarKernel κ fBar) x f g

/-- Scalar homogeneity of `vskScalarInterpolant` in $f$. -/
theorem vskScalarInterpolant_smul (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) (a : ℝ) (f : Ω → ℝ) :
    vskScalarInterpolant κ fBar x (a • f) = a • vskScalarInterpolant κ fBar x f :=
  kernelInterpolant_smul (vskScalarKernel κ fBar) x a f

/-- `vskScalarInterpolant` depends on $f$ only through its nodal values $f(x_i)$. -/
theorem vskScalarInterpolant_congr (fBar : Ω → ℝ) {n : ℕ} (x : Fin n → Ω) {f g : Ω → ℝ}
    (hfg : ∀ i, f (x i) = g (x i)) :
    vskScalarInterpolant κ fBar x f = vskScalarInterpolant κ fBar x g :=
  kernelInterpolant_congr (vskScalarKernel κ fBar) x hfg

end ScalarVSKExplicit

section ScalarVSKImplicit

variable {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}

/-- Positive semidefiniteness of $\kappa$ transfers to `vskScalarKernel κ fBar`. -/
theorem vskScalarKernel_posSemidef (hκ : Matrix.PosSemidef κ) (fBar : Ω → ℝ) :
    Matrix.PosSemidef (vskScalarKernel κ fBar) :=
  hκ.submatrix (vskScalarGraph fBar)

/-- Strict positive definiteness of $\kappa$ transfers to `vskScalarKernel κ fBar` for every
scalar scaling function $\bar{f} : \Omega \to \mathbb{R}$. -/
theorem vskScalarKernel_isStrictlyPosDef (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ) :
    Matrix.IsStrictlyPosDef (vskScalarKernel κ fBar) :=
  hκ.comp_injective (vskScalarGraph_injective fBar)

/-- Unique linear-system characterization of `vskScalarCoeffs`. -/
theorem eq_vskScalarCoeffs_iff (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ) {n : ℕ}
    {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ) (c : Fin n → ℝ) :
    c = vskScalarCoeffs κ fBar x f ↔
      vskScalarCollocMatrix κ fBar x *ᵥ c = fun i ↦ f (x i) :=
  eq_interpCoeffs_iff (vskScalarKernel_isStrictlyPosDef hκ fBar) hx f c

/-- Exact nodal interpolation $P_f^{\bar{f}}(x_i) = f(x_i)$ for `vskScalarInterpolant`. -/
@[simp]
theorem vskScalarInterpolant_apply_node (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ)
    {n : ℕ} {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ) (i : Fin n) :
    vskScalarInterpolant κ fBar x f (x i) = f (x i) :=
  kernelInterpolant_apply_node (vskScalarKernel_isStrictlyPosDef hκ fBar) hx f i

/-- Positive definiteness of `vskScalarCollocMatrix` on distinct nodes. -/
theorem vskScalarCollocMatrix_posDef (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ) {n : ℕ}
    {x : Fin n → Ω} (hx : Function.Injective x) : (vskScalarCollocMatrix κ fBar x).PosDef :=
  collocMatrix_posDef (vskScalarKernel_isStrictlyPosDef hκ fBar) hx

/-- Invertibility of `vskScalarCollocMatrix` on distinct nodes. -/
theorem vskScalarCollocMatrix_isUnit (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ) {n : ℕ}
    {x : Fin n → Ω} (hx : Function.Injective x) : IsUnit (vskScalarCollocMatrix κ fBar x) :=
  collocMatrix_isUnit (vskScalarKernel_isStrictlyPosDef hκ fBar) hx

/-- Positive definiteness of `(vskScalarCollocMatrix κ fBar x)⁻¹` on distinct nodes. -/
theorem vskScalarCollocMatrix_inv_posDef (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → ℝ)
    {n : ℕ} {x : Fin n → Ω} (hx : Function.Injective x) :
    (vskScalarCollocMatrix κ fBar x)⁻¹.PosDef :=
  collocMatrix_inv_posDef (vskScalarKernel_isStrictlyPosDef hκ fBar) hx

end ScalarVSKImplicit

end ScalarVSKDefs

section NativeSpaceIsometry

variable {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {S : Set (EuclideanSpace ℝ (Fin m))}

/-- **Bozzini--Lenarduzzi--Rossini--Schaback native-space linear isometry equivalence**: for any
complete real RKHS `H_tilde` on $\tilde{\Omega}$, the restriction RKHS on the graph
$\mathrm{range}(\mathrm{vskGraph}\,\bar{f}) \subseteq \tilde{\Omega}$ is linearly isometrically
equivalent to the VSK pullback RKHS `RKHS.PullbackSpace H_tilde (vskGraph fBar)` on $\Omega$,
constructed along `Equiv.ofInjective (vskGraph fBar) (vskGraph_injective fBar)`. -/
noncomputable def vskNativeSpaceIsometryEquiv (H_tilde : Type*) [NormedAddCommGroup H_tilde]
    [InnerProductSpace ℝ H_tilde] [CompleteSpace H_tilde]
    [RKHS ℝ H_tilde (augDomain Ω S) ℝ] (fBar : Ω → S) :
    RKHS.RestrictSpace H_tilde (Set.range (vskGraph fBar)) ≃ₗᵢ[ℝ]
      RKHS.PullbackSpace H_tilde (vskGraph fBar) :=
  (RKHS.pullbackSpaceEquivOfEquiv
    (H := RKHS.RestrictSpace H_tilde (Set.range (vskGraph fBar)))
    (Equiv.ofInjective (vskGraph fBar) (vskGraph_injective fBar))).symm.trans
    (RKHS.equiv (by ext x z; simp))

section AmbientRKHS

variable {H_tilde : Type*} [NormedAddCommGroup H_tilde] [InnerProductSpace ℝ H_tilde]
  [CompleteSpace H_tilde] [RKHS ℝ H_tilde (augDomain Ω S) ℝ]

@[simp, grind =]
theorem vskNativeSpaceIsometryEquiv_apply (fBar : Ω → S)
    (F : RKHS.RestrictSpace H_tilde (Set.range (vskGraph fBar))) (x : Ω) :
    vskNativeSpaceIsometryEquiv H_tilde fBar F x =
      F (Set.rangeFactorization (vskGraph fBar) x) := by
  dsimp [vskNativeSpaceIsometryEquiv]
  rw [RKHS.coe_equiv, RKHS.pullbackSpaceEquivOfEquiv_symm_apply]; rfl

@[simp, grind =]
theorem vskNativeSpaceIsometryEquiv_symm_apply (fBar : Ω → S)
    (G : RKHS.PullbackSpace H_tilde (vskGraph fBar)) (x : Ω) :
    (vskNativeSpaceIsometryEquiv H_tilde fBar).symm G
        (Set.rangeFactorization (vskGraph fBar) x) = G x := by
  simpa using (vskNativeSpaceIsometryEquiv_apply fBar
    ((vskNativeSpaceIsometryEquiv H_tilde fBar).symm G) x).symm

/-- Reproducing-kernel identity for the VSK pullback space: if `H_tilde` has reproducing kernel
$\kappa$ on $\tilde{\Omega}$, then `RKHS.PullbackSpace H_tilde (vskGraph fBar)` has reproducing
kernel `vskKernel κ fBar` on $\Omega$. -/
theorem kernel_pullbackSpace_vskGraph {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hker : ∀ u v, RKHS.kernel H_tilde u v 1 = κ u v) (fBar : Ω → S) (x z : Ω) :
    RKHS.kernel (RKHS.PullbackSpace H_tilde (vskGraph fBar)) x z 1 =
      vskKernel κ fBar x z := by
  rw [RKHS.kernel_pullbackSpace, hker, vskKernel_apply]

/-- Canonical linear isometry equivalence between the Kolmogorov native space of
`vskKernel κ fBar` on $\Omega$ and any complete RKHS pullback `RKHS.PullbackSpace H_tilde
(vskGraph fBar)` whose ambient space `H_tilde` has reproducing kernel $\kappa$. -/
noncomputable def vskKolmogorovToPullbackEquiv
    {κ : augDomain Ω S → augDomain Ω S → ℝ} (hκ : Matrix.IsStrictlyPosDef κ)
    (hker : ∀ u v, RKHS.kernel H_tilde u v 1 = κ u v) (fBar : Ω → S) :
    (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace ≃ₗᵢ[ℝ]
      RKHS.PullbackSpace H_tilde (vskGraph fBar) :=
  let : RKHS ℝ (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace Ω ℝ :=
    (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs
  RKHS.equiv (by
    ext x z
    rw [(vskKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs_kernel_one,
      kernel_pullbackSpace_vskGraph hker])

/-- `vskKolmogorovToPullbackEquiv` preserves underlying functions on $\Omega$. -/
theorem vskKolmogorovToPullbackEquiv_apply
    {κ : augDomain Ω S → augDomain Ω S → ℝ} (hκ : Matrix.IsStrictlyPosDef κ)
    (hker : ∀ u v, RKHS.kernel H_tilde u v 1 = κ u v) (fBar : Ω → S)
    (g : (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace) (x : Ω) :
    let : RKHS ℝ (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace Ω ℝ :=
      (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs
    vskKolmogorovToPullbackEquiv hκ hker fBar g x = g x := by
  let : RKHS ℝ (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace Ω ℝ :=
    (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs
  simp [vskKolmogorovToPullbackEquiv]

end AmbientRKHS

/-- Canonical linear isometry equivalence between the Kolmogorov native space
`(vskKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace` of $\kappa_{\bar{f}}$ and the
pullback `RKHS.PullbackSpace hκ.posSemidef.KolmogorovSpace (vskGraph fBar)` of the Kolmogorov
native space of $\kappa$. -/
noncomputable def vskKolmogorovPullbackEquiv
    {κ : augDomain Ω S → augDomain Ω S → ℝ} (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S) :
    let : RKHS ℝ hκ.posSemidef.KolmogorovSpace (augDomain Ω S) ℝ := hκ.posSemidef.rkhs
    (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace ≃ₗᵢ[ℝ]
      RKHS.PullbackSpace hκ.posSemidef.KolmogorovSpace (vskGraph fBar) :=
  let : RKHS ℝ hκ.posSemidef.KolmogorovSpace (augDomain Ω S) ℝ := hκ.posSemidef.rkhs
  vskKolmogorovToPullbackEquiv hκ hκ.posSemidef.rkhs_kernel_one fBar

/-- Point-evaluation preservation for `vskKolmogorovPullbackEquiv` on $\Omega$. -/
theorem vskKolmogorovPullbackEquiv_apply
    {κ : augDomain Ω S → augDomain Ω S → ℝ} (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S)
    (g : (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace) (x : Ω) :
    let : RKHS ℝ hκ.posSemidef.KolmogorovSpace (augDomain Ω S) ℝ := hκ.posSemidef.rkhs
    let : RKHS ℝ (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace Ω ℝ :=
      (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs
    vskKolmogorovPullbackEquiv hκ fBar g x = g x :=
  let : RKHS ℝ hκ.posSemidef.KolmogorovSpace (augDomain Ω S) ℝ := hκ.posSemidef.rkhs
  vskKolmogorovToPullbackEquiv_apply hκ hκ.posSemidef.rkhs_kernel_one fBar g x

/-- Function-preserving linear isometry equivalence existence statement between the Kolmogorov
native space of $\kappa_{\bar{f}}$ and the pullback of the Kolmogorov native space of $\kappa$. -/
theorem exists_linearIsometryEquiv_vskKolmogorovSpace
    {κ : augDomain Ω S → augDomain Ω S → ℝ} (hκ : Matrix.IsStrictlyPosDef κ) (fBar : Ω → S) :
    let : RKHS ℝ hκ.posSemidef.KolmogorovSpace (augDomain Ω S) ℝ := hκ.posSemidef.rkhs
    let : RKHS ℝ (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace Ω ℝ :=
      (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs
    ∃ U : (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace ≃ₗᵢ[ℝ]
        RKHS.PullbackSpace hκ.posSemidef.KolmogorovSpace (vskGraph fBar),
      ∀ g x, U g x = g x := by
  let : RKHS ℝ hκ.posSemidef.KolmogorovSpace (augDomain Ω S) ℝ := hκ.posSemidef.rkhs
  let : RKHS ℝ (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace Ω ℝ :=
    (vskKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs
  exact RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq.mpr (by
    ext x z
    rw [(vskKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs_kernel_one,
      RKHS.kernel_pullbackSpace, hκ.posSemidef.rkhs_kernel_one, vskKernel_apply])

end NativeSpaceIsometry

/-! ### 4. Continuity Preservation and Discontinuity Transfer -/

section ContinuityAndDiscontinuity

/-- If $\kappa$ is jointly continuous on $\tilde{\Omega} \times \tilde{\Omega}$ and the scaling
function $\bar{f} : \Omega \to \Sigma$ is continuous, then `vskKernel κ fBar` is jointly continuous
on $\Omega \times \Omega$. -/
theorem continuous_vskKernel {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {κ : augDomain Ω S → augDomain Ω S → ℝ} (hκ : Continuous (Function.uncurry κ))
    {fBar : Ω → S} (hfBar : Continuous fBar) :
    Continuous (Function.uncurry (vskKernel κ fBar)) :=
  hκ.comp ((continuous_vskGraph hfBar).prodMap (continuous_vskGraph hfBar))

/-- If $\kappa$ is jointly continuous and $\bar{f}$ is continuous, then the VSK interpolant
`vskInterpolant κ fBar x f` is continuous on $\Omega$. -/
theorem continuous_vskInterpolant {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {κ : augDomain Ω S → augDomain Ω S → ℝ} (hκ : Continuous (Function.uncurry κ))
    {fBar : Ω → S} (hfBar : Continuous fBar) {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ) :
    Continuous (vskInterpolant κ fBar x f) := by
  change Continuous fun z ↦ ∑ k : Fin n, vskCoeffs κ fBar x f k * vskKernel κ fBar z (x k)
  exact continuous_finsetSum Finset.univ fun k _ ↦
    continuous_const.mul ((continuous_vskKernel hκ hfBar).comp
      (continuous_id.prodMk (continuous_const (y := x k))))

/-- Continuity of `vskScalarKernel κ fBar` when $\kappa$ and $\bar{f} : \Omega \to \mathbb{R}$ are
continuous. -/
theorem continuous_vskScalarKernel {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Continuous (Function.uncurry κ)) {fBar : Ω → ℝ} (hfBar : Continuous fBar) :
    Continuous (Function.uncurry (vskScalarKernel κ fBar)) := by
  rw [vskScalarKernel_eq_vskKernel]
  exact continuous_vskKernel hκ
    ((scalarToEuclid1.continuous.comp hfBar).subtype_mk fun _ ↦ trivial)

/-- Continuity of `vskScalarInterpolant κ fBar x f` when $\kappa$ and $\bar{f} : \Omega \to
\mathbb{R}$ are continuous. -/
theorem continuous_vskScalarInterpolant {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Continuous (Function.uncurry κ)) {fBar : Ω → ℝ} (hfBar : Continuous fBar)
    {n : ℕ} (x : Fin n → Ω) (f : Ω → ℝ) :
    Continuous (vskScalarInterpolant κ fBar x f) := by
  rw [vskScalarInterpolant_eq_vskInterpolant]
  exact continuous_vskInterpolant hκ
    ((scalarToEuclid1.continuous.comp hfBar).subtype_mk fun _ ↦ trivial) x f

private lemma isStrictlyPosDef_of_isStrictlyCPD_bot {X : Type*} {Φ : X → X → ℝ}
    (hΦ : Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (X → ℝ)) Φ) :
    Matrix.IsStrictlyPosDef Φ := by
  rw [Matrix.isStrictlyPosDef_iff_sum_pos]
  refine ⟨fun x y ↦ by simpa using hΦ.symm x y, fun n x hx c hc ↦ ?_⟩
  cases n with
  | zero => exact (hc (Subsingleton.elim c 0)).elim
  | succ N =>
    have hpos := (Matrix.isStrictlyCPD_iff.mp hΦ).2 N x hx c hc (by simp)
    refine hpos.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [RCLike.conj_to_real]; ring

/-- The Gaussian kernel $(u, v) \mapsto \exp(-t \|u - v\|_2^2)$ ($t > 0$) on any augmented domain
`augDomain Ω S` is strictly positive definite. -/
theorem isStrictlyPosDef_gaussian_augDomain {d m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (S : Set (EuclideanSpace ℝ (Fin m)))
    {t : ℝ} (ht : 0 < t) :
    Matrix.IsStrictlyPosDef
      (fun u v : augDomain Ω S ↦ Real.exp (-t * ‖u.1 - v.1‖ ^ 2)) := by
  have : FiniteDimensional ℝ (AugSpace d m) :=
    (augSpaceEquiv d m).symm.toLinearEquiv.finiteDimensional
  have hgauss : Matrix.IsStrictlyPosDef (RadialBasis.gaussianKernel t (E := AugSpace d m)) :=
    isStrictlyPosDef_of_isStrictlyCPD_bot (RadialBasis.isStrictlyCPD_bot_gaussianKernel ht)
  simpa only [RadialBasis.gaussianKernel_def] using hgauss.comp_injective Subtype.val_injective

private abbrev univ1D : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ

private abbrev origin1D : univ1D := ⟨0, trivial⟩

private noncomputable def gaussianKernel1DAug (u v : augDomain univ1D univ1D) : ℝ :=
  Real.exp (-‖u.1 - v.1‖ ^ 2)

private noncomputable def heavisideStep1D (x : univ1D) : ℝ :=
  if 0 ≤ x.1 0 then 1 else 0

private lemma tendsto_neg_inv_seq_zero :
    Tendsto (fun k : ℕ ↦ (⟨scalarToEuclid1 (-(1 / ((k : ℝ) + 1))), trivial⟩ : univ1D))
      atTop (𝓝 origin1D) := by
  rw [tendsto_subtype_rng]
  have hreal : Tendsto (fun k : ℕ ↦ -(1 / ((k : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have h0 : scalarToEuclid1 0 = origin1D.1 := by ext i; simp
  exact h0 ▸ (scalarToEuclid1.continuous.tendsto 0).comp hreal

private lemma heavisideStep1D_neg_inv_seq (k : ℕ) :
    heavisideStep1D ⟨scalarToEuclid1 (-(1 / ((k : ℝ) + 1))), trivial⟩ = 0 := by
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := div_pos one_pos (Nat.cast_add_one_pos k)
  change (if (0 : ℝ) ≤ -(1 / ((k : ℝ) + 1)) then (1 : ℝ) else 0) = 0
  refine ite_eq_right_iff.mpr fun hle ↦ ?_
  linarith

private lemma not_continuousAt_zero_heavisideStep1D :
    ¬ ContinuousAt heavisideStep1D origin1D := by
  intro hcont
  let seq : ℕ → univ1D := fun k ↦ ⟨scalarToEuclid1 (-(1 / ((k : ℝ) + 1))), trivial⟩
  have hlim0 : Tendsto (heavisideStep1D ∘ seq) atTop (𝓝 (0 : ℝ)) := by
    dsimp only [Function.comp_def, seq]
    simp_rw [heavisideStep1D_neg_inv_seq]
    exact tendsto_const_nhds
  have hlim1 : Tendsto (heavisideStep1D ∘ seq) atTop (𝓝 (1 : ℝ)) := by
    have hx0 : heavisideStep1D origin1D = 1 := by simp [heavisideStep1D]
    exact hx0 ▸ hcont.tendsto.comp tendsto_neg_inv_seq_zero
  exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)

private lemma continuousAt_of_ne_zero_heavisideStep1D {z : univ1D} (hz : z ≠ origin1D) :
    ContinuousAt heavisideStep1D z := by
  have hz0 : z.1 0 ≠ 0 := fun h0 ↦ hz <| Subtype.ext <| by
    ext i; rw [Subsingleton.elim i 0]; simpa using h0
  have hcoord : Continuous (fun w : univ1D ↦ w.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val
  rcases lt_or_gt_of_ne hz0 with hlt | hgt
  · have hopen : IsOpen {w : univ1D | w.1 0 < 0} := isOpen_lt hcoord continuous_const
    have hev : heavisideStep1D =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hlt] with w hw
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hw)
    exact continuousAt_const.congr hev.symm
  · have hopen : IsOpen {w : univ1D | 0 < w.1 0} := isOpen_lt continuous_const hcoord
    have hev : heavisideStep1D =ᶠ[𝓝 z] fun _ ↦ 1 := by
      filter_upwards [hopen.mem_nhds hgt] with w hw
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hw.le hnot
    exact continuousAt_const.congr hev.symm

private lemma vskScalarKernel_gaussian_step_eval (z : univ1D) :
    vskScalarKernel gaussianKernel1DAug heavisideStep1D z origin1D =
      Real.exp (-((z.1 0) ^ 2 + (heavisideStep1D z - 1) ^ 2)) := by
  have hnorm : ‖z.1 - origin1D.1‖ ^ 2 = (z.1 0) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq]
  have hf0 : heavisideStep1D origin1D = 1 := by simp [heavisideStep1D]
  rw [vskScalarKernel_apply, gaussianKernel1DAug, norm_vskScalarGraph_sub_sq, hnorm, hf0]

private lemma not_continuousAt_zero_vskScalarKernel_gaussian_step :
    ¬ ContinuousAt
        (fun z ↦ vskScalarKernel gaussianKernel1DAug heavisideStep1D z origin1D) origin1D := by
  intro hcont
  let seq : ℕ → univ1D := fun k ↦ ⟨scalarToEuclid1 (-(1 / ((k : ℝ) + 1))), trivial⟩
  have hseq_val : ∀ k : ℕ,
      vskScalarKernel gaussianKernel1DAug heavisideStep1D (seq k) origin1D =
        Real.exp (-((1 / ((k : ℝ) + 1)) ^ 2 + 1)) := fun k ↦ by
    rw [vskScalarKernel_gaussian_step_eval (seq k), heavisideStep1D_neg_inv_seq k]
    have hcoord : (seq k).1 0 = -(1 / ((k : ℝ) + 1)) := rfl
    rw [hcoord]; ring_nf
  have hlim_left : Tendsto
      (fun k ↦ vskScalarKernel gaussianKernel1DAug heavisideStep1D (seq k) origin1D)
      atTop (𝓝 (Real.exp (-1))) := by
    simp_rw [hseq_val]
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have harg : Tendsto (fun k : ℕ ↦ -((1 / ((k : ℝ) + 1)) ^ 2 + 1)) atTop (𝓝 (-1 : ℝ)) := by
      simpa using ((h0.pow 2).add_const (1 : ℝ)).neg
    exact (Real.continuous_exp.tendsto (-1)).comp harg
  have hx0_val : vskScalarKernel gaussianKernel1DAug heavisideStep1D origin1D origin1D = 1 := by
    rw [vskScalarKernel_gaussian_step_eval origin1D]; simp [heavisideStep1D]
  have hlim_right : Tendsto
      (fun k ↦ vskScalarKernel gaussianKernel1DAug heavisideStep1D (seq k) origin1D)
      atTop (𝓝 (1 : ℝ)) :=
    hx0_val ▸ hcont.tendsto.comp tendsto_neg_inv_seq_zero
  have heq : Real.exp (-1) = 1 := tendsto_nhds_unique hlim_left hlim_right
  exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne heq

private lemma continuousAt_of_ne_zero_vskScalarKernel_gaussian_step
    {z : univ1D} (hz : z ≠ origin1D) :
    ContinuousAt (fun w ↦ vskScalarKernel gaussianKernel1DAug heavisideStep1D w origin1D) z := by
  rw [funext vskScalarKernel_gaussian_step_eval]
  have hcoord : ContinuousAt (fun w : univ1D ↦ w.1 0) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val).continuousAt
  have hfBar : ContinuousAt heavisideStep1D z := continuousAt_of_ne_zero_heavisideStep1D hz
  exact Real.continuous_exp.continuousAt.comp
    (((hcoord.pow 2).add ((hfBar.sub continuousAt_const).pow 2)).neg)

private lemma vskScalarInterpolant_one_node_gaussian_step_eq (f : univ1D → ℝ) (z : univ1D) :
    vskScalarInterpolant gaussianKernel1DAug heavisideStep1D (fun _ : Fin 1 ↦ origin1D) f z =
      f origin1D * vskScalarKernel gaussianKernel1DAug heavisideStep1D z origin1D := by
  have hmat :
      vskScalarCollocMatrix gaussianKernel1DAug heavisideStep1D (fun _ : Fin 1 ↦ origin1D) = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [gaussianKernel1DAug]
  have hcoeff :
      vskScalarCoeffs gaussianKernel1DAug heavisideStep1D (fun _ : Fin 1 ↦ origin1D) f 0 =
        f origin1D := by
    change ((vskScalarCollocMatrix gaussianKernel1DAug heavisideStep1D
      (fun _ : Fin 1 ↦ origin1D))⁻¹ *ᵥ fun _ ↦ f origin1D) 0 = f origin1D
    rw [hmat, inv_one, Matrix.one_mulVec]
  simp [vskScalarInterpolant, kernelInterpolant, ← vskScalarCoeffs_def, hcoeff]

/-- **Discontinuity transfer for VSK basis functions**: on $\Omega = \mathbb{R}^1$ with Gaussian
kernel $\kappa(u, v) = \exp(-\|u - v\|_2^2)$ and Heaviside step scaling function
$\bar{f}(x) = \mathbf{1}_{[0, \infty)}(x_0)$, the VSK basis function
$z \mapsto \kappa_{\bar{f}}(z, 0)$ has a jump discontinuity at $0$ and is therefore not
continuous. -/
theorem not_continuous_vskScalarKernel_gaussian_step :
    let Ω₁ : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let κ : augDomain Ω₁ Ω₁ → augDomain Ω₁ Ω₁ → ℝ := fun u v ↦ Real.exp (-‖u.1 - v.1‖ ^ 2)
    let fBar : Ω₁ → ℝ := fun x ↦ if 0 ≤ x.1 0 then 1 else 0
    let x₀ : Ω₁ := ⟨0, trivial⟩
    ¬ Continuous (fun z ↦ vskScalarKernel κ fBar z x₀) :=
  fun hcont ↦ not_continuousAt_zero_vskScalarKernel_gaussian_step hcont.continuousAt

/-- **Discontinuity transfer for VSK interpolants**: on $\Omega = \mathbb{R}^1$ with Gaussian
kernel $\kappa(u, v) = \exp(-\|u - v\|_2^2)$ and Heaviside step scaling function $\bar{f}$, the
$1$-node VSK interpolant at $x_0 = 0$ of any target function $f$ with $f(x_0) \ne 0$ is
discontinuous. -/
theorem not_continuous_vskScalarInterpolant_gaussian_step
    {f : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) → ℝ} (hf : f ⟨0, trivial⟩ ≠ 0) :
    let Ω₁ : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let κ : augDomain Ω₁ Ω₁ → augDomain Ω₁ Ω₁ → ℝ := fun u v ↦ Real.exp (-‖u.1 - v.1‖ ^ 2)
    let fBar : Ω₁ → ℝ := fun x ↦ if 0 ≤ x.1 0 then 1 else 0
    let x₀ : Ω₁ := ⟨0, trivial⟩
    ¬ Continuous (vskScalarInterpolant κ fBar (fun _ : Fin 1 ↦ x₀) f) := by
  intro Ω₁ κ fBar x₀ hcont
  have heq : (fun z ↦ vskScalarKernel gaussianKernel1DAug heavisideStep1D z origin1D) =
      fun z ↦ (f x₀)⁻¹ * vskScalarInterpolant κ fBar (fun _ : Fin 1 ↦ x₀) f z := by
    ext z
    change vskScalarKernel gaussianKernel1DAug heavisideStep1D z origin1D =
      (f origin1D)⁻¹ *
        vskScalarInterpolant gaussianKernel1DAug heavisideStep1D (fun _ : Fin 1 ↦ origin1D) f z
    rw [vskScalarInterpolant_one_node_gaussian_step_eq f z, inv_mul_cancel_left₀ hf]
  exact not_continuous_vskScalarKernel_gaussian_step (heq ▸ continuous_const.mul hcont)

/-- **Exact discontinuity-locus transfer for the VSK basis function**: the discontinuity locus of
$z \mapsto \kappa_{\bar{f}}(z, 0)$ coincides with the discontinuity locus $\{0\}$ of the step
scaling function $\bar{f}$. -/
theorem discontinuity_locus_vskScalarKernel_gaussian_step :
    let Ω₁ : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let κ : augDomain Ω₁ Ω₁ → augDomain Ω₁ Ω₁ → ℝ := fun u v ↦ Real.exp (-‖u.1 - v.1‖ ^ 2)
    let fBar : Ω₁ → ℝ := fun x ↦ if 0 ≤ x.1 0 then 1 else 0
    let x₀ : Ω₁ := ⟨0, trivial⟩
    {z : Ω₁ | ¬ ContinuousAt (fun w ↦ vskScalarKernel κ fBar w x₀) z} =
      {z : Ω₁ | ¬ ContinuousAt fBar z} ∧
      {z : Ω₁ | ¬ ContinuousAt fBar z} = {x₀} := by
  intro Ω₁ κ fBar x₀
  have hlocus_fBar : {z : univ1D | ¬ ContinuousAt heavisideStep1D z} = {origin1D} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hnc ↦ ?_, fun hz ↦ ?_⟩
    · by_contra hne; exact hnc (continuousAt_of_ne_zero_heavisideStep1D hne)
    · rw [hz]; exact not_continuousAt_zero_heavisideStep1D
  have hlocus_ker :
      {z : univ1D | ¬ ContinuousAt
        (fun w ↦ vskScalarKernel gaussianKernel1DAug heavisideStep1D w origin1D) z} =
      {origin1D} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hnc ↦ ?_, fun hz ↦ ?_⟩
    · by_contra hne; exact hnc (continuousAt_of_ne_zero_vskScalarKernel_gaussian_step hne)
    · rw [hz]; exact not_continuousAt_zero_vskScalarKernel_gaussian_step
  exact ⟨hlocus_ker.trans hlocus_fBar.symm, hlocus_fBar⟩

/-- **Exact discontinuity-locus transfer for the $1$-node VSK interpolant**: whenever
$f(x_0) \ne 0$, the discontinuity locus of the $1$-node VSK interpolant at $x_0 = 0$ coincides
with the discontinuity locus $\{0\}$ of $\bar{f}$. -/
theorem discontinuity_locus_vskScalarInterpolant_gaussian_step
    {f : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) → ℝ} (hf : f ⟨0, trivial⟩ ≠ 0) :
    let Ω₁ : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let κ : augDomain Ω₁ Ω₁ → augDomain Ω₁ Ω₁ → ℝ := fun u v ↦ Real.exp (-‖u.1 - v.1‖ ^ 2)
    let fBar : Ω₁ → ℝ := fun x ↦ if 0 ≤ x.1 0 then 1 else 0
    let x₀ : Ω₁ := ⟨0, trivial⟩
    {z : Ω₁ | ¬ ContinuousAt (vskScalarInterpolant κ fBar (fun _ : Fin 1 ↦ x₀) f) z} =
      {z : Ω₁ | ¬ ContinuousAt fBar z} := by
  intro Ω₁ κ fBar x₀
  have hset :
      {z : univ1D | ¬ ContinuousAt
        (vskScalarInterpolant gaussianKernel1DAug heavisideStep1D
          (fun _ : Fin 1 ↦ origin1D) f) z} =
      {z : univ1D | ¬ ContinuousAt
        (fun w ↦ vskScalarKernel gaussianKernel1DAug heavisideStep1D w origin1D) z} := by
    ext z
    simp only [Set.mem_ofPred_eq, not_iff_not]
    constructor
    · intro hcont
      have heq : (fun w ↦ vskScalarKernel gaussianKernel1DAug heavisideStep1D w origin1D) =
          fun w ↦ (f origin1D)⁻¹ *
            vskScalarInterpolant gaussianKernel1DAug heavisideStep1D
              (fun _ : Fin 1 ↦ origin1D) f w := by
        ext w
        rw [vskScalarInterpolant_one_node_gaussian_step_eq f w, inv_mul_cancel_left₀ hf]
      rw [heq]; exact continuousAt_const.mul hcont
    · intro hcont
      rw [funext (vskScalarInterpolant_one_node_gaussian_step_eq f)]
      exact continuousAt_const.mul hcont
  exact hset.trans discontinuity_locus_vskScalarKernel_gaussian_step.1

end ContinuityAndDiscontinuity

end Papers.arxiv_2407_10651.VariablyScaledKernel
