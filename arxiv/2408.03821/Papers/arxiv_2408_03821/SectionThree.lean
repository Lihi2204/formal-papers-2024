module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Franz Gmeineder,
   Sebastian Holthausen, Robert J. Martin, Patrizio Neff, "The Biot stress -- right stretch
   relation for the compressible Neo-Hooke-Ciarlet-Geymonat model and Rivlin's cube problem",
   arXiv:2408.03821v1, https://arxiv.org/abs/2408.03821. Original paper Copyright © 2024
   Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.IsotropicStrongMonotonicity
public import Papers.arxiv_2408_03821.PolarDivergence
public import Papers.arxiv_2408_03821.Stability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 3 Constitutive Requirements: 3D Invertibility, Monotonicity, and `C^2` Regularity

Formalization of Sections 3.1 and 3.2 (`\label{ips}`, `\label{ips2}`) from `arXiv:2408.03821v1`,
together with $C^2$ regularity and Jacobian bridges for `cgEnergy` and `cgPrincipalEnergy`:

1. **Invertibility (Section 3.1)**:
   3D specializations of Theorem 3.1 (`\label{theorem:invertibility}`), Proposition 3.2
   (`\label{invprop}`), Corollary 3.3 (`\label{corinvprop}`), and Corollary 3.4
   (`\label{corinvprop1}`).
2. **Hilbert-monotonicity (Section 3.2)**:
   3D specializations of Theorem 3.9 (`\label{theorem:mainResult}`) and hyperelastic potential
   equivalences for weak, strict, and strong monotonicity, plus `C^2` regularity of `cgEnergy`
   and `cgPrincipalEnergy` and the Jacobian identity `fderivMatrix (cgPrincipalBiot M) =
   cgPrincipalBiotJac M`.

## Main declarations

- Section 3.1 3D invertibility:
  `Papers.«arxiv-2408.03821».isotropicTensorFun3_injOn_iff`,
  `Papers.«arxiv-2408.03821».isotropicTensorFun3_surjOn_iff`,
  `Papers.«arxiv-2408.03821».isotropicTensorFun3_bijOn_iff`,
  `Papers.«arxiv-2408.03821».symmTensorMap3_globalDiffeomorph`,
  `Papers.«arxiv-2408.03821».symmTensorMap3_posDef_inverse_of_comp_exp`,
  `Papers.«arxiv-2408.03821».symmTensorMap3_posDef_inverse_of_posOrthant`.
- Section 3.2 3D monotonicity & potential bridges:
  `Papers.«arxiv-2408.03821».isotropicTensorFun3_hilbertMonotone_iff`,
  `Papers.«arxiv-2408.03821».isotropicTensorFun3_strictHilbertMonotone_iff`,
  `Papers.«arxiv-2408.03821».symmTensorMap3_strongHilbertMonotone_iff`,
  `Papers.«arxiv-2408.03821».isotropicTensorFun3_hilbertMonotone_of_potential`,
  `Papers.«arxiv-2408.03821».symmTensorMap3_strongHilbertMonotone_of_potential`.
- Regularity & Jacobian bridges:
  `Papers.«arxiv-2408.03821».contDiff_det_fin3`,
  `Papers.«arxiv-2408.03821».isOpen_det_pos_fin3`,
  `Papers.«arxiv-2408.03821».contDiffOn_cgEnergy`,
  `Papers.«arxiv-2408.03821».contDiffOn_cgPrincipalEnergy`,
  `Papers.«arxiv-2408.03821».fderivMatrix_cgPrincipalBiot`.

## Source correspondence

- `main-file2.tex` (`arXiv:2408.03821v1`), Section 3.1
  (Theorem `\ref{theorem:invertibility}`, Proposition `\ref{invprop}`, Corollaries
  `\ref{corinvprop}` and `\ref{corinvprop1}`) and Section 3.2 (Theorem `\ref{theorem:mainResult}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_03821

open Filter Finset Matrix Set Topology
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 3.1: 3D Invertibility Criteria -/

section InvertibilityThreeD

/-- Theorem 3.1 (i): `isotropicTensorFun f` is injective on `PosDefMatrix 3` iff `f` is injective
on `PosOrthant 3`. -/
theorem isotropicTensorFun3_injOn_iff {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf : Elasticity.IsPermSymmVec f (Elasticity.PosOrthant 3)) :
    Set.InjOn (Elasticity.isotropicTensorFun f) (Elasticity.PosDefMatrix 3) ↔
      Set.InjOn f (Elasticity.PosOrthant 3) :=
  Elasticity.injOn_isotropicTensorFun_posDef_iff hf

/-- Theorem 3.1 (ii): `isotropicTensorFun f` maps `PosDefMatrix 3` onto `SymmMatrix 3` iff `f`
maps `PosOrthant 3` onto `Set.univ`. -/
theorem isotropicTensorFun3_surjOn_iff {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf : Elasticity.IsPermSymmVec f (Elasticity.PosOrthant 3)) :
    Set.SurjOn (Elasticity.isotropicTensorFun f) (Elasticity.PosDefMatrix 3)
        (Elasticity.SymmMatrix 3) ↔
      Set.SurjOn f (Elasticity.PosOrthant 3) Set.univ :=
  Elasticity.surjOn_isotropicTensorFun_posDef_iff hf

/-- Theorem 3.1 (bijectivity): `isotropicTensorFun f` is a bijection from `PosDefMatrix 3` onto
`SymmMatrix 3` iff `f` is a bijection from `PosOrthant 3` onto `Set.univ`. -/
theorem isotropicTensorFun3_bijOn_iff {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf : Elasticity.IsPermSymmVec f (Elasticity.PosOrthant 3)) :
    Set.BijOn (Elasticity.isotropicTensorFun f) (Elasticity.PosDefMatrix 3)
        (Elasticity.SymmMatrix 3) ↔
      Set.BijOn f (Elasticity.PosOrthant 3) Set.univ :=
  Elasticity.bijOn_isotropicTensorFun_posDef_iff hf

/-- Proposition 3.2 (`\label{invprop}`): Hadamard–Katriel global $C^1$ diffeomorphism criterion on
`Sym(3)` for isotropic tensor functions. -/
theorem symmTensorMap3_globalDiffeomorph {ftilde : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf_symm : Elasticity.IsPermSymmVec ftilde Set.univ)
    (hcont : ContDiff ℝ 1 (Elasticity.symmTensorMap ftilde))
    (hinv : ∀ x : Fin 3 → ℝ, (fderiv ℝ ftilde x).IsInvertible)
    (hcoercive : Tendsto (fun x : Fin 3 → ℝ ↦ ‖ftilde x‖) (cocompact (Fin 3 → ℝ)) atTop) :
    IsContDiffDiffeomorph ℝ 1 (Elasticity.symmTensorMap ftilde) :=
  Elasticity.isContDiffDiffeomorph_symmTensorMap hf_symm hcont hinv hcoercive

/-- Corollary 3.3 (`\label{corinvprop}`): global $C^1$ invertibility on `Sym++(3)` via the
Hencky logarithmic composition `f ∘ exp`. -/
theorem symmTensorMap3_posDef_inverse_of_comp_exp {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf_symm : Elasticity.IsPermSymmVec f (Elasticity.PosOrthant 3))
    (hcont : ContDiffOn ℝ 1 (Elasticity.symmTensorMap f)
      {U : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) | U.val.PosDef})
    (hinv : ∀ x : Fin 3 → ℝ, (fderiv ℝ (f ∘ fun y i ↦ Real.exp (y i)) x).IsInvertible)
    (hcoercive : Tendsto (fun x : Fin 3 → ℝ ↦ ‖(f ∘ fun y i ↦ Real.exp (y i)) x‖)
      (cocompact (Fin 3 → ℝ)) atTop) :
    ∃ G : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) → selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ),
      ContDiff ℝ 1 G ∧ (∀ S, (G S).val.PosDef) ∧
      (∀ U : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ), U.val.PosDef →
        G (Elasticity.symmTensorMap f U) = U) ∧
      (∀ S : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ), Elasticity.symmTensorMap f (G S) = S) :=
  Elasticity.exists_posDef_contDiff_inverse_of_comp_exp hf_symm hcont hinv hcoercive

/-- Corollary 3.4 (`\label{corinvprop1}`): global $C^1$ invertibility on `Sym++(3)` directly on
`PosOrthant 3` with logarithmic coercivity. -/
theorem symmTensorMap3_posDef_inverse_of_posOrthant {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf_symm : Elasticity.IsPermSymmVec f (Elasticity.PosOrthant 3))
    (hcont : ContDiffOn ℝ 1 (Elasticity.symmTensorMap f)
      {U : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) | U.val.PosDef})
    (hinv : ∀ v ∈ Elasticity.PosOrthant 3, (fderiv ℝ f v).IsInvertible)
    (hcoercive : ∀ R : ℝ, ∃ M : ℝ, ∀ v ∈ Elasticity.PosOrthant 3,
      M ≤ ‖fun i ↦ Real.log (v i)‖ → R ≤ ‖f v‖) :
    ∃ G : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) → selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ),
      ContDiff ℝ 1 G ∧ (∀ S, (G S).val.PosDef) ∧
      (∀ U : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ), U.val.PosDef →
        G (Elasticity.symmTensorMap f U) = U) ∧
      (∀ S : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ), Elasticity.symmTensorMap f (G S) = S) :=
  Elasticity.exists_posDef_contDiff_inverse_of_posOrthant hf_symm hcont hinv hcoercive

end InvertibilityThreeD

/-! ### Section 3.2: 3D Hilbert-Monotonicity and Regularity Bridges -/

section MonotonicityAndRegularity

/-- Theorem 3.9 (weak): Hilbert-monotonicity of `isotropicTensorFun f` on `Sym++(3)` iff
vector monotonicity of `f` on `PosOrthant 3`. -/
theorem isotropicTensorFun3_hilbertMonotone_iff {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf_symm : Elasticity.IsPermSymmVec f (Elasticity.PosOrthant 3)) :
    Elasticity.IsHilbertMonotone (Elasticity.isotropicTensorFun f) ↔
      Elasticity.IsVectorMonotone f :=
  Elasticity.isHilbertMonotone_isotropicTensorFun_iff hf_symm

/-- Theorem 3.9 (strict): strict Hilbert-monotonicity of `isotropicTensorFun f` on `Sym++(3)`
iff strict vector monotonicity of `f` on `PosOrthant 3`. -/
theorem isotropicTensorFun3_strictHilbertMonotone_iff {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf_symm : Elasticity.IsPermSymmVec f (Elasticity.PosOrthant 3)) :
    Elasticity.IsStrictHilbertMonotone (Elasticity.isotropicTensorFun f) ↔
      Elasticity.IsStrictVectorMonotone f :=
  Elasticity.isStrictHilbertMonotone_isotropicTensorFun_iff hf_symm

/-- Theorem 3.9 (strong): strong Hilbert-monotonicity of `symmTensorMap f` iff strong vector
monotonicity of `f` on `PosOrthant 3`. -/
theorem symmTensorMap3_strongHilbertMonotone_iff {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf_symm : Elasticity.IsPermSymmVec f (Elasticity.PosOrthant 3))
    (hcont : ContDiffOn ℝ 1 (Elasticity.symmTensorMap f)
      {U : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) | U.val.PosDef}) :
    Elasticity.IsStrongHilbertMonotone (Elasticity.symmTensorMap f) ↔
      Elasticity.IsStrongVectorMonotone f :=
  Elasticity.isStrongHilbertMonotone_symmTensorMap_iff hf_symm hcont

/-- Hyperelastic potential equivalence (weak): for `f = D g` with $C^2$ potential `g`,
Hilbert-monotonicity holds iff `D T̂(v)` is positive semidefinite on `PosOrthant 3`. -/
theorem isotropicTensorFun3_hilbertMonotone_of_potential {g : (Fin 3 → ℝ) → ℝ}
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf_symm : Elasticity.IsPermSymmVec f (Elasticity.PosOrthant 3))
    (hg : ContDiffOn ℝ 2 g (Elasticity.PosOrthant 3))
    (hf_grad : ∀ v ∈ Elasticity.PosOrthant 3, ∀ h : Fin 3 → ℝ, fderiv ℝ g v h = f v ⬝ᵥ h) :
    Elasticity.IsHilbertMonotone (Elasticity.isotropicTensorFun f) ↔
      ∀ v ∈ Elasticity.PosOrthant 3, (Elasticity.fderivMatrix f v).PosSemidef :=
  Elasticity.isHilbertMonotone_of_hasFDerivAt_dot hf_symm hg hf_grad

/-- Hyperelastic potential equivalence (strong): for `f = D g` with $C^2$ potential `g`, strong
Hilbert-monotonicity holds iff `D T̂(v)` is positive definite on `PosOrthant 3`. -/
theorem symmTensorMap3_strongHilbertMonotone_of_potential {g : (Fin 3 → ℝ) → ℝ}
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hf_symm : Elasticity.IsPermSymmVec f (Elasticity.PosOrthant 3))
    (hcont : ContDiffOn ℝ 1 (Elasticity.symmTensorMap f)
      {U : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) | U.val.PosDef})
    (hg : ContDiffOn ℝ 2 g (Elasticity.PosOrthant 3))
    (hf_grad : ∀ v ∈ Elasticity.PosOrthant 3, ∀ h : Fin 3 → ℝ, fderiv ℝ g v h = f v ⬝ᵥ h) :
    Elasticity.IsStrongHilbertMonotone (Elasticity.symmTensorMap f) ↔
      ∀ v ∈ Elasticity.PosOrthant 3, (Elasticity.fderivMatrix f v).PosDef :=
  Elasticity.isStrongHilbertMonotone_of_hasFDerivAt_dot hf_symm hcont hg hf_grad

/-- The `3 × 3` real determinant is of class $C^2$. -/
theorem contDiff_det_fin3 :
    ContDiff ℝ 2 (Matrix.det : Matrix (Fin 3) (Fin 3) ℝ → ℝ) := by
  let e (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun F ↦ F i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have he : ∀ i j F, e i j F = F i j := fun _ _ _ ↦ rfl
  have hdet_eq : (Matrix.det : Matrix (Fin 3) (Fin 3) ℝ → ℝ) = fun F ↦
      e 0 0 F * e 1 1 F * e 2 2 F + e 0 1 F * e 1 2 F * e 2 0 F +
        e 0 2 F * e 1 0 F * e 2 1 F -
        e 0 2 F * e 1 1 F * e 2 0 F - e 0 1 F * e 1 0 F * e 2 2 F -
        e 0 0 F * e 1 2 F * e 2 1 F := by
    funext F; rw [det_fin_three]; simp only [he]; ring
  rw [hdet_eq]
  have hcd : ∀ i j, ContDiff ℝ 2 (e i j) := fun i j ↦ (e i j).contDiff.of_le le_top
  have p1 := ((hcd 0 0).mul (hcd 1 1)).mul (hcd 2 2)
  have p2 := ((hcd 0 1).mul (hcd 1 2)).mul (hcd 2 0)
  have p3 := ((hcd 0 2).mul (hcd 1 0)).mul (hcd 2 1)
  have p4 := ((hcd 0 2).mul (hcd 1 1)).mul (hcd 2 0)
  have p5 := ((hcd 0 1).mul (hcd 1 0)).mul (hcd 2 2)
  have p6 := ((hcd 0 0).mul (hcd 1 2)).mul (hcd 2 1)
  exact ((((p1.add p2).add p3).sub p4).sub p5).sub p6

/-- `GL⁺(3)` (`{F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det}`) is open. -/
theorem isOpen_det_pos_fin3 :
    IsOpen {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det} :=
  isOpen_lt continuous_const contDiff_det_fin3.continuous

/-- Regularity of `cgEnergy M` on `GL⁺(3)`: `cgEnergy M` is of class $C^2$ on
`{F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det}`. -/
theorem contDiffOn_cgEnergy (M : ℝ) :
    ContDiffOn ℝ 2 (cgEnergy M) {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det} := by
  have hnorm_sq : ContDiff ℝ 2 (fun F : Matrix (Fin 3) (Fin 3) ℝ ↦ ‖F‖ ^ 2) := by
    have heq : (fun F : Matrix (Fin 3) (Fin 3) ℝ ↦ ‖F‖ ^ 2) =
        fun F ↦ ∑ i : Fin 3, ∑ j : Fin 3, (F i j) ^ 2 := by
      funext F
      rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
      simp only [sq]
    rw [heq]
    refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
    let e : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun F ↦ F i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact e.contDiff.pow 2
  have hlog : ContDiffOn ℝ 2 Real.log {x : ℝ | 0 < x} :=
    (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx).of_le le_top
  have hvol : ContDiffOn ℝ 2 (fun F : Matrix (Fin 3) (Fin 3) ℝ ↦ hCGNormalized M F.det)
      {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det} := by
    have hlog_det := hlog.comp
      (contDiff_det_fin3.contDiffOn (s := {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det}))
      fun F hF ↦ hF
    rw [show (fun F : Matrix (Fin 3) (Fin 3) ℝ ↦ hCGNormalized M F.det) =
        fun F ↦ -Real.log F.det +
          (M / 4 - 1 / 6) * (F.det ^ 2 - 2 * Real.log F.det - 1) from
      funext fun F ↦ hCGNormalized_def M F.det]
    exact hlog_det.neg.add (contDiffOn_const.mul
      ((((contDiff_det_fin3.pow 2).contDiffOn).sub
        (contDiffOn_const.mul hlog_det)).sub contDiffOn_const))
  rw [show cgEnergy M = fun F ↦ (1 / 2 : ℝ) * ‖F‖ ^ 2 + hCGNormalized M F.det from
    funext fun F ↦ cgEnergy_def M F]
  exact (contDiffOn_const.mul hnorm_sq.contDiffOn).add hvol

/-- Regularity of `cgPrincipalEnergy M`: `cgPrincipalEnergy M` is of class $C^2$ on
`PosOrthant 3`. -/
theorem contDiffOn_cgPrincipalEnergy (M : ℝ) :
    ContDiffOn ℝ 2 (cgPrincipalEnergy M) (Elasticity.PosOrthant 3) := by
  let diagCLM : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.diagonal, map_add' := fun x y ↦ (Matrix.diagonal_add x y).symm
      map_smul' := fun r x ↦ by simp [Matrix.diagonal_smul] }
  have hmaps : Set.MapsTo diagCLM (Elasticity.PosOrthant 3)
      {F : Matrix (Fin 3) (Fin 3) ℝ | 0 < F.det} := fun v hv ↦ by
    change 0 < (Matrix.diagonal v).det
    rw [det_diagonal, Fin.prod_univ_three]
    exact mul_pos (mul_pos (hv 0) (hv 1)) (hv 2)
  refine ((contDiffOn_cgEnergy M).comp diagCLM.contDiff.contDiffOn hmaps).congr fun v hv ↦ ?_
  have hO : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Submonoid.one_mem _
  have heq := cgEnergy_eq_cgPrincipalEnergy_of_pos M hv hO
  change cgPrincipalEnergy M v = cgEnergy M (Matrix.diagonal v)
  simpa only [transpose_one, Matrix.one_mul, Matrix.mul_one] using heq.symm

/-- `Elasticity.fderivMatrix (cgPrincipalBiot M) v = cgPrincipalBiotJac M v` for all
`v ∈ PosOrthant 3`. -/
theorem fderivMatrix_cgPrincipalBiot (M : ℝ) {v : Fin 3 → ℝ} (hv : v ∈ Elasticity.PosOrthant 3) :
    Elasticity.fderivMatrix (cgPrincipalBiot M) v = cgPrincipalBiotJac M v := by
  ext i j
  rw [Elasticity.fderivMatrix_apply, (hasFDerivAt_cgPrincipalBiot M hv).fderiv]
  rw [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec, dotProduct_single, mul_one]

end MonotonicityAndRegularity

end Papers.arxiv_2408_03821
