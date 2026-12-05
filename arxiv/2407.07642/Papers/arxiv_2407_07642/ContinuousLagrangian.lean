module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Offen, "Machine learning of
   discrete field theories with guaranteed convergence and uncertainty quantification",
   arXiv:2407.07642, https://arxiv.org/abs/2407.07642. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, "Machine learning of discrete field theories with guaranteed convergence and
uncertainty quantification", arXiv:2407.07642, https://arxiv.org/abs/2407.07642.
Original paper copyright (c) 2024 Christian Offen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2407_07642/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Continuous Lagrangian Field Theories, Gauge Equivalence, and Affine Linear Motions

Formalization of the continuous variational calculus background from Introduction §1 and
Appendix A (`app:ContinuousLagrangianDensities`) of Christian Offen, *Machine learning of
discrete field theories with guaranteed convergence and uncertainty quantification*
(`arXiv:2407.07642v1`), modeled directly on `EuclideanSpace ℝ (Fin n)`, `EuclideanSpace ℝ (Fin d)`,
`fderiv`, `deriv`, and `Matrix`.

## Main declarations

* **Coordinate derivatives and jets**: `partialDeriv`, `partialDeriv_comm`, `fieldGrad`,
  `fieldHess`, `fieldHess_symm`.
* **Continuous Euler–Lagrange operators**: `lagrangianPartialU`, `lagrangianPartialGrad`,
  `lagrangianHessGradGrad`, `lagrangianHessGradU`, `contELField`, `contELJet`,
  `contELField_apply_eq_contELJet`, `contELField_eq_contELJet`.
* **ODE specialization ($n = 1$)**: `odeToFieldLagrangian`, `odeGradU`, `odeGradVel`,
  `odeMixedHessian`, `odeVelHessian`, `contELODE`, `contELODE_ofLp_eq_mulVec`,
  `contELODE_eq_matrix`, `contELODE_eq_contELJet`, `contELField_odeToFieldLagrangian_eq_contELODE`.
* **Scalar mixed-partial correction & counterexample**: `eqELContinuousTruncated`,
  `contELField_eq_eqELContinuousTruncated_add_mixed`, `scalarTotalDerivLagrangian`,
  `scalarIdentityField`, `contELField_scalarTotalDerivLagrangian_eq_zero`,
  `eqELContinuousTruncated_scalarTotalDerivLagrangian`, `eqELContinuousTruncated_ne_contELField`.
* **Total divergences, null-Lagrangians & gauge equivalence**: `contTotalDiv`,
  `contTotalDiv_eq_sum_partialDeriv_comp`, `contELJet_contTotalDiv_apply_eq_zero`,
  `contELJet_contTotalDiv_eq_zero`, `contELField_contTotalDiv_apply_eq_zero`,
  `contELField_contTotalDiv_eq_zero`, `IsContGaugeEquiv`, `IsContAlternativeLagrangian`,
  `IsContGaugeEquiv.isContAlternativeLagrangian`, `contELJet_smul_add_contTotalDiv_add_const`,
  `contELField_smul_add_contTotalDiv_add_const`, `isContGaugeEquiv_smul_add_contTotalDiv_add_const`,
  `isContAlternativeLagrangian_smul_add_contTotalDiv_add_const`.
* **Affine linear motions & alternative Lagrangians witness**: `hessian`, `isSymm_hessian`,
  `kineticODELagrangian`, `contELODE_kineticODELagrangian_ofLp`, `contELODE_kineticODELagrangian`,
  `contELODE_kineticODELagrangian_eq_zero_iff`, `forall_deriv_deriv_eq_zero_iff_exists_affine`,
  `forall_contELODE_kineticODELagrangian_eq_zero_iff_exists_affine`, `freeKinetic1D`,
  `quarticKinetic1D`, `isUnit_hessian_freeKinetic1D`, `isUnit_hessian_quarticKinetic1D`,
  `isContAlternativeLagrangian_freeKinetic1D_quarticKinetic1D`,
  `not_isContGaugeEquiv_freeKinetic1D_quarticKinetic1D`,
  `alternative_and_not_gaugeEquiv_freeKinetic1D_quarticKinetic1D`.

## Source correspondence

Read against `Introduction.tex` (lines 18–35) and
`Appendix.tex` (lines 1–87):

* `\label{eq:ELContinuous}` (`Introduction.tex`, lines 27–33): `contELField`,
  `eqELContinuousTruncated`, `contELField_eq_eqELContinuousTruncated_add_mixed`,
  `eqELContinuousTruncated_ne_contELField`.
* `\label{app:ContinuousLagrangianDensities}` §A.1 (`Appendix.tex`, lines 7–26): `contELField`,
  `contELJet`, `contELField_apply_eq_contELJet`, `contELField_eq_contELJet`.
* `\label{eq:ELODE}` (`Appendix.tex`, lines 27–33): `contELODE`, `contELODE_ofLp_eq_mulVec`,
  `contELODE_eq_matrix`, `contELField_odeToFieldLagrangian_eq_contELODE`.
* `\label{app:ContinuousLagrangianDensities}` §A.2 (`Appendix.tex`, lines 34–73): `contTotalDiv`,
  `contELJet_contTotalDiv_eq_zero`, `contELField_contTotalDiv_eq_zero`, `IsContGaugeEquiv`,
  `IsContAlternativeLagrangian`, `isContGaugeEquiv_smul_add_contTotalDiv_add_const`.
* Affine linear motions (`Appendix.tex`, lines 74–79): `hessian`,
  `contELODE_kineticODELagrangian_ofLp`, `contELODE_kineticODELagrangian_eq_zero_iff`,
  `forall_deriv_deriv_eq_zero_iff_exists_affine`,
  `alternative_and_not_gaugeEquiv_freeKinetic1D_quarticKinetic1D`.

## Formalization Notes

* **`Introduction.tex`, line 30**: The second displayed equality
  omits the mixed partial derivative sum $+\sum_{k=1}^n \frac{\partial^2 L}{\partial u_{t_k}
  \partial u} u_{t_k}$ (included in `Appendix.tex`, line 15); for $n = 1, d = 1$, $L(u, u_t) =
  u \cdot u_t$ along $u(t) = t$ gives $\mathrm{EL}(L)(u) = 0$ while the truncated formula gives
  $-1 \neq 0$ (`eqELContinuousTruncated_ne_contELField`).
* **Index typos in `Appendix.tex`, lines 9, 15, and 59**: Line 9 writes $(u^1, \ldots, u^n)$ for
  $(u^1, \ldots, u^d)$; line 15 writes $u^s_{t_l}$ for $u^s_{t_k}$; and line 59 writes $F^j$ for
  $F^k$ in $\mathrm{div}_t F$. Formalized in corrected form in `contELJet` and `contTotalDiv`.
-/

public section

open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2407_07642

local notation:max "Euc " m:max => EuclideanSpace ℝ (Fin m)

/-! ### 1. Coordinate Partial Derivatives and Field Jets -/

section CoordinateCalculus

variable {m n d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem fderiv_smul_real {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (ρ : ℝ) (f : F → G) (x : F) :
    fderiv ℝ (ρ • f) x = ρ • fderiv ℝ f x := by
  by_cases hρ : ρ = 0
  · subst hρ; simp
  · by_cases hf : DifferentiableAt ℝ f x
    · exact fderiv_const_smul hf ρ
    · have hρf : ¬ DifferentiableAt ℝ (ρ • f) x := fun h ↦
        hf (by simpa [inv_smul_smul₀ hρ] using h.const_smul ρ⁻¹)
      simp [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hρf]

/-- The $i$-th **coordinate partial derivative** of
$f : \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,m) \to E$ at $x$, defined via `fderiv`
along `EuclideanSpace.single i 1`. -/
noncomputable def partialDeriv (f : Euc m → E) (i : Fin m) (x : Euc m) : E :=
  fderiv ℝ f x (EuclideanSpace.single i 1)
theorem partialDeriv_def (f : Euc m → E) (i : Fin m) (x : Euc m) :
    partialDeriv f i x = fderiv ℝ f x (EuclideanSpace.single i 1) := by rfl

@[simp] theorem partialDeriv_const (c : E) (i : Fin m) (x : Euc m) :
    partialDeriv (fun _ ↦ c) i x = 0 := by simp [partialDeriv]
@[simp, grind =] theorem partialDeriv_zero (i : Fin m) (x : Euc m) :
    partialDeriv (0 : Euc m → E) i x = 0 := by simp [partialDeriv]
@[simp, grind =] theorem partialDeriv_smul (ρ : ℝ) (f : Euc m → E) (i : Fin m) (x : Euc m) :
    partialDeriv (ρ • f) i x = ρ • partialDeriv f i x := by simp [partialDeriv, fderiv_smul_real]
@[simp] theorem partialDeriv_add_const (f : Euc m → E) (c : E) (i : Fin m) (x : Euc m) :
    partialDeriv (fun y ↦ f y + c) i x = partialDeriv f i x := by
  simp [partialDeriv, fderiv_add_const]

theorem partialDeriv_add {f g : Euc m → E} {x : Euc m} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin m) :
    partialDeriv (f + g) i x = partialDeriv f i x + partialDeriv g i x := by
  simp [partialDeriv, fderiv_add hf hg]

theorem partialDeriv_sub {f g : Euc m → E} {x : Euc m} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin m) :
    partialDeriv (f - g) i x = partialDeriv f i x - partialDeriv g i x := by
  simp [partialDeriv, fderiv_sub hf hg]

/-- **Schwarz's theorem for Euclidean coordinate partial derivatives**: if $f$ is $C^2$ at $x$,
then $\partial_j (\partial_i f)(x) = \partial_i (\partial_j f)(x)$. -/
theorem partialDeriv_comm {f : Euc m → E} {x : Euc m} (hf : ContDiffAt ℝ 2 f x) (i j : Fin m) :
    partialDeriv (partialDeriv f i) j x = partialDeriv (partialDeriv f j) i x := by
  let evi := ContinuousLinearMap.apply ℝ E (EuclideanSpace.single i (1 : ℝ))
  let evj := ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j (1 : ℝ))
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hi : HasFDerivAt (partialDeriv f i) (evi.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    evi.hasFDerivAt.comp x hdf.hasFDerivAt
  have hj : HasFDerivAt (partialDeriv f j) (evj.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    evj.hasFDerivAt.comp x hdf.hasFDerivAt
  simpa [partialDeriv, evi, evj, hi.fderiv, hj.fderiv] using
    (hf.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

private theorem euclidean_eq_sum_single (v : Euc m) :
    v = ∑ i : Fin m, v i • EuclideanSpace.single i 1 := by ext j; simp [Pi.single_apply]

private theorem clm_apply_euclidean_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Λ : Euc m →L[ℝ] F) (v : Euc m) : Λ v = ∑ i : Fin m, v i • Λ (EuclideanSpace.single i 1) := by
  conv_lhs => rw [euclidean_eq_sum_single v]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul Λ (v i) (EuclideanSpace.single i 1)

/-- The **first-order coordinate gradient** $\partial u(t) = (\partial_{t_k} u(t))_{k=1}^n$. -/
noncomputable def fieldGrad (u : Euc n → Euc d) (t : Euc n) (k : Fin n) : Euc d :=
  partialDeriv u k t
theorem fieldGrad_def (u : Euc n → Euc d) (t : Euc n) (k : Fin n) :
    fieldGrad u t k = partialDeriv u k t := by rfl

/-- The **second-order coordinate jet** $(\partial_{t_k} \partial_{t_l} u(t))_{k, l=1}^n$. -/
noncomputable def fieldHess (u : Euc n → Euc d) (t : Euc n) (k l : Fin n) : Euc d :=
  partialDeriv (fun τ ↦ fieldGrad u τ l) k t
theorem fieldHess_def (u : Euc n → Euc d) (t : Euc n) (k l : Fin n) :
    fieldHess u t k l = partialDeriv (fun τ ↦ fieldGrad u τ l) k t := by rfl

/-- Symmetry of second partial derivatives $\partial_{t_k} \partial_{t_l} u =
\partial_{t_l} \partial_{t_k} u$ for a $C^2$ field $u$. -/
theorem fieldHess_symm {u : Euc n → Euc d} (hu : ContDiff ℝ 2 u) (t : Euc n) (k l : Fin n) :
    fieldHess u t k l = fieldHess u t l k := partialDeriv_comm hu.contDiffAt l k

end CoordinateCalculus

/-! ### 2. Continuous Euler–Lagrange Operators and Chain-Rule Expansion -/

section ContinuousEulerLagrange

variable {n d : ℕ}

section Defs

variable (L : Euc d × (Fin n → Euc d) → ℝ)

/-- Partial derivative $\frac{\partial L}{\partial u^r}(u, \partial u)$ with respect to $u^r$. -/
noncomputable def lagrangianPartialU (r : Fin d) (z : Euc d × (Fin n → Euc d)) : ℝ :=
  fderiv ℝ L z (EuclideanSpace.single r 1, 0)
theorem lagrangianPartialU_def (r : Fin d) (z : Euc d × (Fin n → Euc d)) :
    lagrangianPartialU L r z = fderiv ℝ L z (EuclideanSpace.single r 1, 0) := by rfl

/-- Partial derivative $\frac{\partial L}{\partial u^r_{t_k}}(u, \partial u)$ with respect to
$u^r_{t_k}$. -/
noncomputable def lagrangianPartialGrad (k : Fin n) (r : Fin d) (z : Euc d × (Fin n → Euc d)) : ℝ :=
  fderiv ℝ L z (0, Pi.single k (EuclideanSpace.single r 1))
theorem lagrangianPartialGrad_def (k : Fin n) (r : Fin d) (z : Euc d × (Fin n → Euc d)) :
    lagrangianPartialGrad L k r z =
      fderiv ℝ L z (0, Pi.single k (EuclideanSpace.single r 1)) := by rfl

/-- Second partial derivative
$\frac{\partial^2 L}{\partial u^r_{t_k} \partial u^s_{t_l}}(u, \partial u)$. -/
noncomputable def lagrangianHessGradGrad (k l : Fin n) (r s : Fin d)
    (z : Euc d × (Fin n → Euc d)) : ℝ :=
  fderiv ℝ (lagrangianPartialGrad L k r) z (0, Pi.single l (EuclideanSpace.single s 1))
theorem lagrangianHessGradGrad_def (k l : Fin n) (r s : Fin d) (z : Euc d × (Fin n → Euc d)) :
    lagrangianHessGradGrad L k l r s z =
      fderiv ℝ (lagrangianPartialGrad L k r) z (0, Pi.single l (EuclideanSpace.single s 1)) := by
  rfl

/-- Mixed second partial derivative
$\frac{\partial^2 L}{\partial u^r_{t_k} \partial u^s}(u, \partial u)$. -/
noncomputable def lagrangianHessGradU (k : Fin n) (r s : Fin d) (z : Euc d × (Fin n → Euc d)) : ℝ :=
  fderiv ℝ (lagrangianPartialGrad L k r) z (EuclideanSpace.single s 1, 0)
theorem lagrangianHessGradU_def (k : Fin n) (r s : Fin d) (z : Euc d × (Fin n → Euc d)) :
    lagrangianHessGradU L k r s z =
      fderiv ℝ (lagrangianPartialGrad L k r) z (EuclideanSpace.single s 1, 0) := by rfl

/-- The **continuous Euler–Lagrange operator** on fields, with $r$-th component
$\sum_{k=1}^n \frac{\partial}{\partial t_k}\left(\frac{\partial L}{\partial u^r_{t_k}}(u(t),
\partial u(t))\right) - \frac{\partial L}{\partial u^r}(u(t), \partial u(t))$. -/
noncomputable def contELField (u : Euc n → Euc d) (t : Euc n) : Euc d :=
  WithLp.toLp 2 fun r ↦
    (∑ k : Fin n, partialDeriv (fun τ ↦ lagrangianPartialGrad L k r (u τ, fieldGrad u τ)) k t) -
      lagrangianPartialU L r (u t, fieldGrad u t)
theorem contELField_def (u : Euc n → Euc d) (t : Euc n) :
    contELField L u t = WithLp.toLp 2 fun r ↦
      (∑ k : Fin n, partialDeriv (fun τ ↦ lagrangianPartialGrad L k r (u τ, fieldGrad u τ)) k t) -
        lagrangianPartialU L r (u t, fieldGrad u t) := by rfl
@[simp, grind =] theorem contELField_apply (u : Euc n → Euc d) (t : Euc n) (r : Fin d) :
    contELField L u t r =
      (∑ k : Fin n, partialDeriv (fun τ ↦ lagrangianPartialGrad L k r (u τ, fieldGrad u τ)) k t) -
        lagrangianPartialU L r (u t, fieldGrad u t) := by rfl

/-- The **jet-space continuous Euler–Lagrange operator**, with $r$-th component
$\sum_{k, l, s} \frac{\partial^2 L}{\partial u^r_{t_k} \partial u^s_{t_l}} u^s_{t_k, t_l}
+ \sum_{k, s} \frac{\partial^2 L}{\partial u^r_{t_k} \partial u^s} u^s_{t_k}
- \frac{\partial L}{\partial u^r}$. -/
noncomputable def contELJet (uVal : Euc d) (uGrad : Fin n → Euc d)
    (uHess : Fin n → Fin n → Euc d) : Euc d :=
  WithLp.toLp 2 fun r ↦
    (∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin d,
      lagrangianHessGradGrad L k l r s (uVal, uGrad) * uHess k l s) +
    (∑ k : Fin n, ∑ s : Fin d, lagrangianHessGradU L k r s (uVal, uGrad) * uGrad k s) -
    lagrangianPartialU L r (uVal, uGrad)
theorem contELJet_def (uVal : Euc d) (uGrad : Fin n → Euc d) (uHess : Fin n → Fin n → Euc d) :
    contELJet L uVal uGrad uHess = WithLp.toLp 2 fun r ↦
      (∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin d,
        lagrangianHessGradGrad L k l r s (uVal, uGrad) * uHess k l s) +
      (∑ k : Fin n, ∑ s : Fin d, lagrangianHessGradU L k r s (uVal, uGrad) * uGrad k s) -
      lagrangianPartialU L r (uVal, uGrad) := by rfl
@[simp, grind =] theorem contELJet_apply (uVal : Euc d) (uGrad : Fin n → Euc d)
    (uHess : Fin n → Fin n → Euc d) (r : Fin d) :
    contELJet L uVal uGrad uHess r =
      (∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin d,
        lagrangianHessGradGrad L k l r s (uVal, uGrad) * uHess k l s) +
      (∑ k : Fin n, ∑ s : Fin d, lagrangianHessGradU L k r s (uVal, uGrad) * uGrad k s) -
      lagrangianPartialU L r (uVal, uGrad) := by rfl

end Defs

@[simp, grind =] theorem contELField_zero (u : Euc n → Euc d) (t : Euc n) :
    contELField 0 u t = 0 := by ext r; simp [lagrangianPartialGrad, lagrangianPartialU]

@[simp, grind =] theorem contELJet_zero (uVal : Euc d) (uGrad : Fin n → Euc d)
    (uHess : Fin n → Fin n → Euc d) : contELJet 0 uVal uGrad uHess = 0 := by
  ext r
  have hpg : lagrangianPartialGrad (n := n) (d := d) 0 = 0 := by
    ext k r' z; simp [lagrangianPartialGrad]
  simp [lagrangianHessGradGrad, lagrangianHessGradU, hpg, lagrangianPartialU]

private theorem jet1_tangent_decomp (dv : Euc d) (dp : Fin n → Euc d) :
    (dv, dp) = (∑ s : Fin d, dv s • (EuclideanSpace.single s 1, (0 : Fin n → Euc d))) +
      (∑ l : Fin n, ∑ s : Fin d, dp l s • ((0 : Euc d), Pi.single l (EuclideanSpace.single s 1))) :=
  Prod.ext (by ext r; simp [Prod.fst_sum, Pi.single_apply])
    (by ext l' r; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply])

private theorem clm_apply_jet1_eq_sum (Λ : (Euc d × (Fin n → Euc d)) →L[ℝ] ℝ)
    (dv : Euc d) (dp : Fin n → Euc d) :
    Λ (dv, dp) = (∑ s : Fin d, dv s * Λ (EuclideanSpace.single s 1, 0)) +
      (∑ l : Fin n, ∑ s : Fin d, dp l s * Λ (0, Pi.single l (EuclideanSpace.single s 1))) := by
  conv_lhs => rw [jet1_tangent_decomp dv dp]
  rw [map_add, map_sum, map_sum]; congr 1
  · exact Finset.sum_congr rfl fun s _ ↦ by
      simpa [smul_eq_mul] using map_smul Λ (dv s) (EuclideanSpace.single s 1, (0 : Fin n → Euc d))
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
      simpa [smul_eq_mul] using map_smul Λ (dp l s)
        ((0 : Euc d), Pi.single l (EuclideanSpace.single s 1))

private theorem contDiff_one_lagrangianPartialGrad {L : Euc d × (Fin n → Euc d) → ℝ}
    (hL : ContDiff ℝ 2 L) (k : Fin n) (r : Fin d) : ContDiff ℝ 1 (lagrangianPartialGrad L k r) := by
  let ev : ((Euc d × (Fin n → Euc d)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (0, Pi.single k (EuclideanSpace.single r 1))
  exact ev.contDiff.comp (hL.fderiv_right (m := 1) le_rfl)

private theorem contDiff_one_fieldGrad_apply {u : Euc n → Euc d} (hu : ContDiff ℝ 2 u) (l : Fin n) :
    ContDiff ℝ 1 (fun τ ↦ fieldGrad u τ l) :=
  (ContinuousLinearMap.apply ℝ (Euc d) (EuclideanSpace.single l (1 : ℝ))).contDiff.comp
    (hu.fderiv_right (m := 1) le_rfl)

private theorem hasFDerivAt_jet1_field {u : Euc n → Euc d} (hu : ContDiff ℝ 2 u) (t : Euc n) :
    DifferentiableAt ℝ (fun τ ↦ (u τ, fieldGrad u τ)) t ∧
      ∀ k : Fin n, fderiv ℝ (fun τ ↦ (u τ, fieldGrad u τ)) t (EuclideanSpace.single k 1) =
        (fieldGrad u t k, fieldHess u t k) := by
  have hu1 : DifferentiableAt ℝ u t := hu.contDiffAt.differentiableAt (by simp)
  have hfg : ∀ l : Fin n, DifferentiableAt ℝ (fun τ ↦ fieldGrad u τ l) t :=
    fun l ↦ (contDiff_one_fieldGrad_apply hu l).contDiffAt.differentiableAt one_ne_zero
  have hfg_pi : DifferentiableAt ℝ (fieldGrad u) t := differentiableAt_pi.2 hfg
  refine ⟨hu1.prodMk hfg_pi, fun k ↦ ?_⟩
  rw [hu1.fderiv_prodMk hfg_pi, ContinuousLinearMap.prod_apply, fderiv_pi hfg]; rfl

/-- **Chain-rule expansion of the continuous Euler–Lagrange operator (component form)**: for any
$C^2$ Lagrangian $L$ and $C^2$ field $u$, each component of `contELField L u t` equals the
corresponding component of `contELJet L (u t) (fieldGrad u t) (fieldHess u t)`. -/
theorem contELField_apply_eq_contELJet {L : Euc d × (Fin n → Euc d) → ℝ} {u : Euc n → Euc d}
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u) (t : Euc n) (r : Fin d) :
    contELField L u t r = contELJet L (u t) (fieldGrad u t) (fieldHess u t) r := by
  obtain ⟨hjet_diff, hjet_fderiv⟩ := hasFDerivAt_jet1_field hu t
  have hterm : ∀ k : Fin n,
      partialDeriv (fun τ ↦ lagrangianPartialGrad L k r (u τ, fieldGrad u τ)) k t =
        (∑ l : Fin n, ∑ s : Fin d,
          lagrangianHessGradGrad L k l r s (u t, fieldGrad u t) * fieldHess u t k l s) +
        (∑ s : Fin d, lagrangianHessGradU L k r s (u t, fieldGrad u t) * fieldGrad u t k s) := by
    intro k
    have hg_diff : DifferentiableAt ℝ (lagrangianPartialGrad L k r) (u t, fieldGrad u t) :=
      (contDiff_one_lagrangianPartialGrad hL k r).contDiffAt.differentiableAt one_ne_zero
    change fderiv ℝ ((lagrangianPartialGrad L k r) ∘ fun τ ↦ (u τ, fieldGrad u τ)) t
      (EuclideanSpace.single k 1) = _
    rw [fderiv_comp t hg_diff hjet_diff, ContinuousLinearMap.comp_apply, hjet_fderiv k,
      clm_apply_jet1_eq_sum]
    simp only [lagrangianHessGradGrad, lagrangianHessGradU, mul_comm]; ring
  simp only [contELField_apply, contELJet_apply, Finset.sum_congr rfl fun k _ ↦ hterm k,
    Finset.sum_add_distrib]

/-- **Chain-rule expansion of the continuous Euler–Lagrange operator (vector form)**: for any $C^2$
Lagrangian $L$ and $C^2$ field $u$, `contELField L u t` agrees with
`contELJet L (u t) (fieldGrad u t) (fieldHess u t)`. -/
theorem contELField_eq_contELJet {L : Euc d × (Fin n → Euc d) → ℝ} {u : Euc n → Euc d}
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u) (t : Euc n) :
    contELField L u t = contELJet L (u t) (fieldGrad u t) (fieldHess u t) := by
  ext r; exact contELField_apply_eq_contELJet hL hu t r

end ContinuousEulerLagrange

/-! ### 3. Second-Order ODE Specialization ($n = 1$) -/

section ODESpecialization

variable {d : ℕ}

section Defs

variable (L : Euc d × Euc d → ℝ)

/-- Embeds an autonomous first-order ODE Lagrangian as an $n = 1$ field Lagrangian density. -/
def odeToFieldLagrangian (z : Euc d × (Fin 1 → Euc d)) : ℝ := L (z.1, z.2 0)
theorem odeToFieldLagrangian_def (z : Euc d × (Fin 1 → Euc d)) :
    odeToFieldLagrangian L z = L (z.1, z.2 0) := by rfl
@[simp, grind =] theorem odeToFieldLagrangian_apply (uVal : Euc d) (uGrad : Fin 1 → Euc d) :
    odeToFieldLagrangian L (uVal, uGrad) = L (uVal, uGrad 0) := by rfl

/-- Gradient $\frac{\partial L}{\partial u}(u, u_t)$ of an ODE Lagrangian with respect to $u$. -/
noncomputable def odeGradU (p : Euc d × Euc d) : Euc d :=
  WithLp.toLp 2 fun r ↦ fderiv ℝ L p (EuclideanSpace.single r 1, 0)
theorem odeGradU_def (p : Euc d × Euc d) :
    odeGradU L p = WithLp.toLp 2 fun r ↦ fderiv ℝ L p (EuclideanSpace.single r 1, 0) := by rfl
@[simp, grind =] theorem odeGradU_apply (p : Euc d × Euc d) (r : Fin d) :
    odeGradU L p r = fderiv ℝ L p (EuclideanSpace.single r 1, 0) := by rfl

/-- Conjugate momentum $\frac{\partial L}{\partial u_t}(u, u_t)$ of an ODE Lagrangian. -/
noncomputable def odeGradVel (p : Euc d × Euc d) : Euc d :=
  WithLp.toLp 2 fun r ↦ fderiv ℝ L p (0, EuclideanSpace.single r 1)
theorem odeGradVel_def (p : Euc d × Euc d) :
    odeGradVel L p = WithLp.toLp 2 fun r ↦ fderiv ℝ L p (0, EuclideanSpace.single r 1) := by rfl
@[simp, grind =] theorem odeGradVel_apply (p : Euc d × Euc d) (r : Fin d) :
    odeGradVel L p r = fderiv ℝ L p (0, EuclideanSpace.single r 1) := by rfl

/-- Mixed second-derivative matrix $\frac{\partial^2 L}{\partial u \partial u_t}(u, u_t)$, with
$(r, s)$-entry $\frac{\partial}{\partial u^s}\left(\frac{\partial L}{\partial u^r_t}\right)$. -/
noncomputable def odeMixedHessian (p : Euc d × Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r s ↦ fderiv ℝ (fun q ↦ odeGradVel L q r) p (EuclideanSpace.single s 1, 0)
theorem odeMixedHessian_def (p : Euc d × Euc d) : odeMixedHessian L p =
    Matrix.of fun r s ↦ fderiv ℝ (fun q ↦ odeGradVel L q r) p (EuclideanSpace.single s 1, 0) := by
  rfl
@[simp, grind =] theorem odeMixedHessian_apply (p : Euc d × Euc d) (r s : Fin d) :
    odeMixedHessian L p r s =
      fderiv ℝ (fun q ↦ odeGradVel L q r) p (EuclideanSpace.single s 1, 0) := by rfl

/-- Velocity Hessian matrix $\frac{\partial^2 L}{\partial u_t \partial u_t}(u, u_t)$, with
$(r, s)$-entry $\frac{\partial}{\partial u^s_t}\left(\frac{\partial L}{\partial u^r_t}\right)$. -/
noncomputable def odeVelHessian (p : Euc d × Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r s ↦ fderiv ℝ (fun q ↦ odeGradVel L q r) p (0, EuclideanSpace.single s 1)
theorem odeVelHessian_def (p : Euc d × Euc d) : odeVelHessian L p =
    Matrix.of fun r s ↦ fderiv ℝ (fun q ↦ odeGradVel L q r) p (0, EuclideanSpace.single s 1) := by
  rfl
@[simp, grind =] theorem odeVelHessian_apply (p : Euc d × Euc d) (r s : Fin d) :
    odeVelHessian L p r s =
      fderiv ℝ (fun q ↦ odeGradVel L q r) p (0, EuclideanSpace.single s 1) := by rfl

/-- The **ODE Euler–Lagrange operator** ($n = 1$) at $(u, u_t, u_{tt})$, defined via the $n = 1$
jet Euler–Lagrange operator of `odeToFieldLagrangian L`. -/
noncomputable def contELODE (uVal uVel uAcc : Euc d) : Euc d :=
  contELJet (odeToFieldLagrangian L) uVal (fun _ ↦ uVel) (fun _ _ ↦ uAcc)
theorem contELODE_def (uVal uVel uAcc : Euc d) :
    contELODE L uVal uVel uAcc =
      contELJet (odeToFieldLagrangian L) uVal (fun _ ↦ uVel) (fun _ _ ↦ uAcc) := by rfl

end Defs

private noncomputable def odeJet1CLE : (Euc d × (Fin 1 → Euc d)) ≃L[ℝ] (Euc d × Euc d) :=
  ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ (Euc d))
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ (Euc d))

private theorem lagrangianPartialU_odeToFieldLagrangian (L : Euc d × Euc d → ℝ) (r : Fin d)
    (z : Euc d × (Fin 1 → Euc d)) :
    lagrangianPartialU (odeToFieldLagrangian L) r z = odeGradU L (z.1, z.2 0) r := by
  simp only [lagrangianPartialU, odeGradU_apply,
    show odeToFieldLagrangian L = L ∘ odeJet1CLE from rfl]
  rw [odeJet1CLE.comp_right_fderiv]; rfl

private theorem lagrangianPartialGrad_odeToFieldLagrangian (L : Euc d × Euc d → ℝ) (r : Fin d) :
    lagrangianPartialGrad (odeToFieldLagrangian L) 0 r =
      (fun q ↦ odeGradVel L q r) ∘ odeJet1CLE := by
  ext z
  simp only [lagrangianPartialGrad, odeGradVel_apply,
    show odeToFieldLagrangian L = L ∘ odeJet1CLE from rfl, Function.comp_apply]
  rw [odeJet1CLE.comp_right_fderiv]; simp [odeJet1CLE]

/-- **Matrix-vector form of the ODE Euler–Lagrange operator (coordinates)**:
$\mathrm{EL}(L)(u, u_t, u_{tt}) = (\partial_u \partial_{u_t} L) u_t
+ (\partial_{u_t}^2 L) u_{tt} - \partial_u L$. -/
theorem contELODE_ofLp_eq_mulVec (L : Euc d × Euc d → ℝ) (uVal uVel uAcc : Euc d) :
    ⇑(contELODE L uVal uVel uAcc) = odeMixedHessian L (uVal, uVel) *ᵥ uVel +
      odeVelHessian L (uVal, uVel) *ᵥ uAcc - ⇑(odeGradU L (uVal, uVel)) := by
  ext r
  simp only [contELODE, contELJet_apply, Fin.sum_univ_one, Pi.sub_apply, Pi.add_apply,
    Matrix.mulVec, dotProduct]
  have hU := lagrangianPartialU_odeToFieldLagrangian L r (uVal, fun _ ↦ uVel)
  have hGG : ∀ s : Fin d,
      lagrangianHessGradGrad (odeToFieldLagrangian L) 0 0 r s (uVal, fun _ ↦ uVel) =
        odeVelHessian L (uVal, uVel) r s := fun s ↦ by
    simp only [lagrangianHessGradGrad, lagrangianPartialGrad_odeToFieldLagrangian,
      odeVelHessian_apply]; rw [odeJet1CLE.comp_right_fderiv]; simp [odeJet1CLE]
  have hGU : ∀ s : Fin d,
      lagrangianHessGradU (odeToFieldLagrangian L) 0 r s (uVal, fun _ ↦ uVel) =
        odeMixedHessian L (uVal, uVel) r s := fun s ↦ by
    simp only [lagrangianHessGradU, lagrangianPartialGrad_odeToFieldLagrangian,
      odeMixedHessian_apply]; rw [odeJet1CLE.comp_right_fderiv]; simp [odeJet1CLE]
  simp only [hU, hGG, hGU]; ring

/-- **Matrix-vector form of the ODE Euler–Lagrange operator in `EuclideanSpace ℝ (Fin d)`**:
agrees with $(\partial_u \partial_{u_t} L) u_t + (\partial_{u_t}^2 L) u_{tt} - \partial_u L$. -/
theorem contELODE_eq_matrix (L : Euc d × Euc d → ℝ) (uVal uVel uAcc : Euc d) :
    contELODE L uVal uVel uAcc = WithLp.toLp 2 (odeMixedHessian L (uVal, uVel) *ᵥ uVel) +
      WithLp.toLp 2 (odeVelHessian L (uVal, uVel) *ᵥ uAcc) - odeGradU L (uVal, uVel) := by
  ext r; simpa using congr_fun (contELODE_ofLp_eq_mulVec L uVal uVel uAcc) r

/-- Agreement of `contELODE` with the $n = 1$ jet Euler–Lagrange operator `contELJet`. -/
theorem contELODE_eq_contELJet (L : Euc d × Euc d → ℝ) (uVal : Euc d) (uGrad : Fin 1 → Euc d)
    (uHess : Fin 1 → Fin 1 → Euc d) :
    contELJet (odeToFieldLagrangian L) uVal uGrad uHess =
      contELODE L uVal (uGrad 0) (uHess 0 0) := by
  have hg : uGrad = fun _ ↦ uGrad 0 := by ext i; rw [Subsingleton.elim i 0]
  have hh : uHess = fun _ _ ↦ uHess 0 0 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  rw [contELODE_def, ← hg, ← hh]

/-- For a $C^2$ ODE Lagrangian $L$ and a $C^2$ curve $u : \mathbb{R} \to
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$, the $n = 1$ field Euler–Lagrange operator
along $t \mapsto u(t_0)$ agrees with `contELODE` at $(u(t_0), u'(t_0), u''(t_0))$. -/
theorem contELField_odeToFieldLagrangian_eq_contELODE {L : Euc d × Euc d → ℝ} {u : ℝ → Euc d}
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u) (t : Euc 1) :
    contELField (odeToFieldLagrangian L) (fun τ ↦ u (τ 0)) t =
      contELODE L (u (t 0)) (deriv u (t 0)) (deriv (deriv u) (t 0)) := by
  let p0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hL' : ContDiff ℝ 2 (odeToFieldLagrangian L) := hL.comp odeJet1CLE.contDiff
  have hu' : ContDiff ℝ 2 (fun τ : Euc 1 ↦ u (τ 0)) := hu.comp p0.contDiff
  rw [contELField_eq_contELJet hL' hu' t, contELODE_eq_contELJet]
  have hfg : ∀ τ : Euc 1, fieldGrad (fun s ↦ u (s 0)) τ 0 = deriv u (τ 0) := fun τ ↦ by
    have hd := ((hu.contDiffAt.differentiableAt (by simp)).hasDerivAt.hasFDerivAt).comp τ
      p0.hasFDerivAt
    rw [fieldGrad_def, partialDeriv_def, show (fun s : Euc 1 ↦ u (s 0)) = u ∘ p0 from rfl,
      hd.fderiv]; simp [p0]
  have hfh : fieldHess (fun s ↦ u (s 0)) t 0 0 = deriv (deriv u) (t 0) := by
    have hdu : DifferentiableAt ℝ (deriv u) (t 0) :=
      ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) u from hu)).2.2).contDiffAt
        |>.differentiableAt one_ne_zero
    have hd2 := hdu.hasDerivAt.hasFDerivAt.comp t p0.hasFDerivAt
    rw [fieldHess_def, partialDeriv_def,
      show (fun τ ↦ fieldGrad (fun s ↦ u (s 0)) τ 0) = (deriv u) ∘ p0 from funext hfg,
      hd2.fderiv]; simp [p0]
  rw [hfg t, hfh]

end ODESpecialization

/-! ### 4. Scalar Truncated Formula and Counterexample for `eq:ELContinuous` -/

section TruncatedCounterexample

variable {n : ℕ}

/-- The **truncated scalar Euler–Lagrange expression**
$\sum_{k, l=1}^n \frac{\partial^2 L}{\partial u_{t_k} \partial u_{t_l}} u_{t_k, t_l}
- \frac{\partial L}{\partial u}$, which omits the mixed partial derivative sum
$+\sum_{k=1}^n \frac{\partial^2 L}{\partial u_{t_k} \partial u} u_{t_k}$. -/
noncomputable def eqELContinuousTruncated (L : Euc 1 × (Fin n → Euc 1) → ℝ) (u : Euc n → Euc 1)
    (t : Euc n) : ℝ :=
  (∑ k : Fin n, ∑ l : Fin n,
    lagrangianHessGradGrad L k l 0 0 (u t, fieldGrad u t) * fieldHess u t k l 0) -
    lagrangianPartialU L 0 (u t, fieldGrad u t)
theorem eqELContinuousTruncated_def (L : Euc 1 × (Fin n → Euc 1) → ℝ) (u : Euc n → Euc 1)
    (t : Euc n) :
    eqELContinuousTruncated L u t =
      (∑ k : Fin n, ∑ l : Fin n,
        lagrangianHessGradGrad L k l 0 0 (u t, fieldGrad u t) * fieldHess u t k l 0) -
        lagrangianPartialU L 0 (u t, fieldGrad u t) := by rfl

/-- Exact relation between the scalar continuous Euler–Lagrange operator `contELField` and
`eqELContinuousTruncated` for $C^2$ $L$ and $u$, isolating the omitted mixed-partial sum. -/
theorem contELField_eq_eqELContinuousTruncated_add_mixed {L : Euc 1 × (Fin n → Euc 1) → ℝ}
    {u : Euc n → Euc 1} (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u) (t : Euc n) :
    contELField L u t 0 = eqELContinuousTruncated L u t +
      ∑ k : Fin n, lagrangianHessGradU L k 0 0 (u t, fieldGrad u t) * fieldGrad u t k 0 := by
  rw [contELField_apply_eq_contELJet hL hu t 0, contELJet_apply, eqELContinuousTruncated_def]
  simp only [Fin.sum_univ_one]; ring

/-- Smooth scalar total-derivative Lagrangian $L(u, u_t) = u \cdot u_t$ for $n = 1, d = 1$. -/
def scalarTotalDerivLagrangian (z : Euc 1 × (Fin 1 → Euc 1)) : ℝ := z.1 0 * z.2 0 0
theorem scalarTotalDerivLagrangian_def (z : Euc 1 × (Fin 1 → Euc 1)) :
    scalarTotalDerivLagrangian z = z.1 0 * z.2 0 0 := by rfl

/-- Smooth identity scalar field $u(t) = t$ for $n = 1, d = 1$. -/
def scalarIdentityField (t : Euc 1) : Euc 1 := t
theorem scalarIdentityField_def (t : Euc 1) : scalarIdentityField t = t := by rfl

private noncomputable def scalarUCoordCLM : (Euc 1 × (Fin 1 → Euc 1)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
    (ContinuousLinearMap.fst ℝ (Euc 1) (Fin 1 → Euc 1))

private noncomputable def scalarGradCoordCLM : (Euc 1 × (Fin 1 → Euc 1)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))
    |>.comp (ContinuousLinearMap.snd ℝ (Euc 1) (Fin 1 → Euc 1)))

/-- Smoothness ($C^2$) of `scalarTotalDerivLagrangian`. -/
theorem contDiff_scalarTotalDerivLagrangian : ContDiff ℝ 2 scalarTotalDerivLagrangian :=
  scalarUCoordCLM.contDiff.mul scalarGradCoordCLM.contDiff

/-- Smoothness ($C^2$) of `scalarIdentityField`. -/
theorem contDiff_scalarIdentityField : ContDiff ℝ 2 scalarIdentityField := contDiff_id

private theorem hasFDerivAt_scalarTotalDerivLagrangian (z : Euc 1 × (Fin 1 → Euc 1)) :
    HasFDerivAt scalarTotalDerivLagrangian
      (z.1 0 • scalarGradCoordCLM + z.2 0 0 • scalarUCoordCLM) z :=
  scalarUCoordCLM.hasFDerivAt.mul scalarGradCoordCLM.hasFDerivAt

/-- For $L(u, v) = u \cdot v$ (`scalarTotalDerivLagrangian`) and any differentiable field $u$,
the true Euler–Lagrange operator `contELField` vanishes identically. -/
theorem contELField_scalarTotalDerivLagrangian_eq_zero {u : Euc 1 → Euc 1} (hu : Differentiable ℝ u)
    (t : Euc 1) : contELField scalarTotalDerivLagrangian u t = 0 := by
  ext r; rw [Subsingleton.elim r 0]
  have hpGrad : ∀ z, lagrangianPartialGrad scalarTotalDerivLagrangian 0 0 z = z.1 0 := fun z ↦ by
    simp [lagrangianPartialGrad, (hasFDerivAt_scalarTotalDerivLagrangian z).fderiv,
      scalarGradCoordCLM, scalarUCoordCLM]
  have hpU : ∀ z, lagrangianPartialU scalarTotalDerivLagrangian 0 z = z.2 0 0 := fun z ↦ by
    simp [lagrangianPartialU, (hasFDerivAt_scalarTotalDerivLagrangian z).fderiv,
      scalarGradCoordCLM, scalarUCoordCLM]
  let p0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hcomp := p0.hasFDerivAt.comp t (hu t).hasFDerivAt
  rw [contELField_apply, Fin.sum_univ_one,
    show (fun τ ↦ lagrangianPartialGrad scalarTotalDerivLagrangian 0 0 (u τ, fieldGrad u τ)) =
      p0 ∘ u from funext fun τ ↦ hpGrad (u τ, fieldGrad u τ),
    hpU (u t, fieldGrad u t), partialDeriv_def, hcomp.fderiv]; simp [p0, fieldGrad, partialDeriv]

/-- Along $u(t) = t$ (`scalarIdentityField`), `eqELContinuousTruncated` for $L(u, v) = u \cdot v$
evaluates to $-1$ everywhere. -/
@[simp, grind =] theorem eqELContinuousTruncated_scalarTotalDerivLagrangian (t : Euc 1) :
    eqELContinuousTruncated scalarTotalDerivLagrangian scalarIdentityField t = -1 := by
  have hid_fg : ∀ τ : Euc 1, fieldGrad scalarIdentityField τ 0 = EuclideanSpace.single 0 1 :=
    fun τ ↦ by change fderiv ℝ (id : Euc 1 → Euc 1) τ _ = _; simp
  have hpU : lagrangianPartialU scalarTotalDerivLagrangian 0
      (scalarIdentityField t, fieldGrad scalarIdentityField t) = 1 := by
    simp [lagrangianPartialU, (hasFDerivAt_scalarTotalDerivLagrangian _).fderiv,
      scalarGradCoordCLM, scalarUCoordCLM, hid_fg t]
  have hfh : fieldHess scalarIdentityField t 0 0 0 = 0 := by
    rw [fieldHess_def, show (fun τ ↦ fieldGrad scalarIdentityField τ 0) =
      fun _ ↦ EuclideanSpace.single 0 1 from funext hid_fg]; simp
  rw [eqELContinuousTruncated_def, Fin.sum_univ_one, Fin.sum_univ_one, hfh, hpU]; ring

/-- **Counterexample to the truncated scalar expansion**: for $n = 1, d = 1$, the smooth
Lagrangian $L(u, v) = u \cdot v$ and smooth field $u(t) = t$ satisfy `contELField L u t 0 = 0`
while `eqELContinuousTruncated L u t = -1 ≠ 0`. -/
theorem eqELContinuousTruncated_ne_contELField (t : Euc 1) :
    contELField scalarTotalDerivLagrangian scalarIdentityField t 0 = 0 ∧
      eqELContinuousTruncated scalarTotalDerivLagrangian scalarIdentityField t = -1 ∧
      eqELContinuousTruncated scalarTotalDerivLagrangian scalarIdentityField t ≠
        contELField scalarTotalDerivLagrangian scalarIdentityField t 0 := by
  have hdiff : Differentiable ℝ scalarIdentityField := differentiable_id
  have h0 : contELField scalarTotalDerivLagrangian scalarIdentityField t 0 = 0 := by
    rw [contELField_scalarTotalDerivLagrangian_eq_zero hdiff t]; simp
  have h1 := eqELContinuousTruncated_scalarTotalDerivLagrangian t
  exact ⟨h0, h1, by rw [h0, h1]; norm_num⟩

end TruncatedCounterexample

/-! ### 5. Total Divergences, Null-Lagrangians, and Gauge Equivalence -/

section TotalDivergenceAndGauge

variable {n d : ℕ}

/-- The **autonomous total divergence**
$\mathrm{div}_t F(u, \partial u) = \sum_{s=1}^d \sum_{k=1}^n u^s_{t_k}
\frac{\partial F^k}{\partial u^s}(u)$ associated to
$F : \mathrm{Fin}\,n \to \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d) \to \mathbb{R}$. -/
noncomputable def contTotalDiv (F : Fin n → Euc d → ℝ) (z : Euc d × (Fin n → Euc d)) : ℝ :=
  ∑ s : Fin d, ∑ k : Fin n, z.2 k s * partialDeriv (F k) s z.1
theorem contTotalDiv_def (F : Fin n → Euc d → ℝ) (z : Euc d × (Fin n → Euc d)) :
    contTotalDiv F z = ∑ s : Fin d, ∑ k : Fin n, z.2 k s * partialDeriv (F k) s z.1 := by rfl
@[simp, grind =] theorem contTotalDiv_apply (F : Fin n → Euc d → ℝ) (uVal : Euc d)
    (uGrad : Fin n → Euc d) :
    contTotalDiv F (uVal, uGrad) =
      ∑ s : Fin d, ∑ k : Fin n, uGrad k s * partialDeriv (F k) s uVal := by rfl
@[simp, grind =] theorem contTotalDiv_zero (z : Euc d × (Fin n → Euc d)) :
    contTotalDiv (0 : Fin n → Euc d → ℝ) z = 0 := by simp [contTotalDiv]

/-- Chain-rule identity confirming that `contTotalDiv F (u t, fieldGrad u t)` equals the spacetime
divergence $\sum_{k=1}^n \frac{\partial}{\partial t_k}(F^k(u(t)))$ along any differentiable field
$u$ and differentiable tuple $F$. -/
theorem contTotalDiv_eq_sum_partialDeriv_comp {F : Fin n → Euc d → ℝ} {u : Euc n → Euc d}
    {t : Euc n} (hF : ∀ k, DifferentiableAt ℝ (F k) (u t)) (hu : DifferentiableAt ℝ u t) :
    contTotalDiv F (u t, fieldGrad u t) = ∑ k : Fin n, partialDeriv (fun τ ↦ F k (u τ)) k t := by
  rw [contTotalDiv_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change _ = fderiv ℝ ((F k) ∘ u) t (EuclideanSpace.single k 1)
  rw [fderiv_comp t (hF k) hu, ContinuousLinearMap.comp_apply,
    clm_apply_euclidean_eq_sum (fderiv ℝ (F k) (u t))]; rfl

private def jetFstCLM : (Euc d × (Fin n → Euc d)) →L[ℝ] Euc d :=
  ContinuousLinearMap.fst ℝ (Euc d) (Fin n → Euc d)

private noncomputable def jetGradCoordCLM (k : Fin n) (s : Fin d) :
    (Euc d × (Fin n → Euc d)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) s).comp
    ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ (Euc d) (Fin n → Euc d)))

private theorem differentiable_partialDeriv_of_contDiff_two {g : Euc d → ℝ}
    (hg : ContDiff ℝ 2 g) (s : Fin d) : Differentiable ℝ (partialDeriv g s) :=
  ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single s (1 : ℝ))).contDiff.comp
    (hg.fderiv_right (m := 1) le_rfl)).differentiable one_ne_zero

private theorem hasFDerivAt_contTotalDiv {F : Fin n → Euc d → ℝ} (hF : ∀ k, ContDiff ℝ 2 (F k))
    (z : Euc d × (Fin n → Euc d)) :
    HasFDerivAt (contTotalDiv F) (∑ s : Fin d, ∑ k : Fin n,
      (z.2 k s • ((fderiv ℝ (partialDeriv (F k) s) z.1).comp (jetFstCLM (n := n) (d := d))) +
        partialDeriv (F k) s z.1 • jetGradCoordCLM k s)) z := by
  have hsum : HasFDerivAt
      (fun w : Euc d × (Fin n → Euc d) ↦
        ∑ s : Fin d, ∑ k : Fin n, w.2 k s * partialDeriv (F k) s w.1)
      (∑ s : Fin d, ∑ k : Fin n,
        (z.2 k s • ((fderiv ℝ (partialDeriv (F k) s) z.1).comp (jetFstCLM (n := n) (d := d))) +
          partialDeriv (F k) s z.1 • jetGradCoordCLM k s)) z := by
    refine HasFDerivAt.fun_sum fun s _ ↦ HasFDerivAt.fun_sum fun k _ ↦ ?_
    have h1 : HasFDerivAt (fun w : Euc d × (Fin n → Euc d) ↦ w.2 k s) (jetGradCoordCLM k s) z :=
      (jetGradCoordCLM k s).hasFDerivAt
    exact h1.mul (((differentiable_partialDeriv_of_contDiff_two (hF k) s z.1).hasFDerivAt).comp z
      (jetFstCLM (n := n) (d := d)).hasFDerivAt)
  exact hsum

private theorem lagrangianPartialGrad_contTotalDiv {F : Fin n → Euc d → ℝ}
    (hF : ∀ k, ContDiff ℝ 2 (F k)) (k : Fin n) (r : Fin d) (z : Euc d × (Fin n → Euc d)) :
    lagrangianPartialGrad (contTotalDiv F) k r z = partialDeriv (F k) r z.1 := by
  rw [lagrangianPartialGrad_def, (hasFDerivAt_contTotalDiv hF z).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, jetFstCLM, ContinuousLinearMap.coe_fst', map_zero,
    jetGradCoordCLM, ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [Pi.single_eq_of_ne hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro s _ hs; refine Finset.sum_eq_zero fun k' _ ↦ ?_
    by_cases hk' : k' = k
    · subst hk'; simp [hs]
    · simp [Pi.single_eq_of_ne hk']
  · intro hr; exact absurd (Finset.mem_univ r) hr

private theorem lagrangianPartialU_contTotalDiv {F : Fin n → Euc d → ℝ}
    (hF : ∀ k, ContDiff ℝ 2 (F k)) (r : Fin d) (z : Euc d × (Fin n → Euc d)) :
    lagrangianPartialU (contTotalDiv F) r z =
      ∑ s : Fin d, ∑ k : Fin n, z.2 k s * partialDeriv (partialDeriv (F k) s) r z.1 := by
  rw [lagrangianPartialU_def, (hasFDerivAt_contTotalDiv hF z).fderiv]
  simp [jetFstCLM, jetGradCoordCLM, partialDeriv]

/-- **Null-Lagrangian theorem for total divergences on jets (component form)**: for any $C^2$
tuple $F$, every component of `contELJet (contTotalDiv F)` vanishes identically. -/
theorem contELJet_contTotalDiv_apply_eq_zero {F : Fin n → Euc d → ℝ} (hF : ∀ k, ContDiff ℝ 2 (F k))
    (uVal : Euc d) (uGrad : Fin n → Euc d) (uHess : Fin n → Fin n → Euc d) (r : Fin d) :
    contELJet (contTotalDiv F) uVal uGrad uHess r = 0 := by
  have hpg : lagrangianPartialGrad (contTotalDiv F) = fun k r' z ↦ partialDeriv (F k) r' z.1 := by
    ext k r' z; exact lagrangianPartialGrad_contTotalDiv hF k r' z
  have hfderiv_pg : ∀ k : Fin n, HasFDerivAt (lagrangianPartialGrad (contTotalDiv F) k r)
      ((fderiv ℝ (partialDeriv (F k) r) uVal).comp (jetFstCLM (n := n) (d := d))) (uVal, uGrad) :=
    fun k ↦ by rw [hpg]; exact ((differentiable_partialDeriv_of_contDiff_two (hF k) r uVal)
      |>.hasFDerivAt).comp (uVal, uGrad) (jetFstCLM (n := n) (d := d)).hasFDerivAt
  have hGG : ∀ k l : Fin n, ∀ s : Fin d,
      lagrangianHessGradGrad (contTotalDiv F) k l r s (uVal, uGrad) = 0 := fun k l s ↦ by
    rw [lagrangianHessGradGrad_def, (hfderiv_pg k).fderiv]; simp [jetFstCLM]
  have hGU : ∀ k : Fin n, ∀ s : Fin d, lagrangianHessGradU (contTotalDiv F) k r s (uVal, uGrad) =
      partialDeriv (partialDeriv (F k) r) s uVal := fun k s ↦ by
    rw [lagrangianHessGradU_def, (hfderiv_pg k).fderiv]; rfl
  rw [contELJet_apply, lagrangianPartialU_contTotalDiv hF r (uVal, uGrad)]
  simp only [hGG, zero_mul, Finset.sum_const_zero, zero_add, hGU]; rw [Finset.sum_comm]
  refine sub_eq_zero.2 (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [partialDeriv_comm (hF k).contDiffAt r s, mul_comm]

/-- **Null-Lagrangian theorem for total divergences on jets (vector form)**: for any $C^2$ tuple
$F$, `contELJet (contTotalDiv F)` vanishes identically. -/
theorem contELJet_contTotalDiv_eq_zero {F : Fin n → Euc d → ℝ} (hF : ∀ k, ContDiff ℝ 2 (F k))
    (uVal : Euc d) (uGrad : Fin n → Euc d) (uHess : Fin n → Fin n → Euc d) :
    contELJet (contTotalDiv F) uVal uGrad uHess = 0 := by
  ext r; exact contELJet_contTotalDiv_apply_eq_zero hF uVal uGrad uHess r

/-- **Null-Lagrangian theorem for total divergences on fields (component form)**: for any $C^2$
tuple $F$ and $C^2$ field $u$, `contELField (contTotalDiv F) u t r = 0`. -/
theorem contELField_contTotalDiv_apply_eq_zero {F : Fin n → Euc d → ℝ} {u : Euc n → Euc d}
    (hF : ∀ k, ContDiff ℝ 2 (F k)) (hu : ContDiff ℝ 2 u) (t : Euc n) (r : Fin d) :
    contELField (contTotalDiv F) u t r = 0 := by
  have hu_diff : DifferentiableAt ℝ u t := hu.contDiffAt.differentiableAt (by simp)
  rw [contELField_apply, lagrangianPartialU_contTotalDiv hF r (u t, fieldGrad u t)]
  have hterm : ∀ k : Fin n,
      partialDeriv (fun τ ↦ lagrangianPartialGrad (contTotalDiv F) k r (u τ, fieldGrad u τ)) k t =
        ∑ s : Fin d, fieldGrad u t k s * partialDeriv (partialDeriv (F k) r) s (u t) := fun k ↦ by
    rw [show (fun τ ↦ lagrangianPartialGrad (contTotalDiv F) k r (u τ, fieldGrad u τ)) =
      (partialDeriv (F k) r) ∘ u from
      funext fun τ ↦ lagrangianPartialGrad_contTotalDiv hF k r (u τ, fieldGrad u τ),
      partialDeriv_def,
      fderiv_comp t (differentiable_partialDeriv_of_contDiff_two (hF k) r (u t)) hu_diff,
      ContinuousLinearMap.comp_apply,
      clm_apply_euclidean_eq_sum (fderiv ℝ (partialDeriv (F k) r) (u t))]; rfl
  simp only [Finset.sum_congr rfl fun k _ ↦ hterm k]; rw [Finset.sum_comm]
  refine sub_eq_zero.2 (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [partialDeriv_comm (hF k).contDiffAt r s]

/-- **Null-Lagrangian theorem for total divergences on fields (vector form)**: for any $C^2$ tuple
$F$ and $C^2$ field $u$, `contELField (contTotalDiv F) u = 0`. -/
theorem contELField_contTotalDiv_eq_zero {F : Fin n → Euc d → ℝ} {u : Euc n → Euc d}
    (hF : ∀ k, ContDiff ℝ 2 (F k)) (hu : ContDiff ℝ 2 u) : contELField (contTotalDiv F) u = 0 := by
  ext t r; exact contELField_contTotalDiv_apply_eq_zero hF hu t r

/-- **Gauge equivalence** of two continuous Lagrangian densities $L$ and $L'$: there exists
$\rho \neq 0$ such that $\mathrm{EL}(L)(u) = \rho \cdot \mathrm{EL}(L')(u)$ for every $C^2$ field
$u$. -/
def IsContGaugeEquiv (L L' : Euc d × (Fin n → Euc d) → ℝ) : Prop :=
  ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ u : Euc n → Euc d, ContDiff ℝ 2 u → contELField L u = ρ • contELField L' u
theorem isContGaugeEquiv_def (L L' : Euc d × (Fin n → Euc d) → ℝ) :
    IsContGaugeEquiv L L' ↔ ∃ ρ : ℝ, ρ ≠ 0 ∧
      ∀ u : Euc n → Euc d, ContDiff ℝ 2 u → contELField L u = ρ • contELField L' u := Iff.rfl

/-- **Alternative Lagrangian densities**: two continuous Lagrangian densities $L$ and $L'$ induce
the exact same Euler–Lagrange solution set among $C^2$ fields. -/
def IsContAlternativeLagrangian (L L' : Euc d × (Fin n → Euc d) → ℝ) : Prop :=
  ∀ u : Euc n → Euc d, ContDiff ℝ 2 u → (contELField L u = 0 ↔ contELField L' u = 0)
theorem isContAlternativeLagrangian_def (L L' : Euc d × (Fin n → Euc d) → ℝ) :
    IsContAlternativeLagrangian L L' ↔
      ∀ u : Euc n → Euc d, ContDiff ℝ 2 u → (contELField L u = 0 ↔ contELField L' u = 0) := Iff.rfl

/-- Reflexivity of continuous gauge equivalence. -/
theorem IsContGaugeEquiv.refl (L : Euc d × (Fin n → Euc d) → ℝ) : IsContGaugeEquiv L L :=
  ⟨1, one_ne_zero, fun u _ ↦ (one_smul ℝ (contELField L u)).symm⟩

/-- Symmetry of continuous gauge equivalence. -/
theorem IsContGaugeEquiv.symm {L L' : Euc d × (Fin n → Euc d) → ℝ} (h : IsContGaugeEquiv L L') :
    IsContGaugeEquiv L' L := by
  obtain ⟨ρ, hρ, hEL⟩ := h
  exact ⟨ρ⁻¹, inv_ne_zero hρ, fun u hu ↦ by rw [hEL u hu, inv_smul_smul₀ hρ]⟩

/-- Transitivity of continuous gauge equivalence. -/
theorem IsContGaugeEquiv.trans {L₁ L₂ L₃ : Euc d × (Fin n → Euc d) → ℝ}
    (h₁₂ : IsContGaugeEquiv L₁ L₂) (h₂₃ : IsContGaugeEquiv L₂ L₃) : IsContGaugeEquiv L₁ L₃ := by
  obtain ⟨ρ₁, hρ₁, hEL₁⟩ := h₁₂; obtain ⟨ρ₂, hρ₂, hEL₂⟩ := h₂₃
  exact ⟨ρ₁ * ρ₂, mul_ne_zero hρ₁ hρ₂, fun u hu ↦ by rw [hEL₁ u hu, hEL₂ u hu, mul_smul]⟩

/-- Every pair of gauge-equivalent Lagrangian densities is a pair of alternative Lagrangians. -/
theorem IsContGaugeEquiv.isContAlternativeLagrangian {L L' : Euc d × (Fin n → Euc d) → ℝ}
    (h : IsContGaugeEquiv L L') : IsContAlternativeLagrangian L L' := by
  obtain ⟨ρ, hρ, hEL⟩ := h; intro u hu; rw [hEL u hu, smul_eq_zero_iff_right hρ]

private theorem lagrangianPartials_smul_add_contTotalDiv_add_const
    {L : Euc d × (Fin n → Euc d) → ℝ} {F : Fin n → Euc d → ℝ}
    (ρ c : ℝ) (hL : ContDiff ℝ 2 L) (hF : ∀ k, ContDiff ℝ 2 (F k)) :
    (∀ k r, lagrangianPartialGrad (ρ • L + contTotalDiv F + Function.const _ c) k r =
      ρ • lagrangianPartialGrad L k r + lagrangianPartialGrad (contTotalDiv F) k r) ∧
    (lagrangianPartialU (ρ • L + contTotalDiv F + Function.const _ c) =
      fun r z ↦ ρ * lagrangianPartialU L r z + lagrangianPartialU (contTotalDiv F) r z) := by
  have hdiff_ρL : Differentiable ℝ (ρ • L) := (hL.differentiable (by simp)).const_smul ρ
  have hdiff_div : Differentiable ℝ (contTotalDiv F) :=
    fun z ↦ (hasFDerivAt_contTotalDiv hF z).differentiableAt
  have hfc : ∀ z, fderiv ℝ (ρ • L + contTotalDiv F + Function.const _ c) z =
      ρ • fderiv ℝ L z + fderiv ℝ (contTotalDiv F) z := fun z ↦ by
    have hc : fderiv ℝ (ρ • L + contTotalDiv F + Function.const _ c) z =
        fderiv ℝ (ρ • L + contTotalDiv F) z := fderiv_add_const c
    rw [hc, fderiv_add (hdiff_ρL z) (hdiff_div z), fderiv_smul_real]
  exact ⟨fun k r ↦ funext fun z ↦ by simp [lagrangianPartialGrad, hfc z],
    funext fun r ↦ funext fun z ↦ by simp [lagrangianPartialU, hfc z]⟩

/-- Adding a total divergence `contTotalDiv F` and constant `c` to `ρ • L` rescales `contELJet`
by `ρ`. -/
theorem contELJet_smul_add_contTotalDiv_add_const {L : Euc d × (Fin n → Euc d) → ℝ}
    {F : Fin n → Euc d → ℝ} (ρ c : ℝ) (hL : ContDiff ℝ 2 L) (hF : ∀ k, ContDiff ℝ 2 (F k))
    (uVal : Euc d) (uGrad : Fin n → Euc d) (uHess : Fin n → Fin n → Euc d) :
    contELJet (ρ • L + contTotalDiv F + Function.const _ c) uVal uGrad uHess =
      ρ • contELJet L uVal uGrad uHess := by
  obtain ⟨hpg_eq, hpU_eq⟩ := lagrangianPartials_smul_add_contTotalDiv_add_const ρ c hL hF
  set L' := ρ • L + contTotalDiv F + Function.const _ c; ext r
  have hpg_div_diff : ∀ k : Fin n,
      DifferentiableAt ℝ (lagrangianPartialGrad (contTotalDiv F) k r) (uVal, uGrad) := fun k ↦ by
    rw [show lagrangianPartialGrad (contTotalDiv F) k r =
      (partialDeriv (F k) r) ∘ jetFstCLM (n := n) (d := d) from
      funext fun z ↦ lagrangianPartialGrad_contTotalDiv hF k r z]
    exact (differentiable_partialDeriv_of_contDiff_two (hF k) r uVal).comp
      (uVal, uGrad) (jetFstCLM (n := n) (d := d)).differentiableAt
  have hpg_ρL_diff : ∀ k : Fin n,
      DifferentiableAt ℝ (ρ • lagrangianPartialGrad L k r) (uVal, uGrad) := fun k ↦
    ((contDiff_one_lagrangianPartialGrad hL k r).contDiffAt.differentiableAt one_ne_zero)
      |>.const_smul ρ
  have hGG : ∀ k l s, lagrangianHessGradGrad L' k l r s (uVal, uGrad) =
      ρ * lagrangianHessGradGrad L k l r s (uVal, uGrad) +
        lagrangianHessGradGrad (contTotalDiv F) k l r s (uVal, uGrad) := fun k l s ↦ by
    simp [lagrangianHessGradGrad, hpg_eq k r, fderiv_add (hpg_ρL_diff k) (hpg_div_diff k),
      fderiv_smul_real]
  have hGU : ∀ k s, lagrangianHessGradU L' k r s (uVal, uGrad) =
      ρ * lagrangianHessGradU L k r s (uVal, uGrad) +
        lagrangianHessGradU (contTotalDiv F) k r s (uVal, uGrad) := fun k s ↦ by
    simp [lagrangianHessGradU, hpg_eq k r, fderiv_add (hpg_ρL_diff k) (hpg_div_diff k),
      fderiv_smul_real]
  have hzero := contELJet_contTotalDiv_apply_eq_zero hF uVal uGrad uHess r
  rw [PiLp.smul_apply, smul_eq_mul, contELJet_apply, contELJet_apply, hpU_eq]
  rw [contELJet_apply] at hzero
  simp only [hGG, hGU, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]; linarith

/-- Adding a total divergence `contTotalDiv F` and constant `c` to `ρ • L` rescales `contELField`
by `ρ` on every $C^2$ field `u`. -/
theorem contELField_smul_add_contTotalDiv_add_const {L : Euc d × (Fin n → Euc d) → ℝ}
    {F : Fin n → Euc d → ℝ} {u : Euc n → Euc d} (ρ c : ℝ)
    (hL : ContDiff ℝ 2 L) (hF : ∀ k, ContDiff ℝ 2 (F k)) (hu : ContDiff ℝ 2 u) :
    contELField (ρ • L + contTotalDiv F + Function.const _ c) u = ρ • contELField L u := by
  obtain ⟨hpg_eq, hpU_eq⟩ := lagrangianPartials_smul_add_contTotalDiv_add_const ρ c hL hF
  set L' := ρ • L + contTotalDiv F + Function.const _ c; ext t r
  have hpd_eq : ∀ k : Fin n,
      partialDeriv (fun τ ↦ lagrangianPartialGrad L' k r (u τ, fieldGrad u τ)) k t =
        ρ * partialDeriv (fun τ ↦ lagrangianPartialGrad L k r (u τ, fieldGrad u τ)) k t +
          partialDeriv
            (fun τ ↦ lagrangianPartialGrad (contTotalDiv F) k r (u τ, fieldGrad u τ)) k t := by
    intro k
    have hfun : (fun τ ↦ lagrangianPartialGrad L' k r (u τ, fieldGrad u τ)) =
        (ρ • fun τ ↦ lagrangianPartialGrad L k r (u τ, fieldGrad u τ)) +
          fun τ ↦ lagrangianPartialGrad (contTotalDiv F) k r (u τ, fieldGrad u τ) := by
      ext τ; simp [hpg_eq k r]
    have hd1 : DifferentiableAt ℝ (ρ • fun τ ↦ lagrangianPartialGrad L k r (u τ, fieldGrad u τ))
        t := (((contDiff_one_lagrangianPartialGrad hL k r).contDiffAt.differentiableAt
      one_ne_zero).comp t (hasFDerivAt_jet1_field hu t).1).const_smul ρ
    have hd2 : DifferentiableAt ℝ
        (fun τ ↦ lagrangianPartialGrad (contTotalDiv F) k r (u τ, fieldGrad u τ)) t := by
      rw [show (fun τ ↦ lagrangianPartialGrad (contTotalDiv F) k r (u τ, fieldGrad u τ)) =
        (partialDeriv (F k) r) ∘ u from
        funext fun τ ↦ lagrangianPartialGrad_contTotalDiv hF k r (u τ, fieldGrad u τ)]
      exact (differentiable_partialDeriv_of_contDiff_two (hF k) r (u t)).comp t
        (hu.contDiffAt.differentiableAt (by simp))
    rw [hfun, partialDeriv_add hd1 hd2, partialDeriv_smul, smul_eq_mul]
  have hzero := contELField_contTotalDiv_apply_eq_zero hF hu t r
  rw [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, contELField_apply, contELField_apply, hpU_eq]
  rw [contELField_apply] at hzero
  simp only [Finset.sum_congr rfl fun k _ ↦ hpd_eq k, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- **Gauge equivalence under rescaling, total divergence, and constant shift**: for any
$\rho \neq 0$, $C^2$ Lagrangian $L$, $C^2$ tuple $F$, and $c \in \mathbb{R}$,
`ρ • L + contTotalDiv F + const c` is gauge-equivalent to `L`. -/
theorem isContGaugeEquiv_smul_add_contTotalDiv_add_const {L : Euc d × (Fin n → Euc d) → ℝ}
    {F : Fin n → Euc d → ℝ} {ρ : ℝ} (hρ : ρ ≠ 0) (c : ℝ) (hL : ContDiff ℝ 2 L)
    (hF : ∀ k, ContDiff ℝ 2 (F k)) :
    IsContGaugeEquiv (ρ • L + contTotalDiv F + Function.const _ c) L :=
  ⟨ρ, hρ, fun _ hu ↦ contELField_smul_add_contTotalDiv_add_const ρ c hL hF hu⟩

/-- Any gauge-transformed Lagrangian `ρ • L + contTotalDiv F + const c` ($\rho \neq 0$, $C^2$ $L$
and $F$) is an alternative Lagrangian density to `L`. -/
theorem isContAlternativeLagrangian_smul_add_contTotalDiv_add_const
    {L : Euc d × (Fin n → Euc d) → ℝ} {F : Fin n → Euc d → ℝ} {ρ : ℝ} (hρ : ρ ≠ 0) (c : ℝ)
    (hL : ContDiff ℝ 2 L) (hF : ∀ k, ContDiff ℝ 2 (F k)) :
    IsContAlternativeLagrangian (ρ • L + contTotalDiv F + Function.const _ c) L :=
  (isContGaugeEquiv_smul_add_contTotalDiv_add_const hρ c hL hF).isContAlternativeLagrangian

end TotalDivergenceAndGauge

/-! ### 6. Euclidean Hessian, Affine Linear Motions, and Non-Gauge-Equivalent Lagrangians -/

section AffineLinearMotions

variable {d : ℕ}

/-- The **Euclidean Hessian matrix** of $g : \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)
\to \mathbb{R}$ at $x$, with $(i, j)$-entry $\partial_{x_j}(\partial_{x_i} g)(x)$. -/
noncomputable def hessian (g : Euc d → ℝ) (x : Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ partialDeriv (partialDeriv g i) j x
theorem hessian_def (g : Euc d → ℝ) (x : Euc d) :
    hessian g x = Matrix.of fun i j ↦ partialDeriv (partialDeriv g i) j x := by rfl
@[simp, grind =] theorem hessian_apply (g : Euc d → ℝ) (x : Euc d) (i j : Fin d) :
    hessian g x i j = partialDeriv (partialDeriv g i) j x := by rfl

/-- Symmetry of the Euclidean Hessian matrix for any $C^2$ function $g$. -/
theorem isSymm_hessian {g : Euc d → ℝ} (hg : ContDiff ℝ 2 g) (x : Euc d) :
    (hessian g x).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, partialDeriv_comm hg.contDiffAt j i]

/-- Purely kinetic ODE Lagrangian $L(u, u_t) = g(u_t)$ associated to $g$. -/
def kineticODELagrangian (g : Euc d → ℝ) (p : Euc d × Euc d) : ℝ := g p.2
theorem kineticODELagrangian_def (g : Euc d → ℝ) (p : Euc d × Euc d) :
    kineticODELagrangian g p = g p.2 := by rfl
@[simp, grind =] theorem kineticODELagrangian_apply (g : Euc d → ℝ) (uVal uVel : Euc d) :
    kineticODELagrangian g (uVal, uVel) = g uVel := by rfl

/-- Smoothness ($C^2$) of `kineticODELagrangian g` from $C^2$ smoothness of $g$. -/
theorem contDiff_kineticODELagrangian {g : Euc d → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (kineticODELagrangian g) := hg.comp contDiff_snd

/-- **Euler–Lagrange operator of a purely kinetic ODE Lagrangian (coordinate form)**:
for $C^2$ $g$ and $L(u, u_t) = g(u_t)$, $\mathrm{EL}(L)(u, u_t, u_{tt}) = \mathrm{Hess}(g)(u_t)
u_{tt}$. -/
theorem contELODE_kineticODELagrangian_ofLp {g : Euc d → ℝ} (hg : ContDiff ℝ 2 g)
    (uVal uVel uAcc : Euc d) :
    ⇑(contELODE (kineticODELagrangian g) uVal uVel uAcc) = hessian g uVel *ᵥ uAcc := by
  let sndCLM := ContinuousLinearMap.snd ℝ (Euc d) (Euc d)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by simp)
  have hgradVel : ∀ r : Fin d, (fun q ↦ odeGradVel (kineticODELagrangian g) q r) =
      (partialDeriv g r) ∘ sndCLM := fun r ↦ by
    ext q
    have hcomp : HasFDerivAt (kineticODELagrangian g) ((fderiv ℝ g q.2).comp sndCLM) q :=
      (hg_diff q.2).hasFDerivAt.comp q sndCLM.hasFDerivAt
    rw [odeGradVel_apply, hcomp.fderiv]; simp [sndCLM, partialDeriv]
  have hgradU : odeGradU (kineticODELagrangian g) (uVal, uVel) = 0 := by
    ext r
    have hcomp : HasFDerivAt (kineticODELagrangian g) ((fderiv ℝ g uVel).comp sndCLM)
        (uVal, uVel) := (hg_diff uVel).hasFDerivAt.comp (uVal, uVel) sndCLM.hasFDerivAt
    rw [odeGradU_apply, hcomp.fderiv]; simp [sndCLM]
  have hmixed : odeMixedHessian (kineticODELagrangian g) (uVal, uVel) = 0 := by
    ext r s
    have hcomp : HasFDerivAt ((partialDeriv g r) ∘ sndCLM)
        ((fderiv ℝ (partialDeriv g r) uVel).comp sndCLM) (uVal, uVel) :=
      ((differentiable_partialDeriv_of_contDiff_two hg r uVel).hasFDerivAt).comp
        (uVal, uVel) sndCLM.hasFDerivAt
    rw [odeMixedHessian_apply, hgradVel r, hcomp.fderiv]; simp [sndCLM]
  have hvel : odeVelHessian (kineticODELagrangian g) (uVal, uVel) = hessian g uVel := by
    ext r s
    have hcomp : HasFDerivAt ((partialDeriv g r) ∘ sndCLM)
        ((fderiv ℝ (partialDeriv g r) uVel).comp sndCLM) (uVal, uVel) :=
      ((differentiable_partialDeriv_of_contDiff_two hg r uVel).hasFDerivAt).comp
        (uVal, uVel) sndCLM.hasFDerivAt
    rw [odeVelHessian_apply, hgradVel r, hcomp.fderiv]; simp [sndCLM, hessian_apply, partialDeriv]
  rw [contELODE_ofLp_eq_mulVec, hgradU, hmixed, hvel]; simp

/-- **Euler–Lagrange operator of a purely kinetic ODE Lagrangian (`EuclideanSpace` form)**:
for $C^2$ $g$ and $L(u, u_t) = g(u_t)$, `contELODE` equals
`WithLp.toLp 2 (hessian g uVel *ᵥ uAcc)`. -/
theorem contELODE_kineticODELagrangian {g : Euc d → ℝ} (hg : ContDiff ℝ 2 g)
    (uVal uVel uAcc : Euc d) :
    contELODE (kineticODELagrangian g) uVal uVel uAcc =
      WithLp.toLp 2 (hessian g uVel *ᵥ uAcc) := by
  ext r; exact congr_fun (contELODE_kineticODELagrangian_ofLp hg uVal uVel uAcc) r

/-- If $\mathrm{Hess}(g)(v)$ is invertible (`IsUnit (hessian g v)`) everywhere, the Euler–Lagrange
equation of $L(u, u_t) = g(u_t)$ at $t$ is equivalent to $u''(t) = 0$. -/
theorem contELODE_kineticODELagrangian_eq_zero_iff {g : Euc d → ℝ} (hg : ContDiff ℝ 2 g)
    (hinv : ∀ v : Euc d, IsUnit (hessian g v)) (u : ℝ → Euc d) (t : ℝ) :
    contELODE (kineticODELagrangian g) (u t) (deriv u t) (deriv (deriv u) t) = 0 ↔
      deriv (deriv u) t = 0 := by
  rw [contELODE_kineticODELagrangian hg]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ext r; simp⟩
  obtain ⟨U, hU⟩ := hinv (deriv u t)
  have hmv : hessian g (deriv u t) *ᵥ ⇑(deriv (deriv u) t) = 0 := by
    ext r; exact congr_arg (fun x : Euc d ↦ x r) h
  have hzero_vec : ⇑(deriv (deriv u) t) = 0 := by
    calc ⇑(deriv (deriv u) t)
        = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ⇑(deriv (deriv u) t) := (Matrix.one_mulVec _).symm
      _ = (↑U⁻¹ * ↑U) *ᵥ ⇑(deriv (deriv u) t) := by rw [Units.inv_mul]
      _ = ↑U⁻¹ *ᵥ (hessian g (deriv u t) *ᵥ ⇑(deriv (deriv u) t)) := by
          rw [Matrix.mulVec_mulVec, hU]
      _ = 0 := by rw [hmv, Matrix.mulVec_zero]
  ext r; exact congr_fun hzero_vec r

/-- **Characterization of affine linear motions**: a $C^2$ curve
$u : \mathbb{R} \to \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$ satisfies
$u''(t) = 0$ for all $t \in \mathbb{R}$ if and only if $u(t) = a + t \cdot b$ for some
$a, b \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$. -/
theorem forall_deriv_deriv_eq_zero_iff_exists_affine {u : ℝ → Euc d} (hu : ContDiff ℝ 2 u) :
    (∀ t : ℝ, deriv (deriv u) t = 0) ↔ ∃ a b : Euc d, ∀ t : ℝ, u t = a + t • b := by
  have hlin_deriv : ∀ (a b : Euc d) (s : ℝ), deriv (fun τ : ℝ ↦ a + τ • b) s = b := fun a b s ↦ by
    rw [deriv_const_add, deriv_smul_const differentiableAt_id b, deriv_id'', one_smul]
  constructor
  · intro hdd
    have hu1 : Differentiable ℝ u := hu.differentiable (by simp)
    have hu2 : Differentiable ℝ (deriv u) :=
      ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) u from hu)).2.2).differentiable
        one_ne_zero
    have hdu_const : ∀ s : ℝ, deriv u s = deriv u 0 :=
      fun s ↦ is_const_of_deriv_eq_zero hu2 hdd s 0
    let a := u 0; let b := deriv u 0
    let w : ℝ → Euc d := fun t ↦ u t - (a + t • b)
    have hlin_diff : ∀ s : ℝ, DifferentiableAt ℝ (fun τ : ℝ ↦ a + τ • b) s :=
      fun _ ↦ (differentiableAt_const a).add (differentiableAt_id.smul_const b)
    have hw_diff : Differentiable ℝ w := fun s ↦ (hu1 s).sub (hlin_diff s)
    have hw_deriv : ∀ s : ℝ, deriv w s = 0 := fun s ↦ by
      rw [deriv_fun_sub (hu1 s) (hlin_diff s), hlin_deriv a b s, hdu_const s, sub_self]
    exact ⟨a, b, fun t ↦ sub_eq_zero.mp
      (by simpa [w, a] using is_const_of_deriv_eq_zero hw_diff hw_deriv t 0)⟩
  · rintro ⟨a, b, hab⟩ t
    have hdu_eq : deriv u = fun _ : ℝ ↦ b := funext fun s ↦ by rw [funext hab, hlin_deriv a b s]
    rw [hdu_eq, deriv_const]

/-- For any $C^2$ function $g$ with everywhere invertible Hessian, the $C^2$ solutions of the
Euler–Lagrange ODE for $L(u, u_t) = g(u_t)$ are precisely the affine linear motions
$u(t) = a + t \cdot b$. -/
theorem forall_contELODE_kineticODELagrangian_eq_zero_iff_exists_affine {g : Euc d → ℝ}
    (hg : ContDiff ℝ 2 g) (hinv : ∀ v : Euc d, IsUnit (hessian g v)) {u : ℝ → Euc d}
    (hu : ContDiff ℝ 2 u) :
    (∀ t : ℝ, contELODE (kineticODELagrangian g) (u t) (deriv u t) (deriv (deriv u) t) = 0) ↔
      ∃ a b : Euc d, ∀ t : ℝ, u t = a + t • b := by
  simp_rw [contELODE_kineticODELagrangian_eq_zero_iff hg hinv u]
  exact forall_deriv_deriv_eq_zero_iff_exists_affine hu

/-- Standard quadratic 1D kinetic energy $g_1(v) = \frac{1}{2} v^2$. -/
noncomputable def freeKinetic1D (v : Euc 1) : ℝ := (1 / 2 : ℝ) * (v 0) ^ 2
theorem freeKinetic1D_def (v : Euc 1) : freeKinetic1D v = (1 / 2 : ℝ) * (v 0) ^ 2 := by rfl

/-- Quartic-perturbed 1D kinetic energy $g_2(v) = \frac{1}{2} v^2 + \frac{1}{12} v^4$. -/
noncomputable def quarticKinetic1D (v : Euc 1) : ℝ :=
  (1 / 2 : ℝ) * (v 0) ^ 2 + (1 / 12 : ℝ) * (v 0) ^ 4
theorem quarticKinetic1D_def (v : Euc 1) :
    quarticKinetic1D v = (1 / 2 : ℝ) * (v 0) ^ 2 + (1 / 12 : ℝ) * (v 0) ^ 4 := by rfl

/-- Smoothness ($C^2$) of `freeKinetic1D`. -/
theorem contDiff_freeKinetic1D : ContDiff ℝ 2 freeKinetic1D :=
  contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2)

/-- Smoothness ($C^2$) of `quarticKinetic1D`. -/
theorem contDiff_quarticKinetic1D : ContDiff ℝ 2 quarticKinetic1D := by
  let p0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  exact (contDiff_const.mul (p0.contDiff.pow 2)).add (contDiff_const.mul (p0.contDiff.pow 4))

private theorem partialDeriv_freeKinetic1D (v : Euc 1) : partialDeriv freeKinetic1D 0 v = v 0 := by
  let p0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hp : HasFDerivAt (fun w : Euc 1 ↦ w 0) p0 v := p0.hasFDerivAt
  have hf : HasFDerivAt freeKinetic1D
      ((1 / 2 : ℝ) • (((2 : ℕ) • (v 0) ^ (2 - 1)) • p0)) v := (hp.pow 2).const_mul (1 / 2 : ℝ)
  rw [partialDeriv_def, hf.fderiv]; simp [p0]

private theorem partialDeriv_quarticKinetic1D (v : Euc 1) :
    partialDeriv quarticKinetic1D 0 v = v 0 + (1 / 3 : ℝ) * (v 0) ^ 3 := by
  let p0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hp : HasFDerivAt (fun w : Euc 1 ↦ w 0) p0 v := p0.hasFDerivAt
  have hf : HasFDerivAt quarticKinetic1D ((1 / 2 : ℝ) • (((2 : ℕ) • (v 0) ^ (2 - 1)) • p0) +
      (1 / 12 : ℝ) • (((4 : ℕ) • (v 0) ^ (4 - 1)) • p0)) v :=
    ((hp.pow 2).const_mul (1 / 2 : ℝ)).fun_add ((hp.pow 4).const_mul (1 / 12 : ℝ))
  rw [partialDeriv_def, hf.fderiv]; simp [p0]; ring

@[grind =] theorem hessian_freeKinetic1D_apply (v : Euc 1) :
    hessian freeKinetic1D v 0 0 = 1 := by
  let p0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  rw [hessian_apply, show partialDeriv freeKinetic1D 0 = p0 from funext partialDeriv_freeKinetic1D,
    partialDeriv_def, p0.fderiv]; simp [p0]

@[grind =] theorem hessian_quarticKinetic1D_apply (v : Euc 1) :
    hessian quarticKinetic1D v 0 0 = 1 + (v 0) ^ 2 := by
  let p0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hp : HasFDerivAt (fun w : Euc 1 ↦ w 0) p0 v := p0.hasFDerivAt
  have hd : HasFDerivAt (fun w : Euc 1 ↦ w 0 + (1 / 3 : ℝ) * (w 0) ^ 3)
      (p0 + (1 / 3 : ℝ) • (((3 : ℕ) • (v 0) ^ (3 - 1)) • p0)) v :=
    hp.fun_add ((hp.pow 3).const_mul (1 / 3 : ℝ))
  rw [hessian_apply, show partialDeriv quarticKinetic1D 0 =
    (fun w ↦ w 0 + (1 / 3 : ℝ) * (w 0) ^ 3) from funext partialDeriv_quarticKinetic1D,
    partialDeriv_def, hd.fderiv]; simp [p0]

/-- The Hessian of $g_1(v) = \frac{1}{2} v^2$ is invertible everywhere. -/
theorem isUnit_hessian_freeKinetic1D (v : Euc 1) : IsUnit (hessian freeKinetic1D v) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, hessian_freeKinetic1D_apply]
  exact isUnit_one

/-- The Hessian of $g_2(v) = \frac{1}{2} v^2 + \frac{1}{12} v^4$ is invertible everywhere. -/
theorem isUnit_hessian_quarticKinetic1D (v : Euc 1) : IsUnit (hessian quarticKinetic1D v) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, hessian_quarticKinetic1D_apply,
    isUnit_iff_ne_zero]; positivity

private theorem contELField_1D_kinetic_apply {g : Euc 1 → ℝ} (hg : ContDiff ℝ 2 g)
    {u : Euc 1 → Euc 1} (hu : ContDiff ℝ 2 u) (t : Euc 1) :
    contELField (odeToFieldLagrangian (kineticODELagrangian g)) u t 0 =
      hessian g (fieldGrad u t 0) 0 0 * fieldHess u t 0 0 0 := by
  have hL : ContDiff ℝ 2 (odeToFieldLagrangian (kineticODELagrangian g)) :=
    (contDiff_kineticODELagrangian hg).comp odeJet1CLE.contDiff
  rw [contELField_eq_contELJet hL hu t, contELODE_eq_contELJet, contELODE_kineticODELagrangian hg]
  simp [Matrix.mulVec, dotProduct]

/-- The $n = 1, d = 1$ field Lagrangians induced by `freeKinetic1D` and `quarticKinetic1D` are
alternative Lagrangian densities. -/
theorem isContAlternativeLagrangian_freeKinetic1D_quarticKinetic1D :
    IsContAlternativeLagrangian (odeToFieldLagrangian (kineticODELagrangian freeKinetic1D))
      (odeToFieldLagrangian (kineticODELagrangian quarticKinetic1D)) := by
  intro u hu; constructor <;> intro h <;> ext t r <;> rw [Subsingleton.elim r 0]
  · have ht := congr_arg (fun f : Euc 1 → Euc 1 ↦ f t 0) h
    simp only [Pi.zero_apply, WithLp.ofLp_zero,
      contELField_1D_kinetic_apply contDiff_freeKinetic1D hu t,
      hessian_freeKinetic1D_apply, one_mul] at ht
    rw [contELField_1D_kinetic_apply contDiff_quarticKinetic1D hu t, ht, mul_zero]; simp
  · have ht := congr_arg (fun f : Euc 1 → Euc 1 ↦ f t 0) h
    simp only [Pi.zero_apply, WithLp.ofLp_zero,
      contELField_1D_kinetic_apply contDiff_quarticKinetic1D hu t,
      hessian_quarticKinetic1D_apply] at ht
    have hfh : fieldHess u t 0 0 0 = 0 := (mul_eq_zero.mp ht).resolve_left (by positivity)
    rw [contELField_1D_kinetic_apply contDiff_freeKinetic1D hu t,
      hessian_freeKinetic1D_apply, one_mul, hfh]; simp

/-- The $n = 1, d = 1$ field Lagrangians induced by `freeKinetic1D` and `quarticKinetic1D` are
**not** gauge-equivalent. -/
theorem not_isContGaugeEquiv_freeKinetic1D_quarticKinetic1D :
    ¬ IsContGaugeEquiv (odeToFieldLagrangian (kineticODELagrangian freeKinetic1D))
      (odeToFieldLagrangian (kineticODELagrangian quarticKinetic1D)) := by
  rintro ⟨ρ, _, hEL⟩
  let p0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let emb0 : ℝ →L[ℝ] Euc 1 :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  let quadField (a : ℝ) : Euc 1 → Euc 1 := fun t ↦ emb0 (a * t 0 + (1 / 2 : ℝ) * (t 0) ^ 2)
  have hquad_c2 : ∀ a : ℝ, ContDiff ℝ 2 (quadField a) := fun a ↦
    emb0.contDiff.comp ((contDiff_const.mul p0.contDiff).add
      (contDiff_const.mul (p0.contDiff.pow 2)))
  have hquad_jets : ∀ a : ℝ,
      fieldGrad (quadField a) 0 0 0 = a ∧ fieldHess (quadField a) 0 0 0 0 = 1 := fun a ↦ by
    have hfg : ∀ τ : Euc 1, fieldGrad (quadField a) τ 0 = emb0 (a + τ 0) := fun τ ↦ by
      have hp : HasFDerivAt (fun s : Euc 1 ↦ s 0) p0 τ := p0.hasFDerivAt
      have hd_in : HasFDerivAt (fun s : Euc 1 ↦ a * s 0 + (1 / 2 : ℝ) * (s 0) ^ 2)
          (a • p0 + (1 / 2 : ℝ) • (((2 : ℕ) • (τ 0) ^ (2 - 1)) • p0)) τ :=
        (hp.const_mul a).fun_add ((hp.pow 2).const_mul (1 / 2 : ℝ))
      have hd : HasFDerivAt (quadField a) (emb0.comp _) τ := emb0.hasFDerivAt.comp τ hd_in
      rw [fieldGrad_def, partialDeriv_def, hd.fderiv]; ext i; rw [Subsingleton.elim i 0]
      simp [emb0, p0]
    refine ⟨by rw [hfg 0]; simp [emb0], ?_⟩
    have hd2 : HasFDerivAt (fun τ : Euc 1 ↦ emb0 (a + τ 0)) (emb0.comp (0 + p0)) 0 :=
      emb0.hasFDerivAt.comp 0 ((hasFDerivAt_const a (0 : Euc 1)).fun_add p0.hasFDerivAt)
    rw [fieldHess_def, show (fun τ ↦ fieldGrad (quadField a) τ 0) =
      fun τ ↦ emb0 (a + τ 0) from funext hfg, partialDeriv_def, hd2.fderiv]; simp [emb0, p0]
  have hA := congr_arg (fun f : Euc 1 → Euc 1 ↦ f 0 0) (hEL (quadField 0) (hquad_c2 0))
  have hB := congr_arg (fun f : Euc 1 → Euc 1 ↦ f 0 0) (hEL (quadField 1) (hquad_c2 1))
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    contELField_1D_kinetic_apply contDiff_freeKinetic1D (hquad_c2 0) 0,
    contELField_1D_kinetic_apply contDiff_quarticKinetic1D (hquad_c2 0) 0,
    contELField_1D_kinetic_apply contDiff_freeKinetic1D (hquad_c2 1) 0,
    contELField_1D_kinetic_apply contDiff_quarticKinetic1D (hquad_c2 1) 0,
    hessian_freeKinetic1D_apply, hessian_quarticKinetic1D_apply,
    (hquad_jets 0).1, (hquad_jets 0).2, (hquad_jets 1).1, (hquad_jets 1).2] at hA hB
  linarith

/-- **Complete non-gauge-equivalent alternative Lagrangians witness ($d = 1$)**:
$g_1(v) = \frac{1}{2} v^2$ and $g_2(v) = \frac{1}{2} v^2 + \frac{1}{12} v^4$ both have everywhere
invertible Hessian, induce the exact same $C^2$ ODE solution set (affine linear motions), and give
alternative field Lagrangians that are not gauge-equivalent. -/
theorem alternative_and_not_gaugeEquiv_freeKinetic1D_quarticKinetic1D :
    (∀ v, IsUnit (hessian freeKinetic1D v)) ∧ (∀ v, IsUnit (hessian quarticKinetic1D v)) ∧
      (∀ u : ℝ → Euc 1, ContDiff ℝ 2 u →
        ((∀ t, contELODE (kineticODELagrangian freeKinetic1D)
            (u t) (deriv u t) (deriv (deriv u) t) = 0) ↔ ∃ a b, ∀ t, u t = a + t • b) ∧
        ((∀ t, contELODE (kineticODELagrangian quarticKinetic1D)
            (u t) (deriv u t) (deriv (deriv u) t) = 0) ↔ ∃ a b, ∀ t, u t = a + t • b)) ∧
      IsContAlternativeLagrangian (odeToFieldLagrangian (kineticODELagrangian freeKinetic1D))
        (odeToFieldLagrangian (kineticODELagrangian quarticKinetic1D)) ∧
      ¬ IsContGaugeEquiv (odeToFieldLagrangian (kineticODELagrangian freeKinetic1D))
        (odeToFieldLagrangian (kineticODELagrangian quarticKinetic1D)) :=
  ⟨isUnit_hessian_freeKinetic1D, isUnit_hessian_quarticKinetic1D, fun _ hu ↦
    ⟨forall_contELODE_kineticODELagrangian_eq_zero_iff_exists_affine
        contDiff_freeKinetic1D isUnit_hessian_freeKinetic1D hu,
      forall_contELODE_kineticODELagrangian_eq_zero_iff_exists_affine
        contDiff_quarticKinetic1D isUnit_hessian_quarticKinetic1D hu⟩,
    isContAlternativeLagrangian_freeKinetic1D_quarticKinetic1D,
    not_isContGaugeEquiv_freeKinetic1D_quarticKinetic1D⟩

end AffineLinearMotions

end Papers.arxiv_2407_07642
