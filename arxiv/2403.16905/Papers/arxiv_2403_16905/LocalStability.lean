module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Properties of some dynamical systems for three collapsing inelastic particles",
   arXiv:2403.16905, https://arxiv.org/abs/2403.16905, DOI:
   https://doi.org/10.1016/j.physd.2024.134477. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2403_16905.FlatSurfaceDynamics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue

/-!
# Jacobian Computations and Local Stability Near the Flat-Surface Region

Appendix A.2 Fréchet derivatives and Jacobians of `oneCollisionMap` and `twoCollisionMap`, the
transverse stability cubic $P_r(x)$ on $\varphi_2 = 0$, local exponential stability of
$(\varphi_1^-, 0)$ (Theorem 1, Remarks 6–7, and boundary erratum at $\theta = \pi / 2$), and the
sharp Lyapunov stability threshold $r^{1/3} + r^{2/3} < \alpha$ for `oneCollisionMap` in the
symmetric case from Section 3.3 and Appendix A.2 of Théophile Dolmaire and Juan J. L. Velázquez,
*Properties of some dynamical systems for three collapsing inelastic particles*
(`arXiv:2403.16905v1`), proved under standard Lean axioms.
-/
public section
namespace Papers.arxiv_2403_16905
/-- Continuous linear map on $\mathbb{R} \times \mathbb{R}$ from a $2 \times 2$ matrix. -/
noncomputable def jacobianCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
theorem jacobianCLM_def (M : Matrix (Fin 2) (Fin 2) ℝ) : jacobianCLM M =
    (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) := by rfl
@[simp, grind =] theorem jacobianCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    jacobianCLM M v = (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) := by rfl
/-- Composition of `jacobianCLM` corresponds to matrix multiplication. -/
theorem jacobianCLM_comp (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (jacobianCLM A).comp (jacobianCLM B) = jacobianCLM (A * B) := by
  apply ContinuousLinearMap.ext; intro v
  ext <;> simp [jacobianCLM_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
/-- Exact $2 \times 2$ Jacobian matrix of `oneCollisionMap r a b θ`. -/
noncomputable def oneCollisionJacobian (r a b θ : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let α := reducedAlpha r θ; let T := b / a; let s := Real.sqrt (1 - 2 * b * p.2)
  let D := oneCollisionDenom r a b θ p
  Matrix.of ![![r * s / D ^ 2, r * b * (p.1 + 1 / T) / (s * D ^ 2)],
    ![(1 - s) * (α * s + p.1) / (b * D ^ 3), ((p.1 + (1 - s) / T) * D +
      2 * (1 - s) * (p.1 + 1 / (2 * T) * (1 - s)) * (α + 1 / T)) / (s * D ^ 3)]]
theorem oneCollisionJacobian_def (r a b θ : ℝ) (p : ℝ × ℝ) : oneCollisionJacobian r a b θ p =
    let α := reducedAlpha r θ; let T := b / a; let s := Real.sqrt (1 - 2 * b * p.2)
    let D := oneCollisionDenom r a b θ p
    Matrix.of ![![r * s / D ^ 2, r * b * (p.1 + 1 / T) / (s * D ^ 2)],
      ![(1 - s) * (α * s + p.1) / (b * D ^ 3), ((p.1 + (1 - s) / T) * D +
        2 * (1 - s) * (p.1 + 1 / (2 * T) * (1 - s)) * (α + 1 / T)) / (s * D ^ 3)]] := by rfl
/-- Fréchet differentiability of `oneCollisionMap r a b θ` with derivative
`oneCollisionJacobian`. -/
theorem hasFDerivAt_oneCollisionMap {r a b θ : ℝ} {p : ℝ × ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : 0 < 1 - 2 * b * p.2) (hD : oneCollisionDenom r a b θ p ≠ 0) :
    HasFDerivAt (oneCollisionMap r a b θ) (jacobianCLM (oneCollisionJacobian r a b θ p)) p := by
  set α := reducedAlpha r θ; set T := b / a; set s := Real.sqrt (1 - 2 * b * p.2)
  have hT : T ≠ 0 := div_ne_zero hb ha; have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hζ).ne'
  have hx := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ) (x := p)
  have hy := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.snd ℝ ℝ ℝ) (x := p)
  have hs_1d : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 - 2 * b * y)) (-b / s) p.2 := by
    rw [show -b / s = 1 / (2 * s) * (0 - 2 * b * 1) by field_simp [hs_ne]; ring]
    exact (Real.hasDerivAt_sqrt hζ.ne').comp p.2
      ((hasDerivAt_const p.2 (1 : ℝ)).sub ((hasDerivAt_id' p.2).const_mul (2 * b)))
  have hs_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt (1 - 2 * b * q.2))
      ((-b / s) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := hs_1d.comp_hasFDerivAt p hy
  have hD_fd := (((hs_fd.const_smul (α + 1 / T)).sub hx).sub
    (hasFDerivAt_const (1 / T) p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ oneCollisionDenom_eq r a b θ q)
  have hf1 : HasFDerivAt (fun q ↦ (oneCollisionMap r a b θ q).1)
      (oneCollisionJacobian r a b θ p 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        oneCollisionJacobian r a b θ p 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert ((hs_fd.const_smul r).mul ((hasDerivAt_inv hD).comp_hasFDerivAt p hD_fd))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
        change (oneCollisionMap r a b θ q).1 =
          r * Real.sqrt (1 - 2 * b * q.2) * (oneCollisionDenom r a b θ q)⁻¹
        rw [oneCollisionMap_fst, div_eq_mul_inv]) using 1
    apply ContinuousLinearMap.ext; intro v
    simp only [add_apply, smul_apply, sub_apply, zero_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      oneCollisionJacobian_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; dsimp only [α, T, s]; field_simp [hT, hs_ne, hD]
    rw [oneCollisionDenom_eq]; field_simp [ha, hb]; ring
  have h1ms : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - Real.sqrt (1 - 2 * b * q.2))
      (0 - (-b / s) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := (hasFDerivAt_const (1 : ℝ) p).sub hs_fd
  have hD2_inv := (hasDerivAt_inv (pow_ne_zero 2 hD)).comp_hasFDerivAt p <|
    (hD_fd.mul hD_fd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ sq (oneCollisionDenom r a b θ q))
  have hf2 : HasFDerivAt (fun q ↦ (oneCollisionMap r a b θ q).2)
      (oneCollisionJacobian r a b θ p 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        oneCollisionJacobian r a b θ p 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert (((h1ms.const_smul (1 / b)).mul (hx.add (h1ms.const_smul (1 / (2 * T))))).mul
      hD2_inv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
        change (oneCollisionMap r a b θ q).2 = 1 / b * (1 - Real.sqrt (1 - 2 * b * q.2)) *
          (q.1 + 1 / (2 * T) * (1 - Real.sqrt (1 - 2 * b * q.2))) *
          (oneCollisionDenom r a b θ q ^ 2)⁻¹
        rw [oneCollisionMap_snd]; dsimp only [T]; ring) using 1
    apply ContinuousLinearMap.ext; intro v
    simp only [add_apply, smul_apply, sub_apply, zero_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.add_apply,
      Function.comp_apply, oneCollisionJacobian_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; dsimp only [α, T, s]
    field_simp [hb, hT, hs_ne, hD]; rw [oneCollisionDenom_eq]; field_simp [ha, hb]; ring
  exact (hf1.prodMk hf2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ (Prod.mk.eta (p := oneCollisionMap r a b θ q)).symm)
/-- Explicit Jacobian matrix of `oneCollisionMap` along the flat line $\varphi_2 = 0$. -/
theorem oneCollisionJacobian_snd_zero {r a b θ x : ℝ} (hx : x ≠ reducedAlpha r θ) :
    oneCollisionJacobian r a b θ (x, 0) =
      let α := reducedAlpha r θ; let T := b / a
      Matrix.of ![![r / (α - x) ^ 2, r * b * (x + 1 / T) / (α - x) ^ 2],
        ![0, x / (α - x) ^ 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [oneCollisionJacobian_def, oneCollisionDenom_snd_zero]
  field_simp [sub_ne_zero.mpr hx.symm]
/-- Tangential eigenvalue $\lambda_1 = r^2 / (\alpha^2 - r - \alpha x)^2$ on $\varphi_2 = 0$. -/
noncomputable def twoCollisionEig1 (r α x : ℝ) : ℝ := r ^ 2 / (α ^ 2 - r - α * x) ^ 2
theorem twoCollisionEig1_def :
    twoCollisionEig1 = fun r α x ↦ r ^ 2 / (α ^ 2 - r - α * x) ^ 2 := by rfl
theorem twoCollisionEig1_eq (r α x : ℝ) :
    twoCollisionEig1 r α x = r ^ 2 / (α ^ 2 - r - α * x) ^ 2 := by rfl
/-- Transverse eigenvalue $\lambda_2 = r x / ((\alpha - x)(\alpha^2 - r - \alpha x)^2)$. -/
noncomputable def twoCollisionEig2 (r α x : ℝ) : ℝ := r * x / ((α - x) * (α ^ 2 - r - α * x) ^ 2)
theorem twoCollisionEig2_def :
    twoCollisionEig2 = fun r α x ↦ r * x / ((α - x) * (α ^ 2 - r - α * x) ^ 2) := by rfl
theorem twoCollisionEig2_eq (r α x : ℝ) :
    twoCollisionEig2 r α x = r * x / ((α - x) * (α ^ 2 - r - α * x) ^ 2) := by rfl
/-- Upper-triangular Jacobian matrix of `twoCollisionMap` along $\varphi_2 = 0$. -/
noncomputable def twoCollisionJacobianFlat (r a b θ x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let α := reducedAlpha r θ; let T := b / a
  Matrix.of ![![twoCollisionEig1 r α x,
    r * b * (r * T * (x + 1 / T) + x * (r / (α - x) + T)) / (T * (α ^ 2 - r - α * x) ^ 2)],
    ![0, twoCollisionEig2 r α x]]
theorem twoCollisionJacobianFlat_def (r a b θ x : ℝ) : twoCollisionJacobianFlat r a b θ x =
    let α := reducedAlpha r θ; let T := b / a
    Matrix.of ![![twoCollisionEig1 r α x,
      r * b * (r * T * (x + 1 / T) + x * (r / (α - x) + T)) / (T * (α ^ 2 - r - α * x) ^ 2)],
      ![0, twoCollisionEig2 r α x]] := by rfl
/-- Fréchet differentiability of `twoCollisionMap` via chain rule on `oneCollisionMap`. -/
theorem hasFDerivAt_twoCollisionMap {r a b θ : ℝ} {p : ℝ × ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ₁ : 0 < 1 - 2 * b * p.2) (hD₁ : oneCollisionDenom r a b θ p ≠ 0)
    (hζ₂ : 0 < 1 - 2 * a * (oneCollisionMap r a b θ p).2)
    (hD₂ : oneCollisionDenom r b a θ (oneCollisionMap r a b θ p) ≠ 0) :
    HasFDerivAt (twoCollisionMap r a b θ)
      (jacobianCLM (oneCollisionJacobian r b a θ (oneCollisionMap r a b θ p) *
        oneCollisionJacobian r a b θ p)) p := by
  rw [← jacobianCLM_comp, twoCollisionMap_def]
  exact (hasFDerivAt_oneCollisionMap hb ha hζ₂ hD₂).comp p
    (hasFDerivAt_oneCollisionMap ha hb hζ₁ hD₁)
/-- Fréchet differentiability of `twoCollisionMap` at $(x, 0)$ with upper-triangular Jacobian. -/
theorem hasFDerivAt_twoCollisionMap_snd_zero {r a b θ x : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : x ≠ reducedAlpha r θ) (hden : reducedAlpha r θ * (reducedAlpha r θ - x) - r ≠ 0) :
    HasFDerivAt (twoCollisionMap r a b θ)
      (jacobianCLM (twoCollisionJacobianFlat r a b θ x)) (x, 0) := by
  have hw := (isTwoCollisionWellDefined_snd_zero_iff r a b θ x).mpr ⟨hx, hden⟩
  simp only [isTwoCollisionWellDefined_iff, isOneCollisionWellDefined_iff] at hw
  convert hasFDerivAt_twoCollisionMap ha hb (by norm_num) hw.1.2
    (by simp [oneCollisionMap_snd_zero]) hw.2.2 using 2
  have hsub' : reducedAlpha r θ - r / (reducedAlpha r θ - x) ≠ 0 := by
    have := hw.2.2; rwa [oneCollisionMap_snd_zero, oneCollisionDenom_snd_zero] at this
  have hx' : r / (reducedAlpha r θ - x) ≠ reducedAlpha r θ := (sub_ne_zero.mp hsub').symm
  rw [oneCollisionMap_snd_zero, oneCollisionJacobian_snd_zero hx,
    oneCollisionJacobian_snd_zero hx', twoCollisionJacobianFlat_def]
  generalize reducedAlpha r θ = α at hx hden hsub' ⊢
  have hsub : α - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hden' : α ^ 2 - r - α * x ≠ 0 := fun h ↦
    hden (by linarith [show α * (α - x) - r = α ^ 2 - r - α * x by ring])
  have hsub'_eq : α - r / (α - x) = (α ^ 2 - r - α * x) / (α - x) := by field_simp [hsub]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      twoCollisionEig1_eq, twoCollisionEig2_eq]
  · rw [hsub'_eq]; field_simp [hsub, hden']; ring
  · rw [hsub'_eq]; field_simp [ha, hb, hsub, hden']
  · ring
  · rw [hsub'_eq]; field_simp [hsub, hden']; ring
/-- Partial derivative of the second component of `twoCollisionMap` along $\varphi_1$ vanishes on
$\varphi_2 = 0$. -/
theorem fderiv_twoCollisionMap_snd_fst_zero {r a b θ x : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : x ≠ reducedAlpha r θ) (hden : reducedAlpha r θ * (reducedAlpha r θ - x) - r ≠ 0) :
    (fderiv ℝ (fun p ↦ (twoCollisionMap r a b θ p).2) (x, 0)) (1, 0) = 0 := by
  rw [(hasFDerivAt_twoCollisionMap_snd_zero ha hb hx hden).snd.fderiv]
  simp [twoCollisionJacobianFlat_def]
/-- Positivity of `twoCollisionEig1 r α x` when $r \ne 0$ and denominator is non-zero. -/
theorem twoCollisionEig1_pos {r α x : ℝ} (hr : r ≠ 0) (hden : α ^ 2 - r - α * x ≠ 0) :
    0 < twoCollisionEig1 r α x :=
  (twoCollisionEig1_eq r α x).symm ▸ div_pos (sq_pos_of_ne_zero hr) (sq_pos_of_ne_zero hden)
@[simp, grind =] theorem twoCollisionEig1_zero (r α : ℝ) :
    twoCollisionEig1 r α 0 = r ^ 2 / (α ^ 2 - r) ^ 2 := by simp [twoCollisionEig1_eq]
/-- Strict monotonicity of `twoCollisionEig1 r α` on $[0, \alpha - r / \alpha)$. -/
theorem strictMonoOn_twoCollisionEig1 {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    StrictMonoOn (twoCollisionEig1 r α) (Set.Ico 0 (α - r / α)) := fun x _ y hy hxy ↦ by
  rw [twoCollisionEig1_eq, twoCollisionEig1_eq]
  have hdy : 0 < α ^ 2 - r - α * y := by linarith [(flatSurfaceMap_pos_on_Ico hr hα hy).1]
  have hlt : α ^ 2 - r - α * y < α ^ 2 - r - α * x := by nlinarith
  exact div_lt_div_of_pos_left (sq_pos_of_pos hr) (sq_pos_of_pos hdy)
    (sq_lt_sq.mpr (by rw [abs_of_pos hdy, abs_of_pos (lt_trans hdy hlt)]; exact hlt))
/-- Transverse stability cubic $P_r(x) = (x - \alpha)(\alpha^2 - r - \alpha x)^2 + r x$. -/
def stabilityCubic (r α x : ℝ) : ℝ := (x - α) * (α ^ 2 - r - α * x) ^ 2 + r * x
theorem stabilityCubic_def :
    stabilityCubic = fun r α x ↦ (x - α) * (α ^ 2 - r - α * x) ^ 2 + r * x := by rfl
theorem stabilityCubic_eq (r α x : ℝ) :
    stabilityCubic r α x = (x - α) * (α ^ 2 - r - α * x) ^ 2 + r * x := by rfl
/-- Expanded cubic form of `stabilityCubic r α x`. -/
theorem stabilityCubic_expanded (r α x : ℝ) :
    stabilityCubic r α x = α ^ 2 * x ^ 3 - α * (3 * α ^ 2 - 2 * r) * x ^ 2 +
      ((α ^ 2 - r) * (3 * α ^ 2 - r) + r) * x - α * (α ^ 2 - r) ^ 2 := by
  rw [stabilityCubic_eq]; ring
@[simp, grind =] theorem stabilityCubic_zero (r α : ℝ) :
    stabilityCubic r α 0 = -α * (α ^ 2 - r) ^ 2 := by rw [stabilityCubic_eq]; ring
/-- Equivalence $\lambda_2 < 1 \iff P_r(x) < 0$ for $x < \alpha$ away from the singularity. -/
theorem twoCollisionEig2_lt_one_iff {r α x : ℝ} (hx : x < α) (hden : α ^ 2 - r - α * x ≠ 0) :
    twoCollisionEig2 r α x < 1 ↔ stabilityCubic r α x < 0 := by
  rw [twoCollisionEig2_eq, stabilityCubic_eq,
    div_lt_one (mul_pos (sub_pos.mpr hx) (sq_pos_of_ne_zero hden))]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Derivative of `stabilityCubic r α` at `x`. -/
theorem hasDerivAt_stabilityCubic (r α x : ℝ) :
    HasDerivAt (stabilityCubic r α)
      ((α ^ 2 - r - α * x) ^ 2 - 2 * α * (x - α) * (α ^ 2 - r - α * x) + r) x := by
  have h1 : HasDerivAt (fun y ↦ y - α) (1 - 0) x := (hasDerivAt_id' x).sub (hasDerivAt_const x α)
  have h2 : HasDerivAt (fun y ↦ α ^ 2 - r - α * y) (0 - α * 1) x :=
    (hasDerivAt_const x (α ^ 2 - r)).sub ((hasDerivAt_id' x).const_mul α)
  have hsq : HasDerivAt (fun y ↦ (α ^ 2 - r - α * y) ^ 2)
      ((0 - α * 1) * (α ^ 2 - r - α * x) + (α ^ 2 - r - α * x) * (0 - α * 1)) x :=
    (h2.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ sq (α ^ 2 - r - α * y))
  have h3 := ((h1.mul hsq).add ((hasDerivAt_id' x).const_mul r)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  rwa [show (1 - 0) * (α ^ 2 - r - α * x) ^ 2 +
      (x - α) * ((0 - α * 1) * (α ^ 2 - r - α * x) + (α ^ 2 - r - α * x) * (0 - α * 1)) + r * 1 =
      (α ^ 2 - r - α * x) ^ 2 - 2 * α * (x - α) * (α ^ 2 - r - α * x) + r by ring] at h3
/-- Minimum derivative value $r - r^2 / 3$ of `stabilityCubic r α` at $\alpha - 2r / (3\alpha)$. -/
theorem deriv_stabilityCubic_min {r α : ℝ} (hα : α ≠ 0) :
    deriv (stabilityCubic r α) (α - 2 * r / (3 * α)) = r - r ^ 2 / 3 := by
  rw [(hasDerivAt_stabilityCubic r α _).deriv]; field_simp [hα]; ring
/-- Global lower bound $r - r^2 / 3 \le P_r'(x)$. -/
theorem deriv_stabilityCubic_ge (r α x : ℝ) : r - r ^ 2 / 3 ≤ deriv (stabilityCubic r α) x := by
  rw [(hasDerivAt_stabilityCubic r α x).deriv]
  linarith [show 0 ≤ 3 * (α ^ 2 - r - α * x + r / 3) ^ 2 by positivity,
    show (α ^ 2 - r - α * x) ^ 2 - 2 * α * (x - α) * (α ^ 2 - r - α * x) + r =
      3 * (α ^ 2 - r - α * x + r / 3) ^ 2 + (r - r ^ 2 / 3) by ring]
/-- Strict monotonicity of `stabilityCubic r α` on $\mathbb{R}$ when $r \in (0, 3)$. -/
theorem strictMono_stabilityCubic {r : ℝ} (hr₀ : 0 < r) (hr₃ : r < 3) (α : ℝ) :
    StrictMono (stabilityCubic r α) :=
  strictMono_of_deriv_pos fun x ↦ lt_of_lt_of_le (by nlinarith) (deriv_stabilityCubic_ge r α x)
private theorem rpow_cube_identities {r : ℝ} (hr : 0 < r) :
    (r ^ ((1 : ℝ) / 3)) ^ 2 = r ^ ((2 : ℝ) / 3) ∧ (r ^ ((1 : ℝ) / 3)) ^ 3 = r :=
  ⟨by rw [sq, ← Real.rpow_add hr]; norm_num,
    by rw [← Real.rpow_natCast (r ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hr.le]; norm_num⟩
/-- Strict discriminant inequality $4r < \alpha^2$ whenever $r^{1/3} + r^{2/3} < \alpha$. -/
theorem four_mul_lt_sq_of_rpow_sum_lt {r α : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hcub : r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < α) : 4 * r < α ^ 2 := by
  set c := r ^ ((1 : ℝ) / 3); have hc_pos : 0 < c := Real.rpow_pos_of_pos hr.1 _
  have hc_lt_one : c < 1 := Real.rpow_lt_one hr.1.le hr.2 (by norm_num)
  obtain ⟨hc2, hc3⟩ := rpow_cube_identities hr.1; rw [← hc2] at hcub
  linarith [show (c + c ^ 2) ^ 2 < α ^ 2 by nlinarith [hc_pos],
    show (c + c ^ 2) ^ 2 - 4 * c ^ 3 = c ^ 2 * (1 - c) ^ 2 by ring,
    mul_pos (sq_pos_of_pos hc_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hc_lt_one.ne'))]
private theorem stabilityCubic_vieta {r α u v : ℝ} (hs : u + v = α) (hm : u * v = r) :
    stabilityCubic r α u = v * (u ^ 2 - v ^ 4) := by
  rw [stabilityCubic_eq, ← hs, ← hm]; ring
/-- Value of `stabilityCubic` at $\varphi_1^+$ factored via Vieta relations. -/
theorem stabilityCubic_flatFixedPlus {r α : ℝ} (hΔ : 4 * r ≤ α ^ 2) :
    stabilityCubic r α (flatFixedPlus r α) =
      flatFixedMinus r α * (flatFixedPlus r α ^ 2 - flatFixedMinus r α ^ 4) :=
  stabilityCubic_vieta ((add_comm _ _).trans (flatFixedMinus_add_flatFixedPlus r α))
    ((mul_comm _ _).trans (flatFixedMinus_mul_flatFixedPlus hΔ))
/-- Strict positivity of `stabilityCubic` at $\varphi_1^+$ for $r, \alpha \in (0, 1)$. -/
theorem stabilityCubic_flatFixedPlus_pos {r α : ℝ} (hr : r ∈ Set.Ioo 0 1) (hα : α ∈ Set.Ioo 0 1)
    (hΔ : 4 * r ≤ α ^ 2) : 0 < stabilityCubic r α (flatFixedPlus r α) := by
  rw [stabilityCubic_flatFixedPlus hΔ]
  have hm_pos := flatFixedMinus_pos hr.1 hα.1; have hle := flatFixedMinus_le_flatFixedPlus r α
  have hp_lt_one : flatFixedPlus r α < 1 :=
    lt_trans (flatFixedPlus_lt_asymptote hr.1 hα.1 hΔ) (by linarith [div_pos hr.1 hα.1, hα.2])
  have hm2_lt : flatFixedMinus r α ^ 2 < flatFixedPlus r α := by nlinarith
  exact mul_pos hm_pos (sub_pos.mpr (by nlinarith))
/-- Value of `stabilityCubic` at $\varphi_1^-$ factored via Vieta relations. -/
theorem stabilityCubic_flatFixedMinus {r α : ℝ} (hΔ : 4 * r ≤ α ^ 2) :
    stabilityCubic r α (flatFixedMinus r α) =
      flatFixedPlus r α * (flatFixedMinus r α ^ 2 - flatFixedPlus r α ^ 4) :=
  stabilityCubic_vieta (flatFixedMinus_add_flatFixedPlus r α) (flatFixedMinus_mul_flatFixedPlus hΔ)
/-- Equivalence $P_r(\varphi_1^-) < 0 \iff r^{1/3} + r^{2/3} < \alpha$. -/
theorem stabilityCubic_flatFixedMinus_lt_zero_iff {r α : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hα : α ∈ Set.Ioo 0 1) (hΔ : 4 * r ≤ α ^ 2) :
    stabilityCubic r α (flatFixedMinus r α) < 0 ↔
      r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < α := by
  rw [stabilityCubic_flatFixedMinus hΔ]
  set xm := flatFixedMinus r α; set xp := flatFixedPlus r α; set c := r ^ ((1 : ℝ) / 3)
  have hle : xm ≤ xp := flatFixedMinus_le_flatFixedPlus r α
  have hm0 : 0 < xm := flatFixedMinus_pos hr.1 hα.1; have hp0 : 0 < xp := lt_of_lt_of_le hm0 hle
  have hs : xm + xp = α := flatFixedMinus_add_flatFixedPlus r α
  have hm : xm * xp = r := flatFixedMinus_mul_flatFixedPlus hΔ
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hr.1 _
  have hc_lt1 : c < 1 := Real.rpow_lt_one hr.1.le hr.2 (by positivity)
  obtain ⟨hc2, hc3⟩ := rpow_cube_identities hr.1; change c ^ 2 = _ at hc2; change c ^ 3 = r at hc3
  have hxm_lt_c : xm < c := by
    by_contra! hge; have h1 := mul_le_mul hge (le_trans hge hle) hc_pos.le (le_trans hc_pos.le hge)
    linarith [mul_lt_mul_of_pos_left hc_lt1 (sq_pos_of_pos hc_pos),
      show c * c = c ^ 2 by ring, show c ^ 3 = c ^ 2 * c by ring]
  have hfac : c * (c + c ^ 2 - α) = (c - xm) * (c - xp) := by linear_combination hc3 - hm + c * hs
  rw [← hc2]; have hcm_pos : 0 < c - xm := sub_pos.mpr hxm_lt_c
  refine ⟨fun h ↦ ?_, fun h ↦ mul_neg_of_pos_of_neg hp0 ?_⟩
  · have hxm_lt_xp2 : xm < xp ^ 2 := by
      by_contra! hle'; linarith [neg_of_mul_neg_right h hp0.le,
        pow_le_pow_left₀ (sq_nonneg xp) hle' 2, show (xp ^ 2) ^ 2 = xp ^ 4 by ring]
    have hc_lt_xp : c < xp := by
      by_contra! hle'; linarith [pow_le_pow_left₀ hp0.le hle' 3,
        mul_lt_mul_of_pos_right hxm_lt_xp2 hp0, show xp ^ 2 * xp = xp ^ 3 by ring]
    nlinarith [hfac ▸ mul_neg_of_pos_of_neg hcm_pos (sub_neg.mpr hc_lt_xp)]
  · have hc_lt_xp : c < xp := by
      nlinarith [hfac ▸ mul_neg_of_pos_of_neg hc_pos (by linarith : c + c ^ 2 - α < 0)]
    have hxm_lt_xp2 : xm < xp ^ 2 := by
      by_contra! hle'; linarith [pow_lt_pow_left₀ hc_lt_xp hc_pos.le (by decide : 3 ≠ 0),
        mul_le_mul_of_nonneg_right hle' hp0.le, show xp ^ 3 = xp ^ 2 * xp by ring]
    linarith [pow_lt_pow_left₀ hxm_lt_xp2 hm0.le (by decide : 2 ≠ 0),
      show (xp ^ 2) ^ 2 = xp ^ 4 by ring]
/-- Unique real root `x_bar` of `stabilityCubic r α` in $(\varphi_1^-, \varphi_1^+)$ when
$r^{1/3} + r^{2/3} < \alpha$. -/
theorem existsUnique_stabilityCubic_root {r α : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hα : α ∈ Set.Ioo 0 1) (hcub : r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < α) :
    ∃ x_bar ∈ Set.Ioo (flatFixedMinus r α) (flatFixedPlus r α),
      stabilityCubic r α x_bar = 0 ∧ ∀ x : ℝ, (stabilityCubic r α x < 0 ↔ x < x_bar) ∧
        (stabilityCubic r α x = 0 ↔ x = x_bar) := by
  have hΔ := four_mul_lt_sq_of_rpow_sum_lt hr hcub
  have hmono := strictMono_stabilityCubic hr.1 (by linarith [hr.2]) α
  have hlt_m := (stabilityCubic_flatFixedMinus_lt_zero_iff hr hα hΔ.le).mpr hcub
  have hgt_p := stabilityCubic_flatFixedPlus_pos hr hα hΔ.le
  have hcont : Continuous (stabilityCubic r α) := by rw [stabilityCubic_def]; fun_prop
  obtain ⟨x_bar, hx_Icc, hx_eq⟩ := intermediate_value_Icc
    (flatFixedMinus_le_flatFixedPlus r α) hcont.continuousOn ⟨hlt_m.le, hgt_p.le⟩
  refine ⟨x_bar, ⟨lt_of_le_of_ne hx_Icc.1 fun h ↦ by rw [← h] at hx_eq; linarith,
    lt_of_le_of_ne hx_Icc.2 fun h ↦ by rw [h] at hx_eq; linarith⟩, hx_eq, fun x ↦ ?_⟩
  exact ⟨by rw [← hx_eq]; exact hmono.lt_iff_lt, by rw [← hx_eq]; exact hmono.injective.eq_iff⟩
/-- Sufficient small-$r$ bound $r < (-\cos \theta / 4)^3$ ensuring $r^{1/3} + r^{2/3} < \alpha$ for
$\theta \in (\pi / 2, \pi]$. -/
theorem rpow_sum_lt_reducedAlpha_of_lt_cube {θ : ℝ} (hθ : θ ∈ Set.Ioc (Real.pi / 2) Real.pi) :
    let r₀ := ((-Real.cos θ) / 4) ^ 3
    r₀ ∈ Set.Ioo 0 1 ∧ ∀ r ∈ Set.Ioo 0 r₀, r ∈ Set.Ioo 0 1 ∧ reducedAlpha r θ ∈ Set.Ioo 0 1 ∧
      r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < reducedAlpha r θ := by
  intro r₀; have hq_pos : 0 < (-Real.cos θ) / 4 := by
    have := Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2, Real.pi_pos]); linarith
  have hr₀_lt : r₀ < 1 := lt_of_le_of_lt
    (pow_le_pow_left₀ hq_pos.le (by linarith [Real.neg_one_le_cos θ] : (-Real.cos θ) / 4 ≤ 1 / 4) 3)
    (by norm_num)
  refine ⟨⟨pow_pos hq_pos 3, hr₀_lt⟩, fun r hr ↦ ?_⟩
  have hr_Ioo : r ∈ Set.Ioo 0 1 := ⟨hr.1, lt_trans hr.2 hr₀_lt⟩
  set c := r ^ ((1 : ℝ) / 3); have hc_pos : 0 < c := Real.rpow_pos_of_pos hr.1 _
  have hc_lt : c < (-Real.cos θ) / 4 :=
    (Real.rpow_lt_rpow hr.1.le hr.2 (by norm_num)).trans_eq <| by
      dsimp only [r₀]
      rw [← Real.rpow_natCast ((-Real.cos θ) / 4) 3, ← Real.rpow_mul hq_pos.le]; norm_num
  have hα_gt : (-Real.cos θ) / 2 < reducedAlpha r θ := by rw [reducedAlpha_eq]; nlinarith [hr.1]
  exact ⟨hr_Ioo,
    ⟨reducedAlpha_pos (by linarith [hr.1]) hθ, reducedAlpha_lt_one hr_Ioo.1 hr_Ioo.2 θ⟩,
    by rw [← (rpow_cube_identities hr.1).1]; nlinarith [Real.neg_one_le_cos θ]⟩
/-- Boundary counterexample at $\theta = \pi / 2$ showing $\alpha = 0$, $\varphi_1^\pm = 0$, and no
point $(x, 0)$ lies in `twoCollisionDomain`. -/
theorem erratum_thm1_right_angle_counterexample :
    Real.pi / 2 ∈ Set.Ico (Real.pi / 2) Real.pi ∧ ∀ r ∈ Set.Ioo 0 1,
      reducedAlpha r (Real.pi / 2) = 0 ∧ flatFixedMinus r (reducedAlpha r (Real.pi / 2)) = 0 ∧
      flatFixedPlus r (reducedAlpha r (Real.pi / 2)) = 0 ∧
      ∀ x : ℝ, (x, 0) ∉ twoCollisionDomain r 1 1 (Real.pi / 2) := by
  refine ⟨⟨le_rfl, by linarith [Real.pi_pos]⟩, fun r hr ↦ ?_⟩
  have hα : reducedAlpha r (Real.pi / 2) = 0 := reducedAlpha_pi_div_two r
  refine ⟨hα, by rw [flatFixedMinus_eq, hα, Real.sqrt_eq_zero_of_nonpos (by linarith [hr.1])]; ring,
    by rw [flatFixedPlus_eq, hα, Real.sqrt_eq_zero_of_nonpos (by linarith [hr.1])]; ring,
    fun x hmem ↦ ?_⟩
  obtain ⟨hx0, -, hx'0, -, hw⟩ := (mem_twoCollisionDomain_iff r 1 1 (Real.pi / 2) (x, 0)).mp hmem 0
  dsimp only [Function.iterate_zero, id_eq] at hx0 hx'0 hw
  rw [isTwoCollisionWellDefined_snd_zero_iff, hα] at hw
  rw [oneCollisionMap_snd_zero, hα, zero_sub, div_neg] at hx'0
  linarith [div_pos hr.1 (lt_of_le_of_ne hx0 hw.1.symm)]
private theorem oneCollisionMap_flatFixed {r a b θ : ℝ} (hr : 0 < r)
    (hα : 0 < reducedAlpha r θ) (hΔ : 4 * r ≤ reducedAlpha r θ ^ 2) :
    oneCollisionMap r a b θ (flatFixedMinus r (reducedAlpha r θ), 0) =
        (flatFixedMinus r (reducedAlpha r θ), 0) ∧
      oneCollisionMap r a b θ (flatFixedPlus r (reducedAlpha r θ), 0) =
        (flatFixedPlus r (reducedAlpha r θ), 0) := by
  set α := reducedAlpha r θ; set xm := flatFixedMinus r α; set xp := flatFixedPlus r α
  have hm_pos : 0 < xm := flatFixedMinus_pos hr hα
  have hsum : xm + xp = α := flatFixedMinus_add_flatFixedPlus r α
  have hp_pos : 0 < xp := lt_of_lt_of_le hm_pos (flatFixedMinus_le_flatFixedPlus r α)
  have hmul : xm * xp = r := flatFixedMinus_mul_flatFixedPlus hΔ
  refine ⟨?_, ?_⟩ <;> rw [oneCollisionMap_snd_zero] <;> ext <;> try rfl
  · dsimp only; rw [show α - xm = xp by linarith, ← hmul]; field_simp [hp_pos.ne']
  · dsimp only; rw [show α - xp = xm by linarith, ← hmul]; field_simp [hm_pos.ne']
private def admOpen (r a b θ : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < 1 - 2 * b * q.2 ∧ 0 < oneCollisionDenom r a b θ q ∧
    0 < (oneCollisionMap r a b θ q).1 ∧ 0 < 1 - 2 * a * (oneCollisionMap r a b θ q).2 ∧
    0 < oneCollisionDenom r b a θ (oneCollisionMap r a b θ q)}
private theorem isOpen_admOpen {r a b θ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsOpen (admOpen r a b θ) := by
  have hc1 : Continuous (fun q : ℝ × ℝ ↦ 1 - 2 * b * q.2) := by fun_prop
  have hc2 : Continuous (oneCollisionDenom r a b θ) := by rw [oneCollisionDenom_def]; fun_prop
  have hc3 : Continuous (fun w : ℝ × ℝ ↦ 1 - 2 * a * w.2) := by fun_prop
  have hc4 : Continuous (oneCollisionDenom r b a θ) := by rw [oneCollisionDenom_def]; fun_prop
  have hpre : IsOpen {q : ℝ × ℝ | 0 < 1 - 2 * b * q.2 ∧ 0 < oneCollisionDenom r a b θ q} :=
    (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)
  have hCont_F₁ : ContinuousOn (oneCollisionMap r a b θ)
      {q : ℝ × ℝ | 0 < 1 - 2 * b * q.2 ∧ 0 < oneCollisionDenom r a b θ q} := fun q hq ↦
    (hasFDerivAt_oneCollisionMap ha hb hq.1 hq.2.ne').continuousAt.continuousWithinAt
  have hV : IsOpen {w : ℝ × ℝ | 0 < w.1 ∧ 0 < 1 - 2 * a * w.2 ∧
      0 < oneCollisionDenom r b a θ w} := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const hc3).inter (isOpen_lt continuous_const hc4))
  convert hCont_F₁.isOpen_inter_preimage hpre hV using 1
  ext q; simp only [admOpen, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
private theorem mem_admOpen_snd_zero {r a b θ x : ℝ} (hr : 0 < r) (hα : 0 < reducedAlpha r θ)
    (hx : x ∈ Set.Ico 0 (reducedAlpha r θ - r / reducedAlpha r θ)) :
    (x, 0) ∈ admOpen r a b θ := by
  set α := reducedAlpha r θ; have hx_α : x < α := by linarith [hx.2, div_pos hr hα]
  refine ⟨by norm_num, by rw [oneCollisionDenom_snd_zero]; linarith,
    by rw [oneCollisionMap_snd_zero]; exact div_pos hr (by linarith),
    by rw [oneCollisionMap_snd_zero]; norm_num, ?_⟩
  rw [oneCollisionMap_snd_zero, oneCollisionDenom_snd_zero,
    show α - r / (α - x) = (α * (α - x) - r) / (α - x) by field_simp [(by linarith : α - x ≠ 0)]]
  exact div_pos (flatSurfaceMap_pos_on_Ico hr hα hx).1 (by linarith)
private theorem adm_step_nonneg {r a b θ : ℝ} {q : ℝ × ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hq1 : 0 ≤ q.1) (hq2 : 0 ≤ q.2) (hadm : q ∈ admOpen r a b θ) :
    0 ≤ (oneCollisionMap r a b θ q).2 ∧ 0 ≤ (twoCollisionMap r a b θ q).1 ∧
      0 ≤ (twoCollisionMap r a b θ q).2 ∧ IsTwoCollisionWellDefined r a b θ q := by
  obtain ⟨hζ1, hD1, hF1_1, hζ2, hD2⟩ := hadm
  have hs1 : 0 ≤ 1 - Real.sqrt (1 - 2 * b * q.2) :=
    sub_nonneg.mpr ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq Real.sqrt_one)
  have hF1_2 : 0 ≤ (oneCollisionMap r a b θ q).2 := by
    have := (by positivity : 0 ≤ 1 / (2 * (b / a))); rw [oneCollisionMap_snd]; positivity
  have hs2 : 0 ≤ 1 - Real.sqrt (1 - 2 * a * (oneCollisionMap r a b θ q).2) :=
    sub_nonneg.mpr ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq Real.sqrt_one)
  have hF_2 : 0 ≤ (twoCollisionMap r a b θ q).2 := by
    have := (by positivity : 0 ≤ 1 / (2 * (a / b))); have := hF1_1.le
    rw [twoCollisionMap_apply, oneCollisionMap_snd]; positivity
  exact ⟨hF1_2, by rw [twoCollisionMap_apply, oneCollisionMap_fst]; exact
    (div_pos (mul_pos hr (Real.sqrt_pos.mpr hζ2)) hD2).le, hF_2,
    (isTwoCollisionWellDefined_iff r a b θ q).mpr
      ⟨(isOneCollisionWellDefined_iff r a b θ q).mpr ⟨hζ1.le, hD1.ne'⟩,
        (isOneCollisionWellDefined_iff r b a θ _).mpr ⟨hζ2.le, hD2.ne'⟩⟩⟩
private theorem exists_local_contraction_box {r a b θ : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (ha : 0 < a) (hb : 0 < b) (hα : reducedAlpha r θ ∈ Set.Ioo 0 1)
    (hcub : r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < reducedAlpha r θ) :
    let xm := flatFixedMinus r (reducedAlpha r θ)
    ∃ δ₀ > 0, δ₀ ≤ xm / 2 ∧ ∃ K > 0, ∃ C > 0, ∃ ρ₀ ∈ Set.Ioo 0 1,
      let B₀ := {p : ℝ × ℝ | |p.1 - xm| ≤ δ₀ ∧ 0 ≤ p.2 ∧ K * p.2 ≤ δ₀}
      B₀ ⊆ twoCollisionDomain r a b θ ∧ ∀ q ∈ B₀, ∀ k : ℕ,
        ‖(twoCollisionMap r a b θ)^[k] q - (xm, 0)‖ ≤ C * ρ₀ ^ k * ‖q - (xm, 0)‖ := by
  intro xm; set α := reducedAlpha r θ; set xp := flatFixedPlus r α; set p_m : ℝ × ℝ := (xm, 0)
  have hΔ : 4 * r < α ^ 2 := four_mul_lt_sq_of_rpow_sum_lt hr hcub
  have hm_pos : 0 < xm := flatFixedMinus_pos hr.1 hα.1
  have hmp_lt : xm < xp := flatFixedMinus_lt_flatFixedPlus hΔ; have hp0 := lt_trans hm_pos hmp_lt
  have hsum : xm + xp = α := flatFixedMinus_add_flatFixedPlus r α
  have hmul : xm * xp = r := flatFixedMinus_mul_flatFixedPlus hΔ.le
  have hp_lt_s : xp < α - r / α := flatFixedPlus_lt_asymptote hr.1 hα.1 hΔ.le
  have hden_m := flatSurface_denom_flatFixedMinus hΔ.le
  have hden_m' : α ^ 2 - r - α * xm = xp ^ 2 := by
    linarith [show α * (α - xm) - r = α ^ 2 - r - α * xm by ring]
  set eig1 := twoCollisionEig1 r α xm; set eig2 := twoCollisionEig2 r α xm
  have heig1_pos : 0 < eig1 := twoCollisionEig1_pos hr.1.ne' (hden_m' ▸ pow_ne_zero 2 hp0.ne')
  have heig1_lt : eig1 < 1 := by
    dsimp only [eig1]; rw [twoCollisionEig1_eq, hden_m', ← hmul,
      show (xm * xp) ^ 2 / (xp ^ 2) ^ 2 = (xm / xp) ^ 2 by field_simp [hp0.ne']]
    nlinarith [(div_lt_one hp0).mpr hmp_lt, div_pos hm_pos hp0]
  have heig2_pos : 0 < eig2 := by
    dsimp only [eig2]; rw [twoCollisionEig2_eq]
    exact div_pos (mul_pos hr.1 hm_pos) (mul_pos (by linarith) (hden_m' ▸ by positivity))
  have heig2_lt : eig2 < 1 := (twoCollisionEig2_lt_one_iff (by linarith)
    (hden_m' ▸ pow_ne_zero 2 hp0.ne')).mpr
    ((stabilityCubic_flatFixedMinus_lt_zero_iff hr hα hΔ.le).mpr hcub)
  set μ := max eig1 eig2; have hμ_lt : μ < 1 := max_lt heig1_lt heig2_lt
  have hμ_pos : 0 < μ := lt_of_lt_of_le heig1_pos (le_max_left _ _); set ε := (1 - μ) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set ρ₀ := μ + 2 * ε; set β := twoCollisionJacobianFlat r a b θ xm 0 1; set K := (|β| + 1) / ε
  have hρ₀ : ρ₀ ∈ Set.Ioo 0 1 := ⟨by dsimp only [ρ₀]; linarith, by dsimp only [ρ₀, ε]; linarith⟩
  have hK : 0 < K := div_pos (by positivity) hε; let wn (u : ℝ × ℝ) : ℝ := max |u.1| (K * |u.2|)
  have hwn_norm : ∀ u : ℝ × ℝ, wn u ≤ max 1 K * ‖u‖ := fun u ↦ by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le ((one_mul |u.1|).symm.le.trans (mul_le_mul (le_max_left 1 K)
        (le_max_left _ _) (abs_nonneg _) (by positivity)))
      (mul_le_mul (le_max_right 1 K) (le_max_right _ _) (abs_nonneg _) (by positivity))
  have hnorm_wn : ∀ u : ℝ × ℝ, ‖u‖ ≤ max 1 (1 / K) * wn u := fun u ↦ by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le ((one_mul |u.1|).symm.le.trans (mul_le_mul (le_max_left 1 (1 / K))
        (le_max_left _ _) (abs_nonneg _) (by positivity)))
      ((show |u.2| = (1 / K) * (K * |u.2|) by field_simp [hK.ne']).le.trans
        (mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (by positivity)))
  have hwn_add : ∀ u e : ℝ × ℝ, wn (u + e) ≤ wn u + wn e := fun u e ↦
    max_le ((abs_add_le u.1 e.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (((mul_le_mul_of_nonneg_left (abs_add_le u.2 e.2) hK.le).trans_eq (mul_add _ _ _)).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
  set F := twoCollisionMap r a b θ; set L := jacobianCLM (twoCollisionJacobianFlat r a b θ xm)
  have hf_m := (oneCollisionMap_flatFixed (a := a) (b := b) hr.1 hα.1 hΔ.le).1
  have hF_pm : F p_m = p_m := by
    dsimp only [F, p_m]; rw [twoCollisionMap_apply, hf_m,
      (oneCollisionMap_flatFixed hr.1 hα.1 hΔ.le).1]
  have hfd := hasFDerivAt_twoCollisionMap_snd_zero ha.ne' hb.ne'
    (by linarith : xm ≠ α) (hden_m ▸ pow_ne_zero 2 hp0.ne')
  set c_o := ε / (max 1 K * max 1 (1 / K)); have hc_o_pos : 0 < c_o := by positivity
  have hadm_nhds : ∀ᶠ q : ℝ × ℝ in nhds p_m, 0 < q.1 ∧ q ∈ admOpen r a b θ :=
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_admOpen ha.ne' hb.ne')).mem_nhds
      ⟨hm_pos, mem_admOpen_snd_zero hr.1 hα.1 ⟨hm_pos.le, lt_trans hmp_lt hp_lt_s⟩⟩
  obtain ⟨r_b, hr_b_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hadm_nhds.and (hfd.isLittleO.bound hc_o_pos))
  set δ₀ := min (xm / 2) (min (r_b / 2) (K * (r_b / 2))); have hδ₀ : 0 < δ₀ := by positivity
  set B₀ := {p : ℝ × ℝ | |p.1 - xm| ≤ δ₀ ∧ 0 ≤ p.2 ∧ K * p.2 ≤ δ₀}
  have hB₀_ball : ∀ q ∈ B₀, q ∈ Metric.ball p_m r_b := fun q hq ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have h1 := hq.1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := hq.2.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by simpa [Real.dist_eq, p_m] using lt_of_le_of_lt h1 (half_lt_self hr_b_pos),
      by simpa [Real.dist_eq, p_m, abs_of_nonneg hq.2.1] using
        lt_of_le_of_lt (le_of_mul_le_mul_left h2 hK) (half_lt_self hr_b_pos)⟩
  have hL_wn : ∀ v : ℝ × ℝ, wn (L v) ≤ (μ + ε) * wn v := fun v ↦ by
    refine max_le ?_ ?_
    · change |eig1 * v.1 + β * v.2| ≤ (μ + ε) * wn v
      have habs := (abs_add_le _ _).trans
        (by rw [abs_mul, abs_mul, abs_of_pos heig1_pos] :
          |eig1 * v.1| + |β * v.2| ≤ eig1 * |v.1| + |β| * |v.2|)
      have ht1 := mul_le_mul (le_max_left eig1 eig2) (le_max_left |v.1| (K * |v.2|))
        (abs_nonneg _) hμ_pos.le
      have ht2 : |β| * |v.2| ≤ ε * wn v :=
        (mul_le_mul_of_nonneg_right (by linarith : |β| ≤ |β| + 1) (abs_nonneg _)).trans <|
          (show (|β| + 1) * |v.2| = ε * (K * |v.2|) by dsimp only [K]; field_simp [hε.ne']).le.trans
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le)
      linarith
    · change K * |0 * v.1 + eig2 * v.2| ≤ (μ + ε) * wn v
      rw [zero_mul, zero_add, abs_mul, abs_of_pos heig2_pos]
      have hle2 := (show K * (eig2 * |v.2|) = eig2 * (K * |v.2|) by ring).le.trans
        (mul_le_mul (le_max_right eig1 eig2) (le_max_right |v.1| (K * |v.2|))
          (by positivity) hμ_pos.le)
      linarith [mul_nonneg hε.le (le_trans (abs_nonneg v.1) (le_max_left |v.1| (K * |v.2|)))]
  have hstep : ∀ p ∈ B₀, 0 < p.1 ∧ 0 ≤ (oneCollisionMap r a b θ p).1 ∧
      0 ≤ (oneCollisionMap r a b θ p).2 ∧ 0 ≤ (F p).2 ∧
      IsTwoCollisionWellDefined r a b θ p ∧ wn (F p - p_m) ≤ ρ₀ * wn (p - p_m) := fun p hp ↦ by
    obtain ⟨⟨hp1_pos, hadm⟩, ho_bd⟩ := hball _ (hB₀_ball p hp)
    obtain ⟨hF1_2, _, hF_2, hw⟩ := adm_step_nonneg hr.1 ha hb hp1_pos.le hp.2.1 hadm
    set v := p - p_m; set e := F p - F p_m - L v
    have hwe : wn e ≤ ε * wn v := ((hwn_norm e).trans (mul_le_mul_of_nonneg_left
      (ho_bd.trans (mul_le_mul_of_nonneg_left (hnorm_wn v) hc_o_pos.le)) (by positivity))).trans_eq
      (by dsimp only [c_o]; field_simp [(by positivity : 0 < max 1 K).ne',
        (by positivity : 0 < max 1 (1 / K)).ne'])
    have hFp_eq : F p - p_m = L v + e := by dsimp only [e]; rw [hF_pm]; abel
    refine ⟨hp1_pos, hadm.2.2.1.le, hF1_2, hF_2, hw, ?_⟩
    rw [hFp_eq]; dsimp only [ρ₀]; linarith [hwn_add (L v) e, hL_wn v]
  have hmaps : Set.MapsTo F B₀ B₀ := fun p hp ↦ by
    obtain ⟨-, -, -, hF2, -, hcontr⟩ := hstep p hp
    have hw : wn (p - p_m) ≤ δ₀ := by simpa [wn, p_m, abs_of_nonneg hp.2.1] using max_le hp.1 hp.2.2
    have hρw : wn (F p - p_m) ≤ δ₀ := hcontr.trans (by nlinarith [hρ₀.1, hρ₀.2])
    exact ⟨(le_max_left _ _).trans hρw, hF2,
      (by simp [wn, p_m, abs_of_nonneg hF2] : K * (F p).2 ≤ wn (F p - p_m)).trans hρw⟩
  have hdom : B₀ ⊆ twoCollisionDomain r a b θ := subset_twoCollisionDomain_of_mapsTo
    (fun p hp ↦ ⟨(hstep p hp).1.le, hp.2.1, (hstep p hp).2.1, (hstep p hp).2.2.1,
      (hstep p hp).2.2.2.2.1⟩) hmaps
  set C := max 1 (1 / K) * max 1 K
  refine ⟨δ₀, hδ₀, min_le_left _ _, K, hK, C, by positivity, ρ₀, hρ₀, hdom, fun q hq k ↦ ?_⟩
  have hit : wn (F^[k] q - p_m) ≤ ρ₀ ^ k * wn (q - p_m) := Nat.rec (by simp) (fun k ih ↦ by
    rw [Function.iterate_succ_apply']; exact (hstep _ (hmaps.iterate k hq)).2.2.2.2.2.trans
      ((mul_le_mul_of_nonneg_left ih hρ₀.1.le).trans_eq (by rw [pow_succ']; ring))) k
  exact ((hnorm_wn _).trans (mul_le_mul_of_nonneg_left (hit.trans (mul_le_mul_of_nonneg_left
    (hwn_norm _) (pow_nonneg hρ₀.1.le _))) (by positivity))).trans_eq (by dsimp only [C]; ring)
/-- Quantitative local exponential stability of $(\varphi_1^-, 0)$ under `twoCollisionMap`
whenever $r^{1/3} + r^{2/3} < \alpha$. -/
theorem twoCollisionMap_local_stability_of_rpow_sum_lt {r a b θ : ℝ}
    (hr : r ∈ Set.Ioo 0 1) (ha : 0 < a) (hb : 0 < b) (hα : reducedAlpha r θ ∈ Set.Ioo 0 1)
    (hcub : r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < reducedAlpha r θ) :
    let α := reducedAlpha r θ; let xm := flatFixedMinus r α; let xp := flatFixedPlus r α
    0 < xm ∧ xm < xp ∧ twoCollisionMap r a b θ (xm, 0) = (xm, 0) ∧
      twoCollisionMap r a b θ (xp, 0) = (xp, 0) ∧ ∃ x_bar ∈ Set.Ioo xm xp,
        (∀ x : ℝ, stabilityCubic r α x = 0 ↔ x = x_bar) ∧
        ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ x ∈ Set.Ico 0 x_bar, 0 < ψ x) ∧
          ∀ p₀ : ℝ × ℝ, 0 ≤ p₀.1 → p₀.1 < x_bar → 0 ≤ p₀.2 → p₀.2 < ψ p₀.1 →
            p₀ ∈ twoCollisionDomain r a b θ ∧ (∃ M > 0, ∃ ρ ∈ Set.Ioo 0 1, ∀ n : ℕ,
              ‖(twoCollisionMap r a b θ)^[n] p₀ - (xm, 0)‖ ≤ M * ρ ^ n) ∧
            Filter.Tendsto (fun n ↦ (twoCollisionMap r a b θ)^[n] p₀)
              Filter.atTop (nhds (xm, 0)) := by
  intro α xm xp; set F := twoCollisionMap r a b θ; set f := flatSurfaceMap r α
  have hΔ : 4 * r < α ^ 2 := four_mul_lt_sq_of_rpow_sum_lt hr hcub
  have hm_pos : 0 < xm := flatFixedMinus_pos hr.1 hα.1
  have hmp_lt : xm < xp := flatFixedMinus_lt_flatFixedPlus hΔ
  have hp_lt_s : xp < α - r / α := flatFixedPlus_lt_asymptote hr.1 hα.1 hΔ.le
  have hsum : xm + xp = α := flatFixedMinus_add_flatFixedPlus r α
  have hf1 := oneCollisionMap_flatFixed (a := a) (b := b) hr.1 hα.1 hΔ.le
  have hf2 := oneCollisionMap_flatFixed (a := b) (b := a) hr.1 hα.1 hΔ.le
  have hfix_m : F (xm, 0) = (xm, 0) :=
    (twoCollisionMap_apply ..).trans ((congrArg _ hf1.1).trans hf2.1)
  have hfix_p : F (xp, 0) = (xp, 0) :=
    (twoCollisionMap_apply ..).trans ((congrArg _ hf1.2).trans hf2.2)
  obtain ⟨x_bar, hx_bar_Ioo, -, hx_bar_iff⟩ := existsUnique_stabilityCubic_root hr hα hcub
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, K, hK_pos, C, hC_pos, ρ₀, hρ₀, hB₀_dom, hB₀_exp⟩ :=
    exists_local_contraction_box hr ha hb hα hcub
  have hCont_F : ContinuousOn F (admOpen r a b θ) := fun q hq ↦
    (hasFDerivAt_twoCollisionMap ha.ne' hb.ne' hq.1 hq.2.1.ne' hq.2.2.2.1
      hq.2.2.2.2.ne').continuousAt.continuousWithinAt
  let U : ℕ → Set (ℝ × ℝ) := Nat.rec {q : ℝ × ℝ | |q.1 - xm| < δ₀ ∧ |q.2| < δ₀ / K}
    fun _ Un ↦ admOpen r a b θ ∩ F ⁻¹' Un
  have hOpen_U : ∀ n, IsOpen (U n) := fun n ↦ Nat.rec
    ((isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ ↦ |q.1 - xm|) continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ ↦ |q.2|) continuous_const))
    (fun _ ih ↦ hCont_F.isOpen_inter_preimage (isOpen_admOpen ha.ne' hb.ne') ih) n
  have hFlat_in_U : ∀ n : ℕ, ∀ x ∈ Set.Ico 0 xp, |f^[n] x - xm| < δ₀ → (x, 0) ∈ U n :=
    Nat.rec (fun _ _ hx_lt ↦ ⟨hx_lt, by simp [div_pos hδ₀_pos hK_pos]⟩) fun n ih x hx hfn ↦ by
      have hF_x : F (x, 0) = (f x, 0) := (twoCollisionMap_snd_zero_eq_flatSurfaceMap_of_mem_Ico
        a b θ hr.1 rfl hα.1 ⟨hx.1, lt_trans hx.2 hp_lt_s⟩).2
      exact ⟨mem_admOpen_snd_zero hr.1 hα.1 ⟨hx.1, lt_trans hx.2 hp_lt_s⟩, by
        rw [Set.mem_preimage, hF_x]; exact ih (f x)
          (flatSurfaceMap_mapsTo_Ico_flatFixedPlus hr.1 hα.1 hΔ.le hx)
          (by rwa [← Function.iterate_succ_apply])⟩
  have hU_orbit : ∀ n : ℕ, ∀ q ∈ U n, 0 ≤ q.1 → 0 ≤ q.2 →
      q ∈ twoCollisionDomain r a b θ ∧ ∃ M > 0, ∀ k : ℕ, ‖F^[k] q - (xm, 0)‖ ≤ M * ρ₀ ^ k :=
    Nat.rec (fun q hq _ hq2 ↦ by
      have hqB₀ : |q.1 - xm| ≤ δ₀ ∧ 0 ≤ q.2 ∧ K * q.2 ≤ δ₀ := ⟨hq.1.le, hq2,
        by linarith [(lt_div_iff₀ hK_pos).mp (lt_of_le_of_lt (le_abs_self q.2) hq.2)]⟩
      exact ⟨hB₀_dom hqB₀, C * ‖q - (xm, 0)‖ + 1, by positivity,
        fun k ↦ (hB₀_exp q hqB₀ k).trans (by nlinarith [pow_pos hρ₀.1 k])⟩) fun n ih ↦ by
      intro q ⟨hq_adm, hq_pre⟩ hq1 hq2
      obtain ⟨hF1_2, hFq1, hFq2, hw⟩ := adm_step_nonneg hr.1 ha hb hq1 hq2 hq_adm
      obtain ⟨hFq_dom, M₁, hM₁_pos, hM₁_bd⟩ := ih (F q) hq_pre hFq1 hFq2
      have hq_dom : q ∈ twoCollisionDomain r a b θ := (mem_twoCollisionDomain_iff ..).mpr fun
        | 0 => ⟨hq1, hq2, hq_adm.2.2.1.le, hF1_2, hw⟩
        | k + 1 => Function.iterate_succ_apply F k q ▸ (mem_twoCollisionDomain_iff ..).mp hFq_dom k
      set M := max (‖q - (xm, 0)‖ + 1) (M₁ / ρ₀)
      refine ⟨hq_dom, M, lt_of_lt_of_le (by positivity) (le_max_left _ _), Nat.rec
        (by simp only [Function.iterate_zero_apply, pow_zero, mul_one]
            exact le_trans (by linarith) (le_max_left _ _)) fun k _ ↦ by
        rw [Function.iterate_succ_apply]; exact (hM₁_bd k).trans
          ((show M₁ * ρ₀ ^ k = (M₁ / ρ₀) * ρ₀ ^ (k + 1) by
            rw [pow_succ']; field_simp [hρ₀.1.ne']).le.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ₀.1.le _)))⟩
  set V : Set (ℝ × ℝ) := ⋃ n, U n; have hClosed_Vc := (isOpen_iUnion hOpen_U).isClosed_compl
  have hVc_ne : Vᶜ.Nonempty := ⟨(α, 0), by
    simp only [V, Set.mem_compl_iff, Set.mem_iUnion, not_exists]; rintro (_ | n) h
    · linarith [show xp < δ₀ by
        simpa [show α - xm = xp by linarith, abs_of_pos (lt_trans hm_pos hmp_lt)] using h.1]
    · have := h.1.2.1; rw [oneCollisionDenom_snd_zero, sub_self] at this; linarith⟩
  let ψ : ℝ → ℝ := fun x ↦ Metric.infDist (x, 0) Vᶜ
  have hψ_cont : Continuous ψ := (Metric.continuous_infDist_pt Vᶜ).comp (by fun_prop)
  have hsuper := (flatSurfaceMap_dynamics_supercritical hr.1 hα.1 (sub_pos.mpr hΔ)).2.2.2.2
  have hψ_pos : ∀ x ∈ Set.Ico 0 x_bar, 0 < ψ x := fun x hx ↦ by
    have hx_Ico : x ∈ Set.Ico 0 xp := ⟨hx.1, lt_trans hx.2 hx_bar_Ioo.2⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsuper x hx_Ico).2.2 δ₀ hδ₀_pos
    exact (hClosed_Vc.notMem_iff_infDist_pos hVc_ne).mp <| Set.notMem_compl_iff.mpr <|
      Set.mem_iUnion.mpr ⟨N, hFlat_in_U N x hx_Ico (by simpa [Real.dist_eq] using hN N le_rfl)⟩
  refine ⟨hm_pos, hmp_lt, hfix_m, hfix_p, x_bar, hx_bar_Ioo, fun x ↦ (hx_bar_iff x).2,
    ψ, hψ_cont, hψ_pos, fun p₀ hp1 hp1_bar hp2 hp2_ψ ↦ ?_⟩
  have hp₀_V : p₀ ∈ V := by
    by_contra hp₀_not
    have hle := Metric.infDist_le_dist_of_mem (x := (p₀.1, 0)) (Set.mem_compl hp₀_not)
    rw [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hp2,
      max_eq_right hp2] at hle; linarith [show ψ p₀.1 ≤ p₀.2 from hle]
  obtain ⟨N, hp₀_UN⟩ := Set.mem_iUnion.mp hp₀_V
  obtain ⟨hdom_p₀, M, hM_pos, hexp_p₀⟩ := hU_orbit N p₀ hp₀_UN hp1 hp2
  exact ⟨hdom_p₀, ⟨M, hM_pos, ρ₀, hρ₀, hexp_p₀⟩, tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hexp_p₀
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.1.le hρ₀.2).const_mul M)⟩
/-- Local exponential stability of $(\varphi_1^-, 0)$ for small $r > 0$ at any angle
$\theta \in (\pi / 2, \pi]$. -/
theorem twoCollisionMap_local_stability {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : θ ∈ Set.Ioc (Real.pi / 2) Real.pi) :
    ∃ r₀ ∈ Set.Ioo 0 1, ∀ r ∈ Set.Ioo 0 r₀,
      let α := reducedAlpha r θ; let xm := flatFixedMinus r α; let xp := flatFixedPlus r α
      0 < xm ∧ xm < xp ∧ twoCollisionMap r a b θ (xm, 0) = (xm, 0) ∧
        twoCollisionMap r a b θ (xp, 0) = (xp, 0) ∧
        ∃ x_bar > 0, ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ x ∈ Set.Ico 0 x_bar, 0 < ψ x) ∧
          ∀ p₀ : ℝ × ℝ, 0 ≤ p₀.1 → p₀.1 < x_bar → 0 ≤ p₀.2 → p₀.2 < ψ p₀.1 →
            p₀ ∈ twoCollisionDomain r a b θ ∧ (∃ M > 0, ∃ ρ ∈ Set.Ioo 0 1, ∀ n : ℕ,
              ‖(twoCollisionMap r a b θ)^[n] p₀ - (xm, 0)‖ ≤ M * ρ ^ n) ∧
            Filter.Tendsto (fun n ↦ (twoCollisionMap r a b θ)^[n] p₀)
              Filter.atTop (nhds (xm, 0)) := by
  obtain ⟨hr₀, hsub⟩ := rpow_sum_lt_reducedAlpha_of_lt_cube hθ
  refine ⟨((-Real.cos θ) / 4) ^ 3, hr₀, fun r hr ↦ ?_⟩; obtain ⟨hr_Ioo, hα_Ioo, hcub⟩ := hsub r hr
  obtain ⟨h1, h2, h3, h4, x_bar, hx_Ioo, -, ψ, hψ_c, hψ_p, horb⟩ :=
    twoCollisionMap_local_stability_of_rpow_sum_lt hr_Ioo ha hb hα_Ioo hcub
  exact ⟨h1, h2, h3, h4, x_bar, lt_trans h1 hx_Ioo.1, ψ, hψ_c, hψ_p, horb⟩
/-- Nonlinear Lyapunov stability of $p$ in $(\mathbb{R}_+)^2$ under iterates of $G$. -/
def IsLyapunovStableNonneg (G : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 → ‖q - p‖ < δ →
    ∀ n : ℕ, 0 ≤ (G^[n] q).1 ∧ 0 ≤ (G^[n] q).2 ∧ ‖G^[n] q - p‖ < ε
theorem isLyapunovStableNonneg_def (G : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    IsLyapunovStableNonneg G p = (∀ ε > 0, ∃ δ > 0, ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 → ‖q - p‖ < δ →
      ∀ n : ℕ, 0 ≤ (G^[n] q).1 ∧ 0 ≤ (G^[n] q).2 ∧ ‖G^[n] q - p‖ < ε) := by rfl
@[simp, grind =] theorem isLyapunovStableNonneg_iff (G : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    IsLyapunovStableNonneg G p ↔ ∀ ε > 0, ∃ δ > 0, ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 → ‖q - p‖ < δ →
      ∀ n : ℕ, 0 ≤ (G^[n] q).1 ∧ 0 ≤ (G^[n] q).2 ∧ ‖G^[n] q - p‖ < ε := by rfl
private theorem symm_instability_step {r b θ xm xp y₀ x y : ℝ} (hb : 0 < b)
    (hα_pos : 0 < reducedAlpha r θ) (hm_pos : 0 < xm) (hsum : xm + xp = reducedAlpha r θ)
    (hmul : xm * xp = r) (hxp2_le : xp ^ 2 ≤ xm) (hy₀_pos : 0 < y₀) (hx_ge : xm ≤ x)
    (hx_lt : x - xm < xp / 4) (hy_ge : y₀ ≤ y) (h2by_lt : 2 * b * y < 1 / 2)
    (hy_bd : y < xp / (8 * b * (reducedAlpha r θ + 1))) :
    let w₀ := 1 - Real.sqrt (1 - 2 * b * y₀); xm ≤ (oneCollisionMap r b b θ (x, y)).1 ∧
      (1 / (1 - w₀ / 2)) * y ≤ (oneCollisionMap r b b θ (x, y)).2 := by
  intro w₀; set α := reducedAlpha r θ; set sn := Real.sqrt (1 - 2 * b * y); set wn := 1 - sn
  have h2by₀_le : 2 * b * y₀ ≤ 2 * b * y := mul_le_mul_of_nonneg_left hy_ge (by positivity)
  have hsn0 : 0 < sn := Real.sqrt_pos.mpr (by linarith); have hwn1 : wn < 1 := sub_lt_self 1 hsn0
  have hsn_sq : sn ^ 2 = 1 - 2 * b * y := Real.sq_sqrt (by linarith)
  have hwn_ge_w0 : w₀ ≤ wn := by
    dsimp only [w₀, wn]; linarith [Real.sqrt_le_sqrt (by linarith : 1 - 2 * b * y ≤ 1 - 2 * b * y₀)]
  have hw₀_pos : 0 < w₀ :=
    sub_pos.mpr ((Real.sqrt_lt_sqrt (by linarith) (by nlinarith)).trans_eq Real.sqrt_one)
  have hwn_pos := lt_of_lt_of_le hw₀_pos hwn_ge_w0; have hwn_le : wn ≤ 2 * b * y := by nlinarith
  have hwn_id : wn * (2 - wn) = 2 * b * y := by dsimp only [wn]; linear_combination -hsn_sq
  have hα1_wn : (α + 1) * wn < xp / 4 := by
    have h1 := mul_lt_mul_of_pos_left hy_bd (show 0 < 2 * b * (α + 1) by positivity)
    have h2 : 2 * b * (α + 1) * (xp / (8 * b * (α + 1))) = xp / 4 := by
      field_simp [hb.ne', (by linarith : α + 1 ≠ 0)]; ring
    nlinarith
  set Dn := oneCollisionDenom r b b θ (x, y)
  have hDn_eq : Dn = (α - x) - (α + 1) * wn := by
    dsimp only [Dn, wn, sn]; rw [oneCollisionDenom_eq, div_self hb.ne', div_one]; ring
  have hDn_pos : 0 < Dn := by rw [hDn_eq]; linarith
  have hDn_lt_xp : Dn < xp := by rw [hDn_eq]; nlinarith
  refine ⟨?_, ?_⟩
  · rw [oneCollisionMap_fst, le_div_iff₀ hDn_pos]; dsimp only
    have hid : xm * (α - xm) * sn - xm * (α - x - (α + 1) * wn) =
        xm * (x - xm) + xm * (xm + 1) * wn := by dsimp only [wn]; ring
    have hpos_rhs : 0 ≤ xm * (x - xm) + xm * (xm + 1) * wn := by positivity [sub_nonneg.mpr hx_ge]
    rw [hDn_eq, ← hmul, ← show α - xm = xp by linarith]
    change xm * (α - x - (α + 1) * wn) ≤ xm * (α - xm) * sn; linarith
  · rw [oneCollisionMap_snd, div_self hb.ne']; dsimp only
    change 1 / (1 - w₀ / 2) * y ≤ wn / b * (x + 1 / (2 * 1) * wn) / Dn ^ 2
    have hwn_b : wn / b = y / (1 - wn / 2) := by
      rw [div_eq_div_iff hb.ne' (by linarith)]; dsimp [wn]; linear_combination -(1 / 2) * hsn_sq
    have hqg_le : (1 / (1 - w₀ / 2)) * y ≤ wn / b := by
      rw [hwn_b, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    have hnum_ge := mul_le_mul hqg_le (by linarith : xm ≤ x + 1 / (2 * 1) * wn) hm_pos.le
      (by positivity)
    rw [le_div_iff₀ (sq_pos_of_pos hDn_pos)]
    nlinarith [lt_of_lt_of_le (by nlinarith : Dn ^ 2 < xp ^ 2) hxp2_le,
      mul_pos (one_div_pos.mpr (by linarith : 0 < 1 - w₀ / 2)) (by linarith : 0 < y)]
/-- Exact Lyapunov stability equivalence for $(\varphi_1^-, 0)$ under the symmetric
`oneCollisionMap`: stable in $(\mathbb{R}_+)^2$ iff $r^{1/3} + r^{2/3} < \alpha$. -/
theorem oneCollisionMap_symm_lyapunovStable_iff {r b θ : ℝ} (hr : r ∈ Set.Ioo 0 1) (hb : 0 < b)
    (hα : reducedAlpha r θ ∈ Set.Ioo 0 1) (hΔ : 4 * r < reducedAlpha r θ ^ 2) :
    IsLyapunovStableNonneg (oneCollisionMap r b b θ) (flatFixedMinus r (reducedAlpha r θ), 0) ↔
      r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < reducedAlpha r θ := by
  set α := reducedAlpha r θ; set xm := flatFixedMinus r α; set xp := flatFixedPlus r α
  set G := oneCollisionMap r b b θ; set p_m : ℝ × ℝ := (xm, 0)
  have hm_pos : 0 < xm := flatFixedMinus_pos hr.1 hα.1
  have hmp_lt : xm < xp := flatFixedMinus_lt_flatFixedPlus hΔ; have hp0 := lt_trans hm_pos hmp_lt
  have hsum : xm + xp = α := flatFixedMinus_add_flatFixedPlus r α
  have hmul : xm * xp = r := flatFixedMinus_mul_flatFixedPlus hΔ.le
  constructor
  · intro hstab; by_contra hnot
    have hcub_ge := not_lt.mp ((stabilityCubic_flatFixedMinus_lt_zero_iff hr hα hΔ.le).not.mpr hnot)
    have hcub' : 0 ≤ xp * (xm ^ 2 - xp ^ 4) := stabilityCubic_flatFixedMinus hΔ.le ▸ hcub_ge
    have hxp2_le_xm : xp ^ 2 ≤ xm := by
      by_contra! hlt; linarith [nonneg_of_mul_nonneg_right hcub' hp0,
        pow_lt_pow_left₀ hlt hm_pos.le (by decide : 2 ≠ 0), show (xp ^ 2) ^ 2 = xp ^ 4 by ring]
    set ε_i := min (xp / 4) (min (1 / (4 * b)) (xp / (8 * b * (α + 1))))
    have hα1 : 0 < α + 1 := by linarith [hα.1]
    have hε_i : 0 < ε_i := by positivity
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := (isLyapunovStableNonneg_iff G p_m).mp hstab ε_i hε_i
    set y₀ := min (δ / 2) (ε_i / 2); set p₀ : ℝ × ℝ := (xm, y₀); have hy₀ : 0 < y₀ := by positivity
    have hp₀_norm : ‖p₀ - p_m‖ < δ := by
      rw [Prod.norm_def]; simp only [p₀, p_m, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
        sub_zero, Real.norm_eq_abs, abs_of_pos hy₀, max_eq_right hy₀.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have horb := hδ_ball p₀ hm_pos.le hy₀.le hp₀_norm
    have h4b_lt : ∀ z < ε_i, 2 * b * z < 1 / 2 := fun z hz ↦ by
      linarith [(lt_div_iff₀ (by positivity : 0 < 4 * b)).mp
        (lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_left _ _)))]
    have hy₀_lt_4b := h4b_lt y₀ (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_i))
    set w₀ := 1 - Real.sqrt (1 - 2 * b * y₀); set q_g := 1 / (1 - w₀ / 2)
    have hw₀_pos : 0 < w₀ :=
      sub_pos.mpr ((Real.sqrt_lt_sqrt (by linarith) (by nlinarith)).trans_eq Real.sqrt_one)
    have hw₀_lt_one : w₀ < 1 := by
      dsimp only [w₀]; linarith [Real.sqrt_pos.mpr (show 0 < 1 - 2 * b * y₀ by linarith)]
    have hq_g_gt : 1 < q_g := by dsimp only [q_g]; rw [one_lt_div (by linarith)]; linarith
    have hind : ∀ n : ℕ, xm ≤ (G^[n] p₀).1 ∧ q_g ^ n * y₀ ≤ (G^[n] p₀).2 :=
      Nat.rec (by simp [p₀]) fun n ih ↦ by
        obtain ⟨_, hyn_0, hnorm_n⟩ := horb n; rw [Prod.norm_def, max_lt_iff] at hnorm_n
        have hxn_lt := lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hnorm_n.1 (min_le_left _ _))
        have hyn_ε : (G^[n] p₀).2 < ε_i := by
          simpa [p_m, Real.norm_eq_abs, abs_of_nonneg hyn_0] using hnorm_n.2
        have hyn_ge_y0 := (le_mul_of_one_le_left hy₀.le (one_le_pow₀ hq_g_gt.le)).trans ih.2
        obtain ⟨hstep_x, hstep_y⟩ := symm_instability_step hb hα.1 hm_pos hsum hmul hxp2_le_xm
          hy₀ ih.1 hxn_lt hyn_ge_y0 (h4b_lt _ hyn_ε)
          (lt_of_lt_of_le hyn_ε ((min_le_right _ _).trans (min_le_right _ _)))
        rw [Prod.mk.eta] at hstep_x hstep_y; rw [Function.iterate_succ_apply']
        exact ⟨hstep_x, by rw [pow_succ', mul_assoc]; exact
          (mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans hstep_y⟩
    obtain ⟨N, hN⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hq_g_gt).atTop_mul_const hy₀)
      |>.eventually (Filter.eventually_gt_atTop ε_i)).exists
    have h := (horb N).2.2; rw [Prod.norm_def, max_lt_iff] at h
    linarith [(hind N).2,
      (by simpa [p_m, Real.norm_eq_abs, abs_of_nonneg (horb N).2.1] using h.2 : (G^[N] p₀).2 < ε_i)]
  · intro hcub; rw [isLyapunovStableNonneg_iff]; intro ε hε
    obtain ⟨δ₀, hδ₀_pos, -, K, hK_pos, C, hC_pos, ρ₀, hρ₀, hB₀_dom, hB₀_exp⟩ :=
      exists_local_contraction_box hr hb hb hα hcub
    have hG_pm : oneCollisionMap r b b θ p_m = p_m := (oneCollisionMap_flatFixed hr.1 hα.1 hΔ.le).1
    obtain ⟨η₁, hη₁_pos, hη₁_ball⟩ := Metric.continuousAt_iff.mp
      (hasFDerivAt_oneCollisionMap hb.ne' hb.ne' (p := p_m) (by norm_num [p_m])
        (by dsimp [p_m]; rw [oneCollisionDenom_snd_zero]; linarith)).continuousAt ε hε
    set δ := min (δ₀ / max 1 K) (min ε η₁ / C); set F := twoCollisionMap r b b θ
    have hδ1 : δ ≤ δ₀ / max 1 K := min_le_left _ _; have hδ2 : δ ≤ min ε η₁ / C := min_le_right _ _
    refine ⟨δ, by positivity, fun q hq1 hq2 hq_norm ↦ ?_⟩
    have hq_B₀ : |q.1 - xm| ≤ δ₀ ∧ 0 ≤ q.2 ∧ K * q.2 ≤ δ₀ := by
      have hq_norm' := hq_norm; rw [Prod.norm_def, max_lt_iff] at hq_norm'
      have h1 : |q.1 - xm| < δ := by simpa [p_m, Real.norm_eq_abs] using hq_norm'.1
      have h2 : q.2 < δ := by simpa [p_m, Real.norm_eq_abs, abs_of_nonneg hq2] using hq_norm'.2
      exact ⟨((h1.trans_le hδ1).trans_le (div_le_self hδ₀_pos.le (le_max_left 1 K))).le, hq2,
        (mul_le_mul_of_nonneg_right (le_max_right 1 K) hq2).trans
          ((mul_le_mul_of_nonneg_left (h2.trans_le hδ1).le (by positivity)).trans_eq
            (mul_div_cancel₀ _ (by positivity)))⟩
    have hq_dom := hB₀_dom hq_B₀
    have hF_eq : ∀ m : ℕ, F^[m] q = G^[2 * m] q := Nat.rec rfl fun m ih ↦ by
      rw [Function.iterate_succ_apply', ih, show 2 * (m + 1) = 2 + 2 * m by omega,
        Function.iterate_add_apply]; exact twoCollisionMap_symm_eq_iterate r b θ _
    have hFm_norm : ∀ m : ℕ, ‖F^[m] q - p_m‖ < min ε η₁ := fun m ↦ by
      have hbd : ‖F^[m] q - p_m‖ ≤ C * ‖q - p_m‖ := (hB₀_exp q hq_B₀ m).trans <| by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ₀.1.le hρ₀.2.le)) hC_pos.le
      exact lt_of_le_of_lt hbd ((lt_div_iff₀' hC_pos).mp (lt_of_lt_of_le hq_norm hδ2))
    intro n; rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;>
      have hdom_m := (mem_twoCollisionDomain_iff r b b θ q).mp hq_dom m
    · rw [← hF_eq m]; exact ⟨hdom_m.1, hdom_m.2.1, lt_of_lt_of_le (hFm_norm m) (min_le_left _ _)⟩
    · rw [show G^[2 * m + 1] q = G (F^[m] q) by rw [Function.iterate_succ_apply', ← hF_eq m]]
      have hG := hη₁_ball (by rw [dist_eq_norm]; exact (hFm_norm m).trans_le (min_le_right _ _))
      rw [hG_pm, dist_eq_norm] at hG; exact ⟨hdom_m.2.2.1, hdom_m.2.2.2.1, hG⟩
end Papers.arxiv_2403_16905
