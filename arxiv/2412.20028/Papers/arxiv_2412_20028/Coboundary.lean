module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Hou, Zhanpeng Cui, "Quasi-triangular,
   triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation",
   arXiv:2412.20028, https://arxiv.org/abs/2412.20028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_20028/README.md.
-/

public import Papers.arxiv_2412_20028.Bialgebra
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Coboundary, Quasi-Triangular, and Triangular Anti-Leibniz Bialgebras and the Drinfeld Double

This module formalizes Subsection 3.1 of Bo Hou and Zhanpeng Cui, *Quasi-triangular, triangular,
factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation* (`arXiv:2412.20028`),
under standard Lean axioms: coboundary comultiplications $\Delta_r$, the anti-Leibniz
Yang-Baxter bracket $[\![r, r]\!]$, exact algebraic characterizations of coboundary anti-Leibniz
coalgebras and bialgebras, invariant tensors, quasi-triangular and triangular anti-Leibniz
bialgebras, transpose symmetry via $\tau_{13}$, and the quasi-triangular Drinfeld double
$A \bowtie A^*$ of a finite-dimensional anti-Leibniz bialgebra.

## Main declarations

- `coboundaryComul`, `alybeBil`, `alybeBracket`, `IsALYBESolution`, `IsInvariantTensor`,
  `IsSymmetricTensor`, `IsSkewSymmetricTensor`, `IsQuasiTriangular`, `IsTriangular`.
- `coalgCoboundaryExpr`, `coalgPrintedExpr`, `coalg_lhs_coboundaryComul_eq`,
  `isAntiLeibnizCoalgebra_coboundaryComul_iff`, `prop_3_1_printed_eq_counterexample`.
- `bialgCoboundaryExpr₁`, `bialgCoboundaryExpr₂`, `bialgExpr₁_coboundaryComul_eq`,
  `bialgExpr₂_coboundaryComul_eq`, `bialgExpr₁_coboundaryComul_eq_zero_iff`,
  `bialgExpr₂_coboundaryComul_eq_zero_iff`, `isAntiLeibnizBialgebra_coboundaryComul_iff`,
  `IsQuasiTriangular.isAntiLeibnizBialgebra`, `IsTriangular.isQuasiTriangular`,
  `IsTriangular.isAntiLeibnizBialgebra`, `lambda21R`, `isTriangular_lambda21R`,
  `coboundaryComul_lambda21R`.
- `tau13`, `alybeBracket_comm`, `isALYBESolution_comm_iff`, `isQuasiTriangular_comm_iff`,
  `isTriangular_comm_iff`.
- `DrinfeldDouble`, `drinfeldInl`, `drinfeldInr`, `drinfeldR`, `drinfeldR_eq_sum_basis`,
  `isALYBESolution_drinfeldR`, `isInvariantTensor_drinfeldR_sub_comm`,
  `isQuasiTriangular_drinfeldR`, `isAntiLeibnizBialgebra_drinfeldDouble`,
  `coboundaryComul_drinfeldR_inl`, `coboundaryComul_drinfeldR_inr`, `drinfeldInlBialgHom`,
  `drinfeldInrBialgHom`, `lambda21_drinfeldDouble_example`.

## Source correspondence

- `\label{subsec:tria}`, `\label{pro:coalg}` (`antLeib.tex`, lines 800–1010):
  `coboundaryComul`, `alybeBil`, `alybeBracket`, `coalgCoboundaryExpr`, `coalgPrintedExpr`,
  `coalg_lhs_coboundaryComul_eq`, `isAntiLeibnizCoalgebra_coboundaryComul_iff`,
  `prop_3_1_printed_eq_counterexample`.
- `\label{pro:bialg}`, `\label{ex:YBE}`
  (`antLeib.tex`, lines 1014–1154): `bialgCoboundaryExpr₁`, `bialgCoboundaryExpr₂`,
  `bialgExpr₁_coboundaryComul_eq_zero_iff`, `bialgExpr₂_coboundaryComul_eq_zero_iff`,
  `IsALYBESolution`, `IsInvariantTensor`, `isAntiLeibnizBialgebra_coboundaryComul_iff`,
  `IsQuasiTriangular`, `IsTriangular`, `isTriangular_lambda21R`, `coboundaryComul_lambda21R`.
- `\label{pro:dualYBE}`, `\label{cor:extbia}` (`antLeib.tex`, lines 1156–1176): `tau13`,
  `alybeBracket_comm`, `isALYBESolution_comm_iff`, `isQuasiTriangular_comm_iff`,
  `isTriangular_comm_iff`.
- `\label{thm:double-coba}`, `\label{ex:double}` (`antLeib.tex`, lines 1180–1273):
  `DrinfeldDouble`, `drinfeldR`, `drinfeldR_eq_sum_basis`, `isQuasiTriangular_drinfeldR`,
  `isAntiLeibnizBialgebra_drinfeldDouble`, `drinfeldInlBialgHom`, `drinfeldInrBialgHom`,
  `lambda21_drinfeldDouble_example`.

## Formalization Notes

- In `\label{pro:coalg}` (`arXiv:2412.20028`, `antLeib.tex`, lines 817–827 and 1000–1007), Eq.
  `\eqref{coalg}` omits `$= 0$` at the end of the display and transcribes the `+ (\mathrm{id}
  \otimes \mathrm{id} \otimes \mathbf{r}_A(a))` term from line 948 with a flipped sign as
  `-\big(\mathrm{id} \otimes \mathrm{id} \otimes \mathbf{r}_A(a) - \mathrm{id} \otimes
  (\mathbf{l}_A - \mathbf{r}_A)(a) \otimes \mathrm{id}\big)` instead of
  `+\big(\mathrm{id} \otimes \mathrm{id} \otimes \mathbf{r}_A(a) + \mathrm{id} \otimes
  (\mathbf{l}_A - \mathbf{r}_A)(a) \otimes \mathrm{id}\big)`. The sharp repaired identity is
  proved in `coalg_lhs_coboundaryComul_eq` and `isAntiLeibnizCoalgebra_coboundaryComul_iff`, and
  `prop_3_1_printed_eq_counterexample` exhibits a tensor $r$ on the $3$-dimensional
  non-commutative anti-Leibniz algebra over $\mathbb{Q}$ for which $(A, \Delta_r)$ is an
  anti-Leibniz coalgebra while the printed expression `coalgPrintedExpr r e₁` is nonzero.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2412_20028

/-! ### Coboundary comultiplication and the anti-Leibniz Yang-Baxter bracket -/

section CoboundaryDefs
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Coboundary comultiplication $\Delta_r : A \to_R A \otimes_R A$ defined by
$\Delta_r(a) = ((\mathbf{r}_A - \mathbf{l}_A)(a) \otimes \mathrm{id} +
\mathrm{id} \otimes \mathbf{r}_A(a))(r)$. -/
def coboundaryComul (r : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A where
  toFun a := ((rightMul R A a - leftMul R A a).rTensor A + (rightMul R A a).lTensor A) r
  map_add' a₁ a₂ :=
    TensorProduct.inductionOn r
      (fun x y ↦ by
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.rTensor_tmul,
          LinearMap.lTensor_tmul, rightMul_apply, leftMul_apply, mul_add, add_mul,
          TensorProduct.tmul_add, TensorProduct.sub_tmul, TensorProduct.add_tmul]
        abel)
      fun s t hs ht ↦ by simp only [map_add] at hs ht ⊢; rw [hs, ht]; abel
  map_smul' c a :=
    TensorProduct.inductionOn r
      (fun x y ↦ by
        simp only [RingHom.id_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, rightMul_apply, leftMul_apply,
          mul_smul_comm, smul_mul_assoc, TensorProduct.tmul_smul, TensorProduct.sub_tmul,
          smul_add, TensorProduct.smul_tmul', smul_sub])
      fun s t hs ht ↦ by simp only [map_add, smul_add] at hs ht ⊢; rw [hs, ht]

/-- Operator form of `coboundaryComul`. -/
theorem coboundaryComul_apply (r : A ⊗[R] A) (a : A) :
    coboundaryComul r a =
      ((rightMul R A a - leftMul R A a).rTensor A + (rightMul R A a).lTensor A) r := rfl

/-- Evaluation of `coboundaryComul` on a pure tensor $x \otimes y$. -/
@[simp, grind =] theorem coboundaryComul_tmul (x y a : A) :
    coboundaryComul (x ⊗ₜ[R] y) a = (x * a - a * x) ⊗ₜ[R] y + x ⊗ₜ[R] (y * a) := by
  simp [coboundaryComul_apply, TensorProduct.sub_tmul]

@[simp] theorem coboundaryComul_zero_tensor : coboundaryComul (0 : A ⊗[R] A) = 0 :=
  LinearMap.ext fun _ ↦ by simp [coboundaryComul_apply]

theorem coboundaryComul_add (r₁ r₂ : A ⊗[R] A) :
    coboundaryComul (r₁ + r₂) = coboundaryComul r₁ + coboundaryComul r₂ :=
  LinearMap.ext fun _ ↦ by simp only [coboundaryComul_apply, map_add, LinearMap.add_apply]

theorem coboundaryComul_sub (r₁ r₂ : A ⊗[R] A) :
    coboundaryComul (r₁ - r₂) = coboundaryComul r₁ - coboundaryComul r₂ :=
  LinearMap.ext fun _ ↦ by simp only [coboundaryComul_apply, map_sub, LinearMap.sub_apply]

theorem coboundaryComul_neg (r : A ⊗[R] A) : coboundaryComul (-r) = -coboundaryComul r :=
  LinearMap.ext fun _ ↦ by simp only [coboundaryComul_apply, map_neg, LinearMap.neg_apply]

theorem coboundaryComul_smul (c : R) (r : A ⊗[R] A) :
    coboundaryComul (c • r) = c • coboundaryComul r :=
  LinearMap.ext fun _ ↦ by simp [coboundaryComul_apply]

private theorem coboundaryComul_sum_tmul {ι : Type*} (s : Finset ι)
    (u v : ι → A) (d : A) :
    coboundaryComul (∑ i ∈ s, u i ⊗ₜ[R] v i) d =
      ∑ i ∈ s, ((u i * d - d * u i) ⊗ₜ[R] v i + u i ⊗ₜ[R] (v i * d)) := by
  classical
  refine Finset.induction_on s (by simp) fun i t hi ih ↦ ?_
  rw [Finset.sum_insert hi, coboundaryComul_add, LinearMap.add_apply, coboundaryComul_tmul, ih,
    Finset.sum_insert hi]

/-- Inner $R$-bilinear map sending $(u, v)$ to the four pure-tensor terms of $[\![r, r]\!]$. -/
def alybeInner (x y : A) : A →ₗ[R] A →ₗ[R] (A ⊗[R] A) ⊗[R] A :=
  LinearMap.mk₂ R
    (fun u v ↦ ((x * u) ⊗ₜ[R] y) ⊗ₜ[R] v + (x ⊗ₜ[R] (y * u)) ⊗ₜ[R] v -
      (u ⊗ₜ[R] (x * v)) ⊗ₜ[R] y - (u ⊗ₜ[R] x) ⊗ₜ[R] (y * v))
    (fun u₁ u₂ v ↦ by
      simp only [mul_add, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel)
    (fun c u v ↦ by
      simp only [mul_smul_comm, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add,
        smul_sub])
    (fun u v₁ v₂ ↦ by
      simp only [mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul]; abel)
    (fun c u v ↦ by
      simp only [mul_smul_comm, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add,
        smul_sub])

/-- Outer $R$-bilinear map currying `alybeInner` on the first two tensor slots. -/
def alybeOuter : A →ₗ[R] A →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) ⊗[R] A :=
  LinearMap.mk₂ R (fun x y ↦ TensorProduct.lift (alybeInner x y))
    (fun x₁ x₂ y ↦ TensorProduct.ext' fun u v ↦ by
      simp only [TensorProduct.lift.tmul, LinearMap.add_apply, alybeInner, LinearMap.mk₂_apply,
        add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel)
    (fun c x y ↦ TensorProduct.ext' fun u v ↦ by
      simp only [TensorProduct.lift.tmul, LinearMap.smul_apply, alybeInner, LinearMap.mk₂_apply,
        smul_mul_assoc, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add, smul_sub])
    (fun x y₁ y₂ ↦ TensorProduct.ext' fun u v ↦ by
      simp only [TensorProduct.lift.tmul, LinearMap.add_apply, alybeInner, LinearMap.mk₂_apply,
        add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel)
    (fun c x y ↦ TensorProduct.ext' fun u v ↦ by
      simp only [TensorProduct.lift.tmul, LinearMap.smul_apply, alybeInner, LinearMap.mk₂_apply,
        smul_mul_assoc, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add, smul_sub])

/-- Polarized $R$-bilinear form associated to the anti-Leibniz Yang-Baxter bracket, sending
$(x \otimes y)$ and $(u \otimes v)$ to
$(xu \otimes y \otimes v) + (x \otimes yu \otimes v) - (u \otimes xv \otimes y) -
(u \otimes x \otimes yv)$. -/
def alybeBil : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) ⊗[R] A :=
  TensorProduct.lift alybeOuter

/-- Evaluation of `alybeBil` on pure tensors. -/
@[simp, grind =] theorem alybeBil_tmul (x y u v : A) :
    alybeBil (x ⊗ₜ[R] y) (u ⊗ₜ[R] v) =
      ((x * u) ⊗ₜ[R] y) ⊗ₜ[R] v + (x ⊗ₜ[R] (y * u)) ⊗ₜ[R] v -
        (u ⊗ₜ[R] (x * v)) ⊗ₜ[R] y - (u ⊗ₜ[R] x) ⊗ₜ[R] (y * v) := by
  simp [alybeBil, alybeOuter, alybeInner]

end CoboundaryDefs

section AlybeBracketDefs
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Anti-Leibniz Yang-Baxter bracket
$[\![r, r]\!] = r_{12}r_{13} + r_{12}r_{23} - r_{23}r_{12} - r_{23}r_{13} \in
(A \otimes_R A) \otimes_R A$. -/
def alybeBracket [IsScalarTower R A A] [SMulCommClass R A A] (r : A ⊗[R] A) :
    (A ⊗[R] A) ⊗[R] A := alybeBil r r

variable [IsScalarTower R A A] [SMulCommClass R A A]

/-- Unfolding of `alybeBracket` in terms of `alybeBil`. -/
theorem alybeBracket_def (r : A ⊗[R] A) : alybeBracket r = alybeBil r r := rfl

@[simp] theorem alybeBracket_zero : alybeBracket (0 : A ⊗[R] A) = 0 := by
  simp [alybeBracket]

@[simp] theorem alybeBracket_neg (r : A ⊗[R] A) : alybeBracket (-r) = alybeBracket r := by
  simp [alybeBracket]

/-- Evaluation of `alybeBracket` on a pure tensor. -/
@[simp, grind =] theorem alybeBracket_tmul (x y : A) :
    alybeBracket (x ⊗ₜ[R] y) =
      ((x * x) ⊗ₜ[R] y) ⊗ₜ[R] y + (x ⊗ₜ[R] (y * x)) ⊗ₜ[R] y -
        (x ⊗ₜ[R] (x * y)) ⊗ₜ[R] y - (x ⊗ₜ[R] x) ⊗ₜ[R] (y * y) := by
  simp [alybeBracket]

end AlybeBracketDefs

/-! ### Coboundary coalgebra identity and counterexample to the printed sign -/

section CoboundaryCoalgebra
variable {R A : Type*} [CommRing R] [AntiLeibnizRing A] [AntiLeibnizAlgebra R A]

private theorem mul_assoc_anti (u v w : A) : (u * v) * w = -(u * (v * w)) - v * (u * w) := by
  have h := anti_leibniz u v w
  exact eq_sub_iff_add_eq.mpr (eq_neg_iff_add_eq_zero.mpr
    (by simpa only [add_assoc, add_left_comm, add_comm] using h))

/-- First-slot action $(\mathbf{l}_A(x) - \mathbf{r}_A(x)) \otimes \mathrm{id}$ on
$A \otimes_R A$. -/
def actFirstSlot (t : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A where
  toFun x := (leftMul R A x - rightMul R A x).rTensor A t
  map_add' x₁ x₂ := by
    have hlin : leftMul R A (x₁ + x₂) - rightMul R A (x₁ + x₂) =
        (leftMul R A x₁ - rightMul R A x₁) + (leftMul R A x₂ - rightMul R A x₂) := by
      ext y; simp [leftMul_apply, rightMul_apply]; abel
    rw [hlin, LinearMap.rTensor_add, LinearMap.add_apply]
  map_smul' c x := by
    have hsm : leftMul R A (c • x) - rightMul R A (c • x) =
        c • (leftMul R A x - rightMul R A x) := by
      ext y; simp [leftMul_apply, rightMul_apply, smul_sub]
    rw [hsm, LinearMap.rTensor_smul, LinearMap.smul_apply, RingHom.id_apply]

@[simp] private theorem actFirstSlot_tmul (u v x : A) :
    actFirstSlot (u ⊗ₜ[R] v) x = (x * u - u * x) ⊗ₜ[R] v := by
  simp [actFirstSlot, TensorProduct.sub_tmul]

private theorem actFirstSlot_add (t₁ t₂ : A ⊗[R] A) :
    actFirstSlot (t₁ + t₂) = actFirstSlot t₁ + actFirstSlot t₂ :=
  LinearMap.ext fun _ ↦ by
    simp only [actFirstSlot, LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]

private theorem actFirstSlot_sub (t₁ t₂ : A ⊗[R] A) :
    actFirstSlot (t₁ - t₂) = actFirstSlot t₁ - actFirstSlot t₂ :=
  LinearMap.ext fun _ ↦ by
    simp only [actFirstSlot, LinearMap.coe_mk, AddHom.coe_mk, map_sub, LinearMap.sub_apply]

@[simp] private theorem actFirstSlot_zero : actFirstSlot (0 : A ⊗[R] A) = 0 :=
  LinearMap.ext fun _ ↦ by simp [actFirstSlot]

private theorem actFirstSlot_smul (c : R) (t : A ⊗[R] A) :
    actFirstSlot (c • t) = c • actFirstSlot t :=
  LinearMap.ext fun _ ↦ by simp [actFirstSlot]

/-- Basis-independent coboundary coalgebra obstruction in $(A \otimes_R A) \otimes_R A$. -/
def coalgCoboundaryExpr (r : A ⊗[R] A) (a : A) : (A ⊗[R] A) ⊗[R] A :=
  let s := r - TensorProduct.comm R A A r
  let op23 : Module.End R ((A ⊗[R] A) ⊗[R] A) :=
    (rightMul R A a).lTensor (A ⊗[R] A) + ((leftMul R A a - rightMul R A a).lTensor A).rTensor A
  ((leftMul R A a - rightMul R A a).rTensor A).rTensor A (alybeBracket r) +
    op23 ((TensorProduct.comm R A A).rTensor A (alybeBracket r)) +
    op23 ((coboundaryComul s).rTensor A r) +
    (actFirstSlot (TensorProduct.comm R A A (coboundaryComul s a))).rTensor A r

/-- Verbatim printed coboundary coalgebra expression in $(A \otimes_R A) \otimes_R A$, differing
from `coalgCoboundaryExpr` by the sign of $\mathrm{id} \otimes \mathrm{id} \otimes \mathbf{r}_A(a)$
on $(\Delta_{r - \tau(r)} \otimes \mathrm{id})(r)$. -/
def coalgPrintedExpr (r : A ⊗[R] A) (a : A) : (A ⊗[R] A) ⊗[R] A :=
  let s := r - TensorProduct.comm R A A r
  let op23 : Module.End R ((A ⊗[R] A) ⊗[R] A) :=
    (rightMul R A a).lTensor (A ⊗[R] A) + ((leftMul R A a - rightMul R A a).lTensor A).rTensor A
  let op23Printed : Module.End R ((A ⊗[R] A) ⊗[R] A) :=
    (rightMul R A a).lTensor (A ⊗[R] A) - ((leftMul R A a - rightMul R A a).lTensor A).rTensor A
  ((leftMul R A a - rightMul R A a).rTensor A).rTensor A (alybeBracket r) +
    op23 ((TensorProduct.comm R A A).rTensor A (alybeBracket r)) -
    op23Printed ((coboundaryComul s).rTensor A r) +
    (actFirstSlot (TensorProduct.comm R A A (coboundaryComul s a))).rTensor A r

private def coalgLhsBil (a : A) : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) ⊗[R] A where
  toFun r₁ :=
    { toFun := fun r₂ ↦
        let t := coboundaryComul r₁ a
        let Δ₂ := coboundaryComul r₂
        Δ₂.rTensor A t + (TensorProduct.assoc R A A A).symm (Δ₂.lTensor A t) +
          (TensorProduct.comm R A A).rTensor A
            ((TensorProduct.assoc R A A A).symm (Δ₂.lTensor A t))
      map_add' := fun s₁ s₂ ↦ by
        simp only [coboundaryComul_add, LinearMap.rTensor_add, LinearMap.lTensor_add,
          LinearMap.add_apply, map_add]
        abel
      map_smul' := fun c s ↦ by
        simp only [coboundaryComul_smul, LinearMap.rTensor_smul, LinearMap.lTensor_smul,
          LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_add] }
  map_add' r₁ r₂ := LinearMap.ext fun s ↦ by
    simp only [coboundaryComul_add, LinearMap.add_apply, map_add, LinearMap.coe_mk, AddHom.coe_mk]
    abel
  map_smul' c r₁ := LinearMap.ext fun s ↦ by
    simp only [coboundaryComul_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_add,
      LinearMap.coe_mk, AddHom.coe_mk]

private def coalgRhsFn (a : A) (r₁ r₂ : A ⊗[R] A) : (A ⊗[R] A) ⊗[R] A :=
  let s₁ := r₁ - TensorProduct.comm R A A r₁
  let op23 : Module.End R ((A ⊗[R] A) ⊗[R] A) :=
    (rightMul R A a).lTensor (A ⊗[R] A) + ((leftMul R A a - rightMul R A a).lTensor A).rTensor A
  ((leftMul R A a - rightMul R A a).rTensor A).rTensor A (alybeBil r₁ r₂) +
    op23 ((TensorProduct.comm R A A).rTensor A (alybeBil r₁ r₂)) +
    op23 ((coboundaryComul s₁).rTensor A r₂) +
    (actFirstSlot (TensorProduct.comm R A A (coboundaryComul s₁ a))).rTensor A r₂

private def coalgRhsBil (a : A) : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) ⊗[R] A :=
  LinearMap.mk₂ R (coalgRhsFn a)
    (fun r₁ r₂ u ↦ by
      have hsub : (r₁ + r₂) - TensorProduct.comm R A A (r₁ + r₂) =
          (r₁ - TensorProduct.comm R A A r₁) + (r₂ - TensorProduct.comm R A A r₂) := by
        rw [map_add]; abel
      have ha1 : alybeBil (r₁ + r₂) u = alybeBil r₁ u + alybeBil r₂ u := by
        rw [map_add, LinearMap.add_apply]
      dsimp only [coalgRhsFn]
      rw [hsub, ha1]
      simp only [map_add, coboundaryComul_add, LinearMap.add_apply, LinearMap.rTensor_add,
        actFirstSlot_add]
      abel)
    (fun c r₁ u ↦ by
      have hsm : c • r₁ - TensorProduct.comm R A A (c • r₁) =
          c • (r₁ - TensorProduct.comm R A A r₁) := by rw [map_smul, smul_sub]
      have ha1 : alybeBil (c • r₁) u = c • alybeBil r₁ u := by
        rw [map_smul, LinearMap.smul_apply]
      dsimp only [coalgRhsFn]
      rw [hsm, ha1]
      simp only [map_smul, coboundaryComul_smul, LinearMap.smul_apply, LinearMap.rTensor_smul,
        actFirstSlot_smul, smul_add])
    (fun r₁ u₁ u₂ ↦ by dsimp only [coalgRhsFn]; simp only [map_add]; abel)
    (fun c r₁ u ↦ by dsimp only [coalgRhsFn]; simp only [map_smul, smul_add])

private theorem coalgLhsBil_tmul_diag (a x y : A) :
    coalgLhsBil a (x ⊗ₜ[R] y) (x ⊗ₜ[R] y) = coalgRhsBil a (x ⊗ₜ[R] y) (x ⊗ₜ[R] y) := by
  simp only [coalgLhsBil, coalgRhsBil, coalgRhsFn, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.mk₂_apply, TensorProduct.comm_tmul, coboundaryComul_sub, coboundaryComul_tmul,
    LinearMap.sub_apply, map_add, map_sub, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    LinearEquiv.rTensor_tmul, TensorProduct.assoc_symm_tmul, alybeBil_tmul, LinearMap.add_apply,
    leftMul_apply, rightMul_apply, actFirstSlot_sub, actFirstSlot_add, actFirstSlot_tmul,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  simp only [mul_assoc_anti, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

private theorem coalgLhsBil_tmul_symm (a x₁ y₁ x₂ y₂ : A) :
    coalgLhsBil a (x₁ ⊗ₜ[R] y₁) (x₂ ⊗ₜ[R] y₂) + coalgLhsBil a (x₂ ⊗ₜ[R] y₂) (x₁ ⊗ₜ[R] y₁) =
      coalgRhsBil a (x₁ ⊗ₜ[R] y₁) (x₂ ⊗ₜ[R] y₂) + coalgRhsBil a (x₂ ⊗ₜ[R] y₂) (x₁ ⊗ₜ[R] y₁) := by
  simp only [coalgLhsBil, coalgRhsBil, coalgRhsFn, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.mk₂_apply, TensorProduct.comm_tmul, coboundaryComul_sub, coboundaryComul_tmul,
    LinearMap.sub_apply, map_add, map_sub, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    LinearEquiv.rTensor_tmul, TensorProduct.assoc_symm_tmul, alybeBil_tmul, LinearMap.add_apply,
    leftMul_apply, rightMul_apply, actFirstSlot_sub, actFirstSlot_add, actFirstSlot_tmul,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  simp only [mul_assoc_anti, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

private theorem coalgBil_symm (a : A) (r₁ r₂ : A ⊗[R] A) :
    coalgLhsBil a r₁ r₂ + coalgLhsBil a r₂ r₁ = coalgRhsBil a r₁ r₂ + coalgRhsBil a r₂ r₁ := by
  refine TensorProduct.inductionOn r₁ (fun x₁ y₁ ↦ ?_) fun u₁ u₂ h₁ h₂ ↦ ?_
  · refine TensorProduct.inductionOn r₂ (coalgLhsBil_tmul_symm a x₁ y₁) fun v₁ v₂ g₁ g₂ ↦ ?_
    simp only [map_add, LinearMap.add_apply] at g₁ g₂ ⊢
    have hL : coalgLhsBil a (x₁ ⊗ₜ[R] y₁) v₁ + coalgLhsBil a (x₁ ⊗ₜ[R] y₁) v₂ +
        (coalgLhsBil a v₁ (x₁ ⊗ₜ[R] y₁) + coalgLhsBil a v₂ (x₁ ⊗ₜ[R] y₁)) =
        (coalgLhsBil a (x₁ ⊗ₜ[R] y₁) v₁ + coalgLhsBil a v₁ (x₁ ⊗ₜ[R] y₁)) +
        (coalgLhsBil a (x₁ ⊗ₜ[R] y₁) v₂ + coalgLhsBil a v₂ (x₁ ⊗ₜ[R] y₁)) := by abel
    rw [hL, g₁, g₂]; abel
  · simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢
    have hL : coalgLhsBil a u₁ r₂ + coalgLhsBil a u₂ r₂ +
        (coalgLhsBil a r₂ u₁ + coalgLhsBil a r₂ u₂) =
        (coalgLhsBil a u₁ r₂ + coalgLhsBil a r₂ u₁) +
        (coalgLhsBil a u₂ r₂ + coalgLhsBil a r₂ u₂) := by abel
    rw [hL, h₁, h₂]; abel

/-- Exact algebraic identity expressing the anti-Leibniz coidentity of $\Delta_r$ as
`coalgCoboundaryExpr r a`. -/
theorem coalg_lhs_coboundaryComul_eq (r : A ⊗[R] A) (a : A) :
    (coboundaryComul r).rTensor A (coboundaryComul r a) +
      (TensorProduct.assoc R A A A).symm ((coboundaryComul r).lTensor A (coboundaryComul r a)) +
      (TensorProduct.comm R A A).rTensor A
        ((TensorProduct.assoc R A A A).symm ((coboundaryComul r).lTensor A (coboundaryComul r a))) =
      coalgCoboundaryExpr r a := by
  have h : coalgLhsBil a r r = coalgRhsBil a r r := by
    refine TensorProduct.inductionOn r (coalgLhsBil_tmul_diag a) fun s t hs ht ↦ ?_
    have hsym := coalgBil_symm a s t
    simp only [map_add, LinearMap.add_apply]
    calc coalgLhsBil a s s + coalgLhsBil a t s + (coalgLhsBil a s t + coalgLhsBil a t t)
        = (coalgLhsBil a s s + coalgLhsBil a t t) + (coalgLhsBil a s t + coalgLhsBil a t s) := by
          abel
      _ = (coalgRhsBil a s s + coalgRhsBil a t t) + (coalgRhsBil a s t + coalgRhsBil a t s) := by
          rw [hs, ht, hsym]
      _ = coalgRhsBil a s s + coalgRhsBil a t s + (coalgRhsBil a s t + coalgRhsBil a t t) := by
          abel
  simpa only [coalgLhsBil, coalgRhsBil, coalgRhsFn, coalgCoboundaryExpr, alybeBracket_def,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply] using h

/-- Necessary and sufficient condition for $(A, \Delta_r)$ to be an anti-Leibniz coalgebra. -/
theorem isAntiLeibnizCoalgebra_coboundaryComul_iff (r : A ⊗[R] A) :
    IsAntiLeibnizCoalgebra (coboundaryComul r) ↔ ∀ a : A, coalgCoboundaryExpr r a = 0 :=
  forall_congr' fun a ↦ by rw [coalg_lhs_coboundaryComul_eq]

end CoboundaryCoalgebra

/-- Concrete counterexample on `AntiLeibniz3D ℚ` ($e_0 e_1 = e_2 = e_1 e_1$) showing that
$r = -e_0 \otimes e_0 - e_0 \otimes e_2 + e_2 \otimes e_0 - e_2 \otimes e_1 + e_2 \otimes e_2$
makes $(A, \Delta_r)$ an anti-Leibniz coalgebra while `coalgPrintedExpr r e₁ ≠ 0`. -/
theorem prop_3_1_printed_eq_counterexample :
    let e₀ : AntiLeibniz3D ℚ := BilAlg.ofVal (antiLeibniz3DBil ℚ) (1, 0, 0)
    let e₁ : AntiLeibniz3D ℚ := BilAlg.ofVal (antiLeibniz3DBil ℚ) (0, 1, 0)
    let e₂ : AntiLeibniz3D ℚ := BilAlg.ofVal (antiLeibniz3DBil ℚ) (0, 0, 1)
    let r : AntiLeibniz3D ℚ ⊗[ℚ] AntiLeibniz3D ℚ :=
      -(e₀ ⊗ₜ[ℚ] e₀) - (e₀ ⊗ₜ[ℚ] e₂) + (e₂ ⊗ₜ[ℚ] e₀) - (e₂ ⊗ₜ[ℚ] e₁) + (e₂ ⊗ₜ[ℚ] e₂)
    IsAntiLeibnizCoalgebra (coboundaryComul r) ∧ coalgPrintedExpr r e₁ ≠ 0 := by
  intro e₀ e₁ e₂ r
  have he₀₁ : e₀ * e₁ = e₂ := (BilAlg.toVal (antiLeibniz3DBil ℚ)).injective <|
    Prod.ext rfl (Prod.ext rfl (by change ((1 : ℚ) + 0) * 1 = 1; norm_num))
  have he₁₁ : e₁ * e₁ = e₂ := (BilAlg.toVal (antiLeibniz3DBil ℚ)).injective <|
    Prod.ext rfl (Prod.ext rfl (by change ((0 : ℚ) + 1) * 1 = 1; norm_num))
  have hmul0 : ∀ x : AntiLeibniz3D ℚ, x * e₀ = 0 := fun x ↦
    (BilAlg.toVal (antiLeibniz3DBil ℚ)).injective <|
      Prod.ext rfl (Prod.ext rfl (by
        change ((BilAlg.toVal (antiLeibniz3DBil ℚ) x).1 +
          (BilAlg.toVal (antiLeibniz3DBil ℚ) x).2.1) * 0 = 0; ring))
  have hmul2 : ∀ x : AntiLeibniz3D ℚ, x * e₂ = 0 := fun x ↦
    (BilAlg.toVal (antiLeibniz3DBil ℚ)).injective <|
      Prod.ext rfl (Prod.ext rfl (by
        change ((BilAlg.toVal (antiLeibniz3DBil ℚ) x).1 +
          (BilAlg.toVal (antiLeibniz3DBil ℚ) x).2.1) * 0 = 0; ring))
  have he₂_mul : ∀ x : AntiLeibniz3D ℚ, e₂ * x = 0 := fun x ↦
    (BilAlg.toVal (antiLeibniz3DBil ℚ)).injective <|
      Prod.ext rfl (Prod.ext rfl (by
        change ((0 : ℚ) + 0) * (BilAlg.toVal (antiLeibniz3DBil ℚ) x).2.1 = 0; ring))
  have he₁₀ : e₁ * e₀ = 0 := hmul0 e₁
  have hΔ₀ : coboundaryComul r e₀ = 0 := by
    simp [r, coboundaryComul_add, coboundaryComul_sub, coboundaryComul_neg, hmul0, hmul2]
  have hΔ₂ : coboundaryComul r e₂ = 0 := by
    simp [r, coboundaryComul_add, coboundaryComul_sub, coboundaryComul_neg, hmul0, hmul2]
  have hΔ₁ : coboundaryComul r e₁ = -(e₀ ⊗ₜ[ℚ] e₂) - (e₂ ⊗ₜ[ℚ] e₀) - (e₂ ⊗ₜ[ℚ] e₂) := by
    simp only [r, coboundaryComul_add, coboundaryComul_sub, coboundaryComul_neg,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, coboundaryComul_tmul,
      he₀₁, he₁₁, he₁₀, he₂_mul, hmul2, sub_zero, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, zero_add]
    abel
  have hcoalg : IsAntiLeibnizCoalgebra (coboundaryComul r) := fun a ↦ by
    have ha : a = (BilAlg.toVal _ a).1 • e₀ + (BilAlg.toVal _ a).2.1 • e₁ +
        (BilAlg.toVal _ a).2.2 • e₂ :=
      (BilAlg.toVal (antiLeibniz3DBil ℚ)).injective <| by
        ext <;> simp [e₀, e₁, e₂, map_add, map_smul]
    have hΔa : coboundaryComul r a = (BilAlg.toVal _ a).2.1 • coboundaryComul r e₁ := by
      conv_lhs => rw [ha]; simp [map_add, map_smul, hΔ₀, hΔ₂]
    rw [hΔa, hΔ₁]; simp [map_smul, map_sub, map_neg, hΔ₀, hΔ₂]
  refine ⟨hcoalg, fun hpr ↦ ?_⟩
  have hcob0 : coalgCoboundaryExpr r e₁ = 0 :=
    (isAntiLeibnizCoalgebra_coboundaryComul_iff r).mp hcoalg e₁
  have hdiff : coalgCoboundaryExpr r e₁ - coalgPrintedExpr r e₁ =
      (2 : ℚ) • ((rightMul ℚ (AntiLeibniz3D ℚ) e₁).lTensor
        (AntiLeibniz3D ℚ ⊗[ℚ] AntiLeibniz3D ℚ)
        ((coboundaryComul (r - TensorProduct.comm ℚ _ _ r)).rTensor _ r)) := by
    dsimp only [coalgCoboundaryExpr, coalgPrintedExpr]
    simp only [LinearMap.add_apply, LinearMap.sub_apply]; module
  rw [hcob0, hpr, sub_zero] at hdiff
  let π₂ : Module.Dual ℚ (AntiLeibniz3D ℚ) :=
    LinearMap.snd ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ) ∘ₗ
      (BilAlg.toVal (antiLeibniz3DBil ℚ)).toLinearMap
  have hπ₂ : π₂ e₂ = 1 := rfl
  let s := r - TensorProduct.comm ℚ _ _ r
  have hs_e₀ : coboundaryComul s e₀ = -(e₂ ⊗ₜ[ℚ] e₂) := by
    have h00 : coboundaryComul (TensorProduct.comm ℚ _ _ (e₀ ⊗ₜ[ℚ] e₀)) e₀ = 0 := by
      simp [hmul0]
    have h02 : coboundaryComul (TensorProduct.comm ℚ _ _ (e₀ ⊗ₜ[ℚ] e₂)) e₀ = 0 := by
      simp [hmul0, hmul2]
    have h20 : coboundaryComul (TensorProduct.comm ℚ _ _ (e₂ ⊗ₜ[ℚ] e₀)) e₀ = 0 := by
      simp [hmul0]
    have h21 : coboundaryComul (TensorProduct.comm ℚ _ _ (e₂ ⊗ₜ[ℚ] e₁)) e₀ = -(e₂ ⊗ₜ[ℚ] e₂) := by
      simp [he₁₀, he₀₁, hmul0, TensorProduct.neg_tmul]
    have h22 : coboundaryComul (TensorProduct.comm ℚ _ _ (e₂ ⊗ₜ[ℚ] e₂)) e₀ = 0 := by
      simp [hmul0, hmul2]
    have hc0 : coboundaryComul (TensorProduct.comm ℚ _ _ r) e₀ = e₂ ⊗ₜ[ℚ] e₂ := by
      change coboundaryComul (TensorProduct.comm ℚ _ _
        (-(e₀ ⊗ₜ[ℚ] e₀) - (e₀ ⊗ₜ[ℚ] e₂) + (e₂ ⊗ₜ[ℚ] e₀) - (e₂ ⊗ₜ[ℚ] e₁) + (e₂ ⊗ₜ[ℚ] e₂))) e₀ = _
      simp only [map_add, map_sub, map_neg, coboundaryComul_add, coboundaryComul_sub,
        coboundaryComul_neg, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        h00, h02, h20, h21, h22]
      abel
    change coboundaryComul (r - TensorProduct.comm ℚ _ _ r) e₀ = -(e₂ ⊗ₜ[ℚ] e₂)
    rw [coboundaryComul_sub, LinearMap.sub_apply, hΔ₀, hc0]; abel
  have hs_e₂ : coboundaryComul s e₂ = 0 := by
    simp [s, r, coboundaryComul_add, coboundaryComul_sub, coboundaryComul_neg, hmul2, he₂_mul]
  have hs_r : (coboundaryComul s).rTensor _ r =
      (e₂ ⊗ₜ[ℚ] e₂) ⊗ₜ[ℚ] e₀ + (e₂ ⊗ₜ[ℚ] e₂) ⊗ₜ[ℚ] e₂ := by
    have h0 : (coboundaryComul s).rTensor _ (e₀ ⊗ₜ[ℚ] e₀) = -((e₂ ⊗ₜ[ℚ] e₂) ⊗ₜ[ℚ] e₀) := by
      rw [LinearMap.rTensor_tmul, hs_e₀, TensorProduct.neg_tmul]
    have h1 : (coboundaryComul s).rTensor _ (e₀ ⊗ₜ[ℚ] e₂) = -((e₂ ⊗ₜ[ℚ] e₂) ⊗ₜ[ℚ] e₂) := by
      rw [LinearMap.rTensor_tmul, hs_e₀, TensorProduct.neg_tmul]
    have h2 : (coboundaryComul s).rTensor _ (e₂ ⊗ₜ[ℚ] e₀) = 0 := by
      rw [LinearMap.rTensor_tmul, hs_e₂, TensorProduct.zero_tmul]
    have h3 : (coboundaryComul s).rTensor _ (e₂ ⊗ₜ[ℚ] e₁) = 0 := by
      rw [LinearMap.rTensor_tmul, hs_e₂, TensorProduct.zero_tmul]
    have h4 : (coboundaryComul s).rTensor _ (e₂ ⊗ₜ[ℚ] e₂) = 0 := by
      rw [LinearMap.rTensor_tmul, hs_e₂, TensorProduct.zero_tmul]
    have hr' : r = -(e₀ ⊗ₜ[ℚ] e₀) - (e₀ ⊗ₜ[ℚ] e₂) + (e₂ ⊗ₜ[ℚ] e₀) - (e₂ ⊗ₜ[ℚ] e₁) +
        (e₂ ⊗ₜ[ℚ] e₂) := rfl
    conv_lhs => rw [hr']
    rw [map_add, map_sub, map_add, map_sub, map_neg, h0, h1, h2, h3, h4]; abel
  change 0 = (2 : ℚ) • ((rightMul ℚ (AntiLeibniz3D ℚ) e₁).lTensor
    (AntiLeibniz3D ℚ ⊗[ℚ] AntiLeibniz3D ℚ) ((coboundaryComul s).rTensor _ r)) at hdiff
  rw [hs_r, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, rightMul_apply,
    rightMul_apply, he₀₁, he₂_mul, TensorProduct.tmul_zero, add_zero] at hdiff
  have heval := congrArg (dualPair3 π₂ π₂ π₂) hdiff
  simp only [map_zero, map_smul, dualPair3_tmul, hπ₂] at heval
  norm_num at heval

/-! ### Coboundary bialgebra compatibility, invariant tensors, and triangular bialgebras -/

section CoboundaryBialgebra
variable {R A : Type*} [CommRing R] [AntiLeibnizRing A] [AntiLeibnizAlgebra R A]
/-- First coboundary bialgebra compatibility expression in $A \otimes_R A$. -/
def bialgCoboundaryExpr₁ (r : A ⊗[R] A) (a₁ a₂ : A) : A ⊗[R] A :=
  let s := r - TensorProduct.comm R A A r
  let d₁ := coboundaryComul s a₁
  let d₂ := coboundaryComul s a₂
  let u₂ := (rightMul R A a₂).rTensor A d₁
  (rightMul R A a₂ - leftMul R A a₂).rTensor A (TensorProduct.comm R A A d₁) +
    (u₂ - TensorProduct.comm R A A u₂) +
    TensorProduct.comm R A A ((rightMul R A a₁).rTensor A d₂)
/-- Second coboundary bialgebra compatibility expression
$(\mathbf{r}_A(a_1) \otimes \mathrm{id})(\Delta_{r - \tau(r)}(a_2)) \in A \otimes_R A$. -/
def bialgCoboundaryExpr₂ (r : A ⊗[R] A) (a₁ a₂ : A) : A ⊗[R] A :=
  (rightMul R A a₁).rTensor A (coboundaryComul (r - TensorProduct.comm R A A r) a₂)
/-- Exact equality `bialgExpr₁ (coboundaryComul r) a₁ a₂ = bialgCoboundaryExpr₁ r a₁ a₂`. -/
theorem bialgExpr₁_coboundaryComul_eq (r : A ⊗[R] A) (a₁ a₂ : A) :
    bialgExpr₁ (coboundaryComul r) a₁ a₂ = bialgCoboundaryExpr₁ r a₁ a₂ := by
  refine TensorProduct.inductionOn r
    (fun x y ↦ ?_) fun s t hs ht ↦ by
      have hL : bialgExpr₁ (coboundaryComul (s + t)) a₁ a₂ =
          bialgExpr₁ (coboundaryComul s) a₁ a₂ + bialgExpr₁ (coboundaryComul t) a₁ a₂ := by
        let M := (rightMul R A a₂).lTensor A - (rightMul R A a₂).rTensor A +
          (leftMul R A a₂).rTensor A
        let N := (leftMul R A a₁).lTensor A + (leftMul R A a₁).rTensor A
        change coboundaryComul (s + t) (a₁ * a₂) +
            M (coboundaryComul (s + t) a₁ - TensorProduct.comm R A A (coboundaryComul (s + t) a₁)) +
            N (coboundaryComul (s + t) a₂) =
          (coboundaryComul s (a₁ * a₂) +
            M (coboundaryComul s a₁ - TensorProduct.comm R A A (coboundaryComul s a₁)) +
            N (coboundaryComul s a₂)) +
          (coboundaryComul t (a₁ * a₂) +
            M (coboundaryComul t a₁ - TensorProduct.comm R A A (coboundaryComul t a₁)) +
            N (coboundaryComul t a₂))
        simp only [coboundaryComul_add, LinearMap.add_apply, map_add, map_sub]; abel
      have hR : bialgCoboundaryExpr₁ (s + t) a₁ a₂ =
          bialgCoboundaryExpr₁ s a₁ a₂ + bialgCoboundaryExpr₁ t a₁ a₂ := by
        simp only [bialgCoboundaryExpr₁, map_add, add_sub_add_comm, coboundaryComul_add,
          LinearMap.add_apply]; abel
      rw [hL, hR, hs, ht]
  change coboundaryComul (x ⊗ₜ[R] y) (a₁ * a₂) + ((rightMul R A a₂).lTensor A -
      (rightMul R A a₂).rTensor A + (leftMul R A a₂).rTensor A)
      (coboundaryComul (x ⊗ₜ[R] y) a₁ -
        TensorProduct.comm R A A (coboundaryComul (x ⊗ₜ[R] y) a₁)) +
      ((leftMul R A a₁).lTensor A + (leftMul R A a₁).rTensor A) (coboundaryComul (x ⊗ₜ[R] y) a₂) =
    bialgCoboundaryExpr₁ (x ⊗ₜ[R] y) a₁ a₂
  simp only [bialgCoboundaryExpr₁, TensorProduct.comm_tmul, coboundaryComul_sub,
    coboundaryComul_tmul, LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub,
    LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, leftMul_apply, rightMul_apply]
  simp only [mul_assoc_anti, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel
/-- Exact equality `bialgExpr₂ (coboundaryComul r) a₁ a₂ = bialgCoboundaryExpr₂ r a₁ a₂`. -/
theorem bialgExpr₂_coboundaryComul_eq (r : A ⊗[R] A) (a₁ a₂ : A) :
    bialgExpr₂ (coboundaryComul r) a₁ a₂ = bialgCoboundaryExpr₂ r a₁ a₂ := by
  refine TensorProduct.inductionOn r
    (fun x y ↦ ?_) fun s t hs ht ↦ by
      have hL : bialgExpr₂ (coboundaryComul (s + t)) a₁ a₂ =
          bialgExpr₂ (coboundaryComul s) a₁ a₂ + bialgExpr₂ (coboundaryComul t) a₁ a₂ := by
        change (rightMul R A a₁).rTensor A (coboundaryComul (s + t) a₂) -
            TensorProduct.comm R A A ((rightMul R A a₂).rTensor A (coboundaryComul (s + t) a₁)) =
          ((rightMul R A a₁).rTensor A (coboundaryComul s a₂) -
            TensorProduct.comm R A A ((rightMul R A a₂).rTensor A (coboundaryComul s a₁))) +
          ((rightMul R A a₁).rTensor A (coboundaryComul t a₂) -
            TensorProduct.comm R A A ((rightMul R A a₂).rTensor A (coboundaryComul t a₁)))
        simp only [coboundaryComul_add, LinearMap.add_apply, map_add]; abel
      have hR : bialgCoboundaryExpr₂ (s + t) a₁ a₂ =
          bialgCoboundaryExpr₂ s a₁ a₂ + bialgCoboundaryExpr₂ t a₁ a₂ := by
        simp only [bialgCoboundaryExpr₂, map_add, add_sub_add_comm, coboundaryComul_add,
          LinearMap.add_apply]
      rw [hL, hR, hs, ht]
  change (rightMul R A a₁).rTensor A (coboundaryComul (x ⊗ₜ[R] y) a₂) -
      TensorProduct.comm R A A ((rightMul R A a₂).rTensor A (coboundaryComul (x ⊗ₜ[R] y) a₁)) =
    bialgCoboundaryExpr₂ (x ⊗ₜ[R] y) a₁ a₂
  simp only [bialgCoboundaryExpr₂, TensorProduct.comm_tmul, coboundaryComul_sub,
    coboundaryComul_tmul, LinearMap.sub_apply, map_add, map_sub, LinearMap.rTensor_tmul,
    rightMul_apply]
  simp only [mul_assoc_anti, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel
/-- Equivalence of the first bialgebra compatibility equation for $\Delta_r$ with
`bialgCoboundaryExpr₁ r a₁ a₂ = 0`. -/
theorem bialgExpr₁_coboundaryComul_eq_zero_iff (r : A ⊗[R] A) (a₁ a₂ : A) :
    bialgExpr₁ (coboundaryComul r) a₁ a₂ = 0 ↔ bialgCoboundaryExpr₁ r a₁ a₂ = 0 := by
  rw [bialgExpr₁_coboundaryComul_eq]
/-- Equivalence of the second bialgebra compatibility equation for $\Delta_r$ with
`bialgCoboundaryExpr₂ r a₁ a₂ = 0`. -/
theorem bialgExpr₂_coboundaryComul_eq_zero_iff (r : A ⊗[R] A) (a₁ a₂ : A) :
    bialgExpr₂ (coboundaryComul r) a₁ a₂ = 0 ↔ bialgCoboundaryExpr₂ r a₁ a₂ = 0 := by
  rw [bialgExpr₂_coboundaryComul_eq]
end CoboundaryBialgebra
section TensorPredicates
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
/-- Symmetry $\tau(r) = r$ of a $2$-tensor $r \in V \otimes_R V$. -/
def IsSymmetricTensor (r : V ⊗[R] V) : Prop := TensorProduct.comm R V V r = r
@[simp, grind =] theorem isSymmetricTensor_iff (r : V ⊗[R] V) :
    IsSymmetricTensor r ↔ TensorProduct.comm R V V r = r := Iff.rfl
/-- Skew-symmetry $\tau(r) = -r$ of a $2$-tensor $r \in V \otimes_R V$. -/
def IsSkewSymmetricTensor (r : V ⊗[R] V) : Prop := TensorProduct.comm R V V r = -r
@[simp, grind =] theorem isSkewSymmetricTensor_iff (r : V ⊗[R] V) :
    IsSkewSymmetricTensor r ↔ TensorProduct.comm R V V r = -r := Iff.rfl
end TensorPredicates
section QuasiTriangular
variable {R A : Type*} [CommRing R] [AntiLeibnizRing A] [AntiLeibnizAlgebra R A]
/-- Predicate that $r \in A \otimes_R A$ is a solution of the anti-Leibniz Yang-Baxter equation
$[\![r, r]\!] = 0$ (an anti-Leibniz $r$-matrix). -/
def IsALYBESolution (r : A ⊗[R] A) : Prop := alybeBracket r = 0
@[simp, grind =] theorem isALYBESolution_iff (r : A ⊗[R] A) :
    IsALYBESolution r ↔ alybeBracket r = 0 := Iff.rfl
/-- Predicate that $r \in A \otimes_R A$ is invariant:
$((\mathbf{r}_A - \mathbf{l}_A)(a) \otimes \mathrm{id} + \mathrm{id} \otimes \mathbf{r}_A(a))(r)
= 0$ for all $a \in A$. -/
def IsInvariantTensor (r : A ⊗[R] A) : Prop := ∀ a : A, coboundaryComul r a = 0
@[simp, grind =] theorem isInvariantTensor_iff (r : A ⊗[R] A) :
    IsInvariantTensor r ↔ ∀ a : A, coboundaryComul r a = 0 := Iff.rfl
/-- Predicate that $r \in A \otimes_R A$ induces a quasi-triangular anti-Leibniz bialgebra:
$[\![r, r]\!] = 0$ and $r - \tau(r)$ is invariant. -/
def IsQuasiTriangular (r : A ⊗[R] A) : Prop :=
  IsALYBESolution r ∧ IsInvariantTensor (r - TensorProduct.comm R A A r)
@[simp, grind =] theorem isQuasiTriangular_iff (r : A ⊗[R] A) :
    IsQuasiTriangular r ↔
      IsALYBESolution r ∧ IsInvariantTensor (r - TensorProduct.comm R A A r) := Iff.rfl
/-- Predicate that $r \in A \otimes_R A$ induces a triangular anti-Leibniz bialgebra:
$[\![r, r]\!] = 0$ and $r$ is symmetric. -/
def IsTriangular (r : A ⊗[R] A) : Prop := IsALYBESolution r ∧ IsSymmetricTensor r
@[simp, grind =] theorem isTriangular_iff (r : A ⊗[R] A) :
    IsTriangular r ↔ IsALYBESolution r ∧ IsSymmetricTensor r := Iff.rfl
/-- Necessary and sufficient characterization of coboundary anti-Leibniz bialgebras $(A, \cdot,
\Delta_r)$ in terms of `coalgCoboundaryExpr`, `bialgCoboundaryExpr₁`, and
`bialgCoboundaryExpr₂`. -/
theorem isAntiLeibnizBialgebra_coboundaryComul_iff (r : A ⊗[R] A) :
    IsAntiLeibnizBialgebra (coboundaryComul r) ↔
      (∀ a : A, coalgCoboundaryExpr r a = 0) ∧
      (∀ a₁ a₂ : A, bialgCoboundaryExpr₁ r a₁ a₂ = 0) ∧
      (∀ a₁ a₂ : A, bialgCoboundaryExpr₂ r a₁ a₂ = 0) := by
  change (IsAntiLeibnizCoalgebra (coboundaryComul r) ∧
      (∀ a₁ a₂ : A, bialgExpr₁ (coboundaryComul r) a₁ a₂ = 0) ∧
      (∀ a₁ a₂ : A, bialgExpr₂ (coboundaryComul r) a₁ a₂ = 0)) ↔ _
  simp only [isAntiLeibnizCoalgebra_coboundaryComul_iff,
    bialgExpr₁_coboundaryComul_eq_zero_iff, bialgExpr₂_coboundaryComul_eq_zero_iff]
/-- Every quasi-triangular $r$-matrix ($[\![r, r]\!] = 0$ with $r - \tau(r)$ invariant) induces a
coboundary anti-Leibniz bialgebra $(A, \cdot, \Delta_r)$. -/
theorem IsQuasiTriangular.isAntiLeibnizBialgebra {r : A ⊗[R] A} (hqt : IsQuasiTriangular r) :
    IsAntiLeibnizBialgebra (coboundaryComul r) := by
  rcases hqt with ⟨hybe, hinv⟩
  have hybe0 : alybeBracket r = 0 := hybe
  have hΔs : coboundaryComul (r - TensorProduct.comm R A A r) = 0 := LinearMap.ext hinv
  rw [isAntiLeibnizBialgebra_coboundaryComul_iff]
  refine ⟨fun a ↦ ?_, fun a₁ a₂ ↦ ?_, fun a₁ a₂ ↦ ?_⟩
  · simp [coalgCoboundaryExpr, hybe0, hΔs]
  · simp [bialgCoboundaryExpr₁, hΔs]
  · simp [bialgCoboundaryExpr₂, hΔs]
/-- Every triangular $r$-matrix is quasi-triangular. -/
theorem IsTriangular.isQuasiTriangular {r : A ⊗[R] A} (ht : IsTriangular r) :
    IsQuasiTriangular r := by
  have hsym : TensorProduct.comm R A A r = r := ht.2
  exact ⟨ht.1, fun a ↦ by rw [hsym, sub_self, coboundaryComul_zero_tensor, LinearMap.zero_apply]⟩
/-- Every symmetric solution $r$ of the anti-Leibniz Yang-Baxter equation induces a coboundary
anti-Leibniz bialgebra $(A, \cdot, \Delta_r)$. -/
theorem IsTriangular.isAntiLeibnizBialgebra {r : A ⊗[R] A} (ht : IsTriangular r) :
    IsAntiLeibnizBialgebra (coboundaryComul r) :=
  ht.isQuasiTriangular.isAntiLeibnizBialgebra
end QuasiTriangular
/-- Canonical symmetric $r$-matrix $e_0 \otimes e_1 + e_1 \otimes e_0$ on $\Lambda^2_1$. -/
def lambda21R (R : Type*) [CommRing R] : Lambda21 R ⊗[R] Lambda21 R :=
  Lambda21.e₀ R ⊗ₜ[R] Lambda21.e₁ R + Lambda21.e₁ R ⊗ₜ[R] Lambda21.e₀ R
/-- $r = e_0 \otimes e_1 + e_1 \otimes e_0$ is a symmetric solution of the anti-Leibniz
Yang-Baxter equation on $\Lambda^2_1$. -/
theorem isTriangular_lambda21R (R : Type*) [CommRing R] : IsTriangular (lambda21R R) := by
  refine ⟨?_, ?_⟩
  · simp [IsALYBESolution, lambda21R, alybeBracket, map_add, add_comm]
  · simp [IsSymmetricTensor, lambda21R, map_add, add_comm]
/-- The coboundary comultiplication induced by $e_0 \otimes e_1 + e_1 \otimes e_0$ on
$\Lambda^2_1$ coincides with $\Delta_1(e_0) = e_1 \otimes e_1$, $\Delta_1(e_1) = 0$. -/
theorem coboundaryComul_lambda21R (R : Type*) [CommRing R] :
    coboundaryComul (lambda21R R) = lambda21Comul (1 : R) := by
  ext x
  have hx : x = (BilAlg.toVal _ x).1 • Lambda21.e₀ R + (BilAlg.toVal _ x).2 • Lambda21.e₁ R :=
    (BilAlg.toVal (lambda21Bil R)).injective <| Prod.ext
      (by
        simp only [map_add, map_smul, smul_eq_mul, Prod.fst_add, Prod.smul_fst]
        change _ = _ * 1 + _ * 0; ring)
      (by
        simp only [map_add, map_smul, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
        change _ = _ * 0 + _ * 1; ring)
  conv_lhs => rw [hx]
  simp only [map_add, map_smul]
  have he₀ : coboundaryComul (lambda21R R) (Lambda21.e₀ R) =
      Lambda21.e₁ R ⊗ₜ[R] Lambda21.e₁ R := by
    simp [lambda21R, coboundaryComul_add]
  have he₁ : coboundaryComul (lambda21R R) (Lambda21.e₁ R) = 0 := by
    simp [lambda21R, coboundaryComul_add]
  rw [he₀, he₁, smul_zero, add_zero]
  simp [lambda21Comul_apply]; rfl

/-! ### Transpose symmetry via $\tau_{13}$ -/

section Tau13
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Outer-factor flip $\tau_{13} : (V \otimes_R V) \otimes_R V \simeq_R (V \otimes_R V) \otimes_R V$
sending $(v_1 \otimes v_2) \otimes v_3 \mapsto (v_3 \otimes v_2) \otimes v_1$. -/
def tau13 : (V ⊗[R] V) ⊗[R] V ≃ₗ[R] (V ⊗[R] V) ⊗[R] V :=
  (TensorProduct.assoc R V V V).trans
    (((TensorProduct.comm R V V).lTensor V).trans (TensorProduct.comm R V (V ⊗[R] V)))
/-- Evaluation of `tau13` on pure $3$-tensors. -/
@[simp, grind =] theorem tau13_tmul (v₁ v₂ v₃ : V) :
    tau13 ((v₁ ⊗ₜ[R] v₂) ⊗ₜ[R] v₃) = (v₃ ⊗ₜ[R] v₂) ⊗ₜ[R] v₁ := by
  simp [tau13]
/-- Involutive property $\tau_{13}(\tau_{13}(t)) = t$. -/
@[simp] theorem tau13_tau13 (t : (V ⊗[R] V) ⊗[R] V) : tau13 (tau13 t) = t := by
  refine TensorProduct.inductionOn t (fun uv w ↦ ?_) fun x y hx hy ↦ by
    simp only [map_add, hx, hy]
  refine TensorProduct.inductionOn uv (fun u v ↦ by simp) fun x y hx hy ↦ by
    simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢; rw [hx, hy]
end Tau13
section DualYBE
variable {R A : Type*} [CommRing R] [AntiLeibnizRing A] [AntiLeibnizAlgebra R A]
private theorem alybeBil_comm (r₁ r₂ : A ⊗[R] A) :
    alybeBil (TensorProduct.comm R A A r₁) (TensorProduct.comm R A A r₂) =
      -tau13 (alybeBil r₁ r₂) := by
  refine TensorProduct.inductionOn r₁ (fun x y ↦ ?_) fun u₁ u₂ h₁ h₂ ↦ by
    simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]; abel
  refine TensorProduct.inductionOn r₂ (fun u v ↦ ?_) fun v₁ v₂ g₁ g₂ ↦ by
    simp only [map_add] at g₁ g₂ ⊢; rw [g₁, g₂]; abel
  simp only [TensorProduct.comm_tmul, alybeBil_tmul, map_sub, map_add, tau13_tmul]; abel
/-- Transpose identity $[\![\tau(r), \tau(r)]\!] = -\tau_{13}[\![r, r]\!]$. -/
theorem alybeBracket_comm (r : A ⊗[R] A) :
    alybeBracket (TensorProduct.comm R A A r) = -tau13 (alybeBracket r) :=
  alybeBil_comm r r
/-- $r$ is a solution of the anti-Leibniz Yang-Baxter equation if and only if $\tau(r)$ is. -/
theorem isALYBESolution_comm_iff (r : A ⊗[R] A) :
    IsALYBESolution r ↔ IsALYBESolution (TensorProduct.comm R A A r) := by
  simp only [IsALYBESolution, alybeBracket_comm, neg_eq_zero]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ tau13.injective (by rw [h, map_zero])⟩
/-- $r$ is quasi-triangular if and only if $\tau(r)$ is quasi-triangular. -/
theorem isQuasiTriangular_comm_iff (r : A ⊗[R] A) :
    IsQuasiTriangular r ↔ IsQuasiTriangular (TensorProduct.comm R A A r) := by
  rw [isQuasiTriangular_iff, isQuasiTriangular_iff, ← isALYBESolution_comm_iff,
    TensorProduct.comm_comm]
  refine and_congr_right fun _ ↦ ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · have hsub : TensorProduct.comm R A A r - r = -(r - TensorProduct.comm R A A r) := by abel
    rw [hsub, coboundaryComul_neg, LinearMap.neg_apply, h a, neg_zero]
  · have hsub : r - TensorProduct.comm R A A r = -(TensorProduct.comm R A A r - r) := by abel
    rw [hsub, coboundaryComul_neg, LinearMap.neg_apply, h a, neg_zero]
/-- $r$ is triangular if and only if $\tau(r)$ is triangular. -/
theorem isTriangular_comm_iff (r : A ⊗[R] A) :
    IsTriangular r ↔ IsTriangular (TensorProduct.comm R A A r) := by
  rw [isTriangular_iff, isTriangular_iff, ← isALYBESolution_comm_iff, isSymmetricTensor_iff,
    isSymmetricTensor_iff, TensorProduct.comm_comm, eq_comm]
end DualYBE
/-! ### The quasi-triangular Drinfeld double $A \bowtie A^*$ -/
section TensorZeroHelpers
variable {k U V : Type*} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
private theorem dual_evalRight_eq (ξ : Module.Dual k U) (η : Module.Dual k V) (t : U ⊗[k] V) :
    ξ (evalRight η t) = dualPair2 ξ η t :=
  TensorProduct.inductionOn t (fun _ _ ↦ by simp [mul_comm]) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]
private theorem eq_zero_of_dualPair2_zero {t : U ⊗[k] V}
    (h : ∀ (ξ : Module.Dual k U) (η : Module.Dual k V), dualPair2 ξ η t = 0) : t = 0 := by
  have heval : ∀ η : Module.Dual k V, evalRight η t = 0 := fun η ↦
    (Module.forall_dual_apply_eq_zero_iff k _).mp fun ξ ↦ by
      rw [dual_evalRight_eq]; exact h ξ η
  classical
  let b := Module.Basis.ofVectorSpace k V
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective ?_
  ext i
  have hci : ((TensorProduct.rid k U).toLinearMap ∘ₗ (b.coord i).lTensor U) t = 0 :=
    heval (b.coord i)
  simpa [TensorProduct.equivFinsuppOfBasisRight_apply] using hci
private theorem eq_zero_of_dualPair3_zero {t : (V ⊗[k] V) ⊗[k] V}
    (h : ∀ ξ₁ ξ₂ ξ₃ : Module.Dual k V, dualPair3 ξ₁ ξ₂ ξ₃ t = 0) : t = 0 := by
  have heval : ∀ ξ₃ : Module.Dual k V, evalRight ξ₃ t = 0 := fun ξ₃ ↦
    eq_zero_of_dualPair2_zero fun ξ₁ ξ₂ ↦ h ξ₁ ξ₂ ξ₃
  classical
  let b := Module.Basis.ofVectorSpace k V
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective ?_
  ext i
  have hci : ((TensorProduct.rid k (V ⊗[k] V)).toLinearMap ∘ₗ (b.coord i).lTensor (V ⊗[k] V)) t =
      0 := heval (b.coord i)
  simpa [TensorProduct.equivFinsuppOfBasisRight_apply] using hci
private theorem sum_basis_coord_mul {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    (v : V) (ξ : Module.Dual k V) :
    ∑ i : ι, b.coord i v * ξ (b i) = ξ v := by
  conv_rhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
private theorem sum_basis_dual_mul {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    (ξ : Module.Dual k V) (F : Module.Dual k (Module.Dual k V)) :
    ∑ i : ι, ξ (b i) * F (b.coord i) = F ξ := by
  classical
  have hξ : ξ = ∑ i : ι, ξ (b i) • b.coord i :=
    b.ext fun j ↦ by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
        b.repr_self, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [hξ]
  simp only [map_sum, map_smul, smul_eq_mul]
end TensorZeroHelpers

section DrinfeldDouble
variable {k A : Type*} [Field k] [AntiLeibnizRing A] [AntiLeibnizAlgebra k A]
  [FiniteDimensional k A]

/-- Bilinear multiplication on $A \times A^*$ defining the Drinfeld double $A \bowtie A^*$. -/
noncomputable def drinfeldBil (Δ : A →ₗ[k] A ⊗[k] A) :
    (A × CoalgDual Δ) →ₗ[k] (A × CoalgDual Δ) →ₗ[k] (A × CoalgDual Δ) :=
  crossedBil (coregLeftDual (comulDualMul Δ)) (coregRightDual (comulDualMul Δ))
    (coadjLeft (comulDualMul Δ)) (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ))

/-- Definitional unfolding of `drinfeldBil`. -/
theorem drinfeldBil_def (Δ : A →ₗ[k] A ⊗[k] A) :
    drinfeldBil Δ =
      crossedBil (coregLeftDual (comulDualMul Δ)) (coregRightDual (comulDualMul Δ))
        (coadjLeft (comulDualMul Δ)) (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ)) :=
  rfl

/-- The Drinfeld double $A \bowtie A^*$ of a finite-dimensional anti-Leibniz coalgebra/bialgebra
$(A, \cdot, \Delta)$, realized on $A \times A^*$ with the crossed-product multiplication of the
coregular and coadjoint actions. -/
def DrinfeldDouble (Δ : A →ₗ[k] A ⊗[k] A) : Type _ := A × CoalgDual Δ

namespace DrinfeldDouble
variable {Δ : A →ₗ[k] A ⊗[k] A}

/-- Additive group structure on `DrinfeldDouble Δ`. -/
instance instAddCommGroup : AddCommGroup (DrinfeldDouble Δ) :=
  inferInstanceAs (AddCommGroup (A × CoalgDual Δ))
/-- Vector space structure over $k$ on `DrinfeldDouble Δ`. -/
instance instModule : Module k (DrinfeldDouble Δ) :=
  inferInstanceAs (Module k (A × CoalgDual Δ))
/-- Non-unital non-associative ring structure on `DrinfeldDouble Δ`. -/
noncomputable instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (DrinfeldDouble Δ) where
  toAddCommGroup := instAddCommGroup
  mul x y := drinfeldBil Δ x y
  left_distrib x y z := (drinfeldBil Δ x).map_add y z
  right_distrib x y z := LinearMap.congr_fun ((drinfeldBil Δ).map_add x y) z
  zero_mul x := LinearMap.congr_fun (drinfeldBil Δ).map_zero x
  mul_zero x := (drinfeldBil Δ x).map_zero
/-- Scalar tower compatibility on `DrinfeldDouble Δ`. -/
noncomputable instance instIsScalarTower :
    IsScalarTower k (DrinfeldDouble Δ) (DrinfeldDouble Δ) where
  smul_assoc c x y := LinearMap.congr_fun ((drinfeldBil Δ).map_smul c x) y
/-- Scalar commutativity compatibility on `DrinfeldDouble Δ`. -/
noncomputable instance instSMulCommClass :
    SMulCommClass k (DrinfeldDouble Δ) (DrinfeldDouble Δ) where
  smul_comm c x y := ((drinfeldBil Δ x).map_smul c y).symm
/-- Finite-dimensionality of `DrinfeldDouble Δ`. -/
instance instFiniteDimensional : FiniteDimensional k (DrinfeldDouble Δ) :=
  inferInstanceAs (FiniteDimensional k (A × CoalgDual Δ))
/-- Canonical $k$-linear equivalence `DrinfeldDouble Δ ≃ₗ[k] A × CoalgDual Δ`. -/
def toProd (Δ : A →ₗ[k] A ⊗[k] A) : DrinfeldDouble Δ ≃ₗ[k] A × CoalgDual Δ :=
  { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] theorem toProd_mul (x y : DrinfeldDouble Δ) :
    toProd Δ (x * y) =
      ((toProd Δ x).1 * (toProd Δ y).1 +
          coadjLeft (comulDualMul Δ) (toProd Δ x).2 (toProd Δ y).1 +
          (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ))
            (toProd Δ y).2 (toProd Δ x).1,
        (toProd Δ x).2 * (toProd Δ y).2 +
          coregLeftDual (comulDualMul Δ) (toProd Δ x).1 (toProd Δ y).2 +
          coregRightDual (comulDualMul Δ) (toProd Δ y).1 (toProd Δ x).2) := rfl
end DrinfeldDouble

/-- Canonical left inclusion $\iota_A : A \to_k A \bowtie A^*$, $a \mapsto (a, 0)$. -/
noncomputable def drinfeldInl (Δ : A →ₗ[k] A ⊗[k] A) : A →ₗ[k] DrinfeldDouble Δ :=
  (DrinfeldDouble.toProd Δ).symm.toLinearMap ∘ₗ LinearMap.inl k A (CoalgDual Δ)
/-- Canonical right inclusion $\iota_{A^*} : A^* \to_k A \bowtie A^*$, $\xi \mapsto (0, \xi)$. -/
noncomputable def drinfeldInr (Δ : A →ₗ[k] A ⊗[k] A) : CoalgDual Δ →ₗ[k] DrinfeldDouble Δ :=
  (DrinfeldDouble.toProd Δ).symm.toLinearMap ∘ₗ LinearMap.inr k A (CoalgDual Δ)
@[simp] theorem toProd_drinfeldInl (Δ : A →ₗ[k] A ⊗[k] A) (a : A) :
    DrinfeldDouble.toProd Δ (drinfeldInl Δ a) = (a, 0) := rfl
@[simp] theorem toProd_drinfeldInr (Δ : A →ₗ[k] A ⊗[k] A) (ξ : CoalgDual Δ) :
    DrinfeldDouble.toProd Δ (drinfeldInr Δ ξ) = (0, ξ) := rfl
/-- Every element of `DrinfeldDouble Δ` decomposes as $\iota_A(a) + \iota_{A^*}(\xi)$. -/
theorem drinfeldDouble_decomp (Δ : A →ₗ[k] A ⊗[k] A) (d : DrinfeldDouble Δ) :
    d = drinfeldInl Δ (DrinfeldDouble.toProd Δ d).1 +
      drinfeldInr Δ (DrinfeldDouble.toProd Δ d).2 :=
  (DrinfeldDouble.toProd Δ).injective <| by ext <;> simp
/-- Left inclusion $\iota_A$ preserves multiplication in `DrinfeldDouble Δ`. -/
theorem drinfeldInl_mul (Δ : A →ₗ[k] A ⊗[k] A) (a₁ a₂ : A) :
    drinfeldInl Δ (a₁ * a₂) = drinfeldInl Δ a₁ * drinfeldInl Δ a₂ :=
  (DrinfeldDouble.toProd Δ).injective <| by ext <;> simp
/-- Right inclusion $\iota_{A^*}$ preserves multiplication in `DrinfeldDouble Δ`. -/
theorem drinfeldInr_mul (Δ : A →ₗ[k] A ⊗[k] A) (ξ₁ ξ₂ : CoalgDual Δ) :
    drinfeldInr Δ (ξ₁ * ξ₂) = drinfeldInr Δ ξ₁ * drinfeldInr Δ ξ₂ :=
  (DrinfeldDouble.toProd Δ).injective <| by ext <;> simp
/-- Mixed product $\iota_A(a) \ast \iota_{A^*}(\xi)$ in `DrinfeldDouble Δ`. -/
@[simp, grind =] theorem drinfeldInl_mul_inr (Δ : A →ₗ[k] A ⊗[k] A) (a : A) (ξ : CoalgDual Δ) :
    drinfeldInl Δ a * drinfeldInr Δ ξ =
      drinfeldInl Δ ((coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ)) ξ a) +
        drinfeldInr Δ (coregLeftDual (comulDualMul Δ) a ξ) :=
  (DrinfeldDouble.toProd Δ).injective <| by ext <;> simp
/-- Mixed product $\iota_{A^*}(\xi) \ast \iota_A(a)$ in `DrinfeldDouble Δ`. -/
@[simp, grind =] theorem drinfeldInr_mul_inl (Δ : A →ₗ[k] A ⊗[k] A) (ξ : CoalgDual Δ) (a : A) :
    drinfeldInr Δ ξ * drinfeldInl Δ a =
      drinfeldInl Δ (coadjLeft (comulDualMul Δ) ξ a) +
        drinfeldInr Δ (coregRightDual (comulDualMul Δ) a ξ) :=
  (DrinfeldDouble.toProd Δ).injective <| by ext <;> simp
/-- Basis-independent canonical identity tensor
$\tilde{r} \in (A \bowtie A^*) \otimes_k (A \bowtie A^*)$ corresponding to
$\mathrm{id}_A \in \mathrm{End}_k(A) \cong A \otimes_k A^*$. -/
noncomputable def drinfeldR (Δ : A →ₗ[k] A ⊗[k] A) : DrinfeldDouble Δ ⊗[k] DrinfeldDouble Δ :=
  TensorProduct.map (drinfeldInl Δ)
    (drinfeldInr Δ ∘ₗ (BilAlg.ofVal (comulDualMul Δ)).toLinearMap)
    (TensorProduct.comm k (Module.Dual k A) A
      ((dualTensorHomEquiv k A A).symm LinearMap.id))
/-- In any finite basis $\{b_i\}$ of $A$ with dual basis $\{b_i^*\}$, `drinfeldR Δ` expands as
$\sum_i \iota_A(b_i) \otimes \iota_{A^*}(b_i^*)$. -/
theorem drinfeldR_eq_sum_basis (Δ : A →ₗ[k] A ⊗[k] A) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k A) :
    drinfeldR Δ = ∑ i : ι,
      drinfeldInl Δ (b i) ⊗ₜ[k] drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord i)) := by
  have hid : (dualTensorHomEquiv k A A).symm LinearMap.id =
      ∑ i : ι, b.coord i ⊗ₜ[k] b i := by
    apply (dualTensorHomEquiv k A A).injective
    rw [LinearEquiv.apply_symm_apply]
    ext x
    simp only [map_sum, LinearMap.sum_apply, dualTensorHomEquiv_tmul, LinearMap.id_apply]
    exact (b.sum_repr x).symm
  simp only [drinfeldR, hid, map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul]
  rfl

private theorem dual_drinfeldInr_decomp (Δ : A →ₗ[k] A ⊗[k] A)
    (Ψ : Module.Dual k (DrinfeldDouble Δ)) :
    ∃ a : A, ∀ η : CoalgDual Δ, Ψ (drinfeldInr Δ η) = η a := by
  let F : Module.Dual k (Module.Dual k A) :=
    Ψ ∘ₗ drinfeldInr Δ ∘ₗ (BilAlg.ofVal (comulDualMul Δ)).toLinearMap
  refine ⟨(Module.evalEquiv k A).symm F, fun η ↦ ?_⟩
  have h : η ((Module.evalEquiv k A).symm F) = F (BilAlg.toVal (comulDualMul Δ) η) :=
    Module.apply_evalEquiv_symm_apply (R := k) (M := A) (BilAlg.toVal (comulDualMul Δ) η) F
  exact h.symm

/-- Canonical tensor `drinfeldR Δ` satisfies $[\![\tilde{r}, \tilde{r}]\!] = 0$ in
$A \bowtie A^*$. -/
theorem alybeBracket_drinfeldR (Δ : A →ₗ[k] A ⊗[k] A) :
    alybeBracket (drinfeldR Δ) = 0 := by
  let b := Module.finBasis k A
  refine eq_zero_of_dualPair3_zero fun Ψ₁ Ψ₂ Ψ₃ ↦ ?_
  let ξ₁ : CoalgDual Δ := BilAlg.ofVal (comulDualMul Δ) (Ψ₁ ∘ₗ drinfeldInl Δ)
  let ξ₂ : CoalgDual Δ := BilAlg.ofVal (comulDualMul Δ) (Ψ₂ ∘ₗ drinfeldInl Δ)
  obtain ⟨a₂, ha₂⟩ := dual_drinfeldInr_decomp Δ Ψ₂
  obtain ⟨a₃, ha₃⟩ := dual_drinfeldInr_decomp Δ Ψ₃
  have hΨ₁_inl : ∀ x : A, Ψ₁ (drinfeldInl Δ x) = ξ₁ x := fun _ ↦ rfl
  have hΨ₂_inl : ∀ x : A, Ψ₂ (drinfeldInl Δ x) = ξ₂ x := fun _ ↦ rfl
  have hΨ_prod1 : ∀ i j, Ψ₁ (drinfeldInl Δ (b i) * drinfeldInl Δ (b j)) = ξ₁ (b i * b j) :=
    fun i j ↦ by rw [← drinfeldInl_mul]; rfl
  have hΨ_prod2 : ∀ i j,
      Ψ₂ (drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord i)) * drinfeldInl Δ (b j)) =
      comulDualMul Δ (b.coord i) (BilAlg.toVal _ ξ₂) (b j) +
        (b.coord i (b j * a₂) - b.coord i (a₂ * b j)) := fun i j ↦ by
    rw [drinfeldInr_mul_inl, map_add, hΨ₂_inl, ha₂, dual_coadjLeft_apply, coregRightDual_apply,
      map_sub]
    rfl
  have hΨ_prod3 : ∀ i j,
      Ψ₂ (drinfeldInl Δ (b i) * drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord j))) =
      comulDualMul Δ (b.coord j) (BilAlg.toVal _ ξ₂) (b i) -
        comulDualMul Δ (BilAlg.toVal _ ξ₂) (b.coord j) (b i) + b.coord j (b i * a₂) := fun i j ↦ by
    rw [drinfeldInl_mul_inr, map_add, hΨ₂_inl, ha₂, LinearMap.sub_apply, LinearMap.sub_apply,
      map_sub, dual_coadjLeft_apply, dual_coadjRight_apply, coregLeftDual_apply]
    rfl
  have hΨ_prod4 : ∀ i j,
      Ψ₃ (drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord i)) *
        drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord j))) =
      comulDualMul Δ (b.coord i) (b.coord j) a₃ :=
    fun i j ↦ by rw [← drinfeldInr_mul, ha₃]; rfl
  rw [drinfeldR_eq_sum_basis Δ b, alybeBracket_def, map_sum]
  simp only [LinearMap.sum_apply, map_sum, alybeBil_tmul, map_sub, map_add, dualPair3_tmul,
    hΨ₁_inl, hΨ₂_inl, ha₂, ha₃, hΨ_prod1, hΨ_prod2, hΨ_prod3, hΨ_prod4,
    DualSpaceAlg.ofVal_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have s1 : ∑ i, ∑ j, ξ₁ (b j * b i) * b.coord j a₂ * b.coord i a₃ = ξ₁ (a₂ * a₃) := by
    calc ∑ i, ∑ j, ξ₁ (b j * b i) * b.coord j a₂ * b.coord i a₃
        = ∑ i, b.coord i a₃ *
            ∑ j, b.coord j a₂ * (BilAlg.toVal _ ξ₁ ∘ₗ rightMul k A (b i)) (b j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp; ring
      _ = ∑ i, b.coord i a₃ * (BilAlg.toVal _ ξ₁ ∘ₗ leftMul k A a₂) (b i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [sum_basis_coord_mul]; rfl
      _ = ξ₁ (a₂ * a₃) := sum_basis_coord_mul b a₃ _
  let FR (η : Module.Dual k A) (x : A) : Module.Dual k (Module.Dual k A) :=
    Module.evalEquiv k A x ∘ₗ (comulDualMul Δ).flip η
  let FL (η : Module.Dual k A) (x : A) : Module.Dual k (Module.Dual k A) :=
    Module.evalEquiv k A x ∘ₗ comulDualMul Δ η
  have s2 : ∑ i, ∑ j,
      ξ₁ (b j) * (comulDualMul Δ (b.coord j) (BilAlg.toVal _ ξ₂) (b i) +
        (b.coord j (b i * a₂) - b.coord j (a₂ * b i))) * b.coord i a₃ =
      comulDualMul Δ (BilAlg.toVal _ ξ₁) (BilAlg.toVal _ ξ₂) a₃ + ξ₁ (a₃ * a₂ - a₂ * a₃) := by
    calc _ = ∑ i, b.coord i a₃ * ∑ j, (BilAlg.toVal _ ξ₁) (b j) *
            (FR (BilAlg.toVal _ ξ₂) (b i) +
              Module.evalEquiv k A (b i * a₂ - a₂ * b i)) (b.coord j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
              dsimp [FR]; rw [map_sub]; ring
      _ = ∑ i, b.coord i a₃ *
            (comulDualMul Δ (BilAlg.toVal _ ξ₁) (BilAlg.toVal _ ξ₂) +
              BilAlg.toVal _ ξ₁ ∘ₗ (rightMul k A a₂ - leftMul k A a₂)) (b i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [sum_basis_dual_mul]; rfl
      _ = comulDualMul Δ (BilAlg.toVal _ ξ₁) (BilAlg.toVal _ ξ₂) a₃ +
            ξ₁ (a₃ * a₂ - a₂ * a₃) := sum_basis_coord_mul b a₃ _
  have s3 : ∑ i, ∑ j,
      ξ₁ (b i) * (comulDualMul Δ (b.coord i) (BilAlg.toVal _ ξ₂) (b j) -
        comulDualMul Δ (BilAlg.toVal _ ξ₂) (b.coord i) (b j) +
        b.coord i (b j * a₂)) * b.coord j a₃ =
      comulDualMul Δ (BilAlg.toVal _ ξ₁) (BilAlg.toVal _ ξ₂) a₃ -
        comulDualMul Δ (BilAlg.toVal _ ξ₂) (BilAlg.toVal _ ξ₁) a₃ + ξ₁ (a₃ * a₂) := by
    calc _ = ∑ i, (BilAlg.toVal _ ξ₁) (b i) * ∑ j, b.coord j a₃ *
            (comulDualMul Δ (b.coord i) (BilAlg.toVal _ ξ₂) -
              comulDualMul Δ (BilAlg.toVal _ ξ₂) (b.coord i) +
              b.coord i ∘ₗ rightMul k A a₂) (b j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp; ring
      _ = ∑ i, (BilAlg.toVal _ ξ₁) (b i) *
            (FR (BilAlg.toVal _ ξ₂) a₃ - FL (BilAlg.toVal _ ξ₂) a₃ +
              Module.evalEquiv k A (a₃ * a₂)) (b.coord i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [sum_basis_coord_mul]; rfl
      _ = _ := sum_basis_dual_mul b (BilAlg.toVal _ ξ₁) _
  have s4 : ∑ i, ∑ j, ξ₁ (b i) * ξ₂ (b j) * comulDualMul Δ (b.coord j) (b.coord i) a₃ =
      comulDualMul Δ (BilAlg.toVal _ ξ₂) (BilAlg.toVal _ ξ₁) a₃ := by
    calc _ = ∑ i, (BilAlg.toVal _ ξ₁) (b i) *
            ∑ j, (BilAlg.toVal _ ξ₂) (b j) * FR (b.coord i) a₃ (b.coord j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [FR]; ring
      _ = ∑ i, (BilAlg.toVal _ ξ₁) (b i) * FL (BilAlg.toVal _ ξ₂) a₃ (b.coord i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [sum_basis_dual_mul]; rfl
      _ = _ := sum_basis_dual_mul b (BilAlg.toVal _ ξ₁) _
  rw [s1, s2, s3, s4, map_sub]; ring

private theorem dualPair2_map_inl (Δ : A →ₗ[k] A ⊗[k] A)
    (Ψ₁ Ψ₂ : Module.Dual k (DrinfeldDouble Δ)) (t : A ⊗[k] A) :
    dualPair2 Ψ₁ Ψ₂ (TensorProduct.map (drinfeldInl Δ) (drinfeldInl Δ) t) =
      dualPair2 (Ψ₁ ∘ₗ drinfeldInl Δ) (Ψ₂ ∘ₗ drinfeldInl Δ) t :=
  TensorProduct.inductionOn t
    (fun _ _ ↦ by simp only [TensorProduct.map_tmul, dualPair2_tmul]; rfl)
    fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

private theorem dualPair2_map_inr (Δ : A →ₗ[k] A ⊗[k] A)
    (Ψ₁ Ψ₂ : Module.Dual k (DrinfeldDouble Δ)) {a₁ a₂ : A}
    (ha₁ : ∀ η : CoalgDual Δ, Ψ₁ (drinfeldInr Δ η) = η a₁)
    (ha₂ : ∀ η : CoalgDual Δ, Ψ₂ (drinfeldInr Δ η) = η a₂) (η : CoalgDual Δ) :
    dualPair2 Ψ₁ Ψ₂ (TensorProduct.map (drinfeldInr Δ) (drinfeldInr Δ) (mulDualComul Δ η)) =
      η (a₁ * a₂) := by
  have h1 : Ψ₁ ∘ₗ drinfeldInr Δ =
      Module.evalEquiv k A a₁ ∘ₗ (BilAlg.toVal (comulDualMul Δ)).toLinearMap :=
    LinearMap.ext ha₁
  have h2 : Ψ₂ ∘ₗ drinfeldInr Δ =
      Module.evalEquiv k A a₂ ∘ₗ (BilAlg.toVal (comulDualMul Δ)).toLinearMap :=
    LinearMap.ext ha₂
  have hmap : ∀ t : CoalgDual Δ ⊗[k] CoalgDual Δ,
      dualPair2 Ψ₁ Ψ₂ (TensorProduct.map (drinfeldInr Δ) (drinfeldInr Δ) t) =
        dualPair2 (Ψ₁ ∘ₗ drinfeldInr Δ) (Ψ₂ ∘ₗ drinfeldInr Δ) t :=
    fun t ↦ TensorProduct.inductionOn t
      (fun _ _ ↦ by simp only [TensorProduct.map_tmul, dualPair2_tmul]; rfl)
      fun _ _ hx hy ↦ by simp only [map_add, hx, hy]
  rw [hmap, h1, h2]
  exact dualPair2_mulDualComul Δ η a₁ a₂

/-- On $A \subseteq A \bowtie A^*$, the coboundary comultiplication $\Delta_{\tilde{r}}$ restricts
to the original comultiplication $\Delta$. -/
theorem coboundaryComul_drinfeldR_inl (Δ : A →ₗ[k] A ⊗[k] A) (a : A) :
    coboundaryComul (drinfeldR Δ) (drinfeldInl Δ a) =
      TensorProduct.map (drinfeldInl Δ) (drinfeldInl Δ) (Δ a) := by
  let b := Module.finBasis k A
  refine sub_eq_zero.mp (eq_zero_of_dualPair2_zero fun Ψ₁ Ψ₂ ↦ ?_)
  rw [map_sub, sub_eq_zero, dualPair2_map_inl]
  let ξ₁ : CoalgDual Δ := BilAlg.ofVal (comulDualMul Δ) (Ψ₁ ∘ₗ drinfeldInl Δ)
  let ξ₂ : CoalgDual Δ := BilAlg.ofVal (comulDualMul Δ) (Ψ₂ ∘ₗ drinfeldInl Δ)
  obtain ⟨a₂, ha₂⟩ := dual_drinfeldInr_decomp Δ Ψ₂
  have hΨ₁_inl : ∀ x : A, Ψ₁ (drinfeldInl Δ x) = ξ₁ x := fun _ ↦ rfl
  have hΨ₂_inl : ∀ x : A, Ψ₂ (drinfeldInl Δ x) = ξ₂ x := fun _ ↦ rfl
  have hsub_inl : ∀ i, drinfeldInl Δ (b i) * drinfeldInl Δ a -
      drinfeldInl Δ a * drinfeldInl Δ (b i) = drinfeldInl Δ (b i * a - a * b i) :=
    fun i ↦ by rw [← drinfeldInl_mul, ← drinfeldInl_mul, ← map_sub]
  have hprod : ∀ i,
      Ψ₂ (drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord i)) * drinfeldInl Δ a) =
      comulDualMul Δ (b.coord i) (BilAlg.toVal _ ξ₂) a + b.coord i (a * a₂ - a₂ * a) := fun i ↦ by
    rw [drinfeldInr_mul_inl, map_add, hΨ₂_inl, ha₂, dual_coadjLeft_apply, coregRightDual_apply]
    rfl
  rw [drinfeldR_eq_sum_basis Δ b, coboundaryComul_sum_tmul]
  simp only [map_sum, map_add, dualPair2_tmul, hsub_inl, hΨ₁_inl, ha₂, hprod,
    DualSpaceAlg.ofVal_apply, Finset.sum_add_distrib]
  have t1 : ∑ i, ξ₁ (b i * a - a * b i) * b.coord i a₂ = ξ₁ (a₂ * a - a * a₂) := by
    calc ∑ i, ξ₁ (b i * a - a * b i) * b.coord i a₂
        = ∑ i, b.coord i a₂ * (BilAlg.toVal _ ξ₁ ∘ₗ (rightMul k A a - leftMul k A a)) (b i) :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp; ring
      _ = ξ₁ (a₂ * a - a * a₂) := sum_basis_coord_mul b a₂ _
  let FR : Module.Dual k (Module.Dual k A) :=
    Module.evalEquiv k A a ∘ₗ (comulDualMul Δ).flip (BilAlg.toVal (comulDualMul Δ) ξ₂)
  have t2 : ∑ i, ξ₁ (b i) *
      (comulDualMul Δ (b.coord i) (BilAlg.toVal _ ξ₂) a + b.coord i (a * a₂ - a₂ * a)) =
      comulDualMul Δ (BilAlg.toVal _ ξ₁) (BilAlg.toVal _ ξ₂) a + ξ₁ (a * a₂ - a₂ * a) :=
    sum_basis_dual_mul b (BilAlg.toVal _ ξ₁) (FR + Module.evalEquiv k A (a * a₂ - a₂ * a))
  rw [t1, t2, map_sub, map_sub]
  change ξ₁ (a₂ * a) - ξ₁ (a * a₂) + (comulDualMul Δ (BilAlg.toVal _ ξ₁) (BilAlg.toVal _ ξ₂) a +
    (ξ₁ (a * a₂) - ξ₁ (a₂ * a))) = comulDualMul Δ (BilAlg.toVal _ ξ₁) (BilAlg.toVal _ ξ₂) a
  ring

private theorem coboundaryComul_comm_drinfeldR_inl (Δ : A →ₗ[k] A ⊗[k] A) (a : A) :
    coboundaryComul (TensorProduct.comm k _ _ (drinfeldR Δ)) (drinfeldInl Δ a) =
      TensorProduct.map (drinfeldInl Δ) (drinfeldInl Δ) (Δ a) := by
  let b := Module.finBasis k A
  refine sub_eq_zero.mp (eq_zero_of_dualPair2_zero fun Ψ₁ Ψ₂ ↦ ?_)
  rw [map_sub, sub_eq_zero, dualPair2_map_inl]
  let ξ₁ : CoalgDual Δ := BilAlg.ofVal (comulDualMul Δ) (Ψ₁ ∘ₗ drinfeldInl Δ)
  let ξ₂ : CoalgDual Δ := BilAlg.ofVal (comulDualMul Δ) (Ψ₂ ∘ₗ drinfeldInl Δ)
  obtain ⟨a₁, ha₁⟩ := dual_drinfeldInr_decomp Δ Ψ₁
  have hΨ₁_inl : ∀ x : A, Ψ₁ (drinfeldInl Δ x) = ξ₁ x := fun _ ↦ rfl
  have hΨ₂_inl : ∀ x : A, Ψ₂ (drinfeldInl Δ x) = ξ₂ x := fun _ ↦ rfl
  have hdiff : ∀ i,
      Ψ₁ (drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord i)) * drinfeldInl Δ a -
        drinfeldInl Δ a * drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord i))) =
      comulDualMul Δ (BilAlg.toVal _ ξ₁) (b.coord i) a - b.coord i (a₁ * a) := fun i ↦ by
    rw [drinfeldInr_mul_inl, drinfeldInl_mul_inr, map_sub, map_add, map_add, hΨ₁_inl, hΨ₁_inl, ha₁,
      ha₁, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, dual_coadjLeft_apply,
      dual_coadjRight_apply, coregRightDual_apply, coregLeftDual_apply, DualSpaceAlg.ofVal_apply,
      map_sub]
    dsimp [DualSpaceAlg.mul_apply]; ring
  have hmul_inl : ∀ i, Ψ₂ (drinfeldInl Δ (b i) * drinfeldInl Δ a) = ξ₂ (b i * a) :=
    fun i ↦ by rw [← drinfeldInl_mul]; rfl
  rw [drinfeldR_eq_sum_basis Δ b, map_sum]
  simp only [TensorProduct.comm_tmul]
  rw [coboundaryComul_sum_tmul]
  simp only [map_sum, map_add, dualPair2_tmul, hdiff, hΨ₂_inl, ha₁, hmul_inl,
    DualSpaceAlg.ofVal_apply, Finset.sum_add_distrib]
  let FL : Module.Dual k (Module.Dual k A) :=
    Module.evalEquiv k A a ∘ₗ comulDualMul Δ (BilAlg.toVal (comulDualMul Δ) ξ₁)
  have t1 : ∑ i, (comulDualMul Δ (BilAlg.toVal _ ξ₁) (b.coord i) a - b.coord i (a₁ * a)) *
      ξ₂ (b i) = comulDualMul Δ (BilAlg.toVal _ ξ₁) (BilAlg.toVal _ ξ₂) a - ξ₂ (a₁ * a) := by
    have hswap : ∑ i, (comulDualMul Δ (BilAlg.toVal _ ξ₁) (b.coord i) a -
          b.coord i (a₁ * a)) * ξ₂ (b i) =
        ∑ i, (BilAlg.toVal _ ξ₂) (b i) * (FL - Module.evalEquiv k A (a₁ * a)) (b.coord i) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [FL]; ring
    rw [hswap, sum_basis_dual_mul]; rfl
  have t2 : ∑ i, b.coord i a₁ * ξ₂ (b i * a) = ξ₂ (a₁ * a) :=
    sum_basis_coord_mul b a₁ (BilAlg.toVal _ ξ₂ ∘ₗ rightMul k A a)
  rw [t1, t2]
  change comulDualMul Δ (BilAlg.toVal _ ξ₁) (BilAlg.toVal _ ξ₂) a - ξ₂ (a₁ * a) + ξ₂ (a₁ * a) =
    comulDualMul Δ (BilAlg.toVal _ ξ₁) (BilAlg.toVal _ ξ₂) a
  ring

/-- On $A^* \subseteq A \bowtie A^*$, the coboundary comultiplication $\Delta_{\tilde{r}}$
restricts to the dual comultiplication $\bar{\Delta}$ (`mulDualComul Δ`). -/
theorem coboundaryComul_drinfeldR_inr (Δ : A →ₗ[k] A ⊗[k] A) (η : CoalgDual Δ) :
    coboundaryComul (drinfeldR Δ) (drinfeldInr Δ η) =
      TensorProduct.map (drinfeldInr Δ) (drinfeldInr Δ) (mulDualComul Δ η) := by
  let b := Module.finBasis k A
  refine sub_eq_zero.mp (eq_zero_of_dualPair2_zero fun Ψ₁ Ψ₂ ↦ ?_)
  obtain ⟨a₁, ha₁⟩ := dual_drinfeldInr_decomp Δ Ψ₁
  obtain ⟨a₂, ha₂⟩ := dual_drinfeldInr_decomp Δ Ψ₂
  rw [map_sub, sub_eq_zero, dualPair2_map_inr Δ Ψ₁ Ψ₂ ha₁ ha₂]
  let ξ₁ : CoalgDual Δ := BilAlg.ofVal (comulDualMul Δ) (Ψ₁ ∘ₗ drinfeldInl Δ)
  have hΨ₁_inl : ∀ x : A, Ψ₁ (drinfeldInl Δ x) = ξ₁ x := fun _ ↦ rfl
  have hdiff : ∀ i, Ψ₁ (drinfeldInl Δ (b i) * drinfeldInr Δ η -
      drinfeldInr Δ η * drinfeldInl Δ (b i)) = -(ξ₁ * η) (b i) + η (a₁ * b i) := fun i ↦ by
    rw [drinfeldInl_mul_inr, drinfeldInr_mul_inl, map_sub, map_add, map_add, hΨ₁_inl, hΨ₁_inl, ha₁,
      ha₁, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, dual_coadjLeft_apply,
      dual_coadjRight_apply, coregLeftDual_apply, coregRightDual_apply, map_sub]
    ring
  have hmul_inr : ∀ i,
      Ψ₂ (drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord i)) * drinfeldInr Δ η) =
      comulDualMul Δ (b.coord i) (BilAlg.toVal _ η) a₂ :=
    fun i ↦ by rw [← drinfeldInr_mul, ha₂]; rfl
  rw [drinfeldR_eq_sum_basis Δ b, coboundaryComul_sum_tmul]
  simp only [map_sum, map_add, dualPair2_tmul, hdiff, ha₂, hΨ₁_inl, hmul_inr,
    DualSpaceAlg.ofVal_apply, Finset.sum_add_distrib]
  have t1 : ∑ i, (-(ξ₁ * η) (b i) + η (a₁ * b i)) * b.coord i a₂ =
      -(ξ₁ * η) a₂ + η (a₁ * a₂) := by
    have hswap : ∑ i, (-(ξ₁ * η) (b i) + η (a₁ * b i)) * b.coord i a₂ =
        ∑ i, b.coord i a₂ *
          (-BilAlg.toVal _ (ξ₁ * η) + BilAlg.toVal _ η ∘ₗ leftMul k A a₁) (b i) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp; ring
    rw [hswap, sum_basis_coord_mul]; rfl
  let FR : Module.Dual k (Module.Dual k A) :=
    Module.evalEquiv k A a₂ ∘ₗ (comulDualMul Δ).flip (BilAlg.toVal (comulDualMul Δ) η)
  have t2 : ∑ i, ξ₁ (b i) * comulDualMul Δ (b.coord i) (BilAlg.toVal _ η) a₂ = (ξ₁ * η) a₂ :=
    sum_basis_dual_mul b (BilAlg.toVal _ ξ₁) FR
  rw [t1, t2]; ring

private theorem coboundaryComul_comm_drinfeldR_inr (Δ : A →ₗ[k] A ⊗[k] A) (η : CoalgDual Δ) :
    coboundaryComul (TensorProduct.comm k _ _ (drinfeldR Δ)) (drinfeldInr Δ η) =
      TensorProduct.map (drinfeldInr Δ) (drinfeldInr Δ) (mulDualComul Δ η) := by
  let b := Module.finBasis k A
  refine sub_eq_zero.mp (eq_zero_of_dualPair2_zero fun Ψ₁ Ψ₂ ↦ ?_)
  obtain ⟨a₁, ha₁⟩ := dual_drinfeldInr_decomp Δ Ψ₁
  obtain ⟨a₂, ha₂⟩ := dual_drinfeldInr_decomp Δ Ψ₂
  rw [map_sub, sub_eq_zero, dualPair2_map_inr Δ Ψ₁ Ψ₂ ha₁ ha₂]
  let ξ₂ : CoalgDual Δ := BilAlg.ofVal (comulDualMul Δ) (Ψ₂ ∘ₗ drinfeldInl Δ)
  have hΨ₂_inl : ∀ x : A, Ψ₂ (drinfeldInl Δ x) = ξ₂ x := fun _ ↦ rfl
  have hdiff : ∀ i,
      Ψ₁ (drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord i)) * drinfeldInr Δ η -
        drinfeldInr Δ η * drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord i))) =
      comulDualMul Δ (b.coord i) (BilAlg.toVal _ η) a₁ -
        comulDualMul Δ (BilAlg.toVal _ η) (b.coord i) a₁ := fun i ↦ by
    rw [← drinfeldInr_mul, ← drinfeldInr_mul, ← map_sub, ha₁, DualSpaceAlg.sub_apply]; rfl
  have hprod : ∀ i, Ψ₂ (drinfeldInl Δ (b i) * drinfeldInr Δ η) =
      (η * ξ₂) (b i) - (ξ₂ * η) (b i) + η (b i * a₂) := fun i ↦ by
    rw [drinfeldInl_mul_inr, map_add, hΨ₂_inl, ha₂, LinearMap.sub_apply, LinearMap.sub_apply,
      map_sub, dual_coadjLeft_apply, dual_coadjRight_apply, coregLeftDual_apply]
  rw [drinfeldR_eq_sum_basis Δ b, map_sum]
  simp only [TensorProduct.comm_tmul]
  rw [coboundaryComul_sum_tmul]
  simp only [map_sum, map_add, dualPair2_tmul, hdiff, hΨ₂_inl, ha₁, hprod,
    DualSpaceAlg.ofVal_apply, Finset.sum_add_distrib]
  let FR : Module.Dual k (Module.Dual k A) :=
    Module.evalEquiv k A a₁ ∘ₗ (comulDualMul Δ).flip (BilAlg.toVal (comulDualMul Δ) η)
  let FL : Module.Dual k (Module.Dual k A) :=
    Module.evalEquiv k A a₁ ∘ₗ comulDualMul Δ (BilAlg.toVal (comulDualMul Δ) η)
  have t1 : ∑ i, (comulDualMul Δ (b.coord i) (BilAlg.toVal _ η) a₁ -
        comulDualMul Δ (BilAlg.toVal _ η) (b.coord i) a₁) * ξ₂ (b i) =
      (ξ₂ * η) a₁ - (η * ξ₂) a₁ := by
    have hswap : ∑ i, (comulDualMul Δ (b.coord i) (BilAlg.toVal _ η) a₁ -
          comulDualMul Δ (BilAlg.toVal _ η) (b.coord i) a₁) * ξ₂ (b i) =
        ∑ i, (BilAlg.toVal _ ξ₂) (b i) * (FR - FL) (b.coord i) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [FR, FL]; ring
    rw [hswap, sum_basis_dual_mul]; rfl
  have t2 : ∑ i, b.coord i a₁ * ((η * ξ₂) (b i) - (ξ₂ * η) (b i) + η (b i * a₂)) =
      (η * ξ₂) a₁ - (ξ₂ * η) a₁ + η (a₁ * a₂) :=
    sum_basis_coord_mul b a₁
      (BilAlg.toVal _ (η * ξ₂) - BilAlg.toVal _ (ξ₂ * η) + BilAlg.toVal _ η ∘ₗ rightMul k A a₂)
  rw [t1, t2]; ring

/-- In $A \bowtie A^*$, the skew-symmetrized tensor $\tilde{r} - \tau(\tilde{r})$ is invariant:
$\Delta_{\tilde{r} - \tau(\tilde{r})}(d) = 0$ for all $d \in A \bowtie A^*$. -/
theorem coboundaryComul_drinfeldR_sub_comm (Δ : A →ₗ[k] A ⊗[k] A) (d : DrinfeldDouble Δ) :
    coboundaryComul (drinfeldR Δ - TensorProduct.comm k _ _ (drinfeldR Δ)) d = 0 := by
  rw [drinfeldDouble_decomp Δ d, map_add, coboundaryComul_sub, LinearMap.sub_apply,
    LinearMap.sub_apply, coboundaryComul_drinfeldR_inl, coboundaryComul_comm_drinfeldR_inl,
    coboundaryComul_drinfeldR_inr, coboundaryComul_comm_drinfeldR_inr, sub_self, sub_self,
    add_zero]

/-- Anti-Leibniz ring constructor on `DrinfeldDouble Δ` when $(A, \cdot, \Delta)$ is an
anti-Leibniz bialgebra. -/
@[instance_reducible]
noncomputable def drinfeldAntiLeibnizRing {Δ : A →ₗ[k] A ⊗[k] A}
    (hbi : IsAntiLeibnizBialgebra Δ) : AntiLeibnizRing (DrinfeldDouble Δ) where
  toNonUnitalNonAssocRing := DrinfeldDouble.instNonUnitalNonAssocRing
  anti_leibniz := by
    let _ : IsAntiLeibnizMul (comulDualMul Δ) := hbi.1.isAntiLeibnizMul
    have hmp := (isAntiLeibnizBialgebra_iff_isMatchedPair Δ hbi.1).mp hbi
    exact (BilAlg.isAntiLeibniz_iff_mul.mp
      ((isAntiLeibniz_crossedProd_iff _ _ _ _).mpr hmp)).anti_leibniz
/-- Anti-Leibniz algebra constructor on `DrinfeldDouble Δ` when $(A, \cdot, \Delta)$ is an
anti-Leibniz bialgebra. -/
@[instance_reducible]
noncomputable def drinfeldAntiLeibnizAlgebra {Δ : A →ₗ[k] A ⊗[k] A}
    (hbi : IsAntiLeibnizBialgebra Δ) :
    let _ : AntiLeibnizRing (DrinfeldDouble Δ) := drinfeldAntiLeibnizRing hbi
    AntiLeibnizAlgebra k (DrinfeldDouble Δ) :=
  let _ : AntiLeibnizRing (DrinfeldDouble Δ) := drinfeldAntiLeibnizRing hbi
  { toModule := DrinfeldDouble.instModule
    smul_assoc := DrinfeldDouble.instIsScalarTower.smul_assoc
    smul_comm := DrinfeldDouble.instSMulCommClass.smul_comm }
/-- For any finite-dimensional anti-Leibniz bialgebra $(A, \cdot, \Delta)$, $\tilde{r}$
(`drinfeldR Δ`) is a solution of the anti-Leibniz Yang-Baxter equation in $A \bowtie A^*$. -/
theorem isALYBESolution_drinfeldR {Δ : A →ₗ[k] A ⊗[k] A} (hbi : IsAntiLeibnizBialgebra Δ) :
    let _ : AntiLeibnizRing (DrinfeldDouble Δ) := drinfeldAntiLeibnizRing hbi
    let _ : AntiLeibnizAlgebra k (DrinfeldDouble Δ) := drinfeldAntiLeibnizAlgebra hbi
    IsALYBESolution (drinfeldR Δ) := by
  intro _ _; exact alybeBracket_drinfeldR Δ
/-- For any finite-dimensional anti-Leibniz bialgebra $(A, \cdot, \Delta)$,
$\tilde{r} - \tau(\tilde{r})$ is invariant in $A \bowtie A^*$. -/
theorem isInvariantTensor_drinfeldR_sub_comm {Δ : A →ₗ[k] A ⊗[k] A}
    (hbi : IsAntiLeibnizBialgebra Δ) :
    let _ : AntiLeibnizRing (DrinfeldDouble Δ) := drinfeldAntiLeibnizRing hbi
    let _ : AntiLeibnizAlgebra k (DrinfeldDouble Δ) := drinfeldAntiLeibnizAlgebra hbi
    IsInvariantTensor (drinfeldR Δ - TensorProduct.comm k _ _ (drinfeldR Δ)) := by
  intro _ _; exact coboundaryComul_drinfeldR_sub_comm Δ
/-- For any finite-dimensional anti-Leibniz bialgebra $(A, \cdot, \Delta)$, $\tilde{r}$
(`drinfeldR Δ`) is a quasi-triangular $r$-matrix on $A \bowtie A^*$. -/
theorem isQuasiTriangular_drinfeldR {Δ : A →ₗ[k] A ⊗[k] A} (hbi : IsAntiLeibnizBialgebra Δ) :
    let _ : AntiLeibnizRing (DrinfeldDouble Δ) := drinfeldAntiLeibnizRing hbi
    let _ : AntiLeibnizAlgebra k (DrinfeldDouble Δ) := drinfeldAntiLeibnizAlgebra hbi
    IsQuasiTriangular (drinfeldR Δ) := by
  intro _ _; exact ⟨alybeBracket_drinfeldR Δ, coboundaryComul_drinfeldR_sub_comm Δ⟩
/-- For any finite-dimensional anti-Leibniz bialgebra $(A, \cdot, \Delta)$, the Drinfeld double
$(A \bowtie A^*, \ast, \Delta_{\tilde{r}})$ is a coboundary anti-Leibniz bialgebra. -/
theorem isAntiLeibnizBialgebra_drinfeldDouble {Δ : A →ₗ[k] A ⊗[k] A}
    (hbi : IsAntiLeibnizBialgebra Δ) :
    let _ : AntiLeibnizRing (DrinfeldDouble Δ) := drinfeldAntiLeibnizRing hbi
    let _ : AntiLeibnizAlgebra k (DrinfeldDouble Δ) := drinfeldAntiLeibnizAlgebra hbi
    IsAntiLeibnizBialgebra (coboundaryComul (drinfeldR Δ)) := by
  intro _ _; exact (isQuasiTriangular_drinfeldR hbi).isAntiLeibnizBialgebra
section BundledDrinfeldBialgebra
variable [hb : AntiLeibnizBialgebra k A]
/-- Dual anti-Leibniz bialgebra instance on `CoalgDual comul`. -/
noncomputable instance instAntiLeibnizBialgebraCoalgDual :
    AntiLeibnizBialgebra k (CoalgDual (AntiLeibnizCoalgebra.comul (R := k) (A := A))) where
  comul := mulDualComul (AntiLeibnizCoalgebra.comul (R := k) (A := A))
  coalg_anti_leibniz :=
    (isAntiLeibnizBialgebra_dual ⟨hb.coalg_anti_leibniz, hb.bialg_compat₁, hb.bialg_compat₂⟩).1
  bialg_compat₁ :=
    (isAntiLeibnizBialgebra_dual ⟨hb.coalg_anti_leibniz, hb.bialg_compat₁, hb.bialg_compat₂⟩).2.1
  bialg_compat₂ :=
    (isAntiLeibnizBialgebra_dual ⟨hb.coalg_anti_leibniz, hb.bialg_compat₁, hb.bialg_compat₂⟩).2.2
/-- Anti-Leibniz ring instance on `DrinfeldDouble comul`. -/
noncomputable instance instAntiLeibnizRingDrinfeldDouble :
    AntiLeibnizRing (DrinfeldDouble (AntiLeibnizCoalgebra.comul (R := k) (A := A))) :=
  drinfeldAntiLeibnizRing ⟨hb.coalg_anti_leibniz, hb.bialg_compat₁, hb.bialg_compat₂⟩
/-- Anti-Leibniz algebra instance on `DrinfeldDouble comul`. -/
noncomputable instance instAntiLeibnizAlgebraDrinfeldDouble :
    AntiLeibnizAlgebra k (DrinfeldDouble (AntiLeibnizCoalgebra.comul (R := k) (A := A))) :=
  drinfeldAntiLeibnizAlgebra ⟨hb.coalg_anti_leibniz, hb.bialg_compat₁, hb.bialg_compat₂⟩
/-- Canonical quasi-triangular anti-Leibniz bialgebra instance on `DrinfeldDouble comul`. -/
noncomputable instance instAntiLeibnizBialgebraDrinfeldDouble :
    AntiLeibnizBialgebra k (DrinfeldDouble (AntiLeibnizCoalgebra.comul (R := k) (A := A))) where
  comul := coboundaryComul (drinfeldR (AntiLeibnizCoalgebra.comul (R := k) (A := A)))
  coalg_anti_leibniz := (isAntiLeibnizBialgebra_drinfeldDouble
    ⟨hb.coalg_anti_leibniz, hb.bialg_compat₁, hb.bialg_compat₂⟩).1
  bialg_compat₁ := (isAntiLeibnizBialgebra_drinfeldDouble
    ⟨hb.coalg_anti_leibniz, hb.bialg_compat₁, hb.bialg_compat₂⟩).2.1
  bialg_compat₂ := (isAntiLeibnizBialgebra_drinfeldDouble
    ⟨hb.coalg_anti_leibniz, hb.bialg_compat₁, hb.bialg_compat₂⟩).2.2
/-- Left inclusion $\iota_A : A \to A \bowtie A^*$ as an anti-Leibniz bialgebra homomorphism. -/
noncomputable def drinfeldInlBialgHom :
    AntiLeibnizBialgebraHom k A
      (DrinfeldDouble (AntiLeibnizCoalgebra.comul (R := k) (A := A))) where
  toLinearMap := drinfeldInl (AntiLeibnizCoalgebra.comul (R := k) (A := A))
  map_mul' := drinfeldInl_mul (AntiLeibnizCoalgebra.comul (R := k) (A := A))
  map_comul' a := (coboundaryComul_drinfeldR_inl
    (AntiLeibnizCoalgebra.comul (R := k) (A := A)) a).symm
/-- Right inclusion $\iota_{A^*} : A^* \to A \bowtie A^*$ as an anti-Leibniz bialgebra
homomorphism. -/
noncomputable def drinfeldInrBialgHom :
    AntiLeibnizBialgebraHom k
      (CoalgDual (AntiLeibnizCoalgebra.comul (R := k) (A := A)))
      (DrinfeldDouble (AntiLeibnizCoalgebra.comul (R := k) (A := A))) where
  toLinearMap := drinfeldInr (AntiLeibnizCoalgebra.comul (R := k) (A := A))
  map_mul' := drinfeldInr_mul (AntiLeibnizCoalgebra.comul (R := k) (A := A))
  map_comul' η := (coboundaryComul_drinfeldR_inr
    (AntiLeibnizCoalgebra.comul (R := k) (A := A)) η).symm
end BundledDrinfeldBialgebra
end DrinfeldDouble

/-- Explicit $4$-dimensional Drinfeld double of $(\Lambda^2_1, \cdot, \Delta_1)$ over a field $k$,
verifying $\tilde{r} = e_0 \otimes f_0 + e_1 \otimes f_1$, $e_0 \ast e_0 = e_1$,
$f_1 \ast f_1 = f_0$, $e_0 \ast f_1 = f_0$, $f_1 \ast e_0 = e_1$,
$\Delta_{\tilde{r}}(e_0) = e_1 \otimes e_1$, and $\Delta_{\tilde{r}}(f_1) = f_0 \otimes f_0$. -/
theorem lambda21_drinfeldDouble_example (k : Type*) [Field k] :
    let Δ := lambda21Comul (1 : k)
    let b := Lambda21.basis k
    let e₀ : DrinfeldDouble Δ := drinfeldInl Δ (Lambda21.e₀ k)
    let e₁ : DrinfeldDouble Δ := drinfeldInl Δ (Lambda21.e₁ k)
    let f₀ : DrinfeldDouble Δ := drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord 0))
    let f₁ : DrinfeldDouble Δ := drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord 1))
    drinfeldR Δ = e₀ ⊗ₜ[k] f₀ + e₁ ⊗ₜ[k] f₁ ∧
      e₀ * e₀ = e₁ ∧ f₁ * f₁ = f₀ ∧ e₀ * f₁ = f₀ ∧ f₁ * e₀ = e₁ ∧
      coboundaryComul (drinfeldR Δ) e₀ = e₁ ⊗ₜ[k] e₁ ∧
      coboundaryComul (drinfeldR Δ) f₁ = f₀ ⊗ₜ[k] f₀ := by
  intro Δ b e₀ e₁ f₀ f₁
  have hb0 : b 0 = Lambda21.e₀ k := (BilAlg.toVal (lambda21Bil k)).injective <|
    Prod.ext (by change (Pi.basisFun k (Fin 2) 0) 0 = 1; simp)
      (by change (Pi.basisFun k (Fin 2) 0) 1 = 0; simp)
  have hb1 : b 1 = Lambda21.e₁ k := (BilAlg.toVal (lambda21Bil k)).injective <|
    Prod.ext (by change (Pi.basisFun k (Fin 2) 1) 0 = 0; simp)
      (by change (Pi.basisFun k (Fin 2) 1) 1 = 1; simp)
  have hx_decomp : ∀ x : Lambda21 k,
      x = (BilAlg.toVal (lambda21Bil k) x).1 • b 0 + (BilAlg.toVal (lambda21Bil k) x).2 • b 1 :=
    fun x ↦ (BilAlg.toVal (lambda21Bil k)).injective <| by
      rw [hb0, hb1]
      exact Prod.ext
        (by
          simp only [map_add, map_smul, smul_eq_mul, Prod.fst_add, Prod.smul_fst]
          change _ = _ * 1 + _ * 0; ring)
        (by
          simp only [map_add, map_smul, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
          change _ = _ * 0 + _ * 1; ring)
  have hcoord0 : ∀ x : Lambda21 k, b.coord 0 x = (BilAlg.toVal (lambda21Bil k) x).1 := fun x ↦ by
    conv_lhs => rw [hx_decomp x]; simp [map_add, map_smul]
  have hcoord1 : ∀ x : Lambda21 k, b.coord 1 x = (BilAlg.toVal (lambda21Bil k) x).2 := fun x ↦ by
    conv_lhs => rw [hx_decomp x]; simp [map_add, map_smul]
  have hΔx : ∀ x : Lambda21 k,
      Δ x = (BilAlg.toVal (lambda21Bil k) x).1 • (Lambda21.e₁ k ⊗ₜ[k] Lambda21.e₁ k) :=
    fun x ↦ by simp [Δ, lambda21Comul_apply]; rfl
  have hr : drinfeldR Δ = e₀ ⊗ₜ[k] f₀ + e₁ ⊗ₜ[k] f₁ := by
    rw [drinfeldR_eq_sum_basis Δ b, Fin.sum_univ_two, hb0, hb1]
  let ξ₀ : CoalgDual Δ := BilAlg.ofVal (comulDualMul Δ) (b.coord 0)
  let ξ₁ : CoalgDual Δ := BilAlg.ofVal (comulDualMul Δ) (b.coord 1)
  have he₀1 : (BilAlg.toVal (lambda21Bil k) (Lambda21.e₀ k)).1 = 1 := rfl
  have he₁1 : (BilAlg.toVal (lambda21Bil k) (Lambda21.e₁ k)).1 = 0 := rfl
  have he₁2 : (BilAlg.toVal (lambda21Bil k) (Lambda21.e₁ k)).2 = 1 := rfl
  have hcoord0_e₀ : b.coord 0 (Lambda21.e₀ k) = 1 := by rw [hcoord0]; exact he₀1
  have hf₁₁ : ξ₁ * ξ₁ = ξ₀ := DualSpaceAlg.ext fun x ↦ by
    simp [ξ₀, ξ₁, DualSpaceAlg.mul_apply, hΔx, map_smul, hcoord0, hcoord1, he₁2]
  have hf₀_mul : ∀ η : CoalgDual Δ, ξ₀ * η = 0 := fun η ↦ DualSpaceAlg.ext fun x ↦ by
    simp [ξ₀, DualSpaceAlg.mul_apply, hΔx, map_smul, hcoord0, he₁1]
  have hmul_f₀ : ∀ η : CoalgDual Δ, η * ξ₀ = 0 := fun η ↦ DualSpaceAlg.ext fun x ↦ by
    simp [ξ₀, DualSpaceAlg.mul_apply, hΔx, map_smul, hcoord0, he₁1]
  have he₀e₀ : e₀ * e₀ = e₁ := by rw [← drinfeldInl_mul, Lambda21.e₀_mul_e₀]
  have hf₁f₁ : f₁ * f₁ = f₀ := by rw [← drinfeldInr_mul, hf₁₁]
  have hcoadj_diff : ∀ a : Lambda21 k,
      (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ)) ξ₁ a = 0 := fun a ↦ by
    refine eq_of_forall_dualSpace_eq (comulDualMul Δ) fun η ↦ ?_
    have hcomm : ξ₁ * η = η * ξ₁ := DualSpaceAlg.ext fun x ↦ by
      simp [ξ₁, DualSpaceAlg.mul_apply, hΔx, map_smul, mul_comm]
    simp [LinearMap.sub_apply, map_sub, dual_coadjLeft_apply, dual_coadjRight_apply, hcomm]
  have hcoregR : ∀ a : Lambda21 k, coregRightDual (comulDualMul Δ) a ξ₁ = 0 := fun a ↦
    DualSpaceAlg.ext fun x ↦ by
      have hcomm : a * x = x * a := (BilAlg.toVal (lambda21Bil k)).injective <|
        Prod.ext rfl (mul_comm _ _)
      simp [coregRightDual_apply, hcomm]
  have he₀f₁ : e₀ * f₁ = f₀ := by
    change drinfeldInl Δ (Lambda21.e₀ k) * drinfeldInr Δ ξ₁ = drinfeldInr Δ ξ₀
    rw [drinfeldInl_mul_inr, hcoadj_diff, map_zero, zero_add]
    refine congrArg (drinfeldInr Δ) (DualSpaceAlg.ext fun x ↦ ?_)
    have hprod : (BilAlg.toVal (lambda21Bil k) (Lambda21.e₀ k * x)).2 =
        (BilAlg.toVal (lambda21Bil k) x).1 := by
      change (1 : k) * (BilAlg.toVal (lambda21Bil k) x).1 = _; ring
    simp only [ξ₀, ξ₁, coregLeftDual_apply, DualSpaceAlg.ofVal_apply, hcoord0, hcoord1]
    exact hprod
  have hf₁e₀ : f₁ * e₀ = e₁ := by
    change drinfeldInr Δ ξ₁ * drinfeldInl Δ (Lambda21.e₀ k) = drinfeldInl Δ (Lambda21.e₁ k)
    rw [drinfeldInr_mul_inl, hcoregR, map_zero, add_zero]
    refine congrArg (drinfeldInl Δ) (eq_of_forall_dualSpace_eq (comulDualMul Δ) fun η ↦ ?_)
    rw [dual_coadjLeft_apply]
    have hη : η = η (Lambda21.e₀ k) • ξ₀ + η (Lambda21.e₁ k) • ξ₁ := DualSpaceAlg.ext fun x ↦ by
      conv_lhs => rw [hx_decomp x]; rw [hb0, hb1]
      simp only [ξ₀, ξ₁, map_add, map_smul, smul_eq_mul, DualSpaceAlg.add_apply,
        DualSpaceAlg.smul_apply, DualSpaceAlg.ofVal_apply, hcoord0, hcoord1]; ring
    conv_lhs => rw [hη]
    simp [ξ₀, mul_add, mul_smul_comm, hmul_f₀, hf₁₁, hcoord0_e₀]
  have hΔe₀ : coboundaryComul (drinfeldR Δ) e₀ = e₁ ⊗ₜ[k] e₁ := by
    rw [coboundaryComul_drinfeldR_inl]; simp [e₁, hΔx, he₀1]
  have hΔf₁ : coboundaryComul (drinfeldR Δ) f₁ = f₀ ⊗ₜ[k] f₀ := by
    have he₁f₁ : e₁ * f₁ = 0 := by
      change drinfeldInl Δ (Lambda21.e₁ k) * drinfeldInr Δ ξ₁ = 0
      rw [drinfeldInl_mul_inr, hcoadj_diff, map_zero, zero_add]
      have h0 : coregLeftDual (comulDualMul Δ) (Lambda21.e₁ k) ξ₁ = 0 :=
        DualSpaceAlg.ext fun x ↦ by simp [coregLeftDual_apply]
      rw [h0, map_zero]
    have hf₁e₁ : f₁ * e₁ = 0 := by
      change drinfeldInr Δ ξ₁ * drinfeldInl Δ (Lambda21.e₁ k) = 0
      rw [drinfeldInr_mul_inl, hcoregR, map_zero, add_zero]
      have h0 : coadjLeft (comulDualMul Δ) ξ₁ (Lambda21.e₁ k) = 0 :=
        eq_of_forall_dualSpace_eq (comulDualMul Δ) fun η ↦ by
          simp [dual_coadjLeft_apply, DualSpaceAlg.mul_apply, hΔx, he₁1]
      rw [h0, map_zero]
    have hf₀f₁ : f₀ * f₁ = 0 := by rw [← drinfeldInr_mul, hf₀_mul, map_zero]
    rw [hr, coboundaryComul_add, LinearMap.add_apply, coboundaryComul_tmul, coboundaryComul_tmul,
      he₀f₁, hf₁e₀, hf₀f₁, he₁f₁, hf₁e₁, hf₁f₁]
    simp only [sub_self, TensorProduct.tmul_zero, TensorProduct.zero_tmul, TensorProduct.sub_tmul,
      add_zero, zero_add]
    abel
  exact ⟨hr, he₀e₀, hf₁f₁, he₀f₁, hf₁e₀, hΔe₀, hΔf₁⟩
end Papers.arxiv_2412_20028
