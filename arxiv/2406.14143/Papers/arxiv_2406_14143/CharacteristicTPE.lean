module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Kirisits, Kemal Raik, Otmar
   Scherzer, Christina Strohmenger, Jikai Yan, "Using the Transport of Intensity and the
   Transport of Phase Equation for Phase Retrieval", arXiv:2406.14143,
   https://arxiv.org/abs/2406.14143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.ExistUnique
public import Papers.arxiv_2406_14143.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Papers.arxiv_2406_14143.Derivation

/-!
# Method of Characteristics for the Transport of Phase Equation

Formalization of the general characteristic ODE theory in Section 4.1 of
`arXiv:2406.14143`:

1. **First-order PDE Hamiltonian & noncharacteristic condition**: `tpeHamiltonian`
   $F(p, q, r, s, x, y, z) = 2 k r - (p^2 + q^2) + \hat{I}(x, y, z)$, equivalence with
   `SolvesTPEAt` (`tpeHamiltonian_eq_zero_iff_solvesTPEAt`), and $\partial_r F = 2 k \neq 0$
   (`deriv_r_tpeHamiltonian`).
2. **Characteristic ODE system & compatibility initial data**: `IsTPECharacteristic` and
   `IsTPECharacteristicInitial`, third-order expanded derivatives $-\hat{I}_x, -\hat{I}_y,
   -\hat{I}_z$ (`neg_partialXY_zero_intensityHat_eq`, `neg_partialXY_one_intensityHat_eq`,
   `neg_derivZ_intensityHat_eq`), Hamiltonian conservation
   `tpeHamiltonian_const_along_characteristic`, lifting of $C^2$ TPE solutions
   (`characteristic_of_solvesTPE`), and local existence of characteristic solutions via
   Picard–Lindelöf (`exists_local_characteristic_solution`).

## Main declarations

* `Papers.arxiv_2406_14143.joinXY`, `Papers.arxiv_2406_14143.tpeHamiltonian`,
  `Papers.arxiv_2406_14143.tpeHamiltonian_eq_zero_iff_solvesTPEAt`,
  `Papers.arxiv_2406_14143.deriv_r_tpeHamiltonian`
* `Papers.arxiv_2406_14143.IsTPECharacteristic`,
  `Papers.arxiv_2406_14143.IsTPECharacteristicInitial`,
  `Papers.arxiv_2406_14143.tpeHamiltonian_at_zero_eq_zero`
* `Papers.arxiv_2406_14143.neg_partialXY_zero_intensityHat_eq`,
  `Papers.arxiv_2406_14143.neg_partialXY_one_intensityHat_eq`,
  `Papers.arxiv_2406_14143.neg_derivZ_intensityHat_eq`
* `Papers.arxiv_2406_14143.tpeHamiltonian_const_along_characteristic`,
  `Papers.arxiv_2406_14143.characteristic_of_solvesTPE`,
  `Papers.arxiv_2406_14143.exists_local_characteristic_solution`

## Source correspondence

- `\label{eq:characTPE}`, `\label{eq:defFcharact}`: `tpeHamiltonian`,
  `tpeHamiltonian_eq_zero_iff_solvesTPEAt`, `deriv_r_tpeHamiltonian`
- `\label{eq:characteristic equations}`: `IsTPECharacteristic`, `IsTPECharacteristicInitial`,
  `neg_partialXY_zero_intensityHat_eq`, `neg_partialXY_one_intensityHat_eq`,
  `neg_derivZ_intensityHat_eq`, `tpeHamiltonian_const_along_characteristic`,
  `characteristic_of_solvesTPE`, `exists_local_characteristic_solution`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_14143

open InnerProductSpace Laplacian Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Transverse Pair Embedding, Hamiltonian, and Noncharacteristic Condition -/

section Hamiltonian

/-- Embeds two real coordinates `(x, y)` into `EuclideanSpace ℝ (Fin 2)`. -/
def joinXY (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

theorem joinXY_def (x y : ℝ) :
    joinXY x y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] := rfl

@[simp, grind =]
theorem joinXY_apply_zero (x y : ℝ) : joinXY x y 0 = x := rfl

@[simp, grind =]
theorem joinXY_apply_one (x y : ℝ) : joinXY x y 1 = y := rfl

@[simp]
theorem joinXY_split (v : EuclideanSpace ℝ (Fin 2)) : joinXY (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> rfl

theorem norm_sq_joinXY (x y : ℝ) : ‖joinXY x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

theorem contDiff_joinXY {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ joinXY p.1 p.2) := by
  let L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 (1 : ℝ))
  have hfun : (fun p : ℝ × ℝ ↦ joinXY p.1 p.2) = L := by
    ext p i
    fin_cases i <;> simp [L, EuclideanSpace.single]
  rw [hfun]
  exact L.contDiff

/-- First-order nonlinear PDE symbol for the TPE:
$$F(p, q, r, s, x, y, z) = 2 k r - (p^2 + q^2) + \hat{I}(x, y, z).$$ -/
def tpeHamiltonian (k : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (p q r _s x y z : ℝ) : ℝ :=
  2 * k * r - (p ^ 2 + q ^ 2) + intensityHat I (joinXY x y) z

theorem tpeHamiltonian_def (k : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (p q r s x y z : ℝ) :
    tpeHamiltonian k I p q r s x y z =
      2 * k * r - (p ^ 2 + q ^ 2) + intensityHat I (joinXY x y) z := rfl

/-- Pointwise equivalence between `SolvesTPEAt` and the vanishing of `tpeHamiltonian`
evaluated on $(\phi_x, \phi_y, \phi_z, \phi, x, y, z)$. -/
theorem tpeHamiltonian_eq_zero_iff_solvesTPEAt (k : ℝ)
    (I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    tpeHamiltonian k I (partialXY 0 (fun y ↦ φ y z) v) (partialXY 1 (fun y ↦ φ y z) v)
      (derivZ φ v z) (φ v z) (v 0) (v 1) z = 0 ↔
      SolvesTPEAt k I φ v z := by
  have hgrad : ‖∇ (fun y ↦ φ y z) v‖ ^ 2 =
      partialXY 0 (fun y ↦ φ y z) v ^ 2 + partialXY 1 (fun y ↦ φ y z) v ^ 2 := by
    have hsum := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_inner_left (∇ (fun y ↦ φ y z) v)
    rw [Fin.sum_univ_two] at hsum
    simpa [EuclideanSpace.basisFun_apply, inner_gradient_left, partialXY_apply] using hsum.symm
  rw [tpeHamiltonian_def, solvesTPEAt_iff, joinXY_split, hgrad]
  constructor <;> intro h <;> linarith

/-- Noncharacteristic derivative $\frac{\partial F}{\partial r} = 2 k$ of `tpeHamiltonian`. -/
theorem deriv_r_tpeHamiltonian (k : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (p q r₀ s x y z : ℝ) :
    deriv (fun r ↦ tpeHamiltonian k I p q r s x y z) r₀ = 2 * k := by
  let c := -(p ^ 2 + q ^ 2) + intensityHat I (joinXY x y) z
  have hfun : (fun r ↦ tpeHamiltonian k I p q r s x y z) = fun r ↦ (2 * k) * r + c := by
    ext r
    rw [tpeHamiltonian_def]
    dsimp [c]
    ring
  rw [hfun]
  exact (((hasDerivAt_id r₀).const_mul (2 * k)).add_const c).deriv.trans (mul_one _)

end Hamiltonian

/-! ### 2. Characteristic ODE System, Initial Conditions, and Expanded Derivatives -/

section CharacteristicEquations

/-- Seven-component characteristic ODE system for the TPE
on an interval `J : Set ℝ`. -/
def IsTPECharacteristic (k : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (J : Set ℝ)
    (x y z s p q r : ℝ → ℝ) : Prop :=
  ∀ τ ∈ J,
    HasDerivAt x (-2 * p τ) τ ∧
    HasDerivAt y (-2 * q τ) τ ∧
    HasDerivAt z (2 * k) τ ∧
    HasDerivAt s (-2 * p τ ^ 2 - 2 * q τ ^ 2 + 2 * k * r τ) τ ∧
    HasDerivAt p (-partialXY 0 (fun v ↦ intensityHat I v (z τ)) (joinXY (x τ) (y τ))) τ ∧
    HasDerivAt q (-partialXY 1 (fun v ↦ intensityHat I v (z τ)) (joinXY (x τ) (y τ))) τ ∧
    HasDerivAt r (-derivZ (intensityHat I) (joinXY (x τ) (y τ)) (z τ)) τ

/-- Compatibility initial conditions at $\tau = 0$ for the characteristic ODE system starting at
$(x_0, y_0, 0)$ with Cauchy data $\phi(\vx, 0) = g(\vx)$. -/
def IsTPECharacteristicInitial (k : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ y₀ : ℝ) (x y z s p q r : ℝ → ℝ) : Prop :=
  x 0 = x₀ ∧ y 0 = y₀ ∧ z 0 = 0 ∧
  s 0 = g (joinXY x₀ y₀) ∧
  p 0 = partialXY 0 g (joinXY x₀ y₀) ∧
  q 0 = partialXY 1 g (joinXY x₀ y₀) ∧
  r 0 = (p 0 ^ 2 + q 0 ^ 2 - intensityHat I (joinXY x₀ y₀) 0) / (2 * k)

theorem isTPECharacteristicInitial_iff (k : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ y₀ : ℝ) (x y z s p q r : ℝ → ℝ) :
    IsTPECharacteristicInitial k I g x₀ y₀ x y z s p q r ↔
      x 0 = x₀ ∧ y 0 = y₀ ∧ z 0 = 0 ∧
      s 0 = g (joinXY x₀ y₀) ∧
      p 0 = partialXY 0 g (joinXY x₀ y₀) ∧
      q 0 = partialXY 1 g (joinXY x₀ y₀) ∧
      r 0 = (p 0 ^ 2 + q 0 ^ 2 - intensityHat I (joinXY x₀ y₀) 0) / (2 * k) :=
  Iff.rfl

/-- Compatibility of `r 0` ensures $F(p(0), q(0), r(0), s(0), x(0), y(0), z(0)) = 0$ whenever
`k ≠ 0`. -/
theorem tpeHamiltonian_at_zero_eq_zero {k x₀ y₀ : ℝ} (hk : k ≠ 0)
    {I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x y z s p q r : ℝ → ℝ}
    (hinit : IsTPECharacteristicInitial k I g x₀ y₀ x y z s p q r) :
    tpeHamiltonian k I (p 0) (q 0) (r 0) (s 0) (x 0) (y 0) (z 0) = 0 := by
  rcases hinit with ⟨hx0, hy0, hz0, _, _, _, hr0⟩
  rw [tpeHamiltonian_def, hx0, hy0, hz0, hr0]
  have h2k : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk
  field_simp [h2k]
  ring

private lemma contDiffAt_sliceXY {I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {n : WithTop ℕ∞}
    {v : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hI : ContDiffAt ℝ n (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ I q.1 q.2) (v, z)) :
    ContDiffAt ℝ n (fun y ↦ I y z) v :=
  hI.comp v (contDiffAt_id.prodMk contDiffAt_const)

private lemma contDiffAt_sliceZ {I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {n : WithTop ℕ∞}
    {v : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hI : ContDiffAt ℝ n (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ I q.1 q.2) (v, z)) :
    ContDiffAt ℝ n (I v) z :=
  hI.comp z (contDiffAt_const.prodMk contDiffAt_id)

private lemma hasFDerivAt_sliceXY {G : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hG : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G u.1 u.2) (v, z)) :
    HasFDerivAt (fun w ↦ G w z)
      ((fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G u.1 u.2) (v, z)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) v := by
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w, z))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) v :=
    (hasFDerivAt_id v).prodMk (hasFDerivAt_const z v)
  exact hG.hasFDerivAt.comp v h1

private lemma hasDerivAt_sliceZ {G : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hG : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G u.1 u.2) (v, z)) :
    HasDerivAt (G v)
      (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G u.1 u.2) (v, z) (0, 1)) z := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (v, s)) (0, (1 : ℝ)) z :=
    (hasDerivAt_const z v).prodMk (hasDerivAt_id z)
  exact hG.hasFDerivAt.comp_hasDerivAt z h1

private lemma hasDerivAt_prodMk {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {f : ℝ → α} {g : ℝ → β} {v : α} {w : β} {t : ℝ}
    (hf : HasDerivAt f v t) (hg : HasDerivAt g w t) :
    HasDerivAt (fun s ↦ (f s, g s)) (v, w) t := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private lemma hasDerivAt_fst_comp {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {f : ℝ → α × β} {v : α × β} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun x ↦ (f x).1) v.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (E := α) (F := β)).comp_hasDerivAt t hf

private lemma hasDerivAt_snd_comp {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {f : ℝ → α × β} {v : α × β} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun x ↦ (f x).2) v.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (E := α) (F := β)).comp_hasDerivAt t hf

private lemma differentiableAt_div_fun {N D : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hN : DifferentiableAt ℝ N v) (hD : DifferentiableAt ℝ D v) (hD0 : D v ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ N y / D y) v := by
  have hdiv_eq : (fun y ↦ N y / D y) = fun y ↦ N y * (D y)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
  rw [hdiv_eq]
  exact hN.mul (hD.inv hD0)

private lemma partialXY_sq {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} (i : Fin 2) (hg : DifferentiableAt ℝ g v) :
    partialXY i (fun y ↦ g y ^ 2) v = 2 * g v * partialXY i g v := by
  simp only [sq, partialXY_fun_mul i hg hg]
  ring

private lemma partialXY_div {N D : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} (i : Fin 2)
    (hN : DifferentiableAt ℝ N v) (hD : DifferentiableAt ℝ D v) (hD0 : D v ≠ 0) :
    partialXY i (fun y ↦ N y / D y) v =
      (partialXY i N v * D v - N v * partialXY i D v) / D v ^ 2 := by
  have hinv : HasFDerivAt (fun y ↦ (D y)⁻¹) (-(D v ^ 2)⁻¹ • fderiv ℝ D v) v :=
    (hasDerivAt_inv hD0).comp_hasFDerivAt v hD.hasFDerivAt
  have hmul : HasFDerivAt (fun y ↦ N y * (D y)⁻¹)
      (N v • (-(D v ^ 2)⁻¹ • fderiv ℝ D v) + (D v)⁻¹ • fderiv ℝ N v) v :=
    hN.hasFDerivAt.mul hinv
  have hdiv_eq : (fun y ↦ N y / D y) = fun y ↦ N y * (D y)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
  rw [partialXY_apply, hdiv_eq, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← partialXY_apply]
  field_simp [hD0]
  ring

/-- Expanded third-order formula for $-\hat{I}_x$ when
$I > 0$ is $C^3$:
$$-\hat{I}_x = -\frac{(I_x^2 + I_y^2)I_x}{2I^3} + \frac{I_{xx}I_x + I_{yx}I_y}{2I^2} +
\frac{I_x(I_{xx} + I_{yy})}{2I^2} - \frac{I_{xxx} + I_{yyx}}{2I}.$$ -/
theorem neg_partialXY_zero_intensityHat_eq {I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hIpos : 0 < I v z)
    (hI : ContDiffAt ℝ 3 (fun y ↦ I y z) v) :
    let f := fun y ↦ I y z;
    let fx := partialXY 0 f;
    let fy := partialXY 1 f;
    let fxx := partialXY 0 fx;
    let fyx := partialXY 0 fy;
    let fyy := partialXY 1 fy;
    -partialXY 0 (fun y ↦ intensityHat I y z) v =
      -((fx v ^ 2 + fy v ^ 2) * fx v) / (2 * f v ^ 3) +
        (fxx v * fx v + fyx v * fy v) / (2 * f v ^ 2) +
        (fx v * (fxx v + fyy v)) / (2 * f v ^ 2) -
        (partialXY 0 fxx v + partialXY 0 fyy v) / (2 * f v) := by
  intro f fx fy fxx fyx fyy
  have hf_cont : ContinuousAt f v := hI.continuousAt
  have hpos_ev : ∀ᶠ y in 𝓝 v, 0 < f y := hf_cont.eventually (Ioi_mem_nhds hIpos)
  have hc2_ev : ∀ᶠ y in 𝓝 v, ContDiffAt ℝ 2 f y :=
    (hI.eventually (by simp)).mono fun _ hy ↦ hy.of_le (by norm_num)
  have hev : (fun y ↦ intensityHat I y z) =ᶠ[𝓝 v]
      fun y ↦ (fxx y + fyy y) / (2 * f y) - (fx y ^ 2 + fy y ^ 2) / (4 * f y ^ 2) := by
    filter_upwards [hpos_ev, hc2_ev] with y hypos hyc2
    rw [intensityHat_eq_laplacian_sub_sq_grad hypos hyc2, laplacian_eq_sum_partialXY hyc2]
    have hgrad : ‖∇ f y‖ ^ 2 = fx y ^ 2 + fy y ^ 2 := by
      have hsum := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_inner_left (∇ f y)
      rw [Fin.sum_univ_two] at hsum
      simpa [EuclideanSpace.basisFun_apply, inner_gradient_left, partialXY_apply, fx, fy]
        using hsum.symm
    rw [hgrad]
  have hfx_c2 : ContDiffAt ℝ 2 fx v := contDiffAt_partialXY hI (m := 2) (by norm_num) 0
  have hfy_c2 : ContDiffAt ℝ 2 fy v := contDiffAt_partialXY hI (m := 2) (by norm_num) 1
  have hf_d : DifferentiableAt ℝ f v := hI.differentiableAt (by norm_num)
  have hfx_d : DifferentiableAt ℝ fx v := hfx_c2.differentiableAt (by norm_num)
  have hfy_d : DifferentiableAt ℝ fy v := hfy_c2.differentiableAt (by norm_num)
  have hfxx_d : DifferentiableAt ℝ fxx v :=
    (contDiffAt_partialXY hfx_c2 (m := 1) (by norm_num) 0).differentiableAt (by norm_num)
  have hfyy_d : DifferentiableAt ℝ fyy v :=
    (contDiffAt_partialXY hfy_c2 (m := 1) (by norm_num) 1).differentiableAt (by norm_num)
  have hf0 : f v ≠ 0 := hIpos.ne'
  have hf2_ne : 2 * f v ≠ 0 := mul_ne_zero two_ne_zero hf0
  have hf4_ne : 4 * f v ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hf0)
  have hd1 : DifferentiableAt ℝ (fun y ↦ (fxx y + fyy y) / (2 * f y)) v :=
    differentiableAt_div_fun (hfxx_d.add hfyy_d) (hf_d.const_mul 2) hf2_ne
  have hd2 : DifferentiableAt ℝ (fun y ↦ (fx y ^ 2 + fy y ^ 2) / (4 * f y ^ 2)) v :=
    differentiableAt_div_fun ((hfx_d.pow 2).add (hfy_d.pow 2)) ((hf_d.pow 2).const_mul 4) hf4_ne
  rw [partialXY_congr_nhds 0 hev, partialXY_sub 0 hd1 hd2,
    partialXY_div (N := fun y ↦ fxx y + fyy y) (D := fun y ↦ 2 * f y)
      0 (hfxx_d.add hfyy_d) (hf_d.const_mul 2) hf2_ne,
    partialXY_div (N := fun y ↦ fx y ^ 2 + fy y ^ 2) (D := fun y ↦ 4 * f y ^ 2)
      0 ((hfx_d.pow 2).add (hfy_d.pow 2)) ((hf_d.pow 2).const_mul 4) hf4_ne,
    partialXY_add 0 hfxx_d hfyy_d,
    partialXY_fun_mul 0 (differentiableAt_const (2 : ℝ)) hf_d,
    partialXY_add (f := fun y ↦ fx y ^ 2) (g := fun y ↦ fy y ^ 2)
      0 (hfx_d.pow 2) (hfy_d.pow 2),
    partialXY_sq 0 hfx_d, partialXY_sq 0 hfy_d,
    partialXY_fun_mul (g := fun y ↦ f y ^ 2) 0 (differentiableAt_const (4 : ℝ)) (hf_d.pow 2),
    partialXY_sq 0 hf_d]
  simp only [partialXY_const]
  dsimp [fx, fy, fxx, fyx, fyy]
  field_simp [hf0]
  ring

/-- Expanded third-order formula for $-\hat{I}_y$ when
$I > 0$ is $C^3$:
$$-\hat{I}_y = -\frac{(I_x^2 + I_y^2)I_y}{2I^3} + \frac{I_{xy}I_x + I_{yy}I_y}{2I^2} +
\frac{I_y(I_{xx} + I_{yy})}{2I^2} - \frac{I_{xxy} + I_{yyy}}{2I}.$$ -/
theorem neg_partialXY_one_intensityHat_eq {I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hIpos : 0 < I v z)
    (hI : ContDiffAt ℝ 3 (fun y ↦ I y z) v) :
    let f := fun y ↦ I y z;
    let fx := partialXY 0 f;
    let fy := partialXY 1 f;
    let fxx := partialXY 0 fx;
    let fxy := partialXY 1 fx;
    let fyy := partialXY 1 fy;
    -partialXY 1 (fun y ↦ intensityHat I y z) v =
      -((fx v ^ 2 + fy v ^ 2) * fy v) / (2 * f v ^ 3) +
        (fxy v * fx v + fyy v * fy v) / (2 * f v ^ 2) +
        (fy v * (fxx v + fyy v)) / (2 * f v ^ 2) -
        (partialXY 1 fxx v + partialXY 1 fyy v) / (2 * f v) := by
  intro f fx fy fxx fxy fyy
  have hf_cont : ContinuousAt f v := hI.continuousAt
  have hpos_ev : ∀ᶠ y in 𝓝 v, 0 < f y := hf_cont.eventually (Ioi_mem_nhds hIpos)
  have hc2_ev : ∀ᶠ y in 𝓝 v, ContDiffAt ℝ 2 f y :=
    (hI.eventually (by simp)).mono fun _ hy ↦ hy.of_le (by norm_num)
  have hev : (fun y ↦ intensityHat I y z) =ᶠ[𝓝 v]
      fun y ↦ (fxx y + fyy y) / (2 * f y) - (fx y ^ 2 + fy y ^ 2) / (4 * f y ^ 2) := by
    filter_upwards [hpos_ev, hc2_ev] with y hypos hyc2
    rw [intensityHat_eq_laplacian_sub_sq_grad hypos hyc2, laplacian_eq_sum_partialXY hyc2]
    have hgrad : ‖∇ f y‖ ^ 2 = fx y ^ 2 + fy y ^ 2 := by
      have hsum := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_inner_left (∇ f y)
      rw [Fin.sum_univ_two] at hsum
      simpa [EuclideanSpace.basisFun_apply, inner_gradient_left, partialXY_apply, fx, fy]
        using hsum.symm
    rw [hgrad]
  have hfx_c2 : ContDiffAt ℝ 2 fx v := contDiffAt_partialXY hI (m := 2) (by norm_num) 0
  have hfy_c2 : ContDiffAt ℝ 2 fy v := contDiffAt_partialXY hI (m := 2) (by norm_num) 1
  have hf_d : DifferentiableAt ℝ f v := hI.differentiableAt (by norm_num)
  have hfx_d : DifferentiableAt ℝ fx v := hfx_c2.differentiableAt (by norm_num)
  have hfy_d : DifferentiableAt ℝ fy v := hfy_c2.differentiableAt (by norm_num)
  have hfxx_d : DifferentiableAt ℝ fxx v :=
    (contDiffAt_partialXY hfx_c2 (m := 1) (by norm_num) 0).differentiableAt (by norm_num)
  have hfyy_d : DifferentiableAt ℝ fyy v :=
    (contDiffAt_partialXY hfy_c2 (m := 1) (by norm_num) 1).differentiableAt (by norm_num)
  have hf0 : f v ≠ 0 := hIpos.ne'
  have hf2_ne : 2 * f v ≠ 0 := mul_ne_zero two_ne_zero hf0
  have hf4_ne : 4 * f v ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hf0)
  have hd1 : DifferentiableAt ℝ (fun y ↦ (fxx y + fyy y) / (2 * f y)) v :=
    differentiableAt_div_fun (hfxx_d.add hfyy_d) (hf_d.const_mul 2) hf2_ne
  have hd2 : DifferentiableAt ℝ (fun y ↦ (fx y ^ 2 + fy y ^ 2) / (4 * f y ^ 2)) v :=
    differentiableAt_div_fun ((hfx_d.pow 2).add (hfy_d.pow 2)) ((hf_d.pow 2).const_mul 4) hf4_ne
  rw [partialXY_congr_nhds 1 hev, partialXY_sub 1 hd1 hd2,
    partialXY_div (N := fun y ↦ fxx y + fyy y) (D := fun y ↦ 2 * f y)
      1 (hfxx_d.add hfyy_d) (hf_d.const_mul 2) hf2_ne,
    partialXY_div (N := fun y ↦ fx y ^ 2 + fy y ^ 2) (D := fun y ↦ 4 * f y ^ 2)
      1 ((hfx_d.pow 2).add (hfy_d.pow 2)) ((hf_d.pow 2).const_mul 4) hf4_ne,
    partialXY_add 1 hfxx_d hfyy_d,
    partialXY_fun_mul 1 (differentiableAt_const (2 : ℝ)) hf_d,
    partialXY_add (f := fun y ↦ fx y ^ 2) (g := fun y ↦ fy y ^ 2)
      1 (hfx_d.pow 2) (hfy_d.pow 2),
    partialXY_sq 1 hfx_d, partialXY_sq 1 hfy_d,
    partialXY_fun_mul (g := fun y ↦ f y ^ 2) 1 (differentiableAt_const (4 : ℝ)) (hf_d.pow 2),
    partialXY_sq 1 hf_d]
  simp only [partialXY_const]
  dsimp [fx, fy, fxx, fxy, fyy]
  field_simp [hf0]
  ring

/-- Expanded third-order formula for $-\hat{I}_z$ when
$I > 0$ is $C^3$ in $(\vx, z)$:
$$-\hat{I}_z = -\frac{I_z(I_x^2 + I_y^2)}{2I^3} + \frac{I_x I_{xz} + I_y I_{yz}}{2I^2} +
\frac{I_z(I_{xx} + I_{yy})}{2I^2} - \frac{I_{xxz} + I_{yyz}}{2I}.$$ -/
theorem neg_derivZ_intensityHat_eq {I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hIpos : 0 < I v z)
    (hI : ContDiffAt ℝ 3 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ I q.1 q.2) (v, z)) :
    let ix := fun y s ↦ partialXY 0 (fun w ↦ I w s) y;
    let iy := fun y s ↦ partialXY 1 (fun w ↦ I w s) y;
    let ixx := fun y s ↦ partialXY 0 (fun w ↦ ix w s) y;
    let iyy := fun y s ↦ partialXY 1 (fun w ↦ iy w s) y;
    -derivZ (intensityHat I) v z =
      -(derivZ I v z * (ix v z ^ 2 + iy v z ^ 2)) / (2 * I v z ^ 3) +
        (ix v z * derivZ ix v z + iy v z * derivZ iy v z) / (2 * I v z ^ 2) +
        (derivZ I v z * (ixx v z + iyy v z)) / (2 * I v z ^ 2) -
        (derivZ ixx v z + derivZ iyy v z) / (2 * I v z) := by
  intro ix iy ixx iyy
  have hIz_cont : ContinuousAt (I v) z := (contDiffAt_sliceZ hI).continuousAt
  have hpos_ev : ∀ᶠ s in 𝓝 z, 0 < I v s := hIz_cont.eventually (Ioi_mem_nhds hIpos)
  have hc2_ev : ∀ᶠ s in 𝓝 z,
      ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ I q.1 q.2) (v, s) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (v, s)) z :=
      (continuous_const.prodMk continuous_id).continuousAt
    have hev2 : ∀ᶠ q in 𝓝 (v, z),
        ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ I p.1 p.2) q :=
      (hI.eventually (by simp)).mono fun _ hq ↦ hq.of_le (by norm_num)
    exact hcont.eventually hev2
  have hev : intensityHat I v =ᶠ[𝓝 z]
      fun s ↦ (ixx v s + iyy v s) / (2 * I v s) -
        (ix v s ^ 2 + iy v s ^ 2) / (4 * I v s ^ 2) := by
    filter_upwards [hpos_ev, hc2_ev] with s hspos hsc2
    have hxy := contDiffAt_sliceXY hsc2
    rw [intensityHat_eq_laplacian_sub_sq_grad hspos hxy, laplacian_eq_sum_partialXY hxy]
    have hgrad : ‖∇ (fun y ↦ I y s) v‖ ^ 2 = ix v s ^ 2 + iy v s ^ 2 := by
      have hsum := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_inner_left (∇ (fun y ↦ I y s) v)
      rw [Fin.sum_univ_two] at hsum
      simpa [EuclideanSpace.basisFun_apply, inner_gradient_left, partialXY_apply, ix, iy]
        using hsum.symm
    rw [hgrad]
  have hI_joint_d :
      ∀ {n : ℕ} {F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ},
        ContDiffAt ℝ (n + 1) (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ F q.1 q.2) (v, z) →
        ∀ i : Fin 2, ContDiffAt ℝ n
          (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ partialXY i (fun w ↦ F w q.2) q.1) (v, z) := by
    intro n F hF i
    let Lxy : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
    let ev : ((EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Lxy (EuclideanSpace.single i (1 : ℝ)))
    have hev_d : ∀ᶠ q in 𝓝 (v, z),
        DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ F p.1 p.2) q :=
      (hF.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by simp)
    have hfun :
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ partialXY i (fun w ↦ F w q.2) q.1) =ᶠ[𝓝 (v, z)]
        fun q ↦ ev (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ F p.1 p.2) q) := by
      filter_upwards [hev_d] with q hdiff
      simp [ev, partialXY_apply, (hasFDerivAt_sliceXY hdiff).fderiv, Lxy]
    exact (ev.contDiff.contDiffAt.comp (v, z)
      (hF.fderiv_right le_rfl)).congr_of_eventuallyEq hfun
  have hix_c2 : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ix q.1 q.2) (v, z) :=
    hI_joint_d (n := 2) hI 0
  have hiy_c2 : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ iy q.1 q.2) (v, z) :=
    hI_joint_d (n := 2) hI 1
  have hixx_c1 : ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ixx q.1 q.2) (v, z) :=
    hI_joint_d (n := 1) hix_c2 0
  have hiyy_c1 : ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ iyy q.1 q.2) (v, z) :=
    hI_joint_d (n := 1) hiy_c2 1
  have hIz_d : DifferentiableAt ℝ (I v) z := (contDiffAt_sliceZ hI).differentiableAt (by norm_num)
  have hixz_d : DifferentiableAt ℝ (ix v) z :=
    (contDiffAt_sliceZ hix_c2).differentiableAt (by norm_num)
  have hiyz_d : DifferentiableAt ℝ (iy v) z :=
    (contDiffAt_sliceZ hiy_c2).differentiableAt (by norm_num)
  have hixxz_d : DifferentiableAt ℝ (ixx v) z :=
    (contDiffAt_sliceZ hixx_c1).differentiableAt (by norm_num)
  have hiyyz_d : DifferentiableAt ℝ (iyy v) z :=
    (contDiffAt_sliceZ hiyy_c1).differentiableAt (by norm_num)
  have hf0 : I v z ≠ 0 := hIpos.ne'
  have hd1 : DifferentiableAt ℝ (fun s ↦ (ixx v s + iyy v s) / (2 * I v s)) z :=
    (hixxz_d.add hiyyz_d).div (hIz_d.const_mul 2) (by positivity)
  have hd2 : DifferentiableAt ℝ (fun s ↦ (ix v s ^ 2 + iy v s ^ 2) / (4 * I v s ^ 2)) z :=
    ((hixz_d.pow 2).add (hiyz_d.pow 2)).div ((hIz_d.pow 2).const_mul 4) (by positivity)
  rw [derivZ_apply, hev.deriv_eq]
  change -(deriv ((fun s ↦ (ixx v s + iyy v s) / (2 * I v s)) -
    fun s ↦ (ix v s ^ 2 + iy v s ^ 2) / (4 * I v s ^ 2)) z) = _
  rw [deriv_sub hd1 hd2]
  have hq1 : deriv (fun s ↦ (ixx v s + iyy v s) / (2 * I v s)) z =
      ((derivZ ixx v z + derivZ iyy v z) * (2 * I v z) -
        (ixx v z + iyy v z) * (2 * derivZ I v z)) / (2 * I v z) ^ 2 := by
    convert ((hixxz_d.hasDerivAt.add hiyyz_d.hasDerivAt).div
      (hIz_d.const_mul 2).hasDerivAt (by positivity)).deriv using 1
    simp [derivZ_apply]
  have hq2 : deriv (fun s ↦ (ix v s ^ 2 + iy v s ^ 2) / (4 * I v s ^ 2)) z =
      ((2 * ix v z * derivZ ix v z + 2 * iy v z * derivZ iy v z) * (4 * I v z ^ 2) -
        (ix v z ^ 2 + iy v z ^ 2) * (4 * (2 * I v z * derivZ I v z))) / (4 * I v z ^ 2) ^ 2 := by
    have hnum : HasDerivAt (fun s ↦ ix v s ^ 2 + iy v s ^ 2)
        (2 * ix v z * derivZ ix v z + 2 * iy v z * derivZ iy v z) z := by
      convert (hixz_d.hasDerivAt.pow 2).add (hiyz_d.hasDerivAt.pow 2) using 2 <;>
        simp [derivZ_apply]
    have hden : HasDerivAt (fun s ↦ 4 * I v s ^ 2) (4 * (2 * I v z * derivZ I v z)) z := by
      convert (hIz_d.hasDerivAt.pow 2).const_mul 4 using 2
      simp [derivZ_apply]
    convert (hnum.div hden (by positivity)).deriv using 1
  rw [hq1, hq2]
  field_simp [hf0]
  ring

end CharacteristicEquations

/-! ### 3. Conservation of Hamiltonian, Solution Lifting, and Local Existence -/

section CharacteristicTheory

/-- Along any solution of `IsTPECharacteristic` on an open interval `Ioo a b`, if
`intensityHat I` is $C^1$ along the projected characteristic $(x(\tau), y(\tau), z(\tau))$, then
`tpeHamiltonian` is constant along the trajectory. -/
theorem tpeHamiltonian_const_along_characteristic {k a b : ℝ}
    {I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {x y z s p q r : ℝ → ℝ}
    (hchar : IsTPECharacteristic k I (Ioo a b) x y z s p q r)
    (hIhat : ∀ τ ∈ Ioo a b, ContDiffAt ℝ 1
      (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2)
      (joinXY (x τ) (y τ), z τ)) :
    ∀ τ₁ ∈ Ioo a b, ∀ τ₂ ∈ Ioo a b,
      tpeHamiltonian k I (p τ₁) (q τ₁) (r τ₁) (s τ₁) (x τ₁) (y τ₁) (z τ₁) =
        tpeHamiltonian k I (p τ₂) (q τ₂) (r τ₂) (s τ₂) (x τ₂) (y τ₂) (z τ₂) := by
  let F : ℝ → ℝ := fun t ↦ tpeHamiltonian k I (p t) (q t) (r t) (s t) (x t) (y t) (z t)
  have hF_deriv : ∀ τ ∈ Ioo a b, HasDerivAt F 0 τ := by
    intro τ hτ
    rcases hchar τ hτ with ⟨hx, hy, hz, _, hp, hq, hr⟩
    have hIhat_d := (hIhat τ hτ).differentiableAt (by simp)
    let e0xy : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1xy : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hxy_d : HasDerivAt (fun t ↦ joinXY (x t) (y t))
        ((-2 * p τ) • e0xy + (-2 * q τ) • e1xy) τ := by
      have hlin : ∀ a b : ℝ, joinXY a b = a • e0xy + b • e1xy := fun a b ↦ by
        ext i; fin_cases i <;> simp [e0xy, e1xy, EuclideanSpace.single]
      have hd1 : HasDerivAt (fun t ↦ x t • e0xy) ((-2 * p τ) • e0xy) τ := hx.smul_const e0xy
      have hd2 : HasDerivAt (fun t ↦ y t • e1xy) ((-2 * q τ) • e1xy) τ := hy.smul_const e1xy
      convert hd1.add hd2 using 1
      funext t; exact hlin (x t) (y t)
    have hhat_deriv : HasDerivAt (fun t ↦ intensityHat I (joinXY (x t) (y t)) (z t))
        ((-2 * p τ) * partialXY 0 (fun v ↦ intensityHat I v (z τ)) (joinXY (x τ) (y τ)) +
          (-2 * q τ) * partialXY 1 (fun v ↦ intensityHat I v (z τ)) (joinXY (x τ) (y τ)) +
          (2 * k) * derivZ (intensityHat I) (joinXY (x τ) (y τ)) (z τ)) τ := by
      have hcomp := hIhat_d.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_prodMk hxy_d hz)
      have hLxy0 : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2)
          (joinXY (x τ) (y τ), z τ) (e0xy, 0) =
          partialXY 0 (fun v ↦ intensityHat I v (z τ)) (joinXY (x τ) (y τ)) := by
        simp [e0xy, partialXY_apply, (hasFDerivAt_sliceXY hIhat_d).fderiv]
      have hLxy1 : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2)
          (joinXY (x τ) (y τ), z τ) (e1xy, 0) =
          partialXY 1 (fun v ↦ intensityHat I v (z τ)) (joinXY (x τ) (y τ)) := by
        simp [e1xy, partialXY_apply, (hasFDerivAt_sliceXY hIhat_d).fderiv]
      have hLz : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2)
          (joinXY (x τ) (y τ), z τ) (0, 1) =
          derivZ (intensityHat I) (joinXY (x τ) (y τ)) (z τ) := by
        rw [derivZ_apply, (hasDerivAt_sliceZ hIhat_d).deriv]
      have hvec : ((-2 * p τ) • e0xy + (-2 * q τ) • e1xy, (2 * k : ℝ)) =
          (-2 * p τ) • (e0xy, (0 : ℝ)) +
            ((-2 * q τ) • (e1xy, (0 : ℝ)) +
              (2 * k) • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) := by
        ext <;> simp
      convert hcomp using 1
      · rfl
      · rw [hvec, map_add, map_add, map_smul, map_smul, map_smul, hLxy0, hLxy1, hLz]
        simp [smul_eq_mul]
        ring
    have hp2 : HasDerivAt (fun t ↦ p t ^ 2)
        (2 * p τ * (-partialXY 0 (fun v ↦ intensityHat I v (z τ)) (joinXY (x τ) (y τ)))) τ := by
      convert hp.pow 2 using 1; ring
    have hq2 : HasDerivAt (fun t ↦ q t ^ 2)
        (2 * q τ * (-partialXY 1 (fun v ↦ intensityHat I v (z τ)) (joinXY (x τ) (y τ)))) τ := by
      convert hq.pow 2 using 1; ring
    have hsum := ((hr.const_mul (2 * k)).sub (hp2.add hq2)).add hhat_deriv
    have hF_eq : F = fun t ↦ 2 * k * r t - (p t ^ 2 + q t ^ 2) +
        intensityHat I (joinXY (x t) (y t)) (z t) := rfl
    rw [hF_eq]
    convert hsum using 1
    ring
  have hmono : ∀ u v, u ∈ Ioo a b → v ∈ Ioo a b → u ≤ v → F u = F v := by
    intro u v hu hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · rfl
    · have hsub : Icc u v ⊆ Ioo a b :=
        fun t ht ↦ ⟨lt_of_lt_of_le hu.1 ht.1, lt_of_le_of_lt ht.2 hv.2⟩
      have hcont : ContinuousOn F (Icc u v) := fun t ht ↦
        (hF_deriv t (hsub ht)).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Ioo u v, HasDerivAt F 0 t := fun t ht ↦
        hF_deriv t (hsub (Ioo_subset_Icc_self ht))
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hlt hcont hdiff
      have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hsub0 : F v - F u = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
      exact (eq_of_sub_eq_zero hsub0).symm
  intro τ₁ hτ₁ τ₂ hτ₂
  rcases le_total τ₁ τ₂ with hle | hle
  · exact hmono τ₁ τ₂ hτ₁ hτ₂ hle
  · exact (hmono τ₂ τ₁ hτ₂ hτ₁ hle).symm

/-- Any $C^2$ solution $\phi$ of the TPE generates a solution of the full 7-component
characteristic ODE system along every projected
characteristic curve $(x(\tau), y(\tau), z(\tau))$. -/
theorem characteristic_of_solvesTPE {k : ℝ} {I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {J : Set ℝ} {x y z : ℝ → ℝ}
    (hφ_reg : ∀ τ ∈ J, ContDiffAt ℝ 2
      (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ φ u.1 u.2)
      (joinXY (x τ) (y τ), z τ))
    (hIhat_reg : ∀ τ ∈ J, ContDiffAt ℝ 1
      (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2)
      (joinXY (x τ) (y τ), z τ))
    (hTPE : ∀ τ ∈ J, ∀ᶠ u : EuclideanSpace ℝ (Fin 2) × ℝ in
      𝓝 (joinXY (x τ) (y τ), z τ), SolvesTPEAt k I φ u.1 u.2)
    (hx : ∀ τ ∈ J, HasDerivAt x
      (-2 * partialXY 0 (fun v ↦ φ v (z τ)) (joinXY (x τ) (y τ))) τ)
    (hy : ∀ τ ∈ J, HasDerivAt y
      (-2 * partialXY 1 (fun v ↦ φ v (z τ)) (joinXY (x τ) (y τ))) τ)
    (hz : ∀ τ ∈ J, HasDerivAt z (2 * k) τ) :
    IsTPECharacteristic k I J x y z
      (fun τ ↦ φ (joinXY (x τ) (y τ)) (z τ))
      (fun τ ↦ partialXY 0 (fun v ↦ φ v (z τ)) (joinXY (x τ) (y τ)))
      (fun τ ↦ partialXY 1 (fun v ↦ φ v (z τ)) (joinXY (x τ) (y τ)))
      (fun τ ↦ derivZ φ (joinXY (x τ) (y τ)) (z τ)) := by
  intro τ hτ
  set v0 := joinXY (x τ) (y τ)
  set z0 := z τ
  set p0 := partialXY 0 (fun v ↦ φ v z0) v0
  set q0 := partialXY 1 (fun v ↦ φ v z0) v0
  set r0 := derivZ φ v0 z0
  have hφ_c2 := hφ_reg τ hτ
  have hφ_d := hφ_c2.differentiableAt (by simp)
  let e0xy : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1xy : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hxy_d : HasDerivAt (fun t ↦ joinXY (x t) (y t))
      ((-2 * p0) • e0xy + (-2 * q0) • e1xy) τ := by
    have hlin : ∀ a b : ℝ, joinXY a b = a • e0xy + b • e1xy := fun a b ↦ by
      ext i; fin_cases i <;> simp [e0xy, e1xy, EuclideanSpace.single]
    have hd1 : HasDerivAt (fun t ↦ x t • e0xy) ((-2 * p0) • e0xy) τ :=
      (hx τ hτ).smul_const e0xy
    have hd2 : HasDerivAt (fun t ↦ y t • e1xy) ((-2 * q0) • e1xy) τ :=
      (hy τ hτ).smul_const e1xy
    convert hd1.add hd2 using 1
    funext t; exact hlin (x t) (y t)
  have eval_fderiv : ∀ {G : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
      (hG : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G u.1 u.2) (v0, z0))
      (a b c : ℝ),
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G u.1 u.2) (v0, z0)
        (a • e0xy + b • e1xy, c) =
      a * partialXY 0 (fun v ↦ G v z0) v0 + b * partialXY 1 (fun v ↦ G v z0) v0 +
        c * derivZ G v0 z0 := by
    intro G hG a b c
    have h0 : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G u.1 u.2) (v0, z0)
        (e0xy, 0) = partialXY 0 (fun v ↦ G v z0) v0 := by
      simp [e0xy, partialXY_apply, (hasFDerivAt_sliceXY hG).fderiv]
    have h1 : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G u.1 u.2) (v0, z0)
        (e1xy, 0) = partialXY 1 (fun v ↦ G v z0) v0 := by
      simp [e1xy, partialXY_apply, (hasFDerivAt_sliceXY hG).fderiv]
    have hz' : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G u.1 u.2) (v0, z0) (0, 1) =
        derivZ G v0 z0 := by
      rw [derivZ_apply, (hasDerivAt_sliceZ hG).deriv]
    have hvec : (a • e0xy + b • e1xy, c) =
        a • (e0xy, (0 : ℝ)) +
          (b • (e1xy, (0 : ℝ)) + c • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) := by
      ext <;> simp
    rw [hvec, map_add, map_add, map_smul, map_smul, map_smul, h0, h1, hz']
    simp [smul_eq_mul]; ring
  have hs_d : HasDerivAt (fun t ↦ φ (joinXY (x t) (y t)) (z t))
      (-2 * p0 ^ 2 - 2 * q0 ^ 2 + 2 * k * r0) τ := by
    have hc := hφ_d.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_prodMk hxy_d (hz τ hτ))
    convert hc using 1
    · rfl
    · rw [eval_fderiv hφ_d]; dsimp [p0, q0, r0]; ring
  have hjoint_c1 :
      ∀ {G : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ},
        ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G u.1 u.2) (v0, z0) →
        ContDiffAt ℝ 1 (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ partialXY 0 (fun w ↦ G w u.2) u.1)
          (v0, z0) ∧
        ContDiffAt ℝ 1 (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ partialXY 1 (fun w ↦ G w u.2) u.1)
          (v0, z0) ∧
        ContDiffAt ℝ 1 (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ derivZ G u.1 u.2) (v0, z0) := by
    intro G hG
    let Lxy : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
    let Lz : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
    have hev_d : ∀ᶠ u in 𝓝 (v0, z0),
        DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G q.1 q.2) u :=
      (hG.eventually (by simp)).mono fun _ hu ↦ hu.differentiableAt (by simp)
    have h0 :
        (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ partialXY 0 (fun w ↦ G w u.2) u.1) =ᶠ[𝓝 (v0, z0)]
        fun u ↦ (ContinuousLinearMap.apply ℝ ℝ (Lxy e0xy))
          (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G q.1 q.2) u) := by
      filter_upwards [hev_d] with u hd
      simp [e0xy, partialXY_apply, (hasFDerivAt_sliceXY hd).fderiv, Lxy]
    have h1 :
        (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ partialXY 1 (fun w ↦ G w u.2) u.1) =ᶠ[𝓝 (v0, z0)]
        fun u ↦ (ContinuousLinearMap.apply ℝ ℝ (Lxy e1xy))
          (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G q.1 q.2) u) := by
      filter_upwards [hev_d] with u hd
      simp [e1xy, partialXY_apply, (hasFDerivAt_sliceXY hd).fderiv, Lxy]
    have hz' : (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ derivZ G u.1 u.2) =ᶠ[𝓝 (v0, z0)]
        fun u ↦ (ContinuousLinearMap.apply ℝ ℝ (Lz 1))
          (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G q.1 q.2) u) := by
      filter_upwards [hev_d] with u hd
      rw [derivZ_apply, (hasDerivAt_sliceZ hd).deriv]; simp [Lz]
    have hfd1 : ContDiffAt ℝ 1
        (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G q.1 q.2)) (v0, z0) :=
      hG.fderiv_right (m := 1) (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · exact ((ContinuousLinearMap.apply ℝ ℝ (Lxy e0xy)).contDiff.contDiffAt.comp
        (v0, z0) hfd1).congr_of_eventuallyEq h0
    · exact ((ContinuousLinearMap.apply ℝ ℝ (Lxy e1xy)).contDiff.contDiffAt.comp
        (v0, z0) hfd1).congr_of_eventuallyEq h1
    · exact ((ContinuousLinearMap.apply ℝ ℝ (Lz 1)).contDiff.contDiffAt.comp
        (v0, z0) hfd1).congr_of_eventuallyEq hz'
  obtain ⟨hφx_c1, hφy_c1, hφz_c1⟩ := hjoint_c1 hφ_c2
  have hTPE_eq : (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      2 * k * derivZ φ u.1 u.2 -
        (partialXY 0 (fun w ↦ φ w u.2) u.1 ^ 2 + partialXY 1 (fun w ↦ φ w u.2) u.1 ^ 2))
      =ᶠ[𝓝 (v0, z0)] fun u ↦ -intensityHat I u.1 u.2 := by
    filter_upwards [hTPE τ hτ] with u hu
    have hiff := (tpeHamiltonian_eq_zero_iff_solvesTPEAt k I φ u.1 u.2).mpr hu
    rw [tpeHamiltonian_def, joinXY_split] at hiff
    linarith
  have hd_tpe := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hTPE_eq
  have hsym_xy : partialXY 0 (fun w ↦ partialXY 1 (fun y ↦ φ y z0) w) v0 =
      partialXY 1 (fun w ↦ partialXY 0 (fun y ↦ φ y z0) w) v0 :=
    partialXY_comm (contDiffAt_sliceXY hφ_c2) 0 1
  have hsym_xz : derivZ (fun w s ↦ partialXY 0 (fun y ↦ φ y s) w) v0 z0 =
      partialXY 0 (fun w ↦ derivZ φ w z0) v0 := by
    have h2 := hφ_c2.isSymmSndFDerivAt (by simp)
    have h1 : derivZ (fun w s ↦ partialXY 0 (fun y ↦ φ y s) w) v0 z0 =
        fderiv ℝ (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ φ u.1 u.2)) (v0, z0)
          (0, 1) (EuclideanSpace.single 0 1, 0) := by
      have hd := (hφx_c1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z0
        (hasDerivAt_prodMk (hasDerivAt_const z0 v0) (hasDerivAt_id z0))
      rw [derivZ_apply]
      change deriv ((fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        partialXY 0 (fun w ↦ φ w u.2) u.1) ∘ Prod.mk v0) z0 = _
      rw [hd.deriv]
      have hfd : (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ partialXY 0 (fun y ↦ φ y u.2) u.1)
          =ᶠ[𝓝 (v0, z0)]
          fun u ↦ fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ φ q.1 q.2) u
            (EuclideanSpace.single 0 1, 0) := by
        filter_upwards [hφ_c2.eventually (by simp)] with u hcu
        have hdu := hcu.differentiableAt (by simp)
        simp [partialXY_apply, (hasFDerivAt_sliceXY hdu).fderiv]
      rw [hfd.fderiv_eq, fderiv_clm_apply
        ((hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
        (differentiableAt_const _)]
      simp
      rfl
    have h3 : partialXY 0 (fun w ↦ derivZ φ w z0) v0 =
        fderiv ℝ (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ φ u.1 u.2)) (v0, z0)
          (EuclideanSpace.single 0 1, 0) (0, 1) := by
      have hd := (hφz_c1.differentiableAt (by norm_num)).hasFDerivAt.comp v0
        ((hasFDerivAt_id (𝕜 := ℝ) v0).prodMk (hasFDerivAt_const (𝕜 := ℝ) z0 v0))
      rw [partialXY_apply]
      change fderiv ℝ ((fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ derivZ φ u.1 u.2) ∘
        fun w ↦ (id w, z0)) v0 (EuclideanSpace.single 0 1) = _
      rw [hd.fderiv]
      have hfd : (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ derivZ φ u.1 u.2) =ᶠ[𝓝 (v0, z0)]
          fun u ↦ fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ φ q.1 q.2) u (0, 1) := by
        filter_upwards [hφ_c2.eventually (by simp)] with u hcu
        have hdu := hcu.differentiableAt (by simp)
        rw [derivZ_apply, (hasDerivAt_sliceZ hdu).deriv]
      rw [hfd.fderiv_eq, fderiv_clm_apply
        ((hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
        (differentiableAt_const _)]
      simp
      rfl
    rw [h1, h3, h2.eq]
  have hsym_yz : derivZ (fun w s ↦ partialXY 1 (fun y ↦ φ y s) w) v0 z0 =
      partialXY 1 (fun w ↦ derivZ φ w z0) v0 := by
    have h2 := hφ_c2.isSymmSndFDerivAt (by simp)
    have h1 : derivZ (fun w s ↦ partialXY 1 (fun y ↦ φ y s) w) v0 z0 =
        fderiv ℝ (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ φ u.1 u.2)) (v0, z0)
          (0, 1) (EuclideanSpace.single 1 1, 0) := by
      have hd := (hφy_c1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z0
        (hasDerivAt_prodMk (hasDerivAt_const z0 v0) (hasDerivAt_id z0))
      rw [derivZ_apply]
      change deriv ((fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        partialXY 1 (fun w ↦ φ w u.2) u.1) ∘ Prod.mk v0) z0 = _
      rw [hd.deriv]
      have hfd : (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ partialXY 1 (fun y ↦ φ y u.2) u.1)
          =ᶠ[𝓝 (v0, z0)]
          fun u ↦ fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ φ q.1 q.2) u
            (EuclideanSpace.single 1 1, 0) := by
        filter_upwards [hφ_c2.eventually (by simp)] with u hcu
        have hdu := hcu.differentiableAt (by simp)
        simp [partialXY_apply, (hasFDerivAt_sliceXY hdu).fderiv]
      rw [hfd.fderiv_eq, fderiv_clm_apply
        ((hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
        (differentiableAt_const _)]
      simp
      rfl
    have h3 : partialXY 1 (fun w ↦ derivZ φ w z0) v0 =
        fderiv ℝ (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ φ u.1 u.2)) (v0, z0)
          (EuclideanSpace.single 1 1, 0) (0, 1) := by
      have hd := (hφz_c1.differentiableAt (by norm_num)).hasFDerivAt.comp v0
        ((hasFDerivAt_id (𝕜 := ℝ) v0).prodMk (hasFDerivAt_const (𝕜 := ℝ) z0 v0))
      rw [partialXY_apply]
      change fderiv ℝ ((fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ derivZ φ u.1 u.2) ∘
        fun w ↦ (id w, z0)) v0 (EuclideanSpace.single 1 1) = _
      rw [hd.fderiv]
      have hfd : (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ derivZ φ u.1 u.2) =ᶠ[𝓝 (v0, z0)]
          fun u ↦ fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ φ q.1 q.2) u (0, 1) := by
        filter_upwards [hφ_c2.eventually (by simp)] with u hcu
        have hdu := hcu.differentiableAt (by simp)
        rw [derivZ_apply, (hasDerivAt_sliceZ hdu).deriv]
      rw [hfd.fderiv_eq, fderiv_clm_apply
        ((hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
        (differentiableAt_const _)]
      simp
      rfl
    rw [h1, h3, h2.eq]
  have diff_dir : ∀ (dir : EuclideanSpace ℝ (Fin 2) × ℝ),
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        2 * k * derivZ φ u.1 u.2 -
          (partialXY 0 (fun w ↦ φ w u.2) u.1 ^ 2 + partialXY 1 (fun w ↦ φ w u.2) u.1 ^ 2))
        (v0, z0) dir =
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ -intensityHat I u.1 u.2) (v0, z0) dir := by
    intro dir
    rw [hd_tpe]
  have hLHS_fderiv :
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        2 * k * derivZ φ u.1 u.2 -
          (partialXY 0 (fun w ↦ φ w u.2) u.1 ^ 2 + partialXY 1 (fun w ↦ φ w u.2) u.1 ^ 2))
        (v0, z0) =
      (2 * k) • fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ derivZ φ u.1 u.2) (v0, z0) -
        ((2 * p0) • fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            partialXY 0 (fun w ↦ φ w u.2) u.1) (v0, z0) +
          (2 * q0) • fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            partialXY 1 (fun w ↦ φ w u.2) u.1) (v0, z0)) := by
    have hfd_z := (hφz_c1.differentiableAt (by norm_num)).hasFDerivAt
    have hfd_x := (hφx_c1.differentiableAt (by norm_num)).hasFDerivAt
    have hfd_y := (hφy_c1.differentiableAt (by norm_num)).hasFDerivAt
    have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        2 * k * derivZ φ u.1 u.2 -
          (partialXY 0 (fun w ↦ φ w u.2) u.1 ^ 2 + partialXY 1 (fun w ↦ φ w u.2) u.1 ^ 2))
        ((2 * k) • fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ derivZ φ u.1 u.2) (v0, z0) -
          ((2 * p0) • fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦
              partialXY 0 (fun w ↦ φ w u.2) u.1) (v0, z0) +
            (2 * q0) • fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦
              partialXY 1 (fun w ↦ φ w u.2) u.1) (v0, z0))) (v0, z0) := by
      convert (hfd_z.const_mul (2 * k)).sub ((hfd_x.pow 2).add (hfd_y.pow 2)) using 2
      ext u <;> simp [p0, q0]
    exact h1.fderiv
  have hp_d : HasDerivAt (fun t ↦ partialXY 0 (fun v ↦ φ v (z t)) (joinXY (x t) (y t)))
      (-partialXY 0 (fun v ↦ intensityHat I v z0) v0) τ := by
    have hc := (hφx_c1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_prodMk hxy_d (hz τ hτ))
    convert hc using 1
    · rfl
    rw [eval_fderiv (G := fun w s ↦ partialXY 0 (fun y ↦ φ y s) w)
      (hφx_c1.differentiableAt (by norm_num))]
    have hdir0 := diff_dir (e0xy, 0)
    rw [hLHS_fderiv, fderiv_fun_neg, neg_apply] at hdir0
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul] at hdir0
    have he0 : (e0xy, (0 : ℝ)) = ((1 : ℝ) • e0xy + (0 : ℝ) • e1xy, (0 : ℝ)) := by simp
    rw [he0, eval_fderiv (G := derivZ φ) (hφz_c1.differentiableAt (by norm_num)) 1 0 0,
      eval_fderiv (G := fun w s ↦ partialXY 0 (fun y ↦ φ y s) w)
        (hφx_c1.differentiableAt (by norm_num)) 1 0 0,
      eval_fderiv (G := fun w s ↦ partialXY 1 (fun y ↦ φ y s) w)
        (hφy_c1.differentiableAt (by norm_num)) 1 0 0,
      eval_fderiv (G := intensityHat I) ((hIhat_reg τ hτ).differentiableAt (by norm_num)) 1 0 0]
      at hdir0
    simp only [one_mul, zero_mul, add_zero] at hdir0
    rw [hsym_xy] at hdir0
    rw [hsym_xz]
    simp only [neg_mul, mul_assoc] at hdir0 ⊢
    linarith
  have hq_d : HasDerivAt (fun t ↦ partialXY 1 (fun v ↦ φ v (z t)) (joinXY (x t) (y t)))
      (-partialXY 1 (fun v ↦ intensityHat I v z0) v0) τ := by
    have hc := (hφy_c1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_prodMk hxy_d (hz τ hτ))
    convert hc using 1
    · rfl
    rw [eval_fderiv (G := fun w s ↦ partialXY 1 (fun y ↦ φ y s) w)
      (hφy_c1.differentiableAt (by norm_num))]
    have hdir1 := diff_dir (e1xy, 0)
    rw [hLHS_fderiv, fderiv_fun_neg, neg_apply] at hdir1
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul] at hdir1
    have he1 : (e1xy, (0 : ℝ)) = ((0 : ℝ) • e0xy + (1 : ℝ) • e1xy, (0 : ℝ)) := by simp
    rw [he1, eval_fderiv (G := derivZ φ) (hφz_c1.differentiableAt (by norm_num)) 0 1 0,
      eval_fderiv (G := fun w s ↦ partialXY 0 (fun y ↦ φ y s) w)
        (hφx_c1.differentiableAt (by norm_num)) 0 1 0,
      eval_fderiv (G := fun w s ↦ partialXY 1 (fun y ↦ φ y s) w)
        (hφy_c1.differentiableAt (by norm_num)) 0 1 0,
      eval_fderiv (G := intensityHat I) ((hIhat_reg τ hτ).differentiableAt (by norm_num)) 0 1 0]
      at hdir1
    simp only [one_mul, zero_mul, add_zero, zero_add] at hdir1
    rw [← hsym_xy] at hdir1
    rw [hsym_yz]
    simp only [neg_mul, mul_assoc] at hdir1 ⊢
    linarith
  have hr_d : HasDerivAt (fun t ↦ derivZ φ (joinXY (x t) (y t)) (z t))
      (-derivZ (intensityHat I) v0 z0) τ := by
    have hc := (hφz_c1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_prodMk hxy_d (hz τ hτ))
    convert hc using 1
    · rfl
    rw [eval_fderiv (G := derivZ φ) (hφz_c1.differentiableAt (by norm_num))]
    have hdirz := diff_dir (0, 1)
    rw [hLHS_fderiv, fderiv_fun_neg, neg_apply] at hdirz
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul] at hdirz
    have hez : ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) =
        ((0 : ℝ) • e0xy + (0 : ℝ) • e1xy, (1 : ℝ)) := by simp
    rw [hez, eval_fderiv (G := derivZ φ) (hφz_c1.differentiableAt (by norm_num)) 0 0 1,
      eval_fderiv (G := fun w s ↦ partialXY 0 (fun y ↦ φ y s) w)
        (hφx_c1.differentiableAt (by norm_num)) 0 0 1,
      eval_fderiv (G := fun w s ↦ partialXY 1 (fun y ↦ φ y s) w)
        (hφy_c1.differentiableAt (by norm_num)) 0 0 1,
      eval_fderiv (G := intensityHat I) ((hIhat_reg τ hτ).differentiableAt (by norm_num)) 0 0 1]
      at hdirz
    simp only [one_mul, zero_mul, add_zero, zero_add] at hdirz
    rw [hsym_xz, hsym_yz] at hdirz
    simp only [neg_mul, mul_assoc] at hdirz ⊢
    linarith
  exact ⟨hx τ hτ, hy τ hτ, hz τ hτ, hs_d, hp_d, hq_d, hr_d⟩

/-- Local existence of solutions to the 7-component TPE characteristic ODE system via
Picard–Lindelöf
(`ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀`)
when $\hat{I}$ is $C^2$ near $(\vx_0, 0)$ and $k \neq 0$. -/
theorem exists_local_characteristic_solution {k x₀ y₀ : ℝ} (hk : k ≠ 0)
    {I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hIhat : ContDiffAt ℝ 2
      (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2)
      (joinXY x₀ y₀, 0)) :
    ∃ (ε : ℝ) (x y z s p q r : ℝ → ℝ),
      0 < ε ∧
      IsTPECharacteristic k I (Ioo (-ε) ε) x y z s p q r ∧
      IsTPECharacteristicInitial k I g x₀ y₀ x y z s p q r ∧
      ∀ τ ∈ Ioo (-ε) ε,
        tpeHamiltonian k I (p τ) (q τ) (r τ) (s τ) (x τ) (y τ) (z τ) = 0 := by
  let State := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)
  let V : State → State := fun st ↦
    let ((cx, cy, cz), (_, cp, cq, cr)) := st
    ((-2 * cp, -2 * cq, 2 * k),
      (-2 * cp ^ 2 - 2 * cq ^ 2 + 2 * k * cr,
       -partialXY 0 (fun v ↦ intensityHat I v cz) (joinXY cx cy),
       -partialXY 1 (fun v ↦ intensityHat I v cz) (joinXY cx cy),
       -derivZ (intensityHat I) (joinXY cx cy) cz))
  let st₀ : State :=
    ((x₀, y₀, 0),
      (g (joinXY x₀ y₀),
       partialXY 0 g (joinXY x₀ y₀),
       partialXY 1 g (joinXY x₀ y₀),
       (partialXY 0 g (joinXY x₀ y₀) ^ 2 + partialXY 1 g (joinXY x₀ y₀) ^ 2 -
         intensityHat I (joinXY x₀ y₀) 0) / (2 * k)))
  have hcoord : ContDiff ℝ 2
      (fun st : State ↦ (joinXY st.1.1 st.1.2.1, st.1.2.2)) :=
    (contDiff_joinXY.comp (contDiff_fst.fst.prodMk contDiff_fst.snd.fst)).prodMk
      contDiff_fst.snd.snd
  have hV_c1 : ContDiffAt ℝ 1 V st₀ := by
    let e0 : (EuclideanSpace ℝ (Fin 2) × ℝ) := (EuclideanSpace.single 0 1, 0)
    let e1 : (EuclideanSpace ℝ (Fin 2) × ℝ) := (EuclideanSpace.single 1 1, 0)
    let ez : (EuclideanSpace ℝ (Fin 2) × ℝ) := (0, 1)
    have hev_d : ∀ᶠ st in 𝓝 st₀,
        DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2)
          (joinXY st.1.1 st.1.2.1, st.1.2.2) :=
      hcoord.continuous.continuousAt.eventually
        ((hIhat.eventually (by simp)).mono fun _ hu ↦ hu.differentiableAt (by simp))
    have hfd_c1 : ContDiffAt ℝ 1
        (fun st : State ↦ fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2)
          (joinXY st.1.1 st.1.2.1, st.1.2.2)) st₀ :=
      (hIhat.fderiv_right (m := 1) (by norm_num)).comp st₀
        (hcoord.of_le (by norm_num)).contDiffAt
    have hpx_neg : (fun st : State ↦ -partialXY 0 (fun v ↦ intensityHat I v st.1.2.2)
        (joinXY st.1.1 st.1.2.1)) =ᶠ[𝓝 st₀]
        fun st ↦ -((ContinuousLinearMap.apply ℝ ℝ e0)
          (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2)
            (joinXY st.1.1 st.1.2.1, st.1.2.2))) := by
      filter_upwards [hev_d] with st hd
      simp [partialXY_apply, (hasFDerivAt_sliceXY hd).fderiv, e0]
    have hpy_neg : (fun st : State ↦ -partialXY 1 (fun v ↦ intensityHat I v st.1.2.2)
        (joinXY st.1.1 st.1.2.1)) =ᶠ[𝓝 st₀]
        fun st ↦ -((ContinuousLinearMap.apply ℝ ℝ e1)
          (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2)
            (joinXY st.1.1 st.1.2.1, st.1.2.2))) := by
      filter_upwards [hev_d] with st hd
      simp [partialXY_apply, (hasFDerivAt_sliceXY hd).fderiv, e1]
    have hpz_neg : (fun st : State ↦
        -derivZ (intensityHat I) (joinXY st.1.1 st.1.2.1) st.1.2.2) =ᶠ[𝓝 st₀]
        fun st ↦ -((ContinuousLinearMap.apply ℝ ℝ ez)
          (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2)
            (joinXY st.1.1 st.1.2.1, st.1.2.2))) := by
      filter_upwards [hev_d] with st hd
      rw [derivZ_apply, (hasDerivAt_sliceZ hd).deriv]; simp [ez]
    have hc_px : ContDiffAt ℝ 1
        (fun st : State ↦ -partialXY 0 (fun v ↦ intensityHat I v st.1.2.2)
          (joinXY st.1.1 st.1.2.1)) st₀ :=
      ((ContinuousLinearMap.apply ℝ ℝ e0).contDiff.contDiffAt.comp st₀
        hfd_c1).neg.congr_of_eventuallyEq hpx_neg
    have hc_py : ContDiffAt ℝ 1
        (fun st : State ↦ -partialXY 1 (fun v ↦ intensityHat I v st.1.2.2)
          (joinXY st.1.1 st.1.2.1)) st₀ :=
      ((ContinuousLinearMap.apply ℝ ℝ e1).contDiff.contDiffAt.comp st₀
        hfd_c1).neg.congr_of_eventuallyEq hpy_neg
    have hc_pz : ContDiffAt ℝ 1
        (fun st : State ↦ -derivZ (intensityHat I) (joinXY st.1.1 st.1.2.1) st.1.2.2) st₀ :=
      ((ContinuousLinearMap.apply ℝ ℝ ez).contDiff.contDiffAt.comp st₀
        hfd_c1).neg.congr_of_eventuallyEq hpz_neg
    have hc_p : ContDiffAt ℝ 1 (fun st : State ↦ st.2.2.1) st₀ :=
      contDiff_snd.snd.fst.contDiffAt
    have hc_q : ContDiffAt ℝ 1 (fun st : State ↦ st.2.2.2.1) st₀ :=
      contDiff_snd.snd.snd.fst.contDiffAt
    have hc_r : ContDiffAt ℝ 1 (fun st : State ↦ st.2.2.2.2) st₀ :=
      contDiff_snd.snd.snd.snd.contDiffAt
    exact (((contDiffAt_const.mul hc_p).prodMk
      ((contDiffAt_const.mul hc_q).prodMk contDiffAt_const)).prodMk
      ((((contDiffAt_const.mul (hc_p.pow 2)).sub (contDiffAt_const.mul (hc_q.pow 2))).add
        (contDiffAt_const.mul hc_r)).prodMk (hc_px.prodMk (hc_py.prodMk hc_pz))))
  obtain ⟨α, hα0, ε₁, hε₁, hα_ode⟩ :=
    hV_c1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (0 : ℝ)
  have hcont_coord : ContinuousAt (fun τ ↦ (joinXY (α τ).1.1 (α τ).1.2.1, (α τ).1.2.2)) 0 := by
    have hα_cont : ContinuousAt α 0 := (hα_ode 0 (by simp [hε₁])).continuousAt
    exact hcoord.continuous.continuousAt.comp hα_cont
  have hev_reg : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ 1
      (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2)
      (joinXY (α τ).1.1 (α τ).1.2.1, (α τ).1.2.2) := by
    have hev0 : ∀ᶠ y in 𝓝 ((fun τ ↦ (joinXY (α τ).1.1 (α τ).1.2.1, (α τ).1.2.2)) 0),
        ContDiffAt ℝ 1 (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2) y := by
      dsimp only
      rw [hα0]
      have hev2 : ∀ᶠ y in 𝓝 (joinXY x₀ y₀, 0),
          ContDiffAt ℝ 1 (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2) y :=
        (hIhat.eventually (by simp)).mono fun _ hy ↦ hy.of_le (by norm_num)
      simpa [st₀] using hev2
    exact hcont_coord.eventually hev0
  obtain ⟨ε₂, hε₂, hball_reg⟩ := Metric.mem_nhds_iff.mp hev_reg
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  let x : ℝ → ℝ := fun τ ↦ (α τ).1.1
  let y : ℝ → ℝ := fun τ ↦ (α τ).1.2.1
  let z : ℝ → ℝ := fun τ ↦ (α τ).1.2.2
  let s : ℝ → ℝ := fun τ ↦ (α τ).2.1
  let p : ℝ → ℝ := fun τ ↦ (α τ).2.2.1
  let q : ℝ → ℝ := fun τ ↦ (α τ).2.2.2.1
  let r : ℝ → ℝ := fun τ ↦ (α τ).2.2.2.2
  have hsub1 : Ioo (-ε) ε ⊆ Ioo (0 - ε₁) (0 + ε₁) := fun τ hτ ↦ by
    simp only [mem_Ioo, zero_sub, zero_add] at hτ ⊢
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hτ.1,
      lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
  have hchar : IsTPECharacteristic k I (Ioo (-ε) ε) x y z s p q r := by
    intro τ hτ
    have hd := hα_ode τ (hsub1 hτ)
    have hd1 := hasDerivAt_fst_comp hd
    have hd2 := hasDerivAt_snd_comp hd
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hasDerivAt_fst_comp hd1
    · exact hasDerivAt_fst_comp (hasDerivAt_snd_comp hd1)
    · exact hasDerivAt_snd_comp (hasDerivAt_snd_comp hd1)
    · exact hasDerivAt_fst_comp hd2
    · exact hasDerivAt_fst_comp (hasDerivAt_snd_comp hd2)
    · exact hasDerivAt_fst_comp (hasDerivAt_snd_comp (hasDerivAt_snd_comp hd2))
    · exact hasDerivAt_snd_comp (hasDerivAt_snd_comp (hasDerivAt_snd_comp hd2))
  have hinit : IsTPECharacteristicInitial k I g x₀ y₀ x y z s p q r := by
    simp [IsTPECharacteristicInitial, x, y, z, s, p, q, r, hα0, st₀]
  have hIhat_Ioo : ∀ τ ∈ Ioo (-ε) ε, ContDiffAt ℝ 1
      (fun u : EuclideanSpace ℝ (Fin 2) × ℝ ↦ intensityHat I u.1 u.2)
      (joinXY (x τ) (y τ), z τ) := by
    intro τ hτ
    apply hball_reg
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    simp only [mem_Ioo] at hτ
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hτ.1,
      lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩
  refine ⟨ε, x, y, z, s, p, q, r, hε, hchar, hinit, fun τ hτ ↦ ?_⟩
  rw [tpeHamiltonian_const_along_characteristic hchar hIhat_Ioo τ hτ 0 (by simp [hε])]
  exact tpeHamiltonian_at_zero_eq_zero hk hinit

end CharacteristicTheory

end Papers.arxiv_2406_14143
