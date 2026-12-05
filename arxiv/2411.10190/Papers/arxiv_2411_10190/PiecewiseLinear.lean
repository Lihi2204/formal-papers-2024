module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Burkart, Alastair N. Fletcher, Daniel
   A. Nicks, "Interpolating quasiregular power mappings", arXiv:2411.10190,
   https://arxiv.org/abs/2411.10190, DOI: https://doi.org/10.1090/tran/9529. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quasiregular.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Piecewise-Linear Interpolation Map on the Unit Prism

This module formalizes Lemma 3 of Burkart, Fletcher, and Nicks
(*Interpolating quasiregular power mappings*, `arXiv:2411.10190`), constructing the
orientation-preserving piecewise-linear map `alphaPrime` from the unit prism
$U = [-1, 1]^2 \times [0, 1]$ onto $V = [-3, 3]^2 \times [0, 3]$, its explicit inverse
`alphaPrimeInv`, its boundary and $D_4$-symmetry properties, and its `(36, 36)`-quasiregularity on
the open prism interior.

## Main declarations

- `Papers.arxiv_2411_10190.planeReflect`, `planeReflect_involutive`, `smul_planeReflect`:
  reflections in coordinate planes $\{x_i = a\}$.
- `Papers.arxiv_2411_10190.unitPrismU`, `targetPrismV`, `flapsF0`, `upperFacesU`,
  `verticalFacesV`: unit and target prism domains and boundary face subsets.
- `Papers.arxiv_2411_10190.alphaPrimeSector`, `alphaPrime`, `alphaPrimeInvSector`,
  `alphaPrimeInv`, `alphaDilatation`, `alphaPrimeHomeomorph`, `isQuasiregularOn_alphaPrime`:
  the piecewise-linear bi-Lipschitz homeomorphism $U \to V$, its explicit inverse, boundary
  identities, $D_4$ symmetries, and `(36, 36)`-quasiregularity on $\mathrm{int}(U)$.

## Source correspondence

- `BFN_interp.tex`:
  - `\label{eqn:dR}`: `smul_planeReflect`.
  - `\label{lem:1}`: `alphaPrime`, `alphaPrimeInv`, `alphaPrime_mapsTo`, `alphaPrime_bijOn`,
    `lipschitzOnWith_alphaPrime`, `alphaPrimeHomeomorph`, `alphaPrime_base`, `alphaPrime_top`,
    `alphaPrime_flapsF0`, `alphaPrime_upperFacesU`, `alphaPrime_zaxis`, `alphaPrime_symm_x0`,
    `alphaPrime_symm_x1`, `alphaPrime_symm_diag`, `alphaPrime_symm_antidiag`,
    `isQuasiregularOn_alphaPrime`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_10190

section PlaneReflections

/-- Reflection of $\mathbb{R}^3$ across the coordinate plane $\{x_i = a\}$ for $i \in \{0, 1\}$. -/
def planeReflect (i : Fin 2) (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦ if j = i.castSucc then 2 * a - x j else x j

/-- Definitional equation for `planeReflect`. -/
lemma planeReflect_def (i : Fin 2) (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    planeReflect i a x =
      WithLp.toLp 2 fun j : Fin 3 ↦ if j = i.castSucc then 2 * a - x j else x j := rfl

/-- Coordinate formula for `planeReflect`. -/
@[simp, grind =] lemma planeReflect_apply (i : Fin 2) (a : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (j : Fin 3) :
    planeReflect i a x j = if j = i.castSucc then 2 * a - x j else x j := rfl

/-- Every coordinate-plane reflection `planeReflect i a` is involutive. -/
theorem planeReflect_involutive (i : Fin 2) (a : ℝ) : Function.Involutive (planeReflect i a) := by
  intro x; ext j; simp only [planeReflect_apply]; split_ifs <;> ring

@[simp, grind =] lemma planeReflect_planeReflect (i : Fin 2) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : planeReflect i a (planeReflect i a x) = x :=
  planeReflect_involutive i a x

/-- Scaling equivariance $d \cdot R_{\{x_i = a\}}(x) = R_{\{x_i = da\}}(d \cdot x)$. -/
theorem smul_planeReflect (i : Fin 2) (a d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    d • planeReflect i a x = planeReflect i (d * a) (d • x) := by
  ext j; simp only [PiLp.smul_apply, smul_eq_mul, planeReflect_apply]; split_ifs <;> ring

/-- Coordinate-plane reflections in the $x_0$- and $x_1$-directions commute. -/
theorem planeReflect_comm (a b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    planeReflect 0 a (planeReflect 1 b x) = planeReflect 1 b (planeReflect 0 a x) := by
  ext j; fin_cases j <;> simp

/-- Every coordinate-plane reflection is an isometry of $\mathbb{R}^3$. -/
theorem isometry_planeReflect (i : Fin 2) (a : ℝ) : Isometry (planeReflect i a) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖planeReflect i a x - planeReflect i a y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, planeReflect_apply]
    split_ifs <;> ring
  nlinarith [norm_nonneg (planeReflect i a x - planeReflect i a y), norm_nonneg (x - y)]

end PlaneReflections

section AlphaPrimeDefs

/-- Unit prism $U = [-1, 1]^2 \times [0, 1] \subset \mathbb{R}^3$. -/
def unitPrismU : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1 ∧ x 2 ∈ Icc 0 1}

lemma unitPrismU_def :
    unitPrismU = {x : EuclideanSpace ℝ (Fin 3) |
      x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1 ∧ x 2 ∈ Icc 0 1} := rfl

@[simp, grind =] lemma mem_unitPrismU_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unitPrismU ↔ x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1 ∧ x 2 ∈ Icc 0 1 := Iff.rfl

/-- Target prism $V = [-3, 3]^2 \times [0, 3] \subset \mathbb{R}^3$. -/
def targetPrismV : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Icc (-3) 3 ∧ x 1 ∈ Icc (-3) 3 ∧ x 2 ∈ Icc 0 3}

lemma targetPrismV_def :
    targetPrismV = {x : EuclideanSpace ℝ (Fin 3) |
      x 0 ∈ Icc (-3) 3 ∧ x 1 ∈ Icc (-3) 3 ∧ x 2 ∈ Icc 0 3} := rfl

@[simp, grind =] lemma mem_targetPrismV_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ targetPrismV ↔ x 0 ∈ Icc (-3) 3 ∧ x 1 ∈ Icc (-3) 3 ∧ x 2 ∈ Icc 0 3 := Iff.rfl

/-- Lower half $F_0$ of the vertical faces of $U$ ($x_2 \le \frac{1}{2}$). -/
def flapsF0 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ unitPrismU | (|x 0| = 1 ∨ |x 1| = 1) ∧ x 2 ≤ 1 / 2}

lemma flapsF0_def :
    flapsF0 = {x ∈ unitPrismU | (|x 0| = 1 ∨ |x 1| = 1) ∧ x 2 ≤ 1 / 2} := rfl

@[simp, grind =] lemma mem_flapsF0_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ flapsF0 ↔ x ∈ unitPrismU ∧ (|x 0| = 1 ∨ |x 1| = 1) ∧ x 2 ≤ 1 / 2 := Iff.rfl

/-- Upper half of the vertical faces of $U$ ($\frac{1}{2} \le x_2$). -/
def upperFacesU : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ unitPrismU | (|x 0| = 1 ∨ |x 1| = 1) ∧ 1 / 2 ≤ x 2}

lemma upperFacesU_def :
    upperFacesU = {x ∈ unitPrismU | (|x 0| = 1 ∨ |x 1| = 1) ∧ 1 / 2 ≤ x 2} := rfl

@[simp, grind =] lemma mem_upperFacesU_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ upperFacesU ↔ x ∈ unitPrismU ∧ (|x 0| = 1 ∨ |x 1| = 1) ∧ 1 / 2 ≤ x 2 := Iff.rfl

/-- Vertical faces of the target prism $V$. -/
def verticalFacesV : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y ∈ targetPrismV | |y 0| = 3 ∨ |y 1| = 3}

lemma verticalFacesV_def :
    verticalFacesV = {y ∈ targetPrismV | |y 0| = 3 ∨ |y 1| = 3} := rfl

@[simp, grind =] lemma mem_verticalFacesV_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ verticalFacesV ↔ y ∈ targetPrismV ∧ (|y 0| = 3 ∨ |y 1| = 3) := Iff.rfl

/-- Explicit four-piece affine formula for $\alpha'$ on the fundamental wedge
$0 \le a \le b \le 1$, $0 \le z \le 1$. -/
noncomputable def alphaPrimeSector (a b z : ℝ) : ℝ × ℝ × ℝ :=
  if b + z ≤ 1 then (a, b, 3 * z)
  else if b + 2 * z ≤ 2 ∧ a + b + 2 * z ≤ 2 then (a, 5 * b + 4 * z - 4, 3 - 3 * b)
  else if b + 2 * z ≤ 2 then (3 * a + 2 * b + 4 * z - 4, 5 * b + 4 * z - 4, 3 - 3 * b)
  else (3 * a, 3 * b, 6 * z - 3)

lemma alphaPrimeSector_def (a b z : ℝ) :
    alphaPrimeSector a b z =
      if b + z ≤ 1 then (a, b, 3 * z)
      else if b + 2 * z ≤ 2 ∧ a + b + 2 * z ≤ 2 then (a, 5 * b + 4 * z - 4, 3 - 3 * b)
      else if b + 2 * z ≤ 2 then (3 * a + 2 * b + 4 * z - 4, 5 * b + 4 * z - 4, 3 - 3 * b)
      else (3 * a, 3 * b, 6 * z - 3) := rfl

/-- Piecewise-linear $D_4$-equivariant map $\alpha' : U \to V$ of the prism interpolation. -/
noncomputable def alphaPrime (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let s₀ : ℝ := if 0 ≤ x 0 then 1 else -1
  let s₁ : ℝ := if 0 ≤ x 1 then 1 else -1
  let a := min |x 0| |x 1|
  let b := max |x 0| |x 1|
  let uvw := alphaPrimeSector a b (x 2)
  if |x 0| ≤ |x 1| then WithLp.toLp 2 ![s₀ * uvw.1, s₁ * uvw.2.1, uvw.2.2]
  else WithLp.toLp 2 ![s₀ * uvw.2.1, s₁ * uvw.1, uvw.2.2]

lemma alphaPrime_def (x : EuclideanSpace ℝ (Fin 3)) :
    alphaPrime x =
      let s₀ : ℝ := if 0 ≤ x 0 then 1 else -1
      let s₁ : ℝ := if 0 ≤ x 1 then 1 else -1
      let a := min |x 0| |x 1|
      let b := max |x 0| |x 1|
      let uvw := alphaPrimeSector a b (x 2)
      if |x 0| ≤ |x 1| then WithLp.toLp 2 ![s₀ * uvw.1, s₁ * uvw.2.1, uvw.2.2]
      else WithLp.toLp 2 ![s₀ * uvw.2.1, s₁ * uvw.1, uvw.2.2] := rfl

/-- Explicit four-piece affine inverse of `alphaPrimeSector` on the target fundamental wedge
$0 \le u \le v \le 3$, $0 \le w \le 3$. -/
noncomputable def alphaPrimeInvSector (u v w : ℝ) : ℝ × ℝ × ℝ :=
  if 3 * v + w ≤ 3 then (u, v, w / 3)
  else if v + w ≤ 3 ∧ 2 * u + v + w ≤ 3 then (u, 1 - w / 3, (v - 1 + 5 * w / 3) / 4)
  else if v + w ≤ 3 then ((u - v - w + 3) / 3, 1 - w / 3, (v - 1 + 5 * w / 3) / 4)
  else (u / 3, v / 3, (w + 3) / 6)

lemma alphaPrimeInvSector_def (u v w : ℝ) :
    alphaPrimeInvSector u v w =
      if 3 * v + w ≤ 3 then (u, v, w / 3)
      else if v + w ≤ 3 ∧ 2 * u + v + w ≤ 3 then (u, 1 - w / 3, (v - 1 + 5 * w / 3) / 4)
      else if v + w ≤ 3 then ((u - v - w + 3) / 3, 1 - w / 3, (v - 1 + 5 * w / 3) / 4)
      else (u / 3, v / 3, (w + 3) / 6) := rfl

/-- Explicit $D_4$-equivariant inverse $\alpha'^{-1} : V \to U$ of `alphaPrime`. -/
noncomputable def alphaPrimeInv (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let s₀ : ℝ := if 0 ≤ y 0 then 1 else -1
  let s₁ : ℝ := if 0 ≤ y 1 then 1 else -1
  let u := min |y 0| |y 1|
  let v := max |y 0| |y 1|
  let abz := alphaPrimeInvSector u v (y 2)
  if |y 0| ≤ |y 1| then WithLp.toLp 2 ![s₀ * abz.1, s₁ * abz.2.1, abz.2.2]
  else WithLp.toLp 2 ![s₀ * abz.2.1, s₁ * abz.1, abz.2.2]

lemma alphaPrimeInv_def (y : EuclideanSpace ℝ (Fin 3)) :
    alphaPrimeInv y =
      let s₀ : ℝ := if 0 ≤ y 0 then 1 else -1
      let s₁ : ℝ := if 0 ≤ y 1 then 1 else -1
      let u := min |y 0| |y 1|
      let v := max |y 0| |y 1|
      let abz := alphaPrimeInvSector u v (y 2)
      if |y 0| ≤ |y 1| then WithLp.toLp 2 ![s₀ * abz.1, s₁ * abz.2.1, abz.2.2]
      else WithLp.toLp 2 ![s₀ * abz.2.1, s₁ * abz.1, abz.2.2] := rfl

/-- Explicit dilatation bound $K = 36$ for `alphaPrime` and `alpha`. -/
def alphaDilatation : ℝ := 36

lemma alphaDilatation_def : alphaDilatation = 36 := rfl

/-- Lower bound $1 \le \text{alphaDilatation}$. -/
lemma one_le_alphaDilatation : 1 ≤ alphaDilatation := by rw [alphaDilatation_def]; norm_num

end AlphaPrimeDefs

section AlphaPrimePrivateHelpers

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private def sgn (b : Bool) : ℝ := if b then 1 else -1
private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]
private lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]
private lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

private lemma norm_sq_e3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_e3_eq_of_sq {x y : E3} (h : ‖x‖ ^ 2 = ‖y‖ ^ 2) : ‖x‖ = ‖y‖ := by
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma norm_e3_le_of_sq {x y : E3} {C : ℝ} (hC : 0 ≤ C)
    (h : ‖x‖ ^ 2 ≤ C ^ 2 * ‖y‖ ^ 2) : ‖x‖ ≤ C * ‖y‖ := by
  have h0 : 0 ≤ C * ‖y‖ := mul_nonneg hC (norm_nonneg y)
  have h1 : ‖x‖ ^ 2 ≤ (C * ‖y‖) ^ 2 := by nlinarith
  nlinarith [norm_nonneg x]

private def d4Iso (s₀ s₁ sw : Bool) : E3 ≃ₗᵢ[ℝ] E3 :=
  { toFun := fun x ↦
      if sw then WithLp.toLp 2 ![sgn s₀ * x 1, sgn s₁ * x 0, x 2]
      else WithLp.toLp 2 ![sgn s₀ * x 0, sgn s₁ * x 1, x 2]
    invFun := fun y ↦
      if sw then WithLp.toLp 2 ![sgn s₁ * y 1, sgn s₀ * y 0, y 2]
      else WithLp.toLp 2 ![sgn s₀ * y 0, sgn s₁ * y 1, y 2]
    map_add' := fun x y ↦ by cases sw <;> ext j <;> fin_cases j <;> simp [mul_add]
    map_smul' := fun c x ↦ by cases sw <;> ext j <;> fin_cases j <;> simp [mul_left_comm]
    left_inv := fun x ↦ by
      cases sw <;> ext j <;> fin_cases j <;> simp [← mul_assoc, sgn_mul_self]
    right_inv := fun y ↦ by
      cases sw <;> ext j <;> fin_cases j <;> simp [← mul_assoc, sgn_mul_self]
    norm_map' := fun x ↦ norm_e3_eq_of_sq <| by
      rw [norm_sq_e3, norm_sq_e3]
      cases sw
      · change (sgn s₀ * x 0) ^ 2 + (sgn s₁ * x 1) ^ 2 + x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
        rw [mul_pow, mul_pow, sgn_sq, sgn_sq]; ring
      · change (sgn s₀ * x 1) ^ 2 + (sgn s₁ * x 0) ^ 2 + x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
        rw [mul_pow, mul_pow, sgn_sq, sgn_sq]; ring }

private lemma d4Iso_apply_false (s₀ s₁ : Bool) (x : E3) :
    d4Iso s₀ s₁ false x = WithLp.toLp 2 ![sgn s₀ * x 0, sgn s₁ * x 1, x 2] := rfl
private lemma d4Iso_apply_true (s₀ s₁ : Bool) (x : E3) :
    d4Iso s₀ s₁ true x = WithLp.toLp 2 ![sgn s₀ * x 1, sgn s₁ * x 0, x 2] := rfl

private def sectorW0 : Set E3 := {y | 0 ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 1 ≤ 1 ∧ 0 ≤ y 2 ∧ y 2 ≤ 1}
private def targetW0 : Set E3 := {y | 0 ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 1 ≤ 3 ∧ 0 ≤ y 2 ∧ y 2 ≤ 3}
private def vecOfTriple (t : ℝ × ℝ × ℝ) : E3 := WithLp.toLp 2 ![t.1, t.2.1, t.2.2]
private noncomputable def alphaPrimeSectorVec (y : E3) : E3 :=
  vecOfTriple (alphaPrimeSector (y 0) (y 1) (y 2))
private noncomputable def alphaPrimeInvSectorVec (y : E3) : E3 :=
  vecOfTriple (alphaPrimeInvSector (y 0) (y 1) (y 2))

private lemma exists_d4Iso_of_mem_prism {R : ℝ} {x : E3}
    (h0 : x 0 ∈ Icc (-R) R) (h1 : x 1 ∈ Icc (-R) R) (h2 : x 2 ∈ Icc 0 R) :
    ∃ (s₀ s₁ sw : Bool) (y : E3),
      0 ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 1 ≤ R ∧ 0 ≤ y 2 ∧ y 2 ≤ R ∧ d4Iso s₀ s₁ sw y = x := by
  classical
  let s₀ : Bool := decide (0 ≤ x 0)
  let s₁ : Bool := decide (0 ≤ x 1)
  let sw : Bool := decide (|x 1| < |x 0|)
  have hs₀ : sgn s₀ * |x 0| = x 0 := by
    by_cases h : 0 ≤ x 0
    · simp [s₀, sgn, h, abs_of_nonneg h]
    · simp [s₀, sgn, h, abs_of_neg (lt_of_not_ge h)]
  have hs₁ : sgn s₁ * |x 1| = x 1 := by
    by_cases h : 0 ≤ x 1
    · simp [s₁, sgn, h, abs_of_nonneg h]
    · simp [s₁, sgn, h, abs_of_neg (lt_of_not_ge h)]
  refine ⟨s₀, s₁, sw, WithLp.toLp 2 ![min |x 0| |x 1|, max |x 0| |x 1|, x 2],
    le_min (abs_nonneg _) (abs_nonneg _), min_le_max,
    max_le (abs_le.mpr h0) (abs_le.mpr h1), h2.1, h2.2, ?_⟩
  by_cases hlt : |x 1| < |x 0|
  · rw [show sw = true by simp [sw, hlt], d4Iso_apply_true]
    ext j; fin_cases j <;> simp [min_eq_right hlt.le, max_eq_left hlt.le, hs₀, hs₁]
  · have hle : |x 0| ≤ |x 1| := not_lt.mp hlt
    rw [show sw = false by simp [sw, hlt], d4Iso_apply_false]
    ext j; fin_cases j <;> simp [min_eq_left hle, max_eq_right hle, hs₀, hs₁]

private lemma sgn_mul_mem_Icc {R : ℝ} (b : Bool) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ R) :
    sgn b * t ∈ Icc (-R) R := by
  cases b <;> simp only [sgn, Bool.false_eq_true, ite_true, ite_false, one_mul, neg_one_mul] <;>
    exact ⟨by linarith, by linarith⟩

private lemma d4Iso_mem_unitPrismU {s₀ s₁ sw : Bool} {y : E3} (hy : y ∈ sectorW0) :
    d4Iso s₀ s₁ sw y ∈ unitPrismU := by
  rcases hy with ⟨h0, h01, h1, hz0, hz1⟩
  cases sw
  · exact ⟨sgn_mul_mem_Icc s₀ h0 (h01.trans h1), sgn_mul_mem_Icc s₁ (h0.trans h01) h1, hz0, hz1⟩
  · exact ⟨sgn_mul_mem_Icc s₀ (h0.trans h01) h1, sgn_mul_mem_Icc s₁ h0 (h01.trans h1), hz0, hz1⟩

private lemma d4Iso_mem_targetPrismV {s₀ s₁ sw : Bool} {y : E3} (hy : y ∈ targetW0) :
    d4Iso s₀ s₁ sw y ∈ targetPrismV := by
  rcases hy with ⟨h0, h01, h1, hz0, hz1⟩
  cases sw
  · exact ⟨sgn_mul_mem_Icc s₀ h0 (h01.trans h1), sgn_mul_mem_Icc s₁ (h0.trans h01) h1, hz0, hz1⟩
  · exact ⟨sgn_mul_mem_Icc s₀ (h0.trans h01) h1, sgn_mul_mem_Icc s₁ h0 (h01.trans h1), hz0, hz1⟩

private noncomputable def d4Extend (F : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ) (x : E3) : E3 :=
  let s₀ : ℝ := if 0 ≤ x 0 then 1 else -1
  let s₁ : ℝ := if 0 ≤ x 1 then 1 else -1
  let uvw := F (min |x 0| |x 1|) (max |x 0| |x 1|) (x 2)
  if |x 0| ≤ |x 1| then WithLp.toLp 2 ![s₀ * uvw.1, s₁ * uvw.2.1, uvw.2.2]
  else WithLp.toLp 2 ![s₀ * uvw.2.1, s₁ * uvw.1, uvw.2.2]

private lemma d4Extend_d4Iso {F : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ} {y : E3}
    (hy0 : 0 ≤ y 0) (hy01 : y 0 ≤ y 1)
    (hzero0 : y 0 = 0 → (F (y 0) (y 1) (y 2)).1 = 0)
    (hzero1 : y 1 = 0 → (F (y 0) (y 1) (y 2)).2.1 = 0)
    (hdiag : y 0 = y 1 → (F (y 0) (y 1) (y 2)).1 = (F (y 0) (y 1) (y 2)).2.1)
    (s₀ s₁ sw : Bool) :
    d4Extend F (d4Iso s₀ s₁ sw y) = d4Iso s₀ s₁ sw (vecOfTriple (F (y 0) (y 1) (y 2))) := by
  have hy1 : 0 ≤ y 1 := hy0.trans hy01
  have hsgn_mul : ∀ (b : Bool) {t r : ℝ}, 0 ≤ t → (t = 0 → r = 0) →
      (if 0 ≤ sgn b * t then (1 : ℝ) else -1) * r = sgn b * r := fun b t r ht hr ↦ by
    rcases ht.eq_or_lt with rfl | htpos
    · simp [hr rfl]
    · cases b <;> simp [sgn, htpos.le, not_le.mpr (neg_lt_zero.mpr htpos)]
  cases sw
  · have habs0 : |(d4Iso s₀ s₁ false y) 0| = y 0 := by
      simp [d4Iso_apply_false, abs_mul, abs_sgn, abs_of_nonneg hy0]
    have habs1 : |(d4Iso s₀ s₁ false y) 1| = y 1 := by
      simp [d4Iso_apply_false, abs_mul, abs_sgn, abs_of_nonneg hy1]
    have h2 : (d4Iso s₀ s₁ false y) 2 = y 2 := rfl
    rw [d4Extend]
    simp only [habs0, habs1, h2, hy01, ite_true, min_eq_left hy01, max_eq_right hy01]
    ext j; fin_cases j
    · exact hsgn_mul s₀ hy0 hzero0
    · exact hsgn_mul s₁ hy1 hzero1
    · rfl
  · have habs0 : |(d4Iso s₀ s₁ true y) 0| = y 1 := by
      simp [d4Iso_apply_true, abs_mul, abs_sgn, abs_of_nonneg hy1]
    have habs1 : |(d4Iso s₀ s₁ true y) 1| = y 0 := by
      simp [d4Iso_apply_true, abs_mul, abs_sgn, abs_of_nonneg hy0]
    have h2 : (d4Iso s₀ s₁ true y) 2 = y 2 := rfl
    rw [d4Extend]
    simp only [habs0, habs1, h2, min_eq_right hy01, max_eq_left hy01]
    rcases hy01.eq_or_lt with heq | hlt
    · simp only [heq.ge, ite_true]
      ext j; fin_cases j
      · change (if 0 ≤ sgn s₀ * y 1 then (1 : ℝ) else -1) * (F (y 0) (y 1) (y 2)).1 =
          sgn s₀ * (F (y 0) (y 1) (y 2)).2.1
        rw [hdiag heq]; exact hsgn_mul s₀ hy1 hzero1
      · change (if 0 ≤ sgn s₁ * y 0 then (1 : ℝ) else -1) * (F (y 0) (y 1) (y 2)).2.1 =
          sgn s₁ * (F (y 0) (y 1) (y 2)).1
        rw [← hdiag heq]; exact hsgn_mul s₁ hy0 hzero0
      · rfl
    · simp only [not_le.mpr hlt, ite_false]
      ext j; fin_cases j
      · exact hsgn_mul s₀ hy1 hzero1
      · exact hsgn_mul s₁ hy0 hzero0
      · rfl

private lemma alphaPrimeSector_props {a b z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    let t := alphaPrimeSector a b z
    0 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ 3 ∧ 0 ≤ t.2.2 ∧ t.2.2 ≤ 3 ∧
      (a = 0 → t.1 = 0) ∧ (b = 0 → t.2.1 = 0) ∧ (a = b → t.1 = t.2.1) := by
  dsimp only [alphaPrimeSector]
  split_ifs with h1 h2 h3
  · exact ⟨ha, hab, by linarith, by linarith, by linarith, id, id, id⟩
  · exact ⟨ha, by linarith, by linarith, by linarith, by linarith, id, fun _ ↦ by linarith,
      fun _ ↦ by linarith⟩
  · have h2' : 2 < a + b + 2 * z := lt_of_not_ge fun h ↦ h2 ⟨h3, h⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun _ ↦ by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun _ ↦ by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩

private lemma alphaPrimeInvSector_props {u v w : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 3)
    (hw0 : 0 ≤ w) (hw3 : w ≤ 3) :
    let t := alphaPrimeInvSector u v w
    0 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ 1 ∧ 0 ≤ t.2.2 ∧ t.2.2 ≤ 1 ∧
      (u = 0 → t.1 = 0) ∧ (v = 0 → t.2.1 = 0) ∧ (u = v → t.1 = t.2.1) := by
  dsimp only [alphaPrimeInvSector]
  split_ifs with h1 h2 h3
  · exact ⟨hu, huv, by linarith, by linarith, by linarith, id, id, id⟩
  · exact ⟨hu, by linarith, by linarith, by linarith, by linarith, id, fun _ ↦ by linarith,
      fun _ ↦ by linarith⟩
  · have h2' : 3 < 2 * u + v + w := lt_of_not_ge fun h ↦ h2 ⟨h3, h⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun _ ↦ by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun _ ↦ by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩

private lemma alphaPrime_d4Iso {y : E3} (hy : y ∈ sectorW0) (s₀ s₁ sw : Bool) :
    alphaPrime (d4Iso s₀ s₁ sw y) = d4Iso s₀ s₁ sw (alphaPrimeSectorVec y) := by
  have hp := alphaPrimeSector_props hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2
  exact d4Extend_d4Iso hy.1 hy.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2 s₀ s₁ sw

private lemma alphaPrimeInv_d4Iso {y : E3} (hy : y ∈ targetW0) (s₀ s₁ sw : Bool) :
    alphaPrimeInv (d4Iso s₀ s₁ sw y) = d4Iso s₀ s₁ sw (alphaPrimeInvSectorVec y) := by
  have hp := alphaPrimeInvSector_props hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2
  exact d4Extend_d4Iso hy.1 hy.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2 s₀ s₁ sw

private lemma alphaPrimeSectorVec_mapsTo {y : E3} (hy : y ∈ sectorW0) :
    alphaPrimeSectorVec y ∈ targetW0 := by
  have hp := alphaPrimeSector_props hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩

private lemma alphaPrimeInvSectorVec_mapsTo {y : E3} (hy : y ∈ targetW0) :
    alphaPrimeInvSectorVec y ∈ sectorW0 := by
  have hp := alphaPrimeInvSector_props hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩

private lemma alphaPrimeInvSector_alphaPrimeSector {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (z : ℝ) :
    let t := alphaPrimeSector a b z
    alphaPrimeInvSector t.1 t.2.1 t.2.2 = (a, b, z) := by
  dsimp only [alphaPrimeSector]
  split_ifs with h1 h2 h3
  · dsimp only [alphaPrimeInvSector]; split_ifs <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> linarith
  · rcases h2 with ⟨h2a, h2b⟩
    have hc1 : ¬ 3 * (5 * b + 4 * z - 4) + (3 - 3 * b) ≤ 3 := by linarith
    have hc2 : 5 * b + 4 * z - 4 + (3 - 3 * b) ≤ 3 ∧
        2 * a + (5 * b + 4 * z - 4) + (3 - 3 * b) ≤ 3 := ⟨by linarith, by linarith⟩
    simp only [alphaPrimeInvSector, hc1, hc2, and_self, ite_false, ite_true]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> linarith
  · have h2' : 2 < a + b + 2 * z := lt_of_not_ge fun h ↦ h2 ⟨h3, h⟩
    dsimp only [alphaPrimeInvSector]; split_ifs <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> linarith
  · dsimp only [alphaPrimeInvSector]; split_ifs <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> linarith

private lemma alphaPrimeSector_alphaPrimeInvSector (u v : ℝ) {w : ℝ} (hw3 : w ≤ 3) :
    let t := alphaPrimeInvSector u v w
    alphaPrimeSector t.1 t.2.1 t.2.2 = (u, v, w) := by
  dsimp only [alphaPrimeInvSector]
  split_ifs with h1 h2 h3
  · dsimp only [alphaPrimeSector]; split_ifs <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> linarith
  · rcases h2 with ⟨h2a, h2b⟩
    have hc1 : ¬ (1 - w / 3) + (v - 1 + 5 * w / 3) / 4 ≤ 1 := by linarith
    have hc2 : (1 - w / 3) + 2 * ((v - 1 + 5 * w / 3) / 4) ≤ 2 ∧
        u + (1 - w / 3) + 2 * ((v - 1 + 5 * w / 3) / 4) ≤ 2 := ⟨by linarith, by linarith⟩
    simp only [alphaPrimeSector, hc1, hc2, and_self, ite_false, ite_true]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> linarith
  · have h2' : 3 < 2 * u + v + w := lt_of_not_ge fun h ↦ h2 ⟨h3, h⟩
    dsimp only [alphaPrimeSector]; split_ifs <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> linarith
  · dsimp only [alphaPrimeSector]; split_ifs <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> linarith

private lemma lipschitzOnWith_of_finite_closed_cover {ι : Type*} [Finite ι]
    {f : E3 → E3} {S : Set E3} {C : ι → Set E3} {K : ℝ≥0}
    (hS : Convex ℝ S) (hC_closed : ∀ i, IsClosed (C i)) (hcover : S ⊆ ⋃ i, C i)
    (hlip : ∀ i, LipschitzOnWith K f (S ∩ C i)) :
    LipschitzOnWith K f S := by
  classical
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  let γ : ℝ → E3 := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦
    hS hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_dist : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t| * dist x y := fun s t ↦ by
    have hsub : γ s - γ t = (s - t) • (y - x) := by dsimp only [γ]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm y x]
  let g : ℝ → E3 := f ∘ γ
  let M : ℝ := (K : ℝ) * dist x y
  let A : ι → Set ℝ := fun i ↦ Icc (0 : ℝ) 1 ∩ γ ⁻¹' C i
  have hA_closed : ∀ i, IsClosed (A i) := fun i ↦
    isClosed_Icc.inter ((hC_closed i).preimage hγ_cont)
  have hA_cover : Icc (0 : ℝ) 1 ⊆ ⋃ i, A i := fun t ht ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (hγ_mem t ht))
    exact mem_iUnion.mpr ⟨i, ht, hi⟩
  have hA_lip : ∀ i, ∀ s ∈ A i, ∀ t ∈ A i, dist (g s) (g t) ≤ M * |s - t| := by
    intro i s hs t ht
    have h := (lipschitzOnWith_iff_dist_le_mul.mp (hlip i)) (γ s) ⟨hγ_mem s hs.1, hs.2⟩
      (γ t) ⟨hγ_mem t ht.1, ht.2⟩
    simpa only [g, M, Function.comp_apply, hγ_dist, mul_comm |s - t|, mul_assoc] using h
  let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | dist (g t) (g 0) ≤ M * t}
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simp⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  let s : ℝ := sSup T
  have hs0 : 0 ≤ s := le_csSup hT_bdd h0T
  have hs1 : s ≤ 1 := csSup_le ⟨0, h0T⟩ fun _ ht ↦ ht.1.2
  have hclaim : ∀ u : ℕ → ℝ, (∀ n, u n ∈ Icc (0 : ℝ) 1) → Tendsto u atTop (𝓝 s) →
      ∃ i, s ∈ A i ∧ ∃ n, u n ∈ A i := fun u hu hlim ↦ by
    choose c hc using fun n ↦ mem_iUnion.mp (hA_cover (hu n))
    obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber c
    have hiS : (c ⁻¹' {i}).Infinite := Set.infinite_coe_iff.mp hi
    obtain ⟨n₀, hn₀⟩ := hiS.nonempty
    refine ⟨i, (hA_closed i).closure_eq ▸ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, n₀,
      hn₀ ▸ hc n₀⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    obtain ⟨n, hn_mem, hn_gt⟩ := hiS.exists_gt N
    exact ⟨u n, hn_mem ▸ hc n, by rw [dist_comm]; exact hN n hn_gt.le⟩
  have hsT : s ∈ T := by
    have hex : ∀ n : ℕ, ∃ t ∈ T, s - 1 / ((n : ℝ) + 1) < t := fun n ↦
      exists_lt_of_lt_csSup ⟨0, h0T⟩ (sub_lt_self s (by positivity))
    choose u huT hu_gt using hex
    have hu_le : ∀ n, u n ≤ s := fun n ↦ le_csSup hT_bdd (huT n)
    have hlim : Tendsto u atTop (𝓝 s) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ s - 1 / ((n : ℝ) + 1))
        (h := fun _ ↦ s) ?_ tendsto_const_nhds (fun n ↦ (hu_gt n).le) hu_le
      simpa [sub_zero] using
        (tendsto_const_nhds (x := s)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨i, hsi, n, hni⟩ := hclaim u (fun n ↦ (huT n).1) hlim
    refine ⟨⟨hs0, hs1⟩, ?_⟩
    calc dist (g s) (g 0) ≤ dist (g s) (g (u n)) + dist (g (u n)) (g 0) := dist_triangle _ _ _
      _ ≤ M * |s - u n| + M * u n := add_le_add (hA_lip i s hsi (u n) hni) (huT n).2
      _ = M * s := by rw [abs_of_nonneg (sub_nonneg.mpr (hu_le n))]; ring
  have hs_eq : s = 1 := by
    by_contra hne
    have hlt : s < 1 := lt_of_le_of_ne hs1 hne
    let v : ℕ → ℝ := fun n ↦ s + (1 - s) / ((n : ℝ) + 1)
    have hv_gt : ∀ n, s < v n := fun n ↦ by
      have : (0 : ℝ) < (1 - s) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hlt) (by positivity)
      dsimp only [v]; linarith
    have hv_le : ∀ n, v n ≤ 1 := fun n ↦ by
      have : (1 - s) / ((n : ℝ) + 1) ≤ 1 - s := div_le_self (sub_nonneg.mpr hlt.le) (by linarith)
      dsimp only [v]; linarith
    have hlim : Tendsto v atTop (𝓝 s) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 - s) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((1 - s) * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [v, div_eq_mul_inv] using (tendsto_const_nhds (x := s)).add h0
    obtain ⟨j, hsj, n, hnj⟩ := hclaim v (fun n ↦ ⟨hs0.trans (hv_gt n).le, hv_le n⟩) hlim
    have hvT : v n ∈ T := ⟨⟨hs0.trans (hv_gt n).le, hv_le n⟩, by
      calc dist (g (v n)) (g 0) ≤ dist (g (v n)) (g s) + dist (g s) (g 0) := dist_triangle _ _ _
        _ ≤ M * |v n - s| + M * s := add_le_add (hA_lip j (v n) hnj s hsj) hsT.2
        _ = M * v n := by rw [abs_of_nonneg (sub_nonneg.mpr (hv_gt n).le)]; ring⟩
    linarith [le_csSup hT_bdd hvT, hv_gt n]
  have h1T : (1 : ℝ) ∈ T := hs_eq ▸ hsT
  simpa only [g, Function.comp_apply, show γ 0 = x by simp [γ], show γ 1 = y by simp [γ],
    M, mul_one, dist_comm (f y)] using h1T.2

private noncomputable def linPiece1 : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y ↦ WithLp.toLp 2 ![y 0, y 1, 3 * y 2]
      invFun := fun y ↦ WithLp.toLp 2 ![y 0, y 1, y 2 / 3]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp; ring
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp; ring
      left_inv := fun x ↦ by ext j; fin_cases j <;> simp
      right_inv := fun y ↦ by ext j; fin_cases j <;> simp; ring }

private noncomputable def linPiece2 : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y ↦ WithLp.toLp 2 ![y 0, 5 * y 1 + 4 * y 2, -3 * y 1]
      invFun := fun y ↦ WithLp.toLp 2 ![y 0, -y 2 / 3, (y 1 + 5 * y 2 / 3) / 4]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp <;> ring
      left_inv := fun x ↦ by ext j; fin_cases j <;> simp; ring
      right_inv := fun y ↦ by ext j; fin_cases j <;> simp <;> ring }

private noncomputable def linPiece3 : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y ↦ WithLp.toLp 2 ![3 * y 0 + 2 * y 1 + 4 * y 2, 5 * y 1 + 4 * y 2, -3 * y 1]
      invFun := fun y ↦ WithLp.toLp 2 ![(y 0 - y 1 - y 2) / 3, -y 2 / 3, (y 1 + 5 * y 2 / 3) / 4]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp <;> ring
      left_inv := fun x ↦ by ext j; fin_cases j <;> simp <;> ring
      right_inv := fun y ↦ by ext j; fin_cases j <;> simp <;> ring }

private noncomputable def linPiece4 : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y ↦ WithLp.toLp 2 ![3 * y 0, 3 * y 1, 6 * y 2]
      invFun := fun y ↦ WithLp.toLp 2 ![y 0 / 3, y 1 / 3, y 2 / 6]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp <;> ring
      left_inv := fun x ↦ by ext j; fin_cases j <;> simp
      right_inv := fun y ↦ by ext j; fin_cases j <;> simp <;> ring }

private noncomputable def affPiece1 (y : E3) : E3 := linPiece1 y
private noncomputable def affPiece2 (y : E3) : E3 := linPiece2 y + WithLp.toLp 2 ![0, -4, 3]
private noncomputable def affPiece3 (y : E3) : E3 := linPiece3 y + WithLp.toLp 2 ![-4, -4, 3]
private noncomputable def affPiece4 (y : E3) : E3 := linPiece4 y + WithLp.toLp 2 ![0, 0, -3]

private noncomputable def invAffPiece1 (y : E3) : E3 := linPiece1.symm y
private noncomputable def invAffPiece2 (y : E3) : E3 :=
  linPiece2.symm y + WithLp.toLp 2 ![0, 1, -1 / 4]
private noncomputable def invAffPiece3 (y : E3) : E3 :=
  linPiece3.symm y + WithLp.toLp 2 ![1, 1, -1 / 4]
private noncomputable def invAffPiece4 (y : E3) : E3 :=
  linPiece4.symm y + WithLp.toLp 2 ![0, 0, 1 / 2]

private lemma alphaPrimeSectorVec_eq_piece1 {y : E3} (h : y 1 + y 2 ≤ 1) :
    alphaPrimeSectorVec y = affPiece1 y := by
  ext j; fin_cases j <;>
    simp [alphaPrimeSectorVec, alphaPrimeSector, vecOfTriple, affPiece1, linPiece1, h]

private lemma alphaPrimeSectorVec_eq_piece2 {y : E3}
    (h1 : 1 ≤ y 1 + y 2) (h2 : y 1 + 2 * y 2 ≤ 2) (h3 : y 0 + y 1 + 2 * y 2 ≤ 2) :
    alphaPrimeSectorVec y = affPiece2 y := by
  dsimp only [alphaPrimeSectorVec, alphaPrimeSector, vecOfTriple]
  split_ifs with ha hb
  · ext j; fin_cases j <;> simp [affPiece2, linPiece2] <;> linarith
  · ext j; fin_cases j <;> simp [affPiece2, linPiece2] <;> ring
  · exact (hb ⟨h2, h3⟩).elim

private lemma alphaPrimeSectorVec_eq_piece3 {y : E3} (hy : y ∈ sectorW0)
    (h2 : y 1 + 2 * y 2 ≤ 2) (h3 : 2 ≤ y 0 + y 1 + 2 * y 2) :
    alphaPrimeSectorVec y = affPiece3 y := by
  have hy01 := hy.2.1
  dsimp only [alphaPrimeSectorVec, alphaPrimeSector, vecOfTriple]
  split_ifs with ha hb
  · ext j; fin_cases j <;> simp [affPiece3, linPiece3] <;> linarith
  · ext j; fin_cases j <;> simp [affPiece3, linPiece3] <;> linarith
  · ext j; fin_cases j <;> simp [affPiece3, linPiece3] <;> ring

private lemma alphaPrimeSectorVec_eq_piece4 {y : E3} (hy : y ∈ sectorW0)
    (h2 : 2 ≤ y 1 + 2 * y 2) : alphaPrimeSectorVec y = affPiece4 y := by
  rcases hy with ⟨h0, h01, h1, hz0, hz1⟩
  dsimp only [alphaPrimeSectorVec, alphaPrimeSector, vecOfTriple]
  split_ifs with ha hb
  · ext j; fin_cases j <;> simp [affPiece4, linPiece4] <;> linarith
  · ext j; fin_cases j <;> simp [affPiece4, linPiece4] <;> linarith
  · ext j; fin_cases j <;> simp [affPiece4, linPiece4] <;> linarith
  · ext j; fin_cases j <;> simp [affPiece4, linPiece4]; ring

private lemma alphaPrimeInvSectorVec_eq_piece1 {y : E3} (h : 3 * y 1 + y 2 ≤ 3) :
    alphaPrimeInvSectorVec y = invAffPiece1 y := by
  ext j; fin_cases j <;>
    simp [alphaPrimeInvSectorVec, alphaPrimeInvSector, vecOfTriple, invAffPiece1, linPiece1, h]

private lemma alphaPrimeInvSectorVec_eq_piece2 {y : E3}
    (h1 : 3 ≤ 3 * y 1 + y 2) (h2 : y 1 + y 2 ≤ 3) (h3 : 2 * y 0 + y 1 + y 2 ≤ 3) :
    alphaPrimeInvSectorVec y = invAffPiece2 y := by
  dsimp only [alphaPrimeInvSectorVec, alphaPrimeInvSector, vecOfTriple]
  split_ifs with ha hb
  · ext j; fin_cases j <;> simp [invAffPiece2, linPiece2] <;> linarith
  · ext j; fin_cases j <;> simp [invAffPiece2, linPiece2] <;> ring
  · exact (hb ⟨h2, h3⟩).elim

private lemma alphaPrimeInvSectorVec_eq_piece3 {y : E3} (hy : y ∈ targetW0)
    (h2 : y 1 + y 2 ≤ 3) (h3 : 3 ≤ 2 * y 0 + y 1 + y 2) :
    alphaPrimeInvSectorVec y = invAffPiece3 y := by
  have hy01 := hy.2.1
  dsimp only [alphaPrimeInvSectorVec, alphaPrimeInvSector, vecOfTriple]
  split_ifs with ha hb
  · ext j; fin_cases j <;> simp [invAffPiece3, linPiece3] <;> linarith
  · ext j; fin_cases j <;> simp [invAffPiece3, linPiece3] <;> linarith
  · ext j; fin_cases j <;> simp [invAffPiece3, linPiece3] <;> ring

private lemma alphaPrimeInvSectorVec_eq_piece4 {y : E3} (hy : y ∈ targetW0)
    (h2 : 3 ≤ y 1 + y 2) : alphaPrimeInvSectorVec y = invAffPiece4 y := by
  rcases hy with ⟨h0, h01, h1, hz0, hz1⟩
  dsimp only [alphaPrimeInvSectorVec, alphaPrimeInvSector, vecOfTriple]
  split_ifs with ha hb
  · ext j; fin_cases j <;> simp [invAffPiece4, linPiece4] <;> linarith
  · ext j; fin_cases j <;> simp [invAffPiece4, linPiece4] <;> linarith
  · ext j; fin_cases j <;> simp [invAffPiece4, linPiece4] <;> linarith
  · ext j; fin_cases j <;> simp [invAffPiece4, linPiece4]; ring

private lemma linPiece1_norm_sq (x : E3) : ‖linPiece1 x‖ ^ 2 ≤ 3 ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_sq_e3, norm_sq_e3]; change x 0 ^ 2 + x 1 ^ 2 + (3 * x 2) ^ 2 ≤ _
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
private lemma linPiece1_symm_norm_sq (x : E3) : ‖linPiece1.symm x‖ ^ 2 ≤ 1 ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_sq_e3, norm_sq_e3]; change x 0 ^ 2 + x 1 ^ 2 + (x 2 / 3) ^ 2 ≤ _
  nlinarith [sq_nonneg (x 2)]

private lemma linPiece2_norm_sq (x : E3) : ‖linPiece2 x‖ ^ 2 ≤ 7 ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_sq_e3, norm_sq_e3]
  change x 0 ^ 2 + (5 * x 1 + 4 * x 2) ^ 2 + (-3 * x 1) ^ 2 ≤ _
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (3 * x 1 - 4 * x 2)]
private lemma linPiece2_symm_norm_sq (x : E3) : ‖linPiece2.symm x‖ ^ 2 ≤ 1 ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_sq_e3, norm_sq_e3]
  change x 0 ^ 2 + (-x 2 / 3) ^ 2 + ((x 1 + 5 * x 2 / 3) / 4) ^ 2 ≤ _
  nlinarith [sq_nonneg (x 1 - x 2), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma linPiece3_norm_sq (x : E3) : ‖linPiece3 x‖ ^ 2 ≤ 9 ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_sq_e3, norm_sq_e3]
  change (3 * x 0 + 2 * x 1 + 4 * x 2) ^ 2 + (5 * x 1 + 4 * x 2) ^ 2 + (-3 * x 1) ^ 2 ≤ _
  have h1 : (3 * x 0 + 2 * x 1 + 4 * x 2) ^ 2 ≤ 29 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    nlinarith [sq_nonneg (2 * x 0 - 3 * x 1), sq_nonneg (4 * x 0 - 3 * x 2),
      sq_nonneg (4 * x 1 - 2 * x 2)]
  have h2 : (5 * x 1 + 4 * x 2) ^ 2 ≤ 41 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (4 * x 1 - 5 * x 2)]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
private lemma linPiece3_symm_norm_sq (x : E3) : ‖linPiece3.symm x‖ ^ 2 ≤ 1 ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_sq_e3, norm_sq_e3]
  change ((x 0 - x 1 - x 2) / 3) ^ 2 + (-x 2 / 3) ^ 2 + ((x 1 + 5 * x 2 / 3) / 4) ^ 2 ≤ _
  have h1 : (x 0 - x 1 - x 2) ^ 2 ≤ 3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + x 2), sq_nonneg (x 1 - x 2)]
  have h2 : (3 * x 1 + 5 * x 2) ^ 2 ≤ 34 * (x 1 ^ 2 + x 2 ^ 2) := by
    nlinarith [sq_nonneg (5 * x 1 - 3 * x 2)]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma linPiece4_norm_sq (x : E3) : ‖linPiece4 x‖ ^ 2 ≤ 6 ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_sq_e3, norm_sq_e3]; change (3 * x 0) ^ 2 + (3 * x 1) ^ 2 + (6 * x 2) ^ 2 ≤ _
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
private lemma linPiece4_symm_norm_sq (x : E3) : ‖linPiece4.symm x‖ ^ 2 ≤ (1 / 3) ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_sq_e3, norm_sq_e3]; change (x 0 / 3) ^ 2 + (x 1 / 3) ^ 2 + (x 2 / 6) ^ 2 ≤ _
  nlinarith [sq_nonneg (x 2)]

private lemma lipschitzWith_add_const_of_sq {A : E3 ≃L[ℝ] E3} {c : E3} {K : ℝ≥0}
    (h : ∀ x : E3, ‖A x‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖x‖ ^ 2) :
    LipschitzWith K (fun x ↦ A x + c) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
  exact norm_e3_le_of_sq K.coe_nonneg (h (x - y))

private lemma lipschitzOnWith_congr_set {f g : E3 → E3} {S : Set E3} {K : ℝ≥0}
    (h : LipschitzOnWith K g S) (heq : EqOn f g S) : LipschitzOnWith K f S := by
  rw [lipschitzOnWith_iff_dist_le_mul] at h ⊢
  intro x hx y hy; rw [heq hx, heq hy]; exact h x hx y hy

private lemma convex_sectorW0 : Convex ℝ sectorW0 := fun _ hx _ hy _ _ ha hb hab ↦
  ⟨by simp; nlinarith [hx.1, hy.1], by simp; nlinarith [hx.2.1, hy.2.1],
    by simp; nlinarith [hx.2.2.1, hy.2.2.1], by simp; nlinarith [hx.2.2.2.1, hy.2.2.2.1],
    by simp; nlinarith [hx.2.2.2.2, hy.2.2.2.2]⟩

private lemma convex_targetW0 : Convex ℝ targetW0 := fun _ hx _ hy _ _ ha hb hab ↦
  ⟨by simp; nlinarith [hx.1, hy.1], by simp; nlinarith [hx.2.1, hy.2.1],
    by simp; nlinarith [hx.2.2.1, hy.2.2.1], by simp; nlinarith [hx.2.2.2.1, hy.2.2.2.1],
    by simp; nlinarith [hx.2.2.2.2, hy.2.2.2.2]⟩

private lemma lipschitzOnWith_alphaPrimeSectorVec :
    LipschitzOnWith 9 alphaPrimeSectorVec sectorW0 := by
  let C : Fin 4 → Set E3 := ![
    {y | y 1 + y 2 ≤ 1},
    {y | 1 ≤ y 1 + y 2 ∧ y 1 + 2 * y 2 ≤ 2 ∧ y 0 + y 1 + 2 * y 2 ≤ 2},
    {y | y 1 + 2 * y 2 ≤ 2 ∧ 2 ≤ y 0 + y 1 + 2 * y 2},
    {y | 2 ≤ y 1 + 2 * y 2}]
  have hc0 : Continuous fun y : E3 ↦ y 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun y : E3 ↦ y 1 := PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous fun y : E3 ↦ y 2 := PiLp.continuous_apply 2 _ 2
  refine lipschitzOnWith_of_finite_closed_cover convex_sectorW0 (C := C) ?_ ?_ ?_
  · intro i; fin_cases i
    · exact isClosed_le (hc1.add hc2) continuous_const
    · exact (isClosed_le continuous_const (hc1.add hc2)).inter
        ((isClosed_le (hc1.add (continuous_const.mul hc2)) continuous_const).inter
          (isClosed_le ((hc0.add hc1).add (continuous_const.mul hc2)) continuous_const))
    · exact (isClosed_le (hc1.add (continuous_const.mul hc2)) continuous_const).inter
        (isClosed_le continuous_const ((hc0.add hc1).add (continuous_const.mul hc2)))
    · exact isClosed_le continuous_const (hc1.add (continuous_const.mul hc2))
  · intro y _; refine mem_iUnion.mpr ?_
    by_cases h1 : y 1 + y 2 ≤ 1
    · exact ⟨0, h1⟩
    · by_cases h2 : y 1 + 2 * y 2 ≤ 2
      · by_cases h3 : y 0 + y 1 + 2 * y 2 ≤ 2
        · exact ⟨1, le_of_not_ge h1, h2, h3⟩
        · exact ⟨2, h2, le_of_not_ge h3⟩
      · exact ⟨3, le_of_not_ge h2⟩
  · intro i; fin_cases i
    · exact lipschitzOnWith_congr_set
        (lipschitzWith_add_const_of_sq (A := linPiece1) (c := 0) (K := 9) fun x ↦
          (linPiece1_norm_sq x).trans (by norm_num; nlinarith [sq_nonneg ‖x‖])).lipschitzOnWith
        fun y hy ↦ by simpa [affPiece1] using alphaPrimeSectorVec_eq_piece1 hy.2
    · exact lipschitzOnWith_congr_set
        (lipschitzWith_add_const_of_sq (A := linPiece2) (K := 9) fun x ↦
          (linPiece2_norm_sq x).trans (by norm_num; nlinarith [sq_nonneg ‖x‖])).lipschitzOnWith
        fun y hy ↦ alphaPrimeSectorVec_eq_piece2 hy.2.1 hy.2.2.1 hy.2.2.2
    · exact lipschitzOnWith_congr_set
        (lipschitzWith_add_const_of_sq (A := linPiece3) (K := 9)
          linPiece3_norm_sq).lipschitzOnWith
        fun y hy ↦ alphaPrimeSectorVec_eq_piece3 hy.1 hy.2.1 hy.2.2
    · exact lipschitzOnWith_congr_set
        (lipschitzWith_add_const_of_sq (A := linPiece4) (K := 9) fun x ↦
          (linPiece4_norm_sq x).trans (by norm_num; nlinarith [sq_nonneg ‖x‖])).lipschitzOnWith
        fun y hy ↦ alphaPrimeSectorVec_eq_piece4 hy.1 hy.2

private lemma lipschitzOnWith_alphaPrimeInvSectorVec :
    LipschitzOnWith 1 alphaPrimeInvSectorVec targetW0 := by
  let C : Fin 4 → Set E3 := ![
    {y | 3 * y 1 + y 2 ≤ 3},
    {y | 3 ≤ 3 * y 1 + y 2 ∧ y 1 + y 2 ≤ 3 ∧ 2 * y 0 + y 1 + y 2 ≤ 3},
    {y | y 1 + y 2 ≤ 3 ∧ 3 ≤ 2 * y 0 + y 1 + y 2},
    {y | 3 ≤ y 1 + y 2}]
  have hc0 : Continuous fun y : E3 ↦ y 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun y : E3 ↦ y 1 := PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous fun y : E3 ↦ y 2 := PiLp.continuous_apply 2 _ 2
  refine lipschitzOnWith_of_finite_closed_cover convex_targetW0 (C := C) ?_ ?_ ?_
  · intro i; fin_cases i
    · exact isClosed_le ((continuous_const.mul hc1).add hc2) continuous_const
    · exact (isClosed_le continuous_const ((continuous_const.mul hc1).add hc2)).inter
        ((isClosed_le (hc1.add hc2) continuous_const).inter
          (isClosed_le (((continuous_const.mul hc0).add hc1).add hc2) continuous_const))
    · exact (isClosed_le (hc1.add hc2) continuous_const).inter
        (isClosed_le continuous_const (((continuous_const.mul hc0).add hc1).add hc2))
    · exact isClosed_le continuous_const (hc1.add hc2)
  · intro y _; refine mem_iUnion.mpr ?_
    by_cases h1 : 3 * y 1 + y 2 ≤ 3
    · exact ⟨0, h1⟩
    · by_cases h2 : y 1 + y 2 ≤ 3
      · by_cases h3 : 2 * y 0 + y 1 + y 2 ≤ 3
        · exact ⟨1, le_of_not_ge h1, h2, h3⟩
        · exact ⟨2, h2, le_of_not_ge h3⟩
      · exact ⟨3, le_of_not_ge h2⟩
  · intro i; fin_cases i
    · exact lipschitzOnWith_congr_set
        (lipschitzWith_add_const_of_sq (A := linPiece1.symm) (c := 0) (K := 1)
          linPiece1_symm_norm_sq).lipschitzOnWith
        fun y hy ↦ by simpa [invAffPiece1] using alphaPrimeInvSectorVec_eq_piece1 hy.2
    · exact lipschitzOnWith_congr_set
        (lipschitzWith_add_const_of_sq (A := linPiece2.symm) (K := 1)
          linPiece2_symm_norm_sq).lipschitzOnWith
        fun y hy ↦ alphaPrimeInvSectorVec_eq_piece2 hy.2.1 hy.2.2.1 hy.2.2.2
    · exact lipschitzOnWith_congr_set
        (lipschitzWith_add_const_of_sq (A := linPiece3.symm) (K := 1)
          linPiece3_symm_norm_sq).lipschitzOnWith
        fun y hy ↦ alphaPrimeInvSectorVec_eq_piece3 hy.1 hy.2.1 hy.2.2
    · exact lipschitzOnWith_congr_set
        (lipschitzWith_add_const_of_sq (A := linPiece4.symm) (K := 1) fun x ↦
          (linPiece4_symm_norm_sq x).trans (by norm_num; nlinarith [sq_nonneg ‖x‖])).lipschitzOnWith
        fun y hy ↦ alphaPrimeInvSectorVec_eq_piece4 hy.1 hy.2

private lemma isClosed_wedge (R : ℝ) :
    IsClosed {y : E3 | 0 ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 1 ≤ R ∧ 0 ≤ y 2 ∧ y 2 ≤ R} := by
  have hc0 : Continuous fun y : E3 ↦ y 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun y : E3 ↦ y 1 := PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous fun y : E3 ↦ y 2 := PiLp.continuous_apply 2 _ 2
  exact (isClosed_le continuous_const hc0).inter
    ((isClosed_le hc0 hc1).inter
      ((isClosed_le hc1 continuous_const).inter
        ((isClosed_le continuous_const hc2).inter (isClosed_le hc2 continuous_const))))

private lemma convex_prism (R : ℝ) :
    Convex ℝ {x : E3 | x 0 ∈ Icc (-R) R ∧ x 1 ∈ Icc (-R) R ∧ x 2 ∈ Icc 0 R} := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩, ⟨hx2l, hx2u⟩⟩
  rcases hy with ⟨⟨hy0l, hy0u⟩, ⟨hy1l, hy1u⟩, ⟨hy2l, hy2u⟩⟩
  refine ⟨⟨by simp; nlinarith, by simp; nlinarith⟩, ⟨by simp; nlinarith, by simp; nlinarith⟩,
    ⟨by simp; nlinarith, by simp; nlinarith⟩⟩

private lemma d4Iso_y1_eq_one {s₀ s₁ sw : Bool} {y : E3} (hy : y ∈ sectorW0)
    (hface : |(d4Iso s₀ s₁ sw y) 0| = 1 ∨ |(d4Iso s₀ s₁ sw y) 1| = 1) : y 1 = 1 := by
  rcases hy with ⟨h0, h01, h1, _, _⟩
  cases sw <;>
  · simp only [d4Iso_apply_false, d4Iso_apply_true, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, abs_mul, abs_sgn, one_mul, abs_of_nonneg h0,
      abs_of_nonneg (h0.trans h01)] at hface
    rcases hface with h | h <;> linarith

end AlphaPrimePrivateHelpers

section AlphaPrimeProperties

/-- `alphaPrime` maps the unit prism $U$ into the target prism $V$. -/
theorem alphaPrime_mapsTo : MapsTo alphaPrime unitPrismU targetPrismV := fun _ hx ↦ by
  obtain ⟨s₀, s₁, sw, y, h0, h01, h1, hz0, hz1, rfl⟩ :=
    exists_d4Iso_of_mem_prism hx.1 hx.2.1 hx.2.2
  rw [alphaPrime_d4Iso ⟨h0, h01, h1, hz0, hz1⟩]
  exact d4Iso_mem_targetPrismV (alphaPrimeSectorVec_mapsTo ⟨h0, h01, h1, hz0, hz1⟩)

/-- `alphaPrimeInv` maps the target prism $V$ into the unit prism $U$. -/
theorem alphaPrimeInv_mapsTo : MapsTo alphaPrimeInv targetPrismV unitPrismU := fun _ hy ↦ by
  obtain ⟨s₀, s₁, sw, z, h0, h01, h1, hw0, hw3, rfl⟩ :=
    exists_d4Iso_of_mem_prism hy.1 hy.2.1 hy.2.2
  rw [alphaPrimeInv_d4Iso ⟨h0, h01, h1, hw0, hw3⟩]
  exact d4Iso_mem_unitPrismU (alphaPrimeInvSectorVec_mapsTo ⟨h0, h01, h1, hw0, hw3⟩)

/-- Left-inverse identity $\alpha'^{-1}(\alpha'(x)) = x$ for $x \in U$. -/
theorem alphaPrime_leftInv : LeftInvOn alphaPrimeInv alphaPrime unitPrismU := fun _ hx ↦ by
  obtain ⟨s₀, s₁, sw, y, h0, h01, h1, hz0, hz1, rfl⟩ :=
    exists_d4Iso_of_mem_prism hx.1 hx.2.1 hx.2.2
  have hy : y ∈ sectorW0 := ⟨h0, h01, h1, hz0, hz1⟩
  rw [alphaPrime_d4Iso hy, alphaPrimeInv_d4Iso (alphaPrimeSectorVec_mapsTo hy)]
  congr 1
  have hinv := alphaPrimeInvSector_alphaPrimeSector h0 h01 (y 2)
  ext j; fin_cases j <;> simp [alphaPrimeInvSectorVec, alphaPrimeSectorVec, vecOfTriple, hinv]

/-- Right-inverse identity $\alpha'(\alpha'^{-1}(y)) = y$ for $y \in V$. -/
theorem alphaPrime_rightInv : RightInvOn alphaPrimeInv alphaPrime targetPrismV := fun _ hy ↦ by
  obtain ⟨s₀, s₁, sw, z, h0, h01, h1, hw0, hw3, rfl⟩ :=
    exists_d4Iso_of_mem_prism hy.1 hy.2.1 hy.2.2
  have hz : z ∈ targetW0 := ⟨h0, h01, h1, hw0, hw3⟩
  rw [alphaPrimeInv_d4Iso hz, alphaPrime_d4Iso (alphaPrimeInvSectorVec_mapsTo hz)]
  congr 1
  have hinv := alphaPrimeSector_alphaPrimeInvSector (z 0) (z 1) hw3
  ext j; fin_cases j <;> simp [alphaPrimeInvSectorVec, alphaPrimeSectorVec, vecOfTriple, hinv]

/-- `alphaPrime` is a bijection from $U$ onto $V$. -/
theorem alphaPrime_bijOn : BijOn alphaPrime unitPrismU targetPrismV :=
  ⟨alphaPrime_mapsTo, alphaPrime_leftInv.injOn, alphaPrime_rightInv.surjOn alphaPrimeInv_mapsTo⟩

/-- `alphaPrime` is globally $9$-Lipschitz on the unit prism $U$. -/
theorem lipschitzOnWith_alphaPrime : LipschitzOnWith 9 alphaPrime unitPrismU := by
  let C : Bool × Bool × Bool → Set E3 := fun g ↦ d4Iso g.1 g.2.1 g.2.2 '' sectorW0
  refine lipschitzOnWith_of_finite_closed_cover (convex_prism 1) (C := C) ?_ ?_ ?_
  · intro g; exact (d4Iso g.1 g.2.1 g.2.2).toHomeomorph.isClosed_image.mpr (isClosed_wedge 1)
  · intro x hx
    obtain ⟨s₀, s₁, sw, y, h0, h01, h1, hz0, hz1, rfl⟩ :=
      exists_d4Iso_of_mem_prism hx.1 hx.2.1 hx.2.2
    exact mem_iUnion.mpr ⟨(s₀, s₁, sw), y, ⟨h0, h01, h1, hz0, hz1⟩, rfl⟩
  · intro g; rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨_, y₁, hy₁, rfl⟩ _ ⟨_, y₂, hy₂, rfl⟩
    rw [alphaPrime_d4Iso hy₁, alphaPrime_d4Iso hy₂, (d4Iso g.1 g.2.1 g.2.2).isometry.dist_eq,
      (d4Iso g.1 g.2.1 g.2.2).isometry.dist_eq]
    exact (lipschitzOnWith_iff_dist_le_mul.mp lipschitzOnWith_alphaPrimeSectorVec) y₁ hy₁ y₂ hy₂

/-- `alphaPrime` is continuous on the unit prism $U$. -/
theorem continuousOn_alphaPrime : ContinuousOn alphaPrime unitPrismU :=
  lipschitzOnWith_alphaPrime.continuousOn

/-- `alphaPrimeInv` is globally $1$-Lipschitz on the target prism $V$. -/
theorem lipschitzOnWith_alphaPrimeInv : LipschitzOnWith 1 alphaPrimeInv targetPrismV := by
  let C : Bool × Bool × Bool → Set E3 := fun g ↦ d4Iso g.1 g.2.1 g.2.2 '' targetW0
  refine lipschitzOnWith_of_finite_closed_cover (convex_prism 3) (C := C) ?_ ?_ ?_
  · intro g; exact (d4Iso g.1 g.2.1 g.2.2).toHomeomorph.isClosed_image.mpr (isClosed_wedge 3)
  · intro y hy
    obtain ⟨s₀, s₁, sw, z, h0, h01, h1, hw0, hw3, rfl⟩ :=
      exists_d4Iso_of_mem_prism hy.1 hy.2.1 hy.2.2
    exact mem_iUnion.mpr ⟨(s₀, s₁, sw), z, ⟨h0, h01, h1, hw0, hw3⟩, rfl⟩
  · intro g; rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨_, z₁, hz₁, rfl⟩ _ ⟨_, z₂, hz₂, rfl⟩
    rw [alphaPrimeInv_d4Iso hz₁, alphaPrimeInv_d4Iso hz₂,
      (d4Iso g.1 g.2.1 g.2.2).isometry.dist_eq, (d4Iso g.1 g.2.1 g.2.2).isometry.dist_eq]
    exact (lipschitzOnWith_iff_dist_le_mul.mp lipschitzOnWith_alphaPrimeInvSectorVec) z₁ hz₁ z₂ hz₂

/-- `alphaPrimeInv` is continuous on the target prism $V$. -/
theorem continuousOn_alphaPrimeInv : ContinuousOn alphaPrimeInv targetPrismV :=
  lipschitzOnWith_alphaPrimeInv.continuousOn

/-- Homeomorphism $U \simeq_t V$ induced by `alphaPrime` and `alphaPrimeInv`. -/
noncomputable def alphaPrimeHomeomorph : unitPrismU ≃ₜ targetPrismV where
  toFun x := ⟨alphaPrime x.1, alphaPrime_mapsTo x.2⟩
  invFun y := ⟨alphaPrimeInv y.1, alphaPrimeInv_mapsTo y.2⟩
  left_inv x := Subtype.ext (alphaPrime_leftInv x.2)
  right_inv y := Subtype.ext (alphaPrime_rightInv y.2)
  continuous_toFun :=
    (continuousOn_alphaPrime.comp_continuous continuous_subtype_val fun x ↦ x.2).subtype_mk _
  continuous_invFun :=
    (continuousOn_alphaPrimeInv.comp_continuous continuous_subtype_val fun y ↦ y.2).subtype_mk _

@[simp] lemma alphaPrimeHomeomorph_apply (x : unitPrismU) :
    (alphaPrimeHomeomorph x : EuclideanSpace ℝ (Fin 3)) = alphaPrime x.1 := rfl
@[simp] lemma alphaPrimeHomeomorph_symm_apply (y : targetPrismV) :
    (alphaPrimeHomeomorph.symm y : EuclideanSpace ℝ (Fin 3)) = alphaPrimeInv y.1 := rfl

/-- On the base $[-1, 1]^2 \times \{0\}$ of $U$, $\alpha'(x) = x$. -/
theorem alphaPrime_base {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ unitPrismU) (hz : x 2 = 0) :
    alphaPrime x = x := by
  obtain ⟨s₀, s₁, sw, y, h0, h01, h1, hz0, hz1, rfl⟩ :=
    exists_d4Iso_of_mem_prism hx.1 hx.2.1 hx.2.2
  have hy2 : y 2 = 0 := by cases sw <;> simpa [d4Iso_apply_false, d4Iso_apply_true] using hz
  rw [alphaPrime_d4Iso ⟨h0, h01, h1, hz0, hz1⟩]
  congr 1; rw [alphaPrimeSectorVec_eq_piece1 (by linarith)]
  ext j; fin_cases j <;> simp [affPiece1, linPiece1, hy2]

/-- On the top $[-1, 1]^2 \times \{1\}$ of $U$, $\alpha'(x) = 3 x$. -/
theorem alphaPrime_top {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ unitPrismU) (hz : x 2 = 1) :
    alphaPrime x = (3 : ℝ) • x := by
  obtain ⟨s₀, s₁, sw, y, h0, h01, h1, hz0, hz1, rfl⟩ :=
    exists_d4Iso_of_mem_prism hx.1 hx.2.1 hx.2.2
  have hy2 : y 2 = 1 := by cases sw <;> simpa [d4Iso_apply_false, d4Iso_apply_true] using hz
  have hy : y ∈ sectorW0 := ⟨h0, h01, h1, hz0, hz1⟩
  rw [alphaPrime_d4Iso hy, ← map_smul]; congr 1
  rw [alphaPrimeSectorVec_eq_piece4 hy (by linarith)]
  ext j; fin_cases j <;> simp [affPiece4, linPiece4, hy2]
  norm_num

/-- On the flaps $F_0$, $\alpha'$ lands in $\{x_2 = 0\}$. -/
theorem alphaPrime_flapsF0 {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ flapsF0) :
    (alphaPrime x) 2 = 0 := by
  obtain ⟨s₀, s₁, sw, y, h0, h01, h1, hz0, hz1, rfl⟩ :=
    exists_d4Iso_of_mem_prism hx.1.1 hx.1.2.1 hx.1.2.2
  have hy : y ∈ sectorW0 := ⟨h0, h01, h1, hz0, hz1⟩
  have hy1 : y 1 = 1 := d4Iso_y1_eq_one hy hx.2.1
  have hy2 : y 2 ≤ 1 / 2 := by
    cases sw <;> simpa [d4Iso_apply_false, d4Iso_apply_true] using hx.2.2
  rw [alphaPrime_d4Iso hy]
  have hcoord2 : (alphaPrimeSectorVec y) 2 = 0 := by
    by_cases h3 : y 0 + y 1 + 2 * y 2 ≤ 2
    · rw [alphaPrimeSectorVec_eq_piece2 (by linarith) (by linarith) h3]
      simp [affPiece2, linPiece2, hy1]
    · rw [alphaPrimeSectorVec_eq_piece3 hy (by linarith) (le_of_not_ge h3)]
      simp [affPiece3, linPiece3, hy1]
  cases sw <;> simpa [d4Iso_apply_false, d4Iso_apply_true] using hcoord2

/-- Explicit formula on the upper vertical faces of $U$:
$\alpha'(x) = (3 x_0, 3 x_1, 6 x_2 - 3)$. -/
theorem alphaPrime_upperFacesU_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ upperFacesU) :
    alphaPrime x = WithLp.toLp 2 ![3 * x 0, 3 * x 1, 6 * x 2 - 3] := by
  obtain ⟨s₀, s₁, sw, y, h0, h01, h1, hz0, hz1, rfl⟩ :=
    exists_d4Iso_of_mem_prism hx.1.1 hx.1.2.1 hx.1.2.2
  have hy : y ∈ sectorW0 := ⟨h0, h01, h1, hz0, hz1⟩
  have hy1 : y 1 = 1 := d4Iso_y1_eq_one hy hx.2.1
  have hy2 : 1 / 2 ≤ y 2 := by
    cases sw <;> simpa [d4Iso_apply_false, d4Iso_apply_true] using hx.2.2
  rw [alphaPrime_d4Iso hy, alphaPrimeSectorVec_eq_piece4 hy (by linarith)]
  cases sw <;> ext j <;> fin_cases j <;>
    simp [d4Iso_apply_false, d4Iso_apply_true, affPiece4, linPiece4] <;> ring

/-- `alphaPrime` maps the upper vertical faces of $U$ into the vertical faces of $V$. -/
theorem alphaPrime_upperFacesU : MapsTo alphaPrime upperFacesU verticalFacesV := fun x hx ↦ by
  refine ⟨alphaPrime_mapsTo hx.1, ?_⟩
  rw [alphaPrime_upperFacesU_eq hx]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  rcases hx.2.1 with h | h
  · left; linarith
  · right; linarith

/-- On the vertical axis segment $\{(0, 0, t) : t \in [0, 1]\}$, $\alpha'(0, 0, t) = (0, 0, 3t)$. -/
theorem alphaPrime_zaxis {t : ℝ} (ht : t ∈ Icc 0 1) :
    alphaPrime (WithLp.toLp 2 ![0, 0, t]) = WithLp.toLp 2 ![0, 0, 3 * t] := by
  have hy : (WithLp.toLp 2 ![0, 0, t] : E3) ∈ sectorW0 := ⟨le_rfl, le_rfl, zero_le_one, ht.1, ht.2⟩
  have h := alphaPrime_d4Iso hy true true false
  have h0 : d4Iso true true false (WithLp.toLp 2 ![0, 0, t]) = WithLp.toLp 2 ![0, 0, t] := by
    ext j; fin_cases j <;> simp [d4Iso_apply_false, sgn]
  rw [h0] at h
  rw [h, alphaPrimeSectorVec_eq_piece1 (by simpa using ht.2)]
  ext j; fin_cases j <;> simp [d4Iso_apply_false, sgn, affPiece1, linPiece1]

/-- Reflection symmetry of `alphaPrime` across $\{x_0 = 0\}$. -/
theorem alphaPrime_symm_x0 {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ unitPrismU) :
    alphaPrime (planeReflect 0 0 x) = planeReflect 0 0 (alphaPrime x) := by
  obtain ⟨s₀, s₁, sw, y, h0, h01, h1, hz0, hz1, rfl⟩ :=
    exists_d4Iso_of_mem_prism hx.1 hx.2.1 hx.2.2
  have hy : y ∈ sectorW0 := ⟨h0, h01, h1, hz0, hz1⟩
  have hrefl : ∀ z : E3, planeReflect 0 0 (d4Iso s₀ s₁ sw z) = d4Iso (!s₀) s₁ sw z := fun z ↦ by
    cases sw <;> cases s₀ <;> ext j <;> fin_cases j <;>
      simp [planeReflect, d4Iso_apply_false, d4Iso_apply_true, sgn]
  rw [hrefl y, alphaPrime_d4Iso hy, alphaPrime_d4Iso hy, hrefl]

/-- Reflection symmetry of `alphaPrime` across $\{x_1 = 0\}$. -/
theorem alphaPrime_symm_x1 {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ unitPrismU) :
    alphaPrime (planeReflect 1 0 x) = planeReflect 1 0 (alphaPrime x) := by
  obtain ⟨s₀, s₁, sw, y, h0, h01, h1, hz0, hz1, rfl⟩ :=
    exists_d4Iso_of_mem_prism hx.1 hx.2.1 hx.2.2
  have hy : y ∈ sectorW0 := ⟨h0, h01, h1, hz0, hz1⟩
  have hrefl : ∀ z : E3, planeReflect 1 0 (d4Iso s₀ s₁ sw z) = d4Iso s₀ (!s₁) sw z := fun z ↦ by
    cases sw <;> cases s₁ <;> ext j <;> fin_cases j <;>
      simp [planeReflect, d4Iso_apply_false, d4Iso_apply_true, sgn]
  rw [hrefl y, alphaPrime_d4Iso hy, alphaPrime_d4Iso hy, hrefl]

/-- Reflection symmetry of `alphaPrime` across the diagonal plane $\{x_0 = x_1\}$. -/
theorem alphaPrime_symm_diag {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ unitPrismU) :
    alphaPrime (WithLp.toLp 2 ![x 1, x 0, x 2]) =
      WithLp.toLp 2 ![(alphaPrime x) 1, (alphaPrime x) 0, (alphaPrime x) 2] := by
  obtain ⟨s₀, s₁, sw, y, h0, h01, h1, hz0, hz1, rfl⟩ :=
    exists_d4Iso_of_mem_prism hx.1 hx.2.1 hx.2.2
  have hy : y ∈ sectorW0 := ⟨h0, h01, h1, hz0, hz1⟩
  have hswap : ∀ z : E3,
      (WithLp.toLp 2 ![(d4Iso s₀ s₁ sw z) 1, (d4Iso s₀ s₁ sw z) 0, (d4Iso s₀ s₁ sw z) 2] : E3) =
        d4Iso s₁ s₀ (!sw) z := fun z ↦ by
    cases sw <;> ext j <;> fin_cases j <;> simp [d4Iso_apply_false, d4Iso_apply_true]
  rw [hswap y, alphaPrime_d4Iso hy, alphaPrime_d4Iso hy, hswap]

/-- Reflection symmetry of `alphaPrime` across the anti-diagonal plane $\{x_0 = -x_1\}$. -/
theorem alphaPrime_symm_antidiag {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ unitPrismU) :
    alphaPrime (WithLp.toLp 2 ![-x 1, -x 0, x 2]) =
      WithLp.toLp 2 ![-(alphaPrime x) 1, -(alphaPrime x) 0, (alphaPrime x) 2] := by
  obtain ⟨s₀, s₁, sw, y, h0, h01, h1, hz0, hz1, rfl⟩ :=
    exists_d4Iso_of_mem_prism hx.1 hx.2.1 hx.2.2
  have hy : y ∈ sectorW0 := ⟨h0, h01, h1, hz0, hz1⟩
  have hanti : ∀ z : E3,
      (WithLp.toLp 2 ![-(d4Iso s₀ s₁ sw z) 1, -(d4Iso s₀ s₁ sw z) 0, (d4Iso s₀ s₁ sw z) 2] : E3) =
        d4Iso (!s₁) (!s₀) (!sw) z := fun z ↦ by
    cases sw <;> cases s₀ <;> cases s₁ <;> ext j <;> fin_cases j <;>
      simp [d4Iso_apply_false, d4Iso_apply_true, sgn]
  rw [hanti y, alphaPrime_d4Iso hy, alphaPrime_d4Iso hy, hanti]

end AlphaPrimeProperties

section AlphaPrimeQuasiregular

private lemma det_eq_of_matrix (e : E3 ≃L[ℝ] E3) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ∀ i j, e (EuclideanSpace.basisFun (Fin 3) ℝ j) i = M i j) :
    (e : E3 →ₗ[ℝ] E3).det = M.det := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (e : E3 →ₗ[ℝ] E3) = M := by
    ext i j; rw [LinearMap.toMatrix_apply]; exact hM i j
  rw [← LinearMap.det_toMatrix b, hmat]

private lemma dilatations_le_of_bounds (e : E3 ≃L[ℝ] E3) {d C₁ C₂ K : ℝ}
    (hd : 0 < d) (hdet : (e : E3 →ₗ[ℝ] E3).det = d)
    (hC₁ : 0 ≤ C₁) (hnorm₁ : ∀ x : E3, ‖e x‖ ^ 2 ≤ C₁ ^ 2 * ‖x‖ ^ 2)
    (hC₂ : 0 ≤ C₂) (hnorm₂ : ∀ x : E3, ‖e.symm x‖ ^ 2 ≤ C₂ ^ 2 * ‖x‖ ^ 2)
    (hKO : C₁ ^ 3 ≤ K * d) (hKI : d * C₂ ^ 3 ≤ K) :
    0 < (e : E3 →ₗ[ℝ] E3).det ∧ e.outerDilatation ≤ K ∧ e.innerDilatation ≤ K := by
  have hop1 : ‖(e : E3 →L[ℝ] E3)‖ ≤ C₁ :=
    ContinuousLinearMap.opNorm_le_bound _ hC₁ fun x ↦ norm_e3_le_of_sq hC₁ (hnorm₁ x)
  have hop2 : ‖(e.symm : E3 →L[ℝ] E3)‖ ≤ C₂ :=
    ContinuousLinearMap.opNorm_le_bound _ hC₂ fun x ↦ norm_e3_le_of_sq hC₂ (hnorm₂ x)
  have hnd : (e : E3 →ₗ[ℝ] E3).normDet = d := by
    rw [LinearMap.normDet_eq_abs_det, hdet, abs_of_pos hd]
  refine ⟨hdet ▸ hd, ?_, ?_⟩
  · rw [ContinuousLinearEquiv.outerDilatation_def, finrank_euclideanSpace_fin, hnd, div_le_iff₀ hd]
    exact (pow_le_pow_left₀ (norm_nonneg _) hop1 3).trans hKO
  · rw [ContinuousLinearEquiv.innerDilatation_def, finrank_euclideanSpace_fin, hnd]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hop2 3) hd.le).trans hKI

private lemma linPiece1_bounds :
    0 < (linPiece1 : E3 →ₗ[ℝ] E3).det ∧ linPiece1.outerDilatation ≤ alphaDilatation ∧
      linPiece1.innerDilatation ≤ alphaDilatation := by
  refine dilatations_le_of_bounds linPiece1 (d := 3) (C₁ := 3) (C₂ := 1) (by norm_num) ?_
    (by norm_num) linPiece1_norm_sq (by norm_num) linPiece1_symm_norm_sq
    (by norm_num [alphaDilatation]) (by norm_num [alphaDilatation])
  rw [det_eq_of_matrix linPiece1 (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 3]])]
  · rw [Matrix.det_fin_three]; norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [linPiece1, EuclideanSpace.basisFun_apply]

private lemma linPiece2_bounds :
    0 < (linPiece2 : E3 →ₗ[ℝ] E3).det ∧ linPiece2.outerDilatation ≤ alphaDilatation ∧
      linPiece2.innerDilatation ≤ alphaDilatation := by
  refine dilatations_le_of_bounds linPiece2 (d := 12) (C₁ := 7) (C₂ := 1) (by norm_num) ?_
    (by norm_num) linPiece2_norm_sq (by norm_num) linPiece2_symm_norm_sq
    (by norm_num [alphaDilatation]) (by norm_num [alphaDilatation])
  rw [det_eq_of_matrix linPiece2 (Matrix.of ![![1, 0, 0], ![0, 5, 4], ![0, -3, 0]])]
  · rw [Matrix.det_fin_three]; norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [linPiece2, EuclideanSpace.basisFun_apply]

private lemma linPiece3_bounds :
    0 < (linPiece3 : E3 →ₗ[ℝ] E3).det ∧ linPiece3.outerDilatation ≤ alphaDilatation ∧
      linPiece3.innerDilatation ≤ alphaDilatation := by
  refine dilatations_le_of_bounds linPiece3 (d := 36) (C₁ := 9) (C₂ := 1) (by norm_num) ?_
    (by norm_num) linPiece3_norm_sq (by norm_num) linPiece3_symm_norm_sq
    (by norm_num [alphaDilatation]) (by norm_num [alphaDilatation])
  rw [det_eq_of_matrix linPiece3 (Matrix.of ![![3, 2, 4], ![0, 5, 4], ![0, -3, 0]])]
  · rw [Matrix.det_fin_three]; norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [linPiece3, EuclideanSpace.basisFun_apply]

private lemma linPiece4_bounds :
    0 < (linPiece4 : E3 →ₗ[ℝ] E3).det ∧ linPiece4.outerDilatation ≤ alphaDilatation ∧
      linPiece4.innerDilatation ≤ alphaDilatation := by
  refine dilatations_le_of_bounds linPiece4 (d := 54) (C₁ := 6) (C₂ := 1 / 3) (by norm_num) ?_
    (by norm_num) linPiece4_norm_sq (by norm_num) linPiece4_symm_norm_sq
    (by norm_num [alphaDilatation]) (by norm_num [alphaDilatation])
  rw [det_eq_of_matrix linPiece4 (Matrix.of ![![3, 0, 0], ![0, 3, 0], ![0, 0, 6]])]
  · rw [Matrix.det_fin_three]; norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [linPiece4, EuclideanSpace.basisFun_apply]

private lemma volume_linComb_eq_zero (a b c d : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    volume {x : E3 | a * x 0 + b * x 1 + c * x 2 = d} = 0 := by
  let φ : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ a * x 0 + b * x 1 + c * x 2
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp; ring }
  by_cases hneS : ({x : E3 | φ x = d}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hneS
    have hker : LinearMap.ker φ ≠ ⊤ := fun htop ↦ by
      have h0 : ∀ v : E3, φ v = 0 := fun v ↦
        LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)
      rcases hne with ha | hb | hc
      · exact ha (by simpa [φ] using h0 (WithLp.toLp 2 ![1, 0, 0]))
      · exact hb (by simpa [φ] using h0 (WithLp.toLp 2 ![0, 1, 0]))
      · exact hc (by simpa [φ] using h0 (WithLp.toLp 2 ![0, 0, 1]))
    have heq : {x : E3 | φ x = d} = (fun y ↦ y + x₀) '' (LinearMap.ker φ : Set E3) := by
      ext x
      refine ⟨fun hx ↦ ⟨x - x₀, ?_, sub_add_cancel x x₀⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
      · change φ (x - x₀) = 0; rw [map_sub, hx, hx₀, sub_self]
      · rw [← hxy]; change φ (y + x₀) = d; rw [map_add, hy, zero_add, hx₀]
    change volume {x : E3 | φ x = d} = 0
    rw [heq, image_add_right, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume (LinearMap.ker φ) hker
  · change volume {x : E3 | φ x = d} = 0
    rw [Set.not_nonempty_iff_eq_empty.mp hneS, measure_empty]

private lemma conj_det_eq (O : E3 ≃ₗᵢ[ℝ] E3) (A : E3 ≃L[ℝ] E3) :
    ((O.symm.toContinuousLinearEquiv.trans (A.trans O.toContinuousLinearEquiv) :
      E3 ≃L[ℝ] E3) : E3 →ₗ[ℝ] E3).det = (A : E3 →ₗ[ℝ] E3).det := by
  let Oₗ : E3 →ₗ[ℝ] E3 := O.toLinearEquiv
  let Osₗ : E3 →ₗ[ℝ] E3 := O.symm.toLinearEquiv
  let Aₗ : E3 →ₗ[ℝ] E3 := A
  change (Oₗ.comp (Aₗ.comp Osₗ)).det = Aₗ.det
  rw [LinearMap.det_comp, LinearMap.det_comp, mul_left_comm, ← LinearMap.det_comp]
  have hid : Oₗ.comp Osₗ = LinearMap.id := LinearMap.ext fun x ↦ O.apply_symm_apply x
  rw [hid, LinearMap.det_id, mul_one]

private lemma interior_unitPrismU_subset :
    interior unitPrismU ⊆ {x : E3 | x 0 ∈ Ioo (-1) 1 ∧ x 1 ∈ Ioo (-1) 1 ∧ x 2 ∈ Ioo 0 1} := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hcoord : ∀ (j : Fin 3) (t : ℝ), |t| < r →
      x + WithLp.toLp 2 (fun k : Fin 3 ↦ if k = j then t else 0) ∈ unitPrismU := fun j t ht ↦ by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hnorm : ‖(WithLp.toLp 2 (fun k : Fin 3 ↦ if k = j then t else 0) : E3)‖ = |t| := by
      have hsq : ‖(WithLp.toLp 2 (fun k : Fin 3 ↦ if k = j then t else 0) : E3)‖ ^ 2 = |t| ^ 2 := by
        rw [norm_sq_e3]; fin_cases j <;> simp
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun k : Fin 3 ↦ if k = j then t else 0) : E3),
        abs_nonneg t]
    rwa [hnorm]
  have hr2 : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; linarith
  have hr2' : |-(r / 2)| < r := by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith
  have h0p := (hcoord 0 (r / 2) hr2).1.2; have h0m := (hcoord 0 (-(r / 2)) hr2').1.1
  have h1p := (hcoord 1 (r / 2) hr2).2.1.2; have h1m := (hcoord 1 (-(r / 2)) hr2').2.1.1
  have h2p := (hcoord 2 (r / 2) hr2).2.2.2; have h2m := (hcoord 2 (-(r / 2)) hr2').2.2.1
  simp only [PiLp.add_apply, ite_true] at h0p h0m h1p h1m h2p h2m
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma locallyLipschitzOn_of_lipschitzOnWith {f : E3 → E3} {U : Set E3} {K : ℝ≥0}
    (hU : IsOpen U) (hlip : LipschitzOnWith K f U) : LocallyLipschitzOn U f := fun _ hx ↦
  ⟨K, U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx), hlip⟩

private lemma alphaPrime_fderiv_in_open_sector {s₀ s₁ sw : Bool} {y : E3}
    (hy : 0 < y 0 ∧ y 0 < y 1 ∧ y 1 < 1 ∧ 0 < y 2 ∧ y 2 < 1)
    (hne1 : y 1 + y 2 ≠ 1) (hne2 : y 1 + 2 * y 2 ≠ 2) (hne3 : y 0 + y 1 + 2 * y 2 ≠ 2) :
    ∃ df : E3 ≃L[ℝ] E3, HasFDerivAt alphaPrime (df : E3 →L[ℝ] E3) (d4Iso s₀ s₁ sw y) ∧
      0 < (df : E3 →ₗ[ℝ] E3).det ∧ df.outerDilatation ≤ alphaDilatation ∧
      df.innerDilatation ≤ alphaDilatation := by
  let O := d4Iso s₀ s₁ sw
  let x := O y
  have hmk : ∀ (A : E3 ≃L[ℝ] E3) (c : E3) (U : Set E3),
      IsOpen U → y ∈ U → U ⊆ sectorW0 → (∀ z ∈ U, alphaPrimeSectorVec z = A z + c) →
      (0 < (A : E3 →ₗ[ℝ] E3).det ∧ A.outerDilatation ≤ alphaDilatation ∧
        A.innerDilatation ≤ alphaDilatation) →
      ∃ df : E3 ≃L[ℝ] E3, HasFDerivAt alphaPrime (df : E3 →L[ℝ] E3) x ∧
        0 < (df : E3 →ₗ[ℝ] E3).det ∧ df.outerDilatation ≤ alphaDilatation ∧
        df.innerDilatation ≤ alphaDilatation := fun A c U hU hyU hUW hAeq ⟨hdet, hout, hin⟩ ↦ by
    let df : E3 ≃L[ℝ] E3 := O.symm.toContinuousLinearEquiv.trans (A.trans O.toContinuousLinearEquiv)
    refine ⟨df, ?_, ?_, ?_, ?_⟩
    · have hev : alphaPrime =ᶠ[𝓝 x] fun z ↦ (df : E3 →L[ℝ] E3) z + O c := by
        refine eventually_of_mem ((O.toHomeomorph.isOpenMap U hU).mem_nhds ⟨y, hyU, rfl⟩) ?_
        rintro _ ⟨w, hw, rfl⟩
        change alphaPrime (O w) = (df : E3 →L[ℝ] E3) (O w) + O c
        rw [show O = d4Iso s₀ s₁ sw from rfl, alphaPrime_d4Iso (hUW hw), hAeq w hw, map_add]
        simp [df, O]
      exact (by simpa using (df : E3 →L[ℝ] E3).hasFDerivAt.add_const (O c) :
        HasFDerivAt (fun z ↦ (df : E3 →L[ℝ] E3) z + O c) (df : E3 →L[ℝ] E3) x).congr_of_eventuallyEq
        hev
    · rwa [conj_det_eq]
    · rwa [show df = O.symm.toContinuousLinearEquiv.trans (A.trans O.toContinuousLinearEquiv)
        from rfl, ContinuousLinearEquiv.outerDilatation_toContinuousLinearEquiv_trans_trans]
    · rwa [show df = O.symm.toContinuousLinearEquiv.trans (A.trans O.toContinuousLinearEquiv)
        from rfl, ContinuousLinearEquiv.innerDilatation_toContinuousLinearEquiv_trans_trans]
  have hc0 : Continuous fun z : E3 ↦ z 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun z : E3 ↦ z 1 := PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous fun z : E3 ↦ z 2 := PiLp.continuous_apply 2 _ 2
  let Wopen : Set E3 := {z | 0 < z 0 ∧ z 0 < z 1 ∧ z 1 < 1 ∧ 0 < z 2 ∧ z 2 < 1}
  have hWopen : IsOpen Wopen :=
    (isOpen_lt continuous_const hc0).inter ((isOpen_lt hc0 hc1).inter
      ((isOpen_lt hc1 continuous_const).inter
        ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const))))
  have hWsub : Wopen ⊆ sectorW0 := fun z hz ↦
    ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.1.le, hz.2.2.2.2.le⟩
  by_cases h1 : y 1 + y 2 < 1
  · refine hmk linPiece1 0 (Wopen ∩ {z | z 1 + z 2 < 1})
      (hWopen.inter (isOpen_lt (hc1.add hc2) continuous_const)) ⟨hy, h1⟩
      (inter_subset_left.trans hWsub)
      (fun z hz ↦ by rw [alphaPrimeSectorVec_eq_piece1 hz.2.le, affPiece1, add_zero])
      linPiece1_bounds
  · have h1gt : 1 < y 1 + y 2 := lt_of_le_of_ne (not_lt.mp h1) hne1.symm
    by_cases h2 : y 1 + 2 * y 2 < 2
    · by_cases h3 : y 0 + y 1 + 2 * y 2 < 2
      · exact hmk linPiece2 (WithLp.toLp 2 ![0, -4, 3])
          (Wopen ∩ {z | 1 < z 1 + z 2} ∩ {z | z 1 + 2 * z 2 < 2} ∩
            {z | z 0 + z 1 + 2 * z 2 < 2})
          (((hWopen.inter (isOpen_lt continuous_const (hc1.add hc2))).inter
            (isOpen_lt (hc1.add (continuous_const.mul hc2)) continuous_const)).inter
            (isOpen_lt ((hc0.add hc1).add (continuous_const.mul hc2)) continuous_const))
          ⟨⟨⟨hy, h1gt⟩, h2⟩, h3⟩ (fun z hz ↦ hWsub hz.1.1.1)
          (fun z hz ↦ alphaPrimeSectorVec_eq_piece2 hz.1.1.2.le hz.1.2.le hz.2.le)
          linPiece2_bounds
      · have h3gt : 2 < y 0 + y 1 + 2 * y 2 := lt_of_le_of_ne (not_lt.mp h3) hne3.symm
        exact hmk linPiece3 (WithLp.toLp 2 ![-4, -4, 3])
          (Wopen ∩ {z | z 1 + 2 * z 2 < 2} ∩ {z | 2 < z 0 + z 1 + 2 * z 2})
          ((hWopen.inter (isOpen_lt (hc1.add (continuous_const.mul hc2)) continuous_const)).inter
            (isOpen_lt continuous_const ((hc0.add hc1).add (continuous_const.mul hc2))))
          ⟨⟨hy, h2⟩, h3gt⟩ (fun z hz ↦ hWsub hz.1.1)
          (fun z hz ↦ alphaPrimeSectorVec_eq_piece3 (hWsub hz.1.1) hz.1.2.le hz.2.le)
          linPiece3_bounds
    · have h2gt : 2 < y 1 + 2 * y 2 := lt_of_le_of_ne (not_lt.mp h2) hne2.symm
      exact hmk linPiece4 (WithLp.toLp 2 ![0, 0, -3])
        (Wopen ∩ {z | 2 < z 1 + 2 * z 2})
        (hWopen.inter (isOpen_lt continuous_const (hc1.add (continuous_const.mul hc2))))
        ⟨hy, h2gt⟩ (inter_subset_left.trans hWsub)
        (fun z hz ↦ alphaPrimeSectorVec_eq_piece4 (hWsub hz.1) hz.2.le)
        linPiece4_bounds

/-- `alphaPrime` is $(36, 36)$-quasiregular on the interior of the unit prism $U$. -/
theorem isQuasiregularOn_alphaPrime :
    IsQuasiregularOn alphaDilatation alphaDilatation alphaPrime (interior unitPrismU) := by
  let S₀ : Set E3 :=
    {y | y 1 + y 2 = 1} ∪ {y | y 1 + 2 * y 2 = 2} ∪ {y | y 0 + y 1 + 2 * y 2 = 2}
  let Z : Set E3 :=
    {x | x 0 = 0} ∪ {x | x 1 = 0} ∪ {x | x 0 = x 1} ∪ {x | x 0 = -x 1} ∪
      ⋃ (g : Bool × Bool × Bool), (d4Iso g.1 g.2.1 g.2.2) '' S₀
  have hS₀_null : volume S₀ = 0 := by
    refine measure_union_null (measure_union_null ?_ ?_) ?_
    · convert volume_linComb_eq_zero 0 1 1 1 (Or.inr (Or.inl one_ne_zero)) using 2; ext x; simp
    · convert volume_linComb_eq_zero 0 1 2 2 (Or.inr (Or.inl one_ne_zero)) using 2; ext x; simp
    · convert volume_linComb_eq_zero 1 1 2 2 (Or.inl one_ne_zero) using 2; ext x; simp
  have hZ_null : volume Z = 0 := by
    refine measure_union_null (measure_union_null (measure_union_null (measure_union_null ?_ ?_)
      ?_) ?_) ?_
    · convert volume_linComb_eq_zero 1 0 0 0 (Or.inl one_ne_zero) using 2; ext x; simp
    · convert volume_linComb_eq_zero 0 1 0 0 (Or.inr (Or.inl one_ne_zero)) using 2; ext x; simp
    · convert volume_linComb_eq_zero 1 (-1) 0 0 (Or.inl one_ne_zero) using 2
      ext x; simp [add_eq_zero_iff_eq_neg]
    · convert volume_linComb_eq_zero 1 1 0 0 (Or.inl one_ne_zero) using 2
      ext x; simp [add_eq_zero_iff_eq_neg]
    · refine measure_iUnion_null fun g ↦ ?_
      have himg : (d4Iso g.1 g.2.1 g.2.2) '' S₀ = (d4Iso g.1 g.2.1 g.2.2).symm ⁻¹' S₀ :=
        (d4Iso g.1 g.2.1 g.2.2).toEquiv.image_eq_preimage_symm S₀
      rw [himg]
      exact (d4Iso g.1 g.2.1 g.2.2).symm.measurePreserving.quasiMeasurePreserving.preimage_null
        hS₀_null
  have hlip : LocallyLipschitzOn (interior unitPrismU) alphaPrime :=
    locallyLipschitzOn_of_lipschitzOnWith isOpen_interior
      (lipschitzOnWith_alphaPrime.mono interior_subset)
  refine isQuasiregularOn_of_locallyLipschitzOn_off_null_equiv one_le_alphaDilatation
    one_le_alphaDilatation isOpen_interior hlip hZ_null fun x ⟨hxU, hxZ⟩ ↦ ?_
  have hx_open := interior_unitPrismU_subset hxU
  have hx0_ne : x 0 ≠ 0 := fun h ↦ hxZ (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hx1_ne : x 1 ≠ 0 := fun h ↦ hxZ (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hx_nd1 : x 0 ≠ x 1 := fun h ↦ hxZ (Or.inl (Or.inl (Or.inr h)))
  have hx_nd2 : x 0 ≠ -x 1 := fun h ↦ hxZ (Or.inl (Or.inr h))
  obtain ⟨s₀, s₁, sw, y, h0, h01, h1, hz0, hz1, hyx⟩ :=
    exists_d4Iso_of_mem_prism (Ioo_subset_Icc_self hx_open.1) (Ioo_subset_Icc_self hx_open.2.1)
      (Ioo_subset_Icc_self hx_open.2.2)
  have hy_not_S₀ : y ∉ S₀ := fun h ↦ hxZ (Or.inr (mem_iUnion.mpr ⟨(s₀, s₁, sw), y, h, hyx⟩))
  have hy_strict : 0 < y 0 ∧ y 0 < y 1 ∧ y 1 < 1 ∧ 0 < y 2 ∧ y 2 < 1 := by
    have habs_ne : |x 0| ≠ |x 1| := fun h ↦ (abs_eq_abs.mp h).elim hx_nd1 hx_nd2
    cases sw
    · have h0x : x 0 = sgn s₀ * y 0 := by rw [← hyx]; rfl
      have h1x : x 1 = sgn s₁ * y 1 := by rw [← hyx]; rfl
      have h2x : x 2 = y 2 := by rw [← hyx]; rfl
      have ha0 : |x 0| = y 0 := by rw [h0x, abs_mul, abs_sgn, one_mul, abs_of_nonneg h0]
      have ha1 : |x 1| = y 1 := by rw [h1x, abs_mul, abs_sgn, one_mul, abs_of_nonneg (h0.trans h01)]
      exact ⟨lt_of_le_of_ne h0 fun h ↦ hx0_ne (by rw [h0x, ← h, mul_zero]),
        lt_of_le_of_ne h01 fun h ↦ habs_ne (by rw [ha0, ha1, h]),
        lt_of_le_of_ne h1 fun h ↦ by linarith [abs_lt.mpr hx_open.2.1],
        h2x ▸ hx_open.2.2.1, h2x ▸ hx_open.2.2.2⟩
    · have h0x : x 0 = sgn s₀ * y 1 := by rw [← hyx]; rfl
      have h1x : x 1 = sgn s₁ * y 0 := by rw [← hyx]; rfl
      have h2x : x 2 = y 2 := by rw [← hyx]; rfl
      have ha0 : |x 0| = y 1 := by rw [h0x, abs_mul, abs_sgn, one_mul, abs_of_nonneg (h0.trans h01)]
      have ha1 : |x 1| = y 0 := by rw [h1x, abs_mul, abs_sgn, one_mul, abs_of_nonneg h0]
      exact ⟨lt_of_le_of_ne h0 fun h ↦ hx1_ne (by rw [h1x, ← h, mul_zero]),
        lt_of_le_of_ne h01 fun h ↦ habs_ne (by rw [ha0, ha1, h]),
        lt_of_le_of_ne h1 fun h ↦ by linarith [abs_lt.mpr hx_open.1],
        h2x ▸ hx_open.2.2.1, h2x ▸ hx_open.2.2.2⟩
  rw [← hyx]
  exact alphaPrime_fderiv_in_open_sector hy_strict (fun h ↦ hy_not_S₀ (Or.inl (Or.inl h)))
    (fun h ↦ hy_not_S₀ (Or.inl (Or.inr h))) (fun h ↦ hy_not_S₀ (Or.inr h))

end AlphaPrimeQuasiregular

end Papers.arxiv_2411_10190
