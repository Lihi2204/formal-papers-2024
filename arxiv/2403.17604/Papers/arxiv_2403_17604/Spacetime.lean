module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Darlla, Ö. Yeşiltaş, J. Furtado,
   "Massless fermions in black string spacetime", arXiv:2403.17604 (v1),
   https://arxiv.org/abs/2403.17604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17604.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import PaperLib.Geometry.Lorentzian.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Black String Spacetime Geometry, Connections, and Weyl Matrix System

Section 2 of *Massless fermions in black string spacetime* (`arXiv:2403.17604v1`): Lemos black
string domain, metric, orthonormal tetrad, `ContMDiffNondegenerateMetric`, `IsLorentzianMetric 3`,
`TimeOrientation`, Levi-Civita connection and Koszul Christoffel identities, spin connection
`ω_{ABμ}`, Fock–Ivanenko coefficients `Γ_μ`, and Weyl ansatz reduction to the radial systems.

## Source correspondence
* `main.tex` (`arXiv:2403.17604v1`), Section 2 (`main.tex:101–192`).
* Formalization notes: `main.tex:122` prints `Γ²₃₁ = 1/r` instead of `0`; `main.tex:141–144` keep
  one ordering of `(A, B)` in `main.tex:137`; `main.tex:170–171` print `-i√A/(2r)` and `∓m/r`
  instead of `+i√A/(2r)` and `∓im/r`; `main.tex:189–190` put `±k√A/(αr)` on `ψ₂, ψ₁` instead of
  `ψ₁, ψ₂`.
-/

public section

namespace Papers.arxiv_2403_17604

open Bundle Complex Filter Matrix Manifold QuadraticForm Set TopologicalSpace Topology VectorField
open scoped ContDiff Manifold

noncomputable section

private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> assumption

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-! ### 1. Lemos Black String Coordinate Domain, Metric, and Orthonormal Tetrad -/

/-- Exterior Lemos black string coordinate domain `{x ∈ ℝ⁴ | r_h < x₁}`. -/
def blackStringExteriorSet (α μ : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | horizonRadius α μ < x 1}
@[simp] theorem mem_blackStringExteriorSet_iff (α μ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ blackStringExteriorSet α μ ↔ horizonRadius α μ < x 1 := Iff.rfl

theorem isOpen_blackStringExteriorSet (α μ : ℝ) : IsOpen (blackStringExteriorSet α μ) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous

theorem convex_blackStringExteriorSet (α μ : ℝ) : Convex ℝ (blackStringExteriorSet α μ) :=
  (convex_Ioi (horizonRadius α μ)).linear_preimage
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).toLinearMap

/-- Canonical interior witness point `(0, r_h + 1, 0, 0)` in `blackStringExteriorSet α μ`. -/
def blackStringWitness (α μ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single (1 : Fin 4) (horizonRadius α μ + 1)
theorem blackStringWitness_def (α μ : ℝ) : blackStringWitness α μ =
    EuclideanSpace.single (1 : Fin 4) (horizonRadius α μ + 1) := by rfl

theorem blackStringWitness_mem (α μ : ℝ) : blackStringWitness α μ ∈ blackStringExteriorSet α μ := by
  simp [blackStringWitness, blackStringExteriorSet]

theorem nonempty_blackStringExteriorSet (α μ : ℝ) : (blackStringExteriorSet α μ).Nonempty :=
  ⟨blackStringWitness α μ, blackStringWitness_mem α μ⟩

theorem isPreconnected_blackStringExteriorSet (α μ : ℝ) :
    IsPreconnected (blackStringExteriorSet α μ) :=
  (convex_blackStringExteriorSet α μ).isPreconnected

/-- Exterior Lemos black string coordinate domain as an open submanifold of `ℝ⁴`. -/
def blackStringExteriorOpens (α μ : ℝ) : Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨blackStringExteriorSet α μ, isOpen_blackStringExteriorSet α μ⟩
@[simp] theorem mem_blackStringExteriorOpens_iff (α μ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ blackStringExteriorOpens α μ ↔ horizonRadius α μ < x 1 := Iff.rfl

instance instPreconnectedSpaceBlackStringExteriorOpens (α μ : ℝ) :
    PreconnectedSpace (blackStringExteriorOpens α μ) :=
  Subtype.preconnectedSpace (isPreconnected_blackStringExteriorSet α μ)

theorem blackStringExteriorOpens_nonempty (α μ : ℝ) : Nonempty (blackStringExteriorOpens α μ) :=
  ⟨⟨blackStringWitness α μ, blackStringWitness_mem α μ⟩⟩

theorem r_pos_of_mem_blackStringExteriorOpens {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (x : blackStringExteriorOpens α μ) : 0 < x.1 1 := (horizonRadius_pos hα hμ).trans x.2

theorem blackStringLapse_pos_of_mem_blackStringExteriorOpens {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (x : blackStringExteriorOpens α μ) : 0 < blackStringLapse α μ (x.1 1) :=
  (blackStringLapse_pos_iff hα hμ (r_pos_of_mem_blackStringExteriorOpens hα hμ x)).2 x.2

/-- Nonsingular coordinate chart locus `{x ∈ (Fin 4 → ℝ) | x 1 ≠ 0 ∧ A(x 1) ≠ 0}`. -/
def blackStringChartSet (α μ : ℝ) : Set (Fin 4 → ℝ) :=
  {x | x 1 ≠ 0 ∧ blackStringLapse α μ (x 1) ≠ 0}
@[simp] theorem mem_blackStringChartSet_iff (α μ : ℝ) (x : Fin 4 → ℝ) :
    x ∈ blackStringChartSet α μ ↔ x 1 ≠ 0 ∧ blackStringLapse α μ (x 1) ≠ 0 := Iff.rfl

theorem mem_blackStringChartSet_of_mem_exterior {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ blackStringExteriorSet α μ) :
    (x : Fin 4 → ℝ) ∈ blackStringChartSet α μ :=
  have hr : 0 < x 1 := (horizonRadius_pos hα hμ).trans hx
  ⟨hr.ne', ((blackStringLapse_pos_iff hα hμ hr).2 hx).ne'⟩

/-- Flat Minkowski metric `η = diag(-1, 1, 1, 1)`. -/
def minkowskiEta : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![-1, 1, 1, 1]
theorem minkowskiEta_def : minkowskiEta = diagonal ![-1, 1, 1, 1] := by rfl

/-- Lemos black string metric `g = diag(-A(r), 1/A(r), r², α² r²)` (`main.tex:103`). -/
def bsMetric (α μ : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![-blackStringLapse α μ (x 1), 1 / blackStringLapse α μ (x 1),
    (x 1) ^ 2, α ^ 2 * (x 1) ^ 2]
theorem bsMetric_def (α μ : ℝ) (x : Fin 4 → ℝ) : bsMetric α μ x = diagonal ![-blackStringLapse α μ
    (x 1), 1 / blackStringLapse α μ (x 1), (x 1) ^ 2, α ^ 2 * (x 1) ^ 2] := by rfl

theorem bsMetric_isSymm (α μ : ℝ) (x : Fin 4 → ℝ) : (bsMetric α μ x).IsSymm :=
  bsMetric_def α μ x ▸ Matrix.isSymm_diagonal _

/-- Inverse Lemos black string metric `g⁻¹ = diag(-1/A(r), A(r), 1/r², 1/(α² r²))`. -/
def bsInvMetric (α μ : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![-1 / blackStringLapse α μ (x 1), blackStringLapse α μ (x 1),
    1 / (x 1) ^ 2, 1 / (α ^ 2 * (x 1) ^ 2)]
theorem bsInvMetric_def (α μ : ℝ) (x : Fin 4 → ℝ) : bsInvMetric α μ x = diagonal ![-1 /
    blackStringLapse α μ (x 1), blackStringLapse α μ (x 1), 1 / (x 1) ^ 2,
    1 / (α ^ 2 * (x 1) ^ 2)] := by rfl

theorem det_bsMetric {α μ : ℝ} {x : Fin 4 → ℝ} (hA : blackStringLapse α μ (x 1) ≠ 0) :
    (bsMetric α μ x).det = -(α ^ 2 * (x 1) ^ 4) := by
  rw [bsMetric_def, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [hA]

theorem det_bsMetric_ne_zero {α μ : ℝ} (hα : α ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ blackStringChartSet α μ) : (bsMetric α μ x).det ≠ 0 := by
  rw [det_bsMetric hx.2]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 4 hx.1))

theorem bsMetric_mul_bsInvMetric {α μ : ℝ} (hα : α ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ blackStringChartSet α μ) : bsMetric α μ x * bsInvMetric α μ x = 1 := by
  rw [bsMetric_def, bsInvMetric_def, Matrix.diagonal_mul_diagonal]; ext i j
  by_cases hij : i = j
  · subst hij; fin_cases i <;> simp <;> field_simp [hx.1, hx.2, hα]
  · simp [hij]

theorem bsInvMetric_mul_bsMetric {α μ : ℝ} (hα : α ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ blackStringChartSet α μ) : bsInvMetric α μ x * bsMetric α μ x = 1 := by
  rw [← bsMetric_mul_bsInvMetric hα hx, bsMetric_def, bsInvMetric_def,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring

/-- Orthonormal coframe `e^A_α = diag(√A(r), 1/√A(r), r, α r)` (`main.tex:114`). -/
def bsCotetrad (α μ r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![Real.sqrt (blackStringLapse α μ r), 1 / Real.sqrt (blackStringLapse α μ r), r, α * r]
theorem bsCotetrad_def (α μ r : ℝ) : bsCotetrad α μ r = diagonal ![Real.sqrt
    (blackStringLapse α μ r), 1 / Real.sqrt (blackStringLapse α μ r), r, α * r] := by rfl

/-- Orthonormal tetrad frame `e^α_A = diag(1/√A(r), √A(r), 1/r, 1/(α r))`. -/
def bsTetrad (α μ r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![1 / Real.sqrt (blackStringLapse α μ r), Real.sqrt (blackStringLapse α μ r),
    1 / r, 1 / (α * r)]
theorem bsTetrad_def (α μ r : ℝ) : bsTetrad α μ r = diagonal ![1 / Real.sqrt
    (blackStringLapse α μ r), Real.sqrt (blackStringLapse α μ r), 1 / r, 1 / (α * r)] := by rfl

theorem bsCotetrad_transpose_mul_eta_mul_bsCotetrad {α μ : ℝ} {x : Fin 4 → ℝ}
    (hA : 0 < blackStringLapse α μ (x 1)) :
    (bsCotetrad α μ (x 1))ᵀ * minkowskiEta * bsCotetrad α μ (x 1) = bsMetric α μ x := by
  rw [bsCotetrad_def, minkowskiEta_def, bsMetric_def, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hsq := Real.sq_sqrt hA.le
  have hsq_ne : Real.sqrt (blackStringLapse α μ (x 1)) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  congr 1; ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, cons_val_zero]; nlinarith [hsq]
  · simp only [Fin.isValue, Fin.mk_one, cons_val_one, cons_val_zero, one_div]
    field_simp [hsq_ne]; rw [hsq]
  · simp only [Fin.isValue, Fin.reduceFinMk, cons_val]; ring
  · simp only [Fin.isValue, Fin.reduceFinMk, cons_val]; ring

theorem bsMetric_eq_sum_eta_mul_cotetrad {α μ : ℝ} {x : Fin 4 → ℝ}
    (hA : 0 < blackStringLapse α μ (x 1)) (a b : Fin 4) :
    bsMetric α μ x a b = ∑ A : Fin 4, ∑ B : Fin 4,
      minkowskiEta A B * bsCotetrad α μ (x 1) A a * bsCotetrad α μ (x 1) B b := by
  rw [← bsCotetrad_transpose_mul_eta_mul_bsCotetrad hA]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; ring

theorem bsTetrad_mul_bsCotetrad {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : 0 < blackStringLapse α μ r) : bsTetrad α μ r * bsCotetrad α μ r = 1 := by
  have hsq : Real.sqrt (blackStringLapse α μ r) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  rw [bsTetrad_def, bsCotetrad_def, Matrix.diagonal_mul_diagonal]; ext i j
  by_cases hij : i = j
  · subst hij; fin_cases i <;> simp <;> field_simp [hα, hr, hsq]
  · simp [hij]

theorem bsCotetrad_mul_bsTetrad {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : 0 < blackStringLapse α μ r) : bsCotetrad α μ r * bsTetrad α μ r = 1 := by
  rw [← bsTetrad_mul_bsCotetrad hα hr hA, bsTetrad_def, bsCotetrad_def,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring

/-! ### 2. Lorentzian Metric, Time Orientation, and Levi-Civita Connection -/

/-- Smooth bilinear form on `ℝ⁴` representing the Lemos black string metric at `x`. -/
def blackStringBilinCLM (α μ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  let p := fun i : Fin 4 ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  (-blackStringLapse α μ (x 1)) • (p 0).smulRight (p 0) +
    (1 / blackStringLapse α μ (x 1)) • (p 1).smulRight (p 1) +
    ((x 1) ^ 2) • (p 2).smulRight (p 2) + (α ^ 2 * (x 1) ^ 2) • (p 3).smulRight (p 3)

theorem blackStringBilinCLM_def (α μ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    blackStringBilinCLM α μ x = let p := fun i : Fin 4 ↦ EuclideanSpace.proj (𝕜 := ℝ) i
      (-blackStringLapse α μ (x 1)) • (p 0).smulRight (p 0) +
        (1 / blackStringLapse α μ (x 1)) • (p 1).smulRight (p 1) +
        ((x 1) ^ 2) • (p 2).smulRight (p 2) +
        (α ^ 2 * (x 1) ^ 2) • (p 3).smulRight (p 3) := by rfl

@[simp] theorem blackStringBilinCLM_apply (α μ : ℝ) (x v w : EuclideanSpace ℝ (Fin 4)) :
    blackStringBilinCLM α μ x v w = -blackStringLapse α μ (x 1) * (v 0 * w 0) +
      (1 / blackStringLapse α μ (x 1)) * (v 1 * w 1) +
      (x 1) ^ 2 * (v 2 * w 2) + (α ^ 2 * (x 1) ^ 2) * (v 3 * w 3) := by
  rw [blackStringBilinCLM_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul]

theorem blackStringBilinCLM_eq_bsMetric (α μ : ℝ) (x v w : EuclideanSpace ℝ (Fin 4)) :
    blackStringBilinCLM α μ x v w =
      ∑ i : Fin 4, ∑ j : Fin 4, bsMetric α μ x i j * v i * w j := by
  rw [blackStringBilinCLM_apply, bsMetric_def, Fin.sum_univ_four]; simp [Fin.sum_univ_four]; ring

theorem contDiffAt_blackStringBilinCLM {α μ : ℝ} (hα : α ≠ 0)
    {x : EuclideanSpace ℝ (Fin 4)} (hr : x 1 ≠ 0) (hA : blackStringLapse α μ (x 1) ≠ 0) :
    ContDiffAt ℝ ∞ (blackStringBilinCLM α μ) x := by
  let proj1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  have hproj1 : ContDiffAt ℝ ∞ proj1 x := proj1.contDiff.contDiffAt
  have hA_sm :
      ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) ↦ blackStringLapse α μ (y 1)) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 4) ↦ blackStringLapse α μ (y 1)) =
        fun y ↦ α ^ 2 * (proj1 y) ^ 2 - (4 * μ / α) * (proj1 y)⁻¹ by
      ext y; rw [blackStringLapse_def]; simp only [proj1, EuclideanSpace.coe_proj]; field_simp [hα]]
    exact ((contDiffAt_const (c := α ^ 2)).mul (hproj1.pow 2)).sub
      ((contDiffAt_const (c := 4 * μ / α)).mul (hproj1.inv hr))
  let e (i : Fin 4) := (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)
  rw [show blackStringBilinCLM α μ = fun y ↦ (-blackStringLapse α μ (y 1)) • e 0 +
      (1 / blackStringLapse α μ (y 1)) • e 1 + ((y 1) ^ 2) • e 2 +
      (α ^ 2 * (y 1) ^ 2) • e 3 by ext y v w; rfl]
  exact (((hA_sm.neg.smul contDiffAt_const).add ((contDiffAt_const.div hA_sm hA).smul
    contDiffAt_const)).add ((hproj1.pow 2).smul contDiffAt_const)).add
    (((contDiffAt_const (c := α ^ 2)).mul (hproj1.pow 2)).smul contDiffAt_const)

private def blackStringTangentBilin (α μ : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ] ℝ :=
  let f := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).toContinuousLinearMap
  (((blackStringBilinCLM α μ y).comp f).flip.comp f).flip

private theorem blackStringTangentBilin_apply (α μ : ℝ) (y : EuclideanSpace ℝ (Fin 4))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y) :
    blackStringTangentBilin α μ y v w = blackStringBilinCLM α μ y
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y v)
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y w) := by rfl

/-- Canonical coordinate identification `T_x U ≃L[ℝ] ℝ⁴` on `blackStringExteriorOpens α μ`. -/
def bsTangentCoord {α μ : ℝ} (x : blackStringExteriorOpens α μ) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)

theorem bsTangentCoord_apply {α μ : ℝ} (x : blackStringExteriorOpens α μ)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    bsTangentCoord x v = NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) := by rfl

/-- Exterior Lemos black string metric as a smooth nondegenerate metric on
`blackStringExteriorOpens α μ`. -/
def blackStringMetric (α μ : ℝ) (hα : 0 < α) (hμ : 0 < μ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := blackStringExteriorOpens α μ) where
  toContMDiffSection :=
    { toFun := TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (blackStringTangentBilin α μ) (blackStringExteriorOpens α μ)
      contMDiff_toFun := fun x₀ ↦ by
        refine TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear ?_
        rw [contMDiffAt_section_iff (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
          (x₀ := (x₀ : EuclideanSpace ℝ (Fin 4)))]
        have hcx := contDiffAt_blackStringBilinCLM hα.ne'
          (r_pos_of_mem_blackStringExteriorOpens hα hμ x₀).ne'
          (blackStringLapse_pos_of_mem_blackStringExteriorOpens hα hμ x₀).ne'
        refine hcx.contMDiffAt.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun y ↦ ?_
        refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
        change ((trivializationAt (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
          (fun z ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z →L[ℝ]
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z →L[ℝ] ℝ)
          (x₀ : EuclideanSpace ℝ (Fin 4))) ⟨y, blackStringTangentBilin α μ y⟩).2 v w =
          blackStringBilinCLM α μ y v w
        simp only [hom_trivializationAt_apply]
        rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
        simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
          LinearMap.id_apply]
        have hsymm (u : EuclideanSpace ℝ (Fin 4)) : (trivializationAt (EuclideanSpace ℝ (Fin 4))
            (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
            (x₀ : EuclideanSpace ℝ (Fin 4))).symm y u = u := by
          have h := (trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace 𝓘(ℝ,
            EuclideanSpace ℝ (Fin 4))) (x₀ : EuclideanSpace ℝ (Fin 4))).symm_apply_apply_mk
            (by simp : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin 4))
              (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
              (x₀ : EuclideanSpace ℝ (Fin 4))).baseSet)
            (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y)
          rwa [trivializationAt_model_space_apply] at h
        rw [hsymm v, hsymm w]; rfl }
  symm x := ⟨fun v w ↦ by
    change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (blackStringTangentBilin α μ)
        (blackStringExteriorOpens α μ) x v w =
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear (blackStringTangentBilin α μ)
        (blackStringExteriorOpens α μ) x w v
    simp only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      blackStringTangentBilin_apply, blackStringBilinCLM_apply]; ring⟩
  nondegenerate x := by
    have hr := (r_pos_of_mem_blackStringExteriorOpens hα hμ x).ne'
    have hA := (blackStringLapse_pos_of_mem_blackStringExteriorOpens hα hμ x).ne'
    have hev (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
        TauCeti.Manifold.restrictOpenTangentSpaceBilinear (blackStringTangentBilin α μ)
          (blackStringExteriorOpens α μ) x v w =
        blackStringBilinCLM α μ x.1 (bsTangentCoord x v) (bsTangentCoord x w) := by
      rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
        blackStringTangentBilin_apply, bsTangentCoord_apply, bsTangentCoord_apply]
    have hleft : ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x,
        (∀ w, TauCeti.Manifold.restrictOpenTangentSpaceBilinear (blackStringTangentBilin α μ)
          (blackStringExteriorOpens α μ) x v w = 0) → v = 0 := fun v hv ↦
      (bsTangentCoord x).injective <| by
        rw [map_zero]; refine PiLp.ext fun i ↦ ?_
        have hi := hv ((bsTangentCoord x).symm (EuclideanSpace.single i 1))
        rw [hev, (bsTangentCoord x).apply_symm_apply, blackStringBilinCLM_apply] at hi
        fin_cases i
        · exact (mul_eq_zero.mp (by simpa [PiLp.single_apply] using hi)).resolve_left
            (neg_ne_zero.mpr hA)
        · exact (mul_eq_zero.mp (by simpa [PiLp.single_apply] using hi)).resolve_left
            (one_div_ne_zero hA)
        · exact (mul_eq_zero.mp (by simpa [PiLp.single_apply] using hi)).resolve_left
            (pow_ne_zero 2 hr)
        · exact (mul_eq_zero.mp (by simpa [PiLp.single_apply] using hi)).resolve_left
            (mul_ne_zero (pow_ne_zero 2 hα.ne') (pow_ne_zero 2 hr))
    refine ⟨hleft, fun v hv ↦ hleft v fun w ↦ ?_⟩
    have hv' := hv w; change TauCeti.Manifold.restrictOpenTangentSpaceBilinear
      (blackStringTangentBilin α μ) (blackStringExteriorOpens α μ) x w v = 0 at hv'
    rw [hev] at hv' ⊢; simpa only [blackStringBilinCLM_apply, mul_comm] using hv'

@[simp] theorem blackStringMetric_apply {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (x : blackStringExteriorOpens α μ) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    blackStringMetric α μ hα hμ x v w =
      -blackStringLapse α μ (x.1 1) * (bsTangentCoord x v 0 * bsTangentCoord x w 0) +
        (1 / blackStringLapse α μ (x.1 1)) * (bsTangentCoord x v 1 * bsTangentCoord x w 1) +
        (x.1 1) ^ 2 * (bsTangentCoord x v 2 * bsTangentCoord x w 2) +
        (α ^ 2 * (x.1 1) ^ 2) * (bsTangentCoord x v 3 * bsTangentCoord x w 3) := by
  change TauCeti.Manifold.restrictOpenTangentSpaceBilinear
    (blackStringTangentBilin α μ) (blackStringExteriorOpens α μ) x v w = _
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
    blackStringTangentBilin_apply, blackStringBilinCLM_apply]; rfl

/-- The exterior Lemos black string metric is Lorentzian of signature `(3, 1)`. -/
theorem isLorentzianMetric_blackStringMetric (α μ : ℝ) (hα : 0 < α) (hμ : 0 < μ) :
    TauCeti.Manifold.IsLorentzianMetric 3 (blackStringMetric α μ hα hμ) := by
  let x₀ : blackStringExteriorOpens α μ := ⟨blackStringWitness α μ, blackStringWitness_mem α μ⟩
  refine TauCeti.Manifold.isLorentzianMetric_of_signature_eq (x₀ := x₀) ?_
  let r₀ : ℝ := x₀.1 1
  have hr₀ : 0 < r₀ := r_pos_of_mem_blackStringExteriorOpens hα hμ x₀
  have hA₀ : 0 < blackStringLapse α μ r₀ :=
    blackStringLapse_pos_of_mem_blackStringExteriorOpens hα hμ x₀
  have hsq_ne : Real.sqrt (blackStringLapse α μ r₀) ≠ 0 := (Real.sqrt_pos.mpr hA₀).ne'
  let w : Fin 4 → ℝ := ![-1, 1, 1, 1]
  let c : Fin 4 → ℝ := ![Real.sqrt (blackStringLapse α μ r₀),
    1 / Real.sqrt (blackStringLapse α μ r₀), r₀, α * r₀]
  let e₀ := (bsTangentCoord x₀).toLinearEquiv
  let f : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x₀ ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    e₀.trans ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 4)).toLinearEquiv.trans
      { toFun := fun v i ↦ c i * v i, invFun := fun v i ↦ v i / c i
        map_add' := fun _ _ ↦ by ext i; simp [mul_add]
        map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm]
        left_inv := fun _ ↦ by
          ext i; fin_cases i <;> simp [c] <;> field_simp [hr₀.ne', hα.ne', hsq_ne]
        right_inv := fun _ ↦ by
          ext i; fin_cases i <;> simp [c] <;> field_simp [hr₀.ne', hα.ne', hsq_ne] })
  let e : ((blackStringMetric α μ hα hμ x₀).toBilinForm.toQuadraticMap).IsometryEquiv
      (QuadraticMap.weightedSumSquares ℝ w) :=
    { toLinearEquiv := f
      map_app' := fun v ↦ by
        simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
          blackStringMetric_apply, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
        change w 0 • (c 0 * e₀ v 0 * (c 0 * e₀ v 0)) + w 1 • (c 1 * e₀ v 1 * (c 1 * e₀ v 1)) +
            w 2 • (c 2 * e₀ v 2 * (c 2 * e₀ v 2)) + w 3 • (c 3 * e₀ v 3 * (c 3 * e₀ v 3)) =
          -(blackStringLapse α μ r₀) * (e₀ v 0 * e₀ v 0) + (1 / blackStringLapse α μ r₀) *
            (e₀ v 1 * e₀ v 1) + r₀ ^ 2 * (e₀ v 2 * e₀ v 2) + (α ^ 2 * r₀ ^ 2) * (e₀ v 3 * e₀ v 3)
        simp only [w, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
        have hsq := Real.sq_sqrt hA₀.le
        have h4 : Real.sqrt (blackStringLapse α μ r₀) ^ 4 = blackStringLapse α μ r₀ ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
        field_simp [hsq_ne, hA₀.ne']; rw [h4, hsq]; ring }
  have hpos : sigPos ((blackStringMetric α μ hα hμ x₀).toBilinForm.toQuadraticMap) = 3 := by
    rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e⟩,
      show ({i : Fin 4 | 0 < w i} : Set (Fin 4)) = {1, 2, 3} by ext i; fin_cases i <;> simp [w]]
    simp [Set.ncard_insert_of_notMem]
  have hneg : sigNeg ((blackStringMetric α μ hα hμ x₀).toBilinForm.toQuadraticMap) = 1 := by
    rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨e⟩,
      show ({i : Fin 4 | w i < 0} : Set (Fin 4)) = {0} by ext i; fin_cases i <;> simp [w],
      Set.ncard_singleton]
  exact Prod.ext ((TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst _ x₀).trans hpos)
    ((TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd _ x₀).trans hneg)

/-- Constant coordinate vector field `∂_i` on `blackStringExteriorOpens α μ`. -/
def coordField (α μ : ℝ) (i : Fin 4) :
    Π x : blackStringExteriorOpens α μ, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  fun x ↦ (bsTangentCoord x).symm (EuclideanSpace.single i 1)

@[simp] theorem bsTangentCoord_coordField (α μ : ℝ) (i : Fin 4)
    (x : blackStringExteriorOpens α μ) :
    bsTangentCoord x (coordField α μ i x) = EuclideanSpace.single i 1 :=
  (bsTangentCoord x).apply_symm_apply _

private def ambCoordField (i : Fin 4) :
    Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
  fun _ ↦ EuclideanSpace.single i (1 : ℝ)

private theorem mpullback_coordField (α μ : ℝ) (i : Fin 4) :
    VectorField.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : blackStringExteriorOpens α μ → EuclideanSpace ℝ (Fin 4))
      (ambCoordField i) = coordField α μ i := by
  funext x; rw [VectorField.mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val x,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]; rfl

theorem contMDiff_coordField (α μ : ℝ) (i : Fin 4) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).tangent ∞
      (fun x : blackStringExteriorOpens α μ ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) x
        (coordField α μ i x)) := by
  rw [← mpullback_coordField α μ i]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (contDiff_const (c := EuclideanSpace.single i (1 : ℝ)))).mpullback_vectorField
    (contMDiff_subtype_val.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top))
    (fun x ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val]; exact ContinuousLinearMap.isInvertible_equiv)
    (by simp)

@[simp] theorem mlieBracket_coordField (α μ : ℝ) (i j : Fin 4)
    (x : blackStringExteriorOpens α μ) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (coordField α μ i) (coordField α μ j) x = 0 := by
  rw [← mpullback_coordField, ← mpullback_coordField]
  have h := mpullback_mlieBracket (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (f := (Subtype.val : blackStringExteriorOpens α μ → EuclideanSpace ℝ (Fin 4)))
    (V := ambCoordField i) (W := ambCoordField j)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2 contDiffAt_const).mdifferentiableAt
      one_ne_zero)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2 contDiffAt_const).mdifferentiableAt
      one_ne_zero)
    (contMDiff_subtype_val.contMDiffAt (n := ∞) (x := x)) (by simp)
  have heq (k : Fin 4) : ambCoordField k =
      (fun _ : EuclideanSpace ℝ (Fin 4) ↦ EuclideanSpace.single k (1 : ℝ)) := rfl
  rw [← h, VectorField.mpullback_apply, heq, heq, mlieBracket_const_model_space, map_zero]

/-- Future time orientation `∂_t` on the exterior Lemos black string spacetime. -/
def blackStringTimeOrientation (α μ : ℝ) (hα : 0 < α) (hμ : 0 < μ) :
    TauCeti.Manifold.TimeOrientation (blackStringMetric α μ hα hμ) where
  timeField := ⟨coordField α μ 0, contMDiff_coordField α μ 0⟩
  timelike x := by
    have hA := blackStringLapse_pos_of_mem_blackStringExteriorOpens hα hμ x
    change blackStringMetric α μ hα hμ x (coordField α μ 0 x) (coordField α μ 0 x) < 0
    rw [blackStringMetric_apply, bsTangentCoord_coordField]; simp [hA]

@[simp] theorem blackStringTimeOrientation_apply (α μ : ℝ) (hα : 0 < α) (hμ : 0 < μ)
    (x : blackStringExteriorOpens α μ) :
    blackStringTimeOrientation α μ hα hμ x = coordField α μ 0 x := by rfl

/-! ### 3. Metric Derivatives, Christoffel Symbols, and Koszul Identity -/

/-- Partial derivatives `∂_σ g_{ab}` of the Lemos black string metric (zero unless `σ = 1`). -/
def bsMetricDeriv (α μ : ℝ) (x : Fin 4 → ℝ) (σ a b : Fin 4) : ℝ :=
  if σ = 1 ∧ a = b then ![-blackStringLapseDeriv α μ (x 1), -blackStringLapseDeriv α μ (x 1) /
    (blackStringLapse α μ (x 1)) ^ 2, 2 * x 1, 2 * α ^ 2 * x 1] a else 0

theorem bsMetricDeriv_def (α μ : ℝ) (x : Fin 4 → ℝ) (σ a b : Fin 4) :
    bsMetricDeriv α μ x σ a b = if σ = 1 ∧ a = b then ![-blackStringLapseDeriv α μ (x 1),
      -blackStringLapseDeriv α μ (x 1) / (blackStringLapse α μ (x 1)) ^ 2,
      2 * x 1, 2 * α ^ 2 * x 1] a else 0 := by rfl

private theorem bsMetricDeriv_comm (α μ : ℝ) (x : Fin 4 → ℝ) (σ a b : Fin 4) :
    bsMetricDeriv α μ x σ a b = bsMetricDeriv α μ x σ b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · simp [bsMetricDeriv_def, hab, Ne.symm hab]

theorem hasDerivAt_bsMetric_coord {α μ : ℝ} (hα : α ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ blackStringChartSet α μ) (σ a b : Fin 4) :
    HasDerivAt (fun s : ℝ ↦ bsMetric α μ (Function.update x σ s) a b)
      (bsMetricDeriv α μ x σ a b) (x σ) := by
  by_cases hσ : σ = 1
  · subst hσ
    by_cases hab : a = b
    · subst hab
      have hA := hasDerivAt_blackStringLapse (μ := μ) hα hx.1
      revert a; refine fin4_cases ?_ ?_ ?_ ?_ <;> simp_rw [bsMetric_def, bsMetricDeriv_def]
      · convert hA.neg using 1; · ext s; simp
        simp
      · convert hA.inv hx.2 using 1; · ext s; simp [one_div]
        simp
      · convert hasDerivAt_pow 2 (x 1) using 1; · ext s; simp
        simp
      · convert (hasDerivAt_pow 2 (x 1)).const_mul (α ^ 2) using 1
        · ext s; simp
        · simp [mul_comm, mul_assoc]
    · rw [show (fun s : ℝ ↦ bsMetric α μ (Function.update x 1 s) a b) = fun _ ↦ 0 by
        ext s; rw [bsMetric_def, diagonal_apply_ne _ hab],
        bsMetricDeriv_def, ite_eq_right_iff.mpr (by simp [hab])]; exact hasDerivAt_const _ _
  · rw [show (fun s : ℝ ↦ bsMetric α μ (Function.update x σ s) a b) =
        fun _ ↦ bsMetric α μ x a b by
        ext s; rw [bsMetric_def, bsMetric_def, Function.update_of_ne (Ne.symm hσ) _ _],
        bsMetricDeriv_def, ite_eq_right_iff.mpr (by simp [hσ])]; exact hasDerivAt_const _ _

/-- Corrected Levi-Civita Christoffel symbols `Γ^lam_{nu rho}` (`main.tex:116–122`). -/
def bsChristoffel (α μ : ℝ) (x : Fin 4 → ℝ) (lam nu rho : Fin 4) : ℝ :=
  let r := x 1
  if lam = 0 ∧ (nu = 0 ∧ rho = 1 ∨ nu = 1 ∧ rho = 0) then
    (r ^ 3 * α ^ 3 + 2 * μ) / (r ^ 4 * α ^ 3 - 4 * μ * r)
  else if lam = 1 ∧ nu = 0 ∧ rho = 0 then
    r ^ 3 * α ^ 4 - 2 * α * μ - 8 * μ ^ 2 / (r ^ 3 * α ^ 2)
  else if lam = 1 ∧ nu = 1 ∧ rho = 1 then -(r ^ 3 * α ^ 3 + 2 * μ) / (r ^ 4 * α ^ 3 - 4 * r * μ)
  else if lam = 1 ∧ nu = 2 ∧ rho = 2 then -r ^ 3 * α ^ 2 + 4 * μ / α
  else if lam = 1 ∧ nu = 3 ∧ rho = 3 then -r ^ 3 * α ^ 4 + 4 * α * μ
  else if lam = 2 ∧ (nu = 1 ∧ rho = 2 ∨ nu = 2 ∧ rho = 1) ∨
      lam = 3 ∧ (nu = 1 ∧ rho = 3 ∨ nu = 3 ∧ rho = 1) then 1 / r
  else 0

theorem bsChristoffel_def (α μ : ℝ) (x : Fin 4 → ℝ) (lam nu rho : Fin 4) :
    bsChristoffel α μ x lam nu rho = let r := x 1
      if lam = 0 ∧ (nu = 0 ∧ rho = 1 ∨ nu = 1 ∧ rho = 0) then
        (r ^ 3 * α ^ 3 + 2 * μ) / (r ^ 4 * α ^ 3 - 4 * μ * r)
      else if lam = 1 ∧ nu = 0 ∧ rho = 0 then
        r ^ 3 * α ^ 4 - 2 * α * μ - 8 * μ ^ 2 / (r ^ 3 * α ^ 2)
      else if lam = 1 ∧ nu = 1 ∧ rho = 1 then -(r ^ 3 * α ^ 3 + 2 * μ) / (r ^ 4 * α ^ 3 - 4 * r * μ)
      else if lam = 1 ∧ nu = 2 ∧ rho = 2 then -r ^ 3 * α ^ 2 + 4 * μ / α
      else if lam = 1 ∧ nu = 3 ∧ rho = 3 then -r ^ 3 * α ^ 4 + 4 * α * μ
      else if lam = 2 ∧ (nu = 1 ∧ rho = 2 ∨ nu = 2 ∧ rho = 1) ∨
          lam = 3 ∧ (nu = 1 ∧ rho = 3 ∨ nu = 3 ∧ rho = 1) then 1 / r else 0 := by rfl

theorem bsChristoffel_symm (α μ : ℝ) (x : Fin 4 → ℝ) (lam nu rho : Fin 4) :
    bsChristoffel α μ x lam nu rho = bsChristoffel α μ x lam rho nu := by
  revert lam nu rho; refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    refine fin4_cases ?_ ?_ ?_ ?_ <;> rfl

/-- Formalization note on `main.tex:122`: `Γ²₃₁ = 0 ≠ 1 / r` for `r ≠ 0`, while `Γ³₁₃ = Γ³₃₁ = 1
/ r`. -/
theorem bsChristoffel_erratum_231 (α μ : ℝ) {x : Fin 4 → ℝ} (hr : x 1 ≠ 0) :
    bsChristoffel α μ x 2 3 1 = 0 ∧ bsChristoffel α μ x 2 3 1 ≠ 1 / x 1 ∧
      bsChristoffel α μ x 3 1 3 = 1 / x 1 ∧ bsChristoffel α μ x 3 3 1 = 1 / x 1 := by
  refine ⟨rfl, ?_, rfl, rfl⟩; rw [bsChristoffel_def]; simp [one_div, hr.symm]

private theorem bsDenom_ne_zero {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : blackStringLapse α μ r ≠ 0) : r ^ 4 * α ^ 3 - 4 * μ * r ≠ 0 := by
  rw [show r ^ 4 * α ^ 3 - 4 * μ * r = α * r ^ 2 * blackStringLapse α μ r by
    rw [blackStringLapse_def]; field_simp [hα, hr]]
  exact mul_ne_zero (mul_ne_zero hα (pow_ne_zero 2 hr)) hA

private theorem blackStringLapse_frac {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    blackStringLapse α μ r = (α ^ 3 * r ^ 3 - 4 * μ) / (α * r) := by
  rw [blackStringLapse_def]; field_simp [hα, hr]

private theorem blackStringLapseDeriv_frac {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    blackStringLapseDeriv α μ r = (2 * α ^ 3 * r ^ 3 + 4 * μ) / (α * r ^ 2) := by
  rw [blackStringLapseDeriv_def]; field_simp [hα, hr]

private theorem bsMetric_diag_eval (α μ : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    bsMetric α μ x i i = ![-blackStringLapse α μ (x 1), 1 / blackStringLapse α μ (x 1),
      (x 1) ^ 2, α ^ 2 * (x 1) ^ 2] i := by rw [bsMetric_def, diagonal_apply_eq]

private theorem two_mul_sum_bsMetric_eq (α μ : ℝ) (x : Fin 4 → ℝ) (σ ν ρ : Fin 4) :
    2 * ∑ lam : Fin 4, bsMetric α μ x σ lam * bsChristoffel α μ x lam ν ρ =
      2 * bsMetric α μ x σ σ * bsChristoffel α μ x σ ν ρ := by
  rw [Finset.sum_eq_single σ (fun l _ hl ↦ ?_) (fun h ↦ absurd (Finset.mem_univ σ) h)]
  · ring
  · rw [bsMetric_def, diagonal_apply_ne _ hl.symm, zero_mul]

theorem two_mul_sum_bsMetric_mul_bsChristoffel {α μ : ℝ} (hα : α ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ blackStringChartSet α μ) (sigma nu rho : Fin 4) :
    2 * ∑ lam : Fin 4, bsMetric α μ x sigma lam * bsChristoffel α μ x lam nu rho =
      bsMetricDeriv α μ x nu rho sigma + bsMetricDeriv α μ x rho nu sigma -
        bsMetricDeriv α μ x sigma nu rho := by
  have hr := hx.1; have hA := hx.2
  have hden := bsDenom_ne_zero hα hr hA
  have hden' : (x 1) ^ 4 * α ^ 3 - 4 * x 1 * μ ≠ 0 := by convert hden using 1; ring
  have hden4 : α ^ 3 * (x 1) ^ 3 - 4 * μ ≠ 0 := fun h ↦ hden (by linear_combination x 1 * h)
  rw [two_mul_sum_bsMetric_eq, bsMetric_diag_eval, bsChristoffel_def,
    bsMetricDeriv_def, bsMetricDeriv_def, bsMetricDeriv_def]
  revert sigma nu rho
  (refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    refine fin4_cases ?_ ?_ ?_ ?_)
    <;> simp only [Fin.reduceEq, and_true, and_false, or_true, or_false, and_self, or_self,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    <;> first
      | ring1
      | (field_simp [hr]; ring1)
      | (rw [blackStringLapse_frac hα hr]
         try rw [blackStringLapseDeriv_frac hα hr]
         field_simp [hα, hr, hden, hden', hden4]; ring1)

theorem bsChristoffel_eq_invMetric_koszul {α μ : ℝ} (hα : α ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ blackStringChartSet α μ) (lam nu rho : Fin 4) :
    bsChristoffel α μ x lam nu rho =
      (1 / 2 : ℝ) * ∑ sigma : Fin 4, bsInvMetric α μ x lam sigma *
        (bsMetricDeriv α μ x nu rho sigma + bsMetricDeriv α μ x rho nu sigma -
          bsMetricDeriv α μ x sigma nu rho) := by
  have hmul : ∑ s : Fin 4, bsInvMetric α μ x lam s *
        (2 * ∑ k : Fin 4, bsMetric α μ x s k * bsChristoffel α μ x k nu rho) =
      ∑ s : Fin 4, bsInvMetric α μ x lam s * (bsMetricDeriv α μ x nu rho s +
        bsMetricDeriv α μ x rho nu s - bsMetricDeriv α μ x s nu rho) :=
    Finset.sum_congr rfl fun s _ ↦ by rw [two_mul_sum_bsMetric_mul_bsChristoffel hα hx s nu rho]
  rw [← hmul]
  have hinv : ∑ s : Fin 4, bsInvMetric α μ x lam s *
        (2 * ∑ k : Fin 4, bsMetric α μ x s k * bsChristoffel α μ x k nu rho) =
      2 * ∑ k : Fin 4, (bsInvMetric α μ x * bsMetric α μ x) lam k *
        bsChristoffel α μ x k nu rho := by
    simp only [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  rw [hinv, bsInvMetric_mul_bsMetric hα hx]; simp [Matrix.one_apply]

private theorem mvfderiv_bsMetric_coord {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (i j k : Fin 4) (x : blackStringExteriorOpens α μ) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun y : blackStringExteriorOpens α μ ↦
          blackStringMetric α μ hα hμ y (coordField α μ i y) (coordField α μ j y))
        x (coordField α μ k x) = bsMetricDeriv α μ x.1 k i j := by
  have hfun : (fun y : blackStringExteriorOpens α μ ↦
        blackStringMetric α μ hα hμ y (coordField α μ i y) (coordField α μ j y)) =
      (fun p : EuclideanSpace ℝ (Fin 4) ↦ bsMetric α μ p i j) ∘ Subtype.val := by
    ext y; change blackStringMetric α μ hα hμ y (coordField α μ i y) (coordField α μ j y) =
      bsMetric α μ y.1 i j
    rw [blackStringMetric_apply, bsTangentCoord_coordField, bsTangentCoord_coordField,
      ← blackStringBilinCLM_apply, blackStringBilinCLM_eq_bsMetric]; simp
  have hxchart := mem_blackStringChartSet_of_mem_exterior hα hμ x.2
  let φ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦
    x.1 + (s - x.1 k) • EuclideanSpace.single k (1 : ℝ)
  have hφd : HasDerivAt φ (EuclideanSpace.single k (1 : ℝ)) (x.1 k) := by
    simpa [φ] using (((hasDerivAt_id (x.1 k)).sub_const (x.1 k)).smul_const
      (EuclideanSpace.single k (1 : ℝ))).const_add x.1
  have hg_diff : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 4) ↦ bsMetric α μ p i j)
      x.1 := by
    by_cases hij : i = j
    · subst hij
      let proj1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
      have hproj1 : DifferentiableAt ℝ proj1 x.1 := proj1.differentiableAt
      have hA_diff : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 4) ↦
          blackStringLapse α μ (p 1)) x.1 := by
        rw [show (fun p : EuclideanSpace ℝ (Fin 4) ↦ blackStringLapse α μ (p 1)) =
            fun p ↦ α ^ 2 * (proj1 p) ^ 2 - (4 * μ / α) * (proj1 p)⁻¹ by
          ext p; rw [blackStringLapse_def]; simp only [proj1, EuclideanSpace.coe_proj]
          field_simp [hα.ne']]
        exact ((hproj1.pow 2).const_mul (α ^ 2)).sub ((hproj1.inv hxchart.1).const_mul (4 * μ / α))
      fin_cases i
      · simp only [bsMetric_def, diagonal_apply_eq]; exact hA_diff.neg
      · simp only [bsMetric_def, diagonal_apply_eq, one_div]; exact hA_diff.inv hxchart.2
      · simp only [bsMetric_def, diagonal_apply_eq]; exact hproj1.pow 2
      · simp only [bsMetric_def, diagonal_apply_eq]; exact (hproj1.pow 2).const_mul (α ^ 2)
    · rw [show (fun p : EuclideanSpace ℝ (Fin 4) ↦ bsMetric α μ p i j) = fun _ ↦ 0 by
        ext p; rw [bsMetric_def, diagonal_apply_ne _ hij]]
      exact differentiableAt_const _
  have hfg : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 4) ↦ bsMetric α μ p i j)
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 4) ↦ bsMetric α μ p i j) x.1) (φ (x.1 k)) := by
    simpa [φ] using hg_diff.hasFDerivAt
  have hcomp := hfg.comp_hasDerivAt (x.1 k) hφd
  rw [show ((fun p : EuclideanSpace ℝ (Fin 4) ↦ bsMetric α μ p i j) ∘ φ) =
      fun s : ℝ ↦ bsMetric α μ (Function.update (x.1 : Fin 4 → ℝ) k s) i j by
    ext s; simp only [Function.comp_apply, bsMetric_def]
    have h1 : (φ s : Fin 4 → ℝ) 1 = Function.update (x.1 : Fin 4 → ℝ) k s 1 := by
      by_cases h1k : (1 : Fin 4) = k <;> simp [φ, h1k]
    rw [h1]] at hcomp
  rw [hfun, mvfderiv_comp_apply x hg_diff.mdifferentiableAt
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x),
    TauCeti.Manifold.mfderiv_subtype_val x, ContinuousLinearEquiv.coe_coe, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  simpa only [← bsTangentCoord_apply, bsTangentCoord_coordField] using
    hcomp.unique (hasDerivAt_bsMetric_coord hα.ne' hxchart k i j)

/-- Pairing of the manifold Levi-Civita connection of `blackStringMetric` on coordinate basis
fields matches the Koszul Christoffel formula. -/
theorem two_apply_leviCivitaConnection_coordField {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (x : blackStringExteriorOpens α μ) (sigma nu rho : Fin 4) :
    2 * (blackStringMetric α μ hα hμ) x
        ((blackStringMetric α μ hα hμ).leviCivitaConnection
          (coordField α μ nu) x (coordField α μ rho x))
        (coordField α μ sigma x) =
      2 * ∑ lam : Fin 4, bsMetric α μ x.1 sigma lam * bsChristoffel α μ x.1 lam nu rho := by
  rw [(blackStringMetric α μ hα hμ).two_apply_leviCivitaConnection_eq_koszul
    ((contMDiff_coordField α μ rho x).mdifferentiableAt (by simp))
    ((contMDiff_coordField α μ nu x).mdifferentiableAt (by simp))
    ((contMDiff_coordField α μ sigma x).mdifferentiableAt (by simp)),
    TauCeti.Manifold.ContMDiffNondegenerateMetric.koszul_apply]
  simp only [mlieBracket_coordField, map_zero, zero_apply, add_zero, sub_zero,
    mvfderiv_bsMetric_coord hα hμ]
  rw [bsMetricDeriv_comm α μ x.1 nu sigma rho, bsMetricDeriv_comm α μ x.1 sigma rho nu,
    show bsMetricDeriv α μ x.1 rho nu sigma + bsMetricDeriv α μ x.1 nu rho sigma -
        bsMetricDeriv α μ x.1 sigma nu rho =
      bsMetricDeriv α μ x.1 nu rho sigma + bsMetricDeriv α μ x.1 rho nu sigma -
        bsMetricDeriv α μ x.1 sigma nu rho by ring]
  exact (two_mul_sum_bsMetric_mul_bsChristoffel hα.ne'
    (mem_blackStringChartSet_of_mem_exterior hα hμ x.2) sigma nu rho).symm

/-- Component expansion `∇_{∂_ρ} ∂_ν = ∑_λ Γ^λ_{νρ} ∂_λ` of `blackStringMetric`'s Levi-Civita
connection on coordinate vector fields. -/
theorem leviCivitaConnection_coordField_eq {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (x : blackStringExteriorOpens α μ) (nu rho : Fin 4) :
    (blackStringMetric α μ hα hμ).leviCivitaConnection
        (coordField α μ nu) x (coordField α μ rho x) =
      ∑ lam : Fin 4, bsChristoffel α μ x.1 lam nu rho • coordField α μ lam x := by
  let g := blackStringMetric α μ hα hμ
  let lhs := g.leviCivitaConnection (coordField α μ nu) x (coordField α μ rho x)
  let rhs := ∑ lam : Fin 4, bsChristoffel α μ x.1 lam nu rho • coordField α μ lam x
  rw [← sub_eq_zero]; refine (g.nondegenerate x).1 (lhs - rhs) fun w ↦ ?_
  have hw : w = ∑ sigma : Fin 4, bsTangentCoord x w sigma • coordField α μ sigma x := by
    apply (bsTangentCoord x).injective
    rw [map_sum, Fin.sum_univ_four]; simp only [map_smul, bsTangentCoord_coordField]
    refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp
  rw [hw, map_sum]; refine Finset.sum_eq_zero fun sigma _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  have hpair : g x (lhs - rhs) (coordField α μ sigma x) = 0 := by
    rw [map_sub, sub_apply]
    have hlhs := two_apply_leviCivitaConnection_coordField hα hμ x sigma nu rho
    have hrhs : g x rhs (coordField α μ sigma x) =
        ∑ lam : Fin 4, bsMetric α μ x.1 sigma lam * bsChristoffel α μ x.1 lam nu rho := by
      simp only [rhs, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, g, blackStringMetric_apply,
        bsTangentCoord_coordField, bsMetric_def]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      fin_cases sigma <;> fin_cases lam <;> simp <;> ring
    linarith
  simp only [ContinuousLinearMap.toBilinForm_apply]; rw [hpair, mul_zero]

/-! ### 4. Spin Connection `ω_{ABμ}` and Fock–Ivanenko Coefficients `Γ_μ` -/

/-- Partial derivatives `∂_ν e^b_B(r)` of the orthonormal tetrad `bsTetrad`. -/
def bsTetradDeriv (α μ r : ℝ) (ν b B : Fin 4) : ℝ :=
  if ν = 1 ∧ b = B then ![-blackStringLapseDeriv α μ r / (2 * blackStringLapse α μ r *
    Real.sqrt (blackStringLapse α μ r)), blackStringLapseDeriv α μ r /
    (2 * Real.sqrt (blackStringLapse α μ r)), -1 / r ^ 2, -1 / (α * r ^ 2)] b else 0

theorem bsTetradDeriv_def (α μ r : ℝ) (ν b B : Fin 4) : bsTetradDeriv α μ r ν b B =
    if ν = 1 ∧ b = B then ![-blackStringLapseDeriv α μ r / (2 * blackStringLapse α μ r *
      Real.sqrt (blackStringLapse α μ r)), blackStringLapseDeriv α μ r /
      (2 * Real.sqrt (blackStringLapse α μ r)), -1 / r ^ 2, -1 / (α * r ^ 2)] b else 0 := by rfl

theorem hasDerivAt_bsTetrad_coord {α μ : ℝ} (hα : α ≠ 0) {x : Fin 4 → ℝ}
    (hr : x 1 ≠ 0) (hA : 0 < blackStringLapse α μ (x 1)) (ν b B : Fin 4) :
    HasDerivAt (fun s : ℝ ↦ bsTetrad α μ (Function.update x ν s 1) b B)
      (bsTetradDeriv α μ (x 1) ν b B) (x ν) := by
  by_cases hν : ν = 1
  · subst hν
    by_cases hbB : b = B
    · subst hbB
      have hsq_d := (hasDerivAt_blackStringLapse (μ := μ) hα hr).sqrt hA.ne'
      have hsq_ne : Real.sqrt (blackStringLapse α μ (x 1)) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
      revert b; refine fin4_cases ?_ ?_ ?_ ?_ <;> simp_rw [bsTetrad_def, bsTetradDeriv_def]
      · convert hsq_d.inv hsq_ne using 1; · ext s; simp [one_div]
        simp [Real.sq_sqrt hA.le]; ring
      · simpa using hsq_d
      · convert hasDerivAt_inv hr using 1; · ext s; simp [one_div]
        simp [neg_div]
      · convert ((hasDerivAt_id (x 1)).const_mul α).inv (mul_ne_zero hα hr) using 1
        · ext s; simp [one_div]
        · simp; field_simp [hα, hr]
    · rw [show (fun s : ℝ ↦ bsTetrad α μ (Function.update x 1 s 1) b B) = fun _ ↦ 0 by
        ext s; rw [bsTetrad_def, diagonal_apply_ne _ hbB],
        bsTetradDeriv_def, ite_eq_right_iff.mpr (by simp [hbB])]; exact hasDerivAt_const _ _
  · rw [show (fun s : ℝ ↦ bsTetrad α μ (Function.update x ν s 1) b B) =
        fun _ ↦ bsTetrad α μ (x 1) b B by ext s; rw [Function.update_of_ne (Ne.symm hν)],
        bsTetradDeriv_def, ite_eq_right_iff.mpr (by simp [hν])]; exact hasDerivAt_const _ _

/-- Cartan/Ricci spin connection `ω_{ABν} = g_{ab} e^a_A (∂_ν e^b_B + ∑_λ Γ^b_{νλ} e^λ_B)`
(`main.tex:126`). -/
def bsSpinConn (α μ r : ℝ) (A B ν : Fin 4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, bsMetric α μ (fun _ ↦ r) a b * bsTetrad α μ r a A *
    (bsTetradDeriv α μ r ν b B +
      ∑ lam : Fin 4, bsChristoffel α μ (fun _ ↦ r) b ν lam * bsTetrad α μ r lam B)

theorem bsSpinConn_def (α μ r : ℝ) (A B ν : Fin 4) : bsSpinConn α μ r A B ν =
    ∑ a : Fin 4, ∑ b : Fin 4, bsMetric α μ (fun _ ↦ r) a b * bsTetrad α μ r a A *
      (bsTetradDeriv α μ r ν b B +
        ∑ lam : Fin 4, bsChristoffel α μ (fun _ ↦ r) b ν lam * bsTetrad α μ r lam B) := by rfl

private theorem bsSpinConn_eq_single (α μ r : ℝ) (A B ν : Fin 4) :
    bsSpinConn α μ r A B ν = bsMetric α μ (fun _ ↦ r) A A * bsTetrad α μ r A A *
      (bsTetradDeriv α μ r ν A B +
        bsChristoffel α μ (fun _ ↦ r) A ν B * bsTetrad α μ r B B) := by
  rw [bsSpinConn_def]
  rw [Finset.sum_eq_single A (fun a _ haA ↦ Finset.sum_eq_zero fun b _ ↦ by
    rw [bsTetrad_def, diagonal_apply_ne _ haA, mul_zero, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ A) h)]
  rw [Finset.sum_eq_single A (fun b _ hbA ↦ by
    rw [bsMetric_def, diagonal_apply_ne _ hbA.symm, zero_mul, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ A) h)]
  rw [Finset.sum_eq_single B (fun l _ hlB ↦ by
    rw [bsTetrad_def, diagonal_apply_ne _ hlB, mul_zero]) (fun h ↦ absurd (Finset.mem_univ B) h)]

private theorem bsTetrad_diag_eval (α μ r : ℝ) (i : Fin 4) :
    bsTetrad α μ r i i = ![1 / Real.sqrt (blackStringLapse α μ r),
      Real.sqrt (blackStringLapse α μ r), 1 / r, 1 / (α * r)] i := by
  rw [bsTetrad_def, diagonal_apply_eq]

/-- Exact evaluation of all 64 spin-connection components `ω_{ABν}` (`main.tex:130–132`). -/
theorem bsSpinConn_eq {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : 0 < blackStringLapse α μ r) (A B ν : Fin 4) :
    bsSpinConn α μ r A B ν =
      if A = 0 ∧ B = 1 ∧ ν = 0 then -α ^ 2 * r - 2 * μ / (α * r ^ 2)
      else if A = 1 ∧ B = 0 ∧ ν = 0 then α ^ 2 * r + 2 * μ / (α * r ^ 2)
      else if A = 1 ∧ B = 2 ∧ ν = 2 then -Real.sqrt (blackStringLapse α μ r)
      else if A = 2 ∧ B = 1 ∧ ν = 2 then Real.sqrt (blackStringLapse α μ r)
      else if A = 1 ∧ B = 3 ∧ ν = 3 then -α * Real.sqrt (blackStringLapse α μ r)
      else if A = 3 ∧ B = 1 ∧ ν = 3 then α * Real.sqrt (blackStringLapse α μ r) else 0 := by
  have hsq := Real.sq_sqrt hA.le
  have hsq_ne : Real.sqrt (blackStringLapse α μ r) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hden := bsDenom_ne_zero hα hr hA.ne'
  have hden' : r ^ 4 * α ^ 3 - 4 * r * μ ≠ 0 := by convert hden using 1; ring
  have hden4 : α ^ 3 * r ^ 3 - 4 * μ ≠ 0 := fun h ↦ hden (by linear_combination r * h)
  rw [bsSpinConn_eq_single, bsMetric_diag_eval, bsTetrad_diag_eval, bsTetrad_diag_eval,
    bsTetradDeriv_def, bsChristoffel_def]
  revert A B ν
  (refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    refine fin4_cases ?_ ?_ ?_ ?_)
    <;> simp only [Fin.reduceEq, and_true, and_false, or_true, or_false, and_self, or_self,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    <;> first
      | ring1
      | (field_simp [hα, hr, hsq_ne]; ring1)
      | (field_simp [hα, hr, hA.ne', hsq_ne, hden, hden', hden4]
         try rw [hsq]
         rw [blackStringLapse_frac hα hr]
         try rw [blackStringLapseDeriv_frac hα hr]
         field_simp [hα, hr]; ring1)

theorem bsSpinConn_antisymm {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : 0 < blackStringLapse α μ r) (A B ν : Fin 4) :
    bsSpinConn α μ r A B ν = -bsSpinConn α μ r B A ν := by
  revert A B ν
  (refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    refine fin4_cases ?_ ?_ ?_ ?_) <;> simp [bsSpinConn_eq hα hr hA] <;> ring1

theorem bsSpinConn_010 {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) (hA : 0 < blackStringLapse α μ r) :
    bsSpinConn α μ r 0 1 0 = -α ^ 2 * r - 2 * μ / (α * r ^ 2) := by
  rw [bsSpinConn_eq hα hr hA]; simp

theorem bsSpinConn_122 {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) (hA : 0 < blackStringLapse α μ r) :
    bsSpinConn α μ r 1 2 2 = -Real.sqrt (blackStringLapse α μ r) := by
  rw [bsSpinConn_eq hα hr hA]; simp

theorem bsSpinConn_133 {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) (hA : 0 < blackStringLapse α μ r) :
    bsSpinConn α μ r 1 3 3 = -α * Real.sqrt (blackStringLapse α μ r) := by
  rw [bsSpinConn_eq hα hr hA]; simp

/-- Flat 2-component Weyl gamma matrices `γ⁰ = I₂` and `γⁱ = σⁱ` built from `TauCeti.pauli`. -/
def weylGamma : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1 | 1 => TauCeti.pauli ![1, 0, 0]
  | 2 => TauCeti.pauli ![0, 1, 0] | 3 => TauCeti.pauli ![0, 0, 1]

theorem weylGamma_def : weylGamma = fun i : Fin 4 ↦ match i with
    | 0 => 1 | 1 => TauCeti.pauli ![1, 0, 0]
    | 2 => TauCeti.pauli ![0, 1, 0] | 3 => TauCeti.pauli ![0, 0, 1] := by rfl

@[simp] theorem weylGamma_zero : weylGamma 0 = 1 := by rfl
@[simp] theorem weylGamma_one : weylGamma 1 = TauCeti.pauli ![1, 0, 0] := by rfl
@[simp] theorem weylGamma_two : weylGamma 2 = TauCeti.pauli ![0, 1, 0] := by rfl
@[simp] theorem weylGamma_three : weylGamma 3 = TauCeti.pauli ![0, 0, 1] := by rfl

theorem weylGamma_one_eq : weylGamma 1 = !![(0 : ℂ), 1; 1, 0] := by
  rw [weylGamma_one, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem weylGamma_two_eq : weylGamma 2 = !![(0 : ℂ), -I; I, 0] := by
  rw [weylGamma_two, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem weylGamma_three_eq : weylGamma 3 = !![(1 : ℂ), 0; 0, -1] := by
  rw [weylGamma_three, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem weylGamma_one_mul_two_add_two_mul_one :
    weylGamma 1 * weylGamma 2 + weylGamma 2 * weylGamma 1 = 0 := by
  rw [weylGamma_one_eq, weylGamma_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem weylGamma_one_mul_three_add_three_mul_one :
    weylGamma 1 * weylGamma 3 + weylGamma 3 * weylGamma 1 = 0 := by
  rw [weylGamma_one_eq, weylGamma_three_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem weylGamma_two_mul_one_mul_two :
    weylGamma 2 * (weylGamma 1 * weylGamma 2) = -weylGamma 1 := by
  rw [weylGamma_one_eq, weylGamma_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem weylGamma_three_mul_one_mul_three :
    weylGamma 3 * (weylGamma 1 * weylGamma 3) = -weylGamma 1 := by
  rw [weylGamma_one_eq, weylGamma_three_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Full Fock–Ivanenko spin connection `Γ_ν = (1/4) ∑_{A,B} ω_{ABν} γ^A γ^B` (`main.tex:137`). -/
def fockIvanenkoFull (α μ r : ℝ) (ν : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 4 : ℂ) • ∑ A : Fin 4, ∑ B : Fin 4,
    (bsSpinConn α μ r A B ν : ℂ) • (weylGamma A * weylGamma B)

theorem fockIvanenkoFull_def (α μ r : ℝ) (ν : Fin 4) :
    fockIvanenkoFull α μ r ν = (1 / 4 : ℂ) • ∑ A : Fin 4, ∑ B : Fin 4,
      (bsSpinConn α μ r A B ν : ℂ) • (weylGamma A * weylGamma B) := by rfl

/-- Ordered Fock–Ivanenko coefficients `Γ_0..Γ_3` from `main.tex:141–144`. -/
def fockIvanenkoOrdered (α μ r : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (1 / 4 : ℂ) • (bsSpinConn α μ r 0 1 0 : ℂ) • (weylGamma 0 * weylGamma 1) | 1 => 0
  | 2 => (1 / 4 : ℂ) • (bsSpinConn α μ r 1 2 2 : ℂ) • (weylGamma 1 * weylGamma 2)
  | 3 => (1 / 4 : ℂ) • (bsSpinConn α μ r 1 3 3 : ℂ) • (weylGamma 1 * weylGamma 3)

theorem fockIvanenkoOrdered_def (α μ r : ℝ) : fockIvanenkoOrdered α μ r = fun
    | 0 => (1 / 4 : ℂ) • (bsSpinConn α μ r 0 1 0 : ℂ) • (weylGamma 0 * weylGamma 1) | 1 => 0
    | 2 => (1 / 4 : ℂ) • (bsSpinConn α μ r 1 2 2 : ℂ) • (weylGamma 1 * weylGamma 2)
    | 3 => (1 / 4 : ℂ) • (bsSpinConn α μ r 1 3 3 : ℂ) • (weylGamma 1 * weylGamma 3) := by rfl

theorem fockIvanenkoOrdered_zero {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : 0 < blackStringLapse α μ r) : fockIvanenkoOrdered α μ r 0 = (1 / 4 : ℂ) •
      ((-α ^ 2 * (r : ℂ) - 2 * μ / (α * (r : ℂ) ^ 2))) • (weylGamma 0 * weylGamma 1) := by
  rw [fockIvanenkoOrdered_def, bsSpinConn_010 hα hr hA]; push_cast; rfl

theorem fockIvanenkoOrdered_one (α μ r : ℝ) : fockIvanenkoOrdered α μ r 1 = 0 := by rfl

theorem fockIvanenkoOrdered_two {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : 0 < blackStringLapse α μ r) : fockIvanenkoOrdered α μ r 2 = (1 / 4 : ℂ) •
      (-(Real.sqrt (blackStringLapse α μ r) : ℂ)) • (weylGamma 1 * weylGamma 2) := by
  rw [fockIvanenkoOrdered_def, bsSpinConn_122 hα hr hA]; push_cast; rfl

theorem fockIvanenkoOrdered_three {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : 0 < blackStringLapse α μ r) : fockIvanenkoOrdered α μ r 3 = (1 / 4 : ℂ) •
      (-(α * (Real.sqrt (blackStringLapse α μ r) : ℂ))) • (weylGamma 1 * weylGamma 3) := by
  rw [fockIvanenkoOrdered_def, bsSpinConn_133 hα hr hA]; push_cast; rw [neg_mul]

/-- In `fockIvanenkoFull`, `Γ_0 = 0` because `γ⁰ = I₂` commutes with `γ¹ = σ¹`. -/
theorem fockIvanenkoFull_zero {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : 0 < blackStringLapse α μ r) : fockIvanenkoFull α μ r 0 = 0 := by
  rw [fockIvanenkoFull_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, bsSpinConn_eq hα hr hA, Fin.reduceEq, and_true, and_false,
    true_and, false_and, and_self, ↓reduceIte, Complex.ofReal_zero, zero_smul, add_zero, zero_add,
    weylGamma_zero, one_mul, mul_one, ← add_smul]
  rw [← Complex.ofReal_add, show (-α ^ 2 * r - 2 * μ / (α * r ^ 2)) +
    (α ^ 2 * r + 2 * μ / (α * r ^ 2)) = 0 by ring, Complex.ofReal_zero, zero_smul, smul_zero]

theorem fockIvanenkoFull_one {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : 0 < blackStringLapse α μ r) : fockIvanenkoFull α μ r 1 = 0 := by
  rw [fockIvanenkoFull_def, Fin.sum_univ_four]; simp [bsSpinConn_eq hα hr hA]

/-- For `μ = 2`, `fockIvanenkoFull` is twice `fockIvanenkoOrdered` since `γ² γ¹ = -γ¹ γ²`. -/
theorem fockIvanenkoFull_two {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : 0 < blackStringLapse α μ r) :
    fockIvanenkoFull α μ r 2 = (2 : ℂ) • fockIvanenkoOrdered α μ r 2 := by
  rw [fockIvanenkoFull_def, fockIvanenkoOrdered_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, bsSpinConn_eq hα hr hA, Fin.reduceEq, and_true, and_false,
    true_and, false_and, and_self, ↓reduceIte, Complex.ofReal_zero, zero_smul, add_zero, zero_add,
    Complex.ofReal_neg, neg_smul]
  rw [eq_neg_of_add_eq_zero_right weylGamma_one_mul_two_add_two_mul_one, smul_neg]; module

/-- For `μ = 3`, `fockIvanenkoFull` is twice `fockIvanenkoOrdered` since `γ³ γ¹ = -γ¹ γ³`. -/
theorem fockIvanenkoFull_three {α μ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : 0 < blackStringLapse α μ r) :
    fockIvanenkoFull α μ r 3 = (2 : ℂ) • fockIvanenkoOrdered α μ r 3 := by
  rw [fockIvanenkoFull_def, fockIvanenkoOrdered_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, bsSpinConn_eq hα hr hA, Fin.reduceEq, and_true, and_false,
    true_and, false_and, and_self, ↓reduceIte, Complex.ofReal_zero, zero_smul, add_zero, zero_add]
  rw [eq_neg_of_add_eq_zero_right weylGamma_one_mul_three_add_three_mul_one, smul_neg]
  push_cast; rw [neg_mul, neg_smul]; module

/-! ### 5. Weyl Equation Ansatz and Radial Matrix System -/

/-- Curved spacetime gamma matrices `bar{γ}^ν = e^ν_A γ^A` (`main.tex:151`). -/
def curvedWeylGamma (α μ r : ℝ) (ν : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ A : Fin 4, (bsTetrad α μ r ν A : ℂ) • weylGamma A

theorem curvedWeylGamma_def (α μ r : ℝ) (ν : Fin 4) :
    curvedWeylGamma α μ r ν = ∑ A : Fin 4, (bsTetrad α μ r ν A : ℂ) • weylGamma A := by rfl

private theorem curvedWeylGamma_eval (α μ r : ℝ) (ν : Fin 4) :
    curvedWeylGamma α μ r ν = (bsTetrad α μ r ν ν : ℂ) • weylGamma ν := by
  rw [curvedWeylGamma_def]
  refine Finset.sum_eq_single ν (fun A _ hA ↦ ?_) (fun h ↦ absurd (Finset.mem_univ ν) h)
  rw [bsTetrad_def, diagonal_apply_ne _ hA.symm, Complex.ofReal_zero, zero_smul]

/-- Spinor ansatz `ψ = exp(-i(E t + m φ + k z)) (ψ₁(r), ψ₂(r))ᵀ` (`main.tex:153`). -/
def weylAnsatz (E m k : ℝ) (ψ₁ ψ₂ : ℝ → ℂ) (x : Fin 4 → ℝ) : Fin 2 → ℂ :=
  Complex.exp (-I * ((E : ℂ) * x 0 + m * x 2 + k * x 3)) • ![ψ₁ (x 1), ψ₂ (x 1)]

theorem weylAnsatz_def (E m k : ℝ) (ψ₁ ψ₂ : ℝ → ℂ) (x : Fin 4 → ℝ) : weylAnsatz E m k ψ₁ ψ₂ x =
    Complex.exp (-I * ((E : ℂ) * x 0 + m * x 2 + k * x 3)) • ![ψ₁ (x 1), ψ₂ (x 1)] := by rfl

/-- Partial coordinate derivative `∂_ν ψ` of a 2-component spinor field on `Fin 4 → ℝ`. -/
def coordDerivSpinor (ψ : (Fin 4 → ℝ) → (Fin 2 → ℂ)) (ν : Fin 4) (x : Fin 4 → ℝ) : Fin 2 → ℂ :=
  fun i ↦ deriv (fun s : ℝ ↦ ψ (Function.update x ν s) i) (x ν)

theorem coordDerivSpinor_def (ψ : (Fin 4 → ℝ) → (Fin 2 → ℂ)) (ν : Fin 4) (x : Fin 4 → ℝ) :
    coordDerivSpinor ψ ν x =
      fun i ↦ deriv (fun s : ℝ ↦ ψ (Function.update x ν s) i) (x ν) := by rfl

private theorem deriv_exp_linear (a b c : ℂ) (t : ℝ) :
    deriv (fun s : ℝ ↦ Complex.exp (-I * (a * s + b)) * c) t =
      (-I * a) * (Complex.exp (-I * (a * t + b)) * c) := by
  have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have harg : HasDerivAt (fun s : ℝ ↦ -I * (a * s + b)) (-I * a) t := by
    simpa using ((hid.const_mul a).add_const b).const_mul (-I)
  simpa [mul_assoc] using
    (((Complex.hasDerivAt_exp (-I * (a * t + b))).scomp t harg).mul_const c).deriv

private theorem coordDerivSpinor_weylAnsatz (E m k : ℝ) (ψ₁ ψ₂ : ℝ → ℂ) (x : Fin 4 → ℝ) :
    coordDerivSpinor (weylAnsatz E m k ψ₁ ψ₂) 0 x = (-I * E) • weylAnsatz E m k ψ₁ ψ₂ x ∧
    coordDerivSpinor (weylAnsatz E m k ψ₁ ψ₂) 1 x =
      Complex.exp (-I * ((E : ℂ) * x 0 + m * x 2 + k * x 3)) • ![deriv ψ₁ (x 1), deriv ψ₂ (x 1)] ∧
    coordDerivSpinor (weylAnsatz E m k ψ₁ ψ₂) 2 x = (-I * m) • weylAnsatz E m k ψ₁ ψ₂ x ∧
    coordDerivSpinor (weylAnsatz E m k ψ₁ ψ₂) 3 x = (-I * k) • weylAnsatz E m k ψ₁ ψ₂ x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; simp only [coordDerivSpinor_def, weylAnsatz_def, Pi.smul_apply, smul_eq_mul,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
    simpa [add_assoc] using deriv_exp_linear E (m * x 2 + k * x 3) (![ψ₁ (x 1), ψ₂ (x 1)] i) (x 0)
  · ext i; simp only [coordDerivSpinor_def, weylAnsatz_def, Pi.smul_apply, smul_eq_mul,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1), deriv_const_mul_field]
    revert i; exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  · ext i; simp only [coordDerivSpinor_def, weylAnsatz_def, Pi.smul_apply, smul_eq_mul,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
    simp_rw [show ∀ s : ℝ, (E : ℂ) * x 0 + m * s + k * x 3 = m * s + (E * x 0 + k * x 3) from
      fun s ↦ by ring]
    exact deriv_exp_linear m (E * x 0 + k * x 3) (![ψ₁ (x 1), ψ₂ (x 1)] i) (x 2)
  · ext i; simp only [coordDerivSpinor_def, weylAnsatz_def, Pi.smul_apply, smul_eq_mul,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
    simp_rw [show ∀ s : ℝ, (E : ℂ) * x 0 + m * x 2 + k * s = k * s + (E * x 0 + m * x 2) from
      fun s ↦ by ring]
    exact deriv_exp_linear k (E * x 0 + m * x 2) (![ψ₁ (x 1), ψ₂ (x 1)] i) (x 3)

/-- Zero-order algebraic 2×2 matrix part of the Weyl operator on the ansatz (`main.tex:153`). -/
def weylMatrixOp (α μ m k E r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let sqA : ℂ := Real.sqrt (blackStringLapse α μ r)
  let s : ℂ := -I / (4 * sqA) * ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2)) + I * sqA / (2 * r)
  !![(E : ℂ) / sqA + k / (α * r), s - I * m / r; s + I * m / r, (E : ℂ) / sqA - k / (α * r)]

theorem weylMatrixOp_def (α μ m k E r : ℝ) : weylMatrixOp α μ m k E r =
    let sqA : ℂ := Real.sqrt (blackStringLapse α μ r)
    let s : ℂ := -I / (4 * sqA) * ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2)) + I * sqA / (2 * r)
    !![(E : ℂ) / sqA + k / (α * r), s - I * m / r; s + I * m / r, (E : ℂ) / sqA - k / (α * r)] := by
  rfl

/-- Full radial Weyl operator acting on `(ψ₁, ψ₂, ψ₁', ψ₂')`. -/
def weylRadialOp (α μ m k E r : ℝ) (ψ₁ ψ₂ dψ₁ dψ₂ : ℂ) : Fin 2 → ℂ :=
  (I * Real.sqrt (blackStringLapse α μ r)) • (weylGamma 1 *ᵥ ![dψ₁, dψ₂]) +
    weylMatrixOp α μ m k E r *ᵥ ![ψ₁, ψ₂]

theorem weylRadialOp_def (α μ m k E r : ℝ) (ψ₁ ψ₂ dψ₁ dψ₂ : ℂ) :
    weylRadialOp α μ m k E r ψ₁ ψ₂ dψ₁ dψ₂ =
      (I * Real.sqrt (blackStringLapse α μ r)) • (weylGamma 1 *ᵥ ![dψ₁, dψ₂]) +
        weylMatrixOp α μ m k E r *ᵥ ![ψ₁, ψ₂] := by rfl

theorem weylRadialOp_zero (α μ m k E r : ℝ) (ψ₁ ψ₂ dψ₁ dψ₂ : ℂ) :
    weylRadialOp α μ m k E r ψ₁ ψ₂ dψ₁ dψ₂ 0 =
      ((E : ℂ) / Real.sqrt (blackStringLapse α μ r) + k / (α * r)) * ψ₁ +
        (I * Real.sqrt (blackStringLapse α μ r) * dψ₂ -
          I / (4 * Real.sqrt (blackStringLapse α μ r)) *
            ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2)) * ψ₂ +
          I * Real.sqrt (blackStringLapse α μ r) / (2 * r) * ψ₂ - I * m / r * ψ₂) := by
  simp only [weylRadialOp_def, weylMatrixOp_def, weylGamma_one_eq, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply]; ring

theorem weylRadialOp_one (α μ m k E r : ℝ) (ψ₁ ψ₂ dψ₁ dψ₂ : ℂ) :
    weylRadialOp α μ m k E r ψ₁ ψ₂ dψ₁ dψ₂ 1 =
      (I * Real.sqrt (blackStringLapse α μ r) * dψ₁ -
        I / (4 * Real.sqrt (blackStringLapse α μ r)) *
          ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2)) * ψ₁ +
        I * Real.sqrt (blackStringLapse α μ r) / (2 * r) * ψ₁ + I * m / r * ψ₁) +
      ((E : ℂ) / Real.sqrt (blackStringLapse α μ r) - k / (α * r)) * ψ₂ := by
  simp only [weylRadialOp_def, weylMatrixOp_def, weylGamma_one_eq, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply]; ring

/-- Exact reduction of `i \bar{γ}^μ (∂_μ + Γ_μ) ψ` (with `fockIvanenkoOrdered`) on `weylAnsatz`. -/
theorem weylAnsatz_equation {α μ : ℝ} (hα : α ≠ 0) (E m k : ℝ) (ψ₁ ψ₂ : ℝ → ℂ)
    {x : Fin 4 → ℝ} (hr : x 1 ≠ 0) (hA : 0 < blackStringLapse α μ (x 1)) :
    I • ∑ ν : Fin 4, curvedWeylGamma α μ (x 1) ν *ᵥ
        (coordDerivSpinor (weylAnsatz E m k ψ₁ ψ₂) ν x +
          fockIvanenkoOrdered α μ (x 1) ν *ᵥ weylAnsatz E m k ψ₁ ψ₂ x) =
      Complex.exp (-I * ((E : ℂ) * x 0 + m * x 2 + k * x 3)) •
        weylRadialOp α μ m k E (x 1) (ψ₁ (x 1)) (ψ₂ (x 1))
          (deriv ψ₁ (x 1)) (deriv ψ₂ (x 1)) := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := coordDerivSpinor_weylAnsatz E m k ψ₁ ψ₂ x
  have hsq_ne : (Real.sqrt (blackStringLapse α μ (x 1)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA).ne'
  rw [Fin.sum_univ_four, curvedWeylGamma_eval, curvedWeylGamma_eval, curvedWeylGamma_eval,
    curvedWeylGamma_eval, hd0, hd1, hd2, hd3, fockIvanenkoOrdered_zero hα hr hA,
    fockIvanenkoOrdered_one, fockIvanenkoOrdered_two hα hr hA,
    fockIvanenkoOrdered_three hα hr hA]
  simp only [bsTetrad_def, diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, weylGamma_zero, one_mul, one_mulVec, zero_mulVec, mulVec_add, smul_mulVec,
    mulVec_smul, weylAnsatz_def, mulVec_mulVec, smul_mul_assoc, weylGamma_two_mul_one_mul_two,
    weylGamma_three_mul_one_mul_three]
  generalize Complex.exp (-I * ((E : ℂ) * x 0 + m * x 2 + k * x 3)) = φ
  have hi2 : I ^ 2 = -1 := I_sq
  have hi3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  funext i; revert i; rw [Fin.forall_fin_two]; constructor
  · simp only [Pi.smul_apply, smul_eq_mul, weylRadialOp_zero, weylGamma_one_eq, weylGamma_two_eq,
      weylGamma_three_eq, Fin.isValue, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.neg_apply, Pi.zero_apply]
    push_cast; field_simp [hα, hr, hsq_ne]; ring_nf; rw [hi2, hi3]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, weylRadialOp_one, weylGamma_one_eq, weylGamma_two_eq,
      weylGamma_three_eq, Fin.isValue, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.neg_apply, Pi.zero_apply]
    push_cast; field_simp [hα, hr, hsq_ne]; ring_nf; rw [hi2, hi3]; ring

/-- Printed off-diagonal operator `Δ₁` in `main.tex:170`. -/
def printedDelta1 (α μ m r : ℝ) (ψ dψ : ℂ) : ℂ :=
  I * Real.sqrt (blackStringLapse α μ r) * dψ - I / (4 * Real.sqrt (blackStringLapse α μ r)) *
    ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2)) * ψ -
    I * Real.sqrt (blackStringLapse α μ r) / (2 * r) * ψ - (m : ℂ) / r * ψ

theorem printedDelta1_def (α μ m r : ℝ) (ψ dψ : ℂ) : printedDelta1 α μ m r ψ dψ =
    I * Real.sqrt (blackStringLapse α μ r) * dψ - I / (4 * Real.sqrt (blackStringLapse α μ r)) *
      ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2)) * ψ -
      I * Real.sqrt (blackStringLapse α μ r) / (2 * r) * ψ - (m : ℂ) / r * ψ := by rfl

/-- Printed off-diagonal operator `Δ₂` in `main.tex:171`. -/
def printedDelta2 (α μ m r : ℝ) (ψ dψ : ℂ) : ℂ :=
  I * Real.sqrt (blackStringLapse α μ r) * dψ - I / (4 * Real.sqrt (blackStringLapse α μ r)) *
    ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2)) * ψ -
    I * Real.sqrt (blackStringLapse α μ r) / (2 * r) * ψ + (m : ℂ) / r * ψ

theorem printedDelta2_def (α μ m r : ℝ) (ψ dψ : ℂ) : printedDelta2 α μ m r ψ dψ =
    I * Real.sqrt (blackStringLapse α μ r) * dψ - I / (4 * Real.sqrt (blackStringLapse α μ r)) *
      ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2)) * ψ -
      I * Real.sqrt (blackStringLapse α μ r) / (2 * r) * ψ + (m : ℂ) / r * ψ := by rfl

/-- Auxiliary function `Λ(r)` from `main.tex:175`. -/
def weylLambda (α μ r : ℝ) : ℂ := I / (4 * Real.sqrt (blackStringLapse α μ r)) *
  ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2) + 2 * blackStringLapse α μ r / r)

theorem weylLambda_def (α μ r : ℝ) : weylLambda α μ r =
    I / (4 * Real.sqrt (blackStringLapse α μ r)) *
      ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2) + 2 * blackStringLapse α μ r / r) := by rfl

/-- Diagonal coefficient `Σ₁(r)` from `main.tex:176`. -/
def weylSigma1 (α μ k E r : ℝ) : ℂ :=
  (E : ℂ) / Real.sqrt (blackStringLapse α μ r) + k / (α * r)

theorem weylSigma1_def (α μ k E r : ℝ) :
    weylSigma1 α μ k E r = (E : ℂ) / Real.sqrt (blackStringLapse α μ r) + k / (α * r) := by rfl

/-- Diagonal coefficient `Σ₂(r)` from `main.tex:177`. -/
def weylSigma2 (α μ k E r : ℝ) : ℂ :=
  (E : ℂ) / Real.sqrt (blackStringLapse α μ r) - k / (α * r)

theorem weylSigma2_def (α μ k E r : ℝ) :
    weylSigma2 α μ k E r = (E : ℂ) / Real.sqrt (blackStringLapse α μ r) - k / (α * r) := by rfl

/-- Exact equivalence between `main.tex:160–171` and `main.tex:181–182` for `A(r) > 0`. -/
theorem printedMatrixSystem_iff_sigma_lambda {α μ m k E r : ℝ}
    (hA : 0 < blackStringLapse α μ r) (ψ₁ ψ₂ dψ₁ dψ₂ : ℂ) :
    (weylSigma1 α μ k E r * ψ₁ + printedDelta1 α μ m r ψ₂ dψ₂ = 0 ∧
        printedDelta2 α μ m r ψ₁ dψ₁ + weylSigma2 α μ k E r * ψ₂ = 0) ↔
      (weylSigma1 α μ k E r * ψ₁ = -I * Real.sqrt (blackStringLapse α μ r) * dψ₂ +
          weylLambda α μ r * ψ₂ + (m : ℂ) / r * ψ₂ ∧
        weylSigma2 α μ k E r * ψ₂ = -I * Real.sqrt (blackStringLapse α μ r) * dψ₁ +
          weylLambda α μ r * ψ₁ - (m : ℂ) / r * ψ₁) := by
  have hsqc : (Real.sqrt (blackStringLapse α μ r) : ℂ) ^ 2 = blackStringLapse α μ r := by
    exact_mod_cast Real.sq_sqrt hA.le
  have hsq_ne : (Real.sqrt (blackStringLapse α μ r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA).ne'
  have hlam : I / (4 * (Real.sqrt (blackStringLapse α μ r) : ℂ)) *
        ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2)) +
      I * Real.sqrt (blackStringLapse α μ r) / (2 * r) = weylLambda α μ r := by
    rw [weylLambda_def]
    by_cases hr : (r : ℂ) = 0
    · simp [hr]
    · field_simp [hsq_ne, hr]; rw [hsqc]; ring
  rw [printedDelta1_def, printedDelta2_def]
  constructor <;> rintro ⟨e1, e2⟩
  · exact ⟨by linear_combination e1 + hlam * ψ₂, by linear_combination e2 + hlam * ψ₁⟩
  · exact ⟨by linear_combination e1 - hlam * ψ₂, by linear_combination e2 - hlam * ψ₁⟩

/-- Exact discrepancy between `weylRadialOp` (from `main.tex:149`) and `main.tex:160–171`. -/
theorem weylRadialOp_vs_printedMatrixSystem (α μ m k E r : ℝ) (ψ₁ ψ₂ dψ₁ dψ₂ : ℂ) :
    weylRadialOp α μ m k E r ψ₁ ψ₂ dψ₁ dψ₂ 0 -
        (weylSigma1 α μ k E r * ψ₁ + printedDelta1 α μ m r ψ₂ dψ₂) =
      (I * Real.sqrt (blackStringLapse α μ r) / r + (1 - I) * m / r) * ψ₂ ∧
    weylRadialOp α μ m k E r ψ₁ ψ₂ dψ₁ dψ₂ 1 -
        (printedDelta2 α μ m r ψ₁ dψ₁ + weylSigma2 α μ k E r * ψ₂) =
      (I * Real.sqrt (blackStringLapse α μ r) / r - (1 - I) * m / r) * ψ₁ := by
  simp only [weylRadialOp_zero, weylRadialOp_one, weylSigma1_def, weylSigma2_def,
    printedDelta1_def, printedDelta2_def]; constructor <;> ring

/-- Printed first-order radial system `main.tex:189–190`. -/
def printedFirstOrderSystem (α μ m k E r : ℝ) (ψ₁ ψ₂ dψ₁ dψ₂ : ℂ) : Prop :=
  (E : ℂ) * ψ₁ = -I * blackStringLapse α μ r * dψ₂ +
      ((I / 4) * blackStringS α μ (blackStringLapse α μ) r +
        ((m : ℂ) - k / α) * Real.sqrt (blackStringLapse α μ r) / r) * ψ₂ ∧
    (E : ℂ) * ψ₂ = -I * blackStringLapse α μ r * dψ₁ +
      ((I / 4) * blackStringS α μ (blackStringLapse α μ) r -
        ((m : ℂ) - k / α) * Real.sqrt (blackStringLapse α μ r) / r) * ψ₁

theorem printedFirstOrderSystem_def (α μ m k E r : ℝ) (ψ₁ ψ₂ dψ₁ dψ₂ : ℂ) :
    printedFirstOrderSystem α μ m k E r ψ₁ ψ₂ dψ₁ dψ₂ ↔
      ((E : ℂ) * ψ₁ = -I * blackStringLapse α μ r * dψ₂ +
          ((I / 4) * blackStringS α μ (blackStringLapse α μ) r +
            ((m : ℂ) - k / α) * Real.sqrt (blackStringLapse α μ r) / r) * ψ₂ ∧
        (E : ℂ) * ψ₂ = -I * blackStringLapse α μ r * dψ₁ +
          ((I / 4) * blackStringS α μ (blackStringLapse α μ) r -
            ((m : ℂ) - k / α) * Real.sqrt (blackStringLapse α μ r) / r) * ψ₁) := by rfl

/-- Equivalence of `main.tex:181–182` (times `√A`) with the shifted first-order radial system
having diagonal terms `∓ (k √A / (α r)) ψ₁` and `± (k √A / (α r)) ψ₂`. -/
theorem radial181_mul_sqrt_iff {α μ m k E r : ℝ} (hA : 0 < blackStringLapse α μ r)
    (ψ₁ ψ₂ dψ₁ dψ₂ : ℂ) :
    (weylSigma1 α μ k E r * ψ₁ = -I * Real.sqrt (blackStringLapse α μ r) * dψ₂ +
        weylLambda α μ r * ψ₂ + (m : ℂ) / r * ψ₂ ∧
      weylSigma2 α μ k E r * ψ₂ = -I * Real.sqrt (blackStringLapse α μ r) * dψ₁ +
        weylLambda α μ r * ψ₁ - (m : ℂ) / r * ψ₁) ↔
    ((E : ℂ) * ψ₁ = -I * blackStringLapse α μ r * dψ₂ +
        ((I / 4) * blackStringS α μ (blackStringLapse α μ) r +
          (m : ℂ) * Real.sqrt (blackStringLapse α μ r) / r) * ψ₂ -
        (k : ℂ) * Real.sqrt (blackStringLapse α μ r) / (α * r) * ψ₁ ∧
      (E : ℂ) * ψ₂ = -I * blackStringLapse α μ r * dψ₁ +
        ((I / 4) * blackStringS α μ (blackStringLapse α μ) r -
          (m : ℂ) * Real.sqrt (blackStringLapse α μ r) / r) * ψ₁ +
        (k : ℂ) * Real.sqrt (blackStringLapse α μ r) / (α * r) * ψ₂) := by
  have hsqc : (Real.sqrt (blackStringLapse α μ r) : ℂ) ^ 2 = blackStringLapse α μ r := by
    exact_mod_cast Real.sq_sqrt hA.le
  have hsq_ne : (Real.sqrt (blackStringLapse α μ r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA).ne'
  have hmul_iff (a b : ℂ) : a = b ↔ (Real.sqrt (blackStringLapse α μ r) : ℂ) * a =
      (Real.sqrt (blackStringLapse α μ r) : ℂ) * b :=
    ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ hsq_ne h⟩
  have hlam : (Real.sqrt (blackStringLapse α μ r) : ℂ) * weylLambda α μ r =
      (I / 4) * blackStringS α μ (blackStringLapse α μ) r := by
    rw [weylLambda_def, blackStringS_def]; push_cast; field_simp [hsq_ne]
  have hL1 : (Real.sqrt (blackStringLapse α μ r) : ℂ) * (weylSigma1 α μ k E r * ψ₁) =
      (E : ℂ) * ψ₁ + (k : ℂ) * Real.sqrt (blackStringLapse α μ r) / (α * r) * ψ₁ := by
    rw [weylSigma1_def]; field_simp [hsq_ne]
  have hL2 : (Real.sqrt (blackStringLapse α μ r) : ℂ) * (weylSigma2 α μ k E r * ψ₂) =
      (E : ℂ) * ψ₂ - (k : ℂ) * Real.sqrt (blackStringLapse α μ r) / (α * r) * ψ₂ := by
    rw [weylSigma2_def]; field_simp [hsq_ne]
  have hR1 : (Real.sqrt (blackStringLapse α μ r) : ℂ) * (-I * Real.sqrt (blackStringLapse α μ r) *
        dψ₂ + weylLambda α μ r * ψ₂ + (m : ℂ) / r * ψ₂) = -I * blackStringLapse α μ r * dψ₂ +
      ((I / 4) * blackStringS α μ (blackStringLapse α μ) r +
        (m : ℂ) * Real.sqrt (blackStringLapse α μ r) / r) * ψ₂ := by
    rw [show (Real.sqrt (blackStringLapse α μ r) : ℂ) * (-I * Real.sqrt (blackStringLapse α μ r) *
        dψ₂ + weylLambda α μ r * ψ₂ + (m : ℂ) / r * ψ₂) =
      -I * (Real.sqrt (blackStringLapse α μ r) : ℂ) ^ 2 * dψ₂ +
        ((Real.sqrt (blackStringLapse α μ r) : ℂ) * weylLambda α μ r +
          (m : ℂ) * Real.sqrt (blackStringLapse α μ r) / r) * ψ₂ by ring, hsqc, hlam]
  have hR2 : (Real.sqrt (blackStringLapse α μ r) : ℂ) * (-I * Real.sqrt (blackStringLapse α μ r) *
        dψ₁ + weylLambda α μ r * ψ₁ - (m : ℂ) / r * ψ₁) = -I * blackStringLapse α μ r * dψ₁ +
      ((I / 4) * blackStringS α μ (blackStringLapse α μ) r -
        (m : ℂ) * Real.sqrt (blackStringLapse α μ r) / r) * ψ₁ := by
    rw [show (Real.sqrt (blackStringLapse α μ r) : ℂ) * (-I * Real.sqrt (blackStringLapse α μ r) *
        dψ₁ + weylLambda α μ r * ψ₁ - (m : ℂ) / r * ψ₁) =
      -I * (Real.sqrt (blackStringLapse α μ r) : ℂ) ^ 2 * dψ₁ +
        ((Real.sqrt (blackStringLapse α μ r) : ℂ) * weylLambda α μ r -
          (m : ℂ) * Real.sqrt (blackStringLapse α μ r) / r) * ψ₁ by ring, hsqc, hlam]
  rw [hmul_iff (weylSigma1 α μ k E r * ψ₁), hmul_iff (weylSigma2 α μ k E r * ψ₂),
    hL1, hL2, hR1, hR2]
  constructor <;> rintro ⟨e1, e2⟩ <;> exact ⟨by linear_combination e1, by linear_combination e2⟩

/-- Exact discrepancy `(k √A / (α r)) (ψ₁ - ψ₂)` between printed `main.tex:189–190` and the
exact result of multiplying `main.tex:181–182` by `√A`. -/
theorem radial181_vs_printed189_discrepancy (α μ m k r : ℝ) (ψ₁ ψ₂ dψ₁ dψ₂ : ℂ) :
    (-I * blackStringLapse α μ r * dψ₂ + ((I / 4) * blackStringS α μ (blackStringLapse α μ) r +
        ((m : ℂ) - k / α) * Real.sqrt (blackStringLapse α μ r) / r) * ψ₂) -
      (-I * blackStringLapse α μ r * dψ₂ + ((I / 4) * blackStringS α μ (blackStringLapse α μ) r +
        (m : ℂ) * Real.sqrt (blackStringLapse α μ r) / r) * ψ₂ -
        (k : ℂ) * Real.sqrt (blackStringLapse α μ r) / (α * r) * ψ₁) =
      (k : ℂ) * Real.sqrt (blackStringLapse α μ r) / (α * r) * (ψ₁ - ψ₂) ∧
    (-I * blackStringLapse α μ r * dψ₁ + ((I / 4) * blackStringS α μ (blackStringLapse α μ) r -
        ((m : ℂ) - k / α) * Real.sqrt (blackStringLapse α μ r) / r) * ψ₁) -
      (-I * blackStringLapse α μ r * dψ₁ + ((I / 4) * blackStringS α μ (blackStringLapse α μ) r -
        (m : ℂ) * Real.sqrt (blackStringLapse α μ r) / r) * ψ₁ +
        (k : ℂ) * Real.sqrt (blackStringLapse α μ r) / (α * r) * ψ₂) =
      (k : ℂ) * Real.sqrt (blackStringLapse α μ r) / (α * r) * (ψ₁ - ψ₂) := by
  constructor <;> ring

/-- Exact first-order radial differential system obtained from `weylRadialOp = 0` times `√A(r)`. -/
theorem weylRadialOp_mul_sqrt_iff {α μ m k E r : ℝ} (hA : 0 < blackStringLapse α μ r)
    (ψ₁ ψ₂ dψ₁ dψ₂ : ℂ) :
    weylRadialOp α μ m k E r ψ₁ ψ₂ dψ₁ dψ₂ = 0 ↔
      ((E : ℂ) * ψ₁ = -I * blackStringLapse α μ r * dψ₂ +
          ((I / 4) * ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2) -
              2 * blackStringLapse α μ r / r) +
            I * m * Real.sqrt (blackStringLapse α μ r) / r) * ψ₂ -
          (k : ℂ) * Real.sqrt (blackStringLapse α μ r) / (α * r) * ψ₁ ∧
        (E : ℂ) * ψ₂ = -I * blackStringLapse α μ r * dψ₁ +
          ((I / 4) * ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2) -
              2 * blackStringLapse α μ r / r) -
            I * m * Real.sqrt (blackStringLapse α μ r) / r) * ψ₁ +
          (k : ℂ) * Real.sqrt (blackStringLapse α μ r) / (α * r) * ψ₂) := by
  have hsqc : (Real.sqrt (blackStringLapse α μ r) : ℂ) ^ 2 = blackStringLapse α μ r := by
    exact_mod_cast Real.sq_sqrt hA.le
  have hsq_ne : (Real.sqrt (blackStringLapse α μ r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA).ne'
  have hmul (z : ℂ) : z = 0 ↔ (Real.sqrt (blackStringLapse α μ r) : ℂ) * z = 0 :=
    ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hsq_ne⟩
  have heq_iff (x y : ℂ) (h : x = y) : x = 0 ↔ y = 0 := h ▸ Iff.rfl
  have h0 : weylRadialOp α μ m k E r ψ₁ ψ₂ dψ₁ dψ₂ 0 = 0 ↔
      (E : ℂ) * ψ₁ = -I * blackStringLapse α μ r * dψ₂ +
        ((I / 4) * ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2) -
            2 * blackStringLapse α μ r / r) +
          I * m * Real.sqrt (blackStringLapse α μ r) / r) * ψ₂ -
        (k : ℂ) * Real.sqrt (blackStringLapse α μ r) / (α * r) * ψ₁ := by
    rw [weylRadialOp_zero, hmul]; nth_rw 2 [← sub_eq_zero]; refine heq_iff _ _ ?_
    by_cases hr : (r : ℂ) = 0
    · simp [hr]; field_simp [hsq_ne]; rw [hsqc]; ring
    · field_simp [hsq_ne, hr]; rw [hsqc]; ring
  have h1 : weylRadialOp α μ m k E r ψ₁ ψ₂ dψ₁ dψ₂ 1 = 0 ↔
      (E : ℂ) * ψ₂ = -I * blackStringLapse α μ r * dψ₁ +
        ((I / 4) * ((α : ℂ) ^ 2 * r + 2 * μ / (α * (r : ℂ) ^ 2) -
            2 * blackStringLapse α μ r / r) -
          I * m * Real.sqrt (blackStringLapse α μ r) / r) * ψ₁ +
        (k : ℂ) * Real.sqrt (blackStringLapse α μ r) / (α * r) * ψ₂ := by
    rw [weylRadialOp_one, hmul]; nth_rw 2 [← sub_eq_zero]; refine heq_iff _ _ ?_
    by_cases hr : (r : ℂ) = 0
    · simp [hr]; field_simp [hsq_ne]; rw [hsqc]; ring
    · field_simp [hsq_ne, hr]; rw [hsqc]; ring
  simp only [funext_iff, Fin.forall_fin_two, Pi.zero_apply, h0, h1]

/-- Bridge between `(Real.sqrt (A r) : ℂ)` and `(A r : ℂ) ^ (1 / 2 : ℂ)` for `0 ≤ A r`. -/
theorem complex_sqrt_blackStringLapse_eq_cpow {α μ r : ℝ} (hA : 0 ≤ blackStringLapse α μ r) :
    (Real.sqrt (blackStringLapse α μ r) : ℂ) = (blackStringLapse α μ r : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hA]; norm_num

end

end Papers.arxiv_2403_17604
