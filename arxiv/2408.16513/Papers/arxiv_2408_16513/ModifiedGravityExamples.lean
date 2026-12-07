module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blixt, Alejandro Jiménez Cano, Aneta
   Wojnar, "Foliation-generating observers under Lorentz transformations", arXiv:2408.16513
   (v2), https://arxiv.org/abs/2408.16513, DOI: https://doi.org/10.3390/sym16101384. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2408_16513.LorentzTransform

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Nashed Spherical Cotetrad Family and Vorticity-Free Observers (Section 4.4.2)

This module formalizes Example 2 (Section 4.4.2) of Blixt, Jiménez Cano, and Wojnar,
*Foliation-generating observers under Lorentz transformations* (`arXiv:2408.16513v2`), covering the
spherical coordinate chart `nashedChartDomain`, Nashed's reference and transformed cotetrad
families `E^A_μ` and `\tilde{E}^A_μ`, the involutory local Lorentz boost `Λ^A_B`, proof that every
observer `\tilde{u}` in this family is vorticity-free and generates an orthogonal spatial foliation,
and concrete instantiation on Nashed's special $f(T)$ gravity radial profiles on `{r > 3M}` under
standard Lean axioms. (Subsections 4.4.1 and 4.4.3 are formalized in `FerraroExamples` and
`KrssakExamples`, respectively.)

## Main declarations

* `nashedChartDomain`, `mem_nashedChartDomain`, `nashedChartDomain_nonempty`: open spherical chart
  domain `{x ∈ ℝ⁴ | x₁ ∈ I_r ∧ x₂ ∈ (0, π)}`.
* `nashedCotetradMatrix`, `nashedL`, `nashedH1`, `nashedTildeCotetradMatrix`, `nashedLorentzMatrix`,
  `isLorentzMatrix_nashedLorentzMatrix`, `nashedLorentzMatrix_inv`,
  `nashedTildeCotetradMatrix_eq_mul`, `nashedCotetradMatrix_det`: cotetrads and Lorentz transition.
* `nashedMetricMatrix`, `nashedMetric`, `isLorentzianMetric_nashedMetric`, `nashedTetrad`,
  `nashedTransformedTetrad`, `nashedTransformedTetrad_eq_lorentzTransform`: induced Lorentzian
  metric and orthonormal tetrads.
* `nashedTransformedObserver_coords`, `nashedTransformedObserver_vorticity_eq_zero`,
  `nashedTransformedObserver_isDistFoliation`,
  `nashedTransformedObserver_isInvolutiveDistribution`: explicit observer coordinates, vanishing
  vorticity, and spatial foliation for arbitrary smooth radial profile functions.
* `nashedSpecialA`, `nashedSpecialA1`, `nashedSpecialA2`, `nashedSpecialA3`,
  `nashedSpecial_det_factor_ne_zero`, `nashedSpecial_isDistFoliation`: concrete non-vacuous
  instantiation on Nashed's special $f(T)$ solution.

## Source correspondence

* `mainv2.tex` (`arXiv:2408.16513v2`), Section 4.4.2 (Example 2,
  lines 615–668, Eqs. `\eqref{basic}` (619), `\eqref{nobasic}` (629), `\eqref{Sch_ba}` (641),
  (649), (653), (665), line 667): `nashedCotetradMatrix`, `nashedTildeCotetradMatrix`,
  `nashedLorentzMatrix`, `nashedTildeCotetradMatrix_eq_mul`, `nashedTransformedObserver_coords`,
  `nashedTransformedObserver_vorticity_eq_zero`, `nashedTransformedObserver_isDistFoliation`,
  `nashedSpecial_isDistFoliation`.

-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Module Set TauCeti
  TauCeti.Manifold Topology VectorField
open scoped Bundle ContDiff Manifold Matrix

namespace Papers.arxiv_2408_16513

/-! ### Internal Smoothness and Coordinate Helpers -/

private theorem contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff

private theorem contDiffOn_sqrt_of_pos {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {s : Set α} {f : α → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hpos : ∀ x ∈ s, 0 < f x) :
    ContDiffOn ℝ ∞ (fun x ↦ Real.sqrt (f x)) s := fun x hx ↦
  ((Real.contDiffAt_sqrt (hpos x hx).ne').contDiffWithinAt).comp x (hf x hx) (mapsTo_univ _ _)

private theorem contDiffOn_det {n : ℕ} {s : Set (Fin n → ℝ)}
    {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) s) :
    ContDiffOn ℝ ∞ (fun x ↦ (M x).det) s := by
  have hfn : (fun x ↦ (M x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M x (σ i) i := funext fun x ↦ by
    rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hM (σ i) i)

private theorem contDiffOn_inv_matrix {n : ℕ} {s : Set (Fin n → ℝ)}
    {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) s)
    (hdet : ∀ x ∈ s, (M x).det ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ (M x)⁻¹ i j) s := by
  have hadj : ContDiffOn ℝ ∞ (fun x ↦ (M x).adjugate i j) s := by
    rw [show (fun x ↦ (M x).adjugate i j) =
        fun x ↦ (Matrix.updateRow (M x) j (Pi.single i 1)).det from
      funext fun x ↦ Matrix.adjugate_apply (M x) i j]
    refine contDiffOn_det fun a b ↦ ?_
    by_cases ha : a = j
    · subst ha; simp only [Matrix.updateRow_self]; exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]; exact hM a b
  have hinv_eq : ∀ x ∈ s, (M x)⁻¹ i j = (M x).det⁻¹ * (M x).adjugate i j := fun x _ ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (((contDiffOn_det hM).inv hdet).mul hadj).congr fun x hx ↦ hinv_eq x hx

private theorem contDiffOn_matrix_mul {n : ℕ} {s : Set (Fin n → ℝ)}
    {A B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ B x i j) s) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x * B x) i j) s := by
  have hfn : (fun x ↦ (A x * B x) i j) = fun x ↦ ∑ k : Fin n, A x i k * B x k j :=
    funext fun _ ↦ Matrix.mul_apply
  rw [hfn]; exact ContDiffOn.sum fun k _ ↦ (hA i k).mul (hB k j)

private theorem minkowskiDiag_three (A : Fin 4) :
    minkowskiDiag 3 A = if A = 0 then -1 else 1 := by
  fin_cases A
  · exact minkowskiDiag_zero 3
  · exact minkowskiDiag_succ 3 0
  · exact minkowskiDiag_succ 3 1
  · exact minkowskiDiag_succ 3 2

private theorem minkowskiMatrix4_apply (i j : Fin 4) :
    minkowskiMatrix4 i j = if i = j then if i = 0 then -1 else 1 else 0 := by
  rw [← minkowskiEta_three_eq, minkowskiEta_apply, minkowskiDiag_three]

/-! ### Nashed Spherical Cotetrads and Vorticity-Free Observers -/

section Nashed

/-- Open spherical coordinate chart domain `{x : Fin 4 → ℝ | x 1 ∈ I_r ∧ x 2 ∈ (0, π)}` for
coordinates `(t, r, θ, φ) = (x 0, x 1, x 2, x 3)`. -/
def nashedChartDomain (I_r : Set ℝ) (hI : IsOpen I_r) : TopologicalSpace.Opens (Fin 4 → ℝ) :=
  ⟨{x : Fin 4 → ℝ | x 1 ∈ I_r ∧ x 2 ∈ Set.Ioo 0 Real.pi},
    (hI.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2))⟩

@[simp]
theorem mem_nashedChartDomain {I_r : Set ℝ} {hI : IsOpen I_r} {x : Fin 4 → ℝ} :
    x ∈ nashedChartDomain I_r hI ↔ x 1 ∈ I_r ∧ x 2 ∈ Set.Ioo 0 Real.pi := Iff.rfl

/-- Whenever `I_r` is nonempty, `nashedChartDomain I_r hI` is nonempty. -/
theorem nashedChartDomain_nonempty {I_r : Set ℝ} (hI : IsOpen I_r) (hne : I_r.Nonempty) :
    (nashedChartDomain I_r hI : Set (Fin 4 → ℝ)).Nonempty := by
  obtain ⟨r₀, hr₀⟩ := hne
  exact ⟨![0, r₀, Real.pi / 2, 0], hr₀,
    by simp only [Matrix.cons_val, Set.mem_Ioo]; constructor <;> linarith [Real.pi_pos]⟩

/-- The reference spherical cotetrad matrix `E^A_μ` with radial profile functions `A, A₁, A₂, A₃`
in coordinates `(t, r, θ, φ) = (x 0, x 1, x 2, x 3)`. -/
@[expose] def nashedCotetradMatrix (A A₁ A₂ A₃ : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1; let θ := x 2; let φ := x 3
  Matrix.of
    ![![A r, A₁ r, 0, 0],
      ![A₂ r * Real.sin θ * Real.cos φ, A₃ r * Real.sin θ * Real.cos φ,
        r * Real.cos θ * Real.cos φ, -r * Real.sin θ * Real.sin φ],
      ![A₂ r * Real.sin θ * Real.sin φ, A₃ r * Real.sin θ * Real.sin φ,
        r * Real.cos θ * Real.sin φ, r * Real.sin θ * Real.cos φ],
      ![A₂ r * Real.cos θ, A₃ r * Real.cos θ, -r * Real.sin θ, 0]]

/-- The radial Lorentz boost factor `L(r) = √(H(r)² + 1)` in Nashed's transformed cotetrad. -/
@[expose] def nashedL (H : ℝ → ℝ) (r : ℝ) : ℝ := Real.sqrt (H r ^ 2 + 1)

/-- Auxiliary radial function `H₁(r) = L(r) - 1`. -/
@[expose] def nashedH1 (H : ℝ → ℝ) (r : ℝ) : ℝ := nashedL H r - 1

theorem nashedL_sq (H : ℝ → ℝ) (r : ℝ) : nashedL H r ^ 2 = H r ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

theorem nashedL_pos (H : ℝ → ℝ) (r : ℝ) : 0 < nashedL H r :=
  Real.sqrt_pos.mpr (by positivity)

/-- The transformed spherical cotetrad matrix `\tilde{E}^A_μ` parameterized by `A, A₁, A₂, A₃`
and an arbitrary radial function `H`. -/
@[expose] def nashedTildeCotetradMatrix (A A₁ A₂ A₃ H : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1; let θ := x 2; let φ := x 3; let L := nashedL H r
  Matrix.of
    ![![L * A r + H r * A₂ r, L * A₁ r + H r * A₃ r, 0, 0],
      ![-(L * A₂ r + H r * A r) * Real.sin θ * Real.cos φ,
        -(L * A₃ r + H r * A₁ r) * Real.sin θ * Real.cos φ,
        -r * Real.cos θ * Real.cos φ, r * Real.sin θ * Real.sin φ],
      ![-(L * A₂ r + H r * A r) * Real.sin θ * Real.sin φ,
        -(L * A₃ r + H r * A₁ r) * Real.sin θ * Real.sin φ,
        -r * Real.cos θ * Real.sin φ, -r * Real.sin θ * Real.cos φ],
      ![-(L * A₂ r + H r * A r) * Real.cos θ, -(L * A₃ r + H r * A₁ r) * Real.cos θ,
        r * Real.sin θ, 0]]

/-- The local Lorentz transformation matrix `Λ^A_B` connecting `nashedCotetradMatrix` to
`nashedTildeCotetradMatrix` via `\tilde{E} = Λ * E`. -/
@[expose] def nashedLorentzMatrix (H : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![nashedL H (x 1), H (x 1) * Real.sin (x 2) * Real.cos (x 3),
        H (x 1) * Real.sin (x 2) * Real.sin (x 3), H (x 1) * Real.cos (x 2)],
      ![-H (x 1) * Real.sin (x 2) * Real.cos (x 3),
        -(1 + nashedH1 H (x 1) * Real.sin (x 2) ^ 2 * Real.cos (x 3) ^ 2),
        -(nashedH1 H (x 1) * Real.sin (x 2) ^ 2 * Real.sin (x 3) * Real.cos (x 3)),
        -(nashedH1 H (x 1) * Real.sin (x 2) * Real.cos (x 2) * Real.cos (x 3))],
      ![-H (x 1) * Real.sin (x 2) * Real.sin (x 3),
        -(nashedH1 H (x 1) * Real.sin (x 2) ^ 2 * Real.sin (x 3) * Real.cos (x 3)),
        -(1 + nashedH1 H (x 1) * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2),
        -(nashedH1 H (x 1) * Real.sin (x 2) * Real.cos (x 2) * Real.sin (x 3))],
      ![-H (x 1) * Real.cos (x 2),
        -(nashedH1 H (x 1) * Real.sin (x 2) * Real.cos (x 2) * Real.cos (x 3)),
        -(nashedH1 H (x 1) * Real.sin (x 2) * Real.cos (x 2) * Real.sin (x 3)),
        -(1 + nashedH1 H (x 1) * Real.cos (x 2) ^ 2)]]

private theorem nashedLorentzMatrix_eq_boost_mul (H : ℝ → ℝ) (x : Fin 4 → ℝ) :
    let L := nashedL H (x 1); let h := H (x 1); let h1 := nashedH1 H (x 1)
    let n1 := Real.sin (x 2) * Real.cos (x 3); let n2 := Real.sin (x 2) * Real.sin (x 3)
    let n3 := Real.cos (x 2)
    nashedLorentzMatrix H x = Matrix.of
      ![![L, h * n1, h * n2, h * n3],
        ![-h * n1, -(1 + h1 * n1 * n1), -(h1 * n1 * n2), -(h1 * n1 * n3)],
        ![-h * n2, -(h1 * n2 * n1), -(1 + h1 * n2 * n2), -(h1 * n2 * n3)],
        ![-h * n3, -(h1 * n3 * n1), -(h1 * n3 * n2), -(1 + h1 * n3 * n3)]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nashedLorentzMatrix] <;> ring

private theorem sph_unit_vec_sq (θ φ : ℝ) :
    (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2 = 1 := by
  calc (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2
      = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq φ, mul_one, Real.sin_sq_add_cos_sq θ]

private theorem isLorentzMatrix_of_unit_vec {L h h1 n1 n2 n3 : ℝ}
    (hh1 : h1 = L - 1) (hL : L ^ 2 - h ^ 2 = 1) (hn : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) :
    IsLorentzMatrix (Matrix.of
      ![![L, h * n1, h * n2, h * n3],
        ![-h * n1, -(1 + h1 * n1 * n1), -(h1 * n1 * n2), -(h1 * n1 * n3)],
        ![-h * n2, -(h1 * n2 * n1), -(1 + h1 * n2 * n2), -(h1 * n2 * n3)],
        ![-h * n3, -(h1 * n3 * n1), -(h1 * n3 * n2), -(1 + h1 * n3 * n3)]]) := by
  subst hh1
  have h1 : L ^ 2 - h ^ 2 - 1 = 0 := by linarith
  have h2 : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 - 1 = 0 := by linarith
  rw [isLorentzMatrix_three_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, minkowskiMatrix4_apply]
  · linear_combination -h1 + h ^ 2 * h2
  · linear_combination (L - 1) * h * n1 * h2
  · linear_combination (L - 1) * h * n2 * h2
  · linear_combination (L - 1) * h * n3 * h2
  · linear_combination (L - 1) * h * n1 * h2
  · linear_combination n1 ^ 2 * h1 + (L - 1) ^ 2 * n1 ^ 2 * h2
  · linear_combination n1 * n2 * h1 + (L - 1) ^ 2 * n1 * n2 * h2
  · linear_combination n1 * n3 * h1 + (L - 1) ^ 2 * n1 * n3 * h2
  · linear_combination (L - 1) * h * n2 * h2
  · linear_combination n2 * n1 * h1 + (L - 1) ^ 2 * n2 * n1 * h2
  · linear_combination n2 ^ 2 * h1 + (L - 1) ^ 2 * n2 ^ 2 * h2
  · linear_combination n2 * n3 * h1 + (L - 1) ^ 2 * n2 * n3 * h2
  · linear_combination (L - 1) * h * n3 * h2
  · linear_combination n3 * n1 * h1 + (L - 1) ^ 2 * n3 * n1 * h2
  · linear_combination n3 * n2 * h1 + (L - 1) ^ 2 * n3 * n2 * h2
  · linear_combination n3 ^ 2 * h1 + (L - 1) ^ 2 * n3 ^ 2 * h2

/-- The matrix `nashedLorentzMatrix H x` is a Lorentz matrix at every point `x : Fin 4 → ℝ`. -/
theorem isLorentzMatrix_nashedLorentzMatrix (H : ℝ → ℝ) (x : Fin 4 → ℝ) :
    IsLorentzMatrix (nashedLorentzMatrix H x) := by
  rw [nashedLorentzMatrix_eq_boost_mul]
  exact isLorentzMatrix_of_unit_vec rfl (by linarith [nashedL_sq H (x 1)])
    (sph_unit_vec_sq (x 2) (x 3))

/-- Involutory property `(nashedLorentzMatrix H x)⁻¹ = nashedLorentzMatrix H x`. -/
theorem nashedLorentzMatrix_inv (H : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (nashedLorentzMatrix H x)⁻¹ = nashedLorentzMatrix H x := by
  rw [(isLorentzMatrix_nashedLorentzMatrix H x).inv_eq, minkowskiEta_three_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [nashedLorentzMatrix_eq_boost_mul, Matrix.mul_apply, minkowskiMatrix4_apply] <;> ring

/-- Matrix identity `\tilde{E}(x) = Λ(x) * E(x)` connecting Nashed's cotetrads. -/
theorem nashedTildeCotetradMatrix_eq_mul (A A₁ A₂ A₃ H : ℝ → ℝ) (x : Fin 4 → ℝ) :
    nashedTildeCotetradMatrix A A₁ A₂ A₃ H x =
      nashedLorentzMatrix H x * nashedCotetradMatrix A A₁ A₂ A₃ x := by
  have hcφ2 := Real.cos_sq' (x 3); have hcθ2 := Real.cos_sq' (x 2)
  have hcφ3 : Real.cos (x 3) ^ 3 = Real.cos (x 3) * (1 - Real.sin (x 3) ^ 2) := by
    linear_combination Real.cos (x 3) * hcφ2
  have hcθ3 : Real.cos (x 2) ^ 3 = Real.cos (x 2) * (1 - Real.sin (x 2) ^ 2) := by
    linear_combination Real.cos (x 2) * hcθ2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [nashedTildeCotetradMatrix, nashedLorentzMatrix_eq_boost_mul, nashedCotetradMatrix,
      nashedH1, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [hcφ2, hcθ2, hcφ3, hcθ3] <;> ring

private def nashedSphRotMatrix (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0],
    ![0, Real.sin (x 2) * Real.cos (x 3), Real.cos (x 2) * Real.cos (x 3), -Real.sin (x 3)],
    ![0, Real.sin (x 2) * Real.sin (x 3), Real.cos (x 2) * Real.sin (x 3), Real.cos (x 3)],
    ![0, Real.cos (x 2), -Real.sin (x 2), 0]]

private def nashedRadBlockMatrix (A A₁ A₂ A₃ : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![A (x 1), A₁ (x 1), 0, 0], ![A₂ (x 1), A₃ (x 1), 0, 0],
    ![0, 0, x 1, 0], ![0, 0, 0, x 1 * Real.sin (x 2)]]

/-- Exact determinant formula `det E(x) = -r² sin θ (A₁(r) A₂(r) - A₃(r) A(r))`. -/
theorem nashedCotetradMatrix_det (A A₁ A₂ A₃ : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (nashedCotetradMatrix A A₁ A₂ A₃ x).det =
      -x 1 ^ 2 * Real.sin (x 2) * (A₁ (x 1) * A₂ (x 1) - A₃ (x 1) * A (x 1)) := by
  have hmul : nashedCotetradMatrix A A₁ A₂ A₃ x =
      nashedSphRotMatrix x * nashedRadBlockMatrix A A₁ A₂ A₃ x := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [nashedCotetradMatrix, nashedSphRotMatrix, nashedRadBlockMatrix, Matrix.mul_apply,
        Fin.sum_univ_four] <;> ring
  have hsph : (nashedSphRotMatrix x).det = 1 := by
    have hφ : Real.cos (x 3) ^ 2 + Real.sin (x 3) ^ 2 - 1 = 0 := by
      linarith [Real.cos_sq_add_sin_sq (x 3)]
    have hθ : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 - 1 = 0 := by
      linarith [Real.sin_sq_add_cos_sq (x 2)]
    rw [nashedSphRotMatrix, Matrix.det_fin_four]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2) * hφ + hθ
  rw [hmul, Matrix.det_mul, hsph, one_mul, nashedRadBlockMatrix, Matrix.det_fin_four]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Nonvanishing of `det E(x)` on `nashedChartDomain I_r hI` when `r > 0` and
`A₁(r) A₂(r) - A₃(r) A(r) ≠ 0` on `I_r`. -/
theorem nashedCotetradMatrix_det_ne_zero {I_r : Set ℝ} {hI : IsOpen I_r}
    (hr_pos : ∀ r ∈ I_r, 0 < r) {A A₁ A₂ A₃ : ℝ → ℝ}
    (hΔ : ∀ r ∈ I_r, A₁ r * A₂ r - A₃ r * A r ≠ 0)
    {x : Fin 4 → ℝ} (hx : x ∈ nashedChartDomain I_r hI) :
    (nashedCotetradMatrix A A₁ A₂ A₃ x).det ≠ 0 := by
  rw [nashedCotetradMatrix_det]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (hr_pos (x 1) hx.1).ne'))
    (Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2).ne') (hΔ (x 1) hx.1)

/-- Nonvanishing of `det \tilde{E}(x)` on `nashedChartDomain I_r hI`. -/
theorem nashedTildeCotetradMatrix_det_ne_zero {I_r : Set ℝ} {hI : IsOpen I_r}
    (hr_pos : ∀ r ∈ I_r, 0 < r) {A A₁ A₂ A₃ : ℝ → ℝ} (H : ℝ → ℝ)
    (hΔ : ∀ r ∈ I_r, A₁ r * A₂ r - A₃ r * A r ≠ 0)
    {x : Fin 4 → ℝ} (hx : x ∈ nashedChartDomain I_r hI) :
    (nashedTildeCotetradMatrix A A₁ A₂ A₃ H x).det ≠ 0 := by
  rw [nashedTildeCotetradMatrix_eq_mul, Matrix.det_mul]
  exact mul_ne_zero (isUnit_iff_ne_zero.mp (isLorentzMatrix_nashedLorentzMatrix H x).isUnit_det)
    (nashedCotetradMatrix_det_ne_zero hr_pos hΔ hx)

/-- Spacetime metric component matrix `G(x) = E(x)ᵀ * η * E(x)` induced by Nashed's cotetrad. -/
def nashedMetricMatrix (A A₁ A₂ A₃ : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (nashedCotetradMatrix A A₁ A₂ A₃ x)ᵀ * minkowskiEta 3 * nashedCotetradMatrix A A₁ A₂ A₃ x

/-- The transformed cotetrad `\tilde{E}(x)` induces the same metric matrix `G(x)`. -/
theorem nashedTildeCotetradMatrix_metric_eq (A A₁ A₂ A₃ H : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (nashedTildeCotetradMatrix A A₁ A₂ A₃ H x)ᵀ * minkowskiEta 3 *
        nashedTildeCotetradMatrix A A₁ A₂ A₃ H x = nashedMetricMatrix A A₁ A₂ A₃ x := by
  rw [nashedTildeCotetradMatrix_eq_mul, Matrix.transpose_mul]
  have hLor := (isLorentzMatrix_def (nashedLorentzMatrix H x)).mp
    (isLorentzMatrix_nashedLorentzMatrix H x)
  calc (nashedCotetradMatrix A A₁ A₂ A₃ x)ᵀ * (nashedLorentzMatrix H x)ᵀ * minkowskiEta 3 *
        (nashedLorentzMatrix H x * nashedCotetradMatrix A A₁ A₂ A₃ x)
      = (nashedCotetradMatrix A A₁ A₂ A₃ x)ᵀ *
          ((nashedLorentzMatrix H x)ᵀ * minkowskiEta 3 * nashedLorentzMatrix H x) *
          nashedCotetradMatrix A A₁ A₂ A₃ x := by simp only [Matrix.mul_assoc]
    _ = nashedMetricMatrix A A₁ A₂ A₃ x := by rw [hLor]; rfl

/-- Symmetry of `nashedMetricMatrix`. -/
theorem nashedMetricMatrix_isSymm (A A₁ A₂ A₃ : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (nashedMetricMatrix A A₁ A₂ A₃ x).IsSymm := by
  rw [Matrix.IsSymm, nashedMetricMatrix, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, minkowskiEta_transpose, Matrix.mul_assoc]

/-- Nonvanishing determinant of `nashedMetricMatrix` on `nashedChartDomain I_r hI`. -/
theorem nashedMetricMatrix_det_ne_zero {I_r : Set ℝ} {hI : IsOpen I_r}
    (hr_pos : ∀ r ∈ I_r, 0 < r) {A A₁ A₂ A₃ : ℝ → ℝ}
    (hΔ : ∀ r ∈ I_r, A₁ r * A₂ r - A₃ r * A r ≠ 0)
    {x : Fin 4 → ℝ} (hx : x ∈ nashedChartDomain I_r hI) :
    (nashedMetricMatrix A A₁ A₂ A₃ x).det ≠ 0 := by
  rw [det_eq_neg_sq_det_cotetrad (rfl : nashedMetricMatrix A A₁ A₂ A₃ x = _)]
  exact neg_ne_zero.mpr (pow_ne_zero 2 (nashedCotetradMatrix_det_ne_zero hr_pos hΔ hx))

private theorem contDiffOn_radial {I_r : Set ℝ} {hI : IsOpen I_r} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I_r) :
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 1)) (nashedChartDomain I_r hI) :=
  hf.comp (contDiff_coord 1).contDiffOn fun _ hx ↦ hx.1

private theorem contDiffOn_sphTrig {I_r : Set ℝ} {hI : IsOpen I_r} :
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sin (x 2)) (nashedChartDomain I_r hI) ∧
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.cos (x 2)) (nashedChartDomain I_r hI) ∧
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sin (x 3)) (nashedChartDomain I_r hI) ∧
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.cos (x 3)) (nashedChartDomain I_r hI) :=
  ⟨(Real.contDiff_sin.comp (contDiff_coord 2)).contDiffOn,
   (Real.contDiff_cos.comp (contDiff_coord 2)).contDiffOn,
   (Real.contDiff_sin.comp (contDiff_coord 3)).contDiffOn,
   (Real.contDiff_cos.comp (contDiff_coord 3)).contDiffOn⟩

private theorem contDiffOn_nashedL {I_r : Set ℝ} {H : ℝ → ℝ} (hH : ContDiffOn ℝ ∞ H I_r) :
    ContDiffOn ℝ ∞ (nashedL H) I_r :=
  contDiffOn_sqrt_of_pos ((hH.pow 2).add contDiffOn_const) fun _ _ ↦ by positivity

private theorem contDiffOn_nashedCotetradMatrix {I_r : Set ℝ} {hI : IsOpen I_r}
    {A A₁ A₂ A₃ : ℝ → ℝ} (hA : ContDiffOn ℝ ∞ A I_r) (hA₁ : ContDiffOn ℝ ∞ A₁ I_r)
    (hA₂ : ContDiffOn ℝ ∞ A₂ I_r) (hA₃ : ContDiffOn ℝ ∞ A₃ I_r) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ nashedCotetradMatrix A A₁ A₂ A₃ x i j)
      (nashedChartDomain I_r hI) := by
  have hr := (contDiff_coord 1).contDiffOn (s := (nashedChartDomain I_r hI : Set (Fin 4 → ℝ)))
  obtain ⟨hsθ, hcθ, hsφ, hcφ⟩ := contDiffOn_sphTrig (hI := hI)
  have cA := contDiffOn_radial (hI := hI) hA; have cA₁ := contDiffOn_radial (hI := hI) hA₁
  have cA₂ := contDiffOn_radial (hI := hI) hA₂; have cA₃ := contDiffOn_radial (hI := hI) hA₃
  fin_cases i <;> fin_cases j <;> simp only [nashedCotetradMatrix, Matrix.of_apply] <;>
    first
    | exact cA | exact cA₁ | exact contDiffOn_const
    | exact (cA₂.mul hsθ).mul hcφ | exact (cA₃.mul hsθ).mul hcφ | exact (hr.mul hcθ).mul hcφ
    | exact (hr.neg.mul hsθ).mul hsφ | exact (cA₂.mul hsθ).mul hsφ | exact (cA₃.mul hsθ).mul hsφ
    | exact (hr.mul hcθ).mul hsφ | exact (hr.mul hsθ).mul hcφ | exact cA₂.mul hcθ
    | exact cA₃.mul hcθ | exact hr.neg.mul hsθ

private theorem contDiffOn_nashedLorentzMatrix {I_r : Set ℝ} {hI : IsOpen I_r}
    {H : ℝ → ℝ} (hH : ContDiffOn ℝ ∞ H I_r) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ nashedLorentzMatrix H x i j) (nashedChartDomain I_r hI) := by
  obtain ⟨hsθ, hcθ, hsφ, hcφ⟩ := contDiffOn_sphTrig (hI := hI)
  have ch := contDiffOn_radial (hI := hI) hH
  have cL := contDiffOn_radial (hI := hI) (contDiffOn_nashedL hH)
  have ch1 := cL.sub (contDiffOn_const (c := (1 : ℝ)))
  fin_cases i <;> fin_cases j <;> simp only [nashedLorentzMatrix, Matrix.of_apply] <;>
    first
    | exact cL | exact (ch.mul hsθ).mul hcφ | exact (ch.mul hsθ).mul hsφ
    | exact ch.mul hcθ | exact (ch.neg.mul hsθ).mul hcφ | exact (ch.neg.mul hsθ).mul hsφ
    | exact ch.neg.mul hcθ
    | exact (contDiffOn_const.add ((ch1.mul (hsθ.pow 2)).mul (hcφ.pow 2))).neg
    | exact (contDiffOn_const.add ((ch1.mul (hsθ.pow 2)).mul (hsφ.pow 2))).neg
    | exact (contDiffOn_const.add (ch1.mul (hcθ.pow 2))).neg
    | exact (((ch1.mul (hsθ.pow 2)).mul hsφ).mul hcφ).neg
    | exact (((ch1.mul hsθ).mul hcθ).mul hcφ).neg | exact (((ch1.mul hsθ).mul hcθ).mul hsφ).neg

private theorem contDiffOn_nashedMetricMatrix {I_r : Set ℝ} {hI : IsOpen I_r}
    {A A₁ A₂ A₃ : ℝ → ℝ} (hA : ContDiffOn ℝ ∞ A I_r) (hA₁ : ContDiffOn ℝ ∞ A₁ I_r)
    (hA₂ : ContDiffOn ℝ ∞ A₂ I_r) (hA₃ : ContDiffOn ℝ ∞ A₃ I_r) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ nashedMetricMatrix A A₁ A₂ A₃ x i j)
      (nashedChartDomain I_r hI) := by
  have hE := contDiffOn_nashedCotetradMatrix (hI := hI) hA hA₁ hA₂ hA₃
  have hET : ∀ a b, ContDiffOn ℝ ∞ (fun x ↦ (nashedCotetradMatrix A A₁ A₂ A₃ x)ᵀ a b)
      (nashedChartDomain I_r hI) := fun a b ↦ hE b a
  exact contDiffOn_matrix_mul
    (contDiffOn_matrix_mul (B := fun _ ↦ minkowskiEta 3) hET fun _ _ ↦ contDiffOn_const) hE i j

/-- The smooth nondegenerate spacetime metric `g_{μν} = E^A_μ E^B_ν η_{AB}` induced by Nashed's
cotetrads on `nashedChartDomain I_r hI`. -/
def nashedMetric (I_r : Set ℝ) (hI : IsOpen I_r) (hr_pos : ∀ r ∈ I_r, 0 < r)
    (A A₁ A₂ A₃ : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r) (hA₁ : ContDiffOn ℝ ∞ A₁ I_r)
    (hA₂ : ContDiffOn ℝ ∞ A₂ I_r) (hA₃ : ContDiffOn ℝ ∞ A₃ I_r)
    (hΔ : ∀ r ∈ I_r, A₁ r * A₂ r - A₃ r * A r ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := nashedChartDomain I_r hI) :=
  chartMetricOfMatrix (nashedChartDomain I_r hI) (nashedMetricMatrix A A₁ A₂ A₃)
    (contDiffOn_nashedMetricMatrix hA hA₁ hA₂ hA₃)
    (fun x _ ↦ nashedMetricMatrix_isSymm A A₁ A₂ A₃ x)
    (fun _ hx ↦ nashedMetricMatrix_det_ne_zero hr_pos hΔ hx)

private def tetradOfCotetradMatrix {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {G EMat : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm) (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (hE_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ EMat x i j) U)
    (hE_det : ∀ x ∈ U, (EMat x).det ≠ 0)
    (hGE : ∀ x ∈ U, G x = (EMat x)ᵀ * minkowskiEta 3 * EMat x) :
    OrthonormalTetrad 3 (chartMetricOfMatrix U G hG_smooth hG_symm hG_nd) :=
  OrthonormalTetrad.ofChart (chartMetricOfMatrix U G hG_smooth hG_symm hG_nd)
    (fun C y μ ↦ (EMat y)⁻¹ μ C) (fun C μ ↦ contDiffOn_inv_matrix hE_smooth hE_det μ C)
    (fun x C D ↦ by
      have hmul := Matrix.mul_nonsing_inv (EMat x.1) (isUnit_iff_ne_zero.mpr (hE_det x.1 x.2))
      have hprod : ((EMat x.1)⁻¹)ᵀ * G x.1 * (EMat x.1)⁻¹ = minkowskiEta 3 := by
        calc ((EMat x.1)⁻¹)ᵀ * G x.1 * (EMat x.1)⁻¹
            = (((EMat x.1)⁻¹)ᵀ * (EMat x.1)ᵀ) * minkowskiEta 3 *
                (EMat x.1 * (EMat x.1)⁻¹) := by rw [hGE x.1 x.2]; simp only [Matrix.mul_assoc]
          _ = minkowskiEta 3 := by
            rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      rw [chartMetricOfMatrix_apply, chartTangentEquiv_chartVecSection,
        chartTangentEquiv_chartVecSection, ← hprod]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

private theorem tetradOfCotetradMatrix_cotetrad_basis {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {G EMat : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm) (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (hE_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ EMat x i j) U)
    (hE_det : ∀ x ∈ U, (EMat x).det ≠ 0)
    (hGE : ∀ x ∈ U, G x = (EMat x)ᵀ * minkowskiEta 3 * EMat x)
    (x : U) (C μ : Fin 4) :
    (tetradOfCotetradMatrix hG_smooth hG_symm hG_nd hE_smooth hE_det hGE).cotetrad C x
        (chartCoordBasis U x μ) = EMat x.1 C μ := by
  have hmul := Matrix.mul_nonsing_inv (EMat x.1) (isUnit_iff_ne_zero.mpr (hE_det x.1 x.2))
  have hGE_inv : G x.1 * (EMat x.1)⁻¹ = (EMat x.1)ᵀ * minkowskiEta 3 := by
    rw [hGE x.1 x.2, Matrix.mul_assoc, hmul, Matrix.mul_one]
  rw [OrthonormalTetrad.cotetrad_apply, tetradOfCotetradMatrix, OrthonormalTetrad.ofChart_vec_apply,
    chartMetricOfMatrix_apply, chartTangentEquiv_chartVecSection, chartTangentEquiv_chartCoordBasis]
  have hsum : ∑ i : Fin 4, ∑ j : Fin 4, G x.1 i j * (EMat x.1)⁻¹ i C *
      (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) j = (G x.1 * (EMat x.1)⁻¹) μ C := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.single_apply, (hG_symm x.1 x.2).apply i μ]
  rw [hsum, hGE_inv]
  have hdiag : ((EMat x.1)ᵀ * minkowskiEta 3) μ C = EMat x.1 C μ * minkowskiDiag 3 C := by
    rw [Matrix.mul_apply, Finset.sum_eq_single C]
    · simp [minkowskiEta_apply]
    · intro j _ hj; simp [minkowskiEta_apply, hj]
    · intro hmem; exact (hmem (Finset.mem_univ C)).elim
  rw [hdiag, ← mul_assoc, mul_comm (minkowskiDiag 3 C), mul_assoc, minkowskiDiag_mul_self, mul_one]

/-- The reference orthonormal tetrad `e_A^μ = (E(x)⁻¹)^μ_A` dual to `nashedCotetradMatrix`. -/
def nashedTetrad (I_r : Set ℝ) (hI : IsOpen I_r) (hr_pos : ∀ r ∈ I_r, 0 < r)
    (A A₁ A₂ A₃ : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r) (hA₁ : ContDiffOn ℝ ∞ A₁ I_r)
    (hA₂ : ContDiffOn ℝ ∞ A₂ I_r) (hA₃ : ContDiffOn ℝ ∞ A₃ I_r)
    (hΔ : ∀ r ∈ I_r, A₁ r * A₂ r - A₃ r * A r ≠ 0) :
    OrthonormalTetrad 3 (nashedMetric I_r hI hr_pos A A₁ A₂ A₃ hA hA₁ hA₂ hA₃ hΔ) :=
  tetradOfCotetradMatrix (contDiffOn_nashedMetricMatrix hA hA₁ hA₂ hA₃)
    (fun x _ ↦ nashedMetricMatrix_isSymm A A₁ A₂ A₃ x)
    (fun _ hx ↦ nashedMetricMatrix_det_ne_zero hr_pos hΔ hx)
    (contDiffOn_nashedCotetradMatrix hA hA₁ hA₂ hA₃)
    (fun _ hx ↦ nashedCotetradMatrix_det_ne_zero hr_pos hΔ hx) (fun _ _ ↦ rfl)

/-- Evaluating the dual cotetrad of `nashedTetrad` on `chartCoordBasis` recovers
`nashedCotetradMatrix`. -/
theorem nashedTetrad_cotetrad_basis (I_r : Set ℝ) (hI : IsOpen I_r) (hr_pos : ∀ r ∈ I_r, 0 < r)
    (A A₁ A₂ A₃ : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r) (hA₁ : ContDiffOn ℝ ∞ A₁ I_r)
    (hA₂ : ContDiffOn ℝ ∞ A₂ I_r) (hA₃ : ContDiffOn ℝ ∞ A₃ I_r)
    (hΔ : ∀ r ∈ I_r, A₁ r * A₂ r - A₃ r * A r ≠ 0)
    (x : nashedChartDomain I_r hI) (C μ : Fin 4) :
    (nashedTetrad I_r hI hr_pos A A₁ A₂ A₃ hA hA₁ hA₂ hA₃ hΔ).cotetrad C x
        (chartCoordBasis (nashedChartDomain I_r hI) x μ) =
      nashedCotetradMatrix A A₁ A₂ A₃ x.1 C μ :=
  tetradOfCotetradMatrix_cotetrad_basis _ _ _ _ _ _ x C μ

/-- Nashed's metric `nashedMetric` has Lorentzian signature `(3, 1)` on
`nashedChartDomain I_r hI`. -/
theorem isLorentzianMetric_nashedMetric (I_r : Set ℝ) (hI : IsOpen I_r)
    (hr_pos : ∀ r ∈ I_r, 0 < r) (A A₁ A₂ A₃ : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r)
    (hA₁ : ContDiffOn ℝ ∞ A₁ I_r) (hA₂ : ContDiffOn ℝ ∞ A₂ I_r) (hA₃ : ContDiffOn ℝ ∞ A₃ I_r)
    (hΔ : ∀ r ∈ I_r, A₁ r * A₂ r - A₃ r * A r ≠ 0) :
    IsLorentzianMetric 3 (nashedMetric I_r hI hr_pos A A₁ A₂ A₃ hA hA₁ hA₂ hA₃ hΔ) :=
  (nashedTetrad I_r hI hr_pos A A₁ A₂ A₃ hA hA₁ hA₂ hA₃ hΔ).isLorentzianMetric

private theorem contDiffOn_nashedTildeCotetradMatrix {I_r : Set ℝ} {hI : IsOpen I_r}
    {A A₁ A₂ A₃ H : ℝ → ℝ} (hA : ContDiffOn ℝ ∞ A I_r) (hA₁ : ContDiffOn ℝ ∞ A₁ I_r)
    (hA₂ : ContDiffOn ℝ ∞ A₂ I_r) (hA₃ : ContDiffOn ℝ ∞ A₃ I_r)
    (hH : ContDiffOn ℝ ∞ H I_r) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ nashedTildeCotetradMatrix A A₁ A₂ A₃ H x i j)
      (nashedChartDomain I_r hI) := by
  have hmul : ∀ a b, ContDiffOn ℝ ∞
      (fun x ↦ (nashedLorentzMatrix H x * nashedCotetradMatrix A A₁ A₂ A₃ x) a b)
      (nashedChartDomain I_r hI) :=
    contDiffOn_matrix_mul (contDiffOn_nashedLorentzMatrix hH)
      (contDiffOn_nashedCotetradMatrix hA hA₁ hA₂ hA₃)
  exact (hmul i j).congr fun x _ ↦
    congrFun (congrFun (nashedTildeCotetradMatrix_eq_mul A A₁ A₂ A₃ H x) i) j

/-- The transformed orthonormal tetrad `\tilde{e}_A^μ = (\tilde{E}(x)⁻¹)^μ_A` dual to
`nashedTildeCotetradMatrix` on `nashedMetric`. -/
def nashedTransformedTetrad (I_r : Set ℝ) (hI : IsOpen I_r) (hr_pos : ∀ r ∈ I_r, 0 < r)
    (A A₁ A₂ A₃ H : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r) (hA₁ : ContDiffOn ℝ ∞ A₁ I_r)
    (hA₂ : ContDiffOn ℝ ∞ A₂ I_r) (hA₃ : ContDiffOn ℝ ∞ A₃ I_r)
    (hH : ContDiffOn ℝ ∞ H I_r) (hΔ : ∀ r ∈ I_r, A₁ r * A₂ r - A₃ r * A r ≠ 0) :
    OrthonormalTetrad 3 (nashedMetric I_r hI hr_pos A A₁ A₂ A₃ hA hA₁ hA₂ hA₃ hΔ) :=
  tetradOfCotetradMatrix (contDiffOn_nashedMetricMatrix hA hA₁ hA₂ hA₃)
    (fun x _ ↦ nashedMetricMatrix_isSymm A A₁ A₂ A₃ x)
    (fun _ hx ↦ nashedMetricMatrix_det_ne_zero hr_pos hΔ hx)
    (contDiffOn_nashedTildeCotetradMatrix hA hA₁ hA₂ hA₃ hH)
    (fun _ hx ↦ nashedTildeCotetradMatrix_det_ne_zero hr_pos H hΔ hx)
    (fun x _ ↦ (nashedTildeCotetradMatrix_metric_eq A A₁ A₂ A₃ H x).symm)

/-- Evaluating the dual cotetrad of `nashedTransformedTetrad` on `chartCoordBasis` recovers
`nashedTildeCotetradMatrix`. -/
theorem nashedTransformedTetrad_cotetrad_basis (I_r : Set ℝ) (hI : IsOpen I_r)
    (hr_pos : ∀ r ∈ I_r, 0 < r) (A A₁ A₂ A₃ H : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r)
    (hA₁ : ContDiffOn ℝ ∞ A₁ I_r) (hA₂ : ContDiffOn ℝ ∞ A₂ I_r) (hA₃ : ContDiffOn ℝ ∞ A₃ I_r)
    (hH : ContDiffOn ℝ ∞ H I_r) (hΔ : ∀ r ∈ I_r, A₁ r * A₂ r - A₃ r * A r ≠ 0)
    (x : nashedChartDomain I_r hI) (C μ : Fin 4) :
    (nashedTransformedTetrad I_r hI hr_pos A A₁ A₂ A₃ H hA hA₁ hA₂ hA₃ hH hΔ).cotetrad C x
        (chartCoordBasis (nashedChartDomain I_r hI) x μ) =
      nashedTildeCotetradMatrix A A₁ A₂ A₃ H x.1 C μ :=
  tetradOfCotetradMatrix_cotetrad_basis _ _ _ _ _ _ x C μ

/-- `nashedTransformedTetrad` coincides with applying `OrthonormalTetrad.lorentzTransform` by
`nashedLorentzMatrix H` to `nashedTetrad`. -/
theorem nashedTransformedTetrad_eq_lorentzTransform (I_r : Set ℝ) (hI : IsOpen I_r)
    (hr_pos : ∀ r ∈ I_r, 0 < r) (A A₁ A₂ A₃ H : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r)
    (hA₁ : ContDiffOn ℝ ∞ A₁ I_r) (hA₂ : ContDiffOn ℝ ∞ A₂ I_r) (hA₃ : ContDiffOn ℝ ∞ A₃ I_r)
    (hH : ContDiffOn ℝ ∞ H I_r) (hΔ : ∀ r ∈ I_r, A₁ r * A₂ r - A₃ r * A r ≠ 0)
    {hLor : ∀ C D, ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞
      (fun x : nashedChartDomain I_r hI ↦ nashedLorentzMatrix H x.1 C D)} :
    nashedTransformedTetrad I_r hI hr_pos A A₁ A₂ A₃ H hA hA₁ hA₂ hA₃ hH hΔ =
      (nashedTetrad I_r hI hr_pos A A₁ A₂ A₃ hA hA₁ hA₂ hA₃ hΔ).lorentzTransform
        (fun x ↦ nashedLorentzMatrix H x.1) hLor
        (fun x ↦ isLorentzMatrix_nashedLorentzMatrix H x.1) := by
  ext C x : 3
  apply (chartTangentEquiv (nashedChartDomain I_r hI) x).injective
  rw [nashedTransformedTetrad, tetradOfCotetradMatrix, OrthonormalTetrad.ofChart_vec_apply,
    chartTangentEquiv_chartVecSection, OrthonormalTetrad.lorentzTransform_vec_apply, map_sum]
  have hinv : (nashedTildeCotetradMatrix A A₁ A₂ A₃ H x.1)⁻¹ =
      (nashedCotetradMatrix A A₁ A₂ A₃ x.1)⁻¹ * nashedLorentzMatrix H x.1 := by
    rw [nashedTildeCotetradMatrix_eq_mul,
      Matrix.mul_inv_rev (nashedLorentzMatrix H x.1) (nashedCotetradMatrix A A₁ A₂ A₃ x.1),
      nashedLorentzMatrix_inv]
  ext μ
  simp only [nashedTetrad, tetradOfCotetradMatrix, OrthonormalTetrad.ofChart_vec_apply, map_smul,
    chartTangentEquiv_chartVecSection, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hinv,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun B _ ↦ mul_comm _ _

/-- Explicit coordinate formula for Nashed's transformed observer:
`\tilde{u}^μ = (-(A₁ H + A₃ L) / (A₁ A₂ - A₃ A), (A H + A₂ L) / (A₁ A₂ - A₃ A), 0, 0)`. -/
theorem nashedTransformedObserver_coords (I_r : Set ℝ) (hI : IsOpen I_r)
    (hr_pos : ∀ r ∈ I_r, 0 < r) (A A₁ A₂ A₃ H : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r)
    (hA₁ : ContDiffOn ℝ ∞ A₁ I_r) (hA₂ : ContDiffOn ℝ ∞ A₂ I_r) (hA₃ : ContDiffOn ℝ ∞ A₃ I_r)
    (hH : ContDiffOn ℝ ∞ H I_r) (hΔ : ∀ r ∈ I_r, A₁ r * A₂ r - A₃ r * A r ≠ 0)
    (x : nashedChartDomain I_r hI) :
    let r := x.1 1
    chartTangentEquiv (nashedChartDomain I_r hI) x
        ((nashedTransformedTetrad I_r hI hr_pos A A₁ A₂ A₃ H hA hA₁ hA₂ hA₃ hH hΔ).observer x) =
      ![-(A₁ r * H r + A₃ r * nashedL H r) / (A₁ r * A₂ r - A₃ r * A r),
        (A r * H r + A₂ r * nashedL H r) / (A₁ r * A₂ r - A₃ r * A r), 0, 0] := by
  intro r
  let Etilde := nashedTildeCotetradMatrix A A₁ A₂ A₃ H x.1
  let rhs : Fin 4 → ℝ :=
    ![-(A₁ r * H r + A₃ r * nashedL H r) / (A₁ r * A₂ r - A₃ r * A r),
      (A r * H r + A₂ r * nashedL H r) / (A₁ r * A₂ r - A₃ r * A r), 0, 0]
  have hunit : IsUnit Etilde.det :=
    isUnit_iff_ne_zero.mpr (nashedTildeCotetradMatrix_det_ne_zero hr_pos H hΔ x.2)
  have hL : nashedL H r ^ 2 - H r ^ 2 - 1 = 0 := by linarith [nashedL_sq H r]
  let num : Fin 4 → ℝ := ![-(A₁ r * H r + A₃ r * nashedL H r), A r * H r + A₂ r * nashedL H r, 0, 0]
  have hmul : Etilde *ᵥ rhs = Pi.single 0 (1 : ℝ) := by
    have hnum : Etilde *ᵥ num = (A₁ r * A₂ r - A₃ r * A r) • Pi.single 0 (1 : ℝ) := by
      ext C; fin_cases C <;>
        simp [Etilde, num, r, nashedTildeCotetradMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four]
      · linear_combination (A₁ (x.1 1) * A₂ (x.1 1) - A₃ (x.1 1) * A (x.1 1)) * hL
      · ring
      · ring
      · ring
    rw [show rhs = (A₁ r * A₂ r - A₃ r * A r)⁻¹ • num from
        by ext μ; fin_cases μ <;> simp [rhs, num, div_eq_inv_mul],
      Matrix.mulVec_smul, hnum, smul_smul, inv_mul_cancel₀ (hΔ r x.2.1), one_smul]
  have hlhs : chartTangentEquiv (nashedChartDomain I_r hI) x
      ((nashedTransformedTetrad I_r hI hr_pos A A₁ A₂ A₃ H hA hA₁ hA₂ hA₃ hH hΔ).observer x) =
      Etilde⁻¹ *ᵥ Pi.single 0 (1 : ℝ) := by
    rw [OrthonormalTetrad.observer_apply, nashedTransformedTetrad, tetradOfCotetradMatrix,
      OrthonormalTetrad.ofChart_vec_apply, chartTangentEquiv_chartVecSection]
    ext μ; simp [Etilde, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hlhs, ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Etilde hunit, Matrix.one_mulVec]

private theorem radial_vorticity_eq_zero_alg {u0 u1 lu0 lu1 c0 c1 : ℝ}
    {cov_sub : Fin 4 → Fin 4 → ℝ} {acc low : Fin 4 → ℝ}
    (hanti : ∀ ν μ : Fin 4, cov_sub ν μ =
      (if (1 : Fin 4) = ν then if μ = 0 then c0 else if μ = 1 then c1 else 0 else 0) -
      (if (1 : Fin 4) = μ then if ν = 0 then c0 else if ν = 1 then c1 else 0 else 0))
    (hacc : ∀ μ : Fin 4, acc μ = u0 * cov_sub 0 μ + u1 * cov_sub 1 μ)
    (hlow0 : low 0 = lu0) (hlow1 : low 1 = lu1) (hlow2 : low 2 = 0) (hlow3 : low 3 = 0)
    (hnorm : u0 * lu0 + u1 * lu1 = -1) (μ ν : Fin 4) :
    (2⁻¹ : ℝ) * (cov_sub ν μ + acc μ * low ν - acc ν * low μ) = 0 := by
  refine mul_eq_zero_of_right (2⁻¹ : ℝ) ?_
  have h10 : 1 + u0 * lu0 + u1 * lu1 = 0 := by linarith
  have hf4 (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hf4 μ with rfl | rfl | rfl | rfl <;> rcases hf4 ν with rfl | rfl | rfl | rfl <;>
    simp only [hacc, hanti, hlow0, hlow1, hlow2, hlow3, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      sub_self, sub_zero, zero_sub, zero_mul, mul_zero, add_zero, zero_add] <;>
    first | linear_combination c0 * h10 | linear_combination -c0 * h10

/-- For all smooth radial functions `A, A₁, A₂, A₃, H` on `I_r` (`r > 0`, `A₁ A₂ - A₃ A ≠ 0`),
the observer associated with Nashed's transformed cotetrad is vorticity-free everywhere on
`nashedChartDomain I_r hI`. -/
theorem nashedTransformedObserver_vorticity_eq_zero (I_r : Set ℝ) (hI : IsOpen I_r)
    (hr_pos : ∀ r ∈ I_r, 0 < r) (A A₁ A₂ A₃ H : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r)
    (hA₁ : ContDiffOn ℝ ∞ A₁ I_r) (hA₂ : ContDiffOn ℝ ∞ A₂ I_r) (hA₃ : ContDiffOn ℝ ∞ A₃ I_r)
    (hH : ContDiffOn ℝ ∞ H I_r) (hΔ : ∀ r ∈ I_r, A₁ r * A₂ r - A₃ r * A r ≠ 0)
    (x : nashedChartDomain I_r hI) :
    (nashedTransformedTetrad I_r hI hr_pos A A₁ A₂ A₃ H hA hA₁ hA₂ hA₃ hH hΔ).observer.vorticity
        x = 0 := by
  let U := nashedChartDomain I_r hI
  let g := nashedMetric I_r hI hr_pos A A₁ A₂ A₃ hA hA₁ hA₂ hA₃ hΔ
  let e := nashedTransformedTetrad I_r hI hr_pos A A₁ A₂ A₃ H hA hA₁ hA₂ hA₃ hH hΔ
  let u := e.observer
  let G := nashedMetricMatrix A A₁ A₂ A₃
  let Etilde := nashedTildeCotetradMatrix A A₁ A₂ A₃ H
  let V : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun y μ ↦ (Etilde y)⁻¹ μ 0
  have hV : ∀ μ, ContDiffOn ℝ ∞ (fun y ↦ V y μ) U :=
    fun μ ↦ contDiffOn_inv_matrix (contDiffOn_nashedTildeCotetradMatrix hA hA₁ hA₂ hA₃ hH)
      (fun _ hy ↦ nashedTildeCotetradMatrix_det_ne_zero hr_pos H hΔ hy) μ 0
  have hu_sec : (u : Π y : U, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) = ⇑(chartVecSection U V hV) :=
    funext fun y ↦ by
      rw [show u y = e.observer y from rfl, OrthonormalTetrad.observer_apply,
        show e = nashedTransformedTetrad I_r hI hr_pos A A₁ A₂ A₃ H hA hA₁ hA₂ hA₃ hH hΔ from rfl,
        nashedTransformedTetrad, tetradOfCotetradMatrix, OrthonormalTetrad.ofChart_vec_apply]
  have hu_pair (y : U) (μ : Fin 4) : g y (u y) (chartCoordBasis U y μ) = -Etilde y.1 0 μ := by
    have hcot := nashedTransformedTetrad_cotetrad_basis I_r hI hr_pos A A₁ A₂ A₃ H
      hA hA₁ hA₂ hA₃ hH hΔ y 0 μ
    rw [OrthonormalTetrad.cotetrad_apply, minkowskiDiag_zero, neg_one_mul,
      ← OrthonormalTetrad.observer_apply] at hcot
    linarith
  have hlow_ev (μ : Fin 4) : lowerVec G V μ =ᶠ[𝓝 x.1] fun y ↦ -Etilde y 0 μ := by
    refine Filter.eventually_of_mem (U.isOpen.mem_nhds x.2) fun y hy ↦ ?_
    have hpair : g ⟨y, hy⟩ (u ⟨y, hy⟩) (chartCoordBasis U ⟨y, hy⟩ μ) = lowerVec G V μ y := by
      rw [hu_sec]
      dsimp only [g, nashedMetric]
      rw [chartMetricOfMatrix_apply, chartTangentEquiv_chartVecSection,
        chartTangentEquiv_chartCoordBasis, lowerVec_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_eq_single μ (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, mul_zero])
        (fun hm ↦ (hm (Finset.mem_univ μ)).elim)]
      rw [Pi.single_eq_same, mul_one]
      have hsymm := (nashedMetricMatrix_isSymm A A₁ A₂ A₃ y).apply α μ
      dsimp only [G]
      exact congrArg (· * V y α) hsymm.symm
    linarith [hu_pair ⟨y, hy⟩ μ, hpair]
  have hφ0_diff : DifferentiableAt ℝ (fun r ↦ -(nashedL H r * A r + H r * A₂ r)) (x.1 1) :=
    ((((contDiffOn_nashedL hH).mul hA).add (hH.mul hA₂)).neg.contDiffAt
      (hI.mem_nhds x.2.1)).differentiableAt (by simp)
  have hφ1_diff : DifferentiableAt ℝ (fun r ↦ -(nashedL H r * A₁ r + H r * A₃ r)) (x.1 1) :=
    ((((contDiffOn_nashedL hH).mul hA₁).add (hH.mul hA₃)).neg.contDiffAt
      (hI.mem_nhds x.2.1)).differentiableAt (by simp)
  let c0 : ℝ := deriv (fun r ↦ -(nashedL H r * A r + H r * A₂ r)) (x.1 1)
  let c1 : ℝ := deriv (fun r ↦ -(nashedL H r * A₁ r + H r * A₃ r)) (x.1 1)
  have hpd (μ ν : Fin 4) : partialDeriv (lowerVec G V μ) ν x.1 =
      if (1 : Fin 4) = ν then if μ = 0 then c0 else if μ = 1 then c1 else 0 else 0 := by
    rw [partialDeriv_congr_of_eventuallyEq (hlow_ev μ), show (fun y ↦ -Etilde y 0 μ) =
        fun y ↦ if μ = 0 then -(nashedL H (y 1) * A (y 1) + H (y 1) * A₂ (y 1))
          else if μ = 1 then -(nashedL H (y 1) * A₁ (y 1) + H (y 1) * A₃ (y 1)) else 0 from
      funext fun y ↦ by fin_cases μ <;> simp [Etilde, nashedTildeCotetradMatrix]]
    rcases (by omega : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3) with rfl | rfl | rfl | rfl
    · exact partialDeriv_comp_proj hφ0_diff
    · simp only [Fin.reduceEq, ↓reduceIte]; exact partialDeriv_comp_proj hφ1_diff
    · simp only [Fin.reduceEq, ↓reduceIte, partialDeriv_const]; split_ifs <;> rfl
    · simp only [Fin.reduceEq, ↓reduceIte, partialDeriv_const]; split_ifs <;> rfl
  have hanti (ν μ : Fin 4) :
      g x (g.leviCivitaConnection u x (chartCoordBasis U x ν)) (chartCoordBasis U x μ) -
        g x (g.leviCivitaConnection u x (chartCoordBasis U x μ)) (chartCoordBasis U x ν) =
        (if (1 : Fin 4) = ν then if μ = 0 then c0 else if μ = 1 then c1 else 0 else 0) -
        (if (1 : Fin 4) = μ then if ν = 0 then c0 else if ν = 1 then c1 else 0 else 0) := by
    have hcomm := chartMetricOfMatrix_covDeriv_sub_comm U G
      (contDiffOn_nashedMetricMatrix hA hA₁ hA₂ hA₃)
      (fun y _ ↦ nashedMetricMatrix_isSymm A A₁ A₂ A₃ y)
      (fun _ hy ↦ nashedMetricMatrix_det_ne_zero hr_pos hΔ hy) V hV x ν μ
    dsimp only [g, nashedMetric] at hcomm ⊢
    rw [← hu_sec] at hcomm; rw [hcomm, hpd μ ν, hpd ν μ]
  have hV23 : chartTangentEquiv U x (u x) 2 = 0 ∧ chartTangentEquiv U x (u x) 3 = 0 := by
    rw [nashedTransformedObserver_coords]; exact ⟨rfl, rfl⟩
  let u0 := chartTangentEquiv U x (u x) 0
  let u1 := chartTangentEquiv U x (u x) 1
  have hu_exp : u x = u0 • chartCoordBasis U x 0 + u1 • chartCoordBasis U x 1 := by
    conv_lhs => rw [tangent_eq_sum_chartCoordBasis U x (u x)]
    rw [Fin.sum_univ_four, hV23.1, hV23.2]; simp [u0, u1]
  have haccel (μ : Fin 4) :
      g x (u.accel x) (chartCoordBasis U x μ) =
        u0 * (g x (g.leviCivitaConnection u x (chartCoordBasis U x 0)) (chartCoordBasis U x μ) -
          g x (g.leviCivitaConnection u x (chartCoordBasis U x μ)) (chartCoordBasis U x 0)) +
        u1 * (g x (g.leviCivitaConnection u x (chartCoordBasis U x 1)) (chartCoordBasis U x μ) -
          g x (g.leviCivitaConnection u x (chartCoordBasis U x μ)) (chartCoordBasis U x 1)) := by
    rw [u.metric_accel_eq_sub_covDeriv x (chartCoordBasis U x μ)]
    conv_lhs => arg 1; arg 1; arg 2; rw [hu_exp]
    conv_lhs => arg 2; arg 2; rw [hu_exp]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
  have hnorm : u0 * g x (u x) (chartCoordBasis U x 0) +
      u1 * g x (u x) (chartCoordBasis U x 1) = -1 := by
    have hn := u.apply_norm_sq x
    conv_lhs at hn => arg 2; rw [hu_exp]
    simpa [map_add, map_smul, smul_eq_mul] using hn
  refine LinearMap.BilinForm.ext_basis (chartCoordBasis U x) fun μ ν ↦ ?_
  rw [LinearMap.zero_apply, LinearMap.zero_apply, u.vorticity_apply]
  exact radial_vorticity_eq_zero_alg (u0 := u0) (u1 := u1)
    (lu0 := g x (u x) (chartCoordBasis U x 0)) (lu1 := g x (u x) (chartCoordBasis U x 1))
    (c0 := c0) (c1 := c1)
    (cov_sub := fun a b ↦
      g x (g.leviCivitaConnection u x (chartCoordBasis U x a)) (chartCoordBasis U x b) -
        g x (g.leviCivitaConnection u x (chartCoordBasis U x b)) (chartCoordBasis U x a))
    (acc := fun a ↦ g x (u.accel x) (chartCoordBasis U x a))
    (low := fun a ↦ g x (u x) (chartCoordBasis U x a))
    hanti haccel rfl rfl (by rw [hu_pair x 2]; simp [Etilde, nashedTildeCotetradMatrix])
    (by rw [hu_pair x 3]; simp [Etilde, nashedTildeCotetradMatrix]) hnorm μ ν

/-- Every observer in Nashed's transformed spherical cotetrad family generates an orthogonal
spatial foliation on `nashedChartDomain I_r hI`. -/
theorem nashedTransformedObserver_isDistFoliation (I_r : Set ℝ) (hI : IsOpen I_r)
    (hr_pos : ∀ r ∈ I_r, 0 < r) (A A₁ A₂ A₃ H : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r)
    (hA₁ : ContDiffOn ℝ ∞ A₁ I_r) (hA₂ : ContDiffOn ℝ ∞ A₂ I_r) (hA₃ : ContDiffOn ℝ ∞ A₃ I_r)
    (hH : ContDiffOn ℝ ∞ H I_r) (hΔ : ∀ r ∈ I_r, A₁ r * A₂ r - A₃ r * A r ≠ 0) :
    (nashedTransformedTetrad I_r hI hr_pos A A₁ A₂ A₃ H
      hA hA₁ hA₂ hA₃ hH hΔ).observer.almostProduct.IsDistFoliation :=
  ((nashedTransformedTetrad I_r hI hr_pos A A₁ A₂ A₃ H
      hA hA₁ hA₂ hA₃ hH hΔ).observer.spatialDist_isDistFoliation_iff).mpr
    (nashedTransformedObserver_vorticity_eq_zero I_r hI hr_pos A A₁ A₂ A₃ H hA hA₁ hA₂ hA₃ hH hΔ)

/-- Frobenius involutivity of the spatial distribution for Nashed's transformed observer family. -/
theorem nashedTransformedObserver_isInvolutiveDistribution (I_r : Set ℝ) (hI : IsOpen I_r)
    (hr_pos : ∀ r ∈ I_r, 0 < r) (A A₁ A₂ A₃ H : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r)
    (hA₁ : ContDiffOn ℝ ∞ A₁ I_r) (hA₂ : ContDiffOn ℝ ∞ A₂ I_r) (hA₃ : ContDiffOn ℝ ∞ A₃ I_r)
    (hH : ContDiffOn ℝ ∞ H I_r) (hΔ : ∀ r ∈ I_r, A₁ r * A₂ r - A₃ r * A r ≠ 0) :
    IsInvolutiveDistribution 𝓘(ℝ, Fin 4 → ℝ)
      (nashedTransformedTetrad I_r hI hr_pos A A₁ A₂ A₃ H
        hA hA₁ hA₂ hA₃ hH hΔ).observer.spatialDist :=
  ((nashedTransformedTetrad I_r hI hr_pos A A₁ A₂ A₃ H
      hA hA₁ hA₂ hA₃ hH hΔ).observer.spatialDist_isInvolutiveDistribution_iff).mpr
    (nashedTransformedObserver_vorticity_eq_zero I_r hI hr_pos A A₁ A₂ A₃ H hA hA₁ hA₂ hA₃ hH hΔ)

/-- Special $f(T)$ radial profile `A(r) = 1 - M / r`. -/
def nashedSpecialA (M r : ℝ) : ℝ := 1 - M / r

/-- Special $f(T)$ radial profile `A₁(r) = (M / r) (1 - M / r)⁻¹`. -/
def nashedSpecialA1 (M r : ℝ) : ℝ := (M / r) * (1 - M / r)⁻¹

/-- Special $f(T)$ radial profile `A₂(r) = M / r`. -/
def nashedSpecialA2 (M r : ℝ) : ℝ := M / r

/-- Special $f(T)$ radial profile `A₃(r) = (1 - M / r) / (1 - 2 M / r)`. -/
def nashedSpecialA3 (M r : ℝ) : ℝ := (1 - M / r) / (1 - 2 * M / r)

/-- On `{r | 3 M < r}` (`M > 0`), the special radial profiles satisfy
`A₁(r) A₂(r) - A₃(r) A(r) ≠ 0`. -/
theorem nashedSpecial_det_factor_ne_zero {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) :
    nashedSpecialA1 M r * nashedSpecialA2 M r -
      nashedSpecialA3 M r * nashedSpecialA M r ≠ 0 := by
  have hr0 : 0 < r := by linarith
  set u := M / r
  have hu_pos : 0 < u := div_pos hM hr0
  have hu_lt : 3 * u < 1 := by rwa [← mul_div_assoc, div_lt_one hr0]
  have h1 : 1 - u ≠ 0 := by linarith
  have h2 : 1 - 2 * u ≠ 0 := by linarith
  intro hzero
  have hmul : (nashedSpecialA1 M r * nashedSpecialA2 M r -
      nashedSpecialA3 M r * nashedSpecialA M r) * ((1 - u) * (1 - 2 * u)) =
      -(u ^ 3) - 2 * u ^ 2 + 3 * u - 1 := by
    dsimp [nashedSpecialA1, nashedSpecialA2, nashedSpecialA3, nashedSpecialA]
    rw [mul_div_assoc 2 M r]
    calc (u * (1 - u)⁻¹ * u - (1 - u) / (1 - 2 * u) * (1 - u)) * ((1 - u) * (1 - 2 * u))
        = (u * u * ((1 - u)⁻¹ * (1 - u))) * (1 - 2 * u) -
            ((1 - u) / (1 - 2 * u) * (1 - 2 * u)) * (1 - u) ^ 2 := by ring
      _ = -(u ^ 3) - 2 * u ^ 2 + 3 * u - 1 := by rw [inv_mul_cancel₀ h1, div_mul_cancel₀ _ h2]; ring
  rw [hzero, zero_mul] at hmul
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu_pos; have hu3 : 0 < u ^ 3 := pow_pos hu_pos 3
  linarith

/-- Concrete non-vacuous instantiation of Nashed's vorticity-free observer theorem on the nonempty
exterior domain `{r | 3 M < r}` (`M > 0`) for the special $f(T)$ solution profiles and any smooth
radial function `H`. -/
theorem nashedSpecial_isDistFoliation {M : ℝ} (hM : 0 < M)
    (H : ℝ → ℝ) (hH : ContDiffOn ℝ ∞ H (Set.Ioi (3 * M))) :
    ∃ (hA : ContDiffOn ℝ ∞ (nashedSpecialA M) (Set.Ioi (3 * M)))
      (hA₁ : ContDiffOn ℝ ∞ (nashedSpecialA1 M) (Set.Ioi (3 * M)))
      (hA₂ : ContDiffOn ℝ ∞ (nashedSpecialA2 M) (Set.Ioi (3 * M)))
      (hA₃ : ContDiffOn ℝ ∞ (nashedSpecialA3 M) (Set.Ioi (3 * M))),
      (nashedChartDomain (Set.Ioi (3 * M)) isOpen_Ioi : Set (Fin 4 → ℝ)).Nonempty ∧
        ((nashedTransformedTetrad (Set.Ioi (3 * M)) isOpen_Ioi
          (fun _ hr ↦ by linarith [Set.mem_Ioi.mp hr])
          (nashedSpecialA M) (nashedSpecialA1 M) (nashedSpecialA2 M) (nashedSpecialA3 M) H
          hA hA₁ hA₂ hA₃ hH (fun _ hr ↦ nashedSpecial_det_factor_ne_zero hM hr)
          ).observer.almostProduct).IsDistFoliation := by
  have hr_ne : ∀ r ∈ Set.Ioi (3 * M), r ≠ 0 := fun r hr ↦ by linarith [Set.mem_Ioi.mp hr]
  have hu : ContDiffOn ℝ ∞ (fun r ↦ M / r) (Set.Ioi (3 * M)) :=
    contDiffOn_const.div contDiffOn_id hr_ne
  have h1_ne : ∀ r ∈ Set.Ioi (3 * M), 1 - M / r ≠ 0 := fun r hr ↦ by
    have hr0 : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    have hlt : M / r < 1 := (div_lt_one hr0).mpr (by linarith [Set.mem_Ioi.mp hr])
    linarith
  have h2_ne : ∀ r ∈ Set.Ioi (3 * M), 1 - 2 * M / r ≠ 0 := fun r hr ↦ by
    have hr0 : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    have hlt : 2 * M / r < 1 := (div_lt_one hr0).mpr (by linarith [Set.mem_Ioi.mp hr])
    exact sub_ne_zero.mpr hlt.ne'
  have hA : ContDiffOn ℝ ∞ (nashedSpecialA M) (Set.Ioi (3 * M)) := contDiffOn_const.sub hu
  have hA₁ : ContDiffOn ℝ ∞ (nashedSpecialA1 M) (Set.Ioi (3 * M)) := hu.mul (hA.inv h1_ne)
  have hA₃ : ContDiffOn ℝ ∞ (nashedSpecialA3 M) (Set.Ioi (3 * M)) :=
    hA.div (contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id hr_ne)) h2_ne
  exact ⟨hA, hA₁, hu, hA₃,
    nashedChartDomain_nonempty isOpen_Ioi ⟨4 * M, by change 3 * M < 4 * M; linarith⟩,
    nashedTransformedObserver_isDistFoliation (Set.Ioi (3 * M)) isOpen_Ioi
      (fun _ hr ↦ by linarith [Set.mem_Ioi.mp hr])
      (nashedSpecialA M) (nashedSpecialA1 M) (nashedSpecialA2 M) (nashedSpecialA3 M) H
      hA hA₁ hu hA₃ hH (fun _ hr ↦ nashedSpecial_det_factor_ne_zero hM hr)⟩

end Nashed

end Papers.arxiv_2408_16513
