module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.DualQRTPlanar
public import Papers.arxiv_2409_00406.DualQRTForms
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.Complex.PartialDeriv

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bi-Hamiltonian Poisson Matrix Pencil and Jacobi Identity

Formalization under standard Lean axioms of the 4D symplectic matrix `Ω_ζ`, inverse Poisson
bivector pencil `P_ζ`, nondegeneracy `det Ω_ζ ≠ 0` for all `ζ ∈ ℂ`, bi-Hamiltonian Poisson
bracket `{f, g}_ζ`, Leibniz and Jacobi identities, and Poisson invariance of `dualQRTMap4D`
(Theorem 6.2, matrix and bracket parts) from Section 6 of Harrow and Hone, *Casting more light in
the shadows: dual Somos-5 sequences* (`arXiv:2409.00406v1`).

## Main declarations

* `dualSymplecticMatrix`, `dualSymplecticPencil_eq_dotProduct_dualSymplecticMatrix`,
  `dualPoissonMatrix`: skew-symmetric `4 × 4` matrices representing `ω_ζ` and `P_ζ(q)`.
* `dualSymplecticMatrix_mul_dualPoissonMatrix`, `dualPoissonMatrix_mul_dualSymplecticMatrix`,
  `det_dualPoissonMatrix`, `det_dualSymplecticMatrix`, `det_dualSymplecticMatrix_ne_zero`: exact
  inversion `Ω_ζ P_ζ = 1 = P_ζ Ω_ζ` and nondegeneracy for all `ζ ∈ ℂ`.
* `grad4D`, `fderiv_eq_dotProduct_grad4D`, `dualPoissonBracket`,
  `dualPoissonBracket_eq_explicit`, `dualPoissonBracket_coord`,
  `dualPoissonBracket_fundamental_relations`: the Poisson bracket pencil `{f, g}_ζ` and its
  coordinate relations.
* `dualPoissonBracket_skew`, `dualPoissonBracket_self`, `dualPoissonBracket_leibniz_right`,
  `dualPoissonBracket_leibniz_left`, `dualPoissonBracket_jacobi`,
  `dualPoissonBracket_jacobi_differentiable`: skew-symmetry, Leibniz rules, and Jacobi identity.
* `dualQRTJacobian_mul_dualPoissonMatrix`, `dualPoissonBracket_comp_dualQRTMap4D`: Poisson
  tensor and bracket invariance under `dualQRTMap4D`.

## Source correspondence

* `S5shadows.tex` `\label{pbze}` (`S5shadows.tex:1208–1230`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_00406

open Matrix
open scoped Matrix ContDiff

private lemma hasFDerivAt_proj4 (i : Fin 4) (x : Fin 4 → ℂ) :
    HasFDerivAt (fun y : Fin 4 → ℂ ↦ y i)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) i).hasFDerivAt

private lemma hasFDerivAt_mul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {f' : E →L[ℂ] ℂ} {x : E} (hf : HasFDerivAt f f' x) (c : ℂ) :
    HasFDerivAt (fun y ↦ f y * c) (c • f') x := by
  simpa only [mul_comm c] using hf.const_mul c

private lemma hasFDerivAt_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {f' g' : E →L[ℂ] ℂ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y) (f x • g' + g x • f') x :=
  hf.mul hg

/-- Skew-symmetric `4 × 4` matrix representing `dualSymplecticPencil ζ q` via
`dualSymplecticPencil ζ q ![u, v] = dotProduct u (dualSymplecticMatrix ζ q *ᵥ v)`. -/
noncomputable def dualSymplecticMatrix (ζ : ℂ) (q : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let c := (q 0 * q 1)⁻¹
  let c₀₁ := (ζ - (q 2 / q 0 + q 3 / q 1)) * c
  !![0, c₀₁, 0, c;
     -c₀₁, 0, -c, 0;
     0, c, 0, 0;
     -c, 0, 0, 0]

theorem dualSymplecticMatrix_def (ζ : ℂ) (q : Fin 4 → ℂ) :
    dualSymplecticMatrix ζ q =
      let c := (q 0 * q 1)⁻¹
      let c₀₁ := (ζ - (q 2 / q 0 + q 3 / q 1)) * c
      !![0, c₀₁, 0, c;
         -c₀₁, 0, -c, 0;
         0, c, 0, 0;
         -c, 0, 0, 0] := by rfl

theorem dualSymplecticMatrix_transpose (ζ : ℂ) (q : Fin 4 → ℂ) :
    (dualSymplecticMatrix ζ q)ᵀ = -dualSymplecticMatrix ζ q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualSymplecticMatrix_def]

/-- Matrix representation of `dualSymplecticPencil ζ q` on pairs of 4D tangent vectors. -/
theorem dualSymplecticPencil_eq_dotProduct_dualSymplecticMatrix (ζ : ℂ) (q u v : Fin 4 → ℂ) :
    dualSymplecticPencil ζ q ![u, v] = dotProduct u (dualSymplecticMatrix ζ q *ᵥ v) := by
  rw [dualSymplecticPencil_apply, dualSymplecticForm0_apply, dualSymplecticForm1_apply]
  simp [dualSymplecticMatrix_def, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

/-- Skew-symmetric `4 × 4` Poisson bivector matrix `P_ζ(q)` of the bi-Hamiltonian pencil
`\label{pbze}`. -/
def dualPoissonMatrix (ζ : ℂ) (q : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let p := q 0 * q 1
  let r := q 0 * q 1 * ζ - q 0 * q 3 - q 1 * q 2
  !![0, 0, 0, -p;
     0, 0, p, 0;
     0, -p, 0, r;
     p, 0, -r, 0]

theorem dualPoissonMatrix_def (ζ : ℂ) (q : Fin 4 → ℂ) :
    dualPoissonMatrix ζ q =
      let p := q 0 * q 1
      let r := q 0 * q 1 * ζ - q 0 * q 3 - q 1 * q 2
      !![0, 0, 0, -p;
         0, 0, p, 0;
         0, -p, 0, r;
         p, 0, -r, 0] := by rfl

theorem dualPoissonMatrix_transpose (ζ : ℂ) (q : Fin 4 → ℂ) :
    (dualPoissonMatrix ζ q)ᵀ = -dualPoissonMatrix ζ q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualPoissonMatrix_def]

/-- Exact right-inverse relation `dualSymplecticMatrix ζ q * dualPoissonMatrix ζ q = 1` for every
`ζ ∈ ℂ` on `{q | q 0 ≠ 0 ∧ q 1 ≠ 0}`. -/
theorem dualSymplecticMatrix_mul_dualPoissonMatrix (ζ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    dualSymplecticMatrix ζ q * dualPoissonMatrix ζ q = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [dualSymplecticMatrix_def, dualPoissonMatrix_def] <;>
    field_simp [hq₀, hq₁] <;> ring

/-- Exact left-inverse relation `dualPoissonMatrix ζ q * dualSymplecticMatrix ζ q = 1` for every
`ζ ∈ ℂ` on `{q | q 0 ≠ 0 ∧ q 1 ≠ 0}`. -/
theorem dualPoissonMatrix_mul_dualSymplecticMatrix (ζ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    dualPoissonMatrix ζ q * dualSymplecticMatrix ζ q = 1 :=
  mul_eq_one_comm.mp (dualSymplecticMatrix_mul_dualPoissonMatrix ζ hq₀ hq₁)

/-- Determinant `(dualPoissonMatrix ζ q).det = (q 0 * q 1) ^ 4` (independent of `ζ`). -/
theorem det_dualPoissonMatrix (ζ : ℂ) (q : Fin 4 → ℂ) :
    (dualPoissonMatrix ζ q).det = (q 0 * q 1) ^ 4 := by
  have hs0 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hs1 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hs2 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hp00 : dualPoissonMatrix ζ q 0 0 = 0 := rfl
  have hp01 : dualPoissonMatrix ζ q 0 1 = 0 := rfl
  have hp02 : dualPoissonMatrix ζ q 0 2 = 0 := rfl
  have hp03 : dualPoissonMatrix ζ q 0 3 = -(q 0 * q 1) := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, hp00, hp01, hp02, hp03]
  simp only [mul_zero, zero_mul, zero_add, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl, hs0, hs1, hs2,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  have hp10 : dualPoissonMatrix ζ q 1 0 = 0 := rfl
  have hp11 : dualPoissonMatrix ζ q 1 1 = 0 := rfl
  have hp12 : dualPoissonMatrix ζ q 1 2 = q 0 * q 1 := rfl
  have hp20 : dualPoissonMatrix ζ q 2 0 = 0 := rfl
  have hp21 : dualPoissonMatrix ζ q 2 1 = -(q 0 * q 1) := rfl
  have hp22 : dualPoissonMatrix ζ q 2 2 = 0 := rfl
  have hp30 : dualPoissonMatrix ζ q 3 0 = q 0 * q 1 := rfl
  have hp31 : dualPoissonMatrix ζ q 3 1 = 0 := rfl
  have hp32 : dualPoissonMatrix ζ q 3 2 = -(q 0 * q 1 * ζ - q 0 * q 3 - q 1 * q 2) := rfl
  rw [hp10, hp11, hp12, hp20, hp21, hp22, hp30, hp31, hp32]
  ring

/-- Determinant `(dualSymplecticMatrix ζ q).det = ((q 0 * q 1)⁻¹) ^ 4` for all `ζ ∈ ℂ` on
`{q | q 0 ≠ 0 ∧ q 1 ≠ 0}`. -/
theorem det_dualSymplecticMatrix (ζ : ℂ) {q : Fin 4 → ℂ} (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    (dualSymplecticMatrix ζ q).det = ((q 0 * q 1)⁻¹) ^ 4 := by
  have hdet := congrArg Matrix.det (dualSymplecticMatrix_mul_dualPoissonMatrix ζ hq₀ hq₁)
  rw [Matrix.det_mul, det_dualPoissonMatrix, Matrix.det_one] at hdet
  have hp : (q 0 * q 1) ^ 4 ≠ 0 := pow_ne_zero 4 (mul_ne_zero hq₀ hq₁)
  rw [inv_pow]
  exact mul_right_cancel₀ hp (hdet.trans (inv_mul_cancel₀ hp).symm)

/-- Nondegeneracy `(dualSymplecticMatrix ζ q).det ≠ 0` of `ω_ζ` for every `ζ ∈ ℂ` when
`q 0 ≠ 0` and `q 1 ≠ 0`. -/
theorem det_dualSymplecticMatrix_ne_zero (ζ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) :
    (dualSymplecticMatrix ζ q).det ≠ 0 := by
  rw [det_dualSymplecticMatrix ζ hq₀ hq₁]
  exact pow_ne_zero 4 (inv_ne_zero (mul_ne_zero hq₀ hq₁))

/-- Complex gradient vector `∇f(q) ∈ (Fin 4 → ℂ)` with components `TauCeti.partialDeriv i f q`. -/
noncomputable def grad4D (f : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun i ↦ TauCeti.partialDeriv i f q

theorem grad4D_def (f : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) :
    grad4D f q = fun i ↦ TauCeti.partialDeriv i f q := by rfl

@[simp, grind =]
theorem grad4D_apply (f : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) (i : Fin 4) :
    grad4D f q i = TauCeti.partialDeriv i f q := by rfl

/-- Directional derivative expressed as the dot product with `grad4D f q`. -/
theorem fderiv_eq_dotProduct_grad4D (f : (Fin 4 → ℂ) → ℂ) (q u : Fin 4 → ℂ) :
    fderiv ℂ f q u = dotProduct (grad4D f q) u := by
  have hu : u = ∑ i : Fin 4, u i • (Pi.single i 1 : Fin 4 → ℂ) := by
    ext j
    rw [Finset.sum_apply, Fin.sum_univ_four]
    fin_cases j <;> simp
  conv_lhs => rw [hu]
  rw [map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, grad4D_apply, TauCeti.partialDeriv_apply, mul_comm]

/-- The Poisson bracket pencil `{f, g}_ζ(q) = ∇f(q)ᵀ P_ζ(q) ∇g(q)`. -/
noncomputable def dualPoissonBracket (ζ : ℂ) (f g : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) : ℂ :=
  dotProduct (grad4D f q) (dualPoissonMatrix ζ q *ᵥ grad4D g q)

theorem dualPoissonBracket_def (ζ : ℂ) (f g : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) :
    dualPoissonBracket ζ f g q =
      dotProduct (grad4D f q) (dualPoissonMatrix ζ q *ᵥ grad4D g q) := by rfl

@[simp, grind =]
theorem dualPoissonBracket_apply (ζ : ℂ) (f g : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) :
    dualPoissonBracket ζ f g q =
      dotProduct (grad4D f q) (dualPoissonMatrix ζ q *ᵥ grad4D g q) := by rfl

/-- Explicit coordinate formula for `dualPoissonBracket ζ f g q`. -/
theorem dualPoissonBracket_eq_explicit (ζ : ℂ) (f g : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) :
    dualPoissonBracket ζ f g q =
      -(q 0 * q 1) * (grad4D f q 0 * grad4D g q 3 - grad4D f q 3 * grad4D g q 0) +
        (q 0 * q 1) * (grad4D f q 1 * grad4D g q 2 - grad4D f q 2 * grad4D g q 1) +
        (q 0 * q 1 * ζ - q 0 * q 3 - q 1 * q 2) *
          (grad4D f q 2 * grad4D g q 3 - grad4D f q 3 * grad4D g q 2) := by
  rw [dualPoissonBracket_apply]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, dualPoissonMatrix_def]
  ring

private lemma grad4D_proj (i j : Fin 4) (q : Fin 4 → ℂ) :
    grad4D (fun y : Fin 4 → ℂ ↦ y i) q j = (Pi.single j (1 : ℂ) : Fin 4 → ℂ) i := by
  rw [grad4D_apply, TauCeti.partialDeriv_apply, (hasFDerivAt_proj4 i q).fderiv,
    ContinuousLinearMap.proj_apply]

/-- Coordinate Poisson brackets `{q_i, q_j}_ζ = dualPoissonMatrix ζ q i j`. -/
theorem dualPoissonBracket_coord (ζ : ℂ) (i j : Fin 4) (q : Fin 4 → ℂ) :
    dualPoissonBracket ζ (fun y ↦ y i) (fun y ↦ y j) q = dualPoissonMatrix ζ q i j := by
  rw [dualPoissonBracket_eq_explicit]
  simp only [grad4D_proj]
  fin_cases i <;> fin_cases j <;> simp [dualPoissonMatrix_def]

/-- Explicit fundamental coordinate bracket relations:
`{w₁, w₂}_ζ = {w₁, v₁}_ζ = {w₂, v₂}_ζ = 0`, `{w₂, v₁}_ζ = -{w₁, v₂}_ζ = w₁ w₂`, and
`{v₁, v₂}_ζ = w₁ w₂ ζ - w₁ v₂ - w₂ v₁`. -/
theorem dualPoissonBracket_fundamental_relations (ζ : ℂ) (q : Fin 4 → ℂ) :
    dualPoissonBracket ζ (fun y ↦ y 0) (fun y ↦ y 1) q = 0 ∧
      dualPoissonBracket ζ (fun y ↦ y 0) (fun y ↦ y 2) q = 0 ∧
      dualPoissonBracket ζ (fun y ↦ y 1) (fun y ↦ y 3) q = 0 ∧
      dualPoissonBracket ζ (fun y ↦ y 1) (fun y ↦ y 2) q = q 0 * q 1 ∧
      dualPoissonBracket ζ (fun y ↦ y 0) (fun y ↦ y 3) q = -(q 0 * q 1) ∧
      dualPoissonBracket ζ (fun y ↦ y 2) (fun y ↦ y 3) q =
        q 0 * q 1 * ζ - q 0 * q 3 - q 1 * q 2 := by
  simp only [dualPoissonBracket_coord, dualPoissonMatrix_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Skew-symmetry `{f, g}_ζ = -{g, f}_ζ` of `dualPoissonBracket`. -/
theorem dualPoissonBracket_skew (ζ : ℂ) (f g : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) :
    dualPoissonBracket ζ f g q = -dualPoissonBracket ζ g f q := by
  rw [dualPoissonBracket_eq_explicit, dualPoissonBracket_eq_explicit]
  ring

/-- Self-bracket vanishing `{f, f}_ζ = 0` of `dualPoissonBracket`. -/
theorem dualPoissonBracket_self (ζ : ℂ) (f : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) :
    dualPoissonBracket ζ f f q = 0 := by
  rw [dualPoissonBracket_eq_explicit]
  ring

/-- Right Leibniz product rule `{f, g * h}_ζ = {f, g}_ζ * h + g * {f, h}_ζ`. -/
theorem dualPoissonBracket_leibniz_right (ζ : ℂ) (f : (Fin 4 → ℂ) → ℂ) {g h : (Fin 4 → ℂ) → ℂ}
    {q : Fin 4 → ℂ} (hg : DifferentiableAt ℂ g q) (hh : DifferentiableAt ℂ h q) :
    dualPoissonBracket ζ f (fun y ↦ g y * h y) q =
      dualPoissonBracket ζ f g q * h q + g q * dualPoissonBracket ζ f h q := by
  have hgrad (i : Fin 4) :
      grad4D (fun y ↦ g y * h y) q i = g q * grad4D h q i + h q * grad4D g q i := by
    have hm := hasFDerivAt_mul hg.hasFDerivAt hh.hasFDerivAt
    rw [grad4D_apply, TauCeti.partialDeriv_apply, hm.fderiv, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, grad4D_apply, grad4D_apply, TauCeti.partialDeriv_apply,
      TauCeti.partialDeriv_apply]
  rw [dualPoissonBracket_eq_explicit, dualPoissonBracket_eq_explicit,
    dualPoissonBracket_eq_explicit, hgrad 0, hgrad 1, hgrad 2, hgrad 3]
  ring

/-- Left Leibniz product rule `{f * g, h}_ζ = f * {g, h}_ζ + {f, h}_ζ * g`. -/
theorem dualPoissonBracket_leibniz_left (ζ : ℂ) {f g : (Fin 4 → ℂ) → ℂ} (h : (Fin 4 → ℂ) → ℂ)
    {q : Fin 4 → ℂ} (hf : DifferentiableAt ℂ f q) (hg : DifferentiableAt ℂ g q) :
    dualPoissonBracket ζ (fun y ↦ f y * g y) h q =
      f q * dualPoissonBracket ζ g h q + dualPoissonBracket ζ f h q * g q := by
  rw [dualPoissonBracket_skew, dualPoissonBracket_leibniz_right ζ h hf hg,
    dualPoissonBracket_skew ζ h f, dualPoissonBracket_skew ζ h g]
  ring

private lemma grad4D_dualPoissonBracket_of_diff (ζ : ℂ) {g h : (Fin 4 → ℂ) → ℂ} {q : Fin 4 → ℂ}
    (hg : ∀ j : Fin 4, DifferentiableAt ℂ (fun y ↦ grad4D g y j) q)
    (hh : ∀ j : Fin 4, DifferentiableAt ℂ (fun y ↦ grad4D h y j) q) (i : Fin 4) :
    let d := fun k ↦ (Pi.single i (1 : ℂ) : Fin 4 → ℂ) k
    let dg := fun k ↦ grad4D (fun y ↦ grad4D g y k) q i
    let dh := fun k ↦ grad4D (fun y ↦ grad4D h y k) q i
    grad4D (dualPoissonBracket ζ g h) q i =
      -(d 0 * q 1 + q 0 * d 1) * (grad4D g q 0 * grad4D h q 3 - grad4D g q 3 * grad4D h q 0) -
        (q 0 * q 1) * (dg 0 * grad4D h q 3 + grad4D g q 0 * dh 3 -
          dg 3 * grad4D h q 0 - grad4D g q 3 * dh 0) +
      (d 0 * q 1 + q 0 * d 1) * (grad4D g q 1 * grad4D h q 2 - grad4D g q 2 * grad4D h q 1) +
        (q 0 * q 1) * (dg 1 * grad4D h q 2 + grad4D g q 1 * dh 2 -
          dg 2 * grad4D h q 1 - grad4D g q 2 * dh 1) +
      ((d 0 * q 1 + q 0 * d 1) * ζ - (d 0 * q 3 + q 0 * d 3) - (d 1 * q 2 + q 1 * d 2)) *
          (grad4D g q 2 * grad4D h q 3 - grad4D g q 3 * grad4D h q 2) +
        (q 0 * q 1 * ζ - q 0 * q 3 - q 1 * q 2) *
          (dg 2 * grad4D h q 3 + grad4D g q 2 * dh 3 -
            dg 3 * grad4D h q 2 - grad4D g q 3 * dh 2) := by
  intro d dg dh
  have hp (k : Fin 4) := hasFDerivAt_proj4 k q
  have hdg (k : Fin 4) := (hg k).hasFDerivAt
  have hdh (k : Fin 4) := (hh k).hasFDerivAt
  have hc01 := hasFDerivAt_mul (hp 0) (hp 1)
  have hc23 := ((hasFDerivAt_mul_const hc01 ζ).sub (hasFDerivAt_mul (hp 0) (hp 3))).sub
    (hasFDerivAt_mul (hp 1) (hp 2))
  have hw03 := (hasFDerivAt_mul (hdg 0) (hdh 3)).sub (hasFDerivAt_mul (hdg 3) (hdh 0))
  have hw12 := (hasFDerivAt_mul (hdg 1) (hdh 2)).sub (hasFDerivAt_mul (hdg 2) (hdh 1))
  have hw23 := (hasFDerivAt_mul (hdg 2) (hdh 3)).sub (hasFDerivAt_mul (hdg 3) (hdh 2))
  have hall : HasFDerivAt (dualPoissonBracket ζ g h) _ q :=
    (((hasFDerivAt_mul hc01.neg hw03).add (hasFDerivAt_mul hc01 hw12)).add
      (hasFDerivAt_mul hc23 hw23)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, dualPoissonBracket_eq_explicit])
  rw [grad4D_apply, TauCeti.partialDeriv_apply, hall.fderiv]
  simp only [add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Pi.sub_apply, Pi.neg_apply]
  have heq_g (k : Fin 4) : fderiv ℂ (fun y ↦ grad4D g y k) q (Pi.single i 1) = dg k := by
    rw [← TauCeti.partialDeriv_apply, ← grad4D_apply]
  have heq_h (k : Fin 4) : fderiv ℂ (fun y ↦ grad4D h y k) q (Pi.single i 1) = dh k := by
    rw [← TauCeti.partialDeriv_apply, ← grad4D_apply]
  simp only [heq_g, heq_h]
  dsimp only [d]
  ring

private lemma dualPoissonBracket_jacobi_of_symm (ζ : ℂ) {f g h : (Fin 4 → ℂ) → ℂ}
    {q : Fin 4 → ℂ}
    (hf : ∀ j : Fin 4, DifferentiableAt ℂ (fun y ↦ grad4D f y j) q)
    (hg : ∀ j : Fin 4, DifferentiableAt ℂ (fun y ↦ grad4D g y j) q)
    (hh : ∀ j : Fin 4, DifferentiableAt ℂ (fun y ↦ grad4D h y j) q)
    (hsf : ∀ i j : Fin 4, grad4D (fun y ↦ grad4D f y j) q i = grad4D (fun y ↦ grad4D f y i) q j)
    (hsg : ∀ i j : Fin 4, grad4D (fun y ↦ grad4D g y j) q i = grad4D (fun y ↦ grad4D g y i) q j)
    (hsh : ∀ i j : Fin 4, grad4D (fun y ↦ grad4D h y j) q i = grad4D (fun y ↦ grad4D h y i) q j) :
    dualPoissonBracket ζ f (dualPoissonBracket ζ g h) q +
      dualPoissonBracket ζ g (dualPoissonBracket ζ h f) q +
      dualPoissonBracket ζ h (dualPoissonBracket ζ f g) q = 0 := by
  rw [dualPoissonBracket_eq_explicit ζ f (dualPoissonBracket ζ g h) q,
    dualPoissonBracket_eq_explicit ζ g (dualPoissonBracket ζ h f) q,
    dualPoissonBracket_eq_explicit ζ h (dualPoissonBracket ζ f g) q]
  simp only [grad4D_dualPoissonBracket_of_diff ζ hg hh,
    grad4D_dualPoissonBracket_of_diff ζ hh hf,
    grad4D_dualPoissonBracket_of_diff ζ hf hg]
  have hs (ψ : (Fin 4 → ℂ) → ℂ)
      (hψ : ∀ i j : Fin 4, grad4D (fun y ↦ grad4D ψ y j) q i =
        grad4D (fun y ↦ grad4D ψ y i) q j) :
      grad4D (fun y ↦ grad4D ψ y 0) q 1 = grad4D (fun y ↦ grad4D ψ y 1) q 0 ∧
      grad4D (fun y ↦ grad4D ψ y 0) q 2 = grad4D (fun y ↦ grad4D ψ y 2) q 0 ∧
      grad4D (fun y ↦ grad4D ψ y 1) q 2 = grad4D (fun y ↦ grad4D ψ y 2) q 1 ∧
      grad4D (fun y ↦ grad4D ψ y 0) q 3 = grad4D (fun y ↦ grad4D ψ y 3) q 0 ∧
      grad4D (fun y ↦ grad4D ψ y 1) q 3 = grad4D (fun y ↦ grad4D ψ y 3) q 1 ∧
      grad4D (fun y ↦ grad4D ψ y 2) q 3 = grad4D (fun y ↦ grad4D ψ y 3) q 2 :=
    ⟨hψ 1 0, hψ 2 0, hψ 2 1, hψ 3 0, hψ 3 1, hψ 3 2⟩
  obtain ⟨f01, f02, f12, f03, f13, f23⟩ := hs f hsf
  obtain ⟨g01, g02, g12, g03, g13, g23⟩ := hs g hsg
  obtain ⟨h01, h02, h12, h03, h13, h23⟩ := hs h hsh
  simp only [Pi.single_apply, Fin.isValue, ↓reduceIte,
    show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide,
    show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
    show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide, show (3 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
    f01, f02, f12, f03, f13, f23, g01, g02, g12, g03, g13, g23, h01, h02, h12, h03, h13, h23]
  ring

private lemma differentiableAt_and_symm_grad4D_of_contDiffAt2 {f : (Fin 4 → ℂ) → ℂ}
    {q : Fin 4 → ℂ} (hf : ContDiffAt ℂ 2 f q) :
    (∀ j : Fin 4, DifferentiableAt ℂ (fun y ↦ grad4D f y j) q) ∧
      ∀ i j : Fin 4, grad4D (fun y ↦ grad4D f y j) q i = grad4D (fun y ↦ grad4D f y i) q j := by
  have hf1 : DifferentiableAt ℂ (fderiv ℂ f) q :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let L (j : Fin 4) : ((Fin 4 → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))
  have heq (j : Fin 4) : (fun y ↦ grad4D f y j) = L j ∘ fderiv ℂ f := by
    ext y; rw [grad4D_apply, TauCeti.partialDeriv_apply]; rfl
  have hfd (j : Fin 4) : HasFDerivAt (fun y ↦ grad4D f y j)
      ((L j).comp (fderiv ℂ (fderiv ℂ f) q)) q :=
    heq j ▸ ((L j).hasFDerivAt (x := fderiv ℂ f q)).comp q hf1.hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℂ f q :=
    hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  refine ⟨fun j ↦ (hfd j).differentiableAt, fun i j ↦ ?_⟩
  rw [grad4D_apply, TauCeti.partialDeriv_apply, (hfd j).fderiv,
    grad4D_apply, TauCeti.partialDeriv_apply, (hfd i).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  dsimp only [L]
  rw [ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

/-- The Jacobi identity for the entire bi-Hamiltonian Poisson bracket pencil `dualPoissonBracket ζ`
(`ζ ∈ ℂ`) at any point `q : Fin 4 → ℂ` for locally `C²` functions `f, g, h`. -/
theorem dualPoissonBracket_jacobi (ζ : ℂ) {f g h : (Fin 4 → ℂ) → ℂ} {q : Fin 4 → ℂ}
    (hf : ContDiffAt ℂ 2 f q) (hg : ContDiffAt ℂ 2 g q) (hh : ContDiffAt ℂ 2 h q) :
    dualPoissonBracket ζ f (dualPoissonBracket ζ g h) q +
      dualPoissonBracket ζ g (dualPoissonBracket ζ h f) q +
      dualPoissonBracket ζ h (dualPoissonBracket ζ f g) q = 0 := by
  obtain ⟨hdf, hsf⟩ := differentiableAt_and_symm_grad4D_of_contDiffAt2 hf
  obtain ⟨hdg, hsg⟩ := differentiableAt_and_symm_grad4D_of_contDiffAt2 hg
  obtain ⟨hdh, hsh⟩ := differentiableAt_and_symm_grad4D_of_contDiffAt2 hh
  exact dualPoissonBracket_jacobi_of_symm ζ hdf hdg hdh hsf hsg hsh

/-- Global holomorphic corollary of `dualPoissonBracket_jacobi` for entire functions on `ℂ⁴`. -/
theorem dualPoissonBracket_jacobi_differentiable (ζ : ℂ) {f g h : (Fin 4 → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (q : Fin 4 → ℂ) :
    dualPoissonBracket ζ f (dualPoissonBracket ζ g h) q +
      dualPoissonBracket ζ g (dualPoissonBracket ζ h f) q +
      dualPoissonBracket ζ h (dualPoissonBracket ζ f g) q = 0 :=
  dualPoissonBracket_jacobi_of_symm ζ
    (fun j ↦ TauCeti.differentiable_partialDeriv hf j q)
    (fun j ↦ TauCeti.differentiable_partialDeriv hg j q)
    (fun j ↦ TauCeti.differentiable_partialDeriv hh j q)
    (fun i j ↦ congrFun (TauCeti.partialDeriv_comm hf i j) q)
    (fun i j ↦ congrFun (TauCeti.partialDeriv_comm hg i j) q)
    (fun i j ↦ congrFun (TauCeti.partialDeriv_comm hh i j) q)

private lemma dualQRTJacobian_pullback_dualSymplecticMatrix (ζ α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) (hden : α₀ * q 1 + β₀ ≠ 0) :
    let φ := dualQRTMap4D α₀ β₀ α₁ β₁
    let Jφ := dualQRTJacobian α₀ β₀ α₁ β₁ q
    Jφᵀ * dualSymplecticMatrix ζ (φ q) * Jφ = dualSymplecticMatrix ζ q := by
  intro φ Jφ
  ext i j
  have hp := congrArg (fun η ↦ η ![Pi.single i 1, Pi.single j 1])
    (dualSymplecticPencil_pullback_dualQRTMap4D ζ α₀ β₀ α₁ β₁ hq₀ hq₁ hden)
  have hcomp : fderiv ℂ φ q ∘ ![Pi.single i (1 : ℂ), Pi.single j 1] =
      ![Jφ *ᵥ Pi.single i 1, Jφ *ᵥ Pi.single j 1] := by
    ext k a
    fin_cases k <;>
      simp [φ, fderiv_dualQRTMap4D_eq_mulVec α₀ β₀ α₁ β₁ hq₀ hq₁, Jφ]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp,
    dualSymplecticPencil_eq_dotProduct_dualSymplecticMatrix,
    dualSymplecticPencil_eq_dotProduct_dualSymplecticMatrix] at hp
  have hlhs : dotProduct (Jφ *ᵥ Pi.single i 1)
      (dualSymplecticMatrix ζ (φ q) *ᵥ (Jφ *ᵥ Pi.single j 1)) =
      (Jφᵀ * dualSymplecticMatrix ζ (φ q) * Jφ) i j := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    simp only [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply,
      Fin.sum_univ_four]
  have hrhs : dotProduct (Pi.single i 1) (dualSymplecticMatrix ζ q *ᵥ Pi.single j 1) =
      dualSymplecticMatrix ζ q i j := by
    rw [Matrix.mulVec_single_one]
    simp [dotProduct, Matrix.col_apply, Pi.single_apply]
  rwa [hlhs, hrhs] at hp

/-- Poisson tensor invariance `Jφ * P_ζ(q) * Jφᵀ = P_ζ(φ q)` of `dualQRTMap4D` for all `ζ ∈ ℂ`. -/
theorem dualQRTJacobian_mul_dualPoissonMatrix (ζ α₀ β₀ α₁ β₁ : ℂ) {q : Fin 4 → ℂ}
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) (hden : α₀ * q 1 + β₀ ≠ 0) :
    let φ := dualQRTMap4D α₀ β₀ α₁ β₁
    let Jφ := dualQRTJacobian α₀ β₀ α₁ β₁ q
    Jφ * dualPoissonMatrix ζ q * Jφᵀ = dualPoissonMatrix ζ (φ q) := by
  intro φ Jφ
  have hφ₀ : φ q 0 ≠ 0 := by simpa [φ] using hq₁
  have hφ₁ : φ q 1 ≠ 0 := by
    simp only [φ, dualQRTMap4D_apply_one, Ring.inverse_eq_inv]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hq₀) (inv_ne_zero hq₁)) hden
  have hpull := dualQRTJacobian_pullback_dualSymplecticMatrix ζ α₀ β₀ α₁ β₁ hq₀ hq₁ hden
  have hright : Jφᵀ * (dualSymplecticMatrix ζ (φ q) * Jφ * dualPoissonMatrix ζ q) = 1 := by
    calc Jφᵀ * (dualSymplecticMatrix ζ (φ q) * Jφ * dualPoissonMatrix ζ q)
        = (Jφᵀ * dualSymplecticMatrix ζ (φ q) * Jφ) * dualPoissonMatrix ζ q := by
            simp only [Matrix.mul_assoc]
      _ = dualSymplecticMatrix ζ q * dualPoissonMatrix ζ q := by rw [hpull]
      _ = 1 := dualSymplecticMatrix_mul_dualPoissonMatrix ζ hq₀ hq₁
  have hleft : (dualSymplecticMatrix ζ (φ q) * Jφ * dualPoissonMatrix ζ q) * Jφᵀ = 1 :=
    mul_eq_one_comm.mp hright
  calc Jφ * dualPoissonMatrix ζ q * Jφᵀ
      = (dualPoissonMatrix ζ (φ q) * dualSymplecticMatrix ζ (φ q)) *
          (Jφ * dualPoissonMatrix ζ q * Jφᵀ) := by
          rw [dualPoissonMatrix_mul_dualSymplecticMatrix ζ hφ₀ hφ₁, Matrix.one_mul]
    _ = dualPoissonMatrix ζ (φ q) *
          ((dualSymplecticMatrix ζ (φ q) * Jφ * dualPoissonMatrix ζ q) * Jφᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = dualPoissonMatrix ζ (φ q) := by rw [hleft, Matrix.mul_one]

/-- The dual QRT map `dualQRTMap4D α₀ β₀ α₁ β₁` is a Poisson map with respect to every member
`dualPoissonBracket ζ` (`ζ ∈ ℂ`) of the bi-Hamiltonian pencil:
`{f ∘ φ, g ∘ φ}_ζ q = {f, g}_ζ (φ q)`. -/
theorem dualPoissonBracket_comp_dualQRTMap4D (ζ α₀ β₀ α₁ β₁ : ℂ) {f g : (Fin 4 → ℂ) → ℂ}
    {q : Fin 4 → ℂ} (hq₀ : q 0 ≠ 0) (hq₁ : q 1 ≠ 0) (hden : α₀ * q 1 + β₀ ≠ 0)
    (hf : DifferentiableAt ℂ f (dualQRTMap4D α₀ β₀ α₁ β₁ q))
    (hg : DifferentiableAt ℂ g (dualQRTMap4D α₀ β₀ α₁ β₁ q)) :
    let φ := dualQRTMap4D α₀ β₀ α₁ β₁
    dualPoissonBracket ζ (f ∘ φ) (g ∘ φ) q = dualPoissonBracket ζ f g (φ q) := by
  intro φ
  set Jφ := dualQRTJacobian α₀ β₀ α₁ β₁ q
  have hdφ := differentiableAt_dualQRTMap4D α₀ β₀ α₁ β₁ hq₀ hq₁
  have hgrad (ψ : (Fin 4 → ℂ) → ℂ) (hψ : DifferentiableAt ℂ ψ (φ q)) :
      grad4D (ψ ∘ φ) q = Jφᵀ *ᵥ grad4D ψ (φ q) := by
    ext i
    rw [grad4D_apply, TauCeti.partialDeriv_apply, fderiv_comp q hψ hdφ,
      ContinuousLinearMap.comp_apply, fderiv_dualQRTMap4D_eq_mulVec α₀ β₀ α₁ β₁ hq₀ hq₁,
      fderiv_eq_dotProduct_grad4D]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_four]
    fin_cases i <;> simp [Fin.isValue] <;> ring
  have hJ := dualQRTJacobian_mul_dualPoissonMatrix ζ α₀ β₀ α₁ β₁ hq₀ hq₁ hden
  dsimp only at hJ
  calc dualPoissonBracket ζ (f ∘ φ) (g ∘ φ) q
      = dotProduct (Jφᵀ *ᵥ grad4D f (φ q))
          (dualPoissonMatrix ζ q *ᵥ (Jφᵀ *ᵥ grad4D g (φ q))) := by
        rw [dualPoissonBracket_apply, hgrad f hf, hgrad g hg]
    _ = dotProduct (grad4D f (φ q) ᵥ* Jφ)
          (dualPoissonMatrix ζ q *ᵥ (Jφᵀ *ᵥ grad4D g (φ q))) := by
        rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    _ = dotProduct (grad4D f (φ q))
          (Jφ *ᵥ (dualPoissonMatrix ζ q *ᵥ (Jφᵀ *ᵥ grad4D g (φ q)))) := by
        rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct (grad4D f (φ q))
          ((Jφ * dualPoissonMatrix ζ q * Jφᵀ) *ᵥ grad4D g (φ q)) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dualPoissonBracket ζ f g (φ q) := by
        rw [hJ, ← dualPoissonBracket_apply]

end Papers.arxiv_2409_00406

end
