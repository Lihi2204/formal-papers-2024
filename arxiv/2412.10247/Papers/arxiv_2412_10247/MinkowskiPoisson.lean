module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Basilio, V. G. Kupriyanov, M. A.
   Kurkov, "Charged Particle in Lie-Poisson Electrodynamics", arXiv:2412.10247 (v1),
   https://arxiv.org/abs/2412.10247. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minkowski Metric, Lie-Algebra Structure Constants, and Lie-Poisson Phase Space

Foundational definitions and identities for Lie-Poisson electrodynamics in `n`-dimensional
Minkowski spacetime (`arXiv:2412.10247v1`, Sections 1 and 2a–2b):

- The mostly-minus Minkowski metric `η = diag(+1, -1, ..., -1)` and index raising/lowering.
- Lie-algebra structure constants `C^μν_σ`, the Lie-Poisson bivector `Θ^μν(x) = C^μν_σ x^σ`,
  and the adjoint matrix `p̂^μ_ν = C^σμ_ν p_σ`.
- Partial coordinate derivatives `partialCoord` (`∂_μ`), the commutative phase-space Poisson
  bracket `{F, G}_0`, and the Lie-Poisson phase-space bracket `{F, G}` defined by `(C, γ)`.
- Equivalence of the Jacobi identity on coordinate functions with the Lie-algebra Jacobi
  identity for `C` and the first master equation for `γ`.
- The commutative relativistic charged-particle Hamiltonian `H_0 = π^0_μ π^{0μ} - m^2`,
  equations of motion, and `U(1)` gauge invariance.

## Main declarations

- `Papers.arxiv_2412_10247.minkowskiDiag`
- `Papers.arxiv_2412_10247.minkowskiMetric`
- `Papers.arxiv_2412_10247.raiseIndex`
- `Papers.arxiv_2412_10247.lowerIndex`
- `Papers.arxiv_2412_10247.LieStructureConstants`
- `Papers.arxiv_2412_10247.LieStructureConstants.poissonBivector`
- `Papers.arxiv_2412_10247.LieStructureConstants.adMatrix`
- `Papers.arxiv_2412_10247.partialCoord`
- `Papers.arxiv_2412_10247.commPoissonBracket`
- `Papers.arxiv_2412_10247.liePoissonBracket`
- `Papers.arxiv_2412_10247.SatisfiesFirstMasterEq`
- `Papers.arxiv_2412_10247.SatisfiesSecondMasterEq`
- `Papers.arxiv_2412_10247.leviCivita3`
- `Papers.arxiv_2412_10247.commMomentum`
- `Papers.arxiv_2412_10247.commHamiltonian`
- `Papers.arxiv_2412_10247.commHamiltonian_eom`
- `Papers.arxiv_2412_10247.commMomentum_gauge_invariant`

## Source correspondence

- `MQ_01d++.tex`:
  - Eq. `\eqref{pbMdef}`–`\eqref{lpn}` (lines 493–508): Poisson bivector `Θ^μν(x) = C^μν_σ x^σ`.
  - Eq. (2.1) (line 524): Minkowski metric `η_{μν} = diag(+1, -1, ..., -1)`.
  - Eqs. `\eqref{commutaction}`–`\eqref{U1alg}` (lines 541–571): commutative Hamiltonian `H_0`,
    gauge-invariant momentum `π^0_μ = p_μ - A_μ`, equations of motion, and `U(1)` invariance.
  - Eqs. `\eqref{firstmaster}`, `\eqref{commutatorsNComm}`, `\eqref{firsuniv}` (lines 591–624):
    first master equation, deformed phase-space Poisson brackets, and `p̂^μ_ν = C^σμ_ν p_σ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_10247

/-! ### Minkowski metric and index operations -/

/-- Diagonal entries of the mostly-minus `n`-dimensional Minkowski metric:
`+1` at index `0` and `-1` at all spatial indices `i ≠ 0`. -/
def minkowskiDiag {n : ℕ} (i : Fin n) : ℝ :=
  if i.val = 0 then 1 else -1

@[simp]
theorem minkowskiDiag_zero {n : ℕ} [NeZero n] : minkowskiDiag (0 : Fin n) = 1 := by
  simp [minkowskiDiag]

@[simp]
theorem minkowskiDiag_of_ne_zero {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    minkowskiDiag i = -1 := by
  have hval : i.val ≠ 0 := fun h ↦ hi (Fin.ext (h.trans (Fin.val_zero n).symm))
  simp [minkowskiDiag, hval]

@[simp]
theorem minkowskiDiag_mul_self {n : ℕ} (i : Fin n) :
    minkowskiDiag i * minkowskiDiag i = 1 := by
  by_cases h : i.val = 0 <;> simp [minkowskiDiag, h]

@[simp]
theorem minkowskiDiag_sq {n : ℕ} (i : Fin n) :
    minkowskiDiag i ^ 2 = 1 := by
  rw [sq, minkowskiDiag_mul_self]

/-- The `n × n` Minkowski metric matrix `η_{μν} = diag(+1, -1, ..., -1)`. -/
def minkowskiMetric (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal minkowskiDiag

@[simp]
theorem minkowskiMetric_apply {n : ℕ} (μ ν : Fin n) :
    minkowskiMetric n μ ν = if μ = ν then minkowskiDiag μ else 0 := by
  simp [minkowskiMetric, Matrix.diagonal_apply]

theorem minkowskiMetric_transpose (n : ℕ) :
    (minkowskiMetric n).transpose = minkowskiMetric n := by
  simp [minkowskiMetric]

theorem minkowskiMetric_mul_self (n : ℕ) :
    minkowskiMetric n * minkowskiMetric n = 1 := by
  ext μ ν
  by_cases h : μ = ν
  · subst h
    simp [minkowskiMetric]
  · simp [minkowskiMetric, h]

/-- Raise a covariant index `v_μ` using `η^{μν}`: `v^μ = η^{μν} v_ν`. -/
def raiseIndex {n : ℕ} (v : Fin n → ℝ) (μ : Fin n) : ℝ :=
  minkowskiDiag μ * v μ

/-- Lower a contravariant index `v^μ` using `η_{μν}`: `v_μ = η_{μν} v^ν`. -/
def lowerIndex {n : ℕ} (v : Fin n → ℝ) (μ : Fin n) : ℝ :=
  minkowskiDiag μ * v μ

@[simp]
theorem raiseIndex_apply {n : ℕ} (v : Fin n → ℝ) (μ : Fin n) :
    raiseIndex v μ = minkowskiDiag μ * v μ := rfl

@[simp]
theorem lowerIndex_apply {n : ℕ} (v : Fin n → ℝ) (μ : Fin n) :
    lowerIndex v μ = minkowskiDiag μ * v μ := rfl

@[simp]
theorem raiseIndex_lowerIndex {n : ℕ} (v : Fin n → ℝ) :
    raiseIndex (lowerIndex v) = v := by
  ext μ
  simp [raiseIndex, lowerIndex, ← mul_assoc]

@[simp]
theorem lowerIndex_raiseIndex {n : ℕ} (v : Fin n → ℝ) :
    lowerIndex (raiseIndex v) = v := by
  ext μ
  simp [raiseIndex, lowerIndex, ← mul_assoc]

/-- Minkowski inner product `η^{μν} u_μ v_ν = ∑_μ η_{μμ} u_μ v_μ`. -/
def minkowskiInner {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ μ : Fin n, minkowskiDiag μ * u μ * v μ

theorem minkowskiInner_def {n : ℕ} (u v : Fin n → ℝ) :
    minkowskiInner u v = ∑ μ : Fin n, minkowskiDiag μ * u μ * v μ := rfl

theorem minkowskiInner_comm {n : ℕ} (u v : Fin n → ℝ) :
    minkowskiInner u v = minkowskiInner v u := by
  simp only [minkowskiInner]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

theorem minkowskiInner_self_eq_sum {n : ℕ} (v : Fin n → ℝ) :
    minkowskiInner v v = ∑ μ : Fin n, minkowskiDiag μ * v μ ^ 2 := by
  simp only [minkowskiInner, sq]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-! ### Lie-algebra structure constants, Poisson bivector, and adjoint matrix -/

/-- Structure constants `C^{μν}_σ` of an `n`-dimensional real Lie algebra, skew-symmetric in the
upper indices `(μ, ν)` and satisfying the Jacobi identity. -/
@[ext]
structure LieStructureConstants (n : ℕ) where
  /-- The structure constant tensor `C^{μν}_σ`. -/
  c : Fin n → Fin n → Fin n → ℝ
  /-- Antisymmetry `C^{μν}_σ = -C^{νμ}_σ`. -/
  antisymm : ∀ μ ν σ : Fin n, c μ ν σ = -c ν μ σ
  /-- Jacobi identity `∑_σ (C^{μν}_σ C^{σρ}_λ + C^{νρ}_σ C^{σμ}_λ + C^{ρμ}_σ C^{σν}_λ) = 0`. -/
  jacobi : ∀ μ ν ρ lam : Fin n,
    ∑ σ : Fin n, (c μ ν σ * c σ ρ lam + c ν ρ σ * c σ μ lam + c ρ μ σ * c σ ν lam) = 0

namespace LieStructureConstants

@[simp]
theorem self_eq_zero {n : ℕ} (C : LieStructureConstants n) (μ σ : Fin n) :
    C.c μ μ σ = 0 := by
  have h := C.antisymm μ μ σ
  linarith

/-- The zero (commutative) Lie structure constants `C^{μν}_σ = 0`. -/
def zero (n : ℕ) : LieStructureConstants n where
  c _ _ _ := 0
  antisymm _ _ _ := by simp
  jacobi _ _ _ _ := by simp

@[simp]
theorem zero_c {n : ℕ} (μ ν σ : Fin n) : (zero n).c μ ν σ = 0 := rfl

/-- Linear Lie-Poisson bivector `Θ^{μν}(x) = C^{μν}_σ x^σ` on `ℝ^n`. -/
def poissonBivector {n : ℕ} (C : LieStructureConstants n) (x : Fin n → ℝ)
    (μ ν : Fin n) : ℝ :=
  ∑ σ : Fin n, C.c μ ν σ * x σ

theorem poissonBivector_def {n : ℕ} (C : LieStructureConstants n) (x : Fin n → ℝ)
    (μ ν : Fin n) :
    C.poissonBivector x μ ν = ∑ σ : Fin n, C.c μ ν σ * x σ := rfl

theorem poissonBivector_antisymm {n : ℕ} (C : LieStructureConstants n) (x : Fin n → ℝ)
    (μ ν : Fin n) :
    C.poissonBivector x μ ν = -C.poissonBivector x ν μ := by
  simp only [poissonBivector, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [C.antisymm μ ν σ]
  ring

@[simp]
theorem poissonBivector_self {n : ℕ} (C : LieStructureConstants n) (x : Fin n → ℝ)
    (μ : Fin n) :
    C.poissonBivector x μ μ = 0 := by
  simp [poissonBivector]

@[simp]
theorem poissonBivector_zero_structure {n : ℕ} (x : Fin n → ℝ) (μ ν : Fin n) :
    (zero n).poissonBivector x μ ν = 0 := by
  simp [poissonBivector]

/-- The `n × n` adjoint matrix `(p̂)^μ_ν = C^{σμ}_ν p_σ` associated to a covector `p_σ`. -/
def adMatrix {n : ℕ} (C : LieStructureConstants n) (p : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun μ ν ↦ ∑ σ : Fin n, C.c σ μ ν * p σ

@[simp]
theorem adMatrix_apply {n : ℕ} (C : LieStructureConstants n) (p : Fin n → ℝ)
    (μ ν : Fin n) :
    C.adMatrix p μ ν = ∑ σ : Fin n, C.c σ μ ν * p σ := rfl

@[simp]
theorem adMatrix_zero {n : ℕ} (C : LieStructureConstants n) :
    C.adMatrix 0 = 0 := by
  ext μ ν
  simp [adMatrix]

@[simp]
theorem adMatrix_zero_structure {n : ℕ} (p : Fin n → ℝ) :
    (zero n).adMatrix p = 0 := by
  ext μ ν
  simp [adMatrix]

theorem adMatrix_smul {n : ℕ} (C : LieStructureConstants n) (a : ℝ) (p : Fin n → ℝ) :
    C.adMatrix (a • p) = a • C.adMatrix p := by
  ext μ ν
  simp only [adMatrix_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

theorem adMatrix_add {n : ℕ} (C : LieStructureConstants n) (p q : Fin n → ℝ) :
    C.adMatrix (p + q) = C.adMatrix p + C.adMatrix q := by
  ext μ ν
  simp only [adMatrix_apply, Pi.add_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

end LieStructureConstants

/-! ### Partial derivatives and phase-space Poisson brackets -/

/-- Directional partial derivative `∂_μ f(x) = D f(x)(e_μ)` of a scalar function
`f : (Fin n → ℝ) → ℝ`. -/
noncomputable def partialCoord {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single μ 1)

theorem partialCoord_def {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialCoord μ f x = fderiv ℝ f x (Pi.single μ 1) := rfl

@[simp]
theorem partialCoord_const {n : ℕ} (μ : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partialCoord μ (fun _ ↦ c) x = 0 := by
  simp [partialCoord]

@[simp]
theorem partialCoord_proj {n : ℕ} [DecidableEq (Fin n)] (μ ν : Fin n) (x : Fin n → ℝ) :
    partialCoord μ (fun y : Fin n → ℝ ↦ y ν) x = if ν = μ then 1 else 0 := by
  have hproj : (fun y : Fin n → ℝ ↦ y ν) =
      ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ν) := rfl
  rw [partialCoord_def, hproj, ContinuousLinearMap.fderiv]
  simp [Pi.single_apply]

theorem partialCoord_neg {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialCoord μ (fun y ↦ -f y) x = -partialCoord μ f x := by
  have hneg : (fun y ↦ -f y) = -f := rfl
  simp [partialCoord_def, hneg, fderiv_neg]

theorem partialCoord_add {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialCoord μ (fun y ↦ f y + g y) x = partialCoord μ f x + partialCoord μ g x := by
  have hadd : (fun y ↦ f y + g y) = f + g := rfl
  simp [partialCoord_def, hadd, fderiv_add hf hg]

theorem partialCoord_sub {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialCoord μ (fun y ↦ f y - g y) x = partialCoord μ f x - partialCoord μ g x := by
  have hsub : (fun y ↦ f y - g y) = f - g := rfl
  simp [partialCoord_def, hsub, fderiv_sub hf hg]

theorem partialCoord_smul {n : ℕ} (μ : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    partialCoord μ (fun y ↦ c * f y) x = c * partialCoord μ f x := by
  simp [partialCoord_def, fderiv_const_mul hf c]

theorem partialCoord_mul {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialCoord μ (fun y ↦ f y * g y) x =
      partialCoord μ f x * g x + f x * partialCoord μ g x := by
  have hmul : (fun y ↦ f y * g y) = f * g := rfl
  simp only [partialCoord_def, hmul, fderiv_mul hf hg, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Canonical commutative phase-space Poisson bracket `{F, G}_0(x, p)` for
`F, G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ`:
`{F, G}_0 = ∑_μ (∂_{x^μ} F · ∂_{p_μ} G - ∂_{p_μ} F · ∂_{x^μ} G)`. -/
noncomputable def commPoissonBracket {n : ℕ}
    (F G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (x p : Fin n → ℝ) : ℝ :=
  ∑ μ : Fin n,
    (partialCoord μ (fun y ↦ F (y, p)) x * partialCoord μ (fun q ↦ G (x, q)) p -
     partialCoord μ (fun q ↦ F (x, q)) p * partialCoord μ (fun y ↦ G (y, p)) x)

theorem commPoissonBracket_def {n : ℕ}
    (F G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (x p : Fin n → ℝ) :
    commPoissonBracket F G x p =
      ∑ μ : Fin n,
        (partialCoord μ (fun y ↦ F (y, p)) x * partialCoord μ (fun q ↦ G (x, q)) p -
         partialCoord μ (fun q ↦ F (x, q)) p * partialCoord μ (fun y ↦ G (y, p)) x) := rfl

theorem commPoissonBracket_antisymm {n : ℕ}
    (F G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (x p : Fin n → ℝ) :
    commPoissonBracket F G x p = -commPoissonBracket G F x p := by
  simp only [commPoissonBracket, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

@[simp]
theorem commPoissonBracket_coord_xx {n : ℕ} (μ ν : Fin n) (x p : Fin n → ℝ) :
    commPoissonBracket (fun z ↦ z.1 μ) (fun z ↦ z.1 ν) x p = 0 := by
  classical
  simp [commPoissonBracket]

@[simp]
theorem commPoissonBracket_coord_pp {n : ℕ} (μ ν : Fin n) (x p : Fin n → ℝ) :
    commPoissonBracket (fun z ↦ z.2 μ) (fun z ↦ z.2 ν) x p = 0 := by
  classical
  simp [commPoissonBracket]

@[simp]
theorem commPoissonBracket_coord_xp {n : ℕ} [DecidableEq (Fin n)] (μ ν : Fin n)
    (x p : Fin n → ℝ) :
    commPoissonBracket (fun z ↦ z.1 μ) (fun z ↦ z.2 ν) x p = if μ = ν then 1 else 0 := by
  simp only [commPoissonBracket, partialCoord_proj, partialCoord_const, mul_zero, sub_zero]
  by_cases h : μ = ν
  · subst h
    simp
  · have h' : ∀ a ∈ (Finset.univ : Finset (Fin n)),
        (if μ = a then (1 : ℝ) else 0) * (if ν = a then 1 else 0) = 0 := by
      intro a _
      split_ifs with h1 h2
      · exact False.elim (h (h1.trans h2.symm))
      · ring
      · ring
      · ring
    rw [Finset.sum_eq_zero h']
    simp [h]

/-- Deformed Lie-Poisson phase-space bracket `{F, G}(x, p)` determined by structure constants
`C^{μν}_σ` and momentum-dependent matrix `γ^μ_ν(p)`:
`{F, G} = Θ^{μν}(x) ∂_{x^μ} F ∂_{x^ν} G + γ^μ_ν(p) (∂_{x^μ} F ∂_{p_ν} G - ∂_{x^μ} G ∂_{p_ν} F)`. -/
noncomputable def liePoissonBracket {n : ℕ} (C : LieStructureConstants n)
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (F G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (x p : Fin n → ℝ) : ℝ :=
  (∑ μ : Fin n, ∑ ν : Fin n,
      C.poissonBivector x μ ν *
        partialCoord μ (fun y ↦ F (y, p)) x * partialCoord ν (fun y ↦ G (y, p)) x) +
  (∑ μ : Fin n, ∑ ν : Fin n,
      γ p μ ν *
        (partialCoord μ (fun y ↦ F (y, p)) x * partialCoord ν (fun q ↦ G (x, q)) p -
         partialCoord μ (fun y ↦ G (y, p)) x * partialCoord ν (fun q ↦ F (x, q)) p))

theorem liePoissonBracket_def {n : ℕ} (C : LieStructureConstants n)
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (F G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (x p : Fin n → ℝ) :
    liePoissonBracket C γ F G x p =
      (∑ μ : Fin n, ∑ ν : Fin n,
          C.poissonBivector x μ ν *
            partialCoord μ (fun y ↦ F (y, p)) x * partialCoord ν (fun y ↦ G (y, p)) x) +
      (∑ μ : Fin n, ∑ ν : Fin n,
          γ p μ ν *
            (partialCoord μ (fun y ↦ F (y, p)) x * partialCoord ν (fun q ↦ G (x, q)) p -
             partialCoord μ (fun y ↦ G (y, p)) x * partialCoord ν (fun q ↦ F (x, q)) p)) := rfl

theorem liePoissonBracket_antisymm {n : ℕ} (C : LieStructureConstants n)
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (F G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (x p : Fin n → ℝ) :
    liePoissonBracket C γ F G x p = -liePoissonBracket C γ G F x p := by
  simp only [liePoissonBracket]
  have h1 : (∑ μ : Fin n, ∑ ν : Fin n,
      C.poissonBivector x μ ν *
        partialCoord μ (fun y ↦ F (y, p)) x * partialCoord ν (fun y ↦ G (y, p)) x) =
      -(∑ μ : Fin n, ∑ ν : Fin n,
        C.poissonBivector x μ ν *
          partialCoord μ (fun y ↦ G (y, p)) x * partialCoord ν (fun y ↦ F (y, p)) x) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [C.poissonBivector_antisymm x ν μ]
    ring
  have h2 : (∑ μ : Fin n, ∑ ν : Fin n,
      γ p μ ν *
        (partialCoord μ (fun y ↦ F (y, p)) x * partialCoord ν (fun q ↦ G (x, q)) p -
         partialCoord μ (fun y ↦ G (y, p)) x * partialCoord ν (fun q ↦ F (x, q)) p)) =
      -(∑ μ : Fin n, ∑ ν : Fin n,
        γ p μ ν *
          (partialCoord μ (fun y ↦ G (y, p)) x * partialCoord ν (fun q ↦ F (x, q)) p -
           partialCoord μ (fun y ↦ F (y, p)) x * partialCoord ν (fun q ↦ G (x, q)) p)) := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    ring
  rw [h1, h2]
  ring

@[simp]
theorem liePoissonBracket_coord_xx {n : ℕ} (C : LieStructureConstants n)
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (μ ν : Fin n) (x p : Fin n → ℝ) :
    liePoissonBracket C γ (fun z ↦ z.1 μ) (fun z ↦ z.1 ν) x p = C.poissonBivector x μ ν := by
  classical
  simp only [liePoissonBracket, partialCoord_proj, partialCoord_const, mul_zero,
    Finset.sum_const_zero, add_zero, sub_zero]
  rw [Finset.sum_eq_single μ]
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro hν
      exact False.elim (hν (Finset.mem_univ ν))
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [ha.symm]
  · intro hμ
    exact False.elim (hμ (Finset.mem_univ μ))

@[simp]
theorem liePoissonBracket_coord_xp {n : ℕ} (C : LieStructureConstants n)
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (μ ν : Fin n) (x p : Fin n → ℝ) :
    liePoissonBracket C γ (fun z ↦ z.1 μ) (fun z ↦ z.2 ν) x p = γ p μ ν := by
  classical
  simp only [liePoissonBracket, partialCoord_proj, partialCoord_const, mul_zero,
    Finset.sum_const_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single μ]
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro hν
      exact False.elim (hν (Finset.mem_univ ν))
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [ha.symm]
  · intro hμ
    exact False.elim (hμ (Finset.mem_univ μ))

@[simp]
theorem liePoissonBracket_coord_pp {n : ℕ} (C : LieStructureConstants n)
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (μ ν : Fin n) (x p : Fin n → ℝ) :
    liePoissonBracket C γ (fun z ↦ z.2 μ) (fun z ↦ z.2 ν) x p = 0 := by
  classical
  simp [liePoissonBracket]

theorem liePoissonBracket_zero_eq_comm {n : ℕ}
    (F G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (x p : Fin n → ℝ) :
    liePoissonBracket (LieStructureConstants.zero n) (fun _ ↦ 1) F G x p =
      commPoissonBracket F G x p := by
  classical
  simp only [liePoissonBracket, LieStructureConstants.poissonBivector_zero_structure,
    zero_mul, Finset.sum_const_zero, zero_add, commPoissonBracket, Matrix.one_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_eq_single μ]
  · simp [mul_comm]
  · intro ν _ hν
    simp [hν.symm]
  · intro hμ
    exact False.elim (hμ (Finset.mem_univ μ))

/-! ### First master equation and Jacobi identity on coordinates -/

/-- First master equation (Eq. `\eqref{firstmaster}`):
`∑_μ (γ^ν_μ(p) ∂^μ_p γ^ξ_λ(p) - γ^ξ_μ(p) ∂^μ_p γ^ν_λ(p)) - ∑_μ γ^μ_λ(p) C^{νξ}_μ = 0`. -/
def SatisfiesFirstMasterEq {n : ℕ} (C : LieStructureConstants n)
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (p : Fin n → ℝ) (ν ξ lam : Fin n),
    (∑ μ : Fin n,
      (γ p ν μ * partialCoord μ (fun q ↦ γ q ξ lam) p -
       γ p ξ μ * partialCoord μ (fun q ↦ γ q ν lam) p)) -
    (∑ μ : Fin n, γ p μ lam * C.c ν ξ μ) = 0

/-- Second master equation (Eq. `\eqref{secondmaster}`):
`∑_σ (γ^ν_σ(p) ∂^σ_p ρ^μ_α(p) + ρ^σ_α(p) ∂^μ_p γ^ν_σ(p)) = 0`. -/
def SatisfiesSecondMasterEq {n : ℕ}
    (γ ρ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (p : Fin n → ℝ) (ν μ alpha : Fin n),
    (∑ σ : Fin n, γ p ν σ * partialCoord σ (fun q ↦ ρ q μ alpha) p) +
    (∑ σ : Fin n, ρ p σ alpha * partialCoord μ (fun q ↦ γ q ν σ) p) = 0

/-- Totally antisymmetric 3D Levi-Civita symbol `ε^{klm}` with `ε^{012} = +1`. -/
def leviCivita3 (k l m : Fin 3) : ℝ :=
  if (k = 0 ∧ l = 1 ∧ m = 2) ∨ (k = 1 ∧ l = 2 ∧ m = 0) ∨ (k = 2 ∧ l = 0 ∧ m = 1) then 1
  else if (k = 0 ∧ l = 2 ∧ m = 1) ∨ (k = 2 ∧ l = 1 ∧ m = 0) ∨ (k = 1 ∧ l = 0 ∧ m = 2) then -1
  else 0

/-- The cyclic Jacobi sum on two position coordinates `x^ν, x^ξ` and one momentum coordinate
`p_lam` vanishes identically for all `(x, p)` if and only if `γ` satisfies the first master
equation. -/
theorem jacobi_xxp_iff_firstMasterEq {n : ℕ} (C : LieStructureConstants n)
    (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    (∀ (x p : Fin n → ℝ) (ν ξ lam : Fin n),
      liePoissonBracket C γ (fun z ↦ z.1 ν)
        (fun z ↦ liePoissonBracket C γ (fun w ↦ w.1 ξ) (fun w ↦ w.2 lam) z.1 z.2) x p +
      liePoissonBracket C γ (fun z ↦ z.1 ξ)
        (fun z ↦ liePoissonBracket C γ (fun w ↦ w.2 lam) (fun w ↦ w.1 ν) z.1 z.2) x p +
      liePoissonBracket C γ (fun z ↦ z.2 lam)
        (fun z ↦ liePoissonBracket C γ (fun w ↦ w.1 ν) (fun w ↦ w.1 ξ) z.1 z.2) x p = 0) ↔
    SatisfiesFirstMasterEq C γ := by
  classical
  have h1 : ∀ (x p : Fin n → ℝ) (ν ξ lam : Fin n),
      liePoissonBracket C γ (fun z ↦ z.1 ν)
        (fun z ↦ liePoissonBracket C γ (fun w ↦ w.1 ξ) (fun w ↦ w.2 lam) z.1 z.2) x p =
      ∑ μ : Fin n, γ p ν μ * partialCoord μ (fun q ↦ γ q ξ lam) p := by
    intro x p ν ξ lam
    have hxp : (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
          liePoissonBracket C γ (fun w ↦ w.1 ξ) (fun w ↦ w.2 lam) z.1 z.2) =
        (fun z ↦ γ z.2 ξ lam) := by
      ext z
      exact liePoissonBracket_coord_xp C γ ξ lam z.1 z.2
    rw [hxp]
    simp only [liePoissonBracket, partialCoord_proj, partialCoord_const, mul_zero,
      sub_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha.symm]
    · intro hν
      exact False.elim (hν (Finset.mem_univ ν))
  have h2 : ∀ (x p : Fin n → ℝ) (ν ξ lam : Fin n),
      liePoissonBracket C γ (fun z ↦ z.1 ξ)
        (fun z ↦ liePoissonBracket C γ (fun w ↦ w.2 lam) (fun w ↦ w.1 ν) z.1 z.2) x p =
      -(∑ μ : Fin n, γ p ξ μ * partialCoord μ (fun q ↦ γ q ν lam) p) := by
    intro x p ν ξ lam
    have hanti : (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
          liePoissonBracket C γ (fun w ↦ w.2 lam) (fun w ↦ w.1 ν) z.1 z.2) =
        (fun z ↦ -γ z.2 ν lam) := by
      ext z
      rw [liePoissonBracket_antisymm, liePoissonBracket_coord_xp]
    rw [hanti]
    simp only [liePoissonBracket, partialCoord_proj, partialCoord_const, mul_zero,
      sub_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single ξ]
    · simp only [↓reduceIte, one_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [partialCoord_neg]
      ring
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha.symm]
    · intro hξ
      exact False.elim (hξ (Finset.mem_univ ξ))
  have h3 : ∀ (x p : Fin n → ℝ) (ν ξ lam : Fin n),
      liePoissonBracket C γ (fun z ↦ z.2 lam)
        (fun z ↦ liePoissonBracket C γ (fun w ↦ w.1 ν) (fun w ↦ w.1 ξ) z.1 z.2) x p =
      -(∑ μ : Fin n, γ p μ lam * C.c ν ξ μ) := by
    intro x p ν ξ lam
    have hxx : (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
          liePoissonBracket C γ (fun w ↦ w.1 ν) (fun w ↦ w.1 ξ) z.1 z.2) =
        (fun z ↦ C.poissonBivector z.1 ν ξ) := by
      ext z
      exact liePoissonBracket_coord_xx C γ ν ξ z.1 z.2
    rw [hxx]
    simp only [liePoissonBracket, partialCoord_proj, partialCoord_const, mul_zero,
      zero_sub]
    have hp : ∀ μ : Fin n, partialCoord μ (fun y ↦ C.poissonBivector y ν ξ) x = C.c ν ξ μ := by
      intro μ
      simp only [LieStructureConstants.poissonBivector, partialCoord_def]
      have hlin : (fun y : Fin n → ℝ ↦ ∑ σ : Fin n, C.c ν ξ σ * y σ) =
          ⇑(∑ σ : Fin n, C.c ν ξ σ •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) σ)) := by
        ext y
        simp
      rw [hlin, ContinuousLinearMap.fderiv]
      simp [Pi.single_apply]
    simp only [hp, zero_mul, Finset.sum_const_zero, zero_add]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_eq_single lam]
    · simp [mul_comm]
    · intro b _ hb
      simp [hb.symm]
    · intro hlam
      exact False.elim (hlam (Finset.mem_univ lam))
  simp only [h1, h2, h3, SatisfiesFirstMasterEq]
  constructor
  · intro h p ν ξ lam
    have hp0 := h 0 p ν ξ lam
    have hsplit : (∑ μ : Fin n,
        (γ p ν μ * partialCoord μ (fun q ↦ γ q ξ lam) p -
         γ p ξ μ * partialCoord μ (fun q ↦ γ q ν lam) p)) =
        (∑ μ : Fin n, γ p ν μ * partialCoord μ (fun q ↦ γ q ξ lam) p) -
        (∑ μ : Fin n, γ p ξ μ * partialCoord μ (fun q ↦ γ q ν lam) p) :=
      Finset.sum_sub_distrib (fun μ ↦ γ p ν μ * partialCoord μ (fun q ↦ γ q ξ lam) p)
        (fun μ ↦ γ p ξ μ * partialCoord μ (fun q ↦ γ q ν lam) p)
    linarith
  · intro h x p ν ξ lam
    have hp0 := h p ν ξ lam
    have hsplit : (∑ μ : Fin n,
        (γ p ν μ * partialCoord μ (fun q ↦ γ q ξ lam) p -
         γ p ξ μ * partialCoord μ (fun q ↦ γ q ν lam) p)) =
        (∑ μ : Fin n, γ p ν μ * partialCoord μ (fun q ↦ γ q ξ lam) p) -
        (∑ μ : Fin n, γ p ξ μ * partialCoord μ (fun q ↦ γ q ν lam) p) :=
      Finset.sum_sub_distrib (fun μ ↦ γ p ν μ * partialCoord μ (fun q ↦ γ q ξ lam) p)
        (fun μ ↦ γ p ξ μ * partialCoord μ (fun q ↦ γ q ν lam) p)
    linarith

/-! ### Commutative charged-particle dynamics and U(1) gauge invariance -/

/-- Commutative gauge-invariant momentum `π^0_μ(x, p) = p_μ - A_μ(x)` (Eq. `\eqref{pi0def}`). -/
def commMomentum {n : ℕ} (A : (Fin n → ℝ) → Fin n → ℝ)
    (x p : Fin n → ℝ) (μ : Fin n) : ℝ :=
  p μ - A x μ

@[simp]
theorem commMomentum_apply {n : ℕ} (A : (Fin n → ℝ) → Fin n → ℝ)
    (x p : Fin n → ℝ) (μ : Fin n) :
    commMomentum A x p μ = p μ - A x μ := rfl

/-- Commutative relativistic mass-shell Hamiltonian
`H_0(x, p) = η^{μν} π^0_μ π^0_ν - m^2` (Eq. `\eqref{pi0def}`). -/
def commHamiltonian {n : ℕ} (A : (Fin n → ℝ) → Fin n → ℝ) (m : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  minkowskiInner (commMomentum A z.1 z.2) (commMomentum A z.1 z.2) - m ^ 2

theorem commHamiltonian_def {n : ℕ} (A : (Fin n → ℝ) → Fin n → ℝ) (m : ℝ)
    (x p : Fin n → ℝ) :
    commHamiltonian A m (x, p) =
      (∑ μ : Fin n, minkowskiDiag μ * (p μ - A x μ) ^ 2) - m ^ 2 := by
  simp [commHamiltonian, minkowskiInner_self_eq_sum, commMomentum]

/-- Commutative Hamiltonian equations of motion (Eq. `\eqref{eomP0}`):
`{x^μ, H_0}_0 = 2 η^{μν} π^0_ν` and `{p_μ, H_0}_0 = 2 (∂_μ A_ν) η^{νσ} π^0_σ`. -/
theorem commHamiltonian_eom {n : ℕ} {A : (Fin n → ℝ) → Fin n → ℝ} (m : ℝ)
    {x p : Fin n → ℝ} (hA : DifferentiableAt ℝ A x) :
    (∀ μ : Fin n,
      commPoissonBracket (fun z ↦ z.1 μ) (commHamiltonian A m) x p =
        2 * raiseIndex (commMomentum A x p) μ) ∧
    (∀ μ : Fin n,
      commPoissonBracket (fun z ↦ z.2 μ) (commHamiltonian A m) x p =
        2 * ∑ ν : Fin n, partialCoord μ (fun y ↦ A y ν) x * raiseIndex (commMomentum A x p) ν) := by
  classical
  have hA_comp : ∀ ν : Fin n, DifferentiableAt ℝ (fun y ↦ A y ν) x := fun ν ↦
    (differentiableAt_pi.mp hA) ν
  have hid_comp : ∀ (q : Fin n → ℝ) (σ : Fin n),
      DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ w σ) q := fun q σ ↦
    (differentiableAt_pi.mp (differentiableAt_id : DifferentiableAt ℝ id q)) σ
  have hsq_diff : ∀ {g : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ},
      DifferentiableAt ℝ g y → DifferentiableAt ℝ (fun z ↦ g z ^ 2) y := by
    intro g y hg
    simpa only [sq] using DifferentiableAt.fun_mul hg hg
  constructor
  · intro μ
    simp only [commPoissonBracket, partialCoord_proj, partialCoord_const]
    rw [Finset.sum_eq_single μ]
    · simp only [↓reduceIte, one_mul, zero_mul, sub_zero, raiseIndex_apply, commMomentum_apply]
      have hterm : ∀ σ : Fin n,
          DifferentiableAt ℝ (fun q : Fin n → ℝ ↦ minkowskiDiag σ * (q σ - A x σ) ^ 2) p := by
        intro σ
        exact (hsq_diff ((hid_comp p σ).sub (differentiableAt_const _))).const_mul _
      have hsum_diff : DifferentiableAt ℝ
          (fun q : Fin n → ℝ ↦ ∑ σ : Fin n, minkowskiDiag σ * (q σ - A x σ) ^ 2) p :=
        DifferentiableAt.fun_sum fun σ _ ↦ hterm σ
      have heq_fun : (fun q ↦ commHamiltonian A m (x, q)) =
          (fun q ↦ (∑ σ : Fin n, minkowskiDiag σ * (q σ - A x σ) ^ 2) - m ^ 2) := by
        ext q
        exact commHamiltonian_def A m x q
      rw [heq_fun, partialCoord_sub μ hsum_diff (differentiableAt_const _), partialCoord_const,
        sub_zero]
      have hsum : partialCoord μ
          (fun q : Fin n → ℝ ↦ ∑ σ : Fin n, minkowskiDiag σ * (q σ - A x σ) ^ 2) p =
          ∑ σ : Fin n, partialCoord μ (fun q ↦ minkowskiDiag σ * (q σ - A x σ) ^ 2) p := by
        simp only [partialCoord_def, fderiv_fun_sum (fun σ _ ↦ hterm σ),
          FunLike.coe_sum, Finset.sum_apply]
      rw [hsum, Finset.sum_eq_single μ]
      · have hlin : DifferentiableAt ℝ (fun q : Fin n → ℝ ↦ q μ - A x μ) p :=
          (hid_comp p μ).sub (differentiableAt_const _)
        rw [partialCoord_smul μ _ (hsq_diff hlin)]
        simp only [sq]
        rw [partialCoord_mul μ hlin hlin,
          partialCoord_sub μ (hid_comp p μ) (differentiableAt_const _),
          partialCoord_proj, partialCoord_const]
        simp only [↓reduceIte, sub_zero]
        ring
      · intro σ _ hσ
        have hlin : DifferentiableAt ℝ (fun q : Fin n → ℝ ↦ q σ - A x σ) p :=
          (hid_comp p σ).sub (differentiableAt_const _)
        rw [partialCoord_smul μ _ (hsq_diff hlin)]
        simp only [sq]
        rw [partialCoord_mul μ hlin hlin,
          partialCoord_sub μ (hid_comp p σ) (differentiableAt_const _),
          partialCoord_proj, partialCoord_const]
        simp only [hσ, ↓reduceIte]
        ring
      · intro hμ
        exact False.elim (hμ (Finset.mem_univ μ))
    · intro ν _ hν
      simp [hν.symm]
    · intro hμ
      exact False.elim (hμ (Finset.mem_univ μ))
  · intro μ
    simp only [commPoissonBracket, partialCoord_proj, partialCoord_const]
    rw [Finset.sum_eq_single μ]
    · simp only [↓reduceIte, zero_mul, one_mul, zero_sub, raiseIndex_apply, commMomentum_apply]
      have hterm : ∀ σ : Fin n,
          DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ minkowskiDiag σ * (p σ - A y σ) ^ 2) x := by
        intro σ
        exact (hsq_diff ((differentiableAt_const _).sub (hA_comp σ))).const_mul _
      have hsum_diff : DifferentiableAt ℝ
          (fun y : Fin n → ℝ ↦ ∑ σ : Fin n, minkowskiDiag σ * (p σ - A y σ) ^ 2) x :=
        DifferentiableAt.fun_sum fun σ _ ↦ hterm σ
      have heq_fun : (fun y ↦ commHamiltonian A m (y, p)) =
          (fun y ↦ (∑ σ : Fin n, minkowskiDiag σ * (p σ - A y σ) ^ 2) - m ^ 2) := by
        ext y
        exact commHamiltonian_def A m y p
      rw [heq_fun, partialCoord_sub μ hsum_diff (differentiableAt_const _), partialCoord_const,
        sub_zero]
      have hsum : partialCoord μ
          (fun y : Fin n → ℝ ↦ ∑ σ : Fin n, minkowskiDiag σ * (p σ - A y σ) ^ 2) x =
          ∑ σ : Fin n, partialCoord μ (fun y ↦ minkowskiDiag σ * (p σ - A y σ) ^ 2) x := by
        simp only [partialCoord_def, fderiv_fun_sum (fun σ _ ↦ hterm σ),
          FunLike.coe_sum, Finset.sum_apply]
      rw [hsum, Finset.mul_sum]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hlin : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ p σ - A y σ) x :=
        (differentiableAt_const _).sub (hA_comp σ)
      rw [partialCoord_smul μ _ (hsq_diff hlin)]
      simp only [sq]
      rw [partialCoord_mul μ hlin hlin,
        partialCoord_sub μ (differentiableAt_const _) (hA_comp σ), partialCoord_const, zero_sub]
      ring
    · intro ν _ hν
      simp [hν.symm]
    · intro hμ
      exact False.elim (hμ (Finset.mem_univ μ))

/-- Commutative `U(1)` gauge invariance of `π^0_μ` and `H_0` (Eq. `\eqref{gaugecommut}`):
shifting `A_μ ↦ A_μ + ε ∂_μ f`, `x^μ ↦ x^μ`, `p_μ ↦ p_μ + ε ∂_μ f` leaves `commMomentum`
and `commHamiltonian` invariant. -/
theorem commMomentum_gauge_invariant {n : ℕ} (A : (Fin n → ℝ) → Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (m ε : ℝ) (x p : Fin n → ℝ) :
    commMomentum (fun y ν ↦ A y ν + ε * partialCoord ν f y) x
        (fun ν ↦ p ν + ε * partialCoord ν f x) =
      commMomentum A x p ∧
    commHamiltonian (fun y ν ↦ A y ν + ε * partialCoord ν f y) m
        (x, fun ν ↦ p ν + ε * partialCoord ν f x) =
      commHamiltonian A m (x, p) := by
  have hpi : commMomentum (fun y ν ↦ A y ν + ε * partialCoord ν f y) x
      (fun ν ↦ p ν + ε * partialCoord ν f x) = commMomentum A x p := by
    ext μ
    simp only [commMomentum_apply]
    ring
  refine ⟨hpi, ?_⟩
  simp only [commHamiltonian, hpi]

end Papers.arxiv_2412_10247
