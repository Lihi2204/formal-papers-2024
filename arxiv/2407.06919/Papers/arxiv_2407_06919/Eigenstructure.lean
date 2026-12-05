module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maren Hantke, Siegfried Müller, Aleksey
   Sikstel, Ferdinand Thein, "A survey on isothermal and isentropic Baer-Nunziato-type models",
   arXiv:2407.06919 (v1), https://arxiv.org/abs/2407.06919v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06919.Eigenvalues
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eigenvectors, Biorthonormality, and Hyperbolicity of Barotropic Baer–Nunziato Models

Formalizes the explicit right and left eigenvectors, biorthonormality, diagonalization, and
hyperbolicity under non-resonance in Section 3.1 of Hantke, Müller,
Sikstel, and Thein (`arXiv:2407.06919v1`) under standard Lean axioms.

## Main declarations and source correspondence

* : explicit right and left eigenvectors `rightTransportVec`,
  `leftTransportVec`, `rightAcousticVec`, `acousticCouplingCoeff`, `leftAcousticVec`,
  `rightMaterialVec`, `leftMaterialVec`, full eigenvector matrices `rightEigenvectorMatrix`,
  `leftEigenvectorMatrix`, and all six exact eigenvector identities
  (`transportMatrix_mulVec_right*`, `vecMul_left*_transportMatrix`).
* , , : wave speed map `eigenvalueFun`,
  single-phase eigenvector matrices `phasicRightEigenvectorMatrix`,
  `phasicLeftEigenvectorMatrix`, single-phase biorthonormality
  (`phasicLeftEigenvectorMatrix_mul_phasicRightEigenvectorMatrix`), and diagonalization
  (`phasicLeftEigenvectorMatrix_mul_phasicBlockB_mul_phasicRightEigenvectorMatrix`).
* , : full
  biorthonormality (`leftEigenvectorMatrix_mul_rightEigenvectorMatrix`,
  `rightEigenvectorMatrix_mul_leftEigenvectorMatrix`), diagonalization
  (`leftEigenvectorMatrix_mul_transportMatrix_mul_rightEigenvectorMatrix`), linear independence
  (`linearIndependent_rightEigenvectors`, `linearIndependent_leftEigenvectors`), and hyperbolicity
  under non-resonance (`hyperbolicity_transportMatrix_of_acousticShift_ne_zero`,
  `hyperbolicity_transportMatrix`).
* Witnesses: `not_orthonormal_rightEigenvectors_witness`,
  `not_leftEigenvector_paper_coeff_witness`, `table3LeftPrim_hyperbolicity_witness`.

## Formalization Notes

* In Section 3.1, Theorem 3.2 (, lines 966–967) and Proposition 3.1
  (, line 1204) of `baer-nunziato-barotrop-arXiv-v1.tex`
  (`arXiv:2407.06919v1`) state that the constructed left and right eigenvector bases are
  "orthonormal" (meaning biorthonormal, $\mathbf{L}_n \mathbf{R}_n = \mathbf{I}$, as used in the
  proof at line 1098). Under the standard Euclidean inner product on $\mathbb{R}^{K(d+2)-1}$, the
  explicit eigenvectors are neither unit-norm nor mutually orthogonal
  (`not_orthonormal_rightEigenvectors_witness`). The sharp statement is biorthonormality
  (`leftEigenvectorMatrix_mul_rightEigenvectorMatrix`,
  `rightEigenvectorMatrix_mul_leftEigenvectorMatrix`) and `hyperbolicity_transportMatrix`.
* In Section 3.1, `\eqref{eq:coeff-aklpm}` (lines 1139–1141 of
  `baer-nunziato-barotrop-arXiv-v1.tex`, `arXiv:2407.06919v1`) defines
  $a_{k,l}^{\pm} := (\alpha_k \bar{c}_k \beta_{k,l} \mp \delta_k^n \gamma_{k,l})
  (\bar{c}_k \pm \delta_k^n)$, whereas computing $-\mathbf{L}_{k,n} \mathbf{R}_{I,n}^k
  (\mathbf{R}_{I,n}^0)^{-1}$ from line 1102 yields
  $\tilde{a}_{k,l}^{\pm} := (\pm \alpha_k \bar{c}_k \beta_{k,l} + \delta_k^n \gamma_{k,l})
  (\delta_k^n \mp \bar{c}_k)$ (`acousticCouplingCoeff`). The literal signs in
  `\eqref{eq:coeff-aklpm}` fail $\mathbf{l}_{k,\pm}^T \mathbf{B}_n =
  (v_{k,n} \pm \bar{c}_k)\mathbf{l}_{k,\pm}^T$ (`not_leftEigenvector_paper_coeff_witness`), while
  `leftAcousticVec` satisfies the exact left-eigenvector equation
  (`vecMul_leftAcousticVec_transportMatrix`) and biorthonormality.
-/

public section
noncomputable section
open Filter Matrix Set Topology
namespace Papers.arxiv_2407_06919

/-! ### Explicit right and left eigenvectors and eigenvector equations -/

section EigenvectorsAndHyperbolicity

/-- Right eigenvector $\mathbf{r}_{k,i}$ associated with the $i$-th tangential transport wave of
phase $k$ and eigenvalue $v_{k,n}$. -/
def rightTransportVec {K d : ℕ} (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (k : Fin K) (i : Fin (d - 1)) : TransportIdx K d → ℝ
  | Sum.inl _ => 0
  | Sum.inr (k', Sum.inl j) => if k' = k then t i j else 0
  | Sum.inr (_, Sum.inr ()) => 0

theorem rightTransportVec_def {K d : ℕ} (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (k : Fin K) (i : Fin (d - 1)) :
    rightTransportVec t k i = fun
      | Sum.inl _ => 0
      | Sum.inr (k', Sum.inl j) => if k' = k then t i j else 0
      | Sum.inr (_, Sum.inr ()) => 0 := by rfl

@[simp, grind =] theorem rightTransportVec_inl {K d : ℕ}
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (k : Fin K) (i : Fin (d - 1))
    (l : Fin (K - 1)) : rightTransportVec t k i (Sum.inl l) = 0 := by rfl

@[simp, grind =] theorem rightTransportVec_inr_inl {K d : ℕ}
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (k k' : Fin K) (i : Fin (d - 1)) (j : Fin d) :
    rightTransportVec t k i (Sum.inr (k', Sum.inl j)) = if k' = k then t i j else 0 := by rfl

@[simp, grind =] theorem rightTransportVec_inr_inr {K d : ℕ}
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (k k' : Fin K) (i : Fin (d - 1)) :
    rightTransportVec t k i (Sum.inr (k', Sum.inr ())) = 0 := by rfl

/-- Left eigenvector $\mathbf{l}_{k,i}$ associated with the $i$-th tangential transport wave of
phase $k$, equal to `rightTransportVec t k i`. -/
def leftTransportVec {K d : ℕ} (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (k : Fin K) (i : Fin (d - 1)) : TransportIdx K d → ℝ := rightTransportVec t k i

theorem leftTransportVec_def {K d : ℕ} (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (k : Fin K) (i : Fin (d - 1)) : leftTransportVec t k i = rightTransportVec t k i := by rfl

@[simp, grind =] theorem leftTransportVec_eq_rightTransportVec {K d : ℕ}
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (k : Fin K) (i : Fin (d - 1)) :
    leftTransportVec t k i = rightTransportVec t k i := by rfl

/-- Right eigenvector $\mathbf{r}_{k,\pm}$ associated with the acoustic wave of phase $k$ with
sign `sgn` ($\pm 1$) and eigenvalue $v_{k,n} + \mathrm{sgn} \cdot c_k$. -/
def rightAcousticVec {K d : ℕ} (n : EuclideanSpace ℝ (Fin d)) (ρ c : Fin K → ℝ)
    (k : Fin K) (sgn : ℝ) : TransportIdx K d → ℝ
  | Sum.inl _ => 0
  | Sum.inr (k', Sum.inl j) => if k' = k then sgn * (c k / ρ k) * n j else 0
  | Sum.inr (k', Sum.inr ()) => if k' = k then c k ^ 2 else 0

theorem rightAcousticVec_def {K d : ℕ} (n : EuclideanSpace ℝ (Fin d)) (ρ c : Fin K → ℝ)
    (k : Fin K) (sgn : ℝ) :
    rightAcousticVec n ρ c k sgn = fun
      | Sum.inl _ => 0
      | Sum.inr (k', Sum.inl j) => if k' = k then sgn * (c k / ρ k) * n j else 0
      | Sum.inr (k', Sum.inr ()) => if k' = k then c k ^ 2 else 0 := by rfl

@[simp, grind =] theorem rightAcousticVec_inl {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ρ c : Fin K → ℝ) (k : Fin K) (sgn : ℝ) (l : Fin (K - 1)) :
    rightAcousticVec n ρ c k sgn (Sum.inl l) = 0 := by rfl

@[simp, grind =] theorem rightAcousticVec_inr_inl {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ρ c : Fin K → ℝ) (k k' : Fin K) (sgn : ℝ) (j : Fin d) :
    rightAcousticVec n ρ c k sgn (Sum.inr (k', Sum.inl j)) =
      if k' = k then sgn * (c k / ρ k) * n j else 0 := by rfl

@[simp, grind =] theorem rightAcousticVec_inr_inr {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ρ c : Fin K → ℝ) (k k' : Fin K) (sgn : ℝ) :
    rightAcousticVec n ρ c k sgn (Sum.inr (k', Sum.inr ())) =
      if k' = k then c k ^ 2 else 0 := by rfl

/-- Volume-fraction coupling coefficient
$\tilde{a}_{k,l}^{\pm} = (\pm \alpha_k c_k \beta_{k,l} + \delta_k^n \gamma_{k,l})
(\delta_k^n \mp c_k)$ in the left acoustic eigenvector obtained from
$-\mathbf{L}_{k,n} \mathbf{R}_{I,n}^k (\mathbf{R}_{I,n}^0)^{-1}$. -/
def acousticCouplingCoeff {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (k : Fin K) (l : Fin (K - 1)) (sgn : ℝ) : ℝ :=
  let δ := driftVel (v k) VI n
  (sgn * α k * c k * betaCoeff α ρ p P k l + δ * gammaCoeff c k l) * (δ - sgn * c k)

theorem acousticCouplingCoeff_def {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (k : Fin K) (l : Fin (K - 1)) (sgn : ℝ) :
    acousticCouplingCoeff n v VI α ρ p c P k l sgn =
      let δ := driftVel (v k) VI n
      (sgn * α k * c k * betaCoeff α ρ p P k l + δ * gammaCoeff c k l) * (δ - sgn * c k) := by rfl

/-- Left eigenvector $\mathbf{l}_{k,\pm}$ associated with the acoustic wave of phase $k$ with sign
`sgn` ($\pm 1$) and eigenvalue $v_{k,n} + \mathrm{sgn} \cdot c_k$. -/
def leftAcousticVec {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (k : Fin K) (sgn : ℝ) : TransportIdx K d → ℝ
  | Sum.inl l =>
      ρ k / (2 * c k ^ 2 * α k * acousticShift (v k) VI n (c k)) *
        acousticCouplingCoeff n v VI α ρ p c P k l sgn
  | Sum.inr (k', Sum.inl j) => if k' = k then 1 / (2 * c k ^ 2) * (sgn * c k * ρ k * n j) else 0
  | Sum.inr (k', Sum.inr ()) => if k' = k then 1 / (2 * c k ^ 2) else 0

theorem leftAcousticVec_def {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (k : Fin K) (sgn : ℝ) :
    leftAcousticVec n v VI α ρ p c P k sgn = fun
      | Sum.inl l =>
          ρ k / (2 * c k ^ 2 * α k * acousticShift (v k) VI n (c k)) *
            acousticCouplingCoeff n v VI α ρ p c P k l sgn
      | Sum.inr (k', Sum.inl j) =>
          if k' = k then 1 / (2 * c k ^ 2) * (sgn * c k * ρ k * n j) else 0
      | Sum.inr (k', Sum.inr ()) => if k' = k then 1 / (2 * c k ^ 2) else 0 := by rfl

@[simp, grind =] theorem leftAcousticVec_inl {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (k : Fin K) (sgn : ℝ) (l : Fin (K - 1)) :
    leftAcousticVec n v VI α ρ p c P k sgn (Sum.inl l) =
      ρ k / (2 * c k ^ 2 * α k * acousticShift (v k) VI n (c k)) *
        acousticCouplingCoeff n v VI α ρ p c P k l sgn := by rfl

@[simp, grind =] theorem leftAcousticVec_inr_inl {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (k k' : Fin K) (sgn : ℝ) (j : Fin d) :
    leftAcousticVec n v VI α ρ p c P k sgn (Sum.inr (k', Sum.inl j)) =
      if k' = k then 1 / (2 * c k ^ 2) * (sgn * c k * ρ k * n j) else 0 := by rfl

@[simp, grind =] theorem leftAcousticVec_inr_inr {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (k k' : Fin K) (sgn : ℝ) :
    leftAcousticVec n v VI α ρ p c P k sgn (Sum.inr (k', Sum.inr ())) =
      if k' = k then 1 / (2 * c k ^ 2) else 0 := by rfl

/-- Right eigenvector $\mathbf{r}_{I,l}$ associated with the $l$-th material wave and eigenvalue
$V_{I,n}$. -/
def rightMaterialVec {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (l : Fin (K - 1)) : TransportIdx K d → ℝ
  | Sum.inl m => if m = l then kappaZero α (fun k ↦ acousticShift (v k) VI n (c k)) else 0
  | Sum.inr (k, Sum.inl j) =>
      let σ : Fin K → ℝ := fun m ↦ acousticShift (v m) VI n (c m)
      kappaZero α σ * ((gammaCoeff c k l - α k * betaCoeff α ρ p P k l) *
        driftVel (v k) VI n / (α k * σ k)) * n j
  | Sum.inr (k, Sum.inr ()) =>
      let σ : Fin K → ℝ := fun m ↦ acousticShift (v m) VI n (c m)
      kappaZero α σ * ((α k * c k ^ 2 * betaCoeff α ρ p P k l -
        driftVel (v k) VI n ^ 2 * gammaCoeff c k l) * ρ k / (α k * σ k))

theorem rightMaterialVec_def {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (l : Fin (K - 1)) :
    rightMaterialVec n v VI α ρ p c P l = fun
      | Sum.inl m => if m = l then kappaZero α (fun k ↦ acousticShift (v k) VI n (c k)) else 0
      | Sum.inr (k, Sum.inl j) =>
          let σ : Fin K → ℝ := fun m ↦ acousticShift (v m) VI n (c m)
          kappaZero α σ * ((gammaCoeff c k l - α k * betaCoeff α ρ p P k l) *
            driftVel (v k) VI n / (α k * σ k)) * n j
      | Sum.inr (k, Sum.inr ()) =>
          let σ : Fin K → ℝ := fun m ↦ acousticShift (v m) VI n (c m)
          kappaZero α σ * ((α k * c k ^ 2 * betaCoeff α ρ p P k l -
            driftVel (v k) VI n ^ 2 * gammaCoeff c k l) * ρ k / (α k * σ k)) := by rfl

@[simp, grind =] theorem rightMaterialVec_inl {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (l m : Fin (K - 1)) :
    rightMaterialVec n v VI α ρ p c P l (Sum.inl m) =
      if m = l then kappaZero α (fun k ↦ acousticShift (v k) VI n (c k)) else 0 := by rfl

@[simp, grind =] theorem rightMaterialVec_inr_inl {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (l : Fin (K - 1)) (k : Fin K) (j : Fin d) :
    rightMaterialVec n v VI α ρ p c P l (Sum.inr (k, Sum.inl j)) =
      let σ : Fin K → ℝ := fun m ↦ acousticShift (v m) VI n (c m)
      kappaZero α σ * ((gammaCoeff c k l - α k * betaCoeff α ρ p P k l) *
        driftVel (v k) VI n / (α k * σ k)) * n j := by rfl

@[simp, grind =] theorem rightMaterialVec_inr_inr {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (l : Fin (K - 1)) (k : Fin K) :
    rightMaterialVec n v VI α ρ p c P l (Sum.inr (k, Sum.inr ())) =
      let σ : Fin K → ℝ := fun m ↦ acousticShift (v m) VI n (c m)
      kappaZero α σ * ((α k * c k ^ 2 * betaCoeff α ρ p P k l -
        driftVel (v k) VI n ^ 2 * gammaCoeff c k l) * ρ k / (α k * σ k)) := by rfl

/-- Left eigenvector $\mathbf{l}_{I,l}$ associated with the $l$-th material wave and eigenvalue
$V_{I,n}$. -/
def leftMaterialVec {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α c : Fin K → ℝ) (l : Fin (K - 1)) : TransportIdx K d → ℝ
  | Sum.inl m => if m = l then (kappaZero α (fun k ↦ acousticShift (v k) VI n (c k)))⁻¹ else 0
  | Sum.inr _ => 0

theorem leftMaterialVec_def {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α c : Fin K → ℝ) (l : Fin (K - 1)) :
    leftMaterialVec n v VI α c l = fun
      | Sum.inl m =>
          if m = l then (kappaZero α (fun k ↦ acousticShift (v k) VI n (c k)))⁻¹ else 0
      | Sum.inr _ => 0 := by rfl

@[simp, grind =] theorem leftMaterialVec_inl {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α c : Fin K → ℝ) (l m : Fin (K - 1)) :
    leftMaterialVec n v VI α c l (Sum.inl m) =
      if m = l then (kappaZero α (fun k ↦ acousticShift (v k) VI n (c k)))⁻¹ else 0 := by rfl

@[simp, grind =] theorem leftMaterialVec_inr {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α c : Fin K → ℝ) (l : Fin (K - 1)) (kx : Fin K × (Fin d ⊕ Unit)) :
    leftMaterialVec n v VI α c l (Sum.inr kx) = 0 := by rfl

/-- `rightTransportVec` is a right eigenvector of `transportMatrix` with eigenvalue
`phasicNormalVel (v k) n` whenever `t i` is orthogonal to `n`. -/
theorem transportMatrix_mulVec_rightTransportVec {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (k : Fin K) (i : Fin (d - 1))
    (ht_n : inner ℝ (t i) n = 0) :
    transportMatrix n v VI α ρ p c P *ᵥ rightTransportVec t k i =
      phasicNormalVel (v k) n • rightTransportVec t k i := by
  ext x; rw [Matrix.mulVec, dotProduct, sum_transportIdx, Pi.smul_apply, smul_eq_mul]
  rcases x with l | ⟨k', j | u⟩
  · simp
  · by_cases hk : k' = k
    · subst hk; simp [Finset.sum_ite_eq']
    · simp [hk]
  · cases u
    have h1 : ∀ m : Fin K,
        (∑ j : Fin d, (if k' = m then ρ k' * c k' ^ 2 * n j else 0) *
          (if m = k then t i j else 0)) = 0 := fun m ↦ by
      by_cases hm : m = k <;> by_cases hk : k' = k
      · rw [hm, hk]; simp only [↓reduceIte]
        have h2 : (∑ j : Fin d, ρ k * c k ^ 2 * n j * t i j) =
            ∑ j : Fin d, t i j * (ρ k * c k ^ 2 * n j) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h2, sum_tangent_normal ht_n]
      · subst hm; simp [hk]
      · simp [hm]
      · simp [hm]
    simp only [transportMatrix_inr_inl, rightTransportVec_inl, mul_zero, Finset.sum_const_zero,
      zero_add, transportMatrix_inr_inr, phasicBlockB_inr_inl, rightTransportVec_inr_inl,
      phasicBlockB_inr_inr, rightTransportVec_inr_inr, add_zero]
    simp_rw [h1]; simp

/-- `leftTransportVec` is a left eigenvector of `transportMatrix` with eigenvalue
`phasicNormalVel (v k) n` whenever `t i` is orthogonal to `n`. -/
theorem vecMul_leftTransportVec_transportMatrix {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (k : Fin K) (i : Fin (d - 1))
    (ht_n : inner ℝ (t i) n = 0) :
    leftTransportVec t k i ᵥ* transportMatrix n v VI α ρ p c P =
      phasicNormalVel (v k) n • leftTransportVec t k i := by
  ext y; rw [Matrix.vecMul, dotProduct, sum_transportIdx, Pi.smul_apply, smul_eq_mul,
    leftTransportVec_eq_rightTransportVec]
  rcases y with l | ⟨k', j | u⟩
  · simp only [rightTransportVec_inl, transportMatrix_inl_inl, zero_mul, Finset.sum_const_zero,
      zero_add, rightTransportVec_inr_inl, transportMatrix_inr_inl, couplingBlockA_inl,
      rightTransportVec_inr_inr, couplingBlockA_inr, add_zero, mul_zero]
    have hrew : ∀ m j, (if m = k then t i j else 0) * (n j * betaCoeff α ρ p P m l) =
        (if m = k then t i j else 0) * (betaCoeff α ρ p P m l * n j) :=
      fun m j ↦ by rw [mul_comm (n j)]
    simp_rw [hrew]
    exact sum_ite_phase_tangent ht_n k (fun m ↦ betaCoeff α ρ p P m l)
  · by_cases hk : k' = k
    · subst hk; simp [mul_comm]
    · simp [hk]
  · cases u
    have h1 : ∀ m : Fin K,
        (∑ j : Fin d, (if m = k then t i j else 0) *
          (if m = k' then phasicBlockB (v m) n (ρ m) (c m) (Sum.inl j) (Sum.inr ()) else 0)) =
        0 := fun m ↦ by
      by_cases hm : m = k <;> by_cases hk : k = k'
      · rw [hm, hk]; simp [sum_tangent_normal ht_n]
      · subst hm; simp [hk]
      · simp [hm]
      · simp [hm]
    simp only [rightTransportVec_inl, transportMatrix_inl_inr, zero_mul, Finset.sum_const_zero,
      zero_add, rightTransportVec_inr_inl, transportMatrix_inr_inr, rightTransportVec_inr_inr,
      add_zero, mul_zero]
    simp_rw [h1]; simp

/-- `rightAcousticVec` is a right eigenvector of `transportMatrix` with eigenvalue
`phasicNormalVel (v k) n + sgn * c k` for unit normal `n`, `ρ k ≠ 0`, and `sgn ∈ {1, -1}`. -/
theorem transportMatrix_mulVec_rightAcousticVec {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (k : Fin K) (sgn : ℝ) (hn : ‖n‖ = 1) (hρ : ρ k ≠ 0) (hsgn : sgn = 1 ∨ sgn = -1) :
    transportMatrix n v VI α ρ p c P *ᵥ rightAcousticVec n ρ c k sgn =
      (phasicNormalVel (v k) n + sgn * c k) • rightAcousticVec n ρ c k sgn := by
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  ext x; rw [Matrix.mulVec, dotProduct, sum_transportIdx, Pi.smul_apply, smul_eq_mul]
  rcases x with l | ⟨k', j | u⟩
  · simp
  · by_cases hk : k' = k
    · subst hk
      simp only [transportMatrix_inr_inl, rightAcousticVec_inl, mul_zero,
        Finset.sum_const_zero, zero_add, transportMatrix_inr_inr, phasicBlockB_inl_inl,
        rightAcousticVec_inr_inl, phasicBlockB_inl_inr, rightAcousticVec_inr_inr]
      rw [Finset.sum_eq_single k' (fun m _ hm ↦ by simp [hm, Ne.symm hm]) (by simp)]
      simp only [↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ, ite_mul, zero_mul]
      calc phasicNormalVel (v k') n * (sgn * (c k' / ρ k') * n j) + (1 / ρ k') * n j * c k' ^ 2
        _ = phasicNormalVel (v k') n * (sgn * (c k' / ρ k') * n j) +
            sgn ^ 2 * (c k' ^ 2 / ρ k') * n j := by rw [hsgn_sq]; ring
        _ = (phasicNormalVel (v k') n + sgn * c k') * (sgn * (c k' / ρ k') * n j) := by ring
    · simp only [transportMatrix_inr_inl, rightAcousticVec_inl, mul_zero, Finset.sum_const_zero,
        zero_add, transportMatrix_inr_inr, rightAcousticVec_inr_inl, rightAcousticVec_inr_inr,
        hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m = k <;> simp [hm, hk]
  · cases u
    by_cases hk : k' = k
    · subst hk
      simp only [transportMatrix_inr_inl, rightAcousticVec_inl, mul_zero,
        Finset.sum_const_zero, zero_add, transportMatrix_inr_inr, phasicBlockB_inr_inl,
        rightAcousticVec_inr_inl, phasicBlockB_inr_inr, rightAcousticVec_inr_inr]
      rw [Finset.sum_eq_single k' (fun m _ hm ↦ by simp [hm, Ne.symm hm]) (by simp)]
      simp only [↓reduceIte]
      have h1 : (∑ j : Fin d, (ρ k' * c k' ^ 2 * n j) * (sgn * (c k' / ρ k') * n j)) =
          sgn * c k' ^ 3 := by rw [sum_normal_pair hn]; field_simp [hρ]
      rw [h1]; ring
    · simp only [transportMatrix_inr_inl, rightAcousticVec_inl, mul_zero, Finset.sum_const_zero,
        zero_add, transportMatrix_inr_inr, rightAcousticVec_inr_inl, rightAcousticVec_inr_inr,
        hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m = k <;> simp [hm, hk]

/-- `leftAcousticVec` is a left eigenvector of `transportMatrix` with eigenvalue
`phasicNormalVel (v k) n + sgn * c k` under unit normal `n`, nonzero `α k`, `ρ k`, `c k`,
non-resonance `acousticShift (v k) VI n (c k) ≠ 0`, and `sgn ∈ {1, -1}`. -/
theorem vecMul_leftAcousticVec_transportMatrix {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (k : Fin K) (sgn : ℝ) (hn : ‖n‖ = 1) (hα : α k ≠ 0) (hρ : ρ k ≠ 0) (hc : c k ≠ 0)
    (hσ : acousticShift (v k) VI n (c k) ≠ 0) (hsgn : sgn = 1 ∨ sgn = -1) :
    leftAcousticVec n v VI α ρ p c P k sgn ᵥ* transportMatrix n v VI α ρ p c P =
      (phasicNormalVel (v k) n + sgn * c k) • leftAcousticVec n v VI α ρ p c P k sgn := by
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  set σ := acousticShift (v k) VI n (c k)
  set δ := driftVel (v k) VI n
  ext y; rw [Matrix.vecMul, dotProduct, sum_transportIdx, Pi.smul_apply, smul_eq_mul]
  rcases y with l | ⟨k', j | u⟩
  · simp only [leftAcousticVec_inl, transportMatrix_inl_inl, leftAcousticVec_inr_inl,
      transportMatrix_inr_inl, couplingBlockA_inl, leftAcousticVec_inr_inr, couplingBlockA_inr]
    have hsum1 : (∑ x : Fin (K - 1),
        (ρ k / (2 * c k ^ 2 * α k * σ) * acousticCouplingCoeff n v VI α ρ p c P k x sgn) *
          (if x = l then interfacialNormalVel VI n else 0)) =
        ρ k / (2 * c k ^ 2 * α k * σ) *
          acousticCouplingCoeff n v VI α ρ p c P k l sgn * interfacialNormalVel VI n := by
      simp [Finset.sum_ite_eq']
    have hA : (∑ m : Fin K, ∑ j : Fin d,
        (if m = k then 1 / (2 * c k ^ 2) * (sgn * c k * ρ k * n j) else 0) *
          (n j * betaCoeff α ρ p P m l)) =
        1 / (2 * c k ^ 2) * (sgn * c k * ρ k) * betaCoeff α ρ p P k l := by
      have hrew : ∀ m j, (if m = k then 1 / (2 * c k ^ 2) * (sgn * c k * ρ k * n j) else 0) *
          (n j * betaCoeff α ρ p P m l) =
          (if m = k then (1 / (2 * c k ^ 2) * (sgn * c k * ρ k)) * n j else 0) *
            (betaCoeff α ρ p P m l * n j) := fun m j ↦ by split_ifs <;> ring
      simp_rw [hrew]; exact sum_ite_phase_normal hn k _ _
    have hB : (∑ m : Fin K, (if m = k then 1 / (2 * c k ^ 2) else 0) *
          ((ρ m / α m) * driftVel (v m) VI n * gammaCoeff c m l)) =
        1 / (2 * c k ^ 2) * ((ρ k / α k) * δ * gammaCoeff c k l) := by
      rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hm]) (by simp)]; simp [δ]
    rw [hsum1, Finset.sum_add_distrib, hA, hB, acousticCouplingCoeff_def]
    dsimp only [σ, δ] at hσ ⊢
    have hσ_eq : acousticShift (v k) VI n (c k) =
        (driftVel (v k) VI n - sgn * c k) * (driftVel (v k) VI n + sgn * c k) := by
      rw [acousticShift_def, ← one_mul (c k ^ 2), ← hsgn_sq]; ring
    have hv_eq : phasicNormalVel (v k) n = interfacialNormalVel VI n + driftVel (v k) VI n := by
      rw [driftVel_def]; ring
    field_simp [hα, hρ, hc, hσ]; rw [hσ_eq, hv_eq]; ring
  · by_cases hk : k' = k
    · subst hk
      simp only [leftAcousticVec_inl, transportMatrix_inl_inr, mul_zero,
        Finset.sum_const_zero, zero_add, leftAcousticVec_inr_inl, transportMatrix_inr_inr,
        phasicBlockB_inl_inl, leftAcousticVec_inr_inr, phasicBlockB_inr_inl]
      rw [Finset.sum_eq_single k' (fun m _ hm ↦ by simp [hm]) (by simp)]
      simp only [↓reduceIte]
      have hsum : (∑ i : Fin d, 1 / (2 * c k' ^ 2) * (sgn * c k' * ρ k' * n i) *
          (if i = j then phasicNormalVel (v k') n else 0)) =
          1 / (2 * c k' ^ 2) * (sgn * c k' * ρ k' * n j) * phasicNormalVel (v k') n := by
        simp [Finset.sum_ite_eq']
      rw [hsum, ← one_mul (ρ k' * c k' ^ 2 * n j), ← hsgn_sq]; ring
    · simp only [leftAcousticVec_inl, transportMatrix_inl_inr, mul_zero, Finset.sum_const_zero,
        zero_add, leftAcousticVec_inr_inl, transportMatrix_inr_inr, leftAcousticVec_inr_inr,
        hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m = k <;> simp [hm, Ne.symm hk]
  · cases u
    by_cases hk : k' = k
    · subst hk
      simp only [leftAcousticVec_inl, transportMatrix_inl_inr, mul_zero,
        Finset.sum_const_zero, zero_add, leftAcousticVec_inr_inl, transportMatrix_inr_inr,
        phasicBlockB_inl_inr, leftAcousticVec_inr_inr, phasicBlockB_inr_inr]
      rw [Finset.sum_eq_single k' (fun m _ hm ↦ by simp [hm]) (by simp)]
      simp only [↓reduceIte]
      have h1 : (∑ j : Fin d, 1 / (2 * c k' ^ 2) * (sgn * c k' * ρ k' * n j) *
          ((1 / ρ k') * n j)) = 1 / (2 * c k' ^ 2) * (sgn * c k') := by
        have hrew : (∑ j : Fin d, 1 / (2 * c k' ^ 2) * (sgn * c k' * ρ k' * n j) *
            ((1 / ρ k') * n j)) = ∑ j : Fin d,
              ((1 / (2 * c k' ^ 2) * (sgn * c k' * ρ k')) * n j) * ((1 / ρ k') * n j) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hrew, sum_normal_pair hn]; field_simp [hρ, hc]
      rw [h1]; ring
    · simp only [leftAcousticVec_inl, transportMatrix_inl_inr, mul_zero, Finset.sum_const_zero,
        zero_add, leftAcousticVec_inr_inl, transportMatrix_inr_inr, leftAcousticVec_inr_inr,
        hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m = k <;> simp [hm, Ne.symm hk]

/-- `rightMaterialVec` is a right eigenvector of `transportMatrix` with eigenvalue
`interfacialNormalVel VI n` under unit normal `n`, nonzero `α`, `ρ`, and non-resonance. -/
theorem transportMatrix_mulVec_rightMaterialVec {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (l : Fin (K - 1)) (hn : ‖n‖ = 1) (hα : ∀ k, α k ≠ 0) (hρ : ∀ k, ρ k ≠ 0)
    (hσ : ∀ k, acousticShift (v k) VI n (c k) ≠ 0) :
    transportMatrix n v VI α ρ p c P *ᵥ rightMaterialVec n v VI α ρ p c P l =
      interfacialNormalVel VI n • rightMaterialVec n v VI α ρ p c P l := by
  let σ : Fin K → ℝ := fun k ↦ acousticShift (v k) VI n (c k)
  let κ₀ := kappaZero α σ
  let uCoeff : Fin K → ℝ := fun m ↦ κ₀ * ((gammaCoeff c m l - α m * betaCoeff α ρ p P m l) *
    driftVel (v m) VI n / (α m * σ m))
  let pCoeff : Fin K → ℝ := fun m ↦ κ₀ * ((α m * c m ^ 2 * betaCoeff α ρ p P m l -
    driftVel (v m) VI n ^ 2 * gammaCoeff c m l) * ρ m / (α m * σ m))
  ext x; rw [Matrix.mulVec, dotProduct, sum_transportIdx, Pi.smul_apply, smul_eq_mul]
  rcases x with m | ⟨k, j | u⟩
  · simp [Finset.sum_ite_eq', mul_comm]
  · simp only [transportMatrix_inr_inl, couplingBlockA_inl, rightMaterialVec_inl,
      transportMatrix_inr_inr, rightMaterialVec_inr_inl, rightMaterialVec_inr_inr]
    have hsum1 : (∑ m : Fin (K - 1), (n j * betaCoeff α ρ p P k m) * (if m = l then κ₀ else 0)) =
        n j * betaCoeff α ρ p P k l * κ₀ := by simp [Finset.sum_ite_eq']
    have hterm : ∀ k' : Fin K,
        ((∑ i : Fin d, (if k = k' then phasicBlockB (v k) n (ρ k) (c k) (Sum.inl j) (Sum.inl i)
            else 0) * (uCoeff k' * n i)) +
          (if k = k' then phasicBlockB (v k) n (ρ k) (c k) (Sum.inl j) (Sum.inr ()) else 0) *
            pCoeff k') =
        if k' = k then phasicNormalVel (v k) n * (uCoeff k * n j) +
          (1 / ρ k) * n j * pCoeff k else 0 := fun k' ↦ by
      by_cases hk : k' = k
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rw [hsum1, Finset.sum_congr rfl fun k' _ ↦ hterm k']
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [uCoeff, pCoeff, κ₀, σ]
    have hαk := hα k; have hρk := hρ k; have hσk := hσ k
    field_simp [hαk, hρk, hσk]; rw [acousticShift_def, driftVel_def]; ring
  · cases u
    simp only [transportMatrix_inr_inl, couplingBlockA_inr, rightMaterialVec_inl,
      transportMatrix_inr_inr, rightMaterialVec_inr_inl, rightMaterialVec_inr_inr]
    have hsum1 : (∑ m : Fin (K - 1),
        ((ρ k / α k) * driftVel (v k) VI n * gammaCoeff c k m) * (if m = l then κ₀ else 0)) =
        (ρ k / α k) * driftVel (v k) VI n * gammaCoeff c k l * κ₀ := by simp [Finset.sum_ite_eq']
    have hA : (∑ k' : Fin K, ∑ j : Fin d,
        (if k = k' then phasicBlockB (v k) n (ρ k) (c k) (Sum.inr ()) (Sum.inl j) else 0) *
          (uCoeff k' * n j)) = ρ k * c k ^ 2 * uCoeff k := by
      have hrew : ∀ k' j,
          (if k = k' then phasicBlockB (v k) n (ρ k) (c k) (Sum.inr ()) (Sum.inl j) else 0) *
            (uCoeff k' * n j) =
          (if k' = k then (ρ k * c k ^ 2) * n j else 0) * (uCoeff k' * n j) := fun k' j ↦ by
        by_cases hk : k' = k
        · subst hk; simp only [↓reduceIte, phasicBlockB_inr_inl]
        · simp [hk, Ne.symm hk]
      simp_rw [hrew]; exact sum_ite_phase_normal hn k _ _
    have hB : (∑ k' : Fin K,
        (if k = k' then phasicBlockB (v k) n (ρ k) (c k) (Sum.inr ()) (Sum.inr ()) else 0) *
          pCoeff k') = phasicNormalVel (v k) n * pCoeff k := by
      rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [Ne.symm hk']) (by simp)]; simp
    rw [hsum1, Finset.sum_add_distrib, hA, hB]
    dsimp only [uCoeff, pCoeff, κ₀, σ]
    have hαk := hα k; have hσk := hσ k
    field_simp [hαk, hσk]; rw [acousticShift_def, driftVel_def]; ring

/-- `leftMaterialVec` is a left eigenvector of `transportMatrix` with eigenvalue
`interfacialNormalVel VI n`. -/
theorem vecMul_leftMaterialVec_transportMatrix {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (l : Fin (K - 1)) :
    leftMaterialVec n v VI α c l ᵥ* transportMatrix n v VI α ρ p c P =
      interfacialNormalVel VI n • leftMaterialVec n v VI α c l := by
  ext y; rw [Matrix.vecMul, dotProduct, sum_transportIdx, Pi.smul_apply, smul_eq_mul]
  rcases y with m | ⟨k, j | u⟩
  · simp [eq_comm, mul_comm]
  · simp
  · cases u; simp

/-! ### Eigenvector matrices, diagonalization, and hyperbolicity -/

/-- Characteristic wave speed indexed by `WaveIdx K d`: $V_{I,n}$ on material waves,
$v_{k,n} - c_k$ on backward acoustic waves, $v_{k,n}$ on tangential transport waves, and
$v_{k,n} + c_k$ on forward acoustic waves. -/
def eigenvalueFun {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℝ) : WaveIdx K d → ℝ
  | Sum.inl _ => interfacialNormalVel VI n
  | Sum.inr (k, Sum.inl ()) => phasicNormalVel (v k) n - c k
  | Sum.inr (k, Sum.inr (Sum.inl _)) => phasicNormalVel (v k) n
  | Sum.inr (k, Sum.inr (Sum.inr ())) => phasicNormalVel (v k) n + c k

theorem eigenvalueFun_def {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℝ) :
    eigenvalueFun n v VI c = fun
      | Sum.inl _ => interfacialNormalVel VI n
      | Sum.inr (k, Sum.inl ()) => phasicNormalVel (v k) n - c k
      | Sum.inr (k, Sum.inr (Sum.inl _)) => phasicNormalVel (v k) n
      | Sum.inr (k, Sum.inr (Sum.inr ())) => phasicNormalVel (v k) n + c k := by rfl

@[simp, grind =] theorem eigenvalueFun_inl {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℝ) (l : Fin (K - 1)) :
    eigenvalueFun n v VI c (Sum.inl l) = interfacialNormalVel VI n := by rfl

@[simp, grind =] theorem eigenvalueFun_inr_inl {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℝ) (k : Fin K) :
    eigenvalueFun n v VI c (Sum.inr (k, Sum.inl ())) = phasicNormalVel (v k) n - c k := by rfl

@[simp, grind =] theorem eigenvalueFun_inr_inr_inl {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℝ) (k : Fin K) (i : Fin (d - 1)) :
    eigenvalueFun n v VI c (Sum.inr (k, Sum.inr (Sum.inl i))) = phasicNormalVel (v k) n := by rfl

@[simp, grind =] theorem eigenvalueFun_inr_inr_inr {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℝ) (k : Fin K) :
    eigenvalueFun n v VI c (Sum.inr (k, Sum.inr (Sum.inr ()))) =
      phasicNormalVel (v k) n + c k := by rfl

/-- Single-phase right eigenvector matrix $\mathbf{R}_{k,n} \in \mathbb{R}^{(d+1)\times(d+1)}$
whose columns are the backward acoustic, tangential transport, and forward acoustic right
eigenvectors of `phasicBlockB`. -/
def phasicRightEigenvectorMatrix {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (ρ c : ℝ) :
    Matrix (Fin d ⊕ Unit) (PhaseWaveIdx d) ℝ :=
  Matrix.of fun x w ↦ match x, w with
    | Sum.inl j, Sum.inl () => -(c / ρ) * n j
    | Sum.inl j, Sum.inr (Sum.inl i) => t i j
    | Sum.inl j, Sum.inr (Sum.inr ()) => (c / ρ) * n j
    | Sum.inr (), Sum.inl () => c ^ 2
    | Sum.inr (), Sum.inr (Sum.inl _) => 0
    | Sum.inr (), Sum.inr (Sum.inr ()) => c ^ 2

theorem phasicRightEigenvectorMatrix_def {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (ρ c : ℝ) :
    phasicRightEigenvectorMatrix n t ρ c = Matrix.of fun x w ↦ match x, w with
      | Sum.inl j, Sum.inl () => -(c / ρ) * n j
      | Sum.inl j, Sum.inr (Sum.inl i) => t i j
      | Sum.inl j, Sum.inr (Sum.inr ()) => (c / ρ) * n j
      | Sum.inr (), Sum.inl () => c ^ 2
      | Sum.inr (), Sum.inr (Sum.inl _) => 0
      | Sum.inr (), Sum.inr (Sum.inr ()) => c ^ 2 := by rfl

/-- Single-phase left eigenvector matrix $\mathbf{L}_{k,n} \in \mathbb{R}^{(d+1)\times(d+1)}$
whose rows are the biorthonormal left eigenvectors of `phasicBlockB`. -/
def phasicLeftEigenvectorMatrix {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (ρ c : ℝ) :
    Matrix (PhaseWaveIdx d) (Fin d ⊕ Unit) ℝ :=
  Matrix.of fun w x ↦ match w, x with
    | Sum.inl (), Sum.inl j => 1 / (2 * c ^ 2) * (-c * ρ * n j)
    | Sum.inl (), Sum.inr () => 1 / (2 * c ^ 2)
    | Sum.inr (Sum.inl i), Sum.inl j => t i j
    | Sum.inr (Sum.inl _), Sum.inr () => 0
    | Sum.inr (Sum.inr ()), Sum.inl j => 1 / (2 * c ^ 2) * (c * ρ * n j)
    | Sum.inr (Sum.inr ()), Sum.inr () => 1 / (2 * c ^ 2)

theorem phasicLeftEigenvectorMatrix_def {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (ρ c : ℝ) :
    phasicLeftEigenvectorMatrix n t ρ c = Matrix.of fun w x ↦ match w, x with
      | Sum.inl (), Sum.inl j => 1 / (2 * c ^ 2) * (-c * ρ * n j)
      | Sum.inl (), Sum.inr () => 1 / (2 * c ^ 2)
      | Sum.inr (Sum.inl i), Sum.inl j => t i j
      | Sum.inr (Sum.inl _), Sum.inr () => 0
      | Sum.inr (Sum.inr ()), Sum.inl j => 1 / (2 * c ^ 2) * (c * ρ * n j)
      | Sum.inr (Sum.inr ()), Sum.inr () => 1 / (2 * c ^ 2) := by rfl

/-- Single-phase biorthonormality $\mathbf{L}_{k,n} \mathbf{R}_{k,n} = \mathbf{I}$ for unit
normal `n`, orthonormal tangent frame `t ⊥ n`, and nonzero density `ρ` and sound speed `c`. -/
theorem phasicLeftEigenvectorMatrix_mul_phasicRightEigenvectorMatrix {d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (ρ c : ℝ)
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hρ : ρ ≠ 0) (hc : c ≠ 0) :
    phasicLeftEigenvectorMatrix n t ρ c * phasicRightEigenvectorMatrix n t ρ c =
      (1 : Matrix (PhaseWaveIdx d) (PhaseWaveIdx d) ℝ) := by
  have hpair (a b : ℝ) : (∑ j : Fin d, 1 / (2 * c ^ 2) * (a * n j) * (b * n j)) =
      1 / (2 * c ^ 2) * a * b := by
    have h1 : (∑ j : Fin d, 1 / (2 * c ^ 2) * (a * n j) * (b * n j)) =
        ∑ j : Fin d, ((1 / (2 * c ^ 2) * a) * n j) * (b * n j) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, sum_normal_pair hn]
  have htan (a : ℝ) (i : Fin (d - 1)) :
      (∑ j : Fin d, 1 / (2 * c ^ 2) * (a * n j) * t i j) = 0 := by
    have h1 : (∑ j : Fin d, 1 / (2 * c ^ 2) * (a * n j) * t i j) =
        ∑ j : Fin d, t i j * (1 / (2 * c ^ 2) * a * n j) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, sum_tangent_normal (ht_n i)]
  ext w₁ w₂
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), Matrix.one_apply,
    phasicLeftEigenvectorMatrix_def, phasicRightEigenvectorMatrix_def]
  rcases w₁ with u₁ | i₁ | u₁ <;> rcases w₂ with u₂ | i₂ | u₂
  · cases u₁; cases u₂; simp only [Matrix.of_apply, ↓reduceIte]; rw [hpair]; field_simp [hρ, hc]
    ring
  · cases u₁; simp only [Matrix.of_apply, reduceCtorEq, ↓reduceIte, mul_zero, add_zero]
    exact htan _ i₂
  · cases u₁; cases u₂; simp only [Matrix.of_apply, reduceCtorEq, ↓reduceIte]; rw [hpair]
    field_simp [hρ, hc]; ring
  · cases u₂; simp only [Matrix.of_apply, reduceCtorEq, ↓reduceIte, zero_mul, add_zero]
    exact sum_tangent_normal (ht_n i₁) (-(c / ρ))
  · simp only [Matrix.of_apply, Sum.inr.injEq, Sum.inl.injEq, mul_zero, add_zero]
    rw [← inner_eq_sum_euclidean]; exact (orthonormal_iff_ite.1 ht_orth) i₁ i₂
  · cases u₂; simp only [Matrix.of_apply, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_mul,
      add_zero]; exact sum_tangent_normal (ht_n i₁) (c / ρ)
  · cases u₁; cases u₂; simp only [Matrix.of_apply, reduceCtorEq, ↓reduceIte]; rw [hpair]
    field_simp [hρ, hc]; ring
  · cases u₁; simp only [Matrix.of_apply, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_zero,
      add_zero]; exact htan _ i₂
  · cases u₁; cases u₂; simp only [Matrix.of_apply, ↓reduceIte]; rw [hpair]; field_simp [hρ, hc]
    ring

/-- Single-phase eigenvalue decomposition
$\mathbf{L}_{k,n} \mathbf{B}_{k,n} \mathbf{R}_{k,n} = \mathbf{\Lambda}_{k,n}$. -/
theorem phasicLeftEigenvectorMatrix_mul_phasicBlockB_mul_phasicRightEigenvectorMatrix {d : ℕ}
    (v n : EuclideanSpace ℝ (Fin d)) (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (ρ c : ℝ)
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hρ : ρ ≠ 0) (hc : c ≠ 0) :
    phasicLeftEigenvectorMatrix n t ρ c * phasicBlockB v n ρ c *
        phasicRightEigenvectorMatrix n t ρ c =
      Matrix.diagonal (fun
        | Sum.inl () => phasicNormalVel v n - c
        | Sum.inr (Sum.inl _) => phasicNormalVel v n
        | Sum.inr (Sum.inr ()) => phasicNormalVel v n + c) := by
  let lam : PhaseWaveIdx d → ℝ
    | Sum.inl () => phasicNormalVel v n - c
    | Sum.inr (Sum.inl _) => phasicNormalVel v n
    | Sum.inr (Sum.inr ()) => phasicNormalVel v n + c
  have hBR : phasicBlockB v n ρ c * phasicRightEigenvectorMatrix n t ρ c =
      phasicRightEigenvectorMatrix n t ρ c * Matrix.diagonal lam := by
    ext x w
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
      PUnit.default_eq_unit, Matrix.mul_diagonal, phasicRightEigenvectorMatrix_def]
    rcases x with j | u₁ <;> rcases w with u₂ | i | u₂
    · cases u₂
      simp only [phasicBlockB_inl_inl, phasicBlockB_inl_inr, Matrix.of_apply, lam]
      rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [Ne.symm hm]) (by simp)]
      simp only [↓reduceIte]; field_simp [hρ]; ring
    · simp only [phasicBlockB_inl_inl, phasicBlockB_inl_inr, Matrix.of_apply, mul_zero, add_zero,
        lam]
      rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [Ne.symm hm]) (by simp)]
      simp only [↓reduceIte]; ring
    · cases u₂
      simp only [phasicBlockB_inl_inl, phasicBlockB_inl_inr, Matrix.of_apply, lam]
      rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [Ne.symm hm]) (by simp)]
      simp only [↓reduceIte]; field_simp [hρ]
    · cases u₁; cases u₂
      simp only [phasicBlockB_inr_inl, phasicBlockB_inr_inr, Matrix.of_apply, lam]
      rw [sum_normal_pair hn]; field_simp [hρ]; ring
    · cases u₁; simp only [phasicBlockB_inr_inl, phasicBlockB_inr_inr, Matrix.of_apply, mul_zero,
        zero_mul, add_zero, lam]
      have h1 : (∑ j : Fin d, ρ * c ^ 2 * n j * t i j) =
          ∑ j : Fin d, t i j * (ρ * c ^ 2 * n j) := Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, sum_tangent_normal (ht_n i)]
    · cases u₁; cases u₂
      simp only [phasicBlockB_inr_inl, phasicBlockB_inr_inr, Matrix.of_apply, lam]
      rw [sum_normal_pair hn]; field_simp [hρ]; ring
  rw [Matrix.mul_assoc, hBR, ← Matrix.mul_assoc,
    phasicLeftEigenvectorMatrix_mul_phasicRightEigenvectorMatrix n t ρ c hn ht_n ht_orth hρ hc,
    Matrix.one_mul]

/-- Full right eigenvector matrix $\mathbf{R}_n$ whose columns are indexed by `WaveIdx K d`. -/
def rightEigenvectorMatrix {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) :
    Matrix (TransportIdx K d) (WaveIdx K d) ℝ :=
  Matrix.of fun x w ↦ match w with
    | Sum.inl l => rightMaterialVec n v VI α ρ p c P l x
    | Sum.inr (k, Sum.inl ()) => rightAcousticVec n ρ c k (-1) x
    | Sum.inr (k, Sum.inr (Sum.inl i)) => rightTransportVec t k i x
    | Sum.inr (k, Sum.inr (Sum.inr ())) => rightAcousticVec n ρ c k 1 x

theorem rightEigenvectorMatrix_def {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) :
    rightEigenvectorMatrix n t v VI α ρ p c P = Matrix.of fun x w ↦ match w with
      | Sum.inl l => rightMaterialVec n v VI α ρ p c P l x
      | Sum.inr (k, Sum.inl ()) => rightAcousticVec n ρ c k (-1) x
      | Sum.inr (k, Sum.inr (Sum.inl i)) => rightTransportVec t k i x
      | Sum.inr (k, Sum.inr (Sum.inr ())) => rightAcousticVec n ρ c k 1 x := by rfl

/-- Full left eigenvector matrix $\mathbf{L}_n$ whose rows are indexed by `WaveIdx K d`. -/
def leftEigenvectorMatrix {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) :
    Matrix (WaveIdx K d) (TransportIdx K d) ℝ :=
  Matrix.of fun w x ↦ match w with
    | Sum.inl l => leftMaterialVec n v VI α c l x
    | Sum.inr (k, Sum.inl ()) => leftAcousticVec n v VI α ρ p c P k (-1) x
    | Sum.inr (k, Sum.inr (Sum.inl i)) => leftTransportVec t k i x
    | Sum.inr (k, Sum.inr (Sum.inr ())) => leftAcousticVec n v VI α ρ p c P k 1 x

theorem leftEigenvectorMatrix_def {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) :
    leftEigenvectorMatrix n t v VI α ρ p c P = Matrix.of fun w x ↦ match w with
      | Sum.inl l => leftMaterialVec n v VI α c l x
      | Sum.inr (k, Sum.inl ()) => leftAcousticVec n v VI α ρ p c P k (-1) x
      | Sum.inr (k, Sum.inr (Sum.inl i)) => leftTransportVec t k i x
      | Sum.inr (k, Sum.inr (Sum.inr ())) => leftAcousticVec n v VI α ρ p c P k 1 x := by rfl

private theorem dotProduct_leftMaterial_rightMaterial {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (l₁ l₂ : Fin (K - 1))
    (hα : ∀ k, α k ≠ 0) (hσ : ∀ k, acousticShift (v k) VI n (c k) ≠ 0) :
    dotProduct (leftMaterialVec n v VI α c l₁) (rightMaterialVec n v VI α ρ p c P l₂) =
      if l₁ = l₂ then 1 else 0 := by
  rw [dotProduct, sum_transportIdx]
  have hκ := kappaZero_ne_zero hα hσ
  simp only [leftMaterialVec_inl, rightMaterialVec_inl, leftMaterialVec_inr, zero_mul,
    Finset.sum_const_zero, add_zero]
  by_cases hl : l₁ = l₂
  · subst hl; simp [Finset.sum_ite_eq', inv_mul_cancel₀ hκ]
  · simp [hl, Ne.symm hl]

private theorem dotProduct_leftTransport_rightTransport {K d : ℕ}
    (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K) (i₁ i₂ : Fin (d - 1))
    (ht_orth : Orthonormal ℝ t) :
    dotProduct (leftTransportVec (K := K) t k₁ i₁) (rightTransportVec t k₂ i₂) =
      if k₁ = k₂ ∧ i₁ = i₂ then 1 else 0 := by
  rw [dotProduct, sum_transportIdx, leftTransportVec_eq_rightTransportVec]
  simp only [rightTransportVec_inl, mul_zero, Finset.sum_const_zero, zero_add,
    rightTransportVec_inr_inl, rightTransportVec_inr_inr, add_zero]
  have hterm : ∀ m : Fin K,
      (∑ j : Fin d, (if m = k₁ then t i₁ j else 0) * (if m = k₂ then t i₂ j else 0)) =
      if m = k₁ ∧ k₁ = k₂ then inner ℝ (t i₁) (t i₂) else 0 := fun m ↦ by
    by_cases hm : m = k₁ <;> by_cases hk : k₁ = k₂
    · subst hm hk; simp [inner_eq_sum_euclidean]
    · simp [hm, hk]
    · simp [hm]
    · simp [hm]
  simp_rw [hterm]
  by_cases hk : k₁ = k₂
  · subst hk; simp [(orthonormal_iff_ite.1 ht_orth) i₁ i₂]
  · simp [hk]

private theorem dotProduct_leftTransport_rightMaterial {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (k : Fin K) (i : Fin (d - 1))
    (l : Fin (K - 1)) (ht_n : inner ℝ (t i) n = 0) :
    dotProduct (leftTransportVec t k i) (rightMaterialVec n v VI α ρ p c P l) = 0 := by
  rw [dotProduct, sum_transportIdx, leftTransportVec_eq_rightTransportVec]
  simp only [rightTransportVec_inl, zero_mul, Finset.sum_const_zero, zero_add,
    rightTransportVec_inr_inl, rightMaterialVec_inr_inl, rightTransportVec_inr_inr, add_zero]
  exact sum_ite_phase_tangent ht_n k _

private theorem dotProduct_leftTransport_rightAcoustic {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (ρ c : Fin K → ℝ) (k₁ k₂ : Fin K) (i : Fin (d - 1)) (sgn : ℝ)
    (ht_n : inner ℝ (t i) n = 0) :
    dotProduct (leftTransportVec t k₁ i) (rightAcousticVec n ρ c k₂ sgn) = 0 := by
  rw [dotProduct, sum_transportIdx, leftTransportVec_eq_rightTransportVec]
  simp only [rightTransportVec_inl, zero_mul, Finset.sum_const_zero, zero_add,
    rightTransportVec_inr_inl, rightAcousticVec_inr_inl, rightTransportVec_inr_inr, add_zero]
  have hterm : ∀ m : Fin K,
      (∑ j : Fin d, (if m = k₁ then t i j else 0) *
        (if m = k₂ then sgn * (c k₂ / ρ k₂) * n j else 0)) = 0 := fun m ↦ by
    by_cases hm : m = k₁ <;> by_cases hk : m = k₂ <;> simp [hm, hk, sum_tangent_normal ht_n]
  simp_rw [hterm]; simp

private theorem dotProduct_leftAcoustic_rightTransport {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ) (k₁ k₂ : Fin K) (sgn : ℝ)
    (i : Fin (d - 1)) (ht_n : inner ℝ (t i) n = 0) :
    dotProduct (leftAcousticVec n v VI α ρ p c P k₁ sgn) (rightTransportVec t k₂ i) = 0 := by
  rw [dotProduct, sum_transportIdx]
  simp only [leftAcousticVec_inl, rightTransportVec_inl, mul_zero, Finset.sum_const_zero,
    zero_add, leftAcousticVec_inr_inl, rightTransportVec_inr_inl, leftAcousticVec_inr_inr,
    rightTransportVec_inr_inr, add_zero]
  have hterm : ∀ m : Fin K,
      (∑ j : Fin d, (if m = k₁ then 1 / (2 * c k₁ ^ 2) * (sgn * c k₁ * ρ k₁ * n j) else 0) *
        (if m = k₂ then t i j else 0)) = 0 := fun m ↦ by
    by_cases hm : m = k₁ <;> by_cases hk : m = k₂
    · have h21 : k₂ = k₁ := hk.symm.trans hm
      rw [hm, h21]; simp only [↓reduceIte]
      have h1 : (∑ j : Fin d, 1 / (2 * c k₁ ^ 2) * (sgn * c k₁ * ρ k₁ * n j) * t i j) =
          ∑ j : Fin d, t i j * (1 / (2 * c k₁ ^ 2) * (sgn * c k₁ * ρ k₁) * n j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, sum_tangent_normal ht_n]
    · subst hm; simp [hk]
    · simp [hm]
    · simp [hm]
  simp_rw [hterm]; simp

private theorem dotProduct_leftAcoustic_rightAcoustic {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (k₁ k₂ : Fin K) (s₁ s₂ : ℝ) (hn : ‖n‖ = 1) (hρ : ρ k₁ ≠ 0) (hc : c k₁ ≠ 0) :
    dotProduct (leftAcousticVec n v VI α ρ p c P k₁ s₁) (rightAcousticVec n ρ c k₂ s₂) =
      if k₁ = k₂ then (1 + s₁ * s₂) / 2 else 0 := by
  rw [dotProduct, sum_transportIdx]
  simp only [leftAcousticVec_inl, rightAcousticVec_inl, mul_zero, Finset.sum_const_zero,
    zero_add, leftAcousticVec_inr_inl, rightAcousticVec_inr_inl, leftAcousticVec_inr_inr,
    rightAcousticVec_inr_inr]
  have hterm : ∀ m : Fin K,
      ((∑ j : Fin d, (if m = k₁ then 1 / (2 * c k₁ ^ 2) * (s₁ * c k₁ * ρ k₁ * n j) else 0) *
          (if m = k₂ then s₂ * (c k₂ / ρ k₂) * n j else 0)) +
        (if m = k₁ then 1 / (2 * c k₁ ^ 2) else 0) * (if m = k₂ then c k₂ ^ 2 else 0)) =
      if m = k₁ ∧ k₁ = k₂ then (1 + s₁ * s₂) / 2 else 0 := fun m ↦ by
    by_cases hm : m = k₁ <;> by_cases hk : k₁ = k₂
    · rw [hm, hk]; simp only [and_self, ↓reduceIte]
      have h1 : (∑ j : Fin d, 1 / (2 * c k₂ ^ 2) * (s₁ * c k₂ * ρ k₂ * n j) *
          (s₂ * (c k₂ / ρ k₂) * n j)) =
          ∑ j : Fin d, ((1 / (2 * c k₂ ^ 2) * (s₁ * c k₂ * ρ k₂)) * n j) *
            ((s₂ * (c k₂ / ρ k₂)) * n j) := Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, sum_normal_pair hn]; field_simp [hk ▸ hρ, hk ▸ hc]; ring
    · simp [hm, hk]
    · simp [hm]
    · simp [hm]
  simp_rw [hterm]; by_cases hk : k₁ = k₂ <;> simp [hk]

private theorem dotProduct_leftAcoustic_rightMaterial {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (k : Fin K) (sgn : ℝ) (l : Fin (K - 1)) (hn : ‖n‖ = 1)
    (hα : α k ≠ 0) (hc : c k ≠ 0) (hσ : acousticShift (v k) VI n (c k) ≠ 0)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    dotProduct (leftAcousticVec n v VI α ρ p c P k sgn)
      (rightMaterialVec n v VI α ρ p c P l) = 0 := by
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  set σ : Fin K → ℝ := fun m ↦ acousticShift (v m) VI n (c m)
  set κ₀ := kappaZero α σ
  let uCoeff : Fin K → ℝ := fun m ↦ κ₀ * ((gammaCoeff c m l - α m * betaCoeff α ρ p P m l) *
    driftVel (v m) VI n / (α m * σ m))
  let pCoeff : Fin K → ℝ := fun m ↦ κ₀ * ((α m * c m ^ 2 * betaCoeff α ρ p P m l -
    driftVel (v m) VI n ^ 2 * gammaCoeff c m l) * ρ m / (α m * σ m))
  rw [dotProduct, sum_transportIdx]
  simp only [leftAcousticVec_inl, rightMaterialVec_inl, leftAcousticVec_inr_inl,
    rightMaterialVec_inr_inl, leftAcousticVec_inr_inr, rightMaterialVec_inr_inr]
  have hsum1 : (∑ m : Fin (K - 1),
      (ρ k / (2 * c k ^ 2 * α k * σ k) * acousticCouplingCoeff n v VI α ρ p c P k m sgn) *
        (if m = l then κ₀ else 0)) =
      ρ k / (2 * c k ^ 2 * α k * σ k) *
        acousticCouplingCoeff n v VI α ρ p c P k l sgn * κ₀ := by simp [Finset.sum_ite_eq']
  have hA : (∑ m : Fin K, ∑ j : Fin d,
      (if m = k then 1 / (2 * c k ^ 2) * (sgn * c k * ρ k * n j) else 0) * (uCoeff m * n j)) =
      1 / (2 * c k ^ 2) * (sgn * c k * ρ k) * uCoeff k := by
    have hrew : ∀ m j,
        (if m = k then 1 / (2 * c k ^ 2) * (sgn * c k * ρ k * n j) else 0) * (uCoeff m * n j) =
        (if m = k then (1 / (2 * c k ^ 2) * (sgn * c k * ρ k)) * n j else 0) * (uCoeff m * n j) :=
      fun m j ↦ by split_ifs <;> ring
    simp_rw [hrew]; exact sum_ite_phase_normal hn k _ _
  have hB : (∑ m : Fin K, (if m = k then 1 / (2 * c k ^ 2) else 0) * pCoeff m) =
      1 / (2 * c k ^ 2) * pCoeff k := by
    rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hm]) (by simp)]; simp
  rw [hsum1, Finset.sum_add_distrib, hA, hB, acousticCouplingCoeff_def]
  dsimp only [uCoeff, pCoeff, κ₀, σ]
  field_simp [hα, hc, hσ]; rw [mul_zero]
  calc _ = kappaZero α (fun m ↦ acousticShift (v m) VI n (c m)) * ρ k *
        (α k * c k ^ 2 * betaCoeff α ρ p P k l * (1 - sgn ^ 2)) := by ring
    _ = 0 := by rw [hsgn_sq]; ring

/-- Biorthonormality $\mathbf{L}_n \mathbf{R}_n = \mathbf{I}$ of the full left and right
eigenvector matrices under unit normal `n`, orthonormal tangent frame `t ⊥ n`, nonzero `α`, `ρ`,
`c`, and non-resonance. -/
theorem leftEigenvectorMatrix_mul_rightEigenvectorMatrix {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hα : ∀ k, α k ≠ 0) (hρ : ∀ k, ρ k ≠ 0) (hc : ∀ k, c k ≠ 0)
    (hσ : ∀ k, acousticShift (v k) VI n (c k) ≠ 0) :
    leftEigenvectorMatrix n t v VI α ρ p c P *
        rightEigenvectorMatrix n t v VI α ρ p c P =
      (1 : Matrix (WaveIdx K d) (WaveIdx K d) ℝ) := by
  ext w₁ w₂; rw [Matrix.mul_apply, Matrix.one_apply]
  rcases w₁ with l₁ | ⟨k₁, u₁ | i₁ | u₁⟩ <;> rcases w₂ with l₂ | ⟨k₂, u₂ | i₂ | u₂⟩
  · simpa [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def, dotProduct] using
      dotProduct_leftMaterial_rightMaterial n v VI α ρ p c P l₁ l₂ hα hσ
  · cases u₂; simp [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def]
  · simp [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def]
  · cases u₂; simp [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def]
  · cases u₁; simpa [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def, dotProduct] using
      dotProduct_leftAcoustic_rightMaterial n v VI α ρ p c P k₁ (-1) l₂ hn (hα k₁) (hc k₁)
        (hσ k₁) (Or.inr rfl)
  · cases u₁; cases u₂
    have h1 := dotProduct_leftAcoustic_rightAcoustic n v VI α ρ p c P k₁ k₂ (-1) (-1) hn
      (hρ k₁) (hc k₁)
    by_cases hk : k₁ = k₂ <;>
      simp_all [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def, dotProduct]
  · cases u₁; simpa [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def, dotProduct] using
      dotProduct_leftAcoustic_rightTransport n t v VI α ρ p c P k₁ k₂ (-1) i₂ (ht_n i₂)
  · cases u₁; cases u₂
    have h1 := dotProduct_leftAcoustic_rightAcoustic n v VI α ρ p c P k₁ k₂ (-1) 1 hn
      (hρ k₁) (hc k₁)
    by_cases hk : k₁ = k₂ <;>
      simp_all [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def, dotProduct]
  · simpa [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def, dotProduct] using
      dotProduct_leftTransport_rightMaterial n t v VI α ρ p c P k₁ i₁ l₂ (ht_n i₁)
  · cases u₂; simpa [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def, dotProduct] using
      dotProduct_leftTransport_rightAcoustic n t ρ c k₁ k₂ i₁ (-1) (ht_n i₁)
  · have h1 := dotProduct_leftTransport_rightTransport (K := K) t k₁ k₂ i₁ i₂ ht_orth
    by_cases hk : k₁ = k₂ <;> by_cases hi : i₁ = i₂ <;>
      simp_all [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def, dotProduct]
  · cases u₂; simpa [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def, dotProduct] using
      dotProduct_leftTransport_rightAcoustic n t ρ c k₁ k₂ i₁ 1 (ht_n i₁)
  · cases u₁; simpa [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def, dotProduct] using
      dotProduct_leftAcoustic_rightMaterial n v VI α ρ p c P k₁ 1 l₂ hn (hα k₁) (hc k₁)
        (hσ k₁) (Or.inl rfl)
  · cases u₁; cases u₂
    have h1 := dotProduct_leftAcoustic_rightAcoustic n v VI α ρ p c P k₁ k₂ 1 (-1) hn
      (hρ k₁) (hc k₁)
    by_cases hk : k₁ = k₂ <;>
      simp_all [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def, dotProduct]
  · cases u₁; simpa [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def, dotProduct] using
      dotProduct_leftAcoustic_rightTransport n t v VI α ρ p c P k₁ k₂ 1 i₂ (ht_n i₂)
  · cases u₁; cases u₂
    have h1 := dotProduct_leftAcoustic_rightAcoustic n v VI α ρ p c P k₁ k₂ 1 1 hn
      (hρ k₁) (hc k₁)
    by_cases hk : k₁ = k₂ <;>
      simp_all [leftEigenvectorMatrix_def, rightEigenvectorMatrix_def, dotProduct]

/-- Dual biorthonormality $\mathbf{R}_n \mathbf{L}_n = \mathbf{I}$ obtained from
$\mathbf{L}_n \mathbf{R}_n = \mathbf{I}$ and the finite index equivalence `waveIdxEquiv`. -/
theorem rightEigenvectorMatrix_mul_leftEigenvectorMatrix {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hα : ∀ k, α k ≠ 0) (hρ : ∀ k, ρ k ≠ 0) (hc : ∀ k, c k ≠ 0)
    (hσ : ∀ k, acousticShift (v k) VI n (c k) ≠ 0) :
    rightEigenvectorMatrix n t v VI α ρ p c P *
        leftEigenvectorMatrix n t v VI α ρ p c P =
      (1 : Matrix (TransportIdx K d) (TransportIdx K d) ℝ) :=
  (Matrix.mul_eq_one_comm_of_equiv (waveIdxEquiv (pos_of_unit_normal hn))).mp
    (leftEigenvectorMatrix_mul_rightEigenvectorMatrix n t v VI α ρ p c P
      hn ht_n ht_orth hα hρ hc hσ)

/-- Full diagonalization $\mathbf{L}_n \mathbf{B}_n \mathbf{R}_n = \mathbf{\Lambda}_n$ of the
normal-projected primitive transport matrix under non-resonance. -/
theorem leftEigenvectorMatrix_mul_transportMatrix_mul_rightEigenvectorMatrix {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hα : ∀ k, α k ≠ 0) (hρ : ∀ k, ρ k ≠ 0) (hc : ∀ k, c k ≠ 0)
    (hσ : ∀ k, acousticShift (v k) VI n (c k) ≠ 0) :
    leftEigenvectorMatrix n t v VI α ρ p c P *
        transportMatrix n v VI α ρ p c P *
        rightEigenvectorMatrix n t v VI α ρ p c P =
      Matrix.diagonal (eigenvalueFun n v VI c) := by
  set B := transportMatrix n v VI α ρ p c P
  set R := rightEigenvectorMatrix n t v VI α ρ p c P
  set lam := eigenvalueFun n v VI c
  have hBR : B * R = R * Matrix.diagonal lam := by
    ext x w; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hcol : (∑ y : TransportIdx K d, B x y * R y w) = (B *ᵥ fun y ↦ R y w) x := rfl
    rw [hcol]
    rcases w with l | ⟨k, u | i | u⟩
    · have h1 := congr_fun
        (transportMatrix_mulVec_rightMaterialVec n v VI α ρ p c P l hn hα hρ hσ) x
      simpa [B, R, lam, rightEigenvectorMatrix_def, mul_comm] using h1
    · cases u
      have h1 := congr_fun
        (transportMatrix_mulVec_rightAcousticVec n v VI α ρ p c P k (-1) hn (hρ k) (Or.inr rfl)) x
      simpa [B, R, lam, rightEigenvectorMatrix_def, sub_eq_add_neg, neg_one_mul, mul_comm] using h1
    · have h1 := congr_fun
        (transportMatrix_mulVec_rightTransportVec n v VI α ρ p c P t k i (ht_n i)) x
      simpa [B, R, lam, rightEigenvectorMatrix_def, mul_comm] using h1
    · cases u
      have h1 := congr_fun
        (transportMatrix_mulVec_rightAcousticVec n v VI α ρ p c P k 1 hn (hρ k) (Or.inl rfl)) x
      simpa [B, R, lam, rightEigenvectorMatrix_def, one_mul, mul_comm] using h1
  rw [Matrix.mul_assoc, hBR, ← Matrix.mul_assoc,
    leftEigenvectorMatrix_mul_rightEigenvectorMatrix n t v VI α ρ p c P
      hn ht_n ht_orth hα hρ hc hσ,
    Matrix.one_mul]

/-- Linear independence of the columns of `rightEigenvectorMatrix` over $\mathbb{R}$. -/
theorem linearIndependent_rightEigenvectors {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hα : ∀ k, α k ≠ 0) (hρ : ∀ k, ρ k ≠ 0) (hc : ∀ k, c k ≠ 0)
    (hσ : ∀ k, acousticShift (v k) VI n (c k) ≠ 0) :
    LinearIndependent ℝ (fun w : WaveIdx K d ↦ fun x : TransportIdx K d ↦
      rightEigenvectorMatrix n t v VI α ρ p c P x w) := by
  set R := rightEigenvectorMatrix n t v VI α ρ p c P
  set L := leftEigenvectorMatrix n t v VI α ρ p c P
  have hLR := leftEigenvectorMatrix_mul_rightEigenvectorMatrix n t v VI α ρ p c P
    hn ht_n ht_orth hα hρ hc hσ
  rw [Fintype.linearIndependent_iff]; intro a ha w
  have hvec : R *ᵥ a = 0 := by
    ext x
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      using congr_fun ha x
  have hmul : (L * R) *ᵥ a = 0 := by rw [← Matrix.mulVec_mulVec, hvec, Matrix.mulVec_zero]
  rw [hLR, Matrix.one_mulVec] at hmul; exact congr_fun hmul w

/-- Linear independence of the rows of `leftEigenvectorMatrix` over $\mathbb{R}$. -/
theorem linearIndependent_leftEigenvectors {K d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (VI : EuclideanSpace ℝ (Fin d))
    (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hα : ∀ k, α k ≠ 0) (hρ : ∀ k, ρ k ≠ 0) (hc : ∀ k, c k ≠ 0)
    (hσ : ∀ k, acousticShift (v k) VI n (c k) ≠ 0) :
    LinearIndependent ℝ (fun w : WaveIdx K d ↦ leftEigenvectorMatrix n t v VI α ρ p c P w) := by
  set R := rightEigenvectorMatrix n t v VI α ρ p c P
  set L := leftEigenvectorMatrix n t v VI α ρ p c P
  have hLR := leftEigenvectorMatrix_mul_rightEigenvectorMatrix n t v VI α ρ p c P
    hn ht_n ht_orth hα hρ hc hσ
  rw [Fintype.linearIndependent_iff]; intro a ha w
  have hvec : a ᵥ* L = 0 := by
    ext x
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      using congr_fun ha x
  have hmul : (a ᵥ* L) ᵥ* R = 0 := by rw [hvec, Matrix.zero_vecMul]
  rw [Matrix.vecMul_vecMul, hLR, Matrix.vecMul_one] at hmul; exact congr_fun hmul w

/-- Hyperbolicity of `transportMatrix` formulated via non-vanishing `acousticShift`: for $K \ge 2$,
unit normal `n`, nonzero `α`, `ρ`, `c`, and `σ k ≠ 0`, there exist real wave speeds and
biorthonormal bases of right and left eigenvectors. -/
theorem hyperbolicity_transportMatrix_of_acousticShift_ne_zero {K d : ℕ} (hK : 2 ≤ K)
    (n : EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (hn : ‖n‖ = 1) (hα : ∀ k, α k ≠ 0) (hρ : ∀ k, ρ k ≠ 0) (hc : ∀ k, c k ≠ 0)
    (hσ : ∀ k, acousticShift (v k) VI n (c k) ≠ 0) :
    let B := transportMatrix n v VI α ρ p c P
    ∃ (lam : WaveIdx K d → ℝ)
      (R : Module.Basis (WaveIdx K d) ℝ (TransportIdx K d → ℝ))
      (L : Module.Basis (WaveIdx K d) ℝ (TransportIdx K d → ℝ)),
      (∀ lam₀ : ℝ, (B - lam₀ • 1).det = 0 ↔ ∃ w, lam w = lam₀) ∧
      (∀ w, B *ᵥ R w = lam w • R w) ∧ (∀ w, L w ᵥ* B = lam w • L w) ∧
      (∀ w₁ w₂, dotProduct (L w₁) (R w₂) = if w₁ = w₂ then 1 else 0) := by
  intro B
  let t := orthogonalTangentFrame n hn
  have ht_n := orthogonalTangentFrame_inner_normal n hn
  have ht_orth := orthonormal_orthogonalTangentFrame n hn
  let Rmat := rightEigenvectorMatrix n t v VI α ρ p c P
  let Lmat := leftEigenvectorMatrix n t v VI α ρ p c P
  have hLR := leftEigenvectorMatrix_mul_rightEigenvectorMatrix n t v VI α ρ p c P
    hn ht_n ht_orth hα hρ hc hσ
  have hRL := rightEigenvectorMatrix_mul_leftEigenvectorMatrix n t v VI α ρ p c P
    hn ht_n ht_orth hα hρ hc hσ
  let equivR : (TransportIdx K d → ℝ) ≃ₗ[ℝ] (WaveIdx K d → ℝ) :=
    { toFun := fun x ↦ Lmat *ᵥ x, invFun := fun y ↦ Rmat *ᵥ y
      map_add' := fun x y ↦ Matrix.mulVec_add Lmat x y
      map_smul' := fun r x ↦ Matrix.mulVec_smul Lmat r x
      left_inv := fun x ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hRL, Matrix.one_mulVec]
      right_inv := fun y ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hLR, Matrix.one_mulVec] }
  let equivL : (TransportIdx K d → ℝ) ≃ₗ[ℝ] (WaveIdx K d → ℝ) :=
    { toFun := fun x ↦ x ᵥ* Rmat, invFun := fun y ↦ y ᵥ* Lmat
      map_add' := fun x y ↦ Matrix.add_vecMul Rmat x y
      map_smul' := fun r x ↦ Matrix.smul_vecMul r x Rmat
      left_inv := fun x ↦ by dsimp only; rw [Matrix.vecMul_vecMul, hRL, Matrix.vecMul_one]
      right_inv := fun y ↦ by dsimp only; rw [Matrix.vecMul_vecMul, hLR, Matrix.vecMul_one] }
  let R := Module.Basis.ofEquivFun equivR
  let L := Module.Basis.ofEquivFun equivL
  have hR_col : ∀ w : WaveIdx K d, R w = fun x ↦ Rmat x w := fun w ↦ by
    rw [show R w = Rmat *ᵥ Pi.single w 1 from congr_fun (Module.Basis.coe_ofEquivFun equivR) w]
    ext x; simp [Matrix.mulVec_single]
  have hL_row : ∀ w : WaveIdx K d, L w = Lmat w := fun w ↦ by
    rw [show L w = Pi.single w 1 ᵥ* Lmat from congr_fun (Module.Basis.coe_ofEquivFun equivL) w]
    ext x; simp [Matrix.single_vecMul]
  refine ⟨eigenvalueFun n v VI c, R, L, ?_, ?_, ?_, ?_⟩
  · intro lam₀
    rw [det_transportMatrix_sub_scalar_eq_zero_iff hK n v VI α ρ p c P lam₀ hn hρ]
    constructor
    · rintro (rfl | ⟨k, ⟨hd2, rfl⟩ | rfl | rfl⟩)
      · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
      · exact ⟨Sum.inr (k, Sum.inr (Sum.inl ⟨0, by omega⟩)), rfl⟩
      · exact ⟨Sum.inr (k, Sum.inr (Sum.inr ())), rfl⟩
      · exact ⟨Sum.inr (k, Sum.inl ()), rfl⟩
    · rintro ⟨l | ⟨k, u | i | u⟩, rfl⟩
      · exact Or.inl rfl
      · cases u; exact Or.inr ⟨k, Or.inr (Or.inr rfl)⟩
      · exact Or.inr ⟨k, Or.inl ⟨by have := i.isLt; omega, rfl⟩⟩
      · cases u; exact Or.inr ⟨k, Or.inr (Or.inl rfl)⟩
  · intro w; rw [hR_col w]
    rcases w with l | ⟨k, u | i | u⟩
    · simpa [B, Rmat, rightEigenvectorMatrix_def] using
        transportMatrix_mulVec_rightMaterialVec n v VI α ρ p c P l hn hα hρ hσ
    · cases u; simpa [B, Rmat, rightEigenvectorMatrix_def, sub_eq_add_neg, neg_one_mul] using
        transportMatrix_mulVec_rightAcousticVec n v VI α ρ p c P k (-1) hn (hρ k) (Or.inr rfl)
    · simpa [B, Rmat, rightEigenvectorMatrix_def] using
        transportMatrix_mulVec_rightTransportVec n v VI α ρ p c P t k i (ht_n i)
    · cases u; simpa [B, Rmat, rightEigenvectorMatrix_def, one_mul] using
        transportMatrix_mulVec_rightAcousticVec n v VI α ρ p c P k 1 hn (hρ k) (Or.inl rfl)
  · intro w; rw [hL_row w]
    rcases w with l | ⟨k, u | i | u⟩
    · rw [show Lmat (Sum.inl l) = leftMaterialVec n v VI α c l from funext fun _ ↦ rfl]
      exact vecMul_leftMaterialVec_transportMatrix n v VI α ρ p c P l
    · cases u
      rw [show Lmat (Sum.inr (k, Sum.inl ())) = leftAcousticVec n v VI α ρ p c P k (-1) from
        funext fun _ ↦ rfl, eigenvalueFun_inr_inl]
      simpa [B, sub_eq_add_neg, neg_one_mul] using vecMul_leftAcousticVec_transportMatrix n v VI α ρ
        p c P k (-1) hn (hα k) (hρ k) (hc k) (hσ k) (Or.inr rfl)
    · rw [show Lmat (Sum.inr (k, Sum.inr (Sum.inl i))) = leftTransportVec t k i from
        funext fun _ ↦ rfl]
      exact vecMul_leftTransportVec_transportMatrix n v VI α ρ p c P t k i (ht_n i)
    · cases u
      rw [show Lmat (Sum.inr (k, Sum.inr (Sum.inr ()))) = leftAcousticVec n v VI α ρ p c P k 1 from
        funext fun _ ↦ rfl, eigenvalueFun_inr_inr_inr]
      simpa [B, one_mul] using vecMul_leftAcousticVec_transportMatrix n v VI α ρ p c P k 1 hn
        (hα k) (hρ k) (hc k) (hσ k) (Or.inl rfl)
  · intro w₁ w₂; rw [hL_row w₁, hR_col w₂]
    simpa [Lmat, Rmat, Matrix.mul_apply, dotProduct, Matrix.one_apply] using
      congr_arg (fun M ↦ M w₁ w₂) hLR

/-- Hyperbolicity of `transportMatrix` under the non-resonance condition
$V_{I,n} \neq v_{k,n} \pm c_k$: for $K \ge 2$, unit normal `n`, and nonzero `α`, `ρ`, `c`,
all eigenvalues are real and there exist biorthonormal bases of right and left eigenvectors. -/
theorem hyperbolicity_transportMatrix {K d : ℕ} (hK : 2 ≤ K)
    (n : EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)
    (hn : ‖n‖ = 1) (hα : ∀ k, α k ≠ 0) (hρ : ∀ k, ρ k ≠ 0) (hc : ∀ k, c k ≠ 0)
    (hnonres : ∀ k, interfacialNormalVel VI n ≠ phasicNormalVel (v k) n + c k ∧
      interfacialNormalVel VI n ≠ phasicNormalVel (v k) n - c k) :
    let B := transportMatrix n v VI α ρ p c P
    ∃ (lam : WaveIdx K d → ℝ)
      (R : Module.Basis (WaveIdx K d) ℝ (TransportIdx K d → ℝ))
      (L : Module.Basis (WaveIdx K d) ℝ (TransportIdx K d → ℝ)),
      (∀ lam₀ : ℝ, (B - lam₀ • 1).det = 0 ↔ ∃ w, lam w = lam₀) ∧
      (∀ w, B *ᵥ R w = lam w • R w) ∧ (∀ w, L w ᵥ* B = lam w • L w) ∧
      (∀ w₁ w₂, dotProduct (L w₁) (R w₂) = if w₁ = w₂ then 1 else 0) :=
  hyperbolicity_transportMatrix_of_acousticShift_ne_zero hK n v VI α ρ p c P hn hα hρ hc
    (fun k ↦ (acousticShift_ne_zero_iff (v k) VI n (c k)).2 (hnonres k))

/-! ### Concrete counterexample witnesses and benchmark instantiation -/

/-- Concrete one-dimensional two-phase witness showing that the explicit right acoustic
eigenvectors are neither unit-norm nor mutually orthogonal under the Euclidean inner product
(they are biorthonormal to the left eigenvectors rather than Euclidean-orthonormal). -/
theorem not_orthonormal_rightEigenvectors_witness :
    let n : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
    let ρ : Fin 2 → ℝ := fun _ ↦ 1
    let c₁ : Fin 2 → ℝ := fun _ ↦ 1
    let c₂ : Fin 2 → ℝ := ![2, 1]
    let r₁_plus := rightAcousticVec n ρ c₁ ⟨0, by decide⟩ 1
    let r₂_plus := rightAcousticVec n ρ c₂ ⟨0, by decide⟩ 1
    let r₂_minus := rightAcousticVec n ρ c₂ ⟨0, by decide⟩ (-1)
    ‖n‖ = 1 ∧ dotProduct r₁_plus r₁_plus = 2 ∧ dotProduct r₁_plus r₁_plus ≠ 1 ∧
      dotProduct r₂_plus r₂_minus = 12 ∧ dotProduct r₂_plus r₂_minus ≠ 0 := by
  intro n ρ c₁ c₂ r₁_plus r₂_plus r₂_minus
  have hn : ‖n‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [n]
  have h1 : dotProduct r₁_plus r₁_plus = 2 := by
    rw [dotProduct, sum_transportIdx]
    simp only [r₁_plus, rightAcousticVec_inl, rightAcousticVec_inr_inl, rightAcousticVec_inr_inr]
    simp [n, c₁, ρ, Fin.sum_univ_two]; norm_num
  have h2 : dotProduct r₂_plus r₂_minus = 12 := by
    rw [dotProduct, sum_transportIdx]
    simp only [r₂_plus, r₂_minus, rightAcousticVec_inl, rightAcousticVec_inr_inl,
      rightAcousticVec_inr_inr]
    simp [n, c₂, ρ, Fin.sum_univ_two]; norm_num
  exact ⟨hn, h1, by norm_num [h1], h2, by norm_num [h2]⟩

/-- Concrete non-resonant two-phase witness showing that using the alternative coupling coefficient
$(\alpha_k c_k \beta_{k,l} - \delta_k^n \gamma_{k,l})(c_k + \delta_k^n)$ fails the forward
acoustic left-eigenvector equation, whereas `leftAcousticVec` satisfies it identically. -/
theorem not_leftEigenvector_paper_coeff_witness :
    let n : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
    let v : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![(WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 3),
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 0)]
    let VI : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 0)
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let ρ : Fin 2 → ℝ := ![1, 1]
    let p : Fin 2 → ℝ := ![1, 1]
    let c : Fin 2 → ℝ := ![1, 1]
    let P : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let k : Fin 2 := ⟨0, by decide⟩
    let l : Fin 1 := ⟨0, by decide⟩
    let δ := driftVel (v k) VI n
    let σ := acousticShift (v k) VI n (c k)
    let a_paper := (α k * c k * betaCoeff α ρ p P k l - δ * gammaCoeff c k l) * (c k + δ)
    let l_paper : TransportIdx 2 1 → ℝ := fun
      | Sum.inl _ => ρ k / (2 * c k ^ 2 * α k * σ) * a_paper
      | Sum.inr (k', Sum.inl j) =>
          if k' = k then 1 / (2 * c k ^ 2) * (1 * c k * ρ k * n j) else 0
      | Sum.inr (k', Sum.inr ()) => if k' = k then 1 / (2 * c k ^ 2) else 0
    let B := transportMatrix n v VI α ρ p c P
    (∀ m, acousticShift (v m) VI n (c m) ≠ 0) ∧
      l_paper ᵥ* B ≠ (phasicNormalVel (v k) n + c k) • l_paper ∧
      leftAcousticVec n v VI α ρ p c P k 1 ᵥ* B =
        (phasicNormalVel (v k) n + c k) • leftAcousticVec n v VI α ρ p c P k 1 := by
  intro n v VI α ρ p c P k l δ σ a_paper l_paper B
  have hn : ‖n‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [n]
  have hδ : δ = 3 := by
    simp [δ, driftVel_def, phasicNormalVel_def, interfacialNormalVel_def,
      inner_eq_sum_euclidean, v, VI, n, k]
  have hσ : σ = 8 := by
    rw [show σ = δ ^ 2 - c k ^ 2 from acousticShift_def (v k) VI n (c k), hδ]
    simp [c, k]; norm_num
  have hσ_all : ∀ m, acousticShift (v m) VI n (c m) ≠ 0 := by
    intro m; fin_cases m
    · change σ ≠ 0; rw [hσ]; norm_num
    · simp [acousticShift_def, driftVel_def, phasicNormalVel_def, interfacialNormalVel_def,
        inner_eq_sum_euclidean, v, VI, n, c]
  have hne : l_paper ᵥ* B ≠ (phasicNormalVel (v k) n + c k) • l_paper := by
    intro heq
    have h0 := congr_fun heq (Sum.inl l)
    rw [Matrix.vecMul, dotProduct, sum_transportIdx, Pi.smul_apply, smul_eq_mul] at h0
    simp only [l_paper, B, transportMatrix_inl_inl, transportMatrix_inr_inl, couplingBlockA_inl,
      couplingBlockA_inr] at h0
    simp [a_paper, hδ, hσ, betaCoeff_def, gammaCoeff_def, phasicNormalVel_def,
      interfacialNormalVel_def, driftVel_def, inner_eq_sum_euclidean, Fin.sum_univ_two,
      n, v, VI, α, ρ, p, c, P, k, l] at h0
    norm_num at h0
  refine ⟨hσ_all, hne, ?_⟩
  simpa [B, one_mul] using vecMul_leftAcousticVec_transportMatrix n v VI α ρ p c P k 1 hn
    (by simp [α, k]) (by simp [ρ, k]) (by simp [c, k]) (hσ_all k) (Or.inl rfl)

/-- Intended-domain hyperbolicity instantiation of `transportMatrix` at the four-component
isothermal benchmark left state `table3LeftPrim` with unit normal $n = 1$, vanishing interfacial
velocity, and uniform interfacial pressure $10^5$. -/
theorem table3LeftPrim_hyperbolicity_witness :
    let n : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
    let w := table3LeftPrim
    let eos := table3IsothermalEos
    let VI : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 0)
    let p : Fin 4 → ℝ := fun k ↦ (eos k).pressure (w.rho k)
    let c : Fin 4 → ℝ := fun k ↦ (eos k).soundSpeed (w.rho k)
    let P : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 100000
    ∃ (lam : WaveIdx 4 1 → ℝ)
      (R : Module.Basis (WaveIdx 4 1) ℝ (TransportIdx 4 1 → ℝ))
      (L : Module.Basis (WaveIdx 4 1) ℝ (TransportIdx 4 1 → ℝ)),
      (∀ lam₀ : ℝ, (transportMatrix n w.vel VI w.alpha w.rho p c P - lam₀ • 1).det = 0 ↔
        ∃ idx, lam idx = lam₀) ∧
      (∀ idx, transportMatrix n w.vel VI w.alpha w.rho p c P *ᵥ R idx = lam idx • R idx) ∧
      (∀ idx, L idx ᵥ* transportMatrix n w.vel VI w.alpha w.rho p c P = lam idx • L idx) ∧
      (∀ i j, dotProduct (L i) (R j) = if i = j then 1 else 0) := by
  intro n w eos VI p c P
  have hn : ‖n‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [n]
  have hα : ∀ k, w.alpha k ≠ 0 := fun k ↦ isSaturated_ne_zero isSaturated_table3LeftPrim k
  have hρ : ∀ k, w.rho k ≠ 0 := fun k ↦ (table3LeftPrim_rho_pos k).ne'
  have hc : ∀ k, c k ≠ 0 := fun k ↦ ((eos k).soundSpeed_pos (table3LeftPrim_rho_pos k)).ne'
  have hnonres : ∀ k, interfacialNormalVel VI n ≠ phasicNormalVel (w.vel k) n + c k ∧
      interfacialNormalVel VI n ≠ phasicNormalVel (w.vel k) n - c k := by
    intro k
    have hVI : interfacialNormalVel VI n = 0 := by
      simp [interfacialNormalVel_def, inner_eq_sum_euclidean, VI, n]
    have hv : phasicNormalVel (w.vel k) n = 60 := by
      rw [phasicNormalVel_def, inner_eq_sum_euclidean]
      simp [w, table3LeftPrim_vel, n]
    have hc_eq : c k = table3SoundSpeed k := table3IsothermalEos_soundSpeed k (w.rho k)
    rw [hVI, hv, hc_eq, table3SoundSpeed_def]
    fin_cases k <;> norm_num
  exact hyperbolicity_transportMatrix (by decide : 2 ≤ 4) n w.vel VI w.alpha w.rho p c P
    hn hα hρ hc hnonres

end EigenvectorsAndHyperbolicity

end Papers.arxiv_2407_06919
