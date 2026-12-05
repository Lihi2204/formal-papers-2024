module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Definitions, Triangular Jacobians, and Regularity for Sequential Gradient Flows

Foundational definitions, lower-triangular Jacobian eigenvalue characterizations, periodicity, and
global Lipschitz bounds for causal sequential gradient-like particle systems on $(\mathbb{S}^1)^n$
from Section 5.2 of Karagodin, Polyanskiy, and Rigollet (`arXiv:2411.04990v1`).

## Main declarations

- `Papers.«arxiv-2411.04990».extendByZero`, `Papers.«arxiv-2411.04990».extendByZeroCLM`,
  `Papers.«arxiv-2411.04990».seqGradField`, `Papers.«arxiv-2411.04990».seqGradPrefixField`,
  `Papers.«arxiv-2411.04990».IsSeqGradSolution`,
  `Papers.«arxiv-2411.04990».IsSeqGradForwardSolution`: sequential gradient-like vector field
  $f_k(\phi) = -Z_k(\phi)^{-1} \partial_{\phi_k} E_k(\phi)$, its $m$-particle prefix truncation,
  and global/forward ODE solution predicates.
- `Papers.«arxiv-2411.04990».IsStronglyStableCritPt`,
  `Papers.«arxiv-2411.04990».IsStronglyUnstableCritPt`,
  `Papers.«arxiv-2411.04990».charpoly_fderiv_causal`,
  `Papers.«arxiv-2411.04990».isStronglyStableCritPt_causal_iff`,
  `Papers.«arxiv-2411.04990».isStronglyUnstableCritPt_causal_iff`: strong stability/instability of
  equilibria and lower-triangular characteristic polynomial factorization for causal maps.
- `Papers.«arxiv-2411.04990».addCircleTorusMeasure`,
  `Papers.«arxiv-2411.04990».sphereCircleTorusMeasure`: product Haar and uniform spherical
  measures on the $n$-torus.
- `Papers.«arxiv-2411.04990».causal_seqGradPrefixField`,
  `Papers.«arxiv-2411.04990».periodic_seqGradPrefixField`,
  `Papers.«arxiv-2411.04990».contDiff_one_seqGradPrefixField`,
  `Papers.«arxiv-2411.04990».lipschitzWith_of_contDiff_one_periodic`: causality, $2\pi$-periodicity,
  $C^1$ regularity, and global Lipschitz continuity of `seqGradPrefixField` under $E_k \in C^2$ and
  $Z_k \in C^1$.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2411.04990v1`),
Section 5.2 (`Lemma \ref{lemma:convergence}`, lines 765–777) and Section
`\ref{sec:proof_lemma_convergence}` (lines 1618–1679).

## Formalization notes

- In `Lemma \ref{lemma:convergence}` (line 771), the energies $E_k$ are assumed $C^1$, whereas $C^1$
  regularity of the vector field `seqGradPrefixField` requires $E_k \in C^2$
  (`contDiff_one_seqGradPrefixField`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Polynomial Real Set Topology
open scoped BigOperators ContDiff ENNReal Matrix NNReal

/-! ### Sequential Gradient-Like Vector Fields and Stability Predicates -/

section Definitions

/-- Zero-padded extension of an $m$-particle configuration `u : Fin m → ℝ` to `Fin n → ℝ`. -/
def extendByZero {m n : ℕ} (u : Fin m → ℝ) (i : Fin n) : ℝ :=
  if h : i.val < m then u ⟨i.val, h⟩ else 0

/-- Definitional unfolding of `extendByZero`. -/
theorem extendByZero_def {m n : ℕ} (u : Fin m → ℝ) (i : Fin n) :
    extendByZero (n := n) u i = if h : i.val < m then u ⟨i.val, h⟩ else 0 := by
  rw [extendByZero]

/-- Below the prefix length `m`, `extendByZero` agrees with `u`. -/
@[simp, grind =]
theorem extendByZero_lt {m n : ℕ} (u : Fin m → ℝ) {i : Fin n} (hi : i.val < m) :
    extendByZero (n := n) u i = u ⟨i.val, hi⟩ := by
  rw [extendByZero_def, dite_eq_left]

/-- At or above the prefix length `m`, `extendByZero` evaluates to `0`. -/
@[simp]
theorem extendByZero_ge {m n : ℕ} (u : Fin m → ℝ) {i : Fin n} (hi : m ≤ i.val) :
    extendByZero (n := n) u i = 0 := by
  rw [extendByZero_def, dite_eq_right]
  exact fun hlt ↦ False.elim ((not_lt.mpr hi) hlt)

/-- For `m = n`, `extendByZero` is the identity map on `Fin n → ℝ`. -/
@[simp]
theorem extendByZero_self {n : ℕ} (u : Fin n → ℝ) :
    extendByZero (n := n) u = u := by
  ext i
  exact extendByZero_lt u i.isLt

/-- Sequential gradient-like vector field
$f_k(\phi) = -Z_k(\phi)^{-1} \partial_{\phi_k} E_k(\phi)$. -/
def seqGradField {n : ℕ} (E Z : Fin n → (Fin n → ℝ) → ℝ) (φ : Fin n → ℝ) (k : Fin n) : ℝ :=
  -(Z k φ)⁻¹ * deriv (fun s : ℝ ↦ E k (Function.update φ k s)) (φ k)

/-- Definitional unfolding of `seqGradField`. -/
theorem seqGradField_def {n : ℕ} (E Z : Fin n → (Fin n → ℝ) → ℝ) (φ : Fin n → ℝ) (k : Fin n) :
    seqGradField E Z φ k =
      -(Z k φ)⁻¹ * deriv (fun s : ℝ ↦ E k (Function.update φ k s)) (φ k) := by
  rw [seqGradField]

/-- Evaluation formula for `seqGradField`. -/
@[simp, grind =]
theorem seqGradField_apply {n : ℕ} (E Z : Fin n → (Fin n → ℝ) → ℝ) (φ : Fin n → ℝ)
    (k : Fin n) :
    seqGradField E Z φ k =
      -(Z k φ)⁻¹ * deriv (fun s : ℝ ↦ E k (Function.update φ k s)) (φ k) := by
  rw [seqGradField]

/-- Restriction of the sequential gradient-like vector field to the first `m` particles (`m ≤ n`).
By causality of `E` and `Z`, this coincides with the autonomous vector field governing the first
`m` coordinates. -/
def seqGradPrefixField {n : ℕ} (E Z : Fin n → (Fin n → ℝ) → ℝ) (m : ℕ) (hm : m ≤ n)
    (u : Fin m → ℝ) (k : Fin m) : ℝ :=
  seqGradField E Z (extendByZero u) ⟨k.val, k.isLt.trans_le hm⟩

/-- Definitional unfolding of `seqGradPrefixField`. -/
theorem seqGradPrefixField_def {n : ℕ} (E Z : Fin n → (Fin n → ℝ) → ℝ) (m : ℕ) (hm : m ≤ n)
    (u : Fin m → ℝ) (k : Fin m) :
    seqGradPrefixField E Z m hm u k =
      seqGradField E Z (extendByZero u) ⟨k.val, k.isLt.trans_le hm⟩ := by
  rw [seqGradPrefixField]

/-- Evaluation formula for `seqGradPrefixField`. -/
@[simp, grind =]
theorem seqGradPrefixField_apply {n : ℕ} (E Z : Fin n → (Fin n → ℝ) → ℝ) (m : ℕ) (hm : m ≤ n)
    (u : Fin m → ℝ) (k : Fin m) :
    seqGradPrefixField E Z m hm u k =
      seqGradField E Z (extendByZero u) ⟨k.val, k.isLt.trans_le hm⟩ := by
  rw [seqGradPrefixField]

/-- For `m = n`, `seqGradPrefixField E Z n le_rfl` equals `seqGradField E Z`. -/
@[simp]
theorem seqGradPrefixField_self {n : ℕ} (E Z : Fin n → (Fin n → ℝ) → ℝ) :
    seqGradPrefixField E Z n le_rfl = seqGradField E Z := by
  ext u k
  simp [seqGradPrefixField_apply]

/-- Global ODE solution predicate for the sequential gradient-like system on `Fin n → ℝ`. -/
def IsSeqGradSolution {n : ℕ} (E Z : Fin n → (Fin n → ℝ) → ℝ) (φ : ℝ → Fin n → ℝ) : Prop :=
  ∀ (t : ℝ) (k : Fin n), HasDerivAt (fun s : ℝ ↦ φ s k) (seqGradField E Z (φ t) k) t

/-- Definitional unfolding of `IsSeqGradSolution`. -/
theorem isSeqGradSolution_def {n : ℕ} (E Z : Fin n → (Fin n → ℝ) → ℝ) (φ : ℝ → Fin n → ℝ) :
    IsSeqGradSolution E Z φ =
      ∀ (t : ℝ) (k : Fin n), HasDerivAt (fun s : ℝ ↦ φ s k) (seqGradField E Z (φ t) k) t := by
  rw [IsSeqGradSolution]

/-- Characterization of `IsSeqGradSolution`. -/
@[simp, grind =]
theorem isSeqGradSolution_iff {n : ℕ} (E Z : Fin n → (Fin n → ℝ) → ℝ) (φ : ℝ → Fin n → ℝ) :
    IsSeqGradSolution E Z φ ↔
      ∀ (t : ℝ) (k : Fin n), HasDerivAt (fun s : ℝ ↦ φ s k) (seqGradField E Z (φ t) k) t := by
  rw [isSeqGradSolution_def]

/-- Forward ODE solution predicate on `[0, ∞)` (`Ici 0`) for the sequential gradient-like system. -/
def IsSeqGradForwardSolution {n : ℕ} (E Z : Fin n → (Fin n → ℝ) → ℝ)
    (φ : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), ∀ k : Fin n,
    HasDerivWithinAt (fun s : ℝ ↦ φ s k) (seqGradField E Z (φ t) k) (Ici 0) t

/-- Definitional unfolding of `IsSeqGradForwardSolution`. -/
theorem isSeqGradForwardSolution_def {n : ℕ} (E Z : Fin n → (Fin n → ℝ) → ℝ)
    (φ : ℝ → Fin n → ℝ) :
    IsSeqGradForwardSolution E Z φ =
      ∀ t ∈ Ici (0 : ℝ), ∀ k : Fin n,
        HasDerivWithinAt (fun s : ℝ ↦ φ s k) (seqGradField E Z (φ t) k) (Ici 0) t := by
  rw [IsSeqGradForwardSolution]

/-- Characterization of `IsSeqGradForwardSolution`. -/
@[simp, grind =]
theorem isSeqGradForwardSolution_iff {n : ℕ} (E Z : Fin n → (Fin n → ℝ) → ℝ)
    (φ : ℝ → Fin n → ℝ) :
    IsSeqGradForwardSolution E Z φ ↔
      ∀ t ∈ Ici (0 : ℝ), ∀ k : Fin n,
        HasDerivWithinAt (fun s : ℝ ↦ φ s k) (seqGradField E Z (φ t) k) (Ici 0) t := by
  rw [isSeqGradForwardSolution_def]

/-- Every global two-sided `IsSeqGradSolution` restricts to a forward solution on `[0, ∞)`. -/
theorem IsSeqGradSolution.isSeqGradForwardSolution {n : ℕ} {E Z : Fin n → (Fin n → ℝ) → ℝ}
    {φ : ℝ → Fin n → ℝ} (hφ : IsSeqGradSolution E Z φ) :
    IsSeqGradForwardSolution E Z φ :=
  fun t _ k ↦ (hφ t k).hasDerivWithinAt

/-- An equilibrium `p` of `F : (Fin m → ℝ) → (Fin m → ℝ)` is **strongly stable** if `F p = 0`
and every complex root of the characteristic polynomial of `fderiv ℝ F p` has strictly negative
real part. -/
def IsStronglyStableCritPt {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ)) (p : Fin m → ℝ) : Prop :=
  F p = 0 ∧
    ∀ z : ℂ, Polynomial.aeval z
      ((fderiv ℝ F p : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
        (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).charpoly = 0 → z.re < 0

/-- Definitional unfolding of `IsStronglyStableCritPt`. -/
theorem isStronglyStableCritPt_def {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ)) (p : Fin m → ℝ) :
    IsStronglyStableCritPt F p =
      (F p = 0 ∧
        ∀ z : ℂ, Polynomial.aeval z
          ((fderiv ℝ F p : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
            (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).charpoly = 0 → z.re < 0) := by
  rw [IsStronglyStableCritPt]

/-- Characterization of `IsStronglyStableCritPt`. -/
@[simp, grind =]
theorem isStronglyStableCritPt_iff {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ)) (p : Fin m → ℝ) :
    IsStronglyStableCritPt F p ↔
      F p = 0 ∧
        ∀ z : ℂ, Polynomial.aeval z
          ((fderiv ℝ F p : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
            (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).charpoly = 0 → z.re < 0 := by
  rw [isStronglyStableCritPt_def]

/-- An equilibrium `p` of `F : (Fin m → ℝ) → (Fin m → ℝ)` is **strongly unstable** if `F p = 0`
and `fderiv ℝ F p` has at least one complex characteristic root with strictly positive real part. -/
def IsStronglyUnstableCritPt {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ)) (p : Fin m → ℝ) : Prop :=
  F p = 0 ∧
    ∃ z : ℂ, Polynomial.aeval z
      ((fderiv ℝ F p : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
        (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).charpoly = 0 ∧ 0 < z.re

/-- Definitional unfolding of `IsStronglyUnstableCritPt`. -/
theorem isStronglyUnstableCritPt_def {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ)) (p : Fin m → ℝ) :
    IsStronglyUnstableCritPt F p =
      (F p = 0 ∧
        ∃ z : ℂ, Polynomial.aeval z
          ((fderiv ℝ F p : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
            (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).charpoly = 0 ∧ 0 < z.re) := by
  rw [IsStronglyUnstableCritPt]

/-- Characterization of `IsStronglyUnstableCritPt`. -/
@[simp, grind =]
theorem isStronglyUnstableCritPt_iff {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ)) (p : Fin m → ℝ) :
    IsStronglyUnstableCritPt F p ↔
      F p = 0 ∧
        ∃ z : ℂ, Polynomial.aeval z
          ((fderiv ℝ F p : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
            (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).charpoly = 0 ∧ 0 < z.re := by
  rw [isStronglyUnstableCritPt_def]

/-- Product Haar probability measure on the $n$-torus `(AddCircle (2 * π))^n`. -/
def addCircleTorusMeasure (n : ℕ) : Measure (Fin n → AddCircle (2 * Real.pi)) :=
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle

/-- Definitional unfolding of `addCircleTorusMeasure`. -/
theorem addCircleTorusMeasure_def (n : ℕ) :
    addCircleTorusMeasure n =
      (let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
       Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) := by
  rw [addCircleTorusMeasure]

/-- Product uniform probability measure on `(𝕊¹)^n` modeled as
`Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
def sphereCircleTorusMeasure (n : ℕ) :
    Measure (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))

/-- Definitional unfolding of `sphereCircleTorusMeasure`. -/
theorem sphereCircleTorusMeasure_def (n : ℕ) :
    sphereCircleTorusMeasure n =
      Measure.pi fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  rw [sphereCircleTorusMeasure]

end Definitions

/-! ### Lower-Triangular Jacobian Eigenvalues for Causal Systems -/

section TriangularJacobian

private lemma hasDerivAt_update_coord {m : ℕ} {G : (Fin m → ℝ) → ℝ} {p : Fin m → ℝ}
    (hG : DifferentiableAt ℝ G p) (j : Fin m) :
    HasDerivAt (fun s : ℝ ↦ G (Function.update p j s))
      (fderiv ℝ G p (Pi.single j 1)) (p j) := by
  have hline : HasDerivAt (fun s : ℝ ↦ p + (s - p j) • Pi.single j (1 : ℝ))
      (Pi.single j (1 : ℝ)) (p j) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - p j) 1 (p j) := (hasDerivAt_id (p j)).sub_const (p j)
    simpa [one_smul] using (h1.smul_const (Pi.single j (1 : ℝ))).const_add p
  have heq : (fun s : ℝ ↦ p + (s - p j) • Pi.single j (1 : ℝ)) =
      fun s : ℝ ↦ Function.update p j s := by
    ext s r
    by_cases hr : r = j
    · subst hr; simp
    · simp [hr]
  have h0 : p + (p j - p j) • Pi.single j (1 : ℝ) = p := by simp
  have hfderiv_at : HasFDerivAt G (fderiv ℝ G p) (p + (p j - p j) • Pi.single j (1 : ℝ)) := by
    rw [h0]
    exact hG.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ G (p + (s - p j) • Pi.single j (1 : ℝ)))
      (fderiv ℝ G p (Pi.single j 1)) (p j) :=
    hfderiv_at.comp_hasDerivAt (p j) hline
  have heq' : (fun s : ℝ ↦ G (Function.update p j s)) =
      fun s : ℝ ↦ G (p + (s - p j) • Pi.single j (1 : ℝ)) :=
    funext fun s ↦ congrArg G (congrFun heq.symm s)
  rw [heq']
  exact hcomp

/-- For a Fréchet-differentiable scalar function `G` at `p`, the coordinate derivative along `j`
equals the directional derivative `fderiv ℝ G p (Pi.single j 1)`. -/
theorem deriv_update_eq_fderiv_single {m : ℕ} {G : (Fin m → ℝ) → ℝ} {p : Fin m → ℝ}
    (hG : DifferentiableAt ℝ G p) (j : Fin m) :
    deriv (fun s : ℝ ↦ G (Function.update p j s)) (p j) = fderiv ℝ G p (Pi.single j 1) :=
  (hasDerivAt_update_coord hG j).deriv

/-- For any causal map `F : (Fin m → ℝ) → (Fin m → ℝ)` Fréchet-differentiable at `p`, the
characteristic polynomial of `fderiv ℝ F p` factors into the product of `(X - ∂_{u_k} F_k(p))`
because its Jacobian matrix in the standard basis is lower-triangular. -/
theorem charpoly_fderiv_causal {m : ℕ} {F : (Fin m → ℝ) → (Fin m → ℝ)} {p : Fin m → ℝ}
    (hF_diff : DifferentiableAt ℝ F p)
    (hF_causal : ∀ (k : Fin m) (u v : Fin m → ℝ), (∀ j : Fin m, j ≤ k → u j = v j) →
      F u k = F v k) :
    ((fderiv ℝ F p : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
      (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).charpoly =
      ∏ k : Fin m, (Polynomial.X -
        Polynomial.C (deriv (fun s : ℝ ↦ F (Function.update p k s) k) (p k))) := by
  let A : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fderiv ℝ F p
  let b := Pi.basisFun ℝ (Fin m)
  let M : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix b b (A : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
  have hcoord_diff : ∀ k : Fin m, DifferentiableAt ℝ (fun u ↦ F u k) p := fun k ↦
    ((ContinuousLinearMap.proj k : (Fin m → ℝ) →L[ℝ] ℝ).differentiableAt.comp p hF_diff)
  have hcoord_fderiv : ∀ (i j : Fin m),
      M i j = deriv (fun s : ℝ ↦ F (Function.update p j s) i) (p j) := by
    intro i j
    have hMij : M i j = A (Pi.single j 1) i := by
      simp [M, b]
    have hproj : HasFDerivAt (fun u ↦ F u i)
        ((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).comp A) p :=
      (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp p hF_diff.hasFDerivAt
    rw [hMij, deriv_update_eq_fderiv_single (hcoord_diff i) j, hproj.fderiv]
    rfl
  have hchar_eq : (A : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).charpoly = M.charpoly := by
    rw [LinearMap.charpoly_toMatrix]
  have htri : Mᵀ.BlockTriangular id := by
    intro i j hij
    change M j i = 0
    rw [hcoord_fderiv j i]
    have hconst : (fun s : ℝ ↦ F (Function.update p i s) j) = fun _ ↦ F p j := by
      ext s
      apply hF_causal j
      intro r hr
      have hri : r ≠ i := ne_of_lt (lt_of_le_of_lt hr hij)
      simp [hri]
    rw [hconst, deriv_const]
  rw [hchar_eq, ← Matrix.charpoly_transpose M, Matrix.charpoly_of_isUpperTriangular Mᵀ htri]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, hcoord_fderiv k k]

/-- For a causal Fréchet-differentiable map `F : (Fin m → ℝ) → (Fin m → ℝ)`, `p` is a strongly
stable equilibrium if and only if `F p = 0` and every diagonal partial derivative `∂_{u_k} F_k(p)`
is strictly negative. -/
theorem isStronglyStableCritPt_causal_iff {m : ℕ} {F : (Fin m → ℝ) → (Fin m → ℝ)} {p : Fin m → ℝ}
    (hF_diff : DifferentiableAt ℝ F p)
    (hF_causal : ∀ (k : Fin m) (u v : Fin m → ℝ), (∀ j : Fin m, j ≤ k → u j = v j) →
      F u k = F v k) :
    IsStronglyStableCritPt F p ↔
      F p = 0 ∧ ∀ k : Fin m, deriv (fun s : ℝ ↦ F (Function.update p k s) k) (p k) < 0 := by
  rw [isStronglyStableCritPt_iff, charpoly_fderiv_causal hF_diff hF_causal]
  refine and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h z hz ↦ ?_⟩
  · set d := deriv (fun s : ℝ ↦ F (Function.update p k s) k) (p k)
    have hroot : Polynomial.aeval (d : ℂ)
        (∏ j : Fin m, (Polynomial.X -
          Polynomial.C (deriv (fun s : ℝ ↦ F (Function.update p j s) j) (p j)))) = 0 := by
      rw [map_prod, Finset.prod_eq_zero_iff]
      refine ⟨k, Finset.mem_univ k, ?_⟩
      simp [d]
    simpa using h (d : ℂ) hroot
  · rw [map_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨k, -, hk⟩ := hz
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, sub_eq_zero] at hk
    rw [hk, Complex.ofReal_re]
    exact h k

/-- For a causal Fréchet-differentiable map `F : (Fin m → ℝ) → (Fin m → ℝ)`, `p` is a strongly
unstable equilibrium if and only if `F p = 0` and at least one diagonal partial derivative
`∂_{u_k} F_k(p)` is strictly positive. -/
theorem isStronglyUnstableCritPt_causal_iff {m : ℕ} {F : (Fin m → ℝ) → (Fin m → ℝ)} {p : Fin m → ℝ}
    (hF_diff : DifferentiableAt ℝ F p)
    (hF_causal : ∀ (k : Fin m) (u v : Fin m → ℝ), (∀ j : Fin m, j ≤ k → u j = v j) →
      F u k = F v k) :
    IsStronglyUnstableCritPt F p ↔
      F p = 0 ∧ ∃ k : Fin m, 0 < deriv (fun s : ℝ ↦ F (Function.update p k s) k) (p k) := by
  rw [isStronglyUnstableCritPt_iff, charpoly_fderiv_causal hF_diff hF_causal]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨z, hz, hzre⟩
    rw [map_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨k, -, hk⟩ := hz
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, sub_eq_zero] at hk
    rw [hk, Complex.ofReal_re] at hzre
    exact ⟨k, hzre⟩
  · rintro ⟨k, hk⟩
    set d := deriv (fun s : ℝ ↦ F (Function.update p k s) k) (p k)
    refine ⟨(d : ℂ), ?_, by simpa [d] using hk⟩
    rw [map_prod, Finset.prod_eq_zero_iff]
    exact ⟨k, Finset.mem_univ k, by simp [d]⟩

end TriangularJacobian

/-! ### Periodicity, Global Boundedness, and Global Lipschitzness -/

section PeriodicityAndLipschitz

private lemma periodic_update_nsmul {m : ℕ} {α : Type*} {G : (Fin m → ℝ) → α} {T : ℝ}
    (hper : ∀ (i : Fin m) (u : Fin m → ℝ), G (Function.update u i (u i + T)) = G u)
    (i : Fin m) (k : ℕ) (u : Fin m → ℝ) :
    G (Function.update u i (u i + (k : ℝ) * T)) = G u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : Function.update u i (u i + ((k + 1 : ℕ) : ℝ) * T) =
        Function.update (Function.update u i (u i + (k : ℝ) * T)) i
          ((Function.update u i (u i + (k : ℝ) * T)) i + T) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
        ring
      · simp [hj]
    rw [heq, hper, ih]

/-- Integer-period invariance along coordinate `i` for any `T`-periodic coordinatewise map. -/
theorem periodic_update_zsmul {m : ℕ} {α : Type*} {G : (Fin m → ℝ) → α} {T : ℝ}
    (hper : ∀ (i : Fin m) (u : Fin m → ℝ), G (Function.update u i (u i + T)) = G u)
    (i : Fin m) (q : ℤ) (u : Fin m → ℝ) :
    G (Function.update u i (u i + (q : ℝ) * T)) = G u := by
  rcases Int.eq_nat_or_neg q with ⟨k, rfl | rfl⟩
  · simpa using periodic_update_nsmul hper i k u
  · let w := Function.update u i (u i + (-(k : ℤ) : ℝ) * T)
    have hback : Function.update w i (w i + (k : ℝ) * T) = u := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [w, Function.update_self, Int.cast_natCast]
        ring
      · simp [w, hj]
    calc
      G (Function.update u i (u i + ((-(k : ℤ) : ℤ) : ℝ) * T)) = G w := by
        simp only [w, Int.cast_neg, Int.cast_natCast]
      _ = G (Function.update w i (w i + (k : ℝ) * T)) :=
        (periodic_update_nsmul hper i k w).symm
      _ = G u := by rw [hback]

private lemma exists_mem_cube_and_eq {m : ℕ} {α : Type*} {G : (Fin m → ℝ) → α} {T : ℝ}
    (hT : 0 < T)
    (hper : ∀ (i : Fin m) (u : Fin m → ℝ), G (Function.update u i (u i + T)) = G u)
    (u : Fin m → ℝ) :
    ∃ v ∈ Set.univ.pi (fun _ : Fin m ↦ Icc 0 T), G u = G v := by
  suffices hfin : ∀ (s : Finset (Fin m)) (w : Fin m → ℝ),
      ∃ v : Fin m → ℝ, (∀ i ∈ s, v i ∈ Icc 0 T) ∧ (∀ i ∉ s, v i = w i) ∧ G w = G v by
    obtain ⟨v, hv_mem, -, hv_eq⟩ := hfin Finset.univ u
    exact ⟨v, fun i _ ↦ hv_mem i (Finset.mem_univ i), hv_eq⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    intro w
    exact ⟨w, fun _ h ↦ False.elim (Finset.notMem_empty _ h), fun _ _ ↦ rfl, rfl⟩
  | @insert i s hi ih =>
    intro w
    obtain ⟨v, hv_s, _, hv_eq⟩ := ih w
    let q : ℤ := ⌊v i / T⌋
    let v' : Fin m → ℝ := Function.update v i (v i - q * T)
    refine ⟨v', ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · simp only [v', Function.update_self]
        exact ⟨Int.sub_floor_div_mul_nonneg (v j) hT, (Int.sub_floor_div_mul_lt (v j) hT).le⟩
      · have hji : j ≠ i := fun h ↦ hi (h ▸ hjs)
        simpa [v', hji] using hv_s j hjs
    · intro j hj
      have hji : j ≠ i := fun h ↦ hj (h ▸ Finset.mem_insert_self i s)
      have hjs : j ∉ s := fun h ↦ hj (Finset.mem_insert_of_mem h)
      rw [show v' j = v j by simp [v', hji]]
      exact ‹∀ i ∉ s, v i = w i› j hjs
    · have hback : Function.update v' i (v' i + q * T) = v := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [v']
        · simp [v', hj]
      rw [hv_eq, ← hback, periodic_update_zsmul hper i q v']

/-- Any continuous coordinatewise $2\pi$-periodic map `G : (Fin m → ℝ) → F` into a seminormed
abelian group is globally bounded in norm. -/
theorem exists_nnnorm_le_of_continuous_periodic {m : ℕ} {F : Type*}
    [SeminormedAddCommGroup F] {G : (Fin m → ℝ) → F} (hcont : Continuous G)
    (hper : ∀ (i : Fin m) (u : Fin m → ℝ), G (Function.update u i (u i + 2 * Real.pi)) = G u) :
    ∃ M : ℝ≥0, ∀ u : Fin m → ℝ, ‖G u‖₊ ≤ M := by
  let K : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Icc (0 : ℝ) (2 * Real.pi)
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : K.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, by positivity⟩⟩
  obtain ⟨u₀, -, hu₀⟩ := hK_comp.exists_isMaxOn hK_ne hcont.nnNorm.continuousOn
  refine ⟨‖G u₀‖₊, fun u ↦ ?_⟩
  obtain ⟨v, hvK, hGv⟩ := exists_mem_cube_and_eq (by positivity) hper u
  rw [hGv]
  exact hu₀ hvK

/-- Every $C^1$ coordinatewise $2\pi$-periodic vector field `V : (Fin m → ℝ) → (Fin m → ℝ)` is
globally Lipschitz. -/
theorem lipschitzWith_of_contDiff_one_periodic {m : ℕ} {V : (Fin m → ℝ) → (Fin m → ℝ)}
    (hV : ContDiff ℝ 1 V)
    (hper : ∀ (i : Fin m) (u : Fin m → ℝ), V (Function.update u i (u i + 2 * Real.pi)) = V u) :
    ∃ L : ℝ≥0, LipschitzWith L V := by
  have hfderiv_per : ∀ (i : Fin m) (u : Fin m → ℝ),
      fderiv ℝ V (Function.update u i (u i + 2 * Real.pi)) = fderiv ℝ V u := by
    intro i u
    have hshift : ∀ w : Fin m → ℝ,
        Function.update w i (w i + 2 * Real.pi) = w + Pi.single i (2 * Real.pi) := by
      intro w
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hfun : (fun w ↦ V (w + Pi.single i (2 * Real.pi))) = V := by
      ext w j
      rw [← hshift w, hper i w]
    have hfd : fderiv ℝ (fun w ↦ V (w + Pi.single i (2 * Real.pi))) u =
        fderiv ℝ V (u + Pi.single i (2 * Real.pi)) := by
      have h1 : HasFDerivAt (fun w : Fin m → ℝ ↦ w + Pi.single i (2 * Real.pi))
          (ContinuousLinearMap.id ℝ (Fin m → ℝ)) u :=
        (hasFDerivAt_id u).add_const _
      have h2 := ((hV.differentiable one_ne_zero)
        (u + Pi.single i (2 * Real.pi))).hasFDerivAt.comp u h1
      simpa [Function.comp_def] using h2.fderiv
    rw [hshift u, ← hfd, hfun]
  obtain ⟨L, hL⟩ := exists_nnnorm_le_of_continuous_periodic (hV.continuous_fderiv one_ne_zero)
    hfderiv_per
  exact ⟨L, lipschitzWith_of_nnNorm_fderiv_le (hV.differentiable one_ne_zero) hL⟩

/-- Continuous linear map realizing `extendByZero` from `Fin m → ℝ` to `Fin n → ℝ`. -/
def extendByZeroCLM (m n : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) where
  toFun := extendByZero
  map_add' u v := by
    ext i
    by_cases hi : i.val < m
    · simp [hi]
    · have hi' : m ≤ i.val := not_lt.mp hi
      simp [extendByZero_ge _ hi']
  map_smul' c u := by
    ext i
    by_cases hi : i.val < m
    · simp [hi]
    · have hi' : m ≤ i.val := not_lt.mp hi
      simp [extendByZero_ge _ hi']
  cont := continuous_pi fun i ↦ by
    by_cases hi : i.val < m
    · have hfn : (fun u : Fin m → ℝ ↦ extendByZero (n := n) u i) = fun u ↦ u ⟨i.val, hi⟩ :=
        funext fun u ↦ extendByZero_lt u hi
      rw [hfn]
      exact continuous_apply (⟨i.val, hi⟩ : Fin m)
    · have hi' : m ≤ i.val := not_lt.mp hi
      have hfn : (fun u : Fin m → ℝ ↦ extendByZero (n := n) u i) = fun _ ↦ 0 :=
        funext fun u ↦ extendByZero_ge u hi'
      rw [hfn]
      exact continuous_const

/-- Evaluation formula for `extendByZeroCLM`. -/
@[simp, grind =]
theorem extendByZeroCLM_apply (m n : ℕ) (u : Fin m → ℝ) :
    extendByZeroCLM m n u = extendByZero u := by
  simp only [extendByZeroCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]

/-- Under `E_k ∈ C^2`, `Z_k ∈ C^1`, and `c_low < Z_k < C_high` (`0 < c_low`), the prefix
sequential gradient-like vector field `seqGradPrefixField E Z m hm` is $C^1$. -/
theorem contDiff_one_seqGradPrefixField {n : ℕ} {E Z : Fin n → (Fin n → ℝ) → ℝ}
    {c_low C_high : ℝ}
    (hE_reg : ∀ k : Fin n, ContDiff ℝ 2 (E k))
    (hZ_reg : ∀ k : Fin n, ContDiff ℝ 1 (Z k))
    (hc_pos : 0 < c_low)
    (hZ_bounds : ∀ (k : Fin n) (φ : Fin n → ℝ), c_low < Z k φ ∧ Z k φ < C_high)
    (m : ℕ) (hm : m ≤ n) :
    ContDiff ℝ 1 (seqGradPrefixField E Z m hm) := by
  rw [contDiff_pi]
  intro k
  let k' : Fin n := ⟨k.val, k.isLt.trans_le hm⟩
  have hEq : (fun u : Fin m → ℝ ↦ seqGradPrefixField E Z m hm u k) =
      fun u : Fin m → ℝ ↦
        -(Z k' (extendByZeroCLM m n u))⁻¹ *
          fderiv ℝ (E k') (extendByZeroCLM m n u) (Pi.single k' 1) := by
    ext u
    simp only [seqGradPrefixField_apply, seqGradField_apply, k', extendByZeroCLM_apply]
    congr 1
    exact deriv_update_eq_fderiv_single ((hE_reg k').differentiable (by norm_num) _) k'
  rw [hEq]
  have hZ_cd : ContDiff ℝ 1 (fun u : Fin m → ℝ ↦ Z k' (extendByZeroCLM m n u)) :=
    (hZ_reg k').comp (extendByZeroCLM m n).contDiff
  have hZ_ne : ∀ u : Fin m → ℝ, Z k' (extendByZeroCLM m n u) ≠ 0 :=
    fun u ↦ (hc_pos.trans (hZ_bounds k' _).1).ne'
  have hinv_cd : ContDiff ℝ 1 (fun u : Fin m → ℝ ↦ -(Z k' (extendByZeroCLM m n u))⁻¹) :=
    (hZ_cd.inv hZ_ne).neg
  have hfderiv_E : ContDiff ℝ 1 (fun φ : Fin n → ℝ ↦ fderiv ℝ (E k') φ) :=
    (hE_reg k').fderiv_right (m := 1) (by norm_num)
  have hpart_cd : ContDiff ℝ 1
      (fun u : Fin m → ℝ ↦ fderiv ℝ (E k') (extendByZeroCLM m n u) (Pi.single k' 1)) :=
    (hfderiv_E.comp (extendByZeroCLM m n).contDiff).clm_apply contDiff_const
  exact hinv_cd.mul hpart_cd

/-- Causality of `E` and `Z` passes to the prefix vector field `seqGradPrefixField E Z m hm`. -/
theorem causal_seqGradPrefixField {n : ℕ} {E Z : Fin n → (Fin n → ℝ) → ℝ}
    (hE_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      E k φ = E k ψ)
    (hZ_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      Z k φ = Z k ψ)
    (m : ℕ) (hm : m ≤ n) :
    ∀ (k : Fin m) (u v : Fin m → ℝ), (∀ j : Fin m, j ≤ k → u j = v j) →
      seqGradPrefixField E Z m hm u k = seqGradPrefixField E Z m hm v k := by
  intro k u v huv
  let k' : Fin n := ⟨k.val, k.isLt.trans_le hm⟩
  simp only [seqGradPrefixField_apply, seqGradField_apply]
  have hZ_eq : Z k' (extendByZero u) = Z k' (extendByZero v) := by
    apply hZ_causal k'
    intro j hj
    have hjm : j.val < m := lt_of_le_of_lt hj k.isLt
    rw [extendByZero_lt u hjm, extendByZero_lt v hjm]
    exact huv ⟨j.val, hjm⟩ hj
  have hE_line : (fun s : ℝ ↦ E k' (Function.update (extendByZero u) k' s)) =
      fun s : ℝ ↦ E k' (Function.update (extendByZero v) k' s) := by
    ext s
    apply hE_causal k'
    intro j hj
    by_cases hjk : j = k'
    · subst hjk; simp
    · simp only [Function.update_of_ne hjk]
      have hjm : j.val < m := lt_of_le_of_lt hj k.isLt
      rw [extendByZero_lt u hjm, extendByZero_lt v hjm]
      exact huv ⟨j.val, hjm⟩ hj
  have huk : extendByZero (n := n) u k' = extendByZero (n := n) v k' := by
    rw [extendByZero_lt (i := k') u k.isLt, extendByZero_lt (i := k') v k.isLt]
    exact huv k le_rfl
  change -(Z k' (extendByZero u))⁻¹ *
      deriv (fun s : ℝ ↦ E k' (Function.update (extendByZero u) k' s))
        (extendByZero (n := n) u k') =
    -(Z k' (extendByZero v))⁻¹ *
      deriv (fun s : ℝ ↦ E k' (Function.update (extendByZero v) k' s))
        (extendByZero (n := n) v k')
  rw [hZ_eq, hE_line, huk]

/-- Coordinatewise $2\pi$-periodicity and causality of `E` and `Z` imply coordinatewise
$2\pi$-periodicity of `seqGradPrefixField E Z m hm`. -/
theorem periodic_seqGradPrefixField {n : ℕ} {E Z : Fin n → (Fin n → ℝ) → ℝ}
    (hE_per : ∀ (k i : Fin n) (φ : Fin n → ℝ),
      E k (Function.update φ i (φ i + 2 * Real.pi)) = E k φ)
    (hZ_per : ∀ (k i : Fin n) (φ : Fin n → ℝ),
      Z k (Function.update φ i (φ i + 2 * Real.pi)) = Z k φ)
    (hE_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      E k φ = E k ψ)
    (hZ_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      Z k φ = Z k ψ)
    (m : ℕ) (hm : m ≤ n) (i : Fin m) (u : Fin m → ℝ) :
    seqGradPrefixField E Z m hm (Function.update u i (u i + 2 * Real.pi)) =
      seqGradPrefixField E Z m hm u := by
  ext k
  let k' : Fin n := ⟨k.val, k.isLt.trans_le hm⟩
  let i' : Fin n := ⟨i.val, i.isLt.trans_le hm⟩
  have hext_upd : extendByZero (n := n) (Function.update u i (u i + 2 * Real.pi)) =
      Function.update (extendByZero (n := n) u) i'
        (extendByZero (n := n) u i' + 2 * Real.pi) := by
    ext j
    by_cases hji : j = i'
    · subst hji
      simp [i']
    · have hj_ne : ∀ hjm : j.val < m, (⟨j.val, hjm⟩ : Fin m) ≠ i := by
        intro hjm h
        exact hji (Fin.ext (congrArg (Fin.val (n := m)) h))
      by_cases hjm : j.val < m
      · simp [hji, extendByZero_lt _ hjm, hj_ne hjm]
      · simp [hji, extendByZero_ge _ (not_lt.mp hjm)]
  by_cases hik : i ≤ k
  · simp only [seqGradPrefixField_apply, seqGradField_apply]
    change -(Z k' (extendByZero (Function.update u i (u i + 2 * Real.pi))))⁻¹ *
        deriv (fun s : ℝ ↦
          E k' (Function.update (extendByZero (Function.update u i (u i + 2 * Real.pi))) k' s))
          (extendByZero (n := n) (Function.update u i (u i + 2 * Real.pi)) k') =
      -(Z k' (extendByZero u))⁻¹ *
        deriv (fun s : ℝ ↦ E k' (Function.update (extendByZero u) k' s))
          (extendByZero (n := n) u k')
    rw [hext_upd, hZ_per k' i']
    congr 1
    by_cases heq_ik : i' = k'
    · rw [heq_ik]
      simp_rw [Function.update_idem]
      rw [Function.update_self]
      let g : ℝ → ℝ := fun s ↦ E k' (Function.update (extendByZero u) k' s)
      have hg_per : ∀ s : ℝ, g (s + 2 * Real.pi) = g s := by
        intro s
        dsimp only [g]
        have h1 : Function.update (extendByZero (n := n) u) k' (s + 2 * Real.pi) =
            Function.update (Function.update (extendByZero (n := n) u) k' s) k'
              ((Function.update (extendByZero (n := n) u) k' s) k' + 2 * Real.pi) := by
          ext j
          by_cases hj : j = k' <;> simp [hj]
        rw [h1]
        exact hE_per k' k' _
      have hderiv_shift : deriv g (extendByZero (n := n) u k' + 2 * Real.pi) =
          deriv (fun s ↦ g (s + 2 * Real.pi)) (extendByZero (n := n) u k') :=
        (deriv_comp_add_const g (2 * Real.pi) (extendByZero (n := n) u k')).symm
      rw [hderiv_shift, funext hg_per]
    · simp only [Function.update_of_ne (Ne.symm heq_ik)]
      have hfun_eq : (fun s : ℝ ↦
          E k' (Function.update
            (Function.update (extendByZero u) i' (extendByZero u i' + 2 * Real.pi)) k' s)) =
          fun s : ℝ ↦ E k' (Function.update (extendByZero u) k' s) := by
        ext s
        have hcomm : Function.update
            (Function.update (extendByZero u) i' (extendByZero u i' + 2 * Real.pi)) k' s =
            Function.update (Function.update (extendByZero u) k' s) i'
              ((Function.update (extendByZero u) k' s) i' + 2 * Real.pi) := by
          ext j
          by_cases hjk : j = k'
          · subst hjk; simp [Ne.symm heq_ik]
          · by_cases hji : j = i'
            · subst hji; simp [heq_ik]
            · simp [hjk, hji]
        rw [hcomm, hE_per k' i']
      rw [hfun_eq]
  · refine causal_seqGradPrefixField hE_causal hZ_causal m hm k _ u fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hik (h ▸ hj)
    simp [hji]

end PeriodicityAndLipschitz

end Papers.arxiv_2411_04990
