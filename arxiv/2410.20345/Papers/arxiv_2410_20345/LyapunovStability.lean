module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Sérgio
   Pequito, "Logarithmically Quantized Distributed Optimization over Dynamic Multi-Agent
   Networks", arXiv:2410.20345 (v1), https://arxiv.org/abs/2410.20345. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2410_20345.PerturbationDynamics
public import Papers.arxiv_2410_20345.ProblemAndGraphs
public import Papers.arxiv_2410_20345.Quantization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Common Quadratic Lyapunov Stability and Spectral Analysis

Formalization of the block coordinate decomposition, common quadratic Lyapunov function
`commonLyapunov`, uniform Lyapunov decay across switching weight-balanced strongly connected
digraphs (`exists_common_lyapunov_decay_bound`), and complex eigenvalue left-half-plane bound
(`systemMatrix_unquantized_eigenvalue_re_lt_zero`, repaired Theorem `\ref{thm_zeroeig}`, Steps
II–III) under standard Lean axioms. Switched trajectory convergence theorems build on this
module in `Papers.«arxiv-2410.20345».SwitchedConvergence`.

## Main declarations

- **Block coordinate decomposition & common quadratic Lyapunov function**:
  `Papers.«arxiv-2410.20345».coordAvg`,
  `Papers.«arxiv-2410.20345».coordPerp`,
  `Papers.«arxiv-2410.20345».gradTrackResid`,
  `Papers.«arxiv-2410.20345».InvariantSubspace`,
  `Papers.«arxiv-2410.20345».commonLyapunov`,
  `Papers.«arxiv-2410.20345».commonLyapunovBilin`,
  `Papers.«arxiv-2410.20345».hasDerivAt_commonLyapunov`,
  `Papers.«arxiv-2410.20345».commonLyapunov_equiv_norm_sq`.
- **Uniform Lyapunov decay & spectral stability (repaired Theorem `\ref{thm_zeroeig}`,
  Steps II–III)**:
  `Papers.«arxiv-2410.20345».exists_common_lyapunov_decay_bound`,
  `Papers.«arxiv-2410.20345».systemMatrix_unquantized_eigenvalue_re_lt_zero`.

## Source correspondence

- Section III.B (`\label{sec_dyn_conv}`, Theorem `\ref{thm_zeroeig}`, Steps II–III):
  common quadratic Lyapunov function `commonLyapunov` on the invariant gradient-tracking manifold
  `InvariantSubspace`, uniform decay rate across arbitrary switching weight-balanced strongly
  connected digraphs under `(∑ i, H i).PosDef`, and left-half-plane bound on all nonzero
  eigenvalues of `systemMatrix G.laplacian (agentBlockDiag H) 1 1 α`.

## Formalization notes

- **Erratum 4** (Section III.B, Theorem `\ref{thm_zeroeig}`, Steps II–III, `\eqref{eq_Re2}`,
  `arXiv:2410.20345v1`): replaces the unweighted Euclidean quadratic form
  $\frac{1}{2}\delta^\top\delta$ (which fails to decrease monotonically even for unquantized
  strongly convex costs; see `erratum_euclidean_lyapunov_pos_quad_form` in
  `PerturbationDynamics`) with the weighted block-coordinate quadratic Lyapunov function
  `commonLyapunov` on `InvariantSubspace`.
-/

@[expose] public section

open Matrix
open scoped BigOperators InnerProductSpace Kronecker MatrixOrder Topology

namespace Papers.arxiv_2410_20345

/-! ### Block Coordinate Decomposition and Common Quadratic Lyapunov Function -/

section LyapunovBounds

/-- Agentwise average $\overline{u} = \frac{1}{n} \sum_{i=1}^n u_i \in \mathbb{R}^m$ of a
stacked vector $u \in \mathbb{R}^{nm}$. -/
noncomputable def coordAvg {n m : ℕ} (u : Fin n × Fin m → ℝ) : Fin m → ℝ :=
  fun k => (n : ℝ)⁻¹ * ∑ i : Fin n, u (i, k)

lemma coordAvg_def {n m : ℕ} (u : Fin n × Fin m → ℝ) :
    coordAvg u = fun k => (n : ℝ)⁻¹ * ∑ i : Fin n, u (i, k) :=
  rfl

@[simp, grind =]
lemma coordAvg_apply {n m : ℕ} (u : Fin n × Fin m → ℝ) (k : Fin m) :
    coordAvg u k = (n : ℝ)⁻¹ * ∑ i : Fin n, u (i, k) :=
  rfl

/-- Consensus-orthogonal component $u_\perp = u - \mathbf{1}_n \otimes \overline{u}$ of a
stacked vector $u \in \mathbb{R}^{nm}$. -/
noncomputable def coordPerp {n m : ℕ} (u : Fin n × Fin m → ℝ) : Fin n × Fin m → ℝ :=
  fun p => u p - coordAvg u p.2

lemma coordPerp_def {n m : ℕ} (u : Fin n × Fin m → ℝ) :
    coordPerp u = fun p => u p - coordAvg u p.2 :=
  rfl

@[simp, grind =]
lemma coordPerp_apply {n m : ℕ} (u : Fin n × Fin m → ℝ) (p : Fin n × Fin m) :
    coordPerp u p = u p - coordAvg u p.2 :=
  rfl

/-- Gradient-tracking residual
$r_i = \delta y_i - \frac{1}{n} \sum_{j=1}^n H_j \delta x_j$ in $\mathbb{R}^{nm}$. -/
noncomputable def gradTrackResid {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (δx δy : Fin n × Fin m → ℝ) : Fin n × Fin m → ℝ :=
  fun p => δy p - (n : ℝ)⁻¹ * ∑ j : Fin n, (H j *ᵥ fun l => δx (j, l)) p.2

lemma gradTrackResid_def {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (δx δy : Fin n × Fin m → ℝ) :
    gradTrackResid H δx δy =
      fun p => δy p - (n : ℝ)⁻¹ * ∑ j : Fin n, (H j *ᵥ fun l => δx (j, l)) p.2 :=
  rfl

@[simp, grind =]
lemma gradTrackResid_apply {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (δx δy : Fin n × Fin m → ℝ) (p : Fin n × Fin m) :
    gradTrackResid H δx δy p =
      δy p - (n : ℝ)⁻¹ * ∑ j : Fin n, (H j *ᵥ fun l => δx (j, l)) p.2 :=
  rfl

/-- Invariant gradient-tracking subspace
$\sum_{i=1}^n (\delta y_i - H_i \delta x_i) = 0$. -/
def InvariantSubspace {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (δx δy : Fin n × Fin m → ℝ) : Prop :=
  ∀ k : Fin m, ∑ i : Fin n, (δy (i, k) - (H i *ᵥ fun l => δx (i, l)) k) = 0

lemma invariantSubspace_def {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (δx δy : Fin n × Fin m → ℝ) :
    InvariantSubspace H δx δy ↔
      ∀ k : Fin m, ∑ i : Fin n, (δy (i, k) - (H i *ᵥ fun l => δx (i, l)) k) = 0 :=
  Iff.rfl

@[simp, grind =]
lemma invariantSubspace_iff {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (δx δy : Fin n × Fin m → ℝ) :
    InvariantSubspace H δx δy ↔
      ∀ k : Fin m, ∑ i : Fin n, (δy (i, k) - (H i *ᵥ fun l => δx (i, l)) k) = 0 :=
  Iff.rfl

/-- Common quadratic Lyapunov function
$V_\varepsilon(\delta x, \delta y) = n \|\overline{\delta x}\|_2^2 + \|\delta x_\perp\|_2^2 +
\varepsilon \|r\|_2^2$ on the invariant gradient-tracking subspace. -/
noncomputable def commonLyapunov {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (ε : ℝ) (δx δy : Fin n × Fin m → ℝ) : ℝ :=
  (n : ℝ) * dotProduct (coordAvg δx) (coordAvg δx) +
    dotProduct (coordPerp δx) (coordPerp δx) +
    ε * dotProduct (gradTrackResid H δx δy) (gradTrackResid H δx δy)

lemma commonLyapunov_def {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (ε : ℝ) (δx δy : Fin n × Fin m → ℝ) :
    commonLyapunov H ε δx δy =
      (n : ℝ) * dotProduct (coordAvg δx) (coordAvg δx) +
        dotProduct (coordPerp δx) (coordPerp δx) +
        ε * dotProduct (gradTrackResid H δx δy) (gradTrackResid H δx δy) :=
  rfl

/-- Symmetric bilinear polarization of `commonLyapunov H ε`. -/
noncomputable def commonLyapunovBilin {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (ε : ℝ) (δx₁ δy₁ δx₂ δy₂ : Fin n × Fin m → ℝ) : ℝ :=
  (n : ℝ) * dotProduct (coordAvg δx₁) (coordAvg δx₂) +
    dotProduct (coordPerp δx₁) (coordPerp δx₂) +
    ε * dotProduct (gradTrackResid H δx₁ δy₁) (gradTrackResid H δx₂ δy₂)

lemma commonLyapunovBilin_def {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (ε : ℝ) (δx₁ δy₁ δx₂ δy₂ : Fin n × Fin m → ℝ) :
    commonLyapunovBilin H ε δx₁ δy₁ δx₂ δy₂ =
      (n : ℝ) * dotProduct (coordAvg δx₁) (coordAvg δx₂) +
        dotProduct (coordPerp δx₁) (coordPerp δx₂) +
        ε * dotProduct (gradTrackResid H δx₁ δy₁) (gradTrackResid H δx₂ δy₂) :=
  rfl

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    0 ≤ dotProduct u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma dotProduct_const_agent {n m : ℕ} (v : Fin m → ℝ) :
    dotProduct (fun p : Fin n × Fin m => v p.2) (fun p : Fin n × Fin m => v p.2) =
      (n : ℝ) * dotProduct v v := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm, dotProduct, Finset.mul_sum]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_coordPerp_eq_zero {n m : ℕ} (hn : 0 < n) (u : Fin n × Fin m → ℝ) (k : Fin m) :
    ∑ i : Fin n, coordPerp u (i, k) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [coordPerp, coordAvg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, sub_self]

private lemma sum_gradTrackResid_eq_zero {n m : ℕ} (hn : 0 < n)
    {H : Fin n → Matrix (Fin m) (Fin m) ℝ} {δx δy : Fin n × Fin m → ℝ}
    (hinv : InvariantSubspace H δx δy) (k : Fin m) :
    ∑ i : Fin n, gradTrackResid H δx δy (i, k) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : ∑ i : Fin n, δy (i, k) = ∑ j : Fin n, (H j *ᵥ fun l => δx (j, l)) k := by
    have hk := hinv k
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hk
    exact hk
  simp only [gradTrackResid, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, hsum, sub_self]

private lemma dotProduct_eq_avg_add_perp {n m : ℕ} (hn : 0 < n) (u : Fin n × Fin m → ℝ) :
    dotProduct u u =
      (n : ℝ) * dotProduct (coordAvg u) (coordAvg u) +
        dotProduct (coordPerp u) (coordPerp u) := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  have hperp : dotProduct (coordPerp u) (coordPerp u) =
      ∑ k : Fin m, ∑ i : Fin n, coordPerp u (i, k) * coordPerp u (i, k) := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  rw [hperp, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : ∑ i : Fin n, coordPerp u (i, k) = 0 := sum_coordPerp_eq_zero hn u k
  have hterm : ∀ i : Fin n, u (i, k) * u (i, k) =
      coordAvg u k * coordAvg u k + 2 * coordAvg u k * coordPerp u (i, k) +
        coordPerp u (i, k) * coordPerp u (i, k) := by
    intro i; dsimp only [coordPerp]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma dotProduct_mulVec_self_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (z : Fin m → ℝ) :
    dotProduct (A *ᵥ z) (A *ᵥ z) ≤ (∑ k : Fin m, ∑ l : Fin m, A k l ^ 2) * dotProduct z z := by
  rw [dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Matrix.mulVec, dotProduct, ← sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun l => A k l) z
  simpa [dotProduct, sq] using hcs

private lemma two_mul_dotProduct_le {ι : Type*} [Fintype ι] {η : ℝ} (hη : 0 < η)
    (u v : ι → ℝ) :
    2 * dotProduct u v ≤ η * dotProduct u u + η⁻¹ * dotProduct v v := by
  rw [dotProduct, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsqrt : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη.le
  have hinv : (Real.sqrt η)⁻¹ * (Real.sqrt η)⁻¹ = η⁻¹ := by
    rw [← mul_inv, hsqrt]
  have hcan : Real.sqrt η * (Real.sqrt η)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hη).ne'
  have hsq : 0 ≤ η * (u i * u i) - 2 * (u i * v i) + η⁻¹ * (v i * v i) := by
    calc
      0 ≤ (Real.sqrt η * u i - (Real.sqrt η)⁻¹ * v i) ^ 2 := sq_nonneg _
      _ = (Real.sqrt η * Real.sqrt η) * (u i * u i) -
            2 * (Real.sqrt η * (Real.sqrt η)⁻¹) * (u i * v i) +
            ((Real.sqrt η)⁻¹ * (Real.sqrt η)⁻¹) * (v i * v i) := by ring
      _ = η * (u i * u i) - 2 * (u i * v i) + η⁻¹ * (v i * v i) := by
          rw [hsqrt, hcan, hinv]; ring
  linarith

lemma commonLyapunovBilin_self {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (ε : ℝ) (δx δy : Fin n × Fin m → ℝ) :
    commonLyapunovBilin H ε δx δy δx δy = commonLyapunov H ε δx δy :=
  rfl

lemma commonLyapunovBilin_symm {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (ε : ℝ) (δx₁ δy₁ δx₂ δy₂ : Fin n × Fin m → ℝ) :
    commonLyapunovBilin H ε δx₁ δy₁ δx₂ δy₂ = commonLyapunovBilin H ε δx₂ δy₂ δx₁ δy₁ := by
  simp only [commonLyapunovBilin, dotProduct_comm]

lemma commonLyapunovBilin_add_right {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (ε : ℝ) (δx₁ δy₁ δx₂ δy₂ δx₃ δy₃ : Fin n × Fin m → ℝ) :
    commonLyapunovBilin H ε δx₁ δy₁ (δx₂ + δx₃) (δy₂ + δy₃) =
      commonLyapunovBilin H ε δx₁ δy₁ δx₂ δy₂ + commonLyapunovBilin H ε δx₁ δy₁ δx₃ δy₃ := by
  have havg : coordAvg (δx₂ + δx₃) = coordAvg δx₂ + coordAvg δx₃ := by
    ext k; simp [coordAvg, Finset.sum_add_distrib, mul_add]
  have hperp : coordPerp (δx₂ + δx₃) = coordPerp δx₂ + coordPerp δx₃ := by
    ext p; simp [coordAvg, Finset.sum_add_distrib, mul_add]; ring
  have hres : gradTrackResid H (δx₂ + δx₃) (δy₂ + δy₃) =
      gradTrackResid H δx₂ δy₂ + gradTrackResid H δx₃ δy₃ := by
    ext p
    have hmv : ∀ j : Fin n, (H j *ᵥ fun l => δx₂ (j, l) + δx₃ (j, l)) p.2 =
        (H j *ᵥ fun l => δx₂ (j, l)) p.2 + (H j *ᵥ fun l => δx₃ (j, l)) p.2 := fun j =>
      congrFun (Matrix.mulVec_add (H j) (fun l => δx₂ (j, l)) (fun l => δx₃ (j, l))) p.2
    simp only [gradTrackResid, Pi.add_apply, hmv, Finset.sum_add_distrib, mul_add]
    ring
  simp only [commonLyapunovBilin, havg, hperp, hres, dotProduct_add]
  ring

lemma commonLyapunovBilin_smul_right {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (ε c : ℝ) (δx₁ δy₁ δx₂ δy₂ : Fin n × Fin m → ℝ) :
    commonLyapunovBilin H ε δx₁ δy₁ (c • δx₂) (c • δy₂) =
      c * commonLyapunovBilin H ε δx₁ δy₁ δx₂ δy₂ := by
  have havg : coordAvg (c • δx₂) = c • coordAvg δx₂ := by
    ext k; simp [coordAvg, ← Finset.mul_sum]; ring
  have hperp : coordPerp (c • δx₂) = c • coordPerp δx₂ := by
    ext p; simp [coordAvg, ← Finset.mul_sum]; ring
  have hres : gradTrackResid H (c • δx₂) (c • δy₂) =
      c • gradTrackResid H δx₂ δy₂ := by
    ext p
    have hmv : ∀ j : Fin n, (H j *ᵥ fun l => c * δx₂ (j, l)) p.2 =
        c * (H j *ᵥ fun l => δx₂ (j, l)) p.2 := by
      intro j
      have hvec : (fun l => c * δx₂ (j, l)) = c • (fun l => δx₂ (j, l)) := rfl
      rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    simp only [gradTrackResid, Pi.smul_apply, smul_eq_mul, hmv, ← Finset.mul_sum]
    ring
  simp only [commonLyapunovBilin, havg, hperp, hres, dotProduct_smul, smul_eq_mul]
  ring

lemma commonLyapunovBilin_young {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (δx₁ δy₁ δx₂ δy₂ : Fin n × Fin m → ℝ) :
    2 * commonLyapunovBilin H ε δx₁ δy₁ δx₂ δy₂ ≤
      η * commonLyapunov H ε δx₁ δy₁ + η⁻¹ * commonLyapunov H ε δx₂ δy₂ := by
  have h1 := two_mul_dotProduct_le hη (coordAvg δx₁) (coordAvg δx₂)
  have h2 := two_mul_dotProduct_le hη (coordPerp δx₁) (coordPerp δx₂)
  have h3 := two_mul_dotProduct_le hη (gradTrackResid H δx₁ δy₁) (gradTrackResid H δx₂ δy₂)
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  dsimp only [commonLyapunovBilin, commonLyapunov]
  nlinarith

lemma commonLyapunov_nonneg {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    {ε : ℝ} (hε : 0 < ε) (δx δy : Fin n × Fin m → ℝ) :
    0 ≤ commonLyapunov H ε δx δy := by
  dsimp only [commonLyapunov]
  have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (dotProduct_self_nonneg (coordAvg δx))
  have h2 := dotProduct_self_nonneg (coordPerp δx)
  have h3 := mul_nonneg hε.le (dotProduct_self_nonneg (gradTrackResid H δx δy))
  linarith

private lemma hasDerivAt_dotProduct_self {ι : Type*} [Fintype ι]
    {u : ℝ → ι → ℝ} {du : ι → ℝ} {t : ℝ}
    (hu : ∀ a : ι, HasDerivAt (fun s => u s a) (du a) t) :
    HasDerivAt (fun s => dotProduct (u s) (u s)) (2 * dotProduct (u t) du) t := by
  have hsum : HasDerivAt (fun s => ∑ a : ι, u s a * u s a)
      (∑ a : ι, (du a * u t a + u t a * du a)) t :=
    HasDerivAt.fun_sum fun a _ => (hu a).mul (hu a)
  have heq : (∑ a : ι, (du a * u t a + u t a * du a)) = 2 * dotProduct (u t) du := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  simpa only [dotProduct, heq] using hsum

/-- Time derivative of `commonLyapunov H ε (δx s) (δy s)` along coordinatewise differentiable
perturbations `(δx, δy)` with derivatives `(dx, dy)` at time `t`. -/
theorem hasDerivAt_commonLyapunov {n m : ℕ} (H : Fin n → Matrix (Fin m) (Fin m) ℝ) (ε : ℝ)
    {δx δy : ℝ → Fin n × Fin m → ℝ} {dx dy : Fin n × Fin m → ℝ} {t : ℝ}
    (hx : ∀ p, HasDerivAt (fun s => δx s p) (dx p) t)
    (hy : ∀ p, HasDerivAt (fun s => δy s p) (dy p) t) :
    HasDerivAt (fun s => commonLyapunov H ε (δx s) (δy s))
      (2 * commonLyapunovBilin H ε (δx t) (δy t) dx dy) t := by
  have havg : ∀ k : Fin m, HasDerivAt (fun s => coordAvg (δx s) k) (coordAvg dx k) t := by
    intro k
    simpa only [coordAvg_apply] using
      (HasDerivAt.fun_sum fun i _ => hx (i, k)).const_mul (n : ℝ)⁻¹
  have hperp : ∀ p : Fin n × Fin m,
      HasDerivAt (fun s => coordPerp (δx s) p) (coordPerp dx p) t := by
    intro p
    simpa only [coordPerp_apply] using (hx p).fun_sub (havg p.2)
  have hres : ∀ p : Fin n × Fin m,
      HasDerivAt (fun s => gradTrackResid H (δx s) (δy s) p) (gradTrackResid H dx dy p) t := by
    intro p
    have hmul : ∀ j : Fin n,
        HasDerivAt (fun s => (H j *ᵥ fun l => δx s (j, l)) p.2)
          ((H j *ᵥ fun l => dx (j, l)) p.2) t := by
      intro j
      simpa only [Matrix.mulVec, dotProduct] using
        HasDerivAt.fun_sum fun l _ => (hx (j, l)).const_mul (H j p.2 l)
    simpa only [gradTrackResid_apply] using
      (hy p).fun_sub ((HasDerivAt.fun_sum fun j _ => hmul j).const_mul (n : ℝ)⁻¹)
  have hd1 := (hasDerivAt_dotProduct_self havg).const_mul (n : ℝ)
  have hd2 := hasDerivAt_dotProduct_self hperp
  have hd3 := (hasDerivAt_dotProduct_self hres).const_mul ε
  have htot := (hd1.fun_add hd2).fun_add hd3
  have heq : (n : ℝ) * (2 * dotProduct (coordAvg (δx t)) (coordAvg dx)) +
      2 * dotProduct (coordPerp (δx t)) (coordPerp dx) +
      ε * (2 * dotProduct (gradTrackResid H (δx t) (δy t)) (gradTrackResid H dx dy)) =
      2 * commonLyapunovBilin H ε (δx t) (δy t) dx dy := by
    rw [commonLyapunovBilin_def]
    ring
  simpa only [commonLyapunov_def, heq] using htot

private lemma block_diag_mulVec_norm_sq_le {n m : ℕ}
    (H : Fin n → Matrix (Fin m) (Fin m) ℝ) (C_H_sq : ℝ)
    (hCH : ∑ i : Fin n, ∑ k : Fin m, ∑ l : Fin m, H i k l ^ 2 ≤ C_H_sq)
    (u : Fin n × Fin m → ℝ) :
    dotProduct (fun p : Fin n × Fin m => (H p.1 *ᵥ fun l => u (p.1, l)) p.2)
      (fun p : Fin n × Fin m => (H p.1 *ᵥ fun l => u (p.1, l)) p.2) ≤
      C_H_sq * dotProduct u u := by
  have h1 : dotProduct (fun p : Fin n × Fin m => (H p.1 *ᵥ fun l => u (p.1, l)) p.2)
      (fun p : Fin n × Fin m => (H p.1 *ᵥ fun l => u (p.1, l)) p.2) =
      ∑ i : Fin n, dotProduct (H i *ᵥ fun l => u (i, l)) (H i *ᵥ fun l => u (i, l)) := by
    rw [dotProduct, Fintype.sum_prod_type]; rfl
  have h2 : dotProduct u u = ∑ i : Fin n, dotProduct (fun l => u (i, l)) (fun l => u (i, l)) := by
    rw [dotProduct, Fintype.sum_prod_type]; rfl
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (dotProduct_mulVec_self_le (H i) _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (dotProduct_self_nonneg _)
  have hle_i : ∑ k : Fin m, ∑ l : Fin m, H i k l ^ 2 ≤
      ∑ i' : Fin n, ∑ k : Fin m, ∑ l : Fin m, H i' k l ^ 2 :=
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact hle_i.trans hCH

private lemma avg_block_diag_mulVec_norm_sq_le {n m : ℕ} (hn : 0 < n)
    (H : Fin n → Matrix (Fin m) (Fin m) ℝ) (C_H_sq : ℝ)
    (hCH : ∑ i : Fin n, ∑ k : Fin m, ∑ l : Fin m, H i k l ^ 2 ≤ C_H_sq)
    (u : Fin n × Fin m → ℝ) :
    let avgH : Fin m → ℝ := fun k => (n : ℝ)⁻¹ * ∑ i : Fin n, (H i *ᵥ fun l => u (i, l)) k
    (n : ℝ) * dotProduct avgH avgH ≤ C_H_sq * dotProduct u u := by
  dsimp only
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_k : dotProduct (fun k => (n : ℝ)⁻¹ * ∑ i : Fin n, (H i *ᵥ fun l => u (i, l)) k)
      (fun k => (n : ℝ)⁻¹ * ∑ i : Fin n, (H i *ᵥ fun l => u (i, l)) k) ≤ (n : ℝ)⁻¹ *
      ∑ i : Fin n, dotProduct (H i *ᵥ fun l => u (i, l)) (H i *ᵥ fun l => u (i, l)) := by
    rw [dotProduct]
    simp_rw [dotProduct]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun i => (H i *ᵥ fun l => u (i, l)) k)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, one_mul] at hcs
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq_pos : (0 : ℝ) < (n : ℝ) * n := mul_pos hn_pos hn_pos
    calc
      (n : ℝ)⁻¹ * (∑ i : Fin n, (H i *ᵥ fun l => u (i, l)) k) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (H i *ᵥ fun l => u (i, l)) k)
          = ((n : ℝ) * n)⁻¹ * (∑ i : Fin n, (H i *ᵥ fun l => u (i, l)) k) ^ 2 := by
            rw [mul_inv]; ring
      _ ≤ ((n : ℝ) * n)⁻¹ * ((n : ℝ) * ∑ i : Fin n, (H i *ᵥ fun l => u (i, l)) k ^ 2) :=
            mul_le_mul_of_nonneg_left (by simpa [mul_comm, sq] using hcs)
              (inv_nonneg.mpr hsq_pos.le)
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (H i *ᵥ fun l => u (i, l)) k * (H i *ᵥ fun l => u (i, l)) k := by
            rw [mul_inv, ← mul_assoc, mul_right_comm ((n : ℝ)⁻¹), inv_mul_cancel₀ hn_ne]
            simp [sq]
  have hmul_n : (n : ℝ) * dotProduct
      (fun k => (n : ℝ)⁻¹ * ∑ i : Fin n, (H i *ᵥ fun l => u (i, l)) k)
      (fun k => (n : ℝ)⁻¹ * ∑ i : Fin n, (H i *ᵥ fun l => u (i, l)) k) ≤
      ∑ i : Fin n, dotProduct (H i *ᵥ fun l => u (i, l)) (H i *ᵥ fun l => u (i, l)) := by
    have := mul_le_mul_of_nonneg_left hsum_k (Nat.cast_nonneg (α := ℝ) n)
    rwa [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul] at this
  refine hmul_n.trans ?_
  simpa [dotProduct, Fintype.sum_prod_type] using block_diag_mulVec_norm_sq_le H C_H_sq hCH u

/-- Quadratic norm equivalence of `commonLyapunov H ε` with the Euclidean state norm squared
`‖δx‖₂² + ‖δy‖₂²`. -/
theorem commonLyapunov_equiv_norm_sq {n m : ℕ} (hn : 0 < n)
    (H : Fin n → Matrix (Fin m) (Fin m) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c_lo > 0, ∃ c_hi > 0, ∀ δx δy : Fin n × Fin m → ℝ,
      c_lo * (dotProduct δx δx + dotProduct δy δy) ≤ commonLyapunov H ε δx δy ∧
      commonLyapunov H ε δx δy ≤ c_hi * (dotProduct δx δx + dotProduct δy δy) := by
  let C_H_sq : ℝ := ∑ i : Fin n, ∑ k : Fin m, ∑ l : Fin m, H i k l ^ 2
  have hCH_nonneg : 0 ≤ C_H_sq :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun l _ => sq_nonneg _
  let c_lo : ℝ := min (1 / (2 * (1 + 2 * C_H_sq))) (ε / 2)
  have hclo_pos : 0 < c_lo := lt_min (by positivity) (half_pos hε)
  let c_hi : ℝ := max (1 + 2 * ε * C_H_sq) (2 * ε)
  refine ⟨c_lo, hclo_pos, c_hi, lt_max_of_lt_left (by nlinarith), fun δx δy => ?_⟩
  have hpyth := dotProduct_eq_avg_add_perp hn δx
  let gBar : Fin m → ℝ := fun k => (n : ℝ)⁻¹ * ∑ j : Fin n, (H j *ᵥ fun l => δx (j, l)) k
  have hgBar_le : (n : ℝ) * dotProduct gBar gBar ≤ C_H_sq * dotProduct δx δx :=
    avg_block_diag_mulVec_norm_sq_le hn H C_H_sq le_rfl δx
  have hg_sum : (n : ℝ) * dotProduct gBar gBar = ∑ p : Fin n × Fin m, gBar p.2 * gBar p.2 := by
    rw [← dotProduct_const_agent (n := n) gBar, dotProduct]
  have hr_up : dotProduct (gradTrackResid H δx δy) (gradTrackResid H δx δy) ≤
      2 * dotProduct δy δy + 2 * (n : ℝ) * dotProduct gBar gBar := by
    rw [dotProduct, dotProduct, mul_assoc (2 : ℝ) (n : ℝ), hg_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    dsimp only [gradTrackResid, gBar]
    nlinarith [sq_nonneg (δy p + (n : ℝ)⁻¹ * ∑ j : Fin n, (H j *ᵥ fun l => δx (j, l)) p.2)]
  have hy_up : dotProduct δy δy ≤
      2 * dotProduct (gradTrackResid H δx δy) (gradTrackResid H δx δy) +
        2 * (n : ℝ) * dotProduct gBar gBar := by
    rw [dotProduct, dotProduct, mul_assoc (2 : ℝ) (n : ℝ), hg_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    dsimp only [gradTrackResid, gBar]
    nlinarith [sq_nonneg (δy p - 2 * ((n : ℝ)⁻¹ * ∑ j : Fin n, (H j *ᵥ fun l => δx (j, l)) p.2))]
  have hV_eq : commonLyapunov H ε δx δy =
      dotProduct δx δx + ε * dotProduct (gradTrackResid H δx δy) (gradTrackResid H δx δy) := by
    dsimp only [commonLyapunov]
    linarith [hpyth]
  have hclo_1 : c_lo * (1 + 2 * C_H_sq) ≤ 1 := by
    have h1 : c_lo ≤ 1 / (2 * (1 + 2 * C_H_sq)) := min_le_left _ _
    have hpos : 0 < 1 + 2 * C_H_sq := by linarith
    have := mul_le_mul_of_nonneg_right h1 hpos.le
    have hdiv : 1 / (2 * (1 + 2 * C_H_sq)) * (1 + 2 * C_H_sq) = 1 / 2 := by field_simp
    linarith
  have hclo_2 : 2 * c_lo ≤ ε := by
    have h2 : c_lo ≤ ε / 2 := min_le_right _ _
    linarith
  have hchi_1 : 1 + 2 * ε * C_H_sq ≤ c_hi := le_max_left _ _
  have hchi_2 : 2 * ε ≤ c_hi := le_max_right _ _
  have hdx_nn : 0 ≤ dotProduct δx δx := dotProduct_self_nonneg δx
  have hdy_nn : 0 ≤ dotProduct δy δy := dotProduct_self_nonneg δy
  have hr_nn : 0 ≤ dotProduct (gradTrackResid H δx δy) (gradTrackResid H δx δy) :=
    dotProduct_self_nonneg _
  rw [hV_eq]
  constructor
  · have hsum_le : dotProduct δx δx + dotProduct δy δy ≤
        (1 + 2 * C_H_sq) * dotProduct δx δx +
          2 * dotProduct (gradTrackResid H δx δy) (gradTrackResid H δx δy) := by linarith
    have hmul_clo := mul_le_mul_of_nonneg_left hsum_le hclo_pos.le
    nlinarith
  · nlinarith

private lemma exists_pos_rayleigh_lower_bound {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) :
    ∃ μ > 0, ∀ z : Fin m → ℝ, μ * dotProduct z z ≤ dotProduct z (A *ᵥ z) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, zero_lt_one, fun z => ?_⟩
    simp [dotProduct]
  · let S : Set (Fin m → ℝ) := {z : Fin m → ℝ | dotProduct z z = 1}
    have hS_ne : S.Nonempty := by
      refine ⟨Pi.single ⟨0, hm⟩ 1, ?_⟩
      simp only [S, Set.mem_ofPred_eq, dotProduct]
      rw [Fintype.sum_eq_single ⟨0, hm⟩]
      · simp
      · intro j hj; simp [Pi.single_eq_of_ne hj]
    have hcont_norm : Continuous (fun z : Fin m → ℝ => dotProduct z z) := by
      simp_rw [dotProduct]
      fun_prop
    have hS_compact : IsCompact S := by
      refine (isCompact_closedBall (0 : Fin m → ℝ) 1).of_isClosed_subset
        (isClosed_eq hcont_norm continuous_const) fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
      have hle : z k * z k ≤ ∑ l : Fin m, z l * z l :=
        Finset.single_le_sum (fun l _ => mul_self_nonneg (z l)) (Finset.mem_univ k)
      rw [← dotProduct, hz] at hle
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (z k), sq_abs (z k)]
    have hcont_q : Continuous (fun z : Fin m → ℝ => dotProduct z (A *ᵥ z)) := by
      simp_rw [dotProduct, Matrix.mulVec, dotProduct]
      fun_prop
    obtain ⟨z₀, hz₀, hmin⟩ := hS_compact.exists_isMinOn hS_ne hcont_q.continuousOn
    have hz₀_ne : z₀ ≠ 0 := fun h => by simp [S, h] at hz₀
    have hμ_pos : 0 < dotProduct z₀ (A *ᵥ z₀) := by
      simpa [star_trivial] using hA.dotProduct_mulVec_pos hz₀_ne
    refine ⟨dotProduct z₀ (A *ᵥ z₀), hμ_pos, fun z => ?_⟩
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hpos : 0 < dotProduct z z := by
        rw [dotProduct]
        refine Finset.sum_pos' (fun k _ => mul_self_nonneg (z k)) ?_
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
        exact ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
      let r : ℝ := Real.sqrt (dotProduct z z)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr_sq : r ^ 2 = dotProduct z z := Real.sq_sqrt hpos.le
      have hw_mem : r⁻¹ • z ∈ S := by
        simp only [S, Set.mem_ofPred_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [← mul_assoc, ← sq, inv_pow, ← hr_sq, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
      have hle : dotProduct z₀ (A *ᵥ z₀) ≤ dotProduct (r⁻¹ • z) (A *ᵥ (r⁻¹ • z)) := hmin hw_mem
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      calc
        dotProduct z₀ (A *ᵥ z₀) * dotProduct z z
            = dotProduct z z * dotProduct z₀ (A *ᵥ z₀) := mul_comm _ _
        _ ≤ dotProduct z z * (r⁻¹ * (r⁻¹ * dotProduct z (A *ᵥ z))) := hmul
        _ = (r ^ 2 * r⁻¹ ^ 2) * dotProduct z (A *ᵥ z) := by rw [hr_sq]; ring
        _ = dotProduct z (A *ᵥ z) := by
            rw [← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul]

private lemma laplacianKron_diss_of_sum_zero {n m : ℕ} (hn : 2 ≤ n) (G : WeightedDigraph n)
    {lam₂ : ℝ} (hlam : lam₂ ≤ G.algebraicConnectivity)
    (u : Fin n × Fin m → ℝ) (hu : ∀ k : Fin m, ∑ i : Fin n, u (i, k) = 0) :
    dotProduct u (laplacianKron G.laplacian *ᵥ u) ≤ -lam₂ * dotProduct u u := by
  have h1 : dotProduct u (laplacianKron G.laplacian *ᵥ u) =
      ∑ k : Fin m, dotProduct (fun i => u (i, k)) (G.laplacian *ᵥ fun i => u (i, k)) := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [dotProduct, laplacianKron_mulVec_apply]
  have h2 : dotProduct u u = ∑ k : Fin m, dotProduct (fun i => u (i, k)) (fun i => u (i, k)) := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have horth : dotProduct (fun i => u (i, k)) 1 = 0 := by
    simpa [dotProduct] using hu k
  have hray := WeightedDigraph.algebraicConnectivity_mul_dotProduct_le G hn horth
  rw [WeightedDigraph.dotProduct_symmetricLaplacian_mulVec] at hray
  have hle_alg : lam₂ * dotProduct (fun i => u (i, k)) (fun i => u (i, k)) ≤
      G.algebraicConnectivity * dotProduct (fun i => u (i, k)) (fun i => u (i, k)) :=
    mul_le_mul_of_nonneg_right hlam (dotProduct_self_nonneg _)
  linarith

private lemma laplacianKron_norm_sq_le {n m : ℕ} (G : WeightedDigraph n) {C_L_sq : ℝ}
    (hCL : ∑ i : Fin n, ∑ j : Fin n, G.laplacian i j ^ 2 ≤ C_L_sq)
    (u : Fin n × Fin m → ℝ) :
    dotProduct (laplacianKron G.laplacian *ᵥ u) (laplacianKron G.laplacian *ᵥ u) ≤
      C_L_sq * dotProduct u u := by
  have h1 : dotProduct (laplacianKron G.laplacian *ᵥ u) (laplacianKron G.laplacian *ᵥ u) =
      ∑ k : Fin m, dotProduct (G.laplacian *ᵥ fun i => u (i, k))
        (G.laplacian *ᵥ fun i => u (i, k)) := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [dotProduct, laplacianKron_mulVec_apply]
  have h2 : dotProduct u u = ∑ k : Fin m, dotProduct (fun i => u (i, k)) (fun i => u (i, k)) := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  refine (dotProduct_mulVec_self_le G.laplacian _).trans ?_
  exact mul_le_mul_of_nonneg_right hCL (dotProduct_self_nonneg _)

/-- **Common quadratic Lyapunov decay bound**:
for `2 ≤ n`, a nonempty finite family of strongly connected weight-balanced digraphs
`G : Fin M → WeightedDigraph n`, and local Hessian matrices `H : Fin n → Matrix (Fin m) (Fin m) ℝ`
with `(∑ i, H i).PosDef`, there exist `α₀ > 0`, `ε > 0`, `c > 0`, `c_lo > 0`, `c_hi > 0` such that
for all `0 < α ≤ α₀`, all `idx : Fin M`, and all `(δx, δy)` in `InvariantSubspace H δx δy`, the
Lyapunov derivative along `systemMatrix (G idx).laplacian (agentBlockDiag H) 1 1 α` satisfies
`2 * commonLyapunovBilin H ε δx δy dx dy ≤ -c * α * commonLyapunov H ε δx δy`. -/
theorem exists_common_lyapunov_decay_bound {n m M : ℕ} (hn : 2 ≤ n) (hM : 0 < M)
    (G : Fin M → WeightedDigraph n)
    (hconn : ∀ idx : Fin M, (G idx).IsStronglyConnected)
    (hbal : ∀ idx : Fin M, (G idx).IsWeightBalanced)
    (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (hH_pd : (∑ i : Fin n, H i).PosDef) :
    ∃ α₀ > 0, ∃ ε > 0, ∃ c > 0, ∃ c_lo > 0, ∃ c_hi > 0,
      (∀ δx δy : Fin n × Fin m → ℝ,
        c_lo * (dotProduct δx δx + dotProduct δy δy) ≤ commonLyapunov H ε δx δy ∧
        commonLyapunov H ε δx δy ≤ c_hi * (dotProduct δx δx + dotProduct δy δy)) ∧
      (∀ {α : ℝ}, 0 < α → α ≤ α₀ → ∀ idx : Fin M, ∀ δx δy : Fin n × Fin m → ℝ,
        InvariantSubspace H δx δy →
        let d := systemMatrix (G idx).laplacian (agentBlockDiag H) 1 1 α *ᵥ Sum.elim δx δy
        2 * commonLyapunovBilin H ε δx δy (d ∘ Sum.inl) (d ∘ Sum.inr) ≤
          -c * α * commonLyapunov H ε δx δy) := by
  have hn_pos : 0 < n := by omega
  let H_bar : Matrix (Fin m) (Fin m) ℝ := (n : ℝ)⁻¹ • ∑ i : Fin n, H i
  have hH_bar_pd : H_bar.PosDef := hH_pd.smul (inv_pos.mpr (Nat.cast_pos.mpr hn_pos))
  obtain ⟨μ, hμ_pos, hμ_lb⟩ := exists_pos_rayleigh_lower_bound hH_bar_pd
  let idx₀ : Fin M := ⟨0, hM⟩
  let lam₂ : ℝ := Finset.inf' Finset.univ ⟨idx₀, Finset.mem_univ idx₀⟩
    (fun idx => (G idx).algebraicConnectivity)
  have hlam₂_pos : 0 < lam₂ :=
    (Finset.lt_inf'_iff _).mpr fun idx _ =>
      WeightedDigraph.algebraicConnectivity_pos hn (hconn idx) (hbal idx)
  let C_L_sq : ℝ := 1 + ∑ idx : Fin M, ∑ i : Fin n, ∑ j : Fin n, (G idx).laplacian i j ^ 2
  have hCL_pos : 0 < C_L_sq := by
    have : 0 ≤ ∑ idx : Fin M, ∑ i : Fin n, ∑ j : Fin n, (G idx).laplacian i j ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  let C_H_sq : ℝ := 1 + ∑ i : Fin n, ∑ k : Fin m, ∑ l : Fin m, H i k l ^ 2
  have hCH_pos : 0 < C_H_sq := by
    have : 0 ≤ ∑ i : Fin n, ∑ k : Fin m, ∑ l : Fin m, H i k l ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hCH_bound : ∑ i : Fin n, ∑ k : Fin m, ∑ l : Fin m, H i k l ^ 2 ≤ C_H_sq := by
    dsimp only [C_H_sq]; linarith
  let K_perp : ℝ := 3 * C_H_sq * (C_L_sq + C_H_sq)
  let K_r : ℝ := 3 * C_H_sq
  let K_bar : ℝ := 3 * C_H_sq ^ 2
  let ε : ℝ := min 1 (lam₂ ^ 2 / (2 * (K_perp + 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  let α₀ : ℝ := min 1 (min (μ * lam₂ / (2 * (C_H_sq + 1)))
    (min (μ * lam₂ / (2 * (ε * K_bar + 1))) (ε * lam₂ ^ 2 / (4 * (2 + ε * K_r + 1)))))
  have hα₀_pos : 0 < α₀ :=
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let c : ℝ := min (μ / 2) (lam₂ / 4)
  have hc_pos : 0 < c := lt_min (half_pos hμ_pos) (by positivity)
  obtain ⟨c_lo, hclo_pos, c_hi, hchi_pos, hnorm_eq⟩ := commonLyapunov_equiv_norm_sq hn_pos H hε_pos
  refine ⟨α₀, hα₀_pos, ε, hε_pos, c, hc_pos, c_lo, hclo_pos, c_hi, hchi_pos, hnorm_eq, ?_⟩
  intro α hα_pos hα_le idx δx δy hinv d
  have hα_le_one : α ≤ 1 := hα_le.trans (min_le_left _ _)
  let L := (G idx).laplacian
  let dx : Fin n × Fin m → ℝ := d ∘ Sum.inl
  let dy : Fin n × Fin m → ℝ := d ∘ Sum.inr
  have hdx_eq : ∀ i k, dx (i, k) = (laplacianKron L *ᵥ δx) (i, k) - α * δy (i, k) := by
    intro i k
    dsimp only [dx, Function.comp_apply, d]
    rw [systemMatrix_one_one_mulVec]
    rfl
  have hdy_eq : ∀ i k, dy (i, k) =
      (laplacianKron L *ᵥ δy) (i, k) + (H i *ᵥ fun l => dx (i, l)) k := by
    intro i k
    have hrow : (d ∘ Sum.inr) (i, k) =
        (agentBlockDiag H *ᵥ (laplacianKron L *ᵥ δx)) (i, k) +
          (laplacianKron L *ᵥ δy) (i, k) - α * (agentBlockDiag H *ᵥ δy) (i, k) := by
      dsimp only [Function.comp_apply, d]
      rw [systemMatrix_one_one_mulVec]
      rfl
    have hdx_row : (H i *ᵥ fun l => dx (i, l)) k =
        (H i *ᵥ fun l => (laplacianKron L *ᵥ δx) (i, l)) k -
          α * (H i *ᵥ fun l => δy (i, l)) k := by
      have hvec : (fun l => dx (i, l)) =
          (fun l => (laplacianKron L *ᵥ δx) (i, l)) - α • (fun l => δy (i, l)) := by
        ext l; exact hdx_eq i l
      rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show dy (i, k) = (d ∘ Sum.inr) (i, k) from rfl, hrow, hdx_row]
    simp only [agentBlockDiag_mulVec]
    ring
  let xBar : Fin m → ℝ := coordAvg δx
  let xPerp : Fin n × Fin m → ℝ := coordPerp δx
  let gBar : Fin m → ℝ := fun k => (n : ℝ)⁻¹ * ∑ j : Fin n, (H j *ᵥ fun l => δx (j, l)) k
  let r : Fin n × Fin m → ℝ := gradTrackResid H δx δy
  let eAvg : Fin m → ℝ := fun k => (n : ℝ)⁻¹ * ∑ i : Fin n, (H i *ᵥ fun l => xPerp (i, l)) k
  have hL_split : laplacianKron L *ᵥ δx = laplacianKron L *ᵥ xPerp := by
    have hsplit : δx = xPerp + (fun p : Fin n × Fin m => xBar p.2) := by
      ext p; simp [xPerp, coordPerp, xBar]
    rw [hsplit, Matrix.mulVec_add, laplacianKron_mulVec_const_agent (G idx) xBar, add_zero]
  have hLy_split : laplacianKron L *ᵥ δy = laplacianKron L *ᵥ r := by
    have hsplit : δy = r + (fun p : Fin n × Fin m => gBar p.2) := by
      ext p; simp [r, gradTrackResid, gBar]
    rw [hsplit, Matrix.mulVec_add, laplacianKron_mulVec_const_agent (G idx) gBar, add_zero]
  have hsum_dy : ∀ k : Fin m, (n : ℝ)⁻¹ * ∑ i : Fin n, δy (i, k) = gBar k := by
    intro k
    have hk := hinv k
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hk
    simp only [gBar, hk]
  have hsum_H : ∀ k : Fin m,
      (n : ℝ)⁻¹ * ∑ i : Fin n, (H i *ᵥ fun l => δx (i, l)) k = (H_bar *ᵥ xBar) k + eAvg k := by
    intro k
    have hdecomp : ∀ i : Fin n, (H i *ᵥ fun l => δx (i, l)) k =
        (H i *ᵥ xBar) k + (H i *ᵥ fun l => xPerp (i, l)) k := by
      intro i
      have hvec : (fun l => δx (i, l)) = xBar + (fun l => xPerp (i, l)) := by
        ext l; simp [xPerp, xBar]
      rw [hvec, Matrix.mulVec_add, Pi.add_apply]
    have hHbar_app : (H_bar *ᵥ xBar) k = (n : ℝ)⁻¹ * ∑ i : Fin n, (H i *ᵥ xBar) k := by
      simp [H_bar, Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp_rw [hdecomp, Finset.sum_add_distrib, mul_add, hHbar_app, eAvg]
  have hdx_bar : coordAvg dx = -α • (H_bar *ᵥ xBar + eAvg) := by
    ext k
    have hsum_L := sum_laplacianKron_mulVec_eq_zero (hbal idx) δx k
    have h1 : coordAvg dx k = -α * gBar k := by
      simp only [coordAvg, hdx_eq, Finset.sum_sub_distrib, L, hsum_L, zero_sub, ← Finset.mul_sum]
      rw [mul_neg, ← mul_assoc, mul_comm (n : ℝ)⁻¹ α, mul_assoc, hsum_dy k]
      ring
    rw [h1]
    dsimp only [gBar]
    rw [hsum_H k]
    simp [Pi.smul_apply, smul_eq_mul]
  have hdx_perp : coordPerp dx = laplacianKron L *ᵥ xPerp - α • r := by
    ext ⟨i, k⟩
    have hbar_k : coordAvg dx k = -α * gBar k := by
      rw [hdx_bar]
      simp [Pi.smul_apply, smul_eq_mul, gBar, ← hsum_H k]
    have hL_ik := congrFun hL_split (i, k)
    simp only [coordPerp, hdx_eq, hbar_k, hL_ik, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, r,
      gradTrackResid, gBar]
    ring
  let h_dx : Fin n × Fin m → ℝ := fun p => (H p.1 *ᵥ fun l => dx (p.1, l)) p.2
  have hdr : gradTrackResid H dx dy = laplacianKron L *ᵥ r + coordPerp h_dx := by
    ext ⟨i, k⟩
    have hLy_ik := congrFun hLy_split (i, k)
    simp only [gradTrackResid, hdy_eq, hLy_ik, coordPerp, coordAvg, h_dx, Pi.add_apply]
    ring
  have hL_diss : ∀ u : Fin n × Fin m → ℝ, (∀ k : Fin m, ∑ i : Fin n, u (i, k) = 0) →
      dotProduct u (laplacianKron L *ᵥ u) ≤ -lam₂ * dotProduct u u :=
    laplacianKron_diss_of_sum_zero hn (G idx) (Finset.inf'_le _ (Finset.mem_univ idx))
  have hL_norm : ∀ u : Fin n × Fin m → ℝ,
      dotProduct (laplacianKron L *ᵥ u) (laplacianKron L *ᵥ u) ≤ C_L_sq * dotProduct u u := by
    refine laplacianKron_norm_sq_le (G idx) ?_
    have hle_idx : ∑ i : Fin n, ∑ j : Fin n, (G idx).laplacian i j ^ 2 ≤
        ∑ idx' : Fin M, ∑ i : Fin n, ∑ j : Fin n, (G idx').laplacian i j ^ 2 :=
      Finset.single_le_sum
        (f := fun idx' : Fin M => ∑ i : Fin n, ∑ j : Fin n, (G idx').laplacian i j ^ 2)
        (fun idx' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ idx)
    exact le_add_of_nonneg_of_le zero_le_one hle_idx
  have hH_norm := block_diag_mulVec_norm_sq_le H C_H_sq hCH_bound
  have heAvg_le : (n : ℝ) * dotProduct eAvg eAvg ≤ C_H_sq * dotProduct xPerp xPerp :=
    avg_block_diag_mulVec_norm_sq_le hn_pos H C_H_sq hCH_bound xPerp
  have hgBar_le : (n : ℝ) * dotProduct gBar gBar ≤
      C_H_sq * ((n : ℝ) * dotProduct xBar xBar + dotProduct xPerp xPerp) := by
    rw [← dotProduct_eq_avg_add_perp hn_pos δx]
    exact avg_block_diag_mulVec_norm_sq_le hn_pos H C_H_sq hCH_bound δx
  have hterm1 : 2 * ((n : ℝ) * dotProduct xBar (coordAvg dx)) ≤
      -α * (n : ℝ) * μ * dotProduct xBar xBar + α * (C_H_sq / μ) * dotProduct xPerp xPerp := by
    rw [hdx_bar, dotProduct_smul, smul_eq_mul, dotProduct_add]
    have h1 := hμ_lb xBar
    have h2 := two_mul_dotProduct_le hμ_pos xBar (-eAvg)
    simp only [dotProduct_neg, neg_dotProduct, neg_neg] at h2
    have hdiv : (n : ℝ) * (μ⁻¹ * dotProduct eAvg eAvg) ≤ (C_H_sq / μ) * dotProduct xPerp xPerp := by
      rw [div_eq_mul_inv, mul_comm C_H_sq, mul_assoc, mul_left_comm (n : ℝ) μ⁻¹]
      exact mul_le_mul_of_nonneg_left heAvg_le (inv_nonneg.mpr hμ_pos.le)
    have hsum12 : 2 * (dotProduct xBar (H_bar *ᵥ xBar) + dotProduct xBar eAvg) ≥
        μ * dotProduct xBar xBar - μ⁻¹ * dotProduct eAvg eAvg := by linarith only [h1, h2]
    have hmul_na := mul_le_mul_of_nonneg_left hsum12
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hα_pos.le)
    calc
      2 * ((n : ℝ) * (-α * (dotProduct xBar (H_bar *ᵥ xBar) + dotProduct xBar eAvg)))
          = -((n : ℝ) * α * (2 * (dotProduct xBar (H_bar *ᵥ xBar) +
              dotProduct xBar eAvg))) := by ring
      _ ≤ -((n : ℝ) * α * (μ * dotProduct xBar xBar - μ⁻¹ * dotProduct eAvg eAvg)) := by
            linarith only [hmul_na]
      _ = -α * (n : ℝ) * μ * dotProduct xBar xBar +
            α * ((n : ℝ) * (μ⁻¹ * dotProduct eAvg eAvg)) := by ring
      _ ≤ -α * (n : ℝ) * μ * dotProduct xBar xBar + α * (C_H_sq / μ) * dotProduct xPerp xPerp := by
            have := mul_le_mul_of_nonneg_left hdiv hα_pos.le
            linarith only [this]
  have hterm2 : 2 * dotProduct xPerp (coordPerp dx) ≤
      -(3 / 2 : ℝ) * lam₂ * dotProduct xPerp xPerp + (2 * α ^ 2 / lam₂) * dotProduct r r := by
    rw [hdx_perp, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hdiss := hL_diss xPerp (sum_coordPerp_eq_zero hn_pos δx)
    have hyoung := two_mul_dotProduct_le (half_pos hlam₂_pos) xPerp (-(α • r))
    simp only [dotProduct_neg, neg_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul] at hyoung
    have hinv : (lam₂ / 2)⁻¹ * (α * (α * dotProduct r r)) =
        (2 * α ^ 2 / lam₂) * dotProduct r r := by field_simp
    linarith only [hdiss, hyoung, hinv]
  have hhdx_le : dotProduct (coordPerp h_dx) (coordPerp h_dx) ≤
      K_perp * dotProduct xPerp xPerp + K_r * α ^ 2 * dotProduct r r +
        K_bar * α ^ 2 * ((n : ℝ) * dotProduct xBar xBar) := by
    have hperp_le : dotProduct (coordPerp h_dx) (coordPerp h_dx) ≤ dotProduct h_dx h_dx := by
      have hp := dotProduct_eq_avg_add_perp hn_pos h_dx
      have hnn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (dotProduct_self_nonneg (coordAvg h_dx))
      linarith only [hp, hnn]
    have hdx_bound : dotProduct dx dx ≤
        3 * dotProduct (laplacianKron L *ᵥ xPerp) (laplacianKron L *ᵥ xPerp) +
          3 * α ^ 2 * dotProduct r r +
          3 * α ^ 2 * ((n : ℝ) * dotProduct gBar gBar) := by
      have hg_expand := dotProduct_const_agent (n := n) gBar
      rw [dotProduct, dotProduct, dotProduct, ← hg_expand, dotProduct,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have hp : dx p = (laplacianKron L *ᵥ xPerp) p - α * r p - α * gBar p.2 := by
        rcases p with ⟨i, k⟩
        have hL_ik := congrFun hL_split (i, k)
        simp only [hdx_eq, hL_ik, r, gradTrackResid, gBar]
        ring
      rw [hp]
      let a₁ := (laplacianKron L *ᵥ xPerp) p
      let a₂ := α * r p
      let a₃ := α * gBar p.2
      have hsq :
          (a₁ - a₂ - a₃) * (a₁ - a₂ - a₃) ≤ 3 * (a₁ * a₁) + 3 * (a₂ * a₂) + 3 * (a₃ * a₃) := by
        nlinarith only [sq_nonneg (a₁ + a₂), sq_nonneg (a₁ + a₃), sq_nonneg (a₂ - a₃)]
      calc
        (a₁ - a₂ - a₃) * (a₁ - a₂ - a₃)
            ≤ 3 * (a₁ * a₁) + 3 * (a₂ * a₂) + 3 * (a₃ * a₃) := hsq
        _ = 3 * ((laplacianKron L *ᵥ xPerp) p * (laplacianKron L *ᵥ xPerp) p) +
              3 * α ^ 2 * (r p * r p) + 3 * α ^ 2 * (gBar p.2 * gBar p.2) := by
            dsimp only [a₁, a₂, a₃]; ring
    have hL_xp := hL_norm xPerp
    have hh_dx := hH_norm dx
    have hα_sq_le : α ^ 2 ≤ 1 := by nlinarith only [hα_pos, hα_le_one]
    have h1 : dotProduct dx dx ≤
        3 * C_L_sq * dotProduct xPerp xPerp + 3 * α ^ 2 * dotProduct r r +
          3 * C_H_sq * α ^ 2 * ((n : ℝ) * dotProduct xBar xBar) +
          3 * C_H_sq * dotProduct xPerp xPerp := by
      have hg_mul := mul_le_mul_of_nonneg_left hgBar_le (by positivity : (0 : ℝ) ≤ 3 * α ^ 2)
      have hxp_mul : 3 * α ^ 2 * (C_H_sq * dotProduct xPerp xPerp) ≤
          3 * C_H_sq * dotProduct xPerp xPerp := by
        have hnn := mul_nonneg hCH_pos.le (dotProduct_self_nonneg xPerp)
        nlinarith only [hα_sq_le, hnn]
      linarith only [hdx_bound, hL_xp, hg_mul, hxp_mul]
    have h2 := mul_le_mul_of_nonneg_left h1 hCH_pos.le
    calc
      dotProduct (coordPerp h_dx) (coordPerp h_dx)
          ≤ dotProduct h_dx h_dx := hperp_le
      _ ≤ C_H_sq * dotProduct dx dx := hh_dx
      _ ≤ C_H_sq * (3 * C_L_sq * dotProduct xPerp xPerp + 3 * α ^ 2 * dotProduct r r +
            3 * C_H_sq * α ^ 2 * ((n : ℝ) * dotProduct xBar xBar) +
            3 * C_H_sq * dotProduct xPerp xPerp) := h2
      _ = K_perp * dotProduct xPerp xPerp + K_r * α ^ 2 * dotProduct r r +
            K_bar * α ^ 2 * ((n : ℝ) * dotProduct xBar xBar) := by
          dsimp only [K_perp, K_r, K_bar]; ring
  have hterm3 : 2 * (ε * dotProduct r (gradTrackResid H dx dy)) ≤
      (-ε * lam₂ + (ε * K_r / lam₂) * α ^ 2) * dotProduct r r +
        (ε * K_perp / lam₂) * dotProduct xPerp xPerp +
        (ε * K_bar / lam₂) * α ^ 2 * ((n : ℝ) * dotProduct xBar xBar) := by
    rw [hdr, dotProduct_add]
    have hdiss := hL_diss r (sum_gradTrackResid_eq_zero hn_pos hinv)
    have hyoung := two_mul_dotProduct_le hlam₂_pos r (coordPerp h_dx)
    have hmul_ε := mul_le_mul_of_nonneg_left hyoung hε_pos.le
    have hdiv_r : ε * (lam₂⁻¹ * dotProduct (coordPerp h_dx) (coordPerp h_dx)) ≤
        (ε * K_perp / lam₂) * dotProduct xPerp xPerp + (ε * K_r / lam₂) * α ^ 2 * dotProduct r r +
          (ε * K_bar / lam₂) * α ^ 2 * ((n : ℝ) * dotProduct xBar xBar) := by
      have h1 := mul_le_mul_of_nonneg_left hhdx_le
        (mul_nonneg hε_pos.le (inv_nonneg.mpr hlam₂_pos.le))
      calc
        ε * (lam₂⁻¹ * dotProduct (coordPerp h_dx) (coordPerp h_dx))
            = (ε * lam₂⁻¹) * dotProduct (coordPerp h_dx) (coordPerp h_dx) := by ring
        _ ≤ (ε * lam₂⁻¹) * (K_perp * dotProduct xPerp xPerp + K_r * α ^ 2 * dotProduct r r +
              K_bar * α ^ 2 * ((n : ℝ) * dotProduct xBar xBar)) := h1
        _ = (ε * K_perp / lam₂) * dotProduct xPerp xPerp +
              (ε * K_r / lam₂) * α ^ 2 * dotProduct r r +
              (ε * K_bar / lam₂) * α ^ 2 * ((n : ℝ) * dotProduct xBar xBar) := by
            simp only [div_eq_mul_inv]; ring
    have hdiss_ε := mul_le_mul_of_nonneg_left hdiss hε_pos.le
    linarith only [hdiss_ε, hmul_ε, hdiv_r]
  have h_bar_coeff : -α * μ + (ε * K_bar / lam₂) * α ^ 2 ≤ -c * α := by
    have hα_b : α ≤ μ * lam₂ / (2 * (ε * K_bar + 1)) :=
      hα_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h1 : (ε * K_bar / lam₂) * α ≤ μ / 2 := by
      have hpos : 0 < 2 * (ε * K_bar + 1) := by positivity
      have hmul := (le_div_iff₀ hpos).mp hα_b
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hlam₂_pos zero_lt_two]
      nlinarith only [hmul, hα_pos, hμ_pos, hlam₂_pos]
    have hc_le : c ≤ μ / 2 := min_le_left _ _
    have hmul_a : (ε * K_bar / lam₂) * α ^ 2 ≤ (μ / 2) * α := by
      calc
        (ε * K_bar / lam₂) * α ^ 2 = ((ε * K_bar / lam₂) * α) * α := by ring
        _ ≤ (μ / 2) * α := mul_le_mul_of_nonneg_right h1 hα_pos.le
    nlinarith only [hmul_a, hc_le, hα_pos]
  have h_perp_coeff : -(3 / 2 : ℝ) * lam₂ + (C_H_sq / μ) * α + ε * K_perp / lam₂ ≤ -c * α := by
    have hε_b : ε ≤ lam₂ ^ 2 / (2 * (K_perp + 1)) := min_le_right _ _
    have hα_b : α ≤ μ * lam₂ / (2 * (C_H_sq + 1)) :=
      hα_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 : ε * K_perp / lam₂ ≤ lam₂ / 2 := by
      rw [div_le_div_iff₀ hlam₂_pos zero_lt_two]
      have hpos : 0 < 2 * (K_perp + 1) := by positivity
      have := (le_div_iff₀ hpos).mp hε_b
      nlinarith only [this, hε_pos, hlam₂_pos]
    have h2 : (C_H_sq / μ) * α ≤ lam₂ / 2 := by
      have hpos : 0 < 2 * (C_H_sq + 1) := by positivity
      have hmul := (le_div_iff₀ hpos).mp hα_b
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hμ_pos zero_lt_two]
      nlinarith only [hmul, hα_pos, hμ_pos, hlam₂_pos]
    have hc_le : c ≤ lam₂ / 4 := min_le_right _ _
    have hc_a : c * α ≤ lam₂ / 4 := by
      have hca1 : c * α ≤ (lam₂ / 4) * α := mul_le_mul_of_nonneg_right hc_le hα_pos.le
      nlinarith only [hca1, hα_le_one, hlam₂_pos]
    linarith only [h1, h2, hc_a, hlam₂_pos]
  have h_r_coeff : -ε * lam₂ + (2 * α ^ 2 / lam₂) + (ε * K_r / lam₂) * α ^ 2 ≤ -c * α * ε := by
    have hα_b : α ≤ ε * lam₂ ^ 2 / (4 * (2 + ε * K_r + 1)) :=
      hα_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hα_sq : α ^ 2 ≤ α := by nlinarith only [hα_pos, hα_le_one]
    have h1 : 2 * α ^ 2 / lam₂ + (ε * K_r / lam₂) * α ^ 2 ≤ (ε * lam₂ / 4) * α := by
      have hpos : 0 < 4 * (2 + ε * K_r + 1) := by positivity
      have hmul := (le_div_iff₀ hpos).mp hα_b
      have hprod : (2 + ε * K_r) * α ≤ ε * lam₂ ^ 2 / 4 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
        nlinarith only [hmul, hα_pos]
      calc
        2 * α ^ 2 / lam₂ + (ε * K_r / lam₂) * α ^ 2
            = ((2 + ε * K_r) * α) * α / lam₂ := by ring
        _ ≤ (ε * lam₂ ^ 2 / 4) * α / lam₂ := by gcongr
        _ = (ε * lam₂ / 4) * α := by field_simp
    have hc_le : c ≤ lam₂ / 4 := min_le_right _ _
    have h1_le : (ε * lam₂ / 4) * α ≤ ε * lam₂ / 4 := by
      simpa using mul_le_mul_of_nonneg_left hα_le_one (by positivity : 0 ≤ ε * lam₂ / 4)
    have hc_a : c * α * ε ≤ ε * lam₂ / 4 := by
      have hca1 : c * α ≤ lam₂ / 4 := by
        have := mul_le_mul_of_nonneg_right hc_le hα_pos.le
        nlinarith only [this, hα_le_one, hlam₂_pos]
      calc
        c * α * ε = (c * α) * ε := rfl
        _ ≤ (lam₂ / 4) * ε := mul_le_mul_of_nonneg_right hca1 hε_pos.le
        _ = ε * lam₂ / 4 := by ring
    have h12 : 2 * α ^ 2 / lam₂ + (ε * K_r / lam₂) * α ^ 2 ≤ ε * lam₂ / 4 := h1.trans h1_le
    have hq_id : -ε * lam₂ + ε * lam₂ / 4 = -(ε * lam₂ / 4) - ε * lam₂ / 2 := by ring
    have hhalf_nn : 0 ≤ ε * lam₂ / 2 := by positivity
    calc
      -ε * lam₂ + (2 * α ^ 2 / lam₂) + (ε * K_r / lam₂) * α ^ 2
          = -ε * lam₂ + (2 * α ^ 2 / lam₂ + (ε * K_r / lam₂) * α ^ 2) := by ring
      _ ≤ -ε * lam₂ + ε * lam₂ / 4 := add_le_add_right h12 _
      _ = -(ε * lam₂ / 4) - ε * lam₂ / 2 := hq_id
      _ ≤ -(ε * lam₂ / 4) := sub_le_self _ hhalf_nn
      _ ≤ -(c * α * ε) := neg_le_neg hc_a
      _ = -c * α * ε := by ring
  have hnx_nn : 0 ≤ (n : ℝ) * dotProduct xBar xBar :=
    mul_nonneg (Nat.cast_nonneg n) (dotProduct_self_nonneg xBar)
  have hxp_nn : 0 ≤ dotProduct xPerp xPerp := dotProduct_self_nonneg xPerp
  have hr_nn : 0 ≤ dotProduct r r := dotProduct_self_nonneg r
  have hm1 := mul_le_mul_of_nonneg_right h_bar_coeff hnx_nn
  have hm2 := mul_le_mul_of_nonneg_right h_perp_coeff hxp_nn
  have hm3 := mul_le_mul_of_nonneg_right h_r_coeff hr_nn
  dsimp only [commonLyapunovBilin, commonLyapunov, dx, dy]
  change 2 * ((n : ℝ) * dotProduct xBar (coordAvg dx) + dotProduct xPerp (coordPerp dx) +
    ε * dotProduct r (gradTrackResid H dx dy)) ≤
    -c * α * ((n : ℝ) * dotProduct xBar xBar + dotProduct xPerp xPerp + ε * dotProduct r r)
  linarith only [hterm1, hterm2, hterm3, hm1, hm2, hm3]

/-- **Complex eigenvalue left-half-plane bound**:
for `2 ≤ n`, strongly connected weight-balanced `G`, local Hessian matrices
`H : Fin n → Matrix (Fin m) (Fin m) ℝ` with `(∑ i, H i).PosDef`, and `0 < α ≤ α₀`, every nonzero
complex eigenvalue `μ` of the unquantized system matrix
`systemMatrix G.laplacian (agentBlockDiag H) 1 1 α` satisfies `μ.re < 0`. -/
theorem systemMatrix_unquantized_eigenvalue_re_lt_zero {n m : ℕ} (hn : 2 ≤ n)
    {G : WeightedDigraph n} (hconn : G.IsStronglyConnected) (hbal : G.IsWeightBalanced)
    (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (hH_pd : (∑ i : Fin n, H i).PosDef) :
    ∃ α₀ > 0, ∀ {α : ℝ}, 0 < α → α ≤ α₀ →
      ∀ {μ : ℂ}, μ ≠ 0 → ∀ {v : (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℂ}, v ≠ 0 →
        (systemMatrix G.laplacian (agentBlockDiag H) 1 1 α).map Complex.ofReal *ᵥ v = μ • v →
          μ.re < 0 := by
  obtain ⟨α₀, hα₀_pos, ε, hε_pos, c, hc_pos, c_lo, hclo_pos, _, _, hnorm_eq, hdecay⟩ :=
    exists_common_lyapunov_decay_bound hn zero_lt_one (fun _ : Fin 1 => G)
      (fun _ => hconn) (fun _ => hbal) H hH_pd
  refine ⟨α₀, hα₀_pos, fun {α} hα_pos hα_le {μ} hμ_ne {v} hv_ne heig => ?_⟩
  let M := systemMatrix G.laplacian (agentBlockDiag H) 1 1 α
  let w : Fin m → (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℝ := fun k =>
    Sum.elim (fun p : Fin n × Fin m => -H p.1 k p.2)
      (fun p : Fin n × Fin m => if p.2 = k then (1 : ℝ) else 0)
  have hleft_orth : ∀ (k : Fin m) (δ : (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℝ),
      dotProduct (w k) (M *ᵥ δ) = 0 := by
    intro k δ
    have hsum_L := sum_laplacianKron_mulVec_eq_zero hbal (δ ∘ Sum.inr) k
    have hM_mul : M *ᵥ δ = Sum.elim
        (laplacianKron G.laplacian *ᵥ (δ ∘ Sum.inl) - α • (δ ∘ Sum.inr))
        (agentBlockDiag H *ᵥ (laplacianKron G.laplacian *ᵥ (δ ∘ Sum.inl)) +
          laplacianKron G.laplacian *ᵥ (δ ∘ Sum.inr) -
          α • (agentBlockDiag H *ᵥ (δ ∘ Sum.inr))) := by
      dsimp only [M]
      conv_lhs => rw [← Sum.elim_comp_inl_inr δ, systemMatrix_one_one_mulVec]
    rw [hM_mul]
    simp only [w, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_prod_type]
    have h1 : ∑ x : Fin n, ∑ y : Fin m,
        (-H x k y) * (laplacianKron G.laplacian *ᵥ (δ ∘ Sum.inl) - α • (δ ∘ Sum.inr)) (x, y) =
        -(∑ x : Fin n, ∑ y : Fin m, H x k y * (laplacianKron G.laplacian *ᵥ (δ ∘ Sum.inl)) (x, y)) +
          α * ∑ x : Fin n, ∑ y : Fin m, H x k y * δ (Sum.inr (x, y)) := by
      have hterm : ∀ x : Fin n, ∀ y : Fin m,
          (-H x k y) * (laplacianKron G.laplacian *ᵥ (δ ∘ Sum.inl) - α • (δ ∘ Sum.inr)) (x, y) =
          -(H x k y * (laplacianKron G.laplacian *ᵥ (δ ∘ Sum.inl)) (x, y)) +
            α * (H x k y * δ (Sum.inr (x, y))) := by
        intro x y
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have h2 : ∑ x : Fin n, ∑ y : Fin m,
        (if y = k then (1 : ℝ) else 0) *
          (agentBlockDiag H *ᵥ (laplacianKron G.laplacian *ᵥ (δ ∘ Sum.inl)) +
            laplacianKron G.laplacian *ᵥ (δ ∘ Sum.inr) -
            α • (agentBlockDiag H *ᵥ (δ ∘ Sum.inr))) (x, y) =
        (∑ x : Fin n, ∑ y : Fin m, H x k y * (laplacianKron G.laplacian *ᵥ (δ ∘ Sum.inl)) (x, y)) +
          (∑ x : Fin n, (laplacianKron G.laplacian *ᵥ (δ ∘ Sum.inr)) (x, k)) -
          α * ∑ x : Fin n, ∑ y : Fin m, H x k y * δ (Sum.inr (x, y)) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, agentBlockDiag_mulVec]
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h1, h2, hsum_L]
    ring
  let u_re : (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℝ := fun q => (v q).re
  let u_im : (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℝ := fun q => (v q).im
  have hM_re : M *ᵥ u_re = μ.re • u_re - μ.im • u_im := by
    ext q
    have hq := congrArg Complex.re (congrFun heig q)
    simpa [M, Matrix.mulVec, dotProduct, u_re, u_im, Complex.mul_re, sub_eq_add_neg] using hq
  have hM_im : M *ᵥ u_im = μ.im • u_re + μ.re • u_im := by
    ext q
    have hq := congrArg Complex.im (congrFun heig q)
    simpa [M, Matrix.mulVec, dotProduct, u_re, u_im, Complex.mul_im, add_comm] using hq
  have hinv_of_orth : ∀ u : (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℝ,
      (∀ k : Fin m, dotProduct (w k) u = 0) → InvariantSubspace H (u ∘ Sum.inl) (u ∘ Sum.inr) := by
    intro u hu k
    have hk := hu k
    simp only [w, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at hk
    rw [← hk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
  have horth_re_im : ∀ k : Fin m, dotProduct (w k) u_re = 0 ∧ dotProduct (w k) u_im = 0 := by
    intro k
    let a := dotProduct (w k) u_re
    let b := dotProduct (w k) u_im
    have ha0 : μ.re * a - μ.im * b = 0 := by
      have h0 := hleft_orth k u_re
      rw [hM_re, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h0
      exact h0
    have hb0 : μ.im * a + μ.re * b = 0 := by
      have h0 := hleft_orth k u_im
      rw [hM_im, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h0
      exact h0
    have hnsq : 0 < μ.re ^ 2 + μ.im ^ 2 := by
      have hp := Complex.normSq_pos.mpr hμ_ne
      rwa [Complex.normSq_apply, ← sq, ← sq] at hp
    have ha_mul : (μ.re ^ 2 + μ.im ^ 2) * a = 0 := by linear_combination μ.re * ha0 + μ.im * hb0
    have hb_mul : (μ.re ^ 2 + μ.im ^ 2) * b = 0 := by linear_combination -μ.im * ha0 + μ.re * hb0
    exact ⟨(mul_eq_zero.mp ha_mul).resolve_left hnsq.ne',
      (mul_eq_zero.mp hb_mul).resolve_left hnsq.ne'⟩
  have hdec_re := hdecay hα_pos hα_le ⟨0, zero_lt_one⟩ (u_re ∘ Sum.inl) (u_re ∘ Sum.inr)
    (hinv_of_orth u_re fun k => (horth_re_im k).1)
  have hdec_im := hdecay hα_pos hα_le ⟨0, zero_lt_one⟩ (u_im ∘ Sum.inl) (u_im ∘ Sum.inr)
    (hinv_of_orth u_im fun k => (horth_re_im k).2)
  dsimp only at hdec_re hdec_im
  rw [Sum.elim_comp_inl_inr] at hdec_re hdec_im
  let V_re := commonLyapunov H ε (u_re ∘ Sum.inl) (u_re ∘ Sum.inr)
  let V_im := commonLyapunov H ε (u_im ∘ Sum.inl) (u_im ∘ Sum.inr)
  have hbilin_re : commonLyapunovBilin H ε (u_re ∘ Sum.inl) (u_re ∘ Sum.inr)
      ((M *ᵥ u_re) ∘ Sum.inl) ((M *ᵥ u_re) ∘ Sum.inr) =
      μ.re * V_re - μ.im * commonLyapunovBilin H ε (u_re ∘ Sum.inl) (u_re ∘ Sum.inr)
        (u_im ∘ Sum.inl) (u_im ∘ Sum.inr) := by
    have h1 : (M *ᵥ u_re) ∘ Sum.inl = μ.re • (u_re ∘ Sum.inl) + (-μ.im) • (u_im ∘ Sum.inl) := by
      ext p; simp [hM_re, sub_eq_add_neg]
    have h2 : (M *ᵥ u_re) ∘ Sum.inr = μ.re • (u_re ∘ Sum.inr) + (-μ.im) • (u_im ∘ Sum.inr) := by
      ext p; simp [hM_re, sub_eq_add_neg]
    rw [h1, h2, commonLyapunovBilin_add_right, commonLyapunovBilin_smul_right,
      commonLyapunovBilin_smul_right, commonLyapunovBilin_self]
    dsimp only [V_re]; ring
  have hbilin_im : commonLyapunovBilin H ε (u_im ∘ Sum.inl) (u_im ∘ Sum.inr)
      ((M *ᵥ u_im) ∘ Sum.inl) ((M *ᵥ u_im) ∘ Sum.inr) =
      μ.im * commonLyapunovBilin H ε (u_im ∘ Sum.inl) (u_im ∘ Sum.inr)
        (u_re ∘ Sum.inl) (u_re ∘ Sum.inr) + μ.re * V_im := by
    have h1 : (M *ᵥ u_im) ∘ Sum.inl = μ.im • (u_re ∘ Sum.inl) + μ.re • (u_im ∘ Sum.inl) := by
      ext p; simp [hM_im]
    have h2 : (M *ᵥ u_im) ∘ Sum.inr = μ.im • (u_re ∘ Sum.inr) + μ.re • (u_im ∘ Sum.inr) := by
      ext p; simp [hM_im]
    rw [h1, h2, commonLyapunovBilin_add_right, commonLyapunovBilin_smul_right,
      commonLyapunovBilin_smul_right, commonLyapunovBilin_self]
  rw [hbilin_re] at hdec_re
  rw [hbilin_im, commonLyapunovBilin_symm] at hdec_im
  have hsum_ineq : 2 * μ.re * (V_re + V_im) ≤ -c * α * (V_re + V_im) := by
    dsimp only [V_re, V_im]
    linarith only [hdec_re, hdec_im]
  have hV_pos : 0 < V_re + V_im := by
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hv_ne
    have hre_or_im : u_re q₀ ≠ 0 ∨ u_im q₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hq₀ (Complex.ext h.1 h.2)
    have hnorm_sum_pos : 0 < (dotProduct (u_re ∘ Sum.inl) (u_re ∘ Sum.inl) +
        dotProduct (u_re ∘ Sum.inr) (u_re ∘ Sum.inr)) +
        (dotProduct (u_im ∘ Sum.inl) (u_im ∘ Sum.inl) +
        dotProduct (u_im ∘ Sum.inr) (u_im ∘ Sum.inr)) := by
      have hre_l := dotProduct_self_nonneg (u_re ∘ Sum.inl)
      have hre_r := dotProduct_self_nonneg (u_re ∘ Sum.inr)
      have him_l := dotProduct_self_nonneg (u_im ∘ Sum.inl)
      have him_r := dotProduct_self_nonneg (u_im ∘ Sum.inr)
      rcases hre_or_im with hre | him
      · rcases q₀ with p | p
        · have hp : 0 < dotProduct (u_re ∘ Sum.inl) (u_re ∘ Sum.inl) := by
            rw [dotProduct]
            refine Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨p, Finset.mem_univ p, ?_⟩
            exact mul_self_pos.mpr hre
          linarith only [hp, hre_r, him_l, him_r]
        · have hp : 0 < dotProduct (u_re ∘ Sum.inr) (u_re ∘ Sum.inr) := by
            rw [dotProduct]
            refine Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨p, Finset.mem_univ p, ?_⟩
            exact mul_self_pos.mpr hre
          linarith only [hp, hre_l, him_l, him_r]
      · rcases q₀ with p | p
        · have hp : 0 < dotProduct (u_im ∘ Sum.inl) (u_im ∘ Sum.inl) := by
            rw [dotProduct]
            refine Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨p, Finset.mem_univ p, ?_⟩
            exact mul_self_pos.mpr him
          linarith only [hp, hre_l, hre_r, him_r]
        · have hp : 0 < dotProduct (u_im ∘ Sum.inr) (u_im ∘ Sum.inr) := by
            rw [dotProduct]
            refine Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨p, Finset.mem_univ p, ?_⟩
            exact mul_self_pos.mpr him
          linarith only [hp, hre_l, hre_r, him_l]
    have hlb1 := (hnorm_eq (u_re ∘ Sum.inl) (u_re ∘ Sum.inr)).1
    have hlb2 := (hnorm_eq (u_im ∘ Sum.inl) (u_im ∘ Sum.inr)).1
    have hmul : 0 < c_lo * ((dotProduct (u_re ∘ Sum.inl) (u_re ∘ Sum.inl) +
        dotProduct (u_re ∘ Sum.inr) (u_re ∘ Sum.inr)) +
        (dotProduct (u_im ∘ Sum.inl) (u_im ∘ Sum.inl) +
        dotProduct (u_im ∘ Sum.inr) (u_im ∘ Sum.inr))) :=
      mul_pos hclo_pos hnorm_sum_pos
    dsimp only [V_re, V_im]
    linarith
  have hneg : 2 * μ.re ≤ -c * α := le_of_mul_le_mul_right hsum_ineq hV_pos
  have hca : 0 < c * α := mul_pos hc_pos hα_pos
  linarith

end LyapunovBounds

end Papers.arxiv_2410_20345
