module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen Minch, Hung Anh Vu, Anne Marie
   Warren, "Fast & Fair: Efficient Second-Order Robust Optimization for Fairness in Machine
   Learning", arXiv:2401.02012, https://arxiv.org/abs/2401.02012. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.MoreSorensen
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Second-Order Trust-Region Subproblem and Spectral Bisection (`arXiv:2401.02012v1`)

Formalization of Section 3.1 (`03_01_trust_region_subproblem.tex`, Algorithm 1 `\label{alg:TRS}`,
eqs. `\label{eq:ourapp-TRS-quadratic approx}` through `(3.9)`) of Minch, Vu, and Warren,
*Fast & Fair: Efficient Second-Order Robust Optimization for Fairness in Machine Learning*
(`arXiv:2401.02012v1`):

1. **Quadratic TRS model, Lagrangian, and resolvent step**: `Optimization.trsQuadObj` (the
   negated second-order Taylor expansion minimized over `{δ | ‖WithLp.toLp 2 δ‖ ≤ r}`), its
   equivalence `Optimization.trsQuadObj_eq_trQuadModel` with `Optimization.trQuadModel (-H) (-g)`,
   the Lagrangian `Optimization.trsQuadLagrangian`, the resolvent step
   `Optimization.trsResolventStep`, and the secular residual `Optimization.trsSecular`.
2. **Spectral diagonalization and secular identities**: orthogonal eigendecomposition identities
   `Optimization.shifted_sub_smul_inv_mulVec`, `Optimization.trsResolventStep_eq_spectral`,
   `Optimization.norm_trsResolventStep_eq_sqrt_sum`, `Optimization.trsSecular_eq_sqrt_sum_sub`, and
   `Optimization.trsSecular_sq_bridge_secularFun`.
3. **Norm bound and upper bracket endpoint `λ_high`**: Frobenius upper bound
   `Optimization.norm_trsResolventStep_le_frobenius_mul`, maximum eigenvalue
   `Optimization.trsMaxEig`, upper endpoint `Optimization.trsLambdaHigh`, eigenvalue-gap lower
   bound `Optimization.sq_eig_sub_trsLambdaHigh_ge`, and endpoint nonpositivity
   `Optimization.trsSecular_trsLambdaHigh_nonpos`.
4. **Pole-free bisection bracket, convergence, and global TRS optimality**: continuity and strict
   antitonicity of `trsSecular` on `(trsMaxEig hn hH, ∞)`, existence of a valid lower bracket
   endpoint `Optimization.exists_trsLambdaLow_gt_trsMaxEig` above `trsMaxEig hn hH`, existence and
   uniqueness of the secular root `Optimization.existsUnique_trsSecular_eq_zero_Ioi`, recursive
   bisection iteration `Optimization.bisectStep` / `Optimization.bisectIter` with linear
   convergence `Optimization.tendsto_bisectIter_midpoint`, and global constrained optimality in both
   the boundary (`Optimization.trsResolventStep_isGlobalMax_trsQuad`) and negative-definite interior
   (`Optimization.trsResolventStep_zero_isGlobalMax_of_negDef`) regimes.
5. **Concrete `Fin 2` witnesses and Section 3.1.1 bracket counterexamples**: positive 2D SPD
   witness `Optimization.trs_fin2_bisection_witness` and exact counterexamples documenting the
   three subtleties in Section 3.1.1 (`Optimization.trs_bracket_zero_neg_counterexample`,
   `Optimization.trs_bracket_zero_pole_spurious_root_counterexample`, and
   `Optimization.trs_spectral_norm_lt_frobenius_counterexample`).

## Main declarations (in `Papers.arxiv_2401_02012.Optimization`)

- **Objective, Lagrangian & resolvent**: `trsQuadObj`, `trsQuadObj_def`, `trsQuadObj_zero`,
  `trsQuadObj_eq_trQuadModel`, `trsQuadLagrangian`, `trsQuadLagrangian_def`, `trsResolventStep`,
  `trsResolventStep_def`, `trsResolventStep_zero_grad`, `trsSecular`, `trsSecular_def`,
  `trsSecular_zero_grad`.
- **Spectral secular identities**: `shifted_sub_smul_inv_mulVec`, `trsResolventStep_eq_spectral`,
  `norm_trsResolventStep_eq_sqrt_sum`, `trsSecular_eq_sqrt_sum_sub`,
  `trsSecular_sq_bridge_secularFun`.
- **Norm bound & `λ_high`**: `norm_trsResolventStep_le_frobenius_mul`, `trsMaxEig`,
  `trsMaxEig_def`, `le_trsMaxEig`, `exists_eq_trsMaxEig`, `trsLambdaHigh`, `trsLambdaHigh_def`,
  `trsMaxEig_lt_trsLambdaHigh`, `sq_eig_sub_trsLambdaHigh_ge`, `trsSecular_trsLambdaHigh_nonpos`,
  `trsSecular_lt_zero_of_gt_trsLambdaHigh`.
- **Pole-free bracket, bisection & optimality**: `continuousOn_trsSecular_Ioi`,
  `antitoneOn_trsSecular_Ioi`, `strictAntiOn_trsSecular_Ioi`, `exists_trsLambdaLow_gt_trsMaxEig`,
  `existsUnique_trsSecular_eq_zero_Ioi`, `bisectStep`, `bisectIter`, `bisectIter_mem_Icc`,
  `bisectIter_bracket`, `bisectIter_width`, `tendsto_bisectIter_midpoint`,
  `trsResolventStep_isGlobalMax_trsQuad`, `trsResolventStep_zero_isGlobalMax_of_negDef`.
- **Concrete `Fin 2` witnesses & counterexamples**: `trs_fin2_bisection_witness`,
  `trs_bracket_zero_neg_counterexample`, `trs_bracket_zero_pole_spurious_root_counterexample`,
  `trs_spectral_norm_lt_frobenius_counterexample`.

## Source correspondence

Anchored to `03_01_trust_region_subproblem.tex` (Section 3.1,
Algorithm 1, eqs. `\label{eq:ourapp-TRS-quadratic approx}` through `(3.9)`) of `arXiv:2401.02012v1`.
Three statement discrepancies in Section 3.1.1 (`03_01_trust_region_subproblem.tex`,
lines 66–73 and Algorithm 1 line 9 of `arXiv:2401.02012v1`) are documented via compiling
counterexamples and sharp repairs; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Matrix Set Optimization
open scoped Topology

namespace Papers.arxiv_2401_02012
namespace Optimization

/-! ### Private Euclidean and Spectral Matrix Helpers -/

section PrivateHelpers

private lemma norm_toLp_two_sq {n : ℕ} (z : Fin n → ℝ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = dotProduct z z := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, pow_two]

private lemma dotProduct_mulVec_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    dotProduct u (A.mulVec v) = dotProduct (Aᵀ.mulVec u) v := by
  rw [mulVec_transpose, dotProduct_mulVec]

private lemma dotProduct_mulVec_orthogonal {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (v : Fin n → ℝ) :
    dotProduct (U.mulVec v) (U.mulVec v) = dotProduct v v := by
  rw [dotProduct_mulVec_left, mulVec_mulVec, hU, one_mulVec]

private lemma norm_toLp_mulVec_orthogonal {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (U.mulVec v)‖ = ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 (U.mulVec v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [norm_toLp_two_sq, norm_toLp_two_sq, dotProduct_mulVec_orthogonal hU]
  nlinarith [norm_nonneg (WithLp.toLp 2 (U.mulVec v)), norm_nonneg (WithLp.toLp 2 v)]

private lemma spectral_real_of_isHermitian {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) :
    let Q : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ H = Q * Matrix.diagonal hH.eigenvalues * Qᵀ := by
  intro Q
  have hstar : star Q = Qᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Q, hstar] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  refine ⟨hQtQ, mul_eq_one_comm.mp hQtQ, ?_⟩
  simpa [Q, hstar, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hH.spectral_theorem

private lemma dotProduct_conj_diagonal_mulVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (d u : Fin n → ℝ) :
    dotProduct u ((Q * Matrix.diagonal d * Qᵀ).mulVec u) =
      ∑ i, d i * (Qᵀ.mulVec u i * Qᵀ.mulVec u i) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec_left]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma diag_two_isHermitian (a b : ℝ) : (Matrix.diagonal ![a, b]).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diag_two_sub_smul_inv {a b lam : ℝ} (ha : a ≠ lam) (hb : b ≠ lam) :
    (Matrix.diagonal ![a, b] - lam • 1)⁻¹ =
      Matrix.diagonal ![1 / (a - lam), 1 / (b - lam)] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, sub_ne_zero.mpr]

end PrivateHelpers

/-! ### Quadratic TRS Model, Lagrangian, Resolvent Step, and Secular Residual -/

section CoreDefinitions

variable {n : ℕ}

/-- Negated second-order Taylor approximation `-L₀ - g ⬝ᵥ δ - (1 / 2) * (δ ⬝ᵥ H *ᵥ δ)`
minimized over `{δ | ‖δ‖₂ ≤ r}` in `eq:ourapp-TRS-quadratic approx`. -/
noncomputable def trsQuadObj (L₀ : ℝ) (g : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (δ : Fin n → ℝ) : ℝ :=
  -L₀ - dotProduct g δ - (1 / 2 : ℝ) * dotProduct δ (H.mulVec δ)

lemma trsQuadObj_def (L₀ : ℝ) (g : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (δ : Fin n → ℝ) :
    trsQuadObj L₀ g H δ = -L₀ - dotProduct g δ - (1 / 2 : ℝ) * dotProduct δ (H.mulVec δ) := rfl

@[simp, grind =]
lemma trsQuadObj_zero (L₀ : ℝ) (g : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    trsQuadObj L₀ g H 0 = -L₀ := by
  simp [trsQuadObj]

/-- Exact bridge between `trsQuadObj L₀ g H` and `Optimization.trQuadModel (-H) (-g)`. -/
theorem trsQuadObj_eq_trQuadModel (L₀ : ℝ) (g : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (δ : Fin n → ℝ) :
    trsQuadObj L₀ g H δ = trQuadModel (-H) (-g) δ - L₀ := by
  rw [trsQuadObj, trQuadModel_def]
  simp only [neg_dotProduct, neg_mulVec, dotProduct_neg]
  ring

/-- Trust-region Lagrangian `trsQuadObj L₀ g H δ + (lam / 2) * (‖δ‖₂² - r²)`
from `eq:ourapp-TRS-lagrangian`. -/
noncomputable def trsQuadLagrangian (L₀ : ℝ) (g : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (r : ℝ) (δ : Fin n → ℝ) (lam : ℝ) : ℝ :=
  trsQuadObj L₀ g H δ + (lam / 2) * (‖WithLp.toLp 2 δ‖ ^ 2 - r ^ 2)

lemma trsQuadLagrangian_def (L₀ : ℝ) (g : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (r : ℝ) (δ : Fin n → ℝ) (lam : ℝ) :
    trsQuadLagrangian L₀ g H r δ lam =
      trsQuadObj L₀ g H δ + (lam / 2) * (‖WithLp.toLp 2 δ‖ ^ 2 - r ^ 2) := rfl

/-- Resolvent trial step `δ(lam) = -(H - lam • 1)⁻¹ *ᵥ g` from
`eq:ourapp-stationarity-delta_x`. -/
noncomputable def trsResolventStep (H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (lam : ℝ) : Fin n → ℝ :=
  -((H - lam • 1)⁻¹.mulVec g)

lemma trsResolventStep_def (H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (lam : ℝ) :
    trsResolventStep H g lam = -((H - lam • 1)⁻¹.mulVec g) := rfl

@[simp, grind =]
lemma trsResolventStep_zero_grad (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    trsResolventStep H 0 lam = 0 := by
  simp [trsResolventStep]

/-- Univariate secular residual `lam ↦ ‖trsResolventStep H g lam‖₂ - r` whose root determines the
boundary Lagrange multiplier in Algorithm 1. -/
noncomputable def trsSecular (H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (r lam : ℝ) : ℝ :=
  ‖WithLp.toLp 2 (trsResolventStep H g lam)‖ - r

lemma trsSecular_def (H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (r lam : ℝ) :
    trsSecular H g r lam = ‖WithLp.toLp 2 (trsResolventStep H g lam)‖ - r := rfl

@[simp, grind =]
lemma trsSecular_zero_grad (H : Matrix (Fin n) (Fin n) ℝ) (r lam : ℝ) :
    trsSecular H 0 r lam = -r := by
  simp [trsSecular]

end CoreDefinitions

/-! ### Spectral Orthogonal Diagonalization and Secular Identities (`(3.5a)`–`(3.5e)`) -/

section SpectralIdentities

variable {n : ℕ}

/-- Spectral inversion of `H - lam • 1` away from eigenvalues and first-order KKT stationarity
`(H - lam • 1) *ᵥ trsResolventStep H g lam = -g` (`eq:ourapp-quadApprox-stationarity`). -/
theorem shifted_sub_smul_inv_mulVec {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (g : Fin n → ℝ) {lam : ℝ} (hlam : ∀ i, hH.eigenvalues i ≠ lam) :
    let Q : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    let d : Fin n → ℝ := hH.eigenvalues
    (H - lam • 1)⁻¹ = Q * Matrix.diagonal (fun i ↦ (d i - lam)⁻¹) * Qᵀ ∧
      (H - lam • 1).mulVec (trsResolventStep H g lam) = -g := by
  intro Q d
  obtain ⟨hQtQ, hQQt, hspec⟩ := spectral_real_of_isHermitian hH
  have hQtQ' : Qᵀ * Q = 1 := hQtQ
  have hQQt' : Q * Qᵀ = 1 := hQQt
  have hspec' : H = Q * Matrix.diagonal d * Qᵀ := hspec
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ (d i - lam)⁻¹)
  let M : Matrix (Fin n) (Fin n) ℝ := Q * Dinv * Qᵀ
  have hsub_eq : H - lam • 1 = Q * Matrix.diagonal (fun i ↦ d i - lam) * Qᵀ := by
    have h1 : (lam • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        (Q * Matrix.diagonal (fun _ ↦ lam)) * Qᵀ := by
      have hdiag : Matrix.diagonal (fun _ : Fin n ↦ lam) =
          lam • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQt']
    rw [hspec', h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hleft : M * (H - lam • 1) = 1 := by
    rw [hsub_eq]
    calc
      (Q * Dinv * Qᵀ) * (Q * Matrix.diagonal (fun i ↦ d i - lam) * Qᵀ)
          = Q * (Dinv * (Qᵀ * Q) * Matrix.diagonal (fun i ↦ d i - lam)) * Qᵀ := by
              simp only [Matrix.mul_assoc]
      _ = Q * (Dinv * Matrix.diagonal (fun i ↦ d i - lam)) * Qᵀ := by
              rw [hQtQ', Matrix.mul_one]
      _ = Q * 1 * Qᵀ := by
              have hdiag : Dinv * Matrix.diagonal (fun i ↦ d i - lam) = 1 := by
                dsimp only [Dinv]
                rw [Matrix.diagonal_mul_diagonal]
                ext i j
                by_cases hij : i = j
                · subst hij
                  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
                  exact inv_mul_cancel₀ (sub_ne_zero.mpr (hlam i))
                · simp [hij]
              rw [hdiag]
      _ = 1 := by rw [Matrix.mul_one, hQQt']
  have hinv : (H - lam • 1)⁻¹ = M := Matrix.inv_eq_left_inv hleft
  have hright : (H - lam • 1) * M = 1 := mul_eq_one_comm.mp hleft
  refine ⟨hinv, ?_⟩
  rw [trsResolventStep, mulVec_neg, neg_inj, hinv, mulVec_mulVec, hright, one_mulVec]

/-- Spectral expression for `trsResolventStep H g lam` in the orthogonal eigenbasis `Q`,
identifying it directly with `Optimization.spectralTrStep Q (fun i ↦ -d i) (Qᵀ *ᵥ (-g)) lam`. -/
theorem trsResolventStep_eq_spectral {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (g : Fin n → ℝ) {lam : ℝ} (hlam : ∀ i, hH.eigenvalues i ≠ lam) :
    let Q : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    let d : Fin n → ℝ := hH.eigenvalues
    trsResolventStep H g lam = spectralTrStep Q (fun i ↦ -d i) (Qᵀ.mulVec (-g)) lam := by
  intro Q d
  obtain ⟨hinv, -⟩ := shifted_sub_smul_inv_mulVec hH g hlam
  rw [trsResolventStep, hinv, spectralTrStep_def]
  have hvec : (Q * Matrix.diagonal (fun i ↦ (d i - lam)⁻¹) * Qᵀ).mulVec g =
      Q.mulVec (fun i ↦ (Qᵀ.mulVec (-g)) i / (-d i + lam)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 1
    ext i
    rw [mulVec_diagonal, mulVec_neg, Pi.neg_apply, div_eq_mul_inv,
      show -d i + lam = -(d i - lam) by ring, inv_neg]
    ring
  rw [hvec]

/-- Exact spectral Euclidean norm formula
`‖trsResolventStep H g lam‖₂ = √(∑ i, gHat_i² / (d_i - lam)²)` (`(3.5d)`–`(3.5e)`). -/
theorem norm_trsResolventStep_eq_sqrt_sum {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (g : Fin n → ℝ) {lam : ℝ} (hlam : ∀ i, hH.eigenvalues i ≠ lam) :
    let Q : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    let d : Fin n → ℝ := hH.eigenvalues
    let gHat : Fin n → ℝ := Qᵀ.mulVec g
    ‖WithLp.toLp 2 (trsResolventStep H g lam)‖ =
      Real.sqrt (∑ i, (gHat i) ^ 2 / (d i - lam) ^ 2) := by
  intro Q d gHat
  obtain ⟨hQtQ, -, -⟩ := spectral_real_of_isHermitian hH
  rw [trsResolventStep_eq_spectral hH g hlam]
  have hsq : ‖WithLp.toLp 2 (spectralTrStep Q (fun i ↦ -d i) (Qᵀ.mulVec (-g)) lam)‖ ^ 2 =
      ∑ i, (gHat i) ^ 2 / (d i - lam) ^ 2 := by
    rw [norm_spectralTrStep_sq hQtQ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hneg : Qᵀ.mulVec (-g) i = -gHat i := by simp [gHat, mulVec_neg]
    rw [hneg]; ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Spectral formula for the secular residual `trsSecular H g r lam` (`(3.5e)`). -/
theorem trsSecular_eq_sqrt_sum_sub {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (g : Fin n → ℝ) (r : ℝ) {lam : ℝ} (hlam : ∀ i, hH.eigenvalues i ≠ lam) :
    let Q : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    let d : Fin n → ℝ := hH.eigenvalues
    let gHat : Fin n → ℝ := Qᵀ.mulVec g
    trsSecular H g r lam = Real.sqrt (∑ i, (gHat i) ^ 2 / (d i - lam) ^ 2) - r := by
  rw [trsSecular_def, norm_trsResolventStep_eq_sqrt_sum hH g hlam]

/-- Exact squared bridge connecting `trsSecular H g r lam` to `Optimization.secularFun`. -/
theorem trsSecular_sq_bridge_secularFun {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (g : Fin n → ℝ) (r : ℝ) {lam : ℝ} (hlam : ∀ i, hH.eigenvalues i ≠ lam) :
    let Q : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    let d : Fin n → ℝ := hH.eigenvalues
    let gHat : Fin n → ℝ := Qᵀ.mulVec g
    (trsSecular H g r lam + r) ^ 2 - r ^ 2 = secularFun (fun i ↦ -d i) gHat r lam := by
  intro Q d gHat
  rw [trsSecular_eq_sqrt_sum_sub hH g r hlam, sub_add_cancel,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)),
    secularFun_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end SpectralIdentities

/-! ### Norm Bound and Upper Bracket Endpoint `λ_high` (`(3.6)`–`(3.9)`) -/

section UpperBracket

/-- Frobenius norm bound `‖trsResolventStep H g lam‖₂ ≤ √(∑ i, 1 / (d_i - lam)²) * ‖g‖₂`
combining `(3.6)` and `(3.7)`. -/
theorem norm_trsResolventStep_le_frobenius_mul {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (g : Fin n → ℝ) {lam : ℝ} (hlam : ∀ i, hH.eigenvalues i ≠ lam) :
    ‖WithLp.toLp 2 (trsResolventStep H g lam)‖ ≤
      Real.sqrt (∑ i, 1 / (hH.eigenvalues i - lam) ^ 2) * ‖WithLp.toLp 2 g‖ := by
  obtain ⟨-, hQQt, -⟩ := spectral_real_of_isHermitian hH
  let Q : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let d : Fin n → ℝ := hH.eigenvalues
  let gHat : Fin n → ℝ := Qᵀ.mulVec g
  have hQt_orth : (Qᵀ)ᵀ * Qᵀ = 1 := by simpa [Matrix.transpose_transpose] using hQQt
  have hg_norm : ∑ i, (gHat i) ^ 2 = ‖WithLp.toLp 2 g‖ ^ 2 := by
    have hdot : ∑ i, (gHat i) ^ 2 = dotProduct gHat gHat := by simp [dotProduct, pow_two]
    rw [hdot, dotProduct_mulVec_orthogonal hQt_orth g, ← norm_toLp_two_sq]
  have hsum_le : ∑ i, (gHat i) ^ 2 / (d i - lam) ^ 2 ≤
      (∑ j, 1 / (d j - lam) ^ 2) * ‖WithLp.toLp 2 g‖ ^ 2 := by
    rw [← hg_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsingle : 1 / (d i - lam) ^ 2 ≤ ∑ j, 1 / (d j - lam) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin n ↦ 1 / (d j - lam) ^ 2)
        (fun j _ ↦ one_div_nonneg.mpr (sq_nonneg _)) (Finset.mem_univ i)
    simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hsingle (sq_nonneg (gHat i))
  rw [norm_trsResolventStep_eq_sqrt_sum hH g hlam]
  calc
    Real.sqrt (∑ i, (gHat i) ^ 2 / (d i - lam) ^ 2)
        ≤ Real.sqrt ((∑ j, 1 / (d j - lam) ^ 2) * ‖WithLp.toLp 2 g‖ ^ 2) :=
          Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt (∑ j, 1 / (d j - lam) ^ 2) * Real.sqrt (‖WithLp.toLp 2 g‖ ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun j _ ↦ one_div_nonneg.mpr (sq_nonneg _)) _
    _ = Real.sqrt (∑ j, 1 / (d j - lam) ^ 2) * ‖WithLp.toLp 2 g‖ := by
          rw [Real.sqrt_sq (norm_nonneg _)]

/-- Largest real eigenvalue `d_max` of a nonempty symmetric `n × n` matrix `H`. -/
noncomputable def trsMaxEig {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hH.eigenvalues

lemma trsMaxEig_def {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) :
    trsMaxEig hn hH = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hH.eigenvalues := rfl

lemma le_trsMaxEig {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (i : Fin n) : hH.eigenvalues i ≤ trsMaxEig hn hH :=
  Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)

lemma exists_eq_trsMaxEig {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) : ∃ i, hH.eigenvalues i = trsMaxEig hn hH := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hH.eigenvalues
  exact ⟨i, hi.symm⟩

/-- Upper bisection bracket endpoint `λ_high = |d_max| + (√n * ‖g‖₂) / r` from `(3.8)`. -/
noncomputable def trsLambdaHigh {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (g : Fin n → ℝ) (r : ℝ) : ℝ :=
  |trsMaxEig hn hH| + (Real.sqrt n * ‖WithLp.toLp 2 g‖) / r

lemma trsLambdaHigh_def {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (g : Fin n → ℝ) (r : ℝ) :
    trsLambdaHigh hn hH g r = |trsMaxEig hn hH| + (Real.sqrt n * ‖WithLp.toLp 2 g‖) / r := rfl

private lemma norm_toLp_pos_of_ne_zero {n : ℕ} {g : Fin n → ℝ} (hg : g ≠ 0) :
    0 < ‖WithLp.toLp 2 g‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ hg ?_
  ext i; exact show (WithLp.toLp 2 g) i = 0 by rw [h0]; rfl

/-- For `g ≠ 0` and `0 < r`, `trsLambdaHigh hn hH g r` lies strictly above `trsMaxEig hn hH`. -/
theorem trsMaxEig_lt_trsLambdaHigh {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) {g : Fin n → ℝ} (hg : g ≠ 0) {r : ℝ} (hr : 0 < r) :
    trsMaxEig hn hH < trsLambdaHigh hn hH g r := by
  have hgn : 0 < ‖WithLp.toLp 2 g‖ := norm_toLp_pos_of_ne_zero hg
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  exact lt_of_le_of_lt (le_abs_self (trsMaxEig hn hH))
    (lt_add_of_pos_right _ (div_pos (mul_pos hsn hgn) hr))

/-- Eigenvalue-gap lower bound `(d_i - λ_high)² ≥ n * ‖g‖₂² / r²` from display `(3.9)`. -/
theorem sq_eig_sub_trsLambdaHigh_ge {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (g : Fin n → ℝ) {r : ℝ} (hr : 0 < r) (i : Fin n) :
    (n : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2 / r ^ 2 ≤
      (hH.eigenvalues i - trsLambdaHigh hn hH g r) ^ 2 := by
  let a : ℝ := (Real.sqrt n * ‖WithLp.toLp 2 g‖) / r
  have ha_nonneg : 0 ≤ a :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (le_of_lt hr)
  have hle_abs : hH.eigenvalues i ≤ |trsMaxEig hn hH| :=
    le_trans (le_trsMaxEig hn hH i) (le_abs_self _)
  have hgap : a ≤ trsLambdaHigh hn hH g r - hH.eigenvalues i := by
    rw [trsLambdaHigh_def]; linarith
  have hsq : a ^ 2 ≤ (trsLambdaHigh hn hH g r - hH.eigenvalues i) ^ 2 :=
    (sq_le_sq₀ ha_nonneg (le_trans ha_nonneg hgap)).mpr hgap
  have ha_sq : a ^ 2 = (n : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2 / r ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hsym : (trsLambdaHigh hn hH g r - hH.eigenvalues i) ^ 2 =
      (hH.eigenvalues i - trsLambdaHigh hn hH g r) ^ 2 := by ring
  linarith

/-- Nonpositivity of the secular residual at `λ_high`
(`trsSecular H g r λ_high ≤ 0`, display `(3.9)`). -/
theorem trsSecular_trsLambdaHigh_nonpos {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) {g : Fin n → ℝ} (hg : g ≠ 0) {r : ℝ} (hr : 0 < r) :
    trsSecular H g r (trsLambdaHigh hn hH g r) ≤ 0 := by
  let lamH : ℝ := trsLambdaHigh hn hH g r
  have hmax_lt : trsMaxEig hn hH < lamH := trsMaxEig_lt_trsLambdaHigh hn hH hg hr
  have hlam : ∀ i, hH.eigenvalues i ≠ lamH := fun i ↦
    ne_of_lt (lt_of_le_of_lt (le_trsMaxEig hn hH i) hmax_lt)
  have hbound := norm_trsResolventStep_le_frobenius_mul hH g hlam
  have hgn : 0 < ‖WithLp.toLp 2 g‖ := norm_toLp_pos_of_ne_zero hg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < (n : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2 / r ^ 2 := by positivity
  have hsum_le : ∑ i : Fin n, 1 / (hH.eigenvalues i - lamH) ^ 2 ≤
      r ^ 2 / ‖WithLp.toLp 2 g‖ ^ 2 := by
    calc
      ∑ i : Fin n, 1 / (hH.eigenvalues i - lamH) ^ 2
          ≤ ∑ _i : Fin n, r ^ 2 / ((n : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              simpa [one_div, inv_div] using
                one_div_le_one_div_of_le hc_pos (sq_eig_sub_trsLambdaHigh_ge hn hH g hr i)
      _ = (n : ℝ) * (r ^ 2 / ((n : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2)) := by simp
      _ = r ^ 2 / ‖WithLp.toLp 2 g‖ ^ 2 := by field_simp [ne_of_gt hn_pos, ne_of_gt hgn]
  have hsqrt_le : Real.sqrt (∑ i : Fin n, 1 / (hH.eigenvalues i - lamH) ^ 2) ≤
      r / ‖WithLp.toLp 2 g‖ := by
    calc
      Real.sqrt (∑ i : Fin n, 1 / (hH.eigenvalues i - lamH) ^ 2)
          ≤ Real.sqrt (r ^ 2 / ‖WithLp.toLp 2 g‖ ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = r / ‖WithLp.toLp 2 g‖ := by
            rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq (le_of_lt hr),
              Real.sqrt_sq (le_of_lt hgn)]
  have hnorm_le : ‖WithLp.toLp 2 (trsResolventStep H g lamH)‖ ≤ r := by
    calc
      ‖WithLp.toLp 2 (trsResolventStep H g lamH)‖
          ≤ Real.sqrt (∑ i, 1 / (hH.eigenvalues i - lamH) ^ 2) * ‖WithLp.toLp 2 g‖ := hbound
      _ ≤ (r / ‖WithLp.toLp 2 g‖) * ‖WithLp.toLp 2 g‖ :=
            mul_le_mul_of_nonneg_right hsqrt_le (le_of_lt hgn)
      _ = r := div_mul_cancel₀ r (ne_of_gt hgn)
  rw [trsSecular_def]
  linarith

end UpperBracket

/-! ### Pole-Free Bracket, Bisection Convergence, and Global TRS Optimality -/

section BisectionAndOptimality

/-- Continuity of `trsSecular H g r` on the pole-free ray `(trsMaxEig hn hH, ∞)`. -/
theorem continuousOn_trsSecular_Ioi {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (g : Fin n → ℝ) (r : ℝ) :
    ContinuousOn (trsSecular H g r) (Ioi (trsMaxEig hn hH)) := by
  let Q : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let d : Fin n → ℝ := hH.eigenvalues
  let gHat : Fin n → ℝ := Qᵀ.mulVec g
  have hcont : ContinuousOn (fun lam ↦ Real.sqrt (∑ i, (gHat i) ^ 2 / (d i - lam) ^ 2) - r)
      (Ioi (trsMaxEig hn hH)) := by
    refine (ContinuousOn.sqrt (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_)).sub
      continuousOn_const
    refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) ?_
    intro lam hlam
    exact pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_lt (lt_of_le_of_lt (le_trsMaxEig hn hH i) hlam)))
  exact hcont.congr fun lam hlam ↦ trsSecular_eq_sqrt_sum_sub hH g r fun i ↦
    ne_of_lt (lt_of_le_of_lt (le_trsMaxEig hn hH i) hlam)

/-- Monotonicity (antitonicity) of `trsSecular H g r` on `(trsMaxEig hn hH, ∞)`. -/
theorem antitoneOn_trsSecular_Ioi {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (g : Fin n → ℝ) (r : ℝ) :
    AntitoneOn (trsSecular H g r) (Ioi (trsMaxEig hn hH)) := by
  intro x hx y hy hxy
  have hx' : ∀ i, hH.eigenvalues i ≠ x := fun i ↦
    ne_of_lt (lt_of_le_of_lt (le_trsMaxEig hn hH i) hx)
  have hy' : ∀ i, hH.eigenvalues i ≠ y := fun i ↦
    ne_of_lt (lt_of_le_of_lt (le_trsMaxEig hn hH i) hy)
  rw [trsSecular_eq_sqrt_sum_sub hH g r hx', trsSecular_eq_sqrt_sum_sub hH g r hy']
  refine sub_le_sub_right (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)) r
  have hlt : hH.eigenvalues i < x := lt_of_le_of_lt (le_trsMaxEig hn hH i) hx
  exact div_le_div_of_nonneg_left (sq_nonneg _)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr (hx' i))) (by nlinarith)

/-- Strict antitonicity of `trsSecular H g r` on `(trsMaxEig hn hH, ∞)` whenever `g ≠ 0`. -/
theorem strictAntiOn_trsSecular_Ioi {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) {g : Fin n → ℝ} (hg : g ≠ 0) (r : ℝ) :
    StrictAntiOn (trsSecular H g r) (Ioi (trsMaxEig hn hH)) := by
  intro x hx y hy hxy
  obtain ⟨-, hQQt, -⟩ := spectral_real_of_isHermitian hH
  let Q : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let gHat : Fin n → ℝ := Qᵀ.mulVec g
  have hgHat : gHat ≠ 0 := by
    intro hzero; apply hg
    calc
      g = (Q * Qᵀ).mulVec g := by rw [hQQt, one_mulVec]
      _ = Q.mulVec gHat := (mulVec_mulVec g Q Qᵀ).symm
      _ = 0 := by rw [hzero, mulVec_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i, gHat i ≠ 0 := by
    by_contra hnot; push Not at hnot; exact hgHat (funext hnot)
  have hx' : ∀ i, hH.eigenvalues i ≠ x := fun i ↦
    ne_of_lt (lt_of_le_of_lt (le_trsMaxEig hn hH i) hx)
  have hy' : ∀ i, hH.eigenvalues i ≠ y := fun i ↦
    ne_of_lt (lt_of_le_of_lt (le_trsMaxEig hn hH i) hy)
  rw [trsSecular_eq_sqrt_sum_sub hH g r hx', trsSecular_eq_sqrt_sum_sub hH g r hy']
  refine sub_lt_sub_right (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ ↦
    div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.sum_lt_sum ?_ ?_)) r
  · intro i _
    have hlt : hH.eigenvalues i < x := lt_of_le_of_lt (le_trsMaxEig hn hH i) hx
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (hx' i))) (by nlinarith)
  · refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hlt : hH.eigenvalues i₀ < x := lt_of_le_of_lt (le_trsMaxEig hn hH i₀) hx
    exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hi₀)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (hx' i₀))) (by nlinarith)

/-- Strictly negative secular residual for any `lam > trsLambdaHigh hn hH g r`. -/
theorem trsSecular_lt_zero_of_gt_trsLambdaHigh {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) {g : Fin n → ℝ} (hg : g ≠ 0) {r : ℝ} (hr : 0 < r)
    {lam : ℝ} (hlam : trsLambdaHigh hn hH g r < lam) :
    trsSecular H g r lam < 0 := by
  have hmax_lt : trsMaxEig hn hH < trsLambdaHigh hn hH g r :=
    trsMaxEig_lt_trsLambdaHigh hn hH hg hr
  have hlt := strictAntiOn_trsSecular_Ioi hn hH hg r hmax_lt (lt_trans hmax_lt hlam) hlam
  have hnonpos := trsSecular_trsLambdaHigh_nonpos hn hH hg hr
  linarith

/-- Whenever the rotated gradient has nonzero projection onto a maximum-eigenvalue eigenvector,
there exists an explicit pole-free lower bracket endpoint `lamLow ∈ (trsMaxEig hn hH, λ_high)`
with `0 < trsSecular H g r lamLow`. -/
theorem exists_trsLambdaLow_gt_trsMaxEig {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (g : Fin n → ℝ) {r : ℝ} (hr : 0 < r) {iMax : Fin n}
    (hiMax : hH.eigenvalues iMax = trsMaxEig hn hH)
    (hgMax : (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVec g iMax ≠ 0) :
    ∃ lamLow, trsMaxEig hn hH < lamLow ∧ lamLow < trsLambdaHigh hn hH g r ∧
      0 < trsSecular H g r lamLow := by
  have hg : g ≠ 0 := fun hzero ↦ hgMax (by simp [hzero])
  let dMax : ℝ := trsMaxEig hn hH
  let lamH : ℝ := trsLambdaHigh hn hH g r
  let aMax : ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVec g iMax
  have hd_lt : dMax < lamH := trsMaxEig_lt_trsLambdaHigh hn hH hg hr
  let δ₀ : ℝ := min (|aMax| / (2 * r)) ((lamH - dMax) / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (div_pos (abs_pos.mpr hgMax) (by positivity)) (by linarith)
  have hδ₀_le1 : δ₀ ≤ |aMax| / (2 * r) := min_le_left _ _
  have hδ₀_le2 : δ₀ ≤ (lamH - dMax) / 2 := min_le_right _ _
  refine ⟨dMax + δ₀, by linarith, by linarith, ?_⟩
  have hlam : ∀ i, hH.eigenvalues i ≠ dMax + δ₀ := fun i ↦
    ne_of_lt (lt_of_le_of_lt (le_trsMaxEig hn hH i) (by linarith))
  rw [trsSecular_eq_sqrt_sum_sub hH g r hlam]
  have hprod : 2 * r * δ₀ ≤ |aMax| := by
    have hmul := mul_le_mul_of_nonneg_left hδ₀_le1 (by positivity : 0 ≤ 2 * r)
    rwa [mul_div_cancel₀ _ (by positivity)] at hmul
  have hterm : 4 * r ^ 2 ≤ aMax ^ 2 / (hH.eigenvalues iMax - (dMax + δ₀)) ^ 2 := by
    rw [hiMax, show dMax - (dMax + δ₀) = -δ₀ by ring, neg_sq]
    have hsq : 4 * r ^ 2 * δ₀ ^ 2 ≤ aMax ^ 2 := by
      have h1 : (2 * r * δ₀) ^ 2 ≤ |aMax| ^ 2 :=
        (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hprod
      rw [sq_abs] at h1; linarith
    exact (le_div_iff₀ (sq_pos_of_ne_zero (ne_of_gt hδ₀_pos))).mpr hsq
  have hsum : 4 * r ^ 2 ≤
      ∑ i, ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVec g i) ^ 2 /
        (hH.eigenvalues i - (dMax + δ₀)) ^ 2 :=
    le_trans hterm (Finset.single_le_sum
      (f := fun i : Fin n ↦
        ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVec g i) ^ 2 /
          (hH.eigenvalues i - (dMax + δ₀)) ^ 2)
      (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ iMax))
  have hsqrt : 2 * r ≤
      Real.sqrt (∑ i, ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVec g i) ^ 2 /
        (hH.eigenvalues i - (dMax + δ₀)) ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * r), show (2 * r) ^ 2 = 4 * r ^ 2 by ring]
    exact Real.sqrt_le_sqrt hsum
  linarith

/-- Existence and uniqueness of the secular root on `[lamLow, trsLambdaHigh hn hH g r]` for any
valid lower bracket endpoint `lamLow ∈ (trsMaxEig hn hH, λ_high)` with
`0 < trsSecular H g r lamLow`. -/
theorem existsUnique_trsSecular_eq_zero_Ioi {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (g : Fin n → ℝ) {r : ℝ} (hr : 0 < r) {lamLow : ℝ}
    (hmem : lamLow ∈ Ioo (trsMaxEig hn hH) (trsLambdaHigh hn hH g r))
    (hpos : 0 < trsSecular H g r lamLow) :
    ∃! lamStar, lamStar ∈ Icc lamLow (trsLambdaHigh hn hH g r) ∧ trsSecular H g r lamStar = 0 := by
  have hg : g ≠ 0 := fun hzero ↦ by rw [hzero, trsSecular_zero_grad] at hpos; linarith
  have hhigh_nonpos := trsSecular_trsLambdaHigh_nonpos hn hH hg hr
  have hsub : Icc lamLow (trsLambdaHigh hn hH g r) ⊆ Ioi (trsMaxEig hn hH) := fun x hx ↦
    lt_of_lt_of_le hmem.1 hx.1
  obtain ⟨lamStar, hlamStar_mem, hlamStar_eq⟩ := intermediate_value_Icc' (le_of_lt hmem.2)
    ((continuousOn_trsSecular_Ioi hn hH g r).mono hsub) ⟨hhigh_nonpos, le_of_lt hpos⟩
  refine ⟨lamStar, ⟨hlamStar_mem, hlamStar_eq⟩, ?_⟩
  intro lam' ⟨hlam'_mem, hlam'_eq⟩
  have hanti := (strictAntiOn_trsSecular_Ioi hn hH hg r).mono hsub
  rcases lt_trichotomy lam' lamStar with hlt | heq | hgt
  · have := hanti hlam'_mem hlamStar_mem hlt; linarith
  · exact heq
  · have := hanti hlamStar_mem hlam'_mem hgt; linarith

/-- One step of scalar bisection on an interval `[p.1, p.2]`. -/
noncomputable def bisectStep (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let m := (p.1 + p.2) / 2
  if 0 ≤ f m then (m, p.2) else (p.1, m)

lemma bisectStep_def (f : ℝ → ℝ) (p : ℝ × ℝ) :
    bisectStep f p =
      let m := (p.1 + p.2) / 2
      if 0 ≤ f m then (m, p.2) else (p.1, m) := rfl

/-- `k`-th bisection bracket `bisectIter f a b k` starting from `[a, b]`. -/
noncomputable def bisectIter (f : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | k + 1 => bisectStep f (bisectIter f a b k)

@[simp]
lemma bisectIter_zero (f : ℝ → ℝ) (a b : ℝ) : bisectIter f a b 0 = (a, b) := rfl

@[simp]
lemma bisectIter_succ (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    bisectIter f a b (k + 1) = bisectStep f (bisectIter f a b k) := rfl

/-- Nested interval invariant `a ≤ a_k ≤ b_k ≤ b` for `bisectIter`. -/
theorem bisectIter_mem_Icc (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    a ≤ (bisectIter f a b k).1 ∧ (bisectIter f a b k).1 ≤ (bisectIter f a b k).2 ∧
      (bisectIter f a b k).2 ≤ b := by
  induction k with
  | zero => exact ⟨le_rfl, hab, le_rfl⟩
  | succ k ih =>
      rcases ih with ⟨ha, habk, hb⟩
      simp only [bisectIter_succ, bisectStep_def]
      split_ifs
      · refine ⟨by linarith, by linarith, hb⟩
      · refine ⟨ha, by linarith, by linarith⟩

/-- Sign-bracket invariant `0 ≤ f a_k` and `f b_k ≤ 0` for `bisectIter`. -/
theorem bisectIter_bracket (f : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ f a) (hb : f b ≤ 0) (k : ℕ) :
    0 ≤ f (bisectIter f a b k).1 ∧ f (bisectIter f a b k).2 ≤ 0 := by
  induction k with
  | zero => exact ⟨ha, hb⟩
  | succ k ih =>
      simp only [bisectIter_succ, bisectStep_def]
      split_ifs with hm
      · exact ⟨hm, ih.2⟩
      · exact ⟨ih.1, le_of_not_ge hm⟩

/-- Exact halving formula `b_k - a_k = (b - a) / 2 ^ k` for `bisectIter`. -/
theorem bisectIter_width (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    (bisectIter f a b k).2 - (bisectIter f a b k).1 = (b - a) / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [bisectIter_succ, bisectStep_def]
      split_ifs
      · rw [show (bisectIter f a b k).2 -
            ((bisectIter f a b k).1 + (bisectIter f a b k).2) / 2 =
            ((bisectIter f a b k).2 - (bisectIter f a b k).1) / 2 by ring, ih]; ring
      · rw [show ((bisectIter f a b k).1 + (bisectIter f a b k).2) / 2 -
            (bisectIter f a b k).1 =
            ((bisectIter f a b k).2 - (bisectIter f a b k).1) / 2 by ring, ih]; ring

/-- Convergence of bisection midpoints `((a_k + b_k) / 2)` to the unique root `lamStar` on
`[a, b]`. -/
theorem tendsto_bisectIter_midpoint {f : ℝ → ℝ} {a b lamStar : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Icc a b))
    (ha : 0 ≤ f a) (hb : f b ≤ 0) (hstar_mem : lamStar ∈ Icc a b) (hstar_eq : f lamStar = 0) :
    Tendsto (fun k ↦ ((bisectIter f a b k).1 + (bisectIter f a b k).2) / 2)
      atTop (𝓝 lamStar) := by
  have hmem_k : ∀ k, lamStar ∈ Icc (bisectIter f a b k).1 (bisectIter f a b k).2 := by
    intro k
    obtain ⟨hak, habk, hbk⟩ := bisectIter_mem_Icc f hab k
    obtain ⟨hfak, hfbk⟩ := bisectIter_bracket f ha hb k
    have hsub : Icc (bisectIter f a b k).1 (bisectIter f a b k).2 ⊆ Icc a b :=
      Icc_subset_Icc hak hbk
    obtain ⟨x, hx_mem, hx_eq⟩ :=
      intermediate_value_Icc' habk (hcont.mono hsub) ⟨hfbk, hfak⟩
    have hx_eq_star : x = lamStar := by
      rcases lt_trichotomy x lamStar with hlt | heq | hgt
      · have := hanti (hsub hx_mem) hstar_mem hlt; linarith
      · exact heq
      · have := hanti hstar_mem (hsub hx_mem) hgt; linarith
    rwa [← hx_eq_star]
  have hzero : Tendsto (fun k : ℕ ↦ (b - a) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (b - a)) atTop (𝓝 (0 * (b - a))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (b - a)
    simpa [div_eq_mul_inv, one_div, mul_comm] using hpow
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hzero)
  intro k
  obtain ⟨hlo, hhi⟩ := hmem_k k
  have hw := bisectIter_width f a b k
  rw [Real.norm_eq_abs, ← hw, abs_le]
  constructor <;> linarith

/-- Specialization of `tendsto_bisectIter_midpoint` to the TRS secular equation on
`[lamLow, trsLambdaHigh hn hH g r]`. -/
theorem tendsto_bisectIter_trsSecular {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (g : Fin n → ℝ) {r : ℝ} (hr : 0 < r) {lamLow lamStar : ℝ}
    (hmem : lamLow ∈ Ioo (trsMaxEig hn hH) (trsLambdaHigh hn hH g r))
    (hpos : 0 < trsSecular H g r lamLow)
    (hstar_mem : lamStar ∈ Icc lamLow (trsLambdaHigh hn hH g r))
    (hstar_eq : trsSecular H g r lamStar = 0) :
    Tendsto (fun k ↦ ((bisectIter (trsSecular H g r) lamLow (trsLambdaHigh hn hH g r) k).1 +
      (bisectIter (trsSecular H g r) lamLow (trsLambdaHigh hn hH g r) k).2) / 2)
      atTop (𝓝 lamStar) := by
  have hg : g ≠ 0 := fun hzero ↦ by rw [hzero, trsSecular_zero_grad] at hpos; linarith
  have hsub : Icc lamLow (trsLambdaHigh hn hH g r) ⊆ Ioi (trsMaxEig hn hH) := fun x hx ↦
    lt_of_lt_of_le hmem.1 hx.1
  exact tendsto_bisectIter_midpoint (le_of_lt hmem.2)
    ((continuousOn_trsSecular_Ioi hn hH g r).mono hsub)
    ((strictAntiOn_trsSecular_Ioi hn hH hg r).mono hsub)
    (le_of_lt hpos) (trsSecular_trsLambdaHigh_nonpos hn hH hg hr) hstar_mem hstar_eq

/-- Boundary TRS global optimality (`Alg. 1` lines 8–11): at any dual-feasible secular root
`lamStar > trsMaxEig hn hH` with `0 ≤ lamStar`, `δStar := trsResolventStep H g lamStar` lies on the
sphere of radius `r`, satisfies `Optimization.IsTrBallKKT (-H) (-g) r δStar lamStar`, and strictly
minimizes `trsQuadObj L₀ g H` over `{δ | ‖WithLp.toLp 2 δ‖ ≤ r}`. -/
theorem trsResolventStep_isGlobalMax_trsQuad {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (L₀ : ℝ) (g : Fin n → ℝ) {r : ℝ} {lamStar : ℝ}
    (hlam0 : 0 ≤ lamStar) (hlam : trsMaxEig hn hH < lamStar)
    (hsec : trsSecular H g r lamStar = 0) :
    let δStar := trsResolventStep H g lamStar
    ‖WithLp.toLp 2 δStar‖ = r ∧
      IsTrBallKKT (-H) (-g) r δStar lamStar ∧
      IsMinOn (trsQuadObj L₀ g H) {δ | ‖WithLp.toLp 2 δ‖ ≤ r} δStar ∧
      ∀ δ, ‖WithLp.toLp 2 δ‖ ≤ r → δ ≠ δStar → trsQuadObj L₀ g H δStar < trsQuadObj L₀ g H δ := by
  intro δStar
  have hnorm : ‖WithLp.toLp 2 δStar‖ = r := by
    have hdef : ‖WithLp.toLp 2 δStar‖ - r = 0 := hsec; linarith
  have hne_eig : ∀ i, hH.eigenvalues i ≠ lamStar := fun i ↦
    ne_of_lt (lt_of_le_of_lt (le_trsMaxEig hn hH i) hlam)
  obtain ⟨-, hstat0⟩ := shifted_sub_smul_inv_mulVec hH g hne_eig
  have hstat : (-H + lamStar • 1).mulVec δStar = -(-g) := by
    have hmat : (-H + lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)) = -(H - lamStar • 1) := by
      ext i j; simp [sub_eq_add_neg, add_comm]
    rw [hmat, neg_mulVec, hstat0]
  have hKKT : IsTrBallKKT (-H) (-g) r δStar lamStar :=
    (isTrBallKKT_iff (-H) (-g) r δStar lamStar).mpr
      ⟨hlam0, hstat, le_of_eq hnorm, by rw [hnorm, sub_self, mul_zero]⟩
  obtain ⟨-, hQQt, hspec⟩ := spectral_real_of_isHermitian hH
  let Q : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let d : Fin n → ℝ := hH.eigenvalues
  have hspec' : H = Q * Matrix.diagonal d * Qᵀ := hspec
  have hpos_quad : ∀ v : Fin n → ℝ, v ≠ 0 →
      0 < dotProduct v (((-H) + lamStar • 1).mulVec v) := by
    intro v hv
    let w : Fin n → ℝ := Qᵀ.mulVec v
    have hw_ne : w ≠ 0 := by
      intro hw0; apply hv
      calc
        v = (Q * Qᵀ).mulVec v := by rw [hQQt, one_mulVec]
        _ = Q.mulVec w := (mulVec_mulVec v Q Qᵀ).symm
        _ = 0 := by rw [hw0, mulVec_zero]
    obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ 0 := by
      by_contra hnot; push Not at hnot; exact hw_ne (funext hnot)
    have hdot_eq : dotProduct v (((-H) + lamStar • 1).mulVec v) =
        ∑ i, (lamStar - d i) * (w i * w i) := by
      have hHv : dotProduct v (H.mulVec v) = ∑ i, d i * (w i * w i) := by
        rw [hspec', dotProduct_conj_diagonal_mulVec]
      rw [add_mulVec, neg_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_neg,
        dotProduct_smul, smul_eq_mul, hHv, ← norm_toLp_two_sq,
        ← norm_toLp_mulVec_orthogonal (by simpa [Matrix.transpose_transpose] using hQQt :
          (Qᵀ)ᵀ * Qᵀ = 1) v, norm_toLp_two_sq]
      simp only [dotProduct, w, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hdot_eq]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_le_of_lt (le_trsMaxEig hn hH i) hlam)))
        (mul_self_nonneg _)
    · exact mul_pos (sub_pos.mpr (lt_of_le_of_lt (le_trsMaxEig hn hH i₀) hlam))
        (mul_self_pos.mpr hi₀)
  have hstrict : ∀ δ, ‖WithLp.toLp 2 δ‖ ≤ r → δ ≠ δStar →
      trsQuadObj L₀ g H δStar < trsQuadObj L₀ g H δ := by
    intro δ hδ hne
    have hdiff := trQuadModel_sub_eq_of_isTrBallKKT hH.neg hKKT δ
    have hq := hpos_quad (δ - δStar) (sub_ne_zero.mpr hne)
    have hball : 0 ≤ (lamStar / 2) * (r ^ 2 - ‖WithLp.toLp 2 δ‖ ^ 2) :=
      mul_nonneg (div_nonneg hlam0 (by norm_num)) (by nlinarith [norm_nonneg (WithLp.toLp 2 δ)])
    rw [trsQuadObj_eq_trQuadModel, trsQuadObj_eq_trQuadModel]; linarith
  refine ⟨hnorm, hKKT, fun δ hδ ↦ ?_, hstrict⟩
  rcases eq_or_ne δ δStar with rfl | hne
  · exact le_rfl
  · exact le_of_lt (hstrict δ hδ hne)

/-- Interior negative-definite TRS optimality (`Alg. 1` lines 8–11): when `(-H).PosDef` and the
unconstrained step `δStar := trsResolventStep H g 0` satisfies `‖δStar‖₂ ≤ r`, `lamStar = 0`
gives `IsTrBallKKT (-H) (-g) r δStar 0` and the unique global minimizer of `trsQuadObj L₀ g H` on
`{δ | ‖WithLp.toLp 2 δ‖ ≤ r}`. -/
theorem trsResolventStep_zero_isGlobalMax_of_negDef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hnegH : (-H).PosDef) (L₀ : ℝ) (g : Fin n → ℝ) (r : ℝ)
    (hnorm : ‖WithLp.toLp 2 (trsResolventStep H g 0)‖ ≤ r) :
    let δStar := trsResolventStep H g 0
    IsTrBallKKT (-H) (-g) r δStar 0 ∧
      IsMinOn (trsQuadObj L₀ g H) {δ | ‖WithLp.toLp 2 δ‖ ≤ r} δStar ∧
      ∀ δ, ‖WithLp.toLp 2 δ‖ ≤ r → δ ≠ δStar → trsQuadObj L₀ g H δStar < trsQuadObj L₀ g H δ := by
  intro δStar
  have hmul_inv : (-H) * (-H)⁻¹ = 1 := Matrix.mul_nonsing_inv (-H) hnegH.det_pos.ne'.isUnit
  have hHinv : H⁻¹ = -((-H)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      H * (-((-H)⁻¹)) = (-H) * (-H)⁻¹ := by simp
      _ = 1 := hmul_inv
  have hδ_eq : δStar = (-H)⁻¹.mulVec g := by
    dsimp only [δStar]
    rw [trsResolventStep_def, zero_smul, sub_zero, hHinv, neg_mulVec, neg_neg]
  have hstat : ((-H) + (0 : ℝ) • 1).mulVec δStar = -(-g) := by
    rw [zero_smul, add_zero, hδ_eq, mulVec_mulVec, hmul_inv, one_mulVec, neg_neg]
  have hKKT : IsTrBallKKT (-H) (-g) r δStar 0 :=
    (isTrBallKKT_iff (-H) (-g) r δStar 0).mpr ⟨le_rfl, hstat, hnorm, by simp⟩
  refine ⟨hKKT, fun δ hδ ↦ ?_, fun δ hδ hne ↦ ?_⟩
  · change trsQuadObj L₀ g H δStar ≤ trsQuadObj L₀ g H δ
    rw [trsQuadObj_eq_trQuadModel, trsQuadObj_eq_trQuadModel]
    exact sub_le_sub_right (trQuadModel_le_of_isTrBallKKT hnegH.posSemidef hKKT hδ) L₀
  · rw [trsQuadObj_eq_trQuadModel, trsQuadObj_eq_trQuadModel]
    exact sub_lt_sub_right (trQuadModel_lt_of_isTrBallKKT hnegH hKKT hδ hne) L₀

end BisectionAndOptimality

/-! ### Concrete `Fin 2` Witnesses and Section 3.1.1 Bracket Counterexamples -/

section WitnessesAndCounterexamples

private lemma diag_two_trsMaxEig {a b : ℝ} (hab : b ≤ a) :
    trsMaxEig (by omega : 0 < 2) (diag_two_isHermitian a b) = a := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  have hD : D.IsHermitian := diag_two_isHermitian a b
  obtain ⟨hQtQ, hQQt, hspec⟩ := spectral_real_of_isHermitian hD
  let Q : Matrix (Fin 2) (Fin 2) ℝ := hD.eigenvectorUnitary
  let d : Fin 2 → ℝ := hD.eigenvalues
  have hQtQ' : Qᵀ * Q = 1 := hQtQ
  have hQQt' : Q * Qᵀ = 1 := hQQt
  have hspec' : D = Q * Matrix.diagonal d * Qᵀ := hspec
  have hle : ∀ i : Fin 2, d i ≤ a := by
    intro i
    let u : Fin 2 → ℝ := Q.mulVec (Pi.single i 1)
    have hQu : Qᵀ.mulVec u = Pi.single i 1 := by rw [mulVec_mulVec, hQtQ', one_mulVec]
    have hu_sq : u 0 * u 0 + u 1 * u 1 = 1 := by
      have hdot := dotProduct_mulVec_orthogonal hQtQ' (Pi.single i (1 : ℝ))
      fin_cases i <;> simpa [u, dotProduct, Fin.sum_univ_two] using hdot
    have hdi : d i = dotProduct u (D.mulVec u) := by
      rw [hspec', dotProduct_conj_diagonal_mulVec, hQu]
      fin_cases i <;> simp [Fin.sum_univ_two]
    have hquad : dotProduct u (D.mulVec u) = a * (u 0 * u 0) + b * (u 1 * u 1) := by
      simp [D, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
    have hdiff : a - (a * (u 0 * u 0) + b * (u 1 * u 1)) = (a - b) * (u 1 * u 1) := by
      calc
        a - (a * (u 0 * u 0) + b * (u 1 * u 1))
            = a * (u 0 * u 0 + u 1 * u 1) - (a * (u 0 * u 0) + b * (u 1 * u 1)) := by
                rw [hu_sq, mul_one]
        _ = (a - b) * (u 1 * u 1) := by ring
    have hnn : 0 ≤ (a - b) * (u 1 * u 1) :=
      mul_nonneg (sub_nonneg.mpr hab) (mul_self_nonneg (u 1))
    linarith
  have hge : a ≤ trsMaxEig (by omega : 0 < 2) hD := by
    let e0 : Fin 2 → ℝ := ![1, 0]
    let w : Fin 2 → ℝ := Qᵀ.mulVec e0
    have hw_sq : w 0 * w 0 + w 1 * w 1 = 1 := by
      have hdot := dotProduct_mulVec_orthogonal
        (by simpa [Matrix.transpose_transpose] using hQQt' : (Qᵀ)ᵀ * Qᵀ = 1) e0
      simpa [w, e0, dotProduct, Fin.sum_univ_two] using hdot
    have ha_eq : a = d 0 * (w 0 * w 0) + d 1 * (w 1 * w 1) := by
      have h1 : a = dotProduct e0 (D.mulVec e0) := by
        simp [D, e0, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
      have h2 : dotProduct e0 (D.mulVec e0) = d 0 * (w 0 * w 0) + d 1 * (w 1 * w 1) := by
        rw [hspec', dotProduct_conj_diagonal_mulVec, Fin.sum_univ_two]
      linarith
    let m : ℝ := trsMaxEig (by omega : 0 < 2) hD
    have h0 : d 0 ≤ m := le_trsMaxEig (by omega : 0 < 2) hD 0
    have h1 : d 1 ≤ m := le_trsMaxEig (by omega : 0 < 2) hD 1
    have hdiff : m - (d 0 * (w 0 * w 0) + d 1 * (w 1 * w 1)) =
        (m - d 0) * (w 0 * w 0) + (m - d 1) * (w 1 * w 1) := by
      calc
        m - (d 0 * (w 0 * w 0) + d 1 * (w 1 * w 1))
            = m * (w 0 * w 0 + w 1 * w 1) - (d 0 * (w 0 * w 0) + d 1 * (w 1 * w 1)) := by
                rw [hw_sq, mul_one]
        _ = (m - d 0) * (w 0 * w 0) + (m - d 1) * (w 1 * w 1) := by ring
    have hnn : 0 ≤ (m - d 0) * (w 0 * w 0) + (m - d 1) * (w 1 * w 1) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr h0) (mul_self_nonneg (w 0)))
        (mul_nonneg (sub_nonneg.mpr h1) (mul_self_nonneg (w 1)))
    linarith
  rw [trsMaxEig_def]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hle i) hge

private lemma norm_diag_two_resolvent {a b lam : ℝ} (ha : a ≠ lam) (hb : b ≠ lam) (g : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 (trsResolventStep (Matrix.diagonal ![a, b]) g lam)‖ =
      Real.sqrt ((g 0 / (a - lam)) ^ 2 + (g 1 / (b - lam)) ^ 2) := by
  have hsq : ‖WithLp.toLp 2 (trsResolventStep (Matrix.diagonal ![a, b]) g lam)‖ ^ 2 =
      (g 0 / (a - lam)) ^ 2 + (g 1 / (b - lam)) ^ 2 := by
    rw [trsResolventStep, diag_two_sub_smul_inv ha hb, norm_toLp_two_sq]
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, div_eq_mul_inv]; ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma diag_two_secular_pos {a b r lam : ℝ} (ha : a ≠ lam) (hb : b ≠ lam)
    (g : Fin 2 → ℝ) (hr : 0 ≤ r) (hlt : r ^ 2 < (g 0 / (a - lam)) ^ 2 + (g 1 / (b - lam)) ^ 2) :
    0 < trsSecular (Matrix.diagonal ![a, b]) g r lam := by
  rw [trsSecular_def, norm_diag_two_resolvent ha hb]
  have h1 : r < Real.sqrt ((g 0 / (a - lam)) ^ 2 + (g 1 / (b - lam)) ^ 2) := by
    rw [← Real.sqrt_sq hr]; exact Real.sqrt_lt_sqrt (sq_nonneg r) hlt
  linarith

private lemma diag_two_secular_neg {a b r lam : ℝ} (ha : a ≠ lam) (hb : b ≠ lam)
    (g : Fin 2 → ℝ) (hr : 0 ≤ r) (hlt : (g 0 / (a - lam)) ^ 2 + (g 1 / (b - lam)) ^ 2 < r ^ 2) :
    trsSecular (Matrix.diagonal ![a, b]) g r lam < 0 := by
  rw [trsSecular_def, norm_diag_two_resolvent ha hb]
  have h1 : Real.sqrt ((g 0 / (a - lam)) ^ 2 + (g 1 / (b - lam)) ^ 2) < r := by
    rw [← Real.sqrt_sq hr]; exact Real.sqrt_lt_sqrt (by positivity) hlt
  linarith

/-- Concrete 2D SPD witness (`H = diag(2, 1/2)`, `g = (1, 1)`, `r = 1`): `trsMaxEig = 2`,
`lamLow = 5/2 > 2` has `0 < trsSecular`, `trsLambdaHigh = 4` has `trsSecular < 0`, there is a
unique secular root `lamStar ∈ [5/2, 4]`, and `trsResolventStep H g lamStar` strictly minimizes
`trsQuadObj L₀ g H` over the unit ball. -/
theorem trs_fin2_bisection_witness (L₀ : ℝ) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
    let g : Fin 2 → ℝ := ![1, 1]
    let r : ℝ := 1
    ∀ hH : H.IsHermitian,
      let lamLow : ℝ := 5 / 2
      let lamHigh : ℝ := trsLambdaHigh (by omega : 0 < 2) hH g r
      trsMaxEig (by omega : 0 < 2) hH = 2 ∧
        lamLow ∈ Ioo (trsMaxEig (by omega : 0 < 2) hH) lamHigh ∧
        0 < trsSecular H g r lamLow ∧
        trsSecular H g r lamHigh < 0 ∧
        ∃! lamStar, lamStar ∈ Icc lamLow lamHigh ∧ trsSecular H g r lamStar = 0 ∧
          IsMinOn (trsQuadObj L₀ g H) {δ | ‖WithLp.toLp 2 δ‖ ≤ r}
            (trsResolventStep H g lamStar) := by
  intro H g r hH lamLow lamHigh
  have hmax : trsMaxEig (by omega : 0 < 2) hH = 2 := by
    convert diag_two_trsMaxEig (a := (2 : ℝ)) (b := 1 / 2) (by norm_num)
  have hgn : ‖WithLp.toLp 2 g‖ = Real.sqrt 2 := by
    have hsq : ‖WithLp.toLp 2 g‖ ^ 2 = 2 := by
      rw [norm_toLp_two_sq]; simp [g, dotProduct, Fin.sum_univ_two]; norm_num
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hhigh_eq : lamHigh = 4 := by
    rw [show lamHigh = trsLambdaHigh (by omega : 0 < 2) hH g r from rfl, trsLambdaHigh_def, hmax,
      hgn]; norm_num
  have hlow_mem : lamLow ∈ Ioo (trsMaxEig (by omega : 0 < 2) hH) lamHigh := by
    rw [hmax, hhigh_eq]; constructor <;> norm_num
  have hlow_pos : 0 < trsSecular H g r lamLow := by
    refine diag_two_secular_pos (by norm_num) (by norm_num) g (by norm_num) ?_
    simp [g, lamLow]; norm_num
  have hhigh_neg : trsSecular H g r lamHigh < 0 := by
    rw [hhigh_eq]
    refine diag_two_secular_neg (by norm_num) (by norm_num) g (by norm_num) ?_
    simp [g]; norm_num
  obtain ⟨lamStar, ⟨hmem_star, hsec_star⟩, huniq⟩ :=
    existsUnique_trsSecular_eq_zero_Ioi (by omega : 0 < 2) hH g (by norm_num : (0 : ℝ) < 1)
      hlow_mem hlow_pos
  have hmin : IsMinOn (trsQuadObj L₀ g H) {δ | ‖WithLp.toLp 2 δ‖ ≤ r}
      (trsResolventStep H g lamStar) := by
    have hmax_lt : trsMaxEig (by omega : 0 < 2) hH < lamStar :=
      lt_of_lt_of_le hlow_mem.1 hmem_star.1
    exact (trsResolventStep_isGlobalMax_trsQuad (by omega : 0 < 2) hH L₀ g
      (by linarith) hmax_lt hsec_star).2.2.1
  refine ⟨hmax, hlow_mem, hlow_pos, hhigh_neg, ⟨lamStar, ⟨hmem_star, hsec_star, hmin⟩, ?_⟩⟩
  rintro lam' ⟨hmem', hsec', -⟩
  exact huniq lam' ⟨hmem', hsec'⟩

/-- Counterexample 1 (`03_01_trust_region_subproblem.tex` line 67): for `H = diag(2, 1/2)`
(`H.PosDef`), `g = (1/2, 1/2)`, and `r = 2`, the unconstrained step at `lam = 0` has
`trsSecular H g r 0 < 0` (refuting `$g(0) \ge 0$`) and strictly *maximizes* `trsQuadObj L₀ g H`,
whereas the true global minimizer of `trsQuadObj L₀ g H` on `{δ | ‖δ‖₂ ≤ 2}` lies on the
boundary with `lamStar > 2`. -/
theorem trs_bracket_zero_neg_counterexample (L₀ : ℝ) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
    let g : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let r : ℝ := 2
    H.PosDef ∧
      trsSecular H g r 0 < 0 ∧
      (∀ δ, δ ≠ trsResolventStep H g 0 →
        trsQuadObj L₀ g H δ < trsQuadObj L₀ g H (trsResolventStep H g 0)) ∧
      ∃ lamStar, 2 < lamStar ∧ trsSecular H g r lamStar = 0 ∧
        IsMinOn (trsQuadObj L₀ g H) {δ | ‖WithLp.toLp 2 δ‖ ≤ r} (trsResolventStep H g lamStar) := by
  intro H g r
  have hH : H.IsHermitian := diag_two_isHermitian 2 (1 / 2)
  have hPos : H.PosDef :=
    Matrix.posDef_diagonal_iff.mpr (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  have hsec0 : trsSecular H g r 0 < 0 := by
    refine diag_two_secular_neg (by norm_num) (by norm_num) g (by norm_num) ?_
    simp [g]; norm_num
  have hmax0 : ∀ δ, δ ≠ trsResolventStep H g 0 →
      trsQuadObj L₀ g H δ < trsQuadObj L₀ g H (trsResolventStep H g 0) := by
    intro δ hne
    have h0_eq : trsResolventStep H g 0 = ![-1 / 4, -1] := by
      rw [trsResolventStep, diag_two_sub_smul_inv (by norm_num) (by norm_num)]
      ext i; (fin_cases i <;> simp [g, Matrix.mulVec_diagonal]); norm_num
    rw [h0_eq] at hne ⊢
    have hdiff : trsQuadObj L₀ g H ![-1 / 4, -1] - trsQuadObj L₀ g H δ =
        (δ 0 + 1 / 4) ^ 2 + (1 / 4) * (δ 1 + 1) ^ 2 := by
      simp only [trsQuadObj, H, g, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hpos_diff : 0 < (δ 0 + 1 / 4) ^ 2 + (1 / 4) * (δ 1 + 1) ^ 2 := by
      have hnot : ¬ (δ 0 = -1 / 4 ∧ δ 1 = -1) := by
        rintro ⟨h0, h1⟩; apply hne; ext i; fin_cases i <;> simp [h0, h1]
      rcases eq_or_ne (δ 0) (-1 / 4) with h0 | h0
      · have h1 : δ 1 + 1 ≠ 0 := fun h ↦ hnot ⟨h0, by linarith⟩
        positivity
      · have h0' : δ 0 + 1 / 4 ≠ 0 := fun h ↦ h0 (by linarith)
        positivity
    linarith
  have hmax : trsMaxEig (by omega : 0 < 2) hH = 2 := diag_two_trsMaxEig (by norm_num)
  let lamLow : ℝ := 9 / 4
  have hlow_pos : 0 < trsSecular H g r lamLow := by
    refine diag_two_secular_pos (by norm_num) (by norm_num) g (by norm_num) ?_
    simp [g, lamLow]; norm_num
  have hg_ne : g ≠ 0 := fun h ↦ by simpa [g] using congrFun h 0
  have hhigh_gt : lamLow < trsLambdaHigh (by omega : 0 < 2) hH g r := by
    by_contra hle; push Not at hle
    have hnot : trsSecular H g r lamLow ≤ 0 := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq]; exact trsSecular_trsLambdaHigh_nonpos (by omega : 0 < 2) hH hg_ne (by norm_num)
      · exact le_of_lt (trsSecular_lt_zero_of_gt_trsLambdaHigh (by omega : 0 < 2) hH hg_ne
          (by norm_num) hlt)
    linarith
  have hlow_mem : lamLow ∈ Ioo (trsMaxEig (by omega : 0 < 2) hH)
      (trsLambdaHigh (by omega : 0 < 2) hH g r) := ⟨by rw [hmax]; norm_num, hhigh_gt⟩
  obtain ⟨lamStar, ⟨hmem_star, hsec_star⟩, -⟩ :=
    existsUnique_trsSecular_eq_zero_Ioi (by omega : 0 < 2) hH g (by norm_num : (0 : ℝ) < 2)
      hlow_mem hlow_pos
  have hmax_lt : trsMaxEig (by omega : 0 < 2) hH < lamStar :=
    lt_of_lt_of_le hlow_mem.1 hmem_star.1
  have hmin := (trsResolventStep_isGlobalMax_trsQuad (by omega : 0 < 2) hH L₀ g
    (by linarith) hmax_lt hsec_star).2.2.1
  exact ⟨hPos, hsec0, hmax0, ⟨lamStar, by linarith, hsec_star, hmin⟩⟩

/-- Counterexample 2 (`03_01_trust_region_subproblem.tex` line 67): for `H = diag(2, 1/2)`,
`g = (1/10, 3/5)`, and `r = 1`, `trsSecular H g r 0 > 0` and `trsSecular H g r (5/4) < 0`, creating
a spurious root in `(1/2, 5/4)` strictly below `d_max = 2` where `lam • 1 - H` is not positive
semidefinite, whereas `trsLambdaHigh` lies above `2` with `trsSecular H g r λ_high < 0`. -/
theorem trs_bracket_zero_pole_spurious_root_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
    let g : Fin 2 → ℝ := ![1 / 10, 3 / 5]
    let r : ℝ := 1
    ∀ hH : H.IsHermitian,
      0 < trsSecular H g r 0 ∧
        trsSecular H g r (5 / 4) < 0 ∧
        ¬ ((5 / 4 : ℝ) • 1 - H).PosSemidef ∧
        (∃ lamSpurious, lamSpurious ∈ Ioo (1 / 2 : ℝ) (5 / 4) ∧
          lamSpurious < trsMaxEig (by omega : 0 < 2) hH ∧
          trsSecular H g r lamSpurious = 0 ∧
          ¬ (lamSpurious • 1 - H).PosSemidef) ∧
        trsSecular H g r (trsLambdaHigh (by omega : 0 < 2) hH g r) < 0 := by
  intro H g r hH
  have hsec0 : 0 < trsSecular H g r 0 := by
    refine diag_two_secular_pos (by norm_num) (by norm_num) g (by norm_num) ?_
    simp [g]; norm_num
  have hsec54 : trsSecular H g r (5 / 4) < 0 := by
    refine diag_two_secular_neg (by norm_num) (by norm_num) g (by norm_num) ?_
    simp [g]; norm_num
  have hnot_psd : ∀ lam : ℝ, lam < 2 → ¬ (lam • 1 - H).PosSemidef := by
    intro lam hlt hpsd
    have hnn := hpsd.dotProduct_mulVec_nonneg ![1, 0]
    have hval : star (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (lam • 1 - H) *ᵥ ![1, 0] = lam - 2 := by
      simp [H, dotProduct, sub_mulVec, smul_mulVec, one_mulVec, Matrix.mulVec_diagonal,
        Fin.sum_univ_two]
    linarith
  have hmax : trsMaxEig (by omega : 0 < 2) hH = 2 := by
    convert diag_two_trsMaxEig (a := (2 : ℝ)) (b := 1 / 2) (by norm_num)
  have hspurious : ∃ lamSpurious, lamSpurious ∈ Ioo (1 / 2 : ℝ) (5 / 4) ∧
      lamSpurious < trsMaxEig (by omega : 0 < 2) hH ∧
      trsSecular H g r lamSpurious = 0 ∧
      ¬ (lamSpurious • 1 - H).PosSemidef := by
    have h34_pos : 0 < trsSecular H g r (3 / 4) := by
      refine diag_two_secular_pos (by norm_num) (by norm_num) g (by norm_num) ?_
      simp [g]; norm_num
    have hcont : ContinuousOn (trsSecular H g r) (Icc (3 / 4 : ℝ) (5 / 4)) := by
      have hformula : ContinuousOn
          (fun lam ↦ Real.sqrt ((g 0 / (2 - lam)) ^ 2 + (g 1 / (1 / 2 - lam)) ^ 2) - r)
          (Icc (3 / 4 : ℝ) (5 / 4)) := by
        refine (ContinuousOn.sqrt (ContinuousOn.add ?_ ?_)).sub continuousOn_const
        · refine (continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_).pow 2
          intro x hx; dsimp only [Pi.sub_apply, id_eq]; linarith [hx.2]
        · refine (continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_).pow 2
          intro x hx; dsimp only [Pi.sub_apply, id_eq]; linarith [hx.1]
      refine hformula.congr fun lam hlam ↦ ?_
      rw [trsSecular_def, norm_diag_two_resolvent (by linarith [hlam.2]) (by linarith [hlam.1])]
    obtain ⟨lamS, hmemS, hsecS⟩ := intermediate_value_Icc' (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4)
      hcont ⟨le_of_lt hsec54, le_of_lt h34_pos⟩
    have hlo34 : 3 / 4 ≤ lamS := hmemS.1
    have hhi54 : lamS ≤ 5 / 4 := hmemS.2
    have hlt54 : lamS < 5 / 4 := lt_of_le_of_ne hhi54 fun heq ↦ by rw [heq] at hsecS; linarith
    have hlt2 : lamS < 2 := by linarith
    exact ⟨lamS, ⟨by linarith, hlt54⟩, by rw [hmax]; exact hlt2, hsecS, hnot_psd lamS hlt2⟩
  have hhigh_neg : trsSecular H g r (trsLambdaHigh (by omega : 0 < 2) hH g r) < 0 := by
    have hg_ne : g ≠ 0 := fun h ↦ by simpa [g] using congrFun h 0
    have hgn_sq : ‖WithLp.toLp 2 g‖ ^ 2 = 37 / 100 := by
      rw [norm_toLp_two_sq]; simp [g, dotProduct, Fin.sum_univ_two]; norm_num
    have h14_lt : (14 / 5 : ℝ) < trsLambdaHigh (by omega : 0 < 2) hH g r := by
      rw [trsLambdaHigh_def, hmax]
      have hprod_gt : 4 / 5 < Real.sqrt 2 * ‖WithLp.toLp 2 g‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (by norm_num), hgn_sq,
          show (4 / 5 : ℝ) = Real.sqrt (16 / 25) by
            rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
              show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
              Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      norm_num; linarith
    have h14_neg : trsSecular H g r (14 / 5) < 0 := by
      refine diag_two_secular_neg (by norm_num) (by norm_num) g (by norm_num) ?_
      simp [g]; norm_num
    have hanti := antitoneOn_trsSecular_Ioi (by omega : 0 < 2) hH g r
      (by rw [hmax]; norm_num : (14 / 5 : ℝ) ∈ Ioi (trsMaxEig (by omega : 0 < 2) hH))
      (trsMaxEig_lt_trsLambdaHigh (by omega : 0 < 2) hH hg_ne (by norm_num : (0 : ℝ) < 1))
      (le_of_lt h14_lt)
    linarith
  exact ⟨hsec0, hsec54, hnot_psd (5 / 4) (by norm_num), hspurious, hhigh_neg⟩

/-- Counterexample 3 (`03_01_trust_region_subproblem.tex` line 72): for `n = 2`,
`D = (1 : Matrix (Fin 2) (Fin 2) ℝ)`, and `lam = 2`, the induced Euclidean operator norm of
`Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) ((D - lam • 1)⁻¹)` (whose underlying linear map is
`((D - lam • 1)⁻¹).toEuclideanLin`) equals `1`, whereas the Frobenius expression
`Real.sqrt (∑ i : Fin 2, 1 / (D i i - lam) ^ 2)` equals `Real.sqrt 2`, so strict inequality `<`
holds in equations `(3.6)`–`(3.7)`. -/
theorem trs_spectral_norm_lt_frobenius_counterexample :
    let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : ℝ := 2
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) ((D - lam • 1)⁻¹)‖ = 1 ∧
      Real.sqrt (∑ i : Fin 2, 1 / (D i i - lam) ^ 2) = Real.sqrt 2 ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) ((D - lam • 1)⁻¹)‖ <
        Real.sqrt (∑ i : Fin 2, 1 / (D i i - lam) ^ 2) := by
  intro D lam
  open scoped Matrix.Norms.L2Operator in
  have hinv : (D - lam • 1)⁻¹ = Matrix.diagonal (fun _ : Fin 2 ↦ (-1 : ℝ)) := by
    have hD : D = Matrix.diagonal ![1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    rw [hD, diag_two_sub_smul_inv (by norm_num) (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  open scoped Matrix.Norms.L2Operator in
  have hop : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) ((D - lam • 1)⁻¹)‖ = 1 := by
    rw [hinv, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]; simp
  have hfrob : Real.sqrt (∑ i : Fin 2, 1 / (D i i - lam) ^ 2) = Real.sqrt 2 := by
    congr 1; simp [D, lam]; norm_num
  have hlt : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) ((D - lam • 1)⁻¹)‖ <
      Real.sqrt (∑ i : Fin 2, 1 / (D i i - lam) ^ 2) := by
    rw [hop, hfrob, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hop, hfrob, hlt⟩

end WitnessesAndCounterexamples

end Optimization
end Papers.arxiv_2401_02012
