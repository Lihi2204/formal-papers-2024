module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris, "Near-Field
   Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO Networks", arXiv:2408.01684
   (v1), https://arxiv.org/abs/2408.01684v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01684.WmmseEquivalence

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Transmit Power and Phase-Shift WMMSE Subproblems for Near-Field SIM-MIMO

This module formalizes the block-coordinate descent subproblems $(\mathcal{P}2.1)$ (transmit
power allocation with respect to $\mathbf{P}$) and $(\mathcal{P}2.2)$ (wave-domain phase-shift
optimization with respect to $\mathbf{G}$), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for `arXiv:2408.01684v1` (Sections IV.A.3 and IV.A.4, Eqs.
(22)–(24)).

## Main declarations

* Trace real-part and imaginary-part helpers: `re_trace_conjTranspose`,
  `re_trace_mul_conjTranspose_of_isHermitian`, `im_trace_conjTranspose_mul_mul_eq_zero`,
  `im_trace_phaseQuad_eq_zero`, `re_trace_eq_trace_map_re`.
* Transmit power subproblem matrices, definiteness, convexity, strict convexity, existence, and
  uniqueness: `powerLinMatrix`, `powerQuadMatrixUser`, `powerQuadMatrixCommon`,
  `powerQuadMatrixUser_eq_common`, `posSemidef_powerQuadMatrixUser`,
  `isHermitian_powerQuadMatrixUser`, `posSemidef_powerQuadMatrixCommon`,
  `isHermitian_powerQuadMatrixCommon`, `posDef_powerQuadMatrixUser_of_injective`,
  `powerSubproblemTerm`, `powerSubproblemObj`, `powerSubproblemTerm_combo_eq`,
  `powerSubproblemObj_combo_eq`, `convexOn_univ_powerSubproblemTerm`,
  `convexOn_univ_powerSubproblemObj`, `convexOn_powerFeasibleSet_powerSubproblemObj`,
  `strictConvexOn_univ_powerSubproblemTerm`, `strictConvexOn_powerFeasibleSet_powerSubproblemObj`,
  `continuous_powerSubproblemTerm`, `continuous_powerSubproblemObj`,
  `exists_isMinOn_powerSubproblemObj`, `unique_isMinOn_powerSubproblemObj`.
* Direct reduction of `userMseMatrix` and `weightedWmmseObj` to `powerSubproblemObj`:
  `weightedMseTrace_eq_powerSubproblemObj_add_const`,
  `weightedWmmseObj_eq_const_sub_powerSubproblemObj`,
  `isMaxOn_weightedWmmseObj_P_iff_isMinOn_powerSubproblemObj`.
* Phase-shift subproblem matrices, definiteness, and direct reduction:
  `phaseQuadLeftMatrix`, `posSemidef_phaseQuadLeftMatrix`, `isHermitian_phaseQuadLeftMatrix`,
  `phaseQuadRightMatrix`, `posSemidef_phaseQuadRightMatrix`, `isHermitian_phaseQuadRightMatrix`,
  `phaseLinMatrix`, `phaseSubproblemUserObj`, `phaseSubproblemSumObj`,
  `weightedMseTrace_eq_sum_phaseSubproblemUserObj_add_const`,
  `weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj`,
  `isMaxOn_weightedWmmseObj_G_iff_isMinOn_phaseSubproblemSumObj`.

## Source correspondence

* Section IV.A.3, Eqs. (22a)–(22b):
  `powerLinMatrix`, `powerQuadMatrixUser`, `powerQuadMatrixCommon`, `powerSubproblemTerm`,
  `powerSubproblemObj`, `weightedMseTrace_eq_powerSubproblemObj_add_const`,
  `weightedWmmseObj_eq_const_sub_powerSubproblemObj`,
  `isMaxOn_weightedWmmseObj_P_iff_isMinOn_powerSubproblemObj`,
  `convexOn_powerFeasibleSet_powerSubproblemObj`,
  `strictConvexOn_powerFeasibleSet_powerSubproblemObj`,
  `exists_isMinOn_powerSubproblemObj`, `unique_isMinOn_powerSubproblemObj`.
* Section IV.A.4, Eqs. (23a)–(23b), (24): `phaseQuadLeftMatrix`, `phaseQuadRightMatrix`,
  `phaseLinMatrix`, `phaseSubproblemUserObj`, `phaseSubproblemSumObj`,
  `weightedMseTrace_eq_sum_phaseSubproblemUserObj_add_const`,
  `weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj`,
  `isMaxOn_weightedWmmseObj_G_iff_isMinOn_phaseSubproblemSumObj`.

## Formalization notes

* In Section IV.A.3 and Section IV.A.4 of `arXiv:2408.01684v1`, minor index typos appear in the
  displayed definitions of $\mathbf{A}$, $\mathbf{C}_i$, $\mathbf{D}$, and $\mathbf{E}_i$:
  $\mathbf{A}$ uses summation index $k$ in the outer factors $(\mathbf{W}_k^1)^{\mathsf{H}} \cdots
  \mathbf{W}_k^1$ rather than $i$; $\mathbf{C}_i$ and $\mathbf{E}_i$ mix subscripts $i$ and $k$;
  and $\mathbf{D}$ places $\mathbf{W}_i^1$ outside the sum $\sum_{k=1}^K \mathbf{P}_k^2$. Both
  `powerQuadMatrixCommon` and `powerQuadMatrixUser` are formalized and equated for common slice
  maps (`powerQuadMatrixUser_eq_common`), and the exact MSE reductions are proved directly for
  `userMseMatrix` and `weightedWmmseObj`.
-/

public section

namespace Papers.arxiv_2408_01684

open Matrix
open scoped ComplexOrder Matrix.Norms.Frobenius

/-! ### Trace Real-Part and Imaginary-Part Helpers -/

/-- The real part of the trace is invariant under conjugate transposition. -/
theorem re_trace_conjTranspose {m : Type*} [Fintype m] (X : Matrix m m ℂ) :
    ((Xᴴ).trace).re = (X.trace).re := by
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- For a Hermitian matrix $\mathbf{Z}$, $\mathrm{Re}\,\mathrm{tr}(\mathbf{Z}
\mathbf{X}^{\mathsf{H}}) = \mathrm{Re}\,\mathrm{tr}(\mathbf{Z} \mathbf{X})$. -/
theorem re_trace_mul_conjTranspose_of_isHermitian {m : Type*} [Fintype m]
    {Z : Matrix m m ℂ} (hZ : Z.IsHermitian) (X : Matrix m m ℂ) :
    ((Z * Xᴴ).trace).re = ((Z * X).trace).re := by
  have h1 : (Z * Xᴴ)ᴴ = X * Z := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hZ.eq]
  rw [← re_trace_conjTranspose (Z * Xᴴ), h1, Matrix.trace_mul_comm]

/-- For any Hermitian matrix $\mathbf{A}$ and matrix $\mathbf{P}$, the congruence quadratic form
trace $\mathrm{tr}(\mathbf{P}^{\mathsf{H}} \mathbf{A} \mathbf{P})$ has zero imaginary part. -/
theorem im_trace_conjTranspose_mul_mul_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (P : Matrix m n ℂ) :
    ((Pᴴ * A * P).trace).im = 0 := by
  have hH : (Pᴴ * A * P).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul P hA
  have htr : (Pᴴ * A * P).trace = (starRingEnd ℂ) (Pᴴ * A * P).trace := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, hH.eq]
  exact Complex.conj_eq_iff_im.mp htr.symm

/-- For Hermitian matrices $\mathbf{C}$ and $\mathbf{D}$ (in particular when $\mathbf{C}$ is
Hermitian and $\mathbf{D} \succeq \mathbf{0}$), the trace
$\mathrm{tr}(\mathbf{G}^{\mathsf{H}} \mathbf{C} \mathbf{G} \mathbf{D})$ has zero imaginary
part. -/
theorem im_trace_phaseQuad_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {C : Matrix m m ℂ} {D : Matrix n n ℂ}
    (hC : C.IsHermitian) (hD : D.IsHermitian) (G : Matrix m n ℂ) :
    ((Gᴴ * C * G * D).trace).im = 0 := by
  have h1 : (Gᴴ * C * G).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul G hC
  have hconj : starRingEnd ℂ (Gᴴ * C * G * D).trace = (Gᴴ * C * G * D).trace := by
    change star (Gᴴ * C * G * D).trace = (Gᴴ * C * G * D).trace
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, h1.eq, hD.eq,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

/-- The real part of the trace of a complex matrix equals the sum of the real parts of its
diagonal entries, $\mathrm{Re}\,\mathrm{tr}(\mathbf{A}) = \mathrm{tr}(\mathrm{Re}(\mathbf{A}))$. -/
theorem re_trace_eq_trace_map_re {m : Type*} [Fintype m] (A : Matrix m m ℂ) :
    (A.trace).re = ∑ i : m, (A i i).re := by
  simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]

private theorem re_trace_conjTranspose_mul_posDef_mul_pos {M : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosDef) {X : Matrix (Fin M) (Fin M) ℂ} (hX : X ≠ 0) :
    0 < ((Xᴴ * A * X).trace).re := by
  have hpsd : (Xᴴ * A * X).PosSemidef := hA.posSemidef.conjTranspose_mul_mul_same X
  have hnn : 0 ≤ ((Xᴴ * A * X).trace).re := (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
  refine lt_of_le_of_ne hnn (Ne.symm fun hre ↦ ?_)
  have him : ((Xᴴ * A * X).trace).im = 0 := (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
  have h0 : Xᴴ * A * X = 0 := hpsd.trace_eq_zero_iff.mp (Complex.ext hre him)
  exact hX ((conjTranspose_mul_posDef_mul_eq_zero_iff hA X).mp h0)

private theorem re_trace_mul_userMseMatrix {K M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P Z U : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (σ : ℝ) (k : Fin K) (hZk : (Z k).IsHermitian) :
    ((Z k * userMseMatrix H G W1 P σ U k).trace).re =
      (∑ i : Fin K,
        ((Z k * ((U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ *
          (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k)).trace).re) -
      2 * ((Z k * ((U k)ᴴ * H k * G * W1 k * P k)).trace).re +
      ((Z k * (1 + ((σ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * U k))).trace).re := by
  set M_k := (U k)ᴴ * H k * G * W1 k * P k
  have hM : M_k * M_kᴴ =
      (U k)ᴴ * H k * G * W1 k * P k * (P k)ᴴ * (W1 k)ᴴ * Gᴴ * (H k)ᴴ * U k := by
    simp [M_k, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hsum : M_k * M_kᴴ +
      (∑ i ∈ Finset.univ.erase k,
        (U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k) =
      ∑ i : Fin K, (U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k := by
    rw [hM]
    exact Finset.add_sum_erase Finset.univ
      (fun i ↦ (U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k)
      (Finset.mem_univ k)
  have hexp : (M_k - 1) * (M_k - 1)ᴴ = M_k * M_kᴴ - M_k - M_kᴴ + 1 := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul]
    abel
  have hmse : userMseMatrix H G W1 P σ U k =
      (∑ i : Fin K, (U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k) -
        M_k - M_kᴴ + (1 + ((σ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * U k)) := by
    rw [userMseMatrix_eq_expanded]
    have hMk : (U k)ᴴ * (H k * G * W1 k * P k) = M_k := by
      simp only [M_k, Matrix.mul_assoc]
    rw [hMk, hexp]
    calc (M_k * M_kᴴ - M_k - M_kᴴ + 1) +
          (∑ i ∈ Finset.univ.erase k,
            (U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k) +
          ((σ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * U k)
        = (M_k * M_kᴴ +
            ∑ i ∈ Finset.univ.erase k,
              (U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k) -
          M_k - M_kᴴ + (1 + ((σ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * U k)) := by abel
      _ = _ := by rw [hsum]
  rw [hmse]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sum, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_sum, Complex.add_re, Complex.sub_re, Complex.re_sum]
  have hconj := re_trace_mul_conjTranspose_of_isHermitian hZk M_k
  linarith

/-! ### Transmit Power Optimization Subproblem $(\mathcal{P}2.1)$ -/

/-- Linear coefficient matrix $\mathbf{B}_i = \eta_i \mathbf{Z}_i \mathbf{U}_i^{\mathsf{H}}
\mathbf{H}_i \mathbf{G} \mathbf{W}_i^1$ in the transmit power subproblem for user $i$. -/
def powerLinMatrix {M N : ℕ} (η_i : ℝ) (Z_i U_i : Matrix (Fin M) (Fin M) ℂ)
    (H_i : Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1_i : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (η_i : ℂ) • (Z_i * U_iᴴ * H_i * G * W1_i)

/-- Definitional equation for `powerLinMatrix`. -/
theorem powerLinMatrix_def {M N : ℕ} (η_i : ℝ) (Z_i U_i : Matrix (Fin M) (Fin M) ℂ)
    (H_i : Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1_i : Matrix (Fin N) (Fin M) ℂ) :
    powerLinMatrix η_i Z_i U_i H_i G W1_i = (η_i : ℂ) • (Z_i * U_iᴴ * H_i * G * W1_i) := by
  rfl

/-- Entrywise evaluation of `powerLinMatrix`. -/
@[simp, grind =]
theorem powerLinMatrix_apply {M N : ℕ} (η_i : ℝ) (Z_i U_i : Matrix (Fin M) (Fin M) ℂ)
    (H_i : Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1_i : Matrix (Fin N) (Fin M) ℂ) (r c : Fin M) :
    powerLinMatrix η_i Z_i U_i H_i G W1_i r c =
      (η_i : ℂ) * (Z_i * U_iᴴ * H_i * G * W1_i) r c := by rfl

/-- User-indexed quadratic coefficient matrix
$\mathbf{A}_i = \sum_{k=1}^K \eta_k (\mathbf{W}_i^1)^{\mathsf{H}} \mathbf{G}^{\mathsf{H}}
\mathbf{H}_k^{\mathsf{H}} \mathbf{U}_k \mathbf{Z}_k \mathbf{U}_k^{\mathsf{H}}
\mathbf{H}_k \mathbf{G} \mathbf{W}_i^1$ for user $i$'s transmit matrix $\mathbf{P}_i$. -/
def powerQuadMatrixUser {K M N : ℕ} (η : Fin K → ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1_i : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  ∑ k : Fin K,
    (η k : ℂ) • (W1_iᴴ * Gᴴ * (H k)ᴴ * U k * Z k * (U k)ᴴ * H k * G * W1_i)

/-- Definitional equation for `powerQuadMatrixUser`. -/
theorem powerQuadMatrixUser_def {K M N : ℕ} (η : Fin K → ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1_i : Matrix (Fin N) (Fin M) ℂ) :
    powerQuadMatrixUser η Z U H G W1_i =
      ∑ k : Fin K,
        (η k : ℂ) • (W1_iᴴ * Gᴴ * (H k)ᴴ * U k * Z k * (U k)ᴴ * H k * G * W1_i) := by rfl

/-- Entrywise evaluation of `powerQuadMatrixUser`. -/
@[simp, grind =]
theorem powerQuadMatrixUser_apply {K M N : ℕ} (η : Fin K → ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1_i : Matrix (Fin N) (Fin M) ℂ) (r c : Fin M) :
    powerQuadMatrixUser η Z U H G W1_i r c =
      ∑ k : Fin K,
        (η k : ℂ) * (W1_iᴴ * Gᴴ * (H k)ᴴ * U k * Z k * (U k)ᴴ * H k * G * W1_i) r c := by
  simp [powerQuadMatrixUser_def, Matrix.sum_apply]

/-- Common-slice quadratic coefficient matrix
$\mathbf{A} = \sum_{k=1}^K \eta_k (\mathbf{W}_k^1)^{\mathsf{H}} \mathbf{G}^{\mathsf{H}}
\mathbf{H}_k^{\mathsf{H}} \mathbf{U}_k \mathbf{Z}_k \mathbf{U}_k^{\mathsf{H}}
\mathbf{H}_k \mathbf{G} \mathbf{W}_k^1$ indexed by the summation variable $k$. -/
def powerQuadMatrixCommon {K M N : ℕ} (η : Fin K → ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  ∑ k : Fin K,
    (η k : ℂ) • ((W1 k)ᴴ * Gᴴ * (H k)ᴴ * U k * Z k * (U k)ᴴ * H k * G * W1 k)

/-- Definitional equation for `powerQuadMatrixCommon`. -/
theorem powerQuadMatrixCommon_def {K M N : ℕ} (η : Fin K → ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) :
    powerQuadMatrixCommon η Z U H G W1 =
      ∑ k : Fin K,
        (η k : ℂ) • ((W1 k)ᴴ * Gᴴ * (H k)ᴴ * U k * Z k * (U k)ᴴ * H k * G * W1 k) := by rfl

/-- Entrywise evaluation of `powerQuadMatrixCommon`. -/
@[simp, grind =]
theorem powerQuadMatrixCommon_apply {K M N : ℕ} (η : Fin K → ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (r c : Fin M) :
    powerQuadMatrixCommon η Z U H G W1 r c =
      ∑ k : Fin K,
        (η k : ℂ) * ((W1 k)ᴴ * Gᴴ * (H k)ᴴ * U k * Z k * (U k)ᴴ * H k * G * W1 k) r c := by
  simp [powerQuadMatrixCommon_def, Matrix.sum_apply]

/-- When all users share a common first-layer transmission slice $\mathbf{W}_k^1 =
\mathbf{W}_0^1$, `powerQuadMatrixUser` coincides with `powerQuadMatrixCommon`. -/
theorem powerQuadMatrixUser_eq_common {K M N : ℕ} (η : Fin K → ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (W1_0 : Matrix (Fin N) (Fin M) ℂ) (hW : ∀ k, W1 k = W1_0) :
    powerQuadMatrixUser η Z U H G W1_0 = powerQuadMatrixCommon η Z U H G W1 := by
  rw [powerQuadMatrixUser_def, powerQuadMatrixCommon_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hW k]

/-- Positive semidefiniteness of `powerQuadMatrixUser` whenever $\eta_k \ge 0$ and
$\mathbf{Z}_k \succeq \mathbf{0}$. -/
theorem posSemidef_powerQuadMatrixUser {K M N : ℕ} (η : Fin K → ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1_i : Matrix (Fin N) (Fin M) ℂ)
    (hη : ∀ k, 0 ≤ η k) (hZ : ∀ k, (Z k).PosSemidef) :
    (powerQuadMatrixUser η Z U H G W1_i).PosSemidef := by
  rw [powerQuadMatrixUser_def]
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  have h1 : W1_iᴴ * Gᴴ * (H k)ᴴ * U k * Z k * (U k)ᴴ * H k * G * W1_i =
      ((U k)ᴴ * H k * G * W1_i)ᴴ * Z k * ((U k)ᴴ * H k * G * W1_i) := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1]
  exact ((hZ k).conjTranspose_mul_mul_same _).smul (Complex.zero_le_real.mpr (hη k))

/-- Hermitian property of `powerQuadMatrixUser` whenever every $\mathbf{Z}_k$ is Hermitian. -/
theorem isHermitian_powerQuadMatrixUser {K M N : ℕ} (η : Fin K → ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1_i : Matrix (Fin N) (Fin M) ℂ)
    (hZ : ∀ k, (Z k).IsHermitian) :
    (powerQuadMatrixUser η Z U H G W1_i).IsHermitian := by
  rw [powerQuadMatrixUser_def]
  refine isSelfAdjoint_sum Finset.univ fun k _ ↦ ?_
  have h1 : W1_iᴴ * Gᴴ * (H k)ᴴ * U k * Z k * (U k)ᴴ * H k * G * W1_i =
      ((U k)ᴴ * H k * G * W1_i)ᴴ * Z k * ((U k)ᴴ * H k * G * W1_i) := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1]
  exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
    (Matrix.isHermitian_conjTranspose_mul_mul ((U k)ᴴ * H k * G * W1_i) (hZ k))

/-- Positive semidefiniteness of `powerQuadMatrixCommon` whenever $\eta_k \ge 0$ and
$\mathbf{Z}_k \succeq \mathbf{0}$. -/
theorem posSemidef_powerQuadMatrixCommon {K M N : ℕ} (η : Fin K → ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (hη : ∀ k, 0 ≤ η k) (hZ : ∀ k, (Z k).PosSemidef) :
    (powerQuadMatrixCommon η Z U H G W1).PosSemidef := by
  rw [powerQuadMatrixCommon_def]
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  have h1 : (W1 k)ᴴ * Gᴴ * (H k)ᴴ * U k * Z k * (U k)ᴴ * H k * G * W1 k =
      ((U k)ᴴ * H k * G * W1 k)ᴴ * Z k * ((U k)ᴴ * H k * G * W1 k) := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1]
  exact ((hZ k).conjTranspose_mul_mul_same _).smul (Complex.zero_le_real.mpr (hη k))

/-- Hermitian property of `powerQuadMatrixCommon` whenever every $\mathbf{Z}_k$ is Hermitian. -/
theorem isHermitian_powerQuadMatrixCommon {K M N : ℕ} (η : Fin K → ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (hZ : ∀ k, (Z k).IsHermitian) :
    (powerQuadMatrixCommon η Z U H G W1).IsHermitian := by
  rw [powerQuadMatrixCommon_def]
  refine isSelfAdjoint_sum Finset.univ fun k _ ↦ ?_
  have h1 : (W1 k)ᴴ * Gᴴ * (H k)ᴴ * U k * Z k * (U k)ᴴ * H k * G * W1 k =
      ((U k)ᴴ * H k * G * W1 k)ᴴ * Z k * ((U k)ᴴ * H k * G * W1 k) := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1]
  exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
    (Matrix.isHermitian_conjTranspose_mul_mul ((U k)ᴴ * H k * G * W1 k) (hZ k))

/-- Strict positive definiteness criterion for `powerQuadMatrixUser`: if $\eta_k \ge 0$, every
$\mathbf{Z}_k \succ \mathbf{0}$, and there exists a user $k_0$ with $\eta_{k_0} > 0$ such that
$\mathbf{U}_{k_0}^{\mathsf{H}} \mathbf{H}_{k_0} \mathbf{G} \mathbf{W}_i^1$ is injective on
$\mathbb{C}^M$, then `powerQuadMatrixUser η Z U H G W1_i` is strictly positive definite. -/
theorem posDef_powerQuadMatrixUser_of_injective {K M N : ℕ} (η : Fin K → ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1_i : Matrix (Fin N) (Fin M) ℂ)
    (hη : ∀ k, 0 ≤ η k) (hZ : ∀ k, (Z k).PosDef)
    (hk₀ : ∃ k₀ : Fin K, 0 < η k₀ ∧ Function.Injective ((U k₀)ᴴ * H k₀ * G * W1_i).mulVec) :
    (powerQuadMatrixUser η Z U H G W1_i).PosDef := by
  obtain ⟨k₀, hk₀_pos, hinj⟩ := hk₀
  let term : Fin K → Matrix (Fin M) (Fin M) ℂ := fun k ↦
    (η k : ℂ) • (W1_iᴴ * Gᴴ * (H k)ᴴ * U k * Z k * (U k)ᴴ * H k * G * W1_i)
  have hfac (k : Fin K) :
      W1_iᴴ * Gᴴ * (H k)ᴴ * U k * Z k * (U k)ᴴ * H k * G * W1_i =
        ((U k)ᴴ * H k * G * W1_i)ᴴ * Z k * ((U k)ᴴ * H k * G * W1_i) := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hterm_k₀ : (term k₀).PosDef := by
    have hpd : (((U k₀)ᴴ * H k₀ * G * W1_i)ᴴ * Z k₀ * ((U k₀)ᴴ * H k₀ * G * W1_i)).PosDef :=
      (hZ k₀).conjTranspose_mul_mul_same hinj
    have hsmul : term k₀ =
        η k₀ • (((U k₀)ᴴ * H k₀ * G * W1_i)ᴴ * Z k₀ * ((U k₀)ᴴ * H k₀ * G * W1_i)) := by
      ext r c
      simp [term, hfac k₀, Complex.real_smul]
    rw [hsmul]
    exact hpd.smul hk₀_pos
  have hrest : (∑ k ∈ Finset.univ.erase k₀, term k).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun k _ ↦ ?_
    dsimp only [term]
    rw [hfac k]
    exact ((hZ k).posSemidef.conjTranspose_mul_mul_same _).smul
      (Complex.zero_le_real.mpr (hη k))
  rw [powerQuadMatrixUser_def]
  change (∑ k : Fin K, term k).PosDef
  rw [← Finset.add_sum_erase Finset.univ term (Finset.mem_univ k₀)]
  exact hterm_k₀.add_posSemidef hrest

/-- Per-user quadratic objective term
$\mathrm{Re}\,\mathrm{tr}(\mathbf{P}_i^{\mathsf{H}} \mathbf{A}_i \mathbf{P}_i) -
2\,\mathrm{Re}\,\mathrm{tr}(\mathbf{B}_i \mathbf{P}_i)$ in the transmit power subproblem. -/
def powerSubproblemTerm {M : ℕ} (A_i B_i P_i : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ((P_iᴴ * A_i * P_i).trace).re - 2 * ((B_i * P_i).trace).re

/-- Definitional equation for `powerSubproblemTerm`. -/
@[simp, grind =]
theorem powerSubproblemTerm_def {M : ℕ} (A_i B_i P_i : Matrix (Fin M) (Fin M) ℂ) :
    powerSubproblemTerm A_i B_i P_i =
      ((P_iᴴ * A_i * P_i).trace).re - 2 * ((B_i * P_i).trace).re := by rfl

/-- Total multi-user transmit power optimization objective
$g(\mathbf{P}) = \sum_{i=1}^K \left(\mathrm{Re}\,\mathrm{tr}(\mathbf{P}_i^{\mathsf{H}}
\mathbf{A}_i \mathbf{P}_i) - 2\,\mathrm{Re}\,\mathrm{tr}(\mathbf{B}_i \mathbf{P}_i)\right)$. -/
def powerSubproblemObj {K M : ℕ} (A B P : Fin K → Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∑ i : Fin K, powerSubproblemTerm (A i) (B i) (P i)

/-- Definitional equation for `powerSubproblemObj`. -/
@[simp, grind =]
theorem powerSubproblemObj_def {K M : ℕ} (A B P : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    powerSubproblemObj A B P = ∑ i : Fin K, powerSubproblemTerm (A i) (B i) (P i) := by rfl

/-- Exact affine-combination decomposition of `powerSubproblemTerm`: for $a + b = 1$, the value
at $a \mathbf{P} + b \mathbf{Q}$ equals the affine combination of the values at $\mathbf{P}$ and
$\mathbf{Q}$ minus $a b\,\mathrm{Re}\,\mathrm{tr}((\mathbf{P} - \mathbf{Q})^{\mathsf{H}}
\mathbf{A}_i (\mathbf{P} - \mathbf{Q}))$. -/
theorem powerSubproblemTerm_combo_eq {M : ℕ}
    (A_i B_i P Q : Matrix (Fin M) (Fin M) ℂ) {a b : ℝ} (hab : a + b = 1) :
    powerSubproblemTerm A_i B_i (a • P + b • Q) =
      a * powerSubproblemTerm A_i B_i P + b * powerSubproblemTerm A_i B_i Q -
        a * b * (((P - Q)ᴴ * A_i * (P - Q)).trace).re := by
  rw [powerSubproblemTerm_def, powerSubproblemTerm_def, powerSubproblemTerm_def]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    star_trivial, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Complex.add_re, Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  linear_combination
    (((Pᴴ * A_i * P).trace).re * a + ((Qᴴ * A_i * Q).trace).re * b) * hab

/-- Exact affine-combination decomposition of `powerSubproblemObj`: for $a + b = 1$, the value at
$a \mathbf{P} + b \mathbf{Q}$ equals the affine combination of the values at $\mathbf{P}$ and
$\mathbf{Q}$ minus $a b \sum_{i=1}^K \mathrm{Re}\,\mathrm{tr}((\mathbf{P}_i -
\mathbf{Q}_i)^{\mathsf{H}} \mathbf{A}_i (\mathbf{P}_i - \mathbf{Q}_i))$. -/
theorem powerSubproblemObj_combo_eq {K M : ℕ}
    (A B P Q : Fin K → Matrix (Fin M) (Fin M) ℂ) {a b : ℝ} (hab : a + b = 1) :
    powerSubproblemObj A B (a • P + b • Q) =
      a * powerSubproblemObj A B P + b * powerSubproblemObj A B Q -
        a * b * ∑ i : Fin K, (((P i - Q i)ᴴ * A i * (P i - Q i)).trace).re := by
  simp only [powerSubproblemObj_def, Pi.add_apply, Pi.smul_apply,
    powerSubproblemTerm_combo_eq _ _ _ _ hab, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- The per-user power subproblem objective `powerSubproblemTerm A_i B_i` is convex on the space
of complex $M \times M$ matrices whenever $\mathbf{A}_i$ is positive semidefinite. -/
theorem convexOn_univ_powerSubproblemTerm {M : ℕ}
    (A_i B_i : Matrix (Fin M) (Fin M) ℂ) (hA : A_i.PosSemidef) :
    ConvexOn ℝ Set.univ (powerSubproblemTerm A_i B_i) := by
  refine ⟨convex_univ, fun P _ Q _ a b ha hb hab ↦ ?_⟩
  rw [powerSubproblemTerm_combo_eq A_i B_i P Q hab]
  have hpsd : ((P - Q)ᴴ * A_i * (P - Q)).PosSemidef := hA.conjTranspose_mul_mul_same (P - Q)
  have htr : 0 ≤ (((P - Q)ᴴ * A_i * (P - Q)).trace).re :=
    (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
  have hab_tr : 0 ≤ a * b * (((P - Q)ᴴ * A_i * (P - Q)).trace).re :=
    mul_nonneg (mul_nonneg ha hb) htr
  simp only [smul_eq_mul]
  linarith

/-- The multi-user power subproblem objective `powerSubproblemObj A B` is convex on all
$K$-tuples of $M \times M$ complex matrices whenever every $\mathbf{A}_i$ is positive
semidefinite. -/
theorem convexOn_univ_powerSubproblemObj {K M : ℕ}
    (A B : Fin K → Matrix (Fin M) (Fin M) ℂ) (hA : ∀ i, (A i).PosSemidef) :
    ConvexOn ℝ Set.univ (powerSubproblemObj A B) := by
  refine ⟨convex_univ, fun P _ Q _ a b ha hb hab ↦ ?_⟩
  rw [powerSubproblemObj_combo_eq A B P Q hab]
  have hsum : 0 ≤ ∑ i : Fin K, (((P i - Q i)ᴴ * A i * (P i - Q i)).trace).re := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact (Complex.nonneg_iff.mp ((hA i).conjTranspose_mul_mul_same (P i - Q i)).trace_nonneg).1
  have hab_tr : 0 ≤ a * b * ∑ i : Fin K, (((P i - Q i)ᴴ * A i * (P i - Q i)).trace).re :=
    mul_nonneg (mul_nonneg ha hb) hsum
  simp only [smul_eq_mul]
  linarith

/-- The multi-user power subproblem objective `powerSubproblemObj A B` is convex on the total
transmit power feasible set `powerFeasibleSet K M P_max` whenever every $\mathbf{A}_i \succeq
\mathbf{0}$. -/
theorem convexOn_powerFeasibleSet_powerSubproblemObj {K M : ℕ} (P_max : ℝ)
    (A B : Fin K → Matrix (Fin M) (Fin M) ℂ) (hA : ∀ i, (A i).PosSemidef) :
    ConvexOn ℝ (powerFeasibleSet K M P_max) (powerSubproblemObj A B) :=
  (convexOn_univ_powerSubproblemObj A B hA).subset (Set.subset_univ _)
    (convex_powerFeasibleSet K M P_max)

/-- Whenever $\mathbf{A}_i \succ \mathbf{0}$, the per-user power subproblem objective
`powerSubproblemTerm A_i B_i` is strictly convex on the space of complex $M \times M$ matrices. -/
theorem strictConvexOn_univ_powerSubproblemTerm {M : ℕ}
    (A_i B_i : Matrix (Fin M) (Fin M) ℂ) (hA : A_i.PosDef) :
    StrictConvexOn ℝ Set.univ (powerSubproblemTerm A_i B_i) := by
  refine ⟨convex_univ, fun P _ Q _ hPQ a b ha hb hab ↦ ?_⟩
  rw [powerSubproblemTerm_combo_eq A_i B_i P Q hab]
  have htr : 0 < (((P - Q)ᴴ * A_i * (P - Q)).trace).re :=
    re_trace_conjTranspose_mul_posDef_mul_pos hA (sub_ne_zero.mpr hPQ)
  have hab_tr : 0 < a * b * (((P - Q)ᴴ * A_i * (P - Q)).trace).re :=
    mul_pos (mul_pos ha hb) htr
  simp only [smul_eq_mul]
  linarith

/-- Whenever every $\mathbf{A}_i \succ \mathbf{0}$, the multi-user power subproblem objective
`powerSubproblemObj A B` is strictly convex on `powerFeasibleSet K M P_max`. -/
theorem strictConvexOn_powerFeasibleSet_powerSubproblemObj {K M : ℕ} (P_max : ℝ)
    (A B : Fin K → Matrix (Fin M) (Fin M) ℂ) (hA : ∀ i, (A i).PosDef) :
    StrictConvexOn ℝ (powerFeasibleSet K M P_max) (powerSubproblemObj A B) := by
  refine ⟨convex_powerFeasibleSet K M P_max, fun P _ Q _ hPQ a b ha hb hab ↦ ?_⟩
  rw [powerSubproblemObj_combo_eq A B P Q hab]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hPQ
  have hterm_nn (i : Fin K) : 0 ≤ (((P i - Q i)ᴴ * A i * (P i - Q i)).trace).re :=
    (Complex.nonneg_iff.mp
      ((hA i).posSemidef.conjTranspose_mul_mul_same (P i - Q i)).trace_nonneg).1
  have hterm_pos : 0 < (((P i₀ - Q i₀)ᴴ * A i₀ * (P i₀ - Q i₀)).trace).re :=
    re_trace_conjTranspose_mul_posDef_mul_pos (hA i₀) (sub_ne_zero.mpr hi₀)
  have hsum_pos : 0 < ∑ i : Fin K, (((P i - Q i)ᴴ * A i * (P i - Q i)).trace).re :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀))
  have hab_tr : 0 < a * b * ∑ i : Fin K, (((P i - Q i)ᴴ * A i * (P i - Q i)).trace).re :=
    mul_pos (mul_pos ha hb) hsum_pos
  simp only [smul_eq_mul]
  linarith

/-- The per-user power subproblem objective `powerSubproblemTerm A_i B_i` is continuous on
$\mathbb{C}^{M \times M}$. -/
theorem continuous_powerSubproblemTerm {M : ℕ} (A_i B_i : Matrix (Fin M) (Fin M) ℂ) :
    Continuous (powerSubproblemTerm A_i B_i) := by
  have htr1 : Continuous (fun P_i : Matrix (Fin M) (Fin M) ℂ ↦ ((P_iᴴ * A_i * P_i).trace).re) :=
    Complex.continuous_re.comp
      (((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
        continuous_id).matrix_trace)
  have htr2 : Continuous (fun P_i : Matrix (Fin M) (Fin M) ℂ ↦ 2 * ((B_i * P_i).trace).re) :=
    continuous_const.mul
      (Complex.continuous_re.comp (continuous_const.matrix_mul continuous_id).matrix_trace)
  have hfun : powerSubproblemTerm A_i B_i =
      fun P_i ↦ ((P_iᴴ * A_i * P_i).trace).re - 2 * ((B_i * P_i).trace).re :=
    funext fun P_i ↦ powerSubproblemTerm_def A_i B_i P_i
  rw [hfun]
  exact htr1.sub htr2

/-- The multi-user power subproblem objective `powerSubproblemObj A B` is continuous on the
product space $(\mathbb{C}^{M \times M})^K$. -/
theorem continuous_powerSubproblemObj {K M : ℕ} (A B : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    Continuous (powerSubproblemObj A B) := by
  have hfun : powerSubproblemObj A B =
      fun P ↦ ∑ i : Fin K, powerSubproblemTerm (A i) (B i) (P i) :=
    funext fun P ↦ powerSubproblemObj_def A B P
  rw [hfun]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_powerSubproblemTerm (A i) (B i)).comp (continuous_apply i)

/-- Existence of a global minimizer for `powerSubproblemObj A B` over the compact power feasible
set `powerFeasibleSet K M P_max` whenever $P_{\max} \ge 0$. -/
theorem exists_isMinOn_powerSubproblemObj {K M : ℕ} {P_max : ℝ} (hP_max : 0 ≤ P_max)
    (A B : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    ∃ P_opt ∈ powerFeasibleSet K M P_max,
      IsMinOn (powerSubproblemObj A B) (powerFeasibleSet K M P_max) P_opt := by
  have hne : (powerFeasibleSet K M P_max).Nonempty := by
    refine ⟨0, ?_⟩
    simpa [mem_powerFeasibleSet_iff, satisfiesPowerConstraint_iff] using hP_max
  exact (isCompact_powerFeasibleSet K M P_max).exists_isMinOn hne
    (continuous_powerSubproblemObj A B).continuousOn

/-- Uniqueness of the global minimizer of `powerSubproblemObj A B` on `powerFeasibleSet K M
P_max` whenever every $\mathbf{A}_i \succ \mathbf{0}$. -/
theorem unique_isMinOn_powerSubproblemObj {K M : ℕ} {P_max : ℝ}
    {A : Fin K → Matrix (Fin M) (Fin M) ℂ} (hA : ∀ i, (A i).PosDef)
    (B : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {P₁ P₂ : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hP₁ : P₁ ∈ powerFeasibleSet K M P_max) (hmin₁ : IsMinOn (powerSubproblemObj A B)
      (powerFeasibleSet K M P_max) P₁)
    (hP₂ : P₂ ∈ powerFeasibleSet K M P_max) (hmin₂ : IsMinOn (powerSubproblemObj A B)
      (powerFeasibleSet K M P_max) P₂) :
    P₁ = P₂ := by
  by_contra hneq
  have hconv := strictConvexOn_powerFeasibleSet_powerSubproblemObj P_max A B hA
  have hhalf : (1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂ ∈ powerFeasibleSet K M P_max :=
    hconv.1 hP₁ hP₂ (by norm_num) (by norm_num) (by norm_num)
  have hlt := hconv.2 hP₁ hP₂ hneq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 : powerSubproblemObj A B P₁ ≤
      powerSubproblemObj A B ((1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂) := hmin₁ hhalf
  have heq : powerSubproblemObj A B P₁ = powerSubproblemObj A B P₂ :=
    le_antisymm (hmin₁ hP₂) (hmin₂ hP₁)
  simp only [smul_eq_mul] at hlt
  linarith

/-- Direct exact algebraic reduction of the weighted MSE trace
$\sum_{k=1}^K \eta_k \mathrm{Re}\,\mathrm{tr}(\mathbf{Z}_k \mathbf{E}_k)$ on `userMseMatrix`
to `powerSubproblemObj` plus the $\mathbf{P}$-independent constant term
$\sum_{k=1}^K \eta_k \mathrm{Re}\,\mathrm{tr}(\mathbf{Z}_k (\mathbf{I}_M + \sigma^2
\mathbf{U}_k^{\mathsf{H}} \mathbf{U}_k))$. -/
theorem weightedMseTrace_eq_powerSubproblemObj_add_const {K M N : ℕ}
    (η : Fin K → ℝ) (σ : ℝ) (Z U P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (hZ : ∀ k, (Z k).IsHermitian) :
    (∑ k : Fin K, η k * ((Z k * userMseMatrix H G W1 P σ U k).trace).re) =
      powerSubproblemObj (fun i ↦ powerQuadMatrixUser η Z U H G (W1 i))
        (fun i ↦ powerLinMatrix (η i) (Z i) (U i) (H i) G (W1 i)) P +
      ∑ k : Fin K, η k * ((Z k * (1 + ((σ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * U k))).trace).re := by
  have hstep (k : Fin K) :
      η k * ((Z k * userMseMatrix H G W1 P σ U k).trace).re =
        (∑ i : Fin K,
          η k * ((Z k * ((U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ *
            (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k)).trace).re) -
        2 * ((powerLinMatrix (η k) (Z k) (U k) (H k) G (W1 k) * P k).trace).re +
        η k * ((Z k * (1 + ((σ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * U k))).trace).re := by
    rw [re_trace_mul_userMseMatrix H G W1 P Z U σ k (hZ k)]
    have hB : ((powerLinMatrix (η k) (Z k) (U k) (H k) G (W1 k) * P k).trace).re =
        η k * ((Z k * ((U k)ᴴ * H k * G * W1 k * P k)).trace).re := by
      rw [powerLinMatrix_def]
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_assoc]
    rw [hB, mul_add, mul_sub, Finset.mul_sum]
    ring
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm, powerSubproblemObj_def]
  simp_rw [powerSubproblemTerm_def, powerQuadMatrixUser_def]
  rw [Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  congr 1
  rw [Matrix.trace_mul_comm (Z k) _,
    show (U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k * Z k =
      ((U k)ᴴ * H k * G * W1 i * P i) * ((P i)ᴴ * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k * Z k) by
      simp [Matrix.mul_assoc],
    Matrix.trace_mul_comm ((U k)ᴴ * H k * G * W1 i * P i) _]
  simp [Matrix.mul_assoc]

/-- Decomposition of the weighted WMMSE objective `weightedWmmseObj` as a $\mathbf{P}$-independent
constant minus `powerSubproblemObj`. -/
theorem weightedWmmseObj_eq_const_sub_powerSubproblemObj {K M N : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (σ : ℝ) (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (hZ : ∀ k, (Z k).IsHermitian) :
    weightedWmmseObj η H G W1 P σ Z U =
      (∑ k : Fin K, η k * (Real.log ((Z k).det).re + (M : ℝ) -
        ((Z k * (1 + ((σ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * U k))).trace).re)) -
      powerSubproblemObj (fun i ↦ powerQuadMatrixUser η Z U H G (W1 i))
        (fun i ↦ powerLinMatrix (η i) (Z i) (U i) (H i) G (W1 i)) P := by
  have htr : (∑ k : Fin K, η k * ((Z k * userMseMatrix H G W1 P σ U k).trace).re) =
      powerSubproblemObj (fun i ↦ powerQuadMatrixUser η Z U H G (W1 i))
        (fun i ↦ powerLinMatrix (η i) (Z i) (U i) (H i) G (W1 i)) P +
      ∑ k : Fin K, η k * ((Z k * (1 + ((σ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * U k))).trace).re :=
    weightedMseTrace_eq_powerSubproblemObj_add_const η σ Z U P H G W1 hZ
  have hwmmse : weightedWmmseObj η H G W1 P σ Z U =
      (∑ k : Fin K, η k * (Real.log ((Z k).det).re + (M : ℝ))) -
        ∑ k : Fin K, η k * ((Z k * userMseMatrix H G W1 P σ U k).trace).re := by
    rw [weightedWmmseObj_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [userWmmseObj_def, wmmseUserObjFromCov_def, ← userMseMatrix_def]
    ring
  rw [hwmmse, htr]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Maximizing `weightedWmmseObj` over transmit power allocations $\mathbf{P} \in S$ is
equivalent to minimizing `powerSubproblemObj` over $S$. -/
theorem isMaxOn_weightedWmmseObj_P_iff_isMinOn_powerSubproblemObj {K M N : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ : ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (hZ : ∀ k, (Z k).IsHermitian)
    (S : Set (Fin K → Matrix (Fin M) (Fin M) ℂ))
    (P_star : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    IsMaxOn (fun P ↦ weightedWmmseObj η H G W1 P σ Z U) S P_star ↔
      IsMinOn (powerSubproblemObj (fun i ↦ powerQuadMatrixUser η Z U H G (W1 i))
        (fun i ↦ powerLinMatrix (η i) (Z i) (U i) (H i) G (W1 i))) S P_star := by
  constructor <;> intro h P hP <;> have h' := h hP <;> simp only [Set.mem_ofPred_eq] at h' ⊢
  · rw [weightedWmmseObj_eq_const_sub_powerSubproblemObj η H G W1 P σ Z U hZ,
      weightedWmmseObj_eq_const_sub_powerSubproblemObj η H G W1 P_star σ Z U hZ] at h'
    linarith
  · rw [weightedWmmseObj_eq_const_sub_powerSubproblemObj η H G W1 P σ Z U hZ,
      weightedWmmseObj_eq_const_sub_powerSubproblemObj η H G W1 P_star σ Z U hZ]
    linarith

/-! ### Phase-Shift Optimization Subproblem $(\mathcal{P}2.2)$ -/

/-- Left quadratic matrix $\mathbf{C}_k = \eta_k \mathbf{H}_k^{\mathsf{H}} \mathbf{U}_k
\mathbf{Z}_k \mathbf{U}_k^{\mathsf{H}} \mathbf{H}_k$ in the phase-shift subproblem. -/
def phaseQuadLeftMatrix {M N : ℕ} (η_k : ℝ) (H_k : Matrix (Fin M) (Fin N) ℂ)
    (U_k Z_k : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (η_k : ℂ) • (H_kᴴ * U_k * Z_k * U_kᴴ * H_k)

/-- Definitional equation for `phaseQuadLeftMatrix`. -/
theorem phaseQuadLeftMatrix_def {M N : ℕ} (η_k : ℝ) (H_k : Matrix (Fin M) (Fin N) ℂ)
    (U_k Z_k : Matrix (Fin M) (Fin M) ℂ) :
    phaseQuadLeftMatrix η_k H_k U_k Z_k =
      (η_k : ℂ) • (H_kᴴ * U_k * Z_k * U_kᴴ * H_k) := by rfl

/-- Entrywise evaluation of `phaseQuadLeftMatrix`. -/
@[simp, grind =]
theorem phaseQuadLeftMatrix_apply {M N : ℕ} (η_k : ℝ) (H_k : Matrix (Fin M) (Fin N) ℂ)
    (U_k Z_k : Matrix (Fin M) (Fin M) ℂ) (r c : Fin N) :
    phaseQuadLeftMatrix η_k H_k U_k Z_k r c =
      (η_k : ℂ) * (H_kᴴ * U_k * Z_k * U_kᴴ * H_k) r c := by rfl

/-- Positive semidefiniteness of `phaseQuadLeftMatrix` whenever $\eta_k \ge 0$ and
$\mathbf{Z}_k \succeq \mathbf{0}$. -/
theorem posSemidef_phaseQuadLeftMatrix {M N : ℕ} (η_k : ℝ)
    (H_k : Matrix (Fin M) (Fin N) ℂ) (U_k Z_k : Matrix (Fin M) (Fin M) ℂ)
    (hη : 0 ≤ η_k) (hZ : Z_k.PosSemidef) :
    (phaseQuadLeftMatrix η_k H_k U_k Z_k).PosSemidef := by
  rw [phaseQuadLeftMatrix_def]
  have h1 : H_kᴴ * U_k * Z_k * U_kᴴ * H_k = (U_kᴴ * H_k)ᴴ * Z_k * (U_kᴴ * H_k) := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1]
  exact (hZ.conjTranspose_mul_mul_same _).smul (Complex.zero_le_real.mpr hη)

/-- Hermitian property of `phaseQuadLeftMatrix` whenever $\mathbf{Z}_k$ is Hermitian. -/
theorem isHermitian_phaseQuadLeftMatrix {M N : ℕ} (η_k : ℝ)
    (H_k : Matrix (Fin M) (Fin N) ℂ) (U_k Z_k : Matrix (Fin M) (Fin M) ℂ)
    (hZ : Z_k.IsHermitian) : (phaseQuadLeftMatrix η_k H_k U_k Z_k).IsHermitian := by
  rw [phaseQuadLeftMatrix_def]
  have h1 : H_kᴴ * U_k * Z_k * U_kᴴ * H_k = (U_kᴴ * H_k)ᴴ * Z_k * (U_kᴴ * H_k) := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1]
  exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
    (Matrix.isHermitian_conjTranspose_mul_mul (U_kᴴ * H_k) hZ)

/-- Right quadratic transmit covariance matrix
$\mathbf{D} = \sum_{i=1}^K \mathbf{W}_i^1 \mathbf{P}_i \mathbf{P}_i^{\mathsf{H}}
(\mathbf{W}_i^1)^{\mathsf{H}}$ in the phase-shift optimization subproblem. -/
def phaseQuadRightMatrix {K M N : ℕ} (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i : Fin K, (W1 i) * (P i) * (P i)ᴴ * (W1 i)ᴴ

/-- Definitional equation for `phaseQuadRightMatrix`. -/
theorem phaseQuadRightMatrix_def {K M N : ℕ} (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    phaseQuadRightMatrix W1 P = ∑ i : Fin K, (W1 i) * (P i) * (P i)ᴴ * (W1 i)ᴴ := by rfl

/-- Entrywise evaluation of `phaseQuadRightMatrix`. -/
@[simp, grind =]
theorem phaseQuadRightMatrix_apply {K M N : ℕ} (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (r c : Fin N) :
    phaseQuadRightMatrix W1 P r c =
      ∑ i : Fin K, ((W1 i) * (P i) * (P i)ᴴ * (W1 i)ᴴ) r c := by
  simp [phaseQuadRightMatrix_def, Matrix.sum_apply]

/-- Positive semidefiniteness of `phaseQuadRightMatrix`. -/
theorem posSemidef_phaseQuadRightMatrix {K M N : ℕ}
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    (phaseQuadRightMatrix W1 P).PosSemidef := by
  rw [phaseQuadRightMatrix_def]
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  have h1 : (W1 i) * (P i) * (P i)ᴴ * (W1 i)ᴴ = ((W1 i) * (P i)) * ((W1 i) * (P i))ᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1]
  exact Matrix.posSemidef_self_mul_conjTranspose ((W1 i) * (P i))

/-- Hermitian property of `phaseQuadRightMatrix`. -/
theorem isHermitian_phaseQuadRightMatrix {K M N : ℕ}
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    (phaseQuadRightMatrix W1 P).IsHermitian :=
  (posSemidef_phaseQuadRightMatrix W1 P).isHermitian

/-- Linear coefficient matrix $\mathbf{E}_k = \eta_k \mathbf{W}_k^1 \mathbf{P}_k \mathbf{Z}_k
\mathbf{U}_k^{\mathsf{H}} \mathbf{H}_k$ in the phase-shift optimization subproblem. -/
def phaseLinMatrix {M N : ℕ} (η_k : ℝ) (W1_k : Matrix (Fin N) (Fin M) ℂ)
    (P_k Z_k U_k : Matrix (Fin M) (Fin M) ℂ) (H_k : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (η_k : ℂ) • (W1_k * P_k * Z_k * U_kᴴ * H_k)

/-- Definitional equation for `phaseLinMatrix`. -/
theorem phaseLinMatrix_def {M N : ℕ} (η_k : ℝ) (W1_k : Matrix (Fin N) (Fin M) ℂ)
    (P_k Z_k U_k : Matrix (Fin M) (Fin M) ℂ) (H_k : Matrix (Fin M) (Fin N) ℂ) :
    phaseLinMatrix η_k W1_k P_k Z_k U_k H_k =
      (η_k : ℂ) • (W1_k * P_k * Z_k * U_kᴴ * H_k) := by rfl

/-- Entrywise evaluation of `phaseLinMatrix`. -/
@[simp, grind =]
theorem phaseLinMatrix_apply {M N : ℕ} (η_k : ℝ) (W1_k : Matrix (Fin N) (Fin M) ℂ)
    (P_k Z_k U_k : Matrix (Fin M) (Fin M) ℂ) (H_k : Matrix (Fin M) (Fin N) ℂ)
    (r c : Fin N) :
    phaseLinMatrix η_k W1_k P_k Z_k U_k H_k r c =
      (η_k : ℂ) * (W1_k * P_k * Z_k * U_kᴴ * H_k) r c := by rfl

/-- Per-user phase-shift optimization objective
$g_i(\mathbf{G}) = \mathrm{Re}\,\mathrm{tr}(\mathbf{G}^{\mathsf{H}} \mathbf{C}_i \mathbf{G}
\mathbf{D}) - 2\,\mathrm{Re}\,\mathrm{tr}(\mathbf{E}_i \mathbf{G})$. -/
def phaseSubproblemUserObj {N : ℕ} (C_i D E_i G : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ((Gᴴ * C_i * G * D).trace).re - 2 * ((E_i * G).trace).re

/-- Definitional equation for `phaseSubproblemUserObj`. -/
@[simp, grind =]
theorem phaseSubproblemUserObj_def {N : ℕ} (C_i D E_i G : Matrix (Fin N) (Fin N) ℂ) :
    phaseSubproblemUserObj C_i D E_i G =
      ((Gᴴ * C_i * G * D).trace).re - 2 * ((E_i * G).trace).re := by rfl

/-- Total multi-user phase-shift optimization objective
$\sum_{k=1}^K \left(\mathrm{Re}\,\mathrm{tr}(\mathbf{G}^{\mathsf{H}} \mathbf{C}_k \mathbf{G}
\mathbf{D}) - 2\,\mathrm{Re}\,\mathrm{tr}(\mathbf{E}_k \mathbf{G})\right)$. -/
def phaseSubproblemSumObj {K N : ℕ} (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (E : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ k : Fin K, phaseSubproblemUserObj (C k) D (E k) G

/-- Definitional equation for `phaseSubproblemSumObj`. -/
@[simp, grind =]
theorem phaseSubproblemSumObj_def {K N : ℕ} (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (E : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) :
    phaseSubproblemSumObj C D E G = ∑ k : Fin K, phaseSubproblemUserObj (C k) D (E k) G := by rfl

/-- Direct exact algebraic reduction of the weighted MSE trace
$\sum_{k=1}^K \eta_k \mathrm{Re}\,\mathrm{tr}(\mathbf{Z}_k \mathbf{E}_k)$ on `userMseMatrix`
to the sum of per-user phase-shift objectives `phaseSubproblemUserObj` plus the
$\mathbf{G}$-independent constant term $\sum_{k=1}^K \eta_k
\mathrm{Re}\,\mathrm{tr}(\mathbf{Z}_k (\mathbf{I}_M + \sigma^2 \mathbf{U}_k^{\mathsf{H}}
\mathbf{U}_k))$. -/
theorem weightedMseTrace_eq_sum_phaseSubproblemUserObj_add_const {K M N : ℕ}
    (η : Fin K → ℝ) (σ : ℝ) (Z U P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (hZ : ∀ k, (Z k).IsHermitian) :
    (∑ k : Fin K, η k * ((Z k * userMseMatrix H G W1 P σ U k).trace).re) =
      (∑ k : Fin K,
        phaseSubproblemUserObj (phaseQuadLeftMatrix (η k) (H k) (U k) (Z k))
          (phaseQuadRightMatrix W1 P) (phaseLinMatrix (η k) (W1 k) (P k) (Z k) (U k) (H k)) G) +
      ∑ k : Fin K, η k * ((Z k * (1 + ((σ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * U k))).trace).re := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [re_trace_mul_userMseMatrix H G W1 P Z U σ k (hZ k)]
  rw [phaseSubproblemUserObj_def, phaseQuadLeftMatrix_def, phaseQuadRightMatrix_def,
    phaseLinMatrix_def]
  have hQ : ((Gᴴ * ((η k : ℂ) • ((H k)ᴴ * U k * Z k * (U k)ᴴ * H k)) * G *
        (∑ i : Fin K, W1 i * P i * (P i)ᴴ * (W1 i)ᴴ)).trace).re =
      ∑ i : Fin K,
        η k * ((Z k * ((U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ *
          (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k)).trace).re := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.trace_smul,
      Matrix.trace_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    congr 1
    rw [show Gᴴ * ((H k)ᴴ * U k * Z k * (U k)ᴴ * H k) * G *
          (W1 i * P i * (P i)ᴴ * (W1 i)ᴴ) =
        (Gᴴ * (H k)ᴴ * U k) *
          (Z k * ((U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ * (W1 i)ᴴ)) by simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm (Gᴴ * (H k)ᴴ * U k) _]
    simp [Matrix.mul_assoc]
  have hL : ((((η k : ℂ) • (W1 k * P k * Z k * (U k)ᴴ * H k)) * G).trace).re =
      η k * ((Z k * ((U k)ᴴ * H k * G * W1 k * P k)).trace).re := by
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    congr 1
    rw [show W1 k * P k * Z k * (U k)ᴴ * H k * G =
          (W1 k * P k) * (Z k * ((U k)ᴴ * H k * G)) by simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm (W1 k * P k) _]
    simp [Matrix.mul_assoc]
  rw [hQ, hL, mul_add, mul_sub, Finset.mul_sum]
  ring

/-- Decomposition of the weighted WMMSE objective `weightedWmmseObj` as a $\mathbf{G}$-independent
constant minus `phaseSubproblemSumObj`. -/
theorem weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj {K M N : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (σ : ℝ) (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (hZ : ∀ k, (Z k).IsHermitian) :
    weightedWmmseObj η H G W1 P σ Z U =
      (∑ k : Fin K, η k * (Real.log ((Z k).det).re + (M : ℝ) -
        ((Z k * (1 + ((σ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * U k))).trace).re)) -
      phaseSubproblemSumObj (fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U k) (Z k))
        (phaseQuadRightMatrix W1 P)
        (fun k ↦ phaseLinMatrix (η k) (W1 k) (P k) (Z k) (U k) (H k)) G := by
  have htr : (∑ k : Fin K, η k * ((Z k * userMseMatrix H G W1 P σ U k).trace).re) =
      phaseSubproblemSumObj (fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U k) (Z k))
        (phaseQuadRightMatrix W1 P)
        (fun k ↦ phaseLinMatrix (η k) (W1 k) (P k) (Z k) (U k) (H k)) G +
      ∑ k : Fin K, η k * ((Z k * (1 + ((σ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * U k))).trace).re := by
    rw [phaseSubproblemSumObj_def]
    exact weightedMseTrace_eq_sum_phaseSubproblemUserObj_add_const η σ Z U P H G W1 hZ
  have hwmmse : weightedWmmseObj η H G W1 P σ Z U =
      (∑ k : Fin K, η k * (Real.log ((Z k).det).re + (M : ℝ))) -
        ∑ k : Fin K, η k * ((Z k * userMseMatrix H G W1 P σ U k).trace).re := by
    rw [weightedWmmseObj_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [userWmmseObj_def, wmmseUserObjFromCov_def, ← userMseMatrix_def]
    ring
  rw [hwmmse, htr]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Maximizing `weightedWmmseObj` over SIM wave-domain transfer matrices $\mathbf{G} \in S$ is
equivalent to minimizing `phaseSubproblemSumObj` over $S$. -/
theorem isMaxOn_weightedWmmseObj_G_iff_isMinOn_phaseSubproblemSumObj {K M N : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (σ : ℝ) (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (hZ : ∀ k, (Z k).IsHermitian)
    (S : Set (Matrix (Fin N) (Fin N) ℂ)) (G_star : Matrix (Fin N) (Fin N) ℂ) :
    IsMaxOn (fun G ↦ weightedWmmseObj η H G W1 P σ Z U) S G_star ↔
      IsMinOn (phaseSubproblemSumObj (fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U k) (Z k))
        (phaseQuadRightMatrix W1 P)
        (fun k ↦ phaseLinMatrix (η k) (W1 k) (P k) (Z k) (U k) (H k))) S G_star := by
  constructor <;> intro h G hG <;> have h' := h hG <;> simp only [Set.mem_ofPred_eq] at h' ⊢
  · rw [weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj η H G W1 P σ Z U hZ,
      weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj η H G_star W1 P σ Z U hZ] at h'
    linarith
  · rw [weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj η H G W1 P σ Z U hZ,
      weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj η H G_star W1 P σ Z U hZ]
    linarith

end Papers.arxiv_2408_01684
