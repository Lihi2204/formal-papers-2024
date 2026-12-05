module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Bagheri Bardi, Taher Yazdanpanah, Milos
   Dakovic, Ljubisa Stankovic, "Graph Fourier Transform Enhancement through Envelope
   Extensions", arXiv:2407.19934 (v1), https://arxiv.org/abs/2407.19934. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.End.Cyclic
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2407_19934.Defs

import PaperLib.LinearAlgebra.Matrix.CirculantDFT
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# GFT Framework, Cayley Digraph Diagonalization, and Convolution Theorem

Formalization of Sections I.A, I.B, II.A (Theorem `admissible_cayley`), II.C (DSP convolution
theorem and Theorem `con-thm`), and the Appendix Cayley diagonalization (noting the Appendix
sign discrepancy) from *Graph Fourier Transform Enhancement through Envelope Extensions*
(`arXiv:2407.19934v1`) inside `namespace Papers.arxiv_2407_19934` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Section I.A (`Framework`)**:
  `mulVec_eq_sum_smul_col`, `signal_eq_sum_col`, `gftMatrix_mulVec_eq_iff`,
  `signal_eq_sum_col_iff`, `gftMatrix_units_coe`, `gftMatrix_inv_of_isUnit`,
  `adjMatrix_eq_gft_inv_mul_diagonal_mul_gft`, `isShiftInvariantFilter_iff_exists_systemMatrix`,
  `isShiftInvariantFilter_iff_exists_systemMatrix_of_minpoly_eq_charpoly`,
  `minpoly_eq_charpoly_of_eigendecomp_injective`, `IsAdmissibleDigraph.minpoly_eq_charpoly`,
  `isShiftInvariantFilter_iff_exists_systemMatrix_of_isAdmissible`.
- **Section I.B (`ClassicalDSP`)**:
  `lineShiftMatrix_eq_adjMatrix`, `lineShiftMatrix_pow_eq_zero`, `isNilpotent_lineShiftMatrix`,
  `det_lineShiftMatrix_eq_zero`, `not_isUnit_lineShiftMatrix`,
  `not_isNonsingularDigraph_lineDigraph`, `not_isAdmissibleDigraph_lineDigraph`,
  `normDFT_mem_unitaryGroup`, `invNormDFT_mem_unitaryGroup`, `normDFT_mul_invNormDFT`,
  `invNormDFT_mul_normDFT`, `isUnit_normDFT`, `isUnit_invNormDFT`, `inv_normDFT`,
  `inv_invNormDFT`, `gftMatrix_invNormDFT`, `gftMatrix_normDFT`,
  `cyclicBackwardShiftMatrix_eq_conj`, `cyclicBackwardShiftMatrix_eq_conj_inv`,
  `cyclicBackwardShiftMatrix_eq_weightedCyclic_one`,
  `lineDigraph_le_cayleyDigraphZMod_singleton`,
  `cyclicBackwardShiftMatrix_eq_cayleyAdjMatrix_singleton`, `isAdmissibleDigraph_cayley_singleton`,
  `isAdmissibleExtension_lineDigraph_cayley_singleton`.
- **Theorem `admissible_cayley` & Appendix (`AdmissibleCayley`)**:
  `cyclicBackwardShiftMatrix_pow_apply`, `cayleyAdjMatrix_eq_sum_pow`,
  `cayleyAdjMatrix_eq_eigendecomp`, `cayleyAdjMatrix_eq_eigendecomp_inv`,
  `isNonsingularDigraph_cayleyDigraphZMod_iff`, `isAdmissibleDigraph_cayleyDigraphZMod_iff`,
  `isAdmissibleDigraph_cayleyDigraphZMod_of`, `invNormDFT_mul_neg_cyclicEig_mul_normDFT`,
  `cayley_appendix_sign_discrepancy`.
- **Section II.C (`ConvolutionTheory`)**:
  `dspCyclicConv_comm`, `dspCyclicConv_add_left`, `dspCyclicConv_add_right`,
  `dspCyclicConv_smul_left`, `dspCyclicConv_smul_right`, `normDFT_mulVec_dspCyclicConv`,
  `dspCyclicConv_assoc`, `systemMatrix_cyclicBackwardShift_eq_dspCyclicConv`,
  `isConvolutionProduct_cyclicBackwardShift`, `admissibleRepSignal`,
  `admissibleRepSignal_eq_gft_inv_mulVec`, `admissibleRepSignal_eq_mulVec_eigvals`,
  `gftMatrix_mulVec_admissibleRepSignal`, `admissibleRepPoly`, `eval_admissibleRepPoly`,
  `lagrange_reconstruct_signal`, `admissibleRepSignal_eq_iff`,
  `lagrange_reconstruct_signal_unique`, `admissibleConv`, `admissibleRepSignal_mul_repPoly`,
  `admissibleConv_comm`, `admissibleConv_assoc`, `admissibleConv_add_left`,
  `admissibleConv_add_right`, `admissibleConv_smul_left`, `admissibleConv_smul_right`,
  `admissibleConv_sum_sum`, `gftMatrix_mulVec_admissibleConv`,
  `systemMatrix_mulVec_eq_admissibleConv`, `isConvolutionProduct_admissibleConv`,
  `exists_isConvolutionProduct_of_isAdmissibleDigraph`.

## Source correspondence

- `Invertibility.tex`:
  - Section I.A (L131–L175): signal representation, Sandryhaila–Moura Theorem 1, admissibility.
  - Section I.B (L182–L234) & `fig1.png`, `fig2.png`: `lineDigraph`, `lineShiftMatrix`,
    `cyclicBackwardShiftMatrix`, `normDFT`, `invNormDFT`, embedding into `Cay(ℤ_N, {1})`.
  - Theorem `\label{admissible_cayley}` (L296–L303) & Appendix (L922–L950): Cayley adjacency
    powers, DFT diagonalization, nonsingularity/admissibility characterizations, and L941 sign
    discrepancy witness at `N = 3`.
  - Section II.C (L542–L617): classical DSP convolution theorem, Theorem `\label{con-thm}`,
    Lagrange-interpolating representer polynomial, and Remark (L612–L617).

## Formalization Notes

- Appendix L941 writes `D = diag(1, exp(-2πi/N), ..., exp(-2πi(N-1)/N))` in `C = 𝔉⁻¹ * D * 𝔉`
  (contrasting with `+2πi/N` in Eq. (218)/(301)); this produces `Cᵀ` rather than `C`, witnessed at
  `N = 3` in `cayley_appendix_sign_discrepancy`.
-/

open scoped BigOperators Matrix

public section

namespace Papers.arxiv_2407_19934

/-! ### Section I.A: Signal Representation and Shift-Invariant Filters -/

section Framework

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma aeval_diagonal {K : Type*} [Field K] (d : V → K) (h : Polynomial K) :
    Polynomial.aeval (Matrix.diagonal d) h =
      Matrix.diagonal (fun i : V ↦ Polynomial.eval (d i) h) := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, Matrix.diagonal_add]
    ext i j
    by_cases hij : i = j <;> simp [hij, Polynomial.eval_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.diagonal_pow, ← Matrix.diagonal_smul]
    ext i j
    by_cases hij : i = j <;> simp [hij, Polynomial.eval_monomial]

private lemma units_conj_pow {R : Type*} [CommRing R] (U : (Matrix V V R)ˣ)
    (B : Matrix V V R) (n : ℕ) :
    ((U : Matrix V V R) * B * (↑U⁻¹ : Matrix V V R)) ^ n =
      (U : Matrix V V R) * B ^ n * (↑U⁻¹ : Matrix V V R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      (U : Matrix V V R) * B ^ n * (↑U⁻¹ : Matrix V V R) *
          ((U : Matrix V V R) * B * (↑U⁻¹ : Matrix V V R)) =
        (U : Matrix V V R) * B ^ n *
          ((↑U⁻¹ : Matrix V V R) * (U : Matrix V V R)) * B * (↑U⁻¹ : Matrix V V R) := by
        simp only [Matrix.mul_assoc]
      _ = (U : Matrix V V R) * (B ^ n * B) * (↑U⁻¹ : Matrix V V R) := by
        simp [Matrix.mul_assoc]

private lemma aeval_units_conj {K : Type*} [Field K] (U : (Matrix V V K)ˣ)
    (B : Matrix V V K) (h : Polynomial K) :
    Polynomial.aeval ((U : Matrix V V K) * B * (↑U⁻¹ : Matrix V V K)) h =
      (U : Matrix V V K) * Polynomial.aeval B h * (↑U⁻¹ : Matrix V V K) := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, map_add, Matrix.mul_add, Matrix.add_mul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, units_conj_pow,
      Matrix.mul_smul, Matrix.smul_mul]

private noncomputable def unitsLinearEquiv {K : Type*} [Field K] (U : (Matrix V V K)ˣ) :
    (V → K) ≃ₗ[K] (V → K) :=
  LinearEquiv.ofLinearMap (U : Matrix V V K).mulVecLin (↑U⁻¹ : Matrix V V K).mulVecLin
    (by rw [← Matrix.mulVecLin_mul, Units.mul_inv, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, Units.inv_mul, Matrix.mulVecLin_one])

private lemma unitsLinearEquiv_conj_toLin' {K : Type*} [Field K] (U : (Matrix V V K)ˣ)
    (B : Matrix V V K) :
    (unitsLinearEquiv U).conj (Matrix.toLin' B) =
      Matrix.toLin' ((U : Matrix V V K) * B * (↑U⁻¹ : Matrix V V K)) := by
  ext x i
  simp [unitsLinearEquiv, LinearEquiv.conj_apply, Matrix.mulVec_mulVec]

private lemma toLinAlgEquiv'_eq_toLin' (M : Matrix V V ℂ) :
    (Matrix.toLinAlgEquiv' M : (V → ℂ) →ₗ[ℂ] (V → ℂ)) = Matrix.toLin' M := by
  ext v
  simp [Matrix.toLinAlgEquiv'_apply]

omit [DecidableEq V] in
/-- Expanding `Vmat *ᵥ y` as the linear combination `∑ k, y k • Vmat.col k` (Eq. (136)). -/
theorem mulVec_eq_sum_smul_col (Vmat : Matrix V V ℂ) (y : V → ℂ) :
    Vmat *ᵥ y = ∑ k : V, y k • Vmat.col k := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.col_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Signal reconstruction in the basis of columns of `Vmat` (Eq. (136), (142)): if
`y = gftMatrix Vmat *ᵥ s` and `IsUnit Vmat`, then `s = ∑ k, y k • Vmat.col k`. -/
theorem signal_eq_sum_col {Vmat : Matrix V V ℂ} (hV : IsUnit Vmat) (s y : V → ℂ)
    (hy : y = gftMatrix Vmat *ᵥ s) :
    s = ∑ k : V, y k • Vmat.col k := by
  rw [← mulVec_eq_sum_smul_col, hy, Matrix.mulVec_mulVec, mul_gftMatrix_of_isUnit hV,
    Matrix.one_mulVec]

/-- Equivalence between `y = F *ᵥ s` and `s = V *ᵥ y` when `V` is invertible and `F = V⁻¹`. -/
theorem gftMatrix_mulVec_eq_iff {Vmat : Matrix V V ℂ} (hV : IsUnit Vmat) (s y : V → ℂ) :
    y = gftMatrix Vmat *ᵥ s ↔ s = Vmat *ᵥ y := by
  constructor
  · intro hy
    rw [hy, Matrix.mulVec_mulVec, mul_gftMatrix_of_isUnit hV, Matrix.one_mulVec]
  · intro hs
    rw [hs, Matrix.mulVec_mulVec, gftMatrix_mul_of_isUnit hV, Matrix.one_mulVec]

/-- Equivalence between GFT coordinates `y = gftMatrix Vmat *ᵥ s` and the column expansion
`s = ∑ k, y k • Vmat.col k` (Eq. (136)/(142)). -/
theorem signal_eq_sum_col_iff {Vmat : Matrix V V ℂ} (hV : IsUnit Vmat) (s y : V → ℂ) :
    y = gftMatrix Vmat *ᵥ s ↔ s = ∑ k : V, y k • Vmat.col k := by
  rw [← mulVec_eq_sum_smul_col, gftMatrix_mulVec_eq_iff hV]

/-- For a matrix unit `Vmat : (Matrix V V ℂ)ˣ`, `gftMatrix Vmat` coincides with `↑Vmat⁻¹`. -/
theorem gftMatrix_units_coe (Vmat : (Matrix V V ℂ)ˣ) :
    gftMatrix (Vmat : Matrix V V ℂ) = (↑Vmat⁻¹ : Matrix V V ℂ) := by
  rw [gftMatrix_def]
  exact Matrix.inv_eq_left_inv Vmat.inv_mul

/-- When `IsUnit Vmat`, `(gftMatrix Vmat)⁻¹ = Vmat`. -/
@[simp]
theorem gftMatrix_inv_of_isUnit {Vmat : Matrix V V ℂ} (hV : IsUnit Vmat) :
    (gftMatrix Vmat)⁻¹ = Vmat :=
  Matrix.inv_eq_right_inv (gftMatrix_mul_of_isUnit hV)

/-- Writing `A = V * D * V⁻¹` in GFT form `A = F⁻¹ * D * F` with `F = gftMatrix V`. -/
theorem adjMatrix_eq_gft_inv_mul_diagonal_mul_gft {Vmat : (Matrix V V ℂ)ˣ}
    {A : Matrix V V ℂ} {d : V → ℂ}
    (hA : A = (Vmat : Matrix V V ℂ) * Matrix.diagonal d * (↑Vmat⁻¹ : Matrix V V ℂ)) :
    A = (gftMatrix (Vmat : Matrix V V ℂ))⁻¹ * Matrix.diagonal d *
      gftMatrix (Vmat : Matrix V V ℂ) := by
  rw [gftMatrix_inv_of_isUnit Vmat.isUnit, gftMatrix_units_coe, hA]

/-- **Sandryhaila–Moura Theorem 1** (operator form, L172–L175): when `minpoly ℂ (Matrix.toLin' A) =
(Matrix.toLin' A).charpoly`, a filter `H` is shift-invariant (`H * A = A * H`) if and only if
`H = systemMatrix A h` for some polynomial `h : Polynomial ℂ`. -/
theorem isShiftInvariantFilter_iff_exists_systemMatrix {A H : Matrix V V ℂ}
    (hmin : minpoly ℂ (Matrix.toLin' A) = (Matrix.toLin' A).charpoly) :
    IsShiftInvariantFilter A H ↔ ∃ h : Polynomial ℂ, H = systemMatrix A h := by
  let f : Module.End ℂ (V → ℂ) := Matrix.toLinAlgEquiv' A
  have hf_eq : f = Matrix.toLin' A := toLinAlgEquiv'_eq_toLin' A
  have hf_min : minpoly ℂ f = f.charpoly := by simpa [hf_eq] using hmin
  have hcyc : Module.End.IsCyclicEnd f :=
    Module.End.isCyclicEnd_iff_minpoly_eq_charpoly.mpr hf_min
  have hcomm : IsShiftInvariantFilter A H ↔ Commute f (Matrix.toLinAlgEquiv' H) := by
    rw [isShiftInvariantFilter_iff]
    constructor
    · intro hHA
      change Matrix.toLinAlgEquiv' A * Matrix.toLinAlgEquiv' H =
        Matrix.toLinAlgEquiv' H * Matrix.toLinAlgEquiv' A
      rw [← map_mul, ← map_mul, hHA]
    · intro hcomm
      have hmul : Matrix.toLinAlgEquiv' (H * A) = Matrix.toLinAlgEquiv' (A * H) := by
        rw [map_mul, map_mul]
        exact hcomm.symm
      exact Matrix.toLinAlgEquiv'.injective hmul
  rw [hcomm, hcyc.commute_iff_mem_adjoin, Algebra.adjoin_singleton_eq_range_aeval]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, ?_⟩
    have hh' : Polynomial.aeval (Matrix.toLinAlgEquiv' A) h = Matrix.toLinAlgEquiv' H := hh
    rw [Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (n := V) (R := ℂ)) A h] at hh'
    exact (Matrix.toLinAlgEquiv'.injective hh').symm.trans (systemMatrix_def A h).symm
  · rintro ⟨h, rfl⟩
    refine ⟨h, ?_⟩
    change Polynomial.aeval (Matrix.toLinAlgEquiv' A) h = Matrix.toLinAlgEquiv' (systemMatrix A h)
    rw [systemMatrix_def,
      Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (n := V) (R := ℂ)) A h]

/-- **Sandryhaila–Moura Theorem 1** (matrix form, L172–L175): when `minpoly ℂ A = A.charpoly`,
`IsShiftInvariantFilter A H ↔ ∃ h : Polynomial ℂ, H = systemMatrix A h`. -/
theorem isShiftInvariantFilter_iff_exists_systemMatrix_of_minpoly_eq_charpoly {A H : Matrix V V ℂ}
    (hmin : minpoly ℂ A = A.charpoly) :
    IsShiftInvariantFilter A H ↔ ∃ h : Polynomial ℂ, H = systemMatrix A h := by
  apply isShiftInvariantFilter_iff_exists_systemMatrix
  rw [Matrix.minpoly_toLin', Matrix.charpoly_toLin', hmin]

/-- Any similarity-diagonalizable matrix `A = V * diagonal d * V⁻¹` with pairwise distinct
eigenvalues `d` satisfies `minpoly ℂ A = A.charpoly`. -/
theorem minpoly_eq_charpoly_of_eigendecomp_injective {A : Matrix V V ℂ}
    {Vmat : (Matrix V V ℂ)ˣ} {d : V → ℂ}
    (hA : A = (Vmat : Matrix V V ℂ) * Matrix.diagonal d * (↑Vmat⁻¹ : Matrix V V ℂ))
    (hd : Function.Injective d) :
    minpoly ℂ A = A.charpoly := by
  let D : Matrix V V ℂ := Matrix.diagonal d
  have hcycD : Module.End.IsCyclicVector (Matrix.toLin' D) (fun _ : V ↦ (1 : ℂ)) := by
    rw [Module.End.isCyclicVector_iff_surjective_krylovEval]
    intro y
    refine ⟨Lagrange.interpolate Finset.univ d y, ?_⟩
    rw [Module.End.krylovEval_apply, ← toLinAlgEquiv'_eq_toLin',
      Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (n := V) (R := ℂ)) D _,
      toLinAlgEquiv'_eq_toLin', Matrix.toLin'_apply, aeval_diagonal]
    ext i
    simp only [Matrix.mulVec_diagonal, mul_one,
      Lagrange.eval_interpolate_at_node y hd.injOn (Finset.mem_univ i)]
  have hcycA : Module.End.IsCyclicEnd (Matrix.toLin' A) := by
    rw [hA, ← unitsLinearEquiv_conj_toLin']
    exact (LinearEquiv.isCyclicEnd_conj_iff (unitsLinearEquiv Vmat)).mpr
      (Module.End.IsCyclicVector.isCyclicEnd hcycD)
  have hmin : minpoly ℂ (Matrix.toLin' A) = (Matrix.toLin' A).charpoly :=
    Module.End.isCyclicEnd_iff_minpoly_eq_charpoly.mp hcycA
  rwa [Matrix.minpoly_toLin', Matrix.charpoly_toLin'] at hmin

/-- Every admissible digraph `G` satisfies `minpoly ℂ (G.adjMatrix ℂ) = (G.adjMatrix ℂ).charpoly`.
-/
theorem IsAdmissibleDigraph.minpoly_eq_charpoly {G : Digraph V} (hG : IsAdmissibleDigraph G) :
    minpoly ℂ (G.adjMatrix ℂ) = (G.adjMatrix ℂ).charpoly := by
  obtain ⟨Vmat, d, hA, _, hd⟩ := isAdmissibleDigraph_iff.mp hG
  exact minpoly_eq_charpoly_of_eigendecomp_injective hA hd

/-- On an admissible digraph `G`, every shift-invariant filter is a polynomial system `h(A)`
(L172–L175). -/
theorem isShiftInvariantFilter_iff_exists_systemMatrix_of_isAdmissible {G : Digraph V}
    (hG : IsAdmissibleDigraph G) (H : Matrix V V ℂ) :
    IsShiftInvariantFilter (G.adjMatrix ℂ) H ↔
      ∃ h : Polynomial ℂ, H = systemMatrix (G.adjMatrix ℂ) h :=
  isShiftInvariantFilter_iff_exists_systemMatrix_of_minpoly_eq_charpoly hG.minpoly_eq_charpoly

end Framework

/-! ### Section I.B: Line Digraph, Cyclic Backward Shift, and Normalized DFT -/

section ClassicalDSP

private lemma sum_exp_fin_eq_ite {N : ℕ} [NeZero N] (k : ℤ) :
    ∑ r : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := hk
    have h1 (r : Fin N) :
        Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (m : ℂ)) * (r : ℂ) / (N : ℂ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * ((N : ℂ) * (m : ℂ)) * (r : ℂ) / (N : ℂ) =
          ((m * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNne]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [h1]
  · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
    have hz_pow (r : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) = z ^ r := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hz_ne_one : z ≠ 1 := fun hz1 ↦ by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hkm : (k : ℂ) / (N : ℂ) = (m : ℂ) :=
        mul_left_cancel₀ h2piI <| by linear_combination hm
      exact hk ⟨m, by exact_mod_cast (show (k : ℂ) = (N : ℂ) * (m : ℂ) by rw [← hkm]; field_simp)⟩
    have hzN : z ^ N = 1 := by
      rw [← hz_pow N, show 2 * Real.pi * Complex.I * (k : ℂ) * (N : ℂ) / (N : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hNne]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [show ∑ r : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) =
        ∑ r ∈ Finset.range N, z ^ r by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun r _ ↦ hz_pow r.1,
      geom_sum_eq hz_ne_one, hzN, sub_self, zero_div]

private lemma invNormDFT_mul_diagonal_mul_normDFT_apply {N : ℕ} (d : Fin N → ℂ)
    (a b : Fin N) :
    (invNormDFT N * Matrix.diagonal d * normDFT N) a b =
      (N : ℂ)⁻¹ * ∑ k : Fin N, d k *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a : ℂ) - (b : ℂ)) / (N : ℂ)) := by
  have hsqrt_sq : ((Real.sqrt N : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diagonal_mul, invNormDFT_apply, normDFT_apply]
  calc ((Real.sqrt N : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / (N : ℂ))) *
        (d k * ((Real.sqrt N : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) / (N : ℂ))))
      = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) * (d k *
          (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / (N : ℂ)) *
           Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) / (N : ℂ)))) := by ring
    _ = (N : ℂ)⁻¹ * (d k *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a : ℂ) - (b : ℂ)) / (N : ℂ))) := by
        rw [hsqrt_sq, ← Complex.exp_add]
        congr 3
        ring

private lemma fin_sub_eq_one_iff_zmod {N : ℕ} [NeZero N] (a b : Fin N) :
    b - a = 1 ↔ (b : ZMod N) - (a : ZMod N) = 1 := by
  have hcast : ((b - a : Fin N) : ZMod N) = (b : ZMod N) - (a : ZMod N) := by
    have hsub : (b - a : Fin N).val = (N - a.val + b.val) % N := Fin.val_sub b a
    have h1 : (b - a : Fin N).val ≡ N - a.val + b.val [MOD N] := by
      rw [hsub]
      exact Nat.mod_modEq _ N
    calc
      ((b - a : Fin N).val : ZMod N) = ((N - a.val + b.val : ℕ) : ZMod N) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
      _ = (N : ZMod N) - (a : ZMod N) + (b : ZMod N) := by
        rw [Nat.cast_add, Nat.cast_sub a.isLt.le]
      _ = (b : ZMod N) - (a : ZMod N) := by
        simp
        ring
  constructor
  · intro h
    rw [← hcast, h]
    simp
  · intro h
    apply Fin.ext
    have h1 : ((b - a : Fin N).val : ZMod N) = ((1 : ℕ) : ZMod N) := by
      simpa only [Nat.cast_one] using hcast.trans h
    have hm := (ZMod.natCast_eq_natCast_iff' (b - a).val 1 N).mp h1
    rw [Nat.mod_eq_of_lt (b - a).isLt] at hm
    rw [Fin.val_one']
    exact hm

private lemma dvd_add_one_sub_iff_sub_eq_one {N : ℕ} [NeZero N] (a b : Fin N) :
    (N : ℤ) ∣ ((a : ℤ) + 1 - (b : ℤ)) ↔ b - a = 1 := by
  rw [fin_sub_eq_one_iff_zmod, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- The backward shift matrix `lineShiftMatrix N` is the complex adjacency matrix of
`lineDigraph N` (L183–L191). -/
theorem lineShiftMatrix_eq_adjMatrix (N : ℕ) :
    lineShiftMatrix N = (lineDigraph N).adjMatrix ℂ := by
  classical
  ext i j
  simp [lineShiftMatrix_apply, Digraph.adjMatrix_apply, lineDigraph_adj]

/-- The backward shift matrix `lineShiftMatrix N` is nilpotent of index `≤ N`: `S ^ N = 0`
(L192). -/
theorem lineShiftMatrix_pow_eq_zero (N : ℕ) :
    (lineShiftMatrix N) ^ N = 0 := by
  rw [lineShiftMatrix_def]
  exact PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero N

/-- `lineShiftMatrix N` is nilpotent (L192). -/
theorem isNilpotent_lineShiftMatrix (N : ℕ) :
    IsNilpotent (lineShiftMatrix N) :=
  ⟨N, lineShiftMatrix_pow_eq_zero N⟩

/-- For `N ≥ 1`, `lineShiftMatrix N` has determinant `0`. -/
theorem det_lineShiftMatrix_eq_zero (N : ℕ) [NeZero N] :
    (lineShiftMatrix N).det = 0 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hpow : (lineShiftMatrix N).det ^ N = 0 := by
    rw [← Matrix.det_pow, lineShiftMatrix_pow_eq_zero, Matrix.det_zero]
  exact eq_zero_of_pow_eq_zero hpow

/-- For `N ≥ 1`, `lineShiftMatrix N` is not invertible. -/
theorem not_isUnit_lineShiftMatrix (N : ℕ) [NeZero N] :
    ¬ IsUnit (lineShiftMatrix N) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_lineShiftMatrix_eq_zero]
  exact not_isUnit_zero

/-- For `N ≥ 1`, `lineDigraph N` is not non-singular. -/
theorem not_isNonsingularDigraph_lineDigraph (N : ℕ) [NeZero N] :
    ¬ IsNonsingularDigraph (lineDigraph N) := by
  intro hns
  have hunit := hns.isDiagonalizable_and_isUnit.2
  rw [← lineShiftMatrix_eq_adjMatrix] at hunit
  exact not_isUnit_lineShiftMatrix N hunit

/-- For `N ≥ 1`, `lineDigraph N` is not admissible. -/
theorem not_isAdmissibleDigraph_lineDigraph (N : ℕ) [NeZero N] :
    ¬ IsAdmissibleDigraph (lineDigraph N) :=
  fun hadm ↦ not_isNonsingularDigraph_lineDigraph N hadm.isNonsingularDigraph

/-- For `N ≠ 0`, `normDFT N` belongs to the unitary group (L206–L211). -/
theorem normDFT_mem_unitaryGroup (N : ℕ) [NeZero N] :
    normDFT N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [normDFT_def]
  exact Matrix.dftMatrix_mem_unitaryGroup N

/-- For `N ≠ 0`, `invNormDFT N = (normDFT N)ᴴ` belongs to the unitary group. -/
theorem invNormDFT_mem_unitaryGroup (N : ℕ) [NeZero N] :
    invNormDFT N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [invNormDFT_def]
  exact Unitary.star_mem (Matrix.dftMatrix_mem_unitaryGroup N)

/-- `normDFT N * invNormDFT N = 1` for `N ≠ 0`. -/
@[simp]
theorem normDFT_mul_invNormDFT (N : ℕ) [NeZero N] :
    normDFT N * invNormDFT N = 1 := by
  rw [normDFT_def, invNormDFT_def]
  exact Matrix.dftMatrix_mul_conjTranspose_self N

/-- `invNormDFT N * normDFT N = 1` for `N ≠ 0`. -/
@[simp]
theorem invNormDFT_mul_normDFT (N : ℕ) [NeZero N] :
    invNormDFT N * normDFT N = 1 := by
  rw [normDFT_def, invNormDFT_def]
  exact Matrix.dftMatrix_conjTranspose_mul_self N

/-- For `N ≠ 0`, `normDFT N` is invertible. -/
theorem isUnit_normDFT (N : ℕ) [NeZero N] : IsUnit (normDFT N) :=
  ⟨⟨normDFT N, invNormDFT N, normDFT_mul_invNormDFT N, invNormDFT_mul_normDFT N⟩, rfl⟩

/-- For `N ≠ 0`, `invNormDFT N` is invertible. -/
theorem isUnit_invNormDFT (N : ℕ) [NeZero N] : IsUnit (invNormDFT N) :=
  ⟨⟨invNormDFT N, normDFT N, invNormDFT_mul_normDFT N, normDFT_mul_invNormDFT N⟩, rfl⟩

/-- `(normDFT N)⁻¹ = invNormDFT N` for `N ≠ 0`. -/
@[simp]
theorem inv_normDFT (N : ℕ) [NeZero N] : (normDFT N)⁻¹ = invNormDFT N :=
  Matrix.inv_eq_right_inv (normDFT_mul_invNormDFT N)

/-- `(invNormDFT N)⁻¹ = normDFT N` for `N ≠ 0`. -/
@[simp]
theorem inv_invNormDFT (N : ℕ) [NeZero N] : (invNormDFT N)⁻¹ = normDFT N :=
  Matrix.inv_eq_right_inv (invNormDFT_mul_normDFT N)

/-- `gftMatrix (invNormDFT N) = normDFT N` for `N ≠ 0` (Eq. (217)). -/
@[simp]
theorem gftMatrix_invNormDFT (N : ℕ) [NeZero N] :
    gftMatrix (invNormDFT N) = normDFT N := by
  rw [gftMatrix_def, inv_invNormDFT]

/-- `gftMatrix (normDFT N) = invNormDFT N` for `N ≠ 0`. -/
@[simp]
theorem gftMatrix_normDFT (N : ℕ) [NeZero N] :
    gftMatrix (normDFT N) = invNormDFT N := by
  rw [gftMatrix_def, inv_normDFT]

/-- Eigendecomposition of the cyclic backward shift matrix (Eq. (215)–(218)):
`C = invNormDFT N * cyclicEigMatrix N * normDFT N`. -/
theorem cyclicBackwardShiftMatrix_eq_conj (N : ℕ) [NeZero N] :
    cyclicBackwardShiftMatrix N = invNormDFT N * cyclicEigMatrix N * normDFT N := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext a b
  rw [cyclicBackwardShiftMatrix_apply, cyclicEigMatrix_def,
    invNormDFT_mul_diagonal_mul_normDFT_apply]
  have hsum :
      (∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a : ℂ) - (b : ℂ)) / (N : ℂ))) =
        ∑ k : Fin N, Complex.exp
          (2 * Real.pi * Complex.I * (((a : ℤ) + 1 - (b : ℤ) : ℤ) : ℂ) * (k : ℂ) / (N : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hsum, sum_exp_fin_eq_ite]
  simp only [dvd_add_one_sub_iff_sub_eq_one]
  by_cases h : b - a = 1
  · simp [h, inv_mul_cancel₀ hNne]
  · simp [h]

/-- Inverse-notation form of Eq. (215)–(218):
`C = invNormDFT N * cyclicEigMatrix N * (invNormDFT N)⁻¹`. -/
theorem cyclicBackwardShiftMatrix_eq_conj_inv (N : ℕ) [NeZero N] :
    cyclicBackwardShiftMatrix N = invNormDFT N * cyclicEigMatrix N * (invNormDFT N)⁻¹ := by
  rw [inv_invNormDFT, cyclicBackwardShiftMatrix_eq_conj]

/-- Block-form identity (Eq. (197)–(201)): `cyclicBackwardShiftMatrix N = weightedCyclicMatrix N 1`
for all `N ≥ 1`. -/
theorem cyclicBackwardShiftMatrix_eq_weightedCyclic_one (N : ℕ) [NeZero N] :
    cyclicBackwardShiftMatrix N = weightedCyclicMatrix N 1 := by
  ext i j
  rw [cyclicBackwardShiftMatrix_apply, weightedCyclicMatrix_apply]
  have hiff : j - i = 1 ↔ (j : ℕ) = (i : ℕ) + 1 ∨ ((i : ℕ) = N - 1 ∧ (j : ℕ) = 0) := by
    rw [fin_sub_eq_one_iff_zmod]
    constructor
    · intro h
      have h1 : ((j : ℕ) : ZMod N) = (((i : ℕ) + 1 : ℕ) : ZMod N) := by
        push_cast
        linear_combination h
      have hmod := (ZMod.natCast_eq_natCast_iff (j : ℕ) ((i : ℕ) + 1) N).mp h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt j.isLt] at hmod
      by_cases hi : (i : ℕ) + 1 < N
      · left
        rw [hmod, Nat.mod_eq_of_lt hi]
      · right
        have hiN : (i : ℕ) = N - 1 := by have := i.isLt; omega
        rw [hiN, show N - 1 + 1 = N by have := NeZero.pos N; omega, Nat.mod_self] at hmod
        exact ⟨hiN, hmod⟩
    · rintro (h | ⟨hi, hj⟩)
      · rw [show (j : ZMod N) = (((i : ℕ) + 1 : ℕ) : ZMod N) by rw [h]]
        push_cast
        ring
      · have hj0 : (j : ZMod N) = 0 := by rw [hj]; simp
        have hiN : (i : ZMod N) = ((N - 1 : ℕ) : ZMod N) := by rw [hi]
        have hadd : ((N - 1 : ℕ) : ZMod N) + 1 = 0 := by
          rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) from Nat.cast_one.symm, ← Nat.cast_add,
            show N - 1 + 1 = N by have := NeZero.pos N; omega, ZMod.natCast_self]
        rw [hj0, hiN]
        linear_combination -hadd
  by_cases h1 : (j : ℕ) = (i : ℕ) + 1
  · have h2 : ¬ ((i : ℕ) = N - 1 ∧ (j : ℕ) = 0) := by omega
    have hj : j - i = 1 := hiff.mpr (.inl h1)
    rw [ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc hj)),
      ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc h1)),
      ite_eq_right_iff.mpr (fun hc ↦ False.elim (h2 hc)), add_zero]
  · by_cases h2 : (i : ℕ) = N - 1 ∧ (j : ℕ) = 0
    · have hj : j - i = 1 := hiff.mpr (.inr h2)
      rw [ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc hj)),
        ite_eq_right_iff.mpr (fun hc ↦ False.elim (h1 hc)),
        ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc h2)), zero_add]
    · have hj : j - i ≠ 1 := fun hc ↦ (hiff.mp hc).elim h1 h2
      rw [ite_eq_right_iff.mpr (fun hc ↦ False.elim (hj hc)),
        ite_eq_right_iff.mpr (fun hc ↦ False.elim (h1 hc)),
        ite_eq_right_iff.mpr (fun hc ↦ False.elim (h2 hc)), add_zero]

/-- Embedding the directed line graph into the directed cycle graph (`fig1.png`, `fig2.png`,
L194–L232): `lineDigraph N ≤ cayleyDigraphZMod N {1}`. -/
theorem lineDigraph_le_cayleyDigraphZMod_singleton (N : ℕ) :
    lineDigraph N ≤ cayleyDigraphZMod N ({1} : Set (ZMod N)) := by
  intro i j hij
  rw [lineDigraph_adj] at hij
  rw [cayleyDigraphZMod_adj, Set.mem_singleton_iff]
  have hj : (j : ZMod N) = ((i : ℕ) + 1 : ℕ) := by rw [← hij]
  rw [hj, Nat.cast_add, Nat.cast_one]
  ring

/-- The cyclic backward shift matrix `C` equals the adjacency matrix of `Cay(ℤ_N, {1})`. -/
theorem cyclicBackwardShiftMatrix_eq_cayleyAdjMatrix_singleton (N : ℕ) [NeZero N] :
    cyclicBackwardShiftMatrix N = cayleyAdjMatrix N ({1} : Finset (ZMod N)) := by
  ext i j
  rw [cyclicBackwardShiftMatrix_apply, cayleyAdjMatrix_apply]
  simp only [Finset.mem_singleton, fin_sub_eq_one_iff_zmod]

private lemma complex_exp_two_pi_mul_fin_injective (N : ℕ) [NeZero N] :
    Function.Injective (fun k : Fin N ↦ Complex.exp (2 * Real.pi * Complex.I * k / N)) := by
  intro a b hab
  dsimp only at hab
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) - (b : ℤ)) / (N : ℂ)) = 1 := by
    rw [show 2 * Real.pi * Complex.I * ((a : ℤ) - (b : ℤ)) / (N : ℂ) =
        2 * Real.pi * Complex.I * a / N - 2 * Real.pi * Complex.I * b / N by
      push_cast; ring, Complex.exp_sub, hab, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiv : (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (N : ℂ) = (m : ℂ) :=
    mul_left_cancel₀ h2piI <| by push_cast at hm ⊢; linear_combination hm
  have hint : (a : ℤ) - (b : ℤ) = (N : ℤ) * m := by
    exact_mod_cast (show (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) = (N : ℂ) * (m : ℂ) by
      rw [← hdiv]; field_simp [hNne])
  have hm0 : m = 0 := by nlinarith [Int.ofNat_lt.mpr a.isLt, Int.ofNat_lt.mpr b.isLt]
  rw [hm0, mul_zero] at hint
  exact Fin.ext (by omega)

/-- For every `N ≥ 1`, the directed cycle graph `Cay(ℤ_N, {1})` is admissible. -/
theorem isAdmissibleDigraph_cayley_singleton (N : ℕ) [NeZero N] :
    IsAdmissibleDigraph (cayleyDigraphZMod N ({1} : Set (ZMod N))) := by
  let Vunit : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    ⟨invNormDFT N, normDFT N, invNormDFT_mul_normDFT N, normDFT_mul_invNormDFT N⟩
  refine isAdmissibleDigraph_iff.mpr
    ⟨Vunit, fun k : Fin N ↦ Complex.exp (2 * Real.pi * Complex.I * k / N), ?_,
      fun _ ↦ Complex.exp_ne_zero _, complex_exp_two_pi_mul_fin_injective N⟩
  rw [← Finset.coe_singleton (1 : ZMod N), ← cayleyAdjMatrix_def,
    ← cyclicBackwardShiftMatrix_eq_cayleyAdjMatrix_singleton,
    cyclicBackwardShiftMatrix_eq_conj, cyclicEigMatrix_def]
  rfl

/-- For every `N ≥ 1`, `Cay(ℤ_N, {1})` is an admissible extension of `lineDigraph N` (L230–L232).
-/
theorem isAdmissibleExtension_lineDigraph_cayley_singleton (N : ℕ) [NeZero N] :
    IsAdmissibleExtension (lineDigraph N) (cayleyDigraphZMod N ({1} : Set (ZMod N))) :=
  isAdmissibleExtension_iff.mpr
    ⟨lineDigraph_le_cayleyDigraphZMod_singleton N, isAdmissibleDigraph_cayley_singleton N⟩

end ClassicalDSP

/-! ### Section II.A & Appendix: Theorem `admissible_cayley` and Sign Discrepancy -/

section AdmissibleCayley

/-- Powers of the cyclic backward shift matrix (Eq. (946)): `((C ^ m) i j) = 1` iff
`(j : ZMod N) - (i : ZMod N) = (m : ZMod N)`. -/
@[simp]
theorem cyclicBackwardShiftMatrix_pow_apply (N : ℕ) [NeZero N] (m : ℕ) (i j : Fin N) :
    ((cyclicBackwardShiftMatrix N) ^ m) i j =
      if (j : ZMod N) - (i : ZMod N) = (m : ZMod N) then 1 else 0 := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.cast_zero, sub_eq_zero]
    have hiff : i = j ↔ (j : ZMod N) = (i : ZMod N) := by
      constructor
      · rintro rfl; rfl
      · intro h
        have hm := (ZMod.natCast_eq_natCast_iff' j.val i.val N).mp h
        rw [Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt i.isLt] at hm
        exact Fin.ext hm.symm
    simp only [hiff]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    let jPrev : Fin N := j - 1
    have hjPrev_eq : ∀ l : Fin N, l = jPrev ↔ j - l = 1 := by
      intro l
      rw [eq_sub_iff_add_eq, eq_comm, sub_eq_iff_eq_add]
      exact ⟨fun h ↦ by rw [h, add_comm], fun h ↦ by rw [h, add_comm]⟩
    have hjPrev_zmod : (jPrev : ZMod N) = (j : ZMod N) - 1 := by
      have h1 : j - jPrev = 1 := (hjPrev_eq jPrev).mp rfl
      have h2 := (fin_sub_eq_one_iff_zmod jPrev j).mp h1
      linear_combination -h2
    rw [Finset.sum_eq_single jPrev]
    · have hC : cyclicBackwardShiftMatrix N jPrev j = 1 := by
        rw [cyclicBackwardShiftMatrix_apply]
        exact ite_eq_left_iff.mpr fun hc ↦ False.elim (hc ((hjPrev_eq jPrev).mp rfl))
      rw [hC, mul_one, ih jPrev, hjPrev_zmod]
      have hiff : (j : ZMod N) - 1 - (i : ZMod N) = (m : ZMod N) ↔
          (j : ZMod N) - (i : ZMod N) = ((m + 1 : ℕ) : ZMod N) := by
        push_cast
        constructor
        · intro h; linear_combination h
        · intro h; linear_combination h
      simp only [hiff]
    · intro l _ hl
      have hl' : j - l ≠ 1 := fun hc ↦ hl ((hjPrev_eq l).mpr hc)
      simp [cyclicBackwardShiftMatrix_apply, hl']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ jPrev))

/-- **Appendix Cayley adjacency power formula** (Eq. (946)):
`A_Γ = ∑ g ∈ Γ, C ^ g.val`. -/
theorem cayleyAdjMatrix_eq_sum_pow (N : ℕ) [NeZero N] (Γ : Finset (ZMod N)) :
    cayleyAdjMatrix N Γ = ∑ g ∈ Γ, (cyclicBackwardShiftMatrix N) ^ g.val := by
  ext i j
  rw [cayleyAdjMatrix_apply, Matrix.sum_apply]
  have hterm : ∀ g ∈ Γ, ((cyclicBackwardShiftMatrix N) ^ g.val) i j =
      if (j : ZMod N) - (i : ZMod N) = g then (1 : ℂ) else 0 := by
    intro g _
    rw [cyclicBackwardShiftMatrix_pow_apply, ZMod.natCast_zmod_val]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_boole, Finset.filter_eq]
  split_ifs <;> simp

/-- **Theorem `admissible_cayley`** (`\label{admissible_cayley}`, Eq. (299), (947)):
`A_Γ = 𝔉⁻¹ * D_Γ * 𝔉` for `Cay(ℤ_N, Γ)`. -/
theorem cayleyAdjMatrix_eq_eigendecomp (N : ℕ) [NeZero N] (Γ : Finset (ZMod N)) :
    cayleyAdjMatrix N Γ = invNormDFT N * cayleyEigMatrix N Γ * normDFT N := by
  let Vunit : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    ⟨invNormDFT N, normDFT N, invNormDFT_mul_normDFT N, normDFT_mul_invNormDFT N⟩
  rw [cayleyAdjMatrix_eq_sum_pow, cayleyEigMatrix_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [cyclicBackwardShiftMatrix_eq_conj]
  exact units_conj_pow Vunit (cyclicEigMatrix N) g.val

/-- Inverse-notation form of Theorem `admissible_cayley`:
`A_Γ = V * D_Γ * V⁻¹` with `V = 𝔉⁻¹ = invNormDFT N` (Eq. (299)). -/
theorem cayleyAdjMatrix_eq_eigendecomp_inv (N : ℕ) [NeZero N] (Γ : Finset (ZMod N)) :
    cayleyAdjMatrix N Γ = invNormDFT N * cayleyEigMatrix N Γ * (invNormDFT N)⁻¹ := by
  rw [inv_invNormDFT, cayleyAdjMatrix_eq_eigendecomp]

/-- Exact characterization of non-singular Cayley digraphs on `ℤ_N`: `Cay(ℤ_N, Γ)` is
non-singular if and only if every eigenvalue `∑ g ∈ Γ, exp(2πik/N)^g.val` is nonzero. -/
theorem isNonsingularDigraph_cayleyDigraphZMod_iff (N : ℕ) [NeZero N] (Γ : Finset (ZMod N)) :
    IsNonsingularDigraph (cayleyDigraphZMod N (Γ : Set (ZMod N))) ↔
      ∀ k : Fin N, ∑ g ∈ Γ, (Complex.exp (2 * Real.pi * Complex.I * k / N)) ^ g.val ≠ 0 := by
  let d : Fin N → ℂ := fun k ↦
    ∑ g ∈ Γ, (Complex.exp (2 * Real.pi * Complex.I * k / N)) ^ g.val
  have hdiag : cayleyEigMatrix N Γ = Matrix.diagonal d := by
    ext i j
    rw [cayleyEigMatrix_apply, Matrix.diagonal_apply]
  let Vunit : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    ⟨invNormDFT N, normDFT N, invNormDFT_mul_normDFT N, normDFT_mul_invNormDFT N⟩
  constructor
  · intro hns
    have hunit : IsUnit (cayleyAdjMatrix N Γ) := by
      rw [cayleyAdjMatrix_def]
      exact hns.isDiagonalizable_and_isUnit.2
    rw [cayleyAdjMatrix_eq_eigendecomp, hdiag] at hunit
    have hdunit : IsUnit (Matrix.diagonal d) := by
      have h1 := ((isUnit_normDFT N).mul hunit).mul (isUnit_invNormDFT N)
      have heq : normDFT N * (invNormDFT N * Matrix.diagonal d * normDFT N) * invNormDFT N =
          Matrix.diagonal d := by
        calc normDFT N * (invNormDFT N * Matrix.diagonal d * normDFT N) * invNormDFT N
            = (normDFT N * invNormDFT N) * Matrix.diagonal d * (normDFT N * invNormDFT N) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal d := by simp
      rwa [heq] at h1
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff] at hdunit
    exact fun k ↦ hdunit k (Finset.mem_univ k)
  · intro hd
    refine isNonsingularDigraph_iff.mpr ⟨Vunit, d, ?_, hd⟩
    rw [← cayleyAdjMatrix_def, cayleyAdjMatrix_eq_eigendecomp, hdiag]
    rfl

/-- Exact characterization of admissible Cayley digraphs on `ℤ_N`: `Cay(ℤ_N, Γ)` is admissible if
and only if its Fourier eigenvalues `∑ g ∈ Γ, exp(2πik/N)^g.val` are all nonzero and pairwise
distinct. -/
theorem isAdmissibleDigraph_cayleyDigraphZMod_iff (N : ℕ) [NeZero N] (Γ : Finset (ZMod N)) :
    IsAdmissibleDigraph (cayleyDigraphZMod N (Γ : Set (ZMod N))) ↔
      (∀ k : Fin N, ∑ g ∈ Γ, (Complex.exp (2 * Real.pi * Complex.I * k / N)) ^ g.val ≠ 0) ∧
        Function.Injective
          (fun k : Fin N ↦ ∑ g ∈ Γ, (Complex.exp (2 * Real.pi * Complex.I * k / N)) ^ g.val) := by
  let d : Fin N → ℂ := fun k ↦
    ∑ g ∈ Γ, (Complex.exp (2 * Real.pi * Complex.I * k / N)) ^ g.val
  have hdiag : cayleyEigMatrix N Γ = Matrix.diagonal d := by
    ext i j
    rw [cayleyEigMatrix_apply, Matrix.diagonal_apply]
  let Vunit : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    ⟨invNormDFT N, normDFT N, invNormDFT_mul_normDFT N, normDFT_mul_invNormDFT N⟩
  constructor
  · intro hadm
    refine ⟨(isNonsingularDigraph_cayleyDigraphZMod_iff N Γ).mp hadm.isNonsingularDigraph, ?_⟩
    obtain ⟨Vmat', d', hA', _, hd'⟩ := isAdmissibleDigraph_iff.mp hadm
    have hA_eq : cayleyAdjMatrix N Γ = (Vunit : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
        (↑Vunit⁻¹ : Matrix (Fin N) (Fin N) ℂ) := by
      rw [cayleyAdjMatrix_eq_eigendecomp, hdiag]
      rfl
    have hchar1 : (cayleyAdjMatrix N Γ).charpoly = (Matrix.diagonal d).charpoly := by
      rw [hA_eq, ← Matrix.charpoly_toLin', ← unitsLinearEquiv_conj_toLin',
        LinearEquiv.charpoly_conj, Matrix.charpoly_toLin']
    have hchar2 : (cayleyAdjMatrix N Γ).charpoly = (Matrix.diagonal d').charpoly := by
      rw [cayleyAdjMatrix_def, hA', ← Matrix.charpoly_toLin', ← unitsLinearEquiv_conj_toLin',
        LinearEquiv.charpoly_conj, Matrix.charpoly_toLin']
    have hpoly : (∏ k : Fin N, (Polynomial.X - Polynomial.C (d k))) =
        (∏ i : Fin N, (Polynomial.X - Polynomial.C (d' i))) := by
      rw [← Matrix.charpoly_diagonal d, ← Matrix.charpoly_diagonal d', ← hchar1, hchar2]
    have hroots : (Finset.univ.val.map d : Multiset ℂ) = Finset.univ.val.map d' := by
      have hL : (Finset.univ.val.map d : Multiset ℂ) =
          (∏ k : Fin N, (Polynomial.X - Polynomial.C (d k))).roots := by
        rw [← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d),
          Multiset.map_map, Finset.prod_eq_multiset_prod]
        rfl
      have hR : (Finset.univ.val.map d' : Multiset ℂ) =
          (∏ i : Fin N, (Polynomial.X - Polynomial.C (d' i))).roots := by
        rw [← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d'),
          Multiset.map_map, Finset.prod_eq_multiset_prod]
        rfl
      rw [hL, hR, hpoly]
    have hnodup' : (Finset.univ.val.map d' : Multiset ℂ).Nodup :=
      (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mpr fun _ _ _ _ h ↦ hd' h
    have hnodup : (Finset.univ.val.map d : Multiset ℂ).Nodup := hroots ▸ hnodup'
    rw [Multiset.nodup_map_iff_inj_on Finset.univ.nodup] at hnodup
    exact fun i j hij ↦ hnodup i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  · rintro ⟨hd0, hdinj⟩
    refine isAdmissibleDigraph_iff.mpr ⟨Vunit, d, ?_, hd0, hdinj⟩
    rw [← cayleyAdjMatrix_def, cayleyAdjMatrix_eq_eigendecomp, hdiag]
    rfl

/-- Sufficient condition for admissibility of `Cay(ℤ_N, Γ)` (Theorem `admissible_cayley`). -/
theorem isAdmissibleDigraph_cayleyDigraphZMod_of (N : ℕ) [NeZero N] (Γ : Finset (ZMod N))
    (hd0 : ∀ k : Fin N, ∑ g ∈ Γ, (Complex.exp (2 * Real.pi * Complex.I * k / N)) ^ g.val ≠ 0)
    (hdinj : Function.Injective
      (fun k : Fin N ↦ ∑ g ∈ Γ, (Complex.exp (2 * Real.pi * Complex.I * k / N)) ^ g.val)) :
    IsAdmissibleDigraph (cayleyDigraphZMod N (Γ : Set (ZMod N))) :=
  (isAdmissibleDigraph_cayleyDigraphZMod_iff N Γ).mpr ⟨hd0, hdinj⟩

/-- The Appendix L941 negative-exponent diagonal matrix conjugates to `(C)ᵀ`, the transpose
(forward shift) of `cyclicBackwardShiftMatrix N`. -/
theorem invNormDFT_mul_neg_cyclicEig_mul_normDFT (N : ℕ) [NeZero N] :
    invNormDFT N *
        Matrix.diagonal (fun k : Fin N ↦ Complex.exp (-2 * Real.pi * Complex.I * k / N)) *
        normDFT N =
      (cyclicBackwardShiftMatrix N)ᵀ := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext a b
  rw [invNormDFT_mul_diagonal_mul_normDFT_apply, Matrix.transpose_apply,
    cyclicBackwardShiftMatrix_apply]
  have hsum :
      (∑ k : Fin N, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a : ℂ) - (b : ℂ)) / (N : ℂ))) =
        ∑ k : Fin N, Complex.exp
          (2 * Real.pi * Complex.I * (((a : ℤ) - 1 - (b : ℤ) : ℤ) : ℂ) * (k : ℂ) / (N : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hdvd : (N : ℤ) ∣ ((a : ℤ) - 1 - (b : ℤ)) ↔ a - b = 1 := by
    rw [show (a : ℤ) - 1 - (b : ℤ) = -((b : ℤ) + 1 - (a : ℤ)) by ring, dvd_neg,
      dvd_add_one_sub_iff_sub_eq_one]
  rw [hsum, sum_exp_fin_eq_ite]
  simp only [hdvd]
  by_cases h : a - b = 1
  · simp [h, inv_mul_cancel₀ hNne]
  · simp [h]

/-- **Appendix L941 sign discrepancy witness at `N = 3`**: Eq. (941) writes
`D = diag(1, exp(-2πi/N), ..., exp(-2πi(N-1)/N))` in `C = 𝔉⁻¹ D 𝔉`, which differs from
`cyclicBackwardShiftMatrix 3` (whose eigenvalues are `exp(+2πik/3)` per Eq. (218)/(301)). -/
theorem cayley_appendix_sign_discrepancy :
    cyclicBackwardShiftMatrix 3 ≠
      invNormDFT 3 *
        Matrix.diagonal (fun k : Fin 3 ↦ Complex.exp (-2 * Real.pi * Complex.I * k / 3)) *
        normDFT 3 := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦
    (normDFT 3 * M * invNormDFT 3) 1 1) h
  rw [cyclicBackwardShiftMatrix_eq_conj] at h11
  have hL : normDFT 3 * (invNormDFT 3 * cyclicEigMatrix 3 * normDFT 3) * invNormDFT 3 =
      cyclicEigMatrix 3 := by
    calc normDFT 3 * (invNormDFT 3 * cyclicEigMatrix 3 * normDFT 3) * invNormDFT 3
        = (normDFT 3 * invNormDFT 3) * cyclicEigMatrix 3 * (normDFT 3 * invNormDFT 3) := by
          simp only [Matrix.mul_assoc]
      _ = cyclicEigMatrix 3 := by simp
  have hR : normDFT 3 * (invNormDFT 3 *
        Matrix.diagonal (fun k : Fin 3 ↦ Complex.exp (-2 * Real.pi * Complex.I * k / 3)) *
        normDFT 3) * invNormDFT 3 =
      Matrix.diagonal (fun k : Fin 3 ↦ Complex.exp (-2 * Real.pi * Complex.I * k / 3)) := by
    calc normDFT 3 * (invNormDFT 3 *
            Matrix.diagonal (fun k : Fin 3 ↦ Complex.exp (-2 * Real.pi * Complex.I * k / 3)) *
            normDFT 3) * invNormDFT 3
        = (normDFT 3 * invNormDFT 3) *
            Matrix.diagonal (fun k : Fin 3 ↦ Complex.exp (-2 * Real.pi * Complex.I * k / 3)) *
            (normDFT 3 * invNormDFT 3) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k : Fin 3 ↦ Complex.exp (-2 * Real.pi * Complex.I * k / 3)) := by
          simp
  rw [hL, hR, cyclicEigMatrix_apply, Matrix.diagonal_apply_eq] at h11
  simp only [ite_true, Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat] at h11
  have hexp : Complex.exp (4 * Real.pi * Complex.I / 3) = 1 := by
    rw [show (4 * Real.pi * Complex.I / 3 : ℂ) =
        2 * Real.pi * Complex.I / 3 - (-2 * Real.pi * Complex.I / 3) by ring,
      Complex.exp_sub, h11, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have h23 : (2 : ℂ) / 3 = (m : ℂ) := mul_left_cancel₀ h2piI <| by linear_combination hm
  have hint : (2 : ℤ) = 3 * m := by
    exact_mod_cast (show (2 : ℂ) = 3 * (m : ℂ) by rw [← h23]; ring)
  omega

end AdmissibleCayley

/-! ### Section II.C: Classical DSP Convolution and Theorem `con-thm` -/

section ConvolutionTheory

section ClassicalDSPConv

private lemma dftMatrix_entry_add (N : ℕ) [NeZero N] (k r m : Fin N) :
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((r + m : Fin N) : ℂ) / (N : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set z : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
  have hzN : z ^ N = 1 := by
    rw [← Complex.exp_nat_mul, show (N : ℂ) * (-2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) =
        ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNne]]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have hzpow (x : Fin N) :
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) / (N : ℂ)) = z ^ (x : ℕ) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hzpow, hzpow, hzpow, Fin.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (r.1 + m.1) N]
  rw [pow_add, pow_mul, hzN, one_pow, one_mul]

/-- Commutativity of classical normalized DSP cyclic convolution: `x * y = y * x`. -/
theorem dspCyclicConv_comm {N : ℕ} (x y : Fin N → ℂ) :
    dspCyclicConv x y = dspCyclicConv y x := by
  by_cases hN : N = 0
  · subst hN
    ext n
    exact Fin.elim0 n
  · have : NeZero N := ⟨hN⟩
    ext n
    simp only [dspCyclicConv_apply]
    congr 1
    refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans
      (Equiv.sum_comp (Equiv.subLeft n) (fun m ↦ y m * x (n - m)))
    simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

/-- Left additivity of `dspCyclicConv`. -/
theorem dspCyclicConv_add_left {N : ℕ} (x₁ x₂ y : Fin N → ℂ) :
    dspCyclicConv (x₁ + x₂) y = dspCyclicConv x₁ y + dspCyclicConv x₂ y := by
  ext n
  simp only [dspCyclicConv_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Right additivity of `dspCyclicConv`. -/
theorem dspCyclicConv_add_right {N : ℕ} (x y₁ y₂ : Fin N → ℂ) :
    dspCyclicConv x (y₁ + y₂) = dspCyclicConv x y₁ + dspCyclicConv x y₂ := by
  rw [dspCyclicConv_comm, dspCyclicConv_add_left, dspCyclicConv_comm y₁ x, dspCyclicConv_comm y₂ x]

/-- Left scalar linearity of `dspCyclicConv`. -/
theorem dspCyclicConv_smul_left {N : ℕ} (c : ℂ) (x y : Fin N → ℂ) :
    dspCyclicConv (c • x) y = c • dspCyclicConv x y := by
  ext n
  simp only [dspCyclicConv_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Right scalar linearity of `dspCyclicConv`. -/
theorem dspCyclicConv_smul_right {N : ℕ} (c : ℂ) (x y : Fin N → ℂ) :
    dspCyclicConv x (c • y) = c • dspCyclicConv x y := by
  rw [dspCyclicConv_comm, dspCyclicConv_smul_left, dspCyclicConv_comm]

/-- **Classical DSP Convolution Theorem** (Eq. (551)):
`𝔉 *ᵥ (x * y) = (𝔉 *ᵥ x) * (𝔉 *ᵥ y)`. -/
theorem normDFT_mulVec_dspCyclicConv (N : ℕ) [NeZero N] (x y : Fin N → ℂ) :
    normDFT N *ᵥ dspCyclicConv x y = (normDFT N *ᵥ x) * (normDFT N *ᵥ y) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Pi.mul_apply, dspCyclicConv_apply, normDFT_apply]
  have hswap :
      (∑ n : Fin N, ((Real.sqrt N : ℂ)⁻¹) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ)) *
          (((Real.sqrt N : ℂ)⁻¹) * ∑ m : Fin N, x m * y (n - m))) =
        ∑ m : Fin N, x m * ∑ n : Fin N, ((Real.sqrt N : ℂ)⁻¹) *
          ((Real.sqrt N : ℂ)⁻¹ *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ))) *
          y (n - m) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hswap]
  have hinner (m : Fin N) :
      (∑ n : Fin N, ((Real.sqrt N : ℂ)⁻¹) *
          ((Real.sqrt N : ℂ)⁻¹ *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ))) *
          y (n - m)) =
        ((Real.sqrt N : ℂ)⁻¹ *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ))) *
          ∑ r : Fin N, ((Real.sqrt N : ℂ)⁻¹ *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ))) * y r := by
    rw [← Equiv.sum_comp (Equiv.addRight m)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [dftMatrix_entry_add N k r m]
    ring
  simp_rw [hinner, ← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Associativity of classical normalized DSP cyclic convolution for `N ≥ 1`. -/
theorem dspCyclicConv_assoc (N : ℕ) [NeZero N] (x y z : Fin N → ℂ) :
    dspCyclicConv (dspCyclicConv x y) z = dspCyclicConv x (dspCyclicConv y z) := by
  have hmul : normDFT N *ᵥ dspCyclicConv (dspCyclicConv x y) z =
      normDFT N *ᵥ dspCyclicConv x (dspCyclicConv y z) := by
    simp only [normDFT_mulVec_dspCyclicConv, mul_assoc]
  calc dspCyclicConv (dspCyclicConv x y) z
      = (invNormDFT N * normDFT N) *ᵥ dspCyclicConv (dspCyclicConv x y) z := by simp
    _ = invNormDFT N *ᵥ (normDFT N *ᵥ dspCyclicConv (dspCyclicConv x y) z) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = invNormDFT N *ᵥ (normDFT N *ᵥ dspCyclicConv x (dspCyclicConv y z)) := by rw [hmul]
    _ = (invNormDFT N * normDFT N) *ᵥ dspCyclicConv x (dspCyclicConv y z) :=
        Matrix.mulVec_mulVec _ _ _
    _ = dspCyclicConv x (dspCyclicConv y z) := by simp

/-- Every polynomial filter `h(C)` of the cyclic shift is a unique DSP cyclic convolution
operator: `∃! s, ∀ x, systemMatrix (cyclicBackwardShiftMatrix N) h *ᵥ x = dspCyclicConv x s`
(L553). -/
theorem systemMatrix_cyclicBackwardShift_eq_dspCyclicConv (N : ℕ) [NeZero N]
    (h : Polynomial ℂ) :
    ∃! s : Fin N → ℂ, ∀ x : Fin N → ℂ,
      systemMatrix (cyclicBackwardShiftMatrix N) h *ᵥ x = dspCyclicConv x s := by
  let Vunit : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    ⟨invNormDFT N, normDFT N, invNormDFT_mul_normDFT N, normDFT_mul_invNormDFT N⟩
  let d : Fin N → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I * k / N)
  let dh : Fin N → ℂ := fun k ↦ Polynomial.eval (d k) h
  let s : Fin N → ℂ := invNormDFT N *ᵥ dh
  have hC : cyclicBackwardShiftMatrix N =
      (Vunit : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
        (↑Vunit⁻¹ : Matrix (Fin N) (Fin N) ℂ) := by
    rw [cyclicBackwardShiftMatrix_eq_conj, cyclicEigMatrix_def]
    rfl
  have hsys : systemMatrix (cyclicBackwardShiftMatrix N) h =
      invNormDFT N * Matrix.diagonal dh * normDFT N := by
    rw [systemMatrix_def, hC, aeval_units_conj, aeval_diagonal]
    rfl
  have hFs : normDFT N *ᵥ s = dh := by
    dsimp only [s]
    rw [Matrix.mulVec_mulVec, normDFT_mul_invNormDFT, Matrix.one_mulVec]
  refine ⟨s, fun x ↦ ?_, fun s' hs' ↦ ?_⟩
  · have hdft : normDFT N *ᵥ (systemMatrix (cyclicBackwardShiftMatrix N) h *ᵥ x) =
        normDFT N *ᵥ dspCyclicConv x s := by
      rw [Matrix.mulVec_mulVec, hsys, Matrix.mul_assoc, ← Matrix.mul_assoc (normDFT N),
        normDFT_mul_invNormDFT, Matrix.one_mul, ← Matrix.mulVec_mulVec,
        normDFT_mulVec_dspCyclicConv, hFs]
      ext k
      simp only [Matrix.mulVec_diagonal, Pi.mul_apply, dh, mul_comm]
    calc systemMatrix (cyclicBackwardShiftMatrix N) h *ᵥ x
        = (invNormDFT N * normDFT N) *ᵥ
            (systemMatrix (cyclicBackwardShiftMatrix N) h *ᵥ x) := by simp
      _ = invNormDFT N *ᵥ (normDFT N *ᵥ
            (systemMatrix (cyclicBackwardShiftMatrix N) h *ᵥ x)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = invNormDFT N *ᵥ (normDFT N *ᵥ dspCyclicConv x s) := by rw [hdft]
      _ = (invNormDFT N * normDFT N) *ᵥ dspCyclicConv x s := Matrix.mulVec_mulVec _ _ _
      _ = dspCyclicConv x s := by simp
  · let x0 : Fin N → ℂ := invNormDFT N *ᵥ (fun _ : Fin N ↦ (1 : ℂ))
    have hx0 : normDFT N *ᵥ x0 = fun _ ↦ 1 := by
      dsimp only [x0]
      rw [Matrix.mulVec_mulVec, normDFT_mul_invNormDFT, Matrix.one_mulVec]
    have hspec := congrArg (normDFT N *ᵥ ·) (hs' x0)
    rw [normDFT_mulVec_dspCyclicConv, hx0, Matrix.mulVec_mulVec, hsys,
      Matrix.mul_assoc, ← Matrix.mul_assoc (normDFT N), normDFT_mul_invNormDFT, Matrix.one_mul,
      ← Matrix.mulVec_mulVec, hx0] at hspec
    have hs'_dft : normDFT N *ᵥ s' = dh := by
      ext k
      have hk := congrFun hspec k
      simp only [Pi.mul_apply, Matrix.mulVec_diagonal, mul_one, one_mul] at hk
      exact hk.symm
    calc s' = (invNormDFT N * normDFT N) *ᵥ s' := by simp
      _ = invNormDFT N *ᵥ (normDFT N *ᵥ s') := (Matrix.mulVec_mulVec _ _ _).symm
      _ = invNormDFT N *ᵥ dh := by rw [hs'_dft]
      _ = s := rfl

/-- `dspCyclicConv` is a convolution product for `(cyclicBackwardShiftMatrix N, normDFT N)`. -/
theorem isConvolutionProduct_cyclicBackwardShift (N : ℕ) [NeZero N] :
    IsConvolutionProduct (cyclicBackwardShiftMatrix N) (normDFT N) dspCyclicConv := by
  refine isConvolutionProduct_iff.mpr ⟨normDFT_mulVec_dspCyclicConv N, fun h ↦ ?_⟩
  obtain ⟨s, hs, _⟩ := systemMatrix_cyclicBackwardShift_eq_dspCyclicConv N h
  exact ⟨s, fun x ↦ (hs x).trans (dspCyclicConv_comm x s)⟩

end ClassicalDSPConv

section AdmissibleConvolution

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Signal `s_h = V *ᵥ (fun i ↦ h.eval (d i)) = F⁻¹ *ᵥ h(D) *ᵥ 1` representing polynomial filter `h`
on an admissible digraph with eigenbasis `Vmat` and eigenvalues `d` (Eq. (582), Remark L615). -/
noncomputable def admissibleRepSignal (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ)
    (h : Polynomial ℂ) : V → ℂ :=
  (Vmat : Matrix V V ℂ) *ᵥ (fun i : V ↦ Polynomial.eval (d i) h)

lemma admissibleRepSignal_def (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ) (h : Polynomial ℂ) :
    admissibleRepSignal Vmat d h =
      (Vmat : Matrix V V ℂ) *ᵥ (fun i : V ↦ Polynomial.eval (d i) h) := by
  rfl

@[simp]
theorem admissibleRepSignal_apply (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ) (h : Polynomial ℂ)
    (i : V) :
    admissibleRepSignal Vmat d h i =
      ((Vmat : Matrix V V ℂ) *ᵥ (fun j : V ↦ Polynomial.eval (d j) h)) i := by
  rfl

/-- Eq. (582): `s_h = F⁻¹ *ᵥ h(D) *ᵥ 1` where `F = gftMatrix Vmat`. -/
theorem admissibleRepSignal_eq_gft_inv_mulVec (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ)
    (h : Polynomial ℂ) :
    admissibleRepSignal Vmat d h =
      (gftMatrix (Vmat : Matrix V V ℂ))⁻¹ *ᵥ
        (Polynomial.aeval (Matrix.diagonal d) h *ᵥ (fun _ : V ↦ (1 : ℂ))) := by
  rw [gftMatrix_inv_of_isUnit Vmat.isUnit, aeval_diagonal, admissibleRepSignal_def]
  congr 1
  ext i
  simp [Matrix.mulVec_diagonal]

/-- **Remark (L612–L617)**: `s_h = V *ᵥ d_h` where `d_h = (h(D)).diag` is the vector of
eigenvalues of `h(D)`. -/
theorem admissibleRepSignal_eq_mulVec_eigvals (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ)
    (h : Polynomial ℂ) :
    admissibleRepSignal Vmat d h =
      (Vmat : Matrix V V ℂ) *ᵥ (Polynomial.aeval (Matrix.diagonal d) h).diag := by
  rw [admissibleRepSignal_def, aeval_diagonal, Matrix.diag_diagonal]

/-- GFT of `s_h`: `F *ᵥ s_h = fun i ↦ h.eval (d i)`. -/
@[simp]
theorem gftMatrix_mulVec_admissibleRepSignal (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ)
    (h : Polynomial ℂ) :
    gftMatrix (Vmat : Matrix V V ℂ) *ᵥ admissibleRepSignal Vmat d h =
      fun i : V ↦ Polynomial.eval (d i) h := by
  rw [admissibleRepSignal_def, Matrix.mulVec_mulVec, gftMatrix_mul_of_isUnit Vmat.isUnit,
    Matrix.one_mulVec]

/-- Lagrange interpolating polynomial `h_x` reproducing `F *ᵥ x` at the eigenvalues `d` (L585). -/
noncomputable def admissibleRepPoly (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ)
    (x : V → ℂ) : Polynomial ℂ :=
  Lagrange.interpolate Finset.univ d (gftMatrix (Vmat : Matrix V V ℂ) *ᵥ x)

lemma admissibleRepPoly_def (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ) (x : V → ℂ) :
    admissibleRepPoly Vmat d x =
      Lagrange.interpolate Finset.univ d (gftMatrix (Vmat : Matrix V V ℂ) *ᵥ x) := by
  rfl

/-- Evaluating `admissibleRepPoly Vmat d x` at `d i` yields `(F *ᵥ x) i` when `d` is injective. -/
@[simp]
theorem eval_admissibleRepPoly {Vmat : (Matrix V V ℂ)ˣ} {d : V → ℂ} (hd : Function.Injective d)
    (x : V → ℂ) (i : V) :
    Polynomial.eval (d i) (admissibleRepPoly Vmat d x) =
      (gftMatrix (Vmat : Matrix V V ℂ) *ᵥ x) i := by
  rw [admissibleRepPoly_def]
  exact Lagrange.eval_interpolate_at_node _ hd.injOn (Finset.mem_univ i)

/-- **Signal representation via Lagrange interpolation** (L585): `s_{h_x} = x`. -/
theorem lagrange_reconstruct_signal {Vmat : (Matrix V V ℂ)ˣ} {d : V → ℂ}
    (hd : Function.Injective d) (x : V → ℂ) :
    admissibleRepSignal Vmat d (admissibleRepPoly Vmat d x) = x := by
  rw [admissibleRepSignal_def]
  have hev : (fun i : V ↦ Polynomial.eval (d i) (admissibleRepPoly Vmat d x)) =
      gftMatrix (Vmat : Matrix V V ℂ) *ᵥ x :=
    funext (eval_admissibleRepPoly hd x)
  rw [hev, Matrix.mulVec_mulVec, mul_gftMatrix_of_isUnit Vmat.isUnit, Matrix.one_mulVec]

/-- Two polynomials yield the same represented signal `s_{h₁} = s_{h₂}` iff they agree on all
eigenvalues `d i`. -/
theorem admissibleRepSignal_eq_iff (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ)
    (h₁ h₂ : Polynomial ℂ) :
    admissibleRepSignal Vmat d h₁ = admissibleRepSignal Vmat d h₂ ↔
      ∀ i : V, Polynomial.eval (d i) h₁ = Polynomial.eval (d i) h₂ := by
  constructor
  · intro h i
    have hg := congrArg (gftMatrix (Vmat : Matrix V V ℂ) *ᵥ ·) h
    rw [gftMatrix_mulVec_admissibleRepSignal, gftMatrix_mulVec_admissibleRepSignal] at hg
    exact congrFun hg i
  · intro h
    rw [admissibleRepSignal_def, admissibleRepSignal_def]
    congr 1
    exact funext h

/-- Uniqueness of polynomial representation on eigenvalues (L585): if `s_h = x`, then `h` agrees
with `admissibleRepPoly Vmat d x` at every `d i` (and hence modulo `∏ i, (X - C (d i))`). -/
theorem lagrange_reconstruct_signal_unique {Vmat : (Matrix V V ℂ)ˣ} {d : V → ℂ}
    (hd : Function.Injective d) {x : V → ℂ} {h : Polynomial ℂ}
    (hx : admissibleRepSignal Vmat d h = x) :
    ∀ i : V, Polynomial.eval (d i) h = Polynomial.eval (d i) (admissibleRepPoly Vmat d x) := by
  rw [← admissibleRepSignal_eq_iff Vmat d h (admissibleRepPoly Vmat d x), hx,
    lagrange_reconstruct_signal hd x]

/-- Admissible digraph convolution product `x ⋆ y = V *ᵥ ((F *ᵥ x) * (F *ᵥ y))`
(Eq. (590)). -/
noncomputable def admissibleConv (Vmat : (Matrix V V ℂ)ˣ) (x y : V → ℂ) : V → ℂ :=
  (Vmat : Matrix V V ℂ) *ᵥ
    ((gftMatrix (Vmat : Matrix V V ℂ) *ᵥ x) * (gftMatrix (Vmat : Matrix V V ℂ) *ᵥ y))

lemma admissibleConv_def (Vmat : (Matrix V V ℂ)ˣ) (x y : V → ℂ) :
    admissibleConv Vmat x y =
      (Vmat : Matrix V V ℂ) *ᵥ
        ((gftMatrix (Vmat : Matrix V V ℂ) *ᵥ x) * (gftMatrix (Vmat : Matrix V V ℂ) *ᵥ y)) := by
  rfl

@[simp]
theorem admissibleConv_apply (Vmat : (Matrix V V ℂ)ˣ) (x y : V → ℂ) (i : V) :
    admissibleConv Vmat x y i =
      ((Vmat : Matrix V V ℂ) *ᵥ
        ((gftMatrix (Vmat : Matrix V V ℂ) *ᵥ x) * (gftMatrix (Vmat : Matrix V V ℂ) *ᵥ y))) i := by
  rfl

/-- Bridge to the Lagrange definition (Eq. (590)): `s_{h_x * h_y} = x ⋆ y`. -/
theorem admissibleRepSignal_mul_repPoly {Vmat : (Matrix V V ℂ)ˣ} {d : V → ℂ}
    (hd : Function.Injective d) (x y : V → ℂ) :
    admissibleRepSignal Vmat d (admissibleRepPoly Vmat d x * admissibleRepPoly Vmat d y) =
      admissibleConv Vmat x y := by
  rw [admissibleRepSignal_def, admissibleConv_def]
  congr 1
  ext i
  simp [Polynomial.eval_mul, eval_admissibleRepPoly hd]

/-- Commutativity of `admissibleConv`: `x ⋆ y = y ⋆ x`. -/
theorem admissibleConv_comm (Vmat : (Matrix V V ℂ)ˣ) (x y : V → ℂ) :
    admissibleConv Vmat x y = admissibleConv Vmat y x := by
  rw [admissibleConv_def, admissibleConv_def, mul_comm]

/-- Associativity of `admissibleConv`. -/
theorem admissibleConv_assoc (Vmat : (Matrix V V ℂ)ˣ) (x y z : V → ℂ) :
    admissibleConv Vmat (admissibleConv Vmat x y) z =
      admissibleConv Vmat x (admissibleConv Vmat y z) := by
  simp only [admissibleConv_def, Matrix.mulVec_mulVec, gftMatrix_mul_of_isUnit Vmat.isUnit,
    Matrix.one_mulVec, mul_assoc]

/-- Left additivity of `admissibleConv`. -/
theorem admissibleConv_add_left (Vmat : (Matrix V V ℂ)ˣ) (x₁ x₂ y : V → ℂ) :
    admissibleConv Vmat (x₁ + x₂) y = admissibleConv Vmat x₁ y + admissibleConv Vmat x₂ y := by
  simp only [admissibleConv_def, Matrix.mulVec_add, add_mul]

/-- Right additivity of `admissibleConv`. -/
theorem admissibleConv_add_right (Vmat : (Matrix V V ℂ)ˣ) (x y₁ y₂ : V → ℂ) :
    admissibleConv Vmat x (y₁ + y₂) = admissibleConv Vmat x y₁ + admissibleConv Vmat x y₂ := by
  rw [admissibleConv_comm, admissibleConv_add_left, admissibleConv_comm Vmat y₁ x,
    admissibleConv_comm Vmat y₂ x]

/-- Left scalar linearity of `admissibleConv`. -/
theorem admissibleConv_smul_left (Vmat : (Matrix V V ℂ)ˣ) (c : ℂ) (x y : V → ℂ) :
    admissibleConv Vmat (c • x) y = c • admissibleConv Vmat x y := by
  simp only [admissibleConv_def, Matrix.mulVec_smul, smul_mul_assoc]

/-- Right scalar linearity of `admissibleConv`. -/
theorem admissibleConv_smul_right (Vmat : (Matrix V V ℂ)ˣ) (c : ℂ) (x y : V → ℂ) :
    admissibleConv Vmat x (c • y) = c • admissibleConv Vmat x y := by
  rw [admissibleConv_comm, admissibleConv_smul_left, admissibleConv_comm]

/-- Bilinearity of `admissibleConv` over arbitrary finite linear combinations (Eq. (595)):
`(∑ m ∈ s, a m • x m) ⋆ (∑ n ∈ t, b n • y n) = ∑ m ∈ s, ∑ n ∈ t, (a m * b n) • (x m ⋆ y n)`.
-/
theorem admissibleConv_sum_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (Vmat : (Matrix V V ℂ)ˣ) (a : ι → ℂ) (b : κ → ℂ)
    (x : ι → V → ℂ) (y : κ → V → ℂ) :
    admissibleConv Vmat (∑ m ∈ s, a m • x m) (∑ n ∈ t, b n • y n) =
      ∑ m ∈ s, ∑ n ∈ t, (a m * b n) • admissibleConv Vmat (x m) (y n) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [admissibleConv_def, Matrix.mulVec_zero]
  | @insert m s hm ih =>
    rw [Finset.sum_insert hm, admissibleConv_add_left, admissibleConv_smul_left, ih,
      Finset.sum_insert hm]
    congr 1
    clear ih hm s
    induction t using Finset.induction with
    | empty =>
      simp [admissibleConv_def, Matrix.mulVec_zero]
    | @insert n t hn ih_t =>
      rw [Finset.sum_insert hn, admissibleConv_add_right, admissibleConv_smul_right, smul_add,
        ih_t, Finset.sum_insert hn, smul_smul]

/-- **Convolution Theorem for `admissibleConv`** (Eq. (599)–(602)):
`F *ᵥ (x ⋆ y) = (F *ᵥ x) * (F *ᵥ y)`. -/
@[simp]
theorem gftMatrix_mulVec_admissibleConv (Vmat : (Matrix V V ℂ)ˣ) (x y : V → ℂ) :
    gftMatrix (Vmat : Matrix V V ℂ) *ᵥ admissibleConv Vmat x y =
      (gftMatrix (Vmat : Matrix V V ℂ) *ᵥ x) * (gftMatrix (Vmat : Matrix V V ℂ) *ᵥ y) := by
  rw [admissibleConv_def, Matrix.mulVec_mulVec, gftMatrix_mul_of_isUnit Vmat.isUnit,
    Matrix.one_mulVec]

/-- Every polynomial system `h(A)` acts as convolution with `s_h` (Eq. (605)–(608)):
`systemMatrix A h *ᵥ x = admissibleRepSignal Vmat d h ⋆ x`. -/
theorem systemMatrix_mulVec_eq_admissibleConv {A : Matrix V V ℂ} {Vmat : (Matrix V V ℂ)ˣ}
    {d : V → ℂ} (hA : A = (Vmat : Matrix V V ℂ) * Matrix.diagonal d * (↑Vmat⁻¹ : Matrix V V ℂ))
    (h : Polynomial ℂ) (x : V → ℂ) :
    systemMatrix A h *ᵥ x = admissibleConv Vmat (admissibleRepSignal Vmat d h) x := by
  rw [systemMatrix_def, hA, aeval_units_conj, aeval_diagonal, admissibleConv_def,
    gftMatrix_mulVec_admissibleRepSignal, gftMatrix_units_coe,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  simp [Matrix.mulVec_diagonal]

/-- `admissibleConv Vmat` satisfies `IsConvolutionProduct A (gftMatrix Vmat)`. -/
theorem isConvolutionProduct_admissibleConv {A : Matrix V V ℂ} {Vmat : (Matrix V V ℂ)ˣ}
    {d : V → ℂ} (hA : A = (Vmat : Matrix V V ℂ) * Matrix.diagonal d * (↑Vmat⁻¹ : Matrix V V ℂ)) :
    IsConvolutionProduct A (gftMatrix (Vmat : Matrix V V ℂ)) (admissibleConv Vmat) :=
  isConvolutionProduct_iff.mpr ⟨gftMatrix_mulVec_admissibleConv Vmat, fun h ↦
    ⟨admissibleRepSignal Vmat d h, fun x ↦ systemMatrix_mulVec_eq_admissibleConv hA h x⟩⟩

/-- **Theorem `con-thm`** (`\label{con-thm}`, L572–L610): every admissible digraph `G` possesses
a commutative, bilinear convolution product constructed via Lagrange interpolation of GFT
coordinates. -/
theorem exists_isConvolutionProduct_of_isAdmissibleDigraph {G : Digraph V}
    (hG : IsAdmissibleDigraph G) :
    ∃ (Vmat : (Matrix V V ℂ)ˣ) (F : Matrix V V ℂ)
      (ostar : (V → ℂ) → (V → ℂ) → (V → ℂ)),
      IsUnit (Vmat : Matrix V V ℂ) ∧ F = gftMatrix (Vmat : Matrix V V ℂ) ∧
        (∀ x y : V → ℂ, ostar x y = ostar y x) ∧
        IsConvolutionProduct (G.adjMatrix ℂ) F ostar := by
  obtain ⟨Vmat, d, hA, _, hd⟩ := isAdmissibleDigraph_iff.mp hG
  let ostar : (V → ℂ) → (V → ℂ) → (V → ℂ) :=
    fun x y ↦ admissibleRepSignal Vmat d (admissibleRepPoly Vmat d x * admissibleRepPoly Vmat d y)
  have hostar_eq : ∀ x y : V → ℂ, ostar x y = admissibleConv Vmat x y :=
    admissibleRepSignal_mul_repPoly hd
  refine ⟨Vmat, gftMatrix (Vmat : Matrix V V ℂ), ostar, Vmat.isUnit, rfl, ?_, ?_⟩
  · intro x y
    rw [hostar_eq, hostar_eq, admissibleConv_comm]
  · refine isConvolutionProduct_iff.mpr ⟨fun x y ↦ ?_, fun h ↦ ?_⟩
    · rw [hostar_eq, gftMatrix_mulVec_admissibleConv]
    · refine ⟨admissibleRepSignal Vmat d h, fun x ↦ ?_⟩
      rw [hostar_eq, systemMatrix_mulVec_eq_admissibleConv hA h x]

end AdmissibleConvolution

end ConvolutionTheory

end Papers.arxiv_2407_19934

end
