module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Spherical Harmonics, Triangular Linear Systems, and Orthogonal Invariance

Formalizes Section 4 (Subsections 4.1–4.4, lines 328–526) of Haoming Wang,
*An explicit formula for zonal polynomials* (`arXiv:2410.13558`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_2410_13558.symmMatVecDim` and `Papers.arxiv_2410_13558.symmMatPolyDim`:
  dimension `n(n + 1)/2` of vectorized `n × n` symmetric matrices and dimension
  `C(n(n + 1)/2 + f - 1, f)` of homogeneous degree-`f` polynomials in those entries (Eq. (4.2)).
* `Papers.arxiv_2410_13558.symmMatToVec`, `Papers.arxiv_2410_13558.sum_symmMatToVec_sq`, and
  `Papers.arxiv_2410_13558.sum_symmMatToVec_orthogonal_conj_sq`: isometric vectorization of
  real symmetric matrices preserving `tr(S * Sᵀ)` under orthogonal congruence `S ↦ U S Uᵀ`.
* `Papers.arxiv_2410_13558.normalizeSystem` and
  `Papers.arxiv_2410_13558.integral_normalizeSystem_mul_conj`: `L²` normalization of an
  orthogonal system by `ρ⁻¹/²` (Eq. (4.3)).
* `Papers.arxiv_2410_13558.reproducingKernel`,
  `Papers.arxiv_2410_13558.reproducingKernel_symm`, and
  `Papers.arxiv_2410_13558.integral_reproducingKernel_self`: zonal spherical harmonic kernel
  `Ψ(S, T) = ∑ᵢ ψᵢ(S) conj(ψᵢ(T))`, Hermitian symmetry, and trace integral `d` (Eqs. (4.4)–(4.5)).
* `Papers.arxiv_2410_13558.replaceLastCol`,
  `Papers.arxiv_2410_13558.mul_replaceLastCol_isUpperTriangular`,
  `Papers.arxiv_2410_13558.isUnit_det_replaceLastCol`, and
  `Papers.arxiv_2410_13558.lastRow_eq_single_vecMul_replaceLastCol_inv`: bordered triangular
  system inversion solving for the last row of `D` (Eqs. (4.8)–(4.13)).
* `Papers.arxiv_2410_13558.aeval_symmetric_orthogonal_conj` and
  `Papers.arxiv_2410_13558.aeval_symmetric_isHermitian_eigenvalues_conj`: orthogonal congruence
  invariance of symmetric polynomials evaluated on matrix eigenvalues (Subsection 4.4).

## Source correspondence

* `inventiones.tex` Subsection 4.1 (lines 329–370):
  * Eqs. (4.1)–(4.3): `symmMatVecDim`, `symmMatPolyDim`, `symmMatToVec`, `card_upperTriIndex`,
    `sum_symmMatToVec_sq`, `sum_symmMatToVec_orthogonal_conj_sq`, `normalizeSystem`,
    `integral_normalizeSystem_mul_conj`.
* `inventiones.tex` Subsections 4.2–4.3 (lines 372–512):
  * Eqs. (4.4)–(4.5): `reproducingKernel`, `reproducingKernel_symm`,
    `reproducingKernel_self_eq_sum_normSq`, `integral_reproducingKernel_self`.
  * Eqs. (4.8)–(4.13): `replaceLastCol`, `mul_replaceLastCol_isUpperTriangular`,
    `isUnit_det_replaceLastCol`, `lastRow_vecMul_replaceLastCol`,
    `lastRow_eq_single_vecMul_replaceLastCol_inv`.
* `inventiones.tex` Subsection 4.4 (lines 514–526):
  * `charpoly_orthogonal_conj`, `aeval_symmetric_orthogonal_conj`,
    `aeval_symmetric_isHermitian_eigenvalues_conj`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_13558

open Filter Finset Matrix MeasureTheory MvPolynomial Polynomial
open scoped Matrix

/-! ### Subsection 4.1: Symmetric matrix vectorization and plethysm dimensions -/

section SymmMatVec

/-- Dimension `n(n + 1)/2` of the space of `n × n` symmetric matrices. -/
def symmMatVecDim (n : ℕ) : ℕ := n * (n + 1) / 2

theorem symmMatVecDim_def (n : ℕ) : symmMatVecDim n = n * (n + 1) / 2 := by rfl

/-- Dimension `C(n(n + 1)/2 + f - 1, f)` of the space of homogeneous degree-`f` polynomials in the
`n(n + 1)/2` independent entries of an `n × n` symmetric matrix. -/
def symmMatPolyDim (n f : ℕ) : ℕ := Nat.choose (symmMatVecDim n + f - 1) f

theorem symmMatPolyDim_def (n f : ℕ) :
    symmMatPolyDim n f = Nat.choose (symmMatVecDim n + f - 1) f := by rfl

/-- Factorial form `(n(n + 1)/2 + f - 1)! = symmMatPolyDim n f * f! * (n(n + 1)/2 - 1)!`
for `n ≥ 1`. -/
theorem symmMatPolyDim_mul_factorial {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    symmMatPolyDim n f * f.factorial * (symmMatVecDim n - 1).factorial =
      (symmMatVecDim n + f - 1).factorial := by
  have hdim : 1 ≤ symmMatVecDim n := by
    simp only [symmMatVecDim]; have h2 : 2 ≤ n * (n + 1) := by nlinarith
    omega
  have hsub : symmMatVecDim n + f - 1 - f = symmMatVecDim n - 1 := by omega
  have hle : f ≤ symmMatVecDim n + f - 1 := by omega
  simpa [symmMatPolyDim, hsub] using Nat.choose_mul_factorial_mul_factorial hle

/-- Isometric vectorization of an `n × n` matrix on upper-triangular indices `(i, j)` (`i ≤ j`),
sending diagonal entries `(i, i) ↦ S i i` and off-diagonal entries `(i, j)` (`i < j`) to
`√2 * S i j`. -/
noncomputable def symmMatToVec {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ :=
  fun p ↦ if p.1.1 = p.1.2 then S p.1.1 p.1.2 else Real.sqrt 2 * S p.1.1 p.1.2

theorem symmMatToVec_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    symmMatToVec S =
      fun p ↦ if p.1.1 = p.1.2 then S p.1.1 p.1.2 else Real.sqrt 2 * S p.1.1 p.1.2 := by rfl

@[simp]
theorem symmMatToVec_diag {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    symmMatToVec S ⟨(i, i), le_rfl⟩ = S i i := by simp [symmMatToVec]

@[simp]
theorem symmMatToVec_of_lt {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i < j) :
    symmMatToVec S ⟨(i, j), hij.le⟩ = Real.sqrt 2 * S i j := by simp [symmMatToVec, hij.ne]

private def upperTriSuccEquiv (n : ℕ) :
    {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} ≃
      Fin (n + 1) ⊕ {p : Fin n × Fin n // p.1 ≤ p.2} where
  toFun p :=
    if hi : p.1.1 = 0 then Sum.inl p.1.2
    else
      have hj : p.1.2 ≠ 0 := fun h0 ↦ hi (Fin.le_zero_iff.mp (h0 ▸ p.2))
      Sum.inr ⟨(p.1.1.pred hi, p.1.2.pred hj),
        Fin.succ_le_succ_iff.mp (by simpa [Fin.succ_pred] using p.2)⟩
  invFun
    | Sum.inl j => ⟨(0, j), Fin.zero_le j⟩
    | Sum.inr q => ⟨(q.1.1.succ, q.1.2.succ), Fin.succ_le_succ_iff.mpr q.2⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩; by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, Fin.succ_pred]
  right_inv x := by rcases x with j | ⟨⟨i', j'⟩, hij'⟩ <;> simp

/-- The number of upper-triangular pairs `(i, j)` with `i ≤ j` in `Fin n` equals
`symmMatVecDim n = n(n + 1)/2`. -/
theorem card_upperTriIndex (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = symmMatVecDim n := by
  induction n with
  | zero => simp [symmMatVecDim]
  | succ n ih =>
    rw [Fintype.card_congr (upperTriSuccEquiv n), Fintype.card_sum, Fintype.card_fin, ih]
    simp only [symmMatVecDim]
    have h1 : 2 * (n + 1) + n * (n + 1) = (n + 1) * (n + 1 + 1) := by ring
    omega

/-- For any real symmetric matrix `S`, the Euclidean norm squared of `symmMatToVec S` equals
`tr(S * Sᵀ) = ∑_{i,j} S_{i,j}²`. -/
theorem sum_symmMatToVec_sq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    ∑ p : {p : Fin n × Fin n // p.1 ≤ p.2}, (symmMatToVec S p) ^ 2 =
      Matrix.trace (S * Sᵀ) := by
  have htr : Matrix.trace (S * Sᵀ) = ∑ p : Fin n × Fin n, (S p.1 p.2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  let g : Fin n × Fin n → ℝ := fun p ↦
    (if p.1 = p.2 then S p.1 p.2 else Real.sqrt 2 * S p.1 p.2) ^ 2
  have hsub : ∑ p : {p : Fin n × Fin n // p.1 ≤ p.2}, (symmMatToVec S p) ^ 2 =
      ∑ p ∈ (univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2), g p :=
    (Finset.sum_subtype _ (fun _ ↦ by simp) g).symm
  rw [htr, hsub]
  have hsplit_le : (univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2) =
      (univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) ∪
        (univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) := by
    ext p; simp only [mem_filter, mem_univ, true_and, mem_union]; exact le_iff_eq_or_lt
  have hdisj1 : Disjoint (univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2)
      (univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.ne h1
  rw [hsplit_le, Finset.sum_union hdisj1]
  have hdiag : ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2), g p =
      ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2), (S p.1 p.2) ^ 2 :=
    Finset.sum_congr rfl fun p hp ↦ by simp [g, (mem_filter.mp hp).2]
  have hoff : ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), g p =
      2 * ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (S p.1 p.2) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (mem_filter.mp hp).2
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [g, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne), mul_pow, hsq2]
  rw [hdiag, hoff, two_mul]
  have hswap : ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (S p.1 p.2) ^ 2 =
      ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1), (S p.1 p.2) ^ 2 :=
    Finset.sum_bij (fun p _ ↦ Prod.swap p) (fun p hp ↦ by simpa [mem_filter] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun q hq ↦ ⟨Prod.swap q, by simpa [mem_filter] using hq, Prod.swap_swap q⟩)
      (fun p _ ↦ by
        have hsym : S p.2 p.1 = S p.1 p.2 := (congrFun (congrFun hS p.2) p.1).symm; simp [hsym])
  nth_rw 2 [hswap]; rw [← add_assoc, ← Finset.sum_union hdisj1]
  have hall : ((univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) ∪
      (univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)) ∪
        (univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) = univ := by
    ext p; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hdisj2 : Disjoint ((univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) ∪
      (univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2))
        (univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [mem_union, mem_filter, mem_univ, true_and] at hp1 hp2
    rcases hp1 with h | h
    · exact hp2.ne h.symm
    · exact lt_asymm h hp2
  rw [← Finset.sum_union hdisj2, hall]

/-- Orthogonal congruence `S ↦ U * S * Uᵀ` is an isometry for `symmMatToVec` on symmetric
matrices. -/
theorem sum_symmMatToVec_orthogonal_conj_sq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∑ p : {p : Fin n × Fin n // p.1 ≤ p.2}, (symmMatToVec (U * S * Uᵀ) p) ^ 2 =
      ∑ p : {p : Fin n × Fin n // p.1 ≤ p.2}, (symmMatToVec S p) ^ 2 := by
  have hconj_symm : (U * S * Uᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hS.eq, mul_assoc]
  rw [sum_symmMatToVec_sq hconj_symm, sum_symmMatToVec_sq hS]
  have hUTU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hU
  have h1 : (U * S * Uᵀ) * (U * S * Uᵀ)ᵀ = U * (S * (Uᵀ * U) * Sᵀ) * Uᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [mul_assoc]
  rw [h1, hUTU, mul_one, Matrix.trace_mul_comm]
  have h2 : Uᵀ * (U * (S * Sᵀ)) = (Uᵀ * U) * (S * Sᵀ) := by simp only [mul_assoc]
  rw [h2, hUTU, one_mul]

/-- Normalization `ψᵢ(S) = ρᵢ⁻¹/² φᵢ(S)` of an orthogonal family of complex-valued functions. -/
noncomputable def normalizeSystem {ι α : Type*} (ρ : ι → ℝ) (φ : ι → α → ℂ) (i : ι) (S : α) : ℂ :=
  ((Real.sqrt (ρ i))⁻¹ : ℝ) • φ i S

theorem normalizeSystem_def {ι α : Type*} (ρ : ι → ℝ) (φ : ι → α → ℂ) (i : ι) (S : α) :
    normalizeSystem ρ φ i S = ((Real.sqrt (ρ i))⁻¹ : ℝ) • φ i S := by rfl

/-- If `φ` is orthogonal in `L²(μ)` with positive squared norms `ρ i > 0`, then
`normalizeSystem ρ φ` is orthonormal in `L²(μ)`. -/
theorem integral_normalizeSystem_mul_conj {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (φ : ι → α → ℂ)
    (horth : ∀ i j, ∫ S, φ i S * starRingEnd ℂ (φ j S) ∂μ = if i = j then (ρ i : ℂ) else 0)
    (i j : ι) :
    ∫ S, normalizeSystem ρ φ i S * starRingEnd ℂ (normalizeSystem ρ φ j S) ∂μ =
      if i = j then 1 else 0 := by
  have hfun :
      (fun S ↦ normalizeSystem ρ φ i S * starRingEnd ℂ (normalizeSystem ρ φ j S)) =
        fun S ↦ (((Real.sqrt (ρ i))⁻¹ * (Real.sqrt (ρ j))⁻¹ : ℝ) : ℂ) *
          (φ i S * starRingEnd ℂ (φ j S)) := by
    ext S; simp only [normalizeSystem, Complex.real_smul, map_mul, Complex.conj_ofReal,
      Complex.ofReal_mul]; ring
  rw [hfun, MeasureTheory.integral_const_mul, horth i j]
  split_ifs with hij
  · subst hij
    have hsq : (Real.sqrt (ρ i))⁻¹ * (Real.sqrt (ρ i))⁻¹ * ρ i = 1 := by
      rw [← sq, inv_pow, Real.sq_sqrt (hρ i).le, inv_mul_cancel₀ (hρ i).ne']
    rw [← Complex.ofReal_mul, hsq, Complex.ofReal_one]
  · simp

end SymmMatVec

/-! ### Subsections 4.2–4.3: Spherical harmonic reproducing kernel and triangular systems -/

section ReproducingKernelAndTriangular

/-- Zonal spherical harmonic reproducing kernel `Ψ(S, T) = ∑ᵢ ψᵢ(S) conj(ψᵢ(T))` associated to
an orthonormal basis `ψ : Fin d → α → ℂ`. -/
def reproducingKernel {d : ℕ} {α : Type*} (ψ : Fin d → α → ℂ) (S T : α) : ℂ :=
  ∑ i : Fin d, ψ i S * starRingEnd ℂ (ψ i T)

theorem reproducingKernel_def {d : ℕ} {α : Type*} (ψ : Fin d → α → ℂ) (S T : α) :
    reproducingKernel ψ S T = ∑ i : Fin d, ψ i S * starRingEnd ℂ (ψ i T) := by rfl

/-- Hermitian symmetry `Ψ(T, S) = conj(Ψ(S, T))` of the reproducing kernel. -/
theorem reproducingKernel_symm {d : ℕ} {α : Type*} (ψ : Fin d → α → ℂ) (S T : α) :
    reproducingKernel ψ T S = starRingEnd ℂ (reproducingKernel ψ S T) := by
  simp only [reproducingKernel, map_sum, map_mul, starRingEnd_self_apply]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- On the diagonal `T = S`, `Ψ(S, S) = ∑ᵢ ‖ψᵢ(S)‖²` is real and nonnegative. -/
theorem reproducingKernel_self_eq_sum_normSq {d : ℕ} {α : Type*} (ψ : Fin d → α → ℂ) (S : α) :
    reproducingKernel ψ S S = ∑ i : Fin d, (Complex.normSq (ψ i S) : ℂ) := by
  simp only [reproducingKernel]; refine Finset.sum_congr rfl fun i _ ↦ Complex.mul_conj _

/-- The imaginary part of `reproducingKernel ψ S S` vanishes. -/
@[simp]
theorem reproducingKernel_self_im {d : ℕ} {α : Type*} (ψ : Fin d → α → ℂ) (S : α) :
    (reproducingKernel ψ S S).im = 0 := by rw [reproducingKernel_self_eq_sum_normSq]; simp

/-- The real part of `reproducingKernel ψ S S` is nonnegative. -/
theorem reproducingKernel_self_re_nonneg {d : ℕ} {α : Type*} (ψ : Fin d → α → ℂ) (S : α) :
    0 ≤ (reproducingKernel ψ S S).re := by
  rw [reproducingKernel_self_eq_sum_normSq, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using Complex.normSq_nonneg (ψ i S)

/-- Trace integral `∫ S, Ψ(S, S) ∂μ = d` for an `L²(μ)`-orthonormal system
`ψ : Fin d → α → ℂ`. -/
theorem integral_reproducingKernel_self {d : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ψ : Fin d → α → ℂ)
    (hint : ∀ i : Fin d, Integrable (fun S ↦ ψ i S * starRingEnd ℂ (ψ i S)) μ)
    (hnorm : ∀ i : Fin d, ∫ S, ψ i S * starRingEnd ℂ (ψ i S) ∂μ = 1) :
    ∫ S, reproducingKernel ψ S S ∂μ = (d : ℂ) := by
  have hsum : ∀ s : Finset (Fin d),
      Integrable (fun S ↦ ∑ i ∈ s, ψ i S * starRingEnd ℂ (ψ i S)) μ ∧
      ∫ S, ∑ i ∈ s, ψ i S * starRingEnd ℂ (ψ i S) ∂μ =
        ∑ i ∈ s, ∫ S, ψ i S * starRingEnd ℂ (ψ i S) ∂μ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint a).add ih.1, by rw [MeasureTheory.integral_add (hint a) ih.1, ih.2]⟩
  simp only [reproducingKernel]; rw [(hsum Finset.univ).2]; simp [hnorm]

/-- If `reproducingKernel ψ S S` is constant equal to `c`, then `c * μ.real univ = d`. -/
theorem reproducingKernel_const_diag {d : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ψ : Fin d → α → ℂ) (c : ℂ)
    (hconst : ∀ S : α, reproducingKernel ψ S S = c)
    (hint : ∀ i : Fin d, Integrable (fun S ↦ ψ i S * starRingEnd ℂ (ψ i S)) μ)
    (hnorm : ∀ i : Fin d, ∫ S, ψ i S * starRingEnd ℂ (ψ i S) ∂μ = 1) :
    c * (μ.real Set.univ : ℂ) = (d : ℂ) := by
  have h1 := integral_reproducingKernel_self μ ψ hint hnorm
  simp only [hconst, MeasureTheory.integral_const] at h1
  rw [Complex.real_smul, mul_comm] at h1; exact h1

/-- Bordered matrix `B_k` obtained from a `(k + 1) × (k + 1)` matrix `B` by replacing its last
column with `α`. -/
def replaceLastCol {k : ℕ} {R : Type*} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (α : Fin (k + 1) → R) : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of fun i j ↦ if j = Fin.last k then α i else B i j

theorem replaceLastCol_def {k : ℕ} {R : Type*} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (α : Fin (k + 1) → R) :
    replaceLastCol B α = Matrix.of fun i j ↦ if j = Fin.last k then α i else B i j := by rfl

@[simp]
theorem replaceLastCol_last {k : ℕ} {R : Type*} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (α : Fin (k + 1) → R) (i : Fin (k + 1)) :
    replaceLastCol B α i (Fin.last k) = α i := by simp [replaceLastCol]

@[simp]
theorem replaceLastCol_of_ne {k : ℕ} {R : Type*} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (α : Fin (k + 1) → R) (i : Fin (k + 1)) {j : Fin (k + 1)} (hj : j ≠ Fin.last k) :
    replaceLastCol B α i j = B i j := by simp [replaceLastCol, hj]

/-- Multiplying the lower-triangular transition matrix `D` by the bordered matrix
`replaceLastCol B α` yields an upper-triangular matrix `K'` whose last diagonal entry is
`N (Fin.last k)`. -/
theorem mul_replaceLastCol_isUpperTriangular {k : ℕ} {R : Type*} [CommRing R]
    {D B : Matrix (Fin (k + 1)) (Fin (k + 1)) R} {α N : Fin (k + 1) → R}
    (hDB_upper : ∀ i j : Fin (k + 1), j < i → (D * B) i j = 0)
    (hDα : D *ᵥ α = N) :
    (∀ i j : Fin (k + 1), j < i → (D * replaceLastCol B α) i j = 0) ∧
      (D * replaceLastCol B α) (Fin.last k) (Fin.last k) = N (Fin.last k) := by
  have hlast_col : ∀ i : Fin (k + 1), (D * replaceLastCol B α) i (Fin.last k) = N i := by
    intro i; rw [← hDα]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, replaceLastCol]
  have hother_col : ∀ (i j : Fin (k + 1)), j ≠ Fin.last k →
      (D * replaceLastCol B α) i j = (D * B) i j := fun i j hj ↦ by
    simp [Matrix.mul_apply, replaceLastCol, hj]
  refine ⟨fun i j hji ↦ ?_, hlast_col (Fin.last k)⟩
  have hj_ne : j ≠ Fin.last k := fun h ↦ not_lt_of_ge (Fin.le_last i) (h ▸ hji)
  rw [hother_col i j hj_ne, hDB_upper i j hji]

/-- Under `D` lower-triangular with nonzero diagonal, `B.PosDef`, `D * B` upper-triangular,
`D *ᵥ α = N`, and `N (Fin.last k) ≠ 0`, the bordered matrix `replaceLastCol B α` has unit
determinant. -/
theorem isUnit_det_replaceLastCol {k : ℕ}
    {D B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {α N : Fin (k + 1) → ℝ}
    (hD_lower : ∀ i j : Fin (k + 1), i < j → D i j = 0)
    (hD_diag : ∀ i : Fin (k + 1), D i i ≠ 0)
    (hB_pos : B.PosDef)
    (hDB_upper : ∀ i j : Fin (k + 1), j < i → (D * B) i j = 0)
    (hDα : D *ᵥ α = N)
    (hN_last : N (Fin.last k) ≠ 0) :
    IsUnit (replaceLastCol B α).det := by
  have hD_tri : D.IsLowerTriangular := fun i j hij ↦ hD_lower i j hij
  have hD_det_ne : D.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular D hD_tri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hD_diag i
  have hB_det_ne : B.det ≠ 0 := hB_pos.det_pos.ne'
  have hDB_tri : (D * B).IsUpperTriangular := fun i j hij ↦ hDB_upper i j hij
  have hDB_diag : ∀ j : Fin (k + 1), (D * B) j j ≠ 0 := by
    have hprod : ∏ j : Fin (k + 1), (D * B) j j ≠ 0 := by
      rw [← Matrix.det_of_isUpperTriangular hDB_tri, Matrix.det_mul]
      exact mul_ne_zero hD_det_ne hB_det_ne
    exact fun j ↦ Finset.prod_ne_zero_iff.mp hprod j (Finset.mem_univ j)
  obtain ⟨hK_upper, hK_last⟩ := mul_replaceLastCol_isUpperTriangular hDB_upper hDα
  have hK_tri : (D * replaceLastCol B α).IsUpperTriangular := fun i j hij ↦ hK_upper i j hij
  have hK_det_ne : (D * replaceLastCol B α).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hK_tri]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    by_cases hj : j = Fin.last k
    · subst hj; rwa [hK_last]
    · have hentry : (D * replaceLastCol B α) j j = (D * B) j j := by
        simp [Matrix.mul_apply, replaceLastCol, hj]
      rw [hentry]; exact hDB_diag j
  rw [Matrix.det_mul] at hK_det_ne
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hK_det_ne)

/-- Forward row-vector identity `(D (Fin.last k)) ᵥ* replaceLastCol B α =
Pi.single (Fin.last k) (N (Fin.last k))` for the last row of `D`. -/
theorem lastRow_vecMul_replaceLastCol {k : ℕ} {R : Type*} [CommRing R]
    {D B : Matrix (Fin (k + 1)) (Fin (k + 1)) R} {α N : Fin (k + 1) → R}
    (hDB_upper : ∀ i j : Fin (k + 1), j < i → (D * B) i j = 0)
    (hDα : D *ᵥ α = N) :
    (D (Fin.last k)) ᵥ* replaceLastCol B α = Pi.single (Fin.last k) (N (Fin.last k)) := by
  obtain ⟨hK_upper, hK_last⟩ := mul_replaceLastCol_isUpperTriangular hDB_upper hDα
  ext j
  have hrow : ((D (Fin.last k)) ᵥ* replaceLastCol B α) j =
      (D * replaceLastCol B α) (Fin.last k) j := by
    simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]
  rw [hrow]
  by_cases hj : j = Fin.last k
  · subst hj; simp [hK_last]
  · have hlt : j < Fin.last k := lt_of_le_of_ne (Fin.le_last j) hj
    simp [hj, hK_upper (Fin.last k) j hlt]

/-- Explicit bordered inversion formula `(d_{k,1}, ..., d_{k,k}) = (0, ..., 0, N_k) B_k⁻¹`
recovering the last row of `D`. -/
theorem lastRow_eq_single_vecMul_replaceLastCol_inv {k : ℕ}
    {D B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {α N : Fin (k + 1) → ℝ}
    (hD_lower : ∀ i j : Fin (k + 1), i < j → D i j = 0)
    (hD_diag : ∀ i : Fin (k + 1), D i i ≠ 0)
    (hB_pos : B.PosDef)
    (hDB_upper : ∀ i j : Fin (k + 1), j < i → (D * B) i j = 0)
    (hDα : D *ᵥ α = N)
    (hN_last : N (Fin.last k) ≠ 0) :
    D (Fin.last k) =
      Pi.single (Fin.last k) (N (Fin.last k)) ᵥ* (replaceLastCol B α)⁻¹ := by
  have hunit := isUnit_det_replaceLastCol hD_lower hD_diag hB_pos hDB_upper hDα hN_last
  rw [← lastRow_vecMul_replaceLastCol hDB_upper hDα, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ hunit, Matrix.vecMul_one]

end ReproducingKernelAndTriangular

/-! ### Subsection 4.4: Orthogonal congruence invariance of symmetric polynomials -/

section OrthogonalInvariance

/-- Orthogonal congruence `S ↦ U * S * Uᵀ` preserves the characteristic polynomial of any
square matrix `S`. -/
theorem charpoly_orthogonal_conj {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (U * S * Uᵀ).charpoly = S.charpoly := by
  have hUTU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hU
  have hU_det : U.det ≠ 0 := by
    have hdet2 : U.det * U.det = 1 := by
      have h := congrArg Matrix.det hUTU; simpa [Matrix.det_mul, Matrix.det_transpose] using h
    exact left_ne_zero_of_mul_eq_one hdet2
  refine Matrix.charpoly_eq_of_mul_eq_mul hU_det ?_
  calc (U * S * Uᵀ) * U = U * S * (Uᵀ * U) := by simp only [mul_assoc]
    _ = U * S := by rw [hUTU, mul_one]

/-- Two finite real tuples whose monic linear factor products `∏ᵢ (X - C (λᵢ))` agree have the
same multiset of values. -/
theorem multiset_eq_of_prod_X_sub_C_eq {n : ℕ} {e₁ e₂ : Fin n → ℝ}
    (h : ∏ i : Fin n, (Polynomial.X - Polynomial.C (e₁ i)) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (e₂ i))) :
    Multiset.map e₁ Finset.univ.val = Multiset.map e₂ Finset.univ.val := by
  have hprod : ∀ e : Fin n → ℝ,
      ((Multiset.map e Finset.univ.val).map fun a ↦ Polynomial.X - Polynomial.C a).prod =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (e i)) := fun e ↦ by
    rw [Multiset.map_map]; rfl
  have h1 : ((Multiset.map e₁ Finset.univ.val).map fun a ↦ Polynomial.X - Polynomial.C a).prod =
      ((Multiset.map e₂ Finset.univ.val).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [hprod e₁, hprod e₂, h]
  have hr := congrArg Polynomial.roots h1
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hr

private theorem exists_perm_comp_eq_fin {n : ℕ} {e₁ e₂ : Fin n → ℝ}
    (h : Multiset.map e₁ Finset.univ.val = Multiset.map e₂ Finset.univ.val) :
    ∃ σ : Equiv.Perm (Fin n), e₂ ∘ σ = e₁ := by
  have hcard : ∀ b : ℝ,
      Fintype.card {x : Fin n // e₁ x = b} = Fintype.card {x : Fin n // e₂ x = b} := by
    intro b; have hb := congrArg (Multiset.count b) h
    rw [Multiset.count_map, Multiset.count_map] at hb
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [Finset.card, Finset.filter_val, eq_comm (a := b)] using hb
  exact ⟨Equiv.ofFiberEquiv fun b ↦ Fintype.equivOfCardEq (hcard b),
    funext fun x ↦ Equiv.ofFiberEquiv_map _ x⟩

/-- Any symmetric polynomial `P : MvPolynomial (Fin n) ℝ` takes the same value on any two
tuples `e₁, e₂ : Fin n → ℝ` with the same characteristic polynomial `∏ᵢ (X - C (eᵢ))`. -/
theorem aeval_symmetric_eq_of_charpoly_eq {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsSymmetric) {e₁ e₂ : Fin n → ℝ}
    (h : ∏ i : Fin n, (Polynomial.X - Polynomial.C (e₁ i)) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (e₂ i))) :
    MvPolynomial.aeval e₂ P = MvPolynomial.aeval e₁ P := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_fin (multiset_eq_of_prod_X_sub_C_eq h)
  rw [← hσ, ← MvPolynomial.aeval_rename, hP σ]

/-- Orthogonal congruence invariance of symmetric polynomials: if `P.IsSymmetric`, `S` has
eigenvalues `e₁`, `U ∈ O(n)`, and `U * S * Uᵀ` has eigenvalues `e₂`, then
`MvPolynomial.aeval e₂ P = MvPolynomial.aeval e₁ P`. -/
theorem aeval_symmetric_orthogonal_conj {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsSymmetric) (S : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {e₁ e₂ : Fin n → ℝ}
    (he₁ : S.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (e₁ i)))
    (he₂ : (U * S * Uᵀ).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (e₂ i))) :
    MvPolynomial.aeval e₂ P = MvPolynomial.aeval e₁ P := by
  refine aeval_symmetric_eq_of_charpoly_eq hP ?_
  rw [← he₁, ← he₂, charpoly_orthogonal_conj S hU]

private theorem charpoly_isHermitian_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (hA.eigenvalues i)) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mem : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.spectral_theorem
  conv_lhs => rw [hspec]
  rw [charpoly_orthogonal_conj _ hU_mem, Matrix.charpoly_diagonal]

/-- Spectral-theorem invariance: for a symmetric matrix `S` and `U ∈ O(n)`, any symmetric
polynomial `P : MvPolynomial (Fin n) ℝ` satisfies
`MvPolynomial.aeval hT.eigenvalues P = MvPolynomial.aeval hS.eigenvalues P` where `T = U * S * Uᵀ`.
-/
theorem aeval_symmetric_isHermitian_eigenvalues_conj {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsSymmetric) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    let hS' : S.IsHermitian := hS
    let hT' : (U * S * Uᵀ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, mul_assoc]
    MvPolynomial.aeval hT'.eigenvalues P = MvPolynomial.aeval hS'.eigenvalues P := by
  dsimp only
  have hT' : (U * S * Uᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, mul_assoc]
  exact aeval_symmetric_orthogonal_conj hP S hU
    (charpoly_isHermitian_eq hS) (charpoly_isHermitian_eq hT')

end OrthogonalInvariance

end Papers.arxiv_2410_13558
