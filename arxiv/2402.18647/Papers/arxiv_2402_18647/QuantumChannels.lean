module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid R. Asadi, Eric Culf, Alex May, "Rank
   lower bounds on non-local quantum computation", arXiv:2402.18647,
   https://arxiv.org/abs/2402.18647. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Quantum channels, trace norm, Jordan decomposition, and Stinespring dilation

Finite-dimensional quantum channels (CPTP maps in Kraus representation), trace-norm properties,
Jordan decomposition of Hermitian matrices, Stinespring isometries, complementary channels, and
minimal Choi-spectral Kraus dilations for the formalization of Asadi, Culf, and May,
*Rank lower bounds on non-local quantum computation* (`arXiv:2402.18647`).

## Main definitions

* `Papers.arxiv_2402_18647.QuantumChannel`: finite-dimensional CPTP map via Kraus operators.
* `Papers.arxiv_2402_18647.QuantumChannel.stinespringIsometry`: Stinespring dilation isometry.
* `Papers.arxiv_2402_18647.QuantumChannel.complementaryChannel`: complementary channel to the
  Stinespring environment.
* `Papers.arxiv_2402_18647.QuantumChannel.minimalKraus`: canonical Choi-spectral Kraus
  representation with `|κ| · |ι|` Kraus operators.

## Main results

* `Papers.arxiv_2402_18647.traceNorm_of_isDensityMatrix`,
  `Papers.arxiv_2402_18647.traceNorm_sub_comm`: basic trace-norm identities for density matrices
  and matrix differences.
* `Papers.arxiv_2402_18647.exists_jordan_decomp`: Jordan decomposition of a Hermitian matrix
  into positive and negative semidefinite parts with trace-norm additivity.
* `Papers.arxiv_2402_18647.QuantumChannel.traceNorm_apply_le_of_isHermitian`: trace-norm
  contractivity of quantum channels on Hermitian operators.
* `Papers.arxiv_2402_18647.QuantumChannel.apply_minimalKraus`: every channel admits an
  extensionally equal Kraus representation with `|κ| · |ι|` operators.
-/

public section

namespace Papers.arxiv_2402_18647

open Matrix Cslib.Quantum Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Private matrix helpers -/

private theorem posSemidef_sum {ι α : Type*} (s : Finset α)
    (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem kronecker_sum_left {m n p q α : Type*} (s : Finset α)
    (f : α → Matrix m n ℂ) (B : Matrix p q ℂ) :
    (∑ a ∈ s, f a) ⊗ₖ B = ∑ a ∈ s, (f a ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

private theorem kronecker_sum_right {m n p q α : Type*} (s : Finset α)
    (A : Matrix m n ℂ) (g : α → Matrix p q ℂ) :
    A ⊗ₖ (∑ a ∈ s, g a) = ∑ a ∈ s, (A ⊗ₖ g a) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]

private theorem ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨hr, rfl⟩

private theorem posSemidef_mul_self_of_posSemidef {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : (A * A).PosSemidef := by
  simpa only [hA.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self A

/-- Explicit spectral decomposition of a Hermitian complex matrix. -/
theorem exists_spectral_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ (U : Matrix ι ι ℂ) (ev : ι → ℝ),
      Uᴴ * U = 1 ∧
      H = U * (diagonal fun i => (ev i : ℂ)) * Uᴴ ∧
      (H.PosSemidef → ∀ i, 0 ≤ ev i) := by
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues,
    (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.prop, ?_,
    fun hpos i => hpos.eigenvalues_nonneg i⟩
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
  exact h

/-- Entrywise formula for `U * diagonal d * Uᴴ`. -/
theorem mul_diagonal_mul_conjTranspose_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (d : ι → ℂ) (i j : ι) :
    (U * diagonal d * Uᴴ) i j = ∑ k, U i k * d k * star (U j k) := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, conjTranspose_apply]

/-! ### Trace norm and Hermitian Jordan decomposition -/

section TraceNormAPI

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The trace norm of any matrix is nonnegative. -/
theorem traceNorm_nonneg (A : Matrix ι κ ℂ) : 0 ≤ A.traceNorm := by
  unfold Matrix.traceNorm
  have hpos : (CFC.sqrt (Aᴴ * A)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have htr : 0 ≤ (CFC.sqrt (Aᴴ * A)).trace := hpos.trace_nonneg
  exact (Complex.nonneg_iff.mp htr).1

/-- The trace norm of the zero matrix is zero. -/
@[simp] theorem traceNorm_zero : (0 : Matrix ι κ ℂ).traceNorm = 0 := by
  unfold Matrix.traceNorm
  simp

variable [DecidableEq ι]

/-- The trace norm of a positive semidefinite matrix equals the real part of its trace. -/
theorem traceNorm_of_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.traceNorm = A.trace.re := by
  unfold Matrix.traceNorm
  have hsq : Aᴴ * A = A * A := by rw [hA.isHermitian.eq]
  rw [hsq]
  have hrt : CFC.sqrt (A * A) = A :=
    (CFC.sqrt_eq_iff (A * A) A (posSemidef_mul_self_of_posSemidef hA).nonneg hA.nonneg).mpr rfl
  rw [hrt]

/-- The trace norm of any density matrix is `1`. -/
theorem traceNorm_of_isDensityMatrix {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ρ.traceNorm = 1 := by
  rw [traceNorm_of_posSemidef hρ.posSemidef, hρ.trace_eq_one, Complex.one_re]

/-- Triangle inequality for the trace norm on square matrices. -/
theorem traceNorm_add_le (A B : Matrix ι ι ℂ) :
    (A + B).traceNorm ≤ A.traceNorm + B.traceNorm := by
  obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace (A + B)
  have hA := Matrix.re_trace_conjTranspose_mul_le_traceNorm A U hU
  have hB := Matrix.re_trace_conjTranspose_mul_le_traceNorm B U hU
  rw [← hmax, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  linarith

/-- Negation preserves the trace norm on square matrices. -/
@[simp] theorem traceNorm_neg (A : Matrix ι ι ℂ) : (-A).traceNorm = A.traceNorm := by
  unfold Matrix.traceNorm
  simp

/-- Symmetry of the trace norm of a difference. -/
theorem traceNorm_sub_comm (A B : Matrix ι ι ℂ) : (A - B).traceNorm = (B - A).traceNorm := by
  rw [← traceNorm_neg, neg_sub]

/-- Nonnegative real scalar multiplication pulls out of the trace norm. -/
theorem traceNorm_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℂ) :
    (c • A).traceNorm = c * A.traceNorm := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  apply le_antisymm
  · obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace (c • A)
    have hA := Matrix.re_trace_conjTranspose_mul_le_traceNorm A U hU
    rw [← hmax, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  · obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace A
    have hcA := Matrix.re_trace_conjTranspose_mul_le_traceNorm (c • A) U hU
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hmax] at hcA
    exact hcA

/-- The trace norm of `A` is zero if and only if `A = 0`. -/
theorem traceNorm_eq_zero_iff (A : Matrix ι ι ℂ) : A.traceNorm = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hzero : CFC.sqrt (Aᴴ * A) = 0 := by
      have hpos : (CFC.sqrt (Aᴴ * A)).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      have htr : (CFC.sqrt (Aᴴ * A)).trace = 0 := by
        apply Complex.ext
        · exact h
        · exact (Complex.nonneg_iff.mp hpos.trace_nonneg).2.symm
      have hsq : (CFC.sqrt (Aᴴ * A) * (1 : Matrix ι ι ℂ)).trace = 0 := by
        simpa using htr
      have hmul := (Matrix.PosSemidef.trace_mul_eq_zero_iff hpos Matrix.PosSemidef.one).mp hsq
      simpa using hmul
    have hAA : Aᴴ * A = 0 := by
      have h1 := CFC.sqrt_mul_sqrt_self (Aᴴ * A) (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
      rw [hzero, Matrix.zero_mul] at h1
      exact h1.symm
    ext i j
    have hdiag : (Aᴴ * A) j j = 0 := by rw [hAA]; rfl
    rw [Matrix.mul_apply] at hdiag
    have hre : (∑ k, star (A k j) * A k j).re = 0 := by
      simpa [conjTranspose_apply] using congrArg Complex.re hdiag
    have hsum : ∑ k, Complex.normSq (A k j) = 0 := by
      rw [← hre, Complex.re_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply]
      ring
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp hsum i
      (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hi
  · rintro rfl; exact traceNorm_zero

/-- Conjugation by a rectangular isometry preserves the trace norm of square matrices. -/
theorem traceNorm_conj_isometry {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1) (A : Matrix ι ι ℂ) :
    (V * A * Vᴴ).traceNorm = A.traceNorm := by
  have h1 : (V * A * Vᴴ)ᴴ * (V * A * Vᴴ) = V * (Aᴴ * A) * Vᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  have hpos : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hsqrt : CFC.sqrt (V * (Aᴴ * A) * Vᴴ) = V * CFC.sqrt (Aᴴ * A) * Vᴴ := by
    have hnonneg : (V * CFC.sqrt (Aᴴ * A) * Vᴴ).PosSemidef :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).mul_mul_conjTranspose_same V
    have hprod : (V * CFC.sqrt (Aᴴ * A) * Vᴴ) * (V * CFC.sqrt (Aᴴ * A) * Vᴴ) =
        V * (Aᴴ * A) * Vᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul,
        ← Matrix.mul_assoc (CFC.sqrt (Aᴴ * A)),
        CFC.sqrt_mul_sqrt_self _ hpos.nonneg]
      simp only [Matrix.mul_assoc]
    exact (CFC.sqrt_eq_iff _ _ (hpos.mul_mul_conjTranspose_same V).nonneg hnonneg.nonneg).mpr hprod
  unfold Matrix.traceNorm
  rw [h1, hsqrt, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

/-- The trace norm of a real diagonal matrix is the `ℓ¹` sum of its diagonal entries. -/
theorem traceNorm_diagonal_real (d : ι → ℝ) :
    (diagonal fun i => (d i : ℂ)).traceNorm = ∑ i, |d i| := by
  set D : Matrix ι ι ℂ := diagonal fun i => (d i : ℂ)
  set A : Matrix ι ι ℂ := diagonal fun i => ((|d i| : ℝ) : ℂ)
  have hApos : A.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact ofReal_nonneg_complex (abs_nonneg (d i))
  have hDh : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hDsq : Dᴴ * D = A * A := by
    rw [hDh, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    have hsq : d i * d i = |d i| * |d i| := by rw [← sq, ← sq, sq_abs]
    exact_mod_cast hsq
  have hsqrt : CFC.sqrt (Dᴴ * D) = A := by
    rw [hDsq]
    exact (CFC.sqrt_eq_iff (A * A) A (posSemidef_mul_self_of_posSemidef hApos).nonneg
      hApos.nonneg).mpr rfl
  unfold Matrix.traceNorm
  rw [hsqrt, Matrix.trace_diagonal, Complex.re_sum]
  exact sum_congr rfl fun i _ => Complex.ofReal_re _

/-- **Jordan decomposition of Hermitian matrices**: every Hermitian matrix `H` decomposes as
`H = P - Q` with `P, Q` positive semidefinite and `H.traceNorm = P.trace.re + Q.trace.re`.
When `H.trace = 0`, both parts have trace `H.traceNorm / 2`. -/
theorem exists_jordan_decomp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ P Q : Matrix ι ι ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ H = P - Q ∧
      H.traceNorm = P.trace.re + Q.trace.re ∧
      (H.trace = 0 → P.trace.re = H.traceNorm / 2 ∧ Q.trace.re = H.traceNorm / 2) := by
  obtain ⟨U, ev, hUU', hspec, _⟩ := exists_spectral_decomp hH
  let Dp : Matrix ι ι ℂ := diagonal fun i => ((max (ev i) 0 : ℝ) : ℂ)
  let Dm : Matrix ι ι ℂ := diagonal fun i => ((max (-ev i) 0 : ℝ) : ℂ)
  let P : Matrix ι ι ℂ := U * Dp * Uᴴ
  let Q : Matrix ι ι ℂ := U * Dm * Uᴴ
  have hDp : Dp.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact ofReal_nonneg_complex (le_max_right _ _)
  have hDm : Dm.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact ofReal_nonneg_complex (le_max_right _ _)
  have hP : P.PosSemidef := hDp.mul_mul_conjTranspose_same U
  have hQ : Q.PosSemidef := hDm.mul_mul_conjTranspose_same U
  have hsub : (diagonal fun i => (ev i : ℂ)) = Dp - Dm := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Dp, Dm, Matrix.sub_apply, diagonal_apply_eq]
      exact_mod_cast (max_zero_sub_max_neg_zero_eq_self (ev i)).symm
    · simp [Dp, Dm, hij]
  have hHPQ : H = P - Q := by
    rw [hspec, hsub, Matrix.mul_sub, Matrix.sub_mul]
  have hPtr : P.trace.re = ∑ i, max (ev i) 0 := by
    change (U * Dp * Uᴴ).trace.re = _
    rw [Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    exact sum_congr rfl fun i _ => Complex.ofReal_re _
  have hQtr : Q.trace.re = ∑ i, max (-ev i) 0 := by
    change (U * Dm * Uᴴ).trace.re = _
    rw [Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    exact sum_congr rfl fun i _ => Complex.ofReal_re _
  have htn : H.traceNorm = P.trace.re + Q.trace.re := by
    rw [hspec, traceNorm_conj_isometry hUU', traceNorm_diagonal_real, hPtr, hQtr,
      ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total 0 (ev i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
  refine ⟨P, Q, hP, hQ, hHPQ, htn, fun htr => ?_⟩
  have hdiff : P.trace.re - Q.trace.re = 0 := by
    have := congrArg (fun M => M.trace.re) hHPQ
    rw [htr, Complex.zero_re, Matrix.trace_sub, Complex.sub_re] at this
    exact this.symm
  constructor <;> linarith

/-- Trace norm of a Kronecker product `A ⊗ₖ B` with `A` positive semidefinite and `B` Hermitian. -/
theorem traceNorm_kronecker_of_posSemidef_isHermitian {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    (A ⊗ₖ B).traceNorm = A.trace.re * B.traceNorm := by
  obtain ⟨UA, evA, hUA, hspecA, hevA⟩ := exists_spectral_decomp hA.isHermitian
  obtain ⟨UB, evB, hUB, hspecB, _⟩ := exists_spectral_decomp hB
  have hUAB : (UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ UB) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUA, hUB, one_kronecker_one]
  have hdiagkr : (diagonal fun i => (evA i : ℂ)) ⊗ₖ (diagonal fun j => (evB j : ℂ)) =
      diagonal fun p : ι × κ => ((evA p.1 * evB p.2 : ℝ) : ℂ) := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    by_cases h1 : i = i' <;> by_cases h2 : j = j'
    · subst h1; subst h2; simp
    · simp [h2]
    · simp [h1]
    · simp [h1]
  have hkr : A ⊗ₖ B = (UA ⊗ₖ UB) *
      (diagonal fun p : ι × κ => ((evA p.1 * evB p.2 : ℝ) : ℂ)) * (UA ⊗ₖ UB)ᴴ := by
    rw [hspecA, hspecB, conjTranspose_kronecker, ← hdiagkr, mul_kronecker_mul, mul_kronecker_mul]
  rw [hkr, traceNorm_conj_isometry hUAB, traceNorm_diagonal_real]
  rw [hspecB, traceNorm_conj_isometry hUB, traceNorm_diagonal_real]
  have hAtr : A.trace.re = ∑ i, evA i := by
    rw [hspecA, Matrix.trace_mul_cycle, hUA, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    exact sum_congr rfl fun i _ => Complex.ofReal_re _
  rw [hAtr, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [abs_mul, abs_of_nonneg (hevA hA i)]

end TraceNormAPI

/-! ### Finite-dimensional quantum channels (CPTP maps) -/

/-- A finite-dimensional **quantum channel** (completely positive trace-preserving linear map)
from `Matrix ι ι ℂ` to `Matrix κ κ ℂ`, presented by a finite Kraus family `K_a` with
`∑ a, K_aᴴ * K_a = 1`. -/
structure QuantumChannel (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] where
  /-- Number of Kraus operators. -/
  numKraus : ℕ
  /-- The Kraus operators `K_a : Matrix κ ι ℂ`. -/
  kraus : Fin numKraus → Matrix κ ι ℂ
  /-- Trace-preservation condition `∑ a, K_aᴴ * K_a = 1`. -/
  tracePreserving : ∑ a, (kraus a)ᴴ * kraus a = 1

namespace QuantumChannel

section Basic

variable {ι κ μ ν : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]

/-- Action of a quantum channel as a `ℂ`-linear map `ρ ↦ ∑ a, K_a ρ K_aᴴ`. -/
def apply (Φ : QuantumChannel ι κ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun ρ := ∑ a, Φ.kraus a * ρ * (Φ.kraus a)ᴴ
  map_add' ρ σ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]

/-- Evaluation formula for `QuantumChannel.apply`. -/
theorem apply_eq (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    Φ.apply ρ = ∑ a, Φ.kraus a * ρ * (Φ.kraus a)ᴴ := by
  rfl

/-- Quantum channels preserve positive semidefiniteness. -/
theorem posSemidef_apply (Φ : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (Φ.apply ρ).PosSemidef := by
  rw [apply_eq]
  exact posSemidef_sum Finset.univ _ fun a _ => hρ.mul_mul_conjTranspose_same (Φ.kraus a)

/-- Quantum channels preserve Hermiticity. -/
theorem isHermitian_apply (Φ : QuantumChannel ι κ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (Φ.apply H).IsHermitian := by
  rw [apply_eq]
  change (∑ a, Φ.kraus a * H * (Φ.kraus a)ᴴ)ᴴ = _
  rw [conjTranspose_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]

/-- Quantum channels preserve the trace. -/
theorem trace_apply (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    (Φ.apply ρ).trace = ρ.trace := by
  rw [apply_eq, Matrix.trace_sum]
  calc
    ∑ a, (Φ.kraus a * ρ * (Φ.kraus a)ᴴ).trace
        = ∑ a, ((Φ.kraus a)ᴴ * Φ.kraus a * ρ).trace := by
          refine sum_congr rfl fun a _ => ?_
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ a, (Φ.kraus a)ᴴ * Φ.kraus a) * ρ).trace := by
          rw [← Matrix.trace_sum, ← Matrix.sum_mul]
    _ = ρ.trace := by rw [Φ.tracePreserving, Matrix.one_mul]

/-- Quantum channels map density matrices to density matrices. -/
theorem isDensityMatrix_apply (Φ : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (Φ.apply ρ) where
  posSemidef := Φ.posSemidef_apply hρ.posSemidef
  trace_eq_one := by rw [Φ.trace_apply, hρ.trace_eq_one]

/-- Trace-norm contractivity of quantum channels on Hermitian matrices. -/
theorem traceNorm_apply_le_of_isHermitian (Φ : QuantumChannel ι κ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) : (Φ.apply H).traceNorm ≤ H.traceNorm := by
  obtain ⟨P, Q, hP, hQ, rfl, htn, _⟩ := exists_jordan_decomp hH
  rw [map_sub, htn]
  calc
    (Φ.apply P - Φ.apply Q).traceNorm
        = (Φ.apply P + (-Φ.apply Q)).traceNorm := by rw [sub_eq_add_neg]
    _ ≤ (Φ.apply P).traceNorm + (-Φ.apply Q).traceNorm := traceNorm_add_le _ _
    _ = (Φ.apply P).traceNorm + (Φ.apply Q).traceNorm := by rw [traceNorm_neg]
    _ = (Φ.apply P).trace.re + (Φ.apply Q).trace.re := by
          rw [traceNorm_of_posSemidef (Φ.posSemidef_apply hP),
            traceNorm_of_posSemidef (Φ.posSemidef_apply hQ)]
    _ = P.trace.re + Q.trace.re := by rw [Φ.trace_apply, Φ.trace_apply]

/-- Data processing for trace distance under quantum channels. -/
theorem traceDistance_apply_le (Φ : QuantumChannel ι κ) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    traceDistance (Φ.apply ρ) (Φ.apply σ) ≤ traceDistance ρ σ := by
  unfold traceDistance
  rw [← map_sub]
  exact div_le_div_of_nonneg_right (Φ.traceNorm_apply_le_of_isHermitian (hρ.sub hσ)) (by norm_num)

/-- Identity quantum channel on `α`. -/
def id (α : Type*) [Fintype α] [DecidableEq α] : QuantumChannel α α where
  numKraus := 1
  kraus _ := 1
  tracePreserving := by simp

@[simp] theorem apply_id (ρ : Matrix ι ι ℂ) : (QuantumChannel.id ι).apply ρ = ρ := by
  simp [apply_eq, QuantumChannel.id]

/-- Isometry channel `ρ ↦ V ρ Vᴴ` for an isometry `Vᴴ * V = 1`. -/
def ofIsometry (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) : QuantumChannel ι κ where
  numKraus := 1
  kraus _ := V
  tracePreserving := by simpa using hV

@[simp] theorem apply_ofIsometry (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) (ρ : Matrix ι ι ℂ) :
    (ofIsometry V hV).apply ρ = V * ρ * Vᴴ := by
  simp [apply_eq, ofIsometry]

/-- Reindexing channel induced by an equivalence `e : ι ≃ κ`. -/
def ofEquiv (e : ι ≃ κ) : QuantumChannel ι κ :=
  ofIsometry (Matrix.of fun k i => if e i = k then (1 : ℂ) else 0) <| by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : e j ≠ e i := fun h => hij (e.injective h.symm)
        simp [hij, hne]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem apply_ofEquiv (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) :
    (ofEquiv e).apply ρ = reindex e e ρ := by
  rw [ofEquiv, apply_ofIsometry]
  ext k l
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, reindex_apply, submatrix_apply]
  rw [Finset.sum_eq_single (e.symm l)]
  · rw [Finset.sum_eq_single (e.symm k)]
    · simp
    · intro i _ hi
      have hne : e i ≠ k := fun h => hi (by rw [← h, e.symm_apply_apply])
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro j _ hj
    have hne : e j ≠ l := fun h => hj (by rw [← h, e.symm_apply_apply])
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Sequential composition `Φ ∘ Ψ` of quantum channels. -/
def comp (Φ : QuantumChannel κ μ) (Ψ : QuantumChannel ι κ) : QuantumChannel ι μ where
  numKraus := Φ.numKraus * Ψ.numKraus
  kraus ab := Φ.kraus (finProdFinEquiv.symm ab).1 * Ψ.kraus (finProdFinEquiv.symm ab).2
  tracePreserving := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, conjTranspose_mul, Matrix.mul_assoc]
    calc
      ∑ a, ∑ b, (Ψ.kraus b)ᴴ * ((Φ.kraus a)ᴴ * (Φ.kraus a * Ψ.kraus b))
          = ∑ b, (Ψ.kraus b)ᴴ * ((∑ a, (Φ.kraus a)ᴴ * Φ.kraus a) * Ψ.kraus b) := by
            rw [Finset.sum_comm]
            refine sum_congr rfl fun b _ => ?_
            rw [Matrix.sum_mul, Matrix.mul_sum]
            refine sum_congr rfl fun a _ => by simp [Matrix.mul_assoc]
      _ = ∑ b, (Ψ.kraus b)ᴴ * Ψ.kraus b := by
            simp [Φ.tracePreserving]
      _ = 1 := Ψ.tracePreserving

@[simp] theorem apply_comp (Φ : QuantumChannel κ μ) (Ψ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    (Φ.comp Ψ).apply ρ = Φ.apply (Ψ.apply ρ) := by
  rw [apply_eq, comp, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, conjTranspose_mul, apply_eq]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun b _ => by simp only [Matrix.mul_assoc]

/-- Tensor product `Φ ⊗ Ψ` of two quantum channels. -/
def tensor (Φ : QuantumChannel ι κ) (Ψ : QuantumChannel μ ν) :
    QuantumChannel (ι × μ) (κ × ν) where
  numKraus := Φ.numKraus * Ψ.numKraus
  kraus ab := Φ.kraus (finProdFinEquiv.symm ab).1 ⊗ₖ Ψ.kraus (finProdFinEquiv.symm ab).2
  tracePreserving := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, conjTranspose_kronecker, ← mul_kronecker_mul]
    have hsum : ∀ a, ∑ b, ((Φ.kraus a)ᴴ * Φ.kraus a) ⊗ₖ ((Ψ.kraus b)ᴴ * Ψ.kraus b) =
        ((Φ.kraus a)ᴴ * Φ.kraus a) ⊗ₖ (∑ b, (Ψ.kraus b)ᴴ * Ψ.kraus b) := fun a =>
      (kronecker_sum_right Finset.univ _ _).symm
    simp_rw [hsum, Ψ.tracePreserving]
    rw [← kronecker_sum_left Finset.univ, Φ.tracePreserving, one_kronecker_one]

theorem apply_tensor_kronecker (Φ : QuantumChannel ι κ) (Ψ : QuantumChannel μ ν)
    (A : Matrix ι ι ℂ) (B : Matrix μ μ ℂ) :
    (Φ.tensor Ψ).apply (A ⊗ₖ B) = Φ.apply A ⊗ₖ Ψ.apply B := by
  rw [apply_eq, tensor, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, conjTranspose_kronecker, ← mul_kronecker_mul]
  have hinner : ∀ a, ∑ b, (Φ.kraus a * A * (Φ.kraus a)ᴴ) ⊗ₖ (Ψ.kraus b * B * (Ψ.kraus b)ᴴ) =
      (Φ.kraus a * A * (Φ.kraus a)ᴴ) ⊗ₖ Ψ.apply B := fun a => by
    rw [apply_eq, ← kronecker_sum_right Finset.univ]
  simp_rw [hinner]
  rw [← kronecker_sum_left Finset.univ, ← apply_eq]

/-- Tensoring a quantum channel with the identity channel on a reference system `R`: `id_R ⊗ Φ`. -/
def idTensor (R : Type*) [Fintype R] [DecidableEq R] (Φ : QuantumChannel ι κ) :
    QuantumChannel (R × ι) (R × κ) where
  numKraus := Φ.numKraus
  kraus a := (1 : Matrix R R ℂ) ⊗ₖ Φ.kraus a
  tracePreserving := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    rw [← kronecker_sum_right Finset.univ, Φ.tracePreserving, one_kronecker_one]

/-- Evaluation formula for `QuantumChannel.idTensor`. -/
theorem apply_idTensor_eq (R : Type*) [Fintype R] [DecidableEq R] (Φ : QuantumChannel ι κ)
    (ρ : Matrix (R × ι) (R × ι) ℂ) :
    (Φ.idTensor R).apply ρ =
      ∑ a, ((1 : Matrix R R ℂ) ⊗ₖ Φ.kraus a) * ρ * ((1 : Matrix R R ℂ) ⊗ₖ Φ.kraus a)ᴴ := by
  rfl

theorem apply_idTensor_kronecker (R : Type*) [Fintype R] [DecidableEq R] (Φ : QuantumChannel ι κ)
    (A : Matrix R R ℂ) (B : Matrix ι ι ℂ) :
    (Φ.idTensor R).apply (A ⊗ₖ B) = A ⊗ₖ Φ.apply B := by
  rw [apply_idTensor_eq]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  rw [← kronecker_sum_right Finset.univ, ← apply_eq]

theorem apply_idTensor_id (R : Type*) [Fintype R] [DecidableEq R] (ρ : Matrix (R × ι) (R × ι) ℂ) :
    ((QuantumChannel.id ι).idTensor R).apply ρ = ρ := by
  simp [apply_idTensor_eq, QuantumChannel.id]

theorem apply_idTensor_comp (R : Type*) [Fintype R] [DecidableEq R]
    (Φ : QuantumChannel κ μ) (Ψ : QuantumChannel ι κ) (ρ : Matrix (R × ι) (R × ι) ℂ) :
    ((Φ.comp Ψ).idTensor R).apply ρ = (Φ.idTensor R).apply ((Ψ.idTensor R).apply ρ) := by
  rw [apply_idTensor_eq, comp, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, apply_idTensor_eq]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  simp only [conjTranspose_kronecker, conjTranspose_one, conjTranspose_mul]
  have hL : (1 : Matrix R R ℂ) ⊗ₖ (Φ.kraus a * Ψ.kraus b) =
      ((1 : Matrix R R ℂ) ⊗ₖ Φ.kraus a) * ((1 : Matrix R R ℂ) ⊗ₖ Ψ.kraus b) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hR : (1 : Matrix R R ℂ) ⊗ₖ ((Ψ.kraus b)ᴴ * (Φ.kraus a)ᴴ) =
      ((1 : Matrix R R ℂ) ⊗ₖ (Ψ.kraus b)ᴴ) * ((1 : Matrix R R ℂ) ⊗ₖ (Φ.kraus a)ᴴ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [hL, hR]
  simp only [Matrix.mul_assoc]

/-- Acting with `id_R ⊗ Φ` does not change the reduced state on `R`. -/
theorem partialTraceRight_apply_idTensor (R : Type*) [Fintype R] [DecidableEq R]
    (Φ : QuantumChannel ι κ) (ρ : Matrix (R × ι) (R × ι) ℂ) :
    partialTraceRight ((Φ.idTensor R).apply ρ) = partialTraceRight ρ := by
  ext r r'
  rw [partialTraceRight_apply, apply_idTensor_eq]
  have hsum_apply : ∀ k, (∑ a, ((1 : Matrix R R ℂ) ⊗ₖ Φ.kraus a) * ρ *
      ((1 : Matrix R R ℂ) ⊗ₖ Φ.kraus a)ᴴ) (r, k) (r', k) =
      ∑ a, (((1 : Matrix R R ℂ) ⊗ₖ Φ.kraus a) * ρ *
        ((1 : Matrix R R ℂ) ⊗ₖ Φ.kraus a)ᴴ) (r, k) (r', k) := fun k => by
    rw [Matrix.sum_apply]
  simp_rw [hsum_apply]
  rw [Finset.sum_comm]
  calc
    ∑ a, ∑ k, (((1 : Matrix R R ℂ) ⊗ₖ Φ.kraus a) * ρ *
        ((1 : Matrix R R ℂ) ⊗ₖ Φ.kraus a)ᴴ) (r, k) (r', k)
        = ∑ a, ∑ i, ∑ j, ((Φ.kraus a)ᴴ * Φ.kraus a) j i * ρ (r, i) (r', j) := by
          refine sum_congr rfl fun a _ => ?_
          simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
            Fintype.sum_prod_type]
          trans ∑ k, ∑ i, ∑ j, Φ.kraus a k i * ρ (r, i) (r', j) * star (Φ.kraus a k j)
          · refine sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single r']
            · simp only [↓reduceIte, one_mul, Finset.sum_mul]
              trans ∑ j : ι, ∑ i : ι, Φ.kraus a k i * ρ (r, i) (r', j) * star (Φ.kraus a k j)
              · refine sum_congr rfl fun j _ => ?_
                rw [Finset.sum_eq_single r]
                · simp
                · intro x _ hx; simp [Ne.symm hx]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · exact Finset.sum_comm
            · intro y _ hy; simp [Ne.symm hy]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [Finset.sum_comm]
            refine sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine sum_congr rfl fun k _ => by ring
    _ = ∑ i, ∑ j, (∑ a, ((Φ.kraus a)ᴴ * Φ.kraus a) j i) * ρ (r, i) (r', j) := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ = partialTraceRight ρ r r' := by
          have htp : ∀ i j : ι, ∑ a, ((Φ.kraus a)ᴴ * Φ.kraus a) j i =
              (1 : Matrix ι ι ℂ) j i := fun i j => by
            rw [← Matrix.sum_apply, Φ.tracePreserving]
          simp_rw [htp, Matrix.one_apply]
          rw [partialTraceRight_apply]
          refine sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact (h (Finset.mem_univ _)).elim

/-- Partial trace over the left factor as a quantum channel `α × β → β`. -/
noncomputable def partialTraceLeftChan (α β : Type*)
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] : QuantumChannel (α × β) β where
  numKraus := Fintype.card α
  kraus a := Matrix.of fun k p => if p.1 = (Fintype.equivFin α).symm a ∧ p.2 = k then 1 else 0
  tracePreserving := by
    ext ⟨i, k⟩ ⟨i', k'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single (Fintype.equivFin α i)]
    · rw [Finset.sum_eq_single k]
      · by_cases hi : i = i' <;> by_cases hk : k = k' <;> simp [hi, hk, eq_comm]
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha
      have hne : i ≠ (Fintype.equivFin α).symm a := fun h =>
        ha (by rw [h, Equiv.apply_symm_apply])
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem apply_partialTraceLeftChan (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceLeftChan ι κ).apply ρ = partialTraceLeft ρ := by
  ext k k'
  rw [apply_eq, partialTraceLeftChan, partialTraceLeft_apply, Matrix.sum_apply,
    ← (Fintype.equivFin ι).sum_comp]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Equiv.symm_apply_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k']
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hl; simp [hl]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro l _ hl; simp [hl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Partial trace over the right factor as a quantum channel `α × β → α`. -/
noncomputable def partialTraceRightChan (α β : Type*)
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] : QuantumChannel (α × β) α where
  numKraus := Fintype.card β
  kraus a := Matrix.of fun i p => if p.1 = i ∧ p.2 = (Fintype.equivFin β).symm a then 1 else 0
  tracePreserving := by
    ext ⟨i, k⟩ ⟨i', k'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single (Fintype.equivFin β k)]
    · rw [Finset.sum_eq_single i]
      · by_cases hi : i = i' <;> by_cases hk : k = k' <;> simp [hi, hk, eq_comm]
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha
      have hne : k ≠ (Fintype.equivFin β).symm a := fun h =>
        ha (by rw [h, Equiv.apply_symm_apply])
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem apply_partialTraceRightChan (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceRightChan ι κ).apply ρ = partialTraceRight ρ := by
  ext i i'
  rw [apply_eq, partialTraceRightChan, partialTraceRight_apply, Matrix.sum_apply,
    ← (Fintype.equivFin κ).sum_comp]
  refine sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Equiv.symm_apply_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i']
  · rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hl; simp [hl]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro l _ hl; simp [hl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

private noncomputable def constChanOfDecomp (α : Type*) [Fintype α] [DecidableEq α]
    {β : Type*} [Fintype β] [DecidableEq β] (U : Matrix β β ℂ) (ev : β → ℝ)
    (hUU : Uᴴ * U = 1) (hev : ∀ j, 0 ≤ ev j) (hsum : ∑ j, (ev j : ℂ) = 1) :
    QuantumChannel α β where
  numKraus := Fintype.card (α × β)
  kraus a :=
    let p := (Fintype.equivFin (α × β)).symm a
    Matrix.of fun k i =>
      if i = p.1 then ((Real.sqrt (ev p.2) : ℝ) : ℂ) * U k p.2 else 0
  tracePreserving := by
    ext i i'
    rw [Matrix.sum_apply, ← (Fintype.equivFin (α × β)).sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hi : i = i'
      · subst hi
        simp only [↓reduceIte]
        calc
          ∑ j : β, ∑ k : β,
              star (((Real.sqrt (ev j) : ℝ) : ℂ) * U k j) *
                (((Real.sqrt (ev j) : ℝ) : ℂ) * U k j)
              = ∑ j : β, (ev j : ℂ) * ((Uᴴ * U) j j) := by
                refine sum_congr rfl fun j _ => ?_
                have hsq : ((Real.sqrt (ev j) : ℝ) : ℂ) * ((Real.sqrt (ev j) : ℝ) : ℂ) =
                    (ev j : ℂ) := by
                  exact_mod_cast Real.mul_self_sqrt (hev j)
                rw [Matrix.mul_apply, Finset.mul_sum]
                refine sum_congr rfl fun k _ => ?_
                simp only [star_mul', RCLike.star_def, Complex.conj_ofReal, conjTranspose_apply]
                calc
                  (Real.sqrt (ev j) : ℂ) * star (U k j) * ((Real.sqrt (ev j) : ℂ) * U k j)
                      = ((Real.sqrt (ev j) : ℂ) * (Real.sqrt (ev j) : ℂ)) *
                          (star (U k j) * U k j) := by ring
                  _ = (ev j : ℂ) * (star (U k j) * U k j) := by rw [hsq]
          _ = ∑ j : β, (ev j : ℂ) := by simp [hUU]
          _ = 1 := hsum
      · simp [hi, Ne.symm hi]
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim

private theorem apply_constChanOfDecomp (U : Matrix κ κ ℂ) (ev : κ → ℝ)
    (hUU : Uᴴ * U = 1) (hev : ∀ j, 0 ≤ ev j) (hsum : ∑ j, (ev j : ℂ) = 1)
    (ρ : Matrix ι ι ℂ) :
    (constChanOfDecomp ι U ev hUU hev hsum).apply ρ =
      ρ.trace • (U * (diagonal fun j => (ev j : ℂ)) * Uᴴ) := by
  ext k l
  rw [apply_eq, constChanOfDecomp, Matrix.sum_apply,
    ← (Fintype.equivFin (ι × κ)).sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply]
  have hstep : ∀ i : ι, ∀ j : κ,
      ∑ b : ι, (∑ a : ι,
        (if a = i then ((Real.sqrt (ev j) : ℝ) : ℂ) * U k j else 0) * ρ a b) *
        star (if b = i then ((Real.sqrt (ev j) : ℝ) : ℂ) * U l j else 0) =
      ρ i i * ((ev j : ℂ) * U k j * star (U l j)) := by
    intro i j
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, star_mul', RCLike.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt (ev j) : ℝ) : ℂ) * ((Real.sqrt (ev j) : ℝ) : ℂ) = (ev j : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (hev j)
        calc
          (Real.sqrt (ev j) : ℂ) * U k j * ρ i i * ((Real.sqrt (ev j) : ℂ) * star (U l j))
              = ρ i i * (((Real.sqrt (ev j) : ℂ) * (Real.sqrt (ev j) : ℂ)) *
                  U k j * star (U l j)) := by ring
          _ = ρ i i * ((ev j : ℂ) * U k j * star (U l j)) := by rw [hsq]
      · intro a _ ha; simp [ha]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro b _ hb; simp [hb]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · simp only [diagonal_apply_eq]; ring
  · intro x _ hx; simp [hx]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem apply_idTensor_constChanOfDecomp (R : Type*) [Fintype R] [DecidableEq R]
    (U : Matrix κ κ ℂ) (ev : κ → ℝ)
    (hUU : Uᴴ * U = 1) (hev : ∀ j, 0 ≤ ev j) (hsum : ∑ j, (ev j : ℂ) = 1)
    (ρ : Matrix (R × ι) (R × ι) ℂ) :
    ((constChanOfDecomp ι U ev hUU hev hsum).idTensor R).apply ρ =
      partialTraceRight ρ ⊗ₖ (U * (diagonal fun j => (ev j : ℂ)) * Uᴴ) := by
  ext ⟨r, k⟩ ⟨r', l⟩
  rw [apply_idTensor_eq, constChanOfDecomp, Matrix.sum_apply,
    ← (Fintype.equivFin (ι × κ)).sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, of_apply, partialTraceRight_apply, Fintype.sum_prod_type]
  have hstep : ∀ i : ι, ∀ j : κ,
      ∑ y : R, ∑ b : ι, (∑ x : R, ∑ a : ι,
        ((if r = x then 1 else 0) * (if a = i then ((Real.sqrt (ev j) : ℝ) : ℂ) * U k j else 0)) *
          ρ (x, a) (y, b)) *
        star ((if r' = y then 1 else 0) *
          (if b = i then ((Real.sqrt (ev j) : ℝ) : ℂ) * U l j else 0)) =
      ρ (r, i) (r', i) * ((ev j : ℂ) * U k j * star (U l j)) := by
    intro i j
    rw [Finset.sum_eq_single r']
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, one_mul, star_mul', RCLike.star_def, Complex.conj_ofReal]
            have hsq : ((Real.sqrt (ev j) : ℝ) : ℂ) * ((Real.sqrt (ev j) : ℝ) : ℂ) =
                (ev j : ℂ) := by
              exact_mod_cast Real.mul_self_sqrt (hev j)
            calc
              (Real.sqrt (ev j) : ℂ) * U k j * ρ (r, i) (r', i) *
                  ((Real.sqrt (ev j) : ℂ) * star (U l j))
                  = ρ (r, i) (r', i) * (((Real.sqrt (ev j) : ℂ) * (Real.sqrt (ev j) : ℂ)) *
                      U k j * star (U l j)) := by ring
              _ = ρ (r, i) (r', i) * ((ev j : ℂ) * U k j * star (U l j)) := by rw [hsq]
          · intro a _ ha; simp [ha]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro x _ hx; simp [Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro b _ hb; simp [hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · simp only [diagonal_apply_eq]; ring
  · intro x _ hx; simp [hx]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem sum_ev_eq_one_of_decomp
    {σ U : Matrix κ κ ℂ} {ev : κ → ℝ} (hσ : IsDensityMatrix σ) (hUU : Uᴴ * U = 1)
    (hspec : σ = U * (diagonal fun j => (ev j : ℂ)) * Uᴴ) :
    ∑ j, (ev j : ℂ) = 1 := by
  have htr := hσ.trace_eq_one
  rw [hspec, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal] at htr
  exact htr

/-- Constant (replacer) quantum channel `ρ ↦ tr(ρ) • σ` for a density matrix `σ`. -/
noncomputable def constChan (α : Type*) [Fintype α] [DecidableEq α]
    {β : Type*} [Fintype β] [DecidableEq β] (σ : Matrix β β ℂ) (hσ : IsDensityMatrix σ) :
    QuantumChannel α β :=
  let h := exists_spectral_decomp hσ.posSemidef.isHermitian
  constChanOfDecomp α h.choose h.choose_spec.choose
    h.choose_spec.choose_spec.1
    (h.choose_spec.choose_spec.2.2 hσ.posSemidef)
    (sum_ev_eq_one_of_decomp hσ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1)

theorem apply_constChan (σ : Matrix κ κ ℂ) (hσ : IsDensityMatrix σ) (ρ : Matrix ι ι ℂ) :
    (constChan ι σ hσ).apply ρ = ρ.trace • σ := by
  unfold constChan
  rw [apply_constChanOfDecomp]
  rw [← (exists_spectral_decomp hσ.posSemidef.isHermitian).choose_spec.choose_spec.2.1]

theorem apply_idTensor_constChan (R : Type*) [Fintype R] [DecidableEq R]
    (σ : Matrix κ κ ℂ) (hσ : IsDensityMatrix σ) (ρ : Matrix (R × ι) (R × ι) ℂ) :
    ((constChan ι σ hσ).idTensor R).apply ρ = partialTraceRight ρ ⊗ₖ σ := by
  unfold constChan
  rw [apply_idTensor_constChanOfDecomp]
  rw [← (exists_spectral_decomp hσ.posSemidef.isHermitian).choose_spec.choose_spec.2.1]

/-! ### Stinespring isometry, complementary channel, and minimal Kraus dilation -/

/-- Stinespring dilation isometry `V : Matrix (κ × Fin Φ.numKraus) ι ℂ` of a quantum channel. -/
def stinespringIsometry (Φ : QuantumChannel ι κ) : Matrix (κ × Fin Φ.numKraus) ι ℂ :=
  Matrix.of fun p j => Φ.kraus p.2 p.1 j

theorem stinespringIsometry_apply (Φ : QuantumChannel ι κ) (k : κ) (a : Fin Φ.numKraus) (j : ι) :
    Φ.stinespringIsometry (k, a) j = Φ.kraus a k j := by
  rfl

theorem apply_idTensor_ofIsometry (R : Type*) [Fintype R] [DecidableEq R]
    (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) (ρ : Matrix (R × ι) (R × ι) ℂ) :
    ((ofIsometry V hV).idTensor R).apply ρ =
      ((1 : Matrix R R ℂ) ⊗ₖ V) * ρ * ((1 : Matrix R R ℂ) ⊗ₖ V)ᴴ := by
  rw [apply_idTensor_eq]
  change ∑ _ : Fin 1, _ = _
  simp [ofIsometry]

theorem stinespringIsometry_conjTranspose_mul (Φ : QuantumChannel ι κ) :
    (Φ.stinespringIsometry)ᴴ * Φ.stinespringIsometry = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  calc
    ∑ a : Fin Φ.numKraus, ∑ k : κ,
        (Φ.stinespringIsometry)ᴴ i (k, a) * Φ.stinespringIsometry (k, a) j
        = ∑ a : Fin Φ.numKraus, ((Φ.kraus a)ᴴ * Φ.kraus a) i j := by
          refine sum_congr rfl fun a _ => ?_
          simp only [Matrix.mul_apply, conjTranspose_apply, stinespringIsometry, of_apply]
    _ = (∑ a, (Φ.kraus a)ᴴ * Φ.kraus a) i j := by rw [Matrix.sum_apply]
    _ = (1 : Matrix ι ι ℂ) i j := by rw [Φ.tracePreserving]

theorem partialTraceRight_stinespring (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    partialTraceRight (Φ.stinespringIsometry * ρ * (Φ.stinespringIsometry)ᴴ) = Φ.apply ρ := by
  ext k l
  rw [partialTraceRight_apply, apply_eq, Matrix.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, stinespringIsometry, of_apply]

/-- Complementary channel `Φ^c : ι → Fin Φ.numKraus` mapping `ρ` to `tr_κ (V ρ Vᴴ)`. -/
noncomputable def complementaryChannel (Φ : QuantumChannel ι κ) :
    QuantumChannel ι (Fin Φ.numKraus) :=
  (partialTraceLeftChan κ (Fin Φ.numKraus)).comp
    (ofIsometry Φ.stinespringIsometry Φ.stinespringIsometry_conjTranspose_mul)

theorem apply_complementaryChannel (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    Φ.complementaryChannel.apply ρ =
      partialTraceLeft (Φ.stinespringIsometry * ρ * (Φ.stinespringIsometry)ᴴ) := by
  rw [complementaryChannel, apply_comp, apply_ofIsometry, apply_partialTraceLeftChan]

private theorem exists_left_inverse_complementary_constChanOfDecomp
    (U : Matrix κ κ ℂ) (ev : κ → ℝ) (hUU : Uᴴ * U = 1) (hev : ∀ j, 0 ≤ ev j)
    (hsum : ∑ j, (ev j : ℂ) = 1) :
    ∃ TrK : QuantumChannel (Fin (constChanOfDecomp ι U ev hUU hev hsum).numKraus) ι,
      ∀ M : Matrix ι ι ℂ,
        (TrK.comp (constChanOfDecomp ι U ev hUU hev hsum).complementaryChannel).apply M = M := by
  let e : Fin (constChanOfDecomp ι U ev hUU hev hsum).numKraus ≃ ι × κ :=
    (finCongr rfl).trans (Fintype.equivFin (ι × κ)).symm
  refine ⟨(partialTraceRightChan ι κ).comp (ofEquiv e), fun M => ?_⟩
  rw [apply_comp, apply_comp, apply_complementaryChannel, apply_ofEquiv,
    apply_partialTraceRightChan]
  ext q₁ q₂
  have hkraus (q : ι) (j b : κ) (x : ι) :
      (constChanOfDecomp ι U ev hUU hev hsum).kraus (e.symm (q, j)) b x =
        if x = q then ((Real.sqrt (ev j) : ℝ) : ℂ) * U b j else 0 := by
    change (if x = ((Fintype.equivFin (ι × κ)).symm (Fintype.equivFin (ι × κ) (q, j))).1
      then ((Real.sqrt (ev ((Fintype.equivFin (ι × κ)).symm
        (Fintype.equivFin (ι × κ) (q, j))).2) : ℝ) : ℂ) *
        U b ((Fintype.equivFin (ι × κ)).symm (Fintype.equivFin (ι × κ) (q, j))).2
      else 0) = _
    simp only [Equiv.symm_apply_apply]
  simp only [partialTraceRight_apply, reindex_apply, submatrix_apply,
    partialTraceLeft_apply, Matrix.mul_apply, conjTranspose_apply, stinespringIsometry,
    of_apply, hkraus]
  have hterm : ∀ j : κ, ∀ b : κ,
      (∑ y : ι, (∑ x : ι,
        (if x = q₁ then ((Real.sqrt (ev j) : ℝ) : ℂ) * U b j else 0) * M x y) *
        star (if y = q₂ then ((Real.sqrt (ev j) : ℝ) : ℂ) * U b j else 0)) =
      (ev j : ℂ) * (star (U b j) * U b j) * M q₁ q₂ := by
    intro j b
    rw [Finset.sum_eq_single q₂]
    · rw [Finset.sum_eq_single q₁]
      · simp only [↓reduceIte, star_mul', RCLike.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt (ev j) : ℝ) : ℂ) * ((Real.sqrt (ev j) : ℝ) : ℂ) = (ev j : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (hev j)
        calc
          (Real.sqrt (ev j) : ℂ) * U b j * M q₁ q₂ *
              ((Real.sqrt (ev j) : ℂ) * star (U b j))
              = ((Real.sqrt (ev j) : ℂ) * (Real.sqrt (ev j) : ℂ)) *
                  (star (U b j) * U b j) * M q₁ q₂ := by ring
          _ = (ev j : ℂ) * (star (U b j) * U b j) * M q₁ q₂ := by rw [hsq]
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro y _ hy; simp [hy]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hterm]
  calc
    ∑ j : κ, ∑ b : κ, (ev j : ℂ) * (star (U b j) * U b j) * M q₁ q₂
        = ∑ j : κ, (ev j : ℂ) * ((Uᴴ * U) j j) * M q₁ q₂ := by
          refine sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          refine sum_congr rfl fun b _ => by simp only [conjTranspose_apply]
    _ = (∑ j : κ, (ev j : ℂ)) * M q₁ q₂ := by
          simp only [hUU, Matrix.one_apply_eq, mul_one, Finset.sum_mul]
    _ = M q₁ q₂ := by rw [hsum, one_mul]

/-- Tracing out the output factor `κ` from the complementary channel of `constChan ι σ hσ`
recovers the identity channel on `ι`. -/
theorem exists_left_inverse_complementary_constChan (σ : Matrix κ κ ℂ) (hσ : IsDensityMatrix σ) :
    ∃ TrK : QuantumChannel (Fin (constChan ι σ hσ).numKraus) ι,
      ∀ M : Matrix ι ι ℂ, (TrK.comp (constChan ι σ hσ).complementaryChannel).apply M = M := by
  unfold constChan
  exact exists_left_inverse_complementary_constChanOfDecomp _ _ _ _ _

/-- Tracing out `D`'s environment from `(D.comp Φ).complementaryChannel` recovers
`Φ.complementaryChannel`. -/
theorem exists_partialTrace_complementary_comp (D : QuantumChannel κ μ) (Φ : QuantumChannel ι κ) :
    ∃ TrD : QuantumChannel (Fin (D.comp Φ).numKraus) (Fin Φ.numKraus),
      ∀ M : Matrix ι ι ℂ,
        (TrD.comp (D.comp Φ).complementaryChannel).apply M = Φ.complementaryChannel.apply M := by
  let e : Fin (D.comp Φ).numKraus ≃ Fin D.numKraus × Fin Φ.numKraus :=
    (finCongr rfl).trans finProdFinEquiv.symm
  refine ⟨(partialTraceLeftChan (Fin D.numKraus) (Fin Φ.numKraus)).comp (ofEquiv e), fun M => ?_⟩
  rw [apply_comp, apply_comp, apply_complementaryChannel, apply_complementaryChannel,
    apply_ofEquiv, apply_partialTraceLeftChan]
  have hkraus (a : Fin D.numKraus) (e₀ : Fin Φ.numKraus) :
      (D.comp Φ).kraus (e.symm (a, e₀)) = D.kraus a * Φ.kraus e₀ := by
    change D.kraus (finProdFinEquiv.symm (finProdFinEquiv (a, e₀))).1 *
        Φ.kraus (finProdFinEquiv.symm (finProdFinEquiv (a, e₀))).2 = _
    simp only [Equiv.symm_apply_apply]
  ext e₁ e₂
  simp only [partialTraceLeft_apply, reindex_apply, submatrix_apply, Matrix.mul_apply,
    conjTranspose_apply, stinespringIsometry, of_apply, hkraus]
  calc
    ∑ a : Fin D.numKraus, ∑ q : μ,
        (∑ q₂ : ι, (∑ q₁ : ι, (D.kraus a * Φ.kraus e₁) q q₁ * M q₁ q₂) *
          star ((D.kraus a * Φ.kraus e₂) q q₂))
        = ∑ a : Fin D.numKraus,
            (D.kraus a * (Φ.kraus e₁ * M * (Φ.kraus e₂)ᴴ) * (D.kraus a)ᴴ).trace := by
          refine sum_congr rfl fun a _ => ?_
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
            Finset.sum_mul, Finset.mul_sum]
          refine sum_congr rfl fun q _ => ?_
          simp only [star_sum, star_mul', Finset.mul_sum]
          let e4 : ((ι × ι) × (κ × κ)) ≃ ((κ × κ) × (ι × ι)) := Equiv.prodComm _ _
          have hsw :
              ∑ q₂ : ι, ∑ q₁ : ι, ∑ b₁ : κ, ∑ b₂ : κ,
                D.kraus a q b₁ * Φ.kraus e₁ b₁ q₁ * M q₁ q₂ *
                  (star (D.kraus a q b₂) * star (Φ.kraus e₂ b₂ q₂)) =
              ∑ b₂ : κ, ∑ b₁ : κ, ∑ q₂ : ι, ∑ q₁ : ι,
                D.kraus a q b₁ * (Φ.kraus e₁ b₁ q₁ * M q₁ q₂ * star (Φ.kraus e₂ b₂ q₂)) *
                  star (D.kraus a q b₂) := by
            have h1 := e4.sum_comp fun t =>
              D.kraus a q t.1.2 * (Φ.kraus e₁ t.1.2 t.2.2 * M t.2.2 t.2.1 *
                star (Φ.kraus e₂ t.1.1 t.2.1)) * star (D.kraus a q t.1.1)
            simp only [Fintype.sum_prod_type, e4, Equiv.prodComm_apply,
              Prod.fst_swap, Prod.snd_swap] at h1
            rw [← h1]
            refine sum_congr rfl fun q₂ _ => sum_congr rfl fun q₁ _ => ?_
            rw [Finset.sum_comm]
            refine sum_congr rfl fun b₁ _ => sum_congr rfl fun b₂ _ => by ring
          rw [hsw]
    _ = (D.apply (Φ.kraus e₁ * M * (Φ.kraus e₂)ᴴ)).trace := by
          rw [apply_eq, Matrix.trace_sum]
    _ = (Φ.kraus e₁ * M * (Φ.kraus e₂)ᴴ).trace := D.trace_apply _
    _ = ∑ b : κ, ∑ q₂ : ι, (∑ q₁ : ι, Φ.kraus e₁ b q₁ * M q₁ q₂) * star (Φ.kraus e₂ b q₂) := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]

/-- The complementary channel of the identity channel maps every operator `M` to `Tr(M) • ω`
for a fixed pure 1-dimensional state `ω`. -/
theorem exists_complementary_id_const (α : Type*) [Fintype α] [DecidableEq α] :
    ∃ (ω : Matrix (Fin (QuantumChannel.id α).numKraus) (Fin (QuantumChannel.id α).numKraus) ℂ),
      IsDensityMatrix ω ∧
        ∀ M : Matrix α α ℂ, (QuantumChannel.id α).complementaryChannel.apply M = M.trace • ω := by
  let ω : Matrix (Fin (QuantumChannel.id α).numKraus) (Fin (QuantumChannel.id α).numKraus) ℂ := 1
  refine ⟨ω, ⟨Matrix.PosSemidef.one, ?_⟩, fun M => ?_⟩
  · change (1 : Matrix (Fin 1) (Fin 1) ℂ).trace = 1
    simp [Matrix.trace]
  · rw [apply_complementaryChannel]
    ext a b
    have hsub : Subsingleton (Fin (QuantumChannel.id α).numKraus) :=
      inferInstanceAs (Subsingleton (Fin 1))
    have hab : a = b := hsub.elim a b
    subst hab
    have hst : ∀ (i j : α),
        (QuantumChannel.id α).stinespringIsometry (i, a) j = if i = j then 1 else 0 := by
      intro i j
      change (1 : Matrix α α ℂ) i j = _
      simp [Matrix.one_apply]
    simp only [ω, partialTraceLeft_apply, Matrix.mul_apply, conjTranspose_apply, hst,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, Matrix.trace,
      Matrix.diag_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

private def choiMatrix (Φ : QuantumChannel ι κ) : Matrix (κ × ι) (κ × ι) ℂ :=
  ∑ a, Matrix.of fun p q => Φ.kraus a p.1 p.2 * star (Φ.kraus a q.1 q.2)

private theorem choiMatrix_posSemidef (Φ : QuantumChannel ι κ) :
    (choiMatrix Φ).PosSemidef := by
  refine posSemidef_sum Finset.univ _ fun a _ => ?_
  let v : EuclideanSpace ℂ (κ × ι) := WithLp.toLp 2 fun p => Φ.kraus a p.1 p.2
  have hv : (Matrix.of fun p q : κ × ι => Φ.kraus a p.1 p.2 * star (Φ.kraus a q.1 q.2)) =
      pureState v := by
    ext p q; simp [pureState_apply, v]
  rw [hv]
  exact posSemidef_pureState v

private noncomputable def minimalKrausOfDecomp (Φ : QuantumChannel ι κ)
    (U : Matrix (κ × ι) (κ × ι) ℂ) (ev : κ × ι → ℝ)
    (hspec : choiMatrix Φ = U * (diagonal fun r => (ev r : ℂ)) * Uᴴ)
    (hev : ∀ r, 0 ≤ ev r) : QuantumChannel ι κ where
  numKraus := Fintype.card (κ × ι)
  kraus idx :=
    let r := (Fintype.equivFin (κ × ι)).symm idx
    Matrix.of fun k i => ((Real.sqrt (ev r) : ℝ) : ℂ) * U (k, i) r
  tracePreserving := by
    have hJentry : ∀ p q : κ × ι,
        ∑ r : κ × ι, (((Real.sqrt (ev r) : ℝ) : ℂ) * U p r) *
            star (((Real.sqrt (ev r) : ℝ) : ℂ) * U q r) =
          ∑ a, Φ.kraus a p.1 p.2 * star (Φ.kraus a q.1 q.2) := by
      intro p q
      have h := congrFun (congrFun hspec p) q
      simp only [choiMatrix, Matrix.sum_apply, of_apply] at h
      rw [h, mul_diagonal_mul_conjTranspose_apply]
      refine sum_congr rfl fun r _ => ?_
      have hsq : ((Real.sqrt (ev r) : ℝ) : ℂ) * ((Real.sqrt (ev r) : ℝ) : ℂ) = (ev r : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hev r)
      simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
      calc
        (Real.sqrt (ev r) : ℂ) * U p r * ((Real.sqrt (ev r) : ℂ) * star (U q r))
            = U p r * ((Real.sqrt (ev r) : ℂ) * (Real.sqrt (ev r) : ℂ)) * star (U q r) := by ring
        _ = U p r * (ev r : ℂ) * star (U q r) := by rw [hsq]
    ext i j
    rw [Matrix.sum_apply, ← (Fintype.equivFin (κ × ι)).sum_comp]
    simp only [Equiv.symm_apply_apply, Matrix.mul_apply, conjTranspose_apply, of_apply]
    rw [Finset.sum_comm]
    have hre : ∀ k : κ,
        ∑ r : κ × ι, star (((Real.sqrt (ev r) : ℝ) : ℂ) * U (k, i) r) *
            (((Real.sqrt (ev r) : ℝ) : ℂ) * U (k, j) r) =
          ∑ a, star (Φ.kraus a k i) * Φ.kraus a k j := by
      intro k
      have := hJentry (k, j) (k, i)
      simpa only [mul_comm] using this
    simp_rw [hre]
    rw [Finset.sum_comm]
    have htp := congrFun (congrFun Φ.tracePreserving i) j
    simpa only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply] using htp

/-- Minimal Kraus representation of a quantum channel via spectral decomposition of its Choi
matrix, using exactly `|κ| · |ι|` Kraus operators. -/
noncomputable def minimalKraus (Φ : QuantumChannel ι κ) : QuantumChannel ι κ :=
  let hJ := choiMatrix_posSemidef Φ
  let h := exists_spectral_decomp hJ.isHermitian
  minimalKrausOfDecomp Φ h.choose h.choose_spec.choose
    h.choose_spec.choose_spec.2.1 (h.choose_spec.choose_spec.2.2 hJ)

theorem minimalKraus_numKraus (Φ : QuantumChannel ι κ) :
    Φ.minimalKraus.numKraus = Fintype.card κ * Fintype.card ι := by
  simp [minimalKraus, minimalKrausOfDecomp, Fintype.card_prod]

theorem apply_minimalKraus (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    Φ.minimalKraus.apply ρ = Φ.apply ρ := by
  have hJ := choiMatrix_posSemidef Φ
  have h := exists_spectral_decomp hJ.isHermitian
  set U : Matrix (κ × ι) (κ × ι) ℂ := h.choose
  set ev : κ × ι → ℝ := h.choose_spec.choose
  have hspec : choiMatrix Φ = U * (diagonal fun r => (ev r : ℂ)) * Uᴴ :=
    h.choose_spec.choose_spec.2.1
  have hev : ∀ r, 0 ≤ ev r := h.choose_spec.choose_spec.2.2 hJ
  have hJentry : ∀ p q : κ × ι,
      ∑ r : κ × ι, (((Real.sqrt (ev r) : ℝ) : ℂ) * U p r) *
          star (((Real.sqrt (ev r) : ℝ) : ℂ) * U q r) =
        ∑ a, Φ.kraus a p.1 p.2 * star (Φ.kraus a q.1 q.2) := by
    intro p q
    have h1 := congrFun (congrFun hspec p) q
    simp only [choiMatrix, Matrix.sum_apply, of_apply] at h1
    rw [h1, mul_diagonal_mul_conjTranspose_apply]
    refine sum_congr rfl fun r _ => ?_
    have hsq : ((Real.sqrt (ev r) : ℝ) : ℂ) * ((Real.sqrt (ev r) : ℝ) : ℂ) = (ev r : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hev r)
    simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
    calc
      (Real.sqrt (ev r) : ℂ) * U p r * ((Real.sqrt (ev r) : ℂ) * star (U q r))
          = U p r * ((Real.sqrt (ev r) : ℂ) * (Real.sqrt (ev r) : ℂ)) * star (U q r) := by ring
      _ = U p r * (ev r : ℂ) * star (U q r) := by rw [hsq]
  ext k l
  rw [apply_eq, apply_eq, Matrix.sum_apply, Matrix.sum_apply]
  change (∑ idx : Fin (Fintype.card (κ × ι)), _) = _
  rw [← (Fintype.equivFin (κ × ι)).sum_comp]
  have hkraus : ∀ r : κ × ι,
      (Φ.minimalKraus.kraus (Fintype.equivFin (κ × ι) r) * ρ *
        (Φ.minimalKraus.kraus (Fintype.equivFin (κ × ι) r))ᴴ) k l =
      ∑ j : ι, ∑ i : ι,
        ((Real.sqrt (ev r) : ℂ) * U (k, i) r * ρ i j) *
          star ((Real.sqrt (ev r) : ℂ) * U (l, j) r) := by
    intro r
    simp only [minimalKraus, minimalKrausOfDecomp, Equiv.symm_apply_apply, Matrix.mul_apply,
      conjTranspose_apply, of_apply, Finset.sum_mul, U, ev]
  simp_rw [hkraus]
  calc
    ∑ r : κ × ι, ∑ j : ι, ∑ i : ι,
        ((Real.sqrt (ev r) : ℂ) * U (k, i) r * ρ i j) *
          star ((Real.sqrt (ev r) : ℂ) * U (l, j) r)
        = ∑ j : ι, ∑ i : ι, ρ i j *
            ∑ r : κ × ι, ((Real.sqrt (ev r) : ℂ) * U (k, i) r) *
              star ((Real.sqrt (ev r) : ℂ) * U (l, j) r) := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine sum_congr rfl fun r _ => by ring
    _ = ∑ j : ι, ∑ i : ι, ρ i j * ∑ a, Φ.kraus a k i * star (Φ.kraus a l j) := by
          refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
          rw [hJentry (k, i) (l, j)]
    _ = ∑ a, (Φ.kraus a * ρ * (Φ.kraus a)ᴴ) k l := by
          simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
          trans ∑ j : ι, ∑ a, ∑ i : ι, Φ.kraus a k i * ρ i j * star (Φ.kraus a l j)
          · refine sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine sum_congr rfl fun a _ => by ring
          · rw [Finset.sum_comm]

end Basic

end QuantumChannel

end Papers.arxiv_2402_18647
