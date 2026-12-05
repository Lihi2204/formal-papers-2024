module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Duc Anh, "Rank of the derivative of
   the projection to symmetrized polydisc", arXiv:2406.18302 (v1),
   https://arxiv.org/abs/2406.18302v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Basic Definitions, Smoothness, Spectral Ball Openness, and Conjugation Invariance

Core objects and foundational analytic-algebraic properties for Tran Duc Anh, *Rank of the
derivative of the projection to symmetrized polydisc* (`arXiv:2406.18302v1`, Sections 1 and 2.1):

1. **Symmetrization map**: `sigmaCoeff n j M` (defined canonically via
   `Matrix.principalMinorSum` and bridged to characteristic polynomial coefficients and elementary
   symmetric polynomials of eigenvalues) and
   `symmetrizationMap n : Matrix (Fin n) (Fin n) ℂ → (Fin n → ℂ)`.
2. **Spectral ball and symmetrized polydisc**: `spectralBall n`
   (`{M | spectralRadius ℂ M < 1}`), `symmetrizedPolydisc n`
   (`symmetrizationMap n '' spectralBall n`), openness `isOpen_spectralBall`, smoothness
   `contDiff_symmetrizationMap`, and the characteristic polynomial reconstruction `polyOfVector`.
3. **Local lifting problem and minimal polynomial**: `HasLocalLifting` and the bridge between the
   paper's minimal-positive-degree annihilating polynomial (`IsMinimalPolyOfPaper`) and
   `minpoly ℂ B`.
4. **Similarity and conjugation invariance**: invariance of `symmetrizationMap`, `spectralBall`,
   and the rank (`Module.finrank` and `LinearMap.rank`) of the Fréchet derivative `fderiv` under
   conjugation by `GL_n(ℂ)` and matrix similarity (`Matrix.IsSimilar`).

## Main declarations

* `Papers.arxiv_2406_18302.sigmaCoeff`, `Papers.arxiv_2406_18302.symmetrizationMap`,
  `Papers.arxiv_2406_18302.spectralBall`, `Papers.arxiv_2406_18302.symmetrizedPolydisc`,
  `Papers.arxiv_2406_18302.polyOfVector`, `Papers.arxiv_2406_18302.HasLocalLifting`,
  `Papers.arxiv_2406_18302.IsMinimalPolyOfPaper`.
* `Papers.arxiv_2406_18302.sigmaCoeff_eq_neg_one_pow_mul_coeff_charpoly`,
  `Papers.arxiv_2406_18302.sigmaCoeff_eq_esymm_roots`,
  `Papers.arxiv_2406_18302.polyOfVector_symmetrizationMap`,
  `Papers.arxiv_2406_18302.eval_polyOfVector_symmetrizationMap`.
* `Papers.arxiv_2406_18302.isOpen_spectralBall`,
  `Papers.arxiv_2406_18302.contDiff_symmetrizationMap`,
  `Papers.arxiv_2406_18302.finrank_range_fderiv_symmetrizationMap_isSimilar`.

## Source correspondence

* Section 1 (`main.tex`, lines 113–117):
  `sigmaCoeff`, `symmetrizationMap`, `spectralBall`, `symmetrizedPolydisc`.
* Section 2.1 (`main.tex`, lines 132–136):
  `polyOfVector`, `polyOfVector_symmetrizationMap`, `HasLocalLifting`.
* Section 2.2 (`main.tex`, line 148):
  `IsMinimalPolyOfPaper`, `monic_and_isMinimalPolyOfPaper_iff`.
* Section 2.3–2.4 (`main.tex`, lines 155, 177):
  `symmetrizationMap_isSimilar`, `finrank_range_fderiv_symmetrizationMap_isSimilar`.

## Formalization Notes

None in this module (discrepancies at lines 171, 187, 203/205, and 226 are recorded and
repaired with counterexamples in `MainResult.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2406_18302

open scoped Matrix Matrix.Norms.Operator ContDiff ENNReal Topology

/-! ### 1. Symmetrization coefficients and characteristic polynomial bridge -/

section SymmetrizationDefs

/-- The `j`-th symmetrization invariant `σ_j(M)` of `M : Matrix (Fin n) (Fin n) ℂ`, defined via
order-`j` principal minor sums (agreeing with `(-1)^j` times the `(n - j)`-th coefficient of
`M.charpoly` for `j ≤ n` and the `j`-th elementary symmetric polynomial of its eigenvalues). -/
def sigmaCoeff (n j : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  M.principalMinorSum j

/-- Definitional expansion of `sigmaCoeff`. -/
theorem sigmaCoeff_def (n j : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    sigmaCoeff n j M = M.principalMinorSum j := by rfl

/-- By convention, the `0`-th symmetrization invariant `σ_0(M)` equals `1`. -/
@[simp]
theorem sigmaCoeff_zero (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    sigmaCoeff n 0 M = 1 := by
  exact M.principalMinorSum_zero

/-- The first symmetrization invariant `σ_1(M)` equals `M.trace`. -/
@[simp]
theorem sigmaCoeff_one (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    sigmaCoeff n 1 M = M.trace := by
  exact M.principalMinorSum_one

/-- The top symmetrization invariant `σ_n(M)` equals `M.det`. -/
@[simp]
theorem sigmaCoeff_self (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    sigmaCoeff n n M = M.det := by
  simpa [sigmaCoeff_def] using M.principalMinorSum_card

/-- For `n < j`, `σ_j(M) = 0` since an `n × n` matrix has no principal minors of order `j`. -/
theorem sigmaCoeff_eq_zero_of_lt {n j : ℕ} (hj : n < j) (M : Matrix (Fin n) (Fin n) ℂ) :
    sigmaCoeff n j M = 0 := by
  exact M.principalMinorSum_eq_zero_of_card_lt (by simpa using hj)

/-- Gantmacher's relation: for `j ≤ n`, `σ_j(M) = (-1)^j * M.charpoly.coeff (n - j)`. -/
theorem sigmaCoeff_eq_neg_one_pow_mul_coeff_charpoly {n j : ℕ} (hj : j ≤ n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    sigmaCoeff n j M = (-1 : ℂ) ^ j * M.charpoly.coeff (n - j) := by
  have h := M.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum
    (by simpa using hj)
  simp only [Fintype.card_fin] at h
  rw [sigmaCoeff_def, h, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

/-- Characteristic polynomial coefficient formula:
for `j ≤ n`, `M.charpoly.coeff (n - j) = (-1)^j * σ_j(M)`. -/
theorem coeff_charpoly_sub_eq_neg_one_pow_mul_sigmaCoeff {n j : ℕ} (hj : j ≤ n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    M.charpoly.coeff (n - j) = (-1 : ℂ) ^ j * sigmaCoeff n j M := by
  simpa [Fintype.card_fin, sigmaCoeff_def] using
    M.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (by simpa using hj)

/-- Vieta's formula: `σ_j(M)` equals the `j`-th elementary symmetric polynomial of the roots of
`M.charpoly` (counting algebraic multiplicities). -/
theorem sigmaCoeff_eq_esymm_roots (n j : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    sigmaCoeff n j M = M.charpoly.roots.esymm j := by
  have hdeg : M.charpoly.natDegree = n := by simp [M.charpoly_natDegree_eq_dim]
  have hsplit : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  have hcard : Multiset.card M.charpoly.roots = n := by
    rw [hsplit.natDegree_eq_card_roots.symm, hdeg]
  by_cases hj : j ≤ n
  · have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits hsplit (k := n - j) (by omega)
    rw [hdeg, M.charpoly_monic.leadingCoeff, one_mul, show n - (n - j) = j by omega] at hvieta
    rw [sigmaCoeff_eq_neg_one_pow_mul_coeff_charpoly hj, hvieta, ← mul_assoc, ← mul_pow,
      neg_mul_neg, one_mul, one_pow, one_mul]
  · have hlt : n < j := Nat.lt_of_not_ge hj
    rw [sigmaCoeff_eq_zero_of_lt hlt]
    have hcard_lt : Multiset.card M.charpoly.roots < j := hcard.symm ▸ hlt
    exact (Multiset.esymm_of_card_lt hcard_lt).symm

/-- Conjugation invariance of `sigmaCoeff` under `GL_n(ℂ)`. -/
theorem sigmaCoeff_units_conj {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (M : Matrix (Fin n) (Fin n) ℂ) (j : ℕ) :
    sigmaCoeff n j ((P : Matrix (Fin n) (Fin n) ℂ) * M * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)) =
      sigmaCoeff n j M := by
  exact M.principalMinorSum_units_conj P j

/-- Similarity invariance of `sigmaCoeff`. -/
theorem sigmaCoeff_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : A.IsSimilar B)
    (j : ℕ) : sigmaCoeff n j A = sigmaCoeff n j B := by
  obtain ⟨P, rfl⟩ := Matrix.isSimilar_iff.mp h
  exact (sigmaCoeff_units_conj P A j).symm

/-- The **symmetrization map** `π : ℂ^{n × n} → ℂ^n`, `M ↦ (σ_1(M), ..., σ_n(M))`. -/
def symmetrizationMap (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℂ :=
  fun j ↦ sigmaCoeff n (j.1 + 1) M

/-- Definitional expansion of `symmetrizationMap`. -/
theorem symmetrizationMap_def (n : ℕ) :
    symmetrizationMap n = fun M j ↦ sigmaCoeff n (j.1 + 1) M := by rfl

/-- Coordinate evaluation of `symmetrizationMap`: coordinate `j` equals `σ_{j+1}(M)`. -/
@[simp]
theorem symmetrizationMap_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    symmetrizationMap n M j = sigmaCoeff n (j.1 + 1) M := by rfl

/-- Conjugation invariance of `symmetrizationMap`. -/
theorem symmetrizationMap_units_conj {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    symmetrizationMap n
        ((P : Matrix (Fin n) (Fin n) ℂ) * M * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)) =
      symmetrizationMap n M := by
  ext j
  exact sigmaCoeff_units_conj P M (j.1 + 1)

/-- Similarity invariance of `symmetrizationMap`. -/
theorem symmetrizationMap_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : A.IsSimilar B) :
    symmetrizationMap n A = symmetrizationMap n B := by
  ext j
  exact sigmaCoeff_isSimilar h (j.1 + 1)

/-- The polynomial `P_{[v]}(t) = t^n + ∑_{j=1}^n (-1)^j v_j t^{n-j}` associated to `v : ℂ^n`. -/
noncomputable def polyOfVector {n : ℕ} (v : Fin n → ℂ) : Polynomial ℂ :=
  Polynomial.X ^ n +
    ∑ j : Fin n, Polynomial.C ((-1 : ℂ) ^ (j.1 + 1) * v j) * Polynomial.X ^ (n - (j.1 + 1))

/-- Definitional expansion of `polyOfVector`. -/
theorem polyOfVector_def {n : ℕ} (v : Fin n → ℂ) :
    polyOfVector v =
      Polynomial.X ^ n +
        ∑ j : Fin n, Polynomial.C ((-1 : ℂ) ^ (j.1 + 1) * v j) *
          Polynomial.X ^ (n - (j.1 + 1)) := by rfl

/-- Evaluation of `polyOfVector v` at `t : ℂ`. -/
@[simp]
theorem eval_polyOfVector {n : ℕ} (v : Fin n → ℂ) (t : ℂ) :
    (polyOfVector v).eval t =
      t ^ n + ∑ j : Fin n, (-1 : ℂ) ^ (j.1 + 1) * v j * t ^ (n - (j.1 + 1)) := by
  simp [polyOfVector_def, Polynomial.eval_finsetSum]

/-- `P_{[π(M)]}` equals the characteristic polynomial `M.charpoly` for every `M : ℂ^{n × n}`. -/
theorem polyOfVector_symmetrizationMap (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    polyOfVector (symmetrizationMap n M) = M.charpoly := by
  ext k
  rw [polyOfVector_def, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hkn : k = n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), hkn]
    have hsum0 : ∑ j : Fin n,
        (if n = n - (j.1 + 1) then (-1 : ℂ) ^ (j.1 + 1) * symmetrizationMap n M j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)
    rw [hsum0, add_zero]
    have hdeg : M.charpoly.natDegree = n := by simp [M.charpoly_natDegree_eq_dim]
    conv_rhs => arg 2; rw [← hdeg]
    exact M.charpoly_monic.leadingCoeff.symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn), zero_add]
    by_cases hlt : k < n
    · have hk_eq : ∃! j : Fin n, k = n - (j.1 + 1) := by
        refine ⟨⟨n - 1 - k, by omega⟩, by dsimp; omega, fun j hj ↦ ?_⟩
        ext
        dsimp at hj ⊢
        omega
      obtain ⟨j₀, hj₀, huniq⟩ := hk_eq
      rw [Finset.sum_eq_single j₀]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj₀ h), hj₀, symmetrizationMap_apply,
          ← coeff_charpoly_sub_eq_neg_one_pow_mul_sigmaCoeff (by omega)]
      · intro j _ hne
        exact ite_eq_right_iff.mpr (fun h ↦ absurd (huniq j h) hne)
      · intro hmem
        exact (hmem (Finset.mem_univ j₀)).elim
    · have hgt : M.charpoly.natDegree < k := by
        simpa [M.charpoly_natDegree_eq_dim] using Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
          (Ne.symm hkn)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)

/-- Evaluating `P_{[π(M)]}` at `t : ℂ` yields `det (t I - M)`. -/
theorem eval_polyOfVector_symmetrizationMap (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    (polyOfVector (symmetrizationMap n M)).eval t =
      (t • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det := by
  rw [polyOfVector_symmetrizationMap]
  change Polynomial.evalRingHom t (M.charmatrix.det) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.charmatrix_apply_eq]
  · simp [hij]

end SymmetrizationDefs

/-! ### 2. Spectral ball, openness, symmetrized polydisc, and local lifting -/

section SpectralBall

/-- The **spectral ball** `Ω_n = {M ∈ ℂ^{n × n} : r(M) < 1}`. -/
def spectralBall (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {M | spectralRadius ℂ M < 1}

/-- Membership in `spectralBall n` unfolds to `spectralRadius ℂ M < 1`. -/
theorem mem_spectralBall_iff (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    M ∈ spectralBall n ↔ spectralRadius ℂ M < 1 := by rfl

/-- Characterization of `spectralBall n` in terms of `spectrum ℂ M`. -/
theorem mem_spectralBall_iff_forall_mem_spectrum (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    M ∈ spectralBall n ↔ ∀ z ∈ spectrum ℂ M, ‖z‖ < 1 := by
  rw [mem_spectralBall_iff]
  cases n with
  | zero =>
    have hspec : spectrum ℂ M = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      exact hz (isUnit_of_subsingleton _)
    have hrad : spectralRadius ℂ M = 0 := by
      rw [spectralRadius_eq_of_unital, hspec]
      simp
    simp
  | succ m =>
    constructor
    · intro hlt z hz
      have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ M) ↦ (‖k‖₊ : ℝ≥0∞)) z hz
      have hz_lt : (‖z‖₊ : ℝ≥0∞) < (1 : ℝ≥0∞) := lt_of_le_of_lt hle hlt
      exact_mod_cast hz_lt
    · intro hlt
      refine spectrum.spectralRadius_lt_of_forall_lt M (r := 1) ?_
      intro z hz
      exact_mod_cast hlt z hz

/-- Characterization of `spectralBall n` in terms of roots of `M.charpoly`. -/
theorem mem_spectralBall_iff_forall_isRoot (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    M ∈ spectralBall n ↔ ∀ z : ℂ, M.charpoly.IsRoot z → ‖z‖ < 1 := by
  rw [mem_spectralBall_iff_forall_mem_spectrum]
  simp_rw [Matrix.mem_spectrum_iff_isRoot_charpoly]

/-- `spectralBall n` is invariant under conjugation by `GL_n(ℂ)`. -/
theorem mem_spectralBall_units_conj {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    {M : Matrix (Fin n) (Fin n) ℂ} :
    ((P : Matrix (Fin n) (Fin n) ℂ) * M * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)) ∈
        spectralBall n ↔
      M ∈ spectralBall n := by
  simp_rw [mem_spectralBall_iff_forall_isRoot]
  have hcp : ((P : Matrix (Fin n) (Fin n) ℂ) * M * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)).charpoly =
      M.charpoly :=
    (Matrix.IsSimilar.symm ⟨P, rfl⟩).charpoly_eq
  rw [hcp]

/-- `spectralBall n` is invariant under matrix similarity. -/
theorem mem_spectralBall_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : A.IsSimilar B) : A ∈ spectralBall n ↔ B ∈ spectralBall n := by
  obtain ⟨P, rfl⟩ := Matrix.isSimilar_iff.mp h
  exact (mem_spectralBall_units_conj P).symm

/-- The spectral ball `Ω_n` is an open subset of `Matrix (Fin n) (Fin n) ℂ` under the `L∞`
operator norm topology. -/
theorem isOpen_spectralBall (n : ℕ) : IsOpen (spectralBall n) := by
  cases n with
  | zero =>
    have huniv : spectralBall 0 = Set.univ := by
      ext M
      simp [mem_spectralBall_iff_forall_isRoot, Matrix.charpoly_isEmpty]
    rw [huniv]
    exact isOpen_univ
  | succ m =>
    rw [isOpen_iff_mem_nhds]
    intro B hB
    have hsub : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right]
      exact (mem_spectralBall_iff_forall_mem_spectrum (m + 1) B).mp hB z hz
    have huhc :
        UpperHemicontinuous (spectrum ℂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ → Set ℂ) :=
      upperHemicontinuous_spectrum ℂ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    have hmem : Metric.ball (0 : ℂ) 1 ∈ 𝓝ˢ (spectrum ℂ B) :=
      Metric.isOpen_ball.mem_nhdsSet.mpr hsub
    have hnhds := (upperHemicontinuousAt_iff.mp (huhc.upperHemicontinuousAt B)) _ hmem
    refine Filter.mem_of_superset hnhds fun M hM ↦ ?_
    rw [mem_spectralBall_iff_forall_mem_spectrum]
    intro z hz
    have hzball : z ∈ Metric.ball (0 : ℂ) 1 := Metric.isOpen_ball.mem_nhdsSet.mp hM hz
    rwa [Metric.mem_ball, dist_zero_right] at hzball

/-- The **symmetrized polydisc** `𝔾_n = π(Ω_n) ⊆ ℂ^n`. -/
def symmetrizedPolydisc (n : ℕ) : Set (Fin n → ℂ) :=
  symmetrizationMap n '' spectralBall n

/-- Membership in `symmetrizedPolydisc n` unfolds to existence of a preimage in `spectralBall n`. -/
theorem mem_symmetrizedPolydisc_iff (n : ℕ) (w : Fin n → ℂ) :
    w ∈ symmetrizedPolydisc n ↔ ∃ M ∈ spectralBall n, symmetrizationMap n M = w := by rfl

/-- The **local lifting problem** for a holomorphic map `φ : 𝔻_ε → 𝔾_n` at `B ∈ Ω_n` with
`φ(0) = π(B)`: existence of a holomorphic lift `Φ : 𝔻_{ε'} → Ω_n` on some `0 < ε' < ε` with
`Φ(0) = B` and `π ∘ Φ = φ`. -/
def HasLocalLifting {n : ℕ} (ε : ℝ) (φ : ℂ → Fin n → ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ ε' ∈ Set.Ioo 0 ε, ∃ Φ : ℂ → Matrix (Fin n) (Fin n) ℂ,
    DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) ε') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) ε', Φ z ∈ spectralBall n) ∧
      Φ 0 = B ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ε', symmetrizationMap n (Φ z) = φ z

/-- Definitional equivalence for `HasLocalLifting`. -/
theorem hasLocalLifting_iff {n : ℕ} (ε : ℝ) (φ : ℂ → Fin n → ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    HasLocalLifting ε φ B ↔
      ∃ ε' ∈ Set.Ioo 0 ε, ∃ Φ : ℂ → Matrix (Fin n) (Fin n) ℂ,
        DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) ε') ∧
          (∀ z ∈ Metric.ball (0 : ℂ) ε', Φ z ∈ spectralBall n) ∧
          Φ 0 = B ∧
          ∀ z ∈ Metric.ball (0 : ℂ) ε', symmetrizationMap n (Φ z) = φ z := by rfl

end SpectralBall

/-! ### 3. Minimal polynomial equivalence -/

section MinimalPolynomial

/-- Smallest-positive-degree annihilating polynomial predicate on `B ∈ ℂ^{n × n}`:
a polynomial `P ∈ ℂ[X]` of smallest positive degree satisfying `P(B) = 0`. -/
def IsMinimalPolyOfPaper {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (P : Polynomial ℂ) : Prop :=
  0 < P.natDegree ∧ Polynomial.aeval B P = 0 ∧
    ∀ Q : Polynomial ℂ, 0 < Q.natDegree → Polynomial.aeval B Q = 0 →
      P.natDegree ≤ Q.natDegree

/-- Definitional equivalence for `IsMinimalPolyOfPaper`. -/
theorem isMinimalPolyOfPaper_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (P : Polynomial ℂ) :
    IsMinimalPolyOfPaper B P ↔
      0 < P.natDegree ∧ Polynomial.aeval B P = 0 ∧
        ∀ Q : Polynomial ℂ, 0 < Q.natDegree → Polynomial.aeval B Q = 0 →
          P.natDegree ≤ Q.natDegree := by rfl

/-- For `n > 0`, `minpoly ℂ B` satisfies `IsMinimalPolyOfPaper B`. -/
theorem isMinimalPolyOfPaper_minpoly {n : ℕ} (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℂ) :
    IsMinimalPolyOfPaper B (minpoly ℂ B) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hint : IsIntegral ℂ B := Algebra.IsIntegral.isIntegral B
  have hpos : 0 < (minpoly ℂ B).natDegree := minpoly.natDegree_pos hint
  refine ⟨hpos, minpoly.aeval ℂ B, fun Q hQ_pos hQ ↦ ?_⟩
  have hQ_ne : Q ≠ 0 := by
    intro h0
    simp [h0] at hQ_pos
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ B hQ) hQ_ne

/-- For `n > 0`, a monic polynomial `P ∈ ℂ[X]` satisfies `IsMinimalPolyOfPaper B P` if and only
if `P = minpoly ℂ B`. -/
theorem monic_and_isMinimalPolyOfPaper_iff {n : ℕ} (hn : 0 < n)
    (B : Matrix (Fin n) (Fin n) ℂ) (P : Polynomial ℂ) :
    P.Monic ∧ IsMinimalPolyOfPaper B P ↔ P = minpoly ℂ B := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · rintro ⟨hP_mon, _, hP_aeval, hP_min⟩
    have hint : IsIntegral ℂ B := Algebra.IsIntegral.isIntegral B
    have hmon_min : (minpoly ℂ B).Monic := minpoly.monic hint
    have hdvd : minpoly ℂ B ∣ P := minpoly.dvd ℂ B hP_aeval
    have hdeg_le : P.natDegree ≤ (minpoly ℂ B).natDegree :=
      hP_min (minpoly ℂ B) (minpoly.natDegree_pos hint) (minpoly.aeval ℂ B)
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_min hP_mon hdvd hdeg_le
  · rintro rfl
    exact ⟨minpoly.monic (Algebra.IsIntegral.isIntegral B), isMinimalPolyOfPaper_minpoly hn B⟩

end MinimalPolynomial

/-! ### 4. Smoothness and conjugation invariance of `rank(π'(B))` -/

section SmoothnessAndRankInvariance

private noncomputable def submatrixCLM (n : ℕ) (s : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix s s ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.submatrix (Subtype.val : s → Fin n) Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Each `sigmaCoeff n j` is `ℂ`-smooth (`C^ω`) on `Matrix (Fin n) (Fin n) ℂ`. -/
theorem contDiff_sigmaCoeff (n j : ℕ) {r : ℕ∞ω} :
    ContDiff ℂ r (sigmaCoeff n j) := by
  have heq : sigmaCoeff n j =
      fun M ↦ ∑ s ∈ Finset.univ.powersetCard j, (submatrixCLM n s M).det := by
    ext M
    rw [sigmaCoeff_def, Matrix.principalMinorSum_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.principalMinor_def]
    rfl
  rw [heq]
  exact ContDiff.sum fun s _ ↦ (Matrix.contDiff_det (r := r)).comp (submatrixCLM n s).contDiff

/-- Each `sigmaCoeff n j` is `ℂ`-differentiable everywhere on `Matrix (Fin n) (Fin n) ℂ`. -/
theorem differentiable_sigmaCoeff (n j : ℕ) :
    Differentiable ℂ (sigmaCoeff n j) :=
  (contDiff_sigmaCoeff n j (r := (1 : ℕ))).differentiable one_ne_zero

/-- The symmetrization map `π : ℂ^{n × n} → ℂ^n` is `ℂ`-smooth (`C^ω`). -/
theorem contDiff_symmetrizationMap (n : ℕ) {r : ℕ∞ω} :
    ContDiff ℂ r (symmetrizationMap n) :=
  contDiff_pi.mpr fun j ↦ contDiff_sigmaCoeff n (j.1 + 1)

/-- The symmetrization map `π : ℂ^{n × n} → ℂ^n` is `ℂ`-differentiable everywhere. -/
theorem differentiable_symmetrizationMap (n : ℕ) :
    Differentiable ℂ (symmetrizationMap n) :=
  (contDiff_symmetrizationMap n (r := (1 : ℕ))).differentiable one_ne_zero

/-- At any `B ∈ Ω_n`, `fderivWithin ℂ π Ω_n B` agrees with the total Fréchet derivative
`fderiv ℂ π B`. -/
theorem fderivWithin_symmetrizationMap_eq_fderiv {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B ∈ spectralBall n) :
    fderivWithin ℂ (symmetrizationMap n) (spectralBall n) B =
      fderiv ℂ (symmetrizationMap n) B :=
  fderivWithin_of_mem_nhds ((isOpen_spectralBall n).mem_nhds hB)

private noncomputable def conjCLM {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦
        (P : Matrix (Fin n) (Fin n) ℂ) * M * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
      map_add' := fun M₁ M₂ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

private lemma conjCLM_surjective {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Function.Surjective (conjCLM P) := by
  intro N
  refine ⟨(P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) * N * (P : Matrix (Fin n) (Fin n) ℂ), ?_⟩
  simp only [conjCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  calc
    (P : Matrix (Fin n) (Fin n) ℂ) *
        ((P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) * N * (P : Matrix (Fin n) (Fin n) ℂ)) *
        (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
      = ((P : Matrix (Fin n) (Fin n) ℂ) * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)) * N *
          ((P : Matrix (Fin n) (Fin n) ℂ) * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)) := by
        simp only [Matrix.mul_assoc]
    _ = 1 * N * 1 := by rw [← Units.val_mul P P⁻¹, mul_inv_cancel, Units.val_one]
    _ = N := by rw [Matrix.one_mul, Matrix.mul_one]

/-- The range of `fderiv ℂ (symmetrizationMap n)` is invariant under `GL_n(ℂ)` conjugation. -/
theorem range_fderiv_symmetrizationMap_units_conj {n : ℕ}
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (B : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.range
        (fderiv ℂ (symmetrizationMap n)
          ((P : Matrix (Fin n) (Fin n) ℂ) * B *
            (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ))).toLinearMap =
      LinearMap.range (fderiv ℂ (symmetrizationMap n) B).toLinearMap := by
  let B' := (P : Matrix (Fin n) (Fin n) ℂ) * B * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
  have hcomp : symmetrizationMap n ∘ conjCLM P = symmetrizationMap n := by
    ext M j
    exact symmetrizationMap_units_conj P M |> fun h ↦ congrFun h j
  have hdf :
      HasFDerivAt (symmetrizationMap n ∘ conjCLM P)
        ((fderiv ℂ (symmetrizationMap n) B').comp (conjCLM P)) B :=
    (differentiable_symmetrizationMap n B').hasFDerivAt.comp B (conjCLM P).hasFDerivAt
  rw [hcomp] at hdf
  have heq : (fderiv ℂ (symmetrizationMap n) B').comp (conjCLM P) =
      fderiv ℂ (symmetrizationMap n) B :=
    hdf.fderiv.symm.trans (differentiable_symmetrizationMap n B).hasFDerivAt.fderiv
  have hlin : (fderiv ℂ (symmetrizationMap n) B').toLinearMap.comp (conjCLM P).toLinearMap =
      (fderiv ℂ (symmetrizationMap n) B).toLinearMap := by
    ext M j
    exact congrFun (congrArg (fun L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) ↦ L M) heq) j
  rw [← hlin, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.mpr (conjCLM_surjective P)

/-- The `Module.finrank` of the range of `π'(B)` is invariant under matrix similarity. -/
theorem finrank_range_fderiv_symmetrizationMap_isSimilar {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (h : A.IsSimilar B) :
    Module.finrank ℂ (LinearMap.range (fderiv ℂ (symmetrizationMap n) A).toLinearMap) =
      Module.finrank ℂ (LinearMap.range (fderiv ℂ (symmetrizationMap n) B).toLinearMap) := by
  obtain ⟨P, rfl⟩ := Matrix.isSimilar_iff.mp h
  exact (congrArg (fun S : Submodule ℂ (Fin n → ℂ) ↦ Module.finrank ℂ S)
    (range_fderiv_symmetrizationMap_units_conj P A)).symm

/-- The `LinearMap.rank` of `π'(B)` is invariant under matrix similarity. -/
theorem rank_fderiv_symmetrizationMap_isSimilar {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (h : A.IsSimilar B) :
    LinearMap.rank (fderiv ℂ (symmetrizationMap n) A).toLinearMap =
      LinearMap.rank (fderiv ℂ (symmetrizationMap n) B).toLinearMap := by
  obtain ⟨P, rfl⟩ := Matrix.isSimilar_iff.mp h
  change Module.rank ℂ (LinearMap.range _) = Module.rank ℂ (LinearMap.range _)
  exact (congrArg (fun S : Submodule ℂ (Fin n → ℂ) ↦ Module.rank ℂ S)
    (range_fderiv_symmetrizationMap_units_conj P A)).symm

end SmoothnessAndRankInvariance

end Papers.arxiv_2406_18302
