module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Shahbaz, Madhu N. Belur, Chayan
   Bhawal, Debasattam Pal, "Optimal k-centers of a graph: a control-theoretic approach",
   arXiv:2406.05512, https://arxiv.org/abs/2406.05512. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2406_05512.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2406_05512.TridiagonalCharpoly

/-!
# Path-Graph Laplacian Spectrum, Nodal Zero Loci, and Endpoint-Perturbed Eigenvalues

Explicit Laplacian eigenvalues and eigenvectors of `SimpleGraph.pathGraph n` bridged to
upstream `SimpleGraph.pathLaplacianEigenvalue` and `SimpleGraph.pathLaplacianBasis`
(`PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian`), physical `k`-center sets and
eigenvector nodal zero loci, and exact spectra and monotonicity of `Matrix.poissonTridiag`
(`PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson`) and boundary
pseudo-Toeplitz path blocks via `Matrix.IsHermitian.{eigenvaluesInc, minEigenvalue}` from
`arXiv:2406.05512v1`, proved under standard Lean axioms.

## Main declarations

- **Hermitian spectral helpers**: `minEigenvalue_submatrix_equiv`,
  `eigenvaluesInc_eq_of_strictMono_eigenvectors`,
  `minEigenvalue_eq_of_strictMono_eigenvectors`, `isHermitian_lapMatrix_add_single`,
  `isHermitian_lapMatrix_add_two_singles`.
- **Path-graph Laplacian spectrum**: `pathLaplacianEigenvalue_strictMono_fin`,
  `pathLaplacianEigenvalue_injective_fin`, `pathLaplacianEigenvalue_lt_four_fin`,
  `pathLapEigenvec`, `pathLapEigenvec_eq_smul_pathLaplacianBasis`,
  `lapMatrix_pathGraph_mulVec_pathLapEigenvec`, `pathLapEigenvec_dotProduct_self`,
  `eigenvaluesInc_lapMatrix_pathGraph`, `exists_smul_pathLapEigenvec_of_mulVec`.
- **Nodal zero loci**: `pathOptimalCenterIdx`, `pathOptimalCenters`,
  `card_pathOptimalCenters`, `mem_pathOptimalCenters_iff_mul_eq`,
  `pathLapEigenvec_eq_zero_iff`, `eq_zero_iff_mem_pathOptimalCenters_of_mulVec`,
  `fiedler_eigenvector_eq_zero_iff`, `third_eigenvector_eq_zero_iff`.
- **Poisson tridiagonal & boundary pseudo-Toeplitz blocks**:
  `minEigenvalue_poissonTridiag_eq_two_sub_two_cos`,
  `minEigenvalue_isHermitian_poissonTridiag`, `minEigenvalue_poissonTridiag_strictAnti`,
  `boundaryPseudoToeplitz`, `boundaryPseudoToeplitz_eq_poissonTridiag_sub`,
  `minEigenvalue_boundaryPseudoToeplitz`,
  `minEigenvalue_boundaryPseudoToeplitz_strictAnti`, `minEigenvalue_lapMatrix_add_last`,
  `minEigenvalue_lapMatrix_add_first`, `minEigenvalue_lapMatrix_two_mul_add_endpoints`,
  `lemma_perturbedLvsN_eq`, `lemma_perturbedLvsN_strictAnti`,
  `lemma_perturbedLvsN_two_mul_strictAnti`.

## Source correspondence

Corresponds to `\label{prop:pathEigvalEigvec}`, `\label{thm:1port_path_Eigenshift}` (3),
`\label{thm:2ports_path_Eigenshift}` (3), `\label{thm:kports_path}` (2), and
`\label{lem:perturbedLvsN}` in `arXiv:2406.05512`.
-/

public section

open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2406_05512

open Matrix SimpleGraph

/-! ### 1. Reindexing Invariance and Simple Symmetric Spectrum Helpers -/

section SimpleSymmetricSpectrum

private lemma minEigenvalue_submatrix_le {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Nonempty V] [Nonempty W] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (e : W ≃ V) :
    (hA.submatrix e).minEigenvalue ≤ hA.minEigenvalue := by
  obtain ⟨v, hv1, hvEig⟩ := exists_unit_eigenvector_minEigenvalue hA
  have hvne : v ∘ e ≠ 0 := fun h0 ↦ by
    have hsum : (v ∘ e) ⬝ᵥ (v ∘ e) = v ⬝ᵥ v := Equiv.sum_comp e fun x ↦ v x * v x
    simp only [h0, zero_dotProduct] at hsum; linarith
  refine minEigenvalue_le_of_eigenvector (hA.submatrix e) hvne ?_
  ext w
  simpa [Matrix.mulVec, dotProduct, Function.comp_apply,
    Equiv.sum_comp e fun u ↦ A (e w) u * v u] using congrFun hvEig (e w)

/-- Reindexing a real symmetric matrix by an equivalence preserves
`Matrix.IsHermitian.minEigenvalue`. -/
theorem minEigenvalue_submatrix_equiv {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Nonempty V] [Nonempty W] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (e : W ≃ V) :
    (hA.submatrix e).minEigenvalue = hA.minEigenvalue := by
  refine le_antisymm (minEigenvalue_submatrix_le hA e) ?_
  have hcongr := Matrix.IsHermitian.minEigenvalue_congr
    (show A = (A.submatrix e e).submatrix e.symm e.symm by simp [Matrix.submatrix_submatrix])
    hA ((hA.submatrix e).submatrix e.symm)
  rw [hcongr]
  exact minEigenvalue_submatrix_le (hA.submatrix e) e.symm

private lemma isHermitian_minEigenvalue_eq_isSymm {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hH : A.IsHermitian) (hS : A.IsSymm) :
    hH.minEigenvalue = hS.minEigenvalue :=
  le_antisymm
    (hS.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ hH.minEigenvalue_mul_dotProduct_le c)
    (le_minEigenvalue_of_forall_dotProduct hH hS.minEigenvalue_mul_dotProduct_le)

private lemma dotProduct_eq_zero_of_mulVec_ne {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂) {v w : Fin m → ℝ}
    (hv : A *ᵥ v = μ₁ • v) (hw : A *ᵥ w = μ₂ • w) : v ⬝ᵥ w = 0 := by
  have hsym : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA
  have h1 : μ₁ * (v ⬝ᵥ w) = (A *ᵥ v) ⬝ᵥ w := by rw [hv, smul_dotProduct, smul_eq_mul]
  have h2 : (A *ᵥ v) ⬝ᵥ w = μ₂ * (v ⬝ᵥ w) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hw,
      smul_dotProduct, smul_eq_mul, dotProduct_comm]
  exact (mul_eq_zero.mp (show (μ₁ - μ₂) * (v ⬝ᵥ w) = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hne)

private noncomputable def mkEigenOrthonormalBasis {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {μ : Fin m → ℝ} (hμ : StrictMono μ) {v : Fin m → Fin m → ℝ}
    (heig : ∀ k, A *ᵥ v k = μ k • v k) (hne : ∀ k, v k ≠ 0) :
    OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) := by
  let u : Fin m → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ WithLp.toLp 2 ((Real.sqrt (v k ⬝ᵥ v k))⁻¹ • v k)
  have hon : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro j k
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (hne j)
      have hpos : 0 < v j ⬝ᵥ v j := by
        simpa [dotProduct, sq] using
          Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
            ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
      simp only [↓reduceIte]
      rw [show (Real.sqrt (v j ⬝ᵥ v j))⁻¹ *
            ((Real.sqrt (v j ⬝ᵥ v j))⁻¹ * (v j ⬝ᵥ v j)) =
          (Real.sqrt (v j ⬝ᵥ v j) * Real.sqrt (v j ⬝ᵥ v j))⁻¹ * (v j ⬝ᵥ v j) by ring,
        Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    · simp [hjk, dotProduct_eq_zero_of_mulVec_ne hA (hμ.injective.ne (Ne.symm hjk))
        (heig k) (heig j)]
  exact OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm).ge

/-- `hA.eigenvaluesInc` equals `μ` when `v` is a family of nonzero eigenvectors of `A` with
strictly increasing eigenvalues `μ`. -/
theorem eigenvaluesInc_eq_of_strictMono_eigenvectors {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) {μ : Fin m → ℝ} (hμ : StrictMono μ)
    {v : Fin m → Fin m → ℝ} (heig : ∀ k, A *ᵥ v k = μ k • v k) (hne : ∀ k, v k ≠ 0)
    (j : Fin m) :
    hA.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j) = μ j := by
  let b := mkEigenOrthonormalBasis hA hμ heig hne
  let e : Fin m ≃ Fin (Fintype.card (Fin m)) :=
    { toFun := fun x ↦ ⟨m - 1 - x.1, by have := x.isLt; simp only [Fintype.card_fin]; omega⟩
      invFun := fun y ↦ ⟨m - 1 - y.1, by
        have := y.isLt; simp only [Fintype.card_fin] at this; omega⟩
      left_inv := fun x ↦ by ext; dsimp; omega
      right_inv := fun y ↦ by
        ext; dsimp; have := y.isLt; simp only [Fintype.card_fin] at this; omega }
  have hμ' : Antitone (fun i ↦ μ (e.symm i)) := fun i k hik ↦
    hμ.monotone (show m - 1 - k.1 ≤ m - 1 - i.1 by omega)
  have hw : ∀ i, A *ᵥ ((b.reindex e) i).ofLp = μ (e.symm i) • ((b.reindex e) i).ofLp :=
    fun i ↦ by
      rw [OrthonormalBasis.reindex_apply]
      have hb : (b (e.symm i)).ofLp =
          (Real.sqrt (v (e.symm i) ⬝ᵥ v (e.symm i)))⁻¹ • v (e.symm i) := by
        simp [b, mkEigenOrthonormalBasis]
      rw [hb, Matrix.mulVec_smul, heig (e.symm i), smul_comm]
  rw [eigenvaluesInc_eq_of_eigenbasis hA (b.reindex e) hμ' hw]
  congr 1; ext; dsimp [e]; simp only [Fintype.card_fin]; omega

/-- `hA.minEigenvalue` equals `μ 0` when `1 ≤ m` and `v` is a family of nonzero eigenvectors
of `A` with strictly increasing eigenvalues `μ`. -/
theorem minEigenvalue_eq_of_strictMono_eigenvectors {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) {μ : Fin m → ℝ} (hμ : StrictMono μ)
    {v : Fin m → Fin m → ℝ} (heig : ∀ k, A *ᵥ v k = μ k • v k) (hne : ∀ k, v k ≠ 0) :
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    hA.minEigenvalue = μ ⟨0, hm⟩ := by
  intro _
  rw [hA.minEigenvalue_def]
  simpa using eigenvaluesInc_eq_of_strictMono_eigenvectors hA hμ heig hne ⟨0, hm⟩

private lemma exists_smul_of_mulVec_strictMono_eigenvectors {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) {μ : Fin m → ℝ} (hμ : StrictMono μ)
    {v : Fin m → Fin m → ℝ} (heig : ∀ k, A *ᵥ v k = μ k • v k) (hne : ∀ k, v k ≠ 0)
    (j : Fin m) {w : Fin m → ℝ} (hw : A *ᵥ w = μ j • w) : ∃ c : ℝ, w = c • v j := by
  let b := mkEigenOrthonormalBasis hA hμ heig hne
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 w
  have hb : ∀ k, (b k).ofLp = (Real.sqrt (v k ⬝ᵥ v k))⁻¹ • v k := fun k ↦ by
    simp [b, mkEigenOrthonormalBasis]
  have hrepr : ∀ k : Fin m, k ≠ j → b.repr x k = 0 := fun k hkj ↦ by
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change w ⬝ᵥ (b k).ofLp = 0; rw [hb k, dotProduct_smul, smul_eq_mul,
      dotProduct_eq_zero_of_mulVec_ne hA (hμ.injective.ne hkj.symm) hw (heig k), mul_zero]
  have hsum := b.sum_repr x
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hrepr k hkj, zero_smul])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hsum
  refine ⟨b.repr x j * (Real.sqrt (v j ⬝ᵥ v j))⁻¹, ?_⟩
  ext i; have hi := congrFun (congrArg WithLp.ofLp hsum.symm) i
  change w i = (b.repr x j • (b j).ofLp) i at hi
  rw [hi, hb j, smul_smul, Pi.smul_apply, smul_eq_mul]

private lemma sum_neighborFinset_pathGraph {m : ℕ} (hm : 2 ≤ m) (f : ℕ → ℝ) (i : Fin m) :
    ∑ j ∈ (pathGraph m).neighborFinset i, f j.1 =
      (if i.1 = 0 then 0 else f (i.1 - 1)) + (if i.1 + 1 = m then 0 else f (i.1 + 1)) := by
  by_cases hi0 : i.1 = 0
  · have hset : (pathGraph m).neighborFinset i = {⟨1, by omega⟩} := by
      ext q
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_singleton]; simp [hi0, show ¬ (0 + 1 = m) by omega]
  · by_cases hil : i.1 + 1 = m
    · have hset : (pathGraph m).neighborFinset i = {⟨m - 2, by omega⟩} := by
        ext q
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_singleton]; simp [hi0, hil, show m - 2 = i.1 - 1 by omega]
    · have hne : (⟨i.1 - 1, by omega⟩ : Fin m) ≠ ⟨i.1 + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hset : (pathGraph m).neighborFinset i =
          {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩} := by
        ext q; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hset, Finset.sum_pair hne]; simp [hi0, hil]

private lemma two_sub_two_cos_lt {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ Real.pi) (hxy : x < y) :
    2 - 2 * Real.cos x < 2 - 2 * Real.cos y := by
  linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hx hy hxy]

end SimpleSymmetricSpectrum

/-! ### 2. Path-Graph Laplacian Eigenvalues and Eigenvectors -/

section PathLaplacianSpectrum

/-- `SimpleGraph.pathLaplacianEigenvalue n` is strictly increasing on `Fin n`. -/
theorem pathLaplacianEigenvalue_strictMono_fin (n : ℕ) :
    StrictMono fun j : Fin n ↦ SimpleGraph.pathLaplacianEigenvalue n j.1 := by
  intro i j hij
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := i.isLt; omega)
  have hjle : Real.pi * (j.1 : ℝ) / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hn]
    have : (j.1 : ℝ) ≤ n := Nat.cast_le.mpr j.isLt.le
    nlinarith [Real.pi_pos]
  have hlt := two_sub_two_cos_lt (by positivity) hjle
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) Real.pi_pos) hn)
  dsimp only
  rw [SimpleGraph.pathLaplacianEigenvalue_eq_two_sub_two_cos,
    SimpleGraph.pathLaplacianEigenvalue_eq_two_sub_two_cos]
  exact hlt

/-- The eigenvalues `SimpleGraph.pathLaplacianEigenvalue n j.1` on `Fin n` are pairwise
distinct. -/
theorem pathLaplacianEigenvalue_injective_fin (n : ℕ) :
    Function.Injective fun j : Fin n ↦ SimpleGraph.pathLaplacianEigenvalue n j.1 :=
  (pathLaplacianEigenvalue_strictMono_fin n).injective

/-- Every eigenvalue `SimpleGraph.pathLaplacianEigenvalue n j.1` (`j : Fin n`) is strictly
less than `4`. -/
theorem pathLaplacianEigenvalue_lt_four_fin (n : ℕ) (j : Fin n) :
    SimpleGraph.pathLaplacianEigenvalue n j.1 < 4 := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := j.isLt; omega)
  have hjlt : Real.pi * (j.1 : ℝ) / (n : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hn]
    have : (j.1 : ℝ) < n := Nat.cast_lt.mpr j.isLt
    nlinarith [Real.pi_pos]
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl hjlt
  rw [Real.cos_pi] at hcos
  rw [SimpleGraph.pathLaplacianEigenvalue_eq_two_sub_two_cos]
  linarith

/-- Explicit unnormalized `j`-th eigenvector `v_j(p) = cos(π j (p + 1/2) / n)` of
`(pathGraph n).lapMatrix ℝ`. -/
noncomputable def pathLapEigenvec (n : ℕ) (j p : Fin n) : ℝ :=
  Real.cos (Real.pi * (j.1 : ℝ) * ((p.1 : ℝ) + 1 / 2) / (n : ℝ))

/-- Definitional unfolding of `pathLapEigenvec`. -/
theorem pathLapEigenvec_def (n : ℕ) (j p : Fin n) :
    pathLapEigenvec n j p =
      Real.cos (Real.pi * (j.1 : ℝ) * ((p.1 : ℝ) + 1 / 2) / (n : ℝ)) := by rfl

/-- Bridge between the unnormalized cosine vector `pathLapEigenvec n j` and the upstream
orthonormal eigenbasis vector `SimpleGraph.pathLaplacianBasis n j`. -/
theorem pathLapEigenvec_eq_smul_pathLaplacianBasis (n : ℕ) (j : Fin n) :
    pathLapEigenvec n j =
      (if j.1 = 0 then Real.sqrt n else Real.sqrt ((n : ℝ) / 2)) •
        ⇑(SimpleGraph.pathLaplacianBasis n j) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := j.isLt; omega)
  ext p
  rw [pathLapEigenvec_def, Pi.smul_apply, smul_eq_mul, SimpleGraph.pathLaplacianBasis_apply]
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero]
    have hsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
    field_simp [hsq]
  · simp only [hj0, ↓reduceIte]
    have hmul : Real.sqrt ((n : ℝ) / 2) * Real.sqrt (2 / (n : ℝ)) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show ((n : ℝ) / 2) * (2 / (n : ℝ)) = 1 by field_simp [hn.ne'], Real.sqrt_one]
    have hcos : Real.pi * (j.1 : ℝ) * (2 * (p.1 : ℝ) + 1) / (2 * (n : ℝ)) =
        Real.pi * (j.1 : ℝ) * ((p.1 : ℝ) + 1 / 2) / (n : ℝ) := by ring
    rw [← mul_assoc, hmul, one_mul, hcos]

/-- Exact eigenvalue equation `L_n *ᵥ pathLapEigenvec n j = λ_j • pathLapEigenvec n j`. -/
theorem lapMatrix_pathGraph_mulVec_pathLapEigenvec (n : ℕ) (j : Fin n) :
    (pathGraph n).lapMatrix ℝ *ᵥ pathLapEigenvec n j =
      SimpleGraph.pathLaplacianEigenvalue n j.1 • pathLapEigenvec n j := by
  rw [pathLapEigenvec_eq_smul_pathLaplacianBasis, Matrix.mulVec_smul,
    SimpleGraph.lapMatrix_mulVec_pathLaplacianBasis, smul_comm]

/-- Squared Euclidean norm `v_j ⬝ᵥ v_j = n` for `j = 0` and `n / 2` for `1 ≤ j.1`. -/
theorem pathLapEigenvec_dotProduct_self (n : ℕ) (j : Fin n) :
    pathLapEigenvec n j ⬝ᵥ pathLapEigenvec n j =
      if j.1 = 0 then (n : ℝ) else (n : ℝ) / 2 := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := j.isLt; omega)
  have hunit : ⇑(SimpleGraph.pathLaplacianBasis n j) ⬝ᵥ
      ⇑(SimpleGraph.pathLaplacianBasis n j) = 1 := by
    have hnorm : ‖SimpleGraph.pathLaplacianBasis n j‖ ^ 2 = 1 := by
      rw [(SimpleGraph.pathLaplacianBasis n).orthonormal.1 j, one_pow]
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq _).symm.trans hnorm
  rw [pathLapEigenvec_eq_smul_pathLaplacianBasis, dotProduct_smul, smul_dotProduct, hunit,
    smul_eq_mul, smul_eq_mul, mul_one]
  split_ifs
  · exact Real.mul_self_sqrt hn.le
  · exact Real.mul_self_sqrt (by positivity)

/-- Every `pathLapEigenvec n j` is nonzero. -/
theorem pathLapEigenvec_ne_zero (n : ℕ) (j : Fin n) : pathLapEigenvec n j ≠ 0 := fun h0 ↦ by
  have hdot := pathLapEigenvec_dotProduct_self n j; rw [h0, zero_dotProduct] at hdot
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := j.isLt; omega)
  split_ifs at hdot <;> linarith

/-- Orthogonality of distinct path-Laplacian eigenvectors `pathLapEigenvec n j` and `v_k`. -/
theorem pathLapEigenvec_dotProduct_eq_zero {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    pathLapEigenvec n j ⬝ᵥ pathLapEigenvec n k = 0 :=
  dotProduct_eq_zero_of_mulVec_ne ((pathGraph n).isHermitian_lapMatrix ℝ)
    ((pathLaplacianEigenvalue_injective_fin n).ne hjk)
    (lapMatrix_pathGraph_mulVec_pathLapEigenvec n j)
    (lapMatrix_pathGraph_mulVec_pathLapEigenvec n k)

/-- Ordered eigenvalues `eigenvaluesInc` of `(pathGraph n).lapMatrix ℝ` equal
`SimpleGraph.pathLaplacianEigenvalue n`. -/
theorem eigenvaluesInc_lapMatrix_pathGraph (n : ℕ) (j : Fin n)
    (hL : ((pathGraph n).lapMatrix ℝ).IsHermitian :=
      (pathGraph n).isHermitian_lapMatrix ℝ) :
    hL.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j) =
      SimpleGraph.pathLaplacianEigenvalue n j.1 :=
  eigenvaluesInc_eq_of_strictMono_eigenvectors hL (pathLaplacianEigenvalue_strictMono_fin n)
    (lapMatrix_pathGraph_mulVec_pathLapEigenvec n) (pathLapEigenvec_ne_zero n) j

/-- Simple-eigenspace uniqueness: every `λ_j`-eigenvector of `L_n` is a scalar multiple of
`pathLapEigenvec n j`. -/
theorem exists_smul_pathLapEigenvec_of_mulVec {n : ℕ} (j : Fin n) {v : Fin n → ℝ}
    (hv : (pathGraph n).lapMatrix ℝ *ᵥ v = SimpleGraph.pathLaplacianEigenvalue n j.1 • v) :
    ∃ c : ℝ, v = c • pathLapEigenvec n j :=
  exists_smul_of_mulVec_strictMono_eigenvectors ((pathGraph n).isHermitian_lapMatrix ℝ)
    (pathLaplacianEigenvalue_strictMono_fin n)
    (lapMatrix_pathGraph_mulVec_pathLapEigenvec n) (pathLapEigenvec_ne_zero n) j hv

end PathLaplacianSpectrum

/-! ### 3. Physical `k`-Centers and Eigenvector Nodal Zero Loci -/

section NodalZeroLoci

/-- `0`-indexed `i`-th physical center `((2 i + 1) (n / k) - 1) / 2` of `pathGraph n`. -/
def pathOptimalCenterIdx (n k : ℕ) (i : Fin k) : ℕ := ((2 * i.1 + 1) * (n / k) - 1) / 2

/-- Definitional unfolding of `pathOptimalCenterIdx`. -/
theorem pathOptimalCenterIdx_def (n k : ℕ) (i : Fin k) :
    pathOptimalCenterIdx n k i = ((2 * i.1 + 1) * (n / k) - 1) / 2 := by rfl

/-- When `k ≤ n`, every `pathOptimalCenterIdx n k i` lies strictly below `n`. -/
theorem pathOptimalCenterIdx_lt {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    pathOptimalCenterIdx n k i < n := by
  rw [pathOptimalCenterIdx_def]; have hkpos : 0 < k := by have := i.isLt; omega
  have hqmul : k * (n / k) ≤ n := Nat.mul_div_le n k
  have hq1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le hkpos).mpr (by omega)
  have h1 : (2 * i.1 + 1) * (n / k) ≤ (2 * k - 1) * (n / k) :=
    Nat.mul_le_mul_right _ (by have := i.isLt; omega)
  have h2 : (2 * k - 1) * (n / k) + n / k = 2 * (k * (n / k)) := by
    cases k with
    | zero => omega
    | succ k' => rw [show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega]; ring
  omega

/-- When `k ≤ n`, `pathOptimalCenterIdx n k` is strictly increasing on `Fin k`. -/
theorem pathOptimalCenterIdx_strictMono {n k : ℕ} (hk : k ≤ n) :
    StrictMono (pathOptimalCenterIdx n k) := by
  intro i j hij; rw [pathOptimalCenterIdx_def, pathOptimalCenterIdx_def]
  have hq : 1 ≤ n / k := (Nat.le_div_iff_mul_le (by have := i.isLt; omega)).mpr (by omega)
  have h1 : 1 ≤ (2 * i.1 + 1) * (n / k) := Nat.mul_pos (by omega) hq
  have hdiff : (2 * i.1 + 1) * (n / k) + 2 ≤ (2 * j.1 + 1) * (n / k) := calc
    (2 * i.1 + 1) * (n / k) + 2 ≤ (2 * i.1 + 1) * (n / k) + 2 * (n / k) := by omega
    _ = (2 * i.1 + 1 + 2) * (n / k) := by ring
    _ ≤ (2 * j.1 + 1) * (n / k) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The `k`-element physical-center vertex set `S^* ⊆ Fin n` of `pathGraph n`
(`∅` if `n < k`). -/
def pathOptimalCenters (n k : ℕ) : Finset (Fin n) :=
  if hk : k ≤ n then
    Finset.univ.image fun i : Fin k ↦
      ⟨pathOptimalCenterIdx n k i, pathOptimalCenterIdx_lt hk i⟩
  else ∅

/-- Definitional unfolding of `pathOptimalCenters`. -/
theorem pathOptimalCenters_def (n k : ℕ) :
    pathOptimalCenters n k = if hk : k ≤ n then
      Finset.univ.image fun i : Fin k ↦
        ⟨pathOptimalCenterIdx n k i, pathOptimalCenterIdx_lt hk i⟩
    else ∅ := by rfl

/-- Membership characterization for `pathOptimalCenters n k` when `k ≤ n`. -/
theorem mem_pathOptimalCenters_iff {n k : ℕ} (hk : k ≤ n) {p : Fin n} :
    p ∈ pathOptimalCenters n k ↔ ∃ i : Fin k, p.1 = pathOptimalCenterIdx n k i := by
  rw [pathOptimalCenters_def]; simp only [hk, ↓reduceDIte, Finset.mem_image, Finset.mem_univ,
    true_and, Fin.ext_iff, eq_comm]

/-- For `k ≤ n`, `pathOptimalCenters n k` has exact cardinality `k`. -/
theorem card_pathOptimalCenters {n k : ℕ} (hk : k ≤ n) :
    (pathOptimalCenters n k).card = k := by
  rw [pathOptimalCenters_def]; simp only [hk, ↓reduceDIte]
  rw [Finset.card_image_of_injective _ fun i j hij ↦
    (pathOptimalCenterIdx_strictMono hk).injective (congrArg Fin.val hij), Finset.card_fin]

private lemma le_of_dvd_of_odd {n k : ℕ} (hkn : k ∣ n) (hodd : Odd (n / k)) : k ≤ n := by
  obtain ⟨r, hr⟩ := hodd
  exact (mul_one k).symm.trans_le
    ((Nat.mul_le_mul_left k (by omega)).trans_eq (Nat.mul_div_cancel' hkn))

/-- `1`-indexed characterization `p_i^* = ((2 i - 1) n + k) / (2 k)`
(`k ∣ n`, odd `n / k`). -/
theorem mem_pathOptimalCenters_iff_mul_eq {n k : ℕ} (hkn : k ∣ n) (hk : 1 ≤ k)
    (hodd : Odd (n / k)) (p : Fin n) :
    p ∈ pathOptimalCenters n k ↔
      ∃ i : Fin k, 2 * k * (p.1 + 1) = (2 * (i.1 + 1) - 1) * n + k := by
  rw [mem_pathOptimalCenters_iff (le_of_dvd_of_odd hkn hodd)]
  have hmul : (n / k) * k = n := Nat.div_mul_cancel hkn
  obtain ⟨r, hr⟩ := hodd
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩⟩
  · rw [hi, pathOptimalCenterIdx_def,
      show ((2 * i.1 + 1) * (n / k) - 1) / 2 = 2 * i.1 * r + i.1 + r by
        rw [show (2 * i.1 + 1) * (n / k) = 2 * (2 * i.1 * r + i.1 + r) + 1 by rw [hr]; ring]
        omega,
      show 2 * (i.1 + 1) - 1 = 2 * i.1 + 1 by omega]
    calc 2 * k * (2 * i.1 * r + i.1 + r + 1)
        = (2 * i.1 + 1) * ((2 * r + 1) * k) + k := by ring
      _ = (2 * i.1 + 1) * n + k := by rw [← hr, hmul]
  · rw [pathOptimalCenterIdx_def]
    have hi' : 2 * k * (p.1 + 1) = (2 * i.1 + 1) * n + k := by
      simpa [show 2 * (i.1 + 1) - 1 = 2 * i.1 + 1 by omega] using hi
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k)
      (show k * (2 * (p.1 + 1)) = k * ((2 * i.1 + 1) * (n / k) + 1) by nlinarith)
    omega

/-- Nodal zero set of `pathLapEigenvec n ⟨k, hklt⟩` equals `pathOptimalCenters n k` when
`k ∣ n` and `Odd (n / k)`. -/
theorem pathLapEigenvec_eq_zero_iff {n k : ℕ} (hk : 1 ≤ k) (hklt : k < n) (hkn : k ∣ n)
    (hodd : Odd (n / k)) (p : Fin n) :
    pathLapEigenvec n ⟨k, hklt⟩ p = 0 ↔ p ∈ pathOptimalCenters n k := by
  rw [pathLapEigenvec_def, Real.cos_eq_zero_iff,
    mem_pathOptimalCenters_iff_mul_eq hkn hk hodd]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨(i.1 : ℤ), ?_⟩⟩
  · have hEqR : (k : ℝ) * (2 * (p.1 : ℝ) + 1) = (2 * (m : ℝ) + 1) * (n : ℝ) := by
      dsimp at hm; field_simp [hn0] at hm; linear_combination hm
    have hEqZ : (k : ℤ) * (2 * (p.1 : ℤ) + 1) = (2 * m + 1) * (n : ℤ) := by
      exact_mod_cast hEqR
    have hnZ : (0 : ℤ) < (n : ℤ) := by omega
    have hm0 : 0 ≤ m := by
      have hpos : 0 < (2 * m + 1) * (n : ℤ) := by
        linarith [mul_pos (show (0 : ℤ) < k by omega) (show (0 : ℤ) < 2 * p.1 + 1 by omega)]
      have : 0 < 2 * m + 1 := (mul_pos_iff_of_pos_right hnZ).mp hpos; omega
    have hmk : m < (k : ℤ) := by
      have hpZ : 2 * (p.1 : ℤ) + 1 < 2 * (n : ℤ) := by have := p.isLt; omega
      have : (k : ℤ) * (2 * (p.1 : ℤ) + 1) < (2 * (k : ℤ)) * (n : ℤ) := by
        linarith [mul_lt_mul_of_pos_left hpZ (show (0 : ℤ) < k by omega)]
      have : 2 * m + 1 < 2 * (k : ℤ) := lt_of_mul_lt_mul_right (by linarith) hnZ.le; omega
    refine ⟨⟨m.toNat, by omega⟩, ?_⟩
    zify [show 1 ≤ 2 * (m.toNat + 1) by omega]; rw [Int.toNat_of_nonneg hm0]; linarith
  · have hi' : 2 * k * (p.1 + 1) = (2 * i.1 + 1) * n + k := by
      simpa [show 2 * (i.1 + 1) - 1 = 2 * i.1 + 1 by omega] using hi
    have hR : (2 : ℝ) * k * (p.1 + 1) = (2 * (i.1 : ℝ) + 1) * n + k := by exact_mod_cast hi'
    dsimp; rw [show Real.pi * (k : ℝ) * ((p.1 : ℝ) + 1 / 2) / (n : ℝ) =
        Real.pi * ((k : ℝ) * (2 * (p.1 : ℝ) + 1)) / (2 * (n : ℝ)) by ring,
      show (k : ℝ) * (2 * (p.1 : ℝ) + 1) = (2 * (i.1 : ℝ) + 1) * (n : ℝ) by linarith]
    push_cast; field_simp [hn0]

/-- Nodal zero set of any nonzero `(k + 1)`-st eigenvector of `L_n` equals
`pathOptimalCenters`. -/
theorem eq_zero_iff_mem_pathOptimalCenters_of_mulVec {n k : ℕ} (hk : 1 ≤ k) (hklt : k < n)
    (hkn : k ∣ n) (hodd : Odd (n / k)) {v : Fin n → ℝ} (hv0 : v ≠ 0)
    (heig : (pathGraph n).lapMatrix ℝ *ᵥ v = SimpleGraph.pathLaplacianEigenvalue n k • v)
    (p : Fin n) :
    v p = 0 ↔ p ∈ pathOptimalCenters n k := by
  obtain ⟨c, rfl⟩ := exists_smul_pathLapEigenvec_of_mulVec ⟨k, hklt⟩ heig
  rw [Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right fun h ↦ hv0 (by simp [h])]
  exact pathLapEigenvec_eq_zero_iff hk hklt hkn hodd p

/-- For `k = 1` and `1 ≤ n`, `pathOptimalCenters n 1` is `{⟨(n - 1) / 2, _⟩}`. -/
theorem pathOptimalCenters_one {n : ℕ} (hn : 1 ≤ n) :
    pathOptimalCenters n 1 = {⟨(n - 1) / 2, by omega⟩} := by
  ext p; rw [mem_pathOptimalCenters_iff hn, Finset.mem_singleton, Fin.ext_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_,
    fun hp ↦ ⟨⟨0, zero_lt_one⟩, by simp [pathOptimalCenterIdx_def, hp]⟩⟩
  fin_cases i; simpa [pathOptimalCenterIdx_def] using hi

/-- For odd `n > 1`, `pathLapEigenvec n ⟨1, hn⟩` vanishes solely at `⟨(n - 1) / 2, _⟩`. -/
theorem pathLapEigenvec_one_eq_zero_iff {n : ℕ} (hn : 1 < n) (hodd : Odd n) (p : Fin n) :
    pathLapEigenvec n ⟨1, hn⟩ p = 0 ↔ p = ⟨(n - 1) / 2, by omega⟩ := by
  rw [pathLapEigenvec_eq_zero_iff le_rfl hn (one_dvd n) (by simpa using hodd),
    pathOptimalCenters_one (by omega), Finset.mem_singleton]

/-- Every nonzero Fiedler eigenvector of `pathGraph n` (`Odd n`, `1 < n`) vanishes solely at
`⟨(n - 1) / 2, _⟩`. -/
theorem fiedler_eigenvector_eq_zero_iff {n : ℕ} (hn : 1 < n) (hodd : Odd n) {v : Fin n → ℝ}
    (hv0 : v ≠ 0)
    (heig : (pathGraph n).lapMatrix ℝ *ᵥ v = SimpleGraph.pathLaplacianEigenvalue n 1 • v)
    (p : Fin n) : v p = 0 ↔ p = ⟨(n - 1) / 2, by omega⟩ := by
  rw [eq_zero_iff_mem_pathOptimalCenters_of_mulVec le_rfl hn (one_dvd n)
    (by simpa using hodd) hv0 heig, pathOptimalCenters_one (by omega), Finset.mem_singleton]

/-- For `k = 2`, `2 ≤ n`, `Even n`, and `Odd (n / 2)`, `pathOptimalCenters n 2` consists of
`⟨(n - 2) / 4, _⟩` and `⟨(3 * n - 2) / 4, _⟩`. -/
theorem pathOptimalCenters_two {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (hodd : Odd (n / 2)) :
    pathOptimalCenters n 2 = {⟨(n - 2) / 4, by omega⟩, ⟨(3 * n - 2) / 4, by omega⟩} := by
  obtain ⟨r, hr⟩ := hodd
  have : n = 4 * r + 2 := by have := Nat.div_mul_cancel (even_iff_two_dvd.mp heven); omega
  ext p; rw [mem_pathOptimalCenters_iff hn, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hp ↦ ?_⟩
  · fin_cases i <;> [left; right] <;>
      (ext; dsimp; simp only [pathOptimalCenterIdx_def] at hi; omega)
  · rcases hp with rfl | rfl <;>
      [exact ⟨⟨0, by omega⟩, by dsimp [pathOptimalCenterIdx]; omega⟩;
       exact ⟨⟨1, by omega⟩, by dsimp [pathOptimalCenterIdx]; omega⟩]

/-- For `Even n` with `Odd (n / 2)` and `2 < n`, `pathLapEigenvec n ⟨2, hn⟩` vanishes solely
at `⟨(n - 2) / 4, _⟩` and `⟨(3 * n - 2) / 4, _⟩`. -/
theorem pathLapEigenvec_two_eq_zero_iff {n : ℕ} (hn : 2 < n) (heven : Even n)
    (hodd : Odd (n / 2)) (p : Fin n) :
    pathLapEigenvec n ⟨2, hn⟩ p = 0 ↔
      p = ⟨(n - 2) / 4, by omega⟩ ∨ p = ⟨(3 * n - 2) / 4, by omega⟩ := by
  rw [pathLapEigenvec_eq_zero_iff (by omega) hn (even_iff_two_dvd.mp heven) hodd,
    pathOptimalCenters_two (by omega) heven hodd, Finset.mem_insert, Finset.mem_singleton]

/-- Every nonzero third eigenvector of `pathGraph n` (`Even n`, `Odd (n / 2)`, `2 < n`)
vanishes solely at `⟨(n - 2) / 4, _⟩` and `⟨(3 * n - 2) / 4, _⟩`. -/
theorem third_eigenvector_eq_zero_iff {n : ℕ} (hn : 2 < n) (heven : Even n)
    (hodd : Odd (n / 2)) {v : Fin n → ℝ} (hv0 : v ≠ 0)
    (heig : (pathGraph n).lapMatrix ℝ *ᵥ v = SimpleGraph.pathLaplacianEigenvalue n 2 • v)
    (p : Fin n) :
    v p = 0 ↔ p = ⟨(n - 2) / 4, by omega⟩ ∨ p = ⟨(3 * n - 2) / 4, by omega⟩ := by
  rw [eq_zero_iff_mem_pathOptimalCenters_of_mulVec (by omega) hn
    (even_iff_two_dvd.mp heven) hodd hv0 heig,
    pathOptimalCenters_two (by omega) heven hodd, Finset.mem_insert, Finset.mem_singleton]

end NodalZeroLoci

/-! ### 4. Poisson Tridiagonal, Boundary Pseudo-Toeplitz, and Endpoint Perturbation -/

section PerturbedEndpointSpectrum

private lemma lapMatrix_pathGraph_apply (n : ℕ) (i j : Fin n) :
    (pathGraph n).lapMatrix ℝ i j =
      if i = j then (if n ≤ 1 then 0 else if i.1 = 0 ∨ i.1 + 1 = n then 1 else 2)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hn1 : n = 1 := by have := i.isLt; omega
    subst hn1; fin_cases i; fin_cases j
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.degree]
  · rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp [pathGraph_degree_eq hn2 i, show ¬ (n ≤ 1) by omega]
    · simp only [hij, ↓reduceIte, zero_sub, pathGraph_adj]; split_ifs <;> norm_num

private lemma strictMono_two_sub_cos {m : ℕ} {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hub : ∀ k : Fin m, a * (k.1 : ℝ) + 1 ≤ d) :
    StrictMono fun k : Fin m ↦ 2 - 2 * Real.cos (Real.pi * (a * (k.1 : ℝ) + 1) / d) := by
  intro i j hij
  have hijR : a * (i.1 : ℝ) + 1 < a * (j.1 : ℝ) + 1 := by
    nlinarith [show (i.1 : ℝ) < j.1 from Nat.cast_lt.mpr hij]
  have hjle : Real.pi * (a * (j.1 : ℝ) + 1) / d ≤ Real.pi := by
    rw [div_le_iff₀ hd]; nlinarith [Real.pi_pos, hub j]
  exact two_sub_two_cos_lt (by positivity) hjle
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hijR Real.pi_pos) hd)

private lemma sin_eigenvec_ne_zero {m : ℕ} (hm : 1 ≤ m) {c d : ℝ} (hc : 0 < c)
    (hcd : c < d) :
    (fun i : Fin m ↦ Real.sin (Real.pi * c * ((i.1 : ℝ) + 1) / d)) ≠ 0 := by
  intro h0; have hval := congrFun h0 ⟨0, hm⟩; have hd : 0 < d := hc.trans hcd
  simp only [Pi.zero_apply, Nat.cast_zero, zero_add, mul_one] at hval
  refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne' hval
  rw [div_lt_iff₀ hd]; nlinarith [Real.pi_pos]

private lemma strictAnti_two_sub_cos_div {a : ℝ} (ha : 1 ≤ a) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) :
    2 - 2 * Real.cos (Real.pi / (a * (n : ℝ) + 1)) <
      2 - 2 * Real.cos (Real.pi / (a * (m : ℝ) + 1)) := by
  have ham : 1 ≤ a * (m : ℝ) := by nlinarith [show (1 : ℝ) ≤ m from Nat.one_le_cast.mpr hm]
  have hmR : (0 : ℝ) < a * (m : ℝ) + 1 := by linarith
  have hle : Real.pi / (a * (m : ℝ) + 1) ≤ Real.pi := by
    rw [div_le_iff₀ hmR]; nlinarith [Real.pi_pos]
  exact two_sub_two_cos_lt (by positivity) hle (div_lt_div_of_pos_left Real.pi_pos hmR
    (by have : (m : ℝ) < n := Nat.cast_lt.mpr hmn; nlinarith))

/-- Adding `Matrix.single p p 1` to `G.lapMatrix ℝ` preserves Hermiticity. -/
theorem isHermitian_lapMatrix_add_single {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V) :
    (G.lapMatrix ℝ + Matrix.single p p (1 : ℝ)).IsHermitian := by
  rw [← portProj_singleton p, ← one_smul ℝ (portProj ({p} : Finset V)),
    ← perturbedLaplacian_def]
  exact isHermitian_perturbedLaplacian G 1 {p}

/-- Adding two diagonal unit perturbations `Matrix.single p₁ p₁ 1` and
`Matrix.single p₂ p₂ 1` to `G.lapMatrix ℝ` preserves Hermiticity. -/
theorem isHermitian_lapMatrix_add_two_singles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p₁ p₂ : V) :
    (G.lapMatrix ℝ + Matrix.single p₁ p₁ (1 : ℝ) +
      Matrix.single p₂ p₂ (1 : ℝ)).IsHermitian := by
  have h1 : (Matrix.single p₁ p₁ (1 : ℝ)).IsHermitian := by
    rw [← portProj_singleton p₁]; exact isHermitian_portProj {p₁}
  have h2 : (Matrix.single p₂ p₂ (1 : ℝ)).IsHermitian := by
    rw [← portProj_singleton p₂]; exact isHermitian_portProj {p₂}
  exact ((G.isHermitian_lapMatrix ℝ).add h1).add h2

/-- Smallest eigenvalue of `Matrix.poissonTridiag m` (`[NeZero m]`) equals
`2 - 2 * Real.cos (Real.pi / ((m : ℝ) + 1))`. -/
theorem minEigenvalue_poissonTridiag_eq_two_sub_two_cos (m : ℕ) [NeZero m] :
    (Matrix.isSymm_poissonTridiag m).minEigenvalue =
      2 - 2 * Real.cos (Real.pi / ((m : ℝ) + 1)) := by
  rw [Matrix.minEigenvalue_poissonTridiag m]
  set α : ℝ := Real.pi / (2 * ((m : ℝ) + 1))
  have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [show Real.pi / ((m : ℝ) + 1) = 2 * α by dsimp [α]; field_simp [hm0],
    Real.cos_two_mul', Real.cos_sq']
  ring

/-- `Matrix.IsHermitian.minEigenvalue` of `Matrix.poissonTridiag m` (`1 ≤ m`) equals
`2 - 2 * Real.cos (Real.pi / ((m : ℝ) + 1))`. -/
theorem minEigenvalue_isHermitian_poissonTridiag {m : ℕ} (hm : 1 ≤ m)
    (hT : (Matrix.poissonTridiag m).IsHermitian := Matrix.isSymm_poissonTridiag m) :
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    hT.minEigenvalue = 2 - 2 * Real.cos (Real.pi / ((m : ℝ) + 1)) := by
  intro _
  have : NeZero m := ⟨by omega⟩
  rw [isHermitian_minEigenvalue_eq_isSymm hT (Matrix.isSymm_poissonTridiag m),
    minEigenvalue_poissonTridiag_eq_two_sub_two_cos m]

/-- `m ↦ (Matrix.isSymm_poissonTridiag m).minEigenvalue` is strictly decreasing for
`1 ≤ m < n`. -/
theorem minEigenvalue_poissonTridiag_strictAnti {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (Matrix.isSymm_poissonTridiag n).minEigenvalue <
      (Matrix.isSymm_poissonTridiag m).minEigenvalue := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  rw [minEigenvalue_poissonTridiag_eq_two_sub_two_cos m,
    minEigenvalue_poissonTridiag_eq_two_sub_two_cos n]
  simpa using strictAnti_two_sub_cos_div le_rfl hm hmn

private lemma poissonTridiag_eq_two_smul_one_sub_adjMatrix (m : ℕ) :
    Matrix.poissonTridiag m =
      (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - (pathGraph m).adjMatrix ℝ := by
  ext i j
  rw [Matrix.poissonTridiag_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp only [hij, hne, ↓reduceIte, mul_zero, zero_sub, pathGraph_adj]
    split_ifs <;> norm_num

private lemma poissonTridiag_mulVec_sin_apply (m : ℕ) (θ : ℝ) (i : Fin m) :
    (Matrix.poissonTridiag m *ᵥ fun j : Fin m ↦ Real.sin (θ * ((j.1 : ℝ) + 1))) i =
      (2 - 2 * Real.cos θ) * Real.sin (θ * ((i.1 : ℝ) + 1)) +
        if i.1 + 1 = m then Real.sin (θ * ((m : ℝ) + 1)) else 0 := by
  rw [poissonTridiag_eq_two_smul_one_sub_adjMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    SimpleGraph.adjMatrix_mulVec_apply]
  have htrig : (2 - 2 * Real.cos θ) * Real.sin (θ * ((i.1 : ℝ) + 1)) =
      2 * Real.sin (θ * ((i.1 : ℝ) + 1)) - Real.sin (θ * (i.1 : ℝ)) -
        Real.sin (θ * ((i.1 : ℝ) + 2)) := by
    rw [show θ * (i.1 : ℝ) = θ * ((i.1 : ℝ) + 1) - θ by ring,
      show θ * ((i.1 : ℝ) + 2) = θ * ((i.1 : ℝ) + 1) + θ by ring,
      Real.sin_sub, Real.sin_add]
    ring
  rw [htrig]; rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm1 : m = 1 := by have := i.isLt; omega
    subst hm1; fin_cases i
    have hset : (pathGraph 1).neighborFinset ⟨0, by omega⟩ = ∅ := by ext q; fin_cases q; simp
    rw [hset, Finset.sum_empty]
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, Real.sin_zero, zero_add, ↓reduceIte]
    ring_nf
  · rw [sum_neighborFinset_pathGraph hm2 (fun k ↦ Real.sin (θ * ((k : ℝ) + 1))) i]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte, show ¬ (0 + 1 = m) by omega, Nat.cast_zero, Nat.cast_add,
        Nat.cast_one, mul_zero, Real.sin_zero]; ring_nf
    · have hm1 : ((i.1 - 1 : ℕ) : ℝ) + 1 = (i.1 : ℝ) := by
        exact_mod_cast (by omega : i.1 - 1 + 1 = i.1)
      by_cases hil : i.1 + 1 = m
      · simp only [hi0, hil, ↓reduceIte, hm1]
        have : (i.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hil
        rw [show (i.1 : ℝ) + 2 = (m : ℝ) + 1 by linarith]; ring
      · simp only [hi0, hil, ↓reduceIte, hm1]
        rw [show ((i.1 + 1 : ℕ) : ℝ) + 1 = (i.1 : ℝ) + 2 by push_cast; ring]; ring

/-- Boundary pseudo-Toeplitz matrix `L_m + e_0 e_0^T`. -/
noncomputable def boundaryPseudoToeplitz (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (pathGraph m).lapMatrix ℝ + Matrix.diagonal fun i ↦ if i.1 = 0 then 1 else 0

/-- Definitional unfolding of `boundaryPseudoToeplitz`. -/
theorem boundaryPseudoToeplitz_def (m : ℕ) :
    boundaryPseudoToeplitz m =
      (pathGraph m).lapMatrix ℝ + Matrix.diagonal fun i ↦ if i.1 = 0 then 1 else 0 := by rfl

/-- For `1 ≤ m`, `boundaryPseudoToeplitz m = L_m + Matrix.single 0 0 1`. -/
theorem boundaryPseudoToeplitz_eq_add_single {m : ℕ} (hm : 1 ≤ m) :
    boundaryPseudoToeplitz m =
      (pathGraph m).lapMatrix ℝ + Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ 1 := by
  ext i j; rw [boundaryPseudoToeplitz_def, Matrix.add_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.single_apply]
  simp only [Fin.ext_iff]; split_ifs <;> norm_num <;> omega

private lemma boundaryPseudoToeplitz_apply (m : ℕ) (i j : Fin m) :
    boundaryPseudoToeplitz m i j =
      if i = j then (if i.1 + 1 = m then 1 else 2)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := by
  rw [boundaryPseudoToeplitz_def, Matrix.add_apply, lapMatrix_pathGraph_apply,
    Matrix.diagonal_apply]
  simp only [Fin.ext_iff]; have := i.isLt; have := j.isLt; split_ifs <;> norm_num <;> omega

/-- Difference identity expressing `boundaryPseudoToeplitz m` as `Matrix.poissonTridiag m`
minus the bottom-right corner entry `e_{m-1} e_{m-1}^T`. -/
theorem boundaryPseudoToeplitz_eq_poissonTridiag_sub (m : ℕ) :
    boundaryPseudoToeplitz m =
      Matrix.poissonTridiag m - Matrix.diagonal fun i ↦ if i.1 + 1 = m then 1 else 0 := by
  ext i j; rw [Matrix.sub_apply, Matrix.diagonal_apply, boundaryPseudoToeplitz_apply,
    Matrix.poissonTridiag_apply]
  by_cases hij : i = j
  · subst hij; simp; split_ifs <;> norm_num
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp only [hij, hne, ↓reduceIte, sub_zero]

/-- `boundaryPseudoToeplitz m` is symmetric (`IsHermitian`). -/
theorem isHermitian_boundaryPseudoToeplitz (m : ℕ) :
    (boundaryPseudoToeplitz m).IsHermitian := by
  rw [boundaryPseudoToeplitz_def, Matrix.IsHermitian, conjTranspose_add]; congr 1
  · exact (pathGraph m).isHermitian_lapMatrix ℝ
  · ext i j; simp only [Matrix.diagonal_apply, conjTranspose_apply, star_trivial]
    split_ifs <;> simp_all

/-- Ordered `k`-th eigenvalue `2 - 2 cos(π (2 k + 1) / (2 m + 1))` of
`boundaryPseudoToeplitz`. -/
noncomputable def boundaryPseudoEigenvalue (m : ℕ) (k : Fin m) : ℝ :=
  2 - 2 * Real.cos (Real.pi * (2 * (k.1 : ℝ) + 1) / (2 * (m : ℝ) + 1))

/-- Definitional unfolding of `boundaryPseudoEigenvalue`. -/
theorem boundaryPseudoEigenvalue_def (m : ℕ) (k : Fin m) :
    boundaryPseudoEigenvalue m k =
      2 - 2 * Real.cos (Real.pi * (2 * (k.1 : ℝ) + 1) / (2 * (m : ℝ) + 1)) := by rfl

/-- `k`-th eigenvector `sin(π (2 k + 1) (i + 1) / (2 m + 1))` of
`boundaryPseudoToeplitz m`. -/
noncomputable def boundaryPseudoEigenvec (m : ℕ) (k i : Fin m) : ℝ :=
  Real.sin (Real.pi * (2 * (k.1 : ℝ) + 1) * ((i.1 : ℝ) + 1) / (2 * (m : ℝ) + 1))

/-- Definitional unfolding of `boundaryPseudoEigenvec`. -/
theorem boundaryPseudoEigenvec_def (m : ℕ) (k i : Fin m) :
    boundaryPseudoEigenvec m k i =
      Real.sin (Real.pi * (2 * (k.1 : ℝ) + 1) * ((i.1 : ℝ) + 1) / (2 * (m : ℝ) + 1)) := by
  rfl

/-- Eigenvalue equation `boundaryPseudoToeplitz m *ᵥ v_k = μ_k • v_k`. -/
theorem boundaryPseudoToeplitz_mulVec_eigenvec (m : ℕ) (k : Fin m) :
    boundaryPseudoToeplitz m *ᵥ boundaryPseudoEigenvec m k =
      boundaryPseudoEigenvalue m k • boundaryPseudoEigenvec m k := by
  ext i; set θ : ℝ := Real.pi * (2 * (k.1 : ℝ) + 1) / (2 * (m : ℝ) + 1)
  have hfun : boundaryPseudoEigenvec m k =
      fun j : Fin m ↦ Real.sin (θ * ((j.1 : ℝ) + 1)) := by
    ext j; rw [boundaryPseudoEigenvec_def]; congr 1; dsimp [θ]; ring
  rw [boundaryPseudoToeplitz_eq_poissonTridiag_sub, Matrix.sub_mulVec, Pi.sub_apply, hfun,
    poissonTridiag_mulVec_sin_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
    boundaryPseudoEigenvalue_def]
  by_cases hilast : i.1 + 1 = m
  · simp only [hilast, ↓reduceIte, one_mul]
    have hiR : (i.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hilast
    have hm0 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    rw [hiR, show θ * ((m : ℝ) + 1) = (Real.pi - θ * (m : ℝ)) + (k.1 : ℝ) * (2 * Real.pi) by
        dsimp [θ]; field_simp [hm0]; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]; ring
  · simp only [hilast, ↓reduceIte, zero_mul, add_zero, sub_zero]; rfl

/-- `boundaryPseudoEigenvalue m` is strictly increasing on `Fin m`. -/
theorem boundaryPseudoEigenvalue_strictMono (m : ℕ) :
    StrictMono (boundaryPseudoEigenvalue m) := by
  rw [show boundaryPseudoEigenvalue m = fun k : Fin m ↦
      2 - 2 * Real.cos (Real.pi * (2 * (k.1 : ℝ) + 1) / (2 * (m : ℝ) + 1)) from
    funext (boundaryPseudoEigenvalue_def m)]
  exact strictMono_two_sub_cos (a := 2) (d := 2 * (m : ℝ) + 1) two_pos (by positivity)
    fun k ↦ by have : (k.1 : ℝ) ≤ m := Nat.cast_le.mpr k.isLt.le; linarith

/-- Every `boundaryPseudoEigenvec m k` is nonzero. -/
theorem boundaryPseudoEigenvec_ne_zero (m : ℕ) (k : Fin m) :
    boundaryPseudoEigenvec m k ≠ 0 := by
  rw [show boundaryPseudoEigenvec m k = fun i : Fin m ↦
      Real.sin (Real.pi * (2 * (k.1 : ℝ) + 1) * ((i.1 : ℝ) + 1) / (2 * (m : ℝ) + 1)) from
    funext (boundaryPseudoEigenvec_def m k)]
  exact sin_eigenvec_ne_zero (by have := k.isLt; omega) (c := 2 * (k.1 : ℝ) + 1)
    (d := 2 * (m : ℝ) + 1) (by positivity)
    (by have : (k.1 : ℝ) < m := Nat.cast_lt.mpr k.isLt; linarith)

/-- Distinct eigenvectors of `boundaryPseudoToeplitz m` are orthogonal. -/
theorem boundaryPseudoEigenvec_dotProduct_eq_zero {m : ℕ} {j k : Fin m} (hjk : j ≠ k) :
    boundaryPseudoEigenvec m j ⬝ᵥ boundaryPseudoEigenvec m k = 0 :=
  dotProduct_eq_zero_of_mulVec_ne (isHermitian_boundaryPseudoToeplitz m)
    ((boundaryPseudoEigenvalue_strictMono m).injective.ne hjk)
    (boundaryPseudoToeplitz_mulVec_eigenvec m j) (boundaryPseudoToeplitz_mulVec_eigenvec m k)

/-- Normalized orthonormal eigenbasis of `EuclideanSpace ℝ (Fin m)` for
`boundaryPseudoToeplitz`. -/
noncomputable def boundaryPseudoOrthonormalBasis (m : ℕ) :
    OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
  mkEigenOrthonormalBasis (isHermitian_boundaryPseudoToeplitz m)
    (boundaryPseudoEigenvalue_strictMono m) (boundaryPseudoToeplitz_mulVec_eigenvec m)
    (boundaryPseudoEigenvec_ne_zero m)

/-- Smallest eigenvalue of `boundaryPseudoToeplitz m` (`1 ≤ m`) is
`2 - 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))`. -/
theorem minEigenvalue_boundaryPseudoToeplitz {m : ℕ} (hm : 1 ≤ m)
    (hB : (boundaryPseudoToeplitz m).IsHermitian :=
      isHermitian_boundaryPseudoToeplitz m) :
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    hB.minEigenvalue = 2 - 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)) := by
  intro _
  rw [minEigenvalue_eq_of_strictMono_eigenvectors hm hB
    (boundaryPseudoEigenvalue_strictMono m) (boundaryPseudoToeplitz_mulVec_eigenvec m)
    (boundaryPseudoEigenvec_ne_zero m), boundaryPseudoEigenvalue_def]
  simp

/-- Reversing `Fin m` via `Fin.revPerm` conjugates `boundaryPseudoToeplitz m` to
`L_m + E_{m-1}`. -/
theorem submatrix_revPerm_boundaryPseudoToeplitz {m : ℕ} (hm : 1 ≤ m) :
    (boundaryPseudoToeplitz m).submatrix Fin.revPerm Fin.revPerm =
      (pathGraph m).lapMatrix ℝ + Matrix.single ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ 1 := by
  ext i j; rw [Matrix.submatrix_apply, boundaryPseudoToeplitz_apply, Matrix.add_apply,
    lapMatrix_pathGraph_apply, Matrix.single_apply]
  simp only [Fin.revPerm_apply, Fin.ext_iff]; simp only [Fin.val_rev]
  have := i.isLt; have := j.isLt; split_ifs <;> norm_num <;> omega

/-- Right-endpoint perturbation `L_m + e_{m-1} e_{m-1}^T` (`1 ≤ m`) has
`minEigenvalue = 2 - 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))`. -/
theorem minEigenvalue_lapMatrix_add_last {m : ℕ} (hm : 1 ≤ m)
    (hH : Matrix.IsHermitian ((pathGraph m).lapMatrix ℝ +
      Matrix.single (⟨m - 1, by omega⟩ : Fin m) (⟨m - 1, by omega⟩ : Fin m) 1) :=
      isHermitian_lapMatrix_add_single (pathGraph m) ⟨m - 1, by omega⟩) :
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    hH.minEigenvalue = 2 - 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)) := by
  intro _
  have hcongr := Matrix.IsHermitian.minEigenvalue_congr
    (submatrix_revPerm_boundaryPseudoToeplitz hm).symm hH
    ((isHermitian_boundaryPseudoToeplitz m).submatrix Fin.revPerm)
  rw [hcongr,
    minEigenvalue_submatrix_equiv (isHermitian_boundaryPseudoToeplitz m) Fin.revPerm,
    minEigenvalue_boundaryPseudoToeplitz hm]

/-- Leading `m × m` principal submatrix of `L(P_n)` (`1 ≤ m < n`) equals `L_m + E_{m-1}`. -/
theorem submatrix_left_lapMatrix_pathGraph {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ((pathGraph n).lapMatrix ℝ).submatrix (Fin.castLE hmn.le) (Fin.castLE hmn.le) =
      (pathGraph m).lapMatrix ℝ + Matrix.single ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ 1 := by
  ext i j; rw [← submatrix_revPerm_boundaryPseudoToeplitz hm, Matrix.submatrix_apply,
    Matrix.submatrix_apply, lapMatrix_pathGraph_apply, boundaryPseudoToeplitz_apply]
  simp only [(Fin.castLE_injective hmn.le).eq_iff, Fin.val_castLE, Fin.revPerm_apply,
    Fin.ext_iff]
  simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; split_ifs <;> norm_num <;> omega

/-- Trailing `m × m` principal submatrix of `L(P_n)` (`m < n`) equals
`boundaryPseudoToeplitz m`. -/
theorem submatrix_right_lapMatrix_pathGraph {m n : ℕ} (hmn : m < n) :
    ((pathGraph n).lapMatrix ℝ).submatrix (fun i : Fin m ↦ ⟨n - m + i.1, by omega⟩)
        (fun i : Fin m ↦ ⟨n - m + i.1, by omega⟩) = boundaryPseudoToeplitz m := by
  ext i j
  rw [Matrix.submatrix_apply, lapMatrix_pathGraph_apply, boundaryPseudoToeplitz_apply]
  simp only [Fin.ext_iff]; have := i.isLt; have := j.isLt; split_ifs <;> norm_num <;> omega

/-- Interior `m × m` submatrix of `L(P_n)` (`0 < a`, `a + m < n`) equals
`Matrix.poissonTridiag m`. -/
theorem submatrix_interior_lapMatrix_pathGraph {a m n : ℕ} (ha : 0 < a) (ham : a + m < n) :
    ((pathGraph n).lapMatrix ℝ).submatrix (fun i : Fin m ↦ ⟨a + i.1, by omega⟩)
        (fun i : Fin m ↦ ⟨a + i.1, by omega⟩) = Matrix.poissonTridiag m := by
  ext i j; rw [Matrix.submatrix_apply, lapMatrix_pathGraph_apply, Matrix.poissonTridiag_apply]
  simp only [Fin.ext_iff]; have := i.isLt; have := j.isLt; split_ifs <;> norm_num <;> omega

/-- Perturbing `L(P_{2n})` (`1 ≤ n`) at both endpoints yields
`Matrix.poissonTridiag (2 * n)`. -/
theorem lapMatrix_pathGraph_two_mul_add_endpoints {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph (2 * n)).lapMatrix ℝ + Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 +
        Matrix.single ⟨2 * n - 1, by omega⟩ ⟨2 * n - 1, by omega⟩ 1 =
      Matrix.poissonTridiag (2 * n) := by
  ext i j; rw [Matrix.add_apply, Matrix.add_apply, lapMatrix_pathGraph_apply,
    Matrix.single_apply, Matrix.single_apply, Matrix.poissonTridiag_apply]
  simp only [Fin.ext_iff]; have := i.isLt; have := j.isLt; split_ifs <;> norm_num <;> omega

/-- Minimum eigenvalue of `L_n + e_0 e_0^T` (`1 ≤ n`) is
`2 - 2 * Real.cos (Real.pi / (2 * (n : ℝ) + 1))`. -/
theorem minEigenvalue_lapMatrix_add_first {n : ℕ} (hn : 1 ≤ n)
    (hH : Matrix.IsHermitian ((pathGraph n).lapMatrix ℝ +
      Matrix.single (⟨0, hn⟩ : Fin n) (⟨0, hn⟩ : Fin n) 1) :=
      isHermitian_lapMatrix_add_single (pathGraph n) ⟨0, hn⟩) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    hH.minEigenvalue = 2 - 2 * Real.cos (Real.pi / (2 * (n : ℝ) + 1)) := by
  intro _
  have hcongr := Matrix.IsHermitian.minEigenvalue_congr
    (boundaryPseudoToeplitz_eq_add_single hn).symm hH (isHermitian_boundaryPseudoToeplitz n)
  rw [hcongr, minEigenvalue_boundaryPseudoToeplitz hn]

/-- Minimum eigenvalue of `L_{2n} + e_0 e_0^T + e_{2n-1} e_{2n-1}^T` (`1 ≤ n`) equals
`2 - 2 * Real.cos (Real.pi / (2 * (n : ℝ) + 1))`. -/
theorem minEigenvalue_lapMatrix_two_mul_add_endpoints {n : ℕ} (hn : 1 ≤ n)
    (hH : Matrix.IsHermitian ((pathGraph (2 * n)).lapMatrix ℝ +
      Matrix.single (⟨0, by omega⟩ : Fin (2 * n)) (⟨0, by omega⟩ : Fin (2 * n)) 1 +
      Matrix.single (⟨2 * n - 1, by omega⟩ : Fin (2 * n))
        (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) 1) :=
      isHermitian_lapMatrix_add_two_singles (pathGraph (2 * n))
        ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩) :
    let _ : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
    hH.minEigenvalue = 2 - 2 * Real.cos (Real.pi / (2 * (n : ℝ) + 1)) := by
  intro _
  have hcongr := Matrix.IsHermitian.minEigenvalue_congr
    (lapMatrix_pathGraph_two_mul_add_endpoints hn) hH (Matrix.isSymm_poissonTridiag (2 * n))
  rw [hcongr, minEigenvalue_isHermitian_poissonTridiag (by omega), Nat.cast_mul, Nat.cast_two]

/-- Equality of the minimum eigenvalues of `L_n + e_0 e_0^T` and
`L_{2n} + e_0 e_0^T + e_{2n-1} e_{2n-1}^T` (`1 ≤ n`), both equal to
`2 - 2 * Real.cos (Real.pi / (2 * (n : ℝ) + 1))`. -/
theorem lemma_perturbedLvsN_eq {n : ℕ} (hn : 1 ≤ n)
    (h1 : Matrix.IsHermitian ((pathGraph n).lapMatrix ℝ +
      Matrix.single (⟨0, hn⟩ : Fin n) (⟨0, hn⟩ : Fin n) 1) :=
      isHermitian_lapMatrix_add_single (pathGraph n) ⟨0, hn⟩)
    (h2 : Matrix.IsHermitian ((pathGraph (2 * n)).lapMatrix ℝ +
      Matrix.single (⟨0, by omega⟩ : Fin (2 * n)) (⟨0, by omega⟩ : Fin (2 * n)) 1 +
      Matrix.single (⟨2 * n - 1, by omega⟩ : Fin (2 * n))
        (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) 1) :=
      isHermitian_lapMatrix_add_two_singles (pathGraph (2 * n))
        ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let _ : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
    h1.minEigenvalue = h2.minEigenvalue ∧
      h2.minEigenvalue = 2 - 2 * Real.cos (Real.pi / (2 * (n : ℝ) + 1)) := by
  intro _ _
  rw [minEigenvalue_lapMatrix_add_first hn h1,
    minEigenvalue_lapMatrix_two_mul_add_endpoints hn h2]
  exact ⟨rfl, rfl⟩

/-- `m ↦ (boundaryPseudoToeplitz m).minEigenvalue` is strictly decreasing for `1 ≤ m < n`. -/
theorem minEigenvalue_boundaryPseudoToeplitz_strictAnti {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hBm : (boundaryPseudoToeplitz m).IsHermitian := isHermitian_boundaryPseudoToeplitz m)
    (hBn : (boundaryPseudoToeplitz n).IsHermitian := isHermitian_boundaryPseudoToeplitz n) :
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    hBn.minEigenvalue < hBm.minEigenvalue := by
  intro _ _
  rw [minEigenvalue_boundaryPseudoToeplitz hm hBm,
    minEigenvalue_boundaryPseudoToeplitz (by omega) hBn]
  exact strictAnti_two_sub_cos_div one_le_two hm hmn

/-- `minEigenvalue (L_n + e_0 e_0^T)` is strictly decreasing with respect to `n ≥ 1`. -/
theorem lemma_perturbedLvsN_strictAnti {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hmH : Matrix.IsHermitian ((pathGraph m).lapMatrix ℝ +
      Matrix.single (⟨0, hm⟩ : Fin m) (⟨0, hm⟩ : Fin m) 1) :=
      isHermitian_lapMatrix_add_single (pathGraph m) ⟨0, hm⟩)
    (hnH : Matrix.IsHermitian ((pathGraph n).lapMatrix ℝ +
      Matrix.single (⟨0, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) 1) :=
      isHermitian_lapMatrix_add_single (pathGraph n) ⟨0, by omega⟩) :
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    hnH.minEigenvalue < hmH.minEigenvalue := by
  intro _ _
  rw [minEigenvalue_lapMatrix_add_first hm hmH,
    minEigenvalue_lapMatrix_add_first (by omega) hnH]
  exact strictAnti_two_sub_cos_div one_le_two hm hmn

/-- `minEigenvalue (L_{2n} + e_0 e_0^T + e_{2n-1} e_{2n-1}^T)` is strictly decreasing in
`n ≥ 1`. -/
theorem lemma_perturbedLvsN_two_mul_strictAnti {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hmH : Matrix.IsHermitian ((pathGraph (2 * m)).lapMatrix ℝ +
      Matrix.single (⟨0, by omega⟩ : Fin (2 * m)) (⟨0, by omega⟩ : Fin (2 * m)) 1 +
      Matrix.single (⟨2 * m - 1, by omega⟩ : Fin (2 * m))
        (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) 1) :=
      isHermitian_lapMatrix_add_two_singles (pathGraph (2 * m))
        ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩)
    (hnH : Matrix.IsHermitian ((pathGraph (2 * n)).lapMatrix ℝ +
      Matrix.single (⟨0, by omega⟩ : Fin (2 * n)) (⟨0, by omega⟩ : Fin (2 * n)) 1 +
      Matrix.single (⟨2 * n - 1, by omega⟩ : Fin (2 * n))
        (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) 1) :=
      isHermitian_lapMatrix_add_two_singles (pathGraph (2 * n))
        ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩) :
    let _ : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
    let _ : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
    hnH.minEigenvalue < hmH.minEigenvalue := by
  intro _ _
  rw [← (lemma_perturbedLvsN_eq (by omega) _ hnH).1,
    ← (lemma_perturbedLvsN_eq hm _ hmH).1]
  exact lemma_perturbedLvsN_strictAnti hm hmn

end PerturbedEndpointSpectrum

end Papers.arxiv_2406_05512
