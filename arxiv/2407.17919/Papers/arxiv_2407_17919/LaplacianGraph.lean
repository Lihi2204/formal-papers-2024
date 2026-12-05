module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Bonetto, "Bounds and Phase
   Transitions for Phonons in Complex Network Structures", arXiv:2407.17919 (v1),
   https://arxiv.org/abs/2407.17919. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Graph Theory, Gram–Schmidt Orthogonalization, and the Laplacian Pseudoinverse

This module formalizes the algebraic graph theory background from Appendix A and the
Gram–Schmidt eigenvector orthogonalization from Appendix B of Riccardo Bonetto,
*Bounds and Phase Transitions for Phonons in Complex Network Structures* (`arXiv:2407.17919v1`).

## Main declarations

- `Papers.arxiv_2407_17919.adjMatrix`, `vertexDegree`, `degMatrix`, `laplacianMatrix`:
  adjacency, degree, and positive semidefinite graph Laplacian `L = Δ - A` on `SimpleGraph (Fin n)`.
- `Papers.arxiv_2407_17919.negDegAddAdj_not_posSemidef_fin2`: counterexample on `K₂` showing
  that `-Δ + A` is not positive semidefinite.
- `Papers.arxiv_2407_17919.laplacianMatrix_isSymm`, `laplacianMatrix_posSemidef`,
  `laplacianMatrix_mulVec_one`, `laplacianMatrix_mulVec_eq_zero_iff_const`,
  `finrank_ker_laplacianMatrix`: symmetry, positive semidefiniteness, and one-dimensional kernel
  spanned by the all-ones vector for connected graphs.
- `Papers.arxiv_2407_17919.gsProjection`, `gsOrtho`, `gsOrthonormal`, `gsMatrix`,
  `gsMatrix_diagonalizes_of_eigenvectors`, `gsOrthonormal_zero_of_one`: Gram–Schmidt
  orthogonalization and normalization of linearly independent eigenvectors of a real symmetric
  matrix.
- `Papers.arxiv_2407_17919.laplacianEigenvalues`, `laplacianDiagOrth`: canonical orthogonal
  diagonalization `Sᵀ * L * S = diag(0, λ₁, ..., λ_{n-1})` for a connected graph with first column
  `(1 / √n) • 1` and strictly positive remaining eigenvalues.
- `Papers.arxiv_2407_17919.IsMoorePenroseInverse`, `isMoorePenroseInverse_iff_matrix`,
  `isMoorePenroseInverse_unique`, `laplacianPseudoDiag`, `laplacianPseudoInverse`,
  `isMoorePenroseInverse_laplacianPseudoInverse`, `laplacianPseudoInverse_eq_pinv`,
  `trace_laplacianPseudoInverse`, `laplacianMatrix_mul_pseudoInverse_apply`,
  `sum_laplacianPseudoInverse_row`: Moore–Penrose pseudoinverse `L⁺ = S * Λ⁺ * Sᵀ`, agreement
  with canonical `Matrix.pinv`, and projector and row-sum identities.

## Source correspondence

- Appendix A, Definitions 1–3: `adjMatrix`, `vertexDegree`, `degMatrix`,
  `degMatrix_eq_simpleGraph`, `laplacianMatrix`.
- Appendix A, Proposition 4: `laplacianMatrix_isSymm`,
  `laplacianMatrix_posSemidef`, `laplacianMatrix_mulVec_one`,
  `laplacianMatrix_mulVec_eq_zero_iff_const`, `finrank_ker_laplacianMatrix`.
- Appendix B, Definition 1 & Corollary 2: `gsProjection`,
  `gsOrtho`, `gsOrthonormal`, `gsMatrix`, `gsMatrix_diagonalizes_of_eigenvectors`,
  `gsOrthonormal_zero_of_one`.
- Appendix A, Lemma 5 & Appendix B: `laplacianEigenvalues`,
  `laplacianDiagOrth`.
- Appendix A, Definition 6 & Corollary 7:
  `IsMoorePenroseInverse`, `isMoorePenroseInverse_iff_matrix`, `isMoorePenroseInverse_unique`,
  `laplacianPseudoInverse`, `isMoorePenroseInverse_laplacianPseudoInverse`,
  `laplacianPseudoInverse_eq_pinv`.

## Formalization Notes

- Appendix A, Definition 3 defines `L := -Δ + A` (negative semidefinite),
  whereas Proposition 4 and Section 2 use the positive
  semidefinite Laplacian `L = Δ - A`. `negDegAddAdj_not_posSemidef_fin2` exhibits `-Δ + A` failing
  positive semidefiniteness on `K₂`.
-/

@[expose] public section

namespace Papers.arxiv_2407_17919

open scoped Matrix InnerProductSpace

section GraphMatrices

variable {n : ℕ}

/-- The real adjacency matrix of a simple graph on `Fin n`. -/
noncomputable def adjMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  G.adjMatrix ℝ

/-- Unfolding lemma for `adjMatrix`. -/
theorem adjMatrix_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    adjMatrix G = G.adjMatrix ℝ :=
  rfl

/-- Entrywise evaluation of `adjMatrix`. -/
@[simp]
theorem adjMatrix_apply (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    adjMatrix G i j = if G.Adj i j then 1 else 0 :=
  rfl

/-- The real-valued degree of a vertex in a simple graph on `Fin n`. -/
def vertexDegree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) : ℝ :=
  (G.degree i : ℝ)

/-- Unfolding lemma for `vertexDegree`. -/
theorem vertexDegree_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    vertexDegree G i = (G.degree i : ℝ) :=
  rfl

/-- The degree of vertex `i` equals the `i`-th row sum of the adjacency matrix. -/
theorem vertexDegree_eq_sum_adjMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    vertexDegree G i = ∑ j : Fin n, adjMatrix G i j := by
  rw [vertexDegree_def, G.degree_eq_sum_if_adj]
  simp [adjMatrix_apply]

/-- The diagonal degree matrix of a simple graph on `Fin n`. -/
def degMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (vertexDegree G)

/-- Unfolding lemma for `degMatrix`. -/
theorem degMatrix_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    degMatrix G = Matrix.diagonal (vertexDegree G) :=
  rfl

/-- Agreement of `degMatrix` with `SimpleGraph.degMatrix ℝ`. -/
theorem degMatrix_eq_simpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    degMatrix G = G.degMatrix ℝ :=
  rfl

/-- The positive semidefinite combinatorial Laplacian matrix `L = Δ - A` of a simple graph. -/
noncomputable def laplacianMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  G.lapMatrix ℝ

/-- Unfolding lemma for `laplacianMatrix`. -/
theorem laplacianMatrix_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    laplacianMatrix G = G.lapMatrix ℝ :=
  rfl

/-- The combinatorial Laplacian equals the degree matrix minus the adjacency matrix. -/
theorem laplacianMatrix_eq_deg_sub_adj (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    laplacianMatrix G = degMatrix G - adjMatrix G := by
  ext i j
  simp only [laplacianMatrix_def, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    degMatrix_def, adjMatrix_def, Matrix.sub_apply]
  rfl

/-- Counterexample showing `-Δ + A` is not positive semidefinite on the complete graph `K₂`. -/
theorem negDegAddAdj_not_posSemidef_fin2 :
    ¬ (-(degMatrix (⊤ : SimpleGraph (Fin 2))) +
        adjMatrix (⊤ : SimpleGraph (Fin 2))).PosSemidef := by
  classical
  intro hpsd
  have hnonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (![1, -1] : Fin 2 → ℝ)
  have hval :
      star (![1, -1] : Fin 2 → ℝ) ⬝ᵥ
        ((-(degMatrix (⊤ : SimpleGraph (Fin 2))) + adjMatrix (⊤ : SimpleGraph (Fin 2))) *ᵥ
          (![1, -1] : Fin 2 → ℝ)) = -4 := by
    simp [Fin.sum_univ_two, degMatrix_def, vertexDegree_def, adjMatrix_apply, Matrix.mulVec,
      dotProduct]
    norm_num
  linarith

/-- The Laplacian matrix of a simple graph is symmetric. -/
theorem laplacianMatrix_isSymm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (laplacianMatrix G).IsSymm :=
  G.isSymm_lapMatrix ℝ

/-- The Laplacian matrix of a simple graph is positive semidefinite. -/
theorem laplacianMatrix_posSemidef (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (laplacianMatrix G).PosSemidef :=
  G.posSemidef_lapMatrix ℝ

/-- The all-ones vector lies in the kernel of the Laplacian matrix. -/
theorem laplacianMatrix_mulVec_one (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    laplacianMatrix G *ᵥ (1 : Fin n → ℝ) = 0 :=
  G.lapMatrix_mulVec_one_eq_zero ℝ

/-- For a connected graph, the kernel of the Laplacian consists precisely of constant vectors. -/
theorem laplacianMatrix_mulVec_eq_zero_iff_const {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (x : Fin n → ℝ) :
    laplacianMatrix G *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c := by
  rw [laplacianMatrix_def, G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨i₀⟩ := hG.nonempty
    exact ⟨x i₀, funext fun i ↦ h i i₀ (hG i i₀)⟩
  · rintro ⟨c, rfl⟩ i j _
    rfl

/-- The kernel of the Laplacian of a connected graph has dimension `1`. -/
theorem finrank_ker_laplacianMatrix {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (laplacianMatrix G))) = 1 := by
  rw [laplacianMatrix_def, ← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
  have hsub : Subsingleton G.ConnectedComponent := hG.preconnected.subsingleton_connectedComponent
  obtain ⟨v₀⟩ := hG.nonempty
  exact Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk v₀, fun c ↦ hsub.elim _ _⟩

end GraphMatrices

section GramSchmidt

variable {n : ℕ}

/-- Orthogonal projection of `v` along `u` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gsProjection (u v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (⟪v, u⟫_ℝ / ⟪u, u⟫_ℝ) • u

/-- Unfolding lemma for `gsProjection`. -/
theorem gsProjection_def (u v : EuclideanSpace ℝ (Fin n)) :
    gsProjection u v = (⟪v, u⟫_ℝ / ⟪u, u⟫_ℝ) • u :=
  rfl

/-- Unnormalized Gram–Schmidt orthogonalization of an indexed family in `EuclideanSpace ℝ (Fin n)`.
-/
noncomputable def gsOrtho (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    Fin n → EuclideanSpace ℝ (Fin n) :=
  InnerProductSpace.gramSchmidt ℝ v

/-- Unfolding lemma for `gsOrtho`. -/
theorem gsOrtho_def (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    gsOrtho v = InnerProductSpace.gramSchmidt ℝ v :=
  rfl

/-- The initial vector of `gsOrtho` equals the first input vector `v 0`. -/
theorem gsOrtho_zero [NeZero n] (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    gsOrtho v 0 = v 0 := by
  have hempty : Finset.Iio (0 : Fin n) = ∅ := by
    ext j
    simp
  rw [gsOrtho_def, InnerProductSpace.gramSchmidt_def, hempty, Finset.sum_empty, sub_zero]

/-- Recurrence relation expressing `gsOrtho v i` by subtracting projections onto `j < i`. -/
theorem gsOrtho_succ (v : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gsOrtho v i = v i - ∑ j ∈ Finset.Iio i, gsProjection (gsOrtho v j) (v i) := by
  rw [gsOrtho_def, InnerProductSpace.gramSchmidt_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Submodule.starProjection_singleton, gsProjection_def, real_inner_comm]

/-- Orthonormalized Gram–Schmidt family in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gsOrthonormal (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    Fin n → EuclideanSpace ℝ (Fin n) :=
  InnerProductSpace.gramSchmidtNormed ℝ v

/-- Unfolding lemma for `gsOrthonormal`. -/
theorem gsOrthonormal_def (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    gsOrthonormal v = InnerProductSpace.gramSchmidtNormed ℝ v :=
  rfl

/-- Normalization identity `ũ_i = (√⟨u_i, u_i⟩)⁻¹ • u_i` relating `gsOrthonormal` to `gsOrtho`. -/
theorem gsOrthonormal_eq_inv_sqrt_inner_smul (v : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gsOrthonormal v i = (Real.sqrt ⟪gsOrtho v i, gsOrtho v i⟫_ℝ)⁻¹ • gsOrtho v i := by
  have horth : gsOrthonormal v i = (‖gsOrtho v i‖)⁻¹ • gsOrtho v i := rfl
  rw [horth, ← Real.sqrt_sq (norm_nonneg (gsOrtho v i)), ← real_inner_self_eq_norm_sq]

/-- Applying `gsOrthonormal` to a linearly independent family yields an orthonormal family. -/
theorem gsOrthonormal_orthonormal {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv : LinearIndependent ℝ v) :
    Orthonormal ℝ (gsOrthonormal v) :=
  InnerProductSpace.gramSchmidtNormed_orthonormal hv

/-- Matrix whose columns are the Gram–Schmidt orthonormalized vectors `gsOrthonormal v`. -/
noncomputable def gsMatrix (v : Fin n → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (gsOrthonormal v j).ofLp i

/-- Unfolding lemma for `gsMatrix`. -/
theorem gsMatrix_def (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    gsMatrix v = Matrix.of fun i j ↦ (gsOrthonormal v j).ofLp i :=
  rfl

/-- Entrywise evaluation of `gsMatrix`. -/
@[simp]
theorem gsMatrix_apply (v : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    gsMatrix v i j = (gsOrthonormal v j).ofLp i :=
  rfl

/-- For linearly independent `v`, `(gsMatrix v)ᵀ * gsMatrix v = 1`. -/
theorem gsMatrix_transpose_mul_self {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv : LinearIndependent ℝ v) :
    (gsMatrix v)ᵀ * gsMatrix v = 1 := by
  have horth := gsOrthonormal_orthonormal hv
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner :
      ∑ k : Fin n, (gsMatrix v)ᵀ i k * gsMatrix v k j =
        ⟪gsOrthonormal v i, gsOrthonormal v j⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  rw [hinner]
  rcases eq_or_ne i j with rfl | hij
  · simp [horth.1 i]
  · simp [hij, horth.2 hij]

/-- For linearly independent `v`, `gsMatrix v * (gsMatrix v)ᵀ = 1`. -/
theorem gsMatrix_mul_transpose_self {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv : LinearIndependent ℝ v) :
    gsMatrix v * (gsMatrix v)ᵀ = 1 :=
  _root_.mul_eq_one_comm.mp (gsMatrix_transpose_mul_self hv)

private theorem gsOrtho_mulVec_eigenvector {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    {v : Fin n → EuclideanSpace ℝ (Fin n)} {μ : Fin n → ℝ}
    (heig : ∀ i, M *ᵥ (v i).ofLp = (μ i) • (v i).ofLp) :
    ∀ i : Fin n, M *ᵥ (gsOrtho v i).ofLp = (μ i) • (gsOrtho v i).ofLp := by
  intro i
  induction i using (wellFounded_lt (α := Fin n)).induction with
  | h i ih =>
    have hcoeff : ∀ j ∈ Finset.Iio i, μ j ≠ μ i → ⟪v i, gsOrtho v j⟫_ℝ = 0 := by
      intro j hj hne
      have hjlt : j < i := Finset.mem_Iio.mp hj
      have hsym :
          ∑ k : Fin n, (gsOrtho v j).ofLp k * (M *ᵥ (v i).ofLp) k =
            ∑ k : Fin n, (M *ᵥ (gsOrtho v j).ofLp) k * (v i).ofLp k := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have hab : M a b = M b a := congr_fun (congr_fun hM b) a
        rw [hab]
        ring
      have h1 :
          ∑ k : Fin n, (gsOrtho v j).ofLp k * (M *ᵥ (v i).ofLp) k =
            μ i * ⟪v i, gsOrtho v j⟫_ℝ := by
        rw [heig i, real_inner_comm, PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
        ring
      have h2 :
          ∑ k : Fin n, (M *ᵥ (gsOrtho v j).ofLp) k * (v i).ofLp k =
            μ j * ⟪v i, gsOrtho v j⟫_ℝ := by
        rw [ih j hjlt, real_inner_comm, PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
        ring
      have hmul : (μ i - μ j) * ⟪v i, gsOrtho v j⟫_ℝ = 0 := by
        rw [sub_mul, ← h1, ← h2, hsym, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne.symm)
    have hgs : (gsOrtho v i).ofLp =
        (v i).ofLp - ∑ j ∈ Finset.Iio i,
          (⟪v i, gsOrtho v j⟫_ℝ / ⟪gsOrtho v j, gsOrtho v j⟫_ℝ) • (gsOrtho v j).ofLp := by
      rw [gsOrtho_succ]
      ext k
      simp [gsProjection_def]
    rw [hgs, Matrix.mulVec_sub, Matrix.mulVec_sum, heig i, smul_sub]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Matrix.mulVec_smul, ih j (Finset.mem_Iio.mp hj)]
    by_cases hμ : μ j = μ i
    · rw [hμ, smul_smul, smul_smul, mul_comm]
    · simp [hcoeff j hj hμ]

private theorem gsOrthonormal_mulVec_eigenvector {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    {v : Fin n → EuclideanSpace ℝ (Fin n)} {μ : Fin n → ℝ}
    (heig : ∀ i, M *ᵥ (v i).ofLp = (μ i) • (v i).ofLp) (i : Fin n) :
    M *ᵥ (gsOrthonormal v i).ofLp = (μ i) • (gsOrthonormal v i).ofLp := by
  have horth_eq : (gsOrthonormal v i).ofLp = (‖gsOrtho v i‖)⁻¹ • (gsOrtho v i).ofLp := rfl
  rw [horth_eq, Matrix.mulVec_smul, gsOrtho_mulVec_eigenvector hM heig i, smul_smul, mul_comm,
    ← smul_smul]

/-- Gram–Schmidt orthonormalization of linearly independent eigenvectors of a real symmetric matrix
yields an orthogonal matrix diagonalizing `M`. -/
theorem gsMatrix_diagonalizes_of_eigenvectors {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    {v : Fin n → EuclideanSpace ℝ (Fin n)} (hv : LinearIndependent ℝ v) {μ : Fin n → ℝ}
    (heig : ∀ i, M *ᵥ (v i).ofLp = (μ i) • (v i).ofLp) :
    (gsMatrix v)ᵀ * M * gsMatrix v = Matrix.diagonal μ := by
  have horth := gsOrthonormal_orthonormal hv
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hrow : ∀ k : Fin n, ((gsMatrix v)ᵀ * M) i k =
      ∑ r : Fin n, (gsOrthonormal v i).ofLp r * M r k := fun _ ↦ rfl
  simp_rw [hrow, Finset.sum_mul, gsMatrix_apply]
  rw [Finset.sum_comm]
  have hcol :
      ∑ r : Fin n, ∑ k : Fin n,
          (gsOrthonormal v i).ofLp r * M r k * (gsOrthonormal v j).ofLp k =
        μ j * ⟪gsOrthonormal v i, gsOrthonormal v j⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmul : ∑ k : Fin n, M r k * (gsOrthonormal v j).ofLp k =
        (μ j) * (gsOrthonormal v j).ofLp r :=
      congr_fun (gsOrthonormal_mulVec_eigenvector hM heig j) r
    calc
      ∑ k : Fin n, (gsOrthonormal v i).ofLp r * M r k * (gsOrthonormal v j).ofLp k =
          (gsOrthonormal v i).ofLp r * ∑ k : Fin n, M r k * (gsOrthonormal v j).ofLp k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (gsOrthonormal v i).ofLp r * (μ j * (gsOrthonormal v j).ofLp r) := by rw [hmul]
      _ = μ j * ⟪(gsOrthonormal v i).ofLp r, (gsOrthonormal v j).ofLp r⟫_ℝ := by
            simp only [RCLike.inner_apply, conj_trivial]
            ring
  rw [hcol]
  rcases eq_or_ne i j with rfl | hij
  · simp [horth.1 i]
  · simp [hij, horth.2 hij]

/-- If the first vector `v 0` is the all-ones vector, then `gsOrthonormal v 0` has entries `(√n)⁻¹`.
-/
theorem gsOrthonormal_zero_of_one [NeZero n] {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv0 : (v 0).ofLp = fun _ ↦ 1) :
    (gsOrthonormal v 0).ofLp = fun _ ↦ (Real.sqrt n)⁻¹ := by
  have hgs0 : gsOrtho v 0 = v 0 := gsOrtho_zero v
  have hnorm_sq : ‖v 0‖ ^ 2 = (n : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [hv0]
  have hnorm : ‖v 0‖ = Real.sqrt n := by
    rw [← Real.sqrt_sq (norm_nonneg (v 0)), hnorm_sq]
  ext k
  have horth0 : (gsOrthonormal v 0).ofLp k = (‖gsOrtho v 0‖)⁻¹ * (gsOrtho v 0).ofLp k := rfl
  rw [horth0, hgs0, hnorm, hv0, mul_one]

end GramSchmidt

section ConnectedDiagonalization

variable {n : ℕ}

/-- The all-ones vector in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def onesEuclidean (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

/-- Every graph on `Fin n` (`n > 0`) has at least one zero Laplacian eigenvalue index. -/
theorem exists_zero_eigenvalue_index (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n] :
    ∃ k₀ : Fin n, Matrix.IsHermitian.eigenvalues (G.isHermitian_lapMatrix ℝ) k₀ = 0 := by
  by_contra hall
  push Not at hall
  let hL : (G.lapMatrix ℝ).IsHermitian := G.isHermitian_lapMatrix ℝ
  let b := hL.eigenvectorBasis
  have h1vec : (onesEuclidean n).ofLp = (1 : Fin n → ℝ) := rfl
  have hrepr_zero : ∀ k : Fin n, b.repr (onesEuclidean n) k = 0 := by
    intro k
    have hinner_zero : ⟪b k, onesEuclidean n⟫_ℝ = 0 := by
      have h1 :
          ⟪hL.eigenvalues k • b k, onesEuclidean n⟫_ℝ =
            hL.eigenvalues k * ⟪b k, onesEuclidean n⟫_ℝ :=
        inner_smul_left (b k) (onesEuclidean n) (hL.eigenvalues k)
      have h2 :
          ∑ j : Fin n, (G.lapMatrix ℝ *ᵥ (b k).ofLp) j * (onesEuclidean n).ofLp j = 0 := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hsym_col :
            ∑ j : Fin n, G.lapMatrix ℝ j r * (b k).ofLp r * (onesEuclidean n).ofLp j =
              (b k).ofLp r * (G.lapMatrix ℝ *ᵥ (onesEuclidean n).ofLp) r := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hjr : G.lapMatrix ℝ j r = G.lapMatrix ℝ r j :=
            congr_fun (congr_fun (G.isSymm_lapMatrix ℝ) r) j
          rw [hjr]
          ring
        rw [hsym_col, h1vec, G.lapMatrix_mulVec_one_eq_zero ℝ, Pi.zero_apply, mul_zero]
      have h3 :
          ∑ j : Fin n, (G.lapMatrix ℝ *ᵥ (b k).ofLp) j * (onesEuclidean n).ofLp j =
            hL.eigenvalues k * ⟪b k, onesEuclidean n⟫_ℝ := by
        have hmul := hL.mulVec_eigenvectorBasis k
        have hconv :
            ∑ j : Fin n, (G.lapMatrix ℝ *ᵥ (b k).ofLp) j * (onesEuclidean n).ofLp j =
              ⟪hL.eigenvalues k • b k, onesEuclidean n⟫_ℝ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : (G.lapMatrix ℝ *ᵥ (b k).ofLp) j = hL.eigenvalues k * (b k).ofLp j :=
            congr_fun hmul j
          simp only [hj, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]
        exact hconv.trans h1
      have hprod : hL.eigenvalues k * ⟪b k, onesEuclidean n⟫_ℝ = 0 := h3.symm.trans h2
      exact (mul_eq_zero.mp hprod).resolve_left (hall k)
    rw [b.repr_apply_apply]
    exact hinner_zero
  have hones_zero : onesEuclidean n = 0 := by
    apply b.repr.injective
    ext k
    simp [hrepr_zero k]
  have h01 : (1 : ℝ) = 0 := congr_fun (congr_arg WithLp.ofLp hones_zero) 0
  norm_num at h01

/-- An index `k₀ : Fin n` at which `G.isHermitian_lapMatrix.eigenvalues` vanishes. -/
noncomputable def zeroEigenIndex (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n] :
    Fin n :=
  (exists_zero_eigenvalue_index G).choose

private theorem eigenvalues_zeroEigenIndex (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] :
    Matrix.IsHermitian.eigenvalues (G.isHermitian_lapMatrix ℝ) (zeroEigenIndex G) = 0 :=
  (exists_zero_eigenvalue_index G).choose_spec

private theorem eigenvalues_pos_of_ne_zeroEigenIndex {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) {k : Fin n} (hk : k ≠ zeroEigenIndex G) :
    0 < Matrix.IsHermitian.eigenvalues (G.isHermitian_lapMatrix ℝ) k := by
  let hL : (G.lapMatrix ℝ).IsHermitian := G.isHermitian_lapMatrix ℝ
  have hnonneg : 0 ≤ hL.eigenvalues k :=
    (hL.posSemidef_iff_eigenvalues_nonneg.mp (G.posSemidef_lapMatrix ℝ)) k
  refine lt_of_le_of_ne hnonneg ?_
  intro heq0
  have hker_k : laplacianMatrix G *ᵥ (hL.eigenvectorBasis k).ofLp = 0 := by
    rw [laplacianMatrix_def, hL.mulVec_eigenvectorBasis k, ← heq0, zero_smul]
  have hker_k0 : laplacianMatrix G *ᵥ (hL.eigenvectorBasis (zeroEigenIndex G)).ofLp = 0 := by
    rw [laplacianMatrix_def, hL.mulVec_eigenvectorBasis (zeroEigenIndex G),
      eigenvalues_zeroEigenIndex G, zero_smul]
  obtain ⟨c, hc⟩ := (laplacianMatrix_mulVec_eq_zero_iff_const hG _).mp hker_k
  obtain ⟨c₀, hc₀⟩ := (laplacianMatrix_mulVec_eq_zero_iff_const hG _).mp hker_k0
  have horth : ⟪hL.eigenvectorBasis k, hL.eigenvectorBasis (zeroEigenIndex G)⟫_ℝ = 0 :=
    hL.eigenvectorBasis.orthonormal.2 hk
  have hnorm : ‖hL.eigenvectorBasis k‖ = 1 := hL.eigenvectorBasis.orthonormal.1 k
  have hinner_val : ⟪hL.eigenvectorBasis k, hL.eigenvectorBasis (zeroEigenIndex G)⟫_ℝ =
      (n : ℝ) * (c * c₀) := by
    rw [PiLp.inner_apply]
    simp [hc, hc₀, mul_comm]
  have hnorm_val : ⟪hL.eigenvectorBasis k, hL.eigenvectorBasis k⟫_ℝ = (n : ℝ) * (c * c) := by
    rw [PiLp.inner_apply]
    simp [hc, sq]
  have hnorm1 : (n : ℝ) * (c * c) = 1 := by
    rw [← hnorm_val, real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hc_ne : c ≠ 0 := by
    intro hc0
    simp [hc0] at hnorm1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hc0_eq : c₀ = 0 := by
    have hprod : (n : ℝ) * c * c₀ = 0 := by linear_combination hinner_val.symm.trans horth
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hn_ne hc_ne)
  have hk0_zero : hL.eigenvectorBasis (zeroEigenIndex G) = 0 := by
    ext j
    simp [hc₀, hc0_eq]
  have hnorm_k0 := hL.eigenvectorBasis.orthonormal.1 (zeroEigenIndex G)
  simp [hk0_zero] at hnorm_k0

/-- Seed eigenbasis of the Laplacian starting with the all-ones vector at index `0`. -/
noncomputable def laplacianSeedVectors (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] : Fin n → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ if i = 0 then onesEuclidean n else
    Matrix.IsHermitian.eigenvectorBasis (G.isHermitian_lapMatrix ℝ)
      (Equiv.swap 0 (zeroEigenIndex G) i)

/-- Canonical ordering of Laplacian eigenvalues of a connected graph on `Fin n`, with `0` first
and strictly positive eigenvalues for `i ≠ 0`. -/
noncomputable def laplacianEigenvalues (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (_hG : G.Connected) : Fin n → ℝ :=
  fun i ↦ if i = 0 then 0 else
    Matrix.IsHermitian.eigenvalues (G.isHermitian_lapMatrix ℝ)
      (Equiv.swap 0 (zeroEigenIndex G) i)

private theorem laplacianSeedVectors_mulVec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (i : Fin n) :
    laplacianMatrix G *ᵥ (laplacianSeedVectors G i).ofLp =
      (laplacianEigenvalues G hG i) • (laplacianSeedVectors G i).ofLp := by
  by_cases hi : i = 0
  · subst hi
    have h1 : (onesEuclidean n).ofLp = (1 : Fin n → ℝ) := rfl
    simp [laplacianSeedVectors, laplacianEigenvalues, h1, laplacianMatrix_mulVec_one]
  · simp [laplacianSeedVectors, laplacianEigenvalues, hi, laplacianMatrix_def,
      Matrix.IsHermitian.mulVec_eigenvectorBasis]

private theorem laplacianSeedVectors_linearIndependent (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) :
    LinearIndependent ℝ (laplacianSeedVectors G) := by
  let hL : (G.lapMatrix ℝ).IsHermitian := G.isHermitian_lapMatrix ℝ
  have h1vec : (onesEuclidean n).ofLp = (1 : Fin n → ℝ) := rfl
  refine linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_
  · intro i
    by_cases hi : i = 0
    · subst hi
      intro h0
      have h01 : (1 : ℝ) = 0 := congr_fun (congr_arg WithLp.ofLp h0) 0
      norm_num at h01
    · simp only [laplacianSeedVectors, hi, ↓reduceIte]
      exact hL.eigenvectorBasis.orthonormal.ne_zero _
  · intro i j hij
    have horth_zero : ∀ k : Fin n, k ≠ 0 →
        ⟪onesEuclidean n, hL.eigenvectorBasis (Equiv.swap 0 (zeroEigenIndex G) k)⟫_ℝ = 0 := by
      intro k hk
      let idx := Equiv.swap 0 (zeroEigenIndex G) k
      have hidx_ne : idx ≠ zeroEigenIndex G := by
        intro heq
        apply hk
        exact (Equiv.swap 0 (zeroEigenIndex G)).injective
          (heq.trans (Equiv.swap_apply_left 0 _).symm)
      have hpos := eigenvalues_pos_of_ne_zeroEigenIndex hG hidx_ne
      have h1 :
          ∑ r : Fin n, (G.lapMatrix ℝ *ᵥ (hL.eigenvectorBasis idx).ofLp) r *
              (onesEuclidean n).ofLp r =
            hL.eigenvalues idx * ⟪onesEuclidean n, hL.eigenvectorBasis idx⟫_ℝ := by
        rw [hL.mulVec_eigenvectorBasis idx, PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
        ring
      have h2 :
          ∑ r : Fin n, (G.lapMatrix ℝ *ᵥ (hL.eigenvectorBasis idx).ofLp) r *
              (onesEuclidean n).ofLp r = 0 := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hsym_col :
            ∑ r : Fin n, G.lapMatrix ℝ r b * (hL.eigenvectorBasis idx).ofLp b *
                (onesEuclidean n).ofLp r =
              (hL.eigenvectorBasis idx).ofLp b *
                (G.lapMatrix ℝ *ᵥ (onesEuclidean n).ofLp) b := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hrb : G.lapMatrix ℝ r b = G.lapMatrix ℝ b r :=
            congr_fun (congr_fun (G.isSymm_lapMatrix ℝ) b) r
          rw [hrb]
          ring
        rw [hsym_col, h1vec, G.lapMatrix_mulVec_one_eq_zero ℝ, Pi.zero_apply, mul_zero]
      have hmul : hL.eigenvalues idx * ⟪onesEuclidean n, hL.eigenvectorBasis idx⟫_ℝ = 0 :=
        h1.symm.trans h2
      exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
    by_cases hi : i = 0
    · subst hi
      simp only [laplacianSeedVectors, ↓reduceIte, hij.symm]
      exact horth_zero j hij.symm
    · by_cases hj : j = 0
      · subst hj
        rw [real_inner_comm]
        simp only [laplacianSeedVectors, ↓reduceIte, hi]
        exact horth_zero i hi
      · simp only [laplacianSeedVectors, hi, hj, ↓reduceIte]
        apply hL.eigenvectorBasis.orthonormal.2
        exact (Equiv.swap 0 (zeroEigenIndex G)).injective.ne hij

/-- Canonical orthogonal matrix diagonalizing the Laplacian of a connected graph on `Fin n`,
constructed via Gram–Schmidt orthonormalization with first column `(1 / √n) • 1`. -/
noncomputable def laplacianDiagOrth (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (_hG : G.Connected) : Matrix (Fin n) (Fin n) ℝ :=
  gsMatrix (laplacianSeedVectors G)

/-- Orthogonality identity `Sᵀ * S = 1` for `laplacianDiagOrth`. -/
theorem laplacianDiagOrth_transpose_mul_self (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) :
    (laplacianDiagOrth G hG)ᵀ * laplacianDiagOrth G hG = 1 :=
  gsMatrix_transpose_mul_self (laplacianSeedVectors_linearIndependent G hG)

/-- Orthogonality identity `S * Sᵀ = 1` for `laplacianDiagOrth`. -/
theorem laplacianDiagOrth_mul_transpose_self (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) :
    laplacianDiagOrth G hG * (laplacianDiagOrth G hG)ᵀ = 1 :=
  gsMatrix_mul_transpose_self (laplacianSeedVectors_linearIndependent G hG)

/-- Diagonalization identity `Sᵀ * L * S = diag(λ)` for `laplacianDiagOrth`. -/
theorem laplacianDiagOrth_diag (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) :
    (laplacianDiagOrth G hG)ᵀ * laplacianMatrix G * laplacianDiagOrth G hG =
      Matrix.diagonal (laplacianEigenvalues G hG) :=
  gsMatrix_diagonalizes_of_eigenvectors (laplacianMatrix_isSymm G)
    (laplacianSeedVectors_linearIndependent G hG) (laplacianSeedVectors_mulVec G hG)

/-- The first Laplacian eigenvalue in `laplacianEigenvalues` is `0`. -/
theorem laplacianEigenvalues_zero (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) :
    laplacianEigenvalues G hG 0 = 0 := by
  simp [laplacianEigenvalues]

/-- Every non-zero-indexed Laplacian eigenvalue of a connected graph is strictly positive. -/
theorem laplacianEigenvalues_pos {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) {i : Fin n} (hi : i ≠ 0) :
    0 < laplacianEigenvalues G hG i := by
  simp only [laplacianEigenvalues, hi, ↓reduceIte]
  apply eigenvalues_pos_of_ne_zeroEigenIndex hG
  intro heq
  apply hi
  exact (Equiv.swap 0 (zeroEigenIndex G)).injective (heq.trans (Equiv.swap_apply_left 0 _).symm)

/-- The root multiset of the characteristic polynomial of `laplacianMatrix G` coincides with the
multiset of `laplacianEigenvalues G hG`. -/
theorem roots_charpoly_laplacianMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) :
    (laplacianMatrix G).charpoly.roots = Finset.univ.val.map (laplacianEigenvalues G hG) := by
  let hL : (G.lapMatrix ℝ).IsHermitian := G.isHermitian_lapMatrix ℝ
  have heq : laplacianEigenvalues G hG = hL.eigenvalues ∘ Equiv.swap 0 (zeroEigenIndex G) := by
    ext i
    by_cases hi : i = 0
    · subst hi
      simp [laplacianEigenvalues, eigenvalues_zeroEigenIndex]
    · simp [laplacianEigenvalues, hi]
  have hmap : Finset.univ.map (Equiv.swap 0 (zeroEigenIndex G)).toEmbedding = Finset.univ := by
    ext x; simp
  have hval : Finset.univ.val.map (Equiv.swap 0 (zeroEigenIndex G)) = Finset.univ.val :=
    congr_arg Finset.val hmap
  rw [laplacianMatrix_def, hL.roots_charpoly_eq_eigenvalues, heq]
  change Multiset.map hL.eigenvalues Finset.univ.val = _
  conv_lhs => rw [← hval]
  rw [Multiset.map_map]

/-- Every entry of the zeroth column of `laplacianDiagOrth` equals `(√n)⁻¹`. -/
theorem laplacianDiagOrth_col_zero (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) (j : Fin n) :
    laplacianDiagOrth G hG j 0 = (Real.sqrt n)⁻¹ := by
  have hv0 : (laplacianSeedVectors G 0).ofLp = fun _ ↦ 1 := by
    ext k
    simp [laplacianSeedVectors, onesEuclidean]
  exact congr_fun (gsOrthonormal_zero_of_one hv0) j

/-- Every column `i ≠ 0` of `laplacianDiagOrth` has zero sum. -/
theorem sum_laplacianDiagOrth_col_eq_zero {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) {i : Fin n} (hi : i ≠ 0) :
    ∑ j : Fin n, laplacianDiagOrth G hG j i = 0 := by
  have horth0i : ((laplacianDiagOrth G hG)ᵀ * laplacianDiagOrth G hG) 0 i = 0 := by
    rw [laplacianDiagOrth_transpose_mul_self, Matrix.one_apply_ne hi.symm]
  rw [Matrix.mul_apply] at horth0i
  have hsum :
      ∑ j : Fin n, (laplacianDiagOrth G hG)ᵀ 0 j * laplacianDiagOrth G hG j i =
        (Real.sqrt n)⁻¹ * ∑ j : Fin n, laplacianDiagOrth G hG j i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_apply, laplacianDiagOrth_col_zero G hG j]
  rw [hsum] at horth0i
  have hsqrt_ne : (Real.sqrt n)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    exact Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  exact (mul_eq_zero.mp horth0i).resolve_left hsqrt_ne

end ConnectedDiagonalization

section MoorePenrose

variable {n : ℕ}

/-- The four Penrose equations characterizing the Moore–Penrose pseudoinverse `P` of a real
`n × n` matrix `M`, defined via the canonical `Matrix.IsMoorePenroseInverse` predicate. -/
def IsMoorePenroseInverse (M P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.IsMoorePenroseInverse M P

/-- Unfolding of `IsMoorePenroseInverse` to `Matrix.IsMoorePenroseInverse`. -/
theorem isMoorePenroseInverse_iff_matrix (M P : Matrix (Fin n) (Fin n) ℝ) :
    IsMoorePenroseInverse M P ↔ Matrix.IsMoorePenroseInverse M P :=
  Iff.rfl

/-- Characterization of `IsMoorePenroseInverse` by the four real-transpose Penrose equations. -/
theorem isMoorePenroseInverse_def (M P : Matrix (Fin n) (Fin n) ℝ) :
    IsMoorePenroseInverse M P ↔
      M * P * M = M ∧ P * M * P = P ∧ (M * P)ᵀ = M * P ∧ (P * M)ᵀ = P * M := by
  rw [IsMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff, Matrix.isHermitian_iff_isSymm,
    Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.IsSymm]

/-- Characterization of `IsMoorePenroseInverse` by the four Penrose matrix identities. -/
@[simp]
theorem isMoorePenroseInverse_iff (M P : Matrix (Fin n) (Fin n) ℝ) :
    IsMoorePenroseInverse M P ↔
      M * P * M = M ∧ P * M * P = P ∧ (M * P)ᵀ = M * P ∧ (P * M)ᵀ = P * M :=
  isMoorePenroseInverse_def M P

/-- The Moore–Penrose pseudoinverse of a real matrix is unique. -/
theorem isMoorePenroseInverse_unique {M P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsMoorePenroseInverse M P) (hQ : IsMoorePenroseInverse M Q) :
    P = Q := by
  rw [isMoorePenroseInverse_iff] at hP hQ
  obtain ⟨hMPM, hPMP, hMPs, hPMs⟩ := hP
  obtain ⟨hMQM, hQMQ, hMQs, hQMs⟩ := hQ
  have hPM_eq_QM : P * M = Q * M := by
    calc
      P * M = P * (M * Q * M) := by rw [hMQM]
      _ = (P * M) * (Q * M) := by simp [Matrix.mul_assoc]
      _ = (P * M)ᵀ * (Q * M)ᵀ := by rw [hPMs, hQMs]
      _ = (Q * M * P * M)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Q * (M * P * M))ᵀ := by simp [Matrix.mul_assoc]
      _ = (Q * M)ᵀ := by rw [hMPM]
      _ = Q * M := hQMs
  have hMP_eq_MQ : M * P = M * Q := by
    calc
      M * P = (M * Q * M) * P := by rw [hMQM]
      _ = (M * Q) * (M * P) := by simp [Matrix.mul_assoc]
      _ = (M * Q)ᵀ * (M * P)ᵀ := by rw [hMQs, hMPs]
      _ = (M * P * M * Q)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((M * P * M) * Q)ᵀ := by simp [Matrix.mul_assoc]
      _ = (M * Q)ᵀ := by rw [hMPM]
      _ = M * Q := hMQs
  calc
    P = P * M * P := hPMP.symm
    _ = (Q * M) * P := by rw [hPM_eq_QM]
    _ = Q * (M * P) := by rw [Matrix.mul_assoc]
    _ = Q * (M * Q) := by rw [hMP_eq_MQ]
    _ = Q * M * Q := by rw [← Matrix.mul_assoc]
    _ = Q := hQMQ

/-- Diagonal pseudoinverse matrix `Λ⁺ = diag(0, λ₁⁻¹, ..., λ_{n-1}⁻¹)` of a connected Laplacian. -/
noncomputable def laplacianPseudoDiag (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ if i = 0 then 0 else (laplacianEigenvalues G hG i)⁻¹

/-- Unfolding lemma for `laplacianPseudoDiag`. -/
theorem laplacianPseudoDiag_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) :
    laplacianPseudoDiag G hG =
      Matrix.diagonal fun i ↦ if i = 0 then 0 else (laplacianEigenvalues G hG i)⁻¹ :=
  rfl

/-- Moore–Penrose pseudoinverse `L⁺ = S * Λ⁺ * Sᵀ` of the Laplacian of a connected graph. -/
noncomputable def laplacianPseudoInverse (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) : Matrix (Fin n) (Fin n) ℝ :=
  laplacianDiagOrth G hG * laplacianPseudoDiag G hG * (laplacianDiagOrth G hG)ᵀ

/-- Unfolding lemma for `laplacianPseudoInverse`. -/
theorem laplacianPseudoInverse_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) :
    laplacianPseudoInverse G hG =
      laplacianDiagOrth G hG * laplacianPseudoDiag G hG * (laplacianDiagOrth G hG)ᵀ :=
  rfl

private theorem laplacianMatrix_eq_orth_conj (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) :
    laplacianMatrix G =
      laplacianDiagOrth G hG * Matrix.diagonal (laplacianEigenvalues G hG) *
        (laplacianDiagOrth G hG)ᵀ := by
  let S := laplacianDiagOrth G hG
  have hS1 := laplacianDiagOrth_mul_transpose_self G hG
  calc
    laplacianMatrix G = 1 * laplacianMatrix G * 1 := by simp
    _ = (S * Sᵀ) * laplacianMatrix G * (S * Sᵀ) := by rw [hS1]
    _ = S * (Sᵀ * laplacianMatrix G * S) * Sᵀ := by simp [Matrix.mul_assoc]
    _ = S * Matrix.diagonal (laplacianEigenvalues G hG) * Sᵀ := by
        rw [laplacianDiagOrth_diag G hG]

private theorem diag_mul_pseudoDiag (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) :
    Matrix.diagonal (laplacianEigenvalues G hG) * laplacianPseudoDiag G hG =
      Matrix.diagonal fun i : Fin n ↦ if i = 0 then 0 else 1 := by
  rw [laplacianPseudoDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases hi : i = 0
  · simp [hi]
  · have hpos := laplacianEigenvalues_pos hG hi
    simp [hi, mul_inv_cancel₀ hpos.ne']

private theorem pseudoDiag_mul_diag (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) :
    laplacianPseudoDiag G hG * Matrix.diagonal (laplacianEigenvalues G hG) =
      Matrix.diagonal fun i : Fin n ↦ if i = 0 then 0 else 1 := by
  rw [laplacianPseudoDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases hi : i = 0
  · simp [hi]
  · have hpos := laplacianEigenvalues_pos hG hi
    simp [hi, inv_mul_cancel₀ hpos.ne']

private theorem laplacianMatrix_mul_pseudoInverse_eq_orth_conj (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) :
    laplacianMatrix G * laplacianPseudoInverse G hG =
      laplacianDiagOrth G hG *
        (Matrix.diagonal fun i : Fin n ↦ if i = 0 then 0 else 1) *
        (laplacianDiagOrth G hG)ᵀ := by
  let S := laplacianDiagOrth G hG
  calc
    laplacianMatrix G * laplacianPseudoInverse G hG =
        (S * Matrix.diagonal (laplacianEigenvalues G hG) * Sᵀ) *
          (S * laplacianPseudoDiag G hG * Sᵀ) := by
        rw [laplacianMatrix_eq_orth_conj G hG, laplacianPseudoInverse_def]
    _ = S * Matrix.diagonal (laplacianEigenvalues G hG) * (Sᵀ * S) *
          laplacianPseudoDiag G hG * Sᵀ := by
        simp [Matrix.mul_assoc]
    _ = S * (Matrix.diagonal (laplacianEigenvalues G hG) * laplacianPseudoDiag G hG) * Sᵀ := by
        rw [laplacianDiagOrth_transpose_mul_self G hG]
        simp [Matrix.mul_assoc]
    _ = S * (Matrix.diagonal fun i : Fin n ↦ if i = 0 then 0 else 1) * Sᵀ := by
        rw [diag_mul_pseudoDiag G hG]

private theorem pseudoInverse_mul_laplacianMatrix_eq_orth_conj (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) :
    laplacianPseudoInverse G hG * laplacianMatrix G =
      laplacianDiagOrth G hG *
        (Matrix.diagonal fun i : Fin n ↦ if i = 0 then 0 else 1) *
        (laplacianDiagOrth G hG)ᵀ := by
  let S := laplacianDiagOrth G hG
  calc
    laplacianPseudoInverse G hG * laplacianMatrix G =
        (S * laplacianPseudoDiag G hG * Sᵀ) *
          (S * Matrix.diagonal (laplacianEigenvalues G hG) * Sᵀ) := by
        rw [laplacianMatrix_eq_orth_conj G hG, laplacianPseudoInverse_def]
    _ = S * laplacianPseudoDiag G hG * (Sᵀ * S) *
          Matrix.diagonal (laplacianEigenvalues G hG) * Sᵀ := by
        simp [Matrix.mul_assoc]
    _ = S * (laplacianPseudoDiag G hG * Matrix.diagonal (laplacianEigenvalues G hG)) * Sᵀ := by
        rw [laplacianDiagOrth_transpose_mul_self G hG]
        simp [Matrix.mul_assoc]
    _ = S * (Matrix.diagonal fun i : Fin n ↦ if i = 0 then 0 else 1) * Sᵀ := by
        rw [pseudoDiag_mul_diag G hG]

/-- `laplacianPseudoInverse G hG` is the Moore–Penrose pseudoinverse of `laplacianMatrix G`. -/
theorem isMoorePenroseInverse_laplacianPseudoInverse (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) :
    IsMoorePenroseInverse (laplacianMatrix G) (laplacianPseudoInverse G hG) := by
  let S := laplacianDiagOrth G hG
  let P0 := Matrix.diagonal fun i : Fin n ↦ if i = 0 then 0 else (1 : ℝ)
  have hLP := laplacianMatrix_mul_pseudoInverse_eq_orth_conj G hG
  have hPL := pseudoInverse_mul_laplacianMatrix_eq_orth_conj G hG
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      laplacianMatrix G * laplacianPseudoInverse G hG * laplacianMatrix G =
          (S * P0 * Sᵀ) * (S * Matrix.diagonal (laplacianEigenvalues G hG) * Sᵀ) := by
          rw [hLP, laplacianMatrix_eq_orth_conj G hG]
      _ = S * P0 * (Sᵀ * S) * Matrix.diagonal (laplacianEigenvalues G hG) * Sᵀ := by
          simp [Matrix.mul_assoc]
      _ = S * (P0 * Matrix.diagonal (laplacianEigenvalues G hG)) * Sᵀ := by
          rw [laplacianDiagOrth_transpose_mul_self G hG]
          simp [Matrix.mul_assoc]
      _ = S * Matrix.diagonal (laplacianEigenvalues G hG) * Sᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          ext i
          by_cases hi : i = 0
          · simp [hi, laplacianEigenvalues_zero G hG]
          · simp [hi]
      _ = laplacianMatrix G := (laplacianMatrix_eq_orth_conj G hG).symm
  · calc
      laplacianPseudoInverse G hG * laplacianMatrix G * laplacianPseudoInverse G hG =
          (S * P0 * Sᵀ) * (S * laplacianPseudoDiag G hG * Sᵀ) := by
          rw [hPL, laplacianPseudoInverse_def]
      _ = S * P0 * (Sᵀ * S) * laplacianPseudoDiag G hG * Sᵀ := by
          simp [Matrix.mul_assoc]
      _ = S * (P0 * laplacianPseudoDiag G hG) * Sᵀ := by
          rw [laplacianDiagOrth_transpose_mul_self G hG]
          simp [Matrix.mul_assoc]
      _ = S * laplacianPseudoDiag G hG * Sᵀ := by
          congr 2
          rw [laplacianPseudoDiag_def, Matrix.diagonal_mul_diagonal]
          congr 1
          ext i
          by_cases hi : i = 0 <;> simp [hi]
      _ = laplacianPseudoInverse G hG := (laplacianPseudoInverse_def G hG).symm
  · rw [hLP]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · rw [hPL]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The Moore–Penrose pseudoinverse of the Laplacian of a connected graph is symmetric. -/
theorem laplacianPseudoInverse_isSymm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) :
    (laplacianPseudoInverse G hG).IsSymm := by
  rw [Matrix.IsSymm, laplacianPseudoInverse_def, laplacianPseudoDiag_def]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The trace of `L⁺` equals the sum of reciprocals of the nonzero Laplacian eigenvalues. -/
theorem trace_laplacianPseudoInverse (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) :
    (laplacianPseudoInverse G hG).trace =
      ∑ i ∈ Finset.univ.erase (0 : Fin n), (laplacianEigenvalues G hG i)⁻¹ := by
  let S := laplacianDiagOrth G hG
  have htr :
      (laplacianPseudoInverse G hG).trace =
        ∑ i : Fin n, if i = 0 then 0 else (laplacianEigenvalues G hG i)⁻¹ := by
    calc
      (laplacianPseudoInverse G hG).trace =
          (S * (laplacianPseudoDiag G hG * Sᵀ)).trace := by
          rw [laplacianPseudoInverse_def, Matrix.mul_assoc]
      _ = ((laplacianPseudoDiag G hG * Sᵀ) * S).trace := Matrix.trace_mul_comm _ _
      _ = (laplacianPseudoDiag G hG * (Sᵀ * S)).trace := by rw [Matrix.mul_assoc]
      _ = (laplacianPseudoDiag G hG).trace := by
          rw [laplacianDiagOrth_transpose_mul_self G hG, Matrix.mul_one]
      _ = ∑ i : Fin n, if i = 0 then 0 else (laplacianEigenvalues G hG i)⁻¹ := by
          simp [laplacianPseudoDiag_def, Matrix.trace]
  rw [htr, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [(Finset.mem_erase.mp hi).1]

/-- Entrywise projector identity `(L * L⁺)_{ij} = δ_{ij} - 1 / n` for a connected graph. -/
theorem laplacianMatrix_mul_pseudoInverse_apply (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (i j : Fin n) :
    (laplacianMatrix G * laplacianPseudoInverse G hG) i j =
      (if i = j then 1 else 0) - (n : ℝ)⁻¹ := by
  let E0 := Matrix.diagonal fun k : Fin n ↦ if k = 0 then (1 : ℝ) else 0
  have hdiag : (Matrix.diagonal fun k : Fin n ↦ if k = 0 then (0 : ℝ) else 1) = 1 - E0 := by
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · by_cases ha : a = 0 <;> simp [E0, ha]
    · simp [E0, hab]
  rw [laplacianMatrix_mul_pseudoInverse_eq_orth_conj G hG, hdiag, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, laplacianDiagOrth_mul_transpose_self G hG, Matrix.sub_apply, Matrix.one_apply]
  congr 1
  have hE0 :
      (laplacianDiagOrth G hG * E0 * (laplacianDiagOrth G hG)ᵀ) i j =
        laplacianDiagOrth G hG i 0 * laplacianDiagOrth G hG j 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [E0]
      · intro r _ hr
        simp [E0, hr]
      · intro h0
        exact False.elim (h0 (Finset.mem_univ 0))
    · intro k _ hk
      have hrowk : (laplacianDiagOrth G hG * E0) i k = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hrk : r = k
        · subst hrk
          simp [E0, hk]
        · simp [E0, hrk]
      rw [hrowk, zero_mul]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ 0))
  rw [hE0, laplacianDiagOrth_col_zero G hG i, laplacianDiagOrth_col_zero G hG j, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Every column (and row) of `L⁺` sums to zero. -/
theorem sum_laplacianPseudoInverse_row (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) (j : Fin n) :
    ∑ i : Fin n, laplacianPseudoInverse G hG i j = 0 := by
  simp_rw [laplacianPseudoInverse_def, Matrix.mul_apply, laplacianPseudoDiag_def,
    Matrix.diagonal_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k = 0
  · subst hk
    simp
  · have hsum_col : ∑ i : Fin n, laplacianDiagOrth G hG i k = 0 :=
      sum_laplacianDiagOrth_col_eq_zero hG hk
    have hfactor :
        ∑ i : Fin n,
            (∑ r : Fin n, laplacianDiagOrth G hG i r *
              if r = k then (if r = 0 then 0 else (laplacianEigenvalues G hG r)⁻¹) else 0) *
              laplacianDiagOrth G hG j k =
          (∑ i : Fin n, laplacianDiagOrth G hG i k) *
            (laplacianEigenvalues G hG k)⁻¹ * laplacianDiagOrth G hG j k := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro r _ hr
        simp [hr]
      · intro hk'
        exact False.elim (hk' (Finset.mem_univ k))
    rw [hfactor, hsum_col, zero_mul, zero_mul]

/-- The spectral pseudoinverse `laplacianPseudoInverse G hG` coincides with the canonical
Moore–Penrose pseudoinverse `(laplacianMatrix G).pinv`. -/
theorem laplacianPseudoInverse_eq_pinv (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n]
    (hG : G.Connected) :
    laplacianPseudoInverse G hG = (laplacianMatrix G).pinv :=
  (isMoorePenroseInverse_laplacianPseudoInverse G hG).eq_pinv

end MoorePenrose

end Papers.arxiv_2407_17919
