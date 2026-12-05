module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aniruddha Samanta, Deepshikha, Kinkar Chandra Das, "Unifying adjacency, Laplacian, and signless
Laplacian theories", arXiv:2406.06922 (2024-06-10), https://arxiv.org/abs/2406.06922. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2406_06922.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Preliminaries for $B_\alpha$-Matrices: Incidence, Weyl, Laplacian, and Schur

This module formalizes the incidence-matrix, eigenvalue-perturbation, Laplacian-bound, and
block-determinant preliminaries from Section 2 of `arXiv:2406.06922v1`:

1. **Vertex-edge incidence matrix and line-graph identities**: `edgeIncMatrix`,
   $M^\top M = A(G_\ell) + 2I$, and $M M^\top = A(G) + kI$ for $k$-regular graphs.
2. **Weyl eigenvalue inequalities**: additive upper bound on decreasingly ordered eigenvalues
   `Matrix.IsHermitian.eigenvalues₀` of a sum of Hermitian matrices and extremal bounds for
   $\lambda_1$ and $\lambda_n$.
3. **Anderson–Morley / Das upper bound on the largest Laplacian eigenvalue**:
   $\mu_1(G) \le \max_{uv \in E(G)} (d_G(u) + d_G(v))$.
4. **Schur-complement determinant formulas** for invertible `S₁₁` or `S₂₂`.

## Main declarations

- `edgeIncMatrix`, `edgeIncMatrix_def`, `edgeIncMatrix_apply`,
  `edgeIncMatrix_transpose_mul_self`, `edgeIncMatrix_mul_transpose`,
  `isRegularOfDegree_edgeIncMatrix_mul_transpose`.
- `eigenvalues₀_sub_add_le`, `eigenvalues₀_zero_add_le`,
  `eigenvalues₀_last_add_eigenvalues₀_zero_le_zero`,
  `eigenvalues₀_last_add_le_eigenvalues₀_last_add`.
- `maxLapEigenvalue_le_sup_edge_degree_sum`, `maxLapEigenvalue_le_sup'_edge_degree_sum`.
- `det_fromBlocks_schur₁₁`, `det_fromBlocks_schur₂₂`.

## Source correspondence

Corresponds to `arXiv:2406.06922v1`, Section 2:
- `\label{lm2.1}`: `edgeIncMatrix`, `edgeIncMatrix_transpose_mul_self`,
  `isRegularOfDegree_edgeIncMatrix_mul_transpose`.
- `\label{th2.1}`: `eigenvalues₀_sub_add_le`.
- `\label{cor1}`: `eigenvalues₀_last_add_eigenvalues₀_zero_le_zero`, `eigenvalues₀_zero_add_le`.
- `\label{th2.2}`: `maxLapEigenvalue_le_sup_edge_degree_sum`,
  `maxLapEigenvalue_le_sup'_edge_degree_sum`.
- `\label{th2.3}`: `det_fromBlocks_schur₁₁`, `det_fromBlocks_schur₂₂`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06922

open SimpleGraph Matrix
open scoped Matrix

/-! ### 1. Vertex-Edge Incidence Matrix and Line-Graph Identities -/

section EdgeIncMatrix

variable {V : Type*} (G : SimpleGraph V) (R : Type*)

/-- The $0$-$1$ vertex-edge incidence matrix of a simple graph `G` over `R`, indexed by
`V × G.edgeSet`, with entry `1` if the vertex lies in the edge and `0` otherwise. -/
def edgeIncMatrix [Zero R] [One R] [DecidableEq V] : Matrix V G.edgeSet R :=
  Matrix.of fun v e ↦ if v ∈ (e : Sym2 V) then 1 else 0

/-- Definitional unfolding of `edgeIncMatrix`. -/
theorem edgeIncMatrix_def [Zero R] [One R] [DecidableEq V] :
    edgeIncMatrix G R =
      Matrix.of fun (v : V) (e : G.edgeSet) ↦ if v ∈ (e : Sym2 V) then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `edgeIncMatrix`. -/
@[simp, grind =]
theorem edgeIncMatrix_apply [Zero R] [One R] [DecidableEq V] (v : V) (e : G.edgeSet) :
    edgeIncMatrix G R v e = if v ∈ (e : Sym2 V) then 1 else 0 := by
  rfl

/-- For any finite simple graph `G` and semiring `R`, the product `Mᵀ * M` of its $0$-$1$
vertex-edge incidence matrix equals `A(G_ℓ) + 2 • I`, where `G_ℓ = G.lineGraph`. -/
theorem edgeIncMatrix_transpose_mul_self [Fintype V] [DecidableEq V]
    [Semiring R] [DecidableRel G.lineGraph.Adj] :
    (edgeIncMatrix G R)ᵀ * edgeIncMatrix G R =
      G.lineGraph.adjMatrix R + (2 : R) • (1 : Matrix G.edgeSet G.edgeSet R) := by
  ext e₁ e₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeIncMatrix_apply, Matrix.add_apply,
    adjMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hsum : (∑ v : V, if v ∈ (e₂ : Sym2 V) then if v ∈ (e₁ : Sym2 V) then (1 : R) else 0
        else 0) =
      ((Finset.univ.filter fun v : V ↦ v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)).card : R) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h1 : v ∈ (e₁ : Sym2 V) <;> by_cases h2 : v ∈ (e₂ : Sym2 V) <;> simp [h1, h2]
  rw [hsum]
  by_cases heq : e₁ = e₂
  · subst heq
    have hnot : ¬ G.lineGraph.Adj e₁ e₁ := G.lineGraph.loopless.irrefl e₁
    simp only [hnot, ↓reduceIte, zero_add]
    rcases e₁ with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u w =>
      have huw : u ≠ w := G.ne_of_adj he
      have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ s(u, w) ∧ v ∈ s(u, w)) = {u, w} := by
        ext v
        simp [Sym2.mem_iff]
      rw [hfilt, Finset.card_pair huw, Nat.cast_two]
  · simp only [heq, ↓reduceIte, add_zero]
    by_cases hex : ∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)
    · have hadj : G.lineGraph.Adj e₁ e₂ := lineGraph_adj_iff_exists.mpr ⟨heq, hex⟩
      simp only [hadj, ↓reduceIte]
      obtain ⟨v₀, hv₁, hv₂⟩ := hex
      have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) =
          {v₀} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨hv₁, hv₂⟩⟩
        by_contra hne
        have he₁_eq : (e₁ : Sym2 V) = s(v, v₀) := (Sym2.mem_and_mem_iff hne).mp ⟨h1, hv₁⟩
        have he₂_eq : (e₂ : Sym2 V) = s(v, v₀) := (Sym2.mem_and_mem_iff hne).mp ⟨h2, hv₂⟩
        exact heq (Subtype.ext (he₁_eq.trans he₂_eq.symm))
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    · have hnot : ¬ G.lineGraph.Adj e₁ e₂ := fun h ↦ hex (lineGraph_adj_iff_exists.mp h).2
      simp only [hnot, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) =
          ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun h ↦ hex ⟨v, h⟩
      rw [hfilt, Finset.card_empty, Nat.cast_zero]

/-- For a finite simple graph `G` and semiring `R`, the product `M * Mᵀ` of its $0$-$1$
vertex-edge incidence matrix equals `A(G) + D(G)`. -/
theorem edgeIncMatrix_mul_transpose [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Semiring R] :
    edgeIncMatrix G R * (edgeIncMatrix G R)ᵀ = G.adjMatrix R + G.degMatrix R := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeIncMatrix_apply, Matrix.add_apply,
    adjMatrix_apply, degMatrix, Matrix.diagonal_apply, ite_mul, one_mul, zero_mul]
  have hsum : (∑ e : G.edgeSet, if u ∈ (e : Sym2 V) then if v ∈ (e : Sym2 V) then (1 : R) else 0
        else 0) =
      ((Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V) ∧ v ∈ (e : Sym2 V)).card : R) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h1 : u ∈ (e : Sym2 V) <;> by_cases h2 : v ∈ (e : Sym2 V) <;> simp [h1, h2]
  rw [hsum]
  by_cases huv : u = v
  · subst huv
    have hnot : ¬ G.Adj u u := G.loopless.irrefl u
    simp only [hnot, ↓reduceIte, zero_add]
    have hcard :
        (Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V) ∧ u ∈ (e : Sym2 V)).card =
          G.degree u := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun e he ↦ Sym2.Mem.other (Finset.mem_filter.mp he).2.1)
        (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun w hw ↦ ?_)
      · rw [mem_neighborFinset]
        have hu : u ∈ (e : Sym2 V) := (Finset.mem_filter.mp he).2.1
        have heq : s(u, Sym2.Mem.other hu) = (e : Sym2 V) := Sym2.other_spec hu
        exact G.mem_edgeSet.mp (heq.symm ▸ e.2)
      · have h1 : s(u, Sym2.Mem.other (Finset.mem_filter.mp he₁).2.1) = (e₁ : Sym2 V) :=
          Sym2.other_spec _
        have h2 : s(u, Sym2.Mem.other (Finset.mem_filter.mp he₂).2.1) = (e₂ : Sym2 V) :=
          Sym2.other_spec _
        exact Subtype.ext (h1.symm.trans (by rw [h, h2]))
      · have hadj : G.Adj u w := (mem_neighborFinset G u w).mp hw
        refine ⟨⟨s(u, w), hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · exact Sym2.mem_mk_left u w
        · exact Sym2.mem_mk_left u w
        · have hspec : s(u, Sym2.Mem.other (Sym2.mem_mk_left u w)) = s(u, w) :=
            Sym2.other_spec (Sym2.mem_mk_left u w)
          exact Sym2.congr_right.mp hspec
    rw [hcard]
  · simp only [huv, ↓reduceIte, add_zero]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V) ∧ v ∈ (e : Sym2 V)) =
          {⟨s(u, v), hadj⟩} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hu, hv⟩ ↦ Subtype.ext ((Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩), fun he ↦ ?_⟩
        subst he
        exact ⟨Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    · simp only [hadj, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V) ∧ v ∈ (e : Sym2 V)) =
          ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hu, hv⟩
        have heq : (e : Sym2 V) = s(u, v) := (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩
        exact hadj (G.mem_edgeSet.mp (heq ▸ e.2))
      rw [hfilt, Finset.card_empty, Nat.cast_zero]

/-- If `G` is a finite `k`-regular simple graph and `R` is a semiring, then the product `M * Mᵀ`
of its $0$-$1$ vertex-edge incidence matrix equals `A(G) + k • I`. -/
theorem isRegularOfDegree_edgeIncMatrix_mul_transpose [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Semiring R] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    edgeIncMatrix G R * (edgeIncMatrix G R)ᵀ = G.adjMatrix R + (k : R) • (1 : Matrix V V R) := by
  rw [edgeIncMatrix_mul_transpose G R]
  congr 1
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [degMatrix, hreg.degree_eq u]
  · simp [degMatrix, huv]

end EdgeIncMatrix

/-! ### 2. Weyl Eigenvalue Inequalities and Extremal Corollaries -/

section Weyl

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι 𝕜}

/-- **Weyl's additive eigenvalue inequality** in reverse-index form: for Hermitian matrices `A`, `B`
of order `n = Fintype.card ι`, every `1 ≤ i ≤ n`, and every `j ≤ n - i`,
`λ_{n - i}(A + B) ≤ λ_{n - i - j}(A) + λ_j(B)` (using 0-based decreasing eigenvalues
`IsHermitian.eigenvalues₀`). -/
theorem eigenvalues₀_sub_add_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ Fintype.card ι) (hj : j ≤ Fintype.card ι - i) :
    (hA.add hB).eigenvalues₀ ⟨Fintype.card ι - i, by omega⟩ ≤
      hA.eigenvalues₀ ⟨Fintype.card ι - i - j, by omega⟩ +
        hB.eigenvalues₀ ⟨j, by omega⟩ :=
  hA.eigenvalues₀_add_le hB (i := ⟨Fintype.card ι - i - j, by omega⟩)
    (j := ⟨j, by omega⟩) (k := ⟨Fintype.card ι - i, by omega⟩) (by dsimp; omega)

/-- Subadditivity of the largest eigenvalue of Hermitian matrices:
`λ₀(A + B) ≤ λ₀(A) + λ₀(B)` on any nonempty finite index type. -/
theorem eigenvalues₀_zero_add_le [Nonempty ι] (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hA.add hB).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ + hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  hA.eigenvalues₀_add_le hB (i := ⟨0, Fintype.card_pos⟩) (j := ⟨0, Fintype.card_pos⟩)
    (k := ⟨0, Fintype.card_pos⟩) (by simp)

/-- Weyl lower bound on the largest eigenvalue of a sum of Hermitian matrices:
`λ_{n - 1}(A) + λ₀(B) ≤ λ₀(A + B)` on any nonempty finite index type. -/
theorem eigenvalues₀_last_add_eigenvalues₀_zero_le_zero [Nonempty ι] (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ +
        hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      (hA.add hB).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  hA.le_eigenvalues₀_add hB
    (i := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (j := ⟨0, Fintype.card_pos⟩) (k := ⟨0, Fintype.card_pos⟩)
    (by dsimp; have := Fintype.card_pos (α := ι); omega)

/-- Superadditivity of the smallest eigenvalue of Hermitian matrices:
`λ_{n - 1}(A) + λ_{n - 1}(B) ≤ λ_{n - 1}(A + B)` on any nonempty finite index type. -/
theorem eigenvalues₀_last_add_le_eigenvalues₀_last_add [Nonempty ι] (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ +
        hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (hA.add hB).eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  hA.le_eigenvalues₀_add hB
    (i := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (j := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (k := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (by dsimp; have := Fintype.card_pos (α := ι); omega)

end Weyl

/-! ### 3. Anderson–Morley / Das Upper Bound on the Largest Laplacian Eigenvalue -/

section MaxLapEigenvalueBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Anderson–Morley / Das upper bound** on the largest Laplacian eigenvalue: for any finite
simple graph `G` on a nonempty vertex set, the largest eigenvalue `G.lapMatrixEigenvalues ⟨0, _⟩`
is at most `G.edgeFinset.sup (fun e ↦ d(u) + d(v))` over edges `e = s(u, v) ∈ G.edgeFinset`. -/
theorem maxLapEigenvalue_le_sup_edge_degree_sum [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.lapMatrixEigenvalues ⟨0, Fintype.card_pos⟩ ≤
      ((G.edgeFinset.sup
        (fun e ↦ Sym2.lift ⟨fun u v ↦ G.degree u + G.degree v, fun _ _ ↦ add_comm _ _⟩ e) : ℕ) :
        ℝ) := by
  rw [SimpleGraph.lapMatrixEigenvalues_def]
  let hH := G.isHermitian_lapMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₀ : V := e ⟨0, Fintype.card_pos⟩
  let x : V → ℝ := ⇑(hH.eigenvectorBasis i₀)
  let μ : ℝ := hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hμ_eq : hH.eigenvalues i₀ = μ := by
    simp [Matrix.IsHermitian.eigenvalues, i₀, e, μ]
  have heig : G.lapMatrix ℝ *ᵥ x = μ • x := by
    simpa [hμ_eq] using hH.mulVec_eigenvectorBasis i₀
  by_cases hE : G.edgeFinset.Nonempty
  · let f : Sym2 V → ℝ :=
      Sym2.lift ⟨fun u v ↦ |x u - x v|, fun u v ↦ abs_sub_comm (x u) (x v)⟩
    obtain ⟨e₀, he₀_mem, he₀_max⟩ := Finset.exists_max_image G.edgeFinset f hE
    have he₀_edge : e₀ ∈ G.edgeSet := G.mem_edgeFinset.mp he₀_mem
    induction e₀ using Sym2.ind with
    | _ u v =>
      have huv_adj : G.Adj u v := G.mem_edgeSet.mp he₀_edge
      have hmax : ∀ a b : V, G.Adj a b → |x a - x b| ≤ |x u - x v| := fun a b hab ↦ by
        have hmem : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hab
        simpa [f] using he₀_max s(a, b) hmem
      have hμ_nonneg : 0 ≤ μ := by
        rw [← hμ_eq, hH.eigenvalues_eq]
        simpa only [RCLike.re_to_real, star_trivial] using
          (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg ⇑(hH.eigenvectorBasis i₀)
      by_cases hzero : |x u - x v| = 0
      · have hconst : ∀ a b : V, G.Adj a b → x a = x b := fun a b hab ↦ by
          have hle : |x a - x b| ≤ 0 := hzero ▸ hmax a b hab
          exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
        have hLx : G.lapMatrix ℝ *ᵥ x = 0 :=
          (G.lapMatrix_mulVec_eq_zero_iff_forall_adj).mpr hconst
        have hx_ne : x ≠ 0 :=
          (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i₀)
        have hμ0 : μ = 0 := by
          rw [hLx] at heig
          obtain ⟨w, hw⟩ := Function.ne_iff.mp hx_ne
          have h0 : μ * x w = 0 := by
            have := congrFun heig.symm w
            simpa [Pi.smul_apply, smul_eq_mul] using this
          exact (mul_eq_zero.mp h0).resolve_right hw
        change μ ≤ _
        rw [hμ0]
        exact Nat.cast_nonneg _
      · have hpos : 0 < |x u - x v| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzero)
        have hdiff : μ * (x u - x v) =
            (∑ w ∈ G.neighborFinset u, (x u - x w)) -
              ∑ w ∈ G.neighborFinset v, (x v - x w) := by
          have hu_eq : (G.lapMatrix ℝ *ᵥ x) u = μ * x u := by
            simpa [Pi.smul_apply, smul_eq_mul] using congrFun heig u
          have hv_eq : (G.lapMatrix ℝ *ᵥ x) v = μ * x v := by
            simpa [Pi.smul_apply, smul_eq_mul] using congrFun heig v
          rw [G.lapMatrix_mulVec_apply'] at hu_eq hv_eq
          linarith
        have hbound : μ * |x u - x v| ≤
            ((G.degree u + G.degree v : ℕ) : ℝ) * |x u - x v| := by
          have habs_lhs : |μ * (x u - x v)| = μ * |x u - x v| := by
            rw [abs_mul, abs_of_nonneg hμ_nonneg]
          rw [← habs_lhs, hdiff]
          calc
            |(∑ w ∈ G.neighborFinset u, (x u - x w)) - ∑ w ∈ G.neighborFinset v, (x v - x w)|
                ≤ |∑ w ∈ G.neighborFinset u, (x u - x w)| +
                    |∑ w ∈ G.neighborFinset v, (x v - x w)| := abs_sub _ _
            _ ≤ (∑ w ∈ G.neighborFinset u, |x u - x w|) +
                  ∑ w ∈ G.neighborFinset v, |x v - x w| :=
                add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
            _ ≤ (∑ _w ∈ G.neighborFinset u, |x u - x v|) +
                  ∑ _w ∈ G.neighborFinset v, |x u - x v| :=
                add_le_add
                  (Finset.sum_le_sum fun w hw ↦ hmax u w ((mem_neighborFinset G u w).mp hw))
                  (Finset.sum_le_sum fun w hw ↦ hmax v w ((mem_neighborFinset G v w).mp hw))
            _ = (G.degree u : ℝ) * |x u - x v| + (G.degree v : ℝ) * |x u - x v| := by
                simp [card_neighborFinset_eq_degree]
            _ = ((G.degree u + G.degree v : ℕ) : ℝ) * |x u - x v| := by
                push_cast; ring
        have hμ_le_uv : μ ≤ ((G.degree u + G.degree v : ℕ) : ℝ) :=
          le_of_mul_le_mul_right hbound hpos
        have huv_le_sup : G.degree u + G.degree v ≤ G.edgeFinset.sup
            (fun e ↦ Sym2.lift ⟨fun a b ↦ G.degree a + G.degree b, fun _ _ ↦ add_comm _ _⟩ e) :=
          Finset.le_sup (f := fun e ↦
            Sym2.lift ⟨fun a b ↦ G.degree a + G.degree b, fun _ _ ↦ add_comm _ _⟩ e) he₀_mem
        exact hμ_le_uv.trans (Nat.cast_le.mpr huv_le_sup)
  · have hE_empty : G.edgeFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    have hbot : G = ⊥ := by
      ext a b
      simp only [bot_adj, iff_false]
      intro hab
      have hmem : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hab
      rw [hE_empty] at hmem
      exact Finset.notMem_empty _ hmem
    have hL0 : G.lapMatrix ℝ = 0 := by
      ext a b
      simp [lapMatrix, degMatrix, adjMatrix_apply, hbot]
    have hLx : G.lapMatrix ℝ *ᵥ x = 0 := by rw [hL0, Matrix.zero_mulVec]
    have hx_ne : x ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i₀)
    have hμ0 : μ = 0 := by
      rw [hLx] at heig
      obtain ⟨w, hw⟩ := Function.ne_iff.mp hx_ne
      have h0 : μ * x w = 0 := by
        have := congrFun heig.symm w
        simpa [Pi.smul_apply, smul_eq_mul] using this
      exact (mul_eq_zero.mp h0).resolve_right hw
    change μ ≤ _
    rw [hμ0]
    exact Nat.cast_nonneg _

/-- **Anderson–Morley / Das upper bound** in `Finset.sup'` form for graphs with at least one
edge: `μ₁(G) ≤ max_{uv ∈ E(G)} (d_G(u) + d_G(v))`. -/
theorem maxLapEigenvalue_le_sup'_edge_degree_sum [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    G.lapMatrixEigenvalues ⟨0, Fintype.card_pos⟩ ≤
      ((G.edgeFinset.sup' hE
        (fun e ↦ Sym2.lift ⟨fun u v ↦ G.degree u + G.degree v, fun _ _ ↦ add_comm _ _⟩ e) : ℕ) :
        ℝ) := by
  have hsup := maxLapEigenvalue_le_sup_edge_degree_sum G
  rwa [← Finset.sup'_eq_sup hE] at hsup

end MaxLapEigenvalueBound

/-! ### 4. Schur-Complement Determinant Formulas -/

section SchurDet

variable {m n α : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing α]

/-- **Schur-complement determinant formula** (top-left pivot): if `A` is invertible (`IsUnit A`),
then `(fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det`. -/
theorem det_fromBlocks_schur₁₁ (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α)
    (D : Matrix n n α) (hA : IsUnit A) :
    (fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  obtain ⟨hinv⟩ := hA.nonempty_invertible
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]

/-- **Schur-complement determinant formula** (bottom-right pivot): if `D` is invertible
(`IsUnit D`), then `(fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det`. -/
theorem det_fromBlocks_schur₂₂ (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α)
    (D : Matrix n n α) (hD : IsUnit D) :
    (fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
  obtain ⟨hinv⟩ := hD.nonempty_invertible
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]

end SchurDet

end Papers.arxiv_2406_06922
