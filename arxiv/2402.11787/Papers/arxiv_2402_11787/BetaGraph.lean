module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, "Spherical two-distance sets
   and graph eigenvalues", arXiv:2402.11787, https://arxiv.org/abs/2402.11787. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue
public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import Papers.arxiv_2402_11787.Preliminaries
public import Papers.arxiv_2402_11787.SphericalCodes

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

/-!
# Associated β-Graphs of Spherical Two-Distance Sets

This module establishes the spectral characterizations of spherical `{0, β}`-codes and spherical
`{α, β}`-codes (`0 < α < 1`, `β < α`) in terms of their associated `β`-graphs `betaGraph S β`,
together with spectral, main-eigenvalue, and generalized-inverse characterizations of the third
regime.

## Main declarations

* `isHermitian_smul_one_sub_adjMatrix`, `negInertia_smul_one_sub_adjMatrix_eq_card`: Hermiticity
  and negative inertia count for `λ • 1 - A(G)`.
* `proposition_4_1_forward`, `proposition_4_1_converse`: spectral characterization of spherical
  `{0, β}`-codes (`β < 0`) via the largest eigenvalue and eigenvalue codimension of `betaGraph S β`.
* `theorem_4_2_forward`, `theorem_4_2_converse`: spectral, codimension, and group-inverse
  characterization of spherical `{α, β}`-codes (`β < α < 1`, `0 < α`) via `betaGraph S β`.
* `remark_2_negInertia_one`, `remark_2_nonMain`, `remark_2_innerInverse`: eigenvalue-threshold,
  non-main-eigenvalue, and inner-inverse (`{1}`-inverse) equivalences for `λ • 1 - A(G)`.
* `octahedron_betaGraph_spectral_property`, `pentagon_betaGraph_spectral_property`: non-vacuity
  witnesses on the regular octahedron and regular pentagon spherical codes.
-/

@[expose] public section

open Matrix
open scoped Finset InnerProductSpace Polynomial

namespace Papers.arxiv_2402_11787

/-! ### 1. Spectral and Range Preliminaries for `λ • 1 - A(G)` -/

section SpectralHelpers

/-- For any finite simple graph `G` and real scalar `lam`, the shifted adjacency operator
`lam • 1 - G.adjMatrix ℝ` is Hermitian. -/
theorem isHermitian_smul_one_sub_adjMatrix {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, star_trivial, G.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv, G.adj_comm]

private lemma negInertia_eq_zero_iff_posSemidef {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    hM.negInertia = 0 ↔ M.PosSemidef := by
  classical
  rw [hM.negInertia_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    hM.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Pi.zero_apply]

/-- The negative inertia of `lam • 1 - G.adjMatrix ℝ` equals the number of sorted adjacency
eigenvalues of `G` strictly exceeding `lam`, counted with multiplicity. -/
theorem negInertia_smul_one_sub_adjMatrix_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ)
    (hM : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).IsHermitian) :
    hM.negInertia = #{i : Fin (Fintype.card V) | lam < G.adjEigenvalues i} := by
  classical
  let p : ℝ[X] := Polynomial.C lam - Polynomial.X
  have hp : Polynomial.aeval (G.adjMatrix ℝ) p =
      lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have hM_eq : hM.negInertia = (G.isHermitian_adjMatrix_real.aeval p).negInertia := by
    have key : ∀ {B : Matrix V V ℝ} (hB : B.IsHermitian),
        B = lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ → hB.negInertia = hM.negInertia := by
      rintro B hB rfl; rfl
    exact (key _ hp).symm
  rw [hM_eq, Matrix.IsHermitian.negInertia_def,
    G.isHermitian_adjMatrix_real.card_eigenvalues_aeval p (fun x ↦ x < 0),
    G.isHermitian_adjMatrix_real.card_eigenvalues_eq_card_eigenvalues₀
      (P := fun x ↦ Polynomial.eval x p < 0),
    SimpleGraph.adjEigenvalues_def]
  congr 1
  ext i
  simp [p, sub_neg]

private lemma posSemidef_smul_one_sub_adjMatrix_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).PosSemidef ↔
      G.adjEigenvalues ⟨0, Fintype.card_pos⟩ ≤ lam := by
  have hM := isHermitian_smul_one_sub_adjMatrix G lam
  rw [← negInertia_eq_zero_iff_posSemidef hM, negInertia_smul_one_sub_adjMatrix_eq_card G lam hM,
    Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  exact ⟨fun h ↦ h ⟨0, Fintype.card_pos⟩,
    fun h i ↦ (G.adjEigenvalues_antitone (Fin.zero_le i)).trans h⟩

private lemma posDef_smul_one_sub_adjMatrix_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).PosDef ↔
      G.adjEigenvalues ⟨0, Fintype.card_pos⟩ < lam := by
  classical
  have hM := isHermitian_smul_one_sub_adjMatrix G lam
  let p : ℝ[X] := Polynomial.C lam - Polynomial.X
  have hp : Polynomial.aeval (G.adjMatrix ℝ) p =
      lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have hle_count : #{i : V | hM.eigenvalues i ≤ 0} =
      #{i : Fin (Fintype.card V) | lam ≤ G.adjEigenvalues i} := by
    have key : ∀ {B : Matrix V V ℝ} (hB : B.IsHermitian),
        B = lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ →
          #{i : V | hB.eigenvalues i ≤ 0} = #{i : V | hM.eigenvalues i ≤ 0} := by
      rintro B hB rfl; rfl
    rw [← key (G.isHermitian_adjMatrix_real.aeval p) hp,
      G.isHermitian_adjMatrix_real.card_eigenvalues_aeval p (fun x ↦ x ≤ 0),
      G.isHermitian_adjMatrix_real.card_eigenvalues_eq_card_eigenvalues₀
        (P := fun x ↦ Polynomial.eval x p ≤ 0),
      SimpleGraph.adjEigenvalues_def]
    congr 1
    ext i
    simp [p]
  rw [hM.posDef_iff_eigenvalues_pos]
  have h1 : (∀ i : V, 0 < hM.eigenvalues i) ↔ #{i : V | hM.eigenvalues i ≤ 0} = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  rw [h1, hle_count, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  exact ⟨fun h ↦ h ⟨0, Fintype.card_pos⟩,
    fun h i ↦ (G.adjEigenvalues_antitone (Fin.zero_le i)).trans_lt h⟩

private lemma not_allOnes_mem_range_of_adjEigenvalues_zero_eq {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ}
    (h0 : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = lam) :
    allOnes V ∉ Set.range (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).mulVec := by
  obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, h0] at heig
  let M : Matrix V V ℝ := lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  have hM : M.IsHermitian := isHermitian_smul_one_sub_adjMatrix G lam
  have hMv : M *ᵥ v = 0 := by
    simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig]
  rintro ⟨x, hx⟩
  have hdot0 : v ⬝ᵥ allOnes V = 0 := by
    calc v ⬝ᵥ allOnes V
        = v ⬝ᵥ (M *ᵥ x) := by rw [hx]
      _ = (v ᵥ* M) ⬝ᵥ x := by rw [dotProduct_mulVec]
      _ = (M *ᵥ v) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose, hM.isSymm]
      _ = 0 := by rw [hMv, zero_dotProduct]
  have hsum0 : ∑ i : V, v i = 0 := by simpa [dotProduct, allOnes_apply] using hdot0
  have hv0 : ∀ i : V, v i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hv_nn j).mp hsum0 i (Finset.mem_univ i)
  have hvzero : v = 0 := funext hv0
  simp [hvzero] at hv1

private lemma one_le_eigenvalueCodimension_of_ne_zero {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hlam : lam ≠ 0) :
    1 ≤ eigenvalueCodimension G lam := by
  classical
  by_contra hlt
  have h0 : eigenvalueCodimension G lam = 0 := by omega
  rw [eigenvalueCodimension_eq_card_adjEigenvalues_ne, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem] at h0
  have hall : ∀ i : Fin (Fintype.card V), G.adjEigenvalues i = lam := by
    intro i
    by_contra hne
    exact h0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  have hsum := G.sum_adjEigenvalues_eq_zero
  simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact mul_ne_zero hcard hlam hsum

private lemma gramMatrix_eq_of_isSphericalCode_zero_beta {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {β : ℝ} (hβ0 : β ≠ 0)
    (hS : IsSphericalCode S 0 β) :
    gramMatrix S =
      (-β) • ((1 / (-β)) • (1 : Matrix S S ℝ) - (betaGraph S β).adjMatrix ℝ) := by
  ext u v
  simp only [gramMatrix_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
    SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have hloopless : ¬ (betaGraph S β).Adj u u := (betaGraph S β).loopless.irrefl u
    have hself : ⟪(u : EuclideanSpace ℝ (Fin d)), u⟫_ℝ = 1 := hS.inner_self_eq_one u.2
    simp only [↓reduceIte, hloopless, mul_one, sub_zero, hself]
    field_simp [hβ0]
  · have hne : (u : EuclideanSpace ℝ (Fin d)) ≠ v := fun h ↦ huv (Subtype.ext h)
    by_cases hadj : (betaGraph S β).Adj u v
    · have hinner : ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = β :=
        ((betaGraph_adj S β u v).mp hadj).2
      simp only [huv, ↓reduceIte, hadj, mul_zero, zero_sub, mul_neg, mul_one, hinner, neg_neg]
    · have hnot : ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ ≠ β :=
        fun h ↦ hadj ((betaGraph_adj S β u v).mpr ⟨huv, h⟩)
      have hinner : ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = 0 :=
        (hS.inner_eq_or u.2 v.2 hne).resolve_right hnot
      simp only [huv, ↓reduceIte, hadj, mul_zero, sub_self, hinner]

private lemma gramMatrix_eq_of_isSphericalCode_alpha_beta {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {α β : ℝ} (hβα : β < α)
    (hS : IsSphericalCode S α β) :
    let lam := (1 - α) / (α - β)
    let c := α / (α - β)
    gramMatrix S =
      (α - β) •
        ((lam • (1 : Matrix S S ℝ) - (betaGraph S β).adjMatrix ℝ) +
          c • Matrix.vecMulVec (allOnes S) (allOnes S)) := by
  intro lam c
  have hne_sub : α - β ≠ 0 := sub_ne_zero.mpr hβα.ne'
  ext u v
  simp only [gramMatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, allOnes_apply, mul_one, smul_eq_mul,
    SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have hloopless : ¬ (betaGraph S β).Adj u u := (betaGraph S β).loopless.irrefl u
    simp only [↓reduceIte, hloopless, mul_one, sub_zero, lam, c]
    rw [hS.inner_self_eq_one u.2]
    field_simp [hne_sub]
    ring
  · have hne : (u : EuclideanSpace ℝ (Fin d)) ≠ v := fun h ↦ huv (Subtype.ext h)
    by_cases hadj : (betaGraph S β).Adj u v
    · have hinner : ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = β :=
        ((betaGraph_adj S β u v).mp hadj).2
      simp only [huv, ↓reduceIte, hadj, mul_zero, zero_sub, hinner, c]
      field_simp [hne_sub]
      ring
    · have hnot : ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ ≠ β :=
        fun h ↦ hadj ((betaGraph_adj S β u v).mpr ⟨huv, h⟩)
      have hinner : ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = α :=
        (hS.inner_eq_or u.2 v.2 hne).resolve_right hnot
      simp only [huv, ↓reduceIte, hadj, mul_zero, sub_self, zero_add, hinner, c]
      field_simp [hne_sub]

private lemma nonempty_betaGraph_iso_of_inner {V : Type*} {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset (EuclideanSpace ℝ (Fin d))}
    (e : V ≃ S) {α β : ℝ} (hβα : β ≠ α) (B : Matrix V V ℝ)
    (hinner : ∀ u v, ⟪(e u : EuclideanSpace ℝ (Fin d)), e v⟫_ℝ = B u v)
    (hB : ∀ u v, u ≠ v → B u v = if G.Adj u v then β else α) :
    Nonempty (betaGraph S β ≃g G) := by
  let iso : G ≃g betaGraph S β :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        change (betaGraph S β).Adj (e u) (e v) ↔ G.Adj u v
        rw [betaGraph_adj, hinner u v]
        constructor
        · rintro ⟨heuv, hβ⟩
          have huv : u ≠ v := fun h ↦ heuv (congrArg e h)
          rw [hB u v huv] at hβ
          by_contra hnadj
          simp only [hnadj, ↓reduceIte] at hβ
          exact hβα hβ.symm
        · intro hadj
          have huv : u ≠ v := G.ne_of_adj hadj
          refine ⟨fun h ↦ huv (e.injective h), ?_⟩
          simp only [hB u v huv, hadj, ↓reduceIte] }
  exact ⟨iso.symm⟩

end SpectralHelpers

/-! ### 2. Spherical `{0, β}`-Codes and Their Associated `β`-Graphs -/

section ZeroBetaCodes

/-- Forward spectral characterization of a nonempty spherical `{0, β}`-code (`β < 0`) via the
largest eigenvalue and eigenvalue codimension of its associated `β`-graph `betaGraph S β`. -/
theorem proposition_4_1_forward {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {β : ℝ} (hβ0 : β < 0)
    (hne : S.Nonempty) (hS : IsSphericalCode S 0 β) :
    ((betaGraph S β).adjEigenvalues ⟨0, Fintype.card_pos_iff.mpr hne.to_subtype⟩ < 1 / (-β) ∧
        S.card = codeRank S) ∨
      ((betaGraph S β).adjEigenvalues ⟨0, Fintype.card_pos_iff.mpr hne.to_subtype⟩ = 1 / (-β) ∧
        eigenvalueCodimension (betaGraph S β) (1 / (-β)) = codeRank S) := by
  have : Nonempty S := hne.to_subtype
  let G := betaGraph S β
  let lam := 1 / (-β)
  let M : Matrix S S ℝ := lam • (1 : Matrix S S ℝ) - G.adjMatrix ℝ
  have hnegβ : 0 < -β := neg_pos.mpr hβ0
  have hgram : gramMatrix S = (-β) • M :=
    gramMatrix_eq_of_isSphericalCode_zero_beta hβ0.ne hS
  have hM_eq : M = (-β)⁻¹ • gramMatrix S := by
    rw [hgram, smul_smul, inv_mul_cancel₀ hnegβ.ne', one_smul]
  have hM_psd : M.PosSemidef := by
    rw [hM_eq]
    exact (posSemidef_gramMatrix S).smul (inv_nonneg.mpr hnegβ.le)
  have hle : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ ≤ lam :=
    (posSemidef_smul_one_sub_adjMatrix_iff G lam).mp hM_psd
  have hcodim : eigenvalueCodimension G lam = codeRank S := by
    rw [eigenvalueCodimension_def, codeRank_eq_rank_gramMatrix, hgram,
      Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero hnegβ.ne')]
  rcases lt_or_eq_of_le hle with hlt | heq
  · refine Or.inl ⟨hlt, ?_⟩
    rw [← hcodim, eigenvalueCodimension_eq_card_adjEigenvalues_ne]
    have hall : ∀ i : Fin (Fintype.card S), G.adjEigenvalues i ≠ lam := fun i ↦
      ((G.adjEigenvalues_antitone (Fin.zero_le i)).trans_lt hlt).ne
    rw [Finset.filter_true_of_mem fun i _ ↦ hall i, Finset.card_univ, Fintype.card_fin,
      Fintype.card_coe]
  · exact Or.inr ⟨heq, hcodim⟩

/-- Converse spectral realization of a finite nonempty graph satisfying the largest-eigenvalue
and codimension condition (`β < 0`) as the `β`-graph of a spherical `{0, β}`-code of rank `r`. -/
theorem proposition_4_1_converse {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : β < 0)
    {r : ℕ}
    (h : (G.adjEigenvalues ⟨0, Fintype.card_pos⟩ < 1 / (-β) ∧ Fintype.card V = r) ∨
      (G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = 1 / (-β) ∧
        eigenvalueCodimension G (1 / (-β)) = r)) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin r)),
      IsSphericalCode S 0 β ∧ S.card = Fintype.card V ∧ codeRank S = r ∧
        Nonempty (betaGraph S β ≃g G) := by
  let lam := 1 / (-β)
  let M : Matrix V V ℝ := lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  let B : Matrix V V ℝ := (-β) • M
  have hnegβ : 0 < -β := neg_pos.mpr hβ0
  have hle : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ ≤ lam := by
    rcases h with ⟨hlt, _⟩ | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hM_psd : M.PosSemidef := (posSemidef_smul_one_sub_adjMatrix_iff G lam).mpr hle
  have hB_psd : B.PosSemidef := hM_psd.smul hnegβ.le
  have hMrank : M.rank = r := by
    rw [← eigenvalueCodimension_def G lam]
    rcases h with ⟨hlt, hcard⟩ | ⟨_, hcod⟩
    · rw [eigenvalueCodimension_eq_card_adjEigenvalues_ne]
      have hall : ∀ i : Fin (Fintype.card V), G.adjEigenvalues i ≠ lam := fun i ↦
        ((G.adjEigenvalues_antitone (Fin.zero_le i)).trans_lt hlt).ne
      rw [Finset.filter_true_of_mem fun i _ ↦ hall i, Finset.card_univ, Fintype.card_fin, hcard]
    · exact hcod
  have hBrank : B.rank = r := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero hnegβ.ne'),
      hMrank]
  have hdiag : ∀ v, B v v = 1 := fun v ↦ by
    simp only [B, M, lam, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte,
      G.adjMatrix_apply, G.loopless.irrefl v, smul_eq_mul, mul_one, sub_zero]
    field_simp [hβ0.ne]
  have hoff_cond : ∀ u v, u ≠ v → B u v = if G.Adj u v then β else 0 := fun u v huv ↦ by
    simp only [B, M, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, huv, ↓reduceIte,
      smul_zero, zero_sub, G.adjMatrix_apply]
    split_ifs <;> simp
  have hoff : ∀ u v, u ≠ v → B u v = 0 ∨ B u v = β := fun u v huv ↦ by
    rw [hoff_cond u v huv]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨S, e, hS_code, hS_card, hS_rank, hinner⟩ :=
    exists_isSphericalCode_of_posSemidef (d := r) (by norm_num : (0 : ℝ) < 1)
      (by linarith : β < 1) B hB_psd (le_of_eq hBrank) hdiag hoff
  refine ⟨S, hS_code, hS_card, hS_rank.trans hBrank, ?_⟩
  exact nonempty_betaGraph_iso_of_inner G e hβ0.ne B hinner hoff_cond

end ZeroBetaCodes

/-! ### 3. Spherical `{α, β}`-Codes (`0 < α`) and Their Associated `β`-Graphs -/

section PositiveAlphaCodes

/-- Forward spectral and group-inverse characterization of a nonempty spherical `{α, β}`-code
(`β < α < 1`, `0 < α`) via its associated `β`-graph `betaGraph S β`. -/
theorem theorem_4_2_forward {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {α β : ℝ} (hβα : β < α) (hα1 : α < 1) (hα0 : 0 < α)
    (hne : S.Nonempty) (hS : IsSphericalCode S α β)
    (hM : (((1 - α) / (α - β)) • (1 : Matrix S S ℝ) -
      (betaGraph S β).adjMatrix ℝ).IsHermitian) :
    let G := betaGraph S β
    let lam := (1 - α) / (α - β)
    let M := lam • (1 : Matrix S S ℝ) - G.adjMatrix ℝ
    let r := codeRank S
    (G.adjEigenvalues ⟨0, Fintype.card_pos_iff.mpr hne.to_subtype⟩ < lam ∧ S.card = r) ∨
      (G.adjEigenvalues ⟨0, Fintype.card_pos_iff.mpr hne.to_subtype⟩ = lam ∧
        1 ≤ r ∧ eigenvalueCodimension G lam = r - 1) ∨
      (hM.negInertia = 1 ∧ allOnes S ∈ Set.range M.mulVec ∧
        allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) ≤ (α - β) / (-α) ∧
        M.rank = if allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) = (α - β) / (-α)
          then r + 1 else r) := by
  have : Nonempty S := hne.to_subtype
  let G := betaGraph S β
  let lam := (1 - α) / (α - β)
  let c := α / (α - β)
  let M : Matrix S S ℝ := lam • (1 : Matrix S S ℝ) - G.adjMatrix ℝ
  let Mc : Matrix S S ℝ := M + c • Matrix.vecMulVec (allOnes S) (allOnes S)
  let r := codeRank S
  have hsub_pos : 0 < α - β := sub_pos.mpr hβα
  have hc_pos : 0 < c := div_pos hα0 hsub_pos
  have hgram : gramMatrix S = (α - β) • Mc :=
    gramMatrix_eq_of_isSphericalCode_alpha_beta hβα hS
  have hMc_eq : Mc = (α - β)⁻¹ • gramMatrix S := by
    rw [hgram, smul_smul, inv_mul_cancel₀ hsub_pos.ne', one_smul]
  have hMc_psd : Mc.PosSemidef := by
    rw [hMc_eq]
    exact (posSemidef_gramMatrix S).smul (inv_nonneg.mpr hsub_pos.le)
  have hMc : Mc.IsHermitian := isHermitian_add_smul_vecMulVec hM (allOnes S) c
  have hMc_neg0 : hMc.negInertia = 0 := (negInertia_eq_zero_iff_posSemidef hMc).mpr hMc_psd
  have hMc_rank : Mc.rank = r := by
    dsimp only [r]
    rw [codeRank_eq_rank_gramMatrix S, hgram,
      Matrix.rank_smul_of_mem_nonZeroDivisors Mc (mem_nonZeroDivisors_of_ne_zero hsub_pos.ne')]
  have hMc_pos : hMc.posInertia = r := by
    have hsum := hMc.posInertia_add_negInertia_eq_rank
    omega
  have hM_sum : hM.posInertia + hM.negInertia = M.rank :=
    hM.posInertia_add_negInertia_eq_rank
  rcases lt_trichotomy (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) lam with hlt | heq | hgt
  · refine Or.inl ⟨hlt, ?_⟩
    have hM_pd : M.PosDef := (posDef_smul_one_sub_adjMatrix_iff G lam).mpr hlt
    have hJ_psd : (c • Matrix.vecMulVec (allOnes S) (allOnes S)).PosSemidef := by
      simpa [Pi.star_def, star_trivial] using
        (Matrix.posSemidef_vecMulVec_self_star (allOnes S)).smul hc_pos.le
    have hMc_pd : Mc.PosDef := hM_pd.add_posSemidef hJ_psd
    have hdet : Mc.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Mc).mp hMc_pd.isUnit).ne_zero
    have hrank_full : Mc.rank = S.card := by
      rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_coe]
    exact hrank_full.symm.trans hMc_rank
  · have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hα1) hsub_pos
    have hcod_ge1 : 1 ≤ eigenvalueCodimension G lam :=
      one_le_eigenvalueCodimension_of_ne_zero G hlam_pos.ne'
    have hM_psd : M.PosSemidef := (posSemidef_smul_one_sub_adjMatrix_iff G lam).mpr heq.le
    have hM_neg0 : hM.negInertia = 0 := (negInertia_eq_zero_iff_posSemidef hM).mpr hM_psd
    have hj_not : allOnes S ∉ Set.range M.mulVec :=
      not_allOnes_mem_range_of_adjEigenvalues_zero_eq G heq
    have h25 := lemma_2_5_case1 hM (allOnes S) hc_pos hMc hj_not
    have hr_ge1 : 1 ≤ r := by
      rw [eigenvalueCodimension_def] at hcod_ge1
      change 1 ≤ M.rank at hcod_ge1
      omega
    refine Or.inr (Or.inl ⟨heq, hr_ge1, ?_⟩)
    change eigenvalueCodimension G lam = r - 1
    rw [eigenvalueCodimension_def]
    change M.rank = r - 1
    omega
  · refine Or.inr (Or.inr ?_)
    have hM_neg_pos : 1 ≤ hM.negInertia := by
      rw [negInertia_smul_one_sub_adjMatrix_eq_card G lam hM]
      exact Finset.card_pos.mpr ⟨⟨0, Fintype.card_pos⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
    have hj_mem : allOnes S ∈ Set.range M.mulVec := by
      by_contra hnot
      have h25 := lemma_2_5_case1 hM (allOnes S) hc_pos hMc hnot
      omega
    let x : S → ℝ := drazinInverse M *ᵥ allOnes S
    have hx : allOnes S = M *ᵥ x :=
      (hM.mulVec_drazinInverse_mulVec_of_mem_range hj_mem).symm
    have hdot_comm : x ⬝ᵥ allOnes S = allOnes S ⬝ᵥ x := dotProduct_comm x (allOnes S)
    have hcx_le : c * (x ⬝ᵥ allOnes S) ≤ -1 := by
      by_contra! hgt1
      have h25 := lemma_2_5_case2 hM (allOnes S) hc_pos hMc hx hgt1
      omega
    have hval_le : allOnes S ⬝ᵥ x ≤ (α - β) / (-α) := by
      have hmul : α * (allOnes S ⬝ᵥ x) ≤ -(α - β) := by
        have hc_eq : c * (x ⬝ᵥ allOnes S) = (α * (allOnes S ⬝ᵥ x)) / (α - β) := by
          simp only [c, hdot_comm]
          ring
        rw [hc_eq, div_le_iff₀ hsub_pos] at hcx_le
        linarith
      rw [div_neg, le_neg]
      exact (div_le_iff₀' hα0).mpr (by linarith)
    rcases lt_or_eq_of_le hcx_le with hlt1 | heq1
    · have h25 := lemma_2_5_case3 hM (allOnes S) hc_pos hMc hx hlt1
      have hM_neg1 : hM.negInertia = 1 := by omega
      have hval_ne : allOnes S ⬝ᵥ x ≠ (α - β) / (-α) := by
        intro heq_val
        have hbad : c * (x ⬝ᵥ allOnes S) = -1 := by
          rw [hdot_comm, heq_val]
          simp only [c]
          field_simp [hsub_pos.ne', hα0.ne']
        exact hlt1.ne hbad
      have hMrk : M.rank = r := by omega
      refine ⟨hM_neg1, hj_mem, hval_le, ?_⟩
      change M.rank = if allOnes S ⬝ᵥ x = (α - β) / (-α) then r + 1 else r
      split_ifs with hif
      · exact absurd hif hval_ne
      · exact hMrk
    · have h25 := lemma_2_5_case4 hM (allOnes S) hc_pos hMc hx heq1
      have hM_neg1 : hM.negInertia = 1 := by omega
      have hval_eq : allOnes S ⬝ᵥ x = (α - β) / (-α) := by
        have hmul : α * (allOnes S ⬝ᵥ x) = -(α - β) := by
          have hc_eq : c * (x ⬝ᵥ allOnes S) = (α * (allOnes S ⬝ᵥ x)) / (α - β) := by
            simp only [c, hdot_comm]
            ring
          rw [hc_eq, div_eq_iff hsub_pos.ne'] at heq1
          linarith
        exact (eq_div_iff (neg_ne_zero.mpr hα0.ne')).mpr (by linarith)
      have hMrk : M.rank = r + 1 := by omega
      refine ⟨hM_neg1, hj_mem, hval_le, ?_⟩
      change M.rank = if allOnes S ⬝ᵥ x = (α - β) / (-α) then r + 1 else r
      simp only [hval_eq, ↓reduceIte, hMrk]

/-- Converse spectral and group-inverse realization of a finite nonempty graph satisfying any of
the three regimes as the `β`-graph of a spherical `{α, β}`-code (`β < α < 1`, `0 < α`) of
rank `r`. -/
theorem theorem_4_2_converse {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α β : ℝ}
    (hβα : β < α) (hα1 : α < 1) (hα0 : 0 < α) {r : ℕ}
    (hM : (((1 - α) / (α - β)) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).IsHermitian)
    (h : let lam := (1 - α) / (α - β)
      let M := lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
      (G.adjEigenvalues ⟨0, Fintype.card_pos⟩ < lam ∧ Fintype.card V = r) ∨
        (G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = lam ∧ eigenvalueCodimension G lam = r - 1) ∨
        (hM.negInertia = 1 ∧ allOnes V ∈ Set.range M.mulVec ∧
          allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V) ≤ (α - β) / (-α) ∧
          M.rank = if allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V) = (α - β) / (-α)
            then r + 1 else r)) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin r)),
      IsSphericalCode S α β ∧ S.card = Fintype.card V ∧ codeRank S = r ∧
        Nonempty (betaGraph S β ≃g G) := by
  let lam := (1 - α) / (α - β)
  let c := α / (α - β)
  let M : Matrix V V ℝ := lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  let Mc : Matrix V V ℝ := M + c • Matrix.vecMulVec (allOnes V) (allOnes V)
  let B : Matrix V V ℝ := (α - β) • Mc
  have hsub_pos : 0 < α - β := sub_pos.mpr hβα
  have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hα1) hsub_pos
  have hc_pos : 0 < c := div_pos hα0 hsub_pos
  have hMc : Mc.IsHermitian := isHermitian_add_smul_vecMulVec hM (allOnes V) c
  have hM_sum : hM.posInertia + hM.negInertia = M.rank :=
    hM.posInertia_add_negInertia_eq_rank
  have hMc_sum : hMc.posInertia + hMc.negInertia = Mc.rank :=
    hMc.posInertia_add_negInertia_eq_rank
  have hMc_psd_rank : Mc.PosSemidef ∧ Mc.rank = r := by
    rcases h with ⟨hlt, hcard⟩ | ⟨heq, hcod⟩ | ⟨hneg1, hj_mem, hdot_le, hrk⟩
    · have hM_pd : M.PosDef := (posDef_smul_one_sub_adjMatrix_iff G lam).mpr hlt
      have hJ_psd : (c • Matrix.vecMulVec (allOnes V) (allOnes V)).PosSemidef := by
        simpa [Pi.star_def, star_trivial] using
          (Matrix.posSemidef_vecMulVec_self_star (allOnes V)).smul hc_pos.le
      have hMc_pd : Mc.PosDef := hM_pd.add_posSemidef hJ_psd
      have hdet : Mc.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Mc).mp hMc_pd.isUnit).ne_zero
      exact ⟨hMc_pd.posSemidef, (Matrix.rank_of_det_ne_zero hdet).trans hcard⟩
    · have hM_psd : M.PosSemidef := (posSemidef_smul_one_sub_adjMatrix_iff G lam).mpr heq.le
      have hM_neg0 : hM.negInertia = 0 := (negInertia_eq_zero_iff_posSemidef hM).mpr hM_psd
      have hj_not : allOnes V ∉ Set.range M.mulVec :=
        not_allOnes_mem_range_of_adjEigenvalues_zero_eq G heq
      have h25 := lemma_2_5_case1 hM (allOnes V) hc_pos hMc hj_not
      have hMc_psd : Mc.PosSemidef :=
        (negInertia_eq_zero_iff_posSemidef hMc).mp (h25.2.trans hM_neg0)
      have hcod_ge1 : 1 ≤ eigenvalueCodimension G lam :=
        one_le_eigenvalueCodimension_of_ne_zero G hlam_pos.ne'
      change eigenvalueCodimension G lam = r - 1 at hcod
      have hr_ge2 : 2 ≤ r := by omega
      rw [eigenvalueCodimension_def] at hcod
      change M.rank = r - 1 at hcod
      refine ⟨hMc_psd, ?_⟩
      omega
    · let x : V → ℝ := drazinInverse M *ᵥ allOnes V
      have hx : allOnes V = M *ᵥ x :=
        (hM.mulVec_drazinInverse_mulVec_of_mem_range hj_mem).symm
      have hdot_comm : x ⬝ᵥ allOnes V = allOnes V ⬝ᵥ x := dotProduct_comm x (allOnes V)
      rcases lt_or_eq_of_le hdot_le with hdot_lt | hdot_eq
      · have hcx_lt : c * (x ⬝ᵥ allOnes V) < -1 := by
          have hmul : α * (allOnes V ⬝ᵥ x) < -(α - β) := by
            have := mul_lt_mul_of_pos_left hdot_lt hα0
            rwa [show α * ((α - β) / (-α)) = -(α - β) by field_simp [hα0.ne']] at this
          rw [hdot_comm]
          simp only [c]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hsub_pos]
          linarith
        have h25 := lemma_2_5_case3 hM (allOnes V) hc_pos hMc hx hcx_lt
        have hMc_neg0 : hMc.negInertia = 0 := by omega
        have hMc_psd : Mc.PosSemidef := (negInertia_eq_zero_iff_posSemidef hMc).mp hMc_neg0
        change M.rank = if allOnes V ⬝ᵥ x = (α - β) / (-α) then r + 1 else r at hrk
        have hrk' : M.rank = r := by
          split_ifs at hrk with hif
          · exact absurd hif hdot_lt.ne
          · exact hrk
        refine ⟨hMc_psd, ?_⟩
        omega
      · have hcx_eq : c * (x ⬝ᵥ allOnes V) = -1 := by
          rw [hdot_comm, hdot_eq]
          simp only [c]
          field_simp [hsub_pos.ne', hα0.ne']
        have h25 := lemma_2_5_case4 hM (allOnes V) hc_pos hMc hx hcx_eq
        have hMc_neg0 : hMc.negInertia = 0 := by omega
        have hMc_psd : Mc.PosSemidef := (negInertia_eq_zero_iff_posSemidef hMc).mp hMc_neg0
        change M.rank = if allOnes V ⬝ᵥ x = (α - β) / (-α) then r + 1 else r at hrk
        have hrk' : M.rank = r + 1 := by
          split_ifs at hrk with hif
          · exact hrk
          · exact absurd hdot_eq hif
        refine ⟨hMc_psd, ?_⟩
        omega
  have hB_psd : B.PosSemidef := hMc_psd_rank.1.smul hsub_pos.le
  have hBrank : B.rank = r := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors Mc (mem_nonZeroDivisors_of_ne_zero hsub_pos.ne'),
      hMc_psd_rank.2]
  have hdiag : ∀ v, B v v = 1 := fun v ↦ by
    simp only [B, Mc, M, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      ↓reduceIte, Matrix.vecMulVec_apply, allOnes_apply, mul_one, smul_eq_mul,
      G.adjMatrix_apply, G.loopless.irrefl v, lam, c]
    field_simp [hsub_pos.ne']
    ring
  have hoff_cond : ∀ u v, u ≠ v → B u v = if G.Adj u v then β else α := fun u v huv ↦ by
    simp only [B, Mc, M, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      huv, ↓reduceIte, Matrix.vecMulVec_apply, allOnes_apply, mul_one,
      smul_eq_mul, G.adjMatrix_apply, c]
    split_ifs <;> field_simp [hsub_pos.ne'] <;> ring
  have hoff : ∀ u v, u ≠ v → B u v = α ∨ B u v = β := fun u v huv ↦ by
    rw [hoff_cond u v huv]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨S, e, hS_code, hS_card, hS_rank, hinner⟩ :=
    exists_isSphericalCode_of_posSemidef (d := r) hα1 (by linarith : β < 1) B hB_psd
      (le_of_eq hBrank) hdiag hoff
  refine ⟨S, hS_code, hS_card, hS_rank.trans hBrank, ?_⟩
  exact nonempty_betaGraph_iso_of_inner G e hβα.ne B hinner hoff_cond

end PositiveAlphaCodes

/-! ### 4. Spectral, Main-Eigenvalue, and `{1}`-Inverse Characterizations -/

section Remarks

/-- For any finite nonempty simple graph `G` and `lam ≥ 0`, the shifted matrix
`lam • 1 - G.adjMatrix ℝ` has negative inertia equal to `1` if and only if `G` has at least two
vertices and `G.adjEigenvalues 1 ≤ lam < G.adjEigenvalues 0`. -/
theorem remark_2_negInertia_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 ≤ lam)
    (hM : (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).IsHermitian) :
    hM.negInertia = 1 ↔
      ∃ h2 : 2 ≤ Fintype.card V,
        lam < G.adjEigenvalues ⟨0, Fintype.card_pos⟩ ∧ G.adjEigenvalues ⟨1, h2⟩ ≤ lam := by
  rw [negInertia_smul_one_sub_adjMatrix_eq_card G lam hM]
  constructor
  · intro hcard
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
    have hi₀_lt : lam < G.adjEigenvalues i₀ := by
      have hm : i₀ ∈ Finset.univ.filter fun i : Fin (Fintype.card V) ↦
          lam < G.adjEigenvalues i := by
        rw [hi₀]
        exact Finset.mem_singleton_self i₀
      exact (Finset.mem_filter.mp hm).2
    have h2 : 2 ≤ Fintype.card V := by
      by_contra hlt
      have hcard1 : Fintype.card V = 1 := by
        have := Fintype.card_pos (α := V)
        omega
      have hi₀_0 : i₀ = ⟨0, Fintype.card_pos⟩ := Fin.ext (by have := i₀.2; omega)
      have hsum := G.sum_adjEigenvalues_eq_zero
      have hsingle : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i =
          G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
        refine Finset.sum_eq_single (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V))
          (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
        exact absurd (Fin.ext (by have := j.2; omega)) hj
      rw [hsingle] at hsum
      rw [hi₀_0, hsum] at hi₀_lt
      linarith
    have h0_gt : lam < G.adjEigenvalues ⟨0, Fintype.card_pos⟩ :=
      hi₀_lt.trans_le (G.adjEigenvalues_antitone (Fin.zero_le i₀))
    have h0_mem : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) ∈ ({i₀} : Finset _) := by
      rw [← hi₀, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h0_gt⟩
    have hi₀_eq : i₀ = ⟨0, Fintype.card_pos⟩ := (Finset.mem_singleton.mp h0_mem).symm
    have h1_le : G.adjEigenvalues ⟨1, h2⟩ ≤ lam := by
      by_contra! h1_gt
      have h1_mem : (⟨1, h2⟩ : Fin (Fintype.card V)) ∈ ({i₀} : Finset _) := by
        rw [← hi₀, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, h1_gt⟩
      have h1_eq : (⟨1, h2⟩ : Fin (Fintype.card V)) = ⟨0, Fintype.card_pos⟩ := by
        rw [← hi₀_eq]
        exact Finset.mem_singleton.mp h1_mem
      have hval := congrArg Fin.val h1_eq
      simp at hval
    exact ⟨h2, h0_gt, h1_le⟩
  · rintro ⟨h2, h0_gt, h1_le⟩
    have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ lam < G.adjEigenvalues i) =
        {⟨0, Fintype.card_pos⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi
        by_contra hne
        have h1i : (⟨1, h2⟩ : Fin (Fintype.card V)) ≤ i :=
          Fin.le_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0))
        have := (G.adjEigenvalues_antitone h1i).trans h1_le
        linarith
      · rintro rfl
        exact h0_gt
    rw [hfilt, Finset.card_singleton]

/-- The all-ones vector `allOnes V` lies in the column space of `lam • 1 - G.adjMatrix ℝ` if
and only if `lam` is not a main eigenvalue of `G`. -/
theorem remark_2_nonMain {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    allOnes V ∈ Set.range (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).mulVec ↔
      ¬ G.IsMainEigenvalue lam := by
  let M : Matrix V V ℝ := lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  have hM : M.IsHermitian := isHermitian_smul_one_sub_adjMatrix G lam
  have hker_iff : ∀ x : V → ℝ, M *ᵥ x = 0 ↔ G.adjMatrix ℝ *ᵥ x = lam • x := fun x ↦ by
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    exact eq_comm
  have hdot_iff : ∀ x : V → ℝ, x ⬝ᵥ allOnes V = ∑ v : V, x v := fun x ↦ by
    simp [dotProduct, allOnes_apply]
  rw [SimpleGraph.isMainEigenvalue_iff]
  push Not
  constructor
  · rintro ⟨z, hz⟩ x hx
    rw [← hdot_iff x]
    have hMx : M *ᵥ x = 0 := (hker_iff x).mpr hx
    calc x ⬝ᵥ allOnes V
        = x ⬝ᵥ (M *ᵥ z) := by rw [hz]
      _ = (x ᵥ* M) ⬝ᵥ z := by rw [dotProduct_mulVec]
      _ = (M *ᵥ x) ⬝ᵥ z := by rw [← Matrix.mulVec_transpose, hM.isSymm]
      _ = 0 := by rw [hMx, zero_dotProduct]
  · intro h_orth
    let b := hM.eigenvectorBasis
    have hMb : ∀ i : V, M *ᵥ (b i).ofLp = (hM.eigenvalues i) • (b i).ofLp :=
      fun i ↦ hM.mulVec_eigenvectorBasis i
    let jE : EuclideanSpace ℝ V := WithLp.toLp 2 (allOnes V)
    have hcoeff0 : ∀ i : V, hM.eigenvalues i = 0 → (b.repr jE).ofLp i = 0 := by
      intro i hi0
      have hMi : M *ᵥ (b i).ofLp = 0 := by rw [hMb i, hi0, zero_smul]
      have hsum0 : ∑ v : V, (b i).ofLp v = 0 := h_orth (b i).ofLp ((hker_iff _).mp hMi)
      rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simpa [jE, allOnes_apply] using hsum0
    let zE : EuclideanSpace ℝ V :=
      ∑ i : V, ((hM.eigenvalues i)⁻¹ * (b.repr jE).ofLp i) • b i
    refine ⟨zE.ofLp, ?_⟩
    have hMzE : M *ᵥ zE.ofLp = jE.ofLp := by
      dsimp only [zE]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
      have hterm : ∀ i : V,
          ((hM.eigenvalues i)⁻¹ * (b.repr jE).ofLp i) • (M *ᵥ (b i).ofLp) =
            ((b.repr jE).ofLp i) • (b i).ofLp := fun i ↦ by
        rw [hMb i, smul_smul]
        by_cases hi0 : hM.eigenvalues i = 0
        · simp [hcoeff0 i hi0]
        · rw [mul_assoc, mul_comm ((b.repr jE).ofLp i) (hM.eigenvalues i), ← mul_assoc,
            inv_mul_cancel₀ hi0, one_mul]
      simp_rw [hterm]
      have hrepr := congrArg WithLp.ofLp (b.sum_repr jE)
      simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul] using hrepr
    exact hMzE

/-- For a real symmetric matrix `M` with `allOnes V ∈ Set.range M.mulVec`, the quadratic form
`allOnes V ⬝ᵥ (N *ᵥ allOnes V)` is independent of the choice of `{1}`-inverse `N` of `M` and
coincides with `allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V)`. -/
theorem remark_2_innerInverse {V : Type*} [Fintype V] [DecidableEq V]
    {M N : Matrix V V ℝ} (hM : M.IsHermitian)
    (hj : allOnes V ∈ Set.range M.mulVec) (hN : IsInnerInverse M N) :
    allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V) = allOnes V ⬝ᵥ (N *ᵥ allOnes V) := by
  obtain ⟨x, hx⟩ := hj
  have h1 : M *ᵥ (drazinInverse M *ᵥ allOnes V) = allOnes V :=
    hM.mulVec_drazinInverse_mulVec_of_mem_range ⟨x, hx⟩
  have h2 : M *ᵥ (N *ᵥ allOnes V) = allOnes V := hN.exists_mulVec_eq_iff.mp ⟨x, hx⟩
  calc allOnes V ⬝ᵥ (drazinInverse M *ᵥ allOnes V)
      = (M *ᵥ x) ⬝ᵥ (drazinInverse M *ᵥ allOnes V) := by rw [hx]
    _ = (x ᵥ* M) ⬝ᵥ (drazinInverse M *ᵥ allOnes V) := by
        rw [← Matrix.mulVec_transpose, hM.isSymm]
    _ = x ⬝ᵥ (M *ᵥ (drazinInverse M *ᵥ allOnes V)) := (dotProduct_mulVec x M _).symm
    _ = x ⬝ᵥ (M *ᵥ (N *ᵥ allOnes V)) := by rw [h1, h2]
    _ = (x ᵥ* M) ⬝ᵥ (N *ᵥ allOnes V) := dotProduct_mulVec x M _
    _ = (M *ᵥ x) ⬝ᵥ (N *ᵥ allOnes V) := by rw [← Matrix.mulVec_transpose, hM.isSymm]
    _ = allOnes V ⬝ᵥ (N *ᵥ allOnes V) := by rw [hx]

end Remarks

/-! ### 5. Non-Vacuity Witnesses on Canonical Spherical Codes -/

section Witnesses

/-- Non-vacuity witness for spherical `{0, β}`-codes: the regular octahedron `{±e₀, ±e₁, ±e₂}`
satisfies the spectral dichotomy for `β = -1`. -/
theorem octahedron_betaGraph_spectral_property :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 3))) (hne : S.Nonempty),
      S.card = 6 ∧ codeRank S = 3 ∧ IsSphericalCode S 0 (-1) ∧
      ((SimpleGraph.adjEigenvalues (betaGraph S (-1))
          ⟨0, Fintype.card_pos_iff.mpr hne.to_subtype⟩ < 1 / (-(-1 : ℝ)) ∧
          S.card = codeRank S) ∨
        (SimpleGraph.adjEigenvalues (betaGraph S (-1))
          ⟨0, Fintype.card_pos_iff.mpr hne.to_subtype⟩ = 1 / (-(-1 : ℝ)) ∧
          eigenvalueCodimension (betaGraph S (-1)) (1 / (-(-1 : ℝ))) = codeRank S)) := by
  obtain ⟨S, hcard, hrank, hcode, -⟩ := exists_octahedron_sphericalCode
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨S, hne, hcard, hrank, hcode,
    proposition_4_1_forward (by norm_num) hne hcode⟩

/-- Non-vacuity witness for spherical `{α, β}`-codes (`0 < α`): the regular pentagon
realizes the hypotheses and three-regime spectral classification. -/
theorem pentagon_betaGraph_spectral_property :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (α β : ℝ) (hne : S.Nonempty),
      -1 ≤ β ∧ β < α ∧ α < 1 ∧ 0 < α ∧ S.card = 5 ∧ codeRank S = 2 ∧ IsSphericalCode S α β ∧
      ∀ hM : (((1 - α) / (α - β)) • (1 : Matrix S S ℝ) -
        (betaGraph S β).adjMatrix ℝ).IsHermitian,
      let G := betaGraph S β
      let lam := (1 - α) / (α - β)
      let M := lam • (1 : Matrix S S ℝ) - G.adjMatrix ℝ
      let r := codeRank S
      (G.adjEigenvalues ⟨0, Fintype.card_pos_iff.mpr hne.to_subtype⟩ < lam ∧ S.card = r) ∨
        (G.adjEigenvalues ⟨0, Fintype.card_pos_iff.mpr hne.to_subtype⟩ = lam ∧
          1 ≤ r ∧ eigenvalueCodimension G lam = r - 1) ∨
        (hM.negInertia = 1 ∧ allOnes S ∈ Set.range M.mulVec ∧
          allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) ≤ (α - β) / (-α) ∧
          M.rank = if allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) = (α - β) / (-α)
            then r + 1 else r) := by
  obtain ⟨S, α, β, hβ1, hβ0, hα0, hα1, hcard, hrank, hcode, -⟩ := exists_pentagon_sphericalCode
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨S, α, β, hne, hβ1, hβ0.trans hα0, hα1, hα0, hcard, hrank, hcode,
    fun hM ↦ theorem_4_2_forward (hβ0.trans hα0) hα1 hα0 hne hcode hM⟩

end Witnesses

end Papers.arxiv_2402_11787
