module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.Basic

import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Unified Matrix, Spectrum, Associated Graph, and Reconstruction

Formalizes the remainder of Section 3 of R. Vishnupriya and R. Rajkumar,
"New matrices for spectral hypergraph theory, I" (`arXiv:2411.07214v1`):

- **Unified matrix** `unifiedMatrix R H` over any semiring `R`, its entrywise evaluation lemmas,
  symmetry (`unifiedMatrix_transpose`, `isSymm_unifiedMatrix`, `isHermitian_unifiedMatrix_real`),
  vanishing diagonal and trace for loopless hypergraphs, ring-homomorphism functoriality, and
  induced-subhypergraph principal submatrix property (`unifiedMatrix_induce_eq_submatrix`).
- **Unified characteristic polynomial and spectrum**: `unifiedCharpoly`, `unifiedCharpolyCoeff`,
  monicity, degree `eIndex H`, coefficient expansions, real eigenvalues `unifiedEigenvalues`,
  multiset spectrum `unifiedSpectrum`, trace and trace-squared eigenvalue formulas, and unified
  spectral radius `unifiedSpectralRadius`.
- **Associated graph and simple-graph specialization**: `assocGraph`, equality with `unifiedMatrix`
  for simple hypergraphs, graph isomorphism `assocGraphOfSimpleGraphIso`, equality of unified and
  graph spectra for `ofSimpleGraph G`, and hypergraph reconstruction
  `verts_eq_and_edgeMult_eq_of_unifiedMatrix_eq`.

All results are proved in Lean with standard axioms.

## Main declarations

- `unifiedMatrix`, `unifiedMatrix_def`, `unifiedMatrix_apply`, `unifiedMatrix_transpose`,
  `isHermitian_unifiedMatrix_real`, `unifiedMatrix_induce_eq_submatrix`.
- `unifiedCharpoly`, `unifiedCharpolyCoeff`, `unifiedCharpoly_eq_X_pow_add_sum`,
  `unifiedEigenvalues`, `unifiedSpectrum`, `roots_unifiedCharpoly_eq_unifiedSpectrum`,
  `sum_unifiedEigenvalues_eq_trace`, `sum_sq_unifiedEigenvalues_eq_trace_sq`,
  `unifiedSpectralRadius`.
- `assocGraph`, `adjMatrix_assocGraph_eq_unifiedMatrix`, `assocGraphOfSimpleGraphIso`,
  `unifiedCharpoly_ofSimpleGraph`, `unifiedSpectrum_ofSimpleGraph`,
  `verts_eq_and_edgeMult_eq_of_unifiedMatrix_eq`.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 3 (`\label{sec3}`,
  lines 142--179).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Polynomial BigOperators Matrix

namespace Papers.arxiv_2411_07214

section Section3B

variable {V E : Type*}

/-- The unified matrix $\mathbf{U}(H)$ of a multi-hypergraph `H` over any semiring `R`, indexed by
`unifiedIndex H`: diagonal entry at a singleton `{v}` equals `edgeMult H {v}`, off-diagonal
entry at disjoint `(S, S')` equals `edgeMult H (S ∪ S')`, and all other entries are `0`. -/
noncomputable def unifiedMatrix (R : Type*) [Semiring R] (H : MultiHypergraph V E) :
    Matrix (unifiedIndex H) (unifiedIndex H) R :=
  @Matrix.of (unifiedIndex H) (unifiedIndex H) R fun S S' ↦
    @ite _ (S = S') (Classical.decEq (unifiedIndex H) _ _)
      (if #S.1 = 1 then (edgeMult H S.1 : R) else 0)
      (@ite _ (Disjoint S.1 S'.1) (Classical.dec _)
        (@edgeMult V E H (@Max.max (Finset V) (@Finset.instMax _ (Classical.decEq V)) S.1 S'.1) :
          R) 0)

/-- Definitional unfolding of `unifiedMatrix`. -/
lemma unifiedMatrix_def (R : Type*) [Semiring R] (H : MultiHypergraph V E) :
    unifiedMatrix R H =
      @Matrix.of (unifiedIndex H) (unifiedIndex H) R fun S S' ↦
        @ite _ (S = S') (Classical.decEq (unifiedIndex H) _ _)
          (if #S.1 = 1 then (edgeMult H S.1 : R) else 0)
          (@ite _ (Disjoint S.1 S'.1) (Classical.dec _)
            (@edgeMult V E H
              (@Max.max (Finset V) (@Finset.instMax _ (Classical.decEq V)) S.1 S'.1) : R) 0) :=
  rfl

/-- Entrywise evaluation of `unifiedMatrix`. -/
lemma unifiedMatrix_apply (R : Type*) [Semiring R] (H : MultiHypergraph V E)
    (S S' : unifiedIndex H) :
    unifiedMatrix R H S S' =
      @ite _ (S = S') (Classical.decEq (unifiedIndex H) _ _)
        (if #S.1 = 1 then (edgeMult H S.1 : R) else 0)
        (@ite _ (Disjoint S.1 S'.1) (Classical.dec _)
          (@edgeMult V E H
            (@Max.max (Finset V) (@Finset.instMax _ (Classical.decEq V)) S.1 S'.1) : R) 0) := rfl

/-- Diagonal entry of `unifiedMatrix` at a singleton index `{v}` equals `edgeMult H {v}`. -/
@[simp, grind =]
lemma unifiedMatrix_apply_diag_singleton (R : Type*) [Semiring R] (H : MultiHypergraph V E)
    (v : V) (hv : v ∈ H.verts) :
    unifiedMatrix R H (singletonIndex H v hv) (singletonIndex H v hv) =
      (edgeMult H {v} : R) := by
  classical
  rw [unifiedMatrix_apply, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  simp

/-- Diagonal entry of `unifiedMatrix` at a part `S` with `2 ≤ #S.1` equals `0`. -/
lemma unifiedMatrix_apply_diag_of_two_le_card (R : Type*) [Semiring R] (H : MultiHypergraph V E)
    {S : unifiedIndex H} (hcard : 2 ≤ #S.1) :
    unifiedMatrix R H S S = 0 := by
  classical
  rw [unifiedMatrix_apply, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  exact ite_eq_right_iff.mpr fun h1 ↦ by omega

/-- Every diagonal entry of `unifiedMatrix` vanishes when `H` is loopless. -/
@[simp, grind =]
lemma unifiedMatrix_apply_diag_of_isLoopless (R : Type*) [Semiring R] {H : MultiHypergraph V E}
    (hH : IsLoopless H) (S : unifiedIndex H) :
    unifiedMatrix R H S S = 0 := by
  classical
  rw [unifiedMatrix_apply, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  split_ifs with h1
  · suffices edgeMult H S.1 = 0 by simp [this]
    apply edgeMult_eq_zero_of_notMem_distinctEdges
    intro hmem
    rcases mem_distinctEdges_iff.mp hmem with ⟨e, he, hinc⟩
    have := hH he
    rw [hinc, h1] at this
    omega
  · rfl

/-- Off-diagonal entry of `unifiedMatrix` at disjoint `S.1, S'.1` equals `edgeMult H (S.1 ∪ S'.1)`.
-/
@[simp, grind =]
lemma unifiedMatrix_apply_of_disjoint (R : Type*) [Semiring R] (H : MultiHypergraph V E)
    {S S' : unifiedIndex H} (hdisj : Disjoint S.1 S'.1) :
    unifiedMatrix R H S S' =
      let _ := Classical.decEq V
      (edgeMult H (S.1 ∪ S'.1) : R) := by
  classical
  have hne : S ≠ S' := fun h ↦ by
    rw [h] at hdisj
    have hempty := (Finset.disjoint_self_iff_empty S'.1).mp hdisj
    exact (nonempty_of_mem_unifiedIndex S'.2).ne_empty hempty
  rw [unifiedMatrix_apply, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    Subsingleton.elim (Classical.decEq V) inferInstance,
    Subsingleton.elim (Classical.dec (Disjoint S.1 S'.1)) inferInstance,
    ite_eq_right_iff.mpr fun h ↦ (hne h).elim, ite_eq_left_iff.mpr fun h ↦ (h hdisj).elim]

/-- Entry of `unifiedMatrix` at distinct non-disjoint parts vanishes. -/
lemma unifiedMatrix_apply_of_ne_of_not_disjoint (R : Type*) [Semiring R]
    (H : MultiHypergraph V E) {S S' : unifiedIndex H} (hne : S ≠ S')
    (hnd : ¬ Disjoint S.1 S'.1) :
    unifiedMatrix R H S S' = 0 := by
  classical
  rw [unifiedMatrix_apply, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    Subsingleton.elim (Classical.dec (Disjoint S.1 S'.1)) inferInstance,
    ite_eq_right_iff.mpr fun h ↦ (hne h).elim, ite_eq_right_iff.mpr fun h ↦ (hnd h).elim]

/-- `unifiedMatrix R H` is symmetric (`(unifiedMatrix R H)ᵀ = unifiedMatrix R H`). -/
@[simp, grind =]
theorem unifiedMatrix_transpose (R : Type*) [Semiring R] (H : MultiHypergraph V E) :
    (unifiedMatrix R H)ᵀ = unifiedMatrix R H := by
  classical
  ext S S'
  rw [Matrix.transpose_apply, unifiedMatrix_apply, unifiedMatrix_apply,
    Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    Subsingleton.elim (Classical.decEq V) inferInstance,
    Subsingleton.elim (Classical.dec (Disjoint S'.1 S.1)) inferInstance,
    Subsingleton.elim (Classical.dec (Disjoint S.1 S'.1)) inferInstance]
  by_cases h : S = S'
  · subst h; simp
  · have h' : S' ≠ S := fun h1 ↦ h h1.symm
    rw [ite_eq_right_iff.mpr fun h1 ↦ (h' h1).elim,
      ite_eq_right_iff.mpr fun h1 ↦ (h h1).elim]
    by_cases hd : Disjoint S.1 S'.1
    · rw [ite_eq_left_iff.mpr fun h1 ↦ (h1 hd.symm).elim,
        ite_eq_left_iff.mpr fun h1 ↦ (h1 hd).elim]
      congr 2
      exact Finset.union_comm S'.1 S.1
    · rw [ite_eq_right_iff.mpr fun h1 ↦ (hd h1.symm).elim,
        ite_eq_right_iff.mpr fun h1 ↦ (hd h1).elim]

/-- Symmetry predicate `(unifiedMatrix R H).IsSymm`. -/
lemma isSymm_unifiedMatrix (R : Type*) [Semiring R] (H : MultiHypergraph V E) :
    (unifiedMatrix R H).IsSymm :=
  unifiedMatrix_transpose R H

/-- Over `ℝ`, `unifiedMatrix ℝ H` is Hermitian. -/
theorem isHermitian_unifiedMatrix_real (H : MultiHypergraph V E) :
    (unifiedMatrix ℝ H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, unifiedMatrix_transpose]

/-- If `H` is loopless, then `trace (unifiedMatrix R H) = 0`. -/
@[simp, grind =]
theorem trace_unifiedMatrix_of_isLoopless (R : Type*) [Semiring R] {H : MultiHypergraph V E}
    (hH : IsLoopless H) : (unifiedMatrix R H).trace = 0 := by
  classical
  rw [Matrix.trace]
  exact Finset.sum_eq_zero fun S _ ↦ unifiedMatrix_apply_diag_of_isLoopless R hH S

/-- Mapping `unifiedMatrix R H` along a ring homomorphism `f : R →+* S` gives `unifiedMatrix S H`.
-/
@[simp, grind =]
theorem map_unifiedMatrix {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (H : MultiHypergraph V E) :
    (unifiedMatrix R H).map f = unifiedMatrix S H := by
  classical
  ext i j
  rw [Matrix.map_apply, unifiedMatrix_apply, unifiedMatrix_apply,
    Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    Subsingleton.elim (Classical.decEq V) inferInstance,
    Subsingleton.elim (Classical.dec (Disjoint i.1 j.1)) inferInstance]
  split_ifs <;> simp

/-- For an induced subhypergraph `H.induce T`, `unifiedMatrix R (H.induce T)` equals the
principal submatrix `(unifiedMatrix R H).submatrix (induceIndexEmb H T) (induceIndexEmb H T)`. -/
theorem unifiedMatrix_induce_eq_submatrix (R : Type*) [Semiring R] (H : MultiHypergraph V E)
    (T : Finset V) :
    unifiedMatrix R (H.induce T) =
      (unifiedMatrix R H).submatrix (induceIndexEmb H T) (induceIndexEmb H T) := by
  classical
  have hmult : ∀ A : Finset V, A ⊆ T → edgeMult (H.induce T) A = edgeMult H A := by
    intro A hAT
    rw [edgeMult_def, edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance,
      Subsingleton.elim (Classical.decPred _) inferInstance]
    refine Finset.card_bij (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h) (fun e he ↦ ?_)
    · rcases Finset.mem_filter.mp he with ⟨heT, hinc⟩
      rw [MultiHypergraph.induce_inc_of_mem heT] at hinc
      exact Finset.mem_filter.mpr ⟨(MultiHypergraph.mem_induce_edges_iff.mp heT).1, hinc⟩
    · rcases Finset.mem_filter.mp he with ⟨heH, hinc⟩
      have heT : e ∈ (H.induce T).edges :=
        MultiHypergraph.mem_induce_edges_iff.mpr ⟨heH, hinc ▸ hAT⟩
      refine ⟨e, Finset.mem_filter.mpr ⟨heT, ?_⟩, rfl⟩
      rw [MultiHypergraph.induce_inc_of_mem heT, hinc]
  ext A B
  rw [Matrix.submatrix_apply, unifiedMatrix_apply, unifiedMatrix_apply,
    Subsingleton.elim (Classical.decEq (unifiedIndex (H.induce T))) inferInstance,
    Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    Subsingleton.elim (Classical.decEq V) inferInstance,
    Subsingleton.elim (Classical.dec (Disjoint A.1 B.1)) inferInstance]
  have hAT : A.1 ⊆ T := fun x hx ↦
    (MultiHypergraph.mem_induce_verts_iff.mp (subset_verts_of_mem_unifiedIndex A.2 hx)).2
  have hBT : B.1 ⊆ T := fun x hx ↦
    (MultiHypergraph.mem_induce_verts_iff.mp (subset_verts_of_mem_unifiedIndex B.2 hx)).2
  have heq_iff : A = B ↔ induceIndexEmb H T A = induceIndexEmb H T B :=
    ⟨fun h ↦ by rw [h], fun h ↦ (induceIndexEmb H T).injective h⟩
  by_cases hAB : A = B
  · have hAB' : induceIndexEmb H T A = induceIndexEmb H T B := heq_iff.mp hAB
    rw [ite_eq_left_iff.mpr fun h ↦ (h hAB).elim, ite_eq_left_iff.mpr fun h ↦ (h hAB').elim]
    have hcard : #A.1 = #(induceIndexEmb H T A).1 := rfl
    rw [← hcard]
    by_cases h1 : #A.1 = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      change (edgeMult (H.induce T) A.1 : R) = (edgeMult H A.1 : R)
      rw [hmult A.1 hAT]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
  · have hAB' : induceIndexEmb H T A ≠ induceIndexEmb H T B := fun h ↦ hAB (heq_iff.mpr h)
    rw [ite_eq_right_iff.mpr fun h ↦ (hAB h).elim, ite_eq_right_iff.mpr fun h ↦ (hAB' h).elim]
    have hdj : Disjoint A.1 B.1 ↔ Disjoint (induceIndexEmb H T A).1 (induceIndexEmb H T B).1 :=
      Iff.rfl
    by_cases hdisj : Disjoint A.1 B.1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hdisj).elim,
        Subsingleton.elim (Classical.dec (Disjoint (induceIndexEmb H T A).1
          (induceIndexEmb H T B).1)) inferInstance,
        ite_eq_left_iff.mpr fun h ↦ (h (hdj.mp hdisj)).elim]
      change (edgeMult (H.induce T) (A.1 ∪ B.1) : R) = (edgeMult H (A.1 ∪ B.1) : R)
      rw [hmult (A.1 ∪ B.1) (Finset.union_subset hAT hBT)]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hdisj h).elim,
        Subsingleton.elim (Classical.dec (Disjoint (induceIndexEmb H T A).1
          (induceIndexEmb H T B).1)) inferInstance,
        ite_eq_right_iff.mpr fun h ↦ (hdisj (hdj.mpr h)).elim]

/-- The unified characteristic polynomial $\det(X I - \mathbf{U}(H))$ over a commutative ring `R`.
-/
noncomputable def unifiedCharpoly (R : Type*) [CommRing R] (H : MultiHypergraph V E) : R[X] :=
  let _ := Classical.decEq (unifiedIndex H)
  (unifiedMatrix R H).charpoly

/-- Definitional unfolding of `unifiedCharpoly`. -/
lemma unifiedCharpoly_def (R : Type*) [CommRing R] (H : MultiHypergraph V E) :
    unifiedCharpoly R H =
      let _ := Classical.decEq (unifiedIndex H)
      (unifiedMatrix R H).charpoly := rfl

/-- The `t`-th coefficient of the reversed unified characteristic polynomial
`det (1 - X U(H))` (matching $c_t$ in $P_{\mathbf{U}(H)}(x) = x^k + c_1 x^{k-1} + \dots + c_k$).
-/
noncomputable def unifiedCharpolyCoeff (R : Type*) [CommRing R] (H : MultiHypergraph V E)
    (t : ℕ) : R :=
  let _ := Classical.decEq (unifiedIndex H)
  (unifiedMatrix R H).charpolyRev.coeff t

/-- Definitional unfolding of `unifiedCharpolyCoeff`. -/
lemma unifiedCharpolyCoeff_def (R : Type*) [CommRing R] (H : MultiHypergraph V E) (t : ℕ) :
    unifiedCharpolyCoeff R H t =
      let _ := Classical.decEq (unifiedIndex H)
      (unifiedMatrix R H).charpolyRev.coeff t := rfl

/-- `unifiedCharpoly R H` is monic. -/
theorem unifiedCharpoly_monic (R : Type*) [CommRing R] (H : MultiHypergraph V E) :
    (unifiedCharpoly R H).Monic := by
  classical
  rw [unifiedCharpoly_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
  exact Matrix.charpoly_monic _

/-- Over any nontrivial commutative ring `R`, the natural degree of `unifiedCharpoly R H` is
`eIndex H`. -/
@[simp, grind =]
theorem natDegree_unifiedCharpoly (R : Type*) [CommRing R] [Nontrivial R]
    (H : MultiHypergraph V E) :
    (unifiedCharpoly R H).natDegree = eIndex H := by
  classical
  rw [unifiedCharpoly_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_coe, eIndex_def]

/-- `unifiedCharpolyCoeff R H 0 = 1`. -/
@[simp, grind =]
theorem unifiedCharpolyCoeff_zero (R : Type*) [CommRing R] (H : MultiHypergraph V E) :
    unifiedCharpolyCoeff R H 0 = 1 := by
  classical
  rw [unifiedCharpolyCoeff_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    Matrix.coeff_charpolyRev_zero]

/-- For `t ≤ eIndex H`, `unifiedCharpolyCoeff R H t` equals
`(unifiedCharpoly R H).coeff (eIndex H - t)`. -/
theorem unifiedCharpolyCoeff_eq_coeff_sub (R : Type*) [CommRing R] (H : MultiHypergraph V E)
    {t : ℕ} (ht : t ≤ eIndex H) :
    unifiedCharpolyCoeff R H t = (unifiedCharpoly R H).coeff (eIndex H - t) := by
  classical
  rw [unifiedCharpolyCoeff_def, unifiedCharpoly_def,
    Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    Matrix.coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum]
  have hcard : Fintype.card (unifiedIndex H) = eIndex H := by
    rw [Fintype.card_coe, eIndex_def]
  rw [← hcard, Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum _
    (by omega)]

/-- For `eIndex H < t`, `unifiedCharpolyCoeff R H t = 0`. -/
theorem unifiedCharpolyCoeff_eq_zero_of_lt (R : Type*) [CommRing R] (H : MultiHypergraph V E)
    {t : ℕ} (ht : eIndex H < t) : unifiedCharpolyCoeff R H t = 0 := by
  classical
  rw [unifiedCharpolyCoeff_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
  apply Matrix.coeff_charpolyRev_eq_zero
  simpa [eIndex_def] using ht

/-- `unifiedCharpolyCoeff R H t = (-1) ^ t * (unifiedMatrix R H).principalMinorSum t`. -/
theorem unifiedCharpolyCoeff_eq_neg_one_pow_mul_principalMinorSum (R : Type*) [CommRing R]
    (H : MultiHypergraph V E) (t : ℕ) :
    unifiedCharpolyCoeff R H t =
      (-1) ^ t * @Matrix.principalMinorSum (unifiedIndex H) R _
        (Classical.decEq _) _ (unifiedMatrix R H) t := by
  classical
  rw [unifiedCharpolyCoeff_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    Matrix.coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum]

/-- Expansion of `unifiedCharpoly R H` in powers of `X` with coefficients `unifiedCharpolyCoeff`.
-/
theorem unifiedCharpoly_eq_X_pow_add_sum (R : Type*) [CommRing R] (H : MultiHypergraph V E) :
    unifiedCharpoly R H =
      Polynomial.X ^ eIndex H +
        ∑ t ∈ Finset.Ico 1 (eIndex H + 1),
          Polynomial.C (unifiedCharpolyCoeff R H t) * Polynomial.X ^ (eIndex H - t) := by
  nontriviality R
  ext n
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n ≤ eIndex H
  · rcases eq_or_lt_of_le hn with rfl | hlt
    · have hc : (unifiedCharpoly R H).coeff (eIndex H) = 1 := by
        rw [← natDegree_unifiedCharpoly R H]
        exact (unifiedCharpoly_monic R H).leadingCoeff
      rw [hc, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, eq_comm]
      have h0 : ∑ x ∈ Finset.Ico 1 (eIndex H + 1),
          (if eIndex H = eIndex H - x then unifiedCharpolyCoeff R H x else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx1 : 1 ≤ x := (Finset.mem_Ico.mp hx).1
          have hxle : x ≤ eIndex H := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hx).2
          have hpos : 0 < eIndex H := lt_of_lt_of_le Nat.zero_lt_one (hx1.trans hxle)
          exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [h0, add_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ hlt.ne h |>.elim, zero_add]
      set t := eIndex H - n
      have ht_mem : t ∈ Finset.Ico 1 (eIndex H + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single t]
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
          unifiedCharpolyCoeff_eq_coeff_sub R H (by omega), show eIndex H - t = n by omega]
      · intro x hx hxt
        have hxle : x ≤ eIndex H := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hx).2
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      · intro hnot; exact (hnot ht_mem).elim
  · have hgt : (unifiedCharpoly R H).natDegree < n := by
      rw [natDegree_unifiedCharpoly]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, ite_eq_right_iff.mpr (by omega), zero_add,
      eq_comm]
    exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

/-- The nonincreasing tuple of real unified eigenvalues $\lambda_1(H) \ge \dots \ge \lambda_k(H)$
indexed by `Fin (eIndex H)`. -/
noncomputable def unifiedEigenvalues (H : MultiHypergraph V E) : Fin (eIndex H) → ℝ :=
  let _ := Classical.decEq (unifiedIndex H)
  (isHermitian_unifiedMatrix_real H).eigenvalues₀ ∘
    finCongr (Fintype.card_coe (unifiedIndex H)).symm

/-- Definitional unfolding of `unifiedEigenvalues`. -/
lemma unifiedEigenvalues_def (H : MultiHypergraph V E) :
    unifiedEigenvalues H =
      let _ := Classical.decEq (unifiedIndex H)
      (isHermitian_unifiedMatrix_real H).eigenvalues₀ ∘
        finCongr (Fintype.card_coe (unifiedIndex H)).symm := rfl

/-- `unifiedEigenvalues H` is antitone (nonincreasing). -/
theorem unifiedEigenvalues_antitone (H : MultiHypergraph V E) :
    Antitone (unifiedEigenvalues H) := fun _ _ hij ↦ by
  classical
  rw [unifiedEigenvalues_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
  exact (isHermitian_unifiedMatrix_real H).eigenvalues₀_antitone hij

/-- The multiset $\sigma(\mathbf{U}(H))$ of unified eigenvalues of `H`, counted with multiplicity.
-/
noncomputable def unifiedSpectrum (H : MultiHypergraph V E) : Multiset ℝ :=
  Multiset.map (unifiedEigenvalues H) Finset.univ.val

/-- Definitional unfolding of `unifiedSpectrum`. -/
lemma unifiedSpectrum_def (H : MultiHypergraph V E) :
    unifiedSpectrum H = Multiset.map (unifiedEigenvalues H) Finset.univ.val := rfl

/-- The cardinality of `unifiedSpectrum H` equals `eIndex H`. -/
@[simp, grind =]
theorem card_unifiedSpectrum (H : MultiHypergraph V E) :
    Multiset.card (unifiedSpectrum H) = eIndex H := by
  simp [unifiedSpectrum_def]

/-- The multiset of roots of `unifiedCharpoly ℝ H` coincides with `unifiedSpectrum H`. -/
theorem roots_unifiedCharpoly_eq_unifiedSpectrum (H : MultiHypergraph V E) :
    (unifiedCharpoly ℝ H).roots = unifiedSpectrum H := by
  classical
  rw [unifiedCharpoly_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    (isHermitian_unifiedMatrix_real H).roots_charpoly_eq_eigenvalues₀, unifiedSpectrum_def]
  have heq :
      Multiset.map (RCLike.ofReal ∘ (isHermitian_unifiedMatrix_real H).eigenvalues₀)
          Finset.univ.val =
        Multiset.map (isHermitian_unifiedMatrix_real H).eigenvalues₀ Finset.univ.val := by
    simp
  rw [heq, unifiedEigenvalues_def,
    Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
  let e : Fin (eIndex H) ≃ Fin (Fintype.card (unifiedIndex H)) :=
    finCongr (Fintype.card_coe (unifiedIndex H)).symm
  have huniv : Finset.univ.val.map e = Finset.univ.val := by
    change (Finset.univ.map e.toEmbedding).val = Finset.univ.val
    rw [Finset.map_univ_equiv]
  rw [← huniv, Multiset.map_map]
  rfl

/-- Sum of all unified eigenvalues of `H` equals `trace (unifiedMatrix ℝ H)`. -/
theorem sum_unifiedEigenvalues_eq_trace (H : MultiHypergraph V E) :
    ∑ i : Fin (eIndex H), unifiedEigenvalues H i = (unifiedMatrix ℝ H).trace := by
  classical
  rw [(isHermitian_unifiedMatrix_real H).trace_eq_sum_eigenvalues]
  have h1 :
      ∑ i : Fin (eIndex H), unifiedEigenvalues H i =
        ∑ j : Fin (Fintype.card (unifiedIndex H)),
          (isHermitian_unifiedMatrix_real H).eigenvalues₀ j := by
    rw [unifiedEigenvalues_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
    exact Fintype.sum_equiv (finCongr (Fintype.card_coe (unifiedIndex H)).symm) _ _ fun _ ↦ rfl
  rw [h1]
  have h2 :
      ∑ v : unifiedIndex H, (isHermitian_unifiedMatrix_real H).eigenvalues v =
        ∑ j : Fin (Fintype.card (unifiedIndex H)),
          (isHermitian_unifiedMatrix_real H).eigenvalues₀ j :=
    Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl
  rw [← h2]
  simp

/-- For a loopless hypergraph `H`, the sum of all unified eigenvalues is `0`. -/
@[simp, grind =]
theorem sum_unifiedEigenvalues_eq_zero_of_isLoopless {H : MultiHypergraph V E}
    (hH : IsLoopless H) :
    ∑ i : Fin (eIndex H), unifiedEigenvalues H i = 0 := by
  rw [sum_unifiedEigenvalues_eq_trace, trace_unifiedMatrix_of_isLoopless ℝ hH]

/-- Sum of squares of unified eigenvalues equals `trace ((unifiedMatrix ℝ H) ^ 2)`. -/
theorem sum_sq_unifiedEigenvalues_eq_trace_sq (H : MultiHypergraph V E) :
    let _ := Classical.decEq (unifiedIndex H)
    ∑ i : Fin (eIndex H), (unifiedEigenvalues H i) ^ 2 = ((unifiedMatrix ℝ H) ^ 2).trace := by
  classical
  intro _
  rw [(isHermitian_unifiedMatrix_real H).trace_pow_eq_sum_eigenvalues_pow 2]
  have h1 :
      ∑ i : Fin (eIndex H), (unifiedEigenvalues H i) ^ 2 =
        ∑ j : Fin (Fintype.card (unifiedIndex H)),
          ((isHermitian_unifiedMatrix_real H).eigenvalues₀ j) ^ 2 := by
    rw [unifiedEigenvalues_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
    exact Fintype.sum_equiv (finCongr (Fintype.card_coe (unifiedIndex H)).symm) _ _ fun _ ↦ rfl
  rw [h1]
  have h2 := Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun v ↦ ((isHermitian_unifiedMatrix_real H).eigenvalues v) ^ 2)
    (fun j ↦ ((isHermitian_unifiedMatrix_real H).eigenvalues₀ j) ^ 2)
    fun _ ↦ rfl
  simpa using h2.symm

/-- The unified spectral radius $\lambda_1(H)$ of a hypergraph `H` with nonempty vertex set. -/
noncomputable def unifiedSpectralRadius (H : MultiHypergraph V E) (hV : H.verts.Nonempty) : ℝ :=
  unifiedEigenvalues H ⟨0, eIndex_pos hV⟩

/-- Definitional unfolding of `unifiedSpectralRadius`. -/
lemma unifiedSpectralRadius_def (H : MultiHypergraph V E) (hV : H.verts.Nonempty) :
    unifiedSpectralRadius H hV = unifiedEigenvalues H ⟨0, eIndex_pos hV⟩ := rfl

/-- The associated simple graph $G_H$ on vertex set `unifiedIndex H`, in which `S` and `S'` are
adjacent iff `PartAdj H S.1 S'.1`. -/
def assocGraph (H : MultiHypergraph V E) : SimpleGraph (unifiedIndex H) where
  Adj S S' := PartAdj H S.1 S'.1
  symm := ⟨fun _ _ h ↦ PartAdj.symm h⟩
  loopless := ⟨fun _ h ↦ not_partAdj_self h⟩

/-- Characterization of adjacency in `assocGraph H`. -/
@[simp, grind =]
lemma assocGraph_adj_iff (H : MultiHypergraph V E) (S S' : unifiedIndex H) :
    (assocGraph H).Adj S S' ↔ PartAdj H S.1 S'.1 := Iff.rfl

/-- For a simple hypergraph `H`, the adjacency matrix of `assocGraph H` equals `unifiedMatrix R H`.
-/
theorem adjMatrix_assocGraph_eq_unifiedMatrix (R : Type*) [Semiring R] {H : MultiHypergraph V E}
    (hH : IsSimple H) [DecidableRel (assocGraph H).Adj] :
    (assocGraph H).adjMatrix R = unifiedMatrix R H := by
  classical
  ext S S'
  rw [SimpleGraph.adjMatrix_apply]
  have hadj : (assocGraph H).Adj S S' ↔
      let _ := Classical.decEq V
      S.1 ∈ unifiedIndex H ∧ S'.1 ∈ unifiedIndex H ∧ Disjoint S.1 S'.1 ∧
        1 ≤ edgeMult H (S.1 ∪ S'.1) := by
    rw [assocGraph_adj_iff, partAdj_iff]
  by_cases hSS' : S = S'
  · subst hSS'
    have hn : ¬ (assocGraph H).Adj S S := fun h ↦ not_partAdj_self h
    rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim, unifiedMatrix_apply_diag_of_isLoopless R hH.1]
  · by_cases hdisj : Disjoint S.1 S'.1
    · rw [unifiedMatrix_apply_of_disjoint R H hdisj,
        Subsingleton.elim (Classical.decEq V) inferInstance]
      change (if (assocGraph H).Adj S S' then (1 : R) else 0) = (edgeMult H (S.1 ∪ S'.1) : R)
      have hle : edgeMult H (S.1 ∪ S'.1) ≤ 1 :=
        hasNoMultipleEdges_iff_edgeMult_le_one.mp hH.2 (S.1 ∪ S'.1)
      by_cases hm : 1 ≤ edgeMult H (S.1 ∪ S'.1)
      · have hm1 : edgeMult H (S.1 ∪ S'.1) = 1 := by omega
        have ha : (assocGraph H).Adj S S' := by
          rw [hadj, Subsingleton.elim (Classical.decEq V) inferInstance]
          exact ⟨S.2, S'.2, hdisj, hm⟩
        rw [hm1, Nat.cast_one, ite_eq_left_iff.mpr fun h ↦ (h ha).elim]
      · have hm0 : edgeMult H (S.1 ∪ S'.1) = 0 := by omega
        have hna : ¬ (assocGraph H).Adj S S' := fun h ↦ by
          rw [hadj, Subsingleton.elim (Classical.decEq V) inferInstance] at h
          exact hm h.2.2.2
        rw [hm0, Nat.cast_zero, ite_eq_right_iff.mpr fun h ↦ (hna h).elim]
    · have hna : ¬ (assocGraph H).Adj S S' := fun h ↦ by
        rw [hadj] at h
        exact hdisj h.2.2.1
      rw [unifiedMatrix_apply_of_ne_of_not_disjoint R H hSS' hdisj,
        ite_eq_right_iff.mpr fun h ↦ (hna h).elim]

/-- For a simple hypergraph `H`, the characteristic polynomial of `assocGraph H` equals
`unifiedCharpoly R H`. -/
theorem charpoly_assocGraph_eq_unifiedCharpoly (R : Type*) [CommRing R] {H : MultiHypergraph V E}
    (hH : IsSimple H) [DecidableRel (assocGraph H).Adj] :
    let _ := Classical.decEq (unifiedIndex H)
    ((assocGraph H).adjMatrix R).charpoly = unifiedCharpoly R H := by
  classical
  intro _
  rw [adjMatrix_assocGraph_eq_unifiedMatrix R hH, unifiedCharpoly_def,
    Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]

/-- For a simple hypergraph `H`, the adjacency eigenvalues of `assocGraph H` agree with
`unifiedEigenvalues H` up to `finCongr`. -/
theorem adjEigenvalues_assocGraph_eq_unifiedEigenvalues {H : MultiHypergraph V E} (hH : IsSimple H)
    [DecidableEq (unifiedIndex H)] [DecidableRel (assocGraph H).Adj] :
    (assocGraph H).adjEigenvalues ∘ finCongr (Fintype.card_coe (unifiedIndex H)).symm =
      unifiedEigenvalues H := by
  classical
  have hchar : ((assocGraph H).adjMatrix ℝ).charpoly = (unifiedMatrix ℝ H).charpoly := by
    have h := charpoly_assocGraph_eq_unifiedCharpoly ℝ hH
    rw [unifiedCharpoly_def,
      Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance] at h
    exact h
  have hsort := congrArg (fun p : ℝ[X] ↦ (p.roots.map RCLike.re).sort (· ≥ ·)) hchar
  rw [(assocGraph H).isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
    (isHermitian_unifiedMatrix_real H).sort_roots_charpoly_eq_eigenvalues₀] at hsort
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hsort
  have hi : i.val < Fintype.card (unifiedIndex H) := by
    rw [Fintype.card_coe]
    exact i.isLt
  simp only [List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq] at hget
  change (assocGraph H).adjEigenvalues (finCongr (Fintype.card_coe (unifiedIndex H)).symm i) =
    unifiedEigenvalues H i
  rw [SimpleGraph.adjEigenvalues_def, unifiedEigenvalues_def,
    Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
  exact hget

/-- For a finite simple graph `G`, `unifiedIndex (ofSimpleGraph G)` consists strictly of singleton
vertex sets. -/
lemma unifiedIndex_ofSimpleGraph [Fintype V] (G : SimpleGraph V) :
    unifiedIndex (ofSimpleGraph G) =
      @Finset.image V (Finset V) (Classical.decEq _) (fun v ↦ ({v} : Finset V)) Finset.univ := by
  classical
  rw [Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]
  ext S
  rw [mem_unifiedIndex_iff, Finset.mem_image]
  constructor
  · rintro (⟨v, _, rfl⟩ | ⟨e, he, hSne, hSsub⟩)
    · exact ⟨v, Finset.mem_univ v, rfl⟩
    · have heG : e ∈ G.edgeSet := (mem_edges_ofSimpleGraph_iff G e).mp he
      rw [inc_ofSimpleGraph_of_mem heG,
        Subsingleton.elim (Classical.decEq V) inferInstance] at hSsub
      have hc2 : #(@Sym2.toFinset V inferInstance e) = 2 :=
        Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet heG)
      have hlt : #S < 2 := hc2 ▸ Finset.card_lt_card hSsub
      have hpos : 0 < #S := Finset.card_pos.mpr hSne
      have h1 : #S = 1 := by omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨v, Finset.mem_univ v, rfl⟩
  · rintro ⟨v, _, rfl⟩
    exact Or.inl ⟨v, Finset.mem_univ v, rfl⟩

/-- Explicit graph isomorphism `assocGraph (ofSimpleGraph G) ≃g G`. -/
noncomputable def assocGraphOfSimpleGraphIso [Fintype V] (G : SimpleGraph V) :
    assocGraph (ofSimpleGraph G) ≃g G where
  toEquiv :=
    { toFun := fun S ↦ by
        classical
        have hmem : S.1 ∈ (Finset.univ : Finset V).image (fun v ↦ ({v} : Finset V)) := by
          simpa [unifiedIndex_ofSimpleGraph] using S.2
        exact Classical.choose (Finset.mem_image.mp hmem)
      invFun := fun v ↦ singletonIndex (ofSimpleGraph G) v (Finset.mem_univ v)
      left_inv := fun S ↦ by
        classical
        have hmem : S.1 ∈ (Finset.univ : Finset V).image (fun v ↦ ({v} : Finset V)) := by
          simpa [unifiedIndex_ofSimpleGraph] using S.2
        have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
        exact Subtype.ext hspec.2
      right_inv := fun v ↦ by
        classical
        have hmem : ({v} : Finset V) ∈
            (Finset.univ : Finset V).image (fun u ↦ ({u} : Finset V)) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ v)
        have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
        exact Finset.singleton_injective hspec.2 }
  map_rel_iff' {S S'} := by
    classical
    set u := Classical.choose (Finset.mem_image.mp
      (by simpa [unifiedIndex_ofSimpleGraph] using S.2 :
        S.1 ∈ (Finset.univ : Finset V).image (fun v ↦ ({v} : Finset V))))
    set w := Classical.choose (Finset.mem_image.mp
      (by simpa [unifiedIndex_ofSimpleGraph] using S'.2 :
        S'.1 ∈ (Finset.univ : Finset V).image (fun v ↦ ({v} : Finset V))))
    have hspecS : ({u} : Finset V) = S.1 :=
      (Classical.choose_spec (Finset.mem_image.mp
        (by simpa [unifiedIndex_ofSimpleGraph] using S.2 :
          S.1 ∈ (Finset.univ : Finset V).image (fun v ↦ ({v} : Finset V))))).2
    have hspecS' : ({w} : Finset V) = S'.1 :=
      (Classical.choose_spec (Finset.mem_image.mp
        (by simpa [unifiedIndex_ofSimpleGraph] using S'.2 :
          S'.1 ∈ (Finset.univ : Finset V).image (fun v ↦ ({v} : Finset V))))).2
    change G.Adj u w ↔ (assocGraph (ofSimpleGraph G)).Adj S S'
    rw [assocGraph_adj_iff, partAdj_iff, Subsingleton.elim (Classical.decEq V) inferInstance,
      ← hspecS, ← hspecS', iff_comm]
    constructor
    · rintro ⟨_, _, hdisj, hm⟩
      have huw : u ≠ w := Finset.disjoint_singleton.mp hdisj
      have hmpos : 0 < edgeMult (ofSimpleGraph G) ({u} ∪ {w}) := by omega
      obtain ⟨e, he, hinc⟩ :=
        mem_distinctEdges_iff.mp (mem_distinctEdges_iff_edgeMult_pos.mpr hmpos)
      have heG : e ∈ G.edgeSet := (mem_edges_ofSimpleGraph_iff G e).mp he
      rw [inc_ofSimpleGraph_of_mem heG, Subsingleton.elim (Classical.decEq V) inferInstance] at hinc
      have hu_in : u ∈ e := Sym2.mem_toFinset.mp
        (hinc ▸ Finset.mem_union_left _ (Finset.mem_singleton_self u))
      have hw_in : w ∈ e := Sym2.mem_toFinset.mp
        (hinc ▸ Finset.mem_union_right _ (Finset.mem_singleton_self w))
      have he_eq : e = s(u, w) := (Sym2.mem_and_mem_iff huw).mp ⟨hu_in, hw_in⟩
      rwa [he_eq] at heG
    · intro hadj
      have huw : u ≠ w := G.ne_of_adj hadj
      refine ⟨hspecS ▸ S.2, hspecS' ▸ S'.2, Finset.disjoint_singleton.mpr huw, ?_⟩
      apply Nat.succ_le_of_lt
      rw [← mem_distinctEdges_iff_edgeMult_pos, mem_distinctEdges_iff]
      refine ⟨s(u, w), (mem_edges_ofSimpleGraph_iff G _).mpr hadj, ?_⟩
      rw [inc_ofSimpleGraph_of_mem hadj, Subsingleton.elim (Classical.decEq V) inferInstance,
        Sym2.toFinset_mk_eq]
      rfl

/-- For a finite simple graph `G`, `unifiedCharpoly R (ofSimpleGraph G)` equals
`(G.adjMatrix R).charpoly`. -/
theorem unifiedCharpoly_ofSimpleGraph (R : Type*) [CommRing R] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    unifiedCharpoly R (ofSimpleGraph G) =
      let _ := Classical.decEq V
      (G.adjMatrix R).charpoly := by
  classical
  have h1 := charpoly_assocGraph_eq_unifiedCharpoly R (isSimple_ofSimpleGraph G)
  rw [unifiedCharpoly_def,
    Subsingleton.elim (Classical.decEq (unifiedIndex (ofSimpleGraph G))) inferInstance] at h1 ⊢
  rw [← h1]
  exact (assocGraphOfSimpleGraphIso G).charpoly_adjMatrix_eq R

/-- For a finite simple graph `G`, `unifiedSpectrum (ofSimpleGraph G)` equals the multiset of
adjacency eigenvalues of `G`. -/
theorem unifiedSpectrum_ofSimpleGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    unifiedSpectrum (ofSimpleGraph G) =
      let _ := Classical.decEq V
      Multiset.map G.adjEigenvalues Finset.univ.val := by
  classical
  rw [← roots_unifiedCharpoly_eq_unifiedSpectrum, unifiedCharpoly_ofSimpleGraph ℝ G,
    Subsingleton.elim (Classical.decEq V) inferInstance,
    SimpleGraph.roots_charpoly_adjMatrix_real]

/-- **Reconstruction from the unified matrix and its index set**: if two hypergraphs `H₁, H₂` with
nonempty edges have the same unified index set `I(H₁) = I(H₂)` and equal `unifiedMatrix ℝ` entries
along that equality, then `H₁.verts = H₂.verts`, `edgeMult H₁ S = edgeMult H₂ S` for all
`S : Finset V`, and `distinctEdges H₁ = distinctEdges H₂`. -/
theorem verts_eq_and_edgeMult_eq_of_unifiedMatrix_eq {H₁ H₂ : MultiHypergraph V E}
    (hH₁ : HasNonemptyEdges H₁) (hH₂ : HasNonemptyEdges H₂)
    (hI : unifiedIndex H₁ = unifiedIndex H₂)
    (hU : ∀ (S S' : unifiedIndex H₁),
      unifiedMatrix ℝ H₁ S S' = unifiedMatrix ℝ H₂ ⟨S.1, hI ▸ S.2⟩ ⟨S'.1, hI ▸ S'.2⟩) :
    H₁.verts = H₂.verts ∧
      (∀ S : Finset V, edgeMult H₁ S = edgeMult H₂ S) ∧
      distinctEdges H₁ = distinctEdges H₂ := by
  classical
  have hverts : H₁.verts = H₂.verts := by
    ext v
    rw [← singleton_mem_unifiedIndex_iff (H := H₁), ← singleton_mem_unifiedIndex_iff (H := H₂), hI]
  have hmult : ∀ S : Finset V, edgeMult H₁ S = edgeMult H₂ S := by
    intro S
    by_cases hS : S.Nonempty
    · by_cases h1 : #S = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        by_cases hv : v ∈ H₁.verts
        · have hv₂ : v ∈ H₂.verts := hverts ▸ hv
          have hdiag := hU (singletonIndex H₁ v hv) (singletonIndex H₁ v hv)
          rw [unifiedMatrix_apply_diag_singleton] at hdiag
          have hdiag₂ : unifiedMatrix ℝ H₂
              ⟨(singletonIndex H₁ v hv).1, hI ▸ (singletonIndex H₁ v hv).2⟩
              ⟨(singletonIndex H₁ v hv).1, hI ▸ (singletonIndex H₁ v hv).2⟩ =
              (edgeMult H₂ {v} : ℝ) :=
            unifiedMatrix_apply_diag_singleton ℝ H₂ v hv₂
          rw [hdiag₂] at hdiag
          exact Nat.cast_injective hdiag
        · have hv₂ : v ∉ H₂.verts := hverts ▸ hv
          have hz₁ : edgeMult H₁ {v} = 0 := edgeMult_eq_zero_of_notMem_distinctEdges fun h ↦ by
            rcases mem_distinctEdges_iff.mp h with ⟨e, he, hinc⟩
            exact hv (H₁.inc_subset_verts he (hinc ▸ Finset.mem_singleton_self v))
          have hz₂ : edgeMult H₂ {v} = 0 := edgeMult_eq_zero_of_notMem_distinctEdges fun h ↦ by
            rcases mem_distinctEdges_iff.mp h with ⟨e, he, hinc⟩
            exact hv₂ (H₂.inc_subset_verts he (hinc ▸ Finset.mem_singleton_self v))
          exact hz₁.trans hz₂.symm
      · have h2 : 2 ≤ #S := by
          have := Finset.card_pos.mpr hS
          omega
        have hpart : ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S := by
          obtain ⟨a, ha⟩ := hS
          refine ⟨{a}, S.erase a, Finset.singleton_nonempty a, ?_, ?_, ?_⟩
          · rw [← Finset.card_pos, Finset.card_erase_of_mem ha]
            omega
          · exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase a S)
          · exact Finset.insert_erase ha
        rcases hpart with ⟨A, B, hAne, hBne, hdisj, hunion⟩
        have h_one : ∀ (K : MultiHypergraph V E),
            0 < edgeMult K S → A ∈ unifiedIndex K ∧ B ∈ unifiedIndex K := by
          intro K hm
          rcases mem_distinctEdges_iff.mp (mem_distinctEdges_iff_edgeMult_pos.mpr hm) with
            ⟨e, he, hinc⟩
          have hAsub : A ⊂ K.inc e := by
            rw [hinc, ← hunion, Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_union_left, fun heq ↦ ?_⟩
            obtain ⟨b, hb⟩ := hBne
            have hb' : b ∈ A ∪ B := Finset.subset_union_right hb
            have hbA : b ∈ A := by rw [← heq] at hb'; exact hb'
            exact Finset.disjoint_right.mp hdisj hb hbA
          have hBsub : B ⊂ K.inc e := by
            rw [hinc, ← hunion, Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_union_right, fun heq ↦ ?_⟩
            obtain ⟨a, ha⟩ := hAne
            have ha' : a ∈ A ∪ B := Finset.subset_union_left ha
            have haB : a ∈ B := by rw [← heq] at ha'; exact ha'
            exact Finset.disjoint_left.mp hdisj ha haB
          exact ⟨mem_unifiedIndex_iff.mpr (Or.inr ⟨e, he, hAne, hAsub⟩),
            mem_unifiedIndex_iff.mpr (Or.inr ⟨e, he, hBne, hBsub⟩)⟩
        by_cases hA1 : A ∈ unifiedIndex H₁ <;> by_cases hB1 : B ∈ unifiedIndex H₁
        · have hoff := hU ⟨A, hA1⟩ ⟨B, hB1⟩
          rw [unifiedMatrix_apply_of_disjoint ℝ H₁ hdisj,
            unifiedMatrix_apply_of_disjoint ℝ H₂ hdisj] at hoff
          have h1 : (let _ := Classical.decEq V; (edgeMult H₁ (A ∪ B) : ℝ)) =
              (edgeMult H₁ S : ℝ) := by
            rw [Subsingleton.elim (Classical.decEq V) inferInstance]
            simp [hunion]
          have h2 : (let _ := Classical.decEq V; (edgeMult H₂ (A ∪ B) : ℝ)) =
              (edgeMult H₂ S : ℝ) := by
            rw [Subsingleton.elim (Classical.decEq V) inferInstance]
            simp [hunion]
          exact Nat.cast_injective (h1.symm.trans (hoff.trans h2))
        · have hz₁ : edgeMult H₁ S = 0 := by
            by_contra hnz
            exact hB1 (h_one H₁ (Nat.pos_of_ne_zero hnz)).2
          have hz₂ : edgeMult H₂ S = 0 := by
            by_contra hnz
            exact hB1 (hI ▸ (h_one H₂ (Nat.pos_of_ne_zero hnz)).2)
          exact hz₁.trans hz₂.symm
        · have hz₁ : edgeMult H₁ S = 0 := by
            by_contra hnz
            exact hA1 (h_one H₁ (Nat.pos_of_ne_zero hnz)).1
          have hz₂ : edgeMult H₂ S = 0 := by
            by_contra hnz
            exact hA1 (hI ▸ (h_one H₂ (Nat.pos_of_ne_zero hnz)).1)
          exact hz₁.trans hz₂.symm
        · have hz₁ : edgeMult H₁ S = 0 := by
            by_contra hnz
            exact hA1 (h_one H₁ (Nat.pos_of_ne_zero hnz)).1
          have hz₂ : edgeMult H₂ S = 0 := by
            by_contra hnz
            exact hA1 (hI ▸ (h_one H₂ (Nat.pos_of_ne_zero hnz)).1)
          exact hz₁.trans hz₂.symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      have hz₁ : edgeMult H₁ ∅ = 0 := edgeMult_eq_zero_of_notMem_distinctEdges fun h ↦ by
        rcases mem_distinctEdges_iff.mp h with ⟨e, he, hinc⟩
        exact (hH₁ he).ne_empty hinc
      have hz₂ : edgeMult H₂ ∅ = 0 := edgeMult_eq_zero_of_notMem_distinctEdges fun h ↦ by
        rcases mem_distinctEdges_iff.mp h with ⟨e, he, hinc⟩
        exact (hH₂ he).ne_empty hinc
      exact hz₁.trans hz₂.symm
  have hdist : distinctEdges H₁ = distinctEdges H₂ := by
    ext S
    rw [mem_distinctEdges_iff_edgeMult_pos, mem_distinctEdges_iff_edgeMult_pos, hmult S]
  exact ⟨hverts, hmult, hdist⟩

end Section3B

end Papers.arxiv_2411_07214
