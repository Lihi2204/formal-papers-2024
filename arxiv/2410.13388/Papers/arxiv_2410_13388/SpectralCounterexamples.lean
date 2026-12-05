module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Ravi Srivastava, "A graph
   product and its Application", arXiv:2410.13388, https://arxiv.org/abs/2410.13388. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13388.Spectra

/-!
# Spectral Counterexamples for Unqualified Graph Product Statements

This module formalizes in Lean with standard axioms concrete counterexamples to the four
unqualified source statements in Subsections 3.2 and 3.3 of Bishal Sonar and Ravi Srivastava,
*A graph product and its Application* (`arXiv:2410.13388`):

1. **Unqualified $L$-cospectrality (Part 1 of the unlabelled corollary after `\label{C1}`)**:
   non-regular $L$-cospectral graphs on $6$ vertices (`lapCounterG₁`, `lapCounterG₂`) and
   non-regular $A$-cospectral graphs ($K_{1,4}$, $C_4 \sqcup K_1$) whose left products with
   $\overline{K_2}$ are not $L$-cospectral.
2. **Laplacian-eigenvalue typo in `\label{Th4}`**:
   $K_3 \circledast K_1$ disproves substituting `lapEigenvalues` for `signlessLapEigenvalues` in
   the signless Laplacian characteristic polynomial formula.
3. **Corona-Laplacian typo in the first corollary of Subsection 3.3**:
   for $n_2 = 1$, $Q(K_3 \circledast K_1)$ and $L(K_3 \circ K_1)$ have unequal characteristic
   polynomials ($\det = 4 \ne 0$).
4. **Unqualified $Q$-cospectrality (Part 1 of the second corollary of Subsection 3.3)**:
   the non-regular $Q$-cospectral pair $K_{1,3}$ (`signlessCounterG₁`) and $K_3 \sqcup K_1$
   (`signlessCounterG₂`) on $4$ vertices whose left products with $\overline{K_2}$ are not
   $Q$-cospectral.

## Main declarations

- `Papers.arxiv_2410_13388.lapCounterG₁`, `Papers.arxiv_2410_13388.lapCounterG₂`,
  `Papers.arxiv_2410_13388.exists_nonregular_lapCospectral_not_areLapCospectral_graphProd`,
  `Papers.arxiv_2410_13388.not_areLapCospectral_graphProd_completeBipartite_one_four`.
- `Papers.arxiv_2410_13388.not_charpoly_signlessLapMatrix_graphProd_with_lapEigenvalues`.
- `Papers.arxiv_2410_13388.not_charpoly_signlessLapMatrix_eq_lapMatrix_corona`.
- `Papers.arxiv_2410_13388.signlessCounterG₁`, `Papers.arxiv_2410_13388.signlessCounterG₂`,
  `Papers.arxiv_2410_13388.exists_nonregular_signlessLapCospectral_not_graphProd`.

## Source correspondence

Documents sharpness counterexamples for `main.tex` Subsections 3.2
and 3.3 (lines 180--224):
- Lines 180--183 (`areLapCospectral_graphProd_left` regularity sharpness):
  `exists_nonregular_lapCospectral_not_areLapCospectral_graphProd`,
  `not_areLapCospectral_graphProd_completeBipartite_one_four`.
- Line 191 (`\label{Th4}` "Laplacian eigenvalues" slip):
  `not_charpoly_signlessLapMatrix_graphProd_with_lapEigenvalues`.
- Lines 211--216 (first corollary of Subsection 3.3 "Laplacian" vs "signless Laplacian"):
  `not_charpoly_signlessLapMatrix_eq_lapMatrix_corona`.
- Lines 218--221 (`areSignlessLapCospectral_graphProd_left` regularity sharpness):
  `exists_nonregular_signlessLapCospectral_not_graphProd`.

## Formalization Notes

See `README.md#formalization-notes` for full explanations and cross-references to these
witness theorems.
-/

public section

open scoped Finset Kronecker Matrix Polynomial

namespace Papers.arxiv_2410_13388

section Counterexamples

private lemma trace_diagonal_mul_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℤ) :
    (Matrix.diagonal f * G.adjMatrix ℤ).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma adjMatrix_pow_two_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((G.adjMatrix ℤ) ^ 2) v v = (G.degree v : ℤ) := by
  rw [sq, Matrix.mul_apply, G.degree_eq_sum_if_adj]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h : G.Adj v w
  · simp [SimpleGraph.adjMatrix_apply, h, G.adj_comm]
  · simp [SimpleGraph.adjMatrix_apply, h]

private lemma trace_degMatrix_mul_adjMatrix_pow_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.degMatrix ℤ * (G.adjMatrix ℤ) ^ 2).trace = ∑ v : V, (G.degree v : ℤ) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [adjMatrix_pow_two_diag, sq]

private lemma trace_add_smul_adjMatrix_pow_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℤ) :
    ((G.degMatrix ℤ + s • G.adjMatrix ℤ) ^ 2).trace =
      ∑ v : V, (G.degree v : ℤ) ^ 2 + s ^ 2 * ∑ v : V, (G.degree v : ℤ) := by
  let D := G.degMatrix ℤ
  let A := G.adjMatrix ℤ
  have hexp : (D + s • A) ^ 2 = D ^ 2 + s • (D * A) + s • (A * D) + (s ^ 2) • (A ^ 2) := by
    rw [sq, sq, sq, sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    abel
  have htr_D2 : (D ^ 2).trace = ∑ v : V, (G.degree v : ℤ) ^ 2 := by
    simp [D, sq, Matrix.trace, SimpleGraph.degMatrix]
  have htr_DA : (D * A).trace = 0 := trace_diagonal_mul_adjMatrix G _
  have htr_AD : (A * D).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact htr_DA
  have htr_A2 : (A ^ 2).trace = ∑ v : V, (G.degree v : ℤ) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun v _ ↦ adjMatrix_pow_two_diag G v
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, htr_D2, htr_DA, htr_AD, htr_A2]
  simp only [smul_eq_mul, mul_zero, add_zero]

private lemma trace_add_smul_adjMatrix_pow_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℤ) :
    ((G.degMatrix ℤ + s • G.adjMatrix ℤ) ^ 3).trace =
      ∑ v : V, (G.degree v : ℤ) ^ 3 + 3 * s ^ 2 * ∑ v : V, (G.degree v : ℤ) ^ 2 +
        s ^ 3 * ((G.adjMatrix ℤ) ^ 3).trace := by
  let D := G.degMatrix ℤ
  let A := G.adjMatrix ℤ
  have hexp :
      (D + s • A) ^ 3 =
        D ^ 3 + s • (D ^ 2 * A + D * A * D + A * D ^ 2) +
          (s ^ 2) • (D * A ^ 2 + A * D * A + A ^ 2 * D) + (s ^ 3) • A ^ 3 := by
    rw [pow_three, pow_three, pow_three, pow_three, sq, sq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_add, mul_assoc]
    rw [← sq A, ← Matrix.mul_assoc A A D, ← sq A]
    abel_nf
  have htr_D3 : (D ^ 3).trace = ∑ v : V, (G.degree v : ℤ) ^ 3 := by
    simp [D, pow_three, Matrix.trace, SimpleGraph.degMatrix]
  have htr_D2A : (D ^ 2 * A).trace = 0 := by
    have hD2 : D ^ 2 = Matrix.diagonal (fun v ↦ (G.degree v : ℤ) ^ 2) := by
      simp [D, sq, SimpleGraph.degMatrix, Matrix.diagonal_mul_diagonal]
    rw [hD2]
    exact trace_diagonal_mul_adjMatrix G _
  have htr_DAD : (D * A * D).trace = 0 := by
    rw [Matrix.trace_mul_cycle, ← sq]
    exact htr_D2A
  have htr_AD2 : (A * D ^ 2).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact htr_D2A
  have htr_DA2 : (D * A ^ 2).trace = ∑ v : V, (G.degree v : ℤ) ^ 2 :=
    trace_degMatrix_mul_adjMatrix_pow_two G
  have htr_ADA : (A * D * A).trace = ∑ v : V, (G.degree v : ℤ) ^ 2 := by
    rw [Matrix.trace_mul_comm (A * D) A, ← Matrix.mul_assoc, ← sq, Matrix.trace_mul_comm]
    exact htr_DA2
  have htr_A2D : (A ^ 2 * D).trace = ∑ v : V, (G.degree v : ℤ) ^ 2 := by
    rw [Matrix.trace_mul_comm]
    exact htr_DA2
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, htr_D3, htr_D2A, htr_DAD, htr_AD2, htr_DA2, htr_ADA, htr_A2D]
  simp only [smul_eq_mul]
  ring

private lemma trace_lapMatrix_pow_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.lapMatrix ℤ) ^ 2).trace = ∑ v : V, (G.degree v : ℤ) ^ 2 + ∑ v : V, (G.degree v : ℤ) := by
  have hL : G.lapMatrix ℤ = G.degMatrix ℤ + (-1 : ℤ) • G.adjMatrix ℤ := by
    simp [SimpleGraph.lapMatrix, sub_eq_add_neg]
  rw [hL]
  simpa using trace_add_smul_adjMatrix_pow_two G (-1)

private lemma trace_lapMatrix_pow_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.lapMatrix ℤ) ^ 3).trace =
      ∑ v : V, (G.degree v : ℤ) ^ 3 + 3 * ∑ v : V, (G.degree v : ℤ) ^ 2 -
        ((G.adjMatrix ℤ) ^ 3).trace := by
  have hL : G.lapMatrix ℤ = G.degMatrix ℤ + (-1 : ℤ) • G.adjMatrix ℤ := by
    simp [SimpleGraph.lapMatrix, sub_eq_add_neg]
  rw [hL]
  have h := trace_add_smul_adjMatrix_pow_three G (-1)
  linarith

private lemma trace_signlessLapMatrix_pow_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.signlessLapMatrix ℤ) ^ 3).trace =
      ∑ v : V, (G.degree v : ℤ) ^ 3 + 3 * ∑ v : V, (G.degree v : ℤ) ^ 2 +
        ((G.adjMatrix ℤ) ^ 3).trace := by
  have hQ : G.signlessLapMatrix ℤ = G.degMatrix ℤ + (1 : ℤ) • G.adjMatrix ℤ := by
    simp [SimpleGraph.signlessLapMatrix_def]
  rw [hQ]
  simpa using trace_add_smul_adjMatrix_pow_three G 1

private lemma trace_adjMatrix_graphProd_bot_fin_two_pow_three {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (((graphProd G (⊥ : SimpleGraph (Fin 2))).adjMatrix ℤ) ^ 3).trace =
      8 * ((G.adjMatrix ℤ) ^ 3).trace := by
  let J : Matrix (Fin 2) (Fin 2) ℤ := SimpleGraph.allOnesMatrix (Fin 2) ℤ
  let X : Matrix (V × Fin 2) (V × Fin 2) ℤ := G.adjMatrix ℤ ⊗ₖ J
  let Y : Matrix (V × Fin 2) (V × Fin 2) ℤ := (1 : Matrix V V ℤ) ⊗ₖ J
  have hA :
      (graphProd G (⊥ : SimpleGraph (Fin 2))).adjMatrix ℤ = Matrix.fromBlocks X Y Y 0 := by
    rw [adjMatrix_graphProd, SimpleGraph.adjMatrix_bot, Matrix.kronecker_zero]
  have hJ2 : J * J = (2 : ℤ) • J := by
    simpa [J] using SimpleGraph.allOnesMatrix_mul_allOnesMatrix (Fin 2) ℤ
  have hJ3 : J * (J * J) = (4 : ℤ) • J := by
    rw [hJ2, Matrix.mul_smul, hJ2, smul_smul]; norm_num
  have hJ3' : J * J * J = (4 : ℤ) • J := by
    rw [Matrix.mul_assoc, hJ3]
  have hJtr : J.trace = 2 := by simp [J, Matrix.trace]
  have hXY2 : X * (Y * Y) = G.adjMatrix ℤ ⊗ₖ ((4 : ℤ) • J) := by
    calc
      X * (Y * Y) = (G.adjMatrix ℤ * (1 * 1)) ⊗ₖ (J * (J * J)) := by
        simp only [X, Y, kronecker_mul_kronecker]
      _ = G.adjMatrix ℤ ⊗ₖ ((4 : ℤ) • J) := by rw [mul_one, mul_one, hJ3]
  have hX3 : X * X * X = ((G.adjMatrix ℤ) ^ 3) ⊗ₖ ((4 : ℤ) • J) := by
    calc
      X * X * X = (G.adjMatrix ℤ * G.adjMatrix ℤ * G.adjMatrix ℤ) ⊗ₖ (J * J * J) := by
        simp only [X, kronecker_mul_kronecker]
      _ = ((G.adjMatrix ℤ) ^ 3) ⊗ₖ ((4 : ℤ) • J) := by rw [← pow_three', hJ3']
  have htr_XY2 : (X * (Y * Y)).trace = 0 := by
    rw [hXY2, Matrix.trace_kronecker, G.trace_adjMatrix ℤ, zero_mul]
  have htr_X3 : (X * X * X).trace = 8 * ((G.adjMatrix ℤ) ^ 3).trace := by
    rw [hX3, Matrix.trace_kronecker, Matrix.trace_smul, hJtr, smul_eq_mul]
    ring
  have hpow :
      (Matrix.fromBlocks X Y Y 0) ^ 3 =
        Matrix.fromBlocks (X * X * X + X * (Y * Y) + Y * Y * X)
          (X * X * Y + Y * Y * Y)
          (Y * X * X + Y * Y * Y)
          (Y * X * Y) := by
    rw [pow_three', Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.add_mul,
      Matrix.mul_assoc]
    abel_nf
  have htr_sum : ∀ P Q R S : Matrix (V × Fin 2) (V × Fin 2) ℤ,
      (Matrix.fromBlocks P R S Q).trace = P.trace + Q.trace := fun P Q R S ↦ by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [hA, hpow, htr_sum, Matrix.trace_add, Matrix.trace_add, htr_X3, htr_XY2, add_zero]
  have h1 : (Y * Y * X).trace = 0 := by
    rw [Matrix.trace_mul_comm (Y * Y) X]
    exact htr_XY2
  have h2 : (Y * X * Y).trace = 0 := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Y (X * Y)]
    calc
      (X * Y * Y).trace = (X * (Y * Y)).trace := by rw [Matrix.mul_assoc]
      _ = 0 := htr_XY2
  rw [h1, h2, add_zero, add_zero]

private lemma sum_degree_graphProd_bot_fin_two_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∑ x : (V × Fin 2) ⊕ (V × Fin 2),
        ((graphProd G (⊥ : SimpleGraph (Fin 2))).degree x : ℤ) ^ k =
      2 * (2 : ℤ) ^ k * (∑ u : V, (G.degree u + 1 : ℤ) ^ k) +
        2 * (2 : ℤ) ^ k * (Fintype.card V : ℤ) := by
  have hbot : ∀ w : Fin 2, (⊥ : SimpleGraph (Fin 2)).degree w = 0 := fun w ↦ by simp
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [degree_graphProd_inl, degree_graphProd_inr, hbot, Fintype.card_fin,
    Fin.sum_univ_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, zero_add]
  have hsum1 :
      ∑ u : V, (2 * ((G.degree u : ℤ) + 1)) ^ k =
        (2 : ℤ) ^ k * ∑ u : V, (G.degree u + 1 : ℤ) ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ mul_pow 2 ((G.degree u : ℤ) + 1) k
  rw [Finset.sum_add_distrib, hsum1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private lemma trace_lapMatrix_graphProd_bot_fin_two_pow_three {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (((graphProd G (⊥ : SimpleGraph (Fin 2))).lapMatrix ℤ) ^ 3).trace =
      16 * (∑ u : V, (G.degree u + 1 : ℤ) ^ 3) +
        24 * (∑ u : V, (G.degree u + 1 : ℤ) ^ 2) +
        40 * (Fintype.card V : ℤ) - 8 * ((G.adjMatrix ℤ) ^ 3).trace := by
  rw [trace_lapMatrix_pow_three, trace_adjMatrix_graphProd_bot_fin_two_pow_three,
    sum_degree_graphProd_bot_fin_two_pow G 3, sum_degree_graphProd_bot_fin_two_pow G 2]
  ring

private lemma trace_signlessLapMatrix_graphProd_bot_fin_two_pow_three {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (((graphProd G (⊥ : SimpleGraph (Fin 2))).signlessLapMatrix ℤ) ^ 3).trace =
      16 * (∑ u : V, (G.degree u + 1 : ℤ) ^ 3) +
        24 * (∑ u : V, (G.degree u + 1 : ℤ) ^ 2) +
        40 * (Fintype.card V : ℤ) + 8 * ((G.adjMatrix ℤ) ^ 3).trace := by
  rw [trace_signlessLapMatrix_pow_three, trace_adjMatrix_graphProd_bot_fin_two_pow_three,
    sum_degree_graphProd_bot_fin_two_pow G 3, sum_degree_graphProd_bot_fin_two_pow G 2]
  ring

private lemma charpoly_real_eq_of_int_conj {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (e : n₁ ≃ n₂) {M₁ : Matrix n₁ n₁ ℤ} {M₂ : Matrix n₂ n₂ ℤ}
    (P Q : Matrix n₂ n₂ ℤ) (d : ℤ) (hd : d ≠ 0)
    (hconj : P * M₁.reindex e e = M₂ * P) (hPQ : P * Q = d • 1) (hQP : Q * P = d • 1) :
    (M₁.map (Int.castRingHom ℝ)).charpoly = (M₂.map (Int.castRingHom ℝ)).charpoly := by
  let f := Int.castRingHom ℝ
  let P' : Matrix n₂ n₂ ℝ := P.map f
  let Q' : Matrix n₂ n₂ ℝ := ((d : ℝ)⁻¹) • Q.map f
  have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hP'Q' : P' * Q' = 1 := by
    rw [Matrix.mul_smul, ← Matrix.map_mul, hPQ]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.smul_eq_diagonal_mul,
        Matrix.one_apply_eq, f, smul_eq_mul, Int.coe_castRingHom]
      rw [show (Matrix.diagonal (fun _ : n₂ ↦ d) * (1 : Matrix n₂ n₂ ℤ)) i i = d by simp]
      exact inv_mul_cancel₀ hdR
    · simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.smul_eq_diagonal_mul,
        Matrix.one_apply_ne hij, smul_eq_mul]
      rw [show (Matrix.diagonal (fun _ : n₂ ↦ d) * (1 : Matrix n₂ n₂ ℤ)) i j = 0 by simp [hij]]
      simp
  have hQ'P' : Q' * P' = 1 := by
    rw [Matrix.smul_mul, ← Matrix.map_mul, hQP]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.smul_eq_diagonal_mul,
        Matrix.one_apply_eq, f, smul_eq_mul, Int.coe_castRingHom]
      rw [show (Matrix.diagonal (fun _ : n₂ ↦ d) * (1 : Matrix n₂ n₂ ℤ)) i i = d by simp]
      exact inv_mul_cancel₀ hdR
    · simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.smul_eq_diagonal_mul,
        Matrix.one_apply_ne hij, smul_eq_mul]
      rw [show (Matrix.diagonal (fun _ : n₂ ↦ d) * (1 : Matrix n₂ n₂ ℤ)) i j = 0 by simp [hij]]
      simp
  have hconj' : P' * (M₁.reindex e e).map f = M₂.map f * P' := by
    have := congrArg (Matrix.map · f) hconj
    simpa [Matrix.map_mul, P'] using this
  have hsim : (M₁.reindex e e).map f = Q' * M₂.map f * P' := by
    calc
      (M₁.reindex e e).map f = 1 * (M₁.reindex e e).map f := (Matrix.one_mul _).symm
      _ = Q' * P' * (M₁.reindex e e).map f := by rw [hQ'P']
      _ = Q' * (P' * (M₁.reindex e e).map f) := Matrix.mul_assoc _ _ _
      _ = Q' * (M₂.map f * P') := by rw [hconj']
      _ = Q' * M₂.map f * P' := (Matrix.mul_assoc _ _ _).symm
  rw [← Matrix.charpoly_reindex e (M₁.map f)]
  have hre : (M₁.map f).reindex e e = (M₁.reindex e e).map f := by ext; rfl
  rw [hre, hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hP'Q', Matrix.one_mul]

/-- Explicit $6$-vertex non-regular graph with edge set
`{(0,4), (0,5), (1,4), (1,5), (2,3), (2,5), (3,5)}` (degree sequence `(2,2,2,2,2,4)`). -/
@[expose]
def lapCounterG₁ : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 4 ∨ v = 5)) ∨ (u = 1 ∧ (v = 4 ∨ v = 5)) ∨
    (u = 2 ∧ (v = 3 ∨ v = 5)) ∨ (u = 3 ∧ (v = 2 ∨ v = 5)) ∨
    (u = 4 ∧ (v = 0 ∨ v = 1)) ∨ (u = 5 ∧ (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3))
  symm.symm u v h := by revert u v h; decide
  loopless.irrefl u h := by revert u h; decide

/-- Decidability of adjacency in `lapCounterG₁`. -/
instance instDecidableRelLapCounterG₁Adj : DecidableRel lapCounterG₁.Adj := fun u v ↦ by
  dsimp [lapCounterG₁]
  infer_instance

/-- Explicit $6$-vertex non-regular graph with edge set
`{(0,5), (1,3), (1,4), (2,3), (2,4), (3,5), (4,5)}` (degree sequence `(1,2,2,3,3,3)`),
Laplacian cospectral to `lapCounterG₁`. -/
@[expose]
def lapCounterG₂ : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 5) ∨ (u = 1 ∧ (v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 3 ∨ v = 4)) ∨ (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 5)) ∨
    (u = 4 ∧ (v = 1 ∨ v = 2 ∨ v = 5)) ∨ (u = 5 ∧ (v = 0 ∨ v = 3 ∨ v = 4))
  symm.symm u v h := by revert u v h; decide
  loopless.irrefl u h := by revert u h; decide

/-- Decidability of adjacency in `lapCounterG₂`. -/
instance instDecidableRelLapCounterG₂Adj : DecidableRel lapCounterG₂.Adj := fun u v ↦ by
  dsimp [lapCounterG₂]
  infer_instance

private def lapCounterP : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ match i with
    | 0 => ![-1, -1, 2, 0, -2, 0] j
    | 1 => ![-1, 1, 0, -2, 0, 0] j
    | 2 => ![1, -1, 0, -2, 0, 0] j
    | 3 => ![0, 0, -2, 1, 0, -1] j
    | 4 => ![0, 0, 0, -1, 0, -1] j
    | 5 => ![-1, -1, -2, 2, 0, 0] j

private def lapCounterQ : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ match i with
    | 0 => ![0, -1, 1, 2, -2, -2] j
    | 1 => ![0, 1, -1, 2, -2, -2] j
    | 2 => ![0, -1, -1, -2, 2, 0] j
    | 3 => ![0, -1, -1, 0, 0, 0] j
    | 4 => ![-2, -1, -1, -4, 4, 2] j
    | 5 => ![0, 1, 1, 0, -4, 0] j

private lemma lapCounterG₁_deg :
    lapCounterG₁.degree 0 = 2 ∧ lapCounterG₁.degree 1 = 2 ∧ lapCounterG₁.degree 2 = 2 ∧
      lapCounterG₁.degree 3 = 2 ∧ lapCounterG₁.degree 4 = 2 ∧ lapCounterG₁.degree 5 = 4 := by
  decide

private lemma lapCounterG₂_deg :
    lapCounterG₂.degree 0 = 1 ∧ lapCounterG₂.degree 1 = 2 ∧ lapCounterG₂.degree 2 = 2 ∧
      lapCounterG₂.degree 3 = 3 ∧ lapCounterG₂.degree 4 = 3 ∧ lapCounterG₂.degree 5 = 3 := by
  decide

/-- Counterexample showing that left-factor $L$-cospectrality preservation fails without the
regularity assumption: `lapCounterG₁` and `lapCounterG₂` are non-regular $L$-cospectral graphs on
$6$ vertices whose left products with $\overline{K_2}$ are not $L$-cospectral. -/
theorem exists_nonregular_lapCospectral_not_areLapCospectral_graphProd :
    (¬ ∃ r, lapCounterG₁.IsRegularOfDegree r) ∧
      (¬ ∃ r, lapCounterG₂.IsRegularOfDegree r) ∧
      AreLapCospectral lapCounterG₁ lapCounterG₂ ∧
      ¬ AreLapCospectral
        (graphProd lapCounterG₁ (⊥ : SimpleGraph (Fin 2)))
        (graphProd lapCounterG₂ (⊥ : SimpleGraph (Fin 2))) := by
  have hnr₁ : ¬ ∃ r, lapCounterG₁.IsRegularOfDegree r := by
    rintro ⟨r, hr⟩
    have h0 : r = lapCounterG₁.degree 0 := (hr 0).symm
    have h5 : r = lapCounterG₁.degree 5 := (hr 5).symm
    have ⟨hd0, _, _, _, _, hd5⟩ := lapCounterG₁_deg
    omega
  have hnr₂ : ¬ ∃ r, lapCounterG₂.IsRegularOfDegree r := by
    rintro ⟨r, hr⟩
    have h0 : r = lapCounterG₂.degree 0 := (hr 0).symm
    have h5 : r = lapCounterG₂.degree 5 := (hr 5).symm
    have ⟨hd0, _, _, _, _, hd5⟩ := lapCounterG₂_deg
    omega
  have hcos : AreLapCospectral lapCounterG₁ lapCounterG₂ := by
    rw [areLapCospectral_def, ← map_lapMatrix_ringHom lapCounterG₁ (Int.castRingHom ℝ),
      ← map_lapMatrix_ringHom lapCounterG₂ (Int.castRingHom ℝ)]
    refine charpoly_real_eq_of_int_conj (Equiv.refl (Fin 6)) lapCounterP lapCounterQ 4
      (by norm_num) ?_ ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl,
          Matrix.submatrix_id_id, Fin.sum_univ_six, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          lapCounterP, lapCounterG₁, lapCounterG₂] <;> decide
    · decide
    · decide
  have hnot :
      ¬ AreLapCospectral
        (graphProd lapCounterG₁ (⊥ : SimpleGraph (Fin 2)))
        (graphProd lapCounterG₂ (⊥ : SimpleGraph (Fin 2))) := by
    intro h
    have htr := h.trace_lapMatrix_pow_eq 3
    have htr1 :
        ((graphProd lapCounterG₁ (⊥ : SimpleGraph (Fin 2))).lapMatrix ℝ ^ 3).trace =
          (((graphProd lapCounterG₁ (⊥ : SimpleGraph (Fin 2))).lapMatrix ℤ ^ 3).trace : ℝ) := by
      rw [← map_lapMatrix_ringHom _ (Int.castRingHom ℝ),
        ← RingHom.mapMatrix_apply (Int.castRingHom ℝ), ← map_pow, RingHom.mapMatrix_apply,
        ← AddMonoidHom.map_trace]
      rfl
    have htr2 :
        ((graphProd lapCounterG₂ (⊥ : SimpleGraph (Fin 2))).lapMatrix ℝ ^ 3).trace =
          (((graphProd lapCounterG₂ (⊥ : SimpleGraph (Fin 2))).lapMatrix ℤ ^ 3).trace : ℝ) := by
      rw [← map_lapMatrix_ringHom _ (Int.castRingHom ℝ),
        ← RingHom.mapMatrix_apply (Int.castRingHom ℝ), ← map_pow, RingHom.mapMatrix_apply,
        ← AddMonoidHom.map_trace]
      rfl
    rw [htr1, htr2, trace_lapMatrix_graphProd_bot_fin_two_pow_three,
      trace_lapMatrix_graphProd_bot_fin_two_pow_three] at htr
    have hA1 : ((lapCounterG₁.adjMatrix ℤ) ^ 3).trace = 6 := by
      simp only [Matrix.trace, Matrix.diag_apply, pow_three, Matrix.mul_apply, Fin.sum_univ_six,
        lapCounterG₁]
      decide
    have hA2 : ((lapCounterG₂.adjMatrix ℤ) ^ 3).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, pow_three, Matrix.mul_apply, Fin.sum_univ_six,
        lapCounterG₂]
      decide
    have h1 :
        (16 * (∑ u : Fin 6, (lapCounterG₁.degree u + 1 : ℤ) ^ 3) +
          24 * (∑ u : Fin 6, (lapCounterG₁.degree u + 1 : ℤ) ^ 2) +
          40 * (Fintype.card (Fin 6) : ℤ) - 8 * ((lapCounterG₁.adjMatrix ℤ) ^ 3).trace) = 6032 := by
      rw [hA1, Fin.sum_univ_six, Fin.sum_univ_six]
      simp [lapCounterG₁_deg, Fintype.card_fin]
    have h2 :
        (16 * (∑ u : Fin 6, (lapCounterG₂.degree u + 1 : ℤ) ^ 3) +
          24 * (∑ u : Fin 6, (lapCounterG₂.degree u + 1 : ℤ) ^ 2) +
          40 * (Fintype.card (Fin 6) : ℤ) - 8 * ((lapCounterG₂.adjMatrix ℤ) ^ 3).trace) = 5984 := by
      rw [hA2, Fin.sum_univ_six, Fin.sum_univ_six]
      simp [lapCounterG₂_deg, Fintype.card_fin]
    rw [h1, h2] at htr
    norm_num at htr
  exact ⟨hnr₁, hnr₂, hcos, hnot⟩

/-- Non-regular $A$-cospectral counterexample showing that adjacency cospectrality alone
(`K_{1,4}` vs `C_4 ⊔ K_1`) does not imply $L$-cospectrality of `graphProd _ (⊥ : Fin 2)`. -/
theorem not_areLapCospectral_graphProd_completeBipartite_one_four :
    (completeBipartiteGraph (Fin 1) (Fin 4)).AreCospectral
        (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) ∧
      ¬ AreLapCospectral
        (graphProd (completeBipartiteGraph (Fin 1) (Fin 4))
          (⊥ : SimpleGraph (Fin 2)))
        (graphProd (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1)))
          (⊥ : SimpleGraph (Fin 2))) := by
  classical
  refine ⟨SimpleGraph.areCospectral_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot, ?_⟩
  intro h
  have htr := h.trace_lapMatrix_pow_eq 2
  have htr1 :
      ((graphProd (completeBipartiteGraph (Fin 1) (Fin 4))
          (⊥ : SimpleGraph (Fin 2))).lapMatrix ℝ ^ 2).trace =
        (((graphProd (completeBipartiteGraph (Fin 1) (Fin 4))
          (⊥ : SimpleGraph (Fin 2))).lapMatrix ℤ ^ 2).trace : ℝ) := by
    rw [← map_lapMatrix_ringHom _ (Int.castRingHom ℝ),
      ← RingHom.mapMatrix_apply (Int.castRingHom ℝ), ← map_pow, RingHom.mapMatrix_apply,
      ← AddMonoidHom.map_trace]
    rfl
  have htr2 :
      ((graphProd (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1)))
          (⊥ : SimpleGraph (Fin 2))).lapMatrix ℝ ^ 2).trace =
        (((graphProd (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1)))
          (⊥ : SimpleGraph (Fin 2))).lapMatrix ℤ ^ 2).trace : ℝ) := by
    rw [← map_lapMatrix_ringHom _ (Int.castRingHom ℝ),
      ← RingHom.mapMatrix_apply (Int.castRingHom ℝ), ← map_pow, RingHom.mapMatrix_apply,
      ← AddMonoidHom.map_trace]
    rfl
  rw [htr1, htr2, trace_lapMatrix_pow_two, trace_lapMatrix_pow_two] at htr
  have heval :
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        ∑ x : (V × Fin 2) ⊕ (V × Fin 2),
            ((graphProd G (⊥ : SimpleGraph (Fin 2))).degree x : ℤ) ^ 2 +
          ∑ x : (V × Fin 2) ⊕ (V × Fin 2),
            ((graphProd G (⊥ : SimpleGraph (Fin 2))).degree x : ℤ) =
          8 * (∑ u : V, (G.degree u + 1 : ℤ) ^ 2) +
            4 * (∑ u : V, (G.degree u + 1 : ℤ)) + 12 * (Fintype.card V : ℤ) := by
    intro V _ _ G _
    have h2 := sum_degree_graphProd_bot_fin_two_pow G 2
    have h1 := sum_degree_graphProd_bot_fin_two_pow G 1
    simp only [pow_one] at h1
    rw [h2, h1]
    ring
  have hdeg_sum_eq : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (u : V)
      [Fintype (G.neighborSet u)] [DecidableRel G.Adj],
      G.degree u = (Finset.univ.filter fun v ↦ G.Adj u v).card := by
    intro V _ G u _ _
    simp only [SimpleGraph.degree]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  have hd1 :
      ∀ inst : ∀ u, Fintype ((completeBipartiteGraph (Fin 1) (Fin 4)).neighborSet u),
      (8 * (∑ u : Fin 1 ⊕ Fin 4,
          ((@SimpleGraph.degree _ (completeBipartiteGraph (Fin 1) (Fin 4)) u (inst u) : ℤ) +
            1) ^ 2) +
        4 * (∑ u : Fin 1 ⊕ Fin 4,
          ((@SimpleGraph.degree _ (completeBipartiteGraph (Fin 1) (Fin 4)) u (inst u) : ℤ) +
            1)) +
        12 * (Fintype.card (Fin 1 ⊕ Fin 4) : ℤ)) = 440 := by
    intro inst
    have hdeg_inl :
        @SimpleGraph.degree _ (completeBipartiteGraph (Fin 1) (Fin 4)) (.inl 0) (inst (.inl 0)) =
          4 := by
      rw [hdeg_sum_eq]
      decide
    have hdeg_inr :
        ∀ j : Fin 4,
          @SimpleGraph.degree _ (completeBipartiteGraph (Fin 1) (Fin 4)) (.inr j) (inst (.inr j)) =
            1 := fun j ↦ by
      rw [hdeg_sum_eq]
      fin_cases j <;> decide
    simp [Fintype.sum_sum_type, hdeg_inl, hdeg_inr]
  have hd2 :
      ∀ inst : ∀ u, Fintype ((SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).neighborSet u),
      (8 * (∑ u : Fin 4 ⊕ Fin 1,
          ((@SimpleGraph.degree _ (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) u
            (inst u) : ℤ) + 1) ^ 2) +
        4 * (∑ u : Fin 4 ⊕ Fin 1,
          ((@SimpleGraph.degree _ (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) u
            (inst u) : ℤ) + 1)) +
        12 * (Fintype.card (Fin 4 ⊕ Fin 1) : ℤ)) = 408 := by
    intro inst
    have hdeg_inl :
        ∀ i : Fin 4,
          @SimpleGraph.degree _ (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) (.inl i)
            (inst (.inl i)) = 2 := fun i ↦ by
      rw [hdeg_sum_eq]
      fin_cases i <;> decide
    have hdeg_inr :
        @SimpleGraph.degree _ (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) (.inr 0)
          (inst (.inr 0)) = 0 := by
      rw [hdeg_sum_eq]
      decide
    simp [Fintype.sum_sum_type, hdeg_inl, hdeg_inr]
  have he1_cast :
      (((∑ x : ((Fin 1 ⊕ Fin 4) × Fin 2) ⊕ ((Fin 1 ⊕ Fin 4) × Fin 2),
          ((graphProd (completeBipartiteGraph (Fin 1) (Fin 4))
            (⊥ : SimpleGraph (Fin 2))).degree x : ℤ) ^ 2 +
        ∑ x : ((Fin 1 ⊕ Fin 4) × Fin 2) ⊕ ((Fin 1 ⊕ Fin 4) × Fin 2),
          ((graphProd (completeBipartiteGraph (Fin 1) (Fin 4))
            (⊥ : SimpleGraph (Fin 2))).degree x : ℤ)) : ℤ) : ℝ) = 440 := by
    have h :
        (∑ x : ((Fin 1 ⊕ Fin 4) × Fin 2) ⊕ ((Fin 1 ⊕ Fin 4) × Fin 2),
          ((graphProd (completeBipartiteGraph (Fin 1) (Fin 4))
            (⊥ : SimpleGraph (Fin 2))).degree x : ℤ) ^ 2 +
        ∑ x : ((Fin 1 ⊕ Fin 4) × Fin 2) ⊕ ((Fin 1 ⊕ Fin 4) × Fin 2),
          ((graphProd (completeBipartiteGraph (Fin 1) (Fin 4))
            (⊥ : SimpleGraph (Fin 2))).degree x : ℤ)) = 440 := by
      convert (heval (completeBipartiteGraph (Fin 1) (Fin 4))).trans (hd1 _)
    exact_mod_cast h
  have he2_cast :
      (((∑ x : ((Fin 4 ⊕ Fin 1) × Fin 2) ⊕ ((Fin 4 ⊕ Fin 1) × Fin 2),
          ((graphProd (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1)))
            (⊥ : SimpleGraph (Fin 2))).degree x : ℤ) ^ 2 +
        ∑ x : ((Fin 4 ⊕ Fin 1) × Fin 2) ⊕ ((Fin 4 ⊕ Fin 1) × Fin 2),
          ((graphProd (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1)))
            (⊥ : SimpleGraph (Fin 2))).degree x : ℤ)) : ℤ) : ℝ) = 408 := by
    have h :
        (∑ x : ((Fin 4 ⊕ Fin 1) × Fin 2) ⊕ ((Fin 4 ⊕ Fin 1) × Fin 2),
          ((graphProd (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1)))
            (⊥ : SimpleGraph (Fin 2))).degree x : ℤ) ^ 2 +
        ∑ x : ((Fin 4 ⊕ Fin 1) × Fin 2) ⊕ ((Fin 4 ⊕ Fin 1) × Fin 2),
          ((graphProd (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1)))
            (⊥ : SimpleGraph (Fin 2))).degree x : ℤ)) = 408 := by
      convert (heval (SimpleGraph.cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1)))).trans (hd2 _)
    exact_mod_cast h
  rw [he1_cast, he2_cast] at htr
  norm_num at htr

/-- Counterexample showing that the formula for the signless Laplacian characteristic polynomial
fails on $K_3 \circledast K_1$ if the Laplacian eigenvalues `lapEigenvalues` are substituted
for `signlessLapEigenvalues`. -/
theorem not_charpoly_signlessLapMatrix_graphProd_with_lapEigenvalues :
    (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
      (⊤ : SimpleGraph (Fin 1)).IsRegularOfDegree 0 ∧
      algebraMap ℝ[X] (RatFunc ℝ)
          ((graphProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 1))).signlessLapMatrix
            ℝ).charpoly ≠
        ((RatFunc.X : RatFunc ℝ) -
            algebraMap ℝ (RatFunc ℝ)
              ((2 : ℝ) * (Fintype.card (Fin 1) : ℝ) + (Fintype.card (Fin 1) : ℝ))) ^
            (Fintype.card (Fin 3) * (Fintype.card (Fin 1) - 1)) *
          algebraMap ℝ[X] (RatFunc ℝ)
            ((((⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ).charpoly.comp
              (Polynomial.X - Polynomial.C (Fintype.card (Fin 1) : ℝ))) ^
                Fintype.card (Fin 3)) *
          ∏ u : Fin 3, ((RatFunc.X : RatFunc ℝ) -
            algebraMap ℝ (RatFunc ℝ) (Fintype.card (Fin 1) : ℝ) -
            algebraMap ℝ (RatFunc ℝ) ((Fintype.card (Fin 1) : ℝ) *
              lapEigenvalues (⊤ : SimpleGraph (Fin 3)) u) -
            algebraMap ℝ (RatFunc ℝ) (Fintype.card (Fin 1) : ℝ) *
              matrixCoronalShift ((⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ)
                (Fintype.card (Fin 1) : ℝ)) := by
  have hK3 : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hK1 : (⊤ : SimpleGraph (Fin 1)).IsRegularOfDegree 0 := fun v ↦ by fin_cases v; decide
  refine ⟨hK3, hK1, ?_⟩
  intro hbad
  have hgood :=
    charpoly_signlessLapMatrix_graphProd_of_isRegularOfDegree_left (⊤ : SimpleGraph (Fin 1)) hK3
  have heq_rat :
      ∏ u : Fin 3, ((RatFunc.X : RatFunc ℝ) - 1 -
          algebraMap ℝ (RatFunc ℝ) (signlessLapEigenvalues (⊤ : SimpleGraph (Fin 3)) u) -
          matrixCoronalShift ((⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ) 1) =
        ∏ u : Fin 3, ((RatFunc.X : RatFunc ℝ) - 1 -
          algebraMap ℝ (RatFunc ℝ) (lapEigenvalues (⊤ : SimpleGraph (Fin 3)) u) -
          matrixCoronalShift ((⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ) 1) := by
    have heq := hgood.symm.trans hbad
    simp only [Fintype.card_fin, Nat.sub_self, mul_zero, pow_zero, one_mul, Nat.cast_one] at heq
    have hunit : algebraMap ℝ[X] (RatFunc ℝ)
        ((((⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C 1)) ^ 3) ≠ 0 := by
      refine RatFunc.algebraMap_ne_zero (pow_ne_zero 3 ?_)
      have hch : ((⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ).charpoly = Polynomial.X := by
        have : (⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ = 0 := by
          ext i j; fin_cases i; fin_cases j; simp
        rw [this, Matrix.charpoly_zero, Fintype.card_fin, pow_one]
      rw [hch, Polynomial.X_comp]
      exact Polynomial.X_sub_C_ne_zero 1
    have heq' :
        algebraMap ℝ[X] (RatFunc ℝ)
            ((((⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ).charpoly.comp
              (Polynomial.X - Polynomial.C 1)) ^ 3) *
          ∏ u : Fin 3, ((RatFunc.X : RatFunc ℝ) - 1 -
            algebraMap ℝ (RatFunc ℝ) (signlessLapEigenvalues (⊤ : SimpleGraph (Fin 3)) u) -
            matrixCoronalShift ((⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ) 1) =
          algebraMap ℝ[X] (RatFunc ℝ)
            ((((⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ).charpoly.comp
              (Polynomial.X - Polynomial.C 1)) ^ 3) *
          ∏ u : Fin 3, ((RatFunc.X : RatFunc ℝ) - 1 -
            algebraMap ℝ (RatFunc ℝ) (lapEigenvalues (⊤ : SimpleGraph (Fin 3)) u) -
            matrixCoronalShift ((⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ) 1) := by
      simpa only [RatFunc.algebraMap_eq_C, map_one, one_mul] using heq
    exact mul_left_cancel₀ hunit heq'
  rw [signlessLapCoronalShift_of_isRegularOfDegree hK1 1] at heq_rat
  have hmul := congrArg (fun z : RatFunc ℝ ↦ ((RatFunc.X : RatFunc ℝ) - 1) ^ 3 * z) heq_rat
  have hne : (RatFunc.X : RatFunc ℝ) - 1 ≠ 0 := by
    simpa using ratFunc_X_sub_C_ne_zero (1 : ℝ)
  have hpoly :
      ∏ u : Fin 3, (Polynomial.X ^ 2 -
          Polynomial.C (2 + signlessLapEigenvalues (⊤ : SimpleGraph (Fin 3)) u) * Polynomial.X +
          Polynomial.C (signlessLapEigenvalues (⊤ : SimpleGraph (Fin 3)) u)) =
        ∏ u : Fin 3, (Polynomial.X ^ 2 -
          Polynomial.C (2 + lapEigenvalues (⊤ : SimpleGraph (Fin 3)) u) * Polynomial.X +
          Polynomial.C (lapEigenvalues (⊤ : SimpleGraph (Fin 3)) u)) := by
    apply FaithfulSMul.algebraMap_injective ℝ[X] (RatFunc ℝ)
    simp only [map_prod, map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    have h2c : (2 : RatFunc ℝ) = RatFunc.C 2 := (map_ofNat (RatFunc.C : ℝ →+* RatFunc ℝ) 2).symm
    have hexpand : ∀ f : Fin 3 → ℝ,
        ((RatFunc.X : RatFunc ℝ) - 1) ^ 3 *
          ∏ u : Fin 3, ((RatFunc.X : RatFunc ℝ) - 1 - algebraMap ℝ (RatFunc ℝ) (f u) -
            (Fintype.card (Fin 1) : RatFunc ℝ) /
              ((RatFunc.X : RatFunc ℝ) - algebraMap ℝ (RatFunc ℝ) 1 -
                2 * (0 : RatFunc ℝ))) =
          ∏ u : Fin 3, ((RatFunc.X : RatFunc ℝ) ^ 2 -
            (RatFunc.C 2 + RatFunc.C (f u)) * (RatFunc.X : RatFunc ℝ) + RatFunc.C (f u)) :=
      fun f ↦ by
      have hp : ((RatFunc.X : RatFunc ℝ) - 1) ^ 3 =
          ∏ _u : Fin 3, ((RatFunc.X : RatFunc ℝ) - 1) := by
        simp
      rw [hp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      simp only [Fintype.card_fin, Nat.cast_one, mul_zero, sub_zero, RatFunc.algebraMap_eq_C,
        map_one]
      have hne' : (RatFunc.X : RatFunc ℝ) - RatFunc.C 1 ≠ 0 := by
        simpa [RatFunc.algebraMap_eq_C] using hne
      field_simp [hne']
      rw [← h2c]
      ring
    rw [← hexpand (signlessLapEigenvalues (⊤ : SimpleGraph (Fin 3))),
      ← hexpand (lapEigenvalues (⊤ : SimpleGraph (Fin 3)))]
    simpa [Fintype.card_fin] using hmul
  have heval2 := congrArg (Polynomial.eval (2 : ℝ)) hpoly
  simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at heval2
  have hlhs :
      (∏ u : Fin 3, ((2 : ℝ) ^ 2 - (2 + signlessLapEigenvalues (⊤ : SimpleGraph (Fin 3)) u) * 2 +
          signlessLapEigenvalues (⊤ : SimpleGraph (Fin 3)) u)) =
        -((⊤ : SimpleGraph (Fin 3)).signlessLapMatrix ℝ).det := by
    have hdet :
        ((⊤ : SimpleGraph (Fin 3)).signlessLapMatrix ℝ).det =
          ∏ u : Fin 3, signlessLapEigenvalues (⊤ : SimpleGraph (Fin 3)) u := by
      simpa [signlessLapEigenvalues_def] using
        ((⊤ : SimpleGraph (Fin 3)).isHermitian_signlessLapMatrix ℝ).det_eq_prod_eigenvalues
    rw [hdet]
    have hfac : ∀ u : Fin 3,
        (2 : ℝ) ^ 2 - (2 + signlessLapEigenvalues (⊤ : SimpleGraph (Fin 3)) u) * 2 +
          signlessLapEigenvalues (⊤ : SimpleGraph (Fin 3)) u =
          -signlessLapEigenvalues (⊤ : SimpleGraph (Fin 3)) u := fun u ↦ by ring
    simp_rw [hfac, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    ring
  have hrhs :
      (∏ u : Fin 3, ((2 : ℝ) ^ 2 - (2 + lapEigenvalues (⊤ : SimpleGraph (Fin 3)) u) * 2 +
          lapEigenvalues (⊤ : SimpleGraph (Fin 3)) u)) = 0 := by
    have hdet :
        ((⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ).det =
          ∏ u : Fin 3, lapEigenvalues (⊤ : SimpleGraph (Fin 3)) u := by
      simpa [lapEigenvalues_def] using
        ((⊤ : SimpleGraph (Fin 3)).isHermitian_lapMatrix ℝ).det_eq_prod_eigenvalues
    have hzero : ((⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ).det = 0 :=
      (⊤ : SimpleGraph (Fin 3)).det_lapMatrix_eq_zero ℝ
    rw [hzero] at hdet
    have hfac : ∀ u : Fin 3,
        (2 : ℝ) ^ 2 - (2 + lapEigenvalues (⊤ : SimpleGraph (Fin 3)) u) * 2 +
          lapEigenvalues (⊤ : SimpleGraph (Fin 3)) u =
          -lapEigenvalues (⊤ : SimpleGraph (Fin 3)) u := fun u ↦ by ring
    simp_rw [hfac, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, ← hdet]
    ring
  have hQdet : ((⊤ : SimpleGraph (Fin 3)).signlessLapMatrix ℝ).det = 4 := by
    rw [← map_signlessLapMatrix_ringHom (⊤ : SimpleGraph (Fin 3)) (Int.castRingHom ℝ),
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have hdetZ : ((⊤ : SimpleGraph (Fin 3)).signlessLapMatrix ℤ).det = 4 := by
      simp [Matrix.det_fin_three, SimpleGraph.signlessLapMatrix_def, SimpleGraph.degMatrix]
    simp [hdetZ]
  rw [hlhs, hrhs, hQdet] at heval2
  norm_num at heval2

/-- Counterexample showing that for $n_2 = 1$, the signless Laplacian characteristic polynomial of
$K_3 \circledast K_1$ does not equal the Laplacian characteristic polynomial of $K_3 \circ K_1$. -/
theorem not_charpoly_signlessLapMatrix_eq_lapMatrix_corona :
    (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
      (⊤ : SimpleGraph (Fin 1)).IsRegularOfDegree 0 ∧
      ((graphProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 1))).signlessLapMatrix
          ℝ).charpoly ≠
        (((⊤ : SimpleGraph (Fin 3)).corona (⊤ : SimpleGraph (Fin 1))).lapMatrix ℝ).charpoly := by
  have hK3 : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hK1 : (⊤ : SimpleGraph (Fin 1)).IsRegularOfDegree 0 := fun v ↦ by fin_cases v; decide
  refine ⟨hK3, hK1, fun h ↦ ?_⟩
  have hc0 : ∀ {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℝ),
      M.charpoly.coeff 0 = (-1 : ℝ) ^ Fintype.card m * M.det := fun M ↦ by
    rw [Matrix.det_eq_sign_charpoly_coeff]
    simp [← mul_assoc, ← mul_pow]
  have heval := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h
  have hdetL :
      (((⊤ : SimpleGraph (Fin 3)).corona (⊤ : SimpleGraph (Fin 1))).lapMatrix ℝ).det = 0 :=
    ((⊤ : SimpleGraph (Fin 3)).corona (⊤ : SimpleGraph (Fin 1))).det_lapMatrix_eq_zero ℝ
  have hdetQ :
      ((graphProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 1))).signlessLapMatrix ℝ).det =
        4 := by
    let e : ((Fin 3 × Fin 1) ⊕ (Fin 3 × Fin 1)) ≃ (Fin 3 ⊕ Fin 3) :=
      { toFun := fun
          | .inl (i, _) => .inl i
          | .inr (i, _) => .inr i
        invFun := fun
          | .inl i => .inl (i, 0)
          | .inr i => .inr (i, 0)
        left_inv := by
          rintro (⟨i, j⟩ | ⟨i, j⟩) <;> (fin_cases j; rfl)
        right_inv := by
          rintro (i | i) <;> rfl }
    rw [← Matrix.det_reindex_self e]
    let M₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 3 else 1
    have hmat :
        ((graphProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 1))).signlessLapMatrix
            ℝ).reindex e e =
          Matrix.fromBlocks M₃ 1 1 1 := by
      ext (i | i) (j | j)
      · fin_cases i <;> fin_cases j <;>
          simp [e, M₃, Matrix.reindex_apply, SimpleGraph.signlessLapMatrix_def,
            SimpleGraph.degMatrix, degree_graphProd_inl]
      · fin_cases i <;> fin_cases j <;>
          simp [e, Matrix.reindex_apply, SimpleGraph.signlessLapMatrix_def, SimpleGraph.degMatrix]
      · fin_cases i <;> fin_cases j <;>
          simp [e, Matrix.reindex_apply, SimpleGraph.signlessLapMatrix_def, SimpleGraph.degMatrix]
      · fin_cases i <;> fin_cases j <;>
          simp [e, Matrix.reindex_apply, SimpleGraph.signlessLapMatrix_def, SimpleGraph.degMatrix,
            degree_graphProd_inr]
    have hunit1 : IsUnit (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by
      rw [Matrix.det_one]
      exact isUnit_one
    have hinv1 : (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (by simp)
    rw [hmat, det_fromBlocks_of_isUnit_det₂₂ M₃ (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ) hunit1, hinv1]
    simp only [Matrix.det_one, one_mul]
    have hsub : M₃ - (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of fun i j : Fin 3 ↦ if i = j then (2 : ℝ) else 1 := by
      ext i j; by_cases hij : i = j <;> simp [M₃, hij]; norm_num
    rw [hsub, Matrix.det_fin_three]
    norm_num
  rw [hc0, hc0, hdetQ, hdetL, mul_zero] at heval
  norm_num at heval

/-- Explicit $4$-vertex star $K_{1,3}$ on `Fin 4` (vertex `0` joined to `1, 2, 3`). -/
@[expose]
def signlessCounterG₁ : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm.symm _ _ h := by tauto
  loopless.irrefl _ h := by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl

/-- Decidability of adjacency in `signlessCounterG₁`. -/
instance instDecidableRelSignlessCounterG₁Adj : DecidableRel signlessCounterG₁.Adj := fun u v ↦ by
  dsimp [signlessCounterG₁]
  infer_instance

/-- Explicit $4$-vertex graph $K_3 \sqcup K_1$ on `Fin 4` (triangle on `{0, 1, 2}` and isolated
vertex `3`), signless Laplacian cospectral to `signlessCounterG₁`. -/
@[expose]
def signlessCounterG₂ : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u ≠ 3 ∧ v ≠ 3
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decidability of adjacency in `signlessCounterG₂`. -/
instance instDecidableRelSignlessCounterG₂Adj : DecidableRel signlessCounterG₂.Adj := fun u v ↦ by
  dsimp [signlessCounterG₂]
  infer_instance

private def signlessCounterP : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ match i with
    | 0 => ![1, 1, 0, 0] j
    | 1 => ![1, 0, 1, 0] j
    | 2 => ![1, 0, 0, 1] j
    | 3 => ![1, -1, -1, -1] j

private def signlessCounterQ : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ match i with
    | 0 => ![1, 1, 1, 1] j
    | 1 => ![3, -1, -1, -1] j
    | 2 => ![-1, 3, -1, -1] j
    | 3 => ![-1, -1, 3, -1] j

private lemma signlessCounterG₁_deg :
    signlessCounterG₁.degree 0 = 3 ∧ signlessCounterG₁.degree 1 = 1 ∧
      signlessCounterG₁.degree 2 = 1 ∧ signlessCounterG₁.degree 3 = 1 := by
  decide

private lemma signlessCounterG₂_deg :
    signlessCounterG₂.degree 0 = 2 ∧ signlessCounterG₂.degree 1 = 2 ∧
      signlessCounterG₂.degree 2 = 2 ∧ signlessCounterG₂.degree 3 = 0 := by
  decide

/-- Counterexample showing that left-factor $Q$-cospectrality preservation fails without the
regularity assumption: `signlessCounterG₁` ($\cong K_{1,3}$) and `signlessCounterG₂`
($\cong K_3 \sqcup K_1$) are non-regular $Q$-cospectral graphs on $4$ vertices whose left products
with $\overline{K_2}$ are not $Q$-cospectral. -/
theorem exists_nonregular_signlessLapCospectral_not_graphProd :
    (¬ ∃ r, signlessCounterG₁.IsRegularOfDegree r) ∧
      (¬ ∃ r, signlessCounterG₂.IsRegularOfDegree r) ∧
      AreSignlessLapCospectral signlessCounterG₁ signlessCounterG₂ ∧
      ¬ AreSignlessLapCospectral
        (graphProd signlessCounterG₁ (⊥ : SimpleGraph (Fin 2)))
        (graphProd signlessCounterG₂ (⊥ : SimpleGraph (Fin 2))) := by
  have hnr₁ : ¬ ∃ r, signlessCounterG₁.IsRegularOfDegree r := by
    rintro ⟨r, hr⟩
    have h0 : r = signlessCounterG₁.degree 0 := (hr 0).symm
    have h1 : r = signlessCounterG₁.degree 1 := (hr 1).symm
    have ⟨hd0, hd1, _⟩ := signlessCounterG₁_deg
    omega
  have hnr₂ : ¬ ∃ r, signlessCounterG₂.IsRegularOfDegree r := by
    rintro ⟨r, hr⟩
    have h0 : r = signlessCounterG₂.degree 0 := (hr 0).symm
    have h3 : r = signlessCounterG₂.degree 3 := (hr 3).symm
    have ⟨hd0, _, _, hd3⟩ := signlessCounterG₂_deg
    omega
  have hcos : AreSignlessLapCospectral signlessCounterG₁ signlessCounterG₂ := by
    rw [areSignlessLapCospectral_def,
      ← map_signlessLapMatrix_ringHom signlessCounterG₁ (Int.castRingHom ℝ),
      ← map_signlessLapMatrix_ringHom signlessCounterG₂ (Int.castRingHom ℝ)]
    refine charpoly_real_eq_of_int_conj (Equiv.refl (Fin 4)) signlessCounterP signlessCounterQ 4
      (by norm_num) ?_ ?_ ?_
    · ext i j
      have hd₁ : ∀ v : Fin 4, signlessCounterG₁.degree v =
          if v = 0 then 3 else 1 := fun v ↦ by
        fin_cases v <;> simp [signlessCounterG₁_deg]
      have hd₂ : ∀ v : Fin 4, signlessCounterG₂.degree v =
          if v = 3 then 0 else 2 := fun v ↦ by
        fin_cases v <;> simp [signlessCounterG₂_deg]
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Fin.sum_univ_four, SimpleGraph.signlessLapMatrix_def, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix_apply, Matrix.add_apply, Matrix.diagonal_apply, hd₁, hd₂,
        signlessCounterP]
      fin_cases i <;> fin_cases j <;> decide
    · decide
    · decide
  have hnot :
      ¬ AreSignlessLapCospectral
        (graphProd signlessCounterG₁ (⊥ : SimpleGraph (Fin 2)))
        (graphProd signlessCounterG₂ (⊥ : SimpleGraph (Fin 2))) := by
    intro h
    have htr := h.trace_signlessLapMatrix_pow_eq 3
    have htr1 :
        ((graphProd signlessCounterG₁ (⊥ : SimpleGraph (Fin 2))).signlessLapMatrix ℝ ^ 3).trace =
          (((graphProd signlessCounterG₁ (⊥ : SimpleGraph (Fin 2))).signlessLapMatrix ℤ ^
            3).trace : ℝ) := by
      rw [← map_signlessLapMatrix_ringHom _ (Int.castRingHom ℝ),
        ← RingHom.mapMatrix_apply (Int.castRingHom ℝ), ← map_pow, RingHom.mapMatrix_apply,
        ← AddMonoidHom.map_trace]
      rfl
    have htr2 :
        ((graphProd signlessCounterG₂ (⊥ : SimpleGraph (Fin 2))).signlessLapMatrix ℝ ^ 3).trace =
          (((graphProd signlessCounterG₂ (⊥ : SimpleGraph (Fin 2))).signlessLapMatrix ℤ ^
            3).trace : ℝ) := by
      rw [← map_signlessLapMatrix_ringHom _ (Int.castRingHom ℝ),
        ← RingHom.mapMatrix_apply (Int.castRingHom ℝ), ← map_pow, RingHom.mapMatrix_apply,
        ← AddMonoidHom.map_trace]
      rfl
    rw [htr1, htr2, trace_signlessLapMatrix_graphProd_bot_fin_two_pow_three,
      trace_signlessLapMatrix_graphProd_bot_fin_two_pow_three] at htr
    have hA1 : ((signlessCounterG₁.adjMatrix ℤ) ^ 3).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, pow_three, Matrix.mul_apply, Fin.sum_univ_four,
        signlessCounterG₁]
      decide
    have hA2 : ((signlessCounterG₂.adjMatrix ℤ) ^ 3).trace = 6 := by
      simp only [Matrix.trace, Matrix.diag_apply, pow_three, Matrix.mul_apply, Fin.sum_univ_four,
        signlessCounterG₂]
      decide
    have h1 :
        (16 * (∑ u : Fin 4, (signlessCounterG₁.degree u + 1 : ℤ) ^ 3) +
          24 * (∑ u : Fin 4, (signlessCounterG₁.degree u + 1 : ℤ) ^ 2) +
          40 * (Fintype.card (Fin 4) : ℤ) +
          8 * ((signlessCounterG₁.adjMatrix ℤ) ^ 3).trace) = 2240 := by
      rw [hA1, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [signlessCounterG₁_deg]
    have h2 :
        (16 * (∑ u : Fin 4, (signlessCounterG₂.degree u + 1 : ℤ) ^ 3) +
          24 * (∑ u : Fin 4, (signlessCounterG₂.degree u + 1 : ℤ) ^ 2) +
          40 * (Fintype.card (Fin 4) : ℤ) +
          8 * ((signlessCounterG₂.adjMatrix ℤ) ^ 3).trace) = 2192 := by
      rw [hA2, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [signlessCounterG₂_deg]
    rw [h1, h2] at htr
    norm_num at htr
  exact ⟨hnr₁, hnr₂, hcos, hnot⟩

end Counterexamples

end Papers.arxiv_2410_13388
