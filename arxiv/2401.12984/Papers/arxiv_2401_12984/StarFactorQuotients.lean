module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cai, Bo Zhou, "Spectral conditions for
   graphs in which every edge belongs to a factor", arXiv:2401.12984 (v1),
   https://arxiv.org/abs/2401.12984v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12984.ThreeBlockQuotients

/-!
# Quotient Polynomial Root Bounds for Star-Factor Extremal Join Graphs

This module establishes the three-block (and boundary two-block) quotient characteristic polynomial
root comparisons for the extremal join families arising in edge-covering star-factor spectral
problems, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_12984.isRoot_charpoly_cliqueJoinAdjQuotient`,
  `Papers.arxiv_2401_12984.isRoot_charpoly_cliqueJoinSignlessQuotient`,
  `Papers.arxiv_2401_12984.isRoot_charpoly_indepJoinAdjQuotient`, and
  `Papers.arxiv_2401_12984.isRoot_charpoly_indepJoinSignlessQuotient`: characteristic-root
  membership of the adjacency and signless Laplacian spectral radii for all `b ≥ 0` (including the
  `b = 0` boundary where the third block is empty).
- `Papers.arxiv_2401_12984.adjSpectralRadius_indepJoinIso_lt_of_one_lt` and
  `Papers.arxiv_2401_12984.adjSpectralRadius_indepJoinIso_le_one_and_eq_iff`: unique maximization
  of $\rho(s K_1 \vee ((ks + 1) K_1 \cup K_{n - (k + 1)s - 1}))$ at $s = 1$ for
  $n \ge \max\{\frac{3}{2} k + 5, (k + 1)s + 1\}$ and $k \ge 2$.
- `Papers.arxiv_2401_12984.adjSpectralRadius_starCliqueJoin_lt_of_two_lt` and
  `Papers.arxiv_2401_12984.adjSpectralRadius_starCliqueJoin_le_two_and_eq_iff`: unique
  maximization of $\rho(K_s \vee ((ks - 2k + 2) K_1 \cup K_{n + 2k - (k + 1)s - 2}))$ at $s = 2$
  for $n \ge \max\{k + 7, (k + 1)s - 2k + 2\}$ and $k \ge 2$.
- `Papers.arxiv_2401_12984.signlessLapSpectralRadius_indepJoinIso_lt_of_one_lt` and
  `Papers.arxiv_2401_12984.signlessLapSpectralRadius_indepJoinIso_le_one_and_eq_iff`: unique
  maximization of $q(s K_1 \vee ((ks + 1) K_1 \cup K_{n - (k + 1)s - 1}))$ at $s = 1$ for
  $n \ge \max\{2k + 4, (k + 1)s + 1\}$ and $k \ge 2$.
- `Papers.arxiv_2401_12984.signlessLapSpectralRadius_starCliqueJoin_lt_of_two_lt` and
  `Papers.arxiv_2401_12984.signlessLapSpectralRadius_starCliqueJoin_le_two_and_eq_iff`: unique
  maximization of $q(K_s \vee ((ks - 2k + 2) K_1 \cup K_{n + 2k - (k + 1)s - 2}))$ at $s = 2$ for
  $n \ge \max\{2k + 6, (k + 1)s - 2k + 2\}$ and $k \ge 2$.
- `Papers.arxiv_2401_12984.alphaSpectralRadius_indepJoinIso_one_lt_cliqueJoinIso_two`,
  `Papers.arxiv_2401_12984.adjSpectralRadius_indepJoinIso_one_lt_cliqueJoinIso_two`, and
  `Papers.arxiv_2401_12984.signlessLapSpectralRadius_indepJoinIso_one_lt_cliqueJoinIso_two`:
  strict spanning-subgraph spectral comparison between $K_1 \vee ((k + 1) K_1 \cup K_{n - k - 2})$
  and $K_2 \vee (2 K_1 \cup K_{n - 4})$ for $k \ge 2$ and $n \ge k + 3$.

## Source correspondence

Corresponds to `main.tex` (Jin Cai and Bo Zhou,
`arXiv:2401.12984v1`), Section 4 (lines 456–759):
- Lemma 4.2 (`\label{h3}`, lines 457–510): `adjSpectralRadius_indepJoinIso_lt_of_one_lt` and
  `adjSpectralRadius_indepJoinIso_le_one_and_eq_iff`.
- Lemma 4.3 (`\label{h4}`, lines 513–565): `adjSpectralRadius_starCliqueJoin_lt_of_two_lt` and
  `adjSpectralRadius_starCliqueJoin_le_two_and_eq_iff`.
- Lemma 4.4 (`\label{h5}`, lines 608–664): `signlessLapSpectralRadius_indepJoinIso_lt_of_one_lt`
  and `signlessLapSpectralRadius_indepJoinIso_le_one_and_eq_iff`.
- Lemma 4.5 (`\label{h6}`, lines 667–724): `signlessLapSpectralRadius_starCliqueJoin_lt_of_two_lt`
  and `signlessLapSpectralRadius_starCliqueJoin_le_two_and_eq_iff`.
- Strict `G_1 < G_2` comparison in the proofs of Theorems 1.3 and 1.4 (lines 592 and 751):
  `alphaSpectralRadius_indepJoinIso_one_lt_cliqueJoinIso_two`,
  `adjSpectralRadius_indepJoinIso_one_lt_cliqueJoinIso_two`, and
  `signlessLapSpectralRadius_indepJoinIso_one_lt_cliqueJoinIso_two`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2401_12984

/-! ### 1. Boundary `b = 0` Quotient Root Extension and Algebraic Helpers -/

section BoundaryAndAlgebra

private def twoBlockPart {s a : ℕ} : Fin s ⊕ (Fin a ⊕ Fin 0) → Fin 2
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr w) => w.elim0

private lemma surjective_twoBlockPart {s a : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) :
    Function.Surjective (@twoBlockPart s a) := fun k ↦ by
  fin_cases k
  · exact ⟨.inl ⟨0, hs⟩, rfl⟩
  · exact ⟨.inr (.inl ⟨0, ha⟩), rfl⟩

private lemma sum_filter_twoBlockPart {s a : ℕ} (f : Fin s ⊕ (Fin a ⊕ Fin 0) → ℝ) (k : Fin 2) :
    ∑ y ∈ Finset.univ.filter (fun y ↦ twoBlockPart y = k), f y =
      match k with
      | 0 => ∑ p : Fin s, f (.inl p)
      | 1 => ∑ j : Fin a, f (.inr (.inl j)) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  fin_cases k <;> simp [twoBlockPart]

private lemma card_neighborFinset_sum_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.degree u = ∑ v : V, if G.Adj u v then 1 else 0 := by
  rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset, Set.toFinset_card,
    Fintype.card_ofFinset, Finset.card_filter]
  rfl

private lemma sum_ne_card_fin {n : ℕ} (p : Fin n) :
    (Finset.univ.filter fun q : Fin n ↦ p ≠ q).card = n - 1 := by
  have h : (Finset.univ.filter fun q : Fin n ↦ p ≠ q) = Finset.univ.erase p := by
    ext q; simp [Finset.mem_erase, ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]

private lemma degree_cliqueJoinIso_zero (s a : ℕ) :
    (∀ p : Fin s, (cliqueJoinIso s a 0).degree (.inl p) = (s - 1) + a) ∧
    (∀ j : Fin a, (cliqueJoinIso s a 0).degree (.inr (.inl j)) = s) := by
  refine ⟨fun p ↦ ?_, fun j ↦ ?_⟩ <;>
    rw [card_neighborFinset_sum_zero, Fintype.sum_sum_type, Fintype.sum_sum_type]
  · simp only [cliqueJoinIso_adj_inl_inl, cliqueJoinIso_adj_inl_inr, ne_eq, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      add_zero, ← Finset.card_filter, sum_ne_card_fin p]
  · simp only [cliqueJoinIso_adj_inr_inl, cliqueJoinIso_adj_inr_inr_inl_inl,
      cliqueJoinIso_adj_inr_inr_inl_inr, ite_true, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, add_zero]

private lemma degree_indepJoinIso_zero (s a : ℕ) :
    (∀ p : Fin s, (indepJoinIso s a 0).degree (.inl p) = a) ∧
    (∀ j : Fin a, (indepJoinIso s a 0).degree (.inr (.inl j)) = s) := by
  refine ⟨fun p ↦ ?_, fun j ↦ ?_⟩ <;>
    rw [card_neighborFinset_sum_zero, Fintype.sum_sum_type, Fintype.sum_sum_type]
  · simp only [indepJoinIso_adj_inl_inl, indepJoinIso_adj_inl_inr, ite_true, ite_false,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_zero,
      zero_add, add_zero]
  · simp only [indepJoinIso_adj_inr_inl, indepJoinIso_adj_inr_inr_inl_inl,
      indepJoinIso_adj_inr_inr_inl_inr, ite_true, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, add_zero]

private def twoBlockCliqueQuotient (α : ℝ) (s a : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![α * ((s : ℝ) - 1 + (a : ℝ)) + ((s : ℝ) - 1), (a : ℝ)], ![(s : ℝ), α * (s : ℝ)]]

private def twoBlockIndepQuotient (α : ℝ) (s a : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![α * (a : ℝ), (a : ℝ)], ![(s : ℝ), α * (s : ℝ)]]

private lemma isEquitablePartition_twoBlock_cliqueJoinAlpha (α : ℝ) {s a : ℕ} (hs : 1 ≤ s) :
    Matrix.IsEquitablePartition twoBlockPart (twoBlockCliqueQuotient α s a)
      (alphaMatrix α (cliqueJoinIso s a 0)) := by
  obtain ⟨hd0, hd1⟩ := degree_cliqueJoinIso_zero s a
  rintro (p | (j | w)) k
  · rw [sum_filter_twoBlockPart]
    fin_cases k
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have hrest : ∑ q ∈ Finset.univ.erase p,
          alphaMatrix α (cliqueJoinIso s a 0) (.inl p) (.inl q) = (s : ℝ) - 1 := by
        calc ∑ q ∈ Finset.univ.erase p, _ = ∑ _q ∈ Finset.univ.erase p, (1 : ℝ) :=
              Finset.sum_congr rfl fun q hq ↦ by
                have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
                rw [alphaMatrix_apply_ne α _ (Sum.inl_injective.ne hpq)]
                simp [hpq]
          _ = (s : ℝ) - 1 := by simp [Nat.cast_sub hs]
      rw [alphaMatrix_apply_eq, hd0 p, hrest]
      simp [twoBlockPart, twoBlockCliqueQuotient, Nat.cast_sub hs]
    · simp [twoBlockPart, twoBlockCliqueQuotient]
  · rw [sum_filter_twoBlockPart]
    fin_cases k
    · simp [twoBlockPart, twoBlockCliqueQuotient]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hrest : ∑ l ∈ Finset.univ.erase j,
          alphaMatrix α (cliqueJoinIso s a 0) (.inr (.inl j)) (.inr (.inl l)) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hne : (Sum.inr (.inl j) : Fin s ⊕ (Fin a ⊕ Fin 0)) ≠ .inr (.inl l) :=
            fun h ↦ (Finset.mem_erase.mp hl).1 (Sum.inl.inj (Sum.inr.inj h)).symm
          rw [alphaMatrix_apply_ne α _ hne]
          simp
      rw [alphaMatrix_apply_eq, hd1 j, hrest]
      simp [twoBlockPart, twoBlockCliqueQuotient]
  · exact w.elim0

private lemma isEquitablePartition_twoBlock_indepJoinAlpha (α : ℝ) (s a : ℕ) :
    Matrix.IsEquitablePartition twoBlockPart (twoBlockIndepQuotient α s a)
      (alphaMatrix α (indepJoinIso s a 0)) := by
  obtain ⟨hd0, hd1⟩ := degree_indepJoinIso_zero s a
  rintro (p | (j | w)) k
  · rw [sum_filter_twoBlockPart]
    fin_cases k
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have hrest : ∑ q ∈ Finset.univ.erase p,
          alphaMatrix α (indepJoinIso s a 0) (.inl p) (.inl q) = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by
          have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
          rw [alphaMatrix_apply_ne α _ (Sum.inl_injective.ne hpq)]
          simp
      rw [alphaMatrix_apply_eq, hd0 p, hrest]
      simp [twoBlockPart, twoBlockIndepQuotient]
    · simp [twoBlockPart, twoBlockIndepQuotient]
  · rw [sum_filter_twoBlockPart]
    fin_cases k
    · simp [twoBlockPart, twoBlockIndepQuotient]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hrest : ∑ l ∈ Finset.univ.erase j,
          alphaMatrix α (indepJoinIso s a 0) (.inr (.inl j)) (.inr (.inl l)) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hne : (Sum.inr (.inl j) : Fin s ⊕ (Fin a ⊕ Fin 0)) ≠ .inr (.inl l) :=
            fun h ↦ (Finset.mem_erase.mp hl).1 (Sum.inl.inj (Sum.inr.inj h)).symm
          rw [alphaMatrix_apply_ne α _ hne]
          simp
      rw [alphaMatrix_apply_eq, hd1 j, hrest]
      simp [twoBlockPart, twoBlockIndepQuotient]
  · exact w.elim0

private lemma eval_charpoly_twoBlock (b00 b01 b10 b11 x : ℝ) :
    (Matrix.charpoly (![![b00, b01], ![b10, b11]] : Matrix (Fin 2) (Fin 2) ℝ)).eval x =
      (x - b00) * (x - b11) - b01 * b10 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![b00, b01], ![b10, b11]]
  change M.charpoly.eval x = _
  rw [Matrix.eval_charpoly M x, Matrix.det_fin_two]
  simp only [Matrix.scalar_apply]
  have hdiag : ∀ i j : Fin 2,
      ((Matrix.diagonal fun _ : Fin 2 ↦ x) - M) i j = (if i = j then x else 0) - M i j :=
    fun i j ↦ by
      change (Matrix.diagonal fun _ : Fin 2 ↦ x) i j - M i j = _
      rw [Matrix.diagonal_apply]
  rw [hdiag 0 0, hdiag 0 1, hdiag 1 0, hdiag 1 1]
  simp [M]

/-- For `1 ≤ s`, `1 ≤ a`, and every `b : ℕ` (including `b = 0`),
`(cliqueJoinIso s a b).adjSpectralRadius` is a root of `(cliqueJoinAdjQuotient s a b).charpoly`. -/
theorem isRoot_charpoly_cliqueJoinAdjQuotient {s a b : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) :
    (cliqueJoinAdjQuotient s a b).charpoly.IsRoot (cliqueJoinIso s a b).adjSpectralRadius := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have : Nonempty (Fin s ⊕ (Fin a ⊕ Fin 0)) := ⟨.inl ⟨0, hs⟩⟩
    have hr : (twoBlockCliqueQuotient 0 s a).charpoly.IsRoot
        (alphaSpectralRadius 0 (cliqueJoinIso s a 0)) :=
      (equitable_isGreatest_alphaSpectralRadius le_rfl (surjective_twoBlockPart hs ha)
        (isEquitablePartition_twoBlock_cliqueJoinAlpha 0 hs)).1
    rw [alphaSpectralRadius_zero, Polynomial.IsRoot.def, twoBlockCliqueQuotient,
      eval_charpoly_twoBlock] at hr
    rw [Polynomial.IsRoot.def, eval_charpoly_cliqueJoinAdjQuotient, Nat.cast_zero]
    linear_combination ((cliqueJoinIso s a 0).adjSpectralRadius + 1) * hr
  · exact (isGreatest_charpoly_cliqueJoinAdjQuotient hs ha hb).1

/-- For `1 ≤ s`, `1 ≤ a`, and every `b : ℕ` (including `b = 0`),
`(cliqueJoinIso s a b).signlessLapSpectralRadius` is a root of
`(cliqueJoinSignlessQuotient s a b).charpoly`. -/
theorem isRoot_charpoly_cliqueJoinSignlessQuotient {s a b : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) :
    (cliqueJoinSignlessQuotient s a b).charpoly.IsRoot
      (cliqueJoinIso s a b).signlessLapSpectralRadius := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have : Nonempty (Fin s ⊕ (Fin a ⊕ Fin 0)) := ⟨.inl ⟨0, hs⟩⟩
    have hr : (twoBlockCliqueQuotient 1 s a).charpoly.IsRoot
        (alphaSpectralRadius 1 (cliqueJoinIso s a 0)) :=
      (equitable_isGreatest_alphaSpectralRadius zero_le_one (surjective_twoBlockPart hs ha)
        (isEquitablePartition_twoBlock_cliqueJoinAlpha 1 hs)).1
    rw [alphaSpectralRadius_one, Polynomial.IsRoot.def, twoBlockCliqueQuotient,
      eval_charpoly_twoBlock] at hr
    rw [Polynomial.IsRoot.def, eval_charpoly_cliqueJoinSignlessQuotient, Nat.cast_zero]
    linear_combination ((cliqueJoinIso s a 0).signlessLapSpectralRadius - ((s : ℝ) - 2)) * hr
  · exact (isGreatest_charpoly_cliqueJoinSignlessQuotient hs ha hb).1

/-- For `1 ≤ s`, `1 ≤ a`, and every `b : ℕ` (including `b = 0`),
`(indepJoinIso s a b).adjSpectralRadius` is a root of `(indepJoinAdjQuotient s a b).charpoly`. -/
theorem isRoot_charpoly_indepJoinAdjQuotient {s a b : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) :
    (indepJoinAdjQuotient s a b).charpoly.IsRoot (indepJoinIso s a b).adjSpectralRadius := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have : Nonempty (Fin s ⊕ (Fin a ⊕ Fin 0)) := ⟨.inl ⟨0, hs⟩⟩
    have hr : (twoBlockIndepQuotient 0 s a).charpoly.IsRoot
        (alphaSpectralRadius 0 (indepJoinIso s a 0)) :=
      (equitable_isGreatest_alphaSpectralRadius le_rfl (surjective_twoBlockPart hs ha)
        (isEquitablePartition_twoBlock_indepJoinAlpha 0 s a)).1
    rw [alphaSpectralRadius_zero, Polynomial.IsRoot.def, twoBlockIndepQuotient,
      eval_charpoly_twoBlock] at hr
    rw [Polynomial.IsRoot.def, eval_charpoly_indepJoinAdjQuotient, Nat.cast_zero]
    linear_combination ((indepJoinIso s a 0).adjSpectralRadius + 1) * hr
  · exact (isGreatest_charpoly_indepJoinAdjQuotient hs ha hb).1

/-- For `1 ≤ s`, `1 ≤ a`, and every `b : ℕ` (including `b = 0`),
`(indepJoinIso s a b).signlessLapSpectralRadius` is a root of
`(indepJoinSignlessQuotient s a b).charpoly`. -/
theorem isRoot_charpoly_indepJoinSignlessQuotient {s a b : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) :
    (indepJoinSignlessQuotient s a b).charpoly.IsRoot
      (indepJoinIso s a b).signlessLapSpectralRadius := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have : Nonempty (Fin s ⊕ (Fin a ⊕ Fin 0)) := ⟨.inl ⟨0, hs⟩⟩
    have hr : (twoBlockIndepQuotient 1 s a).charpoly.IsRoot
        (alphaSpectralRadius 1 (indepJoinIso s a 0)) :=
      (equitable_isGreatest_alphaSpectralRadius zero_le_one (surjective_twoBlockPart hs ha)
        (isEquitablePartition_twoBlock_indepJoinAlpha 1 s a)).1
    rw [alphaSpectralRadius_one, Polynomial.IsRoot.def, twoBlockIndepQuotient,
      eval_charpoly_twoBlock] at hr
    rw [Polynomial.IsRoot.def, eval_charpoly_indepJoinSignlessQuotient, Nat.cast_zero]
    linear_combination ((indepJoinIso s a 0).signlessLapSpectralRadius - ((s : ℝ) - 2)) * hr
  · exact (isGreatest_charpoly_indepJoinSignlessQuotient hs ha hb).1

/-- Denominator-free concave quadratic positivity on `(1, M / K₁]`: if `0 < K₁`, `0 < A`, `1 < s`,
`K₁ * s ≤ M`, `0 < -A + B + C`, and `0 < -A * M ^ 2 + B * M * K₁ + C * K₁ ^ 2`, then
`0 < -A * s ^ 2 + B * s + C`. -/
private lemma concave_quad_pos_of_endpoints {A B C s M K₁ : ℝ} (hK₁ : 0 < K₁) (hA : 0 < A)
    (hs1 : 1 < s) (hsM : K₁ * s ≤ M) (hg1 : 0 < -A + B + C)
    (hgM : 0 < -A * M ^ 2 + B * M * K₁ + C * K₁ ^ 2) :
    0 < -A * s ^ 2 + B * s + C := by
  have hMK₁ : 0 < M - K₁ := by nlinarith
  have hiden : K₁ * (M - K₁) * (-A * s ^ 2 + B * s + C) =
      K₁ * (M - K₁ * s) * (-A + B + C) + (s - 1) * (-A * M ^ 2 + B * M * K₁ + C * K₁ ^ 2) +
        A * (s - 1) * (M - K₁ * s) * (M - K₁) := by ring
  have h1 : 0 ≤ K₁ * (M - K₁ * s) * (-A + B + C) :=
    mul_nonneg (mul_nonneg hK₁.le (sub_nonneg.mpr hsM)) hg1.le
  have h2 : 0 < (s - 1) * (-A * M ^ 2 + B * M * K₁ + C * K₁ ^ 2) :=
    mul_pos (sub_pos.mpr hs1) hgM
  have h3 : 0 ≤ A * (s - 1) * (M - K₁ * s) * (M - K₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg hA.le (sub_pos.mpr hs1).le) (sub_nonneg.mpr hsM)) hMK₁.le
  have hprod : 0 < K₁ * (M - K₁) * (-A * s ^ 2 + B * s + C) := by linarith
  exact pos_of_mul_pos_right hprod (mul_pos hK₁ hMK₁).le

private def cliqueJoinCongr {s₁ s₂ a₁ a₂ b₁ b₂ : ℕ} (hs : s₁ = s₂) (ha : a₁ = a₂)
    (hb : b₁ = b₂) : cliqueJoinIso s₁ a₁ b₁ ≃g cliqueJoinIso s₂ a₂ b₂ := by
  subst hs ha hb
  exact SimpleGraph.Iso.refl

private lemma alphaSpectralRadius_cliqueJoin_congr (α : ℝ) {s₁ s₂ a₁ a₂ b₁ b₂ : ℕ}
    (hs : s₁ = s₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    alphaSpectralRadius α (cliqueJoinIso s₁ a₁ b₁) =
      alphaSpectralRadius α (cliqueJoinIso s₂ a₂ b₂) :=
  Iso.alphaSpectralRadius_eq α (cliqueJoinCongr hs ha hb)

private lemma alphaSpectralRadius_indepJoin_congr (α : ℝ) {s₁ s₂ a₁ a₂ b₁ b₂ : ℕ}
    (hs : s₁ = s₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    alphaSpectralRadius α (indepJoinIso s₁ a₁ b₁) =
      alphaSpectralRadius α (indepJoinIso s₂ a₂ b₂) := by
  subst hs ha hb
  rfl

end BoundaryAndAlgebra

/-! ### 2. Adjacency Spectral Radius Quotient Comparisons -/

section AdjacencyQuotients

/-- For `max ((3 / 2) * k + 5) ((k + 1) * s + 1) ≤ n`, `1 < s`, and `2 ≤ k`, the adjacency spectral
radius of `indepJoinIso s (k * s + 1) (n - (k + 1) * s - 1)` is strictly smaller than that of
`indepJoinIso 1 (k + 1) (n - k - 2)`. -/
theorem adjSpectralRadius_indepJoinIso_lt_of_one_lt {n s k : ℕ}
    (hn : max ((3 : ℝ) / 2 * (k : ℝ) + 5) (((k + 1) * s + 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hs : 1 < s) (hk : 2 ≤ k) :
    (indepJoinIso s (k * s + 1) (n - (k + 1) * s - 1)).adjSpectralRadius <
      (indepJoinIso 1 (k + 1) (n - k - 2)).adjSpectralRadius := by
  have hn_lin : (3 : ℝ) / 2 * (k : ℝ) + 5 ≤ (n : ℝ) := le_of_max_le_left hn
  have hns : (k + 1) * s + 1 ≤ n := Nat.cast_le.mp (le_of_max_le_right hn)
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hn_ge : k + 6 ≤ n := by
    have : ((k + 6 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp this
  let P := (indepJoinAdjQuotient s (k * s + 1) (n - (k + 1) * s - 1)).charpoly
  let Q := (indepJoinAdjQuotient 1 (k + 1) (n - k - 2)).charpoly
  have hrP := isRoot_charpoly_indepJoinAdjQuotient
    (s := s) (a := k * s + 1) (b := n - (k + 1) * s - 1) (by omega) (by omega)
  have hrQ := isGreatest_charpoly_indepJoinAdjQuotient
    (s := 1) (a := k + 1) (b := n - k - 2) (by decide) (by omega) (by omega)
  let rQ := (indepJoinIso 1 (k + 1) (n - k - 2)).adjSpectralRadius
  have hb_1 : ((n - k - 2 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 2 := by
    have : n - k - 2 = n - (k + 2) := by omega
    rw [this, Nat.cast_sub (by omega : k + 2 ≤ n), Nat.cast_add, Nat.cast_ofNat]
    ring
  have hrQ_gt : (n : ℝ) - (k : ℝ) - 2 < rQ := by
    have hlt := lt_adjSpectralRadius_cliqueJoinIso
      (s := 1) (a := k + 1) (b := n - k - 2) (by decide) (by omega)
    have heq_r : (cliqueJoinIso 1 (k + 1) (n - k - 2)).adjSpectralRadius = rQ := by
      dsimp only [rQ]
      rw [← alphaSpectralRadius_zero, ← alphaSpectralRadius_zero]
      exact Iso.alphaSpectralRadius_eq 0
        { Equiv.refl _ with map_rel_iff' := by simp [indepJoinIso_one_eq_cliqueJoinIso] }
    rw [heq_r, hb_1, Nat.cast_one] at hlt
    linarith
  refine lt_of_isGreatest_isRoot_of_eval_lt
    (by rw [(Matrix.charpoly_monic _).leadingCoeff]; exact one_pos) hrP hrQ le_rfl fun x hx ↦ ?_
  have hx_gt : (n : ℝ) - (k : ℝ) - 2 < x := hrQ_gt.trans_le hx
  have hb_s : ((n - (k + 1) * s - 1 : ℕ) : ℝ) = (n : ℝ) - ((k : ℝ) + 1) * (s : ℝ) - 1 := by
    have : n - (k + 1) * s - 1 = n - ((k + 1) * s + 1) := by omega
    rw [this, Nat.cast_sub hns, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  let A : ℝ := (k : ℝ) ^ 2 + (k : ℝ)
  let B : ℝ := ((k : ℝ) + 1) * (n : ℝ) - (k : ℝ) ^ 2 - 5 * (k : ℝ) - 3
  let C : ℝ := (k : ℝ) * (n : ℝ) ^ 2 - (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ)) * (n : ℝ) +
    (k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 1
  let t : ℝ := x - ((n : ℝ) - (k : ℝ) - 2)
  have hdiff : P.eval x - Q.eval x =
      ((s : ℝ) - 1) *
        (((k : ℝ) + 1) * t ^ 2 +
          ((2 * (k : ℝ) + 1) * (n : ℝ) + (s : ℝ) - (2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 3)) * t +
          (-A * (s : ℝ) ^ 2 + B * (s : ℝ) + C)) := by
    dsimp only [P, Q, A, B, C, t]
    rw [eval_charpoly_indepJoinAdjQuotient, eval_charpoly_indepJoinAdjQuotient, hb_s, hb_1,
      Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  let u : ℝ := (n : ℝ) - ((3 : ℝ) / 2 * (k : ℝ) + 5)
  have hu : 0 ≤ u := sub_nonneg.mpr hn_lin
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs_real : (1 : ℝ) < (s : ℝ) := Nat.one_lt_cast.mpr hs
  have hsM : ((k : ℝ) + 1) * (s : ℝ) ≤ (n : ℝ) - 1 := by
    have hcast : (((k + 1) * s + 1 : ℕ) : ℝ) ≤ (n : ℝ) := le_of_max_le_right hn
    push_cast at hcast
    linarith
  have hg1 : 0 < -A + B + C := by
    have hid : -A + B + C =
        (k : ℝ) * u ^ 2 + ((k : ℝ) ^ 2 + 7 * (k : ℝ) + 1) * u +
          (1 / 4 * (k : ℝ) ^ 3 + 5 / 2 * (k : ℝ) ^ 2 + 17 / 2 * (k : ℝ) + 1) := by
      dsimp only [A, B, C, u]; ring
    rw [hid]
    positivity
  have hgM : 0 < -A * ((n : ℝ) - 1) ^ 2 + B * ((n : ℝ) - 1) * ((k : ℝ) + 1) +
      C * ((k : ℝ) + 1) ^ 2 := by
    have hid : -A * ((n : ℝ) - 1) ^ 2 + B * ((n : ℝ) - 1) * ((k : ℝ) + 1) +
        C * ((k : ℝ) + 1) ^ 2 =
        ((k : ℝ) + 1) * (((k : ℝ) ^ 2 + (k : ℝ) + 1) * u ^ 2 +
          ((k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 2 + 5 * (k : ℝ) + 6) * u +
          (1 / 4 * (k : ℝ) ^ 4 + 7 / 4 * (k : ℝ) ^ 3 + 13 / 4 * (k : ℝ) ^ 2 + 7)) := by
      dsimp only [A, B, C, u]; ring
    rw [hid]
    positivity
  have hg_pos : 0 < -A * (s : ℝ) ^ 2 + B * (s : ℝ) + C :=
    concave_quad_pos_of_endpoints (by positivity) (by dsimp [A]; positivity) hs_real hsM hg1 hgM
  have ht_pos : 0 < t := sub_pos.mpr hx_gt
  have hlin_pos : 0 <
      (2 * (k : ℝ) + 1) * (n : ℝ) + (s : ℝ) - (2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 3) := by
    have hid :
        (2 * (k : ℝ) + 1) * (n : ℝ) + (s : ℝ) - (2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 3) =
        (2 * (k : ℝ) + 1) * u + ((k : ℝ) ^ 2 + 11 / 2 * (k : ℝ) + 3) + ((s : ℝ) - 1) := by
      dsimp only [u]; ring
    rw [hid]
    have hs_sub : 0 < (s : ℝ) - 1 := sub_pos.mpr hs_real
    positivity
  have hinner : 0 < ((k : ℝ) + 1) * t ^ 2 +
      ((2 * (k : ℝ) + 1) * (n : ℝ) + (s : ℝ) - (2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 3)) * t +
      (-A * (s : ℝ) ^ 2 + B * (s : ℝ) + C) := by positivity
  have hprod : 0 < P.eval x - Q.eval x := by
    rw [hdiff]
    exact mul_pos (sub_pos.mpr hs_real) hinner
  linarith

/-- For `max ((3 / 2) * k + 5) ((k + 1) * s + 1) ≤ n`, `1 ≤ s`, and `2 ≤ k`, the adjacency spectral
radius of `indepJoinIso s (k * s + 1) (n - (k + 1) * s - 1)` is at most that of
`indepJoinIso 1 (k + 1) (n - k - 2)`, with equality if and only if `s = 1`. -/
theorem adjSpectralRadius_indepJoinIso_le_one_and_eq_iff {n s k : ℕ}
    (hn : max ((3 : ℝ) / 2 * (k : ℝ) + 5) (((k + 1) * s + 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hs : 1 ≤ s) (hk : 2 ≤ k) :
    (indepJoinIso s (k * s + 1) (n - (k + 1) * s - 1)).adjSpectralRadius ≤
      (indepJoinIso 1 (k + 1) (n - k - 2)).adjSpectralRadius ∧
    ((indepJoinIso s (k * s + 1) (n - (k + 1) * s - 1)).adjSpectralRadius =
      (indepJoinIso 1 (k + 1) (n - k - 2)).adjSpectralRadius ↔ s = 1) := by
  rcases hs.eq_or_lt with hs_eq | hs_gt
  · subst hs_eq
    have heq : (indepJoinIso 1 (k * 1 + 1) (n - (k + 1) * 1 - 1)).adjSpectralRadius =
        (indepJoinIso 1 (k + 1) (n - k - 2)).adjSpectralRadius := by
      rw [← alphaSpectralRadius_zero, ← alphaSpectralRadius_zero]
      exact alphaSpectralRadius_indepJoin_congr 0 rfl (by omega) (by omega)
    exact ⟨heq.le, ⟨fun _ ↦ rfl, fun _ ↦ heq⟩⟩
  · have hlt := adjSpectralRadius_indepJoinIso_lt_of_one_lt hn hs_gt hk
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun h1 ↦ absurd h1 (by omega)⟩⟩

/-- For `max (k + 7) ((k + 1) * s - 2 * k + 2) ≤ n`, `2 < s`, and `2 ≤ k`, the adjacency spectral
radius of `cliqueJoinIso s (k * s - 2 * k + 2) (n + 2 * k - (k + 1) * s - 2)` is strictly smaller
than that of `cliqueJoinIso 2 2 (n - 4)`. -/
theorem adjSpectralRadius_starCliqueJoin_lt_of_two_lt {n s k : ℕ}
    (hn : max (k + 7) ((k + 1) * s - 2 * k + 2) ≤ n) (hs : 2 < s) (hk : 2 ≤ k) :
    (cliqueJoinIso s (k * s - 2 * k + 2) (n + 2 * k - (k + 1) * s - 2)).adjSpectralRadius <
      (cliqueJoinIso 2 2 (n - 4)).adjSpectralRadius := by
  have hn7 : k + 7 ≤ n := le_of_max_le_left hn
  have hns : (k + 1) * s - 2 * k + 2 ≤ n := le_of_max_le_right hn
  have h2ks : 2 * k ≤ k * s := by
    calc 2 * k = k * 2 := Nat.mul_comm 2 k
      _ ≤ k * s := Nat.mul_le_mul_left k (by omega)
  have hks_le : (k + 1) * s + 2 ≤ n + 2 * k := by
    have : (k + 1) * s = k * s + s := Nat.add_one_mul k s
    omega
  let P := (cliqueJoinAdjQuotient s (k * s - 2 * k + 2) (n + 2 * k - (k + 1) * s - 2)).charpoly
  let Q := (cliqueJoinAdjQuotient 2 2 (n - 4)).charpoly
  have hrP := isRoot_charpoly_cliqueJoinAdjQuotient
    (s := s) (a := k * s - 2 * k + 2) (b := n + 2 * k - (k + 1) * s - 2) (by omega) (by omega)
  have hrQ := isGreatest_charpoly_cliqueJoinAdjQuotient
    (s := 2) (a := 2) (b := n - 4) (by decide) (by decide) (by omega)
  let rQ := (cliqueJoinIso 2 2 (n - 4)).adjSpectralRadius
  have hb_2 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_ofNat]
  have hrQ_gt : (n : ℝ) - 3 < rQ := by
    have hlt := lt_adjSpectralRadius_cliqueJoinIso (s := 2) (a := 2) (b := n - 4)
      (by decide) (by decide)
    rw [hb_2, Nat.cast_ofNat] at hlt
    linarith
  refine lt_of_isGreatest_isRoot_of_eval_lt
    (by rw [(Matrix.charpoly_monic _).leadingCoeff]; exact one_pos) hrP hrQ le_rfl fun x hx ↦ ?_
  have hx_gt : (n : ℝ) - 3 < x := hrQ_gt.trans_le hx
  have ha_s : ((k * s - 2 * k + 2 : ℕ) : ℝ) = (k : ℝ) * (s : ℝ) - 2 * (k : ℝ) + 2 := by
    rw [Nat.cast_add, Nat.cast_sub h2ks, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hb_s : ((n + 2 * k - (k + 1) * s - 2 : ℕ) : ℝ) =
      (n : ℝ) - ((k : ℝ) + 1) * (s : ℝ) + 2 * (k : ℝ) - 2 := by
    have : n + 2 * k - (k + 1) * s - 2 = (n + 2 * k) - ((k + 1) * s + 2) := by omega
    rw [this, Nat.cast_sub hks_le, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  let t : ℝ := x - ((n : ℝ) - 3)
  let g_s : ℝ := -((k : ℝ) ^ 2 + (k : ℝ)) * (s : ℝ) ^ 2 +
    (2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) - 2) * (s : ℝ) +
    (k : ℝ) * (n : ℝ) ^ 2 - 5 * (k : ℝ) * (n : ℝ) + 6 * (k : ℝ) - 4
  have hdiff : P.eval x - Q.eval x =
      ((s : ℝ) - 2) *
        ((k : ℝ) * t ^ 2 +
          (2 * (k : ℝ) * (n : ℝ) - (k : ℝ) * (s : ℝ) - 5 * (k : ℝ) - 2) * t + g_s) := by
    dsimp only [P, Q, t, g_s]
    rw [eval_charpoly_cliqueJoinAdjQuotient, eval_charpoly_cliqueJoinAdjQuotient, ha_s, hb_s,
      hb_2, Nat.cast_ofNat]
    ring
  let d : ℝ := (k : ℝ) - 2
  let w : ℝ := (n : ℝ) - ((k : ℝ) + 7)
  have hd : 0 ≤ d := sub_nonneg.mpr (Nat.cast_le.mpr hk)
  have hw : 0 ≤ w := by
    have hcast : ((k + 7 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn7
    push_cast at hcast
    dsimp only [w]; linarith
  have hs_real : (2 : ℝ) < (s : ℝ) := Nat.ofNat_lt_cast.mpr hs
  let U : ℝ := (n : ℝ) + 2 * (k : ℝ) - 2
  have hsU : 0 ≤ U - ((k : ℝ) + 1) * (s : ℝ) := by
    have hcast : (((k + 1) * s + 2 : ℕ) : ℝ) ≤ ((n + 2 * k : ℕ) : ℝ) := Nat.cast_le.mpr hks_le
    push_cast at hcast
    dsimp only [U]
    linarith
  have hlin_pos : 0 < 2 * (k : ℝ) * (n : ℝ) - (k : ℝ) * (s : ℝ) - 5 * (k : ℝ) - 2 := by
    have hid :
        ((k : ℝ) + 1) * (2 * (k : ℝ) * (n : ℝ) - (k : ℝ) * (s : ℝ) - 5 * (k : ℝ) - 2) =
        (k : ℝ) * (U - ((k : ℝ) + 1) * (s : ℝ)) +
          ((2 * (d + 2) ^ 2 + (d + 2)) * w +
            (2 * d ^ 3 + 20 * d ^ 2 + 58 * d + 50)) := by
      dsimp only [U, d, w]; ring
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hprod : 0 <
        ((k : ℝ) + 1) * (2 * (k : ℝ) * (n : ℝ) - (k : ℝ) * (s : ℝ) - 5 * (k : ℝ) - 2) := by
      rw [hid]; positivity
    exact pos_of_mul_pos_right hprod (by positivity)
  have hg_pos : 0 < g_s := by
    have hid : ((k : ℝ) + 1) * g_s =
        (U - ((k : ℝ) + 1) * (s : ℝ)) *
          ((k : ℝ) * (((k : ℝ) + 1) * (s : ℝ) + U) - (2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) - 2)) +
        ((d + 2) ^ 2 * w ^ 2 + (2 * d ^ 3 + 19 * d ^ 2 + 49 * d + 36) * w +
          (d ^ 4 + 15 * d ^ 3 + 69 * d ^ 2 + 103 * d + 20)) := by
      dsimp only [g_s, U, d, w]; ring
    have hslope : 0 ≤
        (k : ℝ) * (((k : ℝ) + 1) * (s : ℝ) + U) - (2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) - 2) := by
      have hid2 : (k : ℝ) * (((k : ℝ) + 1) * (s : ℝ) + U) -
          (2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) - 2) =
          (d + 2) * (U - ((k : ℝ) + 1) * (s : ℝ)) +
            2 * ((d + 2) ^ 2 + (d + 2)) * ((s : ℝ) - 2) +
            (2 * d ^ 2 + 14 * d + 22) := by
        dsimp only [d]; ring
      rw [hid2]
      have hs2_nn : 0 ≤ (s : ℝ) - 2 := (sub_pos.mpr hs_real).le
      positivity
    have hprod : 0 < ((k : ℝ) + 1) * g_s := by rw [hid]; positivity
    exact pos_of_mul_pos_right hprod (by positivity)
  have ht_pos : 0 < t := sub_pos.mpr hx_gt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinner : 0 < (k : ℝ) * t ^ 2 +
      (2 * (k : ℝ) * (n : ℝ) - (k : ℝ) * (s : ℝ) - 5 * (k : ℝ) - 2) * t + g_s := by
    positivity
  have hprod : 0 < P.eval x - Q.eval x := by
    rw [hdiff]
    exact mul_pos (sub_pos.mpr hs_real) hinner
  linarith

/-- For `max (k + 7) ((k + 1) * s - 2 * k + 2) ≤ n`, `2 ≤ s`, and `2 ≤ k`, the adjacency spectral
radius of `cliqueJoinIso s (k * s - 2 * k + 2) (n + 2 * k - (k + 1) * s - 2)` is at most that of
`cliqueJoinIso 2 2 (n - 4)`, with equality if and only if `s = 2`. -/
theorem adjSpectralRadius_starCliqueJoin_le_two_and_eq_iff {n s k : ℕ}
    (hn : max (k + 7) ((k + 1) * s - 2 * k + 2) ≤ n) (hs : 2 ≤ s) (hk : 2 ≤ k) :
    (cliqueJoinIso s (k * s - 2 * k + 2) (n + 2 * k - (k + 1) * s - 2)).adjSpectralRadius ≤
      (cliqueJoinIso 2 2 (n - 4)).adjSpectralRadius ∧
    ((cliqueJoinIso s (k * s - 2 * k + 2) (n + 2 * k - (k + 1) * s - 2)).adjSpectralRadius =
      (cliqueJoinIso 2 2 (n - 4)).adjSpectralRadius ↔ s = 2) := by
  rcases hs.eq_or_lt with hs_eq | hs_gt
  · subst hs_eq
    have heq :
        (cliqueJoinIso 2 (k * 2 - 2 * k + 2) (n + 2 * k - (k + 1) * 2 - 2)).adjSpectralRadius =
          (cliqueJoinIso 2 2 (n - 4)).adjSpectralRadius := by
      rw [← alphaSpectralRadius_zero, ← alphaSpectralRadius_zero]
      exact alphaSpectralRadius_cliqueJoin_congr 0 rfl (by omega) (by omega)
    exact ⟨heq.le, ⟨fun _ ↦ rfl, fun _ ↦ heq⟩⟩
  · have hlt := adjSpectralRadius_starCliqueJoin_lt_of_two_lt hn hs_gt hk
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun h2 ↦ absurd h2 (by omega)⟩⟩

end AdjacencyQuotients

/-! ### 3. Signless Laplacian Spectral Radius Quotient Comparisons -/

section SignlessLaplacianQuotients

/-- For `max (2 * k + 4) ((k + 1) * s + 1) ≤ n`, `1 < s`, and `2 ≤ k`, the signless Laplacian
spectral radius of `indepJoinIso s (k * s + 1) (n - (k + 1) * s - 1)` is strictly smaller than that
of `indepJoinIso 1 (k + 1) (n - k - 2)`. -/
theorem signlessLapSpectralRadius_indepJoinIso_lt_of_one_lt {n s k : ℕ}
    (hn : max (2 * k + 4) ((k + 1) * s + 1) ≤ n) (hs : 1 < s) (hk : 2 ≤ k) :
    (indepJoinIso s (k * s + 1) (n - (k + 1) * s - 1)).signlessLapSpectralRadius <
      (indepJoinIso 1 (k + 1) (n - k - 2)).signlessLapSpectralRadius := by
  have hn4 : 2 * k + 4 ≤ n := le_of_max_le_left hn
  have hns : (k + 1) * s + 1 ≤ n := le_of_max_le_right hn
  let P := (indepJoinSignlessQuotient s (k * s + 1) (n - (k + 1) * s - 1)).charpoly
  let Q := (indepJoinSignlessQuotient 1 (k + 1) (n - k - 2)).charpoly
  have hrP := isRoot_charpoly_indepJoinSignlessQuotient
    (s := s) (a := k * s + 1) (b := n - (k + 1) * s - 1) (by omega) (by omega)
  have hrQ := isGreatest_charpoly_indepJoinSignlessQuotient
    (s := 1) (a := k + 1) (b := n - k - 2) (by decide) (by omega) (by omega)
  let qQ := (indepJoinIso 1 (k + 1) (n - k - 2)).signlessLapSpectralRadius
  have hb_1 : ((n - k - 2 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 2 := by
    have : n - k - 2 = n - (k + 2) := by omega
    rw [this, Nat.cast_sub (by omega : k + 2 ≤ n), Nat.cast_add, Nat.cast_ofNat]
    ring
  have hqQ_gt : 2 * (n : ℝ) - 2 * (k : ℝ) - 4 < qQ := by
    have hlt := lt_signlessLapSpectralRadius_cliqueJoinIso
      (s := 1) (a := k + 1) (b := n - k - 2) (by decide) (by omega)
    have heq_q : (cliqueJoinIso 1 (k + 1) (n - k - 2)).signlessLapSpectralRadius = qQ := by
      dsimp only [qQ]
      rw [← alphaSpectralRadius_one, ← alphaSpectralRadius_one]
      exact Iso.alphaSpectralRadius_eq 1
        { Equiv.refl _ with map_rel_iff' := by simp [indepJoinIso_one_eq_cliqueJoinIso] }
    rw [heq_q, hb_1, Nat.cast_one] at hlt
    linarith
  refine lt_of_isGreatest_isRoot_of_eval_lt
    (by rw [(Matrix.charpoly_monic _).leadingCoeff]; exact one_pos) hrP hrQ le_rfl fun x hx ↦ ?_
  have hx_gt : 2 * (n : ℝ) - 2 * (k : ℝ) - 4 < x := hqQ_gt.trans_le hx
  have hb_s : ((n - (k + 1) * s - 1 : ℕ) : ℝ) = (n : ℝ) - ((k : ℝ) + 1) * (s : ℝ) - 1 := by
    have : n - (k + 1) * s - 1 = n - ((k + 1) * s + 1) := by omega
    rw [this, Nat.cast_sub hns, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  let A : ℝ := 2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 2
  let B : ℝ := 4 * ((k : ℝ) + 1) * (n : ℝ) - 2 * (k : ℝ) ^ 2 - 10 * (k : ℝ) - 8
  let C : ℝ := 4 * (k : ℝ) * (n : ℝ) ^ 2 - (12 * (k : ℝ) ^ 2 + 26 * (k : ℝ) + 2) * (n : ℝ) +
    8 * (k : ℝ) ^ 3 + 34 * (k : ℝ) ^ 2 + 38 * (k : ℝ) + 4
  let t : ℝ := x - (2 * (n : ℝ) - 2 * (k : ℝ) - 4)
  have hdiff : P.eval x - Q.eval x =
      ((s : ℝ) - 1) *
        ((2 * (k : ℝ) + 1) * t ^ 2 +
          (2 * (k : ℝ) + 1) * (3 * (n : ℝ) - 4 * (k : ℝ) - 8) * t +
          (-A * (s : ℝ) ^ 2 + B * (s : ℝ) + C)) := by
    dsimp only [P, Q, A, B, C, t]
    rw [eval_charpoly_indepJoinSignlessQuotient, eval_charpoly_indepJoinSignlessQuotient,
      hb_s, hb_1, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  let u : ℝ := (n : ℝ) - (2 * (k : ℝ) + 4)
  have hu : 0 ≤ u := by
    have hcast : ((2 * k + 4 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn4
    push_cast at hcast
    dsimp only [u]; linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs_real : (1 : ℝ) < (s : ℝ) := Nat.one_lt_cast.mpr hs
  have hsM : ((k : ℝ) + 1) * (s : ℝ) ≤ (n : ℝ) - 1 := by
    have hcast : (((k + 1) * s + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hns
    push_cast at hcast
    linarith
  have hg1 : 0 < -A + B + C := by
    have hid : -A + B + C =
        4 * (k : ℝ) * u ^ 2 + (4 * (k : ℝ) ^ 2 + 10 * (k : ℝ) + 2) * u +
          (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 2) := by
      dsimp only [A, B, C, u]; ring
    rw [hid]; positivity
  have hgM : 0 < -A * ((n : ℝ) - 1) ^ 2 + B * ((n : ℝ) - 1) * ((k : ℝ) + 1) +
      C * ((k : ℝ) + 1) ^ 2 := by
    have hid : -A * ((n : ℝ) - 1) ^ 2 + B * ((n : ℝ) - 1) * ((k : ℝ) + 1) +
        C * ((k : ℝ) + 1) ^ 2 =
        ((k : ℝ) + 1) ^ 2 * ((4 * (k : ℝ) + 2) * u ^ 2 +
          (4 * (k : ℝ) ^ 2 + 12 * (k : ℝ) + 6) * u +
          (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 2)) := by
      dsimp only [A, B, C, u]; ring
    rw [hid]; positivity
  have hg_pos : 0 < -A * (s : ℝ) ^ 2 + B * (s : ℝ) + C :=
    concave_quad_pos_of_endpoints (by positivity) (by dsimp [A]; positivity) hs_real hsM hg1 hgM
  have ht_pos : 0 < t := sub_pos.mpr hx_gt
  have hlin_pos : 0 < 3 * (n : ℝ) - 4 * (k : ℝ) - 8 := by
    have : 3 * (n : ℝ) - 4 * (k : ℝ) - 8 = 3 * u + 2 * (k : ℝ) + 4 := by dsimp [u]; ring
    rw [this]; positivity
  have hinner : 0 < (2 * (k : ℝ) + 1) * t ^ 2 +
      (2 * (k : ℝ) + 1) * (3 * (n : ℝ) - 4 * (k : ℝ) - 8) * t +
      (-A * (s : ℝ) ^ 2 + B * (s : ℝ) + C) := by positivity
  have hprod : 0 < P.eval x - Q.eval x := by
    rw [hdiff]
    exact mul_pos (sub_pos.mpr hs_real) hinner
  linarith

/-- For `max (2 * k + 4) ((k + 1) * s + 1) ≤ n`, `1 ≤ s`, and `2 ≤ k`, the signless Laplacian
spectral radius of `indepJoinIso s (k * s + 1) (n - (k + 1) * s - 1)` is at most that of
`indepJoinIso 1 (k + 1) (n - k - 2)`, with equality if and only if `s = 1`. -/
theorem signlessLapSpectralRadius_indepJoinIso_le_one_and_eq_iff {n s k : ℕ}
    (hn : max (2 * k + 4) ((k + 1) * s + 1) ≤ n) (hs : 1 ≤ s) (hk : 2 ≤ k) :
    (indepJoinIso s (k * s + 1) (n - (k + 1) * s - 1)).signlessLapSpectralRadius ≤
      (indepJoinIso 1 (k + 1) (n - k - 2)).signlessLapSpectralRadius ∧
    ((indepJoinIso s (k * s + 1) (n - (k + 1) * s - 1)).signlessLapSpectralRadius =
      (indepJoinIso 1 (k + 1) (n - k - 2)).signlessLapSpectralRadius ↔ s = 1) := by
  rcases hs.eq_or_lt with hs_eq | hs_gt
  · subst hs_eq
    have heq :
        (indepJoinIso 1 (k * 1 + 1) (n - (k + 1) * 1 - 1)).signlessLapSpectralRadius =
          (indepJoinIso 1 (k + 1) (n - k - 2)).signlessLapSpectralRadius := by
      rw [← alphaSpectralRadius_one, ← alphaSpectralRadius_one]
      exact alphaSpectralRadius_indepJoin_congr 1 rfl (by omega) (by omega)
    exact ⟨heq.le, ⟨fun _ ↦ rfl, fun _ ↦ heq⟩⟩
  · have hlt := signlessLapSpectralRadius_indepJoinIso_lt_of_one_lt hn hs_gt hk
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun h1 ↦ absurd h1 (by omega)⟩⟩

/-- For `max (2 * k + 6) ((k + 1) * s - 2 * k + 2) ≤ n`, `2 < s`, and `2 ≤ k`, the signless
Laplacian spectral radius of `cliqueJoinIso s (k * s - 2 * k + 2) (n + 2 * k - (k + 1) * s - 2)` is
strictly smaller than that of `cliqueJoinIso 2 2 (n - 4)`. -/
theorem signlessLapSpectralRadius_starCliqueJoin_lt_of_two_lt {n s k : ℕ}
    (hn : max (2 * k + 6) ((k + 1) * s - 2 * k + 2) ≤ n) (hs : 2 < s) (hk : 2 ≤ k) :
    (cliqueJoinIso s (k * s - 2 * k + 2) (n + 2 * k - (k + 1) * s - 2)).signlessLapSpectralRadius <
      (cliqueJoinIso 2 2 (n - 4)).signlessLapSpectralRadius := by
  have hn6 : 2 * k + 6 ≤ n := le_of_max_le_left hn
  have hns : (k + 1) * s - 2 * k + 2 ≤ n := le_of_max_le_right hn
  have h2ks : 2 * k ≤ k * s := by
    calc 2 * k = k * 2 := Nat.mul_comm 2 k
      _ ≤ k * s := Nat.mul_le_mul_left k (by omega)
  have hks_le : (k + 1) * s + 2 ≤ n + 2 * k := by
    have : (k + 1) * s = k * s + s := Nat.add_one_mul k s
    omega
  let P := (cliqueJoinSignlessQuotient s (k * s - 2 * k + 2)
    (n + 2 * k - (k + 1) * s - 2)).charpoly
  let Q := (cliqueJoinSignlessQuotient 2 2 (n - 4)).charpoly
  have hrP := isRoot_charpoly_cliqueJoinSignlessQuotient
    (s := s) (a := k * s - 2 * k + 2) (b := n + 2 * k - (k + 1) * s - 2) (by omega) (by omega)
  have hrQ := isGreatest_charpoly_cliqueJoinSignlessQuotient
    (s := 2) (a := 2) (b := n - 4) (by decide) (by decide) (by omega)
  let qQ := (cliqueJoinIso 2 2 (n - 4)).signlessLapSpectralRadius
  have hb_2 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_ofNat]
  have hqQ_gt : 2 * (n : ℝ) - 6 < qQ := by
    have hlt := lt_signlessLapSpectralRadius_cliqueJoinIso (s := 2) (a := 2) (b := n - 4)
      (by decide) (by decide)
    rw [hb_2, Nat.cast_ofNat] at hlt
    linarith
  refine lt_of_isGreatest_isRoot_of_eval_lt
    (by rw [(Matrix.charpoly_monic _).leadingCoeff]; exact one_pos) hrP hrQ le_rfl fun x hx ↦ ?_
  have hx_gt : 2 * (n : ℝ) - 6 < x := hqQ_gt.trans_le hx
  have ha_s : ((k * s - 2 * k + 2 : ℕ) : ℝ) = (k : ℝ) * (s : ℝ) - 2 * (k : ℝ) + 2 := by
    rw [Nat.cast_add, Nat.cast_sub h2ks, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hb_s : ((n + 2 * k - (k + 1) * s - 2 : ℕ) : ℝ) =
      (n : ℝ) - ((k : ℝ) + 1) * (s : ℝ) + 2 * (k : ℝ) - 2 := by
    have : n + 2 * k - (k + 1) * s - 2 = (n + 2 * k) - ((k + 1) * s + 2) := by omega
    rw [this, Nat.cast_sub hks_le, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  let t : ℝ := x - (2 * (n : ℝ) - 6)
  let g_s : ℝ := -2 * (k : ℝ) ^ 2 * (s : ℝ) ^ 2 -
    (4 * (k : ℝ) * (n : ℝ) - 4 * (k : ℝ) ^ 2 - 10 * (k : ℝ)) * (s : ℝ) +
    4 * (k : ℝ) * (n : ℝ) ^ 2 - (28 * (k : ℝ) + 4) * (n : ℝ) + 48 * (k : ℝ) + 12
  have hdiff : P.eval x - Q.eval x =
      ((s : ℝ) - 2) *
        ((2 * (k : ℝ) - 1) * t ^ 2 +
          ((6 * (k : ℝ) - 1) * (n : ℝ) - 4 * (k : ℝ) * (s : ℝ) - 20 * (k : ℝ)) * t + g_s) := by
    dsimp only [P, Q, t, g_s]
    rw [eval_charpoly_cliqueJoinSignlessQuotient, eval_charpoly_cliqueJoinSignlessQuotient, ha_s,
      hb_s, hb_2, Nat.cast_ofNat]
    ring
  let d : ℝ := (k : ℝ) - 2
  let w : ℝ := (n : ℝ) - (2 * (k : ℝ) + 6)
  have hd : 0 ≤ d := sub_nonneg.mpr (Nat.cast_le.mpr hk)
  have hw : 0 ≤ w := by
    have hcast : ((2 * k + 6 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn6
    push_cast at hcast
    dsimp only [w]; linarith
  have hs_real : (2 : ℝ) < (s : ℝ) := Nat.ofNat_lt_cast.mpr hs
  let U : ℝ := (n : ℝ) + 2 * (k : ℝ) - 2
  have hsU : 0 ≤ U - ((k : ℝ) + 1) * (s : ℝ) := by
    have hcast : (((k + 1) * s + 2 : ℕ) : ℝ) ≤ ((n + 2 * k : ℕ) : ℝ) := Nat.cast_le.mpr hks_le
    push_cast at hcast
    dsimp only [U]
    linarith
  have hlin_pos :
      0 < (6 * (k : ℝ) - 1) * (n : ℝ) - 4 * (k : ℝ) * (s : ℝ) - 20 * (k : ℝ) := by
    have hid : ((k : ℝ) + 1) *
        ((6 * (k : ℝ) - 1) * (n : ℝ) - 4 * (k : ℝ) * (s : ℝ) - 20 * (k : ℝ)) =
        4 * (d + 2) * (U - ((k : ℝ) + 1) * (s : ℝ)) +
          ((6 * d ^ 2 + 25 * d + 25) * w +
            (12 * d ^ 3 + 82 * d ^ 2 + 176 * d + 114)) := by
      dsimp only [U, d, w]; ring
    have hprod : 0 < ((k : ℝ) + 1) *
        ((6 * (k : ℝ) - 1) * (n : ℝ) - 4 * (k : ℝ) * (s : ℝ) - 20 * (k : ℝ)) := by
      rw [hid]; positivity
    exact pos_of_mul_pos_right hprod (by positivity)
  have hg_pos : 0 < g_s := by
    have hid : ((k : ℝ) + 1) ^ 2 * g_s =
        (U - ((k : ℝ) + 1) * (s : ℝ)) *
          (2 * (k : ℝ) ^ 2 * (U + ((k : ℝ) + 1) * (s : ℝ)) +
            ((k : ℝ) + 1) * (4 * (d + 2) * w + 4 * (d + 2) ^ 2 + 14 * (d + 2))) +
        ((4 * (d + 2) ^ 3 + 2 * (d + 2) ^ 2) * w ^ 2 +
          (16 * d ^ 4 + 144 * d ^ 3 + 466 * d ^ 2 + 630 * d + 288) * w +
          ((k : ℝ) + 1) ^ 2 * (16 * d ^ 3 + 88 * d ^ 2 + 120 * d + 4)) := by
      dsimp only [g_s, U, d, w]; ring
    have hU_pos : 0 < U := by
      have : U = w + 4 * d + 12 := by dsimp [U, w, d]; ring
      rw [this]; positivity
    have hs_pos : 0 < (s : ℝ) := by linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hprod : 0 < ((k : ℝ) + 1) ^ 2 * g_s := by rw [hid]; positivity
    exact pos_of_mul_pos_right hprod (by positivity)
  have ht_pos : 0 < t := sub_pos.mpr hx_gt
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have : 2 * (k : ℝ) - 1 = 2 * d + 3 := by dsimp [d]; ring
    rw [this]; positivity
  have hinner : 0 < (2 * (k : ℝ) - 1) * t ^ 2 +
      ((6 * (k : ℝ) - 1) * (n : ℝ) - 4 * (k : ℝ) * (s : ℝ) - 20 * (k : ℝ)) * t + g_s := by
    positivity
  have hprod : 0 < P.eval x - Q.eval x := by
    rw [hdiff]
    exact mul_pos (sub_pos.mpr hs_real) hinner
  linarith

/-- For `max (2 * k + 6) ((k + 1) * s - 2 * k + 2) ≤ n`, `2 ≤ s`, and `2 ≤ k`, the signless
Laplacian spectral radius of `cliqueJoinIso s (k * s - 2 * k + 2) (n + 2 * k - (k + 1) * s - 2)` is
at most that of `cliqueJoinIso 2 2 (n - 4)`, with equality if and only if `s = 2`. -/
theorem signlessLapSpectralRadius_starCliqueJoin_le_two_and_eq_iff {n s k : ℕ}
    (hn : max (2 * k + 6) ((k + 1) * s - 2 * k + 2) ≤ n) (hs : 2 ≤ s) (hk : 2 ≤ k) :
    (cliqueJoinIso s (k * s - 2 * k + 2) (n + 2 * k - (k + 1) * s - 2)).signlessLapSpectralRadius ≤
      (cliqueJoinIso 2 2 (n - 4)).signlessLapSpectralRadius ∧
    ((cliqueJoinIso s (k * s - 2 * k + 2)
        (n + 2 * k - (k + 1) * s - 2)).signlessLapSpectralRadius =
      (cliqueJoinIso 2 2 (n - 4)).signlessLapSpectralRadius ↔ s = 2) := by
  rcases hs.eq_or_lt with hs_eq | hs_gt
  · subst hs_eq
    have heq : (cliqueJoinIso 2 (k * 2 - 2 * k + 2)
        (n + 2 * k - (k + 1) * 2 - 2)).signlessLapSpectralRadius =
          (cliqueJoinIso 2 2 (n - 4)).signlessLapSpectralRadius := by
      rw [← alphaSpectralRadius_one, ← alphaSpectralRadius_one]
      exact alphaSpectralRadius_cliqueJoin_congr 1 rfl (by omega) (by omega)
    exact ⟨heq.le, ⟨fun _ ↦ rfl, fun _ ↦ heq⟩⟩
  · have hlt := signlessLapSpectralRadius_starCliqueJoin_lt_of_two_lt hn hs_gt hk
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun h2 ↦ absurd h2 (by omega)⟩⟩

end SignlessLaplacianQuotients

/-! ### 4. Strict Spanning-Subgraph Comparison Between `G₁` and `G₂` -/

section StrictComparison

private def indepOneToCliqueTwoEquiv {n k : ℕ} (hk : 2 ≤ k) (hn : k + 3 ≤ n) :
    (Fin 1 ⊕ (Fin (k + 1) ⊕ Fin (n - k - 2))) ≃ (Fin 2 ⊕ (Fin 2 ⊕ Fin (n - 4))) where
  toFun
    | .inl _ => .inl 0
    | .inr (.inl j) =>
      if h0 : j.1 = 0 then .inl 1
      else if h1 : j.1 = 1 then .inr (.inl 0)
      else if h2 : j.1 = 2 then .inr (.inl 1)
      else .inr (.inr ⟨(n - k - 2) + (j.1 - 3), by omega⟩)
    | .inr (.inr w) => .inr (.inr ⟨w.1, by omega⟩)
  invFun
    | .inl p => if p.1 = 0 then .inl 0 else .inr (.inl ⟨0, by omega⟩)
    | .inr (.inl q) => if q.1 = 0 then .inr (.inl ⟨1, by omega⟩) else .inr (.inl ⟨2, by omega⟩)
    | .inr (.inr z) =>
      if hz : z.1 < n - k - 2 then .inr (.inr ⟨z.1, hz⟩)
      else .inr (.inl ⟨z.1 - (n - k - 2) + 3, by omega⟩)
  left_inv := by
    rintro (p | (j | w))
    · simp [Subsingleton.elim p 0]
    · by_cases h0 : j.1 = 0
      · simp [h0, Fin.ext_iff]
      · by_cases h1 : j.1 = 1
        · simp [h1, Fin.ext_iff]
        · by_cases h2 : j.1 = 2
          · simp [h2, Fin.ext_iff]
          · have hnot : ¬ (n - k - 2) + (j.1 - 3) < n - k - 2 := by omega
            have hj_eq : j.1 - 3 + 3 = j.1 := by omega
            simp [h0, h1, h2, hnot, hj_eq]
    · simp [w.2]
  right_inv := by
    rintro (p | (q | z))
    · fin_cases p <;> simp
    · fin_cases q <;> simp
    · by_cases hz : z.1 < n - k - 2
      · simp [hz]
      · have h1 : z.1 - (n - k - 2) + 3 ≠ 1 := by omega
        have h2 : z.1 - (n - k - 2) + 3 ≠ 2 := by omega
        have hz_eq : (n - k - 2) + (z.1 - (n - k - 2)) = z.1 := by omega
        simp [hz, h1, h2, hz_eq]

/-- For `0 ≤ α`, `2 ≤ k`, and `k + 3 ≤ n`, `indepJoinIso 1 (k + 1) (n - k - 2)` embeds as a strict
spanning subgraph into `cliqueJoinIso 2 2 (n - 4)`, strictly increasing `alphaSpectralRadius α`. -/
theorem alphaSpectralRadius_indepJoinIso_one_lt_cliqueJoinIso_two {α : ℝ} (hα : 0 ≤ α)
    {n k : ℕ} (hk : 2 ≤ k) (hn : k + 3 ≤ n) :
    alphaSpectralRadius α (indepJoinIso 1 (k + 1) (n - k - 2)) <
      alphaSpectralRadius α (cliqueJoinIso 2 2 (n - 4)) := by
  let e := indepOneToCliqueTwoEquiv hk hn
  let Gsup := (cliqueJoinIso 2 2 (n - 4)).comap e
  have hiso : Gsup ≃g cliqueJoinIso 2 2 (n - 4) := { e with map_rel_iff' := Iff.rfl }
  have hmap_inl_adj : ∀ w : Fin (k + 1) ⊕ Fin (n - k - 2),
      (cliqueJoinIso 2 2 (n - 4)).Adj (.inl 0) (e (.inr w)) := by
    rintro (j | u)
    · dsimp only [e, indepOneToCliqueTwoEquiv, Equiv.coe_fn_mk]
      split_ifs <;> simp
    · trivial
  have hle : indepJoinIso 1 (k + 1) (n - k - 2) ≤ Gsup := by
    rintro (p | (j | u)) (q | (l | v)) hadj
    · exact absurd hadj (indepJoinIso_adj_inl_inl p q)
    · exact hmap_inl_adj (.inl l)
    · exact hmap_inl_adj (.inr v)
    · exact (hmap_inl_adj (.inl j)).symm
    · exact absurd hadj (indepJoinIso_adj_inr_inr_inl_inl j l)
    · exact absurd hadj (indepJoinIso_adj_inr_inr_inl_inr j v)
    · exact (hmap_inl_adj (.inr u)).symm
    · exact absurd hadj (indepJoinIso_adj_inr_inr_inr_inl u l)
    · simp only [indepJoinIso_adj_inr_inr_inr_inr] at hadj
      change (cliqueJoinIso 2 2 (n - 4)).Adj (.inr (.inr ⟨u.1, _⟩)) (.inr (.inr ⟨v.1, _⟩))
      simp [Fin.val_ne_of_ne hadj]
  have hlt : indepJoinIso 1 (k + 1) (n - k - 2) < Gsup := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    let u₀ : Fin 1 ⊕ (Fin (k + 1) ⊕ Fin (n - k - 2)) := .inr (.inl ⟨0, by omega⟩)
    let v₀ : Fin 1 ⊕ (Fin (k + 1) ⊕ Fin (n - k - 2)) := .inr (.inl ⟨1, by omega⟩)
    have hadj : Gsup.Adj u₀ v₀ := by
      change (cliqueJoinIso 2 2 (n - 4)).Adj (e u₀) (e v₀)
      simp [u₀, v₀, e, indepOneToCliqueTwoEquiv]
    rw [← heq] at hadj
    exact indepJoinIso_adj_inr_inr_inl_inl _ _ hadj
  have hconn : Gsup.Connected :=
    hiso.symm.connected_iff.mp (connected_cliqueJoinIso (by decide : 1 ≤ 2))
  exact (alphaSpectralRadius_lt_of_lt_right hα hconn hlt).trans_eq
    (Iso.alphaSpectralRadius_eq α hiso)

/-- For `2 ≤ k` and `k + 3 ≤ n`, the adjacency spectral radius of
`indepJoinIso 1 (k + 1) (n - k - 2)` is strictly smaller than that of `cliqueJoinIso 2 2 (n - 4)`.
-/
theorem adjSpectralRadius_indepJoinIso_one_lt_cliqueJoinIso_two {n k : ℕ} (hk : 2 ≤ k)
    (hn : k + 3 ≤ n) :
    (indepJoinIso 1 (k + 1) (n - k - 2)).adjSpectralRadius <
      (cliqueJoinIso 2 2 (n - 4)).adjSpectralRadius := by
  simpa using alphaSpectralRadius_indepJoinIso_one_lt_cliqueJoinIso_two le_rfl hk hn

/-- For `2 ≤ k` and `k + 3 ≤ n`, the signless Laplacian spectral radius of
`indepJoinIso 1 (k + 1) (n - k - 2)` is strictly smaller than that of `cliqueJoinIso 2 2 (n - 4)`.
-/
theorem signlessLapSpectralRadius_indepJoinIso_one_lt_cliqueJoinIso_two {n k : ℕ} (hk : 2 ≤ k)
    (hn : k + 3 ≤ n) :
    (indepJoinIso 1 (k + 1) (n - k - 2)).signlessLapSpectralRadius <
      (cliqueJoinIso 2 2 (n - 4)).signlessLapSpectralRadius := by
  simpa using alphaSpectralRadius_indepJoinIso_one_lt_cliqueJoinIso_two zero_le_one hk hn

end StrictComparison

end Papers.arxiv_2401_12984
