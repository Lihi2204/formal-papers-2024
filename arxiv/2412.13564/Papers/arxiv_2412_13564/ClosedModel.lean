module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh Hoang Trinh, Nhat-Minh Le-Phan,
   Hyo-Sung Ahn, "The networked input-output economic problem", arXiv:2412.13564 (v2),
   https://arxiv.org/abs/2412.13564. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2412_13564.NetworkModel

/-!
# Convergence of the Closed Networked Input–Output Model

Formalizes Section II-B of Minh Hoang Trinh, Nhat-Minh Le-Phan, and Hyo-Sung Ahn,
*The networked input-output economic problem* (`arXiv:2412.13564v2`):

1. **Column-stochasticity of the aggregated matrix (`Lemma 3`,
   `lem:c15_closed_col_stochastic`)**: `closed_aggMatrix_mem_colStochastic`.
2. **In-roots and aperiodicity of the transposed aggregated digraph (`Lemma 4`,
   `lem:c15_closed_col_in_roots`)**: `inRoots_aggMatrix_transpose` and
   `isAperiodic_submatrixClass_aggMatrix_transpose`, characterizing the in-roots of
   `(aggMatrix W A)ᵀ.supportDigraph` as `outRoots W.supportDigraph ×ˢ Set.univ` under
   `HasOutRootSelfLoop W`.
3. **Asymptotic equilibrium of the closed model (`Theorem 1`, `thm:c15_closed_IO_model`)**:
   `closed_model_tendsto`, proving `orbit W A y x₀ k → (∑ ip, x₀ ip) • γ_bar` where `γ_bar` is
   the unique normalized nonnegative right `1`-eigenvector of `aggMatrix W A`, supported strictly
   on the out-root economic systems.
4. **Uniform-matrix Kronecker specialization (`Corollary 1`, `cor:c15_1`)**:
   `aggMatrix_const_eq_kronecker` and `closed_model_uniform_matrix_tendsto`, proving
   `aggMatrix W (fun _ _ ↦ A₀) = W ⊗ₖ A₀` and convergence to
   `(∑ ip, x₀ ip) • (fun ip ↦ ω ip.1 * γ ip.2)`.
5. **PageRank damping regularization (`Remark 1`)**: `pageRankReg`, `pageRankReg_mem_colStochastic`,
   and `pageRankReg_isPrimitive`, showing that `(1 - m) • A₀ + (m / d) • J_d` is column-stochastic
   and primitive for `m ∈ (0, 1)`.

## Main declarations

* `Papers.arxiv_2412_13564.closed_aggMatrix_mem_colStochastic`
* `Papers.arxiv_2412_13564.inRoots_aggMatrix_transpose`,
  `Papers.arxiv_2412_13564.isAperiodic_submatrixClass_aggMatrix_transpose`
* `Papers.arxiv_2412_13564.closed_model_tendsto`
* `Papers.arxiv_2412_13564.aggMatrix_const_eq_kronecker`,
  `Papers.arxiv_2412_13564.closed_model_uniform_matrix_tendsto`
* `Papers.arxiv_2412_13564.pageRankReg`,
  `Papers.arxiv_2412_13564.pageRankReg_mem_colStochastic`,
  `Papers.arxiv_2412_13564.pageRankReg_isPrimitive`

## Source correspondence

* `draft.tex` (`arXiv:2412.13564v2`):
  * Section II-B, Lemma 3 (`lem:c15_closed_col_stochastic`): `closed_aggMatrix_mem_colStochastic`.
  * Section II-B, Lemma 4 (`lem:c15_closed_col_in_roots`): `inRoots_aggMatrix_transpose`,
    `isAperiodic_submatrixClass_aggMatrix_transpose`.
  * Section II-B, Theorem 1 (`thm:c15_closed_IO_model`): `closed_model_tendsto`.
  * Section II-B, Corollary 1 (`cor:c15_1`): `aggMatrix_const_eq_kronecker`,
    `closed_model_uniform_matrix_tendsto`.
  * Section II-B, Remark 1 (PageRank algorithm): `pageRankReg`, `pageRankReg_mem_colStochastic`,
    `pageRankReg_isPrimitive`.
-/

@[expose] public section

namespace Papers.arxiv_2412_13564

open Filter Matrix
open scoped Kronecker Topology

/-! ### 1. Column-stochasticity of `aggMatrix W A` in the closed model (Lemma 3) -/

section LemmaThree

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- **Lemma 3 (`lem:c15_closed_col_stochastic`)**: under Assumptions 1 and 2 and the closed
input–output model (`ClosedModelHyp W A y`), the aggregated matrix `aggMatrix W A` is
column-stochastic. -/
theorem closed_aggMatrix_mem_colStochastic {W : Matrix V V ℝ} {A : V → V → Matrix I I ℝ}
    {y : V × I → ℝ}
    (h1 : AssumptionOne W) (h2 : AssumptionTwo W A)
    (hclosed : ClosedModelHyp W A y) :
    aggMatrix W A ∈ colStochastic ℝ (V × I) := by
  rw [mem_colStochastic_iff_sum]
  refine ⟨fun ⟨i, p⟩ ⟨j, q⟩ ↦ ?_, fun ⟨j, q⟩ ↦ ?_⟩
  · have hWnn : 0 ≤ W i j := nonneg_of_mem_colStochastic h1.1
    rcases hWnn.eq_or_lt with h0 | hpos
    · rw [aggMatrix_apply, ← h0, zero_mul]
    · rw [aggMatrix_apply]
      exact mul_nonneg hWnn ((h2 i j hpos).1.nonneg p q)
  · simp only [Fintype.sum_prod_type]
    have hterm : ∀ i : V, ∑ p : I, aggMatrix W A (i, p) (j, q) = W i j := by
      intro i
      have hWnn : 0 ≤ W i j := nonneg_of_mem_colStochastic h1.1
      rcases hWnn.eq_or_lt with h0 | hpos
      · simp [aggMatrix_apply, ← h0]
      · simp only [aggMatrix_apply, ← Finset.mul_sum,
          sum_col_of_mem_colStochastic (hclosed.1 i j hpos) q, mul_one]
    simp_rw [hterm]
    exact sum_col_of_mem_colStochastic h1.1 j

end LemmaThree

/-! ### 2. In-roots and aperiodicity of `(aggMatrix W A)ᵀ.supportDigraph` (Lemma 4) -/

section LemmaFour

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I]

omit [Fintype V] [DecidableEq V] [Nonempty I] in
private lemma exists_pos_of_isPrimitive {M : Matrix I I ℝ} (hM : M.IsPrimitive) (i : I) :
    ∃ j : I, 0 < M i j := by
  obtain ⟨hM_irr, m, hm_pos, hm_all⟩ := hM
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hpos : 0 < (M ^ (k + 1)) i i := hm_all i i
  rw [pow_succ', Matrix.mul_apply] at hpos
  by_contra hall; push Not at hall
  have h0 : ∑ j : I, M i j * (M ^ k) j i = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [le_antisymm (hall j) (hM_irr i j), zero_mul]
  linarith

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I] in
/-- Lifting a walk in `(A i₀ i₀)ᵀ.supportDigraph` to a walk inside `{i₀} × I` in
`(aggMatrix W A)ᵀ.supportDigraph` when `0 < W i₀ i₀`. -/
private lemma reflTransGen_aggMatrix_transpose_of_selfLoop {W : Matrix V V ℝ}
    {A : V → V → Matrix I I ℝ} {i₀ : V} (hW00 : 0 < W i₀ i₀) {r s : I}
    (hwalk : Relation.ReflTransGen (A i₀ i₀)ᵀ.supportDigraph.Adj r s) :
    Relation.ReflTransGen (aggMatrix W A)ᵀ.supportDigraph.Adj (i₀, r) (i₀, s) := by
  induction hwalk with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    refine ih.tail ?_
    simp only [Matrix.supportDigraph_adj, transpose_apply, aggMatrix_apply] at hbc ⊢
    exact mul_pos hW00 hbc

omit [Fintype V] [DecidableEq V] [Nonempty I] in
/-- Lifting a walk in `W.supportDigraph` from `u` to `v` to a walk in
`(aggMatrix W A)ᵀ.supportDigraph` from `(v, s)` to some `(u, r)`. -/
private lemma exists_reflTransGen_aggMatrix_transpose_of_walk {W : Matrix V V ℝ}
    {A : V → V → Matrix I I ℝ} (h2 : AssumptionTwo W A) {u v : V}
    (hwalk : Relation.ReflTransGen W.supportDigraph.Adj u v) (s : I) :
    ∃ r : I, Relation.ReflTransGen (aggMatrix W A)ᵀ.supportDigraph.Adj (v, s) (u, r) := by
  induction hwalk generalizing s with
  | refl => exact ⟨s, .refl⟩
  | @tail b c _ hbc ih =>
    have hWbc : 0 < W b c := hbc
    obtain ⟨r₁, hr₁⟩ := exists_pos_of_isPrimitive (h2 b c hWbc).1.transpose s
    obtain ⟨r, hr⟩ := ih r₁
    have hadj : (aggMatrix W A)ᵀ.supportDigraph.Adj (c, s) (b, r₁) := by
      simp only [Matrix.supportDigraph_adj, transpose_apply, aggMatrix_apply] at hr₁ ⊢
      exact mul_pos hWbc hr₁
    exact ⟨r, Relation.ReflTransGen.head hadj hr⟩

omit [Fintype V] [DecidableEq V] [Nonempty I] in
/-- Lifting a walk in `W.supportDigraph` from `u` to `v` backwards from a prescribed target
industry `r` at `u`, producing `s : I` at `v` such that `(v, s)` reaches `(u, r)` in
`(aggMatrix W A)ᵀ.supportDigraph`. -/
private lemma exists_reflTransGen_aggMatrix_transpose_to_target {W : Matrix V V ℝ}
    {A : V → V → Matrix I I ℝ} (h2 : AssumptionTwo W A) {u v : V}
    (hwalk : Relation.ReflTransGen W.supportDigraph.Adj u v) (r : I) :
    ∃ s : I, Relation.ReflTransGen (aggMatrix W A)ᵀ.supportDigraph.Adj (v, s) (u, r) := by
  induction hwalk with
  | refl => exact ⟨r, .refl⟩
  | @tail b c _ hbc ih =>
    have hWbc : 0 < W b c := hbc
    obtain ⟨r_b, hr_b⟩ := ih
    obtain ⟨s_c, hs_c⟩ := exists_pos_of_isPrimitive (h2 b c hWbc).1 r_b
    have hadj : (aggMatrix W A)ᵀ.supportDigraph.Adj (c, s_c) (b, r_b) := by
      simp only [Matrix.supportDigraph_adj, transpose_apply, aggMatrix_apply] at hs_c ⊢
      exact mul_pos hWbc hs_c
    exact ⟨s_c, Relation.ReflTransGen.head hadj hr_b⟩

/-- **Lemma 4 (part 1, `lem:c15_closed_col_in_roots`)**: under Assumptions 1 and 2 and
`HasOutRootSelfLoop W`, the in-roots of `(aggMatrix W A)ᵀ.supportDigraph` are precisely the
pairs `(i, p) : V × I` with `i ∈ outRoots W.supportDigraph`. -/
theorem inRoots_aggMatrix_transpose {W : Matrix V V ℝ} {A : V → V → Matrix I I ℝ}
    (h1 : AssumptionOne W) (h2 : AssumptionTwo W A) (hloop : HasOutRootSelfLoop W) :
    inRoots (aggMatrix W A)ᵀ.supportDigraph =
      {ip : V × I | ip.1 ∈ outRoots W.supportDigraph} := by
  ext ⟨i, p⟩
  refine ⟨fun hip j ↦ ?_, fun hi ⟨j, q⟩ ↦ ?_⟩
  · obtain ⟨q⟩ := ‹Nonempty I›
    have hwalk : Relation.ReflTransGen (aggMatrix W A)ᵀ.supportDigraph.Adj (j, q) (i, p) :=
      hip (j, q)
    have hproj : ∀ {x y : V × I},
        Relation.ReflTransGen (aggMatrix W A)ᵀ.supportDigraph.Adj x y →
          Relation.ReflTransGen W.supportDigraph.Adj y.1 x.1 := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | @tail b c _ hbc ih =>
        simp only [Matrix.supportDigraph_adj, transpose_apply] at hbc
        have hbc' : 0 < aggMatrix W A (c.1, c.2) (b.1, b.2) := hbc
        rw [aggMatrix_apply] at hbc'
        have hWpos : 0 < W c.1 b.1 := by
          by_contra hle; push Not at hle
          have h0 : W c.1 b.1 = 0 := le_antisymm hle (nonneg_of_mem_colStochastic h1.1)
          rw [h0, zero_mul, lt_self_iff_false] at hbc'
          exact hbc'
        exact Relation.ReflTransGen.head ((Matrix.supportDigraph_adj W c.1 b.1).mpr hWpos) ih
    exact hproj hwalk
  · obtain ⟨i₀, hi₀_out, hW00⟩ := hloop
    have hT00_sc : (A i₀ i₀)ᵀ.supportDigraph.IsStronglyConnected :=
      (h2 i₀ i₀ hW00).1.transpose.isIrreducible.isStronglyConnected_supportDigraph
    obtain ⟨r₁, hr₁⟩ := exists_reflTransGen_aggMatrix_transpose_of_walk h2 (hi₀_out j) q
    obtain ⟨s₀, hs₀⟩ := exists_reflTransGen_aggMatrix_transpose_to_target h2 (hi i₀) p
    have hmid : Relation.ReflTransGen (aggMatrix W A)ᵀ.supportDigraph.Adj (i₀, r₁) (i₀, s₀) :=
      reflTransGen_aggMatrix_transpose_of_selfLoop hW00 (hT00_sc r₁ s₀)
    exact (hr₁.trans hmid).trans hs₀

/-- **Lemma 4 (part 2, `lem:c15_closed_col_in_roots`)**: under Assumptions 1 and 2 and
`HasOutRootSelfLoop W`, the principal submatrix of `(aggMatrix W A)ᵀ` induced on its in-roots is
aperiodic (strongly connected and period `1`). -/
theorem isAperiodic_submatrixClass_aggMatrix_transpose {W : Matrix V V ℝ}
    {A : V → V → Matrix I I ℝ}
    (h1 : AssumptionOne W) (h2 : AssumptionTwo W A) (hloop : HasOutRootSelfLoop W)
    [Fintype (inRoots (aggMatrix W A)ᵀ.supportDigraph)] :
    IsAperiodic (Matrix.submatrixClass (aggMatrix W A)ᵀ
      (inRoots (aggMatrix W A)ᵀ.supportDigraph)) := by
  let : DecidablePred (fun ip : V × I ↦ ip ∈ inRoots (aggMatrix W A)ᵀ.supportDigraph) :=
    Classical.decPred _
  let S : Set (V × I) := inRoots (aggMatrix W A)ᵀ.supportDigraph
  have hS_eq : S = {ip : V × I | ip.1 ∈ outRoots W.supportDigraph} :=
    inRoots_aggMatrix_transpose h1 h2 hloop
  obtain ⟨i₀, hi₀_out, hW00⟩ := hloop
  obtain ⟨p₀⟩ := ‹Nonempty I›
  have hx₀_mem : (i₀, p₀) ∈ S := by rw [hS_eq]; exact hi₀_out
  have hneS : Nonempty S := ⟨⟨(i₀, p₀), hx₀_mem⟩⟩
  let B : Matrix S S ℝ := Matrix.submatrixClass (aggMatrix W A)ᵀ S
  have hWnn : ∀ u v, 0 ≤ W u v := fun u v ↦ nonneg_of_mem_colStochastic h1.1
  have hBnn : ∀ u v : S, 0 ≤ B u v := by
    intro u v
    simp only [B, Matrix.submatrixClass_apply, transpose_apply]
    rcases (hWnn v.1.1 u.1.1).eq_or_lt with h0 | hpos
    · rw [aggMatrix_apply, ← h0, zero_mul]
    · rw [aggMatrix_apply]
      exact mul_nonneg (hWnn v.1.1 u.1.1) ((h2 v.1.1 u.1.1 hpos).1.nonneg v.1.2 u.1.2)
  have hB_irr : B.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hBnn]
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · have hwalk : Relation.ReflTransGen (aggMatrix W A)ᵀ.supportDigraph.Adj u.1 v.1 :=
        v.2 u.1
      have hlift : ∀ {a b : V × I},
          Relation.ReflTransGen (aggMatrix W A)ᵀ.supportDigraph.Adj a b →
            ∀ (ha : a ∈ S) (hb : b ∈ S),
              Relation.ReflTransGen B.supportDigraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b hab
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro hb₁ hb₂
          have heq : (⟨b, hb₁⟩ : S) = ⟨b, hb₂⟩ := Subtype.ext rfl
          rw [heq]
        | @head c d hcd _ ih =>
          intro hc hb
          have hd : d ∈ S := mem_inRoots_of_adj hc hcd
          exact Relation.ReflTransGen.head (show B.supportDigraph.Adj ⟨c, hc⟩ ⟨d, hd⟩ from hcd)
            (ih hd hb)
      exact hlift hwalk u.2 v.2
    · have hsum : ∑ w : V, W w u.1.1 = 1 := sum_col_of_mem_colStochastic h1.1 u.1.1
      have hexW : ∃ w : V, 0 < W w u.1.1 := by
        by_contra hall; push Not at hall
        have h0 : ∑ w : V, W w u.1.1 = 0 :=
          Finset.sum_eq_zero fun w _ ↦ le_antisymm (hall w) (hWnn w u.1.1)
        linarith
      obtain ⟨w, hWw⟩ := hexW
      obtain ⟨q, hq⟩ := exists_pos_of_isPrimitive (h2 w u.1.1 hWw).1.transpose u.1.2
      have hadj : (aggMatrix W A)ᵀ.supportDigraph.Adj u.1 (w, q) := by
        simp only [Matrix.supportDigraph_adj, transpose_apply] at hq ⊢
        rw [aggMatrix_apply]
        exact mul_pos hWw hq
      have hv_mem : (w, q) ∈ S := mem_inRoots_of_adj u.2 hadj
      refine ⟨⟨(w, q), hv_mem⟩, ?_⟩
      simpa [B, Matrix.submatrixClass_apply] using hadj
  -- Primitivity of `(A i₀ i₀)ᵀ` produces positive diagonal entries in `B ^ m` and `B ^ (m + 1)`
  obtain ⟨_, m, hm_pos, hm_pos_all⟩ := (h2 i₀ i₀ hW00).1.transpose
  have hmem_i₀ : ∀ p : I, (i₀, p) ∈ S := fun p ↦ by rw [hS_eq]; exact hi₀_out
  have hpow_le : ∀ (t : ℕ) (p q : I),
      W i₀ i₀ ^ t * ((A i₀ i₀)ᵀ ^ t) p q ≤ (B ^ t) ⟨(i₀, p), hmem_i₀ p⟩ ⟨(i₀, q), hmem_i₀ q⟩ := by
    intro t
    induction t with
    | zero =>
      intro p q
      by_cases hpq : p = q
      · subst hpq
        rw [pow_zero, pow_zero, pow_zero, Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one]
      · have hne_sub : (⟨(i₀, p), hmem_i₀ p⟩ : S) ≠ ⟨(i₀, q), hmem_i₀ q⟩ := fun h ↦
          hpq (Prod.ext_iff.mp (Subtype.mk.inj h)).2
        rw [pow_zero, pow_zero, pow_zero, Matrix.one_apply_ne hpq, Matrix.one_apply_ne hne_sub,
          mul_zero]
    | succ t ih =>
      intro p q
      rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      have hterm_le : ∀ r : I,
          W i₀ i₀ ^ t * W i₀ i₀ * (((A i₀ i₀)ᵀ ^ t) p r * (A i₀ i₀)ᵀ r q) ≤
            (B ^ t) ⟨(i₀, p), hmem_i₀ p⟩ ⟨(i₀, r), hmem_i₀ r⟩ *
              B ⟨(i₀, r), hmem_i₀ r⟩ ⟨(i₀, q), hmem_i₀ q⟩ := by
        intro r
        have h1_nn : 0 ≤ W i₀ i₀ ^ t * ((A i₀ i₀)ᵀ ^ t) p r :=
          mul_nonneg (pow_nonneg hW00.le t)
            (pow_apply_nonneg (fun a b ↦ (h2 i₀ i₀ hW00).1.nonneg b a) t p r)
        have h2_eq : W i₀ i₀ * (A i₀ i₀)ᵀ r q =
            B ⟨(i₀, r), hmem_i₀ r⟩ ⟨(i₀, q), hmem_i₀ q⟩ := by
          simp only [B, Matrix.submatrixClass_apply, transpose_apply, aggMatrix_apply]
        have h2_nn : 0 ≤ B ⟨(i₀, r), hmem_i₀ r⟩ ⟨(i₀, q), hmem_i₀ q⟩ := hBnn _ _
        calc W i₀ i₀ ^ t * W i₀ i₀ * (((A i₀ i₀)ᵀ ^ t) p r * (A i₀ i₀)ᵀ r q)
            = (W i₀ i₀ ^ t * ((A i₀ i₀)ᵀ ^ t) p r) * (W i₀ i₀ * (A i₀ i₀)ᵀ r q) := by ring
          _ ≤ (B ^ t) ⟨(i₀, p), hmem_i₀ p⟩ ⟨(i₀, r), hmem_i₀ r⟩ *
                B ⟨(i₀, r), hmem_i₀ r⟩ ⟨(i₀, q), hmem_i₀ q⟩ := by
              rw [h2_eq]
              exact mul_le_mul (ih p r) le_rfl h2_nn (pow_apply_nonneg hBnn t _ _)
      calc ∑ r : I, W i₀ i₀ ^ t * W i₀ i₀ * (((A i₀ i₀)ᵀ ^ t) p r * (A i₀ i₀)ᵀ r q)
          ≤ ∑ r : I, (B ^ t) ⟨(i₀, p), hmem_i₀ p⟩ ⟨(i₀, r), hmem_i₀ r⟩ *
              B ⟨(i₀, r), hmem_i₀ r⟩ ⟨(i₀, q), hmem_i₀ q⟩ :=
            Finset.sum_le_sum fun r _ ↦ hterm_le r
        _ = ∑ r ∈ Finset.univ.map ⟨fun r : I ↦ (⟨(i₀, r), hmem_i₀ r⟩ : S),
              fun a b h ↦ (Prod.ext_iff.mp (Subtype.mk.inj h)).2⟩,
              (B ^ t) ⟨(i₀, p), hmem_i₀ p⟩ r * B r ⟨(i₀, q), hmem_i₀ q⟩ := by
            rw [Finset.sum_map]; rfl
        _ ≤ ∑ z : S, (B ^ t) ⟨(i₀, p), hmem_i₀ p⟩ z * B z ⟨(i₀, q), hmem_i₀ q⟩ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun z _ _ ↦ mul_nonneg (pow_apply_nonneg hBnn t _ _) (hBnn _ _)
  let x₀ : S := ⟨(i₀, p₀), hx₀_mem⟩
  have hm_diag : 0 < (B ^ m) x₀ x₀ :=
    lt_of_lt_of_le (mul_pos (pow_pos hW00 m) (hm_pos_all p₀ p₀)) (hpow_le m p₀ p₀)
  have hm1_diag : 0 < (B ^ (m + 1)) x₀ x₀ := by
    obtain ⟨r₀, hr₀⟩ := exists_pos_of_isPrimitive (h2 i₀ i₀ hW00).1 p₀
    have hA_m1 : 0 < ((A i₀ i₀)ᵀ ^ (m + 1)) p₀ p₀ := by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos'
        (fun r _ ↦ mul_nonneg
          (pow_apply_nonneg (fun a b ↦ (h2 i₀ i₀ hW00).1.nonneg b a) m p₀ r)
          ((h2 i₀ i₀ hW00).1.nonneg p₀ r))
        ⟨r₀, Finset.mem_univ _, mul_pos (hm_pos_all p₀ r₀) hr₀⟩
    exact lt_of_lt_of_le (mul_pos (pow_pos hW00 (m + 1)) hA_m1) (hpow_le (m + 1) p₀ p₀)
  have hper1 : Matrix.matrixPeriod B = 1 := by
    rw [Matrix.matrixPeriod_eq_statePeriod hB_irr x₀]
    have hdvd_m : Matrix.statePeriod B x₀ ∣ m :=
      Matrix.statePeriod_dvd_of_pow_pos hm_pos hm_diag
    have hdvd_m1 : Matrix.statePeriod B x₀ ∣ m + 1 :=
      Matrix.statePeriod_dvd_of_pow_pos (Nat.succ_pos m) hm1_diag
    have hdvd_gcd : Matrix.statePeriod B x₀ ∣ Nat.gcd m (m + 1) :=
      Nat.dvd_gcd hdvd_m hdvd_m1
    have hcop : Nat.gcd m (m + 1) = 1 := by simp
    rw [hcop] at hdvd_gcd
    exact Nat.dvd_one.mp hdvd_gcd
  exact ⟨hB_irr, hper1⟩

end LemmaFour

/-! ### 3. Asymptotic equilibrium of the closed model (Theorem 1 & Corollary 1) -/

private lemma tendsto_finset_sum_closed {α : Type*} (s : Finset α) (f : α → ℕ → ℝ) (l : α → ℝ)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (l a))) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (𝓝 (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

section TheoremOne

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I]

/-- **Theorem 1 (`thm:c15_closed_IO_model`)**: for the closed networked input–output model
under Assumptions 1 and 2 and `HasOutRootSelfLoop W`, there exists a unique nonnegative normalized
right `1`-eigenvector `γ : V × I → ℝ` of `aggMatrix W A` (`∑ ip, γ ip = 1`), strictly positive
precisely on `outRoots W.supportDigraph ×ˢ Set.univ`, and from any initial state `x₀`,
`orbit W A y x₀ k → (∑ ip, x₀ ip) • γ` as `k → ∞`. -/
theorem closed_model_tendsto {W : Matrix V V ℝ} {A : V → V → Matrix I I ℝ}
    {y : V × I → ℝ}
    (h1 : AssumptionOne W) (h2 : AssumptionTwo W A) (hloop : HasOutRootSelfLoop W)
    (hclosed : ClosedModelHyp W A y) (x₀ : V × I → ℝ) :
    ∃! γ : V × I → ℝ, (∀ ip, 0 ≤ γ ip) ∧ (∑ ip, γ ip = 1) ∧
      aggMatrix W A *ᵥ γ = γ ∧
      (∀ ip, 0 < γ ip ↔ ip.1 ∈ outRoots W.supportDigraph) ∧
      Tendsto (fun k : ℕ ↦ orbit W A y x₀ k) atTop (𝓝 ((∑ ip, x₀ ip) • γ)) := by
  let : DecidablePred (fun ip : V × I ↦ ip ∈ outRoots (aggMatrix W A).supportDigraph) :=
    Classical.decPred _
  let : DecidablePred (fun ip : V × I ↦ ip ∈ inRoots (aggMatrix W A)ᵀ.supportDigraph) :=
    Classical.decPred _
  have hsto : aggMatrix W A ∈ colStochastic ℝ (V × I) :=
    closed_aggMatrix_mem_colStochastic h1 h2 hclosed
  have hrootsT : inRoots (aggMatrix W A)ᵀ.supportDigraph =
      {ip : V × I | ip.1 ∈ outRoots W.supportDigraph} :=
    inRoots_aggMatrix_transpose h1 h2 hloop
  have hroots : outRoots (aggMatrix W A).supportDigraph =
      {ip : V × I | ip.1 ∈ outRoots W.supportDigraph} := by
    rw [← hrootsT, Matrix.supportDigraph_transpose, inRoots_reverse]
  obtain ⟨i₀, hi₀_out, _⟩ := id hloop
  obtain ⟨p₀⟩ := ‹Nonempty I›
  have hne : (outRoots (aggMatrix W A).supportDigraph).Nonempty :=
    ⟨(i₀, p₀), by rw [hroots]; exact hi₀_out⟩
  have haperT : IsAperiodic (Matrix.submatrixClass (aggMatrix W A)ᵀ
      (inRoots (aggMatrix W A)ᵀ.supportDigraph)) :=
    isAperiodic_submatrixClass_aggMatrix_transpose h1 h2 hloop
  let e : outRoots (aggMatrix W A).supportDigraph ≃
      inRoots (aggMatrix W A)ᵀ.supportDigraph :=
    { toFun := fun x ↦ ⟨x.1, hrootsT.symm ▸ (hroots ▸ x.2)⟩
      invFun := fun x ↦ ⟨x.1, hroots.symm ▸ (hrootsT ▸ x.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let B₁ : Matrix (outRoots (aggMatrix W A).supportDigraph)
      (outRoots (aggMatrix W A).supportDigraph) ℝ :=
    Matrix.submatrixClass (aggMatrix W A) (outRoots (aggMatrix W A).supportDigraph)
  let B₂ : Matrix (inRoots (aggMatrix W A)ᵀ.supportDigraph)
      (inRoots (aggMatrix W A)ᵀ.supportDigraph) ℝ :=
    Matrix.submatrixClass (aggMatrix W A)ᵀ (inRoots (aggMatrix W A)ᵀ.supportDigraph)
  have hB₁_entry : ∀ i j, B₁ i j = B₂ᵀ (e i) (e j) := fun _ _ ↦ rfl
  have hB₁_pow : ∀ (k : ℕ) i j, (B₁ ^ k) i j = ((B₂ᵀ) ^ k) (e i) (e j) := by
    intro k
    induction k with
    | zero =>
      intro i j
      by_cases hij : i = j
      · subst hij; rw [pow_zero, pow_zero, Matrix.one_apply_eq, Matrix.one_apply_eq]
      · have heij : e i ≠ e j := e.injective.ne hij
        rw [pow_zero, pow_zero, Matrix.one_apply_ne hij, Matrix.one_apply_ne heij]
    | succ k ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [ih i m, hB₁_entry m j]
  have hB₁_nn : ∀ i j, 0 ≤ B₁ i j := fun i j ↦ nonneg_of_mem_colStochastic hsto
  have hB₁_irr : B₁.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hB₁_nn]
    intro i j
    obtain ⟨m, hm1, hm⟩ := haperT.1.transpose.hasAccess (e i) (e j)
    exact ⟨m, hm1, by rw [hB₁_pow]; exact hm⟩
  have hB₁_per : Matrix.matrixPeriod B₁ = 1 := by
    obtain ⟨i₀'⟩ := hne.to_subtype
    rw [Matrix.matrixPeriod_eq_statePeriod hB₁_irr i₀']
    refine Nat.dvd_antisymm ?_ (one_dvd _)
    rw [← haperT.2, Matrix.matrixPeriod_eq_statePeriod haperT.1 (e i₀'), Matrix.dvd_statePeriod_iff]
    intro k hk1 hk
    have hT_pos : 0 < ((B₂ᵀ) ^ k) (e i₀') (e i₀') := by
      simpa only [← transpose_pow, transpose_apply] using hk
    rw [← hB₁_pow] at hT_pos
    exact Matrix.statePeriod_dvd_of_pow_pos hk1 hT_pos
  have haper : IsAperiodic (Matrix.submatrixClass (aggMatrix W A)
      (outRoots (aggMatrix W A).supportDigraph)) := by
    dsimp only [B₁] at hB₁_irr hB₁_per
    exact ⟨hB₁_irr, hB₁_per⟩
  obtain ⟨γ, ⟨hγ_nn, hγ_sum, hAγ, hγ_supp, hpow_lim⟩, _⟩ :=
    tendsto_pow_colStochastic_outRoot hsto hne haper
  have horb_eq : ∀ k : ℕ, orbit W A y x₀ k = (aggMatrix W A ^ k) *ᵥ x₀ := by
    intro k
    rw [hclosed.2, orbit_closed_eq]
  have hlim : Tendsto (fun k : ℕ ↦ orbit W A y x₀ k) atTop (𝓝 ((∑ ip, x₀ ip) • γ)) := by
    simp_rw [horb_eq]
    refine tendsto_pi_nhds.mpr fun ip ↦ ?_
    have hrow := tendsto_pi_nhds.mp hpow_lim ip
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hsum : Tendsto (fun k : ℕ ↦ ∑ jq : V × I, (aggMatrix W A ^ k) ip jq * x₀ jq)
        atTop (𝓝 (∑ jq : V × I, Matrix.vecMulVec γ 1 ip jq * x₀ jq)) :=
      tendsto_finset_sum_closed Finset.univ (fun jq k ↦ (aggMatrix W A ^ k) ip jq * x₀ jq)
        (fun jq ↦ Matrix.vecMulVec γ 1 ip jq * x₀ jq)
        fun jq _ ↦ (tendsto_pi_nhds.mp hrow jq).mul_const (x₀ jq)
    convert hsum using 2
    simp only [Matrix.vecMulVec_apply, Pi.one_apply, mul_one, Finset.mul_sum, mul_comm]
  refine ⟨γ, ⟨hγ_nn, hγ_sum, hAγ, fun ip ↦ (hγ_supp ip).trans (by rw [hroots]; rfl), hlim⟩,
    fun γ' ⟨hγ'_nn, hγ'_sum, hAγ', hγ'_supp, _⟩ ↦ ?_⟩
  have hpow_eq : ∀ k : ℕ, (aggMatrix W A ^ k) *ᵥ γ' = γ' := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hAγ']
  ext ip
  have h1 : Tendsto (fun k : ℕ ↦ ((aggMatrix W A ^ k) *ᵥ γ') ip) atTop (𝓝 (γ' ip)) := by
    simp [hpow_eq]
  have h2 : Tendsto (fun k : ℕ ↦ ((aggMatrix W A ^ k) *ᵥ γ') ip) atTop
      (𝓝 ((Matrix.vecMulVec γ 1 *ᵥ γ') ip)) := by
    simp only [mulVec, dotProduct]
    exact tendsto_finset_sum_closed Finset.univ
      (fun jq k ↦ (aggMatrix W A ^ k) ip jq * γ' jq)
      (fun jq ↦ Matrix.vecMulVec γ 1 ip jq * γ' jq)
      fun jq _ ↦ ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hpow_lim ip)) jq).mul_const (γ' jq)
  have heq := tendsto_nhds_unique h1 h2
  simpa [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.one_apply, ← Finset.mul_sum,
    hγ'_sum] using heq

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I] in
/-- When all edge matrices coincide with a fixed matrix `A₀ : Matrix I I ℝ`, `aggMatrix` factors
as the Kronecker product `W ⊗ₖ A₀`. -/
theorem aggMatrix_const_eq_kronecker (W : Matrix V V ℝ) (A₀ : Matrix I I ℝ) :
    aggMatrix W (fun _ _ ↦ A₀) = W ⊗ₖ A₀ := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp [aggMatrix_apply]

/-- **Corollary 1 (`cor:c15_1`, network with uniform input–output matrix)**: if every edge
carries the same primitive column-stochastic matrix `A₀ : Matrix I I ℝ`, `AssumptionOne W` holds,
and `y = 0`, then
`orbit W (fun _ _ ↦ A₀) y x₀ k → (∑ ip, x₀ ip) • (fun ip ↦ ω ip.1 * γ ip.2)`, where `ω` is the
unique normalized nonnegative right `1`-eigenvector of `W` (`ω > 0` on `outRoots W.supportDigraph`),
`γ` is the unique normalized right `1`-eigenvector of `A₀` (`γ > 0`), and `fun ip ↦ ω ip.1 * γ ip.2`
is the unique normalized nonnegative right `1`-eigenvector of `aggMatrix W (fun _ _ ↦ A₀)`. -/
theorem closed_model_uniform_matrix_tendsto {W : Matrix V V ℝ} {A₀ : Matrix I I ℝ}
    {y : V × I → ℝ}
    (h1 : AssumptionOne W)
    (hA_sto : A₀ ∈ colStochastic ℝ I) (hA_prim : A₀.IsPrimitive)
    (hy : y = 0) (x₀ : V × I → ℝ) :
    ∃ (ω : V → ℝ) (γ : I → ℝ),
      (∀ i, 0 ≤ ω i) ∧ (∑ i, ω i = 1) ∧ W *ᵥ ω = ω ∧
      (∀ i, 0 < ω i ↔ i ∈ outRoots W.supportDigraph) ∧
      (∀ ω' : V → ℝ, (∀ i, 0 ≤ ω' i) → (∑ i, ω' i = 1) → W *ᵥ ω' = ω' → ω' = ω) ∧
      (∀ p, 0 < γ p) ∧ (∑ p, γ p = 1) ∧ A₀ *ᵥ γ = γ ∧
      (∀ γ' : I → ℝ, (∑ p, γ' p = 1) → A₀ *ᵥ γ' = γ' → γ' = γ) ∧
      aggMatrix W (fun _ _ ↦ A₀) *ᵥ (fun ip ↦ ω ip.1 * γ ip.2) =
        (fun ip ↦ ω ip.1 * γ ip.2) ∧
      (∀ η : V × I → ℝ, (∀ ip, 0 ≤ η ip) → (∑ ip, η ip = 1) →
        aggMatrix W (fun _ _ ↦ A₀) *ᵥ η = η → η = fun ip ↦ ω ip.1 * γ ip.2) ∧
      Tendsto (fun k : ℕ ↦ orbit W (fun _ _ ↦ A₀) y x₀ k) atTop
        (𝓝 ((∑ ip, x₀ ip) • fun ip ↦ ω ip.1 * γ ip.2)) := by
  let : DecidablePred (fun v : V ↦ v ∈ outRoots W.supportDigraph) := Classical.decPred _
  obtain ⟨ω, ⟨hω_nn, hω_sum, hWω, hω_supp, hW_lim⟩, _⟩ :=
    tendsto_pow_colStochastic_outRoot h1.1 h1.2.1 (h1.isAperiodic_outRoots)
  obtain ⟨γ, ⟨hγ_pos, hγ_sum, hAγ, _, hA_lim⟩, hγ_uniq⟩ :=
    perronFrobenius_colStochastic_primitive hA_sto hA_prim
  obtain ⟨_, _, _, _, γ₀, ⟨hγ₀_pos, hγ₀_sum, hγ₀A, hγ₀_scale⟩, _⟩ :=
    perronFrobenius_colStochastic_irreducible hA_sto hA_prim.isIrreducible
  have hγ_eq_γ₀ : γ = γ₀ := (hγ_uniq γ₀ ⟨hγ₀_pos, hγ₀_sum, hγ₀A,
    fun μ hμ hμ1 ↦ by
      simpa using hA_prim.norm_lt_of_mem_spectrum hγ₀_pos (by rwa [one_smul]) hμ
        (by simpa using hμ1),
    by
      have hlim₀ := hA_lim
      obtain ⟨c, hc⟩ := hγ₀_scale γ hAγ
      have hc1 : c = 1 := by
        have hs := congrArg (Finset.sum Finset.univ) hc
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          hγ_sum, hγ₀_sum, mul_one] at hs
        exact hs.symm
      rw [hc, hc1, one_smul] at hlim₀
      exact hlim₀⟩).symm
  have hγ_all_uniq : ∀ γ' : I → ℝ, (∑ p, γ' p = 1) → A₀ *ᵥ γ' = γ' → γ' = γ := by
    intro γ' hγ'_sum hAγ'
    obtain ⟨c, hc⟩ := hγ₀_scale γ' hAγ'
    have hc1 : c = 1 := by
      have hs := congrArg (Finset.sum Finset.univ) hc
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        hγ'_sum, hγ₀_sum, mul_one] at hs
      exact hs.symm
    rw [hc, hc1, one_smul, hγ_eq_γ₀]
  have hω_all_uniq : ∀ ω' : V → ℝ, (∀ i, 0 ≤ ω' i) → (∑ i, ω' i = 1) →
      W *ᵥ ω' = ω' → ω' = ω := by
    intro ω' _ hω'_sum hWω'
    have hpow_ω : ∀ k : ℕ, (W ^ k) *ᵥ ω' = ω' := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hWω']
    ext i
    have h1_lim : Tendsto (fun k : ℕ ↦ ((W ^ k) *ᵥ ω') i) atTop (𝓝 (ω' i)) := by
      simp [hpow_ω]
    have h2_lim : Tendsto (fun k : ℕ ↦ ((W ^ k) *ᵥ ω') i) atTop (𝓝 (ω i)) := by
      simp only [mulVec, dotProduct]
      have hsum := tendsto_finset_sum_closed Finset.univ
        (fun j k ↦ (W ^ k) i j * ω' j)
        (fun j ↦ ω i * ω' j)
        fun j _ ↦ by
          have hj := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW_lim i)) j
          simpa [Matrix.vecMulVec_apply] using hj.mul_const (ω' j)
      convert hsum using 2
      rw [← Finset.mul_sum, hω'_sum, mul_one]
    exact tendsto_nhds_unique h1_lim h2_lim
  have hkron : aggMatrix W (fun _ _ ↦ A₀) = W ⊗ₖ A₀ := aggMatrix_const_eq_kronecker W A₀
  have heig : aggMatrix W (fun _ _ ↦ A₀) *ᵥ (fun ip ↦ ω ip.1 * γ ip.2) =
      (fun ip ↦ ω ip.1 * γ ip.2) := by
    ext ⟨i, p⟩
    have hWi : ∑ j : V, W i j * ω j = ω i := congrFun hWω i
    have hAp : ∑ q : I, A₀ p q * γ q = γ p := congrFun hAγ p
    simp only [mulVec, dotProduct, aggMatrix_apply, Fintype.sum_prod_type]
    calc ∑ j : V, ∑ q : I, W i j * A₀ p q * (ω j * γ q)
        = ∑ j : V, W i j * ω j * ∑ q : I, A₀ p q * γ q := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = (∑ j : V, W i j * ω j) * (∑ q : I, A₀ p q * γ q) :=
          (Finset.sum_mul _ _ _).symm
      _ = ω i * γ p := by rw [hWi, hAp]
  have hpow_kron : ∀ k : ℕ, aggMatrix W (fun _ _ ↦ A₀) ^ k = (W ^ k) ⊗ₖ (A₀ ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, ih, hkron, Matrix.mul_kronecker_mul]
  have hpow_lim : ∀ (ip jq : V × I),
      Tendsto (fun k : ℕ ↦ (aggMatrix W (fun _ _ ↦ A₀) ^ k) ip jq) atTop
        (𝓝 (ω ip.1 * γ ip.2)) := by
    intro ⟨i, p⟩ ⟨j, q⟩
    simp_rw [hpow_kron, kroneckerMap_apply]
    have h1_lim := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW_lim i)) j
    have h2_lim := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA_lim p)) q
    simpa [Matrix.vecMulVec_apply] using h1_lim.mul h2_lim
  have heta_uniq : ∀ η : V × I → ℝ, (∀ ip, 0 ≤ η ip) → (∑ ip, η ip = 1) →
      aggMatrix W (fun _ _ ↦ A₀) *ᵥ η = η → η = fun ip ↦ ω ip.1 * γ ip.2 := by
    intro η _ hη_sum hAη
    have hpow_η : ∀ k : ℕ, (aggMatrix W (fun _ _ ↦ A₀) ^ k) *ᵥ η = η := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hAη]
    ext ip
    have h1_lim : Tendsto (fun k : ℕ ↦ ((aggMatrix W (fun _ _ ↦ A₀) ^ k) *ᵥ η) ip) atTop
        (𝓝 (η ip)) := by simp [hpow_η]
    have h2_lim : Tendsto (fun k : ℕ ↦ ((aggMatrix W (fun _ _ ↦ A₀) ^ k) *ᵥ η) ip) atTop
        (𝓝 (ω ip.1 * γ ip.2)) := by
      simp only [mulVec, dotProduct]
      have hsum := tendsto_finset_sum_closed Finset.univ
        (fun jq k ↦ (aggMatrix W (fun _ _ ↦ A₀) ^ k) ip jq * η jq)
        (fun jq ↦ (ω ip.1 * γ ip.2) * η jq)
        fun jq _ ↦ (hpow_lim ip jq).mul_const (η jq)
      convert hsum using 2
      rw [← Finset.mul_sum, hη_sum, mul_one]
    exact tendsto_nhds_unique h1_lim h2_lim
  have hlim : Tendsto (fun k : ℕ ↦ orbit W (fun _ _ ↦ A₀) y x₀ k) atTop
      (𝓝 ((∑ ip, x₀ ip) • fun ip ↦ ω ip.1 * γ ip.2)) := by
    have horb : ∀ k : ℕ, orbit W (fun _ _ ↦ A₀) y x₀ k =
        ((W ^ k) ⊗ₖ (A₀ ^ k)) *ᵥ x₀ := fun k ↦ by
      rw [hy, orbit_closed_eq, hpow_kron]
    simp_rw [horb]
    refine tendsto_pi_nhds.mpr fun ⟨i, p⟩ ↦ ?_
    simp only [mulVec, dotProduct, kroneckerMap_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : Tendsto (fun k : ℕ ↦ ∑ jq : V × I, (W ^ k) i jq.1 * (A₀ ^ k) p jq.2 * x₀ jq)
        atTop (𝓝 (∑ jq : V × I, (Matrix.vecMulVec ω 1 i jq.1 *
          Matrix.vecMulVec γ 1 p jq.2) * x₀ jq)) := by
      refine tendsto_finset_sum_closed Finset.univ
        (fun jq k ↦ (W ^ k) i jq.1 * (A₀ ^ k) p jq.2 * x₀ jq)
        (fun jq ↦ (Matrix.vecMulVec ω 1 i jq.1 * Matrix.vecMulVec γ 1 p jq.2) * x₀ jq)
        fun jq _ ↦ ?_
      have h1_lim := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW_lim i)) jq.1
      have h2_lim := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA_lim p)) jq.2
      exact (h1_lim.mul h2_lim).mul_const (x₀ jq)
    convert hsum using 2
    simp only [Matrix.vecMulVec_apply, Pi.one_apply, mul_one, Finset.sum_mul]
    exact Finset.sum_congr rfl fun jq _ ↦ by ring
  exact ⟨ω, γ, hω_nn, hω_sum, hWω, hω_supp, hω_all_uniq,
    hγ_pos, hγ_sum, hAγ, hγ_all_uniq, heig, heta_uniq, hlim⟩

end TheoremOne

/-! ### 4. PageRank damping regularization (Remark 1) -/

section PageRankRemark

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- PageRank damping perturbation `B_{ij} = (1 - m) A_{ij} + (m / d) J_d` (`Remark 1`).
Note that in `draft.tex`, `(1 - m) A_{ij} + (m / d) I_d` is only positive on the diagonal,
whereas `(1 - m) A_{ij} + (m / d) J_d` (with all-ones matrix `J_d`) is strictly positive everywhere
and column-stochastic; here we define the all-ones damping matrix `(1 - m) A + (m / d) J_d`. -/
noncomputable def pageRankReg (m : ℝ) (A : Matrix I I ℝ) : Matrix I I ℝ :=
  (1 - m) • A + (m / (Fintype.card I : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)

omit [DecidableEq I] in
/-- Entrywise evaluation of `pageRankReg m A`. -/
theorem pageRankReg_apply (m : ℝ) (A : Matrix I I ℝ) (p q : I) :
    pageRankReg m A p q = (1 - m) * A p q + m / (Fintype.card I : ℝ) := by
  simp [pageRankReg]

/-- For `m ∈ [0, 1]` and column-stochastic `A` on a nonempty index type, `pageRankReg m A` is
column-stochastic. -/
theorem pageRankReg_mem_colStochastic [Nonempty I] {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    {A : Matrix I I ℝ} (hA : A ∈ colStochastic ℝ I) :
    pageRankReg m A ∈ colStochastic ℝ I := by
  rw [mem_colStochastic_iff_sum]
  have hd : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun p q ↦ ?_, fun q ↦ ?_⟩
  · rw [pageRankReg_apply]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hm1) (nonneg_of_mem_colStochastic hA))
      (div_nonneg hm0 hd.le)
  · simp only [pageRankReg_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_col_of_mem_colStochastic hA q, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hd.ne']
    ring

/-- For `m ∈ (0, 1)` and nonnegative `A` on a nonempty index type, `pageRankReg m A` is strictly
entrywise positive and therefore primitive. -/
theorem pageRankReg_isPrimitive [Nonempty I] {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {A : Matrix I I ℝ} (hA : ∀ p q, 0 ≤ A p q) :
    (pageRankReg m A).IsPrimitive := by
  have hd : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : ∀ p q, 0 < pageRankReg m A p q := fun p q ↦ by
    rw [pageRankReg_apply]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hm1) (hA p q)) (div_pos hm0 hd)
  refine ⟨fun p q ↦ (hpos p q).le, 1, zero_lt_one, fun p q ↦ ?_⟩
  simpa using hpos p q

end PageRankRemark

end Papers.arxiv_2412_13564
