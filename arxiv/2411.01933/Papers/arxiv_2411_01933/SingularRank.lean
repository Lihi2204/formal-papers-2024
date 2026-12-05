/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Eva A. Gallardo-Gutiérrez,
   "Invariant subspaces for finite index shifts in Hardy spaces", arXiv:2411.01933,
   https://arxiv.org/abs/2411.01933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2411_01933.DeterminantalOps

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Singular $H^\infty$-Matrices: Rank, Kronecker's Theorem, $\mathcal{R}(A)$, and $\mathcal{N}_{A,J}$

Second part of Section 3 of Bracci and Gallardo-Gutiérrez, *Invariant subspaces for finite index
shifts in Hardy spaces*, `arXiv:2411.01933`: holomorphic matrix rank (Definition 3.8), Kronecker's
bordering theorem and invariance under reduction (Remarks 3.9–3.10), the rank subspace
$\mathcal{R}(A)$ and Lemma 3.12 (Definition 3.11), good multi-indices $\mathcal{J}_J(\hat A)$
(Definition 3.13), the minor inner gcd $\varphi_{J, A}$ (Definition 3.15), and the associated
closed $S$-invariant space $\mathcal{N}_{A, J}$ (Definition 3.16).

## Main declarations

- `Papers.arxiv_2411_01933.HasMatrixRank` (Definition 3.8),
  `Papers.arxiv_2411_01933.exists_hasMatrixRank`.
- `Papers.arxiv_2411_01933.hasMatrixRank_eq_full_iff_det_ne_zero`,
  `Papers.arxiv_2411_01933.hasMatrixRank_iff_kronecker` (Remark 3.9).
- `Papers.arxiv_2411_01933.hasMatrixRank_zero_iff`,
  `Papers.arxiv_2411_01933.hasMatrixRank_reducedMatrix_iff` (Remark 3.10).
- `Papers.arxiv_2411_01933.augmentedEval`, `Papers.arxiv_2411_01933.minorBorderMatrix`,
  `Papers.arxiv_2411_01933.rankSubspace` (Definition 3.11),
  `Papers.arxiv_2411_01933.mem_rankSubspace_iff_bordering`,
  `Papers.arxiv_2411_01933.mem_rankSubspace_iff_rank_eq`,
  `Papers.arxiv_2411_01933.isDetSpaceZero_rankSubspace`,
  `Papers.arxiv_2411_01933.isShiftInvariant_rankSubspace` (Lemma 3.12).
- `Papers.arxiv_2411_01933.goodRowSet`, `Papers.arxiv_2411_01933.IsGoodMultiIndex`,
  `Papers.arxiv_2411_01933.exists_isGoodMultiIndex` (Definition 3.13).
- `Papers.arxiv_2411_01933.goodMinorGcd` (Definition 3.15),
  `Papers.arxiv_2411_01933.subspaceNAJ` (Definition 3.16),
  `Papers.arxiv_2411_01933.isShiftInvariant_subspaceNAJ`.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_01933

open Complex DeBrangesRovnyak Matrix Metric Set Submodule TauCeti

/-! ### 1. Matrix rank and Kronecker's bordering theorem (Def. 3.8, Remarks 3.9–3.10) -/

/-- A matrix $B \in \mathcal{M}_\infty(m \times n)$ has *rank* $k$ if $\mathrm{rank}(B(z)) \le k$
for all $z \in \mathbb{D}$ and $\mathrm{rank}(B(z_0)) = k$ for some $z_0 \in \mathbb{D}$
(Definition 3.8). -/
def HasMatrixRank {m n : ℕ} (B : MatrixHInfty m n) (k : ℕ) : Prop :=
  (∀ z ∈ Metric.ball (0 : ℂ) 1, (matrixEval B z).rank ≤ k) ∧
    ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, (matrixEval B z₀).rank = k

theorem hasMatrixRank_def {m n : ℕ} (B : MatrixHInfty m n) (k : ℕ) :
    HasMatrixRank B k = ((∀ z ∈ Metric.ball (0 : ℂ) 1, (matrixEval B z).rank ≤ k) ∧
      ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, (matrixEval B z₀).rank = k) := by rfl

@[simp] theorem hasMatrixRank_iff {m n : ℕ} {B : MatrixHInfty m n} {k : ℕ} :
    HasMatrixRank B k ↔ (∀ z ∈ Metric.ball (0 : ℂ) 1, (matrixEval B z).rank ≤ k) ∧
      ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, (matrixEval B z₀).rank = k := by rfl

/-- Uniqueness of matrix rank. -/
theorem HasMatrixRank.unique {m n k₁ k₂ : ℕ} {B : MatrixHInfty m n}
    (h₁ : HasMatrixRank B k₁) (h₂ : HasMatrixRank B k₂) : k₁ = k₂ := by
  rcases h₁ with ⟨hle₁, z₁, hz₁, heq₁⟩
  rcases h₂ with ⟨hle₂, z₂, hz₂, heq₂⟩
  exact le_antisymm (heq₁ ▸ hle₂ z₁ hz₁) (heq₂ ▸ hle₁ z₂ hz₂)

/-- Every matrix $B \in \mathcal{M}_\infty(m \times n)$ has a rank $k \le \min(m, n)$. -/
theorem exists_hasMatrixRank {m n : ℕ} (B : MatrixHInfty m n) :
    ∃ k : ℕ, k ≤ min m n ∧ HasMatrixRank B k := by
  let S : Set ℕ := {r : ℕ | ∃ z ∈ Metric.ball (0 : ℂ) 1, (matrixEval B z).rank = r}
  have hSne : S.Nonempty := ⟨(matrixEval B 0).rank, 0, mem_ball_self zero_lt_one, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨min m n, ?_⟩
    rintro r ⟨z, _, rfl⟩
    exact le_min (Matrix.rank_le_height (matrixEval B z)) (Matrix.rank_le_width (matrixEval B z))
  let k := sSup S
  have hk_mem : k ∈ S := Nat.sSup_mem hSne hSbdd
  refine ⟨k, csSup_le hSne fun r hr ↦ ?_, fun z hz ↦ le_csSup hSbdd ⟨z, hz, rfl⟩, hk_mem⟩
  rcases hr with ⟨z, _, rfl⟩
  exact le_min (Matrix.rank_le_height (matrixEval B z)) (Matrix.rank_le_width (matrixEval B z))

/-- Pointwise evaluation commutes with taking a submatrix. -/
private lemma matrixEval_submatrix {m n k l : ℕ} (B : MatrixHInfty m n)
    (r : Fin k → Fin m) (c : Fin l → Fin n) (z : ℂ) :
    (matrixEval B z).submatrix r c = matrixEval (B.submatrix r c) z := by
  ext i j; simp

/-- The strictly increasing successor embedding `Fin d ↪o Fin (d + 1)`. -/
private def succEmb (d : ℕ) : StrictlyInc d (d + 1) :=
  OrderEmbedding.ofStrictMono Fin.succ (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)

private lemma succEmb_apply (d : ℕ) (i : Fin d) : succEmb d i = i.succ := rfl

/-- Prepending `0` to `Fin.succ ∘ S` yields a strictly increasing embedding
`Fin (k + 1) ↪o Fin (d + 1)`. -/
private def consZeroSucc {k d : ℕ} (S : StrictlyInc k d) : StrictlyInc (k + 1) (d + 1) :=
  OrderEmbedding.ofStrictMono (Fin.cons (0 : Fin (d + 1)) (Fin.succ ∘ S)) fun a b hab ↦ by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ b' => exact Fin.succ_pos (S b')
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b' =>
        simp only [Fin.cons_succ, Function.comp_apply, Fin.succ_lt_succ_iff]
        exact S.strictMono (Fin.succ_lt_succ_iff.mp hab)

private lemma consZeroSucc_zero {k d : ℕ} (S : StrictlyInc k d) :
    consZeroSucc S 0 = 0 := rfl

private lemma consZeroSucc_succ {k d : ℕ} (S : StrictlyInc k d) (i : Fin k) :
    consZeroSucc S i.succ = (S i).succ := rfl

/-- The only strictly increasing map `Fin d → Fin d` is the identity. -/
private lemma strictlyInc_self_eq_refl {d : ℕ} (S : StrictlyInc d d) : S = strictlyIncRefl d := by
  have hle_nat : ∀ (n : ℕ) (hn : n < d), n ≤ (S ⟨n, hn⟩).val := fun n ↦ by
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hprev := ih (Nat.lt_of_succ_lt hn)
      have hlt : (S ⟨n, Nat.lt_of_succ_lt hn⟩).val < (S ⟨n + 1, hn⟩).val :=
        S.strictMono
          (show (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin d) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
      omega
  have hle : ∀ i : Fin d, i.val ≤ (S i).val := fun i ↦ hle_nat i.val i.isLt
  let e : Equiv.Perm (Fin d) :=
    Equiv.ofBijective S ((Finite.injective_iff_bijective).mp S.injective)
  have hsum : ∑ i : Fin d, (S i).val = ∑ i : Fin d, i.val :=
    Equiv.sum_comp e (fun i : Fin d ↦ i.val)
  apply RelEmbedding.ext
  intro i
  apply Fin.ext
  by_contra hne
  have hlt : i.val < (S i).val := lt_of_le_of_ne (hle i) (Ne.symm hne)
  have hstrict : ∑ j : Fin d, j.val < ∑ j : Fin d, (S j).val :=
    Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
  omega

/-- Extract `k` strictly increasing row indices whose rows in `M` are linearly independent
whenever `k ≤ M.rank`. -/
private lemma exists_strictlyInc_linearIndependent_rows {m n k : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) (hk : k ≤ M.rank) :
    ∃ S : StrictlyInc k m, LinearIndependent ℂ (fun i : Fin k ↦ M (S i)) := by
  classical
  have hrow_rank : k ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range M)) := by
    have h1 : M.rank = Mᵀ.rank := (Matrix.rank_transpose M).symm
    rw [h1, Matrix.rank_eq_finrank_span_cols] at hk
    have hcol : Set.range Mᵀ.col = Set.range M := rfl
    rwa [hcol] at hk
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℂ (Set.range M)
  have ht_fin : t.Finite := (Set.finite_range M).subset ht_sub
  have hcard_ge : k ≤ ht_fin.toFinset.card := by
    have hli_fin : LinearIndependent ℂ (fun x : ht_fin.toFinset ↦ (x : Fin n → ℂ)) := by
      let e : ht_fin.toFinset ≃ t :=
        { toFun := fun x ↦ ⟨x.1, ht_fin.mem_toFinset.mp x.2⟩
          invFun := fun x ↦ ⟨x.1, ht_fin.mem_toFinset.mpr x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact ht_li.comp e e.injective
    have hrange_eq : Set.range (fun x : ht_fin.toFinset ↦ (x : Fin n → ℂ)) = t := by
      ext v; simp [ht_fin.mem_toFinset]
    have hfr : Module.finrank ℂ (Submodule.span ℂ t) = ht_fin.toFinset.card := by
      have hspan_r : Submodule.span ℂ (Set.range (fun x : ht_fin.toFinset ↦ (x : Fin n → ℂ))) =
          Submodule.span ℂ t := by rw [hrange_eq]
      rw [← hspan_r, finrank_span_eq_card hli_fin, Fintype.card_coe]
    rw [← ht_span, hfr] at hrow_rank
    exact hrow_rank
  obtain ⟨u, hu_sub, hu_card⟩ := Finset.exists_subset_card_eq hcard_ge
  have hchoose : ∀ x : u, ∃ i : Fin m, M i = x.1 := fun x ↦
    ht_sub (ht_fin.mem_toFinset.mp (hu_sub x.2))
  choose f hf using hchoose
  have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ Subtype.ext <| by
    rw [← hf x₁, ← hf x₂, h]
  let s : Finset (Fin m) := Finset.univ.image f
  have hs_card : s.card = k := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe, hu_card]
  let S : StrictlyInc k m := s.orderEmbOfFin hs_card
  refine ⟨S, ?_⟩
  have hS_pre : ∀ r : Fin k, ∃ x : u, f x = S r := fun r ↦ by
    have hmem : S r ∈ s := s.orderEmbOfFin_mem hs_card r
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  choose g hg using hS_pre
  have hg_inj : Function.Injective g := fun r₁ r₂ h ↦ S.injective (by rw [← hg r₁, ← hg r₂, h])
  have hcomp : (fun r : Fin k ↦ M (S r)) =
      (fun x : t ↦ (x : Fin n → ℂ)) ∘ (fun r : Fin k ↦ ⟨(g r).1, ht_fin.mem_toFinset.mp
        (hu_sub (g r).2)⟩) := by
    ext r j
    change M (S r) j = (g r).1 j
    rw [← hg r, hf (g r)]
  rw [hcomp]
  exact ht_li.comp _ fun r₁ r₂ h ↦ hg_inj (Subtype.ext (congrArg (fun x : t ↦ x.1) h))

/-- A matrix over $\mathbb{C}$ has rank $\ge k$ iff it has a $k \times k$ submatrix with nonzero
determinant. -/
private lemma matrix_rank_ge_iff_exists_minor_det_ne_zero {m n k : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) :
    k ≤ M.rank ↔ ∃ (S : StrictlyInc k m) (J : StrictlyInc k n), (M.submatrix S J).det ≠ 0 := by
  constructor
  · intro hk
    obtain ⟨S, hS_li⟩ := exists_strictlyInc_linearIndependent_rows M hk
    have hsub_rank : k ≤ (M.submatrix S id)ᵀ.rank := by
      rw [Matrix.rank_eq_finrank_span_cols]
      have hcol : (fun i : Fin k ↦ (M.submatrix S id)ᵀ.col i) = (fun i : Fin k ↦ M (S i)) := rfl
      rw [← hcol] at hS_li
      rw [finrank_span_eq_card hS_li, Fintype.card_fin]
    obtain ⟨J, hJ_li⟩ := exists_strictlyInc_linearIndependent_rows (M.submatrix S id)ᵀ hsub_rank
    refine ⟨S, J, ?_⟩
    have hrows_li : LinearIndependent ℂ (M.submatrix S J)ᵀ.row := hJ_li
    have hunit : IsUnit (M.submatrix S J)ᵀ := Matrix.linearIndependent_row_iff_isUnit.mp hrows_li
    have hdet_ne : (M.submatrix S J)ᵀ.det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    rwa [Matrix.det_transpose] at hdet_ne
  · rintro ⟨S, J, hdet⟩
    have hsub_rank : (M.submatrix S J).rank = k := by
      rw [Matrix.rank_of_isUnit (M.submatrix S J) ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr hdet)), Fintype.card_fin]
    exact hsub_rank ▸ Matrix.rank_submatrix_le M S J

/-- The $(k+1) \times (k+1)$ bordered matrix obtained by prepending row `r` and column `c` to the
$k \times k$ submatrix `M.submatrix S J`. -/
private def borderedMatrix {R : Type*} {m n k : ℕ} (M : Matrix (Fin m) (Fin n) R)
    (S : Fin k → Fin m) (J : Fin k → Fin n) (r : Fin m) (c : Fin n) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  M.submatrix (Fin.cons r S) (Fin.cons c J)

/-- Elementary row-reduction formula for a bordered determinant over $\mathbb{C}$. -/
private lemma det_borderedMatrix_eq_sub_mul_det {m n k : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) (S : Fin k → Fin m) (J : Fin k → Fin n)
    (r : Fin m) (c : Fin n) (hB : (M.submatrix S J).det ≠ 0) :
    let B := M.submatrix S J
    let v : Fin k → ℂ := (fun j ↦ M r (J j)) ᵥ* B⁻¹
    (borderedMatrix M S J r c).det =
      (M r c - ∑ i : Fin k, v i * M (S i) c) * B.det := by
  intro B v
  let N := borderedMatrix M S J r c
  let w : Fin (k + 1) → ℂ :=
    Fin.cons (M r c - ∑ i : Fin k, v i * M (S i) c) (fun _ ↦ 0)
  have hrow0 : N 0 - ∑ i : Fin k, v i • N i.succ = w := by
    ext j
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [N, borderedMatrix, w, Finset.sum_apply]
    · simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w,
        Fin.cons_succ, N, borderedMatrix, Matrix.submatrix_apply, Fin.cons_zero]
      have hmul : ∑ i : Fin k, v i * B i j' = M r (J j') := by
        have hv : v ᵥ* B = fun j ↦ M r (J j) := by
          change ((fun j ↦ M r (J j)) ᵥ* B⁻¹) ᵥ* B = fun j ↦ M r (J j)
          rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),
            Matrix.vecMul_one]
        exact congrFun hv j'
      exact sub_eq_zero.mpr hmul.symm
  have hdet_eq : N.det = (N.updateRow 0 w).det := by
    have hstep : ∀ (s : Finset (Fin k)) (row : Fin (k + 1) → ℂ),
        (N.updateRow 0 (row - ∑ i ∈ s, v i • N i.succ)).det = (N.updateRow 0 row).det := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro row; simp
      | insert a s ha ih =>
        intro row
        rw [Finset.sum_insert ha, sub_add_eq_sub_sub, ih]
        have hne : (0 : Fin (k + 1)) ≠ a.succ := (Fin.succ_ne_zero a).symm
        have h1 := Matrix.det_updateRow_add_smul_self (N.updateRow 0 row) hne (-v a)
        have hupd : (N.updateRow 0 row).updateRow 0
            ((N.updateRow 0 row) 0 + (-v a) • (N.updateRow 0 row) a.succ) =
            N.updateRow 0 (row - v a • N a.succ) := by
          ext i j
          by_cases hi : i = 0
          · subst hi
            simp [Matrix.updateRow_self, sub_eq_add_neg]
          · simp [Matrix.updateRow_ne hi]
        rw [← hupd]
        exact h1
    have h0 := hstep Finset.univ (N 0)
    rw [hrow0, Matrix.updateRow_eq_self] at h0
    exact h0.symm
  rw [hdet_eq, Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.updateRow_self, w, Fin.cons_zero]
    congr 1
  · intro j _ hj
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
    simp [Matrix.updateRow_self, w]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- Pointwise Kronecker bordering theorem over $\mathbb{C}$: if a $k \times k$ submatrix
`M.submatrix S J` has nonzero determinant, then `M.rank ≤ k` iff every $(k+1) \times (k+1)$
bordered matrix `borderedMatrix M S J r c` has determinant `0`. -/
private lemma matrix_rank_le_iff_bordered_det_zero {m n k : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) (S : StrictlyInc k m) (J : StrictlyInc k n)
    (hB : (M.submatrix S J).det ≠ 0) :
    M.rank ≤ k ↔ ∀ (r : Fin m) (c : Fin n), (borderedMatrix M S J r c).det = 0 := by
  constructor
  · intro hrank r c
    by_contra hdet
    have hsub_rank : (borderedMatrix M S J r c).rank = k + 1 := by
      rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr hdet)), Fintype.card_fin]
    have hle : (borderedMatrix M S J r c).rank ≤ M.rank :=
      Matrix.rank_submatrix_le M (Fin.cons r S) (Fin.cons c J)
    omega
  · intro hbord
    have hspan_le : Submodule.span ℂ (Set.range M) ≤
        Submodule.span ℂ (Set.range (fun i : Fin k ↦ M (S i))) := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      let B := M.submatrix S J
      let v : Fin k → ℂ := (fun j ↦ M r (J j)) ᵥ* B⁻¹
      have hrow : M r = ∑ i : Fin k, v i • M (S i) := by
        ext c
        have h0 := hbord r c
        rw [det_borderedMatrix_eq_sub_mul_det M S J r c hB] at h0
        have hsub : M r c - ∑ i : Fin k, v i * M (S i) c = 0 :=
          (mul_eq_zero.mp h0).resolve_right hB
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using sub_eq_zero.mp hsub
      rw [hrow]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hrank_eq : M.rank = Module.finrank ℂ (Submodule.span ℂ (Set.range M)) := by
      rw [← Matrix.rank_transpose M, Matrix.rank_eq_finrank_span_cols]
      rfl
    have hspan_finrank :
        Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : Fin k ↦ M (S i)))) ≤ k := by
      rw [← Fintype.range_linearCombination ℂ (fun i : Fin k ↦ M (S i))]
      exact (LinearMap.finrank_range_le _).trans_eq (Module.finrank_fin_fun ℂ)
    rw [hrank_eq]
    exact (Submodule.finrank_mono hspan_le).trans hspan_finrank

/-- Multiplying by the cast of a permutation sign (`±1`) preserves vanishing in any ring. -/
private lemma sign_mul_eq_zero_iff {R : Type*} [CommRing R] (u : ℤˣ) (x : R) :
    ((u : ℤ) : R) * x = 0 ↔ x = 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Permuting the rows and columns of a `borderedMatrix` to strictly increasing embeddings preserves
vanishing of the determinant. -/
private lemma det_borderedMatrix_eq_zero_iff_strictlyInc {R : Type*} [CommRing R] {m n k : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (S : StrictlyInc k m) (J : StrictlyInc k n)
    {r : Fin m} {c : Fin n} (hr : r ∉ Set.range S) (hc : c ∉ Set.range J) :
    ∃ (S' : StrictlyInc (k + 1) m) (J' : StrictlyInc (k + 1) n),
      Set.range S' = insert r (Set.range S) ∧
      Set.range J' = insert c (Set.range J) ∧
      ((borderedMatrix M S J r c).det = 0 ↔ (M.submatrix S' J').det = 0) := by
  classical
  let sS : Finset (Fin m) := insert r (Finset.univ.image S)
  let sJ : Finset (Fin n) := insert c (Finset.univ.image J)
  have hr' : r ∉ Finset.univ.image S := by simpa [Set.mem_range] using hr
  have hc' : c ∉ Finset.univ.image J := by simpa [Set.mem_range] using hc
  have hsS : sS.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hr', Finset.card_image_of_injective _ S.injective,
      Finset.card_univ, Fintype.card_fin]
  have hsJ : sJ.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hc', Finset.card_image_of_injective _ J.injective,
      Finset.card_univ, Fintype.card_fin]
  let S' : StrictlyInc (k + 1) m := sS.orderEmbOfFin hsS
  let J' : StrictlyInc (k + 1) n := sJ.orderEmbOfFin hsJ
  have hrangeS' : Set.range S' = insert r (Set.range S) := by
    ext x; simp [S', sS, Finset.range_orderEmbOfFin]
  have hrangeJ' : Set.range J' = insert c (Set.range J) := by
    ext x; simp [J', sJ, Finset.range_orderEmbOfFin]
  let fS : Fin (k + 1) → Fin m := Fin.cons r (S : Fin k → Fin m)
  let fJ : Fin (k + 1) → Fin n := Fin.cons c (J : Fin k → Fin n)
  have hconsS_inj : Function.Injective fS := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b' => exact absurd ⟨b', hab.symm⟩ hr
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd ⟨a', hab⟩ hr
      | succ b' => exact congrArg Fin.succ (S.injective hab)
  have hconsJ_inj : Function.Injective fJ := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b' => exact absurd ⟨b', hab.symm⟩ hc
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd ⟨a', hab⟩ hc
      | succ b' => exact congrArg Fin.succ (J.injective hab)
  have hrange_consS : Set.range fS = Set.range S' := by
    rw [hrangeS']
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, fS]
    constructor
    · rintro ⟨a, rfl⟩
      exact Fin.cases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) a
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
  have hrange_consJ : Set.range fJ = Set.range J' := by
    rw [hrangeJ']
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, fJ]
    constructor
    · rintro ⟨a, rfl⟩
      exact Fin.cases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) a
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
  have hσ_ex : ∀ i : Fin (k + 1), ∃ i' : Fin (k + 1), S' i' = fS i := fun i ↦ by
    have hm : fS i ∈ Set.range S' := hrange_consS ▸ Set.mem_range_self i
    exact hm
  have hτ_ex : ∀ j : Fin (k + 1), ∃ j' : Fin (k + 1), J' j' = fJ j := fun j ↦ by
    have hm : fJ j ∈ Set.range J' := hrange_consJ ▸ Set.mem_range_self j
    exact hm
  choose σf hσf using hσ_ex
  choose τf hτf using hτ_ex
  have hσ_inj : Function.Injective σf := fun a b h ↦
    hconsS_inj (by rw [← hσf a, ← hσf b, h])
  have hτ_inj : Function.Injective τf := fun a b h ↦
    hconsJ_inj (by rw [← hτf a, ← hτf b, h])
  let σ : Equiv.Perm (Fin (k + 1)) :=
    Equiv.ofBijective σf ((Finite.injective_iff_bijective).mp hσ_inj)
  let τ : Equiv.Perm (Fin (k + 1)) :=
    Equiv.ofBijective τf ((Finite.injective_iff_bijective).mp hτ_inj)
  have hsub_eq : borderedMatrix M S J r c =
      ((M.submatrix S' J').submatrix id τ).submatrix σ id := by
    ext i j
    simp only [borderedMatrix, Matrix.submatrix_apply, id_eq]
    change M (fS i) (fJ j) = M (S' (σf i)) (J' (τf j))
    rw [hσf i, hτf j]
  refine ⟨S', J', hrangeS', hrangeJ', ?_⟩
  rw [hsub_eq, Matrix.det_permute, Matrix.det_permute', sign_mul_eq_zero_iff, sign_mul_eq_zero_iff]

/-- **Remark 3.9** (full rank characterization): $A \in \mathcal{M}_\infty(d \times d)$ has rank
$d$ iff $\det A \not\equiv 0$. -/
theorem hasMatrixRank_eq_full_iff_det_ne_zero {d : ℕ} (A : MatrixHInfty d d) :
    HasMatrixRank A d ↔ A.det ≠ 0 := by
  constructor
  · rintro ⟨_, z₀, hz₀, hrank⟩
    intro h0
    have hdet0 : (matrixEval A z₀).det = 0 := by
      rw [det_matrixEval A hz₀, h0, Complex.evalHInftyDisc_zero]
    have hge : d ≤ (matrixEval A z₀).rank := le_of_eq hrank.symm
    obtain ⟨S, J, hdet_ne⟩ := (matrix_rank_ge_iff_exists_minor_det_ne_zero (matrixEval A z₀)).mp hge
    rw [strictlyInc_self_eq_refl S, strictlyInc_self_eq_refl J] at hdet_ne
    exact hdet_ne hdet0
  · intro hdet
    refine ⟨fun z _ ↦ Matrix.rank_le_height (matrixEval A z), ?_⟩
    have hex : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, Complex.evalHInftyDisc A.det z₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hdet (hInfty_eq_zero_iff_eval_zero.mpr hall)
    rcases hex with ⟨z₀, hz₀, hne⟩
    refine ⟨z₀, hz₀, ?_⟩
    have hdetz : (matrixEval A z₀).det ≠ 0 := by rwa [det_matrixEval A hz₀]
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hdetz)), Fintype.card_fin]

/-- **Remark 3.9** (Kronecker's theorem for $H^\infty$-matrices): $B \in \mathcal{M}_\infty(m
\times n)$ has rank $k$ iff there exist strictly increasing $S, J$ of length $k$ with
$\det B^{S, J} \not\equiv 0$ and every bordering $(k+1) \times (k+1)$ minor containing $(S, J)$
has determinant identically $0$. -/
theorem hasMatrixRank_iff_kronecker {m n k : ℕ} (B : MatrixHInfty m n) :
    HasMatrixRank B k ↔
      ∃ (S : StrictlyInc k m) (J : StrictlyInc k n),
        (B.submatrix S J).det ≠ 0 ∧
        ∀ (S' : StrictlyInc (k + 1) m) (J' : StrictlyInc (k + 1) n),
          Set.range S ⊆ Set.range S' → Set.range J ⊆ Set.range J' →
          (B.submatrix S' J').det = 0 := by
  constructor
  · rintro ⟨hle, z₀, hz₀, heq⟩
    obtain ⟨S, J, hdet_z₀⟩ :=
      (matrix_rank_ge_iff_exists_minor_det_ne_zero (matrixEval B z₀)).mp (le_of_eq heq.symm)
    have hdet_ne : (B.submatrix S J).det ≠ 0 := by
      intro h0
      apply hdet_z₀
      rw [matrixEval_submatrix, det_matrixEval _ hz₀, h0, Complex.evalHInftyDisc_zero]
    refine ⟨S, J, hdet_ne, fun S' J' _ _ ↦ ?_⟩
    rw [hInfty_eq_zero_iff_eval_zero]
    intro z hz
    rw [← det_matrixEval _ hz, ← matrixEval_submatrix]
    by_contra hne
    have hge : k + 1 ≤ (matrixEval B z).rank :=
      (matrix_rank_ge_iff_exists_minor_det_ne_zero (matrixEval B z)).mpr ⟨S', J', hne⟩
    have hle_z := hle z hz
    omega
  · rintro ⟨S, J, hdet_ne, hbord⟩
    have hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, (matrixEval B z).rank ≤ k := by
      intro z hz
      by_contra hgt
      have hge : k + 1 ≤ (matrixEval B z).rank := by omega
      obtain ⟨S₁, J₁, hdet₁_z⟩ :=
        (matrix_rank_ge_iff_exists_minor_det_ne_zero (matrixEval B z)).mp hge
      have hdet₁_ne : (B.submatrix S₁ J₁).det ≠ 0 := by
        intro h0
        apply hdet₁_z
        rw [matrixEval_submatrix, det_matrixEval _ hz, h0, Complex.evalHInftyDisc_zero]
      obtain ⟨z₁, hz₁, hneB, hne₁⟩ :=
        exists_mem_ball_eval_ne_zero_and_ne_zero hdet_ne hdet₁_ne
      have hBz₁ : ((matrixEval B z₁).submatrix S J).det ≠ 0 := by
        rw [matrixEval_submatrix, det_matrixEval _ hz₁]; exact hneB
      have hrank_le_z₁ : (matrixEval B z₁).rank ≤ k := by
        rw [matrix_rank_le_iff_bordered_det_zero (matrixEval B z₁) S J hBz₁]
        intro r c
        by_cases hr : r ∈ Set.range S
        · rcases hr with ⟨i, rfl⟩
          exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by
            ext j; simp [borderedMatrix])
        · by_cases hc : c ∈ Set.range J
          · rcases hc with ⟨j, rfl⟩
            exact Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j).symm (fun i ↦ by
              simp [borderedMatrix])
          · obtain ⟨S', J', hS', hJ', hiff⟩ :=
              det_borderedMatrix_eq_zero_iff_strictlyInc (matrixEval B z₁) S J hr hc
            rw [hiff, matrixEval_submatrix, det_matrixEval _ hz₁]
            have h0 := hbord S' J' (hS' ▸ Set.subset_insert r _) (hJ' ▸ Set.subset_insert c _)
            rw [h0, Complex.evalHInftyDisc_zero]
      have hge₁ : k + 1 ≤ (matrixEval B z₁).rank :=
        (matrix_rank_ge_iff_exists_minor_det_ne_zero (matrixEval B z₁)).mpr ⟨S₁, J₁, by
          rw [matrixEval_submatrix, det_matrixEval _ hz₁]; exact hne₁⟩
      omega
    have hex : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1,
        Complex.evalHInftyDisc (B.submatrix S J).det z₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hdet_ne (hInfty_eq_zero_iff_eval_zero.mpr hall)
    rcases hex with ⟨z₀, hz₀, hne⟩
    have hge : k ≤ (matrixEval B z₀).rank :=
      (matrix_rank_ge_iff_exists_minor_det_ne_zero (matrixEval B z₀)).mpr ⟨S, J, by
        rw [matrixEval_submatrix, det_matrixEval _ hz₀]; exact hne⟩
    exact ⟨hle, z₀, hz₀, le_antisymm (hle z₀ hz₀) hge⟩

/-- **Remark 3.10** (part 1): $A$ is the zero matrix iff $A$ has rank $0$. -/
theorem hasMatrixRank_zero_iff {d : ℕ} (A : MatrixHInfty d d) :
    HasMatrixRank A 0 ↔ A = 0 := by
  constructor
  · rintro ⟨hle, _, _, _⟩
    refine Matrix.ext fun j k ↦ ?_
    rw [Matrix.zero_apply, hInfty_eq_zero_iff_eval_zero]
    intro z hz
    by_contra hne
    let S₁ : StrictlyInc 1 d := OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ j)
      (fun a b h ↦ absurd (Subsingleton.elim a b ▸ h) (lt_irrefl _))
    let J₁ : StrictlyInc 1 d := OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ k)
      (fun a b h ↦ absurd (Subsingleton.elim a b ▸ h) (lt_irrefl _))
    have hdet : ((matrixEval A z).submatrix S₁ J₁).det ≠ 0 := by
      rw [Matrix.det_fin_one, Matrix.submatrix_apply, matrixEval_apply]
      exact hne
    have hge : 1 ≤ (matrixEval A z).rank :=
      (matrix_rank_ge_iff_exists_minor_det_ne_zero (matrixEval A z)).mpr ⟨S₁, J₁, hdet⟩
    have h0 := hle z hz
    omega
  · rintro rfl
    have h0 : ∀ z : ℂ, matrixEval (0 : MatrixHInfty d d) z = 0 := fun z ↦ by
      ext i j; simp [Complex.evalHInftyDisc_zero]
    refine ⟨fun z _ ↦ by rw [h0 z, Matrix.rank_zero],
      0, mem_ball_self zero_lt_one, by rw [h0 0, Matrix.rank_zero]⟩

/-- **Remark 3.10** (part 2): $A$ and its reduced matrix $\hat A$ have the same rank. -/
theorem hasMatrixRank_reducedMatrix_iff {d k : ℕ} (A : MatrixHInfty d d) :
    HasMatrixRank (reducedMatrix A) k ↔ HasMatrixRank A k := by
  have hsub_det : ∀ {m : ℕ} (S J : StrictlyInc m d),
      (A.submatrix S J).det = (matrixInnerGcd A) ^ m * ((reducedMatrix A).submatrix S J).det := by
    intro m S J
    have hsmul : A.submatrix S J = matrixInnerGcd A • (reducedMatrix A).submatrix S J :=
      Matrix.ext fun i j ↦ matrix_eq_matrixInnerGcd_mul_reducedMatrix A (S i) (J j)
    rw [hsmul, Matrix.det_smul, Fintype.card_fin]
  have hdet_eq0 : ∀ {m : ℕ} (S J : StrictlyInc m d),
      (A.submatrix S J).det = 0 ↔ ((reducedMatrix A).submatrix S J).det = 0 := by
    intro m S J
    rw [hsub_det S J, mul_eq_zero_iff_hInfty]
    simp [inner_pow_ne_zero (isInnerElement_matrixInnerGcd A) m]
  rw [hasMatrixRank_iff_kronecker, hasMatrixRank_iff_kronecker]
  simp only [ne_eq, hdet_eq0]

/-! ### 2. The rank subspace $\mathcal{R}(A)$ and Lemma 3.12 -/

/-- The $(d+1) \times d$ complex matrix obtained by stacking $(f_1(z), \dots, f_d(z))$ above
$\hat A(z)$ at $z \in \mathbb{D}$ (Eq. (3.2)). -/
def augmentedEval {d : ℕ} (A : MatrixHInfty d d) (F : HardySum d) (z : ℂ) :
    Matrix (Fin (d + 1)) (Fin d) ℂ :=
  Matrix.of fun i j ↦ Fin.cases ((F.ofLp j).diskFunction z)
    (fun i' ↦ Complex.evalHInftyDisc (reducedMatrix A i' j) z) i

@[simp] theorem augmentedEval_zero {d : ℕ} (A : MatrixHInfty d d) (F : HardySum d) (z : ℂ)
    (j : Fin d) : augmentedEval A F z 0 j = (F.ofLp j).diskFunction z := by rfl

@[simp] theorem augmentedEval_succ {d : ℕ} (A : MatrixHInfty d d) (F : HardySum d) (z : ℂ)
    (i : Fin d) (j : Fin d) :
    augmentedEval A F z i.succ j = Complex.evalHInftyDisc (reducedMatrix A i j) z := by rfl

/-- The $(k+1) \times (k+1)$ $H^\infty$-matrix whose row `0` is `0` and whose remaining `k` rows
are rows `S` and columns `J` of `reducedMatrix A`, defining the $(k+1)$-minor determinantal
operators $R_{S, J} = L_{B_{S,J}, 0, J}$. -/
def minorBorderMatrix {d k : ℕ} (A : MatrixHInfty d d) (S : StrictlyInc k d)
    (J : StrictlyInc (k + 1) d) : MatrixHInfty (k + 1) (k + 1) :=
  Matrix.of fun i j ↦ Fin.cases (0 : HInfty) (fun i' ↦ reducedMatrix A (S i') (J j)) i

@[simp] theorem minorBorderMatrix_zero {d k : ℕ} (A : MatrixHInfty d d) (S : StrictlyInc k d)
    (J : StrictlyInc (k + 1) d) (j : Fin (k + 1)) :
    minorBorderMatrix A S J 0 j = 0 := by rfl

@[simp] theorem minorBorderMatrix_succ {d k : ℕ} (A : MatrixHInfty d d) (S : StrictlyInc k d)
    (J : StrictlyInc (k + 1) d) (i : Fin k) (j : Fin (k + 1)) :
    minorBorderMatrix A S J i.succ j = reducedMatrix A (S i) (J j) := by rfl

/-- The rank subspace $\mathcal{R}(A)$ (Definition 3.11), defined as the intersection of the
kernels of all $(k+1) \times (k+1)$ determinantal operators bordering rows of $\hat A$. When
`HasMatrixRank A k` ($1 \le k < d$), `mem_rankSubspace_iff_rank_eq` identifies it with the exact
rank-$k$ condition of Eq. (3.2). -/
def rankSubspace {d : ℕ} (A : MatrixHInfty d d) (k : ℕ) : Submodule ℂ (HardySum d) :=
  ⨅ (S : StrictlyInc k d) (J : StrictlyInc (k + 1) d),
    (⊥ : Submodule ℂ TauCeti.HardySpace).comap
      (detOp (minorBorderMatrix A S J) 0 J).toLinearMap

theorem rankSubspace_def {d : ℕ} (A : MatrixHInfty d d) (k : ℕ) :
    rankSubspace A k =
      ⨅ (S : StrictlyInc k d) (J : StrictlyInc (k + 1) d),
        (⊥ : Submodule ℂ TauCeti.HardySpace).comap
          (detOp (minorBorderMatrix A S J) 0 J).toLinearMap := by rfl

@[simp] theorem mem_rankSubspace_iff {d k : ℕ} {A : MatrixHInfty d d} {F : HardySum d} :
    F ∈ rankSubspace A k ↔
      ∀ (S : StrictlyInc k d) (J : StrictlyInc (k + 1) d),
        detOp (minorBorderMatrix A S J) 0 J F = 0 := by
  simp [rankSubspace_def]

/-- `rankSubspace A k` is preserved by scalar $H^\infty(\mathbb{D})$ multiplication `mulOp d g`. -/
theorem mulOp_mem_rankSubspace {d k : ℕ} {A : MatrixHInfty d d} (g : HInfty)
    {F : HardySum d} (hF : F ∈ rankSubspace A k) :
    mulOp d g F ∈ rankSubspace A k := by
  rw [mem_rankSubspace_iff] at hF ⊢
  intro S J
  rw [detOp_mulOp, hF S J, map_zero]

/-- Pointwise evaluation of `detOp (minorBorderMatrix A S J) 0 J F` is the determinant of the
$(k+1) \times (k+1)$ submatrix of `augmentedEval A F z` on rows `consZeroSucc S` and columns `J`. -/
private lemma diskFunction_detOp_minorBorderMatrix {d k : ℕ} (A : MatrixHInfty d d)
    (S : StrictlyInc k d) (J : StrictlyInc (k + 1) d) (F : HardySum d)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (detOp (minorBorderMatrix A S J) 0 J F).diskFunction z =
      ((augmentedEval A F z).submatrix (consZeroSucc S) J).det := by
  rw [diskFunction_detOp _ _ _ _ hz]
  congr 1
  ext i j
  cases i using Fin.cases with
  | zero => simp [consZeroSucc_zero, Matrix.updateRow_self]
  | succ i' => simp [consZeroSucc_succ]

/-- Two strictly increasing embeddings with the same range are equal. -/
private lemma strictlyInc_eq_of_range_eq {k m : ℕ} {e₁ e₂ : StrictlyInc k m}
    (h : Set.range e₁ = Set.range e₂) : e₁ = e₂ := by
  classical
  have hfin : Finset.univ.image e₁ = Finset.univ.image e₂ := by
    ext x
    simpa [Set.ext_iff] using congrFun (congrArg Membership.mem h) x
  have hcard : (Finset.univ.image e₁).card = k := by
    rw [Finset.card_image_of_injective _ e₁.injective, Finset.card_univ, Fintype.card_fin]
  have h1 := Finset.orderEmbOfFin_unique (s := Finset.univ.image e₁) hcard (f := e₁)
    (fun a ↦ Finset.mem_image_of_mem _ (Finset.mem_univ a)) e₁.strictMono
  have h2 := Finset.orderEmbOfFin_unique (s := Finset.univ.image e₁) hcard (f := e₂)
    (fun a ↦ by rw [hfin]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)) e₂.strictMono
  exact RelEmbedding.ext fun i ↦ congrFun (h1.trans h2.symm) i

/-- Kronecker reduction for `rankSubspace A k` (Eq. (3.3)): when `HasMatrixRank A k` and
`det (Â^{S₀, J₀}) ≢ 0`, `F ∈ rankSubspace A k` iff all $(k+1)$-minors bordering `(S₀, J₀)` with
row `F` vanish. -/
theorem mem_rankSubspace_iff_bordering {d k : ℕ} {A : MatrixHInfty d d}
    (hA : HasMatrixRank A k) {S₀ : StrictlyInc k d} {J₀ : StrictlyInc k d}
    (hdet₀ : ((reducedMatrix A).submatrix S₀ J₀).det ≠ 0) {F : HardySum d} :
    F ∈ rankSubspace A k ↔
      ∀ (J : StrictlyInc (k + 1) d), Set.range J₀ ⊆ Set.range J →
        detOp (minorBorderMatrix A S₀ J) 0 J F = 0 := by
  have hAhat : HasMatrixRank (reducedMatrix A) k :=
    (hasMatrixRank_reducedMatrix_iff A).mpr hA
  constructor
  · intro hF J _
    exact (mem_rankSubspace_iff.mp hF) S₀ J
  · intro hbord
    rw [mem_rankSubspace_iff]
    intro S J
    rw [← HardySpace.eqOn_diskFunction_zero_iff]
    intro z hz
    change (detOp (minorBorderMatrix A S J) 0 J F).diskFunction z = 0
    rw [diskFunction_detOp_minorBorderMatrix A S J F hz]
    by_contra hne_z
    have hdet_disk_ne : detOp (minorBorderMatrix A S J) 0 J F ≠ 0 := by
      intro h0
      apply hne_z
      rw [← diskFunction_detOp_minorBorderMatrix A S J F hz, h0, HardySpace.diskFunction_zero]
    have hprod_ne : DeBrangesRovnyak.analyticToeplitz ((reducedMatrix A).submatrix S₀ J₀).det
        (detOp (minorBorderMatrix A S J) 0 J F) ≠ 0 :=
      analyticToeplitz_apply_ne_zero hdet₀ hdet_disk_ne
    have hex₁ : ∃ z₁ ∈ Metric.ball (0 : ℂ) 1,
        (DeBrangesRovnyak.analyticToeplitz ((reducedMatrix A).submatrix S₀ J₀).det
          (detOp (minorBorderMatrix A S J) 0 J F)).diskFunction z₁ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hprod_ne (by rw [← HardySpace.eqOn_diskFunction_zero_iff]; exact hall)
    rcases hex₁ with ⟨z₁, hz₁, hprod_z₁⟩
    rw [diskFunction_analyticToeplitz _ _ (mem_ball_zero_iff.mp hz₁)] at hprod_z₁
    have hdet₀_z₁ : Complex.evalHInftyDisc ((reducedMatrix A).submatrix S₀ J₀).det z₁ ≠ 0 :=
      left_ne_zero_of_mul hprod_z₁
    have hdetSJ_z₁ : (detOp (minorBorderMatrix A S J) 0 J F).diskFunction z₁ ≠ 0 :=
      right_ne_zero_of_mul hprod_z₁
    let S₀' : StrictlyInc k (d + 1) := S₀.trans (succEmb d)
    have hB_z₁ : ((augmentedEval A F z₁).submatrix S₀' J₀).det ≠ 0 := by
      have heq : (augmentedEval A F z₁).submatrix S₀' J₀ =
          matrixEval ((reducedMatrix A).submatrix S₀ J₀) z₁ := by
        ext i j; simp [S₀', succEmb_apply]
      rw [heq, det_matrixEval _ hz₁]
      exact hdet₀_z₁
    have hrank_le : (augmentedEval A F z₁).rank ≤ k := by
      rw [matrix_rank_le_iff_bordered_det_zero (augmentedEval A F z₁) S₀' J₀ hB_z₁]
      intro r c
      by_cases hc : c ∈ Set.range J₀
      · rcases hc with ⟨j, rfl⟩
        exact Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j).symm (fun i ↦ by
          simp [borderedMatrix])
      · cases r using Fin.cases with
        | zero =>
          have hr0 : (0 : Fin (d + 1)) ∉ Set.range S₀' := by
            rintro ⟨i, hi⟩; exact Fin.succ_ne_zero (S₀ i) hi
          obtain ⟨S', J', hS', hJ', hiff⟩ :=
            det_borderedMatrix_eq_zero_iff_strictlyInc (augmentedEval A F z₁) S₀' J₀ hr0 hc
          rw [hiff]
          have hJ_sub : Set.range J₀ ⊆ Set.range J' := hJ' ▸ Set.subset_insert c _
          have hS'_eq : S' = consZeroSucc S₀ := by
            apply strictlyInc_eq_of_range_eq
            rw [hS']
            ext x; simp only [Set.mem_range, Set.mem_insert_iff, consZeroSucc, S₀', succEmb]
            constructor
            · rintro (rfl | ⟨i, rfl⟩)
              · exact ⟨0, rfl⟩
              · exact ⟨i.succ, rfl⟩
            · rintro ⟨a, rfl⟩
              cases a using Fin.cases with
              | zero => exact Or.inl rfl
              | succ i => exact Or.inr ⟨i, rfl⟩
          have hzero := hbord J' hJ_sub
          have hdisk0 : (detOp (minorBorderMatrix A S₀ J') 0 J' F).diskFunction z₁ = 0 := by
            rw [hzero, HardySpace.diskFunction_zero]
          rw [diskFunction_detOp_minorBorderMatrix A S₀ J' F hz₁] at hdisk0
          simpa [hS'_eq] using hdisk0
        | succ r' =>
          have hsub : borderedMatrix (augmentedEval A F z₁) S₀' J₀ r'.succ c =
              borderedMatrix (matrixEval (reducedMatrix A) z₁) S₀ J₀ r' c := by
            ext i j
            cases i using Fin.cases with
            | zero => simp [borderedMatrix]
            | succ i' => simp [borderedMatrix, S₀', succEmb_apply]
          rw [hsub]
          have hBhat_z₁ : ((matrixEval (reducedMatrix A) z₁).submatrix S₀ J₀).det ≠ 0 := by
            rw [matrixEval_submatrix, det_matrixEval _ hz₁]; exact hdet₀_z₁
          exact (matrix_rank_le_iff_bordered_det_zero (matrixEval (reducedMatrix A) z₁) S₀ J₀
            hBhat_z₁).mp (hAhat.1 z₁ hz₁) r' c
    rw [diskFunction_detOp_minorBorderMatrix A S J F hz₁] at hdetSJ_z₁
    have hge : k + 1 ≤ (augmentedEval A F z₁).rank :=
      (matrix_rank_ge_iff_exists_minor_det_ne_zero (augmentedEval A F z₁)).mpr
        ⟨consZeroSucc S, J, hdetSJ_z₁⟩
    omega

/-- Exact equivalence with Definition 3.11 / Eq. (3.2): when `HasMatrixRank A k`,
`F ∈ rankSubspace A k` iff `[F; Â]` has holomorphic rank `k` on $\mathbb{D}$. -/
theorem mem_rankSubspace_iff_rank_eq {d k : ℕ} {A : MatrixHInfty d d}
    (hA : HasMatrixRank A k) {F : HardySum d} :
    F ∈ rankSubspace A k ↔
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (augmentedEval A F z).rank ≤ k) ∧
        ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, (augmentedEval A F z₀).rank = k := by
  have hAhat : HasMatrixRank (reducedMatrix A) k := (hasMatrixRank_reducedMatrix_iff A).mpr hA
  constructor
  · intro hF
    have hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, (augmentedEval A F z).rank ≤ k := by
      intro z hz
      by_contra hgt
      have hge : k + 1 ≤ (augmentedEval A F z).rank := by omega
      obtain ⟨S₁, J₁, hdet₁_z⟩ :=
        (matrix_rank_ge_iff_exists_minor_det_ne_zero (augmentedEval A F z)).mp hge
      by_cases h0 : (0 : Fin (d + 1)) ∈ Set.range S₁
      · have hS₁0 : S₁ 0 = 0 := by
          rcases h0 with ⟨i, hi⟩
          exact le_antisymm (hi ▸ S₁.monotone (Fin.zero_le i)) (Fin.zero_le _)
        have hS₁_ne : ∀ i : Fin k, S₁ i.succ ≠ 0 := fun i h ↦ by
          have hlt := S₁.strictMono (Fin.succ_pos i)
          rw [hS₁0, h] at hlt
          exact lt_irrefl 0 hlt
        let S : StrictlyInc k d :=
          OrderEmbedding.ofStrictMono
            (fun i ↦ (S₁ i.succ).pred (hS₁_ne i))
            (fun a b hab ↦ by
              rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
              exact S₁.strictMono (Fin.succ_lt_succ_iff.mpr hab))
        have hS₁_eq : S₁ = consZeroSucc S := by
          apply RelEmbedding.ext
          intro i
          cases i using Fin.cases with
          | zero => exact hS₁0
          | succ i' =>
            rw [consZeroSucc_succ]
            exact (Fin.succ_pred (S₁ i'.succ) (hS₁_ne i')).symm
        have hzero := (mem_rankSubspace_iff.mp hF) S J₁
        have hdisk0 : (detOp (minorBorderMatrix A S J₁) 0 J₁ F).diskFunction z = 0 := by
          rw [hzero, HardySpace.diskFunction_zero]
        rw [diskFunction_detOp_minorBorderMatrix A S J₁ F hz, ← hS₁_eq] at hdisk0
        exact hdet₁_z hdisk0
      · let S : StrictlyInc (k + 1) d :=
          OrderEmbedding.ofStrictMono
            (fun i ↦ (S₁ i).pred (fun hi ↦ h0 ⟨i, hi⟩))
            (fun a b hab ↦ by
              rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
              exact S₁.strictMono hab)
        have hsub : (augmentedEval A F z).submatrix S₁ J₁ =
            (matrixEval (reducedMatrix A) z).submatrix S J₁ := by
          ext i j
          have hne : S₁ i ≠ 0 := fun hi ↦ h0 ⟨i, hi⟩
          have hsp : (S i).succ = S₁ i := Fin.succ_pred (S₁ i) hne
          rw [Matrix.submatrix_apply, Matrix.submatrix_apply, ← hsp]
          simp
        rw [hsub] at hdet₁_z
        have hge_hat : k + 1 ≤ (matrixEval (reducedMatrix A) z).rank :=
          (matrix_rank_ge_iff_exists_minor_det_ne_zero _).mpr ⟨S, J₁, hdet₁_z⟩
        have hle_hat := hAhat.1 z hz
        omega
    rcases hAhat.2 with ⟨z₀, hz₀, hrank_z₀⟩
    have hge_z₀ : k ≤ (augmentedEval A F z₀).rank := by
      have hsub_eq : matrixEval (reducedMatrix A) z₀ =
          (augmentedEval A F z₀).submatrix Fin.succ id := by
        ext i j; simp
      rw [← hrank_z₀, hsub_eq]
      exact Matrix.rank_submatrix_le (augmentedEval A F z₀) Fin.succ id
    exact ⟨hle, z₀, hz₀, le_antisymm (hle z₀ hz₀) hge_z₀⟩
  · rintro ⟨hle, _, _, _⟩
    rw [mem_rankSubspace_iff]
    intro S J
    rw [← HardySpace.eqOn_diskFunction_zero_iff]
    intro z hz
    change (detOp (minorBorderMatrix A S J) 0 J F).diskFunction z = 0
    rw [diskFunction_detOp_minorBorderMatrix A S J F hz]
    by_contra hne
    have hge : k + 1 ≤ (augmentedEval A F z).rank :=
      (matrix_rank_ge_iff_exists_minor_det_ne_zero _).mpr ⟨consZeroSucc S, J, hne⟩
    have hle_z := hle z hz
    omega

/-- **Lemma 3.12** (`lem:r(A)-S-closed-inv`, part 1): when `HasMatrixRank A k` with
$1 \le k < d$, $\mathcal{R}(A)$ is a zero-based determinantal space $\mathcal{Q}_0$. -/
theorem isDetSpaceZero_rankSubspace {d k : ℕ} {A : MatrixHInfty d d}
    (hk1 : 1 ≤ k) (hkd : k < d) (hA : HasMatrixRank A k) :
    IsDetSpaceZero (rankSubspace A k) := by
  classical
  have hAhat : HasMatrixRank (reducedMatrix A) k := (hasMatrixRank_reducedMatrix_iff A).mpr hA
  obtain ⟨S₀, J₀, hdet₀, _⟩ := (hasMatrixRank_iff_kronecker (reducedMatrix A)).mp hAhat
  let Iset : Set (StrictlyInc (k + 1) d) := {J | Set.range J₀ ⊆ Set.range J}
  have hI_fin : Iset.Finite := Set.toFinite Iset
  have hI_ne : Iset.Nonempty := by
    have hcard_lt : (Finset.univ.image J₀).card < (Finset.univ : Finset (Fin d)).card := by
      rw [Finset.card_image_of_injective _ J₀.injective, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
      exact hkd
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    let sJ := insert c (Finset.univ.image J₀)
    have hsJ : sJ.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hc, Finset.card_image_of_injective _ J₀.injective,
        Finset.card_univ, Fintype.card_fin]
    refine ⟨sJ.orderEmbOfFin hsJ, ?_⟩
    intro x hx
    rw [Finset.range_orderEmbOfFin]
    rcases hx with ⟨j, rfl⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  let n := hI_fin.toFinset.card
  have hn : 1 ≤ n := Finset.card_pos.mpr (hI_fin.toFinset_nonempty.mpr hI_ne)
  let e : Fin n ≃ hI_fin.toFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  rw [isDetSpaceZero_def]
  refine ⟨n, hn, fun i ↦ (⊥ : Submodule ℂ TauCeti.HardySpace).comap
    (detOp (minorBorderMatrix A S₀ (e i).1) 0 (e i).1).toLinearMap, fun i ↦ ?_, ?_⟩
  · rw [isDetBrickZero_def]
    exact ⟨k + 1, by omega, hkd, minorBorderMatrix A S₀ (e i).1, 0, (e i).1, rfl⟩
  · ext F
    rw [mem_rankSubspace_iff_bordering hA hdet₀, Submodule.mem_iInf]
    constructor
    · intro h i
      rw [Submodule.mem_comap, Submodule.mem_bot]
      exact h (e i).1 (hI_fin.mem_toFinset.mp (e i).2)
    · intro h J hJ
      have hi := h (e.symm ⟨J, hI_fin.mem_toFinset.mpr hJ⟩)
      rw [Submodule.mem_comap, Submodule.mem_bot, Equiv.apply_symm_apply] at hi
      exact hi

/-- **Lemma 3.12** (`lem:r(A)-S-closed-inv`, part 2): $\mathcal{R}(A)$ is a closed $S$-invariant
subspace of $\mathbb{H}$. -/
theorem isShiftInvariant_rankSubspace {d k : ℕ} {A : MatrixHInfty d d}
    (hk1 : 1 ≤ k) (hkd : k < d) (hA : HasMatrixRank A k) :
    IsShiftInvariant (rankSubspace A k) :=
  isShiftInvariant_of_isDetSpaceZero (isDetSpaceZero_rankSubspace hk1 hkd hA)

/-! ### 3. Good multi-indices, $\mathcal{J}_J(\hat A)$, $\varphi_{J,A}$, and $\mathcal{N}_{A,J}$
(Definitions 3.13, 3.15, 3.16) -/

/-- The set $\mathcal{J}_J(\hat A)$ of all strictly increasing row multi-indices $S$ of length $k$
such that $\det \hat A^{S, J} \not\equiv 0$ (Definition 3.13). -/
def goodRowSet {d k : ℕ} (A : MatrixHInfty d d) (J : StrictlyInc k d) : Set (StrictlyInc k d) :=
  {S : StrictlyInc k d | ((reducedMatrix A).submatrix S J).det ≠ 0}

theorem goodRowSet_def {d k : ℕ} (A : MatrixHInfty d d) (J : StrictlyInc k d) :
    goodRowSet A J = {S : StrictlyInc k d | ((reducedMatrix A).submatrix S J).det ≠ 0} := by rfl

@[simp] theorem mem_goodRowSet_iff {d k : ℕ} {A : MatrixHInfty d d} {J S : StrictlyInc k d} :
    S ∈ goodRowSet A J ↔ ((reducedMatrix A).submatrix S J).det ≠ 0 := by rfl

/-- A strictly increasing column multi-index $J$ of length $k$ is a *good multi-index* of $\hat A$
iff $\mathcal{J}_J(\hat A)$ is nonempty (Definition 3.13). -/
def IsGoodMultiIndex {d k : ℕ} (A : MatrixHInfty d d) (J : StrictlyInc k d) : Prop :=
  (goodRowSet A J).Nonempty

theorem isGoodMultiIndex_def {d k : ℕ} (A : MatrixHInfty d d) (J : StrictlyInc k d) :
    IsGoodMultiIndex A J = (goodRowSet A J).Nonempty := by rfl

@[simp] theorem isGoodMultiIndex_iff {d k : ℕ} {A : MatrixHInfty d d} {J : StrictlyInc k d} :
    IsGoodMultiIndex A J ↔ ∃ S : StrictlyInc k d, ((reducedMatrix A).submatrix S J).det ≠ 0 := by
  rfl

/-- Every matrix $A \in \mathcal{M}_\infty(d \times d)$ of rank $k$ admits at least one good
multi-index $J$ of length $k$ for $\hat A$. -/
theorem exists_isGoodMultiIndex {d k : ℕ} {A : MatrixHInfty d d} (hA : HasMatrixRank A k) :
    ∃ J : StrictlyInc k d, IsGoodMultiIndex A J := by
  have hAhat : HasMatrixRank (reducedMatrix A) k := (hasMatrixRank_reducedMatrix_iff A).mpr hA
  obtain ⟨S, J, hdet, _⟩ := (hasMatrixRank_iff_kronecker (reducedMatrix A)).mp hAhat
  exact ⟨J, S, hdet⟩

/-- The inner greatest common divisor $\varphi_{J, A} = \gcd \{I(\det \hat A^{S, J}) : S \in
\mathcal{J}_J(\hat A)\}$ (Definition 3.15). -/
def goodMinorGcd {d k : ℕ} (A : MatrixHInfty d d) (J : StrictlyInc k d) : HInfty :=
  innerGcd (fun S : {S : StrictlyInc k d // S ∈ goodRowSet A J} ↦
    innerPart (hInftyToHardy ((reducedMatrix A).submatrix S.1 J).det))

/-- When $J$ is a good multi-index of $\hat A$, `goodMinorGcd A J` is the inner gcd of
$\{I(\det \hat A^{S, J}) : S \in \mathcal{J}_J(\hat A)\}$. -/
theorem isInnerGcd_goodMinorGcd {d k : ℕ} {A : MatrixHInfty d d} {J : StrictlyInc k d}
    (hJ : IsGoodMultiIndex A J) :
    IsInnerGcd (fun S : {S : StrictlyInc k d // S ∈ goodRowSet A J} ↦
      innerPart (hInftyToHardy ((reducedMatrix A).submatrix S.1 J).det)) (goodMinorGcd A J) := by
  have : Nonempty {S : StrictlyInc k d // S ∈ goodRowSet A J} :=
    let ⟨S, hS⟩ := hJ; ⟨⟨S, hS⟩⟩
  exact isInnerGcd_innerGcd fun S ↦
    isInnerElement_innerPart (mt hInftyToHardy_eq_zero_iff.mp S.2)

/-- `goodMinorGcd A J` is inner whenever $J$ is a good multi-index of $\hat A$. -/
theorem isInnerElement_goodMinorGcd {d k : ℕ} {A : MatrixHInfty d d} {J : StrictlyInc k d}
    (hJ : IsGoodMultiIndex A J) : Complex.IsInnerElement (goodMinorGcd A J) :=
  (isInnerGcd_iff.mp (isInnerGcd_goodMinorGcd hJ)).1

/-- The closed $S$-invariant space $\mathcal{N}_{A, J}$ associated to a singular matrix $A$ of
rank $k \in \{1, \dots, d-1\}$ and good multi-index $J$ (Definition 3.16):
$\mathcal{N}_{A, J} = \phi_A \left(\left(\bigcap_{S \in \mathcal{J}_J(\hat A),\, j}
L_{\hat A^{S,J}, j, J}^{-1}(\varphi_{J,A} H^2(\mathbb{D}))\right) \cap \mathcal{R}(A)\right)$. -/
def subspaceNAJ {d k : ℕ} (A : MatrixHInfty d d) (J : StrictlyInc k d) :
    Submodule ℂ (HardySum d) :=
  ((⨅ (S : {S : StrictlyInc k d // S ∈ goodRowSet A J}) (j : Fin k),
      (innerRange (goodMinorGcd A J)).comap
        (detOp ((reducedMatrix A).submatrix S.1 J) j J).toLinearMap) ⊓
    rankSubspace A k).map (mulOp d (matrixInnerGcd A)).toLinearMap

theorem subspaceNAJ_def {d k : ℕ} (A : MatrixHInfty d d) (J : StrictlyInc k d) :
    subspaceNAJ A J =
      ((⨅ (S : {S : StrictlyInc k d // S ∈ goodRowSet A J}) (j : Fin k),
          (innerRange (goodMinorGcd A J)).comap
            (detOp ((reducedMatrix A).submatrix S.1 J) j J).toLinearMap) ⊓
        rankSubspace A k).map (mulOp d (matrixInnerGcd A)).toLinearMap := by rfl

/-- The determinantal factor $\mathcal{Q}_{\varphi_{J,A}}$ inside $\mathcal{N}_{A,J}$ is a
determinantal space based on $\varphi_{J,A}$ (when $1 \le k \le d$ and $J$ is good). -/
theorem isDetSpace_subspaceNAJ_left {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {A : MatrixHInfty d d} {J : StrictlyInc k d} (hJ : IsGoodMultiIndex A J) :
    IsDetSpace (goodMinorGcd A J)
      (⨅ (S : {S : StrictlyInc k d // S ∈ goodRowSet A J}) (j : Fin k),
        (innerRange (goodMinorGcd A J)).comap
          (detOp ((reducedMatrix A).submatrix S.1 J) j J).toLinearMap) := by
  classical
  let ι := {S : StrictlyInc k d // S ∈ goodRowSet A J} × Fin k
  have hfin : Finite ι := by
    have : Finite (StrictlyInc k d) :=
      Finite.of_injective (fun e : StrictlyInc k d ↦ (e : Fin k → Fin d)) DFunLike.coe_injective
    infer_instance
  let _ : Fintype ι := Fintype.ofFinite ι
  have : Nonempty ι := let ⟨S, hS⟩ := hJ; ⟨(⟨S, hS⟩, ⟨0, hk1⟩)⟩
  let n := Fintype.card ι
  have hn : 1 ≤ n := Fintype.card_pos
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  rw [isDetSpace_def]
  refine ⟨n, hn, fun i ↦ (innerRange (goodMinorGcd A J)).comap
    (detOp ((reducedMatrix A).submatrix (e i).1.1 J) (e i).2 J).toLinearMap, fun i ↦ ?_, ?_⟩
  · rw [isDetBrick_def]
    exact ⟨k, hk1, hkd, (reducedMatrix A).submatrix (e i).1.1 J, (e i).2, J, rfl⟩
  · ext F
    simp only [Submodule.mem_iInf]
    constructor
    · intro h i
      exact h (e i).1 (e i).2
    · intro h S j
      simpa using h (e.symm (S, j))

/-- $\mathcal{N}_{A, J}$ is closed and $S$-invariant (comment after Definition 3.16). -/
theorem isShiftInvariant_subspaceNAJ {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A : MatrixHInfty d d} (hA : HasMatrixRank A k) {J : StrictlyInc k d}
    (hJ : IsGoodMultiIndex A J) :
    IsShiftInvariant (subspaceNAJ A J) := by
  rw [subspaceNAJ_def]
  have hL := isShiftInvariant_iff.mp
    (isShiftInvariant_of_isDetSpace (isInnerElement_goodMinorGcd hJ)
      (isDetSpace_subspaceNAJ_left hk1 (le_of_lt hkd) hJ))
  have hR := isShiftInvariant_iff.mp (isShiftInvariant_rankSubspace hk1 hkd hA)
  have hinf : IsShiftInvariant
      ((⨅ (S : {S : StrictlyInc k d // S ∈ goodRowSet A J}) (j : Fin k),
        (innerRange (goodMinorGcd A J)).comap
          (detOp ((reducedMatrix A).submatrix S.1 J) j J).toLinearMap) ⊓
        rankSubspace A k) :=
    isShiftInvariant_iff.mpr ⟨hL.1.inter hR.1, fun F hF ↦ ⟨hL.2 F hF.1, hR.2 F hF.2⟩⟩
  exact hinf.map_mulOp_of_isInner (isInnerElement_matrixInnerGcd A)

/-- $\mathcal{N}_{A, J} \subseteq \phi_A \mathcal{R}(A) \subseteq \mathcal{R}(A)$. -/
theorem subspaceNAJ_le_rankSubspace {d k : ℕ} (A : MatrixHInfty d d) (J : StrictlyInc k d) :
    subspaceNAJ A J ≤ rankSubspace A k := by
  rw [subspaceNAJ_def]
  rintro _ ⟨F, hF, rfl⟩
  exact mulOp_mem_rankSubspace (matrixInnerGcd A) hF.2

end Papers.arxiv_2411_01933

end
end
