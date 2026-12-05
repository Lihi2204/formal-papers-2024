module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A, "On the resistance
   regular graphs", arXiv:2405.18177, https://arxiv.org/abs/2405.18177. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2405_18177.Defs

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.LinearAlgebra.Matrix.Block
import Papers.arxiv_2405_18177.LaplacianSpectrum
import Papers.arxiv_2405_18177.Preliminaries

/-!
# Resistance Spectrum and Energy of `K_n × K₂`

Formalizes the resistance spectrum, resistance energy, and resistance regularity of the
Cartesian product `K_n □ K₂` (over both `Bool` and `Fin 2`) from Section 5 (*Resistance
spectrum*, `resreg.tex:736-775`) of Haritha T and Chithra A, "On the resistance regular graphs"
(`arXiv:2405.18177`).

## Main declarations

- **Cartesian product `K_n × K₂` over `Bool`**: `resSpectrum_completeGraph_boxProd_top_bool`,
  `resEnergy_completeGraph_boxProd_top_bool`, `isResRegularOf_completeGraph_boxProd_top_bool`.
- **Cartesian product `K_n × K₂` over `Fin 2`**: `resSpectrum_completeGraph_boxProd_top_fin_two`,
  `resEnergy_completeGraph_boxProd_top_fin_two`,
  `isResRegularOf_completeGraph_boxProd_top_fin_two`.

## Source correspondence

- `resreg.tex:736-741`: `resSpectrum_completeGraph_boxProd_top_bool`,
  `resSpectrum_completeGraph_boxProd_top_fin_two`.
- `resreg.tex:770-772`: `resEnergy_completeGraph_boxProd_top_bool`,
  `resEnergy_completeGraph_boxProd_top_fin_two`.
- `resreg.tex:773-775`: `isResRegularOf_completeGraph_boxProd_top_bool`,
  `isResRegularOf_completeGraph_boxProd_top_fin_two`.
-/

public section

namespace Papers.arxiv_2405_18177

open ElectricalNetwork SimpleGraph
open scoped Matrix

section CompleteBoxTopSpectrum

private def sumEquivProdBool (V : Type*) : V ⊕ V ≃ V × Bool where
  toFun := Sum.elim (fun u ↦ (u, false)) (fun u ↦ (u, true))
  invFun p := if p.2 then Sum.inr p.1 else Sum.inl p.1
  left_inv x := by cases x <;> rfl
  right_inv p := by rcases p with ⟨u, b⟩; cases b <;> rfl

private noncomputable def completeBoxB₀ (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (-2 * ((n : ℝ) + 1) / (n * (n + 2))) • (1 : Matrix (Fin n) (Fin n) ℝ) +
    (2 * ((n : ℝ) + 1) / (n * (n + 2))) • allOnesMatrix (Fin n)

private noncomputable def completeBoxB₁ (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (-2 / ((n : ℝ) * (n + 2))) • (1 : Matrix (Fin n) (Fin n) ℝ) +
    ((3 * (n : ℝ) + 2) / (n * (n + 2))) • allOnesMatrix (Fin n)

private lemma completeBoxB₀_add_completeBoxB₁ {n : ℕ} (hn : 1 ≤ n) :
    completeBoxB₀ n + completeBoxB₁ n =
      (-2 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        ((5 * (n : ℝ) + 4) / (n * (n + 2))) • allOnesMatrix (Fin n) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  ext i j
  simp only [completeBoxB₀, completeBoxB₁, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    allOnesMatrix_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij] <;> field_simp [hn_ne, hn2_ne] <;> ring

private lemma completeBoxB₀_sub_completeBoxB₁ {n : ℕ} (hn : 1 ≤ n) :
    completeBoxB₀ n - completeBoxB₁ n =
      (-2 / ((n : ℝ) + 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (-1 / ((n : ℝ) + 2)) • allOnesMatrix (Fin n) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  ext i j
  simp only [completeBoxB₀, completeBoxB₁, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, allOnesMatrix_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij] <;> field_simp [hn_ne, hn2_ne] <;> ring

private lemma resMatrix_completeBoxBool_reindex {n : ℕ} (hn : 1 ≤ n) :
    let H := (⊤ : SimpleGraph (Fin n)).boxProd (⊤ : SimpleGraph Bool)
    let e := sumEquivProdBool (Fin n)
    (resMatrix H).reindex e.symm e.symm =
      Matrix.fromBlocks (completeBoxB₀ n) (completeBoxB₁ n)
        (completeBoxB₁ n) (completeBoxB₀ n) := by
  intro H e
  let J := allOnesMatrix (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  have hconn : H.Connected := SimpleGraph.Connected.boxProd SimpleGraph.connected_top
    SimpleGraph.connected_top
  have hH_adj : ∀ u v : Fin n, ∀ a b : Bool,
      H.Adj (u, a) (v, b) ↔ (u ≠ v ∧ a = b) ∨ (u = v ∧ a ≠ b) := fun u v a b ↦ by
    simp [H, SimpleGraph.boxProd_adj, SimpleGraph.top_adj]; tauto
  have hdeg_eq : ∀ (i : Fin n) (b : Bool) [Fintype (H.neighborSet (i, b))],
      H.degree (i, b) = n := fun i b _ ↦ by
    rw [← H.card_neighborFinset_eq_degree]
    have hnf : H.neighborFinset (i, b) =
        insert (i, !b) ((Finset.univ.erase i).image fun v ↦ (v, b)) := by
      ext ⟨v, c⟩
      rw [SimpleGraph.mem_neighborFinset, hH_adj]
      by_cases hcb : c = b
      · subst hcb
        simp [eq_comm, Ne.symm, Bool.eq_not_self]
      · have hc : c = !b := by cases b <;> cases c <;> simp_all
        subst hc
        simp [eq_comm]
    have hnot : (i, !b) ∉ (Finset.univ.erase i).image fun v : Fin n ↦ (v, b) := by
      simp
    rw [hnf, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (Prod.mk_left_injective b),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  let L₁ : Matrix (Fin n) (Fin n) ℝ := ((n : ℝ) + 1) • 1 - J
  let L₂ : Matrix (Fin n) (Fin n) ℝ := -1
  have hL : (H.lapMatrix ℝ).reindex e.symm e.symm = Matrix.fromBlocks L₁ L₂ L₂ᵀ L₁ := by
    ext (i | i) (j | j) <;>
      rw [Matrix.reindex_apply, Matrix.submatrix_apply] <;>
      simp only [Equiv.symm_symm, e, sumEquivProdBool, Equiv.coe_fn_mk, Sum.elim_inl,
        Sum.elim_inr, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.neg_apply, Matrix.one_apply, L₁, L₂, J, allOnesMatrix_apply, Matrix.smul_apply,
        smul_eq_mul] <;>
      by_cases hij : i = j
    · subst hij; simp [hdeg_eq]
    · simp [hij, hH_adj]
    · subst hij; simp [hH_adj]
    · simp [hij, hH_adj]
    · subst hij; simp [hH_adj]
    · simp [hij, Ne.symm hij, hH_adj]
    · subst hij; simp [hdeg_eq]
    · simp [hij, hH_adj]
  have hJJ : J * J = (n : ℝ) • J := by
    simpa [J, Fintype.card_fin] using allOnesMatrix_mul_allOnesMatrix (V := Fin n)
  let L₁_inv : Matrix (Fin n) (Fin n) ℝ := ((n : ℝ) + 1)⁻¹ • (1 + J)
  have hL₁_mul : L₁ * L₁_inv = 1 := by
    simp only [L₁, L₁_inv, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, hJJ]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      allOnesMatrix_apply, J, smul_eq_mul]
    by_cases hij : i = j <;> field_simp [hn1_ne] <;> ring
  have hL₁_inv_eq : L₁⁻¹ = L₁_inv := Matrix.inv_eq_right_inv hL₁_mul
  have hu : IsUnit L₁ := isUnit_submatrix_lapMatrix hconn e hL
  let K : Matrix (Fin n) (Fin n) ℝ := (n : ℝ) • 1 - J
  have hK_symm : K.IsHermitian := by
    ext i j; simp [K, J, allOnesMatrix_apply, Matrix.one_apply, eq_comm]
  have hKK : K * K = (n : ℝ) • K := by
    simp only [K, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hJJ]
    ext i j; simp [J, allOnesMatrix_apply, Matrix.one_apply]
  let M : Matrix (Fin n) (Fin n) ℝ := L₁ - L₂ * L₁⁻¹ * L₂ᵀ
  have hM_eq : M = (((n : ℝ) + 2) / ((n : ℝ) + 1)) • K := by
    simp only [M, L₂, Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.one_mul, Matrix.mul_one, neg_neg, hL₁_inv_eq, L₁, L₁_inv, K]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, J,
      allOnesMatrix_apply, smul_eq_mul]
    by_cases hij : i = j <;> field_simp [hn1_ne] <;> ring
  let D : Matrix (Fin n) (Fin n) ℝ := (((n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) • K
  have hM_herm : M.IsHermitian := by
    rw [hM_eq, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hK_symm.eq]
  have hD_pinv : M.hermitianPseudoInverse = D := by
    symm
    refine Matrix.eq_hermitianPseudoInverse_of_penrose hM_herm ?_ ?_ ?_ ?_
    · rw [hM_eq]
      simp only [D, Matrix.mul_smul, Matrix.smul_mul, hKK, smul_smul]
      congr 1; field_simp [hn_ne, hn1_ne, hn2_ne]
    · rw [hM_eq]
      simp only [D, Matrix.mul_smul, Matrix.smul_mul, hKK, smul_smul]
      congr 1; field_simp [hn_ne, hn1_ne, hn2_ne]
    · rw [hM_eq]
      simp only [D, Matrix.mul_smul, Matrix.smul_mul, hKK, Matrix.IsHermitian,
        Matrix.conjTranspose_smul, star_trivial, hK_symm.eq]
    · rw [hM_eq]
      simp only [D, Matrix.mul_smul, Matrix.smul_mul, hKK, Matrix.IsHermitian,
        Matrix.conjTranspose_smul, star_trivial, hK_symm.eq]
  let G_blk : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks M.hermitianPseudoInverse (-M.hermitianPseudoInverse * L₂ * L₁⁻¹)
      (-L₁⁻¹ * L₂ᵀ * M.hermitianPseudoInverse)
      (L₁⁻¹ + L₁⁻¹ * L₂ᵀ * M.hermitianPseudoInverse * L₂ * L₁⁻¹)
  have hinner_blk : (Matrix.fromBlocks L₁ L₂ L₂ᵀ L₁).IsInnerInverse G_blk :=
    isInnerInverse_lapMatrix_fromBlocks_schur e hL hu
  have hinner : (H.lapMatrix ℝ).IsInnerInverse (Matrix.reindex e e G_blk) := by
    rw [Matrix.isInnerInverse_iff] at hinner_blk ⊢
    have hLH : H.lapMatrix ℝ = Matrix.reindex e e (Matrix.fromBlocks L₁ L₂ L₂ᵀ L₁) := by
      rw [← hL]; ext u v; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hLH]
    simpa only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv] using
      congrArg (Matrix.reindex e e) hinner_blk
  have hKJ : K * J = 0 := by
    simp only [K, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hJJ, sub_self]
  have hJK : J * K = 0 := by
    simp only [K, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hJJ, sub_self]
  have hKL1 : K * L₁⁻¹ = ((n : ℝ) + 1)⁻¹ • K := by
    rw [hL₁_inv_eq]
    simp only [L₁_inv, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hKJ, add_zero]
  have hL1K : L₁⁻¹ * K = ((n : ℝ) + 1)⁻¹ • K := by
    rw [hL₁_inv_eq]
    simp only [L₁_inv, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hJK, add_zero]
  have hG₁₂ : (-M.hermitianPseudoInverse * L₂ * L₁⁻¹) =
      (1 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) • K := by
    rw [hD_pinv]
    simp only [D, L₂, Matrix.mul_neg, neg_neg, Matrix.mul_one, Matrix.smul_mul, hKL1, smul_smul]
    congr 1; field_simp [hn1_ne]
  have hG₂₁ : (-L₁⁻¹ * L₂ᵀ * M.hermitianPseudoInverse) =
      (1 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) • K := by
    rw [hD_pinv]
    simp only [D, L₂, Matrix.transpose_neg, Matrix.transpose_one, Matrix.mul_neg, neg_neg,
      Matrix.mul_one, Matrix.mul_smul, hL1K, smul_smul]
    congr 1; field_simp [hn1_ne]
  have hG₂₂ : L₁⁻¹ + L₁⁻¹ * L₂ᵀ * M.hermitianPseudoInverse * L₂ * L₁⁻¹ =
      ((n : ℝ) + 1)⁻¹ • (1 + J) +
        (1 / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) • K := by
    rw [hD_pinv]
    simp only [L₂, Matrix.transpose_neg, Matrix.transpose_one, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_one]
    rw [Matrix.mul_assoc L₁⁻¹ D L₁⁻¹,
      show D * L₁⁻¹ = (1 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) • K by
        simp only [D, Matrix.smul_mul, hKL1, smul_smul]; congr 1; field_simp [hn1_ne],
      Matrix.mul_smul, hL1K, smul_smul, hL₁_inv_eq]
    congr 2; field_simp [hn_ne, hn1_ne, hn2_ne]
  have hG_blk : G_blk = Matrix.fromBlocks D
      ((1 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) • K)
      ((1 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) • K)
      (((n : ℝ) + 1)⁻¹ • (1 + J) +
        (1 / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) • K) := by
    dsimp only [G_blk]
    rw [hG₁₂, hG₂₁, hG₂₂, hD_pinv]
  have hres_entry : ∀ a b : Fin n ⊕ Fin n,
      resDist H (e a) (e b) = G_blk a a + G_blk b b - G_blk a b - G_blk b a := fun a b ↦ by
    have h := resDist_eq_innerInv_entry hconn hinner (e a) (e b)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using h
  ext (i | i) (j | j)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, resMatrix_apply,
      hres_entry (.inl i) (.inl j), hG_blk, Matrix.fromBlocks_apply₁₁, D, K, J,
      allOnesMatrix_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
      completeBoxB₀, Matrix.add_apply]
    by_cases hij : i = j <;> simp [hij, Ne.symm] <;> field_simp [hn_ne, hn1_ne, hn2_ne] <;> ring
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, resMatrix_apply,
      hres_entry (.inl i) (.inr j), hG_blk, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, D, K, J,
      allOnesMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul, completeBoxB₁]
    by_cases hij : i = j <;> simp [hij, Ne.symm] <;> field_simp [hn_ne, hn1_ne, hn2_ne] <;> ring
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, resMatrix_apply,
      hres_entry (.inr i) (.inl j), hG_blk, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, D, K, J,
      allOnesMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul, completeBoxB₁]
    by_cases hij : i = j <;> simp [hij, Ne.symm] <;> field_simp [hn_ne, hn1_ne, hn2_ne] <;> ring
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, resMatrix_apply,
      hres_entry (.inr i) (.inr j), hG_blk, Matrix.fromBlocks_apply₂₂, K, J,
      allOnesMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul, completeBoxB₀]
    by_cases hij : i = j <;> simp [hij, Ne.symm] <;> field_simp [hn_ne, hn1_ne, hn2_ne] <;> ring

private def completeBoxBoolIsoFinTwo (n : ℕ) :
    ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph Bool)) ≃g
      ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))) where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin n))
    { toFun := fun b ↦ if b then 1 else 0
      invFun := fun i ↦ i == 1
      left_inv := fun b ↦ by cases b <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  map_rel_iff' {x y} := by
    rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩
    cases a <;> cases b <;> simp [SimpleGraph.boxProd_adj]

/-- **Resistance spectrum of `K_n × K₂` over `Bool` (`resreg.tex:736-741`)**: for `1 ≤ n`,
`Spec_R(K_n □ K₂)` consists of `(5n² + 2n - 4)/(n(n + 2))` and `-1` (each with multiplicity `1`),
and `-2/n` and `-2/(n + 2)` (each with multiplicity `n - 1`). -/
theorem resSpectrum_completeGraph_boxProd_top_bool {n : ℕ} (hn : 1 ≤ n) :
    resSpectrum ((⊤ : SimpleGraph (Fin n)).boxProd (⊤ : SimpleGraph Bool)) =
      { (5 * (n : ℝ) ^ 2 + 2 * n - 4) / (n * (n + 2)), -1 } +
        Multiset.replicate (n - 1) (-2 / (n : ℝ)) +
        Multiset.replicate (n - 1) (-2 / ((n : ℝ) + 2)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  let H := (⊤ : SimpleGraph (Fin n)).boxProd (⊤ : SimpleGraph Bool)
  have hblk := resMatrix_completeBoxBool_reindex hn
  have hcp : (resMatrix H).charpoly =
      (Matrix.fromBlocks (completeBoxB₀ n) (completeBoxB₁ n)
        (completeBoxB₁ n) (completeBoxB₀ n)).charpoly := by
    rw [← hblk, Matrix.charpoly_reindex]
  rw [resSpectrum_eq_roots, hcp, roots_charpoly_fromBlocks_symm_block]
  rw [completeBoxB₀_add_completeBoxB₁ hn, completeBoxB₀_sub_completeBoxB₁ hn,
    roots_charpoly_smul_one_add_smul_allOnes, roots_charpoly_smul_one_add_smul_allOnes,
    Fintype.card_fin]
  have hl1 : -2 / (n : ℝ) + (n : ℝ) * ((5 * (n : ℝ) + 4) / (n * (n + 2))) =
      (5 * (n : ℝ) ^ 2 + 2 * n - 4) / (n * (n + 2)) := by
    field_simp [hn_ne, hn2_ne]; ring
  have hl2 : -2 / ((n : ℝ) + 2) + (n : ℝ) * (-1 / ((n : ℝ) + 2)) = -1 := by
    field_simp [hn2_ne]; ring
  rw [hl1, hl2]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

/-- **Resistance energy of `K_n × K₂` over `Bool` (`resreg.tex:770-772`)**:
`E_R(K_n □ K₂) = (10n² + 4n - 8)/(n(n + 2))`. -/
theorem resEnergy_completeGraph_boxProd_top_bool {n : ℕ} (hn : 1 ≤ n) :
    resEnergy ((⊤ : SimpleGraph (Fin n)).boxProd (⊤ : SimpleGraph Bool)) =
      (10 * (n : ℝ) ^ 2 + 4 * n - 8) / (n * (n + 2)) := by
  have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have h1_pos : 0 ≤ (5 * (n : ℝ) ^ 2 + 2 * n - 4) / (n * (n + 2)) :=
    div_nonneg (by nlinarith) (by positivity)
  have h3_neg : -2 / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hn_pos.le
  have h4_neg : -2 / ((n : ℝ) + 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  rw [resEnergy_eq_sum_resSpectrum_abs, resSpectrum_completeGraph_boxProd_top_bool hn]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_replicate,
    Multiset.sum_replicate, nsmul_eq_mul, abs_of_nonneg h1_pos, abs_of_nonpos h3_neg,
    abs_of_nonpos h4_neg, Nat.cast_sub hn, Nat.cast_one]
  norm_num
  field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 2 ≠ 0)]
  ring

/-- **Resistance regularity of `K_n × K₂` over `Bool` (`resreg.tex:773-775`)**:
`K_n □ K₂` is `(5n² + 2n - 4)/(n(n + 2))`-resistance regular. -/
theorem isResRegularOf_completeGraph_boxProd_top_bool {n : ℕ} (hn : 1 ≤ n) :
    IsResRegularOf ((⊤ : SimpleGraph (Fin n)).boxProd (⊤ : SimpleGraph Bool))
      ((5 * (n : ℝ) ^ 2 + 2 * n - 4) / (n * (n + 2))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  let e := sumEquivProdBool (Fin n)
  have hblk := resMatrix_completeBoxBool_reindex hn
  rw [isResRegularOf_iff]
  intro x
  rw [resDegree_def, ← Equiv.sum_comp e]
  obtain ⟨a, rfl⟩ : ∃ a : Fin n ⊕ Fin n, e a = x := ⟨e.symm x, e.apply_symm_apply x⟩
  have hentry : ∀ b : Fin n ⊕ Fin n,
      resDist ((⊤ : SimpleGraph (Fin n)).boxProd (⊤ : SimpleGraph Bool)) (e a) (e b) =
        Matrix.fromBlocks (completeBoxB₀ n) (completeBoxB₁ n)
          (completeBoxB₁ n) (completeBoxB₀ n) a b := fun b ↦ by
    have h := congrFun (congrFun hblk a) b
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, resMatrix_apply] using h
  simp_rw [hentry, Fintype.sum_sum_type]
  have hsum_add : ∀ i : Fin n,
      (∑ j : Fin n, completeBoxB₀ n i j) + (∑ j : Fin n, completeBoxB₁ n i j) =
        (5 * (n : ℝ) ^ 2 + 2 * n - 4) / (n * (n + 2)) := fun i ↦ by
    rw [← Finset.sum_add_distrib]
    have hrow : ∀ j : Fin n, completeBoxB₀ n i j + completeBoxB₁ n i j =
        (if i = j then (-2 / (n : ℝ)) else 0) + (5 * (n : ℝ) + 4) / (n * (n + 2)) := fun j ↦ by
      rw [← Matrix.add_apply, completeBoxB₀_add_completeBoxB₁ hn]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnesMatrix_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne, hn2_ne]; ring
  cases a with
  | inl i => simpa using hsum_add i
  | inr i => simpa [add_comm] using hsum_add i

/-- **Resistance spectrum of `K_n × K₂` (`resreg.tex:736-741`)**: `Fin 2` presentation via
`Bool ≃ Fin 2`. -/
theorem resSpectrum_completeGraph_boxProd_top_fin_two {n : ℕ} (hn : 1 ≤ n) :
    resSpectrum ((⊤ : SimpleGraph (Fin n)).boxProd (⊤ : SimpleGraph (Fin 2))) =
      { (5 * (n : ℝ) ^ 2 + 2 * n - 4) / (n * (n + 2)), -1 } +
        Multiset.replicate (n - 1) (-2 / (n : ℝ)) +
        Multiset.replicate (n - 1) (-2 / ((n : ℝ) + 2)) :=
  (resSpectrum_map_iso (completeBoxBoolIsoFinTwo n)).symm.trans
    (resSpectrum_completeGraph_boxProd_top_bool hn)

/-- **Resistance energy of `K_n × K₂` (`resreg.tex:770-772`)**: `Fin 2` presentation via
`Bool ≃ Fin 2`. -/
theorem resEnergy_completeGraph_boxProd_top_fin_two {n : ℕ} (hn : 1 ≤ n) :
    resEnergy ((⊤ : SimpleGraph (Fin n)).boxProd (⊤ : SimpleGraph (Fin 2))) =
      (10 * (n : ℝ) ^ 2 + 4 * n - 8) / (n * (n + 2)) :=
  (resEnergy_map_iso (completeBoxBoolIsoFinTwo n)).symm.trans
    (resEnergy_completeGraph_boxProd_top_bool hn)

/-- **Resistance regularity of `K_n × K₂` (`resreg.tex:773-775`)**: `Fin 2` presentation via
`Bool ≃ Fin 2`. -/
theorem isResRegularOf_completeGraph_boxProd_top_fin_two {n : ℕ} (hn : 1 ≤ n) :
    IsResRegularOf ((⊤ : SimpleGraph (Fin n)).boxProd (⊤ : SimpleGraph (Fin 2)))
      ((5 * (n : ℝ) ^ 2 + 2 * n - 4) / (n * (n + 2))) :=
  (isResRegularOf_map_iso (completeBoxBoolIsoFinTwo n) _).mpr
    (isResRegularOf_completeGraph_boxProd_top_bool hn)

end CompleteBoxTopSpectrum

end Papers.arxiv_2405_18177
