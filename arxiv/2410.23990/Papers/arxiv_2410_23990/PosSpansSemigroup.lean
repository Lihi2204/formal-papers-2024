module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kuhlmann, Timm Oertel, Robert
   Weismantel, "Sparse Approximation in Lattices and Semigroups", arXiv:2410.23990,
   https://arxiv.org/abs/2410.23990v3, DOI: https://doi.org/10.1007/s10107-026-02340-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Real.ConicCaratheodory
public import Papers.arxiv_2410_23990.Defs

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_23990.Lattices

/-!
# Positive-Spanning Semigroups (`cor_pos_spans_space`)

Formalizes Corollary 1 of Kuhlmann, Oertel, and Weismantel,
*Sparse Approximation in Lattices and Semigroups* (`arXiv:2410.23990`), showing that when the
columns of `A ∈ ℤ^{m × n}` positively span `ℝ^m` and `2m ≤ k ≤ n`, there exists an `m × k`
submatrix `D` of `A` achieving `app_{ℤ_{≥ 0}^n, k, ‖·‖_∞}(A) ≤ δ(A) / 2^{k - 2m + 1}`.

## Main declarations

* `hasFullRowRank_of_hull_realCol_eq_top`: positive spanning implies full row rank.
* `cor_pos_spans_space`: exponential sparse approximation bound for positive-spanning semigroups.
* `cor_pos_spans_space_witness`: unconditional joint-hypothesis witness for Corollary 1.

## Source correspondence

Section 2 (`\label{cor_pos_spans_space}`, lines 273–306) of
`sparse_approximation2.tex`.

## Formalization Notes

None.
-/

public section

open Matrix Set

namespace Papers.arxiv_2410_23990

section PosSpansSpace

/-- If the columns of `A : Matrix (Fin m) (Fin n) ℤ` positively span `ℝ^m`, then `A` has full
row rank. -/
theorem hasFullRowRank_of_hull_realCol_eq_top {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hpos : PointedCone.hull ℝ (Set.range (realCol A)) = ⊤) : HasFullRowRank A := by
  rw [hasFullRowRank_def]
  have hspan : Submodule.span ℝ (Set.range (intMatCast A).col) = ⊤ := by
    rw [← top_le_iff]; intro v _
    have hv : v ∈ PointedCone.hull ℝ (Set.range (realCol A)) := hpos ▸ Submodule.mem_top
    rw [PointedCone.mem_hull_set] at hv
    obtain ⟨f, hf_sub, _, rfl⟩ := hv
    refine Submodule.sum_mem _ fun u hu ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    obtain ⟨j, rfl⟩ := hf_sub hu; exact ⟨j, (realCol_eq_col A j).symm⟩
  have hr := congrArg (fun S : Submodule ℝ (Fin m → ℝ) ↦ Module.finrank ℝ S) hspan
  rw [Matrix.rank, Matrix.range_mulVecLin, hr, finrank_top, Module.finrank_fin_fun]

private lemma exists_rat_coeffs_of_linearIndependent_cols {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (hli : LinearIndependent ℝ (intMatCast M).col)
    (wℤ : Fin m → ℤ) (c : Fin r → ℝ) (hc : intMatCast M *ᵥ c = intVecCast wℤ) :
    ∃ q : Fin r → ℚ, ∀ j : Fin r, (q j : ℝ) = c j := by
  let Mℚ : Matrix (Fin m) (Fin r) ℚ := M.map Int.cast
  let Mℝ : Matrix (Fin m) (Fin r) ℝ := intMatCast M
  have hMℝ_eq : Mℝ = Mℚ.map (Rat.castHom ℝ) := by ext i j; simp [Mℝ, Mℚ, intMatCast_apply]
  let Gℚ : Matrix (Fin r) (Fin r) ℚ := Mℚᵀ * Mℚ
  let Gℝ : Matrix (Fin r) (Fin r) ℝ := Mℝᵀ * Mℝ
  have hGℝ_eq : Gℝ = Gℚ.map (Rat.castHom ℝ) := by
    dsimp only [Gℝ, Gℚ]; rw [hMℝ_eq, ← Matrix.transpose_map, ← Matrix.map_mul]
  have hGℚ_det : Gℚ.det ≠ 0 := by
    intro hdet0
    obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hdot0 : (Mℚ *ᵥ u) ⬝ᵥ (Mℚ *ᵥ u) = 0 := by
      have h1 : u ⬝ᵥ (Gℚ *ᵥ u) = 0 := by rw [hu_mul, dotProduct_zero]
      rwa [show Gℚ *ᵥ u = Mℚᵀ *ᵥ (Mℚ *ᵥ u) from (Matrix.mulVec_mulVec u Mℚᵀ Mℚ).symm,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h1
    have hcoord0 : ∀ i : Fin m, (Mℚ *ᵥ u) i = 0 := fun i ↦ by
      have hmul0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg ((Mℚ *ᵥ u) j))).mp
          hdot0 i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hmul0
    have hMℝu : Mℝ *ᵥ (fun j ↦ (u j : ℝ)) = 0 := by
      ext i
      have hcast : (Mℝ *ᵥ fun j ↦ (u j : ℝ)) i = (((Mℚ *ᵥ u) i : ℚ) : ℝ) := by
        rw [hMℝ_eq]; simp [Matrix.mulVec, dotProduct]
      rw [hcast, hcoord0 i, Rat.cast_zero, Pi.zero_apply]
    have huℝ0 : (fun j ↦ (u j : ℝ)) = 0 :=
      (Matrix.mulVec_injective_iff.mpr hli) (hMℝu.trans (Matrix.mulVec_zero Mℝ).symm)
    exact hu_ne (funext fun j ↦ Rat.cast_injective (α := ℝ) (by simpa using congr_fun huℝ0 j))
  let wℚ : Fin m → ℚ := fun i ↦ (wℤ i : ℚ)
  let q : Fin r → ℚ := Gℚ⁻¹ *ᵥ (Mℚᵀ *ᵥ wℚ)
  have hGq : Gℚ *ᵥ q = Mℚᵀ *ᵥ wℚ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Gℚ (isUnit_iff_ne_zero.mpr hGℚ_det),
      Matrix.one_mulVec]
  have hGℝ_q : Gℝ *ᵥ (fun j ↦ (q j : ℝ)) = Mℝᵀ *ᵥ intVecCast wℤ := by
    ext j
    have h1 : (Gℝ *ᵥ (fun a ↦ (q a : ℝ))) j = (((Gℚ *ᵥ q) j : ℚ) : ℝ) := by
      rw [hGℝ_eq]; simp [Matrix.mulVec, dotProduct]
    have h2 : (Mℝᵀ *ᵥ intVecCast wℤ) j = (((Mℚᵀ *ᵥ wℚ) j : ℚ) : ℝ) := by
      rw [hMℝ_eq]; simp [Matrix.mulVec, dotProduct, wℚ, intVecCast_apply]
    rw [h1, h2, hGq]
  have hGℝ_c : Gℝ *ᵥ c = Mℝᵀ *ᵥ intVecCast wℤ := by
    dsimp only [Gℝ]; rw [← Matrix.mulVec_mulVec]; exact congrArg (Mℝᵀ *ᵥ ·) hc
  have hGℝ_det : Gℝ.det ≠ 0 := by
    rw [hGℝ_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact Rat.cast_ne_zero.mpr hGℚ_det
  have heq : (fun j ↦ (q j : ℝ)) = c :=
    sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hGℝ_det
      (by rw [Matrix.mulVec_sub, hGℝ_q, hGℝ_c, sub_self]))
  exact ⟨q, fun j ↦ congr_fun heq j⟩

private lemma exists_pos_int_relation_of_hull_eq_top {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (hpos : PointedCone.hull ℝ (Set.range (realCol A)) = ⊤)
    (s₀ : Fin m ↪ Fin n) :
    ∃ (r : ℕ) (_ : r ≤ m) (t : Fin r → Fin n) (N : Fin r → ℕ) (L : ℕ),
      0 < L ∧
      ∑ j : Fin r, (N j : ℤ) • A.col (t j) + ∑ i : Fin m, (L : ℤ) • A.col (s₀ i) = 0 := by
  let w : Fin m → ℝ := - ∑ i : Fin m, realCol A (s₀ i)
  have hw_mem : w ∈ PointedCone.hull ℝ (Set.range (realCol A)) := hpos ▸ Submodule.mem_top
  obtain ⟨r, hr_le, c, v, hc_pos, hv_mem, hv_li, hv_sum⟩ :=
    PointedCone.exists_linearIndependent_pos_sum_of_mem_hull hw_mem
  have hr : r ≤ m := hr_le.trans_eq (Module.finrank_fin_fun ℝ)
  choose t ht using hv_mem
  let M : Matrix (Fin m) (Fin r) ℤ := A.submatrix id t
  have hM_li : LinearIndependent ℝ (intMatCast M).col := by
    have hcol : (intMatCast M).col = v := funext fun j ↦ by ext i; simp [M, ← ht j, realCol_apply]
    rwa [hcol]
  let wℤ : Fin m → ℤ := - ∑ i : Fin m, A.col (s₀ i)
  have hw_cast : intVecCast wℤ = w := by ext i; simp [w, wℤ, intVecCast_apply, Finset.sum_apply]
  have hMc : intMatCast M *ᵥ c = intVecCast wℤ := by
    rw [hw_cast, ← hv_sum, intMatCast_mulVec_eq_sum_realCol]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ext i; simp [M, realCol_apply, ← ht j]
  obtain ⟨q, hq⟩ := exists_rat_coeffs_of_linearIndependent_cols M hM_li wℤ c hMc
  have hq_pos : ∀ j : Fin r, 0 < q j := fun j ↦ by
    have : (0 : ℝ) < (q j : ℝ) := (hq j).symm ▸ hc_pos j
    exact_mod_cast this
  let L : ℕ := ∏ j : Fin r, (q j).den
  have hL_pos : 0 < L := Finset.prod_pos fun j _ ↦ (q j).den_pos
  let N : Fin r → ℕ := fun j ↦ (L / (q j).den) * (q j).num.toNat
  have hN_eq : ∀ j : Fin r, (N j : ℝ) = (L : ℝ) * c j := fun j ↦ by
    have hdvd : (q j).den ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hden_pos : (0 : ℝ) < ((q j).den : ℝ) := by exact_mod_cast (q j).den_pos
    have hnum_eq : (((q j).num.toNat : ℕ) : ℝ) = ((q j).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq_pos j).le)
    have hL_div : ((L / (q j).den : ℕ) : ℝ) * ((q j).den : ℝ) = (L : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    calc (N j : ℝ) = ((L / (q j).den : ℕ) : ℝ) * ((q j).num : ℝ) := by
          dsimp only [N]; rw [Nat.cast_mul, hnum_eq]
      _ = (((L / (q j).den : ℕ) : ℝ) * ((q j).den : ℝ)) *
            (((q j).num : ℝ) / ((q j).den : ℝ)) := by field_simp [hden_pos.ne']
      _ = (L : ℝ) * c j := by rw [hL_div, ← Rat.cast_def, hq j]
  have hsum_real :
      ∑ j : Fin r, (N j : ℝ) • realCol A (t j) + ∑ i : Fin m, (L : ℝ) • realCol A (s₀ i) = 0 := by
    have h1 : ∑ j : Fin r, (N j : ℝ) • realCol A (t j) = (L : ℝ) • w := by
      rw [← hv_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hN_eq j, smul_smul, ← ht j]
    have h2 : ∑ i : Fin m, (L : ℝ) • realCol A (s₀ i) = -((L : ℝ) • w) := by
      dsimp only [w]; rw [smul_neg, neg_neg, Finset.smul_sum]
    rw [h1, h2, add_neg_cancel]
  refine ⟨r, hr, t, N, L, hL_pos, funext fun i ↦ ?_⟩
  apply Int.cast_injective (α := ℝ)
  simpa [Finset.sum_apply, realCol_apply] using congr_fun hsum_real i

private lemma exists_nat_mulVec_eq_submatrix_mulVec {m n k' k r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (s₀ : Fin m ↪ Fin n) (hs₀_det : (A.submatrix id s₀).det ≠ 0)
    (s' : Fin k' ↪ Fin n) (t : Fin r → Fin n) (s : Fin k ↪ Fin n)
    (hs'_sub : ∀ a : Fin k', ∃ b : Fin k, s b = s' a)
    (hs₀_sub : ∀ i : Fin m, ∃ b : Fin k, s b = s₀ i)
    (ht_sub : ∀ j : Fin r, ∃ b : Fin k, s b = t j)
    (N : Fin r → ℕ) (L : ℕ) (hL_pos : 0 < L)
    (hrel : ∑ j : Fin r, (N j : ℤ) • A.col (t j) + ∑ i : Fin m, (L : ℤ) • A.col (s₀ i) = 0)
    (x : Fin k' → ℤ) :
    ∃ y : Fin k → ℕ, A.submatrix id s *ᵥ (fun b ↦ (y b : ℤ)) = A.submatrix id s' *ᵥ x := by
  let D : Matrix (Fin m) (Fin k) ℤ := A.submatrix id s
  let S : AddSubmonoid (Fin m → ℤ) := AddSubmonoid.closure (Set.range D.col)
  have hcol_mem : ∀ c : Fin n, (∃ b : Fin k, s b = c) → A.col c ∈ S := by
    rintro c ⟨b, rfl⟩
    have hcol : A.col (s b) = D.col b := by ext i; simp [D]
    rw [hcol]; exact AddSubmonoid.subset_closure ⟨b, rfl⟩
  let B : Matrix (Fin m) (Fin m) ℤ := A.submatrix id s₀
  let d : ℕ := B.det.natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr hs₀_det
  let sgn : ℤ := if 0 < B.det then 1 else -1
  have hsgn_det : sgn * B.det = (d : ℤ) := by
    dsimp only [sgn, d]
    by_cases h : 0 < B.det
    · rw [ite_eq_left h, one_mul]; exact (Int.natAbs_of_nonneg h.le).symm
    · rw [ite_eq_right h]
      have hnat : ((-B.det).natAbs : ℤ) = -B.det :=
        Int.natAbs_of_nonneg (neg_nonneg.mpr (le_of_not_gt h))
      rw [← Int.natAbs_neg B.det, hnat]; ring
  have hterm_mem : ∀ a : Fin k', x a • A.col (s' a) ∈ S := fun a ↦ by
    by_cases hxa : 0 ≤ x a
    · have hx_eq : x a = ((x a).toNat : ℤ) := (Int.toNat_of_nonneg hxa).symm
      rw [hx_eq, natCast_zsmul]; exact S.nsmul_mem (hcol_mem (s' a) (hs'_sub a)) _
    · let u : Fin m → ℤ := sgn • (B.adjugate *ᵥ (x a • A.col (s' a)))
      have hBu : B *ᵥ u = (d : ℤ) • (x a • A.col (s' a)) := by
        dsimp only [u]
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
          Matrix.one_mulVec, smul_smul, hsgn_det]
      have hBu_sum : B *ᵥ u = ∑ i : Fin m, u i • A.col (s₀ i) := by
        ext r; simp [Matrix.mulVec, dotProduct, B, mul_comm]
      let M : ℕ := Finset.univ.sup fun i : Fin m ↦ (-u i).toNat
      have hu_nonneg : ∀ i : Fin m, 0 ≤ u i + (M : ℤ) * (L : ℤ) := fun i ↦ by
        have hle1 : (-u i).toNat ≤ M :=
          Finset.le_sup (f := fun j : Fin m ↦ (-u j).toNat) (Finset.mem_univ i)
        have hle2 : -u i ≤ ((-u i).toNat : ℤ) := Int.self_le_toNat (-u i)
        have hle3 : (M : ℤ) ≤ (M : ℤ) * (L : ℤ) := by have : 1 ≤ L := hL_pos; nlinarith
        linarith
      have hd_eq : (d : ℤ) • (x a • A.col (s' a)) =
          ∑ i : Fin m, ((u i + (M : ℤ) * (L : ℤ)).toNat : ℤ) • A.col (s₀ i) +
            ∑ j : Fin r, ((M * N j : ℕ) : ℤ) • A.col (t j) := by
        have hzero_mul : (M : ℤ) • (∑ j : Fin r, (N j : ℤ) • A.col (t j) +
            ∑ i : Fin m, (L : ℤ) • A.col (s₀ i)) = 0 := by rw [hrel, smul_zero]
        ext row
        have hBu_row := congr_fun hBu row
        have hBu_sum_row := congr_fun hBu_sum row
        have hzero_row := congr_fun hzero_mul row
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          at hBu_row hBu_sum_row hzero_row ⊢
        have hu_coe : ∀ i : Fin m, ((u i + (M : ℤ) * (L : ℤ)).toNat : ℤ) =
            u i + (M : ℤ) * (L : ℤ) := fun i ↦ Int.toNat_of_nonneg (hu_nonneg i)
        simp only [hu_coe, Nat.cast_mul, add_mul, Finset.sum_add_distrib]
        have hmul_sum : (M : ℤ) * ∑ j : Fin r, (N j : ℤ) * A.col (t j) row =
            ∑ j : Fin r, (M : ℤ) * (N j : ℤ) * A.col (t j) row := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hmul_sum2 : (M : ℤ) * ∑ i : Fin m, (L : ℤ) * A.col (s₀ i) row =
            ∑ i : Fin m, (M : ℤ) * (L : ℤ) * A.col (s₀ i) row := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hre : (M : ℤ) * ((∑ j : Fin r, (N j : ℤ) * A.col (t j) row) +
            (∑ i : Fin m, (L : ℤ) * A.col (s₀ i) row)) = 0 := hzero_row
        rw [mul_add] at hre
        linarith [hBu_row, hBu_sum_row, hmul_sum, hmul_sum2, hre]
      have hdecomp : x a • A.col (s' a) =
          (d : ℤ) • (x a • A.col (s' a)) + (((d - 1) * (-x a).toNat : ℕ) : ℤ) • A.col (s' a) := by
        have hx_neg : ((-x a).toNat : ℤ) = -x a := Int.toNat_of_nonneg (by omega)
        have hd_sub : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Int.ofNat_sub hd_pos
        rw [smul_smul, Nat.cast_mul, hd_sub, hx_neg, ← add_smul]; congr 1; ring
      rw [hdecomp, hd_eq]
      refine S.add_mem (S.add_mem ?_ ?_) ?_
      · refine S.sum_mem fun i _ ↦ ?_
        rw [natCast_zsmul]; exact S.nsmul_mem (hcol_mem (s₀ i) (hs₀_sub i)) _
      · refine S.sum_mem fun j _ ↦ ?_
        rw [natCast_zsmul]; exact S.nsmul_mem (hcol_mem (t j) (ht_sub j)) _
      · rw [natCast_zsmul]; exact S.nsmul_mem (hcol_mem (s' a) (hs'_sub a)) _
  have hsum_mem : A.submatrix id s' *ᵥ x ∈ S := by
    have hsum : A.submatrix id s' *ᵥ x = ∑ a : Fin k', x a • A.col (s' a) := by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum]; exact S.sum_mem fun a _ ↦ hterm_mem a
  have hchar : ∀ v ∈ S, ∃ y : Fin k → ℕ, D *ᵥ (fun b ↦ (y b : ℤ)) = v := fun v hv ↦ by
    induction hv using AddSubmonoid.closure_induction with
    | mem w hw =>
      obtain ⟨b, rfl⟩ := hw
      exact ⟨Pi.single b 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    | zero =>
      exact ⟨0, by
        rw [show (fun b : Fin k ↦ ((0 : Fin k → ℕ) b : ℤ)) = 0 from rfl, Matrix.mulVec_zero]⟩
    | add _ _ _ _ ihu ihv =>
      obtain ⟨yu, hyu⟩ := ihu; obtain ⟨yv, hyv⟩ := ihv
      have hcast : (fun b ↦ ((yu + yv) b : ℤ)) = (fun b ↦ (yu b : ℤ)) + (fun b ↦ (yv b : ℤ)) := by
        ext b; simp
      exact ⟨yu + yv, by rw [hcast, Matrix.mulVec_add, hyu, hyv]⟩
  exact hchar _ hsum_mem

/-- If the columns of `A ∈ ℤ^{m × n}` positively span `ℝ^m`
(`PointedCone.hull ℝ (Set.range (realCol A)) = ⊤`) and `2 * m ≤ k ≤ n`, there exists an `m × k`
submatrix `D` of `A` such that
`app_{ℤ≥0^n, k, ‖·‖_∞}(A) ≤ submatrixApp (intLattice A) ℤ≥0^k ‖·‖_∞ D ≤ δ(A) / 2^{k - 2m + 1}`. -/
theorem cor_pos_spans_space {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hpos : PointedCone.hull ℝ (Set.range (realCol A)) = ⊤)
    (hmk : 2 * m ≤ k) (hkn : k ≤ n) :
    ∃ s : Fin k ↪ Fin n,
      app (natVecCast '' Set.univ) k linfNorm (intMatCast A) ≤
        submatrixApp (intLattice A) (natVecCast '' Set.univ) linfNorm
          (intMatCast (A.submatrix id s)) ∧
      submatrixApp (intLattice A) (natVecCast '' Set.univ) linfNorm
        (intMatCast (A.submatrix id s)) ≤
          (minInvertibleSubdet A : ℝ) / (2 : ℝ) ^ (k - 2 * m + 1) := by
  classical
  have hA : HasFullRowRank A := hasFullRowRank_of_hull_realCol_eq_top hpos
  obtain ⟨s₀, hs₀_det, hs₀_min⟩ := exists_submatrix_natAbs_det_eq_minInvertibleSubdet hA
  let k' : ℕ := k - m
  obtain ⟨s', hs'_basis, hs'_approx⟩ :=
    exists_submatrix_lattice_approx_with_basis (k := k') A s₀ hs₀_det hs₀_min (by omega) (by omega)
  obtain ⟨r, hr_le, t, N, L, hL_pos, hrel⟩ := exists_pos_int_relation_of_hull_eq_top A hpos s₀
  let U : Finset (Fin n) := Finset.univ.image s' ∪ Finset.univ.image t
  have hU_card : U.card ≤ k := by
    calc U.card
        ≤ (Finset.univ.image s').card + (Finset.univ.image t).card := Finset.card_union_le _ _
      _ ≤ k' + r := Nat.add_le_add
          ((Finset.card_image_le (s := Finset.univ) (f := s')).trans_eq (Fintype.card_fin k'))
          ((Finset.card_image_le (s := Finset.univ) (f := t)).trans_eq (Fintype.card_fin r))
      _ ≤ k := by omega
  have hdiff_le : k - U.card ≤ (Finset.univ \ U).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨V, hV_sub, hV_card⟩ := Finset.exists_subset_card_eq hdiff_le
  have hUV_card : (U ∪ V).card = k := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hV_sub), hV_card]; omega
  let eUV : Fin k ≃o ↥(U ∪ V) := (U ∪ V).orderIsoOfFin hUV_card
  let s : Fin k ↪ Fin n := ⟨fun b ↦ (eUV b).1, fun _ _ hab ↦ eUV.injective (Subtype.ext hab)⟩
  have hmem_s : ∀ c ∈ U, ∃ b : Fin k, s b = c := fun c hc ↦
    ⟨eUV.symm ⟨c, Finset.mem_union_left V hc⟩,
      congrArg Subtype.val (eUV.apply_symm_apply ⟨c, Finset.mem_union_left V hc⟩)⟩
  have hs'_sub : ∀ a : Fin k', ∃ b : Fin k, s b = s' a := fun a ↦
    hmem_s (s' a) (Finset.mem_union_left _ (Finset.mem_image_of_mem s' (Finset.mem_univ a)))
  have hs₀_sub : ∀ i : Fin m, ∃ b : Fin k, s b = s₀ i := fun i ↦ by
    obtain ⟨a, ha⟩ := hs'_basis i; exact ha ▸ hs'_sub a
  have ht_sub : ∀ j : Fin r, ∃ b : Fin k, s b = t j := fun j ↦
    hmem_s (t j) (Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ j)))
  have hsub_at_le : ∀ b ∈ intLattice A,
      submatrixAppAt (natVecCast '' Set.univ) linfNorm (intMatCast (A.submatrix id s)) b ≤
        (minInvertibleSubdet A : ℝ) / (2 : ℝ) ^ (k - 2 * m + 1) := fun b hb ↦ by
    obtain ⟨x, hx⟩ := hs'_approx b hb
    rw [show k' - m + 1 = k - 2 * m + 1 by omega] at hx
    obtain ⟨y, hy⟩ := exists_nat_mulVec_eq_submatrix_mulVec A s₀ hs₀_det s' t s
      hs'_sub hs₀_sub ht_sub N L hL_pos hrel x
    have hvec : intMatCast (A.submatrix id s) *ᵥ natVecCast y =
        intMatCast (A.submatrix id s') *ᵥ intVecCast x := by
      rw [intMatCast_mulVec_natVecCast, intMatCast_mulVec_intVecCast]; exact congrArg intVecCast hy
    have hbdd : BddBelow {r : ℝ | ∃ v ∈ natVecCast '' Set.univ,
        r = linfNorm (intMatCast (A.submatrix id s) *ᵥ v - b)} :=
      ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ linfNorm_nonneg _⟩
    rw [submatrixAppAt_def]
    exact (csInf_le hbdd ⟨natVecCast y, ⟨y, Set.mem_univ y, rfl⟩, rfl⟩).trans (hvec ▸ hx)
  have hsemi_le_lat : intSemigroup A ⊆ intLattice A := fun _ ⟨y, hy⟩ ↦
    ⟨fun j ↦ (y j : ℤ), by simpa using hy⟩
  have hbdd_lat : BddAbove {r : ℝ | ∃ b ∈ intLattice A,
      r = submatrixAppAt (natVecCast '' Set.univ) linfNorm (intMatCast (A.submatrix id s)) b} :=
    ⟨(minInvertibleSubdet A : ℝ) / (2 : ℝ) ^ (k - 2 * m + 1),
      fun _ ⟨b, hb, hr⟩ ↦ hr ▸ hsub_at_le b hb⟩
  refine ⟨s, ?_, ?_⟩
  · have h1 : app (natVecCast '' Set.univ) k linfNorm (intMatCast A) ≤
        submatrixApp ((fun x ↦ intMatCast A *ᵥ x) '' Set.range natVecCast)
          (natVecCast '' Set.univ) linfNorm (intMatCast (A.submatrix id s)) := by
      simp_rw [Set.image_univ]; rw [intMatCast_submatrix]
      refine app_le_submatrixApp_nat linfNorm linfNorm_nonneg (intMatCast A) s
        ⟨(minInvertibleSubdet A : ℝ) / (2 : ℝ) ^ (k - 2 * m + 1), ?_⟩
      rintro _ ⟨b, hb, rfl⟩
      simpa only [← Set.image_univ, ← intMatCast_submatrix] using
        hsub_at_le b (hsemi_le_lat (by rw [intSemigroup_eq_image]; exact hb))
    have h2 : submatrixApp ((fun x ↦ intMatCast A *ᵥ x) '' Set.range natVecCast)
        (natVecCast '' Set.univ) linfNorm (intMatCast (A.submatrix id s)) ≤
        submatrixApp (intLattice A) (natVecCast '' Set.univ) linfNorm
          (intMatCast (A.submatrix id s)) := by
      rw [← intSemigroup_eq_image, submatrixApp_def, submatrixApp_def]
      refine csSup_le ⟨submatrixAppAt (natVecCast '' Set.univ) linfNorm
          (intMatCast (A.submatrix id s)) 0, ⟨0, zero_mem_intSemigroup A, rfl⟩⟩ ?_
      rintro _ ⟨b, hb, rfl⟩; exact le_csSup hbdd_lat ⟨b, hsemi_le_lat hb, rfl⟩
    exact h1.trans h2
  · rw [submatrixApp_def]
    refine csSup_le ⟨submatrixAppAt (natVecCast '' Set.univ) linfNorm
        (intMatCast (A.submatrix id s)) 0, ⟨0, zero_mem_intLattice A, rfl⟩⟩ ?_
    rintro _ ⟨b, hb, rfl⟩; exact hsub_at_le b hb

/-- Unconditional non-degenerate witness showing that the Corollary 1 hypotheses
(`PointedCone.hull ℝ (Set.range (realCol A)) = ⊤`, `2 * m ≤ k`, and `k ≤ n`) are jointly
satisfiable for `m = 2`, `n = 4`, `k = 4`, and `A = ![![1, 0, -1, 0], ![0, 1, 0, -1]]`. -/
theorem cor_pos_spans_space_witness :
    let A : Matrix (Fin 2) (Fin 4) ℤ := Matrix.of ![![1, 0, -1, 0], ![0, 1, 0, -1]]
    PointedCone.hull ℝ (Set.range (realCol A)) = ⊤ ∧ 2 * 2 ≤ 4 ∧ 4 ≤ 4 := by
  dsimp only
  refine ⟨?_, by omega, le_rfl⟩
  let A : Matrix (Fin 2) (Fin 4) ℤ := Matrix.of ![![1, 0, -1, 0], ![0, 1, 0, -1]]
  rw [← top_le_iff]; intro v _
  have hv_decomp : v =
      max (v 0) 0 • realCol A 0 + max (v 1) 0 • realCol A 1 +
        max (-v 0) 0 • realCol A 2 + max (-v 1) 0 • realCol A 3 := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, realCol_apply,
        smul_eq_mul]
      by_cases h0 : 0 ≤ v 0
      · have hneg : -v 0 ≤ 0 := neg_nonpos.mpr h0
        rw [max_eq_left h0, max_eq_right hneg]; simp [A]
      · have hlt : v 0 ≤ 0 := le_of_not_ge h0
        have hneg : 0 ≤ -v 0 := neg_nonneg.mpr hlt
        rw [max_eq_right hlt, max_eq_left hneg]; simp [A]
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, realCol_apply,
        smul_eq_mul]
      by_cases h1 : 0 ≤ v 1
      · have hneg : -v 1 ≤ 0 := neg_nonpos.mpr h1
        rw [max_eq_left h1, max_eq_right hneg]; simp [A]
      · have hlt : v 1 ≤ 0 := le_of_not_ge h1
        have hneg : 0 ≤ -v 1 := neg_nonneg.mpr hlt
        rw [max_eq_right hlt, max_eq_left hneg]; simp [A]
  rw [hv_decomp]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact PointedCone.smul_mem _ (le_max_right _ 0) (PointedCone.subset_hull ⟨0, rfl⟩)
  · exact PointedCone.smul_mem _ (le_max_right _ 0) (PointedCone.subset_hull ⟨1, rfl⟩)
  · exact PointedCone.smul_mem _ (le_max_right _ 0) (PointedCone.subset_hull ⟨2, rfl⟩)
  · exact PointedCone.smul_mem _ (le_max_right _ 0) (PointedCone.subset_hull ⟨3, rfl⟩)

end PosSpansSpace

end Papers.arxiv_2410_23990

end
