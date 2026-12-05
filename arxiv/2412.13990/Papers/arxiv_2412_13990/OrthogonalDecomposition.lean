module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Alimisis, Bart Vandereycken, "A
   geodesic convexity-like structure for the polar decomposition of a square matrix",
   arXiv:2412.13990, https://arxiv.org/abs/2412.13990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13990.CanonicalForm

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Real Orthogonal Block-Diagonal Decomposition

This module proves the existence of the real block-diagonal canonical form $Q = P D P^T$ for
every orthogonal matrix $Q \in \mathbb{O}(n)$ from Section 3 of Alimisis and Vandereycken
(`arXiv:2412.13990`).

## Main declarations

* `Papers.arxiv_2412_13990.exists_orthBlockData`: every orthogonal matrix $Q \in \mathbb{O}(n)$
  decomposes as $Q = P D P^T$ with $P \in \mathbb{O}(n)$ and $D$ built from blocks $[1]$, $[-1]$,
  and $2 \times 2$ planar rotations $R(r_k)$ with $0 < r_k < \pi$.

## Source correspondence

* `main.tex` Section 3: canonical block form $Q = P D P^T$
  at lines 206–234.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_13990

open scoped Matrix

section OrthogonalDecomposition

private lemma rotation_plane_exists {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n)
    (hT_orth : ∀ x y, Inner.inner ℝ (T x) (T y) = Inner.inner ℝ x y)
    (W : Submodule ℝ (EuclideanSpace ℝ n))
    (hW_inv : ∀ w ∈ W, T w ∈ W)
    (hW_no_one : ∀ w ∈ W, T w = w → w = 0)
    (hW_no_neg_one : ∀ w ∈ W, T w = -w → w = 0)
    (hd : 0 < Module.finrank ℝ W) :
    ∃ (u v : EuclideanSpace ℝ n) (r : ℝ),
      u ∈ W ∧ v ∈ W ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ Inner.inner ℝ u v = 0 ∧
      0 < r ∧ r < Real.pi ∧
      T u = Real.cos r • u + Real.sin r • v ∧
      T v = -Real.sin r • u + Real.cos r • v := by
  classical
  have hT_norm : ∀ x, ‖T x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ n),
        ← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ n), hT_orth]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hT_inj : Function.Injective T := by
    intro x y hxy
    have h0 : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hn : ‖x - y‖ = 0 := by rw [← hT_norm, h0, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have hT_surj_all : Function.Surjective T := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hT_inj]
  have hT_surj_W : Function.Surjective (T.restrict hW_inv) := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj]
    intro x y hxy
    exact Subtype.ext (hT_inj (congrArg Subtype.val hxy))
  have hT_adj_W : ∀ w ∈ W, T.adjoint w ∈ W := by
    intro w hw
    obtain ⟨z, hz⟩ := hT_surj_W ⟨w, hw⟩
    have hz' : T z.1 = w := congrArg Subtype.val hz
    have heq : T.adjoint w = z.1 := by
      apply ext_inner_right ℝ
      intro y
      rw [LinearMap.adjoint_inner_left, ← hz', hT_orth]
    rw [heq]
    exact z.2
  let S : W →ₗ[ℝ] W :=
    { toFun := fun w ↦ ⟨T w.1 + T.adjoint w.1, W.add_mem (hW_inv w.1 w.2) (hT_adj_W w.1 w.2)⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun c x ↦ Subtype.ext (by simp [map_smul, smul_add]) }
  have hS_symm : ∀ x y : W, Inner.inner ℝ (S x) y = Inner.inner ℝ x (S y) := by
    intro x y
    change Inner.inner ℝ (T x.1 + T.adjoint x.1) y.1 =
      Inner.inner ℝ x.1 (T y.1 + T.adjoint y.1)
    rw [inner_add_left, inner_add_right, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_right, add_comm]
  let bW := stdOrthonormalBasis ℝ W
  let M : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ :=
    LinearMap.toMatrix bW.toBasis bW.toBasis S
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [M, Matrix.transpose_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rw [real_inner_comm]
    exact hS_symm (bW i) (bW j)
  let i0 : Fin (Module.finrank ℝ W) := ⟨0, hd⟩
  let v₀ : W := bW.repr.symm (hM_herm.eigenvectorBasis i0)
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [bW.repr.symm.norm_map, hM_herm.eigenvectorBasis.orthonormal.1 i0]
  have hv₀_eig : S v₀ = (hM_herm.eigenvalues i0) • v₀ := by
    apply bW.repr.injective
    rw [map_smul, bW.repr.apply_symm_apply]
    ext j
    have hmul := congrFun (hM_herm.mulVec_eigenvectorBasis i0) j
    have hmat := congrFun (LinearMap.toMatrix_mulVec_repr bW.toBasis bW.toBasis S v₀) j
    have hv₀_repr : ⇑(bW.toBasis.repr v₀) = (hM_herm.eigenvectorBasis i0).ofLp := by
      change (bW.repr v₀).ofLp = (hM_herm.eigenvectorBasis i0).ofLp
      rw [bW.repr.apply_symm_apply]
    rw [hv₀_repr] at hmat
    exact hmat.symm.trans hmul
  let u : EuclideanSpace ℝ n := v₀.1
  let μ : ℝ := hM_herm.eigenvalues i0
  have hu_mem : u ∈ W := v₀.2
  have hu_norm : ‖u‖ = 1 := hv₀_norm
  have hTu_adj : T u + T.adjoint u = μ • u := congrArg Subtype.val hv₀_eig
  have hTTu : T (T u) + u = μ • T u := by
    have h1 := congrArg T hTu_adj
    rw [map_add, map_smul] at h1
    have hadj : T (T.adjoint u) = u := by
      apply ext_inner_right ℝ
      intro y
      obtain ⟨z, hz⟩ := hT_surj_all y
      rw [← hz, hT_orth, LinearMap.adjoint_inner_left]
    rwa [hadj] at h1
  let c : ℝ := Inner.inner ℝ u (T u)
  have hsym_c : Inner.inner ℝ (T u) u = c := real_inner_comm u (T u)
  have hμ : μ = 2 * c := by
    have h1 := congrArg (Inner.inner ℝ u) hTu_adj
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one,
      LinearMap.adjoint_inner_right, hsym_c] at h1
    linarith
  have hc_le : |c| ≤ 1 := by
    have hcs := abs_real_inner_le_norm u (T u)
    rwa [hu_norm, hT_norm, hu_norm, mul_one] at hcs
  have hc_ne_one : c ≠ 1 := by
    intro hc1
    have hsub_sq : ‖T u - u‖ ^ 2 = 0 := by
      rw [← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ n), inner_sub_left, inner_sub_right,
        inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hT_norm, hu_norm,
        hsym_c]
      linarith
    have hTu_eq : T u = u := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))
    have hu0 : u = 0 := hW_no_one u hu_mem hTu_eq
    rw [hu0, norm_zero] at hu_norm
    norm_num at hu_norm
  have hc_ne_neg_one : c ≠ -1 := by
    intro hc1
    have hadd_sq : ‖T u + u‖ ^ 2 = 0 := by
      rw [← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ n), inner_add_left, inner_add_right,
        inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hT_norm, hu_norm,
        hsym_c]
      linarith
    have hTu_eq : T u = -u :=
      eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hadd_sq))
    have hu0 : u = 0 := hW_no_neg_one u hu_mem hTu_eq
    rw [hu0, norm_zero] at hu_norm
    norm_num at hu_norm
  have hc_gt : -1 < c := lt_of_le_of_ne (neg_le_of_abs_le hc_le) hc_ne_neg_one.symm
  have hc_lt : c < 1 := lt_of_le_of_ne (le_of_abs_le hc_le) hc_ne_one
  let r : ℝ := Real.arccos c
  have hr_pos : 0 < r := Real.arccos_pos.mpr hc_lt
  have hr_lt_pi : r < Real.pi := Real.arccos_lt_pi.mpr hc_gt
  have hcos_r : Real.cos r = c := Real.cos_arccos hc_gt.le hc_lt.le
  have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr_pos hr_lt_pi
  let v : EuclideanSpace ℝ n := (Real.sin r)⁻¹ • (T u - Real.cos r • u)
  have hv_mem : v ∈ W := W.smul_mem _ (W.sub_mem (hW_inv u hu_mem) (W.smul_mem _ hu_mem))
  have huv_orth : Inner.inner ℝ u v = 0 := by
    simp only [v, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hu_norm,
      one_pow, mul_one, hcos_r]
    dsimp only [c]
    ring
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by
      simp only [v, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin_pos, mul_pow,
        ← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ n), inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, hsym_c, hcos_r]
      rw [real_inner_self_eq_norm_sq, hT_norm, real_inner_self_eq_norm_sq, hu_norm]
      have hsc := Real.sin_sq_add_cos_sq r
      rw [hcos_r] at hsc
      have hsin_ne : Real.sin r ≠ 0 := hsin_pos.ne'
      field_simp
      nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hTu_eq : T u = Real.cos r • u + Real.sin r • v := by
    simp only [v, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, add_sub_cancel]
  have hTv_eq : T v = -Real.sin r • u + Real.cos r • v := by
    have hTTu' : T (T u) = (2 * c) • T u - u := by rw [← hμ]; exact eq_sub_of_add_eq hTTu
    simp only [v, map_smul, map_sub, hTTu', hcos_r]
    have hsc := Real.sin_sq_add_cos_sq r
    rw [hcos_r] at hsc
    have hsin_ne : Real.sin r ≠ 0 := hsin_pos.ne'
    ext i
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    have hu_id : (Real.sin r ^ 2 + c ^ 2) * u.ofLp i = u.ofLp i := by rw [hsc, one_mul]
    field_simp
    linarith
  exact ⟨u, v, r, hu_mem, hv_mem, hu_norm, hv_norm, huv_orth, hr_pos, hr_lt_pi, hTu_eq, hTv_eq⟩

private lemma orth_invariant_plane_decomp {n : Type*} [Fintype n]
    (T : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n)
    (hT_orth : ∀ x y, Inner.inner ℝ (T x) (T y) = Inner.inner ℝ x y)
    (hT_inj : Function.Injective T)
    (d : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ n))
    (hdW : Module.finrank ℝ W = d)
    (hW_no_one : ∀ w ∈ W, T w = w → w = 0)
    (hW_no_neg_one : ∀ w ∈ W, T w = -w → w = 0)
    (hW_inv : ∀ w ∈ W, T w ∈ W) :
    ∃ (m : ℕ) (angles : Fin m → ℝ) (vW : ((_ : Fin m) × Fin 2) → EuclideanSpace ℝ n),
      2 * m = d ∧ (∀ p, vW p ∈ W) ∧ Orthonormal ℝ vW ∧
      (∀ k, 0 < angles k) ∧ (∀ k, angles k < Real.pi) ∧
      (∀ k, T (vW ⟨k, 0⟩) = Real.cos (angles k) • vW ⟨k, 0⟩ +
        Real.sin (angles k) • vW ⟨k, 1⟩) ∧
      (∀ k, T (vW ⟨k, 1⟩) = -Real.sin (angles k) • vW ⟨k, 0⟩ +
        Real.cos (angles k) • vW ⟨k, 1⟩) := by
  classical
  induction d using Nat.strong_induction_on generalizing W with
  | ind d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · refine ⟨0, fun k ↦ Fin.elim0 k, fun p ↦ Fin.elim0 p.1, rfl,
        fun p ↦ Fin.elim0 p.1,
        ⟨fun p ↦ Fin.elim0 p.1, fun p _ _ ↦ Fin.elim0 p.1⟩,
        fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
        fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
    · obtain ⟨u, v, r, hu_mem, hv_mem, hu_norm, hv_norm, huv_orth, hr_pos, hr_lt, hTu, hTv⟩ :=
        rotation_plane_exists T hT_orth W hW_inv hW_no_one hW_no_neg_one (hdW ▸ hd_pos)
      let P₂ : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ ({u, v} : Set _)
      let W' : Submodule ℝ (EuclideanSpace ℝ n) := W ⊓ P₂ᗮ
      have hP₂_le_W : P₂ ≤ W := by
        rw [Submodule.span_le]
        intro x hx
        rcases hx with rfl | rfl <;> assumption
      have hP₂_inv : ∀ x ∈ P₂, T x ∈ P₂ := by
        intro x hx
        rw [Submodule.mem_span_pair] at hx
        rcases hx with ⟨a, b, rfl⟩
        rw [map_add, map_smul, map_smul, hTu, hTv]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
        · exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        · exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hW'_inv : ∀ w ∈ W', T w ∈ W' := by
        intro w ⟨hwW, hwP⟩
        refine ⟨hW_inv w hwW, ?_⟩
        change w ∈ P₂ᗮ at hwP
        change T w ∈ P₂ᗮ
        rw [Submodule.mem_orthogonal] at hwP ⊢
        intro z hz
        have hP_surj : Function.Surjective (T.restrict hP₂_inv) := by
          rw [← LinearMap.range_eq_top]
          apply Submodule.eq_top_of_finrank_eq
          rw [LinearMap.finrank_range_of_inj]
          intro a b hab
          exact Subtype.ext (hT_inj (congrArg Subtype.val hab))
        obtain ⟨z', hz'⟩ := hP_surj ⟨z, hz⟩
        have hz'' : T z'.1 = z := congrArg Subtype.val hz'
        rw [← hz'', hT_orth]
        exact hwP z'.1 z'.2
      have huv_li : LinearIndependent ℝ (![u, v] : Fin 2 → EuclideanSpace ℝ n) := by
        refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
        rw [Fin.sum_univ_two] at hc
        intro i
        fin_cases i
        · have h1 := congrArg (Inner.inner ℝ u) hc
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_right,
            inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one,
            huv_orth, mul_zero, add_zero, inner_zero_right] at h1
          exact h1
        · have h1 := congrArg (Inner.inner ℝ v) hc
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_right,
            inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
            inner_zero_right] at h1
          rw [real_inner_comm, huv_orth, mul_zero, zero_add] at h1
          exact h1
      have hP₂_finrank : Module.finrank ℝ P₂ = 2 := by
        have hsp : P₂ = Submodule.span ℝ (Set.range (![u, v] : Fin 2 → EuclideanSpace ℝ n)) := by
          simp [P₂, Matrix.range_cons, Set.pair_comm]
        rw [hsp, finrank_span_eq_card huv_li, Fintype.card_fin]
      have hW_split : W = P₂ ⊔ W' := by
        apply le_antisymm
        · intro w hw
          obtain ⟨p, hp, q, hq, rfl⟩ := P₂.exists_add_mem_mem_orthogonal w
          refine Submodule.add_mem_sup hp ⟨?_, hq⟩
          have hq_eq : q = (p + q) - p := by abel
          rw [hq_eq]
          exact W.sub_mem hw (hP₂_le_W hp)
        · exact sup_le hP₂_le_W inf_le_left
      have hP₂_W'_orth : ∀ x ∈ P₂, ∀ y ∈ W', Inner.inner ℝ x y = 0 := by
        intro x hx y hy
        exact ((Submodule.mem_orthogonal P₂ y).mp hy.2) x hx
      have hdW' : Module.finrank ℝ W' + 2 = d := by
        have hdisj : Disjoint P₂ W' :=
          (Submodule.isOrtho_iff_inner_eq.mpr hP₂_W'_orth).disjoint
        have hfin := Submodule.finrank_sup_add_finrank_inf_eq P₂ W'
        rw [← hW_split, hdW, hP₂_finrank, disjoint_iff.mp hdisj, finrank_bot, add_zero] at hfin
        omega
      obtain ⟨m', angles', vW', hm', hvW'_mem, hvW'_orth, hpos', hlt', hTu', hTv'⟩ :=
        ih (Module.finrank ℝ W') (by omega) W' rfl
          (fun w hw ↦ hW_no_one w hw.1)
          (fun w hw ↦ hW_no_neg_one w hw.1)
          hW'_inv
      let vWAll : ((_ : Fin (m' + 1)) × Fin 2) → EuclideanSpace ℝ n :=
        fun p ↦ Fin.cases (if p.2 = 0 then u else v) (fun k ↦ vW' ⟨k, p.2⟩) p.1
      refine ⟨m' + 1, Fin.cases r angles', vWAll, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ⟨k, j⟩
        refine Fin.cases ?_ ?_ k
        · fin_cases j <;> simp [vWAll, hu_mem, hv_mem]
        · intro k'
          exact (inf_le_left : W' ≤ W) (hvW'_mem ⟨k', j⟩)
      · refine ⟨?_, ?_⟩
        · intro ⟨k, j⟩
          refine Fin.cases ?_ ?_ k
          · fin_cases j <;> simp [vWAll, hu_norm, hv_norm]
          · intro k'
            exact hvW'_orth.1 ⟨k', j⟩
        · intro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hne
          rcases k₁ with ⟨_ | k₁', hk₁⟩ <;> rcases k₂ with ⟨_ | k₂', hk₂⟩
          · have hj : j₁ ≠ j₂ := fun h ↦ hne (by simp [h])
            fin_cases j₁ <;> fin_cases j₂
            · exact absurd rfl hj
            · simp [vWAll, huv_orth]
            · simp [vWAll, real_inner_comm, huv_orth]
            · exact absurd rfl hj
          · have h1 : vWAll ⟨⟨0, hk₁⟩, j₁⟩ ∈ P₂ := by
              fin_cases j₁
              · exact Submodule.subset_span (by simp [vWAll])
              · exact Submodule.subset_span (by simp [vWAll])
            exact hP₂_W'_orth _ h1 _ (hvW'_mem ⟨⟨k₂', Nat.lt_of_succ_lt_succ hk₂⟩, j₂⟩)
          · have h2 : vWAll ⟨⟨0, hk₂⟩, j₂⟩ ∈ P₂ := by
              fin_cases j₂
              · exact Submodule.subset_span (by simp [vWAll])
              · exact Submodule.subset_span (by simp [vWAll])
            rw [real_inner_comm]
            exact hP₂_W'_orth _ h2 _ (hvW'_mem ⟨⟨k₁', Nat.lt_of_succ_lt_succ hk₁⟩, j₁⟩)
          · have hne' :
                (⟨⟨k₁', Nat.lt_of_succ_lt_succ hk₁⟩, j₁⟩ : (_ : Fin m') × Fin 2) ≠
                  ⟨⟨k₂', Nat.lt_of_succ_lt_succ hk₂⟩, j₂⟩ := by
              intro h
              cases h
              exact hne rfl
            simpa [vWAll] using hvW'_orth.2 hne'
      · intro k; refine Fin.cases hr_pos hpos' k
      · intro k; refine Fin.cases hr_lt hlt' k
      · intro k; refine Fin.cases (by simp [vWAll, hTu]) (fun k' ↦ by simp [vWAll, hTu' k']) k
      · intro k; refine Fin.cases (by simp [vWAll, hTv]) (fun k' ↦ by simp [vWAll, hTv' k']) k

private lemma rawBlockDiag_col_sum {n : Type*}
    (D : OrthBlockData n) (v : BlockIdx D.n₀ D.n_pi D.m → EuclideanSpace ℝ n)
    (i : n) (col : BlockIdx D.n₀ D.n_pi D.m) :
    ∑ k : BlockIdx D.n₀ D.n_pi D.m, v k i * D.rawBlockDiag k col =
      match col with
      | Sum.inl (Sum.inl j₁) => v (Sum.inl (Sum.inl j₁)) i
      | Sum.inl (Sum.inr jm₁) => -v (Sum.inl (Sum.inr jm₁)) i
      | Sum.inr ⟨k, j2⟩ =>
        if j2 = 0 then
          Real.cos (D.angles k) * v (Sum.inr ⟨k, 0⟩) i +
            Real.sin (D.angles k) * v (Sum.inr ⟨k, 1⟩) i
        else
          -Real.sin (D.angles k) * v (Sum.inr ⟨k, 0⟩) i +
            Real.cos (D.angles k) * v (Sum.inr ⟨k, 1⟩) i := by
  rcases col with (j₁ | jm₁) | ⟨k, j2⟩
  · rw [Finset.sum_eq_single (Sum.inl (Sum.inl j₁))]
    · rw [OrthBlockData.rawBlockDiag_def]
      simp [Matrix.fromBlocks_apply₁₁]
    · intro b _ hb
      rcases b with (b₁' | bm₁') | ⟨k', b2'⟩
      · have hne : b₁' ≠ j₁ := fun h ↦ hb (by simp [h])
        rw [OrthBlockData.rawBlockDiag_def]
        simp [Matrix.fromBlocks_apply₁₁, hne]
      · rw [OrthBlockData.rawBlockDiag_def]
        simp [Matrix.fromBlocks_apply₁₁]
      · rw [OrthBlockData.rawBlockDiag_def]
        simp [Matrix.fromBlocks_apply₂₁]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_eq_single (Sum.inl (Sum.inr jm₁))]
    · rw [OrthBlockData.rawBlockDiag_def]
      simp [Matrix.fromBlocks_apply₁₁]
    · intro b _ hb
      rcases b with (b₁' | bm₁') | ⟨k', b2'⟩
      · rw [OrthBlockData.rawBlockDiag_def]
        simp [Matrix.fromBlocks_apply₁₁]
      · have hne : bm₁' ≠ jm₁ := fun h ↦ hb (by simp [h])
        rw [OrthBlockData.rawBlockDiag_def]
        simp [Matrix.fromBlocks_apply₁₁, hne]
      · rw [OrthBlockData.rawBlockDiag_def]
        simp [Matrix.fromBlocks_apply₂₁]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, OrthBlockData.rawBlockDiag_def]
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
    simp_rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single k, Fin.sum_univ_two]
    · fin_cases j2 <;>
        simp [Matrix.blockDiagonal'_apply, rot2Block_apply] <;>
        ring
    · intro b _ hb
      simp [Matrix.blockDiagonal'_apply, hb]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem

private lemma orth_of_orthonormal_cols {n ι : Type*} [Fintype n] [DecidableEq n]
    (v : ι → EuclideanSpace ℝ n) (hv : Orthonormal ℝ v) (e : ι ≃ n) :
    (Matrix.of fun i j ↦ v (e.symm j) i) ∈ Matrix.orthogonalGroup n ℝ := by
  classical
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  have hinner : Inner.inner ℝ (v (e.symm i)) (v (e.symm j)) =
      ∑ k : n, v (e.symm i) k * v (e.symm j) k := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  rw [← hinner, orthonormal_iff_ite.mp hv]
  simp [e.symm.injective.eq_iff]

private lemma mul_of_cols_eq_toEuclideanLin {n ι : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (v : ι → EuclideanSpace ℝ n) (e : ι ≃ n) (i j : n) :
    (A * Matrix.of fun r c ↦ v (e.symm c) r) i j = (A.toEuclideanLin (v (e.symm j))) i := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma of_cols_mul_reindex_eq {n ι : Type*} [Fintype n] [Fintype ι]
    (v : ι → EuclideanSpace ℝ n) (e : ι ≃ n) (M : Matrix ι ι ℝ) (i j : n) :
    ((Matrix.of fun r c ↦ v (e.symm c) r) * Matrix.reindex e e M) i j =
      ∑ k : ι, v k i * M k (e.symm j) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp fun k ↦ v k i * M k (e.symm j)

/-- Every orthogonal matrix $Q \in \mathbb{O}(n)$ admits a real block-diagonal canonical form
$Q = P D P^T$ with $P \in \mathbb{O}(n)$ and $D$ built from blocks $[1]$, $[-1]$, and $2 \times 2$
rotations $R(r_k)$ with $r_k \in (0, \pi)$. -/
theorem exists_orthBlockData {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix.orthogonalGroup n ℝ) :
    ∃ (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ),
      (Q : Matrix n n ℝ) = (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ := by
  let T : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n := (Q : Matrix n n ℝ).toEuclideanLin
  have hT_orth : ∀ x y, Inner.inner ℝ (T x) (T y) = Inner.inner ℝ x y := by
    intro x y
    have hadj : T.adjoint = ((Q : Matrix n n ℝ)ᵀ).toEuclideanLin := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (Q : Matrix n n ℝ)).symm
    rw [← LinearMap.adjoint_inner_left, hadj]
    change Inner.inner ℝ ((((Q : Matrix n n ℝ)ᵀ).toEuclideanLin ∘ₗ T) x) y = Inner.inner ℝ x y
    have hcomp : (((Q : Matrix n n ℝ)ᵀ).toEuclideanLin ∘ₗ T) = LinearMap.id := by
      ext z i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, T, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
      rw [Matrix.mulVec_mulVec, orth_transpose_mul_self Q, Matrix.one_mulVec]
    rw [hcomp, LinearMap.id_apply]
  have hT_norm : ∀ x, ‖T x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ n),
        ← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ n), hT_orth]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hT_inj : Function.Injective T := by
    intro x y hxy
    have h0 : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hT_norm, h0, norm_zero]))
  let V₁ : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.ker (T - LinearMap.id)
  let Vm₁ : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.ker (T + LinearMap.id)
  have hV₁_mem : ∀ x, x ∈ V₁ ↔ T x = x := fun x ↦ by
    simp [V₁, LinearMap.mem_ker, sub_eq_zero]
  have hVm₁_mem : ∀ x, x ∈ Vm₁ ↔ T x = -x := fun x ↦ by
    simp [Vm₁, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have hV₁_orth_Vm₁ : ∀ x ∈ V₁, ∀ y ∈ Vm₁, Inner.inner ℝ x y = 0 := by
    intro x hx y hy
    have h1 := hT_orth x y
    rw [(hV₁_mem x).mp hx, (hVm₁_mem y).mp hy, inner_neg_right] at h1
    linarith
  let W₀ : Submodule ℝ (EuclideanSpace ℝ n) := (V₁ ⊔ Vm₁)ᗮ
  have hW₀_inv : ∀ w ∈ W₀, T w ∈ W₀ := by
    intro w hw
    rw [Submodule.mem_orthogonal] at hw ⊢
    intro z hz
    have hV_inv : ∀ u ∈ V₁ ⊔ Vm₁, T u ∈ V₁ ⊔ Vm₁ := by
      intro u hu
      rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rw [map_add]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [hV₁_mem]; exact congrArg T ((hV₁_mem u₁).mp hu₁)
      · rw [hVm₁_mem, ← map_neg]; exact congrArg T ((hVm₁_mem u₂).mp hu₂)
    have hV_surj : Function.Surjective ((T.restrict hV_inv)) := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj]
      intro a b hab
      exact Subtype.ext (hT_inj (congrArg Subtype.val hab))
    obtain ⟨z', hz'⟩ := hV_surj ⟨z, hz⟩
    have hz'' : T z'.1 = z := congrArg Subtype.val hz'
    rw [← hz'', hT_orth]
    exact hw z'.1 z'.2
  have hW₀_no_one : ∀ w ∈ W₀, T w = w → w = 0 := by
    intro w hw hTw
    have hw1 : w ∈ V₁ ⊔ Vm₁ := Submodule.mem_sup_left ((hV₁_mem w).mpr hTw)
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal (V₁ ⊔ Vm₁) w).mp hw w hw1)
  have hW₀_no_neg_one : ∀ w ∈ W₀, T w = -w → w = 0 := by
    intro w hw hTw
    have hw1 : w ∈ V₁ ⊔ Vm₁ := Submodule.mem_sup_right ((hVm₁_mem w).mpr hTw)
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal (V₁ ⊔ Vm₁) w).mp hw w hw1)
  obtain ⟨m, angles, vW₀, hm, hvW₀_mem, hvW₀_orth, hpos, hlt, hTu, hTv⟩ :=
    orth_invariant_plane_decomp T hT_orth hT_inj (Module.finrank ℝ W₀) W₀ rfl
      hW₀_no_one hW₀_no_neg_one hW₀_inv
  let b₁ := stdOrthonormalBasis ℝ V₁
  let bm₁ := stdOrthonormalBasis ℝ Vm₁
  let vTotal : BlockIdx (Module.finrank ℝ V₁) (Module.finrank ℝ Vm₁) m → EuclideanSpace ℝ n :=
    fun idx ↦ match idx with
      | Sum.inl (Sum.inl j₁) => (b₁ j₁).1
      | Sum.inl (Sum.inr jm₁) => (bm₁ jm₁).1
      | Sum.inr p => vW₀ p
  have hvTotal_orth : Orthonormal ℝ vTotal := by
    refine ⟨?_, ?_⟩
    · intro idx
      rcases idx with (j₁ | jm₁) | p
      · exact b₁.orthonormal.1 j₁
      · exact bm₁.orthonormal.1 jm₁
      · exact hvW₀_orth.1 p
    · intro idx₁ idx₂ hne
      rcases idx₁ with (j₁ | jm₁) | p₁ <;> rcases idx₂ with (j₂ | jm₂) | p₂
      · exact b₁.orthonormal.2 (fun h ↦ hne (by simp [h]))
      · exact hV₁_orth_Vm₁ _ (b₁ j₁).2 _ (bm₁ jm₂).2
      · exact ((Submodule.mem_orthogonal (V₁ ⊔ Vm₁) (vW₀ p₂)).mp (hvW₀_mem p₂)) _
          (Submodule.mem_sup_left (b₁ j₁).2)
      · rw [real_inner_comm]
        exact hV₁_orth_Vm₁ _ (b₁ j₂).2 _ (bm₁ jm₁).2
      · exact bm₁.orthonormal.2 (fun h ↦ hne (by simp [h]))
      · exact ((Submodule.mem_orthogonal (V₁ ⊔ Vm₁) (vW₀ p₂)).mp (hvW₀_mem p₂)) _
          (Submodule.mem_sup_right (bm₁ jm₁).2)
      · rw [real_inner_comm]
        exact ((Submodule.mem_orthogonal (V₁ ⊔ Vm₁) (vW₀ p₁)).mp (hvW₀_mem p₁)) _
          (Submodule.mem_sup_left (b₁ j₂).2)
      · rw [real_inner_comm]
        exact ((Submodule.mem_orthogonal (V₁ ⊔ Vm₁) (vW₀ p₁)).mp (hvW₀_mem p₁)) _
          (Submodule.mem_sup_right (bm₁ jm₂).2)
      · exact hvW₀_orth.2 (fun h ↦ hne (by simp [h]))
  have hcard : Fintype.card (BlockIdx (Module.finrank ℝ V₁) (Module.finrank ℝ Vm₁) m) =
      Fintype.card n := by
    have htop : (V₁ ⊔ Vm₁) ⊔ W₀ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
    have hdisj1 : Disjoint V₁ Vm₁ :=
      (Submodule.isOrtho_iff_inner_eq.mpr hV₁_orth_Vm₁).disjoint
    have hdisj2 : Disjoint (V₁ ⊔ Vm₁) W₀ :=
      (Submodule.isOrtho_orthogonal_right (U := V₁ ⊔ Vm₁)).disjoint
    have hf1 := Submodule.finrank_sup_add_finrank_inf_eq V₁ Vm₁
    rw [disjoint_iff.mp hdisj1, finrank_bot, add_zero] at hf1
    have hf2 := Submodule.finrank_sup_add_finrank_inf_eq (V₁ ⊔ Vm₁) W₀
    rw [htop, finrank_top, disjoint_iff.mp hdisj2, finrank_bot, add_zero] at hf2
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    have hn_card : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n :=
      finrank_euclideanSpace
    omega
  let equiv : BlockIdx (Module.finrank ℝ V₁) (Module.finrank ℝ Vm₁) m ≃ n :=
    Fintype.equivOfCardEq hcard
  let D : OrthBlockData n :=
    { n₀ := Module.finrank ℝ V₁
      n_pi := Module.finrank ℝ Vm₁
      m := m
      equiv := equiv
      angles := angles
      angles_pos := hpos
      angles_lt_pi := hlt }
  let Pmat : Matrix n n ℝ := Matrix.of fun i j ↦ vTotal (equiv.symm j) i
  let P : Matrix.orthogonalGroup n ℝ := ⟨Pmat, orth_of_orthonormal_cols vTotal hvTotal_orth equiv⟩
  refine ⟨D, P, ?_⟩
  have hQP : (Q : Matrix n n ℝ) * Pmat = Pmat * D.blockDiag := by
    ext i j
    have hLHS : ((Q : Matrix n n ℝ) * Pmat) i j = (T (vTotal (equiv.symm j))) i :=
      mul_of_cols_eq_toEuclideanLin (Q : Matrix n n ℝ) vTotal equiv i j
    have hRHS : (Pmat * D.blockDiag) i j =
        ∑ k : BlockIdx D.n₀ D.n_pi D.m, vTotal k i * D.rawBlockDiag k (equiv.symm j) :=
      of_cols_mul_reindex_eq vTotal equiv D.rawBlockDiag i j
    rw [hLHS, hRHS, rawBlockDiag_col_sum]
    rcases equiv.symm j with (j₁ | jm₁) | ⟨k, j2⟩
    · simp only [vTotal]
      rw [(hV₁_mem _).mp (b₁ j₁).2]
    · simp only [vTotal]
      rw [(hVm₁_mem _).mp (bm₁ jm₁).2, PiLp.neg_apply]
    · fin_cases j2
      · change (T (vW₀ ⟨k, 0⟩)).ofLp i =
          if (0 : Fin 2) = 0 then
            Real.cos (D.angles k) * (vW₀ ⟨k, 0⟩).ofLp i +
              Real.sin (D.angles k) * (vW₀ ⟨k, 1⟩).ofLp i
          else
            -Real.sin (D.angles k) * (vW₀ ⟨k, 0⟩).ofLp i +
              Real.cos (D.angles k) * (vW₀ ⟨k, 1⟩).ofLp i
        rw [hTu k, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        rfl
      · change (T (vW₀ ⟨k, 1⟩)).ofLp i =
          if (1 : Fin 2) = 0 then
            Real.cos (D.angles k) * (vW₀ ⟨k, 0⟩).ofLp i +
              Real.sin (D.angles k) * (vW₀ ⟨k, 1⟩).ofLp i
          else
            -Real.sin (D.angles k) * (vW₀ ⟨k, 0⟩).ofLp i +
              Real.cos (D.angles k) * (vW₀ ⟨k, 1⟩).ofLp i
        rw [hTv k, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        rfl
  calc
    (Q : Matrix n n ℝ) = ((Q : Matrix n n ℝ) * Pmat) * Pmatᵀ := by
      rw [Matrix.mul_assoc, orth_mul_transpose_self P, Matrix.mul_one]
    _ = (Pmat * D.blockDiag) * Pmatᵀ := by rw [hQP]

end OrthogonalDecomposition

end Papers.arxiv_2412_13990
