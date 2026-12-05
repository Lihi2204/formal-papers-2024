module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v1),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Continuous Algebraic Riccati Equation Solver for Rank-`k` Convexity

Auxiliary algebraic solver for the continuous algebraic Riccati equation (CARE) used in the
proof of convexity of the higher-rank numerical range `higherRankNumericalRange k A`.

## Main declarations

- `Papers.arxiv_2410_03744.exists_care_solution`: given `t ∈ Set.Ioo (0 : ℝ) 1` and
  `R, S : Matrix (Fin k) (Fin k) ℂ` with `IsUnit S`, constructs `K : Matrix (Fin k) (Fin k) ℂ`
  such that `W₀ = Matrix.fromRows 1 K` simultaneously annihilates the block Hermitian matrices
  `fromBlocks (-(t : ℂ) • 1) R Rᴴ (((1 - t : ℝ) : ℂ) • 1)` and `fromBlocks 0 S Sᴴ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix Polynomial
open scoped ComplexOrder

private lemma scalar_eq_smul_one (m : Type*) [Fintype m] [DecidableEq m] (μ : ℂ) :
    Matrix.scalar m μ = μ • (1 : Matrix m m ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

private lemma re_dotProduct_star_self_nonneg {m : Type*} [Fintype m] (x : m → ℂ) :
    0 ≤ (star x ⬝ᵥ x).re := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖x i‖

private lemma eq_zero_of_re_dotProduct_star_self_eq_zero {m : Type*} [Fintype m] {x : m → ℂ}
    (hx : (star x ⬝ᵥ x).re = 0) : x = 0 := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re] at hx
  have hzero : ∀ i ∈ (Finset.univ : Finset m), ‖x i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖x i‖).mp hx
  ext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i)))

private lemma neg_matrix_charpoly {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (heven : Even (Fintype.card m)) :
    (-M).charpoly = M.charpoly.comp (-Polynomial.X) := by
  have hev : ∀ z : ℂ, (-M).charpoly.eval z = (M.charpoly.comp (-Polynomial.X)).eval z := by
    intro z
    simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Matrix.eval_charpoly,
      scalar_eq_smul_one]
    have hmat : z • (1 : Matrix m m ℂ) - (-M) = -((-z) • (1 : Matrix m m ℂ) - M) := by
      rw [neg_sub, sub_neg_eq_add, neg_smul, sub_neg_eq_add, add_comm]
    rw [hmat, Matrix.det_neg, heven.neg_one_pow, one_mul]
  exact Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun z _ ↦ hev z)

private lemma aeval_mul_comm_of_conj {m : Type*} [Fintype m] [DecidableEq m]
    {A B M : Matrix m m ℂ} (hAB : A * M = M * B) (p : Polynomial ℂ) :
    Polynomial.aeval A p * M = M * Polynomial.aeval B p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
    congr 1
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, hAB, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

private lemma finrank_biSup_of_independent {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {V : ℂ → Submodule ℂ E} (hV : iSupIndep V) (S : Finset ℂ) :
    Module.finrank ℂ (↥(⨆ μ ∈ S, V μ)) = ∑ μ ∈ S, Module.finrank ℂ ↥(V μ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert μ s hμ ih =>
    rw [Finset.sum_insert hμ]
    have hsup : (⨆ ν ∈ insert μ s, V ν) = V μ ⊔ ⨆ ν ∈ s, V ν := by
      simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
    have hdisj : Disjoint (V μ) (⨆ ν ∈ s, V ν) :=
      hV.disjoint_biSup (by simpa using hμ)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (V μ) (⨆ ν ∈ s, V ν)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim
    rw [hsup, hdim, ih]

private lemma multiset_card_eq_sum_toFinset_count {α : Type*} [DecidableEq α]
    (s : Multiset α) : s.card = ∑ a ∈ s.toFinset, s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.card_cons, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hsplit := Finset.add_sum_erase s.toFinset (fun x ↦ (a ::ₘ s).count x) ha
      have hsplit' := Finset.add_sum_erase s.toFinset (fun x ↦ s.count x) ha
      have hrest : ∑ x ∈ s.toFinset.erase a, (a ::ₘ s).count x =
          ∑ x ∈ s.toFinset.erase a, s.count x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      have ha1 : (a ::ₘ s).count a = s.count a + 1 := Multiset.count_cons_self a s
      omega
    · rw [Finset.sum_insert ha]
      have ha0 : s.count a = 0 := Multiset.count_eq_zero.mpr (by simpa using ha)
      have ha1 : (a ::ₘ s).count a = 1 := by rw [Multiset.count_cons_self, ha0]
      have hrest : ∑ x ∈ s.toFinset, (a ::ₘ s).count x = ∑ x ∈ s.toFinset, s.count x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        exact Multiset.count_cons_of_ne (ne_of_mem_of_not_mem hx ha) s
      rw [ha1, hrest, ih]
      omega

private lemma list_prod_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    (L : List (Matrix m m ℂ)) (hL : ∀ A ∈ L, IsUnit A) : IsUnit L.prod := by
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [List.prod_cons]
    exact (hL A List.mem_cons_self).mul (ih fun B hB ↦ hL B (List.mem_cons_of_mem A hB))

private lemma exists_care_hermitian_sol {k : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (T Q : Matrix (Fin k) (Fin k) ℂ) (hQ : Q.PosDef) :
    ∃ L : Matrix (Fin k) (Fin k) ℂ,
      L.IsHermitian ∧ L * Q * L + L * Tᴴ + T * L - (t : ℂ) • 1 = 0 := by
  let Ham : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
    Matrix.fromBlocks Tᴴ Q ((t : ℂ) • 1) (-T)
  let J : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
    Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℂ) (-1) 1 0
  have hJJ : J * (-J) = 1 := by
    simp [J, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hJJ' : (-J) * J = 1 := by
    simp [J, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hHamJ : Hamᴴ * J + J * Ham = 0 := by
    have h1 : Hamᴴ = Matrix.fromBlocks T ((t : ℂ) • 1) Q (-Tᴴ) := by
      simp [Ham, Matrix.fromBlocks_conjTranspose, hQ.isHermitian.eq, conjTranspose_smul,
        conjTranspose_one]
    rw [h1]
    simp [J, Ham, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  have hHam_conj : Hamᴴ = J * (-Ham) * (-J) := by
    have h2 : Hamᴴ * J = J * (-Ham) := by
      rw [Matrix.mul_neg]
      exact eq_neg_of_add_eq_zero_left hHamJ
    calc
      Hamᴴ = Hamᴴ * (J * (-J)) := by rw [hJJ, Matrix.mul_one]
      _ = (Hamᴴ * J) * (-J) := by rw [Matrix.mul_assoc]
      _ = J * (-Ham) * (-J) := by rw [h2]
  have hno_imag : ∀ (μ : ℂ), μ.re = 0 → ∀ (v : Fin k ⊕ Fin k → ℂ),
      Ham *ᵥ v = μ • v → v = 0 := by
    intro μ hμ v hv
    have hμ_star : star μ = -μ := by apply Complex.ext <;> simp [hμ]
    let x : Fin k → ℂ := v ∘ Sum.inl
    let y : Fin k → ℂ := v ∘ Sum.inr
    have hrow1 : Tᴴ *ᵥ x + Q *ᵥ y = μ • x := by
      ext i
      simpa [Ham, Matrix.fromBlocks_mulVec, x, y] using congrFun hv (Sum.inl i)
    have hrow2 : (t : ℂ) • x - T *ᵥ y = μ • y := by
      have h : (((t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ x + (-T) *ᵥ y) = μ • y := by
        ext i
        simpa [Ham, Matrix.fromBlocks_mulVec, x, y] using congrFun hv (Sum.inr i)
      simpa [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, sub_eq_add_neg] using h
    have hTy : T *ᵥ y = (t : ℂ) • x - μ • y := by
      have := congrArg (· + T *ᵥ y - μ • y) hrow2
      simpa [sub_eq_add_neg, add_assoc] using this.symm
    have hdot1 : star y ⬝ᵥ (Tᴴ *ᵥ x) + star y ⬝ᵥ (Q *ᵥ y) = μ * (star y ⬝ᵥ x) := by
      have h := congrArg (star y ⬝ᵥ ·) hrow1
      simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using h
    have hdot2 : star y ⬝ᵥ (Tᴴ *ᵥ x) = (t : ℂ) * (star x ⬝ᵥ x) + μ * (star y ⬝ᵥ x) := by
      have ht_star : star (t : ℂ) = (t : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      calc
        star y ⬝ᵥ (Tᴴ *ᵥ x) = (star y ᵥ* Tᴴ) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
        _ = star (T *ᵥ y) ⬝ᵥ x := by rw [Matrix.star_mulVec]
        _ = star ((t : ℂ) • x - μ • y) ⬝ᵥ x := by rw [hTy]
        _ = (t : ℂ) * (star x ⬝ᵥ x) + μ * (star y ⬝ᵥ x) := by
          rw [star_sub, star_smul, star_smul, ht_star, hμ_star, neg_smul, sub_neg_eq_add,
            add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    rw [hdot2, add_assoc] at hdot1
    have hsum0 : (t : ℂ) * (star x ⬝ᵥ x) + star y ⬝ᵥ (Q *ᵥ y) = 0 := by
      linear_combination hdot1
    have hsum_re : t * (star x ⬝ᵥ x).re + (star y ⬝ᵥ (Q *ᵥ y)).re = 0 := by
      have hr := congrArg Complex.re hsum0
      simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re] using hr
    have hx_nn : 0 ≤ (star x ⬝ᵥ x).re := re_dotProduct_star_self_nonneg x
    have hy0 : y = 0 := by
      by_contra hne
      have hpos := hQ.re_dotProduct_pos hne
      have : 0 < t * (star x ⬝ᵥ x).re + (star y ⬝ᵥ (Q *ᵥ y)).re :=
        add_pos_of_nonneg_of_pos (mul_nonneg ht.1.le hx_nn) hpos
      linarith
    have hx0 : x = 0 := by
      rw [hy0] at hsum_re
      simp only [Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re, add_zero] at hsum_re
      have hxr : (star x ⬝ᵥ x).re = 0 := (mul_eq_zero.mp hsum_re).resolve_left ht.1.ne'
      exact eq_zero_of_re_dotProduct_star_self_eq_zero hxr
    ext (i | i)
    · exact congrFun hx0 i
    · exact congrFun hy0 i
  have heven : Even (Fintype.card (Fin k ⊕ Fin k)) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact ⟨k, rfl⟩
  have heven_kk : Even (k + k) := ⟨k, rfl⟩
  have hchar_symm : Ham.charpoly.map (starRingEnd ℂ) = Ham.charpoly.comp (-Polynomial.X) := by
    have h1 : Hamᴴ.charpoly = Ham.charpoly.map (starRingEnd ℂ) := by
      have hdef : Hamᴴ = Hamᵀ.map (starRingEnd ℂ) := rfl
      rw [hdef, Matrix.charpoly_map Hamᵀ (starRingEnd ℂ), Matrix.charpoly_transpose]
    have h2 : Hamᴴ.charpoly = (-Ham).charpoly := by
      rw [hHam_conj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hJJ', Matrix.one_mul]
    rw [← h1, h2, neg_matrix_charpoly Ham heven]
  let Rroots : Multiset ℂ := Ham.charpoly.roots
  have hsplits : Ham.charpoly.Splits := IsAlgClosed.splits Ham.charpoly
  have hR_card : Rroots.card = k + k := by
    rw [← hsplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_sum, Fintype.card_fin]
  have hR_prod : Ham.charpoly = (Rroots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    have := hsplits.eq_prod_roots_of_monic (Matrix.charpoly_monic Ham)
    simpa [Rroots] using this
  have hR_map_symm : Rroots.map (fun μ ↦ -star μ) = Rroots := by
    have hmap_poly : Ham.charpoly.map (starRingEnd ℂ) =
        ((Rroots.map star).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      conv_lhs => rw [hR_prod]
      simp [Polynomial.map_multiset_prod, Multiset.map_map]
    have hcomp_poly : Ham.charpoly.comp (-Polynomial.X) =
        ((Rroots.map (-·)).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      conv_lhs => rw [hR_prod]
      rw [Polynomial.comp, Polynomial.eval₂_multiset_prod, Multiset.map_map]
      have hterm : (Rroots.map (Polynomial.eval₂ Polynomial.C (-Polynomial.X) ∘
          fun a ↦ Polynomial.X - Polynomial.C a)) =
          Rroots.map fun x ↦ -(Polynomial.X - Polynomial.C (-x)) := by
        refine Multiset.map_congr rfl fun x _ ↦ ?_
        simp [sub_eq_add_neg, add_comm]
      rw [hterm]
      have hneg : ∀ S : Multiset ℂ,
          (S.map fun x ↦ -(Polynomial.X - Polynomial.C (-x))).prod =
            (-1 : Polynomial ℂ) ^ S.card *
              (S.map fun x ↦ Polynomial.X - Polynomial.C (-x)).prod := by
        intro S
        induction S using Multiset.induction_on with
        | empty => simp
        | @cons a s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
            Multiset.card_cons, ih]
          ring
      rw [hneg Rroots, hR_card, heven_kk.neg_one_pow, one_mul, Multiset.map_map]
      rfl
    have hroots_eq : Rroots.map star = Rroots.map (-·) := by
      have h := congrArg Polynomial.roots hchar_symm
      rw [hmap_poly, hcomp_poly, Polynomial.roots_multiset_prod_X_sub_C,
        Polynomial.roots_multiset_prod_X_sub_C] at h
      exact h
    have h2 := congrArg (Multiset.map (-·)) hroots_eq
    simpa [Multiset.map_map, Function.comp_def] using h2
  have hno_root_re0 : ∀ μ ∈ Rroots, μ.re ≠ 0 := by
    intro μ hμ hre
    have hdet : (μ • (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ) - Ham).det = 0 := by
      rw [← scalar_eq_smul_one, ← Matrix.eval_charpoly]
      exact (Polynomial.mem_roots (Matrix.charpoly_monic Ham).ne_zero).mp hμ
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hv_eig : Ham *ᵥ v = μ • v := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv0
      exact (sub_eq_zero.mp hv0).symm
    exact hv_ne (hno_imag μ hre v hv_eig)
  have hneg_card : (Rroots.filter fun μ ↦ μ.re < 0).card = k := by
    let Rneg := Rroots.filter fun μ ↦ μ.re < 0
    let Rpos := Rroots.filter fun μ ↦ 0 < μ.re
    have hpart : Rneg.card + Rpos.card = k + k := by
      have hdisj : Rroots.filter (fun μ ↦ ¬ μ.re < 0) = Rpos := by
        refine Multiset.filter_congr fun μ hμ ↦ ?_
        have hne := hno_root_re0 μ hμ
        exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) hne.symm, fun h ↦ not_lt.mpr h.le⟩
      rw [← hdisj, ← Multiset.card_add, Multiset.filter_add_not, hR_card]
    have hRpos_eq : Rpos = Rneg.map (fun μ ↦ -star μ) := by
      calc
        Rpos = (Rroots.map fun μ ↦ -star μ).filter (fun μ ↦ 0 < μ.re) := by rw [hR_map_symm]
        _ = (Rroots.filter fun μ ↦ 0 < (-star μ).re).map (fun μ ↦ -star μ) := by
          rw [Multiset.filter_map]; rfl
        _ = Rneg.map (fun μ ↦ -star μ) := by
          congr 1
          refine Multiset.filter_congr fun μ _ ↦ ?_
          simp
    have hpos_eq_neg : Rpos.card = Rneg.card := by rw [hRpos_eq, Multiset.card_map]
    change Rneg.card = k
    omega
  let φ : Module.End ℂ (Fin k ⊕ Fin k → ℂ) := Ham.toLin'
  let Sneg : Finset ℂ := Rroots.toFinset.filter fun μ ↦ μ.re < 0
  let Eneg : Submodule ℂ (Fin k ⊕ Fin k → ℂ) := ⨆ μ ∈ Sneg, φ.maxGenEigenspace μ
  have hEneg_dim : Module.finrank ℂ Eneg = k := by
    rw [finrank_biSup_of_independent φ.independent_maxGenEigenspace Sneg]
    have hterm : ∀ μ ∈ Sneg, Module.finrank ℂ (φ.maxGenEigenspace μ) = Rroots.count μ := by
      intro μ _
      rw [LinearMap.finrank_maxGenEigenspace_eq φ μ, Matrix.charpoly_toLin']
      exact (Polynomial.count_roots Ham.charpoly).symm
    rw [Finset.sum_congr rfl hterm]
    have hfilter_eq : (Rroots.filter fun μ ↦ μ.re < 0).card = ∑ μ ∈ Sneg, Rroots.count μ := by
      rw [multiset_card_eq_sum_toFinset_count]
      have htoF : (Rroots.filter fun μ ↦ μ.re < 0).toFinset = Sneg := by
        ext μ; simp [Sneg]
      rw [htoF]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [Multiset.count_filter]
      have hlt : μ.re < 0 := (Finset.mem_filter.mp hμ).2
      simp [hlt]
    rw [← hfilter_eq, hneg_card]
  have hEneg_inv : ∀ v ∈ Eneg, φ v ∈ Eneg := by
    have h_le : Eneg ≤ Eneg.comap φ := by
      refine iSup₂_le fun μ hμ v hv ↦ ?_
      rw [Submodule.mem_comap]
      refine Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ ?_)
      rw [Module.End.mem_maxGenEigenspace] at hv ⊢
      obtain ⟨m, hm⟩ := hv
      let ψ : Module.End ℂ (Fin k ⊕ Fin k → ℂ) := φ - μ • 1
      have hcomm : ∀ (r : ℕ) (w : Fin k ⊕ Fin k → ℂ),
          (ψ ^ r) (φ w) = φ ((ψ ^ r) w) := by
        intro r w
        induction r with
        | zero => rfl
        | succ r ih =>
          rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
          simp only [ψ, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
            map_smul]
      refine ⟨m, ?_⟩
      change (ψ ^ m) (φ v) = 0
      rw [hcomm, hm, map_zero]
    exact fun v hv ↦ Submodule.mem_comap.mp (h_le hv)
  let bneg : Module.Basis (Fin k) ℂ Eneg := Module.finBasisOfFinrankEq ℂ Eneg hEneg_dim
  let Vneg : Matrix (Fin k ⊕ Fin k) (Fin k) ℂ := Matrix.of fun i j ↦ (bneg j : Fin k ⊕ Fin k → ℂ) i
  let Λ : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j ↦
    bneg.repr ⟨φ (bneg j), hEneg_inv (bneg j) (bneg j).2⟩ i
  have hHamV : Ham * Vneg = Vneg * Λ := by
    ext i j
    have hlin : φ (bneg j) = ∑ r : Fin k, Λ r j • (bneg r : Fin k ⊕ Fin k → ℂ) := by
      have hrep := congrArg Subtype.val
        (bneg.sum_repr ⟨φ (bneg j), hEneg_inv (bneg j) (bneg j).2⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hrep
      exact hrep.symm
    have hi := congrFun hlin i
    simpa [φ, Vneg, Matrix.mul_apply, Matrix.toLin'_apply', Matrix.mulVec, dotProduct,
      Finset.sum_apply, mul_comm] using hi
  have hVneg_inj : Function.Injective Vneg.mulVec := by
    rw [Function.Injective]
    intro z₁ z₂ hz
    have hz0 : Vneg *ᵥ (z₁ - z₂) = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
    have hsum : (∑ j : Fin k, (z₁ - z₂) j • bneg j) = 0 := by
      ext i
      have hi := congrFun hz0 i
      simpa [Vneg, Matrix.mulVec, dotProduct, mul_comm, Submodule.coe_sum,
        Submodule.coe_smul] using hi
    have hzero := (Fintype.linearIndependent_iff.mp bneg.linearIndependent) (z₁ - z₂) hsum
    ext j
    exact sub_eq_zero.mp (hzero j)
  have hΛ_re_neg : ∀ μ ∈ Λ.charpoly.roots, μ.re < 0 := by
    intro μ hμ
    have hdet : (μ • (1 : Matrix (Fin k) (Fin k) ℂ) - Λ).det = 0 := by
      rw [← scalar_eq_smul_one, ← Matrix.eval_charpoly]
      exact (Polynomial.mem_roots (Matrix.charpoly_monic Λ).ne_zero).mp hμ
    obtain ⟨z, hz_ne, hz0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hz_eig : Λ *ᵥ z = μ • z := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hz0
      exact (sub_eq_zero.mp hz0).symm
    let v : Fin k ⊕ Fin k → ℂ := Vneg *ᵥ z
    have hv_ne : v ≠ 0 := fun h0 ↦ hz_ne (hVneg_inj (h0.trans (Matrix.mulVec_zero _).symm))
    have hv_mem : v ∈ Eneg := by
      have hv_sum : v = ∑ j : Fin k, z j • (bneg j : Fin k ⊕ Fin k → ℂ) := by
        ext i; simp [v, Vneg, Matrix.mulVec, dotProduct, mul_comm]
      rw [hv_sum]
      exact Eneg.sum_mem fun j _ ↦ Eneg.smul_mem _ (bneg j).2
    have hv_eig : φ v = μ • v := by
      change Ham *ᵥ (Vneg *ᵥ z) = μ • (Vneg *ᵥ z)
      rw [Matrix.mulVec_mulVec, hHamV, ← Matrix.mulVec_mulVec, hz_eig, Matrix.mulVec_smul]
    have hv_max : v ∈ φ.maxGenEigenspace μ := by
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨1, by simp [hv_eig]⟩
    by_contra hnot
    have hμ_not : μ ∉ Sneg := fun hm ↦ hnot (Finset.mem_filter.mp hm).2
    have hdisj : Disjoint (φ.maxGenEigenspace μ) Eneg :=
      φ.independent_maxGenEigenspace.disjoint_biSup (by simpa using hμ_not)
    exact hv_ne (Submodule.disjoint_def.mp hdisj v hv_max hv_mem)
  let M : Matrix (Fin k) (Fin k) ℂ := Vnegᴴ * J * Vneg
  have hM_syl : (-Λᴴ) * M = M * Λ := by
    have h1 : Vnegᴴ * (Hamᴴ * J + J * Ham) * Vneg = 0 := by
      rw [hHamJ, Matrix.mul_zero, Matrix.zero_mul]
    have h2 : Vnegᴴ * Hamᴴ = Λᴴ * Vnegᴴ := by
      rw [← Matrix.conjTranspose_mul, hHamV, Matrix.conjTranspose_mul]
    have h3 : Vnegᴴ * Hamᴴ * J * Vneg + Vnegᴴ * J * (Ham * Vneg) = 0 := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] using h1
    rw [h2, hHamV] at h3
    have h4 : Λᴴ * M + M * Λ = 0 := by
      simpa only [M, Matrix.mul_assoc] using h3
    rw [Matrix.neg_mul]
    exact (eq_neg_of_add_eq_zero_right h4).symm
  have hM_poly : Polynomial.aeval (-Λᴴ) Λ.charpoly * M = 0 := by
    rw [aeval_mul_comm_of_conj hM_syl Λ.charpoly, Matrix.aeval_self_charpoly, Matrix.mul_zero]
  have hM_zero : M = 0 := by
    have hΛ_splits : Λ.charpoly.Splits := IsAlgClosed.splits Λ.charpoly
    have hΛ_prod : Λ.charpoly =
        (Λ.charpoly.roots.toList.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
      conv_lhs =>
        rw [hΛ_splits.eq_prod_roots_of_monic (Matrix.charpoly_monic Λ),
          ← Multiset.coe_toList Λ.charpoly.roots, Multiset.map_coe, Multiset.prod_coe]
    have haeval_prod : Polynomial.aeval (-Λᴴ) Λ.charpoly =
        (Λ.charpoly.roots.toList.map fun μ ↦ -Λᴴ - μ • (1 : Matrix (Fin k) (Fin k) ℂ)).prod := by
      conv_lhs => rw [hΛ_prod]
      rw [map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun μ _ ↦ ?_
      simp [Algebra.algebraMap_eq_smul_one]
    have hunit : IsUnit (Polynomial.aeval (-Λᴴ) Λ.charpoly) := by
      rw [haeval_prod]
      refine list_prod_isUnit _ fun A hA ↦ ?_
      obtain ⟨μ, hμ_list, rfl⟩ := List.mem_map.mp hA
      have hμ : μ ∈ Λ.charpoly.roots := Multiset.mem_toList.mp hμ_list
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro hdet
      have hdet_conj : ((-star μ) • (1 : Matrix (Fin k) (Fin k) ℂ) - Λ).det = 0 := by
        have hstar : (-Λᴴ - μ • (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ =
            (-star μ) • (1 : Matrix (Fin k) (Fin k) ℂ) - Λ := by
          simp [conjTranspose_neg, conjTranspose_smul, conjTranspose_one, sub_eq_add_neg, add_comm]
        rw [← hstar, Matrix.det_conjTranspose, hdet, star_zero]
      have hroot : -star μ ∈ Λ.charpoly.roots := by
        rw [Polynomial.mem_roots (Matrix.charpoly_monic Λ).ne_zero, Polynomial.IsRoot,
          Matrix.eval_charpoly, scalar_eq_smul_one]
        exact hdet_conj
      have hlt : (-star μ).re < 0 := hΛ_re_neg (-star μ) hroot
      have hμ_lt : μ.re < 0 := hΛ_re_neg μ hμ
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hlt
      linarith
    exact hunit.mul_left_cancel (by simpa [Matrix.mul_zero] using hM_poly)
  let X₁ : Matrix (Fin k) (Fin k) ℂ := Matrix.toRows₁ Vneg
  let X₂ : Matrix (Fin k) (Fin k) ℂ := Matrix.toRows₂ Vneg
  have hVneg_rows : Vneg = Matrix.fromRows X₁ X₂ := (Matrix.fromRows_toRows Vneg).symm
  have hM_blocks : X₁ᴴ * X₂ = X₂ᴴ * X₁ := by
    have hM1 : Matrix.fromCols X₁ᴴ X₂ᴴ * J * Matrix.fromRows X₁ X₂ = 0 := by
      have h0 : Vnegᴴ * J * Vneg = 0 := hM_zero
      conv_lhs at h0 => rw [hVneg_rows, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose]
      exact h0
    rw [show J = Matrix.fromBlocks 0 (-1) 1 0 from rfl, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows] at hM1
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg] at hM1
    rw [Matrix.neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hM1
    exact hM1.symm
  have hX₁_inj : Function.Injective X₁.mulVec := by
    rw [Function.Injective]
    intro z₁ z₂ hzeq
    have hz : X₁ *ᵥ (z₁ - z₂) = 0 := by rw [Matrix.mulVec_sub, hzeq, sub_self]
    let z := z₁ - z₂
    let v : Fin k ⊕ Fin k → ℂ := Vneg *ᵥ z
    have hv_eq : v = Sum.elim (0 : Fin k → ℂ) (X₂ *ᵥ z) := by
      change Vneg *ᵥ z = _
      rw [hVneg_rows, Matrix.fromRows_mulVec, hz]
    have hJHam : star v ⬝ᵥ J *ᵥ (Ham *ᵥ v) = 0 := by
      have h1 : Ham *ᵥ v = Vneg *ᵥ (Λ *ᵥ z) := by
        simp [v, Matrix.mulVec_mulVec, hHamV]
      rw [h1]
      calc
        star (Vneg *ᵥ z) ⬝ᵥ J *ᵥ (Vneg *ᵥ (Λ *ᵥ z))
            = (star z ᵥ* Vnegᴴ) ⬝ᵥ (J * Vneg) *ᵥ (Λ *ᵥ z) := by
          rw [Matrix.star_mulVec, Matrix.mulVec_mulVec]
        _ = star z ⬝ᵥ Vnegᴴ *ᵥ ((J * Vneg) *ᵥ (Λ *ᵥ z)) :=
          (Matrix.dotProduct_mulVec (star z) Vnegᴴ _).symm
        _ = star z ⬝ᵥ (Vnegᴴ * J * Vneg) *ᵥ (Λ *ᵥ z) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by
          rw [← show M = Vnegᴴ * J * Vneg from rfl, hM_zero, Matrix.zero_mulVec,
            dotProduct_zero]
    have hcomp : star v ⬝ᵥ J *ᵥ (Ham *ᵥ v) = star (X₂ *ᵥ z) ⬝ᵥ Q *ᵥ (X₂ *ᵥ z) := by
      rw [hv_eq]
      have hHamv : Ham *ᵥ Sum.elim (0 : Fin k → ℂ) (X₂ *ᵥ z) =
          Sum.elim (Q *ᵥ (X₂ *ᵥ z)) ((-T) *ᵥ (X₂ *ᵥ z)) := by
        simp [Ham, Matrix.fromBlocks_mulVec]
      have hJHamv : J *ᵥ Sum.elim (Q *ᵥ (X₂ *ᵥ z)) ((-T) *ᵥ (X₂ *ᵥ z)) =
          Sum.elim (T *ᵥ (X₂ *ᵥ z)) (Q *ᵥ (X₂ *ᵥ z)) := by
        simp [J, Matrix.fromBlocks_mulVec]
      rw [hHamv, hJHamv]
      simp [dotProduct]
    rw [hcomp] at hJHam
    have hX₂z : X₂ *ᵥ z = 0 := by
      by_contra hne
      have hpos := hQ.dotProduct_mulVec_pos hne
      rw [hJHam] at hpos
      exact lt_irrefl 0 hpos
    have hv0 : Vneg *ᵥ z = 0 := by
      rw [hVneg_rows, Matrix.fromRows_mulVec, hz, hX₂z]
      ext (i | i) <;> rfl
    have hz_zero : z = 0 := hVneg_inj (hv0.trans (Matrix.mulVec_zero _).symm)
    exact sub_eq_zero.mp hz_zero
  have hX₁_unit : IsUnit X₁ := Matrix.mulVec_injective_iff_isUnit.mp hX₁_inj
  have hX₁_det : IsUnit X₁.det := (Matrix.isUnit_iff_isUnit_det X₁).mp hX₁_unit
  have hX₁H_det : IsUnit X₁ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hX₁_det.map (starRingEnd ℂ)
  let L : Matrix (Fin k) (Fin k) ℂ := X₂ * X₁⁻¹
  have hL_herm : L.IsHermitian := by
    have h1 : X₁ᴴ * L * X₁ = X₁ᴴ * Lᴴ * X₁ := by
      calc
        X₁ᴴ * (X₂ * X₁⁻¹) * X₁ = X₁ᴴ * (X₂ * (X₁⁻¹ * X₁)) := by simp only [Matrix.mul_assoc]
        _ = X₁ᴴ * X₂ := by rw [Matrix.nonsing_inv_mul X₁ hX₁_det, Matrix.mul_one]
        _ = X₂ᴴ * X₁ := hM_blocks
        _ = (X₁ᴴ * X₁ᴴ⁻¹) * X₂ᴴ * X₁ := by rw [Matrix.mul_nonsing_inv X₁ᴴ hX₁H_det, Matrix.one_mul]
        _ = X₁ᴴ * (X₂ * X₁⁻¹)ᴴ * X₁ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv]
          simp only [Matrix.mul_assoc]
    have h2 : X₁ᴴ * L = X₁ᴴ * Lᴴ := by
      have := congrArg (· * X₁⁻¹) h1
      simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv X₁ hX₁_det, Matrix.mul_one] using this
    have h3 : L = Lᴴ := by
      have := congrArg (X₁ᴴ⁻¹ * ·) h2
      simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul X₁ᴴ hX₁H_det, Matrix.one_mul]
        using this
    exact h3.symm
  have hVneg_inv : Vneg * X₁⁻¹ = Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℂ) L := by
    rw [hVneg_rows, Matrix.fromRows_mul, Matrix.mul_nonsing_inv X₁ hX₁_det]
  let Λ₀ : Matrix (Fin k) (Fin k) ℂ := X₁ * Λ * X₁⁻¹
  have hHam_L : Ham * Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℂ) L =
      Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℂ) L * Λ₀ := by
    calc
      Ham * Matrix.fromRows 1 L = (Ham * Vneg) * X₁⁻¹ := by rw [← hVneg_inv, Matrix.mul_assoc]
      _ = (Vneg * Λ) * X₁⁻¹ := by rw [hHamV]
      _ = (Vneg * X₁⁻¹) * (X₁ * Λ * X₁⁻¹) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc X₁⁻¹ X₁, Matrix.nonsing_inv_mul X₁ hX₁_det, Matrix.one_mul]
      _ = Matrix.fromRows 1 L * Λ₀ := by rw [hVneg_inv]
  have hΛ₀_eq : Λ₀ = Tᴴ + Q * L := by
    have h1 := hHam_L
    rw [show Ham = Matrix.fromBlocks Tᴴ Q ((t : ℂ) • 1) (-T) from rfl,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.fromRows_ext_iff] at h1
    exact h1.1.symm
  have hRiccati : (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + (-T) * L = L * Λ₀ := by
    have h1 := hHam_L
    rw [show Ham = Matrix.fromBlocks Tᴴ Q ((t : ℂ) • 1) (-T) from rfl,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.fromRows_ext_iff] at h1
    simpa [Matrix.smul_mul] using h1.2
  rw [hΛ₀_eq, Matrix.mul_add, Matrix.neg_mul] at hRiccati
  refine ⟨L, hL_herm, ?_⟩
  calc
    L * Q * L + L * Tᴴ + T * L - (t : ℂ) • 1
        = (L * Tᴴ + L * (Q * L)) + T * L - (t : ℂ) • 1 := by
      rw [← Matrix.mul_assoc L Q L, add_comm (L * Q * L)]
    _ = ((t : ℂ) • 1 + -(T * L)) + T * L - (t : ℂ) • 1 := by rw [← hRiccati]
    _ = 0 := by abel

/-- Solution to the Continuous Algebraic Riccati Equation for the block reduction of rank-`k`
numerical range convexity: for `t ∈ Set.Ioo (0 : ℝ) 1` and `R, S : Matrix (Fin k) (Fin k) ℂ`
with `IsUnit S`, there exists `K : Matrix (Fin k) (Fin k) ℂ` such that
`W₀ = Matrix.fromRows 1 K` simultaneously annihilates the block matrices
`fromBlocks (-(t : ℂ) • 1) R Rᴴ (((1 - t : ℝ) : ℂ) • 1)` and `fromBlocks 0 S Sᴴ 0`. -/
theorem exists_care_solution {k : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (R S : Matrix (Fin k) (Fin k) ℂ) (hS : IsUnit S) :
    ∃ K : Matrix (Fin k) (Fin k) ℂ,
      let W₀ : Matrix (Fin k ⊕ Fin k) (Fin k) ℂ := Matrix.fromRows 1 K
      let H_block : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
        Matrix.fromBlocks (-(t : ℂ) • 1) R Rᴴ (((1 - t : ℝ) : ℂ) • 1)
      let G_block : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
        Matrix.fromBlocks 0 S Sᴴ 0
      W₀ᴴ * H_block * W₀ = 0 ∧ W₀ᴴ * G_block * W₀ = 0 := by
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hSH_det : IsUnit Sᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hS_det.map (starRingEnd ℂ)
  let Q : Matrix (Fin k) (Fin k) ℂ := ((1 - t : ℝ) : ℂ) • ((Sᴴ)⁻¹ * S⁻¹)
  have hQ : Q.PosDef := by
    have hSinv : IsUnit S⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hS
    have hSS : ((S⁻¹)ᴴ * S⁻¹).PosDef :=
      Matrix.PosDef.conjTranspose_mul_self S⁻¹ (Matrix.mulVec_injective_of_isUnit hSinv)
    rw [Matrix.conjTranspose_nonsing_inv] at hSS
    have hsmul : (((1 - t : ℝ) : ℂ) • ((Sᴴ)⁻¹ * S⁻¹)) = (1 - t : ℝ) • ((Sᴴ)⁻¹ * S⁻¹) := by
      ext i j; simp [Complex.real_smul]
    rw [show Q = ((1 - t : ℝ) : ℂ) • ((Sᴴ)⁻¹ * S⁻¹) from rfl, hsmul]
    exact hSS.smul (sub_pos.mpr ht.2)
  let T : Matrix (Fin k) (Fin k) ℂ := Complex.I • (R * S⁻¹)
  obtain ⟨L, hL, hRic⟩ := exists_care_hermitian_sol ht T Q hQ
  let K : Matrix (Fin k) (Fin k) ℂ := Complex.I • (S⁻¹ * L)
  refine ⟨K, ?_⟩
  dsimp only
  have hK_herm : Kᴴ = (-Complex.I) • (L * (Sᴴ)⁻¹) := by
    simp only [K, conjTranspose_smul, Complex.star_def, Complex.conj_I,
      Matrix.conjTranspose_mul, hL.eq, Matrix.conjTranspose_nonsing_inv]
  have hT_herm : Tᴴ = (-Complex.I) • ((Sᴴ)⁻¹ * Rᴴ) := by
    simp only [T, conjTranspose_smul, Complex.star_def, Complex.conj_I,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv]
  have hH : (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℂ) K)ᴴ *
      Matrix.fromBlocks (-(t : ℂ) • 1) R Rᴴ (((1 - t : ℝ) : ℂ) • 1) *
      Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℂ) K = 0 := by
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul]
    have hRK : R * K = T * L := by
      simp only [T, K, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    have hKR : Kᴴ * Rᴴ = L * Tᴴ := by
      rw [hK_herm, hT_herm]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    have hKK : (((1 - t : ℝ) : ℂ) • (Kᴴ * K)) = L * Q * L := by
      rw [hK_herm]
      simp only [K, Q, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      have hII : Complex.I * (-Complex.I) = 1 := by
        rw [mul_neg, Complex.I_mul_I, neg_neg]
      rw [hII, mul_one]
    rw [Matrix.add_mul, Matrix.smul_mul, hRK, hKR, hKK, neg_smul]
    calc
      -((t : ℂ) • 1) + L * Tᴴ + (T * L + L * Q * L)
          = L * Q * L + L * Tᴴ + T * L - (t : ℂ) • 1 := by
        rw [sub_eq_add_neg]; abel
      _ = 0 := hRic
  have hG : (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℂ) K)ᴴ *
      Matrix.fromBlocks 0 S Sᴴ 0 *
      Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℂ) K = 0 := by
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
      hK_herm, K, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Matrix.mul_assoc S S⁻¹ L, Matrix.mul_nonsing_inv S hS_det, Matrix.one_mul,
      Matrix.mul_assoc L Sᴴ⁻¹ Sᴴ, Matrix.nonsing_inv_mul Sᴴ hSH_det, Matrix.mul_one,
      neg_smul, neg_add_cancel]
  exact ⟨hH, hG⟩

end Papers.arxiv_2410_03744
