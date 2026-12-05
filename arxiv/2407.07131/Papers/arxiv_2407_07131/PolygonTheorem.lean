module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyan Wan, "A matrix solution to any
   polygon equation", arXiv:2407.07131, https://arxiv.org/abs/2407.07131, DOI:
   https://doi.org/10.4310/ATMP.251120034604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07131.PachnerMatrices
public import Papers.arxiv_2407_07131.Vectors

import Mathlib.LinearAlgebra.Lagrange

/-! # The Polygon Equation for Extended Pachner Matrices
This module proves that the triangulation-extended Vandermonde Pachner move matrices satisfy the
$n$-gon equation for every $n \ge 5$ over an arbitrary field:
- **Local and sequential simplex-vector intertwining**: uniform proof over any field $F$ that
  `pachnerMatrix m ζ` maps the input `simplexVector`s of `m` to its output `simplexVector`s,
  odd-$n$ and even-$n$ paper-indexed specializations, and sequential intertwining along `lhsMoves`
  and `rhsMoves`;
- **Symmetric bivariate Vandermonde basis**: order-free invariants `simplexSymBivar` indexed by
  `SymExpPair n`, local and sequential Pachner intertwining, square Vandermonde-type determinant
  invertibility and linear independence on `initialTriangulation n`, and right-cancellation;
- **Main $n$-gon theorem & witnesses**: `lhsPolygonMatrix hn ζ = rhsPolygonMatrix hn ζ` over
  arbitrary fields (`polygon_equation_main`, generalizing characteristic zero), at `genericZeta`
  (`polygon_equation_genericZeta`), and in odd-$n$ square (`polygon_equation_odd`) and even-$n$
  rectangular (`polygon_equation_even`) shapes, plus non-vacuity witnesses for $n = 5, 6, 7, 8$
  over $\mathbb{Q}$ and $\mathrm{Frac}(\mathbb{Q}[X_0, \dots, X_{n-1}])$.
## Main declarations
- `Papers.arxiv_2407_07131.pachnerMatrix_smul_inSimplex_simplexVector`,
  `Papers.arxiv_2407_07131.pachnerMatrix_mul_inSimplex_simplexVector`,
  `Papers.arxiv_2407_07131.pachnerMatrix_mul_simplexVector_odd`,
  `Papers.arxiv_2407_07131.pachnerMatrix_mul_simplexVector_even`,
  `Papers.arxiv_2407_07131.extendedPachnerMatrix_mul_simplexVector`,
  `Papers.arxiv_2407_07131.extendedMoveSeqMatrix_mul_simplexVector`,
  `Papers.arxiv_2407_07131.extendedMoveSeqMatrix_lhsMoves_mul_simplexVector_eq_rhsMoves`
- `Papers.arxiv_2407_07131.SymExpPair`, `Papers.arxiv_2407_07131.simplexSymBivar`,
  `Papers.arxiv_2407_07131.pachnerMatrix_smul_inSimplex_simplexSymBivar`,
  `Papers.arxiv_2407_07131.initialSymBivarMatrix`,
  `Papers.arxiv_2407_07131.eq_of_mul_initialSymBivarMatrix_eq`,
  `Papers.arxiv_2407_07131.isUnit_det_initialTriangulation_simplexSymBivar`,
  `Papers.arxiv_2407_07131.linearIndependent_initialTriangulation_simplexSymBivar`
- `Papers.arxiv_2407_07131.lhsPolygonMatrix`, `Papers.arxiv_2407_07131.rhsPolygonMatrix`,
  `Papers.arxiv_2407_07131.polygon_equation_main`,
  `Papers.arxiv_2407_07131.extendedMoveSeqMatrix_lhsMoves_eq_rhsMoves`,
  `Papers.arxiv_2407_07131.polygon_equation_genericZeta`,
  `Papers.arxiv_2407_07131.polygon_equation_odd`,
  `Papers.arxiv_2407_07131.polygon_equation_even`
- `Papers.arxiv_2407_07131.lhsOddPolygonMatrix_five_rat_spec`,
  `Papers.arxiv_2407_07131.lhsEvenPolygonMatrix_six_rat_spec`,
  `Papers.arxiv_2407_07131.lhsOddPolygonMatrix_seven_rat_spec`,
  `Papers.arxiv_2407_07131.lhsEvenPolygonMatrix_eight_rat_spec`
## Source correspondence
- `\label{main}`, `\label{eq:n-gon-odd}`, `\label{eq:n-gon-even}` (`polygon.tex`, lines 330,
  406–425, 444, 491–495); `\label{sec:proof}`, `\label{matrix}` (lines 564–578, 727–832, 879). -/
@[expose] public section
namespace Papers.arxiv_2407_07131
open scoped Matrix
open Polynomial
/-! ### 1. Local and sequential Pachner intertwining for simplex vectors -/
section ElemSymHelpers
private def elemSym {α R : Type*} [CommRing R] (w : α → R) (k : ℕ) (T : Finset α) : R :=
  ∑ V ∈ T.powersetCard k, ∏ u ∈ V, w u
private lemma elemSym_zero {α R : Type*} [CommRing R] (w : α → R) (T : Finset α) :
    elemSym w 0 T = 1 := by simp [elemSym]
private lemma elemSym_succ_of_mem {α R : Type*} [DecidableEq α] [CommRing R] (w : α → R) (k : ℕ)
    {T : Finset α} {x : α} (hx : x ∈ T) :
    elemSym w (k + 1) T = elemSym w (k + 1) (T.erase x) + w x * elemSym w k (T.erase x) := by
  let t := T.erase x; have hxt : x ∉ t := Finset.notMem_erase x T
  have hdisj : Disjoint (t.powersetCard (k + 1)) ((t.powersetCard k).image (insert x)) :=
    Finset.disjoint_left.mpr fun V hV hVi ↦ by
      obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hVi
      exact hxt ((Finset.mem_powersetCard.mp hV).1 (Finset.mem_insert_self x W))
  have hinj : Set.InjOn (insert x) ((t.powersetCard k : Finset (Finset α)) : Set (Finset α)) :=
    fun W₁ h₁ W₂ h₂ heq ↦ by
      have hx₁ : x ∉ W₁ := fun h ↦ hxt ((Finset.mem_powersetCard.mp h₁).1 h)
      have hx₂ : x ∉ W₂ := fun h ↦ hxt ((Finset.mem_powersetCard.mp h₂).1 h)
      simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using congr_arg (·.erase x) heq
  conv_lhs => rw [← Finset.insert_erase hx]
  dsimp only [elemSym]; rw [Finset.powersetCard_succ_insert hxt k, Finset.sum_union hdisj,
    Finset.sum_image hinj, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun W hW ↦
    Finset.prod_insert fun h ↦ hxt ((Finset.mem_powersetCard.mp hW).1 h))
private lemma mul_elemSym_erase_eq_sum {α R : Type*} [DecidableEq α] [CommRing R] (w : α → R)
    {S : Finset α} {x : α} (hx : x ∈ S) (k : ℕ) : w x * elemSym w k (S.erase x) =
      ∑ s ∈ Finset.range (k + 1), (-1 : R) ^ s * elemSym w (k - s) S * w x ^ (s + 1) := by
  induction k with
  | zero => simp [elemSym_zero]
  | succ k ih =>
    have hrec := eq_sub_of_add_eq (elemSym_succ_of_mem w k hx).symm
    have hsum : -(w x * ∑ s ∈ Finset.range (k + 1),
        (-1 : R) ^ s * elemSym w (k - s) S * w x ^ (s + 1)) = ∑ s ∈ Finset.range (k + 1),
          (-1 : R) ^ (s + 1) * elemSym w (k + 1 - (s + 1)) S * w x ^ (s + 1 + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, pow_succ (-1 : R), pow_succ' (w x)]; ring
    rw [hrec, mul_sub, ih, sub_eq_add_neg, hsum, add_comm,
      show w x * elemSym w (k + 1) S = (-1 : R) ^ 0 * elemSym w (k + 1 - 0) S * w x ^ (0 + 1) by
        simp [mul_comm]]
    exact (Finset.sum_range_succ'
      (fun s ↦ (-1 : R) ^ s * elemSym w (k + 1 - s) S * w x ^ (s + 1)) (k + 1)).symm
private lemma exists_poly_simplexVector_simplexOmitting {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F]
    {ζ : Fin n → F} (hζ : Function.Injective ζ) (q y : Fin n) (hyq : y ≠ q) :
    ∃ (c : F) (P : F[X]), P.degree < (((n - 1) / 2 : ℕ) : WithBot ℕ) ∧ ∀ (x : Fin n) (hxq : q ≠ x),
      simplexVector (simplexOmitting (by omega) q x hxq) ζ y = c * P.eval (ζ x) := by
  have hn2 : 2 ≤ n := by omega
  set d : ℕ := (n - 1) / 2; set p : ℕ := n / 2; have hd2 : 2 ≤ d := by omega
  let S : Finset (Fin n) := (Finset.univ.erase q).erase y; let w : Fin n → F := fun u ↦ ζ y - ζ u
  let D_y : F := ∏ u ∈ S, w u
  let P_y : F[X] := ∑ s ∈ Finset.range (d - 1),
    C ((-1 : F) ^ s * elemSym w (d - 2 - s) S) * (C (ζ y) - X) ^ (s + 1)
  have hS_card : S.card = p + d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyq, Finset.mem_univ y⟩),
      Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, Fintype.card_fin]; omega
  have hDy_ne : D_y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu ↦
    sub_ne_zero.mpr (hζ.ne (Finset.mem_erase.mp hu).1.symm)
  refine ⟨D_y⁻¹, P_y, (degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun s hs ↦ ?_), fun x hxq ↦ ?_⟩
  · have hs_lt : s < d - 1 := Finset.mem_range.mp hs
    have hsub_deg : (C (ζ y) - X : F[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
    have hterm_nat : (C ((-1 : F) ^ s * elemSym w (d - 2 - s) S) *
        (C (ζ y) - X) ^ (s + 1)).natDegree ≤ s + 1 :=
      (natDegree_C_mul_le _ _).trans
        ((natDegree_pow_le.trans (Nat.mul_le_mul_left _ hsub_deg)).trans (Nat.mul_one _).le)
    exact degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hterm_nat (by omega)))
  · by_cases hxy : x = y
    · subst hxy; rw [simplexVector_of_notMem ζ (by simp [mem_simplexOmitting_iff]), eval_finsetSum,
        Finset.sum_eq_zero fun s _ ↦ by simp, mul_zero]
    · have hxS : x ∈ S :=
        Finset.mem_erase.mpr ⟨hxy, Finset.mem_erase.mpr ⟨hxq.symm, Finset.mem_univ x⟩⟩
      have hys : y ∈ simplexOmitting hn2 q x hxq :=
        (mem_simplexOmitting_iff hn2 hxq).mpr ⟨hyq, Ne.symm hxy⟩
      let W : Finset (Fin n) := S.erase x
      have hs_erase : (simplexOmitting hn2 q x hxq).val.erase y = W := by
        ext z; simp only [coe_simplexOmitting, Finset.mem_erase, Finset.mem_compl,
          Finset.mem_insert, Finset.mem_singleton, not_or, W, S, Finset.mem_univ, and_true]; tauto
      have hW_card : W.card = p + d - 2 := by rw [Finset.card_erase_of_mem hxS, hS_card]; omega
      have hDy_split : D_y = w x * ∏ u ∈ W, w u := (Finset.mul_prod_erase S w hxS).symm
      suffices hmul : D_y * simplexVector (simplexOmitting hn2 q x hxq) ζ y = P_y.eval (ζ x) by
        rw [← hmul, inv_mul_cancel_left₀ hDy_ne]
      rw [simplexVector_of_mem ζ hys, hs_erase, hDy_split, mul_assoc, Finset.mul_sum]
      have hclear : ∑ U ∈ W.powersetCard p, (∏ u ∈ W, w u) * (∏ u ∈ U, w u)⁻¹ =
          ∑ U ∈ W.powersetCard p, ∏ u ∈ W \ U, w u :=
        Finset.sum_congr rfl fun U hU ↦ by
          have hUsub := (Finset.mem_powersetCard.mp hU).1
          have hUne : (∏ u ∈ U, w u) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu ↦ sub_ne_zero.mpr
            (hζ.ne (Finset.mem_erase.mp (Finset.erase_subset x S (hUsub hu))).1.symm)
          rw [← Finset.prod_sdiff hUsub, mul_inv_cancel_right₀ hUne]
      have hsdiff : ∀ {a b : ℕ}, a + b = p + d - 2 →
          ∀ U ∈ W.powersetCard a, W \ U ∈ W.powersetCard b := fun hab U hU ↦ by
        obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hU
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hs, hW_card, hc]; omega⟩
      have hcompl : ∑ U ∈ W.powersetCard p, ∏ u ∈ W \ U, w u = elemSym w (d - 2) W :=
        Finset.sum_nbij' (W \ ·) (W \ ·) (hsdiff (by omega)) (hsdiff (by omega))
          (fun _ hU ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hU).1)
          (fun _ hV ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hV).1) (fun _ _ ↦ rfl)
      rw [hclear, hcompl, mul_elemSym_erase_eq_sum w hxS (d - 2), show d - 2 + 1 = d - 1 by omega]
      simp [P_y, w, eval_finsetSum]
end ElemSymHelpers
private lemma submatrix_id_mul {l m k p R : Type*} [Fintype m] [Semiring R]
    (M : Matrix l m R) (N : Matrix m k R) (f : p → l) :
    M.submatrix f id * N = (M * N).submatrix f id := rfl
private lemma val_triangulationEnum_congr {n : ℕ} {T₁ T₂ : Finset (Simplex n)} (h : T₁ = T₂)
    (r : Fin T₂.card) : (triangulationEnum T₁ (finCongr (congr_arg Finset.card h).symm r)).1 =
      (triangulationEnum T₂ r).1 := by subst h; rfl
section LocalVectorIntertwining
variable {n : ℕ} {F : Type*} [Field F]
/-- Local Pachner intertwining on simplex vectors (`5 ≤ n`, arbitrary field `F`). -/
theorem pachnerMatrix_smul_inSimplex_simplexVector (hn : 5 ≤ n) (m : PachnerMove n)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) (i : Fin (n / 2)) :
    ∑ j : Fin ((n - 1) / 2), pachnerMatrix m ζ i j • simplexVector (m.inSimplex (by omega) j) ζ =
      simplexVector (m.outSimplex (by omega) i) ζ := by
  have hn2 : 2 ≤ n := by omega
  ext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hyq : y = m.q
  · subst hyq; rw [simplexVector_of_notMem ζ (by simp [PachnerMove.mem_outSimplex_iff])]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [simplexVector_of_notMem ζ (by simp [PachnerMove.mem_inSimplex_iff]), mul_zero]
  · obtain ⟨c, P, hdeg, heval⟩ := exists_poly_simplexVector_simplexOmitting hn hζ m.q y hyq
    have hin : ∀ j : Fin ((n - 1) / 2),
        simplexVector (m.inSimplex hn2 j) ζ y = c * P.eval (ζ (m.bEnum j.rev)) := fun j ↦ by
      rw [m.inSimplex_def hn2 j]; exact heval (m.bEnum j.rev) (m.bEnum_ne_q j.rev).symm
    have hout : simplexVector (m.outSimplex hn2 i) ζ y = c * P.eval (ζ (m.cEnum i.rev)) := by
      rw [m.outSimplex_def hn2 i]; exact heval (m.cEnum i.rev) (m.cEnum_ne_q i.rev).symm
    simp_rw [hin, hout, ← mul_assoc, mul_comm (pachnerMatrix m ζ i _) c, mul_assoc]
    rw [← Finset.mul_sum, sum_pachnerMatrix_mul_eval_of_degree_lt m hζ i hdeg]
/-- Matrix-multiplication form of local Pachner intertwining on simplex vectors (`5 ≤ n`). -/
theorem pachnerMatrix_mul_inSimplex_simplexVector (hn : 5 ≤ n) (m : PachnerMove n)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) :
    pachnerMatrix m ζ * Matrix.of (fun j k ↦ simplexVector (m.inSimplex (by omega) j) ζ k) =
      Matrix.of (fun i k ↦ simplexVector (m.outSimplex (by omega) i) ζ k) := by
  ext i k; simpa [Matrix.mul_apply, Finset.sum_apply] using
    congr_fun (pachnerMatrix_smul_inSimplex_simplexVector hn m hζ i) k
/-- Odd-`n` paper-indexed specialization of local Pachner matrix multiplication on simplex vectors
(`5 ≤ n`, `n % 2 = 1`) for an `(n - 1)`-gon vertex enumeration `a : Fin (n - 1) ↪o Fin n`. -/
theorem pachnerMatrix_mul_simplexVector_odd (hn : 5 ≤ n) (hodd : n % 2 = 1) (m : PachnerMove n)
    (a : Fin (n - 1) ↪o Fin n)
    (hb : ∀ x, x ∈ m.beforeVerts ↔
      ∃ t : Fin ((n - 1) / 2), x = a ⟨2 * (t : ℕ) + 1, by have := t.isLt; omega⟩)
    (ha : ∀ x, x ∈ m.afterVerts ↔
      ∃ t : Fin (n / 2), x = a ⟨2 * (t : ℕ), by have := t.isLt; omega⟩)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) :
    pachnerMatrix m ζ * Matrix.of (fun (j : Fin ((n - 1) / 2)) (k : Fin n) ↦
        simplexVector (simplexOmitting (by omega) m.q
          (a ⟨n - 2 - 2 * (j : ℕ), by have := j.isLt; omega⟩)
          (fun h ↦ m.hq_before (h ▸ (hb _).mpr ⟨j.rev,
            congr_arg a (Fin.ext (by dsimp; have := j.isLt; omega))⟩))) ζ k) =
      Matrix.of (fun (i : Fin (n / 2)) (k : Fin n) ↦
        simplexVector (simplexOmitting (by omega) m.q
          (a ⟨n - 3 - 2 * (i : ℕ), by have := i.isLt; omega⟩)
          (fun h ↦ m.hq_after (h ▸ (ha _).mpr ⟨i.rev,
            congr_arg a (Fin.ext (by dsimp; have := i.isLt; omega))⟩))) ζ k) := by
  refine (congrArg (pachnerMatrix m ζ * ·) (Matrix.ext fun j k ↦ ?_)).trans
    ((pachnerMatrix_mul_inSimplex_simplexVector hn m hζ).trans (Matrix.ext fun i k ↦ ?_))
  · rw [Matrix.of_apply, Matrix.of_apply, m.inSimplex_def (by omega) j]
    exact congrArg (simplexVector · ζ k) ((simplexOmitting_inj_right (by omega) _ _).mpr
      (pachnerMatrix_apply_odd hodd m a hb ha ζ ⟨0, by omega⟩ j).2.1.symm)
  · rw [Matrix.of_apply, Matrix.of_apply, m.outSimplex_def (by omega) i]
    exact congrArg (simplexVector · ζ k) ((simplexOmitting_inj_right (by omega) _ _).mpr
      (pachnerMatrix_apply_odd hodd m a hb ha ζ i ⟨0, by omega⟩).1)
/-- Even-`n` paper-indexed specialization of local Pachner matrix multiplication on simplex vectors
(`5 ≤ n`, `n % 2 = 0`) for an `(n - 1)`-gon vertex enumeration `a : Fin (n - 1) ↪o Fin n`. -/
theorem pachnerMatrix_mul_simplexVector_even (hn : 5 ≤ n) (heven : n % 2 = 0) (m : PachnerMove n)
    (a : Fin (n - 1) ↪o Fin n)
    (hb : ∀ x, x ∈ m.beforeVerts ↔
      ∃ t : Fin ((n - 1) / 2), x = a ⟨2 * (t : ℕ), by have := t.isLt; omega⟩)
    (ha : ∀ x, x ∈ m.afterVerts ↔
      ∃ t : Fin (n / 2), x = a ⟨if (t : ℕ) = n / 2 - 1 then n - 2 else 2 * (t : ℕ) + 1,
        by have := t.isLt; split_ifs <;> omega⟩)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) :
    pachnerMatrix m ζ * Matrix.of (fun (j : Fin ((n - 1) / 2)) (k : Fin n) ↦
        simplexVector (simplexOmitting (by omega) m.q
          (a ⟨n - 4 - 2 * (j : ℕ), by have := j.isLt; omega⟩)
          (fun h ↦ m.hq_before (h ▸ (hb _).mpr ⟨j.rev,
            congr_arg a (Fin.ext (by dsimp; have := j.isLt; omega))⟩))) ζ k) =
      Matrix.of (fun (i : Fin (n / 2)) (k : Fin n) ↦
        simplexVector (simplexOmitting (by omega) m.q
          (a ⟨if (i : ℕ) = 0 then n - 2 else n - 1 - 2 * (i : ℕ),
            by have := i.isLt; split_ifs <;> omega⟩)
          (fun h ↦ m.hq_after (h ▸ (ha _).mpr ⟨i.rev,
            congr_arg a (Fin.ext (by have := i.isLt; dsimp; split_ifs <;> omega))⟩))) ζ k) := by
  refine (congrArg (pachnerMatrix m ζ * ·) (Matrix.ext fun j k ↦ ?_)).trans
    ((pachnerMatrix_mul_inSimplex_simplexVector hn m hζ).trans (Matrix.ext fun i k ↦ ?_))
  · rw [Matrix.of_apply, Matrix.of_apply, m.inSimplex_def (by omega) j]
    exact congrArg (simplexVector · ζ k) ((simplexOmitting_inj_right (by omega) _ _).mpr
      (pachnerMatrix_apply_even (by omega) heven m a hb ha ζ ⟨0, by omega⟩ j).2.1.symm)
  · have hi := (pachnerMatrix_apply_even (by omega) heven m a hb ha ζ i ⟨0, by omega⟩).1
    rw [Matrix.of_apply, Matrix.of_apply, m.outSimplex_def (by omega) i]
    refine congrArg (simplexVector · ζ k) ((simplexOmitting_inj_right (by omega) _ _).mpr ?_)
    rw [hi]; split_ifs <;> rfl
/-- Single-step intertwining of `extendedPachnerMatrix` on enumerated simplex vectors (`5 ≤ n`). -/
theorem sum_extendedPachnerMatrix_smul_simplexVector (hn : 5 ≤ n) {m : PachnerMove n}
    {T : Finset (Simplex n)} (happ : m.IsApplicable (by omega) T) {ζ : Fin n → F}
    (hζ : Function.Injective ζ) (r : Fin (m.apply (by omega) T).card) :
    ∑ c : Fin T.card,
        extendedPachnerMatrix (by omega) m T ζ r c • simplexVector (triangulationEnum T c).1 ζ =
      simplexVector (triangulationEnum (m.apply (by omega) T) r).1 ζ :=
  sum_extendedPachnerMatrix_smul_eq (by omega) happ ζ (fun s ↦ simplexVector s ζ)
    (fun i ↦ (pachnerMatrix_smul_inSimplex_simplexVector hn m hζ i).symm) r
/-- Matrix-multiplication intertwining of `extendedPachnerMatrix` on simplex vectors (`5 ≤ n`). -/
theorem extendedPachnerMatrix_mul_simplexVector (hn : 5 ≤ n) {m : PachnerMove n}
    {T : Finset (Simplex n)} (happ : m.IsApplicable (by omega) T) {ζ : Fin n → F}
    (hζ : Function.Injective ζ) : extendedPachnerMatrix (by omega) m T ζ *
      Matrix.of (fun c x ↦ simplexVector (triangulationEnum T c).1 ζ x) =
      Matrix.of (fun r x ↦ simplexVector (triangulationEnum (m.apply (by omega) T) r).1 ζ x) :=
  extendedPachnerMatrix_mul_of_eq (by omega) happ ζ (fun s ↦ simplexVector s ζ)
    (fun i ↦ (pachnerMatrix_smul_inSimplex_simplexVector hn m hζ i).symm)
/-- Sequential module-level intertwining of `extendedMoveSeqMatrix` on simplex vectors (`5 ≤ n`). -/
theorem sum_extendedMoveSeqMatrix_smul_simplexVector (hn : 5 ≤ n) {ms : List (PachnerMove n)}
    {T : Finset (Simplex n)} (happ : AreApplicable (by omega) ms T) {ζ : Fin n → F}
    (hζ : Function.Injective ζ) (r : Fin (applyMoves (by omega) ms T).card) :
    ∑ c : Fin T.card,
        extendedMoveSeqMatrix (by omega) ms T ζ r c • simplexVector (triangulationEnum T c).1 ζ =
      simplexVector (triangulationEnum (applyMoves (by omega) ms T) r).1 ζ :=
  sum_extendedMoveSeqMatrix_smul_eq (by omega) happ ζ (fun s ↦ simplexVector s ζ)
    (fun m _ i ↦ (pachnerMatrix_smul_inSimplex_simplexVector hn m hζ i).symm) r
/-- Sequential matrix-multiplication intertwining of `extendedMoveSeqMatrix` on simplex vectors. -/
theorem extendedMoveSeqMatrix_mul_simplexVector (hn : 5 ≤ n) {ms : List (PachnerMove n)}
    {T : Finset (Simplex n)} (happ : AreApplicable (by omega) ms T) {ζ : Fin n → F}
    (hζ : Function.Injective ζ) : extendedMoveSeqMatrix (by omega) ms T ζ *
      Matrix.of (fun c x ↦ simplexVector (triangulationEnum T c).1 ζ x) =
      Matrix.of (fun r x ↦
        simplexVector (triangulationEnum (applyMoves (by omega) ms T) r).1 ζ x) :=
  extendedMoveSeqMatrix_mul_of_eq (by omega) happ ζ (fun s ↦ simplexVector s ζ)
    (fun m _ i ↦ (pachnerMatrix_smul_inSimplex_simplexVector hn m hζ i).symm)
/-- Along `lhsMoves n` and `rhsMoves n` (`5 ≤ n`), both extended Pachner matrix products act
identically on the enumerated `simplexVector` matrix of `initialTriangulation n`. -/
theorem extendedMoveSeqMatrix_lhsMoves_mul_simplexVector_eq_rhsMoves (hn : 5 ≤ n)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) :
    (extendedMoveSeqMatrix (by omega) (lhsMoves n) (initialTriangulation n) ζ).submatrix
        (finCongr (congr_arg Finset.card (applyMoves_lhsMoves hn)).symm) id *
        Matrix.of (fun c x ↦ simplexVector (triangulationEnum (initialTriangulation n) c).1 ζ x) =
      (extendedMoveSeqMatrix (by omega) (rhsMoves n) (initialTriangulation n) ζ).submatrix
          (finCongr (congr_arg Finset.card (applyMoves_rhsMoves hn)).symm) id *
        Matrix.of (fun c x ↦
          simplexVector (triangulationEnum (initialTriangulation n) c).1 ζ x) := by
  rw [submatrix_id_mul, submatrix_id_mul,
    extendedMoveSeqMatrix_mul_simplexVector hn (areApplicable_lhsMoves hn) hζ,
    extendedMoveSeqMatrix_mul_simplexVector hn (areApplicable_rhsMoves hn) hζ]
  ext r x; simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply,
    val_triangulationEnum_congr (applyMoves_lhsMoves hn) r,
    val_triangulationEnum_congr (applyMoves_rhsMoves hn) r]
end LocalVectorIntertwining
/-! ### 2. Symmetric bivariate Vandermonde basis and unconditional right-cancellation -/
/-- Upper-triangular exponent pairs `(a, b)` with `a ≤ b < (n - 1) / 2`. -/
abbrev SymExpPair (n : ℕ) : Type := {ab : Fin ((n - 1) / 2) × Fin ((n - 1) / 2) // ab.1 ≤ ab.2}
/-- Equivalence between `SymExpPair n` (`2 ≤ n`) and `initialTriangulation n` sending `(a, b)` with
`a ≤ b` to the initial `(n - 3)`-simplex omitting `n - 2 - 2 * b` and `n - 1 - 2 * a`. -/
noncomputable def symExpPairEquivInitial {n : ℕ} (hn : 2 ≤ n) :
    SymExpPair n ≃ initialTriangulation n :=
  Equiv.ofBijective
    (fun ab ↦
      let u : Fin n := ⟨n - 2 - 2 * ab.1.2.val, by have := ab.1.2.isLt; omega⟩
      let v : Fin n := ⟨n - 1 - 2 * ab.1.1.val, by have := ab.1.1.isLt; omega⟩
      have huv : u < v := by
        have : ab.1.1.val ≤ ab.1.2.val := ab.2
        have := ab.1.2.isLt; rw [Fin.lt_def]; dsimp [u, v]; omega
      ⟨simplexOmitting hn u v huv.ne, (simplexOmitting_mem_initialTriangulation_iff hn huv).mpr
        ⟨by have := ab.1.2.isLt; dsimp [u]; omega, by have := ab.1.2.isLt; dsimp [u]; omega,
         by have := ab.1.1.isLt; dsimp [v]; omega⟩⟩)
    ⟨fun ab₁ ab₂ heq ↦ by
      have hval := congr_arg Subtype.val heq
      have h₁ : ab₁.1.1.val ≤ ab₁.1.2.val := ab₁.2; have h₂ : ab₂.1.1.val ≤ ab₂.1.2.val := ab₂.2
      have := ab₁.1.1.isLt; have := ab₁.1.2.isLt; have := ab₂.1.1.isLt; have := ab₂.1.2.isLt
      have hlt₁ : (⟨n - 2 - 2 * ab₁.1.2.val, by omega⟩ : Fin n) <
          ⟨n - 1 - 2 * ab₁.1.1.val, by omega⟩ := by rw [Fin.lt_def]; dsimp; omega
      have hlt₂ : (⟨n - 2 - 2 * ab₂.1.2.val, by omega⟩ : Fin n) <
          ⟨n - 1 - 2 * ab₂.1.1.val, by omega⟩ := by rw [Fin.lt_def]; dsimp; omega
      obtain ⟨hu, hv⟩ := (simplexOmitting_eq_iff_of_lt hn hlt₁ hlt₂).mp hval
      have hvu := congr_arg Fin.val hu; have hvv := congr_arg Fin.val hv
      dsimp at hvu hvv; ext <;> omega,
     fun ⟨s, hs⟩ ↦ by
      obtain ⟨u, v, _, rfl, huv, hu1, hup, hvp⟩ := (mem_initialTriangulation_iff hn).mp hs
      have huv_val : u.val < v.val := huv; have := v.isLt
      let a : Fin ((n - 1) / 2) := ⟨(n - 1 - v.val) / 2, by omega⟩
      let b : Fin ((n - 1) / 2) := ⟨(n - 2 - u.val) / 2, by omega⟩
      refine ⟨⟨(a, b), by rw [Fin.le_def]; dsimp [a, b]; omega⟩, Subtype.ext ?_⟩
      have hlt' : (⟨n - 2 - 2 * b.val, by have := b.isLt; omega⟩ : Fin n) <
          ⟨n - 1 - 2 * a.val, by have := a.isLt; omega⟩ := by rw [Fin.lt_def]; dsimp [a, b]; omega
      exact (simplexOmitting_eq_iff_of_lt hn hlt' huv).mpr
        ⟨by ext; dsimp [b]; omega, by ext; dsimp [a]; omega⟩⟩
/-- Canonical equivalence `SymExpPair n ≃ Fin (initialTriangulation n).card` (`2 ≤ n`). -/
noncomputable def symExpPairEquivInitialFin {n : ℕ} (hn : 2 ≤ n) :
    SymExpPair n ≃ Fin (initialTriangulation n).card :=
  (symExpPairEquivInitial hn).trans (triangulationEnum (initialTriangulation n)).symm
/-- Exact cardinality of `SymExpPair n`: `((n - 1) / 2) * ((n - 1) / 2 + 1) / 2`. -/
theorem card_symExpPair (n : ℕ) :
    Fintype.card (SymExpPair n) = ((n - 1) / 2) * ((n - 1) / 2 + 1) / 2 := by
  by_cases hn : 2 ≤ n
  · rw [Fintype.card_congr (symExpPairEquivInitial hn), Fintype.card_coe,
      card_initialTriangulation hn]
  · have hd : (n - 1) / 2 = 0 := by omega
    have : IsEmpty (SymExpPair n) := ⟨fun ab ↦ by have := ab.1.1.isLt; omega⟩
    rw [Fintype.card_eq_zero, hd]
/-- For `2 ≤ n`, `Fintype.card (SymExpPair n)` equals `(initialTriangulation n).card`. -/
theorem card_symExpPair_eq_card_initialTriangulation {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (SymExpPair n) = (initialTriangulation n).card := by
  rw [card_symExpPair, card_initialTriangulation hn]
/-- Symmetric bivariate monomial invariant associated to an `(n - 3)`-simplex `s` (`2 ≤ n`),
evaluated order-independently on its omitted vertex pair `p = (simplexOfOmittedPair hn).symm s`. -/
def simplexSymBivar {n : ℕ} (hn : 2 ≤ n) {F : Type*} [CommSemiring F] (s : Simplex n)
    (ζ : Fin n → F) (ab : SymExpPair n) : F :=
  let p := ((simplexOfOmittedPair hn).symm s).val
  if ab.1.1 = ab.1.2 then ∏ v ∈ p, ζ v ^ (ab.1.1 : ℕ)
  else ∑ v ∈ p, ζ v ^ (ab.1.1 : ℕ) * ∏ w ∈ p.erase v, ζ w ^ (ab.1.2 : ℕ)
theorem simplexSymBivar_def {n : ℕ} (hn : 2 ≤ n) {F : Type*} [CommSemiring F] (s : Simplex n)
    (ζ : Fin n → F) (ab : SymExpPair n) : simplexSymBivar hn s ζ ab =
      let p := ((simplexOfOmittedPair hn).symm s).val
      if ab.1.1 = ab.1.2 then ∏ v ∈ p, ζ v ^ (ab.1.1 : ℕ)
      else ∑ v ∈ p, ζ v ^ (ab.1.1 : ℕ) * ∏ w ∈ p.erase v, ζ w ^ (ab.1.2 : ℕ) := rfl
@[simp, grind =] theorem simplexSymBivar_simplexOmitting {n : ℕ} (hn : 2 ≤ n) {F : Type*}
    [CommSemiring F] (x y : Fin n) (hxy : x ≠ y) (ζ : Fin n → F) (ab : SymExpPair n) :
    simplexSymBivar hn (simplexOmitting hn x y hxy) ζ ab =
      if ab.1.1 = ab.1.2 then ζ x ^ (ab.1.1 : ℕ) * ζ y ^ (ab.1.1 : ℕ)
      else ζ x ^ (ab.1.1 : ℕ) * ζ y ^ (ab.1.2 : ℕ) + ζ x ^ (ab.1.2 : ℕ) * ζ y ^ (ab.1.1 : ℕ) := by
  rw [simplexSymBivar_def, simplexOmitting_def, Equiv.symm_apply_apply, coe_mkOmittedPair]
  split_ifs with heq
  · exact Finset.prod_pair hxy
  · rw [Finset.sum_pair hxy, Finset.erase_insert (Finset.notMem_singleton.mpr hxy),
      show ({x, y} : Finset (Fin n)).erase y = {x} by
        rw [Finset.pair_comm]; exact Finset.erase_insert (Finset.notMem_singleton.mpr hxy.symm),
      Finset.prod_singleton, Finset.prod_singleton, mul_comm (ζ y ^ _) (ζ x ^ _)]
/-- Matrix of symmetric bivariate monomial invariants on `initialTriangulation n` (`2 ≤ n`). -/
noncomputable def initialSymBivarMatrix {n : ℕ} (hn : 2 ≤ n) {F : Type*} [CommSemiring F]
    (ζ : Fin n → F) : Matrix (Fin (initialTriangulation n).card) (SymExpPair n) F :=
  Matrix.of fun k ab ↦ simplexSymBivar hn (triangulationEnum (initialTriangulation n) k).1 ζ ab
theorem initialSymBivarMatrix_def {n : ℕ} (hn : 2 ≤ n) {F : Type*} [CommSemiring F]
    (ζ : Fin n → F) : initialSymBivarMatrix hn ζ = Matrix.of fun k ab ↦
      simplexSymBivar hn (triangulationEnum (initialTriangulation n) k).1 ζ ab := rfl
@[simp, grind =] theorem initialSymBivarMatrix_apply {n : ℕ} (hn : 2 ≤ n) {F : Type*}
    [CommSemiring F] (ζ : Fin n → F) (k : Fin (initialTriangulation n).card) (ab : SymExpPair n) :
    initialSymBivarMatrix hn ζ k ab =
      simplexSymBivar hn (triangulationEnum (initialTriangulation n) k).1 ζ ab := rfl
section SymBivarField
variable {n : ℕ} {F : Type*} [Field F]
/-- Local Pachner intertwining on symmetric bivariate monomial invariants (`2 ≤ n`). -/
theorem pachnerMatrix_smul_inSimplex_simplexSymBivar (hn : 2 ≤ n) (m : PachnerMove n)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) (i : Fin (n / 2)) :
    ∑ j : Fin ((n - 1) / 2), pachnerMatrix m ζ i j • simplexSymBivar hn (m.inSimplex hn j) ζ =
      simplexSymBivar hn (m.outSimplex hn i) ζ := by
  ext ab; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, m.inSimplex_def hn,
    m.outSimplex_def hn, simplexSymBivar_simplexOmitting]
  split_ifs with heq
  · simp_rw [← mul_assoc, mul_comm (pachnerMatrix m ζ i _) (ζ m.q ^ (ab.1.1 : ℕ)), mul_assoc]
    rw [← Finset.mul_sum, sum_pachnerMatrix_mul_pow m hζ i ab.1.1.isLt]
  · simp_rw [mul_add]; rw [Finset.sum_add_distrib]
    have hpow : ∀ (r : Fin ((n - 1) / 2)) (s : ℕ), ∑ j : Fin ((n - 1) / 2),
        pachnerMatrix m ζ i j * (ζ m.q ^ s * ζ (m.bEnum j.rev) ^ (r : ℕ)) =
        ζ m.q ^ s * ζ (m.cEnum i.rev) ^ (r : ℕ) := fun r s ↦ by
      simp_rw [← mul_assoc, mul_comm (pachnerMatrix m ζ i _) (ζ m.q ^ s), mul_assoc]
      rw [← Finset.mul_sum, sum_pachnerMatrix_mul_pow m hζ i r.isLt]
    rw [hpow ab.1.2, hpow ab.1.1]
/-- Matrix-multiplication form of local Pachner intertwining on `simplexSymBivar` (`2 ≤ n`). -/
theorem pachnerMatrix_mul_inSimplex_simplexSymBivar (hn : 2 ≤ n) (m : PachnerMove n)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) :
    pachnerMatrix m ζ * Matrix.of (fun j ab ↦ simplexSymBivar hn (m.inSimplex hn j) ζ ab) =
      Matrix.of (fun i ab ↦ simplexSymBivar hn (m.outSimplex hn i) ζ ab) := by
  ext i ab; simpa [Matrix.mul_apply, Finset.sum_apply] using
    congr_fun (pachnerMatrix_smul_inSimplex_simplexSymBivar hn m hζ i) ab
/-- Sequential intertwining of `extendedMoveSeqMatrix` on `initialSymBivarMatrix` (`2 ≤ n`). -/
theorem extendedMoveSeqMatrix_mul_initialSymBivarMatrix (hn : 2 ≤ n) {ms : List (PachnerMove n)}
    (happ : AreApplicable hn ms (initialTriangulation n)) {ζ : Fin n → F}
    (hζ : Function.Injective ζ) :
    extendedMoveSeqMatrix hn ms (initialTriangulation n) ζ * initialSymBivarMatrix hn ζ =
      Matrix.of (fun r ab ↦ simplexSymBivar hn
        (triangulationEnum (applyMoves hn ms (initialTriangulation n)) r).1 ζ ab) :=
  extendedMoveSeqMatrix_mul_of_eq hn happ ζ (fun s ↦ simplexSymBivar hn s ζ)
    (fun m _ i ↦ (pachnerMatrix_smul_inSimplex_simplexSymBivar hn m hζ i).symm)
private def symPolyEval {n : ℕ} (c : SymExpPair n → F) (x y : F) : F := ∑ ab : SymExpPair n,
  c ab * (if ab.1.1 = ab.1.2 then x ^ (ab.1.1 : ℕ) * y ^ (ab.1.1 : ℕ)
    else x ^ (ab.1.1 : ℕ) * y ^ (ab.1.2 : ℕ) + x ^ (ab.1.2 : ℕ) * y ^ (ab.1.1 : ℕ))
private lemma symPolyEval_comm {n : ℕ} (c : SymExpPair n → F) (x y : F) :
    symPolyEval c x y = symPolyEval c y x :=
  Finset.sum_congr rfl fun ab _ ↦ congrArg (c ab * ·) (by split_ifs <;> ring)
private noncomputable def symSlicePoly {n : ℕ} (c : SymExpPair n → F) (x : F) : F[X] :=
  ∑ ab : SymExpPair n, C (c ab) * (if ab.1.1 = ab.1.2 then C (x ^ (ab.1.1 : ℕ)) * X ^ (ab.1.1 : ℕ)
    else C (x ^ (ab.1.1 : ℕ)) * X ^ (ab.1.2 : ℕ) + C (x ^ (ab.1.2 : ℕ)) * X ^ (ab.1.1 : ℕ))
private lemma eval_symSlicePoly {n : ℕ} (c : SymExpPair n → F) (x y : F) :
    (symSlicePoly c x).eval y = symPolyEval c x y := by
  simp only [symSlicePoly, symPolyEval, eval_finsetSum, eval_mul, eval_C]
  exact Finset.sum_congr rfl fun ab _ ↦ congrArg (c ab * ·) (by split_ifs <;> simp)
private lemma degree_symSlicePoly_lt {n : ℕ} (c : SymExpPair n → F) (x : F) :
    (symSlicePoly c x).degree < (((n - 1) / 2 : ℕ) : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun ab _ ↦ ?_)
  split_ifs
  · rw [← mul_assoc, ← C_mul]
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr ab.1.1.isLt)
  · rw [mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    exact (degree_add_le _ _).trans_lt (max_lt
      ((degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr ab.1.2.isLt))
      ((degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr ab.1.1.isLt)))
private noncomputable def symCoeffPoly {n : ℕ} (c : SymExpPair n → F)
    (b : Fin ((n - 1) / 2)) : F[X] := ∑ ab : SymExpPair n, C (c ab) *
  (if ab.1.1 = ab.1.2 then if (b : ℕ) = (ab.1.1 : ℕ) then X ^ (ab.1.1 : ℕ) else 0
   else (if (b : ℕ) = (ab.1.2 : ℕ) then X ^ (ab.1.1 : ℕ) else 0) +
     (if (b : ℕ) = (ab.1.1 : ℕ) then X ^ (ab.1.2 : ℕ) else 0))
private lemma eval_symCoeffPoly {n : ℕ} (c : SymExpPair n → F) (b : Fin ((n - 1) / 2)) (x : F) :
    (symCoeffPoly c b).eval x = (symSlicePoly c x).coeff (b : ℕ) := by
  simp only [symCoeffPoly, symSlicePoly, eval_finsetSum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_; rw [eval_mul, eval_C, coeff_C_mul]; congr 1
  by_cases h1 : ab.1.1 = ab.1.2
  · simp only [h1, ↓reduceIte, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases h2 : (b : ℕ) = (ab.1.2 : ℕ) <;> simp [h2]
  · simp only [h1, ↓reduceIte, eval_add, coeff_add, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
      mul_zero]
    congr 1 <;> [by_cases h2 : (b : ℕ) = (ab.1.2 : ℕ); by_cases h2 : (b : ℕ) = (ab.1.1 : ℕ)] <;>
      simp [h2]
private lemma degree_symCoeffPoly_lt {n : ℕ} (c : SymExpPair n → F) (b : Fin ((n - 1) / 2)) :
    (symCoeffPoly c b).degree < (((n - 1) / 2 : ℕ) : WithBot ℕ) := by
  have hterm : ∀ (a : F) (k : Fin ((n - 1) / 2)),
      (C a * X ^ (k : ℕ) : F[X]).degree < ((n - 1) / 2 : ℕ) := fun a k ↦
    (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr k.isLt)
  refine (degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun ab _ ↦ ?_)
  by_cases h1 : ab.1.1 = ab.1.2
  · simp only [h1, ↓reduceIte]; split_ifs; exacts [hterm _ ab.1.2, by simp]
  · simp only [h1, ↓reduceIte, mul_add]; refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · split_ifs; exacts [hterm _ ab.1.1, by simp]
    · split_ifs; exacts [hterm _ ab.1.2, by simp]
private lemma coeff_symCoeffPoly {n : ℕ} (c : SymExpPair n → F) (ab₀ : SymExpPair n) :
    (symCoeffPoly c ab₀.1.2).coeff (ab₀.1.1 : ℕ) = c ab₀ := by
  dsimp only [symCoeffPoly]; rw [finsetSum_coeff]
  have hterm : ∀ ab : SymExpPair n, (C (c ab) *
      (if ab.1.1 = ab.1.2 then if (ab₀.1.2 : ℕ) = (ab.1.1 : ℕ) then X ^ (ab.1.1 : ℕ) else 0
       else (if (ab₀.1.2 : ℕ) = (ab.1.2 : ℕ) then X ^ (ab.1.1 : ℕ) else 0) +
         (if (ab₀.1.2 : ℕ) = (ab.1.1 : ℕ) then X ^ (ab.1.2 : ℕ) else 0))).coeff
      (ab₀.1.1 : ℕ) = if ab = ab₀ then c ab else 0 := fun ab ↦ by
    rw [coeff_C_mul]; have hab₀ : (ab₀.1.1 : ℕ) ≤ (ab₀.1.2 : ℕ) := ab₀.2
    have hab : (ab.1.1 : ℕ) ≤ (ab.1.2 : ℕ) := ab.2
    by_cases hdiag : ab.1.1 = ab.1.2
    · simp only [hdiag, ↓reduceIte]
      by_cases hb : (ab₀.1.2 : ℕ) = (ab.1.2 : ℕ)
      · simp only [hb, ↓reduceIte, coeff_X_pow]
        by_cases ha : (ab₀.1.1 : ℕ) = (ab.1.2 : ℕ)
        · simp [ha, show ab = ab₀ from
            Subtype.ext (Prod.ext (hdiag.trans (Fin.ext ha).symm) (Fin.ext hb).symm)]
        · simp [ha, show ab ≠ ab₀ from fun h ↦ ha (by rw [← h, hdiag])]
      · simp [hb, show ab ≠ ab₀ from fun h ↦ hb (by rw [← h])]
    · simp only [hdiag, ↓reduceIte, coeff_add]
      have hsecond : (if (ab₀.1.2 : ℕ) = (ab.1.1 : ℕ) then (X ^ (ab.1.2 : ℕ) : F[X]) else 0).coeff
          (ab₀.1.1 : ℕ) = 0 := by
        split_ifs with hba
        · rw [coeff_X_pow, ite_eq_right_iff]; exact fun _ ↦ absurd (Fin.ext (by omega)) hdiag
        · simp
      rw [hsecond, add_zero]
      by_cases hb : (ab₀.1.2 : ℕ) = (ab.1.2 : ℕ)
      · simp only [hb, ↓reduceIte, coeff_X_pow]
        by_cases ha : (ab₀.1.1 : ℕ) = (ab.1.1 : ℕ)
        · simp [ha, show ab = ab₀ from Subtype.ext (Prod.ext (Fin.ext ha).symm (Fin.ext hb).symm)]
        · simp [ha, show ab ≠ ab₀ from fun h ↦ ha (by rw [← h])]
      · simp [hb, show ab ≠ ab₀ from fun h ↦ hb (by rw [← h])]
  simp_rw [hterm]; simp
private lemma eq_zero_of_initialSymBivarMatrix_mulVec_eq_zero (hn : 2 ≤ n)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) {c : SymExpPair n → F}
    (hc : initialSymBivarMatrix hn ζ *ᵥ c = 0) : c = 0 := by
  classical
  let d := (n - 1) / 2
  let xVec : Fin d → Fin n := fun r ↦ ⟨n - 2 - 2 * r.val, by have := r.isLt; omega⟩
  let yVec : Fin d → Fin n := fun l ↦ ⟨n - 1 - 2 * l.val, by have := l.isLt; omega⟩
  have hx_inj : Function.Injective xVec := fun r₁ r₂ h ↦ by
    have hv := congr_arg Fin.val h; dsimp [xVec] at hv; have := r₁.isLt; have := r₂.isLt; ext; omega
  have hy_inj : Function.Injective yVec := fun l₁ l₂ h ↦ by
    have hv := congr_arg Fin.val h; dsimp [yVec] at hv; have := l₁.isLt; have := l₂.isLt; ext; omega
  have hxy_ne : ∀ r l : Fin d, xVec r ≠ yVec l := fun r l h ↦ by
    have hv := congr_arg Fin.val h; dsimp [xVec, yVec] at hv; have := r.isLt; have := l.isLt; omega
  have hvanish_init : ∀ (r l : Fin d), l ≤ r → symPolyEval c (ζ (xVec r)) (ζ (yVec l)) = 0 := by
    intro r l hlr; let ab : SymExpPair n := ⟨(l, r), hlr⟩
    let k : Fin (initialTriangulation n).card := symExpPairEquivInitialFin hn ab
    have hk_val : (triangulationEnum (initialTriangulation n) k).1 =
        simplexOmitting hn (xVec r) (yVec l) (hxy_ne r l) :=
      congr_arg Subtype.val ((triangulationEnum (initialTriangulation n)).apply_symm_apply
        (symExpPairEquivInitial hn ab))
    have hck := congr_fun hc k
    simp only [Matrix.mulVec, dotProduct, initialSymBivarMatrix_apply, Pi.zero_apply, hk_val] at hck
    exact (Finset.sum_congr rfl fun pq _ ↦ by
      rw [mul_comm, simplexSymBivar_simplexOmitting]).symm.trans hck
  have hslice_zero_aux : ∀ (t : ℕ) (r : Fin d), d - 1 - r.val = t →
      symSlicePoly c (ζ (xVec r)) = 0 := by
    intro t; induction t using Nat.strongRecOn with
    | ind t ih =>
      intro r hr_eq
      let S₁ : Finset (Fin n) := (Finset.univ.filter fun l : Fin d ↦ l ≤ r).image yVec
      let S₂ : Finset (Fin n) := (Finset.univ.filter fun m : Fin d ↦ ¬ m ≤ r).image xVec
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ hz₁ hz₂ ↦ by
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨m, _, heq⟩ := Finset.mem_image.mp hz₂; exact hxy_ne m l heq
      have hcard : (S₁ ∪ S₂).card = d := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hy_inj,
          Finset.card_image_of_injective _ hx_inj, Finset.card_filter_add_card_filter_not,
          Finset.card_univ, Fintype.card_fin]
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (S₁ ∪ S₂) hζ.injOn
        (hcard.symm ▸ degree_symSlicePoly_lt c _) fun z hz ↦ ?_
      rcases Finset.mem_union.mp hz with hz₁ | hz₂
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz₁
        rw [eval_symSlicePoly]; exact hvanish_init r l (Finset.mem_filter.mp hl).2
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz₂
        have hrm : r.val < m.val := not_le.mp (Finset.mem_filter.mp hm).2
        rw [eval_symSlicePoly, symPolyEval_comm, ← eval_symSlicePoly,
          ih (d - 1 - m.val) (by have := m.isLt; omega) m rfl, eval_zero]
  have hcoeff_zero : ∀ b : Fin d, symCoeffPoly c b = 0 := fun b ↦ by
    let X_set : Finset (Fin n) := Finset.univ.image xVec
    have hX_card : X_set.card = d := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero X_set hζ.injOn
      (hX_card.symm ▸ degree_symCoeffPoly_lt c b) fun z hz ↦ ?_
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
    rw [eval_symCoeffPoly, hslice_zero_aux (d - 1 - r.val) r rfl, coeff_zero]
  ext ab; rw [Pi.zero_apply, ← coeff_symCoeffPoly c ab, hcoeff_zero ab.1.2, coeff_zero]
/-- For `2 ≤ n` and injective `ζ : Fin n → F`, the square matrix of symmetric bivariate monomial
invariants on `initialTriangulation n` has unit determinant. -/
theorem isUnit_det_initialTriangulation_simplexSymBivar (hn : 2 ≤ n) {ζ : Fin n → F}
    (hζ : Function.Injective ζ) :
    IsUnit ((initialSymBivarMatrix hn ζ).submatrix (symExpPairEquivInitialFin hn) id).det := by
  classical
  let N := (initialSymBivarMatrix hn ζ).submatrix (symExpPairEquivInitialFin hn) id
  refine IsUnit.mk0 N.det fun hdet ↦ ?_
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine hv_ne (eq_zero_of_initialSymBivarMatrix_mulVec_eq_zero hn hζ ?_)
  ext k; simpa [N, Matrix.mulVec, dotProduct] using
    congr_fun hv0 ((symExpPairEquivInitialFin hn).symm k)
/-- For `2 ≤ n` and injective `ζ : Fin n → F`, the rows of `initialSymBivarMatrix hn ζ` are
`F`-linearly independent. -/
theorem linearIndependent_triangulationEnum_initialTriangulation_simplexSymBivar (hn : 2 ≤ n)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) :
    LinearIndependent F (fun k : Fin (initialTriangulation n).card ↦
      simplexSymBivar hn (triangulationEnum (initialTriangulation n) k).1 ζ) := by
  classical
  exact (linearIndependent_equiv (symExpPairEquivInitialFin hn)
    (f := fun k : Fin (initialTriangulation n).card ↦
      simplexSymBivar hn (triangulationEnum (initialTriangulation n) k).1 ζ)).mp
    (Matrix.linearIndependent_rows_of_det_ne_zero
      (isUnit_det_initialTriangulation_simplexSymBivar hn hζ).ne_zero)
/-- For `2 ≤ n` and injective `ζ : Fin n → F`, `simplexSymBivar hn s.1 ζ` indexed by
`s : initialTriangulation n` are `F`-linearly independent. -/
theorem linearIndependent_initialTriangulation_simplexSymBivar (hn : 2 ≤ n) {ζ : Fin n → F}
    (hζ : Function.Injective ζ) :
    LinearIndependent F (fun s : initialTriangulation n ↦ simplexSymBivar hn s.1 ζ) :=
  (linearIndependent_equiv (triangulationEnum (initialTriangulation n))
    (f := fun s : initialTriangulation n ↦ simplexSymBivar hn s.1 ζ)).mp
    (linearIndependent_triangulationEnum_initialTriangulation_simplexSymBivar hn hζ)
/-- Unconditional right-cancellation by `initialSymBivarMatrix hn ζ` (`2 ≤ n`, injective `ζ`). -/
theorem eq_of_mul_initialSymBivarMatrix_eq {ι : Type*} (hn : 2 ≤ n) {ζ : Fin n → F}
    (hζ : Function.Injective ζ) {A B : Matrix ι (Fin (initialTriangulation n).card) F}
    (hAB : A * initialSymBivarMatrix hn ζ = B * initialSymBivarMatrix hn ζ) : A = B := by
  classical
  let e := symExpPairEquivInitialFin hn; let N := (initialSymBivarMatrix hn ζ).submatrix e id
  have hdet : N.det ≠ 0 := (isUnit_det_initialTriangulation_simplexSymBivar hn hζ).ne_zero
  ext r k; by_contra hne; let v : SymExpPair n → F := fun ab ↦ A r (e ab) - B r (e ab)
  have hv_ne : v ≠ 0 := fun hv ↦ hne (sub_eq_zero.mp (by simpa [v] using congr_fun hv (e.symm k)))
  have hv0 : v ᵥ* N = 0 := by
    ext pq; have hr := congr_fun (congr_fun hAB r) pq; simp only [Matrix.mul_apply] at hr
    simp only [Matrix.vecMul, dotProduct, v, N, Matrix.submatrix_apply, id_eq, Pi.zero_apply,
      sub_mul, Finset.sum_sub_distrib]
    rw [e.sum_comp (fun j ↦ A r j * initialSymBivarMatrix hn ζ j pq),
      e.sum_comp (fun j ↦ B r j * initialSymBivarMatrix hn ζ j pq), hr, sub_self]
  exact hdet (Matrix.exists_vecMul_eq_zero_iff.mp ⟨v, hv_ne, hv0⟩)
end SymBivarField
/-! ### 3. The main polygon theorem and odd/even/formal-variable specializations -/
/-- Left-hand extended Pachner matrix product in the `n`-gon equation (`5 ≤ n`), cast along
`applyMoves_lhsMoves hn` from `initialTriangulation n` to `finalTriangulation n`. -/
noncomputable def lhsPolygonMatrix {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F] (ζ : Fin n → F) :
    Matrix (Fin (finalTriangulation n).card) (Fin (initialTriangulation n).card) F :=
  (extendedMoveSeqMatrix (by omega) (lhsMoves n) (initialTriangulation n) ζ).submatrix
    (finCongr (congr_arg Finset.card (applyMoves_lhsMoves hn)).symm) id
theorem lhsPolygonMatrix_def {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F] (ζ : Fin n → F) :
    lhsPolygonMatrix hn ζ = (extendedMoveSeqMatrix (by omega) (lhsMoves n)
      (initialTriangulation n) ζ).submatrix
        (finCongr (congr_arg Finset.card (applyMoves_lhsMoves hn)).symm) id := rfl
@[simp, grind =] theorem lhsPolygonMatrix_apply {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F]
    (ζ : Fin n → F) (r : Fin (finalTriangulation n).card) (c : Fin (initialTriangulation n).card) :
    lhsPolygonMatrix hn ζ r c = extendedMoveSeqMatrix (by omega) (lhsMoves n)
      (initialTriangulation n) ζ
        (finCongr (congr_arg Finset.card (applyMoves_lhsMoves hn)).symm r) c := rfl
/-- Right-hand extended Pachner matrix product in the `n`-gon equation (`5 ≤ n`). -/
noncomputable def rhsPolygonMatrix {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F] (ζ : Fin n → F) :
    Matrix (Fin (finalTriangulation n).card) (Fin (initialTriangulation n).card) F :=
  (extendedMoveSeqMatrix (by omega) (rhsMoves n) (initialTriangulation n) ζ).submatrix
    (finCongr (congr_arg Finset.card (applyMoves_rhsMoves hn)).symm) id
theorem rhsPolygonMatrix_def {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F] (ζ : Fin n → F) :
    rhsPolygonMatrix hn ζ = (extendedMoveSeqMatrix (by omega) (rhsMoves n)
      (initialTriangulation n) ζ).submatrix
        (finCongr (congr_arg Finset.card (applyMoves_rhsMoves hn)).symm) id := rfl
@[simp, grind =] theorem rhsPolygonMatrix_apply {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F]
    (ζ : Fin n → F) (r : Fin (finalTriangulation n).card) (c : Fin (initialTriangulation n).card) :
    rhsPolygonMatrix hn ζ r c = extendedMoveSeqMatrix (by omega) (rhsMoves n)
      (initialTriangulation n) ζ
        (finCongr (congr_arg Finset.card (applyMoves_rhsMoves hn)).symm r) c := rfl
/-- `lhsPolygonMatrix hn ζ` maps the initial `simplexVector` matrix to the final one. -/
theorem lhsPolygonMatrix_mul_simplexVector {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F]
    {ζ : Fin n → F} (hζ : Function.Injective ζ) : lhsPolygonMatrix hn ζ *
      Matrix.of (fun c x ↦ simplexVector (triangulationEnum (initialTriangulation n) c).1 ζ x) =
      Matrix.of (fun r x ↦ simplexVector (triangulationEnum (finalTriangulation n) r).1 ζ x) := by
  rw [lhsPolygonMatrix_def, submatrix_id_mul,
    extendedMoveSeqMatrix_mul_simplexVector hn (areApplicable_lhsMoves hn) hζ]
  ext r x; simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply,
    val_triangulationEnum_congr (applyMoves_lhsMoves hn) r]
/-- `rhsPolygonMatrix hn ζ` maps the initial `simplexVector` matrix to the final one. -/
theorem rhsPolygonMatrix_mul_simplexVector {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F]
    {ζ : Fin n → F} (hζ : Function.Injective ζ) : rhsPolygonMatrix hn ζ *
      Matrix.of (fun c x ↦ simplexVector (triangulationEnum (initialTriangulation n) c).1 ζ x) =
      Matrix.of (fun r x ↦ simplexVector (triangulationEnum (finalTriangulation n) r).1 ζ x) := by
  rw [rhsPolygonMatrix_def, submatrix_id_mul,
    extendedMoveSeqMatrix_mul_simplexVector hn (areApplicable_rhsMoves hn) hζ]
  ext r x; simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply,
    val_triangulationEnum_congr (applyMoves_rhsMoves hn) r]
/-- Both `lhsPolygonMatrix` and `rhsPolygonMatrix` act identically on initial `simplexVector`s. -/
theorem lhsPolygonMatrix_mul_simplexVector_eq_rhsPolygonMatrix {n : ℕ} (hn : 5 ≤ n) {F : Type*}
    [Field F] {ζ : Fin n → F} (hζ : Function.Injective ζ) : lhsPolygonMatrix hn ζ *
      Matrix.of (fun c x ↦ simplexVector (triangulationEnum (initialTriangulation n) c).1 ζ x) =
      rhsPolygonMatrix hn ζ *
        Matrix.of (fun c x ↦
          simplexVector (triangulationEnum (initialTriangulation n) c).1 ζ x) := by
  rw [lhsPolygonMatrix_mul_simplexVector hn hζ, rhsPolygonMatrix_mul_simplexVector hn hζ]
/-- `lhsPolygonMatrix hn ζ` maps `initialSymBivarMatrix` to the final `simplexSymBivar` matrix. -/
theorem lhsPolygonMatrix_mul_initialSymBivarMatrix {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F]
    {ζ : Fin n → F} (hζ : Function.Injective ζ) :
    lhsPolygonMatrix hn ζ * initialSymBivarMatrix (by omega) ζ = Matrix.of fun r ab ↦
      simplexSymBivar (by omega) (triangulationEnum (finalTriangulation n) r).1 ζ ab := by
  rw [lhsPolygonMatrix_def, submatrix_id_mul,
    extendedMoveSeqMatrix_mul_initialSymBivarMatrix (by omega) (areApplicable_lhsMoves hn) hζ]
  ext r ab; simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply,
    val_triangulationEnum_congr (applyMoves_lhsMoves hn) r]
/-- `rhsPolygonMatrix hn ζ` maps `initialSymBivarMatrix` to the final `simplexSymBivar` matrix. -/
theorem rhsPolygonMatrix_mul_initialSymBivarMatrix {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F]
    {ζ : Fin n → F} (hζ : Function.Injective ζ) :
    rhsPolygonMatrix hn ζ * initialSymBivarMatrix (by omega) ζ = Matrix.of fun r ab ↦
      simplexSymBivar (by omega) (triangulationEnum (finalTriangulation n) r).1 ζ ab := by
  rw [rhsPolygonMatrix_def, submatrix_id_mul,
    extendedMoveSeqMatrix_mul_initialSymBivarMatrix (by omega) (areApplicable_rhsMoves hn) hζ]
  ext r ab; simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply,
    val_triangulationEnum_congr (applyMoves_rhsMoves hn) r]
/-- **Main `n`-gon theorem**: for every `5 ≤ n`, arbitrary field `F` (including characteristic
zero), and injective vertex parameters `ζ : Fin n → F`,
`lhsPolygonMatrix hn ζ = rhsPolygonMatrix hn ζ`. -/
theorem polygon_equation_main {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F]
    (ζ : Fin n → F) (hζ : Function.Injective ζ) : lhsPolygonMatrix hn ζ = rhsPolygonMatrix hn ζ :=
  eq_of_mul_initialSymBivarMatrix_eq (by omega) hζ
    ((lhsPolygonMatrix_mul_initialSymBivarMatrix hn hζ).trans
      (rhsPolygonMatrix_mul_initialSymBivarMatrix hn hζ).symm)
/-- Direct `extendedMoveSeqMatrix` formulation of the `n`-gon equation (`5 ≤ n`). -/
theorem extendedMoveSeqMatrix_lhsMoves_eq_rhsMoves {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F]
    (ζ : Fin n → F) (hζ : Function.Injective ζ) :
    extendedMoveSeqMatrix (by omega) (lhsMoves n) (initialTriangulation n) ζ =
      (extendedMoveSeqMatrix (by omega) (rhsMoves n) (initialTriangulation n) ζ).submatrix
        (finCongr (congr_arg Finset.card (applyMoves_lhsMoves_eq_rhsMoves hn))) id := by
  ext r c; have h := congr_fun (congr_fun (polygon_equation_main hn ζ hζ)
    (finCongr (congr_arg Finset.card (applyMoves_lhsMoves hn)) r)) c
  rw [lhsPolygonMatrix_apply, rhsPolygonMatrix_apply] at h; rw [Matrix.submatrix_apply, id_eq]
  exact (congr_arg (extendedMoveSeqMatrix (by omega) (lhsMoves n) (initialTriangulation n) ζ · c)
    (Fin.ext rfl)).trans (h.trans (congr_arg (extendedMoveSeqMatrix (by omega) (rhsMoves n)
      (initialTriangulation n) ζ · c) (Fin.ext rfl)))
/-- Formal-variable rational-function specialization of the `n`-gon equation (`5 ≤ n`) over `F₀`. -/
theorem polygon_equation_genericZeta {n : ℕ} (hn : 5 ≤ n) (F₀ : Type*) [Field F₀] :
    lhsPolygonMatrix hn (genericZeta F₀ n) = rhsPolygonMatrix hn (genericZeta F₀ n) :=
  polygon_equation_main hn (genericZeta F₀ n) (genericZeta_injective F₀ n)
/-- For odd `n ≥ 5`, `(finalTriangulation n).card = ((n - 1) / 2) * ((n + 1) / 2) / 2`. -/
theorem card_finalTriangulation_odd {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    (finalTriangulation n).card = ((n - 1) / 2) * ((n + 1) / 2) / 2 := by
  rw [card_finalTriangulation (by omega), show n / 2 = (n - 1) / 2 by omega,
    show (n - 1) / 2 + 1 = (n + 1) / 2 by omega]
/-- For odd `n ≥ 5`, `(initialTriangulation n).card = ((n - 1) / 2) * ((n + 1) / 2) / 2`. -/
theorem card_initialTriangulation_odd {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    (initialTriangulation n).card = ((n - 1) / 2) * ((n + 1) / 2) / 2 := by
  rw [card_initialTriangulation (by omega), show (n - 1) / 2 + 1 = (n + 1) / 2 by omega]
/-- Left-hand square `(((n - 1) / 2) * ((n + 1) / 2) / 2)` polygon matrix for odd `n ≥ 5`. -/
noncomputable def lhsOddPolygonMatrix {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) {F : Type*} [Field F]
    (ζ : Fin n → F) : Matrix (Fin (((n - 1) / 2) * ((n + 1) / 2) / 2))
      (Fin (((n - 1) / 2) * ((n + 1) / 2) / 2)) F :=
  (lhsPolygonMatrix hn ζ).submatrix (finCongr (card_finalTriangulation_odd hn hodd).symm)
    (finCongr (card_initialTriangulation_odd hn hodd).symm)
theorem lhsOddPolygonMatrix_def {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) {F : Type*} [Field F]
    (ζ : Fin n → F) : lhsOddPolygonMatrix hn hodd ζ =
      (lhsPolygonMatrix hn ζ).submatrix (finCongr (card_finalTriangulation_odd hn hodd).symm)
        (finCongr (card_initialTriangulation_odd hn hodd).symm) := rfl
@[simp, grind =] theorem lhsOddPolygonMatrix_apply {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    {F : Type*} [Field F] (ζ : Fin n → F) (r c : Fin (((n - 1) / 2) * ((n + 1) / 2) / 2)) :
    lhsOddPolygonMatrix hn hodd ζ r c =
      lhsPolygonMatrix hn ζ (finCongr (card_finalTriangulation_odd hn hodd).symm r)
        (finCongr (card_initialTriangulation_odd hn hodd).symm c) := rfl
/-- Right-hand square `(((n - 1) / 2) * ((n + 1) / 2) / 2)` polygon matrix for odd `n ≥ 5`. -/
noncomputable def rhsOddPolygonMatrix {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) {F : Type*} [Field F]
    (ζ : Fin n → F) : Matrix (Fin (((n - 1) / 2) * ((n + 1) / 2) / 2))
      (Fin (((n - 1) / 2) * ((n + 1) / 2) / 2)) F :=
  (rhsPolygonMatrix hn ζ).submatrix (finCongr (card_finalTriangulation_odd hn hodd).symm)
    (finCongr (card_initialTriangulation_odd hn hodd).symm)
theorem rhsOddPolygonMatrix_def {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) {F : Type*} [Field F]
    (ζ : Fin n → F) : rhsOddPolygonMatrix hn hodd ζ =
      (rhsPolygonMatrix hn ζ).submatrix (finCongr (card_finalTriangulation_odd hn hodd).symm)
        (finCongr (card_initialTriangulation_odd hn hodd).symm) := rfl
@[simp, grind =] theorem rhsOddPolygonMatrix_apply {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    {F : Type*} [Field F] (ζ : Fin n → F) (r c : Fin (((n - 1) / 2) * ((n + 1) / 2) / 2)) :
    rhsOddPolygonMatrix hn hodd ζ r c =
      rhsPolygonMatrix hn ζ (finCongr (card_finalTriangulation_odd hn hodd).symm r)
        (finCongr (card_initialTriangulation_odd hn hodd).symm c) := rfl
/-- Explicit odd-`n` specialization of the `n`-gon equation (`5 ≤ n`, `n % 2 = 1`). -/
theorem polygon_equation_odd {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) {F : Type*} [Field F]
    (ζ : Fin n → F) (hζ : Function.Injective ζ) :
    lhsOddPolygonMatrix hn hodd ζ = rhsOddPolygonMatrix hn hodd ζ := by
  rw [lhsOddPolygonMatrix_def, rhsOddPolygonMatrix_def, polygon_equation_main hn ζ hζ]
/-- For even `n ≥ 5`, `(initialTriangulation n).card = (n / 2 - 1) * (n / 2) / 2`. -/
theorem card_initialTriangulation_even {n : ℕ} (hn : 5 ≤ n) (heven : n % 2 = 0) :
    (initialTriangulation n).card = (n / 2 - 1) * (n / 2) / 2 := by
  rw [card_initialTriangulation (by omega), show (n - 1) / 2 = n / 2 - 1 by omega,
    show n / 2 - 1 + 1 = n / 2 by omega]
/-- Left-hand `((n / 2) * (n / 2 + 1) / 2) × ((n / 2 - 1) * (n / 2) / 2)` matrix (even `n`). -/
noncomputable def lhsEvenPolygonMatrix {n : ℕ} (hn : 5 ≤ n) (heven : n % 2 = 0) {F : Type*}
    [Field F] (ζ : Fin n → F) :
    Matrix (Fin ((n / 2) * (n / 2 + 1) / 2)) (Fin ((n / 2 - 1) * (n / 2) / 2)) F :=
  (lhsPolygonMatrix hn ζ).submatrix (finCongr (card_finalTriangulation (by omega)).symm)
    (finCongr (card_initialTriangulation_even hn heven).symm)
theorem lhsEvenPolygonMatrix_def {n : ℕ} (hn : 5 ≤ n) (heven : n % 2 = 0) {F : Type*} [Field F]
    (ζ : Fin n → F) : lhsEvenPolygonMatrix hn heven ζ =
      (lhsPolygonMatrix hn ζ).submatrix (finCongr (card_finalTriangulation (by omega)).symm)
        (finCongr (card_initialTriangulation_even hn heven).symm) := rfl
@[simp, grind =] theorem lhsEvenPolygonMatrix_apply {n : ℕ} (hn : 5 ≤ n) (heven : n % 2 = 0)
    {F : Type*} [Field F] (ζ : Fin n → F) (r : Fin ((n / 2) * (n / 2 + 1) / 2))
    (c : Fin ((n / 2 - 1) * (n / 2) / 2)) : lhsEvenPolygonMatrix hn heven ζ r c =
      lhsPolygonMatrix hn ζ (finCongr (card_finalTriangulation (by omega)).symm r)
        (finCongr (card_initialTriangulation_even hn heven).symm c) := rfl
/-- Right-hand `((n / 2) * (n / 2 + 1) / 2) × ((n / 2 - 1) * (n / 2) / 2)` matrix (even `n`). -/
noncomputable def rhsEvenPolygonMatrix {n : ℕ} (hn : 5 ≤ n) (heven : n % 2 = 0) {F : Type*}
    [Field F] (ζ : Fin n → F) :
    Matrix (Fin ((n / 2) * (n / 2 + 1) / 2)) (Fin ((n / 2 - 1) * (n / 2) / 2)) F :=
  (rhsPolygonMatrix hn ζ).submatrix (finCongr (card_finalTriangulation (by omega)).symm)
    (finCongr (card_initialTriangulation_even hn heven).symm)
theorem rhsEvenPolygonMatrix_def {n : ℕ} (hn : 5 ≤ n) (heven : n % 2 = 0) {F : Type*} [Field F]
    (ζ : Fin n → F) : rhsEvenPolygonMatrix hn heven ζ =
      (rhsPolygonMatrix hn ζ).submatrix (finCongr (card_finalTriangulation (by omega)).symm)
        (finCongr (card_initialTriangulation_even hn heven).symm) := rfl
@[simp, grind =] theorem rhsEvenPolygonMatrix_apply {n : ℕ} (hn : 5 ≤ n) (heven : n % 2 = 0)
    {F : Type*} [Field F] (ζ : Fin n → F) (r : Fin ((n / 2) * (n / 2 + 1) / 2))
    (c : Fin ((n / 2 - 1) * (n / 2) / 2)) : rhsEvenPolygonMatrix hn heven ζ r c =
      rhsPolygonMatrix hn ζ (finCongr (card_finalTriangulation (by omega)).symm r)
        (finCongr (card_initialTriangulation_even hn heven).symm c) := rfl
/-- Explicit even-`n` specialization of the `n`-gon equation (`5 ≤ n`, `n % 2 = 0`). -/
theorem polygon_equation_even {n : ℕ} (hn : 5 ≤ n) (heven : n % 2 = 0) {F : Type*} [Field F]
    (ζ : Fin n → F) (hζ : Function.Injective ζ) :
    lhsEvenPolygonMatrix hn heven ζ = rhsEvenPolygonMatrix hn heven ζ := by
  rw [lhsEvenPolygonMatrix_def, rhsEvenPolygonMatrix_def, polygon_equation_main hn ζ hζ]
/-! ### 4. Row sums and intended-domain non-vacuity witnesses -/
/-- Every row of `lhsPolygonMatrix hn ζ` sums to `1` (`5 ≤ n`, injective `ζ`). -/
theorem row_sum_lhsPolygonMatrix {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F] {ζ : Fin n → F}
    (hζ : Function.Injective ζ) (r : Fin (finalTriangulation n).card) :
    ∑ c : Fin (initialTriangulation n).card, lhsPolygonMatrix hn ζ r c = 1 :=
  row_sum_extendedMoveSeqMatrix (by omega) (areApplicable_lhsMoves hn) hζ _
/-- Every row of `rhsPolygonMatrix hn ζ` sums to `1` (`5 ≤ n`, injective `ζ`). -/
theorem row_sum_rhsPolygonMatrix {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F] {ζ : Fin n → F}
    (hζ : Function.Injective ζ) (r : Fin (finalTriangulation n).card) :
    ∑ c : Fin (initialTriangulation n).card, rhsPolygonMatrix hn ζ r c = 1 :=
  row_sum_extendedMoveSeqMatrix (by omega) (areApplicable_rhsMoves hn) hζ _
/-- Every row of `lhsOddPolygonMatrix hn hodd ζ` sums to `1` (`5 ≤ n`, `n % 2 = 1`). -/
theorem row_sum_lhsOddPolygonMatrix {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) {F : Type*} [Field F]
    {ζ : Fin n → F} (hζ : Function.Injective ζ) (r : Fin (((n - 1) / 2) * ((n + 1) / 2) / 2)) :
    ∑ c, lhsOddPolygonMatrix hn hodd ζ r c = 1 := by
  simp_rw [lhsOddPolygonMatrix_apply]
  exact (Equiv.sum_comp (finCongr (card_initialTriangulation_odd hn hodd).symm) _).trans
    (row_sum_lhsPolygonMatrix hn hζ _)
/-- Every row of `lhsEvenPolygonMatrix hn heven ζ` sums to `1` (`5 ≤ n`, `n % 2 = 0`). -/
theorem row_sum_lhsEvenPolygonMatrix {n : ℕ} (hn : 5 ≤ n) (heven : n % 2 = 0) {F : Type*} [Field F]
    {ζ : Fin n → F} (hζ : Function.Injective ζ) (r : Fin ((n / 2) * (n / 2 + 1) / 2)) :
    ∑ c, lhsEvenPolygonMatrix hn heven ζ r c = 1 := by
  simp_rw [lhsEvenPolygonMatrix_apply]
  exact (Equiv.sum_comp (finCongr (card_initialTriangulation_even hn heven).symm) _).trans
    (row_sum_lhsPolygonMatrix hn hζ _)
private lemma card_finalTriangulation_pos {n : ℕ} (hn : 5 ≤ n) :
    0 < (finalTriangulation n).card := by
  rw [card_finalTriangulation (by omega)]
  have hm : 2 ≤ n / 2 := by omega
  have : 6 ≤ (n / 2) * (n / 2 + 1) := by nlinarith
  omega
private lemma ne_zero_of_row_sum_eq_one {m k R : Type*} [Fintype k] [Semiring R] [Nontrivial R]
    {M : Matrix m k R} (r : m) (h : ∑ c, M r c = 1) : M ≠ 0 := fun hz ↦ by simp [hz] at h
/-- For every `5 ≤ n` and injective `ζ : Fin n → F`, `lhsPolygonMatrix hn ζ` is nonzero. -/
theorem lhsPolygonMatrix_ne_zero {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F] {ζ : Fin n → F}
    (hζ : Function.Injective ζ) : lhsPolygonMatrix hn ζ ≠ 0 :=
  ne_zero_of_row_sum_eq_one ⟨0, card_finalTriangulation_pos hn⟩ (row_sum_lhsPolygonMatrix hn hζ _)
/-- For every `5 ≤ n` and injective `ζ : Fin n → F`, `rhsPolygonMatrix hn ζ` is nonzero. -/
theorem rhsPolygonMatrix_ne_zero {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F] {ζ : Fin n → F}
    (hζ : Function.Injective ζ) : rhsPolygonMatrix hn ζ ≠ 0 :=
  polygon_equation_main hn ζ hζ ▸ lhsPolygonMatrix_ne_zero hn hζ
/-- For odd `n ≥ 5` and injective `ζ : Fin n → F`, `lhsOddPolygonMatrix hn hodd ζ ≠ 0`. -/
theorem lhsOddPolygonMatrix_ne_zero {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) {F : Type*} [Field F]
    {ζ : Fin n → F} (hζ : Function.Injective ζ) : lhsOddPolygonMatrix hn hodd ζ ≠ 0 :=
  ne_zero_of_row_sum_eq_one
    ⟨0, card_finalTriangulation_odd hn hodd ▸ card_finalTriangulation_pos hn⟩
    (row_sum_lhsOddPolygonMatrix hn hodd hζ _)
/-- For even `n ≥ 5` and injective `ζ : Fin n → F`, `lhsEvenPolygonMatrix hn heven ζ ≠ 0`. -/
theorem lhsEvenPolygonMatrix_ne_zero {n : ℕ} (hn : 5 ≤ n) (heven : n % 2 = 0) {F : Type*} [Field F]
    {ζ : Fin n → F} (hζ : Function.Injective ζ) : lhsEvenPolygonMatrix hn heven ζ ≠ 0 :=
  have hn2 : 2 ≤ n := by omega
  ne_zero_of_row_sum_eq_one ⟨0, card_finalTriangulation hn2 ▸ card_finalTriangulation_pos hn⟩
    (row_sum_lhsEvenPolygonMatrix hn heven hζ _)
private lemma exists_initial_add_eq_of_lhsOddPolygonMatrix_eq_one {n : ℕ} (hn : 5 ≤ n)
    (hodd : n % 2 = 1) {F : Type*} [Field F] {ζ : Fin n → F} (hζ : Function.Injective ζ)
    (hone : lhsOddPolygonMatrix hn hodd ζ = 1) :
    ∃ u v : Fin n, 1 ≤ (u : ℕ) ∧ u < v ∧ ζ v + ζ u = ζ ⟨1, by omega⟩ + ζ ⟨0, by omega⟩ := by
  have hn2 : 2 ≤ n := by omega
  let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩
  have hlt01 : v0 < v1 := Fin.lt_def.mpr Nat.zero_lt_one
  have hs_fin : simplexOmitting hn2 v0 v1 hlt01.ne ∈ finalTriangulation n :=
    (simplexOmitting_mem_finalTriangulation_iff hn2 hlt01).mpr (.inl ⟨rfl, rfl⟩)
  let r_fin : Fin (finalTriangulation n).card :=
    (triangulationEnum (finalTriangulation n)).symm ⟨simplexOmitting hn2 v0 v1 hlt01.ne, hs_fin⟩
  let r_sq := finCongr (card_finalTriangulation_odd hn hodd) r_fin
  let c_init := finCongr (card_initialTriangulation_odd hn hodd).symm r_sq
  let ab : SymExpPair n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.le_def.mpr (Nat.zero_le 1)⟩
  have hmul := congr_fun (congr_fun (lhsPolygonMatrix_mul_initialSymBivarMatrix hn hζ) r_fin) ab
  rw [Matrix.mul_apply, Matrix.of_apply] at hmul
  have hentry : ∀ c : Fin (initialTriangulation n).card,
      lhsPolygonMatrix hn ζ r_fin c = if c = c_init then 1 else 0 := fun c ↦ by
    let c_sq := finCongr (card_initialTriangulation_odd hn hodd) c
    have hrc := congr_fun (congr_fun hone r_sq) c_sq
    rw [lhsOddPolygonMatrix_apply, show finCongr _ r_sq = r_fin from Fin.ext rfl,
      show finCongr _ c_sq = c from Fin.ext rfl, Matrix.one_apply] at hrc
    rw [hrc]; simp [show (r_sq = c_sq) ↔ c = c_init from
      ⟨fun h ↦ Fin.ext (congr_arg Fin.val h).symm, fun h ↦ Fin.ext (congr_arg Fin.val h).symm⟩]
  simp_rw [hentry, initialSymBivarMatrix_apply] at hmul
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hmul
  have hr_val : (triangulationEnum (finalTriangulation n) r_fin).1 =
      simplexOmitting hn2 v0 v1 hlt01.ne :=
    congr_arg Subtype.val ((triangulationEnum (finalTriangulation n)).apply_symm_apply _)
  obtain ⟨u, v, _, hs_init, huv, hu1, _, _⟩ :=
    (mem_initialTriangulation_iff hn2).mp (triangulationEnum (initialTriangulation n) c_init).2
  rw [hr_val, hs_init, simplexSymBivar_simplexOmitting, simplexSymBivar_simplexOmitting] at hmul
  have hne01 : ab.1.1 ≠ ab.1.2 := Fin.ne_of_val_ne Nat.zero_ne_one
  simp only [hne01, ↓reduceIte, ab, pow_zero, pow_one, one_mul, mul_one] at hmul
  exact ⟨u, v, hu1, huv, hmul⟩
/-- Over any strictly ordered field `F`, `lhsOddPolygonMatrix hn hodd ζ ≠ 1` whenever `ζ` is
strictly monotone (`5 ≤ n`, `n % 2 = 1`). -/
theorem lhsOddPolygonMatrix_ne_one_of_strictMono {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {ζ : Fin n → F}
    (hζ : StrictMono ζ) : lhsOddPolygonMatrix hn hodd ζ ≠ 1 := fun hone ↦ by
  obtain ⟨u, v, hu1, huv, heq⟩ :=
    exists_initial_add_eq_of_lhsOddPolygonMatrix_eq_one hn hodd hζ.injective hone
  have hu0 : (⟨0, by omega⟩ : Fin n) < u := Fin.lt_def.mpr (by dsimp; omega)
  have hv1 : (⟨1, by omega⟩ : Fin n) < v :=
    Fin.lt_def.mpr (by have : u.val < v.val := huv; dsimp; omega)
  exact (add_lt_add (hζ hv1) (hζ hu0)).ne' heq
/-- Over `ℚ` at `ζ = fun i ↦ (i : ℚ)`, `lhsOddPolygonMatrix` is not `1` (`5 ≤ n`, `n % 2 = 1`). -/
theorem lhsOddPolygonMatrix_rat_ne_one {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    lhsOddPolygonMatrix hn hodd (fun i : Fin n ↦ (i : ℚ)) ≠ 1 :=
  lhsOddPolygonMatrix_ne_one_of_strictMono hn hodd fun _ _ h ↦ Nat.cast_lt.mpr h
/-- At `genericZeta F₀ n` over any field `F₀`, `lhsOddPolygonMatrix` is not `1` (`5 ≤ n`, odd). -/
theorem lhsOddPolygonMatrix_genericZeta_ne_one {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    (F₀ : Type*) [Field F₀] : lhsOddPolygonMatrix hn hodd (genericZeta F₀ n) ≠ 1 := fun hone ↦ by
  obtain ⟨u, v, hu1, huv, heq⟩ := exists_initial_add_eq_of_lhsOddPolygonMatrix_eq_one hn hodd
    (genericZeta_injective F₀ n) hone
  simp only [genericZeta_apply, ← map_add] at heq
  have hpoly := IsFractionRing.injective (MvPolynomial (Fin n) F₀)
    (FractionRing (MvPolynomial (Fin n) F₀)) heq
  have hev := congr_arg (MvPolynomial.eval (fun w : Fin n ↦ if (w : ℕ) = 0 then (1 : F₀) else 0))
    hpoly
  have hu0 : (u : ℕ) ≠ 0 := by omega
  have hv0 : (v : ℕ) ≠ 0 := by have : u.val < v.val := huv; omega
  simp [hu0, hv0] at hev
private lemma rat_cast_fin_injective (n : ℕ) : Function.Injective (fun i : Fin n ↦ (i : ℚ)) :=
  fun _ _ h ↦ Fin.ext (Nat.cast_injective h)
/-- Concrete intended-domain witness for the pentagon equation (`n = 5`) at `ζ i = (i : ℚ)`. -/
theorem lhsOddPolygonMatrix_five_rat_spec :
    let M : Matrix (Fin 3) (Fin 3) ℚ :=
      lhsOddPolygonMatrix (by decide) rfl (fun i : Fin 5 ↦ (i : ℚ))
    M = rhsOddPolygonMatrix (by decide) rfl (fun i : Fin 5 ↦ (i : ℚ)) ∧ M ≠ 0 ∧ M ≠ 1 ∧
      ∀ r, ∑ c, M r c = 1 :=
  have hζ := rat_cast_fin_injective 5
  ⟨polygon_equation_odd (by decide) rfl _ hζ, lhsOddPolygonMatrix_ne_zero (by decide) rfl hζ,
    lhsOddPolygonMatrix_rat_ne_one (by decide) rfl, row_sum_lhsOddPolygonMatrix (by decide) rfl hζ⟩
/-- Concrete intended-domain witness for the pentagon equation (`n = 5`) at `genericZeta ℚ 5`. -/
theorem lhsOddPolygonMatrix_five_genericZeta_spec :
    let M := lhsOddPolygonMatrix (by decide) rfl (genericZeta ℚ 5)
    M = rhsOddPolygonMatrix (by decide) rfl (genericZeta ℚ 5) ∧ M ≠ 0 ∧ M ≠ 1 ∧
      ∀ r : Fin 3, ∑ c : Fin 3, M r c = 1 :=
  have hζ := genericZeta_injective ℚ 5
  ⟨polygon_equation_odd (by decide) rfl _ hζ, lhsOddPolygonMatrix_ne_zero (by decide) rfl hζ,
    lhsOddPolygonMatrix_genericZeta_ne_one (by decide) rfl ℚ,
    row_sum_lhsOddPolygonMatrix (by decide) rfl hζ⟩
/-- Concrete intended-domain witness for the hexagon equation (`n = 6`) at `ζ i = (i : ℚ)`. -/
theorem lhsEvenPolygonMatrix_six_rat_spec :
    let M : Matrix (Fin 6) (Fin 3) ℚ :=
      lhsEvenPolygonMatrix (by decide) rfl (fun i : Fin 6 ↦ (i : ℚ))
    M = rhsEvenPolygonMatrix (by decide) rfl (fun i : Fin 6 ↦ (i : ℚ)) ∧ M ≠ 0 ∧
      ∀ r, ∑ c, M r c = 1 :=
  have hζ := rat_cast_fin_injective 6
  ⟨polygon_equation_even (by decide) rfl _ hζ, lhsEvenPolygonMatrix_ne_zero (by decide) rfl hζ,
    row_sum_lhsEvenPolygonMatrix (by decide) rfl hζ⟩
/-- Concrete intended-domain witness for the hexagon equation (`n = 6`) at `genericZeta ℚ 6`. -/
theorem lhsEvenPolygonMatrix_six_genericZeta_spec :
    let M := lhsEvenPolygonMatrix (by decide) rfl (genericZeta ℚ 6)
    M = rhsEvenPolygonMatrix (by decide) rfl (genericZeta ℚ 6) ∧ M ≠ 0 ∧
      ∀ r : Fin 6, ∑ c : Fin 3, M r c = 1 :=
  have hζ := genericZeta_injective ℚ 6
  ⟨polygon_equation_even (by decide) rfl _ hζ, lhsEvenPolygonMatrix_ne_zero (by decide) rfl hζ,
    row_sum_lhsEvenPolygonMatrix (by decide) rfl hζ⟩
/-- Concrete intended-domain witness for the heptagon equation (`n = 7`) at `ζ i = (i : ℚ)`. -/
theorem lhsOddPolygonMatrix_seven_rat_spec :
    let M : Matrix (Fin 6) (Fin 6) ℚ :=
      lhsOddPolygonMatrix (by decide) rfl (fun i : Fin 7 ↦ (i : ℚ))
    M = rhsOddPolygonMatrix (by decide) rfl (fun i : Fin 7 ↦ (i : ℚ)) ∧ M ≠ 0 ∧ M ≠ 1 ∧
      ∀ r, ∑ c, M r c = 1 :=
  have hζ := rat_cast_fin_injective 7
  ⟨polygon_equation_odd (by decide) rfl _ hζ, lhsOddPolygonMatrix_ne_zero (by decide) rfl hζ,
    lhsOddPolygonMatrix_rat_ne_one (by decide) rfl, row_sum_lhsOddPolygonMatrix (by decide) rfl hζ⟩
/-- Concrete intended-domain witness for the heptagon equation (`n = 7`) at `genericZeta ℚ 7`. -/
theorem lhsOddPolygonMatrix_seven_genericZeta_spec :
    let M := lhsOddPolygonMatrix (by decide) rfl (genericZeta ℚ 7)
    M = rhsOddPolygonMatrix (by decide) rfl (genericZeta ℚ 7) ∧ M ≠ 0 ∧ M ≠ 1 ∧
      ∀ r : Fin 6, ∑ c : Fin 6, M r c = 1 :=
  have hζ := genericZeta_injective ℚ 7
  ⟨polygon_equation_odd (by decide) rfl _ hζ, lhsOddPolygonMatrix_ne_zero (by decide) rfl hζ,
    lhsOddPolygonMatrix_genericZeta_ne_one (by decide) rfl ℚ,
    row_sum_lhsOddPolygonMatrix (by decide) rfl hζ⟩
/-- Concrete intended-domain witness for the octagon equation (`n = 8`) at `ζ i = (i : ℚ)`. -/
theorem lhsEvenPolygonMatrix_eight_rat_spec :
    let M : Matrix (Fin 10) (Fin 6) ℚ :=
      lhsEvenPolygonMatrix (by decide) rfl (fun i : Fin 8 ↦ (i : ℚ))
    M = rhsEvenPolygonMatrix (by decide) rfl (fun i : Fin 8 ↦ (i : ℚ)) ∧ M ≠ 0 ∧
      ∀ r, ∑ c, M r c = 1 :=
  have hζ := rat_cast_fin_injective 8
  ⟨polygon_equation_even (by decide) rfl _ hζ, lhsEvenPolygonMatrix_ne_zero (by decide) rfl hζ,
    row_sum_lhsEvenPolygonMatrix (by decide) rfl hζ⟩
/-- Concrete intended-domain witness for the octagon equation (`n = 8`) at `genericZeta ℚ 8`. -/
theorem lhsEvenPolygonMatrix_eight_genericZeta_spec :
    let M := lhsEvenPolygonMatrix (by decide) rfl (genericZeta ℚ 8)
    M = rhsEvenPolygonMatrix (by decide) rfl (genericZeta ℚ 8) ∧ M ≠ 0 ∧
      ∀ r : Fin 10, ∑ c : Fin 6, M r c = 1 :=
  have hζ := genericZeta_injective ℚ 8
  ⟨polygon_equation_even (by decide) rfl _ hζ, lhsEvenPolygonMatrix_ne_zero (by decide) rfl hζ,
    row_sum_lhsEvenPolygonMatrix (by decide) rfl hζ⟩
end Papers.arxiv_2407_07131
