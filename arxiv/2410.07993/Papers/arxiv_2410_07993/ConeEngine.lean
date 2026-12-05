module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Hollom, "A uniform bound on almost
   colour-balanced perfect matchings in colour-balanced cliques", arXiv:2410.07993,
   https://arxiv.org/abs/2410.07993. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Farkas–Carathéodory–Cramer–Hadamard Cone Feasibility Engine (`arXiv:2410.07993`)

Self-contained integer-matrix linear feasibility engine combining Fourier–Motzkin/Farkas duality
(`Matrix.exists_mulVec_le_iff_not_exists_dual`), minimal-support Carathéodory pivot extraction,
rank-nullity dimension bounding on zero-sum rows, Cramer's rule on a full-rank square integer
submatrix, and Hadamard's determinant bound (`OrthonormalBasis.det_gram_eq_norm_det_sq`,
`Matrix.re_det_gram_le_pow`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_07993.exists_mulVec_le_of_intWitness`: integer-witness feasibility theorem
  for zero-row-sum integer linear systems `D *ᵥ x ≤ d`.

## Source correspondence

Supporting linear feasibility infrastructure used to repair the real approximation lemma in
`arXiv:2410.07993`, `subsec:approximation-by-reals` (`main.tex:325-379`).

## Formalization Notes

None (see `ConeApprox.lean` and `README.md` (`## Formalization Notes`) for the
`subsec:approximation-by-reals` repair).
-/

public section

namespace Papers.arxiv_2410_07993

open scoped Matrix

/-! ### 1. Hadamard Row-Norm Bound -/

/-- Hadamard inequality in row-squared-norm form for real square matrices. -/
private lemma abs_det_sq_le_of_row_sq_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) {C : ℝ}
    (hrow : ∀ k : Fin r, ∑ l : Fin r, (A k l) ^ 2 ≤ C) :
    A.det ^ 2 ≤ C ^ r := by
  let eb : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) :=
    EuclideanSpace.basisFun (Fin r) ℝ
  let v : Fin r → EuclideanSpace ℝ (Fin r) :=
    fun k ↦ (WithLp.equiv 2 (Fin r → ℝ)).symm (A k)
  have hnorm : ∀ k : Fin r, ‖v k‖ ^ 2 ≤ C := fun k ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [v, Real.norm_eq_abs, sq_abs] using hrow k
  have hmat : eb.toBasis.toMatrix v = Aᵀ := by
    ext l k
    simp [eb, v, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  have hdet : eb.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply, hmat, Matrix.det_transpose]
  have hgram : (Matrix.gram ℝ v).det = A.det ^ 2 := by
    rw [eb.det_gram_eq_norm_det_sq v, hdet]
    simp [Real.norm_eq_abs, sq_abs]
  have hre : RCLike.re (Matrix.gram ℝ v).det ≤ C ^ Fintype.card (Fin r) :=
    Matrix.re_det_gram_le_pow hnorm
  simpa [hgram] using hre

/-! ### 2. Dual Farkas + Minimal-Support Carathéodory -/

/-- Predicate for a nonempty row subset supporting a strict positive dual witness to
infeasibility of `D *ᵥ x ≤ d`. -/
private def IsDualWitnessSupport {Row : Type*} {t : ℕ}
    (D : Matrix Row (Fin t) ℤ) (d : Row → ℤ) (S : Finset Row) : Prop :=
  S.Nonempty ∧
    ∃ w : Row → ℝ,
      (∀ i ∈ S, 0 < w i) ∧
      (∑ i ∈ S, w i • (fun j : Fin t ↦ (D i j : ℝ)) = 0) ∧
      (∑ i ∈ S, w i * (d i : ℝ) < 0)

/-- If `D *ᵥ x ≤ d` is infeasible over `ℝ` with `d ≤ 0`, there is a minimal nonempty support `I`
for a positive dual Farkas witness `w`, and removing any `i₀ ∈ I` yields linearly independent
rows. -/
private lemma exists_minimal_dual_support {Row : Type*} [Finite Row] [DecidableEq Row]
    {t : ℕ} (D : Matrix Row (Fin t) ℤ) (d : Row → ℤ) (hd_nonpos : ∀ r : Row, d r ≤ 0)
    (hno : ¬ ∃ x : Fin t → ℝ, (D.map Int.cast) *ᵥ x ≤ fun r ↦ (d r : ℝ)) :
    ∃ (I : Finset Row) (w : Row → ℝ),
      I.Nonempty ∧
      (∀ i ∈ I, 0 < w i) ∧
      (∑ i ∈ I, w i • (fun j : Fin t ↦ (D i j : ℝ)) = 0) ∧
      (∑ i ∈ I, w i * (d i : ℝ) < 0) ∧
      (∀ i₀ ∈ I,
        LinearIndependent ℝ (fun i : ↥(I.erase i₀) ↦ fun j : Fin t ↦ (D i.1 j : ℝ))) := by
  classical
  let _ := Fintype.ofFinite Row
  let Dℝ : Matrix Row (Fin t) ℝ := D.map Int.cast
  have hdual : ∃ w : Row → ℝ, 0 ≤ w ∧ Dℝᵀ *ᵥ w = 0 ∧ w ⬝ᵥ (fun r ↦ (d r : ℝ)) < 0 :=
    not_not.mp ((Matrix.exists_mulVec_le_iff_not_exists_dual Dℝ (fun r ↦ (d r : ℝ))).not.mp hno)
  rcases hdual with ⟨w₀, hw₀_nonneg, hw₀_ker, hw₀_dot⟩
  let S₀ : Finset Row := Finset.univ.filter fun r ↦ 0 < w₀ r
  have hw₀_zero : ∀ r, r ∉ S₀ → w₀ r = 0 := fun r hr ↦ by
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
    exact le_antisymm hr (hw₀_nonneg r)
  have hS₀_sum : ∑ i ∈ S₀, w₀ i • (fun j : Fin t ↦ (D i j : ℝ)) = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_subset (Finset.subset_univ S₀) fun r _ hr ↦ by rw [hw₀_zero r hr, zero_mul]]
    have hj := congrFun hw₀_ker j
    simpa [Dℝ, Matrix.mulVec, dotProduct, mul_comm] using hj
  have hS₀_dot : ∑ i ∈ S₀, w₀ i * (d i : ℝ) < 0 := by
    rw [Finset.sum_subset (Finset.subset_univ S₀) fun r _ hr ↦ by rw [hw₀_zero r hr, zero_mul]]
    exact hw₀_dot
  have hS₀_ne : S₀.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hS₀_dot
    exact lt_irrefl (0 : ℝ) hS₀_dot
  have hP₀ : IsDualWitnessSupport D d S₀ :=
    ⟨hS₀_ne, w₀, fun r hr ↦ (Finset.mem_filter.mp hr).2, hS₀_sum, hS₀_dot⟩
  have hN : ∃ n : ℕ, ∃ S : Finset Row, S.card = n ∧ IsDualWitnessSupport D d S :=
    ⟨S₀.card, S₀, rfl, hP₀⟩
  let nMin : ℕ := Nat.find hN
  obtain ⟨I, hI_card, hI_supp⟩ := Nat.find_spec hN
  have hI_min : ∀ S : Finset Row, IsDualWitnessSupport D d S → I.card ≤ S.card := fun S hS ↦ by
    rw [hI_card]
    exact Nat.find_min' hN ⟨S, rfl, hS⟩
  rcases hI_supp with ⟨hI_ne, w, hw_pos, hw_sum, hw_dot⟩
  refine ⟨I, w, hI_ne, hw_pos, hw_sum, hw_dot, fun i₀ hi₀ ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  rcases hne with ⟨i₁, hi₁⟩
  let c₀ : Row → ℝ := fun r ↦ if hr : r ∈ I.erase i₀ then g ⟨r, hr⟩ else 0
  have hc₀_supp : ∀ r, r ∉ I.erase i₀ → c₀ r = 0 := fun r hr ↦
    dite_eq_right_iff.mpr fun h ↦ absurd h hr
  have hc₀_sum : ∑ r ∈ I.erase i₀, c₀ r • (fun j : Fin t ↦ (D r j : ℝ)) = 0 := by
    calc
      ∑ r ∈ I.erase i₀, c₀ r • (fun j : Fin t ↦ (D r j : ℝ))
          = ∑ r : ↥(I.erase i₀), c₀ r.1 • (fun j : Fin t ↦ (D r.1 j : ℝ)) := by
            symm
            exact Finset.sum_coe_sort (I.erase i₀) fun r ↦ c₀ r • (fun j : Fin t ↦ (D r j : ℝ))
      _ = ∑ r : ↥(I.erase i₀), g r • (fun j : Fin t ↦ (D r.1 j : ℝ)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp [c₀]
            split_ifs with h
            · rfl
            · exact absurd r.2 h
      _ = 0 := hg
  let c : Row → ℝ := if ∑ r ∈ I.erase i₀, c₀ r * (d r : ℝ) < 0 then -c₀ else c₀
  have hc_supp : ∀ r, r ∉ I.erase i₀ → c r = 0 := fun r hr ↦ by
    by_cases hneg_dot : ∑ r ∈ I.erase i₀, c₀ r * (d r : ℝ) < 0 <;>
      simp [c, hneg_dot, hc₀_supp r hr]
  have hc_sum : ∑ r ∈ I.erase i₀, c r • (fun j : Fin t ↦ (D r j : ℝ)) = 0 := by
    by_cases hneg_dot : ∑ r ∈ I.erase i₀, c₀ r * (d r : ℝ) < 0
    · simp [c, hneg_dot, Finset.sum_neg_distrib, hc₀_sum]
    · simp [c, hneg_dot, hc₀_sum]
  have hc_ne : ∃ r ∈ I.erase i₀, c r ≠ 0 := by
    refine ⟨i₁.1, i₁.2, ?_⟩
    have hc₀_i₁ : c₀ i₁.1 = g i₁ := by
      dsimp [c₀]
      split_ifs with h
      · rfl
      · exact absurd i₁.2 h
    by_cases hneg_dot : ∑ r ∈ I.erase i₀, c₀ r * (d r : ℝ) < 0
    · simp only [c, hneg_dot, ↓reduceIte, Pi.neg_apply, neg_ne_zero, hc₀_i₁]
      exact hi₁
    · simp only [c, hneg_dot, ↓reduceIte, hc₀_i₁]
      exact hi₁
  have hpivot_vec : ∃ v : Row → ℝ, (∀ r, r ∉ I.erase i₀ → v r = 0) ∧
      (∑ r ∈ I.erase i₀, v r • (fun j : Fin t ↦ (D r j : ℝ)) = 0) ∧
      (0 ≤ ∑ r ∈ I.erase i₀, v r * (d r : ℝ)) ∧
      (∃ r ∈ I.erase i₀, 0 < v r) := by
    by_cases hpos : ∃ r ∈ I.erase i₀, 0 < c r
    · refine ⟨c, hc_supp, hc_sum, ?_, hpos⟩
      by_cases hneg_dot : ∑ r ∈ I.erase i₀, c₀ r * (d r : ℝ) < 0
      · simp only [c, hneg_dot, ↓reduceIte, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
        linarith
      · simp only [c, hneg_dot, ↓reduceIte]
        exact not_lt.mp hneg_dot
    · push Not at hpos
      have hv_nonneg : ∀ r ∈ I.erase i₀, 0 ≤ -c r := fun r hr ↦ neg_nonneg.mpr (hpos r hr)
      have hv_pos : ∃ r ∈ I.erase i₀, 0 < -c r := by
        rcases hc_ne with ⟨r, hr, hcr⟩
        exact ⟨r, hr, neg_pos.mpr (lt_of_le_of_ne (hpos r hr) hcr)⟩
      have hv_sum : ∑ r ∈ I.erase i₀, (-c r) • (fun j : Fin t ↦ (D r j : ℝ)) = 0 := by
        simp [Finset.sum_neg_distrib, hc_sum]
      have hv_dot_le : ∑ r ∈ I.erase i₀, (-c r) * (d r : ℝ) ≤ 0 := by
        refine Finset.sum_nonpos fun r hr ↦ mul_nonpos_of_nonneg_of_nonpos (hv_nonneg r hr) ?_
        exact_mod_cast hd_nonpos r
      have hv_dot_ge : 0 ≤ ∑ r ∈ I.erase i₀, (-c r) * (d r : ℝ) := by
        by_contra hlt
        rw [not_le] at hlt
        let S' : Finset Row := (I.erase i₀).filter fun r ↦ 0 < -c r
        have hS'_ne : S'.Nonempty := by
          rcases hv_pos with ⟨r, hr, hrc⟩
          exact ⟨r, Finset.mem_filter.mpr ⟨hr, hrc⟩⟩
        have hS'_zero : ∀ r ∈ I.erase i₀, r ∉ S' → -c r = 0 := fun r hr hrs ↦ by
          simp only [S', Finset.mem_filter, hr, true_and, not_lt] at hrs
          exact le_antisymm hrs (hv_nonneg r hr)
        have hS'_sum : ∑ r ∈ S', (-c r) • (fun j : Fin t ↦ (D r j : ℝ)) = 0 := by
          rw [Finset.sum_subset (Finset.filter_subset _ _) fun r hr hrs ↦ by
            rw [hS'_zero r hr hrs, zero_smul]]
          exact hv_sum
        have hS'_dot : ∑ r ∈ S', (-c r) * (d r : ℝ) < 0 := by
          rw [Finset.sum_subset (Finset.filter_subset _ _) fun r hr hrs ↦ by
            rw [hS'_zero r hr hrs, zero_mul]]
          exact hlt
        have hP' : IsDualWitnessSupport D d S' :=
          ⟨hS'_ne, -c, fun r hr ↦ (Finset.mem_filter.mp hr).2, hS'_sum, hS'_dot⟩
        have hle : I.card ≤ S'.card := hI_min S' hP'
        have hlt_card : S'.card < I.card :=
          lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _))
            (Finset.card_erase_lt_of_mem hi₀)
        omega
      exact ⟨-c, fun r hr ↦ by simp [hc_supp r hr], hv_sum, hv_dot_ge, hv_pos⟩
  rcases hpivot_vec with ⟨v, hv_supp, hv_sum, hv_dot, hv_pos⟩
  let Pos : Finset Row := (I.erase i₀).filter fun r ↦ 0 < v r
  have hPos_ne : Pos.Nonempty := by
    rcases hv_pos with ⟨r, hr, hvr⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hvr⟩⟩
  obtain ⟨rMin, hrMin_mem, hrMin_le⟩ := Pos.exists_min_image (fun r ↦ w r / v r) hPos_ne
  have hrMin_erase : rMin ∈ I.erase i₀ := (Finset.mem_filter.mp hrMin_mem).1
  have hrMin_I : rMin ∈ I := Finset.erase_subset _ _ hrMin_erase
  have hrMin_ne : rMin ≠ i₀ := (Finset.mem_erase.mp hrMin_erase).1
  have hrMin_vpos : 0 < v rMin := (Finset.mem_filter.mp hrMin_mem).2
  have hrMin_wpos : 0 < w rMin := hw_pos rMin hrMin_I
  let α : ℝ := w rMin / v rMin
  have hα_pos : 0 < α := div_pos hrMin_wpos hrMin_vpos
  let w' : Row → ℝ := fun r ↦ w r - α * v r
  have hw'_nonneg : ∀ r ∈ I, 0 ≤ w' r := fun r hr ↦ by
    by_cases hr_pos : r ∈ Pos
    · have hvr : 0 < v r := (Finset.mem_filter.mp hr_pos).2
      have hle : α ≤ w r / v r := hrMin_le r hr_pos
      have hmul : α * v r ≤ w r := (le_div_iff₀ hvr).mp hle
      exact sub_nonneg.mpr hmul
    · have hvr_le : v r ≤ 0 := by
        by_cases hri : r = i₀
        · rw [hri, hv_supp i₀ (Finset.notMem_erase i₀ I)]
        · have hr_er : r ∈ I.erase i₀ := Finset.mem_erase.mpr ⟨hri, hr⟩
          simp only [Pos, Finset.mem_filter, hr_er, true_and, not_lt] at hr_pos
          exact hr_pos
      have hmul_le : α * v r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_pos.le hvr_le
      linarith [hw_pos r hr]
  have hw'_i₀ : 0 < w' i₀ := by
    have hi₀_not : i₀ ∉ I.erase i₀ := Finset.notMem_erase i₀ I
    simp [w', hv_supp i₀ hi₀_not, hw_pos i₀ hi₀]
  have hw'_rMin : w' rMin = 0 := by
    simp only [w', α]
    rw [div_mul_cancel₀ _ hrMin_vpos.ne']
    ring
  let I' : Finset Row := (I.erase rMin).filter fun r ↦ 0 < w' r
  have hI'_ne : I'.Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hrMin_ne.symm, hi₀⟩, hw'_i₀⟩⟩
  have hI'_sub : I' ⊆ I :=
    (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hI'_zero : ∀ r ∈ I, r ∉ I' → w' r = 0 := fun r hr hrI' ↦ by
    by_cases hrr : r = rMin
    · subst hrr; exact hw'_rMin
    · have hr_er : r ∈ I.erase rMin := Finset.mem_erase.mpr ⟨hrr, hr⟩
      simp only [I', Finset.mem_filter, hr_er, true_and, not_lt] at hrI'
      exact le_antisymm hrI' (hw'_nonneg r hr)
  have hv_sum_I : ∑ r ∈ I, v r • (fun j : Fin t ↦ (D r j : ℝ)) = 0 := by
    rw [← Finset.add_sum_erase I (fun r ↦ v r • (fun j : Fin t ↦ (D r j : ℝ))) hi₀]
    rw [hv_supp i₀ (Finset.notMem_erase i₀ I), zero_smul, zero_add, hv_sum]
  have hw'_sum : ∑ r ∈ I', w' r • (fun j : Fin t ↦ (D r j : ℝ)) = 0 := by
    rw [Finset.sum_subset hI'_sub fun r hr hrI' ↦ by rw [hI'_zero r hr hrI', zero_smul]]
    simp only [w', sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hw_sum,
      hv_sum_I, smul_zero, sub_zero]
  have hv_dot_I : ∑ r ∈ I, v r * (d r : ℝ) = ∑ r ∈ I.erase i₀, v r * (d r : ℝ) := by
    rw [← Finset.add_sum_erase I (fun r ↦ v r * (d r : ℝ)) hi₀]
    rw [hv_supp i₀ (Finset.notMem_erase i₀ I), zero_mul, zero_add]
  have hw'_dot : ∑ r ∈ I', w' r * (d r : ℝ) < 0 := by
    rw [Finset.sum_subset hI'_sub fun r hr hrI' ↦ by rw [hI'_zero r hr hrI', zero_mul]]
    have hexp : ∑ r ∈ I, w' r * (d r : ℝ) =
        (∑ r ∈ I, w r * (d r : ℝ)) - α * ∑ r ∈ I, v r * (d r : ℝ) := by
      simp only [w', sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hv_dot_I]
    nlinarith
  have hP' : IsDualWitnessSupport D d I' :=
    ⟨hI'_ne, w', fun r hr ↦ (Finset.mem_filter.mp hr).2, hw'_sum, hw'_dot⟩
  have hle : I.card ≤ I'.card := hI_min I' hP'
  have hlt : I'.card < I.card :=
    lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _))
      (Finset.card_erase_lt_of_mem hrMin_I)
  omega

/-! ### 3. Subspace Dimension Bound -/

/-- A linearly independent family of zero-sum rows in `Fin t → ℝ` has at most `t - 1` rows. -/
private lemma card_le_pred {Row : Type*} {t : ℕ} (ht : 1 ≤ t)
    (D : Matrix Row (Fin t) ℤ) (hrow_sum : ∀ r : Row, ∑ j : Fin t, D r j = 0)
    {I' : Finset Row}
    (hli : LinearIndependent ℝ (fun i : ↥I' ↦ fun j : Fin t ↦ (D i.1 j : ℝ))) :
    I'.card ≤ t - 1 := by
  let sumLin : Module.Dual ℝ (Fin t → ℝ) :=
    { toFun := fun v ↦ ∑ j : Fin t, v j
      map_add' := fun u v ↦ Finset.sum_add_distrib
      map_smul' := fun c v ↦ by simp [Finset.mul_sum] }
  have hne : sumLin ≠ 0 := by
    intro h0
    have hj : (0 : ℕ) < t := ht
    have hval := LinearMap.congr_fun h0 (Pi.single ⟨0, hj⟩ (1 : ℝ))
    simp [sumLin] at hval
  have hfin : Module.finrank ℝ (LinearMap.ker sumLin) + 1 = Module.finrank ℝ (Fin t → ℝ) :=
    Module.Dual.finrank_ker_add_one_of_ne_zero hne
  have hker_dim : Module.finrank ℝ (LinearMap.ker sumLin) = t - 1 := by
    rw [Module.finrank_fin_fun] at hfin
    omega
  have hmem : ∀ i : ↥I', (fun j : Fin t ↦ (D i.1 j : ℝ)) ∈ LinearMap.ker sumLin := fun i ↦ by
    rw [LinearMap.mem_ker]
    change ∑ j : Fin t, (D i.1 j : ℝ) = 0
    have hsum : (∑ j : Fin t, (D i.1 j : ℝ)) = ((∑ j : Fin t, D i.1 j : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hsum, hrow_sum i.1, Int.cast_zero]
  let vKer : ↥I' → ↥(LinearMap.ker sumLin) := fun i ↦ ⟨fun j ↦ (D i.1 j : ℝ), hmem i⟩
  have hvKer_li : LinearIndependent ℝ vKer := by
    refine LinearIndependent.of_comp (LinearMap.ker sumLin).subtype ?_
    exact hli
  have hcard : Fintype.card ↥I' ≤ Module.finrank ℝ (LinearMap.ker sumLin) :=
    hvKer_li.fintype_card_le_finrank
  rw [Fintype.card_coe, hker_dim] at hcard
  exact hcard

/-! ### 4. Full-Rank Column Extraction & Integer Cramer Construction -/

/-- From a minimal infeasible dual witness `(I, w)`, extract `i₀ ∈ I` with `d i₀ < 0`, an index
equivalence `rIdx : Fin r ≃ ↥(I.erase i₀)` with `r ≤ t - 1`, and strictly positive integer
multipliers `u₀, u` solving `u₀ * D i₀ j + ∑ a, u a * D (rIdx a).1 j = 0` with Cramer bound
`(u a : ℝ) ^ 2 ≤ C ^ (t - 1)`. -/
private lemma exists_cramer_int_relation {Row : Type*} [DecidableEq Row]
    {t : ℕ} (ht : 2 ≤ t) (D : Matrix Row (Fin t) ℤ) (d : Row → ℤ)
    {C : ℝ} (hC : 1 ≤ C) (hrow_sum : ∀ r : Row, ∑ j : Fin t, D r j = 0)
    (hrow_sq : ∀ r : Row, ∑ j : Fin t, (D r j : ℝ) ^ 2 ≤ C)
    (I : Finset Row) (w : Row → ℝ)
    (hw_pos : ∀ i ∈ I, 0 < w i)
    (hw_sum : ∑ i ∈ I, w i • (fun j : Fin t ↦ (D i j : ℝ)) = 0)
    (hw_dot : ∑ i ∈ I, w i * (d i : ℝ) < 0)
    (hli : ∀ i₀ ∈ I,
      LinearIndependent ℝ (fun i : ↥(I.erase i₀) ↦ fun j : Fin t ↦ (D i.1 j : ℝ))) :
    ∃ (i₀ : Row) (r : ℕ) (rIdx : Fin r ≃ ↥(I.erase i₀)) (u₀ : ℤ) (u : Fin r → ℤ),
      d i₀ < 0 ∧
      r ≤ t - 1 ∧
      1 ≤ u₀ ∧
      (∀ a : Fin r, 1 ≤ u a) ∧
      (∀ j : Fin t, u₀ * D i₀ j + ∑ a : Fin r, u a * D (rIdx a).1 j = 0) ∧
      (∀ a : Fin r, (u a : ℝ) ^ 2 ≤ C ^ (t - 1)) := by
  classical
  have hi₀_ex : ∃ i₀ ∈ I, d i₀ < 0 := by
    by_contra hno
    push Not at hno
    have hsum_nonneg : 0 ≤ ∑ i ∈ I, w i * (d i : ℝ) := by
      refine Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_pos i hi).le ?_
      exact_mod_cast hno i hi
    exact not_lt_of_ge hsum_nonneg hw_dot
  rcases hi₀_ex with ⟨i₀, hi₀, hd_i₀⟩
  let I' : Finset Row := I.erase i₀
  let r : ℕ := I'.card
  have hr_le : r ≤ t - 1 := card_le_pred (by omega) D hrow_sum (hli i₀ hi₀)
  let rIdx : Fin r ≃ ↥I' := (Fintype.equivFinOfCardEq (Fintype.card_coe I')).symm
  let R : Matrix (Fin r) (Fin t) ℝ := Matrix.of fun a j ↦ (D (rIdx a).1 j : ℝ)
  have hR_li : LinearIndependent ℝ R.row := by
    change LinearIndependent ℝ (fun a : Fin r ↦ (fun j : Fin t ↦ (D (rIdx a).1 j : ℝ)))
    exact (hli i₀ hi₀).comp rIdx rIdx.injective
  have hR_rank : R.rank = Fintype.card (Fin r) := hR_li.rank_matrix
  have hspan_top : Submodule.span ℝ (Set.range R.col) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank_eq_finrank_span_cols, hR_rank, Fintype.card_fin, Module.finrank_fin_fun]
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ (Set.range R.col)
  have hb_fin : b.Finite := (Set.finite_range R.col).subset hb_sub
  let _ := hb_fin.fintype
  have hb_card : Fintype.card b = r := by
    have hfr := finrank_span_eq_card hb_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, hspan_top, finrank_top,
      Module.finrank_fin_fun] at hfr
    exact hfr.symm
  let bEquiv : Fin r ≃ b := (Fintype.equivFinOfCardEq hb_card).symm
  have hcIdx_ex : ∀ k : Fin r, ∃ j : Fin t, R.col j = (bEquiv k : Fin r → ℝ) := fun k ↦
    hb_sub (bEquiv k).2
  choose cIdx hcIdx using hcIdx_ex
  have hcIdx_inj : Function.Injective cIdx := fun k₁ k₂ h ↦ by
    have hcol : (bEquiv k₁ : Fin r → ℝ) = (bEquiv k₂ : Fin r → ℝ) := by
      rw [← hcIdx k₁, ← hcIdx k₂, h]
    exact bEquiv.injective (Subtype.ext hcol)
  have hcol_li : LinearIndependent ℝ (fun k : Fin r ↦ R.col (cIdx k)) := by
    have heq : (fun k : Fin r ↦ R.col (cIdx k)) = (Subtype.val : b → Fin r → ℝ) ∘ bEquiv := by
      ext k a; exact congrFun (hcIdx k) a
    rw [heq]
    exact hb_li.comp bEquiv bEquiv.injective
  let M_sub : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun a k ↦ D (rIdx a).1 (cIdx k)
  let M_real : Matrix (Fin r) (Fin r) ℝ := M_sub.map Int.cast
  have hM_col : LinearIndependent ℝ M_real.col := by
    have heq : M_real.col = fun k : Fin r ↦ R.col (cIdx k) := by
      ext k a; simp [M_real, M_sub, R]
    rw [heq]
    exact hcol_li
  have hM_real_det : M_real.det ≠ 0 := by
    rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨x, hx_ne, hx0⟩
    apply hx_ne
    have hsum0 : ∑ k : Fin r, x k • M_real.col k = 0 := by
      ext a
      have ha := congrFun hx0 a
      simpa [Matrix.mulVec, dotProduct, mul_comm] using ha
    exact funext ((Fintype.linearIndependent_iff.mp hM_col) x hsum0)
  have hM_sub_det : M_sub.det ≠ 0 := by
    intro h0
    apply hM_real_det
    rw [← Int.cast_det, h0, Int.cast_zero]
  let rhs_int : Fin r → ℤ := fun k ↦ -D i₀ (cIdx k)
  let v₀ : ℤ := M_sub.det
  let v : Fin r → ℤ := M_subᵀ.cramer rhs_int
  have hw_eq_all : ∀ j : Fin t,
      w i₀ * (D i₀ j : ℝ) + ∑ a : Fin r, w (rIdx a).1 * (D (rIdx a).1 j : ℝ) = 0 := fun j ↦ by
    have hj := congrFun hw_sum j
    rw [Finset.sum_apply, Pi.zero_apply, ← Finset.add_sum_erase I _ hi₀] at hj
    have hre : ∑ a : Fin r, w (rIdx a).1 * (D (rIdx a).1 j : ℝ) =
        ∑ i ∈ I', w i * (D i j : ℝ) := by
      rw [← Finset.sum_coe_sort I']
      exact Equiv.sum_comp rIdx fun i : ↥I' ↦ w i.1 * (D i.1 j : ℝ)
    simpa [I', hre] using hj
  have hM_mul_w : M_realᵀ *ᵥ (fun a : Fin r ↦ w (rIdx a).1) =
      fun k : Fin r ↦ w i₀ * (rhs_int k : ℝ) := by
    ext k
    have hk := hw_eq_all (cIdx k)
    have hcomm : (∑ a : Fin r, (D (rIdx a).1 (cIdx k) : ℝ) * w (rIdx a).1) =
        ∑ a : Fin r, w (rIdx a).1 * (D (rIdx a).1 (cIdx k) : ℝ) :=
      Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_real, Matrix.map_apply,
      M_sub, Matrix.of_apply, rhs_int, Int.cast_neg]
    linarith [hk, hcomm]
  have hM_mul_v : M_realᵀ *ᵥ (fun a : Fin r ↦ (v a : ℝ)) =
      fun k : Fin r ↦ (v₀ : ℝ) * (rhs_int k : ℝ) := by
    have hv_int : M_subᵀ *ᵥ v = v₀ • rhs_int := by
      simp [v, v₀, Matrix.det_transpose]
    ext k
    have hk := congrFun hv_int k
    have hk' : ((∑ a : Fin r, M_sub a k * v a : ℤ) : ℝ) = ((v₀ * rhs_int k : ℤ) : ℝ) := by
      exact_mod_cast hk
    simpa [M_real, M_sub, Matrix.mulVec, dotProduct] using hk'
  have hprop : ∀ a : Fin r, w i₀ * (v a : ℝ) = (v₀ : ℝ) * w (rIdx a).1 := by
    let diffVec : Fin r → ℝ := fun a ↦ w i₀ * (v a : ℝ) - (v₀ : ℝ) * w (rIdx a).1
    have hdiff : M_realᵀ *ᵥ diffVec = 0 := by
      ext k
      have hk1 := congrFun hM_mul_v k
      have hk2 := congrFun hM_mul_w k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hk1 hk2 ⊢
      have hlin : (∑ a : Fin r, M_real a k * diffVec a) =
          w i₀ * (∑ a : Fin r, M_real a k * (v a : ℝ)) -
            (v₀ : ℝ) * ∑ a : Fin r, M_real a k * w (rIdx a).1 := by
        simp only [diffVec, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        refine congrArg₂ (· - ·) ?_ ?_ <;>
          refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hlin, hk1, hk2]
      ring
    have hdetT : M_realᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hadj : M_realᵀ.det • diffVec = 0 := by
      calc
        M_realᵀ.det • diffVec
            = (M_realᵀ.det • (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ diffVec := by
              simp [Matrix.smul_mulVec]
        _ = (M_realᵀ.adjugate * M_realᵀ) *ᵥ diffVec := by rw [Matrix.adjugate_mul]
        _ = M_realᵀ.adjugate *ᵥ (M_realᵀ *ᵥ diffVec) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hdiff, Matrix.mulVec_zero]
    intro a
    have ha := congrFun hadj a
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, hdetT, false_or] at ha
    exact sub_eq_zero.mp ha
  let s : ℤ := if 0 < v₀ then 1 else -1
  let u₀ : ℤ := s * v₀
  let u : Fin r → ℤ := fun a ↦ s * v a
  have hu₀_ge : 1 ≤ u₀ := by
    by_cases hv₀ : 0 < v₀
    · simp only [u₀, s, hv₀, ↓reduceIte, one_mul]; omega
    · simp only [u₀, s, hv₀, ↓reduceIte, neg_one_mul]; omega
  have hprop_u : ∀ a : Fin r, w i₀ * (u a : ℝ) = (u₀ : ℝ) * w (rIdx a).1 := fun a ↦ by
    have ha := congrArg ((s : ℝ) * ·) (hprop a)
    have hs : (s : ℝ) * (w i₀ * (v a : ℝ)) = w i₀ * (u a : ℝ) := by
      simp [u]; ring
    have hs₀ : (s : ℝ) * ((v₀ : ℝ) * w (rIdx a).1) = (u₀ : ℝ) * w (rIdx a).1 := by
      simp [u₀]; ring
    linarith
  have hu_ge : ∀ a : Fin r, 1 ≤ u a := fun a ↦ by
    have hpos_prod : 0 < w i₀ * (u a : ℝ) := by
      rw [hprop_u a]
      exact mul_pos (by exact_mod_cast hu₀_ge)
        (hw_pos (rIdx a).1 (Finset.erase_subset _ _ (rIdx a).2))
    have hpos_real : 0 < (u a : ℝ) :=
      pos_of_mul_pos_right hpos_prod (hw_pos i₀ hi₀).le
    have hpos_int : 0 < u a := by exact_mod_cast hpos_real
    omega
  have hu_rel : ∀ j : Fin t, u₀ * D i₀ j + ∑ a : Fin r, u a * D (rIdx a).1 j = 0 := fun j ↦ by
    have hw_mul : w i₀ * ((u₀ : ℝ) * (D i₀ j : ℝ) +
        ∑ a : Fin r, (u a : ℝ) * (D (rIdx a).1 j : ℝ)) = 0 := by
      calc
        w i₀ * ((u₀ : ℝ) * (D i₀ j : ℝ) + ∑ a : Fin r, (u a : ℝ) * (D (rIdx a).1 j : ℝ))
            = (u₀ : ℝ) * (w i₀ * (D i₀ j : ℝ)) +
                ∑ a : Fin r, (w i₀ * (u a : ℝ)) * (D (rIdx a).1 j : ℝ) := by
              rw [mul_add, Finset.mul_sum]
              refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun a _ ↦ by ring)
        _ = (u₀ : ℝ) * (w i₀ * (D i₀ j : ℝ)) +
                ∑ a : Fin r, ((u₀ : ℝ) * w (rIdx a).1) * (D (rIdx a).1 j : ℝ) := by
              refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a _ ↦ by rw [hprop_u a])
        _ = (u₀ : ℝ) * (w i₀ * (D i₀ j : ℝ) +
                ∑ a : Fin r, w (rIdx a).1 * (D (rIdx a).1 j : ℝ)) := by
              rw [mul_add, Finset.mul_sum]
              refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a _ ↦ by ring)
        _ = 0 := by rw [hw_eq_all j, mul_zero]
    have hreal : ((u₀ * D i₀ j + ∑ a : Fin r, u a * D (rIdx a).1 j : ℤ) : ℝ) = 0 := by
      push_cast
      exact (mul_eq_zero.mp hw_mul).resolve_left (hw_pos i₀ hi₀).ne'
    exact_mod_cast hreal
  have hu_bound : ∀ a : Fin r, (u a : ℝ) ^ 2 ≤ C ^ (t - 1) := fun a ↦ by
    have hs_sq : (s : ℝ) ^ 2 = 1 := by
      by_cases hv₀ : 0 < v₀ <;> simp [s, hv₀]
    have hu_sq : (u a : ℝ) ^ 2 = (v a : ℝ) ^ 2 := by
      simp only [u, Int.cast_mul]; rw [mul_pow, hs_sq, one_mul]
    let A_int : Matrix (Fin r) (Fin r) ℤ := M_sub.updateRow a rhs_int
    let A : Matrix (Fin r) (Fin r) ℝ := A_int.map Int.cast
    have hv_det : (v a : ℝ) = A.det := by
      have hcr : v a = A_int.det := Matrix.cramer_transpose_apply M_sub rhs_int a
      rw [hcr, ← Int.cast_det]
    have hrow_A : ∀ k' : Fin r, ∑ k : Fin r, (A k' k) ^ 2 ≤ C := fun k' ↦ by
      let rowIdx : Row := if k' = a then i₀ else (rIdx k').1
      have hsq_eq : ∀ k : Fin r, (A k' k) ^ 2 = (D rowIdx (cIdx k) : ℝ) ^ 2 := fun k ↦ by
        by_cases hk' : k' = a
        · subst hk'
          simp [A, A_int, Matrix.updateRow_self, rhs_int, rowIdx]
        · simp [A, A_int, M_sub, rowIdx, hk']
      simp_rw [hsq_eq]
      calc
        ∑ k : Fin r, (D rowIdx (cIdx k) : ℝ) ^ 2
            = ∑ j ∈ Finset.univ.image cIdx, (D rowIdx j : ℝ) ^ 2 := by
              symm
              exact Finset.sum_image fun k₁ _ k₂ _ h ↦ hcIdx_inj h
        _ ≤ ∑ j : Fin t, (D rowIdx j : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ sq_nonneg _
        _ ≤ C := hrow_sq rowIdx
    have had : A.det ^ 2 ≤ C ^ r := abs_det_sq_le_of_row_sq_le A hrow_A
    have hpow : C ^ r ≤ C ^ (t - 1) := pow_le_pow_right₀ hC hr_le
    rw [hu_sq, hv_det]
    exact had.trans hpow
  exact ⟨i₀, r, rIdx, u₀, u, hd_i₀, hr_le, hu₀_ge, hu_ge, hu_rel, hu_bound⟩

/-! ### 5. Main Feasibility Theorem -/

/-- Farkas–Carathéodory–Cramer–Hadamard integer-matrix feasibility lemma: if an integer system
`D *ᵥ x ≤ d` has zero-sum rows of squared Euclidean norm at most `C`, nonpositive RHS `d ≤ 0`,
and an integer vector `b` satisfying `(D.map Int.cast *ᵥ b) r < -B` on negative RHS rows and
`≤ E` on zero RHS rows with `((t - 1 : ℕ) : ℝ) ^ 2 * E ^ 2 * C ^ (t - 1) ≤ B ^ 2`, then
`D *ᵥ x ≤ d` is feasible over `ℝ`. -/
theorem exists_mulVec_le_of_intWitness {Row : Type*} [Finite Row]
    {t : ℕ} (ht : 2 ≤ t) (D : Matrix Row (Fin t) ℤ) (d : Row → ℤ) (b : Fin t → ℤ)
    {C B E : ℝ} (hC : 1 ≤ C) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hrow_sum : ∀ r : Row, ∑ j : Fin t, D r j = 0)
    (hrow_sq : ∀ r : Row, ∑ j : Fin t, (D r j : ℝ) ^ 2 ≤ C)
    (hd_nonpos : ∀ r : Row, d r ≤ 0)
    (hneg : ∀ r : Row, d r < 0 → (∑ j : Fin t, (D r j : ℝ) * (b j : ℝ)) < -B)
    (herr : ∀ r : Row, d r = 0 → (∑ j : Fin t, (D r j : ℝ) * (b j : ℝ)) ≤ E)
    (hgap : ((t - 1 : ℕ) : ℝ) ^ 2 * E ^ 2 * C ^ (t - 1) ≤ B ^ 2) :
    ∃ x : Fin t → ℝ, (D.map Int.cast) *ᵥ x ≤ fun r ↦ (d r : ℝ) := by
  classical
  by_contra hno
  obtain ⟨I, w, _, hw_pos, hw_sum, hw_dot, hli⟩ :=
    exists_minimal_dual_support D d hd_nonpos hno
  obtain ⟨i₀, r, rIdx, u₀, u, hd_i₀, hr_le, hu₀_ge, hu_ge, hu_rel, hu_bound⟩ :=
    exists_cramer_int_relation ht D d hC hrow_sum hrow_sq I w hw_pos hw_sum hw_dot hli
  let sDot : Row → ℝ := fun i ↦ ∑ j : Fin t, (D i j : ℝ) * (b j : ℝ)
  have hzero_dot : (u₀ : ℝ) * sDot i₀ + ∑ a : Fin r, (u a : ℝ) * sDot (rIdx a).1 = 0 := by
    have hsum_j : ∑ j : Fin t,
        (((u₀ : ℝ) * (D i₀ j : ℝ) + ∑ a : Fin r, (u a : ℝ) * (D (rIdx a).1 j : ℝ)) *
          (b j : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : ((u₀ * D i₀ j + ∑ a : Fin r, u a * D (rIdx a).1 j : ℤ) : ℝ) = 0 := by
        rw [hu_rel j, Int.cast_zero]
      push_cast at hj
      rw [hj, zero_mul]
    calc
      (u₀ : ℝ) * sDot i₀ + ∑ a : Fin r, (u a : ℝ) * sDot (rIdx a).1
          = (∑ j : Fin t, (u₀ : ℝ) * (D i₀ j : ℝ) * (b j : ℝ)) +
              ∑ a : Fin r, ∑ j : Fin t, (u a : ℝ) * (D (rIdx a).1 j : ℝ) * (b j : ℝ) := by
            simp only [sDot, Finset.mul_sum, mul_assoc]
      _ = ∑ j : Fin t,
            (((u₀ : ℝ) * (D i₀ j : ℝ) + ∑ a : Fin r, (u a : ℝ) * (D (rIdx a).1 j : ℝ)) *
              (b j : ℝ)) := by
            rw [Finset.sum_comm]
            simp only [← Finset.sum_add_distrib, add_mul, Finset.sum_mul]
      _ = 0 := hsum_j
  have hi₀_lt : (u₀ : ℝ) * sDot i₀ < -B := by
    have hu₀_real : 1 ≤ (u₀ : ℝ) := by exact_mod_cast hu₀_ge
    have hs_lt : sDot i₀ < -B := hneg i₀ hd_i₀
    have hmul : (u₀ : ℝ) * sDot i₀ < (u₀ : ℝ) * (-B) :=
      mul_lt_mul_of_pos_left hs_lt (by linarith)
    nlinarith
  have ha_le : ∀ a : Fin r, (u a : ℝ) * sDot (rIdx a).1 ≤ (u a : ℝ) * E := fun a ↦ by
    have hu_pos : 0 ≤ (u a : ℝ) := by
      have : 1 ≤ (u a : ℝ) := by exact_mod_cast hu_ge a
      linarith
    have hs_le : sDot (rIdx a).1 ≤ E := by
      rcases lt_or_eq_of_le (hd_nonpos (rIdx a).1) with hlt | heq
      · have h1 := hneg (rIdx a).1 hlt
        linarith
      · exact herr (rIdx a).1 heq
    exact mul_le_mul_of_nonneg_left hs_le hu_pos
  have hsum_le : ∑ a : Fin r, (u a : ℝ) * sDot (rIdx a).1 ≤ (∑ a : Fin r, (u a : ℝ)) * E := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ ↦ ha_le a
  have hB_lt : B < (∑ a : Fin r, (u a : ℝ)) * E := by linarith
  have hB_sq_lt : B ^ 2 < (∑ a : Fin r, (u a : ℝ)) ^ 2 * E ^ 2 := by
    calc
      B ^ 2 = B * B := by ring
      _ < ((∑ a : Fin r, (u a : ℝ)) * E) * ((∑ a : Fin r, (u a : ℝ)) * E) :=
          mul_self_lt_mul_self hB hB_lt
      _ = (∑ a : Fin r, (u a : ℝ)) ^ 2 * E ^ 2 := by ring
  have hcs : (∑ a : Fin r, (u a : ℝ)) ^ 2 ≤ (r : ℝ) * ∑ a : Fin r, (u a : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
      (fun _ ↦ (1 : ℝ)) (fun a ↦ (u a : ℝ))
    simpa using h
  have hu_sum_sq : ∑ a : Fin r, (u a : ℝ) ^ 2 ≤ (r : ℝ) * C ^ (t - 1) := by
    calc
      ∑ a : Fin r, (u a : ℝ) ^ 2 ≤ ∑ _a : Fin r, C ^ (t - 1) :=
        Finset.sum_le_sum fun a _ ↦ hu_bound a
      _ = (r : ℝ) * C ^ (t - 1) := by simp
  have hsum_u_sq : (∑ a : Fin r, (u a : ℝ)) ^ 2 ≤ ((t - 1 : ℕ) : ℝ) ^ 2 * C ^ (t - 1) := by
    have hr_real : (r : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hr_le
    have hr_sq : (r : ℝ) ^ 2 ≤ ((t - 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg r) hr_real 2
    have hC_pow : 0 ≤ C ^ (t - 1) := pow_nonneg (by linarith) (t - 1)
    calc
      (∑ a : Fin r, (u a : ℝ)) ^ 2 ≤ (r : ℝ) * ∑ a : Fin r, (u a : ℝ) ^ 2 := hcs
      _ ≤ (r : ℝ) * ((r : ℝ) * C ^ (t - 1)) :=
          mul_le_mul_of_nonneg_left hu_sum_sq (Nat.cast_nonneg r)
      _ = (r : ℝ) ^ 2 * C ^ (t - 1) := by ring
      _ ≤ ((t - 1 : ℕ) : ℝ) ^ 2 * C ^ (t - 1) :=
          mul_le_mul_of_nonneg_right hr_sq hC_pow
  have hgap_lt : B ^ 2 < ((t - 1 : ℕ) : ℝ) ^ 2 * E ^ 2 * C ^ (t - 1) := by
    have h1 : (∑ a : Fin r, (u a : ℝ)) ^ 2 * E ^ 2 ≤
        ((t - 1 : ℕ) : ℝ) ^ 2 * C ^ (t - 1) * E ^ 2 :=
      mul_le_mul_of_nonneg_right hsum_u_sq (sq_nonneg E)
    calc
      B ^ 2 < (∑ a : Fin r, (u a : ℝ)) ^ 2 * E ^ 2 := hB_sq_lt
      _ ≤ ((t - 1 : ℕ) : ℝ) ^ 2 * C ^ (t - 1) * E ^ 2 := h1
      _ = ((t - 1 : ℕ) : ℝ) ^ 2 * E ^ 2 * C ^ (t - 1) := by ring
  exact not_lt_of_ge hgap hgap_lt

end Papers.arxiv_2410_07993
