module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vartan Choulakian, "Geometric
   Interpretation of the Robustness of Taxicab Singular Value Decomposition of High-Dimensional
   Sparse Data", arXiv:2410.15231, https://arxiv.org/abs/2410.15231. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15231.MatrixNorms

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stepwise SVD, Taxicab SVD, l1-min SVD, and Sparse Diagonal Examples

This module formalizes the stepwise matrix decomposition theory, projection/energy identities,
source discrepancies, and Section 6.3 diagonal example from Section 6 of Vartan Choulakian's
"Geometric Interpretation of the Robustness of Taxicab Singular Value Decomposition of
High-Dimensional Sparse Data" (`arXiv:2410.15231`), building on `MatrixNorms`.

## Main declarations

* Section 6.1–6.2 decompositions (`StepwiseDecomposition`, `IsOrderedSVD`, `IsTaxicabSVD`,
  `IsL1MinSVD`): unconditional existence of ordered Euclidean SVD via `Matrix.CompactSVD`
  (`exists_isOrderedSVD`), unconditional existence of Taxicab SVD via Wedderburn rank reduction
  (`exists_isTaxicabSVD`), Eq (19) column projection identities (`eq19_l2_proj_col`,
  `eq19_l1_proj_col`), Eq (20) `l_2` energy identities (`eq20_l2_col_energy`,
  `eq20_l2_row_energy`, `eq20_l2_frobenius`), and Eq (21) `l_1` norm bounds (`eq21_l1_col_le`,
  `eq21_l1_row_le`, `eq21_l1_mat_le`, `eq21_l1_mat_lt_of_all_ne_zero`).
* Section 6.3 (`example4X`, `example4StdDecomp`, `example4TSVDDecomp`): SVD and normalized
  `l_1`-min SVD (`example4a_svd_and_l1minSVD`), global rank-one `l_1` loss lower bound and
  attainment (`example4a_loss_ge_one`, `example4a_loss_attained`), and explicit TSVD
  (`example4b_tsvd`).

## Source correspondence

* Section 6 (`GeoRobTSVDneg.tex`): Eq (15), Eq (19)–(23), and Example 4.

## Formalization Notes

* Section 6.1, item (a): the source states that TSVD dispersion values satisfy
  `δ_1 ≥ δ_2 ≥ ... ≥ δ_k > 0`. On `X = !![3, 1; 1, -3]`, every step-1 Grothendieck-norm maximizer
  yields `δ_1 = 6` and `δ_2 = 20 / 3 > δ_1` (`erratum_tsvd_ordering_counterexample`).
* Section 6.1, Eq (21): the source states `‖X‖_1 < ∑_{α=1}^k δ_α` for `k > 1`. On
  `X = !![5, 5; 5, 5; 1, -1]` (rank `2`, all entries nonzero, ordered dispersion values
  `20 ≥ 2 > 0`), all TSVD equations hold yet `‖X‖_1 = 22 = 20 + 2`
  (`erratum_eq21_strict_counterexample`); the weak bound `‖X‖_1 ≤ ∑ δ_α` holds in general, and
  strict inequality holds under full-support leading rank-one factors.
* Section 6.2, Eq (23): combining `X = ∑ a_α b_αᵀ / δ_α` with unscaled coordinate regressions
  `a_α(i) = arg min_θ ‖X_α(i,) - θ b_α‖_1`, `b_α(j) = arg min_θ ‖X_α(,j) - θ a_α‖_1`, and
  `δ_α^2 = ‖a_α‖_1 ‖b_α‖_1` is inconsistent even on `Matrix.diagonal ![9, 0]`
  (`erratum_eq23_inconsistent`); consistent normalized regressions use `(1 / δ_α) • b_α` and
  `(1 / δ_α) • a_α`.
-/

@[expose] public section

namespace Papers.arxiv_2410_15231

open Matrix

noncomputable section

section Helpers

private lemma linearIndependent_fin2_of_det_ne_zero {a b : Fin 2 → ℝ}
    (hdet : a 0 * b 1 - a 1 * b 0 ≠ 0) : LinearIndependent ℝ ![a, b] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  have hc0 : c 0 * (a 0 * b 1 - a 1 * b 0) = 0 := by linear_combination b 1 * h0 - b 0 * h1
  have hc1 : c 1 * (a 0 * b 1 - a 1 * b 0) = 0 := by linear_combination -a 1 * h0 + a 0 * h1
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_right hdet
  · exact (mul_eq_zero.mp hc1).resolve_right hdet

private lemma real_sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp]; ring

private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h]; norm_num
  · simp
  · rw [Real.sign_of_pos h]; norm_num

private lemma dotProduct_transpose_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : (Xᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (X *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma mulVec_vecMulVec {ι κ : Type*} [Fintype κ]
    (a : ι → ℝ) (b x : κ → ℝ) : Matrix.vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma bessel_sum_sq_dotProduct_le {ι : Type*} [Fintype ι] {k : ℕ}
    (v : Fin k → ι → ℝ) (hv : ∀ a b : Fin k, v a ⬝ᵥ v b = if a = b then 1 else 0)
    (x : ι → ℝ) : ∑ a : Fin k, (v a ⬝ᵥ x) ^ 2 ≤ l2VecNorm x ^ 2 := by
  let S : ι → ℝ := ∑ a : Fin k, (v a ⬝ᵥ x) • v a
  have hdot_S : ∀ b : Fin k, v b ⬝ᵥ S = v b ⬝ᵥ x := fun b ↦ by
    simp [S, dotProduct_sum, dotProduct_smul, smul_eq_mul, hv]
  have hS_sq : S ⬝ᵥ S = ∑ a : Fin k, (v a ⬝ᵥ x) ^ 2 := by
    rw [sum_dotProduct]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul, hdot_S a, sq]
  have hxS : x ⬝ᵥ S = ∑ a : Fin k, (v a ⬝ᵥ x) ^ 2 := by
    rw [dotProduct_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x, sq]
  have hnonneg : 0 ≤ l2VecNorm (x - S) ^ 2 := sq_nonneg _
  rw [l2VecNorm_sq_eq_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm S x, hxS, hS_sq, ← l2VecNorm_sq_eq_dotProduct] at hnonneg
  linarith

end Helpers

section Section6Decompositions

/-- Stepwise rank-one matrix decomposition `X = ∑ α, (1 / δ α) • a α b αᵀ` of length `k`. -/
@[ext]
structure StepwiseDecomposition (m n k : ℕ) where
  /-- Left component vectors `a_α ∈ ℝ^m`. -/
  a : Fin k → Fin m → ℝ
  /-- Right component vectors `b_α ∈ ℝ^n`. -/
  b : Fin k → Fin n → ℝ
  /-- Positive dispersion scalars `δ_α`. -/
  δ : Fin k → ℝ

/-- Reconstructed matrix `∑ α, (1 / δ α) • vecMulVec (a α) (b α)` of Eq (15). -/
def StepwiseDecomposition.eval {m n k : ℕ} (D : StepwiseDecomposition m n k) :
    Matrix (Fin m) (Fin n) ℝ :=
  ∑ α : Fin k, (1 / D.δ α) • Matrix.vecMulVec (D.a α) (D.b α)

lemma StepwiseDecomposition.eval_def {m n k : ℕ} (D : StepwiseDecomposition m n k) :
    D.eval = ∑ α : Fin k, (1 / D.δ α) • Matrix.vecMulVec (D.a α) (D.b α) := rfl

/-- Residual matrix `X_r` after subtracting the first `r` rank-one terms. -/
def StepwiseDecomposition.residual {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (D : StepwiseDecomposition m n k) (r : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  X - ∑ β : Fin k, if (β : ℕ) < r then (1 / D.δ β) • Matrix.vecMulVec (D.a β) (D.b β) else 0

lemma StepwiseDecomposition.residual_zero {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (D : StepwiseDecomposition m n k) : D.residual X 0 = X := by
  simp [StepwiseDecomposition.residual]

lemma StepwiseDecomposition.residual_succ {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (D : StepwiseDecomposition m n k) (α : Fin k) :
    D.residual X (α.val + 1) =
      D.residual X α.val - (1 / D.δ α) • Matrix.vecMulVec (D.a α) (D.b α) := by
  let f : Fin k → Matrix (Fin m) (Fin n) ℝ :=
    fun β ↦ (1 / D.δ β) • Matrix.vecMulVec (D.a β) (D.b β)
  have hsum : (∑ β : Fin k, if (β : ℕ) < α.val + 1 then f β else 0) =
      (∑ β : Fin k, if (β : ℕ) < α.val then f β else 0) + f α := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_self α.val) h), add_comm]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl α.val)), zero_add]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hne : (β : ℕ) ≠ α.val := fun heq ↦ (Finset.mem_erase.mp hβ).1 (Fin.ext heq)
    simp [show (β : ℕ) < α.val + 1 ↔ (β : ℕ) < α.val by omega]
  change X - ∑ β : Fin k, (if (β : ℕ) < α.val + 1 then f β else 0) =
    (X - ∑ β : Fin k, if (β : ℕ) < α.val then f β else 0) - f α
  rw [hsum]; abel

lemma StepwiseDecomposition.residual_eq_tail {m n k : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : StepwiseDecomposition m n k} (hX : X = D.eval) (r : ℕ) :
    D.residual X r =
      ∑ β : Fin k, if r ≤ (β : ℕ) then (1 / D.δ β) • Matrix.vecMulVec (D.a β) (D.b β) else 0 := by
  rw [StepwiseDecomposition.residual, hX, StepwiseDecomposition.eval_def, sub_eq_iff_eq_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  by_cases hlt : (β : ℕ) < r
  · simp [hlt, Nat.not_le.mpr hlt]
  · simp [hlt, Nat.le_of_not_lt hlt]

/-- Predicate characterizing an ordered stepwise Euclidean SVD (`p = 2`) of `X` of rank `k`. -/
def IsOrderedSVD {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (D : StepwiseDecomposition m n k) : Prop :=
  X = D.eval ∧ k = X.rank ∧ (∀ α : Fin k, 0 < D.δ α) ∧ Antitone D.δ ∧
    (∀ α : Fin k, l2VecNorm (D.a α) = D.δ α ∧ l2VecNorm (D.b α) = D.δ α) ∧
    (∀ α : Fin k, D.δ α = spectralMatNorm (D.residual X α.val)) ∧
    (∀ {α β : Fin k}, β ≠ α → D.a β ⬝ᵥ D.a α = 0 ∧ D.b β ⬝ᵥ D.b α = 0) ∧
    (∀ α : Fin k, D.a α = D.residual X α.val *ᵥ l2Dual (D.b α) ∧
      D.b α = (D.residual X α.val)ᵀ *ᵥ l2Dual (D.a α) ∧
      D.δ α = l2Dual (D.a α) ⬝ᵥ (D.residual X α.val *ᵥ l2Dual (D.b α)))

/-- Predicate characterizing a stepwise Taxicab SVD (`p = 1`) of `X` of rank `k`. -/
def IsTaxicabSVD {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (D : StepwiseDecomposition m n k) : Prop :=
  X = D.eval ∧ k = X.rank ∧ (∀ α : Fin k, 0 < D.δ α) ∧
    (∀ α : Fin k, l1VecNorm (D.a α) = D.δ α ∧ l1VecNorm (D.b α) = D.δ α) ∧
    (∀ α : Fin k, D.δ α = grothendieckMatNorm (D.residual X α.val)) ∧
    (∀ {α β : Fin k}, β < α → l1Dual (D.a β) ⬝ᵥ D.a α = 0 ∧ l1Dual (D.b β) ⬝ᵥ D.b α = 0) ∧
    (∀ α : Fin k, D.a α = D.residual X α.val *ᵥ l1Dual (D.b α) ∧
      D.b α = (D.residual X α.val)ᵀ *ᵥ l1Dual (D.a α) ∧
      D.δ α = l1Dual (D.a α) ⬝ᵥ (D.residual X α.val *ᵥ l1Dual (D.b α)))

/-- Predicate characterizing a stepwise `l_1`-min SVD of `X` of rank `k` with consistent normalized
coordinate regressions. -/
def IsL1MinSVD {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (D : StepwiseDecomposition m n k) : Prop :=
  X = D.eval ∧ k = X.rank ∧ (∀ α : Fin k, 0 < D.δ α) ∧
    (∀ α : Fin k, D.δ α ^ 2 = l1VecNorm (D.a α) * l1VecNorm (D.b α)) ∧
    LinearIndependent ℝ D.a ∧ LinearIndependent ℝ D.b ∧
    (∀ (α : Fin k) (i : Fin m),
      IsL1MinCoeff ((1 / D.δ α) • D.b α) (D.residual X α.val i) (D.a α i)) ∧
    (∀ (α : Fin k) (j : Fin n),
      IsL1MinCoeff ((1 / D.δ α) • D.a α) (fun i ↦ D.residual X α.val i j) (D.b α j))

/-- Equivalence between normalized regression on `(1 / δ) • x` and scaled coefficient `c / δ`. -/
theorem isL1MinCoeff_smul_inv_iff {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    (x y : ι → ℝ) (c : ℝ) :
    IsL1MinCoeff ((1 / δ) • x) y c ↔ IsL1MinCoeff x y (c / δ) := by
  have h1 : ∀ t : ℝ, (t / δ) • x = t • ((1 / δ) • x) := fun t ↦ by
    rw [smul_smul]; congr 1; field_simp [hδ.ne']
  have h2 : ∀ t : ℝ, t • x = (t * δ) • ((1 / δ) • x) := fun t ↦ by
    rw [smul_smul]; congr 1; field_simp [hδ.ne']
  exact ⟨fun h β ↦ h1 c ▸ h2 β ▸ h (β * δ), fun h β ↦ (h1 c).symm ▸ (h1 β).symm ▸ h (β / δ)⟩

private lemma matrix_rank_eq_zero_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    X.rank = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Matrix.rank_zero⟩
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext i j
  have hi := congrFun (show X.mulVecLin (Pi.single j 1) = 0 by rw [h]; rfl) i
  rw [Matrix.zero_apply]
  simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, Pi.zero_apply] using hi

private lemma wedderburn_rank_reduction {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) (huv : u ⬝ᵥ (X *ᵥ v) ≠ 0) :
    (X - (1 / (u ⬝ᵥ (X *ᵥ v))) • Matrix.vecMulVec (X *ᵥ v) (Xᵀ *ᵥ u)).rank + 1 = X.rank := by
  let δ := u ⬝ᵥ (X *ᵥ v); let a := X *ᵥ v; let X' := X - (1 / δ) • Matrix.vecMulVec a (Xᵀ *ᵥ u)
  let P : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun y ↦ y - ((u ⬝ᵥ y) / δ) • a
      map_add' := fun y₁ y₂ ↦ by simp only [dotProduct_add, add_div, add_smul]; abel
      map_smul' := fun r y ↦ by
        simp only [dotProduct_smul, smul_eq_mul, mul_div_assoc, smul_sub, smul_smul,
          RingHom.id_apply] }
  have hcomp : X'.mulVecLin = P ∘ₗ X.mulVecLin := by
    ext x i; simp only [X', P, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, mulVec_vecMulVec,
      dotProduct_transpose_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a]; ring
  let Pr := P.domRestrict (LinearMap.range X.mulVecLin)
  have hrange : LinearMap.range X'.mulVecLin = LinearMap.range Pr := by
    rw [hcomp, LinearMap.range_comp]; ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, Pr, LinearMap.domRestrict_apply]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ ↦ ⟨⟨X.mulVecLin x, x, rfl⟩, h⟩,
      fun ⟨⟨_, x, rfl⟩, h⟩ ↦ ⟨X.mulVecLin x, ⟨x, rfl⟩, h⟩⟩
  have ha_mem : a ∈ LinearMap.range X.mulVecLin := ⟨v, rfl⟩
  have hker : LinearMap.ker Pr = Submodule.span ℝ {⟨a, ha_mem⟩} := by
    ext ⟨y, hy⟩
    simp only [LinearMap.mem_ker, Pr, LinearMap.domRestrict_apply, Submodule.mem_span_singleton,
      Subtype.ext_iff]
    refine ⟨fun hPy ↦ ⟨(u ⬝ᵥ y) / δ, (sub_eq_zero.mp hPy).symm⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    rw [← hc]
    change c • a - ((u ⬝ᵥ (c • a)) / δ) • a = 0
    rw [dotProduct_smul, smul_eq_mul, show u ⬝ᵥ a = δ from rfl, mul_div_assoc, div_self huv,
      mul_one, sub_self]
  have ha_ne : (⟨a, ha_mem⟩ : LinearMap.range X.mulVecLin) ≠ 0 := fun h0 ↦ huv <| by
    have : a = 0 := congrArg Subtype.val h0; change u ⬝ᵥ a = 0; rw [this, dotProduct_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker Pr
  rw [← hrange, hker, finrank_span_singleton ha_ne] at hrn; simpa only [Matrix.rank] using hrn

/-- Construction of an `IsOrderedSVD` from `Matrix.exists_orderedThinSVD` (`CompactSVD`). -/
theorem exists_isOrderedSVD {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ D : StepwiseDecomposition m n X.rank, IsOrderedSVD X D := by
  obtain ⟨C, hC⟩ := Matrix.exists_orderedThinSVD X
  let k := X.rank
  have hk_le : k ≤ min m n := le_min
    (by simpa only [Fintype.card_fin] using X.rank_le_card_height)
    (by simpa only [Fintype.card_fin] using X.rank_le_card_width)
  let u : Fin k → Fin m → ℝ := fun α i ↦ C.U i (Fin.castLE hk_le α)
  let v : Fin k → Fin n → ℝ := fun α j ↦ C.V j (Fin.castLE hk_le α)
  let D : StepwiseDecomposition m n k :=
    { a := fun α ↦ C.s (Fin.castLE hk_le α) • u α
      b := fun α ↦ C.s (Fin.castLE hk_le α) • v α
      δ := fun α ↦ C.s (Fin.castLE hk_le α) }
  have hδ_pos : ∀ α : Fin k, 0 < D.δ α := fun α ↦
    (hC.singularValues_pos_iff_lt_rank (Fin.castLE hk_le α)).mpr α.isLt
  have hu_ortho : ∀ α β : Fin k, u α ⬝ᵥ u β = if α = β then 1 else 0 := fun α β ↦ by
    have h := hC.1.dotProduct_col_U (Fin.castLE hk_le α) (Fin.castLE hk_le β)
    by_cases heq : α = β
    · subst heq; simpa using h
    · rw [ite_eq_right_iff.mpr fun e ↦ absurd (Fin.ext (by
        simpa [Fin.val_castLE] using congrArg Fin.val e)) heq] at h
      simpa [heq] using h
  have hv_ortho : ∀ α β : Fin k, v α ⬝ᵥ v β = if α = β then 1 else 0 := fun α β ↦ by
    have h := hC.1.dotProduct_col_V (Fin.castLE hk_le α) (Fin.castLE hk_le β)
    by_cases heq : α = β
    · subst heq; simpa using h
    · rw [ite_eq_right_iff.mpr fun e ↦ absurd (Fin.ext (by
        simpa [Fin.val_castLE] using congrArg Fin.val e)) heq] at h
      simpa [heq] using h
  have hnorm_of : ∀ {p : ℕ} (w : Fin p → ℝ), w ⬝ᵥ w = 1 → ∀ s : ℝ,
      0 < s → l2VecNorm (s • w) = s := fun w hw s hs ↦
    (sq_eq_sq₀ (l2VecNorm_nonneg _) hs.le).mp <| by
      rw [l2VecNorm_sq_eq_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hw]; ring
  have ha_norm : ∀ α : Fin k, l2VecNorm (D.a α) = D.δ α := fun α ↦
    hnorm_of (u α) (by simpa using hu_ortho α α) (D.δ α) (hδ_pos α)
  have hb_norm : ∀ α : Fin k, l2VecNorm (D.b α) = D.δ α := fun α ↦
    hnorm_of (v α) (by simpa using hv_ortho α α) (D.δ α) (hδ_pos α)
  have hX_eval : X = D.eval := by
    rw [hC.1.eq_sum_smul_vecMulVec, StepwiseDecomposition.eval_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (min m n) ↦ (i : ℕ) < k)]
    have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) ↦ ¬ (i : ℕ) < k),
        C.s i • Matrix.vecMulVec (fun r ↦ C.U r i) (fun c ↦ C.V c i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [le_antisymm (le_of_not_gt (by rw [hC.singularValues_pos_iff_lt_rank i]; exact
          (Finset.mem_filter.mp hi).2)) (hC.1.2.2.1 i), zero_smul]
    rw [htail, add_zero]; symm
    refine Finset.sum_bij (fun α _ ↦ Fin.castLE hk_le α)
      (fun α _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.val_castLE] using congrArg Fin.val h))
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun α _ ↦ by
        ext r c; have hne : D.δ α ≠ 0 := (hδ_pos α).ne'
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, D, u, v]
        field_simp [hne]
  have hdual_a : ∀ α : Fin k, l2Dual (D.a α) = u α := fun α ↦ by
    have hs : C.s (Fin.castLE hk_le α) ≠ 0 := (hδ_pos α).ne'
    ext i; rw [l2Dual_apply, ha_norm α]; simp only [D, Pi.smul_apply, smul_eq_mul]
    field_simp [hs]
  have hdual_b : ∀ α : Fin k, l2Dual (D.b α) = v α := fun α ↦ by
    have hs : C.s (Fin.castLE hk_le α) ≠ 0 := (hδ_pos α).ne'
    ext j; rw [l2Dual_apply, hb_norm α]; simp only [D, Pi.smul_apply, smul_eq_mul]
    field_simp [hs]
  have horth : ∀ {α β : Fin k}, β ≠ α → D.a β ⬝ᵥ D.a α = 0 ∧ D.b β ⬝ᵥ D.b α = 0 :=
    fun {α β} hβα ↦ by
      simp [D, smul_dotProduct, dotProduct_smul, smul_eq_mul, hu_ortho β α, hv_ortho β α, hβα]
  have htrans : ∀ α : Fin k, D.a α = D.residual X α.val *ᵥ l2Dual (D.b α) ∧
      D.b α = (D.residual X α.val)ᵀ *ᵥ l2Dual (D.a α) ∧
      D.δ α = l2Dual (D.a α) ⬝ᵥ (D.residual X α.val *ᵥ l2Dual (D.b α)) := fun α ↦ by
    rw [StepwiseDecomposition.residual_eq_tail hX_eval α.val, hdual_a α, hdual_b α]
    have ha_eq : (∑ β : Fin k, if α.val ≤ (β : ℕ) then
        (1 / D.δ β) • Matrix.vecMulVec (D.a β) (D.b β) else 0) *ᵥ v α = D.a α := by
      rw [Matrix.sum_mulVec, Finset.sum_eq_single α]
      · simp only [le_refl, ↓reduceIte, Matrix.smul_mulVec, mulVec_vecMulVec]
        rw [show D.b α ⬝ᵥ v α = D.δ α from by
          simp [D, smul_dotProduct, smul_eq_mul, hv_ortho α α], smul_smul,
          one_div_mul_cancel (hδ_pos α).ne', one_smul]
      · intro β _ hβα; split_ifs
        · rw [Matrix.smul_mulVec, mulVec_vecMulVec, show D.b β ⬝ᵥ v α = 0 from by
            simp [D, smul_dotProduct, smul_eq_mul, hv_ortho β α, hβα], zero_smul, smul_zero]
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    have hb_eq : (∑ β : Fin k, if α.val ≤ (β : ℕ) then
        (1 / D.δ β) • Matrix.vecMulVec (D.a β) (D.b β) else 0)ᵀ *ᵥ u α = D.b α := by
      rw [Matrix.transpose_sum, Matrix.sum_mulVec, Finset.sum_eq_single α]
      · simp only [le_refl, ↓reduceIte, Matrix.transpose_smul, Matrix.transpose_vecMulVec,
          Matrix.smul_mulVec, mulVec_vecMulVec]
        rw [show D.a α ⬝ᵥ u α = D.δ α from by
          simp [D, smul_dotProduct, smul_eq_mul, hu_ortho α α], smul_smul,
          one_div_mul_cancel (hδ_pos α).ne', one_smul]
      · intro β _ hβα; split_ifs
        · simp only [Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.smul_mulVec,
            mulVec_vecMulVec]
          rw [show D.a β ⬝ᵥ u α = 0 from by
            simp [D, smul_dotProduct, smul_eq_mul, hu_ortho β α, hβα], zero_smul, smul_zero]
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨ha_eq.symm, hb_eq.symm, ?_⟩
    rw [ha_eq, ← hdual_a α, l2Dual_dotProduct_self (fun h0 ↦ by
      have := ha_norm α; rw [h0, (l2VecNorm_eq_zero_iff 0).mpr rfl] at this; linarith [hδ_pos α]),
      ha_norm α]
  have hspec : ∀ α : Fin k, D.δ α = spectralMatNorm (D.residual X α.val) := fun α ↦ by
    let R := D.residual X α.val
    have hle : spectralMatNorm R ≤ D.δ α := spectralMatNorm_le_of_forall (hδ_pos α).le fun x ↦
      (sq_le_sq₀ (l2VecNorm_nonneg _) (mul_nonneg (hδ_pos α).le (l2VecNorm_nonneg x))).mp <| by
        have hRx : R *ᵥ x = ∑ β : Fin k,
            (if α.val ≤ (β : ℕ) then D.δ β * (v β ⬝ᵥ x) else 0) • u β := by
          dsimp [R]; rw [StepwiseDecomposition.residual_eq_tail hX_eval α.val, Matrix.sum_mulVec]
          refine Finset.sum_congr rfl fun β _ ↦ ?_; split_ifs
          · rw [Matrix.smul_mulVec, mulVec_vecMulVec, show D.a β = D.δ β • u β from rfl,
              smul_smul, smul_smul]
            congr 1; simp only [D, smul_dotProduct, smul_eq_mul]; field_simp [(hδ_pos β).ne']
          · simp
        have hRx_sq : l2VecNorm (R *ᵥ x) ^ 2 =
            ∑ β : Fin k, (if α.val ≤ (β : ℕ) then D.δ β * (v β ⬝ᵥ x) else 0) ^ 2 := by
          rw [l2VecNorm_sq_eq_dotProduct, hRx, sum_dotProduct]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [smul_dotProduct, dotProduct_sum, smul_eq_mul, Finset.sum_eq_single β]
          · by_cases hleβ : α.val ≤ (β : ℕ)
            · simp [hleβ, dotProduct_smul, smul_eq_mul, hu_ortho β β, sq]
            · simp [hleβ]
          · intro β' _ hne
            by_cases hleβ' : α.val ≤ (β' : ℕ)
            · simp [hleβ', dotProduct_smul, smul_eq_mul, hu_ortho β β', hne.symm]
            · simp [hleβ']
          · intro h; exact absurd (Finset.mem_univ _) h
        have hbound : l2VecNorm (R *ᵥ x) ^ 2 ≤ D.δ α ^ 2 * ∑ β : Fin k, (v β ⬝ᵥ x) ^ 2 := by
          rw [hRx_sq, Finset.mul_sum]; refine Finset.sum_le_sum fun β _ ↦ ?_; split_ifs with hleβ
          · rw [mul_pow]; exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (hδ_pos β).le (hC.2 hleβ) 2) (sq_nonneg _)
          · rw [zero_pow (by norm_num)]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
        rw [mul_pow]
        exact hbound.trans (mul_le_mul_of_nonneg_left (bessel_sum_sq_dotProduct_le v hv_ortho x)
          (sq_nonneg _))
    have hge : D.δ α ≤ spectralMatNorm R := by
      have hm := spectralMatNorm_mulVec_le R (l2Dual (D.b α))
      rw [← (htrans α).1, ha_norm α, l2VecNorm_l2Dual (fun h0 ↦ by
        have := hb_norm α; rw [h0, (l2VecNorm_eq_zero_iff 0).mpr rfl] at this
        linarith [hδ_pos α])] at hm
      simpa only [mul_one] using hm
    exact le_antisymm hge hle
  exact ⟨D, hX_eval, rfl, hδ_pos, fun _ _ h ↦ hC.2 h, fun α ↦ ⟨ha_norm α, hb_norm α⟩, hspec,
    horth, htrans⟩

private lemma residual_succ_eq_self {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (D : StepwiseDecomposition m n k) {r : ℕ} (hr : k ≤ r) :
    D.residual X (r + 1) = D.residual X r := by
  simp only [StepwiseDecomposition.residual]; congr 1
  exact Finset.sum_congr rfl fun β _ ↦ by
    simp [show (β : ℕ) < r + 1 ↔ (β : ℕ) < r by omega]

private lemma isTaxicabSVD_residual_annihilates_left {m n k : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {D : StepwiseDecomposition m n k}
    (hD : IsTaxicabSVD X D) {v : Fin m → ℝ} (hv : Xᵀ *ᵥ v = 0) :
    (∀ r : ℕ, (D.residual X r)ᵀ *ᵥ v = 0) ∧ (∀ α : Fin k, v ⬝ᵥ D.a α = 0) := by
  have hres : ∀ r : ℕ, (D.residual X r)ᵀ *ᵥ v = 0 := fun r ↦ by
    induction r with
    | zero => rw [StepwiseDecomposition.residual_zero]; exact hv
    | succ r ih =>
      by_cases hr : r < k
      · let α : Fin k := ⟨r, hr⟩
        have hdot : v ⬝ᵥ D.a α = 0 := by
          rw [(hD.2.2.2.2.2.2 α).1, ← dotProduct_transpose_mulVec, ih, zero_dotProduct]
        change (D.residual X (α.val + 1))ᵀ *ᵥ v = 0
        rw [StepwiseDecomposition.residual_succ, Matrix.transpose_sub, Matrix.transpose_smul,
          Matrix.transpose_vecMulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, mulVec_vecMulVec,
          dotProduct_comm _ v, hdot, ih, zero_smul, smul_zero, sub_zero]
      · rw [residual_succ_eq_self X D (le_of_not_gt hr)]; exact ih
  exact ⟨hres, fun α ↦ by
    rw [(hD.2.2.2.2.2.2 α).1, ← dotProduct_transpose_mulVec, hres α.val, zero_dotProduct]⟩

private lemma isTaxicabSVD_residual_annihilates_right {m n k : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {D : StepwiseDecomposition m n k}
    (hD : IsTaxicabSVD X D) {w : Fin n → ℝ} (hw : X *ᵥ w = 0) :
    (∀ r : ℕ, D.residual X r *ᵥ w = 0) ∧ (∀ α : Fin k, D.b α ⬝ᵥ w = 0) := by
  have hres : ∀ r : ℕ, D.residual X r *ᵥ w = 0 := fun r ↦ by
    induction r with
    | zero => rw [StepwiseDecomposition.residual_zero]; exact hw
    | succ r ih =>
      by_cases hr : r < k
      · let α : Fin k := ⟨r, hr⟩
        have hdot : D.b α ⬝ᵥ w = 0 := by
          rw [(hD.2.2.2.2.2.2 α).2.1, dotProduct_transpose_mulVec, ih, dotProduct_zero]
        change D.residual X (α.val + 1) *ᵥ w = 0
        rw [StepwiseDecomposition.residual_succ, Matrix.sub_mulVec, Matrix.smul_mulVec,
          mulVec_vecMulVec, hdot, ih, zero_smul, smul_zero, sub_zero]
      · rw [residual_succ_eq_self X D (le_of_not_gt hr)]; exact ih
  exact ⟨hres, fun α ↦ by
    rw [(hD.2.2.2.2.2.2 α).2.1, dotProduct_transpose_mulVec, hres α.val, dotProduct_zero]⟩

private lemma exists_isTaxicabSVD_of_rank {m n : ℕ} :
    ∀ (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ), X.rank = k →
      ∃ D : StepwiseDecomposition m n k, IsTaxicabSVD X D
  | 0, X, hrank => by
    refine ⟨⟨Fin.elim0, Fin.elim0, Fin.elim0⟩, ?_, hrank.symm, fun α ↦ Fin.elim0 α,
      fun α ↦ Fin.elim0 α, fun α ↦ Fin.elim0 α, fun {α} ↦ Fin.elim0 α, fun α ↦ Fin.elim0 α⟩
    rw [(matrix_rank_eq_zero_iff X).mp hrank, StepwiseDecomposition.eval_def]; simp
  | k + 1, X, hrank => by
    have hX : X ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hrank; omega
    have hδ₀_pos : 0 < grothendieckMatNorm X := grothendieckMatNorm_pos_of_ne_zero hX
    obtain ⟨a₀, b₀, ha₀_norm, hb₀_norm, ha₀_eq, hb₀_eq, hδ₀_eq⟩ := exists_tsvd_step_transition X
    let δ₀ := grothendieckMatNorm X
    let X' : Matrix (Fin m) (Fin n) ℝ := X - (1 / δ₀) • Matrix.vecMulVec a₀ b₀
    have hrank' : X'.rank = k := by
      have hw := wedderburn_rank_reduction X (l1Dual a₀) (l1Dual b₀)
        (by rw [hδ₀_eq]; exact hδ₀_pos.ne')
      have hstep : X - (1 / (l1Dual a₀ ⬝ᵥ (X *ᵥ l1Dual b₀))) •
          Matrix.vecMulVec (X *ᵥ l1Dual b₀) (Xᵀ *ᵥ l1Dual a₀) = X' := by
        rw [hδ₀_eq, ← ha₀_eq, ← hb₀_eq]
      rw [hstep, hrank] at hw; omega
    obtain ⟨D', hD'⟩ := exists_isTaxicabSVD_of_rank k X' hrank'
    let D : StepwiseDecomposition m n (k + 1) :=
      ⟨Fin.cons a₀ D'.a, Fin.cons b₀ D'.b, Fin.cons δ₀ D'.δ⟩
    have hX_eval : X = D.eval := by
      rw [StepwiseDecomposition.eval_def, Fin.sum_univ_succ,
        show ∑ i : Fin k, (1 / D.δ i.succ) • Matrix.vecMulVec (D.a i.succ) (D.b i.succ) = X' by
          simpa [D, StepwiseDecomposition.eval_def] using hD'.1.symm]
      change X = (1 / δ₀) • Matrix.vecMulVec a₀ b₀ + (X - (1 / δ₀) • Matrix.vecMulVec a₀ b₀); abel
    have hres_succ : ∀ r : ℕ, D.residual X (r + 1) = D'.residual X' r := fun r ↦ by
      simp only [StepwiseDecomposition.residual, Fin.sum_univ_succ]
      rw [show (if ((0 : Fin (k + 1)) : ℕ) < r + 1 then
            (1 / D.δ 0) • Matrix.vecMulVec (D.a 0) (D.b 0) else 0) =
            (1 / D.δ 0) • Matrix.vecMulVec (D.a 0) (D.b 0) by
          simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte],
        show ∑ i : Fin k, (if (i.succ : ℕ) < r + 1 then
          (1 / D.δ i.succ) • Matrix.vecMulVec (D.a i.succ) (D.b i.succ) else 0) =
          ∑ i : Fin k, (if (i : ℕ) < r then
            (1 / D'.δ i) • Matrix.vecMulVec (D'.a i) (D'.b i) else 0) from
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [Fin.val_succ, Nat.add_lt_add_iff_right]; rfl]
      change X - ((1 / δ₀) • Matrix.vecMulVec a₀ b₀ + _) = X' - _; dsimp [X']; abel
    have hX'T : X'ᵀ *ᵥ l1Dual a₀ = 0 := by
      dsimp [X']; rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec,
        Matrix.sub_mulVec, Matrix.smul_mulVec, mulVec_vecMulVec, dotProduct_comm _ (l1Dual a₀),
        l1Dual_dotProduct_self a₀, ha₀_norm, ← hb₀_eq, smul_smul, one_div_mul_cancel hδ₀_pos.ne',
        one_smul, sub_self]
    have hX'R : X' *ᵥ l1Dual b₀ = 0 := by
      dsimp [X']; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, mulVec_vecMulVec,
        dotProduct_comm b₀ (l1Dual b₀), l1Dual_dotProduct_self b₀, hb₀_norm, ← ha₀_eq,
        smul_smul, one_div_mul_cancel hδ₀_pos.ne', one_smul, sub_self]
    have hann_l := (isTaxicabSVD_residual_annihilates_left hD' hX'T).2
    have hann_r := (isTaxicabSVD_residual_annihilates_right hD' hX'R).2
    refine ⟨D, hX_eval, hrank.symm, Fin.cases hδ₀_pos hD'.2.2.1,
      Fin.cases ⟨ha₀_norm, hb₀_norm⟩ hD'.2.2.2.1,
      Fin.cases (by simp [D, StepwiseDecomposition.residual_zero, δ₀])
        (fun i ↦ by simpa only [D, Fin.cons_succ, Fin.val_succ, hres_succ i.val]
          using hD'.2.2.2.2.1 i),
      fun {α β} hβα ↦ by
        refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun α' hβα' ↦ ?_) α hβα
        refine Fin.cases (fun _ ↦ ⟨hann_l α', by rw [dotProduct_comm]; exact hann_r α'⟩)
          (fun β' hlt ↦ hD'.2.2.2.2.2.1 (Fin.succ_lt_succ_iff.mp hlt)) β hβα',
      Fin.cases (by simp only [D, Fin.cons_zero, Fin.val_zero,
          StepwiseDecomposition.residual_zero]; exact ⟨ha₀_eq, hb₀_eq, hδ₀_eq.symm⟩)
        (fun i ↦ by simpa only [D, Fin.cons_succ, Fin.val_succ, hres_succ i.val]
          using hD'.2.2.2.2.2.2 i)⟩

/-- Every real matrix `X : Matrix (Fin m) (Fin n) ℝ` admits a stepwise Taxicab SVD of length
`X.rank`. -/
theorem exists_isTaxicabSVD {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ D : StepwiseDecomposition m n X.rank, IsTaxicabSVD X D :=
  exists_isTaxicabSVD_of_rank X.rank X rfl

/-- Eq (19) for `p = 2`: `l2Proj (D.a α) (col j of X_α) = (D.b α j / D.δ α) • D.a α`. -/
theorem eq19_l2_proj_col {m n k : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : StepwiseDecomposition m n k} (hD : IsOrderedSVD X D) (α : Fin k) (j : Fin n) :
    l2Proj (D.a α) (fun i ↦ D.residual X α.val i j) = (D.b α j / D.δ α) • D.a α := by
  have ha_norm := (hD.2.2.2.2.1 α).1
  have hbj := congrFun (hD.2.2.2.2.2.2.2 α).2.1 j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, l2Dual_apply, ha_norm] at hbj
  have hδne : D.δ α ≠ 0 := (hD.2.2.1 α).ne'
  have hdot : D.a α ⬝ᵥ (fun i ↦ D.residual X α.val i j) = D.δ α * D.b α j := by
    rw [dotProduct, hbj, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hδne]
  rw [l2Proj_eq_smul, ha_norm, hdot]; congr 1; field_simp [hδne]

/-- Eq (19) for `p = 1`: `l1Proj (D.a α) (col j of X_α) = (D.b α j / D.δ α) • D.a α`. -/
theorem eq19_l1_proj_col {m n k : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : StepwiseDecomposition m n k} (hD : IsTaxicabSVD X D) (α : Fin k) (j : Fin n) :
    l1Proj (D.a α) (fun i ↦ D.residual X α.val i j) = (D.b α j / D.δ α) • D.a α := by
  have hbj := congrFun (hD.2.2.2.2.2.2 α).2.1 j
  have hdot : l1Dual (D.a α) ⬝ᵥ (fun i ↦ D.residual X α.val i j) = D.b α j := by
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hbj.symm
  rw [l1Proj_eq_smul, (hD.2.2.2.1 α).1, hdot]

/-- Eq (20), column energy: `‖X(, j)‖_2^2 = ∑ α, b_α(j)^2`. -/
theorem eq20_l2_col_energy {m n k : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : StepwiseDecomposition m n k} (hD : IsOrderedSVD X D) (j : Fin n) :
    l2VecNorm (fun i ↦ X i j) ^ 2 = ∑ α : Fin k, D.b α j ^ 2 := by
  have hcol : (fun i ↦ X i j) = ∑ α : Fin k, (D.b α j / D.δ α) • D.a α := by
    ext i; have hij := congrFun (congrFun hD.1 i) j
    simp only [StepwiseDecomposition.eval_def, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply] at hij ⊢
    rw [hij]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hcol, l2VecNorm_sq_eq_dotProduct, sum_dotProduct]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [dotProduct_sum, Finset.sum_eq_single α]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← l2VecNorm_sq_eq_dotProduct,
      (hD.2.2.2.2.1 α).1]; field_simp [(hD.2.2.1 α).ne']
  · intro β _ hβα; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      (hD.2.2.2.2.2.2.1 hβα.symm).1, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Eq (20), row energy: `‖X(i, )‖_2^2 = ∑ α, a_α(i)^2`. -/
theorem eq20_l2_row_energy {m n k : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : StepwiseDecomposition m n k} (hD : IsOrderedSVD X D) (i : Fin m) :
    l2VecNorm (fun j ↦ X i j) ^ 2 = ∑ α : Fin k, D.a α i ^ 2 := by
  have hrow : (fun j ↦ X i j) = ∑ α : Fin k, (D.a α i / D.δ α) • D.b α := by
    ext j; have hij := congrFun (congrFun hD.1 i) j
    simp only [StepwiseDecomposition.eval_def, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply] at hij ⊢
    rw [hij]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hrow, l2VecNorm_sq_eq_dotProduct, sum_dotProduct]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [dotProduct_sum, Finset.sum_eq_single α]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← l2VecNorm_sq_eq_dotProduct,
      (hD.2.2.2.2.1 α).2]; field_simp [(hD.2.2.1 α).ne']
  · intro β _ hβα; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      (hD.2.2.2.2.2.2.1 hβα.symm).2, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Eq (20), total Frobenius energy: `‖X‖_2^2 = ∑ α, δ_α^2`. -/
theorem eq20_l2_frobenius {m n k : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : StepwiseDecomposition m n k} (hD : IsOrderedSVD X D) :
    l2MatNorm X ^ 2 = ∑ α : Fin k, D.δ α ^ 2 := by
  rw [l2MatNorm_sq_eq_sum]
  calc ∑ i : Fin m, ∑ j : Fin n, X i j ^ 2
      = ∑ i : Fin m, ∑ α : Fin k, D.a α i ^ 2 := Finset.sum_congr rfl fun i _ ↦
        (l2VecNorm_sq_eq_sum (X i)).symm.trans (eq20_l2_row_energy hD i)
    _ = ∑ α : Fin k, ∑ i : Fin m, D.a α i ^ 2 := Finset.sum_comm
    _ = ∑ α : Fin k, D.δ α ^ 2 := Finset.sum_congr rfl fun α _ ↦ by
        rw [← l2VecNorm_sq_eq_sum, (hD.2.2.2.2.1 α).1]

/-- Eq (21), column bound for TSVD: `‖X(, j)‖_1 ≤ ∑ α, |b_α(j)|`. -/
theorem eq21_l1_col_le {m n k : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : StepwiseDecomposition m n k} (hD : IsTaxicabSVD X D) (j : Fin n) :
    l1VecNorm (fun i ↦ X i j) ≤ ∑ α : Fin k, |D.b α j| := by
  rw [l1VecNorm_eq_sum]
  calc ∑ i : Fin m, |X i j|
      = ∑ i : Fin m, |∑ α : Fin k, (1 / D.δ α) * (D.a α i * D.b α j)| :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hij := congrFun (congrFun hD.1 i) j
          simp only [StepwiseDecomposition.eval_def, Matrix.sum_apply, Matrix.smul_apply,
            Matrix.vecMulVec_apply, smul_eq_mul] at hij; rw [hij]
    _ ≤ ∑ i : Fin m, ∑ α : Fin k, |(1 / D.δ α) * (D.a α i * D.b α j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ α : Fin k, ((1 / D.δ α) * (∑ i : Fin m, |D.a α i|)) * |D.b α j| := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (hD.2.2.1 α)), mul_assoc]
    _ = ∑ α : Fin k, |D.b α j| := Finset.sum_congr rfl fun α _ ↦ by
        rw [← l1VecNorm_eq_sum, (hD.2.2.2.1 α).1, one_div_mul_cancel (hD.2.2.1 α).ne', one_mul]

/-- Eq (21), row bound for TSVD: `‖X(i, )‖_1 ≤ ∑ α, |a_α(i)|`. -/
theorem eq21_l1_row_le {m n k : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : StepwiseDecomposition m n k} (hD : IsTaxicabSVD X D) (i : Fin m) :
    l1VecNorm (fun j ↦ X i j) ≤ ∑ α : Fin k, |D.a α i| := by
  rw [l1VecNorm_eq_sum]
  calc ∑ j : Fin n, |X i j|
      = ∑ j : Fin n, |∑ α : Fin k, (1 / D.δ α) * (D.a α i * D.b α j)| :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hij := congrFun (congrFun hD.1 i) j
          simp only [StepwiseDecomposition.eval_def, Matrix.sum_apply, Matrix.smul_apply,
            Matrix.vecMulVec_apply, smul_eq_mul] at hij; rw [hij]
    _ ≤ ∑ j : Fin n, ∑ α : Fin k, |(1 / D.δ α) * (D.a α i * D.b α j)| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ α : Fin k, ((1 / D.δ α) * |D.a α i|) * ∑ j : Fin n, |D.b α j| := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (hD.2.2.1 α)), mul_assoc]
    _ = ∑ α : Fin k, |D.a α i| := Finset.sum_congr rfl fun α _ ↦ by
        rw [← l1VecNorm_eq_sum, (hD.2.2.2.1 α).2]; field_simp [(hD.2.2.1 α).ne']

/-- Weak Eq (21): `‖X‖_1 ≤ ∑ α, δ_α` holds unconditionally for any TSVD. -/
theorem eq21_l1_mat_le {m n k : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : StepwiseDecomposition m n k} (hD : IsTaxicabSVD X D) :
    l1MatNorm X ≤ ∑ α : Fin k, D.δ α := calc
  l1MatNorm X = ∑ i : Fin m, l1VecNorm (X i) :=
      Finset.sum_congr rfl fun i _ ↦ (l1VecNorm_eq_sum (X i)).symm
  _ ≤ ∑ i : Fin m, ∑ α : Fin k, |D.a α i| := Finset.sum_le_sum fun i _ ↦ eq21_l1_row_le hD i
  _ = ∑ α : Fin k, ∑ i : Fin m, |D.a α i| := Finset.sum_comm
  _ = ∑ α : Fin k, D.δ α :=
      Finset.sum_congr rfl fun α _ ↦ by rw [← l1VecNorm_eq_sum, (hD.2.2.2.1 α).1]

/-- Repaired Eq (21) under full support on the leading rank-one factors: if `k > 1`, `a 0` and
`b 0` have all entries nonzero, then `‖X‖_1 < ∑ α, δ_α`. -/
theorem eq21_l1_mat_lt_of_all_ne_zero {m n k : ℕ} (hk : 1 < k)
    {X : Matrix (Fin m) (Fin n) ℝ} {D : StepwiseDecomposition m n k} (hD : IsTaxicabSVD X D)
    (ha0 : ∀ i : Fin m, D.a ⟨0, by omega⟩ i ≠ 0)
    (hb0 : ∀ j : Fin n, D.b ⟨0, by omega⟩ j ≠ 0) :
    l1MatNorm X < ∑ α : Fin k, D.δ α := by
  let α₀ : Fin k := ⟨0, by omega⟩
  let R₁ : Matrix (Fin m) (Fin n) ℝ := (1 / D.δ α₀) • Matrix.vecMulVec (D.a α₀) (D.b α₀)
  let X₂ : Matrix (Fin m) (Fin n) ℝ := D.residual X 1
  have hX_split : X = R₁ + X₂ := by
    have hsucc := StepwiseDecomposition.residual_succ X D α₀
    rw [StepwiseDecomposition.residual_zero] at hsucc
    change X₂ = X - R₁ at hsucc; rw [hsucc]; abel
  have hR₁_norm : l1MatNorm R₁ = D.δ α₀ := by
    dsimp [R₁]; rw [l1MatNorm_smul, abs_of_pos (one_div_pos.mpr (hD.2.2.1 α₀)),
      l1MatNorm_vecMulVec, (hD.2.2.2.1 α₀).1, (hD.2.2.2.1 α₀).2]; field_simp [(hD.2.2.1 α₀).ne']
  have hX₂_le : l1MatNorm X₂ ≤ ∑ α : Fin k, if 1 ≤ (α : ℕ) then D.δ α else 0 := by
    dsimp [X₂]
    rw [StepwiseDecomposition.residual_eq_tail hD.1 1]
    calc l1MatNorm (∑ α : Fin k, if 1 ≤ (α : ℕ) then
          (1 / D.δ α) • Matrix.vecMulVec (D.a α) (D.b α) else 0)
        ≤ ∑ α : Fin k, l1MatNorm (if 1 ≤ (α : ℕ) then
            (1 / D.δ α) • Matrix.vecMulVec (D.a α) (D.b α) else 0) := by
          induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
          | empty => simp [l1MatNorm_def]
          | insert x s hxs ih =>
            rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
            exact (l1MatNorm_add_le _ _).trans (add_le_add_right ih _)
      _ = ∑ α : Fin k, if 1 ≤ (α : ℕ) then D.δ α else 0 := Finset.sum_congr rfl fun α _ ↦ by
          split_ifs with hα
          · rw [l1MatNorm_smul, abs_of_pos (one_div_pos.mpr (hD.2.2.1 α)), l1MatNorm_vecMulVec,
              (hD.2.2.2.1 α).1, (hD.2.2.2.1 α).2]; field_simp [(hD.2.2.1 α).ne']
          · simp [l1MatNorm_def]
  have hsum_split : ∑ α : Fin k, D.δ α =
      D.δ α₀ + ∑ α : Fin k, if 1 ≤ (α : ℕ) then D.δ α else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α₀)]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α₀),
      ite_eq_right_iff.mpr (fun h ↦ by simp [α₀] at h), zero_add]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hne0 : (α : ℕ) ≠ 0 := fun z ↦ (Finset.mem_erase.mp hα).1 (Fin.ext z)
    simp [Nat.one_le_iff_ne_zero.mpr hne0]
  by_contra hnot
  have hge_eq : l1MatNorm X = ∑ α : Fin k, D.δ α :=
    le_antisymm (eq21_l1_mat_le hD) (le_of_not_gt hnot)
  have hR₁X₂_eq : l1MatNorm X = l1MatNorm R₁ + l1MatNorm X₂ := by
    have := hX_split ▸ l1MatNorm_add_le R₁ X₂; linarith
  have hentry_eq : ∀ i j, |R₁ i j + X₂ i j| = |R₁ i j| + |X₂ i j| := by
    have hsum : ∑ i : Fin m, ∑ j : Fin n, |R₁ i j + X₂ i j| =
        ∑ i : Fin m, ∑ j : Fin n, (|R₁ i j| + |X₂ i j|) := by
      have h1 : ∑ i : Fin m, ∑ j : Fin n, |R₁ i j + X₂ i j| = l1MatNorm X := by
        rw [hX_split, l1MatNorm_def]; simp
      have h2 : ∑ i : Fin m, ∑ j : Fin n, (|R₁ i j| + |X₂ i j|) =
          l1MatNorm R₁ + l1MatNorm X₂ := by simp_rw [Finset.sum_add_distrib, ← l1MatNorm_def]
      rw [h1, h2, hR₁X₂_eq]
    exact fun i j ↦ (Finset.sum_eq_sum_iff_of_le (fun j' _ ↦ abs_add_le _ _)).mp
      ((Finset.sum_eq_sum_iff_of_le (fun i' _ ↦
        Finset.sum_le_sum fun j' _ ↦ abs_add_le _ _)).mp hsum i (Finset.mem_univ i)) j
      (Finset.mem_univ j)
  have hX₂_zero : X₂ = 0 := by
    have hX₂T : X₂ᵀ *ᵥ l1Dual (D.a α₀) = 0 := by
      have hb0_eq := (hD.2.2.2.2.2.2 α₀).2.1
      rw [StepwiseDecomposition.residual_zero] at hb0_eq
      have hsucc := StepwiseDecomposition.residual_succ X D α₀
      rw [StepwiseDecomposition.residual_zero] at hsucc
      change X₂ = X - R₁ at hsucc
      rw [hsucc, Matrix.transpose_sub, Matrix.sub_mulVec, ← hb0_eq,
        show R₁ᵀ = (1 / D.δ α₀) • Matrix.vecMulVec (D.b α₀) (D.a α₀) by
          ext i j; simp [R₁, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm],
        Matrix.smul_mulVec, mulVec_vecMulVec, dotProduct_comm _ (l1Dual (D.a α₀)),
        l1Dual_dotProduct_self (D.a α₀), (hD.2.2.2.1 α₀).1, smul_smul,
        one_div_mul_cancel (hD.2.2.1 α₀).ne', one_smul, sub_self]
    have hnonneg_all : ∀ j i, 0 ≤ Real.sign (D.a α₀ i) * Real.sign (D.b α₀ j) * X₂ i j := by
      intro j i
      have hsq : (R₁ i j + X₂ i j) ^ 2 = (|R₁ i j| + |X₂ i j|) ^ 2 := by
        rw [← sq_abs (R₁ i j + X₂ i j), hentry_eq i j]
      have hR_sign : 0 ≤ R₁ i j * X₂ i j := by
        have hsq' : R₁ i j * X₂ i j = |R₁ i j| * |X₂ i j| := by
          nlinarith [sq_abs (R₁ i j), sq_abs (X₂ i j)]
        rw [hsq']; positivity
      have hR_pos_sign : 0 < Real.sign (D.a α₀ i) * Real.sign (D.b α₀ j) * R₁ i j := by
        rw [show Real.sign (D.a α₀ i) * Real.sign (D.b α₀ j) * R₁ i j = (1 / D.δ α₀) *
            (Real.sign (D.a α₀ i) * D.a α₀ i) * (Real.sign (D.b α₀ j) * D.b α₀ j) by
          simp only [R₁, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]; ring,
          real_sign_mul_self, real_sign_mul_self]
        exact mul_pos (mul_pos (one_div_pos.mpr (hD.2.2.1 α₀)) (abs_pos.mpr (ha0 i)))
          (abs_pos.mpr (hb0 j))
      by_contra hneg; push Not at hneg
      have hneg_prod := mul_neg_of_pos_of_neg hR_pos_sign hneg
      have hsq_sign : ∀ r : ℝ, r ≠ 0 → Real.sign r * Real.sign r = 1 := fun r hr ↦ by
        rcases lt_or_gt_of_ne hr with h | h <;>
          [rw [Real.sign_of_neg h]; rw [Real.sign_of_pos h]] <;> norm_num
      rw [show (Real.sign (D.a α₀ i) * Real.sign (D.b α₀ j) * R₁ i j) *
            (Real.sign (D.a α₀ i) * Real.sign (D.b α₀ j) * X₂ i j) =
          (Real.sign (D.a α₀ i) * Real.sign (D.a α₀ i)) *
            (Real.sign (D.b α₀ j) * Real.sign (D.b α₀ j)) * (R₁ i j * X₂ i j) by ring,
        hsq_sign _ (ha0 i), hsq_sign _ (hb0 j), one_mul, one_mul] at hneg_prod
      linarith
    ext i j; have hj := congrFun hX₂T j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, l1Dual_apply, Pi.zero_apply] at hj
    have hsum0 : ∑ i' : Fin m, Real.sign (D.a α₀ i') * Real.sign (D.b α₀ j) * X₂ i' j = 0 := by
      rw [show (∑ i' : Fin m, Real.sign (D.a α₀ i') * Real.sign (D.b α₀ j) * X₂ i' j) =
          Real.sign (D.b α₀ j) * ∑ i' : Fin m, X₂ i' j * Real.sign (D.a α₀ i') by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ ↦ by ring, hj, mul_zero]
    have hi0 := ((Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hnonneg_all j i').mp hsum0) i
      (Finset.mem_univ i)
    have hsn : ∀ r : ℝ, r ≠ 0 → Real.sign r ≠ 0 := fun r hr ↦ by
      rcases lt_or_gt_of_ne hr with h | h <;>
        [rw [Real.sign_of_neg h]; rw [Real.sign_of_pos h]] <;> norm_num
    exact (mul_eq_zero.mp hi0).resolve_left (mul_ne_zero (hsn _ (ha0 i)) (hsn _ (hb0 j)))
  have hgroth0 : D.δ ⟨1, hk⟩ = grothendieckMatNorm X₂ := hD.2.2.2.2.1 ⟨1, hk⟩
  rw [hX₂_zero, (grothendieckMatNorm_eq_zero_iff 0).mpr rfl] at hgroth0; linarith [hD.2.2.1 ⟨1, hk⟩]

private lemma grothendieck_fin2_eq {M : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hupper : ∀ b₀ b₁ : Bool,
      |M 0 0 * (if b₀ then 1 else -1) + M 0 1 * (if b₁ then 1 else -1)| +
      |M 1 0 * (if b₀ then 1 else -1) + M 1 1 * (if b₁ then 1 else -1)| ≤ c)
    (b₀ b₁ : Bool)
    (heq : |M 0 0 * (if b₀ then 1 else -1) + M 0 1 * (if b₁ then 1 else -1)| +
      |M 1 0 * (if b₀ then 1 else -1) + M 1 1 * (if b₁ then 1 else -1)| = c) :
    grothendieckMatNorm M = c := by
  rw [grothendieckMatNorm_eq_max_right]
  have hval : ∀ v : Fin 2 → Bool, l1VecNorm (M *ᵥ pmOneVec v) =
      |M 0 0 * (if v 0 then 1 else -1) + M 0 1 * (if v 1 then 1 else -1)| +
      |M 1 0 * (if v 0 then 1 else -1) + M 1 1 * (if v 1 then 1 else -1)| := fun v ↦ by
    simp only [l1VecNorm_eq_sum, Fin.sum_univ_two, Matrix.mulVec, dotProduct, pmOneVec_apply]
  refine le_antisymm (Finset.sup'_le _ _ fun v _ ↦ ?_) ?_
  · rw [hval]; exact hupper (v 0) (v 1)
  · calc
      c = l1VecNorm (M *ᵥ pmOneVec ![b₀, b₁]) := by rw [hval]; exact heq.symm
      _ ≤ _ := Finset.le_sup' (fun v : Fin 2 → Bool ↦ l1VecNorm (M *ᵥ pmOneVec v))
          (Finset.mem_univ ![b₀, b₁])

/-- **Erratum witness (Section 6.1, item (a))**: on `X = !![3, 1; 1, -3]`, every step-1
Grothendieck-norm maximizer yields `δ_1 = 6` and `δ_2 = 20 / 3 > 6`. -/
theorem erratum_tsvd_ordering_counterexample :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, -3]
    grothendieckMatNorm X = 6 ∧
      ∀ (D : StepwiseDecomposition 2 2 2), IsTaxicabSVD X D → D.δ 0 < D.δ 1 := by
  intro X
  have hnorm : grothendieckMatNorm X = 6 := grothendieck_fin2_eq (M := X) (c := 6)
    (fun b₀ b₁ ↦ by cases b₀ <;> cases b₁ <;> norm_num [X]) true true (by norm_num [X])
  refine ⟨hnorm, fun D hD ↦ ?_⟩
  have hδ0 : D.δ 0 = 6 := by
    have h0 := hD.2.2.2.2.1 0; change D.δ 0 = grothendieckMatNorm (D.residual X 0) at h0
    rw [StepwiseDecomposition.residual_zero, hnorm] at h0; exact h0
  have ha0 : D.a 0 = X *ᵥ l1Dual (D.b 0) := by
    simpa [StepwiseDecomposition.residual_zero] using (hD.2.2.2.2.2.2 0).1
  have hb0 : D.b 0 = Xᵀ *ᵥ l1Dual (D.a 0) := by
    simpa [StepwiseDecomposition.residual_zero] using (hD.2.2.2.2.2.2 0).2.1
  let v := l1Dual (D.b 0)
  have hv0 : -1 ≤ v 0 ∧ v 0 ≤ 1 := abs_le.mp (abs_real_sign_le_one (D.b 0 0))
  have hv1 : -1 ≤ v 1 ∧ v 1 ≤ 1 := abs_le.mp (abs_real_sign_le_one (D.b 0 1))
  have ha_comp : D.a 0 = ![3 * v 0 + v 1, v 0 - 3 * v 1] := by
    rw [ha0]; ext i; fin_cases i <;>
      simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, X, l1Dual_apply]; ring
  have ha_sum : |3 * v 0 + v 1| + |v 0 - 3 * v 1| = 6 := by
    have hsum := (hD.2.2.2.1 0).1.trans hδ0
    rw [ha_comp, l1VecNorm_eq_sum, Fin.sum_univ_two] at hsum
    simpa using hsum
  have hv_cases : (v 0 = 1 ∧ v 1 = 1) ∨ (v 0 = -1 ∧ v 1 = -1) ∨
      (v 0 = 1 ∧ v 1 = -1) ∨ (v 0 = -1 ∧ v 1 = 1) := by
    rcases le_total 0 (3 * v 0 + v 1) with hA | hA <;>
      rcases le_total 0 (v 0 - 3 * v 1) with hB | hB <;>
      [rw [abs_of_nonneg hA, abs_of_nonneg hB] at ha_sum;
       rw [abs_of_nonneg hA, abs_of_nonpos hB] at ha_sum;
       rw [abs_of_nonpos hA, abs_of_nonneg hB] at ha_sum;
       rw [abs_of_nonpos hA, abs_of_nonpos hB] at ha_sum] <;>
      first | (left; exact ⟨by linarith, by linarith⟩) |
        (right; left; exact ⟨by linarith, by linarith⟩) |
        (right; right; left; exact ⟨by linarith, by linarith⟩) |
        (right; right; right; exact ⟨by linarith, by linarith⟩)
  have hX1_eq : D.residual X 1 = X - (1 / 6 : ℝ) • Matrix.vecMulVec (D.a 0) (D.b 0) := by
    have hsucc := StepwiseDecomposition.residual_succ X D 0
    change D.residual X 1 = D.residual X 0 - (1 / D.δ 0) • _ at hsucc
    rw [StepwiseDecomposition.residual_zero, hδ0] at hsucc; exact hsucc
  have h20 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      M = !![5 / 3, -(5 / 3); 5 / 3, -(5 / 3)] ∨ M = !![5 / 3, 5 / 3; -(5 / 3), -(5 / 3)] →
      grothendieckMatNorm M = 20 / 3 := by
    rintro M (rfl | rfl)
    · exact grothendieck_fin2_eq (c := 20 / 3) (fun b₀ b₁ ↦ by cases b₀ <;> cases b₁ <;> norm_num)
        true false (by norm_num)
    · exact grothendieck_fin2_eq (c := 20 / 3) (fun b₀ b₁ ↦ by cases b₀ <;> cases b₁ <;> norm_num)
        true true (by norm_num)
  have hX1_mem : D.residual X 1 = !![5 / 3, -(5 / 3); 5 / 3, -(5 / 3)] ∨
      D.residual X 1 = !![5 / 3, 5 / 3; -(5 / 3), -(5 / 3)] := by
    have hstep : ∀ (a₀ a₁ s₀ s₁ b₀' b₁' : ℝ), D.a 0 = ![a₀, a₁] → l1Dual (D.a 0) = ![s₀, s₁] →
        D.b 0 = ![b₀', b₁'] → D.residual X 1 =
          !![3 - a₀ * b₀' / 6, 1 - a₀ * b₁' / 6; 1 - a₁ * b₀' / 6, -3 - a₁ * b₁' / 6] := by
      intro a₀ a₁ s₀ s₁ b₀' b₁' ha _ hb
      rw [hX1_eq, ha, hb]; ext i j; fin_cases i <;> fin_cases j <;> simp [X] <;> ring
    rcases hv_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; have ha_v : D.a 0 = ![4, -2] := by rw [ha_comp, h0, h1]; norm_num
      have hda : l1Dual (D.a 0) = ![1, -1] := by
        rw [ha_v]; ext i; fin_cases i <;>
          [simp [l1Dual_apply, Real.sign_of_pos]; simp [l1Dual_apply, Real.sign_of_neg]]
      have hb_v : D.b 0 = ![2, 4] := by
        rw [hb0, hda]; ext j; fin_cases j <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, X] <;> norm_num
      rw [hstep _ _ _ _ _ _ ha_v hda hb_v]; norm_num
    · left; have ha_v : D.a 0 = ![-4, 2] := by rw [ha_comp, h0, h1]; norm_num
      have hda : l1Dual (D.a 0) = ![-1, 1] := by
        rw [ha_v]; ext i; fin_cases i <;>
          [simp [l1Dual_apply, Real.sign_of_neg]; simp [l1Dual_apply, Real.sign_of_pos]]
      have hb_v : D.b 0 = ![-2, -4] := by
        rw [hb0, hda]; ext j; fin_cases j <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, X] <;> norm_num
      rw [hstep _ _ _ _ _ _ ha_v hda hb_v]; norm_num
    · right; have ha_v : D.a 0 = ![2, 4] := by rw [ha_comp, h0, h1]; norm_num
      have hda : l1Dual (D.a 0) = ![1, 1] := by
        rw [ha_v]; ext i; fin_cases i <;> simp [l1Dual_apply, Real.sign_of_pos]
      have hb_v : D.b 0 = ![4, -2] := by
        rw [hb0, hda]; ext j; fin_cases j <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, X] <;> norm_num
      rw [hstep _ _ _ _ _ _ ha_v hda hb_v]; norm_num
    · right; have ha_v : D.a 0 = ![-2, -4] := by rw [ha_comp, h0, h1]; norm_num
      have hda : l1Dual (D.a 0) = ![-1, -1] := by
        rw [ha_v]; ext i; fin_cases i <;> simp [l1Dual_apply, Real.sign_of_neg]
      have hb_v : D.b 0 = ![-4, 2] := by
        rw [hb0, hda]; ext j; fin_cases j <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, X] <;> norm_num
      rw [hstep _ _ _ _ _ _ ha_v hda hb_v]; norm_num
  have hδ1 : D.δ 1 = 20 / 3 := (hD.2.2.2.2.1 1).trans (h20 _ hX1_mem)
  linarith

/-- **Erratum witness (Section 6.1, Eq (21))**: `X = !![5, 5; 5, 5; 1, -1]` has `X.rank = 2 > 1`,
all entries nonzero, and admits an ordered `IsTaxicabSVD` yet `‖X‖_1 = 22 = 20 + 2`. -/
theorem erratum_eq21_strict_counterexample :
    let X : Matrix (Fin 3) (Fin 2) ℝ := !![5, 5; 5, 5; 1, -1]
    X.rank = 2 ∧ (∀ i j, X i j ≠ 0) ∧
      ∃ D : StepwiseDecomposition 3 2 2,
        IsTaxicabSVD X D ∧ Antitone D.δ ∧ l1MatNorm X = ∑ α : Fin 2, D.δ α := by
  intro X
  let D : StepwiseDecomposition 3 2 2 :=
    ⟨![![10, 10, 0], ![0, 0, 2]], ![![10, 10], ![1, -1]], ![20, 2]⟩
  have hX_eval : X = D.eval := by
    ext i j; rw [StepwiseDecomposition.eval_def, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [X, D]
  have hX_rank : X.rank = 2 := by
    have hle : X.rank ≤ 2 := by simpa only [Fintype.card_fin] using X.rank_le_card_width
    let Y : Matrix (Fin 2) (Fin 2) ℝ := X.submatrix ![0, 2] id
    have hdet : Y.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [Y, X]
    have hY : Y.rank = 2 := by
      simpa only [Fintype.card_fin] using
        Matrix.rank_of_isUnit Y (Y.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))
    have hge : 2 ≤ X.rank := hY.symm.trans_le (Matrix.rank_submatrix_le X ![0, 2] id)
    omega
  have hres0 := D.residual_zero X
  have hres1 : D.residual X 1 = !![0, 0; 0, 0; 1, -1] := by
    have hsucc := StepwiseDecomposition.residual_succ X D 0
    change D.residual X 1 = D.residual X 0 - (1 / D.δ 0) • _ at hsucc
    rw [hsucc, hres0]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [X, D]
  have hgroth_32 : ∀ (M : Matrix (Fin 3) (Fin 2) ℝ) (c : ℝ),
      (∀ b₀ b₁ : Bool, |M 0 0 * (if b₀ then 1 else -1) + M 0 1 * (if b₁ then 1 else -1)| +
        |M 1 0 * (if b₀ then 1 else -1) + M 1 1 * (if b₁ then 1 else -1)| +
        |M 2 0 * (if b₀ then 1 else -1) + M 2 1 * (if b₁ then 1 else -1)| ≤ c) →
      ∀ b₀ b₁ : Bool, (|M 0 0 * (if b₀ then 1 else -1) + M 0 1 * (if b₁ then 1 else -1)| +
        |M 1 0 * (if b₀ then 1 else -1) + M 1 1 * (if b₁ then 1 else -1)| +
        |M 2 0 * (if b₀ then 1 else -1) + M 2 1 * (if b₁ then 1 else -1)| = c) →
      grothendieckMatNorm M = c := by
    intro M c hup b₀ b₁ heq
    rw [grothendieckMatNorm_eq_max_right]
    have hval : ∀ v : Fin 2 → Bool, l1VecNorm (M *ᵥ pmOneVec v) =
        |M 0 0 * (if v 0 then 1 else -1) + M 0 1 * (if v 1 then 1 else -1)| +
        |M 1 0 * (if v 0 then 1 else -1) + M 1 1 * (if v 1 then 1 else -1)| +
        |M 2 0 * (if v 0 then 1 else -1) + M 2 1 * (if v 1 then 1 else -1)| := fun v ↦ by
      simp only [l1VecNorm_eq_sum, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.mulVec,
        dotProduct, pmOneVec_apply, add_assoc]
    refine le_antisymm (Finset.sup'_le _ _ fun v _ ↦ ?_) ?_
    · rw [hval]; exact hup (v 0) (v 1)
    · calc
        c = l1VecNorm (M *ᵥ pmOneVec ![b₀, b₁]) := by rw [hval]; exact heq.symm
        _ ≤ _ := Finset.le_sup' (fun v : Fin 2 → Bool ↦ l1VecNorm (M *ᵥ pmOneVec v))
            (Finset.mem_univ ![b₀, b₁])
  have hgroth0 : grothendieckMatNorm X = 20 := hgroth_32 X 20
    (fun b₀ b₁ ↦ by cases b₀ <;> cases b₁ <;> norm_num [X]) true true (by norm_num [X])
  have hgroth1 : grothendieckMatNorm (D.residual X 1) = 2 := by
    rw [hres1]; exact hgroth_32 _ 2 (fun b₀ b₁ ↦ by cases b₀ <;> cases b₁ <;> norm_num)
      true false (by norm_num)
  have hs10 : Real.sign (10 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
  have hs2 : Real.sign (2 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
  have hs1 : Real.sign (1 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
  have hsm1 : Real.sign (-1 : ℝ) = -1 := Real.sign_of_neg (by norm_num)
  have htsvd : IsTaxicabSVD X D := by
    refine ⟨hX_eval, hX_rank.symm, fun α ↦ by fin_cases α <;> norm_num [D],
      fun α ↦ by fin_cases α <;> constructor <;>
        simp [l1VecNorm_eq_sum, Fin.sum_univ_three, Fin.sum_univ_two, D] <;> norm_num,
      fun α ↦ by fin_cases α <;> [change D.δ 0 = grothendieckMatNorm (D.residual X 0);
        change D.δ 1 = grothendieckMatNorm (D.residual X 1)] <;>
        [rw [hres0, hgroth0]; rw [hgroth1]] <;> norm_num [D],
      fun {α β} hβα ↦ by
        fin_cases α <;> fin_cases β <;> try exact absurd hβα (by decide)
        constructor <;> simp [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, l1Dual_apply, D],
      fun α ↦ ?_⟩
    fin_cases α
    · rw [hres0]; refine ⟨?_, ?_, ?_⟩
      · ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, l1Dual_apply, X, D, hs10] <;> norm_num
      · ext j; fin_cases j <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, l1Dual_apply, X, D, hs10] <;>
          norm_num
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, l1Dual_apply,
          X, D, hs10]; norm_num
    · rw [hres1]; refine ⟨?_, ?_, ?_⟩
      · ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, l1Dual_apply, D, hs1, hsm1];
          norm_num
      · ext j; fin_cases j <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, l1Dual_apply, D, hs2]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, l1Dual_apply, D,
          hs2, hs1, hsm1]; norm_num
  refine ⟨hX_rank, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [X], D, htsvd, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [D]
  · simp [l1MatNorm_def, Fin.sum_univ_three, Fin.sum_univ_two, X, D]; norm_num

/-- **Erratum witness (Section 6.2, Eq (23))**: on `X = Matrix.diagonal ![9, 0]`, combining
`X = (1 / δ_1) • a_1 b_1ᵀ` with unscaled coordinate regressions `IsL1MinCoeff b_1 (X i) (a_1 i)`
and `δ_1^2 = ‖a_1‖_1 ‖b_1‖_1` has no solution. -/
theorem erratum_eq23_inconsistent :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![9, 0]
    ¬ ∃ (δ₁ : ℝ) (a₁ b₁ : Fin 2 → ℝ), 0 < δ₁ ∧ X = (1 / δ₁) • Matrix.vecMulVec a₁ b₁ ∧
      δ₁ ^ 2 = l1VecNorm a₁ * l1VecNorm b₁ ∧
      (∀ i : Fin 2, IsL1MinCoeff b₁ (X i) (a₁ i)) ∧
      (∀ j : Fin 2, IsL1MinCoeff a₁ (fun i ↦ X i j) (b₁ j)) := by
  intro X ⟨δ₁, a₁, b₁, hδ, hX, hδsq, ha_min, hb_min⟩
  have h00 : (9 : ℝ) = (1 / δ₁) * (a₁ 0 * b₁ 0) := by
    simpa [X, Matrix.diagonal_apply, Matrix.vecMulVec_apply] using congrFun (congrFun hX 0) 0
  have ha0 : a₁ 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, mul_zero] at h00; norm_num at h00
  have hb0 : b₁ 0 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, mul_zero] at h00; norm_num at h00
  have ha1 : a₁ 1 = 0 := by
    have hle := ha_min 1 0; have hX1 : X 1 = 0 := by ext j; fin_cases j <;> simp [X]
    rw [hX1] at hle
    simp only [sub_zero, zero_smul, zero_sub, l1VecNorm_eq_sum, Fin.sum_univ_two, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, abs_neg, abs_zero, add_zero] at hle
    have hprod0 : |a₁ 1 * b₁ 0| = 0 := by
      linarith [abs_nonneg (a₁ 1 * b₁ 0), abs_nonneg (a₁ 1 * b₁ 1)]
    exact (mul_eq_zero.mp (abs_eq_zero.mp hprod0)).resolve_right hb0
  have hb1 : b₁ 1 = 0 := by
    have hle := hb_min 1 0
    have hX1 : (fun i : Fin 2 ↦ X i 1) = 0 := by ext i; fin_cases i <;> simp [X]
    rw [hX1] at hle
    simp only [sub_zero, zero_smul, zero_sub, l1VecNorm_eq_sum, Fin.sum_univ_two, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, abs_neg, abs_zero, add_zero] at hle
    have hprod0 : |b₁ 1 * a₁ 0| = 0 := by
      linarith [abs_nonneg (b₁ 1 * a₁ 0), abs_nonneg (b₁ 1 * a₁ 1)]
    exact (mul_eq_zero.mp (abs_eq_zero.mp hprod0)).resolve_right ha0
  have hprod : a₁ 0 * b₁ 0 = 9 := by
    have hle := ha_min 0 (9 / b₁ 0)
    rw [l1VecNorm_eq_sum, l1VecNorm_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two] at hle
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, X, Matrix.diagonal_apply, hb1, mul_zero,
      sub_zero, ↓reduceIte, Matrix.cons_val_zero, zero_ne_one, abs_zero, add_zero] at hle
    rw [show 9 - 9 / b₁ 0 * b₁ 0 = 0 by field_simp [hb0]; ring, abs_zero] at hle
    linarith [abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))]
  have hnorm_ab : l1VecNorm a₁ * l1VecNorm b₁ = 9 := by
    rw [l1VecNorm_eq_sum, l1VecNorm_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, ha1, hb1]
    simp only [abs_zero, add_zero]; rw [← abs_mul, hprod]; norm_num
  rw [hnorm_ab] at hδsq; have hδ3 : δ₁ = 3 := by nlinarith
  rw [hδ3, hprod] at h00; norm_num at h00

end Section6Decompositions

section Section6Example4

/-- The `2 × 2` sparse diagonal matrix `Diag(9, 1)` of Example 4. -/
def example4X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![9, 1]

lemma example4X_def : example4X = Matrix.diagonal ![9, 1] := rfl

/-- Standard decomposition `9 e_1 e_1ᵀ + e_2 e_2ᵀ` of `example4X`. -/
def example4StdDecomp : StepwiseDecomposition 2 2 2 :=
  ⟨![![9, 0], ![0, 1]], ![![9, 0], ![0, 1]], ![9, 1]⟩

/-- TSVD decomposition `u_1 u_1ᵀ / 10 + u_2 u_2ᵀ / 3.6` of `example4X`. -/
def example4TSVDDecomp : StepwiseDecomposition 2 2 2 :=
  ⟨![![9, 1], ![9 / 5, -(9 / 5)]], ![![9, 1], ![9 / 5, -(9 / 5)]], ![10, 18 / 5]⟩

private lemma example4X_rank : example4X.rank = 2 := by
  have hdet : example4X.det ≠ 0 := by
    rw [example4X_def, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit example4X
    (example4X.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))

private lemma example4Std_eval : example4X = example4StdDecomp.eval := by
  ext i j; rw [StepwiseDecomposition.eval_def, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [example4X, example4StdDecomp, Matrix.diagonal_apply]

/-- Example 4(a): `example4StdDecomp` is both an `IsOrderedSVD` and an `IsL1MinSVD`. -/
theorem example4a_svd_and_l1minSVD :
    IsOrderedSVD example4X example4StdDecomp ∧ IsL1MinSVD example4X example4StdDecomp := by
  have hres0 := example4StdDecomp.residual_zero example4X
  have hres1 : example4StdDecomp.residual example4X 1 = Matrix.diagonal ![0, 1] := by
    have hsucc := StepwiseDecomposition.residual_succ example4X example4StdDecomp 0
    change example4StdDecomp.residual example4X 1 =
      example4StdDecomp.residual example4X 0 - (1 / example4StdDecomp.δ 0) • _ at hsucc
    rw [hsucc, hres0]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [example4X, example4StdDecomp, Matrix.diagonal_apply]
  have hord : IsOrderedSVD example4X example4StdDecomp := by
    refine ⟨example4Std_eval, example4X_rank.symm,
      fun α ↦ by fin_cases α <;> norm_num [example4StdDecomp],
      fun α β h ↦ by fin_cases α <;> fin_cases β <;>
        first | exact absurd h (by decide) | norm_num [example4StdDecomp],
      (fun α ↦ by
        fin_cases α
        · constructor <;> simp [l2VecNorm_eq_sqrt_sum, Fin.sum_univ_two, example4StdDecomp]
        · constructor <;> simp [l2VecNorm_eq_sqrt_sum, Fin.sum_univ_two, example4StdDecomp]),
      ?_, fun {α β} h ↦ by fin_cases α <;> fin_cases β <;> first | exact absurd rfl h |
        (constructor <;> simp [dotProduct, Fin.sum_univ_two, example4StdDecomp]), ?_⟩
    · intro α; fin_cases α
      · change example4StdDecomp.δ 0 = spectralMatNorm (example4StdDecomp.residual example4X 0)
        rw [hres0, example4X_def]; refine le_antisymm ?_ ?_
        · have hm := spectralMatNorm_mulVec_le (Matrix.diagonal ![9, 1]) ![1, 0]
          simp [l2VecNorm_eq_sqrt_sum, Fin.sum_univ_two, Matrix.mulVec_diagonal] at hm
          simpa [example4StdDecomp] using hm
        · dsimp [example4StdDecomp]; refine spectralMatNorm_le_of_forall (by norm_num) fun b ↦
            (sq_le_sq₀ (l2VecNorm_nonneg _) (mul_nonneg (by norm_num) (l2VecNorm_nonneg b))).mp ?_
          rw [mul_pow, l2VecNorm_sq_eq_sum, l2VecNorm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith [sq_nonneg (b 1)]
      · change example4StdDecomp.δ 1 = spectralMatNorm (example4StdDecomp.residual example4X 1)
        rw [hres1]; refine le_antisymm ?_ ?_
        · have hm := spectralMatNorm_mulVec_le (Matrix.diagonal ![0, 1]) ![0, 1]
          simp [l2VecNorm_eq_sqrt_sum, Fin.sum_univ_two, Matrix.mulVec_diagonal] at hm
          simpa [example4StdDecomp] using hm
        · dsimp [example4StdDecomp]; refine spectralMatNorm_le_of_forall zero_le_one fun b ↦
            (sq_le_sq₀ (l2VecNorm_nonneg _) (mul_nonneg zero_le_one (l2VecNorm_nonneg b))).mp ?_
          rw [one_mul, l2VecNorm_sq_eq_sum, l2VecNorm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
            one_mul]; nlinarith [sq_nonneg (b 0)]
    · have h9 : l2VecNorm (![9, 0] : Fin 2 → ℝ) = 9 := by
        simp [l2VecNorm_eq_sqrt_sum, Fin.sum_univ_two]
      have h1 : l2VecNorm (![0, 1] : Fin 2 → ℝ) = 1 := by
        simp [l2VecNorm_eq_sqrt_sum, Fin.sum_univ_two]
      intro α; fin_cases α
      · change example4StdDecomp.a 0 = _ ∧ example4StdDecomp.b 0 = _ ∧ example4StdDecomp.δ 0 = _
        rw [hres0]; refine ⟨by ext i; fin_cases i <;> simp [example4X, example4StdDecomp,
            l2Dual_apply, h9, Matrix.mulVec_diagonal],
          by ext j; fin_cases j <;> simp [example4X, example4StdDecomp, l2Dual_apply, h9,
            Matrix.mulVec_diagonal],
          by simp [example4X, example4StdDecomp, l2Dual_apply, h9, dotProduct, Fin.sum_univ_two,
            Matrix.mulVec_diagonal]⟩
      · change example4StdDecomp.a 1 = _ ∧ example4StdDecomp.b 1 = _ ∧ example4StdDecomp.δ 1 = _
        rw [hres1]; refine ⟨by ext i; fin_cases i <;> simp [example4StdDecomp, l2Dual_apply, h1,
            Matrix.mulVec_diagonal],
          by ext j; fin_cases j <;> simp [example4StdDecomp, l2Dual_apply, h1,
            Matrix.mulVec_diagonal],
          by simp [example4StdDecomp, l2Dual_apply, h1, dotProduct, Fin.sum_univ_two,
            Matrix.mulVec_diagonal]⟩
  have hl1min : IsL1MinSVD example4X example4StdDecomp := by
    refine ⟨example4Std_eval, example4X_rank.symm,
      fun α ↦ by fin_cases α <;> norm_num [example4StdDecomp],
      (fun α ↦ by
        fin_cases α
        · simp [l1VecNorm_eq_sum, Fin.sum_univ_two, example4StdDecomp]; norm_num
        · simp [l1VecNorm_eq_sum, Fin.sum_univ_two, example4StdDecomp]),
      linearIndependent_fin2_of_det_ne_zero (by norm_num [example4StdDecomp]),
      linearIndependent_fin2_of_det_ne_zero (by norm_num [example4StdDecomp]), ?_, ?_⟩
    · intro α i β
      fin_cases α <;> fin_cases i <;> [rw [hres0]; rw [hres0]; rw [hres1]; rw [hres1]] <;>
        (rw [l1VecNorm_eq_sum, l1VecNorm_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two];
         simp [example4X, example4StdDecomp])
    · intro α j β
      fin_cases α <;> fin_cases j <;> [rw [hres0]; rw [hres0]; rw [hres1]; rw [hres1]] <;>
        (rw [l1VecNorm_eq_sum, l1VecNorm_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two];
         simp [example4X, example4StdDecomp])
  exact ⟨hord, hl1min⟩

/-- Example 4(a), global rank-one `l_1` loss lower bound: `1 ≤ ‖Diag(9, 1) - u vᵀ‖_1` for all
`u, v : Fin 2 → ℝ`. -/
theorem example4a_loss_ge_one (u v : Fin 2 → ℝ) :
    1 ≤ l1MatNorm (example4X - Matrix.vecMulVec u v) := by
  rw [l1MatNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [example4X, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq, zero_sub, abs_neg]
  let p := |u 0 * v 0|; let q := |u 1 * v 1|
  have hprod : |u 0 * v 1| * |u 1 * v 0| = p * q := by
    dsimp [p, q]; rw [← abs_mul, ← abs_mul]; congr 1; ring
  have h9 : 9 - p ≤ |9 - u 0 * v 0| := by
    simpa [p, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)] using abs_sub_abs_le_abs_sub 9 (u 0 * v 0)
  have h1 : 1 - q ≤ |1 - u 1 * v 1| := by
    simpa [q, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] using abs_sub_abs_le_abs_sub 1 (u 1 * v 1)
  by_cases hp8 : p ≤ 8
  · linarith [abs_nonneg (u 0 * v 1), abs_nonneg (u 1 * v 0), abs_nonneg (1 - u 1 * v 1)]
  · have hp_gt : 8 < p := lt_of_not_ge hp8
    have hcross_sq : (|u 0 * v 1| + |u 1 * v 0|) ^ 2 ≥ 4 * (p * q) := by
      nlinarith [sq_nonneg (|u 0 * v 1| - |u 1 * v 0|), hprod]
    by_cases hq1 : 1 ≤ q
    · have : 1 ≤ |u 0 * v 1| + |u 1 * v 0| := by
        nlinarith [abs_nonneg (u 0 * v 1), abs_nonneg (u 1 * v 0)]
      linarith [abs_nonneg (9 - u 0 * v 0), abs_nonneg (1 - u 1 * v 1)]
    · have : q ≤ |u 0 * v 1| + |u 1 * v 0| := by
        have hq_nonneg : 0 ≤ q := abs_nonneg _; have hq_lt : q < 1 := lt_of_not_ge hq1
        nlinarith [abs_nonneg (u 0 * v 1), abs_nonneg (u 1 * v 0)]
      linarith [abs_nonneg (9 - u 0 * v 0)]

/-- Example 4(a), attainment of minimum rank-one `l_1` loss `1` at `v = ![3, 0]` and step-2 loss
`0` at `![0, 1]`. -/
theorem example4a_loss_attained :
    l1MatNorm (example4X - Matrix.vecMulVec ![3, 0] ![3, 0]) = 1 ∧
      l1MatNorm ((example4X - Matrix.vecMulVec ![3, 0] ![3, 0]) -
        Matrix.vecMulVec ![0, 1] ![0, 1]) = 0 :=
  ⟨by simp [l1MatNorm_def, Fin.sum_univ_two, example4X, Matrix.diagonal_apply]; norm_num,
   by simp [l1MatNorm_def, Fin.sum_univ_two, example4X, Matrix.diagonal_apply]; norm_num⟩

/-- Example 4(b): explicit TSVD of `Diag(9, 1)` with `δ_1 = 10`, `u_1 = (9, 1)ᵀ`,
`X_2 = !![0.9, -0.9; -0.9, 0.9]`, `δ_2 = 3.6`, and `u_2 = (1.8, -1.8)ᵀ`. -/
theorem example4b_tsvd :
    grothendieckMatNorm example4X = 10 ∧
      example4TSVDDecomp.residual example4X 1 = !![9 / 10, -(9 / 10); -(9 / 10), 9 / 10] ∧
      grothendieckMatNorm (example4TSVDDecomp.residual example4X 1) = 18 / 5 ∧
      IsTaxicabSVD example4X example4TSVDDecomp := by
  have hres0 := example4TSVDDecomp.residual_zero example4X
  have hres1 : example4TSVDDecomp.residual example4X 1 =
      !![9 / 10, -(9 / 10); -(9 / 10), 9 / 10] := by
    have hsucc := StepwiseDecomposition.residual_succ example4X example4TSVDDecomp 0
    change example4TSVDDecomp.residual example4X 1 =
      example4TSVDDecomp.residual example4X 0 - (1 / example4TSVDDecomp.δ 0) • _ at hsucc
    rw [hsucc, hres0]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [example4X, example4TSVDDecomp, Matrix.diagonal_apply]
  have hgroth0 : grothendieckMatNorm example4X = 10 := grothendieck_fin2_eq (M := example4X)
    (c := 10) (fun b₀ b₁ ↦ by cases b₀ <;> cases b₁ <;> norm_num [example4X, Matrix.diagonal_apply])
    true true (by norm_num [example4X, Matrix.diagonal_apply])
  have hgroth1 : grothendieckMatNorm (example4TSVDDecomp.residual example4X 1) = 18 / 5 := by
    rw [hres1]; exact grothendieck_fin2_eq (c := 18 / 5)
      (fun b₀ b₁ ↦ by cases b₀ <;> cases b₁ <;> norm_num) true false (by norm_num)
  have hs9 : Real.sign (9 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
  have hs1 : Real.sign (1 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
  have hs95 : Real.sign (9 / 5 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
  have hsm95 : Real.sign (-(9 / 5 : ℝ)) = -1 := Real.sign_of_neg (by norm_num)
  refine ⟨hgroth0, hres1, hgroth1, ?_, example4X_rank.symm,
    fun α ↦ by fin_cases α <;> norm_num [example4TSVDDecomp],
    fun α ↦ by fin_cases α <;> constructor <;>
      simp [l1VecNorm_eq_sum, Fin.sum_univ_two, example4TSVDDecomp] <;> norm_num,
    fun α ↦ by fin_cases α <;> [change example4TSVDDecomp.δ 0 =
        grothendieckMatNorm (example4TSVDDecomp.residual example4X 0);
      change example4TSVDDecomp.δ 1 =
        grothendieckMatNorm (example4TSVDDecomp.residual example4X 1)] <;>
      [rw [hres0, hgroth0]; rw [hgroth1]] <;> norm_num [example4TSVDDecomp],
    fun {α β} hβα ↦ by
      fin_cases α <;> fin_cases β <;> try exact absurd hβα (by decide)
      constructor <;> simp [dotProduct, Fin.sum_univ_two, l1Dual_apply, example4TSVDDecomp,
        hs9, hs1],
    fun α ↦ ?_⟩
  · ext i j; rw [StepwiseDecomposition.eval_def, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [example4X, example4TSVDDecomp, Matrix.diagonal_apply]
  · fin_cases α
    · rw [hres0]; refine ⟨?_, ?_, ?_⟩
      · ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, l1Dual_apply, example4X, example4TSVDDecomp, hs9, hs1]
      · ext j; fin_cases j <;>
          simp [Matrix.mulVec, dotProduct, l1Dual_apply, example4X, example4TSVDDecomp, hs9, hs1]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, l1Dual_apply, example4X,
          example4TSVDDecomp, hs9, hs1]; norm_num
    · rw [hres1]; refine ⟨?_, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, l1Dual_apply,
          example4TSVDDecomp, hs95, hsm95] <;> norm_num
      · ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, l1Dual_apply,
          example4TSVDDecomp, hs95, hsm95] <;> norm_num
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, l1Dual_apply, example4TSVDDecomp,
          hs95, hsm95]; norm_num

end Section6Example4

end

end Papers.arxiv_2410_15231
