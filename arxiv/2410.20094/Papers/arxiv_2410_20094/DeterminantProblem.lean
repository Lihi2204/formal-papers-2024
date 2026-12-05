module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2410_20094.MatrixNorms
public import Papers.arxiv_2410_20094.Problems
public import Papers.arxiv_2410_20094.QuantumComm
public import Papers.arxiv_2410_20094.RandomProjections

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Determinant Cosets and Nonzero Determinant Communication Bounds

Formalization of Sections 4.1 and 4.2 of Alexander A. Sherstov and Andrey A. Storozhenko,
*The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`), under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.detSignFn`: characteristic signed function `g_{u, v}` of determinant
  cosets (`lem:DETab-fourier`).
* `Papers.arxiv_2410_20094.detBasisMat`: normalized determinant-coset matrix `G_u`
  (`lem:DET-problem-witness`).

## Main results

* `card_det_eq`, `card_SL_pos`, `card_pairs_det_eq` (`eq:coset-size`, `eq:pairs-with-given-det`).
* `fourierCoeff_detSignFn_of_det_eq_zero`, `fourierCoeff_detSignFn_eq_of_det_eq`,
  `norm_fourierCoeff_detSignFn_le` (`lem:DETab-fourier`).
* `l1Norm_detBasisMat`, `specNorm_detBasisMat_sub_le` (`lem:DET-problem-witness`).
* `qcc_detProblem_nonzero_ge` (`thm:DET-cc-ab-nonzero`).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix

/-! ### Section 4.1: Determinant cosets and Fourier spectrum of `g_{u, v}` -/

section DetAuxiliary

/-- Full rank of an `n × n` matrix over a field is equivalent to nonzero determinant. -/
theorem rank_eq_iff_det_ne_zero {F : Type*} [Field F] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) F) :
    X.rank = n ↔ X.det ≠ 0 := by
  constructor
  · intro hr
    have hsurj : Function.Surjective X.mulVecLin := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank, finrank_fin_fun] using hr)
    have hbij : Function.Bijective X.mulVecLin :=
      ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    let e := LinearEquiv.ofBijective X.mulVecLin hbij
    have hunit : IsUnit X := by
      refine ⟨⟨X, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
      · apply LinearMap.toMatrix'.symm.injective
        apply LinearMap.ext; intro v; ext i
        have h1 : X *ᵥ e.symm v = v := e.apply_symm_apply v
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using congrFun h1 i
      · apply LinearMap.toMatrix'.symm.injective
        apply LinearMap.ext; intro v; ext i
        have h1 : e.symm (X *ᵥ v) = v := e.symm_apply_apply v
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using congrFun h1 i
    exact (Matrix.isUnit_iff_isUnit_det X).mp hunit |>.ne_zero
  · intro hdet
    have hunit : IsUnit X := (Matrix.isUnit_iff_isUnit_det X).mpr (isUnit_iff_ne_zero.mpr hdet)
    obtain ⟨U, rfl⟩ := hunit
    have hUinv : U.1 * (U⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hsurj : Function.Surjective (U : Matrix (Fin n) (Fin n) F).mulVecLin := fun v ↦
      ⟨(U⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1 *ᵥ v, by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hUinv, Matrix.one_mulVec]⟩
    change finrank F (LinearMap.range (U : Matrix (Fin n) (Fin n) F).mulVecLin) = n
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_fin_fun]

/-- Diagonal scaling matrix `diag(u, 1, ..., 1)` with determinant `u`. -/
def scaleFirstDiag {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) (u : F) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.diagonal (Function.update (fun _ : Fin n ↦ (1 : F)) ⟨0, hn⟩ u)

/-- Determinant of `scaleFirstDiag hn u` equals `u`. -/
theorem det_scaleFirstDiag {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) (u : F) :
    (scaleFirstDiag hn u).det = u := by
  rw [scaleFirstDiag, Matrix.det_diagonal]
  rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Coset size of fixed nonzero determinant** (`eq:coset-size`, `ff-rank.tex:3579`):
for `n ≥ 1` and `u ≠ 0`, `|{X : det X = u}| = |{X : det X = 1}|` and
`|{X : det X = u}| * (|F| - 1) = |M_n|`. -/
theorem card_det_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (hn : 1 ≤ n)
    {u : F} (hu : u ≠ 0) :
    #{X : Matrix (Fin n) (Fin n) F | X.det = u} =
      #{X : Matrix (Fin n) (Fin n) F | X.det = 1} ∧
    #{X : Matrix (Fin n) (Fin n) F | X.det = u} * (Fintype.card F - 1) =
      (Matrix.rankFinset (Fin n) (Fin n) F n).card := by
  have heq (v : F) (hv : v ≠ 0) :
      #{X : Matrix (Fin n) (Fin n) F | X.det = v} =
      #{X : Matrix (Fin n) (Fin n) F | X.det = 1} := by
    let D := scaleFirstDiag hn v
    let Dinv := scaleFirstDiag hn v⁻¹
    have hmul1 : D * Dinv = 1 := by
      simp only [D, Dinv, scaleFirstDiag, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases h0 : i = ⟨0, hn⟩
        · subst h0; simp [mul_inv_cancel₀ hv]
        · simp [h0]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hmul2 : Dinv * D = 1 := by
      simp only [D, Dinv, scaleFirstDiag, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases h0 : i = ⟨0, hn⟩
        · subst h0; simp [inv_mul_cancel₀ hv]
        · simp [h0]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    refine Finset.card_bij (fun X _ ↦ Dinv * X) (fun X hX ↦ ?_) (fun X₁ _ X₂ _ h ↦ ?_)
      (fun Y hY ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
      rw [Matrix.det_mul, det_scaleFirstDiag, hX, inv_mul_cancel₀ hv]
    · have h' := congrArg (D * ·) h
      simpa [← Matrix.mul_assoc, hmul1] using h'
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
      refine ⟨D * Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Matrix.det_mul, det_scaleFirstDiag, hY, mul_one]
      · simp [← Matrix.mul_assoc, hmul2]
  refine ⟨heq u hu, ?_⟩
  have hpart :
      (Matrix.rankFinset (Fin n) (Fin n) F n).card =
      ∑ v ∈ (Finset.univ : Finset F).erase 0, #{X : Matrix (Fin n) (Fin n) F | X.det = v} := by
    have hfilt : Matrix.rankFinset (Fin n) (Fin n) F n =
        Finset.univ.filter fun X : Matrix (Fin n) (Fin n) F ↦ X.det ≠ 0 := by
      ext X
      simp [Matrix.mem_rankFinset, rank_eq_iff_det_ne_zero]
    rw [hfilt]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun X : Matrix (Fin n) (Fin n) F ↦ X.det ≠ 0)
      (t := (Finset.univ : Finset F).erase 0) (f := Matrix.det) (fun X hX ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true] at hX ⊢
        exact hX)
    rw [hfib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    congr 1; ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro h; exact ⟨h.symm ▸ hv0, h⟩
  rw [hpart]
  have hsum :
      ∑ v ∈ (Finset.univ : Finset F).erase 0, #{X : Matrix (Fin n) (Fin n) F | X.det = v} =
      ((Finset.univ : Finset F).erase 0).card * #{X : Matrix (Fin n) (Fin n) F | X.det = 1} := by
    rw [Finset.sum_congr rfl fun v hv ↦ heq v (Finset.mem_erase.mp hv).1,
      Finset.sum_const, smul_eq_mul]
  rw [hsum, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, heq u hu, mul_comm]

/-- Positivity of `|{X : det X = 1}|`. -/
theorem card_SL_pos (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    0 < #{X : Matrix (Fin n) (Fin n) F | X.det = 1} :=
  Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Matrix.det_one⟩⟩

/-- **Counting matrix pairs with given nonzero determinant** (`eq:pairs-with-given-det`,
`ff-rank.tex:3585`): for `n ≥ 1` and `u ≠ 0`,
`|{(X, Y) : det(X + Y) = u}| = |F|^{n^2} * |{X : det X = 1}|`. -/
theorem card_pairs_det_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (hn : 1 ≤ n)
    {u : F} (hu : u ≠ 0) :
    #{p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F | (p.1 + p.2).det = u} =
      Fintype.card F ^ (n ^ 2) * #{X : Matrix (Fin n) (Fin n) F | X.det = 1} := by
  have hbij :
      #{p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F | (p.1 + p.2).det = u} =
      ((Finset.univ : Finset (Matrix (Fin n) (Fin n) F)) ×ˢ
        Finset.univ.filter fun X : Matrix (Fin n) (Fin n) F ↦ X.det = u).card := by
    refine Finset.card_bij (fun p _ ↦ (p.1, p.1 + p.2)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext h1 (by rw [h1] at h2; exact add_left_cancel h2)
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hq
      refine ⟨(q.1, q.2 - q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [add_sub_cancel] using hq
      · simp
  rw [hbij, Finset.card_product, Finset.card_univ, (card_det_eq F hn hu).1]
  congr 1
  change Fintype.card (Fin n → Fin n → F) = Fintype.card F ^ n ^ 2
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, sq]

/-- Determinant coset difference function `g_{u, v} : F^{n × n} → {-1, 0, 1}`
(`lem:DETab-fourier`, `ff-rank.tex:3595`). -/
def detSignFn {F : Type*} [DecidableEq F] [CommRing F] {n : ℕ} (u v : F)
    (X : Matrix (Fin n) (Fin n) F) : ℝ :=
  if X.det = u then -1 else if X.det = v then 1 else 0

/-- **`lem:DETab-fourier` (1)** (`ff-rank.tex:3605`): for `n ≥ 1` and distinct nonzero `u, v`,
`\hat{g_{u, v}}(A) = 0` for every singular matrix `A`. -/
theorem fourierCoeff_detSignFn_of_det_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    {A : Matrix (Fin n) (Fin n) F} (hA : A.det = 0) :
    fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ (detSignFn u v X : ℂ)) A = 0 := by
  classical
  -- Step 1: pick a nonzero vector `w` in `ker A`.
  have hker_pos : 0 < finrank F (LinearMap.ker A.mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hr_lt : A.rank < n := by
      have hle : A.rank ≤ n := by
        simpa [Matrix.rank, finrank_fin_fun] using
          Submodule.finrank_le (LinearMap.range A.mulVecLin)
      have hne : A.rank ≠ n := fun heq ↦ (rank_eq_iff_det_ne_zero A).mp heq hA
      omega
    rw [finrank_fin_fun] at h1
    change finrank F (LinearMap.range A.mulVecLin) < n at hr_lt
    omega
  have hker_ne : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨w, hw_ker, hw0⟩ : ∃ w ∈ LinearMap.ker A.mulVecLin, w ≠ 0 := by
    by_contra hall; push Not at hall
    exact hker_ne (eq_bot_iff.mpr fun x hx ↦ hall x hx)
  -- Step 2: extend `w` to a basis `b` of `F^n` with `b 0 = w`, yielding invertible `Q`.
  let L : Submodule F (Fin n → F) := Submodule.span F {w}
  have hL_dim : finrank F L = 1 := finrank_span_singleton hw0
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl L
  have hW_dim : finrank F W = n - 1 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq L W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_fin_fun, finrank_bot, hL_dim] at hmod
    omega
  let bW := finBasisOfFinrankEq F W hW_dim
  let b : Fin n → (Fin n → F) := fun j ↦
    if h0 : j.1 = 0 then w else (bW ⟨j.1 - 1, by omega⟩).1
  have hb_li : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : c ⟨0, hn⟩ • w +
        ∑ j ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩, c j • b j = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ c j • b j)
        (Finset.mem_univ ⟨0, hn⟩)
      have hb0 : b ⟨0, hn⟩ = w := by simp [b]
      rw [hb0] at h1
      rw [h1, hc]
    have hmemW : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩, c j • b j ∈ W := by
      refine Submodule.sum_mem W fun j hj ↦ ?_
      have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      refine Submodule.smul_mem W (c j) ?_
      simp only [b, hj0, ↓reduceDIte]
      exact (bW ⟨j.1 - 1, by omega⟩).2
    have hmemL : c ⟨0, hn⟩ • w ∈ L := Submodule.smul_mem L _ (Submodule.subset_span rfl)
    have hneg_mem : c ⟨0, hn⟩ • w ∈ W := by
      have heq : c ⟨0, hn⟩ • w =
          -(∑ j ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩, c j • b j) :=
        eq_neg_of_add_eq_zero_left hsplit
      rw [heq]; exact W.neg_mem hmemW
    have hbot : c ⟨0, hn⟩ • w = 0 := by
      have hm : c ⟨0, hn⟩ • w ∈ L ⊓ W := ⟨hmemL, hneg_mem⟩
      rw [hW.inf_eq_bot] at hm
      exact hm
    have hc0 : c ⟨0, hn⟩ = 0 := (smul_eq_zero.mp hbot).resolve_right hw0
    rw [hc0, zero_smul, zero_add] at hsplit
    have hsumW : ∑ k : Fin (n - 1), c ⟨k.1 + 1, by omega⟩ • bW k = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
      rw [← hsplit]
      refine Finset.sum_bij (fun k _ ↦ (⟨k.1 + 1, by omega⟩ : Fin n))
        (fun k _ ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega, Finset.mem_univ _⟩)
        (fun k₁ _ k₂ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
        (fun j hj ↦
          have hne := (Finset.mem_erase.mp hj).1
          have hj0 : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
          ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
        (fun k _ ↦ by simp [b])
    have hcW := (Fintype.linearIndependent_iff.mp bW.linearIndependent) _ hsumW
    intro j
    by_cases hj0 : j.1 = 0
    · exact (Fin.ext hj0 : j = ⟨0, hn⟩) ▸ hc0
    · simpa [show j.1 - 1 + 1 = j.1 by omega] using hcW ⟨j.1 - 1, by omega⟩
  let Q : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ b j i
  have hQ_inj : Function.Injective Q.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ j : Fin n, c j • b j = 0 := by
      ext i
      have hi := congrFun hc i
      simpa [Q, Matrix.mulVec, dotProduct, mul_comm] using hi
    exact funext (Fintype.linearIndependent_iff.mp hb_li c hsum)
  have hQ_det : Q.det ≠ 0 := by
    rw [← rank_eq_iff_det_ne_zero]
    have hbij := LinearMap.injective_iff_surjective.mp hQ_inj
    change finrank F (LinearMap.range Q.mulVecLin) = n
    rw [LinearMap.range_eq_top.mpr hbij, finrank_top, finrank_fin_fun]
  obtain ⟨QU, hQU⟩ := (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hQ_det)
  -- Step 3: construct `M = (Q Z Q⁻¹)ᵀ` with `det M = u⁻¹ v` and `A Mᵀ = A`.
  let Z : Matrix (Fin n) (Fin n) F := scaleFirstDiag hn (u⁻¹ * v)
  let Qinv : Matrix (Fin n) (Fin n) F := (QU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1
  have hQQinv : Q * Qinv = 1 := by
    rw [← hQU]; change QU.1 * (QU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1 = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hAQZ : A * Q * Z = A * Q := by
    ext i j
    simp only [Matrix.mul_apply, Z, scaleFirstDiag, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hj0 : j = ⟨0, hn⟩
      · subst hj0
        have hcol0 : ∑ k : Fin n, A i k * Q k ⟨0, hn⟩ = 0 := by
          have hi := congrFun (LinearMap.mem_ker.mp hw_ker) i
          simpa [Q, b, Matrix.mulVec, dotProduct] using hi
        simp [hcol0]
      · simp [hj0]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  let M : Matrix (Fin n) (Fin n) F := (Q * Z * Qinv)ᵀ
  have hAM : A * Mᵀ = A := by
    simp only [M, Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAQZ, Matrix.mul_assoc, hQQinv, Matrix.mul_one]
  have hM_det : M.det = u⁻¹ * v := by
    simp only [M, Matrix.det_transpose, Matrix.det_mul, Z, det_scaleFirstDiag]
    have hdet_inv : Q.det * Qinv.det = 1 := by rw [← Matrix.det_mul, hQQinv, Matrix.det_one]
    calc Q.det * (u⁻¹ * v) * Qinv.det = (Q.det * Qinv.det) * (u⁻¹ * v) := by ring
      _ = u⁻¹ * v := by rw [hdet_inv, one_mul]
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr
    (isUnit_iff_ne_zero.mpr (by rw [hM_det]; exact mul_ne_zero (inv_ne_zero hu) hv))
  obtain ⟨MU, hMU⟩ := hM_unit
  let Minv : Matrix (Fin n) (Fin n) F := (MU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1
  have hMMinv : M * Minv = 1 := by
    rw [← hMU]; change MU.1 * (MU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1 = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hMinvM : Minv * M = 1 := by
    rw [← hMU]; change (MU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1 * MU.1 = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  -- Step 4: bijection `X ↦ X * M` from `{det = u}` to `{det = v}` preserving `⟨A, X⟩`.
  have hsum_eq :
      ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin n) (Fin n) F ↦ X.det = u),
        star (matChar A X) =
      ∑ Y ∈ Finset.univ.filter (fun Y : Matrix (Fin n) (Fin n) F ↦ Y.det = v),
        star (matChar A Y) := by
    refine Finset.sum_bij (fun X _ ↦ X * M) (fun X hX ↦ ?_) (fun X₁ _ X₂ _ h ↦ ?_)
      (fun Y hY ↦ ?_) (fun X _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
      rw [Matrix.det_mul, hX, hM_det, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    · have h' := congrArg (· * Minv) h
      simpa [Matrix.mul_assoc, hMMinv] using h'
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
      refine ⟨Y * Minv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hdet_inv : M.det * Minv.det = 1 := by rw [← Matrix.det_mul, hMMinv, Matrix.det_one]
        rw [Matrix.det_mul, hY]
        have hMinv_det : Minv.det = v⁻¹ * u := by
          rw [hM_det] at hdet_inv
          have h1 := congrArg ((v⁻¹ * u) * ·) hdet_inv
          have hcancel : (v⁻¹ * u) * (u⁻¹ * v) = 1 := by
            calc (v⁻¹ * u) * (u⁻¹ * v) = (v⁻¹ * v) * (u * u⁻¹) := by ring
              _ = 1 := by rw [inv_mul_cancel₀ hv, mul_inv_cancel₀ hu, mul_one]
          simpa [← mul_assoc, hcancel] using h1
        rw [hMinv_det, ← mul_assoc, mul_inv_cancel₀ hv, one_mul]
      · simp [Matrix.mul_assoc, hMinvM]
    · congr 1
      rw [matChar_eq_ffAddChar, matChar_eq_ffAddChar]
      congr 1
      have htr := matInner_mul_left_right A X (1 : Matrix (Fin n) (Fin n) F) M
      rw [Matrix.one_mul, Matrix.transpose_one, Matrix.one_mul, hAM] at htr
      exact htr.symm
  rw [fourierCoeff_eq_sum]
  have hsplit :
      ∑ X : Matrix (Fin n) (Fin n) F, (detSignFn u v X : ℂ) * star (matChar A X) =
      (∑ Y ∈ Finset.univ.filter (fun Y : Matrix (Fin n) (Fin n) F ↦ Y.det = v),
          star (matChar A Y)) -
      (∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin n) (Fin n) F ↦ X.det = u),
          star (matChar A X)) := by
    have hpt (X : Matrix (Fin n) (Fin n) F) :
        (detSignFn u v X : ℂ) * star (matChar A X) =
        (if X.det = v then star (matChar A X) else 0) -
        (if X.det = u then star (matChar A X) else 0) := by
      simp only [detSignFn]
      by_cases hXu : X.det = u
      · simp [hXu, huv]
      · by_cases hXv : X.det = v
        · simp [hXv, huv.symm]
        · simp [hXu, hXv]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_filter]
  rw [hsplit, hsum_eq, sub_self, mul_zero]

/-- **`lem:DETab-fourier` (2)** (`ff-rank.tex:3607`): for `n ≥ 1` and distinct nonzero `u, v`,
`\hat{g_{u, v}}(A) = \hat{g_{u, v}}(B)` whenever `det A = det B`. -/
theorem fourierCoeff_detSignFn_eq_of_det_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    {A B : Matrix (Fin n) (Fin n) F} (hAB : A.det = B.det) :
    fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ (detSignFn u v X : ℂ)) A =
      fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ (detSignFn u v X : ℂ)) B := by
  by_cases h0 : A.det = 0
  · rw [fourierCoeff_detSignFn_of_det_eq_zero hn hu hv huv h0,
      fourierCoeff_detSignFn_of_det_eq_zero hn hu hv huv (hAB.symm.trans h0)]
  · have hB0 : B.det ≠ 0 := hAB ▸ h0
    obtain ⟨AU, hAU⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h0)
    obtain ⟨BU, hBU⟩ := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB0)
    have hAU_mul : AU.1 * (AU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hAU_inv : (AU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1 * AU.1 = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hBU_mul : BU.1 * (BU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hBU_inv : (BU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1 * BU.1 = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    let C : Matrix (Fin n) (Fin n) F := (A * (BU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1)ᵀ
    let Cinv : Matrix (Fin n) (Fin n) F := (B * (AU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1)ᵀ
    have hCCinv : C * Cinv = 1 := by
      simp only [C, Cinv, ← Matrix.transpose_mul, ← hAU, ← hBU]
      have h1 : BU.1 * (AU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1 *
          (AU.1 * (BU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1) = 1 := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (AU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1, hAU_inv,
          Matrix.one_mul, hBU_mul]
      rw [h1, Matrix.transpose_one]
    have hCinvC : Cinv * C = 1 := by
      simp only [C, Cinv, ← Matrix.transpose_mul, ← hAU, ← hBU]
      have h1 : AU.1 * (BU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1 *
          (BU.1 * (AU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1) = 1 := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (BU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1, hBU_inv,
          Matrix.one_mul, hAU_mul]
      rw [h1, Matrix.transpose_one]
    have hC_det : C.det = 1 := by
      simp only [C, Matrix.det_transpose, Matrix.det_mul]
      have hdet_inv : B.det * (BU⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1.det = 1 := by
        rw [← Matrix.det_mul, ← hBU, hBU_mul, Matrix.det_one]
      rw [hAB, hdet_inv]
    have hCT_B : Cᵀ * B = A := by
      simp only [C, Matrix.transpose_transpose, Matrix.mul_assoc, ← hBU, hBU_inv, Matrix.mul_one]
    rw [fourierCoeff_eq_sum]
    congr 1
    refine Finset.sum_bij (fun X _ ↦ C * X) (fun _ _ ↦ Finset.mem_univ _)
      (fun X₁ _ X₂ _ h ↦ by
        have h' := congrArg (Cinv * ·) h
        simpa [← Matrix.mul_assoc, hCinvC] using h')
      (fun Y _ ↦ ⟨Cinv * Y, Finset.mem_univ _, by simp [← Matrix.mul_assoc, hCCinv]⟩)
      (fun X _ ↦ ?_)
    · have hdetX : (C * X).det = X.det := by rw [Matrix.det_mul, hC_det, one_mul]
      have hg : detSignFn u v (C * X) = detSignFn u v X := by simp [detSignFn, hdetX]
      have hinner : matInner B (C * X) = matInner A X := by
        have h := matInner_mul_left_right B X C (1 : Matrix (Fin n) (Fin n) F)
        rw [Matrix.mul_one, Matrix.transpose_one, Matrix.mul_one, hCT_B] at h
        exact h
      dsimp only
      rw [hg, matChar_eq_ffAddChar, matChar_eq_ffAddChar, hinner]

/-- **`lem:DETab-fourier` (3)** (`ff-rank.tex:3609`): for `n ≥ 1`, distinct nonzero `u, v`, and
every `M : Matrix (Fin n) (Fin n) F`, `‖\hat{g_{u, v}}(M)‖ ≤ 1 / √|SL_n(F)|`. -/
theorem norm_fourierCoeff_detSignFn_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (M : Matrix (Fin n) (Fin n) F) :
    ‖fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ (detSignFn u v X : ℂ)) M‖ ≤
      1 / √(#{X : Matrix (Fin n) (Fin n) F | X.det = 1} : ℝ) := by
  by_cases hM : M.det = 0
  · rw [fourierCoeff_detSignFn_of_det_eq_zero hn hu hv huv hM, norm_zero]
    positivity
  · have hSL_pos : (0 : ℝ) < #{X : Matrix (Fin n) (Fin n) F | X.det = 1} := by
      exact_mod_cast card_SL_pos F n
    have hparseval := parseval_identity (F := F)
      (fun X : Matrix (Fin n) (Fin n) F ↦ (detSignFn u v X : ℂ))
    have hlhs_le :
        ((Fintype.card F : ℝ) ^ (n ^ 2))⁻¹ *
          ∑ X : Matrix (Fin n) (Fin n) F, ‖(detSignFn u v X : ℂ)‖ ^ 2 ≤ 1 := by
      have hpt (X : Matrix (Fin n) (Fin n) F) : ‖(detSignFn u v X : ℂ)‖ ^ 2 ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        simp only [detSignFn]
        split_ifs <;> norm_num
      have hcard :
          (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) = (Fintype.card F : ℝ) ^ (n ^ 2) := by
        have h1 : Fintype.card (Matrix (Fin n) (Fin n) F) = Fintype.card F ^ (n ^ 2) := by
          change Fintype.card (Fin n → Fin n → F) = Fintype.card F ^ n ^ 2
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, sq]
        rw [h1, Nat.cast_pow]
      have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (n ^ 2) := by
        have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
        positivity
      calc ((Fintype.card F : ℝ) ^ (n ^ 2))⁻¹ *
              ∑ X : Matrix (Fin n) (Fin n) F, ‖(detSignFn u v X : ℂ)‖ ^ 2
          ≤ ((Fintype.card F : ℝ) ^ (n ^ 2))⁻¹ * ∑ _X : Matrix (Fin n) (Fin n) F, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun X _ ↦ hpt X) (by positivity)
        _ = ((Fintype.card F : ℝ) ^ (n ^ 2))⁻¹ * (Fintype.card F : ℝ) ^ (n ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
        _ = 1 := inv_mul_cancel₀ hq_pos.ne'
    have hcoset_le :
        (#{X : Matrix (Fin n) (Fin n) F | X.det = 1} : ℝ) *
          ‖fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ (detSignFn u v X : ℂ)) M‖ ^ 2 ≤
        ∑ A : Matrix (Fin n) (Fin n) F,
          ‖fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ (detSignFn u v X : ℂ)) A‖ ^ 2 := by
      have hsub : Finset.univ.filter (fun A : Matrix (Fin n) (Fin n) F ↦ A.det = M.det) ⊆
          Finset.univ := Finset.filter_subset _ _
      calc (#{X : Matrix (Fin n) (Fin n) F | X.det = 1} : ℝ) *
              ‖fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ (detSignFn u v X : ℂ)) M‖ ^ 2
          = (#{A : Matrix (Fin n) (Fin n) F | A.det = M.det} : ℝ) *
              ‖fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ (detSignFn u v X : ℂ)) M‖ ^ 2 := by
            rw [(card_det_eq F hn hM).1]
        _ = ∑ A ∈ Finset.univ.filter (fun A : Matrix (Fin n) (Fin n) F ↦ A.det = M.det),
              ‖fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ (detSignFn u v X : ℂ)) A‖ ^ 2 := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun A hA ↦ ?_
            rw [fourierCoeff_detSignFn_eq_of_det_eq hn hu hv huv (Finset.mem_filter.mp hA).2.symm]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hsq :
        ‖fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ (detSignFn u v X : ℂ)) M‖ ^ 2 ≤
        (1 / √(#{X : Matrix (Fin n) (Fin n) F | X.det = 1} : ℝ)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hSL_pos.le, le_div_iff₀ hSL_pos]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end DetAuxiliary

/-! ### Section 4.2: Determinant problem for nonzero field elements -/

section DetNonzero

/-- Normalized determinant-coset matrix `G_u` (`eq:G_u-defined`, `ff-rank.tex:3677`):
`(G_u)_{X, Y} = q^{-n^2} |SL_n(F)|^{-1}` if `det(X + Y) = u`, and `0` otherwise. -/
@[expose] noncomputable def detBasisMat (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (u : F) : Matrix (Matrix (Fin n) (Fin n) F) (Matrix (Fin n) (Fin n) F) ℝ :=
  Matrix.of fun X Y ↦
    if (X + Y).det = u then
      ((Fintype.card F : ℝ) ^ (n ^ 2) *
        (#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} : ℝ))⁻¹
    else 0

/-- Entry formula for `detBasisMat`. -/
theorem detBasisMat_apply (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (u : F) (X Y : Matrix (Fin n) (Fin n) F) :
    detBasisMat F n u X Y =
      if (X + Y).det = u then
        ((Fintype.card F : ℝ) ^ (n ^ 2) *
          (#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} : ℝ))⁻¹
      else 0 := rfl

/-- **`lem:DET-problem-witness` (1)** (`eq:Ga-ell1`, `ff-rank.tex:3684`):
`‖G_u‖₁ = 1` for every `u ≠ 0` and `n ≥ 1`. -/
theorem l1Norm_detBasisMat (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (hn : 1 ≤ n)
    {u : F} (hu : u ≠ 0) :
    l1Norm (detBasisMat F n u) = 1 := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (n ^ 2) := by
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
    positivity
  have hSL_pos : (0 : ℝ) < #{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} := by
    exact_mod_cast card_SL_pos F n
  rw [l1Norm_eq_sum]
  rw [← Fintype.sum_prod_type']
  have hpt (p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) :
      ‖detBasisMat F n u p.1 p.2‖ =
      if (p.1 + p.2).det = u then
        ((Fintype.card F : ℝ) ^ (n ^ 2) *
          (#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} : ℝ))⁻¹
      else 0 := by
    simp only [detBasisMat, Matrix.of_apply, Real.norm_eq_abs]
    split_ifs
    · exact abs_of_nonneg (by positivity)
    · exact abs_zero
  simp_rw [hpt]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_pairs_det_eq F hn hu]
  push_cast
  exact mul_inv_cancel₀ (mul_pos hq_pos hSL_pos).ne'

/-- Lower bound on `|SL_n(F)|`: for `n ≥ 1`, `(1 / 4) * q^{n^2 - 1} ≤ |SL_n(F)|`. -/
private theorem card_SL_ge (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (hn : 1 ≤ n) :
    (1 / 4 : ℝ) * (Fintype.card F : ℝ) ^ (n ^ 2 - 1) ≤
      (#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hcard_eq := (card_det_eq F hn one_ne_zero).2
  have hMn : ((Matrix.rankFinset (Fin n) (Fin n) F n).card : ℝ) =
      ∏ i ∈ Finset.range n, (q ^ n - q ^ i) := by
    rw [card_rankFinset_eq_qBinom_mul F (n := n) (m := n) (r := n) (by simp),
      qBinom_self hq1 (Nat.cast_nonneg n), one_mul]
  have hSL_eq :
      (#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} : ℝ) * (q - 1) =
      ∏ i ∈ Finset.range n, (q ^ n - q ^ i) := by
    have hq_ge1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have hR : ((#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} * (Fintype.card F - 1) : ℕ) : ℝ) =
        ((Matrix.rankFinset (Fin n) (Fin n) F n).card : ℝ) := by exact_mod_cast hcard_eq
    rw [Nat.cast_mul, Nat.cast_sub hq_ge1, Nat.cast_one, hMn] at hR
    exact hR
  have hsplit :
      ∏ i ∈ Finset.range n, (q ^ n - q ^ i) =
      (q ^ (n - 1) * (q - 1)) * ∏ i ∈ Finset.range (n - 1), (q ^ n - q ^ i) := by
    have hlast : n = (n - 1) + 1 := by omega
    have hrng : Finset.range n = Finset.range ((n - 1) + 1) := congrArg Finset.range hlast
    conv_lhs => rw [hrng, Finset.prod_range_succ]
    have hfac : q ^ n - q ^ (n - 1) = q ^ (n - 1) * (q - 1) := by
      rw [mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hfac, mul_comm]
  rw [hsplit] at hSL_eq
  have hSL_prod :
      (#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} : ℝ) =
      q ^ (n - 1) * ∏ i ∈ Finset.range (n - 1), (q ^ n - q ^ i) := by
    have hqm1 : q - 1 ≠ 0 := by linarith
    have h1 : (#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} : ℝ) * (q - 1) =
        (q ^ (n - 1) * ∏ i ∈ Finset.range (n - 1), (q ^ n - q ^ i)) * (q - 1) := by
      linarith
    exact mul_right_cancel₀ hqm1 h1
  rw [hSL_prod]
  have hfac :
      ∏ i ∈ Finset.range (n - 1), (q ^ n - q ^ i) =
      q ^ (n * (n - 1)) * ∏ i ∈ Finset.range (n - 1), (1 - 1 / q ^ (n - i)) := by
    have hterm (i : ℕ) (hi : i < n - 1) : q ^ n - q ^ i = q ^ n * (1 - 1 / q ^ (n - i)) := by
      rw [mul_sub, mul_one, mul_one_div]
      congr 1
      rw [eq_div_iff (pow_pos hq0 _).ne', ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [Finset.prod_congr rfl fun i hi ↦ hterm i (Finset.mem_range.mp hi),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
  rw [hfac]
  have hbij :
      ∏ i ∈ Finset.range (n - 1), (1 - 1 / q ^ (n - i)) =
      ∏ j ∈ Finset.Icc 2 n, (1 - 1 / q ^ j) := by
    refine Finset.prod_bij (fun i _ ↦ n - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_range] at hi₁ hi₂; omega
    · rw [Finset.mem_Icc] at hj
      exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hbij]
  have hlb := (prod_one_sub_inv_pow_bounds (I := Finset.Icc 2 n)
    (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; omega) hq2).1
  have hexp : (n - 1) + n * (n - 1) = n ^ 2 - 1 := by
    rcases n with _ | m
    · omega
    · simp only [Nat.add_sub_cancel]; ring_nf; omega
  have hpow : q ^ (n - 1) * q ^ (n * (n - 1)) = q ^ (n ^ 2 - 1) := by
    rw [← pow_add, hexp]
  calc (1 / 4 : ℝ) * q ^ (n ^ 2 - 1)
      = q ^ (n - 1) * (q ^ (n * (n - 1)) * (1 / 4)) := by rw [← mul_assoc, hpow]; ring
    _ ≤ q ^ (n - 1) * (q ^ (n * (n - 1)) * ∏ j ∈ Finset.Icc 2 n, (1 - 1 / q ^ j)) := by
        gcongr

/-- **`lem:DET-problem-witness` (2)** (`eq:Gab-spectral`, `ff-rank.tex:3685`):
for `n ≥ 1` and nonzero `u, v ∈ F`,
`‖G_v - G_u‖ ≤ |SL_n(F)|^{-3/2} ≤ 8 * q^{-3(n^2 - 1)/2}`. -/
theorem specNorm_detBasisMat_sub_le (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    specNorm (detBasisMat F n v - detBasisMat F n u) ≤
      (#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} : ℝ) ^ (-(3 / 2 : ℝ)) ∧
    (#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      8 * (Fintype.card F : ℝ) ^ (-(3 * ((n ^ 2 - 1 : ℕ) : ℝ) / 2)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  set S : ℝ := (#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} : ℝ)
  have hS_pos : 0 < S := by dsimp only [S]; exact_mod_cast card_SL_pos F n
  have hbound2 : S ^ (-(3 / 2 : ℝ)) ≤ 8 * q ^ (-(3 * ((n ^ 2 - 1 : ℕ) : ℝ) / 2)) := by
    have hge := card_SL_ge F hn
    have hpow : ((1 / 4 : ℝ) * q ^ (n ^ 2 - 1)) ^ (3 / 2 : ℝ) ≤ S ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hge (by norm_num)
    have h4pow : ((1 / 4 : ℝ) * q ^ (n ^ 2 - 1)) ^ (3 / 2 : ℝ) =
        (1 / 8 : ℝ) * q ^ (3 * ((n ^ 2 - 1 : ℕ) : ℝ) / 2) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have h1 : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
        have : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [this, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h2 : (q ^ (n ^ 2 - 1)) ^ (3 / 2 : ℝ) = q ^ (3 * ((n ^ 2 - 1 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_natCast q (n ^ 2 - 1), ← Real.rpow_mul hq0.le]
        congr 1; ring
      rw [h1, h2]
    rw [h4pow] at hpow
    rw [Real.rpow_neg hS_pos.le, Real.rpow_neg hq0.le, ← one_div, ← one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ⟨?_, hbound2⟩
  by_cases huv : u = v
  · subst huv; rw [sub_self, specNorm_zero]; positivity
  · have hmat : detBasisMat F n v - detBasisMat F n u =
        Matrix.of fun X Y ↦ (q ^ (n ^ 2) * S)⁻¹ * detSignFn u v (X + Y) := by
      ext X Y
      simp only [Matrix.sub_apply, detBasisMat, Matrix.of_apply, detSignFn]
      by_cases h1 : (X + Y).det = u
      · simp [h1, huv, q, S]
      · by_cases h2 : (X + Y).det = v
        · simp [h2, Ne.symm huv, q, S]
        · simp [h1, h2]
    rw [hmat]
    refine specNorm_addMatrix_real_le (F := F) (n := n)
      (fun X ↦ (q ^ (n ^ 2) * S)⁻¹ * detSignFn u v X) (by positivity) fun A ↦ ?_
    have hfc :
        fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦
            (((q ^ (n ^ 2) * S)⁻¹ * detSignFn u v X : ℝ) : ℂ)) A =
        (((q ^ (n ^ 2) * S)⁻¹ : ℝ) : ℂ) *
          fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ (detSignFn u v X : ℂ)) A := by
      rw [fourierCoeff_eq_sum, fourierCoeff_eq_sum]
      simp only [Complex.ofReal_mul]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun X _ ↦ by ring
    rw [hfc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm := norm_fourierCoeff_detSignFn_le hn hu hv huv A
    have hqpow_ne : q ^ (n ^ 2) ≠ 0 := (pow_pos hq0 _).ne'
    have hS32 : S ^ (-(3 / 2 : ℝ)) = S⁻¹ * (1 / √S) := by
      rw [Real.rpow_neg hS_pos.le, Real.sqrt_eq_rpow, one_div, ← mul_inv,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hS_pos, Real.rpow_one]
    rw [hS32]
    calc q ^ (n ^ 2) * ((q ^ (n ^ 2) * S)⁻¹ *
            ‖fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ (detSignFn u v X : ℂ)) A‖)
        = S⁻¹ * ‖fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ (detSignFn u v X : ℂ)) A‖ := by
            field_simp [hqpow_ne, hS_pos.ne']
      _ ≤ S⁻¹ * (1 / √S) := mul_le_mul_of_nonneg_left hnorm (by positivity)

/-- **Quantum lower bound for determinant with nonzero targets** (`thm:DET-cc-ab-nonzero`,
`ff-rank.tex:3717`): for `n ≥ 1`, distinct nonzero `a, b ∈ F`, `γ ∈ (0, 1)`, and every quantum
protocol `P` solving `DET_{a, b}^{F, n}` with error `(1 - γ) / 2`,
`(1 / 4) * (n^2 - 3) * log₂ |F| - (1 / 2) * log₂ (12 / γ) ≤ P.cost`. -/
theorem qcc_detProblem_nonzero_ge (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ P : QuantumProtocol (Matrix (Fin n) (Fin n) F) (Matrix (Fin n) (Fin n) F),
      P.Solves ((1 - γ) / 2) (detProblem F n a b) →
      (1 / 4 : ℝ) * (((n ^ 2 : ℕ) : ℝ) - 3) * Real.logb 2 (Fintype.card F) -
          (1 / 2 : ℝ) * Real.logb 2 (12 / γ) ≤ (P.cost : ℝ) := by
  intro P hP
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  set Φ := detBasisMat F n b - detBasisMat F n a
  have hΦ_l1 : l1Norm Φ = 2 := by
    have hpt (X Y : Matrix (Fin n) (Fin n) F) :
        ‖Φ X Y‖ = ‖detBasisMat F n b X Y‖ + ‖detBasisMat F n a X Y‖ := by
      simp only [Φ, Matrix.sub_apply, detBasisMat, Matrix.of_apply, Real.norm_eq_abs]
      by_cases h1 : (X + Y).det = b
      · simp [h1, hab.symm]
      · by_cases h2 : (X + Y).det = a
        · simp [h2, hab]
        · simp [h1, h2]
    rw [l1Norm_eq_sum]
    simp_rw [hpt, Finset.sum_add_distrib]
    change l1Norm (detBasisMat F n b) + l1Norm (detBasisMat F n a) = 2
    rw [l1Norm_detBasisMat F hn hb, l1Norm_detBasisMat F hn ha]
    norm_num
  have hΦ_ne : Φ ≠ 0 := by
    intro h0; have : l1Norm Φ = 0 := by simp [h0, l1Norm_eq_sum]
    linarith
  have hspec_pos : 0 < specNorm Φ := specNorm_pos_of_ne_zero hΦ_ne
  have hspec_le : specNorm Φ ≤ 8 * q ^ (-(3 * ((n ^ 2 - 1 : ℕ) : ℝ) / 2)) :=
    (specNorm_detBasisMat_sub_le F hn ha hb).1.trans (specNorm_detBasisMat_sub_le F hn ha hb).2
  have hdom :
      ∑ X : Matrix (Fin n) (Fin n) F, ∑ Y : Matrix (Fin n) (Fin n) F,
        (match detProblem F n a b X Y with | some c => signVal c * Φ X Y | none => 0) = 2 := by
    have hpt (X Y : Matrix (Fin n) (Fin n) F) :
        (match detProblem F n a b X Y with | some c => signVal c * Φ X Y | none => 0) =
        ‖Φ X Y‖ := by
      simp only [detProblem_apply, detFn_apply, Φ, Matrix.sub_apply, detBasisMat, Matrix.of_apply,
        Real.norm_eq_abs]
      by_cases h1 : (X + Y).det = a
      · simp [h1, hab, signVal_false]
      · by_cases h2 : (X + Y).det = b
        · simp [h2, hab.symm, signVal_true]
        · simp [h1, h2]
    simp_rw [hpt]
    exact hΦ_l1
  have hcomp :
      ∑ X : Matrix (Fin n) (Fin n) F, ∑ Y : Matrix (Fin n) (Fin n) F,
        (if detProblem F n a b X Y = none then |Φ X Y| else 0) = 0 := by
    refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ?_
    simp only [detProblem_apply, detFn_apply, Φ, Matrix.sub_apply, detBasisMat, Matrix.of_apply]
    by_cases h1 : (X + Y).det = a
    · simp [h1]
    · by_cases h2 : (X + Y).det = b
      · simp [h2, hab.symm]
      · simp [h1, h2]
  have hat_lb : (1 / 4 : ℝ) * γ * q ^ (3 * ((n ^ 2 - 1 : ℕ) : ℝ) / 2) ≤
      approxTraceNorm (detProblem F n a b) (1 - γ) := by
    have hwit := approxTraceNorm_ge_of_witness (detProblem F n a b) (by linarith : 0 ≤ 1 - γ) hΦ_ne
    refine le_trans ?_ hwit
    have hwit_eq : approxTraceWitnessVal (detProblem F n a b) (1 - γ) Φ =
        (2 - (1 - γ) * 2 - 0) / specNorm Φ := by
      rw [approxTraceWitnessVal_eq_div]
      exact congrArg (· / specNorm Φ)
        (congrArg₂ (· - ·) (congrArg₂ (· - ·) hdom (congrArg ((1 - γ) * ·) hΦ_l1)) hcomp)
    rw [hwit_eq]
    have hnum : 2 - (1 - γ) * 2 - 0 = 2 * γ := by ring
    rw [hnum]
    calc (1 / 4 : ℝ) * γ * q ^ (3 * ((n ^ 2 - 1 : ℕ) : ℝ) / 2)
        = (2 * γ) / (8 * q ^ (-(3 * ((n ^ 2 - 1 : ℕ) : ℝ) / 2))) := by
          rw [Real.rpow_neg hq0.le]
          field_simp [(Real.rpow_pos_of_pos hq0 _).ne']; ring
      _ ≤ (2 * γ) / specNorm Φ :=
          div_le_div_of_nonneg_left (by positivity) hspec_pos hspec_le
  have hcard : √((Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) *
      Fintype.card (Matrix (Fin n) (Fin n) F)) = q ^ (n ^ 2) := by
    have hmat : (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) = q ^ (n ^ 2) := by
      have : Fintype.card (Matrix (Fin n) (Fin n) F) = Fintype.card F ^ (n ^ 2) := by
        rw [show Fintype.card (Matrix (Fin n) (Fin n) F) = Fintype.card (Fin n → Fin n → F) from
            Fintype.card_congr (Equiv.refl _),
          Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← sq]
      rw [this, Nat.cast_pow]
    rw [hmat, Real.sqrt_mul_self (by positivity)]
  have h4 := four_pow_cost_ge_approxTraceNorm (by linarith : 0 ≤ (1 - γ) / 2) hP
  rw [show 2 * ((1 - γ) / 2) = 1 - γ by ring, hcard] at h4
  have hcomb : (γ / 12) * q ^ ((((n ^ 2 : ℕ) : ℝ) - 3) / 2) ≤ (4 : ℝ) ^ P.cost := by
    have hsub : ((n ^ 2 - 1 : ℕ) : ℝ) = ((n ^ 2 : ℕ) : ℝ) - 1 := by
      have hn2 : 1 ≤ n ^ 2 := by nlinarith
      rw [Nat.cast_sub hn2, Nat.cast_one]
    have hratio : ((1 / 4 : ℝ) * γ * q ^ (3 * ((n ^ 2 - 1 : ℕ) : ℝ) / 2)) / (3 * q ^ (n ^ 2)) =
        (γ / 12) * q ^ ((((n ^ 2 : ℕ) : ℝ) - 3) / 2) := by
      rw [hsub, ← Real.rpow_natCast q (n ^ 2)]
      have hsub_r : q ^ (3 * (((n ^ 2 : ℕ) : ℝ) - 1) / 2) / q ^ ((n ^ 2 : ℕ) : ℝ) =
          q ^ ((((n ^ 2 : ℕ) : ℝ) - 3) / 2) := by
        rw [← Real.rpow_sub hq0]; congr 1; ring
      calc ((1 / 4 : ℝ) * γ * q ^ (3 * (((n ^ 2 : ℕ) : ℝ) - 1) / 2)) /
              (3 * q ^ ((n ^ 2 : ℕ) : ℝ))
          = (γ / 12) * (q ^ (3 * (((n ^ 2 : ℕ) : ℝ) - 1) / 2) / q ^ ((n ^ 2 : ℕ) : ℝ)) := by ring
        _ = (γ / 12) * q ^ ((((n ^ 2 : ℕ) : ℝ) - 3) / 2) := by rw [hsub_r]
    rw [← hratio]
    exact (div_le_div_of_nonneg_right hat_lb (by positivity)).trans h4
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcomb
  have h4eq : (4 : ℝ) ^ P.cost = (2 : ℝ) ^ (2 * P.cost) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Real.logb_mul (by positivity) (by positivity), Real.logb_rpow_eq_mul_logb_of_pos hq0] at hlog
  have hlog_inv : Real.logb 2 (γ / 12) = -Real.logb 2 (12 / γ) := by
    rw [← Real.logb_inv, inv_div]
  rw [hlog_inv] at hlog
  push_cast at hlog ⊢
  linarith

end DetNonzero

end Papers.arxiv_2410_20094
