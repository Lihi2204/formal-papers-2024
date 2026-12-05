module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Hideto Nakashima'], "An example of
   homogeneous cones whose basic relative invariant has maximal degree", arXiv:2405.09089 (v1),
   https://arxiv.org/abs/2405.09089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09089.ColZeroGramSchmidt
import Mathlib.Topology.MetricSpace.Basic

/-!
# Proof of Nakashima's Degree Algorithm (Lemma 2.1 and Remark 2.2)

This module proves Lemma 2.1 and Remark 2.2 of
Hideto Nakashima (arXiv:2405.09089v1, Section 2) under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`):

1. `IshiSystem.nakashimaL_dimMat_nonneg`: nonnegativity of all intermediate vectors `l_i^{(step)}`
   on any Ishi system `S`, established via orthogonal block-multiplication projections.
2. `IshiSystem.basicSigma_eq_nakashimaSigma`: exact equality between the canonical degree matrix
   `S.basicSigma` of the basic relative invariants `Δ_1, ..., Δ_r` and the combinatorial product
   `nakashimaSigma S.dimMat = ℰ_{r-1} ⋯ ℰ_1`.
3. `IshiSystem.isBasicRelativeInvariants_nakashimaSigma`,
   `IshiSystem.IsBasicRelativeInvariants.sigma_eq_nakashimaSigma`, and
   `IshiSystem.IsBasicRelativeInvariants.totalDegree_eq_nakashimaDegrees` (Lemma 2.1).
4. `IshiSystem.remark_2_2_sigma` and `IshiSystem.remark_2_2_degrees` (Remark 2.2): closed-form
   evaluation when `dim V_{kj} = 2^(k - j)`, yielding `deg Δ_r = 2^(r - 1)`.
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix Polynomial

namespace IshiSystem

private lemma ite_true {α : Sort*} {c : Prop} [Decidable c] (hc : c) {a b : α} :
    (if c then a else b) = a := by
  simp [hc]

private lemma ite_false {α : Sort*} {c : Prop} [Decidable c] (hc : ¬ c) {a b : α} :
    (if c then a else b) = b := by
  simp [hc]

private lemma coeff_X_pow_mul_eq' {A : Type*} [CommRing A] :
    ∀ (m : ℕ) (q : A[X]) (n : ℕ),
      (Polynomial.X ^ m * q).coeff n = if m ≤ n then q.coeff (n - m) else 0
  | 0, q, n => by simp
  | m + 1, q, 0 => by
    rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
    simp
  | m + 1, q, n + 1 => by
    rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul, coeff_X_pow_mul_eq' m q n]
    split_ifs with h1 h2
    · congr 1; omega
    · omega
    · omega
    · rfl

private lemma poly_eval_zero' {A : Type*} [CommRing A] (p : A[X]) : p.eval 0 = p.coeff 0 := by
  refine Polynomial.induction_on' p (fun f g hf hg => by simp [hf, hg]) (fun n a => ?_)
  cases n <;> simp

/-! ### Section 1: Nonnegativity of `nakashimaL` and Proof of Lemma 2.1 -/

/-- Every entry of `nakashimaL S.dimMat i step m` is nonnegative for any Ishi system `S`. -/
theorem nakashimaL_dimMat_nonneg :
    ∀ {r : ℕ} (S : IshiSystem r) (i m : Fin r) (step : ℕ),
      0 ≤ nakashimaL S.dimMat i step m
  | 0, _, i, _, _ => Fin.elim0 i
  | _ + 1, S, i, m, step => by
    cases i using Fin.cases with
    | zero =>
      cases m using Fin.cases with
      | zero =>
        rw [nakashimaL_eq_zero_of_le S.dimMat (le_refl 0)]
      | succ m' =>
        obtain ⟨v, hv⟩ := S.exists_isGenericColZero
        have hfr := S.finrank_orthSubspace_eq_nakashimaL v step m' (fun p _ => hv p)
        rw [← hfr]
        exact Nat.cast_nonneg _
    | succ i' =>
      cases m using Fin.cases with
      | zero =>
        rw [nakashimaL_eq_zero_of_le S.dimMat (Fin.zero_le _)]
      | succ m' =>
        cases step with
        | zero =>
          rw [nakashimaL_zero]
          split_ifs <;> positivity
        | succ s =>
          rw [← S.nakashimaL_tail i' m' s]
          exact nakashimaL_dimMat_nonneg S.tail i' m' s

section CancelExpProof

variable {r : ℕ} (S : IshiSystem (r + 1))

private abbrev tailMat (m p : Fin r) (M : Matrix (Fin (S.tail.n m)) (Fin (S.tail.n p)) ℝ) :
    Matrix (Fin (S.n m.succ)) (Fin (S.n p.succ)) ℝ := M

/-- Upper bound `a_k ≤ A_k` via diagonal Schur evaluation along an orthogonal unit column-`0`
frame. -/
private lemma basicCancelExp_le_target (k : Fin r) :
    S.basicCancelExp k ≤
      ∑ m : Fin r, S.tail.basicSigma k m * (1 - nakashimaEps S.dimMat m.succ 0) := by
  obtain ⟨v, hv⟩ := S.exists_isGenericColZero
  let v₀ : S.ColZeroVec := fun m =>
    if nakashimaEps S.dimMat m.succ 0 = 1 then S.gsUnit v m else 0
  let xLine : ℝ → S.ambientSpace := fun t =>
    S.mkAmbient (Fin.cases t (fun _ => 1)) fun {a b} hab =>
      Fin.cases (motive := fun a => ∀ h : b < a, S.space a b h)
        (fun h => (Fin.not_lt_zero b h).elim)
        (fun a' _ => if hb : b = 0 then hb ▸ v₀ a' else 0)
        a hab
  have hschur : ∀ t : ℝ,
      S.tailSchurMap (xLine t) =
        S.tail.diagElem (fun m => t - (nakashimaEps S.dimMat m.succ 0 : ℝ)) := by
    intro t
    apply S.tail.ambientSpace_ext
    · intro m
      rw [S.diagVal_tailSchurMap, S.tail.diagVal_diagElem]
      have hd0 : S.diagVal (xLine t) 0 = t := S.diagVal_mkAmbient _ _ 0
      have hdm : S.diagVal (xLine t) m.succ = 1 := S.diagVal_mkAmbient _ _ m.succ
      have hom : S.offBlock (xLine t) (Fin.succ_pos m) = v₀ m := by
        dsimp only [xLine]
        rw [S.offBlock_mkAmbient]
        simp
      rw [hd0, hdm, mul_one, hom]
      dsimp only [v₀]
      by_cases heps : nakashimaEps S.dimMat m.succ 0 = 1
      · rw [ite_true heps, heps, S.blockInner_gsUnit_self ((hv m).mpr heps)]
        norm_num
      · have heps0 : nakashimaEps S.dimMat m.succ 0 = 0 := by
          have := nakashimaEps_le_one S.dimMat m.succ 0
          omega
        rw [ite_false heps, heps0, S.blockInner_zero_left]
        norm_num
    · intro a b hab
      rw [S.offBlock_tailSchurMap, S.tail.offBlock_diagElem]
      apply (S.tailSpaceEquiv hab).symm.injective
      rw [LinearEquiv.symm_apply_apply, map_zero]
      have ho_ab : S.offBlock (xLine t) (Fin.succ_lt_succ_iff.mpr hab) = 0 := by
        dsimp only [xLine]
        rw [S.offBlock_mkAmbient]
        simp [Fin.succ_ne_zero]
      have hoa : S.offBlock (xLine t) (Fin.succ_pos a) = v₀ a := by
        dsimp only [xLine]; rw [S.offBlock_mkAmbient]; simp
      have hob : S.offBlock (xLine t) (Fin.succ_pos b) = v₀ b := by
        dsimp only [xLine]; rw [S.offBlock_mkAmbient]; simp
      rw [ho_ab, smul_zero, zero_sub, neg_eq_zero]
      apply Subtype.ext
      change (S.offBlock (xLine t) (Fin.succ_pos a)).1 *
          (S.offBlock (xLine t) (Fin.succ_pos b)).1ᵀ = 0
      rw [hoa, hob]
      dsimp only [v₀]
      split_ifs with ha hb
      · exact S.gsUnit_mul_transpose_eq_zero_of_ne v (ne_of_gt hab)
      · simp
      · simp
      · simp
  let qPoly : ℝ[X] :=
    (MvPolynomial.aeval fun c : S.CoordIdx =>
      match c with
      | Sum.inl i => Fin.cases Polynomial.X (fun _ => 1) i
      | Sum.inr ⟨⟨(a, b), hab⟩, ν⟩ =>
        Polynomial.C ((S.offBasis hab).repr (S.offBlock (xLine 0) hab) ν))
      (S.basicRelInv k.succ)
  have hq_eval : ∀ t : ℝ, Polynomial.eval t qPoly =
      S.evalPoly (S.basicRelInv k.succ) (xLine t) := by
    intro t
    rw [S.evalPoly_def]
    let f₁ : MvPolynomial S.CoordIdx ℝ →ₐ[ℝ] ℝ :=
      (Polynomial.aeval t).comp (MvPolynomial.aeval fun c : S.CoordIdx =>
        match c with
        | Sum.inl i => Fin.cases Polynomial.X (fun _ => 1) i
        | Sum.inr ⟨⟨(a, b), hab⟩, ν⟩ =>
          Polynomial.C ((S.offBasis hab).repr (S.offBlock (xLine 0) hab) ν))
    let f₂ : MvPolynomial S.CoordIdx ℝ →ₐ[ℝ] ℝ :=
      MvPolynomial.aeval (S.coordBasis.repr (xLine t))
    have hf : f₁ = f₂ := by
      apply MvPolynomial.algHom_ext
      intro c
      rcases c with i | ⟨⟨⟨a, b⟩, hab⟩, ν⟩
      · cases i using Fin.cases with
        | zero => simp [f₁, f₂, xLine]
        | succ m => simp [f₁, f₂, xLine]
      · have hoff : S.offBlock (xLine t) hab = S.offBlock (xLine 0) hab := by
          dsimp only [xLine]
          rw [S.offBlock_mkAmbient, S.offBlock_mkAmbient]
        simp [f₁, f₂, hoff]
    exact AlgHom.congr_fun hf _
  let Ak : ℕ := ∑ m : Fin r, S.tail.basicSigma k m * (1 - nakashimaEps S.dimMat m.succ 0)
  let rPoly : ℝ[X] :=
    ∏ m ∈ Finset.univ.filter (fun m : Fin r => nakashimaEps S.dimMat m.succ 0 = 1),
      (Polynomial.X - 1) ^ S.tail.basicSigma k m
  have hTailDiag := (S.tail.isBasicRelativeInvariants_iff.mp
    S.tail.isBasicRelativeInvariants_basicRelInv).2.2.2.1 k
  have hpoly_eq : Polynomial.X ^ S.basicCancelExp k * qPoly = Polynomial.X ^ Ak * rPoly := by
    apply Polynomial.funext
    intro t
    have hd0 : S.diagVal (xLine t) 0 = t := S.diagVal_mkAmbient _ _ 0
    have hmul := S.evalPoly_basicRelInv_succ_mul k (xLine t)
    rw [hd0] at hmul
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hq_eval t,
      hmul, hschur t, hTailDiag]
    simp only [rPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one]
    have hsplit :
        (∏ m : Fin r, (t - (nakashimaEps S.dimMat m.succ 0 : ℝ)) ^ S.tail.basicSigma k m) =
          (∏ m ∈ Finset.univ.filter (fun m : Fin r => nakashimaEps S.dimMat m.succ 0 ≠ 1),
              (t - (nakashimaEps S.dimMat m.succ 0 : ℝ)) ^ S.tail.basicSigma k m) *
            ∏ m ∈ Finset.univ.filter (fun m : Fin r => nakashimaEps S.dimMat m.succ 0 = 1),
              (t - (nakashimaEps S.dimMat m.succ 0 : ℝ)) ^ S.tail.basicSigma k m := by
      rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
    rw [hsplit]
    congr 1
    · have h0prod :
          (∏ m ∈ Finset.univ.filter (fun m : Fin r => nakashimaEps S.dimMat m.succ 0 ≠ 1),
              (t - (nakashimaEps S.dimMat m.succ 0 : ℝ)) ^ S.tail.basicSigma k m) =
            ∏ m ∈ Finset.univ.filter (fun m : Fin r => nakashimaEps S.dimMat m.succ 0 ≠ 1),
              t ^ S.tail.basicSigma k m := by
        refine Finset.prod_congr rfl fun m hm => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have heps0 : nakashimaEps S.dimMat m.succ 0 = 0 := by
          have := nakashimaEps_le_one S.dimMat m.succ 0
          omega
        rw [heps0]; simp
      have hAk_eq :
          ∑ m ∈ Finset.univ.filter (fun m : Fin r => nakashimaEps S.dimMat m.succ 0 ≠ 1),
              S.tail.basicSigma k m = Ak := by
        dsimp only [Ak]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun m : Fin r => nakashimaEps S.dimMat m.succ 0 = 1)]
        have h10 : ∑ m ∈ Finset.univ.filter (fun m : Fin r => nakashimaEps S.dimMat m.succ 0 = 1),
            S.tail.basicSigma k m * (1 - nakashimaEps S.dimMat m.succ 0) = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rw [hm]; simp
        rw [h10, zero_add]
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have heps0 : nakashimaEps S.dimMat m.succ 0 = 0 := by
          have := nakashimaEps_le_one S.dimMat m.succ 0
          omega
        rw [heps0]; simp
      rw [h0prod, Finset.prod_pow_eq_pow_sum, hAk_eq]
    · refine Finset.prod_congr rfl fun m hm => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rw [hm]; simp
  have hr0 : rPoly.coeff 0 ≠ 0 := by
    rw [← poly_eval_zero']
    simp only [rPoly, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, zero_sub]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by norm_num)
  by_contra hgt
  have hlt : Ak < S.basicCancelExp k := not_le.mp hgt
  have hcoeff := congrArg (fun P : ℝ[X] => P.coeff Ak) hpoly_eq
  rw [coeff_X_pow_mul_eq', ite_false (not_le.mpr hlt),
    coeff_X_pow_mul_eq', ite_true (le_refl Ak),
    Nat.sub_self] at hcoeff
  exact hr0 hcoeff.symm

private lemma eq_at_zero_of_continuous {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hne : ∀ s : ℝ, s ≠ 0 → f s = g s) : f 0 = g 0 := by
  by_contra h0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hf hg) 0 h0
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  exact hball hmem (hne (ε / 2) (ne_of_gt (half_pos hε)))

/-- Assemble an element of `S.ambientSpace` from `(x0, v, y)` with `x0 : ℝ`, `v : S.ColZeroVec`,
and `y : S.tail.ambientSpace`. -/
private noncomputable def mkFromColZeroTail (x0 : ℝ) (v : S.ColZeroVec) (y : S.tail.ambientSpace) :
    S.ambientSpace :=
  S.mkAmbient (Fin.cases x0 (fun m => S.tail.diagVal y m)) fun {a b} hab =>
    Fin.cases (motive := fun a => ∀ h : b < a, S.space a b h)
      (fun h => (Fin.not_lt_zero b h).elim)
      (fun a' ha' =>
        Fin.cases (motive := fun b => ∀ h : b < a'.succ, S.space a'.succ b h)
          (fun _ => v a')
          (fun _b' hb' =>
            (S.tailSpaceEquiv (Fin.succ_lt_succ_iff.mp hb')).symm
              (S.tail.offBlock y (Fin.succ_lt_succ_iff.mp hb')))
          b ha')
      a hab

private lemma mkFromColZeroTail_schur (x0 : ℝ) (v : S.ColZeroVec) (y : S.tail.ambientSpace)
    (m q : Fin r) :
    S.tailMat m q (blockMat (S.tailSchurMap (S.mkFromColZeroTail x0 v y)).1 m q) =
      x0 • S.tailMat m q (blockMat y.1 m q) - (v m).1 * (v q).1ᵀ := by
  have hx0 : S.diagVal (S.mkFromColZeroTail x0 v y) 0 = x0 := S.diagVal_mkAmbient _ _ 0
  have hv_blk : ∀ p : Fin r,
      blockMat (S.mkFromColZeroTail x0 v y).1 p.succ 0 = (v p).1 := fun p => by
    rw [← S.coe_offBlock _ (Fin.succ_pos p)]
    dsimp only [mkFromColZeroTail]
    rw [S.offBlock_mkAmbient]
    rfl
  have hy_blk : blockMat (S.mkFromColZeroTail x0 v y).1 m.succ q.succ =
      S.tailMat m q (blockMat y.1 m q) := by
    rcases lt_trichotomy q m with hqm | rfl | hmq
    · rw [← S.coe_offBlock _ (Fin.succ_lt_succ_iff.mpr hqm), ← S.tail.coe_offBlock y hqm]
      dsimp only [mkFromColZeroTail]
      rw [S.offBlock_mkAmbient]
      rfl
    · rw [S.blockMat_diag_eq, S.tail.blockMat_diag_eq]
      have hdm : S.diagVal (S.mkFromColZeroTail x0 v y) q.succ = S.tail.diagVal y q :=
        S.diagVal_mkAmbient _ _ q.succ
      rw [hdm]
      rfl
    · rw [S.blockMat_upper_eq _ (Fin.succ_lt_succ_iff.mpr hmq), S.tail.blockMat_upper_eq y hmq]
      dsimp only [mkFromColZeroTail]
      rw [S.offBlock_mkAmbient]
      rfl
  change blockMat (S.tailSchurMap (S.mkFromColZeroTail x0 v y)).1 m q = _
  rw [S.blockMat_tailSchurMap, hx0, hv_blk m, hv_blk q, hy_blk]

private lemma mul_left_inv_blockVec
    (A B : ∀ m p : Fin r, Matrix (Fin (S.n m.succ)) (Fin (S.n p.succ)) ℝ)
    (hBA_diag : ∀ q, ∑ m, B q m * A m q = 1)
    (hBA_off : ∀ {q p}, p ≠ q → ∑ m, B q m * A m p = 0)
    (v e : ∀ m : Fin r, Matrix (Fin (S.n m.succ)) (Fin (S.n 0)) ℝ)
    (hv : ∀ m, v m = ∑ p, A m p * e p) (q : Fin r) :
    ∑ m, B q m * v m = e q := by
  simp_rw [hv, Matrix.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Matrix.mul_assoc, ← Matrix.sum_mul]
  rw [Finset.sum_eq_single q]
  · rw [hBA_diag q, Matrix.one_mul]
  · intro p _ hpq; rw [hBA_off hpq, Matrix.zero_mul]
  · intro habs; exact absurd (Finset.mem_univ q) habs

private lemma block_schur_quad_eq
    (B : ∀ p m : Fin r, Matrix (Fin (S.n p.succ)) (Fin (S.n m.succ)) ℝ)
    (Y : ∀ m₁ m₂ : Fin r, Matrix (Fin (S.n m₁.succ)) (Fin (S.n m₂.succ)) ℝ)
    (v : ∀ m : Fin r, Matrix (Fin (S.n m.succ)) (Fin (S.n 0)) ℝ)
    (c : ℝ) (p q : Fin r) :
    ∑ m₁ : Fin r, ∑ m₂ : Fin r,
        B p m₁ * (c • Y m₁ m₂ - v m₁ * (v m₂)ᵀ) * (B q m₂)ᵀ =
      c • (∑ m₁ : Fin r, ∑ m₂ : Fin r, B p m₁ * Y m₁ m₂ * (B q m₂)ᵀ) -
        (∑ m₁ : Fin r, B p m₁ * v m₁) * (∑ m₂ : Fin r, B q m₂ * v m₂)ᵀ := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib,
    Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
  congr 1
  rw [Matrix.transpose_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private lemma quad_blockMat_expand (B M : Matrix S.tail.BlockIdx S.tail.BlockIdx ℝ)
    (p q : Fin r) :
    S.tailMat p q (blockMat (B * M * Bᵀ) p q) =
      ∑ m₁ : Fin r, ∑ m₂ : Fin r,
        S.tailMat p m₁ (blockMat B p m₁) * S.tailMat m₁ m₂ (blockMat M m₁ m₂) *
          (S.tailMat q m₂ (blockMat B q m₂))ᵀ := by
  change blockMat (B * M * Bᵀ) p q =
    ∑ m₁ : Fin r, ∑ m₂ : Fin r, blockMat B p m₁ * blockMat M m₁ m₂ * (blockMat B q m₂)ᵀ
  rw [blockMat_mul]
  calc ∑ m₂ : Fin r, blockMat (B * M) p m₂ * blockMat Bᵀ m₂ q
      = ∑ m₂ : Fin r, ∑ m₁ : Fin r,
          blockMat B p m₁ * blockMat M m₁ m₂ * (blockMat B q m₂)ᵀ := by
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [blockMat_mul, blockMat_transpose, Matrix.sum_mul]
    _ = _ := Finset.sum_comm

private lemma exists_gs_unipotent_schur_conj
    (v : S.ColZeroVec) (hv : S.IsGenericColZero v) (y : S.tail.ambientSpace) :
    ∃ (Uinv : Matrix S.tail.BlockIdx S.tail.BlockIdx ℝ) (y' : S.tail.ambientSpace),
      S.tail.IsLowerMat Uinv ∧
      (∀ i : Fin r, S.tail.diagCoeff Uinv i = 1) ∧
      ∀ s : ℝ, Uinv * (S.tailSchurMap (S.mkFromColZeroTail (s ^ 2) v y)).1 * Uinvᵀ =
        (s ^ 2 • y' - S.tail.diagElem (fun p =>
          if nakashimaEps S.dimMat p.succ 0 = 1 then
            (Real.sqrt (S.blockInner (Fin.succ_pos p) (S.gsDiag v p) (S.gsDiag v p))) ^ 2
          else 0)).1 := by
  let cNorm : Fin r → ℝ := fun p =>
    Real.sqrt (S.blockInner (Fin.succ_pos p) (S.gsDiag v p) (S.gsDiag v p))
  have hcNorm_pos : ∀ p : Fin r, nakashimaEps S.dimMat p.succ 0 = 1 → 0 < cNorm p := by
    intro p hp1
    have hne := (hv p).mpr hp1
    exact Real.sqrt_pos.mpr
      (lt_of_le_of_ne (S.blockInner_self_nonneg _ _)
        (Ne.symm ((S.blockInner_self_eq_zero_iff _ _).not.mpr hne)))
  let eVec : S.ColZeroVec := fun p =>
    if nakashimaEps S.dimMat p.succ 0 = 1 then cNorm p • S.gsUnit v p else 0
  let U : Matrix S.tail.BlockIdx S.tail.BlockIdx ℝ :=
    S.tail.mkLower (fun _ => 1) fun {m p} hpm =>
      if nakashimaEps S.dimMat p.succ 0 = 1 then
        S.tailSpaceEquiv hpm ((cNorm p)⁻¹ • S.mulRightTMap (S.gsUnit v p) hpm (v m))
      else 0
  have hU_low : S.tail.IsLowerMat U :=
    (S.tail.isLowerMat_mkLower_iff _ _).mpr fun _ => one_ne_zero
  have hU_diag : ∀ i : Fin r, S.tail.diagCoeff U i = 1 := fun i =>
    S.tail.diagCoeff_mkLower _ _ i
  obtain ⟨Uinv, hUinv_low, _, hUinvU⟩ := S.tail.isLowerMat_inv hU_low
  have hUinv_diag : ∀ i : Fin r, S.tail.diagCoeff Uinv i = 1 := by
    intro i
    have hmul := S.tail.diagCoeff_mul_of_isLowerMat hUinv_low hU_low i
    rw [hUinvU, hU_diag i, mul_one] at hmul
    have h1 : S.tail.diagCoeff 1 i = 1 := by
      rw [S.tail.diagCoeff_def, blockMat_one_diag]; simp
    exact hmul.symm.trans h1
  have hv_decomp : ∀ m : Fin r,
      (v m).1 = ∑ p : Fin r, S.tailMat m p (blockMat U m p) * (eVec p).1 := by
    intro m
    have hstep_m := S.gsStep_eq_sub_sum v r m
    have hstab_m : S.gsStep v r m = S.gsDiag v m := S.gsStep_eq_of_le v m (le_of_lt m.2)
    rw [hstab_m] at hstep_m
    have hvm : v m = S.gsDiag v m +
        ∑ p ∈ Finset.univ.filter (fun p : Fin r => p.1 < r ∧ p < m), S.gsProjTerm v m p :=
      eq_add_of_sub_eq hstep_m.symm
    have hdiag_eq : S.gsDiag v m = eVec m := by
      dsimp only [eVec]
      by_cases hm1 : nakashimaEps S.dimMat m.succ 0 = 1
      · rw [ite_true hm1]; exact S.gsDiag_eq_sqrt_smul_gsUnit v m
      · rw [ite_false hm1]; by_contra hne; exact hm1 ((hv m).mp hne)
    rw [hvm, hdiag_eq, Submodule.coe_add, Submodule.coe_sum]
    have hsplit : ∑ p : Fin r, S.tailMat m p (blockMat U m p) * (eVec p).1 =
        S.tailMat m m (blockMat U m m) * (eVec m).1 +
          ∑ p ∈ Finset.univ.filter (fun p : Fin r => p < m),
            S.tailMat m p (blockMat U m p) * (eVec p).1 := by
      have hsub : ∑ p : Fin r, S.tailMat m p (blockMat U m p) * (eVec p).1 =
          ∑ p ∈ insert m (Finset.univ.filter (fun p : Fin r => p < m)),
            S.tailMat m p (blockMat U m p) * (eVec p).1 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro p _ hp
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt] at hp
        have hmp : m < p := lt_of_le_of_ne hp.2 (Ne.symm hp.1)
        have hu0 : blockMat U m p = 0 := S.tail.blockMat_mkLower_upper _ _ hmp
        ext a b
        have hz : ∀ c : Fin (S.n p.succ), S.tailMat m p (blockMat U m p) a c = 0 :=
          fun c => congrFun (congrFun hu0 a) c
        simp [Matrix.mul_apply, hz]
      have hnotmem : m ∉ Finset.univ.filter (fun p : Fin r => p < m) := by simp
      rw [hsub, Finset.sum_insert hnotmem]
    rw [hsplit]
    have hdiag_U : S.tailMat m m (blockMat U m m) = 1 := by
      ext a b
      have hd : blockMat U m m = 1 := by
        dsimp only [U]; rw [S.tail.blockMat_mkLower_diag, one_smul]
      change blockMat U m m a b = (1 : Matrix (Fin (S.n m.succ)) (Fin (S.n m.succ)) ℝ) a b
      rw [hd]
      rfl
    rw [hdiag_U, Matrix.one_mul]
    congr 1
    have hfilt_eq : Finset.univ.filter (fun p : Fin r => p.1 < r ∧ p < m) =
        Finset.univ.filter (fun p : Fin r => p < m) := by
      ext p; simp
    rw [hfilt_eq]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    dsimp only [U, eVec]
    rw [S.gsProjTerm_of_lt v hp, S.tail.blockMat_mkLower_lower _ _ hp]
    by_cases hp1 : nakashimaEps S.dimMat p.succ 0 = 1
    · have hc_ne : cNorm p ≠ 0 := ne_of_gt (hcNorm_pos p hp1)
      simp only [hp1, ↓reduceIte]
      ext a b
      have hLHS : S.tailMat m p (S.tailSpaceEquiv hp
          ((cNorm p)⁻¹ • S.mulRightTMap (S.gsUnit v p) hp (v m))).1 =
          (cNorm p)⁻¹ • ((v m).1 * (S.gsUnit v p).1ᵀ) := by
        change ((cNorm p)⁻¹ • S.mulRightTMap (S.gsUnit v p) hp (v m)).1 = _
        rw [SetLike.val_smul, S.coe_mulRightTMap]
      rw [hLHS, S.coe_mulRightMap, S.coe_mulRightTMap, SetLike.val_smul]
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      symm
      calc ((cNorm p)⁻¹ * ∑ d, (v m).1 a d * (S.gsUnit v p).1ᵀ d c) *
            (cNorm p * (S.gsUnit v p).1 c b)
          = ((cNorm p)⁻¹ * cNorm p) *
              ((∑ d, (v m).1 a d * (S.gsUnit v p).1ᵀ d c) * (S.gsUnit v p).1 c b) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hc_ne, one_mul]
    · simp only [hp1, ↓reduceIte]
      have hp_zero : S.gsDiag v p = 0 := by
        by_contra hne; exact hp1 ((hv p).mp hne)
      have hu_zero : S.gsUnit v p = 0 := (S.gsUnit_eq_zero_iff v p).mpr hp_zero
      ext a b
      rw [S.coe_mulRightMap, S.coe_mulRightTMap]
      simp [hu_zero, Matrix.mul_apply]
  have hBA_diag : ∀ q : Fin r,
      ∑ m : Fin r, S.tailMat q m (blockMat Uinv q m) * S.tailMat m q (blockMat U m q) = 1 := by
    intro q
    ext a b
    have hqq : ∑ m : Fin r, blockMat Uinv q m * blockMat U m q = 1 := by
      rw [← blockMat_mul, hUinvU, blockMat_one_diag]
    exact congrFun (congrFun hqq a) b
  have hBA_off : ∀ {q p : Fin r}, p ≠ q →
      ∑ m : Fin r, S.tailMat q m (blockMat Uinv q m) * S.tailMat m p (blockMat U m p) = 0 := by
    intro q p hpq
    ext a b
    have hqp : ∑ m : Fin r, blockMat Uinv q m * blockMat U m p = 0 := by
      rw [← blockMat_mul, hUinvU]; simp [Ne.symm hpq]
    exact congrFun (congrFun hqp a) b
  have hUinv_v : ∀ q : Fin r,
      ∑ m : Fin r, S.tailMat q m (blockMat Uinv q m) * (v m).1 = (eVec q).1 :=
    S.mul_left_inv_blockVec
      (fun m p => S.tailMat m p (blockMat U m p))
      (fun q m => S.tailMat q m (blockMat Uinv q m))
      hBA_diag hBA_off (fun m => (v m).1) (fun p => (eVec p).1) hv_decomp
  let y' : S.tail.ambientSpace :=
    ⟨Uinv * y.1 * Uinvᵀ, S.tail.mul_ambient_mul_transpose_mem hUinv_low y.2⟩
  let dC : Fin r → ℝ := fun p =>
    if nakashimaEps S.dimMat p.succ 0 = 1 then (cNorm p) ^ 2 else 0
  refine ⟨Uinv, y', hUinv_low, hUinv_diag, fun s => ?_⟩
  apply matrix_ext_blockMat
  intro p q
  have he_prod :
      (eVec p).1 * (eVec q).1ᵀ = S.tailMat p q (blockMat (S.tail.diagElem dC).1 p q) := by
    by_cases hpq : p = q
    · subst hpq
      have hdiag : S.tailMat p p (blockMat (S.tail.diagElem dC).1 p p) = dC p • 1 := by
        change blockMat (S.tail.diagElem dC).1 p p = _
        rw [S.tail.blockMat_diag_eq, S.tail.diagVal_diagElem]
        rfl
      rw [hdiag]
      dsimp only [eVec, dC]
      by_cases hp1 : nakashimaEps S.dimMat p.succ 0 = 1
      · rw [ite_true hp1, ite_true hp1]
        simp only [SetLike.val_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul,
          smul_smul, S.mul_transpose_gsUnit ((hv p).mpr hp1), sq]
      · rw [ite_false hp1, ite_false hp1]; simp
    · have hoff0 : S.tailMat p q (blockMat (S.tail.diagElem dC).1 p q) = 0 := by
        change blockMat (S.tail.diagElem dC).1 p q = 0
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · rw [S.tail.blockMat_upper_eq _ hlt, S.tail.offBlock_diagElem]; simp
        · rw [← S.tail.coe_offBlock _ hgt, S.tail.offBlock_diagElem]; simp
      rw [hoff0]
      dsimp only [eVec]
      split_ifs with hp1 hq1
      · simp only [SetLike.val_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul,
          S.gsUnit_mul_transpose_eq_zero_of_ne v hpq, smul_zero]
      · simp
      · simp
      · simp
  rw [Submodule.coe_sub, SetLike.val_smul, blockMat_sub, blockMat_smul]
  change S.tailMat p q (blockMat (Uinv *
      (S.tailSchurMap (S.mkFromColZeroTail (s ^ 2) v y)).1 * Uinvᵀ) p q) =
    s ^ 2 • S.tailMat p q (blockMat (Uinv * y.1 * Uinvᵀ) p q) -
      S.tailMat p q (blockMat (S.tail.diagElem dC).1 p q)
  rw [S.quad_blockMat_expand Uinv _ p q, S.quad_blockMat_expand Uinv y.1 p q,
    ← he_prod, ← hUinv_v p, ← hUinv_v q]
  simp_rw [S.mkFromColZeroTail_schur (s ^ 2) v y]
  exact S.block_schur_quad_eq
    (fun a b => S.tailMat a b (blockMat Uinv a b))
    (fun a b => S.tailMat a b (blockMat y.1 a b))
    (fun m => (v m).1) (s ^ 2) p q

private lemma evalPoly_mkFromColZeroTail_zero_of_generic (k : Fin r)
    (hlt : S.basicCancelExp k <
      ∑ m : Fin r, S.tail.basicSigma k m * (1 - nakashimaEps S.dimMat m.succ 0))
    (v : S.ColZeroVec) (hv : S.IsGenericColZero v) (y : S.tail.ambientSpace) :
    S.evalPoly (S.basicRelInv k.succ) (S.mkFromColZeroTail 0 v y) = 0 := by
  let Ak : ℕ := ∑ m : Fin r, S.tail.basicSigma k m * (1 - nakashimaEps S.dimMat m.succ 0)
  let cNorm : Fin r → ℝ := fun p =>
    Real.sqrt (S.blockInner (Fin.succ_pos p) (S.gsDiag v p) (S.gsDiag v p))
  let dC : Fin r → ℝ := fun p =>
    if nakashimaEps S.dimMat p.succ 0 = 1 then (cNorm p) ^ 2 else 0
  obtain ⟨Uinv, y', hUinv_low, hUinv_diag, hconj_schur⟩ :=
    S.exists_gs_unipotent_schur_conj v hv y
  let Zpoly : ℝ → S.tail.ambientSpace := fun s =>
    S.tail.mkAmbient
      (fun p => if nakashimaEps S.dimMat p.succ 0 = 1 then
          s ^ 2 * S.tail.diagVal y' p - (cNorm p) ^ 2
        else S.tail.diagVal y' p)
      (fun {p q} hqp =>
        (s ^ (nakashimaEps S.dimMat p.succ 0 + nakashimaEps S.dimMat q.succ 0)) •
          S.tail.offBlock y' hqp)
  have hZ_scale : ∀ {s : ℝ} (hs : s ≠ 0),
      let D : Matrix S.tail.BlockIdx S.tail.BlockIdx ℝ :=
        S.tail.mkLower (fun p => if nakashimaEps S.dimMat p.succ 0 = 1 then 1 else s⁻¹)
          (fun _ => 0)
      D * (s ^ 2 • y' - S.tail.diagElem dC).1 * Dᵀ = (Zpoly s).1 := by
    intro s hs D
    apply matrix_ext_blockMat
    intro p q
    have hD_blk : ∀ a b : Fin r, blockMat (D * (s ^ 2 • y' - S.tail.diagElem dC).1 * Dᵀ) a b =
        (if nakashimaEps S.dimMat a.succ 0 = 1 then 1 else s⁻¹) •
          ((if nakashimaEps S.dimMat b.succ 0 = 1 then 1 else s⁻¹) •
            blockMat (s ^ 2 • y' - S.tail.diagElem dC).1 a b) := by
      intro a b
      rw [blockMat_mul, Finset.sum_eq_single b]
      · rw [blockMat_mul, Finset.sum_eq_single a]
        · dsimp only [D]
          rw [S.tail.blockMat_mkLower_diag, blockMat_transpose, S.tail.blockMat_mkLower_diag,
            Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
            Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul, mul_comm]
        · intro c _ hca
          dsimp only [D]
          rcases lt_or_gt_of_ne hca with hlt' | hgt'
          · rw [S.tail.blockMat_mkLower_lower _ _ hlt']; simp
          · rw [S.tail.blockMat_mkLower_upper _ _ hgt']; simp
        · intro habs; exact absurd (Finset.mem_univ a) habs
      · intro c _ hcb
        dsimp only [D]
        rw [blockMat_transpose]
        rcases lt_or_gt_of_ne hcb with hlt' | hgt'
        · rw [S.tail.blockMat_mkLower_lower _ _ hlt']; simp
        · rw [S.tail.blockMat_mkLower_upper _ _ hgt']; simp
      · intro habs; exact absurd (Finset.mem_univ b) habs
    have hscale_exp : ∀ a b : Fin r,
        ((if nakashimaEps S.dimMat a.succ 0 = 1 then (1 : ℝ) else s⁻¹) *
          (if nakashimaEps S.dimMat b.succ 0 = 1 then (1 : ℝ) else s⁻¹)) * s ^ 2 =
          s ^ (nakashimaEps S.dimMat a.succ 0 + nakashimaEps S.dimMat b.succ 0) := by
      intro a b
      have ha_le := nakashimaEps_le_one S.dimMat a.succ 0
      have hb_le := nakashimaEps_le_one S.dimMat b.succ 0
      rcases Nat.eq_zero_or_pos (nakashimaEps S.dimMat a.succ 0) with ha0 | ha1 <;>
        rcases Nat.eq_zero_or_pos (nakashimaEps S.dimMat b.succ 0) with hb0 | hb1
      · rw [ha0, hb0]
        simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, pow_zero]
        field_simp [hs]
      · have hb' : nakashimaEps S.dimMat b.succ 0 = 1 := by omega
        rw [ha0, hb']
        simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, pow_one]
        field_simp [hs]
      · have ha' : nakashimaEps S.dimMat a.succ 0 = 1 := by omega
        rw [ha', hb0]
        simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, pow_one]
        field_simp [hs]
      · have ha' : nakashimaEps S.dimMat a.succ 0 = 1 := by omega
        have hb' : nakashimaEps S.dimMat b.succ 0 = 1 := by omega
        rw [ha', hb']
        norm_num
    rw [hD_blk p q]
    rcases lt_trichotomy q p with hqp | rfl | hpq
    · rw [← S.tail.coe_offBlock _ hqp, ← S.tail.coe_offBlock (Zpoly s) hqp]
      dsimp only [Zpoly]
      rw [S.tail.offBlock_mkAmbient, S.tail.offBlock_sub, S.tail.offBlock_smul,
        S.tail.offBlock_diagElem, sub_zero, SetLike.val_smul, SetLike.val_smul, smul_smul,
        smul_smul]
      exact congrArg (· • (S.tail.offBlock y' hqp).1) (hscale_exp p q)
    · rw [S.tail.blockMat_diag_eq, S.tail.blockMat_diag_eq (Zpoly s) q,
        S.tail.diagVal_sub, S.tail.diagVal_smul, S.tail.diagVal_diagElem]
      have hdZ : S.tail.diagVal (Zpoly s) q =
          if nakashimaEps S.dimMat q.succ 0 = 1 then
            s ^ 2 * S.tail.diagVal y' q - (cNorm q) ^ 2
          else S.tail.diagVal y' q := S.tail.diagVal_mkAmbient _ _ q
      rw [hdZ, smul_smul, smul_smul]
      refine congrArg (· • (1 : Matrix (Fin (S.tail.n q)) (Fin (S.tail.n q)) ℝ)) ?_
      dsimp only [dC]
      by_cases hq1 : nakashimaEps S.dimMat q.succ 0 = 1
      · simp only [hq1, ↓reduceIte]; ring
      · simp only [hq1, ↓reduceIte]; field_simp [hs]; ring
    · rw [S.tail.blockMat_upper_eq _ hpq, S.tail.blockMat_upper_eq (Zpoly s) hpq]
      dsimp only [Zpoly]
      rw [S.tail.offBlock_mkAmbient, S.tail.offBlock_sub, S.tail.offBlock_smul,
        S.tail.offBlock_diagElem, sub_zero, SetLike.val_smul, SetLike.val_smul,
        Matrix.transpose_smul, Matrix.transpose_smul, smul_smul, smul_smul]
      refine congrArg (· • (S.tail.offBlock y' hpq).1ᵀ) ?_
      rw [Nat.add_comm (nakashimaEps S.dimMat q.succ 0)]
      exact hscale_exp p q
  have hEq_ne : ∀ s : ℝ, s ≠ 0 →
      S.evalPoly (S.basicRelInv k.succ) (S.mkFromColZeroTail (s ^ 2) v y) =
        s ^ (2 * (Ak - S.basicCancelExp k)) *
          S.tail.evalPoly (S.tail.basicRelInv k) (Zpoly s) := by
    intro s hs
    let D : Matrix S.tail.BlockIdx S.tail.BlockIdx ℝ :=
      S.tail.mkLower (fun p => if nakashimaEps S.dimMat p.succ 0 = 1 then 1 else s⁻¹)
        (fun _ => 0)
    have hD_low : S.tail.IsLowerMat D :=
      (S.tail.isLowerMat_mkLower_iff _ _).mpr fun p => by
        split_ifs
        · exact one_ne_zero
        · exact inv_ne_zero hs
    have hZ_conj : S.tail.evalPoly (S.tail.basicRelInv k) (Zpoly s) =
        (s ^ (2 * Ak))⁻¹ *
          S.tail.evalPoly (S.tail.basicRelInv k)
            (S.tailSchurMap (S.mkFromColZeroTail (s ^ 2) v y)) := by
      let wMid : S.tail.ambientSpace := s ^ 2 • y' - S.tail.diagElem dC
      have hwMid_eq : wMid = ⟨Uinv * (S.tailSchurMap (S.mkFromColZeroTail (s ^ 2) v y)).1 *
          Uinvᵀ, S.tail.mul_ambient_mul_transpose_mem hUinv_low
            (S.tailSchurMap (S.mkFromColZeroTail (s ^ 2) v y)).2⟩ := by
        apply Subtype.ext
        exact (hconj_schur s).symm
      have hZ_eq : Zpoly s = ⟨D * wMid.1 * Dᵀ,
          S.tail.mul_ambient_mul_transpose_mem hD_low wMid.2⟩ := by
        apply Subtype.ext
        exact (hZ_scale hs).symm
      rw [hZ_eq, S.tail.evalPoly_basicRelInv_conj k hD_low wMid _, hwMid_eq,
        S.tail.evalPoly_basicRelInv_conj k hUinv_low]
      have hU_char : (∏ i : Fin r, (S.tail.diagCoeff Uinv i) ^ (2 * S.tail.basicSigma k i)) =
          1 := Finset.prod_eq_one fun i _ => by rw [hUinv_diag i, one_pow]
      have hD_char : (∏ i : Fin r, (S.tail.diagCoeff D i) ^ (2 * S.tail.basicSigma k i)) =
          (s ^ (2 * Ak))⁻¹ := by
        have hprod :
            (∏ i : Fin r, (S.tail.diagCoeff D i) ^ (2 * S.tail.basicSigma k i)) =
              ∏ i : Fin r,
                (s⁻¹) ^ (2 * (S.tail.basicSigma k i * (1 - nakashimaEps S.dimMat i.succ 0))) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp only [D]
          rw [S.tail.diagCoeff_mkLower]
          by_cases hi1 : nakashimaEps S.dimMat i.succ 0 = 1
          · rw [ite_true hi1, hi1]; simp
          · have hi0 : nakashimaEps S.dimMat i.succ 0 = 0 := by
              have := nakashimaEps_le_one S.dimMat i.succ 0
              omega
            rw [ite_false hi1, hi0]; simp
        rw [hprod, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, inv_pow]
      rw [hU_char, one_mul, hD_char]
    apply mul_left_cancel₀ (pow_ne_zero (2 * S.basicCancelExp k) hs)
    have hx0 : S.diagVal (S.mkFromColZeroTail (s ^ 2) v y) 0 = s ^ 2 :=
      S.diagVal_mkAmbient _ _ 0
    calc s ^ (2 * S.basicCancelExp k) *
            S.evalPoly (S.basicRelInv k.succ) (S.mkFromColZeroTail (s ^ 2) v y)
        = (S.diagVal (S.mkFromColZeroTail (s ^ 2) v y) 0) ^ S.basicCancelExp k *
            S.evalPoly (S.basicRelInv k.succ) (S.mkFromColZeroTail (s ^ 2) v y) := by
          rw [hx0, ← pow_mul]
      _ = S.tail.evalPoly (S.tail.basicRelInv k)
            (S.tailSchurMap (S.mkFromColZeroTail (s ^ 2) v y)) :=
          S.evalPoly_basicRelInv_succ_mul k _
      _ = s ^ (2 * Ak) * S.tail.evalPoly (S.tail.basicRelInv k) (Zpoly s) := by
          rw [hZ_conj, mul_inv_cancel_left₀ (pow_ne_zero (2 * Ak) hs)]
      _ = s ^ (2 * S.basicCancelExp k) *
            (s ^ (2 * (Ak - S.basicCancelExp k)) *
              S.tail.evalPoly (S.tail.basicRelInv k) (Zpoly s)) := by
          have hexp : 2 * Ak = 2 * S.basicCancelExp k + 2 * (Ak - S.basicCancelExp k) := by
            have : S.basicCancelExp k < Ak := hlt
            omega
          rw [hexp, pow_add, mul_assoc]
  have hcont_x : Continuous (fun s : ℝ => S.mkFromColZeroTail (s ^ 2) v y) := by
    have hcoord : (fun s : ℝ => S.mkFromColZeroTail (s ^ 2) v y) =
        fun s => S.coordBasis.equivFun.symm (fun c =>
          if c = Sum.inl 0 then s ^ 2
          else S.coordBasis.repr (S.mkFromColZeroTail 0 v y) c) := by
      ext1 s
      apply S.coordBasis.equivFun.injective
      ext c
      rw [LinearEquiv.apply_symm_apply]
      change S.coordBasis.repr (S.mkFromColZeroTail (s ^ 2) v y) c = _
      rcases c with i | ⟨⟨⟨a, b⟩, hab⟩, ν⟩
      · cases i using Fin.cases with
        | zero => simp [mkFromColZeroTail]
        | succ m =>
          have hne : (Sum.inl m.succ : S.CoordIdx) ≠ Sum.inl 0 := by simp
          simp [hne, mkFromColZeroTail]
      · have hne : (Sum.inr ⟨⟨(a, b), hab⟩, ν⟩ : S.CoordIdx) ≠ Sum.inl 0 := by simp
        simp only [hne, ↓reduceIte, S.coordBasis_repr_inr]
        dsimp only [mkFromColZeroTail]
        rw [S.offBlock_mkAmbient, S.offBlock_mkAmbient]
    rw [hcoord]
    refine S.coordBasis.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp ?_
    refine continuous_pi fun c => ?_
    by_cases hc : c = Sum.inl 0
    · simp only [hc, ↓reduceIte]; exact continuous_pow 2
    · simp only [hc, ↓reduceIte]; exact continuous_const
  have hcont_Z : Continuous Zpoly := by
    have hcoord : Zpoly = fun s => S.tail.coordBasis.equivFun.symm (fun c =>
        match c with
        | Sum.inl p =>
          if nakashimaEps S.dimMat p.succ 0 = 1 then
            s ^ 2 * S.tail.diagVal y' p - (cNorm p) ^ 2
          else S.tail.diagVal y' p
        | Sum.inr ⟨⟨(p, q), hqp⟩, ν⟩ =>
          s ^ (nakashimaEps S.dimMat p.succ 0 + nakashimaEps S.dimMat q.succ 0) *
            (S.tail.offBasis hqp).repr (S.tail.offBlock y' hqp) ν) := by
      ext1 s
      apply S.tail.coordBasis.equivFun.injective
      ext c
      rw [LinearEquiv.apply_symm_apply]
      change S.tail.coordBasis.repr (Zpoly s) c = _
      rcases c with p | ⟨⟨⟨p, q⟩, hqp⟩, ν⟩
      · simp [Zpoly]
      · simp [Zpoly]
    rw [hcoord]
    refine S.tail.coordBasis.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp ?_
    refine continuous_pi fun c => ?_
    rcases c with p | ⟨⟨⟨p, q⟩, hqp⟩, ν⟩
    · by_cases hp1 : nakashimaEps S.dimMat p.succ 0 = 1
      · simp only [hp1, ↓reduceIte]
        exact ((continuous_pow 2).mul continuous_const).sub continuous_const
      · simp only [hp1, ↓reduceIte]; exact continuous_const
    · exact (continuous_pow _).mul continuous_const
  have h0_eq := eq_at_zero_of_continuous
    ((S.continuous_evalPoly _).comp hcont_x)
    ((continuous_pow _).mul ((S.tail.continuous_evalPoly _).comp hcont_Z))
    hEq_ne
  have hpow0 : (0 : ℝ) ^ (2 * (Ak - S.basicCancelExp k)) = 0 :=
    zero_pow (by have : S.basicCancelExp k < Ak := hlt; omega)
  simpa [hpow0] using h0_eq

/-- Lower bound `A_k ≤ a_k` via generic column-`0` Gram-Schmidt elimination, diagonal scaling
in `s → 0`, and density on the hyperplane `x_0 = 0`. -/
private lemma target_le_basicCancelExp (k : Fin r) :
    ∑ m : Fin r, S.tail.basicSigma k m * (1 - nakashimaEps S.dimMat m.succ 0) ≤
      S.basicCancelExp k := by
  let Ak : ℕ := ∑ m : Fin r, S.tail.basicSigma k m * (1 - nakashimaEps S.dimMat m.succ 0)
  by_contra hgt
  have hlt : S.basicCancelExp k < Ak := not_le.mp hgt
  have hvanish_gen : ∀ (v : S.ColZeroVec), S.IsGenericColZero v → ∀ (y : S.tail.ambientSpace),
      S.evalPoly (S.basicRelInv k.succ) (S.mkFromColZeroTail 0 v y) = 0 :=
    fun v hv y => S.evalPoly_mkFromColZeroTail_zero_of_generic k hlt v hv y
  obtain ⟨x₀, hx₀_zero, hx₀_ne⟩ := S.exists_diagVal_zero_evalPoly_basicRelInv_succ_ne_zero k
  let v₀ : S.ColZeroVec := fun m => S.offBlock x₀ (Fin.succ_pos m)
  let y₀ : S.tail.ambientSpace :=
    S.tail.mkAmbient (fun m => S.diagVal x₀ m.succ) fun {a b} hab =>
      S.tailSpaceEquiv hab (S.offBlock x₀ (Fin.succ_lt_succ_iff.mpr hab))
  have hx₀_eq : S.mkFromColZeroTail 0 v₀ y₀ = x₀ := by
    apply S.ambientSpace_ext
    · intro i
      cases i using Fin.cases with
      | zero =>
        dsimp only [mkFromColZeroTail]
        rw [S.diagVal_mkAmbient, hx₀_zero]
        rfl
      | succ m =>
        dsimp only [mkFromColZeroTail, y₀]
        rw [S.diagVal_mkAmbient, Fin.cases_succ, S.tail.diagVal_mkAmbient]
    · intro a b hab
      dsimp only [mkFromColZeroTail, v₀, y₀]
      rw [S.offBlock_mkAmbient]
      cases a using Fin.cases with
      | zero => exact (Fin.not_lt_zero b hab).elim
      | succ a' =>
        cases b using Fin.cases with
        | zero => rfl
        | succ b' =>
          dsimp only [Fin.cases_succ]
          rw [S.tail.offBlock_mkAmbient, LinearEquiv.symm_apply_apply]
  let vecOfCoords : (S.ColZeroIdx → ℝ) → S.ColZeroVec := fun f m =>
    (S.offBasis (Fin.succ_pos m)).equivFun.symm (fun ν => f ⟨m, ν⟩)
  let φ : (S.ColZeroIdx → ℝ) → ℝ := fun f =>
    S.evalPoly (S.basicRelInv k.succ) (S.mkFromColZeroTail 0 (vecOfCoords f) y₀)
  have hφ_cont : Continuous φ := by
    have hmap : (fun f : S.ColZeroIdx → ℝ => S.mkFromColZeroTail 0 (vecOfCoords f) y₀) =
        fun f => S.coordBasis.equivFun.symm (fun c =>
          match c with
          | Sum.inl _ => S.coordBasis.repr (S.mkFromColZeroTail 0 v₀ y₀) c
          | Sum.inr ⟨⟨(a, b), hab⟩, ν⟩ =>
            Fin.cases (motive := fun a => ∀ (h : b < a), Fin (S.dim a b h) → ℝ)
              (fun h _ => (Fin.not_lt_zero b h).elim)
              (fun a' ha' ν' =>
                Fin.cases (motive := fun b => ∀ (h : b < a'.succ), Fin (S.dim a'.succ b h) → ℝ)
                  (fun _ ν0 => f ⟨a', ν0⟩)
                  (fun _ _ _ => S.coordBasis.repr (S.mkFromColZeroTail 0 v₀ y₀) c)
                  b ha' ν')
              a hab ν) := by
      ext1 f
      apply S.coordBasis.equivFun.injective
      ext c
      rw [LinearEquiv.apply_symm_apply]
      change S.coordBasis.repr (S.mkFromColZeroTail 0 (vecOfCoords f) y₀) c = _
      rcases c with i | ⟨⟨⟨a, b⟩, hab⟩, ν⟩
      · cases i using Fin.cases <;> simp [mkFromColZeroTail]
      · cases a using Fin.cases with
        | zero => exact (Fin.not_lt_zero b hab).elim
        | succ a' =>
          cases b using Fin.cases with
          | zero =>
            simp only [S.coordBasis_repr_inr, Fin.cases_succ, Fin.cases_zero]
            dsimp only [mkFromColZeroTail]
            rw [S.offBlock_mkAmbient]
            simp only [Fin.cases_succ, Fin.cases_zero]
            exact congrFun ((S.offBasis (Fin.succ_pos a')).equivFun.apply_symm_apply _) ν
          | succ b' =>
            simp only [S.coordBasis_repr_inr, Fin.cases_succ]
            dsimp only [mkFromColZeroTail]
            rw [S.offBlock_mkAmbient, S.offBlock_mkAmbient]
            simp only [Fin.cases_succ]
    have hφ_eq : φ = (S.evalPoly (S.basicRelInv k.succ)) ∘
        (fun f : S.ColZeroIdx → ℝ => S.mkFromColZeroTail 0 (vecOfCoords f) y₀) := rfl
    rw [hφ_eq, hmap]
    refine (S.continuous_evalPoly _).comp ?_
    refine S.coordBasis.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp ?_
    refine continuous_pi fun c => ?_
    rcases c with i | ⟨⟨⟨a, b⟩, hab⟩, ν⟩
    · exact continuous_const
    · cases a using Fin.cases with
      | zero => exact (Fin.not_lt_zero b hab).elim
      | succ a' =>
        cases b using Fin.cases with
        | zero => exact continuous_apply (⟨a', ν⟩ : S.ColZeroIdx)
        | succ b' => exact continuous_const
  let f₀ : S.ColZeroIdx → ℝ := fun ⟨m, ν⟩ => (S.offBasis (Fin.succ_pos m)).repr (v₀ m) ν
  have hf₀_vec : vecOfCoords f₀ = v₀ := by
    ext1 m
    exact (S.offBasis (Fin.succ_pos m)).equivFun.symm_apply_apply (v₀ m)
  have hf₀_ne : φ f₀ ≠ 0 := by
    dsimp only [φ]
    rw [hf₀_vec, hx₀_eq]
    exact hx₀_ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hφ_cont continuous_const) f₀ hf₀_ne
  obtain ⟨v, hv_gen, hv_close⟩ := S.exists_genericColZero_near v₀ hε
  let f : S.ColZeroIdx → ℝ := fun ⟨m, ν⟩ => (S.offBasis (Fin.succ_pos m)).repr (v m) ν
  have hf_vec : vecOfCoords f = v := by
    ext1 m
    exact (S.offBasis (Fin.succ_pos m)).equivFun.symm_apply_apply (v m)
  have hf_mem : f ∈ Metric.ball f₀ ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    rintro ⟨m, ν⟩
    simpa [f, f₀, Real.dist_eq] using hv_close m ν
  have hf_ne : φ f ≠ 0 := hball hf_mem
  dsimp only [φ] at hf_ne
  rw [hf_vec] at hf_ne
  exact hf_ne (hvanish_gen v hv_gen y₀)

/-- Exact formula for `S.basicCancelExp k` in terms of `S.tail.basicSigma` and `nakashimaEps`. -/
theorem basicCancelExp_eq_sum (k : Fin r) :
    S.basicCancelExp k =
      ∑ m : Fin r, S.tail.basicSigma k m * (1 - nakashimaEps S.dimMat m.succ 0) := by
  exact le_antisymm (S.basicCancelExp_le_target k) (S.target_le_basicCancelExp k)

end CancelExpProof

/-- Main equality of Lemma 2.1: the canonical degree matrix `S.basicSigma` equals
`nakashimaSigma S.dimMat`. -/
theorem basicSigma_eq_nakashimaSigma :
    ∀ {r : ℕ} (S : IshiSystem r), S.basicSigma = nakashimaSigma S.dimMat
  | 0, _ => by ext j; exact Fin.elim0 j
  | r + 1, S => by
    have ih := basicSigma_eq_nakashimaSigma S.tail
    ext j i
    cases j using Fin.cases with
    | zero =>
      cases i using Fin.cases with
      | zero => rw [S.basicSigma_zero_zero, nakashimaSigma_diag]
      | succ m =>
        rw [S.basicSigma_zero_succ, nakashimaSigma_eq_zero_of_lt S.dimMat (Fin.succ_pos m)]
    | succ k =>
      cases i using Fin.cases with
      | zero =>
        rw [S.basicSigma_succ_zero, S.basicCancelExp_eq_sum k, S.nakashimaSigma_succ_zero_eq_sum k]
        simp_rw [ih]
        have hsum_add :
            (∑ m : Fin r, nakashimaSigma S.tail.dimMat k m *
                (1 - nakashimaEps S.dimMat m.succ 0)) +
              (∑ m : Fin r, nakashimaSigma S.tail.dimMat k m *
                nakashimaEps S.dimMat m.succ 0) =
              ∑ m : Fin r, nakashimaSigma S.tail.dimMat k m := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hle := nakashimaEps_le_one S.dimMat m.succ 0
          rw [← mul_add, Nat.sub_add_cancel hle, mul_one]
        omega
      | succ m =>
        rw [S.basicSigma_succ_succ, ih, S.nakashimaSigma_tail_succ_succ k m]

/-- Lemma 2.1: `S.basicRelInv` is a system of basic relative invariants of
`S` with degree matrix `nakashimaSigma S.dimMat`. -/
theorem isBasicRelativeInvariants_nakashimaSigma {r : ℕ} (S : IshiSystem r) :
    S.IsBasicRelativeInvariants S.basicRelInv (nakashimaSigma S.dimMat) := by
  rw [← S.basicSigma_eq_nakashimaSigma]
  exact S.isBasicRelativeInvariants_basicRelInv

/-- Lemma 2.1 uniqueness form: any system `(Δ, σ)` of basic relative invariants of `S` has
`σ = nakashimaSigma S.dimMat`. -/
theorem IsBasicRelativeInvariants.sigma_eq_nakashimaSigma {r : ℕ} {S : IshiSystem r}
    {Δ : Fin r → MvPolynomial S.CoordIdx ℝ} {σ : Matrix (Fin r) (Fin r) ℕ}
    (h : S.IsBasicRelativeInvariants Δ σ) :
    σ = nakashimaSigma S.dimMat := by
  exact h.eq_basicRelInv.2.trans S.basicSigma_eq_nakashimaSigma

/-- Lemma 2.1 degree vector form: any basic relative invariants `Δ` of `S` satisfy
`(Δ j).totalDegree = nakashimaDegrees S.dimMat j`. -/
theorem IsBasicRelativeInvariants.totalDegree_eq_nakashimaDegrees {r : ℕ} {S : IshiSystem r}
    {Δ : Fin r → MvPolynomial S.CoordIdx ℝ} {σ : Matrix (Fin r) (Fin r) ℕ}
    (h : S.IsBasicRelativeInvariants Δ σ) (j : Fin r) :
    (Δ j).totalDegree = nakashimaDegrees S.dimMat j := by
  rw [IsBasicRelativeInvariants.totalDegree_eq S h j, h.sigma_eq_nakashimaSigma,
    nakashimaDegrees_def]

/-! ### Section 2: Remark 2.2 (Exponential Structure Constants) -/

/-- Remark 2.2: if an Ishi system `S` satisfies `dim V_{kj} = 2^(k - j)` for all
`j < k`, then its basic relative invariant degree matrix has entries `0` (`j < k`), `1` (`j = k`),
and `2^(j - k - 1)` (`k < j`). -/
theorem remark_2_2_sigma {r : ℕ} {S : IshiSystem r}
    (hd : ∀ {k j : Fin r} (hjk : j < k), S.dim k j hjk = 2 ^ (k.1 - j.1))
    {Δ : Fin r → MvPolynomial S.CoordIdx ℝ} {σ : Matrix (Fin r) (Fin r) ℕ}
    (h : S.IsBasicRelativeInvariants Δ σ) (j k : Fin r) :
    σ j k = if j < k then 0 else if j = k then 1 else 2 ^ (j.1 - k.1 - 1) := by
  have hdim : S.dimMat = powTwoDimMat r := by
    ext a b
    by_cases hab : b < a
    · rw [S.dimMat_of_lt hab, powTwoDimMat_of_lt hab, hd hab]
    · have hle : a ≤ b := not_lt.mp hab
      rw [S.dimMat_of_le hle, powTwoDimMat_of_le hle]
  rw [h.sigma_eq_nakashimaSigma, hdim, nakashimaSigma_pow_two]

/-- Remark 2.2: if an Ishi system `S` satisfies `dim V_{kj} = 2^(k - j)` for all
`j < k`, then its `j`-th basic relative invariant has degree `2^j` (in particular,
`deg Δ_r = 2^(r - 1)` at `j = r - 1`). -/
theorem remark_2_2_degrees {r : ℕ} {S : IshiSystem r}
    (hd : ∀ {k j : Fin r} (hjk : j < k), S.dim k j hjk = 2 ^ (k.1 - j.1))
    {Δ : Fin r → MvPolynomial S.CoordIdx ℝ} {σ : Matrix (Fin r) (Fin r) ℕ}
    (h : S.IsBasicRelativeInvariants Δ σ) (j : Fin r) :
    (Δ j).totalDegree = 2 ^ j.1 := by
  have hdim : S.dimMat = powTwoDimMat r := by
    ext a b
    by_cases hab : b < a
    · rw [S.dimMat_of_lt hab, powTwoDimMat_of_lt hab, hd hab]
    · have hle : a ≤ b := not_lt.mp hab
      rw [S.dimMat_of_le hle, powTwoDimMat_of_le hle]
  rw [h.totalDegree_eq_nakashimaDegrees j, hdim, nakashimaDegrees_pow_two]

end IshiSystem

end Papers.arxiv_2405_09089
