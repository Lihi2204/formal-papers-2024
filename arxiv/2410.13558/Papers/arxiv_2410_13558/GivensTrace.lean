module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import Papers.arxiv_2410_13558.OrthogonalPolar

/-!
# Trace Expansion in Orthogonal Givens Coordinates

Formalizes the orthogonal Givens trace expansion of Section 5 (eq. (5.2)) of Haoming Wang,
*An explicit formula for zonal polynomials* (`arXiv:2410.13558`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_2410_13558.trace_diagonal_mul_mul_diagonal_mul_transpose`: expansion of
  `tr(D_β Q D_l Qᵀ)` as `∑_{r,c} β_r l_c Q_{r,c}²`.
* `Papers.arxiv_2410_13558.orthogonalParamProd_first_col_sq`,
  `Papers.arxiv_2410_13558.trace_diag_mul_givens_first_col`: first-column (`l₁`) Givens angle
  expansion of `tr(D_β Q D_l Qᵀ)`.
* `Papers.arxiv_2410_13558.orthogonalParamProd_two_cols_entries`: leading two-column (`l₂`)
  entries of `Q = orthogonalParamProd n ε θ` in Givens angles.
* `Papers.arxiv_2410_13558.erratum_eq5_2_angle_subscript_counterexample`: counterexample at
  `n = 3` showing the literal `sin² θ_{11} cos² θ_{22}` term on line 559 disagrees with the actual
  `β₂ l₁` trace coefficient `(orthogonalParamProd 3 ε θ 1 0) ^ 2`.

## Source correspondence

* `inventiones.tex` Section 5 (lines 557–565, eq. (5.2)).

## Formalization notes

* In `inventiones.tex` Section 5 (lines 559–563), the displayed
  expansion of `tr(D_β Q D_l Qᵀ)` shifts the 1-indexed angle subscripts (`θ_{22}, θ_{33}` in `l₁`
  and `θ_{12}, θ_{22}, θ_{23}` in `l₂`) by one relative to Eq. (3.1); the exact Givens
  coordinates from Eq. (3.1) are proved in `trace_diag_mul_givens_first_col` and
  `orthogonalParamProd_two_cols_entries`, and the subscript discrepancy on `β₂ l₁` is witnessed at
  `n = 3` by `erratum_eq5_2_angle_subscript_counterexample`.
-/

public section

namespace Papers.arxiv_2410_13558

open scoped Matrix

section TraceExpansion

/-- Expansion of `tr(D_β Q D_l Qᵀ)` as `∑_{r,c} β_r l_c Q_{r,c}²`. -/
theorem trace_diagonal_mul_mul_diagonal_mul_transpose {n : ℕ} (β l : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ) =
      ∑ r : Fin n, ∑ c : Fin n, β r * l c * (Q r c) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

private lemma sphVec_zero (φ : Fin 0 → ℝ) (r : Fin 1) : sphVec 0 φ r = 1 := rfl

private lemma sphVec_succ (m : ℕ) (φ : Fin (m + 1) → ℝ) :
    sphVec (m + 1) φ =
      Fin.cases (Real.cos (φ 0)) (fun r' ↦ -Real.sin (φ 0) * sphVec m (fun j ↦ φ j.succ) r') :=
  rfl

private lemma blockFront_apply_zero_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    blockFront M 0 0 = 1 := rfl

private lemma blockFront_apply_zero_succ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c' : Fin n) :
    blockFront M 0 c'.succ = 0 := rfl

private lemma blockFront_apply_succ_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (r' : Fin n) :
    blockFront M r'.succ 0 = 0 := rfl

private lemma blockFront_apply_succ_succ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (r' c' : Fin n) :
    blockFront M r'.succ c'.succ = M r' c' := rfl

private lemma coordRefl_apply (n : ℕ) (i r c : Fin n) :
    coordRefl n i r c = (Matrix.diagonal fun j ↦ if j = i then (-1 : ℝ) else 1) r c := rfl

private lemma coordRefl_mulVec_apply (n : ℕ) (i : Fin n) (v : Fin n → ℝ) (r : Fin n) :
    (coordRefl n i *ᵥ v) r = if r = i then -v r else v r := by
  rw [Matrix.mulVec, dotProduct]
  have h1 : ∑ c : Fin n, coordRefl n i r c * v c =
      ∑ c : Fin n, (if r = c then (if c = i then (-1 : ℝ) else 1) else 0) * v c := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc : coordRefl n i r c = if r = c then (if c = i then (-1 : ℝ) else 1) else 0 := by
      simp only [coordRefl_apply, Matrix.diagonal_apply]
      split_ifs <;> subst_vars <;> first | rfl | contradiction
    rw [hc]
  rw [h1]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs <;> ring

private lemma givensRot_apply (n : ℕ) (i : Fin (n - 1)) (θ : ℝ) (r c : Fin n) :
    givensRot n i θ r c =
      if r.1 = i.1 ∧ c.1 = i.1 then Real.cos θ
      else if r.1 = i.1 ∧ c.1 = i.1 + 1 then Real.sin θ
      else if r.1 = i.1 + 1 ∧ c.1 = i.1 then -Real.sin θ
      else if r.1 = i.1 + 1 ∧ c.1 = i.1 + 1 then Real.cos θ
      else if r = c then 1 else 0 := rfl

private lemma givensRot_zero_apply_ge_two_right {m : ℕ} (α : ℝ) (r : Fin (m + 2))
    (c : Fin m) :
    givensRot (m + 2) ⟨0, by omega⟩ α r c.succ.succ =
      if r = c.succ.succ then 1 else 0 := by
  have hi : (⟨0, by omega⟩ : Fin (m + 2 - 1)).1 = 0 := rfl
  rw [givensRot_apply, hi]
  by_cases hrc : r = c.succ.succ
  · subst hrc; simp
  · simp [hrc]

private lemma givensRot_zero_apply_ge_two_left {m : ℕ} (α : ℝ) (r : Fin m)
    (c : Fin (m + 2)) :
    givensRot (m + 2) ⟨0, by omega⟩ α r.succ.succ c =
      if r.succ.succ = c then 1 else 0 := by
  have hi : (⟨0, by omega⟩ : Fin (m + 2 - 1)).1 = 0 := rfl
  rw [givensRot_apply, hi]
  by_cases hrc : r.succ.succ = c
  · subst hrc; simp
  · simp [hrc]

private lemma sphVec_apply_sq (m : ℕ) (φ : Fin m → ℝ) (r : Fin (m + 1)) :
    (sphVec m φ r) ^ 2 =
      (∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < r.1), (Real.sin (φ k)) ^ 2) *
        if h : r.1 < m then (Real.cos (φ ⟨r.1, h⟩)) ^ 2 else 1 := by
  induction m with
  | zero => fin_cases r; simp [sphVec_zero]
  | succ m ih =>
    refine Fin.cases ?_ (fun r' ↦ ?_) r
    · simp [sphVec_succ]
    · simp only [sphVec_succ, Fin.cases_succ, neg_mul, neg_sq, mul_pow, ih (fun j ↦ φ j.succ) r',
        Fin.val_succ, Nat.add_lt_add_iff_right]
      have hprod :
          (∏ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.1 < r'.1 + 1), (Real.sin (φ k)) ^ 2) =
            (Real.sin (φ 0)) ^ 2 *
              ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < r'.1),
                (Real.sin (φ k.succ)) ^ 2 := by
        rw [Finset.prod_filter, Fin.prod_univ_succ]
        have h0 : (0 : Fin (m + 1)).1 < r'.1 + 1 := Nat.zero_lt_succ _
        simp only [Finset.prod_filter, Fin.val_succ, Nat.add_lt_add_iff_right, h0, ↓reduceIte]
      rw [hprod, ← mul_assoc]
      split_ifs <;> rfl

/-- Squared first-column entries of `Q = orthogonalParamProd (m + 1) ε θ`. -/
theorem orthogonalParamProd_first_col_sq {m : ℕ} (ε : Fin (m + 1) → Bool)
    (θ : Fin (m + 1) → Fin (m + 1) → ℝ) (r : Fin (m + 1)) :
    (orthogonalParamProd (m + 1) ε θ r 0) ^ 2 =
      (∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < r.1), (Real.sin (θ 0 k.castSucc)) ^ 2) *
        if h : r.1 < m then (Real.cos (θ 0 ⟨r.1, h.trans (Nat.lt_succ_self m)⟩)) ^ 2 else 1 := by
  have hcol : orthogonalParamProd (m + 1) ε θ *ᵥ Pi.single 0 (1 : ℝ) =
      (if ε 0 then coordRefl (m + 1) 0 else 1) *ᵥ sphVec m (fun j ↦ θ 0 j.castSucc) := by
    rw [orthogonalParamProd_succ, ← Matrix.mulVec_mulVec]
    have hbf : blockFront (orthogonalParamProd m (fun i ↦ ε i.succ)
        (fun i j ↦ θ i.succ j.succ)) *ᵥ Pi.single 0 (1 : ℝ) = Pi.single 0 (1 : ℝ) := by
      ext i; refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
        simp [blockFront_apply_zero_zero, blockFront_apply_succ_zero, Matrix.mulVec, dotProduct,
          Pi.single_apply]
    rw [hbf, givensBlock_zero_mulVec_single_zero]
  have hr := congrFun hcol r
  simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hr
  rw [hr]
  have hsq : ((if ε 0 = true then coordRefl (m + 1) 0 else 1) *ᵥ
      sphVec m (fun j ↦ θ 0 j.castSucc)) r ^ 2 =
      sphVec m (fun j ↦ θ 0 j.castSucc) r ^ 2 := by
    split_ifs <;> simp [coordRefl_mulVec_apply]
  rw [hsq, sphVec_apply_sq]
  simp [Fin.castSucc]

/-- First-column contribution (`c = 0`) to `tr(D_β Q D_l Qᵀ)` in Givens coordinates. -/
theorem trace_diag_mul_givens_first_col {m : ℕ} (β l : Fin (m + 1) → ℝ)
    (ε : Fin (m + 1) → Bool) (θ : Fin (m + 1) → Fin (m + 1) → ℝ) :
    ∑ r : Fin (m + 1), β r * l 0 * (orthogonalParamProd (m + 1) ε θ r 0) ^ 2 =
      ∑ r : Fin (m + 1), β r * l 0 *
        ((∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < r.1), (Real.sin (θ 0 k.castSucc)) ^ 2) *
          if h : r.1 < m then (Real.cos (θ 0 ⟨r.1, h.trans (Nat.lt_succ_self m)⟩)) ^ 2 else 1) := by
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [orthogonalParamProd_first_col_sq]

private lemma blockFront_mulVec_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin (m + 1) → ℝ) :
    (blockFront M *ᵥ v) 0 = v 0 := by
  simp [blockFront_apply_zero_zero, blockFront_apply_zero_succ, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]

private lemma blockFront_mulVec_succ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin (m + 1) → ℝ)
    (r' : Fin m) :
    (blockFront M *ᵥ v) r'.succ = (M *ᵥ fun j ↦ v j.succ) r' := by
  simp [blockFront_apply_succ_zero, blockFront_apply_succ_succ, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]

private lemma givensRot_zero_mulVec_zero {m : ℕ} (α : ℝ) (v : Fin (m + 2) → ℝ) :
    (givensRot (m + 2) ⟨0, by omega⟩ α *ᵥ v) 0 =
      Real.cos α * v 0 + Real.sin α * v 1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∑ x : Fin m,
      givensRot (m + 2) ⟨0, by omega⟩ α 0 x.succ.succ * v x.succ.succ = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      have hne : (0 : Fin (m + 2)) ≠ x.succ.succ :=
        fun h ↦ by have hv := congrArg Fin.val h; simp at hv
      rw [givensRot_zero_apply_ge_two_right, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
  rw [hrest, add_zero]
  have h0 : givensRot (m + 2) ⟨0, by omega⟩ α 0 0 = Real.cos α := by simp [givensRot_apply]
  have h1 : givensRot (m + 2) ⟨0, by omega⟩ α 0 (Fin.succ 0) = Real.sin α := by
    simp [givensRot_apply]
  rw [h0, h1]
  rfl

private lemma givensRot_zero_mulVec_succ {m : ℕ} (α : ℝ) (v : Fin (m + 2) → ℝ)
    (r' : Fin (m + 1)) :
    (givensRot (m + 2) ⟨0, by omega⟩ α *ᵥ v) r'.succ =
      if r' = 0 then -Real.sin α * v 0 + Real.cos α * v 1 else v r'.succ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun r'' ↦ ?_) r'
  · simp only [↓reduceIte]
    have hrest : ∑ x : Fin m,
        givensRot (m + 2) ⟨0, by omega⟩ α (Fin.succ 0) x.succ.succ * v x.succ.succ = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have hne : (Fin.succ 0 : Fin (m + 2)) ≠ x.succ.succ :=
          fun h ↦ by have hv := congrArg Fin.val h; simp at hv
        rw [givensRot_zero_apply_ge_two_right, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          zero_mul]
    rw [hrest, add_zero]
    have h0 : givensRot (m + 2) ⟨0, by omega⟩ α (Fin.succ 0) 0 = -Real.sin α := by
      simp [givensRot_apply]
    have h1 : givensRot (m + 2) ⟨0, by omega⟩ α (Fin.succ 0) (Fin.succ 0) = Real.cos α := by
      simp [givensRot_apply]
    rw [h0, h1]
    rfl
  · simp only [Fin.succ_ne_zero, ↓reduceIte]
    have h0 : givensRot (m + 2) ⟨0, by omega⟩ α r''.succ.succ 0 = 0 := by
      have hne : r''.succ.succ ≠ (0 : Fin (m + 2)) :=
        fun h ↦ by have hv := congrArg Fin.val h; simp at hv
      rw [givensRot_zero_apply_ge_two_left, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    have h1 : givensRot (m + 2) ⟨0, by omega⟩ α r''.succ.succ (Fin.succ 0) = 0 := by
      have hne : r''.succ.succ ≠ (Fin.succ 0 : Fin (m + 2)) :=
        fun h ↦ by have hv := congrArg Fin.val h; simp at hv
      rw [givensRot_zero_apply_ge_two_left, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    rw [h0, h1, zero_mul, zero_mul, zero_add, zero_add]
    rw [Finset.sum_eq_single r'']
    · rw [givensRot_zero_apply_ge_two_left, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
    · intro c _ hcr
      have hne : r''.succ.succ ≠ c.succ.succ :=
        fun h ↦ hcr (Fin.succ_injective m (Fin.succ_injective (m + 1) h)).symm
      rw [givensRot_zero_apply_ge_two_left, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
    · intro h; exact absurd (Finset.mem_univ r'') h

private lemma givensBlock_zero_eq_refl_mul (n : ℕ) [NeZero n] (ε₀ : Bool)
    (θ : Fin n → Fin n → ℝ) :
    givensBlock n 0 ε₀ θ =
      (if ε₀ then coordRefl n 0 else 1) * givensBlock n 0 false θ := by
  have hdef : ∀ b : Bool, givensBlock n 0 b θ =
      (if b then coordRefl n 0 else 1) *
        ((List.finRange (n - 1)).drop (0 : Fin n).1).foldr
          (fun j acc ↦ acc * givensRot n j (θ 0 ⟨j.1, by omega⟩)) 1 := fun _ ↦ rfl
  rw [hdef ε₀, hdef false]
  simp

private lemma givensRot_zero_mulVec_single_one {m : ℕ} (α : ℝ) :
    givensRot (m + 2) ⟨0, by omega⟩ α *ᵥ Pi.single (⟨1, by omega⟩ : Fin (m + 2)) (1 : ℝ) =
      Fin.cases (Real.sin α)
        (fun r' : Fin (m + 1) ↦ Real.cos α * ((Pi.single 0 (1 : ℝ) : Fin (m + 1) → ℝ) r')) := by
  have h1eq : (1 : Fin (m + 2)) = ⟨1, by omega⟩ := rfl
  ext r; refine Fin.cases ?_ (fun r' ↦ ?_) r
  · rw [givensRot_zero_mulVec_zero, h1eq, Pi.single_eq_same,
      Pi.single_eq_of_ne (by simp)]
    simp only [Fin.cases_zero]; ring
  · rw [givensRot_zero_mulVec_succ]
    refine Fin.cases ?_ (fun r'' ↦ ?_) r'
    · simp only [Fin.cases_succ, Pi.single_eq_same, ↓reduceIte]
      rw [h1eq, Pi.single_eq_same, Pi.single_eq_of_ne (by simp)]; ring
    · simp only [Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
      rw [Pi.single_eq_of_ne (by simp [Fin.ext_iff]),
        Pi.single_eq_of_ne (by simp [Fin.ext_iff]), mul_zero]

private lemma givensRot_zero_mulVec_single_ge_two {m : ℕ} (α : ℝ) (j : Fin m) :
    givensRot (m + 2) ⟨0, by omega⟩ α *ᵥ Pi.single j.succ.succ (1 : ℝ) =
      Pi.single j.succ.succ (1 : ℝ) := by
  ext r; refine Fin.cases ?_ (fun r' ↦ ?_) r
  · rw [givensRot_zero_mulVec_zero,
      Pi.single_eq_of_ne (by simp [Fin.ext_iff]),
      Pi.single_eq_of_ne (by
        intro h; have := congrArg Fin.val h; simp at this)]
    ring
  · rw [givensRot_zero_mulVec_succ]
    refine Fin.cases ?_ (fun r'' ↦ ?_) r'
    · simp only [↓reduceIte]
      rw [Pi.single_eq_of_ne (by simp [Fin.ext_iff]),
        Pi.single_eq_of_ne (by
          intro h; have := congrArg Fin.val h; simp at this),
        Pi.single_eq_of_ne (by
          intro h; have := congrArg Fin.val h; simp at this)]
      ring
    · simp

private lemma givensBlock_zero_false_mulVec_single_one_zero {m : ℕ}
    (ψ : Fin (m + 2) → Fin (m + 2) → ℝ) :
    (givensBlock (m + 2) 0 false ψ *ᵥ Pi.single (⟨1, by omega⟩ : Fin (m + 2)) (1 : ℝ)) 0 =
      Real.sin (ψ 0 0) := by
  let φ : Fin (m + 1) → ℝ := fun j ↦ ψ 0 j.castSucc
  have hsplit := givensBlock_zero_false_succ m φ ψ (fun _ ↦ rfl)
  rw [hsplit, ← Matrix.mulVec_mulVec, givensRot_zero_mulVec_single_one, blockFront_mulVec_zero]
  simp [φ]

private lemma givensBlock_zero_false_mulVec_single_one_succ {m : ℕ}
    (ψ : Fin (m + 2) → Fin (m + 2) → ℝ) (r' : Fin (m + 1)) :
    (givensBlock (m + 2) 0 false ψ *ᵥ Pi.single (⟨1, by omega⟩ : Fin (m + 2)) (1 : ℝ)) r'.succ =
      Real.cos (ψ 0 0) * sphVec m (fun j ↦ ψ 0 j.succ.castSucc) r' := by
  let φ : Fin (m + 1) → ℝ := fun j ↦ ψ 0 j.castSucc
  let ψ' : Fin (m + 1) → Fin (m + 1) → ℝ :=
    fun a b ↦ if ha : a = 0 then (if hb : b.1 < m then φ ⟨b.1 + 1, by omega⟩ else 0) else 0
  have hsplit := givensBlock_zero_false_succ m φ ψ (fun _ ↦ rfl)
  rw [hsplit, ← Matrix.mulVec_mulVec, givensRot_zero_mulVec_single_one, blockFront_mulVec_succ]
  have hlin : (givensBlock (m + 1) 0 false ψ' *ᵥ fun j : Fin (m + 1) ↦
      Fin.cases (Real.sin (φ 0))
        (fun x : Fin (m + 1) ↦ Real.cos (φ 0) * ((Pi.single 0 (1 : ℝ) : Fin (m + 1) → ℝ) x))
        j.succ) r' =
      Real.cos (φ 0) * (givensBlock (m + 1) 0 false ψ' *ᵥ Pi.single 0 (1 : ℝ)) r' := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Fin.cases_succ]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have h0 := givensBlock_zero_mulVec_single_zero m false ψ'
  simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mulVec] at h0
  rw [hlin, congrFun h0 r']
  congr 1
  · congr 1; ext j; simp only [ψ', ↓reduceDIte, Fin.val_castSucc, j.2, φ]
    exact congrArg (ψ 0) (Fin.ext rfl)

private lemma givensBlock_zero_false_mulVec_single_ge_two_zero {m : ℕ}
    (ψ : Fin (m + 2) → Fin (m + 2) → ℝ) (j : Fin m) :
    (givensBlock (m + 2) 0 false ψ *ᵥ Pi.single j.succ.succ (1 : ℝ)) 0 = 0 := by
  let φ : Fin (m + 1) → ℝ := fun c ↦ ψ 0 c.castSucc
  have hsplit := givensBlock_zero_false_succ m φ ψ (fun _ ↦ rfl)
  rw [hsplit, ← Matrix.mulVec_mulVec, givensRot_zero_mulVec_single_ge_two, blockFront_mulVec_zero,
    Pi.single_eq_of_ne (by simp [Fin.ext_iff])]

private lemma givensBlock_zero_false_mulVec_single_ge_two_succ {m : ℕ}
    (ψ : Fin (m + 2) → Fin (m + 2) → ℝ) (j : Fin m) (r' : Fin (m + 1)) :
    (givensBlock (m + 2) 0 false ψ *ᵥ Pi.single j.succ.succ (1 : ℝ)) r'.succ =
      (givensBlock (m + 1) 0 false
          (fun a b ↦ if a = 0 then (if hb : b.1 < m then ψ 0 ⟨b.1 + 1, by omega⟩ else 0) else 0) *ᵥ
        Pi.single j.succ (1 : ℝ)) r' := by
  let φ : Fin (m + 1) → ℝ := fun c ↦ ψ 0 c.castSucc
  have hsplit := givensBlock_zero_false_succ m φ ψ (fun _ ↦ rfl)
  rw [hsplit, ← Matrix.mulVec_mulVec, givensRot_zero_mulVec_single_ge_two, blockFront_mulVec_succ]
  have htail : (fun c : Fin (m + 1) ↦ (Pi.single j.succ.succ (1 : ℝ) : Fin (m + 2) → ℝ) c.succ) =
      Pi.single j.succ (1 : ℝ) := by
    funext c
    by_cases hcj : c = j.succ
    · subst hcj; simp
    · rw [Pi.single_eq_of_ne (fun h ↦ hcj (Fin.succ_injective _ h)), Pi.single_eq_of_ne hcj]
  rw [htail]
  rfl

private lemma givensBlock_zero_false_col_ge_three_rows01 {k : ℕ}
    (ψ : Fin (k + 3) → Fin (k + 3) → ℝ) (j : Fin (k + 3)) (hj : 3 ≤ j.1) :
    (givensBlock (k + 3) 0 false ψ *ᵥ Pi.single j (1 : ℝ)) 0 = 0 ∧
    (givensBlock (k + 3) 0 false ψ *ᵥ Pi.single j (1 : ℝ)) ⟨1, by omega⟩ = 0 := by
  obtain ⟨j₀, rfl⟩ : ∃ j₀ : Fin (k + 1), j = j₀.succ.succ :=
    ⟨⟨j.1 - 2, by omega⟩, by ext; simp; omega⟩
  have h0 := givensBlock_zero_false_mulVec_single_ge_two_zero ψ j₀
  have h1 : (⟨1, by omega⟩ : Fin (k + 3)) = (0 : Fin (k + 2)).succ := rfl
  refine ⟨h0, ?_⟩
  rw [h1, givensBlock_zero_false_mulVec_single_ge_two_succ]
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin k, j₀ = j₁.succ :=
    ⟨⟨j₀.1 - 1, by omega⟩, by ext; simp at hj ⊢; omega⟩
  subst hj₁
  cases k with
  | zero => exact Fin.elim0 j₁
  | succ k' => exact givensBlock_zero_false_mulVec_single_ge_two_zero _ j₁

private lemma givensBlock_zero_false_col_ge_four_row2 {k : ℕ}
    (ψ : Fin (k + 4) → Fin (k + 4) → ℝ) (j : Fin (k + 4)) (hj : 4 ≤ j.1) :
    (givensBlock (k + 4) 0 false ψ *ᵥ Pi.single j (1 : ℝ)) ⟨2, by omega⟩ = 0 := by
  obtain ⟨j₀, rfl⟩ : ∃ j₀ : Fin (k + 2), j = j₀.succ.succ :=
    ⟨⟨j.1 - 2, by omega⟩, by ext; simp; omega⟩
  have h2 : (⟨2, by omega⟩ : Fin (k + 4)) = (⟨1, by omega⟩ : Fin (k + 3)).succ := rfl
  rw [h2, givensBlock_zero_false_mulVec_single_ge_two_succ]
  have hj' : 3 ≤ j₀.succ.1 := by simp at hj ⊢; omega
  exact (givensBlock_zero_false_col_ge_three_rows01 _ j₀.succ hj').2

private lemma givensBlock_zero_false_col2_entries {k : ℕ}
    (ψ : Fin (k + 3) → Fin (k + 3) → ℝ) :
    (givensBlock (k + 3) 0 false ψ *ᵥ Pi.single (⟨2, by omega⟩ : Fin (k + 3)) (1 : ℝ)) 0 = 0 ∧
    (givensBlock (k + 3) 0 false ψ *ᵥ Pi.single (⟨2, by omega⟩ : Fin (k + 3)) (1 : ℝ))
      ⟨1, by omega⟩ = Real.sin (ψ 0 ⟨1, by omega⟩) ∧
    (givensBlock (k + 3) 0 false ψ *ᵥ Pi.single (⟨2, by omega⟩ : Fin (k + 3)) (1 : ℝ))
      ⟨2, by omega⟩ =
        Real.cos (ψ 0 ⟨1, by omega⟩) *
          sphVec k (fun j ↦ ψ 0 ⟨j.1 + 2, by omega⟩) 0 := by
  have h2eq : (⟨2, by omega⟩ : Fin (k + 3)) = (0 : Fin (k + 1)).succ.succ := rfl
  have h1eq : (⟨1, by omega⟩ : Fin (k + 3)) = (0 : Fin (k + 2)).succ := rfl
  rw [h2eq]
  refine ⟨givensBlock_zero_false_mulVec_single_ge_two_zero ψ 0, ?_, ?_⟩
  · rw [h1eq, givensBlock_zero_false_mulVec_single_ge_two_succ]
    have h1' : (0 : Fin (k + 1)).succ = (⟨1, by omega⟩ : Fin (k + 2)) := rfl
    rw [h1', givensBlock_zero_false_mulVec_single_one_zero]
    simp
  · rw [givensBlock_zero_false_mulVec_single_ge_two_succ]
    have h1' : (0 : Fin (k + 1)).succ = (⟨1, by omega⟩ : Fin (k + 2)) := rfl
    nth_rw 1 [h1']
    rw [givensBlock_zero_false_mulVec_single_one_succ]
    simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, ↓reduceDIte, zero_add]
    congr 1; congr 1; funext j
    simp only [Fin.val_castSucc, Fin.val_succ,
      show j.1 + 1 < k + 1 by omega, ↓reduceDIte]

private lemma givensBlock_zero_false_col3_row2 {k : ℕ}
    (ψ : Fin (k + 4) → Fin (k + 4) → ℝ) :
    (givensBlock (k + 4) 0 false ψ *ᵥ Pi.single (⟨3, by omega⟩ : Fin (k + 4)) (1 : ℝ))
      ⟨2, by omega⟩ = Real.sin (ψ 0 ⟨2, by omega⟩) := by
  have h3eq : (⟨3, by omega⟩ : Fin (k + 4)) = (⟨1, by omega⟩ : Fin (k + 2)).succ.succ := rfl
  have h2s : (⟨2, by omega⟩ : Fin (k + 4)) = (⟨1, by omega⟩ : Fin (k + 3)).succ := rfl
  rw [h3eq, h2s, givensBlock_zero_false_mulVec_single_ge_two_succ]
  have h2' : (⟨1, by omega⟩ : Fin (k + 2)).succ = (⟨2, by omega⟩ : Fin (k + 3)) := rfl
  rw [h2', (givensBlock_zero_false_col2_entries (k := k) _).2.1]
  rfl

private lemma orthogonalParamProd_col1_vec_decomp {k : ℕ} (ε : Fin (k + 3) → Bool)
    (θ : Fin (k + 3) → Fin (k + 3) → ℝ) :
    let w : Fin (k + 3) → ℝ :=
      Fin.cases 0 fun r' : Fin (k + 2) ↦
        ((if ε ⟨1, by omega⟩ then coordRefl (k + 2) 0 else 1) *ᵥ
          sphVec (k + 1) (fun j ↦ θ ⟨1, by omega⟩ j.castSucc.succ)) r'
    orthogonalParamProd (k + 3) ε θ *ᵥ Pi.single (⟨1, by omega⟩ : Fin (k + 3)) (1 : ℝ) =
      (if ε 0 then coordRefl (k + 3) 0 else 1) *ᵥ (givensBlock (k + 3) 0 false θ *ᵥ w) := by
  intro w
  rw [orthogonalParamProd_succ, orthogonalParamProd_succ, givensBlock_zero_eq_refl_mul,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 2
  ext r; refine Fin.cases ?_ (fun r' ↦ ?_) r
  · rw [blockFront_mulVec_zero, Pi.single_eq_of_ne (by simp)]; rfl
  · rw [blockFront_mulVec_succ]
    let e1 : Fin (k + 3) → ℝ := Pi.single ⟨1, by omega⟩ 1
    have htail : (fun j : Fin (k + 2) ↦ e1 j.succ) = Pi.single (0 : Fin (k + 2)) (1 : ℝ) := by
      funext j
      by_cases hj : j = 0
      · subst hj; simp [e1, show (0 : Fin (k + 2)).succ = ⟨1, by omega⟩ from rfl]
      · simp only [e1, Pi.single_apply, hj, ↓reduceIte]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hj (Fin.ext (by
          have := congrArg Fin.val h; simp at this; omega)))
    rw [← Matrix.mulVec_mulVec]
    change (givensBlock (k + 2) 0 (ε (Fin.succ 0)) (fun i j ↦ θ i.succ j.succ) *ᵥ
      (blockFront _ *ᵥ fun j : Fin (k + 2) ↦ e1 j.succ)) r' = _
    rw [htail]
    have hbf0 : blockFront (orthogonalParamProd (k + 1) (fun i ↦ ε i.succ.succ)
        (fun i j ↦ θ i.succ.succ j.succ.succ)) *ᵥ Pi.single (0 : Fin (k + 2)) (1 : ℝ) =
        Pi.single (0 : Fin (k + 2)) (1 : ℝ) := by
      ext i; refine Fin.cases ?_ (fun i' ↦ ?_) i
      · rw [blockFront_mulVec_zero]
      · rw [blockFront_mulVec_succ]; simp [Matrix.mulVec, dotProduct]
    rw [hbf0, givensBlock_zero_mulVec_single_zero]
    rfl

private lemma refl_mulVec_apply_zero {n : ℕ} [NeZero n] (b : Bool) (v : Fin n → ℝ) :
    ((if b then coordRefl n 0 else 1) *ᵥ v) 0 = (if b then -1 else 1) * v 0 := by
  cases b <;> simp [coordRefl_mulVec_apply]

private lemma refl_mulVec_apply_succ {n : ℕ} (b : Bool) (v : Fin (n + 1) → ℝ) (r' : Fin n) :
    ((if b then coordRefl (n + 1) 0 else 1) *ᵥ v) r'.succ = v r'.succ := by
  cases b <;> simp [coordRefl_mulVec_apply, Fin.succ_ne_zero]

/-- Leading two-column entries `(0, 0)`, `(1, 0)`, `(2, 0)`, `(0, 1)`, and `(1, 1)` of
`Q = orthogonalParamProd n ε θ` for any `n ≥ 3` and arbitrary sign flags `ε : Fin n → Bool`. -/
theorem orthogonalParamProd_two_cols_entries_general {n : ℕ} (hn : 3 ≤ n) (ε : Fin n → Bool)
    (θ : Fin n → Fin n → ℝ) :
    let Q := orthogonalParamProd n ε θ
    let s : Fin n → ℝ := fun i ↦ if ε i then -1 else 1
    Q ⟨0, by omega⟩ ⟨0, by omega⟩ = s ⟨0, by omega⟩ * Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
    Q ⟨1, by omega⟩ ⟨0, by omega⟩ =
      -Real.sin (θ ⟨0, by omega⟩ ⟨0, by omega⟩) * Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) ∧
    Q ⟨2, by omega⟩ ⟨0, by omega⟩ =
      Real.sin (θ ⟨0, by omega⟩ ⟨0, by omega⟩) * Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) *
        (if h : 4 ≤ n then Real.cos (θ ⟨0, by omega⟩ ⟨2, by omega⟩) else 1) ∧
    Q ⟨0, by omega⟩ ⟨1, by omega⟩ =
      s ⟨0, by omega⟩ * s ⟨1, by omega⟩ *
        Real.sin (θ ⟨0, by omega⟩ ⟨0, by omega⟩) * Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) ∧
    Q ⟨1, by omega⟩ ⟨1, by omega⟩ =
      s ⟨1, by omega⟩ * Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) *
          Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) * Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) -
        Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) * Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
          (if h : 4 ≤ n then Real.cos (θ ⟨1, by omega⟩ ⟨2, by omega⟩) else 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp only
  have hcol0 : orthogonalParamProd (k + 3) ε θ *ᵥ Pi.single (0 : Fin (k + 3)) (1 : ℝ) =
      (if ε 0 then coordRefl (k + 3) 0 else 1) *ᵥ sphVec (k + 2) (fun j ↦ θ 0 j.castSucc) := by
    rw [orthogonalParamProd_succ, ← Matrix.mulVec_mulVec]
    have hbf : blockFront (orthogonalParamProd (k + 2) (fun i ↦ ε i.succ)
        (fun i j ↦ θ i.succ j.succ)) *ᵥ Pi.single 0 (1 : ℝ) = Pi.single 0 (1 : ℝ) := by
      ext i; refine Fin.cases ?_ (fun i' ↦ ?_) i
      · rw [blockFront_mulVec_zero]
      · rw [blockFront_mulVec_succ]; simp [Matrix.mulVec, dotProduct]
    rw [hbf, givensBlock_zero_mulVec_single_zero]
  have h00 : orthogonalParamProd (k + 3) ε θ ⟨0, by omega⟩ ⟨0, by omega⟩ =
      (if ε ⟨0, by omega⟩ then -1 else 1) * Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) := by
    have hr := congrFun hcol0 0
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hr
    rw [show (⟨0, by omega⟩ : Fin (k + 3)) = 0 from rfl, hr, refl_mulVec_apply_zero]
    simp [sphVec_succ]
  have h10 : orthogonalParamProd (k + 3) ε θ ⟨1, by omega⟩ ⟨0, by omega⟩ =
      -Real.sin (θ ⟨0, by omega⟩ ⟨0, by omega⟩) * Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    have hr := congrFun hcol0 (0 : Fin (k + 2)).succ
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hr
    rw [show (⟨1, by omega⟩ : Fin (k + 3)) = (0 : Fin (k + 2)).succ from rfl,
      show (⟨0, by omega⟩ : Fin (k + 3)) = 0 from rfl, hr, refl_mulVec_apply_succ]
    simp [sphVec_succ]; rfl
  have h20 : orthogonalParamProd (k + 3) ε θ ⟨2, by omega⟩ ⟨0, by omega⟩ =
      Real.sin (θ ⟨0, by omega⟩ ⟨0, by omega⟩) * Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) *
        (if h : 4 ≤ k + 3 then Real.cos (θ ⟨0, by omega⟩ ⟨2, by omega⟩) else 1) := by
    have hr := congrFun hcol0 (0 : Fin (k + 1)).succ.succ
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hr
    rw [show (⟨2, by omega⟩ : Fin (k + 3)) = (0 : Fin (k + 1)).succ.succ from rfl,
      show (⟨0, by omega⟩ : Fin (k + 3)) = 0 from rfl, hr, refl_mulVec_apply_succ]
    simp only [sphVec_succ, Fin.cases_succ]
    cases k with
    | zero =>
      simp only [Nat.reduceLeDiff, ↓reduceDIte, mul_one, sphVec_zero]
      have ha0 : (0 : Fin 2).castSucc = ⟨0, by omega⟩ := rfl
      have ha1 : (0 : Fin 1).succ.castSucc = ⟨1, by omega⟩ := rfl
      have h0' : (0 : Fin 3) = ⟨0, by omega⟩ := rfl
      rw [ha0, ha1, h0']; ring
    | succ k' =>
      have hk4 : 4 ≤ k' + 1 + 3 := by omega
      simp only [hk4, ↓reduceDIte, sphVec_succ, Fin.cases_zero]
      have ha0 : (0 : Fin (k' + 3)).castSucc = ⟨0, by omega⟩ := rfl
      have ha1 : (0 : Fin (k' + 2)).succ.castSucc = ⟨1, by omega⟩ := rfl
      have ha2 : (0 : Fin (k' + 1)).succ.succ.castSucc = ⟨2, by omega⟩ := rfl
      have h0' : (0 : Fin (k' + 4)) = ⟨0, by omega⟩ := rfl
      rw [ha0, ha1, ha2, h0']; ring
  let w : Fin (k + 3) → ℝ :=
    Fin.cases 0 fun r' : Fin (k + 2) ↦
      ((if ε ⟨1, by omega⟩ then coordRefl (k + 2) 0 else 1) *ᵥ
        sphVec (k + 1) (fun j ↦ θ ⟨1, by omega⟩ j.castSucc.succ)) r'
  have hcol1 := orthogonalParamProd_col1_vec_decomp ε θ
  let idx0 : Fin (k + 3) := ⟨0, by omega⟩
  let idx1 : Fin (k + 3) := ⟨1, by omega⟩
  let idx2 : Fin (k + 3) := ⟨2, by omega⟩
  have hw0 : w idx0 = 0 := rfl
  have hw1 : w idx1 = (if ε idx1 then -1 else 1) * Real.cos (θ idx1 idx1) := by
    change ((if ε idx1 then coordRefl (k + 2) 0 else 1) *ᵥ
      sphVec (k + 1) (fun j ↦ θ idx1 j.castSucc.succ)) 0 = _
    rw [refl_mulVec_apply_zero]; simp [sphVec_succ]; rfl
  have hw2 : w idx2 = -Real.sin (θ idx1 idx1) *
      (if h : 4 ≤ k + 3 then Real.cos (θ idx1 ⟨2, by omega⟩) else 1) := by
    change ((if ε idx1 then coordRefl (k + 2) 0 else 1) *ᵥ
      sphVec (k + 1) (fun j ↦ θ idx1 j.castSucc.succ)) (0 : Fin (k + 1)).succ = _
    rw [refl_mulVec_apply_succ, sphVec_succ]
    simp only [Fin.cases_succ]
    cases k with
    | zero => simp [sphVec_zero]; rfl
    | succ k' =>
      have hk4 : 4 ≤ k' + 1 + 3 := by omega
      simp only [hk4, ↓reduceDIte, sphVec_succ, Fin.cases_zero]
      rfl
  have hw_expand : ∀ r : Fin (k + 3), r = 0 ∨ r = idx1 →
      (givensBlock (k + 3) 0 false θ *ᵥ w) r =
        w idx1 * (givensBlock (k + 3) 0 false θ *ᵥ Pi.single idx1 (1 : ℝ)) r +
        w idx2 * (givensBlock (k + 3) 0 false θ *ᵥ Pi.single idx2 (1 : ℝ)) r := by
    intro r hr
    have hw_sum : w = ∑ j : Fin (k + 3), w j • Pi.single j (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hw_sum]
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have h10' : idx1 ≠ idx0 := by simp [idx0, idx1]
    have h21' : idx2 ≠ idx1 := by simp [idx1, idx2, Fin.ext_iff]
    have h20' : idx2 ≠ idx0 := by simp [idx0, idx2, Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10', Finset.mem_univ idx1⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h21',
        Finset.mem_erase.mpr ⟨h20', Finset.mem_univ idx2⟩⟩)]
    have htail : ∑ x ∈ ((Finset.univ.erase idx0).erase idx1).erase idx2,
        w x * (givensBlock (k + 3) 0 false θ *ᵥ Pi.single x (1 : ℝ)) r = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx0 : x ≠ idx0 :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).1
      have hx1 : x ≠ idx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hx2 : x ≠ idx2 := (Finset.mem_erase.mp hx).1
      have hx3 : 3 ≤ x.1 := by
        have h0 : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h)
        have h1 : x.1 ≠ 1 := fun h ↦ hx1 (Fin.ext h)
        have h2 : x.1 ≠ 2 := fun h ↦ hx2 (Fin.ext h)
        omega
      have h01 := givensBlock_zero_false_col_ge_three_rows01 θ x hx3
      rcases hr with rfl | rfl
      · rw [h01.1, mul_zero]
      · rw [h01.2, mul_zero]
    rw [hw0, zero_mul, zero_add, htail, add_zero]
  have hB1_0 := givensBlock_zero_false_mulVec_single_one_zero θ
  have hB1_1 : (givensBlock (k + 3) 0 false θ *ᵥ Pi.single idx1 (1 : ℝ)) idx1 =
      Real.cos (θ idx0 idx0) * Real.cos (θ idx0 idx1) := by
    have h := givensBlock_zero_false_mulVec_single_one_succ θ 0
    simpa [idx0, idx1, sphVec_succ] using h
  have hB2 := givensBlock_zero_false_col2_entries θ
  refine ⟨h00, h10, h20, ?_, ?_⟩
  · have hr := congrFun hcol1 0
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hr
    rw [show (⟨0, by omega⟩ : Fin (k + 3)) = 0 from rfl, hr, refl_mulVec_apply_zero,
      hw_expand 0 (Or.inl rfl), hw1, hB1_0, hB2.1]
    have h0' : (0 : Fin (k + 3)) = idx0 := rfl
    simp only [idx1, h0']; ring
  · have hr := congrFun hcol1 (0 : Fin (k + 2)).succ
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hr
    change orthogonalParamProd (k + 3) ε θ (0 : Fin (k + 2)).succ ⟨1, by omega⟩ = _
    rw [hr, refl_mulVec_apply_succ, show (0 : Fin (k + 2)).succ = idx1 from rfl,
      hw_expand idx1 (Or.inr rfl), hw1, hw2, hB1_1, hB2.2.1]
    have h0' : (0 : Fin (k + 3)) = idx0 := rfl
    simp only [idx1, h0']; ring

/-- Exact `(2, 1)` entry of `Q = orthogonalParamProd 3 ε θ` for arbitrary `ε : Fin 3 → Bool`. -/
theorem orthogonalParamProd_entry_two_one_three (ε : Fin 3 → Bool) (θ : Fin 3 → Fin 3 → ℝ) :
    let Q := orthogonalParamProd 3 ε θ
    let s1 : ℝ := if ε 1 then -1 else 1
    Q 2 1 =
      -s1 * Real.cos (θ 0 0) * Real.sin (θ 0 1) * Real.cos (θ 1 1) -
        Real.cos (θ 0 1) * Real.sin (θ 1 1) := by
  dsimp only
  let w : Fin 3 → ℝ :=
    Fin.cases 0 fun r' : Fin 2 ↦
      ((if ε ⟨1, by omega⟩ then coordRefl 2 0 else 1) *ᵥ
        sphVec 1 (fun j ↦ θ ⟨1, by omega⟩ j.castSucc.succ)) r'
  have hcol1 := orthogonalParamProd_col1_vec_decomp (k := 0) ε θ
  have hr := congrFun hcol1 (0 : Fin 1).succ.succ
  simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hr
  rw [show (2 : Fin 3) = (0 : Fin 1).succ.succ from rfl,
    show (1 : Fin 3) = ⟨1, by omega⟩ from rfl, hr, refl_mulVec_apply_succ]
  have hw_sum : w = ∑ j : Fin 3, w j • Pi.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have hexp : (givensBlock 3 0 false θ *ᵥ w) (0 : Fin 1).succ.succ =
      w 0 * (givensBlock 3 0 false θ *ᵥ Pi.single 0 (1 : ℝ)) 2 +
      w 1 * (givensBlock 3 0 false θ *ᵥ Pi.single 1 (1 : ℝ)) 2 +
      w 2 * (givensBlock 3 0 false θ *ᵥ Pi.single 2 (1 : ℝ)) 2 := by
    conv_lhs => rw [hw_sum]
    rw [Matrix.mulVec_sum, Finset.sum_apply, Fin.sum_univ_three]
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [hexp]
  have hw0 : w 0 = 0 := rfl
  have hw1 : w 1 = (if ε 1 then -1 else 1) * Real.cos (θ 1 1) := by
    change ((if ε 1 then coordRefl 2 0 else 1) *ᵥ sphVec 1 (fun j ↦ θ 1 j.castSucc.succ)) 0 = _
    rw [refl_mulVec_apply_zero, sphVec_succ]; rfl
  have hw2 : w 2 = -Real.sin (θ 1 1) := by
    change ((if ε 1 then coordRefl 2 0 else 1) *ᵥ
      sphVec 1 (fun j ↦ θ 1 j.castSucc.succ)) (0 : Fin 1).succ = _
    rw [refl_mulVec_apply_succ, sphVec_succ]; simp [sphVec_zero]; rfl
  have hB1 : (givensBlock 3 0 false θ *ᵥ Pi.single 1 (1 : ℝ)) 2 =
      -Real.cos (θ 0 0) * Real.sin (θ 0 1) := by
    have h := givensBlock_zero_false_mulVec_single_one_succ (m := 1) θ (0 : Fin 1).succ
    have h1' : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
    have h2' : ((0 : Fin 1).succ.succ : Fin 3) = 2 := rfl
    have ha1 : (0 : Fin 1).succ.castSucc = 1 := rfl
    rw [h1', h2'] at h
    rw [h]
    simp only [sphVec_succ, sphVec_zero, Fin.cases_succ, ha1]
    ring
  have hB2 : (givensBlock 3 0 false θ *ᵥ Pi.single 2 (1 : ℝ)) 2 = Real.cos (θ 0 1) := by
    have h := (givensBlock_zero_false_col2_entries (k := 0) θ).2.2
    simpa [sphVec_zero] using h
  rw [hw0, hw1, hw2, hB1, hB2, show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]; ring

/-- Exact `(2, 1)` entry of `Q = orthogonalParamProd n ε θ` for `n ≥ 4` and arbitrary
`ε : Fin n → Bool`. -/
theorem orthogonalParamProd_entry_two_one_ge_four {n : ℕ} (hn : 4 ≤ n) (ε : Fin n → Bool)
    (θ : Fin n → Fin n → ℝ) :
    let Q := orthogonalParamProd n ε θ
    let s1 : ℝ := if ε ⟨1, by omega⟩ then -1 else 1
    Q ⟨2, by omega⟩ ⟨1, by omega⟩ =
      -s1 * Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) *
          Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) *
          Real.cos (θ ⟨0, by omega⟩ ⟨2, by omega⟩) *
          Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) -
        Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) *
          Real.cos (θ ⟨0, by omega⟩ ⟨2, by omega⟩) *
          Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
          Real.cos (θ ⟨1, by omega⟩ ⟨2, by omega⟩) +
        Real.sin (θ ⟨0, by omega⟩ ⟨2, by omega⟩) *
          Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
          Real.sin (θ ⟨1, by omega⟩ ⟨2, by omega⟩) *
          (if h : 5 ≤ n then Real.cos (θ ⟨1, by omega⟩ ⟨3, by omega⟩) else 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp only
  let idx0 : Fin (k + 4) := ⟨0, by omega⟩
  let idx1 : Fin (k + 4) := ⟨1, by omega⟩
  let idx2 : Fin (k + 4) := ⟨2, by omega⟩
  let idx3 : Fin (k + 4) := ⟨3, by omega⟩
  let w : Fin (k + 4) → ℝ :=
    Fin.cases 0 fun r' : Fin (k + 3) ↦
      ((if ε idx1 then coordRefl (k + 3) 0 else 1) *ᵥ
        sphVec (k + 2) (fun j ↦ θ idx1 j.castSucc.succ)) r'
  have hcol1 := orthogonalParamProd_col1_vec_decomp (k := k + 1) ε θ
  have hr := congrFun hcol1 (0 : Fin (k + 2)).succ.succ
  simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hr
  rw [show (⟨2, by omega⟩ : Fin (k + 4)) = (0 : Fin (k + 2)).succ.succ from rfl, hr,
    refl_mulVec_apply_succ, show (0 : Fin (k + 2)).succ.succ = idx2 from rfl]
  have hw0 : w idx0 = 0 := rfl
  have hw1 : w idx1 = (if ε idx1 then -1 else 1) * Real.cos (θ idx1 idx1) := by
    change ((if ε idx1 then coordRefl (k + 3) 0 else 1) *ᵥ
      sphVec (k + 2) (fun j ↦ θ idx1 j.castSucc.succ)) 0 = _
    rw [refl_mulVec_apply_zero]; simp [sphVec_succ]; rfl
  have hw2 : w idx2 = -Real.sin (θ idx1 idx1) * Real.cos (θ idx1 idx2) := by
    change ((if ε idx1 then coordRefl (k + 3) 0 else 1) *ᵥ
      sphVec (k + 2) (fun j ↦ θ idx1 j.castSucc.succ)) (0 : Fin (k + 2)).succ = _
    rw [refl_mulVec_apply_succ, sphVec_succ]
    simp only [Fin.cases_succ, sphVec_succ, Fin.cases_zero]; rfl
  have hw3 : w idx3 = Real.sin (θ idx1 idx1) * Real.sin (θ idx1 idx2) *
      (if h : 5 ≤ k + 4 then Real.cos (θ idx1 ⟨3, by omega⟩) else 1) := by
    change ((if ε idx1 then coordRefl (k + 3) 0 else 1) *ᵥ
      sphVec (k + 2) (fun j ↦ θ idx1 j.castSucc.succ)) (0 : Fin (k + 1)).succ.succ = _
    rw [refl_mulVec_apply_succ, sphVec_succ]
    simp only [Fin.cases_succ, sphVec_succ]
    cases k with
    | zero =>
      simp only [Nat.reduceLeDiff, ↓reduceDIte, mul_one, sphVec_zero]
      have ha1 : (0 : Fin 2).castSucc.succ = idx1 := rfl
      have ha2 : (0 : Fin 1).succ.castSucc.succ = idx2 := rfl
      rw [ha1, ha2]; ring
    | succ k' =>
      have hk5 : 5 ≤ k' + 1 + 4 := by omega
      simp only [hk5, ↓reduceDIte, sphVec_succ, Fin.cases_zero]
      have ha1 : (0 : Fin (k' + 3)).castSucc.succ = idx1 := rfl
      have ha2 : (0 : Fin (k' + 2)).succ.castSucc.succ = idx2 := rfl
      have ha3 : (0 : Fin (k' + 1)).succ.succ.castSucc.succ = ⟨3, by omega⟩ := rfl
      rw [ha1, ha2, ha3]; ring
  have hw_expand : (givensBlock (k + 4) 0 false θ *ᵥ w) idx2 =
      w idx1 * (givensBlock (k + 4) 0 false θ *ᵥ Pi.single idx1 (1 : ℝ)) idx2 +
      w idx2 * (givensBlock (k + 4) 0 false θ *ᵥ Pi.single idx2 (1 : ℝ)) idx2 +
      w idx3 * (givensBlock (k + 4) 0 false θ *ᵥ Pi.single idx3 (1 : ℝ)) idx2 := by
    have hw_sum : w = ∑ j : Fin (k + 4), w j • Pi.single j (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hw_sum]
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have h10 : idx1 ≠ idx0 := by simp [idx0, idx1]
    have h21 : idx2 ≠ idx1 := by simp [idx1, idx2, Fin.ext_iff]
    have h20 : idx2 ≠ idx0 := by simp [idx0, idx2, Fin.ext_iff]
    have h32 : idx3 ≠ idx2 := by simp [idx2, idx3, Fin.ext_iff]
    have h31 : idx3 ≠ idx1 := by simp [idx1, idx3, Fin.ext_iff]
    have h30 : idx3 ≠ idx0 := by simp [idx0, idx3, Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ idx1⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h21,
        Finset.mem_erase.mpr ⟨h20, Finset.mem_univ idx2⟩⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h32,
        Finset.mem_erase.mpr ⟨h31, Finset.mem_erase.mpr ⟨h30, Finset.mem_univ idx3⟩⟩⟩)]
    have htail : ∑ x ∈ (((Finset.univ.erase idx0).erase idx1).erase idx2).erase idx3,
        w x * (givensBlock (k + 4) 0 false θ *ᵥ Pi.single x (1 : ℝ)) idx2 = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx3 : x ≠ idx3 := (Finset.mem_erase.mp hx).1
      have hx2 : x ≠ idx2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hx1 : x ≠ idx1 :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).1
      have hx0 : x ≠ idx0 :=
        (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).2).1
      have hx4 : 4 ≤ x.1 := by
        have h0 : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h)
        have h1 : x.1 ≠ 1 := fun h ↦ hx1 (Fin.ext h)
        have h2 : x.1 ≠ 2 := fun h ↦ hx2 (Fin.ext h)
        have h3 : x.1 ≠ 3 := fun h ↦ hx3 (Fin.ext h)
        omega
      rw [givensBlock_zero_false_col_ge_four_row2 θ x hx4, mul_zero]
    rw [hw0, zero_mul, zero_add, htail, add_zero, add_assoc]
  have hB1 : (givensBlock (k + 4) 0 false θ *ᵥ Pi.single idx1 (1 : ℝ)) idx2 =
      -Real.cos (θ idx0 idx0) * Real.sin (θ idx0 idx1) * Real.cos (θ idx0 idx2) := by
    have h := givensBlock_zero_false_mulVec_single_one_succ θ (0 : Fin (k + 2)).succ
    simp only [sphVec_succ, Fin.cases_succ, Fin.cases_zero] at h
    have ha0 : θ 0 0 = θ idx0 idx0 := rfl
    have ha1 : θ 0 (0 : Fin (k + 2)).succ.castSucc = θ idx0 idx1 := rfl
    have ha2 : θ 0 (0 : Fin (k + 1)).succ.succ.castSucc = θ idx0 idx2 := rfl
    have h2' : idx2 = (0 : Fin (k + 2)).succ.succ := rfl
    rw [← h2'] at h
    rw [h, ha0, ha1, ha2]; ring
  have hB2 : (givensBlock (k + 4) 0 false θ *ᵥ Pi.single idx2 (1 : ℝ)) idx2 =
      Real.cos (θ idx0 idx1) * Real.cos (θ idx0 idx2) := by
    have h := (givensBlock_zero_false_col2_entries (k := k + 1) θ).2.2
    simpa [idx0, idx1, idx2, sphVec_succ] using h
  have hB3 := givensBlock_zero_false_col3_row2 (k := k) θ
  rw [hw_expand, hw1, hw2, hw3, hB1, hB2, hB3]
  have h0' : (0 : Fin (k + 4)) = idx0 := rfl
  simp only [idx1, idx2, h0']; ring

/-- Leading two-column entries `(0, 1)` and `(1, 1)` of `Q = orthogonalParamProd n ε θ` when
`n ≥ 4` and `ε ⟨0, _⟩ = false`, `ε ⟨1, _⟩ = false`. -/
theorem orthogonalParamProd_two_cols_entries {n : ℕ} (hn : 4 ≤ n) (ε : Fin n → Bool)
    (hε0 : ε ⟨0, by omega⟩ = false) (hε1 : ε ⟨1, by omega⟩ = false) (θ : Fin n → Fin n → ℝ) :
    let Q := orthogonalParamProd n ε θ
    Q ⟨0, by omega⟩ ⟨1, by omega⟩ =
        Real.sin (θ ⟨0, by omega⟩ ⟨0, by omega⟩) * Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) ∧
      Q ⟨1, by omega⟩ ⟨1, by omega⟩ =
        Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) * Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) *
          Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) -
        Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) * Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
          Real.cos (θ ⟨1, by omega⟩ ⟨2, by omega⟩) := by
  have h := orthogonalParamProd_two_cols_entries_general (by omega : 3 ≤ n) ε θ
  dsimp only at h ⊢
  refine ⟨?_, ?_⟩
  · rw [h.2.2.2.1, hε0, hε1]; simp
  · rw [h.2.2.2.2, hε1]; simp [hn]

/-- Squared leading entries `(Q r 0)^2` and `(Q r 1)^2` (`r = 0, 1, 2`) for `n = 3` and arbitrary
`ε : Fin 3 → Bool`. Entries `(0, 0)`, `(1, 0)`, `(2, 0)`, and `(0, 1)` are completely independent
of `ε`, while `(1, 1)^2` and `(2, 1)^2` depend only on `ε 1` through the sign of their cross
terms. -/
theorem orthogonalParamProd_two_cols_sq_three (ε : Fin 3 → Bool) (θ : Fin 3 → Fin 3 → ℝ) :
    let Q := orthogonalParamProd 3 ε θ
    let s1 : ℝ := if ε 1 then -1 else 1
    (Q 0 0) ^ 2 = Real.cos (θ 0 0) ^ 2 ∧
    (Q 1 0) ^ 2 = Real.sin (θ 0 0) ^ 2 * Real.cos (θ 0 1) ^ 2 ∧
    (Q 2 0) ^ 2 = Real.sin (θ 0 0) ^ 2 * Real.sin (θ 0 1) ^ 2 ∧
    (Q 0 1) ^ 2 = Real.sin (θ 0 0) ^ 2 * Real.cos (θ 1 1) ^ 2 ∧
    (Q 1 1) ^ 2 =
      Real.cos (θ 0 0) ^ 2 * Real.cos (θ 0 1) ^ 2 * Real.cos (θ 1 1) ^ 2 +
        Real.sin (θ 0 1) ^ 2 * Real.sin (θ 1 1) ^ 2 -
        2 * s1 * Real.cos (θ 0 0) * Real.cos (θ 0 1) * Real.sin (θ 0 1) *
          Real.cos (θ 1 1) * Real.sin (θ 1 1) ∧
    (Q 2 1) ^ 2 =
      Real.cos (θ 0 0) ^ 2 * Real.sin (θ 0 1) ^ 2 * Real.cos (θ 1 1) ^ 2 +
        Real.cos (θ 0 1) ^ 2 * Real.sin (θ 1 1) ^ 2 +
        2 * s1 * Real.cos (θ 0 0) * Real.sin (θ 0 1) * Real.cos (θ 0 1) *
          Real.cos (θ 1 1) * Real.sin (θ 1 1) := by
  have hg := orthogonalParamProd_two_cols_entries_general (n := 3) (by omega) ε θ
  have h21 := orthogonalParamProd_entry_two_one_three ε θ
  have h0' : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1' : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2' : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  rw [h0', h1', h2'] at hg
  have h00 : orthogonalParamProd 3 ε θ 0 0 =
      (if ε 0 then (-1 : ℝ) else 1) * Real.cos (θ 0 0) := hg.1
  have h10 : orthogonalParamProd 3 ε θ 1 0 =
      -Real.sin (θ 0 0) * Real.cos (θ 0 1) := hg.2.1
  have h20 : orthogonalParamProd 3 ε θ 2 0 =
      Real.sin (θ 0 0) * Real.sin (θ 0 1) := by
    simpa only [Nat.reduceLeDiff, ↓reduceDIte, mul_one] using hg.2.2.1
  have h01 : orthogonalParamProd 3 ε θ 0 1 =
      ((if ε 0 then (-1 : ℝ) else 1) * (if ε 1 then -1 else 1)) *
        Real.sin (θ 0 0) * Real.cos (θ 1 1) := hg.2.2.2.1
  have h11 : orthogonalParamProd 3 ε θ 1 1 =
      (if ε 1 then (-1 : ℝ) else 1) * Real.cos (θ 0 0) * Real.cos (θ 0 1) * Real.cos (θ 1 1) -
        Real.sin (θ 0 1) * Real.sin (θ 1 1) := by
    simpa only [Nat.reduceLeDiff, ↓reduceDIte, mul_one] using hg.2.2.2.2
  dsimp only
  have hs0 : ((if ε 0 then (-1 : ℝ) else 1)) ^ 2 = 1 := by cases ε 0 <;> norm_num
  have hs1 : ((if ε 1 then (-1 : ℝ) else 1)) ^ 2 = 1 := by cases ε 1 <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h00, mul_pow, hs0, one_mul]
  · rw [h10]; ring
  · rw [h20]; ring
  · rw [h01]
    calc
      ((if ε 0 then (-1 : ℝ) else 1) * (if ε 1 then -1 else 1) *
          Real.sin (θ 0 0) * Real.cos (θ 1 1)) ^ 2 =
        ((if ε 0 then (-1 : ℝ) else 1) ^ 2) * ((if ε 1 then (-1 : ℝ) else 1) ^ 2) *
          Real.sin (θ 0 0) ^ 2 * Real.cos (θ 1 1) ^ 2 := by ring
      _ = Real.sin (θ 0 0) ^ 2 * Real.cos (θ 1 1) ^ 2 := by rw [hs0, hs1]; ring
  · rw [h11]
    have hexp :
        ((if ε 1 then (-1 : ℝ) else 1) * Real.cos (θ 0 0) * Real.cos (θ 0 1) * Real.cos (θ 1 1) -
          Real.sin (θ 0 1) * Real.sin (θ 1 1)) ^ 2 =
        ((if ε 1 then (-1 : ℝ) else 1) ^ 2) *
          (Real.cos (θ 0 0) ^ 2 * Real.cos (θ 0 1) ^ 2 * Real.cos (θ 1 1) ^ 2) +
        Real.sin (θ 0 1) ^ 2 * Real.sin (θ 1 1) ^ 2 -
        2 * (if ε 1 then (-1 : ℝ) else 1) * Real.cos (θ 0 0) * Real.cos (θ 0 1) *
          Real.sin (θ 0 1) * Real.cos (θ 1 1) * Real.sin (θ 1 1) := by ring
    rw [hexp, hs1, one_mul]
  · rw [h21]
    have hexp :
        (-(if ε 1 then (-1 : ℝ) else 1) * Real.cos (θ 0 0) * Real.sin (θ 0 1) * Real.cos (θ 1 1) -
          Real.cos (θ 0 1) * Real.sin (θ 1 1)) ^ 2 =
        ((if ε 1 then (-1 : ℝ) else 1) ^ 2) *
          (Real.cos (θ 0 0) ^ 2 * Real.sin (θ 0 1) ^ 2 * Real.cos (θ 1 1) ^ 2) +
        Real.cos (θ 0 1) ^ 2 * Real.sin (θ 1 1) ^ 2 +
        2 * (if ε 1 then (-1 : ℝ) else 1) * Real.cos (θ 0 0) * Real.sin (θ 0 1) *
          Real.cos (θ 0 1) * Real.cos (θ 1 1) * Real.sin (θ 1 1) := by ring
    rw [hexp, hs1, one_mul]

/-- Squared leading entries `(Q r 0)^2` and `(Q r 1)^2` (`r = 0, 1, 2`) for `n ≥ 4` and arbitrary
`ε : Fin n → Bool`, matching Eq. (5.2) including the `β₃ l₂` coefficient `(Q 2 1)^2`. Entries
`(0, 0)`, `(1, 0)`, `(2, 0)`, and `(0, 1)` are completely independent of `ε`, while `(1, 1)^2` and
`(2, 1)^2` depend only on `ε 1` through the sign of their cross terms. -/
theorem orthogonalParamProd_two_cols_sq_ge_four {n : ℕ} (hn : 4 ≤ n) (ε : Fin n → Bool)
    (θ : Fin n → Fin n → ℝ) :
    let Q := orthogonalParamProd n ε θ
    let s1 : ℝ := if ε ⟨1, by omega⟩ then -1 else 1
    let c13 : ℝ := if h : 5 ≤ n then Real.cos (θ ⟨1, by omega⟩ ⟨3, by omega⟩) else 1
    (Q ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 = Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 ∧
    (Q ⟨1, by omega⟩ ⟨0, by omega⟩) ^ 2 =
      Real.sin (θ ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 *
        Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 ∧
    (Q ⟨2, by omega⟩ ⟨0, by omega⟩) ^ 2 =
      Real.sin (θ ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 *
        Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 *
        Real.cos (θ ⟨0, by omega⟩ ⟨2, by omega⟩) ^ 2 ∧
    (Q ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 =
      Real.sin (θ ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 *
        Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) ^ 2 ∧
    (Q ⟨1, by omega⟩ ⟨1, by omega⟩) ^ 2 =
      Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 *
          Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 *
          Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) ^ 2 +
        Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 *
          Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) ^ 2 *
          Real.cos (θ ⟨1, by omega⟩ ⟨2, by omega⟩) ^ 2 -
        2 * s1 * Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) *
          Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) *
          Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) *
          Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
          Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
          Real.cos (θ ⟨1, by omega⟩ ⟨2, by omega⟩) ∧
    (Q ⟨2, by omega⟩ ⟨1, by omega⟩) ^ 2 =
      (Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) * Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) *
          Real.cos (θ ⟨0, by omega⟩ ⟨2, by omega⟩) * Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩)) ^ 2 +
        (-Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) * Real.cos (θ ⟨0, by omega⟩ ⟨2, by omega⟩) *
            Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) * Real.cos (θ ⟨1, by omega⟩ ⟨2, by omega⟩) +
          Real.sin (θ ⟨0, by omega⟩ ⟨2, by omega⟩) * Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
            Real.sin (θ ⟨1, by omega⟩ ⟨2, by omega⟩) * c13) ^ 2 -
        2 * s1 * Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) *
          Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) *
          Real.cos (θ ⟨0, by omega⟩ ⟨2, by omega⟩) *
          Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
          (-Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) * Real.cos (θ ⟨0, by omega⟩ ⟨2, by omega⟩) *
              Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) * Real.cos (θ ⟨1, by omega⟩ ⟨2, by omega⟩) +
            Real.sin (θ ⟨0, by omega⟩ ⟨2, by omega⟩) * Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
              Real.sin (θ ⟨1, by omega⟩ ⟨2, by omega⟩) * c13) := by
  have hg := orthogonalParamProd_two_cols_entries_general (by omega : 3 ≤ n) ε θ
  have h21 := orthogonalParamProd_entry_two_one_ge_four hn ε θ
  dsimp only at hg h21 ⊢
  have hs0 : ((if ε ⟨0, by omega⟩ then (-1 : ℝ) else 1)) ^ 2 = 1 := by
    cases ε ⟨0, by omega⟩ <;> norm_num
  have hs1 : ((if ε ⟨1, by omega⟩ then (-1 : ℝ) else 1)) ^ 2 = 1 := by
    cases ε ⟨1, by omega⟩ <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg.1, mul_pow, hs0, one_mul]
  · rw [hg.2.1]; ring
  · rw [hg.2.2.1]; simp only [hn, ↓reduceDIte]; ring
  · rw [hg.2.2.2.1]
    calc
      ((if ε ⟨0, by omega⟩ then (-1 : ℝ) else 1) * (if ε ⟨1, by omega⟩ then -1 else 1) *
          Real.sin (θ ⟨0, by omega⟩ ⟨0, by omega⟩) *
          Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩)) ^ 2 =
        ((if ε ⟨0, by omega⟩ then (-1 : ℝ) else 1) ^ 2) *
          ((if ε ⟨1, by omega⟩ then (-1 : ℝ) else 1) ^ 2) *
          Real.sin (θ ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 *
          Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) ^ 2 := by ring
      _ = Real.sin (θ ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 *
          Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) ^ 2 := by rw [hs0, hs1]; ring
  · rw [hg.2.2.2.2]; simp only [hn, ↓reduceDIte]
    set s1 : ℝ := if ε ⟨1, by omega⟩ then -1 else 1
    calc
      (s1 * Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) * Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) *
            Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) -
          Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) * Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
            Real.cos (θ ⟨1, by omega⟩ ⟨2, by omega⟩)) ^ 2 =
        s1 ^ 2 * (Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 *
            Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 *
            Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) ^ 2) +
          Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 *
            Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) ^ 2 *
            Real.cos (θ ⟨1, by omega⟩ ⟨2, by omega⟩) ^ 2 -
          2 * s1 * Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) *
            Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) *
            Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) *
            Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
            Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
            Real.cos (θ ⟨1, by omega⟩ ⟨2, by omega⟩) := by ring
      _ = _ := by rw [hs1, one_mul]
  · rw [h21]
    set s1 : ℝ := if ε ⟨1, by omega⟩ then -1 else 1
    set a : ℝ := Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) *
      Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) * Real.cos (θ ⟨0, by omega⟩ ⟨2, by omega⟩) *
      Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩)
    set b : ℝ := -Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) *
        Real.cos (θ ⟨0, by omega⟩ ⟨2, by omega⟩) * Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
        Real.cos (θ ⟨1, by omega⟩ ⟨2, by omega⟩) +
      Real.sin (θ ⟨0, by omega⟩ ⟨2, by omega⟩) * Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
        Real.sin (θ ⟨1, by omega⟩ ⟨2, by omega⟩) *
        (if h : 5 ≤ n then Real.cos (θ ⟨1, by omega⟩ ⟨3, by omega⟩) else 1)
    have hrew : -s1 * Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) *
          Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) * Real.cos (θ ⟨0, by omega⟩ ⟨2, by omega⟩) *
          Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) -
        Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) * Real.cos (θ ⟨0, by omega⟩ ⟨2, by omega⟩) *
          Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) * Real.cos (θ ⟨1, by omega⟩ ⟨2, by omega⟩) +
        Real.sin (θ ⟨0, by omega⟩ ⟨2, by omega⟩) * Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) *
          Real.sin (θ ⟨1, by omega⟩ ⟨2, by omega⟩) *
          (if h : 5 ≤ n then Real.cos (θ ⟨1, by omega⟩ ⟨3, by omega⟩) else 1) =
        -s1 * a + b := by dsimp only [a, b]; ring
    rw [hrew]
    calc
      (-s1 * a + b) ^ 2 = s1 ^ 2 * a ^ 2 + b ^ 2 - 2 * s1 * a * b := by ring
      _ = a ^ 2 + b ^ 2 - 2 * s1 * a * b := by rw [hs1, one_mul]
      _ = _ := by dsimp only [a, b]; ring

/-- Averaging `(Q r 1)^2` (`r = 1, 2`) over `ε 1 ∈ {false, true}` cancels the sign-dependent cross
terms and yields an expression independent of all sign flags `ε`. -/
theorem orthogonalParamProd_col1_sq_avg_eps1 {n : ℕ} (hn : 4 ≤ n) (ε : Fin n → Bool)
    (θ : Fin n → Fin n → ℝ) :
    let Q₀ := orthogonalParamProd n (Function.update ε ⟨1, by omega⟩ false) θ
    let Q₁ := orthogonalParamProd n (Function.update ε ⟨1, by omega⟩ true) θ
    ((Q₀ ⟨1, by omega⟩ ⟨1, by omega⟩) ^ 2 + (Q₁ ⟨1, by omega⟩ ⟨1, by omega⟩) ^ 2) / 2 =
      Real.cos (θ ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 *
          Real.cos (θ ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 *
          Real.cos (θ ⟨1, by omega⟩ ⟨1, by omega⟩) ^ 2 +
        Real.sin (θ ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 *
          Real.sin (θ ⟨1, by omega⟩ ⟨1, by omega⟩) ^ 2 *
          Real.cos (θ ⟨1, by omega⟩ ⟨2, by omega⟩) ^ 2 := by
  have h0 := (orthogonalParamProd_two_cols_sq_ge_four hn
    (Function.update ε ⟨1, by omega⟩ false) θ).2.2.2.2.1
  have h1 := (orthogonalParamProd_two_cols_sq_ge_four hn
    (Function.update ε ⟨1, by omega⟩ true) θ).2.2.2.2.1
  dsimp only at h0 h1 ⊢
  rw [h0, h1, Function.update_self, Function.update_self]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- Counterexample to the literal angle subscripts in the displayed trace expansion: at `n = 3`,
`ε = fun _ ↦ false`, and `θ` with `θ 0 0 = π / 2`, `θ 0 1 = π / 2`, `θ 1 1 = 0`, the
`β₂ l₁` trace coefficient `(orthogonalParamProd 3 ε θ 1 0) ^ 2` equals
`sin²(π / 2) cos²(π / 2) = 0`, whereas `Real.sin (θ 0 0) ^ 2 * Real.cos (θ 1 1) ^ 2 = 1 ≠ 0`. -/
theorem erratum_eq5_2_angle_subscript_counterexample :
    let ε : Fin 3 → Bool := fun _ ↦ false
    let θ : Fin 3 → Fin 3 → ℝ :=
      fun i j ↦ if i = 0 ∧ (j = 0 ∨ j = 1) then Real.pi / 2 else 0
    let Q := orthogonalParamProd 3 ε θ
    (Q 1 0) ^ 2 = 0 ∧
    Matrix.trace (Matrix.diagonal ![0, 1, 0] * Q * Matrix.diagonal ![1, 0, 0] * Qᵀ) = 0 ∧
    Real.sin (θ 0 0) ^ 2 * Real.cos (θ 1 1) ^ 2 = 1 ∧
    (Q 1 0) ^ 2 ≠ Real.sin (θ 0 0) ^ 2 * Real.cos (θ 1 1) ^ 2 := by
  intro ε θ Q
  have hQ10 : (Q 1 0) ^ 2 = 0 := by
    dsimp only [Q]
    rw [orthogonalParamProd_first_col_sq (m := 2) ε θ 1]
    have hflt : Finset.univ.filter (fun k : Fin 2 ↦ k.1 < (1 : Fin 3).1) = {0} := by decide
    rw [hflt]
    simp [θ, Real.cos_pi_div_two]
  have htr :
      Matrix.trace (Matrix.diagonal ![0, 1, 0] * Q * Matrix.diagonal ![1, 0, 0] * Qᵀ) = 0 := by
    rw [trace_diagonal_mul_mul_diagonal_mul_transpose, Fin.sum_univ_three]
    simp [Fin.sum_univ_three, hQ10]
  have hlit : Real.sin (θ 0 0) ^ 2 * Real.cos (θ 1 1) ^ 2 = 1 := by
    simp [θ, Real.sin_pi_div_two]
  exact ⟨hQ10, htr, hlit, by linarith⟩

end TraceExpansion

end Papers.arxiv_2410_13558
