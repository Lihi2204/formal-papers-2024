module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Engin Danis, Duc P. Truong, Derek
   DeSantis, Mark Petersen, Kim O. Rasmussen, Boian S. Alexandrov, "High-order Tensor-Train
   Finite Volume Method for Shallow Water Equations", arXiv:2408.03483 (v1),
   https://arxiv.org/abs/2408.03483v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Tensor-Train Storage, Two-Dimensional RQ–SVD Rounding, CUR Cross Interpolation, and Reciprocal
Formalizes the tensor-train (TT) algebraic and numerical linear algebra foundations for the
shallow-water TT finite volume solver under standard Lean axioms:
1. **TT representation with error, linear storage, 2D bridges, and Hadamard product**:
   `ttApproxRep`, `ttIndexSum`, `ttIndexSum_eq_eval`, `uniformInteriorRanks`,
   `storageCount_uniformInteriorRanks`, `storageCount_le_linear_in_dim`, `idx2D`, `tt2DOfMatrices`,
   `tt2DToMatrix`, `ttOnes`, `ttConst`, `ttHadamard`, `eval_ttHadamard`.
2. **Two-dimensional TT rounding via RQ orthogonalization and truncated SVD**:
   `exists_rq_factorization`, `exists_thin_rq_factorization`, `ttRound2D`,
   `frobenius_norm_sub_ttRound2D_sq`, `frobenius_norm_sub_ttRound2D_le_of_rank_le`,
   `ttRound2DTolRank`, `ttRound2DTol`, `frobenius_norm_ttRound2DTol_sub_le`.
3. **Two-dimensional TT cross interpolation via skeleton / CUR decomposition**: `ttCross2D`,
   `tt2DToMatrix_ttCross2D`, `ttCross2D_submatrix_rows_eq`, `ttCross2D_submatrix_cols_eq`,
   `tt2DToMatrix_ttCross2D_tt2DToMatrix_eq`.
4. **Taylor series approximation to the tensor-train reciprocal**: `tensorMean`, `tensorFrobNorm`,
   `taylorRecipRelShift`, `taylorRecipDelta`, `taylorRecipPartialSum`, `taylorRecipApprox`,
   `taylorRecipStepErr`, `ttTaylorRecipIter`, `roundedTaylorRecipIter`,
   `taylorRecipApproxRounded`, `inv_sub_taylorRecipApprox`, `taylorRecipStepErr_const_one`,
   `shallowWaterDepth_terminates`, `shallowWaterDepth_recip_error_le`,
   `abs_taylorRecipApproxRounded_sub_inv_le_of_add_lt_one`, and
   `exists_nonconstant_shallowWater_tt_benchmark`.
## Source correspondence
Corresponds to `arXiv:2408.03483v1` (`text.tex`):
* `\label{sec:TT-decomposition}`,
  `\label{eq:TT_def_2D}` (lines 366–430): Section 1 declarations.
* `\label{rounding}` (lines 437–442): Section 2 declarations.
* Section 3.3 (lines 443–447): Section 3 declarations.
* `\label{alg:taylor-inverse}` (lines 485–505): Sections 4–5 declarations.
## Formalization Notes
None.
-/

public section

open scoped Matrix InnerProductSpace Topology

namespace Papers.arxiv_2408_03483

/-! ### 1. TT representation with error, linear storage, 2D bridges, and Hadamard product -/

section ApproxAndContraction
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
/-- Additive decomposition `T.eval + err` of a multiway tensor into a TT contraction plus error. -/
def ttApproxRep [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n r R) (err : ((p : Fin d) → Fin (n p)) → R) :
    ((p : Fin d) → Fin (n p)) → R := T.eval + err
/-- Definitional expansion of `ttApproxRep`. -/
theorem ttApproxRep_def [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n r R) (err : ((p : Fin d) → Fin (n p)) → R) :
    ttApproxRep T err = T.eval + err := by rfl
/-- Pointwise evaluation of `ttApproxRep`. -/
@[simp, grind =] theorem ttApproxRep_apply [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n r R) (err : ((p : Fin d) → Fin (n p)) → R)
    (i : (p : Fin d) → Fin (n p)) : ttApproxRep T err i = T.eval i + err i := by rfl
/-- With zero approximation error, `ttApproxRep` reduces to exact TT evaluation `T.eval`. -/
@[simp, grind =] theorem ttApproxRep_zero_err [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n r R) : ttApproxRep T 0 = T.eval := add_zero T.eval
/-- Over a ring, `X = ttApproxRep T err` holds if and only if `err = X - T.eval`. -/
theorem eq_ttApproxRep_iff_err_eq_sub [Ring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (X : ((p : Fin d) → Fin (n p)) → R) (T : TensorTrain.TTDecomposition d n r R)
    (err : ((p : Fin d) → Fin (n p)) → R) : X = ttApproxRep T err ↔ err = X - T.eval := by
  rw [ttApproxRep_def]
  exact ⟨fun h ↦ by rw [h, add_sub_cancel_left], fun h ↦ by rw [h, add_sub_cancel]⟩
/-- Explicit multi-index sum contraction over bond-index paths `α` pinned to `0` at both ends. -/
def ttIndexSum [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n r R) (i : (p : Fin d) → Fin (n p)) : R :=
  ∑ α ∈ Finset.univ.filter (fun α : (k : Fin (d + 1)) → Fin (r k) ↦
      α 0 = ⟨0, NeZero.pos (r 0)⟩ ∧ α (Fin.last d) = ⟨0, NeZero.pos (r (Fin.last d))⟩),
    ∏ p : Fin d, T.cores p (α p.castSucc) (i p) (α p.succ)
/-- Definitional expansion of `ttIndexSum`. -/
theorem ttIndexSum_def [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n r R) (i : (p : Fin d) → Fin (n p)) :
    ttIndexSum T i =
      ∑ α ∈ Finset.univ.filter (fun α : (k : Fin (d + 1)) → Fin (r k) ↦
          α 0 = ⟨0, NeZero.pos (r 0)⟩ ∧ α (Fin.last d) = ⟨0, NeZero.pos (r (Fin.last d))⟩),
        ∏ p : Fin d, T.cores p (α p.castSucc) (i p) (α p.succ) := by rfl
private def snocBondEquiv {k : ℕ} (s : Fin (k + 2) → ℕ) :
    (((m : Fin (k + 1)) → Fin (s m.castSucc)) × Fin (s (Fin.last (k + 1)))) ≃
      ((m : Fin (k + 2)) → Fin (s m)) where
  toFun pair m := if h : m.1 < k + 1 then pair.1 ⟨m.1, h⟩ else
    Fin.cast (congrArg s (Fin.ext (by
      have hm := m.2; have hge := Nat.le_of_not_lt h
      rw [Fin.val_last]; omega))) pair.2
  invFun α := (fun m ↦ α m.castSucc, α (Fin.last (k + 1)))
  left_inv := fun ⟨α', b⟩ ↦ Prod.ext
    (funext fun m ↦ by dsimp only; exact dite_eq_left m.2)
    (by
      dsimp only
      rw [dite_eq_right (by rw [Fin.val_last]; exact Nat.lt_irrefl _)]
      exact Fin.ext rfl)
  right_inv α := funext fun m ↦ by
    dsimp only; split_ifs with h
    · have hmeq : (⟨m.1, h⟩ : Fin (k + 1)).castSucc = m := Fin.ext rfl
      cases hmeq; rfl
    · have hmlast : m = Fin.last (k + 1) :=
        Fin.ext (by rw [Fin.val_last]; have := m.2; omega)
      subst hmlast; exact Fin.ext rfl
private lemma cores_eq_of_val (T : TensorTrain.TTDecomposition d n r R)
    {p₁ p₂ : Fin d} (hp : p₁.1 = p₂.1) {α₁ : Fin (r p₁.castSucc)} {α₂ : Fin (r p₂.castSucc)}
    (hα : α₁.1 = α₂.1) {x₁ : Fin (n p₁)} {x₂ : Fin (n p₂)} (hx : x₁.1 = x₂.1)
    {β₁ : Fin (r p₁.succ)} {β₂ : Fin (r p₂.succ)} (hβ : β₁.1 = β₂.1) :
    T.cores p₁ α₁ x₁ β₁ = T.cores p₂ α₂ x₂ β₂ := by
  obtain rfl : p₁ = p₂ := Fin.ext hp
  obtain rfl : α₁ = α₂ := Fin.ext hα
  obtain rfl : x₁ = x₂ := Fin.ext hx
  obtain rfl : β₁ = β₂ := Fin.ext hβ
  rfl
/-- Equivalence between the explicit multi-index bond sum `ttIndexSum` and `T.eval`. -/
theorem ttIndexSum_eq_eval [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n r R) (i : (p : Fin d) → Fin (n p)) :
    ttIndexSum T i = T.eval i := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ d) (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)),
      (∑ α : (m : Fin (k + 1)) →
            Fin (r ⟨m.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ m.2) hk)⟩),
        if (α 0).1 = 0 ∧ (α (Fin.last k)).1 = β.1 then
          ∏ p : Fin k, T.cores ⟨p.1, Nat.lt_of_lt_of_le p.2 hk⟩
            (α p.castSucc) (i ⟨p.1, Nat.lt_of_lt_of_le p.2 hk⟩) (α p.succ)
        else 0) = T.prefixMat k hk i ⟨0, NeZero.pos (r 0)⟩ β := by
    intro k hk; induction k with
    | zero =>
      intro β; rw [TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_apply]
      let α₀ : (m : Fin 1) →
          Fin (r ⟨m.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ m.2) hk)⟩) :=
        fun m ↦ ⟨0, by
          have hm0 : (⟨m.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ m.2) hk)⟩ :
              Fin (d + 1)) = 0 := Fin.ext (Nat.lt_one_iff.mp m.2)
          rw [hm0]; exact NeZero.pos (r 0)⟩
      rw [Finset.sum_eq_single α₀]
      · rw [Finset.univ_eq_empty, Finset.prod_empty]
        change (if (0 : ℕ) = 0 ∧ 0 = β.1 then (1 : R) else 0) = _
        by_cases hβ : β.1 = 0
        · have heq : (⟨0, NeZero.pos (r 0)⟩ : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) = β :=
            Fin.ext hβ.symm
          rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]; simp [hβ]
        · have hne : (⟨0, NeZero.pos (r 0)⟩ : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) ≠ β :=
            fun h ↦ hβ (congrArg Fin.val h).symm
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]; simp [Ne.symm hβ]
      · intro α _ hne
        refine ite_eq_right_iff.mpr fun ⟨h0, _⟩ ↦ False.elim (hne (funext fun m ↦ ?_))
        fin_cases m; exact Fin.ext h0
      · exact fun h ↦ absurd (Finset.mem_univ α₀) h
    | succ k ih =>
      intro β; rw [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply]
      let s : Fin (k + 2) → ℕ :=
        fun m ↦ r ⟨m.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ m.2) hk)⟩
      rw [← Equiv.sum_comp (snocBondEquiv s), Fintype.sum_prod_type]
      have hlast : ∀ (α' : (m : Fin (k + 1)) → Fin (s m.castSucc)) (b : Fin (s (Fin.last (k + 1)))),
          (snocBondEquiv s (α', b) (Fin.last (k + 1))).1 = b.1 := fun α' b ↦ by
        dsimp [snocBondEquiv]; rw [dite_eq_right (Nat.lt_irrefl (k + 1))]
      have hcast : ∀ (α' : (m : Fin (k + 1)) → Fin (s m.castSucc)) (b : Fin (s (Fin.last (k + 1))))
          (m : Fin (k + 1)), (snocBondEquiv s (α', b) m.castSucc).1 = (α' m).1 := fun α' b m ↦ by
        dsimp [snocBondEquiv]; rw [dite_eq_left m.2]
      have hcollapse : ∀ α' : (m : Fin (k + 1)) → Fin (s m.castSucc),
          (∑ b : Fin (s (Fin.last (k + 1))),
            if (snocBondEquiv s (α', b) 0).1 = 0 ∧
                (snocBondEquiv s (α', b) (Fin.last (k + 1))).1 = β.1 then
              ∏ p : Fin (k + 1), T.cores ⟨p.1, Nat.lt_of_lt_of_le p.2 hk⟩
                (snocBondEquiv s (α', b) p.castSucc) (i ⟨p.1, Nat.lt_of_lt_of_le p.2 hk⟩)
                (snocBondEquiv s (α', b) p.succ) else 0) =
          ∑ γ : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
            (if (α' 0).1 = 0 ∧ (α' (Fin.last k)).1 = γ.1 then
              ∏ p : Fin k, T.cores ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.le_of_succ_le hk)⟩
                (α' p.castSucc) (i ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.le_of_succ_le hk)⟩)
                (α' p.succ) else 0) * T.cores ⟨k, hk⟩ γ (i ⟨k, hk⟩) β := fun α' ↦ by
        let γ₀ : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) :=
          ⟨(α' (Fin.last k)).1, (α' (Fin.last k)).2⟩
        let β' : Fin (s (Fin.last (k + 1))) := ⟨β.1, by simp [s]⟩
        simp_rw [hlast, show ∀ b, (snocBondEquiv s (α', b) 0).1 = (α' 0).1 from
          fun b ↦ hcast α' b 0]
        rw [Finset.sum_eq_single β' (fun b _ hb ↦ by
              simp [show b.1 ≠ β.1 from fun h ↦ hb (Fin.ext h)])
            (fun h ↦ absurd (Finset.mem_univ β') h),
          Finset.sum_eq_single γ₀ (fun γ _ hγ ↦ by
              simp [show (α' (Fin.last k)).1 ≠ γ.1 from fun h ↦ hγ (Fin.ext h.symm)])
            (fun h ↦ absurd (Finset.mem_univ γ₀) h)]
        simp only [β', γ₀, and_true]
        split_ifs with h0
        · rw [Fin.prod_univ_castSucc]; congr 1
          · refine Finset.prod_congr rfl fun p _ ↦ cores_eq_of_val T rfl ?_ rfl ?_
            · exact hcast α' β' p.castSucc
            · change (snocBondEquiv s (α', β') p.succ.castSucc).1 = (α' p.succ).1
              exact hcast α' β' p.succ
          · refine cores_eq_of_val T (Fin.val_last k) ?_ ?_ ?_
            · exact hcast α' β' (Fin.last k)
            · simp [Fin.val_last]
            · change (snocBondEquiv s (α', β') (Fin.last (k + 1))).1 = β.1
              exact hlast α' β'
        · simp
      simp_rw [hcollapse]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [TensorTrain.TTDecomposition.slice_apply, ← Finset.sum_mul]
      congr 1; exact ih (Nat.le_of_succ_le hk) γ
  rw [ttIndexSum_def, Finset.sum_filter, TensorTrain.TTDecomposition.eval_def]
  refine (Finset.sum_congr rfl fun α _ ↦ ?_).trans
    (hpref d le_rfl ⟨0, NeZero.pos (r (Fin.last d))⟩)
  have h0 : (α 0 = ⟨0, NeZero.pos (r 0)⟩) ↔ (α 0).1 = 0 := Fin.ext_iff
  have hl : (α (Fin.last d) = ⟨0, NeZero.pos (r (Fin.last d))⟩) ↔
      (α (Fin.last d)).1 = (⟨0, NeZero.pos (r (Fin.last d))⟩ : Fin (r (Fin.last d))).1 :=
    Fin.ext_iff
  simp only [h0, hl]
/-- Equivalence of the additive error representation in index-sum and slice-chain forms. -/
theorem ttIndexSum_add_err_eq_ttApproxRep [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n r R) (err : ((p : Fin d) → Fin (n p)) → R)
    (i : (p : Fin d) → Fin (n p)) : ttIndexSum T i + err i = ttApproxRep T err i := by
  rw [ttIndexSum_eq_eval, ttApproxRep_apply]

end ApproxAndContraction

section StorageComplexity

/-- Bond-rank assignment with `1` at boundaries `0`, `d` and uniform rank `rInt` in the interior. -/
def uniformInteriorRanks (d rInt : ℕ) : Fin (d + 1) → ℕ :=
  fun k ↦ if k.1 = 0 ∨ k.1 = d then 1 else rInt
/-- Definitional expansion of `uniformInteriorRanks`. -/
theorem uniformInteriorRanks_def (d rInt : ℕ) (k : Fin (d + 1)) :
    uniformInteriorRanks d rInt k = if k.1 = 0 ∨ k.1 = d then 1 else rInt := by rfl
/-- Left boundary rank of `uniformInteriorRanks` equals `1`. -/
@[simp, grind =] theorem uniformInteriorRanks_zero (d rInt : ℕ) :
    uniformInteriorRanks d rInt 0 = 1 := by simp [uniformInteriorRanks]
/-- Right boundary rank of `uniformInteriorRanks` equals `1`. -/
@[simp, grind =] theorem uniformInteriorRanks_last (d rInt : ℕ) :
    uniformInteriorRanks d rInt (Fin.last d) = 1 := by simp [uniformInteriorRanks]
/-- Interior bond rank of `uniformInteriorRanks` equals `rInt` for `0 < k < d`. -/
theorem uniformInteriorRanks_interior {d rInt : ℕ} {k : Fin (d + 1)}
    (hk0 : k.1 ≠ 0) (hkd : k.1 ≠ d) : uniformInteriorRanks d rInt k = rInt := by
  simp [uniformInteriorRanks, hk0, hkd]
/-- Exact linear-in-`d` parameter count `2 * n * rInt + (d - 2) * n * rInt ^ 2` for `2 ≤ d`. -/
theorem storageCount_uniformInteriorRanks {d : ℕ} (hd : 2 ≤ d) (n rInt : ℕ) :
    TensorTrain.storageCount d (fun _ ↦ n) (uniformInteriorRanks d rInt) =
      2 * n * rInt + (d - 2) * n * rInt ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, (Nat.sub_add_cancel hd).symm⟩
  rw [TensorTrain.storageCount_def, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hfirst : uniformInteriorRanks (m + 2) rInt (0 : Fin (m + 2)).castSucc * n *
      uniformInteriorRanks (m + 2) rInt (0 : Fin (m + 2)).succ = n * rInt := by
    rw [show uniformInteriorRanks (m + 2) rInt (0 : Fin (m + 2)).castSucc = 1 by
        simp [uniformInteriorRanks],
      uniformInteriorRanks_interior (by simp) (by simp), one_mul]
  have hlast : uniformInteriorRanks (m + 2) rInt (Fin.last m).succ.castSucc * n *
      uniformInteriorRanks (m + 2) rInt (Fin.last m).succ.succ = n * rInt := by
    rw [uniformInteriorRanks_interior (by simp) (by simp),
      show uniformInteriorRanks (m + 2) rInt (Fin.last m).succ.succ = 1 by
        simp [uniformInteriorRanks], mul_one, mul_comm]
  have hmid : ∀ j : Fin m,
      uniformInteriorRanks (m + 2) rInt j.castSucc.succ.castSucc * n *
        uniformInteriorRanks (m + 2) rInt j.castSucc.succ.succ = n * rInt ^ 2 := fun j ↦ by
    rw [uniformInteriorRanks_interior (by simp) (by simp; omega),
      uniformInteriorRanks_interior (by simp) (by simp; omega)]; ring
  simp_rw [hfirst, hlast, hmid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.add_sub_cancel]
  ring
/-- Upper bound `storageCount d n r ≤ 2 * N * rInt + (d - 2) * N * rInt ^ 2` for `2 ≤ d`. -/
theorem storageCount_le_linear_in_dim {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {N rInt : ℕ} (hn : ∀ p : Fin d, n p ≤ N) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hr : ∀ k : Fin (d + 1), r k ≤ rInt) :
    TensorTrain.storageCount d n r ≤ 2 * N * rInt + (d - 2) * N * rInt ^ 2 := by
  have hr_unif : ∀ k : Fin (d + 1), r k ≤ uniformInteriorRanks d rInt k := fun k ↦ by
    rw [uniformInteriorRanks_def]
    split_ifs with hk
    · rcases hk with hk0 | hkd
      · have hk' : k = 0 := Fin.ext hk0; rw [hk', hr0]
      · have hk' : k = Fin.last d := Fin.ext hkd; rw [hk', hrd]
    · exact hr k
  calc TensorTrain.storageCount d n r
      ≤ TensorTrain.storageCount d (fun _ ↦ N) (uniformInteriorRanks d rInt) := by
        rw [TensorTrain.storageCount_def, TensorTrain.storageCount_def]
        exact Finset.sum_le_sum fun p _ ↦
          Nat.mul_le_mul (Nat.mul_le_mul (hr_unif p.castSucc) (hn p)) (hr_unif p.succ)
    _ = 2 * N * rInt + (d - 2) * N * rInt ^ 2 := storageCount_uniformInteriorRanks hd N rInt

end StorageComplexity

section TwoDimAndHadamard

scoped instance instNeZeroVec3Zero (r : ℕ) : NeZero (![1, r, 1] 0) := ⟨Nat.one_ne_zero⟩
scoped instance instNeZeroVec3Last (r : ℕ) : NeZero (![1, r, 1] (Fin.last 2)) := ⟨Nat.one_ne_zero⟩

section TwoDimBridge
variable {n₁ n₂ r₁ : ℕ} {r r₂ : Fin 3 → ℕ} {R : Type*}
/-- Dependent two-mode multi-index `(p : Fin 2) → Fin (![n₁, n₂] p)` built from `(i, j)`. -/
def idx2D (i : Fin n₁) (j : Fin n₂) : (p : Fin 2) → Fin (![n₁, n₂] p) :=
  Fin.cases i (Fin.cases j finZeroElim)
/-- Definitional expansion of `idx2D`. -/
theorem idx2D_def (i : Fin n₁) (j : Fin n₂) :
    idx2D i j = Fin.cases i (Fin.cases j finZeroElim) := by rfl
/-- Mode-`0` coordinate of `idx2D i j`. -/
@[simp, grind =] theorem idx2D_zero (i : Fin n₁) (j : Fin n₂) : idx2D i j 0 = i := by rfl
/-- Mode-`1` coordinate of `idx2D i j`. -/
@[simp, grind =] theorem idx2D_one (i : Fin n₁) (j : Fin n₂) : idx2D i j 1 = j := by rfl
/-- Every two-mode index equals `idx2D (idx 0) (idx 1)`. -/
theorem eq_idx2D (idx : (p : Fin 2) → Fin (![n₁, n₂] p)) :
    idx = idx2D (idx 0) (idx 1) := by funext p; fin_cases p <;> rfl
/-- Two-mode TT decomposition of bond rank `r₁` built from core matrices `G₁` and `G₂`. -/
def tt2DOfMatrices (G₁ : Matrix (Fin n₁) (Fin r₁) R) (G₂ : Matrix (Fin r₁) (Fin n₂) R) :
    TensorTrain.TTDecomposition 2 ![n₁, n₂] ![1, r₁, 1] R where
  cores := Fin.cases (fun _ s β ↦ G₁ s β) (Fin.cases (fun α s _ ↦ G₂ α s) finZeroElim)
/-- Definitional expansion of `tt2DOfMatrices`. -/
theorem tt2DOfMatrices_def (G₁ : Matrix (Fin n₁) (Fin r₁) R) (G₂ : Matrix (Fin r₁) (Fin n₂) R) :
    tt2DOfMatrices G₁ G₂ =
      { cores := Fin.cases (fun _ s β ↦ G₁ s β) (Fin.cases (fun α s _ ↦ G₂ α s) finZeroElim) } := by
  rfl
/-- Core `0` entries of `tt2DOfMatrices G₁ G₂`. -/
@[simp, grind =] theorem cores_tt2DOfMatrices_zero (G₁ : Matrix (Fin n₁) (Fin r₁) R)
    (G₂ : Matrix (Fin r₁) (Fin n₂) R) (α : Fin 1) (i : Fin n₁) (β : Fin r₁) :
    (tt2DOfMatrices G₁ G₂).cores 0 α i β = G₁ i β := by rfl
/-- Core `1` entries of `tt2DOfMatrices G₁ G₂`. -/
@[simp, grind =] theorem cores_tt2DOfMatrices_one (G₁ : Matrix (Fin n₁) (Fin r₁) R)
    (G₂ : Matrix (Fin r₁) (Fin n₂) R) (α : Fin r₁) (j : Fin n₂) (β : Fin 1) :
    (tt2DOfMatrices G₁ G₂).cores 1 α j β = G₂ α j := by rfl
/-- Extracts the `n₁ × n₂` matrix evaluated by a two-mode tensor-train decomposition `T`. -/
def tt2DToMatrix [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![n₁, n₂] r R) : Matrix (Fin n₁) (Fin n₂) R :=
  Matrix.of fun i j ↦ T.eval (idx2D i j)
/-- Definitional expansion of `tt2DToMatrix`. -/
theorem tt2DToMatrix_def [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![n₁, n₂] r R) :
    tt2DToMatrix T = Matrix.of fun i j ↦ T.eval (idx2D i j) := by rfl
/-- Entrywise evaluation of `tt2DToMatrix T`. -/
@[simp, grind =] theorem tt2DToMatrix_apply [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![n₁, n₂] r R) (i : Fin n₁) (j : Fin n₂) :
    tt2DToMatrix T i j = T.eval (idx2D i j) := by rfl
/-- Two 2D TT decompositions induce equal matrices iff their `.eval` tensors coincide. -/
theorem tt2DToMatrix_inj [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last 2))]
    (T₁ : TensorTrain.TTDecomposition 2 ![n₁, n₂] r R)
    (T₂ : TensorTrain.TTDecomposition 2 ![n₁, n₂] r₂ R) :
    tt2DToMatrix T₁ = tt2DToMatrix T₂ ↔ T₁.eval = T₂.eval := by
  refine ⟨fun h ↦ funext fun idx ↦ ?_, fun h ↦ by ext i j; simp [h]⟩
  rw [eq_idx2D idx]; exact congr_fun (congr_fun h (idx 0)) (idx 1)
/-- Left `n₁ × r 1` matrix factor extracted from row `0` of core `0` of a 2D TT `T`. -/
def tt2DLeftFactor [NeZero (r 0)] (T : TensorTrain.TTDecomposition 2 ![n₁, n₂] r R) :
    Matrix (Fin n₁) (Fin (r 1)) R :=
  Matrix.of fun i α ↦ T.cores 0 ⟨0, NeZero.pos (r 0)⟩ i α
/-- Right `r 1 × n₂` matrix factor extracted from column `0` of core `1` of a 2D TT `T`. -/
def tt2DRightFactor [NeZero (r (Fin.last 2))] (T : TensorTrain.TTDecomposition 2 ![n₁, n₂] r R) :
    Matrix (Fin (r 1)) (Fin n₂) R :=
  Matrix.of fun α j ↦ T.cores 1 α j ⟨0, NeZero.pos (r (Fin.last 2))⟩
/-- Every 2D TT evaluation matrix factors as `tt2DLeftFactor T * tt2DRightFactor T`. -/
theorem tt2DToMatrix_eq_mul [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last 2))]
    (T : TensorTrain.TTDecomposition 2 ![n₁, n₂] r R) :
    tt2DToMatrix T = tt2DLeftFactor T * tt2DRightFactor T := by
  ext i j
  rw [tt2DToMatrix_apply, TensorTrain.TTDecomposition.eval_def,
    TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
    TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [TensorTrain.TTDecomposition.slice_apply, TensorTrain.TTDecomposition.slice_apply]; rfl
/-- Evaluating `tt2DOfMatrices G₁ G₂` at `idx2D i j` yields `(G₁ * G₂) i j`. -/
@[simp, grind =] theorem eval_tt2DOfMatrices [Semiring R] (G₁ : Matrix (Fin n₁) (Fin r₁) R)
    (G₂ : Matrix (Fin r₁) (Fin n₂) R) (i : Fin n₁) (j : Fin n₂) :
    (tt2DOfMatrices G₁ G₂).eval (idx2D i j) = (G₁ * G₂) i j := by
  have hL : tt2DLeftFactor (tt2DOfMatrices G₁ G₂) = G₁ := by ext; rfl
  have hR : tt2DRightFactor (tt2DOfMatrices G₁ G₂) = G₂ := by ext; rfl
  have h := congr_fun (congr_fun (tt2DToMatrix_eq_mul (tt2DOfMatrices G₁ G₂)) i) j
  rwa [tt2DToMatrix_apply, hL, hR] at h
/-- Extracting the matrix of `tt2DOfMatrices G₁ G₂` recovers `G₁ * G₂`. -/
@[simp, grind =] theorem tt2DToMatrix_tt2DOfMatrices [Semiring R] (G₁ : Matrix (Fin n₁) (Fin r₁) R)
    (G₂ : Matrix (Fin r₁) (Fin n₂) R) : tt2DToMatrix (tt2DOfMatrices G₁ G₂) = G₁ * G₂ := by
  ext i j; simp
/-- The matrix evaluated by any 2D TT `T` has matrix rank at most the interior bond rank `r 1`. -/
theorem rank_tt2DToMatrix_le [CommRing R] [StrongRankCondition R] [NeZero (r 0)]
    [NeZero (r (Fin.last 2))] (T : TensorTrain.TTDecomposition 2 ![n₁, n₂] r R) :
    (tt2DToMatrix T).rank ≤ r 1 := by
  rw [tt2DToMatrix_eq_mul]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin (r 1)))
/-- Every matrix product `G₁ * G₂` with inner dimension `r₁` admits bond ranks `![1, r₁, 1]`. -/
theorem admitsTTWithRanks_tt2DOfMatrices [Semiring R] (G₁ : Matrix (Fin n₁) (Fin r₁) R)
    (G₂ : Matrix (Fin r₁) (Fin n₂) R) :
    TensorTrain.AdmitsTTWithRanks ![1, r₁, 1]
      (fun idx : (p : Fin 2) → Fin (![n₁, n₂] p) ↦ (G₁ * G₂) (idx 0) (idx 1)) := by
  rw [TensorTrain.admitsTTWithRanks_iff_eval]
  refine ⟨rfl, rfl, tt2DOfMatrices G₁ G₂, funext fun idx ↦ ?_⟩
  conv_lhs => rw [eq_idx2D idx]
  exact eval_tt2DOfMatrices G₁ G₂ (idx 0) (idx 1)

end TwoDimBridge

section MultiModeOps
variable {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*}
/-- All-ones tensor-train decomposition of bond rank `1` across `d` modes. -/
def ttOnes [One R] : TensorTrain.TTDecomposition d n (fun _ ↦ 1) R :=
  TensorTrain.TTDecomposition.ofOuterProd fun _ _ ↦ 1
/-- Definitional expansion of `ttOnes`. -/
theorem ttOnes_def [One R] :
    ttOnes (d := d) (n := n) (R := R) =
      TensorTrain.TTDecomposition.ofOuterProd fun _ _ ↦ 1 := by rfl
/-- Evaluating `ttOnes` produces the constant `1` array `fun _ ↦ 1`. -/
@[simp, grind =] theorem eval_ttOnes [CommSemiring R] :
    (ttOnes (d := d) (n := n) (R := R)).eval = fun _ ↦ 1 := by
  rw [ttOnes_def, TensorTrain.TTDecomposition.eval_ofOuterProd]
  ext i; simp [Matrix.outerProd_apply]
/-- Constant-`c` tensor-train decomposition of bond rank `1` (for `0 < d`). -/
def ttConst [Mul R] [One R] (c : R) : TensorTrain.TTDecomposition d n (fun _ ↦ 1) R :=
  (ttOnes (d := d) (n := n) (R := R)).smul c
/-- Definitional expansion of `ttConst`. -/
theorem ttConst_def [Mul R] [One R] (c : R) :
    ttConst (d := d) (n := n) c = (ttOnes (d := d) (n := n) (R := R)).smul c := by rfl
/-- Evaluating `ttConst c` for `0 < d` yields the constant array `fun _ ↦ c`. -/
@[simp, grind =] theorem eval_ttConst [CommSemiring R] (c : R) (hd : 0 < d) :
    (ttConst (d := d) (n := n) c).eval = fun _ ↦ c := by
  rw [ttConst_def, TensorTrain.TTDecomposition.eval_smul c _ hd, eval_ttOnes]; ext _; simp
/-- Every constant array `fun _ ↦ c` (`0 < d`) admits a TT representation of bond rank `1`. -/
theorem admitsTTWithRanks_ttConst [CommSemiring R] (c : R) (hd : 0 < d) :
    TensorTrain.AdmitsTTWithRanks (fun _ ↦ 1) (fun (_ : (p : Fin d) → Fin (n p)) ↦ c) := by
  rw [TensorTrain.admitsTTWithRanks_iff_eval]; exact ⟨rfl, rfl, ttConst c, eval_ttConst c hd⟩
/-- Entrywise (Hadamard) product of two TT decompositions with bond ranks `fun k ↦ r₁ k * r₂ k`. -/
def ttHadamard [Mul R] (T₁ : TensorTrain.TTDecomposition d n r₁ R)
    (T₂ : TensorTrain.TTDecomposition d n r₂ R) :
    TensorTrain.TTDecomposition d n (fun k ↦ r₁ k * r₂ k) R where
  cores p α s β :=
    T₁.cores p (finProdFinEquiv.symm α).1 s (finProdFinEquiv.symm β).1 *
      T₂.cores p (finProdFinEquiv.symm α).2 s (finProdFinEquiv.symm β).2
/-- Definitional expansion of `ttHadamard`. -/
theorem ttHadamard_def [Mul R] (T₁ : TensorTrain.TTDecomposition d n r₁ R)
    (T₂ : TensorTrain.TTDecomposition d n r₂ R) :
    ttHadamard T₁ T₂ =
      { cores := fun p α s β ↦
          T₁.cores p (finProdFinEquiv.symm α).1 s (finProdFinEquiv.symm β).1 *
            T₂.cores p (finProdFinEquiv.symm α).2 s (finProdFinEquiv.symm β).2 } := by rfl
/-- Core entries of `ttHadamard T₁ T₂` at product bond indices. -/
@[simp, grind =] theorem cores_ttHadamard [Mul R] (T₁ : TensorTrain.TTDecomposition d n r₁ R)
    (T₂ : TensorTrain.TTDecomposition d n r₂ R) (p : Fin d)
    (α₁ : Fin (r₁ p.castSucc)) (α₂ : Fin (r₂ p.castSucc)) (s : Fin (n p))
    (β₁ : Fin (r₁ p.succ)) (β₂ : Fin (r₂ p.succ)) :
    (ttHadamard T₁ T₂).cores p (finProdFinEquiv (α₁, α₂)) s (finProdFinEquiv (β₁, β₂)) =
      T₁.cores p α₁ s β₁ * T₂.cores p α₂ s β₂ := by
  rw [ttHadamard_def]; dsimp only
  rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]
/-- Evaluating `ttHadamard T₁ T₂` produces the pointwise product `T₁.eval * T₂.eval`. -/
@[simp, grind =] theorem eval_ttHadamard [CommSemiring R] [NeZero (r₁ 0)]
    [NeZero (r₁ (Fin.last d))] [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    (T₁ : TensorTrain.TTDecomposition d n r₁ R) (T₂ : TensorTrain.TTDecomposition d n r₂ R) :
    (ttHadamard T₁ T₂).eval = T₁.eval * T₂.eval := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ d) (i : (p : Fin d) → Fin (n p))
      (α₁ : Fin (r₁ ⟨0, Nat.zero_lt_succ d⟩)) (α₂ : Fin (r₂ ⟨0, Nat.zero_lt_succ d⟩))
      (β₁ : Fin (r₁ ⟨k, Nat.lt_succ_of_le hk⟩)) (β₂ : Fin (r₂ ⟨k, Nat.lt_succ_of_le hk⟩)),
      (ttHadamard T₁ T₂).prefixMat k hk i
        (finProdFinEquiv (α₁, α₂)) (finProdFinEquiv (β₁, β₂)) =
        T₁.prefixMat k hk i α₁ β₁ * T₂.prefixMat k hk i α₂ β₂ := by
    intro k hk i α₁ α₂; induction k with
    | zero =>
      intro β₁ β₂
      simp only [TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_apply,
        finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
      by_cases h1 : α₁ = β₁ <;> by_cases h2 : α₂ = β₂
      · simp only [h1, h2, and_self, ite_true, mul_one]
      · simp only [h1, h2, and_false, ite_true, ite_false, mul_zero]
      · simp only [h1, h2, false_and, ite_false, ite_true, zero_mul]
      · simp only [h1, h2, and_self, ite_false, mul_zero]
    | succ k ih =>
      intro β₁ β₂
      rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
        TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply, Matrix.mul_apply,
        Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦ ?_
      rw [ih (Nat.le_of_succ_le hk) γ₁ γ₂, TensorTrain.TTDecomposition.slice_apply,
        cores_ttHadamard, TensorTrain.TTDecomposition.slice_apply,
        TensorTrain.TTDecomposition.slice_apply, mul_mul_mul_comm]
  ext i
  rw [Pi.mul_apply, TensorTrain.TTDecomposition.eval_def, TensorTrain.TTDecomposition.eval_def,
    TensorTrain.TTDecomposition.eval_def]
  have hz0 : (⟨0, NeZero.pos ((fun k ↦ r₁ k * r₂ k) 0)⟩ :
      Fin (r₁ ⟨0, Nat.zero_lt_succ d⟩ * r₂ ⟨0, Nat.zero_lt_succ d⟩)) =
      finProdFinEquiv (⟨0, NeZero.pos (r₁ 0)⟩, ⟨0, NeZero.pos (r₂ 0)⟩) := by
    ext; simp [finProdFinEquiv]
  have hzd : (⟨0, NeZero.pos ((fun k ↦ r₁ k * r₂ k) (Fin.last d))⟩ :
      Fin (r₁ ⟨d, Nat.lt_succ_self d⟩ * r₂ ⟨d, Nat.lt_succ_self d⟩)) =
      finProdFinEquiv (⟨0, NeZero.pos (r₁ (Fin.last d))⟩, ⟨0, NeZero.pos (r₂ (Fin.last d))⟩) := by
    ext; simp [finProdFinEquiv]
  exact (congr_arg₂ ((ttHadamard T₁ T₂).prefixMat d le_rfl i) hz0 hzd).trans
    (hpref d le_rfl i _ _ _ _)
/-- Pointwise evaluation of `ttHadamard T₁ T₂` at multi-index `i`. -/
theorem eval_ttHadamard_apply [CommSemiring R] [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))]
    [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    (T₁ : TensorTrain.TTDecomposition d n r₁ R) (T₂ : TensorTrain.TTDecomposition d n r₂ R)
    (i : (p : Fin d) → Fin (n p)) : (ttHadamard T₁ T₂).eval i = T₁.eval i * T₂.eval i :=
  congr_fun (eval_ttHadamard T₁ T₂) i
/-- Closure of `TensorTrain.AdmitsTTWithRanks` under pointwise Hadamard multiplication. -/
theorem admitsTTWithRanks_ttHadamard [CommSemiring R] {X₁ X₂ : ((p : Fin d) → Fin (n p)) → R}
    (hX₁ : TensorTrain.AdmitsTTWithRanks r₁ X₁) (hX₂ : TensorTrain.AdmitsTTWithRanks r₂ X₂) :
    TensorTrain.AdmitsTTWithRanks (fun k ↦ r₁ k * r₂ k) (X₁ * X₂) := by
  obtain ⟨hr10, hr1d, T₁, hT₁⟩ := (TensorTrain.admitsTTWithRanks_def r₁ X₁).mp hX₁
  obtain ⟨hr20, hr2d, T₂, hT₂⟩ := (TensorTrain.admitsTTWithRanks_def r₂ X₂).mp hX₂
  have : NeZero (r₁ 0) := ⟨by omega⟩; have : NeZero (r₁ (Fin.last d)) := ⟨by omega⟩
  have : NeZero (r₂ 0) := ⟨by omega⟩; have : NeZero (r₂ (Fin.last d)) := ⟨by omega⟩
  have hTe₁ : T₁.eval = X₁ :=
    funext fun i ↦ (TensorTrain.TTDecomposition.eval_def T₁ i).trans (hT₁ i)
  have hTe₂ : T₂.eval = X₂ :=
    funext fun i ↦ (TensorTrain.TTDecomposition.eval_def T₂ i).trans (hT₂ i)
  rw [TensorTrain.admitsTTWithRanks_iff_eval]
  exact ⟨by simp [hr10, hr20], by simp [hr1d, hr2d], ttHadamard T₁ T₂,
    by rw [eval_ttHadamard, hTe₁, hTe₂]⟩

end MultiModeOps
end TwoDimAndHadamard

/-! ### 2. 2D TT rounding via RQ orthogonalization and truncated SVD -/

section RQAndRounding

private def revTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ M j.rev i.rev
private lemma revTranspose_involutive {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    revTranspose (revTranspose M) = M := by ext; simp [revTranspose]
private lemma revTranspose_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) :
    revTranspose (A * B) = revTranspose B * revTranspose A := by
  ext i j
  rw [revTranspose, Matrix.of_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma revTranspose_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    revTranspose Mᵀ = (revTranspose M)ᵀ := by ext; rfl
private lemma revTranspose_one {n : ℕ} : revTranspose (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j; simp [revTranspose, Matrix.one_apply, Fin.rev_inj, eq_comm]
/-- **Full rectangular RQ factorization**: every `G₂ : Matrix (Fin r₁) (Fin n₂) ℝ` factors as
`G₂ = R * Q` with `Q ∈ Matrix.unitaryGroup (Fin n₂) ℝ` and upper-right trapezoidal `R`. -/
theorem exists_rq_factorization {r₁ n₂ : ℕ} (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) :
    ∃ (R : Matrix (Fin r₁) (Fin n₂) ℝ) (Q : Matrix (Fin n₂) (Fin n₂) ℝ),
      Q ∈ Matrix.unitaryGroup (Fin n₂) ℝ ∧ Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
      (∀ (i : Fin r₁) (j : Fin n₂), j.1 + r₁ < i.1 + n₂ → R i j = 0) ∧
      G₂ = R * Q := by
  obtain ⟨Q₀, hQ₀, R₀, hR₀_trap, -, hB⟩ := Matrix.exists_qr_factorization (revTranspose G₂)
  have hQ₀_left : Q₀ᵀ * Q₀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ₀
  have hQ₀_right : Q₀ * Q₀ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ₀
  have hQ_right : revTranspose Q₀ * (revTranspose Q₀)ᵀ = 1 := by
    rw [← revTranspose_transpose, ← revTranspose_mul, hQ₀_left, revTranspose_one]
  have hQ_left : (revTranspose Q₀)ᵀ * revTranspose Q₀ = 1 := by
    rw [← revTranspose_transpose, ← revTranspose_mul, hQ₀_right, revTranspose_one]
  have hQ_unit : revTranspose Q₀ ∈ Matrix.unitaryGroup (Fin n₂) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hQ_left
  refine ⟨revTranspose R₀, revTranspose Q₀, hQ_unit, hQ_right, hQ_left, fun i j hij ↦ ?_, ?_⟩
  · exact (Matrix.isUpperTrapezoidal_iff.mp hR₀_trap) j.rev i.rev (by simp [Fin.val_rev]; omega)
  · calc G₂ = revTranspose (revTranspose G₂) := (revTranspose_involutive G₂).symm
      _ = revTranspose R₀ * revTranspose Q₀ := by rw [hB, revTranspose_mul]
/-- **Thin RQ factorization**: when `r₁ ≤ n₂`, every `G₂` factors as `R_thin * Q_thin` with
`R_thin` upper triangular (`0 ≤ R_thin i i`) and `Q_thin * Q_thinᵀ = 1`. -/
theorem exists_thin_rq_factorization {r₁ n₂ : ℕ} (hr : r₁ ≤ n₂)
    (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) :
    ∃ (R_thin : Matrix (Fin r₁) (Fin r₁) ℝ) (Q_thin : Matrix (Fin r₁) (Fin n₂) ℝ),
      R_thin.IsUpperTriangular ∧ (∀ i : Fin r₁, 0 ≤ R_thin i i) ∧
      Q_thin * Q_thinᵀ = 1 ∧ G₂ = R_thin * Q_thin := by
  obtain ⟨Q₁, R₁, hQ₁, hR₁_tri, hR₁_diag, hB, -⟩ :=
    Matrix.exists_thin_qr_factorization hr (revTranspose G₂)
  have hQ₁_orth : Q₁ᵀ * Q₁ = 1 := by simpa using Matrix.isUnitaryCols_iff.mp hQ₁
  refine ⟨revTranspose R₁, revTranspose Q₁, fun i j hij ↦ hR₁_tri (Fin.rev_lt_rev.mpr hij),
    fun i ↦ hR₁_diag i.rev, ?_, ?_⟩
  · rw [← revTranspose_transpose, ← revTranspose_mul, hQ₁_orth, revTranspose_one]
  · calc G₂ = revTranspose (revTranspose G₂) := (revTranspose_involutive G₂).symm
      _ = revTranspose R₁ * revTranspose Q₁ := by rw [hB, revTranspose_mul]
/-- Chosen upper-trapezoidal factor `R` in `G₂ = rqFactorR G₂ * rqFactorQ G₂`. -/
noncomputable def rqFactorR {r₁ n₂ : ℕ} (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) :
    Matrix (Fin r₁) (Fin n₂) ℝ := Classical.choose (exists_rq_factorization G₂)
/-- Chosen orthogonal factor `Q ∈ unitaryGroup (Fin n₂) ℝ` in `G₂ = rqFactorR G₂ * rqFactorQ G₂`. -/
noncomputable def rqFactorQ {r₁ n₂ : ℕ} (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) :
    Matrix (Fin n₂) (Fin n₂) ℝ :=
  Classical.choose (Classical.choose_spec (exists_rq_factorization G₂))
/-- The chosen RQ factor `rqFactorQ G₂` belongs to `Matrix.unitaryGroup (Fin n₂) ℝ`. -/
theorem rqFactorQ_mem_unitaryGroup {r₁ n₂ : ℕ} (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) :
    rqFactorQ G₂ ∈ Matrix.unitaryGroup (Fin n₂) ℝ :=
  (Classical.choose_spec (Classical.choose_spec (exists_rq_factorization G₂))).1
/-- Exact RQ reconstruction identity `rqFactorR G₂ * rqFactorQ G₂ = G₂`. -/
@[simp, grind =] theorem rqFactorR_mul_rqFactorQ {r₁ n₂ : ℕ} (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) :
    rqFactorR G₂ * rqFactorQ G₂ = G₂ :=
  (Classical.choose_spec (Classical.choose_spec (exists_rq_factorization G₂))).2.2.2.2.symm
private lemma exists_mul_eq_of_rank_le {m n r : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (hr : S.rank ≤ r) :
    ∃ (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ), S = U * V := by
  let W := LinearMap.range S.mulVecLin
  have hfin : Module.finrank ℝ W ≤ r := hr
  let b := Module.finBasis ℝ W
  let U : Matrix (Fin m) (Fin r) ℝ :=
    Matrix.of fun i α ↦ if h : α.1 < Module.finrank ℝ W then (b ⟨α.1, h⟩ : Fin m → ℝ) i else 0
  let w : Fin n → W := fun j ↦ ⟨S.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
  let V : Matrix (Fin r) (Fin n) ℝ :=
    Matrix.of fun α j ↦ if h : α.1 < Module.finrank ℝ W then b.repr (w j) ⟨α.1, h⟩ else 0
  refine ⟨U, V, ?_⟩
  ext i j
  have hcol : (w j : Fin m → ℝ) i = S i j := by
    change (S.mulVec (Pi.single j 1)) i = S i j; simp [Matrix.mulVec_single]
  have hrepr := congr_arg ((LinearMap.proj i).comp W.subtype) (b.sum_repr (w j))
  simp only [map_sum, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply,
    map_smul, smul_eq_mul] at hrepr
  rw [← hcol, ← hrepr, Matrix.mul_apply]
  refine Finset.sum_bij_ne_zero (fun γ _ _ ↦ Fin.castLE hfin γ) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro _ _ _ _ _ _ h; exact Fin.castLE_injective hfin h
  · intro α _ hne
    have hlt : α.1 < Module.finrank ℝ W := by by_contra hge; exact hne (by simp [U, V, hge])
    have hne' : b.repr (w j) ⟨α.1, hlt⟩ * (b ⟨α.1, hlt⟩ : Fin m → ℝ) i ≠ 0 := by
      simpa [U, V, hlt, mul_comm] using hne
    exact ⟨⟨α.1, hlt⟩, Finset.mem_univ _, hne', by ext; rfl⟩
  · intro γ _ _; simp [U, V, γ.isLt, mul_comm]
private noncomputable def lowRankLeft {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (r : ℕ)
    (hr : S.rank ≤ r) : Matrix (Fin m) (Fin r) ℝ :=
  Classical.choose (exists_mul_eq_of_rank_le S hr)
private noncomputable def lowRankRight {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (r : ℕ)
    (hr : S.rank ≤ r) : Matrix (Fin r) (Fin n) ℝ :=
  Classical.choose (Classical.choose_spec (exists_mul_eq_of_rank_le S hr))
private lemma lowRankLeft_mul_lowRankRight {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (r : ℕ)
    (hr : S.rank ≤ r) : lowRankLeft S r hr * lowRankRight S r hr = S :=
  (Classical.choose_spec (Classical.choose_spec (exists_mul_eq_of_rank_le S hr))).symm

section TwoDimRounding
variable {n₁ n₂ r₁ : ℕ}
/-- Two-dimensional TT rounding at target bond rank `r'` via RQ orthogonalization of `G₂` and
rank-`r'` truncated SVD of `G₁ * rqFactorR G₂`. -/
noncomputable def ttRound2D (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ) (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ)
    (r' : ℕ) : TensorTrain.TTDecomposition 2 ![n₁, n₂] ![1, r', 1] ℝ :=
  let M := G₁ * rqFactorR G₂
  let hrank := M.rank_truncatedSVD_le r'
  tt2DOfMatrices (lowRankLeft (M.truncatedSVD r') r' hrank)
    (lowRankRight (M.truncatedSVD r') r' hrank * rqFactorQ G₂)
/-- Matrix evaluation of `ttRound2D G₁ G₂ r'` equals
`(G₁ * rqFactorR G₂).truncatedSVD r' * rqFactorQ G₂`. -/
@[simp, grind =] theorem tt2DToMatrix_ttRound2D (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ)
    (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) (r' : ℕ) :
    tt2DToMatrix (ttRound2D G₁ G₂ r') =
      (G₁ * rqFactorR G₂).truncatedSVD r' * rqFactorQ G₂ := by
  unfold ttRound2D
  rw [tt2DToMatrix_tt2DOfMatrices, ← Matrix.mul_assoc, lowRankLeft_mul_lowRankRight]
/-- `ttRound2D G₁ G₂ r'` has matrix rank at most `r'`. -/
theorem rank_tt2DToMatrix_ttRound2D_le (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ)
    (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) (r' : ℕ) :
    (tt2DToMatrix (ttRound2D G₁ G₂ r')).rank ≤ r' := rank_tt2DToMatrix_le (ttRound2D G₁ G₂ r')
/-- `ttRound2D G₁ G₂ r'` realizes `TensorTrain.AdmitsTTWithRanks ![1, r', 1]`. -/
theorem admitsTTWithRanks_ttRound2D (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ)
    (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) (r' : ℕ) :
    TensorTrain.AdmitsTTWithRanks ![1, r', 1] (ttRound2D G₁ G₂ r').eval := by
  rw [TensorTrain.admitsTTWithRanks_iff_eval]; exact ⟨rfl, rfl, ttRound2D G₁ G₂ r', rfl⟩
open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_unitary_sq {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    ‖D * Q‖ ^ 2 = ‖D‖ ^ 2 := by
  have hQ_right : Q * Qᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have hmul : (D * Q)ᴴ * (D * Q) = Qᴴ * (Dᴴ * D) * Q := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, hQ_right, Matrix.one_mul]
/-- Right multiplication by `rqFactorQ G₂` preserves singular values of `G₁ * rqFactorR G₂`. -/
theorem singularValues_mul_rqFactorR_eq (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ)
    (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) :
    (Matrix.toEuclideanLin (G₁ * rqFactorR G₂)).singularValues =
      (Matrix.toEuclideanLin (G₁ * G₂)).singularValues := by
  have hfac : G₁ * G₂ = (G₁ * rqFactorR G₂) * rqFactorQ G₂ := by
    rw [Matrix.mul_assoc, rqFactorR_mul_rqFactorQ]
  rw [hfac]
  exact (Matrix.singularValues_toEuclideanLin_mul_unitary (G₁ * rqFactorR G₂)
    ⟨rqFactorQ G₂, rqFactorQ_mem_unitaryGroup G₂⟩).symm
open scoped Matrix.Norms.Frobenius in
/-- **Exact Frobenius singular-value tail error for `ttRound2D`**. -/
theorem frobenius_norm_sub_ttRound2D_sq (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ)
    (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) (r' : ℕ) :
    ‖G₁ * G₂ - tt2DToMatrix (ttRound2D G₁ G₂ r')‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card (Fin n₂)) (Fintype.card (Fin n₁))) ↦ r' ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin (G₁ * G₂)).singularValues j) ^ 2 := by
  have hsub : G₁ * G₂ - tt2DToMatrix (ttRound2D G₁ G₂ r') =
      (G₁ * rqFactorR G₂ - (G₁ * rqFactorR G₂).truncatedSVD r') * rqFactorQ G₂ := by
    rw [tt2DToMatrix_ttRound2D, Matrix.sub_mul, Matrix.mul_assoc, rqFactorR_mul_rqFactorQ]
  rw [hsub, frobenius_norm_mul_unitary_sq _ (rqFactorQ_mem_unitaryGroup G₂),
    Matrix.frobenius_norm_sub_truncatedSVD_sq, singularValues_mul_rqFactorR_eq]
open scoped Matrix.Norms.Frobenius in
/-- **Mirsky–Eckart–Young Frobenius optimality of `ttRound2D`** over all matrices of rank `≤ r'`. -/
theorem frobenius_norm_sub_ttRound2D_le_of_rank_le (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ)
    (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) {r' : ℕ} {B : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hB : B.rank ≤ r') : ‖G₁ * G₂ - tt2DToMatrix (ttRound2D G₁ G₂ r')‖ ≤ ‖G₁ * G₂ - B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_ttRound2D_sq]
  exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le (G₁ * G₂) hB
open scoped Matrix.Norms.Frobenius in
/-- **Optimality of `ttRound2D` over all 2D tensor trains of bond rank `≤ r'`**. -/
theorem frobenius_norm_sub_ttRound2D_le_tt2D {r' : ℕ} {rCand : Fin 3 → ℕ}
    [NeZero (rCand 0)] [NeZero (rCand (Fin.last 2))]
    (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ) (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ)
    (T' : TensorTrain.TTDecomposition 2 ![n₁, n₂] rCand ℝ) (hr' : rCand 1 ≤ r') :
    ‖G₁ * G₂ - tt2DToMatrix (ttRound2D G₁ G₂ r')‖ ≤ ‖G₁ * G₂ - tt2DToMatrix T'‖ :=
  frobenius_norm_sub_ttRound2D_le_of_rank_le G₁ G₂ ((rank_tt2DToMatrix_le T').trans hr')
/-- When `r₁ ≤ r'`, the singular-value tail vanishes so `ttRound2D G₁ G₂ r'` is exact. -/
theorem tt2DToMatrix_ttRound2D_of_le {r' : ℕ} (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ)
    (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) (hr : r₁ ≤ r') :
    tt2DToMatrix (ttRound2D G₁ G₂ r') = G₁ * G₂ := by
  open scoped Matrix.Norms.Frobenius in
  have hrank : (G₁ * G₂).rank ≤ r' :=
    (Matrix.rank_mul_le_left G₁ G₂).trans
      (((Matrix.rank_le_card_width G₁).trans_eq (Fintype.card_fin r₁)).trans hr)
  have htail : ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin n₂)) (Fintype.card (Fin n₁))) ↦ r' ≤ (j : ℕ)),
      ((Matrix.toEuclideanLin (G₁ * G₂)).singularValues j) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hz : (Matrix.toEuclideanLin (G₁ * G₂)).singularValues j = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact hrank.trans (Finset.mem_filter.mp hj).2
    rw [hz, zero_pow two_ne_zero]
  have hsq : ‖G₁ * G₂ - tt2DToMatrix (ttRound2D G₁ G₂ r')‖ ^ 2 = 0 :=
    (frobenius_norm_sub_ttRound2D_sq G₁ G₂ r').trans htail
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
open scoped Matrix.Norms.Frobenius in
private lemma exists_tail_le_tol_sq (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ)
    (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) (epsTT : ℝ) :
    ∃ r' : ℕ, ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin n₂)) (Fintype.card (Fin n₁))) ↦ r' ≤ (j : ℕ)),
      ((Matrix.toEuclideanLin (G₁ * G₂)).singularValues j) ^ 2 ≤ (epsTT * ‖G₁ * G₂‖) ^ 2 := by
  refine ⟨r₁, ?_⟩
  rw [← frobenius_norm_sub_ttRound2D_sq G₁ G₂ r₁, tt2DToMatrix_ttRound2D_of_le G₁ G₂ le_rfl,
    sub_self, norm_zero, zero_pow two_ne_zero]
  exact sq_nonneg _
open scoped Matrix.Norms.Frobenius in
/-- Smallest target rank `r' ≤ r₁` whose singular-value tail is `≤ (epsTT * ‖G₁ * G₂‖_F)^2`. -/
noncomputable def ttRound2DTolRank (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ)
    (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) (epsTT : ℝ) : ℕ := by
  classical exact Nat.find (exists_tail_le_tol_sq G₁ G₂ epsTT)
/-- Adaptive relative-tolerance 2D TT rounding `round(X_TT, epsTT)` at `ttRound2DTolRank`. -/
noncomputable def ttRound2DTol (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ) (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ)
    (epsTT : ℝ) : TensorTrain.TTDecomposition 2 ![n₁, n₂] ![1, ttRound2DTolRank G₁ G₂ epsTT, 1] ℝ :=
  ttRound2D G₁ G₂ (ttRound2DTolRank G₁ G₂ epsTT)
/-- Definitional expansion of `ttRound2DTol`. -/
theorem ttRound2DTol_def (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ) (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ)
    (epsTT : ℝ) :
    ttRound2DTol G₁ G₂ epsTT = ttRound2D G₁ G₂ (ttRound2DTolRank G₁ G₂ epsTT) := by rfl
/-- The adaptive tolerance rank `ttRound2DTolRank G₁ G₂ epsTT` never exceeds `r₁`. -/
theorem ttRound2DTolRank_le (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ) (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ)
    (epsTT : ℝ) : ttRound2DTolRank G₁ G₂ epsTT ≤ r₁ := by
  open scoped Matrix.Norms.Frobenius in
  classical
  unfold ttRound2DTolRank
  refine Nat.find_min' (exists_tail_le_tol_sq G₁ G₂ epsTT) ?_
  rw [← frobenius_norm_sub_ttRound2D_sq G₁ G₂ r₁, tt2DToMatrix_ttRound2D_of_le G₁ G₂ le_rfl,
    sub_self, norm_zero, zero_pow two_ne_zero]
  exact sq_nonneg _
open scoped Matrix.Norms.Frobenius in
/-- **Relative Frobenius accuracy of `ttRound2DTol`**. -/
theorem frobenius_norm_ttRound2DTol_sub_le (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ)
    (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) {epsTT : ℝ} (heps : 0 ≤ epsTT) :
    ‖tt2DToMatrix (ttRound2DTol G₁ G₂ epsTT) - tt2DToMatrix (tt2DOfMatrices G₁ G₂)‖ ≤
      epsTT * ‖tt2DToMatrix (tt2DOfMatrices G₁ G₂)‖ := by
  classical
  rw [norm_sub_rev, tt2DToMatrix_tt2DOfMatrices, ttRound2DTol_def]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg heps (norm_nonneg _))).mp ?_
  rw [frobenius_norm_sub_ttRound2D_sq]; unfold ttRound2DTolRank
  exact Nat.find_spec (exists_tail_le_tol_sq G₁ G₂ epsTT)
open scoped Matrix.Norms.Frobenius in
/-- **Rank minimality of `ttRound2DTolRank`**: no matrix `B` of rank `< ttRound2DTolRank`
achieves relative Frobenius error `≤ epsTT`. -/
theorem lt_frobenius_norm_sub_of_rank_lt_ttRound2DTolRank (G₁ : Matrix (Fin n₁) (Fin r₁) ℝ)
    (G₂ : Matrix (Fin r₁) (Fin n₂) ℝ) {epsTT : ℝ} {B : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hB : B.rank < ttRound2DTolRank G₁ G₂ epsTT) : epsTT * ‖G₁ * G₂‖ < ‖G₁ * G₂ - B‖ := by
  classical
  have hmin : ¬ (∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin n₂)) (Fintype.card (Fin n₁))) ↦ B.rank ≤ (j : ℕ)),
      ((Matrix.toEuclideanLin (G₁ * G₂)).singularValues j) ^ 2 ≤ (epsTT * ‖G₁ * G₂‖) ^ 2) := by
    unfold ttRound2DTolRank at hB
    exact Nat.find_min (exists_tail_le_tol_sq G₁ G₂ epsTT) hB
  push Not at hmin
  have hle :=
    Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le (G₁ * G₂) (B := B) le_rfl
  have hsq : (epsTT * ‖G₁ * G₂‖) ^ 2 < ‖G₁ * G₂ - B‖ ^ 2 := hmin.trans_le hle
  by_contra hge; push Not at hge
  exact not_le_of_gt hsq (pow_le_pow_left₀ (norm_nonneg _) hge 2)

end TwoDimRounding
end RQAndRounding

/-! ### 3. 2D TT cross interpolation via skeleton / CUR decomposition -/

section CrossInterpolation
variable {n₁ n₂ r : ℕ}
/-- Two-dimensional skeleton / CUR TT cross interpolant of `A` from pivots `(I, J)`. -/
noncomputable def ttCross2D (A : Matrix (Fin n₁) (Fin n₂) ℝ)
    (I : Fin r → Fin n₁) (J : Fin r → Fin n₂) :
    TensorTrain.TTDecomposition 2 ![n₁, n₂] ![1, r, 1] ℝ :=
  tt2DOfMatrices (A.submatrix id J * Matrix.curCore A I J) (A.submatrix I id)
/-- Definitional expansion of `ttCross2D`. -/
theorem ttCross2D_def (A : Matrix (Fin n₁) (Fin n₂) ℝ) (I : Fin r → Fin n₁) (J : Fin r → Fin n₂) :
    ttCross2D A I J =
      tt2DOfMatrices (A.submatrix id J * Matrix.curCore A I J) (A.submatrix I id) := by rfl
/-- Matrix evaluation of `ttCross2D A I J` equals `Matrix.curApprox A I J`. -/
@[simp, grind =] theorem tt2DToMatrix_ttCross2D (A : Matrix (Fin n₁) (Fin n₂) ℝ)
    (I : Fin r → Fin n₁) (J : Fin r → Fin n₂) :
    tt2DToMatrix (ttCross2D A I J) = Matrix.curApprox A I J := by
  rw [ttCross2D_def, tt2DToMatrix_tt2DOfMatrices, Matrix.curApprox_def]
/-- Entrywise evaluation of `ttCross2D A I J` at `idx2D i j`. -/
@[simp, grind =] theorem eval_ttCross2D (A : Matrix (Fin n₁) (Fin n₂) ℝ)
    (I : Fin r → Fin n₁) (J : Fin r → Fin n₂) (i : Fin n₁) (j : Fin n₂) :
    (ttCross2D A I J).eval (idx2D i j) = Matrix.curApprox A I J i j := by
  rw [← tt2DToMatrix_apply, tt2DToMatrix_ttCross2D]
/-- Exact row cross-interpolation on `I` when `IsUnit (A.submatrix I J).det`. -/
theorem ttCross2D_submatrix_rows_eq (A : Matrix (Fin n₁) (Fin n₂) ℝ)
    (I : Fin r → Fin n₁) (J : Fin r → Fin n₂) (h : IsUnit (A.submatrix I J).det) :
    (tt2DToMatrix (ttCross2D A I J)).submatrix I id = A.submatrix I id := by
  rw [tt2DToMatrix_ttCross2D]; exact Matrix.curApprox_submatrix_rows_eq A I J h
/-- Exact column cross-interpolation on `J` when `IsUnit (A.submatrix I J).det`. -/
theorem ttCross2D_submatrix_cols_eq (A : Matrix (Fin n₁) (Fin n₂) ℝ)
    (I : Fin r → Fin n₁) (J : Fin r → Fin n₂) (h : IsUnit (A.submatrix I J).det) :
    (tt2DToMatrix (ttCross2D A I J)).submatrix id J = A.submatrix id J := by
  rw [tt2DToMatrix_ttCross2D]; exact Matrix.curApprox_submatrix_cols_eq A I J h
/-- Exact intersection cross-interpolation on `(I, J)` when `IsUnit (A.submatrix I J).det`. -/
theorem ttCross2D_submatrix_eq (A : Matrix (Fin n₁) (Fin n₂) ℝ)
    (I : Fin r → Fin n₁) (J : Fin r → Fin n₂) (h : IsUnit (A.submatrix I J).det) :
    (tt2DToMatrix (ttCross2D A I J)).submatrix I J = A.submatrix I J := by
  rw [tt2DToMatrix_ttCross2D]; exact Matrix.curApprox_submatrix_eq A I J h
/-- Exact matrix recovery of `ttCross2D` when `A = U * V` factors through `Fin r`. -/
theorem tt2DToMatrix_ttCross2D_eq_of_factor {A : Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin r) (Fin n₂) ℝ} (hUV : A = U * V)
    (I : Fin r → Fin n₁) (J : Fin r → Fin n₂) (h : IsUnit (A.submatrix I J).det) :
    tt2DToMatrix (ttCross2D A I J) = A := by
  rw [tt2DToMatrix_ttCross2D]; exact Matrix.curApprox_eq_of_factor hUV I J h
/-- **Exact full-tensor recovery of 2D TT cross interpolation** on nonsingular `r × r` pivots. -/
theorem tt2DToMatrix_ttCross2D_tt2DToMatrix_eq
    (T : TensorTrain.TTDecomposition 2 ![n₁, n₂] ![1, r, 1] ℝ)
    (I : Fin r → Fin n₁) (J : Fin r → Fin n₂)
    (h : IsUnit ((tt2DToMatrix T).submatrix I J).det) :
    tt2DToMatrix (ttCross2D (tt2DToMatrix T) I J) = tt2DToMatrix T :=
  tt2DToMatrix_ttCross2D_eq_of_factor (tt2DToMatrix_eq_mul T) I J h
/-- Tensor-level `.eval` form of exact 2D TT cross-interpolation recovery. -/
theorem eval_ttCross2D_tt2DToMatrix_eq (T : TensorTrain.TTDecomposition 2 ![n₁, n₂] ![1, r, 1] ℝ)
    (I : Fin r → Fin n₁) (J : Fin r → Fin n₂)
    (h : IsUnit ((tt2DToMatrix T).submatrix I J).det) :
    (ttCross2D (tt2DToMatrix T) I J).eval = T.eval :=
  (tt2DToMatrix_inj _ _).mp (tt2DToMatrix_ttCross2D_tt2DToMatrix_eq T I J h)

end CrossInterpolation

/-! ### 4. Taylor series approximation to the tensor-train reciprocal -/

section TaylorReciprocal
variable {ι : Type*} [Fintype ι]
/-- Arithmetic mean `(∑ i, x i) / card ι` of a finite tensor `x : ι → ℝ`. -/
noncomputable def tensorMean (x : ι → ℝ) : ℝ := (∑ i : ι, x i) / (Fintype.card ι : ℝ)
/-- Definitional expansion of `tensorMean`. -/
theorem tensorMean_def (x : ι → ℝ) :
    tensorMean x = (∑ i : ι, x i) / (Fintype.card ι : ℝ) := by rfl
/-- Entrywise Euclidean / Frobenius norm `√(∑ i, (x i)^2)` of a finite tensor `x : ι → ℝ`. -/
noncomputable def tensorFrobNorm (x : ι → ℝ) : ℝ := Real.sqrt (∑ i : ι, (x i) ^ 2)
/-- Definitional expansion of `tensorFrobNorm`. -/
theorem tensorFrobNorm_def (x : ι → ℝ) : tensorFrobNorm x = Real.sqrt (∑ i : ι, (x i) ^ 2) := by rfl
/-- `tensorFrobNorm x` is always nonnegative. -/
theorem tensorFrobNorm_nonneg (x : ι → ℝ) : 0 ≤ tensorFrobNorm x := Real.sqrt_nonneg _
/-- Squaring `tensorFrobNorm x` recovers `∑ i, (x i)^2`. -/
@[simp, grind =] theorem tensorFrobNorm_sq (x : ι → ℝ) :
    tensorFrobNorm x ^ 2 = ∑ i : ι, (x i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Relative mean-shift tensor `x̃ = 1 - x / tensorMean x`. -/
noncomputable def taylorRecipRelShift (x : ι → ℝ) : ι → ℝ := fun i ↦ 1 - x i / tensorMean x
/-- Definitional expansion of `taylorRecipRelShift`. -/
theorem taylorRecipRelShift_def (x : ι → ℝ) :
    taylorRecipRelShift x = fun i ↦ 1 - x i / tensorMean x := by rfl
/-- Pointwise evaluation of `taylorRecipRelShift`. -/
@[simp, grind =] theorem taylorRecipRelShift_apply (x : ι → ℝ) (i : ι) :
    taylorRecipRelShift x i = 1 - x i / tensorMean x := by rfl
/-- `k`-th Taylor reciprocal increment `Δy_k = (1 - x / tensorMean x)^k`. -/
noncomputable def taylorRecipDelta (x : ι → ℝ) (k : ℕ) : ι → ℝ :=
  fun i ↦ (taylorRecipRelShift x i) ^ k
/-- Definitional expansion of `taylorRecipDelta`. -/
theorem taylorRecipDelta_def (x : ι → ℝ) (k : ℕ) :
    taylorRecipDelta x k = fun i ↦ (taylorRecipRelShift x i) ^ k := by rfl
/-- Pointwise evaluation of `taylorRecipDelta`. -/
@[simp, grind =] theorem taylorRecipDelta_apply (x : ι → ℝ) (k : ℕ) (i : ι) :
    taylorRecipDelta x k i = (taylorRecipRelShift x i) ^ k := by rfl
/-- Initial increment `taylorRecipDelta x 0 = 1`. -/
@[simp, grind =] theorem taylorRecipDelta_zero (x : ι → ℝ) :
    taylorRecipDelta x 0 = fun _ ↦ 1 := by ext _; simp
/-- Multiplicative step equation `taylorRecipDelta x (k + 1) = taylorRecipDelta x k * x̃`. -/
theorem taylorRecipDelta_succ (x : ι → ℝ) (k : ℕ) :
    taylorRecipDelta x (k + 1) = taylorRecipDelta x k * taylorRecipRelShift x := by
  ext i; simp [pow_succ]
/-- Dimensionless `K`-th partial Neumann/Taylor sum `∑_{m=0}^K (1 - x / tensorMean x)^m`. -/
noncomputable def taylorRecipPartialSum (x : ι → ℝ) (K : ℕ) : ι → ℝ :=
  fun i ↦ ∑ m ∈ Finset.range (K + 1), (taylorRecipRelShift x i) ^ m
/-- Definitional expansion of `taylorRecipPartialSum`. -/
theorem taylorRecipPartialSum_def (x : ι → ℝ) (K : ℕ) :
    taylorRecipPartialSum x K =
      fun i ↦ ∑ m ∈ Finset.range (K + 1), (taylorRecipRelShift x i) ^ m := by rfl
/-- Pointwise evaluation of `taylorRecipPartialSum`. -/
@[simp, grind =] theorem taylorRecipPartialSum_apply (x : ι → ℝ) (K : ℕ) (i : ι) :
    taylorRecipPartialSum x K i =
      ∑ m ∈ Finset.range (K + 1), (taylorRecipRelShift x i) ^ m := by rfl
/-- Initial partial sum `taylorRecipPartialSum x 0 = 1`. -/
@[simp, grind =] theorem taylorRecipPartialSum_zero (x : ι → ℝ) :
    taylorRecipPartialSum x 0 = fun _ ↦ 1 := by ext _; simp
/-- Additive step equation `y_{K + 1} = y_K + Δy_{K + 1}`. -/
theorem taylorRecipPartialSum_succ (x : ι → ℝ) (K : ℕ) :
    taylorRecipPartialSum x (K + 1) = taylorRecipPartialSum x K + taylorRecipDelta x (K + 1) := by
  ext i; simp [Finset.sum_range_succ]
/-- Rescaled `K`-th Taylor reciprocal approximant `y_K / tensorMean x`. -/
noncomputable def taylorRecipApprox (x : ι → ℝ) (K : ℕ) : ι → ℝ :=
  fun i ↦ taylorRecipPartialSum x K i / tensorMean x
/-- Definitional expansion of `taylorRecipApprox`. -/
theorem taylorRecipApprox_def (x : ι → ℝ) (K : ℕ) :
    taylorRecipApprox x K = fun i ↦ taylorRecipPartialSum x K i / tensorMean x := by rfl
/-- Pointwise evaluation of `taylorRecipApprox`. -/
@[simp, grind =] theorem taylorRecipApprox_apply (x : ι → ℝ) (K : ℕ) (i : ι) :
    taylorRecipApprox x K i = taylorRecipPartialSum x K i / tensorMean x := by rfl
/-- Root-mean-square step-error indicator `‖Δy_k‖_F / √(card ι)`. -/
noncomputable def taylorRecipStepErr (x : ι → ℝ) (k : ℕ) : ℝ :=
  tensorFrobNorm (taylorRecipDelta x k) / Real.sqrt (Fintype.card ι : ℝ)
/-- Definitional expansion of `taylorRecipStepErr`. -/
theorem taylorRecipStepErr_def (x : ι → ℝ) (k : ℕ) :
    taylorRecipStepErr x k =
      tensorFrobNorm (taylorRecipDelta x k) / Real.sqrt (Fintype.card ι : ℝ) := by rfl
/-- `taylorRecipStepErr x k` is always nonnegative. -/
theorem taylorRecipStepErr_nonneg (x : ι → ℝ) (k : ℕ) : 0 ≤ taylorRecipStepErr x k :=
  div_nonneg (tensorFrobNorm_nonneg _) (Real.sqrt_nonneg _)

/-! #### Exact TT-format realization of the Taylor reciprocal iteration -/

section ExactTTTaylor
variable {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
/-- Bond-rank function of the exact TT relative shift `1 - T / tensorMean T.eval`. -/
def ttRelShiftRank (r : Fin (d + 1) → ℕ) : Fin (d + 1) → ℕ := TensorTrain.sumRank (fun _ ↦ 1) r
/-- Bond-rank function of the `k`-th exact TT increment `Δy_{TT, k}`. -/
def ttTaylorDeltaRank (r : Fin (d + 1) → ℕ) : ℕ → Fin (d + 1) → ℕ
  | 0 => fun _ ↦ 1
  | k + 1 => fun m ↦ ttTaylorDeltaRank r k m * ttRelShiftRank r m
/-- Bond-rank function of the `K`-th exact TT partial sum `y_{TT, K}`. -/
def ttTaylorPartialSumRank (r : Fin (d + 1) → ℕ) : ℕ → Fin (d + 1) → ℕ
  | 0 => fun _ ↦ 1
  | K + 1 => TensorTrain.sumRank (ttTaylorPartialSumRank r K) (ttTaylorDeltaRank r (K + 1))
@[simp] private lemma ttTaylorDeltaRank_zero (r : Fin (d + 1) → ℕ) (k : ℕ) :
    ttTaylorDeltaRank r k 0 = 1 := by
  induction k with | zero => rfl | succ k ih => simp [ttTaylorDeltaRank, ttRelShiftRank, ih]
@[simp] private lemma ttTaylorDeltaRank_last (r : Fin (d + 1) → ℕ) (k : ℕ) :
    ttTaylorDeltaRank r k (Fin.last d) = 1 := by
  induction k with | zero => rfl | succ k ih => simp [ttTaylorDeltaRank, ttRelShiftRank, ih]
@[simp] private lemma ttTaylorPartialSumRank_zero (r : Fin (d + 1) → ℕ) (K : ℕ) :
    ttTaylorPartialSumRank r K 0 = 1 := by cases K <;> simp [ttTaylorPartialSumRank]
@[simp] private lemma ttTaylorPartialSumRank_last (r : Fin (d + 1) → ℕ) (K : ℕ) :
    ttTaylorPartialSumRank r K (Fin.last d) = 1 := by cases K <;> simp [ttTaylorPartialSumRank]
instance instNeZeroTTRelShiftRankZero (r : Fin (d + 1) → ℕ) :
    NeZero (ttRelShiftRank r 0) := TensorTrain.instNeZeroSumRankZero _ _
instance instNeZeroTTRelShiftRankLast (r : Fin (d + 1) → ℕ) :
    NeZero (ttRelShiftRank r (Fin.last d)) := TensorTrain.instNeZeroSumRankLast _ _
instance instNeZeroTTTaylorDeltaRankZero (r : Fin (d + 1) → ℕ) (k : ℕ) :
    NeZero (ttTaylorDeltaRank r k 0) := ⟨by simp⟩
instance instNeZeroTTTaylorDeltaRankLast (r : Fin (d + 1) → ℕ) (k : ℕ) :
    NeZero (ttTaylorDeltaRank r k (Fin.last d)) := ⟨by simp⟩
instance instNeZeroTTTaylorPartialSumRankZero (r : Fin (d + 1) → ℕ) (K : ℕ) :
    NeZero (ttTaylorPartialSumRank r K 0) := ⟨by simp⟩
instance instNeZeroTTTaylorPartialSumRankLast (r : Fin (d + 1) → ℕ) (K : ℕ) :
    NeZero (ttTaylorPartialSumRank r K (Fin.last d)) := ⟨by simp⟩
/-- Exact tensor-train representation of `1 - T.eval / tensorMean T.eval`. -/
noncomputable def ttRelShift [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n r ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    TensorTrain.TTDecomposition d n (ttRelShiftRank r) ℝ :=
  ttOnes.add (T.smul (-(tensorMean T.eval)⁻¹)) rfl rfl hr0 hrd
/-- Exact tensor-train representation of the `k`-th increment `Δy_{TT, k}` via `ttHadamard`. -/
noncomputable def ttTaylorDelta [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n r ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    (k : ℕ) → TensorTrain.TTDecomposition d n (ttTaylorDeltaRank r k) ℝ
  | 0 => ttOnes
  | k + 1 => ttHadamard (ttTaylorDelta T hr0 hrd k) (ttRelShift T hr0 hrd)
/-- Exact tensor-train representation of the `K`-th partial sum `y_{TT, K}`. -/
noncomputable def ttTaylorPartialSum [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n r ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    (K : ℕ) → TensorTrain.TTDecomposition d n (ttTaylorPartialSumRank r K) ℝ
  | 0 => ttOnes
  | K + 1 =>
      (ttTaylorPartialSum T hr0 hrd K).add (ttTaylorDelta T hr0 hrd (K + 1))
        (ttTaylorPartialSumRank_zero r K) (ttTaylorPartialSumRank_last r K)
        (ttTaylorDeltaRank_zero r (K + 1)) (ttTaylorDeltaRank_last r (K + 1))
/-- Exact tensor-train `K`-step Taylor reciprocal approximant. -/
noncomputable def ttTaylorRecipIter [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n r ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (K : ℕ) : TensorTrain.TTDecomposition d n (ttTaylorPartialSumRank r K) ℝ :=
  (ttTaylorPartialSum T hr0 hrd K).smul (tensorMean T.eval)⁻¹
/-- Definitional expansion of `ttTaylorRecipIter`. -/
theorem ttTaylorRecipIter_def [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n r ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (K : ℕ) :
    ttTaylorRecipIter T hr0 hrd K =
      (ttTaylorPartialSum T hr0 hrd K).smul (tensorMean T.eval)⁻¹ := by rfl
/-- In exact TT arithmetic (`0 < d`), `(ttTaylorRecipIter T hr0 hrd K).eval = taylorRecipApprox`. -/
@[simp, grind =] theorem eval_ttTaylorRecipIter [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d n r ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 0 < d) (K : ℕ) :
    (ttTaylorRecipIter T hr0 hrd K).eval = taylorRecipApprox T.eval K := by
  have hshift : (ttRelShift T hr0 hrd).eval = taylorRecipRelShift T.eval := by
    unfold ttRelShift ttRelShiftRank
    rw [TensorTrain.TTDecomposition.eval_add _ _ rfl rfl hr0 hrd hd, eval_ttOnes,
      TensorTrain.TTDecomposition.eval_smul _ _ hd]
    ext i; simp [taylorRecipRelShift, sub_eq_add_neg, div_eq_mul_inv, mul_comm]
  have hdelta : ∀ k : ℕ, (ttTaylorDelta T hr0 hrd k).eval = taylorRecipDelta T.eval k := by
    intro k; induction k with
    | zero => exact eval_ttOnes.trans (taylorRecipDelta_zero T.eval).symm
    | succ k ih =>
      change (ttHadamard (ttTaylorDelta T hr0 hrd k) (ttRelShift T hr0 hrd)).eval = _
      rw [eval_ttHadamard, ih, hshift, ← taylorRecipDelta_succ]
  have hsum : ∀ M : ℕ, (ttTaylorPartialSum T hr0 hrd M).eval = taylorRecipPartialSum T.eval M := by
    intro M; induction M with
    | zero => exact eval_ttOnes.trans (taylorRecipPartialSum_zero T.eval).symm
    | succ M ih =>
      change ((ttTaylorPartialSum T hr0 hrd M).add
        (ttTaylorDelta T hr0 hrd (M + 1)) _ _ _ _).eval = _
      rw [TensorTrain.TTDecomposition.eval_add _ _ _ _ _ _ hd, ih, hdelta (M + 1),
        ← taylorRecipPartialSum_succ]
  rw [ttTaylorRecipIter_def, TensorTrain.TTDecomposition.eval_smul _ _ hd, hsum K]
  ext i; simp [taylorRecipApprox, div_eq_mul_inv, mul_comm]

end ExactTTTaylor

/-! #### Rounded TT recurrence with general rounding operator `roundOp` -/

/-- Rounded `k`-th increment sequence `Δy_{k + 1} = roundOp (Δy_k * roundOp x̃)`. -/
noncomputable def roundedTaylorRecipDelta (roundOp : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    ℕ → (ι → ℝ)
  | 0 => fun _ ↦ 1
  | k + 1 => roundOp (roundedTaylorRecipDelta roundOp x k * roundOp (taylorRecipRelShift x))
/-- Rounded `K`-th partial sum sequence `y_{K + 1} = roundOp (y_K + Δy_{K + 1})`. -/
noncomputable def roundedTaylorRecipIter (roundOp : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    ℕ → (ι → ℝ)
  | 0 => fun _ ↦ 1
  | K + 1 => roundOp (roundedTaylorRecipIter roundOp x K +
      roundedTaylorRecipDelta roundOp x (K + 1))
/-- Rescaled `K`-step rounded Taylor reciprocal approximant `y_K / tensorMean x`. -/
noncomputable def taylorRecipApproxRounded (roundOp : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ)
    (K : ℕ) : ι → ℝ := fun i ↦ roundedTaylorRecipIter roundOp x K i / tensorMean x
/-- Definitional expansion of `taylorRecipApproxRounded`. -/
theorem taylorRecipApproxRounded_def (roundOp : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (K : ℕ) :
    taylorRecipApproxRounded roundOp x K =
      fun i ↦ roundedTaylorRecipIter roundOp x K i / tensorMean x := by rfl
/-- Pointwise evaluation of `taylorRecipApproxRounded`. -/
@[simp, grind =] theorem taylorRecipApproxRounded_apply (roundOp : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) (K : ℕ) (i : ι) :
    taylorRecipApproxRounded roundOp x K i =
      roundedTaylorRecipIter roundOp x K i / tensorMean x := by rfl
/-- With exact identity rounding `roundOp = id`, `taylorRecipApproxRounded` equals
`taylorRecipApprox`. -/
@[simp, grind =] theorem taylorRecipApproxRounded_id (x : ι → ℝ) (K : ℕ) :
    taylorRecipApproxRounded id x K = taylorRecipApprox x K := by
  have hd : ∀ k : ℕ, roundedTaylorRecipDelta id x k = taylorRecipDelta x k := fun k ↦ by
    induction k with
    | zero => exact (taylorRecipDelta_zero x).symm
    | succ k ih => simp [roundedTaylorRecipDelta, ih, taylorRecipDelta_succ]
  have hy : ∀ M : ℕ, roundedTaylorRecipIter id x M = taylorRecipPartialSum x M := fun M ↦ by
    induction M with
    | zero => exact (taylorRecipPartialSum_zero x).symm
    | succ M ih => simp [roundedTaylorRecipIter, ih, hd (M + 1), taylorRecipPartialSum_succ]
  ext i; simp [hy K]

/-! #### Four flagship theorems on the Taylor reciprocal approximation -/

private lemma one_sub_mul_geom_sum (q : ℝ) (K : ℕ) :
    (1 - q) * (∑ m ∈ Finset.range (K + 1), q ^ m) = 1 - q ^ (K + 1) := by
  induction K with | zero => simp | succ K ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
private lemma rms_le_of_abs_le [Nonempty ι] {v : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i : ι, |v i| ≤ C) : tensorFrobNorm v / Real.sqrt (Fintype.card ι : ℝ) ≤ C := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hcard_pos), tensorFrobNorm_def]
  have hsum : ∑ i : ι, (v i) ^ 2 ≤ (Fintype.card ι : ℝ) * C ^ 2 := by
    calc ∑ i : ι, (v i) ^ 2
        ≤ ∑ _i : ι, C ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (Fintype.card ι : ℝ) * C ^ 2 := by simp
  calc Real.sqrt (∑ i : ι, (v i) ^ 2)
      ≤ Real.sqrt ((Fintype.card ι : ℝ) * C ^ 2) := Real.sqrt_le_sqrt hsum
    _ = C * Real.sqrt (Fintype.card ι : ℝ) := by
        rw [Real.sqrt_mul hcard_pos.le, Real.sqrt_sq hC, mul_comm]
/-- **Flagship 1 — Exact Geometric Remainder Identity**: when `tensorMean x ≠ 0` and `x i ≠ 0`,
`(x i)⁻¹ - taylorRecipApprox x K i = (x i)⁻¹ * (1 - x i / tensorMean x) ^ (K + 1)`. -/
theorem inv_sub_taylorRecipApprox {x : ι → ℝ} {i : ι} (K : ℕ)
    (hmean : tensorMean x ≠ 0) (hxi : x i ≠ 0) :
    (x i)⁻¹ - taylorRecipApprox x K i = (x i)⁻¹ * (1 - x i / tensorMean x) ^ (K + 1) := by
  set q : ℝ := 1 - x i / tensorMean x
  have h1q : (1 - q) * tensorMean x = x i := by
    rw [show 1 - q = x i / tensorMean x by simp [q], div_mul_cancel₀ _ hmean]
  apply mul_right_cancel₀ (mul_ne_zero hxi hmean)
  calc ((x i)⁻¹ - taylorRecipApprox x K i) * (x i * tensorMean x)
      = tensorMean x - x i * ∑ m ∈ Finset.range (K + 1), q ^ m := by
          rw [taylorRecipApprox_apply, taylorRecipPartialSum_apply]
          simp only [taylorRecipRelShift_apply]
          change ((x i)⁻¹ - (∑ m ∈ Finset.range (K + 1), q ^ m) / tensorMean x) *
            (x i * tensorMean x) = _
          field_simp [hxi, hmean]
    _ = tensorMean x * (1 - (1 - q) * ∑ m ∈ Finset.range (K + 1), q ^ m) := by rw [← h1q]; ring
    _ = tensorMean x * q ^ (K + 1) := by rw [one_sub_mul_geom_sum]; ring
    _ = (x i)⁻¹ * q ^ (K + 1) * (x i * tensorMean x) := by field_simp [hxi]
/-- Mean of a constant tensor `x = fun _ ↦ c` on a nonempty finite index set equals `c`. -/
theorem tensorMean_const [Nonempty ι] (c : ℝ) : tensorMean (fun _ : ι ↦ c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [tensorMean, mul_div_cancel_left₀ c hcard]
/-- **Flagship 2a — One-Iteration Step-Error Vanishing on Constant Depth**. -/
theorem taylorRecipStepErr_const_one [Nonempty ι] {x : ι → ℝ} {c : ℝ}
    (hx : ∀ i : ι, x i = c) (hc : c ≠ 0) : taylorRecipStepErr x 1 = 0 := by
  have hxe : x = fun _ ↦ c := funext hx; subst hxe
  simp [taylorRecipStepErr, tensorFrobNorm, taylorRecipDelta, taylorRecipRelShift,
    tensorMean_const, div_self hc]
/-- **Flagship 2b — One-Iteration Exactness on Constant Depth**. -/
theorem taylorRecipApprox_const [Nonempty ι] {x : ι → ℝ} {c : ℝ}
    (hx : ∀ i : ι, x i = c) (hc : c ≠ 0) (K : ℕ) (i : ι) : taylorRecipApprox x K i = c⁻¹ := by
  have hmean : tensorMean x = c := by rw [funext hx, tensorMean_const]
  have hm_ne : tensorMean x ≠ 0 := by rwa [hmean]
  have hx_ne : x i ≠ 0 := by rwa [hx i]
  have hrem := inv_sub_taylorRecipApprox K hm_ne hx_ne
  rw [hx i, hmean, div_self hc, sub_self, zero_pow (Nat.succ_ne_zero K), mul_zero,
    sub_eq_zero] at hrem
  exact hrem.symm
/-- **Flagship 3a — Strictly Positive Depth under Bounded Relative Oscillation**. -/
theorem pos_of_abs_sub_tensorMean_le {x : ι → ℝ} {ρ : ℝ}
    (hmean : 0 < tensorMean x) (hρ1 : ρ < 1)
    (hosc : ∀ i : ι, |x i - tensorMean x| ≤ ρ * tensorMean x) (i : ι) :
    (1 - ρ) * tensorMean x ≤ x i ∧ 0 < x i := by
  have hlow := neg_le_of_abs_le (hosc i)
  have hle : (1 - ρ) * tensorMean x ≤ x i := by linarith
  exact ⟨hle, lt_of_lt_of_le (mul_pos (sub_pos.mpr hρ1) hmean) hle⟩
private lemma abs_taylorRecipRelShift_le {x : ι → ℝ} {ρ : ℝ} (hmean : 0 < tensorMean x)
    (hosc : ∀ i : ι, |x i - tensorMean x| ≤ ρ * tensorMean x) (i : ι) :
    |taylorRecipRelShift x i| ≤ ρ := by
  have hrew : taylorRecipRelShift x i = (tensorMean x - x i) / tensorMean x := by
    rw [taylorRecipRelShift_apply, sub_div, div_self hmean.ne']
  rw [hrew, abs_div, abs_of_pos hmean, abs_sub_comm, div_le_iff₀ hmean]; exact hosc i
/-- **Flagship 3b — Geometric Decay of `taylorRecipStepErr`**: `taylorRecipStepErr x k ≤ ρ ^ k`. -/
theorem taylorRecipStepErr_le_pow [Nonempty ι] {x : ι → ℝ} {ρ : ℝ}
    (hmean : 0 < tensorMean x) (hρ0 : 0 ≤ ρ)
    (hosc : ∀ i : ι, |x i - tensorMean x| ≤ ρ * tensorMean x) (k : ℕ) :
    taylorRecipStepErr x k ≤ ρ ^ k := by
  refine rms_le_of_abs_le (pow_nonneg hρ0 k) fun i ↦ ?_
  rw [taylorRecipDelta_apply, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_taylorRecipRelShift_le hmean hosc i) k
/-- **Flagship 3c — Guaranteed Finite Termination of the `while Err > epsTT` Loop**. -/
theorem exists_taylorRecipStepErr_le [Nonempty ι] {x : ι → ℝ} {ρ : ℝ}
    (hmean : 0 < tensorMean x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hosc : ∀ i : ι, |x i - tensorMean x| ≤ ρ * tensorMean x) {epsTT : ℝ} (heps : 0 < epsTT) :
    ∃ K : ℕ, 1 ≤ K ∧ taylorRecipStepErr x K ≤ epsTT := by
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds heps))
  exact ⟨max N 1, le_max_right N 1,
    (taylorRecipStepErr_le_pow hmean hρ0 hosc _).trans (hN (max N 1) (le_max_left N 1)).le⟩
/-- **Flagship 3d — Entrywise Geometric Error Bound**:
`|(x i)⁻¹ - taylorRecipApprox x K i| ≤ ((1 - ρ) * tensorMean x)⁻¹ * ρ ^ (K + 1)`. -/
theorem abs_inv_sub_taylorRecipApprox_le {x : ι → ℝ} {ρ : ℝ}
    (hmean : 0 < tensorMean x) (hρ1 : ρ < 1)
    (hosc : ∀ i : ι, |x i - tensorMean x| ≤ ρ * tensorMean x) (K : ℕ) (i : ι) :
    |(x i)⁻¹ - taylorRecipApprox x K i| ≤ ((1 - ρ) * tensorMean x)⁻¹ * ρ ^ (K + 1) := by
  obtain ⟨hx_low, hx_pos⟩ := pos_of_abs_sub_tensorMean_le hmean hρ1 hosc i
  rw [inv_sub_taylorRecipApprox K hmean.ne' hx_pos.ne', abs_mul, abs_inv, abs_of_pos hx_pos,
    abs_pow]
  exact mul_le_mul (inv_anti₀ (mul_pos (sub_pos.mpr hρ1) hmean) hx_low)
    (pow_le_pow_left₀ (abs_nonneg _) (abs_taylorRecipRelShift_le hmean hosc i) (K + 1))
    (by positivity) (inv_nonneg.mpr (mul_pos (sub_pos.mpr hρ1) hmean).le)
/-- **Flagship 3e — Root-Mean-Square / Frobenius Geometric Error Bound** for `taylorRecipApprox`. -/
theorem rms_inv_sub_taylorRecipApprox_le [Nonempty ι] {x : ι → ℝ} {ρ : ℝ}
    (hmean : 0 < tensorMean x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hosc : ∀ i : ι, |x i - tensorMean x| ≤ ρ * tensorMean x) (K : ℕ) :
    tensorFrobNorm (fun i ↦ (x i)⁻¹ - taylorRecipApprox x K i) /
        Real.sqrt (Fintype.card ι : ℝ) ≤ ((1 - ρ) * tensorMean x)⁻¹ * ρ ^ (K + 1) :=
  rms_le_of_abs_le (mul_nonneg (inv_nonneg.mpr (mul_pos (sub_pos.mpr hρ1) hmean).le)
    (pow_nonneg hρ0 (K + 1))) (abs_inv_sub_taylorRecipApprox_le hmean hρ1 hosc K)
/-- **Flagship 3f — Entrywise Convergence `taylorRecipApprox x K i → (x i)⁻¹` as `K → ∞`**. -/
theorem tendsto_taylorRecipApprox {x : ι → ℝ} {ρ : ℝ}
    (hmean : 0 < tensorMean x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hosc : ∀ i : ι, |x i - tensorMean x| ≤ ρ * tensorMean x) (i : ι) :
    Filter.Tendsto (fun K : ℕ ↦ taylorRecipApprox x K i) Filter.atTop (𝓝 (x i)⁻¹) := by
  have hlim : Filter.Tendsto (fun K : ℕ ↦ ((1 - ρ) * tensorMean x)⁻¹ * ρ ^ (K + 1))
      Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun K : ℕ ↦ ρ ^ (K + 1)) Filter.atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp (Filter.tendsto_add_atTop_nat 1)
    simpa using hpow.const_mul (((1 - ρ) * tensorMean x)⁻¹)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_) hlim
  rw [Real.norm_eq_abs, abs_sub_comm]; exact abs_inv_sub_taylorRecipApprox_le hmean hρ1 hosc K i
/-- Mean of a shallow-water layer thickness `h i = H + η i` with `∑ i, η i = 0` equals `H`. -/
theorem tensorMean_shallowWaterDepth [Nonempty ι] {H : ℝ} {η : ι → ℝ}
    (hη_sum : ∑ i : ι, η i = 0) : tensorMean (fun i ↦ H + η i) = H := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [tensorMean_def, Finset.sum_add_distrib, hη_sum, add_zero]; simp [mul_div_cancel_left₀ H hcard]
/-- **Shallow-Water Layer Thickness Positivity (`h = H + η`)**. -/
theorem shallowWaterDepth_pos [Nonempty ι] {H ρ : ℝ} {η : ι → ℝ}
    (hH : 0 < H) (hη_sum : ∑ i : ι, η i = 0) (hρ1 : ρ < 1)
    (hη_amp : ∀ i : ι, |η i| ≤ ρ * H) (i : ι) : (1 - ρ) * H ≤ H + η i ∧ 0 < H + η i := by
  have hm := tensorMean_shallowWaterDepth (H := H) hη_sum
  have hmean : 0 < tensorMean (fun j ↦ H + η j) := by rwa [hm]
  have hosc : ∀ j : ι, |(H + η j) - tensorMean (fun k ↦ H + η k)| ≤
      ρ * tensorMean (fun k ↦ H + η k) := fun j ↦ by simpa [hm] using hη_amp j
  simpa [hm] using pos_of_abs_sub_tensorMean_le hmean hρ1 hosc i
/-- **Shallow-Water Layer Thickness Termination (`h = H + η`)**. -/
theorem shallowWaterDepth_terminates [Nonempty ι] {H ρ : ℝ} {η : ι → ℝ}
    (hH : 0 < H) (hη_sum : ∑ i : ι, η i = 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη_amp : ∀ i : ι, |η i| ≤ ρ * H) {epsTT : ℝ} (heps : 0 < epsTT) :
    ∃ K : ℕ, 1 ≤ K ∧ taylorRecipStepErr (fun i ↦ H + η i) K ≤ epsTT := by
  have hm := tensorMean_shallowWaterDepth (H := H) hη_sum
  have hmean : 0 < tensorMean (fun j ↦ H + η j) := by rwa [hm]
  exact exists_taylorRecipStepErr_le hmean hρ0 hρ1 (fun j ↦ by simpa [hm] using hη_amp j) heps
/-- **Shallow-Water Layer Thickness Reciprocal Convergence & Error Bound (`h = H + η`)**. -/
theorem shallowWaterDepth_recip_error_le [Nonempty ι] {H ρ : ℝ} {η : ι → ℝ}
    (hH : 0 < H) (hη_sum : ∑ i : ι, η i = 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη_amp : ∀ i : ι, |η i| ≤ ρ * H) (K : ℕ) (i : ι) :
    |(H + η i)⁻¹ - taylorRecipApprox (fun j ↦ H + η j) K i| ≤ ((1 - ρ) * H)⁻¹ * ρ ^ (K + 1) ∧
    Filter.Tendsto (fun M : ℕ ↦ taylorRecipApprox (fun j ↦ H + η j) M i)
      Filter.atTop (𝓝 (H + η i)⁻¹) := by
  have hm := tensorMean_shallowWaterDepth (H := H) hη_sum
  have hmean : 0 < tensorMean (fun j ↦ H + η j) := by rwa [hm]
  have hosc : ∀ j : ι, |(H + η j) - tensorMean (fun k ↦ H + η k)| ≤
      ρ * tensorMean (fun k ↦ H + η k) := fun j ↦ by simpa [hm] using hη_amp j
  refine ⟨?_, tendsto_taylorRecipApprox hmean hρ0 hρ1 hosc i⟩
  simpa [hm] using abs_inv_sub_taylorRecipApprox_le hmean hρ1 hosc K i

/-! #### Flagship 4 — Perturbation stability of the rounded Taylor reciprocal iteration -/

private lemma abs_pow_sub_pow_le {a b M : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) (k : ℕ) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * M ^ (k - 1) * |a - b| := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hdecomp : a ^ (m + 2) - b ^ (m + 2) =
          a ^ (m + 1) * (a - b) + (a ^ (m + 1) - b ^ (m + 1)) * b := by ring
      have h1 : |a ^ (m + 1) * (a - b)| ≤ M ^ (m + 1) * |a - b| := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) ha (m + 1)) (abs_nonneg _)
      have h2 : |(a ^ (m + 1) - b ^ (m + 1)) * b| ≤
          ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * |a - b| := by
        rw [abs_mul]
        calc |a ^ (m + 1) - b ^ (m + 1)| * |b|
            ≤ (((m + 1 : ℕ) : ℝ) * M ^ m * |a - b|) * M :=
              mul_le_mul ih hb (abs_nonneg _) (by positivity)
          _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * |a - b| := by rw [pow_succ]; ring
      calc |a ^ (m + 2) - b ^ (m + 2)|
          ≤ M ^ (m + 1) * |a - b| + ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * |a - b| := by
            rw [hdecomp]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
        _ = ((m + 2 : ℕ) : ℝ) * M ^ (m + 1) * |a - b| := by push_cast; ring
private lemma sum_mul_pow_le_inv_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
  have hid : (1 - r) ^ 2 * ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * r ^ k =
      1 - r ^ K * (1 + (K : ℝ) * (1 - r)) := by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; push_cast; ring
  rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hr1)), mul_comm, hid]
  have hterm : 0 ≤ r ^ K * (1 + (K : ℝ) * (1 - r)) :=
    mul_nonneg (pow_nonneg hr0 K)
      (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr hr1.le)))
  linarith
/-- **Flagship 4a — Unconditional Finite-Step Perturbation Bound for Rounded Taylor Reciprocal**:
bounds the rounded reciprocal error by the exact geometric truncation term plus an explicit
finite-sum rounding perturbation term proportional to `δ / tensorMean x`. -/
theorem abs_taylorRecipApproxRounded_sub_inv_le {roundOp : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    {ρ δ : ℝ} (hmean : 0 < tensorMean x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hosc : ∀ j : ι, |x j - tensorMean x| ≤ ρ * tensorMean x)
    (hδ : 0 ≤ δ) (hround : ∀ (z : ι → ℝ) (j : ι), |roundOp z j - z j| ≤ δ)
    (K : ℕ) (i : ι) :
    |taylorRecipApproxRounded roundOp x K i - (x i)⁻¹| ≤
      ((1 - ρ) * tensorMean x)⁻¹ * ρ ^ (K + 1) +
        ((K : ℝ) + ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (k + 1), (ρ + δ) ^ m +
          ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (ρ + δ) ^ k) * δ / tensorMean x := by
  let q := taylorRecipRelShift x i; let qR := roundOp (taylorRecipRelShift x) i
  have hq : |q| ≤ ρ := abs_taylorRecipRelShift_le hmean hosc i
  have hqqR : |qR - q| ≤ δ := hround (taylorRecipRelShift x) i
  have hqR : |qR| ≤ ρ + δ := by
    calc |qR| = |(qR - q) + q| := by ring_nf
      _ ≤ δ + ρ := (abs_add_le _ _).trans (add_le_add hqqR hq)
      _ = ρ + δ := add_comm δ ρ
  have hd_bound : ∀ k : ℕ,
      |roundedTaylorRecipDelta roundOp x k i - qR ^ k| ≤ δ * ∑ m ∈ Finset.range k, (ρ + δ) ^ m := by
    intro k; induction k with
    | zero => simp [roundedTaylorRecipDelta]
    | succ k ih =>
      have hdecomp : roundedTaylorRecipDelta roundOp x (k + 1) i - qR ^ (k + 1) =
          (roundOp (roundedTaylorRecipDelta roundOp x k * roundOp (taylorRecipRelShift x)) i -
            roundedTaylorRecipDelta roundOp x k i * qR) +
          (roundedTaylorRecipDelta roundOp x k i - qR ^ k) * qR := by
        simp only [roundedTaylorRecipDelta, qR, pow_succ]; ring
      have hsum_comm : (∑ m ∈ Finset.range k, (ρ + δ) ^ m) * (ρ + δ) =
          ∑ m ∈ Finset.range k, (ρ + δ) ^ (m + 1) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ (pow_succ _ m).symm
      have hshift_sum : 1 + ∑ m ∈ Finset.range k, (ρ + δ) ^ (m + 1) =
          ∑ m ∈ Finset.range (k + 1), (ρ + δ) ^ m := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
      calc |roundedTaylorRecipDelta roundOp x (k + 1) i - qR ^ (k + 1)|
          ≤ δ + (δ * ∑ m ∈ Finset.range k, (ρ + δ) ^ m) * (ρ + δ) := by
            rw [hdecomp]; refine (abs_add_le _ _).trans (add_le_add (hround _ i) ?_)
            rw [abs_mul]; exact mul_le_mul ih hqR (abs_nonneg _) (by positivity)
        _ = δ * ∑ m ∈ Finset.range (k + 1), (ρ + δ) ^ m := by rw [← hshift_sum, ← hsum_comm]; ring
  have hy_add : ∀ M : ℕ, |roundedTaylorRecipIter roundOp x M i -
      ∑ m ∈ Finset.range (M + 1), roundedTaylorRecipDelta roundOp x m i| ≤ (M : ℝ) * δ := by
    intro M; induction M with
    | zero => simp [roundedTaylorRecipIter, roundedTaylorRecipDelta]
    | succ M ih =>
      have hdecomp : roundedTaylorRecipIter roundOp x (M + 1) i -
          ∑ m ∈ Finset.range (M + 2), roundedTaylorRecipDelta roundOp x m i =
          (roundOp (roundedTaylorRecipIter roundOp x M +
              roundedTaylorRecipDelta roundOp x (M + 1)) i -
            (roundedTaylorRecipIter roundOp x M i +
              roundedTaylorRecipDelta roundOp x (M + 1) i)) +
          (roundedTaylorRecipIter roundOp x M i -
            ∑ m ∈ Finset.range (M + 1), roundedTaylorRecipDelta roundOp x m i) := by
        rw [Finset.sum_range_succ]; simp only [roundedTaylorRecipIter]; ring
      calc |roundedTaylorRecipIter roundOp x (M + 1) i -
              ∑ m ∈ Finset.range (M + 2), roundedTaylorRecipDelta roundOp x m i|
          ≤ δ + (M : ℝ) * δ := by
            rw [hdecomp]; exact (abs_add_le _ _).trans (add_le_add (hround _ i) ih)
        _ = ((M + 1 : ℕ) : ℝ) * δ := by push_cast; ring
  have h2 : |∑ m ∈ Finset.range (K + 1), roundedTaylorRecipDelta roundOp x m i -
      ∑ m ∈ Finset.range (K + 1), qR ^ m| ≤
      (∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (k + 1), (ρ + δ) ^ m) * δ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', roundedTaylorRecipDelta, pow_zero,
      sub_self, add_zero]
    calc |∑ k ∈ Finset.range K, (roundedTaylorRecipDelta roundOp x (k + 1) i - qR ^ (k + 1))|
        ≤ ∑ k ∈ Finset.range K, δ * ∑ m ∈ Finset.range (k + 1), (ρ + δ) ^ m :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hd_bound (k + 1))
      _ = (∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (k + 1), (ρ + δ) ^ m) * δ := by
          rw [← Finset.mul_sum, mul_comm]
  have h3 : |∑ m ∈ Finset.range (K + 1), qR ^ m - taylorRecipPartialSum x K i| ≤
      (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (ρ + δ) ^ k) * δ := by
    rw [taylorRecipPartialSum_apply]
    change |∑ m ∈ Finset.range (K + 1), qR ^ m - ∑ m ∈ Finset.range (K + 1), q ^ m| ≤ _
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', pow_zero, pow_zero, sub_self, add_zero]
    calc |∑ k ∈ Finset.range K, (qR ^ (k + 1) - q ^ (k + 1))|
        ≤ ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (ρ + δ) ^ k * δ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            have hp := abs_pow_sub_pow_le (add_nonneg hρ0 hδ) hqR (hq.trans (by linarith)) (k + 1)
            simpa using hp.trans (mul_le_mul_of_nonneg_left hqqR (by positivity)))
      _ = (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (ρ + δ) ^ k) * δ := by rw [← Finset.sum_mul]
  have htot_num : |roundedTaylorRecipIter roundOp x K i - taylorRecipPartialSum x K i| ≤
      ((K : ℝ) + ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (k + 1), (ρ + δ) ^ m +
        ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (ρ + δ) ^ k) * δ := by
    have hsplit : roundedTaylorRecipIter roundOp x K i - taylorRecipPartialSum x K i =
        (roundedTaylorRecipIter roundOp x K i -
          ∑ m ∈ Finset.range (K + 1), roundedTaylorRecipDelta roundOp x m i) +
        (∑ m ∈ Finset.range (K + 1), roundedTaylorRecipDelta roundOp x m i -
          ∑ m ∈ Finset.range (K + 1), qR ^ m) +
        (∑ m ∈ Finset.range (K + 1), qR ^ m - taylorRecipPartialSum x K i) := by ring
    calc |roundedTaylorRecipIter roundOp x K i - taylorRecipPartialSum x K i|
        ≤ (K : ℝ) * δ + (∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (k + 1), (ρ + δ) ^ m) * δ +
          (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (ρ + δ) ^ k) * δ := by
          rw [hsplit]; exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
            (add_le_add (add_le_add (hy_add K) h2) h3)
      _ = ((K : ℝ) + ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (k + 1), (ρ + δ) ^ m +
            ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (ρ + δ) ^ k) * δ := by ring
  have hround_div : |taylorRecipApproxRounded roundOp x K i - taylorRecipApprox x K i| ≤
      ((K : ℝ) + ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (k + 1), (ρ + δ) ^ m +
        ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (ρ + δ) ^ k) * δ / tensorMean x := by
    rw [taylorRecipApproxRounded_apply, taylorRecipApprox_apply, ← sub_div, abs_div,
      abs_of_pos hmean]
    exact div_le_div_of_nonneg_right htot_num hmean.le
  have htrunc := abs_inv_sub_taylorRecipApprox_le hmean hρ1 hosc K i
  rw [abs_sub_comm] at htrunc
  calc |taylorRecipApproxRounded roundOp x K i - (x i)⁻¹|
      = |(taylorRecipApprox x K i - (x i)⁻¹) +
          (taylorRecipApproxRounded roundOp x K i - taylorRecipApprox x K i)| := by ring_nf
    _ ≤ ((1 - ρ) * tensorMean x)⁻¹ * ρ ^ (K + 1) +
          ((K : ℝ) + ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (k + 1), (ρ + δ) ^ m +
            ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (ρ + δ) ^ k) * δ / tensorMean x :=
        (abs_add_le _ _).trans (add_le_add htrunc hround_div)
/-- **Flagship 4b — Closed-Form Rational Perturbation Bound in the Contractive Regime
(`ρ + δ < 1`)**. -/
theorem abs_taylorRecipApproxRounded_sub_inv_le_of_add_lt_one
    {roundOp : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} {ρ δ : ℝ}
    (hmean : 0 < tensorMean x) (hρ0 : 0 ≤ ρ) (hδ : 0 ≤ δ) (hρδ : ρ + δ < 1)
    (hosc : ∀ j : ι, |x j - tensorMean x| ≤ ρ * tensorMean x)
    (hround : ∀ (z : ι → ℝ) (j : ι), |roundOp z j - z j| ≤ δ)
    (K : ℕ) (i : ι) :
    |taylorRecipApproxRounded roundOp x K i - (x i)⁻¹| ≤
      ((1 - ρ) * tensorMean x)⁻¹ * ρ ^ (K + 1) +
        ((K : ℝ) + (K : ℝ) / (1 - (ρ + δ)) + 1 / (1 - (ρ + δ)) ^ 2) * δ / tensorMean x := by
  have hρ1 : ρ < 1 := by linarith
  refine (abs_taylorRecipApproxRounded_sub_inv_le hmean hρ0 hρ1 hosc hδ hround K i).trans ?_
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hδ) hmean.le)
  have hgeom : ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1), (ρ + δ) ^ m ≤ 1 / (1 - (ρ + δ)) := fun k ↦ by
    rw [le_div_iff₀ (sub_pos.mpr hρδ), mul_comm, one_sub_mul_geom_sum]
    have hnn : 0 ≤ (ρ + δ) ^ (k + 1) := pow_nonneg (add_nonneg hρ0 hδ) (k + 1)
    linarith
  have hsum1 : ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (k + 1), (ρ + δ) ^ m ≤
      (K : ℝ) / (1 - (ρ + δ)) := by
    calc ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (k + 1), (ρ + δ) ^ m
        ≤ ∑ _k ∈ Finset.range K, 1 / (1 - (ρ + δ)) := Finset.sum_le_sum fun k _ ↦ hgeom k
      _ = (K : ℝ) / (1 - (ρ + δ)) := by simp [div_eq_mul_inv]
  have hsum2 := sum_mul_pow_le_inv_sq (add_nonneg hρ0 hδ) hρδ K
  linarith

end TaylorReciprocal

/-! ### 5. Non-degenerate rank-`2` benchmark witness on a `2 × 2` shallow-water grid -/

/-- Joint consistency witness on a `2 × 2` shallow-water grid: a non-constant shallow-water layer
thickness `h = H + η` (`η ≠ 0`, `∑ η = 0`, `0 < H`, `|η| ≤ (1 / 2) * H`) of genuine matrix rank `2`
admitting a rank-`2` 2D TT representation and converging geometrically to `h⁻¹`. -/
theorem exists_nonconstant_shallowWater_tt_benchmark :
    ∃ (H ρ : ℝ) (η : ((p : Fin 2) → Fin (![2, 2] p)) → ℝ),
      0 < H ∧ 0 ≤ ρ ∧ ρ < 1 ∧ η ≠ 0 ∧ (∑ idx, η idx = 0) ∧
      (∀ idx, |η idx| ≤ ρ * H) ∧
      TensorTrain.AdmitsTTWithRanks ![1, 2, 1] (fun idx ↦ H + η idx) ∧
      ∀ K : ℕ, ∀ idx,
        |(H + η idx)⁻¹ - taylorRecipApprox (fun j ↦ H + η j) K idx| ≤
          ((1 - ρ) * H)⁻¹ * ρ ^ (K + 1) := by
  let H : ℝ := 10; let ρ : ℝ := 1 / 2
  let G₁ : Matrix (Fin 2) (Fin 2) ℝ := ![![10, 1], ![10, -1]]
  let G₂ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![1, -1]]
  let η : ((p : Fin 2) → Fin (![2, 2] p)) → ℝ :=
    fun idx ↦ if (idx 0).1 = (idx 1).1 then 1 else -1
  let e : Fin 2 × Fin 2 ≃ ((p : Fin 2) → Fin (![2, 2] p)) :=
    { toFun := fun pq ↦ idx2D pq.1 pq.2, invFun := fun idx ↦ (idx 0, idx 1)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun idx ↦ (eq_idx2D idx).symm }
  have : Nonempty ((p : Fin 2) → Fin (![2, 2] p)) := ⟨idx2D 0 0⟩
  have hH : 0 < H := by norm_num [H]
  have hρ0 : 0 ≤ ρ := by norm_num [ρ]
  have hρ1 : ρ < 1 := by norm_num [ρ]
  have hη_ne : η ≠ 0 := fun h ↦ by
    have h0 := congr_fun h (idx2D 0 0); norm_num [η] at h0
  have hη_sum : ∑ idx, η idx = 0 := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    have h00 : η (e (0, 0)) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have h01 : η (e (0, 1)) = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    have h10 : η (e (1, 0)) = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    have h11 : η (e (1, 1)) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [h00, h01, h10, h11]; norm_num
  have hη_amp : ∀ idx, |η idx| ≤ ρ * H := fun idx ↦ by
    dsimp only [η]; split_ifs <;> norm_num [ρ, H]
  have hTT : TensorTrain.AdmitsTTWithRanks ![1, 2, 1] (fun idx ↦ H + η idx) := by
    have hmul : ∀ a b : Fin 2, H + (if a.1 = b.1 then (1 : ℝ) else -1) = (G₁ * G₂) a b := by
      intro a b
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> norm_num [H, G₁, G₂]
    have hfn : (fun idx : (p : Fin 2) → Fin (![2, 2] p) ↦ H + η idx) =
        fun idx ↦ (G₁ * G₂) (idx 0) (idx 1) := funext fun idx ↦ hmul (idx 0) (idx 1)
    rw [hfn]; exact admitsTTWithRanks_tt2DOfMatrices G₁ G₂
  exact ⟨H, ρ, η, hH, hρ0, hρ1, hη_ne, hη_sum, hη_amp, hTT, fun K idx ↦
    (shallowWaterDepth_recip_error_le hH hη_sum hρ0 hρ1 hη_amp K idx).1⟩

end Papers.arxiv_2408_03483
