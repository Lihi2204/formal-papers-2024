module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Lotter, Rosa Preiß, "Cyclic
   polytopes through the lens of iterated integrals", arXiv:2412.11283v1,
   https://arxiv.org/abs/2412.11283v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11283.LoopClosureAntipode

/-!
# Explicit Loop-Closure / Time-Reversal Invariants & Closed Triangle-Chain Signatures

Constructs the infinite sequence `symLoopWord d : ℕ → ShuffleTensorWords ℝ (StrongDual ℝ (ℝ^d))`
for `d ≥ 2`, proves `symLoopWord d m ∈ loopClosureInv d ⊓ timeRevInv d`, and evaluates closed
triangle-chain signatures needed by `AbundantInvariantsJacobian` to prove
`AlgebraicIndependent ℝ (symLoopWord d)` via the Jacobian matrix along `∂/∂y_j`.

## Main declarations

- `cycSum`: sum of all cyclic shifts of a word in `ShuffleTensorWords`.
- `rightClosureAdjoint_cycSum_mem_loopClosureInv`: `R*(cycSum w) ∈ loopClosureInv d`.
- `cycWordBase`, `symLoopWord`: explicit degree-`2m + 4` symmetrized loop-closure and
  time-reversal invariant words `R*(cycSum (0^(2m+2) 1^2)) + antipode(R*(cycSum ...))`.
- `symLoopWord_mem_loopClosureInv`, `symLoopWord_mem_timeRevInv`.
- `triPts`, `triChainPts`, `triPtsMvPoly`, `polygonalSignature_triPts_zerosOne`,
  `polygonalSignature_triPts_oneZeros`: exact triangle-chain signature formulas.

## Source correspondence

Supports the `d ≥ 2` algebraic independence step in `thm:abundant invariants` (L631–640) of
Felix Lotter and Rosa Preiß, *Cyclic polytopes through the lens of iterated integrals*
(`arXiv:2412.11283v1`, Le Matematiche 80(1), 2025, 365–385).

## Formalization Notes

`thm:abundant invariants` requires `2 ≤ d` (`d = 0, 1` fail; see
`README.md#formalization-notes` §8 and `thm_abundant_invariants_low_dim_false`).
-/

public section

namespace Papers.arxiv_2412_11283

open scoped BigOperators DirectSum TensorProduct
open PathSignature (polygonalSignature pathSignature pathSignature_lineMap
  isPiecewiseC1On_lineMap toConv_polygonalSignature_eq_listProd)
open TauCeti (ShuffleTensorWords TensorWords)
open TauCeti.ShuffleTensorWords (ofShuffle_add ofShuffle_smul ofShuffle_neg ofShuffle_one
  ofShuffle_zero ofShuffle_antipode antipode_antipode)

private abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Dual (d : ℕ) := StrongDual ℝ (Pt d)
private abbrev TW (d : ℕ) := TensorWords ℝ (Dual d)
private abbrev STW (d : ℕ) := ShuffleTensorWords ℝ (Dual d)

/-! ### 1. Cyclic word sums, `rightClosureAdjoint`, and `symLoopWord` -/

section CyclicWordSums

/-- Sum of all cyclic shifts `i ↦ w (i + r)` (`r : Fin k`) in `ShuffleTensorWords`. -/
noncomputable def cycSum {d k : ℕ} (w : Fin k → Fin d) :
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :=
  ∑ r : Fin k, shuffleWord d (fun i ↦ w (i + r))

/-- `ofShuffle` expansion of `cycSum w` as a sum of tensor words over cyclic shifts. -/
lemma ofShuffle_cycSum {d k : ℕ} (w : Fin k → Fin d) :
    (cycSum w).ofShuffle = ∑ r : Fin k, tensorWord d (fun i ↦ w (i + r)) := by
  change (ShuffleTensorWords.toShuffle ℝ _).symm _ = _
  rw [cycSum, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [ShuffleTensorWords.toShuffle_symm_apply, ofShuffle_shuffleWord]

/-- Convolution product formula evaluated on `tensorWord d u` via deconcatenation. -/
lemma convMul_tensorWord {d k : ℕ}
    (f g : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) →ₗ[ℝ] ℝ)
    (u : Fin k → Fin d) :
    (WithConv.toConv f * WithConv.toConv g).ofConv (tensorWord d u) =
      ∑ j : Fin (k + 1),
        f (TensorWords.of ℝ _ j.1
          (PiTensorProduct.tprod ℝ fun i : Fin j.1 ↦ coordDual d (u (Fin.castLE (by omega) i)))) *
        g (TensorWords.of ℝ _ (k - j.1)
          (PiTensorProduct.tprod ℝ fun i : Fin (k - j.1) ↦
            coordDual d (u ⟨j.1 + i.1, by omega⟩))) := by
  rw [WithConv.ofConv_toConv, LinearMap.convMul_apply, TensorWords.comul_eq_deconcatenation,
    tensorWord_def, TensorWords.deconcatenation_of, TensorWords.deconcatenationComponent_tprod]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]

private lemma of_tprod_fin_cast {d a b : ℕ} (h : a = b) (f : Fin a → Fin d) (g : Fin b → Fin d)
    (hfg : ∀ i : Fin a, f i = g (Fin.cast h i)) :
    TensorWords.of ℝ (Dual d) a (PiTensorProduct.tprod ℝ fun i ↦ coordDual d (f i)) =
      TensorWords.of ℝ (Dual d) b (PiTensorProduct.tprod ℝ fun i ↦ coordDual d (g i)) := by
  subst h
  exact TensorWords.of_tprod_congr ℝ _ fun i ↦ congrArg (coordDual d) (hfg i)

/-- Convolution multiplication pairs commutatively against `cycSum w`. -/
theorem cycSum_convMul_comm {d k : ℕ} (w : Fin k → Fin d)
    (f g : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) →ₗ[ℝ] ℝ) :
    (WithConv.toConv f * WithConv.toConv g).ofConv (cycSum w).ofShuffle =
      (WithConv.toConv g * WithConv.toConv f).ofConv (cycSum w).ofShuffle := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ofShuffle_cycSum]
  have : NeZero k := ⟨by omega⟩
  rw [ofShuffle_cycSum, map_sum, map_sum]
  simp_rw [convMul_tensorWord]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin (k + 1))) _ _ fun j ↦ ?_
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp j.isLt) with hj | hj
  · have hj_last : j = Fin.last k := Fin.ext hj
    subst hj_last
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrl : (Fin.revPerm (Fin.last k)).1 = 0 := by
      rw [Fin.revPerm_apply, Fin.rev_last]; rfl
    have hrl2 : k - (Fin.last k).1 = 0 := by simp
    have hrl3 : k - (Fin.revPerm (Fin.last k)).1 = k := by rw [hrl, Nat.sub_zero]
    rw [mul_comm]
    congr 2
    · exact of_tprod_fin_cast (hrl2.trans hrl.symm) _ _ fun i ↦ Fin.elim0 (Fin.cast hrl2 i)
    · refine of_tprod_fin_cast (by simp) _ _ fun i ↦ congrArg w (Fin.ext ?_)
      simp [Fin.val_cast]
  · refine Fintype.sum_equiv (Equiv.addRight (⟨j.1, hj⟩ : Fin k)) _ _ fun r ↦ ?_
    have hrev : (Fin.revPerm j).1 = k - j.1 := by
      rw [Fin.revPerm_apply, Fin.val_rev]; omega
    have hsub1 : j.1 = k - (Fin.revPerm j).1 := by rw [hrev]; omega
    have hsub2 : k - j.1 = (Fin.revPerm j).1 := hrev.symm
    have haddR : (Equiv.addRight (⟨j.1, hj⟩ : Fin k) r).1 = (r.1 + j.1) % k := by
      change (r + ⟨j.1, hj⟩).1 = _; simp [Fin.val_add]
    rw [mul_comm]
    congr 2
    · refine of_tprod_fin_cast hsub2 _ _ fun i ↦ congrArg w (Fin.ext ?_)
      simp only [Fin.val_add, Fin.val_castLE, Fin.val_cast, haddR]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    · refine of_tprod_fin_cast hsub1 _ _ fun i ↦ congrArg w (Fin.ext ?_)
      simp only [Fin.val_add, Fin.val_castLE, Fin.val_cast, haddR, hrev]
      conv_rhs =>
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show k - j.1 + i.1 + (r.1 + j.1) = k + (i.1 + r.1) by omega, Nat.add_mod_left]

private lemma toConv_lineMap_self {d : ℕ} (v : Pt d) :
    WithConv.toConv (pathSignature (AffineMap.lineMap v v) 0 1) = 1 := by
  refine WithConv.ext (TensorWords.linearMap_ext ℝ _ fun k φ ↦ ?_)
  rw [WithConv.ofConv_toConv, LinearMap.convOne_def, WithConv.ofConv_toConv, LinearMap.comp_apply,
    Algebra.linearMap_apply, Algebra.algebraMap_self, RingHom.id_apply, pathSignature_lineMap,
    TensorWords.counit_eq_counit]
  rcases k with _ | k
  · rw [Fin.prod_univ_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
      show TensorWords.of ℝ _ 0 (PiTensorProduct.tprod ℝ φ) = 1 from by
        rw [TensorWords.one_eq_of_zero]; exact TensorWords.of_tprod_congr ℝ _ fun i ↦ i.elim0,
      TensorWords.counit_one]
  · simp [sub_self, TensorWords.counit_of_of_ne_zero ℝ _ k.succ_ne_zero]

private lemma evalSignature_concatPath_conv {d : ℕ} {X Y : ℝ → Pt d}
    (hX : TauCeti.IsPiecewiseC1On X 0 1) (hY : TauCeti.IsPiecewiseC1On Y 0 1)
    (hglue : X 1 = Y 0) (w : TW d) :
    evalSignature d (concatPath X Y) w =
      (WithConv.toConv (pathSignature X 0 1) * WithConv.toConv (pathSignature Y 0 1)).ofConv w := by
  rw [chen_identity hX hY hglue, WithConv.ofConv_toConv, LinearMap.convMul_apply,
    TensorWords.comul_eq_deconcatenation]

private lemma evalSignature_rightClosureAdjoint_of_closed {d : ℕ} {Z : ℝ → Pt d}
    (hZ : TauCeti.IsPiecewiseC1On Z 0 1) (hclosed : Z 1 = Z 0) (u : STW d) :
    evalSignature d Z (rightClosureAdjoint d u).ofShuffle = evalSignature d Z u.ofShuffle := by
  rw [← evalSignature_concatPath_rightClosure hZ,
    evalSignature_concatPath_conv hZ (isPiecewiseC1On_lineMap _ _ 0 1)
      (AffineMap.lineMap_apply_zero _ _).symm,
    hclosed, toConv_lineMap_self, mul_one, WithConv.ofConv_toConv, evalSignature_def]

private lemma evalSignature_leftClosureAdjoint_of_closed {d : ℕ} {Z : ℝ → Pt d}
    (hZ : TauCeti.IsPiecewiseC1On Z 0 1) (hclosed : Z 1 = Z 0) (u : STW d) :
    evalSignature d Z (leftClosureAdjoint d u).ofShuffle = evalSignature d Z u.ofShuffle := by
  rw [← evalSignature_concatPath_leftClosure hZ,
    evalSignature_concatPath_conv (isPiecewiseC1On_lineMap _ _ 0 1) hZ
      (AffineMap.lineMap_apply_one _ _),
    hclosed, toConv_lineMap_self, one_mul, WithConv.ofConv_toConv, evalSignature_def]

/-- `R* (cycSum w)` lies in `loopClosureInv d` for every word `w`. -/
theorem rightClosureAdjoint_cycSum_mem_loopClosureInv {d k : ℕ} (w : Fin k → Fin d) :
    rightClosureAdjoint d (cycSum w) ∈ loopClosureInv d := by
  rw [mem_loopClosureInv_iff_adjoint]
  constructor
  · refine eq_of_forall_evalSignature_eq fun X hX ↦ ?_
    let Y : ℝ → Pt d := AffineMap.lineMap (X 1) (X 0)
    have hY : TauCeti.IsPiecewiseC1On Y 0 1 := isPiecewiseC1On_lineMap (X 1) (X 0) 0 1
    have hglue : X 1 = Y 0 := (AffineMap.lineMap_apply_zero (X 1) (X 0)).symm
    have hc : TauCeti.IsPiecewiseC1On (PathSignature.pathConcat X Y) 0 1 :=
      PathSignature.isPiecewiseC1On_pathConcat hX hY hglue
    have hcl : PathSignature.pathConcat X Y 1 = PathSignature.pathConcat X Y 0 := by
      rw [PathSignature.pathConcat_one, PathSignature.pathConcat_zero]
      exact AffineMap.lineMap_apply_one (X 1) (X 0)
    have heq (u : STW d) : evalSignature d (concatPath X Y) u.ofShuffle =
        evalSignature d (PathSignature.pathConcat X Y) u.ofShuffle := by
      rw [evalSignature_concatPath_conv hX hY hglue, evalSignature_def,
        ← PathSignature.toConv_pathSignature_pathConcat hX hY hglue, WithConv.ofConv_toConv]
    rw [← evalSignature_concatPath_rightClosure hX, heq,
      evalSignature_rightClosureAdjoint_of_closed hc hcl, ← heq,
      evalSignature_concatPath_rightClosure hX]
  · refine eq_of_forall_evalSignature_eq fun X hX ↦ ?_
    let Y : ℝ → Pt d := AffineMap.lineMap (X 1) (X 0)
    have hY : TauCeti.IsPiecewiseC1On Y 0 1 := isPiecewiseC1On_lineMap (X 1) (X 0) 0 1
    have hglue : Y 1 = X 0 := AffineMap.lineMap_apply_one (X 1) (X 0)
    have hglue' : X 1 = Y 0 := (AffineMap.lineMap_apply_zero (X 1) (X 0)).symm
    have hc : TauCeti.IsPiecewiseC1On (PathSignature.pathConcat Y X) 0 1 :=
      PathSignature.isPiecewiseC1On_pathConcat hY hX hglue
    have hcl : PathSignature.pathConcat Y X 1 = PathSignature.pathConcat Y X 0 := by
      rw [PathSignature.pathConcat_one, PathSignature.pathConcat_zero]
      exact (AffineMap.lineMap_apply_zero (X 1) (X 0)).symm
    have heq (u : STW d) : evalSignature d (concatPath Y X) u.ofShuffle =
        evalSignature d (PathSignature.pathConcat Y X) u.ofShuffle := by
      rw [evalSignature_concatPath_conv hY hX hglue, evalSignature_def,
        ← PathSignature.toConv_pathSignature_pathConcat hY hX hglue, WithConv.ofConv_toConv]
    rw [← evalSignature_concatPath_leftClosure hX, heq,
      evalSignature_rightClosureAdjoint_of_closed hc hcl, ← heq,
      ← evalSignature_concatPath_rightClosure hX, evalSignature_concatPath_conv hY hX hglue,
      evalSignature_concatPath_conv hX hY hglue', cycSum_convMul_comm]

/-- Generator word `0^(2m+2) 1^2` of length `2m + 4` over `Fin d` (`2 ≤ d`). -/
def cycWordBase (d m : ℕ) (hd : 2 ≤ d) : Fin (2 * m + 4) → Fin d :=
  fun i ↦ if i.1 < 2 * m + 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩

/-- Pointwise formula for `cycWordBase d m hd`. -/
lemma cycWordBase_apply (d m : ℕ) (hd : 2 ≤ d) (i : Fin (2 * m + 4)) :
    cycWordBase d m hd i = if i.1 < 2 * m + 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩ := by rfl

private lemma cycWordBase_symm (d m : ℕ) (hd : 2 ≤ d) (x : Fin (2 * m + 4)) :
    cycWordBase d m hd (⟨2 * m + 1, by omega⟩ - x) = cycWordBase d m hd x := by
  let a : Fin (2 * m + 4) := ⟨2 * m + 1, by omega⟩
  let p2 : Fin (2 * m + 4) := ⟨2 * m + 2, by omega⟩
  let p3 : Fin (2 * m + 4) := ⟨2 * m + 3, by omega⟩
  have hsum : p2 + p3 = a := Fin.ext (by
    simp only [Fin.val_add, p2, p3, a]
    rw [show 2 * m + 2 + (2 * m + 3) = (2 * m + 4) + (2 * m + 1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])
  have hp3 : a - p2 = p3 := by rw [← hsum, add_sub_cancel_left]
  have hp2 : a - p3 = p2 := by rw [← hsum, add_sub_cancel_right]
  have hx_lt (z : Fin (2 * m + 4)) : ¬ z.1 < 2 * m + 2 ↔ z = p2 ∨ z = p3 := by
    have hz := z.isLt
    constructor
    · intro hnot
      rcases (by omega : z.1 = 2 * m + 2 ∨ z.1 = 2 * m + 3) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    · rintro (rfl | rfl) <;> dsimp [p2, p3] <;> omega
  dsimp only [cycWordBase]
  by_cases h1 : x = p2
  · have hsub : a - x = p3 := h1 ▸ hp3
    have hn1 : ¬ x.1 < 2 * m + 2 := (hx_lt x).mpr (Or.inl h1)
    have hn2 : ¬ (a - x).1 < 2 * m + 2 := (hx_lt (a - x)).mpr (Or.inr hsub)
    rw [ite_eq_right hn1, ite_eq_right hn2]
  · by_cases h2 : x = p3
    · have hsub : a - x = p2 := h2 ▸ hp2
      have hn1 : ¬ x.1 < 2 * m + 2 := (hx_lt x).mpr (Or.inr h2)
      have hn2 : ¬ (a - x).1 < 2 * m + 2 := (hx_lt (a - x)).mpr (Or.inl hsub)
      rw [ite_eq_right hn1, ite_eq_right hn2]
    · have hy1 : a - x ≠ p2 := fun h ↦
        h2 ((sub_sub_cancel a x).symm.trans ((congrArg (a - ·) h).trans hp3))
      have hy2 : a - x ≠ p3 := fun h ↦
        h1 ((sub_sub_cancel a x).symm.trans ((congrArg (a - ·) h).trans hp2))
      have hlt1 : x.1 < 2 * m + 2 := by_contra fun h ↦ by
        rcases (hx_lt x).mp h with rfl | rfl <;> contradiction
      have hlt2 : (a - x).1 < 2 * m + 2 := by_contra fun h ↦ by
        rcases (hx_lt (a - x)).mp h with h' | h' <;> contradiction
      rw [ite_eq_left hlt1, ite_eq_left hlt2]

private lemma antipode_cycSum_cycWordBase (d m : ℕ) (hd : 2 ≤ d) :
    TauCeti.ShuffleTensorWords.antipode ℝ _ (cycSum (cycWordBase d m hd)) =
      cycSum (cycWordBase d m hd) := by
  apply ShuffleTensorWords.ext
  rw [ofShuffle_antipode, ofShuffle_cycSum, map_sum]
  let p2 : Fin (2 * m + 4) := ⟨2 * m + 2, by omega⟩
  refine Fintype.sum_equiv (Equiv.subLeft p2) _ _ fun r ↦ ?_
  rw [tensorWord_def, TensorWords.antipode_of, PiTensorProduct.reindex_tprod,
    (Even.neg_one_pow ⟨m + 2, by omega⟩), one_smul, tensorWord_def]
  refine TensorWords.of_tprod_congr ℝ _ fun i ↦ congrArg (coordDual d) ?_
  rw [Equiv.subLeft_apply, Fin.revPerm_symm, Fin.revPerm_apply]
  have hrev_add : i.rev + i = ⟨2 * m + 3, by omega⟩ := Fin.ext (by
    have hv := i.isLt
    simp only [Fin.val_add, Fin.val_rev]
    rw [show 2 * m + 4 - (i.1 + 1) + i.1 = 2 * m + 3 by omega, Nat.mod_eq_of_lt (by omega)])
  have hp_add : (⟨2 * m + 3, by omega⟩ : Fin (2 * m + 4)) + p2 = ⟨2 * m + 1, by omega⟩ :=
    Fin.ext (by
      simp only [Fin.val_add, p2]
      rw [show 2 * m + 3 + (2 * m + 2) = (2 * m + 4) + (2 * m + 1) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])
  have hid : i.rev + r = ⟨2 * m + 1, by omega⟩ - (i + (p2 - r)) := by
    apply eq_sub_of_add_eq
    calc i.rev + r + (i + (p2 - r))
        = (i.rev + i) + (r + (p2 - r)) := by abel
      _ = ⟨2 * m + 3, by omega⟩ + p2 := by rw [hrev_add, add_sub_cancel]
      _ = ⟨2 * m + 1, by omega⟩ := hp_add
  rw [hid, cycWordBase_symm]

/-- Explicit sequence `symLoopWord d m` (`d ≥ 2`) in `loopClosureInv d ⊓ timeRevInv d`. -/
noncomputable def symLoopWord (d m : ℕ) :
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :=
  if hd : 2 ≤ d then
    let v := rightClosureAdjoint d (cycSum (cycWordBase d m hd))
    v + TauCeti.ShuffleTensorWords.antipode ℝ _ v
  else 0

/-- Every `symLoopWord d m` lies in `loopClosureInv d`. -/
theorem symLoopWord_mem_loopClosureInv (d m : ℕ) : symLoopWord d m ∈ loopClosureInv d := by
  by_cases hd : 2 ≤ d
  · simp only [symLoopWord, dite_eq_left hd]
    have hv := rightClosureAdjoint_cycSum_mem_loopClosureInv (cycWordBase d m hd)
    exact (loopClosureInv d).add_mem hv (antipode_mem_loopClosureInv hv)
  · simp only [symLoopWord, dite_eq_right hd]
    exact (loopClosureInv d).zero_mem

/-- Every `symLoopWord d m` lies in `timeRevInv d`. -/
theorem symLoopWord_mem_timeRevInv (d m : ℕ) : symLoopWord d m ∈ timeRevInv d := by
  by_cases hd : 2 ≤ d
  · simp only [symLoopWord, dite_eq_left hd, mem_timeRevInv_iff, map_add, antipode_antipode,
      add_comm]
  · simp only [symLoopWord, dite_eq_right hd]
    exact (timeRevInv d).zero_mem

/-- On a closed polygonal loop `x (Fin.last n) = x 0`, `symLoopWord d m` evaluates to
`2 * S(x)(cycSum (cycWordBase d m hd))`. -/
lemma polygonalSignature_symLoopWord_of_closed {d n m : ℕ} (hd : 2 ≤ d)
    {x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} (hx : x (Fin.last n) = x 0) :
    polygonalSignature x (symLoopWord d m).ofShuffle =
      2 * polygonalSignature x (cycSum (cycWordBase d m hd)).ofShuffle := by
  let u := cycSum (cycWordBase d m hd)
  let v := rightClosureAdjoint d u
  have hsym : symLoopWord d m = v + TauCeti.ShuffleTensorWords.antipode ℝ _ v := by
    simp only [symLoopWord, dite_eq_left hd, v, u]
  have hanti : TauCeti.ShuffleTensorWords.antipode ℝ _ v = leftClosureAdjoint d u := by
    dsimp only [v]
    rw [antipode_rightClosureAdjoint, antipode_cycSum_cycWordBase]
  have hZ := PathSignature.isPiecewiseC1On_polygonalPath x
  have hcl : PathSignature.polygonalPath x 1 = PathSignature.polygonalPath x 0 := by
    simp only [PathSignature.polygonalPath_one, PathSignature.polygonalPath_zero, hx]
  rw [hsym, ofShuffle_add, map_add, hanti, PathSignature.polygonalSignature_def,
    ← evalSignature_def, ← evalSignature_def, evalSignature_rightClosureAdjoint_of_closed hZ hcl,
    evalSignature_leftClosureAdjoint_of_closed hZ hcl, evalSignature_def,
    ← PathSignature.polygonalSignature_def]
  ring

end CyclicWordSums

/-! ### 2. Closed triangle chains and exact signature evaluation -/

section TriangleChains

/-- Closed right triangle `(0, T e₀, T e₀ + y e₁, 0)` in `ℝ^d` (`2 ≤ d`). -/
noncomputable def triPts {d : ℕ} (hd : 2 ≤ d) (T y : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin d) :=
  ![0, T • EuclideanSpace.single ⟨0, by omega⟩ 1,
    T • EuclideanSpace.single ⟨0, by omega⟩ 1 + y • EuclideanSpace.single ⟨1, by omega⟩ 1, 0]

/-- Starting vertex of `triPts hd T y` is `0`. -/
lemma triPts_zero {d : ℕ} (hd : 2 ≤ d) (T y : ℝ) : triPts hd T y 0 = 0 := by rfl

/-- Terminal vertex of `triPts hd T y` is `0` (closed loop). -/
lemma triPts_last {d : ℕ} (hd : 2 ≤ d) (T y : ℝ) : triPts hd T y (Fin.last 3) = 0 := by rfl

private lemma prod_neg_tail_eq {d k j : ℕ} (hj : j ≤ k) (φ : Fin k → Dual d) (a b : Pt d) :
    (∏ r : Fin (k - j), φ ⟨j + r.1, by have := r.isLt; omega⟩ (a - b)) =
      (-1 : ℝ) ^ (k - j) *
        ∏ r : Fin (k - j), φ ⟨j + r.1, by have := r.isLt; omega⟩ (b - a) := by
  rw [show (fun r : Fin (k - j) ↦ φ ⟨j + r.1, by have := r.isLt; omega⟩ (a - b)) =
    fun r ↦ (-1 : ℝ) * φ ⟨j + r.1, by have := r.isLt; omega⟩ (b - a) from funext fun r ↦ by
      rw [← neg_sub b a, map_neg]; ring,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma prod_split_eq {d k j : ℕ} (hj : j ≤ k) (φ : Fin k → Dual d) (v : Pt d) :
    (∏ r : Fin j, φ (Fin.castLE hj r) v) *
      (∏ r : Fin (k - j), φ ⟨j + r.1, by have := r.isLt; omega⟩ v) =
      ∏ i : Fin k, φ i v := by
  have h1 := Fin.prod_univ_add (fun i : Fin (j + (k - j)) ↦
    φ ⟨i.1, by have := i.isLt; omega⟩ v) (a := j) (b := k - j)
  have h2 : (∏ i : Fin (j + (k - j)), φ ⟨i.1, by have := i.isLt; omega⟩ v) =
      ∏ i : Fin k, φ i v :=
    Fintype.prod_equiv (finCongr (Nat.add_sub_cancel' hj)) _ _
      fun i ↦ congrArg (fun idx ↦ φ idx v) (Fin.ext rfl)
  rw [← h2, h1]; rfl

private lemma lineMap_pair_term {d k : ℕ} (j : Fin (k + 1)) (φ : Fin k → Dual d) (a b : Pt d) :
    ((j.1.factorial : ℝ)⁻¹ * ∏ r : Fin j.1, φ (Fin.castLE (Nat.lt_succ_iff.mp j.isLt) r) (b - a)) *
      (((k - j.1).factorial : ℝ)⁻¹ *
        ∏ r : Fin (k - j.1),
          φ ⟨j.1 + r.1, by have := Nat.lt_succ_iff.mp j.isLt; have := r.isLt; omega⟩ (a - b)) =
      ((k.factorial : ℝ)⁻¹ * ∏ i : Fin k, φ i (b - a)) *
        ((k.choose j.1 : ℝ) * (-1 : ℝ) ^ (k - j.1)) := by
  have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.isLt
  rw [prod_neg_tail_eq hj φ a b]
  have hc : (k.choose j.1 : ℝ) * (k.factorial : ℝ)⁻¹ =
      (j.1.factorial : ℝ)⁻¹ * ((k - j.1).factorial : ℝ)⁻¹ := by
    have hk := Nat.choose_mul_factorial_mul_factorial hj
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hjf : (j.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.1)
    have hkjf : ((k - j.1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j.1))
    have hkr : (k.choose j.1 : ℝ) * (j.1.factorial : ℝ) * ((k - j.1).factorial : ℝ) =
        (k.factorial : ℝ) := by exact_mod_cast hk
    field_simp; linarith
  calc ((j.1.factorial : ℝ)⁻¹ * ∏ r : Fin j.1, φ (Fin.castLE hj r) (b - a)) *
        (((k - j.1).factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ (k - j.1) *
          ∏ r : Fin (k - j.1), φ ⟨j.1 + r.1, by have := r.isLt; omega⟩ (b - a)))
      = ((j.1.factorial : ℝ)⁻¹ * ((k - j.1).factorial : ℝ)⁻¹) *
          ((∏ r : Fin j.1, φ (Fin.castLE hj r) (b - a)) *
            ∏ r : Fin (k - j.1), φ ⟨j.1 + r.1, by have := r.isLt; omega⟩ (b - a)) *
          (-1 : ℝ) ^ (k - j.1) := by ring
    _ = ((k.choose j.1 : ℝ) * (k.factorial : ℝ)⁻¹) * (∏ i : Fin k, φ i (b - a)) *
          (-1 : ℝ) ^ (k - j.1) := by rw [← hc, prod_split_eq hj φ (b - a)]
    _ = ((k.factorial : ℝ)⁻¹ * ∏ i : Fin k, φ i (b - a)) *
          ((k.choose j.1 : ℝ) * (-1 : ℝ) ^ (k - j.1)) := by ring

/-- Reversing a single linear segment yields the convolution inverse in `WithConv`. -/
lemma toConv_pathSignature_lineMap_pair {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    WithConv.toConv (pathSignature (AffineMap.lineMap a b) 0 1) *
      WithConv.toConv (pathSignature (AffineMap.lineMap b a) 0 1) = 1 := by
  refine WithConv.ext (TensorWords.linearMap_ext ℝ _ fun k φ ↦ ?_)
  rw [WithConv.ofConv_toConv, LinearMap.convMul_apply, TensorWords.comul_eq_deconcatenation,
    TensorWords.deconcatenation_of, TensorWords.deconcatenationComponent_tprod,
    LinearMap.convOne_def, WithConv.ofConv_toConv, LinearMap.comp_apply, Algebra.linearMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, TensorWords.counit_eq_counit]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, pathSignature_lineMap]
  simp_rw [lineMap_pair_term, ← Finset.mul_sum]
  have hbin : ∑ j : Fin (k + 1), (k.choose j.1 : ℝ) * (-1 : ℝ) ^ (k - j.1) =
      if k = 0 then 1 else 0 := by
    rw [Fin.sum_univ_eq_sum_range fun j ↦ (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)]
    have hap := add_pow (1 : ℝ) (-1 : ℝ) k
    simp only [one_pow, one_mul] at hap
    rw [add_neg_cancel] at hap
    rcases k with _ | k
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [Finset.sum_congr rfl fun j _ ↦ mul_comm _ _, ← hap, zero_pow (Nat.succ_ne_zero k)]
  rw [hbin]
  rcases k with _ | k
  · simp [show TensorWords.of ℝ (Dual d) 0 (PiTensorProduct.tprod ℝ φ) = 1 from by
      rw [TensorWords.one_eq_of_zero]; exact TensorWords.of_tprod_congr ℝ _ fun i ↦ i.elim0,
      TensorWords.counit_one]
  · simp [TensorWords.counit_of_of_ne_zero ℝ _ k.succ_ne_zero]

private lemma toConv_polygonalSignature_triPts_zero {d : ℕ} (hd : 2 ≤ d) (T : ℝ) :
    WithConv.toConv (polygonalSignature (triPts hd T 0)) = 1 := by
  rw [toConv_polygonalSignature_eq_listProd, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
  have h0 : triPts hd T 0 (0 : Fin 3).castSucc = 0 := rfl
  have h1 : triPts hd T 0 (0 : Fin 3).succ = T • EuclideanSpace.single ⟨0, by omega⟩ 1 := rfl
  have h1' : triPts hd T 0 (1 : Fin 3).castSucc = T • EuclideanSpace.single ⟨0, by omega⟩ 1 := rfl
  have h2 : triPts hd T 0 (1 : Fin 3).succ = T • EuclideanSpace.single ⟨0, by omega⟩ 1 := by
    simp [triPts]
  have h2' : triPts hd T 0 (2 : Fin 3).castSucc = T • EuclideanSpace.single ⟨0, by omega⟩ 1 := by
    simp [triPts]
  have h3 : triPts hd T 0 (2 : Fin 3).succ = 0 := rfl
  change WithConv.toConv (pathSignature (AffineMap.lineMap (triPts hd T 0 (0 : Fin 3).castSucc)
      (triPts hd T 0 (0 : Fin 3).succ)) 0 1) *
    (WithConv.toConv (pathSignature (AffineMap.lineMap (triPts hd T 0 (1 : Fin 3).castSucc)
      (triPts hd T 0 (1 : Fin 3).succ)) 0 1) *
    WithConv.toConv (pathSignature (AffineMap.lineMap (triPts hd T 0 (2 : Fin 3).castSucc)
      (triPts hd T 0 (2 : Fin 3).succ)) 0 1)) = 1
  rw [h0, h1, h1', h2, h2', h3, toConv_lineMap_self, one_mul, toConv_pathSignature_lineMap_pair]

/-- Concatenated chain of `N` closed triangles `(0, t_q e₀, t_q e₀ + y_q e₁, 0)`. -/
noncomputable def triChainPts {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (t y : Fin N → ℝ) :
    Fin (3 * N + 1) → EuclideanSpace ℝ (Fin d) := fun idx ↦
  if h : idx.1 < 3 * N then
    if idx.1 % 3 = 1 then t ⟨idx.1 / 3, by omega⟩ • EuclideanSpace.single ⟨0, by omega⟩ 1
    else if idx.1 % 3 = 2 then
      t ⟨idx.1 / 3, by omega⟩ • EuclideanSpace.single ⟨0, by omega⟩ 1 +
        y ⟨idx.1 / 3, by omega⟩ • EuclideanSpace.single ⟨1, by omega⟩ 1
    else 0
  else 0

/-- Pointwise formula for `triChainPts`. -/
lemma triChainPts_apply {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (t y : Fin N → ℝ)
    (idx : Fin (3 * N + 1)) :
    triChainPts hd N t y idx =
      if h : idx.1 < 3 * N then
        if idx.1 % 3 = 1 then t ⟨idx.1 / 3, by omega⟩ • EuclideanSpace.single ⟨0, by omega⟩ 1
        else if idx.1 % 3 = 2 then
          t ⟨idx.1 / 3, by omega⟩ • EuclideanSpace.single ⟨0, by omega⟩ 1 +
            y ⟨idx.1 / 3, by omega⟩ • EuclideanSpace.single ⟨1, by omega⟩ 1
        else 0
      else 0 := by rfl

/-- Starting vertex of `triChainPts` is `0`. -/
lemma triChainPts_zero {d N : ℕ} (hd : 2 ≤ d) (t y : Fin N → ℝ) :
    triChainPts hd N t y 0 = 0 := by
  change (if h : (0 : Fin (3 * N + 1)).1 < 3 * N then _ else _) = 0
  split_ifs <;> simp at *

/-- Terminal vertex of `triChainPts` is `0` (closed loop). -/
lemma triChainPts_last {d N : ℕ} (hd : 2 ≤ d) (t y : Fin N → ℝ) :
    triChainPts hd N t y (Fin.last (3 * N)) = 0 := by
  dsimp [triChainPts]; exact dite_eq_right (by simp)

private lemma listProd_ofFn_add {M : Type*} [Monoid M] (a : ℕ) :
    ∀ (b : ℕ) (f : Fin (a + b) → M),
      (List.ofFn f).prod =
        (List.ofFn (fun i : Fin a ↦ f (Fin.castAdd b i))).prod *
          (List.ofFn (fun j : Fin b ↦ f (Fin.natAdd a j))).prod
  | 0, f => by simp
  | b + 1, f => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one]
    have ih := listProd_ofFn_add a b (fun i : Fin (a + b) ↦ f i.castSucc)
    change (List.ofFn (fun i : Fin (a + b) ↦ f i.castSucc)).prod * f (Fin.last (a + b)) = _
    rw [ih, mul_assoc]
    have h1 : (List.ofFn fun i : Fin a ↦ f (Fin.castAdd b i).castSucc).prod =
        (List.ofFn fun i : Fin a ↦ f (Fin.castAdd (b + 1) i)).prod := by
      congr 2
    have h2 : (List.ofFn fun j : Fin b ↦ f (Fin.natAdd a j).castSucc).prod =
        (List.ofFn fun j : Fin b ↦ f (Fin.natAdd a j.castSucc)).prod := by
      congr 2
    have h3 : f (Fin.last (a + b)) = f (Fin.natAdd a (Fin.last b)) :=
      congrArg f (Fin.ext rfl)
    rw [h1, h2, h3]
    conv_rhs =>
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one]

private lemma toConv_polygonalSignature_triChainPts {d : ℕ} (hd : 2 ≤ d) :
    ∀ (N : ℕ) (t y : Fin N → ℝ),
      WithConv.toConv (polygonalSignature (triChainPts hd N t y)) =
        (List.ofFn fun q : Fin N ↦
          WithConv.toConv (polygonalSignature (triPts hd (t q) (y q)))).prod
  | 0, t, y => by
    rw [List.ofFn_zero, List.prod_nil, toConv_polygonalSignature_eq_listProd, List.ofFn_zero,
      List.prod_nil]
  | N + 1, t, y => by
    have ih := toConv_polygonalSignature_triChainPts hd N (Fin.init t) (Fin.init y)
    have hinit : (List.ofFn fun i : Fin N ↦ WithConv.toConv (polygonalSignature
        (triPts hd (t i.castSucc) (y i.castSucc)))).prod =
        (List.ofFn fun q : Fin N ↦ WithConv.toConv (polygonalSignature
          (triPts hd (Fin.init t q) (Fin.init y q)))).prod := rfl
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, hinit, ← ih]
    rw [toConv_polygonalSignature_eq_listProd]
    have heq_all :
        (List.ofFn fun i : Fin (3 * (N + 1)) ↦ WithConv.toConv (pathSignature (AffineMap.lineMap
            (triChainPts hd (N + 1) t y i.castSucc)
            (triChainPts hd (N + 1) t y i.succ)) 0 1)).prod =
          (List.ofFn fun i : Fin (3 * N + 3) ↦ WithConv.toConv (pathSignature (AffineMap.lineMap
            (triChainPts hd (N + 1) t y ⟨i.1, by omega⟩)
            (triChainPts hd (N + 1) t y ⟨i.1 + 1, by omega⟩)) 0 1)).prod := by
      congr 1
    rw [heq_all, listProd_ofFn_add (3 * N) 3]
    congr 1
    · rw [toConv_polygonalSignature_eq_listProd]
      congr 2; funext i
      have hv (k : ℕ) (hk : k ≤ 3 * N) :
          triChainPts hd (N + 1) t y ⟨k, by omega⟩ =
            triChainPts hd N (Fin.init t) (Fin.init y) ⟨k, by omega⟩ := by
        rcases eq_or_lt_of_le hk with rfl | hlt
        · dsimp [triChainPts]
          rw [dite_eq_left (by omega), dite_eq_right (by omega)]
          have hm : (3 * N) % 3 = 0 := Nat.mul_mod_right 3 N
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · dsimp [triChainPts]
          rw [dite_eq_left (by omega : k < 3 * (N + 1)), dite_eq_left hlt]
          rfl
      have hcast (i : Fin (3 * N)) :
          (Fin.castAdd 3 i : Fin (3 * N + 3)).1 = i.1 := Fin.val_castAdd 3 i
      simp only [hcast]
      rw [hv i.1 (Nat.le_of_lt i.isLt), hv (i.1 + 1) i.isLt]; rfl
    · rw [toConv_polygonalSignature_eq_listProd]
      have hseg (r : Fin 3) :
          triChainPts hd (N + 1) t y ⟨3 * N + r.1, by omega⟩ = triPts hd (t (Fin.last N))
            (y (Fin.last N)) ⟨r.1, by omega⟩ := by
        fin_cases r
        · change triChainPts hd (N + 1) t y ⟨3 * N + 0, _⟩ = 0
          dsimp [triChainPts]
          rw [dite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        · dsimp [triChainPts, triPts]
          rw [dite_eq_left (by omega), ite_eq_left (by omega)]
          exact congrArg (fun q ↦ t q • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ))
            (Fin.ext (by change (3 * N + 1) / 3 = N; omega))
        · dsimp [triChainPts, triPts]
          rw [dite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          have hq : (⟨(3 * N + 2) / 3, by omega⟩ : Fin (N + 1)) = Fin.last N :=
            Fin.ext (by change (3 * N + 2) / 3 = N; omega)
          rw [hq]
      have hlast : triChainPts hd (N + 1) t y ⟨3 * N + 2 + 1, by omega⟩ =
          triPts hd (t (Fin.last N)) (y (Fin.last N)) 3 := by
        dsimp [triChainPts, triPts]; exact dite_eq_right (by omega)
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
        List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
        List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
        List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
      have h0 := hseg 0; have h1 := hseg 1; have h2 := hseg 2
      simp only [Fin.val_zero, add_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
      change WithConv.toConv (pathSignature (AffineMap.lineMap
          (triChainPts hd (N + 1) t y ⟨3 * N + 0, by omega⟩)
          (triChainPts hd (N + 1) t y ⟨3 * N + 0 + 1, by omega⟩)) 0 1) *
        (WithConv.toConv (pathSignature (AffineMap.lineMap
          (triChainPts hd (N + 1) t y ⟨3 * N + 1, by omega⟩)
          (triChainPts hd (N + 1) t y ⟨3 * N + 1 + 1, by omega⟩)) 0 1) *
        WithConv.toConv (pathSignature (AffineMap.lineMap
          (triChainPts hd (N + 1) t y ⟨3 * N + 2, by omega⟩)
          (triChainPts hd (N + 1) t y ⟨3 * N + 2 + 1, by omega⟩)) 0 1)) = _
      rw [show (⟨3 * N + 0, by omega⟩ : Fin (3 * (N + 1) + 1)) = ⟨3 * N, by omega⟩ from rfl,
        h0, h1, h2, hlast]
      rfl

private lemma listProd_ofFn_eq_of_eq_one {M : Type*} [Monoid M] :
    ∀ (N : ℕ) (i₀ : Fin N) (f : Fin N → M),
      (∀ i : Fin N, i ≠ i₀ → f i = 1) → (List.ofFn f).prod = f i₀
  | 0, i₀, _, _ => Fin.elim0 i₀
  | N + 1, i₀, f, hf => by
    rw [List.ofFn_succ, List.prod_cons]
    induction i₀ using Fin.cases with
    | zero =>
      have htail : (List.ofFn (fun i : Fin N ↦ f i.succ)).prod = 1 :=
        List.prod_eq_one fun x hx ↦ by
          obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hx
          exact hf j.succ (Fin.succ_ne_zero j)
      rw [htail, mul_one]
    | succ j =>
      rw [hf 0 (Fin.succ_ne_zero j).symm, one_mul]
      exact listProd_ofFn_eq_of_eq_one N j (fun k ↦ f k.succ) fun k hk ↦
        hf k.succ (fun h ↦ hk (Fin.succ_injective _ h))

private lemma listProd_ofFn_eq_mul_of_eq_one {M : Type*} [Monoid M] :
    ∀ (N : ℕ) (i₀ i₁ : Fin N), i₀ < i₁ → ∀ (f : Fin N → M),
      (∀ i : Fin N, i ≠ i₀ → i ≠ i₁ → f i = 1) → (List.ofFn f).prod = f i₀ * f i₁
  | 0, i₀, _, _, _, _ => Fin.elim0 i₀
  | N + 1, i₀, i₁, hlt, f, hf => by
    rw [List.ofFn_succ, List.prod_cons]
    induction i₀ using Fin.cases with
    | zero =>
      obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr hlt.ne'
      rw [listProd_ofFn_eq_of_eq_one N j₁ (fun k ↦ f k.succ) fun k hk ↦
        hf k.succ (Fin.succ_ne_zero k) (fun h ↦ hk (Fin.succ_injective _ h))]
    | succ j₀ =>
      obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr (lt_of_le_of_lt (Fin.zero_le j₀.succ) hlt).ne'
      rw [hf 0 (Fin.succ_ne_zero j₀).symm (Fin.succ_ne_zero j₁).symm, one_mul]
      exact listProd_ofFn_eq_mul_of_eq_one N j₀ j₁ (Fin.succ_lt_succ_iff.mp hlt) (fun k ↦ f k.succ)
        fun k hk0 hk1 ↦ hf k.succ (fun h ↦ hk0 (Fin.succ_injective _ h))
          (fun h ↦ hk1 (Fin.succ_injective _ h))

/-- Dropping a trailing `y = 0` triangle from `triChainPts` preserves the polygonal signature. -/
lemma toConv_polygonalSignature_triChainPts_drop_last {d N : ℕ} (hd : 2 ≤ d)
    (t y : Fin (N + 1) → ℝ) (hy : y (Fin.last N) = 0) :
    WithConv.toConv (polygonalSignature (triChainPts hd (N + 1) t y)) =
      WithConv.toConv (polygonalSignature (triChainPts hd N (Fin.init t) (Fin.init y))) := by
  rw [toConv_polygonalSignature_triChainPts, List.ofFn_succ', List.concat_eq_append,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one, hy,
    toConv_polygonalSignature_triPts_zero, mul_one, toConv_polygonalSignature_triChainPts]
  rfl

/-- If all `y q` vanish for `q ≠ 0`, `triChainPts` reduces to the first triangle. -/
lemma toConv_polygonalSignature_triChainPts_single_zero {d N : ℕ} (hd : 2 ≤ d)
    (hN : 1 ≤ N) (t y : Fin N → ℝ) (hy : ∀ q : Fin N, q.1 ≠ 0 → y q = 0) :
    WithConv.toConv (polygonalSignature (triChainPts hd N t y)) =
      WithConv.toConv (polygonalSignature (triPts hd (t ⟨0, hN⟩) (y ⟨0, hN⟩))) := by
  rw [toConv_polygonalSignature_triChainPts]
  exact listProd_ofFn_eq_of_eq_one N ⟨0, hN⟩ _ fun q hq ↦ by
    rw [hy q (fun h ↦ hq (Fin.ext h)), toConv_polygonalSignature_triPts_zero]

/-- If all `y q` vanish away from `0` and `j`, `triChainPts` reduces to the product of those two
triangles. -/
lemma toConv_polygonalSignature_triChainPts_two {d N : ℕ} (hd : 2 ≤ d)
    {j : Fin N} (hj : 0 < j.1) (t y : Fin N → ℝ)
    (hy : ∀ q : Fin N, q.1 ≠ 0 → q ≠ j → y q = 0) :
    WithConv.toConv (polygonalSignature (triChainPts hd N t y)) =
      WithConv.toConv (polygonalSignature (triPts hd (t ⟨0, by omega⟩) (y ⟨0, by omega⟩))) *
        WithConv.toConv (polygonalSignature (triPts hd (t j) (y j))) := by
  rw [toConv_polygonalSignature_triChainPts]
  exact listProd_ofFn_eq_mul_of_eq_one N ⟨0, by omega⟩ j (Fin.lt_def.mpr hj) _ fun q hq0 hqj ↦ by
    rw [hy q (fun h ↦ hq0 (Fin.ext h)) hqj, toConv_polygonalSignature_triPts_zero]

private noncomputable def triSegMv {d : ℕ} (s : Fin 3) (r : Fin d) :
    MvPolynomial (Fin 2) ℝ :=
  if s = 0 then if r.1 = 0 then MvPolynomial.X 0 else 0
  else if s = 1 then if r.1 = 1 then MvPolynomial.X 1 else 0
  else if r.1 = 0 then -MvPolynomial.X 0
  else if r.1 = 1 then -MvPolynomial.X 1
  else 0

private lemma eval_triSegMv {d : ℕ} (hd : 2 ≤ d) (T Y : ℝ) (s : Fin 3) (r : Fin d) :
    MvPolynomial.eval ![T, Y] (triSegMv s r) =
      (triPts hd T Y s.succ - triPts hd T Y s.castSucc) r := by
  fin_cases s <;> dsimp [triSegMv, triPts] <;>
    by_cases hr0 : r.1 = 0 <;> by_cases hr1 : r.1 = 1 <;>
    simp [Fin.ext_iff, Pi.single_apply, hr0, hr1]

/-- Bivariate polynomial in `T, Y` computing the `triPts` signature of `tensorWord d u`. -/
noncomputable def triPtsMvPoly {d k : ℕ} (u : Fin k → Fin d) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ c : { c : Fin 4 → Fin (k + 1) // Monotone c ∧ c 0 = 0 ∧ c (Fin.last 3) = Fin.last k },
    ∏ s : Fin 3,
      MvPolynomial.C ((Nat.factorial ((c.1 s.succ).1 - (c.1 s.castSucc).1) : ℝ)⁻¹) *
        ∏ m : Fin ((c.1 s.succ).1 - (c.1 s.castSucc).1),
          triSegMv s (u ⟨(c.1 s.castSucc).1 + m.1, by
            have h1 := c.2.1 (Fin.castSucc_le_succ s)
            have h2 := c.2.1 (Fin.le_last s.succ)
            rw [c.2.2.2] at h2; have := m.isLt
            simp only [Fin.le_def, Fin.val_last] at h1 h2; omega⟩)

/-- Evaluating `triPtsMvPoly u` at `(T, Y)` yields the polygonal signature along `triPts`. -/
lemma eval_triPtsMvPoly {d k : ℕ} (hd : 2 ≤ d) (T Y : ℝ) (u : Fin k → Fin d) :
    MvPolynomial.eval ![T, Y] (triPtsMvPoly u) =
      polygonalSignature (triPts hd T Y) (tensorWord d u) := by
  simp only [triPtsMvPoly, ← MvPolynomial.aeval_eq_eval, map_sum, map_prod, map_mul,
    MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  rw [tensorWord_def, PathSignature.pathSignature_polygonalPath_apply_eq_sum]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.prod_congr rfl fun s _ ↦ ?_
  congr 1; refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.aeval_eq_eval, eval_triSegMv, coordDual_apply]

/-- Number of entries in `u` with coordinate index `1`. -/
noncomputable def onesCount {d k : ℕ} (u : Fin k → Fin d) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ (u i).1 = 1).card

/-- Definitional unfolding lemma for `onesCount`. -/
lemma onesCount_def {d k : ℕ} (u : Fin k → Fin d) :
    onesCount u = (Finset.univ.filter fun i : Fin k ↦ (u i).1 = 1).card := by rfl

/-- Number of entries in `u` with coordinate index `0`. -/
noncomputable def zerosCount {d k : ℕ} (u : Fin k → Fin d) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ (u i).1 = 0).card

/-- Definitional unfolding lemma for `zerosCount`. -/
lemma zerosCount_def {d k : ℕ} (u : Fin k → Fin d) :
    zerosCount u = (Finset.univ.filter fun i : Fin k ↦ (u i).1 = 0).card := by rfl

/-- When `u` takes values only in `{0, 1}`, `triPtsMvPoly u` is a monomial
`r * X₀^(zerosCount u) * X₁^(onesCount u)`. -/
lemma triPtsMvPoly_eq_C_mul_pow {d k : ℕ} (hd : 2 ≤ d) (u : Fin k → Fin d)
    (hu : ∀ i, u i = ⟨0, by omega⟩ ∨ u i = ⟨1, by omega⟩) :
    ∃ r : ℝ, triPtsMvPoly u =
      MvPolynomial.C r * MvPolynomial.X 0 ^ zerosCount u * MvPolynomial.X 1 ^ onesCount u := by
  have hcut (c : { c : Fin 4 → Fin (k + 1) //
      Monotone c ∧ c 0 = 0 ∧ c (Fin.last 3) = Fin.last k }) :
      ∃ rc : ℝ, (∏ s : Fin 3,
          MvPolynomial.C ((Nat.factorial ((c.1 s.succ).1 - (c.1 s.castSucc).1) : ℝ)⁻¹) *
            ∏ m : Fin ((c.1 s.succ).1 - (c.1 s.castSucc).1),
              triSegMv s (u ⟨(c.1 s.castSucc).1 + m.1, by
                have h1' := c.2.1 (Fin.castSucc_le_succ s)
                have h2 := c.2.1 (Fin.le_last s.succ)
                rw [c.2.2.2] at h2; have := m.isLt
                simp only [Fin.le_def, Fin.val_last] at h1' h2; omega⟩)) =
        MvPolynomial.C rc * MvPolynomial.X 0 ^ zerosCount u * MvPolynomial.X 1 ^ onesCount u := by
    have hidx (s : Fin 3) (m : Fin ((c.1 s.succ).1 - (c.1 s.castSucc).1)) :
        ∃ a : ℝ, triSegMv s (u ⟨(c.1 s.castSucc).1 + m.1, by
          have h1' := c.2.1 (Fin.castSucc_le_succ s)
          have h2 := c.2.1 (Fin.le_last s.succ)
          rw [c.2.2.2] at h2; have := m.isLt
          simp only [Fin.le_def, Fin.val_last] at h1' h2; omega⟩) =
          MvPolynomial.C a *
            (if (u ⟨(c.1 s.castSucc).1 + m.1, by
                have h1' := c.2.1 (Fin.castSucc_le_succ s)
                have h2 := c.2.1 (Fin.le_last s.succ)
                rw [c.2.2.2] at h2; have := m.isLt
                simp only [Fin.le_def, Fin.val_last] at h1' h2; omega⟩).1 = 0
              then MvPolynomial.X 0 else MvPolynomial.X 1) := by
      let idx : Fin k := ⟨(c.1 s.castSucc).1 + m.1, by
        have h1' := c.2.1 (Fin.castSucc_le_succ s)
        have h2 := c.2.1 (Fin.le_last s.succ)
        rw [c.2.2.2] at h2; have := m.isLt
        simp only [Fin.le_def, Fin.val_last] at h1' h2; omega⟩
      change ∃ a : ℝ, triSegMv s (u idx) =
        MvPolynomial.C a * (if (u idx).1 = 0 then MvPolynomial.X 0 else MvPolynomial.X 1)
      rcases hu idx with hzero | hone
      · have hval0 : (u idx).1 = 0 := by rw [hzero]
        rw [ite_eq_left hval0]
        fin_cases s
        · exact ⟨1, by simp [triSegMv, hval0]⟩
        · exact ⟨0, by simp [triSegMv, hval0]⟩
        · exact ⟨-1, by simp [triSegMv, hval0]⟩
      · have hval1 : (u idx).1 = 1 := by rw [hone]
        have hne0 : (u idx).1 ≠ 0 := by omega
        rw [ite_eq_right hne0]
        fin_cases s
        · exact ⟨0, by simp [triSegMv, hval1]⟩
        · exact ⟨1, by simp [triSegMv, hval1]⟩
        · exact ⟨-1, by simp [triSegMv, hval1]⟩
    choose a ha using hidx
    have hprod_s (s : Fin 3) : ∃ b : ℝ,
        (MvPolynomial.C ((Nat.factorial ((c.1 s.succ).1 - (c.1 s.castSucc).1) : ℝ)⁻¹) *
          ∏ m : Fin ((c.1 s.succ).1 - (c.1 s.castSucc).1),
            triSegMv s (u ⟨(c.1 s.castSucc).1 + m.1, by
              have h1' := c.2.1 (Fin.castSucc_le_succ s)
              have h2 := c.2.1 (Fin.le_last s.succ)
              rw [c.2.2.2] at h2; have := m.isLt
              simp only [Fin.le_def, Fin.val_last] at h1' h2; omega⟩)) =
          MvPolynomial.C b *
            MvPolynomial.X 0 ^ ((Finset.univ.filter fun i : Fin k ↦
              (c.1 s.castSucc).1 ≤ i.1 ∧ i.1 < (c.1 s.succ).1 ∧ (u i).1 = 0).card) *
            MvPolynomial.X 1 ^ ((Finset.univ.filter fun i : Fin k ↦
              (c.1 s.castSucc).1 ≤ i.1 ∧ i.1 < (c.1 s.succ).1 ∧ (u i).1 = 1).card) := by
      simp_rw [ha, Finset.prod_mul_distrib, ← map_prod]
      let f0 : Fin ((c.1 s.succ).1 - (c.1 s.castSucc).1) → Fin k := fun m ↦
        ⟨(c.1 s.castSucc).1 + m.1, by
          have h1' := c.2.1 (Fin.castSucc_le_succ s)
          have h2 := c.2.1 (Fin.le_last s.succ)
          rw [c.2.2.2] at h2; have := m.isLt
          simp only [Fin.le_def, Fin.val_last] at h1' h2; omega⟩
      have hf0_inj : Function.Injective f0 := fun m₁ m₂ hm ↦
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val hm))
      have hcard0 : (Finset.univ.filter fun m : Fin ((c.1 s.succ).1 - (c.1 s.castSucc).1) ↦
          (u (f0 m)).1 = 0).card = (Finset.univ.filter fun i : Fin k ↦
            (c.1 s.castSucc).1 ≤ i.1 ∧ i.1 < (c.1 s.succ).1 ∧ (u i).1 = 0).card := by
        rw [← Finset.card_image_of_injective _ hf0_inj]
        congr 1; ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨m, hm, hm_eq⟩ ↦ ⟨hm_eq ▸ Nat.le_add_right _ _,
            hm_eq ▸ Nat.add_lt_of_lt_sub' m.isLt, hm_eq ▸ hm⟩,
          fun ⟨hle, hlt, hu0⟩ ↦ ⟨⟨i.1 - (c.1 s.castSucc).1, Nat.sub_lt_sub_right hle hlt⟩, by
            have heq : f0 ⟨i.1 - (c.1 s.castSucc).1, Nat.sub_lt_sub_right hle hlt⟩ = i :=
              Fin.ext (Nat.add_sub_of_le hle)
            rwa [heq], Fin.ext (Nat.add_sub_of_le hle)⟩⟩
      have hcard1 : (Finset.univ.filter fun m : Fin ((c.1 s.succ).1 - (c.1 s.castSucc).1) ↦
          (u (f0 m)).1 ≠ 0).card = (Finset.univ.filter fun i : Fin k ↦
            (c.1 s.castSucc).1 ≤ i.1 ∧ i.1 < (c.1 s.succ).1 ∧ (u i).1 = 1).card := by
        rw [← Finset.card_image_of_injective _ hf0_inj]
        congr 1; ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        have hu1 (z : Fin k) : (u z).1 ≠ 0 ↔ (u z).1 = 1 :=
          ⟨fun hnz ↦ (hu z).elim (fun h0' ↦ absurd (congrArg Fin.val h0') hnz)
              (fun h1' ↦ congrArg Fin.val h1'),
            fun h1' ↦ by omega⟩
        exact ⟨fun ⟨m, hm, hm_eq⟩ ↦ ⟨hm_eq ▸ Nat.le_add_right _ _,
            hm_eq ▸ Nat.add_lt_of_lt_sub' m.isLt, (hu1 i).mp (hm_eq ▸ hm)⟩,
          fun ⟨hle, hlt, hu1'⟩ ↦ ⟨⟨i.1 - (c.1 s.castSucc).1, Nat.sub_lt_sub_right hle hlt⟩, by
            have heq : f0 ⟨i.1 - (c.1 s.castSucc).1, Nat.sub_lt_sub_right hle hlt⟩ = i :=
              Fin.ext (Nat.add_sub_of_le hle)
            rw [heq]; exact (hu1 i).mpr hu1', Fin.ext (Nat.add_sub_of_le hle)⟩⟩
      have hpf : (∏ m : Fin ((c.1 s.succ).1 - (c.1 s.castSucc).1),
          if (u (f0 m)).1 = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ)
          else MvPolynomial.X 1) =
          MvPolynomial.X 0 ^ (Finset.univ.filter fun m ↦ (u (f0 m)).1 = 0).card *
          MvPolynomial.X 1 ^ (Finset.univ.filter fun m ↦ (u (f0 m)).1 ≠ 0).card := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun m ↦ (u (f0 m)).1 = 0)]
        congr 1
        · rw [Finset.prod_congr rfl fun m hm ↦ ite_eq_left (Finset.mem_filter.mp hm).2,
            Finset.prod_const]
        · rw [Finset.prod_congr rfl fun m hm ↦ ite_eq_right (Finset.mem_filter.mp hm).2,
            Finset.prod_const]
      refine ⟨((Nat.factorial ((c.1 s.succ).1 - (c.1 s.castSucc).1) : ℝ)⁻¹ * ∏ m, a s m), ?_⟩
      change MvPolynomial.C _ * (MvPolynomial.C (∏ m, a s m) * ∏ m, _) = _
      rw [hpf, hcard0, hcard1, map_mul]; ring
    choose b hb using hprod_s
    simp_rw [hb, Finset.prod_mul_distrib, ← map_prod]
    have hsum_card (p : Fin k → Prop) [DecidablePred p] :
        (∑ s : Fin 3, (Finset.univ.filter fun i : Fin k ↦
            (c.1 s.castSucc).1 ≤ i.1 ∧ i.1 < (c.1 s.succ).1 ∧ p i).card) =
          (Finset.univ.filter p).card := by
      have hdisj : ∀ s₁ s₂ : Fin 3, s₁ ≠ s₂ → Disjoint
          (Finset.univ.filter fun i : Fin k ↦
            (c.1 s₁.castSucc).1 ≤ i.1 ∧ i.1 < (c.1 s₁.succ).1 ∧ p i)
          (Finset.univ.filter fun i : Fin k ↦
            (c.1 s₂.castSucc).1 ≤ i.1 ∧ i.1 < (c.1 s₂.succ).1 ∧ p i) := by
        intro s₁ s₂ hne
        rw [Finset.disjoint_filter]
        intro i _ h1' h2'
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hle := Fin.le_def.mp (c.2.1 (Fin.succ_le_castSucc_iff.mpr hlt))
          omega
        · have hle := Fin.le_def.mp (c.2.1 (Fin.succ_le_castSucc_iff.mpr hlt))
          omega
      rw [← Finset.card_biUnion (fun s₁ _ s₂ _ hne ↦ hdisj s₁ s₂ hne)]
      congr 1; ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      refine ⟨fun ⟨s, _, _, hp⟩ ↦ hp, fun hp ↦ ?_⟩
      have hc0 : (c.1 (0 : Fin 3).castSucc).1 = 0 := congrArg Fin.val c.2.2.1
      have hc3 : (c.1 (2 : Fin 3).succ).1 = k := by
        simpa [Fin.last] using congrArg Fin.val c.2.2.2
      have hk := i.isLt
      have h01 : (0 : Fin 3).succ = (1 : Fin 3).castSucc := rfl
      have h12 : (1 : Fin 3).succ = (2 : Fin 3).castSucc := rfl
      rcases lt_or_ge i.1 (c.1 (0 : Fin 3).succ).1 with hi1 | hi1
      · exact ⟨0, hc0.symm ▸ Nat.zero_le _, hi1, hp⟩
      · rcases lt_or_ge i.1 (c.1 (1 : Fin 3).succ).1 with hi2 | hi2
        · exact ⟨1, h01 ▸ hi1, hi2, hp⟩
        · exact ⟨2, h12 ▸ hi2, hc3.symm ▸ hk, hp⟩
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum_card, hsum_card]
    exact ⟨∏ s : Fin 3, b s, rfl⟩
  choose rc hrc using hcut
  simp_rw [triPtsMvPoly, hrc, ← Finset.sum_mul, ← map_sum]
  exact ⟨∑ c, rc c, rfl⟩

private lemma lineMap_triPts_seg0 {d k : ℕ} (hd : 2 ≤ d) (T y : ℝ) (u : Fin k → Fin d) :
    pathSignature (AffineMap.lineMap (triPts hd T y 0) (triPts hd T y 1)) 0 1 (tensorWord d u) =
      (k.factorial : ℝ)⁻¹ * ∏ i : Fin k, if (u i).1 = 0 then T else 0 := by
  rw [tensorWord_def, pathSignature_lineMap]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [coordDual_apply]; dsimp [triPts]
  by_cases h0 : (u i).1 = 0 <;> simp [Fin.ext_iff, Pi.single_apply, h0]

private lemma lineMap_triPts_seg1 {d k : ℕ} (hd : 2 ≤ d) (T y : ℝ) (u : Fin k → Fin d) :
    pathSignature (AffineMap.lineMap (triPts hd T y 1) (triPts hd T y 2)) 0 1 (tensorWord d u) =
      (k.factorial : ℝ)⁻¹ * ∏ i : Fin k, if (u i).1 = 1 then y else 0 := by
  rw [tensorWord_def, pathSignature_lineMap]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [coordDual_apply]; dsimp [triPts]
  by_cases h1 : (u i).1 = 1 <;> simp [Fin.ext_iff, Pi.single_apply, h1]

private lemma lineMap_triPts_seg2 {d k : ℕ} (hd : 2 ≤ d) (T y : ℝ) (u : Fin k → Fin d) :
    pathSignature (AffineMap.lineMap (triPts hd T y 2) (triPts hd T y 3)) 0 1 (tensorWord d u) =
      (k.factorial : ℝ)⁻¹ * ∏ i : Fin k,
        if (u i).1 = 0 then -T else if (u i).1 = 1 then -y else 0 := by
  rw [tensorWord_def, pathSignature_lineMap]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [coordDual_apply]; dsimp [triPts]
  by_cases h0 : (u i).1 = 0 <;> by_cases h1 : (u i).1 = 1 <;>
    simp [Fin.ext_iff, Pi.single_apply, h0, h1]

private lemma triPts_seg01_mul {d k : ℕ} (hd : 2 ≤ d) (T y : ℝ) (u : Fin k → Fin d) :
    WithConv.ofConv
      (WithConv.toConv (pathSignature (AffineMap.lineMap (triPts hd T y 0) (triPts hd T y 1)) 0 1) *
        WithConv.toConv (pathSignature (AffineMap.lineMap (triPts hd T y 1) (triPts hd T y 2)) 0 1))
      (tensorWord d u) =
      ∑ j : Fin (k + 1),
        ((j.1.factorial : ℝ)⁻¹ * ∏ r : Fin j.1,
            if (u (Fin.castLE (by omega) r)).1 = 0 then T else 0) *
          (((k - j.1).factorial : ℝ)⁻¹ * ∏ r : Fin (k - j.1),
            if (u ⟨j.1 + r.1, by omega⟩).1 = 1 then y else 0) := by
  rw [convMul_tensorWord]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← tensorWord_def, ← tensorWord_def, lineMap_triPts_seg0, lineMap_triPts_seg1]

private lemma toConv_polygonalSignature_triPts {d : ℕ} (hd : 2 ≤ d) (T y : ℝ) :
    WithConv.toConv (polygonalSignature (triPts hd T y)) =
      (WithConv.toConv
          (pathSignature (AffineMap.lineMap (triPts hd T y 0) (triPts hd T y 1)) 0 1) *
        WithConv.toConv
          (pathSignature (AffineMap.lineMap (triPts hd T y 1) (triPts hd T y 2)) 0 1)) *
      WithConv.toConv
        (pathSignature (AffineMap.lineMap (triPts hd T y 2) (triPts hd T y 3)) 0 1) := by
  rw [toConv_polygonalSignature_eq_listProd, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
    mul_assoc]
  rfl

/-- Signature of `triPts hd T y` on any pure-`0` word vanishes in positive degree. -/
lemma polygonalSignature_triPts_zeros {d k : ℕ} (hd : 2 ≤ d) (T y : ℝ) :
    polygonalSignature (triPts hd T y) (tensorWord d fun _ : Fin k ↦ ⟨0, by omega⟩) =
      if k = 0 then 1 else 0 := by
  obtain ⟨r, hr⟩ := triPtsMvPoly_eq_C_mul_pow hd (fun _ : Fin k ↦ ⟨0, by omega⟩) fun _ ↦ Or.inl rfl
  have hz : onesCount (fun _ : Fin k ↦ (⟨0, by omega⟩ : Fin d)) = 0 := by
    simp [onesCount]
  have heq : polygonalSignature (triPts hd T y) (tensorWord d fun _ : Fin k ↦ ⟨0, by omega⟩) =
      polygonalSignature (triPts hd T 0) (tensorWord d fun _ : Fin k ↦ ⟨0, by omega⟩) := by
    rw [← eval_triPtsMvPoly, ← eval_triPtsMvPoly, hr, hz, pow_zero, mul_one]
    simp
  rw [heq]
  have h1 := LinearMap.congr_fun (congrArg WithConv.ofConv
    (toConv_polygonalSignature_triPts_zero hd T)) (tensorWord d fun _ : Fin k ↦ ⟨0, by omega⟩)
  rw [WithConv.ofConv_toConv, LinearMap.convOne_def, WithConv.ofConv_toConv, LinearMap.comp_apply,
    Algebra.linearMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    TensorWords.counit_eq_counit] at h1
  rcases k with _ | k
  · rw [ite_eq_left rfl, h1]
    rw [tensorWord_def, show TensorWords.of ℝ (Dual d) 0 _ = 1 from by
      rw [TensorWords.one_eq_of_zero]; exact TensorWords.of_tprod_congr ℝ _ fun i ↦ i.elim0,
      TensorWords.counit_one]
  · rw [ite_eq_right k.succ_ne_zero, h1, tensorWord_def,
      TensorWords.counit_of_of_ne_zero ℝ _ k.succ_ne_zero]

/-- Degree-`1` signature of the closed triangle `triPts hd T y` vanishes identically. -/
lemma polygonalSignature_triPts_one {d : ℕ} (hd : 2 ≤ d) (T y : ℝ) (a : Fin d) :
    polygonalSignature (triPts hd T y) (tensorWord d fun _ : Fin 1 ↦ a) = 0 := by
  have heq := LinearMap.congr_fun (congrArg WithConv.ofConv
    (toConv_polygonalSignature_triPts hd T y)) (tensorWord d fun _ : Fin 1 ↦ a)
  rw [WithConv.ofConv_toConv, convMul_tensorWord] at heq
  rw [heq, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  simp only [← tensorWord_def, triPts_seg01_mul, lineMap_triPts_seg2,
    Nat.sub_zero, Nat.sub_self, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, one_mul, Fin.prod_univ_one]
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Fin.prod_univ_zero, Fin.prod_univ_one]
  by_cases ha0 : a.1 = 0 <;> by_cases ha1 : a.1 = 1 <;> simp [ha0, ha1]

/-- Convolution expansion of `triPts hd T y` on any word `i ↦ u i.1` (`u : ℕ → Fin d`). -/
lemma triPts_conv_apply_nat {d k : ℕ} (hd : 2 ≤ d) (T y : ℝ) (u : ℕ → Fin d) :
    polygonalSignature (triPts hd T y) (tensorWord d fun i : Fin k ↦ u i.1) =
      ∑ j : Fin (k + 1),
        (∑ m : Fin (j.1 + 1),
          ((m.1.factorial : ℝ)⁻¹ * ∏ r : Fin m.1, if (u r.1).1 = 0 then T else 0) *
          (((j.1 - m.1).factorial : ℝ)⁻¹ * ∏ r : Fin (j.1 - m.1),
            if (u (m.1 + r.1)).1 = 1 then y else 0)) *
        (((k - j.1).factorial : ℝ)⁻¹ * ∏ r : Fin (k - j.1),
          if (u (j.1 + r.1)).1 = 0 then -T else if (u (j.1 + r.1)).1 = 1 then -y else 0) := by
  have heq := LinearMap.congr_fun (congrArg WithConv.ofConv
    (toConv_polygonalSignature_triPts hd T y)) (tensorWord d fun i : Fin k ↦ u i.1)
  rw [WithConv.ofConv_toConv, convMul_tensorWord] at heq
  rw [heq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← tensorWord_def, ← tensorWord_def, triPts_seg01_mul, lineMap_triPts_seg2]
  rfl

private lemma zerosOne_prefix_val (k j : ℕ) (hj : j ≤ k) (T y : ℝ) :
    (∑ m : Fin (j + 1),
      ((m.1.factorial : ℝ)⁻¹ *
        ∏ r : Fin m.1, if (if r.1 < k then (0 : ℕ) else 1) = 0 then T else 0) *
      (((j - m.1).factorial : ℝ)⁻¹ *
        ∏ r : Fin (j - m.1), if (if m.1 + r.1 < k then (0 : ℕ) else 1) = 1 then y else 0)) *
    (((k + 1 - j).factorial : ℝ)⁻¹ *
      ∏ r : Fin (k + 1 - j),
        if (if j + r.1 < k then (0 : ℕ) else 1) = 0 then -T
        else if (if j + r.1 < k then (0 : ℕ) else 1) = 1 then -y else 0) =
    -(((-1 : ℝ) ^ (k - j) / ((j.factorial : ℝ) * ((k + 1 - j).factorial : ℝ))) * T ^ k * y) := by
  have h01 :
      (∑ m : Fin (j + 1),
        ((m.1.factorial : ℝ)⁻¹ *
          ∏ r : Fin m.1, if (if r.1 < k then (0 : ℕ) else 1) = 0 then T else 0) *
        (((j - m.1).factorial : ℝ)⁻¹ *
          ∏ r : Fin (j - m.1), if (if m.1 + r.1 < k then (0 : ℕ) else 1) = 1 then y else 0)) =
      (j.factorial : ℝ)⁻¹ * T ^ j := by
    rw [Finset.sum_eq_single (Fin.last j)]
    · have hp0 : (∏ r : Fin (Fin.last j).1,
          if (if r.1 < k then (0 : ℕ) else 1) = 0 then T else 0) = T ^ j := by
        rw [Finset.prod_congr rfl fun r _ ↦ by
              have hr := r.isLt; simp only [Fin.val_last] at hr
              have hlt : r.1 < k := lt_of_lt_of_le hr hj
              have hinner : (if r.1 < k then (0 : ℕ) else 1) = 0 := ite_eq_left hlt
              rw [hinner, ite_eq_left rfl],
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.val_last]
      have hp1 : (∏ r : Fin (j - (Fin.last j).1),
          if (if (Fin.last j).1 + r.1 < k then (0 : ℕ) else 1) = 1 then y else 0) = 1 :=
        Finset.prod_eq_one fun r _ ↦ absurd r.isLt (by simp)
      rw [hp0, hp1, Fin.val_last, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one,
        one_mul, mul_one]
    · intro m _ hm
      have hlt : m.1 < j := by
        have := m.isLt; have := Fin.val_ne_of_ne hm; simp only [Fin.val_last] at this; omega
      have h0 : ∃ r : Fin (j - m.1), (if m.1 + r.1 < k then (0 : ℕ) else 1) ≠ 1 :=
        ⟨⟨0, by omega⟩, by
          change (if m.1 + 0 < k then (0 : ℕ) else 1) ≠ 1
          have hinner : (if m.1 + 0 < k then (0 : ℕ) else 1) = 0 := ite_eq_left (by omega)
          rw [hinner]; decide⟩
      obtain ⟨r₀, hr₀⟩ := h0
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀), mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 :
      (((k + 1 - j).factorial : ℝ)⁻¹ *
        ∏ r : Fin (k + 1 - j),
          if (if j + r.1 < k then (0 : ℕ) else 1) = 0 then -T
          else if (if j + r.1 < k then (0 : ℕ) else 1) = 1 then -y else 0) =
      ((k + 1 - j).factorial : ℝ)⁻¹ * ((-T) ^ (k - j) * (-y)) := by
    have hprod :
        (∏ r : Fin (k + 1 - j),
          if (if j + r.1 < k then (0 : ℕ) else 1) = 0 then -T
          else if (if j + r.1 < k then (0 : ℕ) else 1) = 1 then -y else 0) =
        (-T) ^ (k - j) * (-y) := by
      rw [Fintype.prod_equiv (finCongr (show k + 1 - j = (k - j) + 1 by omega))
          _ (fun r : Fin ((k - j) + 1) ↦ if r.1 < k - j then -T else -y) (fun r ↦ by
            have hr1 : r.1 < (k - j) + 1 := by have := r.isLt; omega
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr1) with hlt | heq
            · have hcond : j + r.1 < k := by omega
              have hinner : (if j + r.1 < k then (0 : ℕ) else 1) = 0 := ite_eq_left hcond
              rw [finCongr_apply, Fin.val_cast, hinner, ite_eq_left rfl, ite_eq_left hlt]
            · have hcond : ¬ j + r.1 < k := by omega
              have hinner : (if j + r.1 < k then (0 : ℕ) else 1) = 1 := ite_eq_right hcond
              have hne : (1 : ℕ) ≠ 0 := by decide
              rw [finCongr_apply, Fin.val_cast, hinner, ite_eq_right hne, ite_eq_left rfl,
                ite_eq_right (by omega : ¬ r.1 < k - j)]),
        Fin.prod_univ_castSucc]
      have hp_t : (∏ r : Fin (k - j), if r.castSucc.1 < k - j then -T else -y) =
          (-T) ^ (k - j) := by
        rw [Finset.prod_congr rfl fun r _ ↦ ite_eq_left r.isLt,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hp_y : (if (Fin.last (k - j)).1 < k - j then -T else -y) = -y :=
        ite_eq_right (by simp)
      rw [hp_t, hp_y]
    rw [hprod]
  rw [h01, h2, show (-T) ^ (k - j) = (-1 : ℝ) ^ (k - j) * T ^ (k - j) from by
    rw [neg_eq_neg_one_mul T, mul_pow]]
  have hpow : T ^ j * T ^ (k - j) = T ^ k := by rw [← pow_add, Nat.add_sub_of_le hj]
  calc (j.factorial : ℝ)⁻¹ * T ^ j *
      (((k + 1 - j).factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ (k - j) * T ^ (k - j) * -y))
      = -(((-1 : ℝ) ^ (k - j) / ((j.factorial : ℝ) * ((k + 1 - j).factorial : ℝ))) *
          (T ^ j * T ^ (k - j)) * y) := by ring
    _ = _ := by rw [hpow]

/-- Signature of `triPts hd T y` on the word `0^k 1` equals `(k / (k+1)!) * T^k * y`. -/
lemma polygonalSignature_triPts_zerosOne {d k : ℕ} (hd : 2 ≤ d) (T y : ℝ) :
    polygonalSignature (triPts hd T y)
        (tensorWord d (fun i : Fin (k + 1) ↦ if i.1 < k then ⟨0, by omega⟩ else ⟨1, by omega⟩)) =
      ((k : ℝ) / ((k + 1).factorial : ℝ)) * T ^ k * y := by
  let u : ℕ → Fin d := fun i ↦ if i < k then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have huval (i : ℕ) : (u i).1 = if i < k then 0 else 1 := by
    dsimp [u]; split_ifs <;> rfl
  change polygonalSignature (triPts hd T y) (tensorWord d fun i : Fin (k + 1) ↦ u i.1) = _
  rw [triPts_conv_apply_nat]
  simp_rw [huval]
  rw [Fin.sum_univ_castSucc]
  have hlast :
      (∑ m : Fin ((Fin.last (k + 1)).1 + 1),
        ((m.1.factorial : ℝ)⁻¹ * ∏ r : Fin m.1,
            if (if r.1 < k then (0 : ℕ) else 1) = 0 then T else 0) *
          ((((Fin.last (k + 1)).1 - m.1).factorial : ℝ)⁻¹ * ∏ r : Fin ((Fin.last (k + 1)).1 - m.1),
            if (if m.1 + r.1 < k then (0 : ℕ) else 1) = 1 then y else 0)) *
        (((k + 1 - (Fin.last (k + 1)).1).factorial : ℝ)⁻¹ *
          ∏ r : Fin (k + 1 - (Fin.last (k + 1)).1),
            if (if (Fin.last (k + 1)).1 + r.1 < k then (0 : ℕ) else 1) = 0 then -T
            else if (if (Fin.last (k + 1)).1 + r.1 < k then (0 : ℕ) else 1) = 1
            then -y else 0) =
      ((k.factorial : ℝ)⁻¹ * T ^ k) * y := by
    have hseg2_1 :
        ∏ r : Fin (k + 1 - (Fin.last (k + 1)).1),
          (if (if (Fin.last (k + 1)).1 + r.1 < k then (0 : ℕ) else 1) = 0 then -T
          else if (if (Fin.last (k + 1)).1 + r.1 < k then (0 : ℕ) else 1) = 1
          then -y else 0) = 1 :=
      Finset.prod_eq_one fun r _ ↦ absurd r.isLt (by simp)
    rw [hseg2_1, mul_one, show (k + 1 - (Fin.last (k + 1)).1).factorial = 1 by simp,
      Nat.cast_one, inv_one, mul_one]
    let kIdx : Fin ((Fin.last (k + 1)).1 + 1) := ⟨k, by simp⟩
    rw [Finset.sum_eq_single kIdx]
    · have hkIdx : kIdx.1 = k := rfl
      have hp0 : (∏ r : Fin kIdx.1, if (if r.1 < k then (0 : ℕ) else 1) = 0 then T else 0) =
          T ^ k := by
        rw [Finset.prod_congr rfl fun r _ ↦ by
            have hlt : r.1 < k := lt_of_lt_of_eq r.isLt hkIdx
            have hinner : (if r.1 < k then (0 : ℕ) else 1) = 0 := ite_eq_left hlt
            rw [hinner, ite_eq_left rfl],
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, hkIdx]
      have hlen : (Fin.last (k + 1)).1 - kIdx.1 = 1 := by simp [hkIdx]
      have hp1 : (∏ r : Fin ((Fin.last (k + 1)).1 - kIdx.1),
          if (if kIdx.1 + r.1 < k then (0 : ℕ) else 1) = 1 then y else 0) = y := by
        rw [Fintype.prod_equiv (finCongr hlen) _ (fun _ ↦ y) fun r ↦ by
            have hcond : ¬ kIdx.1 + r.1 < k := by simp [hkIdx]
            have hinner : (if kIdx.1 + r.1 < k then (0 : ℕ) else 1) = 1 := ite_eq_right hcond
            rw [hinner, ite_eq_left rfl],
          Fin.prod_univ_one]
      have hfac : (((Fin.last (k + 1)).1 - kIdx.1).factorial : ℝ) = 1 := by
        rw [hlen, Nat.factorial_one, Nat.cast_one]
      rw [hp0, hp1, hfac, inv_one, one_mul, hkIdx]
    · intro m _ hm
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hm) with hlt | hgt
      · have hmk : m.1 < k := hlt
        have hzero : ∃ r : Fin ((Fin.last (k + 1)).1 - m.1),
            (if m.1 + r.1 < k then (0 : ℕ) else 1) ≠ 1 :=
          ⟨⟨0, by omega⟩, by
            change (if m.1 + 0 < k then (0 : ℕ) else 1) ≠ 1
            have hinner : (if m.1 + 0 < k then (0 : ℕ) else 1) = 0 := ite_eq_left hmk
            rw [hinner]; decide⟩
        obtain ⟨r₀, hr₀⟩ := hzero
        rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀), mul_zero, mul_zero]
      · have hm_lt' : m.1 < k + 2 := by simp [Fin.val_last]
        have hm_eq : m.1 = k + 1 := by have : kIdx.1 = k := rfl; omega
        have hzero : ∃ r : Fin m.1, (if r.1 < k then (0 : ℕ) else 1) ≠ 0 :=
          ⟨⟨k, by rw [hm_eq]; omega⟩, by
            have hinner : (if k < k then (0 : ℕ) else 1) = 1 := ite_eq_right (Nat.lt_irrefl k)
            rw [hinner]; decide⟩
        obtain ⟨r₀, hr₀⟩ := hzero
        rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀), mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprefix_eq (j : Fin (k + 1)) :
      (∑ m : Fin (j.castSucc.1 + 1),
        ((m.1.factorial : ℝ)⁻¹ * ∏ r : Fin m.1,
            if (if r.1 < k then (0 : ℕ) else 1) = 0 then T else 0) *
          (((j.castSucc.1 - m.1).factorial : ℝ)⁻¹ * ∏ r : Fin (j.castSucc.1 - m.1),
            if (if m.1 + r.1 < k then (0 : ℕ) else 1) = 1 then y else 0)) *
        (((k + 1 - j.castSucc.1).factorial : ℝ)⁻¹ * ∏ r : Fin (k + 1 - j.castSucc.1),
          if (if j.castSucc.1 + r.1 < k then (0 : ℕ) else 1) = 0 then -T
          else if (if j.castSucc.1 + r.1 < k then (0 : ℕ) else 1) = 1 then -y else 0) =
      -(((-1 : ℝ) ^ (k - j.1) / ((j.1.factorial : ℝ) * ((k + 1 - j.1).factorial : ℝ))) *
          T ^ k * y) :=
    zerosOne_prefix_val k j.1 (Nat.lt_succ_iff.mp j.isLt) T y
  simp_rw [hprefix_eq]
  rw [hlast]
  have hbinom : ∑ j : Fin (k + 1),
      ((-1 : ℝ) ^ (k - j.1) / ((j.1.factorial : ℝ) * ((k + 1 - j.1).factorial : ℝ))) =
      (((k + 1).factorial : ℝ))⁻¹ := by
    have hterm (j : Fin (k + 1)) :
        (-1 : ℝ) ^ (k - j.1) / ((j.1.factorial : ℝ) * ((k + 1 - j.1).factorial : ℝ)) =
          (((k + 1).factorial : ℝ))⁻¹ *
            (((k + 1).choose j.1 : ℝ) * (-1 : ℝ) ^ (k - j.1)) := by
      have hj : j.1 ≤ k + 1 := Nat.le_of_lt j.isLt
      have hk := Nat.choose_mul_factorial_mul_factorial hj
      have hkf : (((k + 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hjf : (j.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hkjf : (((k + 1 - j.1).factorial : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hkr : ((k + 1).choose j.1 : ℝ) * (j.1.factorial : ℝ) *
          ((k + 1 - j.1).factorial : ℝ) = ((k + 1).factorial : ℝ) := by exact_mod_cast hk
      field_simp; linarith [hkr]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_eq : ∑ j : Fin (k + 1), ((k + 1).choose j.1 : ℝ) * (-1 : ℝ) ^ (k - j.1) = 1 := by
      have hap := add_pow (1 : ℝ) (-1 : ℝ) (k + 1)
      simp only [one_pow, one_mul, add_neg_cancel, zero_pow (Nat.succ_ne_zero k)] at hap
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
        ← Fin.sum_univ_eq_sum_range] at hap
      have hpow (j : Fin (k + 1)) : (-1 : ℝ) ^ (k + 1 - j.1) =
          -((-1 : ℝ) ^ (k - j.1)) := by
        have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.isLt
        rw [show k + 1 - j.1 = (k - j.1) + 1 by omega, pow_succ]
        ring
      simp_rw [hpow, neg_mul, Finset.sum_neg_distrib] at hap
      have hsum_eq' : ∑ j : Fin (k + 1), (-1 : ℝ) ^ (k - j.1) * ((k + 1).choose j.1 : ℝ) = 1 := by
        linarith
      simpa only [mul_comm] using hsum_eq'
    rw [hsum_eq, mul_one]
  have hsum_factor :
      ∑ x : Fin (k + 1), -(((-1 : ℝ) ^ (k - x.1) /
          ((x.1.factorial : ℝ) * ((k + 1 - x.1).factorial : ℝ))) * T ^ k * y) =
        -(T ^ k * y * ∑ x : Fin (k + 1),
          ((-1 : ℝ) ^ (k - x.1) / ((x.1.factorial : ℝ) * ((k + 1 - x.1).factorial : ℝ)))) := by
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_factor, hbinom]
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkf1 : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hkf1]
  field_simp; ring

private lemma oneZeros_kill (k j : ℕ) (hj2 : 2 ≤ j) (T y : ℝ) :
    (∑ m : Fin (j + 1),
      ((m.1.factorial : ℝ)⁻¹ * ∏ r : Fin m.1,
          if (if r.1 = 0 then (1 : ℕ) else 0) = 0 then T else 0) *
        (((j - m.1).factorial : ℝ)⁻¹ * ∏ r : Fin (j - m.1),
          if (if m.1 + r.1 = 0 then (1 : ℕ) else 0) = 1 then y else 0)) *
      (((k + 1 - j).factorial : ℝ)⁻¹ * ∏ r : Fin (k + 1 - j),
        if (if j + r.1 = 0 then (1 : ℕ) else 0) = 0 then -T
        else if (if j + r.1 = 0 then (1 : ℕ) else 0) = 1 then -y else 0) = 0 := by
  have hsum0 :
      ∑ m : Fin (j + 1),
        ((m.1.factorial : ℝ)⁻¹ * ∏ r : Fin m.1,
            if (if r.1 = 0 then (1 : ℕ) else 0) = 0 then T else 0) *
          (((j - m.1).factorial : ℝ)⁻¹ * ∏ r : Fin (j - m.1),
            if (if m.1 + r.1 = 0 then (1 : ℕ) else 0) = 1 then y else 0) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
    · have h0 : ∃ r : Fin (j - m.1), (if m.1 + r.1 = 0 then (1 : ℕ) else 0) ≠ 1 :=
        ⟨⟨1, by omega⟩, by simp [hm0]⟩
      obtain ⟨r₀, hr₀⟩ := h0
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀), mul_zero, mul_zero]
    · have h0 : ∃ r : Fin m.1, (if r.1 = 0 then (1 : ℕ) else 0) ≠ 0 := ⟨⟨0, hmpos⟩, by simp⟩
      obtain ⟨r₀, hr₀⟩ := h0
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀), mul_zero, zero_mul]
  rw [hsum0, zero_mul]

/-- Signature of `triPts hd T y` on `1 0^k` equals `(-1)^k * (k / (k+1)!) * T^k * y`. -/
lemma polygonalSignature_triPts_oneZeros {d k : ℕ} (hd : 2 ≤ d) (T y : ℝ) :
    polygonalSignature (triPts hd T y)
        (tensorWord d (fun i : Fin (k + 1) ↦ if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩)) =
      (-1 : ℝ) ^ k * ((k : ℝ) / ((k + 1).factorial : ℝ)) * T ^ k * y := by
  let u : ℕ → Fin d := fun i ↦ if i = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have huval (i : ℕ) : (u i).1 = if i = 0 then 1 else 0 := by
    dsimp [u]; split_ifs <;> rfl
  change polygonalSignature (triPts hd T y) (tensorWord d fun i : Fin (k + 1) ↦ u i.1) = _
  rw [triPts_conv_apply_nat]
  simp_rw [huval]
  rw [Fin.sum_univ_succ]
  conv_lhs => rhs; rw [Fin.sum_univ_succ]
  have htail :
      ∑ x : Fin k,
        (∑ m : Fin ((x.succ.succ).1 + 1),
          ((m.1.factorial : ℝ)⁻¹ * ∏ r : Fin m.1,
              if (if r.1 = 0 then (1 : ℕ) else 0) = 0 then T else 0) *
            (((x.succ.succ.1 - m.1).factorial : ℝ)⁻¹ * ∏ r : Fin (x.succ.succ.1 - m.1),
              if (if m.1 + r.1 = 0 then (1 : ℕ) else 0) = 1 then y else 0)) *
          (((k + 1 - x.succ.succ.1).factorial : ℝ)⁻¹ * ∏ r : Fin (k + 1 - x.succ.succ.1),
            if (if x.succ.succ.1 + r.1 = 0 then (1 : ℕ) else 0) = 0 then -T
            else if (if x.succ.succ.1 + r.1 = 0 then (1 : ℕ) else 0) = 1 then -y else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ oneZeros_kill k x.succ.succ.1 (by simp) T y
  rw [htail, add_zero]
  have hj0 :
      (∑ m : Fin ((0 : Fin (k + 2)).1 + 1),
        ((m.1.factorial : ℝ)⁻¹ * ∏ r : Fin m.1,
            if (if r.1 = 0 then (1 : ℕ) else 0) = 0 then T else 0) *
          ((((0 : Fin (k + 2)).1 - m.1).factorial : ℝ)⁻¹ * ∏ r : Fin ((0 : Fin (k + 2)).1 - m.1),
            if (if m.1 + r.1 = 0 then (1 : ℕ) else 0) = 1 then y else 0)) *
        (((k + 1 - (0 : Fin (k + 2)).1).factorial : ℝ)⁻¹ *
          ∏ r : Fin (k + 1 - (0 : Fin (k + 2)).1),
            if (if (0 : Fin (k + 2)).1 + r.1 = 0 then (1 : ℕ) else 0) = 0 then -T
            else if (if (0 : Fin (k + 2)).1 + r.1 = 0 then (1 : ℕ) else 0) = 1
            then -y else 0) =
      -((k + 1).factorial : ℝ)⁻¹ * (-T) ^ k * y := by
    have hsum0 :
        (∑ m : Fin ((0 : Fin (k + 2)).1 + 1),
          ((m.1.factorial : ℝ)⁻¹ * ∏ r : Fin m.1,
              if (if r.1 = 0 then (1 : ℕ) else 0) = 0 then T else 0) *
            ((((0 : Fin (k + 2)).1 - m.1).factorial : ℝ)⁻¹ *
              ∏ r : Fin ((0 : Fin (k + 2)).1 - m.1),
                if (if m.1 + r.1 = 0 then (1 : ℕ) else 0) = 1 then y else 0)) = 1 := by
      change (∑ m : Fin 1,
        ((m.1.factorial : ℝ)⁻¹ * ∏ r : Fin m.1,
            if (if r.1 = 0 then (1 : ℕ) else 0) = 0 then T else 0) *
          (((0 - m.1).factorial : ℝ)⁻¹ * ∏ r : Fin (0 - m.1),
            if (if m.1 + r.1 = 0 then (1 : ℕ) else 0) = 1 then y else 0)) = 1
      rw [Fin.sum_univ_one]
      simp
    have htail0 :
        (((k + 1 - (0 : Fin (k + 2)).1).factorial : ℝ)⁻¹ *
          ∏ r : Fin (k + 1 - (0 : Fin (k + 2)).1),
            if (if (0 : Fin (k + 2)).1 + r.1 = 0 then (1 : ℕ) else 0) = 0 then -T
            else if (if (0 : Fin (k + 2)).1 + r.1 = 0 then (1 : ℕ) else 0) = 1
            then -y else 0) =
        ((k + 1).factorial : ℝ)⁻¹ * (-y * (-T) ^ k) := by
      have hprod :
          (∏ r : Fin (k + 1 - (0 : Fin (k + 2)).1),
            if (if (0 : Fin (k + 2)).1 + r.1 = 0 then (1 : ℕ) else 0) = 0 then -T
            else if (if (0 : Fin (k + 2)).1 + r.1 = 0 then (1 : ℕ) else 0) = 1
            then -y else 0) = -y * (-T) ^ k := by
        refine (Fintype.prod_equiv
            (finCongr (show k + 1 - (0 : Fin (k + 2)).1 = k + 1 by simp))
            _ (fun r : Fin (k + 1) ↦ if r.1 = 0 then -y else -T) (fun r ↦ ?_)).trans ?_
        · change (if (if 0 + r.1 = 0 then (1 : ℕ) else 0) = 0 then -T
              else if (if 0 + r.1 = 0 then (1 : ℕ) else 0) = 1 then -y else 0) =
            if r.1 = 0 then -y else -T
          rw [zero_add]
          rcases Nat.eq_zero_or_pos r.1 with hz | hpos
          · simp [hz]
          · simp [Nat.ne_of_gt hpos]
        · rw [Fin.prod_univ_succ]; simp
      rw [hprod, show k + 1 - (0 : Fin (k + 2)).1 = k + 1 by simp]
    rw [hsum0, one_mul, htail0]
    ring
  have hj1 :
      (∑ m : Fin ((Fin.succ (0 : Fin (k + 1))).1 + 1),
        ((m.1.factorial : ℝ)⁻¹ * ∏ r : Fin m.1,
            if (if r.1 = 0 then (1 : ℕ) else 0) = 0 then T else 0) *
          ((((Fin.succ (0 : Fin (k + 1))).1 - m.1).factorial : ℝ)⁻¹ *
            ∏ r : Fin ((Fin.succ (0 : Fin (k + 1))).1 - m.1),
              if (if m.1 + r.1 = 0 then (1 : ℕ) else 0) = 1 then y else 0)) *
        (((k + 1 - (Fin.succ (0 : Fin (k + 1))).1).factorial : ℝ)⁻¹ *
          ∏ r : Fin (k + 1 - (Fin.succ (0 : Fin (k + 1))).1),
            if (if (Fin.succ (0 : Fin (k + 1))).1 + r.1 = 0 then (1 : ℕ) else 0) = 0 then -T
            else if (if (Fin.succ (0 : Fin (k + 1))).1 + r.1 = 0 then (1 : ℕ) else 0) = 1
            then -y else 0) =
      (k.factorial : ℝ)⁻¹ * (-T) ^ k * y := by
    have hval1 : (Fin.succ (0 : Fin (k + 1))).1 = 1 := rfl
    rw [hval1, Fin.sum_univ_two]
    have hm0 :
        ((0 : Fin 2).1.factorial : ℝ)⁻¹ *
          (∏ r : Fin (0 : Fin 2).1, if (if r.1 = 0 then (1 : ℕ) else 0) = 0 then T else 0) *
          (((1 - (0 : Fin 2).1).factorial : ℝ)⁻¹ *
            ∏ r : Fin (1 - (0 : Fin 2).1),
              if (if (0 : Fin 2).1 + r.1 = 0 then (1 : ℕ) else 0) = 1 then y else 0) = y := by
      simp
    have hm1 :
        ((1 : Fin 2).1.factorial : ℝ)⁻¹ *
          (∏ r : Fin (1 : Fin 2).1, if (if r.1 = 0 then (1 : ℕ) else 0) = 0 then T else 0) *
          (((1 - (1 : Fin 2).1).factorial : ℝ)⁻¹ *
            ∏ r : Fin (1 - (1 : Fin 2).1),
              if (if (1 : Fin 2).1 + r.1 = 0 then (1 : ℕ) else 0) = 1 then y else 0) = 0 := by
      simp
    have htail1 :
        (((k + 1 - 1).factorial : ℝ)⁻¹ *
          ∏ r : Fin (k + 1 - 1),
            if (if 1 + r.1 = 0 then (1 : ℕ) else 0) = 0 then -T
            else if (if 1 + r.1 = 0 then (1 : ℕ) else 0) = 1 then -y else 0) =
        (k.factorial : ℝ)⁻¹ * (-T) ^ k := by
      rw [Fintype.prod_equiv (finCongr (by omega : k + 1 - 1 = k)) _ (fun _ ↦ -T) fun r ↦ by
          simp,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    rw [hm0, hm1, add_zero, htail1]
    ring
  rw [hj0, hj1]
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkf1 : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hkf1, show (-T) ^ k = (-1 : ℝ) ^ k * T ^ k from by
    rw [neg_eq_neg_one_mul T, mul_pow]]
  field_simp; ring

end TriangleChains

end Papers.arxiv_2412_11283
