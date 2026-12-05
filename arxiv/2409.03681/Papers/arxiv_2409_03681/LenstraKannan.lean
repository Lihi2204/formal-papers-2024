module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.LenstraKannanScheme
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness and Tree-Size Bounds for Lenstra–Kannan Integer Programming

Proves complete soundness, completeness, tree-size bound `N ≤ (64 * (n + 1) ^ 4) ^ d`, and
stack-depth bound `H ≤ d` for Kannan's (1987) recursive integer-programming algorithm (`lkScheme`,
`lenstraFeas`, `lenstraOpt`, `lenstraOptIneq`) defined in `LenstraKannanScheme.lean`
(Theorem 4, `thm:lenstra`, `main.tex:644-650`).

## Main results

* `Papers.arxiv_2409_03681.lkScheme_eval`: complete `StackRecursion.Scheme.Eval` derivation
  under `lkInvariant` with `N ≤ (64 * (n + 1) ^ 4) ^ d` and `H ≤ d`.
* `Papers.arxiv_2409_03681.lenstraFeas_spec`: exact soundness and completeness of `lenstraFeas`.
* `Papers.arxiv_2409_03681.lenstraOpt_spec`: exact soundness and completeness of `lenstraOpt`.
* `Papers.arxiv_2409_03681.lenstraOptIneq_spec`: exact optimization specification on
  `IneqILPInput`.
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix InnerProductSpace Cslib.Algorithms.LatticeReduction
  Cslib.Algorithms.StackRecursion Cslib.GenericRAM
open scoped BigOperators

section LKCorrectness

/-- **Complete stack-recursion evaluation theorem for `lkScheme`**:
for every valid solve node `x` (`IsValidSolveNode P_orig x`) of sublattice dimension
`d = x.basis.length`, `lkScheme` evaluates `x` under `lkInvariant P_orig` to `Sum.inr opt` with
at most `(64 * (n + 1) ^ 4) ^ d` nodes and stack depth at most `d`, returning `some sol` feasible
for `addBoxBounds P_orig (boxBoundOfLP P_orig)` iff the restricted integer program
`restrictToSubLattice x.prog x.origin x.basis` is feasible. -/
theorem lkScheme_eval (P_orig : IntLPIneq) :
    ∀ d : ℕ, ∀ x : LKNode, x.basis.length = d → IsValidSolveNode P_orig x →
      ∃ (opt : Option (List ℤ)) (N H : ℕ),
        lkScheme.Eval (lkInvariant P_orig) x (Sum.inr opt) N H ∧
        N ≤ (64 * (P_orig.numCols + 1) ^ 4) ^ d ∧
        H ≤ d ∧
        (∀ sol, opt = some sol →
          sol.length = P_orig.numCols ∧
          (addBoxBounds P_orig (boxBoundOfLP P_orig)).toMatrix *ᵥ
              listToIntVec P_orig.numCols sol ≤
            (addBoxBounds P_orig (boxBoundOfLP P_orig)).toRhs) ∧
        (opt = none →
          ¬ ∃ y : Fin x.basis.length → ℤ,
            (restrictToSubLattice x.prog x.origin x.basis).toMatrix *ᵥ y ≤
              (restrictToSubLattice x.prog x.origin x.basis).toRhs) := by
  set B_box := boxBoundOfLP P_orig
  set P_box := addBoxBounds P_orig B_box
  set n := P_orig.numCols
  set A := 64 * (n + 1) ^ 4
  set Inv := lkInvariant P_orig
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x hd hvalid
    have ⟨hkind, hprog, hbox, hx0len, hBlen_le, hBrlen, hBli, hx0bd, hBbd⟩ := hvalid
    have hPnumCols : x.prog.numCols = n := by rw [hprog]; rfl
    have hnode : Inv.node x := Or.inl hvalid
    have hval_of_feas : ∀ sol : List ℤ, sol.length = n →
        P_box.toMatrix *ᵥ listToIntVec n sol ≤ P_box.toRhs →
        Inv.value (Sum.inr (some sol)) := by
      intro sol hslen hsfeas
      right
      refine ⟨some sol, rfl, fun s hs ↦ ?_⟩
      cases hs
      exact ⟨hslen, ((addBoxBounds_int_iff P_orig B_box (listToIntVec n sol)).mp hsfeas).2⟩
    have hval_none : Inv.value (Sum.inr none) :=
      Or.inr ⟨none, rfl, fun _ h ↦ by cases h⟩
    -- Base case `d = 0`: `x` is a leaf of `lkScheme`.
    by_cases hd0 : d = 0
    · subst hd0
      have hisLeaf : lkScheme.isLeaf x = true := by
        rw [lkScheme_isLeaf]
        simp only [hkind, hd, ne_eq, not_true_eq_false, decide_false, decide_true, Bool.false_or]
      have hleaf_eq : lkScheme.leaf x =
          Sum.inr (if checkIntLPFeas x.prog x.origin then some x.origin else none) := by
        rw [lkScheme_leaf]; simp [hkind]
      by_cases hchk : checkIntLPFeas x.prog x.origin = true
      · have hfeas_x0 : P_box.toMatrix *ᵥ listToIntVec n x.origin ≤ P_box.toRhs := by
          have h1 := (checkIntLPFeas_eq_true_iff x.prog x.origin).mp hchk
          rw [hprog] at h1; exact h1
        have hval : Inv.value (lkScheme.leaf x) := by
          rw [hleaf_eq, hchk]; simp only [↓reduceIte]
          exact hval_of_feas x.origin hx0len hfeas_x0
        refine ⟨some x.origin, 1, 0, ?_, by simp, le_rfl, ?_, fun h ↦ by cases h⟩
        · simpa [hleaf_eq, hchk] using Scheme.Eval.leaf hnode hisLeaf hval
        · intro sol hsol; cases hsol; exact ⟨hx0len, hfeas_x0⟩
      · have hchkF : checkIntLPFeas x.prog x.origin = false := Bool.eq_false_iff.mpr hchk
        have hval : Inv.value (lkScheme.leaf x) := by
          rw [hleaf_eq, hchkF]; exact hval_none
        refine ⟨none, 1, 0, ?_, by simp, le_rfl, (fun _ h ↦ by cases h), ?_⟩
        · simpa [hleaf_eq, hchkF] using Scheme.Eval.leaf hnode hisLeaf hval
        · intro _ ⟨y, hy⟩
          have hy' := (restrictToSubLattice_int_iff x.prog x.origin x.basis y).mp hy
          have hsum0 : ∑ s : Fin x.basis.length,
              y s • intRowsOfList x.basis.length x.prog.numCols x.basis s = 0 :=
            Finset.sum_eq_zero fun s _ ↦ absurd s.isLt (by omega)
          rw [hsum0, add_zero] at hy'
          exact hchk ((checkIntLPFeas_eq_true_iff x.prog x.origin).mpr hy')
    -- Recursive case `1 ≤ d`: `x` is a non-leaf call.
    have hd_pos : 1 ≤ d := by omega
    have hnotLeaf : lkScheme.isLeaf x = false := by
      rw [lkScheme_isLeaf]
      simp only [hkind, hd, hd0, ne_eq, not_true_eq_false, decide_false, Bool.false_or]
    have hAd_ge1 : 1 ≤ A ^ d :=
      Nat.one_le_pow d A (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (by positivity)))
    set Py := restrictToSubLattice x.prog x.origin x.basis
    have hPy_cols : Py.numCols = x.basis.length := rfl
    have hah_spec := affineHullReduce_spec Py
    rcases hah : affineHullReduce Py with _ | res
    · -- Case 1: `affineHullReduce Py = none` (`Py` has no integer solution).
      have hstart : lkScheme.start x =
          { done := true, hasHkz := true, hkzBasis := [], nextIdx := 0, found := none } := by
        rw [lkScheme_start, hah]; rfl
      have hnext : lkScheme.next x (lkScheme.start x) = none := by
        rw [hstart]; rfl
      have hloop : lkScheme.Loop Inv x (lkScheme.start x) (lkScheme.start x) 0 0 :=
        Scheme.Loop.done hnext
      have heval : lkScheme.Eval Inv x (Sum.inr none) 1 1 := by
        have hcall := Scheme.Eval.call hnode hnotLeaf hloop (by rw [hstart]; exact hval_none)
        change lkScheme.Eval Inv x (Sum.inr (lkScheme.start x).found) 1 1 at hcall
        rw [hstart] at hcall; exact hcall
      refine ⟨none, 1, 1, heval, hAd_ge1, hd_pos, (fun _ h ↦ by cases h), fun _ ↦ ?_⟩
      exact hah_spec.2 hah
    · -- `affineHullReduce Py = some res`.
      have hres_all := hah_spec.1 res hah
      obtain ⟨_, hd'_le_d, hres_orig_len, hres_bas_len, hres_bas_rlen, _,
        hK_inj, hbijZ, _, hbijR, hstrict⟩ := hres_all
      set d' := res.reduced.numCols
      have hd'_le_n : d' ≤ n := by omega
      -- Case 2: `d' = 0` (`res.origin` lifts directly to an integer solution of `P_box`).
      by_cases hd'0 : d' = 0
      · set xSol := liftSubLatticeVec x.prog.numCols x.origin x.basis res.origin
        have hstart : lkScheme.start x =
            { done := true, hasHkz := true, hkzBasis := [], nextIdx := 0, found := some xSol } := by
          rw [lkScheme_start, hah]; simp [d', hd'0, xSol]
        have hnext : lkScheme.next x (lkScheme.start x) = none := by
          rw [hstart]; rfl
        have hySol : Py.toMatrix *ᵥ listToIntVec Py.numCols res.origin ≤ Py.toRhs :=
          affineHullReduce_dim_zero Py hah hd'0
        have hxSol_spec := liftSubLatticeVec_spec x.prog.numCols x.origin x.basis res.origin
        have hxSol_feas : P_box.toMatrix *ᵥ listToIntVec n xSol ≤ P_box.toRhs := by
          have h1 := (restrictToSubLattice_int_iff x.prog x.origin x.basis
            (listToIntVec x.basis.length res.origin)).mp hySol
          have heq : listToIntVec x.prog.numCols xSol =
              listToIntVec x.prog.numCols x.origin +
                ∑ s : Fin x.basis.length,
                  listToIntVec x.basis.length res.origin s •
                    intRowsOfList x.basis.length x.prog.numCols x.basis s := hxSol_spec.2
          rw [← heq] at h1
          rw [hprog] at h1; exact h1
        have hxSol_len : xSol.length = n := by rw [← hPnumCols]; exact hxSol_spec.1
        have hval := hval_of_feas xSol hxSol_len hxSol_feas
        have hloop : lkScheme.Loop Inv x (lkScheme.start x) (lkScheme.start x) 0 0 :=
        Scheme.Loop.done hnext
        have heval : lkScheme.Eval Inv x (Sum.inr (some xSol)) 1 1 := by
          have hcall := Scheme.Eval.call hnode hnotLeaf hloop (by rw [hstart]; exact hval)
          change lkScheme.Eval Inv x (Sum.inr (lkScheme.start x).found) 1 1 at hcall
          rw [hstart] at hcall; exact hcall
        refine ⟨some xSol, 1, 1, heval, hAd_ge1, hd_pos, ?_, fun h ↦ by cases h⟩
        intro sol hsol; cases hsol; exact ⟨hxSol_len, hxSol_feas⟩
      -- Case 3: `1 ≤ d'`. Run Lenstra simplex rounding, HKZ child 0, and Babai / Kannan branching.
      have hd'1 : 1 ≤ d' := by omega
      have hPy_bdd : ∃ M : ℝ, ∀ y : Fin Py.numCols → ℝ,
          Py.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ (fun i ↦ (Py.toRhs i : ℝ)) →
          ∀ j : Fin Py.numCols, |y j| ≤ M := by
        obtain ⟨M, hM⟩ :=
          exists_bound_of_linearIndependent_box x.basis.length n B_box x.origin x.basis hBli
        refine ⟨M, fun y hy j ↦ hM y (fun k ↦ ?_) j⟩
        have hreal := (restrictToSubLattice_real_iff x.prog x.origin x.basis y).mp hy
        rw [hprog] at hreal
        exact ((addBoxBounds_real_iff P_orig B_box _).mp hreal).2 k
      have hred_bdd : ∃ M : ℝ, ∀ w : Fin d' → ℝ,
          res.reduced.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ w ≤ (fun i ↦ (res.reduced.toRhs i : ℝ)) →
          ∀ j : Fin d', |w j| ≤ M := by
        obtain ⟨M₁, hM₁⟩ := hPy_bdd
        set KR := (listToIntMat Py.numCols d' res.basis).map (Int.cast : ℤ → ℝ)
        have hker : LinearMap.ker (Matrix.mulVecLin KR) = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro w hw
          exact hK_inj w (by simpa [KR, Matrix.mulVecLin_apply] using hw)
        obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin KR) hker
        set M₀ : ℝ := ∑ s : Fin Py.numCols, |(res.origin.getD s.val 0 : ℝ)|
        set Cg : ℝ := ∑ j : Fin d', ∑ s : Fin Py.numCols, |g (Pi.single s 1) j|
        refine ⟨Cg * (M₁ + M₀ + 1), fun w hw j ↦ ?_⟩
        set y : Fin Py.numCols → ℝ :=
          (fun s ↦ (res.origin.getD s.val 0 : ℝ)) + KR *ᵥ w
        have hy_feas : Py.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ (fun i ↦ (Py.toRhs i : ℝ)) :=
          (hbijR y).mpr ⟨w, rfl, hw⟩
        have hy_bd : ∀ s : Fin Py.numCols, |y s| ≤ M₁ := hM₁ y hy_feas
        have hKRw_bd : ∀ s : Fin Py.numCols, |(KR *ᵥ w) s| ≤ M₁ + M₀ := fun s ↦ by
          have h1 : (KR *ᵥ w) s = y s - (res.origin.getD s.val 0 : ℝ) := by simp [y]
          have h2 : |(res.origin.getD s.val 0 : ℝ)| ≤ M₀ :=
            Finset.single_le_sum (f := fun t : Fin Py.numCols ↦ |(res.origin.getD t.val 0 : ℝ)|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)
          rw [h1]; exact (abs_sub _ _).trans (add_le_add (hy_bd s) h2)
        have hdecomp : KR *ᵥ w = ∑ s : Fin Py.numCols, (KR *ᵥ w) s • Pi.single s (1 : ℝ) := by
          ext s; simp [Finset.sum_apply, Pi.single_apply]
        have hgw : w = g (KR *ᵥ w) := by
          have h1 := LinearMap.congr_fun hg w
          simpa [LinearMap.comp_apply, Matrix.mulVecLin_apply] using h1.symm
        have hwj : w j = ∑ s : Fin Py.numCols, (KR *ᵥ w) s * g (Pi.single s 1) j := by
          conv_lhs => rw [hgw, hdecomp]
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
        have hM₁_nn : 0 ≤ M₁ := le_trans (abs_nonneg _) (hy_bd ⟨0, by omega⟩)
        have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hCg_row : ∑ s : Fin Py.numCols, |g (Pi.single s 1) j| ≤ Cg :=
          Finset.single_le_sum (f := fun j' : Fin d' ↦ ∑ s : Fin Py.numCols, |g (Pi.single s 1) j'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
        calc |w j|
            = |∑ s : Fin Py.numCols, (KR *ᵥ w) s * g (Pi.single s 1) j| := by rw [hwj]
          _ ≤ ∑ s : Fin Py.numCols, |(KR *ᵥ w) s * g (Pi.single s 1) j| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s : Fin Py.numCols, (M₁ + M₀ + 1) * |g (Pi.single s 1) j| := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right ((hKRw_bd s).trans (by linarith)) (abs_nonneg _)
          _ = (∑ s : Fin Py.numCols, |g (Pi.single s 1) j|) * (M₁ + M₀ + 1) := by
                rw [← Finset.mul_sum, mul_comm]
          _ ≤ Cg * (M₁ + M₀ + 1) := mul_le_mul_of_nonneg_right hCg_row (by linarith)
      -- Simplex rounding specification on `res.reduced`.
      set resSR := simplexRound res.reduced
      have hsr := simplexRound_spec res.reduced hd'1
        (fun j ↦ res.interior.getD j.val 0) hstrict hred_bdd
      obtain ⟨hTmulQ1, hTmulQ2, hTmulR1, hTmulR2, _, hball_in, hball_out⟩ := hsr
      set D := matDenomProd d' resSR.linMap
      set L := scaledColBasis d' resSR.linMap
      have hL_eq_hkzIn : L = lkHkzInputOf x := by
        rw [lkHkzInputOf_eq, hah]; rfl
      obtain ⟨hLlen, hLrlen, _, _, hLli⟩ := scaledColBasis_spec d' resSR.linMap resSR.invLinMap
        hTmulQ1 hTmulQ2
      have hLlen' : L.length = d' := hLlen
      have hhkzIn_len : (lkHkzInputOf x).length = d' := by rw [← hL_eq_hkzIn]; exact hLlen'
      have hD_pos : 1 ≤ D := (matDenomProd_spec d' resSR.linMap).1
      -- Construct child 0 (the `kind = 1` HKZ leaf) and evaluate it.
      set c0 : LKNode :=
        { kind := 1, prog := x.prog, boxBound := x.boxBound, origin := [], basis := L }
      have hc0_isLeaf : lkScheme.isLeaf c0 = true := by rw [lkScheme_isLeaf]; simp [c0]
      have hc0_node : Inv.node c0 := by
        right; left
        refine ⟨rfl, hprog, hbox, rfl, x, hvalid, hL_eq_hkzIn, ?_⟩
        change LinearIndependent ℝ (realRowsOfList L.length L.length L)
        rw [hLlen']; exact hLli
      set B_hkz := hkzReduce d' d' L
      have hc0_leaf_eq : lkScheme.leaf c0 = Sum.inl B_hkz := by
        change Sum.inl (hkzReduce L.length L.length L) = Sum.inl B_hkz
        rw [hLlen']
      have hc0_val : Inv.value (lkScheme.leaf c0) := by
        rw [hc0_leaf_eq]; left
        refine ⟨B_hkz, rfl, x, hvalid, ?_, ?_⟩
        · rw [hhkzIn_len, ← hL_eq_hkzIn]
        · rw [hhkzIn_len, ← hL_eq_hkzIn]; exact hLli
      have hc0_eval : lkScheme.Eval Inv c0 (Sum.inl B_hkz) 1 0 := by
        rw [← hc0_leaf_eq]; exact Scheme.Eval.leaf hc0_node hc0_isLeaf hc0_val
      obtain ⟨hBhkz_len, hBhkz_rlen, hBhkz_span, hBhkz_hkz, _, _⟩ := hkzReduce_spec L hLli
      have hBhkz_li : LinearIndependent ℝ (realRowsOfList d' d' B_hkz) := hBhkz_hkz.1
      set G := gsList d' d' B_hkz
      set lamSq := gsNormSqList d' d' G
      set mu := gsMuList d' d' B_hkz G
      set tCoord := centerGSCoords d' D resSR.linMap resSR.center G lamSq
      set U := recoverUnimodularRows d' D resSR.invLinMap B_hkz
      obtain ⟨hUlen, hUrlen, _, hUcombR, hUsurj, hUli⟩ :=
        recoverUnimodularRows_spec d' resSR.linMap resSR.invLinMap B_hkz
          hTmulQ1 hTmulQ2 hBhkz_span
      have hlam_spec : ∀ r : Fin d', ((lamSq.getD r.val 0 : ℚ) : ℝ) =
          ‖gramSchmidt ℝ (realRowsOfList d' d' B_hkz) r‖ ^ 2 := gsNormSqList_spec hBhkz_li
      have hmu_spec : ∀ s r : Fin d',
          (((mu.getD s.val []).getD r.val 0 : ℚ) : ℝ) =
            gramSchmidtCoeff ℝ (realRowsOfList d' d' B_hkz) s r := gsMuList_spec hBhkz_li
      set x₀' := liftSubLatticeVec x.prog.numCols x.origin x.basis res.origin
      set B' := liftSubLatticeBasis x.prog.numCols x.basis d' res.basis
      have hx₀'_eq : x₀' = liftSubLatticeVec n x.origin x.basis res.origin := by
        simp [x₀', hPnumCols]
      have hx₀'_spec := liftSubLatticeVec_spec n x.origin x.basis res.origin
      have hB'_eq : B' = liftSubLatticeBasis n x.basis d' res.basis := by simp [B', hPnumCols]
      have hB'_spec := liftSubLatticeBasis_spec n x.basis d' res.basis hBli hK_inj
      have hlift_eq : ∀ w : Fin d' → ℤ,
          listToIntVec n x₀' + ∑ r : Fin d', w r • intRowsOfList d' n B' r =
            listToIntVec n x.origin +
              ∑ s : Fin x.basis.length,
                (listToIntVec x.basis.length res.origin +
                  listToIntMat x.basis.length d' res.basis *ᵥ w) s •
                    intRowsOfList x.basis.length n x.basis s := by
        intro w
        have hx0' : listToIntVec n x₀' = listToIntVec n x.origin +
            ∑ s : Fin x.basis.length,
              listToIntVec x.basis.length res.origin s •
                intRowsOfList x.basis.length n x.basis s := by
          rw [hx₀'_eq]; exact hx₀'_spec.2
        have hBw : ∑ r : Fin d', w r • intRowsOfList d' n B' r =
            ∑ s : Fin x.basis.length,
              (listToIntMat x.basis.length d' res.basis *ᵥ w) s •
                intRowsOfList x.basis.length n x.basis s := by
          rw [hB'_eq]; exact hB'_spec.2.2.2.2.1 w
        rw [hx0', hBw, add_assoc, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun s _ ↦ by rw [Pi.add_apply, add_smul]
      set a0 : LKAcc :=
        { done := false, hasHkz := false, hkzBasis := [], nextIdx := 0, found := none }
      have hstart_eq : lkScheme.start x = a0 := by
        rw [lkScheme_start, hah]; simp [d', hd'0, a0]
      have ha0_frame : Inv.frame x a0 := ⟨hvalid, Or.inl rfl, Nat.zero_le _, rfl⟩
      have hnext0 : lkScheme.next x a0 = some c0 := by
        rw [lkScheme_next]; dsimp only [a0]; rw [hah]; rfl
      -- Branch on the Babai flatness test `ratListSum lamSq ≤ 4 * D²`.
      by_cases hflat : ratListSum lamSq ≤ 4 * ((D * D : ℕ) : ℚ)
      · -- Case 3a: Babai nearest plane directly produces a feasible integer point!
        set xSol := lkBabaiSol x.prog.numCols d' x₀' B' U mu tCoord
        have habsorb0 : lkScheme.absorb x a0 (Sum.inl B_hkz) =
            { done := true, hasHkz := true, hkzBasis := B_hkz, nextIdx := 0,
              found := some xSol } := by
          rw [lkScheme_absorb]; dsimp only [a0]
          rw [hah]; simp only [Option.elim_some, Sum.elim_inl, id_eq]
          change (if decide (ratListSum lamSq ≤ 4 * ((D * D : ℕ) : ℚ)) then _ else _) = _
          simp only [hflat, decide_true, ↓reduceIte]; rfl
        have hnext1 : lkScheme.next x (lkScheme.absorb x a0 (Sum.inl B_hkz)) = none := by
          rw [habsorb0]; rfl
        set zBabList := decodeMixedRadix d' 0 mu tCoord (List.replicate d' 0) 0
        set zBab : Fin d' → ℤ := fun s ↦ zBabList.getD s.val 0
        set wBabList := combineIntRows d' d' U zBabList
        set wBab : Fin d' → ℤ := fun k ↦ wBabList.getD k.val 0
        have hwBab_eq : wBab = ∑ s : Fin d', zBab s • intRowsOfList d' d' U s := by
          funext k
          have hk := (combineIntRows_spec d' d' U zBabList).2 k
          simpa [wBab, wBabList, zBab, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
        obtain ⟨_, hbab_coord⟩ := decodeMixedRadix_babai hmu_spec
        have hdist_sq : ((D : ℝ) ^ 2) *
            ∑ j : Fin d',
              ((listToRatMat d' d' resSR.linMap).map (Rat.cast : ℚ → ℝ) *ᵥ
                ((fun k ↦ (wBab k : ℝ)) - fun j ↦ (listToRatVec d' resSR.center j : ℝ))) j ^ 2 ≤
            (D : ℝ) ^ 2 := by
          have hcenter := centerGSCoords_norm_sq_eq d' resSR.linMap resSR.invLinMap
            resSR.center B_hkz hTmulQ1 hTmulQ2 hBhkz_span hBhkz_li zBab
          rw [← hwBab_eq] at hcenter
          rw [hcenter]
          have hsum_lam : ∑ r : Fin d', ‖gramSchmidt ℝ (realRowsOfList d' d' B_hkz) r‖ ^ 2 ≤
              4 * (D : ℝ) ^ 2 := by
            have h1 : (ratListSum lamSq : ℝ) ≤ 4 * (D : ℝ) ^ 2 := by
              have hcast : ((ratListSum lamSq : ℚ) : ℝ) ≤ ((4 * ((D * D : ℕ) : ℚ) : ℚ) : ℝ) := by
                exact_mod_cast hflat
              simpa [sq] using hcast
            have hlen_lam : lamSq.length = d' := gsNormSqList_length d' d' G
            have hlist_eq : lamSq = (List.range d').map fun r ↦ lamSq.getD r 0 := by
              refine List.ext_getElem (by simp [hlen_lam]) fun i hi1 hi2 ↦ ?_
              simp only [List.getElem_map, List.getElem_range]
              rw [List.getD_eq_getElem _ _ hi1]
            have hsum_eq : (ratListSum lamSq : ℝ) =
                ∑ r : Fin d', ‖gramSchmidt ℝ (realRowsOfList d' d' B_hkz) r‖ ^ 2 := by
              conv_lhs => rw [hlist_eq, ratListSum_eq_sum]
              have hfin : ((List.range d').map fun r ↦ lamSq.getD r 0).sum =
                  ∑ r : Fin d', lamSq.getD r.val 0 := by
                rw [Fin.sum_univ_eq_sum_range (f := fun r ↦ lamSq.getD r 0)]
                clear * -
                induction d' with
                | zero => simp
                | succ m ih =>
                  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                    List.sum_singleton, ih, Finset.sum_range_succ]
              rw [hfin, Rat.cast_sum]
              exact Finset.sum_congr rfl fun r _ ↦ hlam_spec r
            rwa [← hsum_eq]
          calc ∑ r : Fin d',
                (projCoordR (realRowsOfList d' d' B_hkz) (fun s ↦ (zBab s : ℝ)) r -
                  (tCoord.getD r.val 0 : ℝ)) ^ 2 *
                  ‖gramSchmidt ℝ (realRowsOfList d' d' B_hkz) r‖ ^ 2
              ≤ ∑ r : Fin d',
                  (1 / 4 : ℝ) * ‖gramSchmidt ℝ (realRowsOfList d' d' B_hkz) r‖ ^ 2 := by
                refine Finset.sum_le_sum fun r _ ↦ ?_
                have hcr : |projCoordR (realRowsOfList d' d' B_hkz) (fun s ↦ (zBab s : ℝ)) r -
                    (tCoord.getD r.val 0 : ℝ)| ≤ 1 / 2 := hbab_coord r
                have hsq : (projCoordR (realRowsOfList d' d' B_hkz) (fun s ↦ (zBab s : ℝ)) r -
                    (tCoord.getD r.val 0 : ℝ)) ^ 2 ≤ 1 / 4 := by
                  rw [← sq_abs]
                  nlinarith [abs_nonneg
                    (projCoordR (realRowsOfList d' d' B_hkz) (fun s ↦ (zBab s : ℝ)) r -
                      (tCoord.getD r.val 0 : ℝ))]
                exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            _ = (1 / 4 : ℝ) *
                  ∑ r : Fin d', ‖gramSchmidt ℝ (realRowsOfList d' d' B_hkz) r‖ ^ 2 := by
                rw [← Finset.mul_sum]
            _ ≤ (1 / 4 : ℝ) * (4 * (D : ℝ) ^ 2) := by linarith
            _ = (D : ℝ) ^ 2 := by ring
        have hD_posR : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
        have hball_w : ∑ j : Fin d',
            ((listToRatMat d' d' resSR.linMap).map (Rat.cast : ℚ → ℝ) *ᵥ
              ((fun k ↦ (wBab k : ℝ)) - fun j ↦ (listToRatVec d' resSR.center j : ℝ))) j ^ 2 ≤
            1 := by nlinarith
        have hwBab_feasR : res.reduced.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ
            (fun k ↦ (wBab k : ℝ)) ≤ (fun i ↦ (res.reduced.toRhs i : ℝ)) := by
          set yVec := (listToRatMat d' d' resSR.linMap).map (Rat.cast : ℚ → ℝ) *ᵥ
            ((fun k ↦ (wBab k : ℝ)) - fun j ↦ (listToRatVec d' resSR.center j : ℝ))
          have hpt := hball_in yVec hball_w
          have hrec : (fun j ↦ (listToRatVec d' resSR.center j : ℝ)) +
              (listToRatMat d' d' resSR.invLinMap).map (Rat.cast : ℚ → ℝ) *ᵥ yVec =
              fun k ↦ (wBab k : ℝ) := by
            dsimp only [yVec]
            rw [mulVec_mulVec, hTmulR2, one_mulVec]
            ext k; simp
          rwa [hrec] at hpt
        have hwBab_feasZ : res.reduced.toMatrix *ᵥ wBab ≤ res.reduced.toRhs := fun i ↦ by
          have hi := hwBab_feasR i
          simp only [mulVec, dotProduct, Matrix.map_apply] at hi ⊢
          exact_mod_cast hi
        have hxSol_eq : xSol = liftSubLatticeVec n x₀' B' wBabList := by
          dsimp only [xSol]; rw [hPnumCols]; rfl
        have hxSol_spec := liftSubLatticeVec_spec n x₀' B' wBabList
        have hxSol_len : xSol.length = n := by rw [hxSol_eq]; exact hxSol_spec.1
        have hxSol_vec : listToIntVec n xSol =
            listToIntVec n x.origin +
              ∑ s : Fin x.basis.length,
                (listToIntVec x.basis.length res.origin +
                  listToIntMat x.basis.length d' res.basis *ᵥ wBab) s •
                    intRowsOfList x.basis.length n x.basis s := by
          have h1 : listToIntVec n xSol =
              listToIntVec n x₀' + ∑ r : Fin d', wBab r • intRowsOfList d' n B' r := by
            have hB'len : B'.length = d' := by rw [hB'_eq]; exact hB'_spec.1
            rw [hxSol_eq, hxSol_spec.2]
            congr 1
            refine Finset.sum_bij (fun r _ ↦ ⟨r.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
              (fun a _ b _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
              (fun r _ ↦ ⟨⟨r.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩) fun r _ ↦ rfl
          rw [h1, hlift_eq wBab]
        have hxSol_feas : P_box.toMatrix *ᵥ listToIntVec n xSol ≤ P_box.toRhs := by
          have hy_feas : Py.toMatrix *ᵥ
              (listToIntVec x.basis.length res.origin +
                listToIntMat x.basis.length d' res.basis *ᵥ wBab) ≤ Py.toRhs :=
            (hbijZ _).mpr ⟨wBab, rfl, hwBab_feasZ⟩
          have h2 := (restrictToSubLattice_int_iff x.prog x.origin x.basis _).mp hy_feas
          rw [hprog] at h2
          change P_box.toMatrix *ᵥ
            (listToIntVec n x.origin +
              ∑ s : Fin x.basis.length,
                (listToIntVec x.basis.length res.origin +
                  listToIntMat x.basis.length d' res.basis *ᵥ wBab) s •
                    intRowsOfList x.basis.length n x.basis s) ≤ P_box.toRhs at h2
          rwa [← hxSol_vec] at h2
        have hval := hval_of_feas xSol hxSol_len hxSol_feas
        have hloop := Scheme.Loop.child ha0_frame hnext0 hc0_eval (Scheme.Loop.done hnext1)
        have heval : lkScheme.Eval Inv x (Sum.inr (some xSol)) 2 1 := by
          have hcall := Scheme.Eval.call hnode hnotLeaf (by rw [hstart_eq]; exact hloop)
            (by rw [habsorb0]; exact hval)
          change lkScheme.Eval Inv x
            (Sum.inr (lkScheme.absorb x a0 (Sum.inl B_hkz)).found) 2 1 at hcall
          rw [habsorb0] at hcall; exact hcall
        have h2le : 2 ≤ A ^ d := by
          have hA64 : 64 ≤ A := by
            have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow 4 (n + 1) (by omega)
            dsimp only [A]; omega
          have hAd : 64 ≤ A ^ d :=
            hA64.trans (by simpa using Nat.pow_le_pow_right (by omega) hd_pos)
          omega
        refine ⟨some xSol, 2, 1, heval, h2le, hd_pos, ?_, fun h ↦ by cases h⟩
        intro sol hsol; cases hsol; exact ⟨hxSol_len, hxSol_feas⟩
      · -- Case 3b: `ratListSum lamSq > 4 * D²`. Branch over `0 .. cnt - 1`!
        push Not at hflat
        set j₀ := argmaxRatIdx d' lamSq
        set Rsq : ℚ := ((16 * d' ^ 5 * (D * D) : ℕ) : ℚ)
        set rad := sphereRadList d' j₀ lamSq Rsq
        set cnt := sphereBoxCount rad
        obtain ⟨hj₀_lt, hcnt_le⟩ := kannan_branch_count_le hd'1 hd'_le_n B_hkz hBhkz_hkz hflat
        have hj₀_lt' : j₀ < d' := hj₀_lt
        set k := d' - j₀
        have hk1 : 1 ≤ k := by omega
        have hkd : k ≤ d := by omega
        have hcnt_le_n : cnt ≤ (16 * (n + 1) ^ 4) ^ n :=
          hcnt_le.trans (Nat.pow_le_pow_right (by positivity) (by omega))
        have habsorb0 : lkScheme.absorb x a0 (Sum.inl B_hkz) =
            { done := false, hasHkz := true, hkzBasis := B_hkz, nextIdx := 0, found := none } := by
          rw [lkScheme_absorb]; dsimp only [a0]
          rw [hah]; simp only [Option.elim_some, Sum.elim_inl, id_eq]
          change (if decide (ratListSum lamSq ≤ 4 * ((D * D : ℕ) : ℚ)) then _ else _) = _
          have hnotle : ¬ ratListSum lamSq ≤ 4 * ((D * D : ℕ) : ℚ) := not_le.mpr hflat
          simp only [hnotle, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hB'_len : B'.length = d' := by simpa [B', hPnumCols] using hB'_spec.1
        have hB'_li : LinearIndependent ℝ (realRowsOfList d' n B') := by
          simpa [B', hPnumCols] using hB'_spec.2.2.2.1
        set Bc := (List.range j₀).map fun r ↦ combineIntRows B'.length n B' (U.getD r [])
        obtain ⟨hBc_len, hBc_rlen, hBc_row, hBc_li⟩ :=
          childBasis_spec (le_of_lt hj₀_lt) B' U hB'_len hB'_li hUli
        have hbranch_eval : ∀ idx : ℕ, idx < cnt →
            let a_i : LKAcc :=
              { done := false, hasHkz := true, hkzBasis := B_hkz, nextIdx := idx, found := none }
            ∃ (c : LKNode) (opt : Option (List ℤ)) (Nc Hc : ℕ),
              lkScheme.next x a_i = some c ∧
              lkScheme.Eval Inv c (Sum.inr opt) Nc Hc ∧
              Nc ≤ A ^ (d - k) ∧
              Hc ≤ d - k ∧
              (∀ sol, opt = some sol →
                sol.length = n ∧ P_box.toMatrix *ᵥ listToIntVec n sol ≤ P_box.toRhs) ∧
              (opt = none →
                let z := decodeMixedRadix d' j₀ mu tCoord rad idx
                let x₀c := liftSubLatticeVec n x₀' B' (combineIntRows d' d' U z)
                ∀ u : Fin n → ℤ,
                  P_box.toMatrix *ᵥ u ≤ P_box.toRhs →
                  u - listToIntVec n x₀c ∉
                    Submodule.span ℤ (Set.range (intRowsOfList j₀ n Bc))) := by
          intro idx hidx a_i
          have hnext_i : lkScheme.next x a_i =
              (lkChildSubLattice x.prog.numCols x.boxBound d' j₀ x₀' B' U mu tCoord rad idx).elim
                (some { kind := 2, prog := x.prog, boxBound := x.boxBound,
                        origin := [], basis := [] })
                fun p ↦ some { kind := 0, prog := x.prog, boxBound := x.boxBound,
                               origin := p.1, basis := p.2 } := by
            rw [lkScheme_next]; dsimp only [a_i]; rw [hah]
            simp only [Option.elim_some, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
            change (if decide (idx < cnt) then _ else none) = _
            simp only [hidx, decide_true, ↓reduceIte]; rfl
          set z := decodeMixedRadix d' j₀ mu tCoord rad idx
          set x₀c := liftSubLatticeVec n x₀' B' (combineIntRows d' d' U z)
          have hBc_len' : Bc.length = j₀ := hBc_len
          have hnorm := normalizeSubLattice_spec (n := n) (B_box := B_box) x₀c Bc (by
            rw [hBc_len']; exact hBc_li)
          have hchild_eq : lkChildSubLattice x.prog.numCols x.boxBound d' j₀ x₀' B' U mu tCoord
              rad idx = normalizeSubLattice n B_box x₀c Bc := by
            rw [hPnumCols, hbox]; rfl
          rw [hchild_eq] at hnext_i
          rcases hns : normalizeSubLattice n B_box x₀c Bc with _ | ⟨x₀_new, B_new⟩
          · rw [hns] at hnorm hnext_i
            dsimp only at hnorm
            set c2 : LKNode :=
              { kind := 2, prog := x.prog, boxBound := x.boxBound, origin := [], basis := [] }
            have hc2_node : Inv.node c2 := Or.inr (Or.inr ⟨rfl, hprog, hbox, rfl, rfl⟩)
            have hc2_isLeaf : lkScheme.isLeaf c2 = true := by rw [lkScheme_isLeaf]; simp [c2]
            have hc2_leaf : lkScheme.leaf c2 = Sum.inr none := by rw [lkScheme_leaf]; simp [c2]
            have hc2_eval : lkScheme.Eval Inv c2 (Sum.inr none) 1 0 := by
              rw [← hc2_leaf]; exact Scheme.Eval.leaf hc2_node hc2_isLeaf hval_none
            have h1le : 1 ≤ A ^ (d - k) :=
              Nat.one_le_pow (d - k) A (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (by positivity)))
            refine ⟨c2, none, 1, 0, hnext_i, hc2_eval, h1le, Nat.zero_le _,
              (fun _ h ↦ by cases h), fun _ u hu hmem ↦ ?_⟩
            have hubox : ∀ s : Fin n, |u s| ≤ (B_box : ℤ) :=
              ((addBoxBounds_int_iff P_orig B_box u).mp hu).2
            have hu_in : u ∈ {v : Fin n → ℤ | (∀ s, |v s| ≤ (B_box : ℤ)) ∧
                v - (fun s ↦ x₀c.getD s.val 0) ∈
                  Submodule.span ℤ (Set.range (intRowsOfList Bc.length n Bc))} := by
              refine ⟨hubox, ?_⟩
              rw [hBc_len']; exact hmem
            rw [hnorm] at hu_in; exact hu_in
          · rw [hns] at hnorm hnext_i
            obtain ⟨hx0n_len, hBn_le, hBn_rlen, hBn_li, haff_eq, hx0n_bd, hBn_bd⟩ := hnorm
            dsimp only at haff_eq
            have hBn_lt_d : B_new.length < d := by omega
            have hBn_le_dk : B_new.length ≤ d - k := by omega
            set c0' : LKNode :=
              { kind := 0, prog := x.prog, boxBound := x.boxBound,
                origin := x₀_new, basis := B_new }
            have hc0'_valid : IsValidSolveNode P_orig c0' :=
              ⟨rfl, hprog, hbox, hx0n_len, by change B_new.length ≤ n; omega,
                hBn_rlen, hBn_li, hx0n_bd, hBn_bd⟩
            obtain ⟨opt, Nc, Hc, heval_c, hNc_le, hHc_le, hopt_some, hopt_none⟩ :=
              ih B_new.length hBn_lt_d c0' rfl hc0'_valid
            have hNc_le' : Nc ≤ A ^ (d - k) :=
              hNc_le.trans (Nat.pow_le_pow_right
                (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (by positivity))) hBn_le_dk)
            refine ⟨c0', opt, Nc, Hc, hnext_i, heval_c, hNc_le', hHc_le.trans hBn_le_dk,
              hopt_some, fun hnone u hu hmem ↦ ?_⟩
            have hubox : ∀ s : Fin n, |u s| ≤ (B_box : ℤ) :=
              ((addBoxBounds_int_iff P_orig B_box u).mp hu).2
            have hu_in : u ∈ {v : Fin n → ℤ | (∀ s, |v s| ≤ (B_box : ℤ)) ∧
                v - (fun s ↦ x₀c.getD s.val 0) ∈
                  Submodule.span ℤ (Set.range (intRowsOfList Bc.length n Bc))} := by
              refine ⟨hubox, ?_⟩
              rw [hBc_len']; exact hmem
            rw [← haff_eq] at hu_in
            obtain ⟨y_new, hy_new⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hu_in.2
            have hu_eq : u = listToIntVec n x₀_new +
                ∑ s : Fin B_new.length,
                  y_new s • intRowsOfList B_new.length n B_new s := by
              funext s
              have hs := congrFun hy_new s
              simp only [Pi.sub_apply, Pi.add_apply, listToIntVec_apply, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul] at hs ⊢
              linarith
            have hy_feas : (restrictToSubLattice c0'.prog c0'.origin c0'.basis).toMatrix *ᵥ y_new ≤
                (restrictToSubLattice c0'.prog c0'.origin c0'.basis).toRhs := by
              rw [restrictToSubLattice_int_iff]
              change x.prog.toMatrix *ᵥ _ ≤ x.prog.toRhs
              rw [hprog]
              change P_box.toMatrix *ᵥ (listToIntVec n x₀_new +
                ∑ s : Fin B_new.length,
                  y_new s • intRowsOfList B_new.length n B_new s) ≤ P_box.toRhs
              rwa [← hu_eq]
            exact hopt_none hnone ⟨y_new, hy_feas⟩
        have hloop_from : ∀ rem : ℕ, ∀ idx : ℕ, idx + rem = cnt →
            let a_i : LKAcc :=
              { done := false, hasHkz := true, hkzBasis := B_hkz, nextIdx := idx, found := none }
            ∃ (a_f : LKAcc) (Nl Hl : ℕ),
              lkScheme.Loop Inv x a_i a_f Nl Hl ∧
              Nl ≤ rem * A ^ (d - k) ∧
              Hl ≤ d - k ∧
              (∀ sol, a_f.found = some sol →
                sol.length = n ∧ P_box.toMatrix *ᵥ listToIntVec n sol ≤ P_box.toRhs) ∧
              (a_f.found = none →
                ∀ j : ℕ, idx ≤ j → j < cnt →
                  let z := decodeMixedRadix d' j₀ mu tCoord rad j
                  let x₀c := liftSubLatticeVec n x₀' B' (combineIntRows d' d' U z)
                  ∀ u : Fin n → ℤ,
                    P_box.toMatrix *ᵥ u ≤ P_box.toRhs →
                    u - listToIntVec n x₀c ∉
                      Submodule.span ℤ (Set.range (intRowsOfList j₀ n Bc))) := by
          intro rem
          induction rem with
          | zero =>
            intro idx hidx a_i
            have hnext_done : lkScheme.next x a_i = none := by
              rw [lkScheme_next]; dsimp only [a_i]; rw [hah]
              simp only [Option.elim_some, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
              change (if decide (idx < cnt) then _ else none) = none
              have hnotlt : ¬ idx < cnt := by omega
              simp [hnotlt]
            refine ⟨a_i, 0, 0, Scheme.Loop.done hnext_done, by simp, Nat.zero_le _,
              (fun _ h ↦ by cases h), fun _ j hj1 hj2 ↦ by omega⟩
          | succ rem ih_rem =>
            intro idx hidx a_i
            have hidx_lt : idx < cnt := by omega
            have ha_i_frame : Inv.frame x a_i :=
              ⟨hvalid, Or.inr (by rw [hhkzIn_len, ← hL_eq_hkzIn]),
                (le_of_lt hidx_lt).trans hcnt_le_n, rfl⟩
            obtain ⟨c, opt, Nc, Hc, hnext_c, heval_c, hNc_le, hHc_le, hopt_some, hopt_none⟩ :=
              hbranch_eval idx hidx_lt
            cases opt with
            | some sol =>
              have habsorb_hit : lkScheme.absorb x a_i (Sum.inr (some sol)) =
                  { a_i with done := true, found := some sol } := by
                rw [lkScheme_absorb]; simp [a_i]
              have hnext_hit : lkScheme.next x (lkScheme.absorb x a_i (Sum.inr (some sol))) =
                  none := by rw [habsorb_hit]; rfl
              have hloop_c := Scheme.Loop.child ha_i_frame hnext_c heval_c
                (Scheme.Loop.done hnext_hit)
              have hNc_mul : Nc + 0 ≤ (rem + 1) * A ^ (d - k) := by
                calc Nc + 0 = Nc := Nat.add_zero _
                  _ ≤ 1 * A ^ (d - k) := by simpa using hNc_le
                  _ ≤ (rem + 1) * A ^ (d - k) := Nat.mul_le_mul_right _ (by omega)
              refine ⟨{ a_i with done := true, found := some sol }, Nc + 0, max Hc 0,
                by rw [← habsorb_hit]; exact hloop_c, hNc_mul, max_le hHc_le (Nat.zero_le _),
                ?_, fun h ↦ by cases h⟩
              intro s hs; cases hs; exact hopt_some sol rfl
            | none =>
              have habsorb_miss : lkScheme.absorb x a_i (Sum.inr none) =
                  { done := false, hasHkz := true, hkzBasis := B_hkz,
                    nextIdx := idx + 1, found := none } := by
                rw [lkScheme_absorb]; simp [a_i]
              obtain ⟨a_f, Nrest, Hrest, hloop_rest, hNr_le, hHr_le, hrest_some, hrest_none⟩ :=
                ih_rem (idx + 1) (by omega)
              have hloop_c := Scheme.Loop.child ha_i_frame hnext_c heval_c
                (by rw [habsorb_miss]; exact hloop_rest)
              have hNsum : Nc + Nrest ≤ (rem + 1) * A ^ (d - k) := by
                rw [Nat.succ_mul, Nat.add_comm (rem * A ^ (d - k))]
                exact Nat.add_le_add hNc_le hNr_le
              refine ⟨a_f, Nc + Nrest, max Hc Hrest, hloop_c, hNsum, max_le hHc_le hHr_le,
                hrest_some, fun hnone j hj1 hj2 ↦ ?_⟩
              rcases (show j = idx ∨ idx + 1 ≤ j by omega) with rfl | hgt
              · exact hopt_none rfl
              · exact hrest_none hnone j hgt hj2
        obtain ⟨a_f, Nl, Hl, hloop_br, hNl_le, hHl_le, haf_some, haf_none⟩ :=
          hloop_from cnt 0 (Nat.zero_add cnt)
        have hloop_all := Scheme.Loop.child ha0_frame hnext0 hc0_eval
          (by rw [habsorb0]; exact hloop_br)
        have hval_af : Inv.value (lkScheme.finish x a_f) := by
          change Inv.value (Sum.inr a_f.found)
          cases hf : a_f.found with
          | none => exact hval_none
          | some sol =>
            obtain ⟨hslen, hsfeas⟩ := haf_some sol hf
            exact hval_of_feas sol hslen hsfeas
        have heval_all : lkScheme.Eval Inv x (Sum.inr a_f.found) (1 + Nl + 1) (max 0 Hl + 1) :=
          Scheme.Eval.call hnode hnotLeaf (by rw [hstart_eq]; exact hloop_all) hval_af
        have hN_bound : 1 + Nl + 1 ≤ A ^ d := by
          have h1 : 1 + Nl + 1 ≤ 2 + cnt * A ^ (d - k) := by omega
          exact h1.trans (lk_tree_recurrence hk1 hkd hcnt_le)
        have hH_bound : max 0 Hl + 1 ≤ d := by rw [Nat.zero_max]; omega
        refine ⟨a_f.found, 1 + Nl + 1, max 0 Hl + 1, heval_all, hN_bound, hH_bound,
          haf_some, fun hnone ⟨y, hy⟩ ↦ ?_⟩
        obtain ⟨w, hy_eq, hw_feas⟩ := (hbijZ y).mp hy
        obtain ⟨z, hw_eq⟩ := hUsurj w
        have hw_feasR : res.reduced.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ
            (fun r ↦ (w r : ℝ)) ≤ (fun i ↦ (res.reduced.toRhs i : ℝ)) := fun i ↦ by
          have hi := hw_feas i
          simp only [mulVec, dotProduct, Matrix.map_apply] at hi ⊢
          exact_mod_cast hi
        have hout := hball_out (fun r ↦ (w r : ℝ)) hw_feasR
        have hcenter := centerGSCoords_norm_sq_eq d' resSR.linMap resSR.invLinMap
          resSR.center B_hkz hTmulQ1 hTmulQ2 hBhkz_span hBhkz_li z
        rw [← hw_eq] at hcenter
        have hball_all : ∑ r : Fin d',
            (projCoordR (realRowsOfList d' d' B_hkz) (fun s ↦ (z s : ℝ)) r -
              (tCoord.getD r.val 0 : ℝ)) ^ 2 *
              ‖gramSchmidt ℝ (realRowsOfList d' d' B_hkz) r‖ ^ 2 ≤ (Rsq : ℝ) := by
          rw [← hcenter]
          have hRsq_R : (Rsq : ℝ) = (D : ℝ) ^ 2 * (16 * (d' : ℝ) ^ 5) := by
            dsimp only [Rsq]; push_cast; ring
          rw [hRsq_R]
          exact mul_le_mul_of_nonneg_left hout (sq_nonneg _)
        have hball_suf : ∑ r ∈ Finset.univ.filter (fun r : Fin d' ↦ j₀ ≤ r.val),
            (projCoordR (realRowsOfList d' d' B_hkz) (fun s ↦ (z s : ℝ)) r -
              (tCoord.getD r.val 0 : ℝ)) ^ 2 *
              ‖gramSchmidt ℝ (realRowsOfList d' d' B_hkz) r‖ ^ 2 ≤ (Rsq : ℝ) :=
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans hball_all
        obtain ⟨idx, hidx_lt, hidx_suf, hidx_pref⟩ :=
          decodeMixedRadix_surj (le_of_lt hj₀_lt) hBhkz_li
            (by positivity) hlam_spec hmu_spec z hball_suf
        set zDec := decodeMixedRadix d' j₀ mu tCoord rad idx
        set x₀c := liftSubLatticeVec n x₀' B' (combineIntRows d' d' U zDec)
        set u : Fin n → ℤ :=
          listToIntVec n x.origin +
            ∑ s : Fin x.basis.length, y s • intRowsOfList x.basis.length n x.basis s
        have hu_feas : P_box.toMatrix *ᵥ u ≤ P_box.toRhs := by
          have h1 := (restrictToSubLattice_int_iff x.prog x.origin x.basis y).mp hy
          rw [hprog] at h1; exact h1
        have hu_mem : u - listToIntVec n x₀c ∈
            Submodule.span ℤ (Set.range (intRowsOfList j₀ n Bc)) := by
          have hu_eq : u = listToIntVec n x₀' + ∑ r : Fin d', w r • intRowsOfList d' n B' r := by
            rw [hlift_eq w]; dsimp only [u]
            change _ = listToIntVec n x.origin +
              ∑ s : Fin x.basis.length,
                (listToIntVec Py.numCols res.origin +
                  listToIntMat Py.numCols res.reduced.numCols res.basis *ᵥ w) s •
                    intRowsOfList x.basis.length n x.basis s
            rw [← hy_eq]
          set wShift : Fin d' → ℤ := ∑ s : Fin d', zDec.getD s.val 0 • intRowsOfList d' d' U s
          have hx₀c_eq : listToIntVec n x₀c =
              listToIntVec n x₀' + ∑ r : Fin d', wShift r • intRowsOfList d' n B' r := by
            have h1 := (liftSubLatticeVec_spec n x₀' B' (combineIntRows d' d' U zDec)).2
            have h2 := (combineIntRows_spec d' d' U zDec).2
            rw [show listToIntVec n x₀c = _ from h1]
            congr 1
            refine Finset.sum_bij (fun r _ ↦ ⟨r.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
              (fun a _ b _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
              (fun r _ ↦ ⟨⟨r.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩) fun r _ ↦ ?_
            have hr := h2 ⟨r.val, by omega⟩
            have hws : wShift ⟨r.val, by omega⟩ =
                (combineIntRows d' d' U zDec).getD r.val 0 := by
              rw [hr]; simp [wShift, Finset.sum_apply]
            change (combineIntRows d' d' U zDec).getD r.val 0 • _ = _
            rw [← hws]; rfl
          have hw_sub : w - wShift =
              ∑ r : Fin j₀, z ⟨r.val, by omega⟩ • intRowsOfList d' d' U ⟨r.val, by omega⟩ := by
            rw [hw_eq]
            dsimp only [wShift]
            rw [← Finset.sum_sub_distrib]
            have hfilt : ∑ s : Fin d',
                (z s • intRowsOfList d' d' U s - zDec.getD s.val 0 • intRowsOfList d' d' U s) =
                ∑ s ∈ Finset.univ.filter (fun s : Fin d' ↦ s.val < j₀),
                  z s • intRowsOfList d' d' U s := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              by_cases hs : s.val < j₀
              · rw [hidx_pref s hs]; simp [hs]
              · rw [hidx_suf s (not_lt.mp hs)]; simp [hs]
            rw [hfilt]
            refine Finset.sum_bij (fun s hs ↦ ⟨s.val, (Finset.mem_filter.mp hs).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a _ b _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
              (fun r _ ↦ ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩,
                by ext; rfl⟩) fun s _ ↦ rfl
          have hdiff_eq : u - listToIntVec n x₀c =
              ∑ r : Fin j₀, z ⟨r.val, by omega⟩ • intRowsOfList j₀ n Bc r := by
            rw [hu_eq, hx₀c_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            have h1 : ∑ s : Fin d',
                (w s • intRowsOfList d' n B' s - wShift s • intRowsOfList d' n B' s) =
                ∑ s : Fin d', (w - wShift) s • intRowsOfList d' n B' s :=
              Finset.sum_congr rfl fun s _ ↦ by rw [Pi.sub_apply, sub_smul]
            rw [h1, hw_sub]
            calc ∑ s : Fin d',
                  (∑ r : Fin j₀,
                    z ⟨r.val, by omega⟩ • intRowsOfList d' d' U ⟨r.val, by omega⟩) s •
                      intRowsOfList d' n B' s
                = ∑ s : Fin d', ∑ r : Fin j₀,
                    (z ⟨r.val, by omega⟩ * intRowsOfList d' d' U ⟨r.val, by omega⟩ s) •
                      intRowsOfList d' n B' s := by
                    refine Finset.sum_congr rfl fun s _ ↦ ?_
                    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
              _ = ∑ r : Fin j₀, z ⟨r.val, by omega⟩ •
                    ∑ s : Fin d', intRowsOfList d' d' U ⟨r.val, by omega⟩ s •
                      intRowsOfList d' n B' s := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun r _ ↦ ?_
                    rw [Finset.smul_sum]
                    refine Finset.sum_congr rfl fun s _ ↦ by rw [mul_smul]
              _ = ∑ r : Fin j₀, z ⟨r.val, by omega⟩ • intRowsOfList j₀ n Bc r :=
                    Finset.sum_congr rfl fun r _ ↦ by rw [hBc_row r]
          rw [hdiff_eq]
          exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
            (Submodule.subset_span ⟨r, rfl⟩)
        exact haf_none hnone idx (Nat.zero_le idx) hidx_lt u hu_feas hu_mem

/-- **Exact soundness and completeness of `lenstraFeas`**: returns `some x` of length `P.numCols`
satisfying `A x ≤ b` and `|x_j| ≤ boxBoundOfLP P` iff `P` has an integer solution, and `none`
iff `P` is integer-infeasible. -/
theorem lenstraFeas_spec (P : IntLPIneq) :
    (∀ x, lenstraFeas P = some x →
      x.length = P.numCols ∧
      P.toMatrix *ᵥ listToIntVec P.numCols x ≤ P.toRhs ∧
      ∀ j : Fin P.numCols, |x.getD j.val 0| ≤ (boxBoundOfLP P : ℤ)) ∧
    (lenstraFeas P = none ↔ ¬ ∃ x : Fin P.numCols → ℤ, P.toMatrix *ᵥ x ≤ P.toRhs) := by
  have hroot_valid := lkRoot_valid P
  have hilen : (identityIntMat P.numCols).length = P.numCols := (identityIntMat_spec P.numCols).1
  have hroot_len : (lkRoot P).basis.length = P.numCols := hilen
  obtain ⟨opt, N, H, heval, hN_le, _, hopt_some, hopt_none⟩ :=
    lkScheme_eval P P.numCols (lkRoot P) hroot_len hroot_valid
  have hfuel : 2 * N - 1 ≤ lkFuel P.numCols := by rw [lkFuel_eq]; omega
  have hrun : lkScheme.run (fun Q : IntLPIneq ↦ lkFuel Q.numCols) lkRoot P =
      some (Sum.inr opt) := Scheme.run_eq_some heval hfuel
  have hfeas_eq : lenstraFeas P = opt := by rw [lenstraFeas_eq, hrun]; rfl
  rw [hfeas_eq]
  have hroot_feas_iff :
      (∃ y : Fin (lkRoot P).basis.length → ℤ,
        (restrictToSubLattice (lkRoot P).prog (lkRoot P).origin (lkRoot P).basis).toMatrix *ᵥ y ≤
          (restrictToSubLattice (lkRoot P).prog (lkRoot P).origin (lkRoot P).basis).toRhs) ↔
      ∃ x : Fin P.numCols → ℤ, P.toMatrix *ᵥ x ≤ P.toRhs := by
    rw [exists_box_int_sol_of_int_sol P]
    constructor
    · rintro ⟨y, hy⟩
      have h1 := (restrictToSubLattice_int_iff (lkRoot P).prog (lkRoot P).origin
        (lkRoot P).basis y).mp hy
      exact ⟨_, h1⟩
    · rintro ⟨x, hx⟩
      refine ⟨fun s ↦ x ⟨s.val, by omega⟩, ?_⟩
      rw [restrictToSubLattice_int_iff]
      have hsum : listToIntVec (lkRoot P).prog.numCols (lkRoot P).origin +
          ∑ s : Fin (lkRoot P).basis.length,
            x ⟨s.val, by omega⟩ • intRowsOfList (lkRoot P).basis.length (lkRoot P).prog.numCols
              (lkRoot P).basis s = x := by
        change listToIntVec P.numCols (List.replicate P.numCols 0) +
          ∑ s : Fin (identityIntMat P.numCols).length,
            x ⟨s.val, by omega⟩ • intRowsOfList (identityIntMat P.numCols).length P.numCols
              (identityIntMat P.numCols) s = x
        funext k
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, listToIntVec_apply]
        have hklt : k.val < P.numCols := k.isLt
        have h0 : (List.replicate P.numCols (0 : ℤ)).getD k.val 0 = 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [hklt]), List.getElem_replicate]
        rw [h0, zero_add]
        have hterm : ∀ s : Fin (identityIntMat P.numCols).length,
            x ⟨s.val, by omega⟩ *
              intRowsOfList (identityIntMat P.numCols).length P.numCols (identityIntMat P.numCols)
                s k = if s.val = k.val then x k else 0 := fun s ↦ by
          have hent : intRowsOfList (identityIntMat P.numCols).length P.numCols
              (identityIntMat P.numCols) s k =
              intRowsOfList P.numCols P.numCols (identityIntMat P.numCols)
                ⟨s.val, by omega⟩ k := rfl
          rw [hent, (identityIntMat_spec P.numCols).2.2.1 ⟨s.val, by omega⟩ k]
          by_cases hsk : s.val = k.val
          · have hkeq : k = ⟨s.val, by omega⟩ := Fin.ext hsk.symm
            rw [← hkeq]; simp [hsk]
          · have hne : k ≠ ⟨s.val, by omega⟩ := fun h ↦ hsk (congrArg Fin.val h).symm
            simp [hsk, hne]
        change ∑ s : Fin (identityIntMat P.numCols).length,
            x ⟨s.val, by omega⟩ *
              intRowsOfList (identityIntMat P.numCols).length P.numCols (identityIntMat P.numCols)
                s k = x k
        rw [Finset.sum_congr rfl fun s _ ↦ hterm s]
        rw [Finset.sum_eq_single ⟨k.val, by omega⟩]
        · simp
        · intro s _ hs; have hne : s.val ≠ k.val := fun h ↦ hs (Fin.ext h); simp [hne]
        · intro hk; exact absurd (Finset.mem_univ _) hk
      rw [hsum]; exact hx
  constructor
  · intro x hx
    obtain ⟨hlen, hbox_feas⟩ := hopt_some x hx
    have ⟨hP, hbox⟩ := (addBoxBounds_int_iff P (boxBoundOfLP P) (listToIntVec P.numCols x)).mp
      hbox_feas
    exact ⟨hlen, hP, hbox⟩
  · constructor
    · intro hnone hfeas
      exact hopt_none hnone (hroot_feas_iff.mpr hfeas)
    · intro hno
      cases hopt : opt with
      | none => rfl
      | some sol =>
        obtain ⟨_, hbox_feas⟩ := hopt_some sol hopt
        exact absurd ⟨listToIntVec P.numCols sol,
          ((addBoxBounds_int_iff P (boxBoundOfLP P) _).mp hbox_feas).1⟩ hno

/-- **Exact soundness and completeness of `lenstraOpt`**: returns `some x` maximizing `cᵀ x` over
`{ x ∈ ℤ^n : A x ≤ b }` iff an integer solution exists and the objective is bounded above, and
`none` otherwise. -/
theorem lenstraOpt_spec (P : IntLPIneq) (c : List ℤ) :
    let cv : Fin P.numCols → ℤ := fun j ↦ c.getD j.val 0
    (∀ x, lenstraOpt P c = some x →
      x.length = P.numCols ∧
      P.toMatrix *ᵥ listToIntVec P.numCols x ≤ P.toRhs ∧
      ∀ x' : Fin P.numCols → ℤ, P.toMatrix *ᵥ x' ≤ P.toRhs →
        cv ⬝ᵥ x' ≤ cv ⬝ᵥ listToIntVec P.numCols x) ∧
    (lenstraOpt P c = none ↔
      ¬ ((∃ x : Fin P.numCols → ℤ, P.toMatrix *ᵥ x ≤ P.toRhs) ∧
         IneqBounded P.toMatrix P.toRhs cv)) := by
  intro cv
  have hlp := lpOptimize_spec P c
  have hfeas := lenstraFeas_spec P
  rcases hoptQ : lpOptimize P c with _ | xOptQ
  · have hnone : lenstraOpt P c = none := by rw [lenstraOpt_eq, hoptQ]; rfl
    rw [hnone]
    refine ⟨fun _ h ↦ (by cases h), ⟨fun _ ⟨hZ, hBdd⟩ ↦ ?_, fun _ ↦ rfl⟩⟩
    obtain ⟨x₀, hx₀⟩ := hZ
    have hQfeas : ∃ x : Fin P.numCols → ℚ,
        P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℚ)) := by
      refine ⟨fun j ↦ (x₀ j : ℚ), fun i ↦ ?_⟩
      have hi := hx₀ i; simp only [mulVec, dotProduct, Matrix.map_apply] at hi ⊢; exact_mod_cast hi
    have hQbdd := (ineqILP_bounded_iff_lp P.toMatrix P.toRhs cv ⟨x₀, hx₀⟩).mp hBdd
    exact hlp.2.mp hoptQ ⟨hQfeas, hQbdd⟩
  · rcases hfx0 : lenstraFeas P with _ | x0
    · have hnone : lenstraOpt P c = none := by
        rw [lenstraOpt_eq, hoptQ, Option.elim_some, hfx0]; rfl
      rw [hnone]
      refine ⟨fun _ h ↦ (by cases h), ⟨fun _ ⟨hZ, _⟩ ↦ hfeas.2.mp hfx0 hZ, fun _ ↦ rfl⟩⟩
    · obtain ⟨_, hxOptQ_feas, hxOptQ_opt⟩ := hlp.1 xOptQ hoptQ
      obtain ⟨hx0_len, hx0_feas, _⟩ := hfeas.1 x0 hfx0
      set lo0 : ℤ := intDotList P.numCols c x0
      set hi0 : ℤ := ratFloorInt (ratDotList P.numCols (c.map (Int.cast : ℤ → ℚ)) xOptQ)
      set rounds : ℕ := (hi0 - lo0).toNat.size + 1
      set body : ℕ × (ℤ × ℤ × List ℤ) → ℤ × ℤ × List ℤ := fun q ↦ lenstraOptStep P c q.2
      have hdot_hi : ∀ x' : Fin P.numCols → ℤ, P.toMatrix *ᵥ x' ≤ P.toRhs → cv ⬝ᵥ x' ≤ hi0 := by
        intro x' hx'
        have hx'Q : P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ (fun j ↦ (x' j : ℚ)) ≤
            (fun i ↦ (P.toRhs i : ℚ)) := fun i ↦ by
          have hi := hx' i; simp only [mulVec, dotProduct, Matrix.map_apply] at hi ⊢
          exact_mod_cast hi
        have hleQ := hxOptQ_opt (fun j ↦ (x' j : ℚ)) hx'Q
        have hrat_eq : ratDotList P.numCols (c.map (Int.cast : ℤ → ℚ)) xOptQ =
            (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℚ)) ⬝ᵥ
              (fun j : Fin P.numCols ↦ xOptQ.getD j.val 0) := by
          rw [ratDotList_eq_dotProduct]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1; dsimp only
          by_cases hj : j.val < c.length
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
              List.getD_eq_getElem _ _ hj]
          · rw [List.getD_eq_default _ _ (by rw [List.length_map]; exact Nat.le_of_not_lt hj),
              List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
            simp
        have hcast_x' : ((cv ⬝ᵥ x' : ℤ) : ℚ) =
            (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℚ)) ⬝ᵥ (fun j ↦ (x' j : ℚ)) := by
          simp [cv, dotProduct]
        have hle_rat : ((cv ⬝ᵥ x' : ℤ) : ℚ) ≤
            ratDotList P.numCols (c.map (Int.cast : ℤ → ℚ)) xOptQ := by
          rw [hcast_x', hrat_eq]; exact hleQ
        have hfl := (ratFloorInt_spec (ratDotList P.numCols (c.map (Int.cast : ℤ → ℚ)) xOptQ)).2
        have hlt : ((cv ⬝ᵥ x' : ℤ) : ℚ) < ((hi0 + 1 : ℤ) : ℚ) := by
          dsimp only [hi0]; push_cast; linarith
        have hltZ : cv ⬝ᵥ x' < hi0 + 1 := by exact_mod_cast hlt
        omega
      have hlo0_eq : lo0 = cv ⬝ᵥ listToIntVec P.numCols x0 := intDotList_eq_dotProduct _ _ _
      have hlo0_le_hi0 : lo0 ≤ hi0 := by rw [hlo0_eq]; exact hdot_hi _ hx0_feas
      let BSInv : ℕ → ℤ × ℤ × List ℤ → Prop := fun t st ↦
        st.1 ≤ st.2.1 ∧
        st.2.2.length = P.numCols ∧
        P.toMatrix *ᵥ listToIntVec P.numCols st.2.2 ≤ P.toRhs ∧
        st.1 ≤ cv ⬝ᵥ listToIntVec P.numCols st.2.2 ∧
        (∀ x' : Fin P.numCols → ℤ, P.toMatrix *ᵥ x' ≤ P.toRhs → cv ⬝ᵥ x' ≤ st.2.1) ∧
        (st.2.1 - st.1).toNat ≤ (hi0 - lo0).toNat / 2 ^ t
      have hbs_inv : ∀ t : ℕ, BSInv t (IndexFold.run body t (lo0, hi0, x0)).2 := by
        intro t
        induction t with
        | zero =>
          rw [IndexFold.run_zero]
          exact ⟨hlo0_le_hi0, hx0_len, hx0_feas, le_of_eq hlo0_eq, hdot_hi, by simp⟩
        | succ t ih =>
          rw [IndexFold.run_succ]
          set st := (IndexFold.run body t (lo0, hi0, x0)).2
          obtain ⟨hle, hblen, hbfeas, hblo, hbhi, hgap⟩ := ih
          change BSInv (t + 1) (lenstraOptStep P c st)
          rw [lenstraOptStep_eq]
          by_cases hlt : st.1 < st.2.1
          · simp only [hlt, decide_true, ↓reduceIte]
            set mid : ℤ := st.1 + (((st.2.1 - st.1 + 1).toNat / 2 : ℕ) : ℤ)
            have hmid_gt : st.1 < mid := by
              have : 1 ≤ (st.2.1 - st.1 + 1).toNat / 2 := by omega
              dsimp only [mid]; omega
            have hmid_le : mid ≤ st.2.1 := by
              have : (st.2.1 - st.1 + 1).toNat / 2 ≤ (st.2.1 - st.1).toNat := by omega
              dsimp only [mid]; omega
            have hhalf1 : (mid - 1 - st.1).toNat ≤ (st.2.1 - st.1).toNat / 2 := by
              dsimp only [mid]; omega
            have hhalf2 : (st.2.1 - mid).toNat ≤ (st.2.1 - st.1).toNat / 2 := by
              dsimp only [mid]; omega
            have hdiv_step : (st.2.1 - st.1).toNat / 2 ≤ (hi0 - lo0).toNat / 2 ^ (t + 1) := by
              rw [pow_succ, ← Nat.div_div_eq_div_mul]
              exact Nat.div_le_div_right hgap
            have hcut_spec := lenstraFeas_spec (addObjLowerBound P c mid)
            rcases hcf : lenstraFeas (addObjLowerBound P c mid) with _ | x'
            · simp only [Option.elim_none]
              refine ⟨by dsimp only; omega, hblen, hbfeas, hblo, fun x' hx' ↦ ?_,
                hhalf1.trans hdiv_step⟩
              dsimp only
              by_contra hgt
              push Not at hgt
              apply hcut_spec.2.mp hcf
              exact ⟨x', (addObjLowerBound_int_iff P c mid x').mpr
                ⟨hx', by change mid ≤ cv ⬝ᵥ x'; omega⟩⟩
            · simp only [Option.elim_some]
              obtain ⟨hx'len, hx'cut, _⟩ := hcut_spec.1 x' hcf
              obtain ⟨hx'P, hx'ge⟩ :=
                (addObjLowerBound_int_iff P c mid (listToIntVec P.numCols x')).mp hx'cut
              exact ⟨hmid_le, hx'len, hx'P, hx'ge, hbhi, hhalf2.trans hdiv_step⟩
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            have heq : st.1 = st.2.1 := by omega
            refine ⟨hle, hblen, hbfeas, hblo, hbhi, ?_⟩
            rw [heq, sub_self]; simp
      obtain ⟨hle_f, hflen, hffeas, hflo, hfhi, hfgap⟩ := hbs_inv rounds
      have hdiv0 : (hi0 - lo0).toNat / 2 ^ rounds = 0 := by
        refine Nat.div_eq_of_lt ?_
        have hlt1 : (hi0 - lo0).toNat < 2 ^ (hi0 - lo0).toNat.size := Nat.size_le.mp le_rfl
        exact hlt1.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
      rw [hdiv0, Nat.le_zero] at hfgap
      have hlo_eq_hi : (IndexFold.run body rounds (lo0, hi0, x0)).2.1 =
          (IndexFold.run body rounds (lo0, hi0, x0)).2.2.1 := by omega
      have hopt_some : lenstraOpt P c =
          some (IndexFold.run body rounds (lo0, hi0, x0)).2.2.2 := by
        rw [lenstraOpt_eq, hoptQ, Option.elim_some, hfx0, Option.elim_some]
      rw [hopt_some]
      refine ⟨fun x hx ↦ ?_, ⟨fun h ↦ (by cases h),
        fun hno ↦ absurd ⟨⟨_, hx0_feas⟩, ⟨hi0, hdot_hi⟩⟩ hno⟩⟩
      cases hx
      exact ⟨hflen, hffeas, fun x' hx' ↦ (hfhi x' hx').trans (hlo_eq_hi ▸ hflo)⟩

/-- **Exact soundness and completeness of `lenstraOptIneq`** on `IneqILPInput` (`Defs.lean`). -/
theorem lenstraOptIneq_spec (P : IneqILPInput) :
    (∀ x, lenstraOptIneq P = some x →
      x.length = P.numVars ∧
      IneqOptimal P.toMatrix P.toRhs P.toObj (listToIntVec P.numVars x)) ∧
    (lenstraOptIneq P = none ↔
      ¬ ((∃ x : Fin P.numVars → ℤ, IneqFeasible P.toMatrix P.toRhs x) ∧
         IneqBounded P.toMatrix P.toRhs P.toObj)) := by
  obtain ⟨_, _, hmat, hrhs⟩ := ineqInputToLP_spec P
  have hspec := lenstraOpt_spec (ineqInputToLP P) P.obj
  have hfeas_iff : ∀ x : Fin P.numVars → ℤ,
      (ineqInputToLP P).toMatrix *ᵥ x ≤ (ineqInputToLP P).toRhs ↔
        IneqFeasible P.toMatrix P.toRhs x := fun x ↦ by
    change (∀ i : Fin P.numConstraints,
        ((ineqInputToLP P).toMatrix *ᵥ x) i ≤ (ineqInputToLP P).toRhs i) ↔
      ∀ i : Fin P.numConstraints, (P.toMatrix *ᵥ x) i ≤ P.toRhs i
    rw [hmat, hrhs]
    rfl
  constructor
  · intro x hx
    obtain ⟨hlen, hfeas, hopt⟩ := hspec.1 x hx
    refine ⟨hlen, ⟨(hfeas_iff (listToIntVec P.numVars x)).mp hfeas, fun x' hx' ↦ ?_⟩⟩
    exact hopt x' ((hfeas_iff x').mpr hx')
  · rw [lenstraOptIneq_eq, hspec.2]
    have h1 : (∃ x : Fin (ineqInputToLP P).numCols → ℤ,
        (ineqInputToLP P).toMatrix *ᵥ x ≤ (ineqInputToLP P).toRhs) ↔
        (∃ x : Fin P.numVars → ℤ, IneqFeasible P.toMatrix P.toRhs x) :=
      exists_congr fun x ↦ hfeas_iff x
    have h2 : IneqBounded (ineqInputToLP P).toMatrix (ineqInputToLP P).toRhs
        (fun j ↦ P.obj.getD j.val 0) ↔ IneqBounded P.toMatrix P.toRhs P.toObj := by
      refine exists_congr fun U ↦ forall_congr' fun x ↦ ?_
      change (IneqFeasible (ineqInputToLP P).toMatrix (ineqInputToLP P).toRhs x →
          (fun j : Fin P.numVars ↦ P.obj.getD j.val 0) ⬝ᵥ x ≤ U) ↔
        (IneqFeasible P.toMatrix P.toRhs x → P.toObj ⬝ᵥ x ≤ U)
      rw [show IneqFeasible (ineqInputToLP P).toMatrix (ineqInputToLP P).toRhs x ↔
        IneqFeasible P.toMatrix P.toRhs x from hfeas_iff x]
      rfl
    rw [h1, h2]

end LKCorrectness

end Papers.arxiv_2409_03681
