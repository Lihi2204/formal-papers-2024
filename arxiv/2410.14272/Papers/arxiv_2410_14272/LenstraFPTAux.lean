module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14272.LenstraFPTDefs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegerSolution
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lenstra's Fixed-Dimension ILP Solver: Sublattice Linear Algebra and Leaf Correctness

Supporting mathematical lemmas for **Theorem 7 (`thm:lenstra`, `main.tex:286-289`)**:
root box-radius sufficiency via `Matrix.exists_int_mulVec_le_abs_le`, exact affine sublattice
correspondence under `liftVec`, `reduceConstraints`, and `makeChild`, leaf correctness for
dimensions `0` and `1` (`solveILP0`, `solveILP1`), and the outer-ball and inner-ball invariants
required by `shallowCutEllipsoid_complete`.
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib Cslib.Complexity Matrix Mathlib.Tactic.Matrix

/-! ### Bit-length and root box-radius bounds -/

private theorem intListBitSum_foldl_ge (l : List ℤ) (a : ℕ) :
    a ≤ l.foldl (fun acc z => acc + z.natAbs.size) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons z zs ih =>
    rw [List.foldl_cons]
    exact (Nat.le_add_right a z.natAbs.size).trans (ih _)

private theorem intListBitSum_foldl_mem {l : List ℤ} {z : ℤ} (hz : z ∈ l) (a : ℕ) :
    a + z.natAbs.size ≤ l.foldl (fun acc w => acc + w.natAbs.size) a := by
  induction l generalizing a with
  | nil => cases hz
  | cons w ws ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact intListBitSum_foldl_ge ws _
    · have h1 := ih hmem (a + w.natAbs.size)
      omega

private theorem progBitSum_foldl_ge (cs : List IntegerProgram.Inequality) (a : ℕ) :
    a ≤ cs.foldl (fun acc c => acc + c.rhs.natAbs.size + intListBitSum c.coeffs) a := by
  induction cs generalizing a with
  | nil => exact le_rfl
  | cons c cs' ih =>
    rw [List.foldl_cons]
    exact (by omega : a ≤ a + c.rhs.natAbs.size + intListBitSum c.coeffs).trans (ih _)

private theorem progBitSum_foldl_mem {cs : List IntegerProgram.Inequality}
    {c : IntegerProgram.Inequality} (hc : c ∈ cs) (a : ℕ) :
    a + c.rhs.natAbs.size + intListBitSum c.coeffs ≤
      cs.foldl (fun acc d => acc + d.rhs.natAbs.size + intListBitSum d.coeffs) a := by
  induction cs generalizing a with
  | nil => cases hc
  | cons d ds ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact progBitSum_foldl_ge ds _
    · have h1 := ih hmem (a + d.rhs.natAbs.size + intListBitSum d.coeffs)
      omega

theorem one_le_progBitSum (P : IntegerProgram) : 1 ≤ progBitSum P := by
  rw [progBitSum_eq]; omega

theorem progBitSum_ge_rhs {P : IntegerProgram} {c : IntegerProgram.Inequality}
    (hc : c ∈ P.constraints) : c.rhs.natAbs.size ≤ progBitSum P := by
  rw [progBitSum_eq]
  have := progBitSum_foldl_mem hc 0
  omega

theorem progBitSum_ge_coeff {P : IntegerProgram} {c : IntegerProgram.Inequality}
    (hc : c ∈ P.constraints) (j : ℕ) : (c.coeffs.getD j 0).natAbs.size ≤ progBitSum P := by
  by_cases hj : j < c.coeffs.length
  · rw [List.getD_eq_getElem _ _ hj]
    have h1 : (c.coeffs[j]).natAbs.size ≤ intListBitSum c.coeffs := by
      rw [intListBitSum_eq]
      simpa using intListBitSum_foldl_mem (List.getElem_mem hj) 0
    have h2 := progBitSum_foldl_mem hc 0
    rw [progBitSum_eq]
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

theorem natAbs_rhs_le_two_pow_progBitSum {P : IntegerProgram} {c : IntegerProgram.Inequality}
    (hc : c ∈ P.constraints) : c.rhs.natAbs ≤ 2 ^ progBitSum P :=
  (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by omega) (progBitSum_ge_rhs hc))

theorem natAbs_coeff_le_two_pow_progBitSum {P : IntegerProgram} {c : IntegerProgram.Inequality}
    (hc : c ∈ P.constraints) (j : ℕ) : (c.coeffs.getD j 0).natAbs ≤ 2 ^ progBitSum P :=
  (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by omega) (progBitSum_ge_coeff hc j))

theorem boxInequalities_coeff_natAbs_le_one {p E0 : ℕ} {c : IntegerProgram.Inequality}
    (hc : c ∈ boxInequalities p E0) (j : ℕ) : (c.coeffs.getD j 0).natAbs ≤ 1 := by
  rw [boxInequalities_eq] at hc
  simp only [List.mem_append, List.mem_map, List.mem_range] at hc
  rcases hc with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩ <;>
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hj : j < p
    · rw [List.getElem?_range hj]
      simp only [Option.map_some, Option.getD_some]
      split_ifs <;> decide
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp

theorem origConstraints_coeff_natAbs_le {P : IntegerProgram} {c : IntegerProgram.Inequality}
    (hc : c ∈ P.constraints ++ boxInequalities P.numVars (rootBoxExp P)) (j : ℕ) :
    (c.coeffs.getD j 0).natAbs ≤ 2 ^ progBitSum P := by
  rcases List.mem_append.mp hc with hP | hB
  · exact natAbs_coeff_le_two_pow_progBitSum hP j
  · exact (boxInequalities_coeff_natAbs_le_one hB j).trans Nat.one_le_two_pow

theorem boxInequalities_real_iff (p E0 : ℕ) (x : Fin p → ℝ) (ε : ℝ) :
    (∀ c ∈ boxInequalities p E0,
      (∑ r : Fin p, (c.coeffs.getD r.val 0 : ℝ) * x r) ≤ (c.rhs : ℝ) + ε) ↔
      ∀ r : Fin p, |x r| ≤ ((2 ^ E0 : ℕ) : ℝ) + ε := by
  have hsum : ∀ (s : ℤ) (r : Fin p),
      (∑ j : Fin p,
        ((((List.range p).map fun l => if l = r.val then s else 0).getD j.val 0 : ℤ) : ℝ) * x j) =
        (s : ℝ) * x r := fun s r => by
    have hterm : ∀ j : Fin p,
        ((((List.range p).map fun l => if l = r.val then s else 0).getD j.val 0 : ℤ) : ℝ) * x j =
          if j = r then (s : ℝ) * x r else 0 := fun j => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt,
        Option.map_some, Option.getD_some]
      by_cases h : j = r
      · subst h; simp
      · have hval : j.val ≠ r.val := fun hv => h (Fin.ext hv)
        simp [h, hval]
    simp_rw [hterm]
    simp
  rw [boxInequalities_eq]
  simp only [List.mem_append, List.mem_map, List.mem_range]
  constructor
  · intro hall r
    rw [abs_le]
    have hpos := hall _ (Or.inl ⟨r.val, r.isLt, rfl⟩)
    have hneg := hall _ (Or.inr ⟨r.val, r.isLt, rfl⟩)
    dsimp only at hpos hneg
    rw [hsum 1 r] at hpos
    rw [hsum (-1) r] at hneg
    push_cast at hpos hneg ⊢
    constructor <;> linarith
  · intro habs c hc
    rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · dsimp only
      rw [hsum 1 ⟨r, hr⟩]
      have := (abs_le.mp (habs ⟨r, hr⟩)).2
      push_cast at this ⊢; linarith
    · dsimp only
      rw [hsum (-1) ⟨r, hr⟩]
      have := (abs_le.mp (habs ⟨r, hr⟩)).1
      push_cast at this ⊢; linarith

theorem boxInequalities_int_iff (p E0 : ℕ) (x : Fin p → ℤ) :
    (∀ c ∈ boxInequalities p E0,
      (∑ r : Fin p, c.coeffs.getD r.val 0 * x r) ≤ c.rhs) ↔
      ∀ r : Fin p, |x r| ≤ ((2 ^ E0 : ℕ) : ℤ) := by
  have hR := boxInequalities_real_iff p E0 (fun r => (x r : ℝ)) 0
  constructor
  · intro h r
    have h1 : ∀ c ∈ boxInequalities p E0,
        (∑ j : Fin p, (c.coeffs.getD j.val 0 : ℝ) * (x j : ℝ)) ≤ (c.rhs : ℝ) + 0 := by
      intro c hc
      rw [add_zero]
      exact_mod_cast h c hc
    have hr := (hR.mp h1) r
    rw [add_zero] at hr
    exact_mod_cast hr
  · intro h c hc
    have h1 : ∀ r : Fin p, |(x r : ℝ)| ≤ ((2 ^ E0 : ℕ) : ℝ) + 0 := fun r => by
      rw [add_zero]; exact_mod_cast h r
    have hcR := (hR.mpr h1) c hc
    rw [add_zero] at hcR
    exact_mod_cast hcR

/-- Augmenting `P` with `boxInequalities P.numVars (rootBoxExp P)` preserves integer feasibility
by `Matrix.exists_int_mulVec_le_abs_le`. -/
theorem feasible_iff_augmented (P : IntegerProgram) :
    P ∈ IntegerProgram.Feasible ↔
      ∃ x : Fin P.numVars → ℤ,
        ∀ c ∈ P.constraints ++ boxInequalities P.numVars (rootBoxExp P),
          ∑ r : Fin P.numVars, c.coeffs.getD r.val 0 * x r ≤ c.rhs := by
  constructor
  · rintro ⟨x₀, hx₀⟩
    let m := P.constraints.length
    let p := P.numVars
    let B := 2 ^ progBitSum P
    let A : Matrix (Fin m) (Fin p) ℤ := fun i j => P.constraints[i.val].coeffs.getD j.val 0
    let b : Fin m → ℤ := fun i => P.constraints[i.val].rhs
    have hA : ∀ i j, |A i j| ≤ (B : ℕ) := fun i j => by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast natAbs_coeff_le_two_pow_progBitSum (List.getElem_mem i.isLt) j.val
    have hb : ∀ i, |b i| ≤ (B : ℕ) := fun i => by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast natAbs_rhs_le_two_pow_progBitSum (List.getElem_mem i.isLt)
    have hAx₀ : A *ᵥ x₀ ≤ b := fun i => hx₀ _ (List.getElem_mem i.isLt)
    obtain ⟨x, hx, hxB⟩ := Matrix.exists_int_mulVec_le_abs_le hA hb hAx₀
    refine ⟨x, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hP | hBox
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
      exact hx ⟨i, hi⟩
    · refine (boxInequalities_int_iff p (rootBoxExp P) x).mpr (fun r => ?_) c hBox
      have hr := hxB r
      simp only [Fintype.card_fin] at hr
      have hD_le : Matrix.nonnegIntSolutionBound m (2 * p + m) (B + 1) ≤ 2 ^ rootBoxExp P := by
        have hsz := Matrix.size_nonnegIntSolutionBound_le m (2 * p + m) (B + 1)
        have hB1 : (B + 1).size ≤ progBitSum P + 2 := by
          have ha := Nat.size_add_le_max (2 ^ progBitSum P) 1
          rw [Nat.size_pow, Nat.size_one] at ha; dsimp only [B]; omega
        have hmono : Matrix.nonnegIntSolutionBits m (2 * p + m) (B + 1).size ≤
            Matrix.nonnegIntSolutionBits m (2 * p + m) (progBitSum P + 2) := by
          dsimp only [Matrix.nonnegIntSolutionBits]
          gcongr
        have hbits : (Matrix.nonnegIntSolutionBound m (2 * p + m) (B + 1)).size ≤ rootBoxExp P := by
          rw [rootBoxExp_eq]; dsimp only [m, p] at hsz hmono ⊢; omega
        exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by omega) hbits)
      exact hr.trans (by exact_mod_cast hD_le)
  · rintro ⟨x, hx⟩
    exact ⟨x, fun c hc => hx c (List.mem_append_left _ hc)⟩

/-! ### Rectangular matrix view, `liftVec`, `checkOrig`, and `reduceConstraints` -/

/-- Rectangular `m × n` integer matrix represented by a row-major `List (List ℤ)`. -/
@[expose] def toIntMatRect (m n : ℕ) (M : List (List ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  fun i j => rowEntry M i.val j.val

theorem liftVec_length (nd : LenstraNode) (y : List ℤ) :
    (liftVec nd y).length = nd.origDim := by
  simp [liftVec_eq]

theorem liftVec_getD (nd : LenstraNode) (y : List ℤ) {r : ℕ} (hr : r < nd.origDim) :
    (liftVec nd y).getD r 0 =
      nd.x0.getD r 0 + ∑ j : Fin nd.dim, rowEntry nd.basisB r j.val * y.getD j.val 0 := by
  rw [liftVec_eq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some,
    Option.getD_some, ListMatrix.dotProduct_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [rowEntry, ofList_apply]

theorem checkOrig_eq_true_iff (nd : LenstraNode) (x : List ℤ) :
    checkOrig nd x = true ↔
      ∀ c ∈ nd.origConstraints,
        ∑ r : Fin nd.origDim, c.coeffs.getD r.val 0 * x.getD r.val 0 ≤ c.rhs := by
  rw [checkOrig_eq]; unfold IntegerProgram.check
  simp only [List.all_eq_true, decide_eq_true_eq]
  refine forall₂_congr fun c _ => ?_
  rw [ListMatrix.dotProduct_eq]
  simp only [dotProduct, ofList_apply]

/-- Reduced constraint evaluation identity over `ℝ`: evaluating a reduced constraint at `y`
equals evaluating the original constraint at `x0 + B *ᵥ y`. -/
theorem reduceConstraints_eval_real (nd : LenstraNode) (c : IntegerProgram.Inequality)
    (y : Fin nd.dim → ℝ) :
    let coeffs' := (List.range nd.dim).map fun j =>
      ListMatrix.dotProduct nd.origDim c.coeffs
        ((List.range nd.origDim).map fun r => rowEntry nd.basisB r j)
    let rhs' := c.rhs - ListMatrix.dotProduct nd.origDim c.coeffs nd.x0
    (∑ j : Fin nd.dim, (coeffs'.getD j.val 0 : ℝ) * y j) - (rhs' : ℝ) =
      (∑ r : Fin nd.origDim, (c.coeffs.getD r.val 0 : ℝ) *
        ((nd.x0.getD r.val 0 : ℝ) +
          ∑ j : Fin nd.dim, (rowEntry nd.basisB r.val j.val : ℝ) * y j)) - (c.rhs : ℝ) := by
  intro coeffs' rhs'
  have hcoeff : ∀ j : Fin nd.dim,
      (coeffs'.getD j.val 0 : ℝ) =
        ∑ r : Fin nd.origDim,
          (c.coeffs.getD r.val 0 : ℝ) * (rowEntry nd.basisB r.val j.val : ℝ) := by
    intro j
    dsimp only [coeffs']
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt, Option.map_some,
      Option.getD_some, ListMatrix.dotProduct_eq]
    simp only [dotProduct, ofList_apply, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [List.getD_eq_getElem?_getD]
  have hrhs : (rhs' : ℝ) = (c.rhs : ℝ) -
      ∑ r : Fin nd.origDim, (c.coeffs.getD r.val 0 : ℝ) * (nd.x0.getD r.val 0 : ℝ) := by
    dsimp only [rhs']
    rw [ListMatrix.dotProduct_eq]
    simp [dotProduct, ofList_apply]
  simp_rw [hcoeff, hrhs, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsplit : ∑ r : Fin nd.origDim, (c.coeffs.getD r.val 0 : ℝ) *
      ((nd.x0.getD r.val 0 : ℝ) +
        ∑ j : Fin nd.dim, (rowEntry nd.basisB r.val j.val : ℝ) * y j) =
      (∑ r : Fin nd.origDim, (c.coeffs.getD r.val 0 : ℝ) * (nd.x0.getD r.val 0 : ℝ)) +
      (∑ r : Fin nd.origDim, ∑ j : Fin nd.dim,
        (c.coeffs.getD r.val 0 : ℝ) * (rowEntry nd.basisB r.val j.val : ℝ) * y j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  ring

theorem reduceConstraints_eval_int (nd : LenstraNode) (c : IntegerProgram.Inequality)
    (y : Fin nd.dim → ℤ) :
    let coeffs' := (List.range nd.dim).map fun j =>
      ListMatrix.dotProduct nd.origDim c.coeffs
        ((List.range nd.origDim).map fun r => rowEntry nd.basisB r j)
    let rhs' := c.rhs - ListMatrix.dotProduct nd.origDim c.coeffs nd.x0
    (∑ j : Fin nd.dim, coeffs'.getD j.val 0 * y j) - rhs' =
      (∑ r : Fin nd.origDim, c.coeffs.getD r.val 0 *
        (nd.x0.getD r.val 0 + ∑ j : Fin nd.dim, rowEntry nd.basisB r.val j.val * y j)) - c.rhs := by
  have hR := reduceConstraints_eval_real nd c (fun j => (y j : ℝ))
  exact_mod_cast hR

/-- Feasibility of the affine sublattice represented by `nd`. -/
@[expose] def nodeFeasible (nd : LenstraNode) : Prop :=
  ∃ y : Fin nd.dim → ℤ, ∀ c ∈ nd.origConstraints,
    ∑ r : Fin nd.origDim, c.coeffs.getD r.val 0 *
      (nd.x0.getD r.val 0 + ∑ j : Fin nd.dim, rowEntry nd.basisB r.val j.val * y j) ≤ c.rhs

theorem mem_reduced_int_iff (nd : LenstraNode) (y : Fin nd.dim → ℤ) :
    (∀ c' ∈ reduceConstraints nd, ∑ j : Fin nd.dim, c'.coeffs.getD j.val 0 * y j ≤ c'.rhs) ↔
      ∀ c ∈ nd.origConstraints,
        ∑ r : Fin nd.origDim, c.coeffs.getD r.val 0 *
          (nd.x0.getD r.val 0 + ∑ j : Fin nd.dim, rowEntry nd.basisB r.val j.val * y j) ≤
          c.rhs := by
  rw [reduceConstraints_eq]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun c _ => ?_
  have heq := reduceConstraints_eval_int nd c y
  dsimp only at heq ⊢
  omega

theorem mem_fattenedPolytope_int_iff (nd : LenstraNode) (y : Fin nd.dim → ℤ) :
    (fun j => (y j : ℝ)) ∈ fattenedPolytope nd.dim (reduceConstraints nd) ↔
      ∀ c ∈ nd.origConstraints,
        ∑ r : Fin nd.origDim, c.coeffs.getD r.val 0 *
          (nd.x0.getD r.val 0 + ∑ j : Fin nd.dim, rowEntry nd.basisB r.val j.val * y j) ≤
          c.rhs := by
  rw [← mem_reduced_int_iff, mem_fattenedPolytope_iff]
  refine forall₂_congr fun c' _ => ?_
  constructor
  · intro hR
    have hcast : ((∑ j : Fin nd.dim, c'.coeffs.getD j.val 0 * y j : ℤ) : ℝ) ≤
        (c'.rhs : ℝ) + 1 / 2 := by
      simpa using hR
    have hlt : ((∑ j : Fin nd.dim, c'.coeffs.getD j.val 0 * y j : ℤ) : ℝ) <
        ((c'.rhs + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have hltZ : (∑ j : Fin nd.dim, c'.coeffs.getD j.val 0 * y j) < c'.rhs + 1 := by
      exact_mod_cast hlt
    omega
  · intro hZ
    have hcast : ((∑ j : Fin nd.dim, c'.coeffs.getD j.val 0 * y j : ℤ) : ℝ) ≤ (c'.rhs : ℝ) := by
      exact_mod_cast hZ
    push_cast at hcast
    linarith

theorem checkOrig_liftVec_iff (nd : LenstraNode) (y : List ℤ) :
    checkOrig nd (liftVec nd y) = true ↔
      ∀ c ∈ nd.origConstraints,
        ∑ r : Fin nd.origDim, c.coeffs.getD r.val 0 *
          (nd.x0.getD r.val 0 + ∑ j : Fin nd.dim, rowEntry nd.basisB r.val j.val * y.getD j.val 0) ≤
          c.rhs := by
  rw [checkOrig_eq_true_iff]
  refine forall₂_congr fun c _ => ?_
  have hsum : ∑ r : Fin nd.origDim, c.coeffs.getD r.val 0 * (liftVec nd y).getD r.val 0 =
      ∑ r : Fin nd.origDim, c.coeffs.getD r.val 0 *
        (nd.x0.getD r.val 0 + ∑ j : Fin nd.dim, rowEntry nd.basisB r.val j.val * y.getD j.val 0) :=
    Finset.sum_congr rfl fun r _ => by rw [liftVec_getD nd y r.isLt]
  rw [hsum]

theorem nodeFeasible_of_checkOrig_liftVec {nd : LenstraNode} {y : List ℤ}
    (h : checkOrig nd (liftVec nd y) = true) : nodeFeasible nd :=
  ⟨fun j => y.getD j.val 0, (checkOrig_liftVec_iff nd y).mp h⟩

/-! ### Outer-ball and inner-ball invariants for a valid node -/

theorem coord_bound_of_mem_fattened (P : IntegerProgram) (nd : LenstraNode)
    (hOrig : nd.origDim = P.numVars)
    (hCs : nd.origConstraints = P.constraints ++ boxInequalities P.numVars (rootBoxExp P))
    (hBox : nd.boxExp = rootBoxExp P)
    (hLB : toIntMatRect nd.dim nd.origDim nd.leftInvLB *
      toIntMatRect nd.origDim nd.dim nd.basisB = 1)
    (hx0 : ∀ r < nd.origDim, (nd.x0.getD r 0).natAbs ≤ 2 ^ nd.nodeExp)
    (hLB_bd : ∀ j r, j < nd.dim → r < nd.origDim →
      (rowEntry nd.leftInvLB j r).natAbs ≤ 2 ^ nd.nodeExp)
    {y : Fin nd.dim → ℝ} (hy : y ∈ fattenedPolytope nd.dim (reduceConstraints nd)) :
    ∀ j : Fin nd.dim, |y j| ≤ (2 : ℝ) ^ (nd.origDim + 2 * nd.nodeExp + nd.boxExp + 2) := by
  let xR : Fin nd.origDim → ℝ := fun r =>
    (nd.x0.getD r.val 0 : ℝ) + ∑ j : Fin nd.dim, (rowEntry nd.basisB r.val j.val : ℝ) * y j
  have hxR_bd : ∀ r : Fin nd.origDim, |xR r| ≤ (2 : ℝ) ^ nd.boxExp + 1 / 2 := by
    have hbox_mem : ∀ c ∈ boxInequalities nd.origDim nd.boxExp,
        (∑ r : Fin nd.origDim, (c.coeffs.getD r.val 0 : ℝ) * xR r) ≤ (c.rhs : ℝ) + 1 / 2 := by
      intro c hc
      have hc_orig : c ∈ nd.origConstraints := by
        rw [hCs, ← hOrig, ← hBox]
        exact List.mem_append_right _ hc
      have hc_red := hy _ (List.mem_map_of_mem hc_orig)
      have hev := reduceConstraints_eval_real nd c y
      dsimp only at hc_red hev
      linarith
    have := (boxInequalities_real_iff nd.origDim nd.boxExp xR (1 / 2)).mp hbox_mem
    simpa [Nat.cast_pow, Nat.cast_ofNat] using this
  have hLB_R : (toIntMatRect nd.dim nd.origDim nd.leftInvLB).map (Int.cast : ℤ → ℝ) *
      (toIntMatRect nd.origDim nd.dim nd.basisB).map (Int.cast : ℤ → ℝ) = 1 := by
    ext i l
    have h := congrFun (congrFun hLB i) l
    simp only [Matrix.mul_apply, toIntMatRect, Matrix.one_apply] at h
    simp only [Matrix.mul_apply, Matrix.map_apply, toIntMatRect, Matrix.one_apply]
    have hR : ((∑ r : Fin nd.origDim,
        rowEntry nd.leftInvLB i.val r.val * rowEntry nd.basisB r.val l.val : ℤ) : ℝ) =
        ((if i = l then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast h
    simpa [apply_ite] using hR
  have hy_rec : ∀ j : Fin nd.dim,
      y j = ∑ r : Fin nd.origDim,
        (rowEntry nd.leftInvLB j.val r.val : ℝ) * (xR r - (nd.x0.getD r.val 0 : ℝ)) := by
    intro j
    have h1 := congrFun (congrArg (· *ᵥ y) hLB_R) j
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h1
    rw [← h1]
    simp only [mulVec, dotProduct, Matrix.map_apply, toIntMatRect]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1; simp [xR]
  intro j
  rw [hy_rec j]
  have htri : |∑ r : Fin nd.origDim,
      (rowEntry nd.leftInvLB j.val r.val : ℝ) * (xR r - (nd.x0.getD r.val 0 : ℝ))| ≤
      ∑ r : Fin nd.origDim,
        |(rowEntry nd.leftInvLB j.val r.val : ℝ) * (xR r - (nd.x0.getD r.val 0 : ℝ))| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ r : Fin nd.origDim,
      |(rowEntry nd.leftInvLB j.val r.val : ℝ) * (xR r - (nd.x0.getD r.val 0 : ℝ))| ≤
        (2 : ℝ) ^ (2 * nd.nodeExp + nd.boxExp + 2) := fun r => by
    rw [abs_mul]
    have hL : |(rowEntry nd.leftInvLB j.val r.val : ℝ)| ≤ (2 : ℝ) ^ nd.nodeExp := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast hLB_bd j.val r.val j.isLt r.isLt
    have hx0r : |(nd.x0.getD r.val 0 : ℝ)| ≤ (2 : ℝ) ^ nd.nodeExp := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast hx0 r.val r.isLt
    have hdiff : |xR r - (nd.x0.getD r.val 0 : ℝ)| ≤ (2 : ℝ) ^ (nd.nodeExp + nd.boxExp + 2) := by
      have hsub := abs_sub (xR r) (nd.x0.getD r.val 0 : ℝ)
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ nd.boxExp := one_le_pow₀ (by norm_num)
      have h2 : (2 : ℝ) ^ nd.boxExp + 1 / 2 ≤ (2 : ℝ) ^ (nd.nodeExp + nd.boxExp + 1) := by
        have hle : (2 : ℝ) ^ nd.boxExp ≤ (2 : ℝ) ^ (nd.nodeExp + nd.boxExp) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow : (2 : ℝ) ^ (nd.nodeExp + nd.boxExp + 1) =
            2 * (2 : ℝ) ^ (nd.nodeExp + nd.boxExp) := by rw [pow_succ]; ring
        linarith
      have h3 : (2 : ℝ) ^ nd.nodeExp ≤ (2 : ℝ) ^ (nd.nodeExp + nd.boxExp + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow2 : (2 : ℝ) ^ (nd.nodeExp + nd.boxExp + 2) =
          2 * (2 : ℝ) ^ (nd.nodeExp + nd.boxExp + 1) := by rw [pow_succ]; ring
      linarith [hxR_bd r]
    calc |(rowEntry nd.leftInvLB j.val r.val : ℝ)| * |xR r - (nd.x0.getD r.val 0 : ℝ)|
        ≤ (2 : ℝ) ^ nd.nodeExp * (2 : ℝ) ^ (nd.nodeExp + nd.boxExp + 2) :=
          mul_le_mul hL hdiff (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (2 * nd.nodeExp + nd.boxExp + 2) := by
          rw [← pow_add]; congr 1; omega
  have hsum_le : ∑ r : Fin nd.origDim,
      |(rowEntry nd.leftInvLB j.val r.val : ℝ) * (xR r - (nd.x0.getD r.val 0 : ℝ))| ≤
      (nd.origDim : ℝ) * (2 : ℝ) ^ (2 * nd.nodeExp + nd.boxExp + 2) := by
    calc _ ≤ ∑ _r : Fin nd.origDim, (2 : ℝ) ^ (2 * nd.nodeExp + nd.boxExp + 2) :=
          Finset.sum_le_sum fun r _ => hterm r
      _ = (nd.origDim : ℝ) * (2 : ℝ) ^ (2 * nd.nodeExp + nd.boxExp + 2) := by simp
  have hp2 : (nd.origDim : ℝ) ≤ (2 : ℝ) ^ nd.origDim := by
    exact_mod_cast Nat.lt_two_pow_self.le
  calc |∑ r : Fin nd.origDim,
        (rowEntry nd.leftInvLB j.val r.val : ℝ) * (xR r - (nd.x0.getD r.val 0 : ℝ))|
      ≤ (nd.origDim : ℝ) * (2 : ℝ) ^ (2 * nd.nodeExp + nd.boxExp + 2) := htri.trans hsum_le
    _ ≤ (2 : ℝ) ^ nd.origDim * (2 : ℝ) ^ (2 * nd.nodeExp + nd.boxExp + 2) :=
        mul_le_mul_of_nonneg_right hp2 (by positivity)
    _ = (2 : ℝ) ^ (nd.origDim + 2 * nd.nodeExp + nd.boxExp + 2) := by rw [← pow_add]; congr 1; omega

theorem outer_ball_of_node (P : IntegerProgram) (nd : LenstraNode)
    (hOrig : nd.origDim = P.numVars) (hdim : nd.dim ≤ nd.origDim)
    (hCs : nd.origConstraints = P.constraints ++ boxInequalities P.numVars (rootBoxExp P))
    (hBox : nd.boxExp = rootBoxExp P)
    (hLB : toIntMatRect nd.dim nd.origDim nd.leftInvLB *
      toIntMatRect nd.origDim nd.dim nd.basisB = 1)
    (hx0 : ∀ r < nd.origDim, (nd.x0.getD r 0).natAbs ≤ 2 ^ nd.nodeExp)
    (hLB_bd : ∀ j r, j < nd.dim → r < nd.origDim →
      (rowEntry nd.leftInvLB j r).natAbs ≤ 2 ^ nd.nodeExp) :
    ∀ y ∈ fattenedPolytope nd.dim (reduceConstraints nd),
      y ⬝ᵥ y ≤ ((2 : ℝ) ^ (ellipsoidInputOfNode nd).expR) ^ 2 := by
  intro y hy
  have hc := coord_bound_of_mem_fattened P nd hOrig hCs hBox hLB hx0 hLB_bd hy
  have hsq : y ⬝ᵥ y ≤
      (nd.dim : ℝ) * ((2 : ℝ) ^ (nd.origDim + 2 * nd.nodeExp + nd.boxExp + 2)) ^ 2 := by
    calc y ⬝ᵥ y = ∑ j : Fin nd.dim, (y j) ^ 2 := by
          simp [dotProduct, sq]
      _ ≤ ∑ _j : Fin nd.dim, ((2 : ℝ) ^ (nd.origDim + 2 * nd.nodeExp + nd.boxExp + 2)) ^ 2 :=
          Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hc j) 2
      _ = (nd.dim : ℝ) * ((2 : ℝ) ^ (nd.origDim + 2 * nd.nodeExp + nd.boxExp + 2)) ^ 2 := by simp
  have hd_le : (nd.dim : ℝ) ≤ ((2 : ℝ) ^ nd.origDim) ^ 2 := by
    have h1 : nd.dim ≤ 2 ^ nd.origDim := hdim.trans Nat.lt_two_pow_self.le
    have h2 : (2 ^ nd.origDim : ℕ) ≤ (2 ^ nd.origDim) ^ 2 :=
      Nat.le_self_pow (by omega) _
    exact_mod_cast h1.trans h2
  calc y ⬝ᵥ y
      ≤ ((2 : ℝ) ^ nd.origDim) ^ 2 *
          ((2 : ℝ) ^ (nd.origDim + 2 * nd.nodeExp + nd.boxExp + 2)) ^ 2 :=
        hsq.trans (mul_le_mul_of_nonneg_right hd_le (by positivity))
    _ = ((2 : ℝ) ^ (2 * nd.origDim + 2 * nd.nodeExp + nd.boxExp + 2)) ^ 2 := by
        rw [← mul_pow, ← pow_add]; congr 2; omega
    _ ≤ ((2 : ℝ) ^ (ellipsoidInputOfNode nd).expR) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by simp only [ellipsoidInputOfNode_expR]; omega)) 2

theorem inner_ball_of_node (P : IntegerProgram) (nd : LenstraNode)
    (hdim : nd.dim ≤ nd.origDim)
    (hCs : nd.origConstraints = P.constraints ++ boxInequalities P.numVars (rootBoxExp P))
    (hBit : nd.origBitExp = progBitSum P)
    (hB_bd : ∀ r j, r < nd.origDim → j < nd.dim →
      (rowEntry nd.basisB r j).natAbs ≤ 2 ^ nd.nodeExp)
    {y₀ : Fin nd.dim → ℤ}
    (hy₀ : ∀ c ∈ nd.origConstraints,
      ∑ r : Fin nd.origDim, c.coeffs.getD r.val 0 *
        (nd.x0.getD r.val 0 + ∑ j : Fin nd.dim, rowEntry nd.basisB r.val j.val * y₀ j) ≤ c.rhs) :
    {y : Fin nd.dim → ℝ |
      (y - fun j => (y₀ j : ℝ)) ⬝ᵥ (y - fun j => (y₀ j : ℝ)) ≤
        ((2 : ℝ) ^ (ellipsoidInputOfNode nd).expMin)⁻¹ ^ 2} ⊆
      fattenedPolytope nd.dim (reduceConstraints nd) := by
  intro y hy c' hc'
  have hy₀_red := (mem_reduced_int_iff nd y₀).mpr hy₀ c' hc'
  rw [reduceConstraints_eq] at hc'
  obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hc'
  set u : Fin nd.dim → ℝ := fun j => y j - (y₀ j : ℝ)
  have hu_coord : ∀ j : Fin nd.dim, |u j| ≤ ((2 : ℝ) ^ (ellipsoidInputOfNode nd).expMin)⁻¹ := by
    intro j
    have hsq : (u j) ^ 2 ≤ u ⬝ᵥ u := by
      simpa [sq, dotProduct] using
        Finset.single_le_sum (fun l _ => mul_self_nonneg (u l)) (Finset.mem_univ j)
    have hle : (u j) ^ 2 ≤ ((2 : ℝ) ^ (ellipsoidInputOfNode nd).expMin)⁻¹ ^ 2 := hsq.trans hy
    exact (sq_le_sq.mp hle).trans_eq (abs_of_nonneg (by positivity))
  have ha'_bd : ∀ j : Fin nd.dim,
      |(((List.range nd.dim).map fun l =>
          ListMatrix.dotProduct nd.origDim c.coeffs
            ((List.range nd.origDim).map fun r => rowEntry nd.basisB r l)).getD j.val 0 : ℝ)| ≤
        (2 : ℝ) ^ (nd.origDim + nd.origBitExp + nd.nodeExp) := fun j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt,
      Option.map_some, Option.getD_some, ListMatrix.dotProduct_eq]
    simp only [dotProduct, ofList_apply, Int.cast_sum, Int.cast_mul]
    have htri := Finset.abs_sum_le_sum_abs
      (fun r : Fin nd.origDim => (c.coeffs.getD r.val 0 : ℝ) *
        (((List.range nd.origDim).map fun r => rowEntry nd.basisB r j.val).getD r.val 0 : ℝ))
      Finset.univ
    have hterm : ∀ r : Fin nd.origDim,
        |(c.coeffs.getD r.val 0 : ℝ) *
          (((List.range nd.origDim).map fun r => rowEntry nd.basisB r j.val).getD r.val 0 : ℝ)| ≤
          (2 : ℝ) ^ (nd.origBitExp + nd.nodeExp) := fun r => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.isLt,
        Option.map_some, Option.getD_some, abs_mul]
      have h1 : |(c.coeffs[r.val]?.getD 0 : ℝ)| ≤ (2 : ℝ) ^ nd.origBitExp := by
        rw [← List.getD_eq_getElem?_getD, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, hBit]
        rw [hCs] at hc_mem
        exact_mod_cast origConstraints_coeff_natAbs_le hc_mem r.val
      have h2 : |(rowEntry nd.basisB r.val j.val : ℝ)| ≤ (2 : ℝ) ^ nd.nodeExp := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast hB_bd r.val j.val r.isLt j.isLt
      calc _ ≤ (2 : ℝ) ^ nd.origBitExp * (2 : ℝ) ^ nd.nodeExp :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (nd.origBitExp + nd.nodeExp) := by rw [pow_add]
    have hp2 : (nd.origDim : ℝ) ≤ (2 : ℝ) ^ nd.origDim := by
      exact_mod_cast Nat.lt_two_pow_self.le
    calc |∑ r : Fin nd.origDim, (c.coeffs.getD r.val 0 : ℝ) *
          (((List.range nd.origDim).map fun r => rowEntry nd.basisB r j.val).getD r.val 0 : ℝ)|
        ≤ ∑ _r : Fin nd.origDim, (2 : ℝ) ^ (nd.origBitExp + nd.nodeExp) :=
          htri.trans (Finset.sum_le_sum fun r _ => hterm r)
      _ = (nd.origDim : ℝ) * (2 : ℝ) ^ (nd.origBitExp + nd.nodeExp) := by simp
      _ ≤ (2 : ℝ) ^ nd.origDim * (2 : ℝ) ^ (nd.origBitExp + nd.nodeExp) :=
          mul_le_mul_of_nonneg_right hp2 (by positivity)
      _ = (2 : ℝ) ^ (nd.origDim + nd.origBitExp + nd.nodeExp) := by rw [← pow_add]; congr 1; omega
  set a' : Fin nd.dim → ℝ := fun j =>
    (((List.range nd.dim).map fun l =>
      ListMatrix.dotProduct nd.origDim c.coeffs
        ((List.range nd.origDim).map fun r => rowEntry nd.basisB r l)).getD j.val 0 : ℝ)
  have hpert : ∑ j : Fin nd.dim, a' j * u j ≤ 1 / 2 := by
    have htri : |∑ j : Fin nd.dim, a' j * u j| ≤ ∑ j : Fin nd.dim, |a' j * u j| :=
      Finset.abs_sum_le_sum_abs _ _
    have hd2 : (nd.dim : ℝ) ≤ (2 : ℝ) ^ nd.origDim := by
      exact_mod_cast hdim.trans Nat.lt_two_pow_self.le
    have hprod : ∑ j : Fin nd.dim, |a' j * u j| ≤ 1 / 2 := by
      calc ∑ j : Fin nd.dim, |a' j * u j|
          ≤ ∑ _j : Fin nd.dim,
              (2 : ℝ) ^ (nd.origDim + nd.origBitExp + nd.nodeExp) *
              ((2 : ℝ) ^ (ellipsoidInputOfNode nd).expMin)⁻¹ :=
            Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              exact mul_le_mul (ha'_bd j) (hu_coord j) (abs_nonneg _) (by positivity)
        _ = (nd.dim : ℝ) * ((2 : ℝ) ^ (nd.origDim + nd.origBitExp + nd.nodeExp) *
              ((2 : ℝ) ^ (ellipsoidInputOfNode nd).expMin)⁻¹) := by simp
        _ ≤ (2 : ℝ) ^ nd.origDim * ((2 : ℝ) ^ (nd.origDim + nd.origBitExp + nd.nodeExp) *
              ((2 : ℝ) ^ (ellipsoidInputOfNode nd).expMin)⁻¹) :=
            mul_le_mul_of_nonneg_right hd2 (by positivity)
        _ = (2 : ℝ) ^ (2 * nd.origDim + nd.origBitExp + nd.nodeExp) /
              (2 : ℝ) ^ (2 * nd.origDim + nd.nodeExp + nd.origBitExp + 2) := by
            simp only [ellipsoidInputOfNode_expMin]
            rw [← mul_assoc, ← pow_add, div_eq_mul_inv]
            congr 2; omega
        _ = 1 / 4 := by
            have hpow : (2 : ℝ) ^ (2 * nd.origDim + nd.nodeExp + nd.origBitExp + 2) =
                (2 : ℝ) ^ (2 * nd.origDim + nd.origBitExp + nd.nodeExp) * 4 := by
              rw [show 2 * nd.origDim + nd.nodeExp + nd.origBitExp + 2 =
                (2 * nd.origDim + nd.origBitExp + nd.nodeExp) + 2 by omega, pow_add]; norm_num
            rw [hpow]
            field_simp [show (2 : ℝ) ^ (2 * nd.origDim + nd.origBitExp + nd.nodeExp) ≠ 0 by
              positivity]
        _ ≤ 1 / 2 := by norm_num
    exact (le_abs_self _).trans (htri.trans hprod)
  have hsplit : ∑ j : Fin nd.dim, a' j * y j =
      (∑ j : Fin nd.dim, a' j * (y₀ j : ℝ)) + ∑ j : Fin nd.dim, a' j * u j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by dsimp only [u]; ring
  have hy₀R : ∑ j : Fin nd.dim, a' j * (y₀ j : ℝ) ≤
      ((c.rhs - ListMatrix.dotProduct nd.origDim c.coeffs nd.x0 : ℤ) : ℝ) := by
    dsimp only [a'] at hy₀_red ⊢
    exact_mod_cast hy₀_red
  change ∑ j : Fin nd.dim, a' j * y j ≤
    ((c.rhs - ListMatrix.dotProduct nd.origDim c.coeffs nd.x0 : ℤ) : ℝ) + 1 / 2
  linarith

/-! ### Exactness of the `0`-dimensional and `1`-dimensional leaf solvers -/

theorem solveILP0_spec (nd : LenstraNode) (hd : nd.dim = 0) (hx0 : nd.x0.length = nd.origDim) :
    (∀ w, solveILP0 nd = some w → w.length = nd.origDim ∧ checkOrig nd w = true) ∧
    ((∃ w, solveILP0 nd = some w ∧ checkOrig nd w = true) ↔ nodeFeasible nd) := by
  have hcheck : checkOrig nd nd.x0 = true ↔ nodeFeasible nd := by
    rw [checkOrig_eq_true_iff]
    constructor
    · intro h
      refine ⟨fun j => (hd ▸ j).elim0, fun c hc => ?_⟩
      simpa [hd] using h c hc
    · rintro ⟨y, hy⟩ c hc
      simpa [hd] using hy c hc
  rw [solveILP0_eq]
  constructor
  · intro w hw
    split_ifs at hw with h
    cases hw; exact ⟨hx0, h⟩
  · constructor
    · rintro ⟨w, hw, hchk⟩
      split_ifs at hw with h
      exact hcheck.mp h
    · intro hf
      have h := hcheck.mpr hf
      exact ⟨nd.x0, by simp [h], h⟩

private theorem intDivPos_le_iff (b : ℤ) {d : ℕ} (hd : 0 < d) (t : ℤ) :
    (d : ℤ) * t ≤ b ↔ t ≤ intDivPos b d := by
  have hR := intDivPos_real_bounds b hd
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · intro h
    have h1 : (t : ℝ) ≤ (b : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdR]
      have : ((d : ℤ) * t : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
    have hlt : (t : ℝ) < ((intDivPos b d + 1 : ℤ) : ℝ) := by push_cast; linarith [hR.1]
    have hltZ : t < intDivPos b d + 1 := by exact_mod_cast hlt
    omega
  · intro h
    have h1 : ((intDivPos b d : ℤ) : ℝ) * (d : ℝ) ≤ (b : ℝ) :=
      (le_div_iff₀ hdR).mp hR.2
    have h2 : (t : ℝ) * (d : ℝ) ≤ ((intDivPos b d : ℤ) : ℝ) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) hdR.le
    have h3 : ((d : ℤ) * t : ℝ) ≤ (b : ℝ) := by push_cast; linarith
    exact_mod_cast h3

private theorem solveILP1_fold_spec (R1 : ℤ) (hR1 : 0 ≤ R1) (cs : List IntegerProgram.Inequality) :
    let final := cs.foldl solveILP1Step ((true, -R1), R1)
    (final.1.1 = true → final.1.2 ≤ final.2) ∧
    ∀ t : ℤ, (-R1 ≤ t ∧ t ≤ R1 ∧ ∀ c ∈ cs, c.coeffs.getD 0 0 * t ≤ c.rhs) ↔
      (final.1.1 = true ∧ final.1.2 ≤ t ∧ t ≤ final.2) := by
  suffices hgen : ∀ (st : (Bool × ℤ) × ℤ) (hs : st.1.1 = true → st.1.2 ≤ st.2)
      (cs : List IntegerProgram.Inequality),
      let final := cs.foldl solveILP1Step st
      (final.1.1 = true → final.1.2 ≤ final.2) ∧
      ∀ t : ℤ, ((st.1.1 = true ∧ st.1.2 ≤ t ∧ t ≤ st.2) ∧
          ∀ c ∈ cs, c.coeffs.getD 0 0 * t ≤ c.rhs) ↔
        (final.1.1 = true ∧ final.1.2 ≤ t ∧ t ≤ final.2) by
    have h := hgen ((true, -R1), R1) (fun _ => by dsimp only; omega) cs
    refine ⟨h.1, fun t => ?_⟩
    simpa [and_assoc] using h.2 t
  intro st hs cs
  induction cs generalizing st with
  | nil =>
    refine ⟨hs, fun t => by simp⟩
  | cons c cs' ih =>
    rw [List.foldl_cons]
    have hstep_inv : (solveILP1Step st c).1.1 = true →
        (solveILP1Step st c).1.2 ≤ (solveILP1Step st c).2 := by
      dsimp only [solveILP1Step_eq]
      split_ifs <;> simp only [decide_eq_true_eq, Bool.not_eq_true'] at * <;> intro h <;>
        first | exact hs h | omega | cases h
    have hstep_iff : ∀ t : ℤ,
        ((st.1.1 = true ∧ st.1.2 ≤ t ∧ t ≤ st.2) ∧ c.coeffs.getD 0 0 * t ≤ c.rhs) ↔
          ((solveILP1Step st c).1.1 = true ∧
            (solveILP1Step st c).1.2 ≤ t ∧ t ≤ (solveILP1Step st c).2) := by
      intro t
      rw [solveILP1Step_eq]
      set a := c.coeffs.getD 0 0
      set b := c.rhs
      cases hok : st.1.1
      · simp [hok]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
        by_cases ha0 : a = 0
        · simp only [ha0, ↓reduceIte, zero_mul]
          by_cases hb : 0 ≤ b <;> simp [hb, hok]
        · simp only [ha0, ↓reduceIte]
          by_cases hapos : 0 < a
          · simp only [hapos, decide_true, ↓reduceIte]
            have ha_abs : (a.natAbs : ℤ) = a := by omega
            have hd_pos : 0 < a.natAbs := by omega
            have hq_iff : a * t ≤ b ↔ t ≤ intDivPos b a.natAbs := by
              conv_lhs => rw [← ha_abs]
              exact intDivPos_le_iff b hd_pos t
            rw [hq_iff]
            split_ifs with h1 h2
            · simp only [decide_eq_true_eq] at h1
              simp only [false_and, iff_false]
              rintro ⟨⟨_, _⟩, _⟩; omega
            · simp only [decide_eq_true_eq] at h1 h2
              simp only [true_and]
              constructor
              · rintro ⟨⟨_, _⟩, _⟩; exact ⟨by omega, by omega⟩
              · rintro ⟨_, _⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
            · simp only [decide_eq_true_eq] at h1 h2
              simp only [hok, true_and]
              constructor
              · rintro ⟨⟨_, _⟩, _⟩; exact ⟨by omega, by omega⟩
              · rintro ⟨_, _⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
          · simp only [hapos, decide_false, Bool.false_eq_true, ↓reduceIte]
            have ha_abs : -(a.natAbs : ℤ) = a := by omega
            have hd_pos : 0 < a.natAbs := by omega
            have hq_iff : a * t ≤ b ↔ -intDivPos b a.natAbs ≤ t := by
              have h1 : a * t = (a.natAbs : ℤ) * (-t) := by
                calc a * t = (-(a.natAbs : ℤ)) * t := by rw [ha_abs]
                  _ = (a.natAbs : ℤ) * (-t) := by ring
              rw [h1, intDivPos_le_iff b hd_pos (-t)]; omega
            rw [hq_iff]
            split_ifs with h1 h2
            · simp only [decide_eq_true_eq] at h1
              simp only [false_and, iff_false]
              rintro ⟨⟨_, _⟩, _⟩; omega
            · simp only [decide_eq_true_eq] at h1 h2
              simp only [true_and]
              constructor
              · rintro ⟨⟨_, _⟩, _⟩; exact ⟨by omega, by omega⟩
              · rintro ⟨_, _⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
            · simp only [decide_eq_true_eq] at h1 h2
              simp only [hok, true_and]
              constructor
              · rintro ⟨⟨_, _⟩, _⟩; exact ⟨by omega, by omega⟩
              · rintro ⟨_, _⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hrec := ih (solveILP1Step st c) hstep_inv
    refine ⟨hrec.1, fun t => ?_⟩
    rw [← hrec.2 t, List.forall_mem_cons]
    have hs' := hstep_iff t
    tauto

theorem solveILP1_spec (P : IntegerProgram) (nd : LenstraNode) (hd : nd.dim = 1)
    (hOrig : nd.origDim = P.numVars)
    (hCs : nd.origConstraints = P.constraints ++ boxInequalities P.numVars (rootBoxExp P))
    (hBox : nd.boxExp = rootBoxExp P)
    (hLB : toIntMatRect nd.dim nd.origDim nd.leftInvLB *
      toIntMatRect nd.origDim nd.dim nd.basisB = 1)
    (hx0 : ∀ r < nd.origDim, (nd.x0.getD r 0).natAbs ≤ 2 ^ nd.nodeExp)
    (hLB_bd : ∀ j r, j < nd.dim → r < nd.origDim →
      (rowEntry nd.leftInvLB j r).natAbs ≤ 2 ^ nd.nodeExp) :
    (∀ w, solveILP1 nd = some w → w.length = nd.origDim ∧ checkOrig nd w = true) ∧
    ((∃ w, solveILP1 nd = some w ∧ checkOrig nd w = true) ↔ nodeFeasible nd) := by
  set R1 : ℤ := ((2 ^ expR1 nd : ℕ) : ℤ)
  have hR1 : 0 ≤ R1 := by positivity
  set final := (reduceConstraints nd).foldl solveILP1Step ((true, -R1), R1)
  have hfold := solveILP1_fold_spec R1 hR1 (reduceConstraints nd)
  have hsum1 : ∀ (c' : IntegerProgram.Inequality) (t : ℤ),
      (∑ j : Fin nd.dim, c'.coeffs.getD j.val 0 * ([t].getD j.val 0)) =
        c'.coeffs.getD 0 0 * t := fun c' t => by
    have h1 : ∀ j : Fin nd.dim, j = ⟨0, by omega⟩ := fun j => Fin.ext (by omega)
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => absurd (h1 j) hj)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have hsound : ∀ w, solveILP1 nd = some w → w.length = nd.origDim ∧ checkOrig nd w = true := by
    intro w hw
    rw [solveILP1_eq] at hw
    dsimp only at hw
    split_ifs at hw with hok
    cases hw
    refine ⟨liftVec_length _ _, ?_⟩
    rw [checkOrig_liftVec_iff, ← mem_reduced_int_iff]
    intro c' hc'
    have hle := hfold.1 hok
    have ht := (hfold.2 final.1.2).mpr ⟨hok, le_rfl, hle⟩
    rw [hsum1 c' final.1.2]
    exact ht.2.2 c' hc'
  refine ⟨hsound, ?_, ?_⟩
  · rintro ⟨w, hw, hchk⟩
    rw [solveILP1_eq] at hw; dsimp only at hw
    split_ifs at hw with hok
    cases hw
    exact nodeFeasible_of_checkOrig_liftVec hchk
  · rintro ⟨y, hy⟩
    have hy_fat : (fun j => (y j : ℝ)) ∈ fattenedPolytope nd.dim (reduceConstraints nd) :=
      (mem_fattenedPolytope_int_iff nd y).mpr hy
    have hcb := coord_bound_of_mem_fattened P nd hOrig hCs hBox hLB hx0 hLB_bd hy_fat
      ⟨0, by omega⟩
    set t0 : ℤ := y ⟨0, by omega⟩
    have ht0_bd : -R1 ≤ t0 ∧ t0 ≤ R1 := by
      have h1 : |(t0 : ℝ)| ≤ (2 : ℝ) ^ expR1 nd :=
        hcb.trans (pow_le_pow_right₀ (by norm_num) (by rw [expR1_eq]; omega))
      have h2 : |t0| ≤ R1 := by exact_mod_cast h1
      exact abs_le.mp h2
    have ht0_red : ∀ c' ∈ reduceConstraints nd, c'.coeffs.getD 0 0 * t0 ≤ c'.rhs := by
      intro c' hc'
      have h := (mem_reduced_int_iff nd y).mpr hy c' hc'
      have hfin : ∑ j : Fin nd.dim, c'.coeffs.getD j.val 0 * y j = c'.coeffs.getD 0 0 * t0 := by
        have h1 : ∀ j : Fin nd.dim, j = ⟨0, by omega⟩ := fun j => Fin.ext (by omega)
        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => absurd (h1 j) hj)
          (fun h => absurd (Finset.mem_univ _) h)]
      linarith
    have hok : final.1.1 = true := ((hfold.2 t0).mp ⟨ht0_bd.1, ht0_bd.2, ht0_red⟩).1
    have hsol : solveILP1 nd = some (liftVec nd [final.1.2]) := by
      rw [solveILP1_eq]
      change (if final.1.1 = true then some (liftVec nd [final.1.2]) else none) = _
      simp [hok]
    exact ⟨liftVec nd [final.1.2], hsol, (hsound _ hsol).2⟩

/-! ### Affine sublattice child correctness and entry-magnitude bounds (`makeChild`) -/

theorem makeChild_spec (nd : LenstraNode) (acc : LenstraAcc)
    (hd : 2 ≤ nd.dim)
    (hLB : toIntMatRect nd.dim nd.origDim nd.leftInvLB *
      toIntMatRect nd.origDim nd.dim nd.basisB = 1)
    (hUVT : toIntMat nd.dim acc.basisU * (toIntMat nd.dim acc.dualV)ᵀ = 1)
    (hUTV : (toIntMat nd.dim acc.basisU)ᵀ * toIntMat nd.dim acc.dualV = 1)
    {E_L : ℕ}
    (hx0_bd : ∀ r < nd.origDim, (nd.x0.getD r 0).natAbs ≤ 2 ^ nd.nodeExp)
    (hB_bd : ∀ r j, r < nd.origDim → j < nd.dim →
      (rowEntry nd.basisB r j).natAbs ≤ 2 ^ nd.nodeExp)
    (hLB_bd : ∀ j r, j < nd.dim → r < nd.origDim →
      (rowEntry nd.leftInvLB j r).natAbs ≤ 2 ^ nd.nodeExp)
    (hcur_bd : acc.cur.natAbs ≤ 2 ^ E_L)
    (hU_bd : ∀ i j, i < nd.dim → j < nd.dim → (rowEntry acc.basisU i j).natAbs ≤ 2 ^ E_L)
    (hV_bd : ∀ i j, i < nd.dim → j < nd.dim → (rowEntry acc.dualV i j).natAbs ≤ 2 ^ E_L)
    (hcExp : acc.childExp = nd.nodeExp + 2 * E_L + nd.dim + 2) :
    let ch := makeChild nd acc
    ch.origDim = nd.origDim ∧
    ch.dim = nd.dim - 1 ∧
    ch.origConstraints = nd.origConstraints ∧
    ch.origBitExp = nd.origBitExp ∧
    ch.boxExp = nd.boxExp ∧
    ch.x0.length = nd.origDim ∧
    IsTableShape nd.origDim (nd.dim - 1) ch.basisB ∧
    IsTableShape (nd.dim - 1) nd.origDim ch.leftInvLB ∧
    toIntMatRect ch.dim ch.origDim ch.leftInvLB *
      toIntMatRect ch.origDim ch.dim ch.basisB = 1 ∧
    (∀ r < ch.origDim, (ch.x0.getD r 0).natAbs ≤ 2 ^ ch.nodeExp) ∧
    (∀ r j, r < ch.origDim → j < ch.dim → (rowEntry ch.basisB r j).natAbs ≤ 2 ^ ch.nodeExp) ∧
    (∀ j r, j < ch.dim → r < ch.origDim → (rowEntry ch.leftInvLB j r).natAbs ≤ 2 ^ ch.nodeExp) ∧
    (∀ w : Fin ch.dim → ℤ,
      let y : Fin nd.dim → ℤ := fun c =>
        acc.cur * rowEntry acc.basisU (nd.dim - 1) c.val +
          ∑ j : Fin ch.dim, rowEntry acc.basisU j.val c.val * w j
      ∀ r : Fin nd.origDim,
        ch.x0.getD r.val 0 + ∑ j : Fin ch.dim, rowEntry ch.basisB r.val j.val * w j =
          nd.x0.getD r.val 0 + ∑ c : Fin nd.dim, rowEntry nd.basisB r.val c.val * y c) ∧
    (∀ y : Fin nd.dim → ℤ,
      toIntMat nd.dim acc.dualV ⟨nd.dim - 1, by omega⟩ ⬝ᵥ y = acc.cur →
      ∃ w : Fin ch.dim → ℤ, ∀ r : Fin nd.origDim,
        ch.x0.getD r.val 0 + ∑ j : Fin ch.dim, rowEntry ch.basisB r.val j.val * w j =
          nd.x0.getD r.val 0 + ∑ c : Fin nd.dim, rowEntry nd.basisB r.val c.val * y c) := by
  intro ch
  set d := nd.dim
  set d' := d - 1
  have hB'_sh : IsTableShape nd.origDim d' ch.basisB :=
    ⟨by simp [ch, tabulateTable], fun row hrow => by
      simp only [ch, makeChild_basisB, tabulateTable, List.mem_map, List.mem_range] at hrow
      obtain ⟨_, _, rfl⟩ := hrow; simp [d', d]⟩
  have hLB'_sh : IsTableShape d' nd.origDim ch.leftInvLB :=
    ⟨by simp [ch, tabulateTable, d', d], fun row hrow => by
      simp only [ch, makeChild_leftInvLB, tabulateTable, List.mem_map, List.mem_range] at hrow
      obtain ⟨_, _, rfl⟩ := hrow; simp⟩
  have hB'_ent : ∀ r j, r < nd.origDim → j < d' →
      rowEntry ch.basisB r j =
        ∑ c : Fin d, rowEntry nd.basisB r c.val * rowEntry acc.basisU j c.val := fun r j hr hj => by
    simp only [ch, makeChild_basisB]
    rw [rowEntry_tabulateTable_of_lt _ hr hj, ListMatrix.dotProduct_eq]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [rowEntry, ofList_apply]
  have hLB'_ent : ∀ j r, j < d' → r < nd.origDim →
      rowEntry ch.leftInvLB j r =
        ∑ c : Fin d, rowEntry acc.dualV j c.val * rowEntry nd.leftInvLB c.val r :=
    fun j r hj hr => by
    simp only [ch, makeChild_leftInvLB]
    rw [rowEntry_tabulateTable_of_lt _ hj hr, ListMatrix.dotProduct_eq]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [rowEntry, ofList_apply, List.getD_eq_getElem?_getD]
  have hLBB'_eq : toIntMatRect ch.dim ch.origDim ch.leftInvLB *
      toIntMatRect ch.origDim ch.dim ch.basisB = 1 := by
    ext j l
    simp only [Matrix.mul_apply, toIntMatRect, Matrix.one_apply]
    have hj : j.val < d' := j.isLt
    have hl : l.val < d' := l.isLt
    have h1 : ∀ r : Fin ch.origDim,
        rowEntry ch.leftInvLB j.val r.val * rowEntry ch.basisB r.val l.val =
          ∑ c : Fin d, ∑ a : Fin d,
            rowEntry acc.dualV j.val c.val *
              (rowEntry nd.leftInvLB c.val r.val * rowEntry nd.basisB r.val a.val) *
              rowEntry acc.basisU l.val a.val := fun r => by
      rw [hLB'_ent j.val r.val hj r.isLt, hB'_ent r.val l.val r.isLt hl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∑ c : Fin d, ∑ r : Fin ch.origDim, ∑ a : Fin d,
        rowEntry acc.dualV j.val c.val *
          (rowEntry nd.leftInvLB c.val r.val * rowEntry nd.basisB r.val a.val) *
          rowEntry acc.basisU l.val a.val =
        ∑ c : Fin d, ∑ a : Fin d,
          rowEntry acc.dualV j.val c.val *
            (∑ r : Fin ch.origDim,
              rowEntry nd.leftInvLB c.val r.val * rowEntry nd.basisB r.val a.val) *
            rowEntry acc.basisU l.val a.val := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [h2]
    have hLBB_ent : ∀ c a : Fin d,
        (∑ r : Fin ch.origDim,
          rowEntry nd.leftInvLB c.val r.val * rowEntry nd.basisB r.val a.val) =
          if c = a then 1 else 0 := fun c a => by
      have h := congrFun (congrFun hLB c) a
      simp only [Matrix.mul_apply, toIntMatRect, Matrix.one_apply] at h
      exact h
    simp_rw [hLBB_ent]
    have h3 : ∑ c : Fin d, ∑ a : Fin d,
        rowEntry acc.dualV j.val c.val * (if c = a then (1 : ℤ) else 0) *
          rowEntry acc.basisU l.val a.val =
        ∑ c : Fin d, rowEntry acc.basisU l.val c.val * rowEntry acc.dualV j.val c.val := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have : ∀ a : Fin d,
          rowEntry acc.dualV j.val c.val * (if c = a then (1 : ℤ) else 0) *
            rowEntry acc.basisU l.val a.val =
            if a = c then rowEntry acc.basisU l.val c.val * rowEntry acc.dualV j.val c.val else 0 :=
        fun a => by by_cases h : c = a <;> simp [h, eq_comm, mul_comm]
      simp_rw [this]
      simp
    rw [h3]
    have huv := congrFun (congrFun hUVT ⟨l.val, by omega⟩) ⟨j.val, by omega⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, toIntMat_apply,
      Matrix.one_apply] at huv
    rw [huv]
    by_cases hjl : j = l
    · subst hjl; simp
    · have hne : (⟨l.val, by omega⟩ : Fin d) ≠ ⟨j.val, by omega⟩ := fun h =>
        hjl (Fin.ext (congrArg Fin.val h).symm)
      simp [hjl, hne]
  have hx0'_ent : ∀ r < nd.origDim,
      ch.x0.getD r 0 = nd.x0.getD r 0 +
        ∑ c : Fin d, rowEntry nd.basisB r c.val *
          (acc.cur * rowEntry acc.basisU d' c.val) := fun r hr => by
    simp only [ch, makeChild_x0]
    rw [liftVec_getD nd _ hr]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [List.getD_eq_getElem?_getD, d', d]
  have hsum_natAbs : ∀ (f : Fin d → ℤ) (M : ℕ),
      (∀ c : Fin d, (f c).natAbs ≤ M) → (∑ c : Fin d, f c).natAbs ≤ d * M := fun f M hf => by
    have h1 : ((∑ c : Fin d, f c).natAbs : ℤ) ≤ ∑ c : Fin d, ((f c).natAbs : ℤ) := by
      simp only [← Int.abs_eq_natAbs]; exact Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ c : Fin d, (f c).natAbs ≤ d * M := by
      calc _ ≤ ∑ _c : Fin d, M := Finset.sum_le_sum fun c _ => hf c
        _ = d * M := by simp
    have h1N : (∑ c : Fin d, f c).natAbs ≤ ∑ c : Fin d, (f c).natAbs := by exact_mod_cast h1
    exact h1N.trans h2
  have hd2d : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have hx0'_bd : ∀ r < ch.origDim, (ch.x0.getD r 0).natAbs ≤ 2 ^ ch.nodeExp := fun r hr => by
    rw [hx0'_ent r hr]
    have h1 := Int.natAbs_add_le (nd.x0.getD r 0)
      (∑ c : Fin d, rowEntry nd.basisB r c.val * (acc.cur * rowEntry acc.basisU d' c.val))
    have h2 : (∑ c : Fin d, rowEntry nd.basisB r c.val *
        (acc.cur * rowEntry acc.basisU d' c.val)).natAbs ≤
        d * 2 ^ (nd.nodeExp + 2 * E_L) := by
      refine hsum_natAbs _ _ fun c => ?_
      rw [Int.natAbs_mul, Int.natAbs_mul, show nd.nodeExp + 2 * E_L = nd.nodeExp + (E_L + E_L) by
        omega, pow_add, pow_add]
      exact Nat.mul_le_mul (hB_bd r c.val hr c.isLt)
        (Nat.mul_le_mul hcur_bd (hU_bd d' c.val (by omega) c.isLt))
    have h3 : (nd.x0.getD r 0).natAbs ≤ 2 ^ (nd.nodeExp + 2 * E_L + d) :=
      (hx0_bd r hr).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h4 : d * 2 ^ (nd.nodeExp + 2 * E_L) ≤ 2 ^ (nd.nodeExp + 2 * E_L + d) := by
      calc d * 2 ^ (nd.nodeExp + 2 * E_L) ≤ 2 ^ d * 2 ^ (nd.nodeExp + 2 * E_L) :=
            Nat.mul_le_mul_right _ hd2d
        _ = 2 ^ (nd.nodeExp + 2 * E_L + d) := by rw [← pow_add, add_comm]
    have h5 : 2 * 2 ^ (nd.nodeExp + 2 * E_L + d) ≤ 2 ^ ch.nodeExp := by
      change 2 * 2 ^ (nd.nodeExp + 2 * E_L + d) ≤ 2 ^ acc.childExp
      rw [hcExp, ← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hB'_bd : ∀ r j, r < ch.origDim → j < ch.dim →
      (rowEntry ch.basisB r j).natAbs ≤ 2 ^ ch.nodeExp := fun r j hr hj => by
    rw [hB'_ent r j hr hj]
    have h1 : (∑ c : Fin d, rowEntry nd.basisB r c.val * rowEntry acc.basisU j c.val).natAbs ≤
        d * 2 ^ (nd.nodeExp + E_L) := by
      refine hsum_natAbs _ _ fun c => ?_
      rw [Int.natAbs_mul, pow_add]
      exact Nat.mul_le_mul (hB_bd r c.val hr c.isLt)
        (hU_bd j c.val (by change j < d - 1 at hj; omega) c.isLt)
    calc _ ≤ d * 2 ^ (nd.nodeExp + E_L) := h1
      _ ≤ 2 ^ d * 2 ^ (nd.nodeExp + E_L) := Nat.mul_le_mul_right _ hd2d
      _ = 2 ^ (nd.nodeExp + E_L + d) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ ch.nodeExp := Nat.pow_le_pow_right (by omega)
          (by change _ ≤ acc.childExp; rw [hcExp]; omega)
  have hLB'_bd : ∀ j r, j < ch.dim → r < ch.origDim →
      (rowEntry ch.leftInvLB j r).natAbs ≤ 2 ^ ch.nodeExp := fun j r hj hr => by
    rw [hLB'_ent j r hj hr]
    have h1 : (∑ c : Fin d, rowEntry acc.dualV j c.val * rowEntry nd.leftInvLB c.val r).natAbs ≤
        d * 2 ^ (E_L + nd.nodeExp) := by
      refine hsum_natAbs _ _ fun c => ?_
      rw [Int.natAbs_mul, pow_add]
      exact Nat.mul_le_mul (hV_bd j c.val (by change j < d - 1 at hj; omega) c.isLt)
        (hLB_bd c.val r c.isLt hr)
    calc _ ≤ d * 2 ^ (E_L + nd.nodeExp) := h1
      _ ≤ 2 ^ d * 2 ^ (E_L + nd.nodeExp) := Nat.mul_le_mul_right _ hd2d
      _ = 2 ^ (E_L + nd.nodeExp + d) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ ch.nodeExp := Nat.pow_le_pow_right (by omega)
          (by change _ ≤ acc.childExp; rw [hcExp]; omega)
  have hfwd : ∀ w : Fin ch.dim → ℤ,
      let y : Fin nd.dim → ℤ := fun c =>
        acc.cur * rowEntry acc.basisU (nd.dim - 1) c.val +
          ∑ j : Fin ch.dim, rowEntry acc.basisU j.val c.val * w j
      ∀ r : Fin nd.origDim,
        ch.x0.getD r.val 0 + ∑ j : Fin ch.dim, rowEntry ch.basisB r.val j.val * w j =
          nd.x0.getD r.val 0 + ∑ c : Fin nd.dim, rowEntry nd.basisB r.val c.val * y c := by
    intro w y r
    rw [hx0'_ent r.val r.isLt]
    have h1 : ∑ j : Fin ch.dim, rowEntry ch.basisB r.val j.val * w j =
        ∑ c : Fin d, rowEntry nd.basisB r.val c.val *
          ∑ j : Fin ch.dim, rowEntry acc.basisU j.val c.val * w j := by
      have ha : ∀ j : Fin ch.dim,
          rowEntry ch.basisB r.val j.val * w j =
            ∑ c : Fin d, rowEntry nd.basisB r.val c.val *
              (rowEntry acc.basisU j.val c.val * w j) := fun j => by
        rw [hB'_ent r.val j.val r.isLt j.isLt, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
      simp_rw [ha]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum ..).symm
    rw [h1, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by dsimp only [y]; ring
  have hbwd : ∀ y : Fin nd.dim → ℤ,
      toIntMat nd.dim acc.dualV ⟨nd.dim - 1, by omega⟩ ⬝ᵥ y = acc.cur →
      ∃ w : Fin ch.dim → ℤ, ∀ r : Fin nd.origDim,
        ch.x0.getD r.val 0 + ∑ j : Fin ch.dim, rowEntry ch.basisB r.val j.val * w j =
          nd.x0.getD r.val 0 + ∑ c : Fin nd.dim, rowEntry nd.basisB r.val c.val * y c := by
    intro y hyk
    let w : Fin ch.dim → ℤ := fun j => ∑ a : Fin d, rowEntry acc.dualV j.val a.val * y a
    refine ⟨w, fun r => ?_⟩
    rw [hfwd w r]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    have hfull : acc.cur * rowEntry acc.basisU d' c.val +
        ∑ j : Fin ch.dim, rowEntry acc.basisU j.val c.val * w j =
        ∑ j : Fin d, rowEntry acc.basisU j.val c.val *
          (∑ a : Fin d, rowEntry acc.dualV j.val a.val * y a) := by
      have hsplit : ∑ j : Fin d, rowEntry acc.basisU j.val c.val *
          (∑ a : Fin d, rowEntry acc.dualV j.val a.val * y a) =
          (∑ j : Fin d', rowEntry acc.basisU j.val c.val *
            (∑ a : Fin d, rowEntry acc.dualV j.val a.val * y a)) +
          rowEntry acc.basisU d' c.val *
            (∑ a : Fin d, rowEntry acc.dualV d' a.val * y a) := by
        have hd_eq : d = d' + 1 := by omega
        have hcast := Fin.sum_univ_castSucc (n := d')
          (fun j : Fin (d' + 1) => rowEntry acc.basisU j.val c.val *
            (∑ a : Fin d, rowEntry acc.dualV j.val a.val * y a))
        have hsum_eq : (∑ j : Fin d, rowEntry acc.basisU j.val c.val *
            (∑ a : Fin d, rowEntry acc.dualV j.val a.val * y a)) =
            ∑ j : Fin (d' + 1), rowEntry acc.basisU j.val c.val *
              (∑ a : Fin d, rowEntry acc.dualV j.val a.val * y a) := by
          refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (congrArg (Fin.val (n := d' + 1)) h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hsum_eq, hcast]
        rfl
      rw [hsplit]
      have hlast : ∑ a : Fin d, rowEntry acc.dualV d' a.val * y a = acc.cur := by
        simpa [dotProduct, toIntMat_apply] using hyk
      rw [hlast, mul_comm acc.cur _, add_comm]
      rfl
    dsimp only
    rw [hfull]
    have hswap : ∑ j : Fin d, rowEntry acc.basisU j.val c.val *
        (∑ a : Fin d, rowEntry acc.dualV j.val a.val * y a) =
        ∑ a : Fin d,
          (∑ j : Fin d,
            rowEntry acc.basisU j.val c.val * rowEntry acc.dualV j.val a.val) * y a := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hswap]
    have hutv : ∀ a : Fin d,
        (∑ j : Fin d, rowEntry acc.basisU j.val c.val * rowEntry acc.dualV j.val a.val) =
          if c = a then 1 else 0 := fun a => by
      have h := congrFun (congrFun hUTV c) a
      simpa [Matrix.mul_apply, Matrix.transpose_apply, toIntMat_apply, Matrix.one_apply] using h
    simp_rw [hutv]
    have hite : ∀ a : Fin d, (if c = a then (1 : ℤ) else 0) * y a = if a = c then y c else 0 :=
      fun a => by by_cases h : c = a <;> simp [h, eq_comm]
    simp_rw [hite]
    simp
  exact ⟨rfl, rfl, rfl, rfl, rfl, liftVec_length _ _, hB'_sh, hLB'_sh, hLBB'_eq,
    hx0'_bd, hB'_bd, hLB'_bd, hfwd, hbwd⟩

theorem toIntMatRect_apply (m n : ℕ) (M : List (List ℤ)) (i : Fin m) (j : Fin n) :
    toIntMatRect m n M i j = rowEntry M i.val j.val := rfl

theorem nodeFeasible_iff {nd : LenstraNode} :
    nodeFeasible nd ↔
      ∃ y : Fin nd.dim → ℤ, ∀ c ∈ nd.origConstraints,
        ∑ r : Fin nd.origDim, c.coeffs.getD r.val 0 *
          (nd.x0.getD r.val 0 + ∑ j : Fin nd.dim, rowEntry nd.basisB r.val j.val * y j) ≤ c.rhs :=
  Iff.rfl

end Papers.arxiv_2410_14272
