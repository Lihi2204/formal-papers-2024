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

public import Papers.arxiv_2409_03681.EllipsoidLP
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Integer Linear System Solver and Affine-Hull Lattice Reduction

Solves systems of integer linear equations `E *ᵥ z = f` over `ℤ^d` and reduces any bounded
`IntLPIneq` to an equivalent full-dimensional `IntLPIneq` on a sublattice `z = z₀ + K *ᵥ w`:

* `solveModRow`: solves a single modular linear congruence `∑ a_j w_j ≡ rhs (mod Δ)` (`0 < Δ`) via
  `Turing.MultiTapeTM.BinaryGcd.modInv`, producing a particular solution in `[0, Δ)^k` and an
  exact upper-triangular generating matrix `W ∈ [0, Δ]^{k × k}` of the homogeneous kernel.
* `reduceUpperTri`: column-reduces an upper-triangular integer lattice basis `H` with positive
  diagonal dividing `Δ` so all entries return to `[0, Δ]`, preventing coefficient blowup across
  multiple congruences.
* `solveModSystem`: iteratively intersects `r` modular congruences `C *ᵥ w ≡ rhs (mod Δ)`,
  maintaining an exact upper-triangular basis `G ∈ [0, Δ]^{k × k}` at every step.
* `solveIntEqSystem`: uses `Cslib.LinearAlgebra.rationalElim` and `ratSolve` to invert the pivot
  block `M₁`, forms `Δ = ∏ den(M₁⁻¹)` and `A₁ = Δ M₁⁻¹ ∈ ℤ^{r × r}`, solves `A₁ M₂ z₂ ≡ A₁ f₁`
  modulo `Δ`, and lifts `(z₂⁰, G)` to exact `(z₀, K)` parametrizing `{ z ∈ ℤ^d : E *ᵥ z = f }`.
* `affineHullReduce`: identifies all implicit equalities of a bounded `IntLPIneq` via `lpOptimize`,
  runs `solveIntEqSystem`, and returns either `.infeasible` or an equivalent full-dimensional
  subproblem `(d', z₀, K, P', wInterior)` with a strictly interior rational point `wInterior`.

## Main definitions

* `Papers.arxiv_2409_03681.solveModSystem`
* `Papers.arxiv_2409_03681.solveIntEqSystem`
* `Papers.arxiv_2409_03681.AffineHullResult`
* `Papers.arxiv_2409_03681.affineHullReduce`

## Main results

* `Papers.arxiv_2409_03681.solveModSystem_spec`
* `Papers.arxiv_2409_03681.solveIntEqSystem_spec`
* `Papers.arxiv_2409_03681.affineHullReduce_spec`
-/

public section

namespace Papers.arxiv_2409_03681

open Matrix Turing.MultiTapeTM
open scoped BigOperators

private lemma getD_map_range_ah {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

section ModularCongruenceSolver

/-- Prefix GCD `gcd(Δ, a₀, …, a_{j-1})`. -/
@[expose] def prefixGcd (a : List ℕ) (Δ j : ℕ) : ℕ :=
  (a.take j).foldl Nat.gcd Δ

/-- Bit-size bound for `prefixGcd a Δ j` when all entries of `a` and `Δ` have size `≤ B`. -/
theorem prefixGcd_size_le (a : List ℕ) (Δ j B : ℕ)
    (ha : ∀ x ∈ a, x.size ≤ B) (hΔ : Δ.size ≤ B) :
    (prefixGcd a Δ j).size ≤ B := by
  unfold prefixGcd
  suffices ∀ (l : List ℕ) (acc : ℕ), (∀ x ∈ l, x.size ≤ B) → acc.size ≤ B →
      (l.foldl Nat.gcd acc).size ≤ B from
    this _ _ (fun x hx ↦ ha x (List.mem_of_mem_take hx)) hΔ
  intro l
  induction l with
  | nil => intro acc _ hacc; exact hacc
  | cons hd tl ih =>
    intro acc hl hacc
    apply ih _ (fun x hx ↦ hl x (List.mem_cons_of_mem hd hx))
    by_cases h0 : acc = 0
    · simpa [h0] using hl hd List.mem_cons_self
    · exact le_trans (Nat.size_le_size (Nat.gcd_le_left hd (Nat.pos_of_ne_zero h0))) hacc

private lemma prefixGcd_zero (a : List ℕ) (Δ : ℕ) : prefixGcd a Δ 0 = Δ := rfl

private lemma prefixGcd_succ (a : List ℕ) (Δ j : ℕ) (hj : j < a.length) :
    prefixGcd a Δ (j + 1) = Nat.gcd (prefixGcd a Δ j) (a.getD j 0) := by
  unfold prefixGcd
  rw [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [List.getD_eq_getElem?_getD, hj]

private lemma prefixGcd_pos (a : List ℕ) {Δ : ℕ} (hΔ : 0 < Δ) (j : ℕ) :
    0 < prefixGcd a Δ j := by
  unfold prefixGcd
  suffices ∀ (l : List ℕ) (acc : ℕ), 0 < acc → 0 < l.foldl Nat.gcd acc from this _ _ hΔ
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons hd tl ih =>
    intro acc h
    exact ih _ (Nat.gcd_pos_of_pos_left hd h)

private lemma prefixGcd_dvd_left (a : List ℕ) (Δ j : ℕ) :
    prefixGcd a Δ j ∣ Δ := by
  unfold prefixGcd
  suffices ∀ (l : List ℕ) (acc : ℕ), l.foldl Nat.gcd acc ∣ acc from this _ _
  intro l
  induction l with
  | nil => intro acc; exact dvd_refl acc
  | cons hd tl ih =>
    intro acc
    exact dvd_trans (ih _) (Nat.gcd_dvd_left acc hd)

private lemma prefixGcd_dvd_entry (a : List ℕ) (Δ k i : ℕ) (hi : i < k) (hk : k ≤ a.length) :
    prefixGcd a Δ k ∣ a.getD i 0 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [prefixGcd_succ a Δ m (by omega)]
    by_cases him : i < m
    · exact dvd_trans (Nat.gcd_dvd_left _ _) (ih him (by omega))
    · have hieq : i = m := by omega
      subst hieq
      exact Nat.gcd_dvd_right _ _

/-- One backward step solving `∑_{j=0}^{k-1} a_j v_j ≡ target [MOD Δ]`. -/
@[expose] def backSolveStep (a : List ℕ) (Δ k : ℕ) (st : ℕ × List ℕ) (r : ℕ) : ℕ × List ℕ :=
  let j := k - 1 - r
  let gPrev := prefixGcd a Δ j
  let aj := a.getD j 0
  let gCur := Nat.gcd gPrev aj
  let t := BinaryGcd.modInv aj gPrev
  let vj := ((st.1 / gCur) * t) % Δ
  let rem' := (st.1 + Δ - (aj * vj) % Δ) % Δ
  (rem', vj :: st.2)

/-- Each `backSolveStep` prepends one element to the solution list. -/
theorem backSolveStep_snd_length (a : List ℕ) (Δ k : ℕ) (st : ℕ × List ℕ) (r : ℕ) :
    (backSolveStep a Δ k st r).2.length = st.2.length + 1 := rfl

/-- Membership characterization for the second component of `backSolveStep`. -/
theorem mem_backSolveStep_snd_iff (a : List ℕ) (Δ k : ℕ) (st : ℕ × List ℕ) (r x : ℕ) :
    x ∈ (backSolveStep a Δ k st r).2 ↔
      x = ((st.1 / Nat.gcd (prefixGcd a Δ (k - 1 - r)) (a.getD (k - 1 - r) 0)) *
        BinaryGcd.modInv (a.getD (k - 1 - r) 0) (prefixGcd a Δ (k - 1 - r))) % Δ ∨
      x ∈ st.2 :=
  List.mem_cons

/-- Backward modular congruence solver: given `prefixGcd a Δ k ∣ target`, returns `v : List ℕ`
of length `k` with entries `< Δ` such that `∑_{j=0}^{k-1} a_j * v_j ≡ target [MOD Δ]`. -/
@[expose] def backSolveMod (a : List ℕ) (Δ k target : ℕ) : List ℕ :=
  ((List.range k).foldl (backSolveStep a Δ k) (target % Δ, [])).2

private lemma backSolveMod_spec (a : List ℕ) {Δ k target : ℕ} (hΔ : 0 < Δ) (hk : k ≤ a.length)
    (hdvd : prefixGcd a Δ k ∣ target) :
    let v := backSolveMod a Δ k target
    v.length = k ∧ (∀ x ∈ v, x < Δ) ∧
      (∑ j : Fin k, a.getD j.val 0 * v.getD j.val 0) ≡ target [MOD Δ] := by
  have hinv : ∀ r ≤ k,
      let st := (List.range r).foldl (backSolveStep a Δ k) (target % Δ, [])
      st.1 < Δ ∧ prefixGcd a Δ (k - r) ∣ st.1 ∧ st.2.length = r ∧ (∀ x ∈ st.2, x < Δ) ∧
      (st.1 + ∑ s : Fin r, a.getD (k - r + s.val) 0 * st.2.getD s.val 0) ≡ target [MOD Δ] := by
    intro r hr
    induction r with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Nat.sub_zero, List.length_nil,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      refine ⟨Nat.mod_lt _ hΔ, ?_, trivial, fun _ h ↦ (by cases h), Nat.mod_modEq _ _⟩
      have hgk : prefixGcd a Δ k ∣ Δ := prefixGcd_dvd_left a Δ k
      exact (Nat.dvd_mod_iff hgk).mpr hdvd
    | succ r ih =>
      obtain ⟨hrem_lt, hgCur_dvd, hlen, hbd, hsum⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range r).foldl (backSolveStep a Δ k) (target % Δ, [])
      set j := k - 1 - r
      set gPrev := prefixGcd a Δ j
      set aj := a.getD j 0
      set gCur := Nat.gcd gPrev aj
      set t := BinaryGcd.modInv aj gPrev
      set vj := ((st.1 / gCur) * t) % Δ
      set rem' := (st.1 + Δ - (aj * vj) % Δ) % Δ
      have hj_lt : j < a.length := by omega
      have hkr : k - r = j + 1 := by omega
      have hkr1 : k - (r + 1) = j := by omega
      have hgCur_eq : prefixGcd a Δ (k - r) = gCur := by
        rw [hkr, prefixGcd_succ a Δ j hj_lt]
      have hgPrev_pos : 0 < gPrev := prefixGcd_pos a hΔ j
      have hgPrev_dvd_Δ : gPrev ∣ Δ := prefixGcd_dvd_left a Δ j
      have hgCur_dvd_st : gCur ∣ st.1 := hgCur_eq ▸ hgCur_dvd
      have hvj_lt : vj < Δ := Nat.mod_lt _ hΔ
      have hrem'_lt : rem' < Δ := Nat.mod_lt _ hΔ
      have hmod_step : rem' + aj * vj ≡ st.1 [MOD Δ] := by
        have hle : (aj * vj) % Δ ≤ st.1 + Δ := le_trans (Nat.mod_lt _ hΔ).le (Nat.le_add_left _ _)
        calc rem' + aj * vj
            ≡ (st.1 + Δ - (aj * vj) % Δ) + (aj * vj) % Δ [MOD Δ] :=
              (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _).symm
          _ = st.1 + Δ := Nat.sub_add_cancel hle
          _ ≡ st.1 [MOD Δ] := by rw [Nat.ModEq, Nat.add_mod_right]
      have hgPrev_dvd_rem' : gPrev ∣ rem' := by
        have hstep_g : rem' + aj * vj ≡ st.1 [MOD gPrev] := hmod_step.of_dvd hgPrev_dvd_Δ
        have haj_t : aj * t ≡ gCur [MOD gPrev] := BinaryGcd.mul_modInv_modEq_gcd aj hgPrev_pos
        have hvj_mod : vj ≡ (st.1 / gCur) * t [MOD gPrev] :=
          (Nat.mod_modEq _ _).of_dvd hgPrev_dvd_Δ
        have haj_vj : aj * vj ≡ st.1 [MOD gPrev] := by
          calc aj * vj
              ≡ aj * ((st.1 / gCur) * t) [MOD gPrev] := Nat.ModEq.mul_left aj hvj_mod
            _ = (st.1 / gCur) * (aj * t) := by ring
            _ ≡ (st.1 / gCur) * gCur [MOD gPrev] := Nat.ModEq.mul_left _ haj_t
            _ = st.1 := Nat.div_mul_cancel hgCur_dvd_st
        have h0 : rem' + aj * vj ≡ 0 + aj * vj [MOD gPrev] := by
          rw [zero_add]
          exact hstep_g.trans haj_vj.symm
        exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_right_cancel' (aj * vj) h0)
      have hsum' : (rem' + ∑ s : Fin (r + 1),
          a.getD (k - (r + 1) + s.val) 0 * (vj :: st.2).getD s.val 0) ≡ target [MOD Δ] := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        have hidx0 : a.getD (k - (r + 1)) 0 = aj := by rw [hkr1]
        have htail : (∑ s : Fin r, a.getD (k - (r + 1) + (s.val + 1)) 0 * st.2.getD s.val 0) =
            ∑ s : Fin r, a.getD (k - r + s.val) 0 * st.2.getD s.val 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have heq : k - (r + 1) + (s.val + 1) = k - r + s.val := by omega
          rw [heq]
        rw [hidx0, htail, ← add_assoc]
        exact (hmod_step.add_right _).trans hsum
      refine ⟨hrem'_lt, hkr1 ▸ hgPrev_dvd_rem', by dsimp only [backSolveStep]; simp [hlen], ?_,
        hsum'⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hvj_lt
      · exact hbd x htl
  obtain ⟨hrem_lt, hΔ_dvd, hlen, hbd, hsum⟩ := hinv k le_rfl
  rw [Nat.sub_self, prefixGcd_zero] at hΔ_dvd
  have hrem0 : ((List.range k).foldl (backSolveStep a Δ k) (target % Δ, [])).1 = 0 :=
    Nat.eq_zero_of_dvd_of_lt hΔ_dvd hrem_lt
  rw [hrem0, zero_add] at hsum
  simp only [Nat.sub_self, zero_add] at hsum
  exact ⟨hlen, hbd, hsum⟩

/-- Column `col` of the upper-triangular kernel basis of `∑ a_j w_j ≡ 0 [MOD Δ]`. -/
@[expose] def modKernelCol (a : List ℕ) (Δ k col : ℕ) : List ℕ :=
  let gPrev := prefixGcd a Δ col
  let gCur := Nat.gcd gPrev (a.getD col 0)
  let q := gPrev / gCur
  let target := (Δ - (q * a.getD col 0) % Δ) % Δ
  backSolveMod a Δ col target ++ [q] ++ List.replicate (k - 1 - col) 0

/-- Upper-triangular `k × k` kernel basis matrix (stored row-major) of
`{ w ∈ ℤ^k : Δ ∣ ∑ a_j w_j }`, with diagonal entries dividing `Δ` and all entries `≤ Δ`. -/
@[expose] def modKernelMat (a : List ℕ) (Δ k : ℕ) : List (List ℤ) :=
  let cols := (List.range k).map fun col ↦ modKernelCol a Δ k col
  (List.range k).map fun row ↦
    (List.range k).map fun col ↦ ((cols.getD col []).getD row 0 : ℤ)

private lemma modKernelCol_spec (a : List ℕ) {Δ k col : ℕ} (hΔ : 0 < Δ) (hk : k ≤ a.length)
    (hcol : col < k) :
    let v := modKernelCol a Δ k col
    v.length = k ∧
    (∀ x ∈ v, x ≤ Δ) ∧
    (∀ r > col, v.getD r 0 = 0) ∧
    v.getD col 0 = prefixGcd a Δ col / prefixGcd a Δ (col + 1) ∧
    0 < v.getD col 0 ∧
    (∑ j : Fin k, a.getD j.val 0 * v.getD j.val 0) ≡ 0 [MOD Δ] := by
  set gPrev := prefixGcd a Δ col
  set aj := a.getD col 0
  set gCur := Nat.gcd gPrev aj
  set q := gPrev / gCur
  set target := (Δ - (q * aj) % Δ) % Δ
  have hgCur_eq : prefixGcd a Δ (col + 1) = gCur := prefixGcd_succ a Δ col (by omega)
  have hgCur_pos : 0 < gCur := by rw [← hgCur_eq]; exact prefixGcd_pos a hΔ (col + 1)
  have hgPrev_pos : 0 < gPrev := prefixGcd_pos a hΔ col
  have hgCur_dvd_prev : gCur ∣ gPrev := Nat.gcd_dvd_left gPrev aj
  have hgCur_dvd_aj : gCur ∣ aj := Nat.gcd_dvd_right gPrev aj
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hgPrev_pos hgCur_dvd_prev) hgCur_pos
  have hq_le : q ≤ Δ :=
    le_trans (Nat.div_le_self _ _) (Nat.le_of_dvd hΔ (prefixGcd_dvd_left a Δ col))
  have hgPrev_dvd_qaj : gPrev ∣ q * aj := by
    obtain ⟨e, he⟩ := hgCur_dvd_aj
    refine ⟨e, ?_⟩
    calc q * aj = q * (gCur * e) := by rw [he]
      _ = (q * gCur) * e := by ring
      _ = gPrev * e := by rw [Nat.div_mul_cancel hgCur_dvd_prev]
  have hgPrev_dvd_Δ : gPrev ∣ Δ := prefixGcd_dvd_left a Δ col
  have hgPrev_dvd_target : gPrev ∣ target := by
    have h1 : gPrev ∣ (q * aj) % Δ := (Nat.dvd_mod_iff hgPrev_dvd_Δ).mpr hgPrev_dvd_qaj
    have h2 : gPrev ∣ Δ - (q * aj) % Δ := Nat.dvd_sub hgPrev_dvd_Δ h1
    exact (Nat.dvd_mod_iff hgPrev_dvd_Δ).mpr h2
  obtain ⟨hplen, hpbd, hpsum⟩ :=
    backSolveMod_spec a hΔ (by omega : col ≤ a.length) hgPrev_dvd_target
  set pref := backSolveMod a Δ col target
  have hv_len : (pref ++ [q] ++ List.replicate (k - 1 - col) 0).length = k := by
    simp [hplen]; omega
  have hv_lt :
      ∀ j < col, (pref ++ [q] ++ List.replicate (k - 1 - col) 0).getD j 0 = pref.getD j 0 :=
    fun j hj ↦ by
      rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]
  have hv_eq : (pref ++ [q] ++ List.replicate (k - 1 - col) 0).getD col 0 = q := by
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), hplen, Nat.sub_self,
      List.singleton_append, List.getD_cons_zero]
  have hv_gt : ∀ r > col, (pref ++ [q] ++ List.replicate (k - 1 - col) 0).getD r 0 = 0 := by
    intro r hr
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), hplen]
    have hsub : r - col = (r - col - 1) + 1 := by omega
    rw [hsub, List.singleton_append, List.getD_cons_succ, List.getD_eq_getElem?_getD]
    by_cases hlt : r - col - 1 < k - 1 - col
    · simp [hlt]
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  have hsum_zero : (∑ j : Fin k, a.getD j.val 0 *
      (pref ++ [q] ++ List.replicate (k - 1 - col) 0).getD j.val 0) ≡ 0 [MOD Δ] := by
    have hsplit : (∑ j : Fin k, a.getD j.val 0 *
        (pref ++ [q] ++ List.replicate (k - 1 - col) 0).getD j.val 0) =
        (∑ j : Fin col, a.getD j.val 0 * pref.getD j.val 0) + aj * q := by
      have h1 : (∑ j : Fin k, a.getD j.val 0 *
          (pref ++ [q] ++ List.replicate (k - 1 - col) 0).getD j.val 0) =
          ∑ j ∈ Finset.range k, a.getD j 0 *
            (pref ++ [q] ++ List.replicate (k - 1 - col) 0).getD j 0 :=
        Fin.sum_univ_eq_sum_range (fun j ↦ a.getD j 0 *
          (pref ++ [q] ++ List.replicate (k - 1 - col) 0).getD j 0) k
      rw [h1]
      have hcut : Finset.range k = Finset.range (col + 1) ∪ (Finset.Ico (col + 1) k) := by
        ext x; simp; omega
      rw [hcut, Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
      have hhi : ∑ j ∈ Finset.Ico (col + 1) k, a.getD j 0 *
          (pref ++ [q] ++ List.replicate (k - 1 - col) 0).getD j 0 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hv_gt j (by simp only [Finset.mem_Ico] at hj; omega), mul_zero]
      rw [hhi, add_zero, Finset.sum_range_succ, hv_eq,
        Fin.sum_univ_eq_sum_range (fun j ↦ a.getD j 0 * pref.getD j 0) col]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hv_lt j (Finset.mem_range.mp hj)]
    rw [hsplit]
    have hle : (q * aj) % Δ ≤ Δ := (Nat.mod_lt _ hΔ).le
    calc (∑ j : Fin col, a.getD j.val 0 * pref.getD j.val 0) + aj * q
        ≡ target + (q * aj) % Δ [MOD Δ] := by
          rw [mul_comm aj q]
          exact hpsum.add (Nat.mod_modEq _ _).symm
      _ ≡ (Δ - (q * aj) % Δ) + (q * aj) % Δ [MOD Δ] := (Nat.mod_modEq _ _).add_right _
      _ = Δ := Nat.sub_add_cancel hle
      _ ≡ 0 [MOD Δ] := by rw [Nat.ModEq, Nat.mod_self, Nat.zero_mod]
  have hpos_col : 0 < (modKernelCol a Δ k col).getD col 0 := by
    change 0 < (pref ++ [q] ++ List.replicate (k - 1 - col) 0).getD col 0
    rw [hv_eq]; exact hq_pos
  refine ⟨hv_len, ?_, hv_gt, by rw [hgCur_eq]; exact hv_eq, hpos_col, hsum_zero⟩
  intro x hx
  change x ∈ pref ++ [q] ++ List.replicate (k - 1 - col) 0 at hx
  simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
  rcases hx with (h1 | rfl) | ⟨_, rfl⟩
  · exact (hpbd x h1).le
  · exact hq_le
  · exact Nat.zero_le Δ

/-- Helper: integer matrix view of a `List (List ℤ)` of shape `m × n`. -/
@[expose] def listToIntMat (m n : ℕ) (rows : List (List ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  fun i j ↦ (rows.getD i.val []).getD j.val 0

/-- Entrywise evaluation of `listToIntMat m n rows`. -/
theorem listToIntMat_apply (m n : ℕ) (rows : List (List ℤ)) (i : Fin m) (j : Fin n) :
    listToIntMat m n rows i j = (rows.getD i.val []).getD j.val 0 := rfl

/-- Helper: integer vector view of a `List ℤ` of length `n`. -/
@[expose] def listToIntVec (n : ℕ) (v : List ℤ) : Fin n → ℤ :=
  fun i ↦ v.getD i.val 0

/-- Entrywise evaluation of `listToIntVec n v`. -/
theorem listToIntVec_apply (n : ℕ) (v : List ℤ) (i : Fin n) :
    listToIntVec n v i = v.getD i.val 0 := rfl

/-- Unconditional positive-diagonal upper-triangularity of `modKernelMat a Δ k` for `0 < Δ`. -/
theorem modKernelMat_posUpperTri (a : List ℕ) {Δ k : ℕ} (hΔ : 0 < Δ) :
    (∀ i : Fin k, 0 < listToIntMat k k (modKernelMat a Δ k) i i) ∧
    (∀ i j : Fin k, i.val > j.val → listToIntMat k k (modKernelMat a Δ k) i j = 0) := by
  have hent : ∀ i j : Fin k,
      listToIntMat k k (modKernelMat a Δ k) i j =
        ((modKernelCol a Δ k j.val).getD i.val 0 : ℤ) := fun i j ↦ by
    unfold listToIntMat modKernelMat
    rw [getD_map_range_ah _ _ _ [] i.isLt, getD_map_range_ah _ _ _ 0 j.isLt,
      getD_map_range_ah _ _ _ [] j.isLt]
  have hplen : ∀ (col target : ℕ), (backSolveMod a Δ col target).length = col := by
    intro col target; unfold backSolveMod
    suffices ∀ r, ((List.range r).foldl (backSolveStep a Δ col) (target % Δ, [])).2.length = r from
      this col
    intro r; induction r with
    | zero => simp
    | succ s ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        backSolveStep_snd_length, ih]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hent i i]; unfold modKernelCol
    set q := prefixGcd a Δ i.val / Nat.gcd (prefixGcd a Δ i.val) (a.getD i.val 0)
    have hpl := hplen i.val ((Δ - (q * a.getD i.val 0) % Δ) % Δ)
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by rw [hpl]), hpl, Nat.sub_self,
      List.singleton_append, List.getD_cons_zero]
    have hg1 := prefixGcd_pos a hΔ i.val
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hg1 (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ hg1)
  · rw [hent i j]; unfold modKernelCol
    set q := prefixGcd a Δ j.val / Nat.gcd (prefixGcd a Δ j.val) (a.getD j.val 0)
    have hpl := hplen j.val ((Δ - (q * a.getD j.val 0) % Δ) % Δ)
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by rw [hpl]; omega), hpl,
      show i.val - j.val = (i.val - j.val - 1) + 1 by omega,
      List.singleton_append, List.getD_cons_succ, List.getD_eq_getElem?_getD]
    by_cases hlt : i.val - j.val - 1 < k - 1 - j.val
    · simp [hlt]
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl

private lemma modKernelMat_spec (a : List ℕ) {Δ k : ℕ} (hΔ : 0 < Δ) (hk : k ≤ a.length) :
    let W := listToIntMat k k (modKernelMat a Δ k)
    (∀ i j : Fin k, i.val > j.val → W i j = 0) ∧
    (∀ i : Fin k, 0 < W i i) ∧
    (∀ i j : Fin k, 0 ≤ W i j ∧ W i j ≤ (Δ : ℤ)) ∧
    (∀ w : Fin k → ℤ,
      ((Δ : ℤ) ∣ ∑ j : Fin k, (a.getD j.val 0 : ℤ) * w j) ↔ ∃ u : Fin k → ℤ, w = W *ᵥ u) := by
  intro W
  have hW_apply : ∀ i j : Fin k, W i j = ((modKernelCol a Δ k j.val).getD i.val 0 : ℤ) := by
    intro i j
    unfold W listToIntMat modKernelMat
    dsimp only
    rw [getD_map_range_ah _ _ _ [] i.isLt, getD_map_range_ah _ _ _ 0 j.isLt,
      getD_map_range_ah _ _ _ [] j.isLt]
  have htri : ∀ i j : Fin k, i.val > j.val → W i j = 0 := fun i j hij ↦ by
    rw [hW_apply i j, (modKernelCol_spec a hΔ hk j.isLt).2.2.1 i.val hij, Nat.cast_zero]
  have hdiag_pos : ∀ i : Fin k, 0 < W i i := fun i ↦ by
    rw [hW_apply i i]
    exact_mod_cast (modKernelCol_spec a hΔ hk i.isLt).2.2.2.2.1
  have hbd : ∀ i j : Fin k, 0 ≤ W i j ∧ W i j ≤ (Δ : ℤ) := fun i j ↦ by
    rw [hW_apply i j]
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have hcol_spec := modKernelCol_spec a hΔ hk j.isLt
    rw [List.getD_eq_getElem?_getD]
    cases h : (modKernelCol a Δ k j.val)[i.val]? with
    | none => simp
    | some x =>
      simp only [Option.getD_some]
      exact_mod_cast hcol_spec.2.1 x (List.mem_of_getElem? h)
  have hcol_ker : ∀ col : Fin k,
      (Δ : ℤ) ∣ ∑ j : Fin k, (a.getD j.val 0 : ℤ) * W j col := by
    intro col
    have hnat := (modKernelCol_spec a hΔ hk col.isLt).2.2.2.2.2
    rw [Nat.ModEq, Nat.zero_mod] at hnat
    have hdvd_nat : Δ ∣ ∑ j : Fin k, a.getD j.val 0 * (modKernelCol a Δ k col.val).getD j.val 0 :=
      Nat.dvd_of_mod_eq_zero hnat
    have hcast : (∑ j : Fin k, (a.getD j.val 0 : ℤ) * W j col) =
        ((∑ j : Fin k, a.getD j.val 0 * (modKernelCol a Δ k col.val).getD j.val 0 : ℕ) : ℤ) := by
      simp [hW_apply]
    rw [hcast]
    exact_mod_cast hdvd_nat
  refine ⟨htri, hdiag_pos, hbd, fun w ↦ ⟨?_, ?_⟩⟩
  · intro hdvd
    have hind : ∀ r ≤ k, ∀ v : Fin k → ℤ,
        (∀ j : Fin k, r ≤ j.val → v j = 0) →
        ((Δ : ℤ) ∣ ∑ j : Fin k, (a.getD j.val 0 : ℤ) * v j) →
        ∃ u : Fin k → ℤ, v = W *ᵥ u := by
      intro r
      induction r with
      | zero =>
        intro _ v hv0 _
        refine ⟨0, ?_⟩
        funext j
        rw [mulVec_zero, Pi.zero_apply, hv0 j (Nat.zero_le _)]
      | succ col ih =>
        intro hcol1 v hv0 hvdvd
        have hcol_lt : col < k := by omega
        let cFin : Fin k := ⟨col, hcol_lt⟩
        have hgPrev_dvd_sum : (prefixGcd a Δ col : ℤ) ∣
            (a.getD col 0 : ℤ) * v cFin := by
          have hΔ_dvd : (prefixGcd a Δ col : ℤ) ∣ (Δ : ℤ) :=
            Int.ofNat_dvd.mpr (prefixGcd_dvd_left a Δ col)
          have htot : (prefixGcd a Δ col : ℤ) ∣ ∑ j : Fin k, (a.getD j.val 0 : ℤ) * v j :=
            dvd_trans hΔ_dvd hvdvd
          have hrest : (prefixGcd a Δ col : ℤ) ∣
              ∑ j ∈ Finset.univ.erase cFin, (a.getD j.val 0 : ℤ) * v j := by
            refine Finset.dvd_sum fun j hj ↦ ?_
            have hjne : j ≠ cFin := (Finset.mem_erase.mp hj).1
            by_cases hjlt : j.val < col
            · exact dvd_mul_of_dvd_left
                (Int.ofNat_dvd.mpr (prefixGcd_dvd_entry a Δ col j.val hjlt (by omega))) _
            · have hjge : col + 1 ≤ j.val := by
                have : j.val ≠ col := fun h ↦ hjne (Fin.ext h)
                omega
              rw [hv0 j hjge, mul_zero]; exact dvd_zero _
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun j : Fin k ↦ (a.getD j.val 0 : ℤ) * v j) (Finset.mem_univ cFin)
          rw [← hsplit] at htot
          exact (dvd_add_left hrest).mp htot
        set gPrev := prefixGcd a Δ col
        set gCur := prefixGcd a Δ (col + 1)
        have hgCur_eq : gCur = Nat.gcd gPrev (a.getD col 0) :=
          prefixGcd_succ a Δ col (by omega)
        have hgCur_pos : 0 < gCur := prefixGcd_pos a hΔ (col + 1)
        have hq_dvd_vc : ((gPrev / gCur : ℕ) : ℤ) ∣ v cFin := by
          have hg1 : gPrev = gCur * (gPrev / gCur) :=
            (Nat.mul_div_cancel' (hgCur_eq ▸ Nat.gcd_dvd_left gPrev (a.getD col 0))).symm
          have hg2 : a.getD col 0 = gCur * (a.getD col 0 / gCur) :=
            (Nat.mul_div_cancel' (hgCur_eq ▸ Nat.gcd_dvd_right gPrev (a.getD col 0))).symm
          have hmul_dvd : ((gPrev / gCur : ℕ) : ℤ) ∣ ((a.getD col 0 / gCur : ℕ) : ℤ) * v cFin := by
            rw [hg1, hg2] at hgPrev_dvd_sum
            push_cast at hgPrev_dvd_sum
            rw [mul_assoc] at hgPrev_dvd_sum
            exact (mul_dvd_mul_iff_left (by exact_mod_cast hgCur_pos.ne')).mp hgPrev_dvd_sum
          have hcop : IsCoprime ((gPrev / gCur : ℕ) : ℤ) ((a.getD col 0 / gCur : ℕ) : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr
              (hgCur_eq ▸ Nat.coprime_div_gcd_div_gcd (hgCur_eq ▸ hgCur_pos))
          exact hcop.dvd_of_dvd_mul_left hmul_dvd
        have hdiag_eq : W cFin cFin = ((gPrev / gCur : ℕ) : ℤ) := by
          rw [hW_apply cFin cFin, (modKernelCol_spec a hΔ hk hcol_lt).2.2.2.1]
        obtain ⟨uc, huc⟩ := hdiag_eq ▸ hq_dvd_vc
        let v' : Fin k → ℤ := fun j ↦ v j - W j cFin * uc
        have hv'0 : ∀ j : Fin k, col ≤ j.val → v' j = 0 := by
          intro j hj
          dsimp only [v']
          by_cases hjeq : j.val = col
          · have hfin : j = cFin := Fin.ext hjeq
            subst hfin; rw [huc]; ring
          · have hjgt : col + 1 ≤ j.val := by omega
            rw [hv0 j hjgt, htri j cFin (by dsimp [cFin]; omega), zero_mul, sub_zero]
        have hv'dvd : (Δ : ℤ) ∣ ∑ j : Fin k, (a.getD j.val 0 : ℤ) * v' j := by
          have heq : (∑ j : Fin k, (a.getD j.val 0 : ℤ) * v' j) =
              (∑ j : Fin k, (a.getD j.val 0 : ℤ) * v j) -
                uc * (∑ j : Fin k, (a.getD j.val 0 : ℤ) * W j cFin) := by
            simp only [v', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [heq]
          exact dvd_sub hvdvd (dvd_mul_of_dvd_right (hcol_ker cFin) uc)
        obtain ⟨u', hu'⟩ := ih (by omega) v' hv'0 hv'dvd
        refine ⟨u' + Pi.single cFin uc, ?_⟩
        funext j
        rw [mulVec_add, Pi.add_apply, ← hu', mulVec_single]
        simp only [Pi.smul_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op, v']
        ring
    exact hind k le_rfl w (fun j hj ↦ by omega) hdvd
  · rintro ⟨u, rfl⟩
    have heq : (∑ j : Fin k, (a.getD j.val 0 : ℤ) * (W *ᵥ u) j) =
        ∑ col : Fin k, u col * (∑ j : Fin k, (a.getD j.val 0 : ℤ) * W j col) := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    exact Finset.dvd_sum fun col _ ↦ dvd_mul_of_dvd_right (hcol_ker col) (u col)

/-- Multiply two `k × k` integer matrices stored row-major. -/
@[expose] def intMatMulList (k : ℕ) (A B : List (List ℤ)) : List (List ℤ) :=
  (List.range k).map fun i ↦
    (List.range k).map fun j ↦
      (List.range k).foldl (fun acc t ↦
        acc + (A.getD i []).getD t 0 * (B.getD t []).getD j 0) 0

/-- Matrix multiplication of list-encoded `k × k` integer matrices agrees with `Matrix.mul`. -/
theorem intMatMulList_toMat (k : ℕ) (A B : List (List ℤ)) :
    listToIntMat k k (intMatMulList k A B) = listToIntMat k k A * listToIntMat k k B := by
  ext i j
  rw [Matrix.mul_apply]
  change ((intMatMulList k A B).getD i.val []).getD j.val 0 = _
  unfold intMatMulList
  dsimp only [listToIntMat]
  rw [getD_map_range_ah _ _ _ [] i.isLt, getD_map_range_ah _ _ _ 0 j.isLt,
    Fin.sum_univ_eq_sum_range (fun t ↦ (A.getD i.val []).getD t 0 * (B.getD t []).getD j.val 0) k]
  suffices ∀ (n : ℕ) (f : ℕ → ℤ) (acc : ℤ),
      (List.range n).foldl (fun a t ↦ a + f t) acc = acc + ∑ t ∈ Finset.range n, f t by
    simpa using this k (fun t ↦ (A.getD i.val []).getD t 0 * (B.getD t []).getD j.val 0) 0
  intro n f
  induction n with
  | zero => intro acc; simp
  | succ m ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]
    ring

/-- Row/column shape of `intMatMulList k A B`. -/
theorem intMatMulList_shape (k : ℕ) (A B : List (List ℤ)) :
    (intMatMulList k A B).length = k ∧ ∀ r ∈ intMatMulList k A B, r.length = k := by
  refine ⟨by simp [intMatMulList], fun r hr ↦ ?_⟩
  simp only [intMatMulList, List.mem_map, List.mem_range] at hr
  obtain ⟨_, _, rfl⟩ := hr; simp

/-- `intMatMulList` written with `List.sum` instead of `List.foldl`. -/
theorem intMatMulList_eq_sum (k : ℕ) (A B : List (List ℤ)) :
    intMatMulList k A B =
      (List.range k).map fun i ↦ (List.range k).map fun j ↦
        ((List.range k).map fun t ↦ (A.getD i []).getD t 0 * (B.getD t []).getD j 0).sum := by
  unfold intMatMulList
  congr 1; funext i; congr 1; funext j
  suffices ∀ (l : List ℕ) (f : ℕ → ℤ) (acc : ℤ),
      l.foldl (fun a t ↦ a + f t) acc = acc + (l.map f).sum by
    simpa using this (List.range k) (fun t ↦ (A.getD i []).getD t 0 * (B.getD t []).getD j 0) 0
  intro l f
  induction l with
  | nil => intro acc; simp
  | cons x xs ih => intro acc; simp [ih, add_assoc]

/-- Subtract `q` times column `r` from column `c` of a `k × k` integer matrix (row-major). -/
@[expose] def subColMultiple (k : ℕ) (H : List (List ℤ)) (c r : ℕ) (q : ℤ) : List (List ℤ) :=
  (List.range k).map fun i ↦
    (List.range k).map fun j ↦
      if j == c then (H.getD i []).getD c 0 - q * (H.getD i []).getD r 0
      else (H.getD i []).getD j 0

/-- Row/column shape of `subColMultiple k H c r q`. -/
theorem subColMultiple_shape (k : ℕ) (H : List (List ℤ)) (c r : ℕ) (q : ℤ) :
    (subColMultiple k H c r q).length = k ∧ ∀ row ∈ subColMultiple k H c r q, row.length = k := by
  refine ⟨by simp [subColMultiple], fun row hr ↦ ?_⟩
  simp only [subColMultiple, List.mem_map, List.mem_range] at hr
  obtain ⟨_, _, rfl⟩ := hr; simp

/-- In-bounds entry evaluation of `subColMultiple k H c r q`. -/
theorem subColMultiple_getD (k : ℕ) (H : List (List ℤ)) (c r : ℕ) (q : ℤ)
    {i j : ℕ} (hi : i < k) (hj : j < k) :
    ((subColMultiple k H c r q).getD i []).getD j 0 =
      if j = c then (H.getD i []).getD c 0 - q * (H.getD i []).getD r 0
      else (H.getD i []).getD j 0 := by
  unfold subColMultiple
  rw [getD_map_range_ah _ _ _ [] hi, getD_map_range_ah _ _ _ 0 hj]
  simp only [beq_iff_eq]

/-- Out-of-bounds column entry evaluation of `subColMultiple k H c r q`. -/
theorem subColMultiple_getD_of_ge (k : ℕ) (H : List (List ℤ)) (c r : ℕ) (q : ℤ)
    {i j : ℕ} (hi : i < k) (hj : k ≤ j) :
    ((subColMultiple k H c r q).getD i []).getD j 0 = 0 := by
  unfold subColMultiple
  rw [getD_map_range_ah _ _ _ [] hi, List.getD_eq_default _ _ (by simp; omega)]

/-- Reduce column `c` of an upper-triangular `k × k` matrix `H` using columns `c-1, …, 0` so all
entries above the diagonal lie in `[0, H[r, r])`. -/
@[expose] def reduceColUpper (k : ℕ) (H : List (List ℤ)) (c : ℕ) : List (List ℤ) :=
  (List.range c).foldl (fun M step ↦
    let r := c - 1 - step
    let d := (M.getD r []).getD r 0
    let q := if d == 0 then 0 else Int.ediv ((M.getD r []).getD c 0) d
    subColMultiple k M c r q) H

/-- Fold characterization of `reduceColUpper`. -/
theorem reduceColUpper_eq_fold (k : ℕ) (H : List (List ℤ)) (c : ℕ) :
    reduceColUpper k H c = (List.range c).foldl (fun M step ↦
      let r := c - 1 - step
      let d := (M.getD r []).getD r 0
      let q := if d == 0 then 0 else Int.ediv ((M.getD r []).getD c 0) d
      subColMultiple k M c r q) H := rfl

/-- `reduceColUpper` preserves `k × k` list-matrix shape. -/
theorem reduceColUpper_shape (k : ℕ) (H : List (List ℤ)) (c : ℕ)
    (hH : H.length = k ∧ ∀ r ∈ H, r.length = k) :
    (reduceColUpper k H c).length = k ∧ ∀ r ∈ reduceColUpper k H c, r.length = k := by
  unfold reduceColUpper
  let step : List (List ℤ) → ℕ → List (List ℤ) := fun M s ↦
    let r := c - 1 - s
    let d := (M.getD r []).getD r 0
    subColMultiple k M c r (if d == 0 then 0 else Int.ediv ((M.getD r []).getD c 0) d)
  suffices ∀ (ls : List ℕ) (M' : List (List ℤ)),
      (M'.length = k ∧ ∀ r ∈ M', r.length = k) →
      (ls.foldl step M').length = k ∧ ∀ r ∈ ls.foldl step M', r.length = k from this _ H hH
  intro ls
  induction ls with
  | nil => exact fun _ h ↦ h
  | cons _ ls' ihs => exact fun M' _ ↦ ihs _ (subColMultiple_shape k M' c _ _)

/-- Reduce all columns of an upper-triangular `k × k` integer matrix so every superdiagonal entry
lies in `[0, H[r, r])`. -/
@[expose] def reduceUpperTri (k : ℕ) (H : List (List ℤ)) : List (List ℤ) :=
  (List.range k).foldl (reduceColUpper k) H

/-- Fold characterization of `reduceUpperTri`. -/
theorem reduceUpperTri_eq_fold (k : ℕ) (H : List (List ℤ)) :
    reduceUpperTri k H = (List.range k).foldl (reduceColUpper k) H := rfl

/-- `reduceUpperTri` preserves `k × k` list-matrix shape. -/
theorem reduceUpperTri_shape (k : ℕ) (H : List (List ℤ))
    (hH : H.length = k ∧ ∀ r ∈ H, r.length = k) :
    (reduceUpperTri k H).length = k ∧ ∀ r ∈ reduceUpperTri k H, r.length = k := by
  unfold reduceUpperTri
  suffices ∀ (l : List ℕ) (M : List (List ℤ)),
      (M.length = k ∧ ∀ r ∈ M, r.length = k) →
      (l.foldl (reduceColUpper k) M).length = k ∧
        ∀ r ∈ l.foldl (reduceColUpper k) M, r.length = k from this _ H hH
  intro l; induction l with
  | nil => exact fun _ h ↦ h
  | cons c cs ih => exact fun M hM ↦ ih _ (reduceColUpper_shape k M c hM)

private lemma subColMultiple_spec (k : ℕ) (H : List (List ℤ)) {c r : Fin k} (hrc : r ≠ c) (q : ℤ) :
    let M := listToIntMat k k H
    let M' := listToIntMat k k (subColMultiple k H c.val r.val q)
    (∀ i j : Fin k, M' i j = if j = c then M i c - q * M i r else M i j) ∧
    (∀ v : Fin k → ℤ, (∃ u, v = M *ᵥ u) ↔ (∃ u, v = M' *ᵥ u)) := by
  intro M M'
  have hent : ∀ i j : Fin k, M' i j = if j = c then M i c - q * M i r else M i j := by
    intro i j
    unfold M' M listToIntMat subColMultiple
    rw [getD_map_range_ah _ _ _ [] i.isLt, getD_map_range_ah _ _ _ 0 j.isLt]
    by_cases hjc : j = c
    · subst hjc; simp
    · have hne : j.val ≠ c.val := fun h ↦ hjc (Fin.ext h)
      simp [hjc, hne]
  refine ⟨hent, fun v ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨u, rfl⟩
    refine ⟨u + Pi.single (M := fun _ : Fin k ↦ ℤ) r (q * u c), ?_⟩
    funext i
    simp only [mulVec, dotProduct, Pi.add_apply]
    have hterm : ∀ j : Fin k, M' i j * (u j + Pi.single (M := fun _ : Fin k ↦ ℤ) r (q * u c) j) =
        M i j * u j + (if j = r then M i r * (q * u c) else 0) -
          (if j = c then q * M i r * u c else 0) := by
      intro j
      rw [hent i j]
      by_cases hjr : j = r
      · subst hjr
        simp only [hrc, ↓reduceIte, Pi.single_eq_same]; ring
      · by_cases hjc : j = c
        · subst hjc
          simp only [hjr, ↓reduceIte, Pi.single_eq_of_ne hjr, add_zero]; ring
        · simp [hjr, hjc]
    simp [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  · rintro ⟨u, rfl⟩
    refine ⟨u - Pi.single (M := fun _ : Fin k ↦ ℤ) r (q * u c), ?_⟩
    funext i
    simp only [mulVec, dotProduct, Pi.sub_apply]
    have hterm : ∀ j : Fin k, M i j * (u j - Pi.single (M := fun _ : Fin k ↦ ℤ) r (q * u c) j) =
        M' i j * u j + (if j = c then q * M i r * u c else 0) -
          (if j = r then M i r * (q * u c) else 0) := by
      intro j
      rw [hent i j]
      by_cases hjr : j = r
      · subst hjr
        simp only [hrc, ↓reduceIte, Pi.single_eq_same]; ring
      · by_cases hjc : j = c
        · subst hjc
          simp only [hjr, ↓reduceIte, Pi.single_eq_of_ne hjr, sub_zero]; ring
        · simp [hjr, hjc]
    simp [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

private lemma reduceUpperTri_spec (k : ℕ) (H : List (List ℤ))
    (htri : ∀ i j : Fin k, i.val > j.val → listToIntMat k k H i j = 0)
    (hdiag : ∀ i : Fin k, 0 < listToIntMat k k H i i) :
    let R := listToIntMat k k (reduceUpperTri k H)
    (∀ i j : Fin k, i.val > j.val → R i j = 0) ∧
    (∀ i : Fin k, R i i = listToIntMat k k H i i) ∧
    (∀ i j : Fin k, i.val < j.val → 0 ≤ R i j ∧ R i j < R i i) ∧
    (∀ v : Fin k → ℤ, (∃ u, v = listToIntMat k k H *ᵥ u) ↔ (∃ u, v = R *ᵥ u)) := by
  have hcol_spec : ∀ (M : List (List ℤ)) (c : Fin k),
      (∀ i j : Fin k, i.val > j.val → listToIntMat k k M i j = 0) →
      (∀ i : Fin k, 0 < listToIntMat k k M i i) →
      let M' := listToIntMat k k (reduceColUpper k M c.val)
      (∀ i j : Fin k, j ≠ c → M' i j = listToIntMat k k M i j) ∧
      (∀ i : Fin k, i.val > c.val → M' i c = 0) ∧
      M' c c = listToIntMat k k M c c ∧
      (∀ i : Fin k, i.val < c.val → 0 ≤ M' i c ∧ M' i c < listToIntMat k k M i i) ∧
      (∀ v : Fin k → ℤ, (∃ u, v = listToIntMat k k M *ᵥ u) ↔ (∃ u, v = M' *ᵥ u)) := by
    intro M c hMtri hMdiag
    have hstep : ∀ s ≤ c.val,
        let Ms := (List.range s).foldl (fun M step ↦
          let r := c.val - 1 - step
          let d := (M.getD r []).getD r 0
          let q := if d == 0 then 0 else Int.ediv ((M.getD r []).getD c.val 0) d
          subColMultiple k M c.val r q) M
        let Mat := listToIntMat k k Ms
        (∀ i j : Fin k, j ≠ c → Mat i j = listToIntMat k k M i j) ∧
        (∀ i : Fin k, i.val > c.val → Mat i c = 0) ∧
        Mat c c = listToIntMat k k M c c ∧
        (∀ i : Fin k, c.val - s ≤ i.val → i.val < c.val →
          0 ≤ Mat i c ∧ Mat i c < listToIntMat k k M i i) ∧
        (∀ v : Fin k → ℤ, (∃ u, v = listToIntMat k k M *ᵥ u) ↔ (∃ u, v = Mat *ᵥ u)) := by
      intro s hs
      induction s with
      | zero =>
        rw [List.range_zero, List.foldl_nil, Nat.sub_zero]
        exact ⟨fun _ _ _ ↦ rfl, fun i hi ↦ hMtri i c hi, rfl, fun i h1 h2 ↦ by omega,
          fun _ ↦ Iff.rfl⟩
      | succ s ih =>
        obtain ⟨hother, hbelow, hcc, hred, hspan⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set Ms := (List.range s).foldl (fun M step ↦
          let r := c.val - 1 - step
          let d := (M.getD r []).getD r 0
          let q := if d == 0 then 0 else Int.ediv ((M.getD r []).getD c.val 0) d
          subColMultiple k M c.val r q) M
        let rFin : Fin k := ⟨c.val - 1 - s, by omega⟩
        have hrc : rFin ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [rFin] at this; omega
        have hd_eq : (Ms.getD rFin.val []).getD rFin.val 0 = listToIntMat k k M rFin rFin :=
          hother rFin rFin hrc
        have hd_pos : 0 < (Ms.getD rFin.val []).getD rFin.val 0 := hd_eq ▸ hMdiag rFin
        have hd_ne : (Ms.getD rFin.val []).getD rFin.val 0 ≠ 0 := hd_pos.ne'
        set q := if ((Ms.getD rFin.val []).getD rFin.val 0) == 0 then 0
          else Int.ediv ((Ms.getD rFin.val []).getD c.val 0) ((Ms.getD rFin.val []).getD rFin.val 0)
        have hq_eq : q = Int.ediv (listToIntMat k k Ms rFin c) (listToIntMat k k M rFin rFin) := by
          dsimp only [q]
          simp only [beq_iff_eq, hd_eq, (hMdiag rFin).ne', ↓reduceIte]
          rfl
        obtain ⟨hent, hsp⟩ := subColMultiple_spec k Ms (c := c) (r := rFin) hrc q
        refine ⟨?_, ?_, ?_, ?_, fun v ↦ (hspan v).trans (hsp v)⟩
        · intro i j hjc; rw [hent i j]; simp [hjc, hother i j hjc]
        · intro i hi
          rw [hent i c]; simp only [↓reduceIte]
          rw [hbelow i hi, hother i rFin hrc, hMtri i rFin (by dsimp [rFin]; omega),
            mul_zero, sub_zero]
        · rw [hent c c]; simp only [↓reduceIte]
          rw [hcc, hother c rFin hrc, hMtri c rFin (by dsimp [rFin]; omega), mul_zero, sub_zero]
        · intro i hlo hhi
          rw [hent i c]; simp only [↓reduceIte]
          by_cases hir : i.val = rFin.val
          · have hfin : i = rFin := Fin.ext hir
            subst hfin
            rw [hother rFin rFin hrc, hq_eq]
            have hrem : listToIntMat k k Ms rFin c -
                (listToIntMat k k Ms rFin c / listToIntMat k k M rFin rFin) *
                  listToIntMat k k M rFin rFin =
                listToIntMat k k Ms rFin c % listToIntMat k k M rFin rFin := by
              have hdiv := Int.mul_ediv_add_emod (listToIntMat k k Ms rFin c)
                (listToIntMat k k M rFin rFin)
              linarith
            change 0 ≤ listToIntMat k k Ms rFin c -
                (listToIntMat k k Ms rFin c / listToIntMat k k M rFin rFin) *
                  listToIntMat k k M rFin rFin ∧
              listToIntMat k k Ms rFin c -
                (listToIntMat k k Ms rFin c / listToIntMat k k M rFin rFin) *
                  listToIntMat k k M rFin rFin < listToIntMat k k M rFin rFin
            rw [hrem]
            exact ⟨Int.emod_nonneg _ (hMdiag rFin).ne', Int.emod_lt_of_pos _ (hMdiag rFin)⟩
          · have hgt : i.val > rFin.val := by dsimp [rFin] at hir ⊢; omega
            rw [hother i rFin hrc, hMtri i rFin hgt, mul_zero, sub_zero]
            exact hred i (by dsimp [rFin] at hgt; omega) hhi
    obtain ⟨h1, h2, h3, h4, h5⟩ := hstep c.val le_rfl
    exact ⟨h1, h2, h3, fun i hi ↦ h4 i (by omega) hi, h5⟩
  have hfold : ∀ m ≤ k,
      let R := listToIntMat k k ((List.range m).foldl (reduceColUpper k) H)
      (∀ i j : Fin k, i.val > j.val → R i j = 0) ∧
      (∀ i : Fin k, R i i = listToIntMat k k H i i) ∧
      (∀ i j : Fin k, j.val < m → i.val < j.val → 0 ≤ R i j ∧ R i j < R i i) ∧
      (∀ v : Fin k → ℤ, (∃ u, v = listToIntMat k k H *ᵥ u) ↔ (∃ u, v = R *ᵥ u)) := by
    intro m hm
    induction m with
    | zero =>
      rw [List.range_zero, List.foldl_nil]
      exact ⟨htri, fun _ ↦ rfl, fun _ _ h ↦ by omega, fun _ ↦ Iff.rfl⟩
    | succ m ih =>
      obtain ⟨ht1, hd1, hr1, hs1⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range m).foldl (reduceColUpper k) H
      have hdiag_cur : ∀ i : Fin k, 0 < listToIntMat k k cur i i := fun i ↦ hd1 i ▸ hdiag i
      obtain ⟨hoth, hbel, hcc, hred, hsp⟩ := hcol_spec cur ⟨m, by omega⟩ ht1 hdiag_cur
      refine ⟨?_, ?_, ?_, fun v ↦ (hs1 v).trans (hsp v)⟩
      · intro i j hij
        by_cases hjm : j = ⟨m, by omega⟩
        · rw [hjm]; exact hbel i (by rw [hjm] at hij; exact hij)
        · rw [hoth i j hjm]; exact ht1 i j hij
      · intro i
        by_cases him : i = ⟨m, by omega⟩
        · rw [him, hcc, hd1]
        · rw [hoth i i him, hd1]
      · intro i j hjm hij
        by_cases hj : j = ⟨m, by omega⟩
        · rw [hj]
          have h1 := hred i (by rw [hj] at hij; exact hij)
          rw [hoth i i (fun h ↦ by have := congrArg Fin.val h; rw [hj] at hij; simp at this; omega)]
          exact h1
        · have hjlt : j.val < m := by
            have : j.val ≠ m := fun h ↦ hj (Fin.ext h)
            omega
          rw [hoth i j hj]
          have hd_eq :
              listToIntMat k k (reduceColUpper k cur m) i i = listToIntMat k k cur i i := by
            by_cases hi : i = ⟨m, by omega⟩
            · rw [hi]; exact hcc
            · exact hoth i i hi
          rw [hd_eq]
          exact hr1 i j hjlt hij
  obtain ⟨h1, h2, h3, h4⟩ := hfold k le_rfl
  exact ⟨h1, h2, fun i j hij ↦ h3 i j j.isLt hij, h4⟩

/-- State of iterative modular congruence intersection: `none` if infeasible, or `some (w₀, G)`
where `w₀ ∈ [0, Δ)^k` is a particular solution and `G ∈ [0, Δ]^{k × k}` is an upper-triangular
basis of the homogeneous kernel. -/
abbrev ModSystemState := Option (List ℕ × List (List ℤ))

/-- One congruence step intersecting `(w₀, G)` with `c · w ≡ rhs (mod Δ)`. -/
@[expose] def modSystemStep (Δ k : ℕ) (st : ModSystemState) (rowRhs : List ℤ × ℤ) :
    ModSystemState :=
  match st with
  | none => none
  | some (w0, G) =>
    let c := rowRhs.1
    let rhs := rowRhs.2
    -- Residual `rhs - c · w0` reduced modulo `Δ` into `[0, Δ)`.
    let cw0 : ℤ := (List.range k).foldl (fun acc j ↦ acc + c.getD j 0 * (w0.getD j 0 : ℤ)) 0
    let target : ℕ := ((rhs - cw0) % (Δ : ℤ)).toNat
    -- Transformed congruence vector `a_col = (c · G_col) mod Δ ∈ [0, Δ)`.
    let a : List ℕ := (List.range k).map fun col ↦
      let s : ℤ := (List.range k).foldl (fun acc i ↦
        acc + c.getD i 0 * (G.getD i []).getD col 0) 0
      (s % (Δ : ℤ)).toNat
    let gAll := prefixGcd a Δ k
    if target % gAll == 0 then
      let u0 := backSolveMod a Δ k target
      let W := modKernelMat a Δ k
      let w0' : List ℕ := (List.range k).map fun i ↦
        let shift : ℤ := (List.range k).foldl (fun acc j ↦
          acc + (G.getD i []).getD j 0 * (u0.getD j 0 : ℤ)) 0
        (((w0.getD i 0 : ℤ) + shift) % (Δ : ℤ)).toNat
      let G' := reduceUpperTri k (intMatMulList k G W)
      some (w0', G')
    else none

/-- `modSystemStep` on `none` returns `none`. -/
theorem modSystemStep_none (Δ k : ℕ) (rowRhs : List ℤ × ℤ) :
    modSystemStep Δ k none rowRhs = none := rfl

/-- `modSystemStep` on `some (w0, G)` checks divisibility and updates `(w0, G)`. -/
theorem modSystemStep_some (Δ k : ℕ) (w0 : List ℕ) (G : List (List ℤ)) (rowRhs : List ℤ × ℤ) :
    modSystemStep Δ k (some (w0, G)) rowRhs =
      let cw0 := (List.range k).foldl (fun acc j ↦ acc + rowRhs.1.getD j 0 * (w0.getD j 0 : ℤ)) 0
      let target := ((rowRhs.2 - cw0) % (Δ : ℤ)).toNat
      let a := (List.range k).map fun col ↦
        (((List.range k).foldl (fun acc i ↦
          acc + rowRhs.1.getD i 0 * (G.getD i []).getD col 0) 0) % (Δ : ℤ)).toNat
      if target % prefixGcd a Δ k == 0 then
        let u0 := backSolveMod a Δ k target
        some ((List.range k).map fun i ↦
          (((w0.getD i 0 : ℤ) + (List.range k).foldl (fun acc j ↦
            acc + (G.getD i []).getD j 0 * (u0.getD j 0 : ℤ)) 0) % (Δ : ℤ)).toNat,
          reduceUpperTri k (intMatMulList k G (modKernelMat a Δ k)))
      else none := rfl

/-- Identity `k × k` integer matrix stored row-major. -/
@[expose] def intIdMatList (k : ℕ) : List (List ℤ) :=
  (List.range k).map fun i ↦ (List.range k).map fun j ↦ if i == j then 1 else 0

/-- Row/column shape of `intIdMatList k`. -/
theorem intIdMatList_shape (k : ℕ) :
    (intIdMatList k).length = k ∧ ∀ r ∈ intIdMatList k, r.length = k := by
  refine ⟨by simp [intIdMatList], fun r hr ↦ ?_⟩
  simp only [intIdMatList, List.mem_map, List.mem_range] at hr
  obtain ⟨_, _, rfl⟩ := hr; simp

/-- In-bounds entry evaluation of `intIdMatList k`. -/
theorem intIdMatList_getD (k : ℕ) {i j : ℕ} (hi : i < k) (hj : j < k) :
    ((intIdMatList k).getD i []).getD j 0 = if i = j then 1 else 0 := by
  unfold intIdMatList
  rw [getD_map_range_ah _ _ _ [] hi, getD_map_range_ah _ _ _ 0 hj]
  simp only [beq_iff_eq]

/-- Solve a system of modular linear congruences `C *ᵥ w ≡ rhs (mod Δ)` (`0 < Δ`) on `w ∈ ℤ^k`. -/
@[expose] def solveModSystem (Δ k : ℕ) (eqs : List (List ℤ × ℤ)) : ModSystemState :=
  eqs.foldl (modSystemStep Δ k) (some (List.replicate k 0, intIdMatList k))

/-- Fold characterization of `solveModSystem`. -/
theorem solveModSystem_eq_fold (Δ k : ℕ) (eqs : List (List ℤ × ℤ)) :
    solveModSystem Δ k eqs =
      eqs.foldl (modSystemStep Δ k) (some (List.replicate k 0, intIdMatList k)) := rfl

/-- `solveModSystem` on the empty list returns the zero vector and identity matrix. -/
theorem solveModSystem_nil (Δ k : ℕ) :
    solveModSystem Δ k [] = some (List.replicate k 0, intIdMatList k) := rfl

/-- Appending one congruence advances `solveModSystem` by one `modSystemStep`. -/
theorem solveModSystem_append_singleton (Δ k : ℕ) (eqs : List (List ℤ × ℤ)) (row : List ℤ × ℤ) :
    solveModSystem Δ k (eqs ++ [row]) = modSystemStep Δ k (solveModSystem Δ k eqs) row := by
  simp [solveModSystem]

private lemma foldl_dot_int_eq (k : ℕ) (f : ℕ → ℤ) :
    (List.range k).foldl (fun acc j ↦ acc + f j) 0 = ∑ j : Fin k, f j.val := by
  rw [Fin.sum_univ_eq_sum_range]
  suffices ∀ (n : ℕ) (acc : ℤ),
      (List.range n).foldl (fun a t ↦ a + f t) acc = acc + ∑ t ∈ Finset.range n, f t by
    simpa using this k 0
  intro n
  induction n with
  | zero => intro acc; simp
  | succ m ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]
    ring

private lemma toNat_emod_cast (z : ℤ) {Δ : ℕ} (hΔ : 0 < Δ) :
    ((z % (Δ : ℤ)).toNat : ℤ) = z % (Δ : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg z (by exact_mod_cast hΔ.ne'))

private lemma int_dvd_sub_of_emod (a b : ℤ) {Δ : ℕ} (hΔ : 0 < Δ) :
    (Δ : ℤ) ∣ (((a % (Δ : ℤ)).toNat : ℤ) - a) ∧
    ((Δ : ℤ) ∣ (a - b) ↔ a % (Δ : ℤ) = b % (Δ : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [toNat_emod_cast a hΔ]
    have h := Int.mul_ediv_add_emod a (Δ : ℤ)
    exact ⟨-(a / (Δ : ℤ)), by linarith⟩
  · exact ⟨fun h ↦ Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h),
      fun h ↦ Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)⟩

/-- Exact soundness and completeness of `solveModSystem`: returns `some (w0, G)` iff the system of
congruences modulo `Δ` is solvable, in which case `G` is upper-triangular with entries in `[0, Δ]`
and positive diagonal dividing `Δ`, `w0` has entries in `[0, Δ)`, and the solution set is
`{ w0 + G *ᵥ u : u ∈ ℤ^k }`. -/
theorem solveModSystem_spec {Δ k : ℕ} (hΔ : 0 < Δ) (eqs : List (List ℤ × ℤ)) :
    (∀ w0 G, solveModSystem Δ k eqs = some (w0, G) →
      w0.length = k ∧
      (∀ x ∈ w0, x < Δ) ∧
      (∀ i j : Fin k, i.val > j.val → listToIntMat k k G i j = 0) ∧
      (∀ i : Fin k, 0 < listToIntMat k k G i i ∧ listToIntMat k k G i i ∣ (Δ : ℤ)) ∧
      (∀ i j : Fin k, 0 ≤ listToIntMat k k G i j ∧ listToIntMat k k G i j ≤ (Δ : ℤ)) ∧
      (∀ w : Fin k → ℤ,
        (∀ eq ∈ eqs, (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * w j) - eq.2)) ↔
        ∃ u : Fin k → ℤ, w = (fun j : Fin k ↦ (w0.getD j.val 0 : ℤ)) + listToIntMat k k G *ᵥ u)) ∧
    (solveModSystem Δ k eqs = none ↔
      ¬ ∃ w : Fin k → ℤ, ∀ eq ∈ eqs,
        (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * w j) - eq.2)) := by
  have hstep : ∀ (prefixEqs : List (List ℤ × ℤ)) (st : ModSystemState) (row : List ℤ × ℤ),
      ((∀ w0 G, st = some (w0, G) →
        w0.length = k ∧ (∀ x ∈ w0, x < Δ) ∧
        (∀ i j : Fin k, i.val > j.val → listToIntMat k k G i j = 0) ∧
        (∀ i : Fin k, 0 < listToIntMat k k G i i ∧ listToIntMat k k G i i ∣ (Δ : ℤ)) ∧
        (∀ i j : Fin k, 0 ≤ listToIntMat k k G i j ∧ listToIntMat k k G i j ≤ (Δ : ℤ)) ∧
        (∀ w : Fin k → ℤ,
          (∀ eq ∈ prefixEqs, (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * w j) - eq.2)) ↔
          ∃ u : Fin k → ℤ, w = (fun j ↦ (w0.getD j.val 0 : ℤ)) + listToIntMat k k G *ᵥ u)) ∧
       (st = none ↔
        ¬ ∃ w : Fin k → ℤ, ∀ eq ∈ prefixEqs,
          (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * w j) - eq.2))) →
      let st' := modSystemStep Δ k st row
      ((∀ w0 G, st' = some (w0, G) →
        w0.length = k ∧ (∀ x ∈ w0, x < Δ) ∧
        (∀ i j : Fin k, i.val > j.val → listToIntMat k k G i j = 0) ∧
        (∀ i : Fin k, 0 < listToIntMat k k G i i ∧ listToIntMat k k G i i ∣ (Δ : ℤ)) ∧
        (∀ i j : Fin k, 0 ≤ listToIntMat k k G i j ∧ listToIntMat k k G i j ≤ (Δ : ℤ)) ∧
        (∀ w : Fin k → ℤ,
          (∀ eq ∈ prefixEqs ++ [row], (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * w j) - eq.2)) ↔
          ∃ u : Fin k → ℤ, w = (fun j ↦ (w0.getD j.val 0 : ℤ)) + listToIntMat k k G *ᵥ u)) ∧
       (st' = none ↔
        ¬ ∃ w : Fin k → ℤ, ∀ eq ∈ prefixEqs ++ [row],
          (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * w j) - eq.2))) := by
    intro prefixEqs st row ⟨hsome, hnone⟩
    cases st with
    | none =>
      have hno := hnone.mp rfl
      refine ⟨fun _ _ h ↦ (by cases h), ?_⟩
      simp only [modSystemStep, true_iff]
      rintro ⟨w, hw⟩
      exact hno ⟨w, fun eq heq ↦ hw eq (List.mem_append_left _ heq)⟩
    | some p =>
      rcases p with ⟨w0, G⟩
      obtain ⟨hw0len, hw0bd, hGtri, hGdiag, _, hGsol⟩ := hsome w0 G rfl
      set Gm := listToIntMat k k G
      set c := row.1
      set rhs := row.2
      set cw0 : ℤ := (List.range k).foldl (fun acc j ↦ acc + c.getD j 0 * (w0.getD j 0 : ℤ)) 0
      set target : ℕ := ((rhs - cw0) % (Δ : ℤ)).toNat
      set a : List ℕ := (List.range k).map fun col ↦
        let s : ℤ := (List.range k).foldl (fun acc i ↦
          acc + c.getD i 0 * (G.getD i []).getD col 0) 0
        (s % (Δ : ℤ)).toNat
      set gAll := prefixGcd a Δ k
      have ha_len : a.length = k := by simp [a]
      have hcw0_eq : cw0 = ∑ j : Fin k, c.getD j.val 0 * (w0.getD j.val 0 : ℤ) :=
        foldl_dot_int_eq k fun j ↦ c.getD j 0 * (w0.getD j 0 : ℤ)
      have ha_entry : ∀ col : Fin k,
          (a.getD col.val 0 : ℤ) =
            (∑ i : Fin k, c.getD i.val 0 * Gm i col) % (Δ : ℤ) := by
        intro col
        have hget : a.getD col.val 0 =
            (((List.range k).foldl (fun acc i ↦ acc + c.getD i 0 * (G.getD i []).getD col.val 0)
              0) % (Δ : ℤ)).toNat := by
          simp [a, List.getD_eq_getElem?_getD, col.isLt]
        rw [hget, toNat_emod_cast _ hΔ, foldl_dot_int_eq]
        rfl
      have hrow_equiv : ∀ u : Fin k → ℤ,
          ((Δ : ℤ) ∣
            ((∑ j : Fin k, c.getD j.val 0 * ((w0.getD j.val 0 : ℤ) + (Gm *ᵥ u) j)) - rhs)) ↔
          ((Δ : ℤ) ∣ ((∑ col : Fin k, (a.getD col.val 0 : ℤ) * u col) - (target : ℤ))) := by
        intro u
        have hexp : (∑ j : Fin k, c.getD j.val 0 * ((w0.getD j.val 0 : ℤ) + (Gm *ᵥ u) j)) - rhs =
            (∑ col : Fin k, (∑ i : Fin k, c.getD i.val 0 * Gm i col) * u col) - (rhs - cw0) := by
          rw [hcw0_eq]
          simp only [mul_add, Finset.sum_add_distrib, mulVec, dotProduct, Finset.mul_sum]
          have hswap : (∑ j : Fin k, ∑ col : Fin k, c.getD j.val 0 * (Gm j col * u col)) =
              ∑ col : Fin k, (∑ i : Fin k, c.getD i.val 0 * Gm i col) * u col := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun col _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hswap]; ring
        rw [hexp]
        have hdiff : ((∑ col : Fin k, (∑ i : Fin k, c.getD i.val 0 * Gm i col) * u col) -
            (rhs - cw0)) - ((∑ col : Fin k, (a.getD col.val 0 : ℤ) * u col) - (target : ℤ)) =
            (∑ col : Fin k,
              ((∑ i : Fin k, c.getD i.val 0 * Gm i col) - (a.getD col.val 0 : ℤ)) * u col) +
            ((target : ℤ) - (rhs - cw0)) := by
          simp only [sub_mul, Finset.sum_sub_distrib]; ring
        have hdvd_diff : (Δ : ℤ) ∣
            (((∑ col : Fin k, (∑ i : Fin k, c.getD i.val 0 * Gm i col) * u col) - (rhs - cw0)) -
             ((∑ col : Fin k, (a.getD col.val 0 : ℤ) * u col) - (target : ℤ))) := by
          rw [hdiff]
          refine dvd_add (Finset.dvd_sum fun col _ ↦ dvd_mul_of_dvd_left ?_ _) ?_
          · rw [ha_entry col]
            have h := Int.mul_ediv_add_emod (∑ i : Fin k, c.getD i.val 0 * Gm i col) (Δ : ℤ)
            exact ⟨(∑ i : Fin k, c.getD i.val 0 * Gm i col) / (Δ : ℤ), by linarith⟩
          · exact (int_dvd_sub_of_emod (rhs - cw0) 0 hΔ).1
        constructor
        · intro h
          have := dvd_sub h hdvd_diff
          rwa [sub_sub_cancel] at this
        · intro h
          have := dvd_add hdvd_diff h
          rwa [sub_add_cancel] at this
      have hgAll_dvd_target_iff :
          target % gAll = 0 ↔
            ∃ u : Fin k → ℤ,
              (Δ : ℤ) ∣ ((∑ col : Fin k, (a.getD col.val 0 : ℤ) * u col) - (target : ℤ)) := by
        constructor
        · intro hmod
          have hdvd_nat : gAll ∣ target := Nat.dvd_of_mod_eq_zero hmod
          obtain ⟨_, _, hsum⟩ := backSolveMod_spec a hΔ ha_len.ge hdvd_nat
          refine ⟨fun col ↦ ((backSolveMod a Δ k target).getD col.val 0 : ℤ), ?_⟩
          rw [Nat.ModEq] at hsum
          have hcast : (∑ col : Fin k, (a.getD col.val 0 : ℤ) *
              ((backSolveMod a Δ k target).getD col.val 0 : ℤ)) % (Δ : ℤ) =
              (target : ℤ) % (Δ : ℤ) := by
            have h1 : (∑ col : Fin k, (a.getD col.val 0 : ℤ) *
                ((backSolveMod a Δ k target).getD col.val 0 : ℤ)) =
                ((∑ col : Fin k,
                  a.getD col.val 0 * (backSolveMod a Δ k target).getD col.val 0 : ℕ) : ℤ) := by
              simp
            rw [h1]
            exact_mod_cast hsum
          exact (int_dvd_sub_of_emod _ _ hΔ).2.mpr hcast
        · rintro ⟨u, hu⟩
          have hgAll_dvd_Δ : (gAll : ℤ) ∣ (Δ : ℤ) :=
            Int.ofNat_dvd.mpr (prefixGcd_dvd_left a Δ k)
          have h1 : (gAll : ℤ) ∣ (∑ col : Fin k, (a.getD col.val 0 : ℤ) * u col) - (target : ℤ) :=
            dvd_trans hgAll_dvd_Δ hu
          have h2 : (gAll : ℤ) ∣ ∑ col : Fin k, (a.getD col.val 0 : ℤ) * u col :=
            Finset.dvd_sum fun col _ ↦
              dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (prefixGcd_dvd_entry a Δ k col.val col.isLt
                ha_len.ge)) _
          have h3 : (gAll : ℤ) ∣ (target : ℤ) := by
            have := dvd_sub h2 h1
            rwa [sub_sub_cancel] at this
          exact Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp h3)
      by_cases htest : target % gAll = 0
      · have hcond : (target % gAll == 0) = true := by simp [htest]
        have hdvd_nat : gAll ∣ target := Nat.dvd_of_mod_eq_zero htest
        obtain ⟨hu0_len, _, hu0_sum⟩ := backSolveMod_spec a hΔ ha_len.ge hdvd_nat
        obtain ⟨hWtri, hWdiag, _, hWker⟩ := modKernelMat_spec a hΔ ha_len.ge
        set u0 := backSolveMod a Δ k target
        set W := modKernelMat a Δ k
        set w0' : List ℕ := (List.range k).map fun i ↦
          let shift : ℤ := (List.range k).foldl (fun acc j ↦
            acc + (G.getD i []).getD j 0 * (u0.getD j 0 : ℤ)) 0
          (((w0.getD i 0 : ℤ) + shift) % (Δ : ℤ)).toNat
        set GW := intMatMulList k G W
        set G' := reduceUpperTri k GW
        have hGW_eq : listToIntMat k k GW = Gm * listToIntMat k k W := intMatMulList_toMat k G W
        have hGW_tri : ∀ i j : Fin k, i.val > j.val → listToIntMat k k GW i j = 0 := by
          intro i j hij
          rw [hGW_eq, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          by_cases hit : i.val > t.val
          · rw [hGtri i t hit, zero_mul]
          · rw [hWtri t j (by omega), mul_zero]
        have hGW_diag : ∀ i : Fin k, listToIntMat k k GW i i = Gm i i * listToIntMat k k W i i := by
          intro i
          rw [hGW_eq, Matrix.mul_apply, Finset.sum_eq_single i]
          · intro t _ hti
            by_cases hit : i.val > t.val
            · rw [hGtri i t hit, zero_mul]
            · rw [hWtri t i (by have : t.val ≠ i.val := fun h ↦ hti (Fin.ext h); omega), mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hGW_diag_pos : ∀ i : Fin k, 0 < listToIntMat k k GW i i := fun i ↦ by
          rw [hGW_diag i]; exact mul_pos (hGdiag i).1 (hWdiag i)
        obtain ⟨hG'tri, hG'diag_eq, hG'sup, hG'span⟩ :=
          reduceUpperTri_spec k GW hGW_tri hGW_diag_pos
        have hw0'_vec : ∀ i : Fin k,
            (w0'.getD i.val 0 : ℤ) =
              ((w0.getD i.val 0 : ℤ) +
                (Gm *ᵥ (fun j : Fin k ↦ (u0.getD j.val 0 : ℤ))) i) % (Δ : ℤ) := by
          intro i
          have hget : w0'.getD i.val 0 =
              (((w0.getD i.val 0 : ℤ) + (List.range k).foldl (fun acc j ↦
                acc + (G.getD i.val []).getD j 0 * (u0.getD j 0 : ℤ)) 0) % (Δ : ℤ)).toNat := by
            simp [w0', List.getD_eq_getElem?_getD, i.isLt]
          rw [hget, toNat_emod_cast _ hΔ, foldl_dot_int_eq]
          rfl
        have hsol_iff : ∀ w : Fin k → ℤ,
            (∀ eq ∈ prefixEqs ++ [row],
              (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * w j) - eq.2)) ↔
            ∃ u : Fin k → ℤ, w = (fun j : Fin k ↦ (w0'.getD j.val 0 : ℤ)) +
              listToIntMat k k G' *ᵥ u := by
          -- First characterize solutions via `w0 + Gm * u0 + (Gm * W) * u'`, then reduce `w0`
          -- mod `Δ` and switch `Gm * W` to `G'`.
          have hΔ_mem_span : ∀ v : Fin k → ℤ, (∀ j, (Δ : ℤ) ∣ v j) →
              ∃ u : Fin k → ℤ, v = listToIntMat k k GW *ᵥ u := by
            intro v hv
            have hv_pref : ∀ eq ∈ prefixEqs,
                (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * ((w0.getD j.val 0 : ℤ) + v j)) -
                  eq.2) := by
              intro eq heq
              have hbase := (hGsol (fun j ↦ (w0.getD j.val 0 : ℤ))).mpr ⟨0, by simp⟩ eq heq
              have hsplit :
                  (∑ j : Fin k, eq.1.getD j.val 0 * ((w0.getD j.val 0 : ℤ) + v j)) - eq.2 =
                  ((∑ j : Fin k, eq.1.getD j.val 0 * (w0.getD j.val 0 : ℤ)) - eq.2) +
                    ∑ j : Fin k, eq.1.getD j.val 0 * v j := by
                simp only [mul_add, Finset.sum_add_distrib]; ring
              rw [hsplit]
              exact dvd_add hbase (Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hv j) _)
            obtain ⟨u1, hu1⟩ := (hGsol _).mp hv_pref
            have hv_eq : v = Gm *ᵥ u1 := by
              funext j; have := congrFun hu1 j; dsimp only [Pi.add_apply] at this; linarith
            have hu1_ker : (Δ : ℤ) ∣ ∑ col : Fin k, (a.getD col.val 0 : ℤ) * u1 col := by
              have hrow0 : (Δ : ℤ) ∣ ∑ j : Fin k, c.getD j.val 0 * v j :=
                Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hv j) _
              rw [hv_eq] at hrow0
              have hswap : (∑ j : Fin k, c.getD j.val 0 * (Gm *ᵥ u1) j) =
                  ∑ col : Fin k, (∑ i : Fin k, c.getD i.val 0 * Gm i col) * u1 col := by
                simp only [mulVec, dotProduct, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun col _ ↦ ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
              rw [hswap] at hrow0
              have hdiff : (Δ : ℤ) ∣
                  ((∑ col : Fin k, (∑ i : Fin k, c.getD i.val 0 * Gm i col) * u1 col) -
                   (∑ col : Fin k, (a.getD col.val 0 : ℤ) * u1 col)) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.dvd_sum fun col _ ↦ ?_
                rw [← sub_mul, ha_entry col]
                refine dvd_mul_of_dvd_left ?_ _
                have h := Int.mul_ediv_add_emod (∑ i : Fin k, c.getD i.val 0 * Gm i col) (Δ : ℤ)
                exact ⟨(∑ i : Fin k, c.getD i.val 0 * Gm i col) / (Δ : ℤ), by linarith⟩
              have := dvd_sub hrow0 hdiff
              rwa [sub_sub_cancel] at this
            obtain ⟨u2, hu2⟩ := (hWker u1).mp hu1_ker
            refine ⟨u2, ?_⟩
            rw [hv_eq, hu2, hGW_eq, mulVec_mulVec]
          have hshift_mod : ∃ uShift : Fin k → ℤ,
              ((fun j : Fin k ↦ (w0.getD j.val 0 : ℤ)) +
                Gm *ᵥ (fun j : Fin k ↦ (u0.getD j.val 0 : ℤ))) -
              (fun j : Fin k ↦ (w0'.getD j.val 0 : ℤ)) = listToIntMat k k GW *ᵥ uShift := by
            refine hΔ_mem_span _ fun j ↦ ?_
            dsimp only [Pi.sub_apply, Pi.add_apply]
            rw [hw0'_vec j]
            have h := Int.mul_ediv_add_emod ((w0.getD j.val 0 : ℤ) +
              (Gm *ᵥ (fun t : Fin k ↦ (u0.getD t.val 0 : ℤ))) j) (Δ : ℤ)
            exact ⟨((w0.getD j.val 0 : ℤ) +
              (Gm *ᵥ (fun t : Fin k ↦ (u0.getD t.val 0 : ℤ))) j) / (Δ : ℤ), by linarith⟩
          obtain ⟨uShift, huShift⟩ := hshift_mod
          have hu0_sol : (Δ : ℤ) ∣
              ((∑ col : Fin k, (a.getD col.val 0 : ℤ) * (u0.getD col.val 0 : ℤ)) -
                (target : ℤ)) := by
            rw [Nat.ModEq] at hu0_sum
            have hcast :
                (∑ col : Fin k, (a.getD col.val 0 : ℤ) * (u0.getD col.val 0 : ℤ)) % (Δ : ℤ) =
                (target : ℤ) % (Δ : ℤ) := by
              have h1 : (∑ col : Fin k, (a.getD col.val 0 : ℤ) * (u0.getD col.val 0 : ℤ)) =
                  ((∑ col : Fin k, a.getD col.val 0 * u0.getD col.val 0 : ℕ) : ℤ) := by simp
              rw [h1]; exact_mod_cast hu0_sum
            exact (int_dvd_sub_of_emod _ _ hΔ).2.mpr hcast
          intro w
          constructor
          · intro hw
            have hw_pref : ∀ eq ∈ prefixEqs,
                (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * w j) - eq.2) :=
              fun eq heq ↦ hw eq (List.mem_append_left _ heq)
            have hw_row := hw row (by simp)
            obtain ⟨u, hu⟩ := (hGsol w).mp hw_pref
            have hu_mod := (hrow_equiv u).mp (by simpa [hu, c, rhs] using hw_row)
            have hdiff_ker : (Δ : ℤ) ∣
                ∑ col : Fin k, (a.getD col.val 0 : ℤ) * (u col - (u0.getD col.val 0 : ℤ)) := by
              have h1 : (∑ col : Fin k, (a.getD col.val 0 : ℤ) *
                  (u col - (u0.getD col.val 0 : ℤ))) =
                  ((∑ col : Fin k, (a.getD col.val 0 : ℤ) * u col) - (target : ℤ)) -
                  ((∑ col : Fin k, (a.getD col.val 0 : ℤ) * (u0.getD col.val 0 : ℤ)) -
                    (target : ℤ)) := by
                simp only [mul_sub, Finset.sum_sub_distrib]; ring
              rw [h1]; exact dvd_sub hu_mod hu0_sol
            obtain ⟨u2, hu2⟩ := (hWker _).mp hdiff_ker
            have hw_gw : w - (fun j : Fin k ↦ (w0'.getD j.val 0 : ℤ)) =
                listToIntMat k k GW *ᵥ (uShift + u2) := by
              rw [mulVec_add, ← huShift, hGW_eq, ← mulVec_mulVec, ← hu2, hu]
              funext j
              have hmul : (Gm *ᵥ (fun col ↦ u col - (u0.getD col.val 0 : ℤ))) j =
                  (Gm *ᵥ u) j - (Gm *ᵥ (fun col ↦ (u0.getD col.val 0 : ℤ))) j :=
                congrFun (mulVec_sub Gm u (fun col ↦ (u0.getD col.val 0 : ℤ))) j
              simp only [Pi.sub_apply, Pi.add_apply, hmul]; ring
            obtain ⟨u3, hu3⟩ := (hG'span _).mp ⟨uShift + u2, hw_gw⟩
            refine ⟨u3, ?_⟩
            funext j
            have := congrFun hu3 j
            simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; linarith
          · rintro ⟨u3, rfl⟩
            obtain ⟨u2, hu2⟩ := (hG'span _).mpr ⟨u3, rfl⟩
            have hw_eq : (fun j : Fin k ↦ (w0'.getD j.val 0 : ℤ)) + listToIntMat k k G' *ᵥ u3 =
                (fun j : Fin k ↦ (w0.getD j.val 0 : ℤ)) +
                  Gm *ᵥ ((fun col : Fin k ↦ (u0.getD col.val 0 : ℤ)) +
                    listToIntMat k k W *ᵥ (u2 - uShift)) := by
              dsimp only [G']
              rw [hu2, mulVec_add, mulVec_mulVec, ← hGW_eq, mulVec_sub, ← huShift]
              funext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
            rw [hw_eq]
            intro eq heq
            rcases List.mem_append.mp heq with h1 | h2
            · exact (hGsol _).mpr ⟨_, rfl⟩ eq h1
            · simp only [List.mem_singleton] at h2; subst h2
              apply (hrow_equiv _).mpr
              dsimp only [Pi.add_apply]
              have hsplit : (∑ col : Fin k, (a.getD col.val 0 : ℤ) *
                  ((u0.getD col.val 0 : ℤ) + (listToIntMat k k W *ᵥ (u2 - uShift)) col)) -
                    (target : ℤ) =
                  ((∑ col : Fin k, (a.getD col.val 0 : ℤ) * (u0.getD col.val 0 : ℤ)) -
                    (target : ℤ)) +
                    ∑ col : Fin k,
                      (a.getD col.val 0 : ℤ) * (listToIntMat k k W *ᵥ (u2 - uShift)) col := by
                simp only [mul_add, Finset.sum_add_distrib]; ring
              rw [hsplit]
              exact dvd_add hu0_sol ((hWker _).mpr ⟨u2 - uShift, rfl⟩)
        have hG'diag_dvd : ∀ i : Fin k, listToIntMat k k G' i i ∣ (Δ : ℤ) := by
          intro i
          have hbase := (hsol_iff (fun j ↦ (w0'.getD j.val 0 : ℤ))).mpr ⟨0, by simp⟩
          have hshift : ∀ eq ∈ prefixEqs ++ [row],
              (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 *
                ((w0'.getD j.val 0 : ℤ) + Pi.single (M := fun _ : Fin k ↦ ℤ) i (Δ : ℤ) j)) -
                  eq.2) := by
            intro eq heq
            have h1 : (∑ j : Fin k, eq.1.getD j.val 0 *
                ((w0'.getD j.val 0 : ℤ) + Pi.single (M := fun _ : Fin k ↦ ℤ) i (Δ : ℤ) j)) - eq.2 =
                ((∑ j : Fin k, eq.1.getD j.val 0 * (w0'.getD j.val 0 : ℤ)) - eq.2) +
                  eq.1.getD i.val 0 * (Δ : ℤ) := by
              simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.single_apply]
              ring
            rw [h1]; exact dvd_add (hbase eq heq) (dvd_mul_left _ _)
          obtain ⟨u, hu⟩ := (hsol_iff _).mp hshift
          have hGu : listToIntMat k k G' *ᵥ u = Pi.single i (Δ : ℤ) := by
            funext j; have := congrFun hu j; simp only [Pi.add_apply] at this; linarith
          -- Since `G'` is upper-triangular with positive diagonal, `u t = 0` for `t > i`,
          -- so `(G' *ᵥ u) i = G' i i * u i = Δ`.
          have hu_zero : ∀ t : Fin k, i.val < t.val → u t = 0 := by
            intro t
            suffices ∀ d : ℕ, ∀ s : Fin k, k - s.val ≤ d → i.val < s.val → u s = 0 from
              this k t (by omega)
            intro d
            induction d with
            | zero => intro s hs; omega
            | succ d ih =>
              intro s hs his
              have hrow_s := congrFun hGu s
              have hne : s ≠ i := fun h ↦ by subst h; omega
              rw [Pi.single_eq_of_ne hne] at hrow_s
              have hsum_eq : (listToIntMat k k G' *ᵥ u) s = listToIntMat k k G' s s * u s := by
                simp only [mulVec, dotProduct]
                rw [Finset.sum_eq_single s]
                · intro r _ hrs
                  by_cases hsr : s.val > r.val
                  · rw [hG'tri s r hsr, zero_mul]
                  · have hlt : s.val < r.val := by
                      have : r.val ≠ s.val := fun h ↦ hrs (Fin.ext h); omega
                    rw [ih r (by omega) (by omega), mul_zero]
                · intro h; exact absurd (Finset.mem_univ s) h
              rw [hsum_eq] at hrow_s
              have hpos : listToIntMat k k G' s s ≠ 0 := (hG'diag_eq s ▸ hGW_diag_pos s).ne'
              exact (mul_eq_zero.mp hrow_s).resolve_left hpos
          have hrow_i := congrFun hGu i
          rw [Pi.single_eq_same] at hrow_i
          have hsum_i : (listToIntMat k k G' *ᵥ u) i = listToIntMat k k G' i i * u i := by
            simp only [mulVec, dotProduct]
            rw [Finset.sum_eq_single i]
            · intro r _ hri
              by_cases hir : i.val > r.val
              · rw [hG'tri i r hir, zero_mul]
              · rw [hu_zero r (by have : r.val ≠ i.val := fun h ↦ hri (Fin.ext h); omega), mul_zero]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hsum_i] at hrow_i
          exact ⟨u i, hrow_i.symm⟩
        have hG'bd : ∀ i j : Fin k,
            0 ≤ listToIntMat k k G' i j ∧ listToIntMat k k G' i j ≤ (Δ : ℤ) := by
          intro i j
          have hd_le : listToIntMat k k G' i i ≤ (Δ : ℤ) :=
            Int.le_of_dvd (by exact_mod_cast hΔ) (hG'diag_dvd i)
          rcases lt_trichotomy i.val j.val with hij | hij | hij
          · obtain ⟨h0, hlt⟩ := hG'sup i j hij
            exact ⟨h0, le_trans hlt.le hd_le⟩
          · have hfin : i = j := Fin.ext hij
            subst hfin
            exact ⟨(hG'diag_eq i ▸ hGW_diag_pos i).le, hd_le⟩
          · rw [hG'tri i j hij]
            exact ⟨le_rfl, Int.natCast_nonneg Δ⟩
        have hst_eq : modSystemStep Δ k (some (w0, G)) row = some (w0', G') := by
          unfold modSystemStep
          dsimp only
          change (if target % gAll == 0 then _ else none) = _
          rw [hcond]; rfl
        rw [hst_eq]
        refine ⟨fun w1 G1 h1 ↦ ?_, ?_⟩
        · cases h1
          refine ⟨by simp [w0'], ?_, hG'tri,
            fun i ↦ ⟨hG'diag_eq i ▸ hGW_diag_pos i, hG'diag_dvd i⟩, hG'bd, hsol_iff⟩
          intro x hx
          simp only [w0', List.mem_map, List.mem_range] at hx
          obtain ⟨i, _, rfl⟩ := hx
          have hlt := Int.emod_lt_of_pos ((w0.getD i 0 : ℤ) + (List.range k).foldl
            (fun acc j ↦ acc + (G.getD i []).getD j 0 * (u0.getD j 0 : ℤ)) 0)
            (by exact_mod_cast hΔ : (0 : ℤ) < Δ)
          exact_mod_cast (toNat_emod_cast _ hΔ).symm ▸ hlt
        · simp only [reduceCtorEq, false_iff, not_not]
          exact ⟨fun j ↦ (w0'.getD j.val 0 : ℤ), (hsol_iff _).mpr ⟨0, by simp⟩⟩
      · have hcond : (target % gAll == 0) = false := by simp [htest]
        have hst_eq : modSystemStep Δ k (some (w0, G)) row = none := by
          unfold modSystemStep
          dsimp only
          change (if target % gAll == 0 then _ else none) = none
          rw [hcond]; rfl
        rw [hst_eq]
        refine ⟨fun _ _ h ↦ (by cases h), ?_⟩
        simp only [true_iff]
        rintro ⟨w, hw⟩
        obtain ⟨u, hu⟩ := (hGsol w).mp (fun eq heq ↦ hw eq (List.mem_append_left _ heq))
        have hu_mod := (hrow_equiv u).mp (by simpa [hu, c, rhs] using hw row (by simp))
        exact htest (hgAll_dvd_target_iff.mpr ⟨u, hu_mod⟩)
  -- Induction over `eqs` using `hstep`.
  have hbase :
      (∀ w0 G, (some (List.replicate k 0, intIdMatList k) : ModSystemState) = some (w0, G) →
        w0.length = k ∧ (∀ x ∈ w0, x < Δ) ∧
        (∀ i j : Fin k, i.val > j.val → listToIntMat k k G i j = 0) ∧
        (∀ i : Fin k, 0 < listToIntMat k k G i i ∧ listToIntMat k k G i i ∣ (Δ : ℤ)) ∧
        (∀ i j : Fin k, 0 ≤ listToIntMat k k G i j ∧ listToIntMat k k G i j ≤ (Δ : ℤ)) ∧
        (∀ w : Fin k → ℤ,
          (∀ eq ∈ ([] : List (List ℤ × ℤ)),
            (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * w j) - eq.2)) ↔
          ∃ u : Fin k → ℤ, w = (fun j ↦ (w0.getD j.val 0 : ℤ)) + listToIntMat k k G *ᵥ u)) ∧
      ((some (List.replicate k 0, intIdMatList k) : ModSystemState) = none ↔
        ¬ ∃ w : Fin k → ℤ, ∀ eq ∈ ([] : List (List ℤ × ℤ)),
          (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * w j) - eq.2)) := by
    have hId : listToIntMat k k (intIdMatList k) = (1 : Matrix (Fin k) (Fin k) ℤ) := by
      ext i j
      rw [Matrix.one_apply]
      change ((intIdMatList k).getD i.val []).getD j.val 0 = _
      unfold intIdMatList
      rw [getD_map_range_ah _ _ _ [] i.isLt, getD_map_range_ah _ _ _ 0 j.isLt]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); simp [hij, hne]
    refine ⟨fun w0 G h ↦ ?_, by simp⟩
    cases h
    rw [hId]
    refine ⟨by simp, fun x hx ↦ by simp only [List.mem_replicate] at hx; omega,
      fun i j hij ↦ by rw [Matrix.one_apply_ne (fun h ↦ by subst h; omega)],
      fun i ↦ ⟨by simp, by simp⟩,
      fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simp; omega
        · rw [Matrix.one_apply_ne hij]; exact ⟨le_rfl, Int.natCast_nonneg Δ⟩,
      fun w ↦ ?_⟩
    simp only [List.not_mem_nil, false_implies, implies_true, true_iff]
    refine ⟨w, ?_⟩
    funext j
    simp [List.getD_eq_getElem?_getD]
  suffices ∀ (l acc : List (List ℤ × ℤ)) (st : ModSystemState),
      ((∀ w0 G, st = some (w0, G) →
        w0.length = k ∧ (∀ x ∈ w0, x < Δ) ∧
        (∀ i j : Fin k, i.val > j.val → listToIntMat k k G i j = 0) ∧
        (∀ i : Fin k, 0 < listToIntMat k k G i i ∧ listToIntMat k k G i i ∣ (Δ : ℤ)) ∧
        (∀ i j : Fin k, 0 ≤ listToIntMat k k G i j ∧ listToIntMat k k G i j ≤ (Δ : ℤ)) ∧
        (∀ w : Fin k → ℤ,
          (∀ eq ∈ acc, (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * w j) - eq.2)) ↔
          ∃ u : Fin k → ℤ, w = (fun j ↦ (w0.getD j.val 0 : ℤ)) + listToIntMat k k G *ᵥ u)) ∧
       (st = none ↔
        ¬ ∃ w : Fin k → ℤ, ∀ eq ∈ acc,
          (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * w j) - eq.2))) →
      let st' := l.foldl (modSystemStep Δ k) st
      (∀ w0 G, st' = some (w0, G) →
        w0.length = k ∧ (∀ x ∈ w0, x < Δ) ∧
        (∀ i j : Fin k, i.val > j.val → listToIntMat k k G i j = 0) ∧
        (∀ i : Fin k, 0 < listToIntMat k k G i i ∧ listToIntMat k k G i i ∣ (Δ : ℤ)) ∧
        (∀ i j : Fin k, 0 ≤ listToIntMat k k G i j ∧ listToIntMat k k G i j ≤ (Δ : ℤ)) ∧
        (∀ w : Fin k → ℤ,
          (∀ eq ∈ acc ++ l, (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * w j) - eq.2)) ↔
          ∃ u : Fin k → ℤ, w = (fun j ↦ (w0.getD j.val 0 : ℤ)) + listToIntMat k k G *ᵥ u)) ∧
      (st' = none ↔
        ¬ ∃ w : Fin k → ℤ, ∀ eq ∈ acc ++ l,
          (Δ : ℤ) ∣ ((∑ j : Fin k, eq.1.getD j.val 0 * w j) - eq.2)) from
    this eqs [] _ hbase
  intro l
  induction l with
  | nil => intro acc st h; simpa using h
  | cons hd tl ih =>
    intro acc st h
    have h1 := ih (acc ++ [hd]) (modSystemStep Δ k st hd) (hstep acc st hd h)
    simpa [List.append_assoc] using h1

end ModularCongruenceSolver

end Papers.arxiv_2409_03681
