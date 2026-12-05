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

public import Papers.arxiv_2409_03681.IntAffineHull
public import Papers.arxiv_2409_03681.EllipsoidLPPoly
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import CslibFrontier.Tactic.OptionMatch
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Modular Congruence Solver

Certifies multi-tape Turing machine polynomial-time computability (`ComputableInPolyTime`) for
the iterative modular congruence solver `solveModSystemSafe` (`solveModSystemSafe_poly`), which
agrees identically with `solveModSystem` for every positive modulus `0 < Δ`
(`solveModSystemSafe_eq`).

## Main definitions

* `Papers.arxiv_2409_03681.isPosUpperTri`
* `Papers.arxiv_2409_03681.reduceUpperTriSafe`
* `Papers.arxiv_2409_03681.modSystemStepSafe`
* `Papers.arxiv_2409_03681.solveModSystemSafe`

## Main results

* `Papers.arxiv_2409_03681.solveModSystemSafe_eq`
* `Papers.arxiv_2409_03681.solveModSystemSafe_poly`
-/

public section

namespace Papers.arxiv_2409_03681

open Matrix Turing.MultiTapeTM ComputableInPolyTime Cslib.LinearAlgebra
open scoped BigOperators IntTable RatTable RationalElimResult LinearSystemInput LinearSolveResult

private lemma getD_map_range_ahr {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Encoding and polynomial-time helpers -/

section Helpers

private lemma length_encNat_eq (n : ℕ) : (encNat n).length = n.size := by
  have h := length_encIntBin (n : ℤ)
  rw [encIntBin_natCast, List.length_cons, Int.natAbs_natCast] at h
  rw [encNat_apply]; omega

private lemma nat_size_le_of_lt_encNat {n L : ℕ} (h : (encNat n).length ≤ L) :
    n.size ≤ L := by
  simpa only [length_encNat_eq] using h

private lemma int_size_le_of_encIntBin {z : ℤ} {L : ℕ} (h : (encIntBin z).length ≤ L) :
    z.natAbs.size ≤ L := by
  rw [length_encIntBin] at h; omega

private lemma mat_entry_size_le {M : List (List ℤ)} {L : ℕ}
    (hM : (encList (encList encIntBin) M).length ≤ L) (i j : ℕ) :
    ((M.getD i []).getD j 0).natAbs.size ≤ L := by
  by_cases hi : i < M.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hrow : (encList encIntBin M[i]).length ≤ L :=
      (length_le_encList_of_mem _ (List.getElem_mem hi)).trans hM
    by_cases hj : j < M[i].length
    · rw [List.getD_eq_getElem _ _ hj]
      have hz : (encIntBin M[i][j]).length ≤ L :=
        (length_le_encList_of_mem _ (List.getElem_mem hj)).trans hrow
      exact int_size_le_of_encIntBin hz
    · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; simp
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; simp

private lemma replicate_const_poly {α γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) (c : α) :
    ComputableInPolyTime (fun x ↦ List.replicate (n x) c) encIn (encList encA) := by
  have heq : (fun x ↦ List.replicate (n x) c) = fun x ↦ (List.range (n x)).map (fun _ ↦ c) := by
    funext x; simp [List.map_const']
  rw [heq]
  exact mapWithInput (unary_range' hn) (const c)

private lemma encIntMat_length_le {k S : ℕ} {M : List (List ℤ)}
    (hlen : M.length = k) (hrow : ∀ r ∈ M, r.length = k)
    (hsz : ∀ i < k, ∀ j < k, ((M.getD i []).getD j 0).natAbs.size ≤ S) :
    (encList (encList encIntBin) M).length ≤ k * (2 * (k * (2 * (S + 1) + 1)) + 1) := by
  refine (length_encList_le (encList encIntBin) M (b := k * (2 * (S + 1) + 1)) ?_).trans
    (by rw [hlen])
  intro row hr
  obtain ⟨ri, hri, rfl⟩ := List.getElem_of_mem hr
  have hri' : ri < k := hlen ▸ hri
  have hrl : M[ri].length = k := hrow _ (List.getElem_mem hri)
  refine (length_encList_le encIntBin M[ri] (b := S + 1) ?_).trans (by rw [hrl])
  intro z hz
  obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hz
  have hci' : ci < k := hrl ▸ hci
  have hent : (M.getD ri []).getD ci 0 = M[ri][ci] := by
    rw [List.getD_eq_getElem _ _ hri, List.getD_eq_getElem _ _ hci]
  rw [length_encIntBin, ← hent]
  exact Nat.add_le_add_right (hsz ri hri' ci hci') 1

end Helpers

/-! ### Polynomial-time modular congruence solver -/

section ModSystemPoly

/-- Checks whether a `k × k` integer matrix (stored row-major) is upper-triangular with strictly
positive diagonal. -/
@[expose] def isPosUpperTri (k : ℕ) (H : List (List ℤ)) : Bool :=
  (List.range k).all fun i ↦
    decide (0 < (H.getD i []).getD i 0) &&
    (List.range i).all fun j ↦ decide ((H.getD i []).getD j 0 = 0)

/-- Totalized column reduction that applies `reduceUpperTri` when `H` is upper-triangular with
positive diagonal and returns `H` unchanged otherwise. -/
@[expose] def reduceUpperTriSafe (k : ℕ) (H : List (List ℤ)) : List (List ℤ) :=
  if isPosUpperTri k H then reduceUpperTri k H else H

/-- Totalized modular congruence step safe for all `Δ : ℕ` and arbitrary input states. -/
@[expose] def modSystemStepSafe (Δ k : ℕ) (st : ModSystemState) (rowRhs : List ℤ × ℤ) :
    ModSystemState :=
  if Δ == 0 then none
  else
    match st with
    | none => none
    | some (w0, G) =>
      let c := rowRhs.1
      let rhs := rowRhs.2
      let cw0 : ℤ := (List.range k).foldl (fun acc j ↦ acc + c.getD j 0 * (w0.getD j 0 : ℤ)) 0
      let target : ℕ := ((rhs - cw0) % (Δ : ℤ)).toNat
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
        let G' := reduceUpperTriSafe k (intMatMulList k G W)
        some (w0', G')
      else none

/-- Totalized modular congruence system solver agreeing with `solveModSystem` for all `0 < Δ`. -/
@[expose] def solveModSystemSafe (Δ k : ℕ) (eqs : List (List ℤ × ℤ)) : ModSystemState :=
  if Δ == 0 then none
  else eqs.foldl (modSystemStepSafe Δ k) (some (List.replicate k 0, intIdMatList k))

private lemma isPosUpperTri_iff (k : ℕ) (H : List (List ℤ)) :
    isPosUpperTri k H = true ↔
      (∀ i : Fin k, 0 < listToIntMat k k H i i) ∧
      (∀ i j : Fin k, i.val > j.val → listToIntMat k k H i j = 0) := by
  unfold isPosUpperTri
  simp only [listToIntMat_apply, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun i ↦ (h i.val i.isLt).1, fun i j hij ↦ (h i.val i.isLt).2 j.val hij⟩
  · rintro ⟨h1, h2⟩ i hi
    exact ⟨h1 ⟨i, hi⟩, fun j hj ↦ h2 ⟨i, hi⟩ ⟨j, by omega⟩ hj⟩

private lemma intMatMulList_posUpperTri (k : ℕ) (A B : List (List ℤ))
    (hAdiag : ∀ i : Fin k, 0 < listToIntMat k k A i i)
    (hAtri : ∀ i j : Fin k, i.val > j.val → listToIntMat k k A i j = 0)
    (hBdiag : ∀ i : Fin k, 0 < listToIntMat k k B i i)
    (hBtri : ∀ i j : Fin k, i.val > j.val → listToIntMat k k B i j = 0) :
    (∀ i : Fin k, 0 < listToIntMat k k (intMatMulList k A B) i i) ∧
    (∀ i j : Fin k, i.val > j.val → listToIntMat k k (intMatMulList k A B) i j = 0) := by
  have hmul : ∀ i j : Fin k,
      listToIntMat k k (intMatMulList k A B) i j =
        ∑ t : Fin k, listToIntMat k k A i t * listToIntMat k k B t j := fun i j ↦ by
    rw [intMatMulList_toMat, Matrix.mul_apply]
  constructor
  · intro i
    rw [hmul i i, Finset.sum_eq_single i]
    · exact mul_pos (hAdiag i) (hBdiag i)
    · intro t _ hti
      by_cases hit : i.val > t.val
      · rw [hAtri i t hit, zero_mul]
      · rw [hBtri t i (by have : t.val ≠ i.val := fun h ↦ hti (Fin.ext h); omega), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro i j hij
    rw [hmul i j]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hit : i.val > t.val
    · rw [hAtri i t hit, zero_mul]
    · rw [hBtri t j (by omega), mul_zero]

/-- For every positive modulus `0 < Δ`, `solveModSystemSafe` coincides identically with
`solveModSystem`. -/
theorem solveModSystemSafe_eq {Δ k : ℕ} (hΔ : 0 < Δ) (eqs : List (List ℤ × ℤ)) :
    solveModSystemSafe Δ k eqs = solveModSystem Δ k eqs := by
  unfold solveModSystemSafe
  rw [solveModSystem_eq_fold]
  have hne : (Δ == 0) = false := by simp [hΔ.ne']
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  suffices ∀ (l acc : List (List ℤ × ℤ)),
      l.foldl (modSystemStepSafe Δ k) (solveModSystem Δ k acc) =
        l.foldl (modSystemStep Δ k) (solveModSystem Δ k acc) by
    simpa [solveModSystem_nil] using this eqs []
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons row rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have hstep_eq : modSystemStepSafe Δ k (solveModSystem Δ k acc) row =
        modSystemStep Δ k (solveModSystem Δ k acc) row := by
      unfold modSystemStepSafe
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rcases hst : solveModSystem Δ k acc with _ | ⟨w0, G⟩
      · rw [modSystemStep_none]
      · rw [modSystemStep_some]
        dsimp only
        obtain ⟨_, _, hGtri, hGdiag, _, _⟩ := (solveModSystem_spec hΔ acc).1 w0 G hst
        set a : List ℕ := (List.range k).map fun col ↦
          let s : ℤ := (List.range k).foldl (fun acc i ↦
            acc + row.1.getD i 0 * (G.getD i []).getD col 0) 0
          (s % (Δ : ℤ)).toNat
        obtain ⟨hWdiag, hWtri⟩ := modKernelMat_posUpperTri a hΔ
        obtain ⟨hGWdiag, hGWtri⟩ := intMatMulList_posUpperTri k G (modKernelMat a Δ k)
          (fun i ↦ (hGdiag i).1) hGtri hWdiag hWtri
        have hisPos : isPosUpperTri k (intMatMulList k G (modKernelMat a Δ k)) = true :=
          (isPosUpperTri_iff k _).mpr ⟨hGWdiag, hGWtri⟩
        split_ifs <;> simp [reduceUpperTriSafe, hisPos]
    have hacc_next : modSystemStep Δ k (solveModSystem Δ k acc) row =
        solveModSystem Δ k (acc ++ [row]) :=
      (solveModSystem_append_singleton Δ k acc row).symm
    rw [hstep_eq, hacc_next]
    exact ih (acc ++ [row])

/-- Structured input encoding for `solveModSystemSafe`: binary `Δ`, unary `k`, and list of
congruences. -/
abbrev modSystemInputEnc : (ℕ × ℕ × List (List ℤ × ℤ)) ↪ List Bool :=
  encPair encNat (encPair encUnary (encList (encPair (encList encIntBin) encIntBin)))

/-- Structured state/output encoding for `ModSystemState`. -/
abbrev modSystemStateEnc : ModSystemState ↪ List Bool :=
  encOption (encPair (encList encNat) (encList (encList encIntBin)))

private lemma prefixGcd_poly :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ prefixGcd p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) encUnary) encNat := by
  let encIn := encPair (encPair (encList encNat) encNat) encUnary
  have hlist : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1.take p.2)
      encIn (encList encNat) :=
    listTakeWithInput (fst _ _).fst' (snd _ _)
  have hinit : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ p.1.2) encIn encNat :=
    (fst _ _).snd'
  have hstep : ComputableInPolyTime (fun q : ℕ × ℕ ↦ Nat.gcd q.1 q.2)
      (encPair encNat encNat) encNat :=
    binary_gcd' (fst _ _) (snd _ _)
  let inv : ((List ℕ × ℕ) × ℕ) → List ℕ → ℕ → Prop := fun p _ acc ↦
    acc.size ≤ (encIn p).length
  refine (foldl_spec hlist hinit hstep inv ?_ ?_ (size := fun p ↦ (encIn p).length) .self ?_).1
  · intro p
    have h1 := (length_le_encPair_right (encList encNat) encNat p.1).trans
      (length_le_encPair_left (encPair (encList encNat) encNat) encUnary p)
    exact nat_size_le_of_lt_encNat h1
  · intro p consumed acc x hpref hacc
    have hxmem : x ∈ p.1.1 := List.mem_of_mem_take (hpref.subset (by simp))
    have hxlen : x.size ≤ (encIn p).length :=
      nat_size_le_of_lt_encNat ((length_le_encList_of_mem encNat hxmem).trans
        ((length_le_encPair_left (encList encNat) encNat p.1).trans
          (length_le_encPair_left (encPair (encList encNat) encNat) encUnary p)))
    by_cases ha : acc = 0
    · simpa [ha] using hxlen
    · exact le_trans (Nat.size_le_size (Nat.gcd_le_left x (Nat.pos_of_ne_zero ha))) hacc
  · intro p _ acc _ hacc; simpa only [length_encNat_eq] using hacc

private lemma backSolveStep_poly :
    ComputableInPolyTime
      (fun p : ((((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ) ↦
        backSolveStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encList encNat) encNat) encUnary)
        (encPair encNat (encList encNat))) encUnary)
      (encPair encNat (encList encNat)) := by
  let encP := encPair (encPair (encList encNat) encNat) encUnary
  let encS := encPair encNat (encList encNat)
  let encIn := encPair (encPair encP encS) encUnary
  have hA : ComputableInPolyTime (fun p : (((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦ p.1.1.1.1)
      encIn (encList encNat) := (((fst _ _).fst').fst').fst'
  have hΔ : ComputableInPolyTime (fun p : (((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦ p.1.1.1.2)
      encIn encNat := (((fst _ _).fst').fst').snd'
  have hk : ComputableInPolyTime (fun p : (((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦ p.1.1.2)
      encIn encUnary := ((fst _ _).fst').snd'
  have hrem : ComputableInPolyTime (fun p : (((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦ p.1.2.1)
      encIn encNat := ((fst _ _).snd').fst'
  have hvs : ComputableInPolyTime (fun p : (((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦ p.1.2.2)
      encIn (encList encNat) := ((fst _ _).snd').snd'
  have hr : ComputableInPolyTime (fun p : (((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦ p.2)
      encIn encUnary := snd _ _
  have hj : ComputableInPolyTime (fun p : (((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      p.1.1.2 - 1 - p.2) encIn encUnary :=
    unary_sub' (unary_sub' hk (const 1)) hr
  have hgPrev : ComputableInPolyTime (fun p : (((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      prefixGcd p.1.1.1.1 p.1.1.1.2 (p.1.1.2 - 1 - p.2)) encIn encNat :=
    prefixGcd_poly.comp ((hA.prod hΔ).prod hj)
  have haj : ComputableInPolyTime (fun p : (((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      p.1.1.1.1.getD (p.1.1.2 - 1 - p.2) 0) encIn encNat :=
    listGetDWithInput hA hj (0 : ℕ)
  have hgCur : ComputableInPolyTime (fun p : (((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      Nat.gcd (prefixGcd p.1.1.1.1 p.1.1.1.2 (p.1.1.2 - 1 - p.2))
        (p.1.1.1.1.getD (p.1.1.2 - 1 - p.2) 0)) encIn encNat :=
    binary_gcd' hgPrev haj
  have ht : ComputableInPolyTime (fun p : (((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      BinaryGcd.modInv (p.1.1.1.1.getD (p.1.1.2 - 1 - p.2) 0)
        (prefixGcd p.1.1.1.1 p.1.1.1.2 (p.1.1.2 - 1 - p.2))) encIn encNat :=
    binary_modInv' haj hgPrev
  have hvj : ComputableInPolyTime (fun p : (((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      ((p.1.2.1 / Nat.gcd (prefixGcd p.1.1.1.1 p.1.1.1.2 (p.1.1.2 - 1 - p.2))
        (p.1.1.1.1.getD (p.1.1.2 - 1 - p.2) 0)) *
        BinaryGcd.modInv (p.1.1.1.1.getD (p.1.1.2 - 1 - p.2) 0)
          (prefixGcd p.1.1.1.1 p.1.1.1.2 (p.1.1.2 - 1 - p.2))) % p.1.1.1.2) encIn encNat :=
    binary_mod' (binary_mul' (binary_div' hrem hgCur) ht) hΔ
  have hrem' : ComputableInPolyTime (fun p : (((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      (p.1.2.1 + p.1.1.1.2 -
        (p.1.1.1.1.getD (p.1.1.2 - 1 - p.2) 0 *
          (((p.1.2.1 / Nat.gcd (prefixGcd p.1.1.1.1 p.1.1.1.2 (p.1.1.2 - 1 - p.2))
            (p.1.1.1.1.getD (p.1.1.2 - 1 - p.2) 0)) *
            BinaryGcd.modInv (p.1.1.1.1.getD (p.1.1.2 - 1 - p.2) 0)
              (prefixGcd p.1.1.1.1 p.1.1.1.2 (p.1.1.2 - 1 - p.2))) % p.1.1.1.2)) %
        p.1.1.1.2) % p.1.1.1.2) encIn encNat :=
    binary_mod' (binary_sub' (binary_add' hrem hΔ) (binary_mod' (binary_mul' haj hvj) hΔ)) hΔ
  exact hrem'.prod (hvj.cons' hvs)

private lemma backSolveMod_poly :
    ComputableInPolyTime (fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦ backSolveMod p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encNat) encNat) encUnary) encNat) (encList encNat) := by
  let encP := encPair (encPair (encList encNat) encNat) encUnary
  let encIn := encPair encP encNat
  let encS := encPair encNat (encList encNat)
  have hpar : ComputableInPolyTime (fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦ p.1) encIn encP := fst _ _
  have hlist : ComputableInPolyTime (fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦ List.range p.1.2)
      encIn (encList encUnary) := unary_range' ((fst _ _).snd')
  have hinit : ComputableInPolyTime
      (fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦ (p.2 % p.1.1.2, ([] : List ℕ)))
      encIn encS := (binary_mod' (snd _ _) ((fst _ _).fst').snd').prod (const [])
  let inv : (((List ℕ × ℕ) × ℕ) × ℕ) → List ℕ → (ℕ × List ℕ) → Prop := fun p consumed st ↦
    let L := (encIn p).length
    st.1.size ≤ L ∧ st.2.length = consumed.length ∧ ∀ x ∈ st.2, x.size ≤ 2 * L + 1
  have hfold := foldlWith_spec
    (step := fun (par : (List ℕ × ℕ) × ℕ) (st : ℕ × List ℕ) (r : ℕ) ↦
      backSolveStep par.1.1 par.1.2 par.2 st r)
    hpar hlist hinit backSolveStep_poly inv
    (fun p ↦ by
      have ht : p.2.size ≤ (encIn p).length :=
        nat_size_le_of_lt_encNat (length_le_encPair_right encP encNat p)
      refine ⟨le_trans (Nat.size_le_size (Nat.mod_le _ _)) ht, rfl, fun _ h ↦ (by cases h)⟩)
    (fun p consumed st r _ ⟨hrem, hlen, hbd⟩ ↦ by
      have hL_a : (encList encNat p.1.1.1).length ≤ (encIn p).length :=
        (length_le_encPair_left (encList encNat) encNat p.1.1).trans
          ((length_le_encPair_left _ encUnary p.1).trans (length_le_encPair_left encP encNat p))
      have hL_Δ : p.1.1.2.size ≤ (encIn p).length :=
        nat_size_le_of_lt_encNat ((length_le_encPair_right (encList encNat) encNat p.1.1).trans
          ((length_le_encPair_left _ encUnary p.1).trans (length_le_encPair_left encP encNat p)))
      have hgPrev_sz : (prefixGcd p.1.1.1 p.1.1.2 (p.1.2 - 1 - r)).size ≤ (encIn p).length :=
        prefixGcd_size_le _ _ _ _
          (fun x hx ↦ nat_size_le_of_lt_encNat ((length_le_encList_of_mem encNat hx).trans hL_a))
          hL_Δ
      set gPrev := prefixGcd p.1.1.1 p.1.1.2 (p.1.2 - 1 - r)
      set aj := p.1.1.1.getD (p.1.2 - 1 - r) 0
      set gCur := Nat.gcd gPrev aj
      set t := BinaryGcd.modInv aj gPrev
      set vj := ((st.1 / gCur) * t) % p.1.1.2
      have ht_le : t ≤ gPrev := BinaryGcd.modInv_le aj gPrev
      have hvj_sz : vj.size ≤ 2 * (encIn p).length + 1 := by
        have h1 : vj ≤ (st.1 / gCur) * t := Nat.mod_le _ _
        have h2 : (st.1 / gCur) * t ≤ st.1 * gPrev := Nat.mul_le_mul (Nat.div_le_self _ _) ht_le
        have h3 := (Nat.size_le_size (le_trans h1 h2)).trans (Nat.size_mul_le st.1 gPrev)
        omega
      have hrem'_sz :
          ((st.1 + p.1.1.2 - (aj * vj) % p.1.1.2) % p.1.1.2).size ≤ (encIn p).length := by
        by_cases hΔ0 : p.1.1.2 = 0
        · simp only [hΔ0, add_zero, Nat.mod_zero]
          exact le_trans (Nat.size_le_size (Nat.sub_le _ _)) hrem
        · exact le_trans (Nat.size_le_size (Nat.mod_lt _ (Nat.pos_of_ne_zero hΔ0)).le) hL_Δ
      refine ⟨hrem'_sz, by rw [backSolveStep_snd_length, hlen]; simp, fun x hx ↦ ?_⟩
      rcases (mem_backSolveStep_snd_iff ..).mp hx with rfl | hx'
      · exact hvj_sz
      · exact hbd x hx')
    (size := fun p ↦ 2 * (encIn p).length + 1 +
      (encIn p).length * (2 * (2 * (encIn p).length + 1) + 1))
    (((PolyBounded.const 2).mul .self |>.add (.const 1)).add
      (PolyBounded.self.mul
        (((PolyBounded.const 2).mul ((PolyBounded.const 2).mul .self |>.add (.const 1))).add
          (.const 1))))
    (fun p consumed st hpref ⟨hrem, hlen, hbd⟩ ↦ by
      have hk : p.1.2 ≤ (encIn p).length := by
        have h1 := (length_le_encPair_right _ encUnary p.1).trans
          (length_le_encPair_left encP encNat p)
        simpa only [encUnary_apply, List.length_replicate] using h1
      have hclen : consumed.length ≤ p.1.2 := by simpa using hpref.length_le
      have hvs_len : (encList encNat st.2).length ≤
          (encIn p).length * (2 * (2 * (encIn p).length + 1) + 1) := by
        refine (length_encList_le encNat st.2 (b := 2 * (encIn p).length + 1)
          (fun x hx ↦ by simpa only [length_encNat_eq] using hbd x hx)).trans ?_
        rw [hlen]
        exact Nat.mul_le_mul_right _ (le_trans hclen hk)
      rw [length_encPair, length_encNat_eq]
      omega)
  exact hfold.1.snd'

private lemma modKernelMat_poly :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ modKernelMat p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) encUnary) (encList (encList encIntBin)) := by
  let encIn := encPair (encPair (encList encNat) encNat) encUnary
  have hcol : ComputableInPolyTime
      (fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦ modKernelCol p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encIn encUnary) (encList encNat) := by
    let encC := encPair encIn encUnary
    have hA : ComputableInPolyTime (fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1.1)
        encC (encList encNat) := ((fst _ _).fst').fst'
    have hΔ : ComputableInPolyTime (fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1.2) encC encNat :=
      ((fst _ _).fst').snd'
    have hk : ComputableInPolyTime (fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦ p.1.2) encC encUnary :=
      (fst _ _).snd'
    have hc : ComputableInPolyTime (fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦ p.2) encC encUnary := snd _ _
    have hgPrev : ComputableInPolyTime (fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦
        prefixGcd p.1.1.1 p.1.1.2 p.2) encC encNat :=
      prefixGcd_poly.comp ((hA.prod hΔ).prod hc)
    have haj : ComputableInPolyTime (fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1.1.getD p.2 0)
        encC encNat := listGetDWithInput hA hc (0 : ℕ)
    have hgCur := binary_gcd' hgPrev haj
    have hq := binary_div' hgPrev hgCur
    have htarget := binary_mod' (binary_sub' hΔ (binary_mod' (binary_mul' hq haj) hΔ)) hΔ
    have hpref := backSolveMod_poly.comp (((hA.prod hΔ).prod hc).prod htarget)
    have hqlist : ComputableInPolyTime (fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦
        [prefixGcd p.1.1.1 p.1.1.2 p.2 /
          Nat.gcd (prefixGcd p.1.1.1 p.1.1.2 p.2) (p.1.1.1.getD p.2 0)])
        encC (encList encNat) := hq.cons' (const [])
    have hrep : ComputableInPolyTime (fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦
        List.replicate (p.1.2 - 1 - p.2) (0 : ℕ)) encC (encList encNat) :=
      replicate_const_poly (unary_sub' (unary_sub' hk (const 1)) hc) (0 : ℕ)
    exact (hpref.listAppend' hqlist).listAppend' hrep
  have hcols : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ ↦ (List.range p.2).map fun col ↦ modKernelCol p.1.1 p.1.2 p.2 col)
      encIn (encList (encList encNat)) :=
    mapWithInput (unary_range' (snd _ _)) hcol
  have hrow : ComputableInPolyTime
      (fun p : (((List ℕ × ℕ) × ℕ) × List (List ℕ)) × ℕ ↦
        (List.range p.1.1.2).map fun col ↦ ((p.1.2.getD col []).getD p.2 0 : ℤ))
      (encPair (encPair encIn (encList (encList encNat))) encUnary) (encList encIntBin) := by
    let encR := encPair (encPair encIn (encList (encList encNat))) encUnary
    refine mapWithInput (unary_range'
      (((fst (encPair encIn (encList (encList encNat))) encUnary).fst').snd')) ?_
    have hget1 := listGetDWithInput
      ((fst encR encUnary).fst').snd' (snd encR encUnary) ([] : List ℕ)
    have hget2 := listGetDWithInput hget1 (fst encR encUnary).snd' (0 : ℕ)
    exact intBin_natCast.comp hget2
  have hmat : ComputableInPolyTime
      (fun p : ((List ℕ × ℕ) × ℕ) × List (List ℕ) ↦
        (List.range p.1.2).map fun row ↦
          (List.range p.1.2).map fun col ↦ ((p.2.getD col []).getD row 0 : ℤ))
      (encPair encIn (encList (encList encNat))) (encList (encList encIntBin)) :=
    mapWithInput (unary_range' (fst _ _).snd') hrow
  exact hmat.comp (id'.prod hcols)

private lemma intMatMulList_poly :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × List (List ℤ) ↦ intMatMulList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encIntBin))) (encList (encList encIntBin)))
      (encList (encList encIntBin)) := by
  let encM := encList (encList encIntBin)
  let encIn := encPair (encPair encUnary encM) encM
  have hmul_eq : (fun p : (ℕ × List (List ℤ)) × List (List ℤ) ↦ intMatMulList p.1.1 p.1.2 p.2) =
      fun p ↦ (List.range p.1.1).map fun i ↦ (List.range p.1.1).map fun j ↦
        ((List.range p.1.1).map fun t ↦
          (p.1.2.getD i []).getD t 0 * (p.2.getD t []).getD j 0).sum :=
    funext fun p ↦ intMatMulList_eq_sum p.1.1 p.1.2 p.2
  rw [hmul_eq]
  refine mapWithInput (unary_range' (fst (encPair encUnary encM) encM).fst') ?_
  refine mapWithInput (unary_range' ((fst encIn encUnary).fst').fst') ?_
  let encIJ := encPair (encPair encIn encUnary) encUnary
  refine intBin_sum.comp
    (mapWithInput (unary_range' (((fst (encPair encIn encUnary) encUnary).fst').fst').fst') ?_)
  have hA := listGetDWithInput
    (listGetDWithInput ((((fst encIJ encUnary).fst').fst').fst').snd'
      (((fst encIJ encUnary).fst').snd') ([] : List ℤ))
    (snd encIJ encUnary) (0 : ℤ)
  have hB := listGetDWithInput
    (listGetDWithInput ((((fst encIJ encUnary).fst').fst').snd') (snd encIJ encUnary) ([] : List ℤ))
    ((fst encIJ encUnary).snd') (0 : ℤ)
  exact intBin_mul' hA hB

private lemma subColMultiple_poly :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List ℤ)) × ℕ) × ℕ) × ℤ ↦
        subColMultiple p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary (encList (encList encIntBin))) encUnary)
        encUnary) encIntBin)
      (encList (encList encIntBin)) := by
  let encM := encList (encList encIntBin)
  let enc3 := encPair (encPair (encPair encUnary encM) encUnary) encUnary
  let encIn := encPair enc3 encIntBin
  refine mapWithInput (unary_range' (((fst enc3 encIntBin).fst').fst').fst') ?_
  refine mapWithInput (unary_range' ((((fst encIn encUnary).fst').fst').fst').fst') ?_
  let encI := encPair encIn encUnary
  have hp : ComputableInPolyTime (fun x : (((((ℕ × List (List ℤ)) × ℕ) × ℕ) × ℤ) × ℕ) × ℕ ↦ x.1.1)
      (encPair encI encUnary) encIn := (fst encI encUnary).fst'
  have hcond := (snd encI encUnary).beq ((hp.fst').fst').snd'
  have hHi := listGetDWithInput (((hp.fst').fst').fst').snd' (fst encI encUnary).snd' ([] : List ℤ)
  have hHc := listGetDWithInput hHi ((hp.fst').fst').snd' (0 : ℤ)
  have hHr := listGetDWithInput hHi (hp.fst').snd' (0 : ℤ)
  have hHj := listGetDWithInput hHi (snd encI encUnary) (0 : ℤ)
  have hq := hp.snd'
  exact hcond.ite' (intBin_sub' hHc (intBin_mul' hq hHr)) hHj

private lemma reduceColUpper_poly :
    ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ ↦ reduceColUpper p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encIntBin))) encUnary)
      (encList (encList encIntBin)) := by
  let encIn := encPair (encPair encUnary (encList (encList encIntBin))) encUnary
  let encP := encPair encUnary encUnary
  let encM := encList (encList encIntBin)
  have hpar : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ ↦ (p.1.1, p.2)) encIn encP :=
    ((fst _ _).fst').prod (snd _ _)
  have hlist : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ ↦ List.range p.2)
      encIn (encList encUnary) := unary_range' (snd _ _)
  have hinit : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ ↦ p.1.2) encIn encM :=
    (fst _ _).snd'
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℤ)) × ℕ ↦
        let k := q.1.1.1
        let c := q.1.1.2
        let M := q.1.2
        let r := c - 1 - q.2
        let d := (M.getD r []).getD r 0
        let quot := if d == 0 then 0 else Int.ediv ((M.getD r []).getD c 0) d
        subColMultiple k M c r quot)
      (encPair (encPair encP encM) encUnary) encM := by
    have hk : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List ℤ)) × ℕ ↦ q.1.1.1)
        (encPair (encPair encP encM) encUnary) encUnary := ((fst _ _).fst').fst'
    have hc : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List ℤ)) × ℕ ↦ q.1.1.2)
        (encPair (encPair encP encM) encUnary) encUnary := ((fst _ _).fst').snd'
    have hM : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List ℤ)) × ℕ ↦ q.1.2)
        (encPair (encPair encP encM) encUnary) encM := (fst _ _).snd'
    have hstepIdx : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List ℤ)) × ℕ ↦ q.2)
        (encPair (encPair encP encM) encUnary) encUnary := snd _ _
    have hr : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List ℤ)) × ℕ ↦ q.1.1.2 - 1 - q.2)
        (encPair (encPair encP encM) encUnary) encUnary :=
      unary_sub' (unary_sub' hc (const 1)) hstepIdx
    have hMr := listGetDWithInput hM hr ([] : List ℤ)
    have hd := listGetDWithInput hMr hr (0 : ℤ)
    have hMrc := listGetDWithInput hMr hc (0 : ℤ)
    have hd0 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List ℤ)) × ℕ ↦
        ((q.1.2.getD (q.1.1.2 - 1 - q.2) []).getD (q.1.1.2 - 1 - q.2) 0 == (0 : ℤ)))
        (encPair (encPair encP encM) encUnary) encBool :=
      (intBin_isZero.comp hd).of_enc_eq fun q ↦
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
    have hq := hd0.ite' (const (0 : ℤ)) (intBin_ediv' hMrc hd)
    exact subColMultiple_poly.comp ((((hk.prod hM).prod hc).prod hr).prod hq)
  let inv : ((ℕ × List (List ℤ)) × ℕ) → List ℕ → List (List ℤ) → Prop := fun p consumed M ↦
    let L := (encIn p).length
    (consumed = [] → M = p.1.2) ∧
    (consumed ≠ [] → M.length = p.1.1 ∧ ∀ row ∈ M, row.length = p.1.1) ∧
    (∀ i < p.1.1, ∀ j < p.1.1, j ≠ p.2 → (M.getD i []).getD j 0 = (p.1.2.getD i []).getD j 0) ∧
    (∀ i < p.1.1, ((M.getD i []).getD p.2 0).natAbs.size ≤ (L + 2) * (consumed.length + 1))
  have hfold := foldlWith_spec
    (step := fun (par : ℕ × ℕ) (M : List (List ℤ)) (step : ℕ) ↦
      let r := par.2 - 1 - step
      let d := (M.getD r []).getD r 0
      let quot := if d == 0 then 0 else Int.ediv ((M.getD r []).getD par.2 0) d
      subColMultiple par.1 M par.2 r quot)
    hpar hlist hinit hstep inv
    (fun p ↦ by
      have hMlen : (encM p.1.2).length ≤ (encIn p).length :=
        (length_le_encPair_right encUnary encM p.1).trans (length_le_encPair_left _ encUnary p)
      refine ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h, fun _ _ _ _ _ ↦ rfl, fun i _ ↦ ?_⟩
      simpa only [List.length_nil, zero_add, mul_one] using
        le_trans (mat_entry_size_le hMlen i p.2) (by omega))
    (fun p consumed M step hpref ⟨_, _, hoth, hcol⟩ ↦ by
      have hMlen : (encM p.1.2).length ≤ (encIn p).length :=
        (length_le_encPair_right encUnary encM p.1).trans (length_le_encPair_left _ encUnary p)
      set k := p.1.1
      set c := p.2
      have hstep_lt : step < c := by
        have hmem : step ∈ List.range c := hpref.subset (by simp)
        exact List.mem_range.mp hmem
      set r := c - 1 - step
      set d := (M.getD r []).getD r 0
      set q := if d == 0 then 0 else Int.ediv ((M.getD r []).getD c 0) d
      set M' := subColMultiple k M c r q
      have hshape : M'.length = k ∧ ∀ row ∈ M', row.length = k :=
        subColMultiple_shape k M c r q
      refine ⟨fun h ↦ by simp at h, fun _ ↦ hshape, ?_, ?_⟩
      · intro i hi j hj hjc
        rw [subColMultiple_getD k M c r q hi hj]
        simp only [c, hjc, ↓reduceIte]
        exact hoth i hi j hj hjc
      · intro i hi
        by_cases hck : c < k
        · rw [subColMultiple_getD k M c r q hi hck]
          simp only [↓reduceIte]
          have hS : ((M.getD i []).getD c 0).natAbs.size ≤
              ((encIn p).length + 2) * (consumed.length + 1) := hcol i hi
          have hq_sz : q.natAbs.size ≤ ((encIn p).length + 2) * (consumed.length + 1) := by
            by_cases hd0 : (d == 0) = true
            · simp [q, hd0]
            · simp only [q, hd0, Bool.false_eq_true, ↓reduceIte]
              have hrk : r < k := by omega
              exact le_trans (Int.size_natAbs_ediv_le ((M.getD r []).getD c 0) d) (hcol r hrk)
          have hMir_sz : ((M.getD i []).getD r 0).natAbs.size ≤ (encIn p).length := by
            have hrlt : r < c := by omega
            have hrk : r < k := lt_trans hrlt hck
            rw [hoth i hi r hrk hrlt.ne]
            exact mat_entry_size_le hMlen i r
          have hmul_sz : (q * (M.getD i []).getD r 0).natAbs.size ≤
              q.natAbs.size + ((M.getD i []).getD r 0).natAbs.size :=
            Int.size_natAbs_mul_le q _
          have hsub_sz : ((M.getD i []).getD c 0 - q * (M.getD i []).getD r 0).natAbs.size ≤
              max ((M.getD i []).getD c 0).natAbs.size
                (q * (M.getD i []).getD r 0).natAbs.size + 1 := by
            simpa only [sub_eq_add_neg, Int.natAbs_neg] using
              Int.size_natAbs_add_le ((M.getD i []).getD c 0) (-(q * (M.getD i []).getD r 0))
          simp only [List.length_append, List.length_singleton]
          have hmax_le : max ((M.getD i []).getD c 0).natAbs.size
              (q * (M.getD i []).getD r 0).natAbs.size ≤
              ((encIn p).length + 2) * (consumed.length + 1) + (encIn p).length :=
            max_le (by omega) (by omega)
          nlinarith
        · rw [subColMultiple_getD_of_ge k M c r q hi (by omega)]
          simp)
    (size := fun p ↦
      let L := (encIn p).length
      L + L * (2 * (L * (2 * ((L + 2) * (L + 1) + 1) + 1)) + 1))
    (by growth_poly)
    (fun p consumed M hpref ⟨h0, hne, hoth, hcol⟩ ↦ by
      dsimp only
      set L := (encIn p).length
      have hk : p.1.1 ≤ L := by
        have h1 := (length_le_encPair_left encUnary encM p.1).trans
          (length_le_encPair_left _ encUnary p)
        simpa only [encUnary_apply, List.length_replicate] using h1
      have hc : p.2 ≤ L := by
        have h1 := length_le_encPair_right (encPair encUnary encM) encUnary p
        simpa only [encUnary_apply, List.length_replicate] using h1
      have hMlen : (encM p.1.2).length ≤ L :=
        (length_le_encPair_right encUnary encM p.1).trans (length_le_encPair_left _ encUnary p)
      rcases eq_or_ne consumed [] with rfl | hcn
      · rw [h0 rfl]; omega
      · obtain ⟨hlen, hrow⟩ := hne hcn
        have hclen : consumed.length ≤ p.2 := by simpa using hpref.length_le
        have hsz : ∀ i < p.1.1, ∀ j < p.1.1,
            ((M.getD i []).getD j 0).natAbs.size ≤ (L + 2) * (L + 1) := by
          intro i hi j hj
          by_cases hjc : j = p.2
          · subst hjc
            exact le_trans (hcol i hi) (Nat.mul_le_mul_left _ (by omega))
          · rw [hoth i hi j hj hjc]
            exact le_trans (mat_entry_size_le hMlen i j) (by nlinarith)
        have hbd := encIntMat_length_le hlen hrow hsz
        have hmono : p.1.1 * (2 * (p.1.1 * (2 * ((L + 2) * (L + 1) + 1) + 1)) + 1) ≤
            L * (2 * (L * (2 * ((L + 2) * (L + 1) + 1) + 1)) + 1) := by
          gcongr
        dsimp only [encM]
        omega)
  exact hfold.1

private lemma isPosUpperTri_poly :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) ↦ isPosUpperTri p.1 p.2)
      (encPair encUnary (encList (encList encIntBin))) encBool := by
  unfold isPosUpperTri
  let encIn := encPair encUnary (encList (encList encIntBin))
  refine allWithInput (unary_range' (fst _ _)) ?_
  have hdiag : ComputableInPolyTime
      (fun q : (ℕ × List (List ℤ)) × ℕ ↦ decide (0 < (q.1.2.getD q.2 []).getD q.2 0))
      (encPair encIn encUnary) encBool :=
    intBin_isPos.comp (listGetDWithInput
      (listGetDWithInput (fst _ _).snd' (snd _ _) ([] : List ℤ)) (snd _ _) (0 : ℤ))
  have hlow : ComputableInPolyTime
      (fun q : (ℕ × List (List ℤ)) × ℕ ↦
        (List.range q.2).all fun j ↦ decide ((q.1.2.getD q.2 []).getD j 0 = 0))
      (encPair encIn encUnary) encBool := by
    refine allWithInput (unary_range' (snd _ _)) ?_
    exact intBin_isZero.comp (listGetDWithInput
      (listGetDWithInput ((fst _ _).fst').snd' (fst _ _).snd' ([] : List ℤ)) (snd _ _) (0 : ℤ))
  exact bool_and.comp (hdiag.prod hlow)

private lemma reduceUpperTriSafe_poly :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) ↦ reduceUpperTriSafe p.1 p.2)
      (encPair encUnary (encList (encList encIntBin))) (encList (encList encIntBin)) := by
  let encM := encList (encList encIntBin)
  let encIn := encPair encUnary encM
  -- Fold `reduceColUpper` only when `isPosUpperTri p.1 p.2 = true`, using `ite` inside the step
  -- so the invariant holds unconditionally on all inputs.
  have hstep : ComputableInPolyTime
      (fun q : ((Bool × ℕ) × List (List ℤ)) × ℕ ↦
        if q.1.1.1 then reduceColUpper q.1.1.2 q.1.2 q.2 else q.1.2)
      (encPair (encPair (encPair encBool encUnary) encM) encUnary) encM :=
    ((fst _ _).fst').fst'.ite'
      (reduceColUpper_poly.comp ((((fst _ _).fst').snd'.prod ((fst _ _).snd')).prod (snd _ _)))
      ((fst _ _).snd')
  have heq : (fun p : ℕ × List (List ℤ) ↦ reduceUpperTriSafe p.1 p.2) =
      fun p ↦ (List.range p.1).foldl
        (fun M c ↦ if isPosUpperTri p.1 p.2 then reduceColUpper p.1 M c else M) p.2 := by
    funext p
    unfold reduceUpperTriSafe
    rw [reduceUpperTri_eq_fold]
    by_cases h : isPosUpperTri p.1 p.2 = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      symm
      suffices ∀ l : List ℕ, l.foldl (fun M _ ↦ M) p.2 = p.2 from this _
      intro l; induction l <;> simp [*]
  rw [heq]
  have hpar : ComputableInPolyTime (fun p : ℕ × List (List ℤ) ↦ (isPosUpperTri p.1 p.2, p.1))
      encIn (encPair encBool encUnary) := isPosUpperTri_poly.prod (fst _ _)
  let inv : (ℕ × List (List ℤ)) → List ℕ → List (List ℤ) → Prop := fun p consumed M ↦
    let k := p.1
    let H := p.2
    (isPosUpperTri k H = false → M = H) ∧
    (isPosUpperTri k H = true →
      (consumed.length ≤ 1 → M = H) ∧
      (1 < consumed.length → M.length = k ∧ ∀ row ∈ M, row.length = k) ∧
      (∀ i j : Fin k, i.val > j.val → listToIntMat k k M i j = 0) ∧
      (∀ i : Fin k, listToIntMat k k M i i = listToIntMat k k H i i) ∧
      (∀ i j : Fin k, j.val < consumed.length → i.val < j.val →
        0 ≤ listToIntMat k k M i j ∧ listToIntMat k k M i j < listToIntMat k k H i i) ∧
      (∀ i j : Fin k, consumed.length ≤ j.val → listToIntMat k k M i j = listToIntMat k k H i j))
  have hfold := foldlWith_spec
    (step := fun (par : Bool × ℕ) (M : List (List ℤ)) (c : ℕ) ↦
      if par.1 then reduceColUpper par.2 M c else M)
    hpar (unary_range' (fst _ _)) (snd _ _) hstep inv
    (fun p ↦ by
      refine ⟨fun _ ↦ rfl, fun h ↦ ?_⟩
      obtain ⟨_, htri⟩ := (isPosUpperTri_iff p.1 p.2).mp h
      exact ⟨fun _ ↦ rfl, fun hc ↦ by simp at hc, htri, fun _ ↦ rfl,
        fun _ _ hj _ ↦ by simp at hj, fun _ _ _ ↦ rfl⟩)
    (fun p consumed M c hpref ⟨hfalse, htrue⟩ ↦ by
      refine ⟨fun hf ↦ by simp [hf, hfalse hf], fun ht ↦ ?_⟩
      simp only [ht, ↓reduceIte]
      obtain ⟨hMle1, _, hMtri, hMdiag_eq, hMlt, hMge⟩ := htrue ht
      obtain ⟨hHdiag, _⟩ := (isPosUpperTri_iff p.1 p.2).mp ht
      have hc_eq : c = consumed.length ∧ c < p.1 := by
        obtain ⟨tail, htail⟩ := hpref
        have hlen : consumed.length < p.1 := by
          have := congrArg List.length htail
          simp at this; omega
        have hget := congrArg (fun l : List ℕ ↦ l[consumed.length]?) htail
        have hget' : c = consumed.length := by
          simpa only [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.singleton_append, List.getElem?_cons_zero, List.getElem?_range hlen,
            Option.some.injEq] using hget
        exact ⟨hget', hget' ▸ hlen⟩
      have hMdiag : ∀ i : Fin p.1, 0 < listToIntMat p.1 p.1 M i i := fun i ↦
        hMdiag_eq i ▸ hHdiag i
      -- Properties of `reduceColUpper p.1 M c` on upper-triangular `M` with positive diagonal.
      have hcol_shape : ∀ s ≤ c,
          let Ms := (List.range s).foldl (fun M' step ↦
            let r := c - 1 - step
            let d := (M'.getD r []).getD r 0
            let q := if d == 0 then 0 else Int.ediv ((M'.getD r []).getD c 0) d
            subColMultiple p.1 M' c r q) M
          (s = 0 → Ms = M) ∧
          (s > 0 → Ms.length = p.1 ∧ ∀ row ∈ Ms, row.length = p.1) ∧
          (∀ i j : Fin p.1, j.val ≠ c → listToIntMat p.1 p.1 Ms i j = listToIntMat p.1 p.1 M i j) ∧
          (∀ i : Fin p.1, i.val > c → listToIntMat p.1 p.1 Ms i ⟨c, hc_eq.2⟩ = 0) ∧
          listToIntMat p.1 p.1 Ms ⟨c, hc_eq.2⟩ ⟨c, hc_eq.2⟩ =
            listToIntMat p.1 p.1 M ⟨c, hc_eq.2⟩ ⟨c, hc_eq.2⟩ ∧
          (∀ i : Fin p.1, c - s ≤ i.val → i.val < c →
            0 ≤ listToIntMat p.1 p.1 Ms i ⟨c, hc_eq.2⟩ ∧
              listToIntMat p.1 p.1 Ms i ⟨c, hc_eq.2⟩ < listToIntMat p.1 p.1 M i i) := by
        intro s hs
        induction s with
        | zero =>
          rw [List.range_zero, List.foldl_nil, Nat.sub_zero]
          exact ⟨fun _ ↦ rfl, fun h ↦ by omega, fun _ _ _ ↦ rfl,
            fun i hi ↦ hMtri i ⟨c, hc_eq.2⟩ hi, rfl, fun _ h1 h2 ↦ by omega⟩
        | succ s ih =>
          obtain ⟨_, _, hoth, hbel, hcc, hred⟩ := ih (by omega)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set Ms := (List.range s).foldl (fun M' step ↦
            let r := c - 1 - step
            let d := (M'.getD r []).getD r 0
            let q := if d == 0 then 0 else Int.ediv ((M'.getD r []).getD c 0) d
            subColMultiple p.1 M' c r q) M
          let rFin : Fin p.1 := ⟨c - 1 - s, by omega⟩
          have hrne : rFin.val ≠ c := by dsimp [rFin]; omega
          have hd_eq : (Ms.getD rFin.val []).getD rFin.val 0 = listToIntMat p.1 p.1 M rFin rFin :=
            hoth rFin rFin hrne
          have hd_ne : (Ms.getD rFin.val []).getD rFin.val 0 ≠ 0 := (hd_eq ▸ hMdiag rFin).ne'
          set q := if ((Ms.getD rFin.val []).getD rFin.val 0 == 0) then 0
            else Int.ediv ((Ms.getD rFin.val []).getD c 0) ((Ms.getD rFin.val []).getD rFin.val 0)
          have hq_eq : q = Int.ediv (listToIntMat p.1 p.1 Ms rFin ⟨c, hc_eq.2⟩)
              (listToIntMat p.1 p.1 M rFin rFin) := by
            dsimp only [q]; simp only [beq_iff_eq, hd_eq, (hMdiag rFin).ne', ↓reduceIte]; rfl
          have hent : ∀ i j : Fin p.1,
              listToIntMat p.1 p.1 (subColMultiple p.1 Ms c rFin.val q) i j =
                if j.val = c then listToIntMat p.1 p.1 Ms i ⟨c, hc_eq.2⟩ -
                  q * listToIntMat p.1 p.1 Ms i rFin
                else listToIntMat p.1 p.1 Ms i j := fun i j ↦ by
            rw [listToIntMat_apply, subColMultiple_getD p.1 Ms c rFin.val q i.isLt j.isLt]
            by_cases hjc : j.val = c
            · simp [hjc, listToIntMat_apply]
            · simp [hjc, listToIntMat_apply]
          refine ⟨fun h ↦ by omega, fun _ ↦ subColMultiple_shape p.1 Ms c rFin.val q,
            ?_, ?_, ?_, ?_⟩
          · intro i j hjc; rw [hent i j]; simp only [hjc, ↓reduceIte]; exact hoth i j hjc
          · intro i hi
            rw [hent i ⟨c, hc_eq.2⟩]; simp only [↓reduceIte]
            rw [hbel i hi, hoth i rFin hrne, hMtri i rFin (by dsimp [rFin]; omega),
              mul_zero, sub_zero]
          · rw [hent ⟨c, hc_eq.2⟩ ⟨c, hc_eq.2⟩]; simp only [↓reduceIte]
            rw [hcc, hoth ⟨c, hc_eq.2⟩ rFin hrne,
              hMtri ⟨c, hc_eq.2⟩ rFin (by dsimp [rFin]; omega), mul_zero, sub_zero]
          · intro i hlo hhi
            rw [hent i ⟨c, hc_eq.2⟩]; simp only [↓reduceIte]
            by_cases hir : i.val = rFin.val
            · have hfin : i = rFin := Fin.ext hir
              subst hfin
              rw [hoth rFin rFin hrne, hq_eq]
              have hrem : listToIntMat p.1 p.1 Ms rFin ⟨c, hc_eq.2⟩ -
                  (listToIntMat p.1 p.1 Ms rFin ⟨c, hc_eq.2⟩).ediv
                    (listToIntMat p.1 p.1 M rFin rFin) * listToIntMat p.1 p.1 M rFin rFin =
                  listToIntMat p.1 p.1 Ms rFin ⟨c, hc_eq.2⟩ % listToIntMat p.1 p.1 M rFin rFin := by
                have h := Int.mul_ediv_add_emod (listToIntMat p.1 p.1 Ms rFin ⟨c, hc_eq.2⟩)
                  (listToIntMat p.1 p.1 M rFin rFin)
                rw [show (listToIntMat p.1 p.1 Ms rFin ⟨c, hc_eq.2⟩).ediv
                    (listToIntMat p.1 p.1 M rFin rFin) =
                  listToIntMat p.1 p.1 Ms rFin ⟨c, hc_eq.2⟩ /
                    listToIntMat p.1 p.1 M rFin rFin from rfl]
                linarith
              rw [hrem]
              exact ⟨Int.emod_nonneg _ (hMdiag rFin).ne', Int.emod_lt_of_pos _ (hMdiag rFin)⟩
            · rw [hoth i rFin hrne, hMtri i rFin (by dsimp [rFin] at hir ⊢; omega),
                mul_zero, sub_zero]
              exact hred i (by dsimp [rFin] at hir ⊢; omega) hhi
      obtain ⟨h0c, hposc, hothc, hbelc, hccc, hredc⟩ := hcol_shape c le_rfl
      rw [reduceColUpper_eq_fold]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hle
        simp only [List.length_append, List.length_singleton] at hle
        have hc0 : c = 0 := by omega
        exact (h0c hc0).trans (hMle1 (by omega))
      · intro hgt
        simp only [List.length_append, List.length_singleton] at hgt
        exact hposc (by omega)
      · intro i j hij
        by_cases hjc : j.val = c
        · have hjfin : j = ⟨c, hc_eq.2⟩ := Fin.ext hjc
          rw [hjfin]; exact hbelc i (by omega)
        · rw [hothc i j hjc]; exact hMtri i j hij
      · intro i
        by_cases hic : i.val = c
        · have hifin : i = ⟨c, hc_eq.2⟩ := Fin.ext hic
          rw [hifin, hccc]; exact hMdiag_eq ⟨c, hc_eq.2⟩
        · rw [hothc i i hic]; exact hMdiag_eq i
      · intro i j hjlen hij
        simp only [List.length_append, List.length_singleton] at hjlen
        by_cases hjc : j.val = c
        · have hjfin : j = ⟨c, hc_eq.2⟩ := Fin.ext hjc
          rw [hjfin]
          have h := hredc i (by omega) (by omega)
          rwa [hMdiag_eq i] at h
        · rw [hothc i j hjc]
          exact hMlt i j (by omega) hij
      · intro i j hjge
        simp only [List.length_append, List.length_singleton] at hjge
        rw [hothc i j (by omega)]
        exact hMge i j (by omega))
    (size := fun p ↦
      let L := (encIn p).length
      L + L * (2 * (L * (2 * (L + 1) + 1)) + 1))
    (by growth_poly)
    (fun p consumed M _ ⟨hfalse, htrue⟩ ↦ by
      dsimp only
      set L := (encIn p).length
      have hk : p.1 ≤ L := by
        simpa only [encUnary_apply, List.length_replicate] using
          length_le_encPair_left encUnary encM p
      have hHlen : (encM p.2).length ≤ L := length_le_encPair_right encUnary encM p
      by_cases ht : isPosUpperTri p.1 p.2 = true
      · obtain ⟨h0, hne, htri, hdiag, hlt, hge⟩ := htrue ht
        by_cases hle : consumed.length ≤ 1
        · rw [h0 hle]; omega
        · obtain ⟨hlen, hrow⟩ := hne (by omega)
          have hsz : ∀ i < p.1, ∀ j < p.1, ((M.getD i []).getD j 0).natAbs.size ≤ L := by
            intro i hi j hj
            let iF : Fin p.1 := ⟨i, hi⟩
            let jF : Fin p.1 := ⟨j, hj⟩
            change (listToIntMat p.1 p.1 M iF jF).natAbs.size ≤ L
            by_cases hjc : j < consumed.length
            · rcases lt_trichotomy i j with hij | hij | hij
              · obtain ⟨h0m, hltm⟩ := hlt iF jF hjc hij
                have hna : (listToIntMat p.1 p.1 M iF jF).natAbs ≤
                    (listToIntMat p.1 p.1 p.2 iF iF).natAbs := by omega
                exact le_trans (Nat.size_le_size hna) (mat_entry_size_le hHlen i i)
              · have hfin : iF = jF := Fin.ext hij
                rw [hfin, hdiag jF]
                exact mat_entry_size_le hHlen j j
              · rw [htri iF jF hij]; simp
            · rw [hge iF jF (not_lt.mp hjc)]
              exact mat_entry_size_le hHlen i j
          have hbd := encIntMat_length_le hlen hrow hsz
          have hmono : p.1 * (2 * (p.1 * (2 * (L + 1) + 1)) + 1) ≤
              L * (2 * (L * (2 * (L + 1) + 1)) + 1) := by
            gcongr
          dsimp only [encM]
          omega
      · have hf : isPosUpperTri p.1 p.2 = false := Bool.eq_false_iff.mpr ht
        rw [hfalse hf]; omega)
  exact hfold.1

private lemma modSystemStepSafe_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ModSystemState) × (List ℤ × ℤ) ↦
        modSystemStepSafe p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encNat encUnary) modSystemStateEnc)
        (encPair (encList encIntBin) encIntBin))
      modSystemStateEnc := by
  let encP := encPair encNat encUnary
  let encRow := encPair (encList encIntBin) encIntBin
  let encIn := encPair (encPair encP modSystemStateEnc) encRow
  let encSome := encPair (encList encNat) (encList (encList encIntBin))
  have hfold_eq : ∀ (k : ℕ) (f : ℕ → ℤ),
      (List.range k).foldl (fun acc j ↦ acc + f j) 0 = ((List.range k).map f).sum := by
    intro k f
    suffices ∀ (l : List ℕ) (acc : ℤ), l.foldl (fun a j ↦ a + f j) acc = acc + (l.map f).sum by
      simpa using this (List.range k) 0
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp [ih, add_assoc]
  have hbranch : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ModSystemState) × (List ℤ × ℤ)) × (List ℕ × List (List ℤ))) ↦
        let Δ := q.1.1.1.1
        let k := q.1.1.1.2
        let c := q.1.2.1
        let rhs := q.1.2.2
        let w0 := q.2.1
        let G := q.2.2
        let cw0 : ℤ := ((List.range k).map fun j ↦ c.getD j 0 * (w0.getD j 0 : ℤ)).sum
        let target : ℕ := ((rhs - cw0) % (Δ : ℤ)).toNat
        let a : List ℕ := (List.range k).map fun col ↦
          let s : ℤ := ((List.range k).map fun i ↦ c.getD i 0 * (G.getD i []).getD col 0).sum
          (s % (Δ : ℤ)).toNat
        let gAll := prefixGcd a Δ k
        if target % gAll == 0 then
          let u0 := backSolveMod a Δ k target
          let W := modKernelMat a Δ k
          let w0' : List ℕ := (List.range k).map fun i ↦
            let shift : ℤ :=
              ((List.range k).map fun j ↦ (G.getD i []).getD j 0 * (u0.getD j 0 : ℤ)).sum
            (((w0.getD i 0 : ℤ) + shift) % (Δ : ℤ)).toNat
          let G' := reduceUpperTriSafe k (intMatMulList k G W)
          some (w0', G')
        else none)
      (encPair encIn encSome) modSystemStateEnc := by
    let encB := encPair encIn encSome
    have hΔ : ComputableInPolyTime (fun q : _ × (List ℕ × List (List ℤ)) ↦ q.1.1.1.1) encB encNat :=
      (((fst _ _).fst').fst').fst'
    have hΔZ : ComputableInPolyTime (fun q : _ × (List ℕ × List (List ℤ)) ↦ (q.1.1.1.1 : ℤ))
        encB encIntBin := intBin_natCast.comp hΔ
    have hk : ComputableInPolyTime (fun q : _ × (List ℕ × List (List ℤ)) ↦ q.1.1.1.2)
        encB encUnary := (((fst _ _).fst').fst').snd'
    have hc : ComputableInPolyTime (fun q : _ × (List ℕ × List (List ℤ)) ↦ q.1.2.1)
        encB (encList encIntBin) := ((fst _ _).snd').fst'
    have hrhs : ComputableInPolyTime (fun q : _ × (List ℕ × List (List ℤ)) ↦ q.1.2.2)
        encB encIntBin := ((fst _ _).snd').snd'
    have hw0 : ComputableInPolyTime (fun q : _ × (List ℕ × List (List ℤ)) ↦ q.2.1)
        encB (encList encNat) := (snd _ _).fst'
    have hG : ComputableInPolyTime (fun q : _ × (List ℕ × List (List ℤ)) ↦ q.2.2)
        encB (encList (encList encIntBin)) := (snd _ _).snd'
    have hcw0 : ComputableInPolyTime (fun q : _ × (List ℕ × List (List ℤ)) ↦
        ((List.range q.1.1.1.2).map fun j ↦ q.1.2.1.getD j 0 * (q.2.1.getD j 0 : ℤ)).sum)
        encB encIntBin := by
      refine intBin_sum.comp (mapWithInput (unary_range' hk) ?_)
      have hcj := listGetDWithInput (hc.comp (fst encB encUnary)) (snd encB encUnary) (0 : ℤ)
      have hwj := intBin_natCast.comp
        (listGetDWithInput (hw0.comp (fst encB encUnary)) (snd encB encUnary) (0 : ℕ))
      exact intBin_mul' hcj hwj
    have htarget : ComputableInPolyTime (fun q : _ × (List ℕ × List (List ℤ)) ↦
        ((q.1.2.2 - ((List.range q.1.1.1.2).map fun j ↦
          q.1.2.1.getD j 0 * (q.2.1.getD j 0 : ℤ)).sum) % (q.1.1.1.1 : ℤ)).toNat)
        encB encNat :=
      intBin_toNat.comp (intBin_mod' (intBin_sub' hrhs hcw0) hΔZ)
    have ha : ComputableInPolyTime (fun q : _ × (List ℕ × List (List ℤ)) ↦
        (List.range q.1.1.1.2).map fun col ↦
          (((List.range q.1.1.1.2).map fun i ↦
            q.1.2.1.getD i 0 * (q.2.2.getD i []).getD col 0).sum % (q.1.1.1.1 : ℤ)).toNat)
        encB (encList encNat) := by
      refine mapWithInput (unary_range' hk) ?_
      let encBU := encPair encB encUnary
      have hs : ComputableInPolyTime (fun r : _ × ℕ ↦
          ((List.range r.1.1.1.1.2).map fun i ↦
            r.1.1.2.1.getD i 0 * (r.1.2.2.getD i []).getD r.2 0).sum)
          encBU encIntBin := by
        refine intBin_sum.comp (mapWithInput (unary_range' (hk.comp (fst encB encUnary))) ?_)
        have hci := listGetDWithInput (hc.comp ((fst encBU encUnary).fst'))
          (snd encBU encUnary) (0 : ℤ)
        have hGi := listGetDWithInput (hG.comp ((fst encBU encUnary).fst'))
          (snd encBU encUnary) ([] : List ℤ)
        have hGic := listGetDWithInput hGi (fst encBU encUnary).snd' (0 : ℤ)
        exact intBin_mul' hci hGic
      exact intBin_toNat.comp (intBin_mod' hs (hΔZ.comp (fst encB encUnary)))
    have hfinish : ComputableInPolyTime
        (fun s : (((((ℕ × ℕ) × ModSystemState) × (List ℤ × ℤ)) × (List ℕ × List (List ℤ))) ×
            (ℕ × List ℕ)) ↦
          let Δ := s.1.1.1.1.1
          let k := s.1.1.1.1.2
          let w0 := s.1.2.1
          let G := s.1.2.2
          let target := s.2.1
          let a := s.2.2
          if target % prefixGcd a Δ k == 0 then
            let u0 := backSolveMod a Δ k target
            let W := modKernelMat a Δ k
            let w0' : List ℕ := (List.range k).map fun i ↦
              (((w0.getD i 0 : ℤ) +
                ((List.range k).map fun j ↦
                  (G.getD i []).getD j 0 * (u0.getD j 0 : ℤ)).sum) % (Δ : ℤ)).toNat
            let G' := reduceUpperTriSafe k (intMatMulList k G W)
            some (w0', G')
          else none)
        (encPair encB (encPair encNat (encList encNat))) modSystemStateEnc := by
      let encF := encPair encB (encPair encNat (encList encNat))
      have hfΔ : ComputableInPolyTime (fun s : _ × (ℕ × List ℕ) ↦ s.1.1.1.1.1) encF encNat :=
        hΔ.comp (fst encB _)
      have hfΔZ : ComputableInPolyTime (fun s : _ × (ℕ × List ℕ) ↦ (s.1.1.1.1.1 : ℤ))
          encF encIntBin := intBin_natCast.comp hfΔ
      have hfk : ComputableInPolyTime (fun s : _ × (ℕ × List ℕ) ↦ s.1.1.1.1.2) encF encUnary :=
        hk.comp (fst encB _)
      have hfw0 : ComputableInPolyTime (fun s : _ × (ℕ × List ℕ) ↦ s.1.2.1)
          encF (encList encNat) := hw0.comp (fst encB _)
      have hfG : ComputableInPolyTime (fun s : _ × (ℕ × List ℕ) ↦ s.1.2.2)
          encF (encList (encList encIntBin)) := hG.comp (fst encB _)
      have hft : ComputableInPolyTime (fun s : _ × (ℕ × List ℕ) ↦ s.2.1) encF encNat :=
        (snd encB _).fst'
      have hfa : ComputableInPolyTime (fun s : _ × (ℕ × List ℕ) ↦ s.2.2) encF (encList encNat) :=
        (snd encB _).snd'
      have hgAll := prefixGcd_poly.comp ((hfa.prod hfΔ).prod hfk)
      have hcond := (binary_mod' hft hgAll).beq (const 0)
      have hu0 := backSolveMod_poly.comp (((hfa.prod hfΔ).prod hfk).prod hft)
      have hW := modKernelMat_poly.comp ((hfa.prod hfΔ).prod hfk)
      let encFL := encPair encF (encList encNat)
      let encFLU := encPair encFL encUnary
      have hinner : ComputableInPolyTime (fun r : (_ × List ℕ) × ℕ ↦
          (((r.1.1.1.2.1.getD r.2 0 : ℤ) +
            ((List.range r.1.1.1.1.1.1.2).map fun j ↦
              (r.1.1.1.2.2.getD r.2 []).getD j 0 * (r.1.2.getD j 0 : ℤ)).sum) %
              (r.1.1.1.1.1.1.1 : ℤ)).toNat)
          encFLU encNat := by
        have hwi := intBin_natCast.comp
          (listGetDWithInput (hfw0.comp (fst encFL encUnary).fst') (snd encFL encUnary) (0 : ℕ))
        have hsh : ComputableInPolyTime (fun r : (_ × List ℕ) × ℕ ↦
            ((List.range r.1.1.1.1.1.1.2).map fun j ↦
              (r.1.1.1.2.2.getD r.2 []).getD j 0 * (r.1.2.getD j 0 : ℤ)).sum)
            encFLU encIntBin := by
          refine intBin_sum.comp
            (mapWithInput (unary_range' (hfk.comp ((fst encFL encUnary).fst'))) ?_)
          have hGi := listGetDWithInput
            (hfG.comp (((fst encFLU encUnary).fst').fst'))
            ((fst encFLU encUnary).snd') ([] : List ℤ)
          have hGij := listGetDWithInput hGi (snd encFLU encUnary) (0 : ℤ)
          have huj := intBin_natCast.comp
            (listGetDWithInput (((fst encFLU encUnary).fst').snd') (snd encFLU encUnary) (0 : ℕ))
          exact intBin_mul' hGij huj
        exact intBin_toNat.comp
          (intBin_mod' (intBin_add' hwi hsh) (hfΔZ.comp (fst encFL encUnary).fst'))
      have hmap : ComputableInPolyTime
          (fun r : _ × List ℕ ↦ (List.range r.1.1.1.1.1.2).map fun i ↦
            (((r.1.1.2.1.getD i 0 : ℤ) + ((List.range r.1.1.1.1.1.2).map fun j ↦
              (r.1.1.2.2.getD i []).getD j 0 * (r.2.getD j 0 : ℤ)).sum) %
                (r.1.1.1.1.1.1 : ℤ)).toNat)
          encFL (encList encNat) :=
        mapWithInput (unary_range' (hfk.comp (fst encF (encList encNat)))) hinner
      have hw0' := hmap.comp (id'.prod hu0)
      have hG' :=
        reduceUpperTriSafe_poly.comp (hfk.prod (intMatMulList_poly.comp ((hfk.prod hfG).prod hW)))
      exact hcond.ite' ((optionSome encSome).comp (hw0'.prod hG')) (const none)
    exact hfinish.comp (id'.prod (htarget.prod ha))
  have htot : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ModSystemState) × (List ℤ × ℤ) ↦
        if p.1.1.1 == 0 then none
        else Option.elim p.1.2 none fun q ↦
          let Δ := p.1.1.1
          let k := p.1.1.2
          let c := p.2.1
          let rhs := p.2.2
          let w0 := q.1
          let G := q.2
          let cw0 : ℤ := ((List.range k).map fun j ↦ c.getD j 0 * (w0.getD j 0 : ℤ)).sum
          let target : ℕ := ((rhs - cw0) % (Δ : ℤ)).toNat
          let a : List ℕ := (List.range k).map fun col ↦
            let s : ℤ := ((List.range k).map fun i ↦ c.getD i 0 * (G.getD i []).getD col 0).sum
            (s % (Δ : ℤ)).toNat
          let gAll := prefixGcd a Δ k
          if target % gAll == 0 then
            let u0 := backSolveMod a Δ k target
            let W := modKernelMat a Δ k
            let w0' : List ℕ := (List.range k).map fun i ↦
              let shift : ℤ :=
                ((List.range k).map fun j ↦ (G.getD i []).getD j 0 * (u0.getD j 0 : ℤ)).sum
              (((w0.getD i 0 : ℤ) + shift) % (Δ : ℤ)).toNat
            let G' := reduceUpperTriSafe k (intMatMulList k G W)
            some (w0', G')
          else none)
      encIn modSystemStateEnc :=
    ((((fst _ _).fst').fst').beq (const 0)).ite' (const none)
      (optionElimWithInput ((fst _ _).snd') (const none) hbranch)
  refine htot.of_enc_eq fun p ↦ congrArg modSystemStateEnc ?_
  unfold modSystemStepSafe
  by_cases hΔ0 : (p.1.1.1 == 0) = true
  · simp [hΔ0]
  · simp only [hΔ0, Bool.false_eq_true, ↓reduceIte]
    rcases p.1.2 with _ | ⟨w0, G⟩
    · rfl
    · dsimp only [Option.elim]
      simp only [hfold_eq]

/-- `solveModSystemSafe` is computable in polynomial time on multi-tape Turing machines. -/
theorem solveModSystemSafe_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ × ℤ) ↦ solveModSystemSafe p.1 p.2.1 p.2.2)
      modSystemInputEnc modSystemStateEnc := by
  let encIn := modSystemInputEnc
  let encP := encPair encNat encUnary
  let encRow := encPair (encList encIntBin) encIntBin
  have hpar : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ × ℤ) ↦ (p.1, p.2.1))
      encIn encP := (fst _ _).prod ((snd _ _).fst')
  have hlist : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ × ℤ) ↦ p.2.2)
      encIn (encList encRow) := (snd _ _).snd'
  have hId : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ × ℤ) ↦ intIdMatList p.2.1)
      encIn (encList (encList encIntBin)) := by
    refine mapWithInput (unary_range' (snd _ _).fst') ?_
    refine mapWithInput (unary_range' ((fst encIn encUnary).snd').fst') ?_
    have hcond := ((fst (encPair encIn encUnary) encUnary).snd').beq
      (snd (encPair encIn encUnary) encUnary)
    exact hcond.ite' (const (1 : ℤ)) (const (0 : ℤ))
  have hinit : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ × ℤ) ↦
        (some (List.replicate p.2.1 0, intIdMatList p.2.1) : ModSystemState))
      encIn modSystemStateEnc :=
    (optionSome (encPair (encList encNat) (encList (encList encIntBin)))).comp
      ((replicate_const_poly ((snd _ _).fst') (0 : ℕ)).prod hId)
  let inv : (ℕ × ℕ × List (List ℤ × ℤ)) → List (List ℤ × ℤ) → ModSystemState → Prop :=
    fun p consumed st ↦
      (consumed = [] → st = some (List.replicate p.2.1 0, intIdMatList p.2.1)) ∧
      (p.1 = 0 → consumed ≠ [] → st = none) ∧
      (0 < p.1 → st = solveModSystem p.1 p.2.1 consumed ∧
        ∀ w0 G, st = some (w0, G) → G.length = p.2.1 ∧ ∀ row ∈ G, row.length = p.2.1)
  have hfold := foldlWith_spec
    (step := fun (par : ℕ × ℕ) (st : ModSystemState) (row : List ℤ × ℤ) ↦
      modSystemStepSafe par.1 par.2 st row)
    hpar hlist hinit modSystemStepSafe_poly inv
    (fun p ↦ by
      refine ⟨fun _ ↦ rfl, fun _ h ↦ absurd rfl h, fun _ ↦ ⟨rfl, fun w0 G h ↦ ?_⟩⟩
      cases h
      exact intIdMatList_shape p.2.1)
    (fun p consumed st row _ ⟨_, hz, hpos⟩ ↦ by
      refine ⟨fun h ↦ by simp at h, fun hΔ0 _ ↦ by simp [modSystemStepSafe, hΔ0], fun hΔ ↦ ?_⟩
      obtain ⟨hst_eq, hshape⟩ := hpos hΔ
      have hnext :
          modSystemStepSafe p.1 p.2.1 st row = solveModSystem p.1 p.2.1 (consumed ++ [row]) := by
        rw [hst_eq]
        have h1 := solveModSystemSafe_eq (k := p.2.1) hΔ (consumed ++ [row])
        have h2 := solveModSystemSafe_eq (k := p.2.1) hΔ consumed
        unfold solveModSystemSafe at h1 h2
        have hne : (p.1 == 0) = false := by simp [hΔ.ne']
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.foldl_append, List.foldl_cons,
          List.foldl_nil] at h1 h2
        rw [h2] at h1
        exact h1
      refine ⟨hnext, fun w0' G' h' ↦ ?_⟩
      -- Shape of `G'` from `modSystemStepSafe`: `reduceUpperTriSafe` preserves `k × k` shape.
      have hne : (p.1 == 0) = false := by simp [hΔ.ne']
      dsimp only at h'
      unfold modSystemStepSafe at h'
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h'
      rcases st with _ | ⟨w0, G⟩
      · cases h'
      · dsimp only at h'
        split_ifs at h' with hc
        cases h'
        set GW := intMatMulList p.2.1 G _
        have hGW_shape : GW.length = p.2.1 ∧ ∀ r ∈ GW, r.length = p.2.1 :=
          intMatMulList_shape p.2.1 G _
        unfold reduceUpperTriSafe
        split_ifs
        · exact reduceUpperTri_shape p.2.1 GW hGW_shape
        · exact hGW_shape)
    (size := fun p ↦
      let L := (encIn p).length
      1 + (2 * (L * (2 * (L + 1) + 1)) + 1 + L * (2 * (L * (2 * (L + 2) + 1)) + 1)))
    (by growth_poly)
    (fun p consumed st _ ⟨hnil, hz, hpos⟩ ↦ by
      dsimp only
      set L := (encIn p).length
      have hΔL : p.1.size ≤ L := nat_size_le_of_lt_encNat (length_le_encPair_left encNat _ p)
      have hkL : p.2.1 ≤ L := by
        have h1 := (length_le_encPair_left encUnary (encList encRow) p.2).trans
          (length_le_encPair_right encNat (encPair encUnary (encList encRow)) p)
        simpa only [encUnary_apply, List.length_replicate] using h1
      rcases eq_or_ne p.1 0 with hΔ0 | hΔne
      · rcases eq_or_ne consumed [] with rfl | hcn
        · rw [hnil rfl]
          have hw0_enc : (encList encNat (List.replicate p.2.1 0)).length ≤
              L * (2 * (L + 1) + 1) := by
            refine (length_encList_le encNat _ (b := L + 1) fun x hx ↦ ?_).trans ?_
            · simp only [List.mem_replicate] at hx; rw [hx.2, length_encNat_eq]; simp
            · rw [List.length_replicate]; exact Nat.mul_le_mul_right _ hkL
          have hG_enc : (encList (encList encIntBin) (intIdMatList p.2.1)).length ≤
              L * (2 * (L * (2 * (L + 2) + 1)) + 1) := by
            obtain ⟨hGlen, hGrow⟩ := intIdMatList_shape p.2.1
            have hsz : ∀ i < p.2.1, ∀ j < p.2.1,
                (((intIdMatList p.2.1).getD i []).getD j 0).natAbs.size ≤ L + 1 := by
              intro i hi j hj
              rw [intIdMatList_getD p.2.1 hi hj]
              split_ifs <;> simp
            have h1 := encIntMat_length_le hGlen hGrow hsz
            have h2 : p.2.1 * (2 * (p.2.1 * (2 * (L + 1 + 1) + 1)) + 1) ≤
                L * (2 * (L * (2 * (L + 2) + 1)) + 1) := by gcongr
            exact le_trans h1 h2
          rw [encOption_some, List.length_cons, length_encPair]
          dsimp only
          omega
        · rw [hz hΔ0 hcn]; simp [modSystemStateEnc, encOption_none]
      · have hΔ : 0 < p.1 := Nat.pos_of_ne_zero hΔne
        obtain ⟨hst_eq, hshape⟩ := hpos hΔ
        rcases hst : st with _ | ⟨w0, G⟩
        · simp [modSystemStateEnc, encOption_none]
        · obtain ⟨hw0len, hw0bd, _, _, hGbd, _⟩ :=
            (solveModSystem_spec hΔ consumed).1 w0 G (hst_eq ▸ hst)
          obtain ⟨hGlen, hGrow⟩ := hshape w0 G hst
          have hw0_enc : (encList encNat w0).length ≤ L * (2 * (L + 1) + 1) := by
            refine (length_encList_le encNat w0 (b := L + 1) fun x hx ↦ ?_).trans ?_
            · rw [length_encNat_eq]
              exact le_trans (Nat.size_le_size (hw0bd x hx).le) (by omega)
            · rw [hw0len]; exact Nat.mul_le_mul_right _ hkL
          have hG_enc : (encList (encList encIntBin) G).length ≤
              L * (2 * (L * (2 * (L + 2) + 1)) + 1) := by
            have hsz : ∀ i < p.2.1, ∀ j < p.2.1,
                ((G.getD i []).getD j 0).natAbs.size ≤ L + 1 := by
              intro i hi j hj
              obtain ⟨h0, hle⟩ := hGbd ⟨i, hi⟩ ⟨j, hj⟩
              have hna : ((G.getD i []).getD j 0).natAbs ≤ p.1 := by
                change (listToIntMat p.2.1 p.2.1 G ⟨i, hi⟩ ⟨j, hj⟩).natAbs ≤ p.1; omega
              exact le_trans (Nat.size_le_size hna) (by omega)
            have h1 := encIntMat_length_le hGlen hGrow hsz
            have h2 : p.2.1 * (2 * (p.2.1 * (2 * (L + 1 + 1) + 1)) + 1) ≤
                L * (2 * (L * (2 * (L + 2) + 1)) + 1) := by gcongr
            exact le_trans h1 h2
          rw [encOption_some, List.length_cons, length_encPair]
          dsimp only
          omega)
  exact ((fst _ _).beq (const 0)).ite' (const none) hfold.1

end ModSystemPoly

end Papers.arxiv_2409_03681
