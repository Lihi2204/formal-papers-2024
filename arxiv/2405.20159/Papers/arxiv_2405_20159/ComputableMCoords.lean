module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siki Wang, Helen Wong, "Fast Algorithm for
   Multiplication on the Skein Algebra of One-hole Torus", arXiv:2405.20159v2,
   https://arxiv.org/abs/2405.20159, DOI: https://doi.org/10.1080/10586458.2025.2483946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20159.ComputableCoords

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable $\mathcal{M}_T / \mathcal{M}$ Representations, Tables, and Basis Conversions

This module builds computable representations `CompMT R` and `CompM R`, $O(1)$-bucket array
deduplication `dedupMBox` on `(k, s.p, s.q)` boxes, precomputed Chebyshev $C_R(n)$, Pascal
binomial, and $\alpha$-power tables, computable `compSlopeToMT`, `compMTToM`, `compSL2M`, and
`compShiftPeripheral` for Siki Wang and Helen Wong, *Fast Algorithm for Multiplication on the
Skein Algebra of One-hole Torus* (`arXiv:2405.20159v2`).
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Polynomial Matrix
open scoped MatrixGroups

/-! ### 1. Polynomial Subtraction and Computable `CompMT` / `CompM` Lists -/

section CompPolySub

variable {R : Type*} [CommRing R]

private lemma compPolyToPoly_map_neg (q : List R) :
    compPolyToPoly (q.map (-·)) = -compPolyToPoly q := by
  induction q with
  | nil => simp [compPolyToPoly_nil]
  | cons b q ih =>
    rw [List.map_cons, compPolyToPoly_cons, ih, compPolyToPoly_cons,
      Polynomial.C_neg, mul_neg, neg_add]

/-- Trimmed polynomial subtraction in `List R`. -/
def compPolySub [DecidableEq R] (p q : List R) : List R :=
  compPolyTrim (compPolyAddRaw p (q.map (-·)))

@[simp]
theorem compPolyToPoly_sub [DecidableEq R] (p q : List R) :
    compPolyToPoly (compPolySub p q) = compPolyToPoly p - compPolyToPoly q := by
  rw [compPolySub, compPolyToPoly_trim, compPolyToPoly_addRaw, compPolyToPoly_map_neg,
    sub_eq_add_neg]

end CompPolySub

/-- Computable flat $\mathcal{M}_T$-coordinate list. -/
abbrev CompMT (R : Type*) : Type _ :=
  List ((ℕ × HalfPlane) × R)

/-- Computable flat multicurve $\mathcal{M}$-coordinate list. -/
abbrev CompM (R : Type*) : Type _ :=
  List ((ℕ × HalfPlane) × R)

section CompMTMSection

variable {R : Type*} [CommRing R]

/-- Mathematical interpretation of `CompMT R` in `MTCoords R`. -/
noncomputable def compMTToCoords (c : CompMT R) : MTCoords R :=
  (c.map fun x ↦ Finsupp.single x.1 x.2).sum

/-- Mathematical interpretation of `CompM R` in `MCoords R`. -/
noncomputable def compMToCoords (c : CompM R) : MCoords R :=
  (c.map fun x ↦ Finsupp.single x.1 x.2).sum

@[simp]
theorem compMTToCoords_nil : compMTToCoords ([] : CompMT R) = 0 := by
  rw [compMTToCoords]; simp

@[simp]
theorem compMTToCoords_cons (x : (ℕ × HalfPlane) × R) (c : CompMT R) :
    compMTToCoords (x :: c) = Finsupp.single x.1 x.2 + compMTToCoords c := by
  rw [compMTToCoords, List.map_cons, List.sum_cons, compMTToCoords]

@[simp]
theorem compMTToCoords_append (c₁ c₂ : CompMT R) :
    compMTToCoords (c₁ ++ c₂) = compMTToCoords c₁ + compMTToCoords c₂ := by
  rw [compMTToCoords, List.map_append, List.sum_append, compMTToCoords, compMTToCoords]

theorem compMTToCoords_flatten (L : List (CompMT R)) :
    compMTToCoords L.flatten = (L.map compMTToCoords).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

@[simp]
theorem compMToCoords_nil : compMToCoords ([] : CompM R) = 0 := by
  rw [compMToCoords]; simp

@[simp]
theorem compMToCoords_cons (x : (ℕ × HalfPlane) × R) (c : CompM R) :
    compMToCoords (x :: c) = Finsupp.single x.1 x.2 + compMToCoords c := by
  rw [compMToCoords, List.map_cons, List.sum_cons, compMToCoords]

@[simp]
theorem compMToCoords_append (c₁ c₂ : CompM R) :
    compMToCoords (c₁ ++ c₂) = compMToCoords c₁ + compMToCoords c₂ := by
  rw [compMToCoords, List.map_append, List.sum_append, compMToCoords, compMToCoords]

theorem compMToCoords_flatten (L : List (CompM R)) :
    compMToCoords L.flatten = (L.map compMToCoords).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

@[simp]
theorem compMToCoords_map_smul (r : R) (c : CompM R) :
    compMToCoords (c.map fun x ↦ (x.1, r * x.2)) = r • compMToCoords c := by
  induction c with
  | nil => simp
  | cons x c ih =>
    rw [List.map_cons, compMToCoords_cons, ih, compMToCoords_cons, smul_add,
      ← smul_eq_mul, Finsupp.smul_single]

end CompMTMSection

/-! ### 2. Computable `CompSlope → CompMT` Conversion -/

section CompSlopeToMT

variable {R : Type*} [CommRing R]

private def polyToMTHelper [DecidableEq R] (s : HalfPlane) : ℕ → List R → CompMT R
  | _, [] => []
  | k, a :: p =>
    let rest := polyToMTHelper s (k + 1) p
    if a = 0 then rest else ((k, s), a) :: rest

private lemma polyToMTHelper_length_le [DecidableEq R] (s : HalfPlane) (k : ℕ) (p : List R) :
    (polyToMTHelper s k p).length ≤ p.length := by
  induction p generalizing k with
  | nil => simp [polyToMTHelper]
  | cons a p ih =>
    dsimp [polyToMTHelper]
    split_ifs
    · exact (ih (k + 1)).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih (k + 1))

private lemma polyToMTHelper_mem [DecidableEq R] {s : HalfPlane} {k₀ : ℕ} {p : List R}
    {x : (ℕ × HalfPlane) × R} (hx : x ∈ polyToMTHelper s k₀ p) :
    ∃ j < p.length, x.1 = (k₀ + j, s) ∧ x.2 ≠ 0 ∧ p.getD j 0 = x.2 := by
  induction p generalizing k₀ with
  | nil => simp [polyToMTHelper] at hx
  | cons a p ih =>
    dsimp [polyToMTHelper] at hx
    split_ifs at hx with ha0
    · obtain ⟨j, hj, h1, h2, h3⟩ := ih hx
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_, h2, ?_⟩
      · rw [h1]; exact Prod.ext (by omega) rfl
      · simpa using h3
    · rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨0, Nat.zero_lt_succ _, by simp, ha0, by simp⟩
      · obtain ⟨j, hj, h1, h2, h3⟩ := ih hx
        refine ⟨j + 1, Nat.succ_lt_succ hj, ?_, h2, ?_⟩
        · rw [h1]; exact Prod.ext (by omega) rfl
        · simpa using h3

private lemma mtBasisElem_eta_mul (A : Rˣ) (k : ℕ) (s : HalfPlane) :
    eta A * mtBasisElem A (k, s) = mtBasisElem A (k + 1, s) := by
  by_cases hs : s = HalfPlane.zero
  · subst hs; rw [mtBasisElem_zero_slope, mtBasisElem_zero_slope, pow_succ']
  · rw [mtBasisElem_of_ne_zero A _ hs, mtBasisElem_of_ne_zero A _ hs, ← mul_assoc, pow_succ']

private lemma evalSlope_single_mulX (A : Rˣ) (s : HalfPlane) (q : R[X]) :
    evalSlope (R := R) A (Finsupp.single s (Polynomial.X * q)) =
      eta A * evalSlope A (Finsupp.single s q) := by
  rw [← evalMT_slopeToMTCoords, ← evalMT_slopeToMTCoords, ← evalMT_coordMulEta]
  congr 1
  ext ⟨k, s'⟩
  rw [coordMulEta_def]
  rcases k with _ | k
  · have hnot : (0, s') ∉ Set.range (fun idx : ℕ × HalfPlane ↦ (idx.1 + 1, idx.2)) := by
      rintro ⟨idx, h⟩; exact Nat.succ_ne_zero idx.1 (congr_arg Prod.fst h)
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, slopeToMTCoords_apply]
    by_cases hs : s = s' <;> simp [hs]
  · have hmap : Finsupp.mapDomain (fun idx : ℕ × HalfPlane ↦ (idx.1 + 1, idx.2))
        (slopeToMTCoords (Finsupp.single s q)) (k + 1, s') =
        (slopeToMTCoords (Finsupp.single s q)) (k, s') := by
      rw [Finsupp.mapDomain_apply]
      refine (Finsupp.sum_eq_single (k, s') ?_ ?_).trans (by simp)
      · intro idx _ hne
        rw [Finsupp.single_apply, ite_eq_right]
        intro heq; apply hne
        have h1 : idx.1 = k := by have := congr_arg Prod.fst heq; omega
        have h2 : idx.2 = s' := congr_arg Prod.snd heq
        exact Prod.ext h1 h2
      · simp
    rw [hmap, slopeToMTCoords_apply, slopeToMTCoords_apply]
    by_cases hs : s = s' <;> simp [hs]

private lemma evalMT_polyToMTHelper [DecidableEq R] (A : Rˣ) (s : HalfPlane) (k : ℕ)
    (p : List R) :
    evalMT (R := R) A (compMTToCoords (polyToMTHelper s k p)) =
      eta A ^ k * evalSlope A (Finsupp.single s (compPolyToPoly p)) := by
  induction p generalizing k with
  | nil => simp [polyToMTHelper]
  | cons a p ih =>
    have hsplit : evalSlope (R := R) A (Finsupp.single s (compPolyToPoly (a :: p))) =
        a • mtBasisElem A (0, s) +
          eta A * evalSlope A (Finsupp.single s (compPolyToPoly p)) := by
      rw [compPolyToPoly_cons, Finsupp.single_add, evalSlope_add, evalSlope_single_C,
        evalSlope_single_mulX]
    have hstep : eta A ^ k * evalSlope (R := R) A (Finsupp.single s (compPolyToPoly (a :: p))) =
        a • mtBasisElem A (k, s) +
          evalMT A (compMTToCoords (polyToMTHelper s (k + 1) p)) := by
      rw [hsplit, mul_add, Algebra.mul_smul_comm]
      have hpow0 : eta (R := R) A ^ k * mtBasisElem A (0, s) = mtBasisElem A (k, s) := by
        clear hsplit ih
        induction k with
        | zero => simp
        | succ k ihk => rw [pow_succ', mul_assoc, ihk, mtBasisElem_eta_mul]
      rw [hpow0, ← mul_assoc, ← pow_succ, ← ih (k + 1)]
    dsimp [polyToMTHelper]
    split_ifs with ha0
    · rw [hstep, ha0, zero_smul, zero_add]
    · rw [compMTToCoords_cons, evalMT_add, evalMT_single, hstep]

private lemma compMTToCoords_polyToMTHelper [DecidableEq R] (s : HalfPlane) (p : List R) :
    compMTToCoords (polyToMTHelper s 0 p) =
      slopeToMTCoords (Finsupp.single s (compPolyToPoly p)) := by
  have : Nonempty Rˣ := ⟨1⟩
  let A : Rˣ := 1
  apply evalMT_injective A
  rw [evalMT_polyToMTHelper, pow_zero, one_mul, evalMT_slopeToMTCoords]

/-- Computable conversion `CompSlope R → CompMT R`. -/
def compSlopeToMT [DecidableEq R] (c : CompSlope R) : ExecM (CompMT R) := do
  let parts := c.map fun x ↦ polyToMTHelper x.1 0 (compPolyTrim x.2)
  let trimCost := (c.map fun x ↦ x.2.length).sum
  let mt := parts.flatten
  tickCost (mt.length + trimCost + c.length + 1) (mt.length + 1)
  pure mt

theorem compMTToCoords_compSlopeToMT [DecidableEq R] (c : CompSlope R) :
    compMTToCoords (compSlopeToMT c).1 = slopeToMTCoords (compSlopeToCoords c) := by
  rw [compSlopeToMT]
  simp only [execBind_fst, execPure_fst]
  induction c with
  | nil => simp
  | cons x c ih =>
    simp only [List.map_cons, List.flatten_cons, compMTToCoords_append,
      compMTToCoords_polyToMTHelper, compPolyToPoly_trim, compSlopeToCoords_cons,
      slopeToMTCoords_add, ih]

theorem compSlopeToMT_bounded_props [DecidableEq R] {P Q : ℕ} {c : CompSlope R}
    (hnd : (c.map Prod.fst).Nodup) (hbd : BoundedSlopeCoords P Q (compSlopeToCoords c)) :
    (compSlopeToMT c).1.length ≤ c.length * (min P Q / 2 + 1) ∧
      (compSlopeToMT c).2.ops ≤
        c.length * (min P Q / 2 + 1) + (c.map fun x ↦ x.2.length).sum + c.length + 1 ∧
      (compSlopeToMT c).2.space ≤ c.length * (min P Q / 2 + 1) + 1 ∧
      ∀ y ∈ (compSlopeToMT c).1, 2 * y.1.1 + y.1.2.p.natAbs ≤ P ∧
        2 * y.1.1 + y.1.2.q.natAbs ≤ Q := by
  have hbd' := (boundedSlopeCoords_def P Q (compSlopeToCoords c)).mp hbd
  have hpart_len : ∀ x ∈ c, (polyToMTHelper x.1 0 (compPolyTrim x.2)).length ≤ min P Q / 2 + 1 := by
    intro x hx
    have h1 := polyToMTHelper_length_le x.1 0 (compPolyTrim x.2)
    have h2 := compPolyTrim_length_le x.2
    by_cases hp0 : compPolyToPoly x.2 = 0
    · rw [(compPolyTrim_nil_iff x.2).mpr hp0, polyToMTHelper, List.length_nil]
      exact Nat.zero_le _
    · have hc_eq : compSlopeToCoords c x.1 = compPolyToPoly x.2 :=
        compSlopeToCoords_apply_of_nodup hnd hx
      have hs_supp : x.1 ∈ (compSlopeToCoords c).support := by
        rw [Finsupp.mem_support_iff, hc_eq]; exact hp0
      have hdeg_mem : (compPolyToPoly x.2).natDegree ∈ ((compSlopeToCoords c) x.1).support := by
        rw [hc_eq, Polynomial.mem_support_iff]
        exact Polynomial.leadingCoeff_ne_zero.mpr hp0
      obtain ⟨hP, hQ⟩ := hbd' x.1 hs_supp _ hdeg_mem
      have hdeg_le : (compPolyToPoly x.2).natDegree ≤ min P Q / 2 := by omega
      omega
  have hlen : (compSlopeToMT c).1.length ≤ c.length * (min P Q / 2 + 1) := by
    rw [compSlopeToMT]
    simp only [execBind_fst, execPure_fst, List.length_flatten]
    have hsum : (List.map List.length (c.map fun x ↦ polyToMTHelper x.1 0 (compPolyTrim x.2))).sum ≤
        c.length * (min P Q / 2 + 1) := by
      clear hbd hbd' hnd
      induction c with
      | nil => simp
      | cons x c ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have hx := hpart_len x (by simp)
        have ih' := ih (fun y hy ↦ hpart_len y (by simp [hy]))
        omega
    exact hsum
  have hops : (compSlopeToMT c).2.ops =
      (compSlopeToMT c).1.length + (c.map fun x ↦ x.2.length).sum + c.length + 1 := by
    rw [compSlopeToMT]; rfl
  have hsp : (compSlopeToMT c).2.space = (compSlopeToMT c).1.length + 1 := by
    rw [compSlopeToMT]; rfl
  refine ⟨hlen, by omega, by omega, ?_⟩
  intro y hy
  rw [compSlopeToMT] at hy
  simp only [execBind_fst, execPure_fst, List.mem_flatten, List.mem_map] at hy
  rcases hy with ⟨part, ⟨x, hx, rfl⟩, hy_part⟩
  obtain ⟨j, _, hidx, hne0, hgetD⟩ := polyToMTHelper_mem hy_part
  have hcoeff : (compPolyToPoly (compPolyTrim x.2)).coeff (0 + j) ≠ 0 := by
    rw [compPolyToPoly_coeff, zero_add, hgetD]; exact hne0
  have hc_eq : compSlopeToCoords c x.1 = compPolyToPoly x.2 :=
    compSlopeToCoords_apply_of_nodup hnd hx
  have hp0 : compPolyToPoly x.2 ≠ 0 := by
    intro h0
    rw [compPolyToPoly_trim, h0, Polynomial.coeff_zero] at hcoeff
    exact hcoeff rfl
  have hs_supp : x.1 ∈ (compSlopeToCoords c).support := by
    rw [Finsupp.mem_support_iff, hc_eq]; exact hp0
  have hk_supp : 0 + j ∈ ((compSlopeToCoords c) x.1).support := by
    rw [hc_eq, ← compPolyToPoly_trim, Polynomial.mem_support_iff]
    exact hcoeff
  rw [hidx]
  exact hbd' x.1 hs_supp (0 + j) hk_supp

end CompSlopeToMT

/-! ### 3. Precomputed Tables (`compChebyshevTable`, `compPascalTable`, `compPowArray`) -/

section CompTables

private def compChebLoop (R : Type*) [CommRing R] [DecidableEq R] :
    ℕ → ℕ → Array (List R) × List R × List R → ExecM (Array (List R))
  | _, 0, (arr, _, _) => pure arr
  | k, rem + 1, (arr, c0, c1) => do
    let arr' := arr.push c0
    let next := compPolySub (compPolyMulX c1) c0
    tickCost (c1.length + c0.length + 2) (c0.length + 1)
    compChebLoop R (k + 1) rem (arr', c1, next)

/-- Computable precomputation of the rescaled Chebyshev polynomials `Polynomial.Chebyshev.C R k`
for `0 ≤ k ≤ G`, returning an `Array (List R)` of size `G + 1`. -/
def compChebyshevTable (R : Type*) [CommRing R] [DecidableEq R] (G : ℕ) :
    ExecM (Array (List R)) :=
  compChebLoop R 0 (G + 1) (#[], compPolyConst (2 : R), [0, 1])

/-- Fallback single Chebyshev polynomial `Polynomial.Chebyshev.C R n` in `List R`. -/
def compChebyshevPoly (R : Type*) [CommRing R] [DecidableEq R] : ℕ → List R
  | 0 => compPolyConst (2 : R)
  | 1 => [0, 1]
  | n + 2 =>
    let p0 := compChebyshevPoly R n
    let p1 := compChebyshevPoly R (n + 1)
    compPolySub (compPolyMulX p1) p0

theorem compPolyToPoly_chebyshevPoly {R : Type*} [CommRing R] [DecidableEq R] (n : ℕ) :
    compPolyToPoly (compChebyshevPoly R n) = Polynomial.Chebyshev.C R (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · dsimp [compChebyshevPoly]
      rw [compPolyToPoly_const, Polynomial.Chebyshev.C_zero]
      exact map_ofNat (Polynomial.C : R →+* R[X]) 2
    · simp [compChebyshevPoly, compPolyToPoly_cons, Polynomial.Chebyshev.C_one]
    · rw [compChebyshevPoly, compPolyToPoly_sub, compPolyToPoly_mulX,
        ih n (by omega), ih (n + 1) (by omega)]
      push_cast
      rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring, Polynomial.Chebyshev.C_add_two]

theorem compChebyshevPoly_length_le {R : Type*} [CommRing R] [DecidableEq R] (n : ℕ) :
    (compChebyshevPoly R n).length ≤ n + 1 := by
  rcases n with _ | _ | n
  · dsimp [compChebyshevPoly]; exact compPolyConst_length_le (2 : R)
  · simp [compChebyshevPoly]
  · have hn2 : n + 1 + 1 = n + 2 := rfl
    rw [hn2]
    have h1 : (compChebyshevPoly R (n + 2)).length ≤
        (compPolyToPoly (compChebyshevPoly R (n + 2))).natDegree + 1 := by
      rw [compChebyshevPoly, compPolySub]
      calc (compPolyTrim (compPolyAddRaw (compPolyMulX (compChebyshevPoly R (n + 1)))
              ((compChebyshevPoly R n).map (-·)))).length
          ≤ (compPolyToPoly (compPolyAddRaw (compPolyMulX (compChebyshevPoly R (n + 1)))
              ((compChebyshevPoly R n).map (-·)))).natDegree + 1 :=
            compPolyTrim_length_le _
        _ = (compPolyToPoly (compPolySub (compPolyMulX (compChebyshevPoly R (n + 1)))
              (compChebyshevPoly R n))).natDegree + 1 := by
            rw [compPolySub, compPolyToPoly_trim]
    change (compChebyshevPoly R (n + 2)).length ≤
      (compPolyToPoly (compChebyshevPoly R (n + 2))).natDegree + 1 at h1
    rw [compPolyToPoly_chebyshevPoly] at h1
    have h2 := natDegree_chebyshev_C_le R (n + 2)
    omega

private lemma compChebLoop_size {R : Type*} [CommRing R] [DecidableEq R] {k rem : ℕ}
    {st : Array (List R) × List R × List R} (hsz : st.1.size = k) :
    (compChebLoop R k rem st).1.size = k + rem := by
  induction rem generalizing k st with
  | zero => simpa [compChebLoop] using hsz
  | succ rem ih =>
    dsimp only [compChebLoop]
    exact (ih (k := k + 1) (by simp [hsz])).trans (by omega)

theorem compChebyshevTable_size {R : Type*} [CommRing R] [DecidableEq R] (G : ℕ) :
    (compChebyshevTable R G).1.size = G + 1 :=
  (compChebLoop_size (k := 0) (rem := G + 1) rfl).trans (Nat.zero_add _)

private lemma compChebLoop_spec {R : Type*} [CommRing R] [DecidableEq R] (k rem : ℕ)
    (st : Array (List R) × List R × List R)
    (hsz : st.1.size = k)
    (harr : ∀ i (hi : i < k),
      compPolyToPoly (st.1[i]'(hsz ▸ hi)) = Polynomial.Chebyshev.C R (i : ℤ) ∧
        (st.1[i]'(hsz ▸ hi)).length ≤ i + 1)
    (hc0 : compPolyToPoly st.2.1 = Polynomial.Chebyshev.C R (k : ℤ) ∧ st.2.1.length ≤ k + 1)
    (hc1 : compPolyToPoly st.2.2 = Polynomial.Chebyshev.C R ((k + 1 : ℕ) : ℤ) ∧
      st.2.2.length ≤ k + 2) :
    let res := compChebLoop R k rem st
    res.1.size = k + rem ∧
      (∀ i (hi : i < k + rem),
        compPolyToPoly (res.1[i]'(by dsimp only [res]; rw [compChebLoop_size hsz]; omega)) =
          Polynomial.Chebyshev.C R (i : ℤ) ∧
          (res.1[i]'(by dsimp only [res]; rw [compChebLoop_size hsz]; omega)).length ≤ i + 1) ∧
      res.2.ops ≤ rem * (2 * (k + rem) + 6) ∧
      res.2.space ≤ rem * (k + rem + 2) := by
  induction rem generalizing k st with
  | zero =>
    simp only [compChebLoop, execPure_fst, execPure_ops, execPure_space, Nat.add_zero, Nat.zero_mul,
      le_refl, and_true]
    exact ⟨hsz, harr⟩
  | succ rem ih =>
    dsimp only [compChebLoop]
    let c0 := st.2.1
    let c1 := st.2.2
    let arr' := st.1.push c0
    let next := compPolySub (compPolyMulX c1) c0
    have hsz' : arr'.size = k + 1 := by simp [arr', hsz]
    have harr' : ∀ i (hi : i < k + 1),
        compPolyToPoly (arr'[i]'(hsz' ▸ hi)) = Polynomial.Chebyshev.C R (i : ℤ) ∧
          (arr'[i]'(hsz' ▸ hi)).length ≤ i + 1 := by
      intro i hi
      by_cases hik : i < k
      · have hget : arr'[i]'(hsz' ▸ hi) = st.1[i]'(hsz ▸ hik) :=
          Array.getElem_push_lt (hsz ▸ hik)
        rw [hget]
        exact harr i hik
      · have hieq : i = k := by omega
        subst hieq
        have hget : arr'[i]'(hsz' ▸ hi) = c0 := by
          dsimp [arr']
          rw [Array.getElem_push, dite_eq_right (by omega)]
        rw [hget]
        exact hc0
    have hnext_poly : compPolyToPoly next = Polynomial.Chebyshev.C R ((k + 2 : ℕ) : ℤ) := by
      rw [show next = compPolySub (compPolyMulX c1) c0 from rfl,
        compPolyToPoly_sub, compPolyToPoly_mulX, hc1.1, hc0.1]
      push_cast
      rw [Polynomial.Chebyshev.C_add_two]
    have hnext_len : next.length ≤ k + 3 := by
      have h1 : next.length ≤ (compPolyToPoly next).natDegree + 1 := by
        rw [show next = compPolySub (compPolyMulX c1) c0 from rfl, compPolySub]
        calc (compPolyTrim (compPolyAddRaw (compPolyMulX c1) (c0.map (-·)))).length
            ≤ (compPolyToPoly (compPolyAddRaw (compPolyMulX c1) (c0.map (-·)))).natDegree + 1 :=
              compPolyTrim_length_le _
          _ = (compPolyToPoly (compPolySub (compPolyMulX c1) c0)).natDegree + 1 := by
              rw [compPolySub, compPolyToPoly_trim]
      have h2 : (Polynomial.Chebyshev.C R ((k + 2 : ℕ) : ℤ)).natDegree ≤ k + 2 :=
        natDegree_chebyshev_C_le R (k + 2)
      rw [hnext_poly] at h1
      omega
    obtain ⟨h1, h2, h3, h4⟩ := ih (k + 1) (arr', c1, next) hsz' harr' hc1 ⟨hnext_poly, hnext_len⟩
    dsimp only [c0, c1, arr', next] at h1 h3 h4
    refine ⟨by rw [execBind_fst, h1]; omega, fun i hi ↦ h2 i (by omega), ?_, ?_⟩
    · rw [execBind_ops, tickCost_ops]
      have hc0l : st.2.1.length ≤ k + 1 := hc0.2
      have hc1l : st.2.2.length ≤ k + 2 := hc1.2
      have h3' : _ ≤ rem * (2 * (k + (rem + 1)) + 6) := h3.trans_eq (by ring)
      exact (Nat.add_le_add (by omega : st.2.2.length + st.2.1.length + 2 ≤
        2 * (k + (rem + 1)) + 6) h3').trans_eq (by ring)
    · rw [execBind_space, tickCost_space]
      have hc0l : st.2.1.length ≤ k + 1 := hc0.2
      have h4' : _ ≤ rem * (k + (rem + 1) + 2) := h4.trans_eq (by ring)
      exact (Nat.add_le_add (by omega : st.2.1.length + 1 ≤
        k + (rem + 1) + 2) h4').trans_eq (by ring)

theorem compChebyshevTable_spec {R : Type*} [CommRing R] [DecidableEq R] (G : ℕ) :
    let res := compChebyshevTable R G
    res.1.size = G + 1 ∧
      (∀ i (hi : i ≤ G),
        compPolyToPoly (res.1[i]'(by dsimp only [res]; rw [compChebyshevTable_size]; omega)) =
          Polynomial.Chebyshev.C R (i : ℤ) ∧
          (res.1[i]'(by dsimp only [res]; rw [compChebyshevTable_size]; omega)).length ≤ i + 1) ∧
      res.2.ops ≤ 8 * (G + 1) ^ 2 ∧
      res.2.space ≤ 3 * (G + 1) ^ 2 := by
  have hc0 : compPolyToPoly (compPolyConst (2 : R)) = Polynomial.Chebyshev.C R 0 ∧
      (compPolyConst (2 : R)).length ≤ 1 := by
    refine ⟨?_, ?_⟩
    · rw [compPolyToPoly_const, Polynomial.Chebyshev.C_zero]
      exact map_ofNat (Polynomial.C : R →+* R[X]) 2
    · exact compPolyConst_length_le (2 : R)
  have hc1 : compPolyToPoly ([0, 1] : List R) = Polynomial.Chebyshev.C R 1 ∧
      ([0, 1] : List R).length ≤ 2 :=
    ⟨by simp [compPolyToPoly_cons, Polynomial.Chebyshev.C_one], by simp⟩
  have h := compChebLoop_spec 0 (G + 1) (#[], compPolyConst (2 : R), [0, 1]) rfl
    (fun i hi ↦ by omega) hc0 hc1
  unfold compChebyshevTable
  rcases h with ⟨hsz, harr, hops, hsp⟩
  refine ⟨by omega, fun i hi ↦ harr i (by omega), ?_, ?_⟩
  · calc (compChebLoop R 0 (G + 1) (#[], compPolyConst 2, [0, 1])).2.ops
        ≤ (G + 1) * (2 * (0 + (G + 1)) + 6) := hops
      _ ≤ (G + 1) * (8 * (G + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 8 * (G + 1) ^ 2 := by ring
  · calc (compChebLoop R 0 (G + 1) (#[], compPolyConst 2, [0, 1])).2.space
        ≤ (G + 1) * (0 + (G + 1) + 2) := hsp
      _ ≤ (G + 1) * (2 * (G + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (G + 1) * (3 * (G + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * (G + 1) ^ 2 := by ring

private def pascalZipAdd : List ℕ → List ℕ
  | a :: b :: rest => (a + b) :: pascalZipAdd (b :: rest)
  | _ => [1]

private def pascalNextRowList : List ℕ → List ℕ
  | [] => [1]
  | a :: rest => a :: pascalZipAdd (a :: rest)

private lemma pascalZipAdd_length : ∀ l : List ℕ, l ≠ [] →
    (pascalZipAdd l).length = l.length := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a l ih =>
    intro _
    rcases l with _ | ⟨b, rest⟩
    · simp [pascalZipAdd]
    · simp [pascalZipAdd, ih (by simp)]

private lemma pascalZipAdd_getLast? : ∀ l : List ℕ,
    (pascalZipAdd l).getLast? = some 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    rw [pascalZipAdd, List.getLast?_cons]
    simp [pascalZipAdd_getLast? (b :: rest)]

private lemma pascalZipAdd_getD : ∀ (l : List ℕ), l.getLast? = some 1 →
    ∀ i : ℕ, (pascalZipAdd l).getD i 0 = l.getD i 0 + l.getD (i + 1) 0
  | [], h => by simp at h
  | [a], h => fun i ↦ by
    have ha : a = 1 := by simpa using h
    subst ha
    rcases i with _ | i <;> simp [pascalZipAdd]
  | a :: b :: rest, h => fun i ↦ by
    have h' : (b :: rest).getLast? = some 1 := by
      simpa [List.getLast?_cons] using h
    rcases i with _ | i
    · simp [pascalZipAdd]
    · exact pascalZipAdd_getD (b :: rest) h' i

private lemma pascalNextRowList_spec {n : ℕ} {l : List ℕ}
    (hlen : l.length = n + 1) (hl : ∀ j, l.getD j 0 = n.choose j)
    (hlast : l.getLast? = some 1) :
    (pascalNextRowList l).length = n + 2 ∧
      (∀ j, (pascalNextRowList l).getD j 0 = (n + 1).choose j) ∧
      (pascalNextRowList l).getLast? = some 1 := by
  rcases l with _ | ⟨a, rest⟩
  · simp at hlen
  · have hzip_len : (pascalZipAdd (a :: rest)).length = n + 1 := by
      rw [pascalZipAdd_length _ (by simp)]; exact hlen
    have ha : a = 1 := by
      have := hl 0
      simpa using this
    refine ⟨by simp [pascalNextRowList, hzip_len], ?_, ?_⟩
    · intro j
      rcases j with _ | j
      · simp [pascalNextRowList, ha]
      · simp only [pascalNextRowList, List.getD_cons_succ]
        rw [pascalZipAdd_getD (a :: rest) hlast j, hl j, hl (j + 1), Nat.choose_succ_succ]
    · rw [pascalNextRowList, List.getLast?_cons]
      simp [pascalZipAdd_getLast? (a :: rest)]

private def compPascalLoop : ℕ → ℕ → Array (Array ℕ) × List ℕ → ExecM (Array (Array ℕ))
  | _, 0, (arr, _) => pure arr
  | k, rem + 1, (arr, row) => do
    let arr' := arr.push row.toArray
    let next := pascalNextRowList row
    tickCost (row.length + 1) (row.length + 1)
    compPascalLoop (k + 1) rem (arr', next)

/-- Computable precomputation of Pascal's triangle rows `0 .. K`. -/
def compPascalTable (K : ℕ) : ExecM (Array (Array ℕ)) :=
  compPascalLoop 0 (K + 1) (#[], [1])

private lemma compPascalLoop_size {k rem : ℕ} {st : Array (Array ℕ) × List ℕ}
    (hsz : st.1.size = k) :
    (compPascalLoop k rem st).1.size = k + rem := by
  induction rem generalizing k st with
  | zero => simpa [compPascalLoop] using hsz
  | succ rem ih =>
    dsimp only [compPascalLoop]
    exact (ih (k := k + 1) (by simp [hsz])).trans (by omega)

theorem compPascalTable_size (K : ℕ) : (compPascalTable K).1.size = K + 1 :=
  (compPascalLoop_size (k := 0) (rem := K + 1) rfl).trans (Nat.zero_add _)

private lemma compPascalLoop_spec (k rem : ℕ) (st : Array (Array ℕ) × List ℕ)
    (hsz : st.1.size = k)
    (harr : ∀ m (hm : m < k), (st.1[m]'(hsz ▸ hm)).size = m + 1 ∧
      ∀ j (hj : j < (st.1[m]'(hsz ▸ hm)).size), (st.1[m]'(hsz ▸ hm))[j]'hj = m.choose j)
    (hrow_len : st.2.length = k + 1)
    (hrow_ch : ∀ j, st.2.getD j 0 = k.choose j)
    (hrow_last : st.2.getLast? = some 1) :
    let res := compPascalLoop k rem st
    res.1.size = k + rem ∧
      (∀ m (hm : m < k + rem),
        (res.1[m]'(by dsimp only [res]; rw [compPascalLoop_size hsz]; omega)).size = m + 1 ∧
        ∀ j (hj : j < (res.1[m]'(by dsimp only [res]; rw [compPascalLoop_size hsz]; omega)).size),
          (res.1[m]'(by dsimp only [res]; rw [compPascalLoop_size hsz]; omega))[j]'hj =
            m.choose j) ∧
      res.2.ops ≤ rem * (k + rem + 1) ∧
      res.2.space ≤ rem * (k + rem + 1) := by
  induction rem generalizing k st with
  | zero =>
    simp only [compPascalLoop, execPure_fst, execPure_ops, execPure_space, Nat.add_zero,
      Nat.zero_mul, le_refl, and_true]
    exact ⟨hsz, harr⟩
  | succ rem ih =>
    dsimp only [compPascalLoop]
    let row := st.2
    let arr' := st.1.push row.toArray
    let next := pascalNextRowList row
    have hsz' : arr'.size = k + 1 := by simp [arr', hsz]
    have harr' : ∀ m (hm : m < k + 1), (arr'[m]'(hsz' ▸ hm)).size = m + 1 ∧
        ∀ j (hj : j < (arr'[m]'(hsz' ▸ hm)).size),
          (arr'[m]'(hsz' ▸ hm))[j]'hj = m.choose j := by
      intro m hm
      by_cases hmk : m < k
      · have hget : arr'[m]'(hsz' ▸ hm) = st.1[m]'(hsz ▸ hmk) :=
          Array.getElem_push_lt (hsz ▸ hmk)
        refine ⟨by rw [hget]; exact (harr m hmk).1, fun j hj ↦ ?_⟩
        have hj' : j < (st.1[m]'(hsz ▸ hmk)).size := by rw [← hget]; exact hj
        simpa [hget] using (harr m hmk).2 j hj'
      · have hmeq : m = k := by omega
        subst hmeq
        have hget : arr'[m]'(hsz' ▸ hm) = row.toArray := by
          dsimp [arr']
          rw [Array.getElem_push, dite_eq_right (by omega)]
        have hsz_row : (arr'[m]'(hsz' ▸ hm)).size = row.length := by rw [hget]; simp
        refine ⟨by rw [hsz_row, hrow_len], fun j hj ↦ ?_⟩
        have hj' : j < row.length := hsz_row ▸ hj
        have hgetD : row.getD j 0 = row[j]'hj' := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
        simpa [hget, List.getElem_toArray, ← hgetD] using hrow_ch j
    obtain ⟨hn_len, hn_ch, hn_last⟩ := pascalNextRowList_spec hrow_len hrow_ch hrow_last
    obtain ⟨h1, h2, h3, h4⟩ := ih (k + 1) (arr', next) hsz' harr' hn_len hn_ch hn_last
    dsimp only [row, arr', next] at h1 h3 h4
    refine ⟨by rw [execBind_fst, h1]; omega, fun m hm ↦ h2 m (by omega), ?_, ?_⟩
    · rw [execBind_ops, tickCost_ops]
      have h3' : _ ≤ rem * (k + (rem + 1) + 1) := h3.trans_eq (by ring)
      exact (Nat.add_le_add (by omega : st.2.length + 1 ≤ k + (rem + 1) + 1) h3').trans_eq (by ring)
    · rw [execBind_space, tickCost_space]
      have h4' : _ ≤ rem * (k + (rem + 1) + 1) := h4.trans_eq (by ring)
      exact (Nat.add_le_add (by omega : st.2.length + 1 ≤ k + (rem + 1) + 1) h4').trans_eq (by ring)

theorem compPascalTable_spec (K : ℕ) :
    let res := compPascalTable K
    res.1.size = K + 1 ∧
      (∀ m (hm : m ≤ K),
        (res.1[m]'(by dsimp only [res]; rw [compPascalTable_size]; omega)).size = m + 1 ∧
        ∀ j (hj : j < (res.1[m]'(by dsimp only [res]; rw [compPascalTable_size]; omega)).size),
          (res.1[m]'(by dsimp only [res]; rw [compPascalTable_size]; omega))[j]'hj =
            m.choose j) ∧
      res.2.ops ≤ (K + 1) * (K + 2) ∧
      res.2.space ≤ (K + 1) * (K + 2) := by
  have h := compPascalLoop_spec 0 (K + 1) (#[], [1]) rfl (fun _ hm ↦ by omega) rfl
    (fun j ↦ by rcases j with _ | j <;> simp) rfl
  unfold compPascalTable
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨by omega, fun m hm ↦ h2 m (by omega), ?_, ?_⟩
  · exact h3.trans (by ring_nf; rfl)
  · exact h4.trans (by ring_nf; rfl)

section CompPow

variable {R : Type*} [CommRing R]

private def compPowLoop (r : R) : ℕ → ℕ → Array R × R → ExecM (Array R)
  | _, 0, (arr, _) => pure arr
  | k, rem + 1, (arr, cur) => do
    tickCost 1 1
    compPowLoop r (k + 1) rem (arr.push cur, cur * r)

/-- Computable precomputation of powers `r ^ 0, ..., r ^ K`. -/
def compPowArray (r : R) (K : ℕ) : ExecM (Array R) :=
  compPowLoop r 0 (K + 1) (#[], 1)

private lemma compPowLoop_size {r : R} {k rem : ℕ} {st : Array R × R}
    (hsz : st.1.size = k) :
    (compPowLoop r k rem st).1.size = k + rem := by
  induction rem generalizing k st with
  | zero => simpa [compPowLoop] using hsz
  | succ rem ih =>
    dsimp only [compPowLoop]
    exact (ih (k := k + 1) (by simp [hsz])).trans (by omega)

theorem compPowArray_size (r : R) (K : ℕ) : (compPowArray r K).1.size = K + 1 :=
  (compPowLoop_size (k := 0) (rem := K + 1) rfl).trans (Nat.zero_add _)

private lemma compPowLoop_spec (r : R) (k rem : ℕ) (st : Array R × R)
    (hsz : st.1.size = k)
    (harr : ∀ m (hm : m < k), st.1[m]'(hsz ▸ hm) = r ^ m)
    (hcur : st.2 = r ^ k) :
    let res := compPowLoop r k rem st
    res.1.size = k + rem ∧
      (∀ m (hm : m < k + rem),
        res.1[m]'(by dsimp only [res]; rw [compPowLoop_size hsz]; omega) = r ^ m) ∧
      res.2.ops ≤ rem ∧ res.2.space ≤ rem := by
  induction rem generalizing k st with
  | zero =>
    simp only [compPowLoop, execPure_fst, execPure_ops, execPure_space, Nat.add_zero, le_refl,
      and_true]
    exact ⟨hsz, harr⟩
  | succ rem ih =>
    dsimp only [compPowLoop]
    let arr' := st.1.push st.2
    have hsz' : arr'.size = k + 1 := by simp [arr', hsz]
    have harr' : ∀ m (hm : m < k + 1), arr'[m]'(hsz' ▸ hm) = r ^ m := by
      intro m hm
      by_cases hmk : m < k
      · rw [Array.getElem_push_lt (hsz ▸ hmk)]; exact harr m hmk
      · have hmeq : m = k := by omega
        subst hmeq
        dsimp [arr']
        rw [Array.getElem_push, dite_eq_right (by omega)]
        exact hcur
    obtain ⟨h1, h2, h3, h4⟩ := ih (k + 1) (arr', st.2 * r) hsz' harr' (by rw [hcur, pow_succ])
    dsimp only [arr'] at h1 h3 h4
    refine ⟨by rw [execBind_fst, h1]; omega, fun m hm ↦ h2 m (by omega), ?_, ?_⟩
    · rw [execBind_ops, tickCost_ops]; exact (Nat.add_le_add_left h3 1).trans_eq (by omega)
    · rw [execBind_space, tickCost_space]; exact (Nat.add_le_add_left h4 1).trans_eq (by omega)

theorem compPowArray_spec (r : R) (K : ℕ) :
    let res := compPowArray r K
    res.1.size = K + 1 ∧
      (∀ m (hm : m ≤ K),
        res.1[m]'(by dsimp only [res]; rw [compPowArray_size]; omega) = r ^ m) ∧
      res.2.ops ≤ K + 1 ∧ res.2.space ≤ K + 1 := by
  have h := compPowLoop_spec r 0 (K + 1) (#[], 1) rfl (fun _ hm ↦ by omega) (pow_zero r).symm
  unfold compPowArray
  exact ⟨by omega, fun m hm ↦ h.2.1 m (by omega), by simpa using h.2.2.1,
    by simpa using h.2.2.2⟩

end CompPow

end CompTables

/-! ### 4. Computable `O(1)`-Bucket Array Deduplication `dedupMBox` on `CompM R` -/

section DedupMBox

variable {R : Type*} [CommRing R]

/-- Box membership test for `MCoords`: `k ≤ K`, `0 ≤ s.p ≤ P`, `-Q ≤ s.q ≤ Q`. -/
def inMBox (K P Q : ℕ) (idx : ℕ × HalfPlane) : Bool :=
  decide (idx.1 ≤ K ∧ 0 ≤ idx.2.p ∧ idx.2.p ≤ (P : ℤ) ∧ -(Q : ℤ) ≤ idx.2.q ∧ idx.2.q ≤ (Q : ℤ))

theorem inMBox_iff (K P Q : ℕ) (idx : ℕ × HalfPlane) :
    inMBox K P Q idx = true ↔
      idx.1 ≤ K ∧ 0 ≤ idx.2.p ∧ idx.2.p ≤ (P : ℤ) ∧ -(Q : ℤ) ≤ idx.2.q ∧ idx.2.q ≤ (Q : ℤ) := by
  simp [inMBox]

private def mBoxIndex (P Q : ℕ) (idx : ℕ × HalfPlane) : ℕ :=
  idx.1 * ((P + 1) * (2 * Q + 1)) + idx.2.p.toNat * (2 * Q + 1) + (idx.2.q + (Q : ℤ)).toNat

private lemma mBoxIndex_lt {K P Q : ℕ} {idx : ℕ × HalfPlane} (h : inMBox K P Q idx = true) :
    mBoxIndex P Q idx < (K + 1) * ((P + 1) * (2 * Q + 1)) := by
  simp only [inMBox, decide_eq_true_eq] at h
  rcases h with ⟨hk, hp0, hpP, hq0, hqQ⟩
  set sq : ℕ := 2 * Q + 1
  set ss : ℕ := (P + 1) * sq
  have hi : idx.2.p.toNat < P + 1 := by omega
  have hj : (idx.2.q + (Q : ℤ)).toNat < sq := by omega
  have hk' : idx.1 < K + 1 := by omega
  have hsub : idx.2.p.toNat * sq + (idx.2.q + (Q : ℤ)).toNat < ss := by
    calc idx.2.p.toNat * sq + (idx.2.q + (Q : ℤ)).toNat
        < idx.2.p.toNat * sq + sq := Nat.add_lt_add_left hj _
      _ = (idx.2.p.toNat + 1) * sq := by ring
      _ ≤ (P + 1) * sq := Nat.mul_le_mul_right sq (by omega)
  calc mBoxIndex P Q idx
      = idx.1 * ss + (idx.2.p.toNat * sq + (idx.2.q + (Q : ℤ)).toNat) := by
        dsimp [mBoxIndex]; ring
    _ < idx.1 * ss + ss := Nat.add_lt_add_left hsub _
    _ = (idx.1 + 1) * ss := by ring
    _ ≤ (K + 1) * ss := Nat.mul_le_mul_right ss hk'

private lemma mBoxIndex_inj {K P Q k i j : ℕ} (_hk : k < K + 1) (hi : i < P + 1)
    (hj : j < 2 * Q + 1) {idx : ℕ × HalfPlane} (h : inMBox K P Q idx = true)
    (heq : k * ((P + 1) * (2 * Q + 1)) + i * (2 * Q + 1) + j = mBoxIndex P Q idx) :
    k = idx.1 ∧ (i : ℤ) = idx.2.p ∧ (j : ℤ) - (Q : ℤ) = idx.2.q := by
  simp only [inMBox, decide_eq_true_eq] at h
  rcases h with ⟨hk', hp0, hpP, hq0, hqQ⟩
  set sq : ℕ := 2 * Q + 1
  set ss : ℕ := (P + 1) * sq
  set i₀ : ℕ := idx.2.p.toNat
  set j₀ : ℕ := (idx.2.q + (Q : ℤ)).toNat
  have hi₀ : i₀ < P + 1 := by omega
  have hj₀ : j₀ < sq := by omega
  have heq' : k * ss + (i * sq + j) = idx.1 * ss + (i₀ * sq + j₀) := by
    dsimp [mBoxIndex, i₀, j₀, ss, sq] at heq ⊢; omega
  have hsub1 : i * sq + j < ss := by
    calc i * sq + j < i * sq + sq := Nat.add_lt_add_left hj _
      _ = (i + 1) * sq := by ring
      _ ≤ (P + 1) * sq := Nat.mul_le_mul_right sq hi
  have hsub2 : i₀ * sq + j₀ < ss := by
    calc i₀ * sq + j₀ < i₀ * sq + sq := Nat.add_lt_add_left hj₀ _
      _ = (i₀ + 1) * sq := by ring
      _ ≤ (P + 1) * sq := Nat.mul_le_mul_right sq hi₀
  have hmod1 := congr_arg (· % ss) heq'
  have hdiv1 := congr_arg (· / ss) heq'
  rw [Nat.add_comm (k * ss), Nat.add_comm (idx.1 * ss),
    Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hsub1, Nat.mod_eq_of_lt hsub2] at hmod1
  have hk_eq : k = idx.1 := by
    have hss_pos : 0 < ss := Nat.mul_pos (Nat.succ_pos P) (by omega)
    rw [Nat.add_comm (k * ss), Nat.add_comm (idx.1 * ss),
      Nat.add_mul_div_right _ _ hss_pos, Nat.add_mul_div_right _ _ hss_pos,
      Nat.div_eq_of_lt hsub1, Nat.div_eq_of_lt hsub2, zero_add, zero_add] at hdiv1
    exact hdiv1
  have hmod2 := congr_arg (· % sq) hmod1
  have hdiv2 := congr_arg (· / sq) hmod1
  rw [Nat.add_comm (i * sq), Nat.add_comm (i₀ * sq),
    Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj₀] at hmod2
  have hi_eq : i = i₀ := by
    have hsq_pos : 0 < sq := by omega
    rw [Nat.add_comm (i * sq), Nat.add_comm (i₀ * sq),
      Nat.add_mul_div_right _ _ hsq_pos, Nat.add_mul_div_right _ _ hsq_pos,
      Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj₀, zero_add, zero_add] at hdiv2
    exact hdiv2
  refine ⟨hk_eq, ?_, ?_⟩ <;> omega

private noncomputable def mBoxArrayEval (K P Q : ℕ)
    (arr : Array R) : MCoords R :=
  ∑ k ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (P + 1), ∑ j ∈ Finset.range (2 * Q + 1),
    if h : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ)) then
      Finsupp.single (k, ⟨(i : ℤ), (j : ℤ) - (Q : ℤ), h⟩)
        (arr.getD (k * ((P + 1) * (2 * Q + 1)) + i * (2 * Q + 1) + j) 0)
    else 0

private lemma mBoxArrayEval_replicate (K P Q : ℕ) :
    mBoxArrayEval K P Q (Array.replicate ((K + 1) * ((P + 1) * (2 * Q + 1))) (0 : R)) = 0 := by
  rw [mBoxArrayEval]
  refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun i hi ↦
    Finset.sum_eq_zero fun j hj ↦ ?_
  split_ifs
  · have hget : (Array.replicate ((K + 1) * ((P + 1) * (2 * Q + 1))) (0 : R)).getD
        (k * ((P + 1) * (2 * Q + 1)) + i * (2 * Q + 1) + j) 0 = 0 := by
      simp [Array.getD]
    rw [hget, Finsupp.single_zero]
  · rfl

private lemma array_getD_set_m {α : Type*} (arr : Array α) (k : ℕ) (v : α) (hk : k < arr.size)
    (d : α) (k' : ℕ) :
    (arr.set k v hk).getD k' d = if k' = k then v else arr.getD k' d := by
  simp only [Array.getD]
  by_cases hkk' : k' = k
  · subst hkk'
    have hlt' : k' < (arr.set k' v hk).size := by simpa using hk
    rw [dite_eq_left hlt', ite_eq_left rfl]
    exact Array.getElem_set_self hk
  · rw [ite_eq_right hkk']
    by_cases hlt : k' < arr.size
    · have hlt' : k' < (arr.set k v hk).size := by simpa using hlt
      rw [dite_eq_left hlt, dite_eq_left hlt']
      exact Array.getElem_set_ne hk hlt (Ne.symm hkk')
    · have hlt' : ¬(k' < (arr.set k v hk).size) := by simpa using hlt
      rw [dite_eq_right hlt, dite_eq_right hlt']

private lemma mBoxArrayEval_add (K P Q : ℕ)
    (arr : Array R) (hsz : arr.size = (K + 1) * ((P + 1) * (2 * Q + 1)))
    (idx : ℕ × HalfPlane) (hidx : inMBox K P Q idx = true) (r : R) :
    let m := mBoxIndex P Q idx
    let hm : m < arr.size := hsz ▸ mBoxIndex_lt hidx
    mBoxArrayEval K P Q (arr.set m ((arr[m]'hm) + r) hm) =
      mBoxArrayEval K P Q arr + Finsupp.single idx r := by
  intro m hm
  rw [mBoxArrayEval, mBoxArrayEval]
  set sq := 2 * Q + 1
  set ss := (P + 1) * sq
  have hbox : idx.1 ≤ K ∧ 0 ≤ idx.2.p ∧ idx.2.p ≤ (P : ℤ) ∧
      -(Q : ℤ) ≤ idx.2.q ∧ idx.2.q ≤ (Q : ℤ) := by
    simpa [inMBox] using hidx
  set k₀ : ℕ := idx.1
  set i₀ : ℕ := idx.2.p.toNat
  set j₀ : ℕ := (idx.2.q + (Q : ℤ)).toNat
  have hk₀ : k₀ ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have hi₀ : i₀ ∈ Finset.range (P + 1) := Finset.mem_range.mpr (by omega)
  have hj₀ : j₀ ∈ Finset.range sq := Finset.mem_range.mpr (by omega)
  have hm_eq : m = k₀ * ss + i₀ * sq + j₀ := rfl
  have hsingle : ∀ k ∈ Finset.range (K + 1), ∀ i ∈ Finset.range (P + 1),
      ∀ j ∈ Finset.range sq,
      (if h : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ)) then
        Finsupp.single (k, ⟨(i : ℤ), (j : ℤ) - (Q : ℤ), h⟩)
          ((arr.set m ((arr[m]'hm) + r) hm).getD (k * ss + i * sq + j) 0)
       else 0) =
      (if h : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ)) then
        Finsupp.single (k, ⟨(i : ℤ), (j : ℤ) - (Q : ℤ), h⟩) (arr.getD (k * ss + i * sq + j) 0)
       else 0) +
      (if k = k₀ ∧ i = i₀ ∧ j = j₀ then Finsupp.single idx r else 0) := by
    intro k hk i hi j hj
    have hk_lt := Finset.mem_range.mp hk
    have hi_lt := Finset.mem_range.mp hi
    have hj_lt := Finset.mem_range.mp hj
    rw [array_getD_set_m]
    by_cases hmatch : k * ss + i * sq + j = m
    · obtain ⟨hk_eq, hip, hjq⟩ := mBoxIndex_inj hk_lt hi_lt hj_lt hidx hmatch
      have hi_eq : i = i₀ := by dsimp [i₀]; omega
      have hj_eq : j = j₀ := by dsimp [j₀]; omega
      have hs_eq : (⟨(i : ℤ), (j : ℤ) - (Q : ℤ), by rw [hip, hjq]; exact idx.2.hpq⟩ : HalfPlane) =
          idx.2 := HalfPlane.ext hip hjq
      have hidx_eq : (k, (⟨(i : ℤ), (j : ℤ) - (Q : ℤ), by rw [hip, hjq]; exact idx.2.hpq⟩ :
          HalfPlane)) = idx := Prod.ext hk_eq hs_eq
      have hhalf : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ)) := by
        rw [hip, hjq]; exact idx.2.hpq
      rw [dite_eq_left hhalf, dite_eq_left hhalf, ite_eq_left hmatch,
        ite_eq_left ⟨hk_eq, hi_eq, hj_eq⟩]
      have hget : arr.getD (k * ss + i * sq + j) 0 = arr[m]'hm := by
        simp [Array.getD, hmatch, hm]
      rw [hget, hidx_eq, Finsupp.single_add]
    · have hne : ¬(k = k₀ ∧ i = i₀ ∧ j = j₀) := by
        rintro ⟨rfl, rfl, rfl⟩; exact hmatch hm_eq.symm
      rw [ite_eq_right hmatch, ite_eq_right hne, add_zero]
  rw [Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i hi ↦
    Finset.sum_congr rfl fun j hj ↦ hsingle k hk i hi j hj]
  simp only [Finset.sum_add_distrib]
  congr 1
  have h1 : ∀ k ∈ Finset.range (K + 1), ∀ i ∈ Finset.range (P + 1),
      (∑ j ∈ Finset.range sq,
        if k = k₀ ∧ i = i₀ ∧ j = j₀ then Finsupp.single idx r else 0) =
      if k = k₀ ∧ i = i₀ then Finsupp.single idx r else 0 := by
    intro k _ i _
    by_cases hki : k = k₀ ∧ i = i₀
    · rw [ite_eq_left hki]
      have heq : (fun j ↦ if k = k₀ ∧ i = i₀ ∧ j = j₀ then Finsupp.single idx r else 0) =
          (fun j ↦ if j = j₀ then Finsupp.single idx r else 0) := by
        ext j; simp [hki.1, hki.2]
      rw [heq]; simp [hj₀]
    · rw [ite_eq_right hki]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ite_eq_right (fun h ↦ hki ⟨h.1, h.2.1⟩)]
  have h2 : ∀ k ∈ Finset.range (K + 1),
      (∑ i ∈ Finset.range (P + 1), if k = k₀ ∧ i = i₀ then Finsupp.single idx r else 0) =
      if k = k₀ then Finsupp.single idx r else 0 := by
    intro k _
    by_cases hk : k = k₀
    · subst hk; simp [hi₀]
    · simp [hk]
  have hsum_eq :
      (∑ k ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (P + 1), ∑ j ∈ Finset.range sq,
        if k = k₀ ∧ i = i₀ ∧ j = j₀ then Finsupp.single idx r else 0) =
      ∑ k ∈ Finset.range (K + 1), if k = k₀ then Finsupp.single idx r else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_congr rfl fun i hi ↦ h1 k hk i hi]
    exact h2 k hk
  rw [hsum_eq]
  simp [hk₀]

private def readMBoxRow [DecidableEq R] (P Q k i : ℕ) (arr : Array R) : CompM R :=
  let sq := 2 * Q + 1
  let ss := (P + 1) * sq
  (List.range sq).foldr (fun (j : ℕ) (acc : CompM R) ↦
    let v := arr.getD (k * ss + i * sq + j) 0
    if v = 0 then acc
    else
      let qZ : ℤ := (j : ℤ) - (Q : ℤ)
      if h : IsHalfPlane (i : ℤ) qZ then ((k, ⟨(i : ℤ), qZ, h⟩), v) :: acc
      else acc) []

private lemma compMToCoords_readMBoxRow [DecidableEq R] (P Q k i : ℕ) (arr : Array R) :
    compMToCoords (readMBoxRow P Q k i arr) =
      ∑ j ∈ Finset.range (2 * Q + 1),
        if h : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ)) then
          Finsupp.single (k, ⟨(i : ℤ), (j : ℤ) - (Q : ℤ), h⟩)
            (arr.getD (k * ((P + 1) * (2 * Q + 1)) + i * (2 * Q + 1) + j) 0)
        else 0 := by
  rw [readMBoxRow]
  set sq := 2 * Q + 1
  set ss := (P + 1) * sq
  have hfold : ∀ (l : List ℕ),
      compMToCoords (l.foldr (fun (j : ℕ) (acc : CompM R) ↦
        let v := arr.getD (k * ss + i * sq + j) 0
        if v = 0 then acc
        else
          let qZ : ℤ := (j : ℤ) - (Q : ℤ)
          if h : IsHalfPlane (i : ℤ) qZ then ((k, ⟨(i : ℤ), qZ, h⟩), v) :: acc
          else acc) []) =
      (l.map fun (j : ℕ) ↦
        if h : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ)) then
          Finsupp.single (k, ⟨(i : ℤ), (j : ℤ) - (Q : ℤ), h⟩)
            (arr.getD (k * ss + i * sq + j) 0)
        else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons]
      dsimp only
      by_cases hv0 : arr.getD (k * ss + i * sq + j) 0 = 0
      · rw [ite_eq_left hv0, ih, hv0]
        simp
      · rw [ite_eq_right hv0]
        by_cases hhalf : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ))
        · rw [dite_eq_left hhalf, dite_eq_left hhalf, compMToCoords_cons, ih]
        · rw [dite_eq_right hhalf, dite_eq_right hhalf, ih, zero_add]
  rw [hfold, ← List.sum_toFinset _ List.nodup_range]
  simp [List.toFinset_range]

private lemma readMBoxRow_length_le [DecidableEq R] (P Q k i : ℕ) (arr : Array R) :
    (readMBoxRow P Q k i arr).length ≤ 2 * Q + 1 := by
  rw [readMBoxRow]
  set sq := 2 * Q + 1
  set ss := (P + 1) * sq
  have hfold : ∀ (l : List ℕ),
      (l.foldr (fun (j : ℕ) (acc : CompM R) ↦
        let v := arr.getD (k * ss + i * sq + j) 0
        if v = 0 then acc
        else
          let qZ : ℤ := (j : ℤ) - (Q : ℤ)
          if h : IsHalfPlane (i : ℤ) qZ then ((k, ⟨(i : ℤ), qZ, h⟩), v) :: acc
          else acc) []).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.foldr_cons, List.length_cons]
      dsimp only at ih ⊢
      by_cases hv0 : arr.getD (k * ss + i * sq + j) 0 = 0
      · rw [ite_eq_left hv0]; omega
      · rw [ite_eq_right hv0]
        by_cases hhalf : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ))
        · rw [dite_eq_left hhalf, List.length_cons]; omega
        · rw [dite_eq_right hhalf]; omega
  exact (hfold (List.range sq)).trans (by simp [sq])

private lemma list_flatMap_eq_m {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

private def foldMBox (K P Q : ℕ) (c : CompM R) :
    { a : Array R // a.size = (K + 1) * ((P + 1) * (2 * Q + 1)) } × CompM R :=
  let initArr : { a : Array R // a.size = (K + 1) * ((P + 1) * (2 * Q + 1)) } :=
    ⟨Array.replicate ((K + 1) * ((P + 1) * (2 * Q + 1))) 0, Array.size_replicate⟩
  c.foldl (fun (st : { a : Array R // a.size = (K + 1) * ((P + 1) * (2 * Q + 1)) } × CompM R)
      (x : (ℕ × HalfPlane) × R) ↦
    if hx : inMBox K P Q x.1 = true then
      let m := mBoxIndex P Q x.1
      have hm : m < st.1.1.size := by rw [st.1.2]; exact mBoxIndex_lt hx
      (⟨st.1.1.set m ((st.1.1[m]'hm) + x.2) hm, by simp [st.1.2]⟩, st.2)
    else
      (st.1, x :: st.2)) (initArr, [])

/-- Computable $O((K + 1)(P + 1)(2Q + 1) + |c|)$ deduplication of `c : CompM R`.
Terms outside `[0, K] × [0, P] × [-Q, Q]` are kept in an overflow list for unconditional
exactness. -/
def dedupMBox [DecidableEq R] (K P Q : ℕ) (c : CompM R) : ExecM (CompM R) := do
  let boxSize := (K + 1) * ((P + 1) * (2 * Q + 1))
  let acc := foldMBox K P Q c
  let rows := (List.range (K + 1)).flatMap fun k ↦
    (List.range (P + 1)).flatMap fun i ↦ readMBoxRow P Q k i acc.1.1
  tickCost (c.length + boxSize + 1) (boxSize + 1)
  pure (rows ++ acc.2)

theorem compMToCoords_dedupMBox [DecidableEq R] (K P Q : ℕ) (c : CompM R) :
    compMToCoords (dedupMBox K P Q c).1 = compMToCoords c := by
  unfold dedupMBox foldMBox
  dsimp only
  simp only [execBind_fst, execPure_fst]
  set boxSize := (K + 1) * ((P + 1) * (2 * Q + 1))
  let inv (st : { a : Array R // a.size = boxSize } × CompM R) : MCoords R :=
    mBoxArrayEval K P Q st.1.1 + compMToCoords st.2
  have hfold : ∀ (l : List ((ℕ × HalfPlane) × R))
      (st0 : { a : Array R // a.size = boxSize } × CompM R),
      inv (l.foldl (fun (st : { a : Array R // a.size = boxSize } × CompM R)
          (x : (ℕ × HalfPlane) × R) ↦
        if hx : inMBox K P Q x.1 = true then
          let m := mBoxIndex P Q x.1
          have hm : m < st.1.1.size := by rw [st.1.2]; exact mBoxIndex_lt hx
          (⟨st.1.1.set m ((st.1.1[m]'hm) + x.2) hm, by simp [st.1.2]⟩, st.2)
        else
          (st.1, x :: st.2)) st0) = inv st0 + compMToCoords l := by
    intro l
    induction l with
    | nil => intro st0; simp
    | cons x l ih =>
      intro st0
      rw [List.foldl_cons, ih]
      dsimp only
      split_ifs with hx
      · dsimp only [inv]
        rw [mBoxArrayEval_add K P Q st0.1.1 st0.1.2 x.1 hx x.2]
        simp only [compMToCoords_cons]
        abel
      · dsimp only [inv]
        simp only [compMToCoords_cons]
        abel
  have hinit : inv (⟨Array.replicate boxSize 0, Array.size_replicate⟩, ([] : CompM R)) = 0 := by
    dsimp only [inv]
    rw [mBoxArrayEval_replicate, compMToCoords_nil, add_zero]
  have hres := hfold c (⟨Array.replicate boxSize 0, Array.size_replicate⟩, [])
  rw [hinit, zero_add] at hres
  rw [compMToCoords_append, list_flatMap_eq_m, compMToCoords_flatten, ← hres]
  congr 1
  rw [List.map_map, mBoxArrayEval, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Function.comp_apply]
  rw [list_flatMap_eq_m, compMToCoords_flatten, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply]
  exact compMToCoords_readMBoxRow P Q k i _

theorem dedupMBox_ops [DecidableEq R] (K P Q : ℕ) (c : CompM R) :
    (dedupMBox K P Q c).2.ops = c.length + (K + 1) * ((P + 1) * (2 * Q + 1)) + 1 := by
  rw [dedupMBox]; rfl

theorem dedupMBox_space [DecidableEq R] (K P Q : ℕ) (c : CompM R) :
    (dedupMBox K P Q c).2.space = (K + 1) * ((P + 1) * (2 * Q + 1)) + 1 := by
  rw [dedupMBox]; rfl

private lemma foldMBox_overflow_nil {K P Q : ℕ} {c : CompM R}
    (hc : ∀ x ∈ c, inMBox K P Q x.1 = true) :
    (foldMBox K P Q c).2 = [] := by
  rw [foldMBox]
  dsimp only
  set boxSize := (K + 1) * ((P + 1) * (2 * Q + 1))
  have hoverflow : ∀ (l : List ((ℕ × HalfPlane) × R))
      (st0 : { a : Array R // a.size = boxSize } × CompM R),
      st0.2 = [] → (∀ x ∈ l, inMBox K P Q x.1 = true) →
      (l.foldl (fun (st : { a : Array R // a.size = boxSize } × CompM R)
          (x : (ℕ × HalfPlane) × R) ↦
        if hx : inMBox K P Q x.1 = true then
          let m := mBoxIndex P Q x.1
          have hm : m < st.1.1.size := by rw [st.1.2]; exact mBoxIndex_lt hx
          (⟨st.1.1.set m ((st.1.1[m]'hm) + x.2) hm, by simp [st.1.2]⟩, st.2)
        else
          (st.1, x :: st.2)) st0).2 = [] := by
    intro l
    induction l with
    | nil => intro st0 h0 _; exact h0
    | cons x l ih =>
      intro st0 h0 hl
      rw [List.foldl_cons]
      have hx := hl x (by simp)
      rw [dite_eq_left hx]
      exact ih _ h0 (fun y hy ↦ hl y (by simp [hy]))
  exact hoverflow c _ rfl hc

theorem dedupMBox_length_le [DecidableEq R] {K P Q : ℕ} {c : CompM R}
    (hc : ∀ x ∈ c, inMBox K P Q x.1 = true) :
    (dedupMBox K P Q c).1.length ≤ (K + 1) * ((P + 1) * (2 * Q + 1)) := by
  unfold dedupMBox
  dsimp only
  simp only [execBind_fst, execPure_fst]
  rw [List.length_append, foldMBox_overflow_nil hc, List.length_nil, add_zero,
    list_flatMap_eq_m, List.length_flatten, List.map_map]
  set sq := 2 * Q + 1
  set ss := (P + 1) * sq
  have hgen : ∀ (l : List ℕ) (f : ℕ → ℕ) (B : ℕ), (∀ a ∈ l, f a ≤ B) →
      (l.map f).sum ≤ l.length * B := by
    intro l f B hf
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := hf a (by simp)
      have := ih (fun b hb ↦ hf b (by simp [hb]))
      nlinarith
  refine (hgen (List.range (K + 1)) _ ss fun k _ ↦ ?_).trans (by simp [ss, sq])
  rw [Function.comp_apply, list_flatMap_eq_m, List.length_flatten, List.map_map]
  exact (hgen (List.range (P + 1)) _ sq fun i _ ↦ readMBoxRow_length_le P Q k i _).trans
    (by simp [ss, sq])

end DedupMBox

end Papers.arxiv_2405_20159
