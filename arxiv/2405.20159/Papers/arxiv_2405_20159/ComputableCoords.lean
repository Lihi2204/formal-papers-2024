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

public import Papers.arxiv_2405_20159.MulticurveBasis

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Cost-Instrumented Slope Representations (`ExecM`, `CompPoly`, `CompSlope`)

This module defines the computable writer-pair cost monad `ExecM`, computable univariate $R[\eta]$
polynomials `List R`, computable slope-grouped coordinates `CompSlope R`, $O(1)$-bucket array
deduplication `dedupSlopeBox`, and computable mapping-class / symmetry operators for Siki Wang and
Helen Wong, *Fast Algorithm for Multiplication on the Skein Algebra of One-hole Torus*
(`arXiv:2405.20159v2`).
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Polynomial Matrix
open scoped MatrixGroups

universe u

/-! ### 1. Intrinsic Operation and Space Cost Monad `ExecM` -/

/-- Intrinsic operation and space counters accumulated during computable execution. -/
@[ext]
structure ExecCost where
  /-- Number of elementary / active slope-term operations executed. -/
  ops : ℕ := 0
  /-- Space (stored coordinate / table entries) allocated during execution. -/
  space : ℕ := 0
  deriving DecidableEq, Repr

/-- Computable writer-pair monad pairing an output value with its execution cost `ExecCost`. -/
abbrev ExecM (α : Type*) : Type _ :=
  α × ExecCost

/-- Return a pure value with zero execution cost. -/
@[expose] def execPure {α : Type*} (a : α) : ExecM α :=
  (a, { ops := 0, space := 0 })

/-- Sequential composition accumulating operations and space additively. -/
@[expose] def execBind {α β : Type*} (x : ExecM α) (f : α → ExecM β) : ExecM β :=
  let y := f x.1
  (y.1, { ops := x.2.ops + y.2.ops, space := x.2.space + y.2.space })

instance : Monad ExecM where
  pure := execPure
  bind := execBind

/-- Charge `n` operations. -/
@[expose] def tickOps (n : ℕ) : ExecM (PUnit.{u + 1}) :=
  (PUnit.unit, { ops := n, space := 0 })

/-- Charge `n` space units. -/
@[expose] def tickSpace (n : ℕ) : ExecM (PUnit.{u + 1}) :=
  (PUnit.unit, { ops := 0, space := n })

/-- Charge `ops` operations and `space` space units. -/
@[expose] def tickCost (ops space : ℕ) : ExecM (PUnit.{u + 1}) :=
  (PUnit.unit, { ops := ops, space := space })

@[simp]
theorem execPure_fst {α : Type*} (a : α) : (pure a : ExecM α).1 = a := rfl

@[simp]
theorem execPure_ops {α : Type*} (a : α) : (pure a : ExecM α).2.ops = 0 := rfl

@[simp]
theorem execPure_space {α : Type*} (a : α) : (pure a : ExecM α).2.space = 0 := rfl

@[simp]
theorem execBind_fst {α β : Type u} (x : ExecM α) (f : α → ExecM β) :
    (x >>= f).1 = (f x.1).1 := rfl

@[simp]
theorem execBind_ops {α β : Type u} (x : ExecM α) (f : α → ExecM β) :
    (x >>= f).2.ops = x.2.ops + (f x.1).2.ops := rfl

@[simp]
theorem execBind_space {α β : Type u} (x : ExecM α) (f : α → ExecM β) :
    (x >>= f).2.space = x.2.space + (f x.1).2.space := rfl

@[simp]
theorem tickOps_ops (n : ℕ) : (tickOps.{u} n).2.ops = n := rfl

@[simp]
theorem tickOps_space (n : ℕ) : (tickOps.{u} n).2.space = 0 := rfl

@[simp]
theorem tickSpace_ops (n : ℕ) : (tickSpace.{u} n).2.ops = 0 := rfl

@[simp]
theorem tickSpace_space (n : ℕ) : (tickSpace.{u} n).2.space = n := rfl

@[simp]
theorem tickCost_ops (o s : ℕ) : (tickCost.{u} o s).2.ops = o := rfl

@[simp]
theorem tickOps_fst (n : ℕ) : (tickOps.{u} n).1 = PUnit.unit := rfl

@[simp]
theorem tickSpace_fst (n : ℕ) : (tickSpace.{u} n).1 = PUnit.unit := rfl

@[simp]
theorem tickCost_fst (o s : ℕ) : (tickCost.{u} o s).1 = PUnit.unit := rfl

@[simp]
theorem tickCost_space (o s : ℕ) : (tickCost.{u} o s).2.space = s := rfl

theorem execBind_foldl_ops_le {α : Type u} {β : Type*} (l : List β) (init : α)
    (f : α → β → ExecM α) (B : ℕ) (hf : ∀ a b, (f a b).2.ops ≤ B) :
    (l.foldlM f init).2.ops ≤ l.length * B := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldlM_cons, List.length_cons]
    change (f init x >>= fun y ↦ List.foldlM f y xs).2.ops ≤ (xs.length + 1) * B
    rw [execBind_ops]
    have h1 := hf init x
    have h2 := ih (f init x).1
    have hmul : (xs.length + 1) * B = B + xs.length * B := by ring
    omega

theorem execBind_foldl_space_le {α : Type u} {β : Type*} (l : List β) (init : α)
    (f : α → β → ExecM α) (B : ℕ) (hf : ∀ a b, (f a b).2.space ≤ B) :
    (l.foldlM f init).2.space ≤ l.length * B := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldlM_cons, List.length_cons]
    change (f init x >>= fun y ↦ List.foldlM f y xs).2.space ≤ (xs.length + 1) * B
    rw [execBind_space]
    have h1 := hf init x
    have h2 := ih (f init x).1
    have hmul : (xs.length + 1) * B = B + xs.length * B := by ring
    omega

/-! ### 2. Computable Univariate Polynomials `List R` in $R[\eta]$ -/

section CompPoly

variable {R : Type*} [CommRing R]

/-- Strip trailing zeros from a coefficient list `List R`. -/
def compPolyTrim [DecidableEq R] (p : List R) : List R :=
  p.foldr (fun a acc ↦ if acc.isEmpty ∧ a = 0 then [] else a :: acc) []

/-- Mathematical interpretation of a coefficient list `List R` as a polynomial in `R[X]`. -/
noncomputable def compPolyToPoly (p : List R) : R[X] :=
  p.foldr (fun a acc ↦ Polynomial.C a + Polynomial.X * acc) 0

@[simp]
theorem compPolyToPoly_nil : compPolyToPoly ([] : List R) = 0 := by
  rw [compPolyToPoly]; rfl

@[simp]
theorem compPolyToPoly_cons (a : R) (p : List R) :
    compPolyToPoly (a :: p) = Polynomial.C a + Polynomial.X * compPolyToPoly p := by
  rw [compPolyToPoly]; rfl

@[simp]
theorem compPolyToPoly_trim [DecidableEq R] (p : List R) :
    compPolyToPoly (compPolyTrim p) = compPolyToPoly p := by
  induction p with
  | nil => simp [compPolyTrim]
  | cons a p ih =>
    change compPolyToPoly
      (if (compPolyTrim p).isEmpty ∧ a = 0 then [] else a :: compPolyTrim p) =
      Polynomial.C a + Polynomial.X * compPolyToPoly p
    split_ifs with h
    · have hEmpty : compPolyTrim p = [] := List.isEmpty_iff.mp h.1
      rw [hEmpty] at ih
      simp [h.2, ← ih]
    · simp [ih]

theorem compPolyTrim_nil_iff [DecidableEq R] (p : List R) :
    compPolyTrim p = [] ↔ compPolyToPoly p = 0 := by
  induction p with
  | nil => simp [compPolyTrim]
  | cons a p ih =>
    change (if (compPolyTrim p).isEmpty ∧ a = 0 then [] else a :: compPolyTrim p) = [] ↔ _
    split_ifs with h
    · simp only [true_iff]
      have hEmpty : compPolyTrim p = [] := List.isEmpty_iff.mp h.1
      have hq0 : compPolyToPoly p = 0 := ih.mp hEmpty
      rw [compPolyToPoly_cons, h.2, map_zero, hq0, mul_zero, add_zero]
    · simp only [false_iff]
      intro h0
      have ha0 : a = 0 := by
        have hc := congr_arg (fun q : R[X] ↦ q.coeff 0) h0
        simpa using hc
      have hq0 : compPolyToPoly p = 0 := by
        ext n
        have hc := congr_arg (fun q : R[X] ↦ q.coeff (n + 1)) h0
        simpa [Polynomial.coeff_X_mul] using hc
      have hnil : compPolyTrim p = [] := ih.mpr hq0
      exact h ⟨List.isEmpty_iff.mpr hnil, ha0⟩

theorem compPolyTrim_length_le [DecidableEq R] (p : List R) :
    (compPolyTrim p).length ≤ (compPolyToPoly p).natDegree + 1 := by
  induction p with
  | nil => simp [compPolyTrim]
  | cons a p ih =>
    change (if (compPolyTrim p).isEmpty ∧ a = 0 then ([] : List R)
      else a :: compPolyTrim p).length ≤
      (Polynomial.C a + Polynomial.X * compPolyToPoly p).natDegree + 1
    split_ifs with h
    · simp
    · by_cases hp : compPolyTrim p = []
      · simp [hp]
      · have hp0 : compPolyToPoly p ≠ 0 := mt (compPolyTrim_nil_iff p).mpr hp
        have : Nontrivial R :=
          ⟨⟨1, 0, fun h10 ↦ hp0 (by rw [← one_smul R (compPolyToPoly p), h10, zero_smul])⟩⟩
        have hX : (Polynomial.X * compPolyToPoly p).natDegree =
            (compPolyToPoly p).natDegree + 1 := by
          rw [mul_comm, Polynomial.natDegree_mul_X hp0]
        have hdeg : (Polynomial.C a + Polynomial.X * compPolyToPoly p).natDegree =
            (compPolyToPoly p).natDegree + 1 := by
          rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt, hX]
          rw [hX, Polynomial.natDegree_C]; omega
        rw [List.length_cons, hdeg]
        omega

theorem compPolyToPoly_coeff (p : List R) (n : ℕ) :
    (compPolyToPoly p).coeff n = p.getD n 0 := by
  induction p generalizing n with
  | nil => simp
  | cons a p ih =>
    cases n with
    | zero => simp
    | succ n => simp [Polynomial.coeff_X_mul, ih]

/-- Constant polynomial `C r`. -/
def compPolyConst [DecidableEq R] (r : R) : List R :=
  if r = 0 then [] else [r]

@[simp]
theorem compPolyToPoly_const [DecidableEq R] (r : R) :
    compPolyToPoly (compPolyConst r) = Polynomial.C r := by
  rw [compPolyConst]
  split_ifs with h
  · simp [h]
  · simp

theorem compPolyConst_length_le [DecidableEq R] (r : R) :
    (compPolyConst r).length ≤ 1 := by
  rw [compPolyConst]
  split_ifs <;> simp

/-- Un-trimmed addition of coefficient lists. -/
def compPolyAddRaw : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: compPolyAddRaw p q

theorem compPolyToPoly_addRaw (p q : List R) :
    compPolyToPoly (compPolyAddRaw p q) = compPolyToPoly p + compPolyToPoly q := by
  induction p generalizing q with
  | nil => simp [compPolyAddRaw]
  | cons a p ih =>
    cases q with
    | nil => simp [compPolyAddRaw]
    | cons b q =>
      simp only [compPolyAddRaw, compPolyToPoly_cons, ih, map_add, mul_add]
      ring

/-- Trimmed addition in `List R`. -/
def compPolyAdd [DecidableEq R] (p q : List R) : List R :=
  compPolyTrim (compPolyAddRaw p q)

@[simp]
theorem compPolyToPoly_add [DecidableEq R] (p q : List R) :
    compPolyToPoly (compPolyAdd p q) = compPolyToPoly p + compPolyToPoly q := by
  rw [compPolyAdd, compPolyToPoly_trim, compPolyToPoly_addRaw]

/-- Scalar multiplication `C r * p` in `List R`. -/
def compPolySmul [DecidableEq R] (r : R) (p : List R) : List R :=
  if r = 0 then [] else compPolyTrim (p.map (r * ·))

@[simp]
theorem compPolyToPoly_smul [DecidableEq R] (r : R) (p : List R) :
    compPolyToPoly (compPolySmul r p) = Polynomial.C r * compPolyToPoly p := by
  rw [compPolySmul]
  split_ifs with hr
  · simp [hr]
  · rw [compPolyToPoly_trim]
    induction p with
    | nil => simp
    | cons a p ih =>
      simp only [List.map_cons, compPolyToPoly_cons, ih, map_mul]
      ring

/-- Multiplication by `X` ($\eta$) in `List R`. -/
def compPolyMulX [DecidableEq R] (p : List R) : List R :=
  if p.isEmpty then [] else compPolyTrim (0 :: p)

@[simp]
theorem compPolyToPoly_mulX [DecidableEq R] (p : List R) :
    compPolyToPoly (compPolyMulX p) = Polynomial.X * compPolyToPoly p := by
  rw [compPolyMulX]
  split_ifs with h
  · simp [List.isEmpty_iff.mp h]
  · rw [compPolyToPoly_trim, compPolyToPoly_cons, map_zero, zero_add]

/-- Un-trimmed multiplication in `List R`. -/
def compPolyMulRaw : List R → List R → List R
  | [], _ => []
  | a :: p, q => compPolyAddRaw (q.map (a * ·)) (0 :: compPolyMulRaw p q)

private lemma compPolyToPoly_map_mul (a : R) (q : List R) :
    compPolyToPoly (q.map (a * ·)) = Polynomial.C a * compPolyToPoly q := by
  induction q with
  | nil => simp
  | cons b q ih =>
    simp only [List.map_cons, compPolyToPoly_cons, ih, map_mul]
    ring

theorem compPolyToPoly_mulRaw (p q : List R) :
    compPolyToPoly (compPolyMulRaw p q) = compPolyToPoly p * compPolyToPoly q := by
  induction p with
  | nil => simp [compPolyMulRaw]
  | cons a p ih =>
    simp only [compPolyMulRaw, compPolyToPoly_addRaw, compPolyToPoly_map_mul,
      compPolyToPoly_cons, map_zero, zero_add, ih]
    ring

/-- Trimmed polynomial multiplication in `List R`. -/
def compPolyMul [DecidableEq R] (p q : List R) : List R :=
  compPolyTrim (compPolyMulRaw p q)

@[simp]
theorem compPolyToPoly_mul [DecidableEq R] (p q : List R) :
    compPolyToPoly (compPolyMul p q) = compPolyToPoly p * compPolyToPoly q := by
  rw [compPolyMul, compPolyToPoly_trim, compPolyToPoly_mulRaw]

/-- Ring homomorphism coefficient map `Polynomial.map σ` in `List R`. -/
def compPolyMap [DecidableEq R] (σ : R →+* R) (p : List R) : List R :=
  compPolyTrim (p.map σ)

@[simp]
theorem compPolyToPoly_map [DecidableEq R] (σ : R →+* R) (p : List R) :
    compPolyToPoly (compPolyMap σ p) = Polynomial.map σ (compPolyToPoly p) := by
  rw [compPolyMap, compPolyToPoly_trim]
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.map_cons, compPolyToPoly_cons, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, ih]

theorem compPolyTrim_length_le_self [DecidableEq R] (p : List R) :
    (compPolyTrim p).length ≤ p.length := by
  induction p with
  | nil => simp [compPolyTrim]
  | cons a p ih =>
    change (if (compPolyTrim p).isEmpty ∧ a = 0 then ([] : List R)
      else a :: compPolyTrim p).length ≤ p.length + 1
    split_ifs
    · simp
    · simp; omega

theorem compPolyMap_length_le [DecidableEq R] (σ : R →+* R) (p : List R) :
    (compPolyMap σ p).length ≤ p.length := by
  rw [compPolyMap]; exact (compPolyTrim_length_le_self (p.map σ)).trans (by simp)

end CompPoly

/-! ### 3. Computable Slope Coordinates `CompSlope R` and `dedupSlopeBox` -/

/-- Computable slope-grouped representation as a list of `(HalfPlane, CompPoly R)` pairs. -/
abbrev CompSlope (R : Type*) : Type _ :=
  List (HalfPlane × List R)

section CompSlopeSection

variable {R : Type*} [CommRing R]

/-- Mathematical interpretation of `CompSlope R` in `SlopeCoords R`. -/
noncomputable def compSlopeToCoords (c : CompSlope R) : SlopeCoords R :=
  (c.map fun x ↦ Finsupp.single x.1 (compPolyToPoly x.2)).sum

@[simp]
theorem compSlopeToCoords_nil : compSlopeToCoords ([] : CompSlope R) = 0 := by
  rw [compSlopeToCoords]; simp

@[simp]
theorem compSlopeToCoords_cons (x : HalfPlane × List R) (c : CompSlope R) :
    compSlopeToCoords (x :: c) =
      Finsupp.single x.1 (compPolyToPoly x.2) + compSlopeToCoords c := by
  rw [compSlopeToCoords, List.map_cons, List.sum_cons, compSlopeToCoords]

@[simp]
theorem compSlopeToCoords_append (c₁ c₂ : CompSlope R) :
    compSlopeToCoords (c₁ ++ c₂) = compSlopeToCoords c₁ + compSlopeToCoords c₂ := by
  induction c₁ with
  | nil => simp
  | cons x c₁ ih => simp [ih, add_assoc]

theorem compSlopeToCoords_join (L : List (CompSlope R)) :
    compSlopeToCoords L.flatten = (L.map compSlopeToCoords).sum := by
  induction L with
  | nil => simp
  | cons c L ih => simp [ih]

/-- Predicate checking whether a `HalfPlane` lies in the box `[0, P] × [-Q, Q]`. -/
def inSlopeBox (P Q : ℕ) (s : HalfPlane) : Bool :=
  decide (0 ≤ s.p ∧ s.p ≤ (P : ℤ) ∧ -(Q : ℤ) ≤ s.q ∧ s.q ≤ (Q : ℤ))

theorem inSlopeBox_iff (P Q : ℕ) (s : HalfPlane) :
    inSlopeBox P Q s = true ↔ 0 ≤ s.p ∧ s.p ≤ (P : ℤ) ∧ -(Q : ℤ) ≤ s.q ∧ s.q ≤ (Q : ℤ) := by
  rw [inSlopeBox, decide_eq_true_eq]

private def slopeBoxIndex (Q : ℕ) (s : HalfPlane) : ℕ :=
  s.p.toNat * (2 * Q + 1) + (s.q + (Q : ℤ)).toNat

private lemma slopeBoxIndex_lt {P Q : ℕ} {s : HalfPlane} (hs : inSlopeBox P Q s = true) :
    slopeBoxIndex Q s < (P + 1) * (2 * Q + 1) := by
  rw [inSlopeBox_iff] at hs
  dsimp only [slopeBoxIndex]
  have hp : s.p.toNat ≤ P := by omega
  have hq : (s.q + (Q : ℤ)).toNat < 2 * Q + 1 := by omega
  nlinarith

private lemma slopeBoxIndex_inj {P Q : ℕ} {i j : ℕ} (_hi : i < P + 1) (hj : j < 2 * Q + 1)
    {s : HalfPlane} (hs : inSlopeBox P Q s = true)
    (heq : i * (2 * Q + 1) + j = slopeBoxIndex Q s) :
    (i : ℤ) = s.p ∧ (j : ℤ) - (Q : ℤ) = s.q := by
  rw [inSlopeBox_iff] at hs
  dsimp only [slopeBoxIndex] at heq
  have h1 : i * (2 * Q + 1) + j = s.p.toNat * (2 * Q + 1) + (s.q + (Q : ℤ)).toNat := heq
  have hq_lt : (s.q + (Q : ℤ)).toNat < 2 * Q + 1 := by omega
  have hdiv1 : (i * (2 * Q + 1) + j) / (2 * Q + 1) = i := by
    rw [Nat.mul_comm i (2 * Q + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
  have hdiv2 : (s.p.toNat * (2 * Q + 1) + (s.q + (Q : ℤ)).toNat) / (2 * Q + 1) = s.p.toNat := by
    rw [Nat.mul_comm s.p.toNat (2 * Q + 1), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hq_lt, add_zero]
  have hi_eq : i = s.p.toNat := by rw [← hdiv1, h1, hdiv2]
  have hj_eq : j = (s.q + (Q : ℤ)).toNat := by rw [hi_eq] at h1; omega
  omega

private noncomputable def slopeBoxArrayEval (P Q : ℕ)
    (arr : Array (List R)) : SlopeCoords R :=
  ∑ i ∈ Finset.range (P + 1), ∑ j ∈ Finset.range (2 * Q + 1),
    if h : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ)) then
      Finsupp.single ⟨(i : ℤ), (j : ℤ) - (Q : ℤ), h⟩
        (compPolyToPoly (arr.getD (i * (2 * Q + 1) + j) []))
    else 0

private lemma slopeBoxArrayEval_replicate (P Q : ℕ) :
    slopeBoxArrayEval (R := R) P Q
        (Array.replicate ((P + 1) * (2 * Q + 1)) ([] : List R)) = 0 := by
  rw [slopeBoxArrayEval]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs
  · have hget : (Array.replicate ((P + 1) * (2 * Q + 1)) ([] : List R)).getD
        (i * (2 * Q + 1) + j) [] = [] := by
      simp [Array.getD]
    rw [hget, compPolyToPoly_nil, Finsupp.single_zero]
  · rfl

private lemma array_getD_set {α : Type*} (arr : Array α) (k : ℕ) (v : α) (hk : k < arr.size)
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

private lemma slopeBoxArrayEval_add [DecidableEq R] (P Q : ℕ)
    (arr : Array (List R)) (hsz : arr.size = (P + 1) * (2 * Q + 1))
    (s : HalfPlane) (hs : inSlopeBox P Q s = true) (p : List R) :
    let k := slopeBoxIndex Q s
    let hk : k < arr.size := hsz ▸ slopeBoxIndex_lt hs
    slopeBoxArrayEval P Q (arr.set k (compPolyAdd (arr[k]'hk) p) hk) =
      slopeBoxArrayEval P Q arr + Finsupp.single s (compPolyToPoly p) := by
  intro k hk
  rw [slopeBoxArrayEval, slopeBoxArrayEval]
  set stride := 2 * Q + 1
  have hs' : 0 ≤ s.p ∧ s.p ≤ (P : ℤ) ∧ -(Q : ℤ) ≤ s.q ∧ s.q ≤ (Q : ℤ) := by
    simpa [inSlopeBox] using hs
  set i₀ : ℕ := s.p.toNat
  set j₀ : ℕ := (s.q + (Q : ℤ)).toNat
  have hi₀ : i₀ ∈ Finset.range (P + 1) := Finset.mem_range.mpr (by omega)
  have hj₀ : j₀ ∈ Finset.range stride := Finset.mem_range.mpr (by omega)
  have hk_eq : k = i₀ * stride + j₀ := rfl
  have hsingle : ∀ i ∈ Finset.range (P + 1), ∀ j ∈ Finset.range stride,
      (if h : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ)) then
        Finsupp.single ⟨(i : ℤ), (j : ℤ) - (Q : ℤ), h⟩
          (compPolyToPoly ((arr.set k (compPolyAdd (arr[k]'hk) p) hk).getD
            (i * stride + j) []))
       else 0) =
      (if h : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ)) then
        Finsupp.single ⟨(i : ℤ), (j : ℤ) - (Q : ℤ), h⟩
          (compPolyToPoly (arr.getD (i * stride + j) []))
       else 0) +
      (if i = i₀ ∧ j = j₀ then Finsupp.single s (compPolyToPoly p) else 0) := by
    intro i hi j hj
    have hi_lt := Finset.mem_range.mp hi
    have hj_lt := Finset.mem_range.mp hj
    rw [array_getD_set]
    by_cases hidx : i * stride + j = k
    · have hij := slopeBoxIndex_inj hi_lt hj_lt hs hidx
      have hi_eq : i = i₀ := by dsimp [i₀]; omega
      have hj_eq : j = j₀ := by dsimp [j₀]; omega
      have hs_eq : (⟨(i : ℤ), (j : ℤ) - (Q : ℤ), by rw [hij.1, hij.2]; exact s.hpq⟩ : HalfPlane) =
          s := HalfPlane.ext hij.1 hij.2
      have hhalf : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ)) := by
        rw [hij.1, hij.2]; exact s.hpq
      rw [dite_eq_left hhalf, dite_eq_left hhalf, ite_eq_left hidx, ite_eq_left ⟨hi_eq, hj_eq⟩]
      have hget : arr.getD (i * stride + j) [] = arr[k]'hk := by
        simp [Array.getD, hidx, hk]
      rw [hget, hs_eq, compPolyToPoly_add, Finsupp.single_add]
    · have hij_ne : ¬(i = i₀ ∧ j = j₀) := by
        rintro ⟨rfl, rfl⟩; exact hidx hk_eq.symm
      rw [ite_eq_right hidx, ite_eq_right hij_ne, add_zero]
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hsingle i hi j hj]
  simp only [Finset.sum_add_distrib]
  congr 1
  have hsum_j : ∀ i ∈ Finset.range (P + 1),
      (∑ j ∈ Finset.range stride,
        if i = i₀ ∧ j = j₀ then Finsupp.single s (compPolyToPoly p) else 0) =
      if i = i₀ then Finsupp.single s (compPolyToPoly p) else 0 := by
    intro i _
    by_cases hi : i = i₀
    · subst hi; simp [hj₀]
    · simp [hi]
  rw [Finset.sum_congr rfl hsum_j]
  simp [hi₀]

private def readSlopeBoxRow (Q stride i : ℕ) (arr : Array (List R)) :
    CompSlope R :=
  (List.range stride).foldr (fun j acc ↦
    let p := arr.getD (i * stride + j) []
    if p.isEmpty then acc
    else
      let qZ : ℤ := (j : ℤ) - (Q : ℤ)
      if h : IsHalfPlane (i : ℤ) qZ then
        (⟨(i : ℤ), qZ, h⟩, p) :: acc
      else acc) []

private lemma compSlopeToCoords_readSlopeBoxRow (Q i : ℕ)
    (arr : Array (List R)) :
    compSlopeToCoords (readSlopeBoxRow Q (2 * Q + 1) i arr) =
      ∑ j ∈ Finset.range (2 * Q + 1),
        if h : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ)) then
          Finsupp.single ⟨(i : ℤ), (j : ℤ) - (Q : ℤ), h⟩
            (compPolyToPoly (arr.getD (i * (2 * Q + 1) + j) []))
        else 0 := by
  rw [readSlopeBoxRow]
  set stride := 2 * Q + 1
  have hfold : ∀ (l : List ℕ),
      compSlopeToCoords (l.foldr (fun (j : ℕ) (acc : CompSlope R) ↦
        let p := arr.getD (i * stride + j) []
        if p.isEmpty then acc
        else
          let qZ : ℤ := (j : ℤ) - (Q : ℤ)
          if h : IsHalfPlane (i : ℤ) qZ then (⟨(i : ℤ), qZ, h⟩, p) :: acc
          else acc) []) =
      (l.map fun (j : ℕ) ↦
        if h : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ)) then
          Finsupp.single ⟨(i : ℤ), (j : ℤ) - (Q : ℤ), h⟩
            (compPolyToPoly (arr.getD (i * stride + j) []))
        else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons]
      dsimp only
      by_cases hempty : (arr.getD (i * stride + j) []).isEmpty
      · rw [ite_eq_left hempty, ih]
        have hp : arr.getD (i * stride + j) [] = [] := List.isEmpty_iff.mp hempty
        simp [hp, compPolyToPoly_nil]
      · rw [ite_eq_right hempty]
        by_cases hhalf : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ))
        · rw [dite_eq_left hhalf, dite_eq_left hhalf, compSlopeToCoords_cons, ih]
        · rw [dite_eq_right hhalf, dite_eq_right hhalf, ih, zero_add]
  rw [hfold, ← List.sum_toFinset _ List.nodup_range]
  simp [List.toFinset_range]

omit [CommRing R] in
private lemma readSlopeBoxRow_length_le (Q i : ℕ) (arr : Array (List R)) :
    (readSlopeBoxRow Q (2 * Q + 1) i arr).length ≤ 2 * Q + 1 := by
  rw [readSlopeBoxRow]
  set stride := 2 * Q + 1
  have hfold : ∀ (l : List ℕ),
      (l.foldr (fun (j : ℕ) (acc : CompSlope R) ↦
        let p := arr.getD (i * stride + j) []
        if p.isEmpty then acc
        else
          let qZ : ℤ := (j : ℤ) - (Q : ℤ)
          if h : IsHalfPlane (i : ℤ) qZ then (⟨(i : ℤ), qZ, h⟩, p) :: acc
          else acc) []).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.foldr_cons, List.length_cons]
      dsimp only at ih ⊢
      by_cases hempty : (arr.getD (i * stride + j) []).isEmpty
      · rw [ite_eq_left hempty]; omega
      · rw [ite_eq_right hempty]
        by_cases hhalf : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ))
        · rw [dite_eq_left hhalf, List.length_cons]; omega
        · rw [dite_eq_right hhalf]; omega
  exact (hfold (List.range stride)).trans (by simp [stride])

private lemma list_flatMap_eq_cc {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

private def foldSlopeBoxStep [DecidableEq R] (P Q : ℕ)
    (st : { a : Array (List R) // a.size = (P + 1) * (2 * Q + 1) } × CompSlope R)
    (x : HalfPlane × List R) :
    { a : Array (List R) // a.size = (P + 1) * (2 * Q + 1) } × CompSlope R :=
  if hs : inSlopeBox P Q x.1 = true then
    let k := slopeBoxIndex Q x.1
    have hk : k < st.1.1.size := by rw [st.1.2]; exact slopeBoxIndex_lt hs
    (⟨st.1.1.set k (compPolyAdd (st.1.1[k]'hk) x.2) hk, by simp [st.1.2]⟩, st.2)
  else
    (st.1, x :: st.2)

private def foldSlopeBox [DecidableEq R] (P Q : ℕ) (c : CompSlope R) :
    { a : Array (List R) // a.size = (P + 1) * (2 * Q + 1) } × CompSlope R :=
  let initArr : { a : Array (List R) // a.size = (P + 1) * (2 * Q + 1) } :=
    ⟨Array.replicate ((P + 1) * (2 * Q + 1)) [], Array.size_replicate⟩
  c.foldl (foldSlopeBoxStep P Q) (initArr, [])

/-- Computable $O((P + 1)(2Q + 1) + |c|)$ deduplication of a slope list `c : CompSlope R` using
a flat `(P + 1) × (2Q + 1)` bucket array. Terms outside `[0, P] × [-Q, Q]` are preserved in an
overflow list so equivalence holds unconditionally. -/
def dedupSlopeBox [DecidableEq R] (P Q : ℕ) (c : CompSlope R) : ExecM (CompSlope R) := do
  let stride := 2 * Q + 1
  let boxSize := (P + 1) * stride
  let acc := foldSlopeBox P Q c
  let rows := (List.range (P + 1)).flatMap fun i ↦ readSlopeBoxRow Q stride i acc.1.1
  tickCost (c.length + boxSize + 1) (boxSize + 1)
  pure (rows ++ acc.2)

theorem compSlopeToCoords_dedupSlopeBox [DecidableEq R] (P Q : ℕ) (c : CompSlope R) :
    compSlopeToCoords (dedupSlopeBox P Q c).1 = compSlopeToCoords c := by
  unfold dedupSlopeBox foldSlopeBox
  dsimp only [bind, execBind, pure, execPure, tickCost]
  set boxSize := (P + 1) * (2 * Q + 1)
  let inv (st : { a : Array (List R) // a.size = boxSize } × CompSlope R) : SlopeCoords R :=
    slopeBoxArrayEval P Q st.1.1 + compSlopeToCoords st.2
  have hfold : ∀ (l : List (HalfPlane × List R))
      (st0 : { a : Array (List R) // a.size = boxSize } × CompSlope R),
      inv (l.foldl (foldSlopeBoxStep P Q) st0) = inv st0 + compSlopeToCoords l := by
    intro l
    induction l with
    | nil => intro st0; simp
    | cons x l ih =>
      intro st0
      rw [List.foldl_cons, ih]
      dsimp only [foldSlopeBoxStep]
      split_ifs with hs
      · dsimp only [inv]
        rw [slopeBoxArrayEval_add P Q st0.1.1 st0.1.2 x.1 hs x.2]
        simp only [compSlopeToCoords_cons]; abel
      · dsimp only [inv]; simp only [compSlopeToCoords_cons]; abel
  have hinit :
      inv (⟨Array.replicate boxSize [], Array.size_replicate⟩, ([] : CompSlope R)) = 0 := by
    dsimp only [inv]
    rw [slopeBoxArrayEval_replicate, compSlopeToCoords_nil, add_zero]
  have hres := hfold c (⟨Array.replicate boxSize [], Array.size_replicate⟩, [])
  rw [hinit, zero_add] at hres
  rw [compSlopeToCoords_append, list_flatMap_eq_cc, compSlopeToCoords_join, ← hres]
  congr 1
  rw [List.map_map, slopeBoxArrayEval, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  congr 1; ext i; simp only [Function.comp_apply]
  rw [compSlopeToCoords_readSlopeBoxRow]

theorem dedupSlopeBox_ops [DecidableEq R] (P Q : ℕ) (c : CompSlope R) :
    (dedupSlopeBox P Q c).2.ops = c.length + (P + 1) * (2 * Q + 1) + 1 := by
  rw [dedupSlopeBox]; rfl

theorem dedupSlopeBox_space [DecidableEq R] (P Q : ℕ) (c : CompSlope R) :
    (dedupSlopeBox P Q c).2.space = (P + 1) * (2 * Q + 1) + 1 := by
  rw [dedupSlopeBox]; rfl

private lemma foldSlopeBox_overflow_nil [DecidableEq R] {P Q : ℕ} {c : CompSlope R}
    (hc : ∀ x ∈ c, inSlopeBox P Q x.1 = true) :
    (foldSlopeBox P Q c).2 = [] := by
  rw [foldSlopeBox]
  set boxSize := (P + 1) * (2 * Q + 1)
  have hoverflow : ∀ (l : List (HalfPlane × List R))
      (st0 : { a : Array (List R) // a.size = boxSize } × CompSlope R),
      st0.2 = [] → (∀ x ∈ l, inSlopeBox P Q x.1 = true) →
      (l.foldl (foldSlopeBoxStep P Q) st0).2 = [] := by
    intro l
    induction l with
    | nil => intro st0 h0 _; exact h0
    | cons x l ih =>
      intro st0 h0 hl
      rw [List.foldl_cons]
      have hx := hl x (by simp)
      refine ih _ ?_ (fun y hy ↦ hl y (by simp [hy]))
      dsimp only [foldSlopeBoxStep]
      rw [dite_eq_left hx]; exact h0
  exact hoverflow c _ rfl hc

theorem dedupSlopeBox_length_le [DecidableEq R] {P Q : ℕ} {c : CompSlope R}
    (hc : ∀ x ∈ c, inSlopeBox P Q x.1 = true) :
    (dedupSlopeBox P Q c).1.length ≤ (P + 1) * (2 * Q + 1) := by
  unfold dedupSlopeBox
  dsimp only [bind, execBind, pure, execPure, tickCost]
  rw [list_flatMap_eq_cc, List.length_append, foldSlopeBox_overflow_nil hc, List.length_nil,
    add_zero, List.length_flatten, List.map_map]
  set stride := 2 * Q + 1
  have hgen : ∀ (l : List ℕ) (f : ℕ → ℕ), (∀ i ∈ l, f i ≤ stride) →
      (l.map f).sum ≤ l.length * stride := by
    intro l f hf
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := hf i (by simp)
      have := ih (fun j hj ↦ hf j (by simp [hj]))
      nlinarith
  exact (hgen (List.range (P + 1)) _ fun i _ ↦ readSlopeBoxRow_length_le Q i _).trans
    (by simp [stride])

omit [CommRing R] in
private lemma readSlopeBoxRow_mem (Q i : ℕ) (arr : Array (List R)) {x : HalfPlane × List R}
    (hx : x ∈ readSlopeBoxRow Q (2 * Q + 1) i arr) :
    ∃ j < 2 * Q + 1, x.2 = arr.getD (i * (2 * Q + 1) + j) [] ∧ x.2 ≠ [] ∧
      x.1.p = (i : ℤ) ∧ -(Q : ℤ) ≤ x.1.q ∧ x.1.q ≤ (Q : ℤ) := by
  rw [readSlopeBoxRow] at hx
  set stride := 2 * Q + 1
  have hmem : ∀ (l : List ℕ), (∀ j ∈ l, j < stride) →
      x ∈ l.foldr (fun (j : ℕ) (acc : CompSlope R) ↦
        let p := arr.getD (i * stride + j) []
        if p.isEmpty then acc
        else
          let qZ : ℤ := (j : ℤ) - (Q : ℤ)
          if h : IsHalfPlane (i : ℤ) qZ then (⟨(i : ℤ), qZ, h⟩, p) :: acc else acc) [] →
      ∃ j < stride, x.2 = arr.getD (i * stride + j) [] ∧ x.2 ≠ [] ∧
        x.1.p = (i : ℤ) ∧ -(Q : ℤ) ≤ x.1.q ∧ x.1.q ≤ (Q : ℤ) := by
    intro l hl hx'
    induction l with
    | nil => simp at hx'
    | cons j l ih =>
      rw [List.foldr_cons] at hx'; dsimp only at hx'
      have hj := hl j (by simp)
      by_cases hempty : (arr.getD (i * stride + j) []).isEmpty
      · rw [ite_eq_left hempty] at hx'
        exact ih (fun k hk ↦ hl k (by simp [hk])) hx'
      · rw [ite_eq_right hempty] at hx'
        by_cases hhalf : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ))
        · rw [dite_eq_left hhalf, List.mem_cons] at hx'
          rcases hx' with rfl | hx''
          · exact ⟨j, hj, rfl, fun hne ↦ hempty (List.isEmpty_iff.mpr hne), rfl,
              by dsimp; omega, by dsimp; omega⟩
          · exact ih (fun k hk ↦ hl k (by simp [hk])) hx''
        · rw [dite_eq_right hhalf] at hx'
          exact ih (fun k hk ↦ hl k (by simp [hk])) hx'
  exact hmem (List.range stride) (fun j hj ↦ List.mem_range.mp hj) hx

theorem dedupSlopeBox_mem_box [DecidableEq R] {P Q : ℕ} {c : CompSlope R}
    (hc : ∀ x ∈ c, inSlopeBox P Q x.1 = true) :
    ∀ x ∈ (dedupSlopeBox P Q c).1, inSlopeBox P Q x.1 = true ∧ x.2 ≠ [] := by
  unfold dedupSlopeBox
  dsimp only [bind, execBind, pure, execPure, tickCost]
  rw [foldSlopeBox_overflow_nil hc, List.append_nil]
  intro x hx
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨i, hi, hx⟩
  rw [List.mem_range] at hi
  obtain ⟨_, _, _, hne, hp, hq1, hq2⟩ := readSlopeBoxRow_mem Q i _ hx
  refine ⟨?_, hne⟩
  rw [inSlopeBox_iff]; omega

theorem dedupSlopeBox_poly_spec [DecidableEq R] {P Q : ℕ} {c : CompSlope R}
    (hc : ∀ x ∈ c, inSlopeBox P Q x.1 = true) :
    ∀ x ∈ (dedupSlopeBox P Q c).1,
      compPolyToPoly x.2 ≠ 0 ∧ x.2.length ≤ (compPolyToPoly x.2).natDegree + 1 := by
  unfold dedupSlopeBox
  dsimp only [bind, execBind, pure, execPure, tickCost]
  rw [foldSlopeBox_overflow_nil hc, List.append_nil]
  set boxSize := (P + 1) * (2 * Q + 1)
  let Pnorm (p : List R) : Prop :=
    p = [] ∨ (compPolyToPoly p ≠ 0 ∧ p.length ≤ (compPolyToPoly p).natDegree + 1)
  have hnorm_add : ∀ a b : List R, Pnorm (compPolyAdd a b) := by
    intro a b
    by_cases h0 : compPolyAdd a b = []
    · exact Or.inl h0
    · right
      have hne : compPolyToPoly (compPolyAddRaw a b) ≠ 0 :=
        fun hq ↦ h0 ((compPolyTrim_nil_iff (compPolyAddRaw a b)).mpr hq)
      have hpoly : compPolyToPoly (compPolyAdd a b) = compPolyToPoly (compPolyAddRaw a b) := by
        rw [compPolyAdd, compPolyToPoly_trim]
      rw [hpoly]
      exact ⟨hne, compPolyTrim_length_le _⟩
  have hfold : ∀ (l : List (HalfPlane × List R))
      (st0 : { a : Array (List R) // a.size = boxSize } × CompSlope R),
      (∀ idx (hidx : idx < st0.1.1.size), Pnorm (st0.1.1[idx]'hidx)) →
      ∀ idx (hidx : idx < (l.foldl (foldSlopeBoxStep P Q) st0).1.1.size),
        Pnorm ((l.foldl (foldSlopeBoxStep P Q) st0).1.1[idx]'hidx) := by
    intro l
    induction l with
    | nil => intro st0 h0 idx hidx; exact h0 idx hidx
    | cons y l ih =>
      intro st0 h0
      rw [List.foldl_cons]
      apply ih
      dsimp only [foldSlopeBoxStep]
      split_ifs with hs
      · intro idx hidx
        rw [Array.getElem_set]
        split_ifs
        · exact hnorm_add _ _
        · exact h0 idx _
      · intro idx hidx
        exact h0 idx hidx
  have harr : ∀ idx (hidx : idx < (foldSlopeBox P Q c).1.1.size),
      Pnorm ((foldSlopeBox P Q c).1.1[idx]'hidx) := by
    rw [foldSlopeBox]
    exact hfold c _ (fun idx hidx ↦ Or.inl (by simp [Array.getElem_replicate]))
  intro x hx
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨i, _, hx⟩
  obtain ⟨j, _, hgetD, hne, _, _, _⟩ := readSlopeBoxRow_mem Q i _ hx
  have hpn : Pnorm ((foldSlopeBox P Q c).1.1.getD (i * (2 * Q + 1) + j) []) := by
    simp only [Array.getD]
    split_ifs with hk
    · exact harr _ hk
    · exact Or.inl rfl
  rw [← hgetD] at hpn
  exact hpn.resolve_left hne

omit [CommRing R] in
private lemma readSlopeBoxRow_nodup_fst (Q i : ℕ) (arr : Array (List R)) :
    ((readSlopeBoxRow Q (2 * Q + 1) i arr).map Prod.fst).Nodup ∧
      ∀ s ∈ (readSlopeBoxRow Q (2 * Q + 1) i arr).map Prod.fst, s.p = (i : ℤ) := by
  rw [readSlopeBoxRow]
  set stride := 2 * Q + 1
  have hfold : ∀ (l : List ℕ), l.Nodup →
      let out : CompSlope R := l.foldr (fun (j : ℕ) (acc : CompSlope R) ↦
        let p := arr.getD (i * stride + j) []
        if p.isEmpty then acc
        else
          let qZ : ℤ := (j : ℤ) - (Q : ℤ)
          if h : IsHalfPlane (i : ℤ) qZ then (⟨(i : ℤ), qZ, h⟩, p) :: acc
          else acc) []
      (out.map Prod.fst).Nodup ∧
        ∀ s ∈ out.map Prod.fst, s.p = (i : ℤ) ∧ (s.q + (Q : ℤ)).toNat ∈ l := by
    intro l hnd
    induction l with
    | nil => simp
    | cons j l ih =>
      rcases List.nodup_cons.mp hnd with ⟨hj, hnd'⟩
      obtain ⟨ih_nd, ih_mem⟩ := ih hnd'
      dsimp only
      rw [List.foldr_cons]
      by_cases hempty : (arr.getD (i * stride + j) []).isEmpty
      · rw [ite_eq_left hempty]
        refine ⟨ih_nd, fun s hs ↦ ?_⟩
        obtain ⟨hsp, hsq⟩ := ih_mem s hs
        exact ⟨hsp, List.mem_cons_of_mem j hsq⟩
      · rw [ite_eq_right hempty]
        by_cases hhalf : IsHalfPlane (i : ℤ) ((j : ℤ) - (Q : ℤ))
        · rw [dite_eq_left hhalf]
          refine ⟨?_, ?_⟩
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih_nd⟩
            intro hmem
            have hsq := (ih_mem _ hmem).2
            have hq_eq : ((((j : ℤ) - (Q : ℤ)) + (Q : ℤ)).toNat) = j := by omega
            rw [hq_eq] at hsq
            exact hj hsq
          · intro s hs
            rw [List.map_cons, List.mem_cons] at hs
            rcases hs with rfl | hs'
            · exact ⟨rfl, by simp [show (j : ℤ) - (Q : ℤ) + (Q : ℤ) = (j : ℤ) by omega]⟩
            · obtain ⟨hsp, hsq⟩ := ih_mem s hs'
              exact ⟨hsp, List.mem_cons_of_mem j hsq⟩
        · rw [dite_eq_right hhalf]
          refine ⟨ih_nd, fun s hs ↦ ?_⟩
          obtain ⟨hsp, hsq⟩ := ih_mem s hs
          exact ⟨hsp, List.mem_cons_of_mem j hsq⟩
  obtain ⟨h1, h2⟩ := hfold (List.range stride) List.nodup_range
  exact ⟨h1, fun s hs ↦ (h2 s hs).1⟩

theorem dedupSlopeBox_nodup_fst [DecidableEq R] {P Q : ℕ} {c : CompSlope R}
    (hc : ∀ x ∈ c, inSlopeBox P Q x.1 = true) :
    ((dedupSlopeBox P Q c).1.map Prod.fst).Nodup := by
  unfold dedupSlopeBox
  dsimp only [bind, execBind, pure, execPure, tickCost]
  rw [foldSlopeBox_overflow_nil hc, List.append_nil]
  set stride := 2 * Q + 1
  have hgen : ∀ (l : List ℕ), l.Nodup →
      ((l.flatMap fun i ↦ readSlopeBoxRow Q stride i (foldSlopeBox P Q c).1.1).map Prod.fst).Nodup ∧
      ∀ s ∈ (l.flatMap fun i ↦ readSlopeBoxRow Q stride i (foldSlopeBox P Q c).1.1).map Prod.fst,
        ∃ i ∈ l, s.p = (i : ℤ) := by
    intro l hnd
    induction l with
    | nil => simp
    | cons i l ih =>
      rcases List.nodup_cons.mp hnd with ⟨hi, hnd'⟩
      obtain ⟨ih_nd, ih_mem⟩ := ih hnd'
      obtain ⟨row_nd, row_p⟩ := readSlopeBoxRow_nodup_fst Q i (foldSlopeBox P Q c).1.1
      rw [List.flatMap_cons, List.map_append]
      refine ⟨?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨row_nd, ih_nd, fun s hs1 t hs2 hst ↦ ?_⟩
        subst hst
        obtain ⟨j, hj, hsp2⟩ := ih_mem s hs2
        have hsp1 := row_p s hs1
        have hij : i = j := by omega
        subst hij
        exact hi hj
      · intro s hs
        rw [List.mem_append] at hs
        rcases hs with hs1 | hs2
        · exact ⟨i, by simp, row_p s hs1⟩
        · obtain ⟨j, hj, hsp⟩ := ih_mem s hs2
          exact ⟨j, by simp [hj], hsp⟩
  exact (hgen (List.range (P + 1)) List.nodup_range).1

theorem compSlopeToCoords_apply_of_nodup {c : CompSlope R}
    (hnd : (c.map Prod.fst).Nodup) {x : HalfPlane × List R} (hx : x ∈ c) :
    compSlopeToCoords c x.1 = compPolyToPoly x.2 := by
  have hzero : ∀ (l : CompSlope R), x.1 ∉ l.map Prod.fst → compSlopeToCoords l x.1 = 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons z l ihl =>
      simp only [List.map_cons, List.mem_cons, not_or] at hl
      rw [compSlopeToCoords_cons, Finsupp.add_apply, Finsupp.single_apply,
        ite_eq_right (Ne.symm hl.1), zero_add]
      exact ihl hl.2
  induction c with
  | nil => simp at hx
  | cons y c ih =>
    rcases List.nodup_cons.mp hnd with ⟨hy, hnd'⟩
    rw [compSlopeToCoords_cons, Finsupp.add_apply]
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · rw [hzero c hy, add_zero, Finsupp.single_eq_same]
    · have hne : y.1 ≠ x.1 := fun h ↦ hy (by rw [h]; exact List.mem_map_of_mem hx')
      rw [Finsupp.single_apply, ite_eq_right hne, zero_add]
      exact ih hnd' hx'

end CompSlopeSection

/-! ### 4. Computable Slope Operations (`compOfCurve`, `compSL2`, `compOpp`, etc.) -/

section CompSlopeOps

variable {R : Type*} [CommRing R]

theorem halfPlane_toHalfPlane_cases_cc (a b : ℤ) :
    ((HalfPlane.toHalfPlane a b).p = a ∧ (HalfPlane.toHalfPlane a b).q = b) ∨
    ((HalfPlane.toHalfPlane a b).p = -a ∧ (HalfPlane.toHalfPlane a b).q = -b) := by
  by_cases hhp : IsHalfPlane a b
  · left
    let s : HalfPlane := ⟨a, b, hhp⟩
    have hs : HalfPlane.toHalfPlane a b = s := HalfPlane.toHalfPlane_self s
    rw [hs]; exact ⟨rfl, rfl⟩
  · right
    have hneg : IsHalfPlane (-a) (-b) := by rw [isHalfPlane_iff] at hhp ⊢; omega
    let s : HalfPlane := ⟨-a, -b, hneg⟩
    have hs : HalfPlane.toHalfPlane a b = s := by
      rw [← HalfPlane.toHalfPlane_neg a b]; exact HalfPlane.toHalfPlane_self s
    rw [hs]; exact ⟨rfl, rfl⟩

private lemma halfPlane_toHalfPlane_eq_zero_iff_cc (a b : ℤ) :
    HalfPlane.toHalfPlane a b = HalfPlane.zero ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hp := congr_arg HalfPlane.p h
    have hq := congr_arg HalfPlane.q h
    rcases halfPlane_toHalfPlane_cases_cc a b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  · rintro ⟨rfl, rfl⟩; simp

private lemma torusCurve_halfPlane_cc (A : Rˣ) (a b : ℤ) :
    torusCurve (R := R) A (HalfPlane.toHalfPlane a b).p (HalfPlane.toHalfPlane a b).q =
      torusCurve A a b := by
  rcases halfPlane_toHalfPlane_cases_cc a b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, torusCurve_neg]

private lemma actHalfPlane_eq_zero_iff_cc (γ : SL(2, ℤ)) (s : HalfPlane) :
    actHalfPlane γ s = HalfPlane.zero ↔ s = HalfPlane.zero := by
  rw [actHalfPlane_def, halfPlane_toHalfPlane_eq_zero_iff_cc]
  constructor
  · rintro ⟨h1, h2⟩
    have hdet : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = 1 := by
      have h := Matrix.SpecialLinearGroup.det_coe γ
      rwa [Matrix.det_fin_two] at h
    have hp : s.p = 0 := by
      have := congr_arg ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * ·) h1
      have := congr_arg ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * ·) h2
      nlinarith
    have hq : s.q = 0 := by
      have := congr_arg ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * ·) h1
      have := congr_arg ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * ·) h2
      nlinarith
    exact HalfPlane.ext (by simp [hp]) (by simp [hq])
  · rintro rfl; simp

private lemma rev_eta_pow_cc (A : Rˣ) (k : ℕ) :
    rev (R := R) A (eta A ^ k) = eta A ^ k := by
  induction k with
  | zero => rw [pow_zero, rev_def, revEquiv_one]
  | succ k ih => rw [pow_succ', rev_mul, ih, rev_eta, (commute_eta A (eta A ^ k)).eq]

private lemma evalSlope_single_monomial (A : Rˣ) (s : HalfPlane) (n : ℕ) (a : R) :
    evalSlope (R := R) A (Finsupp.single s (Polynomial.C a * Polynomial.X ^ n)) =
      a • mtBasisElem A (n, s) := by
  rw [← evalMT_slopeToMTCoords]
  have hmt : slopeToMTCoords (R := R) (Finsupp.single s (Polynomial.C a * Polynomial.X ^ n)) =
      Finsupp.single (n, s) a := by
    ext ⟨k, s'⟩
    rw [slopeToMTCoords_apply, Finsupp.single_apply]
    dsimp only
    by_cases hs : s' = s
    · subst hs
      simp [Finsupp.single_apply, eq_comm]
    · have hs' : s ≠ s' := Ne.symm hs
      simp [hs, hs']
  rw [hmt, evalMT_single]

private lemma evalSlope_single_mulX (A : Rˣ) (s : HalfPlane) (p : R[X]) :
    evalSlope (R := R) A (Finsupp.single s (Polynomial.X * p)) =
      eta A * evalSlope A (Finsupp.single s p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, Finsupp.single_add, Finsupp.single_add, evalSlope_add, evalSlope_add, mul_add,
      hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, mul_comm Polynomial.X (Polynomial.C a),
      mul_assoc, ← pow_succ', evalSlope_single_monomial, evalSlope_single_monomial,
      mtBasisElem_def, mtBasisElem_def, pow_succ', mul_assoc, mul_smul_comm]

private lemma evalSlope_single_sl2 (A : Rˣ) (γ : SL(2, ℤ)) (s : HalfPlane) (p : R[X]) :
    evalSlope (R := R) A (Finsupp.single (actHalfPlane γ s) p) =
      sl2Act A γ (evalSlope A (Finsupp.single s p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Finsupp.single_add, Finsupp.single_add, evalSlope_add, evalSlope_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, evalSlope_single_monomial, evalSlope_single_monomial,
      map_smul]
    congr 1
    by_cases hs : s = HalfPlane.zero
    · subst hs
      have hz : actHalfPlane γ HalfPlane.zero = HalfPlane.zero := by rw [actHalfPlane_def]; simp
      rw [hz, mtBasisElem_zero_slope, map_pow, sl2Act_eta]
    · have hne : actHalfPlane γ s ≠ HalfPlane.zero := by
        rwa [ne_eq, actHalfPlane_eq_zero_iff_cc]
      rw [mtBasisElem_of_ne_zero A n hs, mtBasisElem_of_ne_zero A n hne, map_mul, map_pow,
        sl2Act_eta, sl2Act_torusCurve, actHalfPlane_def, torusCurve_halfPlane_cc]

private lemma evalSlope_single_twPow (A : Rˣ) (m : ℤ) (s : HalfPlane) (p : R[X]) :
    evalSlope (R := R) A (Finsupp.single (HalfPlane.toHalfPlane s.p (s.q + m * s.p)) p) =
      ((tw A) ^ m) (evalSlope A (Finsupp.single s p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Finsupp.single_add, Finsupp.single_add, evalSlope_add, evalSlope_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, evalSlope_single_monomial, evalSlope_single_monomial]
    have hz : ((tw (R := R) A) ^ m) = (sl2Act A (TauCeti.ModularGroup.tPrime ^ m)) := by
      rw [tw_def, tauMinus_def, ← map_zpow]
    rw [hz, map_smul]
    congr 1
    by_cases hs : s = HalfPlane.zero
    · subst hs
      rw [HalfPlane.zero_p, HalfPlane.zero_q, mul_zero, add_zero, HalfPlane.toHalfPlane_zero,
        mtBasisElem_zero_slope, map_pow, sl2Act_eta]
    · have hne : HalfPlane.toHalfPlane s.p (s.q + m * s.p) ≠ HalfPlane.zero := by
        rw [ne_eq, halfPlane_toHalfPlane_eq_zero_iff_cc]
        rintro ⟨hp0, hq0⟩
        simp only [hp0, mul_zero, add_zero] at hq0
        exact hs (HalfPlane.ext (by simpa using hp0) (by simpa using hq0))
      rw [mtBasisElem_of_ne_zero A n hs, mtBasisElem_of_ne_zero A n hne, map_mul, map_pow,
        sl2Act_eta, sl2Act_torusCurve]
      have hcoe : ((TauCeti.ModularGroup.tPrime ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
          !![1, 0; m, 1] := by
        have hSinv : ((ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
            !![0, 1; -1, 0] := by
          have hS : (ModularGroup.S⁻¹ : SL(2, ℤ)) = -ModularGroup.S := by
            apply inv_eq_of_mul_eq_one_right; apply Subtype.ext
            rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
              ModularGroup.coe_S]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two]
          rw [hS, Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_S]
          ext i j; fin_cases i <;> fin_cases j <;> simp
        have hconj : (TauCeti.ModularGroup.tPrime : SL(2, ℤ)) =
            MulAut.conj ModularGroup.S ModularGroup.T⁻¹ := by
          apply Subtype.ext
          simp only [MulAut.conj_apply, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
            ModularGroup.coe_T_inv, hSinv, TauCeti.ModularGroup.coe_tPrime]
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hconj, ← map_zpow, MulAut.conj_apply, inv_zpow']
        simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, hSinv,
          ModularGroup.coe_T_zpow]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hcoe]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero]
      rw [torusCurve_halfPlane_cc, add_comm (m * s.p) s.q]

private lemma evalSlope_single_rev (A : Rˣ) (s : HalfPlane) (p : R[X]) :
    evalSlope (R := R) A (Finsupp.single (HalfPlane.toHalfPlane s.q s.p) p) =
      rev A (evalSlope A (Finsupp.single s p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Finsupp.single_add, Finsupp.single_add, evalSlope_add, evalSlope_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, evalSlope_single_monomial, evalSlope_single_monomial,
      map_smul]
    congr 1
    by_cases hs : s = HalfPlane.zero
    · subst hs
      simp [mtBasisElem_zero_slope, rev_eta_pow_cc]
    · have hne : HalfPlane.toHalfPlane s.q s.p ≠ HalfPlane.zero := by
        rw [ne_eq, halfPlane_toHalfPlane_eq_zero_iff_cc]
        rintro ⟨hq0, hp0⟩
        exact hs (HalfPlane.ext (by simp [hp0]) (by simp [hq0]))
      rw [mtBasisElem_of_ne_zero A n hs, mtBasisElem_of_ne_zero A n hne, rev_mul,
        rev_eta_pow_cc, rev_torusCurve, torusCurve_halfPlane_cc,
        ((commute_eta A (torusCurve A s.q s.p)).pow_left n).eq]

private lemma evalSlope_single_opp (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R))
    (s : HalfPlane) (p : R[X]) :
    evalSlope (R := R) A
        (Finsupp.single (HalfPlane.toHalfPlane s.p (s.p - s.q)) (Polynomial.map σ p)) =
      opp σ hσA (evalSlope A (Finsupp.single s p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, Finsupp.single_add, Finsupp.single_add, evalSlope_add, evalSlope_add,
      map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, evalSlope_single_monomial,
      evalSlope_single_monomial, opp_def, oppHom_smul, ← opp_def]
    congr 1
    by_cases hs : s = HalfPlane.zero
    · subst hs
      simp [mtBasisElem_zero_slope, opp_eta]
    · have hne : HalfPlane.toHalfPlane s.p (s.p - s.q) ≠ HalfPlane.zero := by
        rw [ne_eq, halfPlane_toHalfPlane_eq_zero_iff_cc]
        rintro ⟨hp0, hq0⟩
        exact hs (HalfPlane.ext (by simp [hp0]) (by simp; omega))
      rw [mtBasisElem_of_ne_zero A n hs, mtBasisElem_of_ne_zero A n hne, map_mul, map_pow,
        opp_eta, opp_torusCurve, torusCurve_halfPlane_cc]

/-- Computable curve embedding `(a, b)_T` in `CompSlope R`. -/
def compSlopeOfCurve [DecidableEq R] (a b : ℤ) : CompSlope R :=
  if a = 0 ∧ b = 0 then [(HalfPlane.zero, compPolyConst 2)]
  else [(HalfPlane.toHalfPlane a b, compPolyConst 1)]

@[simp]
theorem compSlopeToCoords_ofCurve [DecidableEq R] (a b : ℤ) :
    compSlopeToCoords (R := R) (compSlopeOfCurve a b) = slopeOfCurve a b := by
  have hne : Nonempty Rˣ := ⟨1⟩
  let A : Rˣ := 1
  apply evalSlope_injective (R := R) A
  rw [evalSlope_slopeOfCurve, compSlopeOfCurve]
  split_ifs with h
  · rw [compSlopeToCoords_cons, compSlopeToCoords_nil, add_zero, compPolyToPoly_const,
      evalSlope_single_C, mtBasisElem_zero_slope, h.1, h.2, torusCurve_zero_zero, pow_zero]
  · have hne0 : HalfPlane.toHalfPlane a b ≠ HalfPlane.zero := by
      rwa [ne_eq, halfPlane_toHalfPlane_eq_zero_iff_cc]
    rw [compSlopeToCoords_cons, compSlopeToCoords_nil, add_zero, compPolyToPoly_const,
      evalSlope_single_C, one_smul, mtBasisElem_of_ne_zero A 0 hne0, pow_zero, one_mul,
      torusCurve_halfPlane_cc]

/-- Computable `C r • c` in `CompSlope R`. -/
def compSlopeCSmul [DecidableEq R] (r : R) (c : CompSlope R) : ExecM (CompSlope R) := do
  tickOps (c.length + 1)
  if r = 0 then pure []
  else pure (c.map fun x ↦ (x.1, compPolySmul r x.2))

@[simp]
theorem compSlopeToCoords_CSmul [DecidableEq R] (r : R) (c : CompSlope R) :
    compSlopeToCoords (compSlopeCSmul r c).1 = Polynomial.C r • compSlopeToCoords c := by
  rw [compSlopeCSmul]
  dsimp only [bind, execBind, pure, execPure, tickOps]
  split_ifs with hr
  · simp [hr]
  · induction c with
    | nil => simp
    | cons x c ih =>
      simp only [List.map_cons, compSlopeToCoords_cons, ih, smul_add,
        Finsupp.smul_single, smul_eq_mul, compPolyToPoly_smul]

/-- Computable $\eta$-multiplication `X * c` in `CompSlope R`. -/
def compSlopeMulEta [DecidableEq R] (c : CompSlope R) : ExecM (CompSlope R) := do
  tickOps (c.length + 1)
  pure (c.map fun x ↦ (x.1, compPolyMulX x.2))

@[simp]
theorem compSlopeToCoords_mulEta [DecidableEq R] (c : CompSlope R) :
    compSlopeToCoords (compSlopeMulEta c).1 = slopeMulEta (compSlopeToCoords c) := by
  let A : Rˣ := 1
  apply evalSlope_injective (R := R) A
  rw [evalSlope_slopeMulEta, compSlopeMulEta]
  dsimp only [bind, execBind, pure, execPure, tickOps]
  induction c with
  | nil => simp
  | cons x c ih =>
    simp only [List.map_cons, compSlopeToCoords_cons, evalSlope_add, compPolyToPoly_mulX,
      evalSlope_single_mulX, ih, mul_add]

/-- Computable $\mathrm{SL}(2, \mathbb{Z})$ action on `CompSlope R`. -/
def compSlopeSL2 (γ : SL(2, ℤ)) (c : CompSlope R) : ExecM (CompSlope R) := do
  tickOps (c.length + 1)
  pure (c.map fun x ↦ (actHalfPlane γ x.1, x.2))

@[simp]
theorem compSlopeToCoords_SL2 (γ : SL(2, ℤ)) (c : CompSlope R) :
    compSlopeToCoords (compSlopeSL2 γ c).1 = slopeSL2 γ (compSlopeToCoords c) := by
  let A : Rˣ := 1
  apply evalSlope_injective (R := R) A
  rw [evalSlope_slopeSL2, compSlopeSL2]
  dsimp only [bind, execBind, pure, execPure, tickOps]
  induction c with
  | nil => simp
  | cons x c ih =>
    simp only [List.map_cons, compSlopeToCoords_cons, evalSlope_add, evalSlope_single_sl2, ih,
      map_add]

/-- Computable $n$-th Dehn twist `tw^n` on `CompSlope R`. -/
def compSlopeTwPow (n : ℤ) (c : CompSlope R) : ExecM (CompSlope R) := do
  tickOps (c.length + 1)
  pure (c.map fun x ↦ (HalfPlane.toHalfPlane x.1.p (x.1.q + n * x.1.p), x.2))

@[simp]
theorem compSlopeToCoords_twPow (n : ℤ) (c : CompSlope R) :
    compSlopeToCoords (compSlopeTwPow n c).1 = slopeTwPow n (compSlopeToCoords c) := by
  let A : Rˣ := 1
  apply evalSlope_injective (R := R) A
  rw [evalSlope_slopeTwPow, compSlopeTwPow]
  dsimp only [bind, execBind, pure, execPure, tickOps]
  induction c with
  | nil => simp
  | cons x c ih =>
    simp only [List.map_cons, compSlopeToCoords_cons, evalSlope_add, evalSlope_single_twPow, ih,
      map_add]

/-- Computable reverse involution `rev` on `CompSlope R`. -/
def compSlopeRev (c : CompSlope R) : ExecM (CompSlope R) := do
  tickOps (c.length + 1)
  pure (c.map fun x ↦ (HalfPlane.toHalfPlane x.1.q x.1.p, x.2))

@[simp]
theorem compSlopeToCoords_rev (c : CompSlope R) :
    compSlopeToCoords (compSlopeRev c).1 = slopeRev (compSlopeToCoords c) := by
  let A : Rˣ := 1
  apply evalSlope_injective (R := R) A
  rw [evalSlope_slopeRev, compSlopeRev]
  dsimp only [bind, execBind, pure, execPure, tickOps]
  induction c with
  | nil => simp
  | cons x c ih =>
    simp only [List.map_cons, compSlopeToCoords_cons, evalSlope_add, evalSlope_single_rev, ih,
      map_add]

/-- Computable $\sigma$-semilinear opposition `opp` on `CompSlope R`. -/
def compSlopeOpp [DecidableEq R] (σ : R →+* R) (c : CompSlope R) : ExecM (CompSlope R) := do
  tickOps (c.length + 1)
  pure (c.map fun x ↦ (HalfPlane.toHalfPlane x.1.p (x.1.p - x.1.q), compPolyMap σ x.2))

theorem compSlopeToCoords_opp [DecidableEq R] {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (c : CompSlope R) :
    compSlopeToCoords (compSlopeOpp σ c).1 = slopeOpp σ (compSlopeToCoords c) := by
  apply evalSlope_injective (R := R) A
  rw [evalSlope_slopeOpp σ hσA, compSlopeOpp]
  dsimp only [bind, execBind, pure, execPure, tickOps]
  induction c with
  | nil => simp
  | cons x c ih =>
    simp only [List.map_cons, compSlopeToCoords_cons, evalSlope_add, compPolyToPoly_map,
      evalSlope_single_opp σ hσA, ih, map_add]

/-- Computable vertical reflection `refl = tw⁻¹ ∘ opp` on `CompSlope R`. -/
def compSlopeRefl [DecidableEq R] (σ : R →+* R) (c : CompSlope R) : ExecM (CompSlope R) := do
  let c₁ ← compSlopeOpp σ c
  compSlopeTwPow (-1) c₁

theorem compSlopeToCoords_refl [DecidableEq R] {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (c : CompSlope R) :
    compSlopeToCoords (compSlopeRefl σ c).1 = slopeRefl σ (compSlopeToCoords c) := by
  rw [compSlopeRefl, execBind_fst, compSlopeToCoords_twPow, compSlopeToCoords_opp hσA]
  apply evalSlope_injective (R := R) A
  rw [evalSlope_slopeRefl σ hσA, evalSlope_slopeTwPow, evalSlope_slopeOpp σ hσA, zpow_neg_one,
    opp_def, oppHom_def, tw_def]
  exact (tauMinus (R := R) A).symm_apply_apply _

end CompSlopeOps

section CompSlopeProps

variable {R : Type*}

theorem compSlopeOfCurve_length [CommRing R] [DecidableEq R] (a b : ℤ) :
    (compSlopeOfCurve (R := R) a b).length = 1 := by
  rw [compSlopeOfCurve]; split_ifs <;> rfl

theorem compSlopeOfCurve_mem [CommRing R] [DecidableEq R] (a b : ℤ) {x : HalfPlane × List R}
    (hx : x ∈ compSlopeOfCurve (R := R) a b) :
    x.1 = HalfPlane.toHalfPlane a b := by
  rw [compSlopeOfCurve] at hx
  split_ifs at hx with h
  · rw [List.mem_singleton] at hx; rw [hx, h.1, h.2, HalfPlane.toHalfPlane_zero]
  · rw [List.mem_singleton] at hx; rw [hx]

theorem compSlopeCSmul_length_le [CommRing R] [DecidableEq R] (r : R) (c : CompSlope R) :
    (compSlopeCSmul r c).1.length ≤ c.length := by
  rw [compSlopeCSmul]; dsimp only [bind, execBind, pure, execPure, tickOps]
  split_ifs <;> simp

theorem compSlopeCSmul_ops [CommRing R] [DecidableEq R] (r : R) (c : CompSlope R) :
    (compSlopeCSmul r c).2.ops = c.length + 1 := by
  rw [compSlopeCSmul]; simp [bind, execBind, pure, execPure, tickOps]; split_ifs <;> rfl

theorem compSlopeCSmul_space [CommRing R] [DecidableEq R] (r : R) (c : CompSlope R) :
    (compSlopeCSmul r c).2.space = 0 := by
  rw [compSlopeCSmul]; simp [bind, execBind, pure, execPure, tickOps]; split_ifs <;> rfl

theorem compSlopeCSmul_mem_fst [CommRing R] [DecidableEq R] (r : R) {c : CompSlope R}
    {x : HalfPlane × List R} (hx : x ∈ (compSlopeCSmul r c).1) :
    ∃ y ∈ c, x.1 = y.1 := by
  rw [compSlopeCSmul] at hx; dsimp only [bind, execBind, pure, execPure, tickOps] at hx
  split_ifs at hx with hr
  · simp at hx
  · rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, rfl⟩

theorem compSlopeMulEta_length [CommRing R] [DecidableEq R] (c : CompSlope R) :
    (compSlopeMulEta c).1.length = c.length := by
  rw [compSlopeMulEta]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeMulEta_ops [CommRing R] [DecidableEq R] (c : CompSlope R) :
    (compSlopeMulEta c).2.ops = c.length + 1 := by
  rw [compSlopeMulEta]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeMulEta_space [CommRing R] [DecidableEq R] (c : CompSlope R) :
    (compSlopeMulEta c).2.space = 0 := by
  rw [compSlopeMulEta]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeMulEta_mem_fst [CommRing R] [DecidableEq R] {c : CompSlope R}
    {x : HalfPlane × List R} (hx : x ∈ (compSlopeMulEta c).1) :
    ∃ y ∈ c, x.1 = y.1 := by
  rw [compSlopeMulEta] at hx; dsimp only [bind, execBind, pure, execPure, tickOps] at hx
  rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, rfl⟩

theorem compSlopeSL2_length (γ : SL(2, ℤ)) (c : CompSlope R) :
    (compSlopeSL2 γ c).1.length = c.length := by
  rw [compSlopeSL2]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeSL2_ops (γ : SL(2, ℤ)) (c : CompSlope R) :
    (compSlopeSL2 γ c).2.ops = c.length + 1 := by
  rw [compSlopeSL2]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeSL2_space (γ : SL(2, ℤ)) (c : CompSlope R) :
    (compSlopeSL2 γ c).2.space = 0 := by
  rw [compSlopeSL2]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeSL2_fst (γ : SL(2, ℤ)) (c : CompSlope R) :
    (compSlopeSL2 γ c).1.map Prod.fst = (c.map Prod.fst).map (actHalfPlane γ) := by
  rw [compSlopeSL2]; simp [bind, execBind, pure, execPure, tickOps, List.map_map, Function.comp]

theorem compSlopeTwPow_length (n : ℤ) (c : CompSlope R) :
    (compSlopeTwPow n c).1.length = c.length := by
  rw [compSlopeTwPow]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeTwPow_ops (n : ℤ) (c : CompSlope R) :
    (compSlopeTwPow n c).2.ops = c.length + 1 := by
  rw [compSlopeTwPow]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeTwPow_space (n : ℤ) (c : CompSlope R) :
    (compSlopeTwPow n c).2.space = 0 := by
  rw [compSlopeTwPow]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeTwPow_fst (n : ℤ) (c : CompSlope R) :
    (compSlopeTwPow n c).1.map Prod.fst =
      (c.map Prod.fst).map (fun s ↦ HalfPlane.toHalfPlane s.p (s.q + n * s.p)) := by
  rw [compSlopeTwPow]; simp [bind, execBind, pure, execPure, tickOps, List.map_map, Function.comp]

theorem compSlopeRev_length (c : CompSlope R) :
    (compSlopeRev c).1.length = c.length := by
  rw [compSlopeRev]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeRev_ops (c : CompSlope R) :
    (compSlopeRev c).2.ops = c.length + 1 := by
  rw [compSlopeRev]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeRev_space (c : CompSlope R) :
    (compSlopeRev c).2.space = 0 := by
  rw [compSlopeRev]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeRev_fst (c : CompSlope R) :
    (compSlopeRev c).1.map Prod.fst =
      (c.map Prod.fst).map (fun s ↦ HalfPlane.toHalfPlane s.q s.p) := by
  rw [compSlopeRev]; simp [bind, execBind, pure, execPure, tickOps, List.map_map, Function.comp]

theorem compSlopeOpp_length [CommRing R] [DecidableEq R] (σ : R →+* R) (c : CompSlope R) :
    (compSlopeOpp σ c).1.length = c.length := by
  rw [compSlopeOpp]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeOpp_ops [CommRing R] [DecidableEq R] (σ : R →+* R) (c : CompSlope R) :
    (compSlopeOpp σ c).2.ops = c.length + 1 := by
  rw [compSlopeOpp]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeOpp_space [CommRing R] [DecidableEq R] (σ : R →+* R) (c : CompSlope R) :
    (compSlopeOpp σ c).2.space = 0 := by
  rw [compSlopeOpp]; simp [bind, execBind, pure, execPure, tickOps]

theorem compSlopeOpp_fst [CommRing R] [DecidableEq R] (σ : R →+* R) (c : CompSlope R) :
    (compSlopeOpp σ c).1.map Prod.fst =
      (c.map Prod.fst).map (fun s ↦ HalfPlane.toHalfPlane s.p (s.p - s.q)) := by
  rw [compSlopeOpp]; simp [bind, execBind, pure, execPure, tickOps, List.map_map, Function.comp]

theorem compSlopeRefl_length [CommRing R] [DecidableEq R] (σ : R →+* R) (c : CompSlope R) :
    (compSlopeRefl σ c).1.length = c.length := by
  rw [compSlopeRefl, execBind_fst, compSlopeTwPow_length, compSlopeOpp_length]

theorem compSlopeRefl_ops [CommRing R] [DecidableEq R] (σ : R →+* R) (c : CompSlope R) :
    (compSlopeRefl σ c).2.ops = 2 * c.length + 2 := by
  rw [compSlopeRefl, execBind_ops, compSlopeOpp_ops, compSlopeTwPow_ops, compSlopeOpp_length]; omega

theorem compSlopeRefl_space [CommRing R] [DecidableEq R] (σ : R →+* R) (c : CompSlope R) :
    (compSlopeRefl σ c).2.space = 0 := by
  rw [compSlopeRefl, execBind_space, compSlopeOpp_space, compSlopeTwPow_space]

theorem compSlopeSL2_mem (γ : SL(2, ℤ)) {c : CompSlope R}
    {x : HalfPlane × List R} (hx : x ∈ (compSlopeSL2 γ c).1) :
    ∃ y ∈ c, x = (actHalfPlane γ y.1, y.2) := by
  rw [compSlopeSL2] at hx; dsimp only [bind, execBind, pure, execPure, tickOps] at hx
  rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, rfl⟩

theorem compSlopeTwPow_mem (n : ℤ) {c : CompSlope R}
    {x : HalfPlane × List R} (hx : x ∈ (compSlopeTwPow n c).1) :
    ∃ y ∈ c, x = (HalfPlane.toHalfPlane y.1.p (y.1.q + n * y.1.p), y.2) := by
  rw [compSlopeTwPow] at hx; dsimp only [bind, execBind, pure, execPure, tickOps] at hx
  rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, rfl⟩

theorem compSlopeRev_mem {c : CompSlope R}
    {x : HalfPlane × List R} (hx : x ∈ (compSlopeRev c).1) :
    ∃ y ∈ c, x = (HalfPlane.toHalfPlane y.1.q y.1.p, y.2) := by
  rw [compSlopeRev] at hx; dsimp only [bind, execBind, pure, execPure, tickOps] at hx
  rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, rfl⟩

theorem compSlopeOpp_mem [CommRing R] [DecidableEq R] (σ : R →+* R) {c : CompSlope R}
    {x : HalfPlane × List R} (hx : x ∈ (compSlopeOpp σ c).1) :
    ∃ y ∈ c, x = (HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q), compPolyMap σ y.2) := by
  rw [compSlopeOpp] at hx; dsimp only [bind, execBind, pure, execPure, tickOps] at hx
  rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, rfl⟩

theorem compSlopeRefl_mem_fst [CommRing R] [DecidableEq R] (σ : R →+* R) {c : CompSlope R}
    {x : HalfPlane × List R} (hx : x ∈ (compSlopeRefl σ c).1) :
    ∃ y ∈ c, x.1 = HalfPlane.toHalfPlane y.1.p (-y.1.q) := by
  rw [compSlopeRefl, execBind_fst] at hx
  obtain ⟨z, hz, hxz⟩ := compSlopeTwPow_mem (-1) hx
  obtain ⟨y, hy, hzy⟩ := compSlopeOpp_mem σ hz
  refine ⟨y, hy, ?_⟩
  rw [congrArg Prod.fst hxz, congrArg Prod.fst hzy]
  rcases halfPlane_toHalfPlane_cases_cc y.1.p (y.1.p - y.1.q) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, show y.1.p - y.1.q + -1 * y.1.p = -y.1.q by ring]
  · rw [h1, h2, show -(y.1.p - y.1.q) + -1 * -y.1.p = y.1.q by ring]
    simpa [neg_neg] using HalfPlane.toHalfPlane_neg y.1.p (-y.1.q)

end CompSlopeProps

end Papers.arxiv_2405_20159
