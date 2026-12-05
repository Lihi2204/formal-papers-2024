module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   and Pulkit Sinha, "NP-Hardness of Testing Equivalence to Sparse Polynomials and to
   Constant-Support Polynomials", lipics-icalp-2024-16, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.16. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_16.DivisibilitySupport
public import Papers.lipics_icalp_2024_16.ETsparseBase
public import Papers.lipics_icalp_2024_16.LinearPowers
public import Papers.lipics_icalp_2024_16.Problems

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Reduction Construction for Constant-Support Equivalence Testing (`ETsupport`)

This module formalizes Section 5 of `lipics-icalp-2024-16` for arbitrary constant `σ ≥ 6`
(both even and odd) over any field `F` with `char(F) = 0` or `char(F) > σ + 1`:

* Variable layout `supNumVars σ n = (σ - 5) + 2 n`, embeddings `supVarZ`, `supVarX`, `supVarY`,
  `supVarZX`, strictly decreasing `k`-subset enumeration `kSubsets`, and characteristic-aware
  exponent sequence `supExp p σ idx`.
* Polynomial gadget `etSuppPoly F σ ψ` with `R`-summands first and `P`/`Q`-summands after,
  ensuring strict monotonicity of homogeneous degrees and `polySupport (etSuppPoly F σ ψ) = σ + 1`
  (Observation 48).
* Companion modules `ETsupportForward` and `ETsupportReverse` establish Proposition 49, Lemmas
  50–51, and Proposition 52.
-/

public section

namespace Papers.lipics_icalp_2024_16

open Cslib Cslib.Complexity MvPolynomial

/-! ### Subset Enumeration, Characteristic-Aware Exponents, and Variables -/

section SupportSetup

/-- Strictly decreasing `k`-element subsets of `{0, ..., m - 1}`. -/
@[expose] def kSubsets : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | m, k + 1 => (List.range m).flatMap fun i ↦ (kSubsets i k).map fun tl ↦ i :: tl

/-- Membership characterization for `kSubsets m k`. -/
theorem mem_kSubsets (m k : ℕ) (l : List ℕ) :
    l ∈ kSubsets m k ↔ l.length = k ∧ l.Pairwise (· > ·) ∧ (∀ x ∈ l, x < m) := by
  induction k generalizing m l with
  | zero =>
    simp only [kSubsets, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, List.Pairwise.nil, fun _ h ↦ by cases h⟩
    · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    simp only [kSubsets, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨i, hi, tl, htl, rfl⟩
      obtain ⟨hlen, hpw, hlt⟩ := (ih i tl).mp htl
      refine ⟨by simpa using hlen, List.Pairwise.cons (fun y hy ↦ hlt y hy) hpw, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hi
      · exact (hlt x hxt).trans hi
    · rintro ⟨hlen, hpw, hlt⟩
      cases l with
      | nil => simp at hlen
      | cons i tl =>
        rw [List.pairwise_cons] at hpw
        have hi : i < m := hlt i List.mem_cons_self
        refine ⟨i, hi, tl, (ih i tl).mpr ⟨by simpa using hlen, hpw.2, fun x hx ↦ hpw.1 x hx⟩, rfl⟩

/-- Every list in `kSubsets m k` is duplicate-free. -/
theorem nodup_of_mem_kSubsets {m k : ℕ} {l : List ℕ} (hl : l ∈ kSubsets m k) : l.Nodup :=
  ((mem_kSubsets m k l).mp hl).2.1.imp (fun h ↦ Nat.ne_of_gt h)

/-- Every `k`-element `Finset ℕ` bounded by `m` is realized as `l.toFinset` for some
`l ∈ kSubsets m k`. -/
theorem exists_mem_kSubsets_of_finset (k : ℕ) :
    ∀ {m : ℕ} (S : Finset ℕ), S.card = k → (∀ x ∈ S, x < m) →
      ∃ l ∈ kSubsets m k, l.toFinset = S := by
  induction k with
  | zero =>
    intro m S hcard _
    refine ⟨[], (mem_kSubsets m 0 []).mpr ⟨rfl, .nil, fun _ h ↦ by cases h⟩, ?_⟩
    simp [Finset.card_eq_zero.mp hcard]
  | succ k ih =>
    intro m S hcard hlt
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let i := S.max' hne
    have hi_mem : i ∈ S := Finset.max'_mem S hne
    have hS' : (S.erase i).card = k := by rw [Finset.card_erase_of_mem hi_mem, hcard]; omega
    have hlt' : ∀ x ∈ S.erase i, x < i := fun x hx ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hne_x, hxS⟩
      exact lt_of_le_of_ne (Finset.le_max' S x hxS) hne_x
    obtain ⟨tl, htl_mem, htl_eq⟩ := ih (S.erase i) hS' hlt'
    obtain ⟨hlen, hpw, htl_lt⟩ := (mem_kSubsets i k tl).mp htl_mem
    refine ⟨i :: tl, (mem_kSubsets m (k + 1) (i :: tl)).mpr ?_, ?_⟩
    · refine ⟨by simpa using hlen, List.Pairwise.cons (fun y hy ↦ htl_lt y hy) hpw, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hlt i hi_mem
      · exact (htl_lt x hxt).trans (hlt i hi_mem)
    · rw [List.toFinset_cons, htl_eq, Finset.insert_erase hi_mem]

/-- Pair count for `Q`-summands: `σ / 2` for even `σ`, `(σ - 1) / 2` for odd `σ`. -/
@[expose] def qPairCount (σ : ℕ) : ℕ :=
  if Even σ then σ / 2 else (σ - 1) / 2

theorem two_mul_qPairCount {σ : ℕ} :
    2 * qPairCount σ + (if Even σ then 0 else 1) = σ := by
  unfold qPairCount
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he; omega
  · have hm : σ % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ he (Nat.even_iff.mpr h)
    omega

theorem qPairCount_ge_three {σ : ℕ} (hσ : 6 ≤ σ) : 3 ≤ qPairCount σ := by
  unfold qPairCount
  split_ifs with he
  · omega
  · have hm : σ % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ he (Nat.even_iff.mpr h)
    omega

/-- Total number of variables `(σ - 5) + 2 n` in the `ETsupport` reduction. -/
@[expose] def supNumVars (σ n : ℕ) : ℕ := (σ - 5) + 2 * n

/-- Specification equation for `supNumVars`. -/
theorem supNumVars_spec (σ n : ℕ) : supNumVars σ n = (σ - 5) + 2 * n := rfl

/-- Variable `z_t` (`t : Fin (σ - 5)`) inside `Fin (supNumVars σ n)`. -/
@[expose] def supVarZ (σ n : ℕ) (t : Fin (σ - 5)) : Fin (supNumVars σ n) :=
  ⟨t.1, by dsimp [supNumVars]; omega⟩

/-- Variable `x_i` (`i : Fin n`) inside `Fin (supNumVars σ n)`. -/
@[expose] def supVarX (σ n : ℕ) (i : Fin n) : Fin (supNumVars σ n) :=
  ⟨(σ - 5) + i.1, by dsimp [supNumVars]; omega⟩

/-- Variable `y_i` (`i : Fin n`) inside `Fin (supNumVars σ n)`. -/
@[expose] def supVarY (σ n : ℕ) (i : Fin n) : Fin (supNumVars σ n) :=
  ⟨(σ - 5) + n + i.1, by dsimp [supNumVars]; omega⟩

/-- Combined variable indexing `z ⊔ x` inside `Fin (supNumVars σ n)`. -/
@[expose] def supVarZX (σ n : ℕ) (j : Fin ((σ - 5) + n)) : Fin (supNumVars σ n) :=
  ⟨j.1, by dsimp [supNumVars]; omega⟩

/-- Coordinate value of `supVarZ`. -/
@[simp] theorem supVarZ_val (σ n : ℕ) (t : Fin (σ - 5)) : (supVarZ σ n t).1 = t.1 := rfl

/-- Coordinate value of `supVarX`. -/
@[simp] theorem supVarX_val (σ n : ℕ) (i : Fin n) : (supVarX σ n i).1 = (σ - 5) + i.1 := rfl

/-- Coordinate value of `supVarY`. -/
@[simp] theorem supVarY_val (σ n : ℕ) (i : Fin n) :
    (supVarY σ n i).1 = (σ - 5) + n + i.1 := rfl

/-- Coordinate value of `supVarZX`. -/
@[simp] theorem supVarZX_val (σ n : ℕ) (j : Fin ((σ - 5) + n)) :
    (supVarZX σ n j).1 = j.1 := rfl

theorem supVarZ_injective (σ n : ℕ) : Function.Injective (supVarZ σ n) := by
  intro a b h; simp only [supVarZ, Fin.ext_iff] at h; exact Fin.ext h

theorem supVarX_injective (σ n : ℕ) : Function.Injective (supVarX σ n) := by
  intro a b h; simp only [supVarX, Fin.ext_iff] at h; exact Fin.ext (by omega)

theorem supVarY_injective (σ n : ℕ) : Function.Injective (supVarY σ n) := by
  intro a b h; simp only [supVarY, Fin.ext_iff] at h; exact Fin.ext (by omega)

theorem supVarZX_injective (σ n : ℕ) : Function.Injective (supVarZX σ n) := by
  intro a b h; simp only [supVarZX, Fin.ext_iff] at h; exact Fin.ext h

theorem supVarZ_ne_supVarX {σ n : ℕ} (t : Fin (σ - 5)) (i : Fin n) :
    supVarZ σ n t ≠ supVarX σ n i := by
  simp only [supVarZ, supVarX, Fin.ext_iff, ne_eq]; omega

theorem supVarZ_ne_supVarY {σ n : ℕ} (t : Fin (σ - 5)) (i : Fin n) :
    supVarZ σ n t ≠ supVarY σ n i := by
  simp only [supVarZ, supVarY, Fin.ext_iff, ne_eq]; omega

theorem supVarX_ne_supVarY {σ n : ℕ} (i j : Fin n) :
    supVarX σ n i ≠ supVarY σ n j := by
  simp only [supVarX, supVarY, Fin.ext_iff, ne_eq]; omega

theorem supVarZX_ne_supVarY {σ n : ℕ} (j : Fin ((σ - 5) + n)) (i : Fin n) :
    supVarZX σ n j ≠ supVarY σ n i := by
  simp only [supVarZX, supVarY, Fin.ext_iff, ne_eq]; omega

/-- Characteristic-aware exponent sequence: `σ + 1 + idx` in characteristic `0`, or
`p ^ (2 + idx) - 1` when `p ≥ 2`. -/
@[expose] def supExp (p σ idx : ℕ) : ℕ :=
  if p ≤ 1 then σ + 1 + idx else p ^ (2 + idx) - 1

/-- Specification equation for `supExp`. -/
theorem supExp_def_eq (p σ idx : ℕ) :
    supExp p σ idx = if p ≤ 1 then σ + 1 + idx else p ^ (2 + idx) - 1 := rfl

theorem supExp_spec (F : Type*) [Field F] {σ : ℕ} (hσ : 6 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F) (idx : ℕ) :
    σ + 1 ≤ supExp (ringChar F) σ idx ∧
      SupportCharCond F σ (supExp (ringChar F) σ idx) ∧
      SupportCharCond F (σ + 1) (supExp (ringChar F) σ idx) := by
  unfold supExp
  split_ifs with hp
  · have h0 : ringChar F = 0 := by
      rcases hchar with h0 | hgt
      · exact h0
      · omega
    exact ⟨by omega, Or.inl h0, Or.inl h0⟩
  · have hp_gt : σ + 1 < ringChar F := by
      rcases hchar with h0 | hgt
      · omega
      · exact hgt
    have hp2 : 2 ≤ ringChar F := by omega
    have hpow : ringChar F ^ 2 ≤ ringChar F ^ (2 + idx) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsq : ringChar F * 2 ≤ ringChar F ^ 2 := by nlinarith
    have hge : σ + 1 ≤ ringChar F ^ (2 + idx) - 1 := by omega
    exact ⟨hge, Or.inr (Or.inr ⟨by omega, 2 + idx, rfl⟩),
      Or.inr (Or.inr ⟨hp_gt, 2 + idx, rfl⟩)⟩

theorem supExp_strictMono {p σ i j : ℕ} (hp : p = 0 ∨ σ + 1 < p) (_hσ : 6 ≤ σ) (hij : i < j) :
    supExp p σ i < supExp p σ j := by
  unfold supExp
  split_ifs with hp1
  · omega
  · have hp2 : 2 ≤ p := by
      rcases hp with h0 | hgt
      · omega
      · omega
    have hlt : p ^ (2 + i) < p ^ (2 + j) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h1 : 1 ≤ p ^ (2 + i) := Nat.one_le_pow _ _ (by omega)
    omega

end SupportSetup

/-! ### Polynomial Construction `etSuppPoly` and Observation 48 -/

section SupportPoly

/-- Clause gadget `R_k` in `etSuppPoly`:
`(∏_{r=1}^3 (y_{j_r} - (if pol_r then 0 else 1) x_{j_r}))^2 * (∏_t z_t)^{d_k}`. -/
@[expose] noncomputable def supClausePoly (F : Type*) [CommRing F] (σ : ℕ) (ψ : Normalized3CNF)
    (k : ℕ) (c : Clause3) : MvPolynomial (Fin (supNumVars σ ψ.numVars)) F :=
  if h : ψ.numVars = 0 then 0 else
  let n := ψ.numVars
  let j1 : Fin n := ⟨min c.l1.1 (n - 1), by omega⟩
  let j2 : Fin n := ⟨min c.l2.1 (n - 1), by omega⟩
  let j3 : Fin n := ⟨min c.l3.1 (n - 1), by omega⟩
  let a1 : F := if c.l1.2 then 0 else 1
  let a2 : F := if c.l2.2 then 0 else 1
  let a3 : F := if c.l3.2 then 0 else 1
  let d := supExp (ringChar F) σ k
  ((X (supVarY σ n j1) - C a1 * X (supVarX σ n j1)) *
   (X (supVarY σ n j2) - C a2 * X (supVarX σ n j2)) *
   (X (supVarY σ n j3) - C a3 * X (supVarX σ n j3))) ^ 2 *
    (∏ t : Fin (σ - 5), X (supVarZ σ n t)) ^ d

/-- Specification equation for `supClausePoly`. -/
theorem supClausePoly_spec (F : Type*) [CommRing F] (σ : ℕ) (ψ : Normalized3CNF)
    (k : ℕ) (c : Clause3) :
    supClausePoly F σ ψ k c =
      if h : ψ.numVars = 0 then 0 else
      let n := ψ.numVars
      let j1 : Fin n := ⟨min c.l1.1 (n - 1), by omega⟩
      let j2 : Fin n := ⟨min c.l2.1 (n - 1), by omega⟩
      let j3 : Fin n := ⟨min c.l3.1 (n - 1), by omega⟩
      let a1 : F := if c.l1.2 then 0 else 1
      let a2 : F := if c.l2.2 then 0 else 1
      let a3 : F := if c.l3.2 then 0 else 1
      let d := supExp (ringChar F) σ k
      ((X (supVarY σ n j1) - C a1 * X (supVarX σ n j1)) *
       (X (supVarY σ n j2) - C a2 * X (supVarX σ n j2)) *
       (X (supVarY σ n j3) - C a3 * X (supVarX σ n j3))) ^ 2 *
        (∏ t : Fin (σ - 5), X (supVarZ σ n t)) ^ d := rfl

/-- Single `P`-summand for a `σ`-element subset list `l` of `Fin ((σ - 5) + n)`. -/
@[expose] noncomputable def supPPoly (F : Type*) [CommRing F] (σ n idx : ℕ) (l : List ℕ) :
    MvPolynomial (Fin (supNumVars σ n)) F :=
  ((l.map fun j ↦
    if h : j < (σ - 5) + n then X (supVarZX σ n ⟨j, h⟩) else (1 : MvPolynomial _ F)).prod) ^
    supExp (ringChar F) σ idx

/-- Specification equation for `supPPoly`. -/
theorem supPPoly_spec (F : Type*) [CommRing F] (σ n idx : ℕ) (l : List ℕ) :
    supPPoly F σ n idx l =
      ((l.map fun j ↦
        if h : j < (σ - 5) + n then X (supVarZX σ n ⟨j, h⟩) else (1 : MvPolynomial _ F)).prod) ^
        supExp (ringChar F) σ idx := rfl

/-- Single `Q`-summand for a `qPairCount σ`-element subset list `l` of `Fin n`. -/
@[expose] noncomputable def supQPoly (F : Type*) [CommRing F] (σ n idx : ℕ) (l : List ℕ) :
    MvPolynomial (Fin (supNumVars σ n)) F :=
  let pairProd := (l.map fun i ↦
    if h : i < n then X (supVarX σ n ⟨i, h⟩) * X (supVarY σ n ⟨i, h⟩)
    else (1 : MvPolynomial _ F)).prod
  let base := if Even σ then pairProd
    else if hz : 0 < σ - 5 then X (supVarZ σ n ⟨0, hz⟩) * pairProd else pairProd
  base ^ supExp (ringChar F) σ idx

/-- Specification equation for `supQPoly`. -/
theorem supQPoly_spec (F : Type*) [CommRing F] (σ n idx : ℕ) (l : List ℕ) :
    supQPoly F σ n idx l =
      (let pairProd := (l.map fun i ↦
        if h : i < n then X (supVarX σ n ⟨i, h⟩) * X (supVarY σ n ⟨i, h⟩)
        else (1 : MvPolynomial _ F)).prod
       let base := if Even σ then pairProd
         else if hz : 0 < σ - 5 then X (supVarZ σ n ⟨0, hz⟩) * pairProd else pairProd
       base ^ supExp (ringChar F) σ idx) := rfl

/-- List of `P`-indices (decreasing `σ`-subsets of `(σ - 5) + n`). -/
@[expose] def supPList (σ n : ℕ) : List (List ℕ) :=
  kSubsets ((σ - 5) + n) σ

/-- Specification equation for `supPList`. -/
theorem supPList_spec (σ n : ℕ) : supPList σ n = kSubsets ((σ - 5) + n) σ := rfl

/-- List of `Q`-indices (decreasing `qPairCount σ`-subsets of `n`). -/
@[expose] def supQList (σ n : ℕ) : List (List ℕ) :=
  kSubsets n (qPairCount σ)

/-- Specification equation for `supQList`. -/
theorem supQList_spec (σ n : ℕ) : supQList σ n = kSubsets n (qPairCount σ) := rfl

/-- Sum of all `R_k` clause gadgets (`0 ≤ k < m`). -/
@[expose] noncomputable def supRSum (F : Type*) [CommRing F] (σ : ℕ) (ψ : Normalized3CNF) :
    MvPolynomial (Fin (supNumVars σ ψ.numVars)) F :=
  ∑ k ∈ Finset.range ψ.clauses.length,
    supClausePoly F σ ψ k (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩)

/-- Specification equation for `supRSum`. -/
theorem supRSum_spec (F : Type*) [CommRing F] (σ : ℕ) (ψ : Normalized3CNF) :
    supRSum F σ ψ =
      ∑ k ∈ Finset.range ψ.clauses.length,
        supClausePoly F σ ψ k (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩) := rfl

/-- Sum of all `P`-summands (`m ≤ idx < m + |P|`). -/
@[expose] noncomputable def supPSum (F : Type*) [CommRing F] (σ : ℕ) (ψ : Normalized3CNF) :
    MvPolynomial (Fin (supNumVars σ ψ.numVars)) F :=
  let ps := supPList σ ψ.numVars
  ∑ j ∈ Finset.range ps.length, supPPoly F σ ψ.numVars (ψ.clauses.length + j) (ps.getD j [])

/-- Specification equation for `supPSum`. -/
theorem supPSum_spec (F : Type*) [CommRing F] (σ : ℕ) (ψ : Normalized3CNF) :
    supPSum F σ ψ =
      let ps := supPList σ ψ.numVars
      ∑ j ∈ Finset.range ps.length,
        supPPoly F σ ψ.numVars (ψ.clauses.length + j) (ps.getD j []) := rfl

/-- Sum of all `Q`-summands (`m + |P| ≤ idx < m + |P| + |Q|`). -/
@[expose] noncomputable def supQSum (F : Type*) [CommRing F] (σ : ℕ) (ψ : Normalized3CNF) :
    MvPolynomial (Fin (supNumVars σ ψ.numVars)) F :=
  let ps := supPList σ ψ.numVars
  let qs := supQList σ ψ.numVars
  ∑ j ∈ Finset.range qs.length,
    supQPoly F σ ψ.numVars (ψ.clauses.length + ps.length + j) (qs.getD j [])

/-- Specification equation for `supQSum`. -/
theorem supQSum_spec (F : Type*) [CommRing F] (σ : ℕ) (ψ : Normalized3CNF) :
    supQSum F σ ψ =
      let ps := supPList σ ψ.numVars
      let qs := supQList σ ψ.numVars
      ∑ j ∈ Finset.range qs.length,
        supQPoly F σ ψ.numVars (ψ.clauses.length + ps.length + j) (qs.getD j []) := rfl

/-- Full polynomial gadget `f = supRSum + supPSum + supQSum` of Section 5.1. -/
@[expose] noncomputable def etSuppPoly (F : Type*) [CommRing F] (σ : ℕ) (ψ : Normalized3CNF) :
    MvPolynomial (Fin (supNumVars σ ψ.numVars)) F :=
  supRSum F σ ψ + supPSum F σ ψ + supQSum F σ ψ

/-- Specification equation for `etSuppPoly`. -/
theorem etSuppPoly_spec (F : Type*) [CommRing F] (σ : ℕ) (ψ : Normalized3CNF) :
    etSuppPoly F σ ψ = supRSum F σ ψ + supPSum F σ ψ + supQSum F σ ψ := rfl

/-- `supClausePoly` is homogeneous of degree `6 + (σ - 5) * supExp (ringChar F) σ k`. -/
theorem supClausePoly_isHomogeneous (F : Type*) [CommRing F] {σ : ℕ} {ψ : Normalized3CNF}
    (k : ℕ) (c : Clause3) :
    (supClausePoly F σ ψ k c).IsHomogeneous (6 + (σ - 5) * supExp (ringChar F) σ k) := by
  dsimp only [supClausePoly]
  by_cases hn0 : ψ.numVars = 0
  · simp only [hn0, ↓reduceDIte]; exact isHomogeneous_zero _ _ _
  · simp only [hn0, ↓reduceDIte]
    have hlin : ∀ (v₁ v₂ : Fin (supNumVars σ ψ.numVars)) (a : F),
        IsLinearForm (X v₁ - C a * X v₂ : MvPolynomial _ F) := fun v₁ v₂ a ↦ by
      rw [sub_eq_add_neg]
      exact (isHomogeneous_X F v₁).add (isHomogeneous_C_mul (isHomogeneous_X F v₂) _ |>.neg)
    have hfac3 :
        (((X (supVarY σ ψ.numVars ⟨min c.l1.1 (ψ.numVars - 1), by omega⟩) -
            C (if c.l1.2 then (0 : F) else 1) *
              X (supVarX σ ψ.numVars ⟨min c.l1.1 (ψ.numVars - 1), by omega⟩)) *
          (X (supVarY σ ψ.numVars ⟨min c.l2.1 (ψ.numVars - 1), by omega⟩) -
            C (if c.l2.2 then (0 : F) else 1) *
              X (supVarX σ ψ.numVars ⟨min c.l2.1 (ψ.numVars - 1), by omega⟩)) *
          (X (supVarY σ ψ.numVars ⟨min c.l3.1 (ψ.numVars - 1), by omega⟩) -
            C (if c.l3.2 then (0 : F) else 1) *
              X (supVarX σ ψ.numVars ⟨min c.l3.1 (ψ.numVars - 1), by omega⟩)) :
            MvPolynomial _ F)).IsHomogeneous 3 :=
      (((hlin _ _ _).mul (hlin _ _ _)).mul (hlin _ _ _))
    have hleft := hfac3.pow 2
    have hprod_z : (∏ t : Fin (σ - 5), (X (supVarZ σ ψ.numVars t) : MvPolynomial _ F)).IsHomogeneous
        (σ - 5) := by
      have hsum := IsHomogeneous.prod (Finset.univ : Finset (Fin (σ - 5)))
        (fun t : Fin (σ - 5) ↦ (X (supVarZ σ ψ.numVars t) : MvPolynomial _ F))
        (fun _ ↦ 1) (fun t _ ↦ isHomogeneous_X F _)
      simpa using hsum
    have hright := hprod_z.pow (supExp (ringChar F) σ k)
    exact hleft.mul hright

/-- Each `P`-summand `supPPoly F σ n idx l` (when `l ∈ supPList σ n`) is homogeneous of degree
`σ * supExp (ringChar F) σ idx`. -/
theorem supPPoly_isHomogeneous (F : Type*) [CommRing F] {σ n idx : ℕ} {l : List ℕ}
    (hl : l ∈ supPList σ n) :
    (supPPoly F σ n idx l).IsHomogeneous (σ * supExp (ringChar F) σ idx) := by
  obtain ⟨hlen, _, hlt⟩ := (mem_kSubsets _ _ l).mp hl
  dsimp only [supPPoly]
  have hbase : ∀ (l' : List ℕ), (∀ x ∈ l', x < (σ - 5) + n) →
      ((l'.map fun j ↦
        if h : j < (σ - 5) +
          n then X (supVarZX σ n ⟨j, h⟩) else (1 : MvPolynomial _ F)).prod).IsHomogeneous
        l'.length := by
    intro l'
    induction l' with
    | nil =>
      intro _
      simpa using (isHomogeneous_one (Fin (supNumVars σ n)) F)
    | cons a tl ih =>
      intro hlt'
      have ha : a < (σ - 5) + n := hlt' a List.mem_cons_self
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm tl.length 1]
      simp only [ha, ↓reduceDIte]
      exact (isHomogeneous_X F _).mul (ih fun x hx ↦ hlt' x (List.mem_cons_of_mem a hx))
  have hb := hbase l hlt
  rw [hlen] at hb
  exact hb.pow _

/-- Each `Q`-summand `supQPoly F σ n idx l` (when `6 ≤ σ` and `l ∈ supQList σ n`) is homogeneous
of degree `σ * supExp (ringChar F) σ idx`. -/
theorem supQPoly_isHomogeneous (F : Type*) [CommRing F] {σ n idx : ℕ} (_hσ : 6 ≤ σ) {l : List ℕ}
    (hl : l ∈ supQList σ n) :
    (supQPoly F σ n idx l).IsHomogeneous (σ * supExp (ringChar F) σ idx) := by
  obtain ⟨hlen, _, hlt⟩ := (mem_kSubsets _ _ l).mp hl
  dsimp only [supQPoly]
  have hpair : ∀ (l' : List ℕ), (∀ x ∈ l', x < n) →
      ((l'.map fun i ↦
        if h : i < n then X (supVarX σ n ⟨i, h⟩) * X (supVarY σ n ⟨i, h⟩)
        else (1 : MvPolynomial _ F)).prod).IsHomogeneous (2 * l'.length) := by
    intro l'
    induction l' with
    | nil =>
      intro _
      simpa using (isHomogeneous_one (Fin (supNumVars σ n)) F)
    | cons a tl ih =>
      intro hlt'
      have ha : a < n := hlt' a List.mem_cons_self
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.mul_succ, add_comm (2 * tl.length) 2]
      simp only [ha, ↓reduceDIte]
      exact ((isHomogeneous_X F _).mul (isHomogeneous_X F _)).mul
        (ih fun x hx ↦ hlt' x (List.mem_cons_of_mem a hx))
  have hp := hpair l hlt
  rw [hlen] at hp
  have hbase : (if Even σ then
      (l.map fun i ↦
        if h : i < n then X (supVarX σ n ⟨i, h⟩) * X (supVarY σ n ⟨i, h⟩)
        else (1 : MvPolynomial _ F)).prod
      else if hz : 0 < σ - 5 then
        X (supVarZ σ n ⟨0, hz⟩) * (l.map fun i ↦
          if h : i < n then X (supVarX σ n ⟨i, h⟩) * X (supVarY σ n ⟨i, h⟩)
          else (1 : MvPolynomial _ F)).prod
      else
        (l.map fun i ↦
          if h : i < n then X (supVarX σ n ⟨i, h⟩) * X (supVarY σ n ⟨i, h⟩)
          else (1 : MvPolynomial _ F)).prod).IsHomogeneous σ := by
    by_cases he : Even σ
    · simp only [he, ↓reduceIte]
      have h2q : 2 * qPairCount σ = σ := by
        have := two_mul_qPairCount (σ := σ)
        simpa [he] using this
      have hp' := hp
      rwa [h2q] at hp'
    · have hz : 0 < σ - 5 := by
        have hm : σ % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ he (Nat.even_iff.mpr h)
        omega
      simp only [he, hz, ↓reduceIte, ↓reduceDIte]
      have h2q : 1 + 2 * qPairCount σ = σ := by
        have := two_mul_qPairCount (σ := σ)
        simp only [he, ↓reduceIte] at this
        omega
      have hmul := (isHomogeneous_X F (supVarZ σ n ⟨0, hz⟩)).mul hp
      rwa [h2q] at hmul
  exact hbase.pow _

/-- Support of a sum of homogeneous polynomials of pairwise distinct degrees equals the supremum
of their supports. -/
theorem polySupport_sum_of_homogeneous_distinct {R V ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial V R) (deg : ι → ℕ)
    (hhom : ∀ i ∈ s, (f i).IsHomogeneous (deg i))
    (hinj : Set.InjOn deg s) :
    polySupport (∑ i ∈ s, f i) = s.sup fun i ↦ polySupport (f i) := by
  classical
  refine polySupport_sum_of_pairwise_disjoint_support s f fun i hi j hj hij ↦ ?_
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro m hmi hmj
  have di : Finsupp.degree m = deg i := by
    have := hhom i hi (mem_support_iff.mp hmi)
    rwa [weight_one_eq_degree] at this
  have dj : Finsupp.degree m = deg j := by
    have := hhom j hj (mem_support_iff.mp hmj)
    rwa [weight_one_eq_degree] at this
  exact hij (hinj hi hj (di.symm.trans dj))

/-- All `m + |P| + |Q|` summands of `etSuppPoly` (indexed by `Fin (m + |P| + |Q|)`) have strictly
increasing homogeneous degrees. -/
theorem etSuppSummand_degrees_strictMono {p σ m _lenP _lenQ i j : ℕ}
    (hp : p = 0 ∨ σ + 1 < p) (hσ : 6 ≤ σ) (hij : i < j) :
    (if i < m then 6 + (σ - 5) * supExp p σ i else σ * supExp p σ i) <
      (if j < m then 6 + (σ - 5) * supExp p σ j else σ * supExp p σ j) := by
  have hexp_lt : supExp p σ i < supExp p σ j := supExp_strictMono hp hσ hij
  have hexp_j7 : 7 ≤ supExp p σ j := by
    unfold supExp
    split_ifs with hp1
    · omega
    · have hp_gt : σ + 1 < p := by
        rcases hp with h0 | hgt
        · omega
        · exact hgt
      have hsq : p * p ≤ p ^ (2 + j) := by
        calc p * p = p ^ 2 := by ring
          _ ≤ p ^ (2 + j) := Nat.pow_le_pow_right (by omega) (by omega)
      have h64 : 8 * 8 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
      omega
  split_ifs with hi hj
  · have h1 : (σ - 5) * supExp p σ i < (σ - 5) * supExp p σ j :=
      Nat.mul_lt_mul_of_pos_left hexp_lt (by omega)
    omega
  · have hmul : (σ - 5) * supExp p σ i ≤ (σ - 5) * supExp p σ j :=
      Nat.mul_le_mul_left _ hexp_lt.le
    have hsplit : σ * supExp p σ j = (σ - 5) * supExp p σ j + 5 * supExp p σ j := by
      rw [← add_mul]; congr 1; omega
    omega
  · omega
  · exact Nat.mul_lt_mul_of_pos_left hexp_lt (by omega)

/-- Indexed summand of `etSuppPoly F σ ψ` (`0 ≤ idx < m + |P| + |Q|`). -/
@[expose] noncomputable def etSuppTerm (F : Type*) [CommRing F] (σ : ℕ) (ψ : Normalized3CNF)
    (idx : ℕ) : MvPolynomial (Fin (supNumVars σ ψ.numVars)) F :=
  if idx < ψ.clauses.length then
    supClausePoly F σ ψ idx (ψ.clauses.getD idx ⟨(0, false), (0, false), (0, false)⟩)
  else if idx < ψ.clauses.length + (supPList σ ψ.numVars).length then
    supPPoly F σ ψ.numVars idx ((supPList σ ψ.numVars).getD (idx - ψ.clauses.length) [])
  else
    supQPoly F σ ψ.numVars idx
      ((supQList σ ψ.numVars).getD (idx - (ψ.clauses.length + (supPList σ ψ.numVars).length)) [])

/-- Specification equation for `etSuppTerm`. -/
theorem etSuppTerm_spec (F : Type*) [CommRing F] (σ : ℕ) (ψ : Normalized3CNF) (idx : ℕ) :
    etSuppTerm F σ ψ idx =
      if idx < ψ.clauses.length then
        supClausePoly F σ ψ idx (ψ.clauses.getD idx ⟨(0, false), (0, false), (0, false)⟩)
      else if idx < ψ.clauses.length + (supPList σ ψ.numVars).length then
        supPPoly F σ ψ.numVars idx ((supPList σ ψ.numVars).getD (idx - ψ.clauses.length) [])
      else
        supQPoly F σ ψ.numVars idx
          ((supQList σ ψ.numVars).getD
            (idx - (ψ.clauses.length + (supPList σ ψ.numVars).length)) []) := rfl

/-- Total homogeneous degree of `etSuppTerm F σ ψ idx`. -/
@[expose] def etSuppDeg (p σ m idx : ℕ) : ℕ :=
  if idx < m then 6 + (σ - 5) * supExp p σ idx else σ * supExp p σ idx

/-- `etSuppPoly F σ ψ` equals the indexed sum of `etSuppTerm F σ ψ idx`. -/
theorem etSuppPoly_eq_sum_etSuppTerm (F : Type*) [CommRing F] (σ : ℕ) (ψ : Normalized3CNF) :
    etSuppPoly F σ ψ =
      ∑ idx ∈ Finset.range
          (ψ.clauses.length + (supPList σ ψ.numVars).length + (supQList σ ψ.numVars).length),
        etSuppTerm F σ ψ idx := by
  let m := ψ.clauses.length
  let lenP := (supPList σ ψ.numVars).length
  let lenQ := (supQList σ ψ.numVars).length
  rw [etSuppPoly, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range m, etSuppTerm F σ ψ k = supRSum F σ ψ := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [etSuppTerm, hk]
  have h2 : ∑ j ∈ Finset.range lenP, etSuppTerm F σ ψ (m + j) = supPSum F σ ψ := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have h1' : ¬ m + j < m := by omega
    have h2' : m + j < m + lenP := by omega
    simp [etSuppTerm, m, lenP, h1', h2']
  have h3 : ∑ j ∈ Finset.range lenQ, etSuppTerm F σ ψ (m + lenP + j) = supQSum F σ ψ := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h1' : ¬ m + lenP + j < m := by omega
    have h2' : ¬ m + lenP + j < m + lenP := by omega
    simp [etSuppTerm, m, lenP, h1', h2']
  rw [h1, h2, h3]

/-- Each `etSuppTerm F σ ψ idx` (`idx < m + |P| + |Q|`) is homogeneous of degree
`etSuppDeg (ringChar F) σ ψ.clauses.length idx`. -/
theorem etSuppTerm_isHomogeneous (F : Type*) [CommRing F] {σ : ℕ} (hσ : 6 ≤ σ)
    {ψ : Normalized3CNF} {idx : ℕ}
    (hidx : idx < ψ.clauses.length + (supPList σ ψ.numVars).length +
      (supQList σ ψ.numVars).length) :
    (etSuppTerm F σ ψ idx).IsHomogeneous (etSuppDeg (ringChar F) σ ψ.clauses.length idx) := by
  dsimp only [etSuppTerm, etSuppDeg]
  split_ifs with h1 h2
  · exact supClausePoly_isHomogeneous F idx _
  · have hmem : (supPList σ ψ.numVars).getD (idx - ψ.clauses.length) [] ∈ supPList σ ψ.numVars := by
      have hlt : idx - ψ.clauses.length < (supPList σ ψ.numVars).length := by omega
      rw [list_getD_eq_getElem _ _ _ hlt]
      exact List.getElem_mem hlt
    exact supPPoly_isHomogeneous F hmem
  · have hmem : (supQList σ ψ.numVars).getD
        (idx - (ψ.clauses.length + (supPList σ ψ.numVars).length)) [] ∈ supQList σ ψ.numVars := by
      have hlt : idx - (ψ.clauses.length + (supPList σ ψ.numVars).length) <
          (supQList σ ψ.numVars).length := by omega
      rw [list_getD_eq_getElem _ _ _ hlt]
      exact List.getElem_mem hlt
    exact supQPoly_isHomogeneous F hσ hmem

/-- `linearSubst M` preserves homogeneity. -/
theorem isHomogeneous_linearSubst {R τ₁ τ₂ : Type*} [CommRing R] [Fintype τ₂]
    (M : Matrix τ₁ τ₂ R) {D : ℕ} {f : MvPolynomial τ₁ R} (hf : f.IsHomogeneous D) :
    (linearSubst M f).IsHomogeneous D := by
  have hcomp := linearSubst_homogeneousComponent M D f
  rw [homogeneousComponent_of_isHomogeneous_same hf] at hcomp
  rw [← hcomp]
  exact homogeneousComponent_isHomogeneous D _

/-- Because all summands of `etSuppPoly` are homogeneous of strictly increasing degrees,
`polySupport (linearSubst M (etSuppPoly F σ ψ))` equals the supremum of the supports of its
transformed summands for any matrix `M`. -/
theorem polySupport_linearSubst_etSuppPoly_eq (F : Type*) [Field F] {σ : ℕ} (hσ : 6 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F) {ψ : Normalized3CNF}
    (M : Matrix (Fin (supNumVars σ ψ.numVars)) (Fin (supNumVars σ ψ.numVars)) F) :
    polySupport (linearSubst M (etSuppPoly F σ ψ)) =
      (Finset.range (ψ.clauses.length + (supPList σ ψ.numVars).length +
          (supQList σ ψ.numVars).length)).sup
        fun idx ↦ polySupport (linearSubst M (etSuppTerm F σ ψ idx)) := by
  rw [etSuppPoly_eq_sum_etSuppTerm, map_sum]
  refine polySupport_sum_of_homogeneous_distinct _ _
    (etSuppDeg (ringChar F) σ ψ.clauses.length) ?_ ?_
  · intro idx hidx
    rw [Finset.mem_range] at hidx
    exact isHomogeneous_linearSubst M (etSuppTerm_isHomogeneous F hσ hidx)
  · intro i _ j _ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd heq (Nat.ne_of_lt
        (etSuppSummand_degrees_strictMono (_lenP := 0) (_lenQ := 0) hchar hσ hlt))
    · exact absurd heq.symm (Nat.ne_of_lt
        (etSuppSummand_degrees_strictMono (_lenP := 0) (_lenQ := 0) hchar hσ hgt))

/-- Polynomial support is bounded above by the number of variables. -/
theorem polySupport_le_vars_card {R V : Type*} [CommSemiring R]
    (g : MvPolynomial V R) : polySupport g ≤ g.vars.card := by
  classical
  refine Finset.sup_le fun m hm ↦ Finset.card_le_card fun v hv ↦ ?_
  exact (mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩

/-- `polySupport (f * g) ≤ polySupport f + polySupport g`. -/
theorem polySupport_mul_le {R V : Type*} [CommSemiring R]
    (f g : MvPolynomial V R) :
    polySupport (f * g) ≤ polySupport f + polySupport g := by
  classical
  refine Finset.sup_le fun m hm ↦ ?_
  rcases Finset.mem_add.mp (support_mul f g hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have hsub : (m₁ + m₂).support ⊆ m₁.support ∪ m₂.support := by
    intro v hv
    rw [Finset.mem_union]
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply] at hv ⊢
    omega
  calc (m₁ + m₂).support.card ≤ (m₁.support ∪ m₂.support).card := Finset.card_le_card hsub
    _ ≤ m₁.support.card + m₂.support.card := Finset.card_union_le _ _
    _ ≤ polySupport f + polySupport g :=
      Nat.add_le_add (Finset.le_sup (f := fun e : V →₀ ℕ ↦ e.support.card) hm₁)
        (Finset.le_sup (f := fun e : V →₀ ℕ ↦ e.support.card) hm₂)

/-- Support of `g ^ d` is bounded by `g.vars.card`. -/
theorem polySupport_pow_le_vars_card {R V : Type*} [CommSemiring R]
    (g : MvPolynomial V R) (d : ℕ) :
    polySupport (g ^ d) ≤ g.vars.card := by
  classical
  refine (polySupport_le_vars_card _).trans (Finset.card_le_card ?_)
  exact vars_pow g d

private lemma vars_X_sub_C_mul_X {R V : Type*} [CommRing R] [Nontrivial R] [DecidableEq V]
    (v₁ v₂ : V) (a : R) :
    (X v₁ - C a * X v₂ : MvPolynomial V R).vars ⊆ {v₁, v₂} := by
  rw [sub_eq_add_neg]
  refine (vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
  · exact vars_X.subset.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
  · refine (vars_neg _).subset.trans ((vars_mul _ _).trans (Finset.union_subset ?_ ?_))
    · rw [vars_C]; exact Finset.empty_subset _
    · exact vars_X.subset.trans (by simp [Finset.subset_iff])

/-- Coefficient of `m₁ + m₂` in `p * q` splits multiplicatively when `p.vars` and `q.vars` are
disjoint and `m₁.support ⊆ p.vars`, `m₂.support ⊆ q.vars`. -/
theorem coeff_mul_of_disjoint_vars {R V : Type*} [CommRing R]
    (p q : MvPolynomial V R) (m₁ m₂ : V →₀ ℕ)
    (hdisj : Disjoint p.vars q.vars) (hm₁ : m₁.support ⊆ p.vars) (hm₂ : m₂.support ⊆ q.vars) :
    (p * q).coeff (m₁ + m₂) = p.coeff m₁ * q.coeff m₂ := by
  classical
  rw [coeff_mul, Finset.sum_eq_single_of_mem (m₁, m₂) (Finset.mem_antidiagonal.mpr rfl)]
  intro x hx hne
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : x.1 ∈ p.support
  · by_cases h2 : x.2 ∈ q.support
    · exfalso
      have hx1 : x.1 = m₁ := by
        ext v
        have hv := Finsupp.ext_iff.mp hx v
        simp only [Finsupp.add_apply] at hv
        by_cases hvp : v ∈ p.vars
        · have hvq : v ∉ q.vars := Finset.disjoint_left.mp hdisj hvp
          have hx20 : x.2 v = 0 := by
            by_contra hc
            exact hvq ((mem_vars_iff_mem_support v).mpr ⟨x.2, h2, Finsupp.mem_support_iff.mpr hc⟩)
          have hm20 : m₂ v = 0 := by
            by_contra hc
            exact hvq (hm₂ (Finsupp.mem_support_iff.mpr hc))
          omega
        · have hx10 : x.1 v = 0 := by
            by_contra hc
            exact hvp ((mem_vars_iff_mem_support v).mpr ⟨x.1, h1, Finsupp.mem_support_iff.mpr hc⟩)
          have hm10 : m₁ v = 0 := by
            by_contra hc
            exact hvp (hm₁ (Finsupp.mem_support_iff.mpr hc))
          omega
      exact hne (Prod.ext hx1 (add_left_cancel (hx1 ▸ hx)))
    · rw [not_not.mp (mem_support_iff.not.mp h2), mul_zero]
  · rw [not_not.mp (mem_support_iff.not.mp h1), zero_mul]

/-- `polySupport (etSuppPoly F σ ψ) = σ + 1` (Observation 48). -/
theorem etSuppPoly_polySupport_eq (F : Type*) [Field F] {σ : ℕ} (hσ : 6 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F)
    {ψ : Normalized3CNF} (hwf : ψ.WellFormed (σ + 4)) :
    polySupport (etSuppPoly F σ ψ) = σ + 1 := by
  have hsup : polySupport (etSuppPoly F σ ψ) =
      (Finset.range (ψ.clauses.length + (supPList σ ψ.numVars).length +
          (supQList σ ψ.numVars).length)).sup
        fun idx ↦ polySupport (etSuppTerm F σ ψ idx) := by
    simpa [linearSubst_one] using
      polySupport_linearSubst_etSuppPoly_eq F hσ hchar (1 : Matrix _ _ F)
  rw [hsup]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun idx hidx ↦ ?_
    rw [Finset.mem_range] at hidx
    dsimp only [etSuppTerm]
    split_ifs with h1 h2
    · refine (polySupport_le_vars_card _).trans ?_
      dsimp only [supClausePoly]
      by_cases hn0 : ψ.numVars = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceDIte]
        set c := ψ.clauses.getD idx ⟨(0, false), (0, false), (0, false)⟩
        let j1 : Fin ψ.numVars := ⟨min c.l1.1 (ψ.numVars - 1), by omega⟩
        let j2 : Fin ψ.numVars := ⟨min c.l2.1 (ψ.numVars - 1), by omega⟩
        let j3 : Fin ψ.numVars := ⟨min c.l3.1 (ψ.numVars - 1), by omega⟩
        let S : Finset (Fin (supNumVars σ ψ.numVars)) :=
          (Finset.univ.image (supVarZ σ ψ.numVars)) ∪
          {supVarY σ ψ.numVars j1, supVarX σ ψ.numVars j1,
           supVarY σ ψ.numVars j2, supVarX σ ψ.numVars j2,
           supVarY σ ψ.numVars j3, supVarX σ ψ.numVars j3}
        have hvars_sub : (((X (supVarY σ ψ.numVars j1) -
              C (if c.l1.2 then (0 : F) else 1) * X (supVarX σ ψ.numVars j1)) *
            (X (supVarY σ ψ.numVars j2) -
              C (if c.l2.2 then (0 : F) else 1) * X (supVarX σ ψ.numVars j2)) *
            (X (supVarY σ ψ.numVars j3) -
              C (if c.l3.2 then (0 : F) else 1) * X (supVarX σ ψ.numVars j3))) ^ 2 *
            (∏ t : Fin (σ - 5), X (supVarZ σ ψ.numVars t)) ^
              supExp (ringChar F) σ idx).vars ⊆ S := by
          refine (vars_mul _ _).trans (Finset.union_subset ?_ ?_)
          · refine (vars_pow _ _).trans ?_
            intro v hv
            simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            right
            have h3 := vars_mul _ _ hv
            rcases Finset.mem_union.mp h3 with h12 | h3'
            · rcases Finset.mem_union.mp (vars_mul _ _ h12) with h1' | h2'
              · have := vars_X_sub_C_mul_X _ _ _ h1'
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> tauto
              · have := vars_X_sub_C_mul_X _ _ _ h2'
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> tauto
            · have := vars_X_sub_C_mul_X _ _ _ h3'
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl <;> tauto
          · refine (vars_pow _ _).trans ?_
            intro v hv
            have hp := vars_prod (s := Finset.univ)
              (f := fun t : Fin (σ - 5) ↦ (X (supVarZ σ ψ.numVars t) : MvPolynomial _ F)) hv
            rcases Finset.mem_biUnion.mp hp with ⟨t, _, htv⟩
            simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            left; exact ⟨t, (Finset.mem_singleton.mp (vars_X.subset htv)).symm⟩
        have hScard : S.card ≤ σ + 1 := by
          refine (Finset.card_union_le _ _).trans ?_
          have h1c : (Finset.univ.image (supVarZ σ ψ.numVars)).card ≤ σ - 5 :=
            (Finset.card_image_le).trans (by simp)
          have h2c : ({supVarY σ ψ.numVars j1, supVarX σ ψ.numVars j1,
              supVarY σ ψ.numVars j2, supVarX σ ψ.numVars j2,
              supVarY σ ψ.numVars j3, supVarX σ ψ.numVars j3} : Finset _).card ≤ 6 := by
            refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
            refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
            refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
            refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
            exact Finset.card_le_two
          calc (Finset.univ.image (supVarZ σ ψ.numVars)).card +
                ({supVarY σ ψ.numVars j1, supVarX σ ψ.numVars j1,
                  supVarY σ ψ.numVars j2, supVarX σ ψ.numVars j2,
                  supVarY σ ψ.numVars j3, supVarX σ ψ.numVars j3} : Finset _).card
              ≤ (σ - 5) + 6 := Nat.add_le_add h1c h2c
            _ = σ + 1 := by omega
        exact (Finset.card_le_card hvars_sub).trans hScard
    · have hmem : (supPList σ ψ.numVars).getD (idx -
      ψ.clauses.length) [] ∈ supPList σ ψ.numVars := by
        have hlt : idx - ψ.clauses.length < (supPList σ ψ.numVars).length := by omega
        rw [list_getD_eq_getElem _ _ _ hlt]; exact List.getElem_mem hlt
      obtain ⟨hlen, _, _⟩ := (mem_kSubsets _ _ _).mp hmem
      refine (polySupport_pow_le_vars_card _ _).trans ?_
      have hcard_l : ∀ (l' : List ℕ),
          ((l'.map fun j ↦
            if h : j < (σ - 5) + ψ.numVars then X (supVarZX σ ψ.numVars ⟨j, h⟩)
            else (1 : MvPolynomial (Fin (supNumVars σ ψ.numVars)) F)).prod).vars.card ≤
            l'.length := by
        intro l'
        induction l' with
        | nil => simp
        | cons a tl ih =>
          rw [List.map_cons, List.prod_cons, List.length_cons]
          refine (Finset.card_le_card (vars_mul _ _)).trans ((Finset.card_union_le _ _).trans ?_)
          split_ifs with ha
          · have : (X (supVarZX σ ψ.numVars ⟨a, ha⟩) : MvPolynomial _ F).vars.card ≤ 1 := by
              rw [vars_X]; simp
            omega
          · simp only [vars_one, Finset.card_empty, zero_add]; omega
      exact (hcard_l _).trans (by omega)
    · have hmem : (supQList σ ψ.numVars).getD
          (idx - (ψ.clauses.length + (supPList σ ψ.numVars).length)) [] ∈ supQList σ ψ.numVars := by
        have hlt : idx - (ψ.clauses.length + (supPList σ ψ.numVars).length) <
            (supQList σ ψ.numVars).length := by omega
        rw [list_getD_eq_getElem _ _ _ hlt]; exact List.getElem_mem hlt
      obtain ⟨hlen, _, _⟩ := (mem_kSubsets _ _ _).mp hmem
      refine (polySupport_pow_le_vars_card _ _).trans ?_
      have hcard_l : ∀ (l' : List ℕ), ((l'.map fun i ↦
          if h : i < ψ.numVars then X (supVarX σ ψ.numVars ⟨i, h⟩) * X (supVarY σ ψ.numVars ⟨i, h⟩)
          else (1 : MvPolynomial (Fin (supNumVars σ ψ.numVars)) F)).prod).vars.card ≤
            2 * l'.length := fun l' ↦ by
        induction l' with
        | nil => simp
        | cons a tl ih =>
          rw [List.map_cons, List.prod_cons, List.length_cons, Nat.mul_succ]
          refine (Finset.card_le_card (vars_mul _ _)).trans ((Finset.card_union_le _ _).trans ?_)
          split_ifs with ha
          · have h2 : (X (supVarX σ ψ.numVars ⟨a, ha⟩) * X (supVarY σ ψ.numVars ⟨a, ha⟩) :
                MvPolynomial _ F).vars.card ≤ 2 := by
              refine (Finset.card_le_card (vars_mul _ _)).trans
                ((Finset.card_union_le _ _).trans ?_)
              rw [vars_X, vars_X]; simp
            omega
          · simp only [vars_one, Finset.card_empty, zero_add]; omega
      split_ifs with he hz
      · have h2q : 2 * qPairCount σ = σ := by
          have := two_mul_qPairCount (σ := σ); simpa [he] using this
        exact (hcard_l _).trans (by omega)
      · have h2q : 1 + 2 * qPairCount σ = σ := by
          have := two_mul_qPairCount (σ := σ); simp only [he, ↓reduceIte] at this; omega
        refine (Finset.card_le_card (vars_mul _ _)).trans ((Finset.card_union_le _ _).trans ?_)
        have hz1 : (X (supVarZ σ ψ.numVars ⟨0, hz⟩) : MvPolynomial _ F).vars.card ≤ 1 := by
          rw [vars_X]; simp
        have htl := hcard_l ((supQList σ ψ.numVars).getD
          (idx - (ψ.clauses.length + (supPList σ ψ.numVars).length)) [])
        omega
      · exact False.elim (by
          have hm : σ % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ he (Nat.even_iff.mpr h)
          omega)
  · obtain ⟨c₀, hc₀, hpol1, hpol2, hpol3⟩ := hwf.2.2.2.2
    obtain ⟨k₀, hk₀, hkc₀⟩ := List.getElem_of_mem hc₀
    have hk₀_range : k₀ ∈ Finset.range
        (ψ.clauses.length + (supPList σ ψ.numVars).length + (supQList σ ψ.numVars).length) :=
      Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup (f := fun idx ↦ polySupport (etSuppTerm F σ ψ idx)) hk₀_range)
    have hterm_eq : etSuppTerm F σ ψ k₀ = supClausePoly F σ ψ k₀ c₀ := by
      simp [etSuppTerm, hk₀, hkc₀]
    rw [hterm_eq]
    have hc_wf := hwf.2.2.2.1 c₀ hc₀
    have hn0 : ψ.numVars ≠ 0 := by omega
    let j1 : Fin ψ.numVars := ⟨c₀.l1.1, hc_wf.1⟩
    let j2 : Fin ψ.numVars := ⟨c₀.l2.1, hc_wf.2.1⟩
    let j3 : Fin ψ.numVars := ⟨c₀.l3.1, hc_wf.2.2.1⟩
    have hj12 : j1 ≠ j2 := fun h ↦ hc_wf.2.2.2.1 (Fin.ext_iff.mp h)
    have hj13 : j1 ≠ j3 := fun h ↦ hc_wf.2.2.2.2.1 (Fin.ext_iff.mp h)
    have hj23 : j2 ≠ j3 := fun h ↦ hc_wf.2.2.2.2.2 (Fin.ext_iff.mp h)
    let d := supExp (ringChar F) σ k₀
    have hd_pos : 1 ≤ d := by
      have := (supExp_spec F hσ hchar k₀).1
      exact le_trans (by omega) this
    let m₀ : Fin (supNumVars σ ψ.numVars) →₀ ℕ :=
      Finsupp.single (supVarY σ ψ.numVars j1) 1 + Finsupp.single (supVarX σ ψ.numVars j1) 1 +
      (Finsupp.single (supVarY σ ψ.numVars j2) 1 + Finsupp.single (supVarX σ ψ.numVars j2) 1) +
      (Finsupp.single (supVarY σ ψ.numVars j3) 1 + Finsupp.single (supVarX σ ψ.numVars j3) 1) +
      ∑ t : Fin (σ - 5), Finsupp.single (supVarZ σ ψ.numVars t) d
    have hsupp_m0 : m₀.support.card = σ + 1 := by
      let S : Finset (Fin (supNumVars σ ψ.numVars)) :=
        (Finset.univ.image (supVarZ σ ψ.numVars)) ∪
        {supVarY σ ψ.numVars j1, supVarX σ ψ.numVars j1,
         supVarY σ ψ.numVars j2, supVarX σ ψ.numVars j2,
         supVarY σ ψ.numVars j3, supVarX σ ψ.numVars j3}
      have hsub_eq : m₀.support = S := by
        ext v
        rw [Finsupp.mem_support_iff]
        have hsum_z : (∑ t : Fin (σ - 5), Finsupp.single (supVarZ σ ψ.numVars t) d) v =
            ∑ t : Fin (σ - 5), Finsupp.single (supVarZ σ ψ.numVars t) d v := by
          exact map_sum (Finsupp.applyAddHom v) _ _
        simp only [m₀, Finsupp.add_apply, hsum_z]
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hne
          by_cases hz : ∃ t, supVarZ σ ψ.numVars t = v
          · left; exact hz
          · right
            have hz0 : ∑ t : Fin (σ - 5), Finsupp.single (supVarZ σ ψ.numVars t) d v = 0 :=
              Finset.sum_eq_zero fun t _ ↦ by
                rw [Finsupp.single_apply, ite_eq_right_iff]
                intro he; exact absurd ⟨t, he⟩ hz
            rw [hz0, add_zero] at hne
            simp only [Finsupp.single_apply] at hne
            by_cases h1 : supVarY σ ψ.numVars j1 = v
            · left; exact h1.symm
            · by_cases h2 : supVarX σ ψ.numVars j1 = v
              · right; left; exact h2.symm
              · by_cases h3 : supVarY σ ψ.numVars j2 = v
                · right; right; left; exact h3.symm
                · by_cases h4 : supVarX σ ψ.numVars j2 = v
                  · right; right; right; left; exact h4.symm
                  · by_cases h5 : supVarY σ ψ.numVars j3 = v
                    · right; right; right; right; left; exact h5.symm
                    · by_cases h6 : supVarX σ ψ.numVars j3 = v
                      · right; right; right; right; right; exact h6.symm
                      · exfalso
                        simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, add_zero] at hne
                        exact absurd rfl hne
        · intro hmem
          rcases hmem with ⟨t, rfl⟩ | heq
          · have hsingle : (1 : ℕ) ≤
                ∑ s : Fin (σ -
                  5), Finsupp.single (supVarZ σ ψ.numVars s) d (supVarZ σ ψ.numVars t) :=
              le_trans hd_pos (Finset.single_le_sum (f := fun s : Fin (σ - 5) ↦
                  Finsupp.single (supVarZ σ ψ.numVars s) d (supVarZ σ ψ.numVars t))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t) |>.trans_eq' (by simp))
            omega
          · rcases heq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Finsupp.single_apply]
      rw [hsub_eq]
      have hdisj : Disjoint (Finset.univ.image (supVarZ σ ψ.numVars))
          ({supVarY σ ψ.numVars j1, supVarX σ ψ.numVars j1,
            supVarY σ ψ.numVars j2, supVarX σ ψ.numVars j2,
            supVarY σ ψ.numVars j3, supVarX σ ψ.numVars j3} : Finset _) := by
        rw [Finset.disjoint_left]
        intro v hv hv2
        rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
        rcases hv2 with h | h | h | h | h | h
        · exact supVarZ_ne_supVarY t j1 h
        · exact supVarZ_ne_supVarX t j1 h
        · exact supVarZ_ne_supVarY t j2 h
        · exact supVarZ_ne_supVarX t j2 h
        · exact supVarZ_ne_supVarY t j3 h
        · exact supVarZ_ne_supVarX t j3 h
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (supVarZ_injective σ ψ.numVars), Finset.card_fin]
      have hyx : ∀ a b : Fin ψ.numVars, supVarY σ ψ.numVars a ≠ supVarX σ ψ.numVars b :=
        fun a b ↦ (supVarX_ne_supVarY b a).symm
      have hyy : ∀ {a b : Fin ψ.numVars}, a ≠ b →
          supVarY σ ψ.numVars a ≠ supVarY σ ψ.numVars b :=
        fun h1 h2 ↦ h1 (supVarY_injective _ _ h2)
      have hxx : ∀ {a b : Fin ψ.numVars}, a ≠ b →
          supVarX σ ψ.numVars a ≠ supVarX σ ψ.numVars b :=
        fun h1 h2 ↦ h1 (supVarX_injective _ _ h2)
      have hcard6 : ({supVarY σ ψ.numVars j1, supVarX σ ψ.numVars j1,
          supVarY σ ψ.numVars j2, supVarX σ ψ.numVars j2,
          supVarY σ ψ.numVars j3, supVarX σ ψ.numVars j3} : Finset _).card = 6 := by
        rw [Finset.card_insert_of_notMem
            (by simp [hyx j1 j1, hyy hj12, hyx j1 j2, hyy hj13, hyx j1 j3]),
          Finset.card_insert_of_notMem
            (by simp [(hyx j2 j1).symm, hxx hj12, (hyx j3 j1).symm, hxx hj13]),
          Finset.card_insert_of_notMem (by simp [hyx j2 j2, hyy hj23, hyx j2 j3]),
          Finset.card_insert_of_notMem (by simp [(hyx j3 j2).symm, hxx hj23]),
          Finset.card_insert_of_notMem (by simp [hyx j3 j3]), Finset.card_singleton]
      rw [hcard6]
      omega
    have hm₀_mem : m₀ ∈ (supClausePoly F σ ψ k₀ c₀).support := by
      have htwo_ne : (2 : F) ≠ 0 := by
        rcases hchar with h0 | hgt
        · have : CharP F 0 := ringChar.eq_iff.mp h0
          have : CharZero F := CharP.charP_to_charZero F
          exact two_ne_zero
        · exact (CharP.cast_eq_zero_iff F (ringChar F) 2).not.mpr
            (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      have hfactor : supClausePoly F σ ψ k₀ c₀ =
          ((X (supVarY σ ψ.numVars j1) - X (supVarX σ ψ.numVars j1)) ^ 2) *
          ((X (supVarY σ ψ.numVars j2) - X (supVarX σ ψ.numVars j2)) ^ 2) *
          ((X (supVarY σ ψ.numVars j3) - X (supVarX σ ψ.numVars j3)) ^ 2) *
          (∏ t : Fin (σ - 5), X (supVarZ σ ψ.numVars t) ^ d) := by
        dsimp only [supClausePoly]
        simp only [hn0, ↓reduceDIte]
        simp only [hpol1, hpol2, hpol3, Bool.false_eq_true, ↓reduceIte, map_one, one_mul]
        have hj1' : (⟨min c₀.l1.1 (ψ.numVars - 1), by omega⟩ : Fin ψ.numVars) = j1 :=
          Fin.ext (Nat.min_eq_left (by omega))
        have hj2' : (⟨min c₀.l2.1 (ψ.numVars - 1), by omega⟩ : Fin ψ.numVars) = j2 :=
          Fin.ext (Nat.min_eq_left (by omega))
        have hj3' : (⟨min c₀.l3.1 (ψ.numVars - 1), by omega⟩ : Fin ψ.numVars) = j3 :=
          Fin.ext (Nat.min_eq_left (by omega))
        rw [hj1', hj2', hj3', Finset.prod_pow]
        ring
      have hprod_z : (∏ t : Fin (σ - 5), (X (supVarZ σ ψ.numVars t) : MvPolynomial _ F) ^ d) =
          monomial (∑ t : Fin (σ - 5), Finsupp.single (supVarZ σ ψ.numVars t) d) 1 := by
        simp_rw [X_pow_eq_monomial]
        have hgen : ∀ S : Finset (Fin (σ - 5)),
            ∏ t ∈ S, (monomial (Finsupp.single (supVarZ σ ψ.numVars t) d) (1 : F)) =
              monomial (∑ t ∈ S, Finsupp.single (supVarZ σ ψ.numVars t) d) 1 := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]
        exact hgen Finset.univ
      have hsq_vars : ∀ j : Fin ψ.numVars,
          ((X (supVarY σ ψ.numVars j) - X (supVarX σ ψ.numVars j) : MvPolynomial _ F) ^ 2).vars ⊆
            {supVarY σ ψ.numVars j, supVarX σ ψ.numVars j} := fun j ↦ by
        refine (vars_pow _ _).trans ?_
        rw [sub_eq_add_neg]
        refine (vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
        · exact vars_X.subset.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
        · exact (vars_neg _).subset.trans (vars_X.subset.trans (by simp [Finset.subset_iff]))
      have hsq_coeff : ∀ j : Fin ψ.numVars,
          ((X (supVarY σ ψ.numVars j) - X (supVarX σ ψ.numVars j) : MvPolynomial _ F) ^ 2).coeff
            (Finsupp.single (supVarY σ ψ.numVars j) 1 +
              Finsupp.single (supVarX σ ψ.numVars j) 1) = -2 := fun j ↦ by
        let yj := supVarY σ ψ.numVars j
        let xj := supVarX σ ψ.numVars j
        change ((X yj - X xj : MvPolynomial _ F) ^ 2).coeff
          (Finsupp.single yj 1 + Finsupp.single xj 1) = -2
        have hyx : yj ≠ xj := (supVarX_ne_supVarY j j).symm
        have hXm : ∀ v : Fin (supNumVars σ ψ.numVars),
            (X v : MvPolynomial _ F) = monomial (Finsupp.single v 1) 1 := fun v ↦ rfl
        have hexp : (X yj - X xj : MvPolynomial _ F) ^ 2 =
            monomial (Finsupp.single yj 2) 1 +
            monomial (Finsupp.single yj 1 + Finsupp.single xj 1) (-2) +
            monomial (Finsupp.single xj 2) 1 := by
          rw [sub_sq, hXm yj, hXm xj, monomial_pow, monomial_pow, one_pow]
          simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
          have hcross : 2 * monomial (Finsupp.single yj 1) (1 : F) *
              monomial (Finsupp.single xj 1) (1 : F) =
              monomial (Finsupp.single yj 1 + Finsupp.single xj 1) (2 : F) := by
            rw [mul_assoc, monomial_mul_monomial, one_mul, two_mul, ← map_add,
              one_add_one_eq_two]
          rw [show (2 : MvPolynomial _ F) * monomial (Finsupp.single yj 1) 1 *
                monomial (Finsupp.single xj 1) 1 =
              monomial (Finsupp.single yj 1 + Finsupp.single xj 1) 2 from hcross]
          rw [sub_eq_add_neg, add_assoc, add_comm (-monomial _ 2), ← add_assoc,
            ← map_neg (monomial (Finsupp.single yj 1 + Finsupp.single xj 1))]
          ring
        have hcoeff_add : ∀ (p q : MvPolynomial (Fin (supNumVars σ ψ.numVars)) F) (m),
            (p + q).coeff m = p.coeff m + q.coeff m := fun p q m ↦
          DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m
        rw [hexp, hcoeff_add, hcoeff_add, coeff_monomial, coeff_monomial, coeff_monomial]
        have h1 : Finsupp.single yj 2 ≠ Finsupp.single yj 1 + Finsupp.single xj 1 := by
          intro h; have := Finsupp.ext_iff.mp h yj; simp [hyx] at this
        have h2 : Finsupp.single xj 2 ≠ Finsupp.single yj 1 + Finsupp.single xj 1 := by
          intro h; have := Finsupp.ext_iff.mp h xj; simp [hyx.symm] at this
        simp [h1, h2]
      have hneg2 : (-2 : F) ≠ 0 := neg_ne_zero.mpr htwo_ne
      let p1 : MvPolynomial (Fin (supNumVars σ ψ.numVars)) F :=
        (X (supVarY σ ψ.numVars j1) - X (supVarX σ ψ.numVars j1)) ^ 2
      let p2 : MvPolynomial (Fin (supNumVars σ ψ.numVars)) F :=
        (X (supVarY σ ψ.numVars j2) - X (supVarX σ ψ.numVars j2)) ^ 2
      let p3 : MvPolynomial (Fin (supNumVars σ ψ.numVars)) F :=
        (X (supVarY σ ψ.numVars j3) - X (supVarX σ ψ.numVars j3)) ^ 2
      let pz : MvPolynomial (Fin (supNumVars σ ψ.numVars)) F :=
        ∏ t : Fin (σ - 5), X (supVarZ σ ψ.numVars t) ^ d
      let m1 : Fin (supNumVars σ ψ.numVars) →₀ ℕ :=
        Finsupp.single (supVarY σ ψ.numVars j1) 1 + Finsupp.single (supVarX σ ψ.numVars j1) 1
      let m2 : Fin (supNumVars σ ψ.numVars) →₀ ℕ :=
        Finsupp.single (supVarY σ ψ.numVars j2) 1 + Finsupp.single (supVarX σ ψ.numVars j2) 1
      let m3 : Fin (supNumVars σ ψ.numVars) →₀ ℕ :=
        Finsupp.single (supVarY σ ψ.numVars j3) 1 + Finsupp.single (supVarX σ ψ.numVars j3) 1
      let mz : Fin (supNumVars σ ψ.numVars) →₀ ℕ :=
        ∑ t : Fin (σ - 5), Finsupp.single (supVarZ σ ψ.numVars t) d
      have hc1 : p1.coeff m1 = -2 := hsq_coeff j1
      have hc2 : p2.coeff m2 = -2 := hsq_coeff j2
      have hc3 : p3.coeff m3 = -2 := hsq_coeff j3
      have hm1_sub : m1.support ⊆ p1.vars := fun v hv ↦
        (mem_vars_iff_mem_support v).mpr ⟨m1, mem_support_iff.mpr (by rw [hc1]; exact hneg2), hv⟩
      have hm2_sub : m2.support ⊆ p2.vars := fun v hv ↦
        (mem_vars_iff_mem_support v).mpr ⟨m2, mem_support_iff.mpr (by rw [hc2]; exact hneg2), hv⟩
      have hm3_sub : m3.support ⊆ p3.vars := fun v hv ↦
        (mem_vars_iff_mem_support v).mpr ⟨m3, mem_support_iff.mpr (by rw [hc3]; exact hneg2), hv⟩
      have hcz : pz.coeff mz = 1 := by
        change (∏ t : Fin (σ - 5), (X (supVarZ σ ψ.numVars t) : MvPolynomial _ F) ^ d).coeff mz = 1
        rw [hprod_z, coeff_monomial]
        simp [mz]
      have hmz_sub : mz.support ⊆ pz.vars := fun v hv ↦
        (mem_vars_iff_mem_support v).mpr ⟨mz, mem_support_iff.mpr (by rw [hcz]; exact one_ne_zero),
          hv⟩
      have hpz_vars : pz.vars ⊆ Finset.univ.image (supVarZ σ ψ.numVars) := by
        change (∏ t : Fin (σ - 5), (X (supVarZ σ ψ.numVars t) : MvPolynomial _ F) ^ d).vars ⊆ _
        rw [hprod_z]
        intro v hv
        rw [mem_vars_iff_mem_support] at hv
        obtain ⟨e, he, hve⟩ := hv
        have hemz : e = mz := Finset.mem_singleton.mp (support_monomial_subset he)
        subst hemz
        rw [Finsupp.mem_support_iff] at hve
        by_contra hnv
        apply hve
        rw [show mz v = ∑ t : Fin (σ - 5), Finsupp.single (supVarZ σ ψ.numVars t) d v from
          map_sum (Finsupp.applyAddHom v) _ _]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [Finsupp.single_apply, ite_eq_right_iff]
        intro ht
        exact absurd (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩) hnv
      have hdisj12 : Disjoint p1.vars p2.vars := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 := Finset.mem_insert.mp (hsq_vars j1 hv1)
        have h2 := Finset.mem_insert.mp (hsq_vars j2 hv2)
        rcases h1 with rfl | h1
        · rcases h2 with h2 | h2
          · exact hj12 (supVarY_injective _ _ h2)
          · exact (supVarX_ne_supVarY j2 j1) (Finset.mem_singleton.mp h2).symm
        · rw [Finset.mem_singleton] at h1; subst h1
          rcases h2 with h2 | h2
          · exact supVarX_ne_supVarY j1 j2 h2
          · exact hj12 (supVarX_injective _ _ (Finset.mem_singleton.mp h2))
      have hdisj12_3 : Disjoint (p1 * p2).vars p3.vars := by
        rw [Finset.disjoint_left]
        intro v hv12 hv3
        have h12 := vars_mul p1 p2 hv12
        have h3 := Finset.mem_insert.mp (hsq_vars j3 hv3)
        rcases Finset.mem_union.mp h12 with hv1 | hv2
        · have h1 := Finset.mem_insert.mp (hsq_vars j1 hv1)
          rcases h1 with rfl | h1 <;> rcases h3 with h3 | h3
          · exact hj13 (supVarY_injective _ _ h3)
          · exact supVarX_ne_supVarY j3 j1 (Finset.mem_singleton.mp h3).symm
          · exact supVarX_ne_supVarY j1 j3 ((Finset.mem_singleton.mp h1).symm ▸ h3)
          · exact hj13 (supVarX_injective _ _
              ((Finset.mem_singleton.mp h1).symm.trans (Finset.mem_singleton.mp h3)))
        · have h2 := Finset.mem_insert.mp (hsq_vars j2 hv2)
          rcases h2 with rfl | h2 <;> rcases h3 with h3 | h3
          · exact hj23 (supVarY_injective _ _ h3)
          · exact supVarX_ne_supVarY j3 j2 (Finset.mem_singleton.mp h3).symm
          · exact supVarX_ne_supVarY j2 j3 ((Finset.mem_singleton.mp h2).symm ▸ h3)
          · exact hj23 (supVarX_injective _ _
              ((Finset.mem_singleton.mp h2).symm.trans (Finset.mem_singleton.mp h3)))
      have hdisj123_z : Disjoint (p1 * p2 * p3).vars pz.vars := by
        rw [Finset.disjoint_left]
        intro v hv123 hvz
        rcases Finset.mem_image.mp (hpz_vars hvz) with ⟨t, _, rfl⟩
        have hv' := vars_mul (p1 * p2) p3 hv123
        rcases Finset.mem_union.mp hv' with hv12 | hv3
        · rcases Finset.mem_union.mp (vars_mul p1 p2 hv12) with hv1 | hv2
          · rcases Finset.mem_insert.mp (hsq_vars j1 hv1) with h | h
            · exact supVarZ_ne_supVarY t j1 h
            · exact supVarZ_ne_supVarX t j1 (Finset.mem_singleton.mp h)
          · rcases Finset.mem_insert.mp (hsq_vars j2 hv2) with h | h
            · exact supVarZ_ne_supVarY t j2 h
            · exact supVarZ_ne_supVarX t j2 (Finset.mem_singleton.mp h)
        · rcases Finset.mem_insert.mp (hsq_vars j3 hv3) with h | h
          · exact supVarZ_ne_supVarY t j3 h
          · exact supVarZ_ne_supVarX t j3 (Finset.mem_singleton.mp h)
      have hc12 : (p1 * p2).coeff (m1 + m2) = (-2) * (-2) := by
        rw [coeff_mul_of_disjoint_vars p1 p2 m1 m2 hdisj12 hm1_sub hm2_sub, hc1, hc2]
      have hm12_sub : (m1 + m2).support ⊆ (p1 * p2).vars := fun v hv ↦
        (mem_vars_iff_mem_support v).mpr
          ⟨m1 + m2, mem_support_iff.mpr (by rw [hc12]; exact mul_ne_zero hneg2 hneg2), hv⟩
      have hc123 : (p1 * p2 * p3).coeff (m1 + m2 + m3) = (-2) * (-2) * (-2) := by
        rw [coeff_mul_of_disjoint_vars (p1 * p2) p3 (m1 + m2) m3 hdisj12_3 hm12_sub hm3_sub, hc12,
          hc3]
      have hm123_sub : (m1 + m2 + m3).support ⊆ (p1 * p2 * p3).vars := fun v hv ↦
        (mem_vars_iff_mem_support v).mpr
          ⟨m1 + m2 + m3, mem_support_iff.mpr (by
            rw [hc123]; exact mul_ne_zero (mul_ne_zero hneg2 hneg2) hneg2), hv⟩
      have hc123z : (p1 * p2 * p3 * pz).coeff (m1 + m2 + m3 + mz) = (-2) * (-2) * (-2) * 1 := by
        rw [coeff_mul_of_disjoint_vars (p1 * p2 * p3) pz (m1 + m2 + m3) mz hdisj123_z hm123_sub
          hmz_sub, hc123, hcz]
      rw [hfactor]
      change m1 + m2 + m3 + mz ∈ (p1 * p2 * p3 * pz).support
      rw [mem_support_iff, hc123z, mul_one]
      exact mul_ne_zero (mul_ne_zero hneg2 hneg2) hneg2
    exact hsupp_m0 ▸ Finset.le_sup (f := fun e : Fin (supNumVars σ ψ.numVars) →₀ ℕ ↦
      e.support.card) hm₀_mem

end SupportPoly

end Papers.lipics_icalp_2024_16

