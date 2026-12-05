module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Neuberger, Nándor Sieben, James W.
   Swift, "Invariant Polydiagonal Subspaces of Matrices and Constraint Programming",
   arXiv:2411.10904, https://arxiv.org/abs/2411.10904. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2411_10904.ColoringVectors
public import Papers.arxiv_2411_10904.Defs
public import Papers.arxiv_2411_10904.PolydiagonalBasis
public import Papers.arxiv_2411_10904.SignedAutExamples
public import Papers.arxiv_2411_10904.TaggedPartitions

import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Path Graph $P_{100}$ Classification and Petersen Graph Examples

Complete formalization of Example 7.2 ($P_{100}$ 20-subspace classification, singleton
$\Gamma$-orbits, and $4$ fixed-point subspaces) together with the structural, automorphism-group,
and explicit synchrony/anti-synchrony/AIS formalization of Example 7.1 (Petersen graph; the
solver-enumerated global totals of 240 subspaces, 22 orbits, 147 anti-synchrony subspaces, and
2 AIS orbits are computational benchmark outputs not kernel-enumerated here) from Neuberger,
Sieben, and Swift, *Invariant Polydiagonal Subspaces of Matrices and Constraint Programming*
(`arXiv:2411.10904`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_10904.pathEvenSymFold`, `pathOddSymFold`, `pathEvenAntiFold`,
  `pathOddAntiFold`, `pathGraph_invariant_coloringVec_classification`: complete classification of
  $L(P_n)$-invariant coloring vectors ($n \ge 2$).
- `Papers.arxiv_2411_10904.path100InvList`, `card_path100InvList`,
  `path100_invariant_coloringVec_iff`, `natCard_path100_invariant_polydiagonal`,
  `path100_invariant_singleton_orbit`, `path100_fixed_point_iff`: exact count of $20$
  $L(P_{100})$-invariant polydiagonal subspaces, singleton $\Gamma$-orbits, and $4$ fixed-point
  subspaces ($16$ AIS).
- `Papers.arxiv_2411_10904.petersenPair`, `petersenGraph`, `petersenGraph_neighborFinset_card`,
  `petersenGraph_edgeFinset_card`, `petersenAutHom`, `petersenAutEquiv`,
  `natCard_petersenGraph_aut`, `natCard_signedAut_petersenGraph`: Kneser $K(5, 2)$ Petersen graph,
  $3$-regularity, $15$ edges, $\mathrm{Aut}(\mathrm{Petersen}) \cong S_5$, and $|\Gamma| = 240$.
- `Papers.arxiv_2411_10904.petersenConstCol`, `petersenFullCol`, `petersenEquitableCol`,
  `petersenZeroCol`, `petersenAISCol`, `isAnomalousInvariantSubspace_petersenAISCol`: explicit
  synchrony, anti-synchrony fixed-point, and AIS subspaces of the Petersen adjacency matrix.

## Source correspondence

- Example 7.1 (`poly.tex:672-678`): Petersen graph, $\mathrm{Aut} \cong S_5$, $|\Gamma| = 240$,
  and explicit synchrony, anti-synchrony, and AIS subspaces.
- Example 7.2 (`poly.tex:680-698`): complete $20$-subspace classification of $L(P_{100})$,
  singleton $\Gamma$-orbits, and $4$ fixed-point subspaces vs. $16$ AIS.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_10904

open Matrix SimpleGraph

/-! ### Part A: Folding families and Laplacian classification on $P_n$ -/
private def evenSymSeq (r k : ℕ) : ℤ :=
  let m := k % (2 * r); if m < r then (m : ℤ) + 1 else ((2 * r - m : ℕ) : ℤ)
private def oddSymSeq (r k : ℕ) : ℤ :=
  let m := k % (2 * r - 1); if m < r then (m : ℤ) + 1 else ((2 * r - 1 - m : ℕ) : ℤ)
private def evenAntiSeq (r k : ℕ) : ℤ :=
  let m := k % (4 * r)
  if m < r then (m : ℤ) + 1 else if m < 2 * r then -((2 * r - m : ℕ) : ℤ)
  else if m < 3 * r then -((m - 2 * r + 1 : ℕ) : ℤ) else ((4 * r - m : ℕ) : ℤ)
private def oddAntiSeq (r k : ℕ) : ℤ :=
  let m := k % (4 * r + 2)
  if m < r then (m : ℤ) + 1 else if m = r then 0
  else if m < 2 * r + 1 then -((2 * r + 1 - m : ℕ) : ℤ)
  else if m < 3 * r + 1 then -((m - (2 * r + 1) + 1 : ℕ) : ℤ)
  else if m = 3 * r + 1 then 0 else ((4 * r + 2 - m : ℕ) : ℤ)

/-- Even symmetric fold on $P_n$ with block $(1, \ldots, r, r, \ldots, 1)$ of period $2r$. -/
def pathEvenSymFold (n r : ℕ) : Fin n → ℤ := fun i ↦ evenSymSeq r i.val
theorem pathEvenSymFold_def (n r : ℕ) : pathEvenSymFold n r = fun i ↦
    let m := i.val % (2 * r); if m < r then (m : ℤ) + 1 else ((2 * r - m : ℕ) : ℤ) := by rfl
@[simp] theorem pathEvenSymFold_apply (n r : ℕ) (i : Fin n) :
    pathEvenSymFold n r i = if i.val % (2 * r) < r then ((i.val % (2 * r) : ℕ) : ℤ) + 1
      else ((2 * r - i.val % (2 * r) : ℕ) : ℤ) := by rfl

/-- Odd symmetric fold on $P_n$ with block $(1, \ldots, r, r - 1, \ldots, 1)$ of period $2r - 1$. -/
def pathOddSymFold (n r : ℕ) : Fin n → ℤ := fun i ↦ oddSymSeq r i.val
theorem pathOddSymFold_def (n r : ℕ) : pathOddSymFold n r = fun i ↦
    let m := i.val % (2 * r - 1); if m < r then (m : ℤ) + 1 else ((2 * r - 1 - m : ℕ) : ℤ) := by rfl
@[simp] theorem pathOddSymFold_apply (n r : ℕ) (i : Fin n) :
    pathOddSymFold n r i = if i.val % (2 * r - 1) < r then ((i.val % (2 * r - 1) : ℕ) : ℤ) + 1
      else ((2 * r - 1 - i.val % (2 * r - 1) : ℕ) : ℤ) := by rfl

/-- Even antisymmetric fold on $P_n$ with block
$(1, \ldots, r, -r, \ldots, -1, -1, \ldots, -r, r, \ldots, 1)$ of period $4r$. -/
def pathEvenAntiFold (n r : ℕ) : Fin n → ℤ := fun i ↦ evenAntiSeq r i.val
theorem pathEvenAntiFold_def (n r : ℕ) : pathEvenAntiFold n r = fun i ↦
    let m := i.val % (4 * r)
    if m < r then (m : ℤ) + 1 else if m < 2 * r then -((2 * r - m : ℕ) : ℤ)
    else if m < 3 * r then -((m - 2 * r + 1 : ℕ) : ℤ) else ((4 * r - m : ℕ) : ℤ) := by rfl
@[simp] theorem pathEvenAntiFold_apply (n r : ℕ) (i : Fin n) :
    pathEvenAntiFold n r i =
      if i.val % (4 * r) < r then ((i.val % (4 * r) : ℕ) : ℤ) + 1
      else if i.val % (4 * r) < 2 * r then -((2 * r - i.val % (4 * r) : ℕ) : ℤ)
      else if i.val % (4 * r) < 3 * r then -((i.val % (4 * r) - 2 * r + 1 : ℕ) : ℤ)
      else ((4 * r - i.val % (4 * r) : ℕ) : ℤ) := by rfl

/-- Odd antisymmetric fold on $P_n$ with block
$(1, \ldots, r, 0, -r, \ldots, -1, -1, \ldots, -r, 0, r, \ldots, 1)$ of period $4r + 2$. -/
def pathOddAntiFold (n r : ℕ) : Fin n → ℤ := fun i ↦ oddAntiSeq r i.val
theorem pathOddAntiFold_def (n r : ℕ) : pathOddAntiFold n r = fun i ↦
    let m := i.val % (4 * r + 2)
    if m < r then (m : ℤ) + 1 else if m = r then 0
    else if m < 2 * r + 1 then -((2 * r + 1 - m : ℕ) : ℤ)
    else if m < 3 * r + 1 then -((m - (2 * r + 1) + 1 : ℕ) : ℤ)
    else if m = 3 * r + 1 then 0 else ((4 * r + 2 - m : ℕ) : ℤ) := by rfl
@[simp] theorem pathOddAntiFold_apply (n r : ℕ) (i : Fin n) :
    pathOddAntiFold n r i =
      if i.val % (4 * r + 2) < r then ((i.val % (4 * r + 2) : ℕ) : ℤ) + 1
      else if i.val % (4 * r + 2) = r then 0
      else if i.val % (4 * r + 2) < 2 * r + 1 then -((2 * r + 1 - i.val % (4 * r + 2) : ℕ) : ℤ)
      else if i.val % (4 * r + 2) < 3 * r + 1 then
        -((i.val % (4 * r + 2) - (2 * r + 1) + 1 : ℕ) : ℤ)
      else if i.val % (4 * r + 2) = 3 * r + 1 then 0
      else ((4 * r + 2 - i.val % (4 * r + 2) : ℕ) : ℤ) := by rfl

/-! ### Modular arithmetic and ghost-neighbor Laplacian framework -/
private theorem add_prev_mod {i P : ℕ} (hP : 0 < P) :
    (i + P - 1) % P = if i % P = 0 then P - 1 else i % P - 1 := by
  have hdiv := (Nat.div_add_mod i P).symm; have hlt : i % P < P := Nat.mod_lt i hP
  rw [show i + P - 1 = P * (i / P) + (i % P + P - 1) by omega, Nat.mul_add_mod]
  split_ifs with h
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show i % P + P - 1 = (i % P - 1) + P by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
private theorem pred_mod_of_mod_eq {m P k : ℕ} (hP : 0 < P) (hm : 0 < m) (h : m % P = k) :
    (m - 1) % P = if k = 0 then P - 1 else k - 1 := by
  rw [← Nat.add_mod_right (m - 1) P, show m - 1 + P = m + P - 1 by omega, add_prev_mod hP, h]
private theorem add_next_mod {i P : ℕ} (hP : 0 < P) :
    (i + 1) % P = if i % P + 1 = P then 0 else i % P + 1 := by
  rw [Nat.add_mod]; have hlt : i % P < P := Nat.mod_lt i hP
  rcases eq_or_lt_of_le (show 1 ≤ P by omega) with rfl | hP2
  · simp [show i % 1 = 0 by omega]
  · rw [Nat.mod_eq_of_lt hP2]; split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
private theorem rev_mod_eq {n P k i : ℕ} (hP : 0 < P) (hi : i < n) (hn : n % P = k) :
    (n - 1 - i) % P = if i % P < k then k - 1 - i % P else P + k - 1 - i % P := by
  have hdivn : n = P * (n / P) + k := by rw [← hn]; exact (Nat.div_add_mod n P).symm
  have hdivi := (Nat.div_add_mod i P).symm; have hklt : k < P := hn ▸ Nat.mod_lt n hP
  have hilt : i % P < P := Nat.mod_lt i hP; have hqle : i / P ≤ n / P := Nat.div_le_div_right hi.le
  have hsub : P * (n / P - i / P) + P * (i / P) = P * (n / P) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hqle]
  split_ifs with h
  · rw [show n - 1 - i = P * (n / P - i / P) + (k - 1 - i % P) by omega, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]
  · have hqlt : i / P < n / P := lt_of_le_of_ne hqle fun heq ↦ by rw [heq] at hdivi; omega
    have h1 : P * (n / P - i / P - 1) + P = P * (n / P - i / P) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [show n - 1 - i = P * (n / P - i / P - 1) + (P + k - 1 - i % P) by omega,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
private theorem mod_two_mul_of_dvd {d n : ℕ} (hd : 0 < d) (hdvd : d ∣ n) :
    n % (2 * d) = 0 ∨ n % (2 * d) = d := by
  obtain ⟨q, rfl⟩ := hdvd
  rcases Nat.even_or_odd q with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · left; rw [show d * (t + t) = 2 * d * t by ring, Nat.mul_mod_right]
  · right; rw [show d * (2 * t + 1) = d + 2 * d * t by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
private theorem dvd_of_mod_two_mul {d n : ℕ} (h : n % (2 * d) = 0 ∨ n % (2 * d) = d) : d ∣ n := by
  have hdiv := (Nat.div_add_mod n (2 * d)).symm
  rcases h with hm | hm
  · exact ⟨2 * (n / (2 * d)), by rw [hm, add_zero] at hdiv; linarith⟩
  · exact ⟨2 * (n / (2 * d)) + 1, by rw [hm] at hdiv; linarith⟩
private def leftNbr {n : ℕ} (i : Fin n) : Fin n :=
  if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else i
private def rightNbr {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i
private theorem leftNbr_pos {n : ℕ} {i : Fin n} (h : 0 < i.val) :
    leftNbr i = ⟨i.val - 1, by omega⟩ := by simp [leftNbr, h]
private theorem leftNbr_zero {n : ℕ} {i : Fin n} (h : i.val = 0) : leftNbr i = i := by
  simp [leftNbr, h]
private theorem rightNbr_lt {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
    rightNbr i = ⟨i.val + 1, h⟩ := by simp [rightNbr, h]
private theorem rightNbr_last {n : ℕ} {i : Fin n} (h : ¬(i.val + 1 < n)) : rightNbr i = i := by
  simp [rightNbr, h]
private theorem pathGraph_lapMatrix_mulVec_eq {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (i : Fin n) :
    ((SimpleGraph.pathGraph n).lapMatrix ℝ).mulVec x i =
      2 * x i - x (leftNbr i) - x (rightNbr i) := by
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  by_cases h0 : i.val = 0
  · have hnbr : (SimpleGraph.pathGraph n).neighborFinset i = {⟨1, by omega⟩} := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, pathGraph_adj]
      exact ⟨by rintro (h | h) <;> [exact Fin.ext (by dsimp; omega); omega],
        by rintro rfl; exact Or.inl (by dsimp; omega)⟩
    rw [hnbr, Finset.sum_singleton, leftNbr_zero h0, rightNbr_lt (by omega),
      show (⟨i.val + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega)]; ring
  · by_cases hlast : i.val + 1 = n
    · have hnbr : (SimpleGraph.pathGraph n).neighborFinset i = {⟨i.val - 1, by omega⟩} := by
        ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, pathGraph_adj]
        exact ⟨by rintro (h | h) <;> [omega; exact Fin.ext (by dsimp; omega)],
          by rintro rfl; exact Or.inr (by dsimp; omega)⟩
      rw [hnbr, Finset.sum_singleton, leftNbr_pos (by omega), rightNbr_last (by omega)]; ring
    · have hnbr : (SimpleGraph.pathGraph n).neighborFinset i =
          {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
        ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
          pathGraph_adj]
        exact ⟨by rintro (h | h) <;> [exact Or.inr (Fin.ext (by dsimp; omega));
            exact Or.inl (Fin.ext (by dsimp; omega))],
          by rintro (rfl | rfl) <;> [exact Or.inr (by dsimp; omega); exact Or.inl rfl]⟩
      have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [hnbr, Finset.sum_pair hne, leftNbr_pos (by omega), rightNbr_lt (by omega)]; ring
private def NbrPairEq (g : ℕ → ℤ) (P a b : ℕ) : Prop :=
  (g ((a + P - 1) % P) = -g ((a + 1) % P) ∧ g ((b + P - 1) % P) = -g ((b + 1) % P)) ∨
  (g ((a + P - 1) % P) = g ((b + P - 1) % P) ∧ g ((a + 1) % P) = g ((b + 1) % P)) ∨
  (g ((a + P - 1) % P) = g ((b + 1) % P) ∧ g ((a + 1) % P) = g ((b + P - 1) % P))
private def NbrPairNeg (g : ℕ → ℤ) (P a b : ℕ) : Prop :=
  (g ((a + P - 1) % P) = -g ((a + 1) % P) ∧ g ((b + P - 1) % P) = -g ((b + 1) % P)) ∨
  (g ((a + P - 1) % P) = -g ((b + P - 1) % P) ∧ g ((a + 1) % P) = -g ((b + 1) % P)) ∨
  (g ((a + P - 1) % P) = -g ((b + 1) % P) ∧ g ((a + 1) % P) = -g ((b + P - 1) % P))
private structure PeriodicFoldSpec (r P : ℕ) where
  g : ℕ → ℤ
  hP : r < P
  hper : ∀ k, g (k % P) = g k
  h0 : g (P - 1) = g 0
  hramp : ∀ j < r, g j = (j : ℤ) + 1
  hbound : ∀ m < P, -(r : ℤ) ≤ g m ∧ g m ≤ (r : ℤ)
  hZero : ∀ m < P, g m = 0 → g ((m + P - 1) % P) = -g ((m + 1) % P)
  hEq : ∀ a b, a < P → b < P → g a = g b → NbrPairEq g P a b
  hNeg : ∀ a b, a < P → b < P → g a = -g b → NbrPairNeg g P a b
private theorem periodic_leftNbr {n r P : ℕ} (hr : 1 ≤ r) (S : PeriodicFoldSpec r P) (i : Fin n) :
    S.g (leftNbr i).val = S.g ((i.val % P + P - 1) % P) := by
  have hP : 0 < P := by have := S.hP; omega
  by_cases hi : 0 < i.val
  · rw [leftNbr_pos hi, ← S.hper (i.val - 1), pred_mod_of_mod_eq hP hi rfl]
    have h1 := add_prev_mod (i := i.val % P) hP; rw [Nat.mod_mod] at h1; rw [h1]
  · rw [leftNbr_zero (by omega), show i.val = 0 by omega, Nat.zero_mod, zero_add,
      Nat.mod_eq_of_lt (by omega : P - 1 < P), S.h0]
private theorem periodic_rightNbr {n r P : ℕ} (hr : 1 ≤ r) (S : PeriodicFoldSpec r P)
    (hlast : S.g (n - 1) = S.g n) (i : Fin n) :
    S.g (rightNbr i).val = S.g ((i.val % P + 1) % P) := by
  have hP : 0 < P := by have := S.hP; omega
  by_cases hi : i.val + 1 < n
  · rw [rightNbr_lt hi, ← S.hper (i.val + 1), add_next_mod hP]
    have h1 := add_next_mod (i := i.val % P) hP; rw [Nat.mod_mod] at h1; rw [h1]
  · rw [rightNbr_last hi, show i.val = n - 1 by omega]
    conv_lhs => rw [hlast, ← S.hper n, show n = (n - 1) + 1 by omega, add_next_mod hP]
    have h1 := add_next_mod (i := (n - 1) % P) hP; rw [Nat.mod_mod] at h1; rw [h1]
private theorem isColoringVec_of_spec {n r P : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (S : PeriodicFoldSpec r P) : IsColoringVec (fun i : Fin n ↦ S.g i.val) := by
  have hP : 0 < P := by have := S.hP; omega
  rw [isColoringVec_iff]
  refine ⟨fun i hi ↦ Or.inr (by rw [S.hramp i.val (by omega), hi]; norm_num), fun i hi ↦ ?_⟩
  by_cases hlt : i.val < r
  · have hp : S.g (i.val - 1) ≤ prefixMax (fun j : Fin n ↦ S.g j.val) i hi :=
      le_prefixMax hi (j := ⟨i.val - 1, by omega⟩) (by change i.val - 1 < i.val; omega)
    rw [S.hramp (i.val - 1) (by omega)] at hp; rw [S.hramp i.val hlt]; omega
  · have hl : S.g (r - 1) ≤ prefixMax (fun j : Fin n ↦ S.g j.val) i hi :=
      le_prefixMax hi (j := ⟨r - 1, by omega⟩) (by change r - 1 < i.val; omega)
    rw [S.hramp (r - 1) (by omega)] at hl
    have hb := S.hbound (i.val % P) (Nat.mod_lt _ hP); rw [S.hper] at hb; omega
private theorem isMatrixInvariant_of_spec {n r P : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (S : PeriodicFoldSpec r P) (hlast : S.g (n - 1) = S.g n) :
    IsMatrixInvariant ((SimpleGraph.pathGraph n).lapMatrix ℝ)
      (colorPolydiagonalSubspace (fun i : Fin n ↦ S.g i.val)) := by
  have hP : 0 < P := by have := S.hP; omega
  rw [isMatrixInvariant_iff]; intro x hx; rw [mem_colorPolydiagonalSubspace_iff] at hx ⊢
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [pathGraph_lapMatrix_mulVec_eq hn x i, pathGraph_lapMatrix_mulVec_eq hn x j, hx.1 i j hij]
    have hrel := S.hEq (i.val % P) (j.val % P) (Nat.mod_lt _ hP) (Nat.mod_lt _ hP)
      (by rwa [S.hper, S.hper])
    rw [NbrPairEq, ← periodic_leftNbr hr S i, ← periodic_rightNbr hr S hlast i,
      ← periodic_leftNbr hr S j, ← periodic_rightNbr hr S hlast j] at hrel
    rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hx.2 _ _ h1, hx.2 _ _ h2]; ring
    · rw [hx.1 _ _ h1, hx.1 _ _ h2]
    · rw [hx.1 _ _ h1, hx.1 _ _ h2]; ring
  · rw [pathGraph_lapMatrix_mulVec_eq hn x i, pathGraph_lapMatrix_mulVec_eq hn x j, hx.2 i j hij]
    have hrel := S.hNeg (i.val % P) (j.val % P) (Nat.mod_lt _ hP) (Nat.mod_lt _ hP)
      (by rwa [S.hper, S.hper])
    rw [NbrPairNeg, ← periodic_leftNbr hr S i, ← periodic_rightNbr hr S hlast i,
      ← periodic_leftNbr hr S j, ← periodic_rightNbr hr S hlast j] at hrel
    rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hx.2 _ _ h1, hx.2 _ _ h2] <;> ring

/-! ### Periodic specifications and invariance for the four folding families -/
private theorem nbrPairEq_of_refl {P a b : ℕ} (hP : 0 < P) (ha : a < P) (hb : b < P)
    (g : ℕ → ℤ) (hrefl : ∀ x y, x < P → y < P → x + y = P - 1 → g x = g y)
    (h : a = b ∨ a + b = P - 1) : NbrPairEq g P a b := by
  rcases h with rfl | hsum
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [NbrPairEq, add_prev_mod hP, add_next_mod hP, add_prev_mod hP, add_next_mod hP,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact Or.inr (Or.inr ⟨hrefl _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega), hrefl _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega)⟩)
private theorem nbrPairNeg_of_anti {Q a b : ℕ} (hQ : 0 < Q) (ha : a < 2 * Q) (hb : b < 2 * Q)
    (g : ℕ → ℤ)
    (hanti : ∀ x y, x < 2 * Q → y < 2 * Q →
      (x = y + Q ∨ y = x + Q ∨ x + y = Q - 1 ∨ x + y = 3 * Q - 1) → g x = -g y)
    (h : (a = b + Q ∨ b = a + Q) ∨ (a + b = Q - 1 ∨ a + b = 3 * Q - 1)) :
    NbrPairNeg g (2 * Q) a b := by
  have hP : 0 < 2 * Q := by omega
  rw [NbrPairNeg, add_prev_mod hP, add_next_mod hP, add_prev_mod hP, add_next_mod hP,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rcases h with hshift | hsum
  · exact Or.inr (Or.inl ⟨hanti _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega), hanti _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega)⟩)
  · exact Or.inr (Or.inr ⟨hanti _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega), hanti _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega)⟩)
private def mkPosFoldSpec {r P : ℕ} (g : ℕ → ℤ) (hP : r < P) (hper : ∀ k, g (k % P) = g k)
    (hramp : ∀ j < r, g j = (j : ℤ) + 1) (hpos : ∀ m < P, 0 < g m ∧ g m ≤ (r : ℤ))
    (hrefl : ∀ x y, x < P → y < P → x + y = P - 1 → g x = g y)
    (heq_iff : ∀ a b, a < P → b < P → g a = g b → a = b ∨ a + b = P - 1) :
    PeriodicFoldSpec r P where
  g := g
  hP := hP
  hper := hper
  h0 := hrefl (P - 1) 0 (by omega) (by omega) (by omega)
  hramp := hramp
  hbound m hm := by have := hpos m hm; omega
  hZero m hm hz := by exfalso; have := hpos m hm; omega
  hEq a b ha hb h := nbrPairEq_of_refl (by omega) ha hb g hrefl (heq_iff a b ha hb h)
  hNeg a b ha hb h := by exfalso; have := hpos a ha; have := hpos b hb; omega
private def evenSymSpec {r : ℕ} (hr : 1 ≤ r) : PeriodicFoldSpec r (2 * r) :=
  mkPosFoldSpec (evenSymSeq r) (by omega) (fun _ ↦ by simp [evenSymSeq])
    (fun j hj ↦ by simp only [evenSymSeq, Nat.mod_eq_of_lt (by omega : j < 2 * r), hj, ↓reduceIte])
    (fun m hm ↦ by simp only [evenSymSeq, Nat.mod_eq_of_lt hm]; split_ifs <;> omega)
    (fun x y hx hy _ ↦ by
      simp only [evenSymSeq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]; split_ifs <;> omega)
    (fun a b ha hb h ↦ by
      simp only [evenSymSeq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
      split_ifs at h <;> omega)
private def oddSymSpec {r : ℕ} (hr : 2 ≤ r) : PeriodicFoldSpec r (2 * r - 1) :=
  mkPosFoldSpec (oddSymSeq r) (by omega) (fun _ ↦ by simp [oddSymSeq])
    (fun j hj ↦ by
      simp only [oddSymSeq, Nat.mod_eq_of_lt (by omega : j < 2 * r - 1), hj, ↓reduceIte])
    (fun m hm ↦ by simp only [oddSymSeq, Nat.mod_eq_of_lt hm]; split_ifs <;> omega)
    (fun x y hx hy _ ↦ by
      simp only [oddSymSeq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]; split_ifs <;> omega)
    (fun a b ha hb h ↦ by
      simp only [oddSymSeq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
      split_ifs at h <;> omega)
private def evenAntiSpec {r : ℕ} (hr : 1 ≤ r) : PeriodicFoldSpec r (4 * r) where
  g := evenAntiSeq r
  hP := by omega
  hper _ := by simp [evenAntiSeq]
  h0 := by
    simp only [evenAntiSeq, Nat.mod_eq_of_lt (by omega : 4 * r - 1 < 4 * r), Nat.zero_mod]
    split_ifs <;> omega
  hramp j hj := by
    simp only [evenAntiSeq, Nat.mod_eq_of_lt (by omega : j < 4 * r), hj, ↓reduceIte]
  hbound m hm := by simp only [evenAntiSeq, Nat.mod_eq_of_lt hm]; split_ifs <;> omega
  hZero m hm hz := by
    exfalso; simp only [evenAntiSeq, Nat.mod_eq_of_lt hm] at hz; split_ifs at hz <;> omega
  hEq a b ha hb heq := nbrPairEq_of_refl (by omega) ha hb _
    (fun x y hx hy _ ↦ by
      simp only [evenAntiSeq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]; split_ifs <;> omega)
    (by simp only [evenAntiSeq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
        split_ifs at heq <;> omega)
  hNeg a b ha hb hneg := by
    have h4 : 4 * r = 2 * (2 * r) := by omega
    rw [h4]; exact nbrPairNeg_of_anti (Q := 2 * r) (by omega) (by omega) (by omega) _
      (fun x y hx hy _ ↦ by
        simp only [evenAntiSeq, Nat.mod_eq_of_lt (by omega : x < 4 * r),
          Nat.mod_eq_of_lt (by omega : y < 4 * r)]; split_ifs <;> omega)
      (by simp only [evenAntiSeq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hneg
          split_ifs at hneg <;> omega)
private theorem oddAntiSeq_zero_nbr {r m : ℕ} (hr : 1 ≤ r) (hz : m = r ∨ m = 3 * r + 1) :
    oddAntiSeq r ((m + (4 * r + 2) - 1) % (4 * r + 2)) =
      -oddAntiSeq r ((m + 1) % (4 * r + 2)) := by
  rcases hz with h | h <;> rw [h]
  · rw [show r + (4 * r + 2) - 1 = (4 * r + 2) + (r - 1) by omega, Nat.add_mod_left]
    simp only [oddAntiSeq, Nat.mod_eq_of_lt (by omega : r - 1 < 4 * r + 2),
      Nat.mod_eq_of_lt (by omega : r + 1 < 4 * r + 2)]; split_ifs <;> omega
  · rw [show 3 * r + 1 + (4 * r + 2) - 1 = (4 * r + 2) + 3 * r by omega, Nat.add_mod_left]
    simp only [oddAntiSeq, Nat.mod_eq_of_lt (by omega : 3 * r < 4 * r + 2),
      Nat.mod_eq_of_lt (by omega : 3 * r + 1 + 1 < 4 * r + 2)]; split_ifs <;> omega
private def oddAntiSpec {r : ℕ} (hr : 1 ≤ r) : PeriodicFoldSpec r (4 * r + 2) where
  g := oddAntiSeq r
  hP := by omega
  hper _ := by simp [oddAntiSeq]
  h0 := by
    simp only [oddAntiSeq, Nat.mod_eq_of_lt (by omega : 4 * r + 2 - 1 < 4 * r + 2), Nat.zero_mod]
    split_ifs <;> omega
  hramp j hj := by
    simp only [oddAntiSeq, Nat.mod_eq_of_lt (by omega : j < 4 * r + 2), hj, ↓reduceIte]
  hbound m hm := by simp only [oddAntiSeq, Nat.mod_eq_of_lt hm]; split_ifs <;> omega
  hZero m hm hz := oddAntiSeq_zero_nbr hr
    (by simp only [oddAntiSeq, Nat.mod_eq_of_lt hm] at hz; split_ifs at hz <;> omega)
  hEq a b ha hb heq := by
    have hab : ((a = r ∨ a = 3 * r + 1) ∧ (b = r ∨ b = 3 * r + 1)) ∨
        (a = b ∨ a + b = 4 * r + 1) := by
      simp only [oddAntiSeq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
      split_ifs at heq <;> omega
    rcases hab with ⟨ha0, hb0⟩ | h
    · exact Or.inl ⟨oddAntiSeq_zero_nbr hr ha0, oddAntiSeq_zero_nbr hr hb0⟩
    · exact nbrPairEq_of_refl (by omega) ha hb _
        (fun x y hx hy _ ↦ by
          simp only [oddAntiSeq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]; split_ifs <;> omega) h
  hNeg a b ha hb hneg := by
    have hab : ((a = r ∨ a = 3 * r + 1) ∧ (b = r ∨ b = 3 * r + 1)) ∨
        ((a = b + (2 * r + 1) ∨ b = a + (2 * r + 1)) ∨
         (a + b = (2 * r + 1) - 1 ∨ a + b = 3 * (2 * r + 1) - 1)) := by
      simp only [oddAntiSeq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hneg
      split_ifs at hneg <;> omega
    rcases hab with ⟨ha0, hb0⟩ | h
    · exact Or.inl ⟨oddAntiSeq_zero_nbr hr ha0, oddAntiSeq_zero_nbr hr hb0⟩
    · have h4 : 4 * r + 2 = 2 * (2 * r + 1) := by omega
      rw [h4]; exact nbrPairNeg_of_anti (Q := 2 * r + 1) (by omega) (by omega) (by omega) _
        (fun x y hx hy _ ↦ by
          simp only [oddAntiSeq, Nat.mod_eq_of_lt (by omega : x < 4 * r + 2),
            Nat.mod_eq_of_lt (by omega : y < 4 * r + 2)]; split_ifs <;> omega) h

theorem isColoringVec_pathEvenSymFold {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    IsColoringVec (pathEvenSymFold n r) := isColoringVec_of_spec hr hrn (evenSymSpec hr)
theorem isColoringVec_pathOddSymFold {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) :
    IsColoringVec (pathOddSymFold n r) := isColoringVec_of_spec (by omega) hrn (oddSymSpec hr)
theorem isColoringVec_pathEvenAntiFold {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    IsColoringVec (pathEvenAntiFold n r) := isColoringVec_of_spec hr hrn (evenAntiSpec hr)
theorem isColoringVec_pathOddAntiFold {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    IsColoringVec (pathOddAntiFold n r) := isColoringVec_of_spec hr hrn (oddAntiSpec hr)

theorem isMatrixInvariant_lapMatrix_pathEvenSymFold {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hdvd : r ∣ n) : IsMatrixInvariant ((SimpleGraph.pathGraph n).lapMatrix ℝ)
      (colorPolydiagonalSubspace (pathEvenSymFold n r)) := by
  apply isMatrixInvariant_of_spec hn hr (evenSymSpec hr)
  change evenSymSeq r (n - 1) = evenSymSeq r n
  rcases mod_two_mul_of_dvd (by omega) hdvd with hm | hm <;>
  · have hm1 := pred_mod_of_mod_eq (by omega : 0 < 2 * r) (by omega : 0 < n) hm
    simp only [evenSymSeq, hm, hm1]; split_ifs <;> omega

theorem isMatrixInvariant_lapMatrix_pathOddSymFold {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r)
    (hdvd : (2 * r - 1) ∣ n) : IsMatrixInvariant ((SimpleGraph.pathGraph n).lapMatrix ℝ)
      (colorPolydiagonalSubspace (pathOddSymFold n r)) := by
  apply isMatrixInvariant_of_spec hn (by omega) (oddSymSpec hr)
  change oddSymSeq r (n - 1) = oddSymSeq r n
  have hm : n % (2 * r - 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hm1 := pred_mod_of_mod_eq (by omega : 0 < 2 * r - 1) (by omega : 0 < n) hm
  simp only [oddSymSeq, hm, hm1]; split_ifs <;> omega

theorem isMatrixInvariant_lapMatrix_pathEvenAntiFold {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hdvd : (2 * r) ∣ n) : IsMatrixInvariant ((SimpleGraph.pathGraph n).lapMatrix ℝ)
      (colorPolydiagonalSubspace (pathEvenAntiFold n r)) := by
  apply isMatrixInvariant_of_spec hn hr (evenAntiSpec hr)
  change evenAntiSeq r (n - 1) = evenAntiSeq r n
  have hm0 : n % (4 * r) = 0 ∨ n % (4 * r) = 2 * r := by
    simpa [show 2 * (2 * r) = 4 * r by omega] using mod_two_mul_of_dvd (by omega : 0 < 2 * r) hdvd
  rcases hm0 with hm | hm <;>
  · have hm1 := pred_mod_of_mod_eq (by omega : 0 < 4 * r) (by omega : 0 < n) hm
    simp only [evenAntiSeq, hm, hm1]; split_ifs <;> omega

theorem isMatrixInvariant_lapMatrix_pathOddAntiFold {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hdvd : (2 * r + 1) ∣ n) : IsMatrixInvariant ((SimpleGraph.pathGraph n).lapMatrix ℝ)
      (colorPolydiagonalSubspace (pathOddAntiFold n r)) := by
  apply isMatrixInvariant_of_spec hn hr (oddAntiSpec hr)
  change oddAntiSeq r (n - 1) = oddAntiSeq r n
  have hm0 : n % (4 * r + 2) = 0 ∨ n % (4 * r + 2) = 2 * r + 1 := by
    simpa [show 2 * (2 * r + 1) = 4 * r + 2 by omega] using
      mod_two_mul_of_dvd (by omega : 0 < 2 * r + 1) hdvd
  rcases hm0 with hm | hm
  · have hm1 : (n - 1) % (4 * r + 2) = 4 * r + 1 := by
      have := pred_mod_of_mod_eq (by omega : 0 < 4 * r + 2) (by omega : 0 < n) hm
      simp at this; omega
    simp only [oddAntiSeq, hm, hm1]; split_ifs <;> omega
  · have hm1 : (n - 1) % (4 * r + 2) = 2 * r := by
      have := pred_mod_of_mod_eq (by omega : 0 < 4 * r + 2) (by omega : 0 < n) hm
      simp at this; omega
    simp only [oddAntiSeq, hm, hm1]; split_ifs <;> omega

/-! ### Completeness of the $L(P_n)$-invariant coloring-vector classification -/
private theorem signedDelta_neg (k z : ℤ) (hk : k ≠ 0) : signedDelta k (-z) = -signedDelta k z := by
  simp only [signedDelta_def]; split_ifs <;> first | omega | norm_num
private theorem signedDelta_pair_sum_zero {a b : ℤ}
    (h : ∀ k : ℤ, k ≠ 0 → signedDelta k a + signedDelta k b = 0) : a = -b := by
  by_cases ha : a = 0
  · subst ha; by_cases hb : b = 0
    · omega
    · have hk := h b hb; simp only [signedDelta_def] at hk
      split_ifs at hk <;> first | omega | norm_num at hk
  · have hk := h a ha; simp only [signedDelta_def] at hk
    split_ifs at hk <;> first | omega | norm_num at hk
private theorem signedDelta_pair_sum_eq {a b a' b' : ℤ}
    (h : ∀ k : ℤ, k ≠ 0 →
      signedDelta k a + signedDelta k b = signedDelta k a' + signedDelta k b') :
    (a = -b ∧ a' = -b') ∨ (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  by_cases hab : a = -b
  · left; refine ⟨hab, signedDelta_pair_sum_zero fun k hk ↦ ?_⟩
    have := h k hk; rw [hab, signedDelta_neg _ _ hk] at this; linarith
  · right; by_cases ha : a = 0
    · subst ha; have hb : b ≠ 0 := by omega
      have hkb := h b hb; simp only [signedDelta_def] at hkb
      have hba : a' = b ∨ b' = b := by split_ifs at hkb <;> first | omega | norm_num at hkb
      rcases hba with rfl | rfl
      · right; refine ⟨?_, rfl⟩; by_contra hb'0
        have hk := h b' (by omega); simp only [signedDelta_def] at hk
        split_ifs at hk <;> first | omega | norm_num at hk
      · left; refine ⟨?_, rfl⟩; by_contra ha'0
        have hk := h a' (by omega); simp only [signedDelta_def] at hk
        split_ifs at hk <;> first | omega | norm_num at hk
    · have hka := h a ha; simp only [signedDelta_def] at hka
      by_cases hba : b = a
      · subst hba; exact Or.inl (by split_ifs at hka <;> first | omega | norm_num at hka)
      · have h1 : a' = a ∨ b' = a := by split_ifs at hka <;> first | omega | norm_num at hka
        rcases h1 with rfl | rfl
        · left; refine ⟨rfl, ?_⟩
          have := signedDelta_pair_sum_zero (a := b) (b := -b') fun k hk ↦ by
            have := h k hk; rw [signedDelta_neg _ _ hk]; linarith
          omega
        · right; refine ⟨rfl, ?_⟩
          have := signedDelta_pair_sum_zero (a := b) (b := -a') fun k hk ↦ by
            have := h k hk; rw [signedDelta_neg _ _ hk]; linarith
          omega
private theorem pathLap_inv_zero {n : ℕ} (hn : 2 ≤ n) {c : Fin n → ℤ}
    (hinv : IsMatrixInvariant ((SimpleGraph.pathGraph n).lapMatrix ℝ)
      (colorPolydiagonalSubspace c)) {i : Fin n} (hi : c i = 0) :
    c (rightNbr i) = -c (leftNbr i) := by
  apply signedDelta_pair_sum_zero; intro k hk
  have hmem := (isMatrixInvariant_iff _ _).mp hinv _ (basisVec_mem_colorPolydiagonalSubspace c hk)
  have h0 := ((mem_colorPolydiagonalSubspace_iff_three_conds c _).mp hmem).2.2 i hi
  rw [pathGraph_lapMatrix_mulVec_eq hn] at h0; simp only [basisVec_apply, hi] at h0
  rw [show signedDelta k 0 = 0 by simp [signedDelta_def, hk]] at h0; linarith
private theorem pathLap_inv_eq {n : ℕ} (hn : 2 ≤ n) {c : Fin n → ℤ}
    (hinv : IsMatrixInvariant ((SimpleGraph.pathGraph n).lapMatrix ℝ)
      (colorPolydiagonalSubspace c)) {i j : Fin n} (hij : c i = c j) :
    (c (leftNbr i) = -c (rightNbr i) ∧ c (leftNbr j) = -c (rightNbr j)) ∨
    (c (leftNbr i) = c (leftNbr j) ∧ c (rightNbr i) = c (rightNbr j)) ∨
    (c (leftNbr i) = c (rightNbr j) ∧ c (rightNbr i) = c (leftNbr j)) := by
  apply signedDelta_pair_sum_eq; intro k hk
  have hmem := (isMatrixInvariant_iff _ _).mp hinv _ (basisVec_mem_colorPolydiagonalSubspace c hk)
  have heq := ((mem_colorPolydiagonalSubspace_iff c _).mp hmem).1 i j hij
  rw [pathGraph_lapMatrix_mulVec_eq hn, pathGraph_lapMatrix_mulVec_eq hn] at heq
  simp only [basisVec_apply, hij] at heq; linarith
private theorem pathLap_inv_neg {n : ℕ} (hn : 2 ≤ n) {c : Fin n → ℤ}
    (hinv : IsMatrixInvariant ((SimpleGraph.pathGraph n).lapMatrix ℝ)
      (colorPolydiagonalSubspace c)) {i j : Fin n} (hij : c i = -c j) :
    (c (leftNbr i) = -c (rightNbr i) ∧ c (leftNbr j) = -c (rightNbr j)) ∨
    (c (leftNbr i) = -c (leftNbr j) ∧ c (rightNbr i) = -c (rightNbr j)) ∨
    (c (leftNbr i) = -c (rightNbr j) ∧ c (rightNbr i) = -c (leftNbr j)) := by
  have h := signedDelta_pair_sum_eq (a := c (leftNbr i)) (b := c (rightNbr i))
    (a' := -c (leftNbr j)) (b' := -c (rightNbr j)) fun k hk ↦ by
    have hmem := (isMatrixInvariant_iff _ _).mp hinv _ (basisVec_mem_colorPolydiagonalSubspace c hk)
    have heq := ((mem_colorPolydiagonalSubspace_iff c _).mp hmem).2 i j hij
    rw [pathGraph_lapMatrix_mulVec_eq hn, pathGraph_lapMatrix_mulVec_eq hn] at heq
    simp only [basisVec_apply, hij, signedDelta_neg _ _ hk] at heq ⊢; linarith
  rcases h with ⟨h1, h2⟩ | h | h
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
private theorem eq_of_nbrPair_rel {gl gr y jl jr : ℤ}
    (hg : (gl = -gr ∧ jl = -jr) ∨ (gl = jl ∧ gr = jr) ∨ (gl = jr ∧ gr = jl))
    (hc : (gl = -y ∧ jl = -jr) ∨ (gl = jl ∧ y = jr) ∨ (gl = jr ∧ y = jl)) : y = gr := by
  rcases hg with ⟨_, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
private theorem eq_of_nbrPairNeg_rel {gl gr y jl jr : ℤ}
    (hg : (gl = -gr ∧ jl = -jr) ∨ (gl = -jl ∧ gr = -jr) ∨ (gl = -jr ∧ gr = -jl))
    (hc : (gl = -y ∧ jl = -jr) ∨ (gl = -jl ∧ y = -jr) ∨ (gl = -jr ∧ y = -jl)) : y = gr := by
  rcases hg with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
private theorem pathLap_unique_of_spec {n r P : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    {c : Fin n → ℤ}
    (hinv : IsMatrixInvariant ((SimpleGraph.pathGraph n).lapMatrix ℝ)
      (colorPolydiagonalSubspace c))
    (S : PeriodicFoldSpec r P) (hramp_c : ∀ j : Fin n, j.val < r → c j = (j.val : ℤ) + 1)
    (hcr : c ⟨r, hrn⟩ = S.g r) : (∀ i : Fin n, c i = S.g i.val) ∧ S.g (n - 1) = S.g n := by
  have hP0 : 0 < P := by have := S.hP; omega
  have hinit : ∀ j : Fin n, j.val ≤ r → c j = S.g j.val := fun j hj ↦ by
    rcases eq_or_lt_of_le hj with hjeq | hjlt
    · rw [show j = ⟨r, hrn⟩ from Fin.ext hjeq, hcr]
    · rw [hramp_c j hjlt, S.hramp j.val hjlt]
  have hnbr_j : ∀ j : Fin n, j.val < r →
      c (leftNbr j) = S.g ((j.val + P - 1) % P) ∧ c (rightNbr j) = S.g ((j.val + 1) % P) := by
    intro j hj; refine ⟨?_, ?_⟩
    · rw [hinit (leftNbr j) (by simp only [leftNbr]; split_ifs <;> (try dsimp only) <;> omega)]
      simpa [Nat.mod_eq_of_lt (by have := S.hP; omega : j.val < P)] using periodic_leftNbr hr S j
    · rw [rightNbr_lt (by omega), hinit _ (by dsimp; omega), S.hper]
  have hstep : ∀ i : Fin n, r ≤ i.val →
      c i = S.g i.val → c (leftNbr i) = S.g (i.val - 1) → c (rightNbr i) = S.g (i.val + 1) := by
    intro i hi hci hcl; set m := i.val % P; have hm : m < P := Nat.mod_lt _ hP0
    have hp : S.g (i.val - 1) = S.g ((m + P - 1) % P) := by
      rw [← S.hper (i.val - 1), pred_mod_of_mod_eq hP0 (by omega) rfl]
      have h1 := add_prev_mod (i := m) hP0; rw [Nat.mod_eq_of_lt hm] at h1; rw [h1]
    have hx : S.g (i.val + 1) = S.g ((m + 1) % P) := by
      rw [← S.hper (i.val + 1), add_next_mod hP0]
      have h1 := add_next_mod (i := m) hP0; rw [Nat.mod_eq_of_lt hm] at h1; rw [h1]
    rw [hp] at hcl; rw [hx]; have hgm : c i = S.g m := by rw [hci, S.hper]
    have hb := S.hbound m hm
    rcases lt_trichotomy (S.g m) 0 with hneg | hz | hpos
    · let j : Fin n := ⟨(-S.g m).toNat - 1, by omega⟩
      have hjr : j.val < r := by dsimp [j]; omega
      have ⟨hjl, hjr'⟩ := hnbr_j j hjr
      have hc_rel := pathLap_inv_neg hn hinv (i := i) (j := j)
        (by rw [hinit j (by omega), S.hramp j.val hjr, hgm]; dsimp [j]; omega)
      rw [hcl, hjl, hjr'] at hc_rel
      have hg_rel := S.hNeg m j.val hm (by have := S.hP; omega)
        (by rw [S.hramp j.val hjr]; dsimp [j]; omega)
      rw [NbrPairNeg] at hg_rel; exact eq_of_nbrPairNeg_rel hg_rel hc_rel
    · have := pathLap_inv_zero hn hinv (by rw [hgm, hz]); have := S.hZero m hm hz; omega
    · let j : Fin n := ⟨(S.g m).toNat - 1, by omega⟩
      have hjr : j.val < r := by dsimp [j]; omega
      have ⟨hjl, hjr'⟩ := hnbr_j j hjr
      have hc_rel := pathLap_inv_eq hn hinv (i := i) (j := j)
        (by rw [hinit j (by omega), S.hramp j.val hjr, hgm]; dsimp [j]; omega)
      rw [hcl, hjl, hjr'] at hc_rel
      have hg_rel := S.hEq m j.val hm (by have := S.hP; omega)
        (by rw [S.hramp j.val hjr]; dsimp [j]; omega)
      rw [NbrPairEq] at hg_rel; exact eq_of_nbrPair_rel hg_rel hc_rel
  have hall : ∀ k (hk : k < n), c ⟨k, hk⟩ = S.g k := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk; by_cases hkr : k ≤ r
      · exact hinit ⟨k, hk⟩ hkr
      · have hs := hstep ⟨k - 1, by omega⟩ (by dsimp; omega) (ih (k - 1) (by omega) (by omega))
          (by rw [leftNbr_pos (by dsimp; omega)]; exact ih (k - 2) (by omega) (by omega))
        rw [rightNbr_lt (by dsimp; omega)] at hs
        simpa only [show k - 1 + 1 = k by omega] using hs
  refine ⟨fun i ↦ hall i.val i.isLt, ?_⟩
  have hlast := hstep ⟨n - 1, by omega⟩ (by dsimp; omega) (hall (n - 1) (by omega))
    (by rw [leftNbr_pos (by dsimp; omega)]; exact hall (n - 2) (by omega))
  rw [rightNbr_last (by dsimp; omega), hall (n - 1) (by omega),
    show n - 1 + 1 = n by omega] at hlast
  exact hlast
private theorem ramp_nbr_lt {n r : ℕ} (hrn : r < n) {c : Fin n → ℤ}
    (hramp : ∀ j : Fin n, j.val < r → c j = (j.val : ℤ) + 1) {j : Fin n} (hj : j.val + 1 < r) :
    (c (leftNbr j) = 1 ∧ c (rightNbr j) = 2) ∨
      (c (leftNbr j) = (j.val : ℤ) ∧ c (rightNbr j) = (j.val : ℤ) + 2) := by
  by_cases hj0 : j.val = 0
  · left; exact ⟨by rw [leftNbr_zero hj0, hramp j (by omega), hj0]; norm_num,
      by rw [rightNbr_lt (by omega), hramp _ (by dsimp; omega)]; dsimp only; omega⟩
  · right; exact ⟨by rw [leftNbr_pos (by omega), hramp _ (by dsimp; omega)]; dsimp only; omega,
      by rw [rightNbr_lt (by omega), hramp _ (by dsimp; omega)]; dsimp only; omega⟩

/-- Complete classification of all Laplacian-invariant coloring vectors on the path graph $P_n$ for
every $n \ge 2$. -/
theorem pathGraph_invariant_coloringVec_classification {n : ℕ} (hn : 2 ≤ n)
    {c : Fin n → ℤ} (hc : IsColoringVec c)
    (hinv : IsMatrixInvariant ((SimpleGraph.pathGraph n).lapMatrix ℝ)
      (colorPolydiagonalSubspace c)) :
    c = (fun _ ↦ 0) ∨ c = (fun i ↦ (i.val : ℤ) + 1) ∨
    (∃ r, 1 ≤ r ∧ r < n ∧ r ∣ n ∧ c = pathEvenSymFold n r) ∨
    (∃ r, 2 ≤ r ∧ (2 * r - 1) ∣ n ∧ c = pathOddSymFold n r) ∨
    (∃ r, 1 ≤ r ∧ (2 * r) ∣ n ∧ c = pathEvenAntiFold n r) ∨
    (∃ r, 1 ≤ r ∧ (2 * r + 1) ∣ n ∧ c = pathOddAntiFold n r) := by
  rcases hc.first_eq_zero_or_one (i := ⟨0, by omega⟩) rfl with hc0 | hc0
  · left
    have hzero : ∀ m (hm : m < n), c ⟨m, hm⟩ = 0 := by
      intro m; induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm; match m with
        | 0 => exact hc0
        | 1 =>
          have h := pathLap_inv_zero hn hinv hc0
          rw [leftNbr_zero rfl, rightNbr_lt (by dsimp; omega), hc0] at h; exact h
        | k + 2 =>
          have h := pathLap_inv_zero hn hinv (ih (k + 1) (by omega) (by omega))
          rw [leftNbr_pos (by dsimp; omega), rightNbr_lt (by dsimp; omega)] at h
          dsimp only at h; simp only [Nat.add_sub_cancel] at h
          rw [ih k (by omega) (by omega)] at h; simpa using h
    funext i; exact hzero i.val i.isLt
  · by_cases hall : ∀ i : Fin n, c i = (i.val : ℤ) + 1
    · exact Or.inr (Or.inl (funext hall))
    · push Not at hall
      let S := Finset.univ.filter fun i : Fin n ↦ c i ≠ (i.val : ℤ) + 1
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hall; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let rFin := S.min' hSne; set r := rFin.val with hr_def
      have hrn : r < n := rFin.isLt
      have hrne : c rFin ≠ (r : ℤ) + 1 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hramp : ∀ j : Fin n, j.val < r → c j = (j.val : ℤ) + 1 := fun j hj ↦ by
        by_contra hne
        have hle : rFin ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        change r ≤ j.val at hle; omega
      have hr1 : 1 ≤ r := by
        by_contra h0; have hr0 : r = 0 := by omega
        rw [show rFin = ⟨0, by omega⟩ from Fin.ext hr0, hc0, hr0] at hrne; norm_num at hrne
      have hcr_bounds : -(r : ℤ) ≤ c rFin ∧ c rFin ≤ (r : ℤ) := by
        have := hc.component_bounds rFin; omega
      have hleft_r : c (leftNbr rFin) = (r : ℤ) := by
        rw [leftNbr_pos (by omega), hramp _ (by dsimp; omega)]; dsimp only; omega
      have hcr_cases : c rFin = (r : ℤ) ∨ (2 ≤ r ∧ c rFin = (r : ℤ) - 1) ∨
          c rFin = -(r : ℤ) ∨ c rFin = 0 := by
        by_contra hnot; push Not at hnot
        rcases lt_or_gt_of_ne hnot.2.2.2 with hneg | hpos
        · let j : Fin n := ⟨(-c rFin).toNat - 1, by omega⟩
          have hjv : (j.val : ℤ) = -c rFin - 1 := by dsimp [j]; omega
          have hpair := pathLap_inv_neg hn hinv (i := j) (j := rFin)
            (by rw [hramp j (by omega)]; omega)
          rcases ramp_nbr_lt hrn hramp (j := j) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases hpair with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hb⟩ <;> omega
        · let j : Fin n := ⟨(c rFin).toNat - 1, by omega⟩
          have hjv : (j.val : ℤ) = c rFin - 1 := by dsimp [j]; omega
          have hpair := pathLap_inv_eq hn hinv (i := j) (j := rFin)
            (by rw [hramp j (by omega)]; omega)
          rcases ramp_nbr_lt hrn hramp (j := j) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases hpair with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hb⟩ <;> omega
      have hrFin_eq : (⟨r, hrn⟩ : Fin n) = rFin := Fin.ext rfl
      rcases hcr_cases with hcr | ⟨hr2, hcr⟩ | hcr | hcr
      · right; right; left
        have hres := pathLap_unique_of_spec hn hr1 hrn hinv (evenSymSpec hr1) hramp (by
          change c ⟨r, hrn⟩ = evenSymSeq r r; rw [hrFin_eq, hcr]
          simp only [evenSymSeq, Nat.mod_eq_of_lt (by omega : r < 2 * r)]; split_ifs <;> omega)
        refine ⟨r, hr1, hrn, dvd_of_mod_two_mul ?_, funext hres.1⟩
        have hlast : evenSymSeq r (n - 1) = evenSymSeq r n := hres.2
        have := Nat.mod_lt n (by omega : 0 < 2 * r)
        have hm1 := pred_mod_of_mod_eq (m := n) (P := 2 * r) (by omega) (by omega) rfl
        simp only [evenSymSeq, hm1] at hlast; split_ifs at hlast <;> omega
      · right; right; right; left
        have hres := pathLap_unique_of_spec hn hr1 hrn hinv (oddSymSpec hr2) hramp (by
          change c ⟨r, hrn⟩ = oddSymSeq r r; rw [hrFin_eq, hcr]
          simp only [oddSymSeq, Nat.mod_eq_of_lt (by omega : r < 2 * r - 1)]; split_ifs <;> omega)
        refine ⟨r, hr2, Nat.dvd_iff_mod_eq_zero.mpr ?_, funext hres.1⟩
        have hlast : oddSymSeq r (n - 1) = oddSymSeq r n := hres.2
        have := Nat.mod_lt n (by omega : 0 < 2 * r - 1)
        have hm1 := pred_mod_of_mod_eq (m := n) (P := 2 * r - 1) (by omega) (by omega) rfl
        simp only [oddSymSeq, hm1] at hlast; split_ifs at hlast <;> omega
      · right; right; right; right; left
        have hres := pathLap_unique_of_spec hn hr1 hrn hinv (evenAntiSpec hr1) hramp (by
          change c ⟨r, hrn⟩ = evenAntiSeq r r; rw [hrFin_eq, hcr]
          simp only [evenAntiSeq, Nat.mod_eq_of_lt (by omega : r < 4 * r)]; split_ifs <;> omega)
        refine ⟨r, hr1, dvd_of_mod_two_mul ?_, funext hres.1⟩
        have hlast : evenAntiSeq r (n - 1) = evenAntiSeq r n := hres.2
        have := Nat.mod_lt n (by omega : 0 < 4 * r)
        have hm1 := pred_mod_of_mod_eq (m := n) (P := 4 * r) (by omega) (by omega) rfl
        simp only [evenAntiSeq, hm1] at hlast
        have hmod : n % (4 * r) = 0 ∨ n % (4 * r) = 2 * r := by split_ifs at hlast <;> omega
        simpa [show 2 * (2 * r) = 4 * r by omega] using hmod
      · right; right; right; right; right
        have hres := pathLap_unique_of_spec hn hr1 hrn hinv (oddAntiSpec hr1) hramp (by
          change c ⟨r, hrn⟩ = oddAntiSeq r r; rw [hrFin_eq, hcr]
          simp only [oddAntiSeq, Nat.mod_eq_of_lt (by omega : r < 4 * r + 2)]; split_ifs <;> omega)
        refine ⟨r, hr1, dvd_of_mod_two_mul ?_, funext hres.1⟩
        have hlast : oddAntiSeq r (n - 1) = oddAntiSeq r n := hres.2
        have := Nat.mod_lt n (by omega : 0 < 4 * r + 2)
        have hm1 := pred_mod_of_mod_eq (m := n) (P := 4 * r + 2) (by omega) (by omega) rfl
        simp only [oddAntiSeq, hm1] at hlast
        have hmod : n % (4 * r + 2) = 0 ∨ n % (4 * r + 2) = 2 * r + 1 := by
          split_ifs at hlast <;> omega
        simpa [show 2 * (2 * r + 1) = 4 * r + 2 by omega] using hmod

/-! ### Complete 20-subspace enumeration, singleton orbits, and fixed-point subspaces ($P_{100}$) -/

/-- The finite set of all $20$ Laplacian-invariant coloring vectors on the path graph $P_{100}$. -/
def path100InvList : Finset (Fin 100 → ℤ) :=
  { pathZeroCol, pathFullCol, pathEvenSymFold 100 1, pathEvenSymFold 100 2, pathEvenSymFold 100 4,
    pathEvenSymFold 100 5, pathEvenSymFold 100 10, pathEvenSymFold 100 20, pathEvenSymFold 100 25,
    pathEvenSymFold 100 50, pathOddSymFold 100 3, pathOddSymFold 100 13, pathEvenAntiFold 100 1,
    pathEvenAntiFold 100 2, pathEvenAntiFold 100 5, pathEvenAntiFold 100 10,
    pathEvenAntiFold 100 25, pathEvenAntiFold 100 50, pathOddAntiFold 100 2,
    pathOddAntiFold 100 12 }
theorem path100InvList_def : path100InvList =
    { pathZeroCol, pathFullCol, pathEvenSymFold 100 1, pathEvenSymFold 100 2, pathEvenSymFold 100 4,
      pathEvenSymFold 100 5, pathEvenSymFold 100 10, pathEvenSymFold 100 20, pathEvenSymFold 100 25,
      pathEvenSymFold 100 50, pathOddSymFold 100 3, pathOddSymFold 100 13, pathEvenAntiFold 100 1,
      pathEvenAntiFold 100 2, pathEvenAntiFold 100 5, pathEvenAntiFold 100 10,
      pathEvenAntiFold 100 25, pathEvenAntiFold 100 50, pathOddAntiFold 100 2,
      pathOddAntiFold 100 12 } := by rfl

theorem pathEvenSymFold_100_50_eq : pathEvenSymFold 100 50 = pathSymCol :=
  funext fun i ↦ by simp only [pathEvenSymFold_apply, pathSymCol_apply, Nat.mod_eq_of_lt i.isLt]
theorem pathEvenSymFold_100_2_eq : pathEvenSymFold 100 2 = pathAIS2 := funext fun i ↦ by
  simp only [pathEvenSymFold_apply, pathAIS2_apply]
  have := Nat.mod_lt i.val (by omega : 0 < 4); split_ifs <;> omega
theorem pathEvenAntiFold_100_50_eq : pathEvenAntiFold 100 50 = pathAntiSymCol := funext fun i ↦ by
  simp only [pathEvenAntiFold_apply, pathAntiSymCol_apply,
    Nat.mod_eq_of_lt (by omega : i.val < 200)]; split_ifs <;> omega
theorem pathEvenAntiFold_100_1_eq : pathEvenAntiFold 100 1 = pathAIS1 := funext fun i ↦ by
  simp only [pathEvenAntiFold_apply, pathAIS1_apply]
  have := Nat.mod_lt i.val (by omega : 0 < 4); split_ifs <;> omega
private def path100Sig (c : Fin 100 → ℤ) : List ℤ :=
  [c 0, c 1, c 2, c 3, c 4, c 5, c 10, c 12, c 13, c 20, c 25, c 50]

/-- All $20$ listed Laplacian-invariant coloring vectors of $P_{100}$ are pairwise distinct. -/
theorem card_path100InvList : path100InvList.card = 20 := by
  let L : List (Fin 100 → ℤ) :=
    [ pathZeroCol, pathFullCol, pathEvenSymFold 100 1, pathEvenSymFold 100 2, pathEvenSymFold 100 4,
      pathEvenSymFold 100 5, pathEvenSymFold 100 10, pathEvenSymFold 100 20, pathEvenSymFold 100 25,
      pathEvenSymFold 100 50, pathOddSymFold 100 3, pathOddSymFold 100 13, pathEvenAntiFold 100 1,
      pathEvenAntiFold 100 2, pathEvenAntiFold 100 5, pathEvenAntiFold 100 10,
      pathEvenAntiFold 100 25, pathEvenAntiFold 100 50, pathOddAntiFold 100 2,
      pathOddAntiFold 100 12 ]
  have hnodupSig : (L.map path100Sig).Nodup := by
    simp only [L, List.map_cons, List.map_nil, path100Sig, pathZeroCol_apply, pathFullCol_apply,
      pathEvenSymFold_apply, pathOddSymFold_apply, pathEvenAntiFold_apply, pathOddAntiFold_apply]
    decide
  rw [← show L.toFinset = path100InvList by ext c; simp [L, path100InvList],
    List.toFinset_card_of_nodup (List.Nodup.of_map path100Sig hnodupSig)]; rfl

/-- A vector $c \in \mathbb{Z}^{100}$ is a Laplacian-invariant coloring vector of $P_{100}$ if and
only if $c \in \text{path100InvList}$. -/
theorem path100_invariant_coloringVec_iff (c : Fin 100 → ℤ) :
    (IsColoringVec c ∧ IsMatrixInvariant ((SimpleGraph.pathGraph 100).lapMatrix ℝ)
      (colorPolydiagonalSubspace c)) ↔ c ∈ path100InvList := by
  constructor
  · rintro ⟨hc, hinv⟩
    rcases pathGraph_invariant_coloringVec_classification (by omega) hc hinv with
      rfl | rfl | ⟨r, hr1, hr100, hdvd, rfl⟩ | ⟨r, hr2, hdvd, rfl⟩ |
      ⟨r, hr1, hdvd, rfl⟩ | ⟨r, hr1, hdvd, rfl⟩
    · simp [path100InvList, pathZeroCol_def]
    · simp [path100InvList, pathFullCol_def]
    · have h : ∀ x : Fin 100, 1 ≤ x.val → x.val ∣ 100 →
          x.val = 1 ∨ x.val = 2 ∨ x.val = 4 ∨ x.val = 5 ∨
          x.val = 10 ∨ x.val = 20 ∨ x.val = 25 ∨ x.val = 50 := by decide
      rcases h ⟨r, hr100⟩ hr1 hdvd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [path100InvList]
    · have := Nat.le_of_dvd (by omega) hdvd
      have h : ∀ x : Fin 100, 2 ≤ x.val → (2 * x.val - 1) ∣ 100 → x.val = 3 ∨ x.val = 13 := by
        decide
      rcases h ⟨r, by omega⟩ hr2 hdvd with rfl | rfl <;> simp [path100InvList]
    · have := Nat.le_of_dvd (by omega) hdvd
      have h : ∀ x : Fin 100, 1 ≤ x.val → (2 * x.val) ∣ 100 →
          x.val = 1 ∨ x.val = 2 ∨ x.val = 5 ∨ x.val = 10 ∨ x.val = 25 ∨ x.val = 50 := by decide
      rcases h ⟨r, by omega⟩ hr1 hdvd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [path100InvList]
    · have := Nat.le_of_dvd (by omega) hdvd
      have h : ∀ x : Fin 100, 1 ≤ x.val → (2 * x.val + 1) ∣ 100 → x.val = 2 ∨ x.val = 12 := by
        decide
      rcases h ⟨r, by omega⟩ hr1 hdvd with rfl | rfl <;> simp [path100InvList]
  · intro hc
    simp only [path100InvList, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨isColoringVec_pathZeroCol, isMatrixInvariant_lapMatrix_pathZeroCol⟩
    · exact ⟨isColoringVec_pathFullCol, isMatrixInvariant_lapMatrix_pathFullCol⟩
    all_goals first
      | exact ⟨isColoringVec_pathEvenSymFold (by omega) (by omega),
          isMatrixInvariant_lapMatrix_pathEvenSymFold (by omega) (by omega) (by decide)⟩
      | exact ⟨isColoringVec_pathOddSymFold (by omega) (by omega),
          isMatrixInvariant_lapMatrix_pathOddSymFold (by omega) (by omega) (by decide)⟩
      | exact ⟨isColoringVec_pathEvenAntiFold (by omega) (by omega),
          isMatrixInvariant_lapMatrix_pathEvenAntiFold (by omega) (by omega) (by decide)⟩
      | exact ⟨isColoringVec_pathOddAntiFold (by omega) (by omega),
          isMatrixInvariant_lapMatrix_pathOddAntiFold (by omega) (by omega) (by decide)⟩

/-- There are exactly $20$ Laplacian-invariant polydiagonal subspaces of $P_{100}$. -/
theorem natCard_path100_invariant_polydiagonal :
    Nat.card {V : Submodule ℝ (Fin 100 → ℝ) // IsPolydiagonalSubspace V ∧
      IsMatrixInvariant ((SimpleGraph.pathGraph 100).lapMatrix ℝ) V} = 20 := by
  let e : path100InvList ≃ {V : Submodule ℝ (Fin 100 → ℝ) // IsPolydiagonalSubspace V ∧
      IsMatrixInvariant ((SimpleGraph.pathGraph 100).lapMatrix ℝ) V} :=
    Equiv.ofBijective
      (fun c ↦ ⟨colorPolydiagonalSubspace c.1, (isPolydiagonalSubspace_iff _).mpr
        ⟨taggedPartitionOfVec c.1, (polydiagonalSubspace_taggedPartitionOfVec c.1).symm⟩,
        ((path100_invariant_coloringVec_iff c.1).mpr c.2).2⟩)
      ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq ↦ Subtype.ext
        (congrArg (fun x : {c : Fin 100 → ℤ // IsColoringVec c} ↦ x.1)
          ((coloringVecEquivPolydiagonalSubspace 100).injective (Subtype.ext (by
            simpa only [coloringVecEquivPolydiagonalSubspace_apply_val] using
              congrArg Subtype.val heq)) :
            (⟨c₁, ((path100_invariant_coloringVec_iff c₁).mpr hc₁).1⟩ :
              {c : Fin 100 → ℤ // IsColoringVec c}) =
            ⟨c₂, ((path100_invariant_coloringVec_iff c₂).mpr hc₂).1⟩)),
      fun ⟨V, hpoly, hinv⟩ ↦ by
        let c := (coloringVecEquivPolydiagonalSubspace 100).symm ⟨V, hpoly⟩
        have hVc : colorPolydiagonalSubspace c.1 = V := by
          simpa only [coloringVecEquivPolydiagonalSubspace_apply_val] using congrArg Subtype.val
            ((coloringVecEquivPolydiagonalSubspace 100).apply_symm_apply ⟨V, hpoly⟩)
        exact ⟨⟨c.1, (path100_invariant_coloringVec_iff c.1).mp ⟨c.2, hVc.symm ▸ hinv⟩⟩,
          Subtype.ext hVc⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_path100InvList]
private theorem colorPolydiagonalSubspace_rev_eq_of_iff {n : ℕ} (c : Fin n → ℤ)
    (h1 : ∀ i j : Fin n, c i.rev = c j.rev ↔ c i = c j)
    (h2 : ∀ i j : Fin n, c i.rev = -c j.rev ↔ c i = -c j) :
    colorPolydiagonalSubspace (fun i ↦ c i.rev) = colorPolydiagonalSubspace c := by
  ext x; simp only [mem_colorPolydiagonalSubspace_iff]
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨fun i j h ↦ ha i j ((h1 i j).mpr h), fun i j h ↦ hb i j ((h2 i j).mpr h)⟩,
    fun ⟨ha, hb⟩ ↦ ⟨fun i j h ↦ ha i j ((h1 i j).mp h), fun i j h ↦ hb i j ((h2 i j).mp h)⟩⟩
private theorem colorPolydiagonalSubspace_rev_eq_of_eq_or_neg {n : ℕ} (c : Fin n → ℤ)
    (h : (∀ i : Fin n, c i.rev = c i) ∨ (∀ i : Fin n, c i.rev = -c i)) :
    colorPolydiagonalSubspace (fun i ↦ c i.rev) = colorPolydiagonalSubspace c :=
  colorPolydiagonalSubspace_rev_eq_of_iff c
    (fun i j ↦ by rcases h with h' | h' <;> simp [h'])
    (fun i j ↦ by rcases h with h' | h' <;> [simp [h']; (simp [h']; omega)])
private theorem colorPolydiagonalSubspace_rev_eq_of_pos_reflect {n : ℕ} (c : Fin n → ℤ) (K : ℤ)
    (hpos : ∀ i : Fin n, 0 < c i) (hrefl : ∀ i : Fin n, c i.rev = K - c i) :
    colorPolydiagonalSubspace (fun i ↦ c i.rev) = colorPolydiagonalSubspace c :=
  colorPolydiagonalSubspace_rev_eq_of_iff c (fun i j ↦ by rw [hrefl i, hrefl j]; omega)
    (fun i j ↦ by have := hpos i; have := hpos j; have := hpos i.rev; have := hpos j.rev; omega)
private theorem rev100_mod {P k : ℕ} (hP : 0 < P) (h : 100 % P = k) (i : Fin 100) :
    i.rev.val % P = if i.val % P < k then k - 1 - i.val % P else P + k - 1 - i.val % P := by
  simp only [Fin.val_rev, show 100 - (i.val + 1) = 100 - 1 - i.val by omega]
  exact rev_mod_eq hP i.isLt h

/-- Every Laplacian-invariant polydiagonal subspace of $P_{100}$ lies in a singleton
$\Gamma$-orbit. -/
theorem path100_invariant_singleton_orbit {V : Submodule ℝ (Fin 100 → ℝ)}
    (hpoly : IsPolydiagonalSubspace V)
    (hinv : IsMatrixInvariant ((SimpleGraph.pathGraph 100).lapMatrix ℝ) V)
    (g : SignedAut (SimpleGraph.pathGraph 100)) : signedAutSubmodule g V = V := by
  let c := (coloringVecEquivPolydiagonalSubspace 100).symm ⟨V, hpoly⟩
  have hVc : colorPolydiagonalSubspace c.1 = V := by
    simpa only [coloringVecEquivPolydiagonalSubspace_apply_val] using
      congrArg Subtype.val ((coloringVecEquivPolydiagonalSubspace 100).apply_symm_apply ⟨V, hpoly⟩)
  rw [← hVc, signedAutSubmodule_colorPolydiagonalSubspace]
  rcases pathGraph_aut_eq_one_or_rev (by omega) g.1 with hφ | hφ
  · simp [hφ]
  · simp only [hφ, TauCeti.pathGraphRevIso_apply]
    rcases pathGraph_invariant_coloringVec_classification (by omega) c.2 (hVc.symm ▸ hinv) with
      heq | heq | ⟨r, hr1, _, hdvd, heq⟩ | ⟨r, hr2, hdvd, heq⟩ |
      ⟨r, hr1, hdvd, heq⟩ | ⟨r, hr1, hdvd, heq⟩
    · rw [heq]
    · rw [heq]; exact colorPolydiagonalSubspace_rev_eq_of_pos_reflect
        (fun i : Fin 100 ↦ (i.val : ℤ) + 1) 101 (fun _ ↦ by omega)
        (fun i ↦ by simp only [Fin.val_rev]; omega)
    · rw [heq]; rcases mod_two_mul_of_dvd (by omega) hdvd with hm | hm
      · refine colorPolydiagonalSubspace_rev_eq_of_eq_or_neg _ (Or.inl fun i ↦ ?_)
        simp only [pathEvenSymFold_apply, rev100_mod (by omega) hm]
        have := Nat.mod_lt i.val (by omega : 0 < 2 * r); split_ifs <;> omega
      · refine colorPolydiagonalSubspace_rev_eq_of_pos_reflect _ ((r : ℤ) + 1)
          (fun i ↦ by simp only [pathEvenSymFold_apply]
                      have := Nat.mod_lt i.val (by omega : 0 < 2 * r); split_ifs <;> omega)
          (fun i ↦ by simp only [pathEvenSymFold_apply, rev100_mod (by omega) hm]
                      have := Nat.mod_lt i.val (by omega : 0 < 2 * r); split_ifs <;> omega)
    · rw [heq]; refine colorPolydiagonalSubspace_rev_eq_of_eq_or_neg _ (Or.inl fun i ↦ ?_)
      simp only [pathOddSymFold_apply, rev100_mod (by omega) (Nat.mod_eq_zero_of_dvd hdvd)]
      have := Nat.mod_lt i.val (by omega : 0 < 2 * r - 1); split_ifs <;> omega
    · rw [heq]
      have hm0 : 100 % (4 * r) = 0 ∨ 100 % (4 * r) = 2 * r := by
        simpa [show 2 * (2 * r) = 4 * r by omega] using
          mod_two_mul_of_dvd (by omega : 0 < 2 * r) hdvd
      refine colorPolydiagonalSubspace_rev_eq_of_eq_or_neg _ ?_
      rcases hm0 with hm | hm <;> [left; right] <;>
        (intro i; simp only [pathEvenAntiFold_apply, rev100_mod (by omega) hm]
         have := Nat.mod_lt i.val (by omega : 0 < 4 * r); split_ifs <;> omega)
    · rw [heq]
      have hm0 : 100 % (4 * r + 2) = 0 ∨ 100 % (4 * r + 2) = 2 * r + 1 := by
        simpa [show 2 * (2 * r + 1) = 4 * r + 2 by omega] using
          mod_two_mul_of_dvd (by omega : 0 < 2 * r + 1) hdvd
      refine colorPolydiagonalSubspace_rev_eq_of_eq_or_neg _ ?_
      rcases hm0 with hm | hm <;> [left; right] <;>
        (intro i; simp only [pathOddAntiFold_apply, rev100_mod (by omega) hm]
         have := Nat.mod_lt i.val (by omega : 0 < 4 * r + 2); split_ifs <;> omega)
private theorem signedAut_path100_cases (g : SignedAut (SimpleGraph.pathGraph 100)) :
    g = 1 ∨ g = (1, (-1 : ℤˣ)) ∨ g = (TauCeti.pathGraphRevIso 100, (1 : ℤˣ)) ∨
      g = (TauCeti.pathGraphRevIso 100, (-1 : ℤˣ)) := by
  rcases pathGraph_aut_eq_one_or_rev (by omega) g.1 with hφ | hφ <;>
    rcases Int.units_eq_one_or g.2 with hσ | hσ
  · exact Or.inl (Prod.ext hφ hσ)
  · exact Or.inr (Or.inl (Prod.ext hφ hσ))
  · exact Or.inr (Or.inr (Or.inl (Prod.ext hφ hσ)))
  · exact Or.inr (Or.inr (Or.inr (Prod.ext hφ hσ)))
private theorem pStab_path100_eq_of_iff {V W : Submodule ℝ (Fin 100 → ℝ)}
    (h1 : ((1 : SimpleGraph.pathGraph 100 ≃g SimpleGraph.pathGraph 100), (-1 : ℤˣ)) ∈
        pStab (SimpleGraph.pathGraph 100) V ↔
      ((1 : SimpleGraph.pathGraph 100 ≃g SimpleGraph.pathGraph 100), (-1 : ℤˣ)) ∈
        pStab (SimpleGraph.pathGraph 100) W)
    (h2 : (TauCeti.pathGraphRevIso 100, (1 : ℤˣ)) ∈ pStab (SimpleGraph.pathGraph 100) V ↔
      (TauCeti.pathGraphRevIso 100, (1 : ℤˣ)) ∈ pStab (SimpleGraph.pathGraph 100) W)
    (h3 : (TauCeti.pathGraphRevIso 100, (-1 : ℤˣ)) ∈ pStab (SimpleGraph.pathGraph 100) V ↔
      (TauCeti.pathGraphRevIso 100, (-1 : ℤˣ)) ∈ pStab (SimpleGraph.pathGraph 100) W) :
    pStab (SimpleGraph.pathGraph 100) V = pStab (SimpleGraph.pathGraph 100) W := by
  ext g; rcases signedAut_path100_cases g with rfl | rfl | rfl | rfl
  · simp [mem_pStab_iff, signedAutAct_one]
  · exact h1
  · exact h2
  · exact h3
private theorem path100_neg_not_mem_pStab {c : Fin 100 → ℤ} (hc0 : c 0 = 1) :
    ((1 : SimpleGraph.pathGraph 100 ≃g SimpleGraph.pathGraph 100), (-1 : ℤˣ)) ∉
      pStab (SimpleGraph.pathGraph 100) (colorPolydiagonalSubspace c) := fun h ↦ by
  have hb := congrFun ((mem_pStab_iff _ _ _).mp h _
    (basisVec_mem_colorPolydiagonalSubspace c (k := 1) (by norm_num))) 0
  simp [signedAutAct_apply, basisVec_apply, signedDelta_def, hc0] at hb; norm_num at hb

/-- A subspace $V \le \mathbb{R}^{100}$ is a fixed-point subspace of $\Gamma(P_{100})$ if and only
if it is one of the four subspaces `pathZeroCol`, `pathAntiSymCol`, `pathSymCol`, `pathFullCol`. -/
theorem path100_fixed_point_iff (V : Submodule ℝ (Fin 100 → ℝ)) :
    fixSubspace (SimpleGraph.pathGraph 100) (pStab (SimpleGraph.pathGraph 100) V) = V ↔
      V = colorPolydiagonalSubspace pathZeroCol ∨ V = colorPolydiagonalSubspace pathAntiSymCol ∨
      V = colorPolydiagonalSubspace pathSymCol ∨ V = colorPolydiagonalSubspace pathFullCol := by
  constructor
  · intro hfix
    let gNeg : SignedAut (SimpleGraph.pathGraph 100) := (1, (-1 : ℤˣ))
    let gRevP : SignedAut (SimpleGraph.pathGraph 100) := (TauCeti.pathGraphRevIso 100, (1 : ℤˣ))
    let gRevN : SignedAut (SimpleGraph.pathGraph 100) := (TauCeti.pathGraphRevIso 100, (-1 : ℤˣ))
    have hmul : gRevP * gRevN = gNeg := Prod.ext (pathGraphRevIso_mul_self 100) rfl
    by_cases hNeg : gNeg ∈ pStab (SimpleGraph.pathGraph 100) V
    · left; rw [← hfix]; ext x
      simp only [mem_fixSubspace_iff, mem_colorPolydiagonalSubspace_iff, pathZeroCol_apply]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx2⟩ g _ ↦ by
        have hx0 : ∀ k, x k = 0 := fun k ↦ by have := hx2 k k rfl; linarith
        ext i; simp [signedAutAct_apply, hx0]⟩
      have hx0 : ∀ i : Fin 100, x i = 0 := fun i ↦ by
        have h := congrFun (hx gNeg hNeg) i
        simp only [gNeg, signedAutAct_apply, Units.val_neg, Units.val_one, Int.cast_neg,
          Int.cast_one, RelIso.coe_one, id_eq, neg_one_mul] at h; linarith
      exact ⟨fun i j _ ↦ by rw [hx0 i, hx0 j], fun i j _ ↦ by rw [hx0 i, hx0 j, neg_zero]⟩
    · by_cases hRevP : gRevP ∈ pStab (SimpleGraph.pathGraph 100) V
      · have hRevN : gRevN ∉ pStab (SimpleGraph.pathGraph 100) V :=
          fun h ↦ hNeg (hmul ▸ pStab_mul_mem hRevP h)
        have hSymP : gRevP ∈ pStab (SimpleGraph.pathGraph 100)
            (colorPolydiagonalSubspace pathSymCol) := by
          rw [mem_pStab_iff]; intro y hy; ext i
          simp only [gRevP, signedAutAct_apply, Units.val_one, Int.cast_one, one_mul,
            TauCeti.pathGraphRevIso_apply]
          exact ((mem_colorPolydiagonalSubspace_iff _ _).mp hy).1 i.rev i
            (by simp only [pathSymCol_apply, Fin.val_rev]; split_ifs <;> omega)
        have hSymN : gNeg ∉ pStab (SimpleGraph.pathGraph 100)
            (colorPolydiagonalSubspace pathSymCol) := path100_neg_not_mem_pStab (by simp)
        have hSymRN : gRevN ∉ pStab (SimpleGraph.pathGraph 100)
            (colorPolydiagonalSubspace pathSymCol) := fun h ↦ hSymN (hmul ▸ pStab_mul_mem hSymP h)
        right; right; left
        rw [← hfix, pStab_path100_eq_of_iff (iff_of_false hNeg hSymN) (iff_of_true hRevP hSymP)
          (iff_of_false hRevN hSymRN), fixSubspace_pStab_pathSymCol]
      · by_cases hRevN : gRevN ∈ pStab (SimpleGraph.pathGraph 100) V
        · have hAsymRN : gRevN ∈ pStab (SimpleGraph.pathGraph 100)
              (colorPolydiagonalSubspace pathAntiSymCol) := by
            rw [mem_pStab_iff]; intro y hy; ext i
            simp only [gRevN, signedAutAct_apply, Units.val_neg, Units.val_one, Int.cast_neg,
              Int.cast_one, TauCeti.pathGraphRevIso_apply, neg_one_mul]
            have := ((mem_colorPolydiagonalSubspace_iff _ _).mp hy).2 i.rev i
              (by simp only [pathAntiSymCol_apply, Fin.val_rev]; split_ifs <;> omega)
            linarith
          have hAsymN : gNeg ∉ pStab (SimpleGraph.pathGraph 100)
              (colorPolydiagonalSubspace pathAntiSymCol) := path100_neg_not_mem_pStab (by simp)
          have hAsymP : gRevP ∉ pStab (SimpleGraph.pathGraph 100)
              (colorPolydiagonalSubspace pathAntiSymCol) :=
            fun h ↦ hAsymN (hmul ▸ pStab_mul_mem h hAsymRN)
          right; left
          rw [← hfix, pStab_path100_eq_of_iff (iff_of_false hNeg hAsymN)
            (iff_of_false hRevP hAsymP) (iff_of_true hRevN hAsymRN),
            fixSubspace_pStab_pathAntiSymCol]
        · right; right; right
          rw [← hfix, colorPolydiagonalSubspace_pathFullCol_eq_top, eq_top_iff]
          intro x _; rw [mem_fixSubspace_iff]; intro g hg
          rcases signedAut_path100_cases g with rfl | rfl | rfl | rfl
          · exact signedAutAct_one _ x
          · exact False.elim (hNeg hg)
          · exact False.elim (hRevP hg)
          · exact False.elim (hRevN hg)
  · rintro (rfl | rfl | rfl | rfl)
    · exact fixSubspace_pStab_pathZeroCol
    · exact fixSubspace_pStab_pathAntiSymCol
    · exact fixSubspace_pStab_pathSymCol
    · exact fixSubspace_pStab_pathFullCol

/-! ### Part B: The Petersen graph as the Kneser graph $K(5, 2)$ (Example 7.1) -/

/-- Lexicographic map from `Fin 10` to the $10$ two-element subsets of `Fin 5`. -/
def petersenPair : Fin 10 → Finset (Fin 5) :=
  ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]
theorem petersenPair_def : petersenPair =
    ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}] := by rfl
@[simp] theorem petersenPair_card (u : Fin 10) : (petersenPair u).card = 2 := by
  fin_cases u <;> decide
theorem petersenPair_injective : Function.Injective petersenPair := by decide

/-- The Petersen graph realized as the Kneser graph $K(5, 2)$ on `Fin 10`. -/
def petersenGraph : SimpleGraph (Fin 10) where
  Adj u v := Disjoint (petersenPair u) (petersenPair v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    have hcard := petersenPair_card v; rw [Disjoint.eq_bot_of_self h] at hcard; norm_num at hcard⟩
@[simp] theorem petersenGraph_adj_iff (u v : Fin 10) :
    petersenGraph.Adj u v ↔ Disjoint (petersenPair u) (petersenPair v) := Iff.rfl
instance instDecidableRelPetersenGraphAdj : DecidableRel petersenGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (Disjoint (petersenPair u) (petersenPair v)))

/-- The Petersen graph is $3$-regular. -/
theorem petersenGraph_neighborFinset_card (v : Fin 10) :
    (petersenGraph.neighborFinset v).card = 3 := by fin_cases v <;> decide

/-- The Petersen graph has $15$ edges. -/
theorem petersenGraph_edgeFinset_card : petersenGraph.edgeFinset.card = 15 := by
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges petersenGraph
  have hsum : ∑ v : Fin 10, petersenGraph.degree v = 30 := by
    simp only [SimpleGraph.degree, petersenGraph_neighborFinset_card, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega
private theorem petersenPair_surjective (S : Finset (Fin 5)) (hS : S.card = 2) :
    ∃ u : Fin 10, petersenPair u = S := by revert S hS; decide
private noncomputable def petersenPairEquiv : Fin 10 ≃ {S : Finset (Fin 5) // S.card = 2} :=
  Equiv.ofBijective (fun u ↦ ⟨petersenPair u, petersenPair_card u⟩)
    ⟨fun _ _ h ↦ petersenPair_injective (congrArg Subtype.val h),
      fun ⟨S, hS⟩ ↦ by obtain ⟨u, hu⟩ := petersenPair_surjective S hS; exact ⟨u, Subtype.ext hu⟩⟩
private noncomputable def petersenAutFun (σ : Equiv.Perm (Fin 5)) (u : Fin 10) : Fin 10 :=
  petersenPairEquiv.symm ⟨(petersenPair u).map σ.toEmbedding, by simp⟩
private theorem petersenPair_petersenAutFun (σ : Equiv.Perm (Fin 5)) (u : Fin 10) :
    petersenPair (petersenAutFun σ u) = (petersenPair u).map σ.toEmbedding :=
  congrArg Subtype.val (petersenPairEquiv.apply_symm_apply _)

/-- Canonical group homomorphism $S_5 \to \mathrm{Aut}(\mathrm{Petersen})$. -/
noncomputable def petersenAutHom :
    Equiv.Perm (Fin 5) →* (petersenGraph ≃g petersenGraph) where
  toFun σ :=
    { toFun := petersenAutFun σ
      invFun := petersenAutFun σ.symm
      left_inv := fun u ↦ petersenPair_injective (by
        rw [petersenPair_petersenAutFun, petersenPair_petersenAutFun, Finset.map_map]; ext a; simp)
      right_inv := fun u ↦ petersenPair_injective (by
        rw [petersenPair_petersenAutFun, petersenPair_petersenAutFun, Finset.map_map]; ext a; simp)
      map_rel_iff' := fun {u v} ↦ by
        change Disjoint (petersenPair (petersenAutFun σ u)) (petersenPair (petersenAutFun σ v)) ↔ _
        rw [petersenPair_petersenAutFun, petersenPair_petersenAutFun, Finset.disjoint_map]; rfl }
  map_one' := RelIso.ext fun u ↦ petersenPair_injective (by
    change petersenPair (petersenAutFun 1 u) = petersenPair u
    rw [petersenPair_petersenAutFun]; ext a
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq, exists_eq_right])
  map_mul' σ₁ σ₂ := RelIso.ext fun u ↦ petersenPair_injective (by
    change petersenPair (petersenAutFun (σ₁ * σ₂) u) =
      petersenPair (petersenAutFun σ₁ (petersenAutFun σ₂ u))
    rw [petersenPair_petersenAutFun, petersenPair_petersenAutFun, petersenPair_petersenAutFun,
      Finset.map_map]; ext a
    simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.Perm.mul_apply])

theorem petersenPair_petersenAutHom (σ : Equiv.Perm (Fin 5)) (u : Fin 10) :
    petersenPair (petersenAutHom σ u) = (petersenPair u).map σ.toEmbedding :=
  petersenPair_petersenAutFun σ u
private def petersenStar (a : Fin 5) : Finset (Fin 10) :=
  Finset.univ.filter fun u ↦ a ∈ petersenPair u
private theorem petersenStar_card (a : Fin 5) : (petersenStar a).card = 4 := by
  fin_cases a <;> decide
private theorem petersenStar_injective : Function.Injective petersenStar := by decide
private theorem eq_pair_of_mem_of_card_two {S : Finset (Fin 5)} {x y : Fin 5}
    (hS : S.card = 2) (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) : S = {x, y} :=
  (Finset.eq_of_subset_of_card_le (fun _ ht ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption) (by rw [hS, Finset.card_pair hxy])).symm
private theorem petersen_indep_card_four_eq_star {I : Finset (Fin 10)} (hcard : I.card = 4)
    (hindep : ∀ u ∈ I, ∀ v ∈ I, ¬petersenGraph.Adj u v) : ∃ a : Fin 5, I = petersenStar a := by
  obtain ⟨u, huI⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  obtain ⟨a, b, hab, huEq⟩ := Finset.card_eq_two.mp (petersenPair_card u)
  have hstar : ∀ x, (∀ v ∈ I, x ∈ petersenPair v) → ∃ c, I = petersenStar c := fun x hx ↦
    ⟨x, Finset.eq_of_subset_of_card_le
      (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hx v hv⟩)
      (by rw [hcard, petersenStar_card])⟩
  by_cases ha : ∀ v ∈ I, a ∈ petersenPair v
  · exact hstar a ha
  · by_cases hb : ∀ v ∈ I, b ∈ petersenPair v
    · exact hstar b hb
    · exfalso; push Not at ha hb; obtain ⟨v, hvI, hva⟩ := ha; obtain ⟨w, hwI, hwb⟩ := hb
      have hvb : b ∈ petersenPair v := by
        obtain ⟨x, hxu, hxv⟩ := Finset.not_disjoint_iff.mp (hindep u huI v hvI)
        rw [huEq, Finset.mem_insert, Finset.mem_singleton] at hxu
        rcases hxu with rfl | rfl <;> [exact False.elim (hva hxv); exact hxv]
      have hwa : a ∈ petersenPair w := by
        obtain ⟨x, hxu, hxw⟩ := Finset.not_disjoint_iff.mp (hindep u huI w hwI)
        rw [huEq, Finset.mem_insert, Finset.mem_singleton] at hxu
        rcases hxu with rfl | rfl <;> [exact hxw; exact False.elim (hwb hxw)]
      obtain ⟨c, hcv, hcw⟩ := Finset.not_disjoint_iff.mp (hindep v hvI w hwI)
      have hca : c ≠ a := fun h ↦ hva (h ▸ hcv); have hcb : c ≠ b := fun h ↦ hwb (h ▸ hcw)
      have hvEq := eq_pair_of_mem_of_card_two (petersenPair_card v) hcb.symm hvb hcv
      have hwEq := eq_pair_of_mem_of_card_two (petersenPair_card w) hca.symm hwa hcw
      have hsub : I ⊆ {u, v, w} := fun z hzI ↦ by
        obtain ⟨x₁, hx₁, hx₁z⟩ := Finset.not_disjoint_iff.mp (hindep u huI z hzI)
        obtain ⟨x₂, hx₂, hx₂z⟩ := Finset.not_disjoint_iff.mp (hindep v hvI z hzI)
        obtain ⟨x₃, hx₃, hx₃z⟩ := Finset.not_disjoint_iff.mp (hindep w hwI z hzI)
        rw [huEq, Finset.mem_insert, Finset.mem_singleton] at hx₁
        rw [hvEq, Finset.mem_insert, Finset.mem_singleton] at hx₂
        rw [hwEq, Finset.mem_insert, Finset.mem_singleton] at hx₃
        have hz := petersenPair_card z
        have hp : petersenPair z = {a, b} ∨ petersenPair z = {b, c} ∨ petersenPair z = {a, c} := by
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> rcases hx₃ with rfl | rfl
          all_goals first
            | exact Or.inl (eq_pair_of_mem_of_card_two hz hab hx₁z hx₂z)
            | exact Or.inl (eq_pair_of_mem_of_card_two hz hab hx₃z hx₁z)
            | exact Or.inr (Or.inl (eq_pair_of_mem_of_card_two hz hcb.symm hx₁z hx₃z))
            | exact Or.inr (Or.inr (eq_pair_of_mem_of_card_two hz hca.symm hx₁z hx₂z))
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hp with h | h | h
        · exact Or.inl (petersenPair_injective (h.trans huEq.symm))
        · exact Or.inr (Or.inl (petersenPair_injective (h.trans hvEq.symm)))
        · exact Or.inr (Or.inr (petersenPair_injective (h.trans hwEq.symm)))
      have hle := Finset.card_le_card hsub
      have h3 : ({u, v, w} : Finset (Fin 10)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
      omega

/-- The homomorphism `petersenAutHom : S_5 →* Aut(Petersen)` is bijective. -/
theorem petersenAutHom_bijective : Function.Bijective petersenAutHom := by
  constructor
  · intro σ₁ σ₂ heq; refine Equiv.ext fun a ↦ ?_
    have hpair : ∀ u : Fin 10, (petersenPair u).map σ₁.toEmbedding =
        (petersenPair u).map σ₂.toEmbedding := fun u ↦ by
      rw [← petersenPair_petersenAutHom σ₁ u, ← petersenPair_petersenAutHom σ₂ u, heq]
    let b : Fin 5 := ⟨(a.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
    let c : Fin 5 := ⟨(a.val + 2) % 5, Nat.mod_lt _ (by omega)⟩
    have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega
    have hac : a ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [c] at this; omega
    have hbc : b ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [b, c] at this; omega
    obtain ⟨u, hu⟩ := petersenPair_surjective {a, b} (Finset.card_pair hab)
    obtain ⟨v, hv⟩ := petersenPair_surjective {a, c} (Finset.card_pair hac)
    have hm1 : σ₁ a ∈ ({a, b} : Finset (Fin 5)).map σ₂.toEmbedding := by
      rw [← hu, ← hpair u, hu]; exact Finset.mem_map.mpr ⟨a, by simp, rfl⟩
    have hm2 : σ₁ a ∈ ({a, c} : Finset (Fin 5)).map σ₂.toEmbedding := by
      rw [← hv, ← hpair v, hv]; exact Finset.mem_map.mpr ⟨a, by simp, rfl⟩
    simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding]
      at hm1 hm2
    obtain ⟨x, hx, hxe⟩ := hm1; obtain ⟨y, hy, hye⟩ := hm2
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxe.symm
    · exact hxe.symm
    · exact hye.symm
    · exact False.elim (hbc (σ₂.injective (hxe.trans hye.symm)))
  · intro φ
    have hstar_img : ∀ a : Fin 5, ∃ b : Fin 5,
        (petersenStar a).map φ.toEquiv.toEmbedding = petersenStar b := fun a ↦
      petersen_indep_card_four_eq_star (by rw [Finset.card_map, petersenStar_card])
        fun u hu v hv hadj ↦ by
          obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
          exact Finset.disjoint_left.mp (φ.map_adj_iff.mp hadj)
            (Finset.mem_filter.mp hu').2 (Finset.mem_filter.mp hv').2
    choose f hf using hstar_img
    have hfinj : Function.Injective f := fun a₁ a₂ heq ↦ by
      apply petersenStar_injective; ext u
      have hiff : φ u ∈ (petersenStar a₁).map φ.toEquiv.toEmbedding ↔
          φ u ∈ (petersenStar a₂).map φ.toEquiv.toEmbedding := by rw [hf a₁, hf a₂, heq]
      simpa only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
        EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using hiff
    let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨σ, RelIso.ext fun u ↦ petersenPair_injective ?_⟩
    rw [petersenPair_petersenAutHom]; ext b; rw [Finset.mem_map]
    refine ⟨fun ⟨a, ha, hfa⟩ ↦ ?_, fun hb ↦ ⟨σ.symm b, ?_, by simp⟩⟩
    · subst hfa; have hmem : φ u ∈ (petersenStar a).map φ.toEquiv.toEmbedding :=
        Finset.mem_map.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      rw [hf a] at hmem; exact (Finset.mem_filter.mp hmem).2
    · have hmem : φ u ∈ petersenStar (f (σ.symm b)) := by
        rw [show f (σ.symm b) = b from σ.apply_symm_apply b]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      rw [← hf (σ.symm b), Finset.mem_map] at hmem
      obtain ⟨v, hv, hvu⟩ := hmem; rw [φ.injective hvu] at hv; exact (Finset.mem_filter.mp hv).2

/-- Group isomorphism $\mathrm{Aut}(\mathrm{Petersen}) \cong S_5$. -/
noncomputable def petersenAutEquiv : Equiv.Perm (Fin 5) ≃* (petersenGraph ≃g petersenGraph) :=
  MulEquiv.ofBijective petersenAutHom petersenAutHom_bijective

/-- The automorphism group of the Petersen graph has order $120$. -/
theorem natCard_petersenGraph_aut : Nat.card (petersenGraph ≃g petersenGraph) = 120 := by
  rw [← Nat.card_congr petersenAutEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]; decide

/-- The signed automorphism group $\Gamma(\mathrm{Petersen})$ has order $240$. -/
theorem natCard_signedAut_petersenGraph : Nat.card (SignedAut petersenGraph) = 240 := by
  rw [Nat.card_prod, natCard_petersenGraph_aut,
    show Nat.card ℤˣ = 2 by rw [Nat.card_eq_fintype_card]; decide]

/-! ### Explicit invariant polydiagonal subspaces and AIS of the Petersen graph -/

/-- Constant synchrony coloring vector $(1, \ldots, 1)$ for the Petersen graph. -/
def petersenConstCol : Fin 10 → ℤ := fun _ ↦ 1
theorem petersenConstCol_def : petersenConstCol = fun _ ↦ 1 := by rfl
@[simp] theorem petersenConstCol_apply (i : Fin 10) : petersenConstCol i = 1 := by rfl

/-- Full-space synchrony coloring vector $(1, \ldots, 10)$ for the Petersen graph. -/
def petersenFullCol : Fin 10 → ℤ := fun i ↦ (i.val : ℤ) + 1
theorem petersenFullCol_def : petersenFullCol = fun i ↦ (i.val : ℤ) + 1 := by rfl
@[simp] theorem petersenFullCol_apply (i : Fin 10) : petersenFullCol i = (i.val : ℤ) + 1 := by rfl

/-- Nontrivial $3$-color distance-partition synchrony coloring vector for the Petersen graph. -/
def petersenEquitableCol : Fin 10 → ℤ := ![1, 2, 2, 2, 2, 2, 2, 3, 3, 3]
theorem petersenEquitableCol_def :
    petersenEquitableCol = ![1, 2, 2, 2, 2, 2, 2, 3, 3, 3] := by rfl

/-- Zero anti-synchrony fixed-point coloring vector $(0, \ldots, 0)$ for the Petersen graph. -/
def petersenZeroCol : Fin 10 → ℤ := fun _ ↦ 0
theorem petersenZeroCol_def : petersenZeroCol = fun _ ↦ 0 := by rfl
@[simp] theorem petersenZeroCol_apply (i : Fin 10) : petersenZeroCol i = 0 := by rfl

/-- Explicit $1$-dimensional anomalous invariant subspace (AIS) coloring vector
$(0, 0, 1, -1, -1, 0, 1, 0, 1, -1)$ of the Petersen graph adjacency matrix. -/
def petersenAISCol : Fin 10 → ℤ := ![0, 0, 1, -1, -1, 0, 1, 0, 1, -1]
theorem petersenAISCol_def : petersenAISCol = ![0, 0, 1, -1, -1, 0, 1, 0, 1, -1] := by rfl

theorem isSynchronyColoringVec_petersenConstCol : IsSynchronyColoringVec petersenConstCol :=
  (isSynchronyColoringVec_iff_all_pos
    (by rw [isColoringVec_iff_isColoringVecAlt, isColoringVecAlt_iff]; decide)).mpr (by simp)
theorem isSynchronyColoringVec_petersenFullCol : IsSynchronyColoringVec petersenFullCol :=
  (isSynchronyColoringVec_iff_all_pos
    (by rw [isColoringVec_iff_isColoringVecAlt, isColoringVecAlt_iff]; decide)).mpr (by simp)
theorem isSynchronyColoringVec_petersenEquitableCol :
    IsSynchronyColoringVec petersenEquitableCol :=
  (isSynchronyColoringVec_iff_all_pos
    (by rw [isColoringVec_iff_isColoringVecAlt, isColoringVecAlt_iff]; decide)).mpr
    (fun i ↦ by fin_cases i <;> decide)
theorem isColoringVec_petersenZeroCol : IsColoringVec petersenZeroCol := by
  rw [isColoringVec_iff_isColoringVecAlt, isColoringVecAlt_iff]; decide
theorem isColoringVec_petersenAISCol : IsColoringVec petersenAISCol := by
  rw [isColoringVec_iff_isColoringVecAlt, isColoringVecAlt_iff]; decide
private theorem petersen_adjMatrix_mulVec_apply (x : Fin 10 → ℝ) (u : Fin 10) :
    (petersenGraph.adjMatrix ℝ).mulVec x u =
      ∑ v : Fin 10, if petersenGraph.Adj u v then x v else 0 := by
  rw [SimpleGraph.adjMatrix_mulVec_apply, ← Finset.sum_filter]
  congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]

theorem isMatrixInvariant_adjMatrix_petersenConstCol :
    IsMatrixInvariant (petersenGraph.adjMatrix ℝ) (colorPolydiagonalSubspace petersenConstCol) := by
  rw [isMatrixInvariant_iff]; intro x hx; rw [mem_colorPolydiagonalSubspace_iff] at hx ⊢
  have heig : ∀ u : Fin 10, (petersenGraph.adjMatrix ℝ).mulVec x u = 3 * x 0 := fun u ↦ by
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    simp only [show ∀ v, x v = x 0 from fun v ↦ hx.1 v 0 rfl, Finset.sum_const,
      petersenGraph_neighborFinset_card, nsmul_eq_mul, Nat.cast_ofNat]
  exact ⟨fun i j _ ↦ by rw [heig i, heig j],
    fun i j hij ↦ by simp only [petersenConstCol_apply] at hij; omega⟩

theorem isMatrixInvariant_adjMatrix_petersenFullCol :
    IsMatrixInvariant (petersenGraph.adjMatrix ℝ) (colorPolydiagonalSubspace petersenFullCol) := by
  rw [isMatrixInvariant_iff]; intro x _; rw [mem_colorPolydiagonalSubspace_iff]
  exact ⟨fun i j hij ↦ by
      rw [show i = j from Fin.ext (by simp only [petersenFullCol_apply] at hij; omega)],
    fun i j hij ↦ by exfalso; simp only [petersenFullCol_apply] at hij; omega⟩

theorem isMatrixInvariant_adjMatrix_petersenEquitableCol :
    IsMatrixInvariant (petersenGraph.adjMatrix ℝ)
      (colorPolydiagonalSubspace petersenEquitableCol) := by
  rw [isMatrixInvariant_iff]; intro x hx; rw [mem_colorPolydiagonalSubspace_iff] at hx ⊢
  have hx2 := hx.1 2 1 (by decide); have hx3 := hx.1 3 1 (by decide)
  have hx4 := hx.1 4 1 (by decide); have hx5 := hx.1 5 1 (by decide)
  have hx6 := hx.1 6 1 (by decide); have hx8 := hx.1 8 7 (by decide)
  have hx9 := hx.1 9 7 (by decide)
  have hval : ∀ u : Fin 10, (petersenGraph.adjMatrix ℝ).mulVec x u =
      if petersenEquitableCol u = 1 then 3 * x 7
      else if petersenEquitableCol u = 2 then 2 * x 1 + x 7 else x 0 + 2 * x 1 := fun u ↦ by
    rw [petersen_adjMatrix_mulVec_apply]
    fin_cases u <;> (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, petersenEquitableCol,
      petersenGraph_adj_iff]; norm_num [petersenPair]; linarith)
  exact ⟨fun i j hij ↦ by rw [hval i, hval j, hij],
    fun i j hij ↦ by exfalso; fin_cases i <;> fin_cases j <;> simp [petersenEquitableCol] at hij⟩
private theorem isAntiSynchronySubspace_of_zero_at {c : Fin 10 → ℤ} (h0 : c 0 = 0) :
    IsAntiSynchronySubspace (colorPolydiagonalSubspace c) := by
  rw [isAntiSynchronySubspace_iff]
  refine ⟨taggedPartitionOfVec c, ?_, (polydiagonalSubspace_taggedPartitionOfVec _).symm⟩
  rw [TaggedPartition.isAntiSynchrony_iff, taggedPartitionOfVec_dom]
  refine ⟨colorClass c 0, ?_⟩; rw [mem_colorDom_iff, mem_colorParts_iff]
  exact ⟨⟨0, rfl⟩, ⟨0, by simp [colorStar_colorClass, h0]⟩⟩

theorem isAntiSynchronySubspace_petersenZeroCol :
    IsAntiSynchronySubspace (colorPolydiagonalSubspace petersenZeroCol) :=
  isAntiSynchronySubspace_of_zero_at rfl

theorem fixSubspace_pStab_petersenZeroCol :
    fixSubspace petersenGraph (pStab petersenGraph (colorPolydiagonalSubspace petersenZeroCol)) =
      colorPolydiagonalSubspace petersenZeroCol := by
  apply le_antisymm _ (le_fixSubspace_pStab _ _)
  intro x hx; rw [mem_fixSubspace_iff] at hx
  have hneg : ((1 : petersenGraph ≃g petersenGraph), (-1 : ℤˣ)) ∈
      pStab petersenGraph (colorPolydiagonalSubspace petersenZeroCol) := by
    rw [mem_pStab_iff]; intro y hy; rw [mem_colorPolydiagonalSubspace_iff] at hy
    ext i; have hyi : y i = 0 := by have := hy.2 i i rfl; linarith
    simp [signedAutAct_apply, hyi]
  have hx0 : ∀ i : Fin 10, x i = 0 := fun i ↦ by
    have h := congrFun (hx _ hneg) i
    simp only [signedAutAct_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      RelIso.coe_one, id_eq, neg_one_mul] at h; linarith
  rw [mem_colorPolydiagonalSubspace_iff]
  exact ⟨fun i j _ ↦ by rw [hx0 i, hx0 j], fun i j _ ↦ by rw [hx0 i, hx0 j, neg_zero]⟩

theorem isMatrixInvariant_adjMatrix_petersenZeroCol :
    IsMatrixInvariant (petersenGraph.adjMatrix ℝ) (colorPolydiagonalSubspace petersenZeroCol) := by
  rw [← fixSubspace_pStab_petersenZeroCol]; exact isMatrixInvariant_adjMatrix_fixSubspace _ _

theorem isAntiSynchronySubspace_petersenAISCol :
    IsAntiSynchronySubspace (colorPolydiagonalSubspace petersenAISCol) :=
  isAntiSynchronySubspace_of_zero_at rfl

theorem isMatrixInvariant_adjMatrix_petersenAISCol :
    IsMatrixInvariant (petersenGraph.adjMatrix ℝ) (colorPolydiagonalSubspace petersenAISCol) := by
  rw [isMatrixInvariant_iff]; intro x hx
  have heig : (petersenGraph.adjMatrix ℝ).mulVec x = x := by
    rw [mem_colorPolydiagonalSubspace_iff] at hx
    have hx0 : x 0 = 0 := by have := hx.2 0 0 (by decide); linarith
    have hx1 : x 1 = 0 := by have := hx.2 1 1 (by decide); linarith
    have hx3 := hx.2 3 2 (by decide); have hx4 := hx.2 4 2 (by decide)
    have hx5 : x 5 = 0 := by have := hx.2 5 5 (by decide); linarith
    have hx6 := hx.1 6 2 (by decide)
    have hx7 : x 7 = 0 := by have := hx.2 7 7 (by decide); linarith
    have hx8 := hx.1 8 2 (by decide); have hx9 := hx.2 9 2 (by decide)
    ext u; rw [petersen_adjMatrix_mulVec_apply]
    fin_cases u
    all_goals
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, petersenGraph_adj_iff]
      norm_num [petersenPair]; linarith
  rw [heig]; exact hx
private theorem petersenAIS_eq_zero_of_sd_zero (v : Fin 10)
    (h : signedDelta 1 (petersenAISCol v) = 0) : petersenAISCol v = 0 := by
  fin_cases v <;> simp [petersenAISCol, signedDelta_def] at h ⊢
private theorem petersenAIS_not_four_of_zero (v : Fin 10)
    (h0 : petersenAISCol v = 0) (h4 : (4 : Fin 5) ∈ petersenPair v) : False := by
  fin_cases v <;> simp [petersenAISCol, petersenPair] at h0 h4
private theorem petersenAIS_eq_two_of_pos_not_four (v : Fin 10)
    (h1 : signedDelta 1 (petersenAISCol v) = 1) (h4 : (4 : Fin 5) ∉ petersenPair v) : v = 2 := by
  fin_cases v <;> simp [petersenAISCol, signedDelta_def, petersenPair] at h1 h4 ⊢; norm_num at h1
private theorem petersenAIS_eq_four_of_neg_not_four (v : Fin 10)
    (h1 : signedDelta 1 (petersenAISCol v) = -1) (h4 : (4 : Fin 5) ∉ petersenPair v) : v = 4 := by
  fin_cases v <;> simp [petersenAISCol, signedDelta_def, petersenPair] at h1 h4 ⊢; norm_num at h1

/-- The polydiagonal subspace of `petersenAISCol` is an anomalous invariant subspace (AIS) of the
Petersen graph adjacency matrix: $\mathrm{Fix}(\mathrm{pStab}(V)) \neq V$. -/
theorem isAnomalousInvariantSubspace_petersenAISCol :
    IsAnomalousInvariantSubspace petersenGraph (petersenGraph.adjMatrix ℝ)
      (colorPolydiagonalSubspace petersenAISCol) := by
  rw [isAnomalousInvariantSubspace_iff, isPolydiagonalSubspace_iff]
  refine ⟨⟨taggedPartitionOfVec petersenAISCol, (polydiagonalSubspace_taggedPartitionOfVec _).symm⟩,
    isMatrixInvariant_adjMatrix_petersenAISCol, ?_⟩
  intro heq
  let w : Fin 10 → ℝ := fun v ↦ if v = 2 then 1 else if v = 4 then -1 else 0
  have hwFix : w ∈ fixSubspace petersenGraph
      (pStab petersenGraph (colorPolydiagonalSubspace petersenAISCol)) := by
    rw [mem_fixSubspace_iff]; intro g hg; rw [mem_pStab_iff] at hg
    obtain ⟨π, hπ⟩ := petersenAutHom_bijective.2 g.1
    have hvg := hg _ (basisVec_mem_colorPolydiagonalSubspace petersenAISCol (k := 1) (by norm_num))
    have hfix_val : ∀ u : Fin 10,
        ((g.2 : ℤ) : ℝ) * signedDelta 1 (petersenAISCol (petersenAutHom π u)) =
          signedDelta 1 (petersenAISCol u) := fun u ↦ by
      simpa only [signedAutAct_apply, basisVec_apply, hπ] using congrFun hvg u
    have hzero_pres : ∀ u : Fin 10,
        petersenAISCol u = 0 → petersenAISCol (petersenAutHom π u) = 0 := fun u hu ↦ by
      have h := hfix_val u
      rw [show signedDelta 1 (petersenAISCol u) = 0 by simp [signedDelta_def, hu]] at h
      have hne : ((g.2 : ℤ) : ℝ) ≠ 0 := by rcases Int.units_eq_one_or g.2 with hσ | hσ <;> simp [hσ]
      exact petersenAIS_eq_zero_of_sd_zero _ ((mul_eq_zero.mp h).resolve_left hne)
    have hπ4 : π 4 = 4 := by
      by_contra hne4
      have hinv4 : π.symm 4 ≠ 4 := fun h ↦
        hne4 (by conv_lhs => rw [← h]; exact Equiv.apply_symm_apply π 4)
      have hex : ∃ u : Fin 10, petersenAISCol u = 0 ∧ π.symm 4 ∈ petersenPair u := by
        revert hinv4; generalize π.symm 4 = x; fin_cases x <;> decide
      obtain ⟨u, hu0, hxu⟩ := hex
      exact petersenAIS_not_four_of_zero _ (hzero_pres u hu0)
        (by rw [petersenPair_petersenAutHom, Finset.mem_map]
            exact ⟨π.symm 4, hxu, Equiv.apply_symm_apply π 4⟩)
    have hnot4 : ∀ u : Fin 10, (4 : Fin 5) ∉ petersenPair u →
        (4 : Fin 5) ∉ petersenPair (petersenAutHom π u) := fun u hu h4 ↦ by
      rw [petersenPair_petersenAutHom, Finset.mem_map] at h4
      obtain ⟨a, ha, hπa⟩ := h4; exact hu (π.injective (hπa.trans hπ4.symm) ▸ ha)
    have h2_not4 := hnot4 2 (by decide); have h4_not4 := hnot4 4 (by decide)
    have hsd2 : signedDelta 1 (petersenAISCol 2) = 1 := by simp [petersenAISCol, signedDelta_def]
    have hsd4 : signedDelta 1 (petersenAISCol 4) = -1 := by simp [petersenAISCol, signedDelta_def]
    rcases Int.units_eq_one_or g.2 with hσ | hσ
    · have h2eq := petersenAIS_eq_two_of_pos_not_four _
        (by have := hfix_val 2; simpa [hσ, hsd2] using this) h2_not4
      have h4eq := petersenAIS_eq_four_of_neg_not_four _
        (by have := hfix_val 4; simpa [hσ, hsd4] using this) h4_not4
      ext u; simp only [signedAutAct_apply, hσ, Units.val_one, Int.cast_one, one_mul, ← hπ, w]
      have h2i : petersenAutHom π u = 2 ↔ u = 2 := by
        conv_lhs => rw [← h2eq]
        exact (petersenAutHom π).injective.eq_iff
      have h4i : petersenAutHom π u = 4 ↔ u = 4 := by
        conv_lhs => rw [← h4eq]
        exact (petersenAutHom π).injective.eq_iff
      simp only [h2i, h4i]
    · have h2eq := petersenAIS_eq_four_of_neg_not_four _
        (by have := hfix_val 2; simp only [hσ, Units.val_neg, Units.val_one, Int.cast_neg,
              Int.cast_one, neg_one_mul, hsd2] at this; linarith) h2_not4
      have h4eq := petersenAIS_eq_two_of_pos_not_four _
        (by have := hfix_val 4; simp only [hσ, Units.val_neg, Units.val_one, Int.cast_neg,
              Int.cast_one, neg_one_mul, hsd4] at this; linarith) h4_not4
      ext u; simp only [signedAutAct_apply, hσ, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, neg_one_mul, ← hπ, w]
      have h2i : petersenAutHom π u = 2 ↔ u = 4 := by
        rw [← h4eq]; exact (petersenAutHom π).injective.eq_iff
      have h4i : petersenAutHom π u = 4 ↔ u = 2 := by
        rw [← h2eq]; exact (petersenAutHom π).injective.eq_iff
      simp only [h2i, h4i]
      split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) (by decide) | norm_num
  rw [heq, mem_colorPolydiagonalSubspace_iff] at hwFix
  have h26 := hwFix.1 2 6 (by decide); simp [w] at h26

end Papers.arxiv_2411_10904
