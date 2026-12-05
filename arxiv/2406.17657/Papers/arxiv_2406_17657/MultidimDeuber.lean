module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Robertson, "A Multidimensional Rado
   Theorem", arXiv:2406.17657, https://arxiv.org/abs/2406.17657v1, DOI:
   https://doi.org/10.1016/j.aam.2026.103050. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17657.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multidimensional `(m, p, c)`-Sets and Multidimensional Deuber Theorems

This module formalizes Section 3's one-dimensional Deuber preliminaries, Section 3.1's
`d`-dimensional `(m, p, c)`-sets, cardinality bound, and Multidimensional Deuber Theorem, and
Section 3.3's
off-diagonal `(𝐦, 𝐩, 𝐜)`-sets and Off-Diagonal Multidimensional Deuber Theorem from Aaron
Robertson's *A Multidimensional Rado Theorem*
(`arXiv:2406.17657`) inside `namespace Papers.arxiv_2406_17657`.

## Main declarations

- `deuber_theorem`, `mpc_ramsey_mono_colors`, `mpc_ramsey_mono_params`, `mpc_ramsey_pow_shift`:
  one-dimensional Deuber's theorem and the three monotonicity/exponent-shift laws.
- `piBox`, `IsPiMPCSet`, `IsMultiMPCSet`, `multiMPCSet_ncard_lt`: Cartesian `(m, p, c)`-boxes,
  diagonal and off-diagonal multidimensional `(m, p, c)`-sets, and the strict
  `< (2 * p + 1) ^ (m * d)` cardinality bound.
- `IsPiMPCSetRamsey`, `IsMultiMPCSetRamsey`, `multidim_deuber_theorem`,
  `offDiag_multidim_deuber_theorem`, `exists_mono_isMultiMPCSet`, `exists_mono_isPiMPCSet`:
  diagonal and off-diagonal multidimensional Deuber Ramsey theorems.

## Source correspondence

Corresponds to `MultidimRadoAIC.tex`:
- `\label{DeuberThm}` (lines 427--431): `deuber_theorem`.
- `\label{MPCLemma}` (lines 450--470): `mpc_ramsey_mono_colors`, `mpc_ramsey_mono_params`,
  `mpc_ramsey_pow_shift`.
- Section 3.1 `d`-dimensional `(m, p, c)`-set definition (lines 497--499): `IsMultiMPCSet`.
- `\label{Rem12}` (lines 501--503): `multiMPCSet_ncard_lt`.
- `\label{MDeuberThm}` (lines 505--592): `multidim_deuber_theorem`.
- Section 3.3 `(𝐦, 𝐩, 𝐜)`-set definition (lines 732--735): `IsPiMPCSet`.
- `\label{OffDiagDeub}` (lines 741--776): `offDiag_multidim_deuber_theorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17657

open Finset Combinatorics
open scoped BigOperators

/-! ### 1. One-Dimensional Deuber Theorem and Monotonicity Lemma -/

section OneDimDeuber

/-- **Deuber's Theorem**: for all `m, p, c, r : ℕ` with `1 ≤ p, 1 ≤ c`, there
exist `M, P, μ : ℕ` (`1 ≤ M, 1 ≤ P, 1 ≤ μ`) such that `(M, P, c ^ μ) ⊨_r (m, p, c)`. -/
theorem deuber_theorem {m p c r : ℕ} (hp : 1 ≤ p) (hc : 1 ≤ c) :
    ∃ (M P μ : ℕ), 1 ≤ M ∧ 1 ≤ P ∧ 1 ≤ μ ∧ IsMPCSetRamsey M P (c ^ μ) m p c r := by
  obtain ⟨M, P, μ, hP, hμ, hDeub⟩ := exists_isMPCSetRamsey (m := m) (p := p) (c := c) (r := r) hp hc
  exact ⟨max M 1, P, μ, le_max_right _ _, hP, hμ, hDeub.mono_params (le_max_left _ _) le_rfl⟩

/-- Color monotonicity (`\label{MPCLemma}`(1)): if `1 ≤ r ≤ s` and `(M, P, c ^ μ) ⊨_s (m, p, c)`,
then `(M, P, c ^ μ) ⊨_r (m, p, c)`. -/
theorem mpc_ramsey_mono_colors {M P c μ m p r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (h : IsMPCSetRamsey M P (c ^ μ) m p c s) : IsMPCSetRamsey M P (c ^ μ) m p c r :=
  h.mono_colors hr hrs

/-- Parameter monotonicity (`\label{MPCLemma}`(2)): if `M ≤ M'`, `P ≤ P'`, and
`(M, P, c ^ μ) ⊨_r (m, p, c)`, then `(M', P', c ^ μ) ⊨_r (m, p, c)`. -/
theorem mpc_ramsey_mono_params {M M' P P' c μ m p r : ℕ} (hMM' : M ≤ M') (hPP' : P ≤ P')
    (h : IsMPCSetRamsey M P (c ^ μ) m p c r) : IsMPCSetRamsey M' P' (c ^ μ) m p c r :=
  h.mono_params hMM' hPP'

/-- Exponent-shift monotonicity (`\label{MPCLemma}`(3)): if `1 ≤ c`, `μ ≤ t`, and
`(M, P, c ^ μ) ⊨_r (m, p, c)`, then `(M, c ^ (t - μ) * P, c ^ t) ⊨_r (m, p, c)`. -/
theorem mpc_ramsey_pow_shift {M P m p c μ t r : ℕ} (hc : 1 ≤ c) (hμt : μ ≤ t)
    (h : IsMPCSetRamsey M P (c ^ μ) m p c r) :
    IsMPCSetRamsey M (c ^ (t - μ) * P) (c ^ t) m p c r :=
  h.pow_shift hc hμt

end OneDimDeuber

/-! ### 2. Multidimensional `(m, p, c)`-Sets and Cardinality Bounds -/

section MultiMPCSets

/-- The Cartesian box in `Fin d → ℕ+` determined by coordinate subsets `F : Fin d → Set ℕ+`. -/
def piBox {d : ℕ} (F : Fin d → Set ℕ+) : Set (Fin d → ℕ+) :=
  {x | ∀ i, x i ∈ F i}

/-- Definitional equality for `piBox`. -/
theorem piBox_def {d : ℕ} (F : Fin d → Set ℕ+) : piBox F = {x | ∀ i, x i ∈ F i} := by rfl

/-- Membership characterization for `piBox`. -/
@[simp, grind =] theorem mem_piBox_iff {d : ℕ} {F : Fin d → Set ℕ+} {x : Fin d → ℕ+} :
    x ∈ piBox F ↔ ∀ i, x i ∈ F i := by rfl

/-- An off-diagonal `d`-dimensional `(m, p, c)`-set: a Cartesian box `piBox F` whose `i`-th
coordinate set `F i` is an `(m i, p i, c i)`-set. -/
def IsPiMPCSet {d : ℕ} (m p c : Fin d → ℕ) (S : Set (Fin d → ℕ+)) : Prop :=
  ∃ F : Fin d → Set ℕ+, (∀ i, IsMPCSet (m i) (p i) (c i) (F i)) ∧ S = piBox F

/-- Definitional equality for `IsPiMPCSet`. -/
theorem isPiMPCSet_def {d : ℕ} (m p c : Fin d → ℕ) (S : Set (Fin d → ℕ+)) :
    IsPiMPCSet m p c S =
      (∃ F : Fin d → Set ℕ+, (∀ i, IsMPCSet (m i) (p i) (c i) (F i)) ∧ S = piBox F) := by rfl

/-- Unfolding equivalence for `IsPiMPCSet`. -/
@[simp, grind =] theorem isPiMPCSet_iff {d : ℕ} {m p c : Fin d → ℕ} {S : Set (Fin d → ℕ+)} :
    IsPiMPCSet m p c S ↔
      ∃ F : Fin d → Set ℕ+, (∀ i, IsMPCSet (m i) (p i) (c i) (F i)) ∧ S = piBox F := by rfl

/-- A diagonal `d`-dimensional `(m, p, c)`-set: a Cartesian box `piBox F` where every coordinate
subset `F i` is an `(m, p, c)`-set. -/
def IsMultiMPCSet (d m p c : ℕ) (S : Set (Fin d → ℕ+)) : Prop :=
  IsPiMPCSet (fun _ : Fin d ↦ m) (fun _ ↦ p) (fun _ ↦ c) S

/-- Definitional equality for `IsMultiMPCSet`. -/
theorem isMultiMPCSet_def (d m p c : ℕ) (S : Set (Fin d → ℕ+)) :
    IsMultiMPCSet d m p c S =
      IsPiMPCSet (fun _ : Fin d ↦ m) (fun _ ↦ p) (fun _ ↦ c) S := by rfl

/-- Unfolding equivalence for `IsMultiMPCSet`. -/
@[simp, grind =] theorem isMultiMPCSet_iff {d m p c : ℕ} {S : Set (Fin d → ℕ+)} :
    IsMultiMPCSet d m p c S ↔
      ∃ F : Fin d → Set ℕ+, (∀ i, IsMPCSet m p c (F i)) ∧ S = piBox F := by rfl

/-- Every off-diagonal `(m, p, c)`-set with `∀ i, 1 ≤ m i` and `∀ i, 1 ≤ c i` is nonempty. -/
theorem IsPiMPCSet.nonempty {d : ℕ} {m p c : Fin d → ℕ} {S : Set (Fin d → ℕ+)}
    (hm : ∀ i, 1 ≤ m i) (hc : ∀ i, 1 ≤ c i) (hS : IsPiMPCSet m p c S) : S.Nonempty := by
  rcases hS with ⟨F, hF, rfl⟩
  choose f hf using fun i ↦ (hF i).nonempty (hm i) (hc i)
  exact ⟨f, fun i ↦ hf i⟩

/-- Every `d`-dimensional `(m, p, c)`-set with `1 ≤ m` and `1 ≤ c` is nonempty. -/
theorem IsMultiMPCSet.nonempty {d m p c : ℕ} {S : Set (Fin d → ℕ+)}
    (hm : 1 ≤ m) (hc : 1 ≤ c) (hS : IsMultiMPCSet d m p c S) : S.Nonempty :=
  IsPiMPCSet.nonempty (fun _ ↦ hm) (fun _ ↦ hc) hS

/-- Every off-diagonal `(m, p, c)`-set is finite. -/
theorem IsPiMPCSet.finite {d : ℕ} {m p c : Fin d → ℕ} {S : Set (Fin d → ℕ+)}
    (hS : IsPiMPCSet m p c S) : S.Finite := by
  rcases hS with ⟨F, hF, rfl⟩
  exact Set.Finite.pi' fun i ↦ (hF i).finite

/-- Every `d`-dimensional `(m, p, c)`-set is finite. -/
theorem IsMultiMPCSet.finite {d m p c : ℕ} {S : Set (Fin d → ℕ+)}
    (hS : IsMultiMPCSet d m p c S) : S.Finite :=
  IsPiMPCSet.finite hS

private lemma piBox_ncard_eq_prod {d : ℕ} {F : Fin d → Set ℕ+} (hF : ∀ i, (F i).Finite) :
    (piBox F).ncard = ∏ i : Fin d, (F i).ncard := by
  classical
  have hs : ∀ i, ((hF i).toFinset : Set ℕ+) = F i := fun i ↦ (hF i).coe_toFinset
  let boxFin : Finset (Fin d → ℕ+) := Fintype.piFinset fun i ↦ (hF i).toFinset
  have hcoe : (boxFin : Set (Fin d → ℕ+)) = piBox F := by
    ext x
    simp only [boxFin, mem_coe, Fintype.mem_piFinset, Set.Finite.mem_toFinset, mem_piBox_iff]
  rw [← hcoe, Set.ncard_coe_finset, Fintype.card_piFinset]
  exact prod_congr rfl fun i _ ↦ by rw [← Set.ncard_coe_finset, hs i]

/-- Cardinality upper bound for an off-diagonal `(m, p, c)`-set when `∀ i, 1 ≤ p i`. -/
theorem IsPiMPCSet.ncard_le {d : ℕ} {m p c : Fin d → ℕ} {S : Set (Fin d → ℕ+)}
    (hp : ∀ i, 1 ≤ p i) (hS : IsPiMPCSet m p c S) :
    S.ncard ≤ ∏ i : Fin d, (2 * p i + 1) ^ (m i) := by
  rw [isPiMPCSet_iff] at hS
  rcases hS with ⟨F, hF, rfl⟩
  rw [piBox_ncard_eq_prod fun i ↦ (hF i).finite]
  exact prod_le_prod fun i _ ↦ ((hF i).ncard_lt (hp i)).le

/-- Strict cardinality upper bound for an off-diagonal `(m, p, c)`-set when `1 ≤ d` and
`∀ i, 1 ≤ p i`. -/
theorem IsPiMPCSet.ncard_lt {d : ℕ} {m p c : Fin d → ℕ} {S : Set (Fin d → ℕ+)}
    (hd : 1 ≤ d) (hp : ∀ i, 1 ≤ p i) (hS : IsPiMPCSet m p c S) :
    S.ncard < ∏ i : Fin d, (2 * p i + 1) ^ (m i) := by
  rw [isPiMPCSet_iff] at hS
  rcases hS with ⟨F, hF, rfl⟩
  rw [piBox_ncard_eq_prod fun i ↦ (hF i).finite]
  let i₀ : Fin d := ⟨0, hd⟩
  rw [← mul_prod_erase _ _ (mem_univ i₀), ← mul_prod_erase _ _ (mem_univ i₀)]
  have hlt₀ : (F i₀).ncard < (2 * p i₀ + 1) ^ (m i₀) := (hF i₀).ncard_lt (hp i₀)
  have hle_rest : ∏ i ∈ univ.erase i₀, (F i).ncard ≤
      ∏ i ∈ univ.erase i₀, (2 * p i + 1) ^ (m i) :=
    prod_le_prod fun i _ ↦ ((hF i).ncard_lt (hp i)).le
  rcases Nat.eq_zero_or_pos (∏ i ∈ univ.erase i₀, (F i).ncard) with h0 | hpos
  · rw [h0, mul_zero]
    exact Nat.mul_pos (Nat.zero_lt_of_lt hlt₀)
      (prod_pos fun i _ ↦ Nat.pow_pos (by omega))
  · exact (Nat.mul_lt_mul_right hpos).mpr hlt₀ |>.trans_le (Nat.mul_le_mul_left _ hle_rest)

/-- Strict cardinality bound: every `d`-dimensional `(m, p, c)`-set (`1 ≤ d`,
`1 ≤ p`) has strictly fewer than `(2 * p + 1) ^ (m * d)` elements. -/
theorem multiMPCSet_ncard_lt {d m p c : ℕ} {S : Set (Fin d → ℕ+)}
    (hd : 1 ≤ d) (hp : 1 ≤ p) (hS : IsMultiMPCSet d m p c S) :
    S.ncard < (2 * p + 1) ^ (m * d) := by
  rw [isMultiMPCSet_def] at hS
  have hlt := IsPiMPCSet.ncard_lt hd (fun _ ↦ hp) hS
  simpa [Finset.prod_const, card_univ, Fintype.card_fin, pow_mul] using hlt

/-- Every sufficiently large cube `{1, ..., N}^d` contains an off-diagonal `(m, p, c)`-set. -/
theorem exists_isPiMPCSet_subset_Icc {d : ℕ} (m p c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ S : Set (Fin d → ℕ+),
      IsPiMPCSet m p c S ∧ ∀ x ∈ S, ∀ i : Fin d, (x i : ℕ) ≤ N := by
  have hcoord : ∀ i : Fin d, ∃ N : ℕ, 1 ≤ N ∧ ∃ F : Set ℕ+,
      IsMPCSet (m i) (p i) (c i) F ∧ ∀ y ∈ F, (y : ℕ) ≤ N :=
    fun i ↦ exists_isMPCSet_subset_Icc (hc i)
  choose Ni _ F hF hFb using hcoord
  let N : ℕ := max 1 (univ.sup Ni)
  refine ⟨N, le_max_left _ _, piBox F, isPiMPCSet_iff.mpr ⟨F, hF, rfl⟩, fun x hx i ↦ ?_⟩
  rw [mem_piBox_iff] at hx
  exact (hFb i (x i) (hx i)).trans ((le_sup (mem_univ i)).trans (le_max_right _ _))

/-- Coordinatewise restriction of generators and tail coefficient bounds yields a
sub-`(m, p, c)`-set when `m ≤ m'` and `p ≤ p'`. -/
theorem IsPiMPCSet.subset_of_le {d : ℕ} {m m' p p' c : Fin d → ℕ} {S' : Set (Fin d → ℕ+)}
    (hm : ∀ i, m i ≤ m' i) (hp : ∀ i, p i ≤ p' i) (hS' : IsPiMPCSet m' p' c S') :
    ∃ S ⊆ S', IsPiMPCSet m p c S := by
  rw [isPiMPCSet_iff] at hS'
  rcases hS' with ⟨F', hF', rfl⟩
  choose F hFF' hF using fun i ↦ (hF' i).subset_of_le (hm i) (hp i)
  exact ⟨piBox F, fun x hx ↦ mem_piBox_iff.mpr fun i ↦ hFF' i (mem_piBox_iff.mp hx i),
    isPiMPCSet_iff.mpr ⟨F, hF, rfl⟩⟩

/-- Coordinatewise generator scaling yields an `(m, p, c ^ μ)`-set inside any
`(m, c ^ (t - μ) * p, c ^ t)`-set when `∀ i, 1 ≤ c i` and `∀ i, μ i ≤ t i`. -/
theorem IsPiMPCSet.subset_pow_shift {d : ℕ} {m p c μ t : Fin d → ℕ} {S' : Set (Fin d → ℕ+)}
    (hc : ∀ i, 1 ≤ c i) (hμt : ∀ i, μ i ≤ t i)
    (hS' : IsPiMPCSet m (fun i ↦ c i ^ (t i - μ i) * p i) (fun i ↦ c i ^ t i) S') :
    ∃ S ⊆ S', IsPiMPCSet m p (fun i ↦ c i ^ μ i) S := by
  rw [isPiMPCSet_iff] at hS'
  rcases hS' with ⟨F', hF', rfl⟩
  choose F hFF' hF using fun i ↦ (hF' i).subset_pow_shift (hc i) (hμt i)
  exact ⟨piBox F, fun x hx ↦ mem_piBox_iff.mpr fun i ↦ hFF' i (mem_piBox_iff.mp hx i),
    isPiMPCSet_iff.mpr ⟨F, hF, rfl⟩⟩

end MultiMPCSets

/-! ### 3. Diagonal and Off-Diagonal Multidimensional Deuber Theorems -/

section MultiDeuber

/-- The off-diagonal `d`-dimensional Deuber arrow relation: every `r`-coloring of every
`d`-dimensional `(M, P, C)`-set `S` admits a monochromatic `(m, p, c)`-subset `T ⊆ S`. -/
def IsPiMPCSetRamsey {d : ℕ} (M P C m p c : Fin d → ℕ) (r : ℕ) : Prop :=
  ∀ (S : Set (Fin d → ℕ+)), IsPiMPCSet M P C S → ∀ χ : S → Fin r,
    ∃ (i : Fin r) (T : Set (Fin d → ℕ+)) (hTS : T ⊆ S),
      IsPiMPCSet m p c T ∧ ∀ x (hx : x ∈ T), χ ⟨x, hTS hx⟩ = i

/-- Definitional equality for `IsPiMPCSetRamsey`. -/
theorem isPiMPCSetRamsey_def {d : ℕ} (M P C m p c : Fin d → ℕ) (r : ℕ) :
    IsPiMPCSetRamsey M P C m p c r =
      (∀ (S : Set (Fin d → ℕ+)), IsPiMPCSet M P C S → ∀ χ : S → Fin r,
        ∃ (i : Fin r) (T : Set (Fin d → ℕ+)) (hTS : T ⊆ S),
          IsPiMPCSet m p c T ∧ ∀ x (hx : x ∈ T), χ ⟨x, hTS hx⟩ = i) := by rfl

/-- Unfolding equivalence for `IsPiMPCSetRamsey`. -/
@[simp, grind =] theorem isPiMPCSetRamsey_iff {d : ℕ} {M P C m p c : Fin d → ℕ} {r : ℕ} :
    IsPiMPCSetRamsey M P C m p c r ↔
      ∀ (S : Set (Fin d → ℕ+)), IsPiMPCSet M P C S → ∀ χ : S → Fin r,
        ∃ (i : Fin r) (T : Set (Fin d → ℕ+)) (hTS : T ⊆ S),
          IsPiMPCSet m p c T ∧ ∀ x (hx : x ∈ T), χ ⟨x, hTS hx⟩ = i := by rfl

/-- The diagonal `d`-dimensional Deuber arrow relation. -/
def IsMultiMPCSetRamsey (d M P C m p c r : ℕ) : Prop :=
  IsPiMPCSetRamsey (fun _ : Fin d ↦ M) (fun _ ↦ P) (fun _ ↦ C)
    (fun _ ↦ m) (fun _ ↦ p) (fun _ ↦ c) r

/-- Definitional equality for `IsMultiMPCSetRamsey`. -/
theorem isMultiMPCSetRamsey_def (d M P C m p c r : ℕ) :
    IsMultiMPCSetRamsey d M P C m p c r =
      IsPiMPCSetRamsey (fun _ : Fin d ↦ M) (fun _ ↦ P) (fun _ ↦ C)
        (fun _ ↦ m) (fun _ ↦ p) (fun _ ↦ c) r := by rfl

/-- Unfolding equivalence for `IsMultiMPCSetRamsey`. -/
@[simp, grind =] theorem isMultiMPCSetRamsey_iff {d M P C m p c r : ℕ} :
    IsMultiMPCSetRamsey d M P C m p c r ↔
      ∀ (S : Set (Fin d → ℕ+)), IsMultiMPCSet d M P C S → ∀ χ : S → Fin r,
        ∃ (i : Fin r) (T : Set (Fin d → ℕ+)) (hTS : T ⊆ S),
          IsMultiMPCSet d m p c T ∧ ∀ x (hx : x ∈ T), χ ⟨x, hTS hx⟩ = i := by rfl

/-- Color-count monotonicity for `IsPiMPCSetRamsey`. -/
theorem IsPiMPCSetRamsey.mono_colors {d : ℕ} {M P C m p c : Fin d → ℕ} {r s : ℕ}
    (hr : 1 ≤ r) (hrs : r ≤ s) (h : IsPiMPCSetRamsey M P C m p c s) :
    IsPiMPCSetRamsey M P C m p c r := by
  rw [isPiMPCSetRamsey_iff] at h ⊢
  intro S hS χ
  obtain ⟨j, T, hTS, hT, hmono⟩ := h S hS (fun x ↦ Fin.castLE hrs (χ x))
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨⟨0, hr⟩, ∅, hTS, hT, fun x hx ↦ absurd hx (Set.notMem_empty x)⟩
  · have hcol : Fin.castLE hrs (χ ⟨x₀, hTS hx₀⟩) = j := hmono x₀ hx₀
    refine ⟨χ ⟨x₀, hTS hx₀⟩, T, hTS, hT, fun x hx ↦ Fin.castLE_injective hrs ?_⟩
    exact (hmono x hx).trans hcol.symm

/-- Parameter monotonicity for `IsPiMPCSetRamsey`. -/
theorem IsPiMPCSetRamsey.mono_params {d : ℕ} {M M' P P' C m p c : Fin d → ℕ} {r : ℕ}
    (hMM' : ∀ i, M i ≤ M' i) (hPP' : ∀ i, P i ≤ P' i) (h : IsPiMPCSetRamsey M P C m p c r) :
    IsPiMPCSetRamsey M' P' C m p c r := by
  rw [isPiMPCSetRamsey_iff] at h ⊢
  intro S' hS' χ
  obtain ⟨S, hSS', hS⟩ := hS'.subset_of_le hMM' hPP'
  obtain ⟨i, T, hTS, hT, hmono⟩ := h S hS (fun x ↦ χ ⟨x.1, hSS' x.2⟩)
  exact ⟨i, T, hTS.trans hSS', hT, fun x hx ↦ hmono x hx⟩

/-- Exponent-shift invariance for `IsPiMPCSetRamsey`. -/
theorem IsPiMPCSetRamsey.pow_shift {d : ℕ} {M P m p c μ t : Fin d → ℕ} {r : ℕ}
    (hc : ∀ i, 1 ≤ c i) (hμt : ∀ i, μ i ≤ t i)
    (h : IsPiMPCSetRamsey M P (fun i ↦ c i ^ μ i) m p c r) :
    IsPiMPCSetRamsey M (fun i ↦ c i ^ (t i - μ i) * P i) (fun i ↦ c i ^ t i) m p c r := by
  rw [isPiMPCSetRamsey_iff] at h ⊢
  intro S' hS' χ
  obtain ⟨S, hSS', hS⟩ := hS'.subset_pow_shift hc hμt
  obtain ⟨i, T, hTS, hT, hmono⟩ := h S hS (fun x ↦ χ ⟨x.1, hSS' x.2⟩)
  exact ⟨i, T, hTS.trans hSS', hT, fun x hx ↦ hmono x hx⟩

private lemma multidim_deuber_pos_colors :
    ∀ {d m p c r : ℕ}, 1 ≤ r → 1 ≤ p → 1 ≤ c →
      ∃ (M P μ : ℕ), 1 ≤ M ∧ 1 ≤ P ∧ 1 ≤ μ ∧ IsMultiMPCSetRamsey d M P (c ^ μ) m p c r := by
  classical
  intro d
  induction d with
  | zero =>
    intro m p c r _ _ _
    refine ⟨max m 1, p, 1, le_max_right _ _, by omega, le_rfl, ?_⟩
    rw [isMultiMPCSetRamsey_iff]
    intro S hS χ
    rw [isMultiMPCSet_iff] at hS
    rcases hS with ⟨F, _, rfl⟩
    have hmem : Fin.elim0 ∈ piBox F := mem_piBox_iff.mpr fun i ↦ i.elim0
    refine ⟨χ ⟨Fin.elim0, hmem⟩, piBox F, Set.Subset.rfl,
      isMultiMPCSet_iff.mpr ⟨F, fun i ↦ i.elim0, rfl⟩,
      fun x _ ↦ congrArg χ (Subtype.ext (Subsingleton.elim x Fin.elim0))⟩
  | succ d ih =>
    intro m p c r hr hp hc
    obtain ⟨M_d, P_d, μ_d, hM_d, hP_d, hμ_d, hDeub_d⟩ := ih hr hp hc
    let E : ℕ := (2 * P_d + 1) ^ (M_d * d)
    let r' : ℕ := r ^ E
    obtain ⟨M₁, P₁, μ₁, hM₁, hP₁, hμ₁, hDeub₁⟩ :=
      deuber_theorem (m := m) (p := p) (c := c) (r := r') hp hc
    let M' : ℕ := max M₁ M_d
    let P' : ℕ := max P₁ P_d
    let t : ℕ := max μ₁ μ_d
    let μ : ℕ := min μ₁ μ_d
    let P'' : ℕ := c ^ (t - μ) * P'
    have hP'' : 1 ≤ P'' := Nat.mul_pos (Nat.one_le_pow _ c hc) (hP₁.trans (le_max_left _ _))
    have hDeub₁' : IsMPCSetRamsey M' P'' (c ^ t) m p c r' := by
      have h1 := mpc_ramsey_mono_params (le_max_left M₁ M_d) (le_max_left P₁ P_d) hDeub₁
      have h2 := mpc_ramsey_pow_shift hc (le_max_left μ₁ μ_d) h1
      have hsub : t - μ₁ ≤ t - μ := Nat.sub_le_sub_left (min_le_left μ₁ μ_d) t
      exact mpc_ramsey_mono_params le_rfl
        (Nat.mul_le_mul_right P' (Nat.pow_le_pow_right hc hsub)) h2
    refine ⟨M', P'', t, hM₁.trans (le_max_left _ _), hP'', hμ₁.trans (le_max_left _ _), ?_⟩
    rw [isMultiMPCSetRamsey_iff]
    intro S hS χ
    rw [isMultiMPCSet_iff] at hS
    rcases hS with ⟨F, hF, rfl⟩
    let S_tail : Set (Fin d → ℕ+) := piBox (Fin.tail F)
    have hS_tail : IsMultiMPCSet d M' P'' (c ^ t) S_tail :=
      isMultiMPCSet_iff.mpr ⟨Fin.tail F, fun i ↦ hF i.succ, rfl⟩
    have hsub_d : t - μ_d ≤ t - μ := Nat.sub_le_sub_left (min_le_right μ₁ μ_d) t
    have hP_le : c ^ (t - μ_d) * P_d ≤ P'' :=
      (Nat.mul_le_mul_left _ (le_max_right P₁ P_d)).trans
        (Nat.mul_le_mul_right P' (Nat.pow_le_pow_right hc hsub_d))
    obtain ⟨S₁, hS₁_sub, hS₁⟩ :=
      IsPiMPCSet.subset_of_le (fun _ : Fin d ↦ le_max_right M₁ M_d) (fun _ ↦ hP_le) hS_tail
    obtain ⟨S_t, hS_t_sub₁, hS_t⟩ :=
      IsPiMPCSet.subset_pow_shift (fun _ : Fin d ↦ hc) (fun _ ↦ le_max_right μ₁ μ_d) hS₁
    have hS_t_sub : S_t ⊆ S_tail := hS_t_sub₁.trans hS₁_sub
    have hS_t_multi : IsMultiMPCSet d M_d P_d (c ^ μ_d) S_t := hS_t
    have hS_t_fin : S_t.Finite := hS_t_multi.finite
    have : Fintype S_t := hS_t_fin.fintype
    have hcard_le : Fintype.card S_t ≤ E := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · have hle1 : S_t.ncard ≤ 1 := by
          refine (Set.ncard_le_ncard (Set.subset_univ S_t) Set.finite_univ).trans_eq ?_
          simp
        simpa [E] using hle1
      · exact (multiMPCSet_ncard_lt hd hP_d hS_t_multi).le
    let eS : S_t ≃ Fin (Fintype.card S_t) := Fintype.equivFin S_t
    let ePow : (Fin E → Fin r) ≃ Fin r' := Fintype.equivFinOfCardEq (by simp [r'])
    let embedCol (f : S_t → Fin r) (k : Fin E) : Fin r :=
      if hk : k.1 < Fintype.card S_t then f (eS.symm ⟨k.1, hk⟩) else ⟨0, hr⟩
    have hmem_cons : ∀ (s : F 0) (y : S_t), Fin.cons s.1 y.1 ∈ piBox F :=
      fun s y ↦ mem_piBox_iff.mpr fun i ↦ Fin.cases s.2 (mem_piBox_iff.mp (hS_t_sub y.2)) i
    let γ (s : F 0) : Fin r' := ePow (embedCol fun y : S_t ↦ χ ⟨Fin.cons s.1 y.1, hmem_cons s y⟩)
    obtain ⟨_, T₀, hT₀F, hT₀_is, hT₀_mono⟩ := hDeub₁' (F 0) (hF 0) γ
    have hc_const : ∃ τ : S_t → Fin r, ∀ (s : ℕ+) (hs : s ∈ T₀) (y : S_t),
        χ ⟨Fin.cons s y.1, hmem_cons ⟨s, hT₀F hs⟩ y⟩ = τ y := by
      rcases T₀.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
      · exact ⟨fun _ ↦ ⟨0, hr⟩, fun _ hx ↦ absurd hx (Set.notMem_empty _)⟩
      · refine ⟨fun y ↦ χ ⟨Fin.cons s₀ y.1, hmem_cons ⟨s₀, hT₀F hs₀⟩ y⟩, fun s hs y ↦ ?_⟩
        have hγ_eq := (hT₀_mono s hs).trans (hT₀_mono s₀ hs₀).symm
        dsimp only [γ] at hγ_eq
        have h1 := congrFun (ePow.injective hγ_eq) ⟨(eS y).1, (eS y).2.trans_le hcard_le⟩
        simp only [embedCol, (eS y).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at h1
        exact h1
    obtain ⟨τ, hτ⟩ := hc_const
    obtain ⟨i_col, T_t, hT_t_sub₀, hT_t_is, hT_t_mono⟩ :=
      (isMultiMPCSetRamsey_iff.mp hDeub_d) S_t hS_t_multi τ
    have hT_t_sub : T_t ⊆ S_tail := hT_t_sub₀.trans hS_t_sub
    rw [isMultiMPCSet_iff] at hT_t_is
    rcases hT_t_is with ⟨G_t, hG_t, rfl⟩
    refine ⟨i_col, piBox (Fin.cons T₀ G_t), fun x hx ↦ mem_piBox_iff.mpr fun i ↦
        Fin.cases (hT₀F (mem_piBox_iff.mp hx 0))
          (fun j ↦ mem_piBox_iff.mp
            (hT_t_sub (mem_piBox_iff.mpr fun k ↦ mem_piBox_iff.mp hx k.succ)) j) i,
      isMultiMPCSet_iff.mpr ⟨Fin.cons T₀ G_t, Fin.cases hT₀_is hG_t, rfl⟩, fun x hx ↦ ?_⟩
    have hx' := mem_piBox_iff.mp hx
    have hx_tail : Fin.tail x ∈ piBox G_t := mem_piBox_iff.mpr fun k ↦ hx' k.succ
    have hx_eq : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have hτ_eq := hτ (x 0) (hx' 0) ⟨Fin.tail x, hT_t_sub₀ hx_tail⟩
    have hm_eq := hT_t_mono (Fin.tail x) hx_tail
    have hsub_eq : (⟨x, mem_piBox_iff.mpr fun i ↦
        Fin.cases (hT₀F (hx' 0))
          (fun j ↦ mem_piBox_iff.mp (hT_t_sub hx_tail) j) i⟩ : ↥(piBox F)) =
        ⟨Fin.cons (x 0) (Fin.tail x),
          hmem_cons ⟨x 0, hT₀F (hx' 0)⟩ ⟨Fin.tail x, hT_t_sub₀ hx_tail⟩⟩ :=
      Subtype.ext hx_eq
    exact (congrArg χ hsub_eq).trans (hτ_eq.trans hm_eq)

/-- **Multidimensional Deuber Theorem**: for all `d, m, p, c, r` with
`1 ≤ p`, `1 ≤ c`, there exist `M, P, μ` (`1 ≤ M, 1 ≤ P, 1 ≤ μ`) such that every `r`-coloring of
any `d`-dimensional `(M, P, c ^ μ)`-set admits a monochromatic `d`-dimensional `(m, p, c)`-set. -/
theorem multidim_deuber_theorem {d m p c r : ℕ} (hp : 1 ≤ p) (hc : 1 ≤ c) :
    ∃ (M P μ : ℕ), 1 ≤ M ∧ 1 ≤ P ∧ 1 ≤ μ ∧ IsMultiMPCSetRamsey d M P (c ^ μ) m p c r := by
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨1, 1, 1, le_rfl, le_rfl, le_rfl, isMultiMPCSetRamsey_iff.mpr fun S hS χ ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := hS.nonempty le_rfl (Nat.one_le_pow 1 c hc)
    exact Fin.elim0 (χ ⟨x₀, hx₀⟩)
  exact multidim_deuber_pos_colors (Nat.pos_of_ne_zero hr0) hp hc

private lemma exists_isPiMPCSetRamsey_pos_colors :
    ∀ {d r : ℕ}, 1 ≤ r → ∀ (m p c : Fin d → ℕ), (∀ i, 1 ≤ p i) → (∀ i, 1 ≤ c i) →
      ∃ (M P μ : Fin d → ℕ), (∀ i, 1 ≤ M i) ∧ (∀ i, 1 ≤ P i) ∧ (∀ i, 1 ≤ μ i) ∧
        IsPiMPCSetRamsey M P (fun i ↦ c i ^ μ i) m p c r := by
  classical
  intro d
  induction d with
  | zero =>
    intro r _ m p _ _ _
    refine ⟨m, p, fun _ ↦ 1, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    rw [isPiMPCSetRamsey_iff]
    intro S hS χ
    rw [isPiMPCSet_iff] at hS
    rcases hS with ⟨F, _, rfl⟩
    have hmem : Fin.elim0 ∈ piBox F := mem_piBox_iff.mpr fun i ↦ i.elim0
    refine ⟨χ ⟨Fin.elim0, hmem⟩, piBox F, Set.Subset.rfl,
      isPiMPCSet_iff.mpr ⟨F, fun i ↦ i.elim0, rfl⟩,
      fun x _ ↦ congrArg χ (Subtype.ext (Subsingleton.elim x Fin.elim0))⟩
  | succ d ih =>
    intro r hr m p c hp hc
    obtain ⟨M_t, P_t, μ_t, hM_t, hP_t, hμ_t, hDeub_t⟩ :=
      ih hr (Fin.tail m) (Fin.tail p) (Fin.tail c) (fun i ↦ hp i.succ) (fun i ↦ hc i.succ)
    let E : ℕ := ∏ i : Fin d, (2 * P_t i + 1) ^ (M_t i)
    obtain ⟨M₀, P₀, μ₀, hM₀, hP₀, hμ₀, hDeub₀⟩ :=
      deuber_theorem (m := m 0) (p := p 0) (c := c 0) (r := r ^ E) (hp 0) (hc 0)
    refine ⟨Fin.cons M₀ M_t, Fin.cons P₀ P_t, Fin.cons μ₀ μ_t,
      Fin.cases hM₀ hM_t, Fin.cases hP₀ hP_t, Fin.cases hμ₀ hμ_t, ?_⟩
    rw [isPiMPCSetRamsey_iff]
    intro S hS χ
    rw [isPiMPCSet_iff] at hS
    rcases hS with ⟨F, hF, rfl⟩
    let S_t : Set (Fin d → ℕ+) := piBox (Fin.tail F)
    have hS_t : IsPiMPCSet M_t P_t (fun i ↦ (Fin.tail c) i ^ μ_t i) S_t :=
      isPiMPCSet_iff.mpr ⟨Fin.tail F, fun i ↦ by simpa [Fin.tail] using hF i.succ, rfl⟩
    have hS_t_fin : S_t.Finite := hS_t.finite
    have : Fintype S_t := hS_t_fin.fintype
    have hcard_le : Fintype.card S_t ≤ E := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hS_t.ncard_le hP_t
    let eS : S_t ≃ Fin (Fintype.card S_t) := Fintype.equivFin S_t
    let ePow : (Fin E → Fin r) ≃ Fin (r ^ E) := Fintype.equivFinOfCardEq (by simp)
    let embedCol (f : S_t → Fin r) (k : Fin E) : Fin r :=
      if hk : k.1 < Fintype.card S_t then f (eS.symm ⟨k.1, hk⟩) else ⟨0, hr⟩
    have hmem_cons : ∀ (s : F 0) (y : S_t), Fin.cons s.1 y.1 ∈ piBox F :=
      fun s y ↦ mem_piBox_iff.mpr fun i ↦ Fin.cases s.2 (mem_piBox_iff.mp y.2) i
    let γ (s : F 0) : Fin (r ^ E) :=
      ePow (embedCol fun y : S_t ↦ χ ⟨Fin.cons s.1 y.1, hmem_cons s y⟩)
    obtain ⟨_, T₀, hT₀F, hT₀_is, hT₀_mono⟩ := hDeub₀ (F 0) (by simpa using hF 0) γ
    have hc_const : ∃ τ : S_t → Fin r, ∀ (s : ℕ+) (hs : s ∈ T₀) (y : S_t),
        χ ⟨Fin.cons s y.1, hmem_cons ⟨s, hT₀F hs⟩ y⟩ = τ y := by
      rcases T₀.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
      · exact ⟨fun _ ↦ ⟨0, hr⟩, fun _ hx ↦ absurd hx (Set.notMem_empty _)⟩
      · refine ⟨fun y ↦ χ ⟨Fin.cons s₀ y.1, hmem_cons ⟨s₀, hT₀F hs₀⟩ y⟩, fun s hs y ↦ ?_⟩
        have hγ_eq := (hT₀_mono s hs).trans (hT₀_mono s₀ hs₀).symm
        dsimp only [γ] at hγ_eq
        have h1 := congrFun (ePow.injective hγ_eq) ⟨(eS y).1, (eS y).2.trans_le hcard_le⟩
        simp only [embedCol, (eS y).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at h1
        exact h1
    obtain ⟨τ, hτ⟩ := hc_const
    obtain ⟨i_col, T_t, hT_t_sub, hT_t_is, hT_t_mono⟩ :=
      (isPiMPCSetRamsey_iff.mp hDeub_t) S_t hS_t τ
    rw [isPiMPCSet_iff] at hT_t_is
    rcases hT_t_is with ⟨G_t, hG_t, rfl⟩
    refine ⟨i_col, piBox (Fin.cons T₀ G_t), fun x hx ↦ mem_piBox_iff.mpr fun i ↦
        Fin.cases (hT₀F (mem_piBox_iff.mp hx 0))
          (fun j ↦ mem_piBox_iff.mp
            (hT_t_sub (mem_piBox_iff.mpr fun k ↦ mem_piBox_iff.mp hx k.succ)) j) i,
      isPiMPCSet_iff.mpr ⟨Fin.cons T₀ G_t, Fin.cases hT₀_is hG_t, rfl⟩, fun x hx ↦ ?_⟩
    have hx' := mem_piBox_iff.mp hx
    have hx_tail : Fin.tail x ∈ piBox G_t := mem_piBox_iff.mpr fun k ↦ hx' k.succ
    have hx_eq : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have hτ_eq := hτ (x 0) (hx' 0) ⟨Fin.tail x, hT_t_sub hx_tail⟩
    have hm_eq := hT_t_mono (Fin.tail x) hx_tail
    have hsub_eq : (⟨x, mem_piBox_iff.mpr fun i ↦
        Fin.cases (hT₀F (hx' 0))
          (fun j ↦ mem_piBox_iff.mp (hT_t_sub hx_tail) j) i⟩ : ↥(piBox F)) =
        ⟨Fin.cons (x 0) (Fin.tail x),
          hmem_cons ⟨x 0, hT₀F (hx' 0)⟩ ⟨Fin.tail x, hT_t_sub hx_tail⟩⟩ :=
      Subtype.ext hx_eq
    exact (congrArg χ hsub_eq).trans (hτ_eq.trans hm_eq)

/-- **Off-Diagonal Multidimensional Deuber Theorem**: for `d, r : ℕ` and
`m, p, c : Fin d → ℕ` with `∀ j, 1 ≤ p j` and `∀ j, 1 ≤ c j`, there exist
`M, P, C : Fin d → ℕ` (`∀ j, 1 ≤ M j, 1 ≤ P j, 1 ≤ C j`) such that every `r`-coloring of any
off-diagonal `(M, P, C)`-set admits a monochromatic off-diagonal `(m, p, c)`-set. -/
theorem offDiag_multidim_deuber_theorem {d r : ℕ} (m p c : Fin d → ℕ)
    (hp : ∀ j, 1 ≤ p j) (hc : ∀ j, 1 ≤ c j) :
    ∃ (M P C : Fin d → ℕ), (∀ j, 1 ≤ M j) ∧ (∀ j, 1 ≤ P j) ∧ (∀ j, 1 ≤ C j) ∧
      IsPiMPCSetRamsey M P C m p c r := by
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun j ↦ c j, fun _ ↦ le_rfl, fun _ ↦ le_rfl, hc,
      isPiMPCSetRamsey_iff.mpr fun S hS χ ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := hS.nonempty (fun _ ↦ le_rfl) hc
    exact Fin.elim0 (χ ⟨x₀, hx₀⟩)
  obtain ⟨M, P, μ, hM, hP, _, hDeub⟩ :=
    exists_isPiMPCSetRamsey_pos_colors (Nat.pos_of_ne_zero hr0) m p c hp hc
  exact ⟨M, P, fun j ↦ c j ^ μ j, hM, hP, fun j ↦ Nat.one_le_pow (μ j) (c j) (hc j), hDeub⟩

/-- **Infinitary Off-Diagonal Multidimensional Deuber Theorem** on `Fin d → ℕ+`. -/
theorem exists_mono_isPiMPCSet {d : ℕ} {κ : Type*} [Finite κ] (m p c : Fin d → ℕ)
    (hp : ∀ i, 1 ≤ p i) (hc : ∀ i, 1 ≤ c i) (χ : (Fin d → ℕ+) → κ) :
    ∃ (i : κ) (T : Set (Fin d → ℕ+)), IsPiMPCSet m p c T ∧ ∀ x ∈ T, χ x = i := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨M, P, C, _, _, hC, hDeub⟩ := offDiag_multidim_deuber_theorem (r := r) m p c hp hc
  obtain ⟨_, _, S, hS, -⟩ := exists_isPiMPCSet_subset_Icc M P C hC
  obtain ⟨j, T, _, hT, hmono⟩ := (isPiMPCSetRamsey_iff.mp hDeub) S hS (fun x ↦ e (χ x.1))
  exact ⟨e.symm j, T, hT, fun x hx ↦ e.injective (by simpa using hmono x hx)⟩

/-- **Infinitary Diagonal Multidimensional Deuber Theorem** on `Fin d → ℕ+`. -/
theorem exists_mono_isMultiMPCSet {d : ℕ} {κ : Type*} [Finite κ] (m p c : ℕ)
    (hp : 1 ≤ p) (hc : 1 ≤ c) (χ : (Fin d → ℕ+) → κ) :
    ∃ (i : κ) (T : Set (Fin d → ℕ+)), IsMultiMPCSet d m p c T ∧ ∀ x ∈ T, χ x = i :=
  exists_mono_isPiMPCSet (fun _ ↦ m) (fun _ ↦ p) (fun _ ↦ c) (fun _ ↦ hp) (fun _ ↦ hc) χ

end MultiDeuber

end Papers.arxiv_2406_17657
