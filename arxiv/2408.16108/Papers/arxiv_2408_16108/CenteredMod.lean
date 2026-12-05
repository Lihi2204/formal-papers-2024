module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Joux, Karol Węgrzycki, "Improving
   Lagarias-Odlyzko Algorithm For Average-Case Subset Sum: Modular Arithmetic Approach",
   arXiv:2408.16108, https://arxiv.org/abs/2408.16108. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_16108/README.md.
-/

public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Complexity.Problems.SubsetSum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Tactic.OptionMatch
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centered Modular Residues and Deterministic Polynomial-Time Subset Sum Tester

This module formalizes the centered modular residue operator `⟦a⟧_p` (`centeredMod`), the
modular multiplier matrix `M_p` (`multiplierMatrix`), the no-overflow linear system identity,
and the deterministic polynomial-time Subset Sum tester from Joux and Węgrzycki
(`arXiv:2408.16108`, Section 1.1, Section 2, and Section 4).

## Main definitions

* `Papers.arxiv_2408_16108.centeredMod`: the unique integer `⟦a⟧_p` in
  `{-⌈p/2⌉ + 1, …, ⌊p/2⌋}` congruent to `a` modulo `p` (for `p > 0`).
* `Papers.arxiv_2408_16108.multiplierMatrix`: the `n × n` integer matrix `M_p` with entries
  `(M_p)_{i, j} = ⟦μᵢ aⱼ⟧_p`.
* `Papers.arxiv_2408_16108.IsGoodMultipliers`: full rank of `M_p` over `ℚ` together with the
  row `ℓ₁` norm bound `‖(⟦μᵢ a₁⟧_p, …, ⟦μᵢ aₙ⟧_p)‖₁ < p / 2`.
* `Papers.arxiv_2408_16108.HasSubsetSum`: existence of `e ∈ {0, 1}ⁿ` with `∑ eᵢ aᵢ = T`.
* `Papers.arxiv_2408_16108.ModularTesterData` and
  `Papers.arxiv_2408_16108.modularTesterQuery`: deterministic Bareiss-based rational solver
  testing Subset Sum queries `T ∈ ℤ`.

## Main results

* `Papers.arxiv_2408_16108.hasSubsetSum_iff_cslib_mem_SubsetSum`: 1-to-1 bridge to
  `Cslib.Complexity.SubsetSum` on nonnegative inputs.
* `Papers.arxiv_2408_16108.multiplierMatrix_mulVec_int_eq_of_subsetSum`: exact linear system
  `M_p e = (⟦μᵢ T⟧_p)ᵢ` under the row `ℓ₁` norm bound.
* `Papers.arxiv_2408_16108.modularTesterQuery_iff_hasSubsetSum`: exact correctness of the
  deterministic tester for every target `T ∈ ℤ` whenever `IsGoodMultipliers a μ p` holds.
* `Papers.arxiv_2408_16108.modularTesterQuery_computableInPolyTime`: multi-tape Turing
  machine polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`) of the
  deterministic tester via `Cslib.LinearAlgebra.ratSolve_computableInPolyTime`.
-/

public section

namespace Papers.arxiv_2408_16108

open Matrix
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Centered modular residue `⟦a⟧_p` -/

/-- The unique representative `⟦a⟧_p` of `a` modulo `p` in `{-⌈p/2⌉ + 1, …, ⌊p/2⌋}` for `p > 0`
(and `0` when `p = 0`; Section 2 of `arXiv:2408.16108`). -/
def centeredMod (a : ℤ) (p : ℕ) : ℤ :=
  if p = 0 then 0
  else
    let r : ℕ := (a % (p : ℤ)).toNat
    if r ≤ p / 2 then (r : ℤ) else (r : ℤ) - (p : ℤ)

/-- `centeredMod 0 p = 0`. -/
@[simp]
theorem centeredMod_zero (p : ℕ) : centeredMod 0 p = 0 := by
  unfold centeredMod
  split_ifs <;> simp

/-- For `p > 0`, `centeredMod a p` evaluates directly from `a % p`. -/
theorem centeredMod_of_pos {p : ℕ} (hp : 0 < p) (a : ℤ) :
    centeredMod a p =
      if a % (p : ℤ) ≤ (p / 2 : ℕ) then a % (p : ℤ) else a % (p : ℤ) - (p : ℤ) := by
  unfold centeredMod
  have hne : p ≠ 0 := hp.ne'
  have hnn : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a (Nat.cast_ne_zero.mpr hne)
  have hto : (((a % (p : ℤ)).toNat : ℕ) : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg hnn
  simp only [hne, ↓reduceIte]
  split_ifs with h1 h2
  · exact hto
  · exfalso; omega
  · exfalso; omega
  · rw [hto]

/-- `centeredMod a p` is congruent to `a` modulo `p` for `p > 0`. -/
theorem centeredMod_modEq {p : ℕ} (hp : 0 < p) (a : ℤ) : centeredMod a p ≡ a [ZMOD (p : ℤ)] := by
  rw [centeredMod_of_pos hp]
  split_ifs
  · exact Int.mod_modEq a p
  · change (a % (p : ℤ) - (p : ℤ)) % (p : ℤ) = a % (p : ℤ)
    rw [Int.sub_emod_right, Int.emod_emod]

/-- For `p > 0`, `centeredMod a p` lies in `{-⌈p/2⌉ + 1, …, ⌊p/2⌋}`. -/
theorem centeredMod_bounds {p : ℕ} (hp : 0 < p) (a : ℤ) :
    -(((p + 1) / 2 : ℕ) : ℤ) + 1 ≤ centeredMod a p ∧ centeredMod a p ≤ (p / 2 : ℕ) := by
  rw [centeredMod_of_pos hp]
  have hpz : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
  have h0 : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a hpz.ne'
  have hlt : a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos a hpz
  split_ifs with h
  · constructor <;> omega
  · constructor <;> omega

/-- For odd `p`, `|⟦a⟧_p| ≤ ⌊p/2⌋`. -/
theorem abs_centeredMod_le_of_odd {p : ℕ} (hp : Odd p) (a : ℤ) :
    |centeredMod a p| ≤ (p / 2 : ℕ) := by
  obtain ⟨k, rfl⟩ := hp
  have hpos : 0 < 2 * k + 1 := by omega
  obtain ⟨hlo, hhi⟩ := centeredMod_bounds hpos a
  rw [abs_le]
  omega

/-- For odd `p`, `2 * |⟦a⟧_p| < p`, i.e. `|⟦a⟧_p| < p / 2`. -/
theorem two_mul_abs_centeredMod_lt_of_odd {p : ℕ} (hp : Odd p) (a : ℤ) :
    2 * |centeredMod a p| < (p : ℤ) := by
  have hle := abs_centeredMod_le_of_odd hp a
  obtain ⟨k, rfl⟩ := hp
  omega

/-- `centeredMod` depends only on the residue class modulo `p`. -/
theorem centeredMod_congr {a b : ℤ} {p : ℕ} (h : a ≡ b [ZMOD (p : ℤ)]) :
    centeredMod a p = centeredMod b p := by
  unfold centeredMod
  have hmod : a % (p : ℤ) = b % (p : ℤ) := h
  simp only [hmod]

/-- Adding a multiple of `p` does not change `centeredMod`. -/
theorem centeredMod_add_mul (a k : ℤ) (p : ℕ) : centeredMod (a + k * p) p = centeredMod a p := by
  apply centeredMod_congr
  change (a + k * (p : ℤ)) % (p : ℤ) = a % (p : ℤ)
  rw [Int.add_mul_emod_self_right]

/-- Any integer already in `{-⌈p/2⌉ + 1, …, ⌊p/2⌋}` is fixed by `centeredMod · p`. -/
theorem centeredMod_eq_self {p : ℕ} (hp : 0 < p) {x : ℤ}
    (hlo : -(((p + 1) / 2 : ℕ) : ℤ) + 1 ≤ x) (hhi : x ≤ (p / 2 : ℕ)) :
    centeredMod x p = x := by
  rw [centeredMod_of_pos hp]
  by_cases hx : 0 ≤ x
  · have hlt : x < (p : ℤ) := by omega
    rw [Int.emod_eq_of_lt hx hlt]
    simp only [hhi, ↓reduceIte]
  · have hpos : 0 ≤ x + (p : ℤ) := by omega
    have hlt : x + (p : ℤ) < (p : ℤ) := by omega
    have hmod : x % (p : ℤ) = x + (p : ℤ) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt hpos hlt]
    have hnot : ¬ x + (p : ℤ) ≤ (p / 2 : ℕ) := by omega
    rw [hmod]
    simp only [hnot, ↓reduceIte]
    ring

/-- For odd `p`, any integer `x` with `|x| ≤ ⌊p/2⌋` satisfies `⟦x⟧_p = x`. -/
theorem centeredMod_eq_self_of_odd {p : ℕ} (hp : Odd p) {x : ℤ} (hx : |x| ≤ (p / 2 : ℕ)) :
    centeredMod x p = x := by
  obtain ⟨k, rfl⟩ := hp
  rw [abs_le] at hx
  exact centeredMod_eq_self (by omega) (by omega) (by omega)

/-- For odd `p`, any integer `x` with `2 * |x| < p` satisfies `⟦x⟧_p = x`. -/
theorem centeredMod_eq_self_of_two_mul_abs_lt {p : ℕ} (hp : Odd p) {x : ℤ}
    (hx : 2 * |x| < (p : ℤ)) : centeredMod x p = x := by
  apply centeredMod_eq_self_of_odd hp
  obtain ⟨k, rfl⟩ := hp
  omega

/-- Uniqueness of `⟦a⟧_p`: if `x` lies in `{-⌈p/2⌉ + 1, …, ⌊p/2⌋}` and `x ≡ a [ZMOD p]`, then
`x = ⟦a⟧_p`. -/
theorem centeredMod_unique {p : ℕ} (hp : 0 < p) {a x : ℤ}
    (hlo : -(((p + 1) / 2 : ℕ) : ℤ) + 1 ≤ x) (hhi : x ≤ (p / 2 : ℕ))
    (hmod : x ≡ a [ZMOD (p : ℤ)]) : x = centeredMod a p := by
  rw [← centeredMod_eq_self hp hlo hhi]
  exact centeredMod_congr hmod

/-- Characterization of equality of centered residues modulo `p > 0`. -/
theorem centeredMod_eq_iff {p : ℕ} (hp : 0 < p) {a b : ℤ} :
    centeredMod a p = centeredMod b p ↔ a ≡ b [ZMOD (p : ℤ)] := by
  constructor
  · intro h
    exact (centeredMod_modEq hp a).symm.trans (h ▸ centeredMod_modEq hp b)
  · exact centeredMod_congr

/-- For `p > 0`, `⟦a⟧_p = 0` iff `p ∣ a`. -/
theorem centeredMod_eq_zero_iff {p : ℕ} (hp : 0 < p) {a : ℤ} :
    centeredMod a p = 0 ↔ (p : ℤ) ∣ a := by
  rw [← centeredMod_zero p, centeredMod_eq_iff hp, Int.modEq_zero_iff_dvd]

/-- For odd `p`, `⟦-a⟧_p = -⟦a⟧_p`. -/
theorem centeredMod_neg_of_odd {p : ℕ} (hp : Odd p) (a : ℤ) :
    centeredMod (-a) p = -centeredMod a p := by
  have hp0 : 0 < p := by obtain ⟨k, rfl⟩ := hp; omega
  have h1 : |-centeredMod a p| ≤ (p / 2 : ℕ) := by
    rw [abs_neg]
    exact abs_centeredMod_le_of_odd hp a
  have hmod : -centeredMod a p ≡ -a [ZMOD (p : ℤ)] := (centeredMod_modEq hp0 a).neg
  rw [← centeredMod_eq_self_of_odd hp h1]
  exact centeredMod_congr hmod.symm

/-! ### Subset Sum and the multiplier matrix `M_p` -/

/-- `HasSubsetSum a T` holds iff there exist `e₁, …, eₙ ∈ {0, 1}` with `∑ᵢ eᵢ aᵢ = T`. -/
def HasSubsetSum {n : ℕ} (a : Fin n → ℤ) (T : ℤ) : Prop :=
  ∃ e : Fin n → Bool, ∑ i, (if e i then a i else 0) = T

/-- Helper: bridge from a sublist of `l.map f` to a subset of indices. -/
private theorem sublist_map_iff_exists_mask {α β : Type*} (l : List α) (f : α → β) (s : List β) :
    List.Sublist s (l.map f) ↔ ∃ t : List (α × Bool), t.map Prod.fst = l ∧
      s = (t.filter Prod.snd).map (fun p ↦ f p.1) := by
  induction l generalizing s with
  | nil =>
    simp only [List.map_nil, List.sublist_nil]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      cases t with
      | nil => rfl
      | cons _ _ => simp at ht
  | cons x xs ih =>
    simp only [List.map_cons]
    constructor
    · intro h
      cases h with
      | cons _ hsub =>
        obtain ⟨t, ht, hs⟩ := (ih s).mp hsub
        exact ⟨(x, false) :: t, by simp [ht], by simpa using hs⟩
      | cons_cons _ hsub =>
        rename_i s'
        obtain ⟨t, ht, hs⟩ := (ih s').mp hsub
        exact ⟨(x, true) :: t, by simp [ht], by simp [hs]⟩
    · rintro ⟨t, ht, rfl⟩
      cases t with
      | nil => simp at ht
      | cons p ts =>
        simp only [List.map_cons, List.cons.injEq] at ht
        rcases p with ⟨y, b⟩
        rcases ht with ⟨rfl, ht'⟩
        have hsub : List.Sublist ((ts.filter Prod.snd).map fun q ↦ f q.1) (xs.map f) :=
          (ih _).mpr ⟨ts, ht', rfl⟩
        cases b
        · change List.Sublist ((List.filter Prod.snd ((y, false) :: ts)).map fun q ↦ f q.1)
            (f y :: xs.map f)
          simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte]
          exact List.Sublist.cons _ hsub
        · change List.Sublist ((List.filter Prod.snd ((y, true) :: ts)).map fun q ↦ f q.1)
            (f y :: xs.map f)
          simp only [List.filter_cons, ↓reduceIte, List.map_cons]
          exact List.Sublist.cons_cons _ hsub

/-- Bridge between `HasSubsetSum` on nonnegative integer weights and upstream
`Cslib.Complexity.SubsetSum`. -/
theorem hasSubsetSum_iff_cslib_mem_SubsetSum {n : ℕ} (a : Fin n → ℕ) (T : ℕ) :
    HasSubsetSum (fun i ↦ (a i : ℤ)) (T : ℤ) ↔
      (⟨List.ofFn a, T⟩ : Cslib.Complexity.SubsetSumInstance) ∈ Cslib.Complexity.SubsetSum := by
  rw [HasSubsetSum, Cslib.Complexity.mem_SubsetSum_iff_sublist]
  have hof : List.ofFn a = (List.finRange n).map a := List.ofFn_eq_map
  constructor
  · rintro ⟨e, he⟩
    have hnat : ∑ i : Fin n, (if e i then a i else 0) = T := by
      have hcast : ((∑ i : Fin n, (if e i then a i else 0) : ℕ) : ℤ) = (T : ℤ) := by
        simpa [apply_ite] using he
      exact Int.ofNat.inj hcast
    refine ⟨((List.finRange n).filter e).map a, ?_, ?_⟩
    · dsimp only
      rw [hof]
      exact (List.filter_sublist).map a
    · dsimp only
      rw [← hnat, Fin.sum_univ_def]
      have hsum : ∀ l : List (Fin n),
          ((l.filter e).map a).sum = (l.map fun i ↦ if e i then a i else 0).sum := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          cases h : e x
          · simp [List.filter_cons_of_neg, h, ih]
          · simp [List.filter_cons_of_pos, h, ih]
      exact hsum (List.finRange n)
  · rintro ⟨s, hs, hsum⟩
    dsimp only at hs hsum
    rw [hof, sublist_map_iff_exists_mask] at hs
    rcases hs with ⟨t, ht, rfl⟩
    have hlen : t.length = n := by
      have := congrArg List.length ht
      simpa using this
    let e : Fin n → Bool := fun i ↦ (t[i.val]'(hlen.symm ▸ i.isLt)).2
    refine ⟨e, ?_⟩
    have hnat : ∑ i : Fin n, (if e i then a i else 0) = T := by
      rw [← hsum, Fin.sum_univ_def]
      have hrec : ∀ u : List (Fin n × Bool),
          ((u.filter Prod.snd).map fun p ↦ a p.1).sum =
            (u.map fun p ↦ if p.2 then a p.1 else 0).sum := by
        intro u
        induction u with
        | nil => rfl
        | cons p us ih =>
          rcases p with ⟨i, b⟩
          cases b <;> simp [ih]
      rw [hrec]
      congr 1
      apply List.ext_getElem (by simp [hlen])
      intro k hk₁ hk₂
      have hkn : k < n := by simpa using hk₁
      have hfst : (t[k]'(hlen.symm ▸ hkn)).1 = ⟨k, hkn⟩ := by
        have hk' := congrArg (fun l ↦ l[k]?) ht
        have hlen_fin : k < (List.finRange n).length := by simp [hkn]
        rw [List.getElem?_map, List.getElem?_eq_getElem (hlen.symm ▸ hkn),
          List.getElem?_eq_getElem hlen_fin, List.getElem_finRange] at hk'
        simpa using hk'
      simp [e, hfst]
    have hcast : ((∑ i : Fin n, (if e i then a i else 0) : ℕ) : ℤ) = (T : ℤ) :=
      congrArg Nat.cast hnat
    simpa [apply_ite] using hcast

/-- The `n × n` integer multiplier matrix `M_p` with `(M_p)_{i, j} = ⟦μᵢ aⱼ⟧_p`
(Theorem 1.2 / `thm:multipliers` of `arXiv:2408.16108`). -/
def multiplierMatrix {n : ℕ} (a μ : Fin n → ℤ) (p : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ centeredMod (μ i * a j) p

/-- The `ℓ₁` norm of an integer vector `v : Fin n → ℤ`, `∑ⱼ |vⱼ|`. -/
def rowL1Norm {n : ℕ} (v : Fin n → ℤ) : ℤ :=
  ∑ j, |v j|

/-- Formula for `rowL1Norm` as a sum of absolute values. -/
theorem rowL1Norm_eq {n : ℕ} (v : Fin n → ℤ) : rowL1Norm v = ∑ j, |v j| := by
  rfl

/-- Each entry of `v` has absolute value at most `rowL1Norm v`. -/
theorem abs_le_rowL1Norm {n : ℕ} (v : Fin n → ℤ) (j : Fin n) : |v j| ≤ rowL1Norm v := by
  unfold rowL1Norm
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (v i)) (Finset.mem_univ j)

/-- Nonnegativity of `rowL1Norm`. -/
theorem rowL1Norm_nonneg {n : ℕ} (v : Fin n → ℤ) : 0 ≤ rowL1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Entrywise evaluation of `multiplierMatrix`. -/
@[simp]
theorem multiplierMatrix_apply {n : ℕ} (a μ : Fin n → ℤ) (p : ℕ) (i j : Fin n) :
    multiplierMatrix a μ p i j = centeredMod (μ i * a j) p := by
  simp [multiplierMatrix]

/-- Condition of Theorem 1.2 (`thm:multipliers`): the multiplier matrix `M_p` has full rank over
`ℚ` and every row has `ℓ₁` norm strictly less than `p / 2`. -/
structure IsGoodMultipliers {n : ℕ} (a μ : Fin n → ℤ) (p : ℕ) : Prop where
  /-- `M_p` has full rank over `ℚ` (nonzero determinant). -/
  fullRank : ((multiplierMatrix a μ p).map (Int.castRingHom ℚ)).det ≠ 0
  /-- Every row of `M_p` has `ℓ₁` norm strictly less than `p / 2`, i.e. `2 * ‖rowᵢ‖₁ < p`. -/
  rowL1LtHalf : ∀ i : Fin n, 2 * rowL1Norm (multiplierMatrix a μ p i) < (p : ℤ)

private theorem int_modEq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : (∑ i ∈ s, f i) ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- No-overflow modular identity (Section 1.1 & Section 4, proof of Theorem 1.1): if `p` is odd,
every row of `M_p` has `ℓ₁` norm `< p / 2`, and `∑ⱼ eⱼ aⱼ = T` with `e ∈ {0, 1}ⁿ`, then
`M_p e = (⟦μ₁ T⟧_p, …, ⟦μₙ T⟧_p)ᵀ` as an exact equation in `ℤⁿ`. -/
theorem multiplierMatrix_mulVec_int_eq_of_subsetSum {n : ℕ} {a μ : Fin n → ℤ} {p : ℕ}
    (hp : Odd p) (hl1 : ∀ i : Fin n, 2 * rowL1Norm (multiplierMatrix a μ p i) < (p : ℤ))
    {e : Fin n → Bool} {T : ℤ} (he : ∑ j, (if e j then a j else 0) = T) :
    (multiplierMatrix a μ p).mulVec (fun j ↦ if e j then (1 : ℤ) else 0) =
      fun i ↦ centeredMod (μ i * T) p := by
  have hp0 : 0 < p := by obtain ⟨k, rfl⟩ := hp; omega
  ext i
  simp only [Matrix.mulVec, dotProduct, multiplierMatrix_apply, mul_ite, mul_one, mul_zero]
  have hmod :
      (∑ j : Fin n, if e j then centeredMod (μ i * a j) p else 0) ≡
        μ i * T [ZMOD (p : ℤ)] := by
    calc
      (∑ j : Fin n, if e j then centeredMod (μ i * a j) p else 0)
        ≡ ∑ j : Fin n, if e j then μ i * a j else 0 [ZMOD (p : ℤ)] := by
          refine int_modEq_sum fun j _ ↦ ?_
          split_ifs
          · exact centeredMod_modEq hp0 (μ i * a j)
          · rfl
      _ = μ i * ∑ j : Fin n, if e j then a j else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
      _ = μ i * T := by rw [he]
  have habs :
      |∑ j : Fin n, if e j then centeredMod (μ i * a j) p else 0| ≤
        rowL1Norm (multiplierMatrix a μ p i) := by
    calc
      |∑ j : Fin n, if e j then centeredMod (μ i * a j) p else 0|
        ≤ ∑ j : Fin n, |if e j then centeredMod (μ i * a j) p else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, |centeredMod (μ i * a j) p| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs
          · exact le_rfl
          · simp
      _ = rowL1Norm (multiplierMatrix a μ p i) := by simp [rowL1Norm]
  have hlt : 2 * |∑ j : Fin n, if e j then centeredMod (μ i * a j) p else 0| < (p : ℤ) := by
    linarith [hl1 i]
  rw [← centeredMod_eq_self_of_two_mul_abs_lt hp hlt]
  exact centeredMod_congr hmod

/-- Rational version of the no-overflow identity: `M_p *ᵥ e = (⟦μᵢ T⟧_p)ᵢ` over `ℚ`. -/
theorem multiplierMatrix_mulVec_rat_eq_of_subsetSum {n : ℕ} {a μ : Fin n → ℤ} {p : ℕ}
    (hp : Odd p) (hl1 : ∀ i : Fin n, 2 * rowL1Norm (multiplierMatrix a μ p i) < (p : ℤ))
    {e : Fin n → Bool} {T : ℤ} (he : ∑ j, (if e j then a j else 0) = T) :
    ((multiplierMatrix a μ p).map (Int.castRingHom ℚ)).mulVec
      (fun j ↦ if e j then (1 : ℚ) else 0) = fun i ↦ (centeredMod (μ i * T) p : ℚ) := by
  have hint := multiplierMatrix_mulVec_int_eq_of_subsetSum hp hl1 he
  ext i
  have hi := congr_fun hint i
  have hcast :
      (((multiplierMatrix a μ p).mulVec (fun j ↦ if e j then (1 : ℤ) else 0) i : ℤ) : ℚ) =
        (centeredMod (μ i * T) p : ℚ) := congrArg Int.cast hi
  simpa [Matrix.mulVec, dotProduct, apply_ite] using hcast

/-- Uniqueness of the Subset Sum solution whenever `IsGoodMultipliers a μ p` holds: if `M_p x = t_p`
and `e` solves Subset Sum for `T`, then `x = e` (as rational `0/1` vectors). -/
theorem eq_of_multiplierMatrix_mulVec_eq {n : ℕ} {a μ : Fin n → ℤ} {p : ℕ}
    (hp : Odd p) (hgood : IsGoodMultipliers a μ p)
    {e : Fin n → Bool} {T : ℤ} (he : ∑ j, (if e j then a j else 0) = T)
    {x : Fin n → ℚ}
    (hx : ((multiplierMatrix a μ p).map (Int.castRingHom ℚ)).mulVec x =
      fun i ↦ (centeredMod (μ i * T) p : ℚ)) :
    x = fun j ↦ if e j then (1 : ℚ) else 0 := by
  let Mq := (multiplierMatrix a μ p).map (Int.castRingHom ℚ)
  have hmul : Mq.mulVec x = Mq.mulVec (fun j ↦ if e j then (1 : ℚ) else 0) :=
    hx.trans (multiplierMatrix_mulVec_rat_eq_of_subsetSum hp hgood.rowL1LtHalf he).symm
  have hunit : IsUnit Mq.det := isUnit_iff_ne_zero.mpr hgood.fullRank
  have hinv : Mq⁻¹ * Mq = 1 := Matrix.nonsing_inv_mul Mq hunit
  calc
    x = (1 : Matrix (Fin n) (Fin n) ℚ).mulVec x := (Matrix.one_mulVec x).symm
    _ = (Mq⁻¹ * Mq).mulVec x := by rw [hinv]
    _ = Mq⁻¹.mulVec (Mq.mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = Mq⁻¹.mulVec (Mq.mulVec (fun j ↦ if e j then (1 : ℚ) else 0)) := by rw [hmul]
    _ = (Mq⁻¹ * Mq).mulVec (fun j ↦ if e j then (1 : ℚ) else 0) :=
        Matrix.mulVec_mulVec _ _ _
    _ = (1 : Matrix (Fin n) (Fin n) ℚ).mulVec (fun j ↦ if e j then (1 : ℚ) else 0) := by
        rw [hinv]
    _ = fun j ↦ if e j then (1 : ℚ) else 0 := Matrix.one_mulVec _

/-! ### Deterministic polynomial-time Subset Sum tester via Bareiss elimination -/

/-- Preprocessed data for the deterministic modular Subset Sum tester: weights `a`, odd prime
modulus `p`, and multipliers `μ`. -/
@[ext]
structure ModularTesterData where
  /-- Input integers `a₁, …, aₙ`. -/
  weights : List ℤ
  /-- Odd prime modulus `p`. -/
  modulus : ℕ
  /-- Multipliers `μ₁, …, μₙ`. -/
  multipliers : List ℤ

/-- Construct `ModularTesterData` from fixed-dimension functions `a, μ : Fin n → ℤ`. -/
def ModularTesterData.ofFin {n : ℕ} (a μ : Fin n → ℤ) (p : ℕ) : ModularTesterData :=
  ⟨List.ofFn a, p, List.ofFn μ⟩

/-- Binary multi-tape Turing machine encoding of `ModularTesterData`. -/
def ModularTesterData.enc : ModularTesterData ↪ List Bool :=
  ⟨fun d ↦ encPair (encList encIntBin) (encPair encNat (encList encIntBin))
      (d.weights, (d.modulus, d.multipliers)), by
    intro d₁ d₂ h
    have h' := (encPair (encList encIntBin) (encPair encNat (encList encIntBin))).injective h
    rcases d₁ with ⟨w₁, m₁, μ₁⟩
    rcases d₂ with ⟨w₂, m₂, μ₂⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl⟩
    rfl⟩

/-- The `n × n` rational table representing `M_p` for `ModularTesterData`. -/
def modularTesterTable (d : ModularTesterData) : Cslib.LinearAlgebra.RatTable :=
  let n := d.weights.length
  ⟨n, n, (List.range n).map fun i ↦
    let μi := d.multipliers.getD i 0
    (List.range n).map fun j ↦ (centeredMod (μi * d.weights.getD j 0) d.modulus : ℚ)⟩

/-- The target vector `t_p = (⟦μ₁ T⟧_p, …, ⟦μₙ T⟧_p)` as a rational list. -/
def modularTesterRhs (d : ModularTesterData) (T : ℤ) : List ℚ :=
  (List.range d.weights.length).map fun i ↦
    (centeredMod (d.multipliers.getD i 0 * T) d.modulus : ℚ)

/-- Check that a rational candidate list `x` of length `n` lies in `{0, 1}ⁿ` and satisfies
`∑ᵢ xᵢ aᵢ = T`. -/
def checkBinarySolution (weights : List ℤ) (T : ℤ) (x : List ℚ) : Bool :=
  decide (x.length = weights.length) &&
    x.all (fun q ↦ decide (q = 0) || decide (q = 1)) &&
    decide (((List.range weights.length).map fun i ↦
      if decide (x.getD i 0 = 1) then weights.getD i 0 else 0).sum = T)

/-- Helper checking an optional rational solution returned by the linear solver. -/
private def checkOptionalBinarySolution (weights : List ℤ) (T : ℤ) (sol : Option (List ℚ)) : Bool :=
  sol.elim false (checkBinarySolution weights T)

/-- Deterministic Subset Sum tester (Section 1.1 & Section 4, proof of Theorem 1.1): given
preprocessed data `(a, p, μ)` and any target `T ∈ ℤ`, solves `M_p e = t_p` over `ℚ` using exact
Bareiss elimination (`Cslib.LinearAlgebra.ratSolve`) and verifies `e ∈ {0, 1}ⁿ` and
`∑ eᵢ aᵢ = T`. -/
def modularTesterQuery (d : ModularTesterData) (T : ℤ) : Bool :=
  checkOptionalBinarySolution d.weights T
    (Cslib.LinearAlgebra.ratSolve ⟨modularTesterTable d, modularTesterRhs d T⟩).solution

private theorem list_sum_map_range_eq_fin_sum {n : ℕ} {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro k hk₁ hk₂
  simp

/-- Soundness and completeness of `modularTesterQuery` for every `T ∈ ℤ`: whenever `p` is odd and
`IsGoodMultipliers a μ p` holds, the deterministic tester decides `HasSubsetSum a T` exactly. -/
theorem modularTesterQuery_iff_hasSubsetSum {n : ℕ} {a μ : Fin n → ℤ} {p : ℕ}
    (hp : Odd p) (hgood : IsGoodMultipliers a μ p) (T : ℤ) :
    modularTesterQuery (ModularTesterData.ofFin a μ p) T = true ↔ HasSubsetSum a T := by
  let d := ModularTesterData.ofFin a μ p
  let sys : Cslib.LinearAlgebra.LinearSystemInput :=
    ⟨modularTesterTable d, modularTesterRhs d T⟩
  have hspec := Cslib.LinearAlgebra.ratSolve_spec sys
  have hrows : sys.matrix.numRows = n := by
    simp [sys, modularTesterTable, d, ModularTesterData.ofFin]
  have hcols : sys.matrix.numCols = n := by
    simp [sys, modularTesterTable, d, ModularTesterData.ofFin]
  have hmat : ∀ (i : Fin sys.matrix.numRows) (j : Fin sys.matrix.numCols),
      sys.matrix.toMatrix i j =
        (multiplierMatrix a μ p ⟨i.val, hrows ▸ i.isLt⟩ ⟨j.val, hcols ▸ j.isLt⟩ : ℚ) := by
    intro i j
    have hi : i.val < n := hrows ▸ i.isLt
    have hj : j.val < n := hcols ▸ j.isLt
    rw [Cslib.RowTable.toMatrix_apply, Cslib.RowTable.entry]
    simp only [sys, modularTesterTable, d, ModularTesterData.ofFin, List.length_ofFn,
      multiplierMatrix_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, List.getElem?_range hj, List.getElem?_ofFn, hi, hj, ↓reduceDIte,
      Option.map_some, Option.getD_some]
  have hrhs : ∀ (i : Fin sys.matrix.numRows),
      sys.rhs.getD i.val 0 = (centeredMod (μ ⟨i.val, hrows ▸ i.isLt⟩ * T) p : ℚ) := by
    intro i
    have hi : i.val < n := hrows ▸ i.isLt
    simp only [sys, modularTesterRhs, d, ModularTesterData.ofFin, List.length_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, List.getElem?_ofFn, hi,
      ↓reduceDIte, Option.map_some, Option.getD_some]
  constructor
  · intro hq
    unfold modularTesterQuery checkOptionalBinarySolution at hq
    change (Cslib.LinearAlgebra.ratSolve sys).solution.elim false
      (checkBinarySolution d.weights T) = true at hq
    cases hsol : (Cslib.LinearAlgebra.ratSolve sys).solution with
    | none => simp [hsol] at hq
    | some x =>
      rw [hsol] at hq
      simp only [Option.elim_some, checkBinarySolution, Bool.and_eq_true, decide_eq_true_eq] at hq
      rcases hq with ⟨⟨_, _⟩, hsum⟩
      refine ⟨fun i ↦ decide (x.getD i.val 0 = 1), ?_⟩
      have hlen : d.weights.length = n := by simp [d, ModularTesterData.ofFin]
      rw [← hsum, hlen, list_sum_map_range_eq_fin_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [d, ModularTesterData.ofFin, List.getD_eq_getElem?_getD, i.isLt]
  · rintro ⟨e, he⟩
    have hex : ∃ x : Fin sys.matrix.numCols → ℚ,
        sys.matrix.toMatrix *ᵥ x = fun i : Fin sys.matrix.numRows ↦ sys.rhs.getD i.val 0 := by
      refine ⟨fun j ↦ if e ⟨j.val, hcols ▸ j.isLt⟩ then 1 else 0, ?_⟩
      ext i
      have hrat := congr_fun (multiplierMatrix_mulVec_rat_eq_of_subsetSum hp hgood.rowL1LtHalf he)
        ⟨i.val, hrows ▸ i.isLt⟩
      rw [hrhs i, ← hrat]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast]
      refine Finset.sum_equiv (Fin.castOrderIso hcols).toEquiv (by simp) fun j _ ↦ ?_
      rw [hmat i j]
      rfl
    cases hsol : (Cslib.LinearAlgebra.ratSolve sys).solution with
    | none =>
      exact absurd hex (hspec.2.mp hsol)
    | some x =>
      have ⟨hxlen, hxmul⟩ := hspec.1 x hsol
      let xFin : Fin n → ℚ := fun j ↦ x.getD j.val 0
      have hxFin_mul :
          ((multiplierMatrix a μ p).map (Int.castRingHom ℚ)).mulVec xFin =
            fun i ↦ (centeredMod (μ i * T) p : ℚ) := by
        ext i
        have hi := congr_fun hxmul ⟨i.val, hrows.symm ▸ i.isLt⟩
        rw [hrhs ⟨i.val, hrows.symm ▸ i.isLt⟩] at hi
        rw [← hi]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, xFin]
        refine Finset.sum_equiv (Fin.castOrderIso hcols).symm.toEquiv (by simp) fun j _ ↦ ?_
        have hmj := hmat ⟨i.val, hrows.symm ▸ i.isLt⟩ ((Fin.castOrderIso hcols).symm.toEquiv j)
        rw [hmj]
        simp
      have hxeq := eq_of_multiplierMatrix_mulVec_eq hp hgood he hxFin_mul
      unfold modularTesterQuery checkOptionalBinarySolution
      change (Cslib.LinearAlgebra.ratSolve sys).solution.elim false
        (checkBinarySolution d.weights T) = true
      rw [hsol]
      simp only [Option.elim_some, checkBinarySolution, Bool.and_eq_true, List.all_eq_true,
        Bool.or_eq_true, decide_eq_true_eq]
      have hlen_w : d.weights.length = n := by simp [d, ModularTesterData.ofFin]
      have hlen_x : x.length = n := hxlen.trans hcols
      refine ⟨⟨hlen_x.trans hlen_w.symm, ?_⟩, ?_⟩
      · intro q hq
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
        have hkn : k < n := hlen_x ▸ hk
        have hget : x[k] = xFin ⟨k, hkn⟩ := by
          simp [xFin, List.getD_eq_getElem?_getD, hk]
        rw [hget, hxeq]
        cases e ⟨k, hkn⟩ <;> simp
      · rw [hlen_w, ← he, list_sum_map_range_eq_fin_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hxi : x.getD i.val 0 = if e i then (1 : ℚ) else 0 := congr_fun hxeq i
        simp only [hxi, d, ModularTesterData.ofFin, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          i.isLt, ↓reduceDIte, Option.getD_some]
        cases e i <;> simp

/-! ### Polynomial-time computability of `modularTesterQuery` -/

section PolyTime

open scoped Cslib.LinearAlgebra.RatTable Cslib.LinearAlgebra.LinearSystemInput
  Cslib.LinearAlgebra.LinearSolveResult

private theorem modularTesterData_unpack_poly :
    ComputableInPolyTime (fun d : ModularTesterData ↦ (d.weights, (d.modulus, d.multipliers)))
      ModularTesterData.enc (encPair (encList encIntBin) (encPair encNat (encList encIntBin))) :=
  of_eq (f := fun d : ModularTesterData ↦ (d.weights, (d.modulus, d.multipliers))) fun _ ↦ rfl

@[fun_prop]
private theorem modularTesterData_weights_poly {α : Type} {enc : α ↪ List Bool}
    {f : α → ModularTesterData} (hf : ComputableInPolyTime f enc ModularTesterData.enc) :
    ComputableInPolyTime (fun x ↦ (f x).weights) enc (encList encIntBin) :=
  ((fst _ _).comp modularTesterData_unpack_poly).comp hf

@[fun_prop]
private theorem modularTesterData_modulus_poly {α : Type} {enc : α ↪ List Bool}
    {f : α → ModularTesterData} (hf : ComputableInPolyTime f enc ModularTesterData.enc) :
    ComputableInPolyTime (fun x ↦ (f x).modulus) enc encNat :=
  (((fst _ _).comp (snd _ _)).comp modularTesterData_unpack_poly).comp hf

@[fun_prop]
private theorem modularTesterData_multipliers_poly {α : Type} {enc : α ↪ List Bool}
    {f : α → ModularTesterData} (hf : ComputableInPolyTime f enc ModularTesterData.enc) :
    ComputableInPolyTime (fun x ↦ (f x).multipliers) enc (encList encIntBin) :=
  (((snd _ _).comp (snd _ _)).comp modularTesterData_unpack_poly).comp hf

/-- `centeredMod` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem centeredMod_computableInPolyTime :
    ComputableInPolyTime (fun p : ℤ × ℕ ↦ centeredMod p.1 p.2)
      (encPair encIntBin encNat) encIntBin := by
  have hcond0 : ComputableInPolyTime (fun p : ℤ × ℕ ↦ decide (p.2 = 0))
      (encPair encIntBin encNat) encBool :=
    decide_eq' (snd encIntBin encNat) (const (0 : ℕ))
  have hr : ComputableInPolyTime (fun p : ℤ × ℕ ↦ (p.1 % (p.2 : ℤ)).toNat)
      (encPair encIntBin encNat) encNat := intBin_emodNat
  have hhalf : ComputableInPolyTime (fun p : ℤ × ℕ ↦ p.2 / 2)
      (encPair encIntBin encNat) encNat :=
    binary_div' (snd encIntBin encNat) (const (2 : ℕ))
  have hle : ComputableInPolyTime (fun p : ℤ × ℕ ↦ decide ((p.1 % (p.2 : ℤ)).toNat ≤ p.2 / 2))
      (encPair encIntBin encNat) encBool := by
    have hlt : ComputableInPolyTime (fun p : ℤ × ℕ ↦ decide (p.2 / 2 < (p.1 % (p.2 : ℤ)).toNat))
        (encPair encIntBin encNat) encBool := binary_lt' hhalf hr
    exact (bool_not.comp hlt).of_enc_eq fun p ↦ by
      congr 1
      change decide ((p.1 % (p.2 : ℤ)).toNat ≤ p.2 / 2) =
        !decide (p.2 / 2 < (p.1 % (p.2 : ℤ)).toNat)
      by_cases h : (p.1 % (p.2 : ℤ)).toNat ≤ p.2 / 2
      · have hnot : ¬ (p.2 / 2 < (p.1 % (p.2 : ℤ)).toNat) := Nat.not_lt.mpr h
        simp only [h, hnot, decide_true, decide_false, Bool.not_false]
      · have hgt : p.2 / 2 < (p.1 % (p.2 : ℤ)).toNat := Nat.lt_of_not_ge h
        simp only [h, hgt, decide_true, decide_false, Bool.not_true]
  have hposBranch : ComputableInPolyTime (fun p : ℤ × ℕ ↦ (((p.1 % (p.2 : ℤ)).toNat : ℕ) : ℤ))
      (encPair encIntBin encNat) encIntBin := intBin_natCast.comp hr
  have hnegBranch : ComputableInPolyTime
      (fun p : ℤ × ℕ ↦ (((p.1 % (p.2 : ℤ)).toNat : ℕ) : ℤ) - (p.2 : ℤ))
      (encPair encIntBin encNat) encIntBin :=
    intBin_sub' hposBranch (intBin_natCast.comp (snd encIntBin encNat))
  have hinner := hle.ite hposBranch hnegBranch
  have hfull := hcond0.ite (const (0 : ℤ)) hinner
  exact hfull.of_enc_eq fun p ↦ by
    unfold centeredMod
    simp only [decide_eq_true_eq]

private theorem modularTesterTable_computableInPolyTime :
    ComputableInPolyTime modularTesterTable ModularTesterData.enc
      Cslib.LinearAlgebra.RatTable.enc := by
  have hrows : ComputableInPolyTime
      (fun d : ModularTesterData ↦ (modularTesterTable d).rows)
      ModularTesterData.enc (encList (encList encRat)) := by
    unfold modularTesterTable
    dsimp only
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    have hprod : ComputableInPolyTime
        (fun x : (ModularTesterData × ℕ) × ℕ ↦
          x.1.1.multipliers.getD x.1.2 0 * x.1.1.weights.getD x.2 0)
        (encPair (encPair ModularTesterData.enc encUnary) encUnary) encIntBin := by
      fun_prop
    exact rat_intCast.comp (centeredMod_computableInPolyTime.comp (hprod.prod (by fun_prop)))
  have heq : modularTesterTable = fun d : ModularTesterData ↦
      Cslib.RowTable.mk d.weights.length d.weights.length (modularTesterTable d).rows := by
    funext d; rfl
  rw [heq]
  fun_prop

private theorem modularTesterRhs_computableInPolyTime :
    ComputableInPolyTime (fun p : ModularTesterData × ℤ ↦ modularTesterRhs p.1 p.2)
      (encPair ModularTesterData.enc encIntBin) (encList encRat) := by
  unfold modularTesterRhs
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  have hmul : ComputableInPolyTime
      (fun x : (ModularTesterData × ℤ) × ℕ ↦ x.1.1.multipliers.getD x.2 0 * x.1.2)
      (encPair (encPair ModularTesterData.enc encIntBin) encUnary) encIntBin := by
    fun_prop
  exact rat_intCast.comp (centeredMod_computableInPolyTime.comp (hmul.prod (by fun_prop)))

private theorem checkBinarySolution_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (List ℤ × ℤ) × List ℚ ↦ checkBinarySolution p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encIntBin) encIntBin) (encList encRat)) encBool := by
  let E := encPair (encPair (encList encIntBin) encIntBin) (encList encRat)
  have hw : ComputableInPolyTime (fun p : (List ℤ × ℤ) × List ℚ ↦ p.1.1) E (encList encIntBin) :=
    (fst (encList encIntBin) encIntBin).comp
      (fst (encPair (encList encIntBin) encIntBin) (encList encRat))
  have hT : ComputableInPolyTime (fun p : (List ℤ × ℤ) × List ℚ ↦ p.1.2) E encIntBin :=
    (snd (encList encIntBin) encIntBin).comp
      (fst (encPair (encList encIntBin) encIntBin) (encList encRat))
  have hx : ComputableInPolyTime (fun p : (List ℤ × ℤ) × List ℚ ↦ p.2) E (encList encRat) :=
    snd (encPair (encList encIntBin) encIntBin) (encList encRat)
  have hlenW : ComputableInPolyTime (fun p : (List ℤ × ℤ) × List ℚ ↦ p.1.1.length) E encUnary :=
    (by fun_prop : ComputableInPolyTime (List.length (α := ℤ)) (encList encIntBin) encUnary).comp hw
  have hlenX : ComputableInPolyTime (fun p : (List ℤ × ℤ) × List ℚ ↦ p.2.length) E encUnary :=
    (by fun_prop : ComputableInPolyTime (List.length (α := ℚ)) (encList encRat) encUnary).comp hx
  have hlenEq : ComputableInPolyTime
      (fun p : (List ℤ × ℤ) × List ℚ ↦ decide (p.2.length = p.1.1.length)) E encBool :=
    unary_eq' hlenX hlenW
  have h01 : ComputableInPolyTime
      (fun p : (List ℤ × ℤ) × List ℚ ↦ p.2.all fun q ↦ decide (q = 0) || decide (q = 1))
      E encBool := by
    refine allWithInput hx ?_
    have h0 : ComputableInPolyTime (fun y : ((List ℤ × ℤ) × List ℚ) × ℚ ↦ decide (y.2 = 0))
        (encPair E encRat) encBool := rat_isZero.comp (snd E encRat)
    have h1 : ComputableInPolyTime (fun y : ((List ℤ × ℤ) × List ℚ) × ℚ ↦ decide (y.2 = 1))
        (encPair E encRat) encBool := rat_eq' (snd E encRat) (const (1 : ℚ))
    exact bool_or' h0 h1
  have hsumList : ComputableInPolyTime
      (fun p : (List ℤ × ℤ) × List ℚ ↦
        ((List.range p.1.1.length).map fun i ↦
          if decide (p.2.getD i 0 = 1) then p.1.1.getD i 0 else 0).sum)
      E encIntBin := by
    refine intBin_sum.comp (mapWithInput (unary_range' hlenW) ?_)
    have hxi : ComputableInPolyTime
        (fun y : ((List ℤ × ℤ) × List ℚ) × ℕ ↦ y.1.2.getD y.2 0)
        (encPair E encUnary) encRat :=
      listGetDWithInput (hx.comp (fst E encUnary)) (snd E encUnary) (0 : ℚ)
    have hcond : ComputableInPolyTime
        (fun y : ((List ℤ × ℤ) × List ℚ) × ℕ ↦ decide (y.1.2.getD y.2 0 = 1))
        (encPair E encUnary) encBool :=
      rat_eq' hxi (const (1 : ℚ))
    have hwi : ComputableInPolyTime
        (fun y : ((List ℤ × ℤ) × List ℚ) × ℕ ↦ y.1.1.1.getD y.2 0)
        (encPair E encUnary) encIntBin :=
      listGetDWithInput (hw.comp (fst E encUnary)) (snd E encUnary) (0 : ℤ)
    exact hcond.ite hwi (const (0 : ℤ))
  have hsumEq : ComputableInPolyTime
      (fun p : (List ℤ × ℤ) × List ℚ ↦
        decide (((List.range p.1.1.length).map fun i ↦
          if decide (p.2.getD i 0 = 1) then p.1.1.getD i 0 else 0).sum = p.1.2))
      E encBool :=
    decide_eq' hsumList hT
  exact (bool_and.comp ((bool_and.comp (hlenEq.prod h01)).prod hsumEq)).of_enc_eq fun p ↦ by
    unfold checkBinarySolution
    rfl

private theorem checkOptionalBinarySolution_computableInPolyTime :
    ComputableInPolyTime
      (fun q : (List ℤ × ℤ) × Option (List ℚ) ↦
        checkOptionalBinarySolution q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encIntBin) encIntBin) (encOption (encList encRat))) encBool := by
  let E := encPair (encList encIntBin) encIntBin
  let E' := encPair E (encOption (encList encRat))
  have hbody : ComputableInPolyTime
      (fun y : ((List ℤ × ℤ) × Option (List ℚ)) × List ℚ ↦
        checkBinarySolution y.1.1.1 y.1.1.2 y.2)
      (encPair E' (encList encRat)) encBool :=
    (checkBinarySolution_computableInPolyTime.comp
      (((fst E (encOption (encList encRat))).comp (fst E' (encList encRat))).prod
        (snd E' (encList encRat)))).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun (q : (List ℤ × ℤ) × Option (List ℚ)) (s : List ℚ) ↦
      checkBinarySolution q.1.1 q.1.2 s)
    (snd E (encOption (encList encRat))) (const false) hbody).of_enc_eq fun q ↦ by
      cases q.2 <;> rfl

/-- The deterministic Subset Sum tester `modularTesterQuery` is computable in polynomial time on
multi-tape Turing machines (Theorem 1.1 & Theorem 1.3 of `arXiv:2408.16108`). -/
theorem modularTesterQuery_computableInPolyTime :
    ComputableInPolyTime (fun p : ModularTesterData × ℤ ↦ modularTesterQuery p.1 p.2)
      (encPair ModularTesterData.enc encIntBin) encBool := by
  let E := encPair ModularTesterData.enc encIntBin
  have htab : ComputableInPolyTime (fun p : ModularTesterData × ℤ ↦ modularTesterTable p.1)
      E Cslib.LinearAlgebra.RatTable.enc :=
    modularTesterTable_computableInPolyTime.comp (fst ModularTesterData.enc encIntBin)
  have hrhs := modularTesterRhs_computableInPolyTime
  have hsys : ComputableInPolyTime
      (fun p : ModularTesterData × ℤ ↦
        (⟨modularTesterTable p.1, modularTesterRhs p.1 p.2⟩ :
          Cslib.LinearAlgebra.LinearSystemInput))
      E Cslib.LinearAlgebra.LinearSystemInput.enc := by
    fun_prop
  have hsol : ComputableInPolyTime
      (fun p : ModularTesterData × ℤ ↦
        (Cslib.LinearAlgebra.ratSolve ⟨modularTesterTable p.1, modularTesterRhs p.1 p.2⟩).solution)
      E (encOption (encList encRat)) := by
    fun_prop
  have hweights : ComputableInPolyTime (fun p : ModularTesterData × ℤ ↦ p.1.weights)
      E (encList encIntBin) :=
    modularTesterData_weights_poly (fst ModularTesterData.enc encIntBin)
  have htarget : ComputableInPolyTime (fun p : ModularTesterData × ℤ ↦ p.2)
      E encIntBin :=
    snd ModularTesterData.enc encIntBin
  exact (checkOptionalBinarySolution_computableInPolyTime.comp
    ((hweights.prod htarget).prod hsol)).of_enc_eq fun p ↦ by
      unfold modularTesterQuery
      exact congrArg encBool (congrArg (checkOptionalBinarySolution p.1.weights p.2) rfl)

end PolyTime

end Papers.arxiv_2408_16108
