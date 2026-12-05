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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finset.Card
public import CslibFrontier.Computability.Complexity.Problems.GeneralIntegerProgramming
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Space-Efficient Integer Programming

This module defines the equality-form integer linear program (Equation `(1)` of
`arXiv:2409.03681`), the inequality-form integer linear program of Theorem 4 (`thm:lenstra`),
the lexicographical order on `Fin n → ℕ`, sparsity and norm functions, the Eisenbrand–Shmonin
sparsity bound `Γ`, existence and uniqueness of lexicographically minimal optimal solutions, and
binary encodings for machine-level complexity statements.

## Main definitions

* `Papers.arxiv_2409_03681.IsFeasible`, `IsBounded`, `IsOptimal`, `IsLexMinOptimal`
* `Papers.arxiv_2409_03681.lexLT`, `lexLE`, `support`, `l0Norm`, `l1Norm`
* `Papers.arxiv_2409_03681.gammaReal`, `gammaUpper`
* `Papers.arxiv_2409_03681.EqILPInput`, `IneqILPInput`, `IPOutcome`, `EqIPOutcome`

## Main results

* `Papers.arxiv_2409_03681.wf_lexLT`: well-foundedness of `lexLT` on `Fin n → ℕ`.
* `Papers.arxiv_2409_03681.exists_unique_isLexMinOptimal`: every feasible, bounded ILP in
  equality form has a unique lexicographically minimal optimal solution.
* `Papers.arxiv_2409_03681.eqILP_iff_ineqILP`: exact translation between equality-form ILPs
  and inequality-form ILPs preserving the number of variables `n`.
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix Turing.MultiTapeTM

section EqualityILP

/-- Cast a nonnegative integer vector `Fin n → ℕ` to `Fin n → ℤ`. -/
@[expose] def toIntVec {n : ℕ} (x : Fin n → ℕ) : Fin n → ℤ :=
  fun j ↦ (x j : ℤ)

@[simp] theorem toIntVec_apply {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    toIntVec x j = (x j : ℤ) := rfl

@[simp] theorem toIntVec_zero {n : ℕ} : toIntVec (0 : Fin n → ℕ) = 0 := by
  ext j; simp

@[simp] theorem toIntVec_add {n : ℕ} (x y : Fin n → ℕ) :
    toIntVec (x + y) = toIntVec x + toIntVec y := by
  ext j; simp

theorem toIntVec_injective {n : ℕ} : Function.Injective (toIntVec (n := n)) := by
  intro x y h
  ext j
  have hj := congrFun h j
  exact Int.ofNat.inj hj

/-- Feasibility of `x ∈ ℤ_{≥ 0}^n` for the equality-form ILP `A x = b` (Equation `(1)`). -/
@[expose] def IsFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (x : Fin n → ℕ) : Prop :=
  A *ᵥ toIntVec x = b

/-- Characterization of equality-form ILP feasibility as `A *ᵥ toIntVec x = b`. -/
theorem isFeasible_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {x : Fin n → ℕ} : IsFeasible A b x ↔ A *ᵥ toIntVec x = b := Iff.rfl

/-- Objective value `cᵀ x` of `x ∈ ℤ_{≥ 0}^n`. -/
@[expose] def objVal {n : ℕ} (c : Fin n → ℤ) (x : Fin n → ℕ) : ℤ :=
  c ⬝ᵥ toIntVec x

/-- Evaluation of `objVal c x` as the integer dot product `c ⬝ᵥ toIntVec x`. -/
theorem objVal_eq_dotProduct {n : ℕ} (c : Fin n → ℤ) (x : Fin n → ℕ) :
    objVal c x = c ⬝ᵥ toIntVec x := rfl

@[simp] theorem objVal_zero {n : ℕ} (c : Fin n → ℤ) : objVal c 0 = 0 := by
  simp [objVal]

theorem objVal_add {n : ℕ} (c : Fin n → ℤ) (x y : Fin n → ℕ) :
    objVal c (x + y) = objVal c x + objVal c y := by
  simp [objVal, dotProduct_add]

/-- Boundedness below of the equality-form minimization ILP `min { cᵀ x : A x = b, x ∈ ℤ_{≥ 0}^n }`.
-/
@[expose] def IsBounded {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) : Prop :=
  ∃ L : ℤ, ∀ x : Fin n → ℕ, IsFeasible A b x → L ≤ objVal c x

/-- Optimality of `x ∈ ℤ_{≥ 0}^n` for Equation `(1)`. -/
@[expose] def IsOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) (x : Fin n → ℕ) : Prop :=
  IsFeasible A b x ∧ ∀ y : Fin n → ℕ, IsFeasible A b y → objVal c x ≤ objVal c y

/-- Strict lexicographical order `x ≺_lex y` on `Fin n → ℕ`. -/
@[expose] def lexLT {n : ℕ} (x y : Fin n → ℕ) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → x j = y j) ∧ x i < y i

/-- Non-strict lexicographical order `x ⪯_lex y` on `Fin n → ℕ`. -/
@[expose] def lexLE {n : ℕ} (x y : Fin n → ℕ) : Prop :=
  x = y ∨ lexLT x y

instance instDecidableLexLT {n : ℕ} (x y : Fin n → ℕ) : Decidable (lexLT x y) :=
  inferInstanceAs (Decidable (∃ i : Fin n, (∀ j : Fin n, j < i → x j = y j) ∧ x i < y i))

instance instDecidableLexLE {n : ℕ} (x y : Fin n → ℕ) : Decidable (lexLE x y) :=
  inferInstanceAs (Decidable (x = y ∨ lexLT x y))

theorem lexLT_irrefl {n : ℕ} (x : Fin n → ℕ) : ¬ lexLT x x := by
  rintro ⟨i, _, hi⟩
  exact lt_irrefl _ hi

theorem lexLT_asymm {n : ℕ} {x y : Fin n → ℕ} (hxy : lexLT x y) : ¬ lexLT y x := by
  rcases hxy with ⟨i, hi_eq, hi_lt⟩
  rintro ⟨k, hk_eq, hk_lt⟩
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact (ne_of_lt hi_lt) (hk_eq i hik).symm
  · exact lt_asymm hi_lt hk_lt
  · exact (ne_of_lt hk_lt) (hi_eq k hki).symm

theorem lexLT_trans {n : ℕ} {x y z : Fin n → ℕ} (hxy : lexLT x y) (hyz : lexLT y z) :
    lexLT x z := by
  rcases hxy with ⟨i, hi_eq, hi_lt⟩
  rcases hyz with ⟨k, hk_eq, hk_lt⟩
  rcases lt_trichotomy i k with hik | rfl | hki
  · refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · rw [hi_eq j hj, hk_eq j (lt_trans hj hik)]
    · rw [← hk_eq i hik]; exact hi_lt
  · refine ⟨i, fun j hj ↦ ?_, lt_trans hi_lt hk_lt⟩
    rw [hi_eq j hj, hk_eq j hj]
  · refine ⟨k, fun j hj ↦ ?_, ?_⟩
    · rw [hi_eq j (lt_trans hj hki), hk_eq j hj]
    · rw [hi_eq k hki]; exact hk_lt

theorem lexLT_trichotomy {n : ℕ} (x y : Fin n → ℕ) :
    lexLT x y ∨ x = y ∨ lexLT y x := by
  by_cases h : ∃ i : Fin n, x i ≠ y i
  · classical
    let s : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ y i
    have hs : s.Nonempty := by
      rcases h with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i := s.min' hs
    have hi_mem : i ∈ s := Finset.min'_mem s hs
    have hi_ne : x i ≠ y i := (Finset.mem_filter.mp hi_mem).2
    have hlt_eq : ∀ j : Fin n, j < i → x j = y j := by
      intro j hj
      by_contra hne
      have hj_mem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      exact not_lt_of_ge (Finset.min'_le s j hj_mem) hj
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · exact Or.inl ⟨i, hlt_eq, hlt⟩
    · exact Or.inr (Or.inr ⟨i, fun j hj ↦ (hlt_eq j hj).symm, hgt⟩)
  · push Not at h
    exact Or.inr (Or.inl (funext h))

theorem lexLE_refl {n : ℕ} (x : Fin n → ℕ) : lexLE x x := Or.inl rfl

theorem lexLE_antisymm {n : ℕ} {x y : Fin n → ℕ} (hxy : lexLE x y) (hyx : lexLE y x) :
    x = y := by
  rcases hxy with rfl | hxy
  · rfl
  · rcases hyx with rfl | hyx
    · rfl
    · exact (lexLT_asymm hxy hyx).elim

theorem lexLE_trans {n : ℕ} {x y z : Fin n → ℕ} (hxy : lexLE x y) (hyz : lexLE y z) :
    lexLE x z := by
  rcases hxy with rfl | hxy
  · exact hyz
  · rcases hyz with rfl | hyz
    · exact Or.inr hxy
    · exact Or.inr (lexLT_trans hxy hyz)

theorem lexLE_total {n : ℕ} (x y : Fin n → ℕ) : lexLE x y ∨ lexLE y x := by
  rcases lexLT_trichotomy x y with h | rfl | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr h)

theorem lexLT_add_right {n : ℕ} (x y z : Fin n → ℕ) :
    lexLT (x + z) (y + z) ↔ lexLT x y := by
  constructor
  · rintro ⟨i, hi_eq, hi_lt⟩
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · have h := hi_eq j hj
      simp only [Pi.add_apply] at h
      omega
    · simp only [Pi.add_apply] at hi_lt
      omega
  · rintro ⟨i, hi_eq, hi_lt⟩
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, hi_eq j hj]
    · simp only [Pi.add_apply]
      omega

theorem lexLE_add_right {n : ℕ} (x y z : Fin n → ℕ) :
    lexLE (x + z) (y + z) ↔ lexLE x y := by
  unfold lexLE
  rw [lexLT_add_right]
  constructor
  · rintro (h | h)
    · left
      ext j
      have hj := congrFun h j
      simp only [Pi.add_apply] at hj
      omega
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h

theorem lexLE_zero {n : ℕ} (x : Fin n → ℕ) : lexLE 0 x := by
  rcases lexLT_trichotomy 0 x with h | h | h
  · exact Or.inr h
  · exact Or.inl h
  · rcases h with ⟨i, _, hi⟩
    simp at hi

/-- Well-foundedness of `lexLT` on `Fin n → ℕ`. -/
theorem wf_lexLT (n : ℕ) : WellFounded (lexLT (n := n)) := by
  induction n with
  | zero =>
    refine ⟨fun x ↦ Acc.intro x fun y hy ↦ ?_⟩
    rcases hy with ⟨i, _, _⟩
    exact Fin.elim0 i
  | succ k ih =>
    have hhead : ∀ (a : ℕ) (t : Fin k → ℕ),
        Acc (lexLT (n := k + 1)) (Fin.cons a t) := by
      intro a
      induction a using Nat.strong_induction_on with
      | _ a iha =>
        intro t
        induction t using ih.induction with
        | _ t iht =>
          refine Acc.intro _ fun y hy ↦ ?_
          have hy_eq : y = Fin.cons (y 0) (fun j : Fin k ↦ y j.succ) := by
            ext j
            exact Fin.cases rfl (fun _ ↦ rfl) j
          rw [hy_eq] at hy ⊢
          rcases hy with ⟨i, hi_eq, hi_lt⟩
          refine Fin.cases ?_ ?_ i hi_eq hi_lt
          · intro _ h0
            simp only [Fin.cons_zero] at h0
            exact iha (y 0) h0 _
          · intro j hj_eq hj_lt
            have h0 : y 0 = a := by
              have h := hj_eq 0 (Fin.succ_pos j)
              simpa only [Fin.cons_zero] using h
            rw [h0]
            apply iht (fun r ↦ y r.succ)
            refine ⟨j, fun r hr ↦ ?_, ?_⟩
            · have h := hj_eq r.succ (Fin.succ_lt_succ_iff.mpr hr)
              simpa only [Fin.cons_succ] using h
            · simpa only [Fin.cons_succ] using hj_lt
    refine ⟨fun x ↦ ?_⟩
    have hx : x = Fin.cons (x 0) (fun j : Fin k ↦ x j.succ) := by
      ext j
      exact Fin.cases rfl (fun _ ↦ rfl) j
    rw [hx]
    exact hhead (x 0) (fun j : Fin k ↦ x j.succ)

/-- Every nonempty predicate on `Fin n → ℕ` admits a unique lexicographically minimal element. -/
theorem exists_unique_lexMin {n : ℕ} {P : (Fin n → ℕ) → Prop} (hne : ∃ x, P x) :
    ∃! x, P x ∧ ∀ y, P y → lexLE x y := by
  let x := (wf_lexLT n).min {y | P y} hne
  have hxP : P x := (wf_lexLT n).min_mem {y | P y} hne
  have hmin : ∀ y, P y → lexLE x y := by
    intro y hy
    rcases lexLT_trichotomy x y with h | rfl | h
    · exact Or.inr h
    · exact Or.inl rfl
    · exact (WellFounded.not_lt_min (wf_lexLT n) {z | P z} hy h).elim
  refine ⟨x, ⟨hxP, hmin⟩, ?_⟩
  rintro y ⟨hyP, hymin⟩
  exact lexLE_antisymm (hymin x hxP) (hmin y hyP)

/-- `x` is the lexicographically minimal optimal solution to Equation `(1)`. -/
@[expose] def IsLexMinOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) (x : Fin n → ℕ) : Prop :=
  IsOptimal A b c x ∧ ∀ y : Fin n → ℕ, IsOptimal A b c y → lexLE x y

/-- Uniqueness of the lexicographically minimal optimal solution. -/
theorem IsLexMinOptimal.unique {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {c : Fin n → ℤ} {x y : Fin n → ℕ}
    (hx : IsLexMinOptimal A b c x) (hy : IsLexMinOptimal A b c y) : x = y :=
  lexLE_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

/-- Every feasible, bounded equality-form ILP has a unique lexicographically minimal optimal
solution. -/
theorem exists_unique_isLexMinOptimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {c : Fin n → ℤ}
    (hfeas : ∃ x, IsFeasible A b x) (hbdd : IsBounded A b c) :
    ∃! x, IsLexMinOptimal A b c x := by
  classical
  rcases hbdd with ⟨L, hL⟩
  have hnat_ne : ∃ k : ℕ, ∃ x, IsFeasible A b x ∧ (objVal c x - L).toNat = k := by
    rcases hfeas with ⟨x, hx⟩
    exact ⟨(objVal c x - L).toNat, x, hx, rfl⟩
  let k := Nat.find hnat_ne
  obtain ⟨x₀, hx₀_feas, hx₀_k⟩ := Nat.find_spec hnat_ne
  have hopt_ne : ∃ x, IsOptimal A b c x := by
    refine ⟨x₀, hx₀_feas, fun y hy ↦ ?_⟩
    have hge : k ≤ (objVal c y - L).toNat := Nat.find_min' hnat_ne ⟨y, hy, rfl⟩
    have h1 : 0 ≤ objVal c x₀ - L := sub_nonneg.mpr (hL x₀ hx₀_feas)
    have h2 : 0 ≤ objVal c y - L := sub_nonneg.mpr (hL y hy)
    have hle : objVal c x₀ - L ≤ objVal c y - L := by
      have hnat : (objVal c x₀ - L).toNat ≤ (objVal c y - L).toNat := by
        rw [hx₀_k]; exact hge
      have : ((objVal c x₀ - L).toNat : ℤ) ≤ ((objVal c y - L).toNat : ℤ) := by
        exact_mod_cast hnat
      rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
    linarith
  exact exists_unique_lexMin hopt_ne

/-- Support `supp(x) = { i ∈ [n] : x_i ≠ 0 }`. -/
@[expose] def support {n : ℕ} (x : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ x j ≠ 0

theorem mem_support_iff {n : ℕ} {x : Fin n → ℕ} {j : Fin n} :
    j ∈ support x ↔ x j ≠ 0 := by
  simp [support]

/-- Zero-norm `‖x‖₀ = |supp(x)|`. -/
@[expose] def l0Norm {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  (support x).card

/-- Evaluation of `l0Norm x` as the cardinality of `support x`. -/
theorem l0Norm_eq_card_support {n : ℕ} (x : Fin n → ℕ) : l0Norm x = (support x).card := rfl

/-- One-norm `‖x‖₁ = ∑ i, x_i` on `Fin n → ℕ`. -/
@[expose] def l1Norm {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  ∑ j : Fin n, x j

/-- Evaluation of `l1Norm x` as the finite sum `∑ j, x j`. -/
theorem l1Norm_eq_sum {n : ℕ} (x : Fin n → ℕ) : l1Norm x = ∑ j : Fin n, x j := rfl

theorem l0Norm_le_l1Norm {n : ℕ} (x : Fin n → ℕ) : l0Norm x ≤ l1Norm x := by
  unfold l0Norm l1Norm
  calc (support x).card
      = ∑ _j ∈ support x, 1 := by simp
    _ ≤ ∑ j ∈ support x, x j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hne : x j ≠ 0 := (mem_support_iff.mp hj)
        omega
    _ ≤ ∑ j : Fin n, x j :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

theorem l0Norm_zero {n : ℕ} : l0Norm (0 : Fin n → ℕ) = 0 := by
  simp [l0Norm, support]

theorem l1Norm_zero {n : ℕ} : l1Norm (0 : Fin n → ℕ) = 0 := by
  simp [l1Norm]

theorem l1Norm_add {n : ℕ} (x y : Fin n → ℕ) :
    l1Norm (x + y) = l1Norm x + l1Norm y := by
  simp [l1Norm, Finset.sum_add_distrib]

theorem support_add {n : ℕ} (x y : Fin n → ℕ) :
    support (x + y) = support x ∪ support y := by
  ext j
  simp only [mem_support_iff, Pi.add_apply, Finset.mem_union]
  omega

theorem l0Norm_add_le {n : ℕ} (x y : Fin n → ℕ) :
    l0Norm (x + y) ≤ l0Norm x + l0Norm y := by
  unfold l0Norm
  rw [support_add]
  exact Finset.card_union_le _ _

/-- Entrywise `ℓ_∞` bound `‖A‖_∞ ≤ Δ`. -/
@[expose] def InfNormLe {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ) : Prop :=
  ∀ i j, |A i j| ≤ (Δ : ℤ)

theorem abs_mulVec_le_l1Norm_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {Δ : ℕ}
    (hA : InfNormLe A Δ) (x : Fin n → ℕ) (i : Fin m) :
    |(A *ᵥ toIntVec x) i| ≤ (l1Norm x : ℤ) * (Δ : ℤ) := by
  rw [mulVec, dotProduct]
  calc |∑ j : Fin n, A i j * (x j : ℤ)|
      ≤ ∑ j : Fin n, |A i j * (x j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |A i j| * (x j : ℤ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    _ ≤ ∑ j : Fin n, (Δ : ℤ) * (x j : ℤ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hA i j) (Int.natCast_nonneg _)
    _ = (l1Norm x : ℤ) * (Δ : ℤ) := by
        rw [← Finset.mul_sum, l1Norm, Nat.cast_sum, mul_comm]

/-- The real Eisenbrand–Shmonin sparsity bound `Γ = 2(m + 1)(log₂(m + 1) + log₂ Δ + 2)` from
Theorem 3 (`caratheodory`, `main.tex:637`). -/
@[expose] noncomputable def gammaReal (m Δ : ℕ) : ℝ :=
  2 * ((m : ℝ) + 1) * (Real.logb 2 ((m : ℝ) + 1) + Real.logb 2 (Δ : ℝ) + 2)

/-- Closed-form expression for `gammaReal m Δ`. -/
theorem gammaReal_eq (m Δ : ℕ) :
    gammaReal m Δ = 2 * ((m : ℝ) + 1) * (Real.logb 2 ((m : ℝ) + 1) + Real.logb 2 (Δ : ℝ) + 2) :=
  rfl

/-- Computable natural upper bound on `Γ`: `2(m + 1)(⌊log₂(m + 1)⌋ + ⌊log₂ Δ⌋ + 4)`. -/
def gammaUpper (m Δ : ℕ) : ℕ :=
  2 * (m + 1) * (Nat.log 2 (m + 1) + Nat.log 2 Δ + 4)

theorem gammaUpper_eq (m Δ : ℕ) :
    gammaUpper m Δ = 2 * (m + 1) * (Nat.log 2 (m + 1) + Nat.log 2 Δ + 4) := by
  unfold gammaUpper; rfl

theorem gammaReal_le_gammaUpper (m Δ : ℕ) (hΔ : 1 ≤ Δ) :
    gammaReal m Δ ≤ (gammaUpper m Δ : ℝ) := by
  unfold gammaReal gammaUpper
  have h1 : Real.logb 2 ((m : ℝ) + 1) < (Nat.log 2 (m + 1) : ℝ) + 1 := by
    have hlt : (m + 1 : ℕ) < 2 ^ (Nat.log 2 (m + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (m + 1)
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos]
    have hcast : ((m + 1 : ℕ) : ℝ) < ((2 ^ (Nat.log 2 (m + 1) + 1) : ℕ) : ℝ) := by
      exact_mod_cast hlt
    simpa [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, pow_succ] using hcast
  have h2 : Real.logb 2 (Δ : ℝ) < (Nat.log 2 Δ : ℝ) + 1 := by
    have hlt : Δ < 2 ^ (Nat.log 2 Δ + 1) := Nat.lt_pow_succ_log_self (by norm_num) Δ
    have hpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos]
    have hcast : (Δ : ℝ) < ((2 ^ (Nat.log 2 Δ + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    simpa [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, pow_succ] using hcast
  have hm : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by positivity
  push_cast
  nlinarith

end EqualityILP

section InequalityILP

/-- Feasibility of `x ∈ ℤ^n` for `A x ≤ b` (Theorem 4, `thm:lenstra`). -/
@[expose] def IneqFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (x : Fin n → ℤ) : Prop :=
  ∀ i : Fin m, (A *ᵥ x) i ≤ b i

/-- Boundedness above of `max { cᵀ x : A x ≤ b, x ∈ ℤ^n }`. -/
@[expose] def IneqBounded {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) : Prop :=
  ∃ U : ℤ, ∀ x : Fin n → ℤ, IneqFeasible A b x → c ⬝ᵥ x ≤ U

/-- Characterization of inequality-form ILP upper boundedness. -/
theorem ineqBounded_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {c : Fin n → ℤ} :
    IneqBounded A b c ↔ ∃ U : ℤ, ∀ x : Fin n → ℤ, IneqFeasible A b x → c ⬝ᵥ x ≤ U := Iff.rfl

/-- Optimality of `x ∈ ℤ^n` for `max { cᵀ x : A x ≤ b, x ∈ ℤ^n }`. -/
@[expose] def IneqOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) (x : Fin n → ℤ) : Prop :=
  IneqFeasible A b x ∧ ∀ y : Fin n → ℤ, IneqFeasible A b y → c ⬝ᵥ y ≤ c ⬝ᵥ x

/-- Constraint matrix translating `A x = b, x ≥ 0` into inequality form `M x ≤ d` with `2m + n`
rows and the same number of variables `n`. -/
@[expose] def eqToIneqMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin (m + m + n)) (Fin n) ℤ :=
  fun i j ↦
    if h1 : i.val < m then A ⟨i.val, h1⟩ j
    else if h2 : i.val < m + m then -A ⟨i.val - m, by omega⟩ j
    else if i.val - (m + m) = j.val then -1 else 0

/-- Entrywise evaluation of `eqToIneqMatrix A`. -/
theorem eqToIneqMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin (m + m + n)) (j : Fin n) :
    eqToIneqMatrix A i j =
      if h1 : i.val < m then A ⟨i.val, h1⟩ j
      else if h2 : i.val < m + m then -A ⟨i.val - m, by omega⟩ j
      else if i.val - (m + m) = j.val then -1 else 0 := rfl

/-- Right-hand side vector translating `A x = b, x ≥ 0` into inequality form `M x ≤ d`. -/
@[expose] def eqToIneqRhs {m n : ℕ} (b : Fin m → ℤ) : Fin (m + m + n) → ℤ :=
  fun i ↦
    if h1 : i.val < m then b ⟨i.val, h1⟩
    else if h2 : i.val < m + m then -b ⟨i.val - m, by omega⟩
    else 0

/-- Exact equivalence of feasible sets between Equation `(1)` and its inequality-form translation
preserving the variable count `n` (`main.tex:651-652`). -/
theorem eqToIneq_feasible_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (x : Fin n → ℤ) :
    IneqFeasible (eqToIneqMatrix A) (eqToIneqRhs (n := n) b) x ↔
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b := by
  constructor
  · intro h
    have hnonneg : ∀ j : Fin n, 0 ≤ x j := by
      intro j
      let idx : Fin (m + m + n) := ⟨m + m + j.val, by omega⟩
      have hi := h idx
      have hrow : (eqToIneqMatrix A *ᵥ x) idx = -x j := by
        rw [mulVec, dotProduct]
        have : ∀ k : Fin n, eqToIneqMatrix A idx k * x k =
            if k = j then -x j else 0 := by
          intro k
          simp only [eqToIneqMatrix, idx]
          have h1 : ¬ (m + m + j.val < m) := by omega
          have h2 : ¬ (m + m + j.val < m + m) := by omega
          simp only [h1, h2, dite_false, Nat.add_sub_cancel_left]
          by_cases hkj : j.val = k.val
          · have hk : k = j := Fin.ext hkj.symm
            simp [hk, hkj]
          · have hk : k ≠ j := fun heq ↦ hkj (congrArg Fin.val heq).symm
            simp [hk, hkj]
        simp [this]
      have hrhs : eqToIneqRhs (n := n) b idx = 0 := by
        simp only [eqToIneqRhs, idx]
        have h1 : ¬ (m + m + j.val < m) := by omega
        have h2 : ¬ (m + m + j.val < m + m) := by omega
        simp [h1, h2]
      rw [hrow, hrhs] at hi
      omega
    refine ⟨hnonneg, ?_⟩
    ext i
    have hle : (A *ᵥ x) i ≤ b i := by
      let idx : Fin (m + m + n) := ⟨i.val, by omega⟩
      have hi := h idx
      have hrow : (eqToIneqMatrix A *ᵥ x) idx = (A *ᵥ x) i := by
        rw [mulVec, mulVec, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [eqToIneqMatrix, idx, i.isLt]
      have hrhs : eqToIneqRhs (n := n) b idx = b i := by
        simp [eqToIneqRhs, idx, i.isLt]
      rwa [hrow, hrhs] at hi
    have hge : b i ≤ (A *ᵥ x) i := by
      let idx : Fin (m + m + n) := ⟨m + i.val, by omega⟩
      have hi := h idx
      have hrow : (eqToIneqMatrix A *ᵥ x) idx = -(A *ᵥ x) i := by
        rw [mulVec, mulVec, dotProduct, dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [eqToIneqMatrix, idx]
        have h1 : ¬ (m + i.val < m) := by omega
        have h2 : m + i.val < m + m := by omega
        simp only [h1, h2, dite_false, dite_true, Nat.add_sub_cancel_left, neg_mul]
      have hrhs : eqToIneqRhs (n := n) b idx = -b i := by
        simp only [eqToIneqRhs, idx]
        have h1 : ¬ (m + i.val < m) := by omega
        have h2 : m + i.val < m + m := by omega
        simp [h1, h2]
      rw [hrow, hrhs] at hi
      omega
    exact le_antisymm hle hge
  · rintro ⟨hnonneg, hAx⟩ idx
    by_cases h1 : idx.val < m
    · have hrow : (eqToIneqMatrix A *ᵥ x) idx = (A *ᵥ x) ⟨idx.val, h1⟩ := by
        rw [mulVec, mulVec, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [eqToIneqMatrix, h1]
      have hrhs : eqToIneqRhs (n := n) b idx = b ⟨idx.val, h1⟩ := by
        simp [eqToIneqRhs, h1]
      rw [hrow, hrhs, hAx]
    · by_cases h2 : idx.val < m + m
      · have hrow : (eqToIneqMatrix A *ᵥ x) idx = -(A *ᵥ x) ⟨idx.val - m, by omega⟩ := by
          rw [mulVec, mulVec, dotProduct, dotProduct, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [eqToIneqMatrix, h1, h2]
        have hrhs : eqToIneqRhs (n := n) b idx = -b ⟨idx.val - m, by omega⟩ := by
          simp [eqToIneqRhs, h1, h2]
        rw [hrow, hrhs, hAx]
      · let j : Fin n := ⟨idx.val - (m + m), by omega⟩
        have hrow : (eqToIneqMatrix A *ᵥ x) idx = -x j := by
          rw [mulVec, dotProduct]
          have : ∀ k : Fin n, eqToIneqMatrix A idx k * x k =
              if k = j then -x j else 0 := by
            intro k
            simp only [eqToIneqMatrix, h1, h2, dite_false]
            by_cases hkj : idx.val - (m + m) = k.val
            · have hk : k = j := Fin.ext hkj.symm
              simp [hk, hkj]
            · have hk : k ≠ j := fun heq ↦ hkj (congrArg Fin.val heq).symm
              simp [hk, hkj]
          simp [this]
        have hrhs : eqToIneqRhs (n := n) b idx = 0 := by
          simp [eqToIneqRhs, h1, h2]
        rw [hrow, hrhs]
        linarith [hnonneg j]

/-- Exact optimality equivalence between Equation `(1)` and its `n`-variable inequality-form
translation `max { (-c)ᵀ x : eqToIneqMatrix A *ᵥ x ≤ eqToIneqRhs b, x ∈ ℤ^n }`. -/
theorem eqILP_iff_ineqILP {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) (x : Fin n → ℕ) :
    IsOptimal A b c x ↔
      IneqOptimal (eqToIneqMatrix A) (eqToIneqRhs (n := n) b) (-c) (toIntVec x) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(eqToIneq_feasible_iff A b (toIntVec x)).mpr ⟨fun j ↦ Int.natCast_nonneg _, hfeas⟩,
      fun y hy ↦ ?_⟩
    obtain ⟨hy0, hyEq⟩ := (eqToIneq_feasible_iff A b y).mp hy
    let yNat : Fin n → ℕ := fun j ↦ (y j).toNat
    have hyVec : toIntVec yNat = y := by
      ext j
      simp [toIntVec, yNat, Int.toNat_of_nonneg (hy0 j)]
    have hle := hmin yNat (by simpa [IsFeasible, hyVec] using hyEq)
    simp only [objVal, hyVec, neg_dotProduct] at hle ⊢
    omega
  · rintro ⟨hfeas, hmax⟩
    obtain ⟨_, hAx⟩ := (eqToIneq_feasible_iff A b (toIntVec x)).mp hfeas
    refine ⟨hAx, fun y hy ↦ ?_⟩
    have hyIneq : IneqFeasible (eqToIneqMatrix A) (eqToIneqRhs (n := n) b) (toIntVec y) :=
      (eqToIneq_feasible_iff A b (toIntVec y)).mpr ⟨fun j ↦ Int.natCast_nonneg _, hy⟩
    have hle := hmax (toIntVec y) hyIneq
    simp only [neg_dotProduct] at hle
    simp only [objVal]
    omega

end InequalityILP

section Encodings

/-- Concrete encodable input for an equality-form ILP (Equation `(1)`):
`min { cᵀ x : A x = b, x ∈ ℤ_{≥ 0}^n }`. Dimensions are charged in unary via list lengths /
`encUnary` and entries in signed binary via `encIntBin`, matching the input encoding size `I`. -/
structure EqILPInput where
  /-- Number of constraints `m`. -/
  numRows : ℕ
  /-- Number of variables `n`. -/
  numCols : ℕ
  /-- Rows of `A ∈ ℤ^{m × n}`, padded or truncated to `numRows × numCols`. -/
  rows : List (List ℤ)
  /-- Right-hand side `b ∈ ℤ^m`, padded or truncated to `numRows`. -/
  rhs : List ℤ
  /-- Objective vector `c ∈ ℤ^n`, padded or truncated to `numCols`. -/
  obj : List ℤ
  deriving DecidableEq, Repr

namespace EqILPInput

/-- Canonical binary encoding of `EqILPInput` with unary dimensions and signed-binary entries. -/
enc_structure enc : EqILPInput where
  numRows : encUnary, numCols : encUnary, rows : (encList (encList encIntBin)),
  rhs : (encList encIntBin), obj : (encList encIntBin)

/-- Matrix view `A ∈ ℤ^{m × n}` of an `EqILPInput`. -/
@[expose] def toMatrix (P : EqILPInput) : Matrix (Fin P.numRows) (Fin P.numCols) ℤ :=
  fun i j ↦ (P.rows.getD i.val []).getD j.val 0

/-- Entrywise evaluation of `EqILPInput.toMatrix`. -/
theorem toMatrix_apply (P : EqILPInput) (i : Fin P.numRows) (j : Fin P.numCols) :
    P.toMatrix i j = (P.rows.getD i.val []).getD j.val 0 := rfl

/-- Right-hand side vector `b ∈ ℤ^m`. -/
@[expose] def toRhs (P : EqILPInput) : Fin P.numRows → ℤ :=
  fun i ↦ P.rhs.getD i.val 0

/-- Entrywise evaluation of `EqILPInput.toRhs`. -/
theorem toRhs_apply (P : EqILPInput) (i : Fin P.numRows) :
    P.toRhs i = P.rhs.getD i.val 0 := rfl

/-- Objective vector `c ∈ ℤ^n`. -/
@[expose] def toObj (P : EqILPInput) : Fin P.numCols → ℤ :=
  fun j ↦ P.obj.getD j.val 0

/-- Entrywise evaluation of `EqILPInput.toObj`. -/
theorem toObj_apply (P : EqILPInput) (j : Fin P.numCols) :
    P.toObj j = P.obj.getD j.val 0 := rfl

/-- Maximum absolute value of any entry of `P.toMatrix`. -/
@[expose] def maxAbsA (P : EqILPInput) : ℕ :=
  (P.rows.take P.numRows).foldl
    (fun acc row ↦ (row.take P.numCols).foldl (fun a z ↦ max a z.natAbs) acc) 0

/-- Construct an `EqILPInput` directly from Mathlib matrix/vector data. -/
@[expose] def ofMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) : EqILPInput where
  numRows := m
  numCols := n
  rows := List.ofFn fun i ↦ List.ofFn fun j ↦ A i j
  rhs := List.ofFn b
  obj := List.ofFn c

@[simp] theorem ofMatrix_numRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) : (ofMatrix A b c).numRows = m := rfl

@[simp] theorem ofMatrix_numCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) : (ofMatrix A b c).numCols = n := rfl

theorem ofMatrix_toMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) : (ofMatrix A b c).toMatrix = A := by
  ext i j
  have hi : i.val < m := i.isLt
  have hj : j.val < n := j.isLt
  simp [ofMatrix, toMatrix, hi, hj]
  rfl

theorem ofMatrix_toRhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) : (ofMatrix A b c).toRhs = b := by
  ext i
  have hi : i.val < m := i.isLt
  simp [ofMatrix, toRhs, hi]
  rfl

theorem ofMatrix_toObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) : (ofMatrix A b c).toObj = c := by
  ext j
  have hj : j.val < n := j.isLt
  simp [ofMatrix, toObj, hj]
  rfl

end EqILPInput

/-- Concrete encodable input for an inequality-form ILP (Theorem 4, `thm:lenstra`):
`max { cᵀ x : A x ≤ b, x ∈ ℤ^n }`, building directly on `Cslib.Complexity.IntegerProgram`. -/
structure IneqILPInput where
  /-- Underlying `Cslib.Complexity.IntegerProgram` encoding `A x ≤ b` on `numVars` variables. -/
  prog : Cslib.Complexity.IntegerProgram
  /-- Objective vector `c ∈ ℤ^n`, padded or truncated to `prog.numVars`. -/
  obj : List ℤ
  deriving DecidableEq, Repr

namespace IneqILPInput

/-- Canonical binary encoding of `IneqILPInput`. -/
enc_structure enc : IneqILPInput where
  prog : Cslib.Complexity.IntegerProgram.enc, obj : (encList encIntBin)

/-- Number of variables `n`. -/
@[expose] def numVars (P : IneqILPInput) : ℕ := P.prog.numVars

/-- Number of inequality constraints `m`. -/
@[expose] def numConstraints (P : IneqILPInput) : ℕ := P.prog.constraints.length

/-- Constraint matrix `A ∈ ℤ^{m × n}`. -/
@[expose] def toMatrix (P : IneqILPInput) :
    Matrix (Fin P.numConstraints) (Fin P.numVars) ℤ :=
  fun i j ↦ (P.prog.constraints[i.val]).coeffs.getD j.val 0

/-- Right-hand side vector `b ∈ ℤ^m`. -/
@[expose] def toRhs (P : IneqILPInput) : Fin P.numConstraints → ℤ :=
  fun i ↦ (P.prog.constraints[i.val]).rhs

/-- Objective vector `c ∈ ℤ^n`. -/
@[expose] def toObj (P : IneqILPInput) : Fin P.numVars → ℤ :=
  fun j ↦ P.obj.getD j.val 0

end IneqILPInput

/-- Solution outcome of an equality-form ILP solver: `none` when infeasible or unbounded,
`some x` (a list of `n` nonnegative integers) when an optimal solution exists. -/
abbrev EqSolOutput := Option (List ℕ)

/-- Binary encoding of `EqSolOutput`. -/
@[expose] def encEqSolOutput : EqSolOutput ↪ List Bool :=
  encOption (encList encNat)

/-- Solution outcome of an inequality-form ILP solver: `none` when infeasible or unbounded,
`some x` (a list of `n` integers) when an optimal solution exists. -/
abbrev IneqSolOutput := Option (List ℤ)

/-- Binary encoding of `IneqSolOutput`. -/
@[expose] def encIneqSolOutput : IneqSolOutput ↪ List Bool :=
  encOption (encList encIntBin)

end Encodings

end Papers.arxiv_2409_03681
