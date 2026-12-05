module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majidkhan Azizov, "Anti-Rota-Baxter
   operators on Witt and Virasoro algebras", arXiv:2411.14731v1,
   https://arxiv.org/abs/2411.14731. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14731.Defs

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous Anti-Rota-Baxter Operators on the Algebraic Witt Algebra

Formalizes Section 2.1 of `arXiv:2411.14731v1`, classifying all homogeneous anti-Rota-Baxter
operators of integer degree $k \in \mathbb{Z}$ on the algebraic complex Witt Lie algebra
`wittSubalgebra` $\le \mathrm{FormalWitt}\,\mathbb{C}$ under standard Lean axioms.

## Main declarations

* `wittAntiRBFunctionalEq`, `isAntiRotaBaxterOp_wittHomogOp_iff`: the degree-$k$ functional
  equation `(\ref{weight 0})` and its equivalence with `IsAntiRotaBaxterOp (wittHomogOp k f)`.
* `wittZeroISet`, `wittZeroJSet`, `witt_zero_neg_mem_iff`, `witt_prop1`,
  `witt_homogOp_degree_zero_iff`: classification of degree-$0$ homogeneous anti-Rota-Baxter
  operators (`Case 1`).
* `witt_prop2`, `wittISet`, `wittJSet`, `wittJSubSet`, `wittISubSet`, `witt_lemma2_5`,
  `witt_prop2_6`, `witt_cor2_7`, `witt_prop2_8`, `witt_cor2_9`, `witt_prop2_10`, `witt_cor2_11`,
  `witt_prop3`, `witt_prop4`: structural analysis for `k ≠ 0` (`Case 2`).
* `witt_prop4_hypotheses_false`, `witt_thm2_14_III_counterexample`,
  `witt_thm2_14_III_alt_counterexample`: machine-verified proofs of the mutual inconsistency of
  Proposition 4's hypotheses and failure of the stated Type III family in Theorem 2.14.
* `wittOpTypeI`, `wittOpTypeZero`, `wittOpTypeII`, `isHomogeneousWittOp_and_antiRB_iff`,
  `wittAntiRBFunctionalEq_classification`: repaired Theorem 2.14 classification including the
  omitted $J = \{0\}$ family `wittOpTypeZero`.

## Source correspondence

From `main.tex` (`arXiv:2411.14731v1`, Section 2.1):

* `(\ref{weight 0})`, `(\ref{k=0})`: `wittAntiRBFunctionalEq`, `wittAntiRBFunctionalEq_zero_iff`.
* `\label{-n}`, `\label{prop1}`: `witt_zero_neg_mem_iff`, `witt_prop1`,
  `witt_homogOp_degree_zero_iff`.
* `\label{prop2}`--`\label{prop4}`: `witt_prop2`, `witt_lemma2_5`--`witt_cor2_11`, `witt_prop3`,
  `witt_prop4`.
* `\label{Thm2.14}`: `isHomogeneousWittOp_and_antiRB_iff` (repaired).
-/

public section

namespace Papers.arxiv_2411_14731

open LieAlgebra Module

/-! ### Functional equation for homogeneous operators on `wittSubalgebra` -/

section FunctionalEquation

/-- Functional equation satisfied by the defining scalar sequence `f : ℤ → ℂ`
of a degree-`k` homogeneous anti-Rota-Baxter operator on `wittSubalgebra`. -/
def wittAntiRBFunctionalEq (k : ℤ) (f : ℤ → ℂ) : Prop :=
  ∀ m n : ℤ,
    f m * f n * (n - m : ℂ) =
      f (m + n) * (f m * (m - n + k : ℂ) + f n * (m - n - k : ℂ))

/-- Definitional characterization of `wittAntiRBFunctionalEq`. -/
theorem wittAntiRBFunctionalEq_def (k : ℤ) (f : ℤ → ℂ) :
    wittAntiRBFunctionalEq k f ↔
      ∀ m n : ℤ,
        f m * f n * (n - m : ℂ) =
          f (m + n) * (f m * (m - n + k : ℂ) + f n * (m - n - k : ℂ)) :=
  Iff.rfl

/-- Simplification characterization of `wittAntiRBFunctionalEq k f`. -/
@[simp, grind =]
theorem wittAntiRBFunctionalEq_iff {k : ℤ} {f : ℤ → ℂ} :
    wittAntiRBFunctionalEq k f ↔
      ∀ m n : ℤ,
        f m * f n * (n - m : ℂ) =
          f (m + n) * (f m * (m - n + k : ℂ) + f n * (m - n - k : ℂ)) :=
  Iff.rfl

private lemma wittHomogOp_antiRB_gen_iff (k : ℤ) (f : ℤ → ℂ) (a b : ℤ) :
    ⁅wittHomogOp k f (wittGen a), wittHomogOp k f (wittGen b)⁆ =
      -(wittHomogOp k f)
        (⁅wittHomogOp k f (wittGen a), wittGen b⁆ +
          ⁅wittGen a, wittHomogOp k f (wittGen b)⁆) ↔
      f (a + k) * f (b + k) * ((b + k : ℤ) - (a + k : ℤ) : ℂ) =
        f ((a + k) + (b + k)) *
          (f (a + k) * ((a + k : ℤ) - (b + k : ℤ) + k : ℂ) +
            f (b + k) * ((a + k : ℤ) - (b + k : ℤ) - k : ℂ)) := by
  have hlhs :
      ⁅wittHomogOp k f (wittGen a), wittHomogOp k f (wittGen b)⁆ =
        (f (a + k) * f (b + k) * ((a : ℂ) - (b : ℂ))) • wittGen (a + b + 2 * k) := by
    rw [wittHomogOp_apply_gen, wittHomogOp_apply_gen, smul_lie, lie_smul, lie_wittGen,
      smul_smul, smul_smul]
    congr 1
    · push_cast; ring
    · congr 1; ring
  have hrhs :
      -(wittHomogOp k f)
        (⁅wittHomogOp k f (wittGen a), wittGen b⁆ +
          ⁅wittGen a, wittHomogOp k f (wittGen b)⁆) =
        (-(f (a + b + 2 * k) *
          (f (a + k) * ((a : ℂ) + (k : ℂ) - (b : ℂ)) +
            f (b + k) * ((a : ℂ) - (b : ℂ) - (k : ℂ))))) •
          wittGen (a + b + 2 * k) := by
    rw [wittHomogOp_apply_gen, wittHomogOp_apply_gen, smul_lie, lie_smul, lie_wittGen,
      lie_wittGen, smul_smul, smul_smul, show a + k + b = a + b + k by ring,
      show a + (b + k) = a + b + k by ring, ← add_smul, map_smul, wittHomogOp_apply_gen,
      show a + b + k + k = a + b + 2 * k by ring, smul_smul, ← neg_smul]
    congr 1
    push_cast; ring
  rw [hlhs, hrhs]
  constructor
  · intro heq
    have hc := congrArg (wittBasis.coord (a + b + 2 * k)) heq
    simp only [map_smul, ← wittBasis_apply (a + b + 2 * k), Basis.coord_apply,
      Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hc
    have hsub : f (a + k) * f (b + k) * ((b : ℂ) - (a : ℂ)) =
        f (a + b + 2 * k) *
          (f (a + k) * ((a : ℂ) - (b : ℂ) + (k : ℂ)) +
            f (b + k) * ((a : ℂ) - (b : ℂ) - (k : ℂ))) := by
      linear_combination -hc
    rw [show (a + k) + (b + k) = a + b + 2 * k by ring]
    simpa [Int.cast_add] using hsub
  · intro heq
    rw [show (a + k) + (b + k) = a + b + 2 * k by ring] at heq
    simp only [Int.cast_add] at heq
    have hcoeff : f (a + k) * f (b + k) * ((a : ℂ) - (b : ℂ)) =
        -(f (a + b + 2 * k) *
          (f (a + k) * ((a : ℂ) + (k : ℂ) - (b : ℂ)) +
            f (b + k) * ((a : ℂ) - (b : ℂ) - (k : ℂ)))) := by
      linear_combination -heq
    rw [hcoeff]

/-- Equivalence between `IsAntiRotaBaxterOp (wittHomogOp k f)` and `wittAntiRBFunctionalEq k f`. -/
theorem isAntiRotaBaxterOp_wittHomogOp_iff (k : ℤ) (f : ℤ → ℂ) :
    IsAntiRotaBaxterOp (wittHomogOp k f) ↔ wittAntiRBFunctionalEq k f := by
  rw [wittAntiRBFunctionalEq_iff]
  constructor
  · intro hR m n
    have hgen := hR.map_lie (wittGen (m - k)) (wittGen (n - k))
    have heq := (wittHomogOp_antiRB_gen_iff k f (m - k) (n - k)).mp hgen
    simpa [sub_add_cancel] using heq
  · intro hf
    refine isAntiRotaBaxterOp_of_basis wittBasis (wittHomogOp k f) fun a b ↦ ?_
    rw [wittBasis_apply, wittBasis_apply, wittHomogOp_antiRB_gen_iff]
    exact hf (a + k) (b + k)

/-- Factored form of `wittAntiRBFunctionalEq 0 f` at degree `k = 0`. -/
theorem wittAntiRBFunctionalEq_zero_iff (f : ℤ → ℂ) :
    wittAntiRBFunctionalEq 0 f ↔
      ∀ m n : ℤ,
        ((m : ℂ) - (n : ℂ)) * (f m * f n + f (m + n) * (f m + f n)) = 0 := by
  rw [wittAntiRBFunctionalEq_iff]
  constructor <;> intro h m n <;> have hmn := h m n <;> simp only [Int.cast_zero, add_zero,
    sub_zero] at hmn ⊢ <;> linear_combination -hmn

end FunctionalEquation

/-! ### Case 1: `k = 0` -/

section CaseZero

/-- The set `I = {m ∈ ℤ \ {0} | f m = 0}` in the `k = 0` analysis. -/
def wittZeroISet (f : ℤ → ℂ) : Set ℤ :=
  {m : ℤ | m ≠ 0 ∧ f m = 0}

/-- Membership characterization for `wittZeroISet`. -/
@[simp, grind =]
theorem mem_wittZeroISet_iff {f : ℤ → ℂ} {m : ℤ} :
    m ∈ wittZeroISet f ↔ m ≠ 0 ∧ f m = 0 := by
  rfl

/-- Definitional characterization of `wittZeroISet`. -/
theorem wittZeroISet_def (f : ℤ → ℂ) :
    wittZeroISet f = {m : ℤ | m ≠ 0 ∧ f m = 0} :=
  Set.ext fun _ ↦ mem_wittZeroISet_iff

/-- The set `J = {m ∈ ℤ \ {0} | f m = -2 * f 0}` in the `k = 0` analysis. -/
def wittZeroJSet (f : ℤ → ℂ) : Set ℤ :=
  {m : ℤ | m ≠ 0 ∧ f m = -2 * f 0}

/-- Membership characterization for `wittZeroJSet`. -/
@[simp, grind =]
theorem mem_wittZeroJSet_iff {f : ℤ → ℂ} {m : ℤ} :
    m ∈ wittZeroJSet f ↔ m ≠ 0 ∧ f m = -2 * f 0 := by
  rfl

/-- Definitional characterization of `wittZeroJSet`. -/
theorem wittZeroJSet_def (f : ℤ → ℂ) :
    wittZeroJSet f = {m : ℤ | m ≠ 0 ∧ f m = -2 * f 0} :=
  Set.ext fun _ ↦ mem_wittZeroJSet_iff

/-- `wittZeroISet f` and `wittZeroJSet f` are disjoint when `f 0 ≠ 0`. -/
theorem wittZeroISet_disjoint_wittZeroJSet {f : ℤ → ℂ} (hf0 : f 0 ≠ 0) :
    Disjoint (wittZeroISet f) (wittZeroJSet f) := by
  rw [Set.disjoint_left]
  intro m hmI hmJ
  rw [mem_wittZeroISet_iff] at hmI
  rw [mem_wittZeroJSet_iff] at hmJ
  have : -2 * f 0 = 0 := hmJ.2.symm.trans hmI.2
  exact hf0 (by linear_combination -this / 2)

/-- When `wittAntiRBFunctionalEq 0 f`, `wittZeroISet f ∪ wittZeroJSet f = {m | m ≠ 0}`. -/
theorem wittZeroISet_union_wittZeroJSet {f : ℤ → ℂ} (hf : wittAntiRBFunctionalEq 0 f) :
    wittZeroISet f ∪ wittZeroJSet f = {m : ℤ | m ≠ 0} := by
  ext m
  simp only [Set.mem_union, mem_wittZeroISet_iff, mem_wittZeroJSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
  · intro hm
    have h0 := (wittAntiRBFunctionalEq_zero_iff f).mp hf m 0
    simp only [Int.cast_zero, sub_zero, add_zero] at h0
    have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hfac : f m * (f m + 2 * f 0) = 0 := by
      have h1 : (m : ℂ) * (f m * (f m + 2 * f 0)) = 0 := by linear_combination h0
      exact (mul_eq_zero.mp h1).resolve_left hmC
    rcases mul_eq_zero.mp hfac with hfm | hfm
    · exact Or.inl ⟨hm, hfm⟩
    · exact Or.inr ⟨hm, by linear_combination hfm⟩

/-- Symmetry under negation: for nonzero `n`, `n ∈ wittZeroISet f ↔ -n ∈ wittZeroISet f`
whenever `wittAntiRBFunctionalEq 0 f` and `f 0 ≠ 0`. -/
theorem witt_zero_neg_mem_iff {f : ℤ → ℂ} (hf : wittAntiRBFunctionalEq 0 f) (hf0 : f 0 ≠ 0)
    {n : ℤ} (hn : n ≠ 0) :
    n ∈ wittZeroISet f ↔ -n ∈ wittZeroISet f := by
  have hneg : (-n : ℤ) ≠ 0 := neg_ne_zero.mpr hn
  have heq := (wittAntiRBFunctionalEq_zero_iff f).mp hf (-n) n
  simp only [Int.cast_neg, neg_add_cancel] at heq
  have h2n : (-n : ℂ) - (n : ℂ) ≠ 0 := by
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    intro hzero
    exact hnC (by linear_combination -hzero / 2)
  have hrel : f (-n) * f n + f 0 * (f (-n) + f n) = 0 :=
    (mul_eq_zero.mp heq).resolve_left h2n
  simp only [mem_wittZeroISet_iff, hn, hneg, ne_eq, not_false_eq_true, true_and]
  constructor
  · intro hfn
    rw [hfn, mul_zero, add_zero, zero_add] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left hf0
  · intro hfn
    rw [hfn, zero_mul, zero_add, zero_add] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left hf0

/-- Functional characterization for `k = 0`: every solution of `wittAntiRBFunctionalEq 0 f`
vanishes off `0`. -/
theorem witt_prop1 {f : ℤ → ℂ} (hf : wittAntiRBFunctionalEq 0 f) :
    ∀ m : ℤ, f m = if m = 0 then f 0 else 0 := by
  intro m
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)]
    by_cases hf0 : f 0 = 0
    · have h0 := (wittAntiRBFunctionalEq_zero_iff f).mp hf m 0
      simp only [Int.cast_zero, sub_zero, add_zero, hf0, mul_zero, zero_add] at h0
      have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm0
      have hsq : f m * f m = 0 := (mul_eq_zero.mp h0).resolve_left hmC
      exact mul_self_eq_zero.mp hsq
    · by_contra hfm
      have hmem : m ∈ wittZeroISet f ∪ wittZeroJSet f := by
        rw [wittZeroISet_union_wittZeroJSet hf]; exact hm0
      have hmJ : m ∈ wittZeroJSet f := by
        rcases hmem with hmI | hmJ
        · exact absurd hmI.2 hfm
        · exact hmJ
      have hnegI : -m ∉ wittZeroISet f := by
        rw [← witt_zero_neg_mem_iff hf hf0 hm0]
        intro hmI
        exact hfm hmI.2
      have hnegmem : -m ∈ wittZeroISet f ∪ wittZeroJSet f := by
        rw [wittZeroISet_union_wittZeroJSet hf]; exact neg_ne_zero.mpr hm0
      have hnegJ : -m ∈ wittZeroJSet f := hnegmem.resolve_left hnegI
      have hmval : f m = -2 * f 0 := hmJ.2
      have hnegval : f (-m) = -2 * f 0 := hnegJ.2
      have h2m := (wittAntiRBFunctionalEq_zero_iff f).mp hf (2 * m) (-m)
      have h3mC : ((2 * m : ℤ) : ℂ) - ((-m : ℤ) : ℂ) ≠ 0 := by
        push_cast
        have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm0
        intro hz
        exact hmC (by linear_combination hz / 3)
      have hrel : f (2 * m) * f (-m) + f (2 * m + -m) * (f (2 * m) + f (-m)) = 0 :=
        (mul_eq_zero.mp h2m).resolve_left h3mC
      rw [show 2 * m + -m = m by ring, hmval, hnegval] at hrel
      have hf2m : f (2 * m) = f 0 := by
        have hfac : (-2 * f 0) * (2 * (f (2 * m) - f 0)) = 0 := by linear_combination hrel
        have hnz : (-2 * f 0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hf0
        have hdiff : 2 * (f (2 * m) - f 0) = 0 := (mul_eq_zero.mp hfac).resolve_left hnz
        linear_combination hdiff / 2
      have h2mem : 2 * m ∈ wittZeroISet f ∪ wittZeroJSet f := by
        rw [wittZeroISet_union_wittZeroJSet hf]
        exact mul_ne_zero (by norm_num) hm0
      rcases h2mem with h2I | h2J
      · exact hf0 (hf2m.symm.trans h2I.2)
      · have : f 0 = -2 * f 0 := hf2m.symm.trans h2J.2
        exact hf0 (by linear_combination this / 3)

/-- Converse for `k = 0`: `fun m ↦ if m = 0 then α else 0` satisfies
`wittAntiRBFunctionalEq 0`. -/
theorem wittAntiRBFunctionalEq_zero_single (α : ℂ) :
    wittAntiRBFunctionalEq 0 (fun m ↦ if m = 0 then α else 0) := by
  rw [wittAntiRBFunctionalEq_zero_iff]
  intro m n
  by_cases hm : m = 0 <;> by_cases hn : n = 0
  · subst hm hn; simp
  · subst hm; simp [hn]
  · subst hn; simp [hm]
  · simp [hm, hn]

/-- Classification of all degree-`0` homogeneous anti-Rota-Baxter operators on `wittSubalgebra`. -/
theorem witt_homogOp_degree_zero_iff (R : wittSubalgebra →ₗ[ℂ] wittSubalgebra) :
    IsHomogeneousWittOp 0 R ∧ IsAntiRotaBaxterOp R ↔
      ∃ α : ℂ, R = wittHomogOp 0 (fun m ↦ if m = 0 then α else 0) := by
  constructor
  · rintro ⟨hHom, hRB⟩
    obtain ⟨f, rfl⟩ := exists_eq_wittHomogOp_of_isHomogeneousWittOp hHom
    have hf : wittAntiRBFunctionalEq 0 f := (isAntiRotaBaxterOp_wittHomogOp_iff 0 f).mp hRB
    refine ⟨f 0, ?_⟩
    rw [wittHomogOp_inj]
    funext m
    exact witt_prop1 hf m
  · rintro ⟨α, rfl⟩
    refine ⟨isHomogeneousWittOp_wittHomogOp 0 _, ?_⟩
    exact (isAntiRotaBaxterOp_wittHomogOp_iff 0 _).mpr (wittAntiRBFunctionalEq_zero_single α)

end CaseZero

/-! ### Case 2: `k ≠ 0` -/

section CaseNonzero

/-- When `k ≠ 0` and `f 0 = 0`, any solution of `wittAntiRBFunctionalEq k f` vanishes outside
`-k`. -/
theorem witt_prop2 {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ} (hf : wittAntiRBFunctionalEq k f)
    (hf0 : f 0 = 0) :
    ∃ α : ℂ, ∀ m : ℤ, f m = if m = -k then α else 0 := by
  refine ⟨f (-k), fun m ↦ ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    have h0nk : (0 : ℤ) ≠ -k := by omega
    rw [hf0, ite_eq_right_iff.mpr (fun h ↦ absurd h h0nk)]
  · by_cases hmk : m = -k
    · subst hmk; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmk)]
      have h0 := (wittAntiRBFunctionalEq_iff.mp hf) m 0
      simp only [Int.cast_zero, sub_zero, add_zero, hf0, mul_zero, zero_mul] at h0
      have hmkC : ((m : ℂ) + (k : ℂ)) ≠ 0 := by
        intro hzero
        apply hmk
        have hZ : ((m + k : ℤ) : ℂ) = 0 := by push_cast; exact hzero
        linarith [Int.cast_eq_zero.mp hZ]
      have hsq : f m * f m = 0 := by
        have hfac : ((m : ℂ) + (k : ℂ)) * (f m * f m) = 0 := by linear_combination -h0
        exact (mul_eq_zero.mp hfac).resolve_left hmkC
      exact mul_self_eq_zero.mp hsq

/-- For every `k : ℤ` and `α : ℂ`, `fun m ↦ if m = -k then α else 0` satisfies
`wittAntiRBFunctionalEq k`. -/
theorem wittAntiRBFunctionalEq_typeI (k : ℤ) (α : ℂ) :
    wittAntiRBFunctionalEq k (fun m ↦ if m = -k then α else 0) := by
  rw [wittAntiRBFunctionalEq_iff]
  intro m n
  by_cases hm : m = -k <;> by_cases hn : n = -k
  · subst hm hn; simp
  · subst hm
    by_cases hn0 : n = 0
    · subst hn0
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    · have hmn : -k + n ≠ -k := by omega
      simp [hn, hmn]
  · subst hn
    by_cases hm0 : m = 0
    · subst hm0
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    · have hmn : m + -k ≠ -k := by omega
      simp [hm, hmn]
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn), zero_mul, mul_zero, add_zero]

/-- The zero locus `ℐ = {m ∈ ℤ | f m = 0}` for `k ≠ 0`. -/
def wittISet (f : ℤ → ℂ) : Set ℤ :=
  {m : ℤ | f m = 0}

/-- Membership characterization for `wittISet`. -/
@[simp, grind =]
theorem mem_wittISet_iff {f : ℤ → ℂ} {m : ℤ} :
    m ∈ wittISet f ↔ f m = 0 := by
  rfl

/-- Definitional characterization of `wittISet`. -/
theorem wittISet_def (f : ℤ → ℂ) : wittISet f = {m : ℤ | f m = 0} :=
  Set.ext fun _ ↦ mem_wittISet_iff

/-- The active locus `𝒥 = {m ∈ ℤ | 2 * m ≠ k ∧ f 0 * (2 * m - k) + (m + k) * f m = 0}`. -/
def wittJSet (k : ℤ) (f : ℤ → ℂ) : Set ℤ :=
  {m : ℤ | 2 * m ≠ k ∧ f 0 * (2 * (m : ℂ) - (k : ℂ)) + ((m : ℂ) + (k : ℂ)) * f m = 0}

/-- Membership characterization for `wittJSet`. -/
@[simp, grind =]
theorem mem_wittJSet_iff {k : ℤ} {f : ℤ → ℂ} {m : ℤ} :
    m ∈ wittJSet k f ↔
      2 * m ≠ k ∧ f 0 * (2 * (m : ℂ) - (k : ℂ)) + ((m : ℂ) + (k : ℂ)) * f m = 0 := by
  rfl

/-- Definitional characterization of `wittJSet`. -/
theorem wittJSet_def (k : ℤ) (f : ℤ → ℂ) :
    wittJSet k f =
      {m : ℤ | 2 * m ≠ k ∧ f 0 * (2 * (m : ℂ) - (k : ℂ)) + ((m : ℂ) + (k : ℂ)) * f m = 0} :=
  Set.ext fun _ ↦ mem_wittJSet_iff

/-- The subset `𝒥_m = {n ∈ 𝒥 | m * n ∈ 𝒥}`. -/
def wittJSubSet (k : ℤ) (f : ℤ → ℂ) (m : ℤ) : Set ℤ :=
  {n ∈ wittJSet k f | m * n ∈ wittJSet k f}

/-- Membership characterization for `wittJSubSet`. -/
@[grind =]
theorem mem_wittJSubSet_iff {k : ℤ} {f : ℤ → ℂ} {m n : ℤ} :
    n ∈ wittJSubSet k f m ↔ n ∈ wittJSet k f ∧ m * n ∈ wittJSet k f := by
  rfl

/-- Definitional characterization of `wittJSubSet`. -/
theorem wittJSubSet_def (k : ℤ) (f : ℤ → ℂ) (m : ℤ) :
    wittJSubSet k f m = {n ∈ wittJSet k f | m * n ∈ wittJSet k f} :=
  Set.ext fun _ ↦ mem_wittJSubSet_iff

/-- The subset `ℐ_m = {n ∈ 𝒥 | m * n + k ∈ ℐ}`. -/
def wittISubSet (k : ℤ) (f : ℤ → ℂ) (m : ℤ) : Set ℤ :=
  {n ∈ wittJSet k f | m * n + k ∈ wittISet f}

/-- Membership characterization for `wittISubSet`. -/
@[grind =]
theorem mem_wittISubSet_iff {k : ℤ} {f : ℤ → ℂ} {m n : ℤ} :
    n ∈ wittISubSet k f m ↔ n ∈ wittJSet k f ∧ m * n + k ∈ wittISet f := by
  rfl

/-- Definitional characterization of `wittISubSet`. -/
theorem wittISubSet_def (k : ℤ) (f : ℤ → ℂ) (m : ℤ) :
    wittISubSet k f m = {n ∈ wittJSet k f | m * n + k ∈ wittISet f} :=
  Set.ext fun _ ↦ mem_wittISubSet_iff

/-- `0 ∈ wittJSet k f` whenever `k ≠ 0`. -/
theorem zero_mem_wittJSet {k : ℤ} (hk : k ≠ 0) (f : ℤ → ℂ) : 0 ∈ wittJSet k f := by
  rw [mem_wittJSet_iff]
  refine ⟨by omega, ?_⟩
  simp only [Int.cast_zero, mul_zero, zero_sub, zero_add]
  ring

/-- `-k ∈ wittISet f` when `k ≠ 0`, `wittAntiRBFunctionalEq k f`, and `f 0 ≠ 0`. -/
theorem neg_k_mem_wittISet {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ}
    (hf : wittAntiRBFunctionalEq k f) (hf0 : f 0 ≠ 0) :
    -k ∈ wittISet f := by
  rw [mem_wittISet_iff]
  have h0 := (wittAntiRBFunctionalEq_iff.mp hf) (-k) 0
  simp only [Int.cast_neg, Int.cast_zero, sub_zero, add_zero] at h0
  have hfac : f (-k) * f 0 * (-3 * (k : ℂ)) = 0 := by linear_combination -h0
  have hnz : f 0 * (-3 * (k : ℂ)) ≠ 0 := by
    refine mul_ne_zero hf0 (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hk))
  have hzero : f (-k) * (f 0 * (-3 * (k : ℂ))) = 0 := by linear_combination hfac
  exact (mul_eq_zero.mp hzero).resolve_right hnz

/-- `k ∈ wittISet f` when `k ≠ 0`, `wittAntiRBFunctionalEq k f`, and `f 0 ≠ 0`. -/
theorem k_mem_wittISet {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ}
    (hf : wittAntiRBFunctionalEq k f) (hf0 : f 0 ≠ 0) :
    k ∈ wittISet f := by
  have hnk : f (-k) = 0 := (mem_wittISet_iff).mp (neg_k_mem_wittISet hk hf hf0)
  have heq := (wittAntiRBFunctionalEq_iff.mp hf) k (-k)
  simp only [add_neg_cancel, hnk, mul_zero, zero_mul, add_zero, Int.cast_neg,
    sub_neg_eq_add] at heq
  have hfac : f k * (f 0 * (3 * (k : ℂ))) = 0 := by linear_combination -heq
  have hnz : f 0 * (3 * (k : ℂ)) ≠ 0 :=
    mul_ne_zero hf0 (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hk))
  rw [mem_wittISet_iff]
  exact (mul_eq_zero.mp hfac).resolve_right hnz

/-- If `2 * m = k` and `k ≠ 0`, then `m ∈ wittISet f`. -/
theorem half_k_mem_wittISet {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ}
    (hf : wittAntiRBFunctionalEq k f) {m : ℤ} (hm : 2 * m = k) :
    m ∈ wittISet f := by
  have hkC : (k : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hm.symm
  have h0 := (wittAntiRBFunctionalEq_iff.mp hf) m 0
  simp only [Int.cast_zero, sub_zero, add_zero, hkC] at h0
  have hm0 : m ≠ 0 := by omega
  have hfac : 3 * (m : ℂ) * (f m * f m) = 0 := by linear_combination -h0
  have hnz : 3 * (m : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm0)
  rw [mem_wittISet_iff]
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hnz)

/-- `wittISet f` and `wittJSet k f` are disjoint when `f 0 ≠ 0`. -/
theorem wittISet_disjoint_wittJSet {k : ℤ} {f : ℤ → ℂ} (hf0 : f 0 ≠ 0) :
    Disjoint (wittISet f) (wittJSet k f) := by
  rw [Set.disjoint_left]
  intro m hmI hmJ
  rw [mem_wittISet_iff] at hmI
  rw [mem_wittJSet_iff] at hmJ
  have h2m : (2 * (m : ℂ) - (k : ℂ)) ≠ 0 := by
    intro hzero
    apply hmJ.1
    have hZ : ((2 * m - k : ℤ) : ℂ) = 0 := by push_cast; exact hzero
    linarith [Int.cast_eq_zero.mp hZ]
  have heq : f 0 * (2 * (m : ℂ) - (k : ℂ)) = 0 := by
    have := hmJ.2
    rw [hmI, mul_zero, add_zero] at this
    exact this
  exact (mul_eq_zero.mp heq).elim hf0 h2m

/-- `wittISet f ∪ wittJSet k f = Set.univ` when `k ≠ 0` and `wittAntiRBFunctionalEq k f`. -/
theorem wittISet_union_wittJSet {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ}
    (hf : wittAntiRBFunctionalEq k f) :
    wittISet f ∪ wittJSet k f = Set.univ := by
  ext m
  simp only [Set.mem_union, mem_wittISet_iff, mem_wittJSet_iff, Set.mem_univ, iff_true]
  by_cases hfm : f m = 0
  · exact Or.inl hfm
  · right
    have h2m : 2 * m ≠ k := by
      intro hmk
      exact hfm (mem_wittISet_iff.mp (half_k_mem_wittISet hk hf hmk))
    refine ⟨h2m, ?_⟩
    have h0 := (wittAntiRBFunctionalEq_iff.mp hf) m 0
    simp only [Int.cast_zero, sub_zero, add_zero] at h0
    have hprod : f m * (f 0 * (2 * (m : ℂ) - (k : ℂ)) + ((m : ℂ) + (k : ℂ)) * f m) = 0 := by
      linear_combination -h0
    exact (mul_eq_zero.mp hprod).resolve_left hfm

private lemma mem_wittJSet_iff_not_mem_wittISet {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ}
    (hf : wittAntiRBFunctionalEq k f) (hf0 : f 0 ≠ 0) (m : ℤ) :
    m ∈ wittJSet k f ↔ m ∉ wittISet f := by
  constructor
  · intro hmJ hmI
    exact (Set.disjoint_left.mp (wittISet_disjoint_wittJSet hf0)) hmI hmJ
  · intro hmI
    have hmem : m ∈ wittISet f ∪ wittJSet k f := by
      rw [wittISet_union_wittJSet hk hf]; trivial
    exact hmem.resolve_left hmI

private lemma wittJSet_ne_zero {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ}
    (hf : wittAntiRBFunctionalEq k f) (hf0 : f 0 ≠ 0) {m : ℤ} (hm : m ∈ wittJSet k f) :
    f m ≠ 0 := by
  intro hfm
  exact (mem_wittJSet_iff_not_mem_wittISet hk hf hf0 m).mp hm hfm

/-- Explicit formula for `f m` on `m ∈ wittJSet k f`. -/
theorem wittJSet_value_eq {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ}
    (hf : wittAntiRBFunctionalEq k f) (hf0 : f 0 ≠ 0) {m : ℤ} (hm : m ∈ wittJSet k f) :
    ((m : ℂ) + (k : ℂ)) ≠ 0 ∧
      f m = (((k : ℂ) - 2 * (m : ℂ)) / ((m : ℂ) + (k : ℂ))) * f 0 := by
  have hmk : m ≠ -k := by
    intro h
    rw [h] at hm
    exact (Set.disjoint_left.mp (wittISet_disjoint_wittJSet hf0))
      (neg_k_mem_wittISet hk hf hf0) hm
  have hmkC : ((m : ℂ) + (k : ℂ)) ≠ 0 := by
    intro hz
    apply hmk
    have hZ : ((m + k : ℤ) : ℂ) = 0 := by push_cast; exact hz
    linarith [Int.cast_eq_zero.mp hZ]
  refine ⟨hmkC, ?_⟩
  have hrel := (mem_wittJSet_iff.mp hm).2
  field_simp [hmkC]
  linear_combination hrel

/-- Translation invariance of `wittISet f`: if `n ∈ wittJSet k f`, `m ≠ n`, and `m ≠ n + k`,
then `m ∈ wittISet f ↔ m + n ∈ wittISet f`. -/
theorem witt_lemma2_5 {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ} (hf : wittAntiRBFunctionalEq k f)
    (hf0 : f 0 ≠ 0) {m n : ℤ} (hn : n ∈ wittJSet k f) (hmn : m ≠ n) (hmnk : m ≠ n + k) :
    m ∈ wittISet f ↔ m + n ∈ wittISet f := by
  have hfn : f n ≠ 0 := wittJSet_ne_zero hk hf hf0 hn
  have heq := (wittAntiRBFunctionalEq_iff.mp hf) m n
  simp only [mem_wittISet_iff]
  constructor
  · intro hfm
    rw [hfm, zero_mul] at heq
    have hprod : f (m + n) * (f n * ((m : ℂ) - (n : ℂ) - (k : ℂ))) = 0 := by
      linear_combination -heq
    have hmnkC : ((m : ℂ) - (n : ℂ) - (k : ℂ)) ≠ 0 := by
      intro hz
      apply hmnk
      have hZ : ((m - n - k : ℤ) : ℂ) = 0 := by push_cast; exact hz
      linarith [Int.cast_eq_zero.mp hZ]
    exact (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hfn hmnkC)
  · intro hfmn
    rw [hfmn, zero_mul] at heq
    have hprod : f m * (f n * ((n : ℂ) - (m : ℂ))) = 0 := by linear_combination heq
    have hnmC : ((n : ℂ) - (m : ℂ)) ≠ 0 := by
      intro hz
      apply hmn
      have hZ : ((n - m : ℤ) : ℂ) = 0 := by push_cast; exact hz
      linarith [Int.cast_eq_zero.mp hZ]
    exact (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hfn hnmC)

/-- Multiplicative stability inclusions among the sets `wittJSubSet k f m`. -/
theorem witt_prop2_6 {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ} (hf : wittAntiRBFunctionalEq k f)
    (hf0 : f 0 ≠ 0) :
    (wittJSubSet k f 0 = wittJSet k f ∧ wittJSubSet k f 1 = wittJSet k f) ∧
    (∀ m : ℤ, m ≠ 0 →
      {n ∈ wittJSet k f | 2 * m * n ≠ -k} ∩ wittJSubSet k f m ⊆ wittJSubSet k f (-m)) ∧
    (∀ m : ℤ, m ≥ 2 →
      ({n ∈ wittJSet k f | 2 * n ≠ -k ∧ (m + 1) * n ≠ k} ∩ wittJSubSet k f (m - 1) ⊆
        wittJSubSet k f m) ∧
      ({n ∈ wittJSet k f | (m + 1) * n ≠ -k} ∩ wittJSubSet k f (1 - m) ⊆
        wittJSubSet k f (-m))) ∧
    (∀ m : ℤ, m ≥ 2 →
      ({n ∈ wittJSet k f | (2 * m - 1) * n ≠ k} ∩ wittJSubSet k f (1 - m) ⊆
        wittJSubSet k f m) ∧
      ({n ∈ wittJSet k f | 2 * n ≠ -k ∧ (2 * m - 1) * n ≠ -k} ∩ wittJSubSet k f (m - 1) ⊆
        wittJSubSet k f (-m))) := by
  have hpart1 : wittJSubSet k f 0 = wittJSet k f ∧ wittJSubSet k f 1 = wittJSet k f := by
    constructor <;> ext n <;> simp [mem_wittJSubSet_iff, zero_mem_wittJSet hk f]
  have hpart2 : ∀ m : ℤ, m ≠ 0 →
      {n ∈ wittJSet k f | 2 * m * n ≠ -k} ∩ wittJSubSet k f m ⊆ wittJSubSet k f (-m) := by
    intro m hm0 n ⟨⟨hnJ, h2mn⟩, ⟨_, hmnJ⟩⟩
    rw [mem_wittJSubSet_iff]
    refine ⟨hnJ, ?_⟩
    by_cases hn0 : n = 0
    · subst hn0; simpa using zero_mem_wittJSet hk f
    · rw [mem_wittJSet_iff_not_mem_wittISet hk hf hf0]
      intro hnegI
      have hne1 : -(m * n) ≠ m * n := by
        intro h
        have : m * n = 0 := by omega
        rcases mul_eq_zero.mp this with rfl | rfl <;> contradiction
      have hne2 : -(m * n) ≠ m * n + k := by
        rw [mul_assoc] at h2mn
        omega
      have h0I : (-(m * n) + m * n) ∈ wittISet f :=
        (witt_lemma2_5 hk hf hf0 hmnJ hne1 hne2).mp (by simpa [neg_mul] using hnegI)
      rw [neg_add_cancel] at h0I
      exact (mem_wittJSet_iff_not_mem_wittISet hk hf hf0 0).mp (zero_mem_wittJSet hk f) h0I
  have hneg1 : ∀ {n : ℤ}, n ∈ wittJSet k f → 2 * n ≠ -k → -n ∈ wittJSet k f := by
    intro n hnJ h2n
    have h1 := hpart2 1 one_ne_zero ⟨⟨hnJ, by simpa using h2n⟩,
      by rw [hpart1.2]; exact hnJ⟩
    simpa [mem_wittJSubSet_iff] using h1.2
  have hpart3 : ∀ m : ℤ, m ≥ 2 →
      ({n ∈ wittJSet k f | 2 * n ≠ -k ∧ (m + 1) * n ≠ k} ∩ wittJSubSet k f (m - 1) ⊆
        wittJSubSet k f m) ∧
      ({n ∈ wittJSet k f | (m + 1) * n ≠ -k} ∩ wittJSubSet k f (1 - m) ⊆
        wittJSubSet k f (-m)) := by
    intro m hm2
    refine ⟨?_, ?_⟩
    · intro n ⟨⟨hnJ, h2n, hm1n⟩, ⟨_, hm_1J⟩⟩
      rw [mem_wittJSubSet_iff]
      refine ⟨hnJ, ?_⟩
      by_cases hn0 : n = 0
      · subst hn0; simpa using zero_mem_wittJSet hk f
      · rw [mem_wittJSet_iff_not_mem_wittISet hk hf hf0]
        intro hmnI
        have hnegn : -n ∈ wittJSet k f := hneg1 hnJ h2n
        have hne1 : m * n ≠ -n := by
          intro h
          have : (m + 1) * n = 0 := by linear_combination h
          rcases mul_eq_zero.mp this with h1 | h2
          · omega
          · exact hn0 h2
        have hne2 : m * n ≠ -n + k := by
          intro h
          apply hm1n
          linear_combination h
        have hm1I : (m * n + -n) ∈ wittISet f :=
          (witt_lemma2_5 hk hf hf0 hnegn hne1 hne2).mp hmnI
        rw [show m * n + -n = (m - 1) * n by ring] at hm1I
        exact (mem_wittJSet_iff_not_mem_wittISet hk hf hf0 _).mp hm_1J hm1I
    · intro n ⟨⟨hnJ, hm1n⟩, ⟨_, h1mJ⟩⟩
      rw [mem_wittJSubSet_iff]
      refine ⟨hnJ, ?_⟩
      by_cases hn0 : n = 0
      · subst hn0; simpa using zero_mem_wittJSet hk f
      · rw [mem_wittJSet_iff_not_mem_wittISet hk hf hf0]
        intro hnegmnI
        have hne1 : -(m * n) ≠ n := by
          intro h
          have : (m + 1) * n = 0 := by linear_combination -h
          rcases mul_eq_zero.mp this with h1 | h2
          · omega
          · exact hn0 h2
        have hne2 : -(m * n) ≠ n + k := by
          intro h
          apply hm1n
          linear_combination -h
        have h1mI : (-(m * n) + n) ∈ wittISet f :=
          (witt_lemma2_5 hk hf hf0 hnJ hne1 hne2).mp (by simpa [neg_mul] using hnegmnI)
        rw [show -(m * n) + n = (1 - m) * n by ring] at h1mI
        exact (mem_wittJSet_iff_not_mem_wittISet hk hf hf0 _).mp h1mJ h1mI
  have hpart4 : ∀ m : ℤ, m ≥ 2 →
      ({n ∈ wittJSet k f | (2 * m - 1) * n ≠ k} ∩ wittJSubSet k f (1 - m) ⊆
        wittJSubSet k f m) ∧
      ({n ∈ wittJSet k f | 2 * n ≠ -k ∧ (2 * m - 1) * n ≠ -k} ∩ wittJSubSet k f (m - 1) ⊆
        wittJSubSet k f (-m)) := by
    intro m hm2
    refine ⟨?_, ?_⟩
    · intro n ⟨⟨hnJ, h2mn⟩, ⟨_, h1mJ⟩⟩
      rw [mem_wittJSubSet_iff]
      refine ⟨hnJ, ?_⟩
      by_cases hn0 : n = 0
      · subst hn0; simpa using zero_mem_wittJSet hk f
      · rw [mem_wittJSet_iff_not_mem_wittISet hk hf hf0]
        intro hmnI
        have hne1 : m * n ≠ (1 - m) * n := by
          intro h
          have : (2 * m - 1) * n = 0 := by linear_combination h
          rcases mul_eq_zero.mp this with h1 | h2
          · omega
          · exact hn0 h2
        have hne2 : m * n ≠ (1 - m) * n + k := by
          intro h
          apply h2mn
          linear_combination h
        have hnI : (m * n + (1 - m) * n) ∈ wittISet f :=
          (witt_lemma2_5 hk hf hf0 h1mJ hne1 hne2).mp hmnI
        rw [show m * n + (1 - m) * n = n by ring] at hnI
        exact (mem_wittJSet_iff_not_mem_wittISet hk hf hf0 n).mp hnJ hnI
    · intro n ⟨⟨hnJ, h2n, h2mn⟩, ⟨_, hm1J⟩⟩
      rw [mem_wittJSubSet_iff]
      refine ⟨hnJ, ?_⟩
      by_cases hn0 : n = 0
      · subst hn0; simpa using zero_mem_wittJSet hk f
      · rw [mem_wittJSet_iff_not_mem_wittISet hk hf hf0]
        intro hnegmnI
        have hne1 : -(m * n) ≠ (m - 1) * n := by
          intro h
          have : (2 * m - 1) * n = 0 := by linear_combination -h
          rcases mul_eq_zero.mp this with h1 | h2
          · omega
          · exact hn0 h2
        have hne2 : -(m * n) ≠ (m - 1) * n + k := by
          intro h
          apply h2mn
          linear_combination -h
        have hnegnI : (-(m * n) + (m - 1) * n) ∈ wittISet f :=
          (witt_lemma2_5 hk hf hf0 hm1J hne1 hne2).mp (by simpa [neg_mul] using hnegmnI)
        rw [show -(m * n) + (m - 1) * n = -n by ring] at hnegnI
        exact (mem_wittJSet_iff_not_mem_wittISet hk hf hf0 (-n)).mp (hneg1 hnJ h2n) hnegnI
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-- Inclusion `{n ∈ wittJSet k f | 2 * n ≠ -k} ⊆ ⋂ m, wittJSubSet k f m`. -/
theorem witt_cor2_7 {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ} (hf : wittAntiRBFunctionalEq k f)
    (hf0 : f 0 ≠ 0) :
    {n ∈ wittJSet k f | 2 * n ≠ -k} ⊆ ⋂ m : ℤ, wittJSubSet k f m := by
  intro n ⟨hnJ, h2n⟩
  rw [Set.mem_iInter]
  obtain ⟨hp1, hp2, hp3, hp4⟩ := witt_prop2_6 hk hf hf0
  have hnat : ∀ m : ℕ, n ∈ wittJSubSet k f m ∧ n ∈ wittJSubSet k f (-m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | m
      · simp only [Nat.cast_zero, neg_zero]
        rw [hp1.1]
        exact ⟨hnJ, hnJ⟩
      · rcases m with _ | m
        · have h1 : n ∈ wittJSubSet k f 1 := by rw [hp1.2]; exact hnJ
          have hm1 : n ∈ wittJSubSet k f (-1) :=
            hp2 1 one_ne_zero ⟨⟨hnJ, by simpa using h2n⟩, h1⟩
          simpa using ⟨h1, hm1⟩
        · rcases m with _ | m
          · have h1 : n ∈ wittJSubSet k f 1 := by rw [hp1.2]; exact hnJ
            have hm1 : n ∈ wittJSubSet k f (-1) :=
              hp2 1 one_ne_zero ⟨⟨hnJ, by simpa using h2n⟩, h1⟩
            by_cases hn0 : n = 0
            · subst hn0
              simp only [mem_wittJSubSet_iff, mul_zero]
              exact ⟨⟨hnJ, zero_mem_wittJSet hk f⟩, ⟨hnJ, zero_mem_wittJSet hk f⟩⟩
            · by_cases h3n : 3 * n = k
              · have h3neg : 3 * n ≠ -k := by omega
                have hm2 : n ∈ wittJSubSet k f (-2) :=
                  (hp3 2 (by norm_num)).2 ⟨⟨hnJ, by simpa using h3neg⟩, by simpa using hm1⟩
                have h4neg : 2 * (-2 : ℤ) * n ≠ -k := by omega
                have h2 : n ∈ wittJSubSet k f 2 := by
                  simpa using hp2 (-2) (by norm_num) ⟨⟨hnJ, h4neg⟩, hm2⟩
                simpa using ⟨h2, hm2⟩
              · have h2 : n ∈ wittJSubSet k f 2 :=
                  (hp3 2 (by norm_num)).1 ⟨⟨hnJ, h2n, by simpa using h3n⟩, by simpa using h1⟩
                have hm2 : n ∈ wittJSubSet k f (-2) := by
                  by_cases h3neg : 3 * n = -k
                  · have h4pos : 2 * (2 : ℤ) * n ≠ -k := by omega
                    exact hp2 2 (by norm_num) ⟨⟨hnJ, h4pos⟩, h2⟩
                  · exact (hp3 2 (by norm_num)).2
                      ⟨⟨hnJ, by simpa using h3neg⟩, by simpa using hm1⟩
                simpa using ⟨h2, hm2⟩
          · set d : ℕ := m + 3
            have hd_ge : (d : ℤ) ≥ 3 := by omega
            have hprev := ih (m + 2) (by omega)
            have hprev_pos : n ∈ wittJSubSet k f ((d : ℤ) - 1) := by
              convert hprev.1 using 2; push_cast [d]; ring
            have hprev_neg : n ∈ wittJSubSet k f (1 - (d : ℤ)) := by
              convert hprev.2 using 2; push_cast [d]; ring
            by_cases hn0 : n = 0
            · subst hn0
              simp only [mem_wittJSubSet_iff, mul_zero]
              exact ⟨⟨hnJ, zero_mem_wittJSet hk f⟩, ⟨hnJ, zero_mem_wittJSet hk f⟩⟩
            · have hpos : n ∈ wittJSubSet k f d := by
                by_cases hcond : ((d : ℤ) + 1) * n = k
                · have hne : (2 * (d : ℤ) - 1) * n ≠ k := by
                    intro h2
                    have : ((d : ℤ) - 2) * n = 0 := by linear_combination h2 - hcond
                    rcases mul_eq_zero.mp this with h1 | h2'
                    · omega
                    · exact hn0 h2'
                  exact (hp4 d (by omega)).1 ⟨⟨hnJ, hne⟩, hprev_neg⟩
                · exact (hp3 d (by omega)).1 ⟨⟨hnJ, h2n, hcond⟩, hprev_pos⟩
              have hneg : n ∈ wittJSubSet k f (-d) := by
                by_cases hcond : ((d : ℤ) + 1) * n = -k
                · have hne : (2 * (d : ℤ) - 1) * n ≠ -k := by
                    intro h2
                    have : ((d : ℤ) - 2) * n = 0 := by linear_combination h2 - hcond
                    rcases mul_eq_zero.mp this with h1 | h2'
                    · omega
                    · exact hn0 h2'
                  exact (hp4 d (by omega)).2 ⟨⟨hnJ, h2n, hne⟩, hprev_pos⟩
                · exact (hp3 d (by omega)).2 ⟨⟨hnJ, hcond⟩, hprev_neg⟩
              exact ⟨hpos, hneg⟩
  intro m
  rcases Int.eq_nat_or_neg m with ⟨a, rfl | rfl⟩
  · exact (hnat a).1
  · exact (hnat a).2

/-- Inclusions for the shifted sets `wittISubSet k f m`. -/
theorem witt_prop2_8 {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ} (hf : wittAntiRBFunctionalEq k f)
    (hf0 : f 0 ≠ 0) :
    wittISubSet k f 0 = wittJSet k f ∧
    (∀ m : ℤ, m ≠ 0 →
      {n ∈ wittJSet k f | 2 * n ≠ -k ∧ m * n ≠ k} ⊆ wittISubSet k f m) ∧
    (∀ m : ℤ, m ≠ 0 →
      {n ∈ wittJSet k f | 2 * n ≠ -k ∧ 2 * m * n ≠ -k} ⊆ wittISubSet k f m) := by
  have hp1 : wittISubSet k f 0 = wittJSet k f := by
    ext n
    simp [mem_wittISubSet_iff, k_mem_wittISet hk hf hf0]
  have hp2 : ∀ m : ℤ, m ≠ 0 →
      {n ∈ wittJSet k f | 2 * n ≠ -k ∧ m * n ≠ k} ⊆ wittISubSet k f m := by
    intro m hm0 n ⟨hnJ, h2n, hmnk⟩
    rw [mem_wittISubSet_iff]
    refine ⟨hnJ, ?_⟩
    by_cases hn0 : n = 0
    · subst hn0; simpa using k_mem_wittISet hk hf hf0
    · have hmnJ : m * n ∈ wittJSet k f := by
        have hmem := witt_cor2_7 hk hf hf0 ⟨hnJ, h2n⟩
        rw [Set.mem_iInter] at hmem
        exact ((mem_wittJSubSet_iff).mp (hmem m)).2
      have hne1 : k ≠ m * n := hmnk.symm
      have hne2 : k ≠ m * n + k := by
        intro h
        have : m * n = 0 := by omega
        rcases mul_eq_zero.mp this with rfl | rfl <;> contradiction
      have hkI := k_mem_wittISet hk hf hf0
      rw [add_comm]
      exact (witt_lemma2_5 hk hf hf0 hmnJ hne1 hne2).mp hkI
  have hp3 : ∀ m : ℤ, m ≠ 0 →
      {n ∈ wittJSet k f | 2 * n ≠ -k ∧ 2 * m * n ≠ -k} ⊆ wittISubSet k f m := by
    intro m hm0 n ⟨hnJ, h2n, h2mn⟩
    rw [mem_wittISubSet_iff]
    refine ⟨hnJ, ?_⟩
    by_cases hn0 : n = 0
    · subst hn0; simpa using k_mem_wittISet hk hf hf0
    · have hnegmnJ : -(m * n) ∈ wittJSet k f := by
        have hmem := witt_cor2_7 hk hf hf0 ⟨hnJ, h2n⟩
        rw [Set.mem_iInter] at hmem
        simpa [neg_mul] using ((mem_wittJSubSet_iff).mp (hmem (-m))).2
      have hne1 : m * n + k ≠ -(m * n) := by
        rw [mul_assoc] at h2mn
        omega
      have hne2 : m * n + k ≠ -(m * n) + k := by
        intro h
        have : m * n = 0 := by omega
        rcases mul_eq_zero.mp this with rfl | rfl <;> contradiction
      have hkI : (m * n + k + -(m * n)) ∈ wittISet f := by
        simpa using k_mem_wittISet hk hf hf0
      exact (witt_lemma2_5 hk hf hf0 hnegmnJ hne1 hne2).mpr hkI
  exact ⟨hp1, hp2, hp3⟩

/-- Inclusion `{n ∈ wittJSet k f | 2 * n ≠ -k} ⊆ ⋂ m, wittISubSet k f m`. -/
theorem witt_cor2_9 {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ} (hf : wittAntiRBFunctionalEq k f)
    (hf0 : f 0 ≠ 0) :
    {n ∈ wittJSet k f | 2 * n ≠ -k} ⊆ ⋂ m : ℤ, wittISubSet k f m := by
  intro n ⟨hnJ, h2n⟩
  rw [Set.mem_iInter]
  obtain ⟨hp1, hp2, hp3⟩ := witt_prop2_8 hk hf hf0
  intro m
  by_cases hm0 : m = 0
  · subst hm0; rw [hp1]; exact hnJ
  · by_cases hmn : m * n = k
    · have h2mn : 2 * m * n ≠ -k := by
        rw [mul_assoc, hmn]
        omega
      exact hp3 m hm0 ⟨hnJ, h2n, h2mn⟩
    · exact hp2 m hm0 ⟨hnJ, h2n, hmn⟩

/-- Periodicity and non-divisibility: if `n ∈ wittJSet k f` and `2 * n ≠ -k`,
then `¬ n ∣ k` and both `wittISet f` and `wittJSet k f` are invariant under shifts by `n * t`. -/
theorem witt_prop2_10 {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ} (hf : wittAntiRBFunctionalEq k f)
    (hf0 : f 0 ≠ 0) {n : ℤ} (hnJ : n ∈ wittJSet k f) (h2n : 2 * n ≠ -k) :
    ¬ n ∣ k ∧
    (∀ m : ℤ, m ∈ wittISet f → ∀ t : ℤ, m + n * t ∈ wittISet f) ∧
    (∀ m : ℤ, m ∈ wittJSet k f → ∀ t : ℤ, m + n * t ∈ wittJSet k f) := by
  have hcor7 := fun t ↦ ((mem_wittJSubSet_iff).mp ((Set.mem_iInter.mp
    (witt_cor2_7 hk hf hf0 ⟨hnJ, h2n⟩)) t)).2
  have hcor9 := fun t ↦ ((mem_wittISubSet_iff).mp ((Set.mem_iInter.mp
    (witt_cor2_9 hk hf hf0 ⟨hnJ, h2n⟩)) t)).2
  have hndvd : ¬ n ∣ k := by
    rintro ⟨t, hkt⟩
    have hkJ : k ∈ wittJSet k f := by
      have hkt' : t * n = k := by linarith
      simpa [hkt'] using hcor7 t
    exact (Set.disjoint_left.mp (wittISet_disjoint_wittJSet hf0))
      (k_mem_wittISet hk hf hf0) hkJ
  have hIshift : ∀ m : ℤ, m ∈ wittISet f → ∀ t : ℤ, m + n * t ∈ wittISet f := by
    intro m hmI t
    by_cases ht0 : t = 0
    · subst ht0; simpa using hmI
    · have hntJ : t * n ∈ wittJSet k f := hcor7 t
      have hntJ' : n * t ∈ wittJSet k f := by simpa [mul_comm] using hntJ
      by_cases hm1 : m = n * t
      · rw [hm1] at hmI
        exact absurd hmI ((mem_wittJSet_iff_not_mem_wittISet hk hf hf0 _).mp hntJ')
      · by_cases hm2 : m = n * t + k
        · rw [hm2]
          have h2tI : (2 * t) * n + k ∈ wittISet f := hcor9 (2 * t)
          simpa [show n * t + k + n * t = (2 * t) * n + k by ring] using h2tI
        · exact (witt_lemma2_5 hk hf hf0 hntJ' hm1 hm2).mp hmI
  have hJshift : ∀ m : ℤ, m ∈ wittJSet k f → ∀ t : ℤ, m + n * t ∈ wittJSet k f := by
    intro m hmJ t
    rw [mem_wittJSet_iff_not_mem_wittISet hk hf hf0]
    intro hmI
    have hm0I : m + n * t + n * (-t) ∈ wittISet f := hIshift (m + n * t) hmI (-t)
    rw [show m + n * t + n * (-t) = m by ring] at hm0I
    exact (mem_wittJSet_iff_not_mem_wittISet hk hf hf0 m).mp hmJ hm0I
  exact ⟨hndvd, hIshift, hJshift⟩

/-- Greatest common divisor subgroup inclusion: if `n₁ ∈ wittJSet k f` and `n₂ ∈ wittJSet k f`
satisfy `n₂ ≠ 0` and `2 * n₂ ≠ -k`, then `(Int.gcd n₁ n₂ : ℤ) * t ∈ wittJSet k f` for all `t`. -/
theorem witt_cor2_11 {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ} (hf : wittAntiRBFunctionalEq k f)
    (hf0 : f 0 ≠ 0) {n₁ n₂ : ℤ} (hn₁ : n₁ ∈ wittJSet k f) (hn₂ : n₂ ∈ wittJSet k f)
    (hn₂0 : n₂ ≠ 0) (h2n₂ : 2 * n₂ ≠ -k) (t : ℤ) :
    (Int.gcd n₁ n₂ : ℤ) * t ∈ wittJSet k f := by
  have hBez : (Int.gcd n₁ n₂ : ℤ) = n₁ * Int.gcdA n₁ n₂ + n₂ * Int.gcdB n₁ n₂ :=
    Int.gcd_eq_gcd_ab n₁ n₂
  have hshift2 := (witt_prop2_10 hk hf hf0 hn₂ h2n₂).2.2
  by_cases h2n₁ : 2 * n₁ = -k
  · have hsumJ : n₁ + n₂ ∈ wittJSet k f := by simpa using hshift2 n₁ hn₁ 1
    have h2sum : 2 * (n₁ + n₂) ≠ -k := by omega
    have hshiftS := (witt_prop2_10 hk hf hf0 hsumJ h2sum).2.2
    have hmul : (n₁ + n₂) * (Int.gcdA n₁ n₂ * t) ∈ wittJSet k f := by
      simpa using hshiftS 0 (zero_mem_wittJSet hk f) (Int.gcdA n₁ n₂ * t)
    have hfin := hshift2 _ hmul ((Int.gcdB n₁ n₂ - Int.gcdA n₁ n₂) * t)
    rwa [show (n₁ + n₂) * (Int.gcdA n₁ n₂ * t) +
        n₂ * ((Int.gcdB n₁ n₂ - Int.gcdA n₁ n₂) * t) =
      (n₁ * Int.gcdA n₁ n₂ + n₂ * Int.gcdB n₁ n₂) * t by ring, ← hBez] at hfin
  · have hshift1 := (witt_prop2_10 hk hf hf0 hn₁ h2n₁).2.2
    have hmul : n₁ * (Int.gcdA n₁ n₂ * t) ∈ wittJSet k f := by
      simpa using hshift1 0 (zero_mem_wittJSet hk f) (Int.gcdA n₁ n₂ * t)
    have hfin := hshift2 _ hmul (Int.gcdB n₁ n₂ * t)
    rwa [show n₁ * (Int.gcdA n₁ n₂ * t) + n₂ * (Int.gcdB n₁ n₂ * t) =
      (n₁ * Int.gcdA n₁ n₂ + n₂ * Int.gcdB n₁ n₂) * t by ring, ← hBez] at hfin

/-- Two-point active-locus characterization: if `2 * h = -k` and `h ∈ wittJSet k f`, then
`wittJSet k f = {0, h}` and `f m = δ_{m,0} f(0) + 4 δ_{2m,-k} f(0)` for all `m : ℤ`. -/
theorem witt_prop3 {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ} (hf : wittAntiRBFunctionalEq k f)
    (hf0 : f 0 ≠ 0) {h : ℤ} (hh : 2 * h = -k) (hhJ : h ∈ wittJSet k f) :
    wittJSet k f = {0, h} ∧
      ∀ m : ℤ, f m = (if m = 0 then f 0 else 0) + 4 * (if 2 * m = -k then f 0 else 0) := by
  have hh0 : h ≠ 0 := by omega
  have hpos : ∀ m : ℕ, m ≥ 2 → (m : ℤ) * h ∈ wittISet f := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [show ((2 : ℕ) : ℤ) * h = -k by norm_num; exact hh]
      exact neg_k_mem_wittISet hk hf hf0
    | succ m hm ih =>
      have hne1 : (m : ℤ) * h ≠ h := by
        intro h1
        have : ((m : ℤ) - 1) * h = 0 := by linear_combination h1
        rcases mul_eq_zero.mp this with h2 | h3 <;> omega
      have hne2 : (m : ℤ) * h ≠ h + k := by
        intro h1
        have hh' : h + k = -h := by omega
        have : ((m : ℤ) + 1) * h = 0 := by
          rw [hh'] at h1
          linear_combination h1
        rcases mul_eq_zero.mp this with h2 | h3 <;> omega
      have hnxt := (witt_lemma2_5 hk hf hf0 hhJ hne1 hne2).mp ih
      convert hnxt using 2
      push_cast; ring
  have hneg : ∀ m : ℕ, m ≥ 1 → -((m : ℤ) * h) ∈ wittISet f := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simpa using half_k_mem_wittISet hk hf (by omega : 2 * (-((1 : ℕ) : ℤ) * h) = k)
    | succ m hm ih =>
      have hne1 : -(((m : ℤ) + 1) * h) ≠ h := by
        intro h1
        have : ((m : ℤ) + 2) * h = 0 := by linear_combination -h1
        rcases mul_eq_zero.mp this with h2 | h3 <;> omega
      have hne2 : -(((m : ℤ) + 1) * h) ≠ h + k := by
        intro h1
        have hh' : h + k = -h := by omega
        have : (m : ℤ) * h = 0 := by
          rw [hh'] at h1
          linear_combination -h1
        rcases mul_eq_zero.mp this with h2 | h3 <;> omega
      have hsum : -(((m : ℤ) + 1) * h) + h ∈ wittISet f := by
        convert ih using 2; ring
      have hnxt := (witt_lemma2_5 hk hf hf0 hhJ hne1 hne2).mpr hsum
      convert hnxt using 2
      push_cast; ring
  have hJeq : wittJSet k f = {0, h} := by
    ext n₀
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hn₀J
      by_contra hnot
      push Not at hnot
      have h2n₀ : 2 * n₀ ≠ -k := by omega
      have hdJ : (Int.gcd h n₀ : ℤ) ∈ wittJSet k f := by
        simpa using witt_cor2_11 hk hf hf0 hhJ hn₀J hnot.1 h2n₀ 1
      have hdk : (Int.gcd h n₀ : ℤ) ∣ k := by
        have hdh : (Int.gcd h n₀ : ℤ) ∣ h := Int.gcd_dvd_left h n₀
        exact dvd_trans hdh ⟨-2, by omega⟩
      have h2d : 2 * (Int.gcd h n₀ : ℤ) = -k := by
        by_contra hne
        exact (witt_prop2_10 hk hf hf0 hdJ hne).1 hdk
      have hdh_eq : (Int.gcd h n₀ : ℤ) = h := by omega
      have hhn₀ : h ∣ n₀ := hdh_eq ▸ Int.gcd_dvd_right h n₀
      obtain ⟨m₀, rfl⟩ := hhn₀
      have hm₀0 : m₀ ≠ 0 := fun h0 ↦ hnot.1 (by simp [h0])
      have hm₀1 : m₀ ≠ 1 := fun h1 ↦ hnot.2 (by simp [h1])
      have hm₀I : h * m₀ ∈ wittISet f := by
        rcases Int.eq_nat_or_neg m₀ with ⟨a, rfl | rfl⟩
        · have ha : a ≥ 2 := by omega
          simpa [mul_comm] using hpos a ha
        · have ha : a ≥ 1 := by omega
          simpa [mul_comm, mul_neg] using hneg a ha
      exact (mem_wittJSet_iff_not_mem_wittISet hk hf hf0 _).mp hn₀J hm₀I
    · rintro (rfl | rfl)
      · exact zero_mem_wittJSet hk f
      · exact hhJ
  refine ⟨hJeq, fun m ↦ ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    simp [hk]
  · by_cases hmh : m = h
    · have hfh : f h = 4 * f 0 := by
        have hrel := (mem_wittJSet_iff.mp hhJ).2
        have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have h2hC : 2 * (h : ℂ) = -(k : ℂ) := by exact_mod_cast hh
        have h2 : (k : ℂ) * (f h - 4 * f 0) = 0 := by
          linear_combination 2 * hrel - (2 * f 0 + f h) * h2hC
        have hdiff : f h - 4 * f 0 = 0 := (mul_eq_zero.mp h2).resolve_left hkC
        linear_combination hdiff
      rw [hmh]
      simp [hh0, hh, hfh]
    · have hmnotJ : m ∉ wittJSet k f := by
        rw [hJeq]
        simp [hm0, hmh]
      have hmI : m ∈ wittISet f :=
        not_not.mp ((mem_wittJSet_iff_not_mem_wittISet hk hf hf0 m).not.mp hmnotJ)
      have h2m : ¬ (2 * m = -k) := by omega
      simp [hm0, h2m, (mem_wittISet_iff).mp hmI]

/-- Conditional subgroup characterization when `∀ h, 2 * h = -k → h ∉ wittJSet k f` and
`∃ x ∈ wittJSet k f, x ≠ 0` (whose hypotheses are shown jointly inconsistent in
`witt_prop4_hypotheses_false`). -/
theorem witt_prop4 {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ} (hf : wittAntiRBFunctionalEq k f)
    (hf0 : f 0 ≠ 0) (hnh : ∀ h : ℤ, 2 * h = -k → h ∉ wittJSet k f)
    (hnt : ∃ x ∈ wittJSet k f, x ≠ 0) :
    ∃ l : ℤ, l ≠ 0 ∧ l ∈ wittJSet k f ∧ ¬ l ∣ k ∧
      (∀ x ∈ wittJSet k f, x ≠ 0 → l.natAbs ≤ x.natAbs) ∧
      wittJSet k f = {m : ℤ | l ∣ m} ∧
      ∀ m : ℤ, f m =
        if l ∣ m then (((k : ℂ) - 2 * (m : ℂ)) / ((m : ℂ) + (k : ℂ))) * f 0 else 0 := by
  classical
  let P : ℕ → Prop := fun d ↦ d ≠ 0 ∧ ∃ x ∈ wittJSet k f, x.natAbs = d
  have hex : ∃ d : ℕ, P d := by
    obtain ⟨x, hxJ, hx0⟩ := hnt
    exact ⟨x.natAbs, Int.natAbs_ne_zero.mpr hx0, x, hxJ, rfl⟩
  let d₀ := Nat.find hex
  obtain ⟨hd₀0, l, hlJ, hlnat⟩ := Nat.find_spec hex
  have hl0 : l ≠ 0 := fun h0 ↦ hd₀0 (by simp [← hlnat, h0])
  have h2l : 2 * l ≠ -k := fun h2 ↦ hnh l h2 hlJ
  have hp10 := witt_prop2_10 hk hf hf0 hlJ h2l
  have hmin : ∀ x ∈ wittJSet k f, x ≠ 0 → l.natAbs ≤ x.natAbs := by
    intro x hxJ hx0
    rw [hlnat]
    exact Nat.find_min' hex ⟨Int.natAbs_ne_zero.mpr hx0, x, hxJ, rfl⟩
  have hJeq : wittJSet k f = {m : ℤ | l ∣ m} := by
    ext m
    rw [Set.mem_ofPred_eq]
    constructor
    · intro hmJ
      have hmodJ : m % l ∈ wittJSet k f := by
        have h := hp10.2.2 m hmJ (-(m / l))
        have heq : m + l * -(m / l) = m % l := by
          have hd := Int.mul_ediv_add_emod m l
          linarith
        rwa [heq] at h
      by_contra hndvd
      have hmod0 : m % l ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
      have hmod1 : 0 ≤ m % l := Int.emod_nonneg m hl0
      have hmod2 : m % l < (l.natAbs : ℤ) := Int.emod_lt m hl0
      have hlt : (m % l).natAbs < l.natAbs := by omega
      have hle := hmin (m % l) hmodJ hmod0
      omega
    · rintro ⟨t, rfl⟩
      simpa using hp10.2.2 0 (zero_mem_wittJSet hk f) t
  refine ⟨l, hl0, hlJ, hp10.1, hmin, hJeq, fun m ↦ ?_⟩
  by_cases hlm : l ∣ m
  · simp only [hlm, ↓reduceIte]
    have hmJ : m ∈ wittJSet k f := by rw [hJeq]; exact hlm
    exact (wittJSet_value_eq hk hf hf0 hmJ).2
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hlm)]
    have hmnotJ : m ∉ wittJSet k f := by rw [hJeq]; exact hlm
    exact (mem_wittISet_iff).mp
      (not_not.mp ((mem_wittJSet_iff_not_mem_wittISet hk hf hf0 m).not.mp hmnotJ))

/-- Mutual inconsistency of `k ≠ 0`, `wittAntiRBFunctionalEq k f`, `f 0 ≠ 0`,
`∀ h, 2 * h = -k → h ∉ wittJSet k f`, and `∃ x ∈ wittJSet k f, x ≠ 0`: evaluating the
functional equation at `(l, 2 * l)` forces `l = 0`. -/
theorem witt_prop4_hypotheses_false {k : ℤ} (hk : k ≠ 0) {f : ℤ → ℂ}
    (hf : wittAntiRBFunctionalEq k f) (hf0 : f 0 ≠ 0)
    (hnh : ∀ h : ℤ, 2 * h = -k → h ∉ wittJSet k f)
    (hnt : ∃ x ∈ wittJSet k f, x ≠ 0) : False := by
  obtain ⟨l, hl0, hlJ, _, _, hJeq, hform⟩ := witt_prop4 hk hf hf0 hnh hnt
  have h2lJ : 2 * l ∈ wittJSet k f := by rw [hJeq]; exact ⟨2, by ring⟩
  have h3lJ : 3 * l ∈ wittJSet k f := by rw [hJeq]; exact ⟨3, by ring⟩
  have h1nz : ((l : ℂ) + (k : ℂ)) ≠ 0 := (wittJSet_value_eq hk hf hf0 hlJ).1
  have h2nz : ((2 * l : ℤ) : ℂ) + (k : ℂ) ≠ 0 := (wittJSet_value_eq hk hf hf0 h2lJ).1
  have h3nz : ((3 * l : ℤ) : ℂ) + (k : ℂ) ≠ 0 := (wittJSet_value_eq hk hf hf0 h3lJ).1
  have hfl : f l = (((k : ℂ) - 2 * (l : ℂ)) / ((l : ℂ) + (k : ℂ))) * f 0 := by
    simpa [dvd_refl] using hform l
  have hf2l : f (2 * l) =
      (((k : ℂ) - 2 * ((2 * l : ℤ) : ℂ)) / (((2 * l : ℤ) : ℂ) + (k : ℂ))) * f 0 := by
    simpa [show l ∣ 2 * l from ⟨2, by ring⟩] using hform (2 * l)
  have hf3l : f (3 * l) =
      (((k : ℂ) - 2 * ((3 * l : ℤ) : ℂ)) / (((3 * l : ℤ) : ℂ) + (k : ℂ))) * f 0 := by
    simpa [show l ∣ 3 * l from ⟨3, by ring⟩] using hform (3 * l)
  have heq := (wittAntiRBFunctionalEq_iff.mp hf) l (2 * l)
  rw [show l + 2 * l = 3 * l by ring, hfl, hf2l, hf3l] at heq
  push_cast at heq h1nz h2nz h3nz
  have h3nz' : (l : ℂ) * 3 + (k : ℂ) ≠ 0 := fun h ↦ h3nz (by linear_combination h)
  have h72 : 72 * (l : ℂ) ^ 4 = 0 := by
    field_simp [h1nz, h2nz, h3nz', hf0] at heq
    linear_combination heq
  have hlC : (l : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hl0
  have hnz : 72 * (l : ℂ) ^ 4 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 4 hlC)
  exact hnz h72

end CaseNonzero

/-! ### Canonical Operator Families, Type III Counterexamples, and Repaired Classification -/

section Classification

/-- Type I homogeneous degree-`k` operator `R_k^α(L_m) = α δ_{m+2k,0} L_{m+k}`. -/
noncomputable def wittOpTypeI (k : ℤ) (α : ℂ) : wittSubalgebra →ₗ[ℂ] wittSubalgebra :=
  wittHomogOp k (fun m ↦ if m = -k then α else 0)

/-- Evaluation of `wittOpTypeI k α` on `wittGen m`. -/
@[simp, grind =]
theorem wittOpTypeI_apply_gen (k : ℤ) (α : ℂ) (m : ℤ) :
    wittOpTypeI k α (wittGen m) = (if m + 2 * k = 0 then α else 0) • wittGen (m + k) := by
  rw [wittOpTypeI, wittHomogOp_apply_gen]
  simp only [show (m + k = -k) ↔ (m + 2 * k = 0) by omega]

/-- Definitional characterization of `wittOpTypeI`. -/
theorem wittOpTypeI_def (k : ℤ) (α : ℂ) :
    wittOpTypeI k α = wittHomogOp k (fun m ↦ if m = -k then α else 0) :=
  wittBasis.ext fun m ↦ by
    simp only [wittBasis_apply, wittOpTypeI_apply_gen, wittHomogOp_apply_gen,
      show (m + k = -k) ↔ (m + 2 * k = 0) by omega]

/-- Every `wittOpTypeI k α` is homogeneous of degree `k`. -/
theorem isHomogeneousWittOp_wittOpTypeI (k : ℤ) (α : ℂ) :
    IsHomogeneousWittOp k (wittOpTypeI k α) := by
  rw [wittOpTypeI_def]; exact isHomogeneousWittOp_wittHomogOp k _

/-- Every `wittOpTypeI k α` is an anti-Rota-Baxter operator on `wittSubalgebra`. -/
theorem isAntiRotaBaxterOp_wittOpTypeI (k : ℤ) (α : ℂ) :
    IsAntiRotaBaxterOp (wittOpTypeI k α) := by
  rw [wittOpTypeI_def]
  exact (isAntiRotaBaxterOp_wittHomogOp_iff k _).mpr (wittAntiRBFunctionalEq_typeI k α)

/-- Single-point `𝒥 = {0}` homogeneous degree-`k` family `R_k^{0,γ}(L_m) = γ δ_{m+k,0} L_0`. -/
noncomputable def wittOpTypeZero (k : ℤ) (γ : ℂ) : wittSubalgebra →ₗ[ℂ] wittSubalgebra :=
  wittHomogOp k (fun m ↦ if m = 0 then γ else 0)

/-- Evaluation of `wittOpTypeZero k γ` on `wittGen m`. -/
@[simp, grind =]
theorem wittOpTypeZero_apply_gen (k : ℤ) (γ : ℂ) (m : ℤ) :
    wittOpTypeZero k γ (wittGen m) = (if m + k = 0 then γ else 0) • wittGen (m + k) := by
  rw [wittOpTypeZero, wittHomogOp_apply_gen]

/-- Definitional characterization of `wittOpTypeZero`. -/
theorem wittOpTypeZero_def (k : ℤ) (γ : ℂ) :
    wittOpTypeZero k γ = wittHomogOp k (fun m ↦ if m = 0 then γ else 0) :=
  wittBasis.ext fun m ↦ by simp [wittOpTypeZero_apply_gen]

/-- The `𝒥 = {0}` sequence `fun m ↦ if m = 0 then γ else 0` satisfies
`wittAntiRBFunctionalEq k`. -/
theorem wittAntiRBFunctionalEq_typeZero (k : ℤ) (γ : ℂ) :
    wittAntiRBFunctionalEq k (fun m ↦ if m = 0 then γ else 0) := by
  rw [wittAntiRBFunctionalEq_iff]
  intro m n
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]

/-- Every `wittOpTypeZero k γ` is homogeneous of degree `k`. -/
theorem isHomogeneousWittOp_wittOpTypeZero (k : ℤ) (γ : ℂ) :
    IsHomogeneousWittOp k (wittOpTypeZero k γ) := by
  rw [wittOpTypeZero_def]; exact isHomogeneousWittOp_wittHomogOp k _

/-- Every `wittOpTypeZero k γ` is an anti-Rota-Baxter operator on `wittSubalgebra`. -/
theorem isAntiRotaBaxterOp_wittOpTypeZero (k : ℤ) (γ : ℂ) :
    IsAntiRotaBaxterOp (wittOpTypeZero k γ) := by
  rw [wittOpTypeZero_def]
  exact (isAntiRotaBaxterOp_wittHomogOp_iff k _).mpr (wittAntiRBFunctionalEq_typeZero k γ)

/-- Type II homogeneous degree-`2k'` operator
`R_{2k'}^{'β}(L_m) = (β δ_{m+2k',0} + 4β δ_{m+3k',0}) L_{m+2k'}`. -/
noncomputable def wittOpTypeII (k' : ℤ) (β : ℂ) : wittSubalgebra →ₗ[ℂ] wittSubalgebra :=
  wittHomogOp (2 * k') (fun m ↦ (if m = 0 then β else 0) + 4 * (if m = -k' then β else 0))

/-- Evaluation of `wittOpTypeII k' β` on `wittGen m`. -/
@[simp, grind =]
theorem wittOpTypeII_apply_gen (k' : ℤ) (β : ℂ) (m : ℤ) :
    wittOpTypeII k' β (wittGen m) =
      ((if m + 2 * k' = 0 then β else 0) + 4 * (if m + 3 * k' = 0 then β else 0)) •
        wittGen (m + 2 * k') := by
  rw [wittOpTypeII, wittHomogOp_apply_gen]
  simp only [show (m + 2 * k' = -k') ↔ (m + 3 * k' = 0) by omega]

/-- Definitional characterization of `wittOpTypeII`. -/
theorem wittOpTypeII_def (k' : ℤ) (β : ℂ) :
    wittOpTypeII k' β =
      wittHomogOp (2 * k') (fun m ↦ (if m = 0 then β else 0) + 4 * (if m = -k' then β else 0)) :=
  wittBasis.ext fun m ↦ by
    simp only [wittBasis_apply, wittOpTypeII_apply_gen, wittHomogOp_apply_gen,
      show (m + 2 * k' = -k') ↔ (m + 3 * k' = 0) by omega]

/-- The Type II sequence satisfies `wittAntiRBFunctionalEq (2 * k')`. -/
theorem wittAntiRBFunctionalEq_typeII (k' : ℤ) (β : ℂ) :
    wittAntiRBFunctionalEq (2 * k')
      (fun m ↦ (if m = 0 then β else 0) + 4 * (if m = -k' then β else 0)) := by
  rw [wittAntiRBFunctionalEq_iff]
  intro m n
  by_cases hk0 : k' = 0
  · subst hk0
    by_cases hm0 : m = 0 <;> by_cases hn0 : n = 0 <;> simp [hm0, hn0]
  · by_cases hm0 : m = 0 <;> by_cases hn0 : n = 0 <;>
      by_cases hmk : m = -k' <;> by_cases hnk : n = -k'
    all_goals try (exfalso; omega)
    · subst hm0 hn0; simp
    · subst hm0; rw [hnk]; simp [hk0, show (-k' ≠ 0) by omega]; ring
    · subst hm0; simp [hn0, hnk]
    · subst hn0; rw [hmk]; simp [hk0, show (-k' ≠ 0) by omega]; ring
    · subst hn0; simp [hm0, hmk]
    · rw [hmk, hnk]
      simp [show (-k' + -k' ≠ 0) by omega, show (-k' + -k' ≠ -k') by omega]
    · rw [hmk]
      by_cases hmn0 : -k' + n = 0
      · rw [show n = k' by omega]
        simp only [show ¬ (-k' = 0) by omega, show ¬ (k' = 0) by omega,
          show ¬ (0 = -k') by omega, show ¬ (k' = -k') by omega, ↓reduceIte,
          neg_add_cancel, zero_add, Int.cast_neg, Int.cast_mul]
        push_cast; ring
      · simp [hn0, hnk, hmn0, show (-k' + n ≠ -k') by omega]
    · rw [hnk]
      by_cases hmn0 : m + -k' = 0
      · rw [show m = k' by omega]
        simp only [show ¬ (-k' = 0) by omega, show ¬ (k' = 0) by omega,
          show ¬ (0 = -k') by omega, show ¬ (k' = -k') by omega, ↓reduceIte,
          add_neg_cancel, zero_add, Int.cast_neg, Int.cast_mul]
        push_cast; ring
      · simp [hm0, hmk, hmn0, show (m + -k' ≠ -k') by omega]
    · simp [hm0, hn0, hmk, hnk]

/-- Every `wittOpTypeII k' β` is homogeneous of degree `2 * k'`. -/
theorem isHomogeneousWittOp_wittOpTypeII (k' : ℤ) (β : ℂ) :
    IsHomogeneousWittOp (2 * k') (wittOpTypeII k' β) := by
  rw [wittOpTypeII_def]; exact isHomogeneousWittOp_wittHomogOp (2 * k') _

/-- Every `wittOpTypeII k' β` is an anti-Rota-Baxter operator on `wittSubalgebra`. -/
theorem isAntiRotaBaxterOp_wittOpTypeII (k' : ℤ) (β : ℂ) :
    IsAntiRotaBaxterOp (wittOpTypeII k' β) := by
  rw [wittOpTypeII_def]
  exact (isAntiRotaBaxterOp_wittHomogOp_iff (2 * k') _).mpr
    (wittAntiRBFunctionalEq_typeII k' β)

/-- Stated periodic operator family
`R_k^{l,γ}(L_m) = ((k - 2m)/(m + 2k)) γ δ_{m+k, lℤ} L_{m+k}`. -/
noncomputable def wittOpTypeIIIStated (k l : ℤ) (γ : ℂ) :
    wittSubalgebra →ₗ[ℂ] wittSubalgebra :=
  wittHomogOp k
    (fun r ↦ if l ∣ r then (((3 * (k : ℂ) - 2 * (r : ℂ)) / ((r : ℂ) + (k : ℂ))) * γ) else 0)

/-- Evaluation of `wittOpTypeIIIStated k l γ` on `wittGen m`. -/
@[simp, grind =]
theorem wittOpTypeIIIStated_apply_gen (k l : ℤ) (γ : ℂ) (m : ℤ) :
    wittOpTypeIIIStated k l γ (wittGen m) =
      (if l ∣ m + k then (((k : ℂ) - 2 * (m : ℂ)) / ((m : ℂ) + 2 * (k : ℂ))) * γ else 0) •
        wittGen (m + k) := by
  rw [wittOpTypeIIIStated, wittHomogOp_apply_gen]
  by_cases hd : l ∣ m + k
  · simp only [hd, ↓reduceIte]; congr 2; push_cast; ring
  · simp [hd]

/-- Adjusted-denominator periodic operator variant `((k - 2m)/(m + k)) γ δ_{m+k, lℤ} L_{m+k}`. -/
noncomputable def wittOpTypeIIIAlt (k l : ℤ) (γ : ℂ) :
    wittSubalgebra →ₗ[ℂ] wittSubalgebra :=
  wittHomogOp k
    (fun r ↦ if l ∣ r then (((3 * (k : ℂ) - 2 * (r : ℂ)) / (r : ℂ)) * γ) else 0)

/-- Evaluation of `wittOpTypeIIIAlt k l γ` on `wittGen m`. -/
@[simp, grind =]
theorem wittOpTypeIIIAlt_apply_gen (k l : ℤ) (γ : ℂ) (m : ℤ) :
    wittOpTypeIIIAlt k l γ (wittGen m) =
      (if l ∣ m + k then (((k : ℂ) - 2 * (m : ℂ)) / ((m : ℂ) + (k : ℂ))) * γ else 0) •
        wittGen (m + k) := by
  rw [wittOpTypeIIIAlt, wittHomogOp_apply_gen]
  by_cases hd : l ∣ m + k
  · simp only [hd, ↓reduceIte]; congr 2; push_cast; ring
  · simp [hd]

/-- `wittOpTypeIIIStated 1 2 1` fails `IsAntiRotaBaxterOp` on `(wittGen 1, wittGen 3)`. -/
theorem witt_thm2_14_III_counterexample :
    ¬ IsAntiRotaBaxterOp (wittOpTypeIIIStated 1 2 1) := by
  intro hRB
  have h := hRB.map_lie (wittGen 1) (wittGen 3)
  have h1 : wittOpTypeIIIStated 1 2 1 (wittGen 1) = (-1 / 3 : ℂ) • wittGen 2 := by
    rw [wittOpTypeIIIStated_apply_gen]
    have hd : (2 : ℤ) ∣ 1 + 1 := ⟨1, by ring⟩
    simp only [hd, ↓reduceIte, Int.cast_one]
    congr 1; norm_num
  have h3 : wittOpTypeIIIStated 1 2 1 (wittGen 3) = (-1 : ℂ) • wittGen 4 := by
    rw [wittOpTypeIIIStated_apply_gen]
    have hd : (2 : ℤ) ∣ 3 + 1 := ⟨2, by ring⟩
    simp only [hd, ↓reduceIte, Int.cast_one]
    congr 1; norm_num
  have h5 : wittOpTypeIIIStated 1 2 1 (wittGen 5) = (-9 / 7 : ℂ) • wittGen 6 := by
    rw [wittOpTypeIIIStated_apply_gen]
    have hd : (2 : ℤ) ∣ 5 + 1 := ⟨3, by ring⟩
    simp only [hd, ↓reduceIte, Int.cast_one]
    congr 1; norm_num
  rw [h1, h3] at h
  simp only [smul_lie, lie_smul, lie_wittGen, smul_smul, show (2 : ℤ) + 4 = 6 by norm_num,
    show (2 : ℤ) + 3 = 5 by norm_num, show (1 : ℤ) + 4 = 5 by norm_num, ← add_smul,
    map_smul, h5, ← neg_smul] at h
  have hc := congrArg (wittBasis.coord 6) h
  simp only [map_smul, ← wittBasis_apply 6, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at hc
  norm_num at hc

/-- `wittOpTypeIIIAlt 1 2 1` also fails `IsAntiRotaBaxterOp` on `(wittGen 1, wittGen 3)`. -/
theorem witt_thm2_14_III_alt_counterexample :
    ¬ IsAntiRotaBaxterOp (wittOpTypeIIIAlt 1 2 1) := by
  intro hRB
  have h := hRB.map_lie (wittGen 1) (wittGen 3)
  have h1 : wittOpTypeIIIAlt 1 2 1 (wittGen 1) = (-1 / 2 : ℂ) • wittGen 2 := by
    rw [wittOpTypeIIIAlt_apply_gen]
    have hd : (2 : ℤ) ∣ 1 + 1 := ⟨1, by ring⟩
    simp only [hd, ↓reduceIte, Int.cast_one]
    congr 1; norm_num
  have h3 : wittOpTypeIIIAlt 1 2 1 (wittGen 3) = (-5 / 4 : ℂ) • wittGen 4 := by
    rw [wittOpTypeIIIAlt_apply_gen]
    have hd : (2 : ℤ) ∣ 3 + 1 := ⟨2, by ring⟩
    simp only [hd, ↓reduceIte, Int.cast_one]
    congr 1; norm_num
  have h5 : wittOpTypeIIIAlt 1 2 1 (wittGen 5) = (-3 / 2 : ℂ) • wittGen 6 := by
    rw [wittOpTypeIIIAlt_apply_gen]
    have hd : (2 : ℤ) ∣ 5 + 1 := ⟨3, by ring⟩
    simp only [hd, ↓reduceIte, Int.cast_one]
    congr 1; norm_num
  rw [h1, h3] at h
  simp only [smul_lie, lie_smul, lie_wittGen, smul_smul, show (2 : ℤ) + 4 = 6 by norm_num,
    show (2 : ℤ) + 3 = 5 by norm_num, show (1 : ℤ) + 4 = 5 by norm_num, ← add_smul,
    map_smul, h5, ← neg_smul] at h
  have hc := congrArg (wittBasis.coord 6) h
  simp only [map_smul, ← wittBasis_apply 6, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at hc
  norm_num at hc

/-- Complete classification of solutions to `wittAntiRBFunctionalEq k f` for `k ≠ 0`. -/
theorem wittAntiRBFunctionalEq_classification {k : ℤ} (hk : k ≠ 0) (f : ℤ → ℂ) :
    wittAntiRBFunctionalEq k f ↔
      (∃ α : ℂ, ∀ m : ℤ, f m = if m = -k then α else 0) ∨
      (∃ γ : ℂ, γ ≠ 0 ∧ ∀ m : ℤ, f m = if m = 0 then γ else 0) ∨
      (∃ k' : ℤ, k = 2 * k' ∧ ∃ β : ℂ, β ≠ 0 ∧
        ∀ m : ℤ, f m = (if m = 0 then β else 0) + 4 * (if m = -k' then β else 0)) := by
  constructor
  · intro hf
    by_cases hf0 : f 0 = 0
    · exact Or.inl (witt_prop2 hk hf hf0)
    · by_cases hex : ∃ h : ℤ, 2 * h = -k ∧ h ∈ wittJSet k f
      · obtain ⟨h, hh, hhJ⟩ := hex
        refine Or.inr (Or.inr ⟨-h, by omega, f 0, hf0, fun m ↦ ?_⟩)
        have hp3 := (witt_prop3 hk hf hf0 hh hhJ).2 m
        simpa [show (2 * m = -k) ↔ (m = -(-h)) by omega] using hp3
      · push Not at hex
        have hno : ¬ ∃ x ∈ wittJSet k f, x ≠ 0 :=
          fun hnt ↦ witt_prop4_hypotheses_false hk hf hf0 hex hnt
        push Not at hno
        refine Or.inr (Or.inl ⟨f 0, hf0, fun m ↦ ?_⟩)
        by_cases hm0 : m = 0
        · subst hm0; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)]
          have hmnotJ : m ∉ wittJSet k f := fun hmJ ↦ hm0 (hno m hmJ)
          exact (mem_wittISet_iff).mp
            (not_not.mp ((mem_wittJSet_iff_not_mem_wittISet hk hf hf0 m).not.mp hmnotJ))
  · rintro (⟨α, hα⟩ | ⟨γ, _, hγ⟩ | ⟨k', rfl, β, _, hβ⟩)
    · convert wittAntiRBFunctionalEq_typeI k α using 1; exact funext hα
    · convert wittAntiRBFunctionalEq_typeZero k γ using 1; exact funext hγ
    · convert wittAntiRBFunctionalEq_typeII k' β using 1; exact funext hβ

/-- Complete classification of homogeneous anti-Rota-Baxter operators of degree `k` on
`wittSubalgebra`. -/
theorem isHomogeneousWittOp_and_antiRB_iff (k : ℤ)
    (R : wittSubalgebra →ₗ[ℂ] wittSubalgebra) :
    IsHomogeneousWittOp k R ∧ IsAntiRotaBaxterOp R ↔
      (k = 0 ∧ ∃ α : ℂ, R = wittOpTypeI 0 α) ∨
      (k ≠ 0 ∧ ¬ Even k ∧
        ((∃ α : ℂ, R = wittOpTypeI k α) ∨
         (∃ γ : ℂ, γ ≠ 0 ∧ R = wittOpTypeZero k γ))) ∨
      (k ≠ 0 ∧ Even k ∧
        ((∃ α : ℂ, R = wittOpTypeI k α) ∨
         (∃ γ : ℂ, γ ≠ 0 ∧ R = wittOpTypeZero k γ) ∨
         (∃ k' : ℤ, k = 2 * k' ∧ ∃ β : ℂ, β ≠ 0 ∧ R = wittOpTypeII k' β))) := by
  constructor
  · rintro ⟨hHom, hRB⟩
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨α, rfl⟩ := (witt_homogOp_degree_zero_iff R).mp ⟨hHom, hRB⟩
      refine Or.inl ⟨rfl, α, ?_⟩
      rw [wittOpTypeI_def, neg_zero]
    · obtain ⟨f, rfl⟩ := exists_eq_wittHomogOp_of_isHomogeneousWittOp hHom
      have hf : wittAntiRBFunctionalEq k f := (isAntiRotaBaxterOp_wittHomogOp_iff k f).mp hRB
      rcases (wittAntiRBFunctionalEq_classification hk0 f).mp hf with
        ⟨α, hα⟩ | ⟨γ, hγ0, hγ⟩ | ⟨k', hk2, β, hβ0, hβ⟩
      · have hR : wittHomogOp k f = wittOpTypeI k α := by
          rw [wittOpTypeI_def, wittHomogOp_inj]; exact funext hα
        by_cases hev : Even k
        · exact Or.inr (Or.inr ⟨hk0, hev, Or.inl ⟨α, hR⟩⟩)
        · exact Or.inr (Or.inl ⟨hk0, hev, Or.inl ⟨α, hR⟩⟩)
      · have hR : wittHomogOp k f = wittOpTypeZero k γ := by
          rw [wittOpTypeZero_def, wittHomogOp_inj]; exact funext hγ
        by_cases hev : Even k
        · exact Or.inr (Or.inr ⟨hk0, hev, Or.inr (Or.inl ⟨γ, hγ0, hR⟩)⟩)
        · exact Or.inr (Or.inl ⟨hk0, hev, Or.inr ⟨γ, hγ0, hR⟩⟩)
      · have hev : Even k := ⟨k', by omega⟩
        have hR : wittHomogOp k f = wittOpTypeII k' β := by
          subst hk2
          rw [wittOpTypeII_def, wittHomogOp_inj]
          exact funext hβ
        exact Or.inr (Or.inr ⟨hk0, hev, Or.inr (Or.inr ⟨k', hk2, β, hβ0, hR⟩)⟩)
  · rintro (⟨rfl, α, rfl⟩ | ⟨_, _, (⟨α, rfl⟩ | ⟨γ, _, rfl⟩)⟩ |
      ⟨_, _, (⟨α, rfl⟩ | ⟨γ, _, rfl⟩ | ⟨k', rfl, β, _, rfl⟩)⟩)
    · exact ⟨isHomogeneousWittOp_wittOpTypeI 0 α, isAntiRotaBaxterOp_wittOpTypeI 0 α⟩
    · exact ⟨isHomogeneousWittOp_wittOpTypeI k α, isAntiRotaBaxterOp_wittOpTypeI k α⟩
    · exact ⟨isHomogeneousWittOp_wittOpTypeZero k γ, isAntiRotaBaxterOp_wittOpTypeZero k γ⟩
    · exact ⟨isHomogeneousWittOp_wittOpTypeI k α, isAntiRotaBaxterOp_wittOpTypeI k α⟩
    · exact ⟨isHomogeneousWittOp_wittOpTypeZero k γ, isAntiRotaBaxterOp_wittOpTypeZero k γ⟩
    · exact ⟨isHomogeneousWittOp_wittOpTypeII k' β, isAntiRotaBaxterOp_wittOpTypeII k' β⟩

end Classification

end Papers.arxiv_2411_14731
