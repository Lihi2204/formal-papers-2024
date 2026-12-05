module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A binary version of the
   Mahler-Popken complexity function", arXiv:2403.20073, https://arxiv.org/abs/2403.20073.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20073.IntegerComplexity

/-!
# The $m$-ary and Binary Complexity Functions and Their Recursion

This module formalizes the core definitions and dynamic-programming recursion from Sections 1
and 2 of John M. Campbell, *"A binary version of the Mahler–Popken complexity function"*
(`arXiv:2403.20073`), stated directly on the canonical expression-tree carrier `Nat.AddMulExpr`
and Mahler–Popken complexity `Nat.integerComplexity`.

Following the standing convention of the source paper that natural numbers are positive integers
$\{1, 2, \dots\}$, positive-integer hypotheses are explicitly guarded by `1 ≤ n` and `1 ≤ m`,
while totalized values at `n = 0` or `m = 0` are cleanly characterized (`0` in `ℕ`, `⊤` in `ℕ∞`).

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- Section 1 background examples: `example_six_tree`, `example_six_isUnary`, `example_six_eval`,
  `example_six_leafCount`, `example_six_complexity`, and `integerComplexity_bounds`.
- Definition 1: `IsMAry`, `mAryComplexity`, `mAryComplexityENat`,
  minimal-tree existence (`exists_isMAry_eval_eq_and_leafCount_eq`), antitonicity in `m`
  (`mAryComplexity_anti`), subadditivity (`mAryComplexity_add_le`), submultiplicativity
  (`mAryComplexity_mul_le`), and the lower bound `two_le_mAryComplexity_of_lt`.
- Unary specialization: `isMAry_one_iff_isUnary`, `mAryComplexity_one`, `mAryComplexity_one_eq`,
  `mAryComplexityENat_one`.
- Binary complexity (`m = 2`): `binaryComplexity`, exact small evaluations (`0`, `1`, `2`, `3`),
  comparison `binaryComplexity_le_integerComplexity`, subadditivity and submultiplicativity
  (`\eqref{basicinequalitiesbinary}`), and the power-of-two upper bound
  `binaryComplexity_two_pow_le`.
- Proposition 1: proper-divisor and unrestricted-divisor
  recursions `mAryComplexity_eq_sInf_proper`, `mAryComplexity_eq_sInf`, the eventual forms
  `mAryComplexity_recursion_eventually` and `mAryComplexity_recursion_proper_eventually`, binary
  specializations `binaryComplexity_eq_sInf_proper` and `binaryComplexity_eq_sInf` for `3 ≤ n`, and
  sharpness at `n = m` (`mAryComplexity_recursion_sharp`, `mAryComplexity_recursion_sharp_all`).
-/

public section

namespace Papers.arxiv_2403_20073

open _root_.Nat

/-! ### 1. Background Examples for Mahler–Popken Integer Complexity -/

/-- Witness unary expression tree `(1 + 1) * ((1 + 1) + 1)` realizing `6` with five leaves. -/
def example_six_tree : Nat.AddMulExpr :=
  .mul (.add (.leaf 1) (.leaf 1)) (.add (.add (.leaf 1) (.leaf 1)) (.leaf 1))

/-- Definitional equality for `example_six_tree`. -/
theorem example_six_tree_def :
    example_six_tree =
      .mul (.add (.leaf 1) (.leaf 1)) (.add (.add (.leaf 1) (.leaf 1)) (.leaf 1)) := by
  rfl

/-- The witness expression tree for `6` is unary. -/
theorem example_six_isUnary : example_six_tree.IsUnary := by
  simp [example_six_tree_def]

/-- The witness expression tree for `6` evaluates to `6`. -/
theorem example_six_eval : example_six_tree.eval = 6 := by
  simp [example_six_tree_def]

/-- The witness expression tree for `6` has five leaves. -/
theorem example_six_leafCount : example_six_tree.leafCount = 5 := by
  simp [example_six_tree_def]

/-- The Mahler–Popken integer complexity of `6` equals `5`. -/
theorem example_six_complexity : Nat.integerComplexity 6 = 5 :=
  Nat.integerComplexity_six

/-- Classical logarithmic bounds `3 log₃(n) ≤ ‖n‖ ≤ 3 log₂(n)` for every integer `2 ≤ n`. -/
theorem integerComplexity_bounds {n : ℕ} (hn : 2 ≤ n) :
    3 * Real.logb 3 (n : ℝ) ≤ (Nat.integerComplexity n : ℝ) ∧
      (Nat.integerComplexity n : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) :=
  ⟨Nat.three_mul_logb_three_le_integerComplexity (by omega),
    Nat.integerComplexity_le_three_mul_logb_two hn⟩

/-! ### 2. $m$-ary Expression Trees and Complexity -/

/-- Predicate asserting that every leaf of an arithmetic expression tree lies in `{1, ..., m}`. -/
def IsMAry (m : ℕ) (e : Nat.AddMulExpr) : Prop :=
  e.AllLeaves (fun x ↦ 1 ≤ x ∧ x ≤ m)

/-- Definitional equality for `IsMAry`. -/
theorem isMAry_def (m : ℕ) (e : Nat.AddMulExpr) :
    IsMAry m e = e.AllLeaves (fun x ↦ 1 ≤ x ∧ x ≤ m) := by
  rfl

/-- Unfolding equivalence for `IsMAry`. -/
theorem isMAry_iff {m : ℕ} {e : Nat.AddMulExpr} :
    IsMAry m e ↔ e.AllLeaves (fun x ↦ 1 ≤ x ∧ x ≤ m) :=
  Iff.rfl

/-- A leaf node is `m`-ary if and only if its constant lies between `1` and `m`. -/
@[simp, grind =]
theorem isMAry_leaf (m val : ℕ) : IsMAry m (.leaf val) ↔ 1 ≤ val ∧ val ≤ m := by
  rw [isMAry_iff, Nat.AddMulExpr.allLeaves_leaf]

/-- An addition node is `m`-ary if and only if both subtrees are `m`-ary. -/
@[simp, grind =]
theorem isMAry_add (m : ℕ) (left right : Nat.AddMulExpr) :
    IsMAry m (.add left right) ↔ IsMAry m left ∧ IsMAry m right := by
  rw [isMAry_iff, Nat.AddMulExpr.allLeaves_add, ← isMAry_iff, ← isMAry_iff]

/-- A multiplication node is `m`-ary if and only if both subtrees are `m`-ary. -/
@[simp, grind =]
theorem isMAry_mul (m : ℕ) (left right : Nat.AddMulExpr) :
    IsMAry m (.mul left right) ↔ IsMAry m left ∧ IsMAry m right := by
  rw [isMAry_iff, Nat.AddMulExpr.allLeaves_mul, ← isMAry_iff, ← isMAry_iff]

/-- Decidability of the `m`-ary leaf predicate `IsMAry m`. -/
instance instDecidablePredIsMAry (m : ℕ) : DecidablePred (IsMAry m) :=
  fun e ↦ decidable_of_iff (e.AllLeaves (fun x ↦ 1 ≤ x ∧ x ≤ m)) isMAry_iff.symm

/-- Every `m`-ary expression tree evaluates to at least `1`. -/
theorem IsMAry.one_le_eval {m : ℕ} {e : Nat.AddMulExpr} (he : IsMAry m e) : 1 ≤ e.eval := by
  rw [isMAry_iff] at he
  exact Nat.AddMulExpr.one_le_eval_of_allLeaves (he.mono fun _ hx ↦ hx.1)

/-- Monotonicity of `IsMAry` in the upper leaf bound `m`. -/
theorem IsMAry.mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {e : Nat.AddMulExpr} (he : IsMAry m₁ e) :
    IsMAry m₂ e := by
  rw [isMAry_iff] at he ⊢
  exact he.mono fun _ hx ↦ ⟨hx.1, le_trans hx.2 hm⟩

/-- No arithmetic expression tree is `0`-ary. -/
private theorem not_isMAry_zero (e : Nat.AddMulExpr) : ¬ IsMAry 0 e := by
  induction e with
  | leaf val =>
    rw [isMAry_leaf]
    omega
  | add e₁ _ ih₁ _ =>
    rw [isMAry_add]
    exact fun h ↦ ih₁ h.1
  | mul e₁ _ ih₁ _ =>
    rw [isMAry_mul]
    exact fun h ↦ ih₁ h.1

/-- An expression tree is `1`-ary if and only if it is unary. -/
theorem isMAry_one_iff_isUnary {e : Nat.AddMulExpr} : IsMAry 1 e ↔ e.IsUnary := by
  rw [isMAry_iff, Nat.AddMulExpr.isUnary_iff]
  constructor
  · exact fun h ↦ h.mono fun _ hx ↦ by omega
  · exact fun h ↦ h.mono fun _ hx ↦ by omega

/-- The **$m$-ary complexity** `‖n‖_m`: for `1 ≤ m` and `1 ≤ n`, the least leaf count of an
`m`-ary arithmetic expression tree evaluating to `n`, and `0` when `m = 0` or `n = 0`. -/
noncomputable def mAryComplexity (m n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ e : Nat.AddMulExpr, IsMAry m e ∧ e.eval = n ∧ e.leafCount = k}

/-- Definitional equality for `mAryComplexity`. -/
theorem mAryComplexity_def (m n : ℕ) :
    mAryComplexity m n =
      sInf {k : ℕ | ∃ e : Nat.AddMulExpr, IsMAry m e ∧ e.eval = n ∧ e.leafCount = k} := by
  rfl

/-- Extended **$m$-ary complexity** valued in `ℕ∞`, equal to `(mAryComplexity m n : ℕ∞)` for
`1 ≤ m` and `1 ≤ n`, and `⊤` when `m = 0` or `n = 0`. -/
noncomputable def mAryComplexityENat (m n : ℕ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ e : Nat.AddMulExpr, IsMAry m e ∧ e.eval = n ∧ (e.leafCount : ℕ∞) = k}

/-- Definitional equality for `mAryComplexityENat`. -/
theorem mAryComplexityENat_def (m n : ℕ) :
    mAryComplexityENat m n =
      sInf {k : ℕ∞ | ∃ e : Nat.AddMulExpr, IsMAry m e ∧ e.eval = n ∧ (e.leafCount : ℕ∞) = k} := by
  rfl

/-- Every `m`-ary expression tree `e` bounds `mAryComplexity m e.eval` above by `e.leafCount`. -/
theorem mAryComplexity_le_of_isMAry {m : ℕ} {e : Nat.AddMulExpr} (he : IsMAry m e) :
    mAryComplexity m e.eval ≤ e.leafCount := by
  rw [mAryComplexity_def]
  exact Nat.sInf_le ⟨e, he, rfl, rfl⟩

/-- For `1 ≤ m` and `1 ≤ n`, there exists a minimal `m`-ary expression tree evaluating to `n`
whose leaf count equals `mAryComplexity m n`. -/
theorem exists_isMAry_eval_eq_and_leafCount_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ e : Nat.AddMulExpr, IsMAry m e ∧ e.eval = n ∧ e.leafCount = mAryComplexity m n := by
  have hmary : IsMAry m (Nat.AddMulExpr.ofOnes n) :=
    (isMAry_one_iff_isUnary.mpr (Nat.AddMulExpr.isUnary_ofOnes n)).mono hm
  have hne :
      ({k : ℕ | ∃ e : Nat.AddMulExpr, IsMAry m e ∧ e.eval = n ∧ e.leafCount = k}).Nonempty :=
    ⟨n, Nat.AddMulExpr.ofOnes n, hmary, Nat.AddMulExpr.eval_ofOnes hn,
      Nat.AddMulExpr.leafCount_ofOnes hn⟩
  simpa only [Set.mem_ofPred_eq, ← mAryComplexity_def] using Nat.sInf_mem hne

/-- The totalized `m`-ary complexity of `0` is `0`. -/
@[simp, grind =]
theorem mAryComplexity_zero (m : ℕ) : mAryComplexity m 0 = 0 := by
  rw [mAryComplexity_def]
  have hemp :
      {k : ℕ | ∃ e : Nat.AddMulExpr, IsMAry m e ∧ e.eval = 0 ∧ e.leafCount = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨e, he, heval, _⟩
    have := he.one_le_eval
    omega
  rw [hemp, Nat.sInf_empty]

/-- The totalized `0`-ary complexity of every natural number is `0`. -/
@[simp, grind =]
theorem mAryComplexity_zero_left (n : ℕ) : mAryComplexity 0 n = 0 := by
  rw [mAryComplexity_def]
  have hemp :
      {k : ℕ | ∃ e : Nat.AddMulExpr, IsMAry 0 e ∧ e.eval = n ∧ e.leafCount = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨e, he, _, _⟩
    exact not_isMAry_zero e he
  rw [hemp, Nat.sInf_empty]

/-- The extended `m`-ary complexity of `0` is `⊤`. -/
@[simp, grind =]
theorem mAryComplexityENat_zero (m : ℕ) : mAryComplexityENat m 0 = ⊤ := by
  rw [mAryComplexityENat_def, sInf_eq_top]
  rintro _ ⟨e, he, heval, _⟩
  have := he.one_le_eval
  omega

/-- The extended `0`-ary complexity of every natural number is `⊤`. -/
@[simp, grind =]
theorem mAryComplexityENat_zero_left (n : ℕ) : mAryComplexityENat 0 n = ⊤ := by
  rw [mAryComplexityENat_def, sInf_eq_top]
  rintro _ ⟨e, he, _, _⟩
  exact absurd he (not_isMAry_zero e)

/-- For `1 ≤ m`, `mAryComplexityENat m n = ⊤` if and only if `n = 0`. -/
theorem mAryComplexityENat_eq_top_iff {m n : ℕ} (hm : 1 ≤ m) :
    mAryComplexityENat m n = ⊤ ↔ n = 0 := by
  rw [mAryComplexityENat_def, sInf_eq_top]
  constructor
  · intro h
    by_contra hn
    have hn1 : 1 ≤ n := by omega
    have hmary : IsMAry m (Nat.AddMulExpr.ofOnes n) :=
      (isMAry_one_iff_isUnary.mpr (Nat.AddMulExpr.isUnary_ofOnes n)).mono hm
    have hmem : ((n : ℕ) : ℕ∞) ∈
        {k : ℕ∞ | ∃ e : Nat.AddMulExpr, IsMAry m e ∧ e.eval = n ∧ (e.leafCount : ℕ∞) = k} :=
      ⟨Nat.AddMulExpr.ofOnes n, hmary, Nat.AddMulExpr.eval_ofOnes hn1,
        congrArg Nat.cast (Nat.AddMulExpr.leafCount_ofOnes hn1)⟩
    exact ENat.natCast_ne_top n (h _ hmem)
  · rintro rfl _ ⟨e, he, heval, _⟩
    have := he.one_le_eval
    omega

/-- For `1 ≤ m` and `1 ≤ n`, `mAryComplexityENat m n` equals `(mAryComplexity m n : ℕ∞)`. -/
theorem mAryComplexityENat_of_one_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    mAryComplexityENat m n = (mAryComplexity m n : ℕ∞) := by
  rw [mAryComplexityENat_def]
  apply le_antisymm
  · obtain ⟨e, he, heval, hleaf⟩ := exists_isMAry_eval_eq_and_leafCount_eq hm hn
    exact sInf_le ⟨e, he, heval, congrArg Nat.cast hleaf⟩
  · refine le_sInf fun x hx ↦ ?_
    rcases hx with ⟨e, he, rfl, rfl⟩
    exact ENat.natCast_le_natCast.mpr (mAryComplexity_le_of_isMAry he)

/-- For `1 ≤ m`, `mAryComplexity m n = 0` if and only if `n = 0`. -/
theorem mAryComplexity_eq_zero_iff {m n : ℕ} (hm : 1 ≤ m) :
    mAryComplexity m n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨e, _, _, hleaf⟩ := exists_isMAry_eval_eq_and_leafCount_eq hm (by omega : 1 ≤ n)
    have := e.one_le_leafCount
    omega
  · rintro rfl
    exact mAryComplexity_zero m

/-- For `1 ≤ m`, `1 ≤ mAryComplexity m n` if and only if `1 ≤ n`. -/
theorem one_le_mAryComplexity_iff {m n : ℕ} (hm : 1 ≤ m) :
    1 ≤ mAryComplexity m n ↔ 1 ≤ n := by
  have := mAryComplexity_eq_zero_iff (n := n) hm
  omega

/-- Every integer in `{1, ..., m}` has `m`-ary complexity equal to `1`. -/
theorem mAryComplexity_of_le {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    mAryComplexity m n = 1 := by
  have hle : mAryComplexity m n ≤ 1 := by
    have h := mAryComplexity_le_of_isMAry (m := m) (e := .leaf n) (by simp [hn1, hnm])
    simpa using h
  have hge : 1 ≤ mAryComplexity m n := (one_le_mAryComplexity_iff (by omega)).mpr hn1
  omega

/-- Every integer strictly exceeding `m` has `m`-ary complexity at least `2`. -/
theorem two_le_mAryComplexity_of_lt {m n : ℕ} (hm : 1 ≤ m) (hn : m < n) :
    2 ≤ mAryComplexity m n := by
  obtain ⟨e, he, heval, hleaf⟩ := exists_isMAry_eval_eq_and_leafCount_eq hm (by omega : 1 ≤ n)
  cases e with
  | leaf val =>
    rw [isMAry_leaf] at he
    simp only [Nat.AddMulExpr.eval_leaf] at heval
    omega
  | add e₁ e₂ =>
    simp only [Nat.AddMulExpr.leafCount_add] at hleaf
    have := e₁.one_le_leafCount
    have := e₂.one_le_leafCount
    omega
  | mul e₁ e₂ =>
    simp only [Nat.AddMulExpr.leafCount_mul] at hleaf
    have := e₁.one_le_leafCount
    have := e₂.one_le_leafCount
    omega

/-- Linear upper bound `mAryComplexity m n ≤ n` for every `1 ≤ m` and `n : ℕ`. -/
theorem mAryComplexity_le_self {m n : ℕ} (hm : 1 ≤ m) : mAryComplexity m n ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := by omega
    have hmary : IsMAry m (Nat.AddMulExpr.ofOnes n) :=
      (isMAry_one_iff_isUnary.mpr (Nat.AddMulExpr.isUnary_ofOnes n)).mono hm
    have h := mAryComplexity_le_of_isMAry hmary
    rwa [Nat.AddMulExpr.eval_ofOnes hn1, Nat.AddMulExpr.leafCount_ofOnes hn1] at h

/-- Antitonicity of `mAryComplexity` in the leaf bound `m` for `1 ≤ m₁ ≤ m₂`. -/
theorem mAryComplexity_anti {m₁ m₂ n : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂) :
    mAryComplexity m₂ n ≤ mAryComplexity m₁ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · obtain ⟨e, he, heval, hleaf⟩ := exists_isMAry_eval_eq_and_leafCount_eq hm₁ (by omega : 1 ≤ n)
    have h := mAryComplexity_le_of_isMAry (he.mono hm)
    rwa [heval, hleaf] at h

/-- Subadditivity of `mAryComplexity` on positive integers. -/
theorem mAryComplexity_add_le {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    mAryComplexity m (n + k) ≤ mAryComplexity m n + mAryComplexity m k := by
  obtain ⟨e₁, he₁, hv₁, hl₁⟩ := exists_isMAry_eval_eq_and_leafCount_eq hm hn
  obtain ⟨e₂, he₂, hv₂, hl₂⟩ := exists_isMAry_eval_eq_and_leafCount_eq hm hk
  have h := mAryComplexity_le_of_isMAry (m := m) (e := .add e₁ e₂) (by simp [he₁, he₂])
  simpa [hv₁, hv₂, hl₁, hl₂] using h

/-- Submultiplicativity of `mAryComplexity` on positive integers. -/
theorem mAryComplexity_mul_le {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    mAryComplexity m (n * k) ≤ mAryComplexity m n + mAryComplexity m k := by
  obtain ⟨e₁, he₁, hv₁, hl₁⟩ := exists_isMAry_eval_eq_and_leafCount_eq hm hn
  obtain ⟨e₂, he₂, hv₂, hl₂⟩ := exists_isMAry_eval_eq_and_leafCount_eq hm hk
  have h := mAryComplexity_le_of_isMAry (m := m) (e := .mul e₁ e₂) (by simp [he₁, he₂])
  simpa [hv₁, hv₂, hl₁, hl₂] using h

/-! ### 3. Unary Specialization ($m = 1$) -/

/-- The `1`-ary complexity agrees pointwise with Mahler–Popken integer complexity. -/
@[simp, grind =]
theorem mAryComplexity_one (n : ℕ) : mAryComplexity 1 n = Nat.integerComplexity n := by
  rw [mAryComplexity_def, Nat.integerComplexity_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, heval, hleaf⟩
    exact ⟨e, isMAry_one_iff_isUnary.mp he, heval, hleaf⟩
  · rintro ⟨e, he, heval, hleaf⟩
    exact ⟨e, isMAry_one_iff_isUnary.mpr he, heval, hleaf⟩

/-- Functional equality `mAryComplexity 1 = Nat.integerComplexity`. -/
theorem mAryComplexity_one_eq : mAryComplexity 1 = Nat.integerComplexity :=
  funext mAryComplexity_one

/-- The extended `1`-ary complexity agrees pointwise with `Nat.integerComplexityENat`. -/
@[simp, grind =]
theorem mAryComplexityENat_one (n : ℕ) :
    mAryComplexityENat 1 n = Nat.integerComplexityENat n := by
  rw [mAryComplexityENat_def, Nat.integerComplexityENat_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, heval, hleaf⟩
    exact ⟨e, isMAry_one_iff_isUnary.mp he, heval, hleaf⟩
  · rintro ⟨e, he, heval, hleaf⟩
    exact ⟨e, isMAry_one_iff_isUnary.mpr he, heval, hleaf⟩

/-! ### 4. Binary Complexity ($m = 2$) -/

/-- The **binary complexity** `‖n‖₂` of a natural number `n`, defined as the `2`-ary complexity
`mAryComplexity 2 n`. -/
noncomputable def binaryComplexity (n : ℕ) : ℕ :=
  mAryComplexity 2 n

/-- Definitional equality for `binaryComplexity`. -/
theorem binaryComplexity_def (n : ℕ) : binaryComplexity n = mAryComplexity 2 n := by
  rfl

/-- Every `2`-ary expression tree `e` bounds `binaryComplexity e.eval` above by `e.leafCount`. -/
theorem binaryComplexity_le_of_isMAry {e : Nat.AddMulExpr} (he : IsMAry 2 e) :
    binaryComplexity e.eval ≤ e.leafCount := by
  rw [binaryComplexity_def]
  exact mAryComplexity_le_of_isMAry he

/-- Every positive integer `1 ≤ n` admits a minimal `2`-ary expression tree evaluating to `n`
of leaf count `binaryComplexity n`. -/
theorem exists_binary_eval_eq_and_leafCount_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : Nat.AddMulExpr, IsMAry 2 e ∧ e.eval = n ∧ e.leafCount = binaryComplexity n := by
  rw [binaryComplexity_def]
  exact exists_isMAry_eval_eq_and_leafCount_eq (by decide) hn

/-- The totalized binary complexity of `0` is `0`. -/
@[simp, grind =]
theorem binaryComplexity_zero : binaryComplexity 0 = 0 := by
  rw [binaryComplexity_def]
  exact mAryComplexity_zero 2

/-- The binary complexity of `1` is `1`. -/
@[simp, grind =]
theorem binaryComplexity_one : binaryComplexity 1 = 1 := by
  rw [binaryComplexity_def]
  exact mAryComplexity_of_le le_rfl (by decide)

/-- The binary complexity of `2` is `1`. -/
@[simp, grind =]
theorem binaryComplexity_two : binaryComplexity 2 = 1 := by
  rw [binaryComplexity_def]
  exact mAryComplexity_of_le (by decide) le_rfl

/-- `binaryComplexity n = 0` if and only if `n = 0`. -/
theorem binaryComplexity_eq_zero_iff {n : ℕ} : binaryComplexity n = 0 ↔ n = 0 := by
  rw [binaryComplexity_def]
  exact mAryComplexity_eq_zero_iff (by decide)

/-- `1 ≤ binaryComplexity n` if and only if `1 ≤ n`. -/
theorem one_le_binaryComplexity_iff {n : ℕ} : 1 ≤ binaryComplexity n ↔ 1 ≤ n := by
  rw [binaryComplexity_def]
  exact one_le_mAryComplexity_iff (by decide)

/-- Linear upper bound `binaryComplexity n ≤ n` for every `n : ℕ`. -/
theorem binaryComplexity_le_self (n : ℕ) : binaryComplexity n ≤ n := by
  rw [binaryComplexity_def]
  exact mAryComplexity_le_self (by decide)

/-- Binary complexity is bounded above by Mahler–Popken integer complexity. -/
theorem binaryComplexity_le_integerComplexity (n : ℕ) :
    binaryComplexity n ≤ Nat.integerComplexity n := by
  rw [binaryComplexity_def, ← mAryComplexity_one]
  exact mAryComplexity_anti le_rfl (by decide)

/-- Subadditivity of binary complexity on positive integers. -/
theorem binaryComplexity_add_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    binaryComplexity (n + k) ≤ binaryComplexity n + binaryComplexity k := by
  simp_rw [binaryComplexity_def]
  exact mAryComplexity_add_le (by decide) hn hk

/-- Submultiplicativity of binary complexity on positive integers. -/
theorem binaryComplexity_mul_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    binaryComplexity (n * k) ≤ binaryComplexity n + binaryComplexity k := by
  simp_rw [binaryComplexity_def]
  exact mAryComplexity_mul_le (by decide) hn hk

/-- Upper bound `binaryComplexity (2 ^ k) ≤ k` for every positive exponent `1 ≤ k`. -/
theorem binaryComplexity_two_pow_le {k : ℕ} (hk : 1 ≤ k) : binaryComplexity (2 ^ k) ≤ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    calc
      binaryComplexity (2 ^ (k + 1)) = binaryComplexity (2 ^ k * 2) := by rw [Nat.pow_succ]
      _ ≤ binaryComplexity (2 ^ k) + binaryComplexity 2 :=
        binaryComplexity_mul_le hpow (by decide)
      _ ≤ k + 1 := by
        rw [binaryComplexity_two]
        omega

/-- The binary complexity of `3` is `2`. -/
@[simp, grind =]
theorem binaryComplexity_three : binaryComplexity 3 = 2 := by
  have hle : binaryComplexity 3 ≤ 2 := by
    have h := binaryComplexity_add_le (n := 2) (k := 1) (by decide) le_rfl
    simpa using h
  have hge : 2 ≤ binaryComplexity 3 := by
    rw [binaryComplexity_def]
    exact two_le_mAryComplexity_of_lt (by decide) (by decide)
  omega

/-! ### 5. Dynamic-Programming Recursion for $m$-ary and Binary Complexity -/

/-- Dynamic-programming recursion for `mAryComplexity m n` (`1 ≤ m`, `m + 1 ≤ n`) over proper
divisors `1 < d < n` and proper additive splits `1 ≤ η < n`. -/
theorem mAryComplexity_eq_sInf_proper {m n : ℕ} (hm : 1 ≤ m) (hn : m + 1 ≤ n) :
    mAryComplexity m n =
      sInf ({k : ℕ | ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧
          k = mAryComplexity m d + mAryComplexity m (n / d)} ∪
        {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < n ∧
          k = mAryComplexity m η + mAryComplexity m (n - η)}) := by
  set S := {k : ℕ | ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧
      k = mAryComplexity m d + mAryComplexity m (n / d)} ∪
    {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < n ∧
      k = mAryComplexity m η + mAryComplexity m (n - η)}
  have hS_ne : S.Nonempty :=
    ⟨mAryComplexity m 1 + mAryComplexity m (n - 1), Or.inr ⟨1, le_rfl, by omega, rfl⟩⟩
  apply le_antisymm
  · rcases Nat.sInf_mem hS_ne with ⟨d, hd, hd1, hdn, hk⟩ | ⟨η, hη1, hηn, hk⟩
    · have hq1 : 1 ≤ n / d := Nat.div_pos (by omega) (by omega)
      have hmul := mAryComplexity_mul_le hm (by omega : 1 ≤ d) hq1
      rw [Nat.mul_div_cancel' hd] at hmul
      omega
    · have hadd := mAryComplexity_add_le hm hη1 (by omega : 1 ≤ n - η)
      rw [Nat.add_sub_of_le (by omega)] at hadd
      omega
  · obtain ⟨e, he, heval, hleaf⟩ := exists_isMAry_eval_eq_and_leafCount_eq hm (by omega : 1 ≤ n)
    cases e with
    | leaf val =>
      rw [isMAry_leaf] at he
      simp only [Nat.AddMulExpr.eval_leaf] at heval
      omega
    | add e₁ e₂ =>
      obtain ⟨he₁, he₂⟩ := (isMAry_add m e₁ e₂).mp he
      simp only [Nat.AddMulExpr.eval_add] at heval
      simp only [Nat.AddMulExpr.leafCount_add] at hleaf
      have hη1 : 1 ≤ e₁.eval := he₁.one_le_eval
      have hr1 : 1 ≤ e₂.eval := he₂.one_le_eval
      have hsub : e₂.eval = n - e₁.eval := by omega
      have hmem : mAryComplexity m e₁.eval + mAryComplexity m (n - e₁.eval) ∈ S :=
        Or.inr ⟨e₁.eval, hη1, by omega, rfl⟩
      have hle := Nat.sInf_le hmem
      have hle₁ := mAryComplexity_le_of_isMAry he₁
      have hle₂ := hsub ▸ mAryComplexity_le_of_isMAry he₂
      omega
    | mul e₁ e₂ =>
      obtain ⟨he₁, he₂⟩ := (isMAry_mul m e₁ e₂).mp he
      simp only [Nat.AddMulExpr.eval_mul] at heval
      simp only [Nat.AddMulExpr.leafCount_mul] at hleaf
      have hd1 : 1 ≤ e₁.eval := he₁.one_le_eval
      have hq1 : 1 ≤ e₂.eval := he₂.one_le_eval
      have hd_ne_one : e₁.eval ≠ 1 := by
        intro h1
        have heval₂ : e₂.eval = n := by rw [h1, Nat.one_mul] at heval; exact heval
        have hle₂ : mAryComplexity m n ≤ e₂.leafCount :=
          heval₂ ▸ mAryComplexity_le_of_isMAry he₂
        have := e₁.one_le_leafCount
        omega
      have hq_ne_one : e₂.eval ≠ 1 := by
        intro h1
        have heval₁ : e₁.eval = n := by rw [h1, Nat.mul_one] at heval; exact heval
        have hle₁ : mAryComplexity m n ≤ e₁.leafCount :=
          heval₁ ▸ mAryComplexity_le_of_isMAry he₁
        have := e₂.one_le_leafCount
        omega
      have hd_lt_n : e₁.eval < n := by
        have h2le : 2 ≤ e₂.eval := by omega
        have hmul_le : e₁.eval * 2 ≤ e₁.eval * e₂.eval := Nat.mul_le_mul_left e₁.eval h2le
        omega
      have hdvd : e₁.eval ∣ n := ⟨e₂.eval, heval.symm⟩
      have hdiv : n / e₁.eval = e₂.eval := by
        rw [← heval, Nat.mul_div_cancel_left _ (by omega)]
      have hmem : mAryComplexity m e₁.eval + mAryComplexity m (n / e₁.eval) ∈ S :=
        Or.inl ⟨e₁.eval, hdvd, by omega, hd_lt_n, rfl⟩
      have hle := Nat.sInf_le hmem
      have hle₁ := mAryComplexity_le_of_isMAry he₁
      have hle₂ := hdiv.symm ▸ mAryComplexity_le_of_isMAry he₂
      omega

/-- Dynamic-programming recursion for `mAryComplexity m n` (`1 ≤ m`, `m + 1 ≤ n`) ranging over
all divisors `d ∣ n` and proper additive splits `1 ≤ η < n`. -/
theorem mAryComplexity_eq_sInf {m n : ℕ} (hm : 1 ≤ m) (hn : m + 1 ≤ n) :
    mAryComplexity m n =
      sInf ({k : ℕ | ∃ d : ℕ, d ∣ n ∧
          k = mAryComplexity m d + mAryComplexity m (n / d)} ∪
        {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < n ∧
          k = mAryComplexity m η + mAryComplexity m (n - η)}) := by
  set S_prop := {k : ℕ | ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧
      k = mAryComplexity m d + mAryComplexity m (n / d)} ∪
    {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < n ∧
      k = mAryComplexity m η + mAryComplexity m (n - η)}
  set S_all := {k : ℕ | ∃ d : ℕ, d ∣ n ∧
      k = mAryComplexity m d + mAryComplexity m (n / d)} ∪
    {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < n ∧
      k = mAryComplexity m η + mAryComplexity m (n - η)}
  have hsub : S_prop ⊆ S_all := by
    rintro k (⟨d, hd, _, _, hk⟩ | hη)
    · exact Or.inl ⟨d, hd, hk⟩
    · exact Or.inr hη
  have hprop_ne : S_prop.Nonempty :=
    ⟨mAryComplexity m 1 + mAryComplexity m (n - 1), Or.inr ⟨1, le_rfl, by omega, rfl⟩⟩
  have hall_ne : S_all.Nonempty := hprop_ne.mono hsub
  apply le_antisymm
  · rcases Nat.sInf_mem hall_ne with ⟨d, hd, hk⟩ | ⟨η, hη1, hηn, hk⟩
    · have hd0 : d ≠ 0 := by
        rintro rfl
        rcases hd with ⟨c, hc⟩
        rw [Nat.zero_mul] at hc
        omega
      have hd_le_n : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hq1 : 1 ≤ n / d := Nat.div_pos hd_le_n (by omega)
      have hmul := mAryComplexity_mul_le hm (by omega : 1 ≤ d) hq1
      rw [Nat.mul_div_cancel' hd] at hmul
      omega
    · have hadd := mAryComplexity_add_le hm hη1 (by omega : 1 ≤ n - η)
      rw [Nat.add_sub_of_le (by omega)] at hadd
      omega
  · rw [mAryComplexity_eq_sInf_proper hm hn]
    exact Nat.sInf_le (hsub (Nat.sInf_mem hprop_ne))

/-- For every fixed `1 ≤ m`, the dynamic-programming recursion for `mAryComplexity m n` holds
for all sufficiently large `n` (with threshold `N = m + 1`). -/
theorem mAryComplexity_recursion_eventually {m : ℕ} (hm : 1 ≤ m) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      mAryComplexity m n =
        sInf ({k : ℕ | ∃ d : ℕ, d ∣ n ∧
            k = mAryComplexity m d + mAryComplexity m (n / d)} ∪
          {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < n ∧
            k = mAryComplexity m η + mAryComplexity m (n - η)}) :=
  ⟨m + 1, fun _ hn ↦ mAryComplexity_eq_sInf hm hn⟩

/-- For every fixed `1 ≤ m`, the proper-divisor dynamic-programming recursion for
`mAryComplexity m n` holds for all sufficiently large `n` (with threshold `N = m + 1`). -/
theorem mAryComplexity_recursion_proper_eventually {m : ℕ} (hm : 1 ≤ m) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      mAryComplexity m n =
        sInf ({k : ℕ | ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧
            k = mAryComplexity m d + mAryComplexity m (n / d)} ∪
          {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < n ∧
            k = mAryComplexity m η + mAryComplexity m (n - η)}) :=
  ⟨m + 1, fun _ hn ↦ mAryComplexity_eq_sInf_proper hm hn⟩

/-- Dynamic-programming recursion for `binaryComplexity n` (`3 ≤ n`) over proper divisors
`1 < d < n` and proper additive splits `1 ≤ η < n`. -/
theorem binaryComplexity_eq_sInf_proper {n : ℕ} (hn : 3 ≤ n) :
    binaryComplexity n =
      sInf ({k : ℕ | ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧
          k = binaryComplexity d + binaryComplexity (n / d)} ∪
        {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < n ∧
          k = binaryComplexity η + binaryComplexity (n - η)}) := by
  simp_rw [binaryComplexity_def]
  exact mAryComplexity_eq_sInf_proper (by decide) hn

/-- Dynamic-programming recursion for `binaryComplexity n` (`3 ≤ n`) ranging over all divisors
`d ∣ n` and proper additive splits `1 ≤ η < n`. -/
theorem binaryComplexity_eq_sInf {n : ℕ} (hn : 3 ≤ n) :
    binaryComplexity n =
      sInf ({k : ℕ | ∃ d : ℕ, d ∣ n ∧
          k = binaryComplexity d + binaryComplexity (n / d)} ∪
        {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < n ∧
          k = binaryComplexity η + binaryComplexity (n - η)}) := by
  simp_rw [binaryComplexity_def]
  exact mAryComplexity_eq_sInf (by decide) hn

/-- Sharpness of the threshold `m + 1` in the unrestricted-divisor recursion: at `n = m ≥ 2`, the
`m`-ary complexity is `1`, whereas every recursive candidate has value at least `2`. -/
theorem mAryComplexity_recursion_sharp_all {m : ℕ} (hm : 2 ≤ m) :
    mAryComplexity m m <
      sInf ({k : ℕ | ∃ d : ℕ, d ∣ m ∧
          k = mAryComplexity m d + mAryComplexity m (m / d)} ∪
        {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < m ∧
          k = mAryComplexity m η + mAryComplexity m (m - η)}) := by
  set S := {k : ℕ | ∃ d : ℕ, d ∣ m ∧
      k = mAryComplexity m d + mAryComplexity m (m / d)} ∪
    {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < m ∧
      k = mAryComplexity m η + mAryComplexity m (m - η)}
  have hm1 : 1 ≤ m := by omega
  have hS_ne : S.Nonempty :=
    ⟨mAryComplexity m 1 + mAryComplexity m (m - 1), Or.inr ⟨1, le_rfl, by omega, rfl⟩⟩
  rw [mAryComplexity_of_le hm1 le_rfl]
  rcases Nat.sInf_mem hS_ne with ⟨d, hd, hk⟩ | ⟨η, hη1, hηm, hk⟩
  · have hd0 : d ≠ 0 := by
      rintro rfl
      rcases hd with ⟨c, hc⟩
      rw [Nat.zero_mul] at hc
      omega
    have hq1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
    have h1 : 1 ≤ mAryComplexity m d := (one_le_mAryComplexity_iff hm1).mpr (by omega)
    have h2 : 1 ≤ mAryComplexity m (m / d) := (one_le_mAryComplexity_iff hm1).mpr hq1
    omega
  · have h1 : 1 ≤ mAryComplexity m η := (one_le_mAryComplexity_iff hm1).mpr hη1
    have h2 : 1 ≤ mAryComplexity m (m - η) := (one_le_mAryComplexity_iff hm1).mpr (by omega)
    omega

/-- Sharpness of the threshold `m + 1` in the proper-divisor recursion: at `n = m ≥ 2`, the
`m`-ary complexity is `1`, whereas every recursive candidate has value at least `2`. -/
theorem mAryComplexity_recursion_sharp {m : ℕ} (hm : 2 ≤ m) :
    mAryComplexity m m <
      sInf ({k : ℕ | ∃ d : ℕ, d ∣ m ∧ 1 < d ∧ d < m ∧
          k = mAryComplexity m d + mAryComplexity m (m / d)} ∪
        {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < m ∧
          k = mAryComplexity m η + mAryComplexity m (m - η)}) := by
  set S_prop := {k : ℕ | ∃ d : ℕ, d ∣ m ∧ 1 < d ∧ d < m ∧
      k = mAryComplexity m d + mAryComplexity m (m / d)} ∪
    {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < m ∧
      k = mAryComplexity m η + mAryComplexity m (m - η)}
  set S_all := {k : ℕ | ∃ d : ℕ, d ∣ m ∧
      k = mAryComplexity m d + mAryComplexity m (m / d)} ∪
    {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < m ∧
      k = mAryComplexity m η + mAryComplexity m (m - η)}
  have hsub : S_prop ⊆ S_all := by
    rintro k (⟨d, hd, _, _, hk⟩ | hη)
    · exact Or.inl ⟨d, hd, hk⟩
    · exact Or.inr hη
  have hprop_ne : S_prop.Nonempty :=
    ⟨mAryComplexity m 1 + mAryComplexity m (m - 1), Or.inr ⟨1, le_rfl, by omega, rfl⟩⟩
  exact lt_of_lt_of_le (mAryComplexity_recursion_sharp_all hm)
    (Nat.sInf_le (hsub (Nat.sInf_mem hprop_ne)))

end Papers.arxiv_2403_20073

end
