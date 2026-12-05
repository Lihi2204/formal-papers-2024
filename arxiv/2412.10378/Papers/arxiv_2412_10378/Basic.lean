module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vorashil Farzaliyev, "Expansions of real
   numbers in non-integer bases and charaterisation of Lazy expansion of 1", arXiv:2412.10378
   (v1), https://arxiv.org/abs/2412.10378v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.PiLex

/-!
# Core Definitions and Series Bounds for Non-Integer Base Expansions

Foundational definitions and analytic bounds for $\beta$-expansions
$x = \sum_{n=0}^{\infty} a_n \beta^{-(n+1)}$ with base $\beta \in (1, 2)$ and binary digits
$a : \mathbb{N} \to \mathrm{Fin}\,2$, corresponding to the Introduction, Chapter 3, and
Chapter 4 of Farzaliyev (`arXiv:2412.10378v1`).

## Main declarations

* `evalBeta`: evaluation $\sum_{n=0}^{\infty} a_n \beta^{-(n+1)}$ of a binary digit sequence.
* `betaExpansionSet`: the set $\mathbb{S}_\beta(x)$ of all binary $\beta$-expansions of $x$.
* `lexLt`: strict lexicographic order on binary sequences `ℕ → Fin 2` via `Pi.Lex`.
* `IsLazyExpansion`, `IsGreedyExpansion`, `IsUniqueExpansion`: lexicographically smallest,
  lexicographically largest, and unique $\beta$-expansions.
* `summable_evalBeta`, `evalBeta_nonneg`, `evalBeta_le_inv_sub_one`, `evalBeta_eq_add_tail`,
  `evalBeta_one_sub`, `isUniqueExpansion_iff_isGreedy_and_isLazy`: core convergence, range, tail
  splitting, complementation, and uniqueness equivalences.

## Source correspondence

* `main.tex` (`arXiv:2412.10378v1`):
  * Introduction (lines 84–90) — `evalBeta`, `evalBeta_nonneg`, `evalBeta_le_inv_sub_one`,
    `evalBeta_eq_zero_iff`, `evalBeta_eq_inv_sub_one_iff`.
  * Chapter 3 (lines 534–535) — `betaExpansionSet`.
  * Chapter 4, Definition 4.1 (lines 615–624) — `lexLt`, `lexLt_iff`.
  * Chapter 4, Definition 4.2 (lines 626–637) — `IsLazyExpansion`.
  * Chapter 4, Definition 4.3 (lines 641–653) — `IsGreedyExpansion`.
  * Chapter 4, Definition 4.4 (lines 655–667) — `IsUniqueExpansion`,
    `isUniqueExpansion_iff_isGreedy_and_isLazy`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Chapter 6 notes.
-/

@[expose] public section

namespace Papers.arxiv_2412_10378

/-! ### Binary digits (`Fin 2`) -/

/-- Every element of `Fin 2` is either `0` or `1`. -/
theorem fin2_eq_zero_or_one (d : Fin 2) : d = 0 ∨ d = 1 := by
  fin_cases d <;> simp

/-- Real cast of a `Fin 2` digit is nonnegative. -/
theorem fin2_cast_nonneg (d : Fin 2) : (0 : ℝ) ≤ (d : ℝ) := by
  fin_cases d <;> norm_num

/-- Real cast of a `Fin 2` digit is at most `1`. -/
theorem fin2_cast_le_one (d : Fin 2) : (d : ℝ) ≤ 1 := by
  fin_cases d <;> norm_num

/-- Real cast of the complemented digit `1 - d` in `Fin 2` equals `1 - (d : ℝ)`. -/
@[simp]
theorem fin2_one_sub_cast (d : Fin 2) : ((1 - d : Fin 2) : ℝ) = 1 - (d : ℝ) := by
  fin_cases d <;> norm_num

/-- Strictly smaller digits in `Fin 2` are `0` and `1`. -/
theorem fin2_lt_iff {a b : Fin 2} : a < b ↔ a = 0 ∧ b = 1 := by
  fin_cases a <;> fin_cases b <;> decide

/-! ### Evaluation of $\beta$-expansions and $\mathbb{S}_\beta(x)$ -/

/-- Evaluation of a binary digit sequence `a : ℕ → Fin 2` in base `β`:
$\sum_{n=0}^{\infty} a_n \beta^{-(n+1)}$. -/
noncomputable def evalBeta (β : ℝ) (a : ℕ → Fin 2) : ℝ :=
  ∑' n : ℕ, (a n : ℝ) * (β ^ (n + 1))⁻¹

/-- Unfolding lemma for `evalBeta`. -/
theorem evalBeta_def (β : ℝ) (a : ℕ → Fin 2) :
    evalBeta β a = ∑' n : ℕ, (a n : ℝ) * (β ^ (n + 1))⁻¹ :=
  rfl

/-- The set $\mathbb{S}_\beta(x)$ of all binary $\beta$-expansions of `x`. -/
def betaExpansionSet (β x : ℝ) : Set (ℕ → Fin 2) :=
  {a | evalBeta β a = x}

/-- Membership characterization for `betaExpansionSet`. -/
@[simp]
theorem mem_betaExpansionSet_iff {β x : ℝ} {a : ℕ → Fin 2} :
    a ∈ betaExpansionSet β x ↔ evalBeta β a = x :=
  Iff.rfl

/-! ### Lexicographic order and greedy / lazy / unique expansions -/

/-- Strict lexicographic order `(aᵢ) <_L (bᵢ)` on binary sequences `ℕ → Fin 2`. -/
def lexLt (a b : ℕ → Fin 2) : Prop :=
  Pi.Lex (· < ·) (· < ·) a b

/-- Unfolding lemma for `lexLt`. -/
theorem lexLt_def (a b : ℕ → Fin 2) :
    lexLt a b = Pi.Lex (· < ·) (· < ·) a b :=
  rfl

/-- Coordinate characterization of `lexLt`: there is a first index `n` where `a` and `b`
differ, and `a n < b n`. -/
@[simp]
theorem lexLt_iff (a b : ℕ → Fin 2) :
    lexLt a b ↔ ∃ n : ℕ, (∀ i < n, a i = b i) ∧ a n < b n :=
  Iff.rfl

/-- `lexLt` is irreflexive. -/
theorem lexLt_irrefl (a : ℕ → Fin 2) : ¬ lexLt a a := by
  rintro ⟨n, _, hlt⟩
  exact lt_irrefl _ hlt

/-- `lexLt` is transitive. -/
theorem lexLt_trans {a b c : ℕ → Fin 2} (hab : lexLt a b) (hbc : lexLt b c) :
    lexLt a c := by
  rcases hab with ⟨m, hm_eq, hm_lt⟩
  rcases hbc with ⟨n, hn_eq, hn_lt⟩
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · refine ⟨m, fun i hi ↦ (hm_eq i hi).trans (hn_eq i (hi.trans hmn)), ?_⟩
    rw [← hn_eq m hmn]
    exact hm_lt
  · exact ⟨m, fun i hi ↦ (hm_eq i hi).trans (hn_eq i hi), hm_lt.trans hn_lt⟩
  · refine ⟨n, fun i hi ↦ (hm_eq i (hi.trans hnm)).trans (hn_eq i hi), ?_⟩
    rw [hm_eq n hnm]
    exact hn_lt

/-- Trichotomy for `lexLt` on `ℕ → Fin 2`. -/
theorem lexLt_trichotomous (a b : ℕ → Fin 2) :
    lexLt a b ∨ a = b ∨ lexLt b a := by
  by_cases heq : a = b
  · exact Or.inr (Or.inl heq)
  · have hex : ∃ n : ℕ, a n ≠ b n := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    classical
    let n := Nat.find hex
    have hn_ne : a n ≠ b n := Nat.find_spec hex
    have hn_eq : ∀ i < n, a i = b i := by
      intro i hi
      by_contra hne
      exact Nat.find_min hex hi hne
    rcases lt_trichotomy (a n) (b n) with hlt | heq_n | hgt
    · exact Or.inl ⟨n, hn_eq, hlt⟩
    · exact False.elim (hn_ne heq_n)
    · exact Or.inr (Or.inr ⟨n, fun i hi ↦ (hn_eq i hi).symm, hgt⟩)

/-- Negation of `lexLt a b` in terms of equality or reverse order. -/
theorem not_lexLt_iff_eq_or_lexLt {a b : ℕ → Fin 2} :
    ¬ lexLt a b ↔ a = b ∨ lexLt b a := by
  constructor
  · intro hnot
    rcases lexLt_trichotomous a b with hlt | heq | hgt
    · exact False.elim (hnot hlt)
    · exact Or.inl heq
    · exact Or.inr hgt
  · rintro (rfl | hgt)
    · exact lexLt_irrefl a
    · intro hlt
      exact lexLt_irrefl a (lexLt_trans hlt hgt)

/-- `a` is the lazy expansion of `x` in base `β`: it evaluates to `x` and is
lexicographically smallest in `betaExpansionSet β x`. -/
def IsLazyExpansion (β x : ℝ) (a : ℕ → Fin 2) : Prop :=
  a ∈ betaExpansionSet β x ∧ ∀ b ∈ betaExpansionSet β x, a ≠ b → lexLt a b

/-- Unfolding lemma for `IsLazyExpansion`. -/
theorem isLazyExpansion_def (β x : ℝ) (a : ℕ → Fin 2) :
    IsLazyExpansion β x a =
      (a ∈ betaExpansionSet β x ∧ ∀ b ∈ betaExpansionSet β x, a ≠ b → lexLt a b) :=
  rfl

/-- Expanded equivalence for `IsLazyExpansion`. -/
theorem isLazyExpansion_iff {β x : ℝ} {a : ℕ → Fin 2} :
    IsLazyExpansion β x a ↔
      evalBeta β a = x ∧ ∀ b, evalBeta β b = x → a ≠ b → lexLt a b :=
  Iff.rfl

/-- Evaluation of a lazy expansion equals `x`. -/
theorem IsLazyExpansion.evalBeta_eq {β x : ℝ} {a : ℕ → Fin 2}
    (h : IsLazyExpansion β x a) : evalBeta β a = x :=
  h.1

/-- `a` is the greedy expansion of `x` in base `β`: it evaluates to `x` and is
lexicographically largest in `betaExpansionSet β x`. -/
def IsGreedyExpansion (β x : ℝ) (a : ℕ → Fin 2) : Prop :=
  a ∈ betaExpansionSet β x ∧ ∀ b ∈ betaExpansionSet β x, b ≠ a → lexLt b a

/-- Unfolding lemma for `IsGreedyExpansion`. -/
theorem isGreedyExpansion_def (β x : ℝ) (a : ℕ → Fin 2) :
    IsGreedyExpansion β x a =
      (a ∈ betaExpansionSet β x ∧ ∀ b ∈ betaExpansionSet β x, b ≠ a → lexLt b a) :=
  rfl

/-- Expanded equivalence for `IsGreedyExpansion`. -/
theorem isGreedyExpansion_iff {β x : ℝ} {a : ℕ → Fin 2} :
    IsGreedyExpansion β x a ↔
      evalBeta β a = x ∧ ∀ b, evalBeta β b = x → b ≠ a → lexLt b a :=
  Iff.rfl

/-- Evaluation of a greedy expansion equals `x`. -/
theorem IsGreedyExpansion.evalBeta_eq {β x : ℝ} {a : ℕ → Fin 2}
    (h : IsGreedyExpansion β x a) : evalBeta β a = x :=
  h.1

/-- `a` is the unique expansion of `x` in base `β`: `betaExpansionSet β x = {a}`. -/
def IsUniqueExpansion (β x : ℝ) (a : ℕ → Fin 2) : Prop :=
  betaExpansionSet β x = {a}

/-- Unfolding lemma for `IsUniqueExpansion`. -/
theorem isUniqueExpansion_def (β x : ℝ) (a : ℕ → Fin 2) :
    IsUniqueExpansion β x a = (betaExpansionSet β x = {a}) :=
  rfl

/-- Expanded equivalence for `IsUniqueExpansion`. -/
theorem isUniqueExpansion_iff {β x : ℝ} {a : ℕ → Fin 2} :
    IsUniqueExpansion β x a ↔ evalBeta β a = x ∧ ∀ b, evalBeta β b = x → b = a := by
  simp only [IsUniqueExpansion, Set.ext_iff, mem_betaExpansionSet_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    exact ⟨(h a).mpr rfl, fun b hb ↦ (h b).mp hb⟩
  · rintro ⟨ha, huniq⟩ b
    exact ⟨fun hb ↦ huniq b hb, fun hba ↦ hba ▸ ha⟩

/-- An expansion is unique if and only if it is both greedy and lazy. -/
theorem isUniqueExpansion_iff_isGreedy_and_isLazy {β x : ℝ} {a : ℕ → Fin 2} :
    IsUniqueExpansion β x a ↔ IsGreedyExpansion β x a ∧ IsLazyExpansion β x a := by
  rw [isUniqueExpansion_iff]
  constructor
  · rintro ⟨ha, huniq⟩
    refine ⟨⟨ha, fun b hb hne ↦ False.elim (hne (huniq b hb))⟩,
            ⟨ha, fun b hb hne ↦ False.elim (hne.symm (huniq b hb))⟩⟩
  · rintro ⟨⟨ha, hgreedy⟩, ⟨_, hlazy⟩⟩
    refine ⟨ha, fun b hb ↦ ?_⟩
    by_contra hne
    exact lexLt_irrefl a (lexLt_trans (hlazy b hb (Ne.symm hne)) (hgreedy b hb hne))

/-! ### Geometric series and tail bounds for `evalBeta` -/

/-- Summability of `n ↦ (β ^ (n + 1))⁻¹` when `1 < β`. -/
theorem summable_inv_pow_succ {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ ↦ (β ^ (n + 1))⁻¹) := by
  have h0 : 0 ≤ β⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hgeom : Summable (fun n : ℕ ↦ β⁻¹ * (β⁻¹) ^ n) :=
    (summable_geometric_of_lt_one h0 h1).mul_left β⁻¹
  refine hgeom.congr fun n ↦ ?_
  rw [pow_succ', mul_inv, inv_pow]

/-- Exact sum $\sum_{n=0}^{\infty} \beta^{-(n+1)} = \frac{1}{\beta - 1}$ for `1 < β`. -/
theorem tsum_inv_pow_succ {β : ℝ} (hβ : 1 < β) :
    (∑' n : ℕ, (β ^ (n + 1))⁻¹) = 1 / (β - 1) := by
  have hβ0 : β ≠ 0 := by linarith
  have hβ1 : β - 1 ≠ 0 := by linarith
  have h0 : 0 ≤ β⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hcongr : (fun n : ℕ ↦ (β ^ (n + 1))⁻¹) = (fun n : ℕ ↦ β⁻¹ * (β⁻¹) ^ n) := by
    ext n
    rw [pow_succ', mul_inv, inv_pow]
  rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
  field_simp

/-- Summability of the $\beta$-expansion series for any digit sequence when `1 < β`. -/
theorem summable_evalBeta {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) :
    Summable (fun n : ℕ ↦ (a n : ℝ) * (β ^ (n + 1))⁻¹) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (summable_inv_pow_succ hβ)
  · exact mul_nonneg (fin2_cast_nonneg _) (inv_nonneg.mpr (pow_nonneg (by linarith) _))
  · exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (by linarith) _)) (fin2_cast_le_one _)

/-- Lower bound `0 ≤ evalBeta β a` for `1 < β`. -/
theorem evalBeta_nonneg {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) :
    0 ≤ evalBeta β a := by
  rw [evalBeta_def]
  exact tsum_nonneg fun n ↦
    mul_nonneg (fin2_cast_nonneg _) (inv_nonneg.mpr (pow_nonneg (by linarith) _))

/-- Upper bound `evalBeta β a ≤ 1 / (β - 1)` for `1 < β`. -/
theorem evalBeta_le_inv_sub_one {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) :
    evalBeta β a ≤ 1 / (β - 1) := by
  rw [evalBeta_def, ← tsum_inv_pow_succ hβ]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_evalBeta hβ a) (summable_inv_pow_succ hβ)
  exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (by linarith) _)) (fin2_cast_le_one _)

/-- Evaluation of the all-zero sequence is `0`. -/
@[simp]
theorem evalBeta_zero (β : ℝ) : evalBeta β (fun _ ↦ 0) = 0 := by
  simp [evalBeta_def]

/-- Evaluation of the all-one sequence is `1 / (β - 1)` when `1 < β`. -/
@[simp]
theorem evalBeta_one {β : ℝ} (hβ : 1 < β) :
    evalBeta β (fun _ ↦ 1) = 1 / (β - 1) := by
  simp [evalBeta_def, tsum_inv_pow_succ hβ]

/-- Evaluation of the complemented sequence `1 - a` equals `1 / (β - 1) - evalBeta β a`. -/
theorem evalBeta_one_sub {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) :
    evalBeta β (fun n ↦ 1 - a n) = 1 / (β - 1) - evalBeta β a := by
  rw [evalBeta_def, evalBeta_def, ← tsum_inv_pow_succ hβ,
    ← Summable.tsum_sub (summable_inv_pow_succ hβ) (summable_evalBeta hβ a)]
  congr 1 with n
  rw [fin2_one_sub_cast]
  ring

/-- Splitting `evalBeta β a` into its first `k` terms and scaled tail. -/
theorem evalBeta_eq_add_tail {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) (k : ℕ) :
    evalBeta β a =
      (∑ i ∈ Finset.range k, (a i : ℝ) * (β ^ (i + 1))⁻¹) +
        (β ^ k)⁻¹ * evalBeta β (fun i ↦ a (k + i)) := by
  have hsum := summable_evalBeta hβ a
  rw [evalBeta_def, ← Summable.sum_add_tsum_nat_add k hsum, evalBeta_def, ← tsum_mul_left]
  congr 1
  congr 1 with i
  have hpow : β ^ (i + k + 1) = β ^ k * β ^ (i + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, show i + k = k + i by omega, mul_inv]
  ring

/-- One-step unfolding of `evalBeta β a` at the leading digit `a 0`. -/
theorem evalBeta_cons {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) :
    evalBeta β a = (a 0 : ℝ) * β⁻¹ + β⁻¹ * evalBeta β (fun i ↦ a (i + 1)) := by
  have h := evalBeta_eq_add_tail hβ a 1
  simpa [add_comm] using h

/-- `evalBeta β a = 0` holds if and only if `a` is identically `0`. -/
theorem evalBeta_eq_zero_iff {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) :
    evalBeta β a = 0 ↔ a = fun _ ↦ 0 := by
  constructor
  · intro h0
    ext n
    have hnonneg : ∀ m : ℕ, 0 ≤ (a m : ℝ) * (β ^ (m + 1))⁻¹ := fun m ↦
      mul_nonneg (fin2_cast_nonneg _) (inv_nonneg.mpr (pow_nonneg (by linarith) _))
    have hle : (a n : ℝ) * (β ^ (n + 1))⁻¹ ≤ evalBeta β a :=
      (summable_evalBeta hβ a).le_tsum n (fun m _ ↦ hnonneg m)
    have hterm : (a n : ℝ) * (β ^ (n + 1))⁻¹ = 0 := by
      linarith [hnonneg n]
    have hinv_ne : (β ^ (n + 1))⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero _ (by linarith))
    rcases mul_eq_zero.mp hterm with hcast | hinv
    · generalize hd : a n = d at hcast ⊢
      fin_cases d
      · rfl
      · norm_num at hcast
    · exact False.elim (hinv_ne hinv)
  · rintro rfl
    exact evalBeta_zero β

/-- `evalBeta β a = 1 / (β - 1)` holds if and only if `a` is identically `1`. -/
theorem evalBeta_eq_inv_sub_one_iff {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) :
    evalBeta β a = 1 / (β - 1) ↔ a = fun _ ↦ 1 := by
  constructor
  · intro htop
    have hcomp : evalBeta β (fun n ↦ 1 - a n) = 0 := by
      rw [evalBeta_one_sub hβ a, htop, sub_self]
    have hzero := (evalBeta_eq_zero_iff hβ (fun n ↦ 1 - a n)).mp hcomp
    ext n
    have hn : (1 : Fin 2) - a n = 0 := congr_fun hzero n
    generalize hd : a n = d at hn ⊢
    fin_cases d
    · norm_num at hn
    · rfl
  · rintro rfl
    exact evalBeta_one hβ

/-- Tail sum from index `k + 1` onward is bounded by `β ^ (-(k + 1)) / (β - 1)`. -/
theorem tail_sum_le {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) (k : ℕ) :
    (∑' i : ℕ, (a (k + 1 + i) : ℝ) * (β ^ (k + 1 + i + 1))⁻¹) ≤
      (β ^ (k + 1))⁻¹ * (1 / (β - 1)) := by
  have htail := evalBeta_eq_add_tail hβ a (k + 1)
  have hsum := summable_evalBeta hβ a
  rw [evalBeta_def, ← Summable.sum_add_tsum_nat_add (k + 1) hsum] at htail
  have heq : (∑' i : ℕ, (a (k + 1 + i) : ℝ) * (β ^ (k + 1 + i + 1))⁻¹) =
      (β ^ (k + 1))⁻¹ * evalBeta β (fun i ↦ a (k + 1 + i)) := by
    have h1 := add_left_cancel htail
    rw [← h1]
    congr 1 with i
    rw [show k + 1 + i = i + (k + 1) by omega]
  rw [heq]
  exact mul_le_mul_of_nonneg_left (evalBeta_le_inv_sub_one hβ _)
    (inv_nonneg.mpr (pow_nonneg (by linarith) _))

end Papers.arxiv_2412_10378
