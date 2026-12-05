module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Alfaya, L. A. Calvo, A. Martínez de
   Guinea, J. Rodrigo, A. Srinivasan, "A classification of Markoff-Fibonacci m-triples",
   arXiv:2405.08509, https://arxiv.org/abs/2405.08509. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.NumberTheory.Markoff.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Markoff--Fibonacci Definitions, Binet Formula, Vajda Identity, and Quotient Bounds

Foundational definitions for Markoff $m$-triples and Markoff--Fibonacci $m$-triples together
with the Fibonacci identities and inequalities of Section 2 of D. Alfaya, L. A. Calvo,
A. Martínez de Guinea, J. Rodrigo, and A. Srinivasan, *A classification of Markoff-Fibonacci
$m$-triples* (`arXiv:2405.08509`):

- Ordered Markoff $m$-triples `IsMarkoffTriple`, minimal Markoff $m$-triples
  `IsMinimalMarkoffTriple` ($z \ge 3 x y$), Markoff--Fibonacci $m$-triples
  `IsMarkoffFibTriple`, index-level form `markoffFibM` and `IsMarkoffFibIndices`, and equivalence
  between value triples and index triples $2 \le a \le b \le c$.
- Binet's formula `binet_fib` and golden-ratio bounds.
- Fibonacci quotient bracketing `fib_div_fib_mem_Icc_int` and `fib_div_fib_mem_Icc` for
  $k_{N, a} \le F(n) / F(n + a) \le K_{N, a}$ ($n \ge N$), plus rational sandwich helpers
  corresponding to Tables 1 and 2 of Appendix A.2.
- Vajda's identity `vajda_intFib` and `vajda_fib`, and the comparison `fib_le_three_mul_iff`,
  `three_mul_lt_fib_iff`, and `fib_eq_three_mul_iff` between $F(c)$ and $3 F(a) F(b)$.

## Main declarations

- `IsFib`, `fib_eq_fib_iff_of_two_le`, `fib_le_fib_iff_of_two_le`, `fib_lt_fib_iff_of_two_le`,
  `IsMarkoffTriple`, `IsMinimalMarkoffTriple`, `IsMarkoffFibTriple`,
  `IsMinimalMarkoffFibTriple`, `markoffFibM`, `IsMarkoffFibIndices`,
  `IsMinimalMarkoffFibIndices`, `isMarkoffFibTriple_iff_exists_indices`,
  `isMinimalMarkoffFibTriple_iff_exists_indices`.
- `binet_fib`, `fibQuotLower`, `fibQuotUpper`, `fibQuotLowerNat`, `fibQuotUpperNat`,
  `fib_div_fib_mem_Icc_int`, `fib_div_fib_mem_Icc`.
- `vajda_intFib`, `vajda_fib`, `fib_add_eq_mul_add_mul`.
- `fib_le_three_mul_iff`, `three_mul_lt_fib_iff`, `fib_eq_three_mul_iff`.

## Source correspondence

- `main.tex` (`arXiv:2405.08509`):
  - Section 1: `IsMarkoffTriple`,
    `IsMinimalMarkoffTriple`, `IsMarkoffFibTriple`, `IsMinimalMarkoffFibTriple`.
  - Section 2: `binet_fib`.
  - Lemma `\label{lemma:boundFibonacciQuotient}`: `fibQuotLower`, `fibQuotUpper`,
    `fib_div_fib_mem_Icc_int`, `fib_div_fib_mem_Icc`.
  - Remark `\label{rmk:FibonacciQuotientBounds}` and Appendix A.2:
    `fib_add_two_le_three_mul_fib`, `three_mul_fib_lt_fib_add_three`,
    `two_mul_fib_sq_lt_fib_succ_sq`, `le_fib_sub_div_fib_of_le`, `fib_sub_div_fib_le_of_le`.
  - Remark `\label{rmk:Vadja}`: `vajda_intFib`, `vajda_fib`, `fib_add_eq_mul_add_mul`.
  - Lemma `\label{lemma:F(n+m)<=3F(n)F(m)}`: `fib_le_three_mul_iff`,
    `three_mul_lt_fib_iff`, `fib_eq_three_mul_iff`.
  - Section 3: `markoffFibM`, `IsMarkoffFibIndices`,
    `IsMinimalMarkoffFibIndices`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_08509

local notation "φ" => Real.goldenRatio
local notation "ψ" => Real.goldenConj

/-! ### Core predicates for Markoff and Markoff--Fibonacci $m$-triples -/

/-- A natural number `n` is a Fibonacci number if `n = Nat.fib k` for some `k : ℕ`. -/
def IsFib (n : ℕ) : Prop :=
  ∃ k : ℕ, Nat.fib k = n

lemma isFib_def (n : ℕ) : IsFib n = (∃ k : ℕ, Nat.fib k = n) := rfl

@[simp, grind =]
theorem isFib_iff {n : ℕ} : IsFib n ↔ ∃ k : ℕ, Nat.fib k = n := Iff.rfl

/-- Every value `Nat.fib k` satisfies `IsFib`. -/
theorem isFib_fib (k : ℕ) : IsFib (Nat.fib k) := ⟨k, rfl⟩

private lemma fib_injective_on_two_le : Set.InjOn Nat.fib (Set.Ici 2) :=
  Nat.fib_strictMonoOn.injOn

/-- Equality of Fibonacci numbers at indices `≥ 2` is equivalent to equality of indices. -/
theorem fib_eq_fib_iff_of_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Nat.fib a = Nat.fib b ↔ a = b :=
  fib_injective_on_two_le.eq_iff ha hb

/-- Ordering of Fibonacci numbers at indices `≥ 2` is equivalent to ordering of indices. -/
theorem fib_le_fib_iff_of_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Nat.fib a ≤ Nat.fib b ↔ a ≤ b :=
  Nat.fib_strictMonoOn.le_iff_le ha hb

/-- Strict ordering of Fibonacci numbers at indices `≥ 2` is equivalent to strict ordering of
indices. -/
theorem fib_lt_fib_iff_of_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Nat.fib a < Nat.fib b ↔ a < b :=
  Nat.fib_strictMonoOn.lt_iff_lt ha hb

/-- Every positive Fibonacci number has a unique index `k ≥ 2`. -/
theorem existsUnique_fib_index_of_pos {n : ℕ} (hn : 0 < n) (hf : IsFib n) :
    ∃! k : ℕ, 2 ≤ k ∧ Nat.fib k = n := by
  rcases hf with ⟨k, rfl⟩
  have hk0 : k ≠ 0 := by
    intro h0
    subst h0
    simp at hn
  rcases eq_or_ne k 1 with rfl | hk1
  · refine ⟨2, ⟨le_rfl, rfl⟩, fun j ⟨hj2, hj⟩ ↦ ?_⟩
    exact (fib_eq_fib_iff_of_two_le hj2 le_rfl).mp hj
  · have hk2 : 2 ≤ k := by omega
    refine ⟨k, ⟨hk2, rfl⟩, fun j ⟨hj2, hj⟩ ↦ ?_⟩
    exact (fib_eq_fib_iff_of_two_le hj2 hk2).mp hj

/-- Injectivity of Fibonacci triples `(F(a), F(b), F(c))` on indices `≥ 2`. -/
theorem fib_triple_inj {a b c a' b' c' : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (ha' : 2 ≤ a') (hb' : 2 ≤ b') (hc' : 2 ≤ c')
    (h : (Nat.fib a, Nat.fib b, Nat.fib c) = (Nat.fib a', Nat.fib b', Nat.fib c')) :
    a = a' ∧ b = b' ∧ c = c' := by
  simp only [Prod.mk.injEq] at h
  exact ⟨(fib_eq_fib_iff_of_two_le ha ha').mp h.1,
    (fib_eq_fib_iff_of_two_le hb hb').mp h.2.1,
    (fib_eq_fib_iff_of_two_le hc hc').mp h.2.2⟩

/-- An ordered Markoff $m$-triple (`m > 0`) is a positive integer solution `0 < x ≤ y ≤ z` to
`x^2 + y^2 + z^2 = 3 * x * y * z + m`. -/
def IsMarkoffTriple (m x y z : ℕ) : Prop :=
  0 < m ∧ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z + m

lemma isMarkoffTriple_def (m x y z : ℕ) :
    IsMarkoffTriple m x y z =
      (0 < m ∧ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z + m) := rfl

@[simp, grind =]
theorem isMarkoffTriple_iff {m x y z : ℕ} :
    IsMarkoffTriple m x y z ↔
      0 < m ∧ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z + m := Iff.rfl

/-- Bridge between `IsMarkoffTriple` and `TauCeti.markoffForm` on `Fin 3 → ℤ`. -/
theorem isMarkoffTriple_iff_markoffForm {m x y z : ℕ} :
    IsMarkoffTriple m x y z ↔
      0 < m ∧ 0 < x ∧ x ≤ y ∧ y ≤ z ∧
        TauCeti.markoffForm ![(x : ℤ), y, z] = (m : ℤ) := by
  rw [isMarkoffTriple_iff]
  simp only [TauCeti.markoffForm_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hz_val : ![(x : ℤ), y, z] 2 = (z : ℤ) := rfl
  change x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z + m ↔
    (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (![(x : ℤ), y, z] 2) ^ 2 -
      3 * (x : ℤ) * (y : ℤ) * (![(x : ℤ), y, z] 2) = (m : ℤ)
  rw [hz_val]
  constructor
  · intro h
    have hz : ((x ^ 2 + y ^ 2 + z ^ 2 : ℕ) : ℤ) = ((3 * x * y * z + m : ℕ) : ℤ) :=
      congrArg Nat.cast h
    push_cast at hz
    linarith
  · intro h
    have hz : ((x ^ 2 + y ^ 2 + z ^ 2 : ℕ) : ℤ) = ((3 * x * y * z + m : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Nat.cast_injective hz

/-- An ordered Markoff $m$-triple `(x, y, z)` is minimal if `z ≥ 3 * x * y`. -/
def IsMinimalMarkoffTriple (m x y z : ℕ) : Prop :=
  IsMarkoffTriple m x y z ∧ 3 * x * y ≤ z

lemma isMinimalMarkoffTriple_def (m x y z : ℕ) :
    IsMinimalMarkoffTriple m x y z = (IsMarkoffTriple m x y z ∧ 3 * x * y ≤ z) := rfl

@[simp, grind =]
theorem isMinimalMarkoffTriple_iff {m x y z : ℕ} :
    IsMinimalMarkoffTriple m x y z ↔ IsMarkoffTriple m x y z ∧ 3 * x * y ≤ z := Iff.rfl

/-- An ordered Markoff--Fibonacci $m$-triple is an ordered Markoff $m$-triple whose three
coordinates are Fibonacci numbers. -/
def IsMarkoffFibTriple (m x y z : ℕ) : Prop :=
  IsMarkoffTriple m x y z ∧ IsFib x ∧ IsFib y ∧ IsFib z

lemma isMarkoffFibTriple_def (m x y z : ℕ) :
    IsMarkoffFibTriple m x y z =
      (IsMarkoffTriple m x y z ∧ IsFib x ∧ IsFib y ∧ IsFib z) := rfl

@[simp, grind =]
theorem isMarkoffFibTriple_iff {m x y z : ℕ} :
    IsMarkoffFibTriple m x y z ↔
      IsMarkoffTriple m x y z ∧ IsFib x ∧ IsFib y ∧ IsFib z := Iff.rfl

/-- A minimal Markoff--Fibonacci $m$-triple is a minimal Markoff $m$-triple with Fibonacci
components. -/
def IsMinimalMarkoffFibTriple (m x y z : ℕ) : Prop :=
  IsMinimalMarkoffTriple m x y z ∧ IsFib x ∧ IsFib y ∧ IsFib z

lemma isMinimalMarkoffFibTriple_def (m x y z : ℕ) :
    IsMinimalMarkoffFibTriple m x y z =
      (IsMinimalMarkoffTriple m x y z ∧ IsFib x ∧ IsFib y ∧ IsFib z) := rfl

@[simp, grind =]
theorem isMinimalMarkoffFibTriple_iff {m x y z : ℕ} :
    IsMinimalMarkoffFibTriple m x y z ↔
      IsMinimalMarkoffTriple m x y z ∧ IsFib x ∧ IsFib y ∧ IsFib z := Iff.rfl

/-- Every minimal Markoff--Fibonacci $m$-triple is a Markoff--Fibonacci $m$-triple. -/
theorem IsMinimalMarkoffFibTriple.isMarkoffFibTriple {m x y z : ℕ}
    (h : IsMinimalMarkoffFibTriple m x y z) : IsMarkoffFibTriple m x y z :=
  ⟨h.1.1, h.2⟩

/-- The integer polynomial `m(a, b, c) = F(a)^2 + F(b)^2 + F(c)^2 - 3 F(a) F(b) F(c)`. -/
def markoffFibM (a b c : ℕ) : ℤ :=
  (Nat.fib a : ℤ) ^ 2 + (Nat.fib b : ℤ) ^ 2 + (Nat.fib c : ℤ) ^ 2 -
    3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) * (Nat.fib c : ℤ)

lemma markoffFibM_def (a b c : ℕ) :
    markoffFibM a b c =
      (Nat.fib a : ℤ) ^ 2 + (Nat.fib b : ℤ) ^ 2 + (Nat.fib c : ℤ) ^ 2 -
        3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) * (Nat.fib c : ℤ) := rfl

/-- `markoffFibM a b c` equals `TauCeti.markoffForm` evaluated at `(F(a), F(b), F(c))`. -/
theorem markoffFibM_eq_markoffForm (a b c : ℕ) :
    markoffFibM a b c = TauCeti.markoffForm ![(Nat.fib a : ℤ), Nat.fib b, Nat.fib c] := by
  rw [markoffFibM_def, TauCeti.markoffForm_eq]
  simp

/-- Index-level ordered Markoff--Fibonacci $m$-triple: `0 < m`, `2 ≤ a ≤ b ≤ c`, and
`m(a, b, c) = m`. -/
def IsMarkoffFibIndices (m a b c : ℕ) : Prop :=
  0 < m ∧ 2 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ markoffFibM a b c = (m : ℤ)

lemma isMarkoffFibIndices_def (m a b c : ℕ) :
    IsMarkoffFibIndices m a b c =
      (0 < m ∧ 2 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ markoffFibM a b c = (m : ℤ)) := rfl

@[simp, grind =]
theorem isMarkoffFibIndices_iff {m a b c : ℕ} :
    IsMarkoffFibIndices m a b c ↔
      0 < m ∧ 2 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ markoffFibM a b c = (m : ℤ) := Iff.rfl

/-- Index-level minimal Markoff--Fibonacci $m$-triple: `IsMarkoffFibIndices m a b c` and
`F(c) ≥ 3 F(a) F(b)`. -/
def IsMinimalMarkoffFibIndices (m a b c : ℕ) : Prop :=
  IsMarkoffFibIndices m a b c ∧ 3 * Nat.fib a * Nat.fib b ≤ Nat.fib c

lemma isMinimalMarkoffFibIndices_def (m a b c : ℕ) :
    IsMinimalMarkoffFibIndices m a b c =
      (IsMarkoffFibIndices m a b c ∧ 3 * Nat.fib a * Nat.fib b ≤ Nat.fib c) := rfl

@[simp, grind =]
theorem isMinimalMarkoffFibIndices_iff {m a b c : ℕ} :
    IsMinimalMarkoffFibIndices m a b c ↔
      IsMarkoffFibIndices m a b c ∧ 3 * Nat.fib a * Nat.fib b ≤ Nat.fib c := Iff.rfl

/-- An index-level Markoff--Fibonacci $m$-triple yields a value-level Markoff--Fibonacci
$m$-triple `(F(a), F(b), F(c))`. -/
theorem isMarkoffFibTriple_of_indices {m a b c : ℕ} (h : IsMarkoffFibIndices m a b c) :
    IsMarkoffFibTriple m (Nat.fib a) (Nat.fib b) (Nat.fib c) := by
  rcases h with ⟨hm, ha, hab, hbc, heq⟩
  refine ⟨⟨hm, Nat.fib_pos.mpr (by omega), Nat.fib_mono hab, Nat.fib_mono hbc, ?_⟩,
    isFib_fib a, isFib_fib b, isFib_fib c⟩
  rw [markoffFibM_def] at heq
  zify
  linarith

/-- Equivalence between value-level and index-level Markoff--Fibonacci $m$-triples. -/
theorem isMarkoffFibTriple_iff_exists_indices {m x y z : ℕ} :
    IsMarkoffFibTriple m x y z ↔
      ∃ a b c, IsMarkoffFibIndices m a b c ∧
        Nat.fib a = x ∧ Nat.fib b = y ∧ Nat.fib c = z := by
  constructor
  · rintro ⟨⟨hm, hx, hxy, hyz, heq⟩, hfx, hfy, hfz⟩
    obtain ⟨a, ⟨ha2, rfl⟩, _⟩ := existsUnique_fib_index_of_pos hx hfx
    obtain ⟨b, ⟨hb2, rfl⟩, _⟩ := existsUnique_fib_index_of_pos (lt_of_lt_of_le hx hxy) hfy
    obtain ⟨c, ⟨hc2, rfl⟩, _⟩ :=
      existsUnique_fib_index_of_pos (lt_of_lt_of_le (lt_of_lt_of_le hx hxy) hyz) hfz
    refine ⟨a, b, c, ⟨hm, ha2, (fib_le_fib_iff_of_two_le ha2 hb2).mp hxy,
      (fib_le_fib_iff_of_two_le hb2 hc2).mp hyz, ?_⟩, rfl, rfl, rfl⟩
    rw [markoffFibM_def]
    zify at heq
    linarith
  · rintro ⟨a, b, c, h, rfl, rfl, rfl⟩
    exact isMarkoffFibTriple_of_indices h

/-- An index-level minimal Markoff--Fibonacci $m$-triple yields a value-level minimal
Markoff--Fibonacci $m$-triple. -/
theorem isMinimalMarkoffFibTriple_of_indices {m a b c : ℕ}
    (h : IsMinimalMarkoffFibIndices m a b c) :
    IsMinimalMarkoffFibTriple m (Nat.fib a) (Nat.fib b) (Nat.fib c) :=
  ⟨⟨(isMarkoffFibTriple_of_indices h.1).1, h.2⟩, isFib_fib a, isFib_fib b, isFib_fib c⟩

/-- Equivalence between value-level and index-level minimal Markoff--Fibonacci $m$-triples. -/
theorem isMinimalMarkoffFibTriple_iff_exists_indices {m x y z : ℕ} :
    IsMinimalMarkoffFibTriple m x y z ↔
      ∃ a b c, IsMinimalMarkoffFibIndices m a b c ∧
        Nat.fib a = x ∧ Nat.fib b = y ∧ Nat.fib c = z := by
  constructor
  · rintro ⟨⟨hmt, hmin⟩, hfx, hfy, hfz⟩
    obtain ⟨a, b, c, hi, rfl, rfl, rfl⟩ :=
      isMarkoffFibTriple_iff_exists_indices.mp ⟨hmt, hfx, hfy, hfz⟩
    exact ⟨a, b, c, ⟨hi, hmin⟩, rfl, rfl, rfl⟩
  · rintro ⟨a, b, c, h, rfl, rfl, rfl⟩
    exact isMinimalMarkoffFibTriple_of_indices h

/-! ### Binet's formula and golden-ratio bounds -/

/-- Binet's formula `F(n) = (φ^n - ψ^n) / √5` for `n : ℕ`. -/
theorem binet_fib (n : ℕ) : (Nat.fib n : ℝ) = (φ ^ n - ψ ^ n) / √5 :=
  Real.coe_fib_eq n

/-- Numerical lower bound `2.2360679 < √5`. -/
theorem sqrt_five_gt : (22360679 / 10000000 : ℝ) < √5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- Numerical upper bound `√5 < 2.2360680`. -/
theorem sqrt_five_lt : √5 < (22360680 / 10000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Numerical lower bound `1.6180339 < φ`. -/
theorem goldenRatio_gt : (16180339 / 10000000 : ℝ) < φ := by
  have h := sqrt_five_gt
  have hdef : φ = (1 + √5) / 2 := rfl
  linarith

/-- Numerical upper bound `φ < 1.6180340`. -/
theorem goldenRatio_lt : φ < (16180340 / 10000000 : ℝ) := by
  have h := sqrt_five_lt
  have hdef : φ = (1 + √5) / 2 := rfl
  linarith

/-! ### Lemma 2.1: Bounds on quotients of Fibonacci numbers -/

/-- Lower quotient bound `k_{N, a} = min (F(N)/F(N+a), F(N+1)/F(N+1+a))` for integer shifts `a`. -/
noncomputable def fibQuotLower (N : ℕ) (a : ℤ) : ℝ :=
  min ((Int.fib N : ℝ) / (Int.fib (N + a) : ℝ))
    ((Int.fib (N + 1) : ℝ) / (Int.fib (N + 1 + a) : ℝ))

lemma fibQuotLower_def (N : ℕ) (a : ℤ) :
    fibQuotLower N a =
      min ((Int.fib N : ℝ) / (Int.fib (N + a) : ℝ))
        ((Int.fib (N + 1) : ℝ) / (Int.fib (N + 1 + a) : ℝ)) := rfl

/-- Upper quotient bound `K_{N, a} = max (F(N)/F(N+a), F(N+1)/F(N+1+a))` for integer shifts `a`. -/
noncomputable def fibQuotUpper (N : ℕ) (a : ℤ) : ℝ :=
  max ((Int.fib N : ℝ) / (Int.fib (N + a) : ℝ))
    ((Int.fib (N + 1) : ℝ) / (Int.fib (N + 1 + a) : ℝ))

lemma fibQuotUpper_def (N : ℕ) (a : ℤ) :
    fibQuotUpper N a =
      max ((Int.fib N : ℝ) / (Int.fib (N + a) : ℝ))
        ((Int.fib (N + 1) : ℝ) / (Int.fib (N + 1 + a) : ℝ)) := rfl

/-- Lower quotient bound `k_{N, a}` for natural-number shifts `a : ℕ`. -/
noncomputable def fibQuotLowerNat (N a : ℕ) : ℝ :=
  min ((Nat.fib N : ℝ) / (Nat.fib (N + a) : ℝ))
    ((Nat.fib (N + 1) : ℝ) / (Nat.fib (N + 1 + a) : ℝ))

lemma fibQuotLowerNat_def (N a : ℕ) :
    fibQuotLowerNat N a =
      min ((Nat.fib N : ℝ) / (Nat.fib (N + a) : ℝ))
        ((Nat.fib (N + 1) : ℝ) / (Nat.fib (N + 1 + a) : ℝ)) := rfl

/-- Upper quotient bound `K_{N, a}` for natural-number shifts `a : ℕ`. -/
noncomputable def fibQuotUpperNat (N a : ℕ) : ℝ :=
  max ((Nat.fib N : ℝ) / (Nat.fib (N + a) : ℝ))
    ((Nat.fib (N + 1) : ℝ) / (Nat.fib (N + 1 + a) : ℝ))

lemma fibQuotUpperNat_def (N a : ℕ) :
    fibQuotUpperNat N a =
      max ((Nat.fib N : ℝ) / (Nat.fib (N + a) : ℝ))
        ((Nat.fib (N + 1) : ℝ) / (Nat.fib (N + 1 + a) : ℝ)) := rfl

private lemma intFib_pos_of_pos {z : ℤ} (hz : 0 < z) : (0 : ℝ) < (Int.fib z : ℝ) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz.le
  rw [Int.fib_natCast, Int.cast_natCast]
  exact Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))

private lemma fib_linear_sandwich_int {N : ℕ} {a : ℤ} {k K : ℝ}
    (hk0 : k * (Int.fib (N + a) : ℝ) ≤ (Int.fib N : ℝ))
    (hk1 : k * (Int.fib (N + 1 + a) : ℝ) ≤ (Int.fib (N + 1) : ℝ))
    (hK0 : (Int.fib N : ℝ) ≤ K * (Int.fib (N + a) : ℝ))
    (hK1 : (Int.fib (N + 1) : ℝ) ≤ K * (Int.fib (N + 1 + a) : ℝ)) :
    ∀ d : ℕ,
      k * (Int.fib ((N + d : ℕ) + a) : ℝ) ≤ (Int.fib (N + d : ℕ) : ℝ) ∧
        (Int.fib (N + d : ℕ) : ℝ) ≤ K * (Int.fib ((N + d : ℕ) + a) : ℝ)
  | 0 => by simpa using ⟨hk0, hK0⟩
  | 1 => by simpa [Nat.cast_add, ← add_assoc] using ⟨hk1, hK1⟩
  | d + 2 => by
    obtain ⟨ih0_l, ih0_u⟩ := fib_linear_sandwich_int hk0 hk1 hK0 hK1 d
    obtain ⟨ih1_l, ih1_u⟩ := fib_linear_sandwich_int hk0 hk1 hK0 hK1 (d + 1)
    have hrec1 : (Int.fib (N + (d + 2) : ℕ) : ℝ) =
        (Int.fib (N + d : ℕ) : ℝ) + (Int.fib (N + (d + 1) : ℕ) : ℝ) := by
      have h := Int.fib_add_two ((N + d : ℕ) : ℤ)
      have heq : ((N + d : ℕ) : ℤ) + 2 = ((N + (d + 2) : ℕ) : ℤ) := by push_cast; ring
      have heq1 : ((N + d : ℕ) : ℤ) + 1 = ((N + (d + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [heq, heq1] at h
      exact_mod_cast h
    have hrec2 : (Int.fib ((N + (d + 2) : ℕ) + a) : ℝ) =
        (Int.fib ((N + d : ℕ) + a) : ℝ) + (Int.fib ((N + (d + 1) : ℕ) + a) : ℝ) := by
      have h := Int.fib_add_two (((N + d : ℕ) : ℤ) + a)
      have heq : ((N + d : ℕ) : ℤ) + a + 2 = ((N + (d + 2) : ℕ) : ℤ) + a := by push_cast; ring
      have heq1 : ((N + d : ℕ) : ℤ) + a + 1 = ((N + (d + 1) : ℕ) + a) := by push_cast; ring
      rw [heq, heq1] at h
      exact_mod_cast h
    rw [hrec1, hrec2]
    exact ⟨by linarith, by linarith⟩

/-- Fibonacci quotient bracketing for integer shifts: for `N + a ≥ 1` and
all `n ≥ N`, `k_{N, a} ≤ F(n) / F(n + a) ≤ K_{N, a}`. -/
theorem fib_div_fib_mem_Icc_int {N : ℕ} {a : ℤ} (hNa : 1 ≤ (N : ℤ) + a)
    {n : ℕ} (hn : N ≤ n) :
    (Int.fib n : ℝ) / (Int.fib (n + a) : ℝ) ∈ Set.Icc (fibQuotLower N a) (fibQuotUpper N a) := by
  have hp0 : (0 : ℝ) < (Int.fib (N + a) : ℝ) := intFib_pos_of_pos (by omega)
  have hp1 : (0 : ℝ) < (Int.fib (N + 1 + a) : ℝ) := intFib_pos_of_pos (by omega)
  have hk0 : fibQuotLower N a * (Int.fib (N + a) : ℝ) ≤ (Int.fib N : ℝ) :=
    (le_div_iff₀ hp0).mp (min_le_left _ _)
  have hk1 : fibQuotLower N a * (Int.fib (N + 1 + a) : ℝ) ≤ (Int.fib (N + 1) : ℝ) :=
    (le_div_iff₀ hp1).mp (min_le_right _ _)
  have hK0 : (Int.fib N : ℝ) ≤ fibQuotUpper N a * (Int.fib (N + a) : ℝ) :=
    (div_le_iff₀ hp0).mp (le_max_left _ _)
  have hK1 : (Int.fib (N + 1) : ℝ) ≤ fibQuotUpper N a * (Int.fib (N + 1 + a) : ℝ) :=
    (div_le_iff₀ hp1).mp (le_max_right _ _)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨hl, hu⟩ := fib_linear_sandwich_int hk0 hk1 hK0 hK1 d
  have hpn : (0 : ℝ) < (Int.fib ((N + d : ℕ) + a) : ℝ) := intFib_pos_of_pos (by omega)
  exact ⟨(le_div_iff₀ hpn).mpr hl, (div_le_iff₀ hpn).mpr hu⟩

/-- Fibonacci quotient bracketing for natural-number shifts: for `N > 0`, `a : ℕ`,
and all `n ≥ N`, `k_{N, a} ≤ F(n) / F(n + a) ≤ K_{N, a}`. -/
theorem fib_div_fib_mem_Icc {N a : ℕ} (hN : 0 < N) {n : ℕ} (hn : N ≤ n) :
    (Nat.fib n : ℝ) / (Nat.fib (n + a) : ℝ) ∈
      Set.Icc (fibQuotLowerNat N a) (fibQuotUpperNat N a) := by
  have h := fib_div_fib_mem_Icc_int (a := (a : ℤ)) (by omega) hn
  have hN1 : (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) := by push_cast; ring
  have hlow : fibQuotLower N (a : ℤ) = fibQuotLowerNat N a := by
    simp only [fibQuotLower_def, fibQuotLowerNat_def]
    refine congrArg₂ min ?_ ?_
    · have : (N : ℤ) + (a : ℤ) = ((N + a : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.fib_natCast, Int.fib_natCast, Int.cast_natCast, Int.cast_natCast]
    · have : (N : ℤ) + 1 + (a : ℤ) = ((N + 1 + a : ℕ) : ℤ) := by push_cast; ring
      rw [this, hN1, Int.fib_natCast, Int.fib_natCast, Int.cast_natCast, Int.cast_natCast]
  have hup : fibQuotUpper N (a : ℤ) = fibQuotUpperNat N a := by
    simp only [fibQuotUpper_def, fibQuotUpperNat_def]
    refine congrArg₂ max ?_ ?_
    · have : (N : ℤ) + (a : ℤ) = ((N + a : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.fib_natCast, Int.fib_natCast, Int.cast_natCast, Int.cast_natCast]
    · have : (N : ℤ) + 1 + (a : ℤ) = ((N + 1 + a : ℕ) : ℤ) := by push_cast; ring
      rw [this, hN1, Int.fib_natCast, Int.fib_natCast, Int.cast_natCast, Int.cast_natCast]
  rw [hlow, hup] at h
  have hna : (n : ℤ) + (a : ℤ) = ((n + a : ℕ) : ℤ) := by push_cast; ring
  rw [hna, Int.fib_natCast, Int.fib_natCast, Int.cast_natCast, Int.cast_natCast] at h
  exact h

/-- Rational lower sandwich for `F(c - d) / F(c)` when `d < N` and `N ≤ c`. -/
theorem le_fib_sub_div_fib_of_le {N d c : ℕ} (hdN : d < N) (hNc : N ≤ c) {q : ℝ}
    (hq0 : q ≤ (Nat.fib (N - d) : ℝ) / (Nat.fib N : ℝ))
    (hq1 : q ≤ (Nat.fib (N + 1 - d) : ℝ) / (Nat.fib (N + 1) : ℝ)) :
    q ≤ (Nat.fib (c - d) : ℝ) / (Nat.fib c : ℝ) := by
  have h := (fib_div_fib_mem_Icc (N := N - d) (a := d) (by omega)
    (n := c - d) (by omega)).1
  have h1 : N - d + d = N := Nat.sub_add_cancel hdN.le
  have h2 : N - d + 1 + d = N + 1 := by omega
  have h3 : N - d + 1 = N + 1 - d := by omega
  have h4 : c - d + d = c := Nat.sub_add_cancel (by omega)
  rw [fibQuotLowerNat_def, h1, h2, h3, h4] at h
  exact (le_min hq0 hq1).trans h

/-- Rational upper sandwich for `F(c - d) / F(c)` when `d < N` and `N ≤ c`. -/
theorem fib_sub_div_fib_le_of_le {N d c : ℕ} (hdN : d < N) (hNc : N ≤ c) {Q : ℝ}
    (hQ0 : (Nat.fib (N - d) : ℝ) / (Nat.fib N : ℝ) ≤ Q)
    (hQ1 : (Nat.fib (N + 1 - d) : ℝ) / (Nat.fib (N + 1) : ℝ) ≤ Q) :
    (Nat.fib (c - d) : ℝ) / (Nat.fib c : ℝ) ≤ Q := by
  have h := (fib_div_fib_mem_Icc (N := N - d) (a := d) (by omega)
    (n := c - d) (by omega)).2
  have h1 : N - d + d = N := Nat.sub_add_cancel hdN.le
  have h2 : N - d + 1 + d = N + 1 := by omega
  have h3 : N - d + 1 = N + 1 - d := by omega
  have h4 : c - d + d = c := Nat.sub_add_cancel (by omega)
  rw [fibQuotUpperNat_def, h1, h2, h3, h4] at h
  exact h.trans (max_le hQ0 hQ1)

/-! ### Remark 2.1: Specific Fibonacci quotient inequalities -/

/-- For `b ≥ 2`, `F(b + 2) ≤ 3 F(b)`. -/
theorem fib_add_two_le_three_mul_fib {b : ℕ} (hb : 2 ≤ b) :
    Nat.fib (b + 2) ≤ 3 * Nat.fib b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h4 : Nat.fib (k + 2 + 2) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have hle : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_le_fib_succ
  omega

/-- Equality `F(b + 2) = 3 F(b)` for `b ≥ 2` holds if and only if `b = 2`. -/
theorem fib_add_two_eq_three_mul_fib_iff {b : ℕ} (hb : 2 ≤ b) :
    Nat.fib (b + 2) = 3 * Nat.fib b ↔ b = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  cases k with
  | zero => decide
  | succ m =>
    have h2 : Nat.fib (m + 1 + 2) = Nat.fib (m + 1) + Nat.fib (m + 1 + 1) := Nat.fib_add_two
    have h3 : Nat.fib (m + 1 + 3) = Nat.fib (m + 1 + 1) + Nat.fib (m + 1 + 2) := Nat.fib_add_two
    have h4 : Nat.fib (m + 1 + 2 + 2) = Nat.fib (m + 1 + 2) + Nat.fib (m + 1 + 3) :=
      Nat.fib_add_two
    have hpos : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (Nat.succ_pos m)
    omega

/-- For `b ≥ 2`, `3 F(b) < F(b + 3)`. -/
theorem three_mul_fib_lt_fib_add_three {b : ℕ} (hb : 2 ≤ b) :
    3 * Nat.fib b < Nat.fib (b + 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h5 : Nat.fib (k + 2 + 3) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  omega

/-- For `n ≥ 2`, `2 F(n)^2 < F(n + 1)^2` (so `F(n + 1) > √2 F(n)`). -/
theorem two_mul_fib_sq_lt_fib_succ_sq {n : ℕ} (hn : 2 ≤ n) :
    2 * Nat.fib n ^ 2 < Nat.fib (n + 1) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases k with
  | zero => decide
  | succ m =>
    have h4 : Nat.fib (m + 1 + 2 + 1) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    have h3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have h12 : Nat.fib (m + 1 + 2) = Nat.fib (m + 3) := rfl
    have hle1 : Nat.fib (m + 1) ≤ Nat.fib (m + 2) := Nat.fib_le_fib_succ
    have hle2 : Nat.fib (m + 2) ≤ Nat.fib (m + 3) := Nat.fib_le_fib_succ
    have hpos : 0 < Nat.fib (m + 2) := Nat.fib_pos.mpr (by omega)
    rw [h12, h4]
    nlinarith

/-! ### Remark 2.2: Vajda's identity -/

/-- **Vajda's identity** for integer-indexed Fibonacci numbers:
`F(n + i) F(n + j) - F(n) F(n + i + j) = (-1)^n F(i) F(j)` for all `n, i, j : ℤ`. -/
theorem vajda_intFib (n i j : ℤ) :
    (Int.fib (n + i) : ℝ) * (Int.fib (n + j) : ℝ) -
      (Int.fib n : ℝ) * (Int.fib (n + i + j) : ℝ) =
      (-1 : ℝ) ^ n * (Int.fib i : ℝ) * (Int.fib j : ℝ) := by
  simp only [Real.coe_intFib_eq]
  rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero,
    zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero,
    zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero,
    zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
  have h5 : (√5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hmul : φ ^ n * ψ ^ n = (-1 : ℝ) ^ n := by
    rw [← mul_zpow, Real.goldenRatio_mul_goldenConj]
  have hring :
      (φ ^ n * φ ^ i - ψ ^ n * ψ ^ i) / √5 * ((φ ^ n * φ ^ j - ψ ^ n * ψ ^ j) / √5) -
        (φ ^ n - ψ ^ n) / √5 *
          ((φ ^ n * φ ^ i * φ ^ j - ψ ^ n * ψ ^ i * ψ ^ j) / √5) =
        (φ ^ n * ψ ^ n) * ((φ ^ i - ψ ^ i) / √5) * ((φ ^ j - ψ ^ j) / √5) := by
    field_simp [h5]
    ring
  rw [hring, hmul]

/-- **Vajda's identity** for natural-number Fibonacci numbers:
`F(n + i) F(n + j) - F(n) F(n + i + j) = (-1)^n F(i) F(j)` in `ℤ` for all `n, i, j : ℕ`. -/
theorem vajda_fib (n i j : ℕ) :
    (Nat.fib (n + i) : ℤ) * (Nat.fib (n + j) : ℤ) -
      (Nat.fib n : ℤ) * (Nat.fib (n + i + j) : ℤ) =
      (-1 : ℤ) ^ n * (Nat.fib i : ℤ) * (Nat.fib j : ℤ) := by
  have h := vajda_intFib (n : ℤ) (i : ℤ) (j : ℤ)
  have h1 : (n : ℤ) + (i : ℤ) = ((n + i : ℕ) : ℤ) := by push_cast; ring
  have h2 : (n : ℤ) + (j : ℤ) = ((n + j : ℕ) : ℤ) := by push_cast; ring
  have h3 : (n : ℤ) + (i : ℤ) + (j : ℤ) = ((n + i + j : ℕ) : ℤ) := by push_cast; ring
  rw [h3, h1, h2] at h
  simp only [Int.fib_natCast, zpow_natCast] at h
  exact_mod_cast h

/-- Consequence of Vajda's identity (`n = 1, i = a, j = b - 1`):
`F(a + b) = F(a + 1) F(b) + F(a) F(b - 1)` for `b ≥ 1`. -/
theorem fib_add_eq_mul_add_mul (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    Nat.fib (a + b) = Nat.fib (a + 1) * Nat.fib b + Nat.fib a * Nat.fib (b - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  simpa [add_assoc, add_comm, add_left_comm] using Nat.fib_add a k

/-! ### Lemma 2.2: Comparison of `F(c)` with `3 F(a) F(b)` -/

/-- For all `a, b ≥ 1`, `F(a + b) ≤ 3 F(a) F(b)`. -/
theorem fib_add_le_three_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.fib (a + b) ≤ 3 * Nat.fib a * Nat.fib b := by
  rw [fib_add_eq_mul_add_mul a hb, Nat.fib_add_one (by omega)]
  have h1 : Nat.fib (a - 1) ≤ Nat.fib a := Nat.fib_le_fib_succ.trans (by
    rw [Nat.sub_add_cancel ha])
  have h2 : Nat.fib (b - 1) ≤ Nat.fib b := Nat.fib_le_fib_succ.trans (by
    rw [Nat.sub_add_cancel hb])
  nlinarith

/-- For `a, b ≥ 2` with `(a, b) ≠ (2, 2)`, `F(a + b) < 3 F(a) F(b)`. -/
theorem fib_add_lt_three_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hne : ¬ (a = 2 ∧ b = 2)) :
    Nat.fib (a + b) < 3 * Nat.fib a * Nat.fib b := by
  rw [fib_add_eq_mul_add_mul a (by omega), Nat.fib_add_one (by omega)]
  have h1 : Nat.fib (a - 1) ≤ Nat.fib a := Nat.fib_le_fib_succ.trans (by
    rw [Nat.sub_add_cancel (by omega)])
  have h2 : Nat.fib (b - 1) ≤ Nat.fib b := Nat.fib_le_fib_succ.trans (by
    rw [Nat.sub_add_cancel (by omega)])
  have hposA : 0 < Nat.fib a := Nat.fib_pos.mpr (by omega)
  have hposB : 0 < Nat.fib b := Nat.fib_pos.mpr (by omega)
  rcases eq_or_lt_of_le ha with rfl | ha3
  · have hb3 : 3 ≤ b := by omega
    have h2lt : Nat.fib (b - 1) < Nat.fib b := by
      have := Nat.fib_lt_fib_succ (n := b - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    nlinarith
  · have h1lt : Nat.fib (a - 1) < Nat.fib a := by
      have := Nat.fib_lt_fib_succ (n := a - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    nlinarith

/-- For all `a, b ≥ 2`, `3 F(a) F(b) < F(a + b + 1)`. -/
theorem three_mul_lt_fib_add_add_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    3 * Nat.fib a * Nat.fib b < Nat.fib (a + b + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [Nat.fib_add (k + 2) (m + 2)]
  have h1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have h1s : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h2s : Nat.fib (m + 2 + 1) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have hk0 : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_le_fib_succ
  have hm0 : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_le_fib_succ
  have hpos1 : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  have hpos2 : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
  have hmul : 0 < Nat.fib (k + 1) * Nat.fib (m + 1) := Nat.mul_pos hpos1 hpos2
  rw [h1s, h2s]
  nlinarith

/-- For `a, b ≥ 2` and `c : ℕ`, `F(c) ≤ 3 F(a) F(b) ↔ c ≤ a + b`. -/
theorem fib_le_three_mul_iff {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Nat.fib c ≤ 3 * Nat.fib a * Nat.fib b ↔ c ≤ a + b := by
  constructor
  · intro h
    by_contra hlt
    have hc1 : a + b + 1 ≤ c := by omega
    have h1 := three_mul_lt_fib_add_add_one ha hb
    have h2 : Nat.fib (a + b + 1) ≤ Nat.fib c := Nat.fib_mono hc1
    omega
  · intro h
    exact (Nat.fib_mono h).trans (fib_add_le_three_mul (by omega) (by omega))

/-- For `a, b ≥ 2` and `c : ℕ`, `3 F(a) F(b) < F(c) ↔ a + b + 1 ≤ c`. -/
theorem three_mul_lt_fib_iff {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    3 * Nat.fib a * Nat.fib b < Nat.fib c ↔ a + b + 1 ≤ c := by
  rw [← not_le, fib_le_three_mul_iff ha hb]
  omega

/-- For `a, b, c ≥ 2`, `F(c) = 3 F(a) F(b) ↔ a = 2 ∧ b = 2 ∧ c = 4`. -/
theorem fib_eq_three_mul_iff {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    Nat.fib c = 3 * Nat.fib a * Nat.fib b ↔ a = 2 ∧ b = 2 ∧ c = 4 := by
  constructor
  · intro heq
    have hle : c ≤ a + b := (fib_le_three_mul_iff ha hb).mp heq.le
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hlt2 : Nat.fib c < Nat.fib (a + b) :=
        (fib_lt_fib_iff_of_two_le hc (by omega)).mpr hlt
      have hle2 : Nat.fib (a + b) ≤ 3 * Nat.fib a * Nat.fib b :=
        fib_add_le_three_mul (by omega) (by omega)
      omega
    · by_cases hab : a = 2 ∧ b = 2
      · obtain ⟨rfl, rfl⟩ := hab
        exact ⟨rfl, rfl, rfl⟩
      · have hlt2 := fib_add_lt_three_mul ha hb hab
        omega
  · rintro ⟨rfl, rfl, rfl⟩
    decide

end Papers.arxiv_2405_08509
