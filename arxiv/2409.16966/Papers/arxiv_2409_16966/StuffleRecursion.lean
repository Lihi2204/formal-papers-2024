module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Brindle, "Combinatorial
   interpretation of the Schlesinger–Zudilin stuffle product", arXiv:2409.16966,
   https://arxiv.org/abs/2409.16966, DOI: https://doi.org/10.1016/j.jcta.2025.106103. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_16966/README.md.
-/

public import PaperLib.NumberTheory.SchlesingerZudilin.Algebra
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel

/-!
# Stuffle Product Recursions for Schlesinger–Zudilin Words

This module establishes the right-letter characterization, the right-block $u_j u_0^n$ algebraic
recursion, and the word-multiplicity recursions for the Schlesinger–Zudilin stuffle product on
$\mathbb{Q}\langle \mathcal{U} \rangle$ and on admissible words $\mathcal{U}^{\ast,\circ}$,
together with the integer-indexed binomial sum reductions used in the combinatorial proof of the
marked-partition interpretation.

## Main declarations

- `Papers.arxiv_2409_16966.kroneckerDelta`, `Papers.arxiv_2409_16966.stuffleRecTriples`,
  `Papers.arxiv_2409_16966.intBinom`:
  Kronecker delta on decidable propositions, the finite triple index set
  $\{(k, j, \varepsilon) \mid 0 \le k \le j \le n,\; 0 \le \varepsilon \le \min(1, n - j)\}$, and
  integer-indexed binomial coefficients $\binom{n}{r}$ vanishing for $r < 0$.
- `Papers.arxiv_2409_16966.stuffle_mul_szLetter`,
  `Papers.arxiv_2409_16966.stuffle_mul_szLetter_alg`:
  right-letter stuffle recursion on words and on `SZWordAlgebra`.
- `Papers.arxiv_2409_16966.stuffle_szSnoc`:
  right-block stuffle recursion expanding $(w_1' u_{j_1} u_0^{n_1}) \ast (w_2' u_{j_2} u_0^{n_2})$
  into three binomial-weighted sums (proved for all $j_1, j_2 \in \mathbb{N}$).
- `Papers.arxiv_2409_16966.stuffleMult_empty_left`,
  `Papers.arxiv_2409_16966.stuffleMult_empty_right`,
  `Papers.arxiv_2409_16966.stuffleMult_empty_target`,
  `Papers.arxiv_2409_16966.stuffleMult_szSnoc`,
  `Papers.arxiv_2409_16966.stuffleMult_admissible_ne_one`:
  boundary evaluations and right-block recursion for stuffle multiplicities $m_{w_1, w_2; w}$.
- `Papers.arxiv_2409_16966.sum_Iic_choose_mul_kroneckerDelta_eq_intBinom`,
  `Papers.arxiv_2409_16966.stuffleMult_szSnoc_eq_intBinom_sum`,
  `Papers.arxiv_2409_16966.stuffleMult_szSnoc_collapsed`,
  `Papers.arxiv_2409_16966.stuffleMult_admissible_ne_one_eq_intBinom_sum`:
  elimination of the summation variable $k$ via Kronecker delta factors, matching the three
  horizontal-block case sums in the marked-partition main theorem proof without natural-number
  truncated-subtraction artifacts.

## Source correspondence

Corresponds to `Brindle_Rev2_Paper.tex` (`arXiv:2409.16966v2`,
Section 2 `\label{sec:stuffleprepare}` and binomial reductions in Section 3 `\label{sec:MPproof}`):
- Proposition 2.1: `stuffle_mul_szLetter`, `stuffle_mul_szLetter_alg`
- Lemma 2.2: `stuffle_szSnoc` (generalized to all $j_1, j_2 \in \mathbb{N}$)
- Proposition 2.3:
  - (i) `stuffleMult_empty_left`
  - (ii) `stuffleMult_empty_right`
  - (iii) `stuffleMult_empty_target`
  - (iv) `stuffleMult_szSnoc`, `stuffleMult_admissible_ne_one`
- Section 3 (`\eqref{eq:MPproof1}`, `\eqref{eq:MPproof2}`, `\eqref{eq:MPproof3}`):
  `stuffleMult_szSnoc_eq_intBinom_sum`, `stuffleMult_szSnoc_collapsed`,
  `stuffleMult_admissible_ne_one_eq_intBinom_sum`

## Formalization Notes

None in Section 2; all statements in Section 2 hold as stated.
-/

@[expose] public section

namespace Papers.arxiv_2409_16966

open SchlesingerZudilin

/-! ### Section 1: Kronecker Delta, Integer-Indexed Binomials, and Recursion Index Triples -/

section IndexInfrastructure

/-- Kronecker delta returning `1` when proposition `P` holds and `0` otherwise. -/
def kroneckerDelta (P : Prop) [Decidable P] : ℕ :=
  if P then 1 else 0

lemma kroneckerDelta_def (P : Prop) [Decidable P] :
    kroneckerDelta P = if P then 1 else 0 := rfl

lemma kroneckerDelta_eq_ite (P : Prop) [Decidable P] :
    kroneckerDelta P = if P then 1 else 0 := rfl

@[simp, grind =]
lemma kroneckerDelta_true : kroneckerDelta True = 1 := rfl

@[simp, grind =]
lemma kroneckerDelta_false : kroneckerDelta False = 0 := rfl

lemma kroneckerDelta_of_true {P : Prop} [Decidable P] (h : P) :
    kroneckerDelta P = 1 := by
  rw [kroneckerDelta_def, ite_eq_left h]

lemma kroneckerDelta_of_false {P : Prop} [Decidable P] (h : ¬ P) :
    kroneckerDelta P = 0 := by
  rw [kroneckerDelta_def, ite_eq_right h]

lemma kroneckerDelta_eq_comm {α : Type*} (a b : α) [Decidable (a = b)] [Decidable (b = a)] :
    kroneckerDelta (a = b) = kroneckerDelta (b = a) := by
  by_cases h : a = b
  · rw [kroneckerDelta_of_true h, kroneckerDelta_of_true h.symm]
  · rw [kroneckerDelta_of_false h, kroneckerDelta_of_false (Ne.symm h)]

/-- Finite index set $\{(k, j, \varepsilon) \mid 0 \le k \le j \le n,\;
0 \le \varepsilon \le \min(1, n - j)\}$ governing the right-block stuffle recursion. -/
def stuffleRecTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Iic n).biUnion fun j ↦
    (Finset.Iic j).biUnion fun k ↦
      (Finset.Iic (min 1 (n - j))).image fun ε ↦ (k, j, ε)

lemma stuffleRecTriples_def (n : ℕ) :
    stuffleRecTriples n =
      (Finset.Iic n).biUnion fun j ↦
        (Finset.Iic j).biUnion fun k ↦
          (Finset.Iic (min 1 (n - j))).image fun ε ↦ (k, j, ε) := rfl

@[simp, grind =]
lemma mem_stuffleRecTriples_iff {n : ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ stuffleRecTriples n ↔ x.1 ≤ x.2.1 ∧ x.2.1 ≤ n ∧ x.2.2 ≤ min 1 (n - x.2.1) := by
  rcases x with ⟨k, j, ε⟩
  simp only [stuffleRecTriples_def, Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_image]
  constructor
  · rintro ⟨j', hj', k', hk', ε', hε', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
    rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
    exact ⟨hk', hj', hε'⟩
  · rintro ⟨hk, hj, hε⟩
    exact ⟨j, hj, k, hk, ε, hε, rfl⟩

/-- Every triple `(k, j, ε) ∈ stuffleRecTriples n` satisfies `j + ε ≤ n`, ensuring that
`n - j - ε` never incurs natural-number subtraction truncation. -/
lemma add_le_of_mem_stuffleRecTriples {n : ℕ} {x : ℕ × ℕ × ℕ}
    (hx : x ∈ stuffleRecTriples n) : x.2.1 + x.2.2 ≤ n := by
  rw [mem_stuffleRecTriples_iff] at hx
  omega

@[simp]
lemma stuffleRecTriples_zero : stuffleRecTriples 0 = {(0, 0, 0)} := by
  ext ⟨k, j, ε⟩
  simp only [mem_stuffleRecTriples_iff, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Iterated-sum expansion over `stuffleRecTriples n`. -/
lemma sum_stuffleRecTriples {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ × ℕ × ℕ → M) :
    ∑ x ∈ stuffleRecTriples n, f x =
      ∑ j ∈ Finset.Iic n, ∑ k ∈ Finset.Iic j,
        ∑ ε ∈ Finset.Iic (min 1 (n - j)), f (k, j, ε) := by
  rw [stuffleRecTriples_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact Finset.sum_image fun _ _ _ _ h ↦ congrArg (fun p ↦ p.2.2) h
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases hx₂ with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, _, _, rfl⟩
    rcases hx₂ with ⟨_, _, _, _, heq⟩
    exact hne (congrArg (fun p ↦ p.2.1) heq).symm

/-- Binomial coefficient $\binom{n}{r}$ extended to integer lower index $r \in \mathbb{Z}$,
returning `0` whenever $r < 0$ (as well as when $r > n$). -/
def intBinom (n : ℕ) (r : ℤ) : ℕ :=
  if 0 ≤ r then Nat.choose n r.toNat else 0

lemma intBinom_def (n : ℕ) (r : ℤ) :
    intBinom n r = if 0 ≤ r then Nat.choose n r.toNat else 0 := rfl

@[simp, grind =]
lemma intBinom_natCast (n k : ℕ) : intBinom n (k : ℤ) = Nat.choose n k := by
  simp [intBinom_def]

@[simp, grind =]
lemma intBinom_of_neg {n : ℕ} {r : ℤ} (hr : r < 0) : intBinom n r = 0 := by
  rw [intBinom_def, ite_eq_right (not_le.mpr hr)]

lemma intBinom_of_gt {n : ℕ} {r : ℤ} (hr : (n : ℤ) < r) : intBinom n r = 0 := by
  rw [intBinom_def]
  split_ifs with h0
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

/-- Explicit natural-number conditional form of the product
$\binom{n_3}{n_1} \binom{n_1}{j - (n_3 - n_1)}$ over $\mathbb{Z}$. -/
lemma choose_mul_intBinom_sub_eq_ite (n₁ n₃ j : ℕ) :
    Nat.choose n₃ n₁ * intBinom n₁ ((j : ℤ) - ((n₃ : ℤ) - (n₁ : ℤ))) =
      if n₁ ≤ n₃ ∧ n₃ ≤ n₁ + j then
        Nat.choose n₃ n₁ * Nat.choose n₁ (j + n₁ - n₃)
      else 0 := by
  by_cases h₁ : n₁ ≤ n₃
  · by_cases h₂ : n₃ ≤ n₁ + j
    · have hz : (j : ℤ) - ((n₃ : ℤ) - (n₁ : ℤ)) = ((j + n₁ - n₃ : ℕ) : ℤ) := by omega
      rw [hz, intBinom_natCast, ite_eq_left ⟨h₁, h₂⟩]
    · have hneg : (j : ℤ) - ((n₃ : ℤ) - (n₁ : ℤ)) < 0 := by omega
      rw [intBinom_of_neg hneg, mul_zero, ite_eq_right (by omega)]
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp h₁), zero_mul, ite_eq_right (by omega)]

end IndexInfrastructure

/-! ### Section 2: Right-Letter Stuffle Characterization -/

section ReverseStuffle

/-- Right-letter characterization of the Schlesinger–Zudilin stuffle product on words:
$(w_1 u_{j_1}) \ast (w_2 u_{j_2}) = (w_1 \ast w_2 u_{j_2}) u_{j_1} +
(w_1 u_{j_1} \ast w_2) u_{j_2} + (w_1 \ast w_2) u_{j_1 + j_2}$. -/
theorem stuffle_mul_szLetter (w₁ w₂ : SZWord) (j₁ j₂ : ℕ) :
    szStuffle (MonoidAlgebra.single (w₁ * szLetter j₁) 1)
        (MonoidAlgebra.single (w₂ * szLetter j₂) 1) =
      szStuffle (MonoidAlgebra.single w₁ 1) (MonoidAlgebra.single (w₂ * szLetter j₂) 1) *
          szLetterAlg j₁ +
        szStuffle (MonoidAlgebra.single (w₁ * szLetter j₁) 1) (MonoidAlgebra.single w₂ 1) *
          szLetterAlg j₂ +
        szStuffle (MonoidAlgebra.single w₁ 1) (MonoidAlgebra.single w₂ 1) *
          szLetterAlg (j₁ + j₂) :=
  szStuffle_mul_letter_single j₁ j₂ w₁ w₂

/-- Bilinear right-letter characterization of the Schlesinger–Zudilin stuffle product on
`SZWordAlgebra`. -/
theorem stuffle_mul_szLetter_alg (f g : SZWordAlgebra) (j₁ j₂ : ℕ) :
    szStuffle (f * szLetterAlg j₁) (g * szLetterAlg j₂) =
      szStuffle f (g * szLetterAlg j₂) * szLetterAlg j₁ +
        szStuffle (f * szLetterAlg j₁) g * szLetterAlg j₂ +
        szStuffle f g * szLetterAlg (j₁ + j₂) :=
  szStuffle_mul_letter j₁ j₂ f g

end ReverseStuffle

/-! ### Section 3: Right-Block Recursion for the Stuffle Product -/

section RightBlockRecursion

private lemma iic_eq_range (n : ℕ) : Finset.Iic n = Finset.range (n + 1) := by
  ext x; simp [Nat.lt_succ_iff]

private lemma sum_range_reflect_local {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), f (n - i) = ∑ i ∈ Finset.range (n + 1), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero]
    simp_rw [Nat.succ_sub_succ_eq_sub]
    rw [ih, Finset.sum_range_succ (f := f) (n := n + 1)]

/-- Collapsing the inner $(i, \varepsilon)$-sum via Pascal's identity:
$\sum_{i=0}^m \sum_{\varepsilon=0}^{\min(1, m - i)} \binom{a}{i} g(m - i - \varepsilon)
= \sum_{r=0}^m \binom{a + 1}{m - r} g(r)$. -/
private lemma sum_Iic_choose_eps {M : Type*} [AddCommMonoid M] (a m : ℕ) (g : ℕ → M) :
    (∑ i ∈ Finset.Iic m, ∑ ε ∈ Finset.Iic (min 1 (m - i)),
        Nat.choose a i • g (m - i - ε)) =
      ∑ r ∈ Finset.Iic m, Nat.choose (a + 1) (m - r) • g r := by
  cases m with
  | zero =>
    simp
  | succ m =>
    rw [iic_eq_range (m + 1), ← sum_range_reflect_local]
    have hlhs :
        (∑ s ∈ Finset.range (m + 1 + 1),
          ∑ ε ∈ Finset.Iic (min 1 (m + 1 - (m + 1 - s))),
            Nat.choose a (m + 1 - s) • g (m + 1 - (m + 1 - s) - ε)) =
        (∑ s ∈ Finset.range (m + 1 + 1),
          ∑ ε ∈ Finset.Iic (min 1 s), Nat.choose a (m + 1 - s) • g (s - ε)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le : s ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [Nat.sub_sub_self hs_le]
    rw [hlhs, Finset.sum_range_succ']
    have hmin0 : ∑ ε ∈ Finset.Iic (min 1 0), Nat.choose a (m + 1 - 0) • g (0 - ε) =
        Nat.choose a (m + 1) • g 0 := by
      simp
    have hinner :
        (∑ r ∈ Finset.range (m + 1),
          ∑ ε ∈ Finset.Iic (min 1 (r + 1)),
            Nat.choose a (m + 1 - (r + 1)) • g (r + 1 - ε)) =
        (∑ r ∈ Finset.range (m + 1), Nat.choose a (m - r) • g (r + 1)) +
          (∑ r ∈ Finset.range (m + 1), Nat.choose a (m - r) • g r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hm1 : min 1 (r + 1) = 1 := Nat.min_eq_left (Nat.succ_pos r)
      rw [hm1, iic_eq_range 1, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.succ_sub_succ_eq_sub, add_comm]
    rw [hmin0, hinner, Finset.sum_range_succ (fun r ↦ Nat.choose a (m - r) • g (r + 1)) m,
      Finset.sum_range_succ' (fun r ↦ Nat.choose a (m - r) • g r) m, Nat.sub_self, Nat.sub_zero,
      Nat.choose_zero_right, one_smul]
    conv_rhs =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero,
        Nat.choose_zero_right, one_smul]
    have hmid :
        (∑ r ∈ Finset.range m, Nat.choose a (m - r) • g (r + 1)) +
          (∑ r ∈ Finset.range m, Nat.choose a (m - (r + 1)) • g (r + 1)) =
        ∑ r ∈ Finset.range m, Nat.choose (a + 1) (m + 1 - (r + 1)) • g (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt : r < m := Finset.mem_range.mp hr
      have hsub : m - r = (m - (r + 1)) + 1 := by omega
      rw [← add_smul, Nat.succ_sub_succ_eq_sub, hsub, add_comm (Nat.choose a _),
        ← Nat.choose_succ_succ]
    have h0 : Nat.choose a (m + 1) • g 0 + Nat.choose a m • g 0 =
        Nat.choose (a + 1) (m + 1) • g 0 := by
      rw [← add_smul, add_comm (Nat.choose a (m + 1)), ← Nat.choose_succ_succ]
    calc
      ((∑ r ∈ Finset.range m, Nat.choose a (m - r) • g (r + 1)) + g (m + 1) +
          ((∑ r ∈ Finset.range m, Nat.choose a (m - (r + 1)) • g (r + 1)) +
            Nat.choose a m • g 0)) + Nat.choose a (m + 1) • g 0
        = ((∑ r ∈ Finset.range m, Nat.choose a (m - r) • g (r + 1)) +
            (∑ r ∈ Finset.range m, Nat.choose a (m - (r + 1)) • g (r + 1))) +
            (Nat.choose a (m + 1) • g 0 + Nat.choose a m • g 0) + g (m + 1) := by abel
      _ = (∑ r ∈ Finset.range m, Nat.choose (a + 1) (m + 1 - (r + 1)) • g (r + 1)) +
            Nat.choose (a + 1) (m + 1) • g 0 + g (m + 1) := by rw [hmid, h0]

/-- Reindexing `stuffleRecTriples n` into a $(r, k)$-double sum where $r = n - j - \varepsilon$. -/
private lemma stuffleRecTriples_sum_eq_double_sum {M : Type*} [AddCommMonoid M] (a n : ℕ)
    (F : ℕ → ℕ → M) :
    (∑ x ∈ stuffleRecTriples n,
        (Nat.choose (a + x.1) a * Nat.choose a (x.2.1 - x.1)) • F (n - x.2.1 - x.2.2) x.1) =
      ∑ r ∈ Finset.Iic n, ∑ k ∈ Finset.Iic (n - r),
        (Nat.choose (a + k) a * Nat.choose (a + 1) (n - r - k)) • F r k := by
  rw [sum_stuffleRecTriples]
  have hswap_jk :
      (∑ j ∈ Finset.Iic n, ∑ k ∈ Finset.Iic j,
        ∑ ε ∈ Finset.Iic (min 1 (n - j)),
          (Nat.choose (a + k) a * Nat.choose a (j - k)) • F (n - j - ε) k) =
      ∑ k ∈ Finset.Iic n, ∑ i ∈ Finset.Iic (n - k),
        ∑ ε ∈ Finset.Iic (min 1 (n - k - i)),
          Nat.choose (a + k) a • (Nat.choose a i • F (n - k - i - ε) k) := by
    have h1 :
        (∑ j ∈ Finset.Iic n, ∑ k ∈ Finset.Iic j,
          ∑ ε ∈ Finset.Iic (min 1 (n - j)),
            (Nat.choose (a + k) a * Nat.choose a (j - k)) • F (n - j - ε) k) =
        ∑ j ∈ Finset.Iic n, ∑ k ∈ Finset.Iic n,
          if k ≤ j then
            ∑ ε ∈ Finset.Iic (min 1 (n - j)),
              (Nat.choose (a + k) a * Nat.choose a (j - k)) • F (n - j - ε) k
          else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hflt : Finset.Iic j = (Finset.Iic n).filter (fun k ↦ k ≤ j) := by
        ext k; simp only [Finset.mem_Iic, Finset.mem_filter]
        have hj' := Finset.mem_Iic.mp hj; omega
      rw [hflt, Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Finset.mem_Iic.mp hk
    rw [iic_eq_range n, iic_eq_range (n - k)]
    have hsplit : n + 1 = k + (n - k + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hbot : (∑ j ∈ Finset.range k,
        if k ≤ j then
          ∑ ε ∈ Finset.Iic (min 1 (n - j)),
            (Nat.choose (a + k) a * Nat.choose a (j - k)) • F (n - j - ε) k
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      exact ite_eq_right (not_le.mpr hj_lt)
    rw [hbot, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left (Nat.le_add_right k i), Nat.add_sub_cancel_left]
    have hsub : n - (k + i) = n - k - i := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [mul_smul]
  rw [hswap_jk]
  have hcollapse :
      (∑ k ∈ Finset.Iic n, ∑ i ∈ Finset.Iic (n - k),
        ∑ ε ∈ Finset.Iic (min 1 (n - k - i)),
          Nat.choose (a + k) a • (Nat.choose a i • F (n - k - i - ε) k)) =
      ∑ k ∈ Finset.Iic n, ∑ r ∈ Finset.Iic (n - k),
        (Nat.choose (a + k) a * Nat.choose (a + 1) (n - k - r)) • F r k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← Finset.smul_sum (r := Nat.choose (a + k) a)]
    rw [sum_Iic_choose_eps a (n - k) (fun r ↦ F r k), Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ (mul_smul _ _ _).symm
  rw [hcollapse]
  have hswap_kr :
      (∑ k ∈ Finset.Iic n, ∑ r ∈ Finset.Iic (n - k),
        (Nat.choose (a + k) a * Nat.choose (a + 1) (n - k - r)) • F r k) =
      ∑ k ∈ Finset.Iic n, ∑ r ∈ Finset.Iic n,
        if k + r ≤ n then
          (Nat.choose (a + k) a * Nat.choose (a + 1) (n - k - r)) • F r k
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Finset.mem_Iic.mp hk
    have hflt : Finset.Iic (n - k) = (Finset.Iic n).filter (fun r ↦ k + r ≤ n) := by
      ext r; simp only [Finset.mem_Iic, Finset.mem_filter]; omega
    rw [hflt, Finset.sum_filter]
  rw [hswap_kr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ n := Finset.mem_Iic.mp hr
  have hflt : Finset.Iic (n - r) = (Finset.Iic n).filter (fun k ↦ k + r ≤ n) := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_filter]; omega
  rw [hflt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : n - k - r = n - r - k := by omega
  rw [hsub]

/-- Core Pascal-step identity governing all three sums in the inductive step of the right-block
stuffle recursion. -/
private lemma choose_sum_step {M : Type*} [AddCommMonoid M] (a b N : ℕ) (Y : ℕ → M) :
    (∑ k ∈ Finset.Iic (N + 1), (Nat.choose (a + k) a * Nat.choose b (N + 1 - k)) • Y k) +
      (∑ k ∈ Finset.Iic N, (Nat.choose (a + 1 + k) (a + 1) * Nat.choose (b + 1) (N - k)) •
        Y (k + 1)) +
      (∑ k ∈ Finset.Iic N, (Nat.choose (a + k) a * Nat.choose b (N - k)) • Y k) =
    ∑ k ∈ Finset.Iic (N + 1),
      (Nat.choose (a + 1 + k) (a + 1) * Nat.choose (b + 1) (N + 1 - k)) • Y k := by
  simp only [iic_eq_range]
  rw [Finset.sum_range_succ (fun k ↦ (Nat.choose (a + k) a * Nat.choose b (N + 1 - k)) • Y k)
      (N + 1),
    Finset.sum_range_succ' (fun k ↦ (Nat.choose (a + k) a * Nat.choose b (N + 1 - k)) • Y k) N,
    Finset.sum_range_succ (fun k ↦ (Nat.choose (a + 1 + k) (a + 1) * Nat.choose (b + 1) (N - k)) •
      Y (k + 1)) N,
    Finset.sum_range_succ' (fun k ↦ (Nat.choose (a + k) a * Nat.choose b (N - k)) • Y k) N,
    Finset.sum_range_succ (fun k ↦ (Nat.choose (a + 1 + k) (a + 1) *
      Nat.choose (b + 1) (N + 1 - k)) • Y k) (N + 1),
    Finset.sum_range_succ' (fun k ↦ (Nat.choose (a + 1 + k) (a + 1) *
      Nat.choose (b + 1) (N + 1 - k)) • Y k) N]
  simp only [add_zero, Nat.sub_zero, Nat.sub_self, Nat.choose_self, Nat.choose_zero_right,
    one_mul, mul_one, Nat.succ_sub_succ_eq_sub]
  have h0 : Nat.choose b (N + 1) • Y 0 + Nat.choose b N • Y 0 =
      Nat.choose (b + 1) (N + 1) • Y 0 := by
    rw [← add_smul, add_comm (Nat.choose b (N + 1)), ← Nat.choose_succ_succ]
  have htop : Nat.choose (a + (N + 1)) a • Y (N + 1) +
      Nat.choose (a + 1 + N) (a + 1) • Y (N + 1) =
      Nat.choose (a + 1 + (N + 1)) (a + 1) • Y (N + 1) := by
    have ha : a + (N + 1) = a + 1 + N := by omega
    have ha' : a + 1 + (N + 1) = (a + 1 + N) + 1 := by omega
    rw [← add_smul, ha, ha', ← Nat.choose_succ_succ]
  have hmid :
      (∑ i ∈ Finset.range N, (Nat.choose (a + (i + 1)) a * Nat.choose b (N - i)) • Y (i + 1)) +
        (∑ i ∈ Finset.range N, (Nat.choose (a + (i + 1)) a * Nat.choose b (N - (i + 1))) •
          Y (i + 1)) +
        (∑ i ∈ Finset.range N, (Nat.choose (a + 1 + i) (a + 1) * Nat.choose (b + 1) (N - i)) •
          Y (i + 1)) =
      ∑ i ∈ Finset.range N, (Nat.choose (a + 1 + (i + 1)) (a + 1) * Nat.choose (b + 1) (N - i)) •
        Y (i + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < N := Finset.mem_range.mp hi
    have hsub : N - i = (N - (i + 1)) + 1 := by omega
    have ha : a + (i + 1) = a + 1 + i := by omega
    have ha' : a + 1 + (i + 1) = (a + 1 + i) + 1 := by omega
    have hch₁ : Nat.choose b (N - i) + Nat.choose b (N - (i + 1)) =
        Nat.choose (b + 1) (N - i) := by
      rw [hsub, add_comm, ← Nat.choose_succ_succ]
    have hch₂ : Nat.choose (a + 1 + i) a + Nat.choose (a + 1 + i) (a + 1) =
        Nat.choose (a + 1 + i + 1) (a + 1) := by
      rw [← Nat.choose_succ_succ]
    rw [← add_smul, ← add_smul]
    congr 1
    rw [← mul_add, hch₁, ha, ha', ← add_mul, hch₂]
  calc
    (∑ i ∈ Finset.range N, (Nat.choose (a + (i + 1)) a * Nat.choose b (N - i)) • Y (i + 1)) +
        Nat.choose b (N + 1) • Y 0 + Nat.choose (a + (N + 1)) a • Y (N + 1) +
        ((∑ i ∈ Finset.range N, (Nat.choose (a + 1 + i) (a + 1) * Nat.choose (b + 1) (N - i)) •
          Y (i + 1)) + Nat.choose (a + 1 + N) (a + 1) • Y (N + 1)) +
        ((∑ i ∈ Finset.range N, (Nat.choose (a + (i + 1)) a * Nat.choose b (N - (i + 1))) •
          Y (i + 1)) + Nat.choose b N • Y 0)
      = ((∑ i ∈ Finset.range N, (Nat.choose (a + (i + 1)) a * Nat.choose b (N - i)) • Y (i + 1)) +
          (∑ i ∈ Finset.range N, (Nat.choose (a + (i + 1)) a * Nat.choose b (N - (i + 1))) •
            Y (i + 1)) +
          (∑ i ∈ Finset.range N, (Nat.choose (a + 1 + i) (a + 1) * Nat.choose (b + 1) (N - i)) •
            Y (i + 1))) +
          (Nat.choose b (N + 1) • Y 0 + Nat.choose b N • Y 0) +
          (Nat.choose (a + (N + 1)) a • Y (N + 1) +
            Nat.choose (a + 1 + N) (a + 1) • Y (N + 1)) := by abel
    _ = (∑ i ∈ Finset.range N, (Nat.choose (a + 1 + (i + 1)) (a + 1) *
          Nat.choose (b + 1) (N - i)) • Y (i + 1)) +
          Nat.choose (b + 1) (N + 1) • Y 0 +
          Nat.choose (a + 1 + (N + 1)) (a + 1) • Y (N + 1) := by rw [hmid, h0, htop]

/-- Inductive step for `stuffleRecTriples` sums under right multiplication by $u_0$. -/
private lemma stuffleRecTriples_step (m₁ m₂ : ℕ) (G : ℕ → SZWordAlgebra) :
    ((∑ x ∈ stuffleRecTriples (m₂ + 1),
        (Nat.choose (m₁ + x.1) m₁ * Nat.choose m₁ (x.2.1 - x.1)) •
          (G (m₂ + 1 - x.2.1 - x.2.2) * szLetterAlg 0 ^ (m₁ + x.1))) +
      (∑ x ∈ stuffleRecTriples m₂,
        (Nat.choose (m₁ + 1 + x.1) (m₁ + 1) * Nat.choose (m₁ + 1) (x.2.1 - x.1)) •
          (G (m₂ - x.2.1 - x.2.2) * szLetterAlg 0 ^ (m₁ + 1 + x.1))) +
      (∑ x ∈ stuffleRecTriples m₂,
        (Nat.choose (m₁ + x.1) m₁ * Nat.choose m₁ (x.2.1 - x.1)) •
          (G (m₂ - x.2.1 - x.2.2) * szLetterAlg 0 ^ (m₁ + x.1)))) * szLetterAlg 0 =
    ∑ x ∈ stuffleRecTriples (m₂ + 1),
      (Nat.choose (m₁ + 1 + x.1) (m₁ + 1) * Nat.choose (m₁ + 1) (x.2.1 - x.1)) •
        (G (m₂ + 1 - x.2.1 - x.2.2) * szLetterAlg 0 ^ (m₁ + 1 + x.1)) := by
  rw [stuffleRecTriples_sum_eq_double_sum m₁ (m₂ + 1)
      (fun r k ↦ G r * szLetterAlg 0 ^ (m₁ + k)),
    stuffleRecTriples_sum_eq_double_sum (m₁ + 1) m₂
      (fun r k ↦ G r * szLetterAlg 0 ^ (m₁ + 1 + k)),
    stuffleRecTriples_sum_eq_double_sum m₁ m₂
      (fun r k ↦ G r * szLetterAlg 0 ^ (m₁ + k)),
    stuffleRecTriples_sum_eq_double_sum (m₁ + 1) (m₂ + 1)
      (fun r k ↦ G r * szLetterAlg 0 ^ (m₁ + 1 + k))]
  simp only [add_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc, ← pow_succ]
  simp only [iic_eq_range (m₂ + 1), iic_eq_range m₂]
  rw [Finset.sum_range_succ (fun r ↦ ∑ k ∈ Finset.Iic (m₂ + 1 - r),
      (Nat.choose (m₁ + k) m₁ * Nat.choose (m₁ + 1) (m₂ + 1 - r - k)) •
        (G r * szLetterAlg 0 ^ (m₁ + k + 1))) (m₂ + 1),
    Finset.sum_range_succ (fun r ↦ ∑ k ∈ Finset.Iic (m₂ + 1 - r),
      (Nat.choose (m₁ + 1 + k) (m₁ + 1) * Nat.choose (m₁ + 2) (m₂ + 1 - r - k)) •
        (G r * szLetterAlg 0 ^ (m₁ + 1 + k))) (m₂ + 1)]
  have htop :
      (∑ k ∈ Finset.Iic (m₂ + 1 - (m₂ + 1)),
        (Nat.choose (m₁ + k) m₁ * Nat.choose (m₁ + 1) (m₂ + 1 - (m₂ + 1) - k)) •
          (G (m₂ + 1) * szLetterAlg 0 ^ (m₁ + k + 1))) =
      ∑ k ∈ Finset.Iic (m₂ + 1 - (m₂ + 1)),
        (Nat.choose (m₁ + 1 + k) (m₁ + 1) * Nat.choose (m₁ + 2) (m₂ + 1 - (m₂ + 1) - k)) •
          (G (m₂ + 1) * szLetterAlg 0 ^ (m₁ + 1 + k)) := by
    simp
  have hrest :
      (∑ r ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.Iic (m₂ + 1 - r),
        (Nat.choose (m₁ + k) m₁ * Nat.choose (m₁ + 1) (m₂ + 1 - r - k)) •
          (G r * szLetterAlg 0 ^ (m₁ + k + 1))) +
      (∑ r ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.Iic (m₂ - r),
        (Nat.choose (m₁ + 1 + k) (m₁ + 1) * Nat.choose (m₁ + 2) (m₂ - r - k)) •
          (G r * szLetterAlg 0 ^ (m₁ + 1 + k + 1))) +
      (∑ r ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.Iic (m₂ - r),
        (Nat.choose (m₁ + k) m₁ * Nat.choose (m₁ + 1) (m₂ - r - k)) •
          (G r * szLetterAlg 0 ^ (m₁ + k + 1))) =
      ∑ r ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.Iic (m₂ + 1 - r),
        (Nat.choose (m₁ + 1 + k) (m₁ + 1) * Nat.choose (m₁ + 2) (m₂ + 1 - r - k)) •
          (G r * szLetterAlg 0 ^ (m₁ + 1 + k)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub : m₂ + 1 - r = (m₂ - r) + 1 := by omega
    rw [hsub]
    have hpow1 : ∀ k, m₁ + k + 1 = m₁ + 1 + k := fun k ↦ by omega
    have hpow2 : ∀ k, m₁ + 1 + k + 1 = m₁ + 1 + (k + 1) := fun k ↦ by omega
    simp_rw [hpow1, hpow2]
    exact choose_sum_step m₁ (m₁ + 1) (m₂ - r) (fun k ↦ G r * szLetterAlg 0 ^ (m₁ + 1 + k))
  calc
    (∑ r ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.Iic (m₂ + 1 - r),
        (Nat.choose (m₁ + k) m₁ * Nat.choose (m₁ + 1) (m₂ + 1 - r - k)) •
          (G r * szLetterAlg 0 ^ (m₁ + k + 1))) +
      (∑ k ∈ Finset.Iic (m₂ + 1 - (m₂ + 1)),
        (Nat.choose (m₁ + k) m₁ * Nat.choose (m₁ + 1) (m₂ + 1 - (m₂ + 1) - k)) •
          (G (m₂ + 1) * szLetterAlg 0 ^ (m₁ + k + 1))) +
      (∑ r ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.Iic (m₂ - r),
        (Nat.choose (m₁ + 1 + k) (m₁ + 1) * Nat.choose (m₁ + 2) (m₂ - r - k)) •
          (G r * szLetterAlg 0 ^ (m₁ + 1 + k + 1))) +
      (∑ r ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.Iic (m₂ - r),
        (Nat.choose (m₁ + k) m₁ * Nat.choose (m₁ + 1) (m₂ - r - k)) •
          (G r * szLetterAlg 0 ^ (m₁ + k + 1)))
      = ((∑ r ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.Iic (m₂ + 1 - r),
          (Nat.choose (m₁ + k) m₁ * Nat.choose (m₁ + 1) (m₂ + 1 - r - k)) •
            (G r * szLetterAlg 0 ^ (m₁ + k + 1))) +
        (∑ r ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.Iic (m₂ - r),
          (Nat.choose (m₁ + 1 + k) (m₁ + 1) * Nat.choose (m₁ + 2) (m₂ - r - k)) •
            (G r * szLetterAlg 0 ^ (m₁ + 1 + k + 1))) +
        (∑ r ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.Iic (m₂ - r),
          (Nat.choose (m₁ + k) m₁ * Nat.choose (m₁ + 1) (m₂ - r - k)) •
            (G r * szLetterAlg 0 ^ (m₁ + k + 1)))) +
        (∑ k ∈ Finset.Iic (m₂ + 1 - (m₂ + 1)),
          (Nat.choose (m₁ + k) m₁ * Nat.choose (m₁ + 1) (m₂ + 1 - (m₂ + 1) - k)) •
            (G (m₂ + 1) * szLetterAlg 0 ^ (m₁ + k + 1))) := by abel
    _ = (∑ r ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.Iic (m₂ + 1 - r),
          (Nat.choose (m₁ + 1 + k) (m₁ + 1) * Nat.choose (m₁ + 2) (m₂ + 1 - r - k)) •
            (G r * szLetterAlg 0 ^ (m₁ + 1 + k))) +
        (∑ k ∈ Finset.Iic (m₂ + 1 - (m₂ + 1)),
          (Nat.choose (m₁ + 1 + k) (m₁ + 1) * Nat.choose (m₁ + 2) (m₂ + 1 - (m₂ + 1) - k)) •
            (G (m₂ + 1) * szLetterAlg 0 ^ (m₁ + 1 + k))) := by rw [hrest, htop]

/-- Base case $n_1 = 0$ of the right-block stuffle recursion for all $n_2 \in \mathbb{N}$. -/
private lemma stuffle_szSnoc_zero_left (w₁' w₂' : SZWord) (j₁ j₂ n₂ : ℕ) :
    szStuffle (MonoidAlgebra.single (szSnoc w₁' j₁ 0) 1)
        (MonoidAlgebra.single (szSnoc w₂' j₂ n₂) 1) =
      (∑ x ∈ stuffleRecTriples n₂,
        Nat.choose 0 (x.2.1 - x.1) •
          (szStuffle (MonoidAlgebra.single w₁' 1)
            (MonoidAlgebra.single (szSnoc w₂' j₂ (n₂ - x.2.1 - x.2.2)) 1) *
            szLetterAlg j₁ * szLetterAlg 0 ^ x.1)) +
      (szStuffle (MonoidAlgebra.single (szSnoc w₁' j₁ 0) 1) (MonoidAlgebra.single w₂' 1) *
        szLetterAlg j₂ * szLetterAlg 0 ^ n₂) +
      (szStuffle (MonoidAlgebra.single w₁' 1) (MonoidAlgebra.single w₂' 1) *
        szLetterAlg (j₁ + j₂) * szLetterAlg 0 ^ n₂) := by
  induction n₂ with
  | zero =>
    simp only [stuffleRecTriples_zero, Finset.sum_singleton, Nat.sub_zero, Nat.choose_self,
      one_smul, pow_zero, szSnoc_def, mul_one]
    exact stuffle_mul_szLetter w₁' w₂' j₁ j₂
  | succ m ih =>
    have hsnoc1 : MonoidAlgebra.single (szSnoc w₁' j₁ 0) (1 : ℚ) =
        MonoidAlgebra.single w₁' 1 * szLetterAlg j₁ := by
      rw [single_szSnoc, pow_zero, mul_one]
    have hsnoc2 : MonoidAlgebra.single (szSnoc w₂' j₂ (m + 1)) (1 : ℚ) =
        MonoidAlgebra.single (szSnoc w₂' j₂ m) 1 * szLetterAlg 0 := by
      rw [single_szSnoc, single_szSnoc, pow_succ, ← mul_assoc]
    rw [hsnoc1, hsnoc2, stuffle_mul_szLetter_alg, ← hsnoc1, ← hsnoc2, add_zero, ih]
    simp only [add_mul, mul_assoc, ← pow_succ]
    have hsum_eq : ∀ n,
        (∑ x ∈ stuffleRecTriples n,
          Nat.choose 0 (x.2.1 - x.1) •
            (szStuffle (MonoidAlgebra.single w₁' 1)
              (MonoidAlgebra.single (szSnoc w₂' j₂ (n - x.2.1 - x.2.2)) 1) *
              (szLetterAlg j₁ * szLetterAlg 0 ^ x.1))) =
        ∑ j ∈ Finset.Iic n, ∑ ε ∈ Finset.Iic (min 1 (n - j)),
          szStuffle (MonoidAlgebra.single w₁' 1)
            (MonoidAlgebra.single (szSnoc w₂' j₂ (n - j - ε)) 1) *
            (szLetterAlg j₁ * szLetterAlg 0 ^ j) := by
      intro n
      rw [sum_stuffleRecTriples]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro k hk hne
        have hlt : 0 < j - k := Nat.sub_pos_of_lt (lt_of_le_of_ne (Finset.mem_Iic.mp hk) hne)
        simp [Nat.choose_eq_zero_of_lt hlt]
      · intro hj; exact absurd (Finset.mem_Iic.mpr le_rfl) hj
    rw [hsum_eq m, hsum_eq (m + 1), Finset.sum_mul]
    conv_rhs =>
      rw [iic_eq_range (m + 1), Finset.sum_range_succ']
    have hj0 :
        (∑ ε ∈ Finset.Iic (min 1 (m + 1 - 0)),
          szStuffle (MonoidAlgebra.single w₁' 1)
            (MonoidAlgebra.single (szSnoc w₂' j₂ (m + 1 - 0 - ε)) 1) *
            (szLetterAlg j₁ * szLetterAlg 0 ^ 0)) =
        szStuffle (MonoidAlgebra.single w₁' 1)
            (MonoidAlgebra.single (szSnoc w₂' j₂ (m + 1)) 1) * szLetterAlg j₁ +
          szStuffle (MonoidAlgebra.single w₁' 1)
            (MonoidAlgebra.single (szSnoc w₂' j₂ m) 1) * szLetterAlg j₁ := by
      have hm1 : min 1 (m + 1 - 0) = 1 := Nat.min_eq_left (Nat.succ_pos m)
      rw [hm1, iic_eq_range 1, Finset.sum_range_succ, Finset.sum_range_one]
      simp [add_comm]
    have hj_succ :
        (∑ x ∈ Finset.Iic m,
          (∑ ε ∈ Finset.Iic (min 1 (m - x)),
            szStuffle (MonoidAlgebra.single w₁' 1)
              (MonoidAlgebra.single (szSnoc w₂' j₂ (m - x - ε)) 1) *
              (szLetterAlg j₁ * szLetterAlg 0 ^ x)) * szLetterAlg 0) =
        ∑ i ∈ Finset.range (m + 1), ∑ ε ∈ Finset.Iic (min 1 (m + 1 - (i + 1))),
          szStuffle (MonoidAlgebra.single w₁' 1)
            (MonoidAlgebra.single (szSnoc w₂' j₂ (m + 1 - (i + 1) - ε)) 1) *
            (szLetterAlg j₁ * szLetterAlg 0 ^ (i + 1)) := by
      rw [iic_eq_range m]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Nat.succ_sub_succ_eq_sub]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [mul_assoc, mul_assoc, ← pow_succ]
    rw [hj0, hj_succ]
    abel

/-- Right-block stuffle recursion expanding $(w_1' u_{j_1} u_0^{n_1}) \ast (w_2' u_{j_2} u_0^{n_2})$
in `SZWordAlgebra` for arbitrary words $w_1', w_2' \in \mathcal{U}^*$ and indices
$j_1, j_2, n_1, n_2 \in \mathbb{N}$. -/
theorem stuffle_szSnoc (w₁' w₂' : SZWord) (j₁ j₂ n₁ n₂ : ℕ) :
    szStuffle (MonoidAlgebra.single (szSnoc w₁' j₁ n₁) 1)
        (MonoidAlgebra.single (szSnoc w₂' j₂ n₂) 1) =
      (∑ x ∈ stuffleRecTriples n₂,
        ((Nat.choose (n₁ + x.1) n₁ * Nat.choose n₁ (x.2.1 - x.1) : ℕ) : ℚ) •
          (szStuffle (MonoidAlgebra.single w₁' 1)
            (MonoidAlgebra.single (szSnoc w₂' j₂ (n₂ - x.2.1 - x.2.2)) 1) *
            szLetterAlg j₁ * szLetterAlg 0 ^ (n₁ + x.1))) +
      (∑ x ∈ stuffleRecTriples n₁,
        ((Nat.choose (n₂ + x.1) n₂ * Nat.choose n₂ (x.2.1 - x.1) : ℕ) : ℚ) •
          (szStuffle (MonoidAlgebra.single (szSnoc w₁' j₁ (n₁ - x.2.1 - x.2.2)) 1)
            (MonoidAlgebra.single w₂' 1) *
            szLetterAlg j₂ * szLetterAlg 0 ^ (n₂ + x.1))) +
      (∑ k ∈ Finset.Iic n₂,
        ((Nat.choose (n₁ + k) n₁ * Nat.choose n₁ (n₂ - k) : ℕ) : ℚ) •
          (szStuffle (MonoidAlgebra.single w₁' 1) (MonoidAlgebra.single w₂' 1) *
            szLetterAlg (j₁ + j₂) * szLetterAlg 0 ^ (n₁ + k))) := by
  simp only [Nat.cast_smul_eq_nsmul]
  suffices h : ∀ s n₁ n₂, n₁ + n₂ = s →
      szStuffle (MonoidAlgebra.single (szSnoc w₁' j₁ n₁) 1)
          (MonoidAlgebra.single (szSnoc w₂' j₂ n₂) 1) =
        (∑ x ∈ stuffleRecTriples n₂,
          (Nat.choose (n₁ + x.1) n₁ * Nat.choose n₁ (x.2.1 - x.1)) •
            (szStuffle (MonoidAlgebra.single w₁' 1)
              (MonoidAlgebra.single (szSnoc w₂' j₂ (n₂ - x.2.1 - x.2.2)) 1) *
              szLetterAlg j₁ * szLetterAlg 0 ^ (n₁ + x.1))) +
        (∑ x ∈ stuffleRecTriples n₁,
          (Nat.choose (n₂ + x.1) n₂ * Nat.choose n₂ (x.2.1 - x.1)) •
            (szStuffle (MonoidAlgebra.single (szSnoc w₁' j₁ (n₁ - x.2.1 - x.2.2)) 1)
              (MonoidAlgebra.single w₂' 1) *
              szLetterAlg j₂ * szLetterAlg 0 ^ (n₂ + x.1))) +
        (∑ k ∈ Finset.Iic n₂,
          (Nat.choose (n₁ + k) n₁ * Nat.choose n₁ (n₂ - k)) •
            (szStuffle (MonoidAlgebra.single w₁' 1) (MonoidAlgebra.single w₂' 1) *
              szLetterAlg (j₁ + j₂) * szLetterAlg 0 ^ (n₁ + k))) from
    h (n₁ + n₂) n₁ n₂ rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro n₁ n₂ hs
    cases n₁ with
    | zero =>
      simp only [zero_add, add_zero, stuffleRecTriples_zero, Finset.sum_singleton, Nat.sub_zero,
        Nat.choose_self, Nat.choose_zero_right, one_mul, mul_one, one_smul]
      rw [stuffle_szSnoc_zero_left]
      congr 1
      rw [Finset.sum_eq_single n₂]
      · simp
      · intro k hk hne
        have hlt : 0 < n₂ - k := Nat.sub_pos_of_lt (lt_of_le_of_ne (Finset.mem_Iic.mp hk) hne)
        simp [Nat.choose_eq_zero_of_lt hlt]
      · intro hn₂; exact absurd (Finset.mem_Iic.mpr le_rfl) hn₂
    | succ m₁ =>
      cases n₂ with
      | zero =>
        simp only [zero_add, stuffleRecTriples_zero, Finset.sum_singleton, iic_eq_range 0,
          Finset.sum_range_one, Nat.sub_zero, add_zero, Nat.choose_self, Nat.choose_zero_right,
          one_mul, mul_one, one_smul]
        rw [szStuffle_comm, stuffle_szSnoc_zero_left w₂' w₁' j₂ j₁ (m₁ + 1)]
        have h1 :
            (∑ x ∈ stuffleRecTriples (m₁ + 1),
              Nat.choose 0 (x.2.1 - x.1) •
                (szStuffle (MonoidAlgebra.single w₂' 1)
                  (MonoidAlgebra.single (szSnoc w₁' j₁ (m₁ + 1 - x.2.1 - x.2.2)) 1) *
                  szLetterAlg j₂ * szLetterAlg 0 ^ x.1)) =
            ∑ x ∈ stuffleRecTriples (m₁ + 1),
              Nat.choose 0 (x.2.1 - x.1) •
                (szStuffle (MonoidAlgebra.single (szSnoc w₁' j₁ (m₁ + 1 - x.2.1 - x.2.2)) 1)
                  (MonoidAlgebra.single w₂' 1) *
                  szLetterAlg j₂ * szLetterAlg 0 ^ x.1) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [szStuffle_comm]
        rw [h1, szStuffle_comm (MonoidAlgebra.single (szSnoc w₂' j₂ 0) 1),
          szStuffle_comm (MonoidAlgebra.single w₂' 1) (MonoidAlgebra.single w₁' 1),
          add_comm j₂ j₁]
        abel
      | succ m₂ =>
        have hsnoc1 : MonoidAlgebra.single (szSnoc w₁' j₁ (m₁ + 1)) (1 : ℚ) =
            MonoidAlgebra.single (szSnoc w₁' j₁ m₁) 1 * szLetterAlg 0 := by
          rw [single_szSnoc, single_szSnoc, pow_succ, ← mul_assoc]
        have hsnoc2 : MonoidAlgebra.single (szSnoc w₂' j₂ (m₂ + 1)) (1 : ℚ) =
            MonoidAlgebra.single (szSnoc w₂' j₂ m₂) 1 * szLetterAlg 0 := by
          rw [single_szSnoc, single_szSnoc, pow_succ, ← mul_assoc]
        rw [hsnoc1, hsnoc2, stuffle_mul_szLetter_alg, ← hsnoc1, ← hsnoc2, add_zero]
        have ih10 := ih (m₁ + (m₂ + 1)) (by omega) m₁ (m₂ + 1) rfl
        have ih01 := ih ((m₁ + 1) + m₂) (by omega) (m₁ + 1) m₂ rfl
        have ih00 := ih (m₁ + m₂) (by omega) m₁ m₂ rfl
        rw [ih10, ih01, ih00, ← add_mul, ← add_mul]
        let G₁ : ℕ → SZWordAlgebra := fun r ↦
          szStuffle (MonoidAlgebra.single w₁' 1) (MonoidAlgebra.single (szSnoc w₂' j₂ r) 1) *
            szLetterAlg j₁
        let G₂ : ℕ → SZWordAlgebra := fun r ↦
          szStuffle (MonoidAlgebra.single (szSnoc w₁' j₁ r) 1) (MonoidAlgebra.single w₂' 1) *
            szLetterAlg j₂
        let X : SZWordAlgebra :=
          szStuffle (MonoidAlgebra.single w₁' 1) (MonoidAlgebra.single w₂' 1) *
            szLetterAlg (j₁ + j₂)
        have hS1 := stuffleRecTriples_step m₁ m₂ G₁
        have hS2 := stuffleRecTriples_step m₂ m₁ G₂
        have hS3 :
            ((∑ k ∈ Finset.Iic (m₂ + 1),
                (Nat.choose (m₁ + k) m₁ * Nat.choose m₁ (m₂ + 1 - k)) •
                  (X * szLetterAlg 0 ^ (m₁ + k))) +
              (∑ k ∈ Finset.Iic m₂,
                (Nat.choose (m₁ + 1 + k) (m₁ + 1) * Nat.choose (m₁ + 1) (m₂ - k)) •
                  (X * szLetterAlg 0 ^ (m₁ + 1 + k))) +
              (∑ k ∈ Finset.Iic m₂,
                (Nat.choose (m₁ + k) m₁ * Nat.choose m₁ (m₂ - k)) •
                  (X * szLetterAlg 0 ^ (m₁ + k)))) * szLetterAlg 0 =
            ∑ k ∈ Finset.Iic (m₂ + 1),
              (Nat.choose (m₁ + 1 + k) (m₁ + 1) * Nat.choose (m₁ + 1) (m₂ + 1 - k)) •
                (X * szLetterAlg 0 ^ (m₁ + 1 + k)) := by
          simp only [add_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc, ← pow_succ]
          have hpow1 : ∀ k, m₁ + k + 1 = m₁ + 1 + k := fun k ↦ by omega
          have hpow2 : ∀ k, m₁ + 1 + k + 1 = m₁ + 1 + (k + 1) := fun k ↦ by omega
          simp_rw [hpow1, hpow2]
          simpa only [mul_assoc] using
            choose_sum_step m₁ m₁ m₂ (fun k ↦ X * szLetterAlg 0 ^ (m₁ + 1 + k))
        -- Group the 9 terms into S1 + S2 + S3
        have hgroup : ∀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : SZWordAlgebra,
            ((a₁ + b₁ + c₁) + (a₂ + b₂ + c₂) + (a₃ + b₃ + c₃)) * szLetterAlg 0 =
              (a₁ + a₂ + a₃) * szLetterAlg 0 + (b₂ + b₁ + b₃) * szLetterAlg 0 +
                (c₁ + c₂ + c₃) * szLetterAlg 0 := by
          intros; simp only [add_mul]; abel
        rw [hgroup]
        exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hS1 hS2) hS3

end RightBlockRecursion

/-! ### Section 4: Multiplicity Recursions and Integer-Binomial Collapse -/

section MultiplicityRecursion

/-- Multiplicity of $w$ in $w_1 \ast w_2$ when $w_1 = 1$. -/
theorem stuffleMult_empty_left {w₁ : SZWord} (w₂ w : SZWord) (hw₁ : w₁ = 1) :
    stuffleMult w₁ w₂ w = kroneckerDelta (w = w₂) := by
  subst hw₁
  rw [stuffleMult_one_left, kroneckerDelta_def]

/-- Multiplicity of $w$ in $w_1 \ast w_2$ when $w_2 = 1$. -/
theorem stuffleMult_empty_right (w₁ : SZWord) {w₂ : SZWord} (w : SZWord) (hw₂ : w₂ = 1) :
    stuffleMult w₁ w₂ w = kroneckerDelta (w = w₁) := by
  subst hw₂
  rw [stuffleMult_one_right, kroneckerDelta_def]

/-- Multiplicity of the empty word $w = 1$ in $w_1 \ast w_2$. -/
theorem stuffleMult_empty_target (w₁ w₂ : SZWord) {w : SZWord} (hw : w = 1) :
    stuffleMult w₁ w₂ w = kroneckerDelta (w₁ = 1 ∧ w₂ = 1) := by
  subst hw
  by_cases hw₁ : w₁ = 1
  · subst hw₁
    rw [stuffleMult_one_left]
    by_cases hw₂ : w₂ = 1
    · subst hw₂; simp
    · simp [hw₂, Ne.symm hw₂]
  · rw [kroneckerDelta_of_false (fun h ↦ hw₁ h.1)]
    induction w₁ using FreeMonoid.inductionOn' with
    | one => exact absurd rfl hw₁
    | of_mul a u₁ _ =>
      induction w₂ using FreeMonoid.inductionOn' with
      | one =>
        change stuffleMult (szLetter a * u₁) 1 1 = 0
        have hne : szLetter a * u₁ ≠ 1 := fun h ↦ by
          have := congrArg wordLen h; simp at this
        rw [stuffleMult_one_right, ite_eq_right hne.symm]
      | of_mul b u₂ _ =>
        change stuffleMult (szLetter a * u₁) (szLetter b * u₂) 1 = 0
        rw [stuffleMult_def, wordStuffle_szLetter_mul, List.count_eq_zero]
        intro hmem
        simp only [List.mem_append, List.mem_map] at hmem
        rcases hmem with (⟨z, _, hz⟩ | ⟨z, _, hz⟩) | ⟨z, _, hz⟩ <;>
          { have := congrArg wordLen hz; simp at this }

private lemma coeff_finset_sum_local {ι : Type*} (s : Finset ι) (g : ι → SZWordAlgebra)
    (w : SZWord) :
    (∑ i ∈ s, g i).coeff w = ∑ i ∈ s, (g i).coeff w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

private lemma coeff_mul_szSnoc (f : SZWordAlgebra) (w' : SZWord) {j j₃ : ℕ}
    (hj : 0 < j) (hj₃ : 0 < j₃) (n n₃ : ℕ) :
    (f * szLetterAlg j * szLetterAlg 0 ^ n).coeff (szSnoc w' j₃ n₃) =
      f.coeff w' * (kroneckerDelta (j = j₃) : ℚ) * (kroneckerDelta (n = n₃) : ℚ) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
  simp only [Finsupp.sum, Finset.sum_mul, coeff_finset_sum_local]
  have hterm : ∀ u : SZWord,
      (MonoidAlgebra.single u (f.coeff u) * szLetterAlg j * szLetterAlg 0 ^ n).coeff
        (szSnoc w' j₃ n₃) =
      if u = w' ∧ j = j₃ ∧ n = n₃ then f.coeff u else 0 := by
    intro u
    have hsingle : MonoidAlgebra.single u (f.coeff u) * szLetterAlg j * szLetterAlg 0 ^ n =
        MonoidAlgebra.single (szSnoc u j n) (f.coeff u) := by
      rw [szSnoc_def, szLetterAlg_def, szLetterAlg_pow_zero_eq_single,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, mul_one]
    rw [hsingle, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hinj : szSnoc u j n = szSnoc w' j₃ n₃ ↔ u = w' ∧ j = j₃ ∧ n = n₃ :=
      ⟨szSnoc_inj hj hj₃, fun ⟨hu, hj_eq, hn_eq⟩ ↦ by subst hu hj_eq hn_eq; rfl⟩
    by_cases h : szSnoc u j n = szSnoc w' j₃ n₃
    · rw [ite_eq_left h, ite_eq_left (hinj.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hc ↦ h (hinj.mpr hc))]
  simp_rw [hterm]
  by_cases hj_eq : j = j₃
  · by_cases hn_eq : n = n₃
    · subst hj_eq hn_eq
      rw [kroneckerDelta_of_true rfl, kroneckerDelta_of_true rfl, Nat.cast_one, mul_one, mul_one]
      by_cases hw' : w' ∈ f.coeff.support
      · rw [Finset.sum_eq_single w']
        · simp
        · intro u _ hu; simp [hu]
        · intro hnot; exact absurd hw' hnot
      · rw [Finsupp.notMem_support_iff.mp hw']
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hne : u ≠ w' := fun heq ↦ hw' (heq ▸ hu)
        simp [hne]
    · rw [kroneckerDelta_of_false hn_eq, Nat.cast_zero, mul_zero]
      exact Finset.sum_eq_zero fun u _ ↦ by simp [hn_eq]
  · rw [kroneckerDelta_of_false hj_eq, Nat.cast_zero, mul_zero, zero_mul]
    exact Finset.sum_eq_zero fun u _ ↦ by simp [hj_eq]

/-- Right-block recursion for stuffle multiplicities
$m_{w_1' u_{j_1} u_0^{n_1},\, w_2' u_{j_2} u_0^{n_2};\, w' u_{j_3} u_0^{n_3}}$ with
$j_1, j_2, j_3 > 0$. -/
theorem stuffleMult_szSnoc (w₁' w₂' w' : SZWord) {j₁ j₂ j₃ : ℕ}
    (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) (hj₃ : 0 < j₃) (n₁ n₂ n₃ : ℕ) :
    stuffleMult (szSnoc w₁' j₁ n₁) (szSnoc w₂' j₂ n₂) (szSnoc w' j₃ n₃) =
      (∑ x ∈ stuffleRecTriples n₂,
        Nat.choose (n₁ + x.1) n₁ * Nat.choose n₁ (x.2.1 - x.1) *
          stuffleMult w₁' (szSnoc w₂' j₂ (n₂ - x.2.1 - x.2.2)) w' *
          kroneckerDelta (j₁ = j₃) * kroneckerDelta (n₁ + x.1 = n₃)) +
      (∑ x ∈ stuffleRecTriples n₁,
        Nat.choose (n₂ + x.1) n₂ * Nat.choose n₂ (x.2.1 - x.1) *
          stuffleMult (szSnoc w₁' j₁ (n₁ - x.2.1 - x.2.2)) w₂' w' *
          kroneckerDelta (j₂ = j₃) * kroneckerDelta (n₂ + x.1 = n₃)) +
      (∑ k ∈ Finset.Iic n₂,
        Nat.choose (n₁ + k) n₁ * Nat.choose n₁ (n₂ - k) *
          stuffleMult w₁' w₂' w' *
          kroneckerDelta (j₁ + j₂ = j₃) * kroneckerDelta (n₁ + k = n₃)) := by
  have hcoeff := congrArg (fun z : SZWordAlgebra ↦ z.coeff (szSnoc w' j₃ n₃))
    (stuffle_szSnoc w₁' w₂' j₁ j₂ n₁ n₂)
  rw [coeff_szStuffle_single, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
    Finsupp.add_apply, Finsupp.add_apply, coeff_finset_sum_local, coeff_finset_sum_local,
    coeff_finset_sum_local] at hcoeff
  have hj₁₂ : 0 < j₁ + j₂ := Nat.add_pos_left hj₁ j₂
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    coeff_mul_szSnoc _ w' hj₁ hj₃, coeff_mul_szSnoc _ w' hj₂ hj₃,
    coeff_mul_szSnoc _ w' hj₁₂ hj₃, coeff_szStuffle_single, ← mul_assoc] at hcoeff
  exact_mod_cast hcoeff

/-- Right-block concatenation `szSnoc w' j n` preserves admissibility when `0 < j`. -/
lemma isAdmissibleSZWord_szSnoc {w' : SZWord} {j : ℕ} (hw' : IsAdmissibleSZWord w')
    (hj : 0 < j) (n : ℕ) : IsAdmissibleSZWord (szSnoc w' j n) := by
  rw [szSnoc_def, mul_assoc]
  exact isAdmissibleSZWord_mul hw' (isAdmissibleSZWord_szLetter_mul_of_pos hj _)

/-- Depth of `szSnoc w' j n` when `0 < j`. -/
lemma wordDepth_szSnoc (w' : SZWord) {j : ℕ} (hj : 0 < j) (n : ℕ) :
    wordDepth (szSnoc w' j n) = wordDepth w' + 1 := by
  rw [szSnoc_def, wordDepth_mul, wordDepth_mul, wordDepth_szLetter_of_pos hj,
    wordDepth_szLetter_zero_pow, add_zero]

/-- Right-block recursion for stuffle multiplicities on nonempty admissible words
$w_1, w_2, w \in \mathcal{U}^{\ast,\circ} \setminus \{1\}$, expressed directly in terms of
`admissibleInit`, `admissibleLastPos`, and `admissibleTrailingZeros`. -/
theorem stuffleMult_admissible_ne_one {w₁ w₂ w : SZWord}
    (hw₁ : IsAdmissibleSZWord w₁) (hw₂ : IsAdmissibleSZWord w₂) (hw : IsAdmissibleSZWord w)
    (hne₁ : w₁ ≠ 1) (hne₂ : w₂ ≠ 1) (hne : w ≠ 1) :
    stuffleMult w₁ w₂ w =
      (∑ x ∈ stuffleRecTriples (admissibleTrailingZeros w₂),
        Nat.choose (admissibleTrailingZeros w₁ + x.1) (admissibleTrailingZeros w₁) *
          Nat.choose (admissibleTrailingZeros w₁) (x.2.1 - x.1) *
          stuffleMult (admissibleInit w₁)
            (szSnoc (admissibleInit w₂) (admissibleLastPos w₂)
              (admissibleTrailingZeros w₂ - x.2.1 - x.2.2))
            (admissibleInit w) *
          kroneckerDelta (admissibleLastPos w₁ = admissibleLastPos w) *
          kroneckerDelta (admissibleTrailingZeros w₁ + x.1 = admissibleTrailingZeros w)) +
      (∑ x ∈ stuffleRecTriples (admissibleTrailingZeros w₁),
        Nat.choose (admissibleTrailingZeros w₂ + x.1) (admissibleTrailingZeros w₂) *
          Nat.choose (admissibleTrailingZeros w₂) (x.2.1 - x.1) *
          stuffleMult
            (szSnoc (admissibleInit w₁) (admissibleLastPos w₁)
              (admissibleTrailingZeros w₁ - x.2.1 - x.2.2))
            (admissibleInit w₂)
            (admissibleInit w) *
          kroneckerDelta (admissibleLastPos w₂ = admissibleLastPos w) *
          kroneckerDelta (admissibleTrailingZeros w₂ + x.1 = admissibleTrailingZeros w)) +
      (∑ k ∈ Finset.Iic (admissibleTrailingZeros w₂),
        Nat.choose (admissibleTrailingZeros w₁ + k) (admissibleTrailingZeros w₁) *
          Nat.choose (admissibleTrailingZeros w₁) (admissibleTrailingZeros w₂ - k) *
          stuffleMult (admissibleInit w₁) (admissibleInit w₂) (admissibleInit w) *
          kroneckerDelta (admissibleLastPos w₁ + admissibleLastPos w₂ = admissibleLastPos w) *
          kroneckerDelta (admissibleTrailingZeros w₁ + k = admissibleTrailingZeros w)) := by
  conv_lhs =>
    rw [eq_szSnoc_admissibleInit hw₁ hne₁, eq_szSnoc_admissibleInit hw₂ hne₂,
      eq_szSnoc_admissibleInit hw hne]
  exact stuffleMult_szSnoc (admissibleInit w₁) (admissibleInit w₂) (admissibleInit w)
    (admissibleLastPos_pos hw₁ hne₁) (admissibleLastPos_pos hw₂ hne₂)
    (admissibleLastPos_pos hw hne) (admissibleTrailingZeros w₁) (admissibleTrailingZeros w₂)
    (admissibleTrailingZeros w)

/-- Elimination of $k$ against $\delta_{n_1 + k = n_3}$ using `intBinom`, valid for all
$n_1, n_3, j \in \mathbb{N}$ without natural-number subtraction truncation. -/
theorem sum_Iic_choose_mul_kroneckerDelta_eq_intBinom (n₁ n₃ j : ℕ) :
    (∑ k ∈ Finset.Iic j,
        Nat.choose (n₁ + k) n₁ * Nat.choose n₁ (j - k) * kroneckerDelta (n₁ + k = n₃)) =
      Nat.choose n₃ n₁ * intBinom n₁ ((j : ℤ) - ((n₃ : ℤ) - (n₁ : ℤ))) := by
  rw [choose_mul_intBinom_sub_eq_ite]
  split_ifs with h
  · rcases h with ⟨h₁, h₂⟩
    have hk_mem : n₃ - n₁ ∈ Finset.Iic j := by
      rw [Finset.mem_Iic]; omega
    rw [Finset.sum_eq_single (n₃ - n₁)]
    · have hadd : n₁ + (n₃ - n₁) = n₃ := by omega
      have hsub : j - (n₃ - n₁) = j + n₁ - n₃ := by omega
      rw [hadd, hsub, kroneckerDelta_of_true rfl, mul_one]
    · intro k _ hne
      have hne' : n₁ + k ≠ n₃ := by omega
      rw [kroneckerDelta_of_false hne', mul_zero]
    · intro hnot; exact absurd hk_mem hnot
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ j := Finset.mem_Iic.mp hk
    have hne : n₁ + k ≠ n₃ := by omega
    rw [kroneckerDelta_of_false hne, mul_zero]

private lemma mul_five_rearrange (a b c d e : ℕ) :
    a * b * c * d * e = (a * b * e) * (c * d) := by
  rw [mul_assoc (a * b) c d, mul_assoc (a * b) (c * d) e, mul_comm (c * d) e, ← mul_assoc]

/-- Collapsed `intBinom` form of `stuffleMult_szSnoc` obtained by eliminating the summation index
$k$ in all three sums via $\delta_{n_1 + k = n_3}$ and $\delta_{n_2 + k = n_3}$. -/
theorem stuffleMult_szSnoc_eq_intBinom_sum (w₁' w₂' w' : SZWord) {j₁ j₂ j₃ : ℕ}
    (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) (hj₃ : 0 < j₃) (n₁ n₂ n₃ : ℕ) :
    stuffleMult (szSnoc w₁' j₁ n₁) (szSnoc w₂' j₂ n₂) (szSnoc w' j₃ n₃) =
      (∑ j ∈ Finset.Iic n₂, ∑ ε ∈ Finset.Iic (min 1 (n₂ - j)),
        Nat.choose n₃ n₁ * intBinom n₁ ((j : ℤ) - ((n₃ : ℤ) - (n₁ : ℤ))) *
          stuffleMult w₁' (szSnoc w₂' j₂ (n₂ - j - ε)) w' * kroneckerDelta (j₁ = j₃)) +
      (∑ j ∈ Finset.Iic n₁, ∑ ε ∈ Finset.Iic (min 1 (n₁ - j)),
        Nat.choose n₃ n₂ * intBinom n₂ ((j : ℤ) - ((n₃ : ℤ) - (n₂ : ℤ))) *
          stuffleMult (szSnoc w₁' j₁ (n₁ - j - ε)) w₂' w' * kroneckerDelta (j₂ = j₃)) +
      Nat.choose n₃ n₁ * intBinom n₁ ((n₂ : ℤ) - ((n₃ : ℤ) - (n₁ : ℤ))) *
        stuffleMult w₁' w₂' w' * kroneckerDelta (j₁ + j₂ = j₃) := by
  rw [stuffleMult_szSnoc w₁' w₂' w' hj₁ hj₂ hj₃ n₁ n₂ n₃, sum_stuffleRecTriples,
    sum_stuffleRecTriples]
  dsimp only
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      simp_rw [mul_five_rearrange, ← Finset.sum_mul,
        sum_Iic_choose_mul_kroneckerDelta_eq_intBinom, ← mul_assoc]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      simp_rw [mul_five_rearrange, ← Finset.sum_mul,
        sum_Iic_choose_mul_kroneckerDelta_eq_intBinom, ← mul_assoc]
  · simp_rw [mul_five_rearrange, ← Finset.sum_mul,
      sum_Iic_choose_mul_kroneckerDelta_eq_intBinom, ← mul_assoc]

/-- Pure natural-number `ite`-guarded form of `stuffleMult_szSnoc_eq_intBinom_sum`. -/
theorem stuffleMult_szSnoc_collapsed (w₁' w₂' w' : SZWord) {j₁ j₂ j₃ : ℕ}
    (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) (hj₃ : 0 < j₃) (n₁ n₂ n₃ : ℕ) :
    stuffleMult (szSnoc w₁' j₁ n₁) (szSnoc w₂' j₂ n₂) (szSnoc w' j₃ n₃) =
      (∑ j ∈ Finset.Iic n₂, ∑ ε ∈ Finset.Iic (min 1 (n₂ - j)),
        if n₁ ≤ n₃ ∧ n₃ ≤ n₁ + j then
          Nat.choose n₃ n₁ * Nat.choose n₁ (j + n₁ - n₃) *
            stuffleMult w₁' (szSnoc w₂' j₂ (n₂ - j - ε)) w' * kroneckerDelta (j₁ = j₃)
        else 0) +
      (∑ j ∈ Finset.Iic n₁, ∑ ε ∈ Finset.Iic (min 1 (n₁ - j)),
        if n₂ ≤ n₃ ∧ n₃ ≤ n₂ + j then
          Nat.choose n₃ n₂ * Nat.choose n₂ (j + n₂ - n₃) *
            stuffleMult (szSnoc w₁' j₁ (n₁ - j - ε)) w₂' w' * kroneckerDelta (j₂ = j₃)
        else 0) +
      (if n₁ ≤ n₃ ∧ n₃ ≤ n₁ + n₂ then
        Nat.choose n₃ n₁ * Nat.choose n₁ (n₂ + n₁ - n₃) *
          stuffleMult w₁' w₂' w' * kroneckerDelta (j₁ + j₂ = j₃)
      else 0) := by
  rw [stuffleMult_szSnoc_eq_intBinom_sum w₁' w₂' w' hj₁ hj₂ hj₃ n₁ n₂ n₃]
  simp only [choose_mul_intBinom_sub_eq_ite]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ε _ ↦ ?_
      split_ifs <;> simp
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ε _ ↦ ?_
      split_ifs <;> simp
  · split_ifs <;> simp

/-- Collapsed `intBinom` recursion directly on nonempty admissible words
$w_1, w_2, w \in \mathcal{U}^{\ast,\circ} \setminus \{1\}$. -/
theorem stuffleMult_admissible_ne_one_eq_intBinom_sum {w₁ w₂ w : SZWord}
    (hw₁ : IsAdmissibleSZWord w₁) (hw₂ : IsAdmissibleSZWord w₂) (hw : IsAdmissibleSZWord w)
    (hne₁ : w₁ ≠ 1) (hne₂ : w₂ ≠ 1) (hne : w ≠ 1) :
    stuffleMult w₁ w₂ w =
      (∑ j ∈ Finset.Iic (admissibleTrailingZeros w₂),
        ∑ ε ∈ Finset.Iic (min 1 (admissibleTrailingZeros w₂ - j)),
          Nat.choose (admissibleTrailingZeros w) (admissibleTrailingZeros w₁) *
            intBinom (admissibleTrailingZeros w₁)
              ((j : ℤ) - ((admissibleTrailingZeros w : ℤ) - (admissibleTrailingZeros w₁ : ℤ))) *
            stuffleMult (admissibleInit w₁)
              (szSnoc (admissibleInit w₂) (admissibleLastPos w₂)
                (admissibleTrailingZeros w₂ - j - ε))
              (admissibleInit w) *
            kroneckerDelta (admissibleLastPos w₁ = admissibleLastPos w)) +
      (∑ j ∈ Finset.Iic (admissibleTrailingZeros w₁),
        ∑ ε ∈ Finset.Iic (min 1 (admissibleTrailingZeros w₁ - j)),
          Nat.choose (admissibleTrailingZeros w) (admissibleTrailingZeros w₂) *
            intBinom (admissibleTrailingZeros w₂)
              ((j : ℤ) - ((admissibleTrailingZeros w : ℤ) - (admissibleTrailingZeros w₂ : ℤ))) *
            stuffleMult
              (szSnoc (admissibleInit w₁) (admissibleLastPos w₁)
                (admissibleTrailingZeros w₁ - j - ε))
              (admissibleInit w₂)
              (admissibleInit w) *
            kroneckerDelta (admissibleLastPos w₂ = admissibleLastPos w)) +
      Nat.choose (admissibleTrailingZeros w) (admissibleTrailingZeros w₁) *
        intBinom (admissibleTrailingZeros w₁)
          ((admissibleTrailingZeros w₂ : ℤ) -
            ((admissibleTrailingZeros w : ℤ) - (admissibleTrailingZeros w₁ : ℤ))) *
        stuffleMult (admissibleInit w₁) (admissibleInit w₂) (admissibleInit w) *
        kroneckerDelta (admissibleLastPos w₁ + admissibleLastPos w₂ = admissibleLastPos w) := by
  conv_lhs =>
    rw [eq_szSnoc_admissibleInit hw₁ hne₁, eq_szSnoc_admissibleInit hw₂ hne₂,
      eq_szSnoc_admissibleInit hw hne]
  exact stuffleMult_szSnoc_eq_intBinom_sum
    (admissibleInit w₁) (admissibleInit w₂) (admissibleInit w)
    (admissibleLastPos_pos hw₁ hne₁) (admissibleLastPos_pos hw₂ hne₂)
    (admissibleLastPos_pos hw hne) (admissibleTrailingZeros w₁) (admissibleTrailingZeros w₂)
    (admissibleTrailingZeros w)

/-- Concrete evaluation of the stuffle multiplicity of $u_3 u_0^2 u_1 u_0$ in
$(u_1 u_0 u_1 u_0) \ast (u_2 u_0^2)$. -/
theorem stuffleMult_u1u0u1u0_u2u0u0_u3u0u0u1u0 :
    stuffleMult
      (szLetter 1 * szLetter 0 * szLetter 1 * szLetter 0)
      (szLetter 2 * szLetter 0 ^ 2)
      (szLetter 3 * szLetter 0 ^ 2 * szLetter 1 * szLetter 0) = 6 := by
  have hw₁ : szLetter 1 * szLetter 0 * szLetter 1 * szLetter 0 =
      szSnoc (szSnoc 1 1 1) 1 1 := by
    simp [szSnoc_def, mul_assoc]
  have hw₂ : szLetter 2 * szLetter 0 ^ 2 = szSnoc 1 2 2 := by
    simp [szSnoc_def]
  have hw : szLetter 3 * szLetter 0 ^ 2 * szLetter 1 * szLetter 0 =
      szSnoc (szSnoc 1 3 2) 1 1 := by
    simp [szSnoc_def, mul_assoc]
  have hsub : ∀ r : ℕ,
      stuffleMult (szSnoc 1 1 1) (szSnoc 1 2 r) (szSnoc 1 3 2) =
        2 * intBinom 1 ((r : ℤ) - 1) := by
    intro r
    have h21 : (2 : ℤ) - (1 : ℤ) = 1 := rfl
    rw [stuffleMult_szSnoc_eq_intBinom_sum _ _ _ Nat.one_pos Nat.two_pos (by decide) 1 r 2,
      stuffleMult_empty_left 1 1 rfl, kroneckerDelta_of_false (by decide : ¬ (1 = 3)),
      kroneckerDelta_of_false (by decide : ¬ (2 = 3)),
      kroneckerDelta_of_true (rfl : 1 + 2 = 3), kroneckerDelta_of_true (rfl : (1 : SZWord) = 1)]
    simp [h21]
  rw [hw₁, hw₂, hw,
    stuffleMult_szSnoc_eq_intBinom_sum _ _ _ Nat.one_pos Nat.two_pos Nat.one_pos 1 2 1,
    kroneckerDelta_of_true (rfl : 1 = 1),
    kroneckerDelta_of_false (by decide : ¬ (2 = 1)),
    kroneckerDelta_of_false (by decide : ¬ (1 + 2 = 1))]
  simp only [mul_zero, Finset.sum_const_zero, add_zero, mul_one]
  simp only [iic_eq_range, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hsub]
  decide

end MultiplicityRecursion

end Papers.arxiv_2409_16966
