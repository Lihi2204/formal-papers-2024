module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17692.PrimeCounting

import Mathlib.Algebra.BigOperators.Fin

/-!
# Partial Dirichlet Convolution and Alternating-Sum Prime-Count Formulas

This module formalizes partial Dirichlet convolution, iterated convolution powers, ordered factor
tuples, and the alternating-sum formulas for $\Pi_n$ (together with the `s = 1` upper-bound
discrepancy at $n = 4$) in Section 3 of Carles Cardó, *Arithmetic and
$k$-maximality of the cyclic free magma* (`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.FreeAddMagma.partialDirichletConv`,
  `FreeAddMagma.partialDirichletConv_assoc`,
  `FreeAddMagma.primeCount_eq_magmaCatalan_sub_partialDirichletConv`,
  `Papers.arxiv_2407_17692.FreeAddMagma.factorTuples`,
  `Papers.arxiv_2407_17692.FreeAddMagma.strictFactorTuples`,
  `Papers.arxiv_2407_17692.FreeAddMagma.partialDirichletPow`,
  `FreeAddMagma.primeCount_eq_altSum_factorTuples`,
  `FreeAddMagma.primeCount_eq_magmaCatalan_add_altSum_strictFactorTuples`,
  `FreeAddMagma.sum_strictFactorTuples_eq_sub`,
  `FreeAddMagma.literal_prop_3_5_false_at_four`

## Source correspondence

- `\label{CountingPrimes}`: `FreeAddMagma.partialDirichletConv`,
  `FreeAddMagma.partialDirichletConv_assoc`, `FreeAddMagma.factorTuples`,
  `FreeAddMagma.strictFactorTuples`, `FreeAddMagma.partialDirichletPow`,
  `FreeAddMagma.primeCount_eq_altSum_factorTuples`,
  `FreeAddMagma.primeCount_eq_magmaCatalan_add_altSum_strictFactorTuples`.

## Formalization Notes

- **Strict upper bound $k_i < n$ at $s = 1$ (`\label{CountingPrimes}`, line 392,
  `arXiv:2407.17692v1`)**: Imposing $k_i < n$ across all $1 \le s \le \Omega(n)$ makes the
  $s = 1$ inner sum empty, yielding $\Pi_n - c_n$ (`sum_strictFactorTuples_eq_sub`) and $-1 \neq 4$
  at $n = 4$ (`literal_prop_3_5_false_at_four`). Both repaired statements
  (`primeCount_eq_altSum_factorTuples` and
  `primeCount_eq_magmaCatalan_add_altSum_strictFactorTuples`) are proved.
-/

@[expose] public section

open scoped Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

namespace FreeAddMagma
open _root_.FreeAddMagma

/-! ### Part 2: Partial Dirichlet convolution and alternating-sum formulas -/

section PartialDirichletConvolution

/-- Partial Dirichlet convolution $(f \star g)_n = \sum_{1 < d < n, d \mid n} f(d) g(n / d)$ of
integer-valued arithmetic sequences, omitting the boundary divisor pairs `(1, n)` and `(n, 1)`. -/
def partialDirichletConv (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n), f d * g (n / d)

theorem partialDirichletConv_def (f g : ℕ → ℤ) (n : ℕ) :
    partialDirichletConv f g n =
      ∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n), f d * g (n / d) := rfl

@[simp, grind =]
theorem partialDirichletConv_zero (f g : ℕ → ℤ) : partialDirichletConv f g 0 = 0 := by
  simp [partialDirichletConv_def]

@[simp, grind =]
theorem partialDirichletConv_one (f g : ℕ → ℤ) : partialDirichletConv f g 1 = 0 := by
  rw [partialDirichletConv_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  simp only [Finset.mem_filter] at hd
  omega

/-- The partial Dirichlet convolution vanishes at every prime number `p`. -/
theorem partialDirichletConv_of_prime {p : ℕ} (hp : Nat.Prime p) (f g : ℕ → ℤ) :
    partialDirichletConv f g p = 0 := by
  rw [partialDirichletConv_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  rcases hp.eq_one_or_self_of_dvd d hd.1.1 with rfl | rfl <;> omega

/-- Symmetry with respect to the antidiagonal of proper factor pairs `1 < i, j` with `i * j = n`.
-/
theorem partialDirichletConv_eq_sum_divisorsAntidiagonal (f g : ℕ → ℤ) (n : ℕ) :
    partialDirichletConv f g n =
      ∑ ij ∈ (Nat.divisorsAntidiagonal n).filter (fun ij ↦ 1 < ij.1 ∧ 1 < ij.2),
        f ij.1 * g ij.2 := by
  rw [partialDirichletConv_def]
  refine Finset.sum_bij (fun d _ ↦ (d, n / d)) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisorsAntidiagonal] at hd ⊢
    rcases hd with ⟨⟨hdvd, hn0⟩, hd1, hdn⟩
    refine ⟨⟨Nat.mul_div_cancel' hdvd, hn0⟩, hd1, ?_⟩
    rcases hdvd with ⟨k, rfl⟩
    rw [Nat.mul_div_cancel_left k (by omega)]
    nlinarith
  · intro d₁ _ d₂ _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hij
    rcases hij with ⟨⟨hij_eq, hn0⟩, hi1, hj1⟩
    have hj_div : j = n / i := by rw [← hij_eq, Nat.mul_div_cancel_left j (by omega)]
    refine ⟨i, ?_, Prod.ext rfl hj_div.symm⟩
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨j, hij_eq.symm⟩, hn0⟩, hi1, by nlinarith⟩
  · intro _ _; rfl

/-- Commutativity of `partialDirichletConv` on `ℕ → ℤ`. -/
theorem partialDirichletConv_comm (f g : ℕ → ℤ) :
    partialDirichletConv f g = partialDirichletConv g f := by
  funext n
  rw [partialDirichletConv_eq_sum_divisorsAntidiagonal,
    partialDirichletConv_eq_sum_divisorsAntidiagonal]
  refine Finset.sum_bij (fun ij _ ↦ ij.swap) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Prod.fst_swap,
      Prod.snd_swap] at hij ⊢
    exact ⟨⟨by rw [Nat.mul_comm, hij.1.1], hij.1.2⟩, hij.2.2, hij.2.1⟩
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · rintro ⟨i, j⟩ hij
    refine ⟨(j, i), ?_, rfl⟩
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hij ⊢
    exact ⟨⟨by rw [Nat.mul_comm, hij.1.1], hij.1.2⟩, hij.2.2, hij.2.1⟩
  · rintro ⟨i, j⟩ _
    exact mul_comm (f i) (g j)

/-- Associativity of the partial Dirichlet convolution: `(f ⋆ g) ⋆ h = f ⋆ (g ⋆ h)`. -/
theorem partialDirichletConv_assoc (f g h : ℕ → ℤ) :
    partialDirichletConv (partialDirichletConv f g) h =
      partialDirichletConv f (partialDirichletConv g h) := by
  funext n
  simp_rw [partialDirichletConv_eq_sum_divisorsAntidiagonal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨(x.2.1, x.2.2 * x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨m, c⟩, ⟨a, b⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx ⊢
    rcases hx with ⟨⟨⟨hmc, hn0⟩, _, hc1⟩, ⟨hab, _⟩, ha1, hb1⟩
    have hb0 : 0 < b := by omega
    have hc0 : 0 < c := by omega
    exact ⟨⟨⟨by rw [← Nat.mul_assoc, hab, hmc], hn0⟩, ha1, by nlinarith⟩,
      ⟨trivial, by positivity⟩, hb1, hc1⟩
  · rintro ⟨⟨m₁, c₁⟩, ⟨a₁, b₁⟩⟩ hx₁ ⟨⟨m₂, c₂⟩, ⟨a₂, b₂⟩⟩ hx₂ heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx₁ hx₂
    dsimp only at heq
    have ha : a₁ = a₂ := (Prod.mk.inj (congrArg Sigma.fst heq)).1
    obtain ⟨hb, hc⟩ := Prod.mk.inj (congrArg Sigma.snd heq)
    have hm : m₁ = m₂ := by rw [← hx₁.2.1.1, ha, hb, hx₂.2.1.1]
    subst ha hb hc hm; rfl
  · rintro ⟨⟨a, m'⟩, ⟨b, c⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hy
    rcases hy with ⟨⟨⟨ham', hn0⟩, ha1, _⟩, ⟨hbc, _⟩, hb1, hc1⟩
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    refine ⟨⟨(a * b, c), (a, b)⟩, ?_, by simp [hbc]⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨⟨by rw [Nat.mul_assoc, hbc, ham'], hn0⟩, by nlinarith, hc1⟩,
      ⟨trivial, by positivity⟩, ha1, hb1⟩
  · rintro ⟨⟨_, c⟩, ⟨a, b⟩⟩ _
    exact mul_assoc (f a) (g b) (h c)

/-- Left distributivity of `partialDirichletConv` over pointwise addition. -/
theorem partialDirichletConv_add_left (f₁ f₂ g : ℕ → ℤ) :
    partialDirichletConv (f₁ + f₂) g = partialDirichletConv f₁ g + partialDirichletConv f₂ g := by
  funext n; simp [partialDirichletConv_def, add_mul, Finset.sum_add_distrib]

/-- Right distributivity of `partialDirichletConv` over pointwise addition. -/
theorem partialDirichletConv_add_right (f g₁ g₂ : ℕ → ℤ) :
    partialDirichletConv f (g₁ + g₂) = partialDirichletConv f g₁ + partialDirichletConv f g₂ := by
  funext n; simp [partialDirichletConv_def, mul_add, Finset.sum_add_distrib]

/-- Left distributivity of `partialDirichletConv` over pointwise subtraction. -/
theorem partialDirichletConv_sub_left (f₁ f₂ g : ℕ → ℤ) :
    partialDirichletConv (f₁ - f₂) g = partialDirichletConv f₁ g - partialDirichletConv f₂ g := by
  funext n; simp [partialDirichletConv_def, sub_mul, Finset.sum_sub_distrib]

@[simp]
theorem partialDirichletConv_zero_left (g : ℕ → ℤ) : partialDirichletConv 0 g = 0 := by
  funext n; simp [partialDirichletConv_def]

@[simp]
theorem partialDirichletConv_zero_right (f : ℕ → ℤ) : partialDirichletConv f 0 = 0 := by
  funext n; simp [partialDirichletConv_def]

/-- Congruence for `partialDirichletConv` when the input functions agree on `{d | 1 < d ∧ d < n}`.
-/
theorem partialDirichletConv_congr {f₁ f₂ g₁ g₂ : ℕ → ℤ} {n : ℕ}
    (hf : ∀ d, 1 < d → d < n → f₁ d = f₂ d)
    (hg : ∀ d, 1 < d → d < n → g₁ d = g₂ d) :
    partialDirichletConv f₁ g₁ n = partialDirichletConv f₂ g₂ n := by
  simp only [partialDirichletConv_eq_sum_divisorsAntidiagonal]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i, j⟩ hij
  simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hij
  rcases hij with ⟨⟨hij_eq, _⟩, hi1, hj1⟩
  rw [hf i hi1 (by nlinarith), hg j hj1 (by nlinarith)]

/-- Convolution form $c_n = \Pi_n + (\Pi \star c)_n$ of the prime-counting recurrence for `1 < n`.
-/
theorem magmaCatalan_eq_primeCount_add_partialDirichletConv {n : ℕ} (hn : 1 < n) :
    (magmaCatalan n : ℤ) =
      (primeCount n : ℤ) +
        partialDirichletConv (fun k ↦ (primeCount k : ℤ)) (fun k ↦ (magmaCatalan k : ℤ)) n := by
  rw [partialDirichletConv_def, natCast_primeCount_eq_sub_sum hn]; ring

/-- Convolution recurrence $\Pi_n = c_n - (\Pi \star c)_n$ for `1 < n`. -/
theorem primeCount_eq_magmaCatalan_sub_partialDirichletConv {n : ℕ} (hn : 1 < n) :
    (primeCount n : ℤ) =
      (magmaCatalan n : ℤ) -
        partialDirichletConv (fun k ↦ (primeCount k : ℤ)) (fun k ↦ (magmaCatalan k : ℤ)) n :=
  natCast_primeCount_eq_sub_sum hn

/-- Finite set of `s`-tuples `k : Fin s → ℕ` of factors `1 < k i` whose product equals `n`. -/
def factorTuples (s n : ℕ) : Finset (Fin s → ℕ) :=
  (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 2 n).filter fun k ↦ ∏ i, k i = n

theorem factorTuples_def (s n : ℕ) :
    factorTuples s n =
      (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 2 n).filter fun k ↦ ∏ i, k i = n := rfl

@[simp, grind =]
theorem mem_factorTuples {s n : ℕ} {k : Fin s → ℕ} :
    k ∈ factorTuples s n ↔ (∀ i, 1 < k i) ∧ ∏ i, k i = n := by
  simp only [factorTuples_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨hk, hprod⟩ ↦ ⟨fun i ↦ by have := (hk i).1; omega, hprod⟩,
    fun ⟨hk, hprod⟩ ↦ ⟨fun i ↦ ⟨by have := hk i; omega, ?_⟩, hprod⟩⟩
  rw [← hprod]
  exact Finset.single_le_prod (fun j _ ↦ by have := hk j; omega) (Finset.mem_univ i)

/-- For `1 < n`, the unique `1`-tuple of factors `> 1` multiplying to `n` is `fun _ ↦ n`. -/
theorem factorTuples_one_of_one_lt {n : ℕ} (hn : 1 < n) :
    factorTuples 1 n = {fun _ ↦ n} := by
  ext k
  simp only [mem_factorTuples, Finset.mem_singleton, Fin.forall_fin_one, Fin.prod_univ_one]
  refine ⟨fun ⟨_, hk0⟩ ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ hk0, fun h ↦ ?_⟩
  subst h
  exact ⟨hn, rfl⟩

/-- Finite set of `s`-tuples `k : Fin s → ℕ` of proper factors `1 < k i < n` whose product equals
`n`. -/
def strictFactorTuples (s n : ℕ) : Finset (Fin s → ℕ) :=
  (Fintype.piFinset fun _ : Fin s ↦ Finset.Ioo 1 n).filter fun k ↦ ∏ i, k i = n

theorem strictFactorTuples_def (s n : ℕ) :
    strictFactorTuples s n =
      (Fintype.piFinset fun _ : Fin s ↦ Finset.Ioo 1 n).filter fun k ↦ ∏ i, k i = n := rfl

@[simp, grind =]
theorem mem_strictFactorTuples {s n : ℕ} {k : Fin s → ℕ} :
    k ∈ strictFactorTuples s n ↔ (∀ i, 1 < k i ∧ k i < n) ∧ ∏ i, k i = n := by
  simp [strictFactorTuples_def]

/-- There is no `1`-tuple `(k₀)` satisfying both `k₀ < n` and `k₀ = n`. -/
@[simp]
theorem strictFactorTuples_one (n : ℕ) : strictFactorTuples 1 n = ∅ := by
  ext k
  simp only [mem_strictFactorTuples, Finset.notMem_empty, Fin.forall_fin_one, Fin.prod_univ_one,
    iff_false]
  omega

/-- For `2 ≤ s`, every `s`-tuple of factors `> 1` multiplying to `n` automatically consists of
strict proper factors `< n`, so `strictFactorTuples s n = factorTuples s n`. -/
theorem strictFactorTuples_eq_factorTuples {s : ℕ} (hs : 2 ≤ s) (n : ℕ) :
    strictFactorTuples s n = factorTuples s n := by
  ext k
  simp only [mem_strictFactorTuples, mem_factorTuples]
  refine ⟨fun ⟨hk, hprod⟩ ↦ ⟨fun i ↦ (hk i).1, hprod⟩,
    fun ⟨hk, hprod⟩ ↦ ⟨fun i ↦ ⟨hk i, ?_⟩, hprod⟩⟩
  obtain ⟨j, hij⟩ : ∃ j : Fin s, j ≠ i := by
    by_cases h0 : (⟨0, by omega⟩ : Fin s) = i
    · refine ⟨⟨1, by omega⟩, fun h1 ↦ ?_⟩
      have : (0 : ℕ) = 1 := congrArg Fin.val (h0.trans h1.symm)
      omega
    · exact ⟨⟨0, by omega⟩, h0⟩
  have hle : ∏ m ∈ ({i, j} : Finset (Fin s)), k m ≤ ∏ m : Fin s, k m :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
      fun m _ _ ↦ by have := hk m; omega
  rw [Finset.prod_pair hij.symm, hprod] at hle
  have hki := hk i
  have hkj := hk j
  nlinarith

private lemma length_primeFactorsList_prod {s : ℕ} (k : Fin s → ℕ) (hk : ∀ i, 1 < k i) :
    (∏ i, k i).primeFactorsList.length = ∑ i, (k i).primeFactorsList.length := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hprod_ne : (∏ i : Fin s, k i.castSucc) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by have := hk i.castSucc; omega
    have hlast_ne : k (Fin.last s) ≠ 0 := by have := hk (Fin.last s); omega
    have hperm := Nat.perm_primeFactorsList_mul hprod_ne hlast_ne
    rw [hperm.length_eq, List.length_append, ih (fun i ↦ k i.castSucc) (fun i ↦ hk i.castSucc)]

/-- No `s`-tuple of integers `> 1` can multiply to `n` when `n` has fewer than `s` prime factors
counted with multiplicity (`n.primeFactorsList.length < s`). -/
theorem factorTuples_eq_empty_of_length_primeFactorsList_lt {s n : ℕ}
    (hs : n.primeFactorsList.length < s) : factorTuples s n = ∅ := by
  ext k
  simp only [mem_factorTuples, Finset.notMem_empty, iff_false]
  rintro ⟨hk, hprod⟩
  have hlen := length_primeFactorsList_prod k hk
  rw [hprod] at hlen
  have hge : ∑ _i : Fin s, 1 ≤ ∑ i : Fin s, (k i).primeFactorsList.length :=
    Finset.sum_le_sum fun i _ ↦
      Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr
        ((Nat.primeFactorsList_ne_nil (k i)).mpr (hk i)))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hge
  omega

/-- Iterated partial Dirichlet convolution power $f^{\star s}$, with `partialDirichletPow f 0 = 0`,
`partialDirichletPow f 1 = f`, and
`partialDirichletPow f (s + 2) = partialDirichletConv (partialDirichletPow f (s + 1)) f`. -/
def partialDirichletPow (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => 0
  | 1 => f
  | s + 2 => partialDirichletConv (partialDirichletPow f (s + 1)) f

@[simp] theorem partialDirichletPow_zero (f : ℕ → ℤ) : partialDirichletPow f 0 = 0 := rfl
@[simp] theorem partialDirichletPow_one (f : ℕ → ℤ) : partialDirichletPow f 1 = f := rfl

theorem partialDirichletPow_add_two (f : ℕ → ℤ) (s : ℕ) :
    partialDirichletPow f (s + 2) = partialDirichletConv (partialDirichletPow f (s + 1)) f := rfl

/-- Recursion step $f^{\star (s + 1)} = f^{\star s} \star f$ for `1 ≤ s`. -/
theorem partialDirichletPow_succ_of_pos {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℤ) :
    partialDirichletPow f (s + 1) = partialDirichletConv (partialDirichletPow f s) f := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  rfl

/-- Expansion of the `s`-th partial Dirichlet power ($s \ge 1$) at `1 < n` as the sum of factor
products over `factorTuples s n`. -/
theorem partialDirichletPow_eq_sum_factorTuples {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℤ) :
    ∀ {n : ℕ}, 1 < n →
      partialDirichletPow f s n = ∑ k ∈ factorTuples s n, ∏ i, f (k i) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  clear hs
  induction m with
  | zero =>
    intro n hn
    rw [partialDirichletPow_one, factorTuples_one_of_one_lt hn, Finset.sum_singleton,
      Fin.prod_univ_one]
  | succ m ih =>
    intro n _
    rw [partialDirichletPow_add_two, partialDirichletConv_def]
    have hcongr :
        ∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
            partialDirichletPow f (m + 1) d * f (n / d) =
          ∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
            (∑ k' ∈ factorTuples (m + 1) d, ∏ i, f (k' i)) * f (n / d) :=
      Finset.sum_congr rfl fun d hd ↦ by rw [ih (Finset.mem_filter.mp hd).2.1]
    rw [hcongr]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ Fin.snoc x.2 (n / x.1)) ?_ ?_ ?_ ?_
    · rintro ⟨d, k'⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors,
        mem_factorTuples] at hx ⊢
      rcases hx with ⟨⟨⟨hdvd, _⟩, hd1, hdn⟩, hk', hprod'⟩
      have hdiv_gt : 1 < n / d := by
        rcases hdvd with ⟨q, rfl⟩
        rw [Nat.mul_div_cancel_left q (by omega)]
        nlinarith
      refine ⟨fun i ↦ Fin.lastCases (by simpa using hdiv_gt) (fun j ↦ by simpa using hk' j) i, ?_⟩
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hprod', Nat.mul_div_cancel' hdvd]
    · rintro ⟨d₁, k₁⟩ hx₁ ⟨d₂, k₂⟩ hx₂ heq
      simp only [Finset.mem_sigma, mem_factorTuples] at hx₁ hx₂
      have hk_eq : k₁ = k₂ := funext fun j ↦ by simpa using congrFun heq j.castSucc
      have hd_eq : d₁ = d₂ := by rw [← hx₁.2.2, hk_eq, hx₂.2.2]
      subst hk_eq hd_eq; rfl
    · intro k hk
      rw [mem_factorTuples] at hk
      rcases hk with ⟨hk_gt, hprod⟩
      let k' : Fin (m + 1) → ℕ := fun j ↦ k j.castSucc
      let d : ℕ := ∏ j : Fin (m + 1), k' j
      have hd_mul : d * k (Fin.last (m + 1)) = n := by
        simpa [d, k'] using (Fin.prod_univ_castSucc k).symm.trans hprod
      have hd_gt : 1 < d := by
        have h0 : 1 < k' 0 := hk_gt (Fin.castSucc 0)
        have hle : k' 0 ≤ d :=
          Finset.single_le_prod (fun j _ ↦ Nat.le_of_lt (hk_gt j.castSucc)) (Finset.mem_univ 0)
        omega
      have hlast_gt : 1 < k (Fin.last (m + 1)) := hk_gt (Fin.last (m + 1))
      have hdiv_eq : n / d = k (Fin.last (m + 1)) := by
        rw [← hd_mul, Nat.mul_div_cancel_left _ (by omega)]
      refine ⟨⟨d, k'⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors, mem_factorTuples]
        exact ⟨⟨⟨⟨k (Fin.last (m + 1)), hd_mul.symm⟩, by omega⟩, hd_gt, by nlinarith⟩,
          fun j ↦ hk_gt j.castSucc, rfl⟩
      · funext i
        exact Fin.lastCases (by simp [hdiv_eq]) (fun j ↦ by simp [k']) i
    · rintro ⟨d, k'⟩ _
      symm
      rw [Fin.prod_univ_castSucc]
      simp

/-- For `2 ≤ s`, the `s`-th partial Dirichlet power equals the sum of factor products over
`strictFactorTuples s n` for every `n`. -/
theorem partialDirichletPow_eq_sum_strictFactorTuples {s : ℕ} (hs : 2 ≤ s) (f : ℕ → ℤ)
    (n : ℕ) :
    partialDirichletPow f s n = ∑ k ∈ strictFactorTuples s n, ∏ i, f (k i) := by
  by_cases hn : 1 < n
  · rw [strictFactorTuples_eq_factorTuples hs n,
      partialDirichletPow_eq_sum_factorTuples (by omega) f hn]
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
    have hemp : strictFactorTuples (m + 2) n = ∅ := by
      ext k
      simp only [mem_strictFactorTuples, Finset.notMem_empty, iff_false]
      rintro ⟨hk, _⟩
      have := hk 0; omega
    have hle : n = 0 ∨ n = 1 := by omega
    rcases hle with rfl | rfl <;> simp [hemp, partialDirichletPow_add_two]

/-- Iterated $N$-step telescoping expansion
$\Pi_n = \sum_{s=1}^N (-1)^{s+1} c^{\star s}_n + (-1)^N (\Pi \star c^{\star N})_n$ for `1 ≤ N` and
`1 < n`. -/
theorem primeCount_eq_sum_partialDirichletPow_add_rem {N n : ℕ} (hN : 1 ≤ N) (hn : 1 < n) :
    (primeCount n : ℤ) =
      (∑ s ∈ Finset.Icc 1 N,
          (-1 : ℤ) ^ (s + 1) * partialDirichletPow (fun k ↦ (magmaCatalan k : ℤ)) s n) +
        (-1 : ℤ) ^ N *
          partialDirichletConv (fun k ↦ (primeCount k : ℤ))
            (partialDirichletPow (fun k ↦ (magmaCatalan k : ℤ)) N) n := by
  let cSeq : ℕ → ℤ := fun k ↦ (magmaCatalan k : ℤ)
  let piSeq : ℕ → ℤ := fun k ↦ (primeCount k : ℤ)
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  clear hN
  induction m with
  | zero =>
    simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, partialDirichletPow_one]
    rw [primeCount_eq_magmaCatalan_sub_partialDirichletConv hn]
    ring
  | succ m ih =>
    rw [ih]
    have hstep :
        partialDirichletConv piSeq (partialDirichletPow cSeq (m + 1)) n =
          partialDirichletPow cSeq (m + 2) n -
            partialDirichletConv piSeq (partialDirichletPow cSeq (m + 2)) n := by
      have hcongr :
          partialDirichletConv piSeq (partialDirichletPow cSeq (m + 1)) n =
            partialDirichletConv (cSeq - partialDirichletConv piSeq cSeq)
              (partialDirichletPow cSeq (m + 1)) n :=
        partialDirichletConv_congr
          (fun d hd1 _ ↦ primeCount_eq_magmaCatalan_sub_partialDirichletConv hd1)
          (fun _ _ _ ↦ rfl)
      rw [hcongr, partialDirichletConv_sub_left]
      simp only [Pi.sub_apply]
      rw [partialDirichletConv_comm cSeq, partialDirichletPow_add_two,
        partialDirichletConv_assoc, partialDirichletConv_comm cSeq, ← partialDirichletPow_add_two]
    have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    dsimp only [cSeq, piSeq] at hstep
    rw [hstep]
    ring

/-- When $N = \Omega(n) = \mathrm{length}(\mathrm{primeFactorsList}(n))$ and `1 < n`, the remainder
convolution $(g \star f^{\star N})_n$ vanishes because `n` cannot be factored into `N + 1` factors
all strictly greater than `1`. -/
theorem partialDirichletConv_partialDirichletPow_eq_zero {n : ℕ} (hn : 1 < n) (g f : ℕ → ℤ) :
    partialDirichletConv g (partialDirichletPow f n.primeFactorsList.length) n = 0 := by
  have hN_pos : 1 ≤ n.primeFactorsList.length :=
    List.length_pos_iff_ne_nil.mpr ((Nat.primeFactorsList_ne_nil n).mpr hn)
  rw [partialDirichletConv_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  rcases hd with ⟨⟨hdvd, _⟩, hd1, hdn⟩
  have hdiv_gt : 1 < n / d := by
    rcases hdvd with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q (by omega)]
    nlinarith
  rw [partialDirichletPow_eq_sum_factorTuples hN_pos f hdiv_gt]
  have hd_om : 1 ≤ d.primeFactorsList.length :=
    List.length_pos_iff_ne_nil.mpr ((Nat.primeFactorsList_ne_nil d).mpr hd1)
  have hperm := Nat.perm_primeFactorsList_mul (by omega : d ≠ 0) (by omega : n / d ≠ 0)
  rw [Nat.mul_div_cancel' hdvd] at hperm
  have hlen := hperm.length_eq
  rw [List.length_append] at hlen
  rw [factorTuples_eq_empty_of_length_primeFactorsList_lt (by omega)]
  simp

/-- Closed-form alternating sum for $\Pi_n$ (`1 < n`, both prime and composite), summing over all
`s`-tuples of factors `> 1` multiplying to `n` for `1 ≤ s ≤ n.primeFactorsList.length`:
$$\Pi_n = \sum_{s=1}^{\Omega(n)} (-1)^{s+1}
  \sum_{\substack{1 < k_1, \dots, k_s \\ k_1 \cdots k_s = n}} c_{k_1} \cdots c_{k_s}.$$ -/
theorem primeCount_eq_altSum_factorTuples {n : ℕ} (hn : 1 < n) :
    (primeCount n : ℤ) =
      ∑ s ∈ Finset.Icc 1 n.primeFactorsList.length,
        (-1 : ℤ) ^ (s + 1) *
          ∑ k ∈ factorTuples s n, ∏ i, (magmaCatalan (k i) : ℤ) := by
  have hN : 1 ≤ n.primeFactorsList.length :=
    List.length_pos_iff_ne_nil.mpr ((Nat.primeFactorsList_ne_nil n).mpr hn)
  rw [primeCount_eq_sum_partialDirichletPow_add_rem hN hn,
    partialDirichletConv_partialDirichletPow_eq_zero hn, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [partialDirichletPow_eq_sum_factorTuples (Finset.mem_Icc.mp hs).1 _ hn]

/-- Closed-form alternating sum for $\Pi_n$ (`1 < n`, both prime and composite) separating the
`s = 1` Catalan term $c_n$ from the proper-factor tuples `1 < k i < n` for `2 ≤ s ≤ Ω(n)`:
$$\Pi_n = c_n + \sum_{s=2}^{\Omega(n)} (-1)^{s+1}
  \sum_{\substack{1 < k_1, \dots, k_s < n \\ k_1 \cdots k_s = n}} c_{k_1} \cdots c_{k_s}.$$ -/
theorem primeCount_eq_magmaCatalan_add_altSum_strictFactorTuples {n : ℕ} (hn : 1 < n) :
    (primeCount n : ℤ) =
      (magmaCatalan n : ℤ) +
        ∑ s ∈ Finset.Icc 2 n.primeFactorsList.length,
          (-1 : ℤ) ^ (s + 1) *
            ∑ k ∈ strictFactorTuples s n, ∏ i, (magmaCatalan (k i) : ℤ) := by
  have hN : 1 ≤ n.primeFactorsList.length :=
    List.length_pos_iff_ne_nil.mpr ((Nat.primeFactorsList_ne_nil n).mpr hn)
  rw [primeCount_eq_altSum_factorTuples hn]
  have hIcc :
      Finset.Icc 1 n.primeFactorsList.length =
        insert 1 (Finset.Icc 2 n.primeFactorsList.length) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  congr 1
  · simp [factorTuples_one_of_one_lt hn]
  · exact Finset.sum_congr rfl fun s hs ↦ by
      rw [strictFactorTuples_eq_factorTuples (Finset.mem_Icc.mp hs).1 n]

/-- Evaluating the literal proper-factor sum starting at `s = 1` (keeping `k i < n` at `s = 1`)
yields `(primeCount n : ℤ) - (magmaCatalan n : ℤ)` for every `1 < n`, missing the `s = 1` term
`magmaCatalan n`. -/
theorem sum_strictFactorTuples_eq_sub {n : ℕ} (hn : 1 < n) :
    (∑ s ∈ Finset.Icc 1 n.primeFactorsList.length,
        ∑ k ∈ strictFactorTuples s n,
          (-1 : ℤ) ^ (s + 1) * ∏ i, (magmaCatalan (k i) : ℤ)) =
      (primeCount n : ℤ) - (magmaCatalan n : ℤ) := by
  have hN : 1 ≤ n.primeFactorsList.length :=
    List.length_pos_iff_ne_nil.mpr ((Nat.primeFactorsList_ne_nil n).mpr hn)
  have hIcc :
      Finset.Icc 1 n.primeFactorsList.length =
        insert 1 (Finset.Icc 2 n.primeFactorsList.length) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), strictFactorTuples_one, Finset.sum_empty, zero_add]
  have hpull :
      (∑ s ∈ Finset.Icc 2 n.primeFactorsList.length,
          ∑ k ∈ strictFactorTuples s n,
            (-1 : ℤ) ^ (s + 1) * ∏ i, (magmaCatalan (k i) : ℤ)) =
        ∑ s ∈ Finset.Icc 2 n.primeFactorsList.length,
          (-1 : ℤ) ^ (s + 1) *
            ∑ k ∈ strictFactorTuples s n, ∏ i, (magmaCatalan (k i) : ℤ) :=
    Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hpull, primeCount_eq_magmaCatalan_add_altSum_strictFactorTuples hn]
  ring

/-- At the composite integer `n = 4`, $\Pi_4 = 4$, whereas the literal proper-factor sum starting
at `s = 1` with `1 < k_i < 4` evaluates to `-1`. -/
theorem literal_prop_3_5_false_at_four :
    ¬ Nat.Prime 4 ∧
      (primeCount 4 : ℤ) = 4 ∧
      (∑ s ∈ Finset.Icc 1 (4 : ℕ).primeFactorsList.length,
          ∑ k ∈ strictFactorTuples s 4,
            (-1 : ℤ) ^ (s + 1) * ∏ i, (magmaCatalan (k i) : ℤ)) = -1 ∧
      (primeCount 4 : ℤ) ≠
        ∑ s ∈ Finset.Icc 1 (4 : ℕ).primeFactorsList.length,
          ∑ k ∈ strictFactorTuples s 4,
            (-1 : ℤ) ^ (s + 1) * ∏ i, (magmaCatalan (k i) : ℤ) := by
  have hp4 : (primeCount 4 : ℤ) = 4 := by
    rw [natCast_primeCount_eq_sub_sum (by decide)]
    have hdiv : (Nat.divisors 4).filter (fun d ↦ 1 < d ∧ d < 4) = {2} := by decide
    have hp2 : primeCount 2 = 1 := by
      rw [primeCount_eq_magmaCatalan_of_prime Nat.prime_two, magmaCatalan_two]
    rw [hdiv, Finset.sum_singleton]
    norm_num [hp2, magmaCatalan_four, magmaCatalan_two]
  have hsum4 :
      (∑ s ∈ Finset.Icc 1 (4 : ℕ).primeFactorsList.length,
          ∑ k ∈ strictFactorTuples s 4,
            (-1 : ℤ) ^ (s + 1) * ∏ i, (magmaCatalan (k i) : ℤ)) = -1 := by
    rw [sum_strictFactorTuples_eq_sub (by decide), hp4, magmaCatalan_four]
    norm_num
  exact ⟨by decide, hp4, hsum4, by omega⟩

end PartialDirichletConvolution


end FreeAddMagma

end Papers.arxiv_2407_17692
