module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anita Pasotti, "More Heffter
   Spaces via finite fields", arXiv:2408.12412, https://arxiv.org/abs/2408.12412. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Buratti and Anita Pasotti,
"More Heffter Spaces via finite fields", arXiv:2408.12412 (v1),
https://arxiv.org/abs/2408.12412. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_12412/README.md.
-/

public import Papers.arxiv_2408_12412.CyclotomicHalfSets

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Explicit Heffter Difference Matrices and Concrete Small Heffter Spaces

Formalization of all concrete examples and displayed Heffter difference matrices in Section 2
(`\section{Heffter spaces via Heffter difference matrices}`, lines 288–495) of Marco Buratti and
Anita Pasotti, *More Heffter Spaces via finite fields* (`arXiv:2408.12412v1`).

## Main declarations

- **Primitive element and cyclotomic membership certificates**: `zmodUnits_mem_zpowers_of_orderOf`,
  `mem_cyclotomicClass_of_pow_eq`, `mem_cyclotomicHalfSetPart_of_pow_eq`.
- **Example over `ZMod 73` (`k = 4`, `g = 5`)**: `zmod73Gen`, `zmod73Gen_generates`,
  `ex73Alpha`, `ex73Matrix`, `ex73LogMatrix`, `ex73Matrix_log_check`,
  `isNormalized_ex73Matrix`, `isSimple_ex73Matrix`, `exists_simple_heffterSpace_zmod73`,
  `not_exists_heffterDiffMatrix_zmod73_std_three`.
- **Example over `ZMod 71` (`k = 5`, `g = 7`)**: `zmod71Gen`, `zmod71Gen_generates`,
  `ex71StandardMatrix`, `isSimple_ex71StandardMatrix`, `ex71Alpha`, `ex71Matrix`,
  `isSimple_ex71Matrix`, `exists_simple_heffterSpace_zmod71`,
  `neg_cyclotomicClass_zmod71_one`, `neg_cyclotomicClass_zmod71_three`,
  `neg_cyclotomicClass_zmod71_one_ne_two`, `cyclotomicHalfSet_zmod71_eq_squares`.
- **Example over `ZMod 109` (`k = 6`, `g = 6`)**: `zmod109Gen`, `zmod109Gen_generates`,
  `ex109StandardMatrix`, `isSimple_ex109StandardMatrix`, `ex109Alpha`, `ex109Matrix`,
  `isSimple_ex109Matrix`, `exists_simple_heffterSpace_zmod109`.
- **Displayed `(V, 6, 6)` matrices (`q = 157, 181, 229, 277`)**: `matrix157`,
  `isSimple_matrix157`, `exists_simple_heffterSpace_zmod157`, `matrix181Printed`,
  `not_isHeffterDiffMatrix_matrix181Printed`, `matrix181Repaired`, `isSimple_matrix181Repaired`,
  `exists_simple_heffterSpace_zmod181`, `matrix229`, `isSimple_matrix229`,
  `exists_simple_heffterSpace_zmod229`, `matrix277`, `isHeffterDiffMatrix_matrix277`,
  `exists_heffterSpace_zmod277`, `exists_simple_heffterSpace_zmod277`.

## Source correspondence

- Example `\label{73}` (`q = 73`, `k = 4`, `(36, 4; 4)` Heffter space and exhaustive
  non-existence of `(V, 4, 3)`), lines 288–384 of `main.tex`.
- Example `\label{71}` (`q = 71`, `k = 5`, `(35, 5; 5)` Heffter space, `W = C^2_0`, and
  line 416 `-C^{10}_1 = C^{10}_6 ≠ C^{10}_2`), lines 387–417.
- Example `\label{109}` (`q = 109`, `k = 6`, `(54, 6; 6)` Heffter space), lines 420–451.
- Displayed `(V, 6, 6)` matrices for `q = 157, 181, 229, 277`, lines 454–494.

## Formalization Notes

- Line 416 of `main.tex` prints `-C^{10}_1 = C^{10}_2` over `ZMod 71` (`g = 7`); the true
  identity is `-C^{10}_1 = C^{10}_6`, proved alongside the disproof `-C^{10}_1 ≠ C^{10}_2`.
- Line 471 of `main.tex` prints `132` at entry `(4, 5)` (0-indexed) of the `q = 181` matrix,
  giving row sum `100 ≠ 0` and `(132 : ZMod 181) ∉ C^{12}_5`; replacing `132` with `32` repairs
  the matrix to a normalized simple `(V, 6, 6)` Heffter difference matrix.
-/

public section

namespace Papers.arxiv_2408_12412

/-! ### 1. Generic helpers for prime-field generators, discrete logs, and simplicity -/

private def zmodUnitOfPos {q : ℕ} [Fact (Nat.Prime q)] (a : ℕ) (ha0 : (a : ZMod q) ≠ 0) :
    (ZMod q)ˣ :=
  Units.mk0 (a : ZMod q) ha0

private lemma zmodUnitOfPos_val {q : ℕ} [Fact (Nat.Prime q)] (a : ℕ) (ha0 : (a : ZMod q) ≠ 0) :
    ((zmodUnitOfPos a ha0 : (ZMod q)ˣ) : ZMod q) = (a : ZMod q) := rfl

private lemma zmodUnit_pow_val {q : ℕ} [Fact (Nat.Prime q)] (g : (ZMod q)ˣ) (e : ℕ) :
    ((g ^ e : (ZMod q)ˣ) : ZMod q) = (g : ZMod q) ^ e :=
  Units.val_pow_eq_pow_val g e

/-- If a unit `g : (ZMod q)ˣ` (for `q` prime) has `orderOf g = q - 1`, then `g` generates
`(ZMod q)ˣ`. -/
theorem zmodUnits_mem_zpowers_of_orderOf {q : ℕ} [Fact (Nat.Prime q)] {g : (ZMod q)ˣ}
    (hord : orderOf g = q - 1) : ∀ x : (ZMod q)ˣ, x ∈ Subgroup.zpowers g := by
  intro x
  have htop : Subgroup.zpowers g = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime Fact.out]
  rw [htop]
  trivial

private lemma mem_of_prime_dvd_list {p : ℕ} (hp : p.Prime) :
    ∀ L : List ℕ, (∀ q ∈ L, q.Prime) → p ∣ L.prod → p ∈ L := by
  intro L hL hdvd
  induction L with
  | nil => exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  | cons q qs ih =>
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with hq | hqs
    · rw [(Nat.prime_dvd_prime_iff_eq hp (hL q (by simp))).mp hq]; simp
    · exact List.mem_cons_of_mem q (ih (fun r hr ↦ hL r (by simp [hr])) hqs)

/-- Certify `orderOf g = q - 1` via `g ^ (q - 1) = 1`, a factorization `factors.prod = q - 1`,
and `g ^ ((q - 1) / p) ≠ 1` for every `p ∈ factors`. -/
private lemma zmodUnits_generates_of_factors {q : ℕ} [Fact (Nat.Prime q)] {g : (ZMod q)ˣ}
    (hpow : (g : ZMod q) ^ (q - 1) = 1) (factors : List ℕ)
    (hprime : ∀ p ∈ factors, p.Prime) (hprod : factors.prod = q - 1)
    (hcheck : ∀ p ∈ factors, (g : ZMod q) ^ ((q - 1) / p) ≠ 1) :
    ∀ x : (ZMod q)ˣ, x ∈ Subgroup.zpowers g := by
  refine zmodUnits_mem_zpowers_of_orderOf ?_
  refine orderOf_eq_of_pow_and_pow_div_prime (Units.ext (by simpa [zmodUnit_pow_val] using hpow))
    fun p hp hdvd ↦ ?_
  intro heq
  apply hcheck p (mem_of_prime_dvd_list hp factors hprime (hprod.symm ▸ hdvd))
  have hval := congrArg Units.val heq
  simpa [zmodUnit_pow_val] using hval

/-- Membership certificate in `cyclotomicClass g m i` via an explicit discrete-log exponent `e`. -/
lemma mem_cyclotomicClass_of_pow_eq {F : Type*} [Field F] [Fintype F] {g : Fˣ} {m i e : ℕ}
    {x : F} (hmod : e % m = i % m) (hpow : (g : F) ^ e = x) :
    x ∈ cyclotomicClass g m i := by
  rw [← hpow, ← Units.val_pow_eq_pow_val]
  exact pow_mem_cyclotomicClass_of_modEq hmod

/-- Membership certificate in `cyclotomicHalfSetPart g k α i` via an exponent `e` for
`x` (if `α i = false`) or `-x` (if `α i = true`). -/
lemma mem_cyclotomicHalfSetPart_of_pow_eq {F : Type*} [Field F] [Fintype F] {g : Fˣ} {k : ℕ}
    {α : Fin k → Bool} {i : Fin k} {x : F} (e : ℕ) (hmod : e % (2 * k) = i.1)
    (hpow : (g : F) ^ e = if α i then -x else x) :
    x ∈ cyclotomicHalfSetPart g k α i := by
  rw [mem_cyclotomicHalfSetPart_iff]
  split_ifs with hα
  · simp only [hα, ↓reduceIte] at hpow
    exact mem_cyclotomicClass_of_pow_eq (hmod.trans (Nat.mod_eq_of_lt (by omega)).symm) hpow
  · simp only [hα, Bool.false_eq_true, ↓reduceIte] at hpow
    exact mem_cyclotomicClass_of_pow_eq (hmod.trans (Nat.mod_eq_of_lt (by omega)).symm) hpow

private lemma isHeffterDiffMatrix_of_logs {q k r : ℕ} [Fact (Nat.Prime q)] (g : (ZMod q)ˣ)
    (α : Fin k → Bool) (B : Matrix (Fin r) (Fin k) (ZMod q))
    (logs : Fin r → Fin k → ℕ)
    (hsum : (List.finRange r).all (fun h ↦ decide (∑ i : Fin k, B h i = 0)) = true)
    (hmod : ∀ (h : Fin r) (i : Fin k), logs h i % (2 * k) = i.1)
    (hpow : ∀ (h : Fin r) (i : Fin k),
      (g : ZMod q) ^ (logs h i) = if α i then -B h i else B h i)
    (hrat : (List.finRange k).all (fun i ↦ (List.finRange k).all (fun j ↦
      if i < j then (List.finRange r).all (fun h₁ ↦ (List.finRange r).all (fun h₂ ↦
        if B h₁ i * B h₂ j = B h₂ i * B h₁ j then decide (h₁ = h₂) else true))
      else true)) = true) :
    IsHeffterDiffMatrix g k r α B := by
  refine ⟨fun h ↦ of_decide_eq_true (List.all_eq_true.mp hsum h (List.mem_finRange h)),
    fun h i ↦ mem_cyclotomicHalfSetPart_of_pow_eq (logs h i) (hmod h i) (hpow h i),
    fun i j hij h₁ h₂ heq ↦ ?_⟩
  have h1 : B h₁ j ≠ 0 := ne_zero_of_mem_cyclotomicHalfSetPart
    (mem_cyclotomicHalfSetPart_of_pow_eq (logs h₁ j) (hmod h₁ j) (hpow h₁ j))
  have h2 : B h₂ j ≠ 0 := ne_zero_of_mem_cyclotomicHalfSetPart
    (mem_cyclotomicHalfSetPart_of_pow_eq (logs h₂ j) (hmod h₂ j) (hpow h₂ j))
  have hmul : B h₁ i * B h₂ j = B h₂ i * B h₁ j := (div_eq_div_iff h1 h2).mp heq
  have hi := List.all_eq_true.mp hrat i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hij hnot] at hj
  have hh₁ := List.all_eq_true.mp hj h₁ (List.mem_finRange h₁)
  have hh₂ := List.all_eq_true.mp hh₁ h₂ (List.mem_finRange h₂)
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmul hnot] at hh₂
  exact of_decide_eq_true hh₂

private lemma isSimple_of_logs {q k r : ℕ} [Fact (Nat.Prime q)] (g : (ZMod q)ˣ)
    (α : Fin k → Bool) (B : Matrix (Fin r) (Fin k) (ZMod q))
    (hB : IsHeffterDiffMatrix g k r α B)
    (hsimp : (List.finRange r).all (fun h ↦
      (List.finRange k).all (fun j₁ ↦ (List.finRange k).all (fun j₂ ↦
        if ∑ i ∈ Finset.Iic j₁, B h i = ∑ i ∈ Finset.Iic j₂, B h i
        then decide (j₁ = j₂) else true))) = true) :
    IsSimpleHeffterDiffMatrix g k r α B := by
  refine ⟨hB, fun h j₁ j₂ heq ↦ ?_⟩
  have hh := List.all_eq_true.mp hsimp h (List.mem_finRange h)
  have hj₁ := List.all_eq_true.mp hh j₁ (List.mem_finRange j₁)
  have hj₂ := List.all_eq_true.mp hj₁ j₂ (List.mem_finRange j₂)
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd heq hnot] at hj₂
  exact of_decide_eq_true hj₂

private lemma exists_simple_heffterSpace_of_diffMatrix {q k r : ℕ} [Fact (Nat.Prime q)]
    (g : (ZMod q)ˣ) (hg : ∀ x : (ZMod q)ˣ, x ∈ Subgroup.zpowers g) (hk : 0 < k)
    (hq : q ≡ 2 * k + 1 [MOD 4 * k]) {α : Fin k → Bool} {B : Matrix (Fin r) (Fin k) (ZMod q)}
    (hSimple : IsSimpleHeffterDiffMatrix g k r α B) :
    ∃ H : HeffterSpace (ZMod q) ((q - 1) / 2) k r, H.IsSimple := by
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  obtain ⟨H, -, -, hHs, -⟩ :=
    exists_heffterSpace_of_heffterDiffMatrix hg hk (by rwa [hcard]) hSimple.1
  exact ⟨{ H with card_points := H.card_points.trans (by rw [hcard]) },
    fun B₀ hB₀ ↦ hHs hSimple B₀ hB₀⟩

private lemma exists_heffterSpace_of_diffMatrix {q k r : ℕ} [Fact (Nat.Prime q)]
    (g : (ZMod q)ˣ) (hg : ∀ x : (ZMod q)ˣ, x ∈ Subgroup.zpowers g) (hk : 0 < k)
    (hq : q ≡ 2 * k + 1 [MOD 4 * k]) {α : Fin k → Bool} {B : Matrix (Fin r) (Fin k) (ZMod q)}
    (hB : IsHeffterDiffMatrix g k r α B) :
    Nonempty (HeffterSpace (ZMod q) ((q - 1) / 2) k r) := by
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  obtain ⟨H, -⟩ := exists_heffterSpace_of_heffterDiffMatrix hg hk (by rwa [hcard]) hB
  exact ⟨{ H with card_points := H.card_points.trans (by rw [hcard]) }⟩

private lemma nat_prime_of_le_sqrt {q B : ℕ} (hq1 : 1 < q) (hsq : q < B * B)
    (hdiv : (List.range B).all (fun m ↦ if 2 ≤ m then decide (¬ m ∣ q) else true) = true) :
    Nat.Prime q := by
  rw [Nat.prime_def_lt']
  refine ⟨hq1, fun m hm _ hdvd ↦ ?_⟩
  have hnot : ∀ k : ℕ, 2 ≤ k → k < B → ¬ k ∣ q := fun k hk2 hkB hk_dvd ↦ by
    have hk_all := List.all_eq_true.mp hdiv k (List.mem_range.mpr hkB)
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hk2 hnot] at hk_all
    exact (of_decide_eq_true hk_all) hk_dvd
  by_cases hmB : m < B
  · exact hnot m hm hmB hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have hkB : k < B := by nlinarith
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
      · have : k = 0 := by omega
        subst this; simp at hk; omega
      · simp at hk; omega
      · exact hk2
    exact hnot k hk2 hkB ⟨m, by rw [hk, mul_comm]⟩

private lemma fin6_partialSums_inj {G : Type*} [AddCommGroup G]
    (e₀ e₁ e₂ e₃ e₄ e₅ : G) (h0 : e₀ ≠ 0) (h1 : e₁ ≠ 0) (h2 : e₂ ≠ 0)
    (h3 : e₃ ≠ 0) (h4 : e₄ ≠ 0) (h5 : e₅ ≠ 0)
    (h01 : e₀ + e₁ ≠ 0) (h12 : e₁ + e₂ ≠ 0) (h23 : e₂ + e₃ ≠ 0)
    (h34 : e₃ + e₄ ≠ 0) (h45 : e₄ + e₅ ≠ 0) (h05 : e₀ + e₅ ≠ 0)
    (h012 : e₀ + e₁ + e₂ ≠ 0) (h123 : e₁ + e₂ + e₃ ≠ 0) (h234 : e₂ + e₃ + e₄ ≠ 0)
    (htot : e₀ + e₁ + e₂ + e₃ + e₄ + e₅ = 0) :
    Function.Injective
      (![e₀, e₀ + e₁, e₀ + e₁ + e₂, e₀ + e₁ + e₂ + e₃,
        e₀ + e₁ + e₂ + e₃ + e₄, e₀ + e₁ + e₂ + e₃ + e₄ + e₅] : Fin 6 → G) := by
  let s : Fin 6 → G :=
    ![e₀, e₀ + e₁, e₀ + e₁ + e₂, e₀ + e₁ + e₂ + e₃,
      e₀ + e₁ + e₂ + e₃ + e₄, e₀ + e₁ + e₂ + e₃ + e₄ + e₅]
  have hne : ∀ i j : Fin 6, i < j → s i ≠ s j := by
    intro i j hij heq
    match i, j with
    | 0, 1 =>
      exact h1 (by have h := congrArg (· - e₀) heq; simpa [s, add_sub_cancel_left] using h.symm)
    | 0, 2 =>
      exact h12 (by
        have h : e₁ + e₂ = (e₀ + e₁ + e₂) - e₀ := by abel
        change e₀ = e₀ + e₁ + e₂ at heq; rw [← heq, sub_self] at h; exact h)
    | 0, 3 =>
      exact h123 (by
        have h : e₁ + e₂ + e₃ = (e₀ + e₁ + e₂ + e₃) - e₀ := by abel
        change e₀ = e₀ + e₁ + e₂ + e₃ at heq; rw [← heq, sub_self] at h; exact h)
    | 0, 4 =>
      exact h05 (by
        have h : e₀ + e₅ = (e₀ + e₁ + e₂ + e₃ + e₄ + e₅) -
            ((e₀ + e₁ + e₂ + e₃ + e₄) - e₀) := by abel
        change e₀ = e₀ + e₁ + e₂ + e₃ + e₄ at heq
        rw [htot, ← heq, sub_self, sub_zero] at h; exact h)
    | 0, 5 => exact h0 (heq.trans htot)
    | 1, 2 =>
      exact h2 (by
        have h : e₂ = (e₀ + e₁ + e₂) - (e₀ + e₁) := by abel
        change e₀ + e₁ = e₀ + e₁ + e₂ at heq; rw [← heq, sub_self] at h; exact h)
    | 1, 3 =>
      exact h23 (by
        have h : e₂ + e₃ = (e₀ + e₁ + e₂ + e₃) - (e₀ + e₁) := by abel
        change e₀ + e₁ = e₀ + e₁ + e₂ + e₃ at heq; rw [← heq, sub_self] at h; exact h)
    | 1, 4 =>
      exact h234 (by
        have h : e₂ + e₃ + e₄ = (e₀ + e₁ + e₂ + e₃ + e₄) - (e₀ + e₁) := by abel
        change e₀ + e₁ = e₀ + e₁ + e₂ + e₃ + e₄ at heq; rw [← heq, sub_self] at h; exact h)
    | 1, 5 => exact h01 (heq.trans htot)
    | 2, 3 =>
      exact h3 (by
        have h : e₃ = (e₀ + e₁ + e₂ + e₃) - (e₀ + e₁ + e₂) := by abel
        change e₀ + e₁ + e₂ = e₀ + e₁ + e₂ + e₃ at heq; rw [← heq, sub_self] at h; exact h)
    | 2, 4 =>
      exact h34 (by
        have h : e₃ + e₄ = (e₀ + e₁ + e₂ + e₃ + e₄) - (e₀ + e₁ + e₂) := by abel
        change e₀ + e₁ + e₂ = e₀ + e₁ + e₂ + e₃ + e₄ at heq; rw [← heq, sub_self] at h; exact h)
    | 2, 5 => exact h012 (heq.trans htot)
    | 3, 4 =>
      exact h4 (by
        have h : e₄ = (e₀ + e₁ + e₂ + e₃ + e₄) - (e₀ + e₁ + e₂ + e₃) := by abel
        change e₀ + e₁ + e₂ + e₃ = e₀ + e₁ + e₂ + e₃ + e₄ at heq
        rw [← heq, sub_self] at h; exact h)
    | 3, 5 =>
      exact h45 (by
        have h : e₄ + e₅ = (e₀ + e₁ + e₂ + e₃ + e₄ + e₅) - (e₀ + e₁ + e₂ + e₃) := by abel
        change e₀ + e₁ + e₂ + e₃ = e₀ + e₁ + e₂ + e₃ + e₄ + e₅ at heq
        rw [← heq, sub_self] at h; exact h)
    | 4, 5 =>
      exact h5 (by
        have h : e₅ = (e₀ + e₁ + e₂ + e₃ + e₄ + e₅) - (e₀ + e₁ + e₂ + e₃ + e₄) := by abel
        change e₀ + e₁ + e₂ + e₃ + e₄ = e₀ + e₁ + e₂ + e₃ + e₄ + e₅ at heq
        rw [← heq, sub_self] at h; exact h)
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 =>
      exact absurd hij (by decide)
  intro j₁ j₂ heq
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd heq (hne j₁ j₂ hlt)
  · rfl
  · exact absurd heq.symm (hne j₂ j₁ hgt)

/-- Every zero-sum `6`-element subset `B` of a half-set `V` in any abelian group `G` admits a
simple ordering (`HalfSet.IsSimpleBlock B`). -/
private lemma isSimpleBlock_card_six {G : Type*} [AddCommGroup G] {V B : Finset G}
    (hV : HalfSet.IsHalfSet V) (hBV : (B : Set G) ⊆ (V : Set G)) (hcard : B.card = 6)
    (hsum : ∑ x ∈ B, x = 0) : HalfSet.IsSimpleBlock B := by
  classical
  have h0B : (0 : G) ∉ B := fun h0 ↦ hV.zero_notMem (hBV h0)
  have hnegB : ∀ x ∈ B, ∀ y ∈ B, x + y ≠ 0 := fun x hx y hy ↦
    hV.add_ne_zero_of_mem (hBV hx) (hBV hy)
  obtain ⟨S, hSB, hScard, hSsum⟩ : ∃ S ⊆ B, S.card = 3 ∧ ∑ x ∈ S, x ≠ 0 := by
    by_contra hnone; push Not at hnone
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have hsub2 : ({a, b} : Finset G) ⊆ B :=
      Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    have hcard4 : 4 ≤ (B \ {a, b}).card := by
      rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hab]; omega
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp (by omega : 1 < (B \ {a, b}).card)
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
    have hsc := hnone (insert c {a, b}) (Finset.insert_subset_iff.mpr ⟨hc.1, hsub2⟩)
      (by rw [Finset.card_insert_of_notMem (by simp [hc.2]), Finset.card_pair hab])
    have hsd := hnone (insert d {a, b}) (Finset.insert_subset_iff.mpr ⟨hd.1, hsub2⟩)
      (by rw [Finset.card_insert_of_notMem (by simp [hd.2]), Finset.card_pair hab])
    rw [Finset.sum_insert (by simp [hc.2])] at hsc
    rw [Finset.sum_insert (by simp [hd.2])] at hsd
    exact hcd (add_right_cancel (hsc.trans hsd.symm))
  let T := B \ S
  have hTcard : T.card = 3 := by rw [Finset.card_sdiff_of_subset hSB, hcard, hScard]
  have hST_sum : ∑ x ∈ S, x + ∑ x ∈ T, x = 0 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSB, hsum]
  obtain ⟨e₃, he₃⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hS0_pos : 0 < (S.erase (∑ x ∈ S, x + e₃)).card := by
    by_cases hm : ∑ x ∈ S, x + e₃ ∈ S
    · rw [Finset.card_erase_of_mem hm, hScard]; omega
    · rw [Finset.erase_eq_self.mpr hm, hScard]; omega
  obtain ⟨e₀, he₀_er⟩ := Finset.card_pos.mp hS0_pos
  have he₀ : e₀ ∈ S := Finset.mem_of_mem_erase he₀_er
  have he₀_ne : e₀ ≠ ∑ x ∈ S, x + e₃ := (Finset.mem_erase.mp he₀_er).1
  obtain ⟨e₁, e₂, he₁₂, hSe₀⟩ :=
    Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem he₀, hScard])
  have hS_eq : S = {e₀, e₁, e₂} := by rw [← Finset.insert_erase he₀, hSe₀]
  have he₁ : e₁ ∈ S := Finset.mem_of_mem_erase (hSe₀ ▸ Finset.mem_insert_self _ _)
  have he₂ : e₂ ∈ S :=
    Finset.mem_of_mem_erase (hSe₀ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have he₀_not : e₀ ∉ ({e₁, e₂} : Finset G) := by
    rw [← hSe₀]; exact Finset.notMem_erase e₀ S
  have hT_e3_card : (T.erase e₃).card = 2 := by rw [Finset.card_erase_of_mem he₃, hTcard]
  have hT_e5_pos : 0 < ((T.erase e₃).erase (e₂ - ∑ x ∈ S, x)).card := by
    by_cases hm : e₂ - ∑ x ∈ S, x ∈ T.erase e₃
    · rw [Finset.card_erase_of_mem hm, hT_e3_card]; omega
    · rw [Finset.erase_eq_self.mpr hm, hT_e3_card]; omega
  obtain ⟨e₅, he₅_er⟩ := Finset.card_pos.mp hT_e5_pos
  have he₅_ne : e₅ ≠ e₂ - ∑ x ∈ S, x := (Finset.mem_erase.mp he₅_er).1
  have he₅_3 : e₅ ∈ T.erase e₃ := Finset.mem_of_mem_erase he₅_er
  have he₅ : e₅ ∈ T := Finset.mem_of_mem_erase he₅_3
  obtain ⟨e₄, he₄_eq⟩ :=
    Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem he₅_3, hT_e3_card])
  have he₄ : e₄ ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
    (he₄_eq ▸ Finset.mem_singleton_self e₄))
  have hT_eq : T = {e₃, e₄, e₅} := by
    have ht : T.erase e₃ = {e₅, e₄} := by rw [← Finset.insert_erase he₅_3, he₄_eq]
    rw [← Finset.insert_erase he₃, ht]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have he₃_not : e₃ ∉ ({e₄, e₅} : Finset G) := by
    have h1 : e₃ ∉ T.erase e₃ := Finset.notMem_erase e₃ T
    have ht : T.erase e₃ = {e₅, e₄} := by rw [← Finset.insert_erase he₅_3, he₄_eq]
    rw [ht] at h1; simpa [or_comm] using h1
  have he₄₅ : e₄ ≠ e₅ := fun h ↦ Finset.notMem_erase e₄ (T.erase e₃)
    (by subst h; exact he₄_eq ▸ Finset.mem_singleton_self e₄)
  have hSsum_eq : ∑ x ∈ S, x = e₀ + e₁ + e₂ := by
    rw [hS_eq, Finset.sum_insert he₀_not, Finset.sum_pair he₁₂, add_assoc]
  have hTsum_eq : ∑ x ∈ T, x = e₃ + e₄ + e₅ := by
    rw [hT_eq, Finset.sum_insert he₃_not, Finset.sum_pair he₄₅, add_assoc]
  let e : Fin 6 → G := ![e₀, e₁, e₂, e₃, e₄, e₅]
  have himg : Finset.univ.image e = B := by
    rw [← Finset.union_sdiff_of_subset hSB]
    change Finset.univ.image e = S ∪ T
    rw [hS_eq, hT_eq]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, e]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
  have hinj : Function.Injective e := fun x y hxy ↦
    Finset.card_image_iff.mp (by rw [himg, hcard, Finset.card_univ, Fintype.card_fin])
      (Finset.mem_coe.mpr (Finset.mem_univ x)) (Finset.mem_coe.mpr (Finset.mem_univ y)) hxy
  have hrange : Set.range e = (B : Set G) := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, himg]
  have he0B : e₀ ∈ B := hSB he₀
  have he1B : e₁ ∈ B := hSB he₁
  have he2B : e₂ ∈ B := hSB he₂
  have he3B : e₃ ∈ B := Finset.sdiff_subset he₃
  have he4B : e₄ ∈ B := Finset.sdiff_subset he₄
  have he5B : e₅ ∈ B := Finset.sdiff_subset he₅
  have h012 : e₀ + e₁ + e₂ ≠ 0 := hSsum_eq ▸ hSsum
  have h123 : e₁ + e₂ + e₃ ≠ 0 := fun h ↦ he₀_ne <| by
    rw [hSsum_eq]
    calc e₀ = e₀ + (e₁ + e₂ + e₃) := by rw [h, add_zero]
      _ = (e₀ + e₁ + e₂) + e₃ := by abel
  have h234 : e₂ + e₃ + e₄ ≠ 0 := fun h ↦ he₅_ne <| by
    have hTsum : ∑ x ∈ T, x = -∑ x ∈ S, x := eq_neg_of_add_eq_zero_right hST_sum
    have hsumT : e₃ + e₄ + e₅ = -∑ x ∈ S, x := hTsum_eq ▸ hTsum
    calc e₅ = (e₃ + e₄ + e₅) - (e₃ + e₄) := by abel
      _ = -(∑ x ∈ S, x) - (e₃ + e₄) := by rw [hsumT]
      _ = e₂ - ∑ x ∈ S, x - (e₂ + e₃ + e₄) := by abel
      _ = e₂ - ∑ x ∈ S, x := by rw [h, sub_zero]
  have htot : e₀ + e₁ + e₂ + e₃ + e₄ + e₅ = 0 := by
    calc e₀ + e₁ + e₂ + e₃ + e₄ + e₅ = ∑ x ∈ S, x + ∑ x ∈ T, x := by
          rw [hSsum_eq, hTsum_eq]; abel
      _ = 0 := hST_sum
  have hs : (fun j : Fin 6 ↦ ∑ i ∈ Finset.Iic j, e i) =
      ![e₀, e₀ + e₁, e₀ + e₁ + e₂, e₀ + e₁ + e₂ + e₃,
        e₀ + e₁ + e₂ + e₃ + e₄, e₀ + e₁ + e₂ + e₃ + e₄ + e₅] := by
    ext j
    match j with
    | 0 => rw [show (Finset.Iic (0 : Fin 6)) = {0} by decide, Finset.sum_singleton]; rfl
    | 1 =>
      rw [show (Finset.Iic (1 : Fin 6)) = {0, 1} by decide, Finset.sum_pair (by decide)]; rfl
    | 2 =>
      rw [show (Finset.Iic (2 : Fin 6)) = {0, 1, 2} by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; simp [e, add_assoc]
    | 3 =>
      rw [show (Finset.Iic (3 : Fin 6)) = {0, 1, 2, 3} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]; simp [e, add_assoc]
    | 4 =>
      rw [show (Finset.Iic (4 : Fin 6)) = {0, 1, 2, 3, 4} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; simp [e, add_assoc]
    | 5 =>
      rw [show (Finset.Iic (5 : Fin 6)) = Finset.univ by decide, Fin.sum_univ_six]
      simp [e, add_assoc]
  have hpart : Function.Injective fun j : Fin 6 ↦ ∑ i ∈ Finset.Iic j, e i := by
    rw [hs]
    exact fin6_partialSums_inj e₀ e₁ e₂ e₃ e₄ e₅
      (fun h ↦ h0B (h ▸ he0B)) (fun h ↦ h0B (h ▸ he1B)) (fun h ↦ h0B (h ▸ he2B))
      (fun h ↦ h0B (h ▸ he3B)) (fun h ↦ h0B (h ▸ he4B)) (fun h ↦ h0B (h ▸ he5B))
      (hnegB _ he0B _ he1B) (hnegB _ he1B _ he2B) (hnegB _ he2B _ he3B)
      (hnegB _ he3B _ he4B) (hnegB _ he4B _ he5B) (hnegB _ he0B _ he5B)
      h012 h123 h234 htot
  exact (HalfSet.isSimpleBlock_iff_of_card_eq hcard).mpr ⟨e, hinj, hrange, hpart⟩

/-! ### 2. Example over `ZMod 73` (`k = 4`, `g = 5`) -/

/-- Primality fact for `73`, scoped to `Papers.arxiv_2408_12412`. -/
scoped instance instFactPrime73 : Fact (Nat.Prime 73) :=
  ⟨nat_prime_of_le_sqrt (q := 73) (B := 9) (by decide) (by decide) (by decide)⟩

/-- Primitive element `g = 5` in `(ZMod 73)ˣ`. -/
def zmod73Gen : (ZMod 73)ˣ := zmodUnitOfPos 5 (by decide)

/-- `zmod73Gen = 5` generates `(ZMod 73)ˣ`. -/
theorem zmod73Gen_generates : ∀ x : (ZMod 73)ˣ, x ∈ Subgroup.zpowers zmod73Gen :=
  zmodUnits_generates_of_factors (by decide) [2, 2, 2, 3, 3]
    (by decide) rfl (by decide)

/-- Sign pattern `α = ![false, true, false, false]` for the `(W, 4, 4)` matrix over `ZMod 73`. -/
def ex73Alpha : Fin 4 → Bool := ![false, true, false, false]

/-- Explicit normalized `4 × 4` Heffter difference matrix over `ZMod 73`. -/
def ex73Matrix : Matrix (Fin 4) (Fin 4) (ZMod 73) :=
  Matrix.of fun
    | 0 => ![1, 68, 25, 52]
    | 1 => ![1, 53, 49, 43]
    | 2 => ![1, 33, 50, 62]
    | 3 => ![1, 59, 35, 51]

/-- Discrete logarithm matrix `ϕ(B)` modulo `72` relative to `g = 5` over `ZMod 73`. -/
def ex73LogMatrix : Matrix (Fin 4) (Fin 4) (ZMod 72) :=
  Matrix.of fun
    | 0 => ![0, 37, 2, 3]
    | 1 => ![0, 53, 66, 51]
    | 2 => ![0, 61, 10, 19]
    | 3 => ![0, 5, 34, 27]

/-- Verification that `(5 : ZMod 73) ^ (ex73LogMatrix h i).val = ex73Matrix h i` and the pairwise
column differences match the displayed values modulo `72`. -/
theorem ex73Matrix_log_check :
    (∀ (h i : Fin 4), (5 : ZMod 73) ^ (ex73LogMatrix h i).val = ex73Matrix h i) ∧
      (fun h : Fin 4 ↦ ex73LogMatrix h 1 - ex73LogMatrix h 2) = ![35, 59, 51, 43] ∧
      (fun h : Fin 4 ↦ ex73LogMatrix h 1 - ex73LogMatrix h 3) = ![34, 2, 42, 50] ∧
      (fun h : Fin 4 ↦ ex73LogMatrix h 2 - ex73LogMatrix h 3) = ![71, 15, 63, 7] := by
  refine ⟨fun h i ↦ by fin_cases h <;> fin_cases i <;> decide, ?_, ?_, ?_⟩ <;>
    ext h <;> fin_cases h <;> decide

/-- `ex73Matrix` is a normalized `(W, 4, 4)` Heffter difference matrix over `ZMod 73`. -/
theorem isNormalized_ex73Matrix :
    IsNormalizedHeffterDiffMatrix zmod73Gen 4 4 ex73Alpha ex73Matrix := by
  refine ⟨isHeffterDiffMatrix_of_logs zmod73Gen ex73Alpha ex73Matrix
    (fun h i ↦ if ex73Alpha i then (ex73LogMatrix h i).val + 36 else (ex73LogMatrix h i).val)
    (by decide) (by decide) ?_ (by decide), by decide, rfl, by decide⟩
  intro h i
  change (5 : ZMod 73) ^ (if ex73Alpha i then (ex73LogMatrix h i).val + 36
      else (ex73LogMatrix h i).val) =
    if ex73Alpha i then -ex73Matrix h i else ex73Matrix h i
  fin_cases i
  · exact ex73Matrix_log_check.1 h 0
  · change (5 : ZMod 73) ^ ((ex73LogMatrix h 1).val + 36) = -ex73Matrix h 1
    rw [pow_add, show (5 : ZMod 73) ^ 36 = -1 by decide, mul_neg_one, ex73Matrix_log_check.1 h 1]
  · exact ex73Matrix_log_check.1 h 2
  · exact ex73Matrix_log_check.1 h 3

/-- `ex73Matrix` is a simple `(W, 4, 4)` Heffter difference matrix over `ZMod 73`. -/
theorem isSimple_ex73Matrix :
    IsSimpleHeffterDiffMatrix zmod73Gen 4 4 ex73Alpha ex73Matrix :=
  isSimple_of_logs zmod73Gen ex73Alpha ex73Matrix isNormalized_ex73Matrix.1 (by decide)

/-- Existence of a simple `(36, 4; 4)` Heffter space over `ZMod 73`. -/
theorem exists_simple_heffterSpace_zmod73 :
    ∃ H : HeffterSpace (ZMod 73) 36 4 4, H.IsSimple :=
  exists_simple_heffterSpace_of_diffMatrix zmod73Gen zmod73Gen_generates (by omega) rfl
    isSimple_ex73Matrix

/-- Exhaustive non-existence of a `(V, 4, 3)` Heffter difference matrix over `ZMod 73` for the
standard cyclotomic half-set `V` and generator `g = 5`. -/
theorem not_exists_heffterDiffMatrix_zmod73_std_three :
    ¬ ∃ B : Matrix (Fin 3) (Fin 4) (ZMod 73),
      IsHeffterDiffMatrix zmod73Gen 4 3 (fun _ ↦ false) B := by
  rintro ⟨B, hB⟩
  have hnorm := isNormalizedHeffterDiffMatrix_normalize hB (by omega : 1 ≤ 4) rfl
  let B' := normalizeHeffterDiffMatrix (by omega : 1 ≤ 4) B
  have hB' : IsHeffterDiffMatrix zmod73Gen 4 3 (fun _ ↦ false) B' := hnorm.1
  have hB'0 : ∀ h : Fin 3, B' h 0 = 1 := fun h ↦ hnorm.2.2.2 h
  let C1 : List (ZMod 73) := [5, 7, 10, 14, 20, 28, 39, 40, 56]
  let C2 : List (ZMod 73) := [25, 27, 35, 49, 50, 54, 61, 67, 70]
  let C3 : List (ZMod 73) := [13, 26, 29, 31, 43, 51, 52, 58, 62]
  have hpow8 : ∀ (x : ZMod 73) (i : ℕ), x ∈ cyclotomicClass zmod73Gen 8 i →
      x ^ 9 = (5 : ZMod 73) ^ (9 * i) := by
    intro x i hx
    obtain ⟨u, hu, rfl⟩ := mem_cyclotomicClass_iff.mp hx
    obtain ⟨v, rfl⟩ := mem_cyclotomicSubgroup_iff.mp hu
    have h72 : (v : (ZMod 73)ˣ) ^ 72 = 1 := by
      have hc : Fintype.card (ZMod 73)ˣ = 72 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
      exact hc ▸ pow_card_eq_one
    calc (((zmod73Gen ^ i * v ^ 8 : (ZMod 73)ˣ) : ZMod 73)) ^ 9
        = ((zmod73Gen ^ i : (ZMod 73)ˣ) : ZMod 73) ^ 9 *
            (((v ^ 8 : (ZMod 73)ˣ) : ZMod 73) ^ 9) := by push_cast; ring
      _ = (5 : ZMod 73) ^ (9 * i) * ((v ^ 72 : (ZMod 73)ˣ) : ZMod 73) := by
          rw [zmodUnit_pow_val, zmod73Gen, zmodUnitOfPos_val, ← pow_mul, mul_comm i 9,
            ← Units.val_pow_eq_pow_val, ← pow_mul]; rfl
      _ = (5 : ZMod 73) ^ (9 * i) := by rw [h72, Units.val_one, mul_one]
  have hmem_of_pow : ∀ (e : ℕ) (L : List (ZMod 73)),
      ((List.range 73).all fun n ↦
        if (n : ZMod 73) ^ 9 = (5 : ZMod 73) ^ e then decide ((n : ZMod 73) ∈ L) else true) =
        true →
      ∀ x : ZMod 73, x ^ 9 = (5 : ZMod 73) ^ e → x ∈ L := by
    intro e L hall x hx
    have h1 := List.all_eq_true.mp hall x.val (List.mem_range.mpr x.val_lt)
    have hcast : (x.val : ZMod 73) = x := ZMod.natCast_zmod_val x
    rw [hcast] at h1
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot] at h1
    exact of_decide_eq_true h1
  have hC1 : ∀ x ∈ cyclotomicClass zmod73Gen 8 1, x ∈ C1 := fun x hx ↦
    hmem_of_pow 9 C1 (by decide) x (hpow8 x 1 hx)
  have hC2 : ∀ x ∈ cyclotomicClass zmod73Gen 8 2, x ∈ C2 := fun x hx ↦
    hmem_of_pow 18 C2 (by decide) x (hpow8 x 2 hx)
  have hC3 : ∀ x ∈ cyclotomicClass zmod73Gen 8 3, x ∈ C3 := fun x hx ↦
    hmem_of_pow 27 C3 (by decide) x (hpow8 x 3 hx)
  let cands : List (ZMod 73 × ZMod 73 × ZMod 73) :=
    C1.flatMap fun b₁ ↦ C2.filterMap fun b₂ ↦
      let b₃ := -(1 + b₁ + b₂)
      if b₃ ∈ C3 then some (b₁, b₂, b₃) else none
  let candsList : List (ZMod 73 × ZMod 73 × ZMod 73) :=
    [(5, 54, 13), (10, 49, 13), (14, 27, 31), (20, 67, 58),
      (39, 54, 52), (40, 54, 51), (56, 27, 62)]
  have hcands : cands = candsList := by decide
  have hrow_in : ∀ h : Fin 3, (B' h 1, B' h 2, B' h 3) ∈ candsList := by
    intro h
    rw [← hcands]
    have hb1 : B' h 1 ∈ C1 :=
      hC1 _ ((cyclotomicHalfSetPart_false (g := zmod73Gen) (k := 4) (α := fun _ ↦ false)
        (i := 1) rfl) ▸ hB'.entry_mem_part h 1)
    have hb2 : B' h 2 ∈ C2 :=
      hC2 _ ((cyclotomicHalfSetPart_false (g := zmod73Gen) (k := 4) (α := fun _ ↦ false)
        (i := 2) rfl) ▸ hB'.entry_mem_part h 2)
    have hb3 : B' h 3 ∈ C3 :=
      hC3 _ ((cyclotomicHalfSetPart_false (g := zmod73Gen) (k := 4) (α := fun _ ↦ false)
        (i := 3) rfl) ▸ hB'.entry_mem_part h 3)
    have hsum : 1 + B' h 1 + B' h 2 + B' h 3 = 0 := by
      have hs := hB'.row_sum_eq_zero h
      rw [Fin.sum_univ_four, hB'0 h] at hs
      simpa [add_assoc] using hs
    have hb3_eq : B' h 3 = -(1 + B' h 1 + B' h 2) := eq_neg_of_add_eq_zero_right hsum
    rw [List.mem_flatMap]
    refine ⟨B' h 1, hb1, List.mem_filterMap.mpr ⟨B' h 2, hb2, ?_⟩⟩
    have hite : (if B' h 3 ∈ C3 then some (B' h 1, B' h 2, B' h 3) else none) =
        some (B' h 1, B' h 2, B' h 3) := ite_eq_left_iff.mpr fun hnot ↦ absurd hb3 hnot
    exact hb3_eq ▸ hite
  have hcompat : ∀ (h₁ h₂ : Fin 3), h₁ ≠ h₂ →
      let r₁ := (B' h₁ 1, B' h₁ 2, B' h₁ 3)
      let r₂ := (B' h₂ 1, B' h₂ 2, B' h₂ 3)
      r₁.1 ≠ r₂.1 ∧ r₁.2.1 ≠ r₂.2.1 ∧ r₁.2.2 ≠ r₂.2.2 ∧
        r₁.1 * r₂.2.1 ≠ r₂.1 * r₁.2.1 ∧ r₁.1 * r₂.2.2 ≠ r₂.1 * r₁.2.2 ∧
        r₁.2.1 * r₂.2.2 ≠ r₂.2.1 * r₁.2.2 := by
    intro h₁ h₂ hne
    have h01 : B' h₁ 1 ≠ B' h₂ 1 := fun heq ↦ hne <| hB'.2.2 (by decide : (0 : Fin 4) < 1) <| by
      dsimp only; rw [hB'0 h₁, hB'0 h₂, heq]
    have h02 : B' h₁ 2 ≠ B' h₂ 2 := fun heq ↦ hne <| hB'.2.2 (by decide : (0 : Fin 4) < 2) <| by
      dsimp only; rw [hB'0 h₁, hB'0 h₂, heq]
    have h03 : B' h₁ 3 ≠ B' h₂ 3 := fun heq ↦ hne <| hB'.2.2 (by decide : (0 : Fin 4) < 3) <| by
      dsimp only; rw [hB'0 h₁, hB'0 h₂, heq]
    have h12 : B' h₁ 1 * B' h₂ 2 ≠ B' h₂ 1 * B' h₁ 2 := fun heq ↦ hne <|
      hB'.2.2 (by decide : (1 : Fin 4) < 2)
        ((div_eq_div_iff (hB'.entry_ne_zero h₁ 2) (hB'.entry_ne_zero h₂ 2)).mpr heq)
    have h13 : B' h₁ 1 * B' h₂ 3 ≠ B' h₂ 1 * B' h₁ 3 := fun heq ↦ hne <|
      hB'.2.2 (by decide : (1 : Fin 4) < 3)
        ((div_eq_div_iff (hB'.entry_ne_zero h₁ 3) (hB'.entry_ne_zero h₂ 3)).mpr heq)
    have h23 : B' h₁ 2 * B' h₂ 3 ≠ B' h₂ 2 * B' h₁ 3 := fun heq ↦ hne <|
      hB'.2.2 (by decide : (2 : Fin 4) < 3)
        ((div_eq_div_iff (hB'.entry_ne_zero h₁ 3) (hB'.entry_ne_zero h₂ 3)).mpr heq)
    exact ⟨h01, h02, h03, h12, h13, h23⟩
  let compatB : (ZMod 73 × ZMod 73 × ZMod 73) → (ZMod 73 × ZMod 73 × ZMod 73) → Bool :=
    fun r₁ r₂ ↦
      decide (r₁.1 ≠ r₂.1 ∧ r₁.2.1 ≠ r₂.2.1 ∧ r₁.2.2 ≠ r₂.2.2 ∧
        r₁.1 * r₂.2.1 ≠ r₂.1 * r₁.2.1 ∧ r₁.1 * r₂.2.2 ≠ r₂.1 * r₁.2.2 ∧
        r₁.2.1 * r₂.2.2 ≠ r₂.2.1 * r₁.2.2)
  have hno_tri : (candsList.all fun a ↦ candsList.all fun b ↦
      if compatB a b then candsList.all fun c ↦ !(compatB a c && compatB b c)
      else true) = true := by decide
  have hc01 : compatB (B' 0 1, B' 0 2, B' 0 3) (B' 1 1, B' 1 2, B' 1 3) = true :=
    decide_eq_true (hcompat 0 1 (by decide))
  have hc02 : compatB (B' 0 1, B' 0 2, B' 0 3) (B' 2 1, B' 2 2, B' 2 3) = true :=
    decide_eq_true (hcompat 0 2 (by decide))
  have hc12 : compatB (B' 1 1, B' 1 2, B' 1 3) (B' 2 1, B' 2 2, B' 2 3) = true :=
    decide_eq_true (hcompat 1 2 (by decide))
  have ha := List.all_eq_true.mp hno_tri _ (hrow_in 0)
  have hb := List.all_eq_true.mp ha _ (hrow_in 1)
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hc01 hnot] at hb
  have hc := List.all_eq_true.mp hb _ (hrow_in 2)
  rw [hc02, hc12] at hc
  exact absurd hc (by decide)

/-! ### 3. Example over `ZMod 71` (`k = 5`, `g = 7`) -/

/-- Primality fact for `71`, scoped to `Papers.arxiv_2408_12412`. -/
scoped instance instFactPrime71 : Fact (Nat.Prime 71) :=
  ⟨nat_prime_of_le_sqrt (q := 71) (B := 9) (by decide) (by decide) (by decide)⟩

/-- Primitive element `g = 7` in `(ZMod 71)ˣ`. -/
def zmod71Gen : (ZMod 71)ˣ := zmodUnitOfPos 7 (by decide)

/-- `zmod71Gen = 7` generates `(ZMod 71)ˣ`. -/
theorem zmod71Gen_generates : ∀ x : (ZMod 71)ˣ, x ∈ Subgroup.zpowers zmod71Gen :=
  zmodUnits_generates_of_factors (by decide) [2, 5, 7]
    (by decide) rfl (by decide)

/-- Explicit normalized `3 × 5` Heffter difference matrix over `ZMod 71` on standard `V`. -/
def ex71StandardMatrix : Matrix (Fin 3) (Fin 5) (ZMod 71) :=
  Matrix.of fun
    | 0 => ![1, 7, 38, 42, 54]
    | 1 => ![1, 46, 9, 28, 58]
    | 2 => ![1, 52, 6, 59, 24]

private def ex71StandardLogs : Fin 3 → Fin 5 → ℕ
  | 0 => ![0, 1, 22, 33, 14]
  | 1 => ![0, 21, 52, 13, 4]
  | 2 => ![0, 51, 32, 3, 44]

/-- `ex71StandardMatrix` is a normalized simple `(V, 5, 3)` Heffter difference matrix over
`ZMod 71`. -/
theorem isSimple_ex71StandardMatrix :
    IsSimpleHeffterDiffMatrix zmod71Gen 5 3 (fun _ ↦ false) ex71StandardMatrix ∧
      IsNormalizedHeffterDiffMatrix zmod71Gen 5 3 (fun _ ↦ false) ex71StandardMatrix := by
  have hB : IsHeffterDiffMatrix zmod71Gen 5 3 (fun _ ↦ false) ex71StandardMatrix :=
    isHeffterDiffMatrix_of_logs zmod71Gen (fun _ ↦ false) ex71StandardMatrix ex71StandardLogs
      (by decide) (by decide) (fun h i ↦ by fin_cases h <;> fin_cases i <;> decide) (by decide)
  exact ⟨isSimple_of_logs zmod71Gen (fun _ ↦ false) ex71StandardMatrix hB (by decide),
    hB, by omega, rfl, by decide⟩

/-- Sign pattern `α = ![false, true, false, true, false]` for the `(W, 5, 5)` matrix over
`ZMod 71`. -/
def ex71Alpha : Fin 5 → Bool := ![false, true, false, true, false]

/-- Explicit normalized `5 × 5` Heffter difference matrix over `ZMod 71`. -/
def ex71Matrix : Matrix (Fin 5) (Fin 5) (ZMod 71) :=
  Matrix.of fun
    | 0 => ![1, 25, 49, 43, 24]
    | 1 => ![1, 60, 38, 27, 16]
    | 2 => ![1, 19, 50, 18, 54]
    | 3 => ![1, 3, 4, 5, 58]
    | 4 => ![1, 40, 57, 29, 15]

private def ex71Logs : Fin 5 → Fin 5 → ℕ
  | 0 => ![0, 21, 2, 13, 44]
  | 1 => ![0, 31, 22, 43, 24]
  | 2 => ![0, 51, 62, 23, 14]
  | 3 => ![0, 61, 12, 63, 4]
  | 4 => ![0, 11, 42, 33, 54]

/-- `ex71Matrix` is a normalized simple `(W, 5, 5)` Heffter difference matrix over `ZMod 71`. -/
theorem isSimple_ex71Matrix :
    IsSimpleHeffterDiffMatrix zmod71Gen 5 5 ex71Alpha ex71Matrix ∧
      IsNormalizedHeffterDiffMatrix zmod71Gen 5 5 ex71Alpha ex71Matrix := by
  have hB : IsHeffterDiffMatrix zmod71Gen 5 5 ex71Alpha ex71Matrix :=
    isHeffterDiffMatrix_of_logs zmod71Gen ex71Alpha ex71Matrix ex71Logs
      (by decide) (by decide) (fun h i ↦ by fin_cases h <;> fin_cases i <;> decide) (by decide)
  exact ⟨isSimple_of_logs zmod71Gen ex71Alpha ex71Matrix hB (by decide),
    hB, by omega, rfl, by decide⟩

/-- Existence of a simple `(35, 5; 5)` Heffter space over `ZMod 71`. -/
theorem exists_simple_heffterSpace_zmod71 :
    ∃ H : HeffterSpace (ZMod 71) 35 5 5, H.IsSimple :=
  exists_simple_heffterSpace_of_diffMatrix zmod71Gen zmod71Gen_generates (by omega) rfl
    isSimple_ex71Matrix.1

/-- Over `ZMod 71`, `-C^{10}_1 = C^{10}_6`. -/
theorem neg_cyclotomicClass_zmod71_one :
    (cyclotomicClass zmod71Gen 10 1).image Neg.neg = cyclotomicClass zmod71Gen 10 6 :=
  neg_cyclotomicClass_eq zmod71Gen_generates (by omega : 0 < 5)
    (by rw [ZMod.card]; decide) 1

/-- Over `ZMod 71`, `-C^{10}_3 = C^{10}_8`. -/
theorem neg_cyclotomicClass_zmod71_three :
    (cyclotomicClass zmod71Gen 10 3).image Neg.neg = cyclotomicClass zmod71Gen 10 8 :=
  neg_cyclotomicClass_eq zmod71Gen_generates (by omega : 0 < 5)
    (by rw [ZMod.card]; decide) 3

/-- Errata counterexample: over `ZMod 71` (`g = 7`), `-C^{10}_1` does not equal `C^{10}_2`. -/
theorem neg_cyclotomicClass_zmod71_one_ne_two :
    (cyclotomicClass zmod71Gen 10 1).image Neg.neg ≠ cyclotomicClass zmod71Gen 10 2 := by
  rw [neg_cyclotomicClass_zmod71_one]
  intro heq
  have hmem := pow_mem_cyclotomicClass_self zmod71Gen 10 6
  rw [heq] at hmem
  have hdvd : 10 ∣ Fintype.card (ZMod 71) - 1 := by rw [ZMod.card]; decide
  exact Finset.disjoint_left.mp (cyclotomicClass_disjoint zmod71Gen_generates hdvd
    (by omega : 2 < 6) (by omega : 6 < 10)) hmem (pow_mem_cyclotomicClass_self zmod71Gen 10 6)

/-- The half-set `W = C^{10}_0 ∪ -C^{10}_1 ∪ C^{10}_2 ∪ -C^{10}_3 ∪ C^{10}_4` in `ZMod 71`
coincides with the nonzero squares `C^2_0`. -/
theorem cyclotomicHalfSet_zmod71_eq_squares :
    cyclotomicHalfSet zmod71Gen 5 ex71Alpha = cyclotomicClass zmod71Gen 2 0 := by
  have hmod : Fintype.card (ZMod 71) ≡ 2 * 5 + 1 [MOD 4 * 5] := by rw [ZMod.card]; decide
  ext x
  rw [mem_cyclotomicHalfSet_iff]
  simp only [cyclotomicHalfSetPart_eq_cyclotomicClass zmod71Gen_generates hmod]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_cyclotomicClass_iff.mp hi
    obtain ⟨v, rfl⟩ := mem_cyclotomicSubgroup_iff.mp hu
    have heven : Even (if ex71Alpha i then i.1 + 5 else i.1) := by fin_cases i <;> decide
    obtain ⟨t, ht⟩ := heven
    rw [mem_cyclotomicClass_two_zero_iff]
    refine ⟨Units.ne_zero _, ((zmod71Gen ^ t * v ^ 5 : (ZMod 71)ˣ) : ZMod 71), ?_⟩
    push_cast; rw [ht, ← two_mul, pow_mul]; ring
  · obtain ⟨hx0, y, rfl⟩ := mem_cyclotomicClass_two_zero_iff.mp hx
    have hy0 : y ≠ 0 := fun h0 ↦ hx0 (by rw [h0, mul_zero])
    let uy : (ZMod 71)ˣ := Units.mk0 y hy0
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (zmod71Gen_generates uy)
    let e : ℕ := (z % 70).toNat
    have he : zmod71Gen ^ e = uy := by
      have hord : orderOf zmod71Gen = 70 := by
        have htop : Subgroup.zpowers zmod71Gen = ⊤ :=
          eq_top_iff.mpr fun w _ ↦ zmod71Gen_generates w
        rw [← Nat.card_zpowers, htop, Subgroup.card_top, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
      have hordZ : (orderOf zmod71Gen : ℤ) = 70 := by exact_mod_cast hord
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z (by decide)), ← hordZ,
        zpow_mod_orderOf, hz]
    have h2e : zmod71Gen ^ (2 * e) = uy ^ 2 := by rw [mul_comm, pow_mul, he]
    have hy2 : ((zmod71Gen ^ (2 * e) : (ZMod 71)ˣ) : ZMod 71) = y * y := by
      rw [h2e, Units.val_pow_eq_pow_val, sq]; rfl
    let m := (2 * e) % 10
    have hmem10 : y * y ∈ cyclotomicClass zmod71Gen 10 m := by
      rw [← hy2]; exact pow_mem_cyclotomicClass_of_modEq (Nat.mod_modEq (2 * e) 10).symm
    rcases (by omega : m = 0 ∨ m = 2 ∨ m = 4 ∨ m = 6 ∨ m = 8) with
      hm | hm | hm | hm | hm
    · exact ⟨0, by simpa [ex71Alpha, hm] using hmem10⟩
    · exact ⟨2, by simpa [ex71Alpha, hm] using hmem10⟩
    · exact ⟨4, by simpa [ex71Alpha, hm] using hmem10⟩
    · exact ⟨1, by simpa [ex71Alpha, hm] using hmem10⟩
    · exact ⟨3, by simpa [ex71Alpha, hm] using hmem10⟩

/-! ### 4. Example over `ZMod 109` (`k = 6`, `g = 6`) -/

/-- Primality fact for `109`, scoped to `Papers.arxiv_2408_12412`. -/
scoped instance instFactPrime109 : Fact (Nat.Prime 109) :=
  ⟨nat_prime_of_le_sqrt (q := 109) (B := 11) (by decide) (by decide) (by decide)⟩

/-- Primitive element `g = 6` in `(ZMod 109)ˣ`. -/
def zmod109Gen : (ZMod 109)ˣ := zmodUnitOfPos 6 (by decide)

/-- `zmod109Gen = 6` generates `(ZMod 109)ˣ`. -/
theorem zmod109Gen_generates : ∀ x : (ZMod 109)ˣ, x ∈ Subgroup.zpowers zmod109Gen :=
  zmodUnits_generates_of_factors (by decide) [2, 2, 3, 3, 3]
    (by decide) rfl (by decide)

/-- Explicit normalized `5 × 6` Heffter difference matrix over `ZMod 109` on standard `V`. -/
def ex109StandardMatrix : Matrix (Fin 5) (Fin 6) (ZMod 109) :=
  Matrix.of fun
    | 0 => ![1, 6, 36, 19, 5, 42]
    | 1 => ![1, 96, 88, 92, 89, 70]
    | 2 => ![1, 52, 31, 33, 3, 98]
    | 3 => ![1, 69, 74, 68, 97, 18]
    | 4 => ![1, 14, 60, 86, 7, 50]

private def ex109StandardLogs : Fin 5 → Fin 6 → ℕ
  | 0 => ![0, 1, 2, 75, 76, 41]
  | 1 => ![0, 13, 38, 39, 28, 65]
  | 2 => ![0, 73, 14, 27, 52, 29]
  | 3 => ![0, 85, 62, 99, 4, 53]
  | 4 => ![0, 97, 26, 87, 40, 101]

/-- `ex109StandardMatrix` is a normalized simple `(V, 6, 5)` Heffter difference matrix over
`ZMod 109`. -/
theorem isSimple_ex109StandardMatrix :
    IsSimpleHeffterDiffMatrix zmod109Gen 6 5 (fun _ ↦ false) ex109StandardMatrix ∧
      IsNormalizedHeffterDiffMatrix zmod109Gen 6 5 (fun _ ↦ false) ex109StandardMatrix := by
  have hB : IsHeffterDiffMatrix zmod109Gen 6 5 (fun _ ↦ false) ex109StandardMatrix :=
    isHeffterDiffMatrix_of_logs zmod109Gen (fun _ ↦ false) ex109StandardMatrix ex109StandardLogs
      (by decide) (by decide) (fun h i ↦ by fin_cases h <;> fin_cases i <;> decide) (by decide)
  exact ⟨isSimple_of_logs zmod109Gen (fun _ ↦ false) ex109StandardMatrix hB (by decide),
    hB, by omega, rfl, by decide⟩

/-- Sign pattern `α = ![false, true, false, true, false, false]` for the `(W, 6, 6)` matrix
over `ZMod 109`. -/
def ex109Alpha : Fin 6 → Bool := ![false, true, false, true, false, false]

/-- Explicit normalized `6 × 6` Heffter difference matrix over `ZMod 109`. -/
def ex109Matrix : Matrix (Fin 6) (Fin 6) (ZMod 109) :=
  Matrix.of fun
    | 0 => ![1, 103, 31, 41, 81, 70]
    | 1 => ![1, 13, 74, 54, 26, 50]
    | 2 => ![1, 58, 88, 2, 80, 98]
    | 3 => ![1, 56, 36, 76, 5, 44]
    | 4 => ![1, 57, 100, 23, 7, 30]
    | 5 => ![1, 95, 60, 17, 3, 42]

private def ex109Logs : Fin 6 → Fin 6 → ℕ
  | 0 => ![0, 1, 14, 99, 100, 65]
  | 1 => ![0, 13, 62, 51, 16, 101]
  | 2 => ![0, 37, 38, 3, 88, 29]
  | 3 => ![0, 49, 2, 27, 76, 89]
  | 4 => ![0, 73, 50, 87, 40, 77]
  | 5 => ![0, 97, 26, 39, 52, 41]

/-- `ex109Matrix` is a normalized simple `(W, 6, 6)` Heffter difference matrix over `ZMod 109`. -/
theorem isSimple_ex109Matrix :
    IsSimpleHeffterDiffMatrix zmod109Gen 6 6 ex109Alpha ex109Matrix ∧
      IsNormalizedHeffterDiffMatrix zmod109Gen 6 6 ex109Alpha ex109Matrix := by
  have hB : IsHeffterDiffMatrix zmod109Gen 6 6 ex109Alpha ex109Matrix :=
    isHeffterDiffMatrix_of_logs zmod109Gen ex109Alpha ex109Matrix ex109Logs
      (by decide) (by decide) (fun h i ↦ by fin_cases h <;> fin_cases i <;> decide) (by decide)
  exact ⟨isSimple_of_logs zmod109Gen ex109Alpha ex109Matrix hB (by decide),
    hB, by omega, rfl, by decide⟩

/-- Existence of a simple `(54, 6; 6)` Heffter space over `ZMod 109`. -/
theorem exists_simple_heffterSpace_zmod109 :
    ∃ H : HeffterSpace (ZMod 109) 54 6 6, H.IsSimple :=
  exists_simple_heffterSpace_of_diffMatrix zmod109Gen zmod109Gen_generates (by omega) rfl
    isSimple_ex109Matrix.1

/-! ### 5. Displayed `(V, 6, 6)` matrices for `q = 157, 181, 229, 277` -/

/-- Primality fact for `157`, scoped to `Papers.arxiv_2408_12412`. -/
scoped instance instFactPrime157 : Fact (Nat.Prime 157) :=
  ⟨nat_prime_of_le_sqrt (q := 157) (B := 13) (by decide) (by decide) (by decide)⟩

/-- Primality fact for `181`, scoped to `Papers.arxiv_2408_12412`. -/
scoped instance instFactPrime181 : Fact (Nat.Prime 181) :=
  ⟨nat_prime_of_le_sqrt (q := 181) (B := 14) (by decide) (by decide) (by decide)⟩

/-- Primality fact for `229`, scoped to `Papers.arxiv_2408_12412`. -/
scoped instance instFactPrime229 : Fact (Nat.Prime 229) :=
  ⟨nat_prime_of_le_sqrt (q := 229) (B := 16) (by decide) (by decide) (by decide)⟩

/-- Primality fact for `277`, scoped to `Papers.arxiv_2408_12412`. -/
scoped instance instFactPrime277 : Fact (Nat.Prime 277) :=
  ⟨nat_prime_of_le_sqrt (q := 277) (B := 17) (by decide) (by decide) (by decide)⟩

/-- Primitive element `g = 5` in `(ZMod 157)ˣ`. -/
def zmod157Gen : (ZMod 157)ˣ := zmodUnitOfPos 5 (by decide)

/-- `zmod157Gen = 5` generates `(ZMod 157)ˣ`. -/
theorem zmod157Gen_generates : ∀ x : (ZMod 157)ˣ, x ∈ Subgroup.zpowers zmod157Gen :=
  zmodUnits_generates_of_factors (by decide) [2, 2, 3, 13] (by decide) rfl (by decide)

/-- Displayed normalized `6 × 6` Heffter difference matrix over `ZMod 157`. -/
def matrix157 : Matrix (Fin 6) (Fin 6) (ZMod 157) :=
  Matrix.of fun
    | 0 => ![1, 5, 25, 125, 115, 43]
    | 1 => ![1, 22, 13, 129, 89, 60]
    | 2 => ![1, 34, 110, 8, 19, 142]
    | 3 => ![1, 137, 105, 116, 17, 95]
    | 4 => ![1, 69, 127, 54, 113, 107]
    | 5 => ![1, 61, 51, 65, 81, 55]

private def logs157 : Fin 6 → Fin 6 → ℕ
  | 0 => ![0, 1, 2, 3, 136, 113]
  | 1 => ![0, 13, 26, 39, 88, 53]
  | 2 => ![0, 25, 14, 111, 124, 5]
  | 3 => ![0, 49, 74, 99, 40, 125]
  | 4 => ![0, 61, 146, 75, 76, 65]
  | 5 => ![0, 85, 122, 27, 16, 29]

/-- `matrix157` is a normalized simple `(V, 6, 6)` Heffter difference matrix over `ZMod 157`. -/
theorem isSimple_matrix157 :
    IsSimpleHeffterDiffMatrix zmod157Gen 6 6 (fun _ ↦ false) matrix157 ∧
      IsNormalizedHeffterDiffMatrix zmod157Gen 6 6 (fun _ ↦ false) matrix157 := by
  have hB : IsHeffterDiffMatrix zmod157Gen 6 6 (fun _ ↦ false) matrix157 :=
    isHeffterDiffMatrix_of_logs zmod157Gen (fun _ ↦ false) matrix157 logs157
      (by decide) (by decide) (fun h i ↦ by fin_cases h <;> fin_cases i <;> decide) (by decide)
  exact ⟨isSimple_of_logs zmod157Gen (fun _ ↦ false) matrix157 hB (by decide),
    hB, by omega, rfl, by decide⟩

/-- Existence of a simple `(78, 6; 6)` Heffter space over `ZMod 157`. -/
theorem exists_simple_heffterSpace_zmod157 :
    ∃ H : HeffterSpace (ZMod 157) 78 6 6, H.IsSimple :=
  exists_simple_heffterSpace_of_diffMatrix zmod157Gen zmod157Gen_generates (by omega) rfl
    isSimple_matrix157.1

/-- Primitive element `g = 2` in `(ZMod 181)ˣ`. -/
def zmod181Gen : (ZMod 181)ˣ := zmodUnitOfPos 2 (by decide)

/-- `zmod181Gen = 2` generates `(ZMod 181)ˣ`. -/
theorem zmod181Gen_generates : ∀ x : (ZMod 181)ˣ, x ∈ Subgroup.zpowers zmod181Gen :=
  zmodUnits_generates_of_factors (by decide) [2, 2, 3, 3, 5] (by decide) rfl (by decide)

/-- Printed `6 × 6` matrix for `q = 181` (with entry `(4, 5)` equal to `132`). -/
def matrix181Printed : Matrix (Fin 6) (Fin 6) (ZMod 181) :=
  Matrix.of fun
    | 0 => ![1, 2, 4, 8, 148, 18]
    | 1 => ![1, 47, 37, 155, 44, 78]
    | 2 => ![1, 109, 116, 7, 14, 115]
    | 3 => ![1, 118, 147, 35, 38, 23]
    | 4 => ![1, 58, 138, 31, 102, 132]
    | 5 => ![1, 96, 94, 74, 121, 157]

/-- Errata disproof: row `4` of `matrix181Printed` sums to `(100 : ZMod 181) ≠ 0`, so
`matrix181Printed` is not a `(V, 6, 6)` Heffter difference matrix. -/
theorem not_isHeffterDiffMatrix_matrix181Printed :
    (∑ i : Fin 6, matrix181Printed 4 i = (100 : ZMod 181)) ∧
      ¬ IsHeffterDiffMatrix zmod181Gen 6 6 (fun _ ↦ false) matrix181Printed := by
  have hsum : ∑ i : Fin 6, matrix181Printed 4 i = (100 : ZMod 181) := by decide
  refine ⟨hsum, fun hB ↦ ?_⟩
  have h0 := hB.row_sum_eq_zero 4
  rw [hsum] at h0
  revert h0; decide

/-- Repaired `6 × 6` matrix for `q = 181`, replacing `132` with `32` at entry `(4, 5)`. -/
def matrix181Repaired : Matrix (Fin 6) (Fin 6) (ZMod 181) :=
  Matrix.of fun
    | 0 => ![1, 2, 4, 8, 148, 18]
    | 1 => ![1, 47, 37, 155, 44, 78]
    | 2 => ![1, 109, 116, 7, 14, 115]
    | 3 => ![1, 118, 147, 35, 38, 23]
    | 4 => ![1, 58, 138, 31, 102, 32]
    | 5 => ![1, 96, 94, 74, 121, 157]

private def logs181Repaired : Fin 6 → Fin 6 → ℕ
  | 0 => ![0, 1, 2, 3, 28, 113]
  | 1 => ![0, 13, 26, 75, 64, 41]
  | 2 => ![0, 25, 50, 15, 16, 29]
  | 3 => ![0, 37, 86, 171, 136, 53]
  | 4 => ![0, 49, 110, 99, 52, 5]
  | 5 => ![0, 61, 14, 27, 124, 149]

/-- Sharp repair: `matrix181Repaired` is a normalized simple `(V, 6, 6)` Heffter difference matrix
over `ZMod 181`. -/
theorem isSimple_matrix181Repaired :
    IsSimpleHeffterDiffMatrix zmod181Gen 6 6 (fun _ ↦ false) matrix181Repaired ∧
      IsNormalizedHeffterDiffMatrix zmod181Gen 6 6 (fun _ ↦ false) matrix181Repaired := by
  have hB : IsHeffterDiffMatrix zmod181Gen 6 6 (fun _ ↦ false) matrix181Repaired :=
    isHeffterDiffMatrix_of_logs zmod181Gen (fun _ ↦ false) matrix181Repaired logs181Repaired
      (by decide) (by decide) (fun h i ↦ by fin_cases h <;> fin_cases i <;> decide) (by decide)
  exact ⟨isSimple_of_logs zmod181Gen (fun _ ↦ false) matrix181Repaired hB (by decide),
    hB, by omega, rfl, by decide⟩

/-- Existence of a simple `(90, 6; 6)` Heffter space over `ZMod 181`. -/
theorem exists_simple_heffterSpace_zmod181 :
    ∃ H : HeffterSpace (ZMod 181) 90 6 6, H.IsSimple :=
  exists_simple_heffterSpace_of_diffMatrix zmod181Gen zmod181Gen_generates (by omega) rfl
    isSimple_matrix181Repaired.1

/-- Primitive element `g = 6` in `(ZMod 229)ˣ`. -/
def zmod229Gen : (ZMod 229)ˣ := zmodUnitOfPos 6 (by decide)

/-- `zmod229Gen = 6` generates `(ZMod 229)ˣ`. -/
theorem zmod229Gen_generates : ∀ x : (ZMod 229)ˣ, x ∈ Subgroup.zpowers zmod229Gen :=
  zmodUnits_generates_of_factors (by decide) [2, 2, 3, 19] (by decide) rfl (by decide)

/-- Displayed normalized `6 × 6` Heffter difference matrix over `ZMod 229`. -/
def matrix229 : Matrix (Fin 6) (Fin 6) (ZMod 229) :=
  Matrix.of fun
    | 0 => ![1, 6, 36, 216, 171, 28]
    | 1 => ![1, 74, 209, 143, 183, 77]
    | 2 => ![1, 73, 215, 128, 51, 219]
    | 3 => ![1, 137, 154, 109, 129, 157]
    | 4 => ![1, 163, 118, 52, 37, 87]
    | 5 => ![1, 102, 174, 145, 83, 182]

private def logs229 : Fin 6 → Fin 6 → ℕ
  | 0 => ![0, 1, 2, 3, 52, 149]
  | 1 => ![0, 13, 26, 51, 16, 41]
  | 2 => ![0, 25, 14, 147, 40, 5]
  | 3 => ![0, 37, 62, 27, 124, 137]
  | 4 => ![0, 49, 86, 159, 220, 125]
  | 5 => ![0, 61, 146, 15, 160, 17]

/-- `matrix229` is a normalized simple `(V, 6, 6)` Heffter difference matrix over `ZMod 229`. -/
theorem isSimple_matrix229 :
    IsSimpleHeffterDiffMatrix zmod229Gen 6 6 (fun _ ↦ false) matrix229 ∧
      IsNormalizedHeffterDiffMatrix zmod229Gen 6 6 (fun _ ↦ false) matrix229 := by
  have hB : IsHeffterDiffMatrix zmod229Gen 6 6 (fun _ ↦ false) matrix229 :=
    isHeffterDiffMatrix_of_logs zmod229Gen (fun _ ↦ false) matrix229 logs229
      (by decide) (by decide) (fun h i ↦ by fin_cases h <;> fin_cases i <;> decide) (by decide)
  exact ⟨isSimple_of_logs zmod229Gen (fun _ ↦ false) matrix229 hB (by decide),
    hB, by omega, rfl, by decide⟩

/-- Existence of a simple `(114, 6; 6)` Heffter space over `ZMod 229`. -/
theorem exists_simple_heffterSpace_zmod229 :
    ∃ H : HeffterSpace (ZMod 229) 114 6 6, H.IsSimple :=
  exists_simple_heffterSpace_of_diffMatrix zmod229Gen zmod229Gen_generates (by omega) rfl
    isSimple_matrix229.1

/-- Primitive element `g = 5` in `(ZMod 277)ˣ`. -/
def zmod277Gen : (ZMod 277)ˣ := zmodUnitOfPos 5 (by decide)

/-- `zmod277Gen = 5` generates `(ZMod 277)ˣ`. -/
theorem zmod277Gen_generates : ∀ x : (ZMod 277)ˣ, x ∈ Subgroup.zpowers zmod277Gen := by
  refine zmodUnits_generates_of_factors ?_ [2, 2, 3, 23] (by decide) rfl (by decide)
  have hv : ((zmod277Gen : (ZMod 277)ˣ) : ZMod 277) = (5 : ZMod 277) := rfl
  rw [hv, show (277 - 1 : ℕ) = 138 + 138 by rfl, pow_add,
    (by decide : (5 : ZMod 277) ^ 138 = 276)]
  decide

/-- Displayed normalized `6 × 6` Heffter difference matrix over `ZMod 277`. -/
def matrix277 : Matrix (Fin 6) (Fin 6) (ZMod 277) :=
  Matrix.of fun
    | 0 => ![1, 5, 25, 125, 71, 50]
    | 1 => ![1, 135, 220, 262, 136, 77]
    | 2 => ![1, 44, 121, 145, 165, 78]
    | 3 => ![1, 80, 196, 51, 202, 24]
    | 4 => ![1, 221, 229, 54, 147, 179]
    | 5 => ![1, 150, 123, 195, 243, 119]

private def logs277 : Fin 6 → Fin 6 → ℕ
  | 0 => ![0, 1, 2, 3, 4, 149]
  | 1 => ![0, 13, 26, 51, 268, 29]
  | 2 => ![0, 25, 14, 75, 196, 5]
  | 3 => ![0, 37, 62, 15, 52, 77]
  | 4 => ![0, 49, 86, 159, 232, 53]
  | 5 => ![0, 61, 38, 135, 112, 125]

/-- `matrix277` is a normalized `(V, 6, 6)` Heffter difference matrix over `ZMod 277`.
Note that row `3` in the displayed column order has partial sums `[1, 81, 0, 51, 253, 0]`, whereas
reordering row `3` as `(1, 80, 51, 196, 202, 24)` gives distinct partial sums
`[1, 81, 132, 51, 253, 0]`. -/
theorem isHeffterDiffMatrix_matrix277 :
    IsHeffterDiffMatrix zmod277Gen 6 6 (fun _ ↦ false) matrix277 ∧
      IsNormalizedHeffterDiffMatrix zmod277Gen 6 6 (fun _ ↦ false) matrix277 := by
  have hB : IsHeffterDiffMatrix zmod277Gen 6 6 (fun _ ↦ false) matrix277 :=
    isHeffterDiffMatrix_of_logs zmod277Gen (fun _ ↦ false) matrix277 logs277
      (by decide) (by decide) ?_ (by decide)
  · exact ⟨hB, hB, by omega, rfl, by decide⟩
  · intro h i
    fin_cases h <;> fin_cases i
    all_goals decide

/-- Existence of a `(138, 6; 6)` Heffter space over `ZMod 277`. -/
theorem exists_heffterSpace_zmod277 :
    Nonempty (HeffterSpace (ZMod 277) 138 6 6) :=
  exists_heffterSpace_of_diffMatrix zmod277Gen zmod277Gen_generates (by omega) rfl
    isHeffterDiffMatrix_matrix277.1

/-- The `(138, 6; 6)` Heffter space over `ZMod 277` is simple (every `6`-element zero-sum
subset of a half-set admits a simple ordering). -/
theorem exists_simple_heffterSpace_zmod277 :
    ∃ H : HeffterSpace (ZMod 277) 138 6 6, H.IsSimple := by
  obtain ⟨H⟩ := exists_heffterSpace_zmod277
  refine ⟨H, fun B hB ↦ isSimpleBlock_card_six H.isHalfSet (H.isPartialLinear.1 B hB)
    (H.card_block B hB) (H.zero_sum B hB)⟩

end Papers.arxiv_2408_12412

end
