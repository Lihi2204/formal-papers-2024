module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco-Javier Soto, Ana I. Gómez,
   Domingo Gómez-Pérez, "Generating gaussian pseudorandom noise with binary sequences",
   arXiv:2404.02251 (v1), https://arxiv.org/abs/2404.02251. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02251.Defs
public import Papers.arxiv_2404_02251.MSequence

import Mathlib.Algebra.LinearRecurrence
import Mathlib.Tactic

/-!
# Maximum-Length LFSRs ($m$-Sequences) and the Tausworthe Map

This module formalizes the mathematical properties of the Section 3 constructions from
Soto--Gómez--Gómez-Pérez, *Generating gaussian pseudorandom noise with binary sequences*
(`arXiv:2404.02251v1`, Section 3):

1. **LFSR recurrence and $m$-sequence characterization** (`lfsrRecurrence`, `lfsrOut_isSolution`,
   `lfsrOut_isBinaryMSequence`): for any primitive binary polynomial $f \in \mathbb{F}_2[X]$ of
   degree $n$ and any nonzero initial register state $\vec{e}_0 \in \mathbb{F}_2^n$, the register
   output stream `lfsrOut hf.pos_deg f e₀` (Definition 3) satisfies the characteristic
   linear recurrence of $f$ and is a binary $m$-sequence (`IsBinaryMSequence n`),
   inheriting periodicity $2^n - 1$, minimal period $2^n - 1$, shift-and-add, and Golomb balance
   (`lfsrOut_periodic`, `lfsrOut_minimalPeriod_eq`, `lfsrOut_shift_and_add`,
   `lfsrOut_card_filter_eq_one`, `lfsrOut_card_filter_eq_zero`).
2. **Tausworthe map properties** (`tauswortheMap_mem_Ico`, `tauswortheMap_pos_of_ne_zero`,
   `tauswortheMap_injective`): the $B$-bit dyadic map $\varphi : \mathbb{F}_2^B \to [0, 1)$
   defined in Section 3 lands in $[0, 1)$, takes values strictly in $(0, 1)$ on
   every nonzero state, and is injective.

## Main declarations

- `Papers.arxiv_2404_02251.lfsrRecurrence`
- `Papers.arxiv_2404_02251.lfsrRecurrence_charPoly_eq`
- `Papers.arxiv_2404_02251.lfsrOut_isSolution`
- `Papers.arxiv_2404_02251.lfsrOut_isBinaryMSequence`
- `Papers.arxiv_2404_02251.tauswortheMap_mem_Ico`,
  `Papers.arxiv_2404_02251.tauswortheMap_pos_of_ne_zero`,
  `Papers.arxiv_2404_02251.tauswortheMap_injective`

## Source correspondence

`arXiv:2404.02251v1`, Section 3:
- Definition 3: `lfsrRecurrence`, `lfsrOut_isSolution`,
  `lfsrOut_isBinaryMSequence`, and derived periodicity/balance lemmas.
- Tausworthe map: `tauswortheMap_mem_Ico`,
  `tauswortheMap_pos_of_ne_zero`, `tauswortheMap_injective`.
-/

public section

namespace Papers.arxiv_2404_02251

open Finset Polynomial

/-! ### 1. Maximum-Length LFSRs as Binary $m$-Sequences -/

section Lfsr

/-- The linear recurrence over `ZMod 2` of order `n` determined by the low-degree coefficients
`f.coeff 0, ..., f.coeff (n - 1)` of `f : (ZMod 2)[X]`. -/
@[expose] def lfsrRecurrence {n : ℕ} (f : (ZMod 2)[X]) : LinearRecurrence (ZMod 2) where
  order := n
  coeffs := fun j ↦ f.coeff j.1

@[simp]
theorem lfsrRecurrence_order {n : ℕ} (f : (ZMod 2)[X]) :
    (lfsrRecurrence f (n := n)).order = n :=
  rfl

@[simp]
theorem lfsrRecurrence_coeffs {n : ℕ} (f : (ZMod 2)[X]) (j : Fin n) :
    (lfsrRecurrence f (n := n)).coeffs j = f.coeff j.1 :=
  rfl

/-- When `f : (ZMod 2)[X]` is monic of degree `n`, the characteristic polynomial of
`lfsrRecurrence f` equals `f`. -/
theorem lfsrRecurrence_charPoly_eq {n : ℕ} {f : (ZMod 2)[X]}
    (hf_mon : f.Monic) (hf_deg : f.natDegree = n) :
    (lfsrRecurrence f (n := n)).charPoly = f := by
  ext m
  rw [LinearRecurrence.charPoly, Polynomial.coeff_sub, Polynomial.coeff_monomial,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  change (if n = m then 1 else 0) - ∑ i : Fin n, (if i.1 = m then f.coeff i.1 else 0) = f.coeff m
  by_cases hm : m < n
  · rw [ite_eq_right (Nat.ne_of_gt hm), zero_sub]
    have hsum : (∑ i : Fin n, if i.1 = m then f.coeff i.1 else 0) = f.coeff m := by
      rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin n)
        (fun i _ hi ↦ ite_eq_right fun heq ↦ hi (Fin.ext heq))
        (fun h ↦ False.elim (h (mem_univ _)))]
      simp
    rw [hsum]
    have hc : (2 : ZMod 2) = 0 := rfl
    calc -(f.coeff m) = f.coeff m - (2 : ZMod 2) * f.coeff m := by ring
      _ = f.coeff m := by rw [hc, zero_mul, sub_zero]
  · by_cases hmn : m = n
    · subst hmn
      rw [ite_eq_left rfl]
      have hsum0 : (∑ i : Fin m, if i.1 = m then f.coeff i.1 else 0) = 0 :=
        sum_eq_zero fun i _ ↦ ite_eq_right (Nat.ne_of_lt i.isLt)
      rw [hsum0, sub_zero, ← hf_deg]
      exact hf_mon.leadingCoeff.symm
    · have hmgt : n < m := by omega
      have hne : n ≠ m := Nat.ne_of_lt hmgt
      rw [ite_eq_right hne, zero_sub]
      have hsum0 : (∑ i : Fin n, if i.1 = m then f.coeff i.1 else 0) = 0 :=
        sum_eq_zero fun i _ ↦ ite_eq_right (by have := i.isLt; omega)
      rw [hsum0, neg_zero]
      exact (coeff_eq_zero_of_natDegree_lt (hf_deg ▸ hmgt)).symm

private lemma lfsrStep_iterate_eq {n : ℕ} (f : (ZMod 2)[X]) :
    ∀ (k : ℕ) (e : Fin n → ZMod 2) (j : Fin n) (h : j.1 + k < n),
      ((lfsrStep f)^[k] e) j = e ⟨j.1 + k, h⟩ := by
  intro k
  induction k with
  | zero =>
    intro e j _
    rfl
  | succ k ih =>
    intro e j h
    rw [Function.iterate_succ_apply', lfsrStep_def]
    have hj1 : j.1 + 1 < n := by omega
    simp only [hj1, ↓reduceDIte]
    have hk' : (⟨j.1 + 1, hj1⟩ : Fin n).1 + k < n := by dsimp; omega
    rw [ih e ⟨j.1 + 1, hj1⟩ hk']
    congr 1
    exact Fin.ext (by dsimp; omega)

/-- State-register correspondence: for any `m : ℕ` and register index `j : Fin n`, the `j`-th
register after `m` LFSR steps equals the `(m + j)`-th output bit. -/
theorem lfsrStep_iterate_apply {n : ℕ} (hn : 0 < n) (f : (ZMod 2)[X]) (e₀ : Fin n → ZMod 2)
    (m : ℕ) (j : Fin n) :
    ((lfsrStep f)^[m] e₀) j = lfsrOut hn f e₀ (m + j.1) := by
  have h0j : (⟨0, hn⟩ : Fin n).1 + j.1 < n := by simp
  rw [lfsrOut_def, add_comm m j.1, Function.iterate_add_apply,
    lfsrStep_iterate_eq f j.1 ((lfsrStep f)^[m] e₀) ⟨0, hn⟩ h0j]
  exact congrArg ((lfsrStep f)^[m] e₀) (Fin.ext (by simp))

/-- The LFSR output sequence `lfsrOut hn f e₀` satisfies the characteristic linear recurrence
`lfsrRecurrence f`. -/
theorem lfsrOut_isSolution {n : ℕ} (hn : 0 < n) (f : (ZMod 2)[X]) (e₀ : Fin n → ZMod 2) :
    (lfsrRecurrence f (n := n)).IsSolution (lfsrOut hn f e₀) := by
  intro m
  simp only [lfsrRecurrence_order, lfsrRecurrence_coeffs]
  have h1 : lfsrOut hn f e₀ (m + n) = ((lfsrStep f)^[m + 1] e₀) ⟨n - 1, by omega⟩ := by
    rw [lfsrStep_iterate_apply hn f e₀ (m + 1) ⟨n - 1, by omega⟩]
    congr 1
    dsimp
    omega
  rw [h1, Function.iterate_succ_apply', lfsrStep_def]
  have hn1 : ¬ (n - 1 + 1 < n) := by omega
  simp only [hn1, ↓reduceDIte]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [lfsrStep_iterate_apply hn f e₀ m j, mul_comm]

/-- Any nonzero initial state `e₀ : Fin n → ZMod 2` driven by a primitive binary characteristic
polynomial `f` (`IsPrimitiveBinaryPoly f n`) generates a binary $m$-sequence
of order `n` (`IsBinaryMSequence n`). -/
theorem lfsrOut_isBinaryMSequence {n : ℕ} {f : (ZMod 2)[X]}
    (hf : IsPrimitiveBinaryPoly f n) {e₀ : Fin n → ZMod 2} (he₀ : e₀ ≠ 0) :
    IsBinaryMSequence n (lfsrOut hf.pos_deg f e₀) := by
  rw [isBinaryMSequence_iff]
  refine ⟨hf.one_le, lfsrRecurrence f, rfl, ?_, lfsrOut_isSolution hf.pos_deg f e₀, ?_⟩
  · rw [lfsrRecurrence_charPoly_eq hf.monic hf.natDegree_eq]
    exact hf
  · intro hm0
    apply he₀
    funext j
    have h0 : lfsrOut hf.pos_deg f e₀ (0 + j.1) = 0 := by
      simpa using congrFun hm0 j.1
    rwa [← lfsrStep_iterate_apply hf.pos_deg f e₀ 0 j] at h0

/-- Periodicity `2 ^ n - 1` of the LFSR output stream for primitive `f` and nonzero `e₀`. -/
theorem lfsrOut_periodic {n : ℕ} {f : (ZMod 2)[X]}
    (hf : IsPrimitiveBinaryPoly f n) {e₀ : Fin n → ZMod 2} (he₀ : e₀ ≠ 0)
    (i : ℕ) :
    lfsrOut hf.pos_deg f e₀ (i + (2 ^ n - 1)) = lfsrOut hf.pos_deg f e₀ i :=
  (lfsrOut_isBinaryMSequence hf he₀).periodic i

/-- Minimal period `2 ^ n - 1` of the LFSR output stream. -/
theorem lfsrOut_minimalPeriod_eq {n : ℕ} {f : (ZMod 2)[X]}
    (hf : IsPrimitiveBinaryPoly f n) {e₀ : Fin n → ZMod 2} (he₀ : e₀ ≠ 0) :
    Function.minimalPeriod (fun (u : ℕ → ZMod 2) i ↦ u (i + 1)) (lfsrOut hf.pos_deg f e₀) =
      2 ^ n - 1 :=
  (lfsrOut_isBinaryMSequence hf he₀).minimalPeriod_eq

/-- Shift-and-add property of the LFSR output stream. -/
theorem lfsrOut_shift_and_add {n : ℕ} {f : (ZMod 2)[X]}
    (hf : IsPrimitiveBinaryPoly f n) {e₀ : Fin n → ZMod 2} (he₀ : e₀ ≠ 0)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ n - 1) :
    ∃ τ', 1 ≤ τ' ∧ τ' < 2 ^ n - 1 ∧
      ∀ i, lfsrOut hf.pos_deg f e₀ i + lfsrOut hf.pos_deg f e₀ (i + τ) =
        lfsrOut hf.pos_deg f e₀ (i + τ') :=
  (lfsrOut_isBinaryMSequence hf he₀).shift_and_add hτ1 hτ2

/-- Golomb balance (count of `1`s) over one period `2 ^ n - 1`. -/
theorem lfsrOut_card_filter_eq_one {n : ℕ} {f : (ZMod 2)[X]}
    (hf : IsPrimitiveBinaryPoly f n) {e₀ : Fin n → ZMod 2} (he₀ : e₀ ≠ 0) :
    ((Finset.range (2 ^ n - 1)).filter (fun i ↦ lfsrOut hf.pos_deg f e₀ i = 1)).card =
      2 ^ (n - 1) :=
  (lfsrOut_isBinaryMSequence hf he₀).card_filter_eq_one

/-- Golomb balance (count of `0`s) over one period `2 ^ n - 1`. -/
theorem lfsrOut_card_filter_eq_zero {n : ℕ} {f : (ZMod 2)[X]}
    (hf : IsPrimitiveBinaryPoly f n) {e₀ : Fin n → ZMod 2} (he₀ : e₀ ≠ 0) :
    ((Finset.range (2 ^ n - 1)).filter (fun i ↦ lfsrOut hf.pos_deg f e₀ i = 0)).card =
      2 ^ (n - 1) - 1 :=
  (lfsrOut_isBinaryMSequence hf he₀).card_filter_eq_zero

end Lfsr

/-! ### 2. Tausworthe Map Range, Positivity, and Injectivity -/

section Tausworthe

@[simp]
theorem tauswortheMap_zero (e : Fin 0 → ZMod 2) : tauswortheMap 0 e = 0 := by
  simp [tauswortheMap_def]

/-- Dyadic recurrence for `tauswortheMap` upon peeling off the most significant bit `e 0`. -/
theorem tauswortheMap_succ (B : ℕ) (e : Fin (B + 1) → ZMod 2) :
    tauswortheMap (B + 1) e =
      ((e 0).val : ℝ) / 2 + (1 / 2) * tauswortheMap B (e ∘ Fin.succ) := by
  rw [tauswortheMap_def, Fin.sum_univ_succ, tauswortheMap_def, mul_sum]
  have h0 : ((e 0).val : ℝ) * (2 : ℝ) ^ (-(((0 : Fin (B + 1)) : ℤ) + 1)) =
      ((e 0).val : ℝ) / 2 := by
    have hz : -(((0 : Fin (B + 1)) : ℤ) + 1) = -1 := by simp
    rw [hz, zpow_neg_one]
    ring
  rw [h0]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have hexp : -(((i.succ : ℕ) : ℤ) + 1) = (-1 : ℤ) + (-((i : ℤ) + 1)) := by
    simp [Fin.val_succ]
  rw [hexp, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (-(1 : ℤ)) = 1 / 2 by norm_num]
  dsimp [Function.comp]
  ring

theorem tauswortheMap_nonneg (B : ℕ) (e : Fin B → ZMod 2) : 0 ≤ tauswortheMap B e := by
  rw [tauswortheMap_def]
  exact sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity)

theorem tauswortheMap_lt_one (B : ℕ) (e : Fin B → ZMod 2) : tauswortheMap B e < 1 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [tauswortheMap_succ]
    have hval : ((e 0).val : ℝ) ≤ 1 := by
      have : (e 0).val < 2 := ZMod.val_lt _
      exact_mod_cast (by omega : (e 0).val ≤ 1)
    have htail : tauswortheMap B (e ∘ Fin.succ) < 1 := ih (e ∘ Fin.succ)
    linarith

/-- Image containment in `[0, 1)`: $\varphi(e) \in [0, 1)$ for every `e : Fin B → ZMod 2`. -/
theorem tauswortheMap_mem_Ico (B : ℕ) (e : Fin B → ZMod 2) :
    tauswortheMap B e ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨tauswortheMap_nonneg B e, tauswortheMap_lt_one B e⟩

/-- Every nonzero `B`-bit register state maps strictly inside `(0, 1)`. -/
theorem tauswortheMap_pos_of_ne_zero {B : ℕ} {e : Fin B → ZMod 2} (he : e ≠ 0) :
    0 < tauswortheMap B e := by
  have hex : ∃ i : Fin B, e i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact he (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hval_eq : (e i₀).val = 1 := by
    have hlt : (e i₀).val < 2 := ZMod.val_lt _
    have hne : (e i₀).val ≠ 0 := fun h0 ↦ hi₀ (ZMod.val_injective 2 (by simpa using h0))
    omega
  rw [tauswortheMap_def]
  refine sum_pos' (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity))
    ⟨i₀, mem_univ i₀, ?_⟩
  rw [hval_eq, Nat.cast_one, one_mul]
  positivity

/-- The $B$-bit Tausworthe map $\varphi : \mathbb{F}_2^B \to [0, 1)$ is injective. -/
theorem tauswortheMap_injective (B : ℕ) : Function.Injective (tauswortheMap B) := by
  induction B with
  | zero =>
    intro e₁ e₂ _
    funext i
    exact Fin.elim0 i
  | succ B ih =>
    intro e₁ e₂ heq
    rw [tauswortheMap_succ, tauswortheMap_succ] at heq
    have h0_eq : e₁ 0 = e₂ 0 := by
      have h1 : (e₁ 0).val < 2 := ZMod.val_lt _
      have h2 : (e₂ 0).val < 2 := ZMod.val_lt _
      have htail1_nn : 0 ≤ tauswortheMap B (e₁ ∘ Fin.succ) := tauswortheMap_nonneg _ _
      have htail1_lt : tauswortheMap B (e₁ ∘ Fin.succ) < 1 := tauswortheMap_lt_one _ _
      have htail2_nn : 0 ≤ tauswortheMap B (e₂ ∘ Fin.succ) := tauswortheMap_nonneg _ _
      have htail2_lt : tauswortheMap B (e₂ ∘ Fin.succ) < 1 := tauswortheMap_lt_one _ _
      apply ZMod.val_injective 2
      interval_cases h1v : (e₁ 0).val <;> interval_cases h2v : (e₂ 0).val
      · rfl
      · exfalso; norm_num at heq; linarith
      · exfalso; norm_num at heq; linarith
      · rfl
    have htail_eq : tauswortheMap B (e₁ ∘ Fin.succ) = tauswortheMap B (e₂ ∘ Fin.succ) := by
      rw [h0_eq] at heq
      linarith
    have hsucc_eq : e₁ ∘ Fin.succ = e₂ ∘ Fin.succ := ih htail_eq
    funext i
    refine Fin.cases h0_eq (fun j ↦ congrFun hsucc_eq j) i

end Tausworthe

end Papers.arxiv_2404_02251
