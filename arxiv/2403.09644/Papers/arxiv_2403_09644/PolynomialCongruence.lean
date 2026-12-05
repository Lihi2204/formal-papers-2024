module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "An extension of
   Wilson's Theorem", arXiv:2403.09644 (v1), https://arxiv.org/abs/2403.09644v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2403_09644.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.Factorial
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Polynomial and Modular Reductions for Gaitanas's Wilson Theorem Extension

This module formalizes the modular filtering identity `\eqref{eq3}`, Lagrange's polynomial
congruence `\eqref{eq4}`, the coprime-factorial residue computation for multiples of a prime `p`,
the Vieta-polynomial coefficient reduction `\eqref{eq10}`, and the vanishing of non-divisible-
degree coefficients in $(X^{p - 1} - 1)^k$ over $\mathbb{Z}/p\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2403_09644.prod_Ico_X_sub_C_eq_X_pow_sub_one`: Lagrange's polynomial identity
  $\prod_{i = 1}^{p - 1} (X - i) = X^{p - 1} - 1$ in $(\mathbb{Z}/p\mathbb{Z})[X]$.
- `Papers.arxiv_2403_09644.coprimeFactorial_zmod_eq_neg_one_pow`: for prime `p`,
  $((k p - 1)!_p : \mathbb{Z}/p\mathbb{Z}) = (-1)^k$.
- `Papers.arxiv_2403_09644.subsetProdSum_zmod_eq_sum_multiples`: modular reduction `\eqref{eq3}`
  restricting the sum to `c`-subsets containing all multiples of `p` below `n`.
- `Papers.arxiv_2403_09644.subsetProdSum_zmod_eq_coeff`: expression of
  $\sum_{M \in \mathcal{N}[kp - 1 - c]} M \pmod{p}$ via the $(c - (k - 1))$-th coefficient of
  $(X^{p - 1} - 1)^k$.
- `Papers.arxiv_2403_09644.coeff_X_pow_sub_one_pow_eq_zero_of_not_dvd`: vanishing of the
  $r$-th coefficient of $(X^{p - 1} - 1)^k$ whenever $(p - 1) \nmid r$.

## Source correspondence

- Section 2, equations `(3)` and `(4)` (p. 3): `subsetProdSum_zmod_eq_sum_multiples` and
  `prod_Ico_X_sub_C_eq_X_pow_sub_one`.
- Section 4, Case 2 (`\eqref{eq10}`, p. 5): `subsetProdSum_zmod_eq_coeff` and
  `coeff_X_pow_sub_one_pow_eq_zero_of_not_dvd`.
- Section 4, second theorem (p. 6): `coprimeFactorial_zmod_eq_neg_one_pow`.

## Formalization Notes

None.
-/

public section

open Finset Nat Polynomial

open scoped Nat

namespace Papers.arxiv_2403_09644

/-- Lagrange's polynomial congruence: in `(ZMod p)[X]` for `p` prime,
`∏ i ∈ Ico 1 p, (X - C (i : ZMod p)) = X ^ (p - 1) - 1`. -/
theorem prod_Ico_X_sub_C_eq_X_pow_sub_one (p : ℕ) [Fact p.Prime] :
    ∏ i ∈ Ico 1 p, (X - C (i : ZMod p)) = X ^ (p - 1) - 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  let lhs : (ZMod p)[X] := ∏ i ∈ Ico 1 p, (X - C (i : ZMod p))
  let rhs : (ZMod p)[X] := X ^ (p - 1) - 1
  have hlhs_monic : lhs.Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (i : ZMod p)
  have hrhs_monic : rhs.Monic := monic_X_pow_sub_C 1 (by omega)
  have hlhs_deg : lhs.natDegree = p - 1 := by
    dsimp only [lhs]
    rw [natDegree_finsetProd_X_sub_C_eq_card]
    simp
  have hrhs_deg : rhs.natDegree = p - 1 := by
    dsimp only [rhs]
    exact natDegree_X_pow_sub_C (1 : ZMod p)
  have hdvd : lhs ∣ rhs := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      rw [Finset.mem_coe, mem_Ico] at hi hj
      refine isCoprime_X_sub_C_of_isUnit_sub ?_
      refine IsUnit.mk0 _ (sub_ne_zero.mpr fun hcast => hij ?_)
      have hval := congr_arg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hi.2, ZMod.val_natCast_of_lt hj.2] at hval
    · intro i hi
      rw [mem_Ico] at hi
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
      have hne : (i : ZMod p) ≠ 0 := by
        intro hz
        rw [ZMod.natCast_eq_zero_iff] at hz
        exact Nat.not_dvd_of_pos_of_lt hi.1 hi.2 hz
      exact ZMod.pow_card_sub_one_eq_one hne
  exact (eq_of_monic_of_dvd_of_natDegree_le hlhs_monic hrhs_monic hdvd (by omega)).symm

/-- Block decomposition of `(k * p - 1)!_p`: for `1 < p`, `coprimeFactorial p (k * p)` equals the
product over `j ∈ range k` of `∏ i ∈ Ico 1 p, (j * p + i)`. -/
theorem coprimeFactorial_eq_prod_blocks {p k : ℕ} (hp : 1 < p) :
    coprimeFactorial p (k * p) = ∏ j ∈ range k, ∏ i ∈ Ico 1 p, (j * p + i) := by
  rw [coprimeFactorial_def, ← Finset.prod_product']
  symm
  refine prod_bij (fun (ji : ℕ × ℕ) _ => ji.1 * p + ji.2) ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ hji
    rw [mem_product, mem_range, mem_Ico] at hji
    rw [mem_filter, mem_Ico]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have hj1 : j + 1 ≤ k := hji.1
      have hmul : (j + 1) * p ≤ k * p := Nat.mul_le_mul_right p hj1
      nlinarith
    · intro hdvd
      have hmod : (j * p + i) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hji.2.2] at hmod
      omega
  · rintro ⟨j₁, i₁⟩ h₁ ⟨j₂, i₂⟩ h₂ heq
    rw [mem_product, mem_range, mem_Ico] at h₁ h₂
    dsimp at heq
    have hdiv : (i₁ + j₁ * p) / p = (i₂ + j₂ * p) / p := by rw [add_comm i₁, add_comm i₂, heq]
    have hmod : (j₁ * p + i₁) % p = (j₂ * p + i₂) % p := by rw [heq]
    rw [Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt h₁.2.2,
      Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt h₂.2.2] at hdiv
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h₁.2.2,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h₂.2.2] at hmod
    ext <;> omega
  · intro m hm
    rw [mem_filter, mem_Ico] at hm
    refine ⟨(m / p, m % p), mem_product.mpr ⟨mem_range.mpr ?_, mem_Ico.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · exact Nat.div_lt_of_lt_mul (by nlinarith)
    · exact Nat.pos_of_ne_zero fun h0 => hm.2 (Nat.dvd_of_mod_eq_zero h0)
    · exact Nat.mod_lt m (by omega)
    · dsimp
      have hdm := Nat.div_add_mod m p
      linarith
  · intro _ _
    rfl

/-- For prime `p`, `(coprimeFactorial p (k * p) : ZMod p) = (-1) ^ k`. -/
theorem coprimeFactorial_zmod_eq_neg_one_pow (p k : ℕ) [Fact p.Prime] :
    (coprimeFactorial p (k * p) : ZMod p) = (-1 : ZMod p) ^ k := by
  have hp : p.Prime := Fact.out
  rw [coprimeFactorial_eq_prod_blocks hp.one_lt, Nat.cast_prod]
  have hblock : ∀ j ∈ range k, ((∏ i ∈ Ico 1 p, (j * p + i) : ℕ) : ZMod p) = -1 := by
    intro j _
    rw [Nat.cast_prod]
    have hcongr : ∏ i ∈ Ico 1 p, ((j * p + i : ℕ) : ZMod p) =
        ∏ i ∈ Ico 1 p, (i : ZMod p) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast
      simp
    rw [hcongr, ZMod.prod_Ico_one_prime]
  rw [Finset.prod_congr rfl hblock, Finset.prod_const, card_range]

/-- Modular filtering identity (`\eqref{eq3}`): modulo a prime `p`, `subsetProdSum n (n - 1 - c)`
restricts to `c`-subsets containing all multiples of `p` strictly less than `n`. -/
theorem subsetProdSum_zmod_eq_sum_multiples (p n c : ℕ) [Fact p.Prime] (hc : c ≤ n - 1) :
    (subsetProdSum n (n - 1 - c) : ZMod p) =
      ∑ s ∈ (Ico 1 n).powersetCard c with (Ico 1 n).filter (fun m => p ∣ m) ⊆ s,
        (((n - 1)! / ∏ m ∈ s, m : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have hc0 : c = 0 := by omega
    subst hc0
    simp
  rw [subsetProdSum_sub_eq_sum_div hc, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not
    ((Ico 1 n).powersetCard c) (fun s => (Ico 1 n).filter (fun m => p ∣ m) ⊆ s)]
  suffices hzero :
      ∑ s ∈ (Ico 1 n).powersetCard c with ¬ (Ico 1 n).filter (fun m => p ∣ m) ⊆ s,
        (((n - 1)! / ∏ m ∈ s, m : ℕ) : ZMod p) = 0 by
    rw [hzero, add_zero]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [mem_filter, mem_powersetCard, Finset.not_subset] at hs
  obtain ⟨⟨hsub, _⟩, m, hm_filt, hm_not_s⟩ := hs
  rw [mem_filter] at hm_filt
  have hm_sdiff : m ∈ Ico 1 n \ s := Finset.mem_sdiff.mpr ⟨hm_filt.1, hm_not_s⟩
  have hprod_eq : (n - 1)! / ∏ x ∈ s, x = ∏ x ∈ Ico 1 n \ s, x := by
    have hprod : (∏ x ∈ s, x) * (∏ x ∈ Ico 1 n \ s, x) = (n - 1)! := by
      rw [mul_comm, prod_sdiff hsub]
      conv_lhs => rw [← Nat.sub_add_cancel hn1]
      exact Finset.prod_Ico_id_eq_factorial (n - 1)
    have hpos : 0 < ∏ x ∈ s, x := Finset.prod_pos fun x hx => (mem_Ico.mp (hsub hx)).1
    rw [← hprod, Nat.mul_div_cancel_left _ hpos]
  rw [hprod_eq, ZMod.natCast_eq_zero_iff]
  exact dvd_trans hm_filt.2 (Finset.dvd_prod_of_mem _ hm_sdiff)

private lemma card_filter_dvd_mul_prime {p k : ℕ} (hp : 1 < p) (hk : 1 ≤ k) :
    #((Ico 1 (k * p)).filter (fun m => p ∣ m)) = k - 1 := by
  have hbij : #((Ico 1 (k * p)).filter (fun m => p ∣ m)) = #(range (k - 1)) := by
    refine Finset.card_bij (fun m _ => m / p - 1) ?_ ?_ ?_
    · intro m hm
      rw [mem_filter, mem_Ico] at hm
      rw [mem_range]
      have hdiv_pos : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) (by omega)
      have hdiv_lt : m / p < k := Nat.div_lt_of_lt_mul (by nlinarith)
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [mem_filter, mem_Ico] at hm₁ hm₂
      have hdiv_pos₁ : 1 ≤ m₁ / p := Nat.div_pos (Nat.le_of_dvd hm₁.1.1 hm₁.2) (by omega)
      have hdiv_pos₂ : 1 ≤ m₂ / p := Nat.div_pos (Nat.le_of_dvd hm₂.1.1 hm₂.2) (by omega)
      have hq : m₁ / p = m₂ / p := by omega
      have h1 := Nat.mul_div_cancel' hm₁.2
      have h2 := Nat.mul_div_cancel' hm₂.2
      rw [← h1, ← h2, hq]
    · intro j hj
      rw [mem_range] at hj
      refine ⟨(j + 1) * p, mem_filter.mpr ⟨mem_Ico.mpr ⟨by nlinarith, ?_⟩, dvd_mul_left p _⟩, ?_⟩
      · have hj2 : j + 2 ≤ k := by omega
        have hmul : (j + 2) * p ≤ k * p := Nat.mul_le_mul_right p hj2
        nlinarith
      · rw [Nat.mul_div_cancel _ (by omega : 0 < p), Nat.add_sub_cancel]
  rwa [card_range] at hbij

private lemma card_filter_not_dvd_mul_prime {p k : ℕ} (hp : 1 < p) (hk : 1 ≤ k) :
    #((Ico 1 (k * p)).filter (fun m => ¬ p ∣ m)) = k * (p - 1) := by
  have hsum := Finset.card_filter_add_card_filter_not (s := Ico 1 (k * p)) (p := fun m => p ∣ m)
  rw [card_filter_dvd_mul_prime hp hk, Nat.card_Ico] at hsum
  have hkp : k ≤ k * p := Nat.le_mul_of_pos_right k (by omega)
  zify [hkp, (by omega : 1 ≤ k * p), (by omega : 1 ≤ k), (by omega : 1 ≤ p)] at hsum ⊢
  linarith

private lemma prod_filter_not_dvd_X_sub_C (p k : ℕ) [Fact p.Prime] :
    ∏ m ∈ (Ico 1 (k * p)).filter (fun m => ¬ p ∣ m), (X - C (m : ZMod p)) =
      (X ^ (p - 1) - 1) ^ k := by
  have hp : p.Prime := Fact.out
  have hbij :
      (∏ ji ∈ range k ×ˢ Ico 1 p, (X - C ((ji.1 * p + ji.2 : ℕ) : ZMod p))) =
        ∏ m ∈ (Ico 1 (k * p)).filter (fun m => ¬ p ∣ m), (X - C (m : ZMod p)) := by
    refine prod_bij (fun (ji : ℕ × ℕ) _ => ji.1 * p + ji.2) ?_ ?_ ?_ ?_
    · rintro ⟨j, i⟩ hji
      rw [mem_product, mem_range, mem_Ico] at hji
      rw [mem_filter, mem_Ico]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have hj1 : j + 1 ≤ k := hji.1
        have hmul : (j + 1) * p ≤ k * p := Nat.mul_le_mul_right p hj1
        nlinarith
      · intro hdvd
        have hmod : (j * p + i) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hji.2.2] at hmod
        omega
    · rintro ⟨j₁, i₁⟩ h₁ ⟨j₂, i₂⟩ h₂ heq
      rw [mem_product, mem_range, mem_Ico] at h₁ h₂
      dsimp at heq
      have hdiv : (i₁ + j₁ * p) / p = (i₂ + j₂ * p) / p := by rw [add_comm i₁, add_comm i₂, heq]
      have hmod : (j₁ * p + i₁) % p = (j₂ * p + i₂) % p := by rw [heq]
      rw [Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt h₁.2.2,
        Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt h₂.2.2] at hdiv
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h₁.2.2,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h₂.2.2] at hmod
      ext <;> omega
    · intro m hm
      rw [mem_filter, mem_Ico] at hm
      refine ⟨(m / p, m % p), mem_product.mpr ⟨mem_range.mpr ?_, mem_Ico.mpr ⟨?_, ?_⟩⟩, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by nlinarith)
      · exact Nat.pos_of_ne_zero fun h0 => hm.2 (Nat.dvd_of_mod_eq_zero h0)
      · exact Nat.mod_lt m hp.pos
      · dsimp
        have hdm := Nat.div_add_mod m p
        linarith
    · intro _ _
      rfl
  rw [← hbij, Finset.prod_product]
  have hinner : ∀ j ∈ range k,
      (∏ i ∈ Ico 1 p, (X - C ((j * p + i : ℕ) : ZMod p))) = X ^ (p - 1) - 1 := by
    intro j _
    have hcongr : (∏ i ∈ Ico 1 p, (X - C ((j * p + i : ℕ) : ZMod p))) =
        ∏ i ∈ Ico 1 p, (X - C (i : ZMod p)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast
      simp
    rw [hcongr, prod_Ico_X_sub_C_eq_X_pow_sub_one]
  rw [Finset.prod_congr rfl hinner, Finset.prod_const, card_range]

/-- Vieta coefficient formula (`\eqref{eq10}`) for `n = k * p` with `k - 1 ≤ c ≤ k * p - 1`:
modulo a prime `p`, `subsetProdSum (k * p) (k * p - 1 - c)` equals
`(-1) ^ (k * (p - 1) - (c - (k - 1))) * ((X ^ (p - 1) - 1) ^ k).coeff (c - (k - 1))`. -/
theorem subsetProdSum_zmod_eq_coeff (p k c : ℕ) [Fact p.Prime] (hk1 : 1 ≤ k)
    (hkc : k - 1 ≤ c) (hc : c ≤ k * p - 1) :
    (subsetProdSum (k * p) (k * p - 1 - c) : ZMod p) =
      (-1 : ZMod p) ^ (k * (p - 1) - (c - (k - 1))) *
        ((X ^ (p - 1) - 1 : (ZMod p)[X]) ^ k).coeff (c - (k - 1)) := by
  have hp : p.Prime := Fact.out
  have hkp1 : 1 ≤ k * p := Nat.mul_pos hk1 hp.pos
  set M := (Ico 1 (k * p)).filter (fun m => p ∣ m)
  set U := (Ico 1 (k * p)).filter (fun m => ¬ p ∣ m)
  have hM_sub : M ⊆ Ico 1 (k * p) := Finset.filter_subset _ _
  have hU_sub : U ⊆ Ico 1 (k * p) := Finset.filter_subset _ _
  have hM_card : #M = k - 1 := card_filter_dvd_mul_prime hp.one_lt hk1
  have hU_card : #U = k * (p - 1) := card_filter_not_dvd_mul_prime hp.one_lt hk1
  have hdisj : Disjoint M U := disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : M ∪ U = Ico 1 (k * p) := Finset.filter_union_filter_not_eq _ _
  have hfac_split : (∏ m ∈ M, m) * (∏ m ∈ U, m) = (k * p - 1)! := by
    rw [← prod_union hdisj, hunion]
    conv_lhs => rw [← Nat.sub_add_cancel hkp1]
    exact Finset.prod_Ico_id_eq_factorial (k * p - 1)
  rw [subsetProdSum_zmod_eq_sum_multiples p (k * p) c hc]
  let r := c - (k - 1)
  have hr_le : r ≤ #U := by
    rw [hU_card]
    have hkp : k ≤ k * p := Nat.le_mul_of_pos_right k hp.pos
    have hc' : (c : ℤ) ≤ (k : ℤ) * (p : ℤ) - 1 := by
      zify [hkp1] at hc
      exact hc
    have h1 : (r : ℤ) ≤ (k * (p - 1) : ℕ) := by
      dsimp [r]
      zify [hkc, hk1, hp.one_lt.le, hkp]
      ring_nf
      linarith
    exact Int.ofNat_le.mp h1
  have hsum_bij :
      (∑ s ∈ (Ico 1 (k * p)).powersetCard c with M ⊆ s,
        (((k * p - 1)! / ∏ m ∈ s, m : ℕ) : ZMod p)) =
      ∑ T ∈ U.powersetCard r, ((∏ m ∈ U \ T, m : ℕ) : ZMod p) := by
    symm
    refine sum_bij (fun T _ => M ∪ T) ?_ ?_ ?_ ?_
    · intro T hT
      rw [mem_powersetCard] at hT
      have hMT_disj : Disjoint M T := hdisj.mono_right hT.1
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨Finset.union_subset hM_sub (hT.1.trans hU_sub), ?_⟩,
        Finset.subset_union_left⟩
      rw [card_union_of_disjoint hMT_disj, hM_card, hT.2]
      omega
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [mem_powersetCard] at hT₁ hT₂
      have h1 : (M ∪ T₁) \ M = T₁ :=
        Finset.union_sdiff_cancel_left (hdisj.mono_right hT₁.1)
      have h2 : (M ∪ T₂) \ M = T₂ :=
        Finset.union_sdiff_cancel_left (hdisj.mono_right hT₂.1)
      rw [← h1, ← h2, heq]
    · intro s hs
      rw [mem_filter, mem_powersetCard] at hs
      refine ⟨s \ M, mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hs.2⟩
      · intro x hx
        rw [mem_sdiff] at hx
        have hx_ico : x ∈ M ∪ U := by rw [hunion]; exact hs.1.1 hx.1
        rcases mem_union.mp hx_ico with hM | hU
        · exact absurd hM hx.2
        · exact hU
      · rw [card_sdiff_of_subset hs.2, hs.1.2, hM_card]
    · intro T hT
      rw [mem_powersetCard] at hT
      have hMT_disj : Disjoint M T := hdisj.mono_right hT.1
      have hU_split : (∏ m ∈ T, m) * (∏ m ∈ U \ T, m) = ∏ m ∈ U, m := by
        rw [mul_comm, prod_sdiff hT.1]
      have hprod_eq : (∏ m ∈ M ∪ T, m) * (∏ m ∈ U \ T, m) = (k * p - 1)! := by
        rw [prod_union hMT_disj, mul_assoc, hU_split, hfac_split]
      have hpos : 0 < ∏ m ∈ M ∪ T, m := by
        refine Finset.prod_pos fun m hm => ?_
        have hsub : M ∪ T ⊆ Ico 1 (k * p) :=
          Finset.union_subset hM_sub (hT.1.trans hU_sub)
        exact (mem_Ico.mp (hsub hm)).1
      congr 1
      rw [← hprod_eq, Nat.mul_div_cancel_left _ hpos]
  rw [hsum_bij]
  have hcomp :
      (∑ T ∈ U.powersetCard r, ((∏ m ∈ U \ T, m : ℕ) : ZMod p)) =
      ∑ V ∈ U.powersetCard (#U - r), ((∏ m ∈ V, m : ℕ) : ZMod p) := by
    refine sum_bij (fun T _ => U \ T) ?_ ?_ ?_ ?_
    · intro T hT
      rw [mem_powersetCard] at hT ⊢
      exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hT.1, hT.2]⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [mem_powersetCard] at hT₁ hT₂
      have h1 : U \ (U \ T₁) = T₁ := Finset.sdiff_sdiff_eq_self hT₁.1
      have h2 : U \ (U \ T₂) = T₂ := Finset.sdiff_sdiff_eq_self hT₂.1
      rw [← h1, ← h2, heq]
    · intro V hV
      rw [mem_powersetCard] at hV
      refine ⟨U \ V, mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, Finset.sdiff_sdiff_eq_self hV.1⟩
      rw [card_sdiff_of_subset hV.1, hV.2]
      omega
    · intro _ _
      rfl
  rw [hcomp]
  have hvieta := Multiset.prod_X_sub_C_coeff (U.val.map (fun m : ℕ => (m : ZMod p)))
    (k := r) (by simpa using hr_le)
  have hprod_poly :
      ((U.val.map (fun m : ℕ => (m : ZMod p))).map fun t => X - C t).prod =
        (X ^ (p - 1) - 1 : (ZMod p)[X]) ^ k := by
    rw [Multiset.map_map]
    change ∏ m ∈ U, (X - C (m : ZMod p)) = (X ^ (p - 1) - 1) ^ k
    exact prod_filter_not_dvd_X_sub_C p k
  rw [hprod_poly, Multiset.card_map, ← Finset.card_def] at hvieta
  have hesymm :
      (U.val.map (fun m : ℕ => (m : ZMod p))).esymm (#U - r) =
        ∑ V ∈ U.powersetCard (#U - r), ((∏ m ∈ V, m : ℕ) : ZMod p) := by
    rw [Finset.esymm_map_val]
    simp [Nat.cast_prod]
  rw [hesymm, hU_card] at hvieta
  rw [hU_card, hvieta, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Every coefficient of `(X ^ (p - 1) - 1) ^ k` at an index `r` not divisible by `p - 1`
vanishes. -/
theorem coeff_X_pow_sub_one_pow_eq_zero_of_not_dvd {R : Type*} [Ring R] (p k r : ℕ)
    (hr : ¬ p - 1 ∣ r) :
    ((X ^ (p - 1) - 1 : R[X]) ^ k).coeff r = 0 := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs with hr0
    · subst hr0
      exact absurd (dvd_zero (p - 1)) hr
    · rfl
  | succ k ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']
    split_ifs with hle
    · have hr' : ¬ p - 1 ∣ r - (p - 1) := by
        intro hdvd
        obtain ⟨q, hq⟩ := hdvd
        exact hr ⟨q + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
      rw [ih (r - (p - 1)) hr', ih r hr, sub_zero]
    · rw [ih r hr, zero_sub, neg_zero]

end Papers.arxiv_2403_09644
