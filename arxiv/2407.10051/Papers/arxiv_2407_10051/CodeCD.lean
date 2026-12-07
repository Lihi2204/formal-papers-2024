module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengzhen Zhao, Yanxun Chang, "The weight
   distributions of some linear codes derived from Kloosterman sums", arXiv:2407.10051 (v1),
   https://arxiv.org/abs/2407.10051. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10051.DefiningSetCode
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import PaperLib.InformationTheory.Coding.SpherePacking

/-!
# Linear Code $C_D$: Dual Distance Lemma 4.3 and Weight Distribution Theorem 3.1

Formalization of the defining-set linear code $C_D$, Lemma 4.3, and Theorem 3.1
(Table 1) of Mengzhen Zhao and Yanxun Chang, *The weight distributions of some linear codes
derived from Kloosterman sums* (`arXiv:2407.10051v1`).

## Main declarations

- `codewordMap`, `codeCD`, `hammingNorm_codewordMap`, `codewordMap_injective`, `finrank_codeCD`,
  `weightDistribution_one_euclideanDual_codeCD`, `hammingMinDist_euclideanDual_codeCD_bounds`,
  `weightW1`, `weightW2`, `weightW3`, `weightW4`, `freqW1`, `freqW2`, `freqW3`, `freqW4`,
  `deltaCharSumInt_ne_neg_one`, `weightW2_ne_weightW4`,
  `weightDistribution_codeCD_eq`, `weightPolynomial_codeCD`,
  `card_nonzeroWeights_codeCD_eq_four_iff`, `card_nonzeroWeights_codeCD_eq_three_of_eq_sub_one`,
  `card_nonzeroWeights_codeCD_eq_three_of_eq_neg_one`.

## Source correspondence

- `main.tex` (`arXiv:2407.10051v1`, Sections 3--4): Theorem 3.1,
  Table 1, and Lemma 4.3.

## Formalization Notes

- Theorem 3.1 (lines 187--206, Table 1) states unconditionally that $C_D$ is a four-weight code for
  every prime $p$ and $t > 2$. In fact `weightDistribution_codeCD_eq` and `weightPolynomial_codeCD`
  hold unconditionally, while $w_2 = w_3 \iff S = p - 1$ and $w_2 \neq w_4$ always holds for $t > 2$
  since $S \neq -1$ (`deltaCharSumInt_ne_neg_one`); thus $C_D$ has four distinct nonzero weights
  iff $S \neq p - 1$ (`card_nonzeroWeights_codeCD_eq_four_iff`), and collapses to a three-weight
  code when $S = p - 1$ (realized at $(p, t) = (2, 4)$ in `Examples.lean`). See `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2407_10051

open Finset

/-! ### 4. Linear Code $C_D$, Lemma 4.3, Theorem 3.1, and Example 3.1 -/
section CodeCDAndMainTheorem
variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] (p t : ℕ) [Fact p.Prime] [Algebra
  (ZMod p) Fq]
/-- The $\mathbb{F}_p$-linear codeword evaluation map $c : \mathbb{F}_q \times \mathbb{F}_q \to
\mathbb{F}_p^D$ defined by $c(a, b) = (\mathrm{Tr}_1^m(a x + b y))_{(x, y) \in D}$. -/
noncomputable def codewordMap : (Fq × Fq) →ₗ[ZMod p] (definingSet Fq p t → ZMod p) where
  toFun ab xy := trace1m Fq p (ab.1 * xy.1.1 + ab.2 * xy.1.2)
  map_add' ab₁ ab₂ := by
    ext xy; change trace1m Fq p ((ab₁.1 + ab₂.1) * xy.1.1 + (ab₁.2 + ab₂.2) * xy.1.2) = trace1m Fq p
      (ab₁.1 * xy.1.1 + ab₁.2 * xy.1.2) + trace1m Fq p (ab₂.1 * xy.1.1 + ab₂.2 * xy.1.2); rw [←
      map_add]; congr 1; ring
  map_smul' r ab := by
    ext xy; change trace1m Fq p ((r • ab.1) * xy.1.1 + (r • ab.2) * xy.1.2) = r • trace1m Fq p (ab.1
      * xy.1.1 + ab.2 * xy.1.2); rw [smul_mul_assoc, smul_mul_assoc, ← smul_add, LinearMap.map_smul]
variable {Fq p t} in
/-- Coordinate evaluation of `codewordMap Fq p t`. -/
@[simp, grind =] theorem codewordMap_apply (ab : Fq × Fq) (xy : definingSet Fq p t) :
    codewordMap Fq p t ab xy = trace1m Fq p (ab.1 * xy.1.1 + ab.2 * xy.1.2) := by rfl
/-- The defining-set linear code $C_D = \{c(a, b) = (\mathrm{Tr}_1^m(a x + b y))_{(x, y) \in D} : a,
b \in \mathbb{F}_q\}$ over $\mathbb{F}_p = \mathrm{ZMod}\ p$. -/
noncomputable def codeCD : TauCeti.LinearCode (ZMod p) (definingSet Fq p t) := LinearMap.range
  (codewordMap Fq p t)
variable {Fq p t}
/-- Membership in `codeCD Fq p t`. -/
@[grind =] theorem mem_codeCD_iff {c : definingSet Fq p t → ZMod p} : c ∈ codeCD Fq p t ↔ ∃ ab
  : Fq × Fq, codewordMap Fq p t ab = c := by rfl
/-- For every $(a, b) \in \mathbb{F}_q \times \mathbb{F}_q$, the Hamming weight of $c(a, b)$ equals
$|D| - N(a, b)$. -/
theorem hammingNorm_codewordMap (a b : Fq) : hammingNorm (codewordMap Fq p t (a, b)) = (definingSet
    Fq p t).card - zeroCountD Fq p t a b := by
  have hcard : hammingNorm (codewordMap Fq p t (a, b)) = ((definingSet Fq p t).filter fun xy : Fq ×
      Fq ↦ trace1m Fq p (a * xy.1 + b * xy.2) ≠ 0).card := by
    rw [hammingNorm]
    refine Finset.card_bij (fun xy _ ↦ xy.1) (fun xy hxy ↦ by rw [Finset.mem_filter] at hxy ⊢; exact
      ⟨xy.2, hxy.2⟩) (fun xy₁ _ xy₂ _ h ↦ Subtype.ext h) (fun xy hxy ↦ by
        rw [Finset.mem_filter] at hxy; exact ⟨⟨xy, hxy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hxy.2⟩, rfl⟩)
  rw [hcard, zeroCountD_def]; exact eq_tsub_of_add_eq ((add_comm _ _).trans
    (Finset.card_filter_add_card_filter_not _))
/-- Table 1 nonzero weight $w_1 = p^{2m - 2}(p - 1) = p^{2(2t) - 2}(p - 1)$. -/
@[expose] def weightW1 (p t : ℕ) : ℕ := p ^ (2 * (2 * t) - 2) * (p - 1)
variable (Fq p t)
/-- Table 1 nonzero weight $w_2 = (p^{2m - 2} - p^{m - 2})(p - 1) - p^{m - 2}(p^t - 1) S$. -/
noncomputable def weightW2 : ℕ := (((p : ℤ) ^ (2 * (2 * t) - 2) - (p : ℤ) ^ (2 * t - 2)) * ((p
  : ℤ) - 1) - (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^ t - 1) * deltaCharSumInt Fq p t).toNat
/-- Table 1 nonzero weight $w_3 = (p^{2m - 2} - p^{m - 2})(p - 1) - p^{m - 2}(p^t(p - 1) - S)$. -/
noncomputable def weightW3 : ℕ := (((p : ℤ) ^ (2 * (2 * t) - 2) - (p : ℤ) ^ (2 * t - 2)) * ((p
  : ℤ) - 1) - (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^ t * ((p : ℤ) - 1) - deltaCharSumInt Fq p t)).toNat
/-- Table 1 nonzero weight $w_4 = (p^{2m - 2} - p^{m - 2})(p - 1) + p^{m - 2}(p^t + S)$. -/
noncomputable def weightW4 : ℕ := (((p : ℤ) ^ (2 * (2 * t) - 2) - (p : ℤ) ^ (2 * t - 2)) * ((p
  : ℤ) - 1) + (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^ t + deltaCharSumInt Fq p t)).toNat
/-- Table 1 frequency $A_{w_1} = p^m(p^m - p + 1) - 1 = p^{2t}(p^{2t} - p + 1) - 1$. -/
@[expose] def freqW1 (p t : ℕ) : ℕ := p ^ (2 * t) * (p ^ (2 * t) - p + 1) - 1
/-- Table 1 frequency $A_{w_2} = p - 1$. -/
@[expose] def freqW2 (p : ℕ) : ℕ := p - 1
/-- Table 1 frequency $A_{w_3} = \frac{(p - 1)(p^m - 1) + (p^{t + 1} - p^t - p + 1) S}{p}$. -/
noncomputable def freqW3 : ℕ := ((((p : ℤ) - 1) * ((p : ℤ) ^ (2 * t) - 1) + ((p : ℤ) ^ (t +
  1) - (p : ℤ) ^ t - (p : ℤ) + 1) * deltaCharSumInt Fq p t) / (p : ℤ)).toNat
/-- Table 1 frequency $A_{w_4} = \frac{(p^2 - 2p + 1)(p^m - 1) - (p^{t + 1} - p^t - p + 1) S}{p}$.
-/
noncomputable def freqW4 : ℕ := ((((p : ℤ) ^ 2 - 2 * (p : ℤ) + 1) * ((p : ℤ) ^ (2 * t) - 1)
  - ((p : ℤ) ^ (t + 1) - (p : ℤ) ^ t - (p : ℤ) + 1) * deltaCharSumInt Fq p t) / (p : ℤ)).toNat
variable {Fq p t}
/-- Definitional equation for `weightW2`. -/
theorem weightW2_def : weightW2 Fq p t =
    (((p : ℤ) ^ (2 * (2 * t) - 2) - (p : ℤ) ^ (2 * t - 2)) * ((p : ℤ) - 1) -
      (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^ t - 1) * deltaCharSumInt Fq p t).toNat := by rfl
/-- Definitional equation for `weightW3`. -/
theorem weightW3_def : weightW3 Fq p t =
    (((p : ℤ) ^ (2 * (2 * t) - 2) - (p : ℤ) ^ (2 * t - 2)) * ((p : ℤ) - 1) -
      (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^ t * ((p : ℤ) - 1) - deltaCharSumInt Fq p t)).toNat := by
  rfl
/-- Definitional equation for `weightW4`. -/
theorem weightW4_def : weightW4 Fq p t =
    (((p : ℤ) ^ (2 * (2 * t) - 2) - (p : ℤ) ^ (2 * t - 2)) * ((p : ℤ) - 1) +
      (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^ t + deltaCharSumInt Fq p t)).toNat := by rfl
/-- Definitional equation for `freqW3`. -/
theorem freqW3_def : freqW3 Fq p t =
    ((((p : ℤ) - 1) * ((p : ℤ) ^ (2 * t) - 1) +
      ((p : ℤ) ^ (t + 1) - (p : ℤ) ^ t - (p : ℤ) + 1) * deltaCharSumInt Fq p t) /
        (p : ℤ)).toNat := by rfl
/-- Definitional equation for `freqW4`. -/
theorem freqW4_def : freqW4 Fq p t =
    ((((p : ℤ) ^ 2 - 2 * (p : ℤ) + 1) * ((p : ℤ) ^ (2 * t) - 1) -
      ((p : ℤ) ^ (t + 1) - (p : ℤ) ^ t - (p : ℤ) + 1) * deltaCharSumInt Fq p t) /
        (p : ℤ)).toNat := by rfl
/-- $\mathbb{Z}$-cast formula for `weightW1`. -/
theorem coe_weightW1 : (weightW1 p t : ℤ) = (p : ℤ) ^ (2 * (2 * t) - 2) * ((p : ℤ) - 1) := by
  rw [weightW1, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
/-- Positivity of $w_1$. -/
theorem weightW1_pos : 0 < weightW1 p t := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le; exact Nat.mul_pos (Nat.pos_of_ne_zero
    (pow_ne_zero _ (by omega))) (by omega)
/-- Positivity of the integer expression defining `weightW2` for $t > 2$. -/
private lemma weightW2_int_pos (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : 0 < ((p : ℤ) ^ (2
    * (2 * t) - 2) - (p : ℤ) ^ (2 * t - 2)) * ((p : ℤ) - 1) - (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^ t -
    1) * deltaCharSumInt Fq p t := by
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).two_le); have hS :=
    (deltaCharSumInt_bounds (Fq := Fq) ht hq).2
  have hpow : (p : ℤ) ^ (2 * (2 * t) - 2) = (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^ t) ^ 2 := by
    rw [show 2 * (2 * t) - 2 = (2 * t - 2) + (t + t) by omega, pow_add, pow_add, sq]
  have hfac : ((p : ℤ) ^ (2 * (2 * t) - 2) - (p : ℤ) ^ (2 * t - 2)) * ((p : ℤ) - 1) - (p : ℤ) ^ (2 *
      t - 2) * ((p : ℤ) ^ t - 1) * deltaCharSumInt Fq p t = (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^ t -
      1) * (((p : ℤ) ^ t + 1) * ((p : ℤ) - 1) - deltaCharSumInt Fq p t) := (by rw [hpow]; ring)
  rw [hfac]; have h1 : 0 < (p : ℤ) ^ (2 * t - 2) := (by positivity); have h2 : 0 < (p : ℤ) ^ t - 1
    := (by have : (1 : ℤ) < (p : ℤ) ^ t := one_lt_pow₀ (by omega) (by omega); omega)
  have hle : (p : ℤ) ^ t + 1 ≤ ((p : ℤ) ^ t + 1) * ((p : ℤ) - 1) := le_mul_of_one_le_right
    (by positivity) (by omega); have h3 : 0 < ((p : ℤ) ^ t + 1) * ((p : ℤ) - 1) - deltaCharSumInt Fq
    p t := (by linarith); positivity
/-- For $t > 2$, $\mathbb{Z}$-cast formula for `weightW2`. -/
theorem coe_weightW2 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : (weightW2 Fq p t : ℤ) = ((p
  : ℤ) ^ (2 * (2 * t) - 2) - (p : ℤ) ^ (2 * t - 2)) * ((p : ℤ) - 1) - (p : ℤ) ^ (2 * t - 2) * ((p :
  ℤ) ^ t - 1) * deltaCharSumInt Fq p t := Int.toNat_of_nonneg (weightW2_int_pos ht hq).le
/-- Positivity of $w_2$ for $t > 2$. -/
theorem weightW2_pos (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : 0 < weightW2 Fq p t := by
  have h := weightW2_int_pos (Fq := Fq) ht hq; rw [← coe_weightW2 ht hq] at h; exact_mod_cast h
/-- Positivity of the integer expression defining `weightW3` for $t > 2$. -/
private lemma weightW3_int_pos (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : 0 < ((p : ℤ) ^ (2
    * (2 * t) - 2) - (p : ℤ) ^ (2 * t - 2)) * ((p : ℤ) - 1) - (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^ t *
    ((p : ℤ) - 1) - deltaCharSumInt Fq p t) := by
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).two_le); have hS :=
    (deltaCharSumInt_bounds (Fq := Fq) ht hq).1
  have hpow : (p : ℤ) ^ (2 * (2 * t) - 2) = (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^ t) ^ 2 := by
    rw [show 2 * (2 * t) - 2 = (2 * t - 2) + (t + t) by omega, pow_add, pow_add, sq]
  have hfac : ((p : ℤ) ^ (2 * (2 * t) - 2) - (p : ℤ) ^ (2 * t - 2)) * ((p : ℤ) - 1) - (p : ℤ) ^ (2 *
      t - 2) * ((p : ℤ) ^ t * ((p : ℤ) - 1) - deltaCharSumInt Fq p t) = (p : ℤ) ^ (2 * t - 2) *
      ((((p : ℤ) ^ t) ^ 2 - (p : ℤ) ^ t - 1) * ((p : ℤ) - 1) + deltaCharSumInt Fq p t) :=
      (by rw [hpow]; ring)
  rw [hfac]; have hpt : (8 : ℤ) ≤ (p : ℤ) ^ t := le_trans (by norm_num : (8 : ℤ) ≤ 2 ^ 3)
    ((pow_le_pow_left₀ (by omega) hp2 3).trans (pow_le_pow_right₀ (by omega) (by omega))); have h1 :
    0 < (p : ℤ) ^ (2 * t - 2) := (by positivity); have hsq : 2 * (p : ℤ) ^ t ≤ ((p : ℤ) ^ t) ^ 2 :=
    (by rw [sq]; exact Int.mul_le_mul (by omega) (le_refl _) (by omega) (by omega))
  have hle : ((p : ℤ) ^ t) ^ 2 - (p : ℤ) ^ t - 1 ≤ ((((p : ℤ) ^ t) ^ 2 - (p : ℤ) ^ t - 1) * ((p : ℤ)
    - 1)) := le_mul_of_one_le_right (by omega) (by omega); have h2 : 0 < (((p : ℤ) ^ t) ^ 2 - (p :
    ℤ) ^ t - 1) * ((p : ℤ) - 1) + deltaCharSumInt Fq p t := (by linarith); positivity
/-- For $t > 2$, $\mathbb{Z}$-cast formula for `weightW3`. -/
theorem coe_weightW3 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : (weightW3 Fq p t : ℤ) = ((p
  : ℤ) ^ (2 * (2 * t) - 2) - (p : ℤ) ^ (2 * t - 2)) * ((p : ℤ) - 1) - (p : ℤ) ^ (2 * t - 2) * ((p :
  ℤ) ^ t * ((p : ℤ) - 1) - deltaCharSumInt Fq p t) := Int.toNat_of_nonneg (weightW3_int_pos ht
  hq).le
/-- Positivity of $w_3$ for $t > 2$. -/
theorem weightW3_pos (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : 0 < weightW3 Fq p t := by
  have h := weightW3_int_pos (Fq := Fq) ht hq; rw [← coe_weightW3 ht hq] at h; exact_mod_cast h
/-- For $t > 2$, $\mathbb{Z}$-cast formula for `weightW4`. -/
theorem coe_weightW4 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : (weightW4 Fq p t : ℤ) = ((p
    : ℤ) ^ (2 * (2 * t) - 2) - (p : ℤ) ^ (2 * t - 2)) * ((p : ℤ) - 1) + (p : ℤ) ^ (2 * t - 2) * ((p
    : ℤ) ^ t + deltaCharSumInt Fq p t) := by
  rw [weightW4, Int.toNat_of_nonneg]; have hp2 : (2 : ℤ) ≤ (p : ℤ) :=
    (by exact_mod_cast (Fact.out : p.Prime).two_le); have hS := (deltaCharSumInt_bounds (Fq := Fq)
    ht hq).1; have h1 : (p : ℤ) ^ (2 * t - 2) ≤ (p : ℤ) ^ (2 * (2 * t) - 2) := pow_le_pow_right₀
    (by omega) (by omega); have h2 : 0 < (p : ℤ) ^ (2 * t - 2) := (by positivity); nlinarith
/-- Strict ordering $w_3 < w_1$ for $t > 2$. -/
theorem weightW3_lt_weightW1 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : weightW3 Fq p t <
    weightW1 p t := by
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).two_le); have hS :=
    (deltaCharSumInt_bounds (Fq := Fq) ht hq).2; have hdiff : (weightW1 p t : ℤ) - (weightW3 Fq p t
    : ℤ) = (p : ℤ) ^ (2 * t - 2) * (((p : ℤ) ^ t + 1) * ((p : ℤ) - 1) - deltaCharSumInt Fq p t) :=
    (by rw [coe_weightW1, coe_weightW3 ht hq]; ring)
  have h1 : 0 < (p : ℤ) ^ (2 * t - 2) := (by positivity); have hle : (p : ℤ) ^ t + 1 ≤ ((p : ℤ) ^ t
    + 1) * ((p : ℤ) - 1) := le_mul_of_one_le_right (by positivity) (by omega); have h2 : 0 < ((p :
    ℤ) ^ t + 1) * ((p : ℤ) - 1) - deltaCharSumInt Fq p t := (by linarith); have hpos : (0 : ℤ) <
    (weightW1 p t : ℤ) - (weightW3 Fq p t : ℤ) := (by rw [hdiff]; positivity)
  exact_mod_cast sub_pos.mp hpos
/-- Strict ordering $w_1 < w_4$ for $t > 2$. -/
theorem weightW1_lt_weightW4 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : weightW1 p t <
    weightW4 Fq p t := by
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).two_le); have hS :=
    (deltaCharSumInt_bounds (Fq := Fq) ht hq).1; have hdiff : (weightW4 Fq p t : ℤ) - (weightW1 p t
    : ℤ) = (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^ t + deltaCharSumInt Fq p t - ((p : ℤ) - 1)) :=
    (by rw [coe_weightW4 ht hq, coe_weightW1]; ring)
  have h1 : 0 < (p : ℤ) ^ (2 * t - 2) := (by positivity); have h2 : 0 < (p : ℤ) ^ t +
    deltaCharSumInt Fq p t - ((p : ℤ) - 1) := (by omega); have hpos : (0 : ℤ) < (weightW4 Fq p t :
    ℤ) - (weightW1 p t : ℤ) := (by rw [hdiff]; positivity)
  exact_mod_cast sub_pos.mp hpos
/-- Positivity of $w_4$ for $t > 2$. -/
theorem weightW4_pos (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : 0 < weightW4 Fq p t :=
  weightW1_pos.trans (weightW1_lt_weightW4 ht hq)
/-- For $t > 2$, $w_2 \neq w_1$. -/
theorem weightW2_ne_weightW1 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : weightW2 Fq p t ≠
    weightW1 p t := by
  intro heq; have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).two_le); have
    hdiff : (weightW1 p t : ℤ) - (weightW2 Fq p t : ℤ) = (p : ℤ) ^ (2 * t - 2) * (((p : ℤ) - 1) +
    ((p : ℤ) ^ t - 1) * deltaCharSumInt Fq p t) := (by rw [coe_weightW1, coe_weightW2 ht hq]; ring)
  rw [heq, sub_self] at hdiff; have h1 : (p : ℤ) ^ (2 * t - 2) ≠ 0 := (by positivity); have h2 : ((p
    : ℤ) - 1) + ((p : ℤ) ^ t - 1) * deltaCharSumInt Fq p t = 0 := (mul_eq_zero.mp
    hdiff.symm).resolve_left h1
  have hpt : (p : ℤ) < (p : ℤ) ^ t := by
    simpa only [pow_one] using pow_lt_pow_right₀ (a := (p : ℤ)) (by omega) (by omega : 1 < t)
  rcases lt_trichotomy (deltaCharSumInt Fq p t) 0 with hlt | h0 | hgt
  · have : ((p : ℤ) ^ t - 1) * deltaCharSumInt Fq p t ≤ -((p : ℤ) ^ t - 1) := (by nlinarith);
      linarith
  · rw [h0, mul_zero, add_zero] at h2; omega
  · have : (p : ℤ) ^ t - 1 ≤ ((p : ℤ) ^ t - 1) * deltaCharSumInt Fq p t := (by nlinarith); linarith
/-- For $t > 2$, $w_2 \neq w_3$ if and only if $S \neq p - 1$. -/
theorem weightW2_ne_weightW3_iff (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : weightW2 Fq p t
    ≠ weightW3 Fq p t ↔ deltaCharSumInt Fq p t ≠ (p : ℤ) - 1 := by
  rw [ne_eq, ← Nat.cast_inj (R := ℤ), ← sub_eq_zero]; have hdiff : (weightW2 Fq p t : ℤ) - (weightW3
    Fq p t : ℤ) = (p : ℤ) ^ (2 * t - 2) * (p : ℤ) ^ t * ((p : ℤ) - 1 - deltaCharSumInt Fq p t) :=
    (by rw [coe_weightW2 ht hq, coe_weightW3 ht hq]; ring)
  have h1 : (p : ℤ) ^ (2 * t - 2) * (p : ℤ) ^ t ≠ 0 := by
    have : 0 < (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).pos); positivity
  rw [hdiff, mul_eq_zero, or_iff_right h1, sub_eq_zero, eq_comm]
/-- For $t > 2$, $w_2 \neq w_4$ if and only if $S \neq -1$. -/
theorem weightW2_ne_weightW4_iff (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : weightW2 Fq p t
    ≠ weightW4 Fq p t ↔ deltaCharSumInt Fq p t ≠ -1 := by
  rw [ne_eq, ← Nat.cast_inj (R := ℤ), ← sub_eq_zero]; have hdiff : (weightW4 Fq p t : ℤ) - (weightW2
    Fq p t : ℤ) = (p : ℤ) ^ (2 * t - 2) * (p : ℤ) ^ t * (deltaCharSumInt Fq p t + 1) :=
    (by rw [coe_weightW4 ht hq, coe_weightW2 ht hq]; ring)
  have h1 : (p : ℤ) ^ (2 * t - 2) * (p : ℤ) ^ t ≠ 0 := by
    have : 0 < (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).pos); positivity
  rw [← neg_eq_zero, neg_sub, hdiff, mul_eq_zero, or_iff_right h1, add_eq_zero_iff_eq_neg]

private lemma even_card_of_involutive {α : Type*} (f : α → α)
    (hf_inv : ∀ x, f (f x) = x) :
    ∀ s : Finset α, (∀ x ∈ s, f x ∈ s ∧ f x ≠ x) → Even s.card := by
  classical
  intro s hs
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hfx : f x ∈ s := (hs x hx).1
      have hne_x : f x ≠ x := (hs x hx).2
      let s' := (s.erase x).erase (f x)
      have hs'_ssub : s' ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), fun heq ↦ ?_⟩
        have hx' : x ∈ s' := heq ▸ hx
        simp [s'] at hx'
      have hs'_prop : ∀ y ∈ s', f y ∈ s' ∧ f y ≠ y := by
        intro y hy
        simp only [s', Finset.mem_erase] at hy ⊢
        obtain ⟨hy_ne_fx, hy_ne_x, hy_s⟩ := hy
        have hfy := hs y hy_s
        refine ⟨⟨?_, ?_, hfy.1⟩, hfy.2⟩
        · intro h; apply hy_ne_x; rw [← hf_inv y, h, hf_inv]
        · intro h; apply hy_ne_fx; rw [← hf_inv y, h]
      have heven := ih s' hs'_ssub hs'_prop
      have h1 : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
      have hcard1 := Finset.card_erase_add_one h1
      have hcard2 := Finset.card_erase_add_one hx
      have hcard : s.card = s'.card + 2 := by dsimp [s']; omega
      rw [hcard]
      exact heven.add ⟨1, rfl⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Even.zero

private def lucasS : ℕ → ℤ
  | 0 => 2
  | 1 => -1
  | n + 2 => -lucasS (n + 1) - 2 * lucasS n

private def lucasU : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => -lucasU (n + 1) - 2 * lucasU n

private lemma complex_sqrt_seven_sq : (Complex.I * Real.sqrt 7) ^ 2 = (-7 : ℂ) := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma lucas_binet :
    let α₀ : ℂ := (-1 + Complex.I * Real.sqrt 7) / 2
    let β₀ : ℂ := (-1 - Complex.I * Real.sqrt 7) / 2
    ∀ n : ℕ, (lucasS n : ℂ) = α₀ ^ n + β₀ ^ n ∧
      (lucasU n : ℂ) * (Complex.I * Real.sqrt 7) = α₀ ^ n - β₀ ^ n := by
  intro α₀ β₀ n
  have hsq7 := complex_sqrt_seven_sq
  have hα_sq : α₀ ^ 2 = -α₀ - 2 := by
    dsimp [α₀]; linear_combination (1 / 4 : ℂ) * hsq7
  have hβ_sq : β₀ ^ 2 = -β₀ - 2 := by
    dsimp [β₀]; linear_combination (1 / 4 : ℂ) * hsq7
  have hpair : ∀ k : ℕ,
      ((lucasS k : ℂ) = α₀ ^ k + β₀ ^ k ∧
        (lucasU k : ℂ) * (Complex.I * Real.sqrt 7) = α₀ ^ k - β₀ ^ k) ∧
      ((lucasS (k + 1) : ℂ) = α₀ ^ (k + 1) + β₀ ^ (k + 1) ∧
        (lucasU (k + 1) : ℂ) * (Complex.I * Real.sqrt 7) = α₀ ^ (k + 1) - β₀ ^ (k + 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨by norm_num [lucasS], by simp [lucasU]⟩, ⟨?_, ?_⟩⟩
      · simp [lucasS, α₀, β₀]; ring
      · simp [lucasU, α₀, β₀]; ring
    | succ k ih =>
      refine ⟨ih.2, ⟨?_, ?_⟩⟩
      · simp only [lucasS, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
        rw [ih.2.1, ih.1.1, pow_add α₀ k 2, pow_add β₀ k 2, hα_sq, hβ_sq]
        ring
      · simp only [lucasU, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
        rw [sub_mul, neg_mul, mul_assoc, ih.2.2, ih.1.2, pow_add α₀ k 2, pow_add β₀ k 2,
          hα_sq, hβ_sq]
        ring
  exact (hpair n).1

private lemma lucas_sq_add_seven_sq (n : ℕ) :
    (lucasS n) ^ 2 + 7 * (lucasU n) ^ 2 = 2 ^ (n + 2) := by
  let α₀ : ℂ := (-1 + Complex.I * Real.sqrt 7) / 2
  let β₀ : ℂ := (-1 - Complex.I * Real.sqrt 7) / 2
  have hsq7 := complex_sqrt_seven_sq
  have hαβ : α₀ * β₀ = 2 := by
    dsimp [α₀, β₀]; linear_combination -(1 / 4 : ℂ) * hsq7
  have hb := lucas_binet n
  have hc : ((lucasS n : ℂ) ^ 2 + 7 * (lucasU n : ℂ) ^ 2) = (2 : ℂ) ^ (n + 2) := by
    have h7 : (7 : ℂ) * (lucasU n : ℂ) ^ 2 =
        -((lucasU n : ℂ) * (Complex.I * Real.sqrt 7)) ^ 2 := by
      rw [mul_pow, hsq7]; ring
    rw [h7, hb.1, hb.2]
    calc
      (α₀ ^ n + β₀ ^ n) ^ 2 + -(α₀ ^ n - β₀ ^ n) ^ 2 = 4 * α₀ ^ n * β₀ ^ n := by ring
      _ = 4 * (α₀ * β₀) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = 4 * (2 : ℂ) ^ n := by rw [hαβ]
      _ = (2 : ℂ) ^ (n + 2) := by rw [pow_add]; ring
  exact_mod_cast hc

private lemma lucasS_mod_seven (n : ℕ) :
    (lucasS (n + 6) : ZMod 7) = (lucasS n : ZMod 7) ∧
      (lucasS (n + 7) : ZMod 7) = (lucasS (n + 1) : ZMod 7) := by
  induction n with
  | zero => decide
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change (lucasS (n + 2 + 6) : ZMod 7) = (lucasS (n + 2) : ZMod 7)
    have h1 : lucasS (n + 8) = -lucasS (n + 7) - 2 * lucasS (n + 6) := rfl
    have h2 : lucasS (n + 2) = -lucasS (n + 1) - 2 * lucasS n := rfl
    rw [show n + 2 + 6 = n + 8 by omega, h1, h2]
    push_cast
    rw [ih.1, ih.2]

private lemma lucasS_mod_seven_rem (n : ℕ) :
    (lucasS n : ZMod 7) = (lucasS (n % 6) : ZMod 7) := by
  have hstep : ∀ k r : ℕ, (lucasS (6 * k + r) : ZMod 7) = (lucasS r : ZMod 7) := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 6 * (k + 1) + r = (6 * k + r) + 6 by omega, (lucasS_mod_seven _).1, ih]
  rw [← hstep (n / 6) (n % 6), Nat.div_add_mod]

private lemma exists_sq_of_mul_eq_sq_of_coprime {A B v : ℕ}
    (hA0 : 0 < A) (hv0 : 0 < v) (hcop : Nat.Coprime A B) (hsq : A * B = v ^ 2) :
    ∃ a : ℕ, A = a ^ 2 := by
  let a := Nat.gcd A v
  obtain ⟨A₁, hA⟩ := Nat.gcd_dvd_left A v
  obtain ⟨v₁, hv⟩ := Nat.gcd_dvd_right A v
  have ha0 : 0 < a := Nat.gcd_pos_of_pos_left v hA0
  have hv₁0 : 0 < v₁ := by
    rcases Nat.eq_zero_or_pos v₁ with h0 | hp
    · rw [h0, mul_zero] at hv; omega
    · exact hp
  have hcopAv : Nat.Coprime A₁ v₁ := by
    refine Nat.coprime_of_dvd fun q hqp hqA hqv ↦ ?_
    have hqA' : a * q ∣ A := hA ▸ Nat.mul_dvd_mul_left a hqA
    have hqv' : a * q ∣ v := hv ▸ Nat.mul_dvd_mul_left a hqv
    have hq_dvd_a : a * q ∣ a := Nat.dvd_gcd hqA' hqv'
    have : q ∣ 1 := (Nat.mul_dvd_mul_iff_left ha0).mp (by simpa using hq_dvd_a)
    exact hqp.not_dvd_one this
  have hmul : A₁ * B = a * v₁ ^ 2 := by
    have h1 : a * (A₁ * B) = a * (a * v₁ ^ 2) := by
      calc a * (A₁ * B) = (a * A₁) * B := by ring
        _ = A * B := by rw [← hA]
        _ = v ^ 2 := hsq
        _ = (a * v₁) ^ 2 := by rw [hv]
        _ = a * (a * v₁ ^ 2) := by ring
    exact Nat.mul_left_cancel ha0 h1
  have hv₁_dvd_B : v₁ ^ 2 ∣ B := by
    have hv₁_cop : Nat.Coprime (v₁ ^ 2) A₁ := (hcopAv.symm).pow_left 2
    exact hv₁_cop.dvd_of_dvd_mul_left ⟨a, by linarith [hmul]⟩
  obtain ⟨k, hk⟩ := hv₁_dvd_B
  have hAk : A₁ * k = a := by
    have h1 : (A₁ * k) * v₁ ^ 2 = a * v₁ ^ 2 := by
      calc (A₁ * k) * v₁ ^ 2 = A₁ * (v₁ ^ 2 * k) := by ring
        _ = A₁ * B := by rw [← hk]
        _ = a * v₁ ^ 2 := hmul
    exact Nat.mul_right_cancel (pow_pos hv₁0 2) h1
  have hk_dvd_A : k ∣ A := ⟨A₁ * A₁, by
    rw [hA]
    change a * A₁ = k * (A₁ * A₁)
    rw [← hAk]
    ring⟩
  have hk_dvd_B : k ∣ B := hk ▸ dvd_mul_left k (v₁ ^ 2)
  have hk1 : k = 1 :=
    Nat.dvd_one.mp (by simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hk_dvd_A hk_dvd_B)
  rw [hk1, mul_one] at hAk
  exact ⟨a, by rw [hA, hAk, sq]⟩

private lemma zmod2_units_univ : (Finset.univ : Finset (ZMod 2)ˣ) = {1} := by decide
private lemma zmod2_erase_zero : Finset.univ.erase (0 : ZMod 2) = {1} := by decide

/-- For every prime $p$, $t > 2$, and finite field $\mathbb{F}_q$ of cardinality $p^{2t}$,
$S \neq -1$. -/
theorem deltaCharSumInt_ne_neg_one (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) :
    deltaCharSumInt Fq p t ≠ -1 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hK1 : kloostermanSumCanonical (1 : ZMod 2) = 1 := by
      rw [kloostermanSumCanonical_def, zmod2_units_univ, Finset.sum_singleton]
      have h0 : (1 : ZMod 2) * ((1 : (ZMod 2)ˣ) : ZMod 2) +
          (↑(1 : (ZMod 2)ˣ)⁻¹ : ZMod 2) = 0 := by decide +revert
      rw [h0, AddChar.map_zero_eq_one]
    have hS_cw : (deltaCharSumInt Fq 2 t : ℂ) =
        ∑ i ∈ Finset.range (t / 2 + 1),
          (-1 : ℂ) ^ (t - i) * ((t : ℂ) / ((t - i : ℕ) : ℂ)) * ((t - i).choose i : ℂ) *
            (2 : ℂ) ^ i := by
      rw [coe_deltaCharSumInt_eq_deltaCharSum, deltaCharSum_eq_carlitz_waring (by omega) hq,
        zmod2_erase_zero]
      simp only [Finset.sum_singleton, one_pow, hK1, mul_one]
      norm_cast
    let α₀ : ℂ := (-1 + Complex.I * Real.sqrt 7) / 2
    let β₀ : ℂ := (-1 - Complex.I * Real.sqrt 7) / 2
    have hsum : α₀ + β₀ = -1 := by dsimp [α₀, β₀]; ring
    have hmul : α₀ * β₀ = 2 := by
      have hsq7 := complex_sqrt_seven_sq
      dsimp [α₀, β₀]; linear_combination -(1 / 4 : ℂ) * hsq7
    have hwaring := waring_pow_add_pow α₀ β₀ (by omega : 1 ≤ t)
    have hS_eq_binet : (deltaCharSumInt Fq 2 t : ℂ) = α₀ ^ t + β₀ ^ t := by
      rw [hS_cw, hwaring]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : 2 * i ≤ t := by
        rw [Finset.mem_range] at hi; omega
      rw [hmul, hsum]
      have hneg : (-1 : ℂ) ^ i * (-1 : ℂ) ^ (t - 2 * i) = (-1 : ℂ) ^ (t - i) := by
        rw [← pow_add, show i + (t - 2 * i) = t - i by omega]
      calc
        (-1 : ℂ) ^ (t - i) * ((t : ℂ) / ((t - i : ℕ) : ℂ)) * ((t - i).choose i : ℂ) *
            (2 : ℂ) ^ i
          = ((-1 : ℂ) ^ i * (-1 : ℂ) ^ (t - 2 * i)) *
              ((t : ℂ) / ((t - i : ℕ) : ℂ)) * ((t - i).choose i : ℂ) * (2 : ℂ) ^ i := by
              rw [hneg]
        _ = (-1 : ℂ) ^ i * ((t : ℂ) / ((t - i : ℕ) : ℂ)) * ((t - i).choose i : ℂ) *
              (2 : ℂ) ^ i * (-1 : ℂ) ^ (t - 2 * i) := by ring
    have hS_eq_lucas : deltaCharSumInt Fq 2 t = lucasS t := by
      apply Int.cast_injective (α := ℂ)
      rw [hS_eq_binet, (lucas_binet t).1]
    intro hneg1
    have hls : lucasS t = -1 := hS_eq_lucas.symm.trans hneg1
    have hmod7 : (lucasS (t % 6) : ZMod 7) = (-1 : ZMod 7) := by
      rw [← lucasS_mod_seven_rem t, hls]; simp
    have htmod6 : t % 6 = 1 := by
      have hlt : t % 6 < 6 := Nat.mod_lt t (by decide)
      interval_cases hrem : t % 6
      · exact absurd hmod7 (by decide)
      · rfl
      · exact absurd hmod7 (by decide)
      · exact absurd hmod7 (by decide)
      · exact absurd hmod7 (by decide)
      · exact absurd hmod7 (by decide)
    let m := t / 6
    have hm1 : 1 ≤ m := by omega
    have ht_eq : t = 6 * m + 1 := by omega
    let k := 2 * m + 1
    have hk3 : 3 ≤ k := by omega
    have ht2 : t + 2 = 3 * k := by omega
    let A := 2 ^ k - 1
    let B := 2 ^ (2 * k) + 2 ^ k + 1
    let v := (lucasU t).natAbs
    have hRN := lucas_sq_add_seven_sq t
    rw [hls, ht2] at hRN
    have hv_sq : (v : ℤ) ^ 2 = (lucasU t) ^ 2 := by simp [v]
    have h7v : 7 * v ^ 2 = 2 ^ (3 * k) - 1 := by
      apply Nat.cast_injective (R := ℤ)
      have h1le : 1 ≤ 2 ^ (3 * k) := Nat.one_le_pow _ _ (by decide)
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le, Nat.cast_pow]
      push_cast
      linarith [hRN, hv_sq]
    have hAB_eq : A * B = 2 ^ (3 * k) - 1 := by
      apply Nat.cast_injective (R := ℤ)
      have h1le1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have h1le3 : 1 ≤ 2 ^ (3 * k) := Nat.one_le_pow _ _ (by decide)
      rw [Nat.cast_mul, Nat.cast_sub h1le1, Nat.cast_sub h1le3]
      simp only [B, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
      rw [show (2 : ℤ) ^ (2 * k) = ((2 : ℤ) ^ k) ^ 2 by rw [← pow_mul, mul_comm 2 k],
        show (2 : ℤ) ^ (3 * k) = ((2 : ℤ) ^ k) ^ 3 by rw [← pow_mul, mul_comm 3 k]]
      ring
    have hAB_mul : A * B = 7 * v ^ 2 := hAB_eq.trans h7v.symm
    have hA_pos : 0 < A := by
      have : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
      omega
    have hB_pos : 0 < B := by positivity
    have hv_pos : 0 < v := by
      rcases Nat.eq_zero_or_pos v with h0 | hp
      · rw [h0, sq, mul_zero, mul_zero] at hAB_mul; nlinarith
      · exact hp
    have hcopAB : Nat.Coprime A B := by
      have hBA : B = A * (A + 3) + 3 := by
        have h1le1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
        dsimp [A, B]
        apply Nat.cast_injective (R := ℤ)
        push_cast [h1le1]
        rw [show (2 : ℤ) ^ (2 * k) = ((2 : ℤ) ^ k) ^ 2 by rw [← pow_mul, mul_comm 2 k]]
        ring
      have hnot3 : ¬ 3 ∣ A := by
        have hpow_mod : 2 ^ k % 3 = 2 := by
          have hk_eq : 2 ^ k = (4 ^ m) * 2 := by
            dsimp [k]; rw [pow_add, pow_mul]; norm_num
          rw [hk_eq, Nat.mul_mod, Nat.pow_mod]
          norm_num
        omega
      refine Nat.coprime_of_dvd fun q hqp hqA hqB ↦ ?_
      have hq3 : q ∣ 3 := by
        have : q ∣ A * (A + 3) + 3 := hBA ▸ hqB
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hqA (A + 3))).mp this
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3 with hq1 | rfl
      · exact hqp.ne_one hq1
      · exact hnot3 hqA
    have h7dvd : 7 ∣ A * B := ⟨v ^ 2, hAB_mul⟩
    rcases (by decide : Nat.Prime 7).dvd_mul.mp h7dvd with h7A | h7B
    · obtain ⟨A', hA'⟩ := h7A
      have hcop' : Nat.Coprime A' B := hcopAB.coprime_dvd_left (hA' ▸ dvd_mul_left A' 7)
      have hsq' : B * A' = v ^ 2 := Nat.mul_left_cancel (by decide : 0 < 7) (by
        calc 7 * (B * A') = (7 * A') * B := by ring
          _ = A * B := by rw [← hA']
          _ = 7 * v ^ 2 := hAB_mul)
      obtain ⟨b, hb⟩ := exists_sq_of_mul_eq_sq_of_coprime hB_pos hv_pos hcop'.symm hsq'
      have hlow : (2 ^ k) ^ 2 < B := by
        dsimp [B]; rw [← pow_mul, mul_comm 2 k]; omega
      have hhigh : B < (2 ^ k + 1) ^ 2 := by
        dsimp [B]; rw [show 2 ^ (2 * k) = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm 2 k]]
        have h2k_pos : 0 < 2 ^ k := by positivity
        nlinarith
      rw [hb] at hlow hhigh
      have h1 : 2 ^ k < b := lt_of_not_ge fun hle ↦
        not_le_of_gt hlow (Nat.pow_le_pow_left hle 2)
      have h2 : b < 2 ^ k + 1 := lt_of_not_ge fun hle ↦
        not_le_of_gt hhigh (Nat.pow_le_pow_left hle 2)
      omega
    · obtain ⟨B', hB'⟩ := h7B
      have hcop' : Nat.Coprime A B' := hcopAB.coprime_dvd_right (hB' ▸ dvd_mul_left B' 7)
      have hsq' : A * B' = v ^ 2 := Nat.mul_left_cancel (by decide : 0 < 7) (by
        calc 7 * (A * B') = A * (7 * B') := by ring
          _ = A * B := by rw [← hB']
          _ = 7 * v ^ 2 := hAB_mul)
      obtain ⟨a, ha⟩ := exists_sq_of_mul_eq_sq_of_coprime hA_pos hv_pos hcop' hsq'
      have hA_mod4 : A % 4 = 3 := by
        have h4dvd : 4 ∣ 2 ^ k := by
          rw [show k = 2 + (k - 2) by omega, pow_add]; exact dvd_mul_right 4 _
        omega
      have ha_mod4 : a ^ 2 % 4 ≠ 3 := by
        rw [Nat.pow_mod]
        have hlt4 : a % 4 < 4 := Nat.mod_lt a (by decide)
        interval_cases (a % 4) <;> decide
      exact ha_mod4 (ha ▸ hA_mod4)
  · have hp_odd : Odd p := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2 |> Nat.odd_iff.mpr
    have hS := deltaCharSumInt_eq_mul_card_sub (Fq := Fq) (by omega : 0 < t) hq
    let S0 := (deltaSet Fq p t).filter fun x ↦ trace1m Fq p x = 0
    have hS0_even : Even S0.card := by
      have : CharP Fq p := charP_of_algebra_zmod
      have h2ne : (2 : Fq) ≠ 0 := by
        intro h0
        have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff Fq p 2).mp (by simpa using h0)
        have hp2_le : 2 ≤ p := (Fact.out : p.Prime).two_le
        have : p = 2 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp2_le
        exact hp2 this
      have hpt1_even : Even (p ^ t + 1) := hp_odd.pow.add_odd odd_one
      refine even_card_of_involutive (fun x : Fq ↦ -x) neg_neg S0 fun x hx ↦ ?_
      simp only [S0, Finset.mem_filter, mem_deltaSet_iff] at hx ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [neg_eq_neg_one_mul, mul_pow, hpt1_even.neg_one_pow, one_mul, hx.1]
      · rw [map_neg, hx.2, neg_zero]
      · intro hneg
        have hx0 : x = 0 := by
          have : (2 : Fq) * x = 0 := by
            calc (2 : Fq) * x = x + x := two_mul x
              _ = x + (-x) := by nth_rw 2 [← hneg]
              _ = 0 := add_neg_cancel x
          exact (mul_eq_zero.mp this).resolve_left h2ne
        have : (0 : Fq) ^ (p ^ t + 1) = 1 := hx0 ▸ hx.1
        rw [zero_pow (Nat.succ_ne_zero _)] at this
        exact zero_ne_one this
    have hS0_mod2 : S0.card % 2 = 0 := Nat.even_iff.mp hS0_even
    have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
    have hpt_mod2 : (p ^ t) % 2 = 1 := by rw [Nat.pow_mod, hp_mod2, one_pow]; norm_num
    have hS0_mod2Z : (S0.card : ℤ) % 2 = 0 := by exact_mod_cast hS0_mod2
    have hpt_mod2Z : ((p : ℤ) ^ t) % 2 = 1 := by
      have : ((p ^ t : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast hpt_mod2
      simpa using this
    have hmul_even : ((p : ℤ) * (S0.card : ℤ)) % 2 = 0 := by simp [Int.mul_emod, hS0_mod2Z]
    intro hneg1
    have hS' : (p : ℤ) * (S0.card : ℤ) - ((p : ℤ) ^ t + 1) = -1 := hS.symm.trans hneg1
    have hmod := congrArg (· % 2) hS'
    rw [Int.sub_emod, hmul_even, Int.add_emod, hpt_mod2Z] at hmod
    norm_num at hmod

/-- For every prime $p$ and $t > 2$, $w_2 \neq w_4$. -/
theorem weightW2_ne_weightW4 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) :
    weightW2 Fq p t ≠ weightW4 Fq p t :=
  (weightW2_ne_weightW4_iff ht hq).mpr (deltaCharSumInt_ne_neg_one ht hq)
/-- Four-case evaluation of `hammingNorm (codewordMap Fq p t (a, b))` for $(a, b) \neq (0, 0)$
matching Table 1 and Lemma 4.2. -/
theorem hammingNorm_codewordMap_eq {α : Fq} (ht : 2
    < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hα : orderOf α = p ^ (2 * t) - 1) {a b : Fq} (hab :
    (a, b) ≠ (0, 0)) : hammingNorm (codewordMap Fq p t (a, b)) = if ¬ memBaseFieldUnits p a then
    weightW1 p t else if b = 0 then weightW2 Fq p t else if trace1m Fq p ((gammaTraceZeroRep α p t
    (by omega) hq hα b) ^ (p ^ t - 1)) = 0 then weightW3 Fq p t else weightW4 Fq p t := by
  apply Nat.cast_injective (R := ℤ); rw [hammingNorm_codewordMap, Nat.cast_sub
    (zeroCountD_le_card_definingSet a b), card_definingSet (by omega) hq]; have hpos : 1 ≤ p ^ (2 *
    (2 * t) - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos; rw [Nat.cast_sub hpos,
    Nat.cast_pow, Nat.cast_one, zeroCountD_eq_ite (by omega) hq hα hab]; have hpow : (p : ℤ) ^ (2 *
    (2 * t) - 1) = (p : ℤ) ^ (2 * (2 * t) - 2) * (p : ℤ) :=
    (by rw [← pow_succ, show 2 * (2 * t) - 2 + 1 = 2 * (2 * t) - 1 by omega]); have hpow3 : (p : ℤ)
    ^ (3 * t - 2) = (p : ℤ) ^ (2 * t - 2) * (p : ℤ) ^ t :=
    (by rw [← pow_add, show 2 * t - 2 + t = 3 * t - 2 by omega])
  split_ifs
  · rw [coe_weightW2 ht hq, hpow]; ring
  · rw [coe_weightW3 ht hq, hpow, hpow3]; ring
  · rw [coe_weightW4 ht hq, hpow, hpow3]; ring
  · rw [coe_weightW1, hpow]; ring
/-- For $t > 2$, `codewordMap Fq p t` is injective. -/
theorem codewordMap_injective (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : Function.Injective
    (codewordMap Fq p t) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hord_g : orderOf (g : Fq) = p ^ (2 * t) - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hq]
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ab hab; by_contra hne; have hnorm :
    hammingNorm (codewordMap Fq p t ab) = 0 := hammingNorm_eq_zero.mpr (LinearMap.mem_ker.mp hab)
  have hpos : 0 < hammingNorm (codewordMap Fq p t (ab.1, ab.2)) := by
    rw [hammingNorm_codewordMap_eq (α := (g : Fq)) ht hq hord_g hne]
    split_ifs
    · exact weightW2_pos ht hq
    · exact weightW3_pos ht hq
    · exact weightW4_pos ht hq
    · exact weightW1_pos
  exact hpos.ne' hnorm
/-- For $t > 2$ and $|\mathbb{F}_q| = p^{2t}$, the dimension of $C_D$ over $\mathbb{F}_p$ is $2m =
2(2t) = 4t$. -/
theorem finrank_codeCD (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : Module.finrank (ZMod p)
    (codeCD Fq p t) = 2 * (2 * t) := by
  rw [codeCD, LinearMap.finrank_range_of_inj (codewordMap_injective ht hq), Module.finrank_prod,
    finrank_eq_two_mul hq, ← two_mul]
/-- For $t > 2$ and $|\mathbb{F}_q| = p^{2t}$, $|C_D| = p^{2(2t)}$. -/
theorem natCard_codeCD (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : Nat.card (codeCD Fq p t)
    = p ^ (2 * (2 * t)) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := codeCD Fq p t), finrank_codeCD ht hq,
    Nat.card_zmod]
/-- **Lemma 4.3 (dual weight-1 count)**: the dual code $C_D^\perp$ has no codewords
of Hamming weight $1$ ($A_1^\perp = 0$). -/
theorem weightDistribution_one_euclideanDual_codeCD (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 *
    t)) : (Submodule.euclideanDual (codeCD Fq p t) : Set (definingSet Fq p t → ZMod
    p)).weightDistribution 1 = 0 := by
  by_contra hne; have hfin : (Submodule.euclideanDual (codeCD Fq p t) : Set (definingSet Fq p t →
    ZMod p)).Finite := Set.toFinite _; obtain ⟨y, hy_dual, hy_wt⟩ :=
    (Set.weightDistribution_ne_zero_iff hfin).mp hne; rw [hammingNorm, Finset.card_eq_one] at hy_wt;
    obtain ⟨xy₀, hsupp⟩ := hy_wt; have hxy₀_mem : xy₀ ∈ Finset.univ.filter (fun xy : definingSet Fq
    p t ↦ y xy ≠ 0) := (by rw [hsupp]; exact Finset.mem_singleton_self xy₀)
  have hy₀_ne : y xy₀ ≠ 0 := (Finset.mem_filter.mp hxy₀_mem).2
  have hy_eq_zero : ∀ xy : definingSet Fq p t, xy ≠ xy₀ → y xy = 0 := fun xy hxy ↦ by
    by_contra hy_ne; have hmem : xy ∈ ({xy₀} : Finset (definingSet Fq p t)) :=
      (by rw [← hsupp]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ne⟩)
    exact hxy (Finset.mem_singleton.mp hmem)
  have hdot_zero (a b : Fq) : trace1m Fq p (a * xy₀.1.1 + b * xy₀.1.2) = 0 := by
    have horth := Submodule.mem_euclideanDual.mp hy_dual (codewordMap Fq p t (a, b)) ⟨(a, b), rfl⟩;
      rw [dotProduct, Finset.sum_eq_single xy₀ (fun xy _ hxy ↦ by rw [hy_eq_zero xy hxy, mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at horth; exact (mul_eq_zero.mp horth).resolve_right
      hy₀_ne
  obtain ⟨u, hu⟩ := trace1m_surjective ht hq (1 : ZMod p); have hxy₀_ne : xy₀.1 ≠ (0, 0) :=
    (mem_definingSet_iff.mp xy₀.2).1
  by_cases hx0 : xy₀.1.1 = 0
  · have hy0 : xy₀.1.2 ≠ 0 := fun h ↦ hxy₀_ne (Prod.ext hx0 h); have h1 := hdot_zero 0 (u *
      (xy₀.1.2)⁻¹); rw [zero_mul, zero_add, inv_mul_cancel_right₀ hy0, hu] at h1; exact one_ne_zero
      h1
  · have h1 := hdot_zero (u * (xy₀.1.1)⁻¹) 0; rw [zero_mul, add_zero, inv_mul_cancel_right₀ hx0, hu]
      at h1; exact one_ne_zero h1
/-- **Lemma 4.3 (lower bound)**: $2 \le d(C_D^\perp)$. -/
theorem two_le_hammingMinDist_euclideanDual_codeCD (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    : 2 ≤ (Submodule.euclideanDual (codeCD Fq p t) : Set (definingSet Fq p t → ZMod
    p)).hammingMinDist := by
  let Cperp := Submodule.euclideanDual (codeCD Fq p t); have hfin : (Cperp : Set (definingSet Fq p t
    → ZMod p)).Finite := Set.toFinite _; rw [show (Cperp : Set (definingSet Fq p t → ZMod p)) =
    (Cperp.toAddSubgroup : Set (definingSet Fq p t → ZMod p)) from rfl,
    Set.hammingMinDist_eq_sInf_weightDistribution hfin]
  have hcard_D : 4 * t < Fintype.card (definingSet Fq p t) := by
    rw [Fintype.card_coe, card_definingSet ht hq]; have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hpow : 2 ^ (4 * t - 1) ≤ p ^ (2 * (2 * t) - 1) := by
      rw [show 2 * (2 * t) - 1 = 4 * t - 1 by omega]; exact Nat.pow_le_pow_left hp2 _
    have h4t : ∀ k : ℕ, 1 ≤ k → 4 * k + 1 < 2 ^ (4 * k - 1) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        have : 2 ^ (4 * (k + 1) - 1) = 16 * 2 ^ (4 * k - 1) :=
          (by rw [show 4 * (k + 1) - 1 = (4 * k - 1) + 4 by omega, pow_add]; ring)
        omega
    have := h4t t ht; omega
  have hfinrank_le : Module.finrank (ZMod p) (codeCD Fq p t) ≤ 4 * t := by
    refine (LinearMap.finrank_range_le (codewordMap Fq p t)).trans_eq ?_
    rw [Module.finrank_prod, finrank_eq_two_mul hq]; omega
  have hfinrank_perp : 0 < Module.finrank (ZMod p) Cperp := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual (codeCD Fq p t); change Module.finrank
      (ZMod p) (codeCD Fq p t) + Module.finrank (ZMod p) Cperp = Fintype.card (definingSet Fq p t)
      at hsum; omega
  have hne : {w : ℕ | 0 < w ∧ (Cperp : Set (definingSet Fq p t → ZMod p)).weightDistribution w ≠
      0}.Nonempty := by
    have hcard_perp : 1 < Nat.card Cperp := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := Cperp), Nat.card_zmod]; exact
        Nat.one_lt_pow hfinrank_perp.ne' (Fact.out : p.Prime).one_lt
    have : Nontrivial Cperp := Finite.one_lt_card_iff_nontrivial.mp hcard_perp; obtain ⟨y, hy_ne⟩ :=
      exists_ne (0 : Cperp); have hy0 : (y : definingSet Fq p t → ZMod p) ≠ 0 := fun h ↦ hy_ne
      (Subtype.ext h); exact ⟨hammingNorm (y : definingSet Fq p t → ZMod p), hammingNorm_pos_iff.mpr
      hy0, (Set.weightDistribution_ne_zero_iff hfin).mpr ⟨y.1, y.2, rfl⟩⟩
  refine le_csInf hne fun w ⟨hw_pos, hw_ne⟩ ↦ ?_
  by_contra hlt; have hw1 : w = 1 := (by omega); subst hw1; exact hw_ne
    (weightDistribution_one_euclideanDual_codeCD ht hq)
/-- **Lemma 4.3 (upper bound via Hamming sphere-packing bound)**: for $t > 2$,
$d(C_D^\perp) \le 4$. -/
theorem hammingMinDist_euclideanDual_codeCD_le_four (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 *
    t)) : (Submodule.euclideanDual (codeCD Fq p t) : Set (definingSet Fq p t → ZMod
    p)).hammingMinDist ≤ 4 := by
  by_contra hgt; push Not at hgt; let Cperp := Submodule.euclideanDual (codeCD Fq p t); set n :=
    Fintype.card (definingSet Fq p t); have hn_eq : n = p ^ (2 * (2 * t) - 1) - 1 :=
    (by dsimp [n]; rw [Fintype.card_coe, card_definingSet (by omega) hq]); have hsp :=
    TauCeti.sphere_packing_bound (C := (Cperp : Set (definingSet Fq p t → ZMod p))) (t := 2) (Or.inr
    hgt); rw [ZMod.card] at hsp
  have hdual_card : p ^ (2 * (2 * t)) * Nat.card (Cperp : Set (definingSet Fq p t → ZMod p)) = p ^ n
      := by
    have h := Submodule.natCard_mul_natCard_euclideanDual (codeCD Fq p t); rw [Nat.card_zmod,
      natCard_codeCD ht hq] at h; exact h
  have hmul := Nat.mul_le_mul_left (p ^ (2 * (2 * t))) hsp; rw [← mul_assoc, hdual_card] at hmul;
    have hpn_pos : 0 < p ^ n := Nat.pos_of_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero);
    have hvol_le : TauCeti.hammingBallVolume p n 2 ≤ p ^ (2 * (2 * t)) := Nat.le_of_mul_le_mul_left
    (hmul.trans_eq (mul_comm _ _)) hpn_pos; have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hn_gt : p ^ (2 * t + 1) + 1 ≤ n := by
    rw [hn_eq]
    have h1 : p ^ (2 * t + 1) + 2 ≤ 2 * p ^ (2 * t + 1) := by
      have : 2 ≤ p ^ (2 * t + 1) := le_trans hp2 (Nat.le_self_pow (by omega) _); omega
    have h2 : 2 * p ^ (2 * t + 1) ≤ p ^ (2 * (2 * t) - 1) := by
      calc 2 * p ^ (2 * t + 1) ≤ p * p ^ (2 * t + 1) := Nat.mul_le_mul_right _ hp2
        _ = p ^ (2 * t + 2) := (pow_succ' p (2 * t + 1)).symm
        _ ≤ p ^ (2 * (2 * t) - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hchoose_gt : p ^ (2 * (2 * t)) < n.choose 2 := by
    rw [Nat.choose_two_right]
    have hprod : 2 * p ^ (2 * (2 * t)) + 2 ≤ n * (n - 1) := by
      have hp_pos : 0 < p ^ (2 * (2 * t)) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      calc 2 * p ^ (2 * (2 * t)) + 2 ≤ 4 * p ^ (2 * (2 * t)) := by omega
        _ ≤ p ^ 2 * p ^ (2 * (2 * t)) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = p ^ (2 * t + 1) * p ^ (2 * t + 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ (n - 1) * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
    omega
  have hvol_gt : p ^ (2 * (2 * t)) < TauCeti.hammingBallVolume p n 2 := by
    rw [TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_succ,
      TauCeti.hammingBallVolume_zero_right, TauCeti.hammingSphereVolume_def,
      TauCeti.hammingSphereVolume_def]; have h2 : n.choose 2 ≤ n.choose (1 + 1) * (p - 1) ^ (1 + 1)
      := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))); omega
  exact hvol_gt.not_ge hvol_le
/-- **Lemma 4.3 (combined bounds)**: for $t > 2$, $2 \le d(C_D^\perp) \le 4$. -/
theorem hammingMinDist_euclideanDual_codeCD_bounds (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t))
  : 2 ≤ (Submodule.euclideanDual (codeCD Fq p t) : Set (definingSet Fq p t → ZMod p)).hammingMinDist
  ∧ (Submodule.euclideanDual (codeCD Fq p t) : Set (definingSet Fq p t → ZMod p)).hammingMinDist ≤ 4
  := ⟨two_le_hammingMinDist_euclideanDual_codeCD (by omega) hq,
  hammingMinDist_euclideanDual_codeCD_le_four ht hq⟩
/-- Exact formula for `freqW3` in terms of `|{x ∈ Δ : trace1m Fq p x = 0}|`. -/
theorem freqW3_eq_mul_card (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : freqW3 Fq p t = (p -
    1) * (p ^ t - 1) * ((deltaSet Fq p t).filter fun x ↦ trace1m Fq p x = 0).card := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos; have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr
    hp_pos.ne'; have hpt1 : 1 ≤ p ^ t := Nat.one_le_pow t p hp_pos; rw [freqW3,
    deltaCharSumInt_eq_mul_card_sub ht hq]
  have hnum : ((p : ℤ) - 1) * ((p : ℤ) ^ (2 * t) - 1) + ((p : ℤ) ^ (t + 1) - (p : ℤ) ^ t - (p : ℤ) +
      1) * ((p : ℤ) * (((deltaSet Fq p t).filter fun x ↦ trace1m Fq p x = 0).card : ℤ) - ((p : ℤ) ^
      t + 1)) = ((((p - 1) * (p ^ t - 1) * ((deltaSet Fq p t).filter fun x ↦ trace1m Fq p x =
      0).card : ℕ) : ℤ)) * (p : ℤ) := by
    push_cast [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_sub hpt1]; rw [pow_succ, mul_comm
      2 t, pow_mul]; ring
  rw [hnum, Int.mul_ediv_cancel _ hp_ne, Int.toNat_natCast]
/-- Exact formula for `freqW4` in terms of `|{x ∈ Δ : trace1m Fq p x = 0}|`. -/
theorem freqW4_eq_mul_card (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : freqW4 Fq p t = (p -
    1) * (p ^ t - 1) * ((p ^ t + 1) - ((deltaSet Fq p t).filter fun x ↦ trace1m Fq p x = 0).card) :=
    by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos; have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr
    hp_pos.ne'; have hpt1 : 1 ≤ p ^ t := Nat.one_le_pow t p hp_pos; have hle_delta : ((deltaSet Fq p
    t).filter fun x ↦ trace1m Fq p x = 0).card ≤ p ^ t + 1 := (Finset.card_filter_le _ _).trans_eq
    (card_deltaSet ht hq); rw [freqW4, deltaCharSumInt_eq_mul_card_sub ht hq]
  have hnum : ((p : ℤ) ^ 2 - 2 * (p : ℤ) + 1) * ((p : ℤ) ^ (2 * t) - 1) - ((p : ℤ) ^ (t + 1) - (p :
      ℤ) ^ t - (p : ℤ) + 1) * ((p : ℤ) * (((deltaSet Fq p t).filter fun x ↦ trace1m Fq p x = 0).card
      : ℤ) - ((p : ℤ) ^ t + 1)) = ((((p - 1) * (p ^ t - 1) * ((p ^ t + 1) - ((deltaSet Fq p
      t).filter fun x ↦ trace1m Fq p x = 0).card) : ℕ) : ℤ)) * (p : ℤ) := by
    push_cast [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_sub hpt1, Nat.cast_sub hle_delta];
      rw [pow_succ, mul_comm 2 t, pow_mul]; ring
  rw [hnum, Int.mul_ediv_cancel _ hp_ne, Int.toNat_natCast]
/-- $\mathbb{Z}$-cast formula for `(p : ℤ) * (freqW3 Fq p t : ℤ)`. -/
theorem mul_coe_freqW3 (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : (p : ℤ) * (freqW3 Fq p t
    : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) ^ (2 * t) - 1) + ((p : ℤ) ^ (t + 1) - (p : ℤ) ^ t - (p : ℤ) + 1)
    * deltaCharSumInt Fq p t := by
  have hpt1 : 1 ≤ p ^ t := Nat.one_le_pow t p (Fact.out : p.Prime).pos; rw [freqW3_eq_mul_card ht
    hq, deltaCharSumInt_eq_mul_card_sub ht hq]; push_cast [Nat.cast_sub (Fact.out : p.Prime).one_le,
    Nat.cast_sub hpt1]; rw [pow_succ, mul_comm 2 t, pow_mul]; ring
/-- $\mathbb{Z}$-cast formula for `(p : ℤ) * (freqW4 Fq p t : ℤ)`. -/
theorem mul_coe_freqW4 (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : (p : ℤ) * (freqW4 Fq p t
    : ℤ) = ((p : ℤ) ^ 2 - 2 * (p : ℤ) + 1) * ((p : ℤ) ^ (2 * t) - 1) - ((p : ℤ) ^ (t + 1) - (p : ℤ)
    ^ t - (p : ℤ) + 1) * deltaCharSumInt Fq p t := by
  have hpt1 : 1 ≤ p ^ t := Nat.one_le_pow t p (Fact.out : p.Prime).pos; have hle_delta : ((deltaSet
    Fq p t).filter fun x ↦ trace1m Fq p x = 0).card ≤ p ^ t + 1 := (Finset.card_filter_le _
    _).trans_eq (card_deltaSet ht hq); rw [freqW4_eq_mul_card ht hq, deltaCharSumInt_eq_mul_card_sub
    ht hq]; push_cast [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_sub hpt1, Nat.cast_sub
    hle_delta]; rw [pow_succ, mul_comm 2 t, pow_mul]; ring
/-- For $t > 2$, `0 < freqW3 Fq p t`. -/
theorem freqW3_pos (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : 0 < freqW3 Fq p t := by
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).two_le); have hS :=
    (deltaCharSumInt_bounds (Fq := Fq) ht hq).1; have hmul := mul_coe_freqW3 (Fq := Fq) (by omega)
    hq; have hfac : (p : ℤ) * (freqW3 Fq p t : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) ^ t - 1) * ((p : ℤ) ^ t
    + 1 + deltaCharSumInt Fq p t) := (by rw [hmul, mul_comm 2 t, pow_mul, pow_succ]; ring)
  have h1 : 0 < (p : ℤ) - 1 := (by omega); have h2 : 0 < (p : ℤ) ^ t - 1 :=
    (by have : (1 : ℤ) < (p : ℤ) ^ t := one_lt_pow₀ (by omega) (by omega); omega)
  have h3 : 0 < (p : ℤ) ^ t + 1 + deltaCharSumInt Fq p t := (by omega); have hpos : 0 < (p : ℤ) *
    (freqW3 Fq p t : ℤ) := (by rw [hfac]; positivity)
  exact_mod_cast pos_of_mul_pos_right hpos (by omega)
/-- For $t > 2$, `0 < freqW4 Fq p t`. -/
theorem freqW4_pos (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : 0 < freqW4 Fq p t := by
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).two_le); have hS :=
    (deltaCharSumInt_bounds (Fq := Fq) ht hq).2; have hmul := mul_coe_freqW4 (Fq := Fq) (by omega)
    hq; have hfac : (p : ℤ) * (freqW4 Fq p t : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) ^ t - 1) * (((p : ℤ) -
    1) * ((p : ℤ) ^ t + 1) - deltaCharSumInt Fq p t) :=
    (by rw [hmul, mul_comm 2 t, pow_mul, pow_succ]; ring)
  have h1 : 0 < (p : ℤ) - 1 := (by omega); have h2 : 0 < (p : ℤ) ^ t - 1 :=
    (by have : (1 : ℤ) < (p : ℤ) ^ t := one_lt_pow₀ (by omega) (by omega); omega)
  have hle : (p : ℤ) ^ t + 1 ≤ ((p : ℤ) - 1) * ((p : ℤ) ^ t + 1) := le_mul_of_one_le_left
    (by positivity) (by omega); have h3 : 0 < ((p : ℤ) - 1) * ((p : ℤ) ^ t + 1) - deltaCharSumInt Fq
    p t := (by linarith); have hpos : 0 < (p : ℤ) * (freqW4 Fq p t : ℤ) :=
    (by rw [hfac]; positivity)
  exact_mod_cast pos_of_mul_pos_right hpos (by omega)
/-- $\mathbb{Z}$-cast formula for `freqW1`. -/
private lemma coe_freqW1 (ht : 0 < t) : (freqW1 p t : ℤ) = (p : ℤ) ^ (2 * t) * ((p : ℤ) ^ (2 * t) -
    (p : ℤ) + 1) - 1 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos; have hp_le : p ≤ p ^ (2 * t) := le_self_pow₀
    (Fact.out : p.Prime).one_le (by omega); have hmul_pos : 1 ≤ p ^ (2 * t) * (p ^ (2 * t) - p + 1)
    := Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ hp_pos.ne')) (by omega); rw [freqW1];
    push_cast [Nat.cast_sub hmul_pos, Nat.cast_sub hp_le]; rfl
/-- First Pless power-moment identity for the Table 1 frequencies (lines 422--423): $A_{w_1}
+ A_{w_2} + A_{w_3} + A_{w_4} = p^{2m} - 1 = p^{2(2t)} - 1$. -/
theorem freqW1_add_freqW2_add_freqW3_add_freqW4_eq (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    : freqW1 p t + freqW2 p + freqW3 Fq p t + freqW4 Fq p t = p ^ (2 * (2 * t)) - 1 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos; have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr
    hp_pos.ne'; apply Nat.cast_injective (R := ℤ); apply mul_left_cancel₀ hp_ne; have h1 := congrArg
    ((p : ℤ) * ·) (coe_freqW1 (p := p) ht); have h2 : (p : ℤ) * (freqW2 p : ℤ) = (p : ℤ) * ((p : ℤ)
    - 1) := (by rw [freqW2, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]); have h3 :=
    mul_coe_freqW3 (Fq := Fq) ht hq; have h4 := mul_coe_freqW4 (Fq := Fq) ht hq
  have hrhs : (p : ℤ) * ((p ^ (2 * (2 * t)) - 1 : ℕ) : ℤ) = (p : ℤ) * (((p : ℤ) ^ (2 * t)) ^ 2 - 1)
      := by
    have hpos : 1 ≤ p ^ (2 * (2 * t)) := Nat.one_le_pow _ _ hp_pos; rw [Nat.cast_sub hpos,
      Nat.cast_pow, Nat.cast_one, mul_comm 2 (2 * t), pow_mul]
  push_cast; rw [hrhs]; linear_combination h1 + h2 + h3 + h4
/-- Second Pless power-moment identity for the Table 1 weights and frequencies (lines 422--424):
$\sum_{i = 1}^4 w_i A_{w_i} = (p - 1) p^{2m - 1} (p^{2m - 1} - 1)$. -/
theorem sum_weight_mul_freq_eq_pless_one (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) :
    (weightW1 p t : ℤ) * (freqW1 p t : ℤ) + (weightW2 Fq p t : ℤ) * (freqW2 p : ℤ) + (weightW3 Fq p
    t : ℤ) * (freqW3 Fq p t : ℤ) + (weightW4 Fq p t : ℤ) * (freqW4 Fq p t : ℤ) = ((p : ℤ) - 1) * (p
    : ℤ) ^ (2 * (2 * t) - 1) * ((p : ℤ) ^ (2 * (2 * t) - 1) - 1) := by
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero; apply
    mul_left_cancel₀ hp_ne; have hf1 := coe_freqW1 (p := p) (by omega : 0 < t); have hf2 : (freqW2 p
    : ℤ) = (p : ℤ) - 1 := (by rw [freqW2, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]);
    have hf3 := mul_coe_freqW3 (Fq := Fq) (by omega) hq; have hf4 := mul_coe_freqW4 (Fq := Fq)
    (by omega) hq; rw [coe_weightW1, coe_weightW2 ht hq, coe_weightW3 ht hq, coe_weightW4 ht hq,
    hf1, hf2]; have hpow1 : (p : ℤ) ^ t = (p : ℤ) ^ (t - 1) * (p : ℤ) :=
    (by rw [← pow_succ, show t - 1 + 1 = t by omega]); have hpow2 : (p : ℤ) ^ (t + 1) = (p : ℤ) ^ (t
    - 1) * (p : ℤ) ^ 2 := (by rw [← pow_add, show t - 1 + 2 = t + 1 by omega]); have hpow3 : (p : ℤ)
    ^ (2 * t - 2) = ((p : ℤ) ^ (t - 1)) ^ 2 :=
    (by rw [← pow_mul, show (t - 1) * 2 = 2 * t - 2 by omega]); have hpow4 : (p : ℤ) ^ (2 * t) = ((p
    : ℤ) ^ (t - 1)) ^ 2 * (p : ℤ) ^ 2 :=
    (by rw [← pow_mul, ← pow_add, show (t - 1) * 2 + 2 = 2 * t by omega]); have hpow5 : (p : ℤ) ^ (2
    * (2 * t) - 2) = ((p : ℤ) ^ (t - 1)) ^ 4 * (p : ℤ) ^ 2 :=
    (by rw [← pow_mul, ← pow_add, show (t - 1) * 4 + 2 = 2 * (2 * t) - 2 by omega]); have hpow6 : (p
    : ℤ) ^ (2 * (2 * t) - 1) = ((p : ℤ) ^ (t - 1)) ^ 4 * (p : ℤ) ^ 3 :=
    (by rw [← pow_mul, ← pow_add, show (t - 1) * 4 + 3 = 2 * (2 * t) - 1 by omega]); rw [hpow2,
    hpow4, hpow1] at hf3 hf4; rw [hpow5, hpow6, hpow4, hpow3, hpow1]; linear_combination ((((p : ℤ)
    ^ (t - 1)) ^ 2 * (p : ℤ) ^ 2 - 1) * ((p : ℤ) - 1) - ((p : ℤ) ^ (t - 1) * (p : ℤ) * ((p : ℤ) - 1)
    - deltaCharSumInt Fq p t)) * ((p : ℤ) ^ (t - 1)) ^ 2 * hf3 + ((((p : ℤ) ^ (t - 1)) ^ 2 * (p : ℤ)
    ^ 2 - 1) * ((p : ℤ) - 1) + ((p : ℤ) ^ (t - 1) * (p : ℤ) + deltaCharSumInt Fq p t)) * ((p : ℤ) ^
    (t - 1)) ^ 2 * hf4
/-- Cardinalities of `{a : Fq | memBaseFieldUnits p a}` and `{(a, b) ∈ (Fq × Fq) \ {(0, 0)} :
memBaseFieldUnits p a ∧ Q b}`. -/
private lemma card_filter_memBaseFieldUnits :
    (Finset.univ.filter fun a : Fq ↦ memBaseFieldUnits p a).card = p - 1 := by
  classical
  have hA_eq : (Finset.univ.filter fun a : Fq ↦ memBaseFieldUnits p a) = (Finset.univ.erase (0 :
      ZMod p)).image (algebraMap (ZMod p) Fq) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_image,
      Finset.mem_erase, memBaseFieldUnits_iff]
  rw [hA_eq, Finset.card_image_of_injective _ (algebraMap (ZMod p) Fq).injective,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
/-- Cardinality of `{(a, b) ∈ (Fq × Fq) \ {(0, 0)} : memBaseFieldUnits p a ∧ Q b}`. -/
private lemma card_filter_memBaseFieldUnits_and (Q : Fq → Prop) [DecidablePred Q] :
    ((Finset.univ.erase ((0, 0) : Fq × Fq)).filter fun ab : Fq × Fq ↦ memBaseFieldUnits p ab.1 ∧
    Q ab.2).card = (p - 1) * (Finset.univ.filter Q).card := by
  have hfeq : ((Finset.univ.erase ((0, 0) : Fq × Fq)).filter fun ab : Fq × Fq ↦ memBaseFieldUnits p
      ab.1 ∧ Q ab.2) = (Finset.univ.filter fun a : Fq ↦ memBaseFieldUnits p a) ×ˢ
      (Finset.univ.filter Q) := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
      Finset.mem_product, Ne, Prod.mk.injEq, not_and]; exact ⟨fun ⟨_, ha, hq⟩ ↦ ⟨ha, hq⟩, fun ⟨ha,
      hq⟩ ↦ ⟨fun h0 _ ↦ ne_zero_of_memBaseFieldUnits ha h0, ha, hq⟩⟩
  rw [hfeq, Finset.card_product, card_filter_memBaseFieldUnits]
/-- Cardinalities of the four parameter classes in $(\mathbb{F}_q \times \mathbb{F}_q) \setminus
\{(0, 0)\}$. -/
private lemma card_param_classes {α : Fq} (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    (hα : orderOf α = p ^ (2 * t) - 1) : ((Finset.univ.erase ((0, 0) : Fq × Fq)).filter fun ab
    : Fq × Fq ↦ ¬ memBaseFieldUnits p ab.1).card = freqW1 p t ∧
    ((Finset.univ.erase ((0, 0) : Fq × Fq)).filter fun ab : Fq × Fq ↦ memBaseFieldUnits p ab.1 ∧
    ab.2 = 0).card = freqW2 p ∧ ((Finset.univ.erase ((0, 0) : Fq × Fq)).filter fun ab : Fq × Fq ↦
    memBaseFieldUnits p ab.1 ∧ ab.2 ≠ 0 ∧ trace1m Fq p ((gammaTraceZeroRep α p t ht hq hα ab.2) ^ (p
    ^ t - 1)) = 0).card = freqW3 Fq p t ∧ ((Finset.univ.erase ((0, 0) : Fq × Fq)).filter fun ab : Fq
    × Fq ↦ memBaseFieldUnits p ab.1 ∧ ab.2 ≠ 0 ∧ trace1m Fq p ((gammaTraceZeroRep α p t ht hq hα
    ab.2) ^ (p ^ t - 1)) ≠ 0).card = freqW4 Fq p t := by
  have hAc_card : (Finset.univ.filter fun a : Fq ↦ ¬ memBaseFieldUnits p a).card = p ^ (2 * t) - (p
      - 1) := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Fq)) (p := fun a
      : Fq ↦ memBaseFieldUnits p a); rw [Finset.card_univ, hq, card_filter_memBaseFieldUnits]
      at hadd; omega
  have hP1 : ((Finset.univ.erase ((0, 0) : Fq × Fq)).filter fun ab : Fq × Fq ↦ ¬ memBaseFieldUnits p
      ab.1).card = freqW1 p t := by
    have hfeq : ((Finset.univ.erase ((0, 0) : Fq × Fq)).filter fun ab : Fq × Fq ↦ ¬
      memBaseFieldUnits p ab.1) = (((Finset.univ.filter fun a : Fq ↦ ¬ memBaseFieldUnits p a) ×ˢ
      (Finset.univ : Finset Fq)).erase (0, 0)) := (by ext ab; simp [and_comm]); rw [hfeq,
      Finset.card_erase_of_mem (by simp), Finset.card_product, hAc_card, Finset.card_univ, hq,
      freqW1, mul_comm (p ^ (2 * t))]; have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le; have hp_le :
      p ≤ p ^ (2 * t) := le_self_pow₀ hp1 (by omega); rw [show p ^ (2 * t) - (p - 1) = p ^ (2 * t) -
      p + 1 by omega]
  have hP2 : ((Finset.univ.erase ((0, 0) : Fq × Fq)).filter fun ab : Fq × Fq ↦ memBaseFieldUnits p
      ab.1 ∧ ab.2 = 0).card = freqW2 p := by
    rw [card_filter_memBaseFieldUnits_and (fun b : Fq ↦ b = 0), Finset.filter_eq',
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ _)).elim, Finset.card_singleton, mul_one,
      freqW2]
  let B3 : Finset Fq := Finset.univ.filter fun b : Fq ↦ b ≠ 0 ∧ trace1m Fq p ((gammaTraceZeroRep α p
    t ht hq hα b) ^ (p ^ t - 1)) = 0; let B4 : Finset Fq := Finset.univ.filter fun b : Fq ↦ b ≠ 0 ∧
    trace1m Fq p ((gammaTraceZeroRep α p t ht hq hα b) ^ (p ^ t - 1)) ≠ 0
  have hB3_card : B3.card = (p ^ t - 1) * ((deltaSet Fq p t).filter fun w : Fq ↦ trace1m Fq p w =
      0).card := by
    have hbij : B3.card = ((Finset.univ.erase (0 : Fq)).filter fun y : Fq ↦ trace1m Fq p (y ^ (p ^ t
        - 1)) = 0).card := by
      refine Finset.card_bij (fun b _ ↦ b⁻¹) (fun b hb ↦ ?_) (fun b₁ _ b₂ _ h ↦ inv_injective h)
        (fun y hy ↦ ?_)
      · rw [Finset.mem_filter] at hb ⊢; rw [Finset.mem_erase]
        refine ⟨⟨inv_ne_zero hb.2.1, Finset.mem_univ _⟩, ?_⟩
        rw [gammaTraceZeroRep_pow_sub_one ht hq hα hb.2.1, map_neg, neg_eq_zero, ← inv_pow] at hb;
          exact hb.2.2
      · rw [Finset.mem_filter, Finset.mem_erase] at hy
        refine ⟨y⁻¹, ?_, inv_inv y⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, inv_ne_zero hy.1.1, ?_⟩
        rw [gammaTraceZeroRep_pow_sub_one ht hq hα (inv_ne_zero hy.1.1), inv_pow, inv_inv, map_neg,
          neg_eq_zero, hy.2]
    rw [hbij, card_filter_erase_zero_pow_sub_one_trace_zero ht hq]
  have hB4_card : B4.card = (p ^ t - 1) * ((p ^ t + 1) - ((deltaSet Fq p t).filter fun w : Fq ↦
      trace1m Fq p w = 0).card) := by
    have hB3_eq : B3 = (Finset.univ.erase (0 : Fq)).filter fun b : Fq ↦ trace1m Fq p
      ((gammaTraceZeroRep α p t ht hq hα b) ^ (p ^ t - 1)) = 0 := (by ext b; simp [B3]); have hB4_eq
      : B4 = (Finset.univ.erase (0 : Fq)).filter fun b : Fq ↦ trace1m Fq p ((gammaTraceZeroRep α p t
      ht hq hα b) ^ (p ^ t - 1)) ≠ 0 := (by ext b; simp [B4]); have hadd :=
      Finset.card_filter_add_card_filter_not (s := Finset.univ.erase (0 : Fq)) (p := fun b : Fq ↦
      trace1m Fq p ((gammaTraceZeroRep α p t ht hq hα b) ^ (p ^ t - 1)) = 0); rw [← hB3_eq, ←
      hB4_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq, hB3_card] at hadd
    have hmul_eq : p ^ (2 * t) - 1 = (p ^ t - 1) * (p ^ t + 1) := by
      calc p ^ (2 * t) - 1 = (p ^ t) ^ 2 - 1 ^ 2 := by rw [mul_comm 2 t, pow_mul, one_pow]
        _ = (p ^ t + 1) * (p ^ t - 1) := Nat.sq_sub_sq (p ^ t) 1
        _ = (p ^ t - 1) * (p ^ t + 1) := mul_comm _ _
    have hle_delta : ((deltaSet Fq p t).filter fun w : Fq ↦ trace1m Fq p w = 0).card ≤ p ^ t + 1 :=
      (Finset.card_filter_le _ _).trans_eq (card_deltaSet ht hq); have hsum_eq : (p ^ t - 1) *
      ((deltaSet Fq p t).filter fun w : Fq ↦ trace1m Fq p w = 0).card + (p ^ t - 1) * ((p ^ t + 1) -
      ((deltaSet Fq p t).filter fun w : Fq ↦ trace1m Fq p w = 0).card) = (p ^ t - 1) * (p ^ t + 1)
      := (by rw [← mul_add, Nat.add_sub_of_le hle_delta]); omega
  have hP3 : ((Finset.univ.erase ((0, 0) : Fq × Fq)).filter fun ab : Fq × Fq ↦ memBaseFieldUnits p
      ab.1 ∧ ab.2 ≠ 0 ∧ trace1m Fq p ((gammaTraceZeroRep α p t ht hq hα ab.2) ^ (p ^ t - 1)) =
      0).card = freqW3 Fq p t := by
    rw [card_filter_memBaseFieldUnits_and (fun b : Fq ↦ b ≠ 0 ∧
      trace1m Fq p ((gammaTraceZeroRep α p t ht hq hα b) ^ (p ^ t - 1)) = 0),
      hB3_card, freqW3_eq_mul_card ht hq, mul_assoc]
  have hP4 : ((Finset.univ.erase ((0, 0) : Fq × Fq)).filter fun ab : Fq × Fq ↦ memBaseFieldUnits p
      ab.1 ∧ ab.2 ≠ 0 ∧ trace1m Fq p ((gammaTraceZeroRep α p t ht hq hα ab.2) ^ (p ^ t - 1)) ≠
      0).card = freqW4 Fq p t := by
    rw [card_filter_memBaseFieldUnits_and (fun b : Fq ↦ b ≠ 0 ∧
      trace1m Fq p ((gammaTraceZeroRep α p t ht hq hα b) ^ (p ^ t - 1)) ≠ 0),
      hB4_card, freqW4_eq_mul_card ht hq, mul_assoc]
  exact ⟨hP1, hP2, hP3, hP4⟩
/-- **Theorem 3.1 (complete weight distribution of $C_D$ in Table 1)**: for every weight $w \in
\mathbb{N}$, `A_w(C_D)` is the sum of the Table 1 frequencies at the matching weights. -/
theorem weightDistribution_codeCD_eq (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (w : ℕ) :
    (codeCD Fq p t : Set (definingSet Fq p t → ZMod p)).weightDistribution w = (if w = 0 then 1 else
    0) + (if w = weightW1 p t then freqW1 p t else 0) + (if w = weightW2 Fq p t then freqW2 p else
    0) + (if w = weightW3 Fq p t then freqW3 Fq p t else 0) + (if w = weightW4 Fq p t then freqW4 Fq
    p t else 0) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hord_g : orderOf (g : Fq) = p ^ (2 * t) - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hq]
  have hfin : (codeCD Fq p t : Set (definingSet Fq p t → ZMod p)).Finite := Set.toFinite _; rw
    [Set.weightDistribution_eq_card_filter hfin w]
  have hbij : (hfin.toFinset.filter fun c ↦ hammingNorm c = w).card = (Finset.univ.filter fun ab :
      Fq × Fq ↦ hammingNorm (codewordMap Fq p t ab) = w).card := by
    refine (Finset.card_bij (fun ab _ ↦ codewordMap Fq p t ab) (fun ab hab ↦ ?_) (fun ab₁ _ ab₂ _ h
      ↦ codewordMap_injective ht hq h) (fun c hc ↦ ?_)).symm
    · rw [Finset.mem_filter] at hab ⊢; exact ⟨Set.Finite.mem_toFinset hfin |>.mpr ⟨ab, rfl⟩, hab.2⟩
    · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hc; obtain ⟨⟨ab, rfl⟩, hwt⟩ := hc; exact
        ⟨ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩, rfl⟩
  rw [hbij]
  have hsplit : (Finset.univ.filter fun ab : Fq × Fq ↦ hammingNorm (codewordMap Fq p t ab) = w).card
      = (if w = 0 then 1 else 0) + ((Finset.univ.erase ((0, 0) : Fq × Fq)).filter fun ab : Fq × Fq ↦
      hammingNorm (codewordMap Fq p t ab) = w).card := by
    have huniv : (Finset.univ : Finset (Fq × Fq)) = insert (0, 0) (Finset.univ.erase (0, 0)) :=
      (Finset.insert_erase (Finset.mem_univ (0, 0))).symm
    have h0_wt : hammingNorm (codewordMap Fq p t (0, 0)) = 0 := by
      change hammingNorm (codewordMap Fq p t 0) = 0; rw [map_zero, hammingNorm_zero]
    conv_lhs => rw [huniv, Finset.filter_insert]
    rw [h0_wt]
    by_cases hw0 : w = 0
    · subst hw0; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_left_iff.mpr fun h ↦ (h
        rfl).elim, Finset.card_insert_of_notMem (by simp), add_comm]
    · have hw0' : 0 ≠ w := fun h ↦ hw0 h.symm; rw [ite_eq_right_iff.mpr fun h ↦ (hw0' h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hw0 h).elim, zero_add]
  rw [hsplit]; let U0 := Finset.univ.erase ((0, 0) : Fq × Fq); let c3 (b : Fq) : Prop := trace1m Fq
    p ((gammaTraceZeroRep (g : Fq) p t (by omega) hq hord_g b) ^ (p ^ t - 1)) = 0; let wtFun (ab :
    Fq × Fq) : ℕ := if ¬ memBaseFieldUnits p ab.1 then weightW1 p t else if ab.2 = 0 then weightW2
    Fq p t else if c3 ab.2 then weightW3 Fq p t else weightW4 Fq p t
  have hfilter_wt : (U0.filter fun ab : Fq × Fq ↦ hammingNorm (codewordMap Fq p t ab) = w) =
    U0.filter fun ab : Fq × Fq ↦ wtFun ab = w := Finset.filter_congr fun ab hab ↦ by
      rw [hammingNorm_codewordMap_eq (α := (g : Fq)) ht hq hord_g (Finset.mem_erase.mp hab).1]
  rw [hfilter_wt]; obtain ⟨hP1, hP2, hP3, hP4⟩ := card_param_classes (α := (g : Fq)) (by omega) hq
    hord_g
  have hsum_ind : ((U0.filter fun ab : Fq × Fq ↦ wtFun ab = w).card : ℕ) = ∑ ab ∈ U0, ((if ¬
      memBaseFieldUnits p ab.1 then 1 else 0) * (if w = weightW1 p t then 1 else 0) + (if
      memBaseFieldUnits p ab.1 ∧ ab.2 = 0 then 1 else 0) * (if w = weightW2 Fq p t then 1 else 0) +
      (if memBaseFieldUnits p ab.1 ∧ ab.2 ≠ 0 ∧ c3 ab.2 then 1 else 0) * (if w = weightW3 Fq p t
      then 1 else 0) + (if memBaseFieldUnits p ab.1 ∧ ab.2 ≠ 0 ∧ ¬ c3 ab.2 then 1 else 0) * (if w =
      weightW4 Fq p t then 1 else 0)) := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    dsimp [wtFun]
    by_cases ha : ¬ memBaseFieldUnits p ab.1
    · simp [ha, eq_comm]
    · push Not at ha
      by_cases hb : ab.2 = 0
      · simp [ha, hb, eq_comm]
      · by_cases htr : c3 ab.2 <;> simp [ha, hb, htr, eq_comm]
  rw [hsum_ind, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]; simp_rw [←
    Finset.sum_mul, ← Finset.card_filter]; rw [hP1, hP2, hP3, hP4]; simp only [mul_ite, mul_one,
    mul_zero]; ac_rfl
/-- Exact multiplicity $A_{w_1}(C_D) = \mathrm{freqW1}\ p\ t$ for $t > 2$. -/
theorem weightDistribution_codeCD_w1 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : (codeCD Fq
    p t : Set (definingSet Fq p t → ZMod p)).weightDistribution (weightW1 p t) = freqW1 p t := by
  rw [weightDistribution_codeCD_eq ht hq]; simp [(weightW1_pos (p := p) (t := t)).ne',
    (weightW2_ne_weightW1 ht hq).symm, (weightW3_lt_weightW1 ht hq).ne', (weightW1_lt_weightW4 ht
    hq).ne]
/-- Exact multiplicity $A_{w_2}(C_D) = \mathrm{freqW2}\ p = p - 1$ when $S \neq p - 1$. -/
theorem weightDistribution_codeCD_w2 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hS1 :
    deltaCharSumInt Fq p t ≠ (p : ℤ) - 1) : (codeCD Fq p t : Set
    (definingSet Fq p t → ZMod p)).weightDistribution (weightW2 Fq p t) = freqW2 p := by
  rw [weightDistribution_codeCD_eq ht hq]; simp [(weightW2_pos ht hq).ne', weightW2_ne_weightW1 ht
    hq, (weightW2_ne_weightW3_iff ht hq).mpr hS1, weightW2_ne_weightW4 ht hq]
/-- Exact multiplicity $A_{w_3}(C_D) = \mathrm{freqW3}\ Fq\ p\ t$ when $S \neq p - 1$. -/
theorem weightDistribution_codeCD_w3 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hS1 :
    deltaCharSumInt Fq p t ≠ (p : ℤ) - 1) : (codeCD Fq p t : Set (definingSet Fq p t → ZMod
    p)).weightDistribution (weightW3 Fq p t) = freqW3 Fq p t := by
  rw [weightDistribution_codeCD_eq ht hq]; simp [(weightW3_pos ht hq).ne', (weightW3_lt_weightW1 ht
    hq).ne, ((weightW2_ne_weightW3_iff ht hq).mpr hS1).symm, ((weightW3_lt_weightW1 ht hq).trans
    (weightW1_lt_weightW4 ht hq)).ne]
/-- Exact multiplicity $A_{w_4}(C_D) = \mathrm{freqW4}\ Fq\ p\ t$ for $t > 2$. -/
theorem weightDistribution_codeCD_w4 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) :
    (codeCD Fq p t : Set (definingSet Fq p t → ZMod p)).weightDistribution (weightW4 Fq p t) =
      freqW4 Fq p t := by
  rw [weightDistribution_codeCD_eq ht hq]; simp [(weightW4_pos ht hq).ne', (weightW1_lt_weightW4 ht
    hq).ne', (weightW2_ne_weightW4 ht hq).symm, ((weightW3_lt_weightW1 ht hq).trans
    (weightW1_lt_weightW4 ht hq)).ne']
/-- When $S \neq p - 1$, $C_D$ has exactly four nonzero weights $\{w_1, w_2, w_3, w_4\}$. -/
theorem card_nonzeroWeights_codeCD_eq_four (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hS1 :
    deltaCharSumInt Fq p t ≠ (p : ℤ) - 1) : ((Finset.range
    ((definingSet Fq p t).card + 1)).filter fun w ↦ 0 < w ∧ (codeCD Fq p t : Set (definingSet Fq p t
    → ZMod p)).weightDistribution w ≠ 0).card = 4 := by
  let W : Finset ℕ := {weightW1 p t, weightW2 Fq p t, weightW3 Fq p t, weightW4 Fq p t}; have h12 :
    weightW1 p t ≠ weightW2 Fq p t := (weightW2_ne_weightW1 ht hq).symm; have h13 : weightW1 p t ≠
    weightW3 Fq p t := (weightW3_lt_weightW1 ht hq).ne'; have h14 : weightW1 p t ≠ weightW4 Fq p t
    := (weightW1_lt_weightW4 ht hq).ne; have h23 : weightW2 Fq p t ≠ weightW3 Fq p t :=
    (weightW2_ne_weightW3_iff ht hq).mpr hS1; have h24 : weightW2 Fq p t ≠ weightW4 Fq p t :=
    weightW2_ne_weightW4 ht hq; have h34 : weightW3 Fq p t ≠ weightW4 Fq p t :=
    ((weightW3_lt_weightW1 ht hq).trans (weightW1_lt_weightW4 ht hq)).ne
  have hf1_pos : 0 < freqW1 p t := by
    rw [freqW1]; have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le; have hp_le : p ≤ p ^ (2 * t) :=
      le_self_pow₀ (by omega) (by omega); have hgt1 : 1 < p ^ (2 * t) := Nat.one_lt_pow (by omega)
      (by omega); have : 1 < p ^ (2 * t) * (p ^ (2 * t) - p + 1) := (by nlinarith); omega
  have hf2_pos : 0 < freqW2 p := (by rw [freqW2]; have := (Fact.out : p.Prime).two_le; omega)
  have hf3_pos : 0 < freqW3 Fq p t := freqW3_pos ht hq; have hf4_pos : 0 < freqW4 Fq p t :=
    freqW4_pos ht hq
  have hfeq : ((Finset.range ((definingSet Fq p t).card + 1)).filter fun w ↦ 0 < w ∧ (codeCD Fq p t
      : Set (definingSet Fq p t → ZMod p)).weightDistribution w ≠ 0) = W := by
    ext w; simp only [W, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hw_pos, hw_ne⟩; rw [weightDistribution_codeCD_eq ht hq, ite_eq_right_iff.mpr fun h
        ↦ (hw_pos.ne' h).elim, zero_add] at hw_ne; by_contra hnot; push Not at hnot; rcases hnot
        with ⟨h1, h2, h3, h4⟩; simp [h1, h2, h3, h4] at hw_ne
    · intro hw
      have hne : (codeCD Fq p t : Set (definingSet Fq p t → ZMod p)).weightDistribution w ≠ 0 := by
        rcases hw with rfl | rfl | rfl | rfl
        · rw [weightDistribution_codeCD_w1 ht hq]; exact hf1_pos.ne'
        · rw [weightDistribution_codeCD_w2 ht hq hS1]; exact hf2_pos.ne'
        · rw [weightDistribution_codeCD_w3 ht hq hS1]; exact hf3_pos.ne'
        · rw [weightDistribution_codeCD_w4 ht hq]; exact hf4_pos.ne'
      have hpos : 0 < w := by
        rcases hw with rfl | rfl | rfl | rfl
        · exact weightW1_pos
        · exact weightW2_pos ht hq
        · exact weightW3_pos ht hq
        · exact weightW4_pos ht hq
      have hle : w < (definingSet Fq p t).card + 1 := by
        by_contra hgt; have hgt' : Fintype.card (definingSet Fq p t) < w :=
          (by rw [Fintype.card_coe]; omega)
        exact hne (Set.weightDistribution_eq_zero_of_card_lt hgt')
      exact ⟨hle, hpos, hne⟩
  rw [hfeq]; simp [W, h12, h13, h14, h23, h24, h34]
/-- **Theorem 3.1 (weight polynomial of $C_D$)**: the one-variable weight enumerator of $C_D$
is given by Table 1:
\[
  W_{C_D}(1, X) = 1 + A_{w_1} X^{w_1} + A_{w_2} X^{w_2} + A_{w_3} X^{w_3} + A_{w_4} X^{w_4}.
\] -/
theorem weightPolynomial_codeCD (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : (codeCD Fq p t :
    Set (definingSet Fq p t → ZMod p)).weightPolynomial = 1 + Polynomial.C (freqW1 p t : ℤ) *
    Polynomial.X ^ weightW1 p t + Polynomial.C (freqW2 p : ℤ) * Polynomial.X ^ weightW2 Fq p t +
    Polynomial.C (freqW3 Fq p t : ℤ) * Polynomial.X ^ weightW3 Fq p t + Polynomial.C (freqW4 Fq p t
    : ℤ) * Polynomial.X ^ weightW4 Fq p t := by
  ext w; rw [Set.coeff_weightPolynomial, weightDistribution_codeCD_eq ht hq]; simp only
    [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow];
    push_cast; split_ifs <;> ring
/-- **Theorem 3.1 (weight-collision case $S = p - 1$)**: when $S = p - 1$, $w_2 = w_3$ merge into a
single nonzero weight of multiplicity `freqW2 p + freqW3 Fq p t`, and $C_D$ is a three-weight
linear code with nonzero weights $\{w_1, w_3, w_4\}$. -/
theorem card_nonzeroWeights_codeCD_eq_three_of_eq_sub_one (ht : 2 < t)
    (hq : Fintype.card Fq = p ^ (2 * t)) (hS : deltaCharSumInt Fq p t = (p : ℤ) - 1) :
    weightW2 Fq p t = weightW3 Fq p t ∧
      (codeCD Fq p t : Set (definingSet Fq p t → ZMod p)).weightDistribution (weightW3 Fq p t) =
        freqW2 p + freqW3 Fq p t ∧
      ((Finset.range ((definingSet Fq p t).card + 1)).filter fun w ↦
        0 < w ∧ (codeCD Fq p t : Set (definingSet Fq p t → ZMod p)).weightDistribution w ≠ 0).card =
          3 := by
  have hw23 : weightW2 Fq p t = weightW3 Fq p t :=
    by_contra fun hne ↦ (weightW2_ne_weightW3_iff ht hq).mp hne hS
  have h13 : weightW1 p t ≠ weightW3 Fq p t := (weightW3_lt_weightW1 ht hq).ne'
  have h14 : weightW1 p t ≠ weightW4 Fq p t := (weightW1_lt_weightW4 ht hq).ne
  have h34 : weightW3 Fq p t ≠ weightW4 Fq p t :=
    ((weightW3_lt_weightW1 ht hq).trans (weightW1_lt_weightW4 ht hq)).ne
  have hA3 : (codeCD Fq p t : Set (definingSet Fq p t → ZMod p)).weightDistribution
      (weightW3 Fq p t) = freqW2 p + freqW3 Fq p t := by
    rw [weightDistribution_codeCD_eq ht hq, hw23]
    simp [(weightW3_pos ht hq).ne', h13.symm, h34]
  refine ⟨hw23, hA3, ?_⟩
  let W : Finset ℕ := {weightW1 p t, weightW3 Fq p t, weightW4 Fq p t}
  have hf1_pos : 0 < freqW1 p t := by
    rw [freqW1]
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hp_le : p ≤ p ^ (2 * t) := le_self_pow₀ (by omega) (by omega)
    have hgt1 : 1 < p ^ (2 * t) := Nat.one_lt_pow (by omega) (by omega)
    have : 1 < p ^ (2 * t) * (p ^ (2 * t) - p + 1) := by nlinarith
    omega
  have hfeq : ((Finset.range ((definingSet Fq p t).card + 1)).filter fun w ↦
      0 < w ∧ (codeCD Fq p t : Set (definingSet Fq p t → ZMod p)).weightDistribution w ≠ 0) =
        W := by
    ext w
    simp only [W, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hw_pos, hw_ne⟩
      rw [weightDistribution_codeCD_eq ht hq, hw23,
        ite_eq_right_iff.mpr fun h ↦ (hw_pos.ne' h).elim, zero_add] at hw_ne
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨h1, h3, h4⟩
      simp [h1, h3, h4] at hw_ne
    · intro hw
      have hne : (codeCD Fq p t : Set (definingSet Fq p t → ZMod p)).weightDistribution w ≠ 0 := by
        rcases hw with rfl | rfl | rfl
        · rw [weightDistribution_codeCD_w1 ht hq]; exact hf1_pos.ne'
        · rw [hA3]; exact (Nat.add_pos_right _ (freqW3_pos ht hq)).ne'
        · rw [weightDistribution_codeCD_w4 ht hq]; exact (freqW4_pos ht hq).ne'
      have hpos : 0 < w := by
        rcases hw with rfl | rfl | rfl
        · exact weightW1_pos
        · exact weightW3_pos ht hq
        · exact weightW4_pos ht hq
      have hle : w < (definingSet Fq p t).card + 1 := by
        by_contra hgt
        have hgt' : Fintype.card (definingSet Fq p t) < w := by rw [Fintype.card_coe]; omega
        exact hne (Set.weightDistribution_eq_zero_of_card_lt hgt')
      exact ⟨hle, hpos, hne⟩
  rw [hfeq]
  simp [W, h13, h14, h34]

/-- **Sharp characterization for Theorem 3.1**: for any prime $p$ and $t > 2$, $C_D$ is a
four-weight linear code if and only if $S \neq p - 1$. -/
theorem card_nonzeroWeights_codeCD_eq_four_iff (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) :
    ((Finset.range ((definingSet Fq p t).card + 1)).filter fun w ↦
      0 < w ∧ (codeCD Fq p t : Set (definingSet Fq p t → ZMod p)).weightDistribution w ≠ 0).card =
        4 ↔
      deltaCharSumInt Fq p t ≠ (p : ℤ) - 1 := by
  constructor
  · intro h4 hS1
    have h3 := (card_nonzeroWeights_codeCD_eq_three_of_eq_sub_one ht hq hS1).2.2
    omega
  · intro hS1
    exact card_nonzeroWeights_codeCD_eq_four ht hq hS1

/-- **Theorem 3.1 (absence of the $S = -1$ three-weight collision for $t > 2$)**: for every prime
$p$ and $t > 2$, $S \neq -1$ (`deltaCharSumInt_ne_neg_one`) and $w_2 \neq w_4$
(`weightW2_ne_weightW4`), so a three-weight collapse never occurs at $S = -1$; instead, $C_D$ has
three nonzero weights iff $S = p - 1$. -/
theorem card_nonzeroWeights_codeCD_eq_three_of_eq_neg_one (ht : 2 < t)
    (hq : Fintype.card Fq = p ^ (2 * t)) :
    deltaCharSumInt Fq p t ≠ -1 ∧
      weightW2 Fq p t ≠ weightW4 Fq p t ∧
      (((Finset.range ((definingSet Fq p t).card + 1)).filter fun w ↦
        0 < w ∧ (codeCD Fq p t : Set (definingSet Fq p t → ZMod p)).weightDistribution w ≠ 0).card =
          3 ↔ deltaCharSumInt Fq p t = (p : ℤ) - 1) := by
  refine ⟨deltaCharSumInt_ne_neg_one ht hq, weightW2_ne_weightW4 ht hq, ⟨fun h3 ↦ ?_, fun hS1 ↦
    (card_nonzeroWeights_codeCD_eq_three_of_eq_sub_one ht hq hS1).2.2⟩⟩
  by_contra hne
  have h4 := (card_nonzeroWeights_codeCD_eq_four_iff ht hq).mpr hne
  omega

end CodeCDAndMainTheorem
end Papers.arxiv_2407_10051
