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

public import Papers.arxiv_2407_10051.Preliminaries

/-!
# Defining Set $D$, Exponential Sum $S$, and Zero-Count Lemma 4.2

Formalization of the defining set $D$, Lemma 4.1, the exponential
sum $S$ and Equation (4.5), and the zero-count function $N(a, b)$ with Lemma 4.2 of Mengzhen
Zhao and Yanxun Chang, *The weight distributions of some linear
codes derived from Kloosterman sums* (`arXiv:2407.10051v1`).

## Main declarations

- `definingSet`, `mem_definingSet_iff`, `card_definingSet_eq_charSum`, `card_definingSet`.
- `deltaCharSum`, `deltaCharSumInt`, `coe_deltaCharSumInt_eq_deltaCharSum`,
  `deltaCharSum_eq_carlitz_waring`, `norm_deltaCharSum_le`, `abs_deltaCharSumInt_le`.
- `memBaseFieldUnits`, `zeroCountD`, `zeroCountD_of_not_memBaseFieldUnits`,
  `zeroCountD_of_memBaseFieldUnits_zero`, `zeroCountD_of_memBaseFieldUnits_trace_zero`,
  `zeroCountD_of_memBaseFieldUnits_trace_ne_zero`, `zeroCountD_eq_ite`.

## Source correspondence

- `main.tex` (`arXiv:2407.10051v1`, Sections 3--4): `\label{D}`,
  Lemma 4.1, Equation (4.5), and Lemma 4.2.

## Formalization Notes

None.
-/
@[expose] public section
namespace Papers.arxiv_2407_10051
open Finset
/-! ### 1. Defining Set $D$ and Lemma 4.1 -/
section DefiningSet
variable {Fq : Type*} [Field Fq] {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq]
/-- For `z : ZMod p` and `x : Fq`, `trace1m Fq p (algebraMap (ZMod p) Fq z * x) = z * trace1m Fq p
x`. -/
theorem trace1m_algebraMap_mul (z : ZMod p) (x : Fq) : trace1m Fq p (algebraMap (ZMod p) Fq z * x) =
    z * trace1m Fq p x := by rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
/-- Sum of `ZMod.stdAddChar (z * w)` over `z : ZMod p`. -/
private lemma sum_zmod_stdAddChar_mul (w : ZMod p) : (∑ z : ZMod p, ZMod.stdAddChar (z * w)) = if w
    = 0 then (p : ℂ) else 0 := by
  have hchar : ZMod.stdAddChar = AddChar.FiniteField.stdAddChar (ZMod p) :=
    (by ext x; exact (AddChar.FiniteField.stdAddChar_zmod_apply x).symm)
  have hne : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 :=
    (by rw [hchar]; exact AddChar.FiniteField.stdAddChar_ne_one (ZMod p))
  simpa [mul_comm, ZMod.card] using sum_addChar_mul_eq_ite hne w
/-- Sum of `ZMod.stdAddChar (z * w)` over nonzero `z ∈ Finset.univ.erase 0`. -/
private lemma sum_erase_zero_zmod_stdAddChar_mul (w : ZMod p) : (∑ z ∈ Finset.univ.erase (0 : ZMod
    p), ZMod.stdAddChar (z * w)) = if w = 0 then (p : ℂ) - 1 else -1 := by
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) (fun z : ZMod p ↦
    ZMod.stdAddChar (z * w)) (Finset.mem_univ 0); rw [zero_mul, AddChar.map_zero_eq_one,
    sum_zmod_stdAddChar_mul] at hsplit; split_ifs at hsplit ⊢ <;> linear_combination hsplit
/-- General trace-fiber cardinality for any finite field extension `E` of `ZMod p` of size `p ^ k`
(`k > 0`). -/
private lemma card_filter_trace_eq {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E] (tr : E
    →ₗ[ZMod p] ZMod p) (hchar : ∀ x : E, AddChar.FiniteField.stdAddChar E x = ZMod.stdAddChar (tr
    x)) {k : ℕ} (hk : 0 < k) (hcard : Fintype.card E = p ^ k) (c : ZMod p) : (Finset.univ.filter fun
    x : E ↦ tr x = c).card = p ^ (k - 1) := by
  classical
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hsum : (p : ℂ) * ((Finset.univ.filter fun x : E ↦ tr x = c).card : ℂ) = ∑ x : E, ∑ z : ZMod
      p, ZMod.stdAddChar (z * (tr x - c)) := by
    simp_rw [sum_zmod_stdAddChar_mul, sub_eq_zero]; rw [Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hswap : (∑ x : E, ∑ z : ZMod p, ZMod.stdAddChar (z * (tr x - c))) = (p ^ k : ℂ) := by
    rw [Finset.sum_comm]
    have hterm (z : ZMod p) : (∑ x : E, ZMod.stdAddChar (z * (tr x - c))) = if z = 0 then (p ^ k :
        ℂ) else 0 := by
      by_cases hz : z = 0
      · subst hz; simp [hcard]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
        have hfac (x : E) : ZMod.stdAddChar (z * (tr x - c)) = ZMod.stdAddChar (-(z * c)) *
            AddChar.FiniteField.stdAddChar E (algebraMap (ZMod p) E z * x) := by
          rw [hchar, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, ← AddChar.map_add_eq_mul];
            congr 1; ring
        simp_rw [hfac, ← Finset.mul_sum]; have hza : algebraMap (ZMod p) E z ≠ 0 := fun h0 ↦ hz
          ((injective_iff_map_eq_zero (algebraMap (ZMod p) E)).mp (algebraMap (ZMod p) E).injective
          z h0); rw [sum_addChar_mul_eq_ite (AddChar.FiniteField.stdAddChar_ne_one E),
          ite_eq_right_iff.mpr fun h ↦ (hza h).elim, mul_zero]
    simp_rw [hterm]; simp
  have hpow : p * p ^ (k - 1) = p ^ k := (by rw [← pow_succ', Nat.sub_add_cancel hk]); have hmul :
    (p : ℂ) * ((Finset.univ.filter fun x : E ↦ tr x = c).card : ℂ) = (p : ℂ) * ((p ^ (k - 1) : ℕ) :
    ℂ) := (by rw [hsum, hswap]; exact_mod_cast hpow.symm)
  exact Nat.cast_injective (mul_left_cancel₀ hp_ne hmul)
variable [Fintype Fq]
/-- Every fiber of the absolute trace $\mathrm{Tr}_1^m : \mathbb{F}_q \to \mathbb{F}_p$ has
cardinality $p^{2t - 1}$ when $|\mathbb{F}_q| = p^{2t}$ and $t > 0$. -/
theorem card_filter_trace1m_eq (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (c : ZMod p) :
  (Finset.univ.filter fun x : Fq ↦ trace1m Fq p x = c).card = p ^ (2 * t - 1) :=
  card_filter_trace_eq (trace1m Fq p) (fun x ↦ stdAddChar_eq_comp_trace1m (p := p) x) (by omega) hq
  c
/-- The absolute trace $\mathrm{Tr}_1^m : \mathbb{F}_q \to \mathbb{F}_p$ is surjective when
$|\mathbb{F}_q| = p^{2t}$ and $t > 0$. -/
theorem trace1m_surjective (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : Function.Surjective
    (trace1m Fq p) := by
  classical
  intro c
  have hpos : 0 < (Finset.univ.filter fun x : Fq ↦ trace1m Fq p x = c).card := by
    rw [card_filter_trace1m_eq (p := p) ht hq c]; exact Nat.pos_of_ne_zero (pow_ne_zero _ (Fact.out
      : p.Prime).ne_zero)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos; exact ⟨x, (Finset.mem_filter.mp hx).2⟩
variable [DecidableEq Fq] (Fq p t)
/-- The defining set $D = \{(x, y) \in (\mathbb{F}_q \times \mathbb{F}_q) \setminus \{(0, 0)\} :
\mathrm{Tr}_1^m(x + y^{p^t - 1}) = 0\}$. -/
noncomputable def definingSet : Finset (Fq × Fq) :=
  (Finset.univ.erase (0, 0)).filter fun xy : Fq × Fq ↦ trace1m Fq p (xy.1 + xy.2 ^ (p ^ t - 1)) = 0
variable {Fq p t}
/-- Membership in `definingSet Fq p t`. -/
@[simp, grind =] theorem mem_definingSet_iff {xy : Fq × Fq} : xy ∈ definingSet Fq p t ↔ xy ≠ (0, 0)
    ∧ trace1m Fq p (xy.1 + xy.2 ^ (p ^ t - 1)) = 0 := by simp [definingSet]
/-- The origin $(0, 0)$ does not belong to `definingSet Fq p t`. -/
theorem zero_notMem_definingSet : ((0, 0) : Fq × Fq) ∉ definingSet Fq p t := by simp [definingSet]
/-- Character-sum representation of `definingSet Fq p t` from the proof of Lemma 4.1
(`\label{length}`, lines 326--327). -/
theorem card_definingSet_eq_charSum (ht : 0 < t) : ((definingSet Fq p t).card : ℂ) = (1 / (p : ℂ)) *
    (∑ xy : Fq × Fq, ∑ z : ZMod p, AddChar.FiniteField.stdAddChar Fq (algebraMap (ZMod p) Fq z *
    (xy.1 + xy.2 ^ (p ^ t - 1)))) - 1 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero; have hp1 : 1 < p ^
    t := Nat.one_lt_pow ht.ne' (Fact.out : p.Prime).one_lt; have h0_pow : (0 : Fq) ^ (p ^ t - 1) = 0
    := zero_pow (by omega); have h0_mem : (0, 0) ∈ Finset.univ.filter (fun xy : Fq × Fq ↦ trace1m Fq
    p (xy.1 + xy.2 ^ (p ^ t - 1)) = 0) := (by simp [h0_pow]); have hdef_eq : definingSet Fq p t =
    (Finset.univ.filter fun xy : Fq × Fq ↦ trace1m Fq p (xy.1 + xy.2 ^ (p ^ t - 1)) = 0).erase (0,
    0) := (by ext xy; simp [definingSet, and_comm])
  have hterm (xy : Fq × Fq) : (∑ z : ZMod p, AddChar.FiniteField.stdAddChar Fq (algebraMap (ZMod p)
      Fq z * (xy.1 + xy.2 ^ (p ^ t - 1)))) = if trace1m Fq p (xy.1 + xy.2 ^ (p ^ t - 1)) = 0 then (p
      : ℂ) else 0 := by
    simp_rw [stdAddChar_eq_comp_trace1m (p := p), trace1m_algebraMap_mul]; exact
      sum_zmod_stdAddChar_mul _
  simp_rw [hterm]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_comm _ (p : ℂ), ← mul_assoc, one_div_mul_cancel hp_ne, one_mul, hdef_eq,
    Finset.card_erase_of_mem h0_mem, Nat.cast_sub (Finset.card_pos.mpr ⟨(0, 0), h0_mem⟩),
    Nat.cast_one]
/-- **Lemma 4.1**: the cardinality of the defining set $D$ is $n = p^{2m - 1} - 1
= p^{2(2t) - 1} - 1$. -/
theorem card_definingSet (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : (definingSet Fq p
    t).card = p ^ (2 * (2 * t) - 1) - 1 := by
  have hp1 : 1 < p ^ t := Nat.one_lt_pow ht.ne' (Fact.out : p.Prime).one_lt; have h0_pow : (0 : Fq)
    ^ (p ^ t - 1) = 0 := zero_pow (by omega); let S0 : Finset (Fq × Fq) := Finset.univ.filter fun xy
    : Fq × Fq ↦ trace1m Fq p (xy.1 + xy.2 ^ (p ^ t - 1)) = 0; have h0_mem : ((0, 0) : Fq × Fq) ∈ S0
    := (by simp [S0, h0_pow]); have hdef_eq : definingSet Fq p t = S0.erase (0, 0) :=
    (by ext xy; simp [definingSet, S0, and_comm])
  have hS0_card : S0.card = p ^ (2 * (2 * t) - 1) := by
    have hpart : S0.card = ∑ y : Fq, (Finset.univ.filter fun x : Fq ↦ trace1m Fq p x = -trace1m Fq p
        (y ^ (p ^ t - 1))).card := by
      simp only [S0, Finset.card_filter, map_add, add_eq_zero_iff_eq_neg]
      exact Fintype.sum_prod_type_right _
    simp_rw [card_filter_trace1m_eq ht hq] at hpart; rw [hpart, Finset.sum_const, Finset.card_univ,
      hq, smul_eq_mul, ← pow_add]; congr 1; omega
  rw [hdef_eq, Finset.card_erase_of_mem h0_mem, hS0_card]
end DefiningSet
/-! ### 2. Exponential Sum $S$, Carlitz--Waring Expansion, and Equation (4.5) -/
section ExponentialSumS
variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] (p t : ℕ) [Fact p.Prime] [Algebra
  (ZMod p) Fq]
/-- The exponential sum $S = \sum_{z \in \mathbb{F}_p^\times} \sum_{x \in \Delta} \chi(z x)$ from
Theorem 3.1. -/
noncomputable def deltaCharSum : ℂ := ∑ z ∈ Finset.univ.erase (0 : ZMod p), ∑ x ∈ deltaSet Fq p t,
  AddChar.FiniteField.stdAddChar Fq (algebraMap (ZMod p) Fq z * x)
/-- The integer exponential sum $S = \sum_{x \in \Delta} (\text{if } \mathrm{Tr}_1^m(x) = 0 \text{
then } p - 1 \text{ else } -1)$. -/
noncomputable def deltaCharSumInt : ℤ := ∑ x ∈ deltaSet Fq p t, if trace1m Fq p x = 0 then (p : ℤ) -
  1 else -1
variable {Fq p t}
/-- The complex character sum `deltaCharSum Fq p t` is the coercion of the integer `deltaCharSumInt
Fq p t`. -/
theorem coe_deltaCharSumInt_eq_deltaCharSum : (deltaCharSumInt Fq p t : ℂ) = deltaCharSum Fq p t :=
    by
  rw [deltaCharSum, Finset.sum_comm, deltaCharSumInt, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [stdAddChar_eq_comp_trace1m (p := p), trace1m_algebraMap_mul,
    sum_erase_zero_zmod_stdAddChar_mul]; split_ifs <;> push_cast <;> rfl
/-- Counting formula for $S$: $S = p |\{x \in \Delta : \mathrm{Tr}_1^m(x) = 0\}| - (p^t + 1)$. -/
theorem deltaCharSumInt_eq_mul_card_sub (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) :
    deltaCharSumInt Fq p t = (p : ℤ) * (((deltaSet Fq p t).filter fun x ↦ trace1m Fq p x = 0).card :
    ℤ) - ((p : ℤ) ^ t + 1) := by
  rw [deltaCharSumInt]; have hterm : ∀ x ∈ deltaSet Fq p t, (if trace1m Fq p x = 0 then (p : ℤ) - 1
    else -1) = (if trace1m Fq p x = 0 then (p : ℤ) else 0) - 1 :=
    (by intro x _; split_ifs <;> ring); rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm _ (p : ℤ), card_deltaSet ht hq]; push_cast; rfl
/-- By Lemma 2.2, $S = -\sum_{z \in \mathbb{F}_p^\times} K_t(z^2)$. -/
theorem deltaCharSum_eq_neg_sum_kloostermanSumCanonical (ht : 0 < t)
    (hq : Fintype.card Fq = p ^ (2 * t)) : deltaCharSum Fq p t =
    -∑ z ∈ Finset.univ.erase (0 : ZMod p), kloostermanSumCanonical (algebraMap (ZMod p) (subfieldFt
    Fq p t) (z ^ 2)) := by
  rw [deltaCharSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1; let az : subfieldFt Fq p t := algebraMap (ZMod p)
    (subfieldFt Fq p t) z; have haz0 : az ≠ 0 := fun h0 ↦ hz0 ((injective_iff_map_eq_zero
    (algebraMap (ZMod p) (subfieldFt Fq p t))).mp (algebraMap (ZMod p) (subfieldFt Fq p
    t)).injective z h0); have hcoe : (az : Fq) = algebraMap (ZMod p) Fq z := rfl; have hsq : az ^ 2
    = algebraMap (ZMod p) (subfieldFt Fq p t) (z ^ 2) := (map_pow (algebraMap (ZMod p) (subfieldFt
    Fq p t)) z 2).symm; simpa only [hcoe, hsq] using
    sum_deltaSet_stdAddChar_eq_neg_kloostermanSumCanonical ht hq haz0
/-- Carlitz--Waring expansion of $S$ from Theorem 3.1 (line 189). -/
theorem deltaCharSum_eq_carlitz_waring (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) :
    deltaCharSum Fq p t = ∑ i ∈ Finset.range (t / 2 + 1), (-1 : ℂ) ^ (t - i) * ((t : ℂ) / ((t - i :
    ℕ) : ℂ)) * ((t - i).choose i : ℂ) * (p : ℂ) ^ i * ∑ z ∈ Finset.univ.erase (0 : ZMod p),
    (kloostermanSumCanonical (z ^ 2)) ^ (t - 2 * i) := by
  classical
  rw [deltaCharSum_eq_neg_sum_kloostermanSumCanonical ht hq, ← Finset.sum_neg_distrib]
  have hterm : ∀ z ∈ Finset.univ.erase (0 : ZMod p), -kloostermanSumCanonical (algebraMap (ZMod p)
      (subfieldFt Fq p t) (z ^ 2)) = ∑ i ∈ Finset.range (t / 2 + 1), (-1 : ℂ) ^ (t - i) * ((t : ℂ) /
      ((t - i : ℕ) : ℂ)) * ((t - i).choose i : ℂ) * (p : ℂ) ^ i * (kloostermanSumCanonical (z ^ 2))
      ^ (t - 2 * i) := fun z hz ↦ by
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 (Finset.mem_erase.mp hz).1; rw
      [kloostermanSumCanonical_eq_carlitz_waring ht hq hz2, neg_neg]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ by rw [←
    Finset.mul_sum]
/-- **Equation (4.5) (`\label{S}`, line 417)**: $\|S\| \le 2(p - 1)\sqrt{p^t}$. -/
theorem norm_deltaCharSum_le (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : ‖deltaCharSum Fq p
    t‖ ≤ 2 * ((p : ℝ) - 1) * Real.sqrt ((p : ℝ) ^ t) := by
  classical
  rw [deltaCharSum_eq_neg_sum_kloostermanSumCanonical ht hq, norm_neg]
  have hle : ‖∑ z ∈ Finset.univ.erase (0 : ZMod p), kloostermanSumCanonical (algebraMap (ZMod p)
      (subfieldFt Fq p t) (z ^ 2))‖ ≤ ∑ z ∈ Finset.univ.erase (0 : ZMod p), (2 * Real.sqrt ((p : ℝ)
      ^ t)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz ↦ ?_)
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 (Finset.mem_erase.mp hz).1; have haz2 : algebraMap (ZMod
      p) (subfieldFt Fq p t) (z ^ 2) ≠ 0 := fun h0 ↦ hz2 ((injective_iff_map_eq_zero (algebraMap
      (ZMod p) (subfieldFt Fq p t))).mp (algebraMap (ZMod p) (subfieldFt Fq p t)).injective (z ^ 2)
      h0); have hbound := norm_kloostermanSumCanonical_le haz2; rw [card_subfieldFt hq,
      Nat.cast_pow] at hbound; exact hbound
  refine hle.trans_eq ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
    nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]; ring
/-- Real absolute-value form of Equation (4.5). -/
theorem abs_deltaCharSumInt_le_real (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) :
    |(deltaCharSumInt Fq p t : ℝ)| ≤ 2 * ((p : ℝ) - 1) * Real.sqrt ((p : ℝ) ^ t) := by
  have h := norm_deltaCharSum_le (Fq := Fq) (p := p) (t := t) ht hq; rw [←
    coe_deltaCharSumInt_eq_deltaCharSum, Complex.norm_intCast] at h; exact h
/-- Sharp integer bound $|S| \le p^t - p$ for $t > 2$ ($t \ge 3$), deduced from Equation (4.5). -/
theorem abs_deltaCharSumInt_le (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : |deltaCharSumInt
    Fq p t| ≤ (p : ℤ) ^ t - (p : ℤ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le; have hreal := abs_deltaCharSumInt_le_real (Fq :=
    Fq) (p := p) (t := t) (by omega) hq; have hpos_pt : (0 : ℝ) ≤ (p : ℝ) ^ t := (by positivity)
  have hsq_real : ((deltaCharSumInt Fq p t : ℝ)) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ t := by
    calc ((deltaCharSumInt Fq p t : ℝ)) ^ 2 = |(deltaCharSumInt Fq p t : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * ((p : ℝ) - 1) * Real.sqrt ((p : ℝ) ^ t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hreal
        2
      _ = 4 * ((p : ℝ) - 1) ^ 2 * (Real.sqrt ((p : ℝ) ^ t)) ^ 2 := by ring
      _ = 4 * ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ t := by rw [Real.sq_sqrt hpos_pt]
  have hsq_int : (deltaCharSumInt Fq p t) ^ 2 ≤ 4 * ((p : ℤ) - 1) ^ 2 * (p : ℤ) ^ t :=
    (by exact_mod_cast hsq_real); have hp_int : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast hp2); have
    hpow_ge : (p : ℤ) ^ 3 ≤ (p : ℤ) ^ t := pow_le_pow_right₀ (by omega) (by omega)
  have hpoly : 4 * ((p : ℤ) - 1) ^ 2 + 2 * ((p : ℤ) - 1) + 2 ≤ (p : ℤ) ^ 3 := by
    have hu : 0 ≤ (p : ℤ) - 2 := (by omega); have hid : (p : ℤ) ^ 3 - (4 * ((p : ℤ) - 1) ^ 2 + 2 *
      ((p : ℤ) - 1) + 2) = ((p : ℤ) - 2) ^ 3 + 2 * ((p : ℤ) - 2) ^ 2 + 2 * ((p : ℤ) - 2) :=
      (by ring); have : 0 ≤ ((p : ℤ) - 2) ^ 3 + 2 * ((p : ℤ) - 2) ^ 2 + 2 * ((p : ℤ) - 2) :=
      (by positivity); linarith
  have hlt_sq : 4 * ((p : ℤ) - 1) ^ 2 * (p : ℤ) ^ t < ((p : ℤ) ^ t - (p : ℤ) + 1) ^ 2 := by
    have hdiff : ((p : ℤ) ^ t - (p : ℤ) + 1) ^ 2 - 4 * ((p : ℤ) - 1) ^ 2 * (p : ℤ) ^ t = (p : ℤ) ^ t
      * ((p : ℤ) ^ t - (4 * ((p : ℤ) - 1) ^ 2 + 2 * ((p : ℤ) - 1))) + ((p : ℤ) - 1) ^ 2 :=
      (by ring); have h1 : 0 < (p : ℤ) ^ t := (by positivity); have h2 : 2 ≤ (p : ℤ) ^ t - (4 * ((p
      : ℤ) - 1) ^ 2 + 2 * ((p : ℤ) - 1)) := (by linarith); have h3 : 1 ≤ ((p : ℤ) - 1) ^ 2 :=
      (by nlinarith); nlinarith
  have habs_sq : |deltaCharSumInt Fq p t| ^ 2 < ((p : ℤ) ^ t - (p : ℤ) + 1) ^ 2 :=
    (by rw [sq_abs]; exact hsq_int.trans_lt hlt_sq)
  have hpos_rhs : 0 ≤ (p : ℤ) ^ t - (p : ℤ) + 1 := (by nlinarith); have habs_lt : |deltaCharSumInt
    Fq p t| < (p : ℤ) ^ t - (p : ℤ) + 1 := (by nlinarith [abs_nonneg (deltaCharSumInt Fq p t)]);
    omega
/-- Lower and upper bounds $-(p^t - p) \le S \le p^t - p$ for $t > 2$. -/
theorem deltaCharSumInt_bounds (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : -((p : ℤ) ^ t -
  (p : ℤ)) ≤ deltaCharSumInt Fq p t ∧ deltaCharSumInt Fq p t ≤ (p : ℤ) ^ t - (p : ℤ) := abs_le.mp
  (abs_deltaCharSumInt_le ht hq)
end ExponentialSumS
/-! ### 3. Zero-Count $N(a, b)$ and Lemma 4.2 -/
section ZeroCountLemma42
variable {Fq : Type*} [Field Fq]
/-- Predicate expressing $a \in \mathbb{F}_p^\times \subseteq \mathbb{F}_q^\times$: $a$ is the image
of a nonzero element of $\mathbb{F}_p = \mathrm{ZMod}\ p$. -/
def memBaseFieldUnits (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) Fq] (a : Fq) : Prop := ∃ z : ZMod p,
  z ≠ 0 ∧ algebraMap (ZMod p) Fq z = a
/-- Unfolding equivalence for `memBaseFieldUnits`. -/
@[grind =] theorem memBaseFieldUnits_iff {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq] {a : Fq} :
  memBaseFieldUnits p a ↔ ∃ z : ZMod p, z ≠ 0 ∧ algebraMap (ZMod p) Fq z = a := Iff.rfl
/-- Decidability of `memBaseFieldUnits p` when `Fq` has decidable equality. -/
scoped instance instDecidablePredMemBaseFieldUnits {p : ℕ} [Fact p.Prime] [DecidableEq Fq]
    [Algebra (ZMod p) Fq] : DecidablePred (memBaseFieldUnits (Fq := Fq) p) := fun a ↦
  inferInstanceAs (Decidable (∃ z : ZMod p, z ≠ 0 ∧ algebraMap (ZMod p) Fq z = a))
/-- Every element satisfying `memBaseFieldUnits p a` is nonzero. -/
theorem ne_zero_of_memBaseFieldUnits {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq] {a : Fq} (ha :
    memBaseFieldUnits p a) : a ≠ 0 := by
  rcases ha with ⟨z, hz, rfl⟩; exact fun h0 ↦ hz ((injective_iff_map_eq_zero (algebraMap (ZMod p)
    Fq)).mp (algebraMap (ZMod p) Fq).injective z h0)
/-- Zero does not satisfy `memBaseFieldUnits p`. -/
@[simp] theorem not_memBaseFieldUnits_zero {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq] : ¬
  memBaseFieldUnits p (0 : Fq) := fun h ↦ ne_zero_of_memBaseFieldUnits h rfl
/-- When `algebraMap (ZMod p) Fq z = a`, `trace1m Fq p (a * x) = z * trace1m Fq p x`. -/
theorem trace1m_mul_of_memBaseFieldUnits {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq] {z : ZMod p}
    {a : Fq} (hz : algebraMap (ZMod p) Fq z = a) (x : Fq) : trace1m Fq p (a * x) = z * trace1m Fq p
    x := by rw [← hz]; exact trace1m_algebraMap_mul z x
variable [Fintype Fq]
/-- When $a \neq 0$ and $a \notin \mathbb{F}_p^\times$, every joint fiber $\{x \in \mathbb{F}_q :
\mathrm{Tr}_1^m(x) = c_1 \wedge \mathrm{Tr}_1^m(a x) = c_2\}$ has cardinality $p^{2t - 2}$. -/
private lemma card_filter_trace1m_and_mul_eq {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq] (ht : 0
    < t) (hq : Fintype.card Fq = p ^ (2 * t)) {a : Fq} (ha0 : a ≠ 0) (ha : ¬ memBaseFieldUnits p a)
    (c₁ c₂ : ZMod p) : (Finset.univ.filter fun x : Fq ↦ trace1m Fq p x = c₁ ∧ trace1m Fq p (a * x) =
    c₂).card = p ^ (2 * t - 2) := by
  classical
  have hp2_ne : ((p : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Fact.out :
    p.Prime).ne_zero)
  have hlin_indep {z₁ z₂ : ZMod p} (h : algebraMap (ZMod p) Fq z₁ + algebraMap (ZMod p) Fq z₂ * a =
      0) : z₁ = 0 ∧ z₂ = 0 := by
    by_cases hz₂ : z₂ = 0
    · subst hz₂; rw [map_zero, zero_mul, add_zero] at h; exact ⟨(injective_iff_map_eq_zero
        (algebraMap (ZMod p) Fq)).mp (algebraMap (ZMod p) Fq).injective z₁ h, rfl⟩
    · exfalso
      have ha_eq : algebraMap (ZMod p) Fq (-z₁ * z₂⁻¹) = a := by
        rw [map_mul, map_neg, map_inv₀]; have hz₂_map : algebraMap (ZMod p) Fq z₂ ≠ 0 := fun h0 ↦
          hz₂ ((injective_iff_map_eq_zero (algebraMap (ZMod p) Fq)).mp (algebraMap (ZMod p)
          Fq).injective z₂ h0); apply mul_right_cancel₀ hz₂_map; rw [mul_assoc, inv_mul_cancel₀
          hz₂_map, mul_one]; linear_combination -h
      have hne : -z₁ * z₂⁻¹ ≠ 0 := fun h0 ↦ ha0 (by rw [← ha_eq, h0, map_zero]); exact ha ⟨-z₁ *
        z₂⁻¹, hne, ha_eq⟩
  have hsum : ((p : ℂ) ^ 2) * ((Finset.univ.filter fun x : Fq ↦ trace1m Fq p x = c₁ ∧ trace1m Fq p
      (a * x) = c₂).card : ℂ) = ∑ x : Fq, (∑ z₁ : ZMod p, ZMod.stdAddChar (z₁ * (trace1m Fq p x -
      c₁))) * (∑ z₂ : ZMod p, ZMod.stdAddChar (z₂ * (trace1m Fq p (a * x) - c₂))) := by
    simp_rw [sum_zmod_stdAddChar_mul, sub_eq_zero]
    have hite (x : Fq) : (if trace1m Fq p x = c₁ then (p : ℂ) else 0) * (if trace1m Fq p (a * x) =
        c₂ then (p : ℂ) else 0) = if (trace1m Fq p x = c₁ ∧ trace1m Fq p (a * x) = c₂) then (p : ℂ)
        ^ 2 else 0 := by
      by_cases h1 : trace1m Fq p x = c₁ <;> by_cases h2 : trace1m Fq p (a * x) = c₂ <;>
        simp [h1, h2, sq]
    simp_rw [hite]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hswap : (∑ x : Fq, (∑ z₁ : ZMod p, ZMod.stdAddChar (z₁ * (trace1m Fq p x - c₁))) * (∑ z₂ :
      ZMod p, ZMod.stdAddChar (z₂ * (trace1m Fq p (a * x) - c₂)))) = (p ^ (2 * t) : ℂ) := by
    have hprod (x : Fq) : (∑ z₁ : ZMod p, ZMod.stdAddChar (z₁ * (trace1m Fq p x - c₁))) * (∑ z₂ :
        ZMod p, ZMod.stdAddChar (z₂ * (trace1m Fq p (a * x) - c₂))) = ∑ z : ZMod p × ZMod p,
        ZMod.stdAddChar (z.1 * (trace1m Fq p x - c₁)) * ZMod.stdAddChar (z.2 * (trace1m Fq p (a * x)
        - c₂)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]; refine Finset.sum_congr rfl fun z₁ _ ↦ by rw
        [Finset.mul_sum]
    simp_rw [hprod]; rw [Finset.sum_comm]
    have hterm (z : ZMod p × ZMod p) : (∑ x : Fq, ZMod.stdAddChar (z.1 * (trace1m Fq p x - c₁)) *
        ZMod.stdAddChar (z.2 * (trace1m Fq p (a * x) - c₂))) = if z = (0, 0) then (p ^ (2 * t) : ℂ)
        else 0 := by
      by_cases hz : z = (0, 0)
      · subst hz; simp [hq]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
        have hfac (x : Fq) : ZMod.stdAddChar (z.1 * (trace1m Fq p x - c₁)) * ZMod.stdAddChar (z.2 *
            (trace1m Fq p (a * x) - c₂)) = ZMod.stdAddChar (-(z.1 * c₁ + z.2 * c₂)) *
            AddChar.FiniteField.stdAddChar Fq ((algebraMap (ZMod p) Fq z.1 + algebraMap (ZMod p) Fq
            z.2 * a) * x) := by
          rw [stdAddChar_eq_comp_trace1m (p := p), add_mul, map_add, trace1m_algebraMap_mul,
            mul_assoc, trace1m_algebraMap_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul];
            congr 1; ring
        simp_rw [hfac, ← Finset.mul_sum]; have hcomb_ne : algebraMap (ZMod p) Fq z.1 + algebraMap
          (ZMod p) Fq z.2 * a ≠ 0 := fun h0 ↦ hz (Prod.ext (hlin_indep h0).1 (hlin_indep h0).2); rw
          [sum_addChar_mul_eq_ite (AddChar.FiniteField.stdAddChar_ne_one Fq), ite_eq_right_iff.mpr
          fun h ↦ (hcomb_ne h).elim, mul_zero]
    simp_rw [hterm]; simp
  have hpow : p ^ 2 * p ^ (2 * t - 2) = p ^ (2 * t) :=
    (by rw [← pow_add, Nat.add_sub_of_le (by omega)]); have hmul : ((p : ℂ) ^ 2) *
    ((Finset.univ.filter fun x : Fq ↦ trace1m Fq p x = c₁ ∧ trace1m Fq p (a * x) = c₂).card : ℂ) =
    ((p : ℂ) ^ 2) * ((p ^ (2 * t - 2) : ℕ) : ℂ) := (by rw [hsum, hswap]; exact_mod_cast hpow.symm)
  exact Nat.cast_injective (mul_left_cancel₀ hp2_ne hmul)
/-- Every fiber of the intermediate trace $\mathrm{Tr}_1^t : \mathbb{F}_{p^t} \to \mathbb{F}_p$ has
cardinality $p^{t - 1}$ when $|\mathbb{F}_q| = p^{2t}$ and $t > 0$. -/
private lemma card_filter_trace1t_eq {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq] [Fintype
  (subfieldFt Fq p t)] (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (c : ZMod p) :
  (Finset.univ.filter fun u : subfieldFt Fq p t ↦ trace1t Fq p t u = c).card = p ^ (t - 1) :=
  card_filter_trace_eq (trace1t Fq p t) (fun u ↦ stdAddChar_subfieldFt_eq_comp_trace1t u) ht
    (by convert card_subfieldFt hq) c
variable [DecidableEq Fq]
/-- Number of nonzero $y \in \mathbb{F}_q^\times$ with $\mathrm{Tr}_1^m(y^{p^t - 1}) = 0$. -/
theorem card_filter_erase_zero_pow_sub_one_trace_zero {p t : ℕ} [Fact p.Prime] [Algebra (ZMod
    p) Fq] (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : ((Finset.univ.erase (0 : Fq)).filter
    fun y : Fq ↦ trace1m Fq p (y ^ (p ^ t - 1)) = 0).card = (p ^ t - 1) * ((deltaSet Fq p t).filter
    fun w : Fq ↦ trace1m Fq p w = 0).card := by
  let D0 := (deltaSet Fq p t).filter fun w : Fq ↦ trace1m Fq p w = 0
  have hmaps : ∀ y ∈ (Finset.univ.erase (0 : Fq)).filter (fun y : Fq ↦ trace1m Fq p (y ^ (p ^ t -
      1)) = 0), y ^ (p ^ t - 1) ∈ D0 := fun y hy ↦ by
    rw [Finset.mem_filter, Finset.mem_erase] at hy; exact Finset.mem_filter.mpr
      ⟨pow_sub_one_mem_deltaSet hq hy.1.1, hy.2⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := fun y : Fq ↦ y ^ (p ^ t - 1)) (t := D0) hmaps]
  have hterm : ∀ w ∈ D0, (((Finset.univ.erase (0 : Fq)).filter (fun y : Fq ↦ trace1m Fq p (y ^ (p ^
      t - 1)) = 0)).filter fun y : Fq ↦ y ^ (p ^ t - 1) = w).card = p ^ t - 1 := fun w hw ↦ by
    rw [Finset.mem_filter] at hw
    have hfeq : (((Finset.univ.erase (0 : Fq)).filter (fun y : Fq ↦ trace1m Fq p (y ^ (p ^ t - 1)) =
        0)).filter fun y : Fq ↦ y ^ (p ^ t - 1) = w) = (Finset.univ.erase (0 : Fq)).filter fun y :
        Fq ↦ y ^ (p ^ t - 1) = w := by
      ext y; simp only [Finset.mem_filter, Finset.mem_erase]; exact ⟨fun ⟨⟨hy0, _⟩, hyw⟩ ↦ ⟨hy0,
        hyw⟩, fun ⟨hy0, hyw⟩ ↦ ⟨⟨hy0, by rw [hyw, hw.2]⟩, hyw⟩⟩
    rw [hfeq]; exact card_filter_pow_sub_one_eq_of_mem_deltaSet ht hq hw.1
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
variable (Fq) in
/-- The zero-count $N(a, b) = |\{(x, y) \in D : \mathrm{Tr}_1^m(a x + b y) = 0\}|$ from Lemma 4.2
(`\label{weight}`, line 334). -/
noncomputable def zeroCountD (p t : ℕ) [Fact p.Prime] [Algebra (ZMod p) Fq] (a b : Fq) : ℕ :=
  ((definingSet Fq p t).filter fun xy : Fq × Fq ↦ trace1m Fq p (a * xy.1 + b * xy.2) = 0).card
/-- Definitional equation for `zeroCountD`. -/
theorem zeroCountD_def {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq] (a b : Fq) :
    zeroCountD Fq p t a b =
      ((definingSet Fq p t).filter fun xy : Fq × Fq ↦
        trace1m Fq p (a * xy.1 + b * xy.2) = 0).card := rfl
/-- Every zero-count `zeroCountD Fq p t a b` is at most `(definingSet Fq p t).card`. -/
theorem zeroCountD_le_card_definingSet {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq] (a b : Fq) :
  zeroCountD Fq p t a b ≤ (definingSet Fq p t).card := Finset.card_filter_le _ _
/-- Fiberwise decomposition of `zeroCountD Fq p t a b + 1` over `y : Fq`. -/
private lemma zeroCountD_add_one_eq_sum_card_filter {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq]
    (ht : 0 < t) (a b : Fq) : zeroCountD Fq p t a b + 1 = ∑ y : Fq, (Finset.univ.filter fun x : Fq ↦
    trace1m Fq p x = -trace1m Fq p (y ^ (p ^ t - 1)) ∧ trace1m Fq p (a * x) = -trace1m Fq p (b *
    y)).card := by
  have hp1 : 1 < p ^ t := Nat.one_lt_pow ht.ne' (Fact.out : p.Prime).one_lt; have h0_pow : (0 : Fq)
    ^ (p ^ t - 1) = 0 := zero_pow (by omega); let S : Finset (Fq × Fq) := Finset.univ.filter fun xy
    : Fq × Fq ↦ trace1m Fq p (xy.1 + xy.2 ^ (p ^ t - 1)) = 0 ∧ trace1m Fq p (a * xy.1 + b * xy.2) =
    0; have h0_mem : ((0, 0) : Fq × Fq) ∈ S := (by simp [S, h0_pow]); have hfilter_eq :
    ((definingSet Fq p t).filter fun xy : Fq × Fq ↦ trace1m Fq p (a * xy.1 + b * xy.2) = 0) =
    S.erase (0, 0) := (by ext xy; simp [definingSet, S, and_assoc]); rw [zeroCountD, hfilter_eq,
    Finset.card_erase_of_mem h0_mem, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨(0, 0), h0_mem⟩)];
    simp only [S, Finset.card_filter, map_add, add_eq_zero_iff_eq_neg];
    exact Fintype.sum_prod_type_right _
/-- **Lemma 4.2, Case 1 ($\mathbb{N}$ form)**: for $(a, b) \neq (0, 0)$ with $a
\notin \mathbb{F}_p^\times$, $N(a, b) = p^{2m - 2} - 1 = p^{2(2t) - 2} - 1$. -/
theorem zeroCountD_of_not_memBaseFieldUnits_nat {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq] (ht :
    0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) {a b : Fq} (hab : (a, b) ≠ (0, 0)) (ha : ¬
    memBaseFieldUnits p a) : zeroCountD Fq p t a b = p ^ (2 * (2 * t) - 2) - 1 := by
  have hsum := zeroCountD_add_one_eq_sum_card_filter (p := p) ht a b
  by_cases ha0 : a = 0
  · subst ha0; have hb0 : b ≠ 0 := fun h ↦ hab (Prod.ext rfl h)
    have hterm (y : Fq) : (Finset.univ.filter fun x : Fq ↦ trace1m Fq p x = -trace1m Fq p (y ^ (p ^
        t - 1)) ∧ trace1m Fq p ((0 : Fq) * x) = -trace1m Fq p (b * y)).card = if trace1m Fq p (b *
        y) = 0 then p ^ (2 * t - 1) else 0 := by
      simp only [zero_mul, map_zero, zero_eq_neg]; by_cases hy : trace1m Fq p (b * y) = 0 <;>
        simp [hy, card_filter_trace1m_eq (p := p) ht hq]
    simp_rw [hterm] at hsum; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      smul_eq_mul] at hsum
    have hy_card : (Finset.univ.filter fun y : Fq ↦ trace1m Fq p (b * y) = 0).card = p ^ (2 * t - 1)
        := by
      have hbij : (Finset.univ.filter fun y : Fq ↦ trace1m Fq p (b * y) = 0).card =
        (Finset.univ.filter fun z : Fq ↦ trace1m Fq p z = 0).card := Finset.card_bij (fun y _ ↦ b *
        y) (fun y hy ↦ by simpa using hy) (fun y₁ _ y₂ _ h ↦ mul_left_cancel₀ hb0 h) (fun z hz ↦
        ⟨b⁻¹ * z, by simpa [mul_inv_cancel_left₀ hb0] using hz, mul_inv_cancel_left₀ hb0 z⟩); rw
        [hbij, card_filter_trace1m_eq (p := p) ht hq 0]
    rw [hy_card, ← pow_add, show 2 * t - 1 + (2 * t - 1) = 2 * (2 * t) - 2 by omega] at hsum; omega
  · simp_rw [card_filter_trace1m_and_mul_eq ht hq ha0 ha] at hsum; rw [Finset.sum_const,
      Finset.card_univ, hq, smul_eq_mul, ← pow_add, show 2 * t + (2 * t - 2) = 2 * (2 * t) - 2 by
      omega] at hsum; omega
/-- **Lemma 4.2, Case 1 ($\mathbb{Z}$ form)**: for $(a, b) \neq (0, 0)$ with $a
\notin \mathbb{F}_p^\times$, $(N(a, b) : \mathbb{Z}) = p^{2(2t) - 2} - 1$. -/
theorem zeroCountD_of_not_memBaseFieldUnits {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq] (ht : 0 <
    t) (hq : Fintype.card Fq = p ^ (2 * t)) {a b : Fq} (hab : (a, b) ≠ (0, 0)) (ha : ¬
    memBaseFieldUnits p a) : (zeroCountD Fq p t a b : ℤ) = (p : ℤ) ^ (2 * (2 * t) - 2) - 1 := by
  rw [zeroCountD_of_not_memBaseFieldUnits_nat ht hq hab ha]; have hpos : 1 ≤ p ^ (2 * (2 * t) - 2)
    := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos; rw [Nat.cast_sub hpos, Nat.cast_pow,
    Nat.cast_one]
/-- When $a = \mathrm{algebraMap}(z_0) \in \mathbb{F}_p^\times$, $N(a, b) + 1 = p^{2t - 1} |\{y \in
\mathbb{F}_q : \mathrm{Tr}_1^m(b y) = z_0 \mathrm{Tr}_1^m(y^{p^t - 1})\}|$. -/
private lemma zeroCountD_add_one_of_algebraMap {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq] (ht :
    0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) {z₀ : ZMod p} {a : Fq} (hz₀ : algebraMap (ZMod p) Fq
    z₀ = a) (b : Fq) : zeroCountD Fq p t a b + 1 = p ^ (2 * t - 1) * (Finset.univ.filter fun y : Fq
    ↦ trace1m Fq p (b * y) = z₀ * trace1m Fq p (y ^ (p ^ t - 1))).card := by
  rw [zeroCountD_add_one_eq_sum_card_filter ht a b]
  have hterm (y : Fq) : (Finset.univ.filter fun x : Fq ↦ trace1m Fq p x = -trace1m Fq p (y ^ (p ^ t
      - 1)) ∧ trace1m Fq p (a * x) = -trace1m Fq p (b * y)).card = if trace1m Fq p (b * y) = z₀ *
      trace1m Fq p (y ^ (p ^ t - 1)) then p ^ (2 * t - 1) else 0 := by
    have hiff (x : Fq) : (trace1m Fq p x = -trace1m Fq p (y ^ (p ^ t - 1)) ∧ trace1m Fq p (a * x) =
        -trace1m Fq p (b * y)) ↔ (trace1m Fq p x = -trace1m Fq p (y ^ (p ^ t - 1)) ∧ trace1m Fq p (b
        * y) = z₀ * trace1m Fq p (y ^ (p ^ t - 1))) := by
      rw [trace1m_mul_of_memBaseFieldUnits hz₀]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [h1, mul_neg, h2]⟩⟩
      rw [h1, mul_neg, neg_inj] at h2; exact h2.symm
    simp_rw [hiff]; by_cases hy : trace1m Fq p (b * y) = z₀ * trace1m Fq p (y ^ (p ^ t - 1)) <;>
      simp [hy, card_filter_trace1m_eq (p := p) ht hq]
  simp_rw [hterm]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    smul_eq_mul, mul_comm]
/-- **Lemma 4.2, Case 2**: for $a \in \mathbb{F}_p^\times$ and $b = 0$, $N(a, 0)
= p^{2m - 2} - 1 + p^{m - 2}(p - 1) + p^{m - 2}(p^t - 1) S$. -/
theorem zeroCountD_of_memBaseFieldUnits_zero {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq] (ht : 0
    < t) (hq : Fintype.card Fq = p ^ (2 * t)) {a : Fq} (ha : memBaseFieldUnits p a) : (zeroCountD Fq
    p t a 0 : ℤ) = (p : ℤ) ^ (2 * (2 * t) - 2) - 1 + (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) - 1) + (p : ℤ)
    ^ (2 * t - 2) * ((p : ℤ) ^ t - 1) * deltaCharSumInt Fq p t := by
  rcases ha with ⟨z₀, hz₀_ne, hz₀_eq⟩; have h1 := zeroCountD_add_one_of_algebraMap ht hq hz₀_eq 0;
    have hp1 : 1 < p ^ t := Nat.one_lt_pow ht.ne' (Fact.out : p.Prime).one_lt; have h0_pow : (0 :
    Fq) ^ (p ^ t - 1) = 0 := zero_pow (by omega)
  have hfilter_eq : (Finset.univ.filter fun y : Fq ↦ trace1m Fq p ((0 : Fq) * y) = z₀ * trace1m Fq p
      (y ^ (p ^ t - 1))) = insert (0 : Fq) ((Finset.univ.erase (0 : Fq)).filter fun y : Fq ↦ trace1m
      Fq p (y ^ (p ^ t - 1)) = 0) := by
    ext y; simp only [zero_mul, map_zero, eq_comm (a := (0 : ZMod p)), mul_eq_zero, hz₀_ne,
      false_or, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    by_cases hy : y = 0
    · subst hy; simp [h0_pow]
    · simp [hy]
  rw [hfilter_eq, Finset.card_insert_of_notMem (by simp),
    card_filter_erase_zero_pow_sub_one_trace_zero ht hq] at h1
  have h1_int : (zeroCountD Fq p t a 0 : ℤ) + 1 = (p : ℤ) ^ (2 * t - 1) * (((p : ℤ) ^ t - 1) *
      (((deltaSet Fq p t).filter fun w : Fq ↦ trace1m Fq p w = 0).card : ℤ) + 1) := by
    have hpt_le : 1 ≤ p ^ t := (by omega); have hcast := congrArg (fun n : ℕ ↦ (n : ℤ)) h1;
      push_cast [Nat.cast_sub hpt_le] at hcast; exact hcast
  have hS := deltaCharSumInt_eq_mul_card_sub (Fq := Fq) ht hq; have hpow1 : (p : ℤ) ^ (2 * t - 1) =
    (p : ℤ) ^ (2 * t - 2) * (p : ℤ) := (by rw [← pow_succ, show 2 * t - 2 + 1 = 2 * t - 1 by omega])
  have hpow2 : (p : ℤ) ^ (2 * (2 * t) - 2) = (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^ t) ^ 2 := by
    rw [show 2 * (2 * t) - 2 = (2 * t - 2) + (t + t) by omega, pow_add, pow_add, sq]
  rw [hpow1] at h1_int; rw [hpow2]; linear_combination h1_int - (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^ t
    - 1) * hS
/-- Core counting formula for $|\{y \in \mathbb{F}_q : \mathrm{Tr}_1^m(b y) = z_0
\mathrm{Tr}_1^m(y^{p^t - 1})\}|$ when $z_0 \neq 0$ and $b \neq 0$. -/
private lemma card_filter_trace1m_mul_eq_of_ne_zero {α : Fq} {p t : ℕ} [Fact p.Prime] [Algebra (ZMod
    p) Fq] (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hα : orderOf α = p ^ (2 * t) - 1) {z₀
    : ZMod p} (hz₀_ne : z₀ ≠ 0) {b : Fq} (hb : b ≠ 0) : ((Finset.univ.filter fun y : Fq ↦ trace1m Fq
    p (b * y) = z₀ * trace1m Fq p (y ^ (p ^ t - 1))).card : ℤ) = 1 + (if trace1m Fq p
    ((gammaTraceZeroRep α p t ht hq hα b) ^ (p ^ t - 1)) = 0 then (p : ℤ) ^ t else 0) + (p : ℤ) ^ (2
    * t - 1) - (((deltaSet Fq p t).filter fun w : Fq ↦ trace1m Fq p w = 0).card : ℤ) := by
  classical
  let U : Finset (subfieldFt Fq p t) := Finset.univ.erase 0; let vb := gammaTraceZeroRep α p t ht hq
    hα b; have hvb_spec := gammaTraceZeroRep_spec ht hq hα hb; have hp1 : 1 < p ^ t :=
    Nat.one_lt_pow ht.ne' (Fact.out : p.Prime).one_lt; have h0_pow : (0 : Fq) ^ (p ^ t - 1) = 0 :=
    zero_pow (by omega)
  have hfilter_eq : (Finset.univ.filter fun y : Fq ↦ trace1m Fq p (b * y) = z₀ * trace1m Fq p (y ^
      (p ^ t - 1))) = insert (0 : Fq) ((Finset.univ.erase (0 : Fq)).filter fun y : Fq ↦ trace1m Fq p
      (b * y) = z₀ * trace1m Fq p (y ^ (p ^ t - 1))) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    by_cases hy : y = 0
    · subst hy; simp [h0_pow]
    · simp [hy]
  have hU_card : U.card = p ^ t - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : subfieldFt Fq p t)), Finset.card_univ,
      card_subfieldFt hq]
  have huv_eq (u : subfieldFt Fq p t) (hu : (u : Fq) ≠ 0) (v : Fq) : trace1m Fq p (b * ((u : Fq) *
      v)) = trace1t Fq p t (u * tracetm Fq p t (b * v)) ∧ ((u : Fq) * v) ^ (p ^ t - 1) = v ^ (p ^ t
      - 1) := by
    refine ⟨?_, by rw [mul_pow, (mem_subfieldFt_iff_pow_sub_one hu).mp u.2, one_mul]⟩
    have hsmul : b * ((u : Fq) * v) = u • (b * v) :=
      (by change b * ((u : Fq) * v) = (u : Fq) * (b * v); ring)
    rw [hsmul, ← trace1t_tracetm (Fq := Fq) (p := p) (t := t), LinearMap.map_smul, smul_eq_mul]
  have hbij_prod : ((Finset.univ.erase (0 : Fq)).filter fun y : Fq ↦ trace1m Fq p (b * y) = z₀ *
      trace1m Fq p (y ^ (p ^ t - 1))).card = ∑ v ∈ gammaSet α p t, (U.filter fun u : subfieldFt Fq p
      t ↦ trace1t Fq p t (u * tracetm Fq p t (b * v)) = z₀ * trace1m Fq p (v ^ (p ^ t - 1))).card :=
      by
    have hprod_eq : ((U ×ˢ gammaSet α p t).filter fun uv : subfieldFt Fq p t × Fq ↦ trace1t Fq p t
      (uv.1 * tracetm Fq p t (b * uv.2)) = z₀ * trace1m Fq p (uv.2 ^ (p ^ t - 1))).card = ∑ v ∈
      gammaSet α p t, (U.filter fun u : subfieldFt Fq p t ↦ trace1t Fq p t (u * tracetm Fq p t (b *
      v)) = z₀ * trace1m Fq p (v ^ (p ^ t - 1))).card :=
      (by simp only [Finset.card_filter, Finset.sum_product_right]); rw [← hprod_eq]
    refine (Finset.card_bij (fun uv _ ↦ (uv.1 : Fq) * uv.2) (fun uv huv ↦ ?_) (fun uv₁ huv₁ uv₂ huv₂
      hmul ↦ ?_) (fun y hy ↦ ?_)).symm
    · rw [Finset.mem_filter, Finset.mem_product] at huv; obtain ⟨⟨hu_U, hv_gamma⟩, htr_uv⟩ := huv;
        have hu_ne : (uv.1 : Fq) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hu_U).1 (Subtype.ext h0); have
        hv_ne : uv.2 ≠ 0 := ne_zero_of_mem_gammaSet ht hα hv_gamma; rw [Finset.mem_filter,
        Finset.mem_erase]; exact ⟨⟨mul_ne_zero hu_ne hv_ne, Finset.mem_univ _⟩, by rw [(huv_eq uv.1
        hu_ne uv.2).1, (huv_eq uv.1 hu_ne uv.2).2, htr_uv]⟩
    · rw [Finset.mem_filter, Finset.mem_product] at huv₁ huv₂; have hu₁_ne : (uv₁.1 : Fq) ≠ 0 := fun
        h0 ↦ (Finset.mem_erase.mp huv₁.1.1).1 (Subtype.ext h0); have hu₂_ne : (uv₂.1 : Fq) ≠ 0 :=
        fun h0 ↦ (Finset.mem_erase.mp huv₂.1.1).1 (Subtype.ext h0); have hv₁_ne : uv₁.2 ≠ 0 :=
        ne_zero_of_mem_gammaSet ht hα huv₁.1.2; have huniq := existsUnique_subfieldFt_mul_gammaSet
        ht hq hα (mul_ne_zero hu₁_ne hv₁_ne); have h1 := huniq.choose_spec.2 ((uv₁.1 : Fq), uv₁.2)
        ⟨⟨uv₁.1.2, hu₁_ne⟩, huv₁.1.2, rfl⟩; have h2 := huniq.choose_spec.2 ((uv₂.1 : Fq), uv₂.2)
        ⟨⟨uv₂.1.2, hu₂_ne⟩, huv₂.1.2, hmul.symm⟩; have h12 : ((uv₁.1 : Fq), uv₁.2) = ((uv₂.1 : Fq),
        uv₂.2) := h1.trans h2.symm; exact Prod.ext (Subtype.ext (Prod.ext_iff.mp h12).1)
        (Prod.ext_iff.mp h12).2
    · rw [Finset.mem_filter, Finset.mem_erase] at hy; obtain ⟨⟨hy_ne, _⟩, hy_eq⟩ := hy; obtain ⟨⟨u,
        v⟩, ⟨⟨hu_mem, hu_ne⟩, hv_gamma, huv_mul⟩, _⟩ := existsUnique_subfieldFt_mul_gammaSet ht hq
        hα hy_ne; let u' : subfieldFt Fq p t := ⟨u, hu_mem⟩; have hu'_ne : u' ≠ 0 := fun h0 ↦ hu_ne
        (congrArg Subtype.val h0)
      refine ⟨(u', v), ?_, huv_mul⟩
      rw [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨Finset.mem_erase.mpr ⟨hu'_ne,
        Finset.mem_univ _⟩, hv_gamma⟩, by rw [← (huv_eq u' hu_ne v).1, ← (huv_eq u' hu_ne v).2,
        huv_mul, hy_eq]⟩
  have hterm_v : ∀ v ∈ gammaSet α p t, ((U.filter fun u : subfieldFt Fq p t ↦ trace1t Fq p t (u *
      tracetm Fq p t (b * v)) = z₀ * trace1m Fq p (v ^ (p ^ t - 1))).card : ℤ) = ((p : ℤ) ^ (t - 1)
      - if trace1m Fq p (v ^ (p ^ t - 1)) = 0 then 1 else 0) + if v = vb then (if trace1m Fq p (vb ^
      (p ^ t - 1)) = 0 then (p : ℤ) ^ t - (p : ℤ) ^ (t - 1) else -(p : ℤ) ^ (t - 1)) else 0 := fun v
      hv ↦ by
    by_cases hvv : v = vb
    · subst hvv; have htr_vb : tracetm Fq p t (b * vb) = 0 := hvb_spec.2; simp only [htr_vb,
        mul_zero, map_zero, ↓reduceIte]
      by_cases htr0 : trace1m Fq p (vb ^ (p ^ t - 1)) = 0
      · simp [htr0, hU_card, Nat.cast_sub hp1.le]
      · have hne : (0 : ZMod p) ≠ z₀ * trace1m Fq p (vb ^ (p ^ t - 1)) := fun h ↦ (mul_ne_zero
          hz₀_ne htr0) h.symm; simp [htr0, hne]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hvv h).elim, add_zero]; have hw_ne : tracetm Fq p t (b * v)
        ≠ 0 := fun h0 ↦ hvv (gammaTraceZeroRep_unique ht hq hα hb hv h0); set w := tracetm Fq p t (b
        * v); set c := z₀ * trace1m Fq p (v ^ (p ^ t - 1))
      have hbij_u : (U.filter fun u : subfieldFt Fq p t ↦ trace1t Fq p t (u * w) = c).card =
        (U.filter fun s : subfieldFt Fq p t ↦ trace1t Fq p t s = c).card := Finset.card_bij (fun u _
        ↦ u * w) (fun u hu ↦ by
            rw [Finset.mem_filter, Finset.mem_erase] at hu ⊢
            exact ⟨⟨mul_ne_zero hu.1.1 hw_ne, Finset.mem_univ _⟩, hu.2⟩) (fun u₁ _ u₂ _ h ↦
              mul_right_cancel₀ hw_ne h) (fun s hs ↦ by
            rw [Finset.mem_filter, Finset.mem_erase] at hs
            refine ⟨s * w⁻¹, ?_, inv_mul_cancel_right₀ hw_ne s⟩
            rw [Finset.mem_filter, Finset.mem_erase]; exact ⟨⟨mul_ne_zero hs.1.1 (inv_ne_zero
              hw_ne), Finset.mem_univ _⟩, by rw [inv_mul_cancel_right₀ hw_ne, hs.2]⟩)
      rw [hbij_u]; have hpt1 : 1 ≤ p ^ (t - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      by_cases htr0 : trace1m Fq p (v ^ (p ^ t - 1)) = 0
      · have hc0 : c = 0 := (by simp [c, htr0]); rw [hc0, ite_eq_left_iff.mpr fun h ↦ (h
          htr0).elim]; have herase : (U.filter fun s : subfieldFt Fq p t ↦ trace1t Fq p t s = 0) =
          (Finset.univ.filter fun s : subfieldFt Fq p t ↦ trace1t Fq p t s = 0).erase 0 :=
          (by ext s; simp [U, and_comm]); rw [herase, Finset.card_erase_of_mem (by simp),
          card_filter_trace1t_eq ht hq 0, Nat.cast_sub hpt1, Nat.cast_pow, Nat.cast_one]
      · have hc_ne : c ≠ 0 := mul_ne_zero hz₀_ne htr0; rw [ite_eq_right_iff.mpr fun h ↦ (htr0
          h).elim, sub_zero]
        have hno0 : (U.filter fun s : subfieldFt Fq p t ↦ trace1t Fq p t s = c) = Finset.univ.filter
            fun s : subfieldFt Fq p t ↦ trace1t Fq p t s = c := by
          ext s; simp only [U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            true_and]; exact ⟨And.right, fun hs ↦ ⟨fun h0 ↦ hc_ne (by rw [← hs, h0, map_zero]), hs⟩⟩
        rw [hno0, card_filter_trace1t_eq ht hq c, Nat.cast_pow]
  have hsum_gamma_delta : (∑ v ∈ gammaSet α p t, if trace1m Fq p (v ^ (p ^ t - 1)) = 0 then (1 : ℤ)
      else 0) = (((deltaSet Fq p t).filter fun w : Fq ↦ trace1m Fq p w = 0).card : ℤ) := by
    rw [deltaSet_eq_image_gammaSet ht hα, Finset.filter_image, Finset.card_image_of_injOn
      ((injOn_pow_sub_one_gammaSet ht hq hα).mono (Finset.filter_subset _ _)), Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hfilter_eq, Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one, hbij_prod,
    Nat.cast_sum, Finset.sum_congr rfl hterm_v, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, card_gammaSet ht hα, nsmul_eq_mul, hsum_gamma_delta, Finset.sum_ite_eq'
    (gammaSet α p t) vb, ite_eq_left_iff.mpr fun h ↦ (h hvb_spec.1).elim]
  have hpow : ((p ^ t + 1 : ℕ) : ℤ) * (p : ℤ) ^ (t - 1) = (p : ℤ) ^ (2 * t - 1) + (p : ℤ) ^ (t - 1)
      := by
    push_cast; rw [add_mul, one_mul, ← pow_add, show t + (t - 1) = 2 * t - 1 by omega]
  rw [hpow]; dsimp [vb]; split_ifs <;> ring
/-- Unified formula for $N(a, b)$ when $a \in \mathbb{F}_p^\times$ and $b \neq 0$ (Cases 3 & 4 of
Lemma 4.2). -/
private lemma zeroCountD_of_memBaseFieldUnits_ne_zero {α : Fq} {p t : ℕ} [Fact p.Prime] [Algebra
    (ZMod p) Fq] (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hα : orderOf α = p ^ (2 * t) -
    1) {a b : Fq} (ha : memBaseFieldUnits p a) (hb : b ≠ 0) : (zeroCountD Fq p t a b : ℤ) = if
    trace1m Fq p ((gammaTraceZeroRep α p t ht hq hα b) ^ (p ^ t - 1)) = 0 then (p : ℤ) ^ (2 * (2 *
    t) - 2) - 1 + ((p : ℤ) ^ (2 * t - 2) + (p : ℤ) ^ (3 * t - 2)) * ((p : ℤ) - 1) - (p : ℤ) ^ (2 * t
    - 2) * deltaCharSumInt Fq p t else (p : ℤ) ^ (2 * (2 * t) - 2) - 1 + (p : ℤ) ^ (2 * t - 2) * ((p
    : ℤ) - 1) - (p : ℤ) ^ (3 * t - 2) - (p : ℤ) ^ (2 * t - 2) * deltaCharSumInt Fq p t := by
  rcases ha with ⟨z₀, hz₀_ne, hz₀_eq⟩; have h1 := congrArg (fun n : ℕ ↦ (n : ℤ))
    (zeroCountD_add_one_of_algebraMap ht hq hz₀_eq b); push_cast at h1; rw
    [card_filter_trace1m_mul_eq_of_ne_zero ht hq hα hz₀_ne hb] at h1; have hS :=
    deltaCharSumInt_eq_mul_card_sub (Fq := Fq) ht hq; have hpow1 : (p : ℤ) ^ (2 * t - 1) = (p : ℤ) ^
    (2 * t - 2) * (p : ℤ) := (by rw [← pow_succ, show 2 * t - 2 + 1 = 2 * t - 1 by omega])
  have hpow2 : (p : ℤ) ^ (2 * (2 * t) - 2) = ((p : ℤ) ^ (2 * t - 2)) ^ 2 * (p : ℤ) ^ 2 := by
    rw [show 2 * (2 * t) - 2 = ((2 * t - 2) + (2 * t - 2)) + 2 by omega, pow_add, pow_add, sq, sq]
  have hpow3 : (p : ℤ) ^ (3 * t - 2) = (p : ℤ) ^ (2 * t - 2) * (p : ℤ) ^ t :=
    (by rw [← pow_add, show 2 * t - 2 + t = 3 * t - 2 by omega]); rw [hpow1] at h1
  by_cases htr : trace1m Fq p ((gammaTraceZeroRep α p t ht hq hα b) ^ (p ^ t - 1)) = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h htr).elim] at h1 ⊢; rw [hpow2, hpow3]; linear_combination h1
      + (p : ℤ) ^ (2 * t - 2) * hS
  · rw [ite_eq_right_iff.mpr fun h ↦ (htr h).elim] at h1 ⊢; rw [hpow2, hpow3]; linear_combination h1
      + (p : ℤ) ^ (2 * t - 2) * hS
/-- **Lemma 4.2, Case 3**: for $a \in \mathbb{F}_p^\times$, $b \neq 0$, and
$\mathrm{Tr}_1^m(v_b^{p^t - 1}) = 0$, $N(a, b) = p^{2m - 2} - 1 + (p^{m - 2} + p^{m + t - 2})(p - 1)
- p^{m - 2} S$. -/
theorem zeroCountD_of_memBaseFieldUnits_trace_zero {α : Fq} {p t : ℕ} [Fact p.Prime] [Algebra (ZMod
    p) Fq] (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hα : orderOf α = p ^ (2 * t) - 1) {a b
    : Fq} (ha : memBaseFieldUnits p a) (hb : b ≠ 0) (htr : trace1m Fq p ((gammaTraceZeroRep α p t ht
    hq hα b) ^ (p ^ t - 1)) = 0) : (zeroCountD Fq p t a b : ℤ) = (p : ℤ) ^ (2 * (2 * t) - 2) - 1 +
    ((p : ℤ) ^ (2 * t - 2) + (p : ℤ) ^ (3 * t - 2)) * ((p : ℤ) - 1) - (p : ℤ) ^ (2 * t - 2) *
    deltaCharSumInt Fq p t := by
  rw [zeroCountD_of_memBaseFieldUnits_ne_zero ht hq hα ha hb, ite_eq_left_iff.mpr fun h ↦ (h
    htr).elim]
/-- **Lemma 4.2, Case 4**: for $a \in \mathbb{F}_p^\times$, $b \neq 0$, and
$\mathrm{Tr}_1^m(v_b^{p^t - 1}) \neq 0$, $N(a, b) = p^{2m - 2} - 1 + p^{m - 2}(p - 1) - p^{m + t -
2} - p^{m - 2} S$. -/
theorem zeroCountD_of_memBaseFieldUnits_trace_ne_zero {α : Fq} {p t : ℕ} [Fact p.Prime] [Algebra
    (ZMod p) Fq] (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hα : orderOf α = p ^ (2 * t) -
    1) {a b : Fq} (ha : memBaseFieldUnits p a) (hb : b ≠ 0) (htr : trace1m Fq p ((gammaTraceZeroRep
    α p t ht hq hα b) ^ (p ^ t - 1)) ≠ 0) : (zeroCountD Fq p t a b : ℤ) = (p : ℤ) ^ (2 * (2 * t) -
    2) - 1 + (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) - 1) - (p : ℤ) ^ (3 * t - 2) - (p : ℤ) ^ (2 * t - 2) *
    deltaCharSumInt Fq p t := by
  rw [zeroCountD_of_memBaseFieldUnits_ne_zero ht hq hα ha hb, ite_eq_right_iff.mpr fun h ↦ (htr
    h).elim]
/-- **Lemma 4.2 (`\label{weight}`, complete four-branch statement)**: explicit evaluation of $N(a,
b)$ across all four branches for $(a, b) \neq (0, 0)$. -/
theorem zeroCountD_eq_ite {α : Fq} {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq]
    (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hα :
    orderOf α = p ^ (2 * t) - 1) {a b : Fq} (hab : (a, b) ≠ (0, 0)) : (zeroCountD Fq p t a b : ℤ) =
    if ¬ memBaseFieldUnits p a then (p : ℤ) ^ (2 * (2 * t) - 2) - 1 else if b = 0 then (p : ℤ) ^ (2
    * (2 * t) - 2) - 1 + (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) - 1) + (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) ^
    t - 1) * deltaCharSumInt Fq p t else if trace1m Fq p ((gammaTraceZeroRep α p t ht hq hα b) ^ (p
    ^ t - 1)) = 0 then (p : ℤ) ^ (2 * (2 * t) - 2) - 1 + ((p : ℤ) ^ (2 * t - 2) + (p : ℤ) ^ (3 * t -
    2)) * ((p : ℤ) - 1) - (p : ℤ) ^ (2 * t - 2) * deltaCharSumInt Fq p t else (p : ℤ) ^ (2 * (2 * t)
    - 2) - 1 + (p : ℤ) ^ (2 * t - 2) * ((p : ℤ) - 1) - (p : ℤ) ^ (3 * t - 2) - (p : ℤ) ^ (2 * t - 2)
    * deltaCharSumInt Fq p t := by
  by_cases ha : ¬ memBaseFieldUnits p a
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ha).elim]; exact zeroCountD_of_not_memBaseFieldUnits ht hq
      hab ha
  · push Not at ha; rw [ite_eq_right_iff.mpr fun h ↦ (h ha).elim]
    by_cases hb : b = 0
    · subst hb; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; exact
        zeroCountD_of_memBaseFieldUnits_zero ht hq ha
    · rw [ite_eq_right_iff.mpr fun h ↦ (hb h).elim]; exact zeroCountD_of_memBaseFieldUnits_ne_zero
        ht hq hα ha hb
end ZeroCountLemma42
end Papers.arxiv_2407_10051
