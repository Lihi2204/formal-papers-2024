module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Han, Keli Pu, "The characterization of
   hyper-bent function with multiple trace terms in the extension field", arXiv:2407.01946 (v1),
   https://arxiv.org/abs/2407.01946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01946.MultiTrace
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Curve Point Counts and $\mathbb{F}_{2^6}$ Witness Computations

This module formalizes Eq. (8) (`specialTrinomialFun`), the Artin--Schreier point count
`hyperellipticCurveCard` of Section 3, and the explicit algebraic witnesses and exponential-sum
evaluations over `GaloisField 2 6` ($m = 3$, $n = 6$) used to certify standing-hypothesis
non-vacuity, Case-1 counterexamples, and Case-2 disproofs.

## Main declarations

* `Papers.arxiv_2407_01946.specialTrinomialFun`,
  `Papers.arxiv_2407_01946.hyperellipticCurveCard`,
  `Papers.arxiv_2407_01946.hyperellipticCurveCard_eq`,
  `Papers.arxiv_2407_01946.hyperellipticCurveCard_eq_sum_signChar`: Eq. (8) and the
  Artin--Schreier point-count identity for $\#\mathcal{C}(\mathbb{F}_{2^m})$.
* `Papers.arxiv_2407_01946.witnessU0`, `Papers.arxiv_2407_01946.witnessOmega4`,
  `Papers.arxiv_2407_01946.witnessT`, `Papers.arxiv_2407_01946.witnessA3`: concrete elements
  in `GaloisField 2 6` generating $U_9$, $\mathbb{F}_4$, and $\mathbb{F}_8$.
* `Papers.arxiv_2407_01946.witnessPair`, `Papers.arxiv_2407_01946.witnessRem32Pair`,
  `Papers.arxiv_2407_01946.witnessCase1Pair`: explicit two-term coefficient families on
  $R = \{1, 3\}$ and their evaluated exponential sums and Hamming weights.
* `Papers.arxiv_2407_01946.sum_signChar_trinomial_witness_eq`,
  `Papers.arxiv_2407_01946.hyperellipticCurveCard_witness_eq`: exact character sum ($-4$) and
  hyperelliptic curve point count ($5$) for $(a, b, c) = (1, 1, t)$.

## Source correspondence

Corresponds to `cas-sc-template.tex` Section 3,
Eq. (8) (line 438) and Eqs. (461--477) (point count $\#\mathcal{C}(\mathbb{F}_{2^m})$).
-/

public section

namespace Papers.arxiv_2407_01946

/-! ### 1. Eq. (8) and the Hyperelliptic Curve $\mathcal{C}$ -/

section CurveDefs

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The trinomial Boolean function
$f_{a, b, c}(x) = \mathrm{Tr}^{2m}_1((a + c u_0) x^{2^m - 1} + b x^{(2^{2m} - 1)/3})$
for $a, b, c \in \mathbb{F}_{2^m}$ and $u_0 \in \mathbb{F}_4 \setminus \mathbb{F}_2$
(Section 3, Eq. (8), line 438). -/
noncomputable def specialTrinomialFun (m : ℕ) (u₀ : subFieldFour F)
    (a b c : subFieldM F m) (x : F) : ZMod 2 :=
  absTrace (((a : F) + (c : F) * (u₀ : F)) * x ^ (2 ^ m - 1) +
    (b : F) * x ^ ((2 ^ (2 * m) - 1) / 3))

/-- Definitional unfolding of `specialTrinomialFun`. -/
lemma specialTrinomialFun_def (m : ℕ) (u₀ : subFieldFour F)
    (a b c : subFieldM F m) (x : F) :
    specialTrinomialFun m u₀ a b c x =
      absTrace (((a : F) + (c : F) * (u₀ : F)) * x ^ (2 ^ m - 1) +
        (b : F) * x ^ ((2 ^ (2 * m) - 1) / 3)) := by
  unfold specialTrinomialFun
  rfl

/-- For $m$ odd and $b = 1$, `specialTrinomialFun m u₀ a 1 c` agrees with `multiTraceFourFun`
with $R = \{1\}$, $a_1 = a + c u_0$, and quadratic coefficient $1$. -/
lemma specialTrinomialFun_one_eq_multiTraceFourFun [Finite F] [CharP F 2] {m : ℕ}
    (hm : Odd m) (hcard : Nat.card F = 2 ^ (2 * m)) (u₀ : subFieldFour F)
    (a c : subFieldM F m) :
    specialTrinomialFun m u₀ a 1 c =
      multiTraceFourFun (Nat.pos_of_ne_zero (by rintro rfl; simp at hm)) hcard {1}
        (fun _ ↦ (a : F) + (c : F) * (u₀ : F)) 1 := by
  ext x
  rw [specialTrinomialFun_def, multiTraceFourFun_def, multiTraceFun_def, Finset.sum_singleton]
  simp only [OneMemClass.coe_one, one_mul, absTrace_add]
  congr 1
  exact absTrace_of_mem_subFieldFour hm hcard
    ⟨x ^ ((2 ^ (2 * m) - 1) / 3),
      pow_two_pow_sub_one_div_three_mem_subFieldFour
        (Nat.pos_of_ne_zero (by rintro rfl; simp at hm)) hcard x⟩

/-- Projective point count $\#\mathcal{C}(\mathbb{F}_{2^m})$ (including the unique point at
infinity) of the hyperelliptic curve
$\mathcal{C}: y^2 + y(x^2 + x + 1) = c x^2(x^2 + x + 1) + a(x^2 + x + 1)$
(Section 3, line 461). -/
noncomputable def hyperellipticCurveCard [Finite F] {m : ℕ} (a c : subFieldM F m) : ℕ :=
  let _ := Fintype.ofFinite (subFieldM F m)
  let _ := Classical.decEq (subFieldM F m)
  1 + Finset.card (Finset.univ.filter fun p : subFieldM F m × subFieldM F m ↦
    p.2 ^ 2 + p.2 * (p.1 ^ 2 + p.1 + 1) =
      c * p.1 ^ 2 * (p.1 ^ 2 + p.1 + 1) + a * (p.1 ^ 2 + p.1 + 1))

/-- Definitional unfolding of `hyperellipticCurveCard`. -/
lemma hyperellipticCurveCard_def [Finite F] {m : ℕ} (a c : subFieldM F m)
    [instF : Fintype (subFieldM F m)] [instD : DecidableEq (subFieldM F m)] :
    hyperellipticCurveCard a c =
      1 + Finset.card (Finset.univ.filter fun p : subFieldM F m × subFieldM F m ↦
        p.2 ^ 2 + p.2 * (p.1 ^ 2 + p.1 + 1) =
          c * p.1 ^ 2 * (p.1 ^ 2 + p.1 + 1) + a * (p.1 ^ 2 + p.1 + 1)) := by
  unfold hyperellipticCurveCard
  rw [Subsingleton.elim (Fintype.ofFinite (subFieldM F m)) instF,
    Subsingleton.elim (Classical.decEq (subFieldM F m)) instD]

/-- Artin--Schreier fiber count over $\mathbb{F}_{2^m}$ via
`FiniteField.natCard_pow_natCard_sub_fiber`. -/
private lemma card_artinSchreier_fiber [Finite F] [CharP F 2] {m : ℕ}
    (w : subFieldM F m) [Fintype (subFieldM F m)] :
    let _ := Classical.decEq (subFieldM F m)
    Finset.card (Finset.univ.filter fun t : subFieldM F m ↦ t ^ 2 + t = w) =
      if subTrace m w = 0 then 2 else 0 := by
  classical
  have _ : Finite (subFieldM F m) := Subtype.finite
  have h := FiniteField.natCard_pow_natCard_sub_fiber (K := ZMod 2) (L := subFieldM F m) w
  rw [Nat.card_zmod, ← subTrace_def] at h
  have hsub : {y : subFieldM F m // y ^ 2 - y = w} =
      {t : subFieldM F m // t ^ 2 + t = w} := by
    simp_rw [sub_eq_add_neg, CharTwo.neg_eq]
  rw [hsub, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  convert h

/-- Point-count formula
$\#\mathcal{C}(\mathbb{F}_{2^m}) = 1 + 2 \cdot \#\{x \in \mathbb{F}_{2^m} \mid
\mathrm{Tr}^m_1((cx^2 + a)/(x^2 + x + 1)) = 0\}$ for $m$ odd (Section 3, line 471). -/
theorem hyperellipticCurveCard_eq [Finite F] [CharP F 2] {m : ℕ} (hm : Odd m)
    (hcard : Nat.card F = 2 ^ (2 * m)) (a c : subFieldM F m)
    [Fintype (subFieldM F m)] :
    let _ := Classical.decEq (subFieldM F m)
    hyperellipticCurveCard a c =
      1 + 2 * Finset.card (Finset.univ.filter fun x : subFieldM F m ↦
        subTrace m ((c * x ^ 2 + a) / (x ^ 2 + x + 1)) = 0) := by
  classical
  rw [hyperellipticCurveCard_def]
  congr 1
  have htr1 : subTrace m (1 : subFieldM F m) = 1 := subTrace_one_of_odd hm hcard
  have hfiber : ∀ x : subFieldM F m,
      Finset.card ((Finset.univ : Finset (subFieldM F m)).filter fun y ↦
        y ^ 2 + y * (x ^ 2 + x + 1) = c * x ^ 2 * (x ^ 2 + x + 1) + a * (x ^ 2 + x + 1)) =
      if subTrace m ((c * x ^ 2 + a) / (x ^ 2 + x + 1)) = 0 then 2 else 0 := by
    intro x
    have hd : x ^ 2 + x + 1 ≠ 0 := sq_add_self_add_ne_zero htr1 x
    rw [← card_artinSchreier_fiber ((c * x ^ 2 + a) / (x ^ 2 + x + 1))]
    refine Finset.card_bij (fun y _ ↦ y / (x ^ 2 + x + 1)) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hdiv : (y / (x ^ 2 + x + 1)) ^ 2 + y / (x ^ 2 + x + 1) =
          (y ^ 2 + y * (x ^ 2 + x + 1)) / (x ^ 2 + x + 1) ^ 2 := by
        field_simp [hd]
      rw [hdiv, div_eq_div_iff (pow_ne_zero 2 hd) hd]
      calc (y ^ 2 + y * (x ^ 2 + x + 1)) * (x ^ 2 + x + 1)
          = (c * x ^ 2 * (x ^ 2 + x + 1) + a * (x ^ 2 + x + 1)) * (x ^ 2 + x + 1) := by rw [hy]
        _ = (c * x ^ 2 + a) * (x ^ 2 + x + 1) ^ 2 := by ring
    · intro y₁ _ y₂ _ h
      exact (div_left_inj₀ hd).mp h
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      refine ⟨t * (x ^ 2 + x + 1), ?_, mul_div_cancel_right₀ t hd⟩
      have hsq : (c * x ^ 2 + a) / (x ^ 2 + x + 1) * (x ^ 2 + x + 1) ^ 2 =
          c * x ^ 2 * (x ^ 2 + x + 1) + a * (x ^ 2 + x + 1) := by
        field_simp [hd]
      calc (t * (x ^ 2 + x + 1)) ^ 2 + (t * (x ^ 2 + x + 1)) * (x ^ 2 + x + 1)
          = (t ^ 2 + t) * (x ^ 2 + x + 1) ^ 2 := by ring
        _ = (c * x ^ 2 + a) / (x ^ 2 + x + 1) * (x ^ 2 + x + 1) ^ 2 := by rw [ht]
        _ = c * x ^ 2 * (x ^ 2 + x + 1) + a * (x ^ 2 + x + 1) := hsq
  have hsigma : Finset.card (Finset.univ.filter fun p : subFieldM F m × subFieldM F m ↦
      p.2 ^ 2 + p.2 * (p.1 ^ 2 + p.1 + 1) =
        c * p.1 ^ 2 * (p.1 ^ 2 + p.1 + 1) + a * (p.1 ^ 2 + p.1 + 1)) =
      ∑ x : subFieldM F m, Finset.card ((Finset.univ : Finset (subFieldM F m)).filter fun y ↦
        y ^ 2 + y * (x ^ 2 + x + 1) = c * x ^ 2 * (x ^ 2 + x + 1) + a * (x ^ 2 + x + 1)) := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      injection h with h1 h2
      subst h1; subst h2; rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨(q.1, q.2), hq, rfl⟩
  rw [hsigma]
  simp_rw [hfiber]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Point count of $\mathcal{C}(\mathbb{F}_{2^m})$ in terms of the character sum
(Section 3, line 477):
$\#\mathcal{C}(\mathbb{F}_{2^m}) = 2^m + 1 +
\sum_{x \in \mathbb{F}_{2^m}} \chi(\mathrm{Tr}^m_1((cx^2 + a)/(x^2 + x + 1)))$. -/
theorem hyperellipticCurveCard_eq_sum_signChar [Finite F] [CharP F 2] {m : ℕ} (hm : Odd m)
    (hcard : Nat.card F = 2 ^ (2 * m)) (a c : subFieldM F m) [Fintype (subFieldM F m)] :
    (hyperellipticCurveCard a c : ℤ) =
      (2 : ℤ) ^ m + 1 +
        ∑ x : subFieldM F m, signChar (subTrace m ((c * x ^ 2 + a) / (x ^ 2 + x + 1))) := by
  classical
  have _ : Finite (subFieldM F m) := Subtype.finite
  rw [hyperellipticCurveCard_eq hm hcard a c,
    sum_signChar_eq_card_sub_two_mul_hammingWeight, ← Nat.card_eq_fintype_card,
    card_subFieldM hcard, hammingWeight_def]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (subFieldM F m)))
    (fun x ↦ subTrace m ((c * x ^ 2 + a) / (x ^ 2 + x + 1)) = 0)
  have hv : ∀ v : ZMod 2, v ≠ 0 ↔ v = 1 := by decide
  have hne : (Finset.univ.filter fun x : subFieldM F m ↦
      subTrace m ((c * x ^ 2 + a) / (x ^ 2 + x + 1)) ≠ 0) =
      (Finset.univ.filter fun x : subFieldM F m ↦
        subTrace m ((c * x ^ 2 + a) / (x ^ 2 + x + 1)) = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hv _
  rw [hne, Finset.card_univ, ← Nat.card_eq_fintype_card, card_subFieldM hcard] at hpart
  zify at hpart
  push_cast
  omega

end CurveDefs

/-! ### 2. Algebraic Witness Machinery on `GaloisField 2 6` ($m = 3$, $n = 6$) -/

section Witnesses26

private lemma galoisField26_natCard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3) := by
  simpa using GaloisField.card 2 6 (by decide)

private noncomputable instance instFiniteGaloisField26 : Finite (GaloisField 2 6) :=
  Nat.finite_of_card_ne_zero (by rw [galoisField26_natCard]; decide)

private lemma galoisField26_fintypeCard :
    let _ := Fintype.ofFinite (GaloisField 2 6)
    Fintype.card (GaloisField 2 6) = 2 ^ (2 * 3) := by
  let _ := Fintype.ofFinite (GaloisField 2 6)
  exact (Nat.card_eq_fintype_card).symm.trans galoisField26_natCard

private lemma exists_primitive_unitSubgroup_galoisField26 :
    ∃ u₀ : unitSubgroup (GaloisField 2 6) 3, orderOf u₀ = 9 := by
  obtain ⟨u₀, hu₀⟩ := IsCyclic.exists_generator (α := unitSubgroup (GaloisField 2 6) 3)
  refine ⟨u₀, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hu₀, card_unitSubgroup galoisField26_natCard]
  norm_num

/-- A primitive $9$-th root of unity $u_0 \in U_{2^3 + 1}$ inside `GaloisField 2 6`. -/
noncomputable def witnessU0 : unitSubgroup (GaloisField 2 6) 3 :=
  Classical.choose exists_primitive_unitSubgroup_galoisField26

/-- `witnessU0` has exact multiplicative order $9 = 2^3 + 1$. -/
theorem witnessU0_orderOf : orderOf witnessU0 = 9 :=
  Classical.choose_spec exists_primitive_unitSubgroup_galoisField26

/-- `witnessU0 ≠ 1`. -/
theorem witnessU0_ne_one : witnessU0 ≠ 1 := by
  intro h
  have h1 := witnessU0_orderOf
  rw [h, orderOf_one] at h1
  omega

/-- $u_0 + u_0^{-1} \ne 0$ for `witnessU0`. -/
theorem witnessU0_add_inv_ne_zero :
    ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 1 +
      (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)⁻¹) ^ 1 ≠ 0 :=
  unit_pow_add_inv_pow_ne_zero_of_orderOf_eq (by decide) witnessU0_orderOf (by decide)

/-- Nonvanishing of $u_0^r + u_0^{-r}$ for $r \in \{1, 3\}$ on `witnessU0`. -/
lemma witnessU0_one_three_hden :
    ∀ r ∈ ({1, 3} : Finset ℕ), ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ r +
      (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)⁻¹) ^ r ≠ 0 := by
  intro r hr
  apply unit_pow_add_inv_pow_ne_zero_of_orderOf_eq (by decide) witnessU0_orderOf
  rcases Finset.mem_insert.mp hr with rfl | hr3
  · decide
  · rw [Finset.mem_singleton.mp hr3]; decide

private lemma witnessU0_val_pow_nine :
    ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 9 = 1 := by
  have h1 : witnessU0 ^ 9 = 1 := witnessU0_orderOf ▸ pow_orderOf_eq_one witnessU0
  have hv := congrArg (fun u : unitSubgroup (GaloisField 2 6) 3 ↦ ((u : (GaloisField 2 6)ˣ) :
    GaloisField 2 6)) h1
  simpa using hv

private lemma witnessU0_val_pow_three_ne_one :
    ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 3 ≠ 1 := by
  intro h
  have h3 : witnessU0 ^ 3 = 1 := by
    ext
    simpa using h
  have hdvd : orderOf witnessU0 ∣ 3 := orderOf_dvd_of_pow_eq_one h3
  rw [witnessU0_orderOf] at hdvd
  omega

/-- `witnessU0` does not lie in $\mathbb{F}_8 = \text{subFieldM}\ (\text{GaloisField}\ 2\ 6)\ 3$. -/
theorem witnessU0_val_not_mem_subFieldM :
    ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ∉ subFieldM (GaloisField 2 6) 3 := by
  intro hmem
  rw [mem_subFieldM_iff, show 2 ^ 3 = 8 by norm_num] at hmem
  have hu8 : ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 8 =
      (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6))⁻¹ :=
    coe_pow_two_pow_eq_inv witnessU0.2
  rw [hu8] at hmem
  have hsq : witnessU0 ^ 2 = 1 := by
    ext
    change ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 2 = 1
    rw [sq]
    nth_rw 1 [← hmem]
    exact inv_mul_cancel₀ witnessU0.1.ne_zero
  have hdvd : orderOf witnessU0 ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  rw [witnessU0_orderOf] at hdvd
  omega

private lemma witnessU0_cyclotomic :
    ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 6 +
      ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 3 + 1 = 0 := by
  let u : GaloisField 2 6 := ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)
  have hu3 : u ^ 3 + 1 ≠ 0 := by
    intro h0
    apply witnessU0_val_pow_three_ne_one
    exact add_right_cancel (h0.trans (CharTwo.add_self_eq_zero (x := (1 : GaloisField 2 6))).symm)
  have hprod : (u ^ 3 + 1) * (u ^ 6 + u ^ 3 + 1) = 0 := by
    have h2 : ∀ z : GaloisField 2 6, (2 : GaloisField 2 6) * z = 0 :=
      fun z ↦ by simp [CharTwo.two_eq_zero]
    have h9 : u ^ 9 + 1 = 0 := by
      rw [witnessU0_val_pow_nine, CharTwo.add_self_eq_zero]
    have h2a := h2 (u ^ 6)
    have h2b := h2 (u ^ 3)
    linear_combination h9 + h2a + h2b
  exact (mul_eq_zero.mp hprod).resolve_left hu3

/-- A primitive cube root of unity $\omega_4 = u_0^3 \in \mathbb{F}_4 \setminus \mathbb{F}_2$
inside `GaloisField 2 6`. -/
noncomputable def witnessOmega4 : subFieldFour (GaloisField 2 6) :=
  ⟨((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 3, by
    rw [mem_subFieldFour_iff, ← pow_mul, show 3 * 4 = 9 + 3 by omega, pow_add,
      witnessU0_val_pow_nine, one_mul]⟩

/-- `witnessOmega4 ≠ 0`. -/
theorem witnessOmega4_ne_zero : witnessOmega4 ≠ 0 := by
  intro h
  exact pow_ne_zero 3 witnessU0.1.ne_zero (congrArg Subtype.val h)

/-- `witnessOmega4 ≠ 1`. -/
theorem witnessOmega4_ne_one : witnessOmega4 ≠ 1 := by
  intro h
  exact witnessU0_val_pow_three_ne_one (congrArg Subtype.val h)

/-- $\mathrm{Tr}^2_1(\omega_4) = 1$. -/
theorem fourTrace_witnessOmega4 : fourTrace witnessOmega4 = 1 := by
  apply (algebraMap (ZMod 2) (GaloisField 2 6)).injective
  rw [algebraMap_fourTrace_eq_add_sq galoisField26_natCard, map_one]
  change ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 3 +
    (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 3) ^ 2 = 1
  rw [← pow_mul]
  have hcyc := witnessU0_cyclotomic
  have h2 : (2 : GaloisField 2 6) * 1 = 0 := by simp [CharTwo.two_eq_zero]
  linear_combination hcyc - h2

/-- $\mathrm{Tr}^2_1(1) = 0$ on `GaloisField 2 6`. -/
theorem fourTrace_one_galoisField26 : fourTrace (1 : subFieldFour (GaloisField 2 6)) = 0 := by
  apply (algebraMap (ZMod 2) (GaloisField 2 6)).injective
  rw [algebraMap_fourTrace_eq_add_sq galoisField26_natCard, map_zero, OneMemClass.coe_one,
    one_pow, CharTwo.add_self_eq_zero]

private noncomputable def witnessTVal : GaloisField 2 6 :=
  ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) +
    (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6))⁻¹

private lemma witnessT_cubic_and_trace :
    ∃ ht : witnessTVal ∈ subFieldM (GaloisField 2 6) 3,
      witnessTVal ^ 3 + witnessTVal + 1 = 0 ∧ subTrace 3 ⟨witnessTVal, ht⟩ = 0 := by
  let u : GaloisField 2 6 := ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)
  have hu0 : u ≠ 0 := witnessU0.1.ne_zero
  have hu8 : u ^ 8 = u⁻¹ := coe_pow_two_pow_eq_inv witnessU0.2
  have huinv8 : (u⁻¹) ^ 8 = u := by rw [inv_pow, hu8, inv_inv]
  have ht : witnessTVal ∈ subFieldM (GaloisField 2 6) 3 := by
    rw [mem_subFieldM_iff]
    change (u + u⁻¹) ^ 2 ^ 3 = u + u⁻¹
    rw [add_pow_char_pow]
    change u ^ 8 + (u⁻¹) ^ 8 = u + u⁻¹
    rw [hu8, huinv8, add_comm]
  have hcub : witnessTVal ^ 3 + witnessTVal + 1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hu0)
    rw [mul_zero]
    have h2 : ∀ z : GaloisField 2 6, (2 : GaloisField 2 6) * z = 0 :=
      fun z ↦ by simp [CharTwo.two_eq_zero]
    have hinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
    have hcyc := witnessU0_cyclotomic
    have h2a := h2 (u ^ 2)
    have h2b := h2 (u ^ 4)
    change u ^ 3 * ((u + u⁻¹) ^ 3 + (u + u⁻¹) + 1) = 0
    have hexp : u ^ 3 * ((u + u⁻¹) ^ 3 + (u + u⁻¹) + 1) =
        u ^ 6 + 3 * u ^ 4 * (u * u⁻¹) + 3 * u ^ 2 * (u * u⁻¹) ^ 2 + (u * u⁻¹) ^ 3 +
          u ^ 4 + u ^ 2 * (u * u⁻¹) + u ^ 3 := by ring
    rw [hexp, hinv]
    linear_combination hcyc + 2 * h2a + 2 * h2b
  refine ⟨ht, hcub, ?_⟩
  apply (algebraMap (ZMod 2) (GaloisField 2 6)).injective
  rw [algebraMap_subTrace_eq_sum_pow galoisField26_natCard, map_zero,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one]
  have ht4 : witnessTVal ^ 4 = witnessTVal ^ 2 + witnessTVal := by
    have hmul : witnessTVal * (witnessTVal ^ 3 + witnessTVal + 1) = 0 := by rw [hcub, mul_zero]
    have h2 : ∀ z : GaloisField 2 6, (2 : GaloisField 2 6) * z = 0 :=
      fun z ↦ by simp [CharTwo.two_eq_zero]
    have h2a := h2 (witnessTVal ^ 2)
    have h2b := h2 witnessTVal
    linear_combination hmul - h2a - h2b
  change witnessTVal + witnessTVal ^ 2 + witnessTVal ^ 4 = 0
  rw [ht4]
  have h2 : ∀ z : GaloisField 2 6, (2 : GaloisField 2 6) * z = 0 :=
    fun z ↦ by simp [CharTwo.two_eq_zero]
  have h2a := h2 witnessTVal
  have h2b := h2 (witnessTVal ^ 2)
  linear_combination h2a + h2b

private lemma witnessT_mem_subFieldM : witnessTVal ∈ subFieldM (GaloisField 2 6) 3 :=
  witnessT_cubic_and_trace.1

private lemma witnessT_cubic : witnessTVal ^ 3 + witnessTVal + 1 = 0 :=
  witnessT_cubic_and_trace.2.1

/-- The trace-zero generator $t = u_0 + u_0^{-1} \in \mathbb{F}_8$ satisfying
$t^3 + t + 1 = 0$ and $\mathrm{Tr}^3_1(t) = 0$. -/
noncomputable def witnessT : subFieldM (GaloisField 2 6) 3 :=
  ⟨witnessTVal, witnessT_mem_subFieldM⟩

/-- `witnessT ≠ 0`. -/
theorem witnessT_ne_zero : witnessT ≠ 0 := by
  intro h0
  have hval : witnessTVal = 0 := congrArg Subtype.val h0
  have hcub := witnessT_cubic
  rw [hval] at hcub
  norm_num at hcub

/-- $\mathrm{Tr}^3_1(t) = 0$ for `witnessT`. -/
theorem subTrace_witnessT : subTrace 3 witnessT = 0 :=
  witnessT_cubic_and_trace.2.2

/-- `1 + witnessT ≠ 0` in $\mathbb{F}_8$. -/
theorem one_add_witnessT_ne_zero : 1 + witnessT ≠ 0 := by
  intro h0
  have hval : 1 + witnessTVal = 0 := congrArg Subtype.val h0
  have ht1 : witnessTVal = 1 :=
    add_left_cancel (hval.trans (CharTwo.add_self_eq_zero (x := (1 : GaloisField 2 6))).symm)
  have hcub := witnessT_cubic
  rw [ht1] at hcub
  simp only [one_pow] at hcub
  have h2 : (1 : GaloisField 2 6) + 1 + 1 = 1 := by
    rw [CharTwo.add_self_eq_zero, zero_add]
  rw [h2] at hcub
  exact one_ne_zero hcub

/-- The element $a_3 = u_0 + u_0^4 \in \mathbb{F}_{64} \setminus \mathbb{F}_8$ satisfying
$\mathrm{Tr}^6_1(a_3 x^{21}) = 0$ for all $x \in \mathbb{F}_{64}$. -/
noncomputable def witnessA3 : GaloisField 2 6 :=
  ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) +
    ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 4

/-- `witnessA3 ≠ 0`. -/
theorem witnessA3_ne_zero : witnessA3 ≠ 0 := by
  intro h0
  apply witnessU0_val_pow_three_ne_one
  have hu : ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) =
      ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 4 :=
    CharTwo.add_eq_zero.mp h0
  apply mul_left_cancel₀ witnessU0.1.ne_zero
  rw [mul_one, ← pow_succ']
  exact hu.symm

/-- `witnessA3` does not lie in $\mathbb{F}_8$. -/
theorem witnessA3_not_mem_subFieldM : witnessA3 ∉ subFieldM (GaloisField 2 6) 3 := by
  let u : GaloisField 2 6 := ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)
  have hu7 : witnessA3 = u ^ 7 := by
    have hmul : u * (u ^ 6 + u ^ 3 + 1) = 0 := by rw [witnessU0_cyclotomic, mul_zero]
    have h2 : (2 : GaloisField 2 6) * u ^ 7 = 0 := by simp [CharTwo.two_eq_zero]
    change u + u ^ 4 = u ^ 7
    linear_combination hmul - h2
  intro hmem
  rw [mem_subFieldM_iff, hu7, ← pow_mul, show 7 * 2 ^ 3 = 9 * 6 + 2 by decide, pow_add,
    pow_mul, witnessU0_val_pow_nine, one_pow, one_mul] at hmem
  have hu5 : u ^ 5 = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 witnessU0.1.ne_zero)
    rw [← pow_add, mul_one, show 2 + 5 = 7 by omega]
    exact hmem.symm
  have hdvd : orderOf witnessU0 ∣ 5 := orderOf_dvd_of_pow_eq_one (by ext; simpa using hu5)
  rw [witnessU0_orderOf] at hdvd
  omega

private lemma absTrace_witnessA3_mul_pow_twentyone (x : GaloisField 2 6) :
    absTrace (witnessA3 * x ^ 21) = 0 := by
  let _ := Fintype.ofFinite (GaloisField 2 6)
  have hx4 : (x ^ 21) ^ 4 = x ^ 21 := by
    by_cases hx : x = 0
    · subst hx; simp
    · have hx63 : x ^ 63 = 1 := by
        have hc := FiniteField.pow_card_sub_one_eq_one x hx
        rwa [galoisField26_fintypeCard] at hc
      rw [← pow_mul, show 21 * 4 = 63 + 21 by omega, pow_add, hx63, one_mul]
  let u : GaloisField 2 6 := ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)
  have hprod : witnessA3 * x ^ 21 = u * x ^ 21 + (u * x ^ 21) ^ 4 := by
    change (u + u ^ 4) * x ^ 21 = u * x ^ 21 + (u * x ^ 21) ^ 4
    rw [mul_pow, hx4, add_mul]
  rw [hprod, absTrace_add, show (u * x ^ 21) ^ 4 = ((u * x ^ 21) ^ 2) ^ 2 by ring,
    absTrace_sq, absTrace_sq, CharTwo.add_self_eq_zero]

private lemma absTrace_witnessT_mul_pow_twentyone (x : GaloisField 2 6) :
    absTrace ((witnessT : GaloisField 2 6) * x ^ 21) = 0 := by
  let _ := Fintype.ofFinite (GaloisField 2 6)
  have hx4 : x ^ 21 ∈ subFieldFour (GaloisField 2 6) := by
    rw [mem_subFieldFour_iff]
    by_cases hx : x = 0
    · subst hx; simp
    · have hx63 : x ^ 63 = 1 := by
        have hc := FiniteField.pow_card_sub_one_eq_one x hx
        rwa [galoisField26_fintypeCard] at hc
      rw [← pow_mul, show 21 * 4 = 63 + 21 by omega, pow_add, hx63, one_mul]
  rw [absTrace_eq_subTrace_relTraceM galoisField26_natCard]
  have hrt : (⟨relTraceM 3 ((witnessT : GaloisField 2 6) * x ^ 21),
      relTraceM_mem_subFieldM galoisField26_natCard _⟩ : subFieldM (GaloisField 2 6) 3) =
      if fourTrace ⟨x ^ 21, hx4⟩ = 0 then 0 else witnessT := by
    apply Subtype.ext
    change relTraceM 3 ((witnessT : GaloisField 2 6) * x ^ 21) =
      ↑(if fourTrace ⟨x ^ 21, hx4⟩ = 0 then (0 : subFieldM (GaloisField 2 6) 3) else witnessT)
    have hx8 : (x ^ 21) ^ (2 ^ 3) = (x ^ 21) ^ 2 := by
      rw [show (2 ^ 3 : ℕ) = 4 * 2 by norm_num, pow_mul, mem_subFieldFour_iff.mp hx4]
    have hsum : x ^ 21 + (x ^ 21) ^ 2 =
        (algebraMap (ZMod 2) (GaloisField 2 6)) (fourTrace ⟨x ^ 21, hx4⟩) :=
      (algebraMap_fourTrace_eq_add_sq galoisField26_natCard ⟨x ^ 21, hx4⟩).symm
    rw [relTraceM_def, mul_pow, mem_subFieldM_iff.mp witnessT.2, hx8, ← mul_add, hsum]
    split_ifs with h
    · rw [h, map_zero, mul_zero]; rfl
    · have h1 : fourTrace ⟨x ^ 21, hx4⟩ = 1 := by
        generalize fourTrace ⟨x ^ 21, hx4⟩ = v at h ⊢
        fin_cases v
        · exact absurd rfl h
        · rfl
      rw [h1, map_one, mul_one]
  rw [hrt]
  split_ifs
  · exact subTrace_zero 3
  · exact subTrace_witnessT

private lemma subTrace_witnessT_powers :
    subTrace 3 (1 : subFieldM (GaloisField 2 6) 3) = 1 ∧
      subTrace 3 witnessT = 0 ∧
      subTrace 3 (witnessT ^ 2) = 0 ∧
      subTrace 3 (witnessT ^ 4) = 0 := by
  have h1 : subTrace 3 (1 : subFieldM (GaloisField 2 6) 3) = 1 :=
    subTrace_one_of_odd (by decide : Odd 3) galoisField26_natCard
  have ht : subTrace 3 witnessT = 0 := subTrace_witnessT
  have ht2 : subTrace 3 (witnessT ^ 2) = 0 := by rw [subTrace_sq, ht]
  have ht4 : subTrace 3 (witnessT ^ 4) = 0 := by
    rw [show witnessT ^ 4 = (witnessT ^ 2) ^ 2 by ring, subTrace_sq, ht2]
  exact ⟨h1, ht, ht2, ht4⟩

private lemma relTraceM_witnessU0_pow (k : ℕ) :
    relTraceM 3 (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ k) =
      match k % 9 with
      | 0 => 0
      | 1 => witnessTVal
      | 2 => witnessTVal ^ 2
      | 3 => 1
      | 4 => witnessTVal ^ 4
      | 5 => witnessTVal ^ 4
      | 6 => 1
      | 7 => witnessTVal ^ 2
      | _ => witnessTVal := by
  let u : GaloisField 2 6 := ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)
  have hu9 : u ^ 9 = 1 := witnessU0_val_pow_nine
  have hmod_pow : u ^ k = u ^ (k % 9) := by
    conv_lhs => rw [← Nat.div_add_mod k 9]
    rw [pow_add, pow_mul, hu9, one_pow, one_mul]
  have huinv : u⁻¹ = u ^ 8 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', hu9]
  have hu36 : u ^ 3 + u ^ 6 = 1 := by
    have hsub := congrArg (· + 1) witnessU0_cyclotomic
    change (u ^ 6 + u ^ 3 + 1) + 1 = 0 + 1 at hsub
    rw [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero, add_comm] at hsub
    exact hsub
  have hsq2 : (u + u⁻¹) ^ 2 = u ^ 2 + u ^ 7 := by
    rw [add_pow_char, huinv, ← pow_mul, show 8 * 2 = 9 + 7 by omega, pow_add, hu9, one_mul]
  have hsq4 : (u + u⁻¹) ^ 4 = u ^ 4 + u ^ 5 := by
    calc (u + u⁻¹) ^ 4 = ((u + u⁻¹) ^ 2) ^ 2 := by ring
      _ = (u ^ 2 + u ^ 7) ^ 2 := by rw [hsq2]
      _ = (u ^ 2) ^ 2 + (u ^ 7) ^ 2 := by rw [add_pow_char]
      _ = u ^ 4 + u ^ 5 := by
          rw [← pow_mul, ← pow_mul, show 7 * 2 = 9 + 5 by omega, pow_add, hu9, one_mul]
  change relTraceM 3 (u ^ k) = _
  rw [hmod_pow, relTraceM_def]
  have hlt : k % 9 < 9 := Nat.mod_lt k (by decide)
  generalize k % 9 = j at hlt
  interval_cases j
  · simp [CharTwo.add_self_eq_zero]
  · simp only [pow_one, show (2 ^ 3 : ℕ) = 8 by norm_num, ← huinv]
    rfl
  · rw [← pow_mul, show 2 * 2 ^ 3 = 9 + 7 by omega, pow_add, hu9, one_mul]
    exact hsq2.symm
  · rw [← pow_mul, show 3 * 2 ^ 3 = 9 * 2 + 6 by omega, pow_add, pow_mul, hu9, one_pow, one_mul]
    exact hu36
  · rw [← pow_mul, show 4 * 2 ^ 3 = 9 * 3 + 5 by omega, pow_add, pow_mul, hu9, one_pow, one_mul]
    exact hsq4.symm
  · rw [← pow_mul, show 5 * 2 ^ 3 = 9 * 4 + 4 by omega, pow_add, pow_mul, hu9, one_pow, one_mul,
      add_comm]
    exact hsq4.symm
  · rw [← pow_mul, show 6 * 2 ^ 3 = 9 * 5 + 3 by omega, pow_add, pow_mul, hu9, one_pow, one_mul,
      add_comm]
    exact hu36
  · rw [← pow_mul, show 7 * 2 ^ 3 = 9 * 6 + 2 by omega, pow_add, pow_mul, hu9, one_pow, one_mul,
      add_comm]
    exact hsq2.symm
  · rw [← pow_mul, show 8 * 2 ^ 3 = 9 * 7 + 1 by omega, pow_add, pow_mul, hu9, one_pow, one_mul,
      pow_one, ← huinv, add_comm]
    rfl

private lemma absTrace_subFieldM_mul_witnessU0_pow (c : subFieldM (GaloisField 2 6) 3) (k : ℕ) :
    absTrace ((c : GaloisField 2 6) * ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ k) =
      subTrace 3 (c * ⟨relTraceM 3 (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ k),
        relTraceM_mem_subFieldM galoisField26_natCard _⟩) := by
  rw [absTrace_eq_subTrace_relTraceM galoisField26_natCard]
  congr 1
  ext
  change relTraceM 3 ((c : GaloisField 2 6) * _) = (c : GaloisField 2 6) * relTraceM 3 _
  rw [relTraceM_def, relTraceM_def, mul_pow, mem_subFieldM_iff.mp c.2, mul_add]

private lemma subTrace_witnessU0_pow_eq (c : subFieldM (GaloisField 2 6) 3) (k : ℕ) :
    absTrace ((c : GaloisField 2 6) * ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ k) =
      subTrace 3 (c * match k % 9 with
        | 0 => (0 : subFieldM (GaloisField 2 6) 3)
        | 1 => witnessT
        | 2 => witnessT ^ 2
        | 3 => 1
        | 4 => witnessT ^ 4
        | 5 => witnessT ^ 4
        | 6 => 1
        | 7 => witnessT ^ 2
        | _ => witnessT) := by
  rw [absTrace_subFieldM_mul_witnessU0_pow]
  congr 2
  ext
  have hrt := relTraceM_witnessU0_pow k
  change relTraceM 3 (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ k) = _
  rw [hrt]
  have hlt : k % 9 < 9 := Nat.mod_lt k (by decide)
  generalize k % 9 = j at hlt
  interval_cases j <;> rfl

private lemma witnessT_pow_three : witnessT ^ 3 = witnessT + 1 := by
  apply Subtype.ext
  have hc := witnessT_cubic
  change witnessTVal ^ 3 = witnessTVal + 1
  have h2 : (2 : GaloisField 2 6) * (witnessTVal + 1) = 0 := by simp [CharTwo.two_eq_zero]
  linear_combination hc - h2

private lemma witnessT_pow_five : witnessT ^ 5 = witnessT ^ 2 + witnessT + 1 := by
  rw [show witnessT ^ 5 = witnessT ^ 2 * witnessT ^ 3 by ring, witnessT_pow_three, mul_add,
    mul_one, show witnessT ^ 2 * witnessT = witnessT ^ 3 by ring, witnessT_pow_three]
  ring

private lemma absTrace_u0_mul_pow (i : ℕ) (hi : i < 9) :
    absTrace (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) *
      ((((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i) ^ 7)) =
      if i = 2 ∨ i = 8 then 1 else 0 := by
  rw [← pow_mul, ← pow_succ', show i * 7 + 1 = 1 + 7 * i by omega, ← one_mul (_ ^ (1 + 7 * i))]
  change absTrace (((1 : subFieldM (GaloisField 2 6) 3) : GaloisField 2 6) * _) = _
  rw [subTrace_witnessU0_pow_eq]
  rcases subTrace_witnessT_powers with ⟨h1, ht, ht2, ht4⟩
  interval_cases i <;> simp [h1, ht, ht2, ht4]

private lemma absTrace_t2_u0_mul_pow (i : ℕ) (hi : i < 9) :
    absTrace (((witnessT ^ 2 : subFieldM (GaloisField 2 6) 3) : GaloisField 2 6) *
      ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) *
      ((((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i) ^ 7)) =
      if i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 7 then 1 else 0 := by
  rw [mul_assoc, ← pow_mul, ← pow_succ', show i * 7 + 1 = 1 + 7 * i by omega,
    subTrace_witnessU0_pow_eq]
  rcases subTrace_witnessT_powers with ⟨h1, ht, ht2, ht4⟩
  have htr_t2t : subTrace 3 (witnessT ^ 2 * witnessT) = 1 := by
    rw [show witnessT ^ 2 * witnessT = witnessT ^ 3 by ring, witnessT_pow_three, subTrace_add, ht,
      h1, zero_add]
  have htr_t2t2 : subTrace 3 (witnessT ^ 2 * witnessT ^ 2) = 0 := by
    rw [show witnessT ^ 2 * witnessT ^ 2 = witnessT ^ 4 by ring, ht4]
  have htr_t2t4 : subTrace 3 (witnessT ^ 2 * witnessT ^ 4) = 1 := by
    rw [show witnessT ^ 2 * witnessT ^ 4 = (witnessT ^ 3) ^ 2 by ring, subTrace_sq,
      witnessT_pow_three, subTrace_add, ht, h1, zero_add]
  interval_cases i <;> simp [ht2, htr_t2t, htr_t2t2, htr_t2t4]

private lemma absTrace_one_add_t_mul_pow (i : ℕ) (hi : i < 9) :
    absTrace (((1 + witnessT : subFieldM (GaloisField 2 6) 3) : GaloisField 2 6) *
      ((((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i) ^ 7)) =
      if i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7 ∨ i = 8 then 1 else 0 := by
  rw [← pow_mul, subTrace_witnessU0_pow_eq]
  rcases subTrace_witnessT_powers with ⟨h1, ht, ht2, ht4⟩
  have h_1 : subTrace 3 (1 + witnessT) = 1 := by rw [subTrace_add, h1, ht, add_zero]
  have h_t : subTrace 3 ((1 + witnessT) * witnessT) = 0 := by
    rw [add_mul, one_mul, ← sq, subTrace_add, ht, ht2, add_zero]
  have h_t2 : subTrace 3 ((1 + witnessT) * witnessT ^ 2) = 1 := by
    rw [add_mul, one_mul, show witnessT * witnessT ^ 2 = witnessT ^ 3 by ring,
      witnessT_pow_three, subTrace_add, ht2, subTrace_add, ht, h1, zero_add, zero_add]
  have h_t4 : subTrace 3 ((1 + witnessT) * witnessT ^ 4) = 1 := by
    rw [add_mul, one_mul, show witnessT * witnessT ^ 4 = witnessT ^ 5 by ring, witnessT_pow_five,
      subTrace_add, ht4, subTrace_add, subTrace_add, ht2, ht, h1, zero_add, zero_add, zero_add]
  interval_cases i <;> simp [h_1, h_t, h_t2, h_t4]

private lemma absTrace_one_add_t_omega4_mul_pow (i : ℕ) (hi : i < 9) :
    absTrace ((1 + (witnessT : GaloisField 2 6) * (witnessOmega4 : GaloisField 2 6)) *
      ((((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i) ^ 7)) =
      if 3 ≤ i then 1 else 0 := by
  let u : GaloisField 2 6 := ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)
  have homega : (witnessOmega4 : GaloisField 2 6) = u ^ 3 := rfl
  rw [homega, add_mul, one_mul, absTrace_add, mul_assoc, ← pow_mul, ← pow_add, mul_comm i 7]
  have hleft : absTrace (u ^ (7 * i)) =
      subTrace 3 ((1 : subFieldM (GaloisField 2 6) 3) * match (7 * i) % 9 with
        | 0 => (0 : subFieldM (GaloisField 2 6) 3)
        | 1 => witnessT
        | 2 => witnessT ^ 2
        | 3 => 1
        | 4 => witnessT ^ 4
        | 5 => witnessT ^ 4
        | 6 => 1
        | 7 => witnessT ^ 2
        | _ => witnessT) := by
    have heq := subTrace_witnessU0_pow_eq 1 (7 * i)
    simpa only [OneMemClass.coe_one, one_mul] using heq
  have hright : absTrace ((witnessT : GaloisField 2 6) * u ^ (3 + 7 * i)) =
      subTrace 3 (witnessT * match (3 + 7 * i) % 9 with
        | 0 => (0 : subFieldM (GaloisField 2 6) 3)
        | 1 => witnessT
        | 2 => witnessT ^ 2
        | 3 => 1
        | 4 => witnessT ^ 4
        | 5 => witnessT ^ 4
        | 6 => 1
        | 7 => witnessT ^ 2
        | _ => witnessT) := subTrace_witnessU0_pow_eq witnessT (3 + 7 * i)
  rw [hleft, hright]
  rcases subTrace_witnessT_powers with ⟨h1, ht, ht2, ht4⟩
  have h_tt : subTrace 3 (witnessT * witnessT) = 0 := by rw [← sq, ht2]
  have h_tt2 : subTrace 3 (witnessT * witnessT ^ 2) = 1 := by
    rw [show witnessT * witnessT ^ 2 = witnessT ^ 3 by ring, witnessT_pow_three, subTrace_add, ht,
      h1, zero_add]
  have h_tt4 : subTrace 3 (witnessT * witnessT ^ 4) = 1 := by
    rw [show witnessT * witnessT ^ 4 = witnessT ^ 5 by ring, witnessT_pow_five, subTrace_add,
      subTrace_add, ht2, ht, h1, zero_add, zero_add]
  interval_cases i <;> simp [h1, ht, ht2, ht4, h_tt, h_tt2, h_tt4]

private lemma fourTrace_witnessU0_pow_twentyone (i : ℕ) (hi : i < 9) :
    fourTrace ⟨(((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i) ^
        ((2 ^ (2 * 3) - 1) / 3),
      pow_two_pow_sub_one_div_three_mem_subFieldFour (by decide : 0 < 3) galoisField26_natCard
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)⟩ =
      if i % 3 = 0 then 0 else 1 := by
  let u : GaloisField 2 6 := ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)
  have hu9 : u ^ 9 = 1 := witnessU0_val_pow_nine
  have hcyc : u ^ 6 + u ^ 3 + 1 = 0 := witnessU0_cyclotomic
  have h2 : (2 : GaloisField 2 6) * 1 = 0 := by simp [CharTwo.two_eq_zero]
  apply (algebraMap (ZMod 2) (GaloisField 2 6)).injective
  rw [algebraMap_fourTrace_eq_add_sq galoisField26_natCard]
  have hexp : (u ^ i) ^ ((2 ^ (2 * 3) - 1) / 3) = u ^ (21 * i) := by
    rw [← pow_mul, show i * ((2 ^ (2 * 3) - 1) / 3) = 21 * i by omega]
  change (u ^ i) ^ ((2 ^ (2 * 3) - 1) / 3) + ((u ^ i) ^ ((2 ^ (2 * 3) - 1) / 3)) ^ 2 =
    (algebraMap (ZMod 2) (GaloisField 2 6)) (if i % 3 = 0 then 0 else 1)
  rw [hexp]
  have h21 : ∀ k : ℕ, u ^ (21 * k) + (u ^ (21 * k)) ^ 2 =
      u ^ ((21 * k) % 9) + u ^ ((42 * k) % 9) := by
    intro k
    rw [← pow_mul, show 21 * k * 2 = 42 * k by omega]
    conv_lhs =>
      rw [← Nat.div_add_mod (21 * k) 9, ← Nat.div_add_mod (42 * k) 9,
        pow_add, pow_add, pow_mul, pow_mul, hu9, one_pow, one_pow, one_mul, one_mul]
  rw [h21]
  interval_cases i
  · simp [CharTwo.add_self_eq_zero]
  · simp only [Nat.reduceMod, one_ne_zero, ↓reduceIte, map_one]
    linear_combination hcyc - h2
  · simp only [Nat.reduceMod, OfNat.ofNat_ne_zero, ↓reduceIte, map_one]
    linear_combination hcyc - h2
  · simp [CharTwo.add_self_eq_zero]
  · simp only [Nat.reduceMod, one_ne_zero, ↓reduceIte, map_one]
    linear_combination hcyc - h2
  · simp only [Nat.reduceMod, OfNat.ofNat_ne_zero, ↓reduceIte, map_one]
    linear_combination hcyc - h2
  · simp [CharTwo.add_self_eq_zero]
  · simp only [Nat.reduceMod, one_ne_zero, ↓reduceIte, map_one]
    linear_combination hcyc - h2
  · simp only [Nat.reduceMod, OfNat.ofNat_ne_zero, ↓reduceIte, map_one]
    linear_combination hcyc - h2

private noncomputable def finNineEquivUnitSubgroup :
    Fin 9 ≃ unitSubgroup (GaloisField 2 6) 3 :=
  let _ := Fintype.ofFinite (unitSubgroup (GaloisField 2 6) 3)
  Equiv.ofBijective
    (fun i : Fin 9 ↦ witnessU0 ^ i.1)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h ↦ by
        ext
        have hlt1 : i.1 < orderOf witnessU0 := by rw [witnessU0_orderOf]; exact i.2
        have hlt2 : j.1 < orderOf witnessU0 := by rw [witnessU0_orderOf]; exact j.2
        exact pow_injOn_Iio_orderOf hlt1 hlt2 h,
       by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
          card_unitSubgroup galoisField26_natCard]
        norm_num⟩)

/-- Expansion of `hyperBentSum 3 f` over `GaloisField 2 6` as $\sum_{i = 0}^8 \chi(f(u_0^i))$. -/
lemma hyperBentSum_galoisField26_eq_sum_range (f : GaloisField 2 6 → ZMod 2) :
    let _ := Fintype.ofFinite (GaloisField 2 6)
    hyperBentSum 3 f =
      ∑ i ∈ Finset.range 9,
        signChar (f (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) := by
  intro _
  let _ := Fintype.ofFinite (unitSubgroup (GaloisField 2 6) 3)
  have hval : ∀ i : Fin 9,
      (((finNineEquivUnitSubgroup i : unitSubgroup (GaloisField 2 6) 3) :
        (GaloisField 2 6)ˣ) : GaloisField 2 6) =
        ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i.1 :=
    fun i ↦ by simp [finNineEquivUnitSubgroup]
  rw [hyperBentSum_def, ← finNineEquivUnitSubgroup.sum_comp]
  simp_rw [hval]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦
    signChar (f (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)))]

/-- Hyper-bentness criterion for `multiTraceFun` on `GaloisField 2 6` via the $9$-term sum. -/
lemma isHyperBent_multiTraceFun_witness {R : Finset ℕ} (h0R : 0 ∉ R)
    {a : ℕ → GaloisField 2 6}
    (hsum : (∑ i ∈ Finset.range 9,
      signChar (multiTraceFun 3 R a
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i))) = 1) :
    let _ := Fintype.ofFinite (GaloisField 2 6)
    IsHyperBent 3 (multiTraceFun 3 R a) := by
  intro _
  refine isHyperBent_of_hyperBentSum_eq_one (by decide) galoisField26_fintypeCard
    (multiTraceFun_zero (by decide) h0R a) (multiTraceFun_mul_subFieldM galoisField26_natCard R a)
    ?_
  rw [hyperBentSum_galoisField26_eq_sum_range, hsum]

/-- Hyper-bentness criterion for `multiTraceFourFun` on `GaloisField 2 6` via the $9$-term sum. -/
lemma isHyperBent_multiTraceFourFun_witness {R : Finset ℕ} (h0R : 0 ∉ R)
    {a : ℕ → GaloisField 2 6} {b : subFieldFour (GaloisField 2 6)}
    (hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3))
    (hsum : (∑ i ∈ Finset.range 9,
      signChar (multiTraceFourFun (by decide : 0 < 3) hcard R a b
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i))) = 1) :
    let _ := Fintype.ofFinite (GaloisField 2 6)
    IsHyperBent 3 (multiTraceFourFun (by decide : 0 < 3) hcard R a b) := by
  intro _
  refine isHyperBent_of_hyperBentSum_eq_one (by decide) galoisField26_fintypeCard
    (multiTraceFourFun_zero (by decide) hcard h0R a b)
    (multiTraceFourFun_mul_subFieldM (by decide : Odd 3) hcard R a b) ?_
  rw [hyperBentSum_galoisField26_eq_sum_range, hsum]

/-- `{1, 3}` is a complete set of nonzero $2$-cyclotomic coset representatives modulo $9$:
every $1 \le k \le 8$ is congruent modulo $9$ to $r \cdot 2^j$ for a unique $r \in \{1, 3\}$. -/
theorem one_three_cyclotomic_reps :
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ 3 →
      ∃ r ∈ ({1, 3} : Finset ℕ), ∃ j : ℕ, k % (2 ^ 3 + 1) = (r * 2 ^ j) % (2 ^ 3 + 1)) ∧
    (∀ j₁ j₂ : ℕ, (1 * 2 ^ j₁) % (2 ^ 3 + 1) ≠ (3 * 2 ^ j₂) % (2 ^ 3 + 1)) := by
  refine ⟨fun k hk1 hk8 ↦ ?_, fun j₁ j₂ heq ↦ ?_⟩
  · interval_cases k
    · exact ⟨1, by decide, 0, by decide⟩
    · exact ⟨1, by decide, 1, by decide⟩
    · exact ⟨3, by decide, 0, by decide⟩
    · exact ⟨1, by decide, 2, by decide⟩
    · exact ⟨1, by decide, 5, by decide⟩
    · exact ⟨3, by decide, 1, by decide⟩
    · exact ⟨1, by decide, 4, by decide⟩
    · exact ⟨1, by decide, 3, by decide⟩
  · have h3 : ((1 * 2 ^ j₁) % 9) % 3 = ((3 * 2 ^ j₂) % 9) % 3 := by
      have heq' : (1 * 2 ^ j₁) % 9 = (3 * 2 ^ j₂) % 9 := heq
      rw [heq']
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9),
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), one_mul, Nat.mul_mod_right] at h3
    have hdvd : 3 ∣ 2 ^ j₁ := Nat.dvd_of_mod_eq_zero h3
    have hcop : Nat.Coprime 3 (2 ^ j₁) := (by decide : Nat.Coprime 3 2).pow_right j₁
    have h31 : 3 ∣ 1 := Nat.dvd_gcd dvd_rfl hdvd |>.trans (by rw [hcop.gcd_eq_one])
    omega

/-- Two-term extension-field witness coefficients $a_1 = u_0$, $a_3 = u_0 + u_0^4$
on $R = \{1, 3\}$. -/
noncomputable def witnessPair (r : ℕ) : GaloisField 2 6 :=
  if r = 1 then ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)
  else if r = 3 then witnessA3
  else 0

/-- Two-term subfield witness coefficients $a_1 = 1 + t$, $a_3 = t$ on $R = \{1, 3\}$. -/
noncomputable def witnessRem32Pair (r : ℕ) : GaloisField 2 6 :=
  if r = 1 then 1 + (witnessT : GaloisField 2 6)
  else if r = 3 then (witnessT : GaloisField 2 6)
  else 0

/-- Two-term Case-1 witness coefficients $a_1 = t^2 u_0$, $a_3 = u_0 + u_0^4$ on $R = \{1, 3\}$. -/
noncomputable def witnessCase1Pair (r : ℕ) : GaloisField 2 6 :=
  if r = 1 then (witnessT : GaloisField 2 6) ^ 2 *
    ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)
  else if r = 3 then witnessA3
  else 0

/-- Both coefficients of `witnessPair` are nonzero and outside $\mathbb{F}_8$. -/
theorem witnessPair_spec :
    (∀ r ∈ ({1, 3} : Finset ℕ), witnessPair r ≠ 0) ∧
    (∀ r ∈ ({1, 3} : Finset ℕ), witnessPair r ∉ subFieldM (GaloisField 2 6) 3) := by
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩ <;>
    rcases Finset.mem_insert.mp hr with rfl | hr3
  · simp only [witnessPair, ↓reduceIte]; exact witnessU0.1.ne_zero
  · rw [Finset.mem_singleton.mp hr3]
    simp only [witnessPair, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact witnessA3_ne_zero
  · simp only [witnessPair, ↓reduceIte]; exact witnessU0_val_not_mem_subFieldM
  · rw [Finset.mem_singleton.mp hr3]
    simp only [witnessPair, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact witnessA3_not_mem_subFieldM

/-- Both coefficients of `witnessRem32Pair` are nonzero and lie in $\mathbb{F}_8$. -/
theorem witnessRem32Pair_spec :
    (∀ r ∈ ({1, 3} : Finset ℕ), witnessRem32Pair r ≠ 0) ∧
    (∀ r ∈ ({1, 3} : Finset ℕ), witnessRem32Pair r ∈ subFieldM (GaloisField 2 6) 3) := by
  have h1t_ne : (1 + (witnessT : GaloisField 2 6)) ≠ 0 :=
    Subtype.coe_ne_coe.mpr one_add_witnessT_ne_zero
  have h1t_mem : (1 + (witnessT : GaloisField 2 6)) ∈ subFieldM (GaloisField 2 6) 3 :=
    add_mem (one_mem _) witnessT_mem_subFieldM
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩ <;>
    rcases Finset.mem_insert.mp hr with rfl | hr3
  · simp only [witnessRem32Pair, ↓reduceIte]; exact h1t_ne
  · rw [Finset.mem_singleton.mp hr3]
    simp only [witnessRem32Pair, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact Subtype.coe_ne_coe.mpr witnessT_ne_zero
  · simp only [witnessRem32Pair, ↓reduceIte]; exact h1t_mem
  · rw [Finset.mem_singleton.mp hr3]
    simp only [witnessRem32Pair, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact witnessT_mem_subFieldM

private lemma t2u0_ne_zero :
    (witnessT : GaloisField 2 6) ^ 2 * ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 (Subtype.coe_ne_coe.mpr witnessT_ne_zero)) witnessU0.1.ne_zero

private lemma t2u0_not_mem_subFieldM :
    (witnessT : GaloisField 2 6) ^ 2 * ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ∉
      subFieldM (GaloisField 2 6) 3 := by
  intro hmem
  apply witnessU0_val_not_mem_subFieldM
  have ht2inv : ((witnessT : GaloisField 2 6) ^ 2)⁻¹ ∈ subFieldM (GaloisField 2 6) 3 :=
    inv_mem (pow_mem witnessT_mem_subFieldM 2)
  have ht2ne : (witnessT : GaloisField 2 6) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Subtype.coe_ne_coe.mpr witnessT_ne_zero)
  have hu : ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) =
      ((witnessT : GaloisField 2 6) ^ 2)⁻¹ * ((witnessT : GaloisField 2 6) ^ 2 *
        ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)) := by
    rw [← mul_assoc, inv_mul_cancel₀ ht2ne, one_mul]
  rw [hu]
  exact mul_mem ht2inv hmem

/-- Both coefficients of `witnessCase1Pair` are nonzero and outside $\mathbb{F}_8$. -/
theorem witnessCase1Pair_spec :
    (∀ r ∈ ({1, 3} : Finset ℕ), witnessCase1Pair r ≠ 0) ∧
    (∀ r ∈ ({1, 3} : Finset ℕ), witnessCase1Pair r ∉ subFieldM (GaloisField 2 6) 3) := by
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩ <;>
    rcases Finset.mem_insert.mp hr with rfl | hr3
  · simp only [witnessCase1Pair, ↓reduceIte]; exact t2u0_ne_zero
  · rw [Finset.mem_singleton.mp hr3]
    simp only [witnessCase1Pair, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact witnessA3_ne_zero
  · simp only [witnessCase1Pair, ↓reduceIte]; exact t2u0_not_mem_subFieldM
  · rw [Finset.mem_singleton.mp hr3]
    simp only [witnessCase1Pair, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact witnessA3_not_mem_subFieldM

private lemma multiTraceFun_witnessPair_eq (x : GaloisField 2 6) :
    multiTraceFun 3 {1, 3} witnessPair x =
      multiTraceFun 3 {1} (fun _ ↦ ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)) x := by
  rw [multiTraceFun_def, multiTraceFun_def, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3),
    Finset.sum_singleton]
  simp only [witnessPair, ↓reduceIte, one_mul, show (3 : ℕ) ≠ 1 by decide,
    show 2 ^ 3 - 1 = 7 by norm_num, show 3 * 7 = 21 by norm_num,
    absTrace_witnessA3_mul_pow_twentyone, add_zero]

private lemma multiTraceFun_witnessRem32Pair_eq (x : GaloisField 2 6) :
    multiTraceFun 3 {1, 3} witnessRem32Pair x =
      multiTraceFun 3 {1} (fun _ ↦ 1 + (witnessT : GaloisField 2 6)) x := by
  rw [multiTraceFun_def, multiTraceFun_def, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3),
    Finset.sum_singleton]
  simp only [witnessRem32Pair, ↓reduceIte, one_mul, show (3 : ℕ) ≠ 1 by decide,
    show 2 ^ 3 - 1 = 7 by norm_num, show 3 * 7 = 21 by norm_num,
    absTrace_witnessT_mul_pow_twentyone, add_zero]

private lemma multiTraceFun_witnessCase1Pair_eq (x : GaloisField 2 6) :
    multiTraceFun 3 {1, 3} witnessCase1Pair x =
      multiTraceFun 3 {1} (fun _ ↦ (witnessT : GaloisField 2 6) ^ 2 *
        ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)) x := by
  rw [multiTraceFun_def, multiTraceFun_def, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3),
    Finset.sum_singleton]
  simp only [witnessCase1Pair, ↓reduceIte, one_mul, show (3 : ℕ) ≠ 1 by decide,
    show 2 ^ 3 - 1 = 7 by norm_num, show 3 * 7 = 21 by norm_num,
    absTrace_witnessA3_mul_pow_twentyone, add_zero]

/-- Character sum of $f_{u_0}$ over $U_9$ equals $5$. -/
theorem sum_range_multiTraceFun_u0 :
    ∑ i ∈ Finset.range 9,
      signChar (multiTraceFun 3 {1} (fun _ ↦ ((witnessU0 : (GaloisField 2 6)ˣ) :
        GaloisField 2 6)) (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) = 5 := by
  have hcongr : ∀ i ∈ Finset.range 9,
      signChar (multiTraceFun 3 {1} (fun _ ↦ ((witnessU0 : (GaloisField 2 6)ˣ) :
        GaloisField 2 6)) (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) =
      if i = 2 ∨ i = 8 then (-1 : ℤ) else 1 := by
    intro i hi
    rw [multiTraceFun_def, Finset.sum_singleton, one_mul, show 2 ^ 3 - 1 = 7 by norm_num,
      absTrace_u0_mul_pow i (Finset.mem_range.mp hi)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hcongr]
  decide

/-- Character sum of $f^{(1)}_{u_0, 1}$ over $U_9$ equals $1$ (hyper-bent). -/
theorem sum_range_multiTraceFourFun_u0 (hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3)) :
    ∑ i ∈ Finset.range 9,
      signChar (multiTraceFourFun (by decide : 0 < 3) hcard {1}
        (fun _ ↦ ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)) 1
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) = 1 := by
  have hcongr : ∀ i ∈ Finset.range 9,
      signChar (multiTraceFourFun (by decide : 0 < 3) hcard {1}
        (fun _ ↦ ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)) 1
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) =
      if (i = 2 ∨ i = 8) ↔ (i % 3 ≠ 0) then (1 : ℤ) else -1 := by
    intro i hi
    have hi9 := Finset.mem_range.mp hi
    rw [multiTraceFourFun_def, multiTraceFun_def, Finset.sum_singleton, one_mul, one_mul,
      show 2 ^ 3 - 1 = 7 by norm_num, absTrace_u0_mul_pow i hi9,
      fourTrace_witnessU0_pow_twentyone i hi9]
    split_ifs <;> simp_all [CharTwo.add_self_eq_zero]
  rw [Finset.sum_congr rfl hcongr]
  decide

/-- Character sum of $f_{\text{witnessPair}}$ over $U_9$ equals $5$. -/
theorem sum_range_multiTraceFun_witnessPair :
    ∑ i ∈ Finset.range 9,
      signChar (multiTraceFun 3 {1, 3} witnessPair
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) = 5 := by
  simp_rw [multiTraceFun_witnessPair_eq]
  exact sum_range_multiTraceFun_u0

/-- Character sum of $f^{(r)}_{\text{witnessPair}, 1}$ over $U_9$ equals $1$ (hyper-bent). -/
theorem sum_range_multiTraceFourFun_witnessPair
    (hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3)) :
    ∑ i ∈ Finset.range 9,
      signChar (multiTraceFourFun (by decide : 0 < 3) hcard {1, 3}
        witnessPair 1 (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) = 1 := by
  rw [Finset.sum_congr rfl fun i _ ↦ by
    rw [multiTraceFourFun_def, multiTraceFun_witnessPair_eq,
      ← multiTraceFourFun_def (by decide : 0 < 3) hcard]]
  exact sum_range_multiTraceFourFun_u0 hcard

private lemma sum_range_multiTraceFun_t2u0 :
    ∑ i ∈ Finset.range 9,
      signChar (multiTraceFun 3 {1}
        (fun _ ↦ (witnessT : GaloisField 2 6) ^ 2 *
          ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6))
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) = 1 := by
  have hcongr : ∀ i ∈ Finset.range 9,
      signChar (multiTraceFun 3 {1}
        (fun _ ↦ (witnessT : GaloisField 2 6) ^ 2 *
          ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6))
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) =
      if i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 7 then (-1 : ℤ) else 1 := by
    intro i hi
    rw [multiTraceFun_def, Finset.sum_singleton, one_mul, show 2 ^ 3 - 1 = 7 by norm_num]
    change signChar (absTrace (((witnessT ^ 2 : subFieldM (GaloisField 2 6) 3) :
      GaloisField 2 6) * _ * _)) = _
    rw [absTrace_t2_u0_mul_pow i (Finset.mem_range.mp hi)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hcongr]
  decide

/-- Character sum of $f_{\text{witnessCase1Pair}}$ over $U_9$ equals $1$ (hyper-bent). -/
theorem sum_range_multiTraceFun_witnessCase1Pair :
    ∑ i ∈ Finset.range 9,
      signChar (multiTraceFun 3 {1, 3} witnessCase1Pair
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) = 1 := by
  simp_rw [multiTraceFun_witnessCase1Pair_eq]
  exact sum_range_multiTraceFun_t2u0

private lemma sum_range_multiTraceFun_one_add_t :
    ∑ i ∈ Finset.range 9,
      signChar (multiTraceFun 3 {1} (fun _ ↦ 1 + (witnessT : GaloisField 2 6))
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) = -3 := by
  have hcongr : ∀ i ∈ Finset.range 9,
      signChar (multiTraceFun 3 {1} (fun _ ↦ 1 + (witnessT : GaloisField 2 6))
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) =
      if i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7 ∨ i = 8 then (-1 : ℤ) else 1 := by
    intro i hi
    rw [multiTraceFun_def, Finset.sum_singleton, one_mul, show 2 ^ 3 - 1 = 7 by norm_num]
    change signChar (absTrace (((1 + witnessT : subFieldM (GaloisField 2 6) 3) :
      GaloisField 2 6) * _)) = _
    rw [absTrace_one_add_t_mul_pow i (Finset.mem_range.mp hi)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hcongr]
  decide

private lemma sum_range_multiTraceFourFun_one_add_t
    (hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3)) :
    ∑ i ∈ Finset.range 9,
      signChar (multiTraceFourFun (by decide : 0 < 3) hcard {1}
        (fun _ ↦ 1 + (witnessT : GaloisField 2 6)) 1
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) = 1 := by
  have hcongr : ∀ i ∈ Finset.range 9,
      signChar (multiTraceFourFun (by decide : 0 < 3) hcard {1}
        (fun _ ↦ 1 + (witnessT : GaloisField 2 6)) 1
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) =
      if (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7 ∨ i = 8) ↔ (i % 3 ≠ 0)
      then (1 : ℤ) else -1 := by
    intro i hi
    have hi9 := Finset.mem_range.mp hi
    rw [multiTraceFourFun_def, multiTraceFun_def, Finset.sum_singleton, one_mul, one_mul,
      show 2 ^ 3 - 1 = 7 by norm_num]
    have htr := absTrace_one_add_t_mul_pow i hi9
    change absTrace ((1 + (witnessT : GaloisField 2 6)) * _) = _ at htr
    rw [htr, fourTrace_witnessU0_pow_twentyone i hi9]
    split_ifs <;> simp_all [CharTwo.add_self_eq_zero]
  rw [Finset.sum_congr rfl hcongr]
  decide

/-- Character sum of $f^{(r)}_{\text{witnessRem32Pair}, 1}$ over $U_9$ equals $1$ (hyper-bent). -/
theorem sum_range_multiTraceFourFun_witnessRem32Pair
    (hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3)) :
    ∑ i ∈ Finset.range 9,
      signChar (multiTraceFourFun (by decide : 0 < 3) hcard {1, 3}
        witnessRem32Pair 1 (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) = 1 := by
  rw [Finset.sum_congr rfl fun i _ ↦ by
    rw [multiTraceFourFun_def, multiTraceFun_witnessRem32Pair_eq,
      ← multiTraceFourFun_def (by decide : 0 < 3) hcard]]
  exact sum_range_multiTraceFourFun_one_add_t hcard

private lemma sum_range_multiTraceFun_one_add_t_omega4 :
    ∑ i ∈ Finset.range 9,
      signChar (multiTraceFun 3 {1}
        (fun _ ↦ 1 + (witnessT : GaloisField 2 6) * (witnessOmega4 : GaloisField 2 6))
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) = -3 := by
  have hcongr : ∀ i ∈ Finset.range 9,
      signChar (multiTraceFun 3 {1}
        (fun _ ↦ 1 + (witnessT : GaloisField 2 6) * (witnessOmega4 : GaloisField 2 6))
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) =
      if 3 ≤ i then (-1 : ℤ) else 1 := by
    intro i hi
    rw [multiTraceFun_def, Finset.sum_singleton, one_mul, show 2 ^ 3 - 1 = 7 by norm_num,
      absTrace_one_add_t_omega4_mul_pow i (Finset.mem_range.mp hi)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hcongr]
  decide

/-- Character sum of $f_{1, 1, t}$ over $U_9$ equals $1$ (hyper-bent). -/
theorem sum_range_multiTraceFourFun_one_add_t_omega4
    (hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3)) :
    ∑ i ∈ Finset.range 9,
      signChar (multiTraceFourFun (by decide : 0 < 3) hcard {1}
        (fun _ ↦ 1 + (witnessT : GaloisField 2 6) * (witnessOmega4 : GaloisField 2 6)) 1
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) = 1 := by
  have hcongr : ∀ i ∈ Finset.range 9,
      signChar (multiTraceFourFun (by decide : 0 < 3) hcard {1}
        (fun _ ↦ 1 + (witnessT : GaloisField 2 6) * (witnessOmega4 : GaloisField 2 6)) 1
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i)) =
      if (3 ≤ i) ↔ (i % 3 ≠ 0) then (1 : ℤ) else -1 := by
    intro i hi
    have hi9 := Finset.mem_range.mp hi
    rw [multiTraceFourFun_def, multiTraceFun_def, Finset.sum_singleton, one_mul, one_mul,
      show 2 ^ 3 - 1 = 7 by norm_num, absTrace_one_add_t_omega4_mul_pow i hi9,
      fourTrace_witnessU0_pow_twentyone i hi9]
    split_ifs <;> simp_all [CharTwo.add_self_eq_zero]
  rw [Finset.sum_congr rfl hcongr]
  decide

private lemma sum_auxTraceOneFun_witness_eq {R : Finset ℕ}
    (hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3)) (a : ℕ → GaloisField 2 6)
    (hden : ∀ r ∈ R, ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ r +
      (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)⁻¹) ^ r ≠ 0) :
    let _ := Fintype.ofFinite (subFieldM (GaloisField 2 6) 3)
    ∑ x : subFieldM (GaloisField 2 6) 3,
      signChar (auxTraceOneFun hcard R a witnessU0 x) =
      (∑ i ∈ Finset.range 9, signChar (multiTraceFun 3 R a
        (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i))) -
        signChar (multiTraceFun 3 R a 1) := by
  intro _
  let _ := Fintype.ofFinite (GaloisField 2 6)
  have h := hyperBentSum_multiTraceFun_eq_sum_auxTraceOneFun hcard R a witnessU0_ne_one hden
  dsimp only at h
  rw [hyperBentSum_galoisField26_eq_sum_range] at h
  omega

/-- Evaluation of $f_{\text{witnessCase1Pair}}(1) = 1$, $T_1 = 2$, and $\mathrm{wt}(g) = 3$. -/
theorem witnessCase1Pair_evals (hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3)) :
    multiTraceFun 3 {1, 3} witnessCase1Pair 1 = 1 ∧
      partialExpSumT1 hcard {1, 3} witnessCase1Pair witnessU0 = 2 := by
  let _ := Fintype.ofFinite (GaloisField 2 6)
  have hf1 : multiTraceFun 3 {1, 3} witnessCase1Pair 1 = 1 := by
    rw [multiTraceFun_witnessCase1Pair_eq, multiTraceFun_def, Finset.sum_singleton, one_pow,
      mul_one]
    have h0 := absTrace_t2_u0_mul_pow 0 (by decide)
    simpa using h0
  refine ⟨hf1, ?_⟩
  have h := hyperBentSum_multiTraceFun_eq_signChar_add_partialExpSumT1 hcard {1, 3}
    witnessCase1Pair witnessU0 witnessU0_one_three_hden
  rw [hyperBentSum_galoisField26_eq_sum_range, sum_range_multiTraceFun_witnessCase1Pair, hf1,
    signChar_one] at h
  omega

/-- Evaluation of $\sum_{x \in \mathbb{F}_8} \chi(g(x)) = 4$ and $f(1) = 0$ for `witnessPair`. -/
theorem sum_auxTraceOneFun_witnessPair_eq
    (hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3)) :
    let _ := Fintype.ofFinite (subFieldM (GaloisField 2 6) 3)
    ∑ x : subFieldM (GaloisField 2 6) 3,
        signChar (auxTraceOneFun hcard {1, 3} witnessPair witnessU0 x) = 4 ∧
      multiTraceFourFun (by decide : 0 < 3) hcard {1, 3} witnessPair 1 1 = 0 := by
  intro _
  have h1 : multiTraceFun 3 {1, 3} witnessPair 1 = 0 := by
    rw [multiTraceFun_witnessPair_eq, multiTraceFun_def, Finset.sum_singleton, one_pow, mul_one,
      show ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) =
        ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) *
          ((((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 0) ^ 7) by simp,
      absTrace_u0_mul_pow 0 (by decide)]
    decide
  refine ⟨?_, ?_⟩
  · have hsum := sum_auxTraceOneFun_witness_eq hcard witnessPair witnessU0_one_three_hden
    dsimp only at hsum
    rw [hsum, sum_range_multiTraceFun_witnessPair, h1, signChar_zero]
    norm_num
  · rw [multiTraceFourFun_one_eq, h1, fourTrace_one_galoisField26, zero_add]

/-- Evaluation of $\sum_{x \in \mathbb{F}_8} \chi(g(x)) = 4$ and $f(1) = 0$ for $R = \{1\}$,
$a_1 = u_0$. -/
theorem sum_auxTraceOneFun_u0_eq (hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3)) :
    let _ := Fintype.ofFinite (subFieldM (GaloisField 2 6) 3)
    ∑ x : subFieldM (GaloisField 2 6) 3,
        signChar (auxTraceOneFun hcard {1}
          (fun _ ↦ ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)) witnessU0 x) = 4 ∧
      multiTraceFourFun (by decide : 0 < 3) hcard {1}
        (fun _ ↦ ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)) 1 1 = 0 := by
  intro _
  have hdenR : ∀ r ∈ ({1} : Finset ℕ),
      ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ r +
      (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)⁻¹) ^ r ≠ 0 := by
    intro r hr; rw [Finset.mem_singleton.mp hr]; exact witnessU0_add_inv_ne_zero
  have h1 : multiTraceFun 3 {1}
      (fun _ ↦ ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)) 1 = 0 := by
    rw [multiTraceFun_def, Finset.sum_singleton, one_pow, mul_one,
      show ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) =
        ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) *
          ((((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 0) ^ 7) by simp,
      absTrace_u0_mul_pow 0 (by decide)]
    decide
  refine ⟨?_, ?_⟩
  · have hsum := sum_auxTraceOneFun_witness_eq hcard
      (fun _ ↦ ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)) hdenR
    dsimp only at hsum
    rw [hsum, sum_range_multiTraceFun_u0, h1, signChar_zero]
    norm_num
  · rw [multiTraceFourFun_one_eq, h1, fourTrace_one_galoisField26, zero_add]

/-- Evaluation of $\sum_{x \in \mathbb{F}_8} \chi(g(x)) = -4$ for `witnessRem32Pair`. -/
theorem sum_auxTraceOneFun_witnessRem32Pair_eq
    (hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3)) :
    let _ := Fintype.ofFinite (subFieldM (GaloisField 2 6) 3)
    ∑ x : subFieldM (GaloisField 2 6) 3,
      signChar (auxTraceOneFun hcard {1, 3} witnessRem32Pair witnessU0 x) = -4 := by
  intro _
  have hsum := sum_auxTraceOneFun_witness_eq hcard witnessRem32Pair witnessU0_one_three_hden
  dsimp only at hsum
  have h1 : multiTraceFun 3 {1, 3} witnessRem32Pair 1 = 0 := by
    rw [multiTraceFun_witnessRem32Pair_eq, multiTraceFun_def, Finset.sum_singleton, one_pow,
      mul_one]
    exact absTrace_of_mem_subFieldM hcard (add_mem (one_mem _) witnessT_mem_subFieldM)
  have htot : (∑ i ∈ Finset.range 9, signChar (multiTraceFun 3 {1, 3} witnessRem32Pair
      (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ i))) = -3 := by
    simp_rw [multiTraceFun_witnessRem32Pair_eq]
    exact sum_range_multiTraceFun_one_add_t
  rw [hsum, htot, h1, signChar_zero]
  norm_num

/-- Character sum $\sum_{x \in \mathbb{F}_8} \chi(\mathrm{Tr}^3_1((tx^2 + 1)/(x^2 + x + 1))) = -4$
for $(a, c) = (1, t)$ over `GaloisField 2 6`. -/
theorem sum_signChar_trinomial_witness_eq :
    let _ := Fintype.ofFinite (subFieldM (GaloisField 2 6) 3)
    ∑ x : subFieldM (GaloisField 2 6) 3,
      signChar (subTrace 3 ((witnessT * x ^ 2 + 1) / (x ^ 2 + x + 1))) = -4 := by
  intro _
  let _ := Fintype.ofFinite (GaloisField 2 6)
  let ωu : unitSubgroup (GaloisField 2 6) 3 :=
    ⟨Units.mk0 (witnessOmega4 : GaloisField 2 6) (Subtype.coe_ne_coe.mpr witnessOmega4_ne_zero),
      by
        apply mem_unitSubgroup_of_coe_pow
        simp only [Units.val_mk0]
        change (((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 3) ^ 9 = 1
        rw [← pow_mul, show 3 * 9 = 9 * 3 by omega, pow_mul, witnessU0_val_pow_nine, one_pow]⟩
  have hωu_ne1 : ωu ≠ 1 := by
    intro h
    apply witnessOmega4_ne_one
    apply Subtype.ext
    simpa [ωu] using congrArg (fun u : unitSubgroup (GaloisField 2 6) 3 ↦
      ((u : (GaloisField 2 6)ˣ) : GaloisField 2 6)) h
  have hω_val : ((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6) =
      ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 3 := rfl
  have hω_inv : (((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6))⁻¹ =
      ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 6 := by
    apply inv_eq_of_mul_eq_one_right
    rw [hω_val, ← pow_add, show 3 + 6 = 9 by omega, witnessU0_val_pow_nine]
  have hω_sum1 : ((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6) +
      (((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6))⁻¹ = 1 := by
    rw [hω_inv, hω_val]
    have hcyc := witnessU0_cyclotomic
    have h2 : (2 : GaloisField 2 6) * 1 = 0 := by simp [CharTwo.two_eq_zero]
    linear_combination hcyc - h2
  have hρ : mobiusRho ωu = 1 := by
    rw [mobiusRho_def, hω_val, ← pow_mul]
    have hden : 1 + ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 6 =
        ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 3 := by
      have hcyc := witnessU0_cyclotomic
      have h2 : (2 : GaloisField 2 6) *
          ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ 3 = 0 := by
        simp [CharTwo.two_eq_zero]
      linear_combination hcyc - h2
    rw [hden, div_self (pow_ne_zero 3 witnessU0.1.ne_zero)]
  have hden : ∀ r ∈ ({1} : Finset ℕ), ((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6) ^ r +
      (((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6)⁻¹) ^ r ≠ 0 := by
    intro r hr
    rw [Finset.mem_singleton.mp hr, pow_one, pow_one, hω_sum1]
    exact one_ne_zero
  let a1 : GaloisField 2 6 := 1 + (witnessT : GaloisField 2 6) * (witnessOmega4 : GaloisField 2 6)
  have ha1_8 : a1 ^ (2 ^ 3) = 1 + (witnessT : GaloisField 2 6) *
      (((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6))⁻¹ := by
    change (1 + (witnessT : GaloisField 2 6) *
        ((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6)) ^ (2 ^ 3) = _
    rw [add_pow_char_pow, one_pow, mul_pow, mem_subFieldM_iff.mp witnessT.2,
      coe_pow_two_pow_eq_inv ωu.2]
  have hcp : coeffPrime ωu 1 a1 = 1 := by
    rw [coeffPrime_def, pow_one, pow_one, hω_sum1, div_one, ha1_8]
    have hinv : ((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6) *
        (((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6))⁻¹ = 1 :=
      mul_inv_cancel₀ ωu.1.ne_zero
    have h2 : (2 : GaloisField 2 6) * ((witnessT : GaloisField 2 6) *
        (((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6) *
          (((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6))⁻¹)) = 0 := by
      simp [CharTwo.two_eq_zero]
    change (1 + (witnessT : GaloisField 2 6) * ((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6)) *
        (((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6))⁻¹ +
      (1 + (witnessT : GaloisField 2 6) *
        (((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6))⁻¹) *
        ((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6) = 1
    linear_combination hω_sum1 + h2
  have hcdp : coeffDoublePrime ωu 1 a1 = (witnessT : GaloisField 2 6) := by
    rw [coeffDoublePrime_def, pow_one, pow_one, hω_sum1, div_one, ha1_8]
    have h2 : (2 : GaloisField 2 6) * 1 = 0 := by simp [CharTwo.two_eq_zero]
    change (1 + (witnessT : GaloisField 2 6) * ((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6)) +
      (1 + (witnessT : GaloisField 2 6) *
        (((ωu : (GaloisField 2 6)ˣ) : GaloisField 2 6))⁻¹) = (witnessT : GaloisField 2 6)
    linear_combination (witnessT : GaloisField 2 6) * hω_sum1 + h2
  have haux : ∀ x : subFieldM (GaloisField 2 6) 3,
      auxTraceOneFun galoisField26_natCard {1} (fun _ ↦ a1) ωu x =
        subTrace 3 ((witnessT * x ^ 2 + 1) / (x ^ 2 + x + 1)) := by
    intro x
    rw [auxTraceOneFun_def galoisField26_natCard {1} (fun _ ↦ a1) hωu_ne1 x,
      Finset.sum_singleton]
    congr 1
    apply Subtype.ext
    change (coeffPrime ωu 1 a1) * dicksonEval 1 (1 / ((x : GaloisField 2 6) ^ 2 +
        (x : GaloisField 2 6) + mobiusRho ωu)) +
      (coeffDoublePrime ωu 1 a1) * dicksonEval 1 ((x : GaloisField 2 6) ^ 2 /
        (mobiusRho ωu * ((x : GaloisField 2 6) ^ 2 + (x : GaloisField 2 6) + mobiusRho ωu))) =
      (((witnessT : GaloisField 2 6) * (x : GaloisField 2 6) ^ 2 + 1) /
        ((x : GaloisField 2 6) ^ 2 + (x : GaloisField 2 6) + 1))
    rw [hcp, hcdp, hρ, dicksonEval_one, dicksonEval_one, one_mul, one_mul]
    ring
  have hmain := hyperBentSum_multiTraceFun_eq_sum_auxTraceOneFun galoisField26_natCard {1}
    (fun _ ↦ a1) hωu_ne1 hden
  dsimp only at hmain
  simp_rw [haux] at hmain
  have hf1 : multiTraceFun 3 {1} (fun _ ↦ a1) 1 = 0 := by
    rw [multiTraceFun_def, Finset.sum_singleton, one_pow, mul_one]
    have h0 := absTrace_one_add_t_omega4_mul_pow 0 (by decide)
    simpa [a1] using h0
  rw [hyperBentSum_galoisField26_eq_sum_range, sum_range_multiTraceFun_one_add_t_omega4,
    hf1, signChar_zero] at hmain
  omega

/-- Hyperelliptic curve point count $\#\mathcal{C}(\mathbb{F}_8) = 5$ for $(a, c) = (1, t)$
over `GaloisField 2 6`. -/
theorem hyperellipticCurveCard_witness_eq :
    (hyperellipticCurveCard (1 : subFieldM (GaloisField 2 6) 3) witnessT : ℤ) = 5 := by
  let _ := Fintype.ofFinite (subFieldM (GaloisField 2 6) 3)
  have h := hyperellipticCurveCard_eq_sum_signChar (by decide : Odd 3) galoisField26_natCard
    (1 : subFieldM (GaloisField 2 6) 3) witnessT
  have hs := sum_signChar_trinomial_witness_eq
  dsimp only at hs
  rw [hs] at h
  norm_num at h
  exact h

end Witnesses26

end Papers.arxiv_2407_01946
