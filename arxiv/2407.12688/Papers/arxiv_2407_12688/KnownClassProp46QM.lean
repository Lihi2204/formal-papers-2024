module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, "Some new
   classes of permutation polynomials and their compositional inverses", arXiv:2407.12688,
   https://arxiv.org/abs/2407.12688, DOI: https://doi.org/10.1016/j.ffa.2025.102685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12688.KnownClassProp46

/-!
# Proposition 4.6: Full All-$k$ QM-Inequivalence Against Table 3 (Rows 1–5)

This module completes Proposition 4.6 (`\label{P3}`, Table 3 Rows 1–5 `[LHT]`) of
`main.tex` (Section 4.2.3, lines 736–745) across **all**
$k \in \mathbb{N}$ with no extra divisibility or non-constancy hypotheses, proving
`not_isQMEquivalent_cubicTrace_table3Row1`–`not_isQMEquivalent_cubicTrace_table3Row5`
via `mem_pow_base_of_eval_eq_mul_pow_on_ker_trace` from `KnownClassProp46`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_12688

open Finset Polynomial

private lemma gf_pow_card_sub_one_eq_one {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {x : GaloisField p (3 * m)} (hx : x ≠ 0) : x ^ (p ^ (3 * m) - 1) = 1 := by
  let _ : Fintype (GaloisField p (3 * m)) := Fintype.ofFinite _
  rw [← GaloisField.card p (3 * m) (by positivity), Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one x hx

private lemma baseField_pow_sub_one_eq_one {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (u : baseField p m (3 * m)) (hu : u ≠ 0) :
    (u : GaloisField p (3 * m)) ^ (p ^ m - 1) = 1 := by
  let _ : Fintype (baseField p m (3 * m)) := Fintype.ofFinite _
  rw [← IntermediateField.coe_pow, ← natCard_baseField_three_mul hm, Nat.card_eq_fintype_card,
    FiniteField.pow_card_sub_one_eq_one u hu, IntermediateField.coe_one]

private lemma baseField_pow_mod {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (u : baseField p m (3 * m)) (hu : u ≠ 0) (n : ℕ) :
    (u : GaloisField p (3 * m)) ^ n = (u : GaloisField p (3 * m)) ^ (n % (p ^ m - 1)) := by
  conv_lhs => rw [← Nat.div_add_mod n (p ^ m - 1)]
  rw [pow_add, pow_mul, baseField_pow_sub_one_eq_one hm u hu, one_pow, one_mul]

private lemma pow_char_pow_mul_eq {E : Type*} [Monoid E] {p a : ℕ} {x : E}
    (hxa : x ^ (p ^ a) = x) (n : ℕ) : x ^ (p ^ (a * n)) = x := by
  induction n with | zero => simp | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hxa]

private lemma baseField_pow_char_pow_mod {p m : ℕ} [Fact p.Prime]
    (u : baseField p m (3 * m)) (n : ℕ) :
    (u : GaloisField p (3 * m)) ^ (p ^ n) = (u : GaloisField p (3 * m)) ^ (p ^ (n % m)) := by
  conv_lhs => rw [← Nat.div_add_mod n m]
  rw [pow_add, pow_mul, pow_char_pow_mul_eq (mem_baseField_iff.mp u.2) (n / m)]

private lemma pow_two_mul_eq {R : Type*} [Monoid R] (z : R) (n : ℕ) :
    z ^ (2 * n) = (z ^ n) ^ 2 := by rw [mul_comm, pow_mul]

private lemma sq_sub_mul_of_sq_eq_one {R : Type*} [CommRing R] {σ : R} (hσ : σ ^ 2 = 1)
    (x a : R) : (x - σ * a) ^ 2 = x ^ 2 - 2 * σ * x * a + a ^ 2 := by
  rw [sub_sq, mul_pow, hσ, one_mul]; ring

/-! ### 1. Shared All-$k$ QM-Inequivalence Engines -/

section AllKEngines

private lemma two_ne_zero_gf {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : GaloisField p (3 * m)) ≠ 0 := fun h2 ↦ by
  have hcast : ((2 : ℕ) : GaloisField p (3 * m)) = 0 := by simpa using h2
  rw [CharP.cast_eq_zero_iff (GaloisField p (3 * m)) p 2] at hcast
  exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hcast) (Fact.out : p.Prime).two_le)

private lemma pow_char_pow_gcd_eq {E : Type*} [Monoid E] (p : ℕ) (x : E) :
    ∀ a b : ℕ, x ^ (p ^ a) = x → x ^ (p ^ b) = x → x ^ (p ^ Nat.gcd a b) = x := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 b => intro _ hb; simpa using hb
  | H1 a b _ ih =>
    intro ha hb
    have hmod : x ^ (p ^ (b % a)) = x := by
      have hb' := hb
      conv_lhs at hb' => rw [← Nat.mod_add_div b a, add_comm, pow_add, pow_mul]
      rwa [pow_char_pow_mul_eq ha (b / a)] at hb'
    rw [Nat.gcd_rec]; exact ih hmod ha

private lemma card_ker_pow_sub_local {p m k : ℕ} [Fact p.Prime] (hm : 0 < m) :
    Nat.card {x : GaloisField p (3 * m) | x ^ (p ^ k) - x = 0} = p ^ Nat.gcd k (3 * m) := by
  have heq : {x : GaloisField p (3 * m) | x ^ (p ^ k) - x = 0} =
      (baseField p (Nat.gcd k (3 * m)) (3 * m) : Set (GaloisField p (3 * m))) := by
    ext x; rw [Set.mem_ofPred_eq, sub_eq_zero, SetLike.mem_coe, mem_baseField_iff]
    refine ⟨fun hxk ↦ pow_char_pow_gcd_eq p x k (3 * m) hxk (pow_card_galoisField_three_mul hm x),
      fun hxg ↦ ?_⟩
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_left k (3 * m); rw [ht]; exact pow_char_pow_mul_eq hxg t
  rw [heq]; exact natCard_baseField (by positivity) (Nat.gcd_dvd_right k (3 * m))

private lemma not_modEq_pow_of_not_add_pow {p m s : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hs : 0 < s) (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (t : ℕ) : ¬ s ≡ p ^ t [MOD p ^ m - 1] := fun hmod ↦ by
  have hpow_eq : ∀ z : baseField p m (3 * m), z ^ s = z ^ (p ^ t) := fun z ↦ by
    by_cases hz : z = 0
    · rw [hz, zero_pow hs.ne', zero_pow (pow_ne_zero t (Fact.out : p.Prime).ne_zero)]
    · apply Subtype.coe_injective; simp only [IntermediateField.coe_pow]
      rw [baseField_pow_mod hm z hz s, baseField_pow_mod hm z hz (p ^ t), hmod]
  obtain ⟨u, v, huv⟩ := hpow; apply huv; apply Subtype.coe_injective
  rw [hpow_eq (u + v), hpow_eq u, hpow_eq v]
  simp only [IntermediateField.coe_pow, IntermediateField.coe_add, add_pow_char_pow]

private lemma not_dvd_sub_one_table3_exp_of_dvd {p m j : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hdvd : m ∣ j) :
    ¬ (p ^ m - 1) ∣ ((p ^ (3 * m) - 1) / 2 + p ^ j - 1) := by
  set q := p ^ m; have hp : p.Prime := Fact.out
  obtain ⟨a, ha⟩ := (hp.odd_of_ne_two hp2).pow (n := m)
  have ha_pos : 1 ≤ a := by
    have : 3 ≤ q := le_trans (by have := hp.two_le; omega) (Nat.le_self_pow hm.ne' p); omega
  have hdiv2 : (p ^ (3 * m) - 1) / 2 = (q - 1) * (2 * a ^ 2 + 3 * a + 1) + a := by
    have hcub : (2 * a + 1) ^ 3 = 2 * (2 * a * (2 * a ^ 2 + 3 * a + 1) + a) + 1 := by ring
    have hnum : q ^ 3 - 1 = 2 * ((q - 1) * (2 * a ^ 2 + 3 * a + 1) + a) := by
      rw [show q - 1 = 2 * a by omega, show q = 2 * a + 1 from ha]; omega
    rw [show p ^ (3 * m) = q ^ 3 by dsimp only [q]; rw [← pow_mul, mul_comm m 3],
      hnum, Nat.mul_div_cancel_left _ (by decide)]
  obtain ⟨t, rfl⟩ := hdvd
  obtain ⟨u, hu⟩ : (q - 1) ∣ (p ^ (m * t) - 1) := by
    rw [pow_mul]; simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 t
  have h1_le : 1 ≤ p ^ (m * t) := Nat.one_le_pow _ _ hp.pos
  have hsplit : (p ^ (3 * m) - 1) / 2 + p ^ (m * t) - 1 =
      (q - 1) * (2 * a ^ 2 + 3 * a + 1 + u) + a := by
    rw [hdiv2, show p ^ (m * t) = (q - 1) * u + 1 by omega]; ring_nf; omega
  intro hdvd_full; rw [hsplit] at hdvd_full
  have : q - 1 ≤ a := Nat.le_of_dvd ha_pos
    ((Nat.dvd_add_right (dvd_mul_right (q - 1) _)).mp hdvd_full)
  omega

private lemma isQLinearized_X_pow_add_X_q {p m k : ℕ} [Fact p.Prime] (hmk : m ∣ k) :
    (X ^ (p ^ k) + X : (GaloisField p (3 * m))[X]).IsQLinearized (p ^ m) := by
  obtain ⟨t, rfl⟩ := hmk; rw [pow_mul]
  exact (Polynomial.IsQLinearized.X_pow (p ^ m) t).add (Polynomial.IsQLinearized.X (p ^ m))

private lemma card_ker_pow_add_self_lt {p m k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 0 < m)
    (hmk : m ∣ k) {L_row : (GaloisField p (3 * m))[X]}
    (hL : ∀ y : GaloisField p (3 * m), L_row.eval y = 0 ↔ y ^ (p ^ k) + y = 0) :
    Nat.card {y : GaloisField p (3 * m) | L_row.eval y = 0} < (p ^ m) ^ 2 := by
  let E := GaloisField p (3 * m); have hp : p.Prime := Fact.out
  have hsub : {y : E | L_row.eval y = 0} = {0} := by
    ext y; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, hL y]
    refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [hy, zero_pow (pow_ne_zero k hp.ne_zero), zero_add]⟩
    have hy_neg : y ^ (p ^ k) = -y := eq_neg_of_add_eq_zero_left hy
    have hy_2k : y ^ (p ^ (2 * k)) = y := by
      rw [two_mul, pow_add, pow_mul, hy_neg, neg_pow, (hp.odd_of_ne_two hp2).pow.neg_one_pow,
        neg_one_mul, hy_neg, neg_neg]
    have hy_3k : y ^ (p ^ (3 * k)) = -y := by
      rw [show 3 * k = 2 * k + k by ring, pow_add, pow_mul, hy_2k, hy_neg]
    have hy_fix : y ^ (p ^ (3 * k)) = y := by
      obtain ⟨t, ht⟩ := Nat.mul_dvd_mul_left 3 hmk
      rw [ht]; exact pow_char_pow_mul_eq (pow_card_galoisField_three_mul hm y) t
    exact (mul_eq_zero.mp (by linear_combination hy_fix.symm.trans hy_3k : 2 * y = 0)).resolve_left
      (two_ne_zero_gf hp2)
  rw [hsub, Nat.card_unique]
  have hq3 : 3 ≤ p ^ m := le_trans (by have := hp.two_le; omega) (Nat.le_self_pow hm.ne' p)
  nlinarith

private lemma card_ker_X_pow_add_X_lt {p m k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 0 < m)
    (hmk : m ∣ k) :
    Nat.card {y : GaloisField p (3 * m) |
      (X ^ (p ^ k) + X : (GaloisField p (3 * m))[X]).eval y = 0} < (p ^ m) ^ 2 :=
  card_ker_pow_add_self_lt hp2 hm hmk fun y ↦ by simp only [eval_add, eval_X_pow, eval_X]

private lemma coeff_eq_zero_of_sum_pow_eq_zero {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hq3 : 3 ≤ p ^ m) {ι : Type*} (I : Finset ι) (c : ι → GaloisField p (3 * m)) (a : ι → ℕ)
    (hsum : ∀ u : baseField p m (3 * m), u ≠ 0 →
      ∑ i ∈ I, c i * (u : GaloisField p (3 * m)) ^ a i = 0)
    (i₀ : ι) (hi₀ : i₀ ∈ I) (huniq : ∀ i ∈ I, i ≠ i₀ → ¬ a i ≡ a i₀ [MOD p ^ m - 1]) :
    c i₀ = 0 := by
  classical
  let E := GaloisField p (3 * m); let F := baseField p m (3 * m); set q := p ^ m
  have hcardF : Nat.card F = q := natCard_baseField_three_mul hm
  let _ : Fintype F := Fintype.ofFinite F; let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  let P : E[X] := ∑ i ∈ I, C (c i) * X ^ (a i % (q - 1))
  have hP_deg : P.natDegree ≤ q - 2 := by
    refine (Polynomial.natDegree_sum_le I _).trans ?_; rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_⟩
    have hlt : a i % (q - 1) < q - 1 := Nat.mod_lt _ (by omega); omega
  have hP_eval : ∀ u : Fˣ, P.eval ((u : F) : E) = 0 := fun u ↦ by
    have hpow : ∀ i : ι, ((u : F) : E) ^ (a i % (q - 1)) = ((u : F) : E) ^ a i := fun i ↦
      (baseField_pow_mod hm (u : F) u.ne_zero (a i)).symm
    dsimp only [P]; rw [← coe_evalRingHom, map_sum]
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_X_pow, hpow]; exact hsum (u : F) u.ne_zero
  have hcardFx : Fintype.card Fˣ = q - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, hcardF]
  have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (Subtype.coe_injective.comp Units.val_injective) hP_eval (by omega)
  have hcr := congrArg (fun f : E[X] ↦ f.coeff (a i₀ % (q - 1))) hP0
  rw [coeff_zero, finsetSum_coeff] at hcr; simp only [coeff_C_mul_X_pow] at hcr
  have hfilt : (∑ i ∈ I with a i % (q - 1) = a i₀ % (q - 1), c i) = 0 := by
    rw [Finset.sum_filter]; simpa only [eq_comm] using hcr
  have hset : I.filter (fun i ↦ a i % (q - 1) = a i₀ % (q - 1)) = {i₀} := by
    ext i; rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hi, hmod⟩ ↦ by_contra fun hne ↦ huniq i hi hne hmod,
      fun h ↦ by subst h; exact ⟨hi₀, rfl⟩⟩
  rwa [hset, Finset.sum_singleton] at hfilt

private lemma contradiction_of_sum_pow_eq_zero {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hq3 : 3 ≤ p ^ m) {ι : Type*} [DecidableEq ι] (I J K : Finset ι)
    (hJK : Disjoint J K) (hJ : J ⊆ I) (c : ι → GaloisField p (3 * m)) (a : ι → ℕ)
    (hsum : ∀ u : baseField p m (3 * m), u ≠ 0 →
      ∑ i ∈ I, c i * (u : GaloisField p (3 * m)) ^ a i = 0)
    (hJ_uniq : ∀ j ∈ J, ∀ i ∈ I \ K, i ≠ j → ¬ a i ≡ a j [MOD p ^ m - 1])
    (hcard : K.card < J.card) (hc : ∀ j ∈ J, c j ≠ 0) : False := by
  by_cases hhit : ∃ j ∈ J, ∀ k ∈ K, ¬ a k ≡ a j [MOD p ^ m - 1]
  · obtain ⟨j, hjJ, hjK⟩ := hhit
    exact hc j hjJ (coeff_eq_zero_of_sum_pow_eq_zero hm hq3 I c a hsum j (hJ hjJ)
      fun i hiI hne ↦ if hiK : i ∈ K then hjK i hiK else
        hJ_uniq j hjJ i (Finset.mem_sdiff.mpr ⟨hiI, hiK⟩) hne)
  · push Not at hhit; let f : ι → ℕ := fun i ↦ a i % (p ^ m - 1)
    have hsub : J.image f ⊆ K.image f := fun r hr ↦ by
      obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨k, hkK, hkj⟩ := hhit j hjJ; exact Finset.mem_image.mpr ⟨k, hkK, hkj⟩
    have hinj : Set.InjOn f J := fun j₁ hj₁ j₂ hj₂ hf ↦ by_contra fun hne ↦
      hJ_uniq j₁ hj₁ j₂ (Finset.mem_sdiff.mpr ⟨hJ hj₂, Finset.disjoint_left.mp hJK hj₂⟩)
        (Ne.symm hne) hf.symm
    have hle : J.card ≤ K.card := (Finset.card_image_of_injOn hinj).symm.trans_le
      ((Finset.card_le_card hsub).trans Finset.card_image_le)
    omega

private lemma pow_add_pow_lt_contradiction {p a b c d : ℕ} (hp : 3 ≤ p) (hab : a ≤ b)
    (hlt : a < c) (hcd : c ≤ d) (heq : p ^ a + p ^ b = p ^ c + p ^ d) : False := by
  have hdvd_sum : p ^ (a + 1) ∣ p ^ a + p ^ b := by
    rw [heq]; exact dvd_add (Nat.pow_dvd_pow p hlt) (Nat.pow_dvd_pow p (lt_of_lt_of_le hlt hcd))
  rw [pow_succ, show p ^ a + p ^ b = p ^ a * (1 + p ^ (b - a)) by
    rw [mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' hab]] at hdvd_sum
  have hdvd_p : p ∣ 1 + p ^ (b - a) := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by omega) a) hdvd_sum
  rcases eq_or_lt_of_le hab with rfl | hba
  · rw [Nat.sub_self, pow_zero] at hdvd_p; have := Nat.le_of_dvd (by decide) hdvd_p; omega
  · have := Nat.le_of_dvd one_pos ((Nat.dvd_add_left (dvd_pow_self p (by omega))).mp hdvd_p); omega

private lemma pow_add_pow_eq_of_le {p a b c d : ℕ} (hp : 3 ≤ p) (hab : a ≤ b) (hcd : c ≤ d)
    (heq : p ^ a + p ^ b = p ^ c + p ^ d) : a = c ∧ b = d := by
  have hac : a = c := by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
    (fun hlt ↦ pow_add_pow_lt_contradiction hp hab hlt hcd heq)
    (fun hgt ↦ pow_add_pow_lt_contradiction hp hcd hgt hab heq.symm)
  subst hac; exact ⟨rfl, Nat.pow_right_injective (by omega) (by omega : p ^ b = p ^ d)⟩

private lemma pow_add_pow_modEq_iff {p m a b c d : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m)
    (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m) :
    p ^ a + p ^ b ≡ p ^ c + p ^ d [MOD p ^ m - 1] ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hlt : ∀ u v : ℕ, u < m → v < m → p ^ u + p ^ v < p ^ m - 1 := fun u v hu hv ↦ by
    have hu' : p ^ u ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hv' : p ^ v ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpm1 : 3 ≤ p ^ (m - 1) := le_trans hp (Nat.le_self_pow (by omega) p)
    have hpm : 3 * p ^ (m - 1) ≤ p ^ m :=
      (Nat.mul_le_mul_right _ hp).trans_eq (by rw [← pow_succ', Nat.sub_add_cancel (by omega)])
    omega
  rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt a b ha hb), Nat.mod_eq_of_lt (hlt c d hc hd)]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; ring]⟩
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · left; exact pow_add_pow_eq_of_le hp hab hcd h
  · right; exact pow_add_pow_eq_of_le hp hab hdc (by rw [h, add_comm])
  · right; exact (pow_add_pow_eq_of_le hp hba hcd (by rw [← h, add_comm])).symm
  · left; have h' := pow_add_pow_eq_of_le hp hba hdc (by rw [add_comm (p ^ b), add_comm (p ^ d), h])
    exact ⟨h'.2, h'.1⟩

private lemma contradiction_of_pair_sum_eq_zero {p m n N : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hp3 : 3 ≤ p) (hm2 : 2 ≤ m)
    (v : Fin n → ℕ) (hv_lt : ∀ i, v i < m) (hv_inj : Function.Injective v)
    (c : Fin N → GaloisField p (3 * m)) (a : Fin N → ℕ)
    (pair : Fin N → Fin n × Fin n) (J K : Finset (Fin N)) (hJK : Disjoint J K)
    (ha : ∀ i ∈ Finset.univ \ K, a i = p ^ v (pair i).1 + p ^ v (pair i).2)
    (hsep : ∀ j ∈ J, ∀ i ∈ Finset.univ \ K, i ≠ j →
      ({(pair i).1, (pair i).2} : Finset (Fin n)) ≠ {(pair j).1, (pair j).2})
    (hsum : ∀ u : baseField p m (3 * m), u ≠ 0 →
      ∑ i : Fin N, c i * (u : GaloisField p (3 * m)) ^ a i = 0)
    (hcard : K.card < J.card) (hc : ∀ j ∈ J, c j ≠ 0) : False := by
  have hq3 : 3 ≤ p ^ m := le_trans hp3 (Nat.le_self_pow hm.ne' p)
  apply contradiction_of_sum_pow_eq_zero hm hq3 Finset.univ J K hJK (Finset.subset_univ J) c a hsum
    _ hcard hc
  intro j hj i hi hne hmod
  rw [ha i hi, ha j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hJK hj⟩)]
    at hmod
  have h1 := (pow_add_pow_modEq_iff hp3 hm2 (hv_lt _) (hv_lt _) (hv_lt _) (hv_lt _)).mp hmod
  apply hsep j hj i hi hne
  rcases h1 with ⟨h11, h12⟩ | ⟨h11, h12⟩
  · rw [hv_inj h11, hv_inj h12]
  · rw [hv_inj h11, hv_inj h12, Finset.pair_comm]

private lemma not_modEq_pow_sub_one_cases {p m k₁ : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m)
    (hk₁_pos : 0 < k₁) (hk₁_lt : k₁ < m) :
    ¬ p ^ k₁ ≡ 1 [MOD p ^ m - 1] ∧ ¬ (p ^ m - 1) ∣ 2 * (p ^ k₁ - 1) ∧
      ¬ (p ^ m - 1) ∣ 3 * (p ^ k₁ - 1) := by
  have ha' : p ^ k₁ ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpm : 3 * p ^ (m - 1) ≤ p ^ m :=
    (Nat.mul_le_mul_right _ hp).trans_eq (by rw [← pow_succ', Nat.sub_add_cancel (by omega)])
  have h1 : 3 ≤ p ^ k₁ := le_trans hp (Nat.le_self_pow hk₁_pos.ne' p)
  have hlt : 3 * (p ^ k₁ - 1) < p ^ m - 1 := by omega
  refine ⟨fun h ↦ ?_, fun hdvd ↦ ?_, fun hdvd ↦ ?_⟩
  · rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : p ^ k₁ < p ^ m - 1),
      Nat.mod_eq_of_lt (by omega : 1 < p ^ m - 1)] at h; omega
  · have := Nat.le_of_dvd (by omega : 0 < 2 * (p ^ k₁ - 1)) hdvd; omega
  · have := Nat.le_of_dvd (by omega : 0 < 3 * (p ^ k₁ - 1)) hdvd; omega

private lemma mod_triple_lt_and_inj {m k : ℕ} (hm : 0 < m) (hnm : ¬ m ∣ k) (hk₂ : (2 * k) % m ≠ 0) :
    let v : Fin 3 → ℕ | 0 => 0 | 1 => k % m | 2 => (2 * k) % m
    (∀ i, v i < m) ∧ Function.Injective v := by
  intro v
  have hk₁_pos : 0 < k % m := Nat.pos_of_ne_zero fun h ↦ hnm (Nat.dvd_of_mod_eq_zero h)
  have hk₁₂ : k % m ≠ (2 * k) % m := fun heq ↦ hnm (by
    have h1 := Nat.div_add_mod k m; have h2 := Nat.div_add_mod (2 * k) m
    rw [← heq] at h2; exact ⟨2 * k / m - k / m, by rw [Nat.mul_sub_left_distrib]; omega⟩)
  refine ⟨fun i ↦ by fin_cases i <;> [exact hm; exact Nat.mod_lt _ hm; exact Nat.mod_lt _ hm],
    fun i j h ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> dsimp only [v] at h <;> first | rfl | exact absurd h (by omega)

private lemma exists_ne_zero_mem_qmImage {p m : ℕ} [Fact p.Prime]
    (hq3 : 3 ≤ p ^ m) (S : Set (GaloisField p (3 * m))) (hS : Nat.card S = (p ^ m) ^ 2) :
    ∃ y ∈ S, y ≠ 0 := by
  have h0S : ¬ S ⊆ {0} := fun hsub ↦ by
    have hle := Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    rw [hS, Nat.card_unique] at hle; nlinarith
  obtain ⟨y, hyS, hy0⟩ := Set.not_subset.mp h0S; exact ⟨y, hyS, Set.mem_singleton_iff.not.mp hy0⟩

private lemma exists_mem_qmImage_sq_ne {p m k : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hm2k : m ∣ 2 * k) (hndvd3 : ¬ 3 * m ∣ 2 * k) (S : Set (GaloisField p (3 * m)))
    (hS : Nat.card S = (p ^ m) ^ 2) (hp3 : 3 ≤ p) :
    ∃ y ∈ S, y ^ 2 ≠ y ^ (2 * p ^ (2 * k)) ∧ y ≠ 0 := by
  classical
  let E := GaloisField p (3 * m); have hp : p.Prime := Fact.out
  let _ : Fintype E := Fintype.ofFinite E
  let F₁ : Finset E := Finset.univ.filter (fun y : E ↦ y ^ (p ^ (2 * k)) - y = 0)
  let F₂ : Finset E := Finset.univ.filter (fun y : E ↦ y ^ (p ^ (2 * k)) + y = 0)
  have hgcd : Nat.gcd (2 * k) (3 * m) = m := by
    obtain ⟨u, hu⟩ := Nat.dvd_gcd hm2k (dvd_mul_left m 3)
    obtain ⟨v, hv⟩ := Nat.gcd_dvd_right (2 * k) (3 * m)
    have huv : u * v = 3 := Nat.eq_of_mul_eq_mul_left hm (by rw [← mul_assoc, ← hu, ← hv]; ring)
    have hu_le : u ≤ 3 := Nat.le_of_dvd (by decide) ⟨v, huv.symm⟩
    interval_cases u
    · simp at huv
    · simpa using hu
    · omega
    · exact absurd (by rw [show 3 * m = m * 3 by ring, ← hu]; exact Nat.gcd_dvd_left _ _) hndvd3
  have hF₁ : F₁.card = p ^ m := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun y : E ↦ y ^ (p ^ (2 * k)) - y = 0) fun _ ↦ by simp [F₁])]
    simpa only [Set.coe_ofPred, hgcd] using card_ker_pow_sub_local (p := p) (m := m) (k := 2 * k) hm
  have hF₂ : F₂.card ≤ p ^ m := by
    by_cases hne : ∃ y₀ ∈ F₂, y₀ ≠ 0
    · obtain ⟨y₀, hy₀, hy₀0⟩ := hne
      have hy₀' : y₀ ^ (p ^ (2 * k)) = -y₀ :=
        eq_neg_of_add_eq_zero_left (Finset.mem_filter.mp hy₀).2
      have hsub : F₂.image (· * y₀⁻¹) ⊆ F₁ := fun z hz ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [mul_pow, inv_pow, eq_neg_of_add_eq_zero_left (Finset.mem_filter.mp hy).2, hy₀',
          inv_neg, mul_neg, neg_mul, neg_neg, sub_self]
      rw [← Finset.card_image_of_injective F₂ (mul_left_injective₀ (inv_ne_zero hy₀0))]
      exact (Finset.card_le_card hsub).trans_eq hF₁
    · push Not at hne
      exact (Finset.card_le_card (fun y hy ↦ Finset.mem_singleton.mpr (hne y hy))).trans
        (by simp [Nat.one_le_pow m p hp.pos])
  let Bset : Finset E := Finset.univ.filter (fun y : E ↦ y ^ (2 * p ^ (2 * k)) = y ^ 2)
  have hB_sub : Bset ⊆ F₁ ∪ F₂ := fun y hy ↦ by
    have hsq : (y ^ (p ^ (2 * k))) ^ 2 = y ^ 2 := by
      rw [← pow_mul, mul_comm (p ^ (2 * k)) 2]; exact (Finset.mem_filter.mp hy).2
    rw [Finset.mem_union]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h, sub_self]⟩
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h, neg_add_cancel]⟩
  have hB_card : Bset.card ≤ 2 * p ^ m := (Finset.card_le_card hB_sub).trans
    ((Finset.card_union_le F₁ F₂).trans (by omega))
  have hpm3 : 3 ≤ p ^ m := le_trans hp3 (Nat.le_self_pow hm.ne' p)
  have hnot : ¬ S ⊆ (Bset : Set E) := fun hsub ↦ by
    have hle := Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    rw [hS, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hle; nlinarith
  obtain ⟨y, hyS, hyB⟩ := Set.not_subset.mp hnot
  have hy_ne2 : y ^ 2 ≠ y ^ (2 * p ^ (2 * k)) := fun h ↦
    hyB (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩))
  exact ⟨y, hyS, hy_ne2, fun h0 ↦ hy_ne2 (by
    rw [h0, zero_pow two_ne_zero, zero_pow (mul_ne_zero two_ne_zero (pow_ne_zero _ hp.ne_zero))])⟩

private lemma exists_qm_witness {p m s s' k j : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 0 < m) (hs : 0 < s) (hq : 9 ≤ p ^ m)
    {L_t L_row : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m))
    (hLt_inj : ∀ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 → L_t.eval x = 0 → x = 0)
    (hs'_eq : s' = (p ^ (3 * m) - 1) / 2 + p ^ j)
    (hqm : FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (L_row + (X ^ (p ^ k) - X) ^ s')) :
    ∃ (d e : ℕ) (α β : GaloisField p (3 * m)) (g : GaloisField p (3 * m) → GaloisField p (3 * m))
      (S : Set (GaloisField p (3 * m))),
      1 ≤ d ∧ d ≤ p ^ (3 * m) - 2 ∧ d.Coprime (p ^ (3 * m) - 1) ∧ α ≠ 0 ∧ β ≠ 0 ∧
      d * e ≡ 1 [MOD p ^ m - 1] ∧ Nat.card S = (p ^ m) ^ 2 ∧
      (∀ x : GaloisField p (3 * m),
        (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s).eval x =
          α * (L_row + (X ^ (p ^ k) - X) ^ s').eval (β * x ^ d)) ∧
      (∀ x : GaloisField p (3 * m),
        (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 → β * x ^ d ∈ S) ∧
      (∀ x : GaloisField p (3 * m),
        (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 →
        g (β * x ^ d) = α⁻¹ * L_t.eval x) ∧
      (∀ y ∈ S, y ≠ 0 → g y ≠ 0) ∧
      (∀ y ∈ S, ∀ u : baseField p m (3 * m), u ≠ 0 →
        g ((u : GaloisField p (3 * m)) * y) = (u : GaloisField p (3 * m)) ^ e * g y) ∧
      (∀ z : GaloisField p (3 * m),
        (g z - L_row.eval z) ^ 2 = (z ^ (p ^ (k + j)) - z ^ (p ^ j)) ^ 2) ∧
      (e ≡ 1 [MOD p ^ m - 1] →
        ∃ y₀ : GaloisField p (3 * m), y₀ ≠ 0 ∧ ∃ A B : GaloisField p (3 * m), B ≠ 0 ∧
          ∀ c : baseField p m (3 * m), c ≠ 0 →
            g ((c : GaloisField p (3 * m)) * y₀) =
              (c : GaloisField p (3 * m)) * A + (c : GaloisField p (3 * m)) ^ s * B) := by
  let E := GaloisField p (3 * m); let F := baseField p m (3 * m)
  let Tr := relTracePoly E p m (3 * m); have hp : p.Prime := Fact.out
  have hcardF : Nat.card F = p ^ m := natCard_baseField_three_mul hm
  have hM3 : 1 < p ^ (3 * m) - 1 := by
    have : 9 ^ 3 ≤ p ^ (3 * m) := by
      rw [show 3 * m = m * 3 by ring, pow_mul]; exact Nat.pow_le_pow_left hq 3
    omega
  rcases hqm with ⟨d, hd1, hd2, hcop, α, hα, β, hβ, heval⟩
  rw [GaloisField.card p (3 * m) (by positivity)] at hd2 hcop
  obtain ⟨d', _, hd'_mul⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hM3
  have hd'_pos : 0 < d' := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero, Nat.zero_mod] at hd'_mul; exact zero_ne_one hd'_mul
  have hpow_dd' : ∀ z : E, z ^ (d * d') = z := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; rw [zero_pow (Nat.mul_pos hd1 hd'_pos).ne']
    · conv_lhs => rw [← Nat.div_add_mod (d * d') (p ^ (3 * m) - 1)]
      rw [pow_add, pow_mul, gf_pow_card_sub_one_eq_one hm hz, one_pow, one_mul, hd'_mul, pow_one]
  have hpow_inv : ∀ z : E, (z ^ d') ^ d = z := fun z ↦ by rw [← pow_mul, mul_comm d' d, hpow_dd']
  let β' : E := β⁻¹ ^ d'
  have hββ' : β * β' ^ d = 1 := by dsimp only [β']; rw [hpow_inv, mul_inv_cancel₀ hβ]
  have hβ'β : ∀ x : E, β' * (β * x ^ d) ^ d' = x := fun x ↦ by
    dsimp only [β']
    rw [mul_pow, ← mul_assoc, ← mul_pow β⁻¹ β d', inv_mul_cancel₀ hβ, one_pow, one_mul,
      ← pow_mul, hpow_dd']
  let g : E → E := fun z ↦ α⁻¹ * (L_t + Tr ^ s).eval (β' * z ^ d')
  have hdvd_M : (p ^ m - 1) ∣ (p ^ (3 * m) - 1) := by
    rw [show 3 * m = m * 3 by ring, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ m) 1 3
  set e : ℕ := d' % (p ^ m - 1)
  have he_mod : d * e ≡ 1 [MOD p ^ m - 1] := ((Nat.ModEq.refl d).mul (Nat.mod_modEq d' _)).trans
    ((show d * d' ≡ 1 [MOD p ^ (3 * m) - 1] by
      rw [Nat.ModEq, hd'_mul, Nat.mod_eq_of_lt hM3]).of_dvd hdvd_M)
  have he_pos : 1 ≤ e := Nat.pos_of_ne_zero fun he0 ↦ by
    rw [he0, mul_zero, Nat.ModEq, Nat.zero_mod,
      Nat.mod_eq_of_lt (by omega : 1 < p ^ m - 1)] at he_mod; exact zero_ne_one he_mod
  let S : Set E := {y : E | ∃ x : E, Tr.eval x = 0 ∧ y = β * x ^ d}
  have hS_card : Nat.card S = (p ^ m) ^ 2 := by
    have heqv : {x : E | Tr.eval x = 0} ≃ S :=
      { toFun := fun x ↦ ⟨β * x.1 ^ d, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨β' * y.1 ^ d', by obtain ⟨x, hx, hy⟩ := y.2; rwa [hy, hβ'β]⟩
        left_inv := fun x ↦ Subtype.ext (hβ'β x.1)
        right_inv := fun y ↦ Subtype.ext (by
          dsimp only; rw [mul_pow, ← mul_assoc, hββ', one_mul, hpow_inv]) }
    rw [← Nat.card_congr heqv]; exact natCard_ker_relTracePoly hm
  have hpow_u : ∀ u : F, u ≠ 0 → (u : E) ^ (d * e) = (u : E) := fun u hu ↦ by
    have hde1 : 1 ≤ d * e := Nat.mul_pos hd1 he_pos
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hde1).mp he_mod.symm
    rw [show d * e = (p ^ m - 1) * t + 1 by omega, pow_add, pow_mul,
      baseField_pow_sub_one_eq_one hm u hu, one_pow, one_mul, pow_one]
  have hLt_smul : ∀ (c : F) (x : E), L_t.eval ((c : E) * x) = (c : E) * L_t.eval x :=
    fun c x ↦ (hcardF.symm ▸ hLt).eval_smul c x
  have hTr_smul : ∀ (c : F) (x : E), Tr.eval ((c : E) * x) = (c : E) * Tr.eval x :=
    fun c x ↦ (hcardF.symm ▸ isQLinearized_relTracePoly E p m (3 * m)).eval_smul c x
  have hg_S : ∀ x : E, Tr.eval x = 0 → g (β * x ^ d) = α⁻¹ * L_t.eval x := fun x hxTr ↦ by
    dsimp only [g]; rw [hβ'β, eval_add, eval_pow, hxTr, zero_pow hs.ne', add_zero]
  refine ⟨d, e, α, β, g, S, hd1, hd2, hcop, hα, hβ, he_mod, hS_card, heval,
    fun x hx ↦ ⟨x, hx, rfl⟩, hg_S, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨x, hxTr, hx_eq⟩ hy0
    have hx0 : x ≠ 0 := by rintro rfl; apply hy0; rw [hx_eq, zero_pow (by omega), mul_zero]
    rw [hx_eq, hg_S x hxTr]; exact mul_ne_zero (inv_ne_zero hα) (fun h0 ↦ hx0 (hLt_inj x hxTr h0))
  · rintro y ⟨x, hxTr, hx_eq⟩ u hu
    have harg : (u : E) * (β * x ^ d) = β * (((u ^ e : F) : E) * x) ^ d := by
      rw [IntermediateField.coe_pow, mul_pow, ← pow_mul, mul_comm e d, hpow_u u hu]; ring
    have hTr_ue : Tr.eval (((u ^ e : F) : E) * x) = 0 := by rw [hTr_smul (u ^ e) x, hxTr, mul_zero]
    rw [hx_eq, harg, hg_S _ hTr_ue, hg_S x hxTr, hLt_smul (u ^ e) x, IntermediateField.coe_pow]
    ring
  · intro z
    have hrow : g z = L_row.eval z + (z ^ (p ^ k) - z) ^ s' := by
      have h := heval (β' * z ^ d')
      rw [show β * (β' * z ^ d') ^ d = z by rw [mul_pow, ← mul_assoc, hββ', one_mul, hpow_inv]] at h
      simp only [eval_add, eval_pow, eval_sub, eval_X] at h
      dsimp only [g]; rw [eval_add, eval_pow, h, inv_mul_cancel_left₀ hα]
    rw [hrow, add_sub_cancel_left]; set w : E := z ^ (p ^ k) - z
    have hwkj : w ^ (p ^ j) = z ^ (p ^ (k + j)) - z ^ (p ^ j) := by
      dsimp only [w]; rw [sub_pow_char_pow, ← pow_mul, ← pow_add]
    by_cases hw0 : w = 0
    · rw [hw0, zero_pow (by rw [hs'_eq]; exact (Nat.add_pos_right _ (pow_pos hp.pos j)).ne'),
        zero_pow two_ne_zero, ← hwkj, hw0,
        zero_pow (pow_ne_zero j hp.ne_zero), zero_pow two_ne_zero]
    · obtain ⟨t, ht⟩ := (hp.odd_of_ne_two hp2).pow (n := 3 * m)
      have hwM : (w ^ ((p ^ (3 * m) - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm _ 2, show 2 * ((p ^ (3 * m) - 1) / 2) = p ^ (3 * m) - 1 by omega,
          gf_pow_card_sub_one_eq_one hm hw0]
      rw [hs'_eq, pow_add, mul_pow, hwM, one_mul, hwkj]
  · intro he1
    obtain ⟨x₀, hx₀⟩ := FiniteField.trace_surjective (K := F) (L := E) 1
    have hTr0 : Tr.eval x₀ = 1 := by
      rw [eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3) x₀, hx₀, map_one]
    have hx₀0 : x₀ ≠ 0 := fun h0 ↦ by
      rw [h0, (isQLinearized_relTracePoly E p m (3 * m)).eval_zero (by omega : 1 < p ^ m)] at hTr0
      exact zero_ne_one hTr0
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hd'_pos).mp
      (((Nat.mod_modEq d' (p ^ m - 1)).symm.trans he1).symm)
    have hc_pow : ∀ c : F, c ≠ 0 → (c : E) ^ d' = (c : E) := fun c hc ↦ by
      rw [show d' = (p ^ m - 1) * t + 1 by omega, pow_add, pow_mul,
        baseField_pow_sub_one_eq_one hm c hc, one_pow, one_mul, pow_one]
    refine ⟨β * x₀ ^ d, mul_ne_zero hβ (pow_ne_zero d hx₀0), α⁻¹ * L_t.eval x₀, α⁻¹,
      inv_ne_zero hα, fun c hc ↦ ?_⟩
    have harg : β' * ((c : E) * (β * x₀ ^ d)) ^ d' = (c : E) * x₀ := by
      rw [mul_pow, ← mul_assoc, mul_comm β' ((c : E) ^ d'), mul_assoc, hβ'β x₀, hc_pow c hc]
    dsimp only [g]
    rw [harg, eval_add, eval_pow, hLt_smul c x₀, hTr_smul c x₀, hTr0, mul_one, mul_add]; ring

private lemma table3_reduce_to_hard {p m s k j : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 0 < m) (hs : 0 < s) (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L_t L_row : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m))
    (hLt_deg : L_t.natDegree ≤ (p ^ m) ^ 2) (hLt_ne : L_t ≠ 0)
    (hLt_inj : ∀ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 → L_t.eval x = 0 → x = 0)
    (hLrow_p : L_row.IsQLinearized p) (hLrow_q : m ∣ k → L_row.IsQLinearized (p ^ m))
    (hj_dvd : m ∣ k → m ∣ j)
    (hker_row : m ∣ k → Nat.card {y : GaloisField p (3 * m) | L_row.eval y = 0} < (p ^ m) ^ 2)
    (hqm : FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (L_row + (X ^ (p ^ k) - X) ^ ((p ^ (3 * m) - 1) / 2 + p ^ j))) :
    ¬ m ∣ k ∧ ¬ 3 * m ∣ 2 * k ∧ 3 ≤ p ∧ 2 ≤ m ∧ 9 ≤ p ^ m ∧ 0 < k % m ∧ k % m < m := by
  let E := GaloisField p (3 * m); have hp : p.Prime := Fact.out
  have hn3mk : ¬ 3 * m ∣ k := fun ⟨t, ht⟩ ↦ by
    apply not_isQMEquivalent_cubicTrace_table3Rows1To5_of_linearized hm hs hLt hLt_deg hLt_ne
      hpow hLrow_p _ hqm
    refine ⟨0, fun x hne ↦ absurd ?_ hne⟩
    rw [ht, pow_char_pow_mul_eq (pow_card_galoisField_three_mul hm x) t, sub_self]
  have hnmk : ¬ m ∣ k := fun hmk ↦ not_isQMEquivalent_cubicTrace_table3Rows1To5_of_dvd hm hs
    (Nat.add_pos_right _ (pow_pos hp.pos j)) hmk hn3mk
    (not_dvd_sub_one_table3_exp_of_dvd hp2 hm (hj_dvd hmk)) hLt (hLrow_q hmk) hLt_inj
    (hker_row hmk) hqm
  have hn3m2k : ¬ 3 * m ∣ 2 * k := fun ⟨t, ht⟩ ↦ by
    have ht_odd : ¬ 2 ∣ t := fun ⟨u, hu⟩ ↦ hn3mk ⟨u, by rw [hu] at ht; linarith⟩
    obtain ⟨h, hh⟩ := (Nat.prime_two.dvd_mul.mp ⟨k, ht.symm⟩).resolve_right ht_odd
    have hk_eq : k = h * t := by rw [hh] at ht; linarith
    obtain ⟨a, ha⟩ := (hp.odd_of_ne_two hp2).pow (n := h)
    have hexp : (p ^ (3 * m) - 1) / 2 = (p ^ h - 1) * ((p ^ h + 1) / 2) := by
      have hsq : (2 * a + 1) ^ 2 = 2 * (2 * a * (a + 1)) + 1 := by ring
      have hnum : (p ^ h) ^ 2 - 1 = 2 * ((p ^ h - 1) * ((p ^ h + 1) / 2)) := by
        rw [show p ^ h - 1 = 2 * a by omega, show (p ^ h + 1) / 2 = a + 1 by omega, ha]; omega
      rw [hh, mul_comm 2 h, pow_mul, hnum, Nat.mul_div_cancel_left _ (by decide)]
    apply not_isQMEquivalent_cubicTrace_table3Rows1To5_of_linearized hm hs hLt hLt_deg hLt_ne
      hpow hLrow_p _ hqm
    refine ⟨(-1 : E) ^ ((p ^ h + 1) / 2), fun x hne ↦ ?_⟩
    have h2h : ∀ y : E, y ^ (p ^ (2 * h)) = y := fun y ↦ by
      rw [← hh]; exact pow_card_galoisField_three_mul hm y
    have hxk : x ^ (p ^ k) = x ^ (p ^ h) := by
      have hstep : ∀ u : ℕ, x ^ (p ^ (h * (2 * u + 1))) = x ^ (p ^ h) := fun u ↦ by
        induction u with | zero => simp | succ u ih =>
          rw [show h * (2 * (u + 1) + 1) = 2 * h + h * (2 * u + 1) by ring, pow_add, pow_mul,
            h2h, ih]
      rw [hk_eq, show t = 2 * (t / 2) + 1 by omega]; exact hstep (t / 2)
    have hw_neg : (x ^ (p ^ k) - x) ^ (p ^ h) = -(x ^ (p ^ k) - x) := by
      rw [hxk, sub_pow_char_pow, ← pow_mul, ← pow_add, show h + h = 2 * h by ring, h2h]; ring
    have hw_pow : (x ^ (p ^ k) - x) ^ (p ^ h - 1) = -1 := by
      apply mul_right_cancel₀ hne
      rw [← pow_succ, Nat.sub_add_cancel (pow_pos hp.pos h), hw_neg, neg_one_mul]
    rw [hexp, pow_mul, hw_pow]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hm2 : 2 ≤ m := by_contra fun hm1 ↦ hnmk (by rw [show m = 1 by omega]; exact one_dvd k)
  have hq9 : 9 ≤ p ^ m := (show 9 = 3 ^ 2 by norm_num).symm.trans_le
    ((Nat.pow_le_pow_left hp3 2).trans (Nat.pow_le_pow_right hp.pos hm2))
  exact ⟨hnmk, hn3m2k, hp3, hm2, hq9,
    Nat.pos_of_ne_zero (fun h0 ↦ hnmk (Nat.dvd_of_mod_eq_zero h0)), Nat.mod_lt k hm⟩

private lemma dvd_four_mul_pow_sub_one {p m k₁ : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m)
    (hk₁_pos : 0 < k₁) (hk₁_lt : k₁ < m) (hdvd : (p ^ m - 1) ∣ 4 * (p ^ k₁ - 1)) :
    p = 3 ∧ m = 2 ∧ k₁ = 1 := by
  have hk₁_3 : 3 ≤ p ^ k₁ := le_trans hp (Nat.le_self_pow hk₁_pos.ne' p)
  have hle : p ^ m - 1 ≤ 4 * (p ^ k₁ - 1) := Nat.le_of_dvd (by omega) hdvd
  have hk₁_eq : k₁ = m - 1 := by_contra fun hne ↦ by
    have hpow_le : p ^ k₁ ≤ p ^ (m - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpm : 9 * p ^ (m - 2) ≤ p ^ m :=
      (Nat.mul_le_mul_right _ (by nlinarith : 9 ≤ p ^ 2)).trans_eq
        (by rw [← pow_add, show 2 + (m - 2) = m by omega])
    have h1 : 1 ≤ p ^ (m - 2) := Nat.one_le_pow _ _ (by omega); omega
  have hp_eq : p = 3 := by_contra fun hne ↦ by
    have hpm : 4 * p ^ (m - 1) ≤ p ^ m := (Nat.mul_le_mul_right _ (by omega : 4 ≤ p)).trans_eq
      (by rw [← pow_succ', Nat.sub_add_cancel (by omega)])
    rw [hk₁_eq] at hle; have h1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ (by omega); omega
  have hm_eq : m = 2 := by_contra fun hne ↦ by
    set t := p ^ (m - 1)
    have ht9 : 9 ≤ t := by
      dsimp only [t]; rw [hp_eq]
      exact (show 9 = 3 ^ 2 by norm_num).symm.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ m - 1))
    have hpm : p ^ m = 3 * t := by
      dsimp only [t]; rw [← hp_eq, ← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hpm, hk₁_eq] at hdvd; obtain ⟨c, hc⟩ := hdvd; rw [show p ^ (m - 1) = t from rfl] at hc
    rcases Nat.lt_trichotomy c 1 with h0 | rfl | h2
    · rw [show c = 0 by omega, mul_zero] at hc; omega
    · rw [mul_one] at hc; omega
    · have : (3 * t - 1) * 2 ≤ (3 * t - 1) * c := Nat.mul_le_mul_left _ h2; omega
  exact ⟨hp_eq, hm_eq, by omega⟩

private lemma dvd_mul_sub_one_of_modEq {M t a c : ℕ} (ha : 1 ≤ a)
    (h : t * a + c ≡ t + c [MOD M]) : M ∣ t * (a - 1) := by
  have h1 : t * (a - 1) + (t + c) ≡ 0 + (t + c) [MOD M] := by
    rw [Nat.mul_sub_left_distrib, mul_one, show t * a - t + (t + c) = t * a + c by
      have : t ≤ t * a := Nat.le_mul_of_pos_right t ha; omega, zero_add]
    exact h
  exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_right_cancel' (t + c) h1)

private lemma exists_table3_linear_add_k2_zero_diff {p m k j : ℕ} [Fact p.Prime]
    (hk₂ : (2 * k) % m = 0) (hj : j = k ∨ j = 2 * k) (y : GaloisField p (3 * m)) :
    ∃ W₀ W₁ : GaloisField p (3 * m), W₀ ^ 2 = y ^ (2 * p ^ (2 * k)) ∧
      (y ≠ 0 → W₀ ≠ 0 ∧ W₁ ≠ 0) ∧
      ∀ u : baseField p m (3 * m),
        (((u : GaloisField p (3 * m)) * y) ^ (p ^ (k + j)) -
          ((u : GaloisField p (3 * m)) * y) ^ (p ^ j)) ^ 2 =
          ((u : GaloisField p (3 * m)) * W₀ +
            (u : GaloisField p (3 * m)) ^ (p ^ (k % m)) * W₁) ^ 2 := by
  rcases hj with hj | hj
  · refine ⟨y ^ (p ^ (2 * k)), -(y ^ (p ^ k)), by rw [← pow_mul, mul_comm _ 2],
      fun hy ↦ ⟨pow_ne_zero _ hy, neg_ne_zero.mpr (pow_ne_zero _ hy)⟩, fun u ↦ ?_⟩
    rw [hj, mul_pow, mul_pow, ← two_mul, baseField_pow_char_pow_mod u (2 * k), hk₂, pow_zero,
      pow_one, baseField_pow_char_pow_mod u k]; ring
  · refine ⟨y ^ (p ^ (2 * k)), -(y ^ (p ^ (3 * k))), by rw [← pow_mul, mul_comm _ 2],
      fun hy ↦ ⟨pow_ne_zero _ hy, neg_ne_zero.mpr (pow_ne_zero _ hy)⟩, fun u ↦ ?_⟩
    have hk₃ : (3 * k) % m = k % m := by
      rw [show 3 * k = 2 * k + k by ring, Nat.add_mod, hk₂, zero_add, Nat.mod_mod]
    rw [hj, mul_pow, mul_pow, show k + 2 * k = 3 * k by ring, baseField_pow_char_pow_mod u (3 * k),
      hk₃, baseField_pow_char_pow_mod u (2 * k), hk₂, pow_zero, pow_one]; ring

private def table3K2Exp (x pk₁ : ℕ) : Fin 6 → ℕ
  | 0 => 2 * x | 1 => x + pk₁ | 2 => x + 1 | 3 => 2 * pk₁ | 4 => pk₁ + 1 | 5 => 2

private lemma table3_k2_zero_plus_k_modEq {p m x k₁ : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hq3 : 3 ≤ p ^ m) (h1_mod : ¬ p ^ k₁ ≡ 1 [MOD p ^ m - 1])
    (hx1 : ¬ x ≡ 1 [MOD p ^ m - 1]) (hxk : ¬ x ≡ p ^ k₁ [MOD p ^ m - 1])
    {c : Fin 6 → GaloisField p (3 * m)} (hc1 : c 1 ≠ 0)
    (hsum : ∀ u : baseField p m (3 * m), u ≠ 0 →
      ∑ i : Fin 6, c i * (u : GaloisField p (3 * m)) ^ table3K2Exp x (p ^ k₁) i = 0) :
    x + p ^ k₁ ≡ 2 [MOD p ^ m - 1] := by_contra fun h5 ↦ hc1
  (coeff_eq_zero_of_sum_pow_eq_zero hm hq3 Finset.univ c (table3K2Exp x (p ^ k₁)) hsum 1
    (Finset.mem_univ 1) fun i _ hne hmod ↦ by
      fin_cases i <;> dsimp only [table3K2Exp] at hmod
      · exact hxk (Nat.ModEq.add_left_cancel' x (by simpa only [two_mul] using hmod))
      · exact hne rfl
      · exact h1_mod (Nat.ModEq.add_left_cancel' x hmod).symm
      · exact hxk (Nat.ModEq.add_right_cancel' (p ^ k₁) (by simpa only [two_mul] using hmod)).symm
      · exact hx1 (Nat.ModEq.add_right_cancel' (p ^ k₁)
          (by rwa [add_comm (p ^ k₁) 1] at hmod)).symm
      · exact h5 hmod.symm)

private lemma table3_linear_add_k2_zero_contradiction {p m s k j : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : 3 ≤ p) (hm : 0 < m) (hm2 : 2 ≤ m) (hs : 0 < s)
    (hk₁_pos : 0 < k % m) (hk₁_lt : k % m < m) (hk₂ : (2 * k) % m = 0) (hn3m2k : ¬ 3 * m ∣ 2 * k)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (hj : j = k ∨ j = 2 * k) {L_row : (GaloisField p (3 * m))[X]}
    (σ : GaloisField p (3 * m)) (hσ : σ ^ 2 = 1)
    (hLrow : ∀ z : GaloisField p (3 * m), L_row.eval z = σ * (z ^ (p ^ k) + z))
    {e : ℕ} {g : GaloisField p (3 * m) → GaloisField p (3 * m)}
    {S : Set (GaloisField p (3 * m))} (hS : Nat.card S = (p ^ m) ^ 2)
    (hg_nz : ∀ y ∈ S, y ≠ 0 → g y ≠ 0)
    (hg_hom : ∀ y ∈ S, ∀ u : baseField p m (3 * m), u ≠ 0 →
      g ((u : GaloisField p (3 * m)) * y) = (u : GaloisField p (3 * m)) ^ e * g y)
    (hg_sq : ∀ z : GaloisField p (3 * m),
      (g z - L_row.eval z) ^ 2 = (z ^ (p ^ (k + j)) - z ^ (p ^ j)) ^ 2)
    (hg_lift : e ≡ 1 [MOD p ^ m - 1] →
      ∃ y₀ : GaloisField p (3 * m), y₀ ≠ 0 ∧ ∃ A B : GaloisField p (3 * m), B ≠ 0 ∧
        ∀ c : baseField p m (3 * m), c ≠ 0 →
          g ((c : GaloisField p (3 * m)) * y₀) =
            (c : GaloisField p (3 * m)) * A + (c : GaloisField p (3 * m)) ^ s * B) : False := by
  let E := GaloisField p (3 * m); let F := baseField p m (3 * m)
  set k₁ := k % m; set M := p ^ m - 1; have hp : p.Prime := Fact.out
  have hq3 : 3 ≤ p ^ m := le_trans hp3 (Nat.le_self_pow hm.ne' p)
  have h2_ne : (2 : E) ≠ 0 := two_ne_zero_gf hp2
  have hσ_ne : σ ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero] at hσ; exact zero_ne_one hσ
  have hpk1 : 1 ≤ p ^ k₁ := Nat.one_le_pow _ _ hp.pos
  obtain ⟨h1_mod, h2_dvd, h3_dvd⟩ := not_modEq_pow_sub_one_cases hp3 hm2 hk₁_pos hk₁_lt
  by_cases he1 : e ≡ 1 [MOD M]
  · obtain ⟨y₀, hy₀, A, B, hB, hg_c⟩ := hg_lift he1
    obtain ⟨W₀, W₁, _, hWnz, hW_eq⟩ := exists_table3_linear_add_k2_zero_diff hk₂ hj y₀
    set Y₀ : E := A - σ * y₀; set Y₁ : E := -σ * y₀ ^ (p ^ k)
    let cL : Fin 6 → E
      | 0 => B ^ 2 | 1 => 2 * B * Y₁ | 2 => 2 * B * Y₀
      | 3 => Y₁ ^ 2 - W₁ ^ 2 | 4 => 2 * (Y₀ * Y₁ - W₀ * W₁) | 5 => Y₀ ^ 2 - W₀ ^ 2
    have hsumL : ∀ c : F, c ≠ 0 →
        ∑ i : Fin 6, cL i * (c : E) ^ table3K2Exp s (p ^ k₁) i = 0 := fun c hc ↦ by
      have hsq := hg_sq ((c : E) * y₀)
      rw [hg_c c hc, hLrow, mul_pow, baseField_pow_char_pow_mod c k, hW_eq c] at hsq
      rw [Fin.sum_univ_six]; dsimp only [cL, table3K2Exp]
      simp only [pow_add, pow_one, pow_two_mul_eq]; linear_combination hsq
    have hc1 : cL 1 ≠ 0 := mul_ne_zero (mul_ne_zero h2_ne hB)
      (mul_ne_zero (neg_ne_zero.mpr hσ_ne) (pow_ne_zero _ hy₀))
    have hc24 : cL 2 = 0 → cL 4 ≠ 0 := fun h2 ↦ by
      have hY0 : Y₀ = 0 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero h2_ne hB)
      dsimp only [cL]; rw [hY0, zero_mul, zero_sub, mul_neg]
      exact neg_ne_zero.mpr (mul_ne_zero h2_ne (mul_ne_zero (hWnz hy₀).1 (hWnz hy₀).2))
    have hs1 : ¬ s ≡ 1 [MOD M] := not_modEq_pow_of_not_add_pow hm hs hpow 0
    have hsk : ¬ s ≡ p ^ k₁ [MOD M] := not_modEq_pow_of_not_add_pow hm hs hpow k₁
    have hs_plus_k := table3_k2_zero_plus_k_modEq hm hq3 h1_mod hs1 hsk hc1 hsumL
    have h2s_add : 2 * s + 2 * p ^ k₁ ≡ 4 [MOD M] := by
      rw [show 2 * s + 2 * p ^ k₁ = 2 * (s + p ^ k₁) by ring]; exact hs_plus_k.mul_left 2
    have h2s_k : 2 * s ≡ 2 * p ^ k₁ [MOD M] := by_contra fun h3 ↦ pow_ne_zero 2 hB
      (coeff_eq_zero_of_sum_pow_eq_zero hm hq3 Finset.univ cL (table3K2Exp s (p ^ k₁)) hsumL 0
        (Finset.mem_univ 0) fun i _ hne hmod ↦ by
          fin_cases i <;> dsimp only [table3K2Exp] at hmod
          · exact hne rfl
          · exact hsk (Nat.ModEq.add_left_cancel' s (by simpa only [two_mul] using hmod.symm))
          · exact hs1 (Nat.ModEq.add_left_cancel' s (by simpa only [two_mul] using hmod.symm))
          · exact h3 hmod.symm
          · exact h3_dvd (dvd_mul_sub_one_of_modEq (c := 1) hpk1 (by
              rw [show 3 * p ^ k₁ + 1 = (p ^ k₁ + 1) + 2 * p ^ k₁ by ring,
                show (3 + 1 : ℕ) = 4 by rfl]
              exact (hmod.add_right (2 * p ^ k₁)).trans h2s_add))
          · exact h2_dvd (dvd_mul_sub_one_of_modEq (c := 2) hpk1 (by
              rw [show 2 * p ^ k₁ + 2 = 2 + 2 * p ^ k₁ by ring, show (2 + 2 : ℕ) = 4 by rfl]
              exact (hmod.add_right (2 * p ^ k₁)).trans h2s_add)))
    have h4_dvd : M ∣ 4 * (p ^ k₁ - 1) := dvd_mul_sub_one_of_modEq (c := 0) hpk1 (by
      rw [add_zero, add_zero, show 4 * p ^ k₁ = 2 * p ^ k₁ + 2 * p ^ k₁ by ring]
      exact (h2s_k.symm.add_right (2 * p ^ k₁)).trans h2s_add)
    obtain ⟨hp3', hm2', hk₁1⟩ := dvd_four_mul_pow_sub_one hp3 hm2 hk₁_pos hk₁_lt h4_dvd
    have hM8 : M = 8 := by dsimp only [M]; rw [hp3', hm2']; norm_num
    have hpk3 : p ^ k₁ = 3 := by rw [hp3', hk₁1, pow_one]
    have hs8 : s % 8 = 7 := by
      have h' : (s + p ^ k₁) % M = 2 % M := hs_plus_k
      dsimp only [M] at h'; rw [hpk3, hp3', hm2'] at h'; omega
    have haL_mod : ∀ i : Fin 6, table3K2Exp s (p ^ k₁) i % 8 =
        (![6, 2, 0, 6, 4, 2] : Fin 6 → ℕ) i := fun i ↦ by
      fin_cases i <;> dsimp only [table3K2Exp] <;>
        [rw [Nat.mul_mod, hs8]; rw [hpk3, Nat.add_mod, hs8]; rw [Nat.add_mod, hs8];
          rw [hpk3]; rw [hpk3]; skip] <;> norm_num
    have hkill : ∀ j ∈ ({2, 4} : Finset (Fin 6)), cL j = 0 := fun j hj ↦
      coeff_eq_zero_of_sum_pow_eq_zero hm hq3 Finset.univ cL (table3K2Exp s (p ^ k₁)) hsumL j
        (Finset.mem_univ j) fun i _ hne hmod ↦ by
          change table3K2Exp s (p ^ k₁) i % M = table3K2Exp s (p ^ k₁) j % M at hmod
          rw [hM8, haL_mod i, haL_mod j] at hmod
          fin_cases hj <;> fin_cases i <;> first | exact absurd rfl hne | (dsimp at hmod; omega)
    exact hc24 (hkill 2 (by decide)) (hkill 4 (by decide))
  · obtain ⟨y, hyS, hy2, hy0⟩ :=
      exists_mem_qmImage_sq_ne hm (Nat.dvd_of_mod_eq_zero hk₂) hn3m2k S hS hp3
    obtain ⟨W₀, W₁, hW0_sq, _, hW_eq⟩ := exists_table3_linear_add_k2_zero_diff hk₂ hj y
    have hgy0 : g y ≠ 0 := hg_nz y hyS hy0
    let cS : Fin 6 → E
      | 0 => (g y) ^ 2 | 1 => -(2 * σ * g y * y ^ (p ^ k)) | 2 => -(2 * σ * g y * y)
      | 3 => y ^ (2 * p ^ k) - W₁ ^ 2 | 4 => 2 * (y ^ (p ^ k + 1) - W₀ * W₁) | 5 => y ^ 2 - W₀ ^ 2
    have hsumS : ∀ u : F, u ≠ 0 →
        ∑ i : Fin 6, cS i * (u : E) ^ table3K2Exp e (p ^ k₁) i = 0 := fun u hu ↦ by
      have hsq := hg_sq ((u : E) * y)
      rw [hg_hom y hyS u hu, hLrow, mul_pow, baseField_pow_char_pow_mod u k,
        sq_sub_mul_of_sq_eq_one hσ, hW_eq u] at hsq
      rw [Fin.sum_univ_six]; dsimp only [cS, table3K2Exp]
      simp only [pow_add, pow_one, pow_two_mul_eq]; linear_combination hsq
    by_cases hek : e ≡ p ^ k₁ [MOD M]
    · apply sub_ne_zero.mpr (hW0_sq ▸ hy2 : y ^ 2 ≠ W₀ ^ 2)
      exact coeff_eq_zero_of_sum_pow_eq_zero hm hq3 Finset.univ cS (table3K2Exp e (p ^ k₁)) hsumS 5
        (Finset.mem_univ 5) fun i _ hne hmod ↦ by
          fin_cases i <;> dsimp only [table3K2Exp] at hmod
          · exact h2_dvd (dvd_mul_sub_one_of_modEq (c := 0) hpk1
              (by simpa [two_mul] using (hek.symm.mul_left 2).trans hmod))
          · exact h2_dvd (dvd_mul_sub_one_of_modEq (c := 0) hpk1
              (by simpa [two_mul] using (hek.symm.add_right (p ^ k₁)).trans hmod))
          · exact h1_mod (Nat.ModEq.add_right_cancel' 1 ((hek.symm.add_right 1).trans hmod))
          · exact h2_dvd (dvd_mul_sub_one_of_modEq (c := 0) hpk1 (by simpa using hmod))
          · exact h1_mod (Nat.ModEq.add_right_cancel' 1 hmod)
          · exact hne rfl
    · have hc1S : cS 1 ≠ 0 := neg_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h2_ne hσ_ne) hgy0) (pow_ne_zero _ hy0))
      have hc2S : cS 2 ≠ 0 := neg_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h2_ne hσ_ne) hgy0) hy0)
      have hep := table3_k2_zero_plus_k_modEq hm hq3 h1_mod he1 hek hc1S hsumS
      have he1' : e + 1 ≡ 2 * p ^ k₁ [MOD M] := by_contra fun h3 ↦ hc2S
        (coeff_eq_zero_of_sum_pow_eq_zero hm hq3 Finset.univ cS (table3K2Exp e (p ^ k₁)) hsumS 2
          (Finset.mem_univ 2) fun i _ hne hmod ↦ by
            fin_cases i <;> dsimp only [table3K2Exp] at hmod
            · exact he1 (Nat.ModEq.add_left_cancel' e (by simpa only [two_mul] using hmod))
            · exact h1_mod (Nat.ModEq.add_left_cancel' e hmod)
            · exact hne rfl
            · exact h3 hmod.symm
            · exact hek (Nat.ModEq.add_right_cancel' 1 hmod).symm
            · exact he1 (Nat.ModEq.add_right_cancel' 1 hmod).symm)
      exact h3_dvd (dvd_mul_sub_one_of_modEq (c := 0) hpk1 (by
        rw [add_zero, add_zero, show 3 * p ^ k₁ = 2 * p ^ k₁ + p ^ k₁ by ring,
          show (3 : ℕ) = 2 + 1 by ring]
        exact (he1'.symm.add_right (p ^ k₁)).trans
          (by rw [show e + 1 + p ^ k₁ = e + p ^ k₁ + 1 by ring]; exact hep.add_right 1)))

private lemma sum_univ_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]; simp [add_assoc]

end AllKEngines

/-! ### 3. Full All-$k$ Table 3 (Rows 1–5) QM-Inequivalence Theorems -/

section FullAllKTable3

private lemma row1_eq_mod_of_mul_eq_zero {p m e a b : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hq3 : 3 ≤ p ^ m) {A B : GaloisField p (3 * m)} (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A ≠ B)
    (hab : ¬ a ≡ b [MOD p ^ m - 1])
    (hprod : ∀ u : baseField p m (3 * m), u ≠ 0 →
      ((u : GaloisField p (3 * m)) ^ e * A - (u : GaloisField p (3 * m)) ^ a * A) *
      ((u : GaloisField p (3 * m)) ^ e * A - (u : GaloisField p (3 * m)) ^ b * B) = 0) :
    e ≡ a [MOD p ^ m - 1] := by
  let E := GaloisField p (3 * m); let F := baseField p m (3 * m); set M := p ^ m - 1
  by_contra hnea
  have hprod' : ∀ u : F, u ≠ 0 →
      ((u : E) ^ e - (u : E) ^ a) * ((u : E) ^ e * A - (u : E) ^ b * B) = 0 := fun u hu ↦ by
    have hfac : A * (((u : E) ^ e - (u : E) ^ a) * ((u : E) ^ e * A - (u : E) ^ b * B)) = 0 := by
      linear_combination hprod u hu
    exact (mul_eq_zero.mp hfac).resolve_left hA
  by_cases heb : e ≡ b [MOD M]
  · let c2 : Fin 2 → E | 0 => A - B | 1 => -(A - B)
    let a2 : Fin 2 → ℕ | 0 => 2 * b | 1 => a + b
    have hsum2 : ∀ u : F, u ≠ 0 → ∑ i : Fin 2, c2 i * (u : E) ^ a2 i = 0 := fun u hu ↦ by
      have h0 := hprod' u hu
      rw [baseField_pow_mod hm u hu e, heb, ← baseField_pow_mod hm u hu b] at h0
      rw [Fin.sum_univ_two]; dsimp only [c2, a2]; rw [two_mul, pow_add, pow_add]
      linear_combination h0
    exact hAB (sub_eq_zero.mp (coeff_eq_zero_of_sum_pow_eq_zero hm hq3 Finset.univ c2 a2 hsum2 0
      (Finset.mem_univ 0) fun i _ hne hmod ↦ by
        fin_cases i <;> dsimp only [a2] at hmod
        · exact hne rfl
        · exact hab (Nat.ModEq.add_right_cancel' b (by simpa only [two_mul] using hmod))))
  · let c4 : Fin 4 → E | 0 => A | 1 => -B | 2 => -A | 3 => B
    let a4 : Fin 4 → ℕ | 0 => 2 * e | 1 => e + b | 2 => e + a | 3 => a + b
    have hsum4 : ∀ u : F, u ≠ 0 → ∑ i : Fin 4, c4 i * (u : E) ^ a4 i = 0 := fun u hu ↦ by
      rw [Fin.sum_univ_four]; dsimp only [c4, a4]
      simp only [two_mul, pow_add]; linear_combination hprod' u hu
    exact hB (neg_eq_zero.mp (coeff_eq_zero_of_sum_pow_eq_zero hm hq3 Finset.univ c4 a4 hsum4 1
      (Finset.mem_univ 1) fun i _ hne hmod ↦ by
        fin_cases i <;> dsimp only [a4] at hmod
        · exact heb (Nat.ModEq.add_left_cancel' e (by simpa only [two_mul] using hmod))
        · exact hne rfl
        · exact hab (Nat.ModEq.add_left_cancel' e hmod)
        · exact hnea (Nat.ModEq.add_right_cancel' b hmod).symm))

/-- Full all-$k$ quadratic-monomial inequivalence of $L_t + \mathrm{Tr}_m^{3m}(X)^s$ against
`table3Row1Poly p m k ((p ^ (3 * m) + 1) / 2)` for any odd prime $p$, $0 < m$, non-additive
exponent $s > 0$, $(p^m)$-linearized $L_t$ of degree $\le (p^m)^2$ injective on
$\ker(\mathrm{Tr}_m^{3m})$, and any $k \in \mathbb{N}$. -/
theorem not_isQMEquivalent_cubicTrace_table3Row1 {p m s k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L_t : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m))
    (hLt_deg : L_t.natDegree ≤ (p ^ m) ^ 2) (hLt_ne : L_t ≠ 0)
    (hLt_inj : ∀ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 → L_t.eval x = 0 → x = 0) :
    ¬ FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (table3Row1Poly p m k ((p ^ (3 * m) + 1) / 2)) := by
  intro hqm; let E := GaloisField p (3 * m); let F := baseField p m (3 * m)
  let Tr := relTracePoly E p m (3 * m); have hp : p.Prime := Fact.out
  obtain ⟨t, ht⟩ := (hp.odd_of_ne_two hp2).pow (n := 3 * m)
  have hexp : (p ^ (3 * m) + 1) / 2 = (p ^ (3 * m) - 1) / 2 + p ^ 0 := by rw [ht, pow_zero]; omega
  rw [table3Row1Poly_def, hexp] at hqm
  obtain ⟨hnm, _, hp3, hm2, hq9, hk₁_pos, hk₁_lt⟩ := table3_reduce_to_hard hp2 hm hs hpow hLt
    hLt_deg hLt_ne hLt_inj ((Polynomial.IsQLinearized.X_pow p k).add (Polynomial.IsQLinearized.X p))
    (fun hmk ↦ isQLinearized_X_pow_add_X_q hmk) (fun _ ↦ dvd_zero m)
    (fun hmk ↦ card_ker_X_pow_add_X_lt hp2 hm hmk) hqm
  obtain ⟨d, e, α, β, g, S, hd1, hd2, hcop, hα, hβ, he_mod, hS_card, heval, hS_mem, hker_eval, _,
    hg_hom, hg_sq, _⟩ := exists_qm_witness hp2 hm hs hq9 hLt hLt_inj rfl hqm
  have h2_ne : (2 : E) ≠ 0 := two_ne_zero_gf hp2; have hq3 : 3 ≤ p ^ m := by omega
  have hg_cases : ∀ z : E, g z = 2 * z ^ (p ^ k) ∨ g z = 2 * z := fun z ↦ by
    have h1 := hg_sq z
    simp only [eval_add, eval_X_pow, eval_X, pow_zero, pow_one, add_zero] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> [left; right] <;> linear_combination h
  have hy₁_ex : ∃ y₁ ∈ S, y₁ ^ (p ^ k) ≠ y₁ := by_contra fun hall ↦ by
    push Not at hall
    have hsub : S ⊆ {y : E | y ^ (p ^ k) - y = 0} := fun y hy ↦ by
      rw [Set.mem_ofPred_eq, hall y hy, sub_self]
    have hle := Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    rw [hS_card, card_ker_pow_sub_local hm, ← pow_mul] at hle
    have hle_exp : m * 2 ≤ Nat.gcd k (3 * m) := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    obtain ⟨q₀, hq₀⟩ := Nat.gcd_dvd_right k (3 * m)
    have hq₀1 : q₀ = 1 := by
      have : 0 < q₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq₀; omega
      nlinarith
    exact hnm (dvd_trans (dvd_mul_left m 3)
      (by rw [hq₀, hq₀1, mul_one]; exact Nat.gcd_dvd_left k (3 * m)))
  obtain ⟨y₁, hy₁S, hy₁_ne⟩ := hy₁_ex
  set k₁ := k % m; set M := p ^ m - 1
  obtain ⟨h1_mod, _, _⟩ := not_modEq_pow_sub_one_cases hp3 hm2 hk₁_pos hk₁_lt
  have hprod_id : ∀ y ∈ S, ∀ u : F, u ≠ 0 →
      ((u : E) ^ e * g y - 2 * (u : E) ^ (p ^ k₁) * y ^ (p ^ k)) *
        ((u : E) ^ e * g y - 2 * (u : E) ^ 1 * y) = 0 := fun y hyS u hu ↦ by
    rcases hg_cases ((u : E) * y) with h | h <;> rw [hg_hom y hyS u hu] at h
    · rw [show (u : E) ^ e * g y - 2 * (u : E) ^ (p ^ k₁) * y ^ (p ^ k) = 0 by
        rw [mul_pow, baseField_pow_char_pow_mod u k] at h; linear_combination h, zero_mul]
    · rw [show (u : E) ^ e * g y - 2 * (u : E) ^ 1 * y = 0 by
        rw [pow_one]; linear_combination h, mul_zero]
  have himp_k : ∀ y ∈ S, y ^ (p ^ k) ≠ y → g y = 2 * y ^ (p ^ k) → e ≡ p ^ k₁ [MOD M] :=
    fun y hyS hy_ne hgy ↦ by
      have hy0 : y ≠ 0 := fun h0 ↦ hy_ne (by rw [h0, zero_pow (pow_ne_zero k hp.ne_zero)])
      refine row1_eq_mod_of_mul_eq_zero hm hq3 (pow_ne_zero _ hy0) hy0 hy_ne h1_mod fun u hu ↦ ?_
      have h0 := hprod_id y hyS u hu; rw [hgy] at h0
      have hfac : (2 * 2 : E) * (((u : E) ^ e * y ^ (p ^ k) - (u : E) ^ (p ^ k₁) * y ^ (p ^ k)) *
          ((u : E) ^ e * y ^ (p ^ k) - (u : E) ^ 1 * y)) = 0 := by linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h2_ne h2_ne)
  have himp_1 : ∀ y ∈ S, y ^ (p ^ k) ≠ y → g y = 2 * y → e ≡ 1 [MOD M] :=
    fun y hyS hy_ne hgy ↦ by
      have hy0 : y ≠ 0 := fun h0 ↦ hy_ne (by rw [h0, zero_pow (pow_ne_zero k hp.ne_zero)])
      refine row1_eq_mod_of_mul_eq_zero hm hq3 hy0 (pow_ne_zero _ hy0) hy_ne.symm
        (fun h ↦ h1_mod h.symm) fun u hu ↦ ?_
      have h0 := hprod_id y hyS u hu; rw [hgy] at h0
      have hfac : (2 * 2 : E) * (((u : E) ^ e * y - (u : E) ^ 1 * y) *
          ((u : E) ^ e * y - (u : E) ^ (p ^ k₁) * y ^ (p ^ k))) = 0 := by linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h2_ne h2_ne)
  have hfinish : ∀ j : ℕ, e ≡ p ^ (j % m) [MOD M] →
      (∀ y ∈ S, g y = 2 * y ^ (p ^ j)) → False := fun j hej hall ↦ by
    set M₃ := p ^ (3 * m) - 1; set r := (d * p ^ j) % M₃
    have hM_eq : M₃ = (p ^ m) ^ 3 - 1 := by dsimp only [M₃]; rw [← pow_mul, mul_comm m 3]
    have hM_lt : 1 < M₃ := by
      have : 2 ^ 3 ≤ p ^ (3 * m) :=
        (Nat.pow_le_pow_left hp.two_le 3).trans (Nat.pow_le_pow_right hp.pos (by omega))
      omega
    have hcop_p : p.Coprime M₃ := hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hp.not_dvd_one
      ((Nat.dvd_add_right hdvd).mp ((by omega : M₃ + 1 = p ^ (3 * m)) ▸ dvd_pow_self p (by omega)))
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ absurd
      (Nat.le_of_dvd zero_lt_one ((hcop.symm.mul_right (hcop_p.symm.pow_right j)).gcd_eq_one ▸
        Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mod_eq_zero hr0))) (by omega)
    have hr_lt : r < (p ^ m) ^ 3 - 1 := hM_eq ▸ Nat.mod_lt _ (by omega)
    have hq_mod : p ^ m ≡ 1 [MOD M] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p ^ m)).mpr dvd_rfl).symm
    have hpj_mod : p ^ j ≡ p ^ (j % m) [MOD M] := by
      conv_lhs => rw [← Nat.div_add_mod j m, pow_add, pow_mul]
      simpa only [one_pow, one_mul] using (hq_mod.pow (j / m)).mul_right (p ^ (j % m))
    have hdvd_M : M ∣ M₃ := by
      rw [hM_eq]; simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ m) 1 3
    have hrmod : r ≡ 1 [MOD M] := ((Nat.mod_modEq (d * p ^ j) M₃).of_dvd hdvd_M).trans
      (((Nat.ModEq.refl d).mul hpj_mod).trans (((Nat.ModEq.refl d).mul hej.symm).trans he_mod))
    have hC : 2 * α * β ^ (p ^ j) ≠ 0 := mul_ne_zero (mul_ne_zero h2_ne hα) (pow_ne_zero _ hβ)
    have hLt_r : ∀ x : E, Tr.eval x = 0 → L_t.eval x = (2 * α * β ^ (p ^ j)) * x ^ r :=
      fun x hxTr ↦ by
        have h1 := hker_eval x hxTr
        rw [hall (β * x ^ d) (hS_mem x hxTr), mul_pow, ← pow_mul] at h1
        have hpow_r : x ^ (d * p ^ j) = x ^ r := by
          by_cases hx0 : x = 0
          · rw [hx0, zero_pow (Nat.mul_pos hd1 (pow_pos hp.pos j)).ne', zero_pow (by omega : r ≠ 0)]
          · conv_lhs => rw [← Nat.div_add_mod (d * p ^ j) M₃]
            rw [pow_add, pow_mul, gf_pow_card_sub_one_eq_one hm hx0, one_pow, one_mul]
        rw [hpow_r] at h1
        calc L_t.eval x = α * (α⁻¹ * L_t.eval x) := (mul_inv_cancel_left₀ hα _).symm
          _ = 2 * α * β ^ (p ^ j) * x ^ r := by rw [← h1]; ring
    have hmem :=
      mem_pow_base_of_eval_eq_mul_pow_on_ker_trace hm hr1 hr_lt hrmod hLt hLt_deg hC hLt_r
    obtain ⟨t, ht⟩ : ∃ t : ℕ, r = p ^ t := by
      rcases hmem with hr | hr | hr
      · exact ⟨0, by rw [hr, pow_zero]⟩
      · exact ⟨m, hr⟩
      · exact ⟨2 * m, by rw [hr, ← pow_mul, mul_comm m 2]⟩
    have hsum_d : (Nat.digits p d).sum = 1 := by
      rw [← sum_digits_pow_mul_mod_eq hp.one_lt (Nat.mul_pos (by decide) hm)
        (by omega : d < M₃) j, show (p ^ j * d) % M₃ = p ^ t by rw [mul_comm]; exact ht]
      exact (sum_digits_eq_one_iff_exists_pow hp (pow_pos hp.pos t)).mpr ⟨t, rfl⟩
    obtain ⟨i, hi⟩ := (sum_digits_eq_one_iff_exists_pow hp hd1).mp hsum_d
    exact not_isLinearlyEquivalent_cubicTrace_table3Row1 hp2 hm hs hpow hLt
      (FiniteField.isLinearlyEquivalent_of_eval_eq_mul_pow_ringChar hα hβ i fun x ↦ by
        rw [ringChar_galoisField_three_mul, ← hi]
        simpa only [table3Row1Poly_def, hexp] using heval x)
  rcases hg_cases y₁ with hgy₁ | hgy₁
  · have hek := himp_k y₁ hy₁S hy₁_ne hgy₁
    refine hfinish k hek fun y hyS ↦ ?_
    by_cases hy_ne : y ^ (p ^ k) = y <;> rcases hg_cases y with h | h
    · exact h
    · rw [h, hy_ne]
    · exact h
    · exact False.elim (h1_mod (hek.symm.trans (himp_1 y hyS hy_ne h)))
  · have he1 := himp_1 y₁ hy₁S hy₁_ne hgy₁
    refine hfinish 0 (by simpa only [Nat.zero_mod, pow_zero] using he1) fun y hyS ↦ ?_
    rw [pow_zero, pow_one]
    by_cases hy_ne : y ^ (p ^ k) = y <;> rcases hg_cases y with h | h
    · rw [h, hy_ne]
    · exact h
    · exact False.elim (h1_mod ((himp_k y hyS hy_ne h).symm.trans he1))
    · exact h

/-- Full all-$k$ quadratic-monomial inequivalence of $L_t + \mathrm{Tr}_m^{3m}(X)^s$ against
`table3Row2Poly p m k ((p ^ (3 * m) - 1) / 2 + p ^ k)` for any odd prime $p$, $0 < m$, non-additive
exponent $s > 0$, $(p^m)$-linearized $L_t$ of degree $\le (p^m)^2$ injective on
$\ker(\mathrm{Tr}_m^{3m})$, and any $k \in \mathbb{N}$. -/
theorem not_isQMEquivalent_cubicTrace_table3Row2 {p m s k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L_t : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m))
    (hLt_deg : L_t.natDegree ≤ (p ^ m) ^ 2) (hLt_ne : L_t ≠ 0)
    (hLt_inj : ∀ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 → L_t.eval x = 0 → x = 0) :
    ¬ FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (table3Row2Poly p m k ((p ^ (3 * m) - 1) / 2 + p ^ k)) := by
  intro hqm; rw [table3Row2Poly_def] at hqm
  let E := GaloisField p (3 * m); let F := baseField p m (3 * m); have hp : p.Prime := Fact.out
  obtain ⟨hnm, hn3m2k, hp3, hm2, hq9, hk₁_pos, hk₁_lt⟩ := table3_reduce_to_hard hp2 hm hs hpow hLt
    hLt_deg hLt_ne hLt_inj (Polynomial.IsQLinearized.X p)
    (fun _ ↦ Polynomial.IsQLinearized.X (p ^ m)) id (fun _ ↦ by
      have hq3 : 3 ≤ p ^ m := le_trans (by have := hp.two_le; omega) (Nat.le_self_pow hm.ne' p)
      rw [show {y : E | (X : E[X]).eval y = 0} = {0} by ext y; simp, Nat.card_unique]
      nlinarith [hq3]) hqm
  obtain ⟨_, e, _, _, g, S, _, _, _, _, _, _, hS_card, _, _, _, _, hg_hom, hg_sq, _⟩ :=
    exists_qm_witness hp2 hm hs hq9 hLt hLt_inj rfl hqm
  have h2_ne : (2 : E) ≠ 0 := two_ne_zero_gf hp2
  set k₁ := k % m; set k₂ := (2 * k) % m
  by_cases hk₂ : k₂ = 0
  · obtain ⟨y, hyS, hy2, hy0⟩ :=
      exists_mem_qmImage_sq_ne hm (Nat.dvd_of_mod_eq_zero hk₂) hn3m2k S hS_card hp3
    let v : Fin 2 → ℕ | 0 => 0 | 1 => k₁
    let c : Fin 5 → E
      | 0 => (g y) ^ 2 | 1 => -(2 * y * g y) | 2 => -(y ^ (2 * p ^ k))
      | 3 => 2 * y ^ (p ^ (2 * k) + p ^ k) | 4 => y ^ 2 - y ^ (2 * p ^ (2 * k))
    let a : Fin 5 → ℕ | 0 => 2 * e | 1 => e + 1 | 2 => 2 * p ^ k₁ | 3 => p ^ k₁ + 1 | 4 => 2
    let pair : Fin 5 → Fin 2 × Fin 2
      | 0 => (0, 0) | 1 => (0, 0) | 2 => (1, 1) | 3 => (1, 0) | 4 => (0, 0)
    have hsum : ∀ u : F, u ≠ 0 → ∑ i : Fin 5, c i * (u : E) ^ a i = 0 := fun u hu ↦ by
      have hsq := hg_sq ((u : E) * y)
      rw [hg_hom y hyS u hu, eval_X, show k + k = 2 * k by ring, mul_pow, mul_pow,
        baseField_pow_char_pow_mod u k, baseField_pow_char_pow_mod u (2 * k),
        show (2 * k) % m = 0 from hk₂, pow_zero, pow_one] at hsq
      rw [Fin.sum_univ_five]; dsimp only [c, a]
      simp only [pow_add, pow_one, pow_two_mul_eq]; linear_combination hsq
    exact contradiction_of_pair_sum_eq_zero hm hp3 hm2 v (fun i ↦ by fin_cases i <;> omega)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> dsimp only [v] at h <;>
        first | rfl | exact absurd h (by omega))
      c a pair {2, 3, 4} {0, 1} (by decide)
      (fun i hi ↦ by fin_cases i <;> first | exact absurd hi (by decide) |
        (dsimp only [a, v, pair]; (try simp only [pow_zero]); first | done | ring))
      (by decide) hsum (by decide) fun j hj ↦ by
        fin_cases hj <;> first | exact neg_ne_zero.mpr (pow_ne_zero _ hy0) |
          exact mul_ne_zero h2_ne (pow_ne_zero _ hy0) | exact sub_ne_zero.mpr hy2
  · obtain ⟨y, hyS, hy0⟩ := exists_ne_zero_mem_qmImage (by omega : 3 ≤ p ^ m) S hS_card
    obtain ⟨hv_lt, hv_inj⟩ := mod_triple_lt_and_inj hm hnm hk₂
    let v : Fin 3 → ℕ | 0 => 0 | 1 => k₁ | 2 => k₂
    let c : Fin 6 → E
      | 0 => (g y) ^ 2 | 1 => -(2 * y * g y) | 2 => y ^ 2
      | 3 => -(y ^ (2 * p ^ k)) | 4 => -(y ^ (2 * p ^ (2 * k))) | 5 => 2 * y ^ (p ^ (2 * k) + p ^ k)
    let a : Fin 6 → ℕ
      | 0 => 2 * e | 1 => e + 1 | 2 => 2 | 3 => 2 * p ^ k₁ | 4 => 2 * p ^ k₂ | 5 => p ^ k₁ + p ^ k₂
    let pair : Fin 6 → Fin 3 × Fin 3
      | 0 => (0, 0) | 1 => (0, 0) | 2 => (0, 0) | 3 => (1, 1) | 4 => (2, 2) | 5 => (1, 2)
    have hsum : ∀ u : F, u ≠ 0 → ∑ i : Fin 6, c i * (u : E) ^ a i = 0 := fun u hu ↦ by
      have hsq := hg_sq ((u : E) * y)
      rw [hg_hom y hyS u hu, eval_X, show k + k = 2 * k by ring, mul_pow, mul_pow,
        baseField_pow_char_pow_mod u k, baseField_pow_char_pow_mod u (2 * k)] at hsq
      rw [Fin.sum_univ_six]; dsimp only [c, a]
      simp only [pow_add, pow_one, pow_two_mul_eq]; linear_combination hsq
    exact contradiction_of_pair_sum_eq_zero hm hp3 hm2 v hv_lt hv_inj c a pair {2, 3, 4, 5} {0, 1}
      (by decide) (fun i hi ↦ by fin_cases i <;> first | exact absurd hi (by decide) |
        (dsimp only [a, v, pair]; (try simp only [pow_zero]); first | done | ring))
      (by decide) hsum (by decide) fun j hj ↦ by
        fin_cases hj <;> first | exact pow_ne_zero 2 hy0 |
          exact neg_ne_zero.mpr (pow_ne_zero _ hy0) | exact mul_ne_zero h2_ne (pow_ne_zero _ hy0)

/-- Full all-$k$ quadratic-monomial inequivalence of $L_t + \mathrm{Tr}_m^{3m}(X)^s$ against
`table3Row3Poly m k ((3 ^ (3 * m) - 1) / 2 + 3 ^ k)` over $\mathbb{F}_{3^{3m}}$ for any $0 < m$,
non-additive exponent $s > 0$, $(3^m)$-linearized $L_t$ of degree $\le (3^m)^2$ injective on
$\ker(\mathrm{Tr}_m^{3m})$, and any $k \in \mathbb{N}$. -/
theorem not_isQMEquivalent_cubicTrace_table3Row3 {m s k : ℕ}
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField 3 m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L_t : (GaloisField 3 (3 * m))[X]} (hLt : L_t.IsQLinearized (3 ^ m))
    (hLt_deg : L_t.natDegree ≤ (3 ^ m) ^ 2) (hLt_ne : L_t ≠ 0)
    (hLt_inj : ∀ x : GaloisField 3 (3 * m),
      (relTracePoly (GaloisField 3 (3 * m)) 3 m (3 * m)).eval x = 0 → L_t.eval x = 0 → x = 0) :
    ¬ FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField 3 (3 * m)) 3 m (3 * m)) ^ s)
      (table3Row3Poly m k ((3 ^ (3 * m) - 1) / 2 + 3 ^ k)) := by
  intro hqm; rw [table3Row3Poly_def] at hqm
  let E := GaloisField 3 (3 * m); let F := baseField 3 m (3 * m)
  obtain ⟨hnm, hn3m2k, hp3, hm2, hq9, hk₁_pos, hk₁_lt⟩ := table3_reduce_to_hard (by decide) hm hs
    hpow hLt hLt_deg hLt_ne hLt_inj
    ((Polynomial.IsQLinearized.X_pow 3 k).add (Polynomial.IsQLinearized.X 3))
    (fun hmk ↦ isQLinearized_X_pow_add_X_q hmk) id
    (fun hmk ↦ card_ker_X_pow_add_X_lt (by decide) hm hmk) hqm
  obtain ⟨_, e, _, _, g, S, _, _, _, _, _, _, hS_card, _, _, _, hg_nz, hg_hom, hg_sq, hg_lift⟩ :=
    exists_qm_witness (by decide) hm hs hq9 hLt hLt_inj rfl hqm
  set k₁ := k % m; set k₂ := (2 * k) % m
  by_cases hk₂ : k₂ = 0
  · exact table3_linear_add_k2_zero_contradiction (by decide) hp3 hm hm2 hs hk₁_pos hk₁_lt hk₂
      hn3m2k hpow (Or.inl rfl) 1 (by norm_num : (1 : E) ^ 2 = 1)
      (fun z ↦ by simp only [eval_add, eval_X_pow, eval_X, one_mul]) hS_card hg_nz hg_hom hg_sq
      hg_lift
  · have h2_ne : (2 : E) ≠ 0 := two_ne_zero_gf (by decide)
    obtain ⟨y, hyS, hy0⟩ := exists_ne_zero_mem_qmImage (by omega : 3 ≤ 3 ^ m) S hS_card
    obtain ⟨hv_lt, hv_inj⟩ := mod_triple_lt_and_inj hm hnm hk₂
    let v : Fin 3 → ℕ | 0 => 0 | 1 => k₁ | 2 => k₂
    let c : Fin 7 → E
      | 0 => (g y) ^ 2 | 1 => -(2 * g y * y ^ (3 ^ k)) | 2 => -(2 * g y * y) | 3 => y ^ 2
      | 4 => 2 * y ^ (3 ^ k + 1) | 5 => -(y ^ (2 * 3 ^ (2 * k)))
      | 6 => 2 * y ^ (3 ^ (2 * k) + 3 ^ k)
    let a : Fin 7 → ℕ
      | 0 => 2 * e | 1 => e + 3 ^ k₁ | 2 => e + 1 | 3 => 2
      | 4 => 3 ^ k₁ + 1 | 5 => 2 * 3 ^ k₂ | 6 => 3 ^ k₁ + 3 ^ k₂
    let pair : Fin 7 → Fin 3 × Fin 3
      | 0 => (0, 0) | 1 => (0, 0) | 2 => (0, 0) | 3 => (0, 0)
      | 4 => (1, 0) | 5 => (2, 2) | 6 => (1, 2)
    have hsum : ∀ u : F, u ≠ 0 → ∑ i : Fin 7, c i * (u : E) ^ a i = 0 := fun u hu ↦ by
      have hsq := hg_sq ((u : E) * y)
      rw [hg_hom y hyS u hu, eval_add, eval_X_pow, eval_X, show k + k = 2 * k by ring, mul_pow,
        mul_pow, baseField_pow_char_pow_mod u k, baseField_pow_char_pow_mod u (2 * k)] at hsq
      rw [Fin.sum_univ_seven]; dsimp only [c, a]
      simp only [pow_add, pow_one, pow_two_mul_eq]; linear_combination hsq
    exact contradiction_of_pair_sum_eq_zero hm hp3 hm2 v hv_lt hv_inj c a pair {3, 4, 5, 6}
      {0, 1, 2} (by decide) (fun i hi ↦ by fin_cases i <;> first | exact absurd hi (by decide) |
        (dsimp only [a, v, pair]; (try simp only [pow_zero]); first | done | ring))
      (by decide) hsum (by decide) fun j hj ↦ by
        fin_cases hj <;> first | exact pow_ne_zero 2 hy0 |
          exact mul_ne_zero h2_ne (pow_ne_zero _ hy0) | exact neg_ne_zero.mpr (pow_ne_zero _ hy0)

private lemma not_isQMEquivalent_table3Row45_aux {p m s k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L_t L_row : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m))
    (hLt_deg : L_t.natDegree ≤ (p ^ m) ^ 2) (hLt_ne : L_t ≠ 0)
    (hLt_inj : ∀ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 → L_t.eval x = 0 → x = 0)
    (σ : GaloisField p (3 * m)) (hσ : σ ^ 2 = 1)
    (hLrow_p : L_row.IsQLinearized p) (hLrow_q : m ∣ k → L_row.IsQLinearized (p ^ m))
    (hLrow_eval : ∀ z : GaloisField p (3 * m), L_row.eval z = σ * (z ^ (p ^ k) + z))
    (hker_row : m ∣ k → Nat.card {y : GaloisField p (3 * m) | L_row.eval y = 0} < (p ^ m) ^ 2) :
    ¬ FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (L_row + (X ^ (p ^ k) - X) ^ ((p ^ (3 * m) - 1) / 2 + p ^ (2 * k))) := by
  intro hqm; let E := GaloisField p (3 * m); let F := baseField p m (3 * m)
  obtain ⟨hnm, hn3m2k, hp3, hm2, hq9, hk₁_pos, hk₁_lt⟩ := table3_reduce_to_hard hp2 hm hs hpow hLt
    hLt_deg hLt_ne hLt_inj hLrow_p hLrow_q (fun hmk ↦ dvd_mul_of_dvd_right hmk 2) hker_row hqm
  obtain ⟨_, e, _, _, g, S, _, _, _, _, _, _, hS_card, _, _, _, hg_nz, hg_hom, hg_sq, hg_lift⟩ :=
    exists_qm_witness hp2 hm hs hq9 hLt hLt_inj rfl hqm
  set k₁ := k % m; set k₂ := (2 * k) % m; set k₃ := (3 * k) % m
  by_cases hk₂ : k₂ = 0
  · exact table3_linear_add_k2_zero_contradiction hp2 hp3 hm hm2 hs hk₁_pos hk₁_lt hk₂
      hn3m2k hpow (Or.inr rfl) σ hσ hLrow_eval hS_card hg_nz hg_hom hg_sq hg_lift
  · have h2_ne : (2 : E) ≠ 0 := two_ne_zero_gf hp2
    obtain ⟨y, hyS, hy0⟩ := exists_ne_zero_mem_qmImage (by omega : 3 ≤ p ^ m) S hS_card
    obtain ⟨hv3_lt, hv3_inj⟩ := mod_triple_lt_and_inj hm hnm hk₂
    let c : Fin 9 → E
      | 0 => (g y) ^ 2 | 1 => -(2 * σ * g y * y ^ (p ^ k)) | 2 => -(2 * σ * g y * y)
      | 3 => y ^ 2 | 4 => y ^ (2 * p ^ k) | 5 => 2 * y ^ (p ^ k + 1)
      | 6 => -(y ^ (2 * p ^ (2 * k))) | 7 => -(y ^ (2 * p ^ (3 * k)))
      | 8 => 2 * y ^ (p ^ (3 * k) + p ^ (2 * k))
    let a : Fin 9 → ℕ
      | 0 => 2 * e | 1 => e + p ^ k₁ | 2 => e + 1 | 3 => 2 | 4 => 2 * p ^ k₁
      | 5 => p ^ k₁ + 1 | 6 => 2 * p ^ k₂ | 7 => 2 * p ^ k₃ | 8 => p ^ k₃ + p ^ k₂
    have hsum : ∀ u : F, u ≠ 0 → ∑ i : Fin 9, c i * (u : E) ^ a i = 0 := fun u hu ↦ by
      have hsq := hg_sq ((u : E) * y)
      rw [hg_hom y hyS u hu, hLrow_eval, show k + 2 * k = 3 * k by ring, mul_pow, mul_pow,
        mul_pow, baseField_pow_char_pow_mod u k, baseField_pow_char_pow_mod u (2 * k),
        baseField_pow_char_pow_mod u (3 * k), sq_sub_mul_of_sq_eq_one hσ] at hsq
      rw [sum_univ_nine]; dsimp only [c, a]
      simp only [pow_add, pow_one, pow_two_mul_eq]; linear_combination hsq
    by_cases hk₃ : k₃ = 0
    · let v : Fin 3 → ℕ | 0 => 0 | 1 => k₁ | 2 => k₂
      let pair : Fin 9 → Fin 3 × Fin 3
        | 0 => (0, 0) | 1 => (0, 0) | 2 => (0, 0) | 3 => (0, 0) | 4 => (1, 1)
        | 5 => (1, 0) | 6 => (2, 2) | 7 => (0, 0) | 8 => (0, 2)
      exact contradiction_of_pair_sum_eq_zero hm hp3 hm2 v hv3_lt hv3_inj c a pair
        {4, 5, 6, 8} {0, 1, 2} (by decide)
        (fun i hi ↦ by fin_cases i <;> first | exact absurd hi (by decide) |
          (dsimp only [a, v, pair]; (try rw [hk₃]); (try simp only [pow_zero]);
            first | done | ring))
        (by decide) hsum (by decide) fun j hj ↦ by
          fin_cases hj <;> first | exact pow_ne_zero _ hy0 |
            exact mul_ne_zero h2_ne (pow_ne_zero _ hy0) | exact neg_ne_zero.mpr (pow_ne_zero _ hy0)
    · have hk₁₂ : k₁ ≠ k₂ := fun heq ↦ absurd (hv3_inj (a₁ := 1) (a₂ := 2) heq) (by decide)
      have hk₁₃ : k₁ ≠ k₃ := fun heq ↦ hk₂ (by
        have h1 := Nat.div_add_mod k m; have h3 := Nat.div_add_mod (3 * k) m
        change m * (k / m) + k₁ = k at h1; change m * (3 * k / m) + k₃ = 3 * k at h3
        rw [← heq] at h3
        exact Nat.mod_eq_zero_of_dvd ⟨3 * k / m - k / m, by rw [Nat.mul_sub_left_distrib]; omega⟩)
      have hk₂₃ : k₂ ≠ k₃ := fun heq ↦ hnm (by
        have h2 := Nat.div_add_mod (2 * k) m; have h3 := Nat.div_add_mod (3 * k) m
        change m * (2 * k / m) + k₂ = 2 * k at h2; change m * (3 * k / m) + k₃ = 3 * k at h3
        rw [← heq] at h3
        exact ⟨3 * k / m - 2 * k / m, by rw [Nat.mul_sub_left_distrib]; omega⟩)
      let v : Fin 4 → ℕ | 0 => 0 | 1 => k₁ | 2 => k₂ | 3 => k₃
      let pair : Fin 9 → Fin 4 × Fin 4
        | 0 => (0, 0) | 1 => (0, 0) | 2 => (0, 0) | 3 => (0, 0) | 4 => (1, 1)
        | 5 => (1, 0) | 6 => (2, 2) | 7 => (3, 3) | 8 => (3, 2)
      exact contradiction_of_pair_sum_eq_zero hm hp3 hm2 v
        (fun i ↦ by fin_cases i <;> dsimp only [v] <;>
          [exact hm; exact hk₁_lt; exact Nat.mod_lt _ hm; exact Nat.mod_lt _ hm])
        (fun i j h ↦ by fin_cases i <;> fin_cases j <;> dsimp only [v] at h <;>
          first | rfl | exact absurd h (by omega))
        c a pair {3, 4, 5, 6} {0, 1, 2} (by decide)
        (fun i hi ↦ by fin_cases i <;> first | exact absurd hi (by decide) |
          (dsimp only [a, v, pair]; (try simp only [pow_zero]); first | done | ring))
        (by decide) hsum (by decide) fun j hj ↦ by
          fin_cases hj <;> first | exact pow_ne_zero 2 hy0 | exact pow_ne_zero _ hy0 |
            exact mul_ne_zero h2_ne (pow_ne_zero _ hy0) | exact neg_ne_zero.mpr (pow_ne_zero _ hy0)

/-- Full all-$k$ quadratic-monomial inequivalence of $L_t + \mathrm{Tr}_m^{3m}(X)^s$ against
`table3Row4Poly p m k ((p ^ (3 * m) - 1) / 2 + p ^ (2 * k))` for any odd prime $p$, $0 < m$,
non-additive exponent $s > 0$, $(p^m)$-linearized $L_t$ of degree $\le (p^m)^2$ injective on
$\ker(\mathrm{Tr}_m^{3m})$, and any $k \in \mathbb{N}$. -/
theorem not_isQMEquivalent_cubicTrace_table3Row4 {p m s k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L_t : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m))
    (hLt_deg : L_t.natDegree ≤ (p ^ m) ^ 2) (hLt_ne : L_t ≠ 0)
    (hLt_inj : ∀ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 → L_t.eval x = 0 → x = 0) :
    ¬ FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (table3Row4Poly p m k ((p ^ (3 * m) - 1) / 2 + p ^ (2 * k))) := by
  rw [table3Row4Poly_def]
  exact not_isQMEquivalent_table3Row45_aux hp2 hm hs hpow hLt hLt_deg hLt_ne hLt_inj 1
    (by norm_num : (1 : GaloisField p (3 * m)) ^ 2 = 1)
    ((Polynomial.IsQLinearized.X_pow p k).add (Polynomial.IsQLinearized.X p))
    (fun hmk ↦ isQLinearized_X_pow_add_X_q hmk)
    (fun z ↦ by simp only [eval_add, eval_X_pow, eval_X, one_mul])
    (fun hmk ↦ card_ker_X_pow_add_X_lt hp2 hm hmk)

/-- Full all-$k$ quadratic-monomial inequivalence of $L_t + \mathrm{Tr}_m^{3m}(X)^s$ against
`table3Row5Poly p m k ((p ^ (3 * m) - 1) / 2 + p ^ (2 * k))` for any odd prime $p$, $0 < m$,
non-additive exponent $s > 0$, $(p^m)$-linearized $L_t$ of degree $\le (p^m)^2$ injective on
$\ker(\mathrm{Tr}_m^{3m})$, and any $k \in \mathbb{N}$. -/
theorem not_isQMEquivalent_cubicTrace_table3Row5 {p m s k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L_t : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m))
    (hLt_deg : L_t.natDegree ≤ (p ^ m) ^ 2) (hLt_ne : L_t ≠ 0)
    (hLt_inj : ∀ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 → L_t.eval x = 0 → x = 0) :
    ¬ FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (table3Row5Poly p m k ((p ^ (3 * m) - 1) / 2 + p ^ (2 * k))) := by
  rw [table3Row5Poly_def]
  exact not_isQMEquivalent_table3Row45_aux hp2 hm hs hpow hLt hLt_deg hLt_ne hLt_inj (-1)
    (by norm_num : (-1 : GaloisField p (3 * m)) ^ 2 = 1)
    (((Polynomial.IsQLinearized.X_pow p k).add (Polynomial.IsQLinearized.X p)).neg)
    (fun hmk ↦ (isQLinearized_X_pow_add_X_q hmk).neg)
    (fun z ↦ by simp only [eval_neg, eval_add, eval_X_pow, eval_X, neg_one_mul])
    (fun hmk ↦ card_ker_pow_add_self_lt hp2 hm hmk fun y ↦ by
      simp only [eval_neg, eval_add, eval_X_pow, eval_X, neg_eq_zero])

end FullAllKTable3

end Papers.arxiv_2407_12688
