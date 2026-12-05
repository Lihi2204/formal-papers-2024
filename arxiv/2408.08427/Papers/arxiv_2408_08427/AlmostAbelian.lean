module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iulia Cătălina Pleşca, Marius Tărnăuceanu,
   "Almost abelian numbers", arXiv:2408.08427, https://arxiv.org/abs/2408.08427. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08427.Defs

import PaperLib.GroupTheory.FiniteAbelian.AutomorphismBound
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Papers.arxiv_2408_08427.AutomorphismSplitting
import Papers.arxiv_2408_08427.SemidirectConstructions

/-!
# Characterization of Almost Abelian Numbers

This module formalizes Theorem 2.1, Corollary 2.2, and Corollary 2.3 of Iulia Cătălina Pleşca and
Marius Tărnăuceanu, "Almost abelian numbers" (`arXiv:2408.08427`), under standard Lean axioms,
giving the prime-factorization characterization of almost abelian numbers, even almost abelian
numbers, and square-free almost abelian numbers.

## Main declarations

- `Papers.arxiv_2408_08427.sit1Factorization_or_sit2PrimeFactorization_imp_cubefree`,
  `sit1Factorization_or_sit2PrimeFactorization_imp_two_le_card_primeFactors`: cube-freeness and
  prime-factor lower bound from (1.1) or repaired (2.1).
- `Papers.arxiv_2408_08427.isAlmostAbelianNumber_iff_sit1_or_sit2Prime`: repaired Theorem 2.1
  characterizing `IsAlmostAbelianNumber.{u} n` as
  `Sit1Factorization n ∨ Sit2PrimeFactorization n` (including the condition $p_i \nmid p_j - 1$
  used in the paper's proof; see `README.md#formalization-notes` and `ErrataWitnesses.lean` for
  the counterexample $n = 18$ to the literal printed form of (2.1)).
- `Papers.arxiv_2408_08427.isAlmostAbelianNumber_iff_of_minFac_eq_two`,
  `isAlmostAbelianNumber_iff_of_two_mem_primeFactors`: Corollary 2.2 on even almost abelian
  numbers.
- `Papers.arxiv_2408_08427.isAlmostAbelianNumber_iff_of_squarefree`: Corollary 2.3 on
  square-free almost abelian numbers.
- `Papers.arxiv_2408_08427.isAlmostAbelianNumber_six`, `isAlmostAbelianNumber_seventyFive`,
  `isAlmostAbelianNumber_oneHundredFive`: concrete examples verifying intended-domain non-vacuity.

## Source correspondence

- `paper_Bull._Aust..tex` (`arXiv:2408.08427v1`):
  - Theorem 2.1 (L146-271): `isAlmostAbelianNumber_iff_sit1_or_sit2Prime`.
  - Corollary 2.2 (L272-274): `isAlmostAbelianNumber_iff_of_minFac_eq_two`,
    `isAlmostAbelianNumber_iff_of_two_mem_primeFactors`.
  - Corollary 2.3 (L275-277): `isAlmostAbelianNumber_iff_of_squarefree`.
-/

public section

namespace Papers.arxiv_2408_08427

universe u

/-! ### 1. Basic structural consequences and arithmetic/automorphism helpers -/

private lemma ne_of_prime_dvd_sub_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q - 1) :
    p ≠ q := (ne_of_dvd_pow_sub_one hq hp (le_refl 1) (by simpa using h)).symm

/-- Any integer satisfying `(sit1)` or repaired `(sit2')` is cube-free. -/
theorem sit1Factorization_or_sit2PrimeFactorization_imp_cubefree {n : ℕ}
    (h : Sit1Factorization n ∨ Sit2PrimeFactorization n) : n.Cubefree := by
  rw [cubefree_iff_pos_and_factorization_le_two]; rcases h with h1 | h2
  · rw [sit1Factorization_iff] at h1; exact ⟨h1.1, fun p hp ↦ (h1.2.1 p hp).le.trans (by decide)⟩
  · obtain ⟨hn, j, _, hj2, hrest, _⟩ := sit2PrimeFactorization_iff.mp h2; exact ⟨hn, fun p hp ↦ by
      by_cases hpj : p = j <;> [exact hpj ▸ hj2.le; exact (hrest p hp hpj).le.trans (by decide)]⟩

/-- Any integer satisfying `(sit1)` or repaired `(sit2')` has at least two distinct prime
factors. -/
theorem sit1Factorization_or_sit2PrimeFactorization_imp_two_le_card_primeFactors {n : ℕ}
    (h : Sit1Factorization n ∨ Sit2PrimeFactorization n) : 2 ≤ n.primeFactors.card := by
  rcases h with h1 | h2
  · obtain ⟨_, _, ⟨p, q⟩, ⟨hp, hq, hdvd⟩, _⟩ := sit1Factorization_iff.mp h1
    exact Finset.one_lt_card.mpr ⟨p, hp, q, hq, ne_of_prime_dvd_sub_one
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hdvd⟩
  · obtain ⟨_, j, hj, _, _, i, hi, hij, _⟩ := sit2PrimeFactorization_iff.mp h2
    exact Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij⟩

private lemma sq_sub_one_eq {j : ℕ} (hj : 1 ≤ j) : j ^ 2 - 1 = (j - 1) * (j + 1) := by
  zify [hj, Nat.one_le_pow 2 j hj]; ring

private lemma natCard_zmod (m : ℕ) [NeZero m] : Nat.card (Multiplicative (ZMod m)) = m := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private lemma pow_natCard_eq_one {H : Type*} [Group H] {k : ℕ} (hk : Nat.card H ∣ k) (x : H) :
    x ^ k = 1 := by obtain ⟨c, rfl⟩ := hk; rw [pow_mul, pow_card_eq_one', one_pow]

private noncomputable def zmodEquivOfCard {C : Type*} [Group C] (hcyc : IsCyclic C) {k : ℕ}
    (hk : Nat.card C = k) : C ≃* Multiplicative (ZMod k) :=
  (zmodCyclicMulEquiv hcyc).symm.trans (ZMod.ringEquivCongr hk).toAddEquiv.toMultiplicative

private noncomputable def zmodProdEquiv {a b : ℕ} (hcop : a.Coprime b) :
    Multiplicative (ZMod a) × Multiplicative (ZMod b) ≃* Multiplicative (ZMod (a * b)) :=
  (MulEquiv.prodMultiplicative (ZMod a) (ZMod b)).symm.trans
    (AddEquiv.toMultiplicative (ZMod.chineseRemainder hcop).toAddEquiv).symm

private lemma isMulCommutative_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [IsMulCommutative G₁] (e : G₁ ≃* G₂) : IsMulCommutative G₂ :=
  ⟨⟨fun a b ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩

private lemma transportSemidirect {V₁ V₀ Q₁ Q₀ : Type*} [Group V₁] [Group V₀] [Group Q₁]
    [Group Q₀] (eV : V₁ ≃* V₀) (eQ : Q₁ ≃* Q₀) (φ : Q₁ →* MulAut V₁) :
    ∃ ψ : Q₀ →* MulAut V₀, Nonempty ((V₁ ⋊[φ] Q₁) ≃* (V₀ ⋊[ψ] Q₀)) :=
  ⟨(MulAut.congr eV).toMonoidHom.comp (φ.comp eQ.symm.toMonoidHom),
    ⟨semidirectProductCongr eV eQ fun _ _ ↦ by simp [MulAut.congr_apply]⟩⟩

private lemma natCard_fp_prod {j d i m : ℕ} [Fact j.Prime] [Fact i.Prime] (hd : 1 ≤ d)
    (hdiv : i ∣ j ^ d - 1) [NeZero m] :
    Nat.card (FieldPrimeSemidirect j d i hd hdiv × Multiplicative (ZMod m)) = j ^ d * i * m := by
  rw [Nat.card_prod, natCard_fieldPrimeSemidirect, natCard_zmod]

private lemma not_comm_fp_prod {j d i : ℕ} (B : Type*) [Group B] [Fact j.Prime] [Fact i.Prime]
    (hd : 1 ≤ d) (hdiv : i ∣ j ^ d - 1) :
    ¬ IsMulCommutative (FieldPrimeSemidirect j d i hd hdiv × B) :=
  not_isMulCommutative_prod_left (not_isMulCommutative_fieldPrimeSemidirect j d i hd hdiv)

private lemma not_comm_fp_action {j d i : ℕ} [Fact j.Prime] [Fact i.Prime] (hd : 1 ≤ d)
    (hdiv : i ∣ j ^ d - 1) : ¬ IsMulCommutative (Multiplicative (GaloisField j d) ⋊[
      fieldPrimeAction j d i hd hdiv] Multiplicative (ZMod i)) := fun _ ↦
  not_isMulCommutative_fieldPrimeSemidirect j d i hd hdiv
    (isMulCommutative_of_mulEquiv (fieldPrimeSemidirectEquiv j d i hd hdiv).symm)

private lemma pow_dvd_of_mulEquiv_fp_prod {K : Type*} [Group K] {j d i m k : ℕ}
    [Fact j.Prime] [Fact i.Prime] (hd : 1 ≤ d) (hdiv : i ∣ j ^ d - 1) [NeZero m]
    (hm : m ∣ i * k) (e : K × Multiplicative (ZMod k) ≃*
      FieldPrimeSemidirect j d i hd hdiv × Multiplicative (ZMod m)) (x : K) :
    orderOf x ∣ j * i * k := by
  have heq : e ((x, (1 : Multiplicative (ZMod k))) ^ (j * i * k)) = e 1 := by
    rw [map_pow, map_one]; refine Prod.ext ?_ ?_
    · change (e (x, 1)).1 ^ (j * i * k) = 1
      rw [pow_mul, pow_mul_eq_one_fieldPrimeSemidirect, one_pow]
    · change (e (x, 1)).2 ^ (j * i * k) = 1; rw [mul_assoc, mul_comm j (i * k), pow_mul,
        pow_natCard_eq_one (by rw [natCard_zmod]; exact hm) (e (x, 1)).2, one_pow]
  exact orderOf_dvd_of_pow_eq_one <| by
    simpa [Prod.pow_fst] using congrArg Prod.fst (e.injective heq)

private lemma not_dvd_div_of_cubefree {n k p m : ℕ} (hcf : n.Cubefree) (hp : p.Prime)
    (hmul : k * p ^ 2 * m = n) : ¬ (p ∣ m) := fun hpm ↦ (Nat.cubefree_iff.mp hcf p hp) <| by
  rw [← hmul, mul_assoc, show p ^ 3 = p ^ 2 * p by ring]
  exact dvd_mul_of_dvd_right (mul_dvd_mul_left (p ^ 2) hpm) k

private lemma primePow_mul_prime_dvd {n j d i : ℕ} (hn : 0 < n) (hj : j.Prime) (hi : i.Prime)
    (hij : i ≠ j) (hd : d ≤ n.factorization j) (hi_mem : i ∈ n.primeFactors) :
    j ^ d * i ∣ n ∧ 0 < n / (j ^ d * i) := by
  have hdvd : j ^ d * i ∣ n := (((Nat.coprime_primes hj hi).mpr hij.symm).pow_left d
    |>.mul_dvd_of_dvd_of_dvd ((hj.pow_dvd_iff_le_factorization hn.ne').mpr hd)
      (Nat.dvd_of_mem_primeFactors hi_mem))
  have hmul := Nat.mul_div_cancel' hdvd
  exact ⟨hdvd, Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega⟩

private lemma not_isCyclic_zmod_prod_self {p : ℕ} (hp : p.Prime) :
    ¬ IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod p)) := fun _ ↦ by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator
    (α := Multiplicative (ZMod p) × Multiplicative (ZMod p))
  have hord : orderOf g = p ^ 2 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_prod, natCard_zmod, sq]
  have hpow : g ^ p = 1 := Prod.ext
    (Multiplicative.toAdd.injective (by simp)) (Multiplicative.toAdd.injective (by simp))
  exact absurd ((Nat.pow_le_pow_iff_right hp.one_lt).mp ((Nat.le_of_dvd hp.pos
    (hord ▸ orderOf_dvd_of_pow_eq_one hpow)).trans (by simp : p ≤ p ^ 1))) (by omega)

private lemma not_dvd_card_mulAut_fieldPrimeSemidirect {j d i p₁ : ℕ}
    [Fact j.Prime] [Fact i.Prime] (hp₁ : p₁.Prime) (hd : 1 ≤ d) (hd12 : d = 1 ∨ d = 2)
    (hdiv : i ∣ j ^ d - 1) (hp₁j : p₁ ≠ j) (hndvd_j_sub : ¬ (p₁ ∣ j - 1))
    (hndvd_j_add : d = 2 → ¬ (p₁ ∣ j + 1)) (hndvd_i_sub : ¬ (p₁ ∣ i - 1)) :
    ¬ (p₁ ∣ Nat.card (MulAut (FieldPrimeSemidirect j d i hd hdiv))) := by
  have hj : j.Prime := Fact.out; have hi : i.Prime := Fact.out; have : NeZero i := ⟨hi.ne_zero⟩
  have hcardV := natCard_multiplicative_galoisField j d hd; have hcardQ := natCard_zmod i
  have hcop : Nat.Coprime (Nat.card (Multiplicative (GaloisField j d)))
      (Nat.card (Multiplicative (ZMod i))) := by rw [hcardV, hcardQ]; exact
    ((Nat.coprime_primes hj hi).mpr (ne_of_dvd_pow_sub_one hj hi hd hdiv)).pow_left d
  have hnot_AutV : ¬ (p₁ ∣ Nat.card (MulAut (Multiplicative (GaloisField j d)))) := by
    rcases hd12 with rfl | rfl
    · have : NeZero j := ⟨hj.ne_zero⟩
      rw [Nat.card_congr (MulAut.congr (mulEquivOfPrimeCardEq (by rw [hcardV, pow_one])
        (natCard_zmod j))).toEquiv]
      exact not_dvd_card_mulAut_zmod_of_squarefree hj.pos hj.squarefree hp₁ fun q hq ↦
        (Finset.mem_singleton.mp (hj.primeFactors ▸ hq)) ▸ hndvd_j_sub
    · rcases nonempty_mulEquiv_of_comm_prime_sq_mul_squarefree hj Nat.one_pos squarefree_one
          (Nat.coprime_one_right j) (by simpa using hcardV) with ⟨⟨eC⟩⟩ | ⟨⟨eP⟩⟩
      · exact absurd (isCyclic_of_surjective eC.symm eC.symm.surjective)
          (not_isCyclic_multiplicative_galoisField (by decide))
      · rw [Nat.card_congr (MulAut.congr (eP.trans MulEquiv.prodUnique)).toEquiv]
        exact not_dvd_card_mulAut_zmod_prod_prime hj hp₁ hp₁j hndvd_j_sub (hndvd_j_add rfl)
  have : Finite (Multiplicative (GaloisField j d)) :=
    Nat.finite_of_card_ne_zero (hcardV ▸ (pow_pos hj.pos d).ne')
  have : Finite (Multiplicative (ZMod i)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardQ]; exact hi.ne_zero)
  rw [Nat.card_congr (MulAut.congr (fieldPrimeSemidirectEquiv j d i hd hdiv)).toEquiv]
  exact not_dvd_card_mulAut_semidirect (fieldPrimeAction j d i hd hdiv) hp₁ hcop
    (fun hdvd ↦ hp₁j ((hj.dvd_iff_eq hp₁.ne_one).mp (hp₁.dvd_of_dvd_pow (hcardV ▸ hdvd))).symm)
    hnot_AutV (not_dvd_card_mulAut_zmod_of_squarefree hi.pos hi.squarefree hp₁ fun q hq ↦
      (Finset.mem_singleton.mp (hi.primeFactors ▸ hq)) ▸ hndvd_i_sub)

private lemma not_dvd_card_mulAut_zmod_prime_sq_mul {j m p₁ : ℕ} (hj : j.Prime) (hm : 0 < m)
    (hsq : Squarefree m) (hcop : j.Coprime m) (hp₁ : p₁.Prime) (hp₁j : p₁ ≠ j)
    (hndvd_j : ¬ (p₁ ∣ j - 1)) (hall_m : ∀ q ∈ m.primeFactors, ¬ (p₁ ∣ q - 1)) :
    ¬ (p₁ ∣ Nat.card (MulAut (Multiplicative (ZMod (j ^ 2 * m))))) := by
  have : NeZero (j ^ 2 * m) := ⟨(mul_pos (pow_pos hj.pos 2) hm).ne'⟩; have : NeZero m := ⟨hm.ne'⟩
  rw [IsCyclic.card_mulAut, natCard_zmod, Nat.totient_mul (hcop.pow_left 2),
    Nat.totient_prime_pow hj (by decide : 0 < 2), pow_one]
  refine hp₁.not_dvd_mul (hp₁.not_dvd_mul (fun hjp ↦
    hp₁j ((hj.dvd_iff_eq hp₁.ne_one).mp hjp).symm) hndvd_j) ?_
  have hc := not_dvd_card_mulAut_zmod_of_squarefree hm hsq hp₁ hall_m
  rwa [IsCyclic.card_mulAut, natCard_zmod] at hc

private lemma squarefree_div_of_factorization_eq_one {n k : ℕ} (hn : 0 < n) {j : ℕ}
    (hj : j.Prime) (hrest : ∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1)
    (hk : k ∣ n) (hkj : j ^ n.factorization j ∣ k) : Squarefree (n / k) ∧ j.Coprime (n / k) := by
  set m := n / k; have hkm : k * m = n := Nat.mul_div_cancel' hk
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hkm; omega
  have hj_ndvd : ¬ (j ∣ m) := fun hjm ↦ by
    have := (hj.pow_dvd_iff_le_factorization hn.ne').mp
      (by rw [pow_succ, ← hkm]; exact mul_dvd_mul hkj hjm); omega
  refine ⟨(squarefree_iff_forall_factorization_eq_one hm_pos).mpr fun q hq ↦ ?_,
    hj.coprime_iff_not_dvd.mpr hj_ndvd⟩
  have hq_p := Nat.prime_of_mem_primeFactors hq; have hq_dvd := Nat.dvd_of_mem_primeFactors hq
  have hle := (Nat.factorization_le_iff_dvd hm_pos.ne' hn.ne').mpr
    ⟨k, hkm.symm.trans (mul_comm k m)⟩ q
  have hpos := hq_p.factorization_pos_of_dvd hm_pos.ne' hq_dvd
  have h1 := hrest q (Nat.mem_primeFactors.mpr ⟨hq_p, hq_dvd.trans
    ⟨k, hkm.symm.trans (mul_comm k m)⟩, hn.ne'⟩) (fun hqj ↦ hj_ndvd (hqj ▸ hq_dvd))
  omega

private lemma mem_primeFactors_div_of_ne {n p₁ q : ℕ} (hp₁ : p₁.Prime) (hnn' : p₁ * (n / p₁) = n)
    (hn'_pos : 0 < n / p₁) (hq : q ∈ n.primeFactors) (hqp₁ : q ≠ p₁) :
    q ∈ (n / p₁).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
  ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq) hp₁).mpr hqp₁).dvd_of_dvd_mul_left
    (hnn'.symm ▸ Nat.dvd_of_mem_primeFactors hq), hn'_pos.ne'⟩

private lemma factorization_div_eq_of_mem {n p₁ q : ℕ} (hp₁ : p₁.Prime) (hnn' : p₁ * (n / p₁) = n)
    (hn'_pos : 0 < n / p₁) (hqp₁ : q ≠ p₁) : (n / p₁).factorization q = n.factorization q := by
  have hmul : n.factorization q = p₁.factorization q + (n / p₁).factorization q := by conv_lhs =>
    rw [← hnn', Nat.factorization_mul hp₁.ne_zero hn'_pos.ne', Finsupp.coe_add, Pi.add_apply]
  have hpq0 : p₁.factorization q = 0 := by
    rw [hp₁.factorization, Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hqp₁]
  omega

private lemma ne_mulEquiv_zmod_sq_prod {r m : ℕ} (hr : r.Prime) (hm : 0 < m) (hrm : ¬ (r ∣ m)) :
    ¬ Nonempty ((Multiplicative (ZMod r) × Multiplicative (ZMod r)) × Multiplicative (ZMod m) ≃*
      Multiplicative (ZMod (r ^ 2)) × Multiplicative (ZMod m)) := by
  rintro ⟨e⟩; have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (r ^ 2) := ⟨(pow_pos hr.pos 2).ne'⟩; have : NeZero m := ⟨hm.ne'⟩
  have hpow : ∀ x : (Multiplicative (ZMod r) × Multiplicative (ZMod r)) ×
      Multiplicative (ZMod m), x ^ (r * m) = 1 := fun ⟨⟨a, b⟩, c⟩ ↦
    have h1 (z : Multiplicative (ZMod r)) : z ^ (r * m) = 1 := by
      rw [pow_mul, pow_natCard_eq_one (by rw [natCard_zmod]) z, one_pow]
    Prod.ext (Prod.ext (h1 a) (h1 b)) (by change c ^ (r * m) = 1; rw [mul_comm, pow_mul,
      pow_natCard_eq_one (by rw [natCard_zmod]) c, one_pow])
  let y : Multiplicative (ZMod (r ^ 2)) × Multiplicative (ZMod m) := (Multiplicative.ofAdd 1, 1)
  have hy : (Multiplicative.ofAdd (1 : ZMod (r ^ 2))) ^ (r * m) = 1 := by
    have h : y ^ (r * m) = 1 := by rw [← e.apply_symm_apply y, ← map_pow, hpow, map_one]
    simpa [Prod.pow_fst] using congrArg Prod.fst h
  have hord : orderOf (Multiplicative.ofAdd (1 : ZMod (r ^ 2))) = r ^ 2 := by
    change addOrderOf (1 : ZMod (r ^ 2)) = r ^ 2; simp
  exact hrm (Nat.dvd_of_mul_dvd_mul_left hr.pos (sq r ▸ hord ▸ orderOf_dvd_of_pow_eq_one hy))

/-! ### 2. Necessity direction of Theorem 2.1 -/

private lemma necessity_exponent_eq_one {n j d i r : ℕ} (hcf : n.Cubefree) (hj_p : j.Prime)
    (hi_p : i.Prime) (hr_p : r.Prime) (hd_pos : 1 ≤ d) (hdiv : i ∣ j ^ d - 1) (hij : i ≠ j)
    (hrj : r ≠ j) (hr_le2 : n.factorization r ≤ 2) (hr_pos : 0 < n.factorization r)
    (hj_dvd : j ^ d ∣ n) (hi_mem : i ∈ n.primeFactors)
    (huniq_nc : ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂], Nat.card G₁ = n → Nat.card G₂ = n →
      ¬ IsMulCommutative G₁ → ¬ IsMulCommutative G₂ → Nonempty (G₁ ≃* G₂)) :
    n.factorization r = 1 := by
  have : Fact j.Prime := ⟨hj_p⟩; have : Fact i.Prime := ⟨hi_p⟩; have : Fact r.Prime := ⟨hr_p⟩
  have hn := (cubefree_iff_pos_and_factorization_le_two.mp hcf).1
  by_contra hr1; have hr2 : n.factorization r = 2 := by omega
  have hr2_dvd : r ^ 2 ∣ n := (hr_p.pow_dvd_iff_le_factorization hn.ne').mpr hr2.ge
  by_cases hri : r = i
  · subst hri; set m := n / (j ^ d * r ^ 2)
    have hm_mul : j ^ d * r ^ 2 * m = n := Nat.mul_div_cancel' <|
      ((((Nat.coprime_primes hj_p hr_p).mpr hrj.symm).pow_left d).pow_right
        2).mul_dvd_of_dvd_of_dvd hj_dvd hr2_dvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_mul; omega
    have : NeZero m := ⟨hm_pos.ne'⟩; have : NeZero (r * m) := ⟨(mul_pos hr_p.pos hm_pos).ne'⟩
    obtain ⟨e⟩ := huniq_nc
      (FieldPowSemidirect j d r 2 hd_pos (by decide) hdiv × Multiplicative (ZMod m))
      (FieldPrimeSemidirect j d r hd_pos hdiv × Multiplicative (ZMod (r * m)))
      (by rw [Nat.card_prod, natCard_fieldPowSemidirect, natCard_zmod, hm_mul])
      (by rw [natCard_fp_prod]; linarith [show j ^ d * r * (r * m) = j ^ d * r ^ 2 * m by ring])
      (not_isMulCommutative_prod_left
        (not_isMulCommutative_fieldPowSemidirect j d r 2 hd_pos (by decide) hdiv))
      (not_comm_fp_prod (Multiplicative (ZMod (r * m))) hd_pos hdiv)
    obtain ⟨x, hx_ord⟩ := exists_orderOf_eq_pow_fieldPowSemidirect j d r 2 hd_pos (by decide) hdiv
    have hdvd_rm : r ∣ j * m := Nat.dvd_of_mul_dvd_mul_left hr_p.pos <| by
      rw [← sq]; convert hx_ord ▸ pow_dvd_of_mulEquiv_fp_prod hd_pos hdiv (dvd_refl _) e x using 1
      ring
    exact (hr_p.dvd_mul.mp hdvd_rm).elim
      (fun h1 ↦ hrj ((hj_p.dvd_iff_eq hr_p.ne_one).mp h1).symm)
      (not_dvd_div_of_cubefree hcf hr_p hm_mul)
  · set m := n / (j ^ d * i * r ^ 2)
    have hm_mul : j ^ d * i * r ^ 2 * m = n := Nat.mul_div_cancel' <|
      ((((Nat.coprime_primes hj_p hr_p).mpr hrj.symm).pow_left d).mul_left
        ((Nat.coprime_primes hi_p hr_p).mpr (Ne.symm hri))).pow_right 2 |>.mul_dvd_of_dvd_of_dvd
        ((((Nat.coprime_primes hj_p hi_p).mpr hij.symm).pow_left d).mul_dvd_of_dvd_of_dvd
          hj_dvd (Nat.dvd_of_mem_primeFactors hi_mem)) hr2_dvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_mul; omega
    have : NeZero r := ⟨hr_p.ne_zero⟩; have : NeZero (r ^ 2) := ⟨(pow_pos hr_p.pos 2).ne'⟩
    have : NeZero m := ⟨hm_pos.ne'⟩
    let A₁ := (Multiplicative (ZMod r) × Multiplicative (ZMod r)) × Multiplicative (ZMod m)
    let A₂ := Multiplicative (ZMod (r ^ 2)) × Multiplicative (ZMod m)
    exact ne_mulEquiv_zmod_sq_prod hr_p hm_pos (not_dvd_div_of_cubefree hcf hr_p hm_mul)
      (nonempty_mulEquiv_of_prod_mulEquiv_of_center_eq_bot
        (center_fieldPrimeSemidirect_eq_bot j d i hd_pos hdiv)
        (center_fieldPrimeSemidirect_eq_bot j d i hd_pos hdiv)
        (huniq_nc (FieldPrimeSemidirect j d i hd_pos hdiv × A₁)
          (FieldPrimeSemidirect j d i hd_pos hdiv × A₂)
          (by rw [Nat.card_prod, natCard_fieldPrimeSemidirect,
            show Nat.card A₁ = r ^ 2 * m by simp [A₁, sq, mul_assoc], ← mul_assoc, hm_mul])
          (by rw [Nat.card_prod, natCard_fieldPrimeSemidirect,
            show Nat.card A₂ = r ^ 2 * m by simp [A₂], ← mul_assoc, hm_mul])
          (not_comm_fp_prod A₁ hd_pos hdiv) (not_comm_fp_prod A₂ hd_pos hdiv)))

private lemma sit1_or_sit2Prime_of_isAlmostAbelianNumber {n : ℕ}
    (hAA : IsAlmostAbelianNumber.{0} n) : Sit1Factorization n ∨ Sit2PrimeFactorization n := by
  obtain ⟨hn, G₀, instG₀, hcard₀, hnc₀, hall⟩ := isAlmostAbelianNumber_iff.mp hAA
  let _ : Group G₀ := instG₀
  have huniq_nc : ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂], Nat.card G₁ = n → Nat.card G₂ = n →
      ¬ IsMulCommutative G₁ → ¬ IsMulCommutative G₂ → Nonempty (G₁ ≃* G₂) := fun _ _ _ _ hc₁ hc₂
    h₁ h₂ ↦ let ⟨e₁⟩ := hall _ hc₁ h₁; let ⟨e₂⟩ := hall _ hc₂ h₂; ⟨e₁.trans e₂.symm⟩
  have hcf : n.Cubefree := by
    by_contra hncf; obtain ⟨G₁, G₂, _, _, hc₁, hc₂, hnc₁, hnc₂, _, _, hne⟩ :=
      exists_two_nonisomorphic_nonabelian_of_not_cubefree hn hncf
    exact hne (huniq_nc G₁ G₂ hc₁ hc₂ hnc₁ hnc₂)
  have hle2 := (cubefree_iff_pos_and_factorization_le_two.mp hcf).2
  have hnot_nil : ¬ HasNilpotentFactorization n := fun hnf ↦ hnc₀ <|
    isMulCommutative_of_cubefree_of_hasNilpotentFactorization (hcard₀ ▸ hcf) (hcard₀ ▸ hnf)
  rw [hasNilpotentFactorization_iff_not_dvd] at hnot_nil
  obtain ⟨j, hj_mem, i, hi_mem, l, hl1, hld, hdiv_l⟩ : ∃ j ∈ n.primeFactors, ∃ i ∈ n.primeFactors,
      ∃ l : ℕ, 1 ≤ l ∧ l ≤ n.factorization j ∧ i ∣ j ^ l - 1 := by
    by_contra hnone; exact hnot_nil ⟨hn, fun p hp q hq l hl1 hlp hd ↦ hnone ⟨p, hp, q, hq, l, hl1,
      hlp, hd⟩⟩
  have hj_p := Nat.prime_of_mem_primeFactors hj_mem
  have hi_p := Nat.prime_of_mem_primeFactors hi_mem
  have : Fact j.Prime := ⟨hj_p⟩; have : Fact i.Prime := ⟨hi_p⟩; set d := n.factorization j
  have hd_pos := hj_p.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hj_mem)
  have hd_le2 := hle2 j hj_mem
  have hdiv : i ∣ j ^ d - 1 := by
    rcases (by omega : l = d ∨ (l = 1 ∧ d = 2)) with rfl | ⟨rfl, hd2⟩
    · exact hdiv_l
    · rw [hd2, sq_sub_one_eq hj_p.one_le]; exact dvd_mul_of_dvd_left (by simpa using hdiv_l) _
  have hij : i ≠ j := (ne_of_dvd_pow_sub_one hj_p hi_p hd_pos hdiv).symm
  have hrest : ∀ r ∈ n.primeFactors, r ≠ j → n.factorization r = 1 := fun r hr hrj ↦
    necessity_exponent_eq_one hcf hj_p hi_p (Nat.prime_of_mem_primeFactors hr) hd_pos hdiv hij hrj
      (hle2 r hr) ((Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd hn.ne'
        (Nat.dvd_of_mem_primeFactors hr))
      ((hj_p.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl) hi_mem huniq_nc
  have huniq_pair : ∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors,
      α ∣ β ^ n.factorization β - 1 → (α, β) = (i, j) := fun α hα β hβ hdvd₂ ↦ by
    have hα_p := Nat.prime_of_mem_primeFactors hα; have hβ_p := Nat.prime_of_mem_primeFactors hβ
    have : Fact α.Prime := ⟨hα_p⟩; have : Fact β.Prime := ⟨hβ_p⟩; set d₂ := n.factorization β
    have hd₂_pos := hβ_p.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hβ)
    obtain ⟨hm₁_dvd, hm₁_pos⟩ := primePow_mul_prime_dvd hn hj_p hi_p hij le_rfl hi_mem
    obtain ⟨hm₂_dvd, hm₂_pos⟩ := primePow_mul_prime_dvd hn hβ_p hα_p
      (ne_of_dvd_pow_sub_one hβ_p hα_p hd₂_pos hdvd₂).symm le_rfl hα
    have : NeZero (n / (j ^ d * i)) := ⟨hm₁_pos.ne'⟩
    have : NeZero (n / (β ^ d₂ * α)) := ⟨hm₂_pos.ne'⟩
    obtain ⟨rfl, -, rfl⟩ := eq_of_fieldPrimeSemidirect_prod_mulEquiv hd_pos hd₂_pos hdiv hdvd₂
      hm₁_pos hm₂_pos (huniq_nc _ _ (by rw [natCard_fp_prod, Nat.mul_div_cancel' hm₁_dvd])
        (by rw [natCard_fp_prod, Nat.mul_div_cancel' hm₂_dvd])
        (not_comm_fp_prod _ hd_pos hdiv) (not_comm_fp_prod _ hd₂_pos hdvd₂))
    rfl
  have hnot_dvd_other : ∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors,
      (α, β) ≠ (i, j) → ¬ (α ∣ β - 1) := fun α hα β hβ hne hdvd ↦ by
    have hβ_p := Nat.prime_of_mem_primeFactors hβ
    have hβ_pos := hβ_p.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hβ)
    have hβ_le := hle2 β hβ; exact hne (huniq_pair α hα β hβ (by
      rcases (by omega : n.factorization β = 1 ∨ n.factorization β = 2) with h1 | h2
      · rwa [h1, pow_one]
      · rw [h2, sq_sub_one_eq hβ_p.one_le]; exact dvd_mul_of_dvd_left hdvd (β + 1)))
  rcases (by omega : d = 1 ∨ d = 2) with hd1 | hd2
  · left; rw [sit1Factorization_iff]
    refine ⟨hn, fun r hr ↦ by by_cases hrj : r = j <;> [exact hrj ▸ hd1; exact hrest r hr hrj],
      ⟨(i, j), ⟨hi_mem, hj_mem, by simpa [hd1] using hdiv⟩, fun ⟨α, β⟩ ⟨hα, hβ, hdvd⟩ ↦ ?_⟩⟩
    by_contra hne; exact hnot_dvd_other α hα β hβ hne hdvd
  · have hi_ndvd_sub : ¬ (i ∣ j - 1) := fun hid ↦ by
      obtain ⟨hdvd, hm_pos⟩ := primePow_mul_prime_dvd hn hj_p hi_p hij hd2.symm.le hi_mem
      set m := n / (j ^ 2 * i); have hm_mul : j ^ 2 * i * m = n := Nat.mul_div_cancel' hdvd
      have : NeZero m := ⟨hm_pos.ne'⟩; have hdiv2 : i ∣ j ^ 2 - 1 := hd2 ▸ hdiv
      obtain ⟨e⟩ := huniq_nc
        (FieldPrimeSemidirect j 2 i (by decide) hdiv2 × Multiplicative (ZMod m))
        (CyclicSqSemidirect j i hid × Multiplicative (ZMod m)) (by rw [natCard_fp_prod, hm_mul])
        (by rw [Nat.card_prod, natCard_cyclicSqSemidirect, natCard_zmod, hm_mul])
        (not_comm_fp_prod _ (by decide) hdiv2)
        (not_isMulCommutative_prod_left (not_isMulCommutative_cyclicSqSemidirect j i hid))
      obtain ⟨y, hy_ord⟩ := exists_orderOf_eq_sq_cyclicSqSemidirect j i hid
      have hdvd_im : j ∣ i * m := Nat.dvd_of_mul_dvd_mul_left hj_p.pos (by
        rw [← sq, ← hy_ord]; exact (pow_dvd_of_mulEquiv_fp_prod (by decide) hdiv2
          (dvd_mul_left m i) e.symm y).trans (by rw [mul_assoc]))
      exact (hj_p.dvd_mul.mp hdvd_im).elim
        (fun hji ↦ hij ((hi_p.dvd_iff_eq hj_p.ne_one).mp hji))
        (not_dvd_div_of_cubefree hcf hj_p (by rw [mul_comm i (j ^ 2), ← hm_mul]))
    have hi_dvd_add : i ∣ j + 1 := (hi_p.dvd_mul.mp
      (sq_sub_one_eq hj_p.one_le ▸ hd2 ▸ hdiv)).resolve_left hi_ndvd_sub
    right; rw [sit2PrimeFactorization_iff]
    refine ⟨hn, j, hj_mem, hd2, hrest, i, hi_mem, hij, hi_dvd_add, hi_ndvd_sub,
      fun i' hi' _ hi'_add ↦ congrArg Prod.fst (huniq_pair i' hi' j hj_mem (by
        change i' ∣ j ^ d - 1; rw [hd2, sq_sub_one_eq hj_p.one_le]
        exact dvd_mul_of_dvd_right hi'_add (j - 1))), hnot_dvd_other⟩

/-! ### 3. Sufficiency direction of Theorem 2.1 -/

private lemma mulEquiv_prod_of_split_action {G H V₁ B Q : Type*} [Group G] [Group H]
    [Group V₁] [Group B] [Group Q] [IsMulCommutative V₁] [IsMulCommutative B] {j d i p₁ m : ℕ}
    [Fact j.Prime] [Fact i.Prime] (hp₁ : p₁.Prime) (hd : 1 ≤ d) (hd12 : d = 1 ∨ d = 2)
    (hdiv : i ∣ j ^ d - 1) (hd2_cond : d = 2 → i ∣ j + 1 ∧ ¬ (i ∣ j - 1)) (hip : i = p₁)
    (hcardQ : Nat.card Q = p₁) (hcardV₁ : Nat.card V₁ = j ^ d) (hncycV₁ : d = 2 → ¬ IsCyclic V₁)
    (hcardB : Nat.card B = m) (hcop : (j ^ d).Coprime m)
    (hnot_AutB : ¬ (p₁ ∣ Nat.card (MulAut B))) {φ : Q →* MulAut H} (eG : (H ⋊[φ] Q) ≃* G)
    (eH : H ≃* V₁ × B) (hncG : ¬ IsMulCommutative G) :
    Nonempty (G ≃* FieldPrimeSemidirect j d i hd hdiv × B) := by
  have hj : j.Prime := Fact.out; have hi : i.Prime := Fact.out; have : NeZero i := ⟨hi.ne_zero⟩
  obtain ⟨ψ, ⟨eT⟩⟩ := transportSemidirect eH (MulEquiv.refl Q) φ
  obtain ⟨ψ₁, ⟨eS⟩⟩ := semidirectProduct_coprime_prod_of_not_dvd_right hp₁ hcardQ
    (by rw [hcardV₁, hcardB]; exact hcop) hnot_AutB ψ
  have eGS : G ≃* (V₁ ⋊[ψ₁] Q) × B := eG.symm.trans (eT.trans eS)
  have hncL : ¬ IsMulCommutative (V₁ ⋊[ψ₁] Q) :=
    fun _ ↦ hncG (isMulCommutative_of_mulEquiv eGS.symm)
  have hcardQ' : Nat.card Q = i := hcardQ.trans hip.symm
  obtain ⟨eL⟩ : Nonempty ((V₁ ⋊[ψ₁] Q) ≃* FieldPrimeSemidirect j d i hd hdiv) := by
    rcases hd12 with rfl | rfl
    · obtain ⟨eM⟩ := nonempty_mulEquiv_semidirect_prime_prime hj hi (by simpa using hcardV₁)
        (by simpa using natCard_multiplicative_galoisField j 1 (le_refl 1)) hcardQ'
        (natCard_zmod i) hncL (not_comm_fp_action hd hdiv)
      exact ⟨eM.trans (fieldPrimeSemidirectEquiv j 1 i hd hdiv).symm⟩
    · obtain ⟨hi_add, hi_ndvd⟩ := hd2_cond rfl
      obtain ⟨eM⟩ := nonempty_mulEquiv_semidirect_prime_sq_prime hj hi
        (ne_of_dvd_pow_sub_one hj hi hd hdiv).symm hi_add hi_ndvd hcardV₁
        (natCard_multiplicative_galoisField j 2 (by decide)) (hncycV₁ rfl)
        (not_isCyclic_multiplicative_galoisField (by decide)) hcardQ' (natCard_zmod i) hncL
        (not_comm_fp_action hd hdiv)
      exact ⟨eM.trans (fieldPrimeSemidirectEquiv j 2 i hd hdiv).symm⟩
  exact ⟨eGS.trans (eL.prodCongr (MulEquiv.refl B))⟩

private lemma not_dvd_card_mulAut_comm_of_one_sq {H : Type*} [Group H] [IsMulCommutative H]
    {n' j d p₁ : ℕ} (hcardH : Nat.card H = n') (hn'_pos : 0 < n') (hj : j.Prime)
    (hj_mem : j ∈ n'.primeFactors) (hfac_j : n'.factorization j = d) (hd12 : d = 1 ∨ d = 2)
    (hrest' : ∀ l ∈ n'.primeFactors, l ≠ j → n'.factorization l = 1) (hp₁ : p₁.Prime)
    (hp₁j : p₁ ≠ j) (hp₁_all : ∀ q ∈ n'.primeFactors, ¬ (p₁ ∣ q - 1))
    (hp₁_add : d = 2 → ¬ (p₁ ∣ j + 1)) : ¬ (p₁ ∣ Nat.card (MulAut H)) := by
  rcases hd12 with rfl | rfl
  · have hn'_sq : Squarefree n' := (squarefree_iff_forall_factorization_eq_one hn'_pos).mpr
      fun q hq ↦ by by_cases hqj : q = j <;> [exact hqj ▸ hfac_j; exact hrest' q hq hqj]
    have hcycH := isCyclic_of_isMulCommutative_of_squarefree (hcardH ▸ hn'_pos) (hcardH ▸ hn'_sq)
    rw [Nat.card_congr (MulAut.congr (zmodEquivOfCard hcycH hcardH)).toEquiv]
    exact not_dvd_card_mulAut_zmod_of_squarefree hn'_pos hn'_sq hp₁ hp₁_all
  · have hj2_dvd : j ^ 2 ∣ n' := (hj.pow_dvd_iff_le_factorization hn'_pos.ne').mpr hfac_j.symm.le
    obtain ⟨hm_sq, hj_cop_m⟩ :=
      squarefree_div_of_factorization_eq_one hn'_pos hj hrest' hj2_dvd (by rw [hfac_j])
    set m := n' / j ^ 2; have hm_mul : j ^ 2 * m = n' := Nat.mul_div_cancel' hj2_dvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_sq.ne_zero
    have hall_m : ∀ q ∈ m.primeFactors, ¬ (p₁ ∣ q - 1) := fun q hq ↦ hp₁_all q
      (Nat.primeFactors_mono ⟨j ^ 2, hm_mul.symm.trans (mul_comm _ _)⟩ hn'_pos.ne' hq)
    rcases nonempty_mulEquiv_of_comm_prime_sq_mul_squarefree hj hm_pos hm_sq hj_cop_m
        (hcardH ▸ hm_mul.symm) with ⟨⟨eH⟩⟩ | ⟨⟨eH⟩⟩
    · rw [Nat.card_congr (MulAut.congr eH).toEquiv]; exact not_dvd_card_mulAut_zmod_prime_sq_mul
        hj hm_pos hm_sq hj_cop_m hp₁ hp₁j (hp₁_all j hj_mem) hall_m
    · have : NeZero j := ⟨hj.ne_zero⟩; have : NeZero m := ⟨hm_pos.ne'⟩
      have hcopVB : Nat.Coprime (Nat.card (Multiplicative (ZMod j) × Multiplicative (ZMod j)))
          (Nat.card (Multiplicative (ZMod m))) := by
        rw [Nat.card_prod, natCard_zmod, natCard_zmod, ← sq]; exact hj_cop_m.pow_left 2
      rw [Nat.card_congr ((MulAut.congr eH).trans
        (MulAut.prodMulEquivOfCoprime hcopVB)).toEquiv, Nat.card_prod]
      exact hp₁.not_dvd_mul (not_dvd_card_mulAut_zmod_prod_prime hj hp₁ hp₁j (hp₁_all j hj_mem)
        (hp₁_add rfl)) (not_dvd_card_mulAut_zmod_of_squarefree hm_pos hm_sq hp₁ hall_m)

private lemma not_dvd_sub_one_of_div_primePow {n n' j d p₁ : ℕ} (hn'_pos : 0 < n') (hj : j.Prime)
    (hj_cop : j.Coprime (n' / j ^ d)) (hn'_sub : n'.primeFactors ⊆ n.primeFactors)
    (hjd_dvd : j ^ d ∣ n') (hp₁_mem : p₁ ∈ n.primeFactors)
    (hnot : ∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors, (α, β) ≠ (p₁, j) → ¬ (α ∣ β - 1)) :
    ∀ q ∈ (n' / j ^ d).primeFactors, ¬ (p₁ ∣ q - 1) := fun q hq ↦
  hnot p₁ hp₁_mem q (hn'_sub (Nat.primeFactors_mono ⟨j ^ d, (Nat.mul_div_cancel'
    hjd_dvd).symm.trans (mul_comm _ _)⟩ hn'_pos.ne' hq)) fun h ↦ hj.not_dvd_one <| by
      have hqd : q ∣ n' / j ^ d := Nat.dvd_of_mem_primeFactors hq
      rw [(Prod.mk.inj h).2] at hqd; exact hj_cop ▸ Nat.dvd_gcd dvd_rfl hqd

private lemma nonempty_mulEquiv_fieldPrimeSemidirect_of_params :
    ∀ n : ℕ, ∀ (j d i : ℕ) [Fact j.Prime] [Fact i.Prime] (hd : 1 ≤ d) (hdiv : i ∣ j ^ d - 1),
      j ∈ n.primeFactors → i ∈ n.primeFactors → n.factorization j = d → (d = 1 ∨ d = 2) →
      (d = 2 → i ∣ j + 1 ∧ ¬ (i ∣ j - 1)) →
      (∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1) →
      (d = 2 → ∀ i' ∈ n.primeFactors, i' ≠ j → i' ∣ j + 1 → i' = i) →
      (∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors, (α, β) ≠ (i, j) → ¬ (α ∣ β - 1)) →
      ∀ (G : Type) [Group G], Nat.card G = n → ¬ IsMulCommutative G → Nonempty (G ≃*
        FieldPrimeSemidirect j d i hd hdiv × Multiplicative (ZMod (n / (j ^ d * i)))) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j d i _ _ hd hdiv hj_mem hi_mem hfac_j hd12 hd2_cond hrest huniq_add hnot G _ hcG hncG
    have hj_p : j.Prime := Fact.out; have hi_p : i.Prime := Fact.out
    have hij := (ne_of_dvd_pow_sub_one hj_p hi_p hd hdiv).symm
    have hn : 0 < n := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hj_mem).2.2
    have hcf : n.Cubefree := cubefree_iff_pos_and_factorization_le_two.mpr ⟨hn, fun p hp ↦ by
      by_cases hpj : p = j <;> [rw [hpj, hfac_j]; have := hrest p hp hpj] <;> omega⟩
    have hn2 : 2 ≤ n :=
      Nat.le_trans hj_p.two_le (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hj_mem))
    set p₁ := n.minFac; have hp₁ : p₁.Prime := Nat.minFac_prime (by omega)
    have hp₁_dvd := Nat.minFac_dvd n
    have hp₁_mem : p₁ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₁, hp₁_dvd, hn.ne'⟩
    have hp₁_le : ∀ q ∈ n.primeFactors, p₁ ≤ q := fun q hq ↦ Nat.minFac_le_of_dvd
      (Nat.prime_of_mem_primeFactors hq).two_le (Nat.dvd_of_mem_primeFactors hq)
    have hp₁_ne_j : p₁ ≠ j := fun heq ↦ by
      rcases hd12 with hd1 | hd2
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp₁.one_lt) (by simpa [hd1, heq] using hdiv)
        have := hp₁_le i hi_mem; omega
      · obtain ⟨hi_add, _⟩ := hd2_cond hd2; have := hp₁_le i hi_mem; have : i ≠ p₁ := heq ▸ hij
        have := Nat.le_of_dvd (Nat.succ_pos p₁) (heq ▸ hi_add)
        have hp₁_two : p₁ = 2 := by
          by_contra hne2; have := hp₁.eq_two_or_odd.resolve_left hne2
          have := (hi_p.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp (by omega)
          have := hp₁.two_le; omega
        exact hnot j hj_mem i hi_mem (fun h ↦ hij.symm (Prod.mk.inj h).1)
          (by rw [← heq, hp₁_two, show i = 3 by omega])
    have hfac_p₁ : n.factorization p₁ = 1 := hrest p₁ hp₁_mem hp₁_ne_j
    obtain ⟨H, _, φ, hcardH, ⟨eG⟩⟩ := burnside_minFac_semidirect hn2 hcG hfac_p₁
    set n' := n / p₁; have hnn' : p₁ * n' = n := Nat.mul_div_cancel' hp₁_dvd
    have hn'_pos : 0 < n' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hnn'; omega
    have hp₁_ndvd_n' : ¬ (p₁ ∣ n') := fun hdvd ↦ by
      have := (hp₁.pow_dvd_iff_le_factorization hn.ne').mp
        (by rw [sq, ← hnn']; exact mul_dvd_mul_left p₁ hdvd); omega
    have hn'_dvd_n : n' ∣ n := ⟨p₁, hnn'.symm.trans (mul_comm p₁ n')⟩
    have hn'_sub := Nat.primeFactors_mono hn'_dvd_n hn.ne'
    have hn'_ne_p₁ : ∀ q ∈ n'.primeFactors, q ≠ p₁ :=
      fun q hq heq ↦ hp₁_ndvd_n' (heq ▸ Nat.dvd_of_mem_primeFactors hq)
    have hj'_mem := mem_primeFactors_div_of_ne hp₁ hnn' hn'_pos hj_mem hp₁_ne_j.symm
    have hfac'_j : n'.factorization j = d :=
      (factorization_div_eq_of_mem hp₁ hnn' hn'_pos hp₁_ne_j.symm).trans hfac_j
    have hrest' : ∀ l ∈ n'.primeFactors, l ≠ j → n'.factorization l = 1 := fun l hl hlj ↦
      (factorization_div_eq_of_mem hp₁ hnn' hn'_pos (hn'_ne_p₁ l hl)).trans
        (hrest l (hn'_sub hl) hlj)
    have hn'_cf := cubefree_of_dvd hcf hn'_dvd_n; have : NeZero p₁ := ⟨hp₁.ne_zero⟩
    let Q := Multiplicative (ZMod p₁); have hcardQ := natCard_zmod p₁
    have hnc_semi : ¬ IsMulCommutative (H ⋊[φ] Q) :=
      fun _ ↦ hncG (isMulCommutative_of_mulEquiv eG)
    by_cases hip : i = p₁
    · have hn'_nf : HasNilpotentFactorization n' := by
        rw [hasNilpotentFactorization_iff_not_dvd]
        refine ⟨hn'_pos, fun β hβ α hα l hl1 hle hdl ↦ ?_⟩
        have hβ_n := hn'_sub hβ; have hα_n := hn'_sub hα; have hα_ne := hn'_ne_p₁ α hα
        have hβ_le := (cubefree_iff_pos_and_factorization_le_two.mp hn'_cf).2 β hβ
        rcases (by omega : l = 1 ∨ (l = 2 ∧ n'.factorization β = 2)) with rfl | ⟨rfl, hβ2⟩
        · exact hnot α hα_n β hβ_n (fun h ↦ hα_ne (hip ▸ (Prod.mk.inj h).1)) (by simpa using hdl)
        · have hβj : β = j := by by_contra hne; have := hrest' β hβ hne; omega
          rw [hβj] at hβ2 hdl; have hα_p := Nat.prime_of_mem_primeFactors hα
          exact (hα_p.dvd_mul.mp (sq_sub_one_eq hj_p.one_le ▸ hdl)).elim
            (fun hs ↦ hnot α hα_n j hj_mem (fun h ↦ hα_ne (hip ▸ (Prod.mk.inj h).1)) hs)
            (fun ha ↦ hα_ne (hip ▸ huniq_add (hfac'_j ▸ hβ2) α hα_n
              (ne_of_dvd_pow_sub_one hj_p hα_p (by decide) hdl).symm ha))
      have hcommH := isMulCommutative_of_cubefree_of_hasNilpotentFactorization
        (hcardH ▸ hn'_cf) (hcardH ▸ hn'_nf)
      have hjd_dvd_n' : j ^ d ∣ n' := (hj_p.pow_dvd_iff_le_factorization hn'_pos.ne').mpr
        hfac'_j.symm.le
      obtain ⟨hm_sq, hj_cop_m⟩ := squarefree_div_of_factorization_eq_one hn'_pos hj_p hrest'
        hjd_dvd_n' (by rw [hfac'_j])
      set m := n' / j ^ d; have hm_mul : j ^ d * m = n' := Nat.mul_div_cancel' hjd_dvd_n'
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_sq.ne_zero
      have hm_eq : m = n / (j ^ d * i) := by
        dsimp only [m]; rw [hip, ← hnn', mul_comm (j ^ d) p₁, Nat.mul_div_mul_left n' _ hp₁.pos]
      have hall_m := not_dvd_sub_one_of_div_primePow hn'_pos hj_p hj_cop_m hn'_sub hjd_dvd_n'
        hp₁_mem (hip ▸ hnot)
      have : NeZero j := ⟨hj_p.ne_zero⟩; have : NeZero m := ⟨hm_pos.ne'⟩
      rcases hd12 with rfl | rfl
      · have hn'_sq : Squarefree n' := (squarefree_iff_forall_factorization_eq_one hn'_pos).mpr
          fun q hq ↦ by by_cases hqj : q = j <;> [exact hqj ▸ hfac'_j; exact hrest' q hq hqj]
        let eH : H ≃* Multiplicative (ZMod j) × Multiplicative (ZMod m) :=
          (zmodEquivOfCard (isCyclic_of_isMulCommutative_of_squarefree (hcardH ▸ hn'_pos)
            (hcardH ▸ hn'_sq)) hcardH).trans ((ZMod.ringEquivCongr (by simpa [pow_one] using
              hm_mul.symm)).toAddEquiv.toMultiplicative.trans (zmodProdEquiv hj_cop_m).symm)
        rw [← hm_eq]; exact mulEquiv_prod_of_split_action hp₁ hd (Or.inl rfl) hdiv hd2_cond hip
          hcardQ (by simp) (fun h ↦ by omega) (natCard_zmod m) (by simpa using hj_cop_m)
          (not_dvd_card_mulAut_zmod_of_squarefree hm_pos hm_sq hp₁ hall_m) eG eH hncG
      · rcases nonempty_mulEquiv_of_comm_prime_sq_mul_squarefree hj_p hm_pos hm_sq hj_cop_m
            (hcardH ▸ hm_mul.symm) with ⟨⟨eH⟩⟩ | ⟨⟨eH⟩⟩
        · have hnot_AutH : ¬ (p₁ ∣ Nat.card (MulAut H)) := by
            rw [Nat.card_congr (MulAut.congr eH).toEquiv]
            exact not_dvd_card_mulAut_zmod_prime_sq_mul hj_p hm_pos hm_sq hj_cop_m hp₁ hp₁_ne_j
              (hip ▸ (hd2_cond rfl).2) hall_m
          obtain ⟨eProd⟩ := semidirectProduct_eq_prod_of_not_dvd hp₁ hcardQ hnot_AutH φ
          exact absurd (isMulCommutative_of_mulEquiv eProd.symm) hnc_semi
        · rw [← hm_eq]; exact mulEquiv_prod_of_split_action hp₁ hd (Or.inr rfl) hdiv hd2_cond hip
            hcardQ (by rw [Nat.card_prod, natCard_zmod, sq]) (fun _ ↦ not_isCyclic_zmod_prod_self
              hj_p) (natCard_zmod m) (hj_cop_m.pow_left 2)
            (not_dvd_card_mulAut_zmod_of_squarefree hm_pos hm_sq hp₁ hall_m) eG eH hncG
    · have hp₁_all : ∀ q ∈ n.primeFactors, ¬ (p₁ ∣ q - 1) := fun q hq ↦
        hnot p₁ hp₁_mem q hq fun h ↦ hip (Prod.mk.inj h).1.symm
      have hp₁_not_add : d = 2 → ¬ (p₁ ∣ j + 1) := fun hd2 hp₁_add ↦
        hip (huniq_add hd2 p₁ hp₁_mem hp₁_ne_j hp₁_add).symm
      by_cases hcommH : IsMulCommutative H
      · obtain ⟨eProd⟩ := semidirectProduct_eq_prod_of_not_dvd hp₁ hcardQ
          (not_dvd_card_mulAut_comm_of_one_sq hcardH hn'_pos hj_p hj'_mem hfac'_j hd12 hrest'
            hp₁ hp₁_ne_j (fun q hq ↦ hp₁_all q (hn'_sub hq)) hp₁_not_add) φ
        exact absurd (isMulCommutative_of_mulEquiv eProd.symm) hnc_semi
      · have hi'_mem := mem_primeFactors_div_of_ne hp₁ hnn' hn'_pos hi_mem hip
        obtain ⟨eH⟩ := ih n' (by nlinarith [hp₁.two_le]) j d i hd hdiv hj'_mem hi'_mem hfac'_j
          hd12 hd2_cond hrest' (fun hd2 i' hi' hi'j hi'_add ↦ huniq_add hd2 i' (hn'_sub hi') hi'j
          hi'_add) (fun α hα β hβ hne ↦ hnot α (hn'_sub hα) β (hn'_sub hβ) hne) H hcardH hcommH
        obtain ⟨hji_dvd_n', hm'_pos⟩ :=
          primePow_mul_prime_dvd hn'_pos hj_p hi_p hij hfac'_j.symm.le hi'_mem
        set m' := n' / (j ^ d * i); have hm'_mul : j ^ d * i * m' = n' :=
          Nat.mul_div_cancel' hji_dvd_n'
        obtain ⟨hm'_sq, hj_cop_m'⟩ := squarefree_div_of_factorization_eq_one hn'_pos hj_p hrest'
          hji_dvd_n' (by rw [hfac'_j]; exact dvd_mul_right (j ^ d) i)
        have hi_cop_m' : i.Coprime m' := hi_p.coprime_iff_not_dvd.mpr fun him' ↦ by
          have := (hi_p.pow_dvd_iff_le_factorization hn'_pos.ne').mp (by
            rw [sq, ← hm'_mul, mul_assoc]; exact dvd_mul_of_dvd_right (mul_dvd_mul_left i him') _)
          have := hrest' i hi'_mem hij; omega
        have hp₁_cop_m' : p₁.Coprime m' := hp₁.coprime_iff_not_dvd.mpr fun hp₁m' ↦
          hp₁_ndvd_n' (hp₁m'.trans ⟨j ^ d * i, hm'_mul.symm.trans (mul_comm _ _)⟩)
        have : NeZero m' := ⟨hm'_pos.ne'⟩
        let V₁ := FieldPrimeSemidirect j d i hd hdiv; let B := Multiplicative (ZMod m')
        obtain ⟨ψ, ⟨eT⟩⟩ := transportSemidirect eH (MulEquiv.refl Q) φ
        obtain ⟨ψ₁, ⟨eS⟩⟩ := semidirectProduct_coprime_prod_of_not_dvd_right hp₁ hcardQ
          (by rw [natCard_fieldPrimeSemidirect, natCard_zmod]; exact
            (hj_cop_m'.pow_left d).mul_left hi_cop_m')
          (not_dvd_card_mulAut_zmod_of_squarefree hm'_pos hm'_sq hp₁ fun q hq ↦ hp₁_all q
            (hn'_sub (Nat.primeFactors_mono ⟨j ^ d * i, hm'_mul.symm.trans (mul_comm _ _)⟩
              hn'_pos.ne' hq))) ψ
        obtain ⟨eV₁Q⟩ := semidirectProduct_eq_prod_of_not_dvd hp₁ hcardQ
          (not_dvd_card_mulAut_fieldPrimeSemidirect hp₁ hd hd12 hdiv hp₁_ne_j (hp₁_all j hj_mem)
            hp₁_not_add (hp₁_all i hi_mem)) ψ₁
        have hm_eq : p₁ * m' = n / (j ^ d * i) := by
          dsimp only [m']; rw [← Nat.mul_div_assoc p₁ hji_dvd_n', hnn']
        exact ⟨eG.symm.trans (eT.trans (eS.trans ((eV₁Q.prodCongr (MulEquiv.refl B)).trans
          (MulEquiv.prodAssoc.trans ((MulEquiv.refl V₁).prodCongr
            ((zmodProdEquiv hp₁_cop_m').trans
              (ZMod.ringEquivCongr hm_eq).toAddEquiv.toMultiplicative))))))⟩

private lemma isAlmostAbelianNumber_of_params {n j d i : ℕ} (hn : 0 < n) (hj_p : j.Prime)
    (hi_p : i.Prime) (hd : 1 ≤ d) (hdiv : i ∣ j ^ d - 1) (hj : j ∈ n.primeFactors)
    (hi : i ∈ n.primeFactors) (hfj : n.factorization j = d) (hd12 : d = 1 ∨ d = 2)
    (hc : d = 2 → i ∣ j + 1 ∧ ¬ (i ∣ j - 1))
    (hr : ∀ l ∈ n.primeFactors, l ≠ j → n.factorization l = 1)
    (hu : d = 2 → ∀ i' ∈ n.primeFactors, i' ≠ j → i' ∣ j + 1 → i' = i)
    (ho : ∀ α ∈ n.primeFactors, ∀ β ∈ n.primeFactors, (α, β) ≠ (i, j) → ¬ (α ∣ β - 1)) :
    IsAlmostAbelianNumber.{0} n :=
  let : Fact j.Prime := ⟨hj_p⟩; let : Fact i.Prime := ⟨hi_p⟩
  let ⟨hdvd, hm_pos⟩ := primePow_mul_prime_dvd hn hj_p hi_p
    (ne_of_dvd_pow_sub_one hj_p hi_p hd hdiv).symm hfj.symm.le hi
  let : NeZero (n / (j ^ d * i)) := ⟨hm_pos.ne'⟩
  isAlmostAbelianNumber_iff.mpr ⟨hn, FieldPrimeSemidirect j d i hd hdiv ×
    Multiplicative (ZMod (n / (j ^ d * i))), inferInstance,
    by rw [natCard_fp_prod, Nat.mul_div_cancel' hdvd], not_comm_fp_prod _ hd hdiv,
    fun G _ hcardG hncG ↦ nonempty_mulEquiv_fieldPrimeSemidirect_of_params n j d i hd hdiv hj hi
      hfj hd12 hc hr hu ho G hcardG hncG⟩

/-- Repaired Theorem 2.1: a positive integer `n` is an almost abelian number if and only if
`n` satisfies `(sit1)` or repaired `(sit2')`. -/
theorem isAlmostAbelianNumber_iff_sit1_or_sit2Prime {n : ℕ} :
    IsAlmostAbelianNumber.{u} n ↔ Sit1Factorization n ∨ Sit2PrimeFactorization n := by
  rw [isAlmostAbelianNumber_iff_zero]
  refine ⟨sit1_or_sit2Prime_of_isAlmostAbelianNumber, fun h ↦ ?_⟩
  rcases h with h1 | h2
  · obtain ⟨hn, hfac, ⟨i, j⟩, ⟨hi, hj, hdvd⟩, huniq⟩ := sit1Factorization_iff.mp h1
    exact isAlmostAbelianNumber_of_params hn (Nat.prime_of_mem_primeFactors hj)
      (Nat.prime_of_mem_primeFactors hi) le_rfl (by simpa using hdvd) hj hi (hfac j hj)
      (Or.inl rfl) (fun h ↦ by omega) (fun l hl _ ↦ hfac l hl) (fun h ↦ by omega)
      fun α hα β hβ hne hd ↦ hne (huniq (α, β) ⟨hα, hβ, hd⟩)
  · obtain ⟨hn, j, hj, hj2, hrest, i, hi, _, hi_add, hi_ndvd, huniq, hall⟩ :=
      sit2PrimeFactorization_iff.mp h2
    have hj_p := Nat.prime_of_mem_primeFactors hj
    exact isAlmostAbelianNumber_of_params hn hj_p (Nat.prime_of_mem_primeFactors hi) (by decide)
      (by rw [sq_sub_one_eq hj_p.one_le]; exact dvd_mul_of_dvd_right hi_add (j - 1)) hj hi hj2
      (Or.inr rfl) (fun _ ↦ ⟨hi_add, hi_ndvd⟩) hrest (fun _ ↦ huniq) hall

/-! ### 4. Corollaries 2.2, 2.3 and concrete examples -/

/-- Corollary 2.2 (prime-factor form): an even positive integer `n` is almost abelian if and only
if `n = 2 * q` for a single odd prime `q`. -/
theorem isAlmostAbelianNumber_iff_of_two_mem_primeFactors {n : ℕ} (h2 : 2 ∈ n.primeFactors) :
    IsAlmostAbelianNumber.{u} n ↔
      n.primeFactors.card = 2 ∧ ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp h2).2.2
  rw [isAlmostAbelianNumber_iff_sit1_or_sit2Prime]; constructor
  · rintro (h1 | h2')
    · obtain ⟨_, hfac, ⟨p, q⟩, ⟨hp, hq, hdvd⟩, huniq⟩ := sit1Factorization_iff.mp h1
      have hq2 : q ≠ 2 := fun hq2 ↦ (Nat.prime_of_mem_primeFactors hp).not_dvd_one (hq2 ▸ hdvd)
      have heq : n.primeFactors = {2, q} := Finset.ext fun r ↦ ⟨fun hr ↦ by
        by_cases hr2 : r = 2 <;> [simp [hr2]; exact Finset.mem_insert_of_mem <|
          Finset.mem_singleton.mpr <| congrArg Prod.snd <| huniq (2, r)
            ⟨h2, hr, ((Nat.prime_of_mem_primeFactors hr).even_sub_one hr2).two_dvd⟩],
        fun hr ↦ by rcases Finset.mem_insert.mp hr with rfl | hrq <;>
          [exact h2; exact (Finset.mem_singleton.mp hrq) ▸ hq]⟩
      exact ⟨by rw [heq, Finset.card_pair hq2.symm], hfac⟩
    · obtain ⟨_, j, hj, _, _, i, hi, hij, _, _, hall⟩ :=
        sit2PrimeFactorization_iff_all_not_dvd.mp h2'
      exact absurd ((ne_or_eq i 2).elim
        (fun hi2 ↦ hall 2 h2 i hi ((Nat.prime_of_mem_primeFactors hi).even_sub_one hi2).two_dvd)
        (fun hi2 ↦ hall 2 h2 j hj
          ((Nat.prime_of_mem_primeFactors hj).even_sub_one (hi2 ▸ hij.symm)).two_dvd)) id
  · rintro ⟨hcard, hfac⟩
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h2, hcard])
    have hq : q ∈ n.primeFactors := Finset.mem_of_mem_erase (hq_eq ▸ Finset.mem_singleton_self q)
    have hq2 : q ≠ 2 := Finset.ne_of_mem_erase (hq_eq ▸ Finset.mem_singleton_self q)
    have heq : n.primeFactors = {2, q} := by rw [← Finset.insert_erase h2, hq_eq]
    left; rw [sit1Factorization_iff]
    refine ⟨hn, hfac, ⟨(2, q), ⟨h2, hq, ?_⟩, fun ⟨α, β⟩ ⟨hα, hβ, hdvd⟩ ↦ ?_⟩⟩
    · exact ((Nat.prime_of_mem_primeFactors hq).even_sub_one hq2).two_dvd
    · have hα_p := Nat.prime_of_mem_primeFactors hα; have hβ_p := Nat.prime_of_mem_primeFactors hβ
      have hβ_eq : β = q := (by simpa [heq] using hβ : β = 2 ∨ β = q).resolve_left
        fun hβ2 ↦ hα_p.not_dvd_one (by simpa [hβ2] using hdvd)
      exact Prod.ext ((by simpa [heq] using hα : α = 2 ∨ α = q).resolve_right
        (hβ_eq ▸ ne_of_prime_dvd_sub_one hα_p hβ_p hdvd)) hβ_eq

/-- Corollary 2.2: a positive integer `n` with smallest prime factor `2` is almost abelian if and
only if `n = 2 * q` for a single odd prime `q`. -/
theorem isAlmostAbelianNumber_iff_of_minFac_eq_two {n : ℕ} (hn : 0 < n) (h2 : n.minFac = 2) :
    IsAlmostAbelianNumber.{u} n ↔
      n.primeFactors.card = 2 ∧ ∀ p ∈ n.primeFactors, n.factorization p = 1 :=
  isAlmostAbelianNumber_iff_of_two_mem_primeFactors
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2 ▸ Nat.minFac_dvd n, hn.ne'⟩)

/-- Corollary 2.3: a square-free positive integer `n` is almost abelian if and only if there is a
unique pair `(p, q)` of prime factors of `n` satisfying `p ∣ q - 1`. -/
theorem isAlmostAbelianNumber_iff_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    IsAlmostAbelianNumber.{u} n ↔
      ∃! pq : ℕ × ℕ, pq.1 ∈ n.primeFactors ∧ pq.2 ∈ n.primeFactors ∧ pq.1 ∣ pq.2 - 1 := by
  have hn := Nat.pos_of_ne_zero hsq.ne_zero
  have hfac := (squarefree_iff_forall_factorization_eq_one hn).mp hsq
  rw [isAlmostAbelianNumber_iff_sit1_or_sit2Prime]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ (sit1Factorization_iff.mp h1).2.2) fun h2 ↦ by
    obtain ⟨_, j, hj, hj2, _⟩ := sit2PrimeFactorization_iff.mp h2; have := hfac j hj; omega,
    fun huniq ↦ Or.inl (sit1Factorization_iff.mpr ⟨hn, hfac, huniq⟩)⟩

/-- Concrete example: `6` is an almost abelian number (the base case of Theorem 2.1). -/
theorem isAlmostAbelianNumber_six : IsAlmostAbelianNumber.{u} 6 := by
  rw [isAlmostAbelianNumber_iff_of_minFac_eq_two (by decide) (by decide)]
  have hp6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]; rfl
  exact ⟨by rw [hp6]; decide, (squarefree_iff_forall_factorization_eq_one (by decide)).mp
    ((Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩)⟩

/-- Concrete example: `75 = 3 * 5 ^ 2` is almost abelian via repaired `(sit2')`. -/
theorem isAlmostAbelianNumber_seventyFive : IsAlmostAbelianNumber.{u} 75 := by
  rw [isAlmostAbelianNumber_iff_sit1_or_sit2Prime]; right; rw [sit2PrimeFactorization_iff]
  have hp75 : (75 : ℕ).primeFactors = {3, 5} := by
    rw [show (75 : ℕ) = 3 * 5 ^ 2 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_three.primeFactors, Nat.primeFactors_pow 5 (by decide),
      (by decide : Nat.Prime 5).primeFactors]; rfl
  have hf75 : (75 : ℕ).factorization = Finsupp.single 3 1 + Finsupp.single 5 2 := by
    rw [show (75 : ℕ) = 3 * 5 ^ 2 by decide, Nat.factorization_mul (by decide) (by decide),
      Nat.prime_three.factorization, (by decide : Nat.Prime 5).factorization_pow]
  refine ⟨by decide, 5, by simp [hp75], by simp [hf75], fun l hl hl5 ↦ ?_, 3, by simp [hp75],
    by decide, by decide, by decide, fun i' hi' hi'5 _ ↦ by simpa [hp75, hi'5] using hi',
    fun α hα β hβ _ ↦ ?_⟩
  · simp [(by simpa [hp75, hl5] using hl : l = 3), hf75]
  · rcases (by simpa [hp75] using hα : α = 3 ∨ α = 5) with rfl | rfl <;>
      rcases (by simpa [hp75] using hβ : β = 3 ∨ β = 5) with rfl | rfl <;> decide

/-- Concrete example: `105 = 3 * 5 * 7` is a square-free almost abelian number with three prime
factors. -/
theorem isAlmostAbelianNumber_oneHundredFive : IsAlmostAbelianNumber.{u} 105 := by
  rw [isAlmostAbelianNumber_iff_of_squarefree
    ((Nat.squarefree_mul (by decide : Nat.Coprime 3 (5 * 7))).mpr ⟨Nat.prime_three.squarefree,
      (Nat.squarefree_mul (by decide : Nat.Coprime 5 7)).mpr
        ⟨(by decide : Nat.Prime 5).squarefree, (by decide : Nat.Prime 7).squarefree⟩⟩)]
  have hp105 : (105 : ℕ).primeFactors = {3, 5, 7} := by
    rw [show (105 : ℕ) = 3 * (5 * 7) by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide), Nat.prime_three.primeFactors,
      (by decide : Nat.Prime 5).primeFactors, (by decide : Nat.Prime 7).primeFactors]; rfl
  refine ⟨(3, 7), ⟨by simp [hp105], by simp [hp105], by decide⟩, fun ⟨α, β⟩ ⟨hα, hβ, hdvd⟩ ↦ ?_⟩
  rcases (by simpa [hp105] using hα : α = 3 ∨ α = 5 ∨ α = 7) with rfl | rfl | rfl <;>
    rcases (by simpa [hp105] using hβ : β = 3 ∨ β = 5 ∨ β = 7) with rfl | rfl | rfl <;>
    revert hdvd <;> decide

end Papers.arxiv_2408_08427

end
