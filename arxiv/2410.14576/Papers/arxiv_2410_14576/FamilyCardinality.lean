module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Mondal, Dhiren Kumar Basnet,
   "Idempotents of $\mathbb{Z}_n$", arXiv:2410.14576, https://arxiv.org/abs/2410.14576. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2410_14576.PrimeSplits

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.NormNum.Prime

/-!
# Cardinality and Disjointness of the Idempotent Families $h_+$

This module formalizes the structural lemmas, cardinality formulas, and disjointness relations
for $h_+ = \mathrm{idempotentFamily}\ p\_\ \alpha\ h$ from Section 4 (Some Further Investigation)
of Suman Mondal and Dhiren Kumar Basnet, *Idempotents of $\mathbb{Z}_n$*, `arXiv:2410.14576`
(lines 274–369).

## Main declarations

- `Papers.arxiv_2410_14576.idempotent_pair_swap_eq`,
  `Papers.arxiv_2410_14576.splitIdemPair_compl_eq`: swapping $p$ and $m$ preserves the
  produced idempotent pair in reverse order.
- `Papers.arxiv_2410_14576.exists_idempotent_pair_distinct`,
  `Papers.arxiv_2410_14576.counterexample_lemma_4_2`: existence of $r$ yielding two distinct
  nontrivial idempotents when $2 \le m$, together with a counterexample at $m = 1$, $n = 7 \ge 6$.
- `Papers.arxiv_2410_14576.mem_primeFactorsEquiv_idempotentFamily_iff`,
  `Papers.arxiv_2410_14576.card_idempotentFamily_ne_half`,
  `Papers.arxiv_2410_14576.card_idempotentFamily_eq_half`: exact cardinality
  $|h_+| = 2\binom{k}{h}$ when $2h \ne k$ and $|h_+| = \binom{k}{h}$ when $2h = k$.
- `Papers.arxiv_2410_14576.idempotentFamily_eq_of_add_eq`,
  `Papers.arxiv_2410_14576.disjoint_idempotentFamily`,
  `Papers.arxiv_2410_14576.inter_idempotentFamily_eq_empty`: $g_+ = h_+$ when $g + h = k$, and
  $g_+ \cap h_+ = \emptyset$ when $g \ne h$ and $g + h \ne k$.

## Source correspondence

- Section 4, representation-swap identity (lines 274–276): `idempotent_pair_swap_eq`,
  `splitIdemPair_compl_eq`.
- Section 4, existence of distinct nontrivial idempotent pair (lines 287–289):
  `exists_idempotent_pair_distinct`, `counterexample_lemma_4_2`.
- Section 4, cardinality of $h_+$ (lines 302–308): `card_idempotentFamily_ne_half`,
  `card_idempotentFamily_eq_half`.
- Section 4, equality and disjointness of $g_+$ and $h_+$ (lines 352–354):
  `idempotentFamily_eq_of_add_eq`, `disjoint_idempotentFamily`, `inter_idempotentFamily_eq_empty`.

## Formalization Notes

- **Missing `2 ≤ m` assumption in the distinct-idempotent existence lemma** (`arXiv:2410.14576`,
  lines 287–289): the stated hypotheses allow `m = 1`, under which $n = p = 7 \ge 6$ (`k = 1`,
  `p_ = ![7]`, `α = ![1]`) satisfies all stated hypotheses as well as $n \ge 6$, yet `ZMod 7` is a
  field and has no nontrivial idempotents (`counterexample_lemma_4_2`). Adding `2 ≤ m` makes the
  statement hold across all $k \ge 1$ (`exists_idempotent_pair_distinct`).
-/

public section

namespace Papers.arxiv_2410_14576

open scoped Papers.arxiv_2410_14576 TauCeti.ExactDivisor

private lemma prod_primePow_pos {k : ℕ} (p_ α : Fin k → ℕ) (hp_prime : ∀ i, (p_ i).Prime) :
    0 < ∏ i : Fin k, p_ i ^ α i :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp_prime i).ne_zero)

/-- Swapping `p` and `m` (`p' = m`, `m' = p`) in the main method produces the exact same pair of
idempotents in reverse order (`A = D` and `B = C`). -/
theorem idempotent_pair_swap_eq
    {n p m p' m' s t r s' t' r' : ℕ}
    (hn : n = p * m) (hp' : p' = m) (hm' : m' = p)
    (hp2 : 2 ≤ p) (hm2 : 2 ≤ m) (hcop : p.Coprime m)
    (hm_eq : m = p * s + t) (hr1 : 1 ≤ r) (hrp : r ≤ p - 1) (hdvd : p ∣ r * t + 1)
    (hm'_eq : m' = p' * s' + t') (hr'1 : 1 ≤ r') (hr'p : r' ≤ p' - 1)
    (hdvd' : p' ∣ r' * t' + 1) :
    ((r * m + 1 : ℕ) : ZMod n) = (((p' - r') * m' : ℕ) : ZMod n) ∧
    (((p - r) * m : ℕ) : ZMod n) = ((r' * m' + 1 : ℕ) : ZMod n) ∧
    ({((r * m + 1 : ℕ) : ZMod n), (((p - r) * m : ℕ) : ZMod n)} : Finset (ZMod n)) =
      {((r' * m' + 1 : ℕ) : ZMod n), (((p' - r') * m' : ℕ) : ZMod n)} := by
  have hdvd_pm : p ∣ r * m + 1 := by
    rw [show r * m + 1 = p * (r * s) + (r * t + 1) by rw [hm_eq]; ring]
    exact dvd_add (dvd_mul_right p _) hdvd
  have hdvd_p'm' : p' ∣ r' * m' + 1 := by
    rw [show r' * m' + 1 = p' * (r' * s') + (r' * t' + 1) by rw [hm'_eq]; ring]
    exact dvd_add (dvd_mul_right p' _) hdvd'
  have hr_eq : idempotentCoeff p m = r :=
    (idempotentCoeff_eq_iff hp2 hcop).mpr ⟨hr1, hrp, hdvd_pm⟩
  have hn' : n = p' * m' := by rw [hn, hp', hm', mul_comm]
  have hp'2 : 2 ≤ p' := hp' ▸ hm2
  have hcop' : p'.Coprime m' := by rw [hp', hm']; exact hcop.symm
  have hr'_eq : idempotentCoeff p' m' = r' :=
    (idempotentCoeff_eq_iff hp'2 hcop').mpr ⟨hr'1, hr'p, hdvd_p'm'⟩
  have h1 : ((r * m + 1 : ℕ) : ZMod n) = TauCeti.exactDivisorIdempotent n m := by
    rw [← hr_eq]
    exact natCast_idempotentCoeff_mul_add_one_eq_exactDivisorIdempotent hn hp2 (by omega) hcop
  have h2 : (((p' - r') * m' : ℕ) : ZMod n) = TauCeti.exactDivisorIdempotent n p' := by
    rw [← hr'_eq]
    exact natCast_sub_idempotentCoeff_mul_eq_exactDivisorIdempotent hn' hp'2 (by omega) hcop'
  have h3 : (((p - r) * m : ℕ) : ZMod n) = TauCeti.exactDivisorIdempotent n p := by
    rw [← hr_eq]
    exact natCast_sub_idempotentCoeff_mul_eq_exactDivisorIdempotent hn hp2 (by omega) hcop
  have h4 : ((r' * m' + 1 : ℕ) : ZMod n) = TauCeti.exactDivisorIdempotent n m' := by
    rw [← hr'_eq]
    exact natCast_idempotentCoeff_mul_add_one_eq_exactDivisorIdempotent hn' hp'2 (by omega) hcop'
  have hAD : ((r * m + 1 : ℕ) : ZMod n) = (((p' - r') * m' : ℕ) : ZMod n) := by
    rw [h1, h2, hp']
  have hBC : (((p - r) * m : ℕ) : ZMod n) = ((r' * m' + 1 : ℕ) : ZMod n) := by
    rw [h3, h4, hm']
  refine ⟨hAD, hBC, ?_⟩
  rw [hAD, hBC, Finset.pair_comm]

/-- Complementary subsets `S` and `Sᶜ` produce the same pair of idempotents. -/
theorem splitIdemPair_compl_eq {k : ℕ} (p_ α : Fin k → ℕ)
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (Fin k)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    ({splitIdemAddOne p_ α S, splitIdemMul p_ α S} :
        Finset (ZMod (∏ i : Fin k, p_ i ^ α i))) =
      {splitIdemAddOne p_ α Sᶜ, splitIdemMul p_ α Sᶜ} := by
  rw [splitIdemAddOne_compl p_ α hp_prime hp_inj hα hS hSc,
    splitIdemMul_compl p_ α hp_prime hp_inj hα hS hSc, Finset.pair_comm]

/-- Existence of a coefficient `1 ≤ r ≤ p - 1` producing two distinct nontrivial idempotents
`(r * m + 1 : ZMod n)` and `((p - r) * m : ZMod n)` for `n = p * m` with `p = ∏ i, p_ i ^ α i`,
`p_ i` prime, `1 ≤ α i`, `1 ≤ k`, `(p_ i).Coprime m`, and `2 ≤ m`. -/
theorem exists_idempotent_pair_distinct
    {k p n m : ℕ} {p_ α : Fin k → ℕ}
    (hk : 1 ≤ k) (hp_prime : ∀ i, (p_ i).Prime) (hα : ∀ i, 1 ≤ α i)
    (hcop_i : ∀ i, Nat.Coprime (p_ i) m)
    (hp_eq : p = ∏ i : Fin k, p_ i ^ α i) (hn_eq : n = p * m) (hm : 2 ≤ m) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ p - 1 ∧
      IsNontrivialIdempotent ((r * m + 1 : ℕ) : ZMod n) ∧
      IsNontrivialIdempotent (((p - r) * m : ℕ) : ZMod n) ∧
      ((r * m + 1 : ℕ) : ZMod n) ≠ (((p - r) * m : ℕ) : ZMod n) := by
  have hp2 : 2 ≤ p := by
    let i₀ : Fin k := ⟨0, by omega⟩
    have hi₀ : 2 ≤ p_ i₀ ^ α i₀ :=
      le_trans (hp_prime i₀).two_le (Nat.le_self_pow (by have := hα i₀; omega) _)
    have hdvd : p_ i₀ ^ α i₀ ∣ p := by
      rw [hp_eq]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
    have hp_pos : 0 < p := by
      rw [hp_eq]
      exact Nat.pos_of_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp_prime i).ne_zero)
    exact le_trans hi₀ (Nat.le_of_dvd hp_pos hdvd)
  have hcop : p.Coprime m := by
    rw [hp_eq]
    exact Nat.coprime_prod_left_iff.mpr fun i _ ↦ (hcop_i i).pow_left (α i)
  let r := idempotentCoeff p m
  have hr1 : 1 ≤ r := one_le_idempotentCoeff hp2 hcop
  have hrp : r ≤ p - 1 := idempotentCoeff_le hp2
  have hpair := isNontrivialIdempotent_pair_of_dvd
    (k := k) (p := p) (n := n) (m := m) (s := m / p) (t := m % p) (r := r)
    (p_ := p_) (α := α) hp_eq hn_eq hm hcop_i (Nat.div_add_mod m p).symm hr1 hrp
    (dvd_idempotentCoeff_mul_mod_add_one hp2 hcop)
  refine ⟨r, hr1, hrp, hpair.1, hpair.2, fun heq ↦ ?_⟩
  have h_add : ((r * m + 1 : ℕ) : ZMod n) = TauCeti.exactDivisorIdempotent n m :=
    natCast_idempotentCoeff_mul_add_one_eq_exactDivisorIdempotent hn_eq hp2 (by omega) hcop
  have h_mul : (((p - r) * m : ℕ) : ZMod n) = TauCeti.exactDivisorIdempotent n p :=
    natCast_sub_idempotentCoeff_mul_eq_exactDivisorIdempotent hn_eq hp2 (by omega) hcop
  have hp_ex : p ∥ n := ⟨⟨m, hn_eq⟩, by rw [hn_eq, Nat.mul_div_right m (by omega)]; exact hcop⟩
  have h_cast := congrArg (ZMod.castHom hp_ex.dvd (ZMod p)) (h_add.symm.trans (heq.trans h_mul))
  have hm_ex : m ∥ n := ⟨⟨p, by rw [hn_eq, mul_comm]⟩,
    by rw [hn_eq, mul_comm, Nat.mul_div_right p (by omega)]; exact hcop.symm⟩
  have h0 : ZMod.castHom hp_ex.dvd (ZMod p) (TauCeti.exactDivisorIdempotent n m) = 0 := by
    have hdiv : n / m = p := by rw [hn_eq, mul_comm, Nat.mul_div_right p (by omega)]
    exact hdiv ▸ hm_ex.castHom_exactDivisorIdempotent_right
  rw [h0, hp_ex.castHom_exactDivisorIdempotent_left] at h_cast
  have hp_gt1 : Fact (1 < p) := ⟨by omega⟩
  exact zero_ne_one h_cast

/-- Counterexample in `ZMod 7` (`k = 1`, `p = 7`, `m = 1`, `n = 7 ≥ 6`): omitting `2 ≤ m` from
the distinct-idempotent existence statement leaves `m = 1` valid alongside `n ≥ 6`, yet there is
no `1 ≤ r ≤ 6` making `(r * 1 + 1 : ZMod 7)` and `((7 - r) * 1 : ZMod 7)` nontrivial
idempotents. -/
theorem counterexample_lemma_4_2 :
    1 ≤ (1 : ℕ) ∧ (∀ i : Fin 1, (![7] i).Prime) ∧
    Function.Injective (![7] : Fin 1 → ℕ) ∧ (∀ i : Fin 1, 1 ≤ ![1] i) ∧
    (∀ i : Fin 1, Nat.Coprime (![7] i) 1) ∧
    (∏ i : Fin 1, ![7] i ^ ![1] i) = 7 ∧ 7 * 1 = 7 ∧ 6 ≤ 7 ∧
    ¬ ∃ r : ℕ, 1 ≤ r ∧ r ≤ 7 - 1 ∧
      IsNontrivialIdempotent ((r * 1 + 1 : ℕ) : ZMod 7) ∧
      IsNontrivialIdempotent (((7 - r) * 1 : ℕ) : ZMod 7) := by
  refine ⟨by norm_num, fun i ↦ by fin_cases i; norm_num,
    fun i j _ ↦ Subsingleton.elim i j, fun i ↦ by fin_cases i; norm_num,
    fun i ↦ by fin_cases i; decide, by rw [Fin.prod_univ_one]; norm_num,
    by norm_num, by norm_num, ?_⟩
  rintro ⟨r, hr1, hrp, hr_idem, _⟩
  have h1 : IsNontrivialIdempotent ((r + 1 : ℕ) : ZMod 7) := by simpa using hr_idem
  have hdvd : 7 ∣ (r + 1) ^ 2 - (r + 1) := isIdempotentElem_natCast_iff_dvd.mp h1.1
  have hsq : (r + 1) ^ 2 - (r + 1) = (r + 1) * r := by
    have hmul : (r + 1) ^ 2 = (r + 1) * r + (r + 1) := by ring
    omega
  rw [hsq] at hdvd
  rcases Nat.prime_seven.dvd_mul.mp hdvd with h7 | h7
  · exact h1.2.1 ((ZMod.natCast_eq_zero_iff (r + 1) 7).mpr h7)
  · have hle : 7 ≤ r := Nat.le_of_dvd (by omega) h7
    omega

/-- Image of `idempotentFamily p_ α h` in subsets of `n.primeFactors` under
`TauCeti.Nat.ExactDivisor.primeFactorsEquiv` and `isIdempotentElemEquivExactDivisor`. -/
theorem mem_primeFactorsEquiv_idempotentFamily_iff
    {k : ℕ} {p_ α : Fin k → ℕ}
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {h : ℕ} (hh1 : 1 ≤ h) (hhk : h ≤ k - 1)
    {T : {s : Finset ℕ // s ⊆ (∏ i : Fin k, p_ i ^ α i).primeFactors}} :
    (((isIdempotentElemEquivExactDivisor
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp_prime i).ne_zero)).symm
        ((TauCeti.Nat.ExactDivisor.primeFactorsEquiv (∏ i : Fin k, p_ i ^ α i)).symm T) :
          ZMod (∏ i : Fin k, p_ i ^ α i))) ∈ idempotentFamily p_ α h ↔
      T.1.card = h ∨ T.1.card = k - h := by
  let n := ∏ i : Fin k, p_ i ^ α i
  have hn0 : n ≠ 0 := (prod_primePow_pos p_ α hp_prime).ne'
  have hpf_univ : n.primeFactors = Finset.univ.image p_ := by
    simpa [n, splitProd_def] using primeFactors_splitProd p_ α hp_prime hα Finset.univ
  have h_inj_img : ∀ A : Finset (Fin k), (A.image p_).card = A.card := fun A ↦
    Finset.card_image_of_injective A hp_inj
  have h_pre_eq : ∀ s : Finset ℕ, s ⊆ Finset.univ.image p_ →
      (Finset.univ.filter fun i : Fin k ↦ p_ i ∈ s).image p_ = s := by
    intro s hs
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hqs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hqs)
      exact ⟨i, hqs, rfl⟩
  rw [mem_idempotentFamily_iff]
  constructor
  · rintro ⟨S, hS_card, he⟩
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases he with he_add | he_mul
    · have hsub_eq :
          (isIdempotentElemEquivExactDivisor hn0).symm
            ((TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).symm T) =
            ⟨splitIdemAddOne p_ α S,
              isIdempotentElem_splitIdemAddOne p_ α hp_prime hp_inj hα hS_ne⟩ :=
        Subtype.ext he_add
      have hT_eq := congrArg
        (fun x ↦ (TauCeti.Nat.ExactDivisor.primeFactorsEquiv n
          (isIdempotentElemEquivExactDivisor hn0 x)).1) hsub_eq
      rw [(isIdempotentElemEquivExactDivisor hn0).apply_symm_apply,
        (TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).apply_symm_apply,
        primeFactorsEquiv_splitIdemAddOne p_ α hp_prime hp_inj hα hS_ne] at hT_eq
      right
      rw [hT_eq, h_inj_img, Finset.card_compl, Fintype.card_fin, hS_card]
    · have hsub_eq :
          (isIdempotentElemEquivExactDivisor hn0).symm
            ((TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).symm T) =
            ⟨splitIdemMul p_ α S,
              isIdempotentElem_splitIdemMul p_ α hp_prime hp_inj hα hS_ne⟩ :=
        Subtype.ext he_mul
      have hT_eq := congrArg
        (fun x ↦ (TauCeti.Nat.ExactDivisor.primeFactorsEquiv n
          (isIdempotentElemEquivExactDivisor hn0 x)).1) hsub_eq
      rw [(isIdempotentElemEquivExactDivisor hn0).apply_symm_apply,
        (TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).apply_symm_apply,
        primeFactorsEquiv_splitIdemMul p_ α hp_prime hp_inj hα hS_ne] at hT_eq
      left
      rw [hT_eq, h_inj_img, hS_card]
  · intro hcard
    have hT_sub : T.1 ⊆ Finset.univ.image p_ := hpf_univ ▸ T.2
    rcases hcard with hT_h | hT_kh
    · let S : Finset (Fin k) := Finset.univ.filter fun i ↦ p_ i ∈ T.1
      have hS_img : S.image p_ = T.1 := h_pre_eq T.1 hT_sub
      have hS_card : S.card = h := by rw [← h_inj_img S, hS_img, hT_h]
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨S, hS_card, Or.inr ?_⟩
      have h_equiv_eq :
          TauCeti.Nat.ExactDivisor.primeFactorsEquiv n
            (isIdempotentElemEquivExactDivisor hn0
              ⟨splitIdemMul p_ α S,
                isIdempotentElem_splitIdemMul p_ α hp_prime hp_inj hα hS_ne⟩) =
            T := by
        refine Subtype.ext ?_
        rw [primeFactorsEquiv_splitIdemMul p_ α hp_prime hp_inj hα hS_ne, hS_img]
      have h_sub_eq := congrArg
        (fun y ↦ ((isIdempotentElemEquivExactDivisor hn0).symm
          ((TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).symm y) : ZMod n))
        h_equiv_eq
      rw [(TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).symm_apply_apply,
        (isIdempotentElemEquivExactDivisor hn0).symm_apply_apply] at h_sub_eq
      exact h_sub_eq.symm
    · let S : Finset (Fin k) := Finset.univ.filter fun i ↦ p_ i ∉ T.1
      have hSc : Sᶜ = Finset.univ.filter fun i ↦ p_ i ∈ T.1 := by
        ext i; simp [S]
      have hSc_img : Sᶜ.image p_ = T.1 := by rw [hSc]; exact h_pre_eq T.1 hT_sub
      have hSc_card : Sᶜ.card = k - h := by rw [← h_inj_img Sᶜ, hSc_img, hT_kh]
      have hS_card : S.card = h := by
        have := Finset.card_compl S
        rw [Fintype.card_fin] at this
        omega
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨S, hS_card, Or.inl ?_⟩
      have h_equiv_eq :
          TauCeti.Nat.ExactDivisor.primeFactorsEquiv n
            (isIdempotentElemEquivExactDivisor hn0
              ⟨splitIdemAddOne p_ α S,
                isIdempotentElem_splitIdemAddOne p_ α hp_prime hp_inj hα hS_ne⟩) =
            T := by
        refine Subtype.ext ?_
        rw [primeFactorsEquiv_splitIdemAddOne p_ α hp_prime hp_inj hα hS_ne, hSc_img]
      have h_sub_eq := congrArg
        (fun y ↦ ((isIdempotentElemEquivExactDivisor hn0).symm
          ((TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).symm y) : ZMod n))
        h_equiv_eq
      rw [(TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).symm_apply_apply,
        (isIdempotentElemEquivExactDivisor hn0).symm_apply_apply] at h_sub_eq
      exact h_sub_eq.symm

private lemma card_idempotentFamily_eq_card_subsets
    {k : ℕ} {p_ α : Fin k → ℕ}
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {h : ℕ} (hh1 : 1 ≤ h) (hhk : h ≤ k - 1) :
    (idempotentFamily p_ α h).card =
      ((∏ i : Fin k, p_ i ^ α i).primeFactors.powersetCard h ∪
        (∏ i : Fin k, p_ i ^ α i).primeFactors.powersetCard (k - h)).card := by
  let n := ∏ i : Fin k, p_ i ^ α i
  have hn0 : n ≠ 0 := (prod_primePow_pos p_ α hp_prime).ne'
  let subIdem := {e : ZMod n // e ∈ idempotentFamily p_ α h}
  let subSets := {s : Finset ℕ //
    s ∈ n.primeFactors.powersetCard h ∪ n.primeFactors.powersetCard (k - h)}
  have hsub_pf : ∀ s ∈ n.primeFactors.powersetCard h ∪ n.primeFactors.powersetCard (k - h),
      s ⊆ n.primeFactors := fun s hs ↦ by
    rcases Finset.mem_union.mp hs with hs1 | hs2
    · exact (Finset.mem_powersetCard.mp hs1).1
    · exact (Finset.mem_powersetCard.mp hs2).1
  let f : subIdem → subSets := fun e ↦
    let he_idem : IsIdempotentElem e.1 :=
      (isNontrivialIdempotent_of_mem_idempotentFamily p_ α hp_prime hp_inj hα hh1 hhk e.2).1
    let T := TauCeti.Nat.ExactDivisor.primeFactorsEquiv n
      (isIdempotentElemEquivExactDivisor hn0 ⟨e.1, he_idem⟩)
    ⟨T.1, by
      have hT_back :
          (((isIdempotentElemEquivExactDivisor hn0).symm
            ((TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).symm T) : ZMod n)) = e.1 := by
        simp [T]
      have hmem :
          (((isIdempotentElemEquivExactDivisor hn0).symm
            ((TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).symm T) : ZMod n)) ∈
              idempotentFamily p_ α h := hT_back.symm ▸ e.2
      have hcard := (mem_primeFactorsEquiv_idempotentFamily_iff
        hp_prime hp_inj hα hh1 hhk).mp hmem
      exact Finset.mem_union.mpr (hcard.elim
        (fun h1 ↦ Or.inl (Finset.mem_powersetCard.mpr ⟨T.2, h1⟩))
        (fun h2 ↦ Or.inr (Finset.mem_powersetCard.mpr ⟨T.2, h2⟩)))⟩
  let g : subSets → subIdem := fun s ↦
    let T : {t : Finset ℕ // t ⊆ n.primeFactors} := ⟨s.1, hsub_pf s.1 s.2⟩
    let e := ((isIdempotentElemEquivExactDivisor hn0).symm
      ((TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).symm T))
    ⟨e.1, by
      refine (mem_primeFactorsEquiv_idempotentFamily_iff hp_prime hp_inj hα hh1 hhk).mpr ?_
      rcases Finset.mem_union.mp s.2 with hs1 | hs2
      · exact Or.inl (Finset.mem_powersetCard.mp hs1).2
      · exact Or.inr (Finset.mem_powersetCard.mp hs2).2⟩
  have hfg : Equiv subIdem subSets :=
    { toFun := f
      invFun := g
      left_inv := fun e ↦ Subtype.ext <| by
        dsimp only [f, g]
        rw [(TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).symm_apply_apply,
          (isIdempotentElemEquivExactDivisor hn0).symm_apply_apply]
      right_inv := fun s ↦ Subtype.ext <| by
        dsimp only [f, g]
        have h1 := congrArg (fun x : {t : Finset ℕ // t ⊆ n.primeFactors} ↦ x.1)
          ((TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).apply_symm_apply ⟨s.1, hsub_pf s.1 s.2⟩)
        rw [(isIdempotentElemEquivExactDivisor hn0).apply_symm_apply]
        exact h1 }
  rw [← Fintype.card_coe (idempotentFamily p_ α h),
    ← Fintype.card_coe (n.primeFactors.powersetCard h ∪ n.primeFactors.powersetCard (k - h))]
  exact Fintype.card_congr hfg

/-- When `1 ≤ h ≤ k - 1` (hence `2 ≤ k`) and `2 * h ≠ k`, `|h_+| = 2 * Nat.choose k h`. -/
theorem card_idempotentFamily_ne_half
    {k : ℕ} {p_ α : Fin k → ℕ}
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) {h : ℕ} (hh1 : 1 ≤ h) (hhk : h ≤ k - 1) (h_half : 2 * h ≠ k) :
    (idempotentFamily p_ α h).card = 2 * Nat.choose k h := by
  let n := ∏ i : Fin k, p_ i ^ α i
  have hpf_card : n.primeFactors.card = k := by
    have hpf : n.primeFactors = Finset.univ.image p_ := by
      simpa [n, splitProd_def] using primeFactors_splitProd p_ α hp_prime hα Finset.univ
    rw [hpf, Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  have hne_kh : h ≠ k - h := by omega
  have hdisj : Disjoint (n.primeFactors.powersetCard h) (n.primeFactors.powersetCard (k - h)) :=
    Finset.disjoint_powersetCard_of_ne hne_kh _ _
  rw [card_idempotentFamily_eq_card_subsets hp_prime hp_inj hα hh1 hhk,
    Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_powersetCard,
    hpf_card, Nat.choose_symm (by omega : h ≤ k), two_mul]

/-- When `1 ≤ h ≤ k - 1` (hence `2 ≤ k`) and `2 * h = k`, `|h_+| = Nat.choose k h`. -/
theorem card_idempotentFamily_eq_half
    {k : ℕ} {p_ α : Fin k → ℕ}
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) {h : ℕ} (hh1 : 1 ≤ h) (hhk : h ≤ k - 1) (h_half : 2 * h = k) :
    (idempotentFamily p_ α h).card = Nat.choose k h := by
  let n := ∏ i : Fin k, p_ i ^ α i
  have hpf_card : n.primeFactors.card = k := by
    have hpf : n.primeFactors = Finset.univ.image p_ := by
      simpa [n, splitProd_def] using primeFactors_splitProd p_ α hp_prime hα Finset.univ
    rw [hpf, Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  have hkh : k - h = h := by omega
  rw [card_idempotentFamily_eq_card_subsets hp_prime hp_inj hα hh1 hhk, hkh,
    Finset.union_idempotent, Finset.card_powersetCard, hpf_card]

/-- If `g + h = k` with `1 ≤ g` and `1 ≤ h`, then `idempotentFamily p_ α g =
idempotentFamily p_ α h`. -/
theorem idempotentFamily_eq_of_add_eq
    {k : ℕ} {p_ α : Fin k → ℕ}
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) {g h : ℕ} (hg1 : 1 ≤ g) (hh1 : 1 ≤ h) (hgh_eq : g + h = k) :
    idempotentFamily p_ α g = idempotentFamily p_ α h := by
  ext e
  rw [mem_idempotentFamily_iff, mem_idempotentFamily_iff]
  constructor
  · rintro ⟨S, hS_card, he⟩
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_compl, Fintype.card_fin]; omega)
    refine ⟨Sᶜ, by rw [Finset.card_compl, Fintype.card_fin]; omega, ?_⟩
    rw [splitIdemAddOne_compl p_ α hp_prime hp_inj hα hS_ne hSc_ne,
      splitIdemMul_compl p_ α hp_prime hp_inj hα hS_ne hSc_ne]
    exact he.symm
  · rintro ⟨S, hS_card, he⟩
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_compl, Fintype.card_fin]; omega)
    refine ⟨Sᶜ, by rw [Finset.card_compl, Fintype.card_fin]; omega, ?_⟩
    rw [splitIdemAddOne_compl p_ α hp_prime hp_inj hα hS_ne hSc_ne,
      splitIdemMul_compl p_ α hp_prime hp_inj hα hS_ne hSc_ne]
    exact he.symm

/-- If `1 ≤ g, h < k`, `g ≠ h`, and `g + h ≠ k`, then `idempotentFamily p_ α g` and
`idempotentFamily p_ α h` are disjoint. -/
theorem disjoint_idempotentFamily
    {k : ℕ} {p_ α : Fin k → ℕ}
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) {g h : ℕ} (hg1 : 1 ≤ g) (hgk : g < k)
    (hh1 : 1 ≤ h) (hhk : h < k) (hne : g ≠ h) (hadd_ne : g + h ≠ k) :
    Disjoint (idempotentFamily p_ α g) (idempotentFamily p_ α h) := by
  let n := ∏ i : Fin k, p_ i ^ α i
  have hn0 : n ≠ 0 := (prod_primePow_pos p_ α hp_prime).ne'
  rw [Finset.disjoint_left]
  intro e heg heh
  have he_idem : IsIdempotentElem e :=
    (isNontrivialIdempotent_of_mem_idempotentFamily p_ α hp_prime hp_inj hα hg1 (by omega) heg).1
  let T := TauCeti.Nat.ExactDivisor.primeFactorsEquiv n
    (isIdempotentElemEquivExactDivisor hn0 ⟨e, he_idem⟩)
  have he_back :
      (((isIdempotentElemEquivExactDivisor hn0).symm
        ((TauCeti.Nat.ExactDivisor.primeFactorsEquiv n).symm T) : ZMod n)) = e := by
    simp [T]
  have hg_card := (mem_primeFactorsEquiv_idempotentFamily_iff
    hp_prime hp_inj hα hg1 (by omega)).mp (he_back.symm ▸ heg)
  have hh_card := (mem_primeFactorsEquiv_idempotentFamily_iff
    hp_prime hp_inj hα hh1 (by omega)).mp (he_back.symm ▸ heh)
  omega

/-- Equivalent set-intersection phrasing of family disjointness: `idempotentFamily p_ α g ∩
idempotentFamily p_ α h = ∅` whenever `1 ≤ g, h < k`, `g ≠ h`, and `g + h ≠ k`. -/
theorem inter_idempotentFamily_eq_empty
    {k : ℕ} {p_ α : Fin k → ℕ}
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) {g h : ℕ} (hg1 : 1 ≤ g) (hgk : g < k)
    (hh1 : 1 ≤ h) (hhk : h < k) (hne : g ≠ h) (hadd_ne : g + h ≠ k) :
    idempotentFamily p_ α g ∩ idempotentFamily p_ α h = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp
    (disjoint_idempotentFamily hp_prime hp_inj hα hg1 hgk hh1 hhk hne hadd_ne)

end Papers.arxiv_2410_14576
