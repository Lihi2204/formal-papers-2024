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

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Papers.arxiv_2408_08427.AlmostAbelian
import Papers.arxiv_2408_08427.AutomorphismSplitting
import Papers.arxiv_2408_08427.NilpotentNumbers
import Papers.arxiv_2408_08427.SemidirectConstructions

/-!
# Almost Cyclic Numbers, Remark 2.4, and Almost Nilpotent Numbers

This module formalizes under standard Lean axioms the repaired characterization of almost cyclic
numbers and two-group orders, Remark 2.4 separating almost abelian numbers from almost cyclic and
cyclic numbers at $n = 75$, and Theorem 2.5 characterizing almost nilpotent numbers in the
cube-free setting, following Iulia Cătălina Pleşca and Marius Tărnăuceanu, "Almost abelian
numbers" (`arXiv:2408.08427`).

## Main declarations

- `Papers.arxiv_2408_08427.isAlmostCyclicNumber_iff_sit1_or_abelianOneSquare`,
  `Papers.arxiv_2408_08427.hasTwoGroupsOfOrder_iff_sit1_or_abelianOneSquare`: repaired
  characterizations of `IsAlmostCyclicNumber.{u} n` and `HasTwoGroupsOfOrder.{u} n` as
  `Sit1Factorization n ∨ AbelianOneSquareFactorization n`.
- `Papers.arxiv_2408_08427.isAbelianNumber_or_isAlmostAbelianNumber_of_isAlmostCyclicNumber`,
  `Papers.arxiv_2408_08427.not_isAlmostCyclicNumber_seventyFive`,
  `Papers.arxiv_2408_08427.not_isCyclicNumber_seventyFive`,
  `Papers.arxiv_2408_08427.remark_seventyFive_almostAbelian_not_almostCyclic_or_cyclic`:
  Remark 2.4 and its separating example $n = 75$.
- `Papers.arxiv_2408_08427.isAlmostNilpotentNumber_of_isAlmostAbelianNumber`,
  `Papers.arxiv_2408_08427.isAlmostNilpotentNumber_iff_isAlmostAbelianNumber_of_cubefree`,
  `Papers.arxiv_2408_08427.isAlmostNilpotentNumber_iff_sit1_or_sit2Prime_of_cubefree`:
  unconditional sufficiency and cube-free equivalence of Theorem 2.5.
- `Papers.arxiv_2408_08427.isAlmostCyclicNumber_six`,
  `Papers.arxiv_2408_08427.isAlmostNilpotentNumber_seventyFive`: intended-domain benchmark
  checks.

## Source correspondence

- `paper_Bull._Aust..tex` (`arXiv:2408.08427`):
  - Theorem (L121-137) and `\label{cor}` (L139-141):
    `isAlmostCyclicNumber_iff_sit1_or_abelianOneSquare`,
    `hasTwoGroupsOfOrder_iff_sit1_or_abelianOneSquare`.
  - Remark 2.4 (L278-281):
    `isAbelianNumber_or_isAlmostAbelianNumber_of_isAlmostCyclicNumber`,
    `not_isAlmostCyclicNumber_seventyFive`, `not_isCyclicNumber_seventyFive`,
    `remark_seventyFive_almostAbelian_not_almostCyclic_or_cyclic`.
  - Theorem 2.5 (L282-300):
    `isAlmostNilpotentNumber_of_isAlmostAbelianNumber`,
    `isAlmostNilpotentNumber_iff_isAlmostAbelianNumber_of_cubefree`,
    `isAlmostNilpotentNumber_iff_sit1_or_sit2Prime_of_cubefree`.

## Formalization Notes

- The surveyed theorem (L121-137) and `\label{cor}` (L139-141) omit abelian almost cyclic
  numbers with a unique squared prime factor (`AbelianOneSquareFactorization`, witnessed at
  $n = 4$ and $n = 45$ in `ErrataWitnesses.lean`) while including `Sit2Factorization` (false at
  $n = 147$). The repaired theorems replace `(sit2)` with `AbelianOneSquareFactorization n`.
- Theorem 2.5 (L282-284) omits cube-freeness in the `⇒` direction (false at non-cube-free
  $n = 405$, witnessed in `ErrataWitnesses.lean`) and uses printed `\label{sit2'}` without
  $p_i \nmid p_j - 1$ (false at $n = 18$, witnessed in `ErrataWitnesses.lean`). The formalization
  proves the unconditional `⇐` implication and the repaired equivalences under `n.Cubefree` and
  `Sit2PrimeFactorization n`.
-/

public section

namespace Papers.arxiv_2408_08427

universe u

/-! ### 1. Group-theoretic and arithmetic helpers -/

private lemma natCard_zmod (m : ℕ) [NeZero m] : Nat.card (Multiplicative (ZMod m)) = m := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private lemma pow_natCard_eq_one {H : Type*} [Group H] {k : ℕ} (hk : Nat.card H ∣ k) (x : H) :
    x ^ k = 1 := by
  obtain ⟨c, rfl⟩ := hk
  rw [pow_mul, pow_card_eq_one', one_pow]

private lemma isMulCommutative_iff_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : IsMulCommutative G₁ ↔ IsMulCommutative G₂ := by
  constructor
  · intro _
    refine ⟨⟨fun a b ↦ e.symm.injective ?_⟩⟩
    rw [map_mul, map_mul, mul_comm']
  · intro _
    refine ⟨⟨fun a b ↦ e.injective ?_⟩⟩
    rw [map_mul, map_mul, mul_comm']

private lemma isNilpotent_iff_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : Group.IsNilpotent G₁ ↔ Group.IsNilpotent G₂ :=
  ⟨fun _ ↦ Group.nilpotent_of_mulEquiv e, fun _ ↦ Group.nilpotent_of_mulEquiv e.symm⟩

private lemma pow_prime_eq_one_galoisField {p d : ℕ} [Fact p.Prime]
    (x : Multiplicative (GaloisField p d)) : x ^ p = 1 :=
  Multiplicative.toAdd.injective <| by
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero (GaloisField p d) p, zero_mul]

private lemma not_isCyclic_zmod_prod_self {p : ℕ} (hp : p.Prime) :
    ¬ IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod p)) := fun _ ↦ by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator
    (α := Multiplicative (ZMod p) × Multiplicative (ZMod p))
  have hord : orderOf g = p ^ 2 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_prod, natCard_zmod, sq]
  have hpow : g ^ p = 1 := Prod.ext
    (Multiplicative.toAdd.injective (by simp)) (Multiplicative.toAdd.injective (by simp))
  have hdvd : p ^ 2 ∣ p := hord ▸ orderOf_dvd_of_pow_eq_one hpow
  have hle : p ^ 2 ≤ p ^ 1 := (Nat.le_of_dvd hp.pos hdvd).trans (by simp)
  exact absurd ((Nat.pow_le_pow_iff_right hp.one_lt).mp hle) (by omega)

private lemma not_dvd_div_sq_of_cubefree {n p m : ℕ} (hcf : n.Cubefree) (hp : p.Prime)
    (hmul : p ^ 2 * m = n) : ¬ (p ∣ m) := fun hpm ↦
  (Nat.cubefree_iff.mp hcf p hp) <| by
    rw [← hmul, show p ^ 3 = p ^ 2 * p by ring]
    exact mul_dvd_mul_left (p ^ 2) hpm

private lemma not_mulEquiv_galoisField_zmod_prod {p q m₁ m₂ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hndvd : ¬ (p ∣ m₁))
    (hmul : p ^ 2 * m₁ = q ^ 2 * m₂) :
    ¬ Nonempty ((Multiplicative (GaloisField p 2) × Multiplicative (ZMod m₁)) ≃*
      (Multiplicative (GaloisField q 2) × Multiplicative (ZMod m₂))) := by
  rintro ⟨e⟩
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have : NeZero m₁ := ⟨hm₁.ne'⟩
  have : NeZero m₂ := ⟨hm₂.ne'⟩
  have hpow : ∀ x : Multiplicative (GaloisField p 2) × Multiplicative (ZMod m₁),
      x ^ (p * m₁) = 1 := fun ⟨a, b⟩ ↦ by
    refine Prod.ext ?_ ?_
    · change a ^ (p * m₁) = 1
      rw [pow_mul, pow_prime_eq_one_galoisField, one_pow]
    · change b ^ (p * m₁) = 1
      rw [mul_comm, pow_mul, pow_natCard_eq_one (by rw [natCard_zmod]) b, one_pow]
  have hcop : Nat.Coprime (p ^ 2) (q ^ 2) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow 2 2
  have hp2_dvd : p ^ 2 ∣ m₂ := hcop.dvd_of_dvd_mul_left ⟨m₁, hmul.symm⟩
  set k := m₂ / p ^ 2
  have hk_mul : p ^ 2 * k = m₂ := Nat.mul_div_cancel' hp2_dvd
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk_mul; omega
  let y : Multiplicative (GaloisField q 2) × Multiplicative (ZMod m₂) :=
    (1, (Multiplicative.ofAdd (1 : ZMod m₂)) ^ k)
  have hy_pow : y ^ (p * m₁) = 1 := by
    rw [← e.apply_symm_apply y, ← map_pow, hpow, map_one]
  have hsnd : (Multiplicative.ofAdd (1 : ZMod m₂)) ^ (k * (p * m₁)) = 1 := by
    rw [pow_mul]
    simpa [y, Prod.pow_snd] using congrArg Prod.snd hy_pow
  have hord : orderOf (Multiplicative.ofAdd (1 : ZMod m₂)) = m₂ := by
    change addOrderOf (1 : ZMod m₂) = m₂
    simp
  have hm₂_dvd : k * p ^ 2 ∣ k * (p * m₁) := by
    rw [mul_comm k (p ^ 2), hk_mul, ← hord]
    exact orderOf_dvd_of_pow_eq_one hsnd
  have hp2_dvd_pm : p * p ∣ p * m₁ := by
    rw [← sq]
    exact Nat.dvd_of_mul_dvd_mul_left hk_pos hm₂_dvd
  exact hndvd (Nat.dvd_of_mul_dvd_mul_left hp.pos hp2_dvd_pm)

/-! ### 2. Repaired Theorem (L121–137) and Corollary `\label{cor}` (L139–141) -/

private lemma isAlmostCyclicNumber_zero_of_sit1 {n : ℕ} (h1 : Sit1Factorization n) :
    IsAlmostCyclicNumber.{0} n := by
  obtain ⟨hn, hfac1, _⟩ := sit1Factorization_iff.mp h1
  have hsq : Squarefree n := (squarefree_iff_forall_factorization_eq_one hn).mpr hfac1
  have hAA : IsAlmostAbelianNumber.{0} n :=
    isAlmostAbelianNumber_iff_sit1_or_sit2Prime.mpr (Or.inl h1)
  obtain ⟨_, G₀, instG₀, hc₀, hnc₀, hall⟩ := isAlmostAbelianNumber_iff.mp hAA
  let _ : Group G₀ := instG₀
  have hncyc₀ : ¬ IsCyclic G₀ := fun hcyc ↦ hnc₀ (let _ := hcyc; inferInstance)
  rw [isAlmostCyclicNumber_iff]
  refine ⟨hn, G₀, instG₀, hc₀, hncyc₀, fun G _ hcG hncycG ↦ ?_⟩
  have hncG : ¬ IsMulCommutative G := fun _ ↦
    hncycG (isCyclic_of_isMulCommutative_of_squarefree (hcG ▸ hn) (hcG ▸ hsq))
  exact hall G hcG hncG

private lemma isAlmostCyclicNumber_zero_of_abelianOneSquare {n : ℕ}
    (h2 : AbelianOneSquareFactorization n) : IsAlmostCyclicNumber.{0} n := by
  obtain ⟨hnf, j, hj_mem, hj2, hrest⟩ := abelianOneSquareFactorization_iff.mp h2
  have hn : 0 < n := (hasNilpotentFactorization_iff.mp hnf).1
  have hj : j.Prime := Nat.prime_of_mem_primeFactors hj_mem
  have hcf : n.Cubefree := cubefree_iff_pos_and_factorization_le_two.mpr ⟨hn, fun l hl ↦ by
    by_cases hlj : l = j
    · rw [hlj, hj2]
    · have := hrest l hl hlj
      omega⟩
  have hj2_dvd : j ^ 2 ∣ n := (hj.pow_dvd_iff_le_factorization hn.ne').mpr hj2.symm.le
  set m := n / j ^ 2
  have hm_mul : j ^ 2 * m = n := Nat.mul_div_cancel' hj2_dvd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_mul; omega
  have hj_ndvd : ¬ (j ∣ m) := not_dvd_div_sq_of_cubefree hcf hj hm_mul
  have hj_cop : j.Coprime m := hj.coprime_iff_not_dvd.mpr hj_ndvd
  have hm_sq : Squarefree m :=
    (squarefree_iff_forall_factorization_eq_one hm_pos).mpr fun l hl ↦ by
      have hl_p := Nat.prime_of_mem_primeFactors hl
      have hl_dvd := Nat.dvd_of_mem_primeFactors hl
      have hl_n : l ∈ n.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hl_p, hl_dvd.trans ⟨j ^ 2, hm_mul.symm.trans (mul_comm _ _)⟩, hn.ne'⟩
      have hlj : l ≠ j := fun heq ↦ hj_ndvd (heq ▸ hl_dvd)
      have hle : m.factorization l ≤ n.factorization l :=
        (Nat.factorization_le_iff_dvd hm_pos.ne' hn.ne').mpr
          ⟨j ^ 2, hm_mul.symm.trans (mul_comm _ _)⟩ l
      have hpos := hl_p.factorization_pos_of_dvd hm_pos.ne' hl_dvd
      have h1 := hrest l hl_n hlj
      omega
  have : NeZero j := ⟨hj.ne_zero⟩
  have : NeZero m := ⟨hm_pos.ne'⟩
  let B₀ : Type :=
    (Multiplicative (ZMod j) × Multiplicative (ZMod j)) × Multiplicative (ZMod m)
  have hcB₀ : Nat.card B₀ = n := by
    rw [Nat.card_prod, Nat.card_prod, natCard_zmod, natCard_zmod, ← sq, hm_mul]
  have hncycB₀ : ¬ IsCyclic B₀ := fun _ ↦ not_isCyclic_zmod_prod_self hj
    (isCyclic_of_surjective
      (MonoidHom.fst (Multiplicative (ZMod j) × Multiplicative (ZMod j))
        (Multiplicative (ZMod m)))
      Prod.fst_surjective)
  rw [isAlmostCyclicNumber_iff]
  refine ⟨hn, B₀, inferInstance, hcB₀, hncycB₀, fun G _ hcG hncycG ↦ ?_⟩
  have : IsMulCommutative G :=
    isMulCommutative_of_cubefree_of_hasNilpotentFactorization (hcG ▸ hcf) (hcG ▸ hnf)
  rcases nonempty_mulEquiv_of_comm_prime_sq_mul_squarefree hj hm_pos hm_sq hj_cop
      (hcG.trans hm_mul.symm) with ⟨⟨eC⟩⟩ | hB
  · have : NeZero (j ^ 2 * m) := ⟨(mul_pos (pow_pos hj.pos 2) hm_pos).ne'⟩
    exact absurd (isCyclic_of_surjective eC.symm eC.symm.surjective) hncycG
  · exact hB

private lemma sit1_or_abelianOneSquare_of_isAlmostCyclicNumber {n : ℕ}
    (hAC : IsAlmostCyclicNumber.{0} n) :
    Sit1Factorization n ∨ AbelianOneSquareFactorization n := by
  obtain ⟨hn, G₀, instG₀, hc₀, hncyc₀, hall⟩ := isAlmostCyclicNumber_iff.mp hAC
  let _ : Group G₀ := instG₀
  by_cases hsq : Squarefree n
  · have hnc₀ : ¬ IsMulCommutative G₀ := fun _ ↦
      hncyc₀ (isCyclic_of_isMulCommutative_of_squarefree (hc₀ ▸ hn) (hc₀ ▸ hsq))
    have hAA : IsAlmostAbelianNumber.{0} n := isAlmostAbelianNumber_iff.mpr
      ⟨hn, G₀, instG₀, hc₀, hnc₀, fun G _ hcG hncG ↦
        hall G hcG (fun hcyc ↦ hncG (let _ := hcyc; inferInstance))⟩
    rcases isAlmostAbelianNumber_iff_sit1_or_sit2Prime.mp hAA with h1 | h2
    · exact Or.inl h1
    · obtain ⟨_, j, hj, hj2, _⟩ := sit2PrimeFactorization_iff.mp h2
      have h1 := (squarefree_iff_forall_factorization_eq_one hn).mp hsq j hj
      omega
  · rw [squarefree_iff_forall_factorization_eq_one hn] at hsq
    push Not at hsq
    obtain ⟨p, hp_mem, hp_ne1⟩ := hsq
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hp_pos : 0 < n.factorization p :=
      hp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
    have hp2_le : 2 ≤ n.factorization p := by omega
    have hp2_dvd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr hp2_le
    set m := n / p ^ 2
    have hm_mul : p ^ 2 * m = n := Nat.mul_div_cancel' hp2_dvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_mul; omega
    have : NeZero m := ⟨hm_pos.ne'⟩
    let A₀ : Type := Multiplicative (GaloisField p 2) × Multiplicative (ZMod m)
    have hcA₀ : Nat.card A₀ = n := by
      rw [Nat.card_prod, natCard_multiplicative_galoisField p 2 (by decide), natCard_zmod, hm_mul]
    have hncycA₀ : ¬ IsCyclic A₀ := fun _ ↦
      not_isCyclic_multiplicative_galoisField (p := p) (d := 2) (by decide)
        (isCyclic_of_surjective
          (MonoidHom.fst (Multiplicative (GaloisField p 2)) (Multiplicative (ZMod m)))
          Prod.fst_surjective)
    obtain ⟨e₀⟩ := hall A₀ hcA₀ hncycA₀
    have hcommG₀ : IsMulCommutative G₀ :=
      (isMulCommutative_iff_of_mulEquiv e₀).mp inferInstance
    have hAB : IsAbelianNumber.{0} n := isAbelianNumber_iff.mpr ⟨hn, fun G _ hcG ↦ by
      by_cases hcyc : IsCyclic G
      · exact let _ := hcyc; inferInstance
      · obtain ⟨eG⟩ := hall G hcG hcyc
        exact (isMulCommutative_iff_of_mulEquiv eG).mpr hcommG₀⟩
    obtain ⟨hcf, hnf⟩ := isAbelianNumber_iff_cubefree_and_hasNilpotentFactorization.mp hAB
    have hle2 := (cubefree_iff_pos_and_factorization_le_two.mp hcf).2
    have hp_eq2 : n.factorization p = 2 := by have := hle2 p hp_mem; omega
    have hp_ndvd : ¬ (p ∣ m) := not_dvd_div_sq_of_cubefree hcf hp hm_mul
    refine Or.inr (abelianOneSquareFactorization_iff.mpr ⟨hnf, p, hp_mem, hp_eq2, ?_⟩)
    intro q hq hqp
    have hq_p := Nat.prime_of_mem_primeFactors hq
    have hq_pos := hq_p.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hq)
    have hq_le2 := hle2 q hq
    by_contra hq_ne1
    have hq_eq2 : n.factorization q = 2 := by omega
    have hq2_dvd : q ^ 2 ∣ n := (hq_p.pow_dvd_iff_le_factorization hn.ne').mpr hq_eq2.ge
    set m₁ := n / q ^ 2
    have hm₁_mul : q ^ 2 * m₁ = n := Nat.mul_div_cancel' hq2_dvd
    have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm₁_mul; omega
    have : Fact q.Prime := ⟨hq_p⟩
    have : NeZero m₁ := ⟨hm₁_pos.ne'⟩
    let A₁ : Type := Multiplicative (GaloisField q 2) × Multiplicative (ZMod m₁)
    have hcA₁ : Nat.card A₁ = n := by
      rw [Nat.card_prod, natCard_multiplicative_galoisField q 2 (by decide), natCard_zmod,
        hm₁_mul]
    have hncycA₁ : ¬ IsCyclic A₁ := fun _ ↦
      not_isCyclic_multiplicative_galoisField (p := q) (d := 2) (by decide)
        (isCyclic_of_surjective
          (MonoidHom.fst (Multiplicative (GaloisField q 2)) (Multiplicative (ZMod m₁)))
          Prod.fst_surjective)
    obtain ⟨e₁⟩ := hall A₁ hcA₁ hncycA₁
    exact not_mulEquiv_galoisField_zmod_prod hqp.symm hm_pos hm₁_pos hp_ndvd
      (hm_mul.trans hm₁_mul.symm) ⟨e₀.trans e₁.symm⟩

/-- Repaired characterization of almost cyclic numbers (L121–137 and Corollary `\label{cor}` at
L139–141): a positive integer `n` is an almost cyclic number if and only if it satisfies
`Sit1Factorization n` or `AbelianOneSquareFactorization n`. -/
theorem isAlmostCyclicNumber_iff_sit1_or_abelianOneSquare {n : ℕ} :
    IsAlmostCyclicNumber.{u} n ↔ Sit1Factorization n ∨ AbelianOneSquareFactorization n := by
  rw [isAlmostCyclicNumber_iff_zero]
  refine ⟨sit1_or_abelianOneSquare_of_isAlmostCyclicNumber, fun h ↦ ?_⟩
  rcases h with h1 | h2
  · exact isAlmostCyclicNumber_zero_of_sit1 h1
  · exact isAlmostCyclicNumber_zero_of_abelianOneSquare h2

/-- Repaired two-group order characterization (L121–137): there are two groups of order `n` up
to isomorphism if and only if `n` satisfies `Sit1Factorization n` or
`AbelianOneSquareFactorization n`. -/
theorem hasTwoGroupsOfOrder_iff_sit1_or_abelianOneSquare {n : ℕ} :
    HasTwoGroupsOfOrder.{u} n ↔ Sit1Factorization n ∨ AbelianOneSquareFactorization n :=
  hasTwoGroupsOfOrder_iff_isAlmostCyclicNumber.trans
    isAlmostCyclicNumber_iff_sit1_or_abelianOneSquare

/-! ### 3. Remark 2.4 (`L278–281`) -/

/-- Remark 2.4: every almost cyclic number is either an abelian number or an almost abelian
number. -/
theorem isAbelianNumber_or_isAlmostAbelianNumber_of_isAlmostCyclicNumber {n : ℕ}
    (h : IsAlmostCyclicNumber.{u} n) : IsAbelianNumber.{u} n ∨ IsAlmostAbelianNumber.{u} n := by
  rw [isAlmostCyclicNumber_def] at h
  rw [isAbelianNumber_def, isAlmostAbelianNumber_def]
  exact isPNumber_or_isAlmostPNumber_of_imp
    (fun (G : Type u) [Group G] (hcyc : IsCyclic G) ↦
      let _ := hcyc; (inferInstance : IsMulCommutative G))
    (fun _ _ _ _ e ↦ isMulCommutative_iff_of_mulEquiv e) h

/-- Remark 2.4: `75` is not an almost cyclic number. -/
theorem not_isAlmostCyclicNumber_seventyFive : ¬ IsAlmostCyclicNumber.{u} 75 := by
  rw [isAlmostCyclicNumber_iff_sit1_or_abelianOneSquare]
  have h3_mem : 3 ∈ (75 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  have h5_mem : 5 ∈ (75 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  have h5_ge2 : 2 ≤ (75 : ℕ).factorization 5 :=
    ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  rintro (h1 | h2)
  · have h5_eq1 := (sit1Factorization_iff.mp h1).2.1 5 h5_mem
    omega
  · have hnf := (abelianOneSquareFactorization_iff.mp h2).1
    exact (hasNilpotentFactorization_iff_not_dvd.mp hnf).2 5 h5_mem 3 h3_mem 2 (by decide) h5_ge2
      (by decide)

/-- Remark 2.4: `75` is not a cyclic number. -/
theorem not_isCyclicNumber_seventyFive : ¬ IsCyclicNumber.{u} 75 := by
  intro hcyc
  have hab : IsAbelianNumber.{u} 75 := isAbelianNumber_of_isCyclicNumber hcyc
  have hAA : IsAlmostAbelianNumber.{u} 75 := isAlmostAbelianNumber_seventyFive
  rw [isAbelianNumber_def] at hab
  rw [isAlmostAbelianNumber_def] at hAA
  exact not_isPNumber_of_isAlmostPNumber hAA hab

/-- Remark 2.4: `75` is an almost abelian number, yet neither an almost cyclic number nor a
cyclic number. -/
theorem remark_seventyFive_almostAbelian_not_almostCyclic_or_cyclic :
    IsAlmostAbelianNumber.{u} 75 ∧ ¬ IsAlmostCyclicNumber.{u} 75 ∧ ¬ IsCyclicNumber.{u} 75 :=
  ⟨isAlmostAbelianNumber_seventyFive, not_isAlmostCyclicNumber_seventyFive,
    not_isCyclicNumber_seventyFive⟩

/-! ### 4. Theorem 2.5 (`L282–300`) -/

/-- Theorem 2.5 (`⇐` direction): every almost abelian number is an almost nilpotent number. -/
theorem isAlmostNilpotentNumber_of_isAlmostAbelianNumber {n : ℕ}
    (h : IsAlmostAbelianNumber.{u} n) : IsAlmostNilpotentNumber.{u} n := by
  have hAA : IsAlmostAbelianNumber.{u} n := h
  rw [isAlmostAbelianNumber_def] at h
  have hcases : IsNilpotentNumber.{u} n ∨ IsAlmostNilpotentNumber.{u} n := by
    rw [isNilpotentNumber_def, isAlmostNilpotentNumber_def]
    exact isPNumber_or_isAlmostPNumber_of_imp
      (fun (G : Type u) [Group G] (hcomm : IsMulCommutative G) ↦
        let _ := hcomm; CommGroup.isNilpotent)
      (fun _ _ _ _ e ↦ isNilpotent_iff_of_mulEquiv e) h
  rcases hcases with hnil | hAN
  · have hnf : HasNilpotentFactorization n :=
      isNilpotentNumber_iff_hasNilpotentFactorization.mp hnil
    have hcf : n.Cubefree := sit1Factorization_or_sit2PrimeFactorization_imp_cubefree
      (isAlmostAbelianNumber_iff_sit1_or_sit2Prime.mp hAA)
    have hab : IsAbelianNumber.{u} n :=
      isAbelianNumber_iff_cubefree_and_hasNilpotentFactorization.mpr ⟨hcf, hnf⟩
    rw [isAbelianNumber_def] at hab
    exact absurd hab (not_isPNumber_of_isAlmostPNumber h)
  · exact hAN

/-- Repaired Theorem 2.5 (equivalence for cube-free `n`): a cube-free integer `n` is an almost
nilpotent number if and only if it is an almost abelian number. -/
theorem isAlmostNilpotentNumber_iff_isAlmostAbelianNumber_of_cubefree {n : ℕ}
    (hcf : n.Cubefree) : IsAlmostNilpotentNumber.{u} n ↔ IsAlmostAbelianNumber.{u} n := by
  refine ⟨fun hAN ↦ ?_, isAlmostNilpotentNumber_of_isAlmostAbelianNumber⟩
  rw [isAlmostNilpotentNumber_iff] at hAN
  rw [isAlmostAbelianNumber_iff]
  obtain ⟨hn, G₀, instG₀, hc₀, hnnil₀, hall⟩ := hAN
  let _ : Group G₀ := instG₀
  have hnc₀ : ¬ IsMulCommutative G₀ := fun _ ↦ hnnil₀ CommGroup.isNilpotent
  refine ⟨hn, G₀, instG₀, hc₀, hnc₀, fun G _ hcG hncG ↦ ?_⟩
  have hnnilG : ¬ Group.IsNilpotent G := fun _ ↦
    hncG (isMulCommutative_of_isNilpotent_of_cubefree (hcG ▸ hcf))
  exact hall G hcG hnnilG

/-- Repaired Theorem 2.5 (explicit prime-factorization form for cube-free `n`): a cube-free
integer `n` is an almost nilpotent number if and only if `2 ≤ n.primeFactors.card` and `n`
satisfies `Sit1Factorization n` or `Sit2PrimeFactorization n`. -/
theorem isAlmostNilpotentNumber_iff_sit1_or_sit2Prime_of_cubefree {n : ℕ} (hcf : n.Cubefree) :
    IsAlmostNilpotentNumber.{u} n ↔
      2 ≤ n.primeFactors.card ∧ (Sit1Factorization n ∨ Sit2PrimeFactorization n) := by
  rw [isAlmostNilpotentNumber_iff_isAlmostAbelianNumber_of_cubefree hcf,
    isAlmostAbelianNumber_iff_sit1_or_sit2Prime]
  exact ⟨fun h ↦ ⟨sit1Factorization_or_sit2PrimeFactorization_imp_two_le_card_primeFactors h, h⟩,
    fun h ↦ h.2⟩

/-! ### 5. Intended-domain benchmark checks -/

/-- Benchmark check: `6 = 2 * 3` is an almost cyclic number (`C_6` and `S_3`). -/
theorem isAlmostCyclicNumber_six : IsAlmostCyclicNumber.{u} 6 := by
  rw [isAlmostCyclicNumber_iff_sit1_or_abelianOneSquare]
  rcases isAlmostAbelianNumber_iff_sit1_or_sit2Prime.mp (isAlmostAbelianNumber_six.{0})
    with h1 | h2
  · exact Or.inl h1
  · obtain ⟨_, j, hj, hj2, _⟩ := sit2PrimeFactorization_iff.mp h2
    have hj_p : j.Prime := Nat.prime_of_mem_primeFactors hj
    have hj_sq : j ^ 2 ∣ 6 := (hj_p.pow_dvd_iff_le_factorization (by decide)).mpr hj2.ge
    have hj_ge : 2 ≤ j := hj_p.two_le
    rcases (by omega : j = 2 ∨ 3 ≤ j) with rfl | h3
    · exact absurd hj_sq (by decide)
    · have hle : j ^ 2 ≤ 6 := Nat.le_of_dvd (by decide) hj_sq
      nlinarith

/-- Benchmark check: `75 = 3 * 5 ^ 2` is an almost nilpotent number. -/
theorem isAlmostNilpotentNumber_seventyFive : IsAlmostNilpotentNumber.{u} 75 :=
  isAlmostNilpotentNumber_of_isAlmostAbelianNumber isAlmostAbelianNumber_seventyFive

end Papers.arxiv_2408_08427

end
