module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Counting of surfaces and computational complexity in column sums of symmetric group
   character tables", arXiv:2406.17613 (v1), https://arxiv.org/abs/2406.17613v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2406_17613.ColumnSum
public import Papers.arxiv_2406_17613.DihedralFactorizations

import PaperLib.Data.Nat.DoubleFactorial
import Mathlib.Data.Finset.Powerset

/-!
# General $[2^*, 1^*]$ Diagonal Structure Constants and Column-Sum Lower Bounds

This module formalizes Sections 6.3.3 and 6.4 (`\label{theo:LowBoundsGen}`,
`\eqref{eq:MostGenBound}`, `\eqref{mu_ell}`, and `\eqref{Cmu_ell}`) of `arXiv:2406.17613v1`
under standard Lean axioms on canonical shared carriers (`Equiv.Perm`, `Nat.Partition`,
`classStructureConstant`, `columnSum`, and `columnSumNat`):

1. **Partition parity multiplicities, $\mu_\ell$ constructors, and involution counts**:
   `oddPartCount`, `evenPartCount`, `oddPairCap`, `evenPairCap`, `muEll`, and exact enumeration of
   involutions with a prescribed number of $2$-cycles (`card_perm_mul_self_eq_one_fixedPointCount`).
2. **Exact $[2^*, 1^*]$ diagonal structure constants (`\eqref{mu_ell}` and `\eqref{Cmu_ell}`)**:
   vanishing for odd partitions and off the $\mu_\ell$ family, exact splitting count
   $\delta(T_{\mu_\ell} T_{\mu_\ell} \sigma_3^*)$, and the closed-form rational evaluation
   `classStructureConstant_muEll_diag` using signed integer powers of $2$ so cases with
   $n < \mathcal{P} + 3\mathcal{Q}$ (such as $\lambda = [2^2]$) avoid subtraction truncation.
3. **General lower bound (`Theorem 10`)**: `twoOneColumnSumNat`, its exact formula
   `cast_twoOneColumnSumNat_eq_formula`, and `columnSum_lowerBound_general`.

## Main declarations

- `Papers.arxiv_2406_17613.oddPartCount`, `Papers.arxiv_2406_17613.evenPartCount`,
  `Papers.arxiv_2406_17613.oddPairCap`, `Papers.arxiv_2406_17613.evenPairCap`,
  `Papers.arxiv_2406_17613.muEll`,
  `Papers.arxiv_2406_17613.card_perm_mul_self_eq_one_fixedPointCount`.
- `Papers.arxiv_2406_17613.oddPairSum`, `Papers.arxiv_2406_17613.evenPairSum`,
  `Papers.arxiv_2406_17613.classStructureConstant_diag_eq_zero_of_not_isEvenPartition`,
  `Papers.arxiv_2406_17613.exists_muEll_or_classStructureConstant_eq_zero`,
  `Papers.arxiv_2406_17613.classStructureConstant_muEll_splitting`,
  `Papers.arxiv_2406_17613.classStructureConstant_muEll_diag`.
- `Papers.arxiv_2406_17613.twoOneColumnSumNat`,
  `Papers.arxiv_2406_17613.twoOneColumnSumNat_le_columnSumNat`,
  `Papers.arxiv_2406_17613.cast_twoOneColumnSumNat_eq_formula`,
  `Papers.arxiv_2406_17613.columnSum_lowerBound_general`.

## Source correspondence

- `Column_Sum_CC_V18.tex` (`arXiv:2406.17613v1`):
  - Sections 6.3.3 and 6.4 (`\eqref{mu_ell}`, `\eqref{Cmu_ell}`, Theorem 10
    `\label{theo:LowBoundsGen}`, `\eqref{eq:MostGenBound}`): `muEll`,
    `classStructureConstant_muEll_splitting`, `classStructureConstant_muEll_diag`,
    `twoOneColumnSumNat`, `cast_twoOneColumnSumNat_eq_formula`,
    `columnSum_lowerBound_general`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_17613

open Equiv
open scoped BigOperators Nat

/-! ### 1. Partition Parity Counts, $\mu_\ell$ Constructors, and Involution Enumeration -/

/-- Number $\mathcal{P}$ of odd parts (counted with multiplicity) of $\lambda \vdash n$. -/
def oddPartCount {n : ℕ} (lam : n.Partition) : ℕ :=
  (lam.parts.filter Odd).card

theorem oddPartCount_def {n : ℕ} (lam : n.Partition) :
    oddPartCount lam = (lam.parts.filter Odd).card := rfl

/-- Number $\mathcal{Q}$ of even parts (counted with multiplicity) of a partition
$\lambda \vdash n$. -/
def evenPartCount {n : ℕ} (lam : n.Partition) : ℕ :=
  (lam.parts.filter Even).card

theorem evenPartCount_def {n : ℕ} (lam : n.Partition) :
    evenPartCount lam = (lam.parts.filter Even).card := rfl

/-- Maximum number $\widetilde{\mathcal{P}} = \sum_{c \text{ odd}} \lfloor m_c / 2 \rfloor$ of
paired odd-length cycles of a partition $\lambda \vdash n$. -/
def oddPairCap {n : ℕ} (lam : n.Partition) : ℕ :=
  ∑ c ∈ lam.parts.toFinset.filter Odd, lam.parts.count c / 2

theorem oddPairCap_def {n : ℕ} (lam : n.Partition) :
    oddPairCap lam = ∑ c ∈ lam.parts.toFinset.filter Odd, lam.parts.count c / 2 := rfl

/-- Maximum number $\widetilde{\mathcal{Q}} = \sum_{c \text{ even}} \lfloor m_c / 2 \rfloor$ of
paired even-length cycles of a partition $\lambda \vdash n$. -/
def evenPairCap {n : ℕ} (lam : n.Partition) : ℕ :=
  ∑ c ∈ lam.parts.toFinset.filter Even, lam.parts.count c / 2

theorem evenPairCap_def {n : ℕ} (lam : n.Partition) :
    evenPairCap lam = ∑ c ∈ lam.parts.toFinset.filter Even, lam.parts.count c / 2 := rfl

private lemma card_multiset_eq_sum_count (s : Multiset ℕ) :
    s.card = ∑ c ∈ s.toFinset, s.count c := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha, ← Finset.add_sum_erase s.toFinset (fun c ↦ s.count c) ha,
        ← Finset.add_sum_erase s.toFinset (fun c ↦ (a ::ₘ s).count c) ha, Multiset.count_cons_self]
      have hrest : ∑ x ∈ s.toFinset.erase a, (a ::ₘ s).count x =
          ∑ x ∈ s.toFinset.erase a, s.count x := Finset.sum_congr rfl fun x hx ↦ by
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest]; omega
    · rw [Finset.sum_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha), zero_add]
      have hrest : ∑ x ∈ s.toFinset, (a ::ₘ s).count x = ∑ x ∈ s.toFinset, s.count x :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
          rw [Multiset.count_cons_of_ne hne]
      rw [hrest]; omega

private lemma card_filter_eq_sum_count (s : Multiset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ c ∈ s.toFinset.filter p, s.count c := by
  rw [card_multiset_eq_sum_count, Multiset.toFinset_filter]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Multiset.count_filter]
  split_ifs with hp
  · rfl
  · exact absurd (Finset.mem_filter.mp hc).2 hp

/-- Total number of parts decomposes into odd parts plus even parts:
$\mathcal{P} + \mathcal{Q} = \ell(\lambda)$. -/
theorem oddPartCount_add_evenPartCount {n : ℕ} (lam : n.Partition) :
    oddPartCount lam + evenPartCount lam = lam.parts.card := by
  rw [oddPartCount_def, evenPartCount_def]
  have h := congrArg Multiset.card (Multiset.filter_add_not Odd lam.parts)
  simp only [Multiset.card_add, Nat.not_odd_iff_even] at h
  exact h

/-- Sum-of-multiplicities formula for `oddPartCount`. -/
theorem oddPartCount_eq_sum_count {n : ℕ} (lam : n.Partition) :
    oddPartCount lam = ∑ c ∈ lam.parts.toFinset.filter Odd, lam.parts.count c :=
  card_filter_eq_sum_count lam.parts Odd

/-- Sum-of-multiplicities formula for `evenPartCount`. -/
theorem evenPartCount_eq_sum_count {n : ℕ} (lam : n.Partition) :
    evenPartCount lam = ∑ c ∈ lam.parts.toFinset.filter Even, lam.parts.count c :=
  card_filter_eq_sum_count lam.parts Even

/-- Bound $2 \widetilde{\mathcal{P}} \le \mathcal{P}$. -/
theorem two_mul_oddPairCap_le {n : ℕ} (lam : n.Partition) :
    2 * oddPairCap lam ≤ oddPartCount lam := by
  rw [oddPairCap_def, oddPartCount_eq_sum_count, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ ↦ Nat.mul_div_le (lam.parts.count c) 2

/-- Bound $2 \widetilde{\mathcal{Q}} \le \mathcal{Q}$. -/
theorem two_mul_evenPairCap_le {n : ℕ} (lam : n.Partition) :
    2 * evenPairCap lam ≤ evenPartCount lam := by
  rw [evenPairCap_def, evenPartCount_eq_sum_count, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ ↦ Nat.mul_div_le (lam.parts.count c) 2

/-- Combined bound $2(\widetilde{\mathcal{P}} + \widetilde{\mathcal{Q}}) \le \ell(\lambda)$. -/
theorem two_mul_oddPairCap_add_evenPairCap_le {n : ℕ} (lam : n.Partition) :
    2 * (oddPairCap lam + evenPairCap lam) ≤ lam.parts.card := by
  have h1 := two_mul_oddPairCap_le lam
  have h2 := two_mul_evenPairCap_le lam
  have h3 := oddPartCount_add_evenPartCount lam
  omega

/-- Feasibility bound $2(\frac{1}{2}(n - \ell(\lambda)) + \ell) \le n$ for an even partition
$\lambda \vdash n$ and $\ell \le \widetilde{\mathcal{P}} + \widetilde{\mathcal{Q}}$. -/
theorem two_mul_half_sub_add_le {n : ℕ} {lam : n.Partition} (heven : isEvenPartition lam)
    {ℓ : ℕ} (hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam) :
    2 * ((n - lam.parts.card) / 2 + ℓ) ≤ n := by
  have hev : Even (n - lam.parts.card) :=
    (isEvenPartition_iff_even_sub_card_parts lam).mp heven
  have hle : lam.parts.card ≤ n := lam.card_parts_le
  have hcap := two_mul_oddPairCap_add_evenPairCap_le lam
  rcases hev with ⟨m, hm⟩
  omega

/-- The $[2^*, 1^*]$ partition $\mu_\ell = [2^{\frac{1}{2}(n - (\mathcal{P}+\mathcal{Q}))+\ell},
1^{\mathcal{P}+\mathcal{Q}-2\ell}]$ associated to an even partition $\lambda \vdash n$ and
pairing count $\ell \le \widetilde{\mathcal{P}} + \widetilde{\mathcal{Q}}$. -/
def muEll {n : ℕ} (lam : n.Partition) (heven : isEvenPartition lam) (ℓ : ℕ)
    (hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam) : n.Partition :=
  twoOnePartition n ((n - lam.parts.card) / 2 + ℓ) (two_mul_half_sub_add_le heven hℓ)

theorem muEll_def {n : ℕ} (lam : n.Partition) (heven : isEvenPartition lam) (ℓ : ℕ)
    (hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam) :
    muEll lam heven ℓ hℓ =
      twoOnePartition n ((n - lam.parts.card) / 2 + ℓ) (two_mul_half_sub_add_le heven hℓ) := rfl

/-- `muEll lam heven ℓ hℓ` is always a $[2^*, 1^*]$ partition. -/
theorem isTwoOnePartition_muEll {n : ℕ} (lam : n.Partition) (heven : isEvenPartition lam) (ℓ : ℕ)
    (hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam) :
    isTwoOnePartition (muEll lam heven ℓ hℓ) :=
  isTwoOnePartition_twoOnePartition n _ _

/-- Injectivity of $\ell \mapsto \mu_\ell$. -/
@[simp]
theorem muEll_inj {n : ℕ} (lam : n.Partition) (heven : isEvenPartition lam)
    {ℓ₁ ℓ₂ : ℕ} {hℓ₁ : ℓ₁ ≤ oddPairCap lam + evenPairCap lam}
    {hℓ₂ : ℓ₂ ≤ oddPairCap lam + evenPairCap lam} :
    muEll lam heven ℓ₁ hℓ₁ = muEll lam heven ℓ₂ hℓ₂ ↔ ℓ₁ = ℓ₂ := by
  rw [muEll_def, muEll_def, twoOnePartition_inj]
  omega

/-- Centralizer order $z_{\mu_\ell} = 2^{\frac{1}{2}(n - \ell(\lambda)) + \ell}
(\frac{1}{2}(n - \ell(\lambda)) + \ell)! (\ell(\lambda) - 2\ell)!$. -/
theorem zPart_muEll {n : ℕ} (lam : n.Partition) (heven : isEvenPartition lam) (ℓ : ℕ)
    (hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam) :
    TauCeti.zPart (muEll lam heven ℓ hℓ) =
      2 ^ ((n - lam.parts.card) / 2 + ℓ) * ((n - lam.parts.card) / 2 + ℓ)! *
        (lam.parts.card - 2 * ℓ)! := by
  have hev : Even (n - lam.parts.card) :=
    (isEvenPartition_iff_even_sub_card_parts lam).mp heven
  have hle : lam.parts.card ≤ n := lam.card_parts_le
  have hsub : n - 2 * ((n - lam.parts.card) / 2 + ℓ) = lam.parts.card - 2 * ℓ := by
    rcases hev with ⟨m, hm⟩; omega
  rw [muEll_def, zPart_twoOnePartition, hsub]

/-- Divisibility $2^k k! (m - 2k)! \mid m!$ for $2k \le m$. -/
theorem two_pow_mul_factorial_mul_sub_dvd_factorial {m k : ℕ} (hk : 2 * k ≤ m) :
    2 ^ k * k ! * (m - 2 * k)! ∣ m ! := by
  rw [← zPart_twoOnePartition m k hk]
  exact TauCeti.zPart_dvd_factorial (twoOnePartition m k hk)

/-- Number of involutions $\tau$ on a finite type $\alpha$ of cardinality $m$ having exactly $k$
$2$-cycles ($m - 2k$ fixed points) equals $\frac{m!}{2^k k! (m - 2k)!}$. -/
theorem card_perm_mul_self_eq_one_fixedPointCount {α : Type*} [Fintype α] {k : ℕ}
    (hk : 2 * k ≤ Fintype.card α) :
    Nat.card {τ : Perm α // τ * τ = 1 ∧ fixedPointCount τ = Fintype.card α - 2 * k} =
      (Fintype.card α)! / (2 ^ k * k ! * (Fintype.card α - 2 * k)!) := by
  classical
  let m := Fintype.card α
  let e : α ≃ Fin m := (Fintype.truncEquivFin α).out
  have heq : {τ : Perm α // τ * τ = 1 ∧ fixedPointCount τ = m - 2 * k} ≃
      (conjClassOfPartition (twoOnePartition m k hk)).carrier :=
    { toFun := fun ⟨τ, h1, hf⟩ ↦ ⟨e.permCongr τ, mem_carrier_twoOnePartition_iff.mpr
        ⟨by rw [← Equiv.permCongr_mul, h1]; ext x; simp,
          by rw [fixedPointCount_permCongr, hf]⟩⟩
      invFun := fun ⟨τ', hmem⟩ ↦
        let ⟨h1, hf⟩ := mem_carrier_twoOnePartition_iff.mp hmem
        ⟨e.symm.permCongr τ',
          by rw [← Equiv.permCongr_mul, h1]; ext x; simp,
          by rw [fixedPointCount_permCongr, hf]⟩
      left_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (by ext x; simp)
      right_inv := fun ⟨τ', _⟩ ↦ Subtype.ext (by ext x; simp) }
  rw [Nat.card_congr heq, ← classSize_def, classSize_twoOnePartition m k hk]

/-! ### 2. Exact $[2^*, 1^*]$ Diagonal Structure Constants -/

/-- Sum of odd-part pairing variables $\mathcal{K} = \sum_{c \text{ odd}} k_c$ for a choice
`k` of cycle-pairing counts bounded by $\lfloor m_c / 2 \rfloor$. -/
def oddPairSum {n : ℕ} {lam : n.Partition}
    (k : ∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) : ℕ :=
  ∑ c ∈ Finset.univ.filter (fun c : lam.parts.toFinset ↦ Odd c.1), (k c).1

theorem oddPairSum_def {n : ℕ} {lam : n.Partition}
    (k : ∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) :
    oddPairSum k = ∑ c ∈ Finset.univ.filter (fun c : lam.parts.toFinset ↦ Odd c.1), (k c).1 :=
  rfl

/-- Sum of even-part pairing variables $\mathcal{L} = \sum_{c \text{ even}} k_c$ for a choice
`k` of cycle-pairing counts bounded by $\lfloor m_c / 2 \rfloor$. -/
def evenPairSum {n : ℕ} {lam : n.Partition}
    (k : ∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) : ℕ :=
  ∑ c ∈ Finset.univ.filter (fun c : lam.parts.toFinset ↦ Even c.1), (k c).1

theorem evenPairSum_def {n : ℕ} {lam : n.Partition}
    (k : ∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) :
    evenPairSum k =
      ∑ c ∈ Finset.univ.filter (fun c : lam.parts.toFinset ↦ Even c.1), (k c).1 := rfl

private lemma oddPairSum_add_evenPairSum {n : ℕ} {lam : n.Partition}
    (k : ∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) :
    oddPairSum k + evenPairSum k = ∑ c : lam.parts.toFinset, (k c).1 := by
  rw [oddPairSum_def, evenPairSum_def]
  simp_rw [← Nat.not_odd_iff_even]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : lam.parts.toFinset ↦ Odd c.1)
    (fun c ↦ (k c).1)

private lemma oddPairSum_le_oddPairCap {n : ℕ} {lam : n.Partition}
    (k : ∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) :
    oddPairSum k ≤ oddPairCap lam := by
  classical
  rw [oddPairSum_def, oddPairCap_def, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_attach lam.parts.toFinset (fun c ↦ if Odd c then lam.parts.count c / 2 else 0)]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  split_ifs
  · exact Nat.le_of_lt_succ (k c).2
  · exact le_rfl

private lemma evenPairSum_le_evenPairCap {n : ℕ} {lam : n.Partition}
    (k : ∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) :
    evenPairSum k ≤ evenPairCap lam := by
  classical
  rw [evenPairSum_def, evenPairCap_def, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_attach lam.parts.toFinset (fun c ↦ if Even c then lam.parts.count c / 2 else 0)]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  split_ifs
  · exact Nat.le_of_lt_succ (k c).2
  · exact le_rfl

/-- For any odd partition $\lambda$ (`¬ isEvenPartition lam`), all diagonal structure constants
$C_{\mu \lambda}^{\;\;\;\mu}$ and splitting counts $C_{\mu \mu}^{\;\;\;\lambda}$ vanish. -/
theorem classStructureConstant_diag_eq_zero_of_not_isEvenPartition {n : ℕ}
    (μ lam : n.Partition) (hodd : ¬ isEvenPartition lam) :
    classStructureConstant μ μ lam = 0 ∧ classStructureConstant μ lam μ = 0 := by
  obtain ⟨σ, hσ⟩ := ConjClasses.exists_rep (conjClassOfPartition lam)
  rw [← ConjClasses.mem_carrier_iff_mk_eq] at hσ
  have h0 : classStructureConstant μ μ lam = 0 := by
    rw [classStructureConstant_eq_card_mul_eq μ μ hσ, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨⟨σ₁, σ₂⟩, h1, h2, hm⟩ ↦ ?_⟩
    have hconj : IsConj σ₁ σ₂ := ConjClasses.mk_eq_mk_iff_isConj.mp
      ((ConjClasses.mem_carrier_iff_mk_eq.mp h1).trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp h2).symm)
    obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
    have hsign_eq : Perm.sign (g * σ₁ * g⁻¹) = Perm.sign σ₁ := by
      rw [map_mul, map_mul, map_inv]
      rcases Int.units_eq_one_or (Perm.sign g) with hg | hg <;> simp [hg]
    have hsign_mul : Perm.sign σ = 1 := by
      rw [← hm, map_mul, hsign_eq]
      rcases Int.units_eq_one_or (Perm.sign σ₁) with h | h <;> simp [h]
    exact hodd ((sign_eq_one_iff_isEvenPartition hσ).mp hsign_mul)
  have h1 : classStructureConstant μ lam μ = 0 := by
    have hmul := classStructureConstant_mul_classSize μ μ lam
    rw [h0, zero_mul, mul_eq_zero] at hmul
    exact hmul.resolve_right (classSize_pos μ).ne'
  exact ⟨h0, h1⟩

private abbrev LPInv {n : ℕ} (σ : Perm (Fin n)) : Type :=
  {π : Perm (Quotient (Perm.SameCycle.setoid σ)) //
    π * π = 1 ∧ ∀ c, cycleLength σ (π c) = cycleLength σ c}

private noncomputable def lpPairCount {n : ℕ} {σ : Perm (Fin n)} (π : LPInv σ) (m : ℕ) : ℕ :=
  Nat.card {c : Quotient (Perm.SameCycle.setoid σ) // c.out < (π.1 c).out ∧ cycleLength σ c = m}

private noncomputable def lpFixedCount {n : ℕ} {σ : Perm (Fin n)} (π : LPInv σ) (m : ℕ) : ℕ :=
  Nat.card {c : Quotient (Perm.SameCycle.setoid σ) // π.1 c = c ∧ cycleLength σ c = m}

private lemma lpFixedCount_add_two_mul_lpPairCount {n : ℕ} {σ : Perm (Fin n)} (π : LPInv σ)
    (m : ℕ) : lpFixedCount π m + 2 * lpPairCount π m = σ.partition.parts.count m :=
  card_fixed_add_two_mul_paired_cycles σ π.1 π.2.1 π.2.2 m

private lemma lpPairCount_le_half {n : ℕ} {σ : Perm (Fin n)} (π : LPInv σ) (m : ℕ) :
    lpPairCount π m ≤ σ.partition.parts.count m / 2 := by
  have h := lpFixedCount_add_two_mul_lpPairCount π m
  omega

private noncomputable def lpPairVec {n : ℕ} {σ : Perm (Fin n)} {lam : n.Partition}
    (hparts : σ.partition.parts = lam.parts) (π : LPInv σ) :
    ∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1) := fun c ↦
  ⟨lpPairCount π c.1, Nat.lt_succ_of_le (by
    have h := lpPairCount_le_half π c.1
    rw [congrArg (fun m : Multiset ℕ ↦ m.count c.1) hparts] at h
    exact h)⟩

private lemma lpFixedCount_eq_sub {n : ℕ} {σ : Perm (Fin n)} {lam : n.Partition}
    (hparts : σ.partition.parts = lam.parts) (π : LPInv σ) (c : lam.parts.toFinset) :
    lpFixedCount π c.1 = lam.parts.count c.1 - 2 * (lpPairVec hparts π c).1 := by
  have h := lpFixedCount_add_two_mul_lpPairCount π c.1
  rw [congrArg (fun m : Multiset ℕ ↦ m.count c.1) hparts] at h
  change lpFixedCount π c.1 = lam.parts.count c.1 - 2 * lpPairCount π c.1
  omega

private lemma card_fixed_pred_eq_sum {n : ℕ} {σ : Perm (Fin n)} {lam : n.Partition}
    (hparts : σ.partition.parts = lam.parts) (π : LPInv σ) (p : ℕ → Prop) [DecidablePred p] :
    Nat.card {c : Quotient (Perm.SameCycle.setoid σ) // π.1 c = c ∧ p (cycleLength σ c)} =
      ∑ c ∈ Finset.univ.filter (fun c : lam.parts.toFinset ↦ p c.1),
        (lam.parts.count c.1 - 2 * (lpPairVec hparts π c).1) := by
  classical
  let C := Quotient (Perm.SameCycle.setoid σ)
  have : Fintype C := Fintype.ofFinite _
  rw [← Fintype.card_eq_nat_card, Fintype.card_of_subtype
    (Finset.univ.filter fun q : C ↦ π.1 q = q ∧ p (cycleLength σ q)) (by simp)]
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun q : C ↦ ⟨cycleLength σ q, hparts ▸ cycleLength_mem_toFinset σ q⟩)
    (t := Finset.univ.filter fun c : lam.parts.toFinset ↦ p c.1) (fun q hq ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq.2)]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hpc : p c.1 := (Finset.mem_filter.mp hc).2
  rw [← lpFixedCount_eq_sub hparts π c, lpFixedCount, ← Fintype.card_eq_nat_card,
    ← Fintype.card_of_subtype (p := fun q : C ↦ π.1 q = q ∧ cycleLength σ q = c.1) _ (fun q ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3 ▸ hpc⟩, h3⟩⟩)]

private lemma sum_sub_eq_sum_sub_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hfg : ∀ x ∈ s, g x ≤ f x) :
    ∑ x ∈ s, (f x - g x) = ∑ x ∈ s, f x - ∑ x ∈ s, g x := by
  have hadd : ∑ x ∈ s, (f x - g x) + ∑ x ∈ s, g x = ∑ x ∈ s, f x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ Nat.sub_add_cancel (hfg x hx)
  omega

private lemma card_fixed_odd_eq {n : ℕ} {σ : Perm (Fin n)} {lam : n.Partition}
    (hparts : σ.partition.parts = lam.parts) (π : LPInv σ) :
    Nat.card {c : Quotient (Perm.SameCycle.setoid σ) // π.1 c = c ∧ Odd (cycleLength σ c)} =
      oddPartCount lam - 2 * oddPairSum (lpPairVec hparts π) := by
  classical
  rw [card_fixed_pred_eq_sum hparts π Odd, oddPartCount_eq_sum_count, oddPairSum_def,
    Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_attach lam.parts.toFinset (fun c ↦ if Odd c then lam.parts.count c else 0)]
  have hite : (∑ c : lam.parts.toFinset,
      if Odd c.1 then lam.parts.count c.1 - 2 * (lpPairVec hparts π c).1 else 0) =
      ∑ c : lam.parts.toFinset,
        ((if Odd c.1 then lam.parts.count c.1 else 0) -
          (if Odd c.1 then 2 * (lpPairVec hparts π c).1 else 0)) := by
    refine Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> rfl
  rw [hite, sum_sub_eq_sum_sub_sum]
  · congr 1
    rw [Finset.mul_sum, Finset.sum_filter]
  · intro c _
    split_ifs
    · have := (lpPairVec hparts π c).2; omega
    · exact le_rfl

private lemma card_fixed_even_eq {n : ℕ} {σ : Perm (Fin n)} {lam : n.Partition}
    (hparts : σ.partition.parts = lam.parts) (π : LPInv σ) :
    Nat.card {c : Quotient (Perm.SameCycle.setoid σ) // π.1 c = c ∧ Even (cycleLength σ c)} =
      evenPartCount lam - 2 * evenPairSum (lpPairVec hparts π) := by
  classical
  rw [card_fixed_pred_eq_sum hparts π Even, evenPartCount_eq_sum_count, evenPairSum_def,
    Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_attach lam.parts.toFinset (fun c ↦ if Even c then lam.parts.count c else 0)]
  have hite : (∑ c : lam.parts.toFinset,
      if Even c.1 then lam.parts.count c.1 - 2 * (lpPairVec hparts π c).1 else 0) =
      ∑ c : lam.parts.toFinset,
        ((if Even c.1 then lam.parts.count c.1 else 0) -
          (if Even c.1 then 2 * (lpPairVec hparts π c).1 else 0)) := by
    refine Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> rfl
  rw [hite, sum_sub_eq_sum_sub_sum]
  · congr 1
    rw [Finset.mul_sum, Finset.sum_filter]
  · intro c _
    split_ifs
    · have := (lpPairVec hparts π c).2; omega
    · exact le_rfl

private lemma card_fixed_even_split {n : ℕ} {σ σ₁ : Perm (Fin n)} (h : IsDihedralFactor σ σ₁) :
    Nat.card (dihedralEvenSignSet h) +
      Nat.card {c : Quotient (Perm.SameCycle.setoid σ) //
        (dihedralCyclePerm h c = c ∧ Even (cycleLength σ c)) ∧ c ∉ dihedralEvenSignSet h} =
      Nat.card {c : Quotient (Perm.SameCycle.setoid σ) //
        dihedralCyclePerm h c = c ∧ Even (cycleLength σ c)} := by
  classical
  let C := Quotient (Perm.SameCycle.setoid σ)
  have : Fintype C := Fintype.ofFinite _
  let A := Finset.univ.filter fun c : C ↦ dihedralCyclePerm h c = c ∧ Even (cycleLength σ c)
  let S := Finset.univ.filter fun c : C ↦ c ∈ dihedralEvenSignSet h
  have hSA : S ⊆ A := fun c hc ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, dihedralEvenSignSet_subset h (Finset.mem_filter.mp hc).2⟩
  rw [← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card,
    Fintype.card_of_subtype S (by simp [S]), Fintype.card_of_subtype
      (Finset.univ.filter fun c : C ↦
        (dihedralCyclePerm h c = c ∧ Even (cycleLength σ c)) ∧ c ∉ dihedralEvenSignSet h)
      (by simp),
    Fintype.card_of_subtype A (by simp [A])]
  have hdiff : A \ S = Finset.univ.filter fun c : C ↦
      (dihedralCyclePerm h c = c ∧ Even (cycleLength σ c)) ∧ c ∉ dihedralEvenSignSet h := by
    ext c; simp [A, S]
  rw [← hdiff, ← Finset.card_sdiff_add_card_eq_card hSA, add_comm]

private lemma dihedral_fixedPointCount_eq_iff {n : ℕ} {σ σ₁ : Perm (Fin n)} {lam : n.Partition}
    (heven : isEvenPartition lam) (hparts : σ.partition.parts = lam.parts)
    {ℓ : ℕ} (hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam)
    (hhd : IsDihedralFactor σ σ₁) :
    let π : LPInv σ := ⟨dihedralCyclePerm hhd, dihedralCyclePerm_mul_self hhd,
      cycleLength_dihedralCyclePerm hhd⟩
    (fixedPointCount σ₁ = lam.parts.card - 2 * ℓ ∧
      fixedPointCount (σ₁ * σ) = lam.parts.card - 2 * ℓ) ↔
    (oddPairSum (lpPairVec hparts π) + evenPairSum (lpPairVec hparts π) = ℓ ∧
      Nat.card (dihedralEvenSignSet hhd) =
        Nat.card {q : Quotient (Perm.SameCycle.setoid σ) //
          π.1 q = q ∧ Even (cycleLength σ q)} / 2) := by
  intro π
  obtain ⟨hfx1, hfx2⟩ := fixedPointCount_of_isDihedralFactor hhd
  have hsplit := card_fixed_even_split hhd
  change fixedPointCount σ₁ = Nat.card {c // π.1 c = c ∧ Odd (cycleLength σ c)} +
    2 * Nat.card (dihedralEvenSignSet hhd) at hfx1
  change fixedPointCount (σ₁ * σ) = Nat.card {c // π.1 c = c ∧ Odd (cycleLength σ c)} +
    2 * Nat.card {c // (π.1 c = c ∧ Even (cycleLength σ c)) ∧
      c ∉ dihedralEvenSignSet hhd} at hfx2
  change Nat.card (dihedralEvenSignSet hhd) + Nat.card {c //
    (π.1 c = c ∧ Even (cycleLength σ c)) ∧ c ∉ dihedralEvenSignSet hhd} =
    Nat.card {c // π.1 c = c ∧ Even (cycleLength σ c)} at hsplit
  have hfe_val : Nat.card {c // π.1 c = c ∧ Even (cycleLength σ c)} =
      evenPartCount lam - 2 * evenPairSum (lpPairVec hparts π) := card_fixed_even_eq hparts π
  have hfe_even : Even (Nat.card {c // π.1 c = c ∧ Even (cycleLength σ c)}) := by
    rw [hfe_val]
    have hLe := evenPairSum_le_evenPairCap (lpPairVec hparts π)
    have h2L := two_mul_evenPairCap_le lam
    have hevQ : Even (evenPartCount lam) := heven
    rcases hevQ with ⟨r, hr⟩
    exact ⟨r - evenPairSum (lpPairVec hparts π), by omega⟩
  have hodd := card_fixed_odd_eq hparts π
  have hK : 2 * oddPairSum (lpPairVec hparts π) ≤ oddPartCount lam :=
    (Nat.mul_le_mul_left 2 (oddPairSum_le_oddPairCap _)).trans (two_mul_oddPairCap_le lam)
  have hL : 2 * evenPairSum (lpPairVec hparts π) ≤ evenPartCount lam :=
    (Nat.mul_le_mul_left 2 (evenPairSum_le_evenPairCap _)).trans (two_mul_evenPairCap_le lam)
  have hsum_pq := oddPartCount_add_evenPartCount lam
  have hcap := two_mul_oddPairCap_add_evenPairCap_le lam
  rcases hfe_even with ⟨t, ht⟩
  constructor
  · rintro ⟨hf1, hf2⟩
    have hs1 : 2 * Nat.card (dihedralEvenSignSet hhd) =
        Nat.card {c // π.1 c = c ∧ Even (cycleLength σ c)} := by omega
    have hsum_eq : lam.parts.card - 2 * ℓ =
        (oddPartCount lam - 2 * oddPairSum (lpPairVec hparts π)) +
          Nat.card {c // π.1 c = c ∧ Even (cycleLength σ c)} := by omega
    rw [hfe_val] at hsum_eq
    exact ⟨by omega, by omega⟩
  · rintro ⟨hkl, hsc⟩
    have hs1 : 2 * Nat.card (dihedralEvenSignSet hhd) =
        Nat.card {c // π.1 c = c ∧ Even (cycleLength σ c)} := by omega
    have hs2 : 2 * Nat.card {c // (π.1 c = c ∧ Even (cycleLength σ c)) ∧
        c ∉ dihedralEvenSignSet hhd} =
        Nat.card {c // π.1 c = c ∧ Even (cycleLength σ c)} := by omega
    rw [hfx1, hfx2, hs1, hs2, hodd, hfe_val]
    omega

/-- Every $[2^*, 1^*]$ partition $\mu \vdash n$ either equals $\mu_\ell$ for a unique
$\ell \le \widetilde{\mathcal{P}} + \widetilde{\mathcal{Q}}$ (when $\lambda$ is even), or has
vanishing diagonal structure constant $C_{\mu \lambda}^{\;\;\;\mu} = 0$. -/
theorem exists_muEll_or_classStructureConstant_eq_zero {n : ℕ} (lam μ : n.Partition)
    (hμ : isTwoOnePartition μ) :
    (∃ (heven : isEvenPartition lam) (ℓ : ℕ) (hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam),
      μ = muEll lam heven ℓ hℓ) ∨ classStructureConstant μ lam μ = 0 := by
  by_cases heven : isEvenPartition lam
  · obtain ⟨k, hk, rfl⟩ := exists_eq_twoOnePartition_of_isTwoOnePartition hμ
    by_cases hrange : ∃ (ℓ : ℕ) (hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam),
        k = (n - lam.parts.card) / 2 + ℓ
    · obtain ⟨ℓ, hℓ, rfl⟩ := hrange
      exact Or.inl ⟨heven, ℓ, hℓ, rfl⟩
    · right
      have hm :
          classStructureConstant (twoOnePartition n k hk) (twoOnePartition n k hk) lam = 0 := by
        obtain ⟨σ, hσ⟩ := ConjClasses.exists_rep (conjClassOfPartition lam)
        rw [← ConjClasses.mem_carrier_iff_mk_eq] at hσ
        have hparts : σ.partition.parts = lam.parts := mem_carrier_conjClassOfPartition_iff.mp hσ
        rw [classStructureConstant_twoOne_eq_card_isDihedralFactor hσ, Nat.card_eq_zero]
        refine Or.inl ⟨fun ⟨σ₁, hhd, hf1, hf2⟩ ↦ ?_⟩
        let π : LPInv σ := ⟨dihedralCyclePerm hhd, dihedralCyclePerm_mul_self hhd,
          cycleLength_dihedralCyclePerm hhd⟩
        obtain ⟨hfx1, hfx2⟩ := fixedPointCount_of_isDihedralFactor hhd
        have hsplit := card_fixed_even_split hhd
        change fixedPointCount σ₁ = Nat.card {c // π.1 c = c ∧ Odd (cycleLength σ c)} +
          2 * Nat.card (dihedralEvenSignSet hhd) at hfx1
        change fixedPointCount (σ₁ * σ) = Nat.card {c // π.1 c = c ∧ Odd (cycleLength σ c)} +
          2 * Nat.card {c // (π.1 c = c ∧ Even (cycleLength σ c)) ∧
            c ∉ dihedralEvenSignSet hhd} at hfx2
        change Nat.card (dihedralEvenSignSet hhd) + Nat.card {c //
          (π.1 c = c ∧ Even (cycleLength σ c)) ∧ c ∉ dihedralEvenSignSet hhd} =
          Nat.card {c // π.1 c = c ∧ Even (cycleLength σ c)} at hsplit
        have hS : 2 * Nat.card (dihedralEvenSignSet hhd) =
            Nat.card {c : Quotient (Perm.SameCycle.setoid σ) //
              π.1 c = c ∧ Even (cycleLength σ c)} := by omega
        rw [hS, card_fixed_odd_eq hparts π, card_fixed_even_eq hparts π] at hfx1
        let K := oddPairSum (lpPairVec hparts π)
        let L := evenPairSum (lpPairVec hparts π)
        have hK : 2 * K ≤ oddPartCount lam :=
          (Nat.mul_le_mul_left 2 (oddPairSum_le_oddPairCap _)).trans (two_mul_oddPairCap_le lam)
        have hL : 2 * L ≤ evenPartCount lam :=
          (Nat.mul_le_mul_left 2 (evenPairSum_le_evenPairCap _)).trans (two_mul_evenPairCap_le lam)
        have hsum_pq := oddPartCount_add_evenPartCount lam
        have hℓ_le : K + L ≤ oddPairCap lam + evenPairCap lam :=
          Nat.add_le_add (oddPairSum_le_oddPairCap _) (evenPairSum_le_evenPairCap _)
        have hsub_ev : Even (n - lam.parts.card) :=
          (isEvenPartition_iff_even_sub_card_parts lam).mp heven
        have hcard_le : lam.parts.card ≤ n := lam.card_parts_le
        rcases hsub_ev with ⟨m, hm2⟩
        have hk_eq : k = (n - lam.parts.card) / 2 + (K + L) := by omega
        exact hrange ⟨K + L, hℓ_le, hk_eq⟩
      have hmul := classStructureConstant_mul_classSize
        (twoOnePartition n k hk) (twoOnePartition n k hk) lam
      rw [hm, zero_mul, mul_eq_zero] at hmul
      exact hmul.resolve_right (classSize_pos _).ne'
  · exact Or.inr (classStructureConstant_diag_eq_zero_of_not_isEvenPartition μ lam heven).2

private lemma card_fiber_LPInv_eq {n : ℕ} (σ : Perm (Fin n)) {lam : n.Partition}
    (hparts : σ.partition.parts = lam.parts)
    (k : ∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) :
    Nat.card {π : LPInv σ // lpPairVec hparts π = k} =
      ∏ c : lam.parts.toFinset,
        (lam.parts.count c.1)! /
          (2 ^ (k c).1 * (k c).1 ! * (lam.parts.count c.1 - 2 * (k c).1)!) := by
  classical
  let C := Quotient (Perm.SameCycle.setoid σ)
  have : Fintype C := Fintype.ofFinite _
  let eLP := lengthPreservingInvolutionsEquiv σ
  let eSub : σ.partition.parts.toFinset ≃ lam.parts.toFinset :=
    { toFun := fun c ↦ ⟨c.1, hparts ▸ c.2⟩
      invFun := fun c ↦ ⟨c.1, hparts.symm ▸ c.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_fib : ∀ c : σ.partition.parts.toFinset,
      Fintype.card {q : C // cycleLength σ q = c.1} = lam.parts.count c.1 := fun c ↦ by
    rw [Fintype.card_eq_nat_card, card_cycleLength_eq,
      congrArg (fun m : Multiset ℕ ↦ m.count c.1) hparts]
  have hfix_eq : ∀ (π : LPInv σ) (c : σ.partition.parts.toFinset),
      fixedPointCount (eLP π c).1 = lpFixedCount π c.1 := fun π c ↦ by
    rw [fixedPointCount_def, lpFixedCount]
    refine Nat.card_congr
      { toFun := fun ⟨⟨q, hq⟩, hτ⟩ ↦ ⟨q, congrArg Subtype.val hτ, hq⟩
        invFun := fun ⟨q, hπ, hq⟩ ↦ ⟨⟨q, hq⟩, Subtype.ext hπ⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hk_iff : ∀ π : LPInv σ, lpPairVec hparts π = k ↔
      ∀ c : σ.partition.parts.toFinset,
        fixedPointCount (eLP π c).1 =
          Fintype.card {q : C // cycleLength σ q = c.1} - 2 * (k (eSub c)).1 := fun π ↦ by
    refine ⟨fun h c ↦ ?_, fun h ↦ funext fun c ↦ Fin.ext ?_⟩
    · have hc := congrFun h (eSub c)
      have hval := congrArg Fin.val hc
      have hpair : lpPairCount π c.1 = (k (eSub c)).1 := hval
      have hadd := lpFixedCount_add_two_mul_lpPairCount π c.1
      have hcnt := congrArg (fun m : Multiset ℕ ↦ m.count c.1) hparts
      rw [hfix_eq, hcard_fib]
      omega
    · have hc := h (eSub.symm c)
      have hval : (eSub.symm c).1 = c.1 := rfl
      rw [Equiv.apply_symm_apply, hfix_eq, hcard_fib, hval] at hc
      have hadd := lpFixedCount_add_two_mul_lpPairCount π c.1
      have hcnt := congrArg (fun m : Multiset ℕ ↦ m.count c.1) hparts
      change lpPairCount π c.1 = (k c).1
      omega
  have hbij : {π : LPInv σ // lpPairVec hparts π = k} ≃
      ∀ c : σ.partition.parts.toFinset,
        {τ : Perm {q : C // cycleLength σ q = c.1} //
          τ * τ = 1 ∧ fixedPointCount τ =
            Fintype.card {q : C // cycleLength σ q = c.1} - 2 * (k (eSub c)).1} :=
    { toFun := fun s c ↦ ⟨(eLP s.1 c).1, (eLP s.1 c).2, (hk_iff s.1).mp s.2 c⟩
      invFun := fun f ↦
        ⟨eLP.symm (fun c ↦ ⟨(f c).1, (f c).2.1⟩), (hk_iff _).mpr fun c ↦ by
          have hc : eLP (eLP.symm (fun d ↦ ⟨(f d).1, (f d).2.1⟩)) c = ⟨(f c).1, (f c).2.1⟩ :=
            congrFun (Equiv.apply_symm_apply eLP (fun d ↦ ⟨(f d).1, (f d).2.1⟩)) c
          rw [hc]
          exact (f c).2.2⟩
      left_inv := fun s ↦ Subtype.ext (eLP.symm_apply_apply s.1)
      right_inv := fun f ↦ funext fun c ↦ by
        have hc : eLP (eLP.symm (fun d ↦ ⟨(f d).1, (f d).2.1⟩)) c = ⟨(f c).1, (f c).2.1⟩ :=
          congrFun (Equiv.apply_symm_apply eLP (fun d ↦ ⟨(f d).1, (f d).2.1⟩)) c
        exact Subtype.ext (congrArg (fun x : {τ : Perm {q : C // cycleLength σ q = c.1} //
          τ * τ = 1} ↦ x.1) hc) }
  rw [Nat.card_congr hbij, ← Fintype.card_eq_nat_card, Fintype.card_pi, ← Equiv.prod_comp eSub.symm]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  have hval : (eSub.symm c).1 = c.1 := rfl
  have hcard' : Fintype.card {q : C // cycleLength σ q = (eSub.symm c).1} =
      lam.parts.count c.1 := by
    rw [hcard_fib, hval]
  have hle : 2 * (k (eSub (eSub.symm c))).1 ≤
      Fintype.card {q : C // cycleLength σ q = (eSub.symm c).1} := by
    rw [Equiv.apply_symm_apply, hcard']
    have := Nat.le_of_lt_succ (k c).2
    omega
  rw [Fintype.card_eq_nat_card, card_perm_mul_self_eq_one_fixedPointCount hle,
    Equiv.apply_symm_apply, hcard']

private lemma classStructureConstant_muEll_splitting_nat {n : ℕ} (lam : n.Partition)
    (heven : isEvenPartition lam) (ℓ : ℕ) (hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam) :
    classStructureConstant (muEll lam heven ℓ hℓ) (muEll lam heven ℓ hℓ) lam =
      ∑ k ∈ Finset.univ.filter (fun k :
          (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) ↦
            oddPairSum k + evenPairSum k = ℓ),
        ((evenPartCount lam - 2 * evenPairSum k).choose
            ((evenPartCount lam - 2 * evenPairSum k) / 2)) *
          ∏ c : lam.parts.toFinset,
            ((lam.parts.count c.1)! /
              (2 ^ (k c).1 * (k c).1 ! * (lam.parts.count c.1 - 2 * (k c).1)!)) *
            ((if Even c.1 then c.1 / 2 else c.1) ^ (lam.parts.count c.1 - 2 * (k c).1) *
              c.1 ^ (k c).1) := by
  classical
  obtain ⟨σ, hσ⟩ := ConjClasses.exists_rep (conjClassOfPartition lam)
  rw [← ConjClasses.mem_carrier_iff_mk_eq] at hσ
  have hparts : σ.partition.parts = lam.parts := mem_carrier_conjClassOfPartition_iff.mp hσ
  let C := Quotient (Perm.SameCycle.setoid σ)
  have : Fintype C := Fintype.ofFinite _
  have : Fintype (LPInv σ) := Fintype.ofFinite _
  have hsub_ev : Even (n - lam.parts.card) :=
    (isEvenPartition_iff_even_sub_card_parts lam).mp heven
  have hcard_le : lam.parts.card ≤ n := lam.card_parts_le
  have hcap := two_mul_oddPairCap_add_evenPairCap_le lam
  have hfix_target : n - 2 * ((n - lam.parts.card) / 2 + ℓ) = lam.parts.card - 2 * ℓ := by
    rcases hsub_ev with ⟨m, hm⟩; omega
  rw [muEll_def, classStructureConstant_twoOne_eq_card_isDihedralFactor hσ, hfix_target]
  let fixedEvenSet (π : LPInv σ) : Finset C :=
    Finset.univ.filter fun q : C ↦ π.1 q = q ∧ Even (cycleLength σ q)
  have hfe_natCard : ∀ π : LPInv σ,
      Nat.card {q : C // π.1 q = q ∧ Even (cycleLength σ q)} = (fixedEvenSet π).card := fun π ↦ by
    rw [← Fintype.card_eq_nat_card,
      Fintype.card_of_subtype (fixedEvenSet π) (by simp [fixedEvenSet])]
  have hfe_card : ∀ π : LPInv σ, (fixedEvenSet π).card =
      evenPartCount lam - 2 * evenPairSum (lpPairVec hparts π) := fun π ↦ by
    rw [← hfe_natCard π, card_fixed_even_eq hparts π]
  let PDom := {π : LPInv σ //
    oddPairSum (lpPairVec hparts π) + evenPairSum (lpPairVec hparts π) = ℓ}
  let Sig := Σ (π : PDom)
      (S : {S : Finset C // S ⊆ fixedEvenSet π.1 ∧ S.card = (fixedEvenSet π.1).card / 2}),
      {σ₁ : Perm (Fin n) // ∃ h : IsDihedralFactor σ σ₁,
        dihedralCyclePerm h = π.1.1 ∧ dihedralEvenSignSet h = (S.1 : Set C)}
  have hbij : {σ₁ : Perm (Fin n) // IsDihedralFactor σ σ₁ ∧
      fixedPointCount σ₁ = lam.parts.card - 2 * ℓ ∧
      fixedPointCount (σ₁ * σ) = lam.parts.card - 2 * ℓ} ≃ Sig :=
    { toFun := fun ⟨σ₁, hhd, hf1, hf2⟩ ↦
        let π : LPInv σ := ⟨dihedralCyclePerm hhd, dihedralCyclePerm_mul_self hhd,
          cycleLength_dihedralCyclePerm hhd⟩
        let S : Finset C := Finset.univ.filter (· ∈ dihedralEvenSignSet hhd)
        have hS_natCard : Nat.card (dihedralEvenSignSet hhd) = S.card := by
          rw [← Fintype.card_eq_nat_card, Fintype.card_of_subtype S (by simp [S])]
        let hcond := (dihedral_fixedPointCount_eq_iff heven hparts hℓ hhd).mp ⟨hf1, hf2⟩
        ⟨⟨π, hcond.1⟩, ⟨S, fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            dihedralEvenSignSet_subset hhd (Finset.mem_filter.mp hc).2⟩,
            by rw [← hS_natCard, ← hfe_natCard π]; exact hcond.2⟩,
          ⟨σ₁, hhd, rfl, by ext c; simp [S]⟩⟩
      invFun := fun ⟨π, S, s⟩ ↦
        ⟨s.1, s.2.choose, (dihedral_fixedPointCount_eq_iff heven hparts hℓ s.2.choose).mpr (by
          obtain ⟨hhd, hπ_eq, hS_eq⟩ := s.2
          have hS_natCard : Nat.card (dihedralEvenSignSet s.2.choose) = S.1.card := by
            rw [s.2.choose_spec.2, ← Fintype.card_eq_nat_card,
              Fintype.card_of_subtype S.1 (by simp)]
          have hfe' : Nat.card {q : C // dihedralCyclePerm s.2.choose q = q ∧
              Even (cycleLength σ q)} = (fixedEvenSet π.1).card :=
            (Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ by
              rw [s.2.choose_spec.1])).trans (hfe_natCard π.1)
          exact ⟨by rw [show (⟨dihedralCyclePerm s.2.choose, dihedralCyclePerm_mul_self s.2.choose,
              cycleLength_dihedralCyclePerm s.2.choose⟩ : LPInv σ) = π.1 from
              Subtype.ext s.2.choose_spec.1, π.2],
            by rw [hS_natCard, hfe', S.2.2]⟩)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨π, S, ⟨σ₁, hex⟩⟩ ↦ by
        obtain ⟨hhd, hπ_eq, hS_eq⟩ := hex
        let π₀ : LPInv σ := ⟨dihedralCyclePerm hhd, dihedralCyclePerm_mul_self hhd,
          cycleLength_dihedralCyclePerm hhd⟩
        let S₀ : Finset C := Finset.univ.filter (· ∈ dihedralEvenSignSet hhd)
        have hπ₀ : π₀ = π.1 := Subtype.ext hπ_eq
        have hπ_val : (⟨π₀, by rw [hπ₀]; exact π.2⟩ : PDom) = π := Subtype.ext hπ₀
        have hS_val : S₀ = S.1 := by ext c; simp [S₀, hS_eq]
        refine Sigma.ext hπ_val ?_
        have hsig_heq : ∀ {A B : PDom} (hAB : A = B)
            (x : Σ S : {S : Finset C //
                S ⊆ fixedEvenSet A.1 ∧ S.card = (fixedEvenSet A.1).card / 2},
              {σ₁ : Perm (Fin n) // ∃ h : IsDihedralFactor σ σ₁,
                dihedralCyclePerm h = A.1.1 ∧ dihedralEvenSignSet h = (S.1 : Set C)})
            (y : Σ S : {S : Finset C //
                S ⊆ fixedEvenSet B.1 ∧ S.card = (fixedEvenSet B.1).card / 2},
              {σ₁ : Perm (Fin n) // ∃ h : IsDihedralFactor σ σ₁,
                dihedralCyclePerm h = B.1.1 ∧ dihedralEvenSignSet h = (S.1 : Set C)}),
            x.1.1 = y.1.1 → x.2.1 = y.2.1 → HEq x y := by
          rintro A _ rfl ⟨S₁, s₁⟩ ⟨S₂, s₂⟩ hS hs
          have h1 : S₁ = S₂ := Subtype.ext hS
          subst h1
          have h2 : s₁ = s₂ := Subtype.ext hs
          subst h2
          exact HEq.rfl
        exact hsig_heq hπ_val _ _ hS_val rfl }
  rw [Nat.card_congr hbij, ← Fintype.card_eq_nat_card, Fintype.card_sigma]
  have hfib_π : ∀ π : PDom,
      Fintype.card (Σ S : {S : Finset C // S ⊆ fixedEvenSet π.1 ∧
          S.card = (fixedEvenSet π.1).card / 2},
        {σ₁ : Perm (Fin n) // ∃ h : IsDihedralFactor σ σ₁,
          dihedralCyclePerm h = π.1.1 ∧ dihedralEvenSignSet h = (S.1 : Set C)}) =
      (evenPartCount lam - 2 * evenPairSum (lpPairVec hparts π.1)).choose
          ((evenPartCount lam - 2 * evenPairSum (lpPairVec hparts π.1)) / 2) *
        ∏ c : lam.parts.toFinset,
          (if Even c.1 then c.1 / 2 else c.1) ^
              (lam.parts.count c.1 - 2 * (lpPairVec hparts π.1 c).1) *
            c.1 ^ (lpPairVec hparts π.1 c).1 := fun π ↦ by
    rw [Fintype.card_sigma]
    have hfib_S : ∀ S : {S : Finset C // S ⊆ fixedEvenSet π.1 ∧
          S.card = (fixedEvenSet π.1).card / 2},
        Fintype.card {σ₁ : Perm (Fin n) // ∃ h : IsDihedralFactor σ σ₁,
          dihedralCyclePerm h = π.1.1 ∧ dihedralEvenSignSet h = (S.1 : Set C)} =
        ∏ c : lam.parts.toFinset,
          (if Even c.1 then c.1 / 2 else c.1) ^
              (lam.parts.count c.1 - 2 * (lpPairVec hparts π.1 c).1) *
            c.1 ^ (lpPairVec hparts π.1 c).1 := fun S ↦ by
      rw [Fintype.card_eq_nat_card, card_isDihedralFactor_fiber σ π.1.1 π.1.2.1 π.1.2.2
        (S.1 : Set C) (fun c hc ↦ (Finset.mem_filter.mp (S.2.1 hc)).2)]
      have hrew : σ.partition.parts.toFinset = lam.parts.toFinset := by rw [hparts]
      rw [hrew, ← Finset.prod_attach lam.parts.toFinset]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      have hpair : Nat.card {q : C // q.out < (π.1.1 q).out ∧ cycleLength σ q = c.1} =
          (lpPairVec hparts π.1 c).1 := rfl
      have hfix : Nat.card {q : C // π.1.1 q = q ∧ cycleLength σ q = c.1} =
          lam.parts.count c.1 - 2 * (lpPairVec hparts π.1 c).1 :=
        lpFixedCount_eq_sub hparts π.1 c
      rw [hpair, hfix]
    simp_rw [hfib_S, Finset.sum_const, smul_eq_mul]
    congr 1
    have hS_equiv : {S : Finset C // S ⊆ fixedEvenSet π.1 ∧
        S.card = (fixedEvenSet π.1).card / 2} ≃
        Finset.powersetCard ((fixedEvenSet π.1).card / 2) (fixedEvenSet π.1) :=
      { toFun := fun ⟨S, h1, h2⟩ ↦ ⟨S, Finset.mem_powersetCard.mpr ⟨h1, h2⟩⟩
        invFun := fun ⟨S, hS⟩ ↦ ⟨S, (Finset.mem_powersetCard.mp hS).1,
          (Finset.mem_powersetCard.mp hS).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Finset.card_univ, Fintype.card_congr hS_equiv, Fintype.card_coe, Finset.card_powersetCard,
      hfe_card]
  simp_rw [hfib_π]
  let W (k : ∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) : ℕ :=
    (evenPartCount lam - 2 * evenPairSum k).choose
        ((evenPartCount lam - 2 * evenPairSum k) / 2) *
      ∏ c : lam.parts.toFinset,
        (if Even c.1 then c.1 / 2 else c.1) ^ (lam.parts.count c.1 - 2 * (k c).1) *
          c.1 ^ (k c).1
  change ∑ π : PDom, W (lpPairVec hparts π.1) = _
  have hsum_filt : ∑ π : PDom, W (lpPairVec hparts π.1) =
      ∑ π ∈ Finset.univ.filter (fun π : LPInv σ ↦
        oddPairSum (lpPairVec hparts π) + evenPairSum (lpPairVec hparts π) = ℓ),
        W (lpPairVec hparts π) :=
    Finset.sum_bij (fun π _ ↦ π.1) (fun π _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun π hπ ↦ ⟨⟨π, (Finset.mem_filter.mp hπ).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_filt, ← Finset.sum_fiberwise_of_maps_to
    (g := lpPairVec hparts)
    (t := Finset.univ.filter fun k ↦ oddPairSum k + evenPairSum k = ℓ) (fun π hπ ↦ by
      simpa using (Finset.mem_filter.mp hπ).2)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_eq : oddPairSum k + evenPairSum k = ℓ := (Finset.mem_filter.mp hk).2
  have hfib_sum : ∑ π ∈ (Finset.univ.filter fun π : LPInv σ ↦
      oddPairSum (lpPairVec hparts π) + evenPairSum (lpPairVec hparts π) = ℓ).filter
      (fun π ↦ lpPairVec hparts π = k), W (lpPairVec hparts π) =
      ({π : LPInv σ | lpPairVec hparts π = k}).toFinset.card * W k := by
    have hfilt : (Finset.univ.filter fun π : LPInv σ ↦
        oddPairSum (lpPairVec hparts π) + evenPairSum (lpPairVec hparts π) = ℓ).filter
        (fun π ↦ lpPairVec hparts π = k) =
        Finset.univ.filter (fun π : LPInv σ ↦ lpPairVec hparts π = k) := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨by rw [h2, hk_eq], h2⟩⟩
    rw [hfilt, Finset.sum_congr rfl (fun π hπ ↦ congrArg W (Finset.mem_filter.mp hπ).2),
      Finset.sum_const, smul_eq_mul]
    congr 2; ext π; simp
  rw [hfib_sum, ← Fintype.card_of_subtype (p := fun π : LPInv σ ↦ lpPairVec hparts π = k) _
    (by simp), Fintype.card_eq_nat_card, card_fiber_LPInv_eq σ hparts k]
  dsimp only [W]
  rw [← mul_assoc, mul_comm _ ((evenPartCount lam - _).choose _), mul_assoc,
    ← Finset.prod_mul_distrib]

private lemma split_pairVec_sum {n : ℕ} (lam : n.Partition) (ℓ : ℕ) (f :
    (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) → ℚ) :
    (∑ k ∈ Finset.univ.filter (fun k :
        (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) ↦
          oddPairSum k + evenPairSum k = ℓ), f k) =
      ∑ K ∈ Finset.range (oddPairCap lam + 1), ∑ L ∈ Finset.range (evenPairCap lam + 1),
        if K + L = ℓ then
          ∑ k ∈ Finset.univ.filter (fun k :
              (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) ↦
                oddPairSum k = K ∧ evenPairSum k = L), f k
        else 0 := by
  classical
  let s := Finset.univ.filter (fun k :
      (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) ↦
        oddPairSum k + evenPairSum k = ℓ)
  rw [← Finset.sum_fiberwise_of_maps_to (s := s)
    (g := fun k ↦ (oddPairSum k, evenPairSum k))
    (t := Finset.range (oddPairCap lam + 1) ×ˢ Finset.range (evenPairCap lam + 1))
    (fun k _ ↦ Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (oddPairSum_le_oddPairCap k)),
       Finset.mem_range.mpr (Nat.lt_succ_of_le (evenPairSum_le_evenPairCap k))⟩)]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun L _ ↦ ?_
  split_ifs with hKL
  · have hfilt : s.filter (fun k ↦ (oddPairSum k, evenPairSum k) = (K, L)) =
        Finset.univ.filter (fun k ↦ oddPairSum k = K ∧ evenPairSum k = L) := by
      ext k
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, h2, hKL], h1, h2⟩⟩
    rw [hfilt]
  · rw [Finset.sum_eq_zero]
    intro k hk
    rw [Finset.mem_filter] at hk
    have hk1 := (Finset.mem_filter.mp hk.1).2
    have hk2 := Prod.mk.inj hk.2
    exact absurd (by rw [← hk2.1, ← hk2.2, hk1]) hKL

/-- Exact $[2^*, 1^*]$ splitting count $\delta(T_{\mu_\ell} T_{\mu_\ell} \sigma_3^*)$ over
$\mathbb{Q}$ for any even partition $\lambda \vdash n$ and
$\ell \le \widetilde{\mathcal{P}} + \widetilde{\mathcal{Q}}$. -/
theorem classStructureConstant_muEll_splitting {n : ℕ} (lam : n.Partition)
    (heven : isEvenPartition lam) (ℓ : ℕ) (hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam) :
    (classStructureConstant (muEll lam heven ℓ hℓ) (muEll lam heven ℓ hℓ) lam : ℚ) =
      ∑ K ∈ Finset.range (oddPairCap lam + 1), ∑ L ∈ Finset.range (evenPairCap lam + 1),
        (if K + L = ℓ then (1 : ℚ) / (2 : ℚ) ^ (K + evenPartCount lam - L) else 0) *
          ((evenPartCount lam - 2 * L).choose ((evenPartCount lam - 2 * L) / 2) : ℚ) *
          ∑ k ∈ Finset.univ.filter (fun k :
              (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) ↦
                oddPairSum k = K ∧ evenPairSum k = L),
            ∏ c : lam.parts.toFinset,
              ((lam.parts.count c.1)! : ℚ) /
                (((k c).1 ! : ℚ) * ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) *
                (c.1 : ℚ) ^ (lam.parts.count c.1 - (k c).1) := by
  classical
  rw [classStructureConstant_muEll_splitting_nat lam heven ℓ hℓ, Nat.cast_sum, split_pairVec_sum]
  refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun L _ ↦ ?_
  split_ifs with hKL
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hK, hL⟩ := Finset.mem_filter.mp hk
    rw [hL, Nat.cast_mul, Nat.cast_prod]
    have hprod_cast : (∏ c : lam.parts.toFinset,
        (((lam.parts.count c.1)! / (2 ^ (k c).1 * (k c).1 ! *
          (lam.parts.count c.1 - 2 * (k c).1)!) : ℕ) : ℚ) *
          (((if Even c.1 then c.1 / 2 else c.1) : ℕ) : ℚ) ^ (lam.parts.count c.1 - 2 * (k c).1) *
          (c.1 : ℚ) ^ (k c).1) =
        ((1 : ℚ) / (2 : ℚ) ^ (K + evenPartCount lam - L)) *
          ∏ c : lam.parts.toFinset,
            ((lam.parts.count c.1)! : ℚ) /
              (((k c).1 ! : ℚ) * ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) *
              (c.1 : ℚ) ^ (lam.parts.count c.1 - (k c).1) := by
      have hterm : ∀ c : lam.parts.toFinset,
          (((lam.parts.count c.1)! / (2 ^ (k c).1 * (k c).1 ! *
            (lam.parts.count c.1 - 2 * (k c).1)!) : ℕ) : ℚ) *
            (((if Even c.1 then c.1 / 2 else c.1) : ℕ) : ℚ) ^
              (lam.parts.count c.1 - 2 * (k c).1) *
            (c.1 : ℚ) ^ (k c).1 =
          ((1 : ℚ) / (2 : ℚ) ^
              ((k c).1 + if Even c.1 then lam.parts.count c.1 - 2 * (k c).1 else 0)) *
            (((lam.parts.count c.1)! : ℚ) /
              (((k c).1 ! : ℚ) * ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) *
              (c.1 : ℚ) ^ (lam.parts.count c.1 - (k c).1)) := fun c ↦ by
        have hle : 2 * (k c).1 ≤ lam.parts.count c.1 := by
          have := (k c).2; omega
        have hdvd := two_pow_mul_factorial_mul_sub_dvd_factorial hle
        have hnz : ((2 ^ (k c).1 * (k c).1 ! * (lam.parts.count c.1 - 2 * (k c).1)! : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by positivity)
        rw [Nat.cast_div hdvd hnz]
        push_cast
        have hsub :
            lam.parts.count c.1 - 2 * (k c).1 + (k c).1 = lam.parts.count c.1 - (k c).1 := by
          omega
        by_cases hev : Even c.1
        · simp only [hev, ↓reduceIte]
          rw [Nat.cast_div (even_iff_two_dvd.mp hev) (by norm_num)]
          push_cast
          rw [div_pow, pow_add]
          have hpow : (c.1 : ℚ) ^ (lam.parts.count c.1 - 2 * (k c).1) * (c.1 : ℚ) ^ (k c).1 =
              (c.1 : ℚ) ^ (lam.parts.count c.1 - (k c).1) := by
            rw [← pow_add, hsub]
          calc (((lam.parts.count c.1)! : ℚ) /
              ((2 : ℚ) ^ (k c).1 * ((k c).1 ! : ℚ) *
                ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ))) *
              ((c.1 : ℚ) ^ (lam.parts.count c.1 - 2 * (k c).1) /
                (2 : ℚ) ^ (lam.parts.count c.1 - 2 * (k c).1)) * (c.1 : ℚ) ^ (k c).1
            _ = (1 / ((2 : ℚ) ^ (k c).1 * (2 : ℚ) ^ (lam.parts.count c.1 - 2 * (k c).1))) *
                (((lam.parts.count c.1)! : ℚ) /
                  (((k c).1 ! : ℚ) * ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) *
                  ((c.1 : ℚ) ^ (lam.parts.count c.1 - 2 * (k c).1) * (c.1 : ℚ) ^ (k c).1)) := by
                ring
            _ = _ := by rw [hpow]
        · simp only [hev, ↓reduceIte, add_zero]
          have hpow : (c.1 : ℚ) ^ (lam.parts.count c.1 - 2 * (k c).1) * (c.1 : ℚ) ^ (k c).1 =
              (c.1 : ℚ) ^ (lam.parts.count c.1 - (k c).1) := by
            rw [← pow_add, hsub]
          calc (((lam.parts.count c.1)! : ℚ) /
              ((2 : ℚ) ^ (k c).1 * ((k c).1 ! : ℚ) *
                ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ))) *
              (c.1 : ℚ) ^ (lam.parts.count c.1 - 2 * (k c).1) * (c.1 : ℚ) ^ (k c).1
            _ = (1 / (2 : ℚ) ^ (k c).1) *
                (((lam.parts.count c.1)! : ℚ) /
                  (((k c).1 ! : ℚ) * ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) *
                  ((c.1 : ℚ) ^ (lam.parts.count c.1 - 2 * (k c).1) * (c.1 : ℚ) ^ (k c).1)) := by
                ring
            _ = _ := by rw [hpow]
      have hcast_prod : (∏ c : lam.parts.toFinset,
          (((lam.parts.count c.1)! / (2 ^ (k c).1 * (k c).1 ! *
            (lam.parts.count c.1 - 2 * (k c).1)!) : ℕ) : ℚ) *
            (((if Even c.1 then c.1 / 2 else c.1) : ℕ) : ℚ) ^
              (lam.parts.count c.1 - 2 * (k c).1) *
            (c.1 : ℚ) ^ (k c).1) =
          ∏ c : lam.parts.toFinset,
            ((1 : ℚ) / (2 : ℚ) ^ ((k c).1 +
              if Even c.1 then lam.parts.count c.1 - 2 * (k c).1 else 0)) *
              (((lam.parts.count c.1)! : ℚ) /
                (((k c).1 ! : ℚ) * ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) *
                (c.1 : ℚ) ^ (lam.parts.count c.1 - (k c).1)) := by
        refine Finset.prod_congr rfl fun c _ ↦ hterm c
      have hsum_exp : (∑ c : lam.parts.toFinset,
          ((k c).1 + if Even c.1 then lam.parts.count c.1 - 2 * (k c).1 else 0)) =
          K + evenPartCount lam - L := by
        rw [Finset.sum_add_distrib, ← oddPairSum_add_evenPairSum k, hK, hL]
        have hev_sum : (∑ c : lam.parts.toFinset,
            if Even c.1 then lam.parts.count c.1 - 2 * (k c).1 else 0) =
            evenPartCount lam - 2 * L := by
          have hite : (∑ c : lam.parts.toFinset,
              if Even c.1 then lam.parts.count c.1 - 2 * (k c).1 else 0) =
              ∑ c : lam.parts.toFinset,
                ((if Even c.1 then lam.parts.count c.1 else 0) -
                  (if Even c.1 then 2 * (k c).1 else 0)) := by
            refine Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> rfl
          rw [hite, sum_sub_eq_sum_sub_sum]
          · congr 1
            · rw [evenPartCount_eq_sum_count, Finset.sum_filter,
                ← Finset.sum_attach lam.parts.toFinset
                  (fun c ↦ if Even c then lam.parts.count c else 0),
                Finset.attach_eq_univ]
            · rw [← hL, evenPairSum_def, Finset.mul_sum, Finset.sum_filter]
          · intro c _
            split_ifs
            · have := (k c).2; omega
            · exact le_rfl
        have h2L : 2 * L ≤ evenPartCount lam := by
          rw [← hL]
          exact (Nat.mul_le_mul_left 2 (evenPairSum_le_evenPairCap k)).trans
            (two_mul_evenPairCap_le lam)
        rw [hev_sum]
        omega
      rw [hcast_prod, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const_one,
        Finset.prod_pow_eq_pow_sum, hsum_exp]
    have hprod_mul : (∏ c : lam.parts.toFinset,
        ((((lam.parts.count c.1)! / (2 ^ (k c).1 * (k c).1 ! *
          (lam.parts.count c.1 - 2 * (k c).1)!)) *
          ((if Even c.1 then c.1 / 2 else c.1) ^ (lam.parts.count c.1 - 2 * (k c).1) *
            c.1 ^ (k c).1) : ℕ) : ℚ)) =
        ((1 : ℚ) / (2 : ℚ) ^ (K + evenPartCount lam - L)) *
          ∏ c : lam.parts.toFinset,
            ((lam.parts.count c.1)! : ℚ) /
              (((k c).1 ! : ℚ) * ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) *
              (c.1 : ℚ) ^ (lam.parts.count c.1 - (k c).1) := by
      rw [← hprod_cast]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      push_cast
      ring
    rw [hprod_mul]
    ring
  · simp

/-- Exact closed-form evaluation of the diagonal structure constant
$C_{\mu_\ell \lambda}^{\;\;\;\mu_\ell}$ over $\mathbb{Q}$ for any even partition
$\lambda \vdash n$ and $\ell \le \widetilde{\mathcal{P}} + \widetilde{\mathcal{Q}}$, using
signed integer powers of $2$ so cases with $n < \mathcal{P} + 3\mathcal{Q}$ avoid subtraction
truncation. -/
theorem classStructureConstant_muEll_diag {n : ℕ} (lam : n.Partition)
    (heven : isEvenPartition lam) (ℓ : ℕ) (hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam) :
    (classStructureConstant (muEll lam heven ℓ hℓ) lam (muEll lam heven ℓ hℓ) : ℚ) =
      (2 : ℚ) ^ (((n - lam.parts.card) / 2 : ℤ) - (evenPartCount lam : ℤ) + 2 * (ℓ : ℤ)) *
        (((n - lam.parts.card) / 2 + ℓ)! : ℚ) * ((lam.parts.card - 2 * ℓ)! : ℚ) *
        ∑ K ∈ Finset.range (oddPairCap lam + 1), ∑ L ∈ Finset.range (evenPairCap lam + 1),
          (if K + L = ℓ then (1 : ℚ) / (2 : ℚ) ^ (2 * K) else 0) *
            ((evenPartCount lam - 2 * L).choose ((evenPartCount lam - 2 * L) / 2) : ℚ) *
            ∑ k ∈ Finset.univ.filter (fun k :
                (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) ↦
                  oddPairSum k = K ∧ evenPairSum k = L),
              ∏ c : lam.parts.toFinset,
                (1 : ℚ) / ((c.1 : ℚ) ^ (k c).1 * ((k c).1 ! : ℚ) *
                  ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) := by
  classical
  rw [classStructureConstant_eq_mul_div_classSize, classStructureConstant_muEll_splitting]
  have hcs_ratio : (classSize lam : ℚ) / (classSize (muEll lam heven ℓ hℓ) : ℚ) =
      (TauCeti.zPart (muEll lam heven ℓ hℓ) : ℚ) / (TauCeti.zPart lam : ℚ) := by
    have hlam : (classSize lam : ℚ) * (TauCeti.zPart lam : ℚ) = (n ! : ℚ) := by
      exact_mod_cast classSize_mul_zPart lam
    have hmu : (classSize (muEll lam heven ℓ hℓ) : ℚ) *
        (TauCeti.zPart (muEll lam heven ℓ hℓ) : ℚ) = (n ! : ℚ) := by
      exact_mod_cast classSize_mul_zPart (muEll lam heven ℓ hℓ)
    have hz_lam : (TauCeti.zPart lam : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (TauCeti.zPart_pos lam).ne'
    have hcs_mu : (classSize (muEll lam heven ℓ hℓ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (classSize_pos (muEll lam heven ℓ hℓ)).ne'
    rw [div_eq_div_iff hcs_mu hz_lam, hlam, mul_comm, hmu]
  rw [mul_div_assoc, hcs_ratio, zPart_muEll]
  have hz_lam : (TauCeti.zPart lam : ℚ) = ∏ c : lam.parts.toFinset,
      (c.1 : ℚ) ^ lam.parts.count c.1 * ((lam.parts.count c.1)! : ℚ) := by
    rw [TauCeti.zPart_def, Nat.cast_prod, ← Finset.prod_attach lam.parts.toFinset]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [TauCeti.partMultiplicity_eq_count]; push_cast; rfl
  have hz_pos : (TauCeti.zPart lam : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.zPart_pos lam).ne'
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  split_ifs with hKL
  · simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hK, hL⟩ := Finset.mem_filter.mp hk
    have hL_le : L ≤ evenPartCount lam := by
      rw [← hL]
      exact (evenPairSum_le_evenPairCap k).trans (by
        have := two_mul_evenPairCap_le lam; omega)
    have h2_zpow : (1 : ℚ) / (2 : ℚ) ^ (K + evenPartCount lam - L) *
        ((2 : ℚ) ^ ((n - lam.parts.card) / 2 + ℓ)) =
        (2 : ℚ) ^ (((n - lam.parts.card) / 2 : ℤ) - (evenPartCount lam : ℤ) + 2 * (ℓ : ℤ)) *
          ((1 : ℚ) / (2 : ℚ) ^ (2 * K)) := by
      have hcard_le : lam.parts.card ≤ n := lam.card_parts_le
      obtain ⟨m, hm⟩ := (isEvenPartition_iff_even_sub_card_parts lam).mp heven
      have hm_div : (n - lam.parts.card) / 2 = m := by omega
      have hexp : (((n - lam.parts.card) / 2 + ℓ : ℕ) : ℤ) +
          (-((K + evenPartCount lam - L : ℕ) : ℤ)) =
          (((n - lam.parts.card) / 2 : ℤ) - (evenPartCount lam : ℤ) + 2 * (ℓ : ℤ)) +
            (-((2 * K : ℕ) : ℤ)) := by
        have hKL_le : L ≤ K + evenPartCount lam := by omega
        have h1 : (((n - lam.parts.card) / 2 : ℕ) : ℤ) = (m : ℤ) := by rw [hm_div]
        have h2 : (((n : ℤ) - (lam.parts.card : ℤ)) / 2 : ℤ) = (m : ℤ) := by
          have : (n : ℤ) - (lam.parts.card : ℤ) = 2 * (m : ℤ) := by omega
          rw [this, Int.mul_ediv_cancel_left _ (by decide)]
        rw [Nat.cast_add, h1, Nat.cast_sub hKL_le, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        change (m : ℤ) + (ℓ : ℤ) + -((K : ℤ) + (evenPartCount lam : ℤ) - (L : ℤ)) =
          ((n : ℤ) - (lam.parts.card : ℤ)) / 2 - (evenPartCount lam : ℤ) + 2 * (ℓ : ℤ) +
            -(2 * (K : ℤ))
        rw [h2]
        have hKL_int : (K : ℤ) + (L : ℤ) = (ℓ : ℤ) := by exact_mod_cast hKL
        omega
      have h2_lhs : (1 : ℚ) / (2 : ℚ) ^ (K + evenPartCount lam - L) *
          ((2 : ℚ) ^ ((n - lam.parts.card) / 2 + ℓ)) =
          (2 : ℚ) ^ ((((n - lam.parts.card) / 2 + ℓ : ℕ) : ℤ) +
            (-((K + evenPartCount lam - L : ℕ) : ℤ))) := by
        rw [one_div, mul_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
          ← zpow_add₀ (by norm_num)]
      have h2_rhs : (2 : ℚ) ^ (((n - lam.parts.card) / 2 : ℤ) - (evenPartCount lam : ℤ) +
            2 * (ℓ : ℤ)) * ((1 : ℚ) / (2 : ℚ) ^ (2 * K)) =
          (2 : ℚ) ^ ((((n - lam.parts.card) / 2 : ℤ) - (evenPartCount lam : ℤ) + 2 * (ℓ : ℤ)) +
            (-((2 * K : ℕ) : ℤ))) := by
        rw [one_div, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]
      rw [h2_lhs, h2_rhs, hexp]
    have hprod_div : (∏ c : lam.parts.toFinset,
        ((lam.parts.count c.1)! : ℚ) /
          (((k c).1 ! : ℚ) * ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) *
          (c.1 : ℚ) ^ (lam.parts.count c.1 - (k c).1)) / (TauCeti.zPart lam : ℚ) =
        ∏ c : lam.parts.toFinset,
          (1 : ℚ) / ((c.1 : ℚ) ^ (k c).1 * ((k c).1 ! : ℚ) *
            ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) := by
      rw [hz_lam, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      have hc_pos : (c.1 : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (lam.parts_pos (Multiset.mem_toFinset.mp c.2)).ne'
      have hm_ne : ((lam.parts.count c.1)! : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hkc_le : (k c).1 ≤ lam.parts.count c.1 := by
        have := (k c).2; omega
      have hpow_c : (c.1 : ℚ) ^ lam.parts.count c.1 =
          (c.1 : ℚ) ^ (lam.parts.count c.1 - (k c).1) * (c.1 : ℚ) ^ (k c).1 := by
        rw [← pow_add, Nat.sub_add_cancel hkc_le]
      rw [hpow_c]
      field_simp [hc_pos, hm_ne]
    calc ((1 : ℚ) / (2 : ℚ) ^ (K + evenPartCount lam - L) *
          ((evenPartCount lam - 2 * L).choose ((evenPartCount lam - 2 * L) / 2) : ℚ) *
          (∏ c : lam.parts.toFinset,
            ((lam.parts.count c.1)! : ℚ) /
              (((k c).1 ! : ℚ) * ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) *
              (c.1 : ℚ) ^ (lam.parts.count c.1 - (k c).1))) *
          (((2 ^ ((n - lam.parts.card) / 2 + ℓ) * ((n - lam.parts.card) / 2 + ℓ)! *
            (lam.parts.card - 2 * ℓ)! : ℕ) : ℚ) / (TauCeti.zPart lam : ℚ))
      _ = (1 : ℚ) / (2 : ℚ) ^ (K + evenPartCount lam - L) *
            ((2 : ℚ) ^ ((n - lam.parts.card) / 2 + ℓ)) *
            (((n - lam.parts.card) / 2 + ℓ)! : ℚ) * ((lam.parts.card - 2 * ℓ)! : ℚ) *
            ((evenPartCount lam - 2 * L).choose ((evenPartCount lam - 2 * L) / 2) : ℚ) *
            ((∏ c : lam.parts.toFinset,
              ((lam.parts.count c.1)! : ℚ) /
                (((k c).1 ! : ℚ) * ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) *
                (c.1 : ℚ) ^ (lam.parts.count c.1 - (k c).1)) / (TauCeti.zPart lam : ℚ)) := by
          push_cast; ring
      _ = _ := by rw [h2_zpow, hprod_div]; ring
  · simp

/-! ### 3. General Lower Bound on Column Sums -/

/-- Sum of diagonal $[2^*, 1^*]$ structure constants
$\sum_{\mu \in [2^*, 1^*]} C_{\mu \lambda}^{\;\;\;\mu}$. -/
noncomputable def twoOneColumnSumNat {n : ℕ} (lam : n.Partition) : ℕ :=
  ∑ μ ∈ Finset.univ.filter isTwoOnePartition, classStructureConstant μ lam μ

theorem twoOneColumnSumNat_def {n : ℕ} (lam : n.Partition) :
    twoOneColumnSumNat lam =
      ∑ μ ∈ Finset.univ.filter isTwoOnePartition, classStructureConstant μ lam μ := rfl

/-- The $[2^*, 1^*]$-restricted diagonal sum bounds `columnSumNat lam` from below. -/
theorem twoOneColumnSumNat_le_columnSumNat {n : ℕ} (lam : n.Partition) :
    twoOneColumnSumNat lam ≤ columnSumNat lam := by
  rw [twoOneColumnSumNat_def, columnSumNat_def]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Rational lower bound `(twoOneColumnSumNat lam : ℚ) ≤ columnSum lam`. -/
theorem cast_twoOneColumnSumNat_le_columnSum {n : ℕ} (lam : n.Partition) :
    (twoOneColumnSumNat lam : ℚ) ≤ columnSum lam := by
  rw [← cast_columnSumNat]
  exact_mod_cast twoOneColumnSumNat_le_columnSumNat lam

/-- Vanishing of `twoOneColumnSumNat lam` when `¬ isEvenPartition lam`. -/
theorem twoOneColumnSumNat_eq_zero_of_not_isEvenPartition {n : ℕ} (lam : n.Partition)
    (hodd : ¬ isEvenPartition lam) : twoOneColumnSumNat lam = 0 := by
  rw [twoOneColumnSumNat_def, Finset.sum_eq_zero]
  intro μ _
  exact (classStructureConstant_diag_eq_zero_of_not_isEvenPartition μ lam hodd).2

/-- Exact decomposition of `twoOneColumnSumNat lam` over the $\mu_\ell$ family for an even
partition $\lambda \vdash n$. -/
theorem twoOneColumnSumNat_eq_sum_muEll {n : ℕ} (lam : n.Partition) (heven : isEvenPartition lam) :
    twoOneColumnSumNat lam =
      ∑ ℓ : Fin (oddPairCap lam + evenPairCap lam + 1),
        classStructureConstant (muEll lam heven ℓ.1 (Nat.le_of_lt_succ ℓ.2)) lam
          (muEll lam heven ℓ.1 (Nat.le_of_lt_succ ℓ.2)) := by
  rw [twoOneColumnSumNat_def]
  let f (ℓ : Fin (oddPairCap lam + evenPairCap lam + 1)) : n.Partition :=
    muEll lam heven ℓ.1 (Nat.le_of_lt_succ ℓ.2)
  have hsub : Finset.univ.image f ⊆ Finset.univ.filter isTwoOnePartition := by
    intro μ hμ
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hμ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isTwoOnePartition_muEll _ _ _ _⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    intro ℓ₁ _ ℓ₂ _ h
    exact Fin.ext (by simpa [f] using h)
  · intro μ hμ hnmem
    have htwo : isTwoOnePartition μ := (Finset.mem_filter.mp hμ).2
    rcases exists_muEll_or_classStructureConstant_eq_zero lam μ htwo with
      ⟨heven', ℓ, hℓ, rfl⟩ | h0
    · exfalso
      apply hnmem
      refine Finset.mem_image.mpr ⟨⟨ℓ, Nat.lt_succ_of_le hℓ⟩, Finset.mem_univ _, rfl⟩
    · exact h0

/-- Exact rational evaluation of `twoOneColumnSumNat lam` for an even partition
$\lambda \vdash n$. -/
theorem cast_twoOneColumnSumNat_eq_formula {n : ℕ} (lam : n.Partition)
    (heven : isEvenPartition lam) :
    (twoOneColumnSumNat lam : ℚ) =
      ∑ ℓ ∈ Finset.range (oddPairCap lam + evenPairCap lam + 1),
        (2 : ℚ) ^ (((n - lam.parts.card) / 2 : ℤ) - (evenPartCount lam : ℤ) + 2 * (ℓ : ℤ)) *
          (((n - lam.parts.card) / 2 + ℓ)! : ℚ) * ((lam.parts.card - 2 * ℓ)! : ℚ) *
          ∑ K ∈ Finset.range (oddPairCap lam + 1), ∑ L ∈ Finset.range (evenPairCap lam + 1),
            (if K + L = ℓ then (1 : ℚ) / (2 : ℚ) ^ (2 * K) else 0) *
              ((evenPartCount lam - 2 * L).choose ((evenPartCount lam - 2 * L) / 2) : ℚ) *
              ∑ k ∈ Finset.univ.filter (fun k :
                  (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) ↦
                    oddPairSum k = K ∧ evenPairSum k = L),
                ∏ c : lam.parts.toFinset,
                  (1 : ℚ) / ((c.1 : ℚ) ^ (k c).1 * ((k c).1 ! : ℚ) *
                    ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ)) := by
  rw [twoOneColumnSumNat_eq_sum_muEll lam heven, Nat.cast_sum]
  have hsum : (∑ ℓ : Fin (oddPairCap lam + evenPairCap lam + 1),
      (classStructureConstant (muEll lam heven ℓ.1 (Nat.le_of_lt_succ ℓ.2)) lam
        (muEll lam heven ℓ.1 (Nat.le_of_lt_succ ℓ.2)) : ℚ)) =
      ∑ ℓ : Fin (oddPairCap lam + evenPairCap lam + 1),
        (if hℓ : ℓ.1 ≤ oddPairCap lam + evenPairCap lam then
          (classStructureConstant (muEll lam heven ℓ.1 hℓ) lam
            (muEll lam heven ℓ.1 hℓ) : ℚ) else 0) :=
    Finset.sum_congr rfl fun ℓ _ ↦ by
      split_ifs with h
      · rfl
      · exact absurd (Nat.le_of_lt_succ ℓ.2) h
  rw [hsum, Fin.sum_univ_eq_sum_range (fun ℓ ↦
    if hℓ : ℓ ≤ oddPairCap lam + evenPairCap lam then
      (classStructureConstant (muEll lam heven ℓ hℓ) lam (muEll lam heven ℓ hℓ) : ℚ)
    else 0)]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ_le : ℓ ≤ oddPairCap lam + evenPairCap lam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  split_ifs
  exact classStructureConstant_muEll_diag lam heven ℓ hℓ_le

/-- General $[2^*, 1^*]$ lower bound on the column sum of normalized central characters
$\sum_{R \vdash n} \widehat{\chi}^R(T_\lambda)$ for any even partition $\lambda \vdash n$. -/
theorem columnSum_lowerBound_general {n : ℕ} (lam : n.Partition) (heven : isEvenPartition lam) :
    (∑ ℓ ∈ Finset.range (oddPairCap lam + evenPairCap lam + 1),
      (2 : ℚ) ^ (((n - lam.parts.card) / 2 : ℤ) - (evenPartCount lam : ℤ) + 2 * (ℓ : ℤ)) *
        (((n - lam.parts.card) / 2 + ℓ)! : ℚ) * ((lam.parts.card - 2 * ℓ)! : ℚ) *
        ∑ K ∈ Finset.range (oddPairCap lam + 1), ∑ L ∈ Finset.range (evenPairCap lam + 1),
          (if K + L = ℓ then (1 : ℚ) / (2 : ℚ) ^ (2 * K) else 0) *
            ((evenPartCount lam - 2 * L).choose ((evenPartCount lam - 2 * L) / 2) : ℚ) *
            ∑ k ∈ Finset.univ.filter (fun k :
                (∀ c : lam.parts.toFinset, Fin (lam.parts.count c.1 / 2 + 1)) ↦
                  oddPairSum k = K ∧ evenPairSum k = L),
              ∏ c : lam.parts.toFinset,
                (1 : ℚ) / ((c.1 : ℚ) ^ (k c).1 * ((k c).1 ! : ℚ) *
                  ((lam.parts.count c.1 - 2 * (k c).1)! : ℚ))) ≤
      columnSum lam := by
  rw [← cast_twoOneColumnSumNat_eq_formula lam heven]
  exact cast_twoOneColumnSumNat_le_columnSum lam

end Papers.arxiv_2406_17613
