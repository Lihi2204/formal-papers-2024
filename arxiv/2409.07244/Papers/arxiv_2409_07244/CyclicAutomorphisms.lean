module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, Geetha Venkataraman,
   "Conjugacy classes of completely reducible cyclic subgroups of GL$(2, q)$",
   arXiv:2409.07244 (v1), https://arxiv.org/abs/2409.07244v1,
   DOI: https://doi.org/10.1080/00927872.2023.2179634.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Aut
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Data.ZMod.Divisibility
import TauCeti.RingTheory.ZMod.UnitsTwoPow

/-!
# Automorphisms of $\mathbb{Z}_m$ and Cyclic Subgroups in $\mathbb{Z}_m \times \mathbb{Z}_m$

Arithmetic and group-theoretic foundations on $\mathrm{Aut}(\mathbb{Z}_m)$ and
$\mathbb{Z}_m \times \mathbb{Z}_m$ under standard Lean axioms: `mulAutZModEquivUnits`, the
functions $\rho(m)$ and $\delta(m)$ in intrinsic and prime-factorization forms, involution counts in
$\mathrm{Aut}(\mathbb{Z}_{2^{\beta_0}})$ and $\mathrm{Aut}(\mathbb{Z}_m)$, the exponent-$2$
characterization $m = 2^t \cdot 3^s$ ($t \le 3$, $s \le 1$) with its four isomorphism cases, and
the count $\rho(m)$ of cyclic subgroups of order $m$ in $\mathbb{Z}_m \times \mathbb{Z}_m$.

## Main declarations

* `Papers.arxiv_2409_07244.mulAutZModEquivUnits`
* `Papers.arxiv_2409_07244.rho`, `Papers.arxiv_2409_07244.delta`,
  `Papers.arxiv_2409_07244.rhoPrimeDecomp`, `Papers.arxiv_2409_07244.deltaPrimeDecomp`
* `Papers.arxiv_2409_07244.card_orderOf_eq_two_mulAut_two_pow`,
  `Papers.arxiv_2409_07244.card_sq_eq_one_mulAut_zmod`,
  `Papers.arxiv_2409_07244.card_orderOf_eq_two_mulAut_zmod`
* `Papers.arxiv_2409_07244.forall_sq_eq_one_mulAut_zmod_iff`
* `Papers.arxiv_2409_07244.totient_formula_prime_pow_cyclic_subgroups`,
  `Papers.arxiv_2409_07244.card_cyclic_subgroups_zmod_prod`

## Source correspondence

* `main.tex` (`arXiv:2409.07244v1`):
  `Theorem A` (`\label{conj_clses_of_cylc_sbgrps}`, lines 203–213 & 359–366),
  `Lemma 2.1` (`\label{elmts_of_odr_2}`, lines 259–271),
  `Note 1` (`\label{spcl_elmnts_of_odr_2}`, lines 274–285), and
  `Lemma 2.3` (`\label{Fix_da}`, lines 324–336).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_07244

/-! ### Multiplicative automorphism group of $\mathbb{Z}_m$ -/

/-- Multiplicative group isomorphism identifying the automorphism group of
$\mathrm{Multiplicative}(\mathbb{Z}_m)$ with the group of units $(\mathbb{Z}_m)^\times$. -/
def mulAutZModEquivUnits (m : ℕ) : MulAut (Multiplicative (ZMod m)) ≃* (ZMod m)ˣ :=
  (MulAutMultiplicative (ZMod m)).trans
    ((ZMod.AddAutEquivUnits m).toMultiplicative.trans (MulEquiv.multiplicativeAdditive (ZMod m)ˣ))

/-- Underlying residue class of `mulAutZModEquivUnits m l` evaluated at the additive generator. -/
theorem coe_mulAutZModEquivUnits_apply {m : ℕ} (l : MulAut (Multiplicative (ZMod m))) :
    ((mulAutZModEquivUnits m l : (ZMod m)ˣ) : ZMod m) =
      Multiplicative.toAdd (l (Multiplicative.ofAdd 1)) := by
  simp [mulAutZModEquivUnits, MulAutMultiplicative, AddEquiv.toMultiplicative]; rfl

/-- Action of $l \in \mathrm{Aut}(\mathbb{Z}_m)$ as multiplication by the unit
`mulAutZModEquivUnits m l` in $\mathbb{Z}_m$. -/
@[simp]
theorem toAdd_mulAutZMod_apply {m : ℕ} (l : MulAut (Multiplicative (ZMod m))) (x : ZMod m) :
    Multiplicative.toAdd (l (Multiplicative.ofAdd x)) =
      ((mulAutZModEquivUnits m l : (ZMod m)ˣ) : ZMod m) * x := by
  let f : AddAut (ZMod m) := AddEquiv.toMultiplicative.symm l
  have hf : f 1 * x = f x := by
    rw [mul_comm, ← x.intCast_zmod_cast, ← zsmul_eq_mul, ← map_zsmul, zsmul_one]
  rw [coe_mulAutZModEquivUnits_apply]; exact hf.symm

/-- Inverse isomorphism action of a unit $u \in (\mathbb{Z}_m)^\times$ on
$\mathrm{Multiplicative}(\mathbb{Z}_m)$. -/
@[simp]
theorem mulAutZModEquivUnits_symm_apply {m : ℕ} (u : (ZMod m)ˣ) (x : ZMod m) :
    (mulAutZModEquivUnits m).symm u (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd ((u : ZMod m) * x) := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_mulAutZMod_apply, MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-! ### Arithmetic functions $\rho(m)$ and $\delta(m)$ -/

/-- The arithmetic function $\rho(m) = \prod_{p \mid m} (p^{v_p(m)} + p^{v_p(m) - 1})$. -/
def rho (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, (p ^ m.factorization p + p ^ (m.factorization p - 1))

/-- Explicit product formula for `rho m`. -/
theorem rho_def (m : ℕ) :
    rho m = ∏ p ∈ m.primeFactors, (p ^ m.factorization p + p ^ (m.factorization p - 1)) := by rfl

/-- The arithmetic function $\delta(m)$ counting solutions to $l^2 = 1$ in
$\mathrm{Aut}(\mathbb{Z}_m)$ for $m > 0$. -/
def delta (m : ℕ) : ℕ :=
  if m.factorization 2 ≤ 1 then 2 ^ (m.primeFactors.erase 2).card
  else if m.factorization 2 = 2 then 2 ^ ((m.primeFactors.erase 2).card + 1)
  else 2 ^ ((m.primeFactors.erase 2).card + 2)

/-- Explicit conditional formula for `delta m`. -/
theorem delta_def (m : ℕ) :
    delta m = if m.factorization 2 ≤ 1 then 2 ^ (m.primeFactors.erase 2).card
      else if m.factorization 2 = 2 then 2 ^ ((m.primeFactors.erase 2).card + 1)
      else 2 ^ ((m.primeFactors.erase 2).card + 2) := by rfl

/-- `delta m` is strictly positive for every natural number $m$. -/
theorem delta_pos (m : ℕ) : 0 < delta m := by rw [delta_def]; split_ifs <;> positivity

/-- Indexed prime-factorization form of $\rho(m)$ for $m = 2^{\beta_0} \prod_{i} p_i^{\beta_i}$. -/
def rhoPrimeDecomp {r : ℕ} (β₀ : ℕ) (p : Fin r → ℕ) (β : Fin r → ℕ) : ℕ :=
  if β₀ = 0 then ∏ i, (p i ^ β i + p i ^ (β i - 1))
  else (2 ^ β₀ + 2 ^ (β₀ - 1)) * ∏ i, (p i ^ β i + p i ^ (β i - 1))

/-- Explicit conditional formula for `rhoPrimeDecomp`. -/
theorem rhoPrimeDecomp_def {r : ℕ} (β₀ : ℕ) (p : Fin r → ℕ) (β : Fin r → ℕ) :
    rhoPrimeDecomp β₀ p β = if β₀ = 0 then ∏ i, (p i ^ β i + p i ^ (β i - 1))
      else (2 ^ β₀ + 2 ^ (β₀ - 1)) * ∏ i, (p i ^ β i + p i ^ (β i - 1)) := by rfl

/-- Indexed prime-factorization form of $\delta(m)$ for $r$ distinct odd prime factors and $2$-adic
exponent $\beta_0$. -/
def deltaPrimeDecomp (r β₀ : ℕ) : ℕ :=
  if β₀ ≤ 1 then 2 ^ r else if β₀ = 2 then 2 ^ (r + 1) else 2 ^ (r + 2)

/-- Explicit conditional formula for `deltaPrimeDecomp`. -/
theorem deltaPrimeDecomp_def (r β₀ : ℕ) :
    deltaPrimeDecomp r β₀ =
      if β₀ ≤ 1 then 2 ^ r else if β₀ = 2 then 2 ^ (r + 1) else 2 ^ (r + 2) := by rfl

private theorem prime_decomp_props {r m β₀ : ℕ} {p β : Fin r → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_odd : ∀ i, Odd (p i)) (hp_inj : Function.Injective p)
    (hβ : ∀ i, 1 ≤ β i) (hm : m = 2 ^ β₀ * ∏ i, p i ^ β i) :
    m.factorization 2 = β₀ ∧ (∀ i, m.factorization (p i) = β i) ∧
      m.primeFactors.erase 2 = Finset.univ.image p := by
  subst hm
  have hne2 : ∀ i, p i ≠ 2 := fun i h ↦ Nat.not_odd_iff.mpr rfl (h ▸ hp_odd i)
  have hne : ∀ i : Fin r, p i ^ β i ≠ 0 := fun i ↦ pow_ne_zero _ (hp_prime i).ne_zero
  have hprod_ne : (∏ i, p i ^ β i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i
  have hm_ne : 2 ^ β₀ * (∏ i, p i ^ β i) ≠ 0 := mul_ne_zero (pow_ne_zero β₀ (by decide)) hprod_ne
  have hfac_prod : ∀ q, (∏ i, p i ^ β i).factorization q = ∑ i, (p i ^ β i).factorization q :=
    fun q ↦ by classical rw [Nat.factorization_prod (fun i _ ↦ hne i)]; simp
  have hfac2 : (2 ^ β₀ * ∏ i, p i ^ β i).factorization 2 = β₀ := by
    rw [Nat.factorization_mul (pow_ne_zero β₀ (by decide)) hprod_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hfac_prod,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Nat.Prime.factorization_pow (hp_prime i)]; exact Finsupp.single_eq_of_ne (hne2 i).symm,
      add_zero]
  have hfaci : ∀ i, (2 ^ β₀ * ∏ j, p j ^ β j).factorization (p i) = β i := fun i ↦ by
    rw [Nat.factorization_mul (pow_ne_zero β₀ (by decide)) hprod_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (hne2 i), zero_add,
      hfac_prod, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [Nat.Prime.factorization_pow (hp_prime j)]
        exact Finsupp.single_eq_of_ne (hp_inj.ne hji).symm)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim),
      Nat.Prime.factorization_pow (hp_prime i), Finsupp.single_eq_same]
  refine ⟨hfac2, hfaci, Finset.ext fun q ↦ ?_⟩
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hq2, hq_mem⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ ⟨hne2 i, Nat.mem_primeFactors.mpr
    ⟨hp_prime i, dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self (p i) (by have := hβ i; omega))
      (Finset.dvd_prod_of_mem (fun j ↦ p j ^ β j) (Finset.mem_univ i))) _, hm_ne⟩⟩⟩
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  rcases hqp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq_mem) with h2 | hprod
  · exact (hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2))).elim
  · obtain ⟨i, _, hqi⟩ := Prime.exists_mem_finset_dvd hqp.prime hprod
    exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hqp (hp_prime i)).mp (hqp.dvd_of_dvd_pow hqi)).symm⟩

/-- Agreement of `rho m` with the indexed prime-decomposition formula `rhoPrimeDecomp`. -/
theorem rho_eq_rhoPrimeDecomp {r m β₀ : ℕ} {p β : Fin r → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_odd : ∀ i, Odd (p i)) (hp_inj : Function.Injective p)
    (hβ : ∀ i, 1 ≤ β i) (hm : m = 2 ^ β₀ * ∏ i, p i ^ β i) :
    rho m = rhoPrimeDecomp β₀ p β := by
  obtain ⟨hfac2, hfaci, herase⟩ := prime_decomp_props hp_prime hp_odd hp_inj hβ hm
  have hodd : ∏ q ∈ m.primeFactors.erase 2, (q ^ m.factorization q + q ^ (m.factorization q - 1)) =
      ∏ i, (p i ^ β i + p i ^ (β i - 1)) := by
    rw [herase, Finset.prod_image fun i _ j _ hij ↦ hp_inj hij]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hfaci i]
  rw [rho_def, rhoPrimeDecomp_def]; split_ifs with hβ0
  · have hnot2 : 2 ∉ m.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2, hβ0, not_not]
    rw [← Finset.erase_eq_of_notMem hnot2, hodd]
  · have hmem2 : 2 ∈ m.primeFactors := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
    rw [← Finset.insert_erase hmem2, Finset.prod_insert (Finset.notMem_erase 2 _), hfac2, hodd]

/-- Agreement of `delta m` with the indexed prime-decomposition formula `deltaPrimeDecomp`. -/
theorem delta_eq_deltaPrimeDecomp {r m β₀ : ℕ} {p β : Fin r → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_odd : ∀ i, Odd (p i)) (hp_inj : Function.Injective p)
    (hβ : ∀ i, 1 ≤ β i) (hm : m = 2 ^ β₀ * ∏ i, p i ^ β i) :
    delta m = deltaPrimeDecomp r β₀ := by
  obtain ⟨hfac2, _, herase⟩ := prime_decomp_props hp_prime hp_odd hp_inj hβ hm
  rw [delta_def, deltaPrimeDecomp_def, hfac2, herase,
    Finset.card_image_of_injective _ hp_inj, Finset.card_fin]

/-- The sum $\rho(m) + \delta(m)$ is even for every natural number $m$. -/
theorem even_rho_add_delta (m : ℕ) : Even (rho m + delta m) := by
  have hev2 : ∀ {k : ℕ}, k ≠ 0 → Even (2 ^ k) := fun hk ↦ even_iff_two_dvd.mpr (dvd_pow_self 2 hk)
  by_cases hne : (m.primeFactors.erase 2).Nonempty
  · obtain ⟨q, hq⟩ := hne
    have hqo : Odd q := (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2).odd_of_ne_two
      (Finset.mem_erase.mp hq).1
    have hrho : Even (rho m) := by
      rw [rho_def, ← Finset.insert_erase (Finset.mem_of_mem_erase hq),
        Finset.prod_insert (Finset.notMem_erase q _)]
      exact (hqo.pow.add_odd hqo.pow).mul_right _
    have hc : (m.primeFactors.erase 2).card ≠ 0 := (Finset.card_pos.mpr ⟨q, hq⟩).ne'
    have hdel : Even (delta m) := by
      rw [delta_def]; split_ifs <;> [exact hev2 hc; exact hev2 (by omega); exact hev2 (by omega)]
    exact hrho.add hdel
  · have hempty : m.primeFactors.erase 2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    by_cases hmem2 : 2 ∈ m.primeFactors
    · have hpf : m.primeFactors = {2} := by rw [← Finset.insert_erase hmem2, hempty]; rfl
      have hne0 : m.factorization 2 ≠ 0 :=
        Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hmem2)
      rw [rho_def, hpf, Finset.prod_singleton, delta_def, hempty, Finset.card_empty]
      by_cases hle1 : m.factorization 2 ≤ 1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hle1).elim, show m.factorization 2 = 1 by omega]; decide
      · refine ((hev2 (by omega)).add (hev2 (by omega))).add ?_
        rw [ite_eq_right_iff.mpr fun h ↦ (hle1 h).elim]; split_ifs <;> decide
    · have hfac0 : m.factorization 2 = 0 := by
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hmem2
      have hpf : m.primeFactors = ∅ := by rwa [Finset.erase_eq_of_notMem hmem2] at hempty
      rw [rho_def, hpf, Finset.prod_empty, delta_def, hfac0, hempty, Finset.card_empty]; decide

/-! ### Structure and involutions of $\mathrm{Aut}(\mathbb{Z}_{2^{\beta_0}})$ and
$\mathrm{Aut}(\mathbb{Z}_m)$ -/

private noncomputable def optionOrderTwoEquivSqEqOne (G : Type*) [Group G] :
    Option {g : G // orderOf g = 2} ≃ {g : G // g ^ 2 = 1} where
  toFun | none => ⟨1, one_pow 2⟩ | some ⟨g, hg⟩ => ⟨g, hg ▸ pow_orderOf_eq_one g⟩
  invFun y := by
    classical
    exact if h : y.1 = 1 then none else some ⟨y.1,
      ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr y.2)).resolve_left
        fun h1 ↦ h (orderOf_eq_one_iff.mp h1)⟩
  left_inv
    | none => by simp
    | some ⟨g, hg⟩ => by simp [show g ≠ 1 from fun h1 ↦ by rw [h1, orderOf_one] at hg; omega]
  right_inv y := by by_cases h : y.1 = 1 <;> (ext; simp [h])

private theorem card_sq_eq_one_eq_add_one (G : Type*) [Group G] [Finite G] :
    Nat.card {g : G // g ^ 2 = 1} = Nat.card {g : G // orderOf g = 2} + 1 := by
  classical cases nonempty_fintype G
  rw [← Nat.card_congr (optionOrderTwoEquivSqEqOne G)]; simp [Nat.card_eq_fintype_card]

private theorem card_sq_eq_one_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card {g : G // g ^ 2 = 1} = Nat.card {h : H // h ^ 2 = 1} :=
  Nat.card_congr ⟨fun x ↦ ⟨e x.1, by rw [← map_pow, x.2, map_one]⟩,
    fun y ↦ ⟨e.symm y.1, by rw [← map_pow, y.2, map_one]⟩,
    fun x ↦ Subtype.ext (e.symm_apply_apply x.1), fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩

private theorem card_orderOf_eq_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (d : ℕ) :
    Nat.card {g : G // orderOf g = d} = Nat.card {h : H // orderOf h = d} :=
  Nat.card_congr ⟨fun x ↦ ⟨e x.1, (MulEquiv.orderOf_eq e x.1).trans x.2⟩,
    fun y ↦ ⟨e.symm y.1, (MulEquiv.orderOf_eq e.symm y.1).trans y.2⟩,
    fun x ↦ Subtype.ext (e.symm_apply_apply x.1), fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩

private def multiplicativeProdMulEquiv (A B : Type*) [AddGroup A] [AddGroup B] :
    Multiplicative (A × B) ≃* Multiplicative A × Multiplicative B :=
  ⟨⟨fun x ↦ (.ofAdd x.toAdd.1, .ofAdd x.toAdd.2), fun y ↦ .ofAdd (y.1.toAdd, y.2.toAdd),
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private theorem card_sq_eq_one_of_isCyclic_of_even_card {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (h2 : 2 ∣ Nat.card G) : Nat.card {g : G // g ^ 2 = 1} = 2 := by
  classical cases nonempty_fintype G
  rw [card_sq_eq_one_eq_add_one]; rw [Nat.card_eq_fintype_card] at h2 ⊢
  rw [Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient h2]; rfl

/-- The automorphism group $\mathrm{Aut}(\mathbb{Z}_{2^1})$ is trivial. -/
theorem subsingleton_mulAut_zmod_two_pow_one :
    Subsingleton (MulAut (Multiplicative (ZMod (2 ^ 1)))) :=
  (mulAutZModEquivUnits 2).toEquiv.subsingleton

/-- The automorphism group $\mathrm{Aut}(\mathbb{Z}_{2^2})$ is cyclic of order $2$. -/
theorem isCyclic_and_card_mulAut_zmod_two_pow_two :
    IsCyclic (MulAut (Multiplicative (ZMod (2 ^ 2)))) ∧
      Nat.card (MulAut (Multiplicative (ZMod (2 ^ 2)))) = 2 := by
  refine ⟨(mulAutZModEquivUnits (2 ^ 2)).isCyclic.mpr ZMod.isCyclic_units_four, ?_⟩
  rw [Nat.card_congr (mulAutZModEquivUnits (2 ^ 2)).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]; rfl

/-- For $\beta_0 \ge 3$, the automorphism group $\mathrm{Aut}(\mathbb{Z}_{2^{\beta_0}})$ is
isomorphic to $\mathbb{Z}_{2^{\beta_0 - 2}} \times \mathbb{Z}_2$. -/
theorem mulAut_zmod_two_pow_equiv {β₀ : ℕ} (hβ₀ : 3 ≤ β₀) :
    Nonempty (MulAut (Multiplicative (ZMod (2 ^ β₀))) ≃*
      Multiplicative (ZMod (2 ^ (β₀ - 2)) × ZMod 2)) := by
  obtain ⟨e, rfl⟩ : ∃ e, β₀ = e + 2 := ⟨β₀ - 2, by omega⟩
  exact ⟨(mulAutZModEquivUnits (2 ^ (e + 2))).trans
    ((TauCeti.ZMod.unitsTwoPowEquiv e).trans AddEquiv.prodComm.toMultiplicative)⟩

private theorem card_sq_eq_one_units_two_pow {b : ℕ} (hb : 1 ≤ b) :
    Nat.card {u : (ZMod (2 ^ b))ˣ // u ^ 2 = 1} =
      if b = 1 then 1 else if b = 2 then 2 else 4 := by
  split_ifs with hb1 hb2
  · subst hb1; have hsub : Subsingleton (ZMod 2)ˣ := inferInstance
    have : Unique {u : (ZMod (2 ^ 1))ˣ // u ^ 2 = 1} :=
      ⟨⟨1, one_pow 2⟩, fun x ↦ Subtype.ext (@Subsingleton.elim (ZMod 2)ˣ hsub _ _)⟩
    exact Nat.card_unique
  · subst hb2; have : IsCyclic (ZMod (2 ^ 2))ˣ := ZMod.isCyclic_units_four
    refine card_sq_eq_one_of_isCyclic_of_even_card ?_
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  · obtain ⟨e⟩ := mulAut_zmod_two_pow_equiv (by omega : 3 ≤ b)
    rw [← card_sq_eq_one_congr (mulAutZModEquivUnits (2 ^ b)),
      card_sq_eq_one_congr (e.trans (multiplicativeProdMulEquiv _ _)), show
        Nat.card {p : Multiplicative (ZMod (2 ^ (b - 2))) × Multiplicative (ZMod 2) // p ^ 2 = 1} =
          Nat.card {g : Multiplicative (ZMod (2 ^ (b - 2))) // g ^ 2 = 1} *
            Nat.card {h : Multiplicative (ZMod 2) // h ^ 2 = 1} from
        (Nat.card_congr ⟨fun x ↦ (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩),
          fun y ↦ ⟨(y.1.1, y.2.1), Prod.ext y.1.2 y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
          (Nat.card_prod _ _)]
    have : NeZero (2 ^ (b - 2)) := ⟨pow_ne_zero _ (by decide)⟩
    rw [card_sq_eq_one_of_isCyclic_of_even_card (by
        rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
        exact dvd_pow_self 2 (by omega)),
      card_sq_eq_one_of_isCyclic_of_even_card (by
        rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])]

/-- For $\beta_0 \ge 1$, the number of elements of order $2$ in
$\mathrm{Aut}(\mathbb{Z}_{2^{\beta_0}})$ is $0$ when $\beta_0 = 1$, $1$ when $\beta_0 = 2$, and $3$
when $\beta_0 \ge 3$. -/
theorem card_orderOf_eq_two_mulAut_two_pow {β₀ : ℕ} (hβ₀ : 1 ≤ β₀) :
    Nat.card {l : MulAut (Multiplicative (ZMod (2 ^ β₀))) // orderOf l = 2} =
      if β₀ = 1 then 0 else if β₀ = 2 then 1 else 3 := by
  have : NeZero (2 ^ β₀) := ⟨pow_ne_zero _ (by decide)⟩
  have hsq : Nat.card {l : MulAut (Multiplicative (ZMod (2 ^ β₀))) // l ^ 2 = 1} =
      if β₀ = 1 then 1 else if β₀ = 2 then 2 else 4 :=
    (card_sq_eq_one_congr (mulAutZModEquivUnits (2 ^ β₀))).trans (card_sq_eq_one_units_two_pow hβ₀)
  rw [card_sq_eq_one_eq_add_one] at hsq; split_ifs at hsq ⊢ <;> omega

private theorem card_sq_eq_one_units_odd_prime_pow {p b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hb : 1 ≤ b) : Nat.card {u : (ZMod (p ^ b))ˣ // u ^ 2 = 1} = 2 := by
  have : NeZero (p ^ b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : IsCyclic (ZMod (p ^ b))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 b
  refine card_sq_eq_one_of_isCyclic_of_even_card ?_
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _

private theorem card_sq_eq_one_units_zmod {m : ℕ} (hm : 0 < m) :
    Nat.card {u : (ZMod m)ˣ // u ^ 2 = 1} = delta m := by
  rw [card_sq_eq_one_congr (ZMod.unitsEquivPi hm.ne'), show
    Nat.card {f : ∀ p : m.primeFactors, (ZMod (p.1 ^ m.factorization p.1))ˣ // f ^ 2 = 1} =
      ∏ p ∈ m.primeFactors, Nat.card {u : (ZMod (p ^ m.factorization p))ˣ // u ^ 2 = 1} by
    rw [← Finset.prod_coe_sort m.primeFactors
      (fun q ↦ Nat.card {u : (ZMod (q ^ m.factorization q))ˣ // u ^ 2 = 1}), ← Nat.card_pi]
    exact Nat.card_congr ⟨fun x i ↦ ⟨x.1 i, congrFun x.2 i⟩,
      fun y ↦ ⟨fun i ↦ (y i).1, funext fun i ↦ (y i).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩]
  let c := (m.primeFactors.erase 2).card
  have hodd : ∏ p ∈ m.primeFactors.erase 2,
      Nat.card {u : (ZMod (p ^ m.factorization p))ˣ // u ^ 2 = 1} = 2 ^ c := by
    trans ∏ _p ∈ m.primeFactors.erase 2, 2
    · exact Finset.prod_congr rfl fun p hp ↦ card_sq_eq_one_units_odd_prime_pow
        (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2) (Finset.mem_erase.mp hp).1
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (Nat.support_factorization m ▸ (Finset.mem_erase.mp hp).2)))
    · simp [c]
  rw [show delta m = if m.factorization 2 ≤ 1 then 2 ^ c
      else if m.factorization 2 = 2 then 2 ^ (c + 1) else 2 ^ (c + 2) from delta_def m]
  by_cases hmem2 : 2 ∈ m.primeFactors
  · have hb2 : 1 ≤ m.factorization 2 :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hmem2))
    have hprod : ∏ q ∈ m.primeFactors,
        Nat.card {u : (ZMod (q ^ m.factorization q))ˣ // u ^ 2 = 1} =
        Nat.card {u : (ZMod (2 ^ m.factorization 2))ˣ // u ^ 2 = 1} * 2 ^ c := by
      rw [← Finset.insert_erase hmem2, Finset.prod_insert (Finset.notMem_erase 2 _), hodd]
    rw [hprod, card_sq_eq_one_units_two_pow hb2]
    rcases (by omega : m.factorization 2 = 1 ∨ m.factorization 2 = 2 ∨ 3 ≤ m.factorization 2) with
      h1 | h2 | h3
    · rw [h1]; simp
    · rw [h2]; simp [pow_succ, mul_comm]
    · split_ifs <;> [omega; omega; omega; omega; omega; omega; (rw [pow_add, mul_comm]; rfl)]
  · have hfac0 : m.factorization 2 = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hmem2
    rw [← Finset.erase_eq_of_notMem hmem2, hodd, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]

/-- For $m > 0$, the number of automorphisms $l \in \mathrm{Aut}(\mathbb{Z}_m)$ satisfying
$l^2 = 1$ equals $\delta(m)$. -/
theorem card_sq_eq_one_mulAut_zmod {m : ℕ} (hm : 0 < m) :
    Nat.card {l : MulAut (Multiplicative (ZMod m)) // l ^ 2 = 1} = delta m :=
  (card_sq_eq_one_congr (mulAutZModEquivUnits m)).trans (card_sq_eq_one_units_zmod hm)

/-- For $m > 0$, the number of units of order $2$ in $(\mathbb{Z}_m)^\times$ is $\delta(m) - 1$. -/
theorem card_orderOf_eq_two_units_zmod {m : ℕ} (hm : 0 < m) :
    Nat.card {u : (ZMod m)ˣ // orderOf u = 2} = delta m - 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  have hsq := card_sq_eq_one_units_zmod hm; rw [card_sq_eq_one_eq_add_one] at hsq; omega

/-- For $m > 0$, the number of elements of order $2$ in $\mathrm{Aut}(\mathbb{Z}_m)$ equals
$\delta(m) - 1$. -/
theorem card_orderOf_eq_two_mulAut_zmod_eq_delta_sub_one {m : ℕ} (hm : 0 < m) :
    Nat.card {l : MulAut (Multiplicative (ZMod m)) // orderOf l = 2} = delta m - 1 := by
  rw [card_orderOf_eq_congr (mulAutZModEquivUnits m), card_orderOf_eq_two_units_zmod hm]

/-- For $m > 0$, the number of additive automorphisms of $\mathbb{Z}_m$ of additive order $2$ is
$\delta(m) - 1$. -/
theorem card_addOrderOf_eq_two_addAut_zmod {m : ℕ} (hm : 0 < m) :
    Nat.card {f : AddAut (ZMod m) // addOrderOf f = 2} = delta m - 1 := by
  rw [← card_orderOf_eq_two_mulAut_zmod_eq_delta_sub_one hm,
    card_orderOf_eq_congr (MulAutMultiplicative (ZMod m))]
  exact Nat.card_congr ⟨fun f ↦ ⟨.ofAdd f.1, (orderOf_ofAdd_eq_addOrderOf f.1).trans f.2⟩,
    fun x ↦ ⟨x.1.toAdd, by rw [← orderOf_ofAdd_eq_addOrderOf, ofAdd_toAdd]; exact x.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Formula for the number of elements of order $2$ in $\mathrm{Aut}(\mathbb{Z}_m)$ in terms of the
prime factorization $m = 2^{\beta_0} \prod_{i=1}^r p_i^{\beta_i}$. -/
theorem card_orderOf_eq_two_mulAut_zmod {r m β₀ : ℕ} {p β : Fin r → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_odd : ∀ i, Odd (p i)) (hp_inj : Function.Injective p)
    (hβ : ∀ i, 1 ≤ β i) (hm : m = 2 ^ β₀ * ∏ i, p i ^ β i) :
    Nat.card {l : MulAut (Multiplicative (ZMod m)) // orderOf l = 2} =
      if β₀ ≤ 1 then 2 ^ r - 1 else if β₀ = 2 then 2 ^ (r + 1) - 1 else 2 ^ (r + 2) - 1 := by
  have hm_pos : 0 < m := hm ▸ mul_pos (pow_pos (by decide) β₀)
    (Finset.prod_pos fun i _ ↦ pow_pos (hp_prime i).pos (β i))
  rw [card_orderOf_eq_two_mulAut_zmod_eq_delta_sub_one hm_pos,
    delta_eq_deltaPrimeDecomp hp_prime hp_odd hp_inj hβ hm, deltaPrimeDecomp_def]
  split_ifs <;> rfl

/-! ### Characterization and structure of exponent-$2$ automorphism groups
$\mathrm{Aut}(\mathbb{Z}_m)$ -/

private def unitsMulEquivOfCoprime {a b : ℕ} (hab : Nat.Coprime a b) :
    (ZMod (a * b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hab).toMulEquiv).trans MulEquiv.prodUnits

private def unitsZModThreeEquiv : (ZMod 3)ˣ ≃* Multiplicative (ZMod 2) :=
  ⟨⟨fun u ↦ if u = 1 then .ofAdd 0 else .ofAdd 1, fun x ↦ if x.toAdd = 0 then 1 else -1,
    by decide, by decide⟩, by decide⟩

private def unitsZModFourEquiv : (ZMod 4)ˣ ≃* Multiplicative (ZMod 2) :=
  ⟨⟨fun u ↦ if u = 1 then .ofAdd 0 else .ofAdd 1, fun x ↦ if x.toAdd = 0 then 1 else -1,
    by decide, by decide⟩, by decide⟩

/-- When $m = 2^t \cdot 3^s$ with $t \le 1$ and $s = 0$, the automorphism group
$\mathrm{Aut}(\mathbb{Z}_m)$ is trivial. -/
theorem subsingleton_mulAut_zmod_of_two_pow_three_pow_case1 {m t s : ℕ}
    (ht : t ≤ 1) (hs : s = 0) (hm : m = 2 ^ t * 3 ^ s) :
    Subsingleton (MulAut (Multiplicative (ZMod m))) := by
  subst hm hs; interval_cases t
  · exact (mulAutZModEquivUnits 1).toEquiv.subsingleton
  · exact subsingleton_mulAut_zmod_two_pow_one

/-- When $m = 2^t \cdot 3^s$ with either $(s = 0, t = 2)$ or $(s = 1, t \le 1)$, the automorphism
group $\mathrm{Aut}(\mathbb{Z}_m)$ is isomorphic to $\mathbb{Z}_2$. -/
theorem mulAut_zmod_equiv_zmod_two {m t s : ℕ}
    (h : s = 0 ∧ t = 2 ∨ s = 1 ∧ t ≤ 1) (hm : m = 2 ^ t * 3 ^ s) :
    Nonempty (MulAut (Multiplicative (ZMod m)) ≃* Multiplicative (ZMod 2)) := by
  subst hm; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, ht⟩
  · exact ⟨(mulAutZModEquivUnits 4).trans unitsZModFourEquiv⟩
  · interval_cases t
    · exact ⟨(mulAutZModEquivUnits 3).trans unitsZModThreeEquiv⟩
    · exact ⟨(mulAutZModEquivUnits 6).trans
        ⟨⟨fun u ↦ if u = 1 then .ofAdd 0 else .ofAdd 1, fun x ↦ if x.toAdd = 0 then 1 else -1,
          by decide, by decide⟩, by decide⟩⟩

/-- When $m = 2^t \cdot 3^s$ with either $(s = 0, t = 3)$ or $(s = 1, t = 2)$, the automorphism
group $\mathrm{Aut}(\mathbb{Z}_m)$ is isomorphic to $\mathbb{Z}_2 \times \mathbb{Z}_2$. -/
theorem mulAut_zmod_equiv_zmod_two_prod {m t s : ℕ}
    (h : s = 0 ∧ t = 3 ∨ s = 1 ∧ t = 2) (hm : m = 2 ^ t * 3 ^ s) :
    Nonempty (MulAut (Multiplicative (ZMod m)) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  subst hm; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa using mulAut_zmod_two_pow_equiv (β₀ := 3) (by decide)
  · exact ⟨(mulAutZModEquivUnits (4 * 3)).trans
      ((unitsMulEquivOfCoprime (a := 4) (b := 3) (by decide)).trans
        ((unitsZModFourEquiv.prodCongr unitsZModThreeEquiv).trans
          (multiplicativeProdMulEquiv (ZMod 2) (ZMod 2)).symm))⟩

/-- When $m = 2^t \cdot 3^s$ with $s = 1$ and $t = 3$, the automorphism group
$\mathrm{Aut}(\mathbb{Z}_m)$ is isomorphic to
$\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2$. -/
theorem mulAut_zmod_equiv_zmod_two_prod_three {m t s : ℕ}
    (hs : s = 1) (ht : t = 3) (hm : m = 2 ^ t * 3 ^ s) :
    Nonempty (MulAut (Multiplicative (ZMod m)) ≃*
      Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) := by
  subst hs ht hm
  obtain ⟨e8⟩ := mulAut_zmod_two_pow_equiv (β₀ := 3) (by decide)
  have hassoc : (ZMod 2 × ZMod 2) × ZMod 2 ≃+ ZMod 2 × ZMod 2 × ZMod 2 :=
    ⟨⟨fun x ↦ (x.1.1, x.1.2, x.2), fun y ↦ ((y.1, y.2.1), y.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩
  exact ⟨(mulAutZModEquivUnits (8 * 3)).trans
    ((unitsMulEquivOfCoprime (a := 8) (b := 3) (by decide)).trans
      (((((mulAutZModEquivUnits 8).symm.trans e8).prodCongr unitsZModThreeEquiv).trans
        (multiplicativeProdMulEquiv (ZMod 2 × ZMod 2) (ZMod 2)).symm).trans
          hassoc.toMultiplicative))⟩

/-- For $m > 0$, every automorphism $l \in \mathrm{Aut}(\mathbb{Z}_m)$ satisfies $l^2 = 1$ if and
only if $m = 2^t \cdot 3^s$ for some $0 \le t \le 3$ and $0 \le s \le 1$. -/
theorem forall_sq_eq_one_mulAut_zmod_iff {m : ℕ} (hm : 0 < m) :
    (∀ l : MulAut (Multiplicative (ZMod m)), l ^ 2 = 1) ↔
      ∃ t ≤ 3, ∃ s ≤ 1, m = 2 ^ t * 3 ^ s := by
  refine ⟨fun hall ↦ ?_, fun ⟨t, ht, s, hs, hmeq⟩ l ↦ ?_⟩
  · have hcard_eq : ∀ p : m.primeFactors, Nat.totient (p.1 ^ m.factorization p.1) =
        Nat.card {u : (ZMod (p.1 ^ m.factorization p.1))ˣ // u ^ 2 = 1} := fun p ↦ by
      classical
      have : NeZero (p.1 ^ m.factorization p.1) :=
        ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
      rw [← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr ⟨fun u ↦ ⟨u, ?_⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let f : ∀ q : m.primeFactors, (ZMod (q.1 ^ m.factorization q.1))ˣ :=
        fun q ↦ if h : q = p then h ▸ u else 1
      have hv := congrArg (mulAutZModEquivUnits m)
        (hall ((mulAutZModEquivUnits m).symm ((ZMod.unitsEquivPi hm.ne').symm f)))
      simpa [f] using congrFun (congrArg (ZMod.unitsEquivPi hm.ne') hv) p
    have ht : m.factorization 2 ≤ 3 := by
      by_cases h2 : 2 ∈ m.primeFactors
      · have hb : 1 ≤ m.factorization 2 :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ h2))
        have hc := hcard_eq ⟨2, h2⟩
        rw [card_sq_eq_one_units_two_pow hb, Nat.totient_prime_pow Nat.prime_two hb] at hc
        by_contra hgt; split_ifs at hc <;> [omega; omega; skip]
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m.factorization 2 - 1)
        omega
      · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at h2; omega
    have hodd3 : ∀ p ∈ m.primeFactors, p ≠ 2 → p = 3 ∧ m.factorization p = 1 := fun p hp hp2 ↦ by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hb := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
      have hc := hcard_eq ⟨p, hp⟩
      rw [card_sq_eq_one_units_odd_prime_pow hpp hp2 hb, Nat.totient_prime_pow hpp hb] at hc
      have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      have hb1 : m.factorization p = 1 := by
        by_contra hne1
        have hpow : 3 ≤ p ^ (m.factorization p - 1) := le_trans (by simpa using hp3)
          (Nat.pow_le_pow_right hpp.pos (by omega : 1 ≤ m.factorization p - 1))
        have := Nat.mul_le_mul hpow (by omega : 2 ≤ p - 1); omega
      rw [hb1] at hc; simp only [Nat.sub_self, pow_zero, one_mul] at hc; exact ⟨by omega, hb1⟩
    have hs : m.factorization 3 ≤ 1 := by
      by_cases h3 : 3 ∈ m.primeFactors
      · exact (hodd3 3 h3 (by decide)).2.le
      · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at h3; omega
    refine ⟨m.factorization 2, ht, m.factorization 3, hs, ?_⟩
    have hsub : m.factorization.support ⊆ ({2, 3} : Finset ℕ) := fun p hp ↦ by
      rw [Nat.support_factorization] at hp
      by_cases hp2 : p = 2 <;> [simp [hp2]; simp [(hodd3 p hp hp2).1]]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
    rw [Finsupp.prod, Finset.prod_subset hsub (fun p _ hp_not ↦ by
      rw [Finsupp.mem_support_iff, not_not] at hp_not; rw [hp_not, pow_zero]),
      Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
  · subst hmeq; apply (mulAutZModEquivUnits _).injective; rw [map_pow, map_one]
    revert l; interval_cases t <;> interval_cases s <;> intro l <;>
      exact (by generalize mulAutZModEquivUnits _ l = u; revert u; decide)

/-! ### Cyclic subgroups of order $m$ in $\mathbb{Z}_m \times \mathbb{Z}_m$ -/

private theorem sum_range_totient_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range n, Nat.totient (p ^ k) = p ^ (n - 1)
  | 0, hn => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    rw [Finset.sum_range_succ, sum_range_totient_prime_pow hp (k + 1) (by omega),
      Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel]
    calc p ^ k + p ^ k * (p - 1) = p ^ k * (1 + (p - 1)) := by ring
      _ = p ^ (k + 1) := by rw [Nat.add_sub_of_le hp.pos, pow_succ]

/-- For any prime $p$ and exponent $b \ge 1$, the Euler-totient sum counting generators of cyclic
subgroups of order $p^b$ inside $\mathbb{Z}_{p^b} \times \mathbb{Z}_{p^b}$ simplifies to
$p^b + p^{b - 1}$. -/
theorem totient_formula_prime_pow_cyclic_subgroups {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) :
    (Nat.totient (p ^ b) ^ 2 +
        2 * ∑ j ∈ Finset.Icc 1 b, Nat.totient (p ^ b) * Nat.totient (p ^ (b - j))) /
      Nat.totient (p ^ b) = p ^ b + p ^ (b - 1) := by
  rw [← Finset.mul_sum, show Nat.totient (p ^ b) ^ 2 +
      2 * (Nat.totient (p ^ b) * ∑ j ∈ Finset.Icc 1 b, Nat.totient (p ^ (b - j))) =
    Nat.totient (p ^ b) *
      (Nat.totient (p ^ b) + 2 * ∑ j ∈ Finset.Icc 1 b, Nat.totient (p ^ (b - j))) by ring,
    Nat.mul_div_right _ (Nat.totient_pos.mpr (pow_pos hp.pos b)),
    show (∑ j ∈ Finset.Icc 1 b, Nat.totient (p ^ (b - j))) =
      ∑ k ∈ Finset.range b, Nat.totient (p ^ k) from Finset.sum_bij (fun j _ ↦ b - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
      (fun k hk ↦ ⟨b - k, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega),
        by have := Finset.mem_range.mp hk; omega⟩) (fun _ _ ↦ rfl),
    sum_range_totient_prime_pow hp b hb, Nat.totient_prime_pow hp (by omega)]
  calc p ^ (b - 1) * (p - 1) + 2 * p ^ (b - 1) = p ^ (b - 1) * ((p - 1) + 1 + 1) := by ring
    _ = p ^ (b - 1) * p + p ^ (b - 1) := by rw [Nat.sub_add_cancel hp.pos]; ring
    _ = p ^ b + p ^ (b - 1) := by rw [← pow_succ, Nat.sub_add_cancel hb]

private theorem zmod_nsmul_self (n : ℕ) (x : ZMod n) : n • x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem zmod_prod_nsmul_self (n : ℕ) (z : ZMod n × ZMod n) : n • z = 0 :=
  Prod.ext (zmod_nsmul_self n z.1) (zmod_nsmul_self n z.2)

private theorem addOrderOf_eq_prime_pow_iff {A : Type*} [AddGroup A] {p b : ℕ} (hp : p.Prime)
    (hb : 1 ≤ b) {a : A} (ha : (p ^ b) • a = 0) :
    addOrderOf a = p ^ b ↔ ¬ (p ^ (b - 1)) • a = 0 :=
  ⟨fun h h0 ↦ by
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (h ▸ addOrderOf_dvd_of_nsmul_eq_zero h0)
    omega,
   fun hne ↦ by
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_of_nsmul_eq_zero ha)
    rcases eq_or_lt_of_le hk_le with rfl | hlt; · exact hk_eq
    exact (hne (addOrderOf_dvd_iff_nsmul_eq_zero.mp (hk_eq ▸ Nat.pow_dvd_pow p (by omega)))).elim⟩

private theorem card_addOrderOf_eq_prime_pow_zmod_prod {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) :
    Nat.card {z : ZMod (p ^ b) × ZMod (p ^ b) // addOrderOf z = p ^ b} =
      Nat.totient (p ^ b) * (p ^ b + p ^ (b - 1)) := by
  classical
  have : NeZero (p ^ b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpb : p ^ b = p ^ (b - 1) * (p - 1) + p ^ (b - 1) := by
    calc p ^ b = p ^ (b - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hb]
      _ = p ^ (b - 1) * (p - 1 + 1) := by rw [Nat.sub_add_cancel hp.pos]
      _ = p ^ (b - 1) * (p - 1) + p ^ (b - 1) := by ring
  have h1 : Nat.card {x : ZMod (p ^ b) // (p ^ (b - 1)) • x = 0} = p ^ (b - 1) := by
    let eGen : {x : ZMod (p ^ b) // addOrderOf x = p ^ b} ≃
        {g : Multiplicative (ZMod (p ^ b)) // orderOf g = p ^ b} :=
      ⟨fun x ↦ ⟨.ofAdd x.1, (orderOf_ofAdd_eq_addOrderOf x.1).trans x.2⟩,
        fun g ↦ ⟨g.1.toAdd, (orderOf_ofAdd_eq_addOrderOf _).symm.trans g.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ (not_iff_comm.mp
        (addOrderOf_eq_prime_pow_iff hp hb (zmod_nsmul_self _ x)).symm).symm),
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x ↦ addOrderOf x = p ^ b),
      ZMod.card, Fintype.card_congr eGen, Fintype.card_subtype,
      IsCyclic.card_orderOf_eq_totient (by rw [Fintype.card_multiplicative, ZMod.card]),
      Nat.totient_prime_pow hp (by omega), hpb, Nat.add_sub_cancel_left]
  let P : ZMod (p ^ b) × ZMod (p ^ b) → Prop := fun z ↦ (p ^ (b - 1)) • z = 0
  have hzero : Fintype.card {z : ZMod (p ^ b) × ZMod (p ^ b) // P z} = (p ^ (b - 1)) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, sq, ← h1, ← Nat.card_prod]
    exact Nat.card_congr ⟨fun z ↦ (⟨z.1.1, congrArg Prod.fst z.2⟩, ⟨z.1.2, congrArg Prod.snd z.2⟩),
      fun y ↦ ⟨(y.1.1, y.2.1), Prod.ext y.1.2 y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun z ↦
      addOrderOf_eq_prime_pow_iff hp hb (zmod_prod_nsmul_self _ z)),
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl P, Fintype.card_prod, ZMod.card, ← sq,
    hzero, Nat.sq_sub_sq, Nat.totient_prime_pow hp (by omega), mul_comm (p ^ b + p ^ (b - 1))]
  congr 1; rw [hpb, Nat.add_sub_cancel]

private theorem addOrderOf_pi_eq_iff {m : ℕ} (hm : 0 < m)
    (w : ∀ p : m.primeFactors, ZMod (p.1 ^ m.factorization p.1) ×
      ZMod (p.1 ^ m.factorization p.1)) :
    addOrderOf w = m ↔ ∀ p : m.primeFactors, addOrderOf (w p) = p.1 ^ m.factorization p.1 := by
  refine ⟨fun hw p₀ ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hne
    have hp₀ := Nat.prime_of_mem_primeFactors p₀.2
    have hb₀ : 1 ≤ m.factorization p₀.1 := Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact p₀.2))
    obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp₀).mp
      (addOrderOf_dvd_of_nsmul_eq_zero (zmod_prod_nsmul_self _ (w p₀)))
    have hk_lt : k ≤ m.factorization p₀.1 - 1 := by
      have : k ≠ m.factorization p₀.1 := fun h ↦ hne (hk_eq.trans (congrArg _ h)); omega
    have hp₀_dvd := Nat.dvd_of_mem_primeFactors p₀.2
    have hm'_nsmul : (m / p₀.1) • w = 0 := by
      ext p : 1; apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
      by_cases hpp₀ : p = p₀
      · subst hpp₀; rw [hk_eq]
        refine dvd_trans (Nat.pow_dvd_pow p.1 hk_lt) ((Nat.dvd_div_iff_mul_dvd hp₀_dvd).mpr ?_)
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hb₀]; exact Nat.ordProj_dvd m p.1
      · refine dvd_trans (addOrderOf_dvd_of_nsmul_eq_zero (zmod_prod_nsmul_self _ (w p)))
          ((((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2) hp₀).mpr
            fun h ↦ hpp₀ (Subtype.ext h)).pow_left _).dvd_of_dvd_mul_right ?_)
        rw [Nat.div_mul_cancel hp₀_dvd]; exact Nat.ordProj_dvd m p.1
    have hdvd_div := addOrderOf_dvd_of_nsmul_eq_zero hm'_nsmul; rw [hw] at hdvd_div
    exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hm hp₀_dvd) hp₀.pos)
      (Nat.div_lt_self hm hp₀.one_lt) hdvd_div
  · have hdvd_m : addOrderOf w ∣ m := addOrderOf_dvd_of_nsmul_eq_zero <| by
      ext p : 1; apply addOrderOf_dvd_iff_nsmul_eq_zero.mp; rw [hall p]; exact Nat.ordProj_dvd m p.1
    have hpos := Nat.pos_of_dvd_of_pos hdvd_m hm
    refine Nat.dvd_antisymm hdvd_m ((Nat.factorization_le_iff_dvd hm.ne' hpos.ne').mp fun p ↦ ?_)
    by_cases hp : p ∈ m.primeFactors
    · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hpos.ne').mp
        (hall ⟨p, hp⟩ ▸ addOrderOf_dvd_of_nsmul_eq_zero
          (congrFun (addOrderOf_nsmul_eq_zero w) ⟨p, hp⟩))
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp; simp [hp]

private theorem card_orderOf_eq_zmod_prod {m : ℕ} (hm : 0 < m) :
    Nat.card {x : Multiplicative (ZMod m × ZMod m) // orderOf x = m} =
      Nat.totient m * rho m := by
  let e1 := (ZMod.equivPi m hm.ne').toAddEquiv
  let eProd : ZMod m × ZMod m ≃+ ∀ p : m.primeFactors,
      ZMod (p.1 ^ m.factorization p.1) × ZMod (p.1 ^ m.factorization p.1) :=
    ⟨⟨fun z p ↦ (e1 z.1 p, e1 z.2 p), fun w ↦ (e1.symm fun p ↦ (w p).1, e1.symm fun p ↦ (w p).2),
      fun z ↦ Prod.ext (e1.symm_apply_apply z.1) (e1.symm_apply_apply z.2),
      fun w ↦ funext fun p ↦ Prod.ext (congrFun (e1.apply_symm_apply _) p)
        (congrFun (e1.apply_symm_apply _) p)⟩,
      fun z₁ z₂ ↦ funext fun p ↦ Prod.ext (congrFun (map_add e1 z₁.1 z₂.1) p)
        (congrFun (map_add e1 z₁.2 z₂.2) p)⟩
  let eA : {x : Multiplicative (ZMod m × ZMod m) // orderOf x = m} ≃
      {w : ∀ p : m.primeFactors, ZMod (p.1 ^ m.factorization p.1) ×
        ZMod (p.1 ^ m.factorization p.1) // addOrderOf w = m} :=
    ⟨fun x ↦ ⟨eProd (Multiplicative.toAdd x.1), by
        rw [AddEquiv.addOrderOf_eq, ← orderOf_ofAdd_eq_addOrderOf, ofAdd_toAdd]; exact x.2⟩,
      fun w ↦ ⟨Multiplicative.ofAdd (eProd.symm w.1), by
        rw [orderOf_ofAdd_eq_addOrderOf, AddEquiv.addOrderOf_eq]; exact w.2⟩,
      fun _ ↦ Subtype.ext (by simp), fun w ↦ Subtype.ext (eProd.apply_symm_apply w.1)⟩
  let eB : {w : ∀ p : m.primeFactors, ZMod (p.1 ^ m.factorization p.1) ×
        ZMod (p.1 ^ m.factorization p.1) // addOrderOf w = m} ≃
      ∀ p : m.primeFactors, {z : ZMod (p.1 ^ m.factorization p.1) ×
        ZMod (p.1 ^ m.factorization p.1) // addOrderOf z = p.1 ^ m.factorization p.1} :=
    ⟨fun w p ↦ ⟨w.1 p, (addOrderOf_pi_eq_iff hm w.1).mp w.2 p⟩,
      fun f ↦ ⟨fun p ↦ (f p).1, (addOrderOf_pi_eq_iff hm _).mpr fun p ↦ (f p).2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hp_pos : ∀ p ∈ m.primeFactors, 1 ≤ m.factorization p := fun p hp ↦
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
  rw [Nat.card_congr (eA.trans eB), Nat.card_pi, Finset.prod_coe_sort m.primeFactors
      (fun q ↦ Nat.card {z : ZMod (q ^ m.factorization q) × ZMod (q ^ m.factorization q) //
        addOrderOf z = q ^ m.factorization q}),
    Finset.prod_congr rfl fun p hp ↦ card_addOrderOf_eq_prime_pow_zmod_prod
      (Nat.prime_of_mem_primeFactors hp) (hp_pos p hp),
    Finset.prod_mul_distrib, ← rho_def]
  congr 1; rw [Nat.totient_eq_prod_factorization hm.ne', Finsupp.prod, Nat.support_factorization]
  exact Finset.prod_congr rfl fun p hp ↦
    Nat.totient_prime_pow (Nat.prime_of_mem_primeFactors hp) (hp_pos p hp)

/-- For $m > 0$, the number of cyclic subgroups of order $m$ inside
$\mathrm{Multiplicative}(\mathbb{Z}_m \times \mathbb{Z}_m)$ equals $\rho(m)$. -/
theorem card_cyclic_subgroups_zmod_prod {m : ℕ} (hm : 0 < m) :
    Nat.card {K : Subgroup (Multiplicative (ZMod m × ZMod m)) //
        IsCyclic K ∧ Nat.card K = m} = rho m := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let SubT := {K : Subgroup (Multiplicative (ZMod m × ZMod m)) // IsCyclic K ∧ Nat.card K = m}
  cases nonempty_fintype SubT
  let genMap : {x : Multiplicative (ZMod m × ZMod m) // orderOf x = m} → SubT :=
    fun x ↦ ⟨Subgroup.zpowers x.1, inferInstance, (Nat.card_zpowers x.1).trans x.2⟩
  have hfiber : ∀ K : SubT, Nat.card {x // genMap x = K} = Nat.totient m := fun K ↦ by
    have : IsCyclic K.1 := K.2.1
    let eK : {x // genMap x = K} ≃ {y : K.1 // orderOf y = m} :=
      ⟨fun x ↦ ⟨⟨x.1.1, congrArg Subtype.val x.2 ▸ Subgroup.mem_zpowers x.1.1⟩,
          (Subgroup.orderOf_mk x.1.1 _).trans x.1.2⟩,
        fun y ↦ ⟨⟨y.1.1, (Subgroup.orderOf_mk y.1.1 y.1.2).symm.trans y.2⟩, Subtype.ext <|
          Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr y.1.2)
            (by rw [Nat.card_zpowers, ← Subgroup.orderOf_mk y.1.1 y.1.2, y.2, K.2.2])⟩,
        fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
    rw [Nat.card_congr eK, Nat.card_eq_fintype_card, Fintype.card_subtype,
      IsCyclic.card_orderOf_eq_totient (by rw [← Nat.card_eq_fintype_card, K.2.2])]
  have htotal : Nat.card {x : Multiplicative (ZMod m × ZMod m) // orderOf x = m} =
      ∑ K : SubT, Nat.card {x // genMap x = K} :=
    (Nat.card_congr (Equiv.sigmaFiberEquiv genMap)).symm.trans Nat.card_sigma
  simp only [hfiber, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card, card_orderOf_eq_zmod_prod hm] at htotal
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hm) (htotal.trans (mul_comm _ _)).symm

end Papers.arxiv_2409_07244
