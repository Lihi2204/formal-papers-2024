module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Robert Christian Subroto, "Wedderburn decomposition of commutative semisimple group algebras using
the Combinatorial Nullstellensatz", arXiv:2406.11436 (v1), https://arxiv.org/abs/2406.11436.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11436/README.md. -/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2406_11436.ModularStrata

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Modular Group Action Orbits on Products of $\mathbb{Z} / m_i \mathbb{Z}$

This module formalizes the local and global orbit structure of the cyclic modular group action of
$\langle \vec{q} \rangle$ on $\prod_{i=1}^n \mathbb{Z}/m_i\mathbb{Z}$ and its
greatest-common-divisor strata $\mathbb{Z}_m(d)$, corresponding to Subsections 4.4 and 4.5
(Lemma 4.8, Lemma 4.9, Proposition 4.10, Theorem 4.11, Remark 4.12, and the numerical verification
for $m = (5, 5)$, $q = 2$) of Robert Christian Subroto, *Wedderburn decomposition of commutative
semisimple group algebras using the Combinatorial Nullstellensatz* (`arXiv:2406.11436v1`).

Building on `Papers.arxiv_2406_11436.ModularStrata`:
- Every $\langle \vec{q} \rangle$-orbit starting in $\mathbb{Z}_m(d)$ remains in $\mathbb{Z}_m(d)$
  (`orbit_subset_gcdStratum`), yielding the restricted action `instMulActionQSubgroupGcdStratum`.
- On $\mathbb{Z}_m(d)$, `unitsDivEquivGcdStratum` intertwines the quotient cosets of
  $\langle \vec{q}_d \rangle \le \prod_i (\mathbb{Z}/(m_i/d_i)\mathbb{Z})^\times$ with the
  modular orbits (`quotientQDivSubgroupEquivOrbits`), so every orbit in $\mathbb{Z}_m(d)$ has size
  `orbitLength m d q` $= \mathrm{lcm}_i\, \mathrm{ord}_{m_i/d_i}(q)$ and the stratum contains
  $\bigl(\prod_i \varphi(m_i/d_i)\bigr) / \mathrm{lcm}_i\, \mathrm{ord}_{m_i/d_i}(q)$ orbits.
- Summing across $d \in \mathrm{Div}_m$ decomposes the global orbit space
  (`sigmaOrbitsGcdStratumEquivOrbits`), proves the total orbit count formulas
  (`natCard_orbits_eq_sum_div`, `natCard_orbits_eq_sum_totient_div`), and yields Gauss's totient
  divisor-sum identity for $n = 1$ (`sum_totient_divisors_via_orbits`).

## Main declarations

- `Papers.arxiv_2406_11436.orbit_subset_gcdStratum`,
  `Papers.arxiv_2406_11436.instMulActionQSubgroupGcdStratum`: stratum invariance under
  $\langle \vec{q} \rangle$ and the restricted action on $\mathbb{Z}_m(d)$.
- `Papers.arxiv_2406_11436.qDivUnitTuple`, `Papers.arxiv_2406_11436.qDivSubgroup`,
  `Papers.arxiv_2406_11436.image_unitsDivEquivGcdStratum_coset_eq_orbit`,
  `Papers.arxiv_2406_11436.quotientQDivSubgroupEquivOrbits`: coset-to-orbit correspondence under
  $\omega$ and induced bijection on orbit quotients.
- `Papers.arxiv_2406_11436.orbitLength`, `Papers.arxiv_2406_11436.orbitLength_pos`,
  `Papers.arxiv_2406_11436.orbitLength_dvd_prod_totient`,
  `Papers.arxiv_2406_11436.natCard_orbit_in_gcdStratum`,
  `Papers.arxiv_2406_11436.natCard_orbit_gcdStratum`,
  `Papers.arxiv_2406_11436.natCard_orbits_gcdStratum`: uniform local orbit length and local
  orbit count on $\mathbb{Z}_m(d)$.
- `Papers.arxiv_2406_11436.existsUnique_divisorTuple_orbit_subset`,
  `Papers.arxiv_2406_11436.sigmaOrbitsGcdStratumEquivOrbits`,
  `Papers.arxiv_2406_11436.natCard_orbits_eq_sum_div`,
  `Papers.arxiv_2406_11436.lcm_orderOf_dvd_prod_totient_of_mem_divisorTuples`,
  `Papers.arxiv_2406_11436.natCard_orbits_eq_sum_totient_div`: global orbit partition and total
  orbit count formulas.
- `Papers.arxiv_2406_11436.local_orbit_count_unedited_counterexample`,
  `Papers.arxiv_2406_11436.total_orbit_count_unedited_counterexample`: checks on $m = (5, 5)$,
  $q = 2$ witnessing the divisor-quotient indexing in the orbit-count numerators.
- `Papers.arxiv_2406_11436.sum_totient_divisors_via_orbits`: Gauss's totient divisor-sum
  identity $m = \sum_{d \mid m} \varphi(d)$ via univariate modular orbits.

## Source correspondence

- `CiA_paper4_v1.tex` (`arXiv:2406.11436v1`, lines 964–1128):
  - Lemma 4.8 (`\label{LEMMA:orbit_contained}`, lines 964–972): `orbit_subset_gcdStratum`,
    `instMulActionQSubgroupGcdStratum`.
  - Lemma 4.9 (`\label{LEMMA:congruence_relation_preservation}`, lines 983–1000): `qDivUnitTuple`,
    `qDivSubgroup`, `image_unitsDivEquivGcdStratum_coset_eq_orbit`,
    `quotientQDivSubgroupEquivOrbits`.
  - Proposition 4.10 (`\label{PROP:local_orbit_structure}`, lines 1004–1025): `orbitLength`,
    `orbitLength_pos`, `orbitLength_dvd_prod_totient`, `natCard_orbit_in_gcdStratum`,
    `natCard_orbit_gcdStratum`, `natCard_orbits_gcdStratum`,
    `local_orbit_count_unedited_counterexample`.
  - Theorem 4.11 (`\label{THM:orbit_structure}`, lines 1031–1056) and Subsection 4.5 (lines
    1094–1128): `existsUnique_divisorTuple_orbit_subset`, `sigmaOrbitsGcdStratumEquivOrbits`,
    `natCard_orbits_eq_sum_div`, `lcm_orderOf_dvd_prod_totient_of_mem_divisorTuples`,
    `natCard_orbits_eq_sum_totient_div`, `total_orbit_count_unedited_counterexample`.
  - Remark 4.12 (lines 1059–1068): `sum_totient_divisors_via_orbits`.

## Formalization Notes

In `arXiv:2406.11436v1`, Section 4.4 displays two divisor-quotient indexing discrepancies in the
totient numerators of the orbit-counting formulas (while Remark 4.4(2) and the worked table for
$m = (5, 5)$, $q = 2$ in Subsection 4.5 evaluate the intended counts):
1. In Proposition 4.10 (`\label{PROP:local_orbit_structure}`, lines 1008–1010 and 1019) and
   Theorem 4.11(2) (`\label{THM:orbit_structure}`, lines 1039–1041), the numerator of the orbit
   count on $\mathbb{Z}_m(d)$ is written as $\prod_{i=1}^n \varphi(m_i)$ rather than
   $\# \mathbb{Z}_{m/d}^\times = \prod_{i=1}^n \varphi(m_i / d_i)$. For $m = (5, 5)$, $q = 2$, and
   $d = (5, 5)$, $\mathbb{Z}_{(5,5)}(5,5) = \{0\}$ has $1$ orbit, whereas
   $\prod_i \varphi(5) / \mathrm{lcm}_i\, \mathrm{ord}_1(2) = 16 / 1 = 16$
   (`local_orbit_count_unedited_counterexample`; repaired in `natCard_orbits_gcdStratum`).
2. In Theorem 4.11(3) (`\label{THM:orbit_structure}`, lines 1043–1045), the total orbit count pairs
   numerator $\prod_{i=1}^n \varphi(d_i)$ with denominator
   $\mathrm{lcm}_{1 \le i \le n} \mathrm{ord}_{m_i/d_i}(q)$ in the same summand. For $m = (5, 5)$
   and $q = 2$, there are $7$ orbits in total (Subsection 4.5, line 1122), whereas
   $\sum_{d \in \mathrm{Div}_{(5,5)}} (\prod_i \varphi(d_i)) /
   \mathrm{lcm}_i\, \mathrm{ord}_{5/d_i}(2) = 73/4$ in $\mathbb{Q}$ and $18$ in $\mathbb{N}$
   (`total_orbit_count_unedited_counterexample`; repaired in `natCard_orbits_eq_sum_div` and
   `natCard_orbits_eq_sum_totient_div`).
-/

@[expose] public section

namespace Papers.arxiv_2406_11436

/-! ### Subsection 4.4: Orbit structure on strata and across $\prod_i \mathbb{Z}/m_i\mathbb{Z}$ -/

private theorem div_pos_of_mem_divisors {a b : ℕ} (h : a ∈ b.divisors) : 0 < b / a := by
  obtain ⟨hdvd, hb⟩ := Nat.mem_divisors.mp h
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hdvd) (Nat.pos_of_mem_divisors h)

private theorem gcd_val_mul_dvd {m : ℕ} (a b : ZMod m) :
    Nat.gcd a.val m ∣ Nat.gcd (a * b).val m := by
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
  rw [ZMod.val_mul]
  exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)

private theorem gcd_val_mul_unit {m : ℕ} (x : ZMod m) (u : (ZMod m)ˣ) :
    Nat.gcd (x * (u : ZMod m)).val m = Nat.gcd x.val m := by
  apply Nat.dvd_antisymm
  · have hinv : x * (u : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = x := by
      rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    have hd := gcd_val_mul_dvd (x * (u : ZMod m)) ((u⁻¹ : (ZMod m)ˣ) : ZMod m)
    rwa [hinv] at hd
  · exact gcd_val_mul_dvd x (u : ZMod m)

/-- Every $\langle \vec{q} \rangle$-orbit starting in the stratum $\mathbb{Z}_m(d)$ remains
contained in $\mathbb{Z}_m(d)$. -/
theorem orbit_subset_gcdStratum {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    {hq : ∀ i : Fin n, (m i).Coprime q} {x : ∀ i : Fin n, ZMod (m i)} (hx : x ∈ gcdStratum m d) :
    MulAction.orbit (qSubgroup m q hq) x ⊆ gcdStratum m d := by
  rintro _ ⟨u, rfl⟩
  rw [mem_gcdStratum_iff] at hx ⊢
  intro i
  change Nat.gcd ((u • x) i).val (m i) = d i
  rw [qSubgroup_smul_apply]
  let ui : (ZMod (m i))ˣ := MulEquiv.piUnits (u : (∀ j : Fin n, ZMod (m j))ˣ) i
  change Nat.gcd (x i * (ui : ZMod (m i))).val (m i) = d i
  rw [gcd_val_mul_unit, hx i]

/-- Restricted modular group action of $\langle \vec{q} \rangle$ on each greatest-common-divisor
stratum $\mathbb{Z}_m(d)$. -/
instance instMulActionQSubgroupGcdStratum {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    {hq : ∀ i : Fin n, (m i).Coprime q} :
    MulAction (qSubgroup m q hq) (gcdStratum m d) where
  smul u x := ⟨u • x.1, orbit_subset_gcdStratum x.2 ⟨u, rfl⟩⟩
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul u v x := Subtype.ext (mul_smul u v x.1)

@[simp, norm_cast]
theorem coe_smul_gcdStratum {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    {hq : ∀ i : Fin n, (m i).Coprime q} (u : qSubgroup m q hq) (x : gcdStratum m d) :
    ((u • x : gcdStratum m d) : ∀ i : Fin n, ZMod (m i)) = u • (x : ∀ i : Fin n, ZMod (m i)) :=
  rfl

@[simp]
theorem image_coe_orbit_gcdStratum {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    {hq : ∀ i : Fin n, (m i).Coprime q} (x : gcdStratum m d) :
    Subtype.val '' MulAction.orbit (qSubgroup m q hq) x =
      MulAction.orbit (qSubgroup m q hq) (x : ∀ i : Fin n, ZMod (m i)) := by
  ext y
  simp only [Set.mem_image, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨z, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u • x, ⟨u, rfl⟩, rfl⟩

/-- For $d \in \mathrm{Div}_m$ and $q$ coprime to each $m_i$, the reduced unit tuple
$\vec{q}_d = (q \bmod (m_i / d_i))_{i=1}^n \in
\prod_{i=1}^n (\mathbb{Z}/(m_i/d_i)\mathbb{Z})^\times$. -/
def qDivUnitTuple {n : ℕ} (m d : Fin n → ℕ) (q : ℕ) (hd : d ∈ divisorTuples m)
    (hq : ∀ i : Fin n, (m i).Coprime q) :
    ∀ i : Fin n, (ZMod (m i / d i))ˣ :=
  fun i ↦ ZMod.unitOfCoprime q
    ((hq i).of_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors
      ((mem_divisorTuples_iff.mp hd) i)))).symm

theorem qDivUnitTuple_def {n : ℕ} (m d : Fin n → ℕ) (q : ℕ) (hd : d ∈ divisorTuples m)
    (hq : ∀ i : Fin n, (m i).Coprime q) :
    qDivUnitTuple m d q hd hq = fun i ↦ ZMod.unitOfCoprime q
      ((hq i).of_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors
        ((mem_divisorTuples_iff.mp hd) i)))).symm :=
  rfl

@[simp, grind =]
theorem coe_qDivUnitTuple_apply {n : ℕ} (m d : Fin n → ℕ) (q : ℕ) (hd : d ∈ divisorTuples m)
    (hq : ∀ i : Fin n, (m i).Coprime q) (i : Fin n) :
    ((qDivUnitTuple m d q hd hq i : (ZMod (m i / d i))ˣ) : ZMod (m i / d i)) =
      (q : ZMod (m i / d i)) :=
  rfl

/-- Cyclic subgroup $\langle \vec{q}_d \rangle \le \prod_{i=1}^n
(\mathbb{Z}/(m_i/d_i)\mathbb{Z})^\times$ generated by
`Papers.arxiv_2406_11436.qDivUnitTuple m d q hd hq`. -/
def qDivSubgroup {n : ℕ} (m d : Fin n → ℕ) (q : ℕ) (hd : d ∈ divisorTuples m)
    (hq : ∀ i : Fin n, (m i).Coprime q) :
    Subgroup (∀ i : Fin n, (ZMod (m i / d i))ˣ) :=
  Subgroup.zpowers (qDivUnitTuple m d q hd hq)

theorem qDivSubgroup_def {n : ℕ} (m d : Fin n → ℕ) (q : ℕ) (hd : d ∈ divisorTuples m)
    (hq : ∀ i : Fin n, (m i).Coprime q) :
    qDivSubgroup m d q hd hq = Subgroup.zpowers (qDivUnitTuple m d q hd hq) :=
  rfl

@[simp, grind =]
theorem mem_qDivSubgroup_iff {n : ℕ} {m d : Fin n → ℕ} {q : ℕ} {hd : d ∈ divisorTuples m}
    {hq : ∀ i : Fin n, (m i).Coprime q} {u : ∀ i : Fin n, (ZMod (m i / d i))ˣ} :
    u ∈ qDivSubgroup m d q hd hq ↔ ∃ t : ℤ, qDivUnitTuple m d q hd hq ^ t = u :=
  Subgroup.mem_zpowers_iff

private theorem unitsDivEquivGcdStratum_mul_qDivUnitTuple_zpow {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hd : d ∈ divisorTuples m) (hq : ∀ i : Fin n, (m i).Coprime q)
    (c : ∀ i : Fin n, (ZMod (m i / d i))ˣ) (t : ℤ) :
    unitsDivEquivGcdStratum hm hd (c * qDivUnitTuple m d q hd hq ^ t) =
      (qSubgroupGen m q hq ^ t) • unitsDivEquivGcdStratum hm hd c := by
  ext i
  rw [coe_smul_gcdStratum, qSubgroupGen_zpow_smul_apply]
  have hd_i := (mem_divisorTuples_iff.mp hd) i
  have : NeZero (m i / d i) := ⟨(div_pos_of_mem_divisors hd_i).ne'⟩
  have hdvd : m i / d i ∣ m i := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd_i)
  let u_m : (ZMod (m i))ˣ := ZMod.unitOfCoprime q (hq i).symm
  let u_div : (ZMod (m i / d i))ˣ := qDivUnitTuple m d q hd hq i
  have hmap_t : ZMod.unitsMap hdvd (u_m ^ t) = u_div ^ t := by
    rw [map_zpow]
    congr 1
    apply Units.ext
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hdvd, coe_qDivUnitTuple_apply]
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective ((u_m ^ t : (ZMod (m i))ˣ) : ZMod (m i))
  have hk_div :
      (k : ZMod (m i / d i)) = ((u_div ^ t : (ZMod (m i / d i))ˣ) : ZMod (m i / d i)) := by
    rw [← hmap_t, ZMod.unitsMap_val, ← hk, ZMod.cast_intCast hdvd]
  have hrep : (((c i : ZMod (m i / d i)).val * k : ℤ) : ZMod (m i / d i)) =
      ((c * qDivUnitTuple m d q hd hq ^ t) i : ZMod (m i / d i)) := by
    push_cast
    rw [ZMod.natCast_zmod_val, hk_div]
    rfl
  rw [unitsDivEquivGcdStratum_apply_intCast hm hd _ i ((c i : ZMod (m i / d i)).val * k) hrep,
    unitsDivEquivGcdStratum_apply]
  push_cast
  rw [hk, mul_assoc]

/-- Under the bijection $\omega = \text{`Papers.arxiv_2406_11436.unitsDivEquivGcdStratum`}$,
the image of the coset of $c \in \prod_i (\mathbb{Z}/(m_i/d_i)\mathbb{Z})^\times$ modulo
$\langle \vec{q}_d \rangle$ equals the $\langle \vec{q} \rangle$-orbit of $\omega(c)$ in
$\mathbb{Z}_m(d)$. -/
theorem image_unitsDivEquivGcdStratum_coset_eq_orbit {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hd : d ∈ divisorTuples m) (hq : ∀ i : Fin n, (m i).Coprime q)
    (c : ∀ i : Fin n, (ZMod (m i / d i))ˣ) :
    unitsDivEquivGcdStratum hm hd ''
        {c' | QuotientGroup.mk (s := qDivSubgroup m d q hd hq) c' =
          QuotientGroup.mk (s := qDivSubgroup m d q hd hq) c} =
      MulAction.orbit (qSubgroup m q hq) (unitsDivEquivGcdStratum hm hd c) := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, QuotientGroup.eq, mem_qDivSubgroup_iff,
    MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨c', ⟨t, ht⟩, rfl⟩
    refine ⟨qSubgroupGen m q hq ^ (-t), ?_⟩
    have hc' : c' = c * qDivUnitTuple m d q hd hq ^ (-t) := by
      have h1 : c⁻¹ * c' = qDivUnitTuple m d q hd hq ^ (-t) := by
        rw [zpow_neg, ht, mul_inv_rev, inv_inv, mul_comm]
      rw [← h1]
      group
    rw [hc', unitsDivEquivGcdStratum_mul_qDivUnitTuple_zpow]
  · rintro ⟨u, rfl⟩
    obtain ⟨t, ht⟩ := mem_qSubgroup_iff.mp u.2
    have hu : u = qSubgroupGen m q hq ^ t :=
      Subtype.ext (by rw [Subgroup.coe_zpow, coe_qSubgroupGen, ht])
    refine ⟨c * qDivUnitTuple m d q hd hq ^ t, ⟨-t, by rw [zpow_neg]; group⟩, ?_⟩
    rw [hu, unitsDivEquivGcdStratum_mul_qDivUnitTuple_zpow]

/-- Two unit tuples in $\prod_i (\mathbb{Z}/(m_i/d_i)\mathbb{Z})^\times$ represent the same coset
modulo $\langle \vec{q}_d \rangle$ if and only if their images under
`Papers.arxiv_2406_11436.unitsDivEquivGcdStratum` lie in the same
$\langle \vec{q} \rangle$-orbit on $\mathbb{Z}_m(d)$. -/
theorem quotientQDivSubgroup_mk_eq_iff_orbitRel {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hd : d ∈ divisorTuples m) (hq : ∀ i : Fin n, (m i).Coprime q)
    (c₁ c₂ : ∀ i : Fin n, (ZMod (m i / d i))ˣ) :
    QuotientGroup.mk (s := qDivSubgroup m d q hd hq) c₁ =
        QuotientGroup.mk (s := qDivSubgroup m d q hd hq) c₂ ↔
      MulAction.orbitRel (qSubgroup m q hq) (gcdStratum m d)
        (unitsDivEquivGcdStratum hm hd c₁) (unitsDivEquivGcdStratum hm hd c₂) := by
  rw [MulAction.orbitRel_apply, ← image_unitsDivEquivGcdStratum_coset_eq_orbit hm hd hq c₂,
    Set.mem_image_equiv]
  simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply]

/-- Bijection between the quotient group
$\bigl(\prod_{i=1}^n (\mathbb{Z}/(m_i/d_i)\mathbb{Z})^\times\bigr) \mathbin{/}
\langle \vec{q}_d \rangle$ and the orbit quotient of $\langle \vec{q} \rangle$ acting on
$\mathbb{Z}_m(d)$, induced by `Papers.arxiv_2406_11436.unitsDivEquivGcdStratum`. -/
def quotientQDivSubgroupEquivOrbits {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hd : d ∈ divisorTuples m) (hq : ∀ i : Fin n, (m i).Coprime q) :
    ((∀ i : Fin n, (ZMod (m i / d i))ˣ) ⧸ qDivSubgroup m d q hd hq) ≃
      MulAction.orbitRel.Quotient (qSubgroup m q hq) (gcdStratum m d) where
  toFun := Quotient.map' (unitsDivEquivGcdStratum hm hd) fun c₁ c₂ h ↦
    (quotientQDivSubgroup_mk_eq_iff_orbitRel hm hd hq c₁ c₂).mp (Quotient.sound h)
  invFun := Quotient.map' (unitsDivEquivGcdStratum hm hd).symm fun x₁ x₂ h ↦ by
    apply QuotientGroup.leftRel_apply.mpr
    have hrel : MulAction.orbitRel (qSubgroup m q hq) (gcdStratum m d)
        (unitsDivEquivGcdStratum hm hd ((unitsDivEquivGcdStratum hm hd).symm x₁))
        (unitsDivEquivGcdStratum hm hd ((unitsDivEquivGcdStratum hm hd).symm x₂)) := by
      simpa using h
    have hqeq := (quotientQDivSubgroup_mk_eq_iff_orbitRel hm hd hq _ _).mpr hrel
    exact QuotientGroup.leftRel_apply.mp (Quotient.exact hqeq)
  left_inv := Quotient.ind fun c ↦ by
    change QuotientGroup.mk ((unitsDivEquivGcdStratum hm hd).symm
      (unitsDivEquivGcdStratum hm hd c)) = QuotientGroup.mk c
    rw [(unitsDivEquivGcdStratum hm hd).symm_apply_apply]
  right_inv := Quotient.ind fun x ↦ by
    change (⟦unitsDivEquivGcdStratum hm hd ((unitsDivEquivGcdStratum hm hd).symm x)⟧ :
      MulAction.orbitRel.Quotient (qSubgroup m q hq) (gcdStratum m d)) = ⟦x⟧
    rw [(unitsDivEquivGcdStratum hm hd).apply_symm_apply]

@[simp]
theorem quotientQDivSubgroupEquivOrbits_mk {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hd : d ∈ divisorTuples m) (hq : ∀ i : Fin n, (m i).Coprime q)
    (c : ∀ i : Fin n, (ZMod (m i / d i))ˣ) :
    quotientQDivSubgroupEquivOrbits hm hd hq (QuotientGroup.mk c) =
      ⟦unitsDivEquivGcdStratum hm hd c⟧ :=
  rfl

@[simp]
theorem quotientQDivSubgroupEquivOrbits_symm_mk {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hd : d ∈ divisorTuples m) (hq : ∀ i : Fin n, (m i).Coprime q)
    (x : gcdStratum m d) :
    (quotientQDivSubgroupEquivOrbits hm hd hq).symm ⟦x⟧ =
      QuotientGroup.mk ((unitsDivEquivGcdStratum hm hd).symm x) :=
  rfl

/-! #### Repaired Proposition 4.10: Local orbit length and local orbit count -/

/-- The common orbit length $\nu_{m, q}(d) = \mathrm{lcm}_{1 \le i \le n}\,
\mathrm{ord}_{m_i/d_i}(q)$ of the modular group action on the stratum $\mathbb{Z}_m(d)$. -/
noncomputable def orbitLength {n : ℕ} (m d : Fin n → ℕ) (q : ℕ) : ℕ :=
  Finset.univ.lcm fun i : Fin n ↦ orderOf (q : ZMod (m i / d i))

theorem orbitLength_def {n : ℕ} (m d : Fin n → ℕ) (q : ℕ) :
    orbitLength m d q = Finset.univ.lcm fun i : Fin n ↦ orderOf (q : ZMod (m i / d i)) :=
  rfl

private theorem orderOf_pi_eq_lcm {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
    (g : ∀ i, G i) (hfin : ∀ i, IsOfFinOrder (g i)) :
    orderOf g = Finset.univ.lcm fun i ↦ orderOf (g i) := by
  have hg_fin : IsOfFinOrder g := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨Finset.univ.lcm fun i ↦ orderOf (g i), Nat.pos_of_ne_zero ?_, ?_⟩
    · rw [Finset.lcm_ne_zero_iff]
      exact fun i _ ↦ (orderOf_pos_iff.mpr (hfin i)).ne'
    · ext i
      rw [Pi.pow_apply, Pi.one_apply, ← orderOf_dvd_iff_pow_eq_one]
      exact Finset.dvd_lcm (Finset.mem_univ i)
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one]
    ext i
    rw [Pi.pow_apply, Pi.one_apply, ← orderOf_dvd_iff_pow_eq_one]
    exact Finset.dvd_lcm (Finset.mem_univ i)
  · refine Finset.lcm_dvd fun i _ ↦ ?_
    rw [orderOf_dvd_iff_pow_eq_one]
    exact congr_fun (pow_orderOf_eq_one g) i

private theorem orderOf_qDivUnitTuple {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    (hd : d ∈ divisorTuples m) (hq : ∀ i : Fin n, (m i).Coprime q) :
    orderOf (qDivUnitTuple m d q hd hq) = orbitLength m d q := by
  have hfin : ∀ i : Fin n, IsOfFinOrder (qDivUnitTuple m d q hd hq i) := fun i ↦ by
    have : NeZero (m i / d i) := ⟨(div_pos_of_mem_divisors ((mem_divisorTuples_iff.mp hd) i)).ne'⟩
    exact isOfFinOrder_of_finite _
  rw [orderOf_pi_eq_lcm _ hfin, orbitLength_def]
  exact Finset.lcm_congr rfl fun i _ ↦ by rw [← orderOf_units, coe_qDivUnitTuple_apply]

/-- For $d \in \mathrm{Div}_m$ and $q$ coprime to each $m_i$, the subgroup
$\langle \vec{q}_d \rangle$ has cardinality `Papers.arxiv_2406_11436.orbitLength m d q`. -/
theorem natCard_qDivSubgroup {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    (hd : d ∈ divisorTuples m) (hq : ∀ i : Fin n, (m i).Coprime q) :
    Nat.card (qDivSubgroup m d q hd hq) = orbitLength m d q := by
  rw [qDivSubgroup_def, Nat.card_zpowers, orderOf_qDivUnitTuple hd hq]

/-- For $d \in \mathrm{Div}_m$ and $q$ coprime to each $m_i$, the local orbit length
`Papers.arxiv_2406_11436.orbitLength m d q` is strictly positive. -/
theorem orbitLength_pos {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    (hd : d ∈ divisorTuples m) (hq : ∀ i : Fin n, (m i).Coprime q) :
    0 < orbitLength m d q := by
  rw [← natCard_qDivSubgroup hd hq]
  have hd_mem := mem_divisorTuples_iff.mp hd
  have : ∀ i : Fin n, NeZero (m i / d i) := fun i ↦ ⟨(div_pos_of_mem_divisors (hd_mem i)).ne'⟩
  exact Nat.card_pos

/-- For positive moduli $m_i$, $d \in \mathrm{Div}_m$, and $q$ coprime to each $m_i$, the local
orbit length $\mathrm{lcm}_i\, \mathrm{ord}_{m_i/d_i}(q)$ divides $\prod_{i=1}^n \varphi(m_i / d_i)$
exactly. -/
theorem orbitLength_dvd_prod_totient {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hd : d ∈ divisorTuples m) (hq : ∀ i : Fin n, (m i).Coprime q) :
    orbitLength m d q ∣ ∏ i : Fin n, Nat.totient (m i / d i) := by
  rw [← natCard_qDivSubgroup hd hq, ← natCard_gcdStratum hm hd,
    natCard_gcdStratum_eq_natCard_units hm hd]
  exact Subgroup.card_subgroup_dvd_card (qDivSubgroup m d q hd hq)

/-- Every orbit of $\langle \vec{q} \rangle$ in the restricted action on $\mathbb{Z}_m(d)$ has
cardinality `Papers.arxiv_2406_11436.orbitLength m d q`. -/
theorem natCard_orbit_in_gcdStratum {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hd : d ∈ divisorTuples m) (hq : ∀ i : Fin n, (m i).Coprime q)
    (x : gcdStratum m d) :
    Nat.card (MulAction.orbit (qSubgroup m q hq) x) = orbitLength m d q := by
  obtain ⟨c, rfl⟩ := (unitsDivEquivGcdStratum hm hd).surjective x
  rw [← image_unitsDivEquivGcdStratum_coset_eq_orbit hm hd hq c,
    Nat.card_congr (Equiv.Set.image _ _ (unitsDivEquivGcdStratum hm hd).injective).symm]
  let cosetEquiv : ↥(qDivSubgroup m d q hd hq) ≃
      ↑{c' : ∀ i : Fin n, (ZMod (m i / d i))ˣ |
        QuotientGroup.mk (s := qDivSubgroup m d q hd hq) c' =
          QuotientGroup.mk (s := qDivSubgroup m d q hd hq) c} :=
    { toFun := fun u ↦ ⟨c * u.1⁻¹, by
        change QuotientGroup.mk (c * u.1⁻¹) = QuotientGroup.mk c
        rw [QuotientGroup.eq, show (c * u.1⁻¹)⁻¹ * c = u.1 by group]
        exact u.2⟩
      invFun := fun c' ↦ ⟨c'.1⁻¹ * c, QuotientGroup.eq.mp c'.2⟩
      left_inv := fun _ ↦ Subtype.ext (by group)
      right_inv := fun _ ↦ Subtype.ext (by group) }
  rw [Nat.card_congr cosetEquiv.symm, natCard_qDivSubgroup hd hq]

/-- Every $\langle \vec{q} \rangle$-orbit in $\prod_i \mathbb{Z}/m_i\mathbb{Z}$ of an element
$x \in \mathbb{Z}_m(d)$ has cardinality `Papers.arxiv_2406_11436.orbitLength m d q`. -/
theorem natCard_orbit_gcdStratum {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hd : d ∈ divisorTuples m) (hq : ∀ i : Fin n, (m i).Coprime q)
    (x : gcdStratum m d) :
    Nat.card (MulAction.orbit (qSubgroup m q hq) (x : ∀ i : Fin n, ZMod (m i))) =
      orbitLength m d q := by
  rw [← image_coe_orbit_gcdStratum x,
    Nat.card_congr (Equiv.Set.image Subtype.val _ Subtype.val_injective).symm,
    natCard_orbit_in_gcdStratum hm hd hq x]

/-- Repaired local orbit count on $\mathbb{Z}_m(d)$: the number of $\langle \vec{q} \rangle$-orbits
in $\mathbb{Z}_m(d)$ equals $\bigl(\prod_{i=1}^n \varphi(m_i / d_i)\bigr) /
\mathrm{lcm}_{1 \le i \le n}\, \mathrm{ord}_{m_i/d_i}(q)$. -/
theorem natCard_orbits_gcdStratum {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hd : d ∈ divisorTuples m) (hq : ∀ i : Fin n, (m i).Coprime q) :
    Nat.card (MulAction.orbitRel.Quotient (qSubgroup m q hq) (gcdStratum m d)) =
      (∏ i : Fin n, Nat.totient (m i / d i)) / orbitLength m d q := by
  rw [← Nat.card_congr (quotientQDivSubgroupEquivOrbits hm hd hq)]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (qDivSubgroup m d q hd hq)
  rw [← natCard_gcdStratum_eq_natCard_units hm hd, natCard_gcdStratum hm hd,
    natCard_qDivSubgroup hd hq] at hlag
  rw [hlag, Nat.mul_div_cancel _ (orbitLength_pos hd hq)]

/-! #### Standing-assumption counterexample for the unedited Proposition 4.10 numerator -/

private theorem pos_five_vec : ∀ i : Fin 2, 0 < ![5, 5] i := by
  intro i; fin_cases i <;> decide

private theorem five_vec_mem_divisorTuples : ![5, 5] ∈ divisorTuples ![5, 5] := by
  rw [mem_divisorTuples_iff]; intro i; fin_cases i <;> decide

private theorem orderOf_two_mod_one : orderOf (2 : ZMod 1) = 1 :=
  Subsingleton.orderOf_eq (2 : ZMod 1)

private theorem orderOf_two_mod_five : orderOf (2 : ZMod 5) = 4 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 4) (by decide) ?_
  intro p hp hdvd
  have hp2 : p = 2 := by
    have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    interval_cases p
    · rfl
    · exfalso; revert hdvd; decide
    · exfalso; revert hp; decide
  subst hp2
  decide

private theorem fin2_univ_eq : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
  ext i; fin_cases i <;> simp

private theorem orbitLength_five_five_two (a b : ℕ) :
    orbitLength ![5, 5] ![a, b] 2 =
      Nat.lcm (orderOf (2 : ZMod (5 / a))) (orderOf (2 : ZMod (5 / b))) := by
  rw [orbitLength_def, fin2_univ_eq, Finset.lcm_insert, Finset.lcm_singleton]
  change Nat.lcm (orderOf ((2 : ℕ) : ZMod (5 / a)))
    (normalize (orderOf ((2 : ℕ) : ZMod (5 / b)))) = _
  simp only [normalize_eq, Nat.cast_ofNat]

/-- Concrete check under the standing assumptions ($n = 2$, $m = (5, 5)$,
$q = \#\mathbb{F}_2 = 2$, $d = (5, 5) \in \mathrm{Div}_{(5,5)}$): the stratum
$\mathbb{Z}_{(5,5)}(5,5) = \{0\}$ has exactly $1$ orbit, whereas evaluating the unedited local
orbit-count numerator $\prod_{i=1}^2 \varphi(m_i)$ divided by
$\mathrm{lcm}_{1 \le i \le 2} \mathrm{ord}_{m_i/d_i}(q)$ gives $16 \ne 1$ in both $\mathbb{Q}$ and
$\mathbb{N}$. -/
theorem local_orbit_count_unedited_counterexample :
    Nat.card (MulAction.orbitRel.Quotient
        (qSubgroup ![5, 5] (Fintype.card (ZMod 2))
          (by intro i; fin_cases i <;> decide))
        (gcdStratum ![5, 5] ![5, 5])) = 1 ∧
      ((∏ i : Fin 2, Nat.totient (![5, 5] i) : ℚ) /
        (orbitLength ![5, 5] ![5, 5] (Fintype.card (ZMod 2)) : ℚ)) = 16 ∧
      (∏ i : Fin 2, Nat.totient (![5, 5] i)) /
        orbitLength ![5, 5] ![5, 5] (Fintype.card (ZMod 2)) = 16 := by
  have hcop : ∀ i : Fin 2, (![5, 5] i).Coprime (Fintype.card (ZMod 2)) := by
    intro i; fin_cases i <;> decide
  have horb : orbitLength ![5, 5] ![5, 5] (Fintype.card (ZMod 2)) = 1 := by
    rw [ZMod.card 2, orbitLength_five_five_two, Nat.div_self (by decide : 0 < 5),
      orderOf_two_mod_one, Nat.lcm_self]
  have htot : (∏ i : Fin 2, Nat.totient (![5, 5] i)) = 16 := by
    rw [Fin.prod_univ_two]
    simp [Nat.totient_prime (by decide : Nat.Prime 5)]
  refine ⟨?_, ?_, ?_⟩
  · rw [natCard_orbits_gcdStratum pos_five_vec five_vec_mem_divisorTuples hcop,
      horb, Nat.div_one, Fin.prod_univ_two]
    simp
  · rw [← Nat.cast_prod, htot, horb]
    norm_num
  · rw [htot, horb]

/-! #### Repaired Theorem 4.11: Global orbit structure and total orbit count -/

/-- Part 1 of the orbit structure theorem: for positive moduli $m_i$ coprime to $q$ and every
$x \in \prod_{i=1}^n \mathbb{Z}/m_i\mathbb{Z}$, there exists a unique divisor tuple
$d \in \mathrm{Div}_m$ such that the $\langle \vec{q} \rangle$-orbit of $x$ is contained in
$\mathbb{Z}_m(d)$. -/
theorem existsUnique_divisorTuple_orbit_subset {n : ℕ} {m : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hq : ∀ i : Fin n, (m i).Coprime q)
    (x : ∀ i : Fin n, ZMod (m i)) :
    ∃! d : Fin n → ℕ,
      d ∈ divisorTuples m ∧ MulAction.orbit (qSubgroup m q hq) x ⊆ gcdStratum m d := by
  refine ⟨fun i ↦ Nat.gcd (x i).val (m i), ⟨?_, ?_⟩, ?_⟩
  · rw [mem_divisorTuples_iff]
    exact fun i ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, (hm i).ne'⟩
  · exact orbit_subset_gcdStratum (mem_gcdStratum_iff.mpr fun _ ↦ rfl)
  · rintro d' ⟨_, hsub⟩
    have hx_mem : x ∈ gcdStratum m d' := hsub (MulAction.mem_orbit_self (M := qSubgroup m q hq) x)
    ext i
    exact (mem_gcdStratum_iff.mp hx_mem i).symm

/-- Decomposition of the global orbit space
$(\prod_i \mathbb{Z}/m_i\mathbb{Z}) \mathbin{/} \langle \vec{q} \rangle$ as the disjoint union
(sigma type) of the local stratum orbit spaces across all $d \in \mathrm{Div}_m$. -/
noncomputable def sigmaOrbitsGcdStratumEquivOrbits {n : ℕ} {m : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hq : ∀ i : Fin n, (m i).Coprime q) :
    (Σ d : divisorTuples m, MulAction.orbitRel.Quotient (qSubgroup m q hq) (gcdStratum m d.1)) ≃
      MulAction.orbitRel.Quotient (qSubgroup m q hq) (∀ i : Fin n, ZMod (m i)) := by
  classical
  refine Equiv.ofBijective
    (fun p ↦ Quotient.liftOn' p.2 (fun x ↦ (⟦x.1⟧ :
      MulAction.orbitRel.Quotient (qSubgroup m q hq) (∀ i : Fin n, ZMod (m i)))) fun x₁ x₂ h ↦ by
      apply Quotient.sound
      change MulAction.orbitRel (qSubgroup m q hq) (∀ i : Fin n, ZMod (m i)) x₁.1 x₂.1
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp (show x₁ ∈ MulAction.orbit _ x₂ from h)
      exact ⟨u, congr_arg Subtype.val hu⟩)
    ⟨?_, ?_⟩
  · rintro ⟨⟨d₁, hd₁⟩, q₁⟩ ⟨⟨d₂, hd₂⟩, q₂⟩
    refine Quotient.inductionOn₂' q₁ q₂ fun x₁ x₂ h ↦ ?_
    obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
    have hx₁_in_d₂ : x₁.1 ∈ gcdStratum m d₂ :=
      hu ▸ orbit_subset_gcdStratum x₂.2 (MulAction.mem_orbit x₂.1 u)
    have hd_eq : d₁ = d₂ := by
      ext i
      have hx₁_i : Nat.gcd (x₁.1 i).val (m i) = d₁ i := mem_gcdStratum_iff.mp x₁.2 i
      rw [← hx₁_i, ← mem_gcdStratum_iff.mp hx₁_in_d₂ i]
    subst hd_eq
    refine Sigma.ext rfl (heq_of_eq (Quotient.sound ?_))
    change MulAction.orbitRel (qSubgroup m q hq) (gcdStratum m d₁) x₁ x₂
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨u, Subtype.ext hu⟩
  · exact Quotient.ind fun x ↦ by
      refine ⟨⟨⟨fun i ↦ Nat.gcd (x i).val (m i), ?_⟩,
        ⟦⟨x, mem_gcdStratum_iff.mpr fun _ ↦ rfl⟩⟧⟩, rfl⟩
      rw [mem_divisorTuples_iff]
      exact fun i ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, (hm i).ne'⟩

@[simp]
theorem sigmaOrbitsGcdStratumEquivOrbits_mk {n : ℕ} {m : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hq : ∀ i : Fin n, (m i).Coprime q)
    (d : divisorTuples m) (x : gcdStratum m d.1) :
    sigmaOrbitsGcdStratumEquivOrbits hm hq ⟨d, ⟦x⟧⟩ = ⟦(x : ∀ i : Fin n, ZMod (m i))⟧ :=
  rfl

/-- Repaired Part 3 of the orbit structure theorem (quotient-indexed form): the total number of
$\langle \vec{q} \rangle$-orbits on $\prod_{i=1}^n \mathbb{Z}/m_i\mathbb{Z}$ equals
$\sum_{d \in \mathrm{Div}_m} \bigl(\prod_{i=1}^n \varphi(m_i / d_i)\bigr) /
\mathrm{lcm}_{1 \le i \le n}\, \mathrm{ord}_{m_i/d_i}(q)$. -/
theorem natCard_orbits_eq_sum_div {n : ℕ} {m : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hq : ∀ i : Fin n, (m i).Coprime q) :
    Nat.card (MulAction.orbitRel.Quotient (qSubgroup m q hq) (∀ i : Fin n, ZMod (m i))) =
      ∑ d ∈ divisorTuples m, (∏ i : Fin n, Nat.totient (m i / d i)) / orbitLength m d q := by
  have hne : ∀ i : Fin n, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
  have hfin : ∀ d : divisorTuples m,
      Finite (MulAction.orbitRel.Quotient (qSubgroup m q hq) (gcdStratum m d.1)) :=
    fun _ ↦ Finite.of_surjective Quotient.mk'' Quotient.mk''_surjective
  rw [← Nat.card_congr (sigmaOrbitsGcdStratumEquivOrbits hm hq), Nat.card_sigma,
    Finset.univ_eq_attach, ← Finset.sum_attach (divisorTuples m) fun d ↦
      (∏ i : Fin n, Nat.totient (m i / d i)) / orbitLength m d q]
  exact Finset.sum_congr rfl fun d _ ↦ natCard_orbits_gcdStratum hm d.2 hq

/-- For every divisor tuple $d \in \mathrm{Div}_m$ and $q$ coprime to each $m_i$, the least common
multiple $\mathrm{lcm}_{1 \le i \le n}\, \mathrm{ord}_{d_i}(q)$ divides
$\prod_{i=1}^n \varphi(d_i)$ exactly. -/
theorem lcm_orderOf_dvd_prod_totient_of_mem_divisorTuples {n : ℕ} {m d : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hd : d ∈ divisorTuples m) (hq : ∀ i : Fin n, (m i).Coprime q) :
    (Finset.univ.lcm fun i : Fin n ↦ orderOf (q : ZMod (d i))) ∣
      ∏ i : Fin n, Nat.totient (d i) := by
  have hdiv := orbitLength_dvd_prod_totient hm (divTuple_mem_divisorTuples hd) hq
  have hi : ∀ i : Fin n, m i / divTuple m d i = d i := fun i ↦ congr_fun (divTuple_divTuple hd) i
  rw [orbitLength_def, Finset.lcm_congr rfl fun i _ ↦ by rw [hi i]] at hdiv
  rwa [Finset.prod_congr rfl fun i _ ↦ by rw [hi i]] at hdiv

/-- Repaired Part 3 of the orbit structure theorem (divisor-indexed form via $d \mapsto m / d$):
the total number of $\langle \vec{q} \rangle$-orbits on $\prod_{i=1}^n \mathbb{Z}/m_i\mathbb{Z}$
equals $\sum_{d \in \mathrm{Div}_m} \bigl(\prod_{i=1}^n \varphi(d_i)\bigr) /
\mathrm{lcm}_{1 \le i \le n}\, \mathrm{ord}_{d_i}(q)$. -/
theorem natCard_orbits_eq_sum_totient_div {n : ℕ} {m : Fin n → ℕ} {q : ℕ}
    (hm : ∀ i : Fin n, 0 < m i) (hq : ∀ i : Fin n, (m i).Coprime q) :
    Nat.card (MulAction.orbitRel.Quotient (qSubgroup m q hq) (∀ i : Fin n, ZMod (m i))) =
      ∑ d ∈ divisorTuples m,
        (∏ i : Fin n, Nat.totient (d i)) /
          (Finset.univ.lcm fun i : Fin n ↦ orderOf (q : ZMod (d i))) := by
  rw [natCard_orbits_eq_sum_div hm hq]
  refine Finset.sum_bij (fun d _ ↦ divTuple m d) (fun d hd ↦ divTuple_mem_divisorTuples hd) ?_ ?_ ?_
  · intro d₁ hd₁ d₂ hd₂ h
    rw [← divTuple_divTuple hd₁, h, divTuple_divTuple hd₂]
  · intro d hd
    exact ⟨divTuple m d, divTuple_mem_divisorTuples hd, divTuple_divTuple hd⟩
  · intro d _
    rw [orbitLength_def]
    refine congrArg₂ (· / ·) ?_ ?_
    · exact Finset.prod_congr rfl fun i _ ↦ by rw [divTuple_apply]
    · exact Finset.lcm_congr rfl fun i _ ↦ by rw [divTuple_apply]

/-! #### Standing-assumption counterexample for the unedited Theorem 4.11(3) sum -/

private theorem divisorTuples_five_five_eq :
    divisorTuples ![5, 5] = {![1, 1], ![1, 5], ![5, 1], ![5, 5]} := by
  have hdiv5 : (5 : ℕ).divisors = {1, 5} := Nat.Prime.divisors (by decide)
  ext d
  simp only [mem_divisorTuples_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hdiv5, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h0 | h0, h1 | h1⟩
    · left; ext i; fin_cases i <;> simp [*]
    · right; left; ext i; fin_cases i <;> simp [*]
    · right; right; left; ext i; fin_cases i <;> simp [*]
    · right; right; right; ext i; fin_cases i <;> simp [*]
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- Concrete check under the standing assumptions ($n = 2$, $m = (5, 5)$, $q = \#\mathbb{F}_2 = 2$,
matching the worked example): the modular action has $7$ orbits in total, whereas the unedited
mixed-index sum $\sum_{d \in \mathrm{Div}_{(5,5)}} (\prod_i \varphi(d_i)) /
\mathrm{lcm}_i\, \mathrm{ord}_{5/d_i}(2)$ evaluates to $73 / 4 \ne 7$ in $\mathbb{Q}$ (and
$18 \ne 7$ under natural-number floor division). -/
theorem total_orbit_count_unedited_counterexample :
    Nat.card (MulAction.orbitRel.Quotient
        (qSubgroup ![5, 5] (Fintype.card (ZMod 2))
          (by intro i; fin_cases i <;> decide))
        (∀ i : Fin 2, ZMod (![5, 5] i))) = 7 ∧
      (∑ d ∈ divisorTuples ![5, 5],
        ((∏ i : Fin 2, Nat.totient (d i) : ℚ) /
          (orbitLength ![5, 5] d (Fintype.card (ZMod 2)) : ℚ))) = 73 / 4 ∧
      (∑ d ∈ divisorTuples ![5, 5],
        (∏ i : Fin 2, Nat.totient (d i)) /
          orbitLength ![5, 5] d (Fintype.card (ZMod 2))) = 18 := by
  have hcop : ∀ i : Fin 2, (![5, 5] i).Coprime (Fintype.card (ZMod 2)) := by
    intro i; fin_cases i <;> decide
  have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hphi5 : Nat.totient 5 = 4 := Nat.totient_prime (by decide)
  have ho_11 : orbitLength ![5, 5] ![1, 1] 2 = 4 := by
    rw [orbitLength_five_five_two, Nat.div_one, orderOf_two_mod_five, Nat.lcm_self]
  have ho_15 : orbitLength ![5, 5] ![1, 5] 2 = 4 := by
    rw [orbitLength_five_five_two, Nat.div_one, Nat.div_self (by decide : 0 < 5),
      orderOf_two_mod_five, orderOf_two_mod_one]
    decide
  have ho_51 : orbitLength ![5, 5] ![5, 1] 2 = 4 := by
    rw [orbitLength_five_five_two, Nat.div_self (by decide : 0 < 5), Nat.div_one,
      orderOf_two_mod_one, orderOf_two_mod_five]
    decide
  have ho_55 : orbitLength ![5, 5] ![5, 5] 2 = 1 := by
    rw [orbitLength_five_five_two, Nat.div_self (by decide : 0 < 5), orderOf_two_mod_one,
      Nat.lcm_self]
  have hmem1 : (![1, 1] : Fin 2 → ℕ) ∉ ({![1, 5], ![5, 1], ![5, 5]} : Finset (Fin 2 → ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by simpa using congr_fun h 1, fun h ↦ by simpa using congr_fun h 0,
      fun h ↦ by simpa using congr_fun h 0⟩
  have hmem2 : (![1, 5] : Fin 2 → ℕ) ∉ ({![5, 1], ![5, 5]} : Finset (Fin 2 → ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by simpa using congr_fun h 0, fun h ↦ by simpa using congr_fun h 0⟩
  have hmem3 : (![5, 1] : Fin 2 → ℕ) ∉ ({![5, 5]} : Finset (Fin 2 → ℕ)) := by
    simp only [Finset.mem_singleton]
    exact fun h ↦ by simpa using congr_fun h 1
  refine ⟨?_, ?_, ?_⟩
  · rw [natCard_orbits_eq_sum_div pos_five_vec hcop, divisorTuples_five_five_eq,
      hcard2, Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_insert hmem3,
      Finset.sum_singleton]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ho_11, ho_15, ho_51, ho_55, Nat.div_one,
      Nat.div_self (by decide : 0 < 5), hphi5, Nat.totient_one]
    norm_num
  all_goals
    rw [divisorTuples_five_five_eq, hcard2, Finset.sum_insert hmem1, Finset.sum_insert hmem2,
      Finset.sum_insert hmem3, Finset.sum_singleton]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ho_11, ho_15, ho_51, ho_55, hphi5, Nat.totient_one]
    norm_num

/-! #### Remark 4.12: Gauss's totient divisor-sum identity via univariate modular orbits -/

/-- Univariate ($n = 1$) modular-orbit proof of Gauss's totient identity: for $0 < m$ and any $p$
coprime to $m$, partitioning $\mathrm{Fin}\, 1 \to \mathbb{Z}/m\mathbb{Z}$ into its
$\langle \vec{p} \rangle$-orbits across `Papers.arxiv_2406_11436.divisorTuples ![m]` and
multiplying the local orbit count by the uniform local orbit length on each stratum yields
$m = \sum_{d \in \mathrm{Div}(m)} \varphi(d)$. -/
theorem sum_totient_divisors_via_orbits {m p : ℕ} (hm : 0 < m) (hp : m.Coprime p) :
    m = ∑ d ∈ m.divisors, Nat.totient d := by
  have hm1 : ∀ i : Fin 1, 0 < (![m] i) := fun i ↦ by fin_cases i; exact hm
  have hp1 : ∀ i : Fin 1, (![m] i).Coprime p := fun i ↦ by fin_cases i; exact hp
  have hne : NeZero m := ⟨hm.ne'⟩
  let G := qSubgroup ![m] p hp1
  let X := ∀ i : Fin 1, ZMod (![m] i)
  have hX_fin : Finite X := by
    have : ∀ i : Fin 1, NeZero (![m] i) := fun i ↦ ⟨(hm1 i).ne'⟩
    infer_instance
  let _ : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  let _ : ∀ d : divisorTuples ![m],
      Fintype (MulAction.orbitRel.Quotient G (gcdStratum ![m] d.1)) := fun d ↦ by
    have : Finite (MulAction.orbitRel.Quotient G (gcdStratum ![m] d.1)) :=
      Finite.of_surjective Quotient.mk'' Quotient.mk''_surjective
    exact Fintype.ofFinite _
  have hX_card : Nat.card X = m := by
    rw [Nat.card_pi, Fin.prod_univ_one]; simp
  have hpart : Nat.card X =
      ∑ ω : MulAction.orbitRel.Quotient G X, Nat.card (MulAction.orbit G ω.out) := by
    have : ∀ ω : MulAction.orbitRel.Quotient G X, Finite (MulAction.orbit G ω.out) :=
      fun _ ↦ Subtype.finite
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_sigma]
  let e := sigmaOrbitsGcdStratumEquivOrbits hm1 hp1
  have hsum_strata :
      (∑ ω : MulAction.orbitRel.Quotient G X, Nat.card (MulAction.orbit G ω.out)) =
        ∑ d ∈ divisorTuples ![m],
          ((∏ i : Fin 1, Nat.totient (![m] i / d i)) / orbitLength ![m] d p) *
            orbitLength ![m] d p := by
    rw [← Equiv.sum_comp e fun ω ↦ Nat.card (MulAction.orbit G ω.out), Fintype.sum_sigma,
      Finset.univ_eq_attach, ← Finset.sum_attach (divisorTuples ![m])]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hconst : ∀ q_loc : MulAction.orbitRel.Quotient G (gcdStratum ![m] d.1),
        Nat.card (MulAction.orbit G (e ⟨d, q_loc⟩).out) = orbitLength ![m] d.1 p := by
      intro q_loc
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q_loc
      have heq : (⟦x.1⟧ : MulAction.orbitRel.Quotient G X) = e ⟨d, ⟦x⟧⟩ :=
        (sigmaOrbitsGcdStratumEquivOrbits_mk hm1 hp1 d x).symm
      have horb_eq : MulAction.orbit G (e ⟨d, ⟦x⟧⟩).out = MulAction.orbit G x.1 :=
        MulAction.orbit_eq_iff.mpr
          (MulAction.orbitRel_apply.mp (Quotient.exact ((Quotient.out_eq' _).trans heq.symm)))
      rw [horb_eq]
      exact natCard_orbit_gcdStratum hm1 d.2 hp1 x
    simp only [hconst, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      natCard_orbits_gcdStratum hm1 d.2 hp1, smul_eq_mul]
  have hcancel :
      (∑ d ∈ divisorTuples ![m],
          ((∏ i : Fin 1, Nat.totient (![m] i / d i)) / orbitLength ![m] d p) *
            orbitLength ![m] d p) =
        ∑ d ∈ divisorTuples ![m], Nat.totient (m / d 0) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Nat.div_mul_cancel (orbitLength_dvd_prod_totient hm1 hd hp1), Fin.prod_univ_one]
    rfl
  have hswap :
      (∑ d ∈ divisorTuples ![m], Nat.totient (m / d 0)) =
        ∑ d ∈ divisorTuples ![m], Nat.totient (d 0) := by
    refine Finset.sum_bij (fun d _ ↦ divTuple ![m] d)
      (fun d hd ↦ divTuple_mem_divisorTuples hd) ?_ ?_ ?_
    · intro d₁ hd₁ d₂ hd₂ h; rw [← divTuple_divTuple hd₁, h, divTuple_divTuple hd₂]
    · intro d hd; exact ⟨divTuple ![m] d, divTuple_mem_divisorTuples hd, divTuple_divTuple hd⟩
    · intro d _; simp only [divTuple_apply, Matrix.cons_val_zero]
  have hbij :
      (∑ d ∈ divisorTuples ![m], Nat.totient (d 0)) = ∑ a ∈ m.divisors, Nat.totient a := by
    refine Finset.sum_bij (fun d _ ↦ d 0) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro d hd; simpa using (mem_divisorTuples_iff.mp hd) 0
    · intro d₁ _ d₂ _ h0; ext i; fin_cases i; exact h0
    · intro a ha
      refine ⟨![a], ?_, rfl⟩
      rw [mem_divisorTuples_iff]; intro i; fin_cases i; simpa using ha
  exact hX_card.symm.trans (hpart.trans (hsum_strata.trans (hcancel.trans (hswap.trans hbij))))

end Papers.arxiv_2406_11436
