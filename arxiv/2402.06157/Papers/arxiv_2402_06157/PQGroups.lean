module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David G. Costanzo, Mark L. Lewis, Stefano
   Schmidt, Eyob Tsegaye, Gabe Udell, "Characterizing finite groups whose enhanced power graphs
   have universal vertices", arXiv:2402.06157, https://arxiv.org/abs/2402.06157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06157.EnhancedPowerGraph

import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Algebra.Group.ULift
import Mathlib.Tactic.IntervalCases

/-!
# Diameter-$2$ Enhanced Power Graphs of $\{p, q\}$-Groups

This module formalizes under standard Lean axioms the diameter-$2$ characterization for the
enhanced power graph $\Delta(G)$ of a finite $\{p, q\}$-group $G$ (`IsPiGroup {p, q} G` for
distinct primes $p \neq q$) and the resulting connection to the universal vertex subgroup $K(G)$:

- Prime-order adjacency (`adj_of_orderOf_eq_prime_of_diam_eq_two`,
  `isCyclic_closure_of_orderOf_eq_prime_of_diam_eq_two`,
  `commute_of_orderOf_eq_prime_of_diam_eq_two`): whenever $\mathrm{diam}(\Delta(G)) = 2$, every
  element of order $p$ and every element of order $q$ are adjacent in $\Delta(G)$, generate a cyclic
  subgroup, and commute.
- Unconditional forward characterization
  (`unique_central_prime_subgroup_of_diam_enhancedPowerGraph_eq_two`,
  `one_lt_card_K_of_diam_enhancedPowerGraph_eq_two`): if $\mathrm{diam}(\Delta(G)) = 2$, then $G$
  has a unique subgroup of order $p$ or a unique subgroup of order $q$ that is central in $G$, and
  consequently $|K(G)| > 1$.
- Sharp repaired equivalences (`diam_enhancedPowerGraph_eq_two_iff_unique_central_prime_subgroup`,
  `diam_enhancedPowerGraph_eq_two_iff_one_lt_card_K`,
  `diam_enhancedPowerGraph_eq_two_iff_exists_isUniversal`) under the non-cyclicity hypothesis
  $\neg \mathrm{IsCyclic}(G)$, together with the unconditional full dichotomy for all finite
  $\{p, q\}$-groups (`one_lt_card_K_iff_isCyclic_or_diam_eq_two`).
- Explicit cyclic counterexample (`counterexample_cyclic_pqGroup_zmod_six` on
  `Multiplicative (ZMod 6)`) and universal refutations (`not_theorem_three_two_without_noncyclic`,
  `not_theorem_B_without_noncyclic`) demonstrating the necessity of $\neg \mathrm{IsCyclic}(G)$,
  plus an intended-domain non-cyclic $\{2, 3\}$-group witness
  (`witness_pqGroup_quaternionGroup_three` on `QuaternionGroup 3` of order $12$).

## Main declarations

- `Papers.arxiv_2402_06157.adj_of_orderOf_eq_prime_of_diam_eq_two`,
  `Papers.arxiv_2402_06157.isCyclic_closure_of_orderOf_eq_prime_of_diam_eq_two`,
  `Papers.arxiv_2402_06157.commute_of_orderOf_eq_prime_of_diam_eq_two`: prime-order adjacency,
  cyclic closure, and commutativity when $\mathrm{diam}(\Delta(G)) = 2$.
- `Papers.arxiv_2402_06157.unique_central_prime_subgroup_of_diam_enhancedPowerGraph_eq_two`,
  `Papers.arxiv_2402_06157.diam_enhancedPowerGraph_eq_two_iff_unique_central_prime_subgroup`:
  unique central prime-order subgroup characterization of $\mathrm{diam}(\Delta(G)) = 2$.
- `Papers.arxiv_2402_06157.one_lt_card_K_of_diam_enhancedPowerGraph_eq_two`,
  `Papers.arxiv_2402_06157.diam_enhancedPowerGraph_eq_two_iff_one_lt_card_K`,
  `Papers.arxiv_2402_06157.diam_enhancedPowerGraph_eq_two_iff_exists_isUniversal`,
  `Papers.arxiv_2402_06157.one_lt_card_K_iff_isCyclic_or_diam_eq_two`: diameter-$2$ vs
  $|K(G)| > 1$ equivalence and the cyclic/diameter-$2$ dichotomy for all finite $\{p, q\}$-groups.
- `Papers.arxiv_2402_06157.isPiGroup_two_three_zmod_six`,
  `Papers.arxiv_2402_06157.two_dvd_natCard_zmod_six`,
  `Papers.arxiv_2402_06157.three_dvd_natCard_zmod_six`,
  `Papers.arxiv_2402_06157.natCard_K_zmod_six`,
  `Papers.arxiv_2402_06157.diam_enhancedPowerGraph_zmod_six`,
  `Papers.arxiv_2402_06157.counterexample_cyclic_pqGroup_zmod_six`,
  `Papers.arxiv_2402_06157.not_theorem_three_two_without_noncyclic`,
  `Papers.arxiv_2402_06157.not_theorem_B_without_noncyclic`: cyclic $\{2, 3\}$-group
  counterexample and universal refutations when $\neg \mathrm{IsCyclic}(G)$ is omitted.
- `Papers.arxiv_2402_06157.witness_pqGroup_quaternionGroup_three`: non-cyclic $\{2, 3\}$-group
  witness on `QuaternionGroup 3`.

## Source correspondence

- `main.tex` (arXiv:2402.06157):
  - Section 3, Lemma 3.1 (`\label{elementsofprimeorderinapqgroup}`, lines 192–205):
    `adj_of_orderOf_eq_prime_of_diam_eq_two`, `isCyclic_closure_of_orderOf_eq_prime_of_diam_eq_two`,
    `commute_of_orderOf_eq_prime_of_diam_eq_two`.
  - Section 3, Theorem 3.2 (`\label{pqdiameter2}`, lines 210–268):
    `unique_central_prime_subgroup_of_diam_enhancedPowerGraph_eq_two` (unconditional forward
    direction), `diam_enhancedPowerGraph_eq_two_iff_unique_central_prime_subgroup` (sharp repaired
    equivalence with `¬ IsCyclic G`).
  - Section 1, Theorem B (`\label{Main 2}`, lines 73–75) and Section 3 (lines 187, 272–278):
    `one_lt_card_K_of_diam_enhancedPowerGraph_eq_two`,
    `diam_enhancedPowerGraph_eq_two_iff_one_lt_card_K`,
    `diam_enhancedPowerGraph_eq_two_iff_exists_isUniversal`,
    `one_lt_card_K_iff_isCyclic_or_diam_eq_two`.

## Formalization Notes

- In `main.tex` (arXiv:2402.06157), Theorem B (`\label{Main 2}`,
  lines 73–75) and Theorem 3.2 (`\label{pqdiameter2}`, lines 210–213) state equivalences
  $\mathrm{diam}(\Delta(G)) = 2 \iff |K(G)| > 1$ and $\mathrm{diam}(\Delta(G)) = 2 \iff$
  ($G$ has a unique central subgroup of order $p$ or $q$) for a finite $\{p, q\}$-group $G$
  without explicitly assuming that $G$ is non-cyclic, although the proof of Theorem 3.2 (line 223)
  invokes non-cyclicity ("As $G$ is non-cyclic, we conclude that $\mathrm{diam}(\Delta(G)) = 2$").
  For a nontrivial finite cyclic $\{p, q\}$-group whose order is divisible by both $p$ and $q$, such
  as $G = \mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$ with $p = 2$, $q = 3$, one has
  $|G| = 6$, $|K(G)| = 6 > 1$, and unique central subgroups of orders $2$ and $3$, whereas
  $\Delta(G)$ is the complete graph on $5$ vertices and therefore has diameter $1 \neq 2$
  (`counterexample_cyclic_pqGroup_zmod_six`). Adding `¬ IsCyclic G` yields the exact
  characterizations `diam_enhancedPowerGraph_eq_two_iff_unique_central_prime_subgroup` and
  `diam_enhancedPowerGraph_eq_two_iff_one_lt_card_K`, while
  `one_lt_card_K_iff_isCyclic_or_diam_eq_two` captures all finite $\{p, q\}$-groups
  unconditionally.
-/

public section

namespace Papers.arxiv_2402_06157

/-! ### 1. Cyclic Subgroup Helpers and Prime-Order Adjacency -/

private lemma eq_of_le_isCyclic_of_natCard_eq {G : Type*} [Group G] [Finite G]
    {C A B : Subgroup G} (hC : IsCyclic C) (hAC : A ≤ C) (hBC : B ≤ C)
    (hcard : Nat.card A = Nat.card B) : A = B := by
  have hsub : A.subgroupOf C = B.subgroupOf C := by
    rw [IsCyclic.subgroup_eq_iff_card_eq,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAC).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBC).toEquiv, hcard]
  have hmap := congrArg (Subgroup.map C.subtype) hsub
  rwa [Subgroup.map_subgroupOf_eq_of_le hAC, Subgroup.map_subgroupOf_eq_of_le hBC] at hmap

private lemma exists_zpowers_eq_and_orderOf_eq_of_natCard_eq_prime {G : Type*} [Group G]
    {H : Subgroup G} {p : ℕ} (hp : p.Prime) (hH : Nat.card H = p) :
    ∃ x : G, H = Subgroup.zpowers x ∧ orderOf x = p ∧ x ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic H := isCyclic_of_prime_card hH
  obtain ⟨⟨x, hxH⟩, hgen⟩ := IsCyclic.exists_generator (α := H)
  have hHx : H = Subgroup.zpowers x := by
    refine le_antisymm (fun g hg ↦ ?_) (Subgroup.zpowers_le.mpr hxH)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨g, hg⟩)
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
  have hord : orderOf x = p := by
    rw [← Nat.card_zpowers, ← hHx, hH]
  have hne : x ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hord
    exact hp.ne_one hord.symm
  exact ⟨x, hHx, hord, hne⟩

private lemma exists_subgroup_card_eq_prime_of_dvd {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card H) :
    ∃ Z : Subgroup G, Nat.card Z = p ∧ Z ≤ H := by
  have hdvd1 : p ^ 1 ∣ Nat.card H := by simpa using hdvd
  obtain ⟨Z, hZcard, hZH⟩ := Sylow.exists_subgroup_card_pow_prime_le hp H hdvd1
  exact ⟨Z, by simpa using hZcard, hZH⟩

private lemma le_zpowers_of_isCyclic_closure_of_natCard_eq_of_dvd {G : Type*} [Group G]
    [Finite G] {a b : G} (hcyc : IsCyclic (Subgroup.closure ({a, b} : Set G)))
    {P : Subgroup G} {p : ℕ} (hp : p.Prime) (hPcard : Nat.card P = p)
    (hPa : P ≤ Subgroup.zpowers a) (hb : p ∣ orderOf b) :
    P ≤ Subgroup.zpowers b := by
  obtain ⟨Z₀, hZ₀card, hZ₀le⟩ :=
    exists_subgroup_card_eq_prime_of_dvd hp (H := Subgroup.zpowers b)
      (by rw [Nat.card_zpowers]; exact hb)
  let C := Subgroup.closure ({a, b} : Set G)
  have haC : Subgroup.zpowers a ≤ C :=
    Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert a {b}))
  have hbC : Subgroup.zpowers b ≤ C :=
    Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert_of_mem a rfl))
  have hPC : P ≤ C := hPa.trans haC
  have hZ₀C : Z₀ ≤ C := hZ₀le.trans hbC
  have heq : P = Z₀ := eq_of_le_isCyclic_of_natCard_eq hcyc hPC hZ₀C (hPcard.trans hZ₀card.symm)
  exact heq ▸ hZ₀le

private lemma eq_of_adj_adj_of_natCard_eq_of_dvd {G : Type*} [Group G] [Finite G]
    {u v w : {g : G // g ≠ 1}} (huv : (enhancedPowerGraph G).Adj u v)
    (hvw : (enhancedPowerGraph G).Adj v w) {P₁ P₂ : Subgroup G} {p : ℕ} (hp : p.Prime)
    (hP₁ : Nat.card P₁ = p) (hP₂ : Nat.card P₂ = p)
    (hP₁u : P₁ ≤ Subgroup.zpowers (u : G)) (hP₂w : P₂ ≤ Subgroup.zpowers (w : G))
    (hv : p ∣ orderOf (v : G)) : P₁ = P₂ := by
  have huv_cyc : IsCyclic (Subgroup.closure ({(u : G), (v : G)} : Set G)) :=
    (enhancedPowerGraph_adj.mp huv).2
  have hvw_cyc : IsCyclic (Subgroup.closure ({(w : G), (v : G)} : Set G)) :=
    (enhancedPowerGraph_adj.mp hvw.symm).2
  have hP₁v : P₁ ≤ Subgroup.zpowers (v : G) :=
    le_zpowers_of_isCyclic_closure_of_natCard_eq_of_dvd huv_cyc hp hP₁ hP₁u hv
  have hP₂v : P₂ ≤ Subgroup.zpowers (v : G) :=
    le_zpowers_of_isCyclic_closure_of_natCard_eq_of_dvd hvw_cyc hp hP₂ hP₂w hv
  have hcyc_v : IsCyclic (Subgroup.zpowers (v : G)) := inferInstance
  exact eq_of_le_isCyclic_of_natCard_eq hcyc_v hP₁v hP₂v (hP₁.trans hP₂.symm)

private lemma mem_zpowers_mul_left_of_commute_of_coprime {G : Type*} [Group G]
    {a b : G} (hcomm : Commute a b)
    (hcop : (orderOf a).Coprime (orderOf b)) : a ∈ Subgroup.zpowers (a * b) := by
  have hpow : (a * b) ^ orderOf b = a ^ orderOf b := by
    rw [hcomm.mul_pow, pow_orderOf_eq_one, mul_one]
  have hgcd := Nat.gcd_eq_gcd_ab (orderOf b) (orderOf a)
  rw [hcop.symm.gcd_eq_one] at hgcd
  refine Subgroup.mem_zpowers_iff.mpr ⟨(orderOf b : ℤ) * (orderOf b).gcdA (orderOf a), ?_⟩
  rw [zpow_mul, zpow_natCast, hpow, ← zpow_natCast, ← zpow_mul]
  calc
    a ^ ((orderOf b : ℤ) * (orderOf b).gcdA (orderOf a))
        = a ^ ((orderOf b : ℤ) * (orderOf b).gcdA (orderOf a)) *
            (a ^ (orderOf a : ℤ)) ^ ((orderOf b).gcdB (orderOf a)) := by
          rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
    _ = a ^ ((orderOf b : ℤ) * (orderOf b).gcdA (orderOf a) +
            (orderOf a : ℤ) * (orderOf b).gcdB (orderOf a)) := by
          rw [← zpow_mul, ← zpow_add]
    _ = a ^ (1 : ℤ) := by rw [← hgcd, Nat.cast_one]
    _ = a := zpow_one a

private lemma mul_helpers_of_commute_prime_orders {G : Type*} [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {x y : G}
    (hx : orderOf x = p) (hy : orderOf y = q) (hcomm : Commute x y) :
    x * y ≠ 1 ∧ orderOf (x * y) = p * q ∧
      Subgroup.zpowers x ≤ Subgroup.zpowers (x * y) ∧
      Subgroup.zpowers y ≤ Subgroup.zpowers (x * y) := by
  have hcop : (orderOf x).Coprime (orderOf y) := by
    rw [hx, hy]
    exact (Nat.coprime_primes hp hq).mpr hpq
  have hord : orderOf (x * y) = p * q := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx, hy]
  have hne : x * y ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hord
    have hgt : 1 < p * q := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hq.pos)
    omega
  have hx_mem : x ∈ Subgroup.zpowers (x * y) :=
    mem_zpowers_mul_left_of_commute_of_coprime hcomm hcop
  have hy_mem : y ∈ Subgroup.zpowers (x * y) := by
    rw [hcomm.eq]
    exact mem_zpowers_mul_left_of_commute_of_coprime hcomm.symm hcop.symm
  exact ⟨hne, hord, Subgroup.zpowers_le.mpr hx_mem, Subgroup.zpowers_le.mpr hy_mem⟩

private lemma prime_dvd_orderOf_other_of_not_dvd {G : Type*} [Group G] {p q : ℕ}
    (hG : IsPiGroup ({p, q} : Set ℕ) G) {z : G} (hz : z ≠ 1) (hndvd : ¬ p ∣ orderOf z) :
    q ∣ orderOf z := by
  have h1 : orderOf z ≠ 1 := mt orderOf_eq_one_iff.mp hz
  let r := (orderOf z).minFac
  have hr : r.Prime := Nat.minFac_prime h1
  have hr_dvd : r ∣ orderOf z := Nat.minFac_dvd (orderOf z)
  have hmem := hG.mem_of_prime_dvd_orderOf hr hr_dvd
  rcases Set.mem_insert_iff.mp hmem with rfl | hrq
  · exact absurd hr_dvd hndvd
  · rwa [Set.mem_singleton_iff.mp hrq] at hr_dvd

/-- In a finite $\{p, q\}$-group $G$ whose enhanced power graph has diameter $2$, every vertex
of order $p$ is adjacent to every vertex of order $q$. -/
theorem adj_of_orderOf_eq_prime_of_diam_eq_two {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : IsPiGroup ({p, q} : Set ℕ) G)
    (hd : (enhancedPowerGraph G).diam = 2) {x y : {g : G // g ≠ 1}}
    (hx : orderOf (x : G) = p) (hy : orderOf (y : G) = q) :
    (enhancedPowerGraph G).Adj x y := by
  have hne : x ≠ y := fun hxy ↦
    hpq (hx.symm.trans ((congrArg (fun u : {g : G // g ≠ 1} ↦ orderOf (u : G)) hxy).trans hy))
  rcases eq_or_adj_or_exists_adj_adj_of_diam_eq_two hd x y with rfl | hadj | ⟨z, hxz, hzy⟩
  · exact absurd rfl hne
  · exact hadj
  · have hz1 : orderOf (z : G) ≠ 1 := mt orderOf_eq_one_iff.mp z.2
    let r := (orderOf (z : G)).minFac
    have hr : r.Prime := Nat.minFac_prime hz1
    have hr_dvd : r ∣ orderOf (z : G) := Nat.minFac_dvd (orderOf (z : G))
    rcases Set.mem_insert_iff.mp (hG.mem_of_prime_dvd_orderOf hr hr_dvd) with hrp | hrq
    · have hp_dvd : p ∣ orderOf (z : G) := hrp ▸ hr_dvd
      have hxz_cyc : IsCyclic (Subgroup.closure ({(x : G), (z : G)} : Set G)) :=
        (enhancedPowerGraph_adj.mp hxz).2
      have hx_mem : (x : G) ∈ Subgroup.zpowers (z : G) := by
        have hle : Subgroup.zpowers (x : G) ≤ Subgroup.zpowers (z : G) :=
          le_zpowers_of_isCyclic_closure_of_natCard_eq_of_dvd hxz_cyc hp
            (by rw [Nat.card_zpowers, hx]) le_rfl hp_dvd
        exact hle (Subgroup.mem_zpowers (x : G))
      have hsub : Subgroup.closure ({(x : G), (y : G)} : Set G) ≤
          Subgroup.closure ({(z : G), (y : G)} : Set G) := by
        rw [Subgroup.closure_le]
        rintro g (rfl | hgy)
        · exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert (z : G) _)) hx_mem
        · rw [Set.mem_singleton_iff.mp hgy]
          exact Subgroup.subset_closure (Set.mem_insert_of_mem (z : G) rfl)
      have hzy_cyc : IsCyclic (Subgroup.closure ({(z : G), (y : G)} : Set G)) :=
        (enhancedPowerGraph_adj.mp hzy).2
      exact enhancedPowerGraph_adj.mpr ⟨hne, Subgroup.isCyclic_of_le hsub⟩
    · have hq_dvd : q ∣ orderOf (z : G) := (Set.mem_singleton_iff.mp hrq) ▸ hr_dvd
      have hyz_cyc : IsCyclic (Subgroup.closure ({(y : G), (z : G)} : Set G)) :=
        (enhancedPowerGraph_adj.mp hzy.symm).2
      have hy_mem : (y : G) ∈ Subgroup.zpowers (z : G) := by
        have hle : Subgroup.zpowers (y : G) ≤ Subgroup.zpowers (z : G) :=
          le_zpowers_of_isCyclic_closure_of_natCard_eq_of_dvd hyz_cyc hq
            (by rw [Nat.card_zpowers, hy]) le_rfl hq_dvd
        exact hle (Subgroup.mem_zpowers (y : G))
      have hsub : Subgroup.closure ({(x : G), (y : G)} : Set G) ≤
          Subgroup.closure ({(x : G), (z : G)} : Set G) := by
        rw [Subgroup.closure_le]
        rintro g (rfl | hgy)
        · exact Subgroup.subset_closure (Set.mem_insert (x : G) _)
        · rw [Set.mem_singleton_iff.mp hgy]
          exact Subgroup.zpowers_le.mpr
            (Subgroup.subset_closure (Set.mem_insert_of_mem (x : G) rfl)) hy_mem
      have hxz_cyc : IsCyclic (Subgroup.closure ({(x : G), (z : G)} : Set G)) :=
        (enhancedPowerGraph_adj.mp hxz).2
      exact enhancedPowerGraph_adj.mpr ⟨hne, Subgroup.isCyclic_of_le hsub⟩

/-- In a finite $\{p, q\}$-group $G$ whose enhanced power graph has diameter $2$, any element $x$
of order $p$ and any element $y$ of order $q$ generate a cyclic subgroup $\langle x, y \rangle$. -/
theorem isCyclic_closure_of_orderOf_eq_prime_of_diam_eq_two {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : IsPiGroup ({p, q} : Set ℕ) G)
    (hd : (enhancedPowerGraph G).diam = 2) {x y : G} (hx : orderOf x = p) (hy : orderOf y = q) :
    IsCyclic (Subgroup.closure ({x, y} : Set G)) := by
  have hx1 : x ≠ 1 := fun h ↦ hp.ne_one (by rw [← hx, h, orderOf_one])
  have hy1 : y ≠ 1 := fun h ↦ hq.ne_one (by rw [← hy, h, orderOf_one])
  exact (enhancedPowerGraph_adj.mp
    (adj_of_orderOf_eq_prime_of_diam_eq_two hp hq hpq hG hd
      (x := ⟨x, hx1⟩) (y := ⟨y, hy1⟩) hx hy)).2

/-- In a finite $\{p, q\}$-group $G$ whose enhanced power graph has diameter $2$, every element
of order $p$ commutes with every element of order $q$. -/
theorem commute_of_orderOf_eq_prime_of_diam_eq_two {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : IsPiGroup ({p, q} : Set ℕ) G)
    (hd : (enhancedPowerGraph G).diam = 2) {x y : G} (hx : orderOf x = p) (hy : orderOf y = q) :
    Commute x y := by
  have hcyc := isCyclic_closure_of_orderOf_eq_prime_of_diam_eq_two hp hq hpq hG hd hx hy
  let _ : IsMulCommutative (Subgroup.closure ({x, y} : Set G)) := IsCyclic.isMulCommutative
  have hcomm := mul_comm'
    (⟨x, Subgroup.subset_closure (Set.mem_insert x {y})⟩ : Subgroup.closure ({x, y} : Set G))
    (⟨y, Subgroup.subset_closure (Set.mem_insert_of_mem x rfl)⟩ : Subgroup.closure ({x, y} : Set G))
  exact congrArg Subtype.val hcomm

/-! ### 2. Characterization of Diameter-2 $\{p, q\}$-Groups and Universal Vertices -/

private lemma unique_central_prime_subgroup_of_isPGroup_of_diam_eq_two {G : Type*} [Group G]
    [Finite G] {r : ℕ} (hr : r.Prime) (hGr : IsPGroup r G)
    (hd : (enhancedPowerGraph G).diam = 2) :
    (∃! R : Subgroup G, Nat.card R = r) ∧
      ∀ R : Subgroup G, Nat.card R = r → R ≤ Subgroup.center G := by
  have : Fact r.Prime := ⟨hr⟩
  have hnt_vert : Nontrivial {g : G // g ≠ 1} :=
    SimpleGraph.nontrivial_of_diam_ne_zero (by rw [hd]; decide)
  obtain ⟨u⟩ := (inferInstance : Nonempty {g : G // g ≠ 1})
  have hnt : Nontrivial G := ⟨⟨u.1, 1, u.2⟩⟩
  obtain ⟨Z₀, hZ₀_le, _, hZ₀_card⟩ :=
    hGr.exists_le_inf_center_card_eq_prime (N := ⊤) top_ne_bot
  have hZ₀_cent : Z₀ ≤ Subgroup.center G := hZ₀_le.trans inf_le_right
  have hall_eq : ∀ R₁ R₂ : Subgroup G, Nat.card R₁ = r → Nat.card R₂ = r → R₁ = R₂ := by
    intro R₁ R₂ hR₁ hR₂
    obtain ⟨y₁, hy₁_eq, hy₁_ord, hy₁_ne⟩ :=
      exists_zpowers_eq_and_orderOf_eq_of_natCard_eq_prime hr hR₁
    obtain ⟨y₂, hy₂_eq, hy₂_ord, hy₂_ne⟩ :=
      exists_zpowers_eq_and_orderOf_eq_of_natCard_eq_prime hr hR₂
    rcases eq_or_adj_or_exists_adj_adj_of_diam_eq_two hd ⟨y₁, hy₁_ne⟩ ⟨y₂, hy₂_ne⟩ with
      heq | hadj | ⟨z, hy₁z, hzy₂⟩
    · rw [hy₁_eq, hy₂_eq, show y₁ = y₂ from congrArg Subtype.val heq]
    · have hcyc := (enhancedPowerGraph_adj.mp hadj).2
      exact eq_of_le_isCyclic_of_natCard_eq hcyc
        (hy₁_eq ▸ Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert y₁ _)))
        (hy₂_eq ▸ Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert_of_mem y₁ rfl)))
        (hR₁.trans hR₂.symm)
    · obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hGr (z : G)
      have hz_dvd : r ∣ orderOf (z : G) := by
        rw [hk]
        cases k with
        | zero =>
          exfalso
          apply z.2
          exact orderOf_eq_one_iff.mp (by rw [hk, pow_zero])
        | succ m => exact dvd_pow_self r (Nat.succ_ne_zero m)
      exact eq_of_adj_adj_of_natCard_eq_of_dvd hy₁z hzy₂ hr hR₁ hR₂
        (hy₁_eq ▸ le_rfl) (hy₂_eq ▸ le_rfl) hz_dvd
  refine ⟨⟨Z₀, hZ₀_card, fun R hR ↦ hall_eq R Z₀ hR hZ₀_card⟩, fun R hR ↦ ?_⟩
  exact (hall_eq R Z₀ hR hZ₀_card).symm ▸ hZ₀_cent

private lemma existsUnique_card_prime_or_existsUnique_card_prime_of_dvd {G : Type*} [Group G]
    [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : IsPiGroup ({p, q} : Set ℕ) G) (hd : (enhancedPowerGraph G).diam = 2)
    (hp_dvd : p ∣ Nat.card G) (hq_dvd : q ∣ Nat.card G) :
    (∃! P : Subgroup G, Nat.card P = p) ∨ (∃! Q : Subgroup G, Nat.card Q = q) := by
  by_cases hP_uniq : ∀ P₁ P₂ : Subgroup G, Nat.card P₁ = p → Nat.card P₂ = p → P₁ = P₂
  · obtain ⟨P₀, hP₀_card, _⟩ := exists_subgroup_card_eq_prime_of_dvd hp (H := ⊤)
      (by simpa using hp_dvd)
    exact Or.inl ⟨P₀, hP₀_card, fun P hP ↦ hP_uniq P P₀ hP hP₀_card⟩
  · push Not at hP_uniq
    obtain ⟨P₁, P₂, hP₁, hP₂, hPne⟩ := hP_uniq
    obtain ⟨x₁, hx₁_eq, hx₁_ord, hx₁_ne⟩ :=
      exists_zpowers_eq_and_orderOf_eq_of_natCard_eq_prime hp hP₁
    obtain ⟨x₂, hx₂_eq, hx₂_ord, hx₂_ne⟩ :=
      exists_zpowers_eq_and_orderOf_eq_of_natCard_eq_prime hp hP₂
    obtain ⟨Q₀, hQ₀_card, _⟩ := exists_subgroup_card_eq_prime_of_dvd hq (H := ⊤)
      (by simpa using hq_dvd)
    refine Or.inr ⟨Q₀, hQ₀_card, fun Q hQ ↦ ?_⟩
    obtain ⟨y, hy_eq, hy_ord, _⟩ :=
      exists_zpowers_eq_and_orderOf_eq_of_natCard_eq_prime hq hQ
    obtain ⟨w, hw_eq, hw_ord, _⟩ :=
      exists_zpowers_eq_and_orderOf_eq_of_natCard_eq_prime hq hQ₀_card
    have hcomm₁ : Commute x₁ y :=
      commute_of_orderOf_eq_prime_of_diam_eq_two hp hq hpq hG hd hx₁_ord hy_ord
    have hcomm₂ : Commute x₂ w :=
      commute_of_orderOf_eq_prime_of_diam_eq_two hp hq hpq hG hd hx₂_ord hw_ord
    obtain ⟨hxy_ne, _, hx₁_le, hy_le⟩ :=
      mul_helpers_of_commute_prime_orders hp hq hpq hx₁_ord hy_ord hcomm₁
    obtain ⟨hxw_ne, _, hx₂_le, hw_le⟩ :=
      mul_helpers_of_commute_prime_orders hp hq hpq hx₂_ord hw_ord hcomm₂
    have hP₁_le : P₁ ≤ Subgroup.zpowers (x₁ * y) := hx₁_eq ▸ hx₁_le
    have hP₂_le : P₂ ≤ Subgroup.zpowers (x₂ * w) := hx₂_eq ▸ hx₂_le
    have hQ_le : Q ≤ Subgroup.zpowers (x₁ * y) := hy_eq ▸ hy_le
    have hQ₀_le : Q₀ ≤ Subgroup.zpowers (x₂ * w) := hw_eq ▸ hw_le
    have hne_prod : (⟨x₁ * y, hxy_ne⟩ : {g : G // g ≠ 1}) ≠ ⟨x₂ * w, hxw_ne⟩ := by
      intro heq
      have hval : x₁ * y = x₂ * w := congrArg Subtype.val heq
      have hP₂_le' : P₂ ≤ Subgroup.zpowers (x₁ * y) := hval ▸ hP₂_le
      exact hPne (eq_of_le_isCyclic_of_natCard_eq inferInstance hP₁_le hP₂_le' (hP₁.trans hP₂.symm))
    have hnadj_prod :
        ¬ (enhancedPowerGraph G).Adj ⟨x₁ * y, hxy_ne⟩ ⟨x₂ * w, hxw_ne⟩ := by
      intro hadj
      have hcyc := (enhancedPowerGraph_adj.mp hadj).2
      have h1 : P₁ ≤ Subgroup.closure ({x₁ * y, x₂ * w} : Set G) :=
        hP₁_le.trans (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert _ _)))
      have h2 : P₂ ≤ Subgroup.closure ({x₁ * y, x₂ * w} : Set G) :=
        hP₂_le.trans (Subgroup.zpowers_le.mpr
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)))
      exact hPne (eq_of_le_isCyclic_of_natCard_eq hcyc h1 h2 (hP₁.trans hP₂.symm))
    rcases eq_or_adj_or_exists_adj_adj_of_diam_eq_two hd ⟨x₁ * y, hxy_ne⟩ ⟨x₂ * w, hxw_ne⟩ with
      heq | hadj | ⟨z, hz₁, hz₂⟩
    · exact absurd heq hne_prod
    · exact absurd hadj hnadj_prod
    · have hndvd_p : ¬ p ∣ orderOf (z : G) := fun hpz ↦
        hPne (eq_of_adj_adj_of_natCard_eq_of_dvd hz₁ hz₂ hp hP₁ hP₂ hP₁_le hP₂_le hpz)
      have hq_dvd_z : q ∣ orderOf (z : G) :=
        prime_dvd_orderOf_other_of_not_dvd hG z.2 hndvd_p
      exact eq_of_adj_adj_of_natCard_eq_of_dvd hz₁ hz₂ hq hQ hQ₀_card hQ_le hQ₀_le hq_dvd_z

private lemma normal_of_forall_natCard_eq {G : Type*} [Group G] {P : Subgroup G} {p : ℕ}
    (hP : Nat.card P = p) (huniq : ∀ H : Subgroup G, Nat.card H = p → H = P) : P.Normal where
  conj_mem x hx g := by
    have hcard : Nat.card (P.map (MulAut.conj g).toMonoidHom) = p := by
      rw [Nat.card_congr (P.equivMapOfInjective _ (MulAut.conj g).injective).symm.toEquiv, hP]
    exact (huniq _ hcard) ▸ Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom hx

private lemma lt_of_not_le_center_of_uniq_card_prime {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hG : IsPiGroup ({p, q} : Set ℕ) G)
    {P : Subgroup G} (hPcard : Nat.card P = p)
    (huniq : ∀ H : Subgroup G, Nat.card H = p → H = P)
    (hnot_cent : ¬ P ≤ Subgroup.center G) : q < p := by
  have : Fact p.Prime := ⟨hp⟩
  have : P.Normal := normal_of_forall_natCard_eq hPcard huniq
  have : IsCyclic P := isCyclic_of_prime_card hPcard
  let φ : G →* MulAut P := MulAut.conjNormal (H := P)
  have hnot_sub : ∃ g : G, φ g ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hnot_cent
    intro a ha
    rw [Subgroup.mem_center_iff]
    intro g
    have hga : φ g ⟨a, ha⟩ = ⟨a, ha⟩ := by rw [hall g, MulAut.one_apply]
    have hga' : g * a * g⁻¹ = a := by
      simpa [φ, MulAut.conjNormal_apply] using congrArg Subtype.val hga
    exact mul_inv_eq_iff_eq_mul.mp hga'
  obtain ⟨g, hgne⟩ := hnot_sub
  have hnt : Nontrivial φ.range :=
    ⟨⟨⟨φ g, ⟨g, rfl⟩⟩, 1, fun heq ↦ hgne (congrArg Subtype.val heq)⟩⟩
  have h1_lt : 1 < Nat.card φ.range := Finite.one_lt_card
  have hrange_pi : IsPiGroup ({p, q} : Set ℕ) φ.range :=
    hG.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  let r := (Nat.card φ.range).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ Nat.card φ.range := Nat.minFac_dvd (Nat.card φ.range)
  have hr_mem : r ∈ ({p, q} : Set ℕ) :=
    isPiGroup_iff_prime_dvd_card.mp hrange_pi r hr hr_dvd
  have hdvd_aut : Nat.card φ.range ∣ p - 1 := by
    have h1 : Nat.card φ.range ∣ Nat.card (MulAut P) := Subgroup.card_subgroup_dvd_card φ.range
    rwa [IsCyclic.card_mulAut P, hPcard, Nat.totient_prime hp] at h1
  have hr_dvd_pred : r ∣ p - 1 := hr_dvd.trans hdvd_aut
  have hp_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hndvd_p : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt hp_pos (Nat.sub_lt hp.pos Nat.one_pos)
  have hrq : r = q := by
    rcases Set.mem_insert_iff.mp hr_mem with hrp | hrq
    · exfalso
      exact hndvd_p (hrp ▸ hr_dvd_pred)
    · exact Set.mem_singleton_iff.mp hrq
  have hq_dvd_pred : q ∣ p - 1 := hrq ▸ hr_dvd_pred
  have hq_le : q ≤ p - 1 := Nat.le_of_dvd hp_pos hq_dvd_pred
  omega

private lemma unique_central_of_existsUnique_card_prime {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : IsPiGroup ({p, q} : Set ℕ) G) (hd : (enhancedPowerGraph G).diam = 2)
    (huniqP : ∃! P : Subgroup G, Nat.card P = p) :
    ((∃! P : Subgroup G, Nat.card P = p) ∧
      ∀ P : Subgroup G, Nat.card P = p → P ≤ Subgroup.center G) ∨
    ((∃! Q : Subgroup G, Nat.card Q = q) ∧
      ∀ Q : Subgroup G, Nat.card Q = q → Q ≤ Subgroup.center G) := by
  obtain ⟨P, hPcard, hPuniq⟩ := huniqP
  by_cases hPcent : P ≤ Subgroup.center G
  · exact Or.inl ⟨⟨P, hPcard, hPuniq⟩, fun P' hP' ↦ (hPuniq P' hP').symm ▸ hPcent⟩
  · obtain ⟨x, hx_eq, hx_ord, hx_ne⟩ :=
      exists_zpowers_eq_and_orderOf_eq_of_natCard_eq_prime hp hPcard
    have hnot_comm : ∃ g : G, ¬ Commute x g := by
      by_contra hall
      push Not at hall
      apply hPcent
      rw [hx_eq, Subgroup.zpowers_le, Subgroup.mem_center_iff]
      intro g
      exact (hall g).eq.symm
    obtain ⟨g, hng⟩ := hnot_comm
    have hg_ne : g ≠ 1 := fun h1 ↦ hng (h1 ▸ Commute.one_right x)
    have hndvd_pg : ¬ p ∣ orderOf g := by
      intro hpg
      obtain ⟨Z₀, hZ₀card, hZ₀le⟩ :=
        exists_subgroup_card_eq_prime_of_dvd hp (H := Subgroup.zpowers g)
          (by rw [Nat.card_zpowers]; exact hpg)
      have hZ₀_eq : Z₀ = P := hPuniq Z₀ hZ₀card
      have hxg : x ∈ Subgroup.zpowers g := hZ₀le (hZ₀_eq ▸ hx_eq ▸ Subgroup.mem_zpowers x)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hxg
      exact hng (hk ▸ (Commute.refl g).zpow_left k)
    have hqg : q ∣ orderOf g := prime_dvd_orderOf_other_of_not_dvd hG hg_ne hndvd_pg
    obtain ⟨Q, hQcard, hQle⟩ :=
      exists_subgroup_card_eq_prime_of_dvd hq (H := Subgroup.zpowers g)
        (by rw [Nat.card_zpowers]; exact hqg)
    have hQuniq : ∀ Q₀ : Subgroup G, Nat.card Q₀ = q → Q₀ = Q := by
      intro Q₀ hQ₀card
      obtain ⟨y, hy_eq, hy_ord, _⟩ :=
        exists_zpowers_eq_and_orderOf_eq_of_natCard_eq_prime hq hQ₀card
      have hcomm : Commute x y :=
        commute_of_orderOf_eq_prime_of_diam_eq_two hp hq hpq hG hd hx_ord hy_ord
      obtain ⟨hxy_ne, hxy_ord, hx_le, hy_le⟩ :=
        mul_helpers_of_commute_prime_orders hp hq hpq hx_ord hy_ord hcomm
      have hne_xyg : (⟨x * y, hxy_ne⟩ : {u : G // u ≠ 1}) ≠ ⟨g, hg_ne⟩ := by
        intro heq
        have hval : x * y = g := congrArg Subtype.val heq
        apply hndvd_pg
        rw [← hval, hxy_ord]
        exact dvd_mul_right p q
      have hnadj_xyg : ¬ (enhancedPowerGraph G).Adj ⟨x * y, hxy_ne⟩ ⟨g, hg_ne⟩ := by
        intro hadj
        have hcyc := (enhancedPowerGraph_adj.mp hadj).2
        let _ : IsMulCommutative (Subgroup.closure ({x * y, g} : Set G)) :=
          IsCyclic.isMulCommutative
        have hx_cl : x ∈ Subgroup.closure ({x * y, g} : Set G) :=
          (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert (x * y) _)))
            (hx_le (Subgroup.mem_zpowers x))
        have hg_cl : g ∈ Subgroup.closure ({x * y, g} : Set G) :=
          Subgroup.subset_closure (Set.mem_insert_of_mem (x * y) rfl)
        exact hng (congrArg Subtype.val
          (mul_comm' (⟨x, hx_cl⟩ : Subgroup.closure ({x * y, g} : Set G)) ⟨g, hg_cl⟩))
      rcases eq_or_adj_or_exists_adj_adj_of_diam_eq_two hd ⟨x * y, hxy_ne⟩ ⟨g, hg_ne⟩ with
        heq | hadj | ⟨h, hxyh, hhg⟩
      · exact absurd heq hne_xyg
      · exact absurd hadj hnadj_xyg
      · have hndvd_ph : ¬ p ∣ orderOf (h : G) := by
          intro hph
          obtain ⟨Z_p, hZ_p_card, hZ_p_le⟩ :=
            exists_subgroup_card_eq_prime_of_dvd hp (H := Subgroup.zpowers (h : G))
              (by rw [Nat.card_zpowers]; exact hph)
          have hZ_p_eq : Z_p = P := hPuniq Z_p hZ_p_card
          have hhg_cyc : IsCyclic (Subgroup.closure ({(h : G), g} : Set G)) :=
            (enhancedPowerGraph_adj.mp hhg).2
          let _ : IsMulCommutative (Subgroup.closure ({(h : G), g} : Set G)) :=
            IsCyclic.isMulCommutative
          have hx_cl : x ∈ Subgroup.closure ({(h : G), g} : Set G) := by
            have hmem_h : x ∈ Subgroup.zpowers (h : G) :=
              hZ_p_le (hZ_p_eq ▸ hx_eq ▸ Subgroup.mem_zpowers x)
            exact (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert (h : G) _)))
              hmem_h
          have hg_cl : g ∈ Subgroup.closure ({(h : G), g} : Set G) :=
            Subgroup.subset_closure (Set.mem_insert_of_mem (h : G) rfl)
          exact hng (congrArg Subtype.val
            (mul_comm' (⟨x, hx_cl⟩ : Subgroup.closure ({(h : G), g} : Set G)) ⟨g, hg_cl⟩))
        have hqh : q ∣ orderOf (h : G) := prime_dvd_orderOf_other_of_not_dvd hG h.2 hndvd_ph
        exact eq_of_adj_adj_of_natCard_eq_of_dvd hxyh hhg hq hQ₀card hQcard
          (hy_eq ▸ hy_le) hQle hqh
    have hq_lt_p : q < p := lt_of_not_le_center_of_uniq_card_prime hp hG hPcard hPuniq hPcent
    have hQcent : Q ≤ Subgroup.center G := by
      by_contra hnotQ
      have hG' : IsPiGroup ({q, p} : Set ℕ) G := by rwa [Set.pair_comm]
      have hp_lt_q : p < q := lt_of_not_le_center_of_uniq_card_prime hq hG' hQcard hQuniq hnotQ
      omega
    exact Or.inr ⟨⟨Q, hQcard, hQuniq⟩, fun Q' hQ' ↦ (hQuniq Q' hQ').symm ▸ hQcent⟩

/-- **Unconditional forward diameter-$2$ characterization**: if $G$ is a finite $\{p, q\}$-group
whose enhanced power graph has diameter $2$, then $G$ possesses either a unique subgroup of order
$p$ or a unique subgroup of order $q$, and that subgroup is central in $G$. -/
theorem unique_central_prime_subgroup_of_diam_enhancedPowerGraph_eq_two
    {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : IsPiGroup ({p, q} : Set ℕ) G) (hd : (enhancedPowerGraph G).diam = 2) :
    ((∃! P : Subgroup G, Nat.card P = p) ∧
      ∀ P : Subgroup G, Nat.card P = p → P ≤ Subgroup.center G) ∨
    ((∃! Q : Subgroup G, Nat.card Q = q) ∧
      ∀ Q : Subgroup G, Nat.card Q = q → Q ≤ Subgroup.center G) := by
  by_cases hp_dvd : p ∣ Nat.card G
  · by_cases hq_dvd : q ∣ Nat.card G
    · rcases existsUnique_card_prime_or_existsUnique_card_prime_of_dvd
          hp hq hpq hG hd hp_dvd hq_dvd with huniqP | huniqQ
      · exact unique_central_of_existsUnique_card_prime hp hq hpq hG hd huniqP
      · have hG' : IsPiGroup ({q, p} : Set ℕ) G := by rwa [Set.pair_comm]
        exact (unique_central_of_existsUnique_card_prime hq hp hpq.symm hG' hd huniqQ).symm
    · have : Fact p.Prime := ⟨hp⟩
      have hGp : IsPGroup p G := isPiGroup_singleton_iff_isPGroup.mp <|
        isPiGroup_iff_prime_dvd_card.mpr fun r hr hrd ↦ by
          rcases Set.mem_insert_iff.mp (isPiGroup_iff_prime_dvd_card.mp hG r hr hrd) with
            rfl | hrq
          · exact Set.mem_singleton r
          · exact absurd ((Set.mem_singleton_iff.mp hrq) ▸ hrd) hq_dvd
      exact Or.inl (unique_central_prime_subgroup_of_isPGroup_of_diam_eq_two hp hGp hd)
  · have : Fact q.Prime := ⟨hq⟩
    have hGq : IsPGroup q G := isPiGroup_singleton_iff_isPGroup.mp <|
      isPiGroup_iff_prime_dvd_card.mpr fun r hr hrd ↦ by
        rcases Set.mem_insert_iff.mp (isPiGroup_iff_prime_dvd_card.mp hG r hr hrd) with
          rfl | hrq
        · exact absurd hrd hp_dvd
        · exact hrq
    exact Or.inr (unique_central_prime_subgroup_of_isPGroup_of_diam_eq_two hq hGq hd)

/-- **Sharp characterization of diameter $2$ for non-cyclic finite $\{p, q\}$-groups**: if $G$ is
a finite non-cyclic $\{p, q\}$-group (with $p \neq q$ prime), then $\mathrm{diam}(\Delta(G)) = 2$
if and only if $G$ has a unique subgroup of order $p$ or a unique subgroup of order $q$ and that
subgroup is central in $G$. -/
theorem diam_enhancedPowerGraph_eq_two_iff_unique_central_prime_subgroup
    {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : IsPiGroup ({p, q} : Set ℕ) G) (hnc : ¬ IsCyclic G) :
    (enhancedPowerGraph G).diam = 2 ↔
      ((∃! P : Subgroup G, Nat.card P = p) ∧
        ∀ P : Subgroup G, Nat.card P = p → P ≤ Subgroup.center G) ∨
      ((∃! Q : Subgroup G, Nat.card Q = q) ∧
        ∀ Q : Subgroup G, Nat.card Q = q → Q ≤ Subgroup.center G) := by
  refine ⟨unique_central_prime_subgroup_of_diam_enhancedPowerGraph_eq_two hp hq hpq hG, fun h ↦ ?_⟩
  have hK : 1 < Nat.card (K G) := by
    rcases h with hP | hQ
    · have hdvd : p ∣ Nat.card (K G) :=
        (existsUnique_subgroup_card_prime_and_le_center_iff_dvd_card_K hp).mp hP
      exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hdvd)
    · have hdvd : q ∣ Nat.card (K G) :=
        (existsUnique_subgroup_card_prime_and_le_center_iff_dvd_card_K hq).mp hQ
      exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd Nat.card_pos hdvd)
  exact diam_enhancedPowerGraph_eq_two_of_not_isCyclic_of_one_lt_card_K hnc hK

/-- **Unconditional forward implication for $K(G)$**: if $G$ is a finite $\{p, q\}$-group whose
enhanced power graph has diameter $2$, then $|K(G)| > 1$. -/
theorem one_lt_card_K_of_diam_enhancedPowerGraph_eq_two
    {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : IsPiGroup ({p, q} : Set ℕ) G) (hd : (enhancedPowerGraph G).diam = 2) :
    1 < Nat.card (K G) := by
  rcases unique_central_prime_subgroup_of_diam_enhancedPowerGraph_eq_two hp hq hpq hG hd with
    hP | hQ
  · have hdvd : p ∣ Nat.card (K G) :=
      (existsUnique_subgroup_card_prime_and_le_center_iff_dvd_card_K hp).mp hP
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hdvd)
  · have hdvd : q ∣ Nat.card (K G) :=
      (existsUnique_subgroup_card_prime_and_le_center_iff_dvd_card_K hq).mp hQ
    exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd Nat.card_pos hdvd)

/-- **Diameter-$2$ vs universal-vertex subgroup equivalence**: for a finite non-cyclic
$\{p, q\}$-group $G$ (with $p \neq q$ prime), $\mathrm{diam}(\Delta(G)) = 2$ if and only if
$|K(G)| > 1$. -/
theorem diam_enhancedPowerGraph_eq_two_iff_one_lt_card_K
    {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : IsPiGroup ({p, q} : Set ℕ) G) (hnc : ¬ IsCyclic G) :
    (enhancedPowerGraph G).diam = 2 ↔ 1 < Nat.card (K G) :=
  ⟨one_lt_card_K_of_diam_enhancedPowerGraph_eq_two hp hq hpq hG,
    diam_enhancedPowerGraph_eq_two_of_not_isCyclic_of_one_lt_card_K hnc⟩

/-- **Diameter-$2$ vs universal vertex existence**: for a finite non-cyclic $\{p, q\}$-group $G$
(with $p \neq q$ prime), $\mathrm{diam}(\Delta(G)) = 2$ if and only if `enhancedPowerGraph G`
possesses a universal vertex. -/
theorem diam_enhancedPowerGraph_eq_two_iff_exists_isUniversal
    {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : IsPiGroup ({p, q} : Set ℕ) G) (hnc : ¬ IsCyclic G) :
    (enhancedPowerGraph G).diam = 2 ↔
      ∃ x : {g : G // g ≠ 1}, (enhancedPowerGraph G).IsUniversal x := by
  rw [diam_enhancedPowerGraph_eq_two_iff_one_lt_card_K hp hq hpq hG hnc,
    Finite.one_lt_card_iff_nontrivial]
  refine ⟨fun hnt ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨⟨z, hzK⟩, hzne⟩ := exists_ne (1 : K G)
    have hzne' : z ≠ 1 := fun h ↦ hzne (Subtype.ext h)
    exact ⟨⟨z, hzne'⟩, isUniversal_enhancedPowerGraph_iff.mpr hzK⟩
  · exact ⟨⟨⟨(x : G), isUniversal_enhancedPowerGraph_iff.mp hx⟩, 1,
      fun h ↦ x.2 (congrArg Subtype.val h)⟩⟩

/-- **Unconditional dichotomy for all finite $\{p, q\}$-groups**: for any finite $\{p, q\}$-group
$G$ (with $p \neq q$ prime), $|K(G)| > 1$ if and only if either $G$ is nontrivial and cyclic or
$\mathrm{diam}(\Delta(G)) = 2$. -/
theorem one_lt_card_K_iff_isCyclic_or_diam_eq_two
    {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : IsPiGroup ({p, q} : Set ℕ) G) :
    1 < Nat.card (K G) ↔ (Nontrivial G ∧ IsCyclic G) ∨ (enhancedPowerGraph G).diam = 2 := by
  refine ⟨fun hK ↦ ?_, fun h ↦ ?_⟩
  · have hntK : Nontrivial (K G) := Finite.one_lt_card_iff_nontrivial.mp hK
    obtain ⟨x, hx⟩ := exists_ne (1 : K G)
    have hnt : Nontrivial G := ⟨⟨(x : G), 1, fun h ↦ hx (Subtype.ext h)⟩⟩
    by_cases hcyc : IsCyclic G
    · exact Or.inl ⟨hnt, hcyc⟩
    · exact Or.inr (diam_enhancedPowerGraph_eq_two_of_not_isCyclic_of_one_lt_card_K hcyc hK)
  · rcases h with ⟨hnt, hcyc⟩ | hd
    · rw [(K_eq_top_iff_isCyclic G).mpr hcyc, Subgroup.card_top]
      exact Finite.one_lt_card
    · exact one_lt_card_K_of_diam_enhancedPowerGraph_eq_two hp hq hpq hG hd

/-! ### 3. Cyclic Counterexample on `Multiplicative (ZMod 6)` and `QuaternionGroup 3` Witness -/

private lemma natCard_multiplicative_zmod_six : Nat.card (Multiplicative (ZMod 6)) = 6 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The cyclic group `Multiplicative (ZMod 6)` of order $6$ is a $\{2, 3\}$-group. -/
theorem isPiGroup_two_three_zmod_six :
    IsPiGroup ({2, 3} : Set ℕ) (Multiplicative (ZMod 6)) := by
  refine isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_
  rw [natCard_multiplicative_zmod_six] at hdvd
  have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  revert hp hdvd
  interval_cases p <;> decide

/-- $2$ divides $|\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})|$. -/
theorem two_dvd_natCard_zmod_six : 2 ∣ Nat.card (Multiplicative (ZMod 6)) := by
  rw [natCard_multiplicative_zmod_six]
  decide

/-- $3$ divides $|\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})|$. -/
theorem three_dvd_natCard_zmod_six : 3 ∣ Nat.card (Multiplicative (ZMod 6)) := by
  rw [natCard_multiplicative_zmod_six]
  decide

/-- For `Multiplicative (ZMod 6)`, $|K(\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z}))| = 6$. -/
theorem natCard_K_zmod_six : Nat.card (K (Multiplicative (ZMod 6))) = 6 := by
  rw [(K_eq_top_iff_isCyclic (Multiplicative (ZMod 6))).mpr inferInstance, Subgroup.card_top,
    natCard_multiplicative_zmod_six]

/-- For the cyclic group `Multiplicative (ZMod 6)`, `enhancedPowerGraph` is complete and has
diameter $1$. -/
theorem diam_enhancedPowerGraph_zmod_six :
    (enhancedPowerGraph (Multiplicative (ZMod 6))).diam = 1 := by
  have htop : enhancedPowerGraph (Multiplicative (ZMod 6)) = ⊤ :=
    (enhancedPowerGraph_eq_top_iff_isCyclic (Multiplicative (ZMod 6))).mpr inferInstance
  have hnt : Nontrivial {g : Multiplicative (ZMod 6) // g ≠ 1} := by
    refine ⟨⟨⟨Multiplicative.ofAdd 1, by decide⟩, ⟨Multiplicative.ofAdd 2, by decide⟩, ?_⟩⟩
    intro h
    exact absurd (congrArg Subtype.val h) (by decide)
  rw [htop, SimpleGraph.diam_top]

/-- **Counterexample to omitting non-cyclicity**: `Multiplicative (ZMod 6)` is a $\{2, 3\}$-group
whose order is divisible by both $2$ and $3$, satisfies $|K(G)| > 1$ and has a unique central
subgroup of order $2$ (and of order $3$), yet $\mathrm{diam}(\Delta(G)) \neq 2$. -/
theorem counterexample_cyclic_pqGroup_zmod_six :
    IsPiGroup ({2, 3} : Set ℕ) (Multiplicative (ZMod 6)) ∧
      2 ∣ Nat.card (Multiplicative (ZMod 6)) ∧
      3 ∣ Nat.card (Multiplicative (ZMod 6)) ∧
      1 < Nat.card (K (Multiplicative (ZMod 6))) ∧
      ((∃! P : Subgroup (Multiplicative (ZMod 6)), Nat.card P = 2) ∧
        ∀ P : Subgroup (Multiplicative (ZMod 6)),
          Nat.card P = 2 → P ≤ Subgroup.center (Multiplicative (ZMod 6))) ∧
      (enhancedPowerGraph (Multiplicative (ZMod 6))).diam ≠ 2 := by
  have hK_gt : 1 < Nat.card (K (Multiplicative (ZMod 6))) := by
    rw [natCard_K_zmod_six]
    decide
  have h2_dvd_K : 2 ∣ Nat.card (K (Multiplicative (ZMod 6))) := by
    rw [natCard_K_zmod_six]
    decide
  have huniq2 : (∃! P : Subgroup (Multiplicative (ZMod 6)), Nat.card P = 2) ∧
      ∀ P : Subgroup (Multiplicative (ZMod 6)),
        Nat.card P = 2 → P ≤ Subgroup.center (Multiplicative (ZMod 6)) :=
    (existsUnique_subgroup_card_prime_and_le_center_iff_dvd_card_K Nat.prime_two).mpr h2_dvd_K
  have hdiam_ne : (enhancedPowerGraph (Multiplicative (ZMod 6))).diam ≠ 2 := by
    rw [diam_enhancedPowerGraph_zmod_six]
    decide
  exact ⟨isPiGroup_two_three_zmod_six, two_dvd_natCard_zmod_six, three_dvd_natCard_zmod_six,
    hK_gt, huniq2, hdiam_ne⟩

/-- **Refutation of the unique-central-subgroup diameter-$2$ equivalence without non-cyclicity**:
without assuming $\neg \mathrm{IsCyclic}(G)$, the equivalence $\mathrm{diam}(\Delta(G)) = 2 \iff$
($G$ has a unique central subgroup of order $p$ or $q$) fails even for finite $\{p, q\}$-groups
whose order is divisible by both $p$ and $q$. -/
theorem not_theorem_three_two_without_noncyclic.{u} :
    ¬ ∀ (G : Type u) [Group G] [Finite G] {p q : ℕ},
      p.Prime → q.Prime → p ≠ q →
      IsPiGroup ({p, q} : Set ℕ) G → p ∣ Nat.card G → q ∣ Nat.card G →
      ((enhancedPowerGraph G).diam = 2 ↔
        ((∃! P : Subgroup G, Nat.card P = p) ∧
          ∀ P : Subgroup G, Nat.card P = p → P ≤ Subgroup.center G) ∨
        ((∃! Q : Subgroup G, Nat.card Q = q) ∧
          ∀ Q : Subgroup G, Nat.card Q = q → Q ≤ Subgroup.center G)) := by
  intro h
  let G := ULift.{u} (Multiplicative (ZMod 6))
  let e : G ≃* Multiplicative (ZMod 6) := MulEquiv.ulift
  have hpi : IsPiGroup ({2, 3} : Set ℕ) G := isPiGroup_two_three_zmod_six.of_equiv e.symm
  have hcard : Nat.card G = 6 := (Nat.card_congr e.toEquiv).trans natCard_multiplicative_zmod_six
  have h2 : 2 ∣ Nat.card G := by rw [hcard]; decide
  have h3 : 3 ∣ Nat.card G := by rw [hcard]; decide
  have hK : Nat.card (K G) = 6 := (natCard_K_congr e).trans natCard_K_zmod_six
  have h2_dvd_K : 2 ∣ Nat.card (K G) := by rw [hK]; decide
  have huniq2 : (∃! P : Subgroup G, Nat.card P = 2) ∧
      ∀ P : Subgroup G, Nat.card P = 2 → P ≤ Subgroup.center G :=
    (existsUnique_subgroup_card_prime_and_le_center_iff_dvd_card_K Nat.prime_two).mpr h2_dvd_K
  have hdiam : (enhancedPowerGraph G).diam = 2 :=
    (h G Nat.prime_two Nat.prime_three (by decide) hpi h2 h3).mpr (Or.inl huniq2)
  have hdiam1 : (enhancedPowerGraph G).diam = 1 :=
    (diam_enhancedPowerGraph_congr e).trans diam_enhancedPowerGraph_zmod_six
  omega

/-- **Refutation of the universal-vertex diameter-$2$ equivalence without non-cyclicity**: without
assuming $\neg \mathrm{IsCyclic}(G)$, the equivalence $\mathrm{diam}(\Delta(G)) = 2 \iff |K(G)| > 1$
fails even for finite $\{p, q\}$-groups whose order is divisible by both $p$ and $q$. -/
theorem not_theorem_B_without_noncyclic.{u} :
    ¬ ∀ (G : Type u) [Group G] [Finite G] {p q : ℕ},
      p.Prime → q.Prime → p ≠ q →
      IsPiGroup ({p, q} : Set ℕ) G → p ∣ Nat.card G → q ∣ Nat.card G →
      ((enhancedPowerGraph G).diam = 2 ↔ 1 < Nat.card (K G)) := by
  intro h
  let G := ULift.{u} (Multiplicative (ZMod 6))
  let e : G ≃* Multiplicative (ZMod 6) := MulEquiv.ulift
  have hpi : IsPiGroup ({2, 3} : Set ℕ) G := isPiGroup_two_three_zmod_six.of_equiv e.symm
  have hcard : Nat.card G = 6 := (Nat.card_congr e.toEquiv).trans natCard_multiplicative_zmod_six
  have h2 : 2 ∣ Nat.card G := by rw [hcard]; decide
  have h3 : 3 ∣ Nat.card G := by rw [hcard]; decide
  have hK : Nat.card (K G) = 6 := (natCard_K_congr e).trans natCard_K_zmod_six
  have hdiam : (enhancedPowerGraph G).diam = 2 :=
    (h G Nat.prime_two Nat.prime_three (by decide) hpi h2 h3).mpr (by rw [hK]; decide)
  have hdiam1 : (enhancedPowerGraph G).diam = 1 :=
    (diam_enhancedPowerGraph_congr e).trans diam_enhancedPowerGraph_zmod_six
  omega

/-- **Intended-domain non-cyclic $\{2, 3\}$-group witness**: the dicyclic group `QuaternionGroup 3`
of order $12 = 2^2 \cdot 3$ is a non-cyclic $\{2, 3\}$-group with order divisible by both $2$ and
$3$, satisfies $|K(Q_3)| > 1$, and has $\mathrm{diam}(\Delta(Q_3)) = 2$. -/
theorem witness_pqGroup_quaternionGroup_three :
    IsPiGroup ({2, 3} : Set ℕ) (QuaternionGroup 3) ∧
      2 ∣ Nat.card (QuaternionGroup 3) ∧
      3 ∣ Nat.card (QuaternionGroup 3) ∧
      ¬ IsCyclic (QuaternionGroup 3) ∧
      1 < Nat.card (K (QuaternionGroup 3)) ∧
      (enhancedPowerGraph (QuaternionGroup 3)).diam = 2 := by
  have hcard : Nat.card (QuaternionGroup 3) = 12 := by
    rw [QuaternionGroup.nat_card]
  have hpi : IsPiGroup ({2, 3} : Set ℕ) (QuaternionGroup 3) := by
    refine isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_
    rw [hcard] at hdvd
    have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hdvd
    revert hp hdvd
    interval_cases p <;> decide
  have h2 : 2 ∣ Nat.card (QuaternionGroup 3) := by rw [hcard]; decide
  have h3 : 3 ∣ Nat.card (QuaternionGroup 3) := by rw [hcard]; decide
  have hnc : ¬ IsCyclic (QuaternionGroup 3) := mt QuaternionGroup.isCyclic_iff.mp (by decide)
  have huniq2 : (∃! P : Subgroup (QuaternionGroup 3), Nat.card P = 2) ∧
      ∀ P : Subgroup (QuaternionGroup 3),
        Nat.card P = 2 → P ≤ Subgroup.center (QuaternionGroup 3) := by
    refine ⟨⟨Subgroup.zpowers (QuaternionGroup.a 3), ?_, ?_⟩, fun P hP ↦ ?_⟩
    · exact (QuaternionGroup.natCard_subgroup_eq_two_iff (n := 3) (by decide)).mpr rfl
    · intro P hP
      exact (QuaternionGroup.natCard_subgroup_eq_two_iff (n := 3) (by decide)).mp hP
    · rw [(QuaternionGroup.natCard_subgroup_eq_two_iff (n := 3) (by decide)).mp hP,
        QuaternionGroup.center_eq_zpowers_a (n := 3) (by decide)]
  have h2_dvd_K : 2 ∣ Nat.card (K (QuaternionGroup 3)) :=
    (existsUnique_subgroup_card_prime_and_le_center_iff_dvd_card_K Nat.prime_two).mp huniq2
  have hK : 1 < Nat.card (K (QuaternionGroup 3)) :=
    lt_of_lt_of_le Nat.prime_two.one_lt (Nat.le_of_dvd Nat.card_pos h2_dvd_K)
  have hd : (enhancedPowerGraph (QuaternionGroup 3)).diam = 2 :=
    (diam_enhancedPowerGraph_eq_two_iff_one_lt_card_K
      Nat.prime_two Nat.prime_three (by decide) hpi hnc).mpr hK
  exact ⟨hpi, h2, h3, hnc, hK, hd⟩

end Papers.arxiv_2402_06157
