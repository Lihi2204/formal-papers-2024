module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant Moles, "Non-Abelian extensions of
   degree $p^3$ and $p^4$ in characteristic $p>2$", arXiv:2403.02442 (v1),
   https://arxiv.org/abs/2403.02442v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Center
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2403_02442.GroupPresentations

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Classification of Non-Cyclic Order-$p^3$ Groups and Center-$p^2$ Order-$p^4$ Groups

This module proves Burnside's classification of finite non-cyclic groups of order $p^3$ and of
non-abelian groups of order $p^4$ with center of order $p^2$ for an odd prime $p$, together with
the center-order dichotomy $\lvert Z(G) \rvert \in \{p, p^2\}$ for arbitrary non-abelian groups of
order $p^4$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_02442.natCard_center_of_card_eq_pow_three_of_not_comm`:
  every non-abelian group of order $p^3$ ($p$ prime) has center of order $p$.
- `Papers.arxiv_2403_02442.natCard_center_of_card_eq_pow_four_of_not_comm`:
  every non-abelian group of order $p^4$ ($p$ prime) has center of order $p$ or $p^2$.
- `Papers.arxiv_2403_02442.DegreeP3Group.isMulCommutative_iff`:
  `DegreeP3Group p a₀ a₁` ($p$ prime) is commutative if and only if $a_0 = 0$.
- `Papers.arxiv_2403_02442.exists_iso_degreeP3Group_of_not_isCyclic`:
  every non-cyclic group of order $p^3$ ($p$ an odd prime) is isomorphic to `DegreeP3Group p a₀ a₁`
  for some parameter pair $(a_0, a_1)$ satisfying `IsTable2Param p a₀ a₁`.
- `Papers.arxiv_2403_02442.exists_iso_of_card_eq_pow_four_of_natCard_center_eq_sq`:
  every non-abelian group of order $p^4$ ($p$ an odd prime) whose center has order $p^2$ is
  isomorphic either to `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃` for a parameter tuple satisfying
  `IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃`, or to `TenthP4Group p`.

## Source correspondence

- `GaloisResearchPaper.tex`:
  - Introduction and Table 1 (lines 51--58, 74--106): Burnside's ten non-abelian groups of order
    $p^4$ ($p > 2$), including the class-two groups of center order $p^2$: rows `(xiv)`, `(ix)`,
    `(vii)`, `(x)`, `(viii)` (`DegreeP4Group`) and `(vi)` (`TenthP4Group`).
  - Section 2, equation (1) and Table 2 (lines 113--135): the four non-cyclic groups of order
    $p^3$ ($C_p^3$, $C_{p^2} \times C_p$, $H(p^3)$, and $M(p^3)$) realized by `DegreeP3Group`
    under `IsTable2Param`.
-/

public section

namespace Papers.arxiv_2403_02442

/-! ### Center Order Dichotomy for Non-Abelian Groups of Order $p^3$ and $p^4$ -/

private lemma isMulCommutative_of_index_center_dvd_prime {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hdvd : (Subgroup.center G).index ∣ p) :
    IsMulCommutative G := by
  rw [Subgroup.index_eq_card] at hdvd
  have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_card_dvd_prime hdvd
  exact isMulCommutative_of_isCyclic_quotient_center_self G

/-- Every non-abelian group $G$ of order $p^3$ ($p$ prime) has center of cardinality $p$. -/
theorem natCard_center_of_card_eq_pow_three_of_not_comm {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hcard : Nat.card G = p ^ 3) (hnc : ¬ IsMulCommutative G) :
    Nat.card (Subgroup.center G) = p := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow hcard (by decide)
  have hmul : p ^ k * (Subgroup.center G).index = p ^ 3 := by
    rw [← hk, Subgroup.card_mul_index, hcard]
  have hkle : k ≤ 3 :=
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ⟨(Subgroup.center G).index, hmul.symm⟩
  interval_cases k
  · simpa using hk
  · exfalso
    have hidx : (Subgroup.center G).index = p := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
      calc p ^ 2 * (Subgroup.center G).index = p ^ 3 := hmul
        _ = p ^ 2 * p := by ring
    exact hnc (isMulCommutative_of_index_center_dvd_prime (p := p) (by rw [hidx]))
  · exfalso
    have hidx : (Subgroup.center G).index = 1 := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3)
      simpa using hmul
    exact hnc (isMulCommutative_of_index_center_dvd_prime (p := p) (by rw [hidx]; exact one_dvd p))

/-- Every non-abelian group $G$ of order $p^4$ ($p$ prime) has center of cardinality $p$ or
$p^2$. -/
theorem natCard_center_of_card_eq_pow_four_of_not_comm {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hcard : Nat.card G = p ^ 4) (hnc : ¬ IsMulCommutative G) :
    Nat.card (Subgroup.center G) = p ∨ Nat.card (Subgroup.center G) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow hcard (by decide)
  have hmul : p ^ k * (Subgroup.center G).index = p ^ 4 := by
    rw [← hk, Subgroup.card_mul_index, hcard]
  have hkle : k ≤ 4 :=
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ⟨(Subgroup.center G).index, hmul.symm⟩
  interval_cases k
  · exact Or.inl (by simpa using hk)
  · exact Or.inr hk
  · exfalso
    have hidx : (Subgroup.center G).index = p := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3)
      calc p ^ 3 * (Subgroup.center G).index = p ^ 4 := hmul
        _ = p ^ 3 * p := by ring
    exact hnc (isMulCommutative_of_index_center_dvd_prime (p := p) (by rw [hidx]))
  · exfalso
    have hidx : (Subgroup.center G).index = 1 := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 4)
      simpa using hmul
    exact hnc (isMulCommutative_of_index_center_dvd_prime (p := p) (by rw [hidx]; exact one_dvd p))

private lemma isMulCommutative_of_closure_eq_top {G : Type*} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hcomm : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) :
    IsMulCommutative G := by
  have hle : Subgroup.closure S ≤ Subgroup.center G := by
    rw [Subgroup.closure_le]
    intro a ha
    rw [SetLike.mem_coe, Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.centralizer {a} := by
      have htop : (⊤ : Subgroup G) ≤ Subgroup.centralizer {a} := by
        rw [← hS, Subgroup.closure_le]
        intro b hb
        rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
        exact hcomm b hb a ha
      exact htop (Subgroup.mem_top g)
    exact Subgroup.mem_centralizer_singleton_iff.mp hg
  rw [hS, top_le_iff] at hle
  exact Subgroup.center_eq_top_iff.mp hle

/-- For prime $p$, `DegreeP3Group p a₀ a₁` is commutative if and only if $a_0 = 0$. -/
theorem DegreeP3Group.isMulCommutative_iff {p : ℕ} [Fact p.Prime] (a₀ a₁ : ZMod p) :
    IsMulCommutative (DegreeP3Group p a₀ a₁) ↔ a₀ = 0 := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  constructor
  · intro hcomm
    have h21 : DegreeP3Group.σ₂ p a₀ a₁ * DegreeP3Group.σ₁ p a₀ a₁ =
        DegreeP3Group.σ₁ p a₀ a₁ * DegreeP3Group.σ₂ p a₀ a₁ :=
      @mul_comm _ ⟨hcomm.is_comm.comm⟩ _ _
    have heq : DegreeP3Group.normalFormMap p a₀ a₁ (1, 1, a₀) =
        DegreeP3Group.normalFormMap p a₀ a₁ (1, 1, 0) := by
      simp only [DegreeP3Group.normalFormMap_def, ZMod.val_one, ZMod.val_zero,
        pow_one, pow_zero, mul_one]
      rw [← DegreeP3Group.σ₂_mul_σ₁, h21]
    exact congrArg (fun x => x.2.2) (DegreeP3Group.normalFormMap_injective p a₀ a₁ heq)
  · rintro rfl
    refine isMulCommutative_of_closure_eq_top (DegreeP3Group.closure_σ₁_σ₂_σ₃ p 0 a₁) ?_
    have h21 : DegreeP3Group.σ₂ p 0 a₁ * DegreeP3Group.σ₁ p 0 a₁ =
        DegreeP3Group.σ₁ p 0 a₁ * DegreeP3Group.σ₂ p 0 a₁ := by
      simpa using DegreeP3Group.σ₂_mul_σ₁ p 0 a₁
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · rfl
    · exact h21.symm
    · exact (DegreeP3Group.σ₃_mul_σ₁ p 0 a₁).symm
    · exact h21
    · rfl
    · exact (DegreeP3Group.σ₃_mul_σ₂ p 0 a₁).symm
    · exact DegreeP3Group.σ₃_mul_σ₁ p 0 a₁
    · exact DegreeP3Group.σ₃_mul_σ₂ p 0 a₁
    · rfl

/-! ### Reusable Subgroup, Cardinality, and Commutator Helpers -/

private lemma closure_insert_eq_zpowers_sup {G : Type*} [Group G] (x : G) (s : Set G) :
    Subgroup.closure (insert x s) = Subgroup.zpowers x ⊔ Subgroup.closure s := by
  rw [Set.insert_eq, Subgroup.closure_union, Subgroup.zpowers_eq_closure]

private lemma exists_notMem_of_card_lt {G : Type*} [Group G]
    {H : Subgroup G} (hlt : Nat.card H < Nat.card G) : ∃ g : G, g ∉ H := by
  by_contra h
  push Not at h
  have htop : H = ⊤ := eq_top_iff.mpr fun x _ => h x
  rw [htop, Subgroup.card_top] at hlt
  exact lt_irrefl _ hlt

private lemma exists_mem_notMem_of_card_lt {G : Type*} [Group G] [Finite G]
    (A B : Subgroup G) (hlt : Nat.card A < Nat.card B) : ∃ b ∈ B, b ∉ A := by
  by_contra h
  push Not at h
  have hle : B ≤ A := fun x hx => h x hx
  exact not_le_of_gt hlt (Subgroup.card_le_of_le hle)

private lemma subgroup_eq_of_le_of_card_ge {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (hAB : A ≤ B) (hcard : Nat.card B ≤ Nat.card A) : A = B := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have hinj : Function.Injective (Subgroup.inclusion hAB) := Subgroup.inclusion_injective hAB
  have hceq : Fintype.card A = Fintype.card B := by
    have hle : Nat.card A ≤ Nat.card B := Nat.card_le_card_of_injective _ hinj
    have heq : Nat.card A = Nat.card B := le_antisymm hle hcard
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at heq
  have hsurj : Function.Surjective (Subgroup.inclusion hAB) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hceq⟩).2
  refine le_antisymm hAB fun b hb => ?_
  obtain ⟨⟨a, ha⟩, hab⟩ := hsurj ⟨b, hb⟩
  have hval : a = b := congrArg Subtype.val hab
  exact hval ▸ ha

private lemma exists_mem_notMem_of_card_eq_of_not_le {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (hcard : Nat.card A = Nat.card B) (hnle : ¬ B ≤ A) :
    ∃ x ∈ A, x ∉ B := by
  by_contra h
  push Not at h
  have hAB : A ≤ B := fun x hx => h x hx
  have heq : A = B := subgroup_eq_of_le_of_card_ge hAB (by rw [hcard])
  exact hnle heq.symm.le

private lemma natCard_eq_card_ker_mul_card_range {A B : Type*} [Group A] [Group B]
    (f : A →* B) :
    Nat.card A = Nat.card f.ker * Nat.card f.range := by
  rw [← f.ker.card_mul_index, Subgroup.index_ker]

private lemma natCard_eq_card_ker_mul_card_of_surjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) :
    Nat.card A = Nat.card f.ker * Nat.card B := by
  rw [natCard_eq_card_ker_mul_card_range f, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top]

private lemma natCard_eq_card_mul_card_quotient {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] :
    Nat.card G = Nat.card N * Nat.card (G ⧸ N) := by
  have h := natCard_eq_card_ker_mul_card_of_surjective (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N)
  rwa [QuotientGroup.ker_mk'] at h

private lemma normal_of_le_center {G : Type*} [Group G] {C : Subgroup G}
    (hC : C ≤ Subgroup.center G) : C.Normal := by
  refine ⟨fun c hc g => ?_⟩
  rw [Subgroup.mem_center_iff.mp (hC hc) g, mul_assoc, mul_inv_cancel, mul_one]
  exact hc

private lemma normal_of_commutator_mem {G : Type*} [Group G] {H : Subgroup G}
    (hcomm : ∀ x y : G, (x * y)⁻¹ * (y * x) ∈ H) : H.Normal := by
  refine ⟨fun h hh g => ?_⟩
  have heq : g * h * g⁻¹ = h * ((g⁻¹ * h)⁻¹ * (h * g⁻¹)) := by group
  rw [heq]
  exact H.mul_mem hh (hcomm g⁻¹ h)

private lemma normal_of_isMulCommutative {G : Type*} [Group G] (hG : IsMulCommutative G)
    (H : Subgroup G) : H.Normal := by
  refine normal_of_commutator_mem fun x y => ?_
  have hxy : x * y = y * x := @mul_comm _ ⟨hG.is_comm.comm⟩ x y
  rw [hxy, inv_mul_cancel]
  exact H.one_mem

private lemma natCard_zpowers_sup_eq {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] {g : G} (hgN : g ∉ N) (hgp : g ^ p ∈ N) :
    Nat.card (Subgroup.zpowers g ⊔ N : Subgroup G) = p * Nat.card N := by
  let M : Subgroup G := Subgroup.zpowers g ⊔ N
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  let f : M →* G ⧸ N := q.domRestrict M
  have hker_eq : f.ker = N.subgroupOf M := by
    ext ⟨x, hx⟩
    simp [f, q, Subgroup.mem_subgroupOf]
  have hcard_ker : Nat.card f.ker = Nat.card N := by
    rw [hker_eq]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : N ≤ M))
  have hN_map : N.map q = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨n, hn, rfl⟩
    exact (QuotientGroup.eq_one_iff n).mpr hn
  have hrange_eq : f.range = Subgroup.zpowers (q g) := by
    apply le_antisymm
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      change q x ∈ Subgroup.zpowers (q g)
      have hxmap : q x ∈ M.map q := Subgroup.mem_map_of_mem q hx
      have hmap : M.map q = Subgroup.zpowers (q g) := by
        dsimp [M]
        rw [Subgroup.map_sup, MonoidHom.map_zpowers, hN_map, sup_bot_eq]
      rwa [hmap] at hxmap
    · rw [Subgroup.zpowers_le]
      exact ⟨⟨g, Subgroup.mem_sup_left (Subgroup.mem_zpowers g)⟩, rfl⟩
  have hqg_ne : q g ≠ 1 := fun h => hgN ((QuotientGroup.eq_one_iff g).mp h)
  have hqg_p : (q g) ^ p = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (g ^ p)).mpr hgp
  have hcard_range : Nat.card f.range = p := by
    rw [hrange_eq, Nat.card_zpowers, orderOf_eq_prime hqg_p hqg_ne]
  rw [natCard_eq_card_ker_mul_card_range f, hcard_ker, hcard_range, mul_comm]

private lemma zpowers_pow_sup_eq_of_coprime {G : Type*} [Group G] {H : Subgroup G}
    {y : G} {m p : ℕ} (hcop : Nat.Coprime m p) (hyp : y ^ p ∈ H) :
    Subgroup.zpowers (y ^ m) ⊔ H = Subgroup.zpowers y ⊔ H := by
  apply le_antisymm
  · exact sup_le (le_sup_of_le_left (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers y m)))
      le_sup_right
  · refine sup_le ?_ le_sup_right
    rw [Subgroup.zpowers_le]
    have hy_eq : y = (y ^ m) ^ (m.gcdA p) * (y ^ p) ^ (m.gcdB p) := by
      calc y = y ^ (1 : ℤ) := (zpow_one y).symm
        _ = y ^ ((Nat.gcd m p : ℕ) : ℤ) := by rw [hcop.gcd_eq_one, Nat.cast_one]
        _ = y ^ ((m : ℤ) * m.gcdA p + (p : ℤ) * m.gcdB p) := by rw [Nat.gcd_eq_gcd_ab]
        _ = (y ^ m) ^ (m.gcdA p) * (y ^ p) ^ (m.gcdB p) := by
              rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    have hprod : (y ^ m) ^ (m.gcdA p) * (y ^ p) ^ (m.gcdB p) ∈ Subgroup.zpowers (y ^ m) ⊔ H :=
      Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers (y ^ m) _) (H.zpow_mem hyp _)
    rwa [← hy_eq] at hprod

private lemma pow_notMem_of_coprime {G : Type*} [Group G] {H : Subgroup G}
    {y : G} {m p : ℕ} (hcop : Nat.Coprime m p) (hyp : y ^ p ∈ H) (hy : y ∉ H) :
    y ^ m ∉ H := by
  intro hym
  have hle : Subgroup.zpowers y ⊔ H ≤ H := by
    rw [← zpowers_pow_sup_eq_of_coprime hcop hyp]
    exact sup_le (Subgroup.zpowers_le.mpr hym) le_rfl
  exact hy (hle (Subgroup.mem_sup_left (Subgroup.mem_zpowers y)))

private lemma orderOf_eq_prime_sq_of_pow_p_ne_one {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] {g : G} (h1 : g ^ p ≠ 1) (h2 : g ^ (p ^ 2) = 1) :
    orderOf g = p ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h2)
  interval_cases k
  · exfalso
    rw [pow_zero, orderOf_eq_one_iff] at hk
    exact h1 (by simp [hk])
  · exfalso
    rw [pow_one] at hk
    exact h1 (hk ▸ pow_orderOf_eq_one g)
  · exact hk

private lemma mem_zpowers_pow_p_iff_of_orderOf_eq_sq {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] {g x : G} (hg : orderOf g = p ^ 2)
    (hx : x ∈ Subgroup.zpowers g) :
    x ^ p = 1 ↔ x ∈ Subgroup.zpowers (g ^ p) := by
  have hp : p.Prime := Fact.out
  constructor
  · intro hxp
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hz1 : g ^ (n * (p : ℤ)) = 1 := by
      rwa [zpow_mul, zpow_natCast]
    have hdvd : ((orderOf g : ℕ) : ℤ) ∣ n * (p : ℤ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hz1
    rw [hg, sq, Nat.cast_mul] at hdvd
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    obtain ⟨q, hq⟩ := (mul_dvd_mul_iff_right hp_ne).mp hdvd
    refine ⟨q, ?_⟩
    dsimp
    rw [← zpow_natCast g p, ← zpow_mul, ← hq]
  · rintro ⟨q, rfl⟩
    dsimp
    have hg_p2 : g ^ (p ^ 2) = 1 := hg ▸ pow_orderOf_eq_one g
    calc ((g ^ p) ^ q) ^ p
        = ((g ^ p) ^ q) ^ (p : ℤ) := (zpow_natCast _ p).symm
      _ = (g ^ (p : ℤ)) ^ (q * (p : ℤ)) := by rw [← zpow_natCast g p, ← zpow_mul]
      _ = g ^ ((p : ℤ) * (q * (p : ℤ))) := by rw [← zpow_mul]
      _ = (g ^ (p ^ 2)) ^ q := by
            rw [← zpow_natCast g (p ^ 2), ← zpow_mul, sq, Nat.cast_mul]
            congr 1
            ring
      _ = 1 := by rw [hg_p2, one_zpow]

private lemma card_mul_card_le_of_inf_eq_bot {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (hab : A ⊓ B = ⊥) :
    Nat.card A * Nat.card B ≤ Nat.card G := by
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun x : A × B => (x.1 : G) * (x.2 : G)) ?_
  rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h
  dsimp at h
  have heq : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
    calc a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * b₁) * b₁⁻¹ := by group
      _ = a₂⁻¹ * (a₂ * b₂) * b₁⁻¹ := by rw [h]
      _ = b₂ * b₁⁻¹ := by group
  have hmem : a₂⁻¹ * a₁ ∈ A ⊓ B :=
    ⟨A.mul_mem (A.inv_mem ha₂) ha₁, heq ▸ B.mul_mem hb₂ (B.inv_mem hb₁)⟩
  rw [hab, Subgroup.mem_bot] at hmem
  have ha : a₁ = a₂ := (inv_mul_eq_one.mp hmem).symm
  subst ha
  have hb : b₁ = b₂ := mul_left_cancel h
  exact Prod.ext (Subtype.ext rfl) (Subtype.ext hb)

private lemma mul_pow_eq_of_comm_central {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {G : Type*} [Group G] {u v : G}
    (hcZ : (u * v)⁻¹ * (v * u) ∈ Subgroup.center G)
    (hcP : ((u * v)⁻¹ * (v * u)) ^ p = 1) :
    (u * v) ^ p = u ^ p * v ^ p := by
  have hp_prime : p.Prime := Fact.out
  let w : G := (u * v)⁻¹ * (v * u)
  have hvu : v * u = u * v * w := by dsimp [w]; group
  have hwc : ∀ x : G, ∀ m : ℕ, w ^ m * x = x * w ^ m :=
    fun x m => (Commute.pow_left (Subgroup.mem_center_iff.mp hcZ x).symm m).eq
  rw [mul_pow_of_comm_central hvu hwc p]
  obtain ⟨q, hq⟩ := dvd_choose_two_of_odd (hp_prime.odd_of_ne_two hp)
  have hwp : w ^ p.choose 2 = 1 := by
    rw [hq, pow_mul, hcP, one_pow]
  rw [hwp, mul_one]

private def powCenterHom {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {G : Type*} [Group G]
    (hpowZ : ∀ g : G, g ^ p ∈ Subgroup.center G)
    (hcommZ : ∀ u v : G, (u * v)⁻¹ * (v * u) ∈ Subgroup.center G)
    (hcommP : ∀ u v : G, ((u * v)⁻¹ * (v * u)) ^ p = 1) :
    G →* Subgroup.center G where
  toFun g := ⟨g ^ p, hpowZ g⟩
  map_one' := Subtype.ext (one_pow p)
  map_mul' u v := Subtype.ext (mul_pow_eq_of_comm_central hp (hcommZ u v) (hcommP u v))

private lemma quotient_center_not_cyclic_and_comm {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hcardQ : Nat.card (G ⧸ Subgroup.center G) = p ^ 2)
    (hnc : ¬ IsMulCommutative G) :
    (∀ g : G, g ^ p ∈ Subgroup.center G) ∧
      (∀ u v : G, (u * v)⁻¹ * (v * u) ∈ Subgroup.center G) := by
  have hp : p.Prime := Fact.out
  have hncycQ : ¬ IsCyclic (G ⧸ Subgroup.center G) := fun hcyc =>
    hnc (@isMulCommutative_of_isCyclic_quotient_center_self _ _ hcyc)
  have hexpQ : Monoid.exponent (G ⧸ Subgroup.center G) = p :=
    (not_isCyclic_iff_exponent_eq_prime hp hcardQ).mp hncycQ
  have hcommQ : IsMulCommutative (G ⧸ Subgroup.center G) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq hcardQ
  let q : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' (Subgroup.center G)
  refine ⟨fun g => ?_, fun u v => ?_⟩
  · apply (QuotientGroup.eq_one_iff _).mp
    change (q g) ^ p = 1
    rw [← hexpQ]
    exact Monoid.pow_exponent_eq_one (q g)
  · apply (QuotientGroup.eq_one_iff _).mp
    change q ((u * v)⁻¹ * (v * u)) = 1
    rw [map_mul, map_inv, map_mul, map_mul]
    have hc : q u * q v = q v * q u := @mul_comm _ ⟨hcommQ.is_comm.comm⟩ (q u) (q v)
    rw [hc, inv_mul_cancel]

private lemma comm_ne_one_of_zpowers_sup_eq_top {G : Type*} [Group G]
    (hnc : ¬ IsMulCommutative G) {g₁ w : G}
    (htop : Subgroup.zpowers w ⊔ (Subgroup.zpowers g₁ ⊔ Subgroup.center G) = ⊤) :
    (g₁ * w)⁻¹ * (w * g₁) ≠ 1 := by
  intro hc1
  have hwg₁ : w * g₁ = g₁ * w := by
    calc w * g₁ = g₁ * w * ((g₁ * w)⁻¹ * (w * g₁)) := by group
      _ = g₁ * w := by rw [hc1, mul_one]
  let S : Set G := insert w (insert g₁ (Subgroup.center G : Set G))
  have hS : Subgroup.closure S = ⊤ := by
    dsimp [S]
    rw [closure_insert_eq_zpowers_sup, closure_insert_eq_zpowers_sup,
      Subgroup.closure_eq, htop]
  apply hnc
  refine isMulCommutative_of_closure_eq_top hS ?_
  intro a ha b hb
  simp only [S, Set.mem_insert_iff, SetLike.mem_coe] at ha hb
  rcases ha with ha | ha | haZ <;> rcases hb with hb | hb | hbZ
  · subst a; subst b; rfl
  · subst a; subst b; exact hwg₁
  · subst a; exact Subgroup.mem_center_iff.mp hbZ w
  · subst a; subst b; exact hwg₁.symm
  · subst a; subst b; rfl
  · subst a; exact Subgroup.mem_center_iff.mp hbZ g₁
  · subst b; exact (Subgroup.mem_center_iff.mp haZ w).symm
  · subst b; exact (Subgroup.mem_center_iff.mp haZ g₁).symm
  · exact Subgroup.mem_center_iff.mp hbZ a

private lemma exists_pow_comm_eq {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {c₀ g₁ w : G} (hc₀Z : c₀ ∈ Subgroup.center G) (hc₀_p : c₀ ^ p = 1)
    (hc_mem : (g₁ * w)⁻¹ * (w * g₁) ∈ Subgroup.zpowers c₀)
    (hc_ne : (g₁ * w)⁻¹ * (w * g₁) ≠ 1) :
    ∃ m : ℕ, Nat.Coprime m p ∧ w ^ m * g₁ = g₁ * w ^ m * c₀ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let c : G := (g₁ * w)⁻¹ * (w * g₁)
  have hwg₁ : w * g₁ = g₁ * w * c := by dsimp [c]; group
  have hcZ : c ∈ Subgroup.center G := Subgroup.zpowers_le.mpr hc₀Z hc_mem
  have hc_comm : ∀ x : G, ∀ r : ℕ, c ^ r * x = x * c ^ r :=
    fun x r => (Commute.pow_left (Subgroup.mem_center_iff.mp hcZ x).symm r).eq
  have hw_pow : ∀ r : ℕ, w ^ r * g₁ = g₁ * w ^ r * c ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      calc w ^ (r + 1) * g₁ = w ^ r * (w * g₁) := by rw [pow_succ, mul_assoc]
        _ = (w ^ r * g₁) * w * c := by rw [hwg₁]; simp only [mul_assoc]
        _ = (g₁ * w ^ r * c ^ r) * w * c := by rw [ih]
        _ = g₁ * w ^ (r + 1) * c ^ (r + 1) := by
              rw [pow_succ, pow_succ]
              simp only [mul_assoc, hc_comm w r]
  obtain ⟨n, hcn⟩ := Subgroup.mem_zpowers_iff.mp hc_mem
  let k : ZMod p := (n : ZMod p)
  have hck : c = c₀ ^ k.val := by
    dsimp [c]
    rw [← hcn, ← zpow_natCast]
    refine zpow_eq_zpow_iff_modEq.mpr (Int.ModEq.of_dvd
      (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hc₀_p)) ?_)
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [k]
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, ZMod.val_zero, pow_zero] at hck
    exact hc_ne hck
  have hkinv_ne : k⁻¹ ≠ 0 := inv_ne_zero hk_ne
  let m : ℕ := (k⁻¹).val
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    apply hkinv_ne
    rw [← ZMod.natCast_zmod_val k⁻¹]
    change (m : ZMod p) = 0
    rw [hm_eq, Nat.cast_zero]
  have hm_lt : m < p := (k⁻¹).val_lt
  have hcop : Nat.Coprime m p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm_pos hm_lt)).symm
  have hcm : c ^ m = c₀ := by
    calc c ^ m = (c₀ ^ k.val) ^ (k⁻¹).val := by rw [hck]
      _ = c₀ ^ (k.val * (k⁻¹).val) := by rw [← pow_mul]
      _ = c₀ ^ ((k.val * (k⁻¹).val) % p) := (pow_mod_eq_of_pow_eq_one hc₀_p _).symm
      _ = c₀ ^ (k * k⁻¹).val := by rw [← ZMod.val_mul]
      _ = c₀ ^ (1 : ZMod p).val := by rw [mul_inv_cancel₀ hk_ne]
      _ = c₀ := by rw [ZMod.val_one, pow_one]
  exact ⟨m, hcop, by rw [hw_pow m, hcm]⟩

private lemma nonempty_mulEquiv_degreeP3_of_mem_center {p : ℕ} [Fact p.Prime]
    {a₀ a₁ : ZMod p} {G : Type*} [Group G] (hcard : Nat.card G = p ^ 3)
    (g₁ g₂ g₃ : G) (hg₃Z : g₃ ∈ Subgroup.center G)
    (h₁ : g₁ ^ p = g₃ ^ a₁.val) (h₂ : g₂ ^ p = 1) (h₃ : g₃ ^ p = 1)
    (h₂₁ : g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val)
    (hgen : Subgroup.zpowers g₁ ⊔ (Subgroup.zpowers g₂ ⊔ Subgroup.zpowers g₃) = ⊤) :
    Nonempty (G ≃* DegreeP3Group p a₀ a₁) := by
  have h₃₁ : g₃ * g₁ = g₁ * g₃ := (Subgroup.mem_center_iff.mp hg₃Z g₁).symm
  have h₃₂ : g₃ * g₂ = g₂ * g₃ := (Subgroup.mem_center_iff.mp hg₃Z g₂).symm
  have hcl : Subgroup.closure {g₁, g₂, g₃} = ⊤ := by
    rw [closure_insert_eq_zpowers_sup, closure_insert_eq_zpowers_sup,
      ← Subgroup.zpowers_eq_closure g₃, hgen]
  exact ⟨(DegreeP3Group.mulEquivOfCardEq g₁ g₂ g₃ h₁ h₂ h₃ h₃₁ h₃₂ h₂₁ hcl hcard).symm⟩

private lemma nonempty_mulEquiv_degreeP4_of_mem_center {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a₀ a₁ b₀ b₁ b₂ : ZMod p} {G : Type*} [Group G] (hcard : Nat.card G = p ^ 4)
    (g₁ g₂ g₃ g₄ : G)
    (hg₃Z : g₃ ∈ Subgroup.center G) (hg₄Z : g₄ ∈ Subgroup.center G)
    (h₁ : g₁ ^ p = g₃ ^ a₁.val * g₄ ^ b₁.val) (h₂ : g₂ ^ p = g₄ ^ b₂.val)
    (h₃ : g₃ ^ p = 1) (h₄ : g₄ ^ p = 1)
    (h₂₁ : g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val * g₄ ^ b₀.val)
    (hZgen : Subgroup.zpowers g₃ ⊔ Subgroup.zpowers g₄ = Subgroup.center G)
    (hGgen : Subgroup.zpowers g₂ ⊔ (Subgroup.zpowers g₁ ⊔ Subgroup.center G) = ⊤) :
    Nonempty (G ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ 0) := by
  have h₄₁ : g₄ * g₁ = g₁ * g₄ := (Subgroup.mem_center_iff.mp hg₄Z g₁).symm
  have h₄₂ : g₄ * g₂ = g₂ * g₄ := (Subgroup.mem_center_iff.mp hg₄Z g₂).symm
  have h₄₃ : g₄ * g₃ = g₃ * g₄ := (Subgroup.mem_center_iff.mp hg₄Z g₃).symm
  have h₃₂ : g₃ * g₂ = g₂ * g₃ := (Subgroup.mem_center_iff.mp hg₃Z g₂).symm
  have h₃₁ : g₃ * g₁ = g₁ * g₃ * g₄ ^ (0 : ZMod p).val := by
    rw [ZMod.val_zero, pow_zero, mul_one]
    exact (Subgroup.mem_center_iff.mp hg₃Z g₁).symm
  have hcl : Subgroup.closure {g₁, g₂, g₃, g₄} = ⊤ := by
    rw [closure_insert_eq_zpowers_sup, closure_insert_eq_zpowers_sup,
      closure_insert_eq_zpowers_sup, ← Subgroup.zpowers_eq_closure g₄, hZgen,
      ← sup_assoc, sup_comm (Subgroup.zpowers g₁) (Subgroup.zpowers g₂), sup_assoc, hGgen]
  exact ⟨(DegreeP4Group.mulEquivOfCardEq hp g₁ g₂ g₃ g₄
    h₁ h₂ h₃ h₄ h₄₁ h₄₂ h₄₃ h₃₂ h₃₁ h₂₁ hcl hcard).symm⟩

/-! ### Full Classification of Non-Cyclic Groups of Order $p^3$ -/

/-- Every non-cyclic group $G$ of order $p^3$ ($p$ an odd prime) is isomorphic to
`DegreeP3Group p a₀ a₁` for some parameter pair $(a_0, a_1)$ satisfying `IsTable2Param p a₀ a₁`
(namely $C_p^3$, $C_{p^2} \times C_p$, the Heisenberg group $H(p^3)$, or the metacyclic group
$M(p^3)$). -/
theorem exists_iso_degreeP3Group_of_not_isCyclic {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {G : Type*} [Group G] (hcard : Nat.card G = p ^ 3) (hncyc : ¬ IsCyclic G) :
    ∃ a₀ a₁ : ZMod p, IsTable2Param p a₀ a₁ ∧ Nonempty (G ≃* DegreeP3Group p a₀ a₁) := by
  have hp_prime : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp_prime.one_lt⟩
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp_prime.ne_zero)
  have hp_lt_p3 : p < p ^ 3 :=
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ 3 := (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mpr (by decide)
  have hp2_lt_p3 : p ^ 2 < p ^ 3 :=
    (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mpr (by decide)
  have hpow_sq : ∀ g : G, g ^ (p ^ 2) = 1 := by
    intro g
    have hdvd : orderOf g ∣ p ^ 3 := hcard ▸ orderOf_dvd_natCard (x := g)
    obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow hp_prime).mp hdvd
    have hk2 : k ≤ 2 := by
      by_contra hgt
      have hk3 : k = 3 := by omega
      rw [hk3, ← hcard] at hk
      exact hncyc (isCyclic_of_orderOf_eq_card g hk)
    exact orderOf_dvd_iff_pow_eq_one.mp (hk ▸ pow_dvd_pow p hk2)
  by_cases hcomm : IsMulCommutative G
  · have hZtop : Subgroup.center G = ⊤ := Subgroup.center_eq_top_iff.mpr hcomm
    have hcomm_eq : ∀ x y : G, x * y = y * x := fun x y => @mul_comm _ ⟨hcomm.is_comm.comm⟩ x y
    by_cases hall : ∀ g : G, g ^ p = 1
    · -- Abelian exponent-`p` case: `(a₀, a₁) = (0, 0)` (`C_p^3`)
      have hlt₀ : Nat.card (⊥ : Subgroup G) < Nat.card G := by
        rw [Subgroup.card_bot, hcard]
        exact Nat.one_lt_pow (by decide) hp_prime.one_lt
      obtain ⟨g₁, hg₁_bot⟩ := exists_notMem_of_card_lt hlt₀
      have : (⊥ : Subgroup G).Normal := normal_of_isMulCommutative hcomm ⊥
      let H₁ : Subgroup G := Subgroup.zpowers g₁
      have hcard₁ : Nat.card H₁ = p := by
        have := natCard_zpowers_sup_eq (p := p) hg₁_bot (by rw [hall g₁]; exact Subgroup.one_mem _)
        simpa [H₁] using this
      have : H₁.Normal := normal_of_isMulCommutative hcomm H₁
      obtain ⟨g₂, hg₂⟩ := exists_notMem_of_card_lt (by rw [hcard₁, hcard]; exact hp_lt_p3)
      let H₂ : Subgroup G := Subgroup.zpowers g₂ ⊔ H₁
      have hcard₂ : Nat.card H₂ = p ^ 2 := by
        rw [natCard_zpowers_sup_eq (p := p) hg₂ (by rw [hall g₂]; exact H₁.one_mem), hcard₁, sq]
      have : H₂.Normal := normal_of_isMulCommutative hcomm H₂
      obtain ⟨g₃, hg₃⟩ := exists_notMem_of_card_lt (by rw [hcard₂, hcard]; exact hp2_lt_p3)
      let H₃ : Subgroup G := Subgroup.zpowers g₃ ⊔ H₂
      have hcard₃ : Nat.card H₃ = p ^ 3 := by
        rw [natCard_zpowers_sup_eq (p := p) hg₃ (by rw [hall g₃]; exact H₂.one_mem), hcard₂]
        ring
      have htop₃ : H₃ = ⊤ :=
        subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcard, hcard₃])
      refine ⟨0, 0, ⟨Or.inl rfl, Or.inl rfl⟩, ?_⟩
      refine nonempty_mulEquiv_degreeP3_of_mem_center hcard g₁ g₂ g₃
        (by rw [hZtop]; exact Subgroup.mem_top g₃)
        (by simp [hall g₁]) (hall g₂) (hall g₃)
        (by simp [hcomm_eq g₂ g₁]) ?_
      dsimp [H₃, H₂, H₁] at htop₃
      simp only [sup_assoc, sup_comm] at htop₃ ⊢
      exact htop₃
    · -- Abelian exponent-`p^2` case: `(a₀, a₁) = (0, 1)` (`C_{p^2} × C_p`)
      push Not at hall
      obtain ⟨g₁, hg₁_p⟩ := hall
      have hord₁ : orderOf g₁ = p ^ 2 := orderOf_eq_prime_sq_of_pow_p_ne_one hg₁_p (hpow_sq g₁)
      let g₃ : G := g₁ ^ p
      have hg₃_p : g₃ ^ p = 1 := by
        dsimp [g₃]
        rw [← pow_mul, ← sq, hpow_sq g₁]
      have hg₃_ne : g₃ ≠ 1 := hg₁_p
      have hord₃ : orderOf g₃ = p := orderOf_eq_prime hg₃_p hg₃_ne
      have hy_mem : ∀ y : G, y ^ p ∈ Subgroup.zpowers g₃ := by
        intro y
        by_contra hy_not
        have hyp_ne : y ^ p ≠ 1 := fun h1 => hy_not (h1 ▸ Subgroup.one_mem _)
        have hord_y : orderOf y = p ^ 2 := orderOf_eq_prime_sq_of_pow_p_ne_one hyp_ne (hpow_sq y)
        have hinf_bot : Subgroup.zpowers g₁ ⊓ Subgroup.zpowers y = ⊥ := by
          rw [eq_bot_iff]
          intro x ⟨hx₁, hxy⟩
          rw [Subgroup.mem_bot]
          by_contra hx_ne
          have hstep : ∀ z : G, z ∈ Subgroup.zpowers g₁ → z ∈ Subgroup.zpowers y →
              z ≠ 1 → z ^ p = 1 → False := by
            intro z hz₁ hzy hz_ne hzp
            have hz_g₃ : z ∈ Subgroup.zpowers g₃ :=
              (mem_zpowers_pow_p_iff_of_orderOf_eq_sq hord₁ hz₁).mp hzp
            have hz_yp : z ∈ Subgroup.zpowers (y ^ p) :=
              (mem_zpowers_pow_p_iff_of_orderOf_eq_sq hord_y hzy).mp hzp
            have hyp_p : (y ^ p) ^ p = 1 := by rw [← pow_mul, ← sq, hpow_sq y]
            have hcard_z : Nat.card (Subgroup.zpowers z) = p := by
              rw [Nat.card_zpowers, orderOf_eq_prime hzp hz_ne]
            have hcard_yp : Nat.card (Subgroup.zpowers (y ^ p)) = p := by
              rw [Nat.card_zpowers, orderOf_eq_prime hyp_p hyp_ne]
            have heq_zp : Subgroup.zpowers z = Subgroup.zpowers (y ^ p) :=
              subgroup_eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz_yp)
                (by rw [hcard_z, hcard_yp])
            exact hy_not ((Subgroup.zpowers_le.mpr hz_g₃)
              (heq_zp ▸ Subgroup.mem_zpowers (y ^ p)))
          by_cases hxp : x ^ p = 1
          · exact hstep x hx₁ hxy hx_ne hxp
          · exact hstep (x ^ p) (Subgroup.pow_mem _ hx₁ p) (Subgroup.pow_mem _ hxy p)
              hxp (by rw [← pow_mul, ← sq, hpow_sq x])
        have hle_card := card_mul_card_le_of_inf_eq_bot hinf_bot
        rw [Nat.card_zpowers, Nat.card_zpowers, hord₁, hord_y, hcard] at hle_card
        have hlt_pow : p ^ 3 < p ^ 2 * p ^ 2 := by
          calc p ^ 3 = p ^ 3 * 1 := (mul_one _).symm
            _ < p ^ 3 * p := (Nat.mul_lt_mul_left (pow_pos hp_prime.pos 3)).mpr hp_prime.one_lt
            _ = p ^ 2 * p ^ 2 := by ring
        omega
      let π : G →* Subgroup.zpowers g₃ :=
        { toFun := fun y => ⟨y ^ p, hy_mem y⟩
          map_one' := Subtype.ext (one_pow p)
          map_mul' := fun x y =>
            Subtype.ext ((show Commute x y from hcomm_eq x y).mul_pow p) }
      have hπ_surj : Function.Surjective π := by
        rintro ⟨z, hz⟩
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        refine ⟨g₁ ^ n, Subtype.ext ?_⟩
        change (g₁ ^ n) ^ p = (g₁ ^ p) ^ n
        rw [← zpow_natCast (g₁ ^ n) p, ← zpow_natCast g₁ p, ← zpow_mul, ← zpow_mul, mul_comm]
      have hcard_ker : Nat.card π.ker = p ^ 2 := by
        have hmul := natCard_eq_card_ker_mul_card_of_surjective π hπ_surj
        rw [hcard, Nat.card_zpowers, hord₃] at hmul
        apply Nat.eq_of_mul_eq_mul_right hp_prime.pos
        simpa [ (by ring : p ^ 2 * p = p ^ 3) ] using hmul.symm
      have hcard_g₁ : Nat.card (Subgroup.zpowers g₁) = p ^ 2 := by
        rw [Nat.card_zpowers, hord₁]
      have hg₁_not_ker : ¬ Subgroup.zpowers g₁ ≤ π.ker := fun hle =>
        hg₁_p (congrArg Subtype.val ((MonoidHom.mem_ker).mp (hle (Subgroup.mem_zpowers g₁))))
      obtain ⟨g₂, hg₂_ker, hg₂_not⟩ :=
        exists_mem_notMem_of_card_eq_of_not_le (hcard_ker.trans hcard_g₁.symm) hg₁_not_ker
      have hg₂_p : g₂ ^ p = 1 := congrArg Subtype.val ((MonoidHom.mem_ker).mp hg₂_ker)
      have : (Subgroup.zpowers g₁).Normal := normal_of_isMulCommutative hcomm _
      have hcard_sup : Nat.card (Subgroup.zpowers g₂ ⊔ Subgroup.zpowers g₁ : Subgroup G) =
          p ^ 3 := by
        rw [natCard_zpowers_sup_eq (p := p) hg₂_not (by rw [hg₂_p]; exact Subgroup.one_mem _),
          hcard_g₁]
        ring
      have htop_sup : Subgroup.zpowers g₂ ⊔ Subgroup.zpowers g₁ = ⊤ :=
        subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcard, hcard_sup])
      refine ⟨0, 1, ⟨Or.inl rfl, Or.inr rfl⟩, ?_⟩
      refine nonempty_mulEquiv_degreeP3_of_mem_center hcard g₁ g₂ g₃
        (by rw [hZtop]; exact Subgroup.mem_top g₃)
        (by rw [ZMod.val_one, pow_one]) hg₂_p hg₃_p
        (by simp [hcomm_eq g₂ g₁]) ?_
      have hg₃_le : Subgroup.zpowers g₃ ≤ Subgroup.zpowers g₁ :=
        Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers g₁ p)
      rw [← sup_assoc, sup_comm (Subgroup.zpowers g₁) (Subgroup.zpowers g₂),
        sup_assoc, sup_of_le_left hg₃_le, htop_sup]
  · -- Non-abelian case (`¬ IsMulCommutative G`)
    let Z : Subgroup G := Subgroup.center G
    have hcardZ : Nat.card Z = p := natCard_center_of_card_eq_pow_three_of_not_comm hcard hcomm
    have hcardQ : Nat.card (G ⧸ Z) = p ^ 2 := by
      have hmul := natCard_eq_card_mul_card_quotient Z
      rw [hcard, hcardZ] at hmul
      apply Nat.eq_of_mul_eq_mul_left hp_prime.pos
      simpa [ (by ring : p * p ^ 2 = p ^ 3) ] using hmul.symm
    obtain ⟨hpowZ, hcommZ⟩ := quotient_center_not_cyclic_and_comm hcardQ hcomm
    have hz_pow_p : ∀ z ∈ Z, z ^ p = 1 := by
      intro z hz
      have hsub : (⟨z, hz⟩ : Z) ^ p = 1 := by
        rw [← hcardZ]
        exact pow_card_eq_one'
      exact congrArg Subtype.val hsub
    have hcommP : ∀ u v : G, ((u * v)⁻¹ * (v * u)) ^ p = 1 :=
      fun u v => hz_pow_p _ (hcommZ u v)
    let π : G →* Z := powCenterHom hp hpowZ hcommZ hcommP
    by_cases hall : ∀ g : G, g ^ p = 1
    · -- Non-abelian exponent-`p` case: `(a₀, a₁) = (1, 0)` (Heisenberg group `H(p^3)`)
      obtain ⟨g₁, hg₁Z⟩ := exists_notMem_of_card_lt (by rw [hcardZ, hcard]; exact hp_lt_p3)
      let H₁ : Subgroup G := Subgroup.zpowers g₁ ⊔ Z
      have hcard₁ : Nat.card H₁ = p ^ 2 := by
        rw [natCard_zpowers_sup_eq (p := p) hg₁Z (hpowZ g₁), hcardZ, sq]
      have : H₁.Normal :=
        normal_of_commutator_mem fun x y => Subgroup.mem_sup_right (hcommZ x y)
      obtain ⟨g₂, hg₂⟩ := exists_notMem_of_card_lt (by rw [hcard₁, hcard]; exact hp2_lt_p3)
      have hcard₂ : Nat.card (Subgroup.zpowers g₂ ⊔ H₁ : Subgroup G) = p ^ 3 := by
        rw [natCard_zpowers_sup_eq (p := p) hg₂ (Subgroup.mem_sup_right (hpowZ g₂)), hcard₁]
        ring
      have htop₂ : Subgroup.zpowers g₂ ⊔ H₁ = ⊤ :=
        subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcard, hcard₂])
      let g₃ : G := (g₁ * g₂)⁻¹ * (g₂ * g₁)
      have hg₃Z : g₃ ∈ Z := hcommZ g₁ g₂
      have hg₃_ne : g₃ ≠ 1 := comm_ne_one_of_zpowers_sup_eq_top hcomm htop₂
      have hg₃_p : g₃ ^ p = 1 := hall g₃
      have hcard_g₃ : Nat.card (Subgroup.zpowers g₃) = p := by
        rw [Nat.card_zpowers, orderOf_eq_prime hg₃_p hg₃_ne]
      have hzpow_g₃ : Subgroup.zpowers g₃ = Z :=
        subgroup_eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg₃Z) (by rw [hcardZ, hcard_g₃])
      refine ⟨1, 0, ⟨Or.inr rfl, Or.inl rfl⟩, ?_⟩
      refine nonempty_mulEquiv_degreeP3_of_mem_center hcard g₁ g₂ g₃ hg₃Z
        (by simp [hall g₁]) (hall g₂) hg₃_p
        (by rw [ZMod.val_one, pow_one]; dsimp [g₃]; group) ?_
      rw [hzpow_g₃, ← sup_assoc, sup_comm (Subgroup.zpowers g₁) (Subgroup.zpowers g₂),
        sup_assoc]
      exact htop₂
    · -- Non-abelian exponent-`p^2` case: `(a₀, a₁) = (1, 1)` (metacyclic group `M(p^3)`)
      push Not at hall
      obtain ⟨g₁, hg₁_p⟩ := hall
      let g₃ : G := g₁ ^ p
      have hg₃Z : g₃ ∈ Z := hpowZ g₁
      have hg₃_ne : g₃ ≠ 1 := hg₁_p
      have hg₃_p : g₃ ^ p = 1 := hz_pow_p g₃ hg₃Z
      have hord₃ : orderOf g₃ = p := orderOf_eq_prime hg₃_p hg₃_ne
      have hzpow_g₃ : Subgroup.zpowers g₃ = Z :=
        subgroup_eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg₃Z)
          (by rw [hcardZ, Nat.card_zpowers, hord₃])
      have hord₁ : orderOf g₁ = p ^ 2 := orderOf_eq_prime_sq_of_pow_p_ne_one hg₁_p (hpow_sq g₁)
      have hcard_g₁ : Nat.card (Subgroup.zpowers g₁) = p ^ 2 := by
        rw [Nat.card_zpowers, hord₁]
      have hZ_le_g₁ : Z ≤ Subgroup.zpowers g₁ := by
        rw [← hzpow_g₃, Subgroup.zpowers_le]
        exact Subgroup.npow_mem_zpowers g₁ p
      have : (Subgroup.zpowers g₁).Normal :=
        normal_of_commutator_mem fun x y => hZ_le_g₁ (hcommZ x y)
      have hπ_surj : Function.Surjective π := by
        rintro ⟨z, hz⟩
        have hz' : z ∈ Subgroup.zpowers g₃ := hzpow_g₃.symm ▸ hz
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz'
        refine ⟨g₁ ^ n, Subtype.ext ?_⟩
        change (g₁ ^ n) ^ p = (g₁ ^ p) ^ n
        rw [← zpow_natCast (g₁ ^ n) p, ← zpow_natCast g₁ p, ← zpow_mul, ← zpow_mul, mul_comm]
      have hcard_ker : Nat.card π.ker = p ^ 2 := by
        have hmul := natCard_eq_card_ker_mul_card_of_surjective π hπ_surj
        rw [hcard, hcardZ] at hmul
        apply Nat.eq_of_mul_eq_mul_right hp_prime.pos
        simpa [ (by ring : p ^ 2 * p = p ^ 3) ] using hmul.symm
      have hg₁_not_ker : ¬ Subgroup.zpowers g₁ ≤ π.ker := fun hle =>
        hg₁_p (congrArg Subtype.val ((MonoidHom.mem_ker).mp (hle (Subgroup.mem_zpowers g₁))))
      obtain ⟨y, hy_ker, hy_not⟩ :=
        exists_mem_notMem_of_card_eq_of_not_le (hcard_ker.trans hcard_g₁.symm) hg₁_not_ker
      have hy_p : y ^ p = 1 := congrArg Subtype.val ((MonoidHom.mem_ker).mp hy_ker)
      have hcard_sup : Nat.card (Subgroup.zpowers y ⊔ Subgroup.zpowers g₁ : Subgroup G) =
          p ^ 3 := by
        rw [natCard_zpowers_sup_eq (p := p) hy_not (by rw [hy_p]; exact Subgroup.one_mem _),
          hcard_g₁]
        ring
      have htop_y : Subgroup.zpowers y ⊔ Subgroup.zpowers g₁ = ⊤ :=
        subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcard, hcard_sup])
      have htop_yZ : Subgroup.zpowers y ⊔ (Subgroup.zpowers g₁ ⊔ Z) = ⊤ := by
        rwa [sup_of_le_left hZ_le_g₁]
      have hc_mem : (g₁ * y)⁻¹ * (y * g₁) ∈ Subgroup.zpowers g₃ :=
        hzpow_g₃.symm ▸ hcommZ g₁ y
      have hc_ne : (g₁ * y)⁻¹ * (y * g₁) ≠ 1 :=
        comm_ne_one_of_zpowers_sup_eq_top hcomm htop_yZ
      obtain ⟨m, hcop, hcomm_ym⟩ := exists_pow_comm_eq hg₃Z hg₃_p hc_mem hc_ne
      let g₂ : G := y ^ m
      have hg₂_p : g₂ ^ p = 1 := by
        dsimp [g₂]
        rw [← pow_mul, mul_comm, pow_mul, hy_p, one_pow]
      have htop_g₂ : Subgroup.zpowers g₂ ⊔ Subgroup.zpowers g₁ = ⊤ := by
        dsimp [g₂]
        rwa [zpowers_pow_sup_eq_of_coprime hcop (by rw [hy_p]; exact Subgroup.one_mem _)]
      refine ⟨1, 1, ⟨Or.inr rfl, Or.inr rfl⟩, ?_⟩
      refine nonempty_mulEquiv_degreeP3_of_mem_center hcard g₁ g₂ g₃ hg₃Z
        (by rw [ZMod.val_one, pow_one]) hg₂_p hg₃_p
        (by rw [ZMod.val_one, pow_one]; exact hcomm_ym) ?_
      have hg₃_le : Subgroup.zpowers g₃ ≤ Subgroup.zpowers g₁ :=
        Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers g₁ p)
      rw [← sup_assoc, sup_comm (Subgroup.zpowers g₁) (Subgroup.zpowers g₂),
        sup_assoc, sup_of_le_left hg₃_le, htop_g₂]

/-! ### Full Classification of Non-Abelian Order-$p^4$ Groups with $\lvert Z(G) \rvert = p^2$ -/

private lemma all_commutators_mem_zpowers {G : Type*} [Group G] {u v : G}
    (htop : Subgroup.zpowers v ⊔ (Subgroup.zpowers u ⊔ Subgroup.center G) = ⊤)
    (hz₀Z : (u * v)⁻¹ * (v * u) ∈ Subgroup.center G) :
    ∀ x y : G, (x * y)⁻¹ * (y * x) ∈ Subgroup.zpowers ((u * v)⁻¹ * (v * u)) := by
  let z₀ : G := (u * v)⁻¹ * (v * u)
  let C : Subgroup G := Subgroup.zpowers z₀
  have : C.Normal := normal_of_le_center (Subgroup.zpowers_le.mpr hz₀Z)
  let q : G →* G ⧸ C := QuotientGroup.mk' C
  let S : Set G := insert v (insert u (Subgroup.center G : Set G))
  have hS : Subgroup.closure S = ⊤ := by
    dsimp [S]
    rw [closure_insert_eq_zpowers_sup, closure_insert_eq_zpowers_sup,
      Subgroup.closure_eq, htop]
  have hqS : Subgroup.closure (q '' S) = ⊤ := by
    rw [← MonoidHom.map_closure, hS]
    exact Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective C)
  have hvu : q v * q u = q u * q v := by
    have hvuG : v * u = u * v * z₀ := by dsimp [z₀]; group
    have hqz₀ : q z₀ = 1 := (QuotientGroup.eq_one_iff z₀).mpr (Subgroup.mem_zpowers z₀)
    calc q v * q u = q (v * u) := (map_mul q v u).symm
      _ = q (u * v * z₀) := by rw [hvuG]
      _ = q u * q v * q z₀ := by rw [map_mul, map_mul]
      _ = q u * q v := by rw [hqz₀, mul_one]
  have hcommQ : IsMulCommutative (G ⧸ C) := by
    refine isMulCommutative_of_closure_eq_top hqS ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simp only [S, Set.mem_insert_iff, SetLike.mem_coe] at ha hb
    rcases ha with ha | ha | haZ <;> rcases hb with hb | hb | hbZ
    · subst a; subst b; rfl
    · subst a; subst b; exact hvu
    · subst a; rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hbZ v]
    · subst a; subst b; exact hvu.symm
    · subst a; subst b; rfl
    · subst a; rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hbZ u]
    · subst b; rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp haZ v).symm]
    · subst b; rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp haZ u).symm]
    · rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hbZ a]
  intro x y
  apply (QuotientGroup.eq_one_iff _).mp
  change q ((x * y)⁻¹ * (y * x)) = 1
  rw [map_mul, map_inv, map_mul, map_mul]
  have hc : q x * q y = q y * q x := @mul_comm _ ⟨hcommQ.is_comm.comm⟩ (q x) (q y)
  rw [hc, inv_mul_cancel]

private lemma pow_p_eq_one_of_not_isCyclic_card_sq {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] {Z : Subgroup G}
    (hcardZ : Nat.card Z = p ^ 2) (hncyc : ¬ IsCyclic Z) :
    ∀ z ∈ Z, z ^ p = 1 := by
  have hp : p.Prime := Fact.out
  have hexpZ : Monoid.exponent Z = p :=
    (not_isCyclic_iff_exponent_eq_prime hp hcardZ).mp hncyc
  intro z hz
  have hsub : (⟨z, hz⟩ : Z) ^ p = 1 := by
    rw [← hexpZ]
    exact Monoid.pow_exponent_eq_one (⟨z, hz⟩ : Z)
  exact congrArg Subtype.val hsub

private lemma exists_gen_of_isCyclic_card_sq {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] {Z : Subgroup G}
    (hcardZ : Nat.card Z = p ^ 2) (hcyc : IsCyclic Z) :
    ∃ z ∈ Z, orderOf z = p ^ 2 ∧ Subgroup.zpowers z = Z ∧
      z ^ p ≠ 1 ∧ (z ^ p) ^ p = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨z₀', hz₀'_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Z)
  let z : G := z₀'
  have hzZ : z ∈ Z := z₀'.2
  have hord_z : orderOf z = p ^ 2 := by
    rw [Subgroup.orderOf_coe z₀', hz₀'_ord, hcardZ]
  have hzpow_z : Subgroup.zpowers z = Z :=
    subgroup_eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hzZ)
      (by rw [hcardZ, Nat.card_zpowers, hord_z])
  have hzp_p : (z ^ p) ^ p = 1 := by
    rw [← pow_mul, ← sq, ← hord_z, pow_orderOf_eq_one]
  have hzp_ne : z ^ p ≠ 1 := by
    intro h1
    have hle := Nat.le_of_dvd hp.pos (hord_z ▸ orderOf_dvd_of_pow_eq_one h1)
    have hlt_p : p < p ^ 2 := by
      simpa [sq] using (Nat.mul_lt_mul_left hp.pos).mpr hp.one_lt
    omega
  exact ⟨z, hzZ, hord_z, hzpow_z, hzp_ne, hzp_p⟩

/-- Every non-abelian group $G$ of order $p^4$ ($p$ an odd prime) whose center has cardinality
$p^2$ is isomorphic either to `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃` for a parameter tuple
satisfying `IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃`, or to `TenthP4Group p`. -/
theorem exists_iso_of_card_eq_pow_four_of_natCard_center_eq_sq {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (α : ZMod p) {G : Type*} [Group G] (hcard : Nat.card G = p ^ 4)
    (hnc : ¬ IsMulCommutative G) (hZ : Nat.card (Subgroup.center G) = p ^ 2) :
    (∃ a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p,
      IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃ ∧
        Nonempty (G ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)) ∨
      Nonempty (G ≃* TenthP4Group p) := by
  have hp_prime : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp_prime.one_lt⟩
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 4 hp_prime.ne_zero)
  have hp_lt_p2 : p < p ^ 2 := by
    simpa [sq] using (Nat.mul_lt_mul_left hp_prime.pos).mpr hp_prime.one_lt
  have hp2_lt_p3 : p ^ 2 < p ^ 3 :=
    (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mpr (by decide)
  have hp2_lt_p4 : p ^ 2 < p ^ 4 :=
    (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mpr (by decide)
  have hp3_lt_p4 : p ^ 3 < p ^ 4 :=
    (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mpr (by decide)
  let Z : Subgroup G := Subgroup.center G
  have hcardZ : Nat.card Z = p ^ 2 := hZ
  have hcardQ : Nat.card (G ⧸ Z) = p ^ 2 := by
    have hmul := natCard_eq_card_mul_card_quotient Z
    rw [hcard, hcardZ] at hmul
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp_prime.pos 2)
    simpa [ (by ring : p ^ 2 * p ^ 2 = p ^ 4) ] using hmul.symm
  obtain ⟨hpowZ, hcommZ⟩ := quotient_center_not_cyclic_and_comm hcardQ hnc
  have hnorm_of_Z_le : ∀ {H : Subgroup G}, Z ≤ H → H.Normal :=
    fun hZH => normal_of_commutator_mem fun x y => hZH (hcommZ x y)
  obtain ⟨u, huZ⟩ := exists_notMem_of_card_lt (by rw [hcardZ, hcard]; exact hp2_lt_p4)
  let H_u : Subgroup G := Subgroup.zpowers u ⊔ Z
  have hcard_Hu : Nat.card H_u = p ^ 3 := by
    rw [natCard_zpowers_sup_eq (p := p) huZ (hpowZ u), hcardZ]
    ring
  have : H_u.Normal := hnorm_of_Z_le le_sup_right
  obtain ⟨v, hv_Hu⟩ := exists_notMem_of_card_lt (by rw [hcard_Hu, hcard]; exact hp3_lt_p4)
  have hcard_vuZ : Nat.card (Subgroup.zpowers v ⊔ H_u : Subgroup G) = p ^ 4 := by
    rw [natCard_zpowers_sup_eq (p := p) hv_Hu (Subgroup.mem_sup_right (hpowZ v)), hcard_Hu]
    ring
  have htop_vuZ : Subgroup.zpowers v ⊔ (Subgroup.zpowers u ⊔ Z) = ⊤ :=
    subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcard, hcard_vuZ])
  let z₀ : G := (u * v)⁻¹ * (v * u)
  have hz₀Z : z₀ ∈ Z := hcommZ u v
  have hz₀_ne : z₀ ≠ 1 := comm_ne_one_of_zpowers_sup_eq_top hnc htop_vuZ
  have hz₀_p : z₀ ^ p = 1 := by
    have hvu : v * u = u * v * z₀ := by dsimp [z₀]; group
    have hzc : ∀ x : G, ∀ m : ℕ, z₀ ^ m * x = x * z₀ ^ m :=
      fun x m => (Commute.pow_left (Subgroup.mem_center_iff.mp hz₀Z x).symm m).eq
    have hv_up : ∀ k : ℕ, v * u ^ k = u ^ k * v * z₀ ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc v * u ^ (k + 1) = (v * u ^ k) * u := by rw [pow_succ, mul_assoc]
          _ = (u ^ k * v * z₀ ^ k) * u := by rw [ih]
          _ = u ^ k * (v * u) * z₀ ^ k := by simp only [mul_assoc, hzc u k]
          _ = u ^ k * (u * v * z₀) * z₀ ^ k := by rw [hvu]
          _ = u ^ (k + 1) * v * z₀ ^ (k + 1) := by
                rw [pow_succ, pow_succ']
                simp only [mul_assoc]
    have hcomm_up : v * u ^ p = u ^ p * v := Subgroup.mem_center_iff.mp (hpowZ u) v
    have heq := (hv_up p).symm.trans (hcomm_up.trans (mul_one (u ^ p * v)).symm)
    exact mul_left_cancel heq
  let C : Subgroup G := Subgroup.zpowers z₀
  have hCZ : C ≤ Z := Subgroup.zpowers_le.mpr hz₀Z
  have hcardC : Nat.card C = p := by
    dsimp [C]
    rw [Nat.card_zpowers, orderOf_eq_prime hz₀_p hz₀_ne]
  have : C.Normal := normal_of_le_center hCZ
  have hcommC : ∀ x y : G, (x * y)⁻¹ * (y * x) ∈ C :=
    all_commutators_mem_zpowers htop_vuZ hz₀Z
  have hcommP : ∀ x y : G, ((x * y)⁻¹ * (y * x)) ^ p = 1 := by
    intro x y
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hcommC x y)
    rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz₀_p, one_zpow]
  let π : G →* Z := powCenterHom hp hpowZ hcommZ hcommP
  let I : Subgroup G := π.range.map Z.subtype
  have hIZ : I ≤ Z := Subgroup.map_subtype_le π.range
  have hmemI_iff : ∀ g : G, g ∈ I ↔ ∃ x : G, x ^ p = g := by
    intro g
    constructor
    · rintro ⟨⟨z, hz⟩, ⟨x, hx⟩, rfl⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x ^ p, hpowZ x⟩, ⟨x, rfl⟩, rfl⟩
  have hcardI_eq_range : Nat.card I = Nat.card π.range :=
    (Nat.card_congr (π.range.equivMapOfInjective Z.subtype Subtype.coe_injective)).symm
  have hmul_ker_I : Nat.card G = Nat.card π.ker * Nat.card I := by
    rw [hcardI_eq_range]
    exact natCard_eq_card_ker_mul_card_range π
  have hdvd_I : Nat.card I ∣ p ^ 2 := hcardZ ▸ Subgroup.card_dvd_of_le hIZ
  obtain ⟨kI, hkI_le, hkI⟩ := (Nat.dvd_prime_pow hp_prime).mp hdvd_I
  interval_cases kI
  · -- Case 1: `Nat.card I = 1` (`∀ g : G, g ^ p = 1`) -> `(0, 0, 1, 0, 0, 0)`
    rw [pow_zero] at hkI
    have hI_bot : I = ⊥ := Subgroup.card_eq_one.mp hkI
    have hall : ∀ g : G, g ^ p = 1 := fun g =>
      Subgroup.mem_bot.mp (hI_bot ▸ (hmemI_iff (g ^ p)).mpr ⟨g, rfl⟩)
    obtain ⟨g₃, hg₃Z, hg₃C⟩ :=
      exists_mem_notMem_of_card_lt C Z (by rw [hcardC, hcardZ]; exact hp_lt_p2)
    have hcard_g₃C : Nat.card (Subgroup.zpowers g₃ ⊔ C : Subgroup G) = p ^ 2 := by
      rw [natCard_zpowers_sup_eq (p := p) hg₃C (by rw [hall g₃]; exact C.one_mem), hcardC, sq]
    have hZgen : Subgroup.zpowers g₃ ⊔ C = Z :=
      subgroup_eq_of_le_of_card_ge (sup_le (Subgroup.zpowers_le.mpr hg₃Z) hCZ)
        (by rw [hcardZ, hcard_g₃C])
    refine Or.inl ⟨0, 0, 1, 0, 0, 0, by simp, ?_⟩
    exact nonempty_mulEquiv_degreeP4_of_mem_center hp hcard u v g₃ z₀ hg₃Z hz₀Z
      (by simp [hall u]) (by simp [hall v]) (hall g₃) hz₀_p
      (by rw [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one]; dsimp [z₀]; group)
      hZgen htop_vuZ
  · -- Case 3: `Nat.card I = p` (`Nat.card π.ker = p ^ 3`)
    rw [pow_one] at hkI
    have hcard_ker : Nat.card π.ker = p ^ 3 := by
      rw [hcard, hkI] at hmul_ker_I
      apply Nat.eq_of_mul_eq_mul_right hp_prime.pos
      simpa [ (by ring : p ^ 3 * p = p ^ 4) ] using hmul_ker_I.symm
    by_cases hZcyc : IsCyclic Z
    · -- Subcase 3a: `Nat.card I = p` and `IsCyclic Z` -> `(0, 0, 0, 0, 1, 1)`
      obtain ⟨g₂, hg₂Z, hord_g₂, hzpow_g₂, hg₄_ne, hg₄_p⟩ :=
        exists_gen_of_isCyclic_card_sq hcardZ hZcyc
      let g₄ : G := g₂ ^ p
      have hg₄Z : g₄ ∈ Z := Z.pow_mem hg₂Z p
      have hz₀_in_g₄ : z₀ ∈ Subgroup.zpowers g₄ :=
        (mem_zpowers_pow_p_iff_of_orderOf_eq_sq hord_g₂ (hzpow_g₂.symm ▸ hz₀Z)).mp hz₀_p
      have hC_eq_g₄ : C = Subgroup.zpowers g₄ := by
        refine subgroup_eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz₀_in_g₄) ?_
        rw [hcardC, Nat.card_zpowers, orderOf_eq_prime hg₄_p hg₄_ne]
      obtain ⟨g₁, hg₁_ker, hg₁Z⟩ :=
        exists_mem_notMem_of_card_lt Z π.ker (by rw [hcardZ, hcard_ker]; exact hp2_lt_p3)
      have hg₁_p : g₁ ^ p = 1 := congrArg Subtype.val ((MonoidHom.mem_ker).mp hg₁_ker)
      let H₁ : Subgroup G := Subgroup.zpowers g₁ ⊔ Z
      have hcard_H₁ : Nat.card H₁ = p ^ 3 := by
        rw [natCard_zpowers_sup_eq (p := p) hg₁Z (hpowZ g₁), hcardZ]
        ring
      have : H₁.Normal := hnorm_of_Z_le le_sup_right
      have hH₁_not_le_ker : ¬ H₁ ≤ π.ker := fun hle =>
        hg₄_ne (congrArg Subtype.val ((MonoidHom.mem_ker).mp (hle (Subgroup.mem_sup_right hg₂Z))))
      obtain ⟨w, hw_ker, hw_not_H₁⟩ :=
        exists_mem_notMem_of_card_eq_of_not_le (hcard_ker.trans hcard_H₁.symm) hH₁_not_le_ker
      have hw_p : w ^ p = 1 := congrArg Subtype.val ((MonoidHom.mem_ker).mp hw_ker)
      have hcard_wH₁ : Nat.card (Subgroup.zpowers w ⊔ H₁ : Subgroup G) = p ^ 4 := by
        rw [natCard_zpowers_sup_eq (p := p) hw_not_H₁ (by rw [hw_p]; exact H₁.one_mem), hcard_H₁]
        ring
      have htop_wH₁ : Subgroup.zpowers w ⊔ (Subgroup.zpowers g₁ ⊔ Z) = ⊤ :=
        subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcard, hcard_wH₁])
      have hc_mem : (g₁ * w)⁻¹ * (w * g₁) ∈ Subgroup.zpowers g₄ :=
        hC_eq_g₄ ▸ hcommC g₁ w
      have hc_ne : (g₁ * w)⁻¹ * (w * g₁) ≠ 1 :=
        comm_ne_one_of_zpowers_sup_eq_top hnc htop_wH₁
      obtain ⟨m, hcop, hcomm_wm⟩ := exists_pow_comm_eq hg₄Z hg₄_p hc_mem hc_ne
      let g₃ : G := w ^ m
      have hg₃_p : g₃ ^ p = 1 := by
        dsimp [g₃]
        rw [← pow_mul, mul_comm, pow_mul, hw_p, one_pow]
      have htop_g₃ : Subgroup.zpowers g₃ ⊔ (Subgroup.zpowers g₁ ⊔ Z) = ⊤ := by
        dsimp [g₃]
        rwa [zpowers_pow_sup_eq_of_coprime hcop (by rw [hw_p]; exact H₁.one_mem)]
      have hcl : Subgroup.closure {g₁, g₂, g₃, g₄} = ⊤ := by
        have hg₄_le_g₂ : Subgroup.zpowers g₄ ≤ Subgroup.zpowers g₂ :=
          Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers g₂ p)
        rw [closure_insert_eq_zpowers_sup, closure_insert_eq_zpowers_sup,
          closure_insert_eq_zpowers_sup, ← Subgroup.zpowers_eq_closure g₄,
          sup_comm (Subgroup.zpowers g₃) (Subgroup.zpowers g₄),
          ← sup_assoc (Subgroup.zpowers g₂), sup_of_le_left hg₄_le_g₂, hzpow_g₂,
          sup_comm Z (Subgroup.zpowers g₃), ← sup_assoc,
          sup_comm (Subgroup.zpowers g₁) (Subgroup.zpowers g₃), sup_assoc, htop_g₃]
      refine Or.inl ⟨0, 0, 0, 0, 1, 1, by simp, ?_⟩
      exact ⟨(DegreeP4Group.mulEquivOfCardEq hp g₁ g₂ g₃ g₄
        (by simp [hg₁_p])
        (by rw [ZMod.val_one, pow_one])
        hg₃_p hg₄_p
        (Subgroup.mem_center_iff.mp hg₄Z g₁).symm
        (Subgroup.mem_center_iff.mp hg₄Z g₂).symm
        (Subgroup.mem_center_iff.mp hg₄Z g₃).symm
        (Subgroup.mem_center_iff.mp hg₂Z g₃)
        (by rw [ZMod.val_one, pow_one]; exact hcomm_wm)
        (by simp [(Subgroup.mem_center_iff.mp hg₂Z g₁).symm])
        hcl hcard).symm⟩
    · -- Subcase 3b: `Nat.card I = p` and `¬ IsCyclic Z`
      have hz_pow_p : ∀ z ∈ Z, z ^ p = 1 :=
        pow_p_eq_one_of_not_isCyclic_card_sq hcardZ hZcyc
      have hZ_le_ker : Z ≤ π.ker := fun z hz =>
        (MonoidHom.mem_ker).mpr (Subtype.ext (hz_pow_p z hz))
      obtain ⟨w, hw_ker, hwZ⟩ :=
        exists_mem_notMem_of_card_lt Z π.ker (by rw [hcardZ, hcard_ker]; exact hp2_lt_p3)
      have hw_p : w ^ p = 1 := congrArg Subtype.val ((MonoidHom.mem_ker).mp hw_ker)
      have hcard_wZ : Nat.card (Subgroup.zpowers w ⊔ Z : Subgroup G) = p ^ 3 := by
        rw [natCard_zpowers_sup_eq (p := p) hwZ (hpowZ w), hcardZ]
        ring
      have hwZ_eq_ker : Subgroup.zpowers w ⊔ Z = π.ker :=
        subgroup_eq_of_le_of_card_ge (sup_le (Subgroup.zpowers_le.mpr hw_ker) hZ_le_ker)
          (by rw [hcard_ker, hcard_wZ])
      have hbuild : ∀ g₄ ∈ I, g₄ ≠ 1 →
          ∃ g₁ g₂ : G, g₁ ^ p = g₄ ∧ g₂ ^ p = 1 ∧ g₂ * g₁ = g₁ * g₂ * z₀ ∧
            Subgroup.zpowers g₂ ⊔ (Subgroup.zpowers g₁ ⊔ Z) = ⊤ := by
        intro g₄ hg₄I hg₄_ne
        obtain ⟨g₁, hg₁_p⟩ := (hmemI_iff g₄).mp hg₄I
        have hg₁_not_ker : g₁ ∉ π.ker := fun hmem =>
          hg₄_ne (hg₁_p.symm.trans (congrArg Subtype.val ((MonoidHom.mem_ker).mp hmem)))
        have hg₁Z : g₁ ∉ Z := fun hz => hg₁_not_ker (hZ_le_ker hz)
        let H₁ : Subgroup G := Subgroup.zpowers g₁ ⊔ Z
        have hcard_H₁ : Nat.card H₁ = p ^ 3 := by
          rw [natCard_zpowers_sup_eq (p := p) hg₁Z (hpowZ g₁), hcardZ]
          ring
        have : H₁.Normal := hnorm_of_Z_le le_sup_right
        have hw_not_H₁ : w ∉ H₁ := by
          intro hwH₁
          have hker_le_H₁ : π.ker ≤ H₁ := by
            rw [← hwZ_eq_ker]
            exact sup_le (Subgroup.zpowers_le.mpr hwH₁) le_sup_right
          have heq := subgroup_eq_of_le_of_card_ge hker_le_H₁ (by rw [hcard_H₁, hcard_ker])
          exact hg₁_not_ker (heq.symm ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers g₁))
        have hcard_wH₁ : Nat.card (Subgroup.zpowers w ⊔ H₁ : Subgroup G) = p ^ 4 := by
          rw [natCard_zpowers_sup_eq (p := p) hw_not_H₁ (by rw [hw_p]; exact H₁.one_mem),
            hcard_H₁]
          ring
        have htop_wH₁ : Subgroup.zpowers w ⊔ (Subgroup.zpowers g₁ ⊔ Z) = ⊤ :=
          subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcard, hcard_wH₁])
        have hc_ne : (g₁ * w)⁻¹ * (w * g₁) ≠ 1 :=
          comm_ne_one_of_zpowers_sup_eq_top hnc htop_wH₁
        obtain ⟨m, hcop, hcomm_wm⟩ := exists_pow_comm_eq hz₀Z hz₀_p (hcommC g₁ w) hc_ne
        let g₂ : G := w ^ m
        have hg₂_p : g₂ ^ p = 1 := by
          dsimp [g₂]
          rw [← pow_mul, mul_comm, pow_mul, hw_p, one_pow]
        have htop_g₂ : Subgroup.zpowers g₂ ⊔ (Subgroup.zpowers g₁ ⊔ Z) = ⊤ := by
          dsimp [g₂]
          rwa [zpowers_pow_sup_eq_of_coprime hcop (by rw [hw_p]; exact H₁.one_mem)]
        exact ⟨g₁, g₂, hg₁_p, hg₂_p, hcomm_wm, htop_g₂⟩
      by_cases hIC : I = C
      · -- Sub-branch 3b(i): `I = C` -> `(0, 0, 1, 1, 0, 0)`
        have hz₀I : z₀ ∈ I := hIC ▸ Subgroup.mem_zpowers z₀
        obtain ⟨g₁, g₂, hg₁_p, hg₂_p, hg₂₁, htop_g₂⟩ := hbuild z₀ hz₀I hz₀_ne
        obtain ⟨g₃, hg₃Z, hg₃C⟩ :=
          exists_mem_notMem_of_card_lt C Z (by rw [hcardC, hcardZ]; exact hp_lt_p2)
        have hcard_g₃C : Nat.card (Subgroup.zpowers g₃ ⊔ C : Subgroup G) = p ^ 2 := by
          rw [natCard_zpowers_sup_eq (p := p) hg₃C (by rw [hz_pow_p g₃ hg₃Z]; exact C.one_mem),
            hcardC, sq]
        have hZgen : Subgroup.zpowers g₃ ⊔ C = Z :=
          subgroup_eq_of_le_of_card_ge (sup_le (Subgroup.zpowers_le.mpr hg₃Z) hCZ)
            (by rw [hcardZ, hcard_g₃C])
        refine Or.inl ⟨0, 0, 1, 1, 0, 0, by simp, ?_⟩
        exact nonempty_mulEquiv_degreeP4_of_mem_center hp hcard g₁ g₂ g₃ z₀ hg₃Z hz₀Z
          (by rw [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, hg₁_p])
          (by rw [ZMod.val_zero, pow_zero, hg₂_p])
          (hz_pow_p g₃ hg₃Z) hz₀_p
          (by rw [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one, hg₂₁])
          hZgen htop_g₂
      · -- Sub-branch 3b(ii): `I ≠ C` -> `(1, 0, 0, 1, 0, 0)`
        obtain ⟨g₄, hg₄I, hg₄_bot⟩ := exists_mem_notMem_of_card_lt ⊥ I
          (by rw [Subgroup.card_bot, hkI]; exact hp_prime.one_lt)
        have hg₄_ne : g₄ ≠ 1 := fun h1 => hg₄_bot (Subgroup.mem_bot.mpr h1)
        have hg₄Z : g₄ ∈ Z := hIZ hg₄I
        have hg₄_p : g₄ ^ p = 1 := hz_pow_p g₄ hg₄Z
        obtain ⟨g₁, g₂, hg₁_p, hg₂_p, hg₂₁, htop_g₂⟩ := hbuild g₄ hg₄I hg₄_ne
        have hzpow_g₄ : Subgroup.zpowers g₄ = I :=
          subgroup_eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg₄I)
            (by rw [hkI, Nat.card_zpowers, orderOf_eq_prime hg₄_p hg₄_ne])
        have hg₄_not_C : g₄ ∉ C := by
          intro hg₄C
          have hI_le_C : I ≤ C := by
            rw [← hzpow_g₄, Subgroup.zpowers_le]
            exact hg₄C
          exact hIC (subgroup_eq_of_le_of_card_ge hI_le_C (by rw [hcardC, hkI]))
        have hcard_g₄C : Nat.card (Subgroup.zpowers g₄ ⊔ C : Subgroup G) = p ^ 2 := by
          rw [natCard_zpowers_sup_eq (p := p) hg₄_not_C (by rw [hg₄_p]; exact C.one_mem),
            hcardC, sq]
        have hZgen : Subgroup.zpowers z₀ ⊔ Subgroup.zpowers g₄ = Z := by
          rw [sup_comm]
          exact subgroup_eq_of_le_of_card_ge (sup_le (Subgroup.zpowers_le.mpr hg₄Z) hCZ)
            (by rw [hcardZ, hcard_g₄C])
        refine Or.inl ⟨1, 0, 0, 1, 0, 0, by simp, ?_⟩
        exact nonempty_mulEquiv_degreeP4_of_mem_center hp hcard g₁ g₂ z₀ g₄ hz₀Z hg₄Z
          (by rw [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, hg₁_p])
          (by rw [ZMod.val_zero, pow_zero, hg₂_p])
          hz₀_p hg₄_p
          (by rw [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one, hg₂₁])
          hZgen htop_g₂
  · -- Case 2: `Nat.card I = p ^ 2` (`I = Z`, `Nat.card π.ker = p ^ 2`)
    have hIZ_eq : I = Z :=
      subgroup_eq_of_le_of_card_ge hIZ (by rw [hcardZ, hkI])
    have hcard_ker : Nat.card π.ker = p ^ 2 := by
      rw [hcard, hkI] at hmul_ker_I
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hp_prime.pos 2)
      simpa [ (by ring : p ^ 2 * p ^ 2 = p ^ 4) ] using hmul_ker_I.symm
    by_cases hZcyc : IsCyclic Z
    · -- Subcase 2a: `Nat.card I = p ^ 2` and `IsCyclic Z` -> `TenthP4Group p`
      obtain ⟨z, hzZ, hord_z, hzpow_z, hzp_ne, hzp_p⟩ :=
        exists_gen_of_isCyclic_card_sq hcardZ hZcyc
      obtain ⟨g₁, hg₁_p⟩ := (hmemI_iff z).mp (hIZ_eq.symm ▸ hzZ)
      have hg₁_p3 : g₁ ^ (p ^ 3) = 1 := by
        calc g₁ ^ (p ^ 3) = (g₁ ^ p) ^ (p ^ 2) := by rw [← pow_mul, (by ring : p * p ^ 2 = p ^ 3)]
          _ = z ^ orderOf z := by rw [hg₁_p, hord_z]
          _ = 1 := pow_orderOf_eq_one z
      have hord_g₁ : orderOf g₁ = p ^ 3 := by
        obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow hp_prime).mp (orderOf_dvd_of_pow_eq_one hg₁_p3)
        have hk3 : k = 3 := by
          by_contra hne
          have hkle2 : k ≤ 2 := by omega
          have hgp2 : g₁ ^ (p ^ 2) = 1 :=
            orderOf_dvd_iff_pow_eq_one.mp (hk ▸ pow_dvd_pow p hkle2)
          have hzp : z ^ p = 1 := by rw [← hg₁_p, ← pow_mul, ← sq, hgp2]
          exact hzp_ne hzp
        rw [hk, hk3]
      have hcard_g₁ : Nat.card (Subgroup.zpowers g₁) = p ^ 3 := by
        rw [Nat.card_zpowers, hord_g₁]
      have hZ_le_g₁ : Z ≤ Subgroup.zpowers g₁ := by
        rw [← hzpow_z, Subgroup.zpowers_le, ← hg₁_p]
        exact Subgroup.npow_mem_zpowers g₁ p
      have : (Subgroup.zpowers g₁).Normal := hnorm_of_Z_le hZ_le_g₁
      obtain ⟨y, hy_not⟩ :=
        exists_notMem_of_card_lt (by rw [hcard_g₁, hcard]; exact hp3_lt_p4)
      have hypZ : y ^ p ∈ Z := hpowZ y
      obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hzpow_z.symm ▸ hypZ)
      let w : G := y * (g₁ ^ r)⁻¹
      have hw_not : w ∉ Subgroup.zpowers g₁ := by
        intro hw_in
        have hy_eq : y = w * g₁ ^ r := by dsimp [w]; group
        have hy_in : w * g₁ ^ r ∈ Subgroup.zpowers g₁ :=
          (Subgroup.zpowers g₁).mul_mem hw_in (Subgroup.zpow_mem_zpowers g₁ r)
        rw [← hy_eq] at hy_in
        exact hy_not hy_in
      have hw_p : w ^ p = 1 := by
        have hπ_eq : π (g₁ ^ r) = π y := by
          apply Subtype.ext
          rw [map_zpow, Subgroup.coe_zpow]
          change (g₁ ^ p) ^ r = y ^ p
          rw [hg₁_p, hr]
        have hπw : π w = 1 := by
          dsimp [w]
          rw [map_mul, map_inv, hπ_eq, mul_inv_cancel]
        exact congrArg Subtype.val hπw
      have hcard_wg₁ : Nat.card (Subgroup.zpowers w ⊔ Subgroup.zpowers g₁ : Subgroup G) =
          p ^ 4 := by
        rw [natCard_zpowers_sup_eq (p := p) hw_not (by rw [hw_p]; exact Subgroup.one_mem _),
          hcard_g₁]
        ring
      have htop_wg₁ : Subgroup.zpowers w ⊔ Subgroup.zpowers g₁ = ⊤ :=
        subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcard, hcard_wg₁])
      have htop_wg₁Z : Subgroup.zpowers w ⊔ (Subgroup.zpowers g₁ ⊔ Z) = ⊤ := by
        rwa [sup_of_le_left hZ_le_g₁]
      let g₄ : G := g₁ ^ (p ^ 2)
      have hg₄_eq_zp : g₄ = z ^ p := by
        dsimp [g₄]
        rw [sq, pow_mul, hg₁_p]
      have hg₄Z : g₄ ∈ Z := hg₄_eq_zp ▸ Z.pow_mem hzZ p
      have hg₄_p : g₄ ^ p = 1 := hg₄_eq_zp ▸ hzp_p
      have hg₄_ne : g₄ ≠ 1 := hg₄_eq_zp ▸ hzp_ne
      have hz₀_in_g₄ : z₀ ∈ Subgroup.zpowers g₄ := by
        rw [hg₄_eq_zp]
        exact (mem_zpowers_pow_p_iff_of_orderOf_eq_sq hord_z (hzpow_z.symm ▸ hz₀Z)).mp hz₀_p
      have hC_eq_g₄ : C = Subgroup.zpowers g₄ := by
        refine subgroup_eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz₀_in_g₄) ?_
        rw [hcardC, Nat.card_zpowers, orderOf_eq_prime hg₄_p hg₄_ne]
      have hc_mem : (g₁ * w)⁻¹ * (w * g₁) ∈ Subgroup.zpowers g₄ :=
        hC_eq_g₄ ▸ hcommC g₁ w
      have hc_ne : (g₁ * w)⁻¹ * (w * g₁) ≠ 1 :=
        comm_ne_one_of_zpowers_sup_eq_top hnc htop_wg₁Z
      obtain ⟨m, hcop, hcomm_wm⟩ := exists_pow_comm_eq hg₄Z hg₄_p hc_mem hc_ne
      let g₂ : G := w ^ m
      have hg₂_p : g₂ ^ p = 1 := by
        dsimp [g₂]
        rw [← pow_mul, mul_comm, pow_mul, hw_p, one_pow]
      have hg₂₁ : g₂ * g₁ = g₁ ^ (1 + p ^ 2) * g₂ := by
        calc g₂ * g₁ = g₁ * (g₂ * g₄) := by rw [hcomm_wm, mul_assoc]
          _ = g₁ * (g₄ * g₂) := by rw [Subgroup.mem_center_iff.mp hg₄Z g₂]
          _ = (g₁ * g₁ ^ (p ^ 2)) * g₂ := by dsimp [g₄]; rw [mul_assoc]
          _ = g₁ ^ (1 + p ^ 2) * g₂ := by rw [pow_add, pow_one]
      have htop_g₂g₁ : Subgroup.zpowers g₂ ⊔ Subgroup.zpowers g₁ = ⊤ := by
        dsimp [g₂]
        rwa [zpowers_pow_sup_eq_of_coprime hcop (by rw [hw_p]; exact Subgroup.one_mem _)]
      have hcl : Subgroup.closure {g₁, g₂} = ⊤ := by
        rw [closure_insert_eq_zpowers_sup, ← Subgroup.zpowers_eq_closure g₂,
          sup_comm, htop_g₂g₁]
      exact Or.inr ⟨(TenthP4Group.mulEquivOfCardEq g₁ g₂ hg₁_p3 hg₂_p hg₂₁ hcl hcard).symm⟩
    · -- Subcase 2b: `Nat.card I = p ^ 2` and `¬ IsCyclic Z` -> `(1, 1, 0, 0, 1, 0)`
      have hz_pow_p : ∀ z ∈ Z, z ^ p = 1 :=
        pow_p_eq_one_of_not_isCyclic_card_sq hcardZ hZcyc
      have hZ_le_ker : Z ≤ π.ker := fun z hz =>
        (MonoidHom.mem_ker).mpr (Subtype.ext (hz_pow_p z hz))
      have hker_eq_Z : Z = π.ker :=
        subgroup_eq_of_le_of_card_ge hZ_le_ker (by rw [hcard_ker, hcardZ])
      let g₃ : G := z₀
      obtain ⟨g₁, hg₁_p⟩ := (hmemI_iff g₃).mp (hIZ_eq.symm ▸ hz₀Z)
      have hg₁_not_Z : g₁ ∉ Z := fun hg₁Z =>
        hz₀_ne (hg₁_p.symm.trans (hz_pow_p g₁ hg₁Z))
      let H₁ : Subgroup G := Subgroup.zpowers g₁ ⊔ Z
      have hcard_H₁ : Nat.card H₁ = p ^ 3 := by
        rw [natCard_zpowers_sup_eq (p := p) hg₁_not_Z (hpowZ g₁), hcardZ]
        ring
      have : H₁.Normal := hnorm_of_Z_le le_sup_right
      obtain ⟨w, hw_not_H₁⟩ :=
        exists_notMem_of_card_lt (by rw [hcard_H₁, hcard]; exact hp3_lt_p4)
      have hcard_wH₁ : Nat.card (Subgroup.zpowers w ⊔ H₁ : Subgroup G) = p ^ 4 := by
        rw [natCard_zpowers_sup_eq (p := p) hw_not_H₁ (Subgroup.mem_sup_right (hpowZ w)),
          hcard_H₁]
        ring
      have htop_wH₁ : Subgroup.zpowers w ⊔ (Subgroup.zpowers g₁ ⊔ Z) = ⊤ :=
        subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcard, hcard_wH₁])
      have hc_ne : (g₁ * w)⁻¹ * (w * g₁) ≠ 1 :=
        comm_ne_one_of_zpowers_sup_eq_top hnc htop_wH₁
      obtain ⟨m, hcop, hcomm_wm⟩ := exists_pow_comm_eq hz₀Z hz₀_p (hcommC g₁ w) hc_ne
      let g₂ : G := w ^ m
      have hg₂_not_H₁ : g₂ ∉ H₁ :=
        pow_notMem_of_coprime hcop (Subgroup.mem_sup_right (hpowZ w)) hw_not_H₁
      have htop_g₂ : Subgroup.zpowers g₂ ⊔ (Subgroup.zpowers g₁ ⊔ Z) = ⊤ := by
        dsimp [g₂]
        rwa [zpowers_pow_sup_eq_of_coprime hcop (Subgroup.mem_sup_right (hpowZ w))]
      let g₄ : G := g₂ ^ p
      have hg₄Z : g₄ ∈ Z := hpowZ g₂
      have hg₄_p : g₄ ^ p = 1 := hz_pow_p g₄ hg₄Z
      have hg₄_not_C : g₄ ∉ C := by
        intro hg₄C
        obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hg₄C
        have hπ_eq : π (g₁ ^ r) = π g₂ := by
          apply Subtype.ext
          rw [map_zpow, Subgroup.coe_zpow]
          change (g₁ ^ p) ^ r = g₂ ^ p
          rw [hg₁_p, hr]
        have hmem_ker : g₂ * (g₁ ^ r)⁻¹ ∈ π.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hπ_eq, mul_inv_cancel]
        have hmem_Z : g₂ * (g₁ ^ r)⁻¹ ∈ Z := hker_eq_Z.symm ▸ hmem_ker
        have heq : g₂ = (g₂ * (g₁ ^ r)⁻¹) * g₁ ^ r := by group
        have hg₂_in : (g₂ * (g₁ ^ r)⁻¹) * g₁ ^ r ∈ H₁ :=
          H₁.mul_mem (Subgroup.mem_sup_right hmem_Z)
            (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers g₁ r))
        rw [← heq] at hg₂_in
        exact hg₂_not_H₁ hg₂_in
      have hcard_g₄C : Nat.card (Subgroup.zpowers g₄ ⊔ C : Subgroup G) = p ^ 2 := by
        rw [natCard_zpowers_sup_eq (p := p) hg₄_not_C (by rw [hg₄_p]; exact C.one_mem),
          hcardC, sq]
      have hZgen : Subgroup.zpowers g₃ ⊔ Subgroup.zpowers g₄ = Z := by
        rw [sup_comm]
        exact subgroup_eq_of_le_of_card_ge (sup_le (Subgroup.zpowers_le.mpr hg₄Z) hCZ)
          (by rw [hcardZ, hcard_g₄C])
      refine Or.inl ⟨1, 1, 0, 0, 1, 0, by simp, ?_⟩
      exact nonempty_mulEquiv_degreeP4_of_mem_center hp hcard g₁ g₂ g₃ g₄ hz₀Z hg₄Z
        (by rw [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one, hg₁_p])
        (by rw [ZMod.val_one, pow_one]) hz₀_p hg₄_p
        (by rw [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one, hcomm_wm])
        hZgen htop_g₂

end Papers.arxiv_2403_02442
