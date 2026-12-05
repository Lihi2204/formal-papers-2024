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
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2403_02442.BurnsideClassTwo

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Burnside's Classification of Non-Abelian Groups of Order $p^4$ ($p > 2$)

This module completes Burnside's classification of finite non-abelian groups of order $p^4$ for an
odd prime $p$ under standard Lean axioms. Combining the nilpotency-class-three (center-order-$p$)
reduction and generator normalization proved here with the center-order-$p^2$ classification from
`Papers.arxiv_2403_02442.BurnsideClassTwo`, every non-abelian group of order $p^4$ ($p > 2$) is
shown to be isomorphic either to `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃` for one of the nine canonical
parameter tuples satisfying `IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃` (where $\alpha \in
\mathbb{Z}/p\mathbb{Z}$ is any quadratic non-residue modulo $p$), or to the tenth group
`TenthP4Group p`.

## Main declarations

- `Papers.arxiv_2403_02442.exists_not_isSquare_zmod`:
  for every odd prime $p$, there exists a quadratic non-residue $\alpha \in \mathbb{Z}/p\mathbb{Z}$.
- `Papers.arxiv_2403_02442.exists_eq_sq_or_eq_mul_sq_zmod`:
  square-coset dichotomy in $(\mathbb{Z}/p\mathbb{Z})^\times$ for an odd prime $p$ and quadratic
  non-residue $\alpha$: every nonzero $b \in \mathbb{Z}/p\mathbb{Z}$ satisfies $b = x^2$ or
  $b = \alpha x^2$ for some $x \neq 0$.
- `Papers.arxiv_2403_02442.exists_iso_degreeP4_raw_of_natCard_center_eq_p`:
  every group of order $p^4$ ($p > 2$) with center of order $p$ is isomorphic to
  `DegreeP4Group p 1 0 0 b₁ b₂ 1` for some $b_1, b_2 \in \mathbb{Z}/p\mathbb{Z}$.
- `Papers.arxiv_2403_02442.exists_iso_table1_of_degreeP4_raw`:
  for any odd prime $p$, quadratic non-residue $\alpha \in \mathbb{Z}/p\mathbb{Z}$, and parameters
  $b_1, b_2 \in \mathbb{Z}/p\mathbb{Z}$, `DegreeP4Group p 1 0 0 b₁ b₂ 1` is isomorphic to
  `DegreeP4Group p a₀ a₁ b₀ b₁' b₂' b₃` for a parameter tuple satisfying
  `IsTable1Param p α a₀ a₁ b₀ b₁' b₂' b₃`.
- `Papers.arxiv_2403_02442.exists_iso_of_card_eq_pow_four_of_natCard_center_eq_p`:
  every group of order $p^4$ ($p > 2$) with center of order $p$ is isomorphic to
  `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃` for some tuple satisfying
  `IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃`.
- `Papers.arxiv_2403_02442.exists_iso_table1_or_tenthP4Group`:
  Burnside's full classification of non-abelian groups of order $p^4$ for odd primes $p$.
- `Papers.arxiv_2403_02442.card_eq_pow_four_and_not_isMulCommutative_iff`:
  two-way characterization of finite non-abelian groups of order $p^4$ ($p > 2$) up to
  isomorphism.

## Source correspondence

- `GaloisResearchPaper.tex`:
  - Introduction and Table 1 (lines 51--58, 74--106): Burnside's ten non-abelian groups of order
    $p^4$ for odd primes $p$, including the four class-three groups of center order $p$
    corresponding to rows `(xv)` (split across $p = 3$ and $p > 3$), `(xi)`, `(xii)`, and `(xiii)`,
    together with the six class-two groups of center order $p^2$.
-/

public section

namespace Papers.arxiv_2403_02442

/-! ### Quadratic Non-Residue Helpers on $\mathbb{Z}/p\mathbb{Z}$ for Odd Primes $p$ -/

/-- For every odd prime $p$, there exists an element $\alpha \in \mathbb{Z}/p\mathbb{Z}$ that is
not a square. -/
theorem exists_not_isSquare_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ α : ZMod p, ¬ IsSquare α := by
  refine FiniteField.exists_nonsquare ?_
  rwa [ZMod.ringChar_zmod_n]

/-- For an odd prime $p$, a quadratic non-residue $\alpha \in \mathbb{Z}/p\mathbb{Z}$, and any
nonzero $b \in \mathbb{Z}/p\mathbb{Z}$, either $b = x^2$ or $b = \alpha x^2$ for some nonzero
$x \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_eq_sq_or_eq_mul_sq_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {α : ZMod p} (hα : ¬ IsSquare α) {b : ZMod p} (hb : b ≠ 0) :
    (∃ x : ZMod p, x ≠ 0 ∧ b = x ^ 2) ∨ (∃ x : ZMod p, x ≠ 0 ∧ b = α * x ^ 2) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hα_ne : α ≠ 0 := fun h0 => hα ⟨0, by simp [h0]⟩
  have hα_pow : α ^ (Fintype.card (ZMod p) / 2) = -1 := by
    refine (FiniteField.pow_dichotomy hchar hα_ne).resolve_left ?_
    rwa [← FiniteField.isSquare_iff hchar hα_ne]
  rcases FiniteField.pow_dichotomy hchar hb with hb_pos | hb_neg
  · obtain ⟨x, rfl⟩ := (FiniteField.isSquare_iff hchar hb).mpr hb_pos
    have hx_ne : x ≠ 0 := fun hx0 => hb (by simp [hx0])
    exact Or.inl ⟨x, hx_ne, by ring⟩
  · have hba_ne : b * α⁻¹ ≠ 0 := mul_ne_zero hb (inv_ne_zero hα_ne)
    have hba_pow : (b * α⁻¹) ^ (Fintype.card (ZMod p) / 2) = 1 := by
      rw [mul_pow, inv_pow, hb_neg, hα_pow, inv_neg, inv_one, neg_mul_neg, mul_one]
    obtain ⟨x, hx⟩ := (FiniteField.isSquare_iff hchar hba_ne).mpr hba_pow
    have hx_ne : x ≠ 0 := fun hx0 => hba_ne (by simp [hx, hx0])
    refine Or.inr ⟨x, hx_ne, ?_⟩
    calc b = α * (b * α⁻¹) := by rw [mul_comm b α⁻¹, ← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
      _ = α * x ^ 2 := by rw [hx, sq]

private lemma zmod_three_eq_two_of_not_isSquare {α : ZMod 3} (hα : ¬ IsSquare α) : α = 2 := by
  fin_cases α
  · exact False.elim (hα ⟨0, rfl⟩)
  · exact False.elim (hα ⟨1, rfl⟩)
  · rfl

/-! ### Finite Subgroup, Nilpotency, and Arithmetic Helpers -/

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

private lemma exists_mem_notMem_of_card_lt {G : Type*} [Group G] [Finite G]
    (A B : Subgroup G) (hlt : Nat.card A < Nat.card B) : ∃ b ∈ B, b ∉ A := by
  by_contra h
  push Not at h
  have hle : B ≤ A := fun x hx => h x hx
  exact not_le_of_gt hlt (Subgroup.card_le_of_le hle)

private lemma natCard_eq_card_ker_mul_card_range {A B : Type*} [Group A] [Group B]
    (f : A →* B) :
    Nat.card A = Nat.card f.ker * Nat.card f.range := by
  rw [← f.ker.card_mul_index, Subgroup.index_ker]

private lemma natCard_eq_card_mul_card_quotient {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] :
    Nat.card G = Nat.card N * Nat.card (G ⧸ N) := by
  have h := natCard_eq_card_ker_mul_card_range (QuotientGroup.mk' N)
  rwa [QuotientGroup.ker_mk', MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N),
    Subgroup.card_top] at h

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

private lemma normal_le_center_of_card_eq_prime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) {N : Subgroup G} [N.Normal] (hN : Nat.card N = p) :
    N ≤ Subgroup.center G := by
  have hp : p.Prime := Fact.out
  have : Group.IsNilpotent G := hG.isNilpotent
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.card_bot] at hN
    exact hp.ne_one hN.symm
  have hinf_ne : N ⊓ Subgroup.center G ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hN_ne
  have hdvd : Nat.card (N ⊓ Subgroup.center G : Subgroup G) ∣ p :=
    hN ▸ Subgroup.card_dvd_of_le inf_le_left
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | heq
  · exact False.elim (hinf_ne (Subgroup.card_eq_one.mp h1))
  · have hinf_eq : N ⊓ Subgroup.center G = N :=
      subgroup_eq_of_le_of_card_ge inf_le_left (by rw [hN, heq])
    exact hinf_eq ▸ inf_le_right

private lemma center_le_normal_of_card_center_eq_prime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) (hZ : Nat.card (Subgroup.center G) = p)
    {R : Subgroup G} [R.Normal] (hR : R ≠ ⊥) :
    Subgroup.center G ≤ R := by
  have hp : p.Prime := Fact.out
  have : Group.IsNilpotent G := hG.isNilpotent
  have hinf_ne : R ⊓ Subgroup.center G ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hR
  have hdvd : Nat.card (R ⊓ Subgroup.center G : Subgroup G) ∣ p :=
    hZ ▸ Subgroup.card_dvd_of_le inf_le_right
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | heq
  · exact False.elim (hinf_ne (Subgroup.card_eq_one.mp h1))
  · have hinf_eq : R ⊓ Subgroup.center G = Subgroup.center G :=
      subgroup_eq_of_le_of_card_ge inf_le_right (by rw [hZ, heq])
    exact hinf_eq ▸ inf_le_left

private lemma mem_of_pow_mem_of_coprime {G : Type*} [Group G] {L : Subgroup G}
    {g : G} {m p : ℕ} (hcop : Nat.Coprime m p) (hm : g ^ m ∈ L) (hp : g ^ p ∈ L) :
    g ∈ L := by
  have hg_eq : g = (g ^ m) ^ (m.gcdA p) * (g ^ p) ^ (m.gcdB p) := by
    calc g = g ^ (1 : ℤ) := (zpow_one g).symm
      _ = g ^ ((Nat.gcd m p : ℕ) : ℤ) := by rw [hcop.gcd_eq_one, Nat.cast_one]
      _ = g ^ ((m : ℤ) * m.gcdA p + (p : ℤ) * m.gcdB p) := by rw [Nat.gcd_eq_gcd_ab]
      _ = (g ^ m) ^ (m.gcdA p) * (g ^ p) ^ (m.gcdB p) := by
            rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  rw [hg_eq]
  exact L.mul_mem (L.zpow_mem hm _) (L.zpow_mem hp _)

private lemma coprime_val_of_ne_zero {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    Nat.Coprime x.val p := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hpos : 0 < x.val := by
    by_contra h0
    have heq : x.val = 0 := by omega
    apply hx
    rw [← ZMod.natCast_zmod_val x, heq, Nat.cast_zero]
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos x.val_lt)).symm

private lemma exists_val_pow_eq_of_mem_zpowers {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {g x : G} (hgp : g ^ p = 1) (hx : x ∈ Subgroup.zpowers g) :
    ∃ c : ZMod p, x = g ^ c.val := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  refine ⟨(n : ZMod p), ?_⟩
  rw [← zpow_natCast]
  refine zpow_eq_zpow_iff_modEq.mpr (Int.ModEq.of_dvd
    (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hgp)) ?_)
  rw [← ZMod.intCast_eq_intCast_iff]
  simp

private lemma one_add_mul_prime_pow_zmod_cube {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) :
    (((1 + p * k) ^ p : ℕ) : ZMod (p ^ 3)) = 1 + ((p ^ 2 * k : ℕ) : ZMod (p ^ 3)) := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  let X : ZMod (p ^ 3) := ((p * k : ℕ) : ZMod (p ^ 3))
  have hp3_zero : ((p ^ 3 : ℕ) : ZMod (p ^ 3)) = 0 := ZMod.natCast_self (p ^ 3)
  have hX3 : X ^ 3 = 0 := by
    dsimp [X]
    calc ((p * k : ℕ) : ZMod (p ^ 3)) ^ 3
        = ((p ^ 3 : ℕ) : ZMod (p ^ 3)) * (k : ZMod (p ^ 3)) ^ 3 := by push_cast; ring
      _ = 0 := by rw [hp3_zero, zero_mul]
  obtain ⟨q, hq⟩ := dvd_choose_two_of_odd (hp_prime.odd_of_ne_two hp)
  have hX2_choose : X ^ 2 * (p.choose 2 : ZMod (p ^ 3)) = 0 := by
    dsimp [X]
    rw [hq]
    calc ((p * k : ℕ) : ZMod (p ^ 3)) ^ 2 * ((p * q : ℕ) : ZMod (p ^ 3))
        = ((p ^ 3 : ℕ) : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3)) ^ 2 * q) := by push_cast; ring
      _ = 0 := by rw [hp3_zero, zero_mul]
  have hcast : (((1 + p * k) ^ p : ℕ) : ZMod (p ^ 3)) = (X + 1) ^ p := by
    dsimp [X]
    push_cast
    ring
  rw [hcast, add_pow]
  have hsplit : p + 1 = (p - 1) + 1 + 1 := by omega
  rw [hsplit, Finset.sum_range_succ', Finset.sum_range_succ']
  have htail : ∑ j ∈ Finset.range (p - 1),
      X ^ (j + 1 + 1) * (1 : ZMod (p ^ 3)) ^ (p - (j + 1 + 1)) *
        (p.choose (j + 1 + 1) : ZMod (p ^ 3)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [one_pow, mul_one]
    rcases j with _ | n
    · exact hX2_choose
    · have hexp : X ^ (n + 1 + 1 + 1) = X ^ 3 * X ^ n := by ring
      rw [hexp, hX3, zero_mul, zero_mul]
  rw [htail, zero_add]
  simp only [zero_add, pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one]
  dsimp [X]
  push_cast
  ring

/-! ### Center-$p$ Reduction to `DegreeP4Group p 1 0 0 b₁ b₂ 1` -/

private def commCenterHom {G : Type*} [Group G] (x : G)
    (hx : ∀ g : G, (x * g)⁻¹ * (g * x) ∈ Subgroup.center G) :
    G →* Subgroup.center G where
  toFun g := ⟨(x * g)⁻¹ * (g * x), hx g⟩
  map_one' := Subtype.ext (by change (x * 1)⁻¹ * (1 * x) = 1; group)
  map_mul' g₁ g₂ := Subtype.ext (by
    let c₁ : G := (x * g₁)⁻¹ * (g₁ * x)
    let c₂ : G := (x * g₂)⁻¹ * (g₂ * x)
    have hc₁ : g₁ * x = x * g₁ * c₁ := by dsimp [c₁]; group
    have hc₂ : g₂ * x = x * g₂ * c₂ := by dsimp [c₂]; group
    have hc₁_comm : c₁ * g₂ = g₂ * c₁ := (Subgroup.mem_center_iff.mp (hx g₁) g₂).symm
    have hmul : (g₁ * g₂) * x = x * (g₁ * g₂) * (c₁ * c₂) := by
      calc (g₁ * g₂) * x = g₁ * (g₂ * x) := mul_assoc g₁ g₂ x
        _ = g₁ * (x * g₂ * c₂) := by rw [hc₂]
        _ = (g₁ * x) * g₂ * c₂ := by simp only [mul_assoc]
        _ = (x * g₁ * c₁) * g₂ * c₂ := by rw [hc₁]
        _ = x * (g₁ * g₂) * (c₁ * c₂) := by simp only [mul_assoc, hc₁_comm]
    change (x * (g₁ * g₂))⁻¹ * ((g₁ * g₂) * x) = c₁ * c₂
    rw [hmul]
    group)

private lemma exists_normal_comm_card_pow_three {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ 4) (hZ : Nat.card (Subgroup.center G) = p) :
    ∃ M : Subgroup G, M.Normal ∧ Nat.card M = p ^ 3 ∧ Subgroup.center G ≤ M ∧
      IsMulCommutative M := by
  have hp : p.Prime := Fact.out
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 4 hp.ne_zero)
  let Z : Subgroup G := Subgroup.center G
  let q : G →* G ⧸ Z := QuotientGroup.mk' Z
  have hcardQ : Nat.card (G ⧸ Z) = p ^ 3 := by
    have hmul := natCard_eq_card_mul_card_quotient Z
    rw [hcard, hZ] at hmul
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    simpa [ (by ring : p * p ^ 3 = p ^ 4) ] using hmul.symm
  have hntQ : Nontrivial (G ⧸ Z) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcardQ]
    exact Nat.one_lt_pow (by decide) hp.one_lt
  have hbot_lt : ⊥ < Subgroup.center (G ⧸ Z) :=
    (IsPGroup.of_card hcardQ).bot_lt_center
  obtain ⟨q₀, hq₀Z, hq₀_bot⟩ := exists_mem_notMem_of_card_lt ⊥ (Subgroup.center (G ⧸ Z))
    (by
      rw [Subgroup.card_bot, Subgroup.one_lt_card_iff_ne_bot]
      exact hbot_lt.ne')
  obtain ⟨z₃, rfl⟩ := QuotientGroup.mk'_surjective Z q₀
  have hz₃_not_Z : z₃ ∉ Z := fun hz =>
    hq₀_bot (Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff z₃).mpr hz))
  have hz₃_commZ : ∀ g : G, (z₃ * g)⁻¹ * (g * z₃) ∈ Z := by
    intro g
    apply (QuotientGroup.eq_one_iff _).mp
    change q ((z₃ * g)⁻¹ * (g * z₃)) = 1
    rw [map_mul, map_inv, map_mul, map_mul, Subgroup.mem_center_iff.mp hq₀Z (q g), inv_mul_cancel]
  let χ : G →* Z := commCenterHom z₃ hz₃_commZ
  have hχ_ne_bot : χ.range ≠ ⊥ := by
    intro hbot
    apply hz₃_not_Z
    rw [Subgroup.mem_center_iff]
    intro g
    have hmem : χ g ∈ (⊥ : Subgroup Z) := hbot ▸ ⟨g, rfl⟩
    have h1 : (z₃ * g)⁻¹ * (g * z₃) = 1 := congrArg Subtype.val (Subgroup.mem_bot.mp hmem)
    calc g * z₃ = z₃ * g * ((z₃ * g)⁻¹ * (g * z₃)) := by group
      _ = z₃ * g := by rw [h1, mul_one]
  have hdvd_range : Nat.card χ.range ∣ p := by
    have hd := Subgroup.card_dvd_of_le (le_top : χ.range ≤ ⊤)
    rwa [Subgroup.card_top, hZ] at hd
  have hcard_range : Nat.card χ.range = p := by
    rcases hp.eq_one_or_self_of_dvd _ hdvd_range with h1 | heq
    · exact False.elim (hχ_ne_bot (Subgroup.card_eq_one.mp h1))
    · exact heq
  let M : Subgroup G := χ.ker
  have hM_norm : M.Normal := χ.normal_ker
  have hcardM : Nat.card M = p ^ 3 := by
    change Nat.card χ.ker = p ^ 3
    have hmul := natCard_eq_card_ker_mul_card_range χ
    rw [hcard, hcard_range] at hmul
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    simpa [ (by ring : p ^ 3 * p = p ^ 4) ] using hmul.symm
  have hmemM_iff : ∀ g : G, g ∈ M ↔ g * z₃ = z₃ * g := by
    intro g
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change (z₃ * g)⁻¹ * (g * z₃) = 1 ↔ g * z₃ = z₃ * g
    constructor
    · intro h1
      calc g * z₃ = z₃ * g * ((z₃ * g)⁻¹ * (g * z₃)) := by group
        _ = z₃ * g := by rw [h1, mul_one]
    · intro hcomm
      rw [hcomm, inv_mul_cancel]
  have hZM : Z ≤ M := fun z hz => (hmemM_iff z).mpr (Subgroup.mem_center_iff.mp hz z₃).symm
  have hz₃M : z₃ ∈ M := (hmemM_iff z₃).mpr rfl
  let H : Subgroup G := Subgroup.zpowers z₃ ⊔ Z
  have hHM : H ≤ M := sup_le (Subgroup.zpowers_le.mpr hz₃M) hZM
  have hH_le_centerM : H.subgroupOf M ≤ Subgroup.center M := by
    have hsub : H ≤ (Subgroup.center M).map M.subtype := by
      refine sup_le ?_ ?_
      · rw [Subgroup.zpowers_le]
        exact ⟨⟨z₃, hz₃M⟩,
          Subgroup.mem_center_iff.mpr fun ⟨m, hm⟩ => Subtype.ext ((hmemM_iff m).mp hm), rfl⟩
      · intro z hz
        exact ⟨⟨z, hZM hz⟩,
          Subgroup.mem_center_iff.mpr fun ⟨m, _⟩ => Subtype.ext (Subgroup.mem_center_iff.mp hz m),
          rfl⟩
    rintro ⟨x, hxM⟩ hxH
    obtain ⟨⟨y, hyM⟩, hyZ, hy_eq⟩ := hsub (Subgroup.mem_subgroupOf.mp hxH)
    have hxy : (⟨x, hxM⟩ : M) = ⟨y, hyM⟩ := Subtype.ext hy_eq.symm
    exact hxy ▸ hyZ
  have hZ_lt_H : Nat.card Z < Nat.card H := by
    by_contra hle
    push Not at hle
    have heq : Z = H := subgroup_eq_of_le_of_card_ge le_sup_right hle
    exact hz₃_not_Z (heq ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers z₃))
  have hp_lt_centerM : p < Nat.card (Subgroup.center M) := by
    calc p = Nat.card Z := hZ.symm
      _ < Nat.card H := hZ_lt_H
      _ = Nat.card (H.subgroupOf M) :=
            (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHM).toEquiv).symm
      _ ≤ Nat.card (Subgroup.center M) := Subgroup.card_le_of_le hH_le_centerM
  have hM_comm : IsMulCommutative M := by
    by_contra hncM
    have hc := natCard_center_of_card_eq_pow_three_of_not_comm hcardM hncM
    omega
  exact ⟨M, hM_norm, hcardM, hZM, hM_comm⟩

/-- Every group $G$ of order $p^4$ ($p$ an odd prime) whose center has cardinality $p$ is
isomorphic to `DegreeP4Group p 1 0 0 b₁ b₂ 1` for some $b_1, b_2 \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_iso_degreeP4_raw_of_natCard_center_eq_p {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {G : Type*} [Group G] (hcard : Nat.card G = p ^ 4)
    (hZ : Nat.card (Subgroup.center G) = p) :
    ∃ b₁ b₂ : ZMod p, Nonempty (G ≃* DegreeP4Group p 1 0 0 b₁ b₂ 1) := by
  have hp_prime : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp_prime.one_lt⟩
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 4 hp_prime.ne_zero)
  have hpG : IsPGroup p G := IsPGroup.of_card hcard
  let Z : Subgroup G := Subgroup.center G
  have hcardZ : Nat.card Z = p := hZ
  obtain ⟨M, hM_norm, hcardM, hZM, hM_comm⟩ := exists_normal_comm_card_pow_three hcard hZ
  have hM_mul_comm : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a := fun a ha b hb =>
    congrArg Subtype.val (@mul_comm M ⟨hM_comm.is_comm.comm⟩ ⟨a, ha⟩ ⟨b, hb⟩)
  have hp3_lt_p4 : p ^ 3 < p ^ 4 :=
    (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mpr (by decide)
  obtain ⟨g₁, hg₁M⟩ := exists_notMem_of_card_lt (by rw [hcardM, hcard]; exact hp3_lt_p4)
  have hcard_quotM : Nat.card (G ⧸ M) = p := by
    have hmul := natCard_eq_card_mul_card_quotient M
    rw [hcard, hcardM] at hmul
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp_prime.pos 3)
    simpa [ (by ring : p ^ 3 * p = p ^ 4) ] using hmul.symm
  have hg₁_p_M : g₁ ^ p ∈ M := by
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow, ← hcard_quotM]
    exact pow_card_eq_one'
  have htop_g₁M : Subgroup.zpowers g₁ ⊔ M = ⊤ := by
    have hcard_sup : Nat.card (Subgroup.zpowers g₁ ⊔ M : Subgroup G) = p ^ 4 := by
      rw [natCard_zpowers_sup_eq (p := p) hg₁M hg₁_p_M, hcardM]
      ring
    exact subgroup_eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcard, hcard_sup])
  have hmemZ_of_comm_g₁ : ∀ m ∈ M, m * g₁ = g₁ * m → m ∈ Z := by
    intro m hm hmg₁
    rw [Subgroup.mem_center_iff]
    intro x
    have htop_c : (⊤ : Subgroup G) ≤ Subgroup.centralizer {m} := by
      rw [← htop_g₁M]
      refine sup_le ?_ ?_
      · rw [Subgroup.zpowers_le]
        exact Subgroup.mem_centralizer_singleton_iff.mpr hmg₁.symm
      · intro y hy
        exact Subgroup.mem_centralizer_singleton_iff.mpr (hM_mul_comm y hy m hm)
    exact Subgroup.mem_centralizer_singleton_iff.mp (htop_c (Subgroup.mem_top x))
  have hg₁_p_Z : g₁ ^ p ∈ Z :=
    hmemZ_of_comm_g₁ (g₁ ^ p) hg₁_p_M ((Commute.pow_left rfl p).eq)
  have hδ_mem : ∀ m ∈ M, (g₁ * m)⁻¹ * (m * g₁) ∈ M := by
    intro m hm
    have heq : (g₁ * m)⁻¹ * (m * g₁) = m⁻¹ * (g₁⁻¹ * m * (g₁⁻¹)⁻¹) := by group
    rw [heq]
    exact M.mul_mem (M.inv_mem hm) (hM_norm.conj_mem m hm g₁⁻¹)
  let δ : M →* M :=
    { toFun := fun m => ⟨(g₁ * m.1)⁻¹ * (m.1 * g₁), hδ_mem m.1 m.2⟩
      map_one' := Subtype.ext (by change (g₁ * 1)⁻¹ * (1 * g₁) = 1; group)
      map_mul' := fun m₁ m₂ => Subtype.ext (by
        let c₁ : G := g₁⁻¹ * m₁.1 * (g₁⁻¹)⁻¹
        let c₂ : G := g₁⁻¹ * m₂.1 * (g₁⁻¹)⁻¹
        have hc₁M : c₁ ∈ M := hM_norm.conj_mem m₁.1 m₁.2 g₁⁻¹
        have hc₂M : c₂ ∈ M := hM_norm.conj_mem m₂.1 m₂.2 g₁⁻¹
        have hδ₁M : m₁.1⁻¹ * c₁ ∈ M := M.mul_mem (M.inv_mem m₁.2) hc₁M
        have hcomm : m₂.1⁻¹ * (m₁.1⁻¹ * c₁) = (m₁.1⁻¹ * c₁) * m₂.1⁻¹ :=
          hM_mul_comm _ (M.inv_mem m₂.2) _ hδ₁M
        calc (g₁ * (m₁.1 * m₂.1))⁻¹ * (m₁.1 * m₂.1 * g₁)
            = (m₂.1⁻¹ * (m₁.1⁻¹ * c₁)) * c₂ := by dsimp [c₁, c₂]; group
          _ = (m₁.1⁻¹ * c₁) * (m₂.1⁻¹ * c₂) := by rw [hcomm, mul_assoc]
          _ = ((g₁ * m₁.1)⁻¹ * (m₁.1 * g₁)) * ((g₁ * m₂.1)⁻¹ * (m₂.1 * g₁)) := by
                dsimp [c₁, c₂]; group) }
  have hkerδ_map : δ.ker.map M.subtype = Z := by
    apply le_antisymm
    · rintro _ ⟨⟨m, hmM⟩, hm_ker, rfl⟩
      have h1 : (g₁ * m)⁻¹ * (m * g₁) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hm_ker)
      have hmg₁ : m * g₁ = g₁ * m := by
        calc m * g₁ = g₁ * m * ((g₁ * m)⁻¹ * (m * g₁)) := by group
          _ = g₁ * m := by rw [h1, mul_one]
      exact hmemZ_of_comm_g₁ m hmM hmg₁
    · intro z hz
      refine ⟨⟨z, hZM hz⟩, MonoidHom.mem_ker.mpr (Subtype.ext ?_), rfl⟩
      change (g₁ * z)⁻¹ * (z * g₁) = 1
      rw [Subgroup.mem_center_iff.mp hz g₁, inv_mul_cancel]
  have hcard_kerδ : Nat.card δ.ker = p := by
    rw [← hcardZ, ← hkerδ_map]
    exact Nat.card_congr (δ.ker.equivMapOfInjective M.subtype Subtype.coe_injective)
  have hcard_rangeδ : Nat.card δ.range = p ^ 2 := by
    have hmul := natCard_eq_card_ker_mul_card_range δ
    rw [hcardM, hcard_kerδ] at hmul
    apply Nat.eq_of_mul_eq_mul_left hp_prime.pos
    simpa [ (by ring : p * p ^ 2 = p ^ 3) ] using hmul.symm
  let R : Subgroup G := δ.range.map M.subtype
  have hRM : R ≤ M := Subgroup.map_subtype_le δ.range
  have hcardR : Nat.card R = p ^ 2 := by
    rw [← hcard_rangeδ]
    exact (Nat.card_congr (δ.range.equivMapOfInjective M.subtype Subtype.coe_injective)).symm
  have hR_conj_inv : ∀ r ∈ R, g₁⁻¹ * r * g₁ ∈ R := by
    intro r hr
    have hrM : r ∈ M := hRM hr
    have heq : g₁⁻¹ * r * g₁ = r * ((g₁ * r)⁻¹ * (r * g₁)) := by group
    rw [heq]
    exact R.mul_mem hr ⟨δ ⟨r, hrM⟩, ⟨⟨r, hrM⟩, rfl⟩, rfl⟩
  have hR_conj_iter : ∀ k : ℕ, ∀ r ∈ R, (g₁⁻¹) ^ k * r * g₁ ^ k ∈ R := by
    intro k
    induction k with
    | zero => intro r hr; simpa using hr
    | succ k ih =>
      intro r hr
      have hstep : (g₁⁻¹) ^ (k + 1) * r * g₁ ^ (k + 1) =
          (g₁⁻¹) ^ k * (g₁⁻¹ * r * g₁) * g₁ ^ k := by
        rw [pow_succ, pow_succ']
        group
      rw [hstep]
      exact ih _ (hR_conj_inv r hr)
  have hR_conj_pos : ∀ r ∈ R, g₁ * r * g₁⁻¹ ∈ R := by
    intro r hr
    have hp4_pos : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp_prime.pos
    have hg₁_ord : g₁ ^ (p ^ 4) = 1 := hcard ▸ pow_card_eq_one'
    have hg₁_inv_pow : (g₁⁻¹) ^ (p ^ 4 - 1) = g₁ := by
      calc (g₁⁻¹) ^ (p ^ 4 - 1) = (g₁⁻¹) ^ (p ^ 4 - 1) * g₁⁻¹ * g₁ := by group
        _ = (g₁⁻¹) ^ (p ^ 4) * g₁ := by rw [← pow_succ, Nat.sub_add_cancel hp4_pos]
        _ = (g₁ ^ (p ^ 4))⁻¹ * g₁ := by rw [inv_pow]
        _ = g₁ := by rw [hg₁_ord, inv_one, one_mul]
    have hg₁_pow_inv : g₁ ^ (p ^ 4 - 1) = g₁⁻¹ :=
      (inv_eq_of_mul_eq_one_right
        (by rw [← pow_succ', Nat.sub_add_cancel hp4_pos, hg₁_ord])).symm
    have hmem := hR_conj_iter (p ^ 4 - 1) r hr
    rwa [hg₁_inv_pow, hg₁_pow_inv] at hmem
  have hR_norm : R.Normal := by
    let N_R : Subgroup G :=
      { carrier := { x | ∀ r ∈ R, x * r * x⁻¹ ∈ R ∧ x⁻¹ * r * x ∈ R }
        one_mem' := fun r hr => ⟨by simpa using hr, by simpa using hr⟩
        mul_mem' := fun {x y} hx hy r hr => by
          refine ⟨?_, ?_⟩
          · have h1 : x * (y * r * y⁻¹) * x⁻¹ ∈ R := (hx _ (hy r hr).1).1
            simpa [mul_assoc] using h1
          · have h2 : y⁻¹ * (x⁻¹ * r * x) * y ∈ R := (hy _ (hx r hr).2).2
            simpa [mul_assoc] using h2
        inv_mem' := fun {x} hx r hr => by simpa only [inv_inv, and_comm] using hx r hr }
    have htop_NR : (⊤ : Subgroup G) ≤ N_R := by
      rw [← htop_g₁M]
      refine sup_le ?_ ?_
      · rw [Subgroup.zpowers_le]
        exact fun r hr => ⟨hR_conj_pos r hr, hR_conj_inv r hr⟩
      · intro m hm r hr
        have hcomm1 : m * r * m⁻¹ = r := by
          rw [hM_mul_comm m hm r (hRM hr), mul_assoc, mul_inv_cancel, mul_one]
        have hcomm2 : m⁻¹ * r * m = r := by
          rw [hM_mul_comm m⁻¹ (M.inv_mem hm) r (hRM hr), mul_assoc, inv_mul_cancel, mul_one]
        refine ⟨?_, ?_⟩
        · rw [hcomm1]; exact hr
        · rw [hcomm2]; exact hr
    exact ⟨fun r hr g => (htop_NR (Subgroup.mem_top g) r hr).1⟩
  have hR_ne_bot : R ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.card_bot] at hcardR
    have : 1 < p ^ 2 := Nat.one_lt_pow (by decide) hp_prime.one_lt
    omega
  have hZR : Z ≤ R := center_le_normal_of_card_center_eq_prime hpG hZ hR_ne_bot
  have hR_comm_Z : ∀ r ∈ R, (g₁ * r)⁻¹ * (r * g₁) ∈ Z := by
    let q : G →* G ⧸ Z := QuotientGroup.mk' Z
    let R' : Subgroup (G ⧸ Z) := R.map q
    have : R'.Normal :=
      ⟨fun y hy qx => by
        obtain ⟨r, hr, rfl⟩ := hy
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z qx
        exact ⟨g * r * g⁻¹, hR_norm.conj_mem r hr g, by simp [q]⟩⟩
    let fR : R →* G ⧸ Z := q.domRestrict R
    have hker_fR : fR.ker = Z.subgroupOf R := by
      ext ⟨x, hx⟩
      simp [fR, q, Subgroup.mem_subgroupOf]
    have hcard_ker_fR : Nat.card fR.ker = p := by
      rw [hker_fR, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZR).toEquiv, hZ]
    have hrange_fR : fR.range = R' := by
      ext y
      constructor
      · rintro ⟨⟨r, hr⟩, rfl⟩
        exact ⟨r, hr, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨⟨r, hr⟩, rfl⟩
    have hcard_R' : Nat.card R' = p := by
      have hmul := natCard_eq_card_ker_mul_card_range fR
      rw [hcardR, hcard_ker_fR, hrange_fR] at hmul
      apply Nat.eq_of_mul_eq_mul_left hp_prime.pos
      simpa [sq] using hmul.symm
    have hR'_le : R' ≤ Subgroup.center (G ⧸ Z) :=
      normal_le_center_of_card_eq_prime (hpG.to_quotient Z) hcard_R'
    intro r hr
    apply (QuotientGroup.eq_one_iff _).mp
    change q ((g₁ * r)⁻¹ * (r * g₁)) = 1
    have hqr : q r ∈ Subgroup.center (G ⧸ Z) := hR'_le (Subgroup.mem_map_of_mem q hr)
    rw [map_mul, map_inv, map_mul, map_mul, (Subgroup.mem_center_iff.mp hqr (q g₁)).symm,
      inv_mul_cancel]
  have hnot_cyc_M : ¬ IsCyclic M := by
    intro hcycM
    obtain ⟨w, hw_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := M)
    rw [hcardM] at hw_ord
    have hw_gen : ∀ m : M, ∃ t : ℕ, w ^ t = m := by
      intro m
      have hzpow : Subgroup.zpowers w = ⊤ :=
        subgroup_eq_of_le_of_card_ge le_top
          (by rw [Subgroup.card_top, hcardM, Nat.card_zpowers, hw_ord])
      have hmem : m ∈ Submonoid.powers w := by
        rw [mem_powers_iff_mem_zpowers]
        exact hzpow ▸ Subgroup.mem_top m
      exact hmem
    obtain ⟨t, hwt⟩ := hw_gen (δ w)
    have hδw_p2 : (δ w) ^ (p ^ 2) = 1 := by
      let d₀ : δ.range := ⟨δ w, ⟨w, rfl⟩⟩
      have hsub : d₀ ^ (p ^ 2) = 1 := by
        rw [← hcard_rangeδ]
        exact pow_card_eq_one'
      exact congrArg Subtype.val hsub
    have hwt_p2 : w ^ (t * p ^ 2) = 1 := by rw [pow_mul, hwt, hδw_p2]
    have hdvd_tp2 : p ^ 3 ∣ t * p ^ 2 := hw_ord ▸ orderOf_dvd_of_pow_eq_one hwt_p2
    have hp_dvd_t : p ∣ t := by
      refine (Nat.mul_dvd_mul_iff_right (pow_pos hp_prime.pos 2)).mp ?_
      simpa [ (by ring : p * p ^ 2 = p ^ 3) ] using hdvd_tp2
    obtain ⟨k, rfl⟩ := hp_dvd_t
    let γ : M →* M :=
      { toFun := fun m => m * δ m
        map_one' := by simp
        map_mul' := fun m₁ m₂ => by
          rw [map_mul]
          exact (@mul_mul_mul_comm M ⟨hM_comm.is_comm.comm⟩ m₁ (δ m₁) m₂ (δ m₂)).symm }
    have hγ_val : ∀ m : M, (γ m).1 = g₁⁻¹ * m.1 * g₁ := by
      intro m
      change m.1 * ((g₁ * m.1)⁻¹ * (m.1 * g₁)) = g₁⁻¹ * m.1 * g₁
      group
    have hγ_iter_val : ∀ (j : ℕ) (m : M), (γ^[j] m).1 = (g₁ ^ j)⁻¹ * m.1 * g₁ ^ j := by
      intro j
      induction j with
      | zero => intro m; simp
      | succ j ih =>
        intro m
        rw [Function.iterate_succ_apply, ih, hγ_val, pow_succ']
        group
    have hγ_p_w : γ^[p] w = w := by
      apply Subtype.ext
      rw [hγ_iter_val p w]
      have hc : w.1 * g₁ ^ p = g₁ ^ p * w.1 := Subgroup.mem_center_iff.mp hg₁_p_Z w.1
      calc (g₁ ^ p)⁻¹ * w.1 * g₁ ^ p = (g₁ ^ p)⁻¹ * (w.1 * g₁ ^ p) := mul_assoc _ _ _
        _ = (g₁ ^ p)⁻¹ * (g₁ ^ p * w.1) := by rw [hc]
        _ = w.1 := inv_mul_cancel_left (g₁ ^ p) w.1
    have hγ_w : γ w = w ^ (1 + p * k) := by
      change w * δ w = w ^ (1 + p * k)
      rw [← hwt, pow_add, pow_one]
    have hγ_iter_pow : ∀ j : ℕ, γ^[j] w = w ^ ((1 + p * k) ^ j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih, map_pow, hγ_w, ← pow_mul, mul_comm, ← pow_succ]
    have hw_eq : w ^ ((1 + p * k) ^ p) = w ^ 1 := by
      rw [pow_one, ← hγ_iter_pow p, hγ_p_w]
    have hmod : (1 + p * k) ^ p ≡ 1 [MOD p ^ 3] :=
      hw_ord ▸ pow_eq_pow_iff_modEq.mp hw_eq
    have hzmod_eq : (((1 + p * k) ^ p : ℕ) : ZMod (p ^ 3)) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff ((1 + p * k) ^ p) 1 (p ^ 3)).mpr hmod
      simpa using this
    rw [one_add_mul_prime_pow_zmod_cube hp k] at hzmod_eq
    have hp2k_zero : ((p ^ 2 * k : ℕ) : ZMod (p ^ 3)) = 0 :=
      add_left_cancel (hzmod_eq.trans (add_zero 1).symm)
    have hdvd_p2k : p ^ 3 ∣ p ^ 2 * k := (ZMod.natCast_eq_zero_iff _ _).mp hp2k_zero
    have hp_dvd_k : p ∣ k := by
      refine (Nat.mul_dvd_mul_iff_left (pow_pos hp_prime.pos 2)).mp ?_
      simpa [ (by ring : p ^ 2 * p = p ^ 3) ] using hdvd_p2k
    obtain ⟨q, rfl⟩ := hp_dvd_k
    have hδ_wp : δ (w ^ p) = 1 := by
      rw [map_pow, ← hwt, ← pow_mul]
      have hexp : p * (p * q) * p = p ^ 3 * q := by ring
      rw [hexp, pow_mul, ← hw_ord, pow_orderOf_eq_one, one_pow]
    have hwp_ker : w ^ p ∈ δ.ker := MonoidHom.mem_ker.mpr hδ_wp
    have hwp_p : (w ^ p) ^ p = 1 := by
      let u₀ : δ.ker := ⟨w ^ p, hwp_ker⟩
      have hsub : u₀ ^ p = 1 := by
        rw [← hcard_kerδ]
        exact pow_card_eq_one'
      exact congrArg Subtype.val hsub
    have hw_p2 : w ^ (p ^ 2) = 1 := by rwa [← pow_mul, ← sq] at hwp_p
    have hle := Nat.le_of_dvd (pow_pos hp_prime.pos 2) (hw_ord ▸ orderOf_dvd_of_pow_eq_one hw_p2)
    have hp2_lt : p ^ 2 < p ^ 3 :=
      (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mpr (by decide)
    omega
  have hM_pow_sq : ∀ m : M, m ^ (p ^ 2) = 1 := by
    intro m
    have hdvd : orderOf m ∣ p ^ 3 := hcardM ▸ orderOf_dvd_natCard (x := m)
    obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow hp_prime).mp hdvd
    have hj2 : j ≤ 2 := by
      by_contra hgt
      have hj3 : j = 3 := by omega
      rw [hj3, ← hcardM] at hj
      exact hnot_cyc_M (isCyclic_of_orderOf_eq_card m hj)
    exact orderOf_dvd_iff_pow_eq_one.mp (hj ▸ pow_dvd_pow p hj2)
  let πM : M →* M :=
    { toFun := fun m => m ^ p
      map_one' := one_pow p
      map_mul' := fun m₁ m₂ =>
        (@Commute.all M ⟨hM_comm.is_comm.comm⟩ m₁ m₂).mul_pow p }
  have hrange_le_ker : πM.range ≤ πM.ker := by
    rintro _ ⟨m, rfl⟩
    rw [MonoidHom.mem_ker]
    change (m ^ p) ^ p = 1
    rw [← pow_mul, ← sq]
    exact hM_pow_sq m
  let PM : Subgroup G := πM.range.map M.subtype
  have hPM_norm : PM.Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨_, ⟨⟨m, hmM⟩, rfl⟩, rfl⟩ := hx
    refine ⟨⟨(g * m * g⁻¹) ^ p, M.pow_mem (hM_norm.conj_mem m hmM g) p⟩,
      ⟨⟨g * m * g⁻¹, hM_norm.conj_mem m hmM g⟩, rfl⟩, ?_⟩
    change (g * m * g⁻¹) ^ p = g * m ^ p * g⁻¹
    exact (map_pow (MulAut.conj g) m p).symm
  have hcard_PM_le : Nat.card PM * Nat.card PM ≤ p ^ 3 := by
    have hceq : Nat.card PM = Nat.card πM.range :=
      (Nat.card_congr (πM.range.equivMapOfInjective M.subtype Subtype.coe_injective)).symm
    rw [hceq, ← hcardM, natCard_eq_card_ker_mul_card_range πM]
    exact Nat.mul_le_mul_right _ (Subgroup.card_le_of_le hrange_le_ker)
  have hdvd_PM : Nat.card PM ∣ p ^ 3 :=
    hcardM ▸ Subgroup.card_dvd_of_le (Subgroup.map_subtype_le πM.range)
  obtain ⟨jP, hjP_le, hjP⟩ := (Nat.dvd_prime_pow hp_prime).mp hdvd_PM
  have hjP_1 : jP ≤ 1 := by
    by_contra hgt
    have hjP2 : 2 ≤ jP := by omega
    have hle_pow : p ^ 4 ≤ Nat.card PM * Nat.card PM := by
      rw [hjP]
      calc p ^ 4 = p ^ 2 * p ^ 2 := by ring
        _ ≤ p ^ jP * p ^ jP :=
              Nat.mul_le_mul (Nat.pow_le_pow_right hp_prime.pos hjP2)
                (Nat.pow_le_pow_right hp_prime.pos hjP2)
    omega
  have hPM_le_Z : PM ≤ Z := by
    interval_cases jP
    · rw [pow_zero] at hjP
      rw [Subgroup.card_eq_one.mp hjP]
      exact bot_le
    · rw [pow_one] at hjP
      exact normal_le_center_of_card_eq_prime hpG hjP
  have hM_pow_Z : ∀ m ∈ M, m ^ p ∈ Z := fun m hm =>
    hPM_le_Z ⟨⟨m ^ p, M.pow_mem hm p⟩, ⟨⟨m, hm⟩, rfl⟩, rfl⟩
  have hR_pow_one : ∀ r ∈ R, r ^ p = 1 := by
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    change ((δ m) ^ p).1 = 1
    rw [← map_pow]
    have hmp_Z : (m ^ p).1 ∈ Z := hM_pow_Z m.1 m.2
    obtain ⟨k₀, hk₀_ker, hk₀_eq⟩ := hkerδ_map.symm ▸ hmp_Z
    have hmk : m ^ p = k₀ := Subtype.ext hk₀_eq.symm
    rw [hmk, MonoidHom.mem_ker.mp hk₀_ker]
    rfl
  have hp_lt_p2 : p < p ^ 2 := by
    simpa [sq] using (Nat.mul_lt_mul_left hp_prime.pos).mpr hp_prime.one_lt
  obtain ⟨g₃, hg₃R, hg₃_not_Z⟩ :=
    exists_mem_notMem_of_card_lt Z R (by rw [hZ, hcardR]; exact hp_lt_p2)
  have hg₃R' := hg₃R
  obtain ⟨_, ⟨⟨g₂, hg₂M⟩, hg₂_δ⟩, hg₃_eq⟩ := hg₃R'
  have hg₂_comm : (g₁ * g₂)⁻¹ * (g₂ * g₁) = g₃ :=
    (congrArg Subtype.val hg₂_δ).trans hg₃_eq
  have hg₂_not_R : g₂ ∉ R := fun hg₂R => hg₃_not_Z (hg₂_comm ▸ hR_comm_Z g₂ hg₂R)
  let g₄ : G := (g₁ * g₃)⁻¹ * (g₃ * g₁)
  have hg₄Z : g₄ ∈ Z := hR_comm_Z g₃ hg₃R
  have hg₄_ne : g₄ ≠ 1 := by
    intro h1
    have hg₃M : g₃ ∈ M := hRM hg₃R
    have hker : (⟨g₃, hg₃M⟩ : M) ∈ δ.ker := MonoidHom.mem_ker.mpr (Subtype.ext h1)
    exact hg₃_not_Z (hkerδ_map ▸ ⟨⟨g₃, hg₃M⟩, hker, rfl⟩)
  have hg₄_p : g₄ ^ p = 1 := by
    let z₄' : Z := ⟨g₄, hg₄Z⟩
    have hsub : z₄' ^ p = 1 := by
      rw [← hcardZ]
      exact pow_card_eq_one'
    exact congrArg Subtype.val hsub
  have hzpow_g₄ : Subgroup.zpowers g₄ = Z :=
    subgroup_eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg₄Z)
      (by rw [hZ, Nat.card_zpowers, orderOf_eq_prime hg₄_p hg₄_ne])
  obtain ⟨b₁, hb₁⟩ := exists_val_pow_eq_of_mem_zpowers hg₄_p (hzpow_g₄.symm ▸ hg₁_p_Z)
  obtain ⟨b₂, hb₂⟩ := exists_val_pow_eq_of_mem_zpowers hg₄_p (hzpow_g₄.symm ▸ hM_pow_Z g₂ hg₂M)
  have hg₃_p : g₃ ^ p = 1 := hR_pow_one g₃ hg₃R
  have hR_gen : Subgroup.zpowers g₃ ⊔ Z = R := by
    have hcard_sup : Nat.card (Subgroup.zpowers g₃ ⊔ Z : Subgroup G) = p ^ 2 := by
      rw [natCard_zpowers_sup_eq (p := p) hg₃_not_Z (by rw [hg₃_p]; exact Z.one_mem), hZ, sq]
    exact subgroup_eq_of_le_of_card_ge (sup_le (Subgroup.zpowers_le.mpr hg₃R) hZR)
      (by rw [hcardR, hcard_sup])
  have hM_gen : Subgroup.zpowers g₂ ⊔ R = M := by
    have hcard_sup : Nat.card (Subgroup.zpowers g₂ ⊔ R : Subgroup G) = p ^ 3 := by
      rw [natCard_zpowers_sup_eq (p := p) hg₂_not_R (hZR (hM_pow_Z g₂ hg₂M)), hcardR]
      ring
    exact subgroup_eq_of_le_of_card_ge (sup_le (Subgroup.zpowers_le.mpr hg₂M) hRM)
      (by rw [hcardM, hcard_sup])
  have hcl : Subgroup.closure {g₁, g₂, g₃, g₄} = ⊤ := by
    rw [closure_insert_eq_zpowers_sup, closure_insert_eq_zpowers_sup,
      closure_insert_eq_zpowers_sup, ← Subgroup.zpowers_eq_closure g₄,
      hzpow_g₄, hR_gen, hM_gen, htop_g₁M]
  refine ⟨b₁, b₂, ?_⟩
  refine ⟨(DegreeP4Group.mulEquivOfCardEq hp g₁ g₂ g₃ g₄
    (by rw [ZMod.val_zero, pow_zero, one_mul, hb₁])
    hb₂ hg₃_p hg₄_p
    (Subgroup.mem_center_iff.mp hg₄Z g₁).symm
    (Subgroup.mem_center_iff.mp hg₄Z g₂).symm
    (Subgroup.mem_center_iff.mp hg₄Z g₃).symm
    (hM_mul_comm g₃ (hRM hg₃R) g₂ hg₂M)
    (by rw [ZMod.val_one, pow_one]; dsimp [g₄]; group)
    (by rw [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one, ← hg₂_comm]; group)
    hcl hcard).symm⟩

/-! ### Normalizing `DegreeP4Group p 1 0 0 b₁ b₂ 1` into `IsTable1Param` -/

private lemma mul_pow_class_three {G : Type*} [Group G] {A B C D : G}
    (hBA : B * A = A * B * C) (hCA : C * A = A * C * D) (hCB : C * B = B * C)
    (hDZ : D ∈ Subgroup.center G) :
    ∀ k : ℕ, (A * B) ^ k = A ^ k * B ^ k * C ^ k.choose 2 * D ^ k.choose 3 := by
  have hDc : ∀ x : G, ∀ m : ℕ, D ^ m * x = x * D ^ m :=
    fun x m => (Commute.pow_left (Subgroup.mem_center_iff.mp hDZ x).symm m).eq
  have hCB_k : ∀ k : ℕ, C ^ k * B = B * C ^ k :=
    fun k => (Commute.pow_left (show Commute C B from hCB) k).eq
  have hBk_A : ∀ k : ℕ, B ^ k * A = A * B ^ k * C ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc B ^ (k + 1) * A = B ^ k * (B * A) := by rw [pow_succ, mul_assoc]
        _ = (B ^ k * A) * B * C := by rw [hBA]; simp only [mul_assoc]
        _ = A * B ^ k * (C ^ k * B) * C := by rw [ih]; simp only [mul_assoc]
        _ = A * B ^ (k + 1) * C ^ (k + 1) := by
              rw [hCB_k k, pow_succ B k, pow_succ C k]
              simp only [mul_assoc]
  have hCm_A : ∀ m : ℕ, C ^ m * A = A * C ^ m * D ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc C ^ (m + 1) * A = C ^ m * (C * A) := by rw [pow_succ, mul_assoc]
        _ = (C ^ m * A) * C * D := by rw [hCA]; simp only [mul_assoc]
        _ = A * C ^ m * (D ^ m * C) * D := by rw [ih]; simp only [mul_assoc]
        _ = A * C ^ (m + 1) * D ^ (m + 1) := by
              rw [hDc C m, pow_succ C m, pow_succ D m]
              simp only [mul_assoc]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc (A * B) ^ (k + 1) = (A * B) ^ k * (A * B) := pow_succ (A * B) k
      _ = A ^ k * B ^ k * C ^ k.choose 2 * (D ^ k.choose 3 * (A * B)) := by
            rw [ih]; simp only [mul_assoc]
      _ = A ^ k * B ^ k * (C ^ k.choose 2 * A) * B * D ^ k.choose 3 := by
            rw [hDc (A * B) (k.choose 3)]; simp only [mul_assoc]
      _ = A ^ k * B ^ k * A * C ^ k.choose 2 * (D ^ k.choose 2 * B) * D ^ k.choose 3 := by
            rw [hCm_A (k.choose 2)]; simp only [mul_assoc]
      _ = A ^ k * (B ^ k * A) * C ^ k.choose 2 * B *
            (D ^ k.choose 2 * D ^ k.choose 3) := by
            rw [hDc B (k.choose 2)]; simp only [mul_assoc]
      _ = (A ^ k * A) * B ^ k * ((C ^ k * C ^ k.choose 2) * B) *
            D ^ (k + 1).choose 3 := by
            rw [hBk_A k, ← pow_add, ← Nat.choose_succ_succ' k 2]
            simp only [mul_assoc]
      _ = (A ^ k * A) * (B ^ k * B) * (C ^ k * C ^ k.choose 2) *
            D ^ (k + 1).choose 3 := by
            rw [← pow_add C k (k.choose 2), hCB_k (k + k.choose 2), pow_add]
            simp only [mul_assoc]
      _ = A ^ (k + 1) * B ^ (k + 1) * C ^ (k + 1).choose 2 *
            D ^ (k + 1).choose 3 := by
            rw [← pow_succ, ← pow_succ, ← pow_add,
              Nat.choose_succ_succ' k 1, Nat.choose_one_right]

private lemma degreeP4_raw_reparam_iso {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (b₁ b₂ : ZMod p) {x y u : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) :
    Nonempty (DegreeP4Group p 1 0 0 b₁ b₂ 1 ≃*
      DegreeP4Group p 1 0 0
        (((x * b₁ + u * b₂ + if p = 3 then x ^ 2 * u else 0)) * (x ^ 2 * y)⁻¹)
        (b₂ * (x ^ 2)⁻¹) 1) := by
  have hp_prime : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp_prime.one_lt⟩
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  let H := DegreeP4Group p 1 0 0 b₁ b₂ 1
  let s₁ : H := DegreeP4Group.σ₁ p 1 0 0 b₁ b₂ 1
  let s₂ : H := DegreeP4Group.σ₂ p 1 0 0 b₁ b₂ 1
  let s₃ : H := DegreeP4Group.σ₃ p 1 0 0 b₁ b₂ 1
  let s₄ : H := DegreeP4Group.σ₄ p 1 0 0 b₁ b₂ 1
  have hs₁_p : s₁ ^ p = s₄ ^ b₁.val := by
    dsimp [s₁, s₄]
    rw [DegreeP4Group.σ₁_pow_p, ZMod.val_zero, pow_zero, one_mul]
  have hs₂_p : s₂ ^ p = s₄ ^ b₂.val :=
    DegreeP4Group.σ₂_pow_p p 1 0 0 b₁ b₂ 1
  have hs₃_p : s₃ ^ p = 1 := DegreeP4Group.σ₃_pow_p p 1 0 0 b₁ b₂ 1
  have hs₄_p : s₄ ^ p = 1 := DegreeP4Group.σ₄_pow_p p 1 0 0 b₁ b₂ 1
  have hs₄Z : s₄ ∈ Subgroup.center H := DegreeP4Group.σ₄_mem_center p 1 0 0 b₁ b₂ 1
  have hs₄_comm : ∀ g : H, ∀ m : ℕ, s₄ ^ m * g = g * s₄ ^ m :=
    fun g m => (Commute.pow_left (Subgroup.mem_center_iff.mp hs₄Z g).symm m).eq
  have hs₃₂ : s₃ * s₂ = s₂ * s₃ := DegreeP4Group.σ₃_mul_σ₂ p 1 0 0 b₁ b₂ 1
  have hs₃₂_pow : ∀ m n : ℕ, s₃ ^ m * s₂ ^ n = s₂ ^ n * s₃ ^ m :=
    fun m n => ((Commute.pow_left (show Commute s₃ s₂ from hs₃₂) m).pow_right n).eq
  have hs₃₁ : s₃ * s₁ = s₁ * s₃ * s₄ := by
    dsimp [s₁, s₃, s₄]
    rw [DegreeP4Group.σ₃_mul_σ₁, ZMod.val_one, pow_one]
  have hs₂₁ : s₂ * s₁ = s₁ * s₂ * s₃ := by
    dsimp [s₁, s₂, s₃]
    rw [DegreeP4Group.σ₂_mul_σ₁, ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one]
  have hs₃_s₁_pow : ∀ k : ℕ, s₃ * s₁ ^ k = s₁ ^ k * s₃ * s₄ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc s₃ * s₁ ^ (k + 1) = (s₃ * s₁ ^ k) * s₁ := by rw [pow_succ, mul_assoc]
        _ = s₁ ^ k * s₃ * (s₄ ^ k * s₁) := by rw [ih]; simp only [mul_assoc]
        _ = s₁ ^ k * (s₃ * s₁) * s₄ ^ k := by rw [hs₄_comm s₁ k]; simp only [mul_assoc]
        _ = s₁ ^ (k + 1) * s₃ * s₄ ^ (k + 1) := by
              rw [hs₃₁, pow_succ s₁ k, pow_succ' s₄ k]
              simp only [mul_assoc]
  have hs₃_pow_s₁_pow : ∀ m k : ℕ, s₃ ^ m * s₁ ^ k = s₁ ^ k * s₃ ^ m * s₄ ^ (m * k) := by
    intro m k
    induction m with
    | zero => simp
    | succ m ih =>
      calc s₃ ^ (m + 1) * s₁ ^ k = s₃ ^ m * (s₃ * s₁ ^ k) := by rw [pow_succ, mul_assoc]
        _ = (s₃ ^ m * s₁ ^ k) * s₃ * s₄ ^ k := by
              rw [hs₃_s₁_pow k]; simp only [mul_assoc]
        _ = s₁ ^ k * s₃ ^ m * (s₄ ^ (m * k) * s₃) * s₄ ^ k := by
              rw [ih]; simp only [mul_assoc]
        _ = s₁ ^ k * s₃ ^ (m + 1) * s₄ ^ ((m + 1) * k) := by
              rw [hs₄_comm s₃ (m * k), pow_succ s₃ m, Nat.succ_mul, pow_add]
              simp only [mul_assoc]
  have hs₂_s₁_pow : ∀ k : ℕ, s₂ * s₁ ^ k = s₁ ^ k * s₂ * s₃ ^ k * s₄ ^ k.choose 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc s₂ * s₁ ^ (k + 1) = (s₂ * s₁ ^ k) * s₁ := by rw [pow_succ, mul_assoc]
        _ = s₁ ^ k * s₂ * s₃ ^ k * (s₄ ^ k.choose 2 * s₁) := by
              rw [ih]; simp only [mul_assoc]
        _ = s₁ ^ k * s₂ * (s₃ ^ k * s₁) * s₄ ^ k.choose 2 := by
              rw [hs₄_comm s₁ (k.choose 2)]; simp only [mul_assoc]
        _ = s₁ ^ k * (s₂ * s₁) * s₃ ^ k * (s₄ ^ k * s₄ ^ k.choose 2) := by
              have h31 : s₃ ^ k * s₁ = s₁ * s₃ ^ k * s₄ ^ k := by
                simpa using hs₃_pow_s₁_pow k 1
              rw [h31]; simp only [mul_assoc]
        _ = s₁ ^ (k + 1) * s₂ * (s₃ * s₃ ^ k) * s₄ ^ (k + 1).choose 2 := by
              rw [hs₂₁, pow_succ s₁ k, ← pow_add,
                Nat.choose_succ_succ' k 1, Nat.choose_one_right]
              simp only [mul_assoc]
        _ = s₁ ^ (k + 1) * s₂ * s₃ ^ (k + 1) * s₄ ^ (k + 1).choose 2 := by
              rw [← pow_succ']
  have hs₂_pow_s₁_pow : ∀ n k : ℕ,
      s₂ ^ n * s₁ ^ k = s₁ ^ k * s₂ ^ n * (s₃ ^ (n * k) * s₄ ^ (n * k.choose 2)) := by
    intro n k
    let W : H := s₃ ^ k * s₄ ^ k.choose 2
    have hs₂W : Commute s₂ W := by
      dsimp [W]
      exact ((Commute.pow_right (show Commute s₂ s₃ from hs₃₂.symm) k).mul_right
        (Commute.pow_right (Subgroup.mem_center_iff.mp hs₄Z s₂) _))
    have hW_pow : ∀ m : ℕ, W ^ m = s₃ ^ (m * k) * s₄ ^ (m * k.choose 2) := by
      intro m
      dsimp [W]
      have hc : Commute (s₃ ^ k) (s₄ ^ k.choose 2) :=
        Commute.pow_right (Subgroup.mem_center_iff.mp hs₄Z (s₃ ^ k)) _
      rw [hc.mul_pow, ← pow_mul, ← pow_mul, mul_comm k m, mul_comm (k.choose 2) m]
    suffices h : s₂ ^ n * s₁ ^ k = s₁ ^ k * s₂ ^ n * W ^ n by
      rwa [hW_pow n] at h
    induction n with
    | zero => simp
    | succ n ih =>
      calc s₂ ^ (n + 1) * s₁ ^ k = s₂ ^ n * (s₂ * s₁ ^ k) := by rw [pow_succ, mul_assoc]
        _ = (s₂ ^ n * s₁ ^ k) * s₂ * W := by
              dsimp [W]; rw [hs₂_s₁_pow k]; simp only [mul_assoc]
        _ = s₁ ^ k * s₂ ^ n * (W ^ n * s₂) * W := by rw [ih]; simp only [mul_assoc]
        _ = s₁ ^ k * s₂ ^ (n + 1) * W ^ (n + 1) := by
              rw [(hs₂W.symm.pow_left n).eq, pow_succ s₂ n, pow_succ W n]
              simp only [mul_assoc]
  let A : H := s₁ ^ x.val
  let B : H := s₂ ^ u.val
  let τ₁ : H := A * B
  let τ₂ : H := s₂ ^ y.val
  let τ₃ : H := s₃ ^ (x * y).val * s₄ ^ (y.val * x.val.choose 2)
  let c₄ : ZMod p := x ^ 2 * y
  let τ₄ : H := s₄ ^ c₄.val
  have hc₄_ne : c₄ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx) hy
  have hxy_ne : x * y ≠ 0 := mul_ne_zero hx hy
  have hτ₂₁ : τ₂ * τ₁ = τ₁ * τ₂ * τ₃ := by
    dsimp [τ₁, τ₂, τ₃, A, B]
    have hmod₃ : s₃ ^ (y.val * x.val) = s₃ ^ (x * y).val := by
      rw [mul_comm y.val x.val, ← pow_mod_eq_of_pow_eq_one hs₃_p (x.val * y.val), ZMod.val_mul]
    calc s₂ ^ y.val * (s₁ ^ x.val * s₂ ^ u.val)
        = (s₂ ^ y.val * s₁ ^ x.val) * s₂ ^ u.val := (mul_assoc _ _ _).symm
      _ = s₁ ^ x.val * s₂ ^ y.val * s₃ ^ (x * y).val *
            (s₄ ^ (y.val * x.val.choose 2) * s₂ ^ u.val) := by
            rw [hs₂_pow_s₁_pow y.val x.val, hmod₃]; simp only [mul_assoc]
      _ = s₁ ^ x.val * s₂ ^ y.val * (s₃ ^ (x * y).val * s₂ ^ u.val) *
            s₄ ^ (y.val * x.val.choose 2) := by
            rw [hs₄_comm (s₂ ^ u.val) _]; simp only [mul_assoc]
      _ = s₁ ^ x.val * (s₂ ^ y.val * s₂ ^ u.val) *
            (s₃ ^ (x * y).val * s₄ ^ (y.val * x.val.choose 2)) := by
            rw [hs₃₂_pow]; simp only [mul_assoc]
      _ = s₁ ^ x.val * s₂ ^ u.val * s₂ ^ y.val *
            (s₃ ^ (x * y).val * s₄ ^ (y.val * x.val.choose 2)) := by
            rw [← pow_add, add_comm y.val u.val, pow_add]
            simp only [mul_assoc]
  have hτ₃₁ : τ₃ * τ₁ = τ₁ * τ₃ * τ₄ := by
    dsimp [τ₁, τ₃, τ₄, A, B, c₄]
    have hmod₄ : s₄ ^ ((x * y).val * x.val) = s₄ ^ (x ^ 2 * y).val := by
      rw [← pow_mod_eq_of_pow_eq_one hs₄_p ((x * y).val * x.val), ← ZMod.val_mul,
        show x * y * x = x ^ 2 * y by ring]
    calc (s₃ ^ (x * y).val * s₄ ^ (y.val * x.val.choose 2)) * (s₁ ^ x.val * s₂ ^ u.val)
        = s₃ ^ (x * y).val * (s₄ ^ (y.val * x.val.choose 2) * (s₁ ^ x.val * s₂ ^ u.val)) := by
            simp only [mul_assoc]
      _ = (s₃ ^ (x * y).val * s₁ ^ x.val) * s₂ ^ u.val * s₄ ^ (y.val * x.val.choose 2) := by
            rw [hs₄_comm (s₁ ^ x.val * s₂ ^ u.val) _]; simp only [mul_assoc]
      _ = s₁ ^ x.val * s₃ ^ (x * y).val * (s₄ ^ (x ^ 2 * y).val * s₂ ^ u.val) *
            s₄ ^ (y.val * x.val.choose 2) := by
            rw [hs₃_pow_s₁_pow (x * y).val x.val, hmod₄]; simp only [mul_assoc]
      _ = s₁ ^ x.val * (s₃ ^ (x * y).val * s₂ ^ u.val) *
            (s₄ ^ (x ^ 2 * y).val * s₄ ^ (y.val * x.val.choose 2)) := by
            rw [hs₄_comm (s₂ ^ u.val) _]; simp only [mul_assoc]
      _ = (s₁ ^ x.val * s₂ ^ u.val) *
            (s₃ ^ (x * y).val * s₄ ^ (y.val * x.val.choose 2)) * s₄ ^ (x ^ 2 * y).val := by
            rw [hs₃₂_pow, hs₄_comm (s₄ ^ (y.val * x.val.choose 2)) _]
            simp only [mul_assoc]
  have hτ₄Z : τ₄ ∈ Subgroup.center H := Subgroup.pow_mem _ hs₄Z c₄.val
  have hτ₄_p : τ₄ ^ p = 1 := by
    dsimp [τ₄]
    rw [← pow_mul, mul_comm, pow_mul, hs₄_p, one_pow]
  have hτ₃_p : τ₃ ^ p = 1 := by
    dsimp [τ₃]
    have hc : Commute (s₃ ^ (x * y).val) (s₄ ^ (y.val * x.val.choose 2)) :=
      Commute.pow_right (Subgroup.mem_center_iff.mp hs₄Z _) _
    rw [hc.mul_pow, ← pow_mul, mul_comm (x * y).val p, pow_mul, hs₃_p, one_pow,
      ← pow_mul, mul_comm _ p, pow_mul, hs₄_p, one_pow, mul_one]
  have hτ₃₂ : τ₃ * τ₂ = τ₂ * τ₃ := by
    dsimp [τ₃, τ₂]
    calc s₃ ^ (x * y).val * s₄ ^ (y.val * x.val.choose 2) * s₂ ^ y.val
        = s₃ ^ (x * y).val * (s₂ ^ y.val * s₄ ^ (y.val * x.val.choose 2)) := by
            rw [mul_assoc, hs₄_comm (s₂ ^ y.val) _]
      _ = s₂ ^ y.val * (s₃ ^ (x * y).val * s₄ ^ (y.val * x.val.choose 2)) := by
            rw [← mul_assoc, hs₃₂_pow, mul_assoc]
  have hs₄_eq_τ₄ : ∀ w : ZMod p, s₄ ^ w.val = τ₄ ^ (w * c₄⁻¹).val := by
    intro w
    dsimp [τ₄]
    rw [← pow_mul, ← pow_mod_eq_of_pow_eq_one hs₄_p (c₄.val * (w * c₄⁻¹).val),
      ← ZMod.val_mul, show c₄ * (w * c₄⁻¹) = w * (c₄ * c₄⁻¹) by ring,
      mul_inv_cancel₀ hc₄_ne, mul_one]
  have hτ₂_p : τ₂ ^ p = τ₄ ^ (b₂ * (x ^ 2)⁻¹).val := by
    have h1 : τ₂ ^ p = s₄ ^ (b₂ * y).val := by
      dsimp [τ₂]
      rw [← pow_mul, mul_comm y.val p, pow_mul, hs₂_p, ← pow_mul,
        ← pow_mod_eq_of_pow_eq_one hs₄_p (b₂.val * y.val), ← ZMod.val_mul]
    rw [h1, hs₄_eq_τ₄ (b₂ * y)]
    congr 1
    have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    dsimp [c₄]
    rw [mul_inv, mul_comm (b₂ * y), mul_assoc, ← mul_assoc y⁻¹ b₂ y, mul_comm y⁻¹ b₂,
      mul_assoc b₂ y⁻¹ y, inv_mul_cancel₀ hy, mul_one, mul_comm]
  let C : H := s₃ ^ (x * u).val * s₄ ^ (u.val * x.val.choose 2)
  let D : H := s₄ ^ (x ^ 2 * u).val
  have hBA : B * A = A * B * C := by
    dsimp [A, B, C]
    have hmod₃ : s₃ ^ (u.val * x.val) = s₃ ^ (x * u).val := by
      rw [mul_comm u.val x.val, ← pow_mod_eq_of_pow_eq_one hs₃_p (x.val * u.val), ZMod.val_mul]
    rw [hs₂_pow_s₁_pow u.val x.val, hmod₃]
  have hCA : C * A = A * C * D := by
    dsimp [A, C, D]
    have hmod₄ : s₄ ^ ((x * u).val * x.val) = s₄ ^ (x ^ 2 * u).val := by
      rw [← pow_mod_eq_of_pow_eq_one hs₄_p ((x * u).val * x.val), ← ZMod.val_mul,
        show x * u * x = x ^ 2 * u by ring]
    calc (s₃ ^ (x * u).val * s₄ ^ (u.val * x.val.choose 2)) * s₁ ^ x.val
        = s₃ ^ (x * u).val * (s₄ ^ (u.val * x.val.choose 2) * s₁ ^ x.val) := by
            simp only [mul_assoc]
      _ = (s₃ ^ (x * u).val * s₁ ^ x.val) * s₄ ^ (u.val * x.val.choose 2) := by
            rw [hs₄_comm (s₁ ^ x.val) _]; simp only [mul_assoc]
      _ = s₁ ^ x.val * s₃ ^ (x * u).val *
            (s₄ ^ (x ^ 2 * u).val * s₄ ^ (u.val * x.val.choose 2)) := by
            rw [hs₃_pow_s₁_pow (x * u).val x.val, hmod₄]; simp only [mul_assoc]
      _ = s₁ ^ x.val * (s₃ ^ (x * u).val * s₄ ^ (u.val * x.val.choose 2)) *
            s₄ ^ (x ^ 2 * u).val := by
            rw [hs₄_comm (s₄ ^ (u.val * x.val.choose 2)) _]; simp only [mul_assoc]
  have hCB : C * B = B * C := by
    dsimp [B, C]
    calc s₃ ^ (x * u).val * s₄ ^ (u.val * x.val.choose 2) * s₂ ^ u.val
        = s₃ ^ (x * u).val * (s₂ ^ u.val * s₄ ^ (u.val * x.val.choose 2)) := by
            rw [mul_assoc, hs₄_comm (s₂ ^ u.val) _]
      _ = s₂ ^ u.val * (s₃ ^ (x * u).val * s₄ ^ (u.val * x.val.choose 2)) := by
            rw [← mul_assoc, hs₃₂_pow, mul_assoc]
  have hDZ : D ∈ Subgroup.center H := Subgroup.pow_mem _ hs₄Z _
  have hCp : C ^ p = 1 := by
    dsimp [C]
    have hc : Commute (s₃ ^ (x * u).val) (s₄ ^ (u.val * x.val.choose 2)) :=
      Commute.pow_right (Subgroup.mem_center_iff.mp hs₄Z _) _
    rw [hc.mul_pow, ← pow_mul, mul_comm (x * u).val p, pow_mul, hs₃_p, one_pow,
      ← pow_mul, mul_comm _ p, pow_mul, hs₄_p, one_pow, mul_one]
  have hDp : D ^ p = 1 := by
    dsimp [D]
    rw [← pow_mul, mul_comm _ p, pow_mul, hs₄_p, one_pow]
  have hτ₁_p : τ₁ ^ p =
      τ₄ ^ (((x * b₁ + u * b₂ + if p = 3 then x ^ 2 * u else 0)) * c₄⁻¹).val := by
    have hpow := mul_pow_class_three hBA hCA hCB hDZ p
    obtain ⟨q₂, hq₂⟩ := dvd_choose_two_of_odd (hp_prime.odd_of_ne_two hp)
    have hC_ch : C ^ p.choose 2 = 1 := by rw [hq₂, pow_mul, hCp, one_pow]
    have hAp : A ^ p = s₄ ^ (x * b₁).val := by
      dsimp [A]
      rw [← pow_mul, mul_comm x.val p, pow_mul, hs₁_p, ← pow_mul, mul_comm b₁.val x.val,
        ← pow_mod_eq_of_pow_eq_one hs₄_p (x.val * b₁.val), ← ZMod.val_mul]
    have hBp : B ^ p = s₄ ^ (u * b₂).val := by
      dsimp [B]
      rw [← pow_mul, mul_comm u.val p, pow_mul, hs₂_p, ← pow_mul, mul_comm b₂.val u.val,
        ← pow_mod_eq_of_pow_eq_one hs₄_p (u.val * b₂.val), ← ZMod.val_mul]
    have hD_ch : D ^ p.choose 3 = s₄ ^ (if p = 3 then x ^ 2 * u else 0).val := by
      by_cases hp3 : p = 3
      · have hp3_ch : p.choose 3 = 1 := by rw [hp3]; decide
        rw [ite_eq_left_of_eq_true _ _ (eq_true hp3), hp3_ch, pow_one]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hp3), ZMod.val_zero, pow_zero]
        have h3lt : 3 < p := by
          have := hp_prime.two_le
          omega
        obtain ⟨q₃, hq₃⟩ := hp_prime.dvd_choose_self (by decide : 3 ≠ 0) h3lt
        rw [hq₃, pow_mul, hDp, one_pow]
    dsimp [τ₁]
    rw [hpow, hC_ch, mul_one, hAp, hBp, hD_ch,
      ← pow_val_add_of_pow_eq_one hs₄_p, ← pow_val_add_of_pow_eq_one hs₄_p, hs₄_eq_τ₄]
  have hcl : Subgroup.closure {τ₁, τ₂, τ₃, τ₄} = ⊤ := by
    let L : Subgroup H := Subgroup.closure {τ₁, τ₂, τ₃, τ₄}
    have hτ₁L : τ₁ ∈ L := Subgroup.subset_closure (by simp)
    have hτ₂L : τ₂ ∈ L := Subgroup.subset_closure (by simp)
    have hτ₃L : τ₃ ∈ L := Subgroup.subset_closure (by simp)
    have hτ₄L : τ₄ ∈ L := Subgroup.subset_closure (by simp)
    have hs₄L : s₄ ∈ L :=
      mem_of_pow_mem_of_coprime (coprime_val_of_ne_zero hc₄_ne) hτ₄L
        (by rw [hs₄_p]; exact L.one_mem)
    have hs₃xy_L : s₃ ^ (x * y).val ∈ L := by
      have heq : s₃ ^ (x * y).val = τ₃ * (s₄ ^ (y.val * x.val.choose 2))⁻¹ := by
        dsimp [τ₃]; group
      rw [heq]
      exact L.mul_mem hτ₃L (L.inv_mem (L.pow_mem hs₄L _))
    have hs₃L : s₃ ∈ L :=
      mem_of_pow_mem_of_coprime (coprime_val_of_ne_zero hxy_ne) hs₃xy_L
        (by rw [hs₃_p]; exact L.one_mem)
    have hs₂L : s₂ ∈ L :=
      mem_of_pow_mem_of_coprime (coprime_val_of_ne_zero hy) hτ₂L
        (by rw [hs₂_p]; exact L.pow_mem hs₄L _)
    have hs₁x_L : s₁ ^ x.val ∈ L := by
      have heq : s₁ ^ x.val = τ₁ * (s₂ ^ u.val)⁻¹ := by dsimp [τ₁, A, B]; group
      rw [heq]
      exact L.mul_mem hτ₁L (L.inv_mem (L.pow_mem hs₂L _))
    have hs₁L : s₁ ∈ L :=
      mem_of_pow_mem_of_coprime (coprime_val_of_ne_zero hx) hs₁x_L
        (by rw [hs₁_p]; exact L.pow_mem hs₄L _)
    apply top_unique
    rw [← DegreeP4Group.closure_σ₁_σ₂_σ₃_σ₄ p 1 0 0 b₁ b₂ 1, Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hs₁L
    · exact hs₂L
    · exact hs₃L
    · exact hs₄L
  have hcardH : Nat.card H = p ^ 4 :=
    DegreeP4Group.natCard_of_mul_eq_zero hp (by simp)
  exact ⟨(DegreeP4Group.mulEquivOfCardEq hp τ₁ τ₂ τ₃ τ₄
    (by rw [ZMod.val_zero, pow_zero, one_mul]; exact hτ₁_p)
    hτ₂_p hτ₃_p hτ₄_p
    (Subgroup.mem_center_iff.mp hτ₄Z τ₁).symm
    (Subgroup.mem_center_iff.mp hτ₄Z τ₂).symm
    (Subgroup.mem_center_iff.mp hτ₄Z τ₃).symm
    hτ₃₂
    (by rw [ZMod.val_one, pow_one]; exact hτ₃₁)
    (by rw [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one]; exact hτ₂₁)
    hcl hcardH).symm⟩

/-- For any odd prime $p$, quadratic non-residue $\alpha \in \mathbb{Z}/p\mathbb{Z}$, and
parameters $b_1, b_2 \in \mathbb{Z}/p\mathbb{Z}$, `DegreeP4Group p 1 0 0 b₁ b₂ 1` is isomorphic to
`DegreeP4Group p a₀ a₁ b₀ b₁' b₂' b₃` for some tuple satisfying
`IsTable1Param p α a₀ a₁ b₀ b₁' b₂' b₃`. -/
theorem exists_iso_table1_of_degreeP4_raw {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {α : ZMod p} (hα : ¬ IsSquare α) (b₁ b₂ : ZMod p) :
    ∃ a₀ a₁ b₀ b₁' b₂' b₃ : ZMod p,
      IsTable1Param p α a₀ a₁ b₀ b₁' b₂' b₃ ∧
        Nonempty (DegreeP4Group p 1 0 0 b₁ b₂ 1 ≃* DegreeP4Group p a₀ a₁ b₀ b₁' b₂' b₃) := by
  have hp_prime : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp_prime.one_lt⟩
  rcases eq_or_ne p 3 with rfl | hp3
  · have hα2 : α = 2 := zmod_three_eq_two_of_not_isSquare hα
    subst hα2
    fin_cases b₂
    · -- `p = 3`, `b₂ = 0` -> `(1, 0, 0, 1, 0, 1)`
      obtain ⟨e⟩ := degreeP4_raw_reparam_iso hp b₁ 0
        (x := 1) (y := 1) (u := 1 - b₁) one_ne_zero one_ne_zero
      refine ⟨1, 0, 0, 1, 0, 1, by simp, ?_⟩
      have hb₁' : ((1 * b₁ + (1 - b₁) * (0 : ZMod 3) +
          if (3 : ℕ) = 3 then (1 : ZMod 3) ^ 2 * (1 - b₁) else 0) *
          ((1 : ZMod 3) ^ 2 * 1)⁻¹) = 1 := by
        simp
      have hb₂' : (0 : ZMod 3) * ((1 : ZMod 3) ^ 2)⁻¹ = 0 := by simp
      rw [hb₁', hb₂'] at e
      exact ⟨e⟩
    · -- `p = 3`, `b₂ = 1` -> `(1, 0, 0, 1, 1, 1)`
      obtain ⟨e⟩ := degreeP4_raw_reparam_iso hp b₁ 1
        (x := 1) (y := 1) (u := 2 * (1 - b₁)) one_ne_zero one_ne_zero
      refine ⟨1, 0, 0, 1, 1, 1, by simp, ?_⟩
      have hb₁' : ((1 * b₁ + 2 * (1 - b₁) * (1 : ZMod 3) +
          if (3 : ℕ) = 3 then (1 : ZMod 3) ^ 2 * (2 * (1 - b₁)) else 0) *
          ((1 : ZMod 3) ^ 2 * 1)⁻¹) = 1 := by
        have h41 : (4 : ZMod 3) = 1 := rfl
        simp only [ ↓reduceIte, one_pow, one_mul, mul_one, inv_one ]
        calc b₁ + 2 * (1 - b₁) + 2 * (1 - b₁)
            = b₁ + (4 : ZMod 3) * (1 - b₁) := by ring
          _ = b₁ + (1 : ZMod 3) * (1 - b₁) := by rw [h41]
          _ = 1 := by ring
      have hb₂' : (1 : ZMod 3) * ((1 : ZMod 3) ^ 2)⁻¹ = 1 := by simp
      rw [hb₁', hb₂'] at e
      exact ⟨e⟩
    · -- `p = 3`, `b₂ = 2 = α`
      by_cases hb₁0 : b₁ = 0
      · subst hb₁0
        exact ⟨1, 0, 0, 0, 2, 1, by simp, ⟨MulEquiv.refl _⟩⟩
      · obtain ⟨e⟩ := degreeP4_raw_reparam_iso hp b₁ 2
          (x := 1) (y := b₁) (u := 0) one_ne_zero hb₁0
        refine ⟨1, 0, 0, 1, 2, 1, by simp, ?_⟩
        have hb₁' : ((1 * b₁ + (0 : ZMod 3) * 2 +
            if (3 : ℕ) = 3 then (1 : ZMod 3) ^ 2 * 0 else 0) *
            ((1 : ZMod 3) ^ 2 * b₁)⁻¹) = 1 := by
          simp [mul_inv_cancel₀ hb₁0]
        have hb₂' : (2 : ZMod 3) * ((1 : ZMod 3) ^ 2)⁻¹ = 2 := by simp
        rw [hb₁', hb₂'] at e
        exact ⟨e⟩
  · -- `p ≠ 3`
    by_cases hb₂0 : b₂ = 0
    · subst hb₂0
      by_cases hb₁0 : b₁ = 0
      · subst hb₁0
        refine ⟨1, 0, 0, 0, 0, 1, ?_, ⟨MulEquiv.refl _⟩⟩
        simp [hp3]
      · obtain ⟨e⟩ := degreeP4_raw_reparam_iso hp b₁ 0
          (x := 1) (y := b₁) (u := 0) one_ne_zero hb₁0
        refine ⟨1, 0, 0, 1, 0, 1, by simp, ?_⟩
        have hb₁' : ((1 * b₁ + (0 : ZMod p) * 0 +
            if p = 3 then (1 : ZMod p) ^ 2 * 0 else 0) *
            ((1 : ZMod p) ^ 2 * b₁)⁻¹) = 1 := by
          simp [hp3, mul_inv_cancel₀ hb₁0]
        have hb₂' : (0 : ZMod p) * ((1 : ZMod p) ^ 2)⁻¹ = 0 := by simp
        rw [hb₁', hb₂'] at e
        exact ⟨e⟩
    · rcases exists_eq_sq_or_eq_mul_sq_zmod hp hα hb₂0 with ⟨x, hx_ne, rfl⟩ | ⟨x, hx_ne, hbx⟩
      · -- `b₂ = x ^ 2` -> `(1, 0, 0, 1, 1, 1)`
        have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_ne
        obtain ⟨e⟩ := degreeP4_raw_reparam_iso hp b₁ (x ^ 2)
          (x := x) (y := 1) (u := (x ^ 2 - x * b₁) * (x ^ 2)⁻¹) hx_ne one_ne_zero
        refine ⟨1, 0, 0, 1, 1, 1, by simp, ?_⟩
        have hb₁' : ((x * b₁ + (x ^ 2 - x * b₁) * (x ^ 2)⁻¹ * x ^ 2 +
            if p = 3 then x ^ 2 * ((x ^ 2 - x * b₁) * (x ^ 2)⁻¹) else 0) *
            (x ^ 2 * 1)⁻¹) = 1 := by
          rw [ite_eq_right_of_eq_false _ _ (eq_false hp3), add_zero, mul_one,
            mul_assoc (x ^ 2 - x * b₁), inv_mul_cancel₀ hx2_ne, mul_one,
            add_sub_cancel, mul_inv_cancel₀ hx2_ne]
        have hb₂' : x ^ 2 * (x ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hx2_ne
        rw [hb₁', hb₂'] at e
        exact ⟨e⟩
      · -- `b₂ = α * x ^ 2` -> `(1, 0, 0, 1, α, 1)`
        have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_ne
        obtain ⟨e⟩ := degreeP4_raw_reparam_iso hp b₁ b₂
          (x := x) (y := 1) (u := (x ^ 2 - x * b₁) * b₂⁻¹) hx_ne one_ne_zero
        refine ⟨1, 0, 0, 1, α, 1, by simp, ?_⟩
        have hb₁' : ((x * b₁ + (x ^ 2 - x * b₁) * b₂⁻¹ * b₂ +
            if p = 3 then x ^ 2 * ((x ^ 2 - x * b₁) * b₂⁻¹) else 0) *
            (x ^ 2 * 1)⁻¹) = 1 := by
          rw [ite_eq_right_of_eq_false _ _ (eq_false hp3), add_zero, mul_one,
            mul_assoc (x ^ 2 - x * b₁), inv_mul_cancel₀ hb₂0, mul_one,
            add_sub_cancel, mul_inv_cancel₀ hx2_ne]
        have hb₂' : b₂ * (x ^ 2)⁻¹ = α := by
          rw [hbx, mul_assoc, mul_inv_cancel₀ hx2_ne, mul_one]
        rw [hb₁', hb₂'] at e
        exact ⟨e⟩

/-! ### Full Burnside Classification of Non-Abelian Groups of Order $p^4$ -/

/-- Every group $G$ of order $p^4$ ($p$ an odd prime) whose center has cardinality $p$ is
isomorphic to `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃` for some parameter tuple satisfying
`IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃`, where $\alpha \in \mathbb{Z}/p\mathbb{Z}$ is any quadratic
non-residue modulo $p$. -/
theorem exists_iso_of_card_eq_pow_four_of_natCard_center_eq_p {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {α : ZMod p} (hα : ¬ IsSquare α) {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ 4) (hZ : Nat.card (Subgroup.center G) = p) :
    ∃ a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p,
      IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃ ∧
        Nonempty (G ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) := by
  obtain ⟨b₁, b₂, ⟨e₁⟩⟩ := exists_iso_degreeP4_raw_of_natCard_center_eq_p hp hcard hZ
  obtain ⟨a₀, a₁, b₀, b₁', b₂', b₃, hparam, ⟨e₂⟩⟩ :=
    exists_iso_table1_of_degreeP4_raw hp hα b₁ b₂
  exact ⟨a₀, a₁, b₀, b₁', b₂', b₃, hparam, ⟨e₁.trans e₂⟩⟩

/-- Burnside's classification of non-abelian groups of order $p^4$ ($p$ an odd prime): for any
quadratic non-residue $\alpha \in \mathbb{Z}/p\mathbb{Z}$, every non-abelian group $G$ of order
$p^4$ is isomorphic either to `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃` for a parameter tuple satisfying
`IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃`, or to `TenthP4Group p`. -/
theorem exists_iso_table1_or_tenthP4Group {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {α : ZMod p} (hα : ¬ IsSquare α) {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ 4) (hnc : ¬ IsMulCommutative G) :
    (∃ a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p,
      IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃ ∧
        Nonempty (G ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)) ∨
      Nonempty (G ≃* TenthP4Group p) := by
  rcases natCard_center_of_card_eq_pow_four_of_not_comm hcard hnc with hZp | hZsq
  · exact Or.inl (exists_iso_of_card_eq_pow_four_of_natCard_center_eq_p hp hα hcard hZp)
  · exact exists_iso_of_card_eq_pow_four_of_natCard_center_eq_sq hp α hcard hnc hZsq

/-- Characterization of non-abelian groups of order $p^4$ ($p$ an odd prime): for any quadratic
non-residue $\alpha \in \mathbb{Z}/p\mathbb{Z}$, a group $G$ has cardinality $p^4$ and is
non-abelian if and only if $G$ is isomorphic either to `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃` for some
tuple satisfying `IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃`, or to `TenthP4Group p`. -/
theorem card_eq_pow_four_and_not_isMulCommutative_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {α : ZMod p} (hα : ¬ IsSquare α) {G : Type*} [Group G] :
    (Nat.card G = p ^ 4 ∧ ¬ IsMulCommutative G) ↔
      ((∃ a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p,
        IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃ ∧
          Nonempty (G ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)) ∨
        Nonempty (G ≃* TenthP4Group p)) := by
  constructor
  · rintro ⟨hcard, hnc⟩
    exact exists_iso_table1_or_tenthP4Group hp hα hcard hnc
  · intro h
    rcases h with h1 | h2
    · obtain ⟨a₀, a₁, b₀, b₁, b₂, b₃, hparam, ⟨e⟩⟩ := h1
      refine ⟨?_, ?_⟩
      · rw [Nat.card_congr e.toEquiv]
        exact hparam.natCard_degreeP4Group hp
      · intro hcomm
        refine hparam.not_isMulCommutative hp ⟨⟨fun x y => ?_⟩⟩
        apply e.symm.injective
        rw [map_mul, map_mul]
        exact @mul_comm G ⟨hcomm.is_comm.comm⟩ (e.symm x) (e.symm y)
    · obtain ⟨e⟩ := h2
      refine ⟨?_, ?_⟩
      · rw [Nat.card_congr e.toEquiv, TenthP4Group.natCard]
      · intro hcomm
        refine TenthP4Group.not_isMulCommutative p ⟨⟨fun x y => ?_⟩⟩
        apply e.symm.injective
        rw [map_mul, map_mul]
        exact @mul_comm G ⟨hcomm.is_comm.comm⟩ (e.symm x) (e.symm y)

end Papers.arxiv_2403_02442
