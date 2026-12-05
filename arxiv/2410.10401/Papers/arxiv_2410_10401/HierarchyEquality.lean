module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Surbhi and Geetha Venkataraman,
"Infinite groups with isomorphic power graph and commuting graph", arXiv:2410.10401 (v1),
https://arxiv.org/abs/2410.10401v1. Original paper copyright (c) 2024 Surbhi and Geetha
Venkataraman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.PowerGraph.Commuting
public import Mathlib.GroupTheory.Torsion

import PaperLib.GroupTheory.PowerGraph.Complement
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Equality of Power, Enhanced Power, and Commuting Graphs of Arbitrary Groups (`arXiv:2410.10401v1`)

Lean 4 formalization of Section 1 (Theorems 1–3) and Section 2 (Theorems 1–2 and Corollary 3) of
Surbhi and Geetha Venkataraman, *Infinite groups with isomorphic power graph and commuting graph*
(`arXiv:2410.10401v1`), characterizing when any two of the three graphs in Cameron's hierarchy
(`Group.powerGraph G`, `Group.enhancedPowerGraph G`, `Group.totalCommutingGraph G`) coincide for an
arbitrary (possibly infinite) group `G`, together with the torsion-group specialization and
ascending-chain hereditary criteria:

1. **Equality of power graph and enhanced power graph**: proves that
   `powerGraph G = enhancedPowerGraph G` if and only if `G` contains neither a subgroup isomorphic
   to `Multiplicative ℤ` nor a subgroup isomorphic to
   `Multiplicative (ZMod p) × Multiplicative (ZMod q)` for distinct primes `p ≠ q`, and deduces the
   torsion-group criterion under `IsMulTorsion G`.
2. **Equality of enhanced power graph and commuting graph**: proves via the structure theorem for
   finitely generated abelian groups applied to two-generator commuting subgroups that
   `enhancedPowerGraph G = totalCommutingGraph G` if and only if `G` contains no subgroup isomorphic
   to `Multiplicative ℤ × Multiplicative ℤ`, `Multiplicative ℤ × Multiplicative (ZMod p)`, or
   `Multiplicative (ZMod p) × Multiplicative (ZMod p)` for any prime `p`.
3. **Equality of power graph and commuting graph**: combines the two characterizations along
   `powerGraph G ≤ enhancedPowerGraph G ≤ totalCommutingGraph G` to show that
   `powerGraph G = totalCommutingGraph G` if and only if `G` avoids subgroups isomorphic to
   `Multiplicative ℤ`, `Multiplicative ℤ × Multiplicative ℤ`,
   `Multiplicative ℤ × Multiplicative (ZMod p)`, and
   `Multiplicative (ZMod p) × Multiplicative (ZMod q)` for any primes `p, q` (not necessarily
   distinct).
4. **Ascending-chain hereditary criteria**: proves that for an ascending chain of subgroups
   `K : ℕ → Subgroup G` exhausting `G` (stated both via set-theoretic union
   `⋃ n, (K n : Set G) = Set.univ` and via subgroup supremum `⨆ n, K n = ⊤`), equality of
   `powerGraph` with `enhancedPowerGraph` and of `enhancedPowerGraph` with
   `totalCommutingGraph` holds on `G` if and only if it holds on every `K i`.

## Main declarations

- `Papers.arxiv_2410_10401.powerGraph_eq_enhancedPowerGraph_iff`,
  `Papers.arxiv_2410_10401.powerGraph_eq_enhancedPowerGraph_iff_of_isTorsion`.
- `Papers.arxiv_2410_10401.enhancedPowerGraph_eq_totalCommutingGraph_iff`.
- `Papers.arxiv_2410_10401.powerGraph_eq_totalCommutingGraph_iff`.
- `Papers.arxiv_2410_10401.powerGraph_eq_enhancedPowerGraph_iff_forall_iUnion`,
  `Papers.arxiv_2410_10401.enhancedPowerGraph_eq_totalCommutingGraph_iff_forall_chain`,
  `Papers.arxiv_2410_10401.powerGraph_eq_enhancedPowerGraph_iff_forall_iSup`,
  `Papers.arxiv_2410_10401.enhancedPowerGraph_eq_totalCommutingGraph_iff_forall_iSup`,
  `Papers.arxiv_2410_10401.hereditary_chain_iff`.

## Source correspondence

Source correspondence in `arXiv:2410.10401v1`
(`infinite_groups_with_isomorphic-power_and_commuting_graphs_arxiv.tex` under
`arXiv:2410.10401`):
- `\label{thm1}`, `\label{theo1}` (and Section 2 torsion remark):
    `Papers.arxiv_2410_10401.powerGraph_eq_enhancedPowerGraph_iff`,
    `Papers.arxiv_2410_10401.powerGraph_eq_enhancedPowerGraph_iff_of_isTorsion`.
- `\label{thm2}`, `\label{theo2}`:
    `Papers.arxiv_2410_10401.enhancedPowerGraph_eq_totalCommutingGraph_iff`.
- `\label{thm3}`: `Papers.arxiv_2410_10401.powerGraph_eq_totalCommutingGraph_iff`.
- `\label{hereditary}`:
  `Papers.arxiv_2410_10401.powerGraph_eq_enhancedPowerGraph_iff_forall_iUnion`,
  `Papers.arxiv_2410_10401.enhancedPowerGraph_eq_totalCommutingGraph_iff_forall_chain`,
  `Papers.arxiv_2410_10401.powerGraph_eq_enhancedPowerGraph_iff_forall_iSup`,
  `Papers.arxiv_2410_10401.enhancedPowerGraph_eq_totalCommutingGraph_iff_forall_iSup`,
  `Papers.arxiv_2410_10401.hereditary_chain_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10401

open Group

/-! ### Private Algebraic and Graph-Transport Helpers -/

section Helpers

private lemma prod_fst_zpow {A B : Type*} [Group A] [Group B] (x : A × B) (k : ℤ) :
    (x ^ k).1 = x.1 ^ k :=
  (MonoidHom.fst A B).map_zpow x k

private lemma prod_snd_zpow {A B : Type*} [Group A] [Group B] (x : A × B) (k : ℤ) :
    (x ^ k).2 = x.2 ^ k :=
  (MonoidHom.snd A B).map_zpow x k

private lemma exists_subgroup_mulEquiv_of_injective {G A : Type*} [Group G] [Group A]
    (f : A →* G) (hf : Function.Injective f) :
    ∃ H : Subgroup G, Nonempty (H ≃* A) :=
  ⟨f.range, ⟨(MonoidHom.ofInjective hf).symm⟩⟩

private lemma powerGraph_eq_enhancedPowerGraph_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h : powerGraph G₁ = enhancedPowerGraph G₁) :
    powerGraph G₂ = enhancedPowerGraph G₂ := by
  ext u v
  have h1 := e.symm.powerGraphIso.map_rel_iff (a := u) (b := v)
  have h2 := e.symm.enhancedPowerGraphIso.map_rel_iff (a := u) (b := v)
  simp only [MulEquiv.powerGraphIso_apply, MulEquiv.enhancedPowerGraphIso_apply, h] at h1 h2
  exact h1.symm.trans h2

private lemma enhancedPowerGraph_eq_totalCommutingGraph_of_mulEquiv {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (h : enhancedPowerGraph G₁ = totalCommutingGraph G₁) :
    enhancedPowerGraph G₂ = totalCommutingGraph G₂ := by
  ext u v
  have h1 := e.symm.enhancedPowerGraphIso.map_rel_iff (a := u) (b := v)
  have h2 := e.symm.totalCommutingGraphIso.map_rel_iff (a := u) (b := v)
  simp only [MulEquiv.enhancedPowerGraphIso_apply,
    MulEquiv.totalCommutingGraphIso_apply, h] at h1 h2
  exact h1.symm.trans h2

private def zmodMulHom {G : Type*} [Group G] (g : G) (n : ℕ) [NeZero n] (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* G where
  toFun u := g ^ u.toAdd.val
  map_one' := by simp
  map_mul' u v := by
    change g ^ (u.toAdd + v.toAdd).val = g ^ u.toAdd.val * g ^ v.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    calc
      g ^ ((u.toAdd.val + v.toAdd.val) % n)
        = (g ^ n) ^ ((u.toAdd.val + v.toAdd.val) / n) *
            g ^ ((u.toAdd.val + v.toAdd.val) % n) := by
          rw [hg, one_pow, one_mul]
      _ = g ^ (u.toAdd.val + v.toAdd.val) := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]

private lemma eq_of_pow_eq_of_lt_orderOf {G : Type*} [Group G] {g : G} {a b : ℕ}
    (hle : a ≤ b) (hb : b < orderOf g) (h : g ^ a = g ^ b) : a = b := by
  have hpow : g ^ (b - a) = 1 := by
    have hmul : g ^ (b - a) * g ^ a = 1 * g ^ a := by
      rw [← pow_add, Nat.sub_add_cancel hle, ← h, one_mul]
    exact mul_right_cancel hmul
  have hdvd : orderOf g ∣ b - a := orderOf_dvd_iff_pow_eq_one.mpr hpow
  by_contra hne
  have hpos : 0 < b - a := by omega
  have hlt : b - a < orderOf g := by omega
  exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd

private lemma zmodMulHom_injective {G : Type*} [Group G] {g : G} {n : ℕ} [NeZero n]
    (hord : orderOf g = n) :
    Function.Injective (zmodMulHom g n (hord ▸ pow_orderOf_eq_one g)) := by
  intro u v huv
  change g ^ u.toAdd.val = g ^ v.toAdd.val at huv
  have hu : u.toAdd.val < orderOf g := hord ▸ ZMod.val_lt u.toAdd
  have hv : v.toAdd.val < orderOf g := hord ▸ ZMod.val_lt v.toAdd
  have hval : u.toAdd.val = v.toAdd.val := by
    rcases le_total u.toAdd.val v.toAdd.val with hle | hle
    · exact eq_of_pow_eq_of_lt_orderOf hle hv huv
    · exact (eq_of_pow_eq_of_lt_orderOf hle hu huv.symm).symm
  exact Multiplicative.toAdd.injective (ZMod.val_injective n hval)

private def intMulHom {G : Type*} [Group G] (g : G) : Multiplicative ℤ →* G where
  toFun m := g ^ m.toAdd
  map_one' := by simp
  map_mul' m n := by
    change g ^ (m.toAdd + n.toAdd) = g ^ m.toAdd * g ^ n.toAdd
    exact zpow_add g m.toAdd n.toAdd

private lemma intMulHom_injective_of_not_isOfFinOrder {G : Type*} [Group G] {g : G}
    (hg : ¬ IsOfFinOrder g) :
    Function.Injective (intMulHom g) := by
  intro m n hmn
  change g ^ m.toAdd = g ^ n.toAdd at hmn
  by_contra hne
  have hsub_ne : m.toAdd - n.toAdd ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hne (Multiplicative.toAdd.injective h))
  have hzpow : g ^ (m.toAdd - n.toAdd) = 1 := by
    rw [zpow_sub, hmn, mul_inv_cancel]
  let k := (m.toAdd - n.toAdd).natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr hsub_ne
  have hpow : g ^ k = 1 := by
    rw [← zpow_natCast]
    rcases Int.natAbs_eq (m.toAdd - n.toAdd) with h | h
    · rw [← h]; exact hzpow
    · have hneg : (k : ℤ) = -(m.toAdd - n.toAdd) := by omega
      rw [hneg, zpow_neg, hzpow, inv_one]
  exact hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk_pos, hpow⟩)

private lemma exists_two_primes_dvd_of_not_isPrimePow :
    ∀ {n : ℕ}, 1 < n → ¬ IsPrimePow n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hnp
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm_gt_one : 1 < m := by
      by_contra hle
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl
      · omega
      · apply hnp
        rw [isPrimePow_nat_iff]
        exact ⟨p, 1, hp, Nat.one_pos, by rw [pow_one, hm, mul_one]⟩
    have hm_lt : m < n := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    have hm_dvd_n : m ∣ n := ⟨p, by rw [hm, mul_comm]⟩
    by_cases hmp : IsPrimePow m
    · obtain ⟨q, k, hq, hk, hqm⟩ := (isPrimePow_nat_iff m).mp hmp
      by_cases hqp : p = q
      · exfalso
        apply hnp
        rw [isPrimePow_nat_iff]
        refine ⟨p, k + 1, hp, by omega, ?_⟩
        rw [pow_succ', hqp, hqm, ← hqp, ← hm]
      · refine ⟨p, q, hp, hq, hqp, hpdvd, ?_⟩
        have hqdvd_m : q ∣ m := by
          rw [← hqm]
          exact dvd_pow_self q (by omega)
        exact hqdvd_m.trans hm_dvd_n
    · obtain ⟨p', q', hp', hq', hpq', hp'm, hq'm⟩ := ih m hm_lt hm_gt_one hmp
      exact ⟨p', q', hp', hq', hpq', hp'm.trans hm_dvd_n, hq'm.trans hm_dvd_n⟩

end Helpers

/-! ### Theorem 1: Equality of Power Graph and Enhanced Power Graph -/

section PowerEqEnhanced

private lemma powerGraph_ne_enhancedPowerGraph_int :
    powerGraph (Multiplicative ℤ) ≠ enhancedPowerGraph (Multiplicative ℤ) := by
  intro heq
  let u : Multiplicative ℤ := Multiplicative.ofAdd 2
  let v : Multiplicative ℤ := Multiplicative.ofAdd 3
  have huv : u ≠ v := fun h ↦ by
    have h' : (2 : ℤ) = 3 := Multiplicative.ofAdd.injective h
    omega
  have henh : (enhancedPowerGraph (Multiplicative ℤ)).Adj u v := by
    rw [enhancedPowerGraph_adj]
    refine ⟨huv, Multiplicative.ofAdd 1, ?_, ?_⟩
    · rw [Subgroup.mem_zpowers_iff]
      exact ⟨2, Multiplicative.toAdd.injective (by simp [u])⟩
    · rw [Subgroup.mem_zpowers_iff]
      exact ⟨3, Multiplicative.toAdd.injective (by simp [v])⟩
  have hpow : (powerGraph (Multiplicative ℤ)).Adj u v := heq ▸ henh
  rw [powerGraph_adj] at hpow
  rcases hpow.2 with hu | hv
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu
    have hk' : k * 3 = 2 := by simpa [u, v] using congrArg Multiplicative.toAdd hk
    omega
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hv
    have hk' : k * 2 = 3 := by simpa [u, v] using congrArg Multiplicative.toAdd hk
    omega

private lemma powerGraph_ne_enhancedPowerGraph_zmod_prod {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    powerGraph (Multiplicative (ZMod p) × Multiplicative (ZMod q)) ≠
      enhancedPowerGraph (Multiplicative (ZMod p) × Multiplicative (ZMod q)) := by
  intro heq
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let A := Multiplicative (ZMod p) × Multiplicative (ZMod q)
  let u : A := (Multiplicative.ofAdd 1, 1)
  let v : A := (1, Multiplicative.ofAdd 1)
  let z : A := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
  have hu1 : Multiplicative.ofAdd (1 : ZMod p) ≠ 1 := fun h ↦
    one_ne_zero (Multiplicative.ofAdd.injective h)
  have hv1 : Multiplicative.ofAdd (1 : ZMod q) ≠ 1 := fun h ↦
    one_ne_zero (Multiplicative.ofAdd.injective h)
  have huv : u ≠ v := fun h ↦ hu1 (congrArg Prod.fst h)
  have hcop : Nat.gcd p q = 1 := (Nat.coprime_primes hp hq).mpr hpq
  have hbez : (1 : ℤ) = p * Nat.gcdA p q + q * Nat.gcdB p q := by
    simpa [hcop] using Nat.gcd_eq_gcd_ab p q
  have henh : (enhancedPowerGraph A).Adj u v := by
    rw [enhancedPowerGraph_adj]
    refine ⟨huv, z, ?_, ?_⟩
    · rw [Subgroup.mem_zpowers_iff]
      refine ⟨(q : ℤ) * Nat.gcdB p q, Prod.ext ?_ ?_⟩
      · apply Multiplicative.toAdd.injective
        change ((q : ℤ) * Nat.gcdB p q) • (1 : ZMod p) = 1
        have h1 : (((q : ℤ) * Nat.gcdB p q : ℤ) : ZMod p) = 1 := by
          have hsub : ((q : ℤ) * Nat.gcdB p q : ℤ) = 1 - p * Nat.gcdA p q := by linarith
          rw [hsub]
          simp
        simpa using h1
      · apply Multiplicative.toAdd.injective
        change ((q : ℤ) * Nat.gcdB p q) • (1 : ZMod q) = 0
        simp
    · rw [Subgroup.mem_zpowers_iff]
      refine ⟨(p : ℤ) * Nat.gcdA p q, Prod.ext ?_ ?_⟩
      · apply Multiplicative.toAdd.injective
        change ((p : ℤ) * Nat.gcdA p q) • (1 : ZMod p) = 0
        simp
      · apply Multiplicative.toAdd.injective
        change ((p : ℤ) * Nat.gcdA p q) • (1 : ZMod q) = 1
        have h1 : (((p : ℤ) * Nat.gcdA p q : ℤ) : ZMod q) = 1 := by
          have hsub : ((p : ℤ) * Nat.gcdA p q : ℤ) = 1 - q * Nat.gcdB p q := by linarith
          rw [hsub]
          simp
        simpa using h1
  have hpow : (powerGraph A).Adj u v := heq ▸ henh
  rw [powerGraph_adj] at hpow
  rcases hpow.2 with hu | hv
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu
    have hfst : (1 : Multiplicative (ZMod p)) ^ k = Multiplicative.ofAdd 1 := by
      have h1 := (prod_fst_zpow v k).symm.trans (congrArg Prod.fst hk)
      simpa [u, v] using h1
    rw [one_zpow] at hfst
    exact hu1 hfst.symm
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hv
    have hsnd : (1 : Multiplicative (ZMod q)) ^ k = Multiplicative.ofAdd 1 := by
      have h2 := (prod_snd_zpow u k).symm.trans (congrArg Prod.snd hk)
      simpa [u, v] using h2
    rw [one_zpow] at hsnd
    exact hv1 hsnd.symm

/-- For any group `G`, `powerGraph G = enhancedPowerGraph G` if and only if `G` contains neither a
subgroup isomorphic to `Multiplicative ℤ` nor a subgroup isomorphic to
`Multiplicative (ZMod p) × Multiplicative (ZMod q)` for distinct primes `p ≠ q`. -/
theorem powerGraph_eq_enhancedPowerGraph_iff (G : Type*) [Group G] :
    powerGraph G = enhancedPowerGraph G ↔
      (¬ ∃ H : Subgroup G, Nonempty (H ≃* Multiplicative ℤ)) ∧
      ¬ ∃ (p q : ℕ) (H : Subgroup G), p.Prime ∧ q.Prime ∧ p ≠ q ∧
        Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod q)) := by
  refine ⟨fun heq ↦ ⟨?_, ?_⟩, fun ⟨hnoZ, hnoPQ⟩ ↦ ?_⟩
  · rintro ⟨H, ⟨e⟩⟩
    exact powerGraph_ne_enhancedPowerGraph_int
      (powerGraph_eq_enhancedPowerGraph_of_mulEquiv e
        (powerGraph_subgroup_eq_enhancedPowerGraph_of_eq heq H))
  · rintro ⟨p, q, H, hp, hq, hpq, ⟨e⟩⟩
    exact powerGraph_ne_enhancedPowerGraph_zmod_prod hp hq hpq
      (powerGraph_eq_enhancedPowerGraph_of_mulEquiv e
        (powerGraph_subgroup_eq_enhancedPowerGraph_of_eq heq H))
  · refine le_antisymm (powerGraph_le_enhancedPowerGraph G) fun x y hadj ↦ ?_
    rw [enhancedPowerGraph_adj] at hadj
    obtain ⟨hxy, z, hxz, hyz⟩ := hadj
    by_cases hfin : IsOfFinOrder z
    · let C := Subgroup.zpowers z
      have hcard_ne : Nat.card C ≠ 0 := by
        rw [Nat.card_zpowers]
        obtain ⟨n, hn_pos, hzn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
        intro h0
        have hd : orderOf z ∣ n := orderOf_dvd_iff_pow_eq_one.mpr hzn
        rw [h0, zero_dvd_iff] at hd
        omega
      have : Finite C := Nat.finite_of_card_ne_zero hcard_ne
      let x' : C := ⟨x, hxz⟩
      let y' : C := ⟨y, hyz⟩
      have hx'y' : x' ≠ y' := fun h ↦ hxy (congrArg Subtype.val h)
      have : Nontrivial C := ⟨⟨x', y', hx'y'⟩⟩
      by_cases hpp : IsPrimePow (Nat.card C)
      · have htop : powerGraph C = ⊤ :=
          powerGraph_eq_top_iff_of_nontrivial.mpr ⟨Subgroup.isCyclic_zpowers z, hpp⟩
        have hadjC : (powerGraph C).Adj x' y' := htop.symm ▸ hx'y'
        have hmap := (powerGraphSubgroupIso C).map_rel_iff (a := x') (b := y')
        simp only [powerGraphSubgroupIso_apply, SimpleGraph.induce_adj] at hmap
        exact hmap.mp hadjC
      · exfalso
        obtain ⟨p, q, hp, hq, hpq, hpdvd, hqdvd⟩ :=
          exists_two_primes_dvd_of_not_isPrimePow Finite.one_lt_card hpp
        have : Fact p.Prime := ⟨hp⟩
        have : Fact q.Prime := ⟨hq⟩
        obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := C) p hpdvd
        obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := C) q hqdvd
        have haG : orderOf (a : G) = p := by simpa [Subgroup.orderOf_coe] using ha
        have hbG : orderOf (b : G) = q := by simpa [Subgroup.orderOf_coe] using hb
        have hap : (a : G) ^ p = 1 := haG ▸ pow_orderOf_eq_one (a : G)
        have hbq : (b : G) ^ q = 1 := hbG ▸ pow_orderOf_eq_one (b : G)
        have hab_comm : Commute (a : G) (b : G) := by
          obtain ⟨ma, hma⟩ := Subgroup.mem_zpowers_iff.mp a.2
          obtain ⟨mb, hmb⟩ := Subgroup.mem_zpowers_iff.mp b.2
          rw [← hma, ← hmb]
          exact (Commute.refl z).zpow_zpow ma mb
        let φp := zmodMulHom (a : G) p hap
        let φq := zmodMulHom (b : G) q hbq
        let ψ : Multiplicative (ZMod p) × Multiplicative (ZMod q) →* G :=
          { toFun := fun uv ↦ φp uv.1 * φq uv.2
            map_one' := by simp [φp, φq]
            map_mul' := fun u v ↦ by
              simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
              have hc : Commute (φp v.1) (φq u.2) :=
                hab_comm.pow_pow v.1.toAdd.val u.2.toAdd.val
              calc
                (φp u.1 * φp v.1) * (φq u.2 * φq v.2)
                  = φp u.1 * (φp v.1 * φq u.2) * φq v.2 := by group
                _ = φp u.1 * (φq u.2 * φp v.1) * φq v.2 := by rw [hc.eq]
                _ = (φp u.1 * φq u.2) * (φp v.1 * φq v.2) := by group }
        have hψ_inj : Function.Injective ψ := by
          intro u v huv
          change φp u.1 * φq u.2 = φp v.1 * φq v.2 at huv
          let w := φp (v.1⁻¹ * u.1)
          have hw_eq : w = φq (v.2 * u.2⁻¹) := by
            simp only [w, map_mul, map_inv]
            calc
              (φp v.1)⁻¹ * φp u.1 = (φp v.1)⁻¹ * (φp u.1 * φq u.2) * (φq u.2)⁻¹ := by group
              _ = (φp v.1)⁻¹ * (φp v.1 * φq v.2) * (φq u.2)⁻¹ := by rw [huv]
              _ = φq v.2 * (φq u.2)⁻¹ := by group
          have hwp : w ^ p = 1 := by
            change ((a : G) ^ (v.1⁻¹ * u.1).toAdd.val) ^ p = 1
            rw [← pow_mul, mul_comm, pow_mul, hap, one_pow]
          have hwq : w ^ q = 1 := by
            rw [hw_eq]
            change ((b : G) ^ (v.2 * u.2⁻¹).toAdd.val) ^ q = 1
            rw [← pow_mul, mul_comm, pow_mul, hbq, one_pow]
          have hdvd_p : orderOf w ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hwp
          have hdvd_q : orderOf w ∣ q := orderOf_dvd_iff_pow_eq_one.mpr hwq
          have hdvd_gcd : orderOf w ∣ Nat.gcd p q := Nat.dvd_gcd hdvd_p hdvd_q
          rw [(Nat.coprime_primes hp hq).mpr hpq, Nat.dvd_one] at hdvd_gcd
          have hw1 : w = 1 := orderOf_eq_one_iff.mp hdvd_gcd
          have hinj_p : Function.Injective φp := zmodMulHom_injective haG
          have hinj_q : Function.Injective φq := zmodMulHom_injective hbG
          have hu1 : u.1 = v.1 := by
            have h1 : φp (v.1⁻¹ * u.1) = φp 1 := by simpa [w] using hw1
            exact (inv_mul_eq_one.mp (hinj_p h1)).symm
          have hu2 : u.2 = v.2 := by
            have h2 : φq (v.2 * u.2⁻¹) = φq 1 := by simpa [hw_eq] using hw1
            exact (mul_inv_eq_one.mp (hinj_q h2)).symm
          exact Prod.ext hu1 hu2
        obtain ⟨H, hH⟩ := exists_subgroup_mulEquiv_of_injective ψ hψ_inj
        exact hnoPQ ⟨p, q, H, hp, hq, hpq, hH⟩
    · exfalso
      exact hnoZ (exists_subgroup_mulEquiv_of_injective (intMulHom z)
        (intMulHom_injective_of_not_isOfFinOrder hfin))

/-- For any torsion group `G` (`IsMulTorsion G`), `powerGraph G = enhancedPowerGraph G` if and only
if `G` contains no subgroup isomorphic to `Multiplicative (ZMod p) × Multiplicative (ZMod q)` for
distinct primes `p ≠ q`. -/
theorem powerGraph_eq_enhancedPowerGraph_iff_of_isTorsion {G : Type*} [Group G]
    (hG : IsMulTorsion G) :
    powerGraph G = enhancedPowerGraph G ↔
      ¬ ∃ (p q : ℕ) (H : Subgroup G), p.Prime ∧ q.Prime ∧ p ≠ q ∧
        Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod q)) := by
  rw [powerGraph_eq_enhancedPowerGraph_iff G]
  refine and_iff_right ?_
  rintro ⟨H, ⟨e⟩⟩
  let g : H := e.symm (Multiplicative.ofAdd 1)
  obtain ⟨n, hn_pos, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp (hG (g : G))
  have hgH : g ^ n = 1 := Subtype.ext (by simpa using hgn)
  have he1 : (Multiplicative.ofAdd (1 : ℤ)) ^ n = 1 := by
    calc
      (Multiplicative.ofAdd (1 : ℤ)) ^ n = (e g) ^ n := by simp [g]
      _ = e (g ^ n) := (map_pow e g n).symm
      _ = 1 := by rw [hgH, map_one]
  have hn0 : (n : ℤ) = 0 := by simpa [toAdd_pow] using congrArg Multiplicative.toAdd he1
  omega

end PowerEqEnhanced

/-! ### Theorem 2: Equality of Enhanced Power Graph and Commuting Graph -/

section EnhancedEqCommuting

private lemma exists_zpow_coords_of_enhancedPowerGraph_eq_totalCommutingGraph {A₁ A₂ : Type*}
    [CommGroup A₁] [CommGroup A₂] {g₁ : A₁} {g₂ : A₂} (hg₁ : g₁ ≠ 1)
    (heq : enhancedPowerGraph (A₁ × A₂) = totalCommutingGraph (A₁ × A₂)) :
    ∃ (z₁ : A₁) (z₂ : A₂) (m n : ℤ),
      z₁ ^ m = g₁ ∧ z₂ ^ m = 1 ∧ z₁ ^ n = 1 ∧ z₂ ^ n = g₂ := by
  let u : A₁ × A₂ := (g₁, 1)
  let v : A₁ × A₂ := (1, g₂)
  have huv : u ≠ v := fun h ↦ hg₁ (congrArg Prod.fst h)
  have hcomm : (totalCommutingGraph (A₁ × A₂)).Adj u v := by
    rw [totalCommutingGraph_eq_top_of_commGroup (A₁ × A₂)]
    exact huv
  have henh : (enhancedPowerGraph (A₁ × A₂)).Adj u v := heq.symm ▸ hcomm
  rw [enhancedPowerGraph_adj] at henh
  obtain ⟨-, ⟨z₁, z₂⟩, hu, hv⟩ := henh
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hu
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hv
  exact ⟨z₁, z₂, m, n,
    (prod_fst_zpow (z₁, z₂) m).symm.trans (congrArg Prod.fst hm),
    (prod_snd_zpow (z₁, z₂) m).symm.trans (congrArg Prod.snd hm),
    (prod_fst_zpow (z₁, z₂) n).symm.trans (congrArg Prod.fst hn),
    (prod_snd_zpow (z₁, z₂) n).symm.trans (congrArg Prod.snd hn)⟩

private lemma enhancedPowerGraph_ne_totalCommutingGraph_int_prod_int :
    enhancedPowerGraph (Multiplicative ℤ × Multiplicative ℤ) ≠
      totalCommutingGraph (Multiplicative ℤ × Multiplicative ℤ) := by
  intro heq
  have hg₁ : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := fun h ↦
    one_ne_zero (Multiplicative.ofAdd.injective h)
  obtain ⟨z₁, z₂, m, n, hm1, -, hn1, hn2⟩ :=
    exists_zpow_coords_of_enhancedPowerGraph_eq_totalCommutingGraph
      (g₂ := Multiplicative.ofAdd (1 : ℤ)) hg₁ heq
  have hm1' : m * z₁.toAdd = 1 := by simpa using congrArg Multiplicative.toAdd hm1
  have hn1' : n * z₁.toAdd = 0 := by simpa using congrArg Multiplicative.toAdd hn1
  have hn2' : n * z₂.toAdd = 1 := by simpa using congrArg Multiplicative.toAdd hn2
  have hz1_ne : z₁.toAdd ≠ 0 := fun h0 ↦ by simp [h0] at hm1'
  have hn0 : n = 0 := (mul_eq_zero.mp hn1').resolve_right hz1_ne
  simp [hn0] at hn2'

private lemma enhancedPowerGraph_ne_totalCommutingGraph_int_prod_zmod {p : ℕ} (hp : p.Prime) :
    enhancedPowerGraph (Multiplicative ℤ × Multiplicative (ZMod p)) ≠
      totalCommutingGraph (Multiplicative ℤ × Multiplicative (ZMod p)) := by
  intro heq
  have : Fact p.Prime := ⟨hp⟩
  have hg₁ : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := fun h ↦
    one_ne_zero (Multiplicative.ofAdd.injective h)
  obtain ⟨z₁, z₂, m, n, hm1, -, hn1, hn2⟩ :=
    exists_zpow_coords_of_enhancedPowerGraph_eq_totalCommutingGraph
      (g₂ := Multiplicative.ofAdd (1 : ZMod p)) hg₁ heq
  have hm1' : m * z₁.toAdd = 1 := by simpa using congrArg Multiplicative.toAdd hm1
  have hn1' : n * z₁.toAdd = 0 := by simpa using congrArg Multiplicative.toAdd hn1
  have hz1_ne : z₁.toAdd ≠ 0 := fun h0 ↦ by simp [h0] at hm1'
  have hn0 : n = 0 := (mul_eq_zero.mp hn1').resolve_right hz1_ne
  rw [hn0, zpow_zero] at hn2
  exact one_ne_zero (Multiplicative.ofAdd.injective hn2.symm)

private lemma enhancedPowerGraph_ne_totalCommutingGraph_zmod_prod_self {p : ℕ} (hp : p.Prime) :
    enhancedPowerGraph (Multiplicative (ZMod p) × Multiplicative (ZMod p)) ≠
      totalCommutingGraph (Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  intro heq
  have : Fact p.Prime := ⟨hp⟩
  have hg₁ : Multiplicative.ofAdd (1 : ZMod p) ≠ 1 := fun h ↦
    one_ne_zero (Multiplicative.ofAdd.injective h)
  obtain ⟨z₁, z₂, m, n, hm1, -, hn1, hn2⟩ :=
    exists_zpow_coords_of_enhancedPowerGraph_eq_totalCommutingGraph
      (g₂ := Multiplicative.ofAdd (1 : ZMod p)) hg₁ heq
  have hm1' : (m : ZMod p) * z₁.toAdd = 1 := by
    simpa [zsmul_eq_mul] using congrArg Multiplicative.toAdd hm1
  have hn1' : (n : ZMod p) * z₁.toAdd = 0 := by
    simpa [zsmul_eq_mul] using congrArg Multiplicative.toAdd hn1
  have hn2' : (n : ZMod p) * z₂.toAdd = 1 := by
    simpa [zsmul_eq_mul] using congrArg Multiplicative.toAdd hn2
  have hn0 : (n : ZMod p) = 0 := by
    calc
      (n : ZMod p) = (n : ZMod p) * ((m : ZMod p) * z₁.toAdd) := by rw [hm1', mul_one]
      _ = (m : ZMod p) * ((n : ZMod p) * z₁.toAdd) := mul_left_comm _ _ _
      _ = 0 := by rw [hn1', mul_zero]
  rw [hn0, zero_mul] at hn2'
  exact zero_ne_one hn2'

private lemma orderOf_primePowGen (q m : ℕ) [Fact q.Prime] (hm : m ≠ 0) :
    orderOf (Multiplicative.ofAdd ((q ^ (m - 1) : ℕ) : ZMod (q ^ m))) = q := by
  have hq : q.Prime := Fact.out
  have : NeZero (q ^ m) := ⟨pow_ne_zero m hq.ne_zero⟩
  refine orderOf_eq_prime ?_ fun h1 ↦ ?_
  · apply Multiplicative.toAdd.injective
    have hmul : q * q ^ (m - 1) = q ^ m := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
    change q • ((q ^ (m - 1) : ℕ) : ZMod (q ^ m)) = 0
    rw [nsmul_eq_mul, ← Nat.cast_mul, hmul, ZMod.natCast_self]
  · have hdvd : q ^ m ∣ q ^ (m - 1) :=
      (ZMod.natCast_eq_zero_iff _ _).mp (Multiplicative.ofAdd.injective h1)
    exact Nat.not_dvd_of_pos_of_lt (pow_pos hq.pos (m - 1))
      (Nat.pow_lt_pow_right hq.one_lt (Nat.sub_lt (Nat.pos_of_ne_zero hm) Nat.one_pos)) hdvd

private def primeIntoPrimePowMulHom (q m : ℕ) [Fact q.Prime] (hm : m ≠ 0) :
    Multiplicative (ZMod q) →* Multiplicative (ZMod (q ^ m)) :=
  zmodMulHom _ q (orderOf_primePowGen q m hm ▸ pow_orderOf_eq_one _)

private lemma primeIntoPrimePowMulHom_injective (q m : ℕ) [Fact q.Prime] (hm : m ≠ 0) :
    Function.Injective (primeIntoPrimePowMulHom q m hm) :=
  zmodMulHom_injective (orderOf_primePowGen q m hm)

private def primeIntoPrimePowMulHomOfEq {q r : ℕ} (hqr : q = r) (m : ℕ) [Fact q.Prime]
    (hm : m ≠ 0) : Multiplicative (ZMod q) →* Multiplicative (ZMod (r ^ m)) := by
  subst hqr
  exact primeIntoPrimePowMulHom q m hm

private lemma primeIntoPrimePowMulHomOfEq_injective {q r : ℕ} (hqr : q = r) (m : ℕ)
    [Fact q.Prime] (hm : m ≠ 0) :
    Function.Injective (primeIntoPrimePowMulHomOfEq hqr m hm) := by
  subst hqr
  exact primeIntoPrimePowMulHom_injective q m hm

private def piMulSingleHom {ι : Type*} [DecidableEq ι] (M : ι → Type*) [∀ i, CommGroup (M i)]
    (i : ι) : M i →* ((k : ι) → M k) where
  toFun x := Pi.mulSingle i x
  map_one' := Pi.mulSingle_one i
  map_mul' x y := by
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]

private lemma piMulSingleHom_injective {ι : Type*} [DecidableEq ι] (M : ι → Type*)
    [∀ i, CommGroup (M i)] (i : ι) :
    Function.Injective (piMulSingleHom M i) := fun _ _ h ↦ by
  simpa [piMulSingleHom] using congrFun h i

private def prodCommMulHom {A B C : Type*} [Monoid A] [Monoid B] [CommMonoid C]
    (f : A →* C) (g : B →* C) : A × B →* C where
  toFun uv := f uv.1 * g uv.2
  map_one' := by simp
  map_mul' _ _ := by simp [mul_assoc, mul_left_comm]

private lemma prodCommMulHom_mulSingle_injective {ι A B : Type*} [DecidableEq ι]
    (M : ι → Type*) [∀ i, CommGroup (M i)] [Group A] [Group B]
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) {f : A →* M i₁} {g : B →* M i₂}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective
      (prodCommMulHom ((piMulSingleHom M i₁).comp f) ((piMulSingleHom M i₂).comp g)) := by
  intro u v huv
  have h1 := congrFun huv i₁
  simp only [prodCommMulHom, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.coe_comp,
    Function.comp_apply, piMulSingleHom, Pi.mul_apply, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne hne, mul_one] at h1
  have h2 := congrFun huv i₂
  simp only [prodCommMulHom, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.coe_comp,
    Function.comp_apply, piMulSingleHom, Pi.mul_apply, Pi.mulSingle_eq_of_ne hne.symm,
    Pi.mulSingle_eq_same, one_mul] at h2
  exact Prod.ext (hf h1) (hg h2)

private lemma finset_prod_dvd_of_coprime {ι : Type*} (t : Finset ι) (s : ι → ℕ) (z : ℕ)
    (hc : (t : Set ι).Pairwise fun i j ↦ Nat.Coprime (s i) (s j))
    (hd : ∀ i ∈ t, s i ∣ z) : (∏ i ∈ t, s i) ∣ z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a r har ih =>
    rw [Finset.prod_insert har]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hd a (Finset.mem_insert_self a r)) ?_
    · refine Nat.Coprime.prod_right fun i hi ↦ ?_
      exact hc (by simp) (by simp [hi]) (ne_of_mem_of_not_mem hi har).symm
    · exact ih (hc.mono (by simp)) fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)

private lemma isCyclic_pi_zmod_of_injective_primes {ι : Type*} [Finite ι] {p e : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) :
    IsCyclic ((i : ι) → Multiplicative (ZMod (p i ^ e i))) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hne : ∀ i, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  let P := (i : ι) → Multiplicative (ZMod (p i ^ e i))
  let g : P := fun _ ↦ Multiplicative.ofAdd 1
  have hpow : g ^ orderOf g = 1 := pow_orderOf_eq_one g
  have hdvd_each : ∀ i : ι, p i ^ e i ∣ orderOf g := by
    intro i
    have hi : (g i) ^ orderOf g = 1 := congrFun hpow i
    have hcast : ((orderOf g : ℕ) : ZMod (p i ^ e i)) = 0 := by
      simpa [g, toAdd_pow] using congrArg Multiplicative.toAdd hi
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  let univ : Finset ι := Finset.univ
  have hcop : (univ : Set ι).Pairwise fun i k ↦
      Nat.Coprime (p i ^ e i) (p k ^ e k) := by
    intro i _ k _ hik
    exact ((Nat.coprime_primes (hp i) (hp k)).mpr (hp_inj.ne hik)).pow (e i) (e k)
  have hprod_dvd : (∏ i ∈ univ, p i ^ e i) ∣ orderOf g :=
    finset_prod_dvd_of_coprime univ (fun i ↦ p i ^ e i) (orderOf g) hcop
      (fun i _ ↦ hdvd_each i)
  have hcard : Nat.card P = ∏ i ∈ univ, p i ^ e i := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hle : Nat.card P ≤ orderOf g := by
    rw [hcard]
    exact Nat.le_of_dvd (orderOf_pos g) hprod_dvd
  exact isCyclic_of_card_le_orderOf g hle

private def filterNeZeroPiMulEquiv (ι : Type*) (p e : ι → ℕ) :
    ((i : ι) → Multiplicative (ZMod (p i ^ e i))) ≃*
      ((i : {i : ι // e i ≠ 0}) → Multiplicative (ZMod (p i.1 ^ e i.1))) where
  toFun f i := f i.1
  invFun f i := if hi : e i ≠ 0 then f ⟨i, hi⟩ else 1
  left_inv f := by
    ext i
    by_cases hi : e i ≠ 0
    · simp [hi]
    · push Not at hi
      simp only [hi, ne_eq, not_true_eq_false, ↓reduceDIte]
      have hsub : Subsingleton (ZMod (p i ^ e i)) := by
        rw [hi, pow_zero]
        exact ZMod.subsingleton_iff.mpr rfl
      exact Multiplicative.toAdd.injective (hsub.elim _ _)
  right_inv f := by
    ext ⟨i, hi⟩
    simp [hi]
  map_mul' _ _ := rfl

/-- For any group `G`, `enhancedPowerGraph G = totalCommutingGraph G` if and only if `G` contains no
subgroup isomorphic to `Multiplicative ℤ × Multiplicative ℤ`,
`Multiplicative ℤ × Multiplicative (ZMod p)`, or
`Multiplicative (ZMod p) × Multiplicative (ZMod p)` for any prime `p`. -/
theorem enhancedPowerGraph_eq_totalCommutingGraph_iff (G : Type*) [Group G] :
    enhancedPowerGraph G = totalCommutingGraph G ↔
      (¬ ∃ H : Subgroup G, Nonempty (H ≃* Multiplicative ℤ × Multiplicative ℤ)) ∧
      (¬ ∃ (p : ℕ) (H : Subgroup G), p.Prime ∧
        Nonempty (H ≃* Multiplicative ℤ × Multiplicative (ZMod p))) ∧
      ¬ ∃ (p : ℕ) (H : Subgroup G), p.Prime ∧
        Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  refine ⟨fun heq ↦ ⟨?_, ?_, ?_⟩, fun ⟨hnoZZ, hnoZp, hnoPP⟩ ↦ ?_⟩
  · rintro ⟨H, ⟨e⟩⟩
    exact enhancedPowerGraph_ne_totalCommutingGraph_int_prod_int
      (enhancedPowerGraph_eq_totalCommutingGraph_of_mulEquiv e
        (enhancedPowerGraph_subgroup_eq_totalCommutingGraph_of_eq heq H))
  · rintro ⟨p, H, hp, ⟨e⟩⟩
    exact enhancedPowerGraph_ne_totalCommutingGraph_int_prod_zmod hp
      (enhancedPowerGraph_eq_totalCommutingGraph_of_mulEquiv e
        (enhancedPowerGraph_subgroup_eq_totalCommutingGraph_of_eq heq H))
  · rintro ⟨p, H, hp, ⟨e⟩⟩
    exact enhancedPowerGraph_ne_totalCommutingGraph_zmod_prod_self hp
      (enhancedPowerGraph_eq_totalCommutingGraph_of_mulEquiv e
        (enhancedPowerGraph_subgroup_eq_totalCommutingGraph_of_eq heq H))
  · refine le_antisymm (enhancedPowerGraph_le_totalCommutingGraph G) fun x y hadj ↦ ?_
    by_contra hnotadj
    rw [totalCommutingGraph_adj] at hadj
    obtain ⟨hxy, hcomm⟩ := hadj
    have hnotcyc : ¬ IsCyclic (Subgroup.closure ({x, y} : Set G)) := fun hcyc ↦
      hnotadj (enhancedPowerGraph_adj_iff_isCyclic_closure.mpr ⟨hxy, hcyc⟩)
    let K : Subgroup G := Subgroup.closure ({x, y} : Set G)
    have hpair : ({x, y} : Set G).Pairwise Commute := by
      intro a ha b hb hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hcomm
      · exact hcomm.symm
      · exact (hab rfl).elim
    have : IsMulCommutative K := Subgroup.isMulCommutative_closure hpair
    let _ : CommGroup K := Group.commGroupOfCenterEqTop Subgroup.center_eq_top
    have : Group.FG K :=
      (Group.fg_iff_subgroup_fg K).mpr ((Subgroup.fg_iff K).mpr ⟨{x, y}, rfl, Set.toFinite _⟩)
    classical
    obtain ⟨ι, j, _, _, p, hp, e, ⟨φ₀⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod K
    let ι' := {i : ι // e i ≠ 0}
    let p' : ι' → ℕ := fun i ↦ p i.1
    let e' : ι' → ℕ := fun i ↦ e i.1
    have hp' : ∀ i : ι', (p' i).Prime := fun i ↦ hp i.1
    have he' : ∀ i : ι', e' i ≠ 0 := fun i ↦ i.2
    let ψ : K ≃* (j → Multiplicative ℤ) × ((i : ι') → Multiplicative (ZMod (p' i ^ e' i))) :=
      φ₀.trans ((MulEquiv.refl (j → Multiplicative ℤ)).prodCongr (filterNeZeroPiMulEquiv ι p e))
    rcases lt_trichotomy (Fintype.card j) 1 with hj0 | hj1 | hj2
    · have hj_zero : Fintype.card j = 0 := by omega
      have : IsEmpty j := Fintype.card_eq_zero_iff.mp hj_zero
      by_cases hp_inj : Function.Injective p'
      · have hcycP : IsCyclic ((i : ι') → Multiplicative (ZMod (p' i ^ e' i))) :=
          isCyclic_pi_zmod_of_injective_primes hp' hp_inj
        let proj : ((i : ι') → Multiplicative (ZMod (p' i ^ e' i))) ≃*
            (j → Multiplicative ℤ) × ((i : ι') → Multiplicative (ZMod (p' i ^ e' i))) :=
          { toFun := fun f ↦ (fun k ↦ isEmptyElim k, f)
            invFun := Prod.snd
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun k ↦ isEmptyElim k) rfl
            map_mul' := fun _ _ ↦ Prod.ext (funext fun k ↦ isEmptyElim k) rfl }
        let eK : ((i : ι') → Multiplicative (ZMod (p' i ^ e' i))) ≃* K := proj.trans ψ.symm
        exact hnotcyc (isCyclic_of_surjective eK.toMonoidHom eK.surjective)
      · unfold Function.Injective at hp_inj
        push Not at hp_inj
        obtain ⟨i₁, i₂, hp_eq, hi_ne⟩ := hp_inj
        let q := p' i₁
        have hq : q.Prime := hp' i₁
        have : Fact q.Prime := ⟨hq⟩
        let emb₁ := primeIntoPrimePowMulHom q (e' i₁) (he' i₁)
        have hemb₁_inj := primeIntoPrimePowMulHom_injective q (e' i₁) (he' i₁)
        let emb₂ := primeIntoPrimePowMulHomOfEq hp_eq (e' i₂) (he' i₂)
        have hemb₂_inj := primeIntoPrimePowMulHomOfEq_injective hp_eq (e' i₂) (he' i₂)
        let M : ι' → Type _ := fun i ↦ Multiplicative (ZMod (p' i ^ e' i))
        let embSnd : Multiplicative (ZMod q) × Multiplicative (ZMod q) →* ((i : ι') → M i) :=
          prodCommMulHom ((piMulSingleHom M i₁).comp emb₁) ((piMulSingleHom M i₂).comp emb₂)
        let emb := (MonoidHom.inr (j → Multiplicative ℤ) ((i : ι') → M i)).comp embSnd
        have hemb_inj : Function.Injective emb := fun _ _ huv ↦
          prodCommMulHom_mulSingle_injective M hi_ne hemb₁_inj hemb₂_inj (congrArg Prod.snd huv)
        let fG := K.subtype.comp (ψ.symm.toMonoidHom.comp emb)
        have hfG_inj : Function.Injective fG :=
          K.subtype_injective.comp (ψ.symm.injective.comp hemb_inj)
        obtain ⟨H, hH⟩ := exists_subgroup_mulEquiv_of_injective fG hfG_inj
        exact hnoPP ⟨q, H, hq, hH⟩
    · obtain ⟨j₀, hj₀⟩ := Fintype.card_eq_one_iff.mp hj1
      by_cases hι_ne : Nonempty ι'
      · obtain ⟨i₀⟩ := hι_ne
        let q := p' i₀
        have hq : q.Prime := hp' i₀
        have : Fact q.Prime := ⟨hq⟩
        let emb₀ := primeIntoPrimePowMulHom q (e' i₀) (he' i₀)
        have hemb₀_inj := primeIntoPrimePowMulHom_injective q (e' i₀) (he' i₀)
        let M : ι' → Type _ := fun i ↦ Multiplicative (ZMod (p' i ^ e' i))
        let embFst : Multiplicative ℤ →* (j → Multiplicative ℤ) :=
          MonoidHom.pi fun _ ↦ MonoidHom.id (Multiplicative ℤ)
        let embSnd : Multiplicative (ZMod q) →* ((i : ι') → M i) :=
          (piMulSingleHom M i₀).comp emb₀
        let emb := embFst.prodMap embSnd
        have hemb_inj : Function.Injective emb := fun _ _ huv ↦
          Prod.ext (congrFun (congrArg Prod.fst huv) j₀)
            (hemb₀_inj (piMulSingleHom_injective M i₀ (congrArg Prod.snd huv)))
        let fG := K.subtype.comp (ψ.symm.toMonoidHom.comp emb)
        have hfG_inj : Function.Injective fG :=
          K.subtype_injective.comp (ψ.symm.injective.comp hemb_inj)
        obtain ⟨H, hH⟩ := exists_subgroup_mulEquiv_of_injective fG hfG_inj
        exact hnoZp ⟨q, H, hq, hH⟩
      · have : IsEmpty ι' := not_nonempty_iff.mp hι_ne
        have hcycZ : IsCyclic (Multiplicative ℤ) := by
          rw [isCyclic_iff_exists_zpowers_eq_top]
          refine ⟨Multiplicative.ofAdd 1, (Subgroup.eq_top_iff' _).mpr fun m ↦ ?_⟩
          rw [Subgroup.mem_zpowers_iff]
          exact ⟨m.toAdd, Multiplicative.toAdd.injective (by simp)⟩
        let eZ : Multiplicative ℤ ≃*
            (j → Multiplicative ℤ) × ((i : ι') → Multiplicative (ZMod (p' i ^ e' i))) :=
          { toFun := fun m ↦ (fun _ ↦ m, fun i ↦ isEmptyElim i)
            invFun := fun fg ↦ fg.1 j₀
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨f, _⟩ ↦ Prod.ext
              (funext fun k ↦ by rw [hj₀ k]) (funext fun i ↦ isEmptyElim i)
            map_mul' := fun _ _ ↦ Prod.ext rfl (funext fun i ↦ isEmptyElim i) }
        let eK : Multiplicative ℤ ≃* K := eZ.trans ψ.symm
        exact hnotcyc (isCyclic_of_surjective eK.toMonoidHom eK.surjective)
    · have : Nontrivial j := Fintype.one_lt_card_iff_nontrivial.mp hj2
      obtain ⟨j₁, j₂, hj_ne⟩ := exists_pair_ne j
      let MZ : j → Type _ := fun _ ↦ Multiplicative ℤ
      let M : ι' → Type _ := fun i ↦ Multiplicative (ZMod (p' i ^ e' i))
      let embFst : Multiplicative ℤ × Multiplicative ℤ →* (j → Multiplicative ℤ) :=
        prodCommMulHom ((piMulSingleHom MZ j₁).comp (MonoidHom.id _))
          ((piMulSingleHom MZ j₂).comp (MonoidHom.id _))
      let emb := (MonoidHom.inl (j → Multiplicative ℤ) ((i : ι') → M i)).comp embFst
      have hemb_inj : Function.Injective emb := fun _ _ huv ↦
        prodCommMulHom_mulSingle_injective MZ hj_ne Function.injective_id Function.injective_id
          (congrArg Prod.fst huv)
      let fG := K.subtype.comp (ψ.symm.toMonoidHom.comp emb)
      have hfG_inj : Function.Injective fG :=
        K.subtype_injective.comp (ψ.symm.injective.comp hemb_inj)
      exact hnoZZ (exists_subgroup_mulEquiv_of_injective fG hfG_inj)

end EnhancedEqCommuting

/-! ### Theorem 3: Equality of Power Graph and Commuting Graph -/

section PowerEqCommuting

/-- For any group `G`, `powerGraph G = totalCommutingGraph G` if and only if `G` contains no
subgroup isomorphic to `Multiplicative ℤ`, `Multiplicative ℤ × Multiplicative ℤ`,
`Multiplicative ℤ × Multiplicative (ZMod p)` for a prime `p`, or
`Multiplicative (ZMod p) × Multiplicative (ZMod q)` for any primes `p` and `q` (not necessarily
distinct). -/
theorem powerGraph_eq_totalCommutingGraph_iff (G : Type*) [Group G] :
    powerGraph G = totalCommutingGraph G ↔
      (¬ ∃ H : Subgroup G, Nonempty (H ≃* Multiplicative ℤ)) ∧
      (¬ ∃ H : Subgroup G, Nonempty (H ≃* Multiplicative ℤ × Multiplicative ℤ)) ∧
      (¬ ∃ (p : ℕ) (H : Subgroup G), p.Prime ∧
        Nonempty (H ≃* Multiplicative ℤ × Multiplicative (ZMod p))) ∧
      ¬ ∃ (p q : ℕ) (H : Subgroup G), p.Prime ∧ q.Prime ∧
        Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod q)) := by
  have hsplit : powerGraph G = totalCommutingGraph G ↔
      powerGraph G = enhancedPowerGraph G ∧ enhancedPowerGraph G = totalCommutingGraph G := by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ h1.trans h2⟩
    · exact le_antisymm (powerGraph_le_enhancedPowerGraph G)
        (h ▸ enhancedPowerGraph_le_totalCommutingGraph G)
    · exact le_antisymm (enhancedPowerGraph_le_totalCommutingGraph G)
        (h.symm ▸ powerGraph_le_enhancedPowerGraph G)
  rw [hsplit, powerGraph_eq_enhancedPowerGraph_iff G,
    enhancedPowerGraph_eq_totalCommutingGraph_iff G]
  refine ⟨fun ⟨⟨hZ, hPQne⟩, hZZ, hZp, hPP⟩ ↦ ⟨hZ, hZZ, hZp, ?_⟩,
    fun ⟨hZ, hZZ, hZp, hPQ⟩ ↦ ⟨⟨hZ, ?_⟩, hZZ, hZp, ?_⟩⟩
  · rintro ⟨p, q, H, hp, hq, hH⟩
    by_cases hpq : p = q
    · subst hpq
      exact hPP ⟨p, H, hp, hH⟩
    · exact hPQne ⟨p, q, H, hp, hq, hpq, hH⟩
  · rintro ⟨p, q, H, hp, hq, -, hH⟩
    exact hPQ ⟨p, q, H, hp, hq, hH⟩
  · rintro ⟨p, H, hp, hH⟩
    exact hPQ ⟨p, p, H, hp, hp, hH⟩

end PowerEqCommuting

/-! ### Corollary 3: Ascending-Chain Hereditary Criteria -/

section HereditaryChains

private lemma isCyclic_zmod_prod_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod q)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let A := Multiplicative (ZMod p) × Multiplicative (ZMod q)
  let z : A := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
  have hz_pow : z ^ orderOf z = 1 := pow_orderOf_eq_one z
  have h1 : (Multiplicative.ofAdd (1 : ZMod p)) ^ orderOf z = 1 :=
    ((MonoidHom.fst _ _).map_pow z (orderOf z)).symm.trans (congrArg Prod.fst hz_pow)
  have h2 : (Multiplicative.ofAdd (1 : ZMod q)) ^ orderOf z = 1 :=
    ((MonoidHom.snd _ _).map_pow z (orderOf z)).symm.trans (congrArg Prod.snd hz_pow)
  have hdvd_p : p ∣ orderOf z := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [toAdd_pow] using congrArg Multiplicative.toAdd h1
  have hdvd_q : q ∣ orderOf z := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [toAdd_pow] using congrArg Multiplicative.toAdd h2
  have hdvd_pq : p * q ∣ orderOf z :=
    ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hdvd_p hdvd_q
  have hcard : Nat.card A = p * q := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_congr Multiplicative.toAdd, Fintype.card_congr Multiplicative.toAdd,
      ZMod.card, ZMod.card]
  have hle : Nat.card A ≤ orderOf z := by
    rw [hcard]
    exact Nat.le_of_dvd (orderOf_pos z) hdvd_pq
  exact isCyclic_of_card_le_orderOf z hle

private lemma exists_index_subgroup_mulEquiv_of_isCyclic {G A : Type*} [Group G] [Group A]
    [IsCyclic A] {K : ℕ → Subgroup G} (hunion : ⋃ n : ℕ, (K n : Set G) = Set.univ)
    (H : Subgroup G) (e : H ≃* A) :
    ∃ (i : ℕ) (H' : Subgroup (K i)), Nonempty (H' ≃* A) := by
  have hcycH : IsCyclic H := isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcycH
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ (g : G))
  have hle : H ≤ K i := fun x hx ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ▸ Subgroup.mem_top (⟨x, hx⟩ : H))
    have hkx : (g : G) ^ k = x := by simpa using congrArg Subtype.val hk
    exact hkx ▸ (K i).zpow_mem hi k
  exact ⟨i, H.subgroupOf (K i), ⟨(Subgroup.subgroupOfEquivOfLe hle).trans e⟩⟩

/-- If a countable family of subgroups `K : ℕ → Subgroup G` covers `G`
(`⋃ n : ℕ, (K n : Set G) = Set.univ`), then `powerGraph G = enhancedPowerGraph G` if and only if
`powerGraph (K i) = enhancedPowerGraph (K i)` for every `i : ℕ`. -/
theorem powerGraph_eq_enhancedPowerGraph_iff_forall_iUnion {G : Type*} [Group G]
    {K : ℕ → Subgroup G} (hunion : ⋃ n : ℕ, (K n : Set G) = Set.univ) :
    powerGraph G = enhancedPowerGraph G ↔
      ∀ i : ℕ, powerGraph (K i) = enhancedPowerGraph (K i) := by
  refine ⟨fun h i ↦ powerGraph_subgroup_eq_enhancedPowerGraph_of_eq h (K i), fun hall ↦ ?_⟩
  rw [powerGraph_eq_enhancedPowerGraph_iff G]
  refine ⟨?_, ?_⟩
  · rintro ⟨H, ⟨e⟩⟩
    have : IsCyclic (Multiplicative ℤ) := isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨Multiplicative.ofAdd 1, (Subgroup.eq_top_iff' _).mpr fun m ↦
        Subgroup.mem_zpowers_iff.mpr ⟨m.toAdd, Multiplicative.toAdd.injective (by simp)⟩⟩
    obtain ⟨i, H', hH'⟩ := exists_index_subgroup_mulEquiv_of_isCyclic hunion H e
    exact ((powerGraph_eq_enhancedPowerGraph_iff (K i)).mp (hall i)).1 ⟨H', hH'⟩
  · rintro ⟨p, q, H, hp, hq, hpq, ⟨e⟩⟩
    have : IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod q)) :=
      isCyclic_zmod_prod_of_ne hp hq hpq
    obtain ⟨i, H', hH'⟩ := exists_index_subgroup_mulEquiv_of_isCyclic hunion H e
    exact ((powerGraph_eq_enhancedPowerGraph_iff (K i)).mp (hall i)).2 ⟨p, q, H', hp, hq, hpq, hH'⟩

/-- For an ascending chain of subgroups `K : ℕ → Subgroup G` (`Monotone K`) whose union is `G`
(`⋃ n : ℕ, (K n : Set G) = Set.univ`), `enhancedPowerGraph G = totalCommutingGraph G` if and only if
`enhancedPowerGraph (K i) = totalCommutingGraph (K i)` for every `i : ℕ`. -/
theorem enhancedPowerGraph_eq_totalCommutingGraph_iff_forall_chain {G : Type*} [Group G]
    {K : ℕ → Subgroup G} (hmono : Monotone K) (hunion : ⋃ n : ℕ, (K n : Set G) = Set.univ) :
    enhancedPowerGraph G = totalCommutingGraph G ↔
      ∀ i : ℕ, enhancedPowerGraph (K i) = totalCommutingGraph (K i) := by
  refine ⟨fun h i ↦ enhancedPowerGraph_subgroup_eq_totalCommutingGraph_of_eq h (K i), fun hall ↦ ?_⟩
  refine le_antisymm (enhancedPowerGraph_le_totalCommutingGraph G) fun x y hadj ↦ ?_
  have hx_mem : x ∈ ⋃ n : ℕ, (K n : Set G) := hunion.symm ▸ Set.mem_univ x
  have hy_mem : y ∈ ⋃ n : ℕ, (K n : Set G) := hunion.symm ▸ Set.mem_univ y
  obtain ⟨i₁, hi₁⟩ := Set.mem_iUnion.mp hx_mem
  obtain ⟨i₂, hi₂⟩ := Set.mem_iUnion.mp hy_mem
  let m := max i₁ i₂
  have hxm : x ∈ K m := hmono (le_max_left i₁ i₂) hi₁
  have hym : y ∈ K m := hmono (le_max_right i₁ i₂) hi₂
  let x' : K m := ⟨x, hxm⟩
  let y' : K m := ⟨y, hym⟩
  have hcomm_m : (totalCommutingGraph (K m)).Adj x' y' := by
    have hmap := (totalCommutingGraphSubgroupIso (K m)).map_rel_iff (a := x') (b := y')
    simp only [totalCommutingGraphSubgroupIso_apply, SimpleGraph.induce_adj] at hmap
    exact hmap.mpr hadj
  have henh_m : (enhancedPowerGraph (K m)).Adj x' y' := (hall m).symm ▸ hcomm_m
  have hmap' := (enhancedPowerGraphSubgroupIso (K m)).map_rel_iff (a := x') (b := y')
  simp only [enhancedPowerGraphSubgroupIso_apply, SimpleGraph.induce_adj] at hmap'
  exact hmap'.mp henh_m

private lemma iUnion_coe_eq_univ_of_monotone_of_iSup_eq_top {G : Type*} [Group G]
    {K : ℕ → Subgroup G} (hmono : Monotone K) (hsup : ⨆ n : ℕ, K n = ⊤) :
    ⋃ n : ℕ, (K n : Set G) = Set.univ := by
  ext g
  simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  have hg : g ∈ ⨆ n : ℕ, K n := hsup ▸ Subgroup.mem_top g
  exact (Subgroup.mem_iSup_of_directed hmono.directed_le).mp hg

/-- For an ascending chain of subgroups `K : ℕ → Subgroup G` (`Monotone K`) with supremum `⊤`
(`⨆ n : ℕ, K n = ⊤`), `powerGraph G = enhancedPowerGraph G` if and only if
`powerGraph (K i) = enhancedPowerGraph (K i)` for every `i : ℕ`. -/
theorem powerGraph_eq_enhancedPowerGraph_iff_forall_iSup {G : Type*} [Group G]
    {K : ℕ → Subgroup G} (hmono : Monotone K) (hsup : ⨆ n : ℕ, K n = ⊤) :
    powerGraph G = enhancedPowerGraph G ↔
      ∀ i : ℕ, powerGraph (K i) = enhancedPowerGraph (K i) :=
  powerGraph_eq_enhancedPowerGraph_iff_forall_iUnion
    (iUnion_coe_eq_univ_of_monotone_of_iSup_eq_top hmono hsup)

/-- For an ascending chain of subgroups `K : ℕ → Subgroup G` (`Monotone K`) with supremum `⊤`
(`⨆ n : ℕ, K n = ⊤`), `enhancedPowerGraph G = totalCommutingGraph G` if and only if
`enhancedPowerGraph (K i) = totalCommutingGraph (K i)` for every `i : ℕ`. -/
theorem enhancedPowerGraph_eq_totalCommutingGraph_iff_forall_iSup {G : Type*} [Group G]
    {K : ℕ → Subgroup G} (hmono : Monotone K) (hsup : ⨆ n : ℕ, K n = ⊤) :
    enhancedPowerGraph G = totalCommutingGraph G ↔
      ∀ i : ℕ, enhancedPowerGraph (K i) = totalCommutingGraph (K i) :=
  enhancedPowerGraph_eq_totalCommutingGraph_iff_forall_chain hmono
    (iUnion_coe_eq_univ_of_monotone_of_iSup_eq_top hmono hsup)

/-- Combined hereditary criterion for an ascending chain of subgroups `K : ℕ → Subgroup G` whose
union is `G`: both `powerGraph = enhancedPowerGraph` and `enhancedPowerGraph = totalCommutingGraph`
hold on `G` if and only if they hold on every `K i`. -/
theorem hereditary_chain_iff {G : Type*} [Group G]
    {K : ℕ → Subgroup G} (hmono : Monotone K) (hunion : ⋃ n : ℕ, (K n : Set G) = Set.univ) :
    (powerGraph G = enhancedPowerGraph G ↔
      ∀ i : ℕ, powerGraph (K i) = enhancedPowerGraph (K i)) ∧
    (enhancedPowerGraph G = totalCommutingGraph G ↔
      ∀ i : ℕ, enhancedPowerGraph (K i) = totalCommutingGraph (K i)) :=
  ⟨powerGraph_eq_enhancedPowerGraph_iff_forall_iUnion hunion,
    enhancedPowerGraph_eq_totalCommutingGraph_iff_forall_chain hmono hunion⟩

end HereditaryChains

end Papers.arxiv_2410_10401
