module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shafiq ur Rehman, Raheela Tahir, Farhat
   Noor, "Some Properties of Order-Divisor Graphs of Finite Groups", arXiv:2408.14104v2,
   https://arxiv.org/abs/2408.14104. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2408_14104.Defs

/-!
# Star, Bipartite, Acyclic, Chromatic, and Girth Properties of Order-Divisor Graphs

This module formalizes Section 2 ("Properties of Order-divisor graph $OD(G)$") and Section 3
("The girth of the order-divisor graph $OD(G)$") of arXiv:2408.14104v2 under standard Lean axioms.

## Main declarations

* Immediate consequences (Section 2, lines 216--225):
  `isStar_orderDivisorGraph_iff_eq_starGraph_one`, `radius_orderDivisorGraph`,
  `toNat_radius_orderDivisorGraph`, `orderDivisorGraph_ne_top`, `ediam_orderDivisorGraph`,
  `diam_orderDivisorGraph`, `not_nonempty_orderDivisorGraph_iso_cycleGraph`.
* Propositions 1--2 (lines 227--243): `isStar_orderDivisorGraph_iff_forall_prime_orderOf`,
  `isStar_orderDivisorGraph_iff_elementaryAbelian`, `isStar_orderDivisorGraph_iff_prime_exponent`,
  `isStar_orderDivisorGraph_units_zmod_iff`, `isStar_addOrderDivisorGraph_zmod_iff`,
  `isStar_orderDivisorGraph_multiplicative_zmod_iff`,
  `isStar_orderDivisorGraph_dihedralGroup_iff`,
  `chromaticNumber_addOrderDivisorGraph_zmod_ne_add_one`,
  `chromaticNumber_addOrderDivisorGraph_zmod_two`,
  `chromaticNumber_addOrderDivisorGraph_zmod_prime_pow`.
* Theorem 3 (`\label{2}`, lines 249--266) and Corollaries 4--6 (`\label{a}`,
  lines 268--281): `isStar_orderDivisorGraph_iff_isAcyclic`,
  `isStar_orderDivisorGraph_iff_isBipartite`, `isAcyclic_orderDivisorGraph_iff_isBipartite`,
  `theorem_2_tfae`, `isStar_iff_forall_prime_iff_isAcyclic_iff_isBipartite`,
  `corollary_a_isStar_of_prime_card`, `remark_converse_corollary_a_false`,
  `corollary_b_isPathGraph_iff`, `corollary_b_iso_pathGraph_card_iff`.
* Girth of $OD(G)$ (Section 3, lines 282--385): `theorem_3_girth_eq_three_of_not_isAcyclic`,
  `girth_orderDivisorGraph_eq_zero_or_three`,
  `theorem_1_exists_isComposite_orderOf_iff_girth_eq_three`,
  `corollary_c_cyclic_girth_eq_three_iff`,
  `remark_abelian_girth_eq_three_iff_exists_ne_orderOf`,
  `corollary_d_abelian_girth_eq_three_of_two_prime_divisors`, `remark_zmod_eight_girth_eq_three`,
  `corollary_e_card_mul_primes_girth_eq_three_iff_isCyclic`,
  `corollary_f_dihedralGroup_girth_eq_three_iff`, `theorem_g_prod_girth_eq_three_iff`,
  `corollary_h_cyclic_prod_girth_eq_three_iff`.

## Source correspondence

* Sections 2 and 3: `Main-ODG-2.tex`, lines 208--385.

## Formalization Notes

* Proposition 2(d) (line 241) states that the chromatic number of $OD(\mathbb{Z}_n)$ is $n + 1$,
  copying Corollary 13 of Rehman--Baig--Imran--Khan without the prime-power hypothesis on
  $\mathbb{Z}_{p^n}$. Since $OD(\mathbb{Z}_n)$ has $n$ vertices, its chromatic number is at most
  $n$ (`chromaticNumber_addOrderDivisorGraph_zmod_ne_add_one`,
  `chromaticNumber_addOrderDivisorGraph_zmod_two`). The sharp prime-power theorem
  $\chi(OD(\mathbb{Z}_{p^n})) = n + 1$ is proved in
  `chromaticNumber_addOrderDivisorGraph_zmod_prime_pow`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_14104

open SimpleGraph Finset

/-! ### Section 2: Immediate consequences (a)--(d) -/

section ImmediateConsequences

variable {G : Type*} [Group G]

/-- The order-divisor graph $OD(G)$ is a star graph if and only if it equals the star graph
centered at the identity element $1 \in G$. -/
theorem isStar_orderDivisorGraph_iff_eq_starGraph_one :
    (orderDivisorGraph G).IsStar ↔ orderDivisorGraph G = starGraph (1 : G) where
  mp := fun ⟨r, hr⟩ ↦ eq_starGraph_of_isUniversal_of_cliqueFree_three
    isUniversal_orderDivisorGraph_one (hr ▸ cliqueFree_starGraph_three r)
  mpr h := ⟨1, h⟩

theorem orderDivisorGraph_eq_starGraph_one_iff_forall_not_adj :
    orderDivisorGraph G = starGraph (1 : G) ↔
      ∀ x y : G, x ≠ 1 → y ≠ 1 → ¬ (orderDivisorGraph G).Adj x y where
  mp h x y hx hy hadj := by rw [h, starGraph_adj] at hadj; exact hadj.2.elim hx hy
  mpr h := by
    refine le_antisymm (fun x y hadj ↦ ?_) starGraph_one_le_orderDivisorGraph
    rw [starGraph_adj]; refine ⟨(orderDivisorGraph G).ne_of_adj hadj, ?_⟩
    by_contra! hne; exact h x y hne.1 hne.2 hadj

/-- Immediate consequence (b), radius: for any nontrivial group $G$, the radius of $OD(G)$ is
$1$. -/
theorem radius_orderDivisorGraph [Nontrivial G] : (orderDivisorGraph G).radius = 1 :=
  isUniversal_orderDivisorGraph_one.radius_eq_one

/-- Immediate consequence (b), $\mathbb{N}$-valued radius: for any nontrivial group $G$, the
$\mathbb{N}$-valued radius of $OD(G)$ is $1$. -/
theorem toNat_radius_orderDivisorGraph [Nontrivial G] : (orderDivisorGraph G).radius.toNat = 1 :=
  isUniversal_orderDivisorGraph_one.toNat_radius_eq_one

private lemma exists_ne_and_not_adj_orderDivisorGraph [Fintype G] (hG : 2 < Fintype.card G) :
    ∃ x y : G, x ≠ y ∧ ¬ (orderDivisorGraph G).Adj x y := by
  classical
  by_cases hgt : ∃ x : G, 2 < orderOf x
  · obtain ⟨x, hx⟩ := hgt
    refine ⟨x, x⁻¹, fun hEq ↦ ?_, by simp [orderOf_inv]⟩
    have hpow : x ^ 2 = 1 := by rw [sq, ← mul_inv_cancel x]; exact congrArg (x * ·) hEq
    have hle : orderOf x ≤ 2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hpow)
    omega
  · push Not at hgt
    have hcard : 1 < (Finset.univ.erase (1 : G)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    obtain ⟨x, y, hx, hy, hne⟩ := Finset.one_lt_card_iff.mp hcard
    rw [Finset.mem_erase] at hx hy
    have hox : orderOf x = 2 := by
      have := orderOf_pos x; have := orderOf_eq_one_iff.not.mpr hx.1; have := hgt x; omega
    have hoy : orderOf y = 2 := by
      have := orderOf_pos y; have := orderOf_eq_one_iff.not.mpr hy.1; have := hgt y; omega
    exact ⟨x, y, hne, by simp [hox, hoy]⟩

/-- Immediate consequence (c): for $|G| > 2$, $OD(G)$ is not a complete graph. -/
theorem orderDivisorGraph_ne_top [Fintype G] (hG : 2 < Fintype.card G) :
    orderDivisorGraph G ≠ ⊤ := by
  obtain ⟨x, y, hne, hnadj⟩ := exists_ne_and_not_adj_orderDivisorGraph hG
  exact fun htop ↦ hnadj (htop ▸ (top_adj x y).mpr hne)

private lemma edist_orderDivisorGraph_one_le_one (u : G) :
    (orderDivisorGraph G).edist u 1 ≤ 1 := by
  rcases eq_or_ne u 1 with rfl | hne
  · simp
  · exact le_of_eq (edist_eq_one_iff_adj.mpr (orderDivisorGraph_one_adj_iff.mpr hne))

/-- Immediate consequence (b), extended diameter: for $|G| > 2$, the extended diameter of $OD(G)$
is $2$. -/
theorem ediam_orderDivisorGraph [Fintype G] (hG : 2 < Fintype.card G) :
    (orderDivisorGraph G).ediam = 2 := by
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · calc (orderDivisorGraph G).edist u v
        ≤ (orderDivisorGraph G).edist u 1 + (orderDivisorGraph G).edist 1 v :=
          (orderDivisorGraph G).edist_triangle
      _ ≤ 1 + 1 := by
          rw [SimpleGraph.edist_comm (u := 1) (v := v)]
          exact add_le_add (edist_orderDivisorGraph_one_le_one u)
            (edist_orderDivisorGraph_one_le_one v)
      _ = 2 := rfl
  · obtain ⟨x, y, hne, hnadj⟩ := exists_ne_and_not_adj_orderDivisorGraph hG
    have h0 : (orderDivisorGraph G).edist x y ≠ 0 := edist_eq_zero_iff.not.mpr hne
    have h1 : (orderDivisorGraph G).edist x y ≠ 1 := edist_eq_one_iff_adj.not.mpr hnadj
    have h2 : (2 : ℕ∞) ≤ (orderDivisorGraph G).edist x y := by
      generalize (orderDivisorGraph G).edist x y = d at h0 h1
      rcases d with _ | (_ | _ | n)
      · exact le_top
      · exact (h0 rfl).elim
      · exact (h1 rfl).elim
      · exact (Nat.cast_le (α := ℕ∞)).mpr (Nat.le_add_left 2 n)
    exact h2.trans (orderDivisorGraph G).edist_le_ediam

/-- Immediate consequence (b), diameter: for $|G| > 2$, the diameter of $OD(G)$ is $2$. -/
theorem diam_orderDivisorGraph [Fintype G] (hG : 2 < Fintype.card G) :
    (orderDivisorGraph G).diam = 2 := by rw [SimpleGraph.diam, ediam_orderDivisorGraph hG]; rfl

/-- Immediate consequence (d): $OD(G)$ cannot form a cycle $C_n$ ($n \ge 3$). -/
theorem not_nonempty_orderDivisorGraph_iso_cycleGraph [Finite G] (n : ℕ) (hn : 3 ≤ n) :
    ¬ Nonempty (orderDivisorGraph G ≃g cycleGraph n) := by
  cases nonempty_fintype G
  rintro ⟨e⟩
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have hcard : Fintype.card G = 3 := by simpa using Fintype.card_congr e.toEquiv
    obtain ⟨x, y, hne, hnadj⟩ := exists_ne_and_not_adj_orderDivisorGraph (G := G) (by omega)
    have htop : ∀ u v : Fin 3, u ≠ v → (cycleGraph 3).Adj u v := by decide
    exact hnadj (e.map_rel_iff.mp (htop (e x) (e y) (e.injective.ne hne)))
  · classical
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hcard : Fintype.card G = m + 3 := by simpa using Fintype.card_congr e.toEquiv
    have hdeg1 : (orderDivisorGraph G).degree (1 : G) = m + 2 := by
      rw [degree_orderDivisorGraph_one, hcard]; omega
    have hdeg2 : (cycleGraph (m + 3)).degree (e 1) = 2 := cycleGraph_degree_three_le
    have hEq : (orderDivisorGraph G).degree (1 : G) = (cycleGraph (m + 3)).degree (e 1) := by simp
    omega

end ImmediateConsequences

/-! ### Section 2: Proposition 1, Proposition 2, Theorem 3, and Corollaries 4--6 -/

section StarBipartiteAcyclic

variable {G : Type*} [Group G]

private lemma exists_adj_of_isComposite_orderOf {x : G} (hx : IsComposite (orderOf x)) :
    ∃ y : G, x ≠ 1 ∧ y ≠ 1 ∧ (orderDivisorGraph G).Adj x y := by
  have h1 : 1 < orderOf x := hx.one_lt
  let p := (orderOf x).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ orderOf x := Nat.minFac_dvd (orderOf x)
  let y := x ^ (orderOf x / p)
  have hoy : orderOf y = p := orderOf_pow_orderOf_div (by omega) hdvd
  have hx1 : x ≠ 1 := by rintro rfl; simp at h1
  have hy1 : y ≠ 1 := fun hy ↦ hp.ne_one (by rw [← hoy, hy, orderOf_one])
  have hne : orderOf x ≠ orderOf y := by rw [hoy]; exact fun hEq ↦ hx.not_prime (hEq ▸ hp)
  exact ⟨y, hx1, hy1, orderDivisorGraph_adj.mpr ⟨hne, Or.inr (hoy ▸ hdvd)⟩⟩

/-- Proposition 1(a) (citing Rehman et al., Theorem 3): for a finite group $G$, $OD(G)$ is a star
graph if and only if every non-identity element of $G$ has prime order. -/
theorem isStar_orderDivisorGraph_iff_forall_prime_orderOf [Finite G] :
    (orderDivisorGraph G).IsStar ↔ ∀ x : G, x ≠ 1 → (orderOf x).Prime := by
  rw [isStar_orderDivisorGraph_iff_eq_starGraph_one,
    orderDivisorGraph_eq_starGraph_one_iff_forall_not_adj]
  refine ⟨fun h x hx ↦ ?_, fun h x y hx hy hadj ↦ ?_⟩
  · by_contra hnp
    have := orderOf_pos x; have := orderOf_eq_one_iff.not.mpr hx
    obtain ⟨y, hx1, hy1, hadj⟩ :=
      exists_adj_of_isComposite_orderOf (isComposite_iff.mpr ⟨by omega, hnp⟩)
    exact h x y hx1 hy1 hadj
  · rw [orderDivisorGraph_adj] at hadj; rcases hadj with ⟨hne, hxy | hyx⟩
    · exact hne ((Nat.dvd_prime_two_le (h y hy) (h x hx).two_le).mp hxy)
    · exact hne ((Nat.dvd_prime_two_le (h x hx) (h y hy).two_le).mp hyx).symm

/-- Proposition 1(b) (citing Rehman et al., Corollary 4): for a nontrivial finite abelian group
$G$, $OD(G)$ is a star graph if and only if $G$ is elementary abelian (there is a prime $p$ such
that every non-identity element has order $p$). -/
theorem isStar_orderDivisorGraph_iff_elementaryAbelian {G : Type*} [CommGroup G] [Finite G]
    [Nontrivial G] :
    (orderDivisorGraph G).IsStar ↔ ∃ p : ℕ, p.Prime ∧ ∀ x : G, x ≠ 1 → orderOf x = p := by
  rw [isStar_orderDivisorGraph_iff_forall_prime_orderOf]
  refine ⟨fun h ↦ ?_, fun ⟨p, hp, h⟩ x hx ↦ (h x hx) ▸ hp⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (1 : G)
  refine ⟨orderOf x₀, h x₀ hx₀, fun x hx ↦ ?_⟩
  by_contra hne
  have hpx₀ : (orderOf x₀).Prime := h x₀ hx₀; have hpx : (orderOf x).Prime := h x hx
  have hcop : (orderOf x).Coprime (orderOf x₀) :=
    (hpx.coprime_iff_not_dvd).mpr fun hdvd ↦ hne ((Nat.dvd_prime_two_le hpx₀ hpx.two_le).mp hdvd)
  have hmul : orderOf (x * x₀) = orderOf x * orderOf x₀ :=
    (Commute.all x x₀).orderOf_mul_eq_mul_orderOf_of_coprime hcop
  have hcomp : IsComposite (orderOf (x * x₀)) := hmul ▸ isComposite_mul hpx.one_lt hpx₀.one_lt
  exact hcomp.not_prime (h (x * x₀) fun h1 ↦ hcomp.ne_one (by simp [h1]))

/-- Proposition 1(b), exponent form: for a nontrivial finite abelian group $G$, $OD(G)$ is a star
graph if and only if the group exponent $\exp(G)$ is prime. -/
theorem isStar_orderDivisorGraph_iff_prime_exponent {G : Type*} [CommGroup G] [Finite G]
    [Nontrivial G] : (orderDivisorGraph G).IsStar ↔ (Monoid.exponent G).Prime := by
  rw [isStar_orderDivisorGraph_iff_elementaryAbelian]
  refine ⟨fun ⟨p, hp, hall⟩ ↦ ?_, fun hexp ↦ ⟨Monoid.exponent G, hexp, fun x hx ↦ ?_⟩⟩
  · obtain ⟨x₀, hx₀⟩ := exists_ne (1 : G)
    have hdvd1 : p ∣ Monoid.exponent G := hall x₀ hx₀ ▸ Monoid.order_dvd_exponent x₀
    have hdvd2 : Monoid.exponent G ∣ p := by
      rw [Monoid.exponent_dvd]; intro g
      rcases eq_or_ne g 1 with rfl | hg
      · simp
      · rw [hall g hg]
    exact (Nat.dvd_antisymm hdvd2 hdvd1) ▸ hp
  · exact (hexp.eq_one_or_self_of_dvd (orderOf x) (Monoid.order_dvd_exponent x)).resolve_left
      (orderOf_eq_one_iff.not.mpr hx)

private lemma dvd_three_of_pow_two_mul_odd {e m : ℕ} (hm : m % 2 = 1)
    (h : ∀ a : ℕ, 0 < a → a.Coprime (2 ^ e * m) → 2 ^ e * m ∣ a ^ 2 - 1) : m ∣ 3 := by
  have hcop2 : (m + 2).Coprime 2 := Nat.coprime_two_right.mpr ⟨m / 2 + 1, by omega⟩
  have hcop_m : (m + 2).Coprime m := by
    rw [Nat.coprime_self_add_left]; exact Nat.coprime_two_left.mpr ⟨m / 2, by omega⟩
  have hcop : (m + 2).Coprime (2 ^ e * m) := (hcop2.pow_right e).mul_right hcop_m
  have hdvd : m ∣ (m + 2) ^ 2 - 1 := (dvd_mul_left m (2 ^ e)).trans (h (m + 2) (by omega) hcop)
  have hEq : (m + 2) ^ 2 - 1 = m * (m + 4) + 3 := by
    have : (m + 2) ^ 2 = m * (m + 4) + 4 := by ring
    omega
  rw [hEq] at hdvd; exact (Nat.dvd_add_right ⟨m + 4, rfl⟩).mp hdvd

private lemma dvd_24_of_forall_coprime_dvd_sq_sub_one {n : ℕ} (hn : 0 < n)
    (h : ∀ a : ℕ, 0 < a → a.Coprime n → n ∣ a ^ 2 - 1) : n ∣ 24 := by
  by_cases h16 : 16 ∣ n
  · obtain ⟨r, hr⟩ := h16
    have hcop2 : (4 * r + 1).Coprime 2 := Nat.coprime_two_right.mpr ⟨2 * r, by omega⟩
    have hcop16 : (4 * r + 1).Coprime 16 := by simpa using hcop2.pow_right 4
    have hcop_r : (4 * r + 1).Coprime r := by
      have := (Nat.coprime_add_mul_right_left 1 r 4).mpr (Nat.coprime_one_left r)
      rwa [add_comm] at this
    have hdvd : 16 * r ∣ (4 * r + 1) ^ 2 - 1 :=
      hr ▸ h (4 * r + 1) (by omega) (hr ▸ hcop16.mul_right hcop_r)
    have hEq : (4 * r + 1) ^ 2 - 1 = 8 * r * (2 * r + 1) := by
      have : (4 * r + 1) ^ 2 = 8 * r * (2 * r + 1) + 1 := by ring
      omega
    rw [hEq] at hdvd; obtain ⟨k, hk⟩ := hdvd
    have : 2 * r + 1 = 2 * k :=
      Nat.eq_of_mul_eq_mul_left (show 0 < 8 * r by omega) (by linarith)
    omega
  · have hcases :
        (n % 2 = 1 ∧ n = 2 ^ 0 * n) ∨ ((n / 2) % 2 = 1 ∧ n = 2 ^ 1 * (n / 2)) ∨
        ((n / 4) % 2 = 1 ∧ n = 2 ^ 2 * (n / 4)) ∨ ((n / 8) % 2 = 1 ∧ n = 2 ^ 3 * (n / 8)) := by
      omega
    rcases hcases with ⟨hm, hEq⟩ | ⟨hm, hEq⟩ | ⟨hm, hEq⟩ | ⟨hm, hEq⟩
    · exact (dvd_three_of_pow_two_mul_odd (e := 0) hm
        fun a ha hc ↦ hEq ▸ h a ha (hEq ▸ hc)).trans (by decide)
    · rw [hEq]
      exact (Nat.mul_dvd_mul_left (2 ^ 1) (dvd_three_of_pow_two_mul_odd (e := 1) hm
        fun a ha hc ↦ hEq ▸ h a ha (hEq ▸ hc))).trans (by decide)
    · rw [hEq]
      exact (Nat.mul_dvd_mul_left (2 ^ 2) (dvd_three_of_pow_two_mul_odd (e := 2) hm
        fun a ha hc ↦ hEq ▸ h a ha (hEq ▸ hc))).trans (by decide)
    · rw [hEq]
      exact Nat.mul_dvd_mul_left (2 ^ 3) (dvd_three_of_pow_two_mul_odd (e := 3) hm
        fun a ha hc ↦ hEq ▸ h a ha (hEq ▸ hc))

/-- Proposition 2(a) (citing Rehman et al., Corollary 6): for $n > 0$, the order-divisor graph of
the group of units $U(n) = (\mathbb{Z}_n)^\times$ is a star graph if and only if $n \mid 24$. -/
theorem isStar_orderDivisorGraph_units_zmod_iff {n : ℕ} (hn : 0 < n) :
    (orderDivisorGraph (ZMod n)ˣ).IsStar ↔ n ∣ 24 := by
  have : NeZero n := ⟨by omega⟩
  rw [isStar_orderDivisorGraph_iff_forall_prime_orderOf]
  refine ⟨fun h ↦ ?_, fun hdvd u hu ↦ ?_⟩
  · by_cases hn2 : n ≤ 2
    · interval_cases n <;> decide
    · refine dvd_24_of_forall_coprime_dvd_sq_sub_one hn fun a ha hcop ↦ ?_
      have : Fact (1 < n) := ⟨by omega⟩
      have hchar : ringChar (ZMod n) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
      have ho_neg : orderOf (-1 : (ZMod n)ˣ) = 2 := by
        rw [Units.orderOf_neg_one, ite_eq_right_iff.mpr fun hEq ↦ (hchar hEq).elim]
      have hneg_ne : (-1 : (ZMod n)ˣ) ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at ho_neg; omega
      have : Nontrivial (ZMod n)ˣ := ⟨⟨-1, 1, hneg_ne⟩⟩
      obtain ⟨p, -, hall⟩ :=
        isStar_orderDivisorGraph_iff_elementaryAbelian.mp
          (isStar_orderDivisorGraph_iff_forall_prime_orderOf.mpr h)
      have hp2 : p = 2 := by rw [← hall (-1) hneg_ne, ho_neg]
      let u : (ZMod n)ˣ := ZMod.unitOfCoprime a hcop
      have hu2 : u ^ 2 = 1 := by
        rcases eq_or_ne u 1 with hu1 | hu1
        · rw [hu1, one_pow]
        · rw [← (hall u hu1).trans hp2, pow_orderOf_eq_one]
      have hcoe : ((a : ZMod n) ^ 2 : ZMod n) = 1 := by
        simpa [u, ZMod.coe_unitOfCoprime] using congrArg (Units.val : (ZMod n)ˣ → ZMod n) hu2
      have hcast : ((a ^ 2 - 1 : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_sub (by nlinarith : 1 ≤ a ^ 2), Nat.cast_pow, hcoe, Nat.cast_one, sub_self]
      exact (ZMod.natCast_eq_zero_iff (a ^ 2 - 1) n).mp hcast
  · have hsq : ∀ m ∈ Finset.Icc 1 24, m ∣ 24 →
        ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
          (a * b) % m = 1 % m → (a * a) % m = 1 % m := by decide
    have hmem : n ∈ Finset.Icc 1 24 := Finset.mem_Icc.mpr ⟨hn, Nat.le_of_dvd (by decide) hdvd⟩
    have ha : (u : ZMod n).val ∈ Finset.range n := Finset.mem_range.mpr (ZMod.val_lt _)
    have hb : (↑u⁻¹ : ZMod n).val ∈ Finset.range n := Finset.mem_range.mpr (ZMod.val_lt _)
    have hab : ((u : ZMod n).val * (↑u⁻¹ : ZMod n).val) % n = 1 % n := by
      have h1 : ((u : ZMod n) * (↑u⁻¹ : ZMod n)).val = ((1 : ℕ) : ZMod n).val := by simp
      rwa [ZMod.val_mul, ZMod.val_natCast] at h1
    have hu2 : u ^ 2 = 1 := by
      ext; apply ZMod.val_injective
      rw [sq, Units.val_mul, ZMod.val_mul, Units.val_one, ← Nat.cast_one, ZMod.val_natCast]
      exact hsq n hmem hdvd _ ha _ hb hab
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [orderOf_eq_prime hu2 hu]; exact Nat.prime_two

/-- Proposition 2(b), multiplicative form: for $n > 1$, $OD(\mathrm{Multiplicative}(\mathbb{Z}_n))$
is a star graph if and only if $n$ is prime. -/
theorem isStar_orderDivisorGraph_multiplicative_zmod_iff {n : ℕ} (hn : 1 < n) :
    (orderDivisorGraph (Multiplicative (ZMod n))).IsStar ↔ n.Prime := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  rw [isStar_orderDivisorGraph_iff_forall_prime_orderOf]
  refine ⟨fun h ↦ ?_, fun hp x hx ↦ ?_⟩
  · have h1 : (Multiplicative.ofAdd (1 : ZMod n)) ≠ 1 := fun hEq ↦
      one_ne_zero (Multiplicative.ofAdd.injective hEq)
    simpa [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] using
      h (Multiplicative.ofAdd (1 : ZMod n)) h1
  · have hdvd : orderOf x ∣ n := by simpa [ZMod.card] using orderOf_dvd_card (x := x)
    have hEq : orderOf x = n :=
      (hp.eq_one_or_self_of_dvd (orderOf x) hdvd).resolve_left (orderOf_eq_one_iff.not.mpr hx)
    exact hEq.symm ▸ hp

/-- Proposition 2(b) (citing Rehman et al., Corollary 7): for $n > 1$, $OD(\mathbb{Z}_n)$ is a star
graph if and only if $n$ is a prime number. -/
theorem isStar_addOrderDivisorGraph_zmod_iff {n : ℕ} (hn : 1 < n) :
    (addOrderDivisorGraph (ZMod n)).IsStar ↔ n.Prime := by
  rw [← isStar_orderDivisorGraph_multiplicative_zmod_iff hn]
  exact ⟨fun h ↦ h.congr (addOrderDivisorGraphIso (ZMod n)),
    fun h ↦ h.congr (addOrderDivisorGraphIso (ZMod n)).symm⟩

/-- Proposition 2(c) (citing Rehman et al., Theorem 9): for $n \ge 3$, the order-divisor graph
$OD(\mathcal{D}_n)$ of the dihedral group of order $2n$ is a star graph if and only if $n$ is
prime. -/
theorem isStar_orderDivisorGraph_dihedralGroup_iff {n : ℕ} (hn : 3 ≤ n) :
    (orderDivisorGraph (DihedralGroup n)).IsStar ↔ n.Prime := by
  have : NeZero n := ⟨by omega⟩
  rw [isStar_orderDivisorGraph_iff_forall_prime_orderOf]
  refine ⟨fun h ↦ ?_, fun hp x hx ↦ ?_⟩
  · have hr1 : (DihedralGroup.r 1 : DihedralGroup n) ≠ 1 := fun hEq ↦ by
      have : orderOf (DihedralGroup.r 1 : DihedralGroup n) = 1 := by simp [hEq]
      rw [DihedralGroup.orderOf_r_one] at this; omega
    simpa [DihedralGroup.orderOf_r_one] using h (DihedralGroup.r 1) hr1
  · rcases x with i | i
    · have hdvd : orderOf (DihedralGroup.r i) ∣ n := by
        rw [DihedralGroup.orderOf_r]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n i.val)
      have hEq : orderOf (DihedralGroup.r i) = n :=
        (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (orderOf_eq_one_iff.not.mpr hx)
      exact hEq.symm ▸ hp
    · rw [DihedralGroup.orderOf_sr]; exact Nat.prime_two

/-- Disproof of the literal printed statement of Proposition 2(d) (line 241): for every $n \ge 1$,
the chromatic number of $OD(\mathbb{Z}_n)$ is at most $|V(OD(\mathbb{Z}_n))| = n$, so it is never
equal to $n + 1$. -/
theorem chromaticNumber_addOrderDivisorGraph_zmod_ne_add_one {n : ℕ} [NeZero n] :
    (addOrderDivisorGraph (ZMod n)).chromaticNumber ≠ (n : ℕ∞) + 1 := by
  have hle : (addOrderDivisorGraph (ZMod n)).chromaticNumber ≤ (n : ℕ∞) := by
    simpa [ZMod.card] using (addOrderDivisorGraph (ZMod n)).chromaticNumber_le_card
  have hlt : (n : ℕ∞) < (n : ℕ∞) + 1 := by exact_mod_cast Nat.lt_succ_self n
  exact fun hEq ↦ (hlt.trans_le (hEq ▸ hle)).false

/-- Corrected Proposition 2(d) (Rehman--Baig--Imran--Khan, Corollary 13): for any prime $p$ and
any $n \in \mathbb{N}$, the chromatic number of $OD(\mathbb{Z}_{p^n})$ is $n + 1$. -/
theorem chromaticNumber_addOrderDivisorGraph_zmod_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (addOrderDivisorGraph (ZMod (p ^ n))).chromaticNumber = (n : ℕ∞) + 1 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hpow (x : ZMod (p ^ n)) : ∃ k : Fin (n + 1), addOrderOf x = p ^ k.val := by
    have hdvd : addOrderOf x ∣ p ^ n := by simpa [ZMod.card] using addOrderOf_dvd_card (x := x)
    obtain ⟨k, hkn, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact ⟨⟨k, Nat.lt_succ_of_le hkn⟩, hk⟩
  refine le_antisymm ?_ ?_
  · have hcol : (addOrderDivisorGraph (ZMod (p ^ n))).Colorable (n + 1) := by
      refine ⟨Coloring.mk (fun x ↦ (hpow x).choose) fun {x y} hadj hEq ↦ ?_⟩
      rw [addOrderDivisorGraph_adj] at hadj
      exact hadj.1 (by rw [(hpow x).choose_spec, (hpow y).choose_spec, hEq])
    simpa using hcol.chromaticNumber_le
  · let f : Fin (n + 1) → ZMod (p ^ n) := fun i ↦ (p ^ (n - i.val)) • (1 : ZMod (p ^ n))
    have hord (i : Fin (n + 1)) : addOrderOf (f i) = p ^ i.val := by
      have hdvd : p ^ (n - i.val) ∣ addOrderOf (1 : ZMod (p ^ n)) := by
        rw [ZMod.addOrderOf_one]; exact pow_dvd_pow p (Nat.sub_le n i.val)
      rw [addOrderOf_nsmul_of_dvd (pow_ne_zero _ hp.ne_zero) hdvd, ZMod.addOrderOf_one,
        Nat.pow_div (Nat.sub_le n i.val) hp.pos, Nat.sub_sub_self (Fin.is_le i)]
    have hpair : Pairwise fun i j : Fin (n + 1) ↦
        (addOrderDivisorGraph (ZMod (p ^ n))).Adj (f i) (f j) := by
      intro i j hij
      rw [addOrderDivisorGraph_adj, hord i, hord j]
      refine ⟨(Nat.pow_right_injective hp.two_le).ne (Fin.val_ne_of_ne hij), ?_⟩
      rcases le_total i.val j.val with hle | hle
      · exact Or.inl (pow_dvd_pow p hle)
      · exact Or.inr (pow_dvd_pow p hle)
    simpa using (addOrderDivisorGraph (ZMod (p ^ n))).le_chromaticNumber_of_pairwise_adj
      (n := n + 1) (by simp) f hpair

/-- Concrete counterexample to the literal statement of Proposition 2(d) for $n = 2$:
$\chi(OD(\mathbb{Z}_2)) = 2 \neq 2 + 1$. -/
theorem chromaticNumber_addOrderDivisorGraph_zmod_two :
    (addOrderDivisorGraph (ZMod 2)).chromaticNumber = 2 := by
  have h := chromaticNumber_addOrderDivisorGraph_zmod_prime_pow Nat.prime_two 1
  rwa [pow_one] at h

/-- Theorem 3, (a) $\iff$ (c): $OD(G)$ is a star graph if and only if $OD(G)$ is
acyclic (contains no cycles). -/
theorem isStar_orderDivisorGraph_iff_isAcyclic :
    (orderDivisorGraph G).IsStar ↔ (orderDivisorGraph G).IsAcyclic where
  mp := fun ⟨r, hr⟩ ↦ hr ▸ isAcyclic_starGraph r
  mpr h := ⟨1, eq_starGraph_of_isUniversal_of_cliqueFree_three
    isUniversal_orderDivisorGraph_one h.cliqueFree_three⟩

/-- Theorem 3, (a) $\iff$ (d): $OD(G)$ is a star graph if and only if $OD(G)$ is
bipartite. -/
theorem isStar_orderDivisorGraph_iff_isBipartite :
    (orderDivisorGraph G).IsStar ↔ (orderDivisorGraph G).IsBipartite where
  mp := IsStar.isBipartite
  mpr h := ⟨1, eq_starGraph_of_isUniversal_of_cliqueFree_three
    isUniversal_orderDivisorGraph_one (h.cliqueFree (by decide))⟩

/-- Theorem 3, (c) $\iff$ (d): $OD(G)$ is acyclic if and only if $OD(G)$ is
bipartite. -/
theorem isAcyclic_orderDivisorGraph_iff_isBipartite :
    (orderDivisorGraph G).IsAcyclic ↔ (orderDivisorGraph G).IsBipartite := by
  rw [← isStar_orderDivisorGraph_iff_isAcyclic, isStar_orderDivisorGraph_iff_isBipartite]

/-- Theorem 3, full TFAE form: for a finite group $G$, the following are equivalent:
(a) $OD(G)$ is a star graph; (b) all non-identity elements of $G$ have prime order;
(c) $OD(G)$ contains no cycles; (d) $OD(G)$ is bipartite. -/
theorem theorem_2_tfae [Finite G] :
    List.TFAE
      [ (orderDivisorGraph G).IsStar, ∀ x : G, x ≠ 1 → (orderOf x).Prime
      , (orderDivisorGraph G).IsAcyclic, (orderDivisorGraph G).IsBipartite ] := by
  tfae_have 1 ↔ 2 := isStar_orderDivisorGraph_iff_forall_prime_orderOf
  tfae_have 1 ↔ 3 := isStar_orderDivisorGraph_iff_isAcyclic
  tfae_have 1 ↔ 4 := isStar_orderDivisorGraph_iff_isBipartite
  tfae_finish

/-- Theorem 3, conjunction of equivalences. -/
theorem isStar_iff_forall_prime_iff_isAcyclic_iff_isBipartite [Finite G] :
    ((orderDivisorGraph G).IsStar ↔ ∀ x : G, x ≠ 1 → (orderOf x).Prime) ∧
      ((orderDivisorGraph G).IsStar ↔ (orderDivisorGraph G).IsAcyclic) ∧
      ((orderDivisorGraph G).IsStar ↔ (orderDivisorGraph G).IsBipartite) ∧
      ((orderDivisorGraph G).IsAcyclic ↔ (orderDivisorGraph G).IsBipartite) :=
  ⟨isStar_orderDivisorGraph_iff_forall_prime_orderOf, isStar_orderDivisorGraph_iff_isAcyclic,
    isStar_orderDivisorGraph_iff_isBipartite, isAcyclic_orderDivisorGraph_iff_isBipartite⟩

/-- Corollary 4: if $G$ is a finite group of prime order, then $OD(G)$ is a star
graph. -/
theorem corollary_a_isStar_of_prime_card [Fintype G] (hp : (Fintype.card G).Prime) :
    (orderDivisorGraph G).IsStar := by
  rw [isStar_orderDivisorGraph_iff_forall_prime_orderOf]; intro x hx
  have hEq : orderOf x = Fintype.card G :=
    (hp.eq_one_or_self_of_dvd (orderOf x) orderOf_dvd_card).resolve_left
      (orderOf_eq_one_iff.not.mpr hx)
  exact hEq.symm ▸ hp

/-- Remark 5 (lines 271--273): the converse of Corollary 4 is false; $OD(\mathcal{D}_3)$ is a star
graph whereas $|\mathcal{D}_3| = 6$ is not prime. -/
theorem remark_converse_corollary_a_false :
    (orderDivisorGraph (DihedralGroup 3)).IsStar ∧
      Fintype.card (DihedralGroup 3) = 6 ∧ ¬ (Fintype.card (DihedralGroup 3)).Prime :=
  ⟨(isStar_orderDivisorGraph_dihedralGroup_iff (by decide)).mpr Nat.prime_three,
    DihedralGroup.card, by rw [DihedralGroup.card]; decide⟩

private def starGraphCongr {V W : Type*} (e : V ≃ W) (r : V) :
    starGraph r ≃g starGraph (e r) where
  toEquiv := e
  map_rel_iff' := by simp [starGraph_adj, e.injective.ne_iff, e.apply_eq_iff_eq]

private lemma nonempty_orderDivisorGraph_iso_pathGraph_of_card_eq_two [Fintype G]
    (hcard : Fintype.card G = 2) : Nonempty (orderDivisorGraph G ≃g pathGraph 2) := by
  classical
  have hstar : orderDivisorGraph G = starGraph (1 : G) :=
    isStar_orderDivisorGraph_iff_eq_starGraph_one.mp
      (corollary_a_isStar_of_prime_card (hcard ▸ Nat.prime_two))
  let e₀ : G ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let e : G ≃ Fin 2 := e₀.trans (Equiv.swap (e₀ 1) 0)
  have he1 : e 1 = 0 := by simp [e]
  have hpath : starGraph (0 : Fin 2) = pathGraph 2 := by
    ext u v; fin_cases u <;> fin_cases v <;> decide
  rw [hstar, ← hpath, ← he1]; exact ⟨starGraphCongr e 1⟩

private lemma nonempty_orderDivisorGraph_iso_pathGraph_of_card_eq_three [Fintype G]
    (hcard : Fintype.card G = 3) : Nonempty (orderDivisorGraph G ≃g pathGraph 3) := by
  classical
  have hstar : orderDivisorGraph G = starGraph (1 : G) :=
    isStar_orderDivisorGraph_iff_eq_starGraph_one.mp
      (corollary_a_isStar_of_prime_card (hcard ▸ Nat.prime_three))
  let e₀ : G ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  let e : G ≃ Fin 3 := e₀.trans (Equiv.swap (e₀ 1) 1)
  have he1 : e 1 = 1 := by simp [e]
  have hpath : starGraph (1 : Fin 3) = pathGraph 3 := by
    ext u v; fin_cases u <;> fin_cases v <;> decide
  rw [hstar, ← hpath, ← he1]; exact ⟨starGraphCongr e 1⟩

/-- Corollary 6: for a nontrivial finite group $G$, $OD(G)$ is isomorphic to a path
graph $P_n$ if and only if $|G| = 2$ or $|G| = 3$. -/
theorem corollary_b_isPathGraph_iff [Fintype G] [Nontrivial G] :
    (∃ n : ℕ, Nonempty (orderDivisorGraph G ≃g pathGraph n)) ↔
      Fintype.card G = 2 ∨ Fintype.card G = 3 where
  mp := by
    rintro ⟨n, ⟨e⟩⟩
    have hcard : Fintype.card G = n := by simpa using Fintype.card_congr e.toEquiv
    have hgt : 1 < n := hcard ▸ Fintype.one_lt_card
    have hrad := e.toNat_radius_eq
    rw [toNat_radius_pathGraph (by omega), toNat_radius_orderDivisorGraph] at hrad; omega
  mpr := by
    rintro (h2 | h3)
    · exact ⟨2, nonempty_orderDivisorGraph_iso_pathGraph_of_card_eq_two h2⟩
    · exact ⟨3, nonempty_orderDivisorGraph_iso_pathGraph_of_card_eq_three h3⟩

/-- Corollary 6, fixed-size form: for a nontrivial finite group $G$, $OD(G)$ is
isomorphic to $P_{|G|}$ if and only if $|G| = 2$ or $|G| = 3$. -/
theorem corollary_b_iso_pathGraph_card_iff [Fintype G] [Nontrivial G] :
    Nonempty (orderDivisorGraph G ≃g pathGraph (Fintype.card G)) ↔
      Fintype.card G = 2 ∨ Fintype.card G = 3 where
  mp := fun ⟨e⟩ ↦ corollary_b_isPathGraph_iff.mp ⟨Fintype.card G, ⟨e⟩⟩
  mpr := by
    rintro (h2 | h3)
    · rw [h2]; exact nonempty_orderDivisorGraph_iso_pathGraph_of_card_eq_two h2
    · rw [h3]; exact nonempty_orderDivisorGraph_iso_pathGraph_of_card_eq_three h3

end StarBipartiteAcyclic

/-! ### Section 3: The girth of the order-divisor graph $OD(G)$ -/

section Girth

variable {G : Type*} [Group G]

/-- Theorem 7: if $OD(G)$ contains a cycle, then its girth is $3$. -/
theorem theorem_3_girth_eq_three_of_not_isAcyclic (h : ¬ (orderDivisorGraph G).IsAcyclic) :
    (orderDivisorGraph G).girth = 3 := by
  have hnot3 : ¬ (orderDivisorGraph G).CliqueFree 3 :=
    (isUniversal_orderDivisorGraph_one.isAcyclic_iff_cliqueFree_three).not.mp h
  rw [CliqueFree] at hnot3; push Not at hnot3
  obtain ⟨u, w, hw, hlen⟩ := is3Clique_iff_exists_cycle_length_three.mp hnot3
  exact le_antisymm (hlen ▸ hw.girth_le_length) (three_le_girth h)

/-- The girth of $OD(G)$ is always either $0$ (when $OD(G)$ is a star graph) or $3$. -/
theorem girth_orderDivisorGraph_eq_zero_or_three :
    (orderDivisorGraph G).girth = 0 ∨ (orderDivisorGraph G).girth = 3 := by
  by_cases h : (orderDivisorGraph G).IsAcyclic
  · exact Or.inl (girth_eq_zero.mpr h)
  · exact Or.inr (theorem_3_girth_eq_three_of_not_isAcyclic h)

theorem girth_orderDivisorGraph_eq_three_iff_not_isAcyclic :
    (orderDivisorGraph G).girth = 3 ↔ ¬ (orderDivisorGraph G).IsAcyclic where
  mp h hacyc := by rw [girth_eq_zero.mpr hacyc] at h; omega
  mpr := theorem_3_girth_eq_three_of_not_isAcyclic

theorem girth_orderDivisorGraph_eq_three_iff_not_isStar :
    (orderDivisorGraph G).girth = 3 ↔ ¬ (orderDivisorGraph G).IsStar := by
  rw [girth_orderDivisorGraph_eq_three_iff_not_isAcyclic, isStar_orderDivisorGraph_iff_isAcyclic]

theorem girth_orderDivisorGraph_eq_zero_iff_isStar :
    (orderDivisorGraph G).girth = 0 ↔ (orderDivisorGraph G).IsStar := by
  rw [girth_eq_zero, isStar_orderDivisorGraph_iff_isAcyclic]

/-- Theorem 8: a finite group $G$ contains an element of composite order if and only
if the girth of $OD(G)$ is $3$. -/
theorem theorem_1_exists_isComposite_orderOf_iff_girth_eq_three [Finite G] :
    (∃ x : G, IsComposite (orderOf x)) ↔ (orderDivisorGraph G).girth = 3 := by
  rw [girth_orderDivisorGraph_eq_three_iff_not_isStar,
    isStar_orderDivisorGraph_iff_forall_prime_orderOf]; push Not
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun h1 ↦ hx.ne_one (by simp [h1]), hx.not_prime⟩,
    fun ⟨x, hx1, hnp⟩ ↦ ⟨x, isComposite_iff.mpr ⟨?_, hnp⟩⟩⟩
  have := orderOf_pos x; have := orderOf_eq_one_iff.not.mpr hx1; omega

/-- Corollary 9: for a finite cyclic group $G$, $g(OD(G)) = 3$ if and only if $|G|$
is composite. -/
theorem corollary_c_cyclic_girth_eq_three_iff [Fintype G] [IsCyclic G] :
    (orderDivisorGraph G).girth = 3 ↔ IsComposite (Fintype.card G) := by
  rw [← theorem_1_exists_isComposite_orderOf_iff_girth_eq_three]
  refine ⟨fun ⟨x, hx⟩ ↦ isComposite_of_dvd hx orderOf_dvd_card Fintype.card_pos, fun hcomp ↦ ?_⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  rw [Nat.card_eq_fintype_card] at hg; exact ⟨g, hg.symm ▸ hcomp⟩

/-- Remark 10 (lines 317--322): for a finite abelian group $G$, $g(OD(G)) = 3$ if and only if $G$
contains a pair of non-identity elements with distinct orders. -/
theorem remark_abelian_girth_eq_three_iff_exists_ne_orderOf {G : Type*} [CommGroup G] [Finite G] :
    (orderDivisorGraph G).girth = 3 ↔ ∃ x y : G, x ≠ 1 ∧ y ≠ 1 ∧ orderOf x ≠ orderOf y where
  mp h := by
    obtain ⟨x, hx⟩ := theorem_1_exists_isComposite_orderOf_iff_girth_eq_three.mpr h
    obtain ⟨y, hx1, hy1, hadj⟩ := exists_adj_of_isComposite_orderOf hx
    exact ⟨x, y, hx1, hy1, (orderDivisorGraph_adj.mp hadj).1⟩
  mpr := by
    rintro ⟨x, y, hx, hy, hne⟩
    have : Nontrivial G := ⟨⟨x, 1, hx⟩⟩
    rw [girth_orderDivisorGraph_eq_three_iff_not_isStar,
      isStar_orderDivisorGraph_iff_elementaryAbelian]
    rintro ⟨_, -, hall⟩; exact hne ((hall x hx).trans (hall y hy).symm)

/-- Corollary 11: if $G$ is a finite abelian group whose order is divisible by two
distinct primes $p$ and $q$, then $g(OD(G)) = 3$. -/
theorem corollary_d_abelian_girth_eq_three_of_two_prime_divisors {G : Type*} [CommGroup G]
    [Fintype G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpd : p ∣ Fintype.card G) (hqd : q ∣ Fintype.card G) :
    (orderDivisorGraph G).girth = 3 := by
  have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hpd
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card q hqd
  have hcop : (orderOf x).Coprime (orderOf y) := by
    rw [hx, hy]
    exact (hp.coprime_iff_not_dvd).mpr fun hdvd ↦
      hpq ((Nat.dvd_prime_two_le hq hp.two_le).mp hdvd)
  have hmul : orderOf (x * y) = p * q := by
    rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx, hy]
  exact theorem_1_exists_isComposite_orderOf_iff_girth_eq_three.mp
    ⟨x * y, hmul ▸ isComposite_mul hp.one_lt hq.one_lt⟩

/-- Remark 12 (lines 334--337): the converse of Corollary 11 does not hold; $g(OD(\mathbb{Z}_8)) =
3$ whereas $|\mathbb{Z}_8| = 2^3$ has only one prime divisor. -/
theorem remark_zmod_eight_girth_eq_three :
    (addOrderDivisorGraph (ZMod 8)).girth = 3 ∧ Fintype.card (ZMod 8) = 2 ^ 3 := by
  refine ⟨?_, ZMod.card 8⟩
  rw [(addOrderDivisorGraphIso (ZMod 8)).girth_eq]
  refine theorem_1_exists_isComposite_orderOf_iff_girth_eq_three.mp
    ⟨Multiplicative.ofAdd (1 : ZMod 8), ?_⟩
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]; decide

/-- Corollary 13: if $G$ is a finite group of order $p q$ where $p$ and $q$ are
primes, then $g(OD(G)) = 3$ if and only if $G$ is cyclic. -/
theorem corollary_e_card_mul_primes_girth_eq_three_iff_isCyclic [Fintype G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hcard : Fintype.card G = p * q) :
    (orderDivisorGraph G).girth = 3 ↔ IsCyclic G where
  mp h := by
    obtain ⟨x, hx⟩ := theorem_1_exists_isComposite_orderOf_iff_girth_eq_three.mpr h
    have hdvd : orderOf x ∣ p * q := hcard ▸ orderOf_dvd_card
    have hEq : orderOf x = p * q := by
      rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right (orderOf x) p) with h1 | hgp
      · rcases (Nat.dvd_prime hq).mp (Nat.Coprime.dvd_of_dvd_mul_left h1 hdvd) with hq1 | hqq
        · exact (hx.ne_one hq1).elim
        · exact (hx.not_prime (hqq ▸ hq)).elim
      · obtain ⟨k, hk⟩ : p ∣ orderOf x := hgp ▸ Nat.gcd_dvd_left (orderOf x) p
        rw [hk] at hdvd
        rcases (Nat.dvd_prime hq).mp ((mul_dvd_mul_iff_left hp.ne_zero).mp hdvd) with rfl | rfl
        · rw [mul_one] at hk; exact (hx.not_prime (hk ▸ hp)).elim
        · exact hk
    exact isCyclic_of_orderOf_eq_card x (by rw [Nat.card_eq_fintype_card, hcard, hEq])
  mpr _ := by
    rw [corollary_c_cyclic_girth_eq_three_iff, hcard]; exact isComposite_mul hp.one_lt hq.one_lt

/-- Corollary 14: for $n \ge 1$, the order-divisor graph $OD(\mathcal{D}_n)$ of the
dihedral group $\mathcal{D}_n$ has girth $3$ if and only if $n$ is composite. -/
theorem corollary_f_dihedralGroup_girth_eq_three_iff {n : ℕ} [NeZero n] :
    (orderDivisorGraph (DihedralGroup n)).girth = 3 ↔ IsComposite n := by
  rw [← theorem_1_exists_isComposite_orderOf_iff_girth_eq_three]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hn ↦ ⟨DihedralGroup.r 1, by simpa using hn⟩⟩
  rcases x with i | i
  · rw [DihedralGroup.orderOf_r] at hx
    exact isComposite_of_dvd hx (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n i.val)) (NeZero.pos n)
  · rw [DihedralGroup.orderOf_sr] at hx
    exact (Nat.Prime.not_isComposite Nat.prime_two hx).elim

private lemma not_isComposite_iff_eq_one_or_prime {m : ℕ} (hm : 0 < m) :
    ¬ IsComposite m ↔ m = 1 ∨ m.Prime := by
  rw [isComposite_iff]
  by_cases h1 : m = 1
  · subst h1; simp [Nat.not_prime_one]
  · have hgt : 1 < m := by omega
    simp [hgt, h1]

/-- Theorem 15: for finite groups $E$ and $F$, the girth of $OD(E \times F)$ is $3$
if and only if at least one of the following holds:
(a) $E$ contains an element of composite order; (b) $F$ contains an element of composite order;
(c) there exist $x \in E$ and $y \in F$ whose orders are distinct prime numbers. -/
theorem theorem_g_prod_girth_eq_three_iff {E F : Type*} [Group E] [Finite E] [Group F] [Finite F] :
    (orderDivisorGraph (E × F)).girth = 3 ↔
      (∃ x : E, IsComposite (orderOf x)) ∨ (∃ y : F, IsComposite (orderOf y)) ∨
        (∃ x : E, ∃ y : F, (orderOf x).Prime ∧ (orderOf y).Prime ∧ orderOf x ≠ orderOf y) := by
  rw [← theorem_1_exists_isComposite_orderOf_iff_girth_eq_three]
  refine ⟨fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_, ?_⟩
  · rw [Prod.orderOf_mk] at hxy
    by_cases hx : IsComposite (orderOf x)
    · exact Or.inl ⟨x, hx⟩
    by_cases hy : IsComposite (orderOf y)
    · exact Or.inr (Or.inl ⟨y, hy⟩)
    rcases (not_isComposite_iff_eq_one_or_prime (orderOf_pos x)).mp hx with hx1 | hpx
    · rw [hx1, Nat.lcm_one_left] at hxy; exact (hy hxy).elim
    rcases (not_isComposite_iff_eq_one_or_prime (orderOf_pos y)).mp hy with hy1 | hpy
    · rw [hy1, Nat.lcm_one_right] at hxy; exact (hx hxy).elim
    refine Or.inr (Or.inr ⟨x, y, hpx, hpy, fun hEq ↦ ?_⟩)
    rw [hEq, Nat.lcm_self] at hxy; exact hy hxy
  · rintro (⟨x, hx⟩ | ⟨y, hy⟩ | ⟨x, y, hpx, hpy, hne⟩)
    · exact ⟨(x, 1), by simpa [Prod.orderOf_mk] using hx⟩
    · exact ⟨(1, y), by simpa [Prod.orderOf_mk] using hy⟩
    · refine ⟨(x, y), ?_⟩
      have hcop : (orderOf x).Coprime (orderOf y) :=
        (hpx.coprime_iff_not_dvd).mpr fun hdvd ↦
          hne ((Nat.dvd_prime_two_le hpy hpx.two_le).mp hdvd)
      rw [Prod.orderOf_mk, hcop.lcm_eq_mul]; exact isComposite_mul hpx.one_lt hpy.one_lt

/-- Corollary 16: for finite cyclic groups $E$ and $F$, $g(OD(E \times F)) = 3$ if
and only if $|E|$ is composite, $|F|$ is composite, or $|E|$ and $|F|$ are distinct primes. -/
theorem corollary_h_cyclic_prod_girth_eq_three_iff {E F : Type*} [Group E] [Fintype E]
    [IsCyclic E] [Group F] [Fintype F] [IsCyclic F] :
    (orderDivisorGraph (E × F)).girth = 3 ↔
      IsComposite (Fintype.card E) ∨ IsComposite (Fintype.card F) ∨
        ((Fintype.card E).Prime ∧ (Fintype.card F).Prime ∧ Fintype.card E ≠ Fintype.card F) := by
  rw [theorem_g_prod_girth_eq_three_iff,
    theorem_1_exists_isComposite_orderOf_iff_girth_eq_three,
    theorem_1_exists_isComposite_orderOf_iff_girth_eq_three,
    corollary_c_cyclic_girth_eq_three_iff, corollary_c_cyclic_girth_eq_three_iff]
  refine ⟨?_, ?_⟩
  · rintro (hE | hF | ⟨x, y, hpx, hpy, hne⟩)
    · exact Or.inl hE
    · exact Or.inr (Or.inl hF)
    · by_cases hE : IsComposite (Fintype.card E)
      · exact Or.inl hE
      by_cases hF : IsComposite (Fintype.card F)
      · exact Or.inr (Or.inl hF)
      rcases (not_isComposite_iff_eq_one_or_prime Fintype.card_pos).mp hE with hE1 | hpE
      · exact (hpx.ne_one (Nat.dvd_one.mp (hE1 ▸ orderOf_dvd_card))).elim
      rcases (not_isComposite_iff_eq_one_or_prime Fintype.card_pos).mp hF with hF1 | hpF
      · exact (hpy.ne_one (Nat.dvd_one.mp (hF1 ▸ orderOf_dvd_card))).elim
      have hxEq : orderOf x = Fintype.card E :=
        (hpE.eq_one_or_self_of_dvd (orderOf x) orderOf_dvd_card).resolve_left hpx.ne_one
      have hyEq : orderOf y = Fintype.card F :=
        (hpF.eq_one_or_self_of_dvd (orderOf y) orderOf_dvd_card).resolve_left hpy.ne_one
      exact Or.inr (Or.inr ⟨hpE, hpF, hxEq ▸ hyEq ▸ hne⟩)
  · rintro (hE | hF | ⟨hpE, hpF, hne⟩)
    · exact Or.inl hE
    · exact Or.inr (Or.inl hF)
    · obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := E)
      obtain ⟨y, hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := F)
      rw [Nat.card_eq_fintype_card] at hx hy
      exact Or.inr (Or.inr ⟨x, y, hx.symm ▸ hpE, hy.symm ▸ hpF, by omega⟩)

end Girth

end Papers.arxiv_2408_14104
