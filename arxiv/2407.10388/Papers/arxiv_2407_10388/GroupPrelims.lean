module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong-Dong Hou, Yan-Quan Feng, Dimitri
   Leemans, Hai-Peng Qu, "String C-groups of order $4p^m$", arXiv:2407.10388,
   https://arxiv.org/abs/2407.10388, DOI: https://doi.org/10.1080/00927872.2025.2459858.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.Frattini
public import Mathlib.RingTheory.Binomial

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Group-Theoretic and Combinatorial Preliminaries for Rank-Three String C-Groups of Order $4p^m$

Group-theoretic and binomial-coefficient preliminaries for rank-three string C-groups of order
$4p^m$ ($p$ an odd prime): right-action conjugation and inverse-first commutators, Burnside's basis
theorem and direct-product generator rank, $+1$ and $-1$ eigenspace splittings under commuting
involutive automorphisms, Sylow's third theorem, extended integer binomial coefficients and
alternating sums, and the cyclic-factorization commutativity criterion
(`isMulCommutative_of_zpowers_mul_aut`).

## Main declarations

* `rightConj`, `rightConj_def`, `rightConj_one`, `one_rightConj`, `mul_rightConj`,
  `inv_rightConj`, `pow_rightConj`, `zpow_rightConj`, `rightConj_rightConj`, `map_rightConj`,
  `rightConj_eq_self_iff_commute`, `invCommutator`, `invCommutator_def`,
  `rightConj_eq_mul_invCommutator`, `invCommutator_eq_mul_rightConj`, `invCommutator_self`,
  `invCommutator_one_left`, `invCommutator_one_right`, `inv_invCommutator`, `map_invCommutator`,
  `invCommutator_mem_commutator`, `invCommutator_eq_one_iff_commute`, `invCommutator_mul_left`,
  `invCommutator_mul_right`, `rightConj_invCommutator_inv_right`,
  `rightConj_invCommutator_inv_left`, `rightConj_invCommutator_inv_inv`.
* `burnside_rank_eq`, `burnside_quotient_frattini_equiv`,
  `burnside_frattini_le_of_elementary_abelian`, `burnside_minimal_generating_card`, `odd_natCard`,
  `rank_prod`, `isMulCommutative_of_zpowers_mul_aut`.
* `fixedSubgroup`, `fixedSubgroup_def`, `mem_fixedSubgroup`, `invertedSubgroup`,
  `invertedSubgroup_def`, `mem_invertedSubgroup`, `fixedSubgroup_inf_invertedSubgroup_eq_bot`,
  `fixedSubgroup_sup_invertedSubgroup_eq_top`, `fixedProdInvertedEquiv`,
  `fixedProdInvertedEquiv_def`, `fixedProdInvertedEquiv_apply`,
  `fixedProdInvertedEquivOfOrderTwo`, `fixedProdInvertedEquivOfOrderTwo_def`,
  `fixedProdInvertedEquivOfOrderTwo_apply`, `eigenSubgroup`, `eigenSubgroup_def`,
  `mem_eigenSubgroup`, `fourEigenEquiv`, `fourEigenEquiv_def`, `fourEigenEquiv_apply`,
  `rank_eq_sum_eigenSubgroup`.
* `sylow_natCard_eq`, `sylow_index_eq`, `sylow_third_theorem`.
* `binom`, `binom_def`, `binom_of_neg`, `binom_natCast`, `binom_zero_right`, `binom_neg_one_left`,
  `binom_symm_nat`, `binom_add_two_add_one`, `binom_mul_binom_nat`, `alternating_sum_binom_nat`,
  `alternating_sum_choose_prime_icc`, `table_u_sum_identity`.

## Source correspondence

* `main.tex` (`arXiv:2407.10388`):
  * `\label{commutator}` (lines 254–264): `rightConj`, `invCommutator`,
    `invCommutator_mul_left`, `invCommutator_mul_right`,
    `rightConj_invCommutator_inv_right`, `rightConj_invCommutator_inv_left`,
    `rightConj_invCommutator_inv_inv`.
  * `\label{burnside}` (lines 269–278): `burnside_quotient_frattini_equiv`,
    `burnside_frattini_le_of_elementary_abelian`, `burnside_minimal_generating_card`,
    `burnside_rank_eq`, `rank_prod`.
  * `\label{Abeliangroupwithinvolutationauto}` (lines 280–296) & `\label{sec4}` (lines 392–396):
    `fixedSubgroup`, `invertedSubgroup`, `fixedProdInvertedEquiv`,
    `fixedProdInvertedEquivOfOrderTwo`, `eigenSubgroup`, `fourEigenEquiv`,
    `rank_eq_sum_eigenSubgroup`.
  * `\label{sylow}` (lines 299–305): `sylow_third_theorem`, `sylow_natCard_eq`,
    `sylow_index_eq`.
  * `\label{enumeration}` (lines 309–318): `binom`, `binom_of_neg`, `binom_symm_nat`,
    `binom_add_two_add_one`, `binom_mul_binom_nat`, `alternating_sum_binom_nat`.
  * `\label{sec4}` (lines 453–455): `isMulCommutative_of_zpowers_mul_aut`.
  * `\label{sec5}`, `\label{tableU}` (lines 611–636): `alternating_sum_choose_prime_icc`,
    `table_u_sum_identity`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2407_10388

open scoped commutatorElement

/-! ### 1. Right-action conjugation and inverse-first commutators -/


section RightConjAndCommutator

variable {G : Type*} [Group G]

/-- Right-action conjugation $x^y = y^{-1} x y$ in a group $G$. -/
def rightConj (x y : G) : G := y⁻¹ * x * y

/-- Explicit formula `rightConj x y = y⁻¹ * x * y`. -/
theorem rightConj_def (x y : G) : rightConj x y = y⁻¹ * x * y := by rfl

/-- Right-conjugating by `1` is the identity. -/
@[simp, grind =] theorem rightConj_one (x : G) : rightConj x 1 = x := by simp [rightConj_def]

/-- Right-conjugating `1` by any element yields `1`. -/
@[simp, grind =] theorem one_rightConj (y : G) : rightConj 1 y = 1 := by simp [rightConj_def]

/-- Right-action conjugation distributes over multiplication in the first argument. -/
@[simp, grind =] theorem mul_rightConj (x y z : G) :
    rightConj (x * y) z = rightConj x z * rightConj y z := by simp only [rightConj_def]; group

/-- Right-action conjugation commutes with inversion in the first argument. -/
@[simp, grind =] theorem inv_rightConj (x y : G) :
    rightConj x⁻¹ y = (rightConj x y)⁻¹ := by simp only [rightConj_def]; group

/-- Right-action conjugation commutes with natural-number powers in the first argument. -/
@[simp, grind =] theorem pow_rightConj (x y : G) (n : ℕ) :
    rightConj (x ^ n) y = rightConj x y ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_rightConj, ih, pow_succ]

/-- Right-action conjugation commutes with integer powers in the first argument. -/
@[simp, grind =] theorem zpow_rightConj (x y : G) (n : ℤ) :
    rightConj (x ^ n) y = rightConj x y ^ n := by cases n <;> simp

/-- Iterated right-action conjugation satisfies $(x^y)^z = x^{yz}$. -/
@[simp, grind =] theorem rightConj_rightConj (x y z : G) :
    rightConj (rightConj x y) z = rightConj x (y * z) := by simp only [rightConj_def]; group

/-- Group homomorphisms preserve right-action conjugation. -/
@[simp, grind =] theorem map_rightConj {H : Type*} [Group H] (f : G →* H) (x y : G) :
    f (rightConj x y) = rightConj (f x) (f y) := by simp [rightConj_def]

/-- $x \in G$ is fixed under right-conjugation by $y$ if and only if $x$ and $y$ commute. -/
theorem rightConj_eq_self_iff_commute {x y : G} : rightConj x y = x ↔ Commute x y := by
  rw [rightConj_def, mul_assoc, inv_mul_eq_iff_eq_mul, Commute, SemiconjBy, eq_comm]

/-- The inverse-first group commutator $[x, y] = x^{-1} y^{-1} x y$. -/
def invCommutator (x y : G) : G := x⁻¹ * y⁻¹ * x * y

/-- Explicit formula `invCommutator x y = x⁻¹ * y⁻¹ * x * y`. -/
theorem invCommutator_def (x y : G) : invCommutator x y = x⁻¹ * y⁻¹ * x * y := by rfl

/-- Right-conjugation expressed via the inverse-first commutator: $x^y = x [x, y]$. -/
theorem rightConj_eq_mul_invCommutator (x y : G) :
    rightConj x y = x * invCommutator x y := by simp only [rightConj_def, invCommutator_def]; group

/-- The inverse-first commutator expressed via right-conjugation: $[x, y] = x^{-1} x^y$. -/
theorem invCommutator_eq_mul_rightConj (x y : G) : invCommutator x y = x⁻¹ * rightConj x y := by
  simp only [rightConj_def, invCommutator_def]; group

/-- Every element has trivial inverse-first commutator with itself. -/
@[simp, grind =] theorem invCommutator_self (x : G) : invCommutator x x = 1 := by
  simp only [invCommutator_def]; group

/-- The inverse-first commutator with `1` on the left is `1`. -/
@[simp, grind =] theorem invCommutator_one_left (y : G) : invCommutator 1 y = 1 := by
  simp [invCommutator_def]

/-- The inverse-first commutator with `1` on the right is `1`. -/
@[simp, grind =] theorem invCommutator_one_right (x : G) : invCommutator x 1 = 1 := by
  simp [invCommutator_def]

/-- Inverting an inverse-first commutator swaps its arguments: $[x, y]^{-1} = [y, x]$. -/
@[simp, grind =] theorem inv_invCommutator (x y : G) :
    (invCommutator x y)⁻¹ = invCommutator y x := by simp only [invCommutator_def]; group

/-- Group homomorphisms preserve `invCommutator`. -/
@[simp, grind =] theorem map_invCommutator {H : Type*} [Group H] (f : G →* H) (x y : G) :
    f (invCommutator x y) = invCommutator (f x) (f y) := by simp [invCommutator_def]

/-- Every inverse-first commutator $x^{-1} y^{-1} x y$ belongs to `commutator G`. -/
theorem invCommutator_mem_commutator (x y : G) : invCommutator x y ∈ commutator G := by
  have heq : invCommutator x y = ⁅x⁻¹, y⁻¹⁆ := by simp [invCommutator_def, commutatorElement_def]
  rw [heq]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x⁻¹) (Subgroup.mem_top y⁻¹)

/-- The inverse-first commutator $[x, y]$ equals $1$ if and only if $x$ and $y$ commute. -/
theorem invCommutator_eq_one_iff_commute {x y : G} : invCommutator x y = 1 ↔ Commute x y := by
  rw [invCommutator_eq_mul_rightConj, inv_mul_eq_one, eq_comm, rightConj_eq_self_iff_commute]

/-- Left-product commutator expansion $[xy, z] = [x, z]^y [y, z]$. -/
theorem invCommutator_mul_left (x y z : G) :
    invCommutator (x * y) z = rightConj (invCommutator x z) y * invCommutator y z := by
  simp only [invCommutator_def, rightConj_def]; group

/-- Right-product commutator expansion $[x, yz] = [x, z] [x, y]^z$. -/
theorem invCommutator_mul_right (x y z : G) :
    invCommutator x (y * z) = invCommutator x z * rightConj (invCommutator x y) z := by
  simp only [invCommutator_def, rightConj_def]; group

/-- Right-inverse commutator conjugation identity $[x, y^{-1}]^y = [x, y]^{-1}$. -/
theorem rightConj_invCommutator_inv_right (x y : G) :
    rightConj (invCommutator x y⁻¹) y = (invCommutator x y)⁻¹ := by
  simp only [invCommutator_def, rightConj_def]; group

/-- Left-inverse commutator conjugation identity $[x^{-1}, y]^x = [x, y]^{-1}$. -/
theorem rightConj_invCommutator_inv_left (x y : G) :
    rightConj (invCommutator x⁻¹ y) x = (invCommutator x y)⁻¹ := by
  simp only [invCommutator_def, rightConj_def]; group

/-- Double-inverse commutator conjugation identity $[x^{-1}, y^{-1}]^{xy} = [x, y]$. -/
theorem rightConj_invCommutator_inv_inv (x y : G) :
    rightConj (invCommutator x⁻¹ y⁻¹) (x * y) = invCommutator x y := by
  simp only [invCommutator_def, rightConj_def]; group

end RightConjAndCommutator


/-! ### 2. Burnside's basis theorem and direct-product generator rank -/


section Burnside

variable {G : Type*} [Group G] [Finite G] {p d : ℕ} [Fact p.Prime]

/-- **Burnside's basis theorem (generator rank)**: if $G$ is a finite $p$-group ($p$ prime) with
$[G : \Phi(G)] = p^d$, then $\mathrm{rank}(G) = d$. -/
theorem burnside_rank_eq (hG : IsPGroup p G) (hidx : (frattini G).index = p ^ d) :
    Group.rank G = d :=
  Nat.pow_right_injective (Fact.out : p.Prime).two_le
    (hG.index_frattini_eq_pow_rank.symm.trans hidx)

/-- **Burnside's basis theorem (Frattini quotient)**: if $G$ is a finite $p$-group ($p$ prime) with
$[G : \Phi(G)] = p^d$, then $G / \Phi(G) \cong (\mathbb{Z} / p\mathbb{Z})^d$ multiplicatively. -/
theorem burnside_quotient_frattini_equiv (hG : IsPGroup p G) (hidx : (frattini G).index = p ^ d) :
    Nonempty ((G ⧸ frattini G) ≃* Multiplicative (Fin d → ZMod p)) :=
  (burnside_rank_eq hG hidx) ▸ hG.nonempty_quotient_frattini_mulEquiv

/-- **Burnside's basis theorem (minimal elementary abelian quotient)**: if $G$ is a finite
$p$-group ($p$ prime) and $G / N$ is commutative of exponent dividing $p$, then $\Phi(G) \le N$. -/
theorem burnside_frattini_le_of_elementary_abelian (hG : IsPGroup p G) {N : Subgroup G} [N.Normal]
    (hcomm : IsMulCommutative (G ⧸ N)) (hexp : ∀ q : G ⧸ N, q ^ p = 1) : frattini G ≤ N :=
  hG.frattini_le_iff.mpr ⟨hcomm, hexp⟩

/-- **Burnside's basis theorem (minimal generating sets)**: if $G$ is a finite $p$-group ($p$ prime)
with $[G : \Phi(G)] = p^d$, every minimal finite generating set of $G$ has cardinality $d$. -/
theorem burnside_minimal_generating_card (hG : IsPGroup p G) (hidx : (frattini G).index = p ^ d)
    {S : Finset G} (hS : Minimal (fun T : Finset G ↦ Subgroup.closure (T : Set G) = ⊤) S) :
    S.card = d := (hG.card_eq_rank_of_minimal_closure_eq_top hS).trans (burnside_rank_eq hG hidx)

end Burnside

section RankProd

/-- Every finite $p$-group for an odd prime $p$ has odd cardinality. -/
theorem odd_natCard {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (hG : IsPGroup p G) : Odd (Nat.card G) := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG; exact hk ▸ hp.pow

private lemma isPGroup_prod {H K : Type*} [Group H] [Group K] {p : ℕ}
    (hH : IsPGroup p H) (hK : IsPGroup p K) : IsPGroup p (H × K) := by
  rintro ⟨h, k⟩; obtain ⟨a, ha⟩ := hH h; obtain ⟨b, hb⟩ := hK k
  exact ⟨a + b, Prod.ext (by change h ^ p ^ (a + b) = 1; rw [pow_add, pow_mul, ha, one_pow])
    (by change k ^ p ^ (a + b) = 1; rw [Nat.add_comm, pow_add, pow_mul, hb, one_pow])⟩

private lemma map_frattini_le {H K : Type*} [Group H] [Group K] [Finite H] [Finite K]
    {p : ℕ} [Fact p.Prime] (hH : IsPGroup p H) (hK : IsPGroup p K) (f : H →* K) :
    (frattini H).map f ≤ frattini K := by
  rw [hH.frattini_eq_top_agemo_sup_commutator, hK.frattini_eq_top_agemo_sup_commutator,
    Subgroup.map_sup, Subgroup.map_agemo, _root_.commutator_def, _root_.commutator_def,
    Subgroup.map_commutator]
  exact sup_le_sup (Subgroup.agemo_mono le_top) (Subgroup.commutator_mono le_top le_top)

/-- The generator rank of a direct product of two finite $p$-groups ($p$ prime) equals the sum of
their generator ranks. -/
theorem rank_prod {H K : Type*} [Group H] [Group K] [Finite H] [Finite K]
    {p : ℕ} [Fact p.Prime] (hH : IsPGroup p H) (hK : IsPGroup p K) :
    Group.rank (H × K) = Group.rank H + Group.rank K := by
  have hHK : IsPGroup p (H × K) := isPGroup_prod hH hK
  have _ := hH.isMulCommutative_quotient_frattini; have _ := hK.isMulCommutative_quotient_frattini
  let πH := QuotientGroup.mk' (frattini H); let πK := QuotientGroup.mk' (frattini K)
  let φ := πH.prodMap πK
  have hφ_surj :=
    (QuotientGroup.mk'_surjective (frattini H)).prodMap (QuotientGroup.mk'_surjective (frattini K))
  let eQuot := QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
  have hfrat_eq : frattini (H × K) = φ.ker := by
    refine le_antisymm (hHK.frattini_le_iff.mpr
      ⟨⟨⟨fun a b ↦ eQuot.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩,
       fun q ↦ eQuot.injective (by rw [map_pow, map_one, Prod.pow_def,
         hH.quotient_frattini_pow_eq_one, hK.quotient_frattini_pow_eq_one, Prod.mk_one_one])⟩) ?_
    rintro ⟨h, k⟩ hmem
    rw [MonoidHom.mem_ker] at hmem; change (πH h, πK k) = (1, 1) at hmem; rw [Prod.ext_iff] at hmem
    have h1 := map_frattini_le hH hHK (.inl H K) ⟨h, (QuotientGroup.eq_one_iff h).mp hmem.1, rfl⟩
    have h2 := map_frattini_le hK hHK (.inr H K) ⟨k, (QuotientGroup.eq_one_iff k).mp hmem.2, rfl⟩
    simpa using mul_mem h1 h2
  refine burnside_rank_eq hHK ?_
  rw [hfrat_eq, Subgroup.index_eq_card, Nat.card_congr eQuot.toEquiv, Nat.card_prod,
    hH.natCard_quotient_frattini_eq_pow_rank, hK.natCard_quotient_frattini_eq_pow_rank, ← pow_add]

end RankProd


/-! ### 3. Odd-order abelian group splitting under involutive automorphisms -/


section InvolutionSplitting

variable {G : Type*} [CommGroup G]

/-- The subgroup $\{g \in G \mid \alpha(g) = g\}$ fixed by $\alpha \in \mathrm{Aut}(G)$. -/
def fixedSubgroup (α : MulAut G) : Subgroup G where
  carrier := {g : G | α g = g}
  mul_mem' {a b} ha hb := by change α (a * b) = a * b; rw [map_mul, ha, hb]
  one_mem' := map_one α
  inv_mem' {a} ha := by change α a⁻¹ = a⁻¹; rw [map_inv, ha]

/-- Explicit carrier formula `(fixedSubgroup α : Set G) = {g : G | α g = g}`. -/
theorem fixedSubgroup_def (α : MulAut G) : (fixedSubgroup α : Set G) = {g : G | α g = g} := by rfl

/-- Membership in `fixedSubgroup α` holds if and only if `α g = g`. -/
@[simp, grind =] theorem mem_fixedSubgroup {α : MulAut G} {g : G} :
    g ∈ fixedSubgroup α ↔ α g = g := Iff.rfl

/-- The subgroup $\{g \in G \mid \alpha(g) = g^{-1}\}$ inverted by $\alpha \in \mathrm{Aut}(G)$. -/
def invertedSubgroup (α : MulAut G) : Subgroup G where
  carrier := {g : G | α g = g⁻¹}
  mul_mem' {a b} ha hb := by change α (a * b) = (a * b)⁻¹; rw [map_mul, ha, hb, mul_inv]
  one_mem' := by change α 1 = 1⁻¹; rw [map_one, inv_one]
  inv_mem' {a} ha := by change α a⁻¹ = a⁻¹⁻¹; rw [map_inv, ha]

/-- Explicit carrier formula `(invertedSubgroup α : Set G) = {g : G | α g = g⁻¹}`. -/
theorem invertedSubgroup_def (α : MulAut G) :
    (invertedSubgroup α : Set G) = {g : G | α g = g⁻¹} := by rfl

/-- Membership in `invertedSubgroup α` holds if and only if `α g = g⁻¹`. -/
@[simp, grind =] theorem mem_invertedSubgroup {α : MulAut G} {g : G} :
    g ∈ invertedSubgroup α ↔ α g = g⁻¹ := Iff.rfl

private lemma eq_one_of_sq_eq_one_of_odd_card (hodd : Odd (Nat.card G)) {g : G} (hg : g ^ 2 = 1) :
    g = 1 := by
  obtain ⟨k, hk⟩ := hodd; have hcard : g ^ Nat.card G = 1 := pow_card_eq_one'
  rwa [hk, pow_add, pow_mul, hg, one_pow, pow_one, one_mul] at hcard

private lemma pow_half_succ_sq_eq (hodd : Odd (Nat.card G)) (g : G) :
    (g ^ (Nat.card G / 2 + 1)) ^ 2 = g := by
  have h2 : (Nat.card G / 2 + 1) * 2 = Nat.card G + 1 := by obtain ⟨k, hk⟩ := hodd; omega
  rw [← pow_mul, h2, pow_succ, pow_card_eq_one', one_mul]

private lemma apply_apply_of_sq_eq_one {α : MulAut G} (hα : α ^ 2 = 1) (g : G) : α (α g) = g := by
  change (α * α) g = (1 : MulAut G) g; rw [← sq, hα]

/-- In a commutative group $G$ of odd finite cardinality, the fixed and inverted subgroups of any
automorphism intersect trivially. -/
theorem fixedSubgroup_inf_invertedSubgroup_eq_bot {α : MulAut G} (hodd : Odd (Nat.card G)) :
    fixedSubgroup α ⊓ invertedSubgroup α = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨hfix, hinv⟩
  refine Subgroup.mem_bot.mpr (eq_one_of_sq_eq_one_of_odd_card hodd ?_)
  rw [sq, mul_eq_one_iff_eq_inv]; exact (mem_fixedSubgroup.mp hfix).symm.trans hinv

private lemma eq_one_and_eq_one_of_mul_eq_one {α : MulAut G} (hodd : Odd (Nat.card G)) {x y : G}
    (hx : x ∈ fixedSubgroup α) (hy : y ∈ invertedSubgroup α) (hxy : x * y = 1) :
    x = 1 ∧ y = 1 := by
  have hx1 : x ∈ fixedSubgroup α ⊓ invertedSubgroup α :=
    ⟨hx, (eq_inv_of_mul_eq_one_left hxy) ▸ (invertedSubgroup α).inv_mem hy⟩
  rw [fixedSubgroup_inf_invertedSubgroup_eq_bot hodd, Subgroup.mem_bot] at hx1
  exact ⟨hx1, by rwa [hx1, one_mul] at hxy⟩

private lemma split_mul_fixed_inverted {α : MulAut G} (hodd : Odd (Nat.card G)) (hα : α ^ 2 = 1)
    (g : G) : ∃ a ∈ fixedSubgroup α, ∃ b ∈ invertedSubgroup α, a * b = g := by
  let u : G := g ^ (Nat.card G / 2 + 1)
  refine ⟨u * α u, ?_, u * (α u)⁻¹, ?_, ?_⟩
  · rw [mem_fixedSubgroup, map_mul, apply_apply_of_sq_eq_one hα, mul_comm]
  · rw [mem_invertedSubgroup, map_mul, map_inv, apply_apply_of_sq_eq_one hα, mul_inv, inv_inv,
      mul_comm]
  · rw [mul_mul_mul_comm, mul_inv_cancel, mul_one, ← sq, pow_half_succ_sq_eq hodd g]

/-- In a commutative group $G$ of odd finite cardinality, the fixed and inverted subgroups of an
automorphism $\alpha$ satisfying $\alpha^2 = 1$ generate $G$. -/
theorem fixedSubgroup_sup_invertedSubgroup_eq_top {α : MulAut G} (hodd : Odd (Nat.card G))
    (hα : α ^ 2 = 1) : fixedSubgroup α ⊔ invertedSubgroup α = ⊤ := by
  rw [eq_top_iff]; intro g _
  obtain ⟨a, ha, b, hb, rfl⟩ := split_mul_fixed_inverted hodd hα g
  exact Subgroup.mul_mem_sup ha hb

/-- Canonical isomorphism `↥(fixedSubgroup α) × ↥(invertedSubgroup α) ≃* G` sending
`(a, b) ↦ a.1 * b.1` for an involutive automorphism `α` (`α ^ 2 = 1`) of an odd-order commutative
group `G`. -/
noncomputable def fixedProdInvertedEquiv {α : MulAut G} (hodd : Odd (Nat.card G))
    (hα : α ^ 2 = 1) : (↥(fixedSubgroup α) × ↥(invertedSubgroup α)) ≃* G :=
  MulEquiv.ofBijective
    ({ toFun := fun p ↦ p.1.1 * p.2.1
       map_one' := by simp
       map_mul' := fun p q ↦ mul_mul_mul_comm p.1.1 q.1.1 p.2.1 q.2.1 } : _ →* G)
    ⟨by rw [injective_iff_map_eq_one]; rintro ⟨a, b⟩ hab
        obtain ⟨ha1, hb1⟩ := eq_one_and_eq_one_of_mul_eq_one hodd a.2 b.2 hab
        exact Prod.ext (Subtype.ext ha1) (Subtype.ext hb1),
     fun g ↦ let ⟨a, ha, b, hb, hab⟩ := split_mul_fixed_inverted hodd hα g
       ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩⟩

/-- Explicit function coercion for `fixedProdInvertedEquiv`. -/
theorem fixedProdInvertedEquiv_def {α : MulAut G} (hodd : Odd (Nat.card G)) (hα : α ^ 2 = 1) :
    ⇑(fixedProdInvertedEquiv hodd hα) = fun p ↦ p.1.1 * p.2.1 := by rfl

/-- Evaluation of `fixedProdInvertedEquiv` multiplies the two subgroup components in $G$. -/
@[simp, grind =] theorem fixedProdInvertedEquiv_apply {α : MulAut G} (hodd : Odd (Nat.card G))
    (hα : α ^ 2 = 1) (p : ↥(fixedSubgroup α) × ↥(invertedSubgroup α)) :
    fixedProdInvertedEquiv hodd hα p = p.1.1 * p.2.1 := by rfl

/-- Specialization of `fixedProdInvertedEquiv` to an automorphism $\alpha \in \mathrm{Aut}(G)$ of
order $2$ (`orderOf α = 2`) on a commutative group $G$ of odd finite cardinality. -/
noncomputable def fixedProdInvertedEquivOfOrderTwo {α : MulAut G} (hodd : Odd (Nat.card G))
    (hα : orderOf α = 2) : (↥(fixedSubgroup α) × ↥(invertedSubgroup α)) ≃* G :=
  fixedProdInvertedEquiv hodd (hα ▸ pow_orderOf_eq_one α)

/-- Explicit definition of `fixedProdInvertedEquivOfOrderTwo` via `fixedProdInvertedEquiv`. -/
theorem fixedProdInvertedEquivOfOrderTwo_def {α : MulAut G} (hodd : Odd (Nat.card G))
    (hα : orderOf α = 2) : fixedProdInvertedEquivOfOrderTwo hodd hα =
      fixedProdInvertedEquiv hodd (hα ▸ pow_orderOf_eq_one α) := by rfl

/-- Evaluation of `fixedProdInvertedEquivOfOrderTwo` multiplies the two components in $G$. -/
@[simp, grind =] theorem fixedProdInvertedEquivOfOrderTwo_apply {α : MulAut G}
    (hodd : Odd (Nat.card G)) (hα : orderOf α = 2)
    (p : ↥(fixedSubgroup α) × ↥(invertedSubgroup α)) :
    fixedProdInvertedEquivOfOrderTwo hodd hα p = p.1.1 * p.2.1 := by
  rw [fixedProdInvertedEquivOfOrderTwo_def, fixedProdInvertedEquiv_apply]

/-- Joint $(\pm 1, \pm 1)$-eigenspace subgroup of a commutative group $G$ for automorphisms
$\alpha, \beta \in \mathrm{Aut}(G)$, where `false` selects $+1$ (`g`) and `true` selects $-1$
(`g⁻¹`). -/
def eigenSubgroup (α β : MulAut G) (b₁ b₂ : Bool) : Subgroup G where
  carrier := {g : G | α g = (if b₁ then g⁻¹ else g) ∧ β g = (if b₂ then g⁻¹ else g)}
  mul_mem' {x y} hx hy := by
    change α (x * y) = _ ∧ β (x * y) = _
    change α x = _ ∧ β x = _ at hx; change α y = _ ∧ β y = _ at hy
    refine ⟨?_, ?_⟩
    · cases b₁
      · simp only [Bool.false_eq_true, ↓reduceIte] at hx hy ⊢; rw [map_mul, hx.1, hy.1]
      · simp only [↓reduceIte] at hx hy ⊢; rw [map_mul, hx.1, hy.1, mul_inv]
    · cases b₂
      · simp only [Bool.false_eq_true, ↓reduceIte] at hx hy ⊢; rw [map_mul, hx.2, hy.2]
      · simp only [↓reduceIte] at hx hy ⊢; rw [map_mul, hx.2, hy.2, mul_inv]
  one_mem' := ⟨by cases b₁ <;> simp, by cases b₂ <;> simp⟩
  inv_mem' {x} hx := ⟨by cases b₁ <;> simp [hx.1], by cases b₂ <;> simp [hx.2]⟩

/-- Explicit carrier formula for `eigenSubgroup α β b₁ b₂`. -/
theorem eigenSubgroup_def (α β : MulAut G) (b₁ b₂ : Bool) :
    (eigenSubgroup α β b₁ b₂ : Set G) =
      {g : G | α g = (if b₁ then g⁻¹ else g) ∧ β g = (if b₂ then g⁻¹ else g)} := by rfl

/-- Membership characterization for `eigenSubgroup α β b₁ b₂`. -/
@[simp, grind =] theorem mem_eigenSubgroup {α β : MulAut G} {b₁ b₂ : Bool} {g : G} :
    g ∈ eigenSubgroup α β b₁ b₂ ↔
      α g = (if b₁ then g⁻¹ else g) ∧ β g = (if b₂ then g⁻¹ else g) := Iff.rfl

private lemma split_eigen_second {α β : MulAut G} (hodd : Odd (Nat.card G)) (hβ : β ^ 2 = 1)
    (hcomm : Commute α β) (b₁ : Bool) {x : G} (hx : α x = if b₁ then x⁻¹ else x) :
    ∃ y₁ ∈ eigenSubgroup α β b₁ false, ∃ y₂ ∈ eigenSubgroup α β b₁ true, y₁ * y₂ = x := by
  let k := Nat.card G / 2 + 1
  let u : G := x ^ k
  have hu : α u = if b₁ then u⁻¹ else u := by
    change α (x ^ k) = if b₁ then (x ^ k)⁻¹ else x ^ k
    cases b₁
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢; rw [map_pow, hx]
    · simp only [↓reduceIte] at hx ⊢; rw [map_pow, hx, inv_pow]
  have hβu : α (β u) = if b₁ then (β u)⁻¹ else β u := by
    have hc : α (β u) = β (α u) := by change (α * β) u = (β * α) u; rw [hcomm.eq]
    rw [hc, hu]; cases b₁ <;> simp
  refine ⟨u * β u, ?_, u * (β u)⁻¹, ?_, ?_⟩
  · rw [mem_eigenSubgroup]; refine ⟨?_, ?_⟩
    · cases b₁
      · simp only [Bool.false_eq_true, ↓reduceIte] at hu hβu ⊢; rw [map_mul, hu, hβu]
      · simp only [↓reduceIte] at hu hβu ⊢; rw [map_mul, hu, hβu, mul_inv]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [map_mul, apply_apply_of_sq_eq_one hβ, mul_comm]
  · rw [mem_eigenSubgroup]; refine ⟨?_, ?_⟩
    · cases b₁
      · simp only [Bool.false_eq_true, ↓reduceIte] at hu hβu ⊢; rw [map_mul, map_inv, hu, hβu]
      · simp only [↓reduceIte] at hu hβu ⊢
        rw [map_mul, map_inv, hu, hβu, inv_inv, mul_inv, inv_inv]
    · simp only [↓reduceIte]
      rw [map_mul, map_inv, apply_apply_of_sq_eq_one hβ, mul_inv, inv_inv, mul_comm]
  · rw [mul_mul_mul_comm, mul_inv_cancel, mul_one, ← sq, pow_half_succ_sq_eq hodd x]

/-- Simultaneous four-way eigenspace decomposition
$E_{+,+} \times E_{+,-} \times E_{-,+} \times E_{-,-} \simeq^* G$ of a commutative group $G$ of odd
finite cardinality under two commuting involutive automorphisms $\alpha, \beta \in \mathrm{Aut}(G)$.
-/
noncomputable def fourEigenEquiv {α β : MulAut G} (hodd : Odd (Nat.card G))
    (hα : α ^ 2 = 1) (hβ : β ^ 2 = 1) (hcomm : Commute α β) :
    (↥(eigenSubgroup α β false false) × ↥(eigenSubgroup α β false true) ×
      ↥(eigenSubgroup α β true false) × ↥(eigenSubgroup α β true true)) ≃* G :=
  MulEquiv.ofBijective
    ({ toFun := fun q ↦ q.1.1 * q.2.1.1 * q.2.2.1.1 * q.2.2.2.1
       map_one' := by simp
       map_mul' := fun p q ↦ by
         change (p.1.1 * q.1.1) * (p.2.1.1 * q.2.1.1) * (p.2.2.1.1 * q.2.2.1.1) *
           (p.2.2.2.1 * q.2.2.2.1) = (p.1.1 * p.2.1.1 * p.2.2.1.1 * p.2.2.2.1) *
             (q.1.1 * q.2.1.1 * q.2.2.1.1 * q.2.2.2.1)
         simp only [mul_left_comm, mul_comm] } : _ →* G)
    ⟨by rw [injective_iff_map_eq_one]; rintro ⟨a, b, c, d⟩ hmul
        have ha := mem_eigenSubgroup.mp a.2; have hb := mem_eigenSubgroup.mp b.2
        have hc := mem_eigenSubgroup.mp c.2; have hd := mem_eigenSubgroup.mp d.2
        simp only [Bool.false_eq_true, ↓reduceIte] at ha hb hc hd
        have hmul' : (a.1 * b.1) * (c.1 * d.1) = 1 := by
          change a.1 * b.1 * c.1 * d.1 = 1 at hmul; simpa [mul_assoc] using hmul
        obtain ⟨hab1, hcd1⟩ := eq_one_and_eq_one_of_mul_eq_one hodd
          (mul_mem (mem_fixedSubgroup.mpr ha.1) (mem_fixedSubgroup.mpr hb.1))
          (mul_mem (mem_invertedSubgroup.mpr hc.1) (mem_invertedSubgroup.mpr hd.1)) hmul'
        obtain ⟨ha1, hb1⟩ := eq_one_and_eq_one_of_mul_eq_one hodd
          (mem_fixedSubgroup.mpr ha.2) (mem_invertedSubgroup.mpr hb.2) hab1
        obtain ⟨hc1, hd1⟩ := eq_one_and_eq_one_of_mul_eq_one hodd
          (mem_fixedSubgroup.mpr hc.2) (mem_invertedSubgroup.mpr hd.2) hcd1
        exact Prod.ext (Subtype.ext ha1) (Prod.ext (Subtype.ext hb1)
          (Prod.ext (Subtype.ext hc1) (Subtype.ext hd1))),
     fun g ↦ by
       obtain ⟨x, hx, y, hy, rfl⟩ := split_mul_fixed_inverted hodd hα g
       obtain ⟨a, ha, b, hb, rfl⟩ := split_eigen_second hodd hβ hcomm false
         (by simpa using mem_fixedSubgroup.mp hx)
       obtain ⟨c, hc, d, hd, rfl⟩ := split_eigen_second hodd hβ hcomm true
         (by simpa using mem_invertedSubgroup.mp hy)
       exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩), by simp [mul_assoc]⟩⟩

/-- Explicit function coercion for `fourEigenEquiv`. -/
theorem fourEigenEquiv_def {α β : MulAut G} (hodd : Odd (Nat.card G))
    (hα : α ^ 2 = 1) (hβ : β ^ 2 = 1) (hcomm : Commute α β) :
    ⇑(fourEigenEquiv hodd hα hβ hcomm) = fun q ↦ q.1.1 * q.2.1.1 * q.2.2.1.1 * q.2.2.2.1 := by rfl

/-- Evaluation of `fourEigenEquiv` multiplies the four joint eigenspace components in $G$. -/
@[simp, grind =] theorem fourEigenEquiv_apply {α β : MulAut G} (hodd : Odd (Nat.card G))
    (hα : α ^ 2 = 1) (hβ : β ^ 2 = 1) (hcomm : Commute α β)
    (q : ↥(eigenSubgroup α β false false) × ↥(eigenSubgroup α β false true) ×
      ↥(eigenSubgroup α β true false) × ↥(eigenSubgroup α β true true)) :
    fourEigenEquiv hodd hα hβ hcomm q = q.1.1 * q.2.1.1 * q.2.2.1.1 * q.2.2.2.1 := by rfl

/-- For a finite commutative $p$-group $G$ ($p$ prime) of odd cardinality and two commuting
involutive automorphisms $\alpha, \beta \in \mathrm{Aut}(G)$, the generator rank of $G$ equals the
sum of the generator ranks of the four joint $(\pm 1, \pm 1)$-eigenspace subgroups. -/
theorem rank_eq_sum_eigenSubgroup [Finite G] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p G)
    (hodd : Odd (Nat.card G)) {α β : MulAut G} (hα : α ^ 2 = 1) (hβ : β ^ 2 = 1)
    (hcomm : Commute α β) :
    Group.rank G =
      Group.rank ↥(eigenSubgroup α β false false) + Group.rank ↥(eigenSubgroup α β false true) +
      Group.rank ↥(eigenSubgroup α β true false) + Group.rank ↥(eigenSubgroup α β true true) := by
  have h00 : IsPGroup p ↥(eigenSubgroup α β false false) := hP.to_subgroup _
  have h01 : IsPGroup p ↥(eigenSubgroup α β false true) := hP.to_subgroup _
  have h10 : IsPGroup p ↥(eigenSubgroup α β true false) := hP.to_subgroup _
  have h11 : IsPGroup p ↥(eigenSubgroup α β true true) := hP.to_subgroup _
  rw [← Group.rank_congr (fourEigenEquiv hodd hα hβ hcomm),
    rank_prod h00 (isPGroup_prod h01 (isPGroup_prod h10 h11)),
    rank_prod h01 (isPGroup_prod h10 h11), rank_prod h10 h11]; omega

end InvolutionSplitting


/-! ### 4. Sylow's third theorem for groups of order $p^n m$ -/


section SylowThird

private lemma finite_of_natCard_eq_prime_pow_mul {α : Type*} {p n m : ℕ} [Fact p.Prime]
    (hcard : Nat.card α = p ^ n * m) (hcop : p.Coprime m) : Finite α := by
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := by rintro rfl; exact hp.ne_one (Nat.coprime_zero_right p |>.mp hcop)
  exact Nat.finite_of_card_ne_zero (by rw [hcard]; exact mul_ne_zero (pow_ne_zero n hp.ne_zero) hm0)

variable {G : Type*} [Group G] {p n m : ℕ} [Fact p.Prime]

/-- If `Nat.card G = p ^ n * m` ($p$ prime, $\gcd(p, m) = 1$), every Sylow $p$-subgroup of $G$ has
cardinality $p^n$. -/
theorem sylow_natCard_eq (hcard : Nat.card G = p ^ n * m) (hcop : p.Coprime m) (P : Sylow p G) :
    Nat.card P = p ^ n := by
  have hp : p.Prime := Fact.out; have _ : Finite G := finite_of_natCard_eq_prime_pow_mul hcard hcop
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hmul : p ^ k * (P : Subgroup G).index = p ^ n * m := by
    rw [← hk, (P : Subgroup G).card_mul_index, hcard]
  have hdvd1 := (hcop.pow_left k).dvd_of_dvd_mul_right ⟨(P : Subgroup G).index, hmul.symm⟩
  have hdvd2 := ((hp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left n).dvd_of_dvd_mul_right
    ⟨m, hmul⟩
  exact hk.trans (Nat.dvd_antisymm hdvd1 hdvd2)

/-- If `Nat.card G = p ^ n * m` ($p$ prime, $\gcd(p, m) = 1$), every Sylow $p$-subgroup of $G$ has
index $m$ in $G$. -/
theorem sylow_index_eq (hcard : Nat.card G = p ^ n * m) (hcop : p.Coprime m) (P : Sylow p G) :
    (P : Subgroup G).index = m := by
  have hmul : p ^ n * (P : Subgroup G).index = p ^ n * m :=
    (congrArg (· * _) (sylow_natCard_eq hcard hcop P).symm).trans
      ((P : Subgroup G).card_mul_index.trans hcard)
  exact Nat.mul_left_cancel (Nat.pos_of_ne_zero (pow_ne_zero n (Fact.out : p.Prime).ne_zero)) hmul

/-- **Sylow's third theorem**: for a group $G$ with `Nat.card G = p ^ n * m` ($p$ prime,
$\gcd(p, m) = 1$), $n_p(G) \mid m$, $n_p(G) \equiv 1 \pmod p$, and $n_p(G) = [G : N_G(P)]$. -/
theorem sylow_third_theorem (hcard : Nat.card G = p ^ n * m) (hcop : p.Coprime m) :
    Nat.card (Sylow p G) ∣ m ∧ Nat.card (Sylow p G) ≡ 1 [MOD p] ∧
      ∀ P : Sylow p G, Nat.card (Sylow p G) = (Subgroup.normalizer (P : Set G)).index := by
  have _ : Finite G := finite_of_natCard_eq_prime_pow_mul hcard hcop
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow p G))
  exact ⟨(sylow_index_eq hcard hcop P₀) ▸ P₀.card_dvd_index,
    card_sylow_modEq_one p G, fun P ↦ P.card_eq_index_normalizer⟩

end SylowThird


/-! ### 5. Extended integer binomial coefficients and alternating sums -/


/-- Extended integer binomial coefficient $\binom{n}{m}$ on $\mathbb{Z} \times \mathbb{Z}$, equal
to $0$ for $m < 0$ and to `Ring.choose n m.toNat` for $m \ge 0$. -/
def binom (n m : ℤ) : ℤ := if m < 0 then 0 else Ring.choose n m.toNat

/-- Explicit piecewise formula for `binom`. -/
theorem binom_def (n m : ℤ) : binom n m = if m < 0 then 0 else Ring.choose n m.toNat := by rfl

/-- `binom n m = 0` whenever $m < 0$. -/
@[simp, grind =] theorem binom_of_neg {n m : ℤ} (hm : m < 0) : binom n m = 0 := by
  simp [binom_def, hm]

private lemma binom_of_nonneg {n m : ℤ} (hm : 0 ≤ m) :
    binom n m = Ring.choose n m.toNat := by simp [binom_def, not_lt.mpr hm]

/-- On nonnegative integer casts, `binom` agrees with `Nat.choose`. -/
@[simp, grind =] theorem binom_natCast (n m : ℕ) :
    binom (n : ℤ) (m : ℤ) = (Nat.choose n m : ℤ) := by
  rw [binom_of_nonneg (Int.natCast_nonneg m), Int.toNat_natCast, Ring.choose_natCast]

/-- Choosing $0$ elements yields $1$ for every $n \in \mathbb{Z}$. -/
@[simp, grind =] theorem binom_zero_right (n : ℤ) : binom n 0 = 1 := by
  rw [binom_of_nonneg le_rfl, Int.toNat_zero, Ring.choose_zero_right]

/-- Upper-index $-1$ evaluation: $\binom{-1}{m} = (-1)^m$ for all $m \in \mathbb{N}$. -/
theorem binom_neg_one_left (m : ℕ) : binom (-1) (m : ℤ) = (-1 : ℤ) ^ m := by
  rw [binom_of_nonneg (Int.natCast_nonneg m), Int.toNat_natCast, Ring.choose_neg' (1 : ℤ) m,
    Ring.multichoose_one, Units.smul_def, smul_eq_mul, mul_one, Int.negOnePow_def]; simp

/-- Symmetry $\binom{n}{m} = \binom{n}{n - m}$ for all $n, m \in \mathbb{N}$. -/
theorem binom_symm_nat (n m : ℕ) : binom n m = binom n ((n : ℤ) - (m : ℤ)) := by
  rcases le_or_gt m n with hmn | hnm
  · rw [binom_natCast, (Int.ofNat_sub hmn).symm, binom_natCast, Nat.choose_symm hmn]
  · rw [binom_natCast, Nat.choose_eq_zero_of_lt hnm, Nat.cast_zero,
      binom_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hnm))]

/-- Pascal's identity $\binom{n + 2}{m + 1} = \binom{n + 1}{m + 1} + \binom{n + 1}{m}$. -/
theorem binom_add_two_add_one (n m : ℕ) :
    binom (n + 2) (m + 1) = binom (n + 1) (m + 1) + binom (n + 1) m := by
  rw [show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by push_cast; rfl,
    show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
    show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
    binom_natCast, binom_natCast, binom_natCast, ← Nat.cast_add, Nat.choose_succ_succ, Nat.add_comm]

/-- Absorption $\binom{n}{m} \binom{m}{k} = \binom{n}{k} \binom{n - k}{m - k}$ on $\mathbb{N}$. -/
theorem binom_mul_binom_nat (n m k : ℕ) :
    binom n m * binom m k = binom n k * binom ((n : ℤ) - (k : ℤ)) ((m : ℤ) - (k : ℤ)) := by
  rcases lt_or_ge m k with hmk | hkm
  · rw [binom_natCast m k, Nat.choose_eq_zero_of_lt hmk, Nat.cast_zero, mul_zero,
      binom_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hmk)), mul_zero]
  · rcases lt_or_ge n k with hnk | hkn
    · rw [binom_natCast n m, Nat.choose_eq_zero_of_lt (lt_of_lt_of_le hnk hkm), Nat.cast_zero,
        zero_mul, binom_natCast n k, Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, zero_mul]
    · rw [(Int.ofNat_sub hkn).symm, (Int.ofNat_sub hkm).symm, binom_natCast, binom_natCast,
        binom_natCast, binom_natCast, ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul hkm]

private lemma alternating_sum_ring_choose (r : ℤ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * Ring.choose r k) =
      (-1 : ℤ) ^ m * Ring.choose (r - 1) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec : Ring.choose r (m + 1) = Ring.choose (r - 1) m + Ring.choose (r - 1) (m + 1) := by
      simpa [sub_add_cancel] using Ring.choose_succ_succ (r - 1) m
    rw [Finset.sum_range_succ, ih, hrec, pow_succ (-1 : ℤ) m]; ring

/-- Partial alternating sum $\sum_{k=0}^m (-1)^k \binom{n}{k} = (-1)^m \binom{n - 1}{m}$ for all
$n, m \in \mathbb{N}$ (including $n = 0$, where $\binom{-1}{m} = (-1)^m$). -/
theorem alternating_sum_binom_nat (n m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * binom n k) =
      (-1 : ℤ) ^ m * binom ((n : ℤ) - 1) m := by
  have hlhs : (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * binom n k) =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * Ring.choose (n : ℤ) k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [binom_natCast, Ring.choose_natCast]
  rw [hlhs, alternating_sum_ring_choose, binom_of_nonneg (Int.natCast_nonneg m), Int.toNat_natCast]

private lemma alternating_sum_choose_icc_two (m i : ℕ) (hm1 : 1 ≤ m) (hmi : m ≤ i) :
    (∑ j ∈ Finset.Icc 2 i, (-1 : ℤ) ^ j * (Nat.choose m j : ℤ)) = (m : ℤ) - 1 := by
  have htot := alternating_sum_binom_nat m i
  rw [show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, binom_natCast,
    Nat.choose_eq_zero_of_lt (by omega : m - 1 < i), Nat.cast_zero, mul_zero] at htot
  have hrange : Finset.range (i + 1) = insert 0 (insert 1 (Finset.Icc 2 i)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at htot
  have hcongr : (∑ j ∈ Finset.Icc 2 i, (-1 : ℤ) ^ j * binom m j) =
      ∑ j ∈ Finset.Icc 2 i, (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [binom_natCast]
  have hb1 : binom (m : ℤ) 1 = (m : ℤ) := by simpa using binom_natCast m 1
  rw [hcongr, pow_zero, one_mul, binom_natCast m 0, Nat.choose_zero_right, Nat.cast_one,
    pow_one, hb1] at htot; linarith

/-- For an odd prime $p$, $\sum_{j=2}^{p-1} (-1)^j \binom{p}{j} = p$. -/
theorem alternating_sum_choose_prime_icc {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (∑ j ∈ Finset.Icc 2 (p - 1), (-1 : ℤ) ^ j * (Nat.choose p j : ℤ)) = (p : ℤ) := by
  have hp3 : 3 ≤ p := (eq_or_lt_of_le hp.two_le).elim (fun h2 ↦ absurd (h2 ▸ hodd) (by decide)) id
  have hfull := alternating_sum_choose_icc_two p p (by omega) le_rfl
  have hsplit : Finset.Icc 2 p = insert p (Finset.Icc 2 (p - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.choose_self,
    Nat.cast_one, mul_one, hodd.neg_one_pow] at hfull; linarith

/-- Weighted alternating binomial sum identity for $2 \le i \le p$:
$\sum_{j=2}^i (-1)^j \binom{p + 1 - j}{i - j} \binom{p}{j} =
-\binom{p}{i} + (p - 1)\binom{p}{i - 1}$. -/
theorem table_u_sum_identity {p i : ℕ} (hi2 : 2 ≤ i) (hip : i ≤ p) :
    (∑ j ∈ Finset.Icc 2 i,
      (-1 : ℤ) ^ j * (Nat.choose (p + 1 - j) (i - j) : ℤ) * (Nat.choose p j : ℤ)) =
      -(Nat.choose p i : ℤ) + ((p : ℤ) - 1) * (Nat.choose p (i - 1) : ℤ) := by
  have hterm : ∀ j ∈ Finset.Icc 2 i,
      (Nat.choose (p + 1 - j) (i - j) : ℤ) * (Nat.choose p j : ℤ) =
        (Nat.choose p i : ℤ) * (Nat.choose i j : ℤ) +
          (Nat.choose p (i - 1) : ℤ) * (Nat.choose (i - 1) j : ℤ) := by
    intro j hj; rw [Finset.mem_Icc] at hj
    rcases eq_or_lt_of_le hj.2 with rfl | hjlt
    · simp [Nat.choose_eq_zero_of_lt (by omega : j - 1 < j)]
    · have hi1 : i - j = (i - 1 - j) + 1 := by omega
      have hmul1 := (Nat.choose_mul (n := p) hj.2).symm
      have hmul2 := (Nat.choose_mul (n := p) (by omega : j ≤ i - 1)).symm
      have hnat : Nat.choose (p + 1 - j) (i - j) * Nat.choose p j =
          Nat.choose p i * Nat.choose i j + Nat.choose p (i - 1) * Nat.choose (i - 1) j := by
        rw [show p + 1 - j = (p - j) + 1 by omega, hi1, Nat.choose_succ_succ, Nat.succ_eq_add_one,
          ← hi1, Nat.add_mul, Nat.mul_comm _ (Nat.choose p j), hmul2,
          Nat.mul_comm _ (Nat.choose p j), hmul1, Nat.add_comm]
      exact_mod_cast hnat
  have hsum_eq :
      (∑ j ∈ Finset.Icc 2 i,
        (-1 : ℤ) ^ j * (Nat.choose (p + 1 - j) (i - j) : ℤ) * (Nat.choose p j : ℤ)) =
      (Nat.choose p i : ℤ) * (∑ j ∈ Finset.Icc 2 i, (-1 : ℤ) ^ j * (Nat.choose i j : ℤ)) +
        (Nat.choose p (i - 1) : ℤ) *
          (∑ j ∈ Finset.Icc 2 i, (-1 : ℤ) ^ j * (Nat.choose (i - 1) j : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [mul_assoc, hterm j hj]; ring
  rw [hsum_eq, alternating_sum_choose_icc_two i i (by omega) le_rfl,
    alternating_sum_choose_icc_two (i - 1) i (by omega) (by omega)]
  have habsorb_nat : Nat.choose p i * i = Nat.choose p (i - 1) * (p - i + 1) := by
    have hcm := Nat.choose_mul (n := p) (k := i) (s := i - 1) (by omega)
    have h1 : i - (i - 1) = 1 := by omega
    have h3 : Nat.choose i (i - 1) = i := by
      simpa [h1] using (Nat.choose_symm (n := i) (k := 1) (by omega))
    rwa [h3, h1, show p - (i - 1) = p - i + 1 by omega, Nat.choose_one_right] at hcm
  have habsorb_int : (Nat.choose p i : ℤ) * (i : ℤ) =
      (Nat.choose p (i - 1) : ℤ) * ((p : ℤ) - (i : ℤ) + 1) := by
    rw [← show ((p - i + 1 : ℕ) : ℤ) = (p : ℤ) - (i : ℤ) + 1 by
      rw [Nat.cast_add, Nat.cast_one, Int.ofNat_sub hip]]
    exact_mod_cast habsorb_nat
  rw [show ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 by omega, mul_sub, mul_one, habsorb_int]; ring


/-! ### 6. Odd-$p$ cyclic-factorization commutativity criterion -/


/-- Let $P$ be a finite $p$-group for an odd prime $p$. If every element of $P$ factors as
$x^a z^b$ ($a, b \in \mathbb{Z}$) for fixed $x, z \in P$, and $P$ admits an automorphism
$\sigma \in \mathrm{Aut}(P)$ with $\sigma(z) = z^{-1}$ and $\sigma(x) = z^{-1} x^{-1} z$, then $P$
is commutative. -/
theorem isMulCommutative_of_zpowers_mul_aut {P : Type*} [Group P] [Finite P] {p : ℕ}
    [Fact p.Prime] (hp : Odd p) (hP : IsPGroup p P) {x z : P}
    (hprod : ∀ g : P, ∃ a b : ℤ, g = x ^ a * z ^ b)
    (σ : MulAut P) (hσz : σ z = z⁻¹) (hσx : σ x = z⁻¹ * x⁻¹ * z) :
    IsMulCommutative P := by
  let L2 : Subgroup P := (⊤ : Subgroup P).lowerCentralSeries 2
  let π : P →* P ⧸ L2 := QuotientGroup.mk' L2
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective L2
  have hQ : IsPGroup p (P ⧸ L2) := hP.of_surjective π hπ_surj
  have hcomm_le_center : commutator (P ⧸ L2) ≤ Subgroup.center (P ⧸ L2) := by
    have hmap : commutator (P ⧸ L2) = (commutator P).map π := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective π hπ_surj]
    rw [hmap, Subgroup.map_le_iff_le_comap]
    intro w hw; rw [Subgroup.mem_comap, Subgroup.mem_center_iff]; intro q
    obtain ⟨g, rfl⟩ := hπ_surj q
    have hmem2 : ⁅w, g⁆ ∈ L2 := by
      rw [show L2 = ⁅(⊤ : Subgroup P).lowerCentralSeries 1, ⊤⁆ from rfl,
        Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.commutator_mem_commutator hw (Subgroup.mem_top g)
    have htriv : π ⁅w, g⁆ = 1 := (QuotientGroup.eq_one_iff ⁅w, g⁆).mpr hmem2
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at htriv; exact htriv.symm
  let xq : P ⧸ L2 := π x; let zq : P ⧸ L2 := π z; let c : P ⧸ L2 := invCommutator xq zq
  have hc_center : c ∈ Subgroup.center (P ⧸ L2) :=
    hcomm_le_center (invCommutator_mem_commutator xq zq)
  let σq : MulAut (P ⧸ L2) := MulAut.mapQuotient L2 σ
  have hσq_z : σq zq = zq⁻¹ := by
    change MulAut.mapQuotient L2 σ (z : P ⧸ L2) = (π z)⁻¹
    rw [MulAut.mapQuotient_mk, hσz, QuotientGroup.mk_inv]; rfl
  have hσq_x : σq xq = rightConj xq⁻¹ zq := by
    change MulAut.mapQuotient L2 σ (x : P ⧸ L2) = rightConj (π x)⁻¹ (π z)
    rw [MulAut.mapQuotient_mk, hσx, rightConj_def]; simp [π]
  have hσq_c_self : σq c = c := by
    have h1 : σq c = zq⁻¹ * xq * zq * xq⁻¹ := by
      change σq.toMonoidHom (invCommutator xq zq) = zq⁻¹ * xq * zq * xq⁻¹
      rw [map_invCommutator]
      change invCommutator (σq xq) (σq zq) = zq⁻¹ * xq * zq * xq⁻¹
      rw [hσq_x, hσq_z, invCommutator_def, rightConj_def]; group
    have h2 : xq * c * xq⁻¹ = zq⁻¹ * xq * zq * xq⁻¹ := by
      simp only [c, invCommutator_def]; group
    have h3 : xq * c * xq⁻¹ = c := by
      rw [Subgroup.mem_center_iff.mp hc_center xq, mul_inv_cancel_right]
    exact h1.trans (h2.symm.trans h3)
  obtain ⟨a, b, hab⟩ := hprod (invCommutator x z)
  have hc_ab : c = xq ^ a * zq ^ b := by
    change invCommutator (π x) (π z) = xq ^ a * zq ^ b
    rw [← map_invCommutator, hab, map_mul, map_zpow, map_zpow]
  have hcomm_xaz : Commute (xq ^ a) zq := by
    have hcz : c * zq = zq * c := (Subgroup.mem_center_iff.mp hc_center zq).symm
    rw [hc_ab] at hcz
    have hzb : zq ^ b * zq = zq * zq ^ b := (Commute.refl zq).zpow_left b
    refine mul_right_cancel (b := zq ^ b) ?_
    calc (xq ^ a * zq) * zq ^ b = (xq ^ a * zq ^ b) * zq := by rw [mul_assoc, ← hzb, ← mul_assoc]
      _ = (zq * xq ^ a) * zq ^ b := by rw [hcz, mul_assoc]
  have hσq_xa : σq (xq ^ a) = (xq ^ a)⁻¹ := by
    rw [map_zpow, hσq_x, ← zpow_rightConj, inv_zpow,
      rightConj_eq_self_iff_commute.mpr hcomm_xaz.inv_left]
  have hσq_c_inv : σq c = c⁻¹ := by
    rw [hc_ab, map_mul, hσq_xa, map_zpow, hσq_z, inv_zpow,
      (hcomm_xaz.zpow_right b).inv_left.inv_right.eq, ← mul_inv_rev]
  have hc_sq : c ^ 2 = 1 := by
    rw [sq, mul_eq_one_iff_eq_inv]; exact hσq_c_self.symm.trans hσq_c_inv
  have hcop2 : p.Coprime 2 :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦
      (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p hdvd).elim
        (fun h1 ↦ Nat.not_prime_one (h1 ▸ Fact.out)) (fun h2 ↦ absurd (h2 ▸ hp) (by decide))
  have hc_one : c = 1 := orderOf_eq_one_iff.mp
    ((hQ.orderOf_coprime hcop2 c).eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hc_sq))
  have hcomm_xz : Commute xq zq := invCommutator_eq_one_iff_commute.mp hc_one
  have hQ_comm : IsMulCommutative (P ⧸ L2) := by
    refine ⟨⟨fun u v ↦ ?_⟩⟩
    obtain ⟨gu, rfl⟩ := hπ_surj u; obtain ⟨gv, rfl⟩ := hπ_surj v
    obtain ⟨a₁, b₁, rfl⟩ := hprod gu; obtain ⟨a₂, b₂, rfl⟩ := hprod gv
    simp only [map_mul, map_zpow]
    have hx1 : Commute (xq ^ a₁) (xq ^ a₂ * zq ^ b₂) :=
      (Commute.zpow_zpow_self xq a₁ a₂).mul_right (hcomm_xz.zpow_left a₁ |>.zpow_right b₂)
    have hz1 : Commute (zq ^ b₁) (xq ^ a₂ * zq ^ b₂) :=
      (hcomm_xz.symm.zpow_left b₁ |>.zpow_right a₂).mul_right (Commute.zpow_zpow_self zq b₁ b₂)
    exact (hx1.mul_left hz1).eq
  have hL1_le_L2 : (⊤ : Subgroup P).lowerCentralSeries 1 ≤ L2 := by
    rw [Subgroup.top_lowerCentralSeries_one]
    exact (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := L2)).mp hQ_comm
  have hL1_eq_L2 : L2 = (⊤ : Subgroup P).lowerCentralSeries 1 :=
    le_antisymm ((⊤ : Subgroup P).lowerCentralSeries_antitone (by decide : 1 ≤ 2)) hL1_le_L2
  have hL_const : ∀ k : ℕ,
      (⊤ : Subgroup P).lowerCentralSeries (k + 1) = (⊤ : Subgroup P).lowerCentralSeries 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Subgroup.lowerCentralSeries_succ, ih]; exact hL1_eq_L2
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hP.isNilpotent
  have hL1_bot : (⊤ : Subgroup P).lowerCentralSeries 1 = ⊥ := by
    cases n with
    | zero =>
      exact le_bot_iff.mp
        (((⊤ : Subgroup P).lowerCentralSeries_antitone (Nat.zero_le 1)).trans hn.le)
    | succ k => rw [← hL_const k, hn]
  exact Subgroup.lowerCentralSeries_one_eq_bot_iff.mp hL1_bot

end Papers.arxiv_2407_10388
