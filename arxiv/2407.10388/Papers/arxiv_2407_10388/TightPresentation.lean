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

public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2407_10388.TightFamily

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Papers.arxiv_2407_10388.Section3
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Universal Property of the Canonical Tight Presentation and Sylow $p$-Subgroup Helpers

Proves the universal property `stringCGroupIso_tightTuple_of_presentation` identifying any
rank-$3$ string C-group satisfying the Section 4 presentation of order $4p^{l_1 + l_2}$ with
`tightTuple p l₁ l₂`, together with Sylow membership, involution conjugation, Schläfli bound, and
rank-$0$/centralizer lemmas needed for Section 4 of Hou, Feng, Leemans, and Qu, *String C-groups
of order $4p^m$* (`arXiv:2407.10388`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `stringCGroupIso_tightTuple_of_presentation`
* `mem_sylow_of_pow_prime_pow_eq_one`, `involution_mul_conj`, `mul_involution_sq`,
  `schlafli_prod_le_two_mul_prime_pow`, `not_mem_center_of_closure_zero_two`,
  `mem_center_of_conjNormal_eq_self`, `rank_eq_zero_iff_eq_bot`, `conjNormal_coe_eq_rightConj`,
  `eq_one_of_eq_inv_of_odd_sylow`, `orderOf_mul_of_involution_repr`.

## Source correspondence

* `main.tex` (`arXiv:2407.10388`):
  * `\label{sec4}` (lines 387–455) and `\label{maintheorem2}` (lines 207–218):
    `stringCGroupIso_tightTuple_of_presentation` and structural eigenspace support lemmas.

## Formalization Notes

* `stringCGroupIso_tightTuple_of_presentation` formalizes the consistent Section 4 relations
  $\rho_1 = x y \rho_2$, $x^{p^{l_2}} = 1$, $y^{p^{l_1}} = 1$.
-/

public section

namespace Papers.arxiv_2407_10388

open PaperLib

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma coprime_two_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : Odd p) : p.Coprime 2 :=
  (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h2 ↦
    absurd ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left
      (Fact.out : p.Prime).ne_one ▸ hp) (by decide)

private lemma orderOf_mul_two_of_sq {G : Type*} [Group G] [Finite G] {g : G} {n : ℕ}
    (hsq : orderOf (g ^ 2) = n) (hne : g ^ n ≠ 1) : orderOf g = 2 * n := by
  have hmul_eq : orderOf g = n * Nat.gcd (orderOf g) 2 := by
    rw [← hsq, orderOf_pow, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  rcases Nat.dvd_prime Nat.prime_two |>.mp (Nat.gcd_dvd_right (orderOf g) 2) with h1 | h2
  · rw [h1, mul_one] at hmul_eq; exact absurd (hmul_eq ▸ pow_orderOf_eq_one g) hne
  · rw [h2, mul_comm] at hmul_eq; exact hmul_eq

private def zpowModHom {G : Type*} [Group G] {m : ℕ} [NeZero m] {a : G} (ha : a ^ m = 1) :
    Multiplicative (ZMod m) →* G where
  toFun i := a ^ (Multiplicative.toAdd i).val
  map_one' := by simp
  map_mul' i j := by
    change a ^ (Multiplicative.toAdd i + Multiplicative.toAdd j).val =
      a ^ (Multiplicative.toAdd i).val * a ^ (Multiplicative.toAdd j).val
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd i).val +
      (Multiplicative.toAdd j).val) m, pow_add, pow_mul, ha, one_pow, one_mul]

private lemma zpowModHom_one {G : Type*} [Group G] {m : ℕ} [NeZero m] {a : G} (ha : a ^ m = 1) :
    zpowModHom ha (Multiplicative.ofAdd (1 : ZMod m)) = a := by
  change a ^ (1 : ZMod m).val = a
  by_cases hm : m = 1
  · subst hm; simp [show a = 1 by simpa using ha]
  · have _ : Fact (1 < m) := ⟨lt_of_le_of_ne (Nat.pos_of_ne_zero (NeZero.ne m)) (Ne.symm hm)⟩
    rw [ZMod.val_one, pow_one]

private lemma conj_zpowModHom {G : Type*} [Group G] {m : ℕ} [NeZero m] {a k : G}
    (ha : a ^ m = 1) (b : Bool) (hk : k * a * k⁻¹ = if b then a⁻¹ else a) (u : ZMod m) :
    k * zpowModHom ha (Multiplicative.ofAdd u) * k⁻¹ =
      zpowModHom ha (Multiplicative.ofAdd (if b then -u else u)) := by
  cases b <;> dsimp at hk ⊢
  · simpa [zpowModHom, hk] using (MulAut.conj k).toMonoidHom.map_pow a u.val
  · have h1 : k * a ^ u.val * k⁻¹ = (k * a * k⁻¹) ^ u.val :=
      (MulAut.conj k).toMonoidHom.map_pow a u.val
    rw [hk, inv_pow] at h1
    change k * a ^ u.val * k⁻¹ = zpowModHom ha (Multiplicative.ofAdd (-u))
    rw [h1, ofAdd_neg, map_inv]; rfl

private def commPairZModHom {G : Type*} [Group G] {m n : ℕ} [NeZero m] [NeZero n]
    {a b : G} (ha : a ^ m = 1) (hb : b ^ n = 1) (hab : Commute a b) :
    Multiplicative (ZMod m × ZMod n) →* G where
  toFun v := zpowModHom ha (Multiplicative.ofAdd (Multiplicative.toAdd v).1) *
    zpowModHom hb (Multiplicative.ofAdd (Multiplicative.toAdd v).2)
  map_one' := by simp [zpowModHom]
  map_mul' u v := by
    rcases u with ⟨u₁, u₂⟩; rcases v with ⟨v₁, v₂⟩
    have h1 : (Multiplicative.ofAdd (u₁ + v₁) : Multiplicative (ZMod m)) =
        Multiplicative.ofAdd u₁ * Multiplicative.ofAdd v₁ := rfl
    have h2 : (Multiplicative.ofAdd (u₂ + v₂) : Multiplicative (ZMod n)) =
        Multiplicative.ofAdd u₂ * Multiplicative.ofAdd v₂ := rfl
    change zpowModHom ha (Multiplicative.ofAdd (u₁ + v₁)) *
        zpowModHom hb (Multiplicative.ofAdd (u₂ + v₂)) = _
    rw [h1, h2, map_mul, map_mul]
    have hc : Commute (zpowModHom hb (Multiplicative.ofAdd u₂))
        (zpowModHom ha (Multiplicative.ofAdd v₁)) := (hab.symm.pow_left _).pow_right _
    calc zpowModHom ha (Multiplicative.ofAdd u₁) * zpowModHom ha (Multiplicative.ofAdd v₁) *
          (zpowModHom hb (Multiplicative.ofAdd u₂) * zpowModHom hb (Multiplicative.ofAdd v₂))
      _ = zpowModHom ha (Multiplicative.ofAdd u₁) *
            (zpowModHom ha (Multiplicative.ofAdd v₁) * zpowModHom hb (Multiplicative.ofAdd u₂)) *
            zpowModHom hb (Multiplicative.ofAdd v₂) := by group
      _ = zpowModHom ha (Multiplicative.ofAdd u₁) *
            (zpowModHom hb (Multiplicative.ofAdd u₂) * zpowModHom ha (Multiplicative.ofAdd v₁)) *
            zpowModHom hb (Multiplicative.ofAdd v₂) := by rw [hc.symm.eq]
      _ = (zpowModHom ha (Multiplicative.ofAdd u₁) * zpowModHom hb (Multiplicative.ofAdd u₂)) *
            (zpowModHom ha (Multiplicative.ofAdd v₁) *
              zpowModHom hb (Multiplicative.ofAdd v₂)) := by group

private lemma commPairZModHom_apply {G : Type*} [Group G] {m n : ℕ} [NeZero m] [NeZero n]
    {a b : G} (ha : a ^ m = 1) (hb : b ^ n = 1) (hab : Commute a b) (u : ZMod m) (w : ZMod n) :
    commPairZModHom ha hb hab (Multiplicative.ofAdd (u, w)) =
      zpowModHom ha (Multiplicative.ofAdd u) * zpowModHom hb (Multiplicative.ofAdd w) := rfl

private lemma conj_commPair_eq {G : Type*} [Group G] {m n : ℕ} [NeZero m] [NeZero n]
    {a b k : G} (ha : a ^ m = 1) (hb : b ^ n = 1) (u : ZMod m) (w : ZMod n) :
    k * (zpowModHom ha (Multiplicative.ofAdd u) * zpowModHom hb (Multiplicative.ofAdd w)) * k⁻¹ =
      (k * zpowModHom ha (Multiplicative.ofAdd u) * k⁻¹) *
        (k * zpowModHom hb (Multiplicative.ofAdd w) * k⁻¹) := by group

/-- Universal property of `tightTuple p l₁ l₂`: any group $(G, \rho)$ generated by
$x, y, \rho_0, \rho_2$ satisfying the Section 4 presentation of order $4p^{l_1 + l_2}$ has
`Group.StringCGroupIso ρ (tightTuple p l₁ l₂)`. -/
theorem stringCGroupIso_tightTuple_of_presentation {G : Type*} [Group G] {p l₁ l₂ : ℕ}
    [Fact p.Prime] {ρ : Fin 3 → G} {x y : G}
    (hx_pow : x ^ (p ^ l₂) = 1) (hy_pow : y ^ (p ^ l₁) = 1)
    (hxy : Commute x y) (h0_sq : ρ 0 ^ 2 = 1) (h2_sq : ρ 2 ^ 2 = 1)
    (h02 : Commute (ρ 0) (ρ 2))
    (hx0 : rightConj x (ρ 0) = x) (hx2 : rightConj x (ρ 2) = x⁻¹)
    (hy0 : rightConj y (ρ 0) = y⁻¹) (hy2 : rightConj y (ρ 2) = y⁻¹)
    (hr1 : ρ 1 = x * y * ρ 2)
    (hgen : Subgroup.closure ({x, y, ρ 0, ρ 2} : Set G) = ⊤)
    (hcard : Nat.card G = 4 * p ^ (l₁ + l₂)) :
    Group.StringCGroupIso ρ (tightTuple p l₁ l₂) := by
  have _ : NeZero (p ^ l₁) := ⟨pow_ne_zero l₁ (Fact.out : p.Prime).ne_zero⟩
  have _ : NeZero (p ^ l₂) := ⟨pow_ne_zero l₂ (Fact.out : p.Prime).ne_zero⟩
  have _ : Finite G := Nat.finite_of_card_ne_zero
    (hcard ▸ mul_ne_zero (by decide) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have _ := finite_tightStringCGroup p l₁ l₂
  let fN := commPairZModHom hx_pow hy_pow hxy
  let fK := commPairZModHom h0_sq h2_sq h02
  have h0_inv : (ρ 0)⁻¹ = ρ 0 := inv_eq_of_mul_eq_one_right (by simpa only [sq] using h0_sq)
  have h2_inv : (ρ 2)⁻¹ = ρ 2 := inv_eq_of_mul_eq_one_right (by simpa only [sq] using h2_sq)
  have hconj_x0 : ρ 0 * x * (ρ 0)⁻¹ = x := by
    calc ρ 0 * x * (ρ 0)⁻¹ = (ρ 0)⁻¹ * x * ρ 0 := by rw [h0_inv]
      _ = rightConj x (ρ 0) := (rightConj_def x (ρ 0)).symm
      _ = x := hx0
  have hconj_x2 : ρ 2 * x * (ρ 2)⁻¹ = x⁻¹ := by
    calc ρ 2 * x * (ρ 2)⁻¹ = (ρ 2)⁻¹ * x * ρ 2 := by rw [h2_inv]
      _ = rightConj x (ρ 2) := (rightConj_def x (ρ 2)).symm
      _ = x⁻¹ := hx2
  have hconj_y0 : ρ 0 * y * (ρ 0)⁻¹ = y⁻¹ := by
    calc ρ 0 * y * (ρ 0)⁻¹ = (ρ 0)⁻¹ * y * ρ 0 := by rw [h0_inv]
      _ = rightConj y (ρ 0) := (rightConj_def y (ρ 0)).symm
      _ = y⁻¹ := hy0
  have hconj_y2 : ρ 2 * y * (ρ 2)⁻¹ = y⁻¹ := by
    calc ρ 2 * y * (ρ 2)⁻¹ = (ρ 2)⁻¹ * y * ρ 2 := by rw [h2_inv]
      _ = rightConj y (ρ 2) := (rightConj_def y (ρ 2)).symm
      _ = y⁻¹ := hy2
  have hx_02 : (ρ 0 * ρ 2) * x * (ρ 0 * ρ 2)⁻¹ = x⁻¹ := by
    calc (ρ 0 * ρ 2) * x * (ρ 0 * ρ 2)⁻¹ = ρ 0 * (ρ 2 * x * (ρ 2)⁻¹) * (ρ 0)⁻¹ := by group
      _ = (ρ 0 * x * (ρ 0)⁻¹)⁻¹ := by rw [hconj_x2]; group
      _ = x⁻¹ := by rw [hconj_x0]
  have hy_02 : (ρ 0 * ρ 2) * y * (ρ 0 * ρ 2)⁻¹ = y := by
    calc (ρ 0 * ρ 2) * y * (ρ 0 * ρ 2)⁻¹ = ρ 0 * (ρ 2 * y * (ρ 2)⁻¹) * (ρ 0)⁻¹ := by group
      _ = (ρ 0 * y * (ρ 0)⁻¹)⁻¹ := by rw [hconj_y2]; group
      _ = y := by rw [hconj_y0, inv_inv]
  have hz0 : ∀ {m : ℕ} [NeZero m] {a : G} (ha : a ^ m = 1),
      zpowModHom ha (Multiplicative.ofAdd (0 : ZMod m)) = 1 := fun ha ↦ by simp [zpowModHom]
  have hcompat : ∀ k : Multiplicative (ZMod 2 × ZMod 2),
      fN.comp (tightAction p l₁ l₂ k).toMonoidHom =
        (MulAut.conj (fK k)).toMonoidHom.comp fN := fun k ↦ by
    apply MonoidHom.ext; intro v
    let k₁ := (Multiplicative.toAdd k).1; let k₂ := (Multiplicative.toAdd k).2
    let a := (Multiplicative.toAdd v).1; let b := (Multiplicative.toAdd v).2
    change fN (tightAction p l₁ l₂ k v) = fK k * fN v * (fK k)⁻¹
    rw [show k = Multiplicative.ofAdd (k₁, k₂) from rfl,
      show v = Multiplicative.ofAdd (a, b) from rfl]
    rcases zmod2_eq_zero_or_one k₁ with hk1 | hk1 <;>
      rcases zmod2_eq_zero_or_one k₂ with hk2 | hk2 <;>
      rw [hk1, hk2, tightAction_apply]
    · simp only [toAdd_ofAdd, add_zero, ↓reduceIte]
      rw [show fK (Multiplicative.ofAdd (0, 0)) = 1 from by
        dsimp [fK]; rw [commPairZModHom_apply, hz0, hz0, mul_one], one_mul, inv_one, mul_one]
    · simp only [toAdd_ofAdd, zero_add, one_ne_zero, ↓reduceIte]
      rw [show fK (Multiplicative.ofAdd (0, 1)) = ρ 2 from by
        dsimp [fK]; rw [commPairZModHom_apply, hz0, zpowModHom_one, one_mul]]
      dsimp [fN]; rw [commPairZModHom_apply, commPairZModHom_apply, conj_commPair_eq hx_pow hy_pow,
        conj_zpowModHom hx_pow true hconj_x2, conj_zpowModHom hy_pow true hconj_y2]; rfl
    · simp only [toAdd_ofAdd, add_zero, one_ne_zero, ↓reduceIte]
      rw [show fK (Multiplicative.ofAdd (1, 0)) = ρ 0 from by
        dsimp [fK]; rw [commPairZModHom_apply, zpowModHom_one, hz0, mul_one]]
      dsimp [fN]; rw [commPairZModHom_apply, commPairZModHom_apply, conj_commPair_eq hx_pow hy_pow,
        conj_zpowModHom hx_pow false hconj_x0, conj_zpowModHom hy_pow true hconj_y0]; rfl
    · simp only [toAdd_ofAdd, one_ne_zero, zmod2_one_add_one, ↓reduceIte]
      rw [show fK (Multiplicative.ofAdd (1, 1)) = ρ 0 * ρ 2 from by
        dsimp [fK]; rw [commPairZModHom_apply, zpowModHom_one, zpowModHom_one]]
      dsimp [fN]; rw [commPairZModHom_apply, commPairZModHom_apply, conj_commPair_eq hx_pow hy_pow,
        conj_zpowModHom hx_pow true hx_02, conj_zpowModHom hy_pow false hy_02]; rfl
  let Φ : TightStringCGroup p l₁ l₂ →* G := SemidirectProduct.lift fN fK hcompat
  have hΦ_x : Φ (tightX p l₁ l₂) = x := by
    rw [tightX_def, SemidirectProduct.lift_inl]; dsimp only [fN]
    rw [commPairZModHom_apply, zpowModHom_one, hz0, mul_one]
  have hΦ_y : Φ (tightY p l₁ l₂) = y := by
    rw [tightY_def, SemidirectProduct.lift_inl]; dsimp only [fN]
    rw [commPairZModHom_apply, hz0, zpowModHom_one, one_mul]
  have hΦ_0 : Φ (tightRho₀ p l₁ l₂) = ρ 0 := by
    rw [tightRho₀_def, SemidirectProduct.lift_inr]; dsimp only [fK]
    rw [commPairZModHom_apply, zpowModHom_one, hz0, mul_one]
  have hΦ_2 : Φ (tightRho₂ p l₁ l₂) = ρ 2 := by
    rw [tightRho₂_def, SemidirectProduct.lift_inr]; dsimp only [fK]
    rw [commPairZModHom_apply, hz0, zpowModHom_one, one_mul]
  have hΦ_1 : Φ (tightRho₁ p l₁ l₂) = ρ 1 := by
    rw [tightRho₁_def, map_mul, map_mul, hΦ_x, hΦ_y, hΦ_2, ← hr1]
  have hsurj : Function.Surjective Φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro g (rfl | rfl | rfl | rfl)
    exacts [⟨tightX p l₁ l₂, hΦ_x⟩, ⟨tightY p l₁ l₂, hΦ_y⟩,
      ⟨tightRho₀ p l₁ l₂, hΦ_0⟩, ⟨tightRho₂ p l₁ l₂, hΦ_2⟩]
  have hbij : Function.Bijective Φ := by
    let _ := Fintype.ofFinite (TightStringCGroup p l₁ l₂); let _ := Fintype.ofFinite G
    refine (Fintype.bijective_iff_surjective_and_card Φ).mpr ⟨hsurj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      natCard_tightStringCGroup, hcard]
  let e := MulEquiv.ofBijective Φ hbij
  rw [Group.stringCGroupIso_iff]; refine ⟨e.symm, fun i ↦ ?_⟩
  fin_cases i <;> dsimp
  · exact e.symm_apply_eq.mpr (by rw [tightTuple_zero]; exact hΦ_0.symm)
  · exact e.symm_apply_eq.mpr (by rw [tightTuple_one]; exact hΦ_1.symm)
  · exact e.symm_apply_eq.mpr (by rw [tightTuple_two]; exact hΦ_2.symm)

/-- Every element of order dividing $p^m$ in a group of order $4p^m$ with normal Sylow
$p$-subgroup $P$ lies in $P$. -/
theorem mem_sylow_of_pow_prime_pow_eq_one {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hp : Odd p) (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G) [(P : Subgroup G).Normal]
    {g : G} (hg : g ^ p ^ m = 1) : g ∈ (P : Subgroup G) := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hcop : p.Coprime 4 := (coprime_two_of_odd_prime hp).pow_right 2
  have hq4 : Nat.card (G ⧸ (P : Subgroup G)) = 4 := by
    rw [← Subgroup.index_eq_card]
    exact sylow_index_eq (hcard.trans (mul_comm 4 (p ^ m))) hcop P
  have hord : orderOf (QuotientGroup.mk' (P : Subgroup G) g) = 1 := Nat.eq_one_of_dvd_coprimes
    (hcop.pow_left m) (orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hg, map_one]))
    (hq4 ▸ orderOf_dvd_natCard _)
  exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp hord)

private lemma not_pow_prime_pow_eq_one_of_not_mem_sylow {G : Type*} [Group G] {p m : ℕ}
    [Fact p.Prime] (hp : Odd p) (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G)
    [(P : Subgroup G).Normal] {g : G} (hgP : g ∉ (P : Subgroup G)) {n : ℕ}
    (hdvd : n ∣ p ^ m) : g ^ n ≠ 1 := fun h1 ↦ by
  obtain ⟨r, hr⟩ := hdvd
  exact hgP (mem_sylow_of_pow_prime_pow_eq_one hp hcard P (by rw [hr, pow_mul, h1, one_pow]))

/-- Conjugation by an involution $k$ moves $k$ to the right across $x y m$. -/
theorem involution_mul_conj {G : Type*} [Group G] {k x y m : G} (hk : k ^ 2 = 1) :
    k * (x * y * m) = rightConj x k * rightConj y k * (k * m) := by
  have hkinv : k⁻¹ = k := inv_eq_of_mul_eq_one_right (by simpa [sq] using hk)
  calc k * (x * y * m) = (k * x * k⁻¹) * (k * y * k⁻¹) * (k * m) := by group
    _ = rightConj x k * rightConj y k * (k * m) := by rw [rightConj_def, rightConj_def, hkinv]

/-- Square of $x y k$ when $k$ is an involution equals $(x y) (x^k y^k)$. -/
theorem mul_involution_sq {G : Type*} [Group G] {x y k : G} (hk : k ^ 2 = 1) :
    (x * y * k) ^ 2 = (x * y) * (rightConj x k * rightConj y k) := by
  have hkinv : k⁻¹ = k := inv_eq_of_mul_eq_one_right (by simpa [sq] using hk)
  rw [sq, ← mul_rightConj, rightConj_def]
  calc (x * y * k) * (x * y * k) = (x * y) * (k * (x * y) * k⁻¹) * (k * k) := by group
    _ = (x * y) * (k⁻¹ * (x * y) * k) := by rw [hkinv, ← sq, hk, mul_one]

private lemma mul_not_mem_sylow_of_eq_ker {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hp : Odd p) {ρ : Fin 3 → G} (hstr : Group.IsStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m)
    (P : Sylow p G) {a b w k : G} (hwP : w ∈ (P : Subgroup G))
    (hkK : k ∈ Subgroup.closure ({ρ 0, ρ 2} : Set G)) (hk1 : k ≠ 1) (hab : a * b = w * k) :
    a * b ∉ (P : Subgroup G) := fun hmemP ↦ by
  have hkP : k ∈ (P : Subgroup G) := by
    have := (P : Subgroup G).mul_mem ((P : Subgroup G).inv_mem hwP) hmemP
    rwa [hab, ← mul_assoc, inv_mul_cancel, one_mul] at this
  have hbot : k ∈ (P : Subgroup G) ⊓ Subgroup.closure {ρ 0, ρ 2} := ⟨hkP, hkK⟩
  rw [(sylow_isComplement'_closure_zero_two hp hstr hcard P).disjoint.eq_bot,
    Subgroup.mem_bot] at hbot
  exact hk1 hbot

private lemma subgroup_card_mul_card_le {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    Nat.card ↥H * Nat.card ↥K ≤ Nat.card G * Nat.card ↥(H ⊓ K) := by
  classical
  let P_map (g : G) (hg : ∃ p : ↥H × ↥K, p.1.1 * p.2.1 = g) : ↥H × ↥K := Classical.choose hg
  let f : ↥H × ↥K → G × ↥(H ⊓ K) := fun p ↦
    let r := P_map (p.1.1 * p.2.1) ⟨p, rfl⟩
    (p.1.1 * p.2.1, ⟨r.1.1⁻¹ * p.1.1, H.mul_mem (H.inv_mem r.1.2) p.1.2, by
      have hr : r.1.1 * r.2.1 = p.1.1 * p.2.1 :=
        Classical.choose_spec (⟨p, rfl⟩ : ∃ q : ↥H × ↥K, q.1.1 * q.2.1 = p.1.1 * p.2.1)
      rw [show r.1.1⁻¹ * p.1.1 = r.2.1 * p.2.1⁻¹ by
        calc r.1.1⁻¹ * p.1.1 = r.1.1⁻¹ * (r.1.1 * r.2.1) * p.2.1⁻¹ := by rw [hr]; group
          _ = r.2.1 * p.2.1⁻¹ := by group]
      exact K.mul_mem r.2.2 (K.inv_mem p.2.2)⟩)
  have hinj : Function.Injective f := fun p₁ p₂ hfeq ↦ by
    have hg : p₁.1.1 * p₁.2.1 = p₂.1.1 * p₂.2.1 := congrArg Prod.fst hfeq
    have h2 : (P_map (p₁.1.1 * p₁.2.1) ⟨p₁, rfl⟩).1.1⁻¹ * p₁.1.1 =
        (P_map (p₂.1.1 * p₂.2.1) ⟨p₂, rfl⟩).1.1⁻¹ * p₂.1.1 := congrArg (fun x ↦ x.2.1) hfeq
    rw [show P_map (p₁.1.1 * p₁.2.1) ⟨p₁, rfl⟩ = P_map (p₂.1.1 * p₂.2.1) ⟨p₂, rfl⟩ by
      simp only [P_map, hg]] at h2
    have hp1 : p₁.1.1 = p₂.1.1 := mul_left_cancel h2
    exact Prod.ext (Subtype.ext hp1) (Subtype.ext (mul_left_cancel (hp1 ▸ hg)))
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective f hinj

/-- Product of Schläfli entries of a rank-$3$ string C-group of order $4p^m$ is at most
$2p^m$. -/
theorem schlafli_prod_le_two_mul_prime_pow {G : Type*} [Group G] {p m : ℕ}
    {ρ : Fin 3 → G} (hstr : Group.IsStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m)
    [Finite G] (h01 : 0 < Group.schlafliType ρ 0) (h12 : 0 < Group.schlafliType ρ 1) :
    Group.schlafliType ρ 0 * Group.schlafliType ρ 1 ≤ 2 * p ^ m := by
  have h01_card : Nat.card ↥(Subgroup.closure ({ρ 0, ρ 1} : Set G)) =
      2 * Group.schlafliType ρ 0 := by
    rw [Group.schlafliType_three_zero]
    exact Group.natCard_closure_pair_involutions (hstr.orderOf_eq_two 0)
      (hstr.orderOf_eq_two 1) (by rwa [← Group.schlafliType_three_zero])
  have h12_card : Nat.card ↥(Subgroup.closure ({ρ 1, ρ 2} : Set G)) =
      2 * Group.schlafliType ρ 1 := by
    rw [Group.schlafliType_three_one]
    exact Group.natCard_closure_pair_involutions (hstr.orderOf_eq_two 1)
      (hstr.orderOf_eq_two 2) (by rwa [← Group.schlafliType_three_one])
  have hinf_card : Nat.card ↥(Subgroup.closure ({ρ 0, ρ 1} : Set G) ⊓
      Subgroup.closure {ρ 1, ρ 2}) = 2 := by
    rw [((Group.isStringCGroup_fin_three_iff hstr.isInvolutionTuple).mp hstr).2.2,
      ← Subgroup.zpowers_eq_closure, Nat.card_zpowers, hstr.orderOf_eq_two 1]
  have hle := subgroup_card_mul_card_le (Subgroup.closure ({ρ 0, ρ 1} : Set G))
    (Subgroup.closure ({ρ 1, ρ 2} : Set G))
  rw [h01_card, h12_card, hinf_card, hcard] at hle; linarith

/-- None of $\rho_0, \rho_2, \rho_0 \rho_2$ can be central in a non-degenerate rank-$3$ string
C-group of order $4p^m$ ($p$ odd prime). -/
theorem not_mem_center_of_closure_zero_two {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hp : Odd p) {ρ : Fin 3 → G} (hρ : Group.IsNondegenerateStringCGroup ρ)
    (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G) {z : G}
    (hz_mem : z ∈ ({ρ 0, ρ 2, ρ 0 * ρ 2} : Set G)) (hz_cent : z ∈ Subgroup.center G) : False := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have _ : Group.FG ↥(P : Subgroup G) := sylow_fg_of_natCard_eq_four_mul_prime_pow hcard P
  have hC := hρ.isStringCGroup
  have hrank := sylow_rank_eq_two_of_fg_of_natCard_eq_four_mul_prime_pow hp hρ hcard P
  have hP_card : Nat.card ↥(P : Subgroup G) = p ^ m := sylow_natCard_eq
    (hcard.trans (mul_comm 4 (p ^ m))) ((coprime_two_of_odd_prime hp).pow_right 2) P
  have hnot_r1_02 : ρ 1 ∉ Subgroup.closure ({ρ 0, ρ 2} : Set G) := fun hr1 ↦ by
    have hinf := hC.parabolicSubgroup_inf {1} {0, 2}
    have hinter : ({1} : Set (Fin 3)) ∩ {0, 2} = ∅ := by ext x; fin_cases x <;> simp
    rw [Group.parabolicSubgroup_singleton, Group.parabolicSubgroup_pair, hinter,
      Group.parabolicSubgroup_empty] at hinf
    exact hC.isInvolutionTuple.ne_one 1 (Subgroup.mem_bot.mp (hinf ▸
      ⟨Subgroup.subset_closure (Set.mem_singleton _), hr1⟩))
  have hz_sq_ne : z ^ 2 = 1 ∧ z ≠ 1 := by
    rcases hz_mem with rfl | rfl | h02
    · exact ⟨hC.isInvolutionTuple.sq_eq_one 0, hC.isInvolutionTuple.ne_one 0⟩
    · exact ⟨hC.isInvolutionTuple.sq_eq_one 2, hC.isInvolutionTuple.ne_one 2⟩
    · rw [Set.mem_singleton_iff] at h02; subst h02
      exact ⟨by rw [(hC.commute (by decide)).mul_pow, hC.isInvolutionTuple.sq_eq_one 0,
        hC.isInvolutionTuple.sq_eq_one 2, one_mul],
        hC.isInvolutionTuple.mul_ne_one_of_ne (by decide)⟩
  let Z : Subgroup G := Subgroup.zpowers z
  have hZ_norm : Z.Normal := ⟨fun _ ⟨k, hk⟩ g ↦ by
    subst hk
    have hc : Commute g (z ^ k) := Commute.zpow_right (Subgroup.mem_center_iff.mp hz_cent g) k
    rw [show g * z ^ k * g⁻¹ = z ^ k by rw [hc.eq, mul_inv_cancel_right]]
    exact Subgroup.zpow_mem_zpowers z k⟩
  have hZ_ord : orderOf z = 2 := orderOf_eq_prime hz_sq_ne.1 hz_sq_ne.2
  have hZ_card : Nat.card ↥Z = 2 := by rw [Nat.card_zpowers, hZ_ord]
  let π := QuotientGroup.mk' Z
  have hQ_card : Nat.card (G ⧸ Z) = 2 * p ^ m := by
    have hmul := Z.card_mul_index; rw [hZ_card, Subgroup.index_eq_card, hcard] at hmul; omega
  have hpi_z : π z = 1 := (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers z)
  have hpi_sq : ∀ i : Fin 3, (π (ρ i)) ^ 2 = 1 := fun i ↦ by
    rw [← map_pow, hC.isInvolutionTuple.sq_eq_one i, map_one]
  have hgen_top : ∀ {a b : G}, (∀ i : Fin 3, π (ρ i) ∈ Subgroup.closure ({π a, π b} : Set _)) →
      Subgroup.closure ({π a, π b} : Set (G ⧸ Z)) = ⊤ := fun hi ↦ by
    rw [eq_top_iff, ← Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective Z),
      ← hC.closure_range_eq_top, MonoidHom.map_closure, Subgroup.closure_le]
    rintro q ⟨g, ⟨i, rfl⟩, rfl⟩; exact hi i
  have hne_of_ne : ∀ {i : Fin 3}, ρ i ≠ z → π (ρ i) ≠ 1 := fun hne h ↦
    (((QuotientGroup.eq_one_iff _).trans
      (Subgroup.mem_zpowers_iff_of_orderOf_eq_two hZ_ord)).mp
      (by rwa [← QuotientGroup.mk'_apply Z])).elim (hC.isInvolutionTuple.ne_one _) hne
  have hquot_gen : ∃ u v : G, (π u) ^ 2 = 1 ∧ (π v) ^ 2 = 1 ∧ π u ≠ 1 ∧ π v ≠ 1 ∧
      Subgroup.closure ({π u, π v} : Set (G ⧸ Z)) = ⊤ := by
    rcases hz_mem with rfl | rfl | h02
    · exact ⟨ρ 1, ρ 2, hpi_sq 1, hpi_sq 2,
        hne_of_ne fun h ↦ absurd (hC.injective h) (by decide),
        hne_of_ne fun h ↦ absurd (hC.injective h) (by decide),
        hgen_top fun i ↦ by
          fin_cases i
          · change π (ρ 0) ∈ _; rw [hpi_z]; exact Subgroup.one_mem _
          · exact Subgroup.subset_closure (by simp)
          · exact Subgroup.subset_closure (by simp)⟩
    · exact ⟨ρ 0, ρ 1, hpi_sq 0, hpi_sq 1,
        hne_of_ne fun h ↦ absurd (hC.injective h) (by decide),
        hne_of_ne fun h ↦ absurd (hC.injective h) (by decide),
        hgen_top fun i ↦ by
          fin_cases i
          · exact Subgroup.subset_closure (by simp)
          · exact Subgroup.subset_closure (by simp)
          · change π (ρ 2) ∈ _; rw [hpi_z]; exact Subgroup.one_mem _⟩
    · rw [Set.mem_singleton_iff] at h02; subst h02
      refine ⟨ρ 0, ρ 1, hpi_sq 0, hpi_sq 1,
        hne_of_ne fun heq ↦ hC.isInvolutionTuple.ne_one 2
          (by simpa using congrArg ((ρ 0) * ·) heq.symm),
        hne_of_ne fun heq ↦ hnot_r1_02 (heq ▸ Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))),
        hgen_top fun i ↦ by
          fin_cases i
          · exact Subgroup.subset_closure (by simp)
          · exact Subgroup.subset_closure (by simp)
          · change π (ρ 2) ∈ _
            have h02' : π (ρ 0) * π (ρ 2) = 1 := by rw [← map_mul, hpi_z]
            rw [show π (ρ 2) = π (ρ 0) by
              rw [← one_mul (π (ρ 2)), ← hpi_sq 0, sq, mul_assoc, h02', mul_one]]
            exact Subgroup.subset_closure (by simp)⟩
  obtain ⟨u, v, hu2, hv2, hu1, hv1, hq_gen⟩ := hquot_gen
  let e := TauCeti.dihedralGroupMulEquiv (by simpa [sq] using hu2) (by simpa [sq] using hv2)
    hu1 hv1 rfl hq_gen
  let n := orderOf (π u * π v)
  have _ : Finite (G ⧸ Z) := Nat.finite_of_card_ne_zero
    (hQ_card ▸ mul_ne_zero (by decide) (pow_ne_zero m (Fact.out : p.Prime).ne_zero))
  have _ : NeZero n := ⟨(orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)).ne'⟩
  let φ : ↥(P : Subgroup G) →* DihedralGroup n :=
    e.symm.toMonoidHom.comp (π.comp (P : Subgroup G).subtype)
  have hPZ : (P : Subgroup G) ⊓ Z = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxP, hxZ⟩
    have hd1 : orderOf (⟨x, hxP⟩ : ↥(P : Subgroup G)) ∣ p ^ m := hP_card ▸ orderOf_dvd_natCard _
    have hd2 : orderOf (⟨x, hxZ⟩ : ↥Z) ∣ 2 := hZ_card ▸ orderOf_dvd_natCard _
    rw [Subgroup.orderOf_mk] at hd1 hd2
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes ((coprime_two_of_odd_prime hp).pow_left m) hd1 hd2))
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]; rintro ⟨x, hxP⟩ hx1
    have hxZ : x ∈ Z := (QuotientGroup.eq_one_iff x).mp (by
      rw [← QuotientGroup.mk'_apply Z x]
      exact e.symm.injective (by change e.symm (π x) = e.symm 1; simpa [φ] using hx1))
    exact Subtype.ext (Subgroup.mem_bot.mp (hPZ ▸ ⟨hxP, hxZ⟩))
  have hφ_rot : φ.range ≤ TauCeti.dihedralRotations n := by
    rintro g ⟨⟨x, hxP⟩, rfl⟩
    cases hg : φ ⟨x, hxP⟩ with
    | r i => exact TauCeti.r_mem_dihedralRotations i
    | sr i =>
      have hx2 : (⟨x, hxP⟩ : ↥(P : Subgroup G)) ^ 2 = 1 :=
        hφ_inj (by rw [map_pow, hg, ← DihedralGroup.orderOf_sr i, pow_orderOf_eq_one, map_one])
      have hx1 : (⟨x, hxP⟩ : ↥(P : Subgroup G)) = 1 := orderOf_eq_one_iff.mp
        (Nat.eq_one_of_dvd_coprimes ((coprime_two_of_odd_prime hp).pow_left m)
          (orderOf_dvd_of_pow_eq_one (hP_card ▸ pow_card_eq_one'))
          (orderOf_dvd_of_pow_eq_one hx2))
      exact absurd (by rw [← hg, hx1, map_one] : DihedralGroup.sr i = 1)
        (TauCeti.dihedralSr_ne_one i)
  have _ : IsCyclic ↥(TauCeti.dihedralRotations n) := TauCeti.isCyclic_dihedralRotations n
  have _ : IsCyclic ↥φ.range := Subgroup.isCyclic_of_le hφ_rot
  have hle1 : Group.rank ↥(P : Subgroup G) ≤ 1 := Group.isCyclic_iff_rank_le_one.mp
    (isCyclic_of_injective φ.rangeRestrict fun _ _ h ↦ hφ_inj (congrArg Subtype.val h))
  omega

/-- An element $k \in \langle \rho_0, \rho_2 \rangle$ acting trivially on $P$ by conjugation lies
in $Z(G)$. -/
theorem mem_center_of_conjNormal_eq_self {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hp : Odd p) {ρ : Fin 3 → G} (hC : Group.IsStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m)
    (P : Sylow p G) [(P : Subgroup G).Normal] {k : G}
    (hkK : k ∈ Subgroup.closure ({ρ 0, ρ 2} : Set G))
    (hfix : ∀ u : ↥(P : Subgroup G), MulAut.conjNormal k u = u) : k ∈ Subgroup.center G := by
  have _ := hC.isKleinFour_closure_zero_two
  have _ := IsKleinFour.isMulCommutative (G := ↥(Subgroup.closure ({ρ 0, ρ 2} : Set G)))
  have hcompl := sylow_isComplement'_closure_zero_two hp hC hcard P
  have hle : (P : Subgroup G) ⊔ Subgroup.closure ({ρ 0, ρ 2} : Set G) ≤
      Subgroup.centralizer ({k} : Set G) := sup_le
    (fun u hu ↦ Subgroup.mem_centralizer_singleton_iff.mpr
      (mul_inv_eq_iff_eq_mul.mp (by
        simpa [MulAut.conjNormal_apply] using congrArg Subtype.val (hfix ⟨u, hu⟩))).symm)
    (fun u hu ↦ Subgroup.mem_centralizer_singleton_iff.mpr (Subtype.ext_iff.mp
      (mul_comm' (⟨u, hu⟩ : ↥(Subgroup.closure ({ρ 0, ρ 2} : Set G))) ⟨k, hkK⟩)))
  rw [hcompl.sup_eq_top] at hle
  rw [Subgroup.mem_center_iff]; intro g
  exact Subgroup.mem_centralizer_singleton_iff.mp (hle (Subgroup.mem_top g))

/-- A subgroup $H$ of a finite $p$-group has rank $0$ if and only if $H = \bot$. -/
theorem rank_eq_zero_iff_eq_bot {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]
    (hP : IsPGroup p P) {H : Subgroup P} [Group.FG ↥H] : Group.rank ↥H = 0 ↔ H = ⊥ := by
  constructor
  · intro hr0
    have hcyc : IsCyclic ↥H := Group.isCyclic_iff_rank_le_one.mpr (by omega)
    have hnsub : ¬ Nontrivial ↥H := fun _ ↦ by
      have := (Group.isCyclic_iff_rank_eq_one (G := ↥H)).mp hcyc; omega
    rw [not_nontrivial_iff_subsingleton] at hnsub
    exact eq_bot_iff.mpr fun x hx ↦
      Subgroup.mem_bot.mpr (congrArg Subtype.val (@Subsingleton.elim ↥H hnsub ⟨x, hx⟩ 1))
  · rintro rfl
    have hsub : Subsingleton ↥(⊥ : Subgroup P) :=
      ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦
        Subtype.ext ((Subgroup.mem_bot.mp hx).trans (Subgroup.mem_bot.mp hy).symm)⟩
    have _ : Subsingleton (↥(⊥ : Subgroup P) ⧸ frattini ↥(⊥ : Subgroup P)) := by
      refine ⟨fun a b ↦ ?_⟩
      induction a using QuotientGroup.induction_on'
      induction b using QuotientGroup.induction_on'
      exact congrArg _ (@Subsingleton.elim _ hsub _ _)
    have hpow := (hP.to_subgroup ⊥).natCard_quotient_frattini_eq_pow_rank
    rw [Nat.card_unique] at hpow
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (hpow.symm.trans (pow_zero p).symm)

/-- Normal conjugation `MulAut.conjNormal k u` by an involution $k$ equals `rightConj u k`. -/
theorem conjNormal_coe_eq_rightConj {G : Type*} [Group G] (P : Subgroup G) [P.Normal]
    {k : G} (hk : k ^ 2 = 1) (u : ↥P) : (MulAut.conjNormal k u : G) = rightConj (u : G) k := by
  rw [MulAut.conjNormal_apply, rightConj_def,
    inv_eq_of_mul_eq_one_right (by simpa only [sq] using hk)]

/-- Any element $w$ of odd-order Sylow $p$-subgroup $P$ satisfying $w = w^{-1}$ equals $1$. -/
theorem eq_one_of_eq_inv_of_odd_sylow {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hp : Odd p) (P : Sylow p G) {w : G} (hwP : w ∈ (P : Subgroup G))
    (hwinv : w = w⁻¹) : w = 1 := by
  have hw_sq : (⟨w, hwP⟩ : ↥(P : Subgroup G)) ^ 2 = 1 :=
    Subtype.ext (by change w ^ 2 = 1; rw [sq, mul_eq_one_iff_eq_inv]; exact hwinv)
  obtain ⟨t, ht⟩ := odd_natCard hp P.isPGroup
  have hcw : (⟨w, hwP⟩ : ↥(P : Subgroup G)) ^ Nat.card ↥(P : Subgroup G) = 1 := pow_card_eq_one'
  rw [ht, pow_add, pow_mul, hw_sq, one_pow, pow_one, one_mul] at hcw
  exact Subtype.ext_iff.mp hcw

private lemma orderOf_involution_mul_of_sq_eq {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hp : Odd p) (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G) [(P : Subgroup G).Normal]
    {a b w : G} (habP : a * b ∉ (P : Subgroup G)) (hwP : w ∈ (P : Subgroup G))
    (hsq : (a * b) ^ 2 = w ^ 2) : orderOf (a * b) = 2 * orderOf w := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hP_card : Nat.card ↥(P : Subgroup G) = p ^ m := sylow_natCard_eq
    (hcard.trans (mul_comm 4 (p ^ m))) ((coprime_two_of_odd_prime hp).pow_right 2) P
  have hw_dvd : orderOf w ∣ p ^ m := by
    have hd := orderOf_dvd_natCard (⟨w, hwP⟩ : ↥(P : Subgroup G))
    rwa [Subgroup.orderOf_mk, hP_card] at hd
  have hsq_ord : orderOf ((a * b) ^ 2) = orderOf w := by
    rw [hsq, orderOf_pow,
      (((coprime_two_of_odd_prime hp).pow_left m).coprime_dvd_left hw_dvd).gcd_eq_one, Nat.div_one]
  exact orderOf_mul_two_of_sq hsq_ord
    (not_pow_prime_pow_eq_one_of_not_mem_sylow hp hcard P habP hw_dvd)

/-- Order formula $o(ab) = 2 o(y)$ when $a b = (x y^{-1}) k$ with $x^k = x^{-1}$, $y^k = y$, and
$1 \neq k \in \langle \rho_0, \rho_2 \rangle$. -/
theorem orderOf_mul_of_involution_repr {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hp : Odd p) {ρ : Fin 3 → G} (hstr : Group.IsStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m)
    (P : Sylow p G) [(P : Subgroup G).Normal] {a b x y k : G}
    (hxP : x ∈ (P : Subgroup G)) (hyP : y ∈ (P : Subgroup G)) (hxy : Commute x y)
    (hkK : k ∈ Subgroup.closure ({ρ 0, ρ 2} : Set G)) (hk1 : k ≠ 1) (hk2 : k ^ 2 = 1)
    (hab : a * b = (x * y⁻¹) * k) (hxk : rightConj x k = x⁻¹) (hyk : rightConj y k = y) :
    orderOf (a * b) = 2 * orderOf y := by
  have hsq : (a * b) ^ 2 = (y⁻¹) ^ 2 := by
    rw [hab, mul_involution_sq hk2, inv_rightConj, hxk, hyk, sq]
    calc x * y⁻¹ * (x⁻¹ * y⁻¹) = x * (y⁻¹ * x⁻¹) * y⁻¹ := by group
      _ = x * (x⁻¹ * y⁻¹) * y⁻¹ := by rw [hxy.inv_left.inv_right.eq]
      _ = y⁻¹ * y⁻¹ := by group
  have habP : a * b ∉ (P : Subgroup G) := mul_not_mem_sylow_of_eq_ker hp hstr hcard P
    ((P : Subgroup G).mul_mem hxP ((P : Subgroup G).inv_mem hyP)) hkK hk1 hab
  rw [orderOf_involution_mul_of_sq_eq hp hcard P habP ((P : Subgroup G).inv_mem hyP) hsq,
    orderOf_inv]

end Papers.arxiv_2407_10388
