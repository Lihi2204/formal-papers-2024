module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, Geetha Venkataraman,
   "Conjugacy classes of completely reducible cube-free solvable p'-subgroups of GL(2, q)",
   arXiv:2409.08571, https://arxiv.org/abs/2409.08571, DOI:
   https://doi.org/10.1142/s0219498825502597. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2409_08571.Imprimitive
public import Papers.arxiv_2409_08571.Primitive
public import Papers.arxiv_2409_08571.Reducible

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Reducible and Imprimitive Conjugacy-Class Representatives

This module formalizes the reducible and imprimitive parts of Section 5 (`misc`, lines 398--425)
of Kumar--Venkataraman (`arXiv:2409.08571`), together with shared arithmetic, center, and
imprimitivity lemmas used by `Representatives`:

- `reducible_rep_monomial_normalizer`: explicit reducible representative in $D(2, q)$ normalized
  by $M(2, q)$.
- `reducible_rep_diag_normalizer_literal_counterexample`: counterexample over $\mathbb{F}_{31}$
  ($m = 15$) showing that a non-Weyl-invariant cyclic Sylow $r$-subgroup of $D(2, q)$ need not
  have a generator $\mathrm{dia}(\lambda_i, \lambda_i^{k_i})$ with $|\lambda_i| = p_i^{\beta_i}$.
- `exists_sharp_generator_of_cyclic_le_diagonalTorus`, `reducible_rep_diag_normalizer_construct`:
  sharp generator form $\mathrm{dia}(u_i, v_i)$ with $\max(|u_i|, |v_i|) = p_i^{\beta_i}$ and
  explicit reducible representative construction for $N_M(H) = D(2, q)$.
- `imprimitive_rep_properties`: structural, semidirect-order, and imprimitivity verification for
  the explicit representatives $L \rtimes \langle \mathrm{dia}(\mu, u \mu^{-1}) a \rangle$ inside
  $M(2, q)$.

## Source correspondence

- `main.tex` (`arXiv:2409.08571`, Section 5, lines 398--425).

## Formalization Notes

- `main.tex:415-417`: assumes each cyclic $P_i \le D(2, q)$ ($i \in \mathcal{I}_2$) has generator
  $\mathrm{dia}(\lambda_i, \lambda_i^{k_i})$ with $|\lambda_i| = p_i^{\beta_i}$, failing at
  $q = 31, m = 15$ (`reducible_rep_diag_normalizer_literal_counterexample`); repaired using
  $\mathrm{dia}(u_i, v_i)$ with $\max(|u_i|, |v_i|) = p_i^{\beta_i}$.
-/

public section

namespace Papers.arxiv_2409_08571

open Matrix MulAction
open scoped Pointwise

/-! ### Shared arithmetic, center, and imprimitivity helpers -/

section SharedHelpers

private lemma coprime_ringChar_of_le_diagonalTorus {F : Type*} [Field F] [Finite F]
    {H : Subgroup (GL (Fin 2) F)} (hHD : H ≤ TauCeti.diagonalTorus F 2) :
    (ringChar F).Coprime (Nat.card H) := by
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Fintype F := Fintype.ofFinite F
  obtain ⟨n, hn⟩ := FiniteField.card F p
  have hp_dvd_F : p ∣ Nat.card F := by
    rw [Nat.card_eq_fintype_card, hn.2]
    exact dvd_pow_self p n.ne_zero
  have hcop1 : p.Coprime (Nat.card F - 1) := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have hq1 : 1 ≤ Nat.card F := Finite.one_lt_card.le
    have h1 : p ∣ 1 := by
      have hs := Nat.dvd_sub hp_dvd_F hdvd
      rwa [Nat.sub_sub_self hq1] at hs
    exact hp.not_dvd_one h1
  have hcardD : Nat.card (TauCeti.diagonalTorus F 2) = (Nat.card F - 1) ^ 2 := by
    rw [← Nat.card_congr (TauCeti.diagonalTorusEquiv F 2).toEquiv, Nat.card_fun,
      Nat.card_units, Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin]
  have hdvdH : Nat.card H ∣ Nat.card (TauCeti.diagonalTorus F 2) :=
    Subgroup.card_dvd_of_le hHD
  exact (hcop1.pow_right 2).coprime_dvd_right (hcardD ▸ hdvdH)

lemma cubefree_mul_of_coprime {a b : ℕ} (ha : Nat.Cubefree a) (hb : Nat.Cubefree b)
    (hcop : a.Coprime b) : Nat.Cubefree (a * b) := by
  have hne : a * b ≠ 0 := mul_ne_zero ha.ne_zero hb.ne_zero
  rw [Nat.cubefree_iff_factorization_le_two hne]
  intro p
  rw [Nat.factorization_mul ha.ne_zero hb.ne_zero, Finsupp.add_apply]
  have ha2 := (Nat.cubefree_iff_factorization_le_two ha.ne_zero).mp ha p
  have hb2 := (Nat.cubefree_iff_factorization_le_two hb.ne_zero).mp hb p
  by_cases hap : a.factorization p = 0
  · rw [hap, zero_add]; exact hb2
  · have hp_dvd_a : p ∣ a := Nat.dvd_of_factorization_pos hap
    have hp : p.Prime := Nat.prime_of_mem_primeFactors
      (Nat.support_factorization a ▸ Finsupp.mem_support_iff.mpr hap)
    have hnot_b : ¬ p ∣ b := fun hpb ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_a hpb)
    rw [Nat.factorization_eq_zero_of_not_dvd hnot_b, add_zero]
    exact ha2

lemma cubefree_of_dvd_four {n : ℕ} (_ : 0 < n) (hn : n ∣ 4) : Nat.Cubefree n := by
  rw [Nat.cubefree_iff]
  intro p hp hp3
  have hp_dvd : p ^ 3 ∣ 4 := hp3.trans hn
  have hle := Nat.le_of_dvd (by decide) hp_dvd
  have h8 : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
  omega

private lemma diag_sup_disjoint_card {F : Type*} [Field F]
    {A B : Subgroup (GL (Fin 2) F)} (hAD : A ≤ TauCeti.diagonalTorus F 2)
    (hBD : B ≤ TauCeti.diagonalTorus F 2) (hdisj : Disjoint A B) :
    Nat.card ↥(A ⊔ B) = Nat.card A * Nat.card B := by
  have _ := isMulCommutative_diagonalTorus F
  let f : ↥A × ↥B →* ↥(A ⊔ B) :=
    { toFun := fun p ↦ ⟨p.1.1 * p.2.1,
        (A ⊔ B).mul_mem (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
      map_one' := Subtype.ext (mul_one 1)
      map_mul' := fun p₁ p₂ ↦ by
        apply Subtype.ext
        have hcomm : p₂.1.1 * p₁.2.1 = p₁.2.1 * p₂.1.1 :=
          congrArg Subtype.val (mul_comm' (⟨p₂.1.1, hAD p₂.1.2⟩ : TauCeti.diagonalTorus F 2)
            ⟨p₁.2.1, hBD p₁.2.2⟩)
        calc (p₁.1.1 * p₂.1.1) * (p₁.2.1 * p₂.2.1)
            = p₁.1.1 * (p₂.1.1 * p₁.2.1) * p₂.2.1 := by group
          _ = p₁.1.1 * (p₁.2.1 * p₂.1.1) * p₂.2.1 := by rw [hcomm]
          _ = (p₁.1.1 * p₁.2.1) * (p₂.1.1 * p₂.2.1) := by group }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨a, b⟩ hab
    have hmul : a.1 * b.1 = 1 := congrArg Subtype.val hab
    have ha_inv : a.1 = b.1⁻¹ := eq_inv_of_mul_eq_one_left hmul
    have hinf : a.1 ∈ A ⊓ B := ⟨a.2, ha_inv ▸ B.inv_mem b.2⟩
    rw [hdisj.eq_bot, Subgroup.mem_bot] at hinf
    have hb1 : b.1 = 1 := by rw [hinf, one_mul] at hmul; exact hmul
    exact Prod.ext (Subtype.ext hinf) (Subtype.ext hb1)
  have hsurj : Function.Surjective f := by
    intro ⟨x, hx⟩
    have hAB_D : A ⊔ B ≤ TauCeti.diagonalTorus F 2 := sup_le hAD hBD
    have hx_top : (⟨x, hx⟩ : ↥(A ⊔ B)) ∈ A.subgroupOf (A ⊔ B) ⊔ B.subgroupOf (A ⊔ B) := by
      have htop : A.subgroupOf (A ⊔ B) ⊔ B.subgroupOf (A ⊔ B) = ⊤ := by
        rw [← Subgroup.map_subtype_inj, Subgroup.map_sup, Subgroup.map_top, Subgroup.range_subtype,
          Subgroup.map_subgroupOf_eq_of_le (le_sup_left : A ≤ A ⊔ B),
          Subgroup.map_subgroupOf_eq_of_le (le_sup_right : B ≤ A ⊔ B)]
      rw [htop]
      exact Subgroup.mem_top _
    have hnorm : (A.subgroupOf (A ⊔ B)).Normal := ⟨fun ⟨a, _⟩ ha ⟨y, _⟩ ↦ by
      rw [Subgroup.mem_subgroupOf] at ha ⊢
      have hm := congrArg Subtype.val
        (mul_comm' (⟨y, hAB_D ‹_›⟩ : TauCeti.diagonalTorus F 2) ⟨a, hAD ha⟩)
      change y * a = a * y at hm
      change y * a * y⁻¹ ∈ A
      rw [hm, mul_inv_cancel_right]
      exact ha⟩
    have hx_mul : (⟨x, hx⟩ : ↥(A ⊔ B)) ∈
        ((A.subgroupOf (A ⊔ B) : Set ↥(A ⊔ B)) * (B.subgroupOf (A ⊔ B) : Set ↥(A ⊔ B))) := by
      rwa [← Subgroup.normal_mul (A.subgroupOf (A ⊔ B)) (B.subgroupOf (A ⊔ B))]
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hx_mul
    exact ⟨(⟨a.1, Subgroup.mem_subgroupOf.mp ha⟩, ⟨b.1, Subgroup.mem_subgroupOf.mp hb⟩),
      Subtype.ext (congrArg Subtype.val hab)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_prod]

lemma disjoint_of_coprime_natCard {G : Type*} [Group G]
    {A B : Subgroup G} (_ : 0 < Nat.card A) (_ : 0 < Nat.card B)
    (hcop : (Nat.card A).Coprime (Nat.card B)) : Disjoint A B := by
  rw [disjoint_iff, eq_bot_iff]
  intro x hx
  have hdA : orderOf x ∣ Nat.card A := by
    simpa [Subgroup.orderOf_mk] using orderOf_dvd_natCard (⟨x, hx.1⟩ : A)
  have hdB : orderOf x ∣ Nat.card B := by
    simpa [Subgroup.orderOf_mk] using orderOf_dvd_natCard (⟨x, hx.2⟩ : B)
  have h1 : orderOf x = 1 := Nat.eq_one_of_dvd_coprimes hcop hdA hdB
  exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp h1)

private lemma disjoint_zpowers_dia_opp_of_odd {F : Type*} [Field F] (a : Fˣ) {b : Fˣ}
    (hb : Odd (orderOf b)) :
    Disjoint (Subgroup.zpowers (dia a a)) (Subgroup.zpowers (dia b b⁻¹)) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro x ⟨hx1, hx2⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx1
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hx2
  rw [dia_zpow, dia_zpow] at hn
  obtain ⟨h0, h1⟩ := dia_inj hn.symm
  have hbinv : b ^ n = (b ^ n)⁻¹ := by
    calc b ^ n = a ^ m := h0.symm
      _ = b⁻¹ ^ n := h1
      _ = (b ^ n)⁻¹ := inv_zpow b n
  have hsq : b ^ ((2 : ℤ) * n) = 1 := by
    rw [two_mul, _root_.zpow_add]
    conv_lhs => rhs; rw [hbinv]
    rw [mul_inv_cancel]
  have hdvd2n : orderOf b ∣ (2 * n).natAbs :=
    Int.ofNat_dvd_left.mp (orderOf_dvd_iff_zpow_eq_one.mpr hsq)
  have hdvd_n : orderOf b ∣ n.natAbs := by
    have hcop2 : (orderOf b).Coprime 2 := hb.coprime_two_right
    have heq : (2 * n).natAbs = 2 * n.natAbs := by omega
    rw [heq] at hdvd2n
    exact hcop2.dvd_of_dvd_mul_left hdvd2n
  have hbn : b ^ n = 1 := orderOf_dvd_iff_zpow_eq_one.mp (Int.ofNat_dvd_left.mpr hdvd_n)
  have ham : a ^ m = 1 := h0.trans hbn
  rw [dia_zpow, ham, dia_one_one]
  exact Subgroup.mem_bot.mpr rfl

private lemma weyl_conj_zpowers_dia_self {F : Type*} [Field F] (u : Fˣ) :
    MulAut.conj (TauCeti.GL2WeylElement F) • Subgroup.zpowers (dia u u) =
      Subgroup.zpowers (dia u u) := by
  change Subgroup.map (MulAut.conj (TauCeti.GL2WeylElement F)).toMonoidHom
    (Subgroup.zpowers (dia u u)) = _
  rw [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    weyl_mul_dia_mul_weyl_inv]

private lemma weyl_conj_zpowers_dia_inv {F : Type*} [Field F] (u : Fˣ) :
    MulAut.conj (TauCeti.GL2WeylElement F) • Subgroup.zpowers (dia u u⁻¹) =
      Subgroup.zpowers (dia u u⁻¹) := by
  change Subgroup.map (MulAut.conj (TauCeti.GL2WeylElement F)).toMonoidHom
    (Subgroup.zpowers (dia u u⁻¹)) = _
  rw [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    weyl_mul_dia_mul_weyl_inv, show dia u⁻¹ u = (dia u u⁻¹)⁻¹ by rw [dia_inv, inv_inv]]
  exact Subgroup.zpowers_inv

lemma natCard_mul_normal_disjoint_sup {G : Type*} [Group G]
    {H L P : Subgroup G} (hPH : P ≤ H) (hnorm : (L.subgroupOf H).Normal)
    (hdisj : Disjoint L P) (hsup : L ⊔ P = H) :
    Nat.card H = Nat.card L * Nat.card P := by
  have hLH : L ≤ H := hsup ▸ le_sup_left
  have _ : (L.subgroupOf H).Normal := hnorm
  have hdisj' : Disjoint (L.subgroupOf H) (P.subgroupOf H) := by
    rw [disjoint_iff, eq_bot_iff]
    rintro ⟨x, hx⟩ ⟨hxL, hxP⟩
    have hxbot : x ∈ L ⊓ P := ⟨Subgroup.mem_subgroupOf.mp hxL, Subgroup.mem_subgroupOf.mp hxP⟩
    rw [hdisj.eq_bot, Subgroup.mem_bot] at hxbot
    exact Subtype.ext hxbot
  have htop : (L.subgroupOf H) ⊔ (P.subgroupOf H) = ⊤ := by
    rw [← Subgroup.map_subtype_inj, Subgroup.map_sup, Subgroup.map_top, Subgroup.range_subtype,
      Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype,
      inf_eq_left.mpr hLH, inf_eq_left.mpr hPH, hsup]
  have hmul : ((L.subgroupOf H : Set H) * (P.subgroupOf H : Set H)) = Set.univ := by
    rw [← Subgroup.normal_mul (L.subgroupOf H) (P.subgroupOf H), htop, Subgroup.coe_top]
  have hcomp := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj' hmul
  rw [← hcomp.card_mul_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLH).toEquiv,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv]

lemma scalar_fin_two_inj {F : Type*} [Field F] :
    Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin 2) : Fˣ → GL (Fin 2) F) := by
  intro a b h
  have h00 := congrArg (fun g : GL (Fin 2) F ↦ (g : Matrix (Fin 2) (Fin 2) F) 0 0) h
  ext
  simpa [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] using h00

lemma mem_center_GL2_iff_scalar {F : Type*} [Field F] {z : GL (Fin 2) F} :
    z ∈ Subgroup.center (GL (Fin 2) F) ↔
      ∃ c : Fˣ, z = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
  constructor
  · intro hz
    let E01 : GL (Fin 2) F := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    have hcomm1 := congrArg Units.val (Subgroup.mem_center_iff.mp hz E01)
    have hcomm2 := congrArg Units.val (Subgroup.mem_center_iff.mp hz (TauCeti.GL2WeylElement F))
    have h10 : z.1 1 0 = 0 := by
      have h00 := congr_fun₂ hcomm1 0 0
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, E01] at h00
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, mul_one] at h00
      linear_combination h00
    have h0011 : z.1 0 0 = z.1 1 1 := by
      have h01 := congr_fun₂ hcomm1 0 1
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, E01] at h01
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, mul_one] at h01
      linear_combination -h01
    have h01 : z.1 0 1 = 0 := by
      have h00 := congr_fun₂ hcomm2 0 0
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        TauCeti.coe_gl2WeylElement, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, one_mul, mul_zero, mul_one, zero_add] at h00
      exact h10 ▸ h00.symm
    have hz00_ne : z.1 0 0 ≠ 0 := by
      intro hz0
      have h1 : (z.1 * z⁻¹.1) 0 0 = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
      rw [Matrix.mul_apply, Fin.sum_univ_two, hz0, h01, zero_mul, zero_mul, add_zero] at h1
      exact zero_ne_one h1
    refine ⟨Units.mk0 (z.1 0 0) hz00_ne, ?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, h01, h10, h0011]
  · rintro ⟨c, rfl⟩
    exact TauCeti.scalar_mem_center c

private lemma dia_mul_weyl_sq_rep {R : Type*} [CommSemiring R] (d₁ d₂ : Rˣ) :
    (dia d₁ d₂ * TauCeti.GL2WeylElement R) ^ 2 =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (d₁ * d₂) := by
  rw [sq]
  have heq : dia d₁ d₂ * TauCeti.GL2WeylElement R * (dia d₁ d₂ * TauCeti.GL2WeylElement R) =
      dia d₁ d₂ * (TauCeti.GL2WeylElement R * dia d₁ d₂ * TauCeti.GL2WeylElement R) := by
    group
  rw [heq, weyl_mul_dia_mul_weyl, dia_mul_dia, mul_comm d₂ d₁, ← dia_self]

lemma isImprimitive_of_sq_scalar_of_irreducible_finite {F : Type*} [Field F]
    {g : GL (Fin 2) F} (hg_fin : IsOfFinOrder g)
    (hg_irr : Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup (Subgroup.zpowers g))
    {c : Fˣ} (hsq : g ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) c) :
    IsImprimitiveGL2Subgroup (Subgroup.zpowers g) := by
  rw [isImprimitiveGL2Subgroup_iff]
  refine ⟨hg_irr, ?_⟩
  let v₁ : Fin 2 → F := ![1, 0]
  let v₂ : Fin 2 → F := g.1.mulVec v₁
  have hv₁0 : v₁ ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  have hord_pos : 0 < orderOf g := hg_fin.orderOf_pos
  have hv₂_not_mem : v₂ ∉ Submodule.span F ({v₁} : Set (Fin 2 → F)) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    apply hg_irr
    refine ⟨v₁, hv₁0, fun k hk ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
    have hmul : ∀ m : ℕ, (g ^ m).1.mulVec v₁ = (a ^ m) • v₁ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
        change a ^ m • v₂ = a ^ (m + 1) • v₁
        rw [← ha, smul_smul, pow_succ', mul_comm]
    have hex_nat : ∃ m : ℕ, g ^ n = g ^ m := by
      let q : ℤ := Int.ediv n (orderOf g)
      let r : ℤ := n % (orderOf g : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
      refine ⟨r.toNat, ?_⟩
      have hn_eq : n = (orderOf g : ℤ) * q + r := (Int.mul_ediv_add_emod n (orderOf g)).symm
      calc g ^ n
          = (g ^ (orderOf g : ℤ)) ^ q * g ^ r := by rw [hn_eq, _root_.zpow_add, _root_.zpow_mul]
        _ = g ^ r := by rw [zpow_natCast, pow_orderOf_eq_one, _root_.one_zpow, one_mul]
        _ = g ^ r.toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg hr0]
    obtain ⟨m, hm⟩ := hex_nat
    exact ⟨a ^ m, by rw [hm, hmul m]⟩
  have hv₂0 : v₂ ≠ 0 := fun h ↦ hv₂_not_mem (h ▸ Submodule.zero_mem _)
  let V₁ := Submodule.span F ({v₁} : Set (Fin 2 → F))
  let V₂ := Submodule.span F ({v₂} : Set (Fin 2 → F))
  have hdim1 : Module.finrank F V₁ = 1 := finrank_span_singleton hv₁0
  have hdim2 : Module.finrank F V₂ = 1 := finrank_span_singleton hv₂0
  have hdisj : Disjoint V₁ V₂ := by
    rw [disjoint_iff, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_inf, Submodule.mem_span_singleton, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨⟨r, rfl⟩, ⟨s, hs⟩⟩
    by_cases hs0 : s = 0
    · simp [hs0] at hs; exact hs.symm
    · exfalso; apply hv₂_not_mem; rw [Submodule.mem_span_singleton]
      exact ⟨s⁻¹ * r, by rw [mul_smul, ← hs, smul_smul, inv_mul_cancel₀ hs0, one_smul]⟩
  have hcompl : IsCompl V₁ V₂ := by
    refine ⟨hdisj, ?_⟩
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have htop := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    rw [hdisj.eq_bot, finrank_bot, add_zero, hdim1, hdim2] at htop
    simpa [Module.finrank_fin_fun] using htop
  refine ⟨V₁, V₂, hdim1, hdim2, hcompl, fun k hk ↦ ?_⟩
  have hmap_span (v : Fin 2 → F) (M : Matrix (Fin 2) (Fin 2) F) :
      Submodule.map (Matrix.mulVecLin M) (Submodule.span F ({v} : Set (Fin 2 → F))) =
        Submodule.span F ({M.mulVec v} : Set (Fin 2 → F)) := by
    rw [Submodule.map_span, Set.image_singleton]; rfl
  have hgV1 : Submodule.map (Matrix.mulVecLin g.1) V₁ = V₂ := hmap_span v₁ g.1
  have hgV2 : Submodule.map (Matrix.mulVecLin g.1) V₂ = V₁ := by
    rw [hmap_span]
    have hgv2 : g.1.mulVec v₂ = (c : F) • v₁ := by
      dsimp [v₂]; rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← sq, hsq]
      ext i; simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, v₁]
    rw [hgv2, Submodule.span_singleton_smul_eq c.isUnit]
  have hpow : ∀ m : ℕ,
      (Submodule.map (Matrix.mulVecLin (g ^ m).1) V₁ = V₁ ∧
        Submodule.map (Matrix.mulVecLin (g ^ m).1) V₂ = V₂) ∨
      (Submodule.map (Matrix.mulVecLin (g ^ m).1) V₁ = V₂ ∧
        Submodule.map (Matrix.mulVecLin (g ^ m).1) V₂ = V₁) := by
    intro m
    induction m with
    | zero => left; simp
    | succ m ih =>
      have hmul (W : Submodule F (Fin 2 → F)) :
          Submodule.map (Matrix.mulVecLin (g ^ (m + 1)).1) W =
            Submodule.map (Matrix.mulVecLin g.1)
              (Submodule.map (Matrix.mulVecLin (g ^ m).1) W) := by
        rw [pow_succ', ← Submodule.map_comp]
        congr 1; ext v i; simp [Units.val_mul]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; rw [hmul V₁, hmul V₂, h1, h2]; exact ⟨hgV1, hgV2⟩
      · left; rw [hmul V₁, hmul V₂, h1, h2]; exact ⟨hgV2, hgV1⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
  let q : ℤ := Int.ediv n (orderOf g)
  let r : ℤ := n % (orderOf g : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
  have hn_eq : n = (orderOf g : ℤ) * q + r := (Int.mul_ediv_add_emod n (orderOf g)).symm
  have heq : g ^ n = g ^ r.toNat := by
    calc g ^ n
        = (g ^ (orderOf g : ℤ)) ^ q * g ^ r := by rw [hn_eq, _root_.zpow_add, _root_.zpow_mul]
      _ = g ^ r := by rw [zpow_natCast, pow_orderOf_eq_one, _root_.one_zpow, one_mul]
      _ = g ^ r.toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg hr0]
  rw [heq]
  exact hpow r.toNat

end SharedHelpers

/-! ### 1. Reducible class representatives (`main.tex:402-417`) -/

section ReducibleRepresentatives

/-- **Section 5 (`main.tex:404-410`), $N_M(H) = M(2, q)$ representatives**:
The subgroup $H = P_0 \sqcup \langle \mathrm{dia}(\lambda_{13}, \lambda_{13}) \rangle \sqcup
\langle \mathrm{dia}(\lambda_{23}, \lambda_{23}^{-1}) \rangle \le D(2, F)$ has cube-free
$p'$-order $|P_0| \cdot |\lambda_{13}| \cdot |\lambda_{23}|$ and is normalized by $M(2, F)$. -/
theorem reducible_rep_monomial_normalizer {F : Type*} [Field F] [Finite F]
    {P₀ : Subgroup (GL (Fin 2) F)}
    (hP₀ : (∃ (l₀ : Fˣ) (β₀ k₀ : ℕ), β₀ ≤ 2 ∧ orderOf l₀ = 2 ^ β₀ ∧
        (k₀ = 1 ∨ k₀ = 2 ^ β₀ - 1) ∧ P₀ = Subgroup.zpowers (dia l₀ (l₀ ^ k₀))) ∨
      ((-1 : Fˣ) ≠ 1 ∧
        P₀ = Subgroup.zpowers (dia (-1 : Fˣ) (-1)) ⊔ Subgroup.zpowers (dia (-1 : Fˣ) 1)))
    {l₁₃ l₂₃ : Fˣ} (ho₁₃ : Odd (orderOf l₁₃)) (ho₂₃ : Odd (orderOf l₂₃))
    (hcube₁₃₂₃ : Nat.Cubefree (orderOf l₁₃ * orderOf l₂₃)) :
    let H := P₀ ⊔ Subgroup.zpowers (dia l₁₃ l₁₃) ⊔ Subgroup.zpowers (dia l₂₃ l₂₃⁻¹)
    H ≤ TauCeti.diagonalTorus F 2 ∧
      Nat.card H = Nat.card P₀ * orderOf l₁₃ * orderOf l₂₃ ∧
      Nat.Cubefree (Nat.card H) ∧ (ringChar F).Coprime (Nat.card H) ∧
      MulAut.conj (TauCeti.GL2WeylElement F) • H = H ∧
      monomialSubgroup F ≤ Subgroup.normalizer (H : Set (GL (Fin 2) F)) := by
  let H₁ : Subgroup (GL (Fin 2) F) :=
    Subgroup.zpowers (dia l₁₃ l₁₃) ⊔ Subgroup.zpowers (dia l₂₃ l₂₃⁻¹)
  let H := P₀ ⊔ Subgroup.zpowers (dia l₁₃ l₁₃) ⊔ Subgroup.zpowers (dia l₂₃ l₂₃⁻¹)
  have hH_eq : H = P₀ ⊔ H₁ := sup_assoc _ _ _
  have hH₁D : H₁ ≤ TauCeti.diagonalTorus F 2 :=
    sup_le (Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _))
      (Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _))
  have hP₀_props : P₀ ≤ TauCeti.diagonalTorus F 2 ∧ IsPGroup 2 P₀ ∧
      Nat.Cubefree (Nat.card P₀) ∧
      MulAut.conj (TauCeti.GL2WeylElement F) • P₀ = P₀ := by
    rcases hP₀ with ⟨l₀, β₀, k₀, hβ₀, ho₀, hk₀, rfl⟩ | ⟨hne1, rfl⟩
    · refine ⟨Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _), ?_, ?_, ?_⟩
      · have hord : orderOf (dia l₀ (l₀ ^ k₀)) = 2 ^ β₀ := by
          rw [orderOf_dia, ho₀]
          have hdvd : orderOf (l₀ ^ k₀) ∣ 2 ^ β₀ :=
            orderOf_dvd_iff_pow_eq_one.mpr (by rw [← pow_mul, mul_comm, pow_mul,
              ← ho₀, pow_orderOf_eq_one, one_pow])
          exact Nat.lcm_eq_left hdvd
        exact IsPGroup.iff_card.mpr ⟨β₀, (Nat.card_zpowers _).trans hord⟩
      · have hcard : Nat.card ↥(Subgroup.zpowers (dia l₀ (l₀ ^ k₀))) = 2 ^ β₀ := by
          rw [Nat.card_zpowers, orderOf_dia, ho₀]
          have hdvd : orderOf (l₀ ^ k₀) ∣ 2 ^ β₀ :=
            orderOf_dvd_iff_pow_eq_one.mpr (by rw [← pow_mul, mul_comm, pow_mul,
              ← ho₀, pow_orderOf_eq_one, one_pow])
          rw [Nat.lcm_eq_left hdvd]
        rw [hcard]
        exact cubefree_of_dvd_four (pow_pos (by decide) β₀)
          (pow_dvd_pow 2 hβ₀ |>.trans (by decide : 2 ^ 2 ∣ 4))
      · change Subgroup.map (MulAut.conj (TauCeti.GL2WeylElement F)).toMonoidHom
          (Subgroup.zpowers (dia l₀ (l₀ ^ k₀))) = _
        rw [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          weyl_mul_dia_mul_weyl_inv]
        rcases hk₀ with rfl | rfl
        · rw [pow_one]
        · have hpow : l₀ ^ (2 ^ β₀ - 1) = l₀⁻¹ := by
            have h1 : 1 ≤ 2 ^ β₀ := Nat.one_le_pow _ _ (by decide)
            apply mul_right_cancel (b := l₀)
            rw [← pow_succ, Nat.sub_add_cancel h1, ← ho₀, pow_orderOf_eq_one, inv_mul_cancel]
          rw [hpow, show dia l₀⁻¹ l₀ = (dia l₀ l₀⁻¹)⁻¹ by rw [dia_inv, inv_inv]]
          exact Subgroup.zpowers_inv
    · have hord1 : orderOf (-1 : Fˣ) = 2 :=
        orderOf_eq_prime (by simp [sq]) hne1
      have hdisj : Disjoint (Subgroup.zpowers (dia (-1 : Fˣ) (-1)))
          (Subgroup.zpowers (dia (-1 : Fˣ) 1)) := by
        rw [disjoint_iff, eq_bot_iff]
        rintro x ⟨hx1, hx2⟩
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx1
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hx2
        rw [dia_zpow, dia_zpow, _root_.one_zpow] at hn
        have hm1 : (-1 : Fˣ) ^ m = 1 := (dia_inj hn).2.symm
        rw [dia_zpow, hm1, dia_one_one]
        exact Subgroup.mem_bot.mpr rfl
      have hcard_p₀ : Nat.card ↥(Subgroup.zpowers (dia (-1 : Fˣ) (-1)) ⊔
          Subgroup.zpowers (dia (-1 : Fˣ) 1)) = 4 := by
        rw [diag_sup_disjoint_card (Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _))
          (Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _)) hdisj,
          Nat.card_zpowers, Nat.card_zpowers, orderOf_dia, orderOf_dia, hord1, orderOf_one,
          Nat.lcm_self, Nat.lcm_one_right]
      refine ⟨sup_le (Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _))
        (Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _)), ?_, ?_, ?_⟩
      · exact IsPGroup.iff_card.mpr ⟨2, hcard_p₀⟩
      · rw [hcard_p₀]; exact cubefree_of_dvd_four (by decide) dvd_rfl
      · rw [Subgroup.smul_sup, weyl_conj_zpowers_dia_self]
        change Subgroup.zpowers (dia (-1 : Fˣ) (-1)) ⊔ Subgroup.map
          (MulAut.conj (TauCeti.GL2WeylElement F)).toMonoidHom
          (Subgroup.zpowers (dia (-1 : Fˣ) 1)) = _
        rw [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          weyl_mul_dia_mul_weyl_inv]
        apply le_antisymm
        · refine sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_)
          have heq : dia (1 : Fˣ) (-1) = dia (-1 : Fˣ) (-1) * dia (-1 : Fˣ) 1 := by
            rw [dia_mul_dia, mul_one, ← neg_eq_neg_one_mul, neg_neg]
          rw [heq]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
            (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
        · refine sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_)
          have heq : dia (-1 : Fˣ) 1 = dia (-1 : Fˣ) (-1) * dia (1 : Fˣ) (-1) := by
            rw [dia_mul_dia, mul_one, ← neg_eq_neg_one_mul, neg_neg]
          rw [heq]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
            (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  obtain ⟨hP₀D, hP₀_2, hP₀_cube, hP₀_weyl⟩ := hP₀_props
  have hHD : H ≤ TauCeti.diagonalTorus F 2 := hH_eq ▸ sup_le hP₀D hH₁D
  have hdisj₁₃₂₃ : Disjoint (Subgroup.zpowers (dia l₁₃ l₁₃))
      (Subgroup.zpowers (dia l₂₃ l₂₃⁻¹)) :=
    disjoint_zpowers_dia_opp_of_odd l₁₃ ho₂₃
  have hcard₁₃ : Nat.card ↥(Subgroup.zpowers (dia l₁₃ l₁₃)) = orderOf l₁₃ := by
    rw [Nat.card_zpowers, orderOf_dia, Nat.lcm_self]
  have hcard₂₃ : Nat.card ↥(Subgroup.zpowers (dia l₂₃ l₂₃⁻¹)) = orderOf l₂₃ := by
    rw [Nat.card_zpowers, orderOf_dia, orderOf_inv, Nat.lcm_self]
  have hcardH₁ : Nat.card H₁ = orderOf l₁₃ * orderOf l₂₃ := by
    rw [diag_sup_disjoint_card (Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _))
      (Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _)) hdisj₁₃₂₃, hcard₁₃, hcard₂₃]
  have hoddH₁ : Odd (Nat.card H₁) := hcardH₁ ▸ ho₁₃.mul ho₂₃
  obtain ⟨k, hk⟩ := hP₀_2.exists_card_eq
  have hcopP₀H₁ : (Nat.card P₀).Coprime (Nat.card H₁) := by
    rw [hk]
    exact hoddH₁.coprime_two_right.symm.pow_left k
  have hdisjP₀H₁ : Disjoint P₀ H₁ :=
    disjoint_of_coprime_natCard Nat.card_pos Nat.card_pos hcopP₀H₁
  have hcardH : Nat.card H = Nat.card P₀ * orderOf l₁₃ * orderOf l₂₃ := by
    rw [hH_eq, diag_sup_disjoint_card hP₀D hH₁D hdisjP₀H₁, hcardH₁, mul_assoc]
  have hcubeH : Nat.Cubefree (Nat.card H) := by
    rw [hcardH, mul_assoc]
    exact cubefree_mul_of_coprime hP₀_cube hcube₁₃₂₃ (hcardH₁ ▸ hcopP₀H₁)
  have hweylH : MulAut.conj (TauCeti.GL2WeylElement F) • H = H := by
    rw [hH_eq, Subgroup.smul_sup, hP₀_weyl, Subgroup.smul_sup, weyl_conj_zpowers_dia_self,
      weyl_conj_zpowers_dia_inv]
  have hnormM : monomialSubgroup F ≤ Subgroup.normalizer (H : Set (GL (Fin 2) F)) := by
    have _ := isMulCommutative_diagonalTorus F
    intro g hg x
    rcases mem_monomialSubgroup_iff.mp hg with hgD | hgW
    · have hcomm (hxD : x ∈ TauCeti.diagonalTorus F 2) : g * x * g⁻¹ = x := by
        have hm := congrArg Subtype.val
          (mul_comm' (⟨g, hgD⟩ : TauCeti.diagonalTorus F 2) ⟨x, hxD⟩)
        change g * x = x * g at hm
        rw [hm, mul_inv_cancel_right]
      constructor
      · intro hx; rwa [hcomm (hHD hx)]
      · intro hx
        have hxD : g * x * g⁻¹ ∈ TauCeti.diagonalTorus F 2 := hHD hx
        have hback : x = g⁻¹ * (g * x * g⁻¹) * g := by group
        have hc := congrArg Subtype.val
          (mul_comm' (⟨g⁻¹, (TauCeti.diagonalTorus F 2).inv_mem hgD⟩ :
            TauCeti.diagonalTorus F 2) ⟨g * x * g⁻¹, hxD⟩)
        change g⁻¹ * (g * x * g⁻¹) = (g * x * g⁻¹) * g⁻¹ at hc
        rw [hc, inv_mul_cancel_right] at hback
        exact hback ▸ hx
    · have ha_fix : ∀ y ∈ H, TauCeti.GL2WeylElement F * y *
          (TauCeti.GL2WeylElement F)⁻¹ ∈ H := by
        intro y hy
        have hmem : MulAut.conj (TauCeti.GL2WeylElement F) y ∈
            MulAut.conj (TauCeti.GL2WeylElement F) • H :=
          Subgroup.smul_mem_pointwise_smul y _ H hy
        rwa [hweylH] at hmem
      have hcomm_d {d y : GL (Fin 2) F} (hd : d ∈ TauCeti.diagonalTorus F 2)
          (hy : y ∈ TauCeti.diagonalTorus F 2) : d * y * d⁻¹ = y := by
        have hm := congrArg Subtype.val
          (mul_comm' (⟨d, hd⟩ : TauCeti.diagonalTorus F 2) ⟨y, hy⟩)
        change d * y = y * d at hm
        rw [hm, mul_inv_cancel_right]
      have hd : g * TauCeti.GL2WeylElement F ∈ TauCeti.diagonalTorus F 2 := hgW
      have hg_eq : g = (g * TauCeti.GL2WeylElement F) * TauCeti.GL2WeylElement F := by
        rw [mul_assoc, TauCeti.gl2WeylElement_mul_self, mul_one]
      constructor
      · intro hx
        have h1 : TauCeti.GL2WeylElement F * x * (TauCeti.GL2WeylElement F)⁻¹ ∈ H := ha_fix x hx
        have h2 : g * x * g⁻¹ = (g * TauCeti.GL2WeylElement F) *
            (TauCeti.GL2WeylElement F * x * (TauCeti.GL2WeylElement F)⁻¹) *
            (g * TauCeti.GL2WeylElement F)⁻¹ := by
          conv_lhs => rw [hg_eq, _root_.mul_inv_rev]
          group
        rw [h2, hcomm_d hd (hHD h1)]
        exact h1
      · intro hx
        have hcomm_inv : (g * TauCeti.GL2WeylElement F)⁻¹ * (g * x * g⁻¹) *
            (g * TauCeti.GL2WeylElement F) = g * x * g⁻¹ := by
          have h := hcomm_d ((TauCeti.diagonalTorus F 2).inv_mem hd) (hHD hx)
          simpa only [inv_inv] using h
        have hx1 : (g * TauCeti.GL2WeylElement F)⁻¹ * (g * x * g⁻¹) *
            (g * TauCeti.GL2WeylElement F) ∈ H := by
          rwa [hcomm_inv]
        have h2 := ha_fix _ hx1
        have heq : TauCeti.GL2WeylElement F *
            ((g * TauCeti.GL2WeylElement F)⁻¹ * (g * x * g⁻¹) *
              (g * TauCeti.GL2WeylElement F)) * (TauCeti.GL2WeylElement F)⁻¹ = x := by
          rw [TauCeti.gl2WeylElement_inv, _root_.mul_inv_rev, TauCeti.gl2WeylElement_inv]
          have hs := TauCeti.gl2WeylElement_mul_self F
          calc TauCeti.GL2WeylElement F * ((TauCeti.GL2WeylElement F * g⁻¹) * (g * x * g⁻¹) *
                (g * TauCeti.GL2WeylElement F)) * TauCeti.GL2WeylElement F
              = (TauCeti.GL2WeylElement F * TauCeti.GL2WeylElement F) * (g⁻¹ * g) * x *
                  (g⁻¹ * g) * (TauCeti.GL2WeylElement F * TauCeti.GL2WeylElement F) := by group
            _ = x := by rw [hs, inv_mul_cancel]; group
        rwa [heq] at h2
  exact ⟨hHD, hcardH, hcubeH, coprime_ringChar_of_le_diagonalTorus hHD, hweylH, hnormM⟩

private lemma zmod31_9_ord : orderOf (⟨9, 7, rfl, rfl⟩ : (ZMod 31)ˣ) = 15 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨Units.ext (by decide), fun m hm hm0 hm1 ↦ ?_⟩
  interval_cases m <;> exact absurd (congrArg Units.val hm1) (by decide)

/-- **Literal Counterexample to Section 5 (`main.tex:415-417`)**:
Over $\mathbb{F}_{31}$ (`ZMod 31`, $m = 15$), let $\omega_{15} = 9 \in \mathbb{F}_{31}^\times$
(order $15$) and $H = \langle \mathrm{dia}(1, \omega_{15}) \rangle \le D(2, 31)$. Then $H$ has
cube-free $31'$-order $15$ and $N_M(H) = D(2, 31)$, yet its Sylow $3$-subgroup
$P_1 = \langle \mathrm{dia}(1, \omega_{15}^5) \rangle \le H$ cannot be generated by
$\mathrm{dia}(\lambda_1, \lambda_1^{k_1})$ with $|\lambda_1| = 3$. -/
theorem reducible_rep_diag_normalizer_literal_counterexample :
    have _ : Fact (Nat.Prime 31) := ⟨by decide⟩
    let ω₁₅ : (ZMod 31)ˣ := ⟨9, 7, rfl, rfl⟩
    let H : Subgroup (GL (Fin 2) (ZMod 31)) := Subgroup.zpowers (dia 1 ω₁₅)
    let P₁ : Subgroup (GL (Fin 2) (ZMod 31)) := Subgroup.zpowers (dia 1 (ω₁₅ ^ 5))
    H ≤ TauCeti.diagonalTorus (ZMod 31) 2 ∧
      Nat.card H = 15 ∧ Nat.Cubefree 15 ∧ (ringChar (ZMod 31)).Coprime 15 ∧
      TauCeti.GL2WeylElement (ZMod 31) ∉ Subgroup.normalizer (H : Set (GL (Fin 2) (ZMod 31))) ∧
      P₁ ≤ H ∧ Nat.card P₁ = 3 ∧
      ¬ ∃ (l₁ : (ZMod 31)ˣ) (k₁ : ℕ),
        orderOf l₁ = 3 ∧ P₁ = Subgroup.zpowers (dia l₁ (l₁ ^ k₁)) := by
  have _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  let ω₁₅ : (ZMod 31)ˣ := ⟨9, 7, rfl, rfl⟩
  let H : Subgroup (GL (Fin 2) (ZMod 31)) := Subgroup.zpowers (dia 1 ω₁₅)
  let P₁ : Subgroup (GL (Fin 2) (ZMod 31)) := Subgroup.zpowers (dia 1 (ω₁₅ ^ 5))
  have hω_ord : orderOf ω₁₅ = 15 := zmod31_9_ord
  have hω5_ord : orderOf (ω₁₅ ^ 5) = 3 := by
    rw [orderOf_pow, hω_ord]
    norm_num
  have hHD : H ≤ TauCeti.diagonalTorus (ZMod 31) 2 :=
    Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus 1 ω₁₅)
  have hcardH : Nat.card H = 15 := by
    rw [Nat.card_zpowers, orderOf_dia, orderOf_one, hω_ord, Nat.lcm_one_left]
  have hcube15 : Nat.Cubefree 15 := by
    rw [Nat.cubefree_iff]
    intro p hp hp3
    have hle := Nat.le_of_dvd (by decide) hp3
    rcases hp.two_le.eq_or_lt with rfl | hgt
    · norm_num at hp3
    · have h27 : 3 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hgt 3
      omega
  have hcop15 : (ringChar (ZMod 31)).Coprime 15 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have ha_not_norm :
      TauCeti.GL2WeylElement (ZMod 31) ∉ Subgroup.normalizer (H : Set (GL (Fin 2) (ZMod 31))) := by
    intro ha
    have hmem : TauCeti.GL2WeylElement (ZMod 31) * dia 1 ω₁₅ *
        (TauCeti.GL2WeylElement (ZMod 31))⁻¹ ∈ H :=
      (Subgroup.mem_normalizer_iff.mp ha (dia 1 ω₁₅)).mp (Subgroup.mem_zpowers _)
    rw [weyl_mul_dia_mul_weyl_inv] at hmem
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [dia_zpow, _root_.one_zpow] at ht
    have hω1 : (1 : (ZMod 31)ˣ) = ω₁₅ := (dia_inj ht).1
    rw [← hω1, orderOf_one] at hω_ord
    omega
  have hP₁H : P₁ ≤ H := by
    rw [Subgroup.zpowers_le]
    change dia (1 ^ 5 : (ZMod 31)ˣ) (ω₁₅ ^ 5) ∈ H
    rw [← dia_pow]
    exact Subgroup.pow_mem H (Subgroup.mem_zpowers _) 5
  have hcardP₁ : Nat.card P₁ = 3 := by
    rw [Nat.card_zpowers, orderOf_dia, orderOf_one, hω5_ord, Nat.lcm_one_left]
  have hno_gen : ¬ ∃ (l₁ : (ZMod 31)ˣ) (k₁ : ℕ),
      orderOf l₁ = 3 ∧ P₁ = Subgroup.zpowers (dia l₁ (l₁ ^ k₁)) := by
    rintro ⟨l₁, k₁, ho₁, heq⟩
    have hmem : dia l₁ (l₁ ^ k₁) ∈ P₁ := heq ▸ Subgroup.mem_zpowers _
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [dia_zpow, _root_.one_zpow] at ht
    have h1 : (1 : (ZMod 31)ˣ) = l₁ := (dia_inj ht).1
    rw [← h1, orderOf_one] at ho₁
    omega
  exact ⟨hHD, hcardH, hcube15, hcop15, ha_not_norm, hP₁H, hcardP₁, hno_gen⟩

/-- **Sharp Repair (`main.tex:415-417`)**: Every cyclic subgroup $P \le D(2, F)$ of prime-power
order $p^\beta$ is generated by $\mathrm{dia}(u, v)$ with $\max(|u|, |v|) = p^\beta$ (and
$u \ne v$ when $P$ is non-central). -/
theorem exists_sharp_generator_of_cyclic_le_diagonalTorus {F : Type*} [Field F]
    {P : Subgroup (GL (Fin 2) F)} (hPD : P ≤ TauCeti.diagonalTorus F 2) (hPcyc : IsCyclic P)
    {p β : ℕ} (hp : p.Prime) (hPcard : Nat.card P = p ^ β) :
    ∃ u v : Fˣ, P = Subgroup.zpowers (dia u v) ∧
      max (orderOf u) (orderOf v) = p ^ β ∧
      (¬ P ≤ Subgroup.center (GL (Fin 2) F) → u ≠ v) := by
  have _ : Finite P := Nat.finite_of_card_ne_zero (hPcard ▸ (pow_pos hp.pos β).ne')
  obtain ⟨⟨g, hgP⟩, hg_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
  have hgo : orderOf g = p ^ β :=
    (Subgroup.orderOf_mk (H := P) g hgP).symm.trans (hg_ord.trans hPcard)
  have hPz : P = Subgroup.zpowers g := by
    symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgP)
    rw [Nat.card_zpowers, hgo, hPcard]
  obtain ⟨u, v, rfl⟩ := mem_diagonalTorus_iff_exists_dia.mp (hPD hgP)
  have hlcm : Nat.lcm (orderOf u) (orderOf v) = p ^ β := by rwa [← orderOf_dia]
  obtain ⟨a, _, hoa⟩ := (Nat.dvd_prime_pow hp).mp (hlcm ▸ Nat.dvd_lcm_left (orderOf u) (orderOf v))
  obtain ⟨b, _, hob⟩ := (Nat.dvd_prime_pow hp).mp (hlcm ▸ Nat.dvd_lcm_right (orderOf u) (orderOf v))
  have hlcm_pow : p ^ max a b = p ^ β := by
    rw [← hlcm, hoa, hob]
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, Nat.lcm_eq_right (pow_dvd_pow p hab)]
    · rw [max_eq_left hba, Nat.lcm_eq_left (pow_dvd_pow p hba)]
  have hmax_ab : max a b = β := Nat.pow_right_injective hp.two_le hlcm_pow
  have hmax_uv : max (orderOf u) (orderOf v) = p ^ β := by
    rw [hoa, hob]
    rcases le_total a b with hab | hba
    · rw [max_eq_right (Nat.pow_le_pow_right hp.pos hab), ← max_eq_right hab, hmax_ab]
    · rw [max_eq_left (Nat.pow_le_pow_right hp.pos hba), ← max_eq_left hba, hmax_ab]
  refine ⟨u, v, hPz, hmax_uv, fun hnot heq ↦ hnot ?_⟩
  rw [hPz, Subgroup.zpowers_le]
  exact dia_mem_center_iff.mpr heq

/-- **Section 5 (`main.tex:417`, repaired construction)**:
The subgroup $H = P_0 \sqcup \langle \mathrm{dia}(\lambda \lambda'', \lambda \lambda'') \rangle
\sqcup \langle \mathrm{dia}(u', v') \rangle \sqcup \langle \mathrm{dia}(\lambda'',
\lambda''^{-1}) \rangle \le D(2, F)$ has cube-free $p'$-order
$|P_0| \cdot |\lambda| \cdot |\lambda''|^2 \cdot |\mathrm{dia}(u', v')|$, and satisfies
$a \notin N(H)$ whenever $\langle \mathrm{dia}(u', v') \rangle$ is not Weyl-invariant. -/
theorem reducible_rep_diag_normalizer_construct {F : Type*} [Field F] [Finite F]
    {P₀ : Subgroup (GL (Fin 2) F)} (hP₀D : P₀ ≤ TauCeti.diagonalTorus F 2)
    (hP₀_2 : IsPGroup 2 P₀) (hP₀_cube : Nat.Cubefree (Nat.card P₀))
    {lam lam'' u' v' : Fˣ}
    (ho_lam : Odd (orderOf lam)) (ho_lam'' : Odd (orderOf lam''))
    (ho_u' : Odd (orderOf u')) (ho_v' : Odd (orderOf v'))
    (hcube_lam : Nat.Cubefree (orderOf lam))
    (hsq_lam'' : Squarefree (orderOf lam''))
    (hcube_uv : Nat.Cubefree (orderOf (dia u' v')))
    (hcop₁₂ : (orderOf lam).Coprime (orderOf (dia u' v')))
    (hcop₁₃ : (orderOf lam).Coprime (orderOf lam''))
    (hcop₂₃ : (orderOf (dia u' v')).Coprime (orderOf lam'')) :
    let H := P₀ ⊔ Subgroup.zpowers (dia (lam * lam'') (lam * lam'')) ⊔
      Subgroup.zpowers (dia u' v') ⊔ Subgroup.zpowers (dia lam'' lam''⁻¹)
    H ≤ TauCeti.diagonalTorus F 2 ∧
      Nat.card H = Nat.card P₀ * orderOf lam * orderOf lam'' ^ 2 * orderOf (dia u' v') ∧
      Nat.Cubefree (Nat.card H) ∧ (ringChar F).Coprime (Nat.card H) ∧
      (MulAut.conj (TauCeti.GL2WeylElement F) • Subgroup.zpowers (dia u' v') ≠
          Subgroup.zpowers (dia u' v') →
        TauCeti.GL2WeylElement F ∉ Subgroup.normalizer (H : Set (GL (Fin 2) F))) := by
  let A₁ := Subgroup.zpowers (dia (lam * lam'') (lam * lam''))
  let A₃ := Subgroup.zpowers (dia lam'' lam''⁻¹)
  let A₂ := Subgroup.zpowers (dia u' v')
  let A₁₃ := A₁ ⊔ A₃
  let A := A₁₃ ⊔ A₂
  let H := P₀ ⊔ A₁ ⊔ A₂ ⊔ A₃
  have hH_eq : H = P₀ ⊔ A := by
    dsimp only [H, A, A₁₃]
    ac_rfl
  have hA₁D : A₁ ≤ TauCeti.diagonalTorus F 2 :=
    Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _)
  have hA₂D : A₂ ≤ TauCeti.diagonalTorus F 2 :=
    Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _)
  have hA₃D : A₃ ≤ TauCeti.diagonalTorus F 2 :=
    Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _)
  have hA₁₃D : A₁₃ ≤ TauCeti.diagonalTorus F 2 := sup_le hA₁D hA₃D
  have hAD : A ≤ TauCeti.diagonalTorus F 2 := sup_le hA₁₃D hA₂D
  have hHD : H ≤ TauCeti.diagonalTorus F 2 := hH_eq ▸ sup_le hP₀D hAD
  have hord_lam : orderOf (lam * lam'') = orderOf lam * orderOf lam'' :=
    (Commute.all lam lam'').orderOf_mul_eq_mul_orderOf_of_coprime hcop₁₃
  have hcardA₁ : Nat.card A₁ = orderOf lam * orderOf lam'' := by
    rw [Nat.card_zpowers, orderOf_dia, Nat.lcm_self, hord_lam]
  have hcardA₃ : Nat.card A₃ = orderOf lam'' := by
    rw [Nat.card_zpowers, orderOf_dia, orderOf_inv, Nat.lcm_self]
  have hcardA₂ : Nat.card A₂ = orderOf (dia u' v') := Nat.card_zpowers _
  have hdisj₁₃ : Disjoint A₁ A₃ := disjoint_zpowers_dia_opp_of_odd (lam * lam'') ho_lam''
  have hcardA₁₃ : Nat.card A₁₃ = orderOf lam * orderOf lam'' ^ 2 := by
    rw [diag_sup_disjoint_card hA₁D hA₃D hdisj₁₃, hcardA₁, hcardA₃, mul_assoc, ← sq]
  have hcop₁₃_₂ : (Nat.card A₁₃).Coprime (Nat.card A₂) := by
    rw [hcardA₁₃, hcardA₂]
    exact hcop₁₂.mul_left (hcop₂₃.symm.pow_left 2)
  have hdisj₁₃_₂ : Disjoint A₁₃ A₂ :=
    disjoint_of_coprime_natCard Nat.card_pos Nat.card_pos hcop₁₃_₂
  have hcardA : Nat.card A = orderOf lam * orderOf lam'' ^ 2 * orderOf (dia u' v') := by
    rw [diag_sup_disjoint_card hA₁₃D hA₂D hdisj₁₃_₂, hcardA₁₃, hcardA₂]
  have hodd_uv : Odd (orderOf (dia u' v')) := by
    rw [orderOf_dia]
    have hodd_mul : Odd (orderOf u' * orderOf v') := ho_u'.mul ho_v'
    have hdvd_mul : Nat.lcm (orderOf u') (orderOf v') ∣ orderOf u' * orderOf v' :=
      Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    exact Nat.not_even_iff_odd.mp fun h2 ↦ (Nat.not_even_iff_odd.mpr hodd_mul)
      (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp h2).trans hdvd_mul))
  have hoddA : Odd (Nat.card A) := by
    rw [hcardA]
    exact ((ho_lam.mul (ho_lam''.pow (n := 2))).mul hodd_uv)
  obtain ⟨k, hk⟩ := hP₀_2.exists_card_eq
  have hcopP₀A : (Nat.card P₀).Coprime (Nat.card A) := by
    rw [hk]
    exact hoddA.coprime_two_right.symm.pow_left k
  have hdisjP₀A : Disjoint P₀ A :=
    disjoint_of_coprime_natCard Nat.card_pos Nat.card_pos hcopP₀A
  have hcardH :
      Nat.card H = Nat.card P₀ * orderOf lam * orderOf lam'' ^ 2 * orderOf (dia u' v') := by
    rw [hH_eq, diag_sup_disjoint_card hP₀D hAD hdisjP₀A, hcardA]
    ring
  have hcube_lam''sq : Nat.Cubefree (orderOf lam'' ^ 2) := by
    have hne : orderOf lam'' ≠ 0 := (orderOf_pos lam'').ne'
    rw [Nat.cubefree_iff_factorization_le_two (pow_ne_zero 2 hne)]
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have h1 : (orderOf lam'').factorization p ≤ 1 := by
      by_cases hap : (orderOf lam'').factorization p = 0
      · omega
      · have hp : p.Prime := Nat.prime_of_mem_primeFactors
          (Nat.support_factorization (orderOf lam'') ▸ Finsupp.mem_support_iff.mpr hap)
        by_contra hgt
        have hp2 : p * p ∣ orderOf lam'' := by
          rw [← sq]
          exact (pow_dvd_pow p (by omega : 2 ≤ (orderOf lam'').factorization p)).trans
            (Nat.ordProj_dvd _ p)
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq_lam'' p hp2))
    omega
  have hcubeA₁₃ : Nat.Cubefree (orderOf lam * orderOf lam'' ^ 2) :=
    cubefree_mul_of_coprime hcube_lam hcube_lam''sq (hcop₁₃.pow_right 2)
  have hcubeA : Nat.Cubefree (Nat.card A) := by
    rw [hcardA]
    exact cubefree_mul_of_coprime hcubeA₁₃ hcube_uv (hcop₁₂.mul_left (hcop₂₃.symm.pow_left 2))
  have hcubeH : Nat.Cubefree (Nat.card H) := by
    rw [hH_eq, diag_sup_disjoint_card hP₀D hAD hdisjP₀A]
    exact cubefree_mul_of_coprime hP₀_cube hcubeA hcopP₀A
  have hnot_norm :
      MulAut.conj (TauCeti.GL2WeylElement F) • A₂ ≠ A₂ →
        TauCeti.GL2WeylElement F ∉ Subgroup.normalizer (H : Set (GL (Fin 2) F)) := by
    intro hne ha
    have hu_in_H : dia u' v' ∈ H :=
      (hH_eq ▸ le_sup_right) ((le_sup_right : A₂ ≤ A) (Subgroup.mem_zpowers _))
    have hconj_in : TauCeti.GL2WeylElement F * dia u' v' *
        (TauCeti.GL2WeylElement F)⁻¹ ∈ H :=
      (Subgroup.mem_normalizer_iff.mp ha (dia u' v')).mp hu_in_H
    rw [weyl_mul_dia_mul_weyl_inv] at hconj_in
    let B := P₀ ⊔ A₁₃
    have hBH : B ≤ H := by
      rw [hH_eq]
      exact sup_le le_sup_left ((le_sup_left : A₁₃ ≤ A).trans le_sup_right)
    have hH_split : A₂ ⊔ B = H := by
      rw [hH_eq]
      dsimp only [B, A]
      ac_rfl
    have _ := isMulCommutative_diagonalTorus F
    have hA₂_norm : (A₂.subgroupOf H).Normal := ⟨fun ⟨x, _⟩ hx ⟨y, hy⟩ ↦ by
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      have hm := congrArg Subtype.val
        (mul_comm' (⟨y, hHD hy⟩ : TauCeti.diagonalTorus F 2) ⟨x, hA₂D hx⟩)
      change y * x = x * y at hm
      change y * x * y⁻¹ ∈ A₂
      rw [hm, mul_inv_cancel_right]
      exact hx⟩
    have hcopB_A₂ : (Nat.card B).Coprime (Nat.card A₂) := by
      have hdisjPB : Disjoint P₀ A₁₃ :=
        disjoint_of_coprime_natCard Nat.card_pos Nat.card_pos (by
          rw [hk, hcardA₁₃]
          exact (ho_lam.mul (ho_lam''.pow (n := 2))).coprime_two_right.symm.pow_left k)
      rw [diag_sup_disjoint_card hP₀D hA₁₃D hdisjPB, hcardA₁₃, hcardA₂]
      have hcop13_2' : (orderOf lam * orderOf lam'' ^ 2).Coprime (orderOf (dia u' v')) := by
        rw [← hcardA₁₃, ← hcardA₂]; exact hcop₁₃_₂
      have hcopP_2' : (Nat.card P₀).Coprime (orderOf (dia u' v')) := by
        rw [hk]; exact hodd_uv.coprime_two_right.symm.pow_left k
      exact hcopP_2'.mul_left hcop13_2'
    have hdisjA₂B : Disjoint A₂ B :=
      disjoint_of_coprime_natCard Nat.card_pos Nat.card_pos hcopB_A₂.symm
    have hq_idx : (A₂.subgroupOf H).index = Nat.card B := by
      have hmul := (A₂.subgroupOf H).card_mul_index
      have hcardH2 := natCard_mul_normal_disjoint_sup
        (show B ≤ H from hH_split ▸ le_sup_right) hA₂_norm hdisjA₂B hH_split
      rw [Subgroup.index_eq_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (show A₂ ≤ H from hH_split ▸ le_sup_left)).toEquiv] at hmul
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul.trans hcardH2)
    let q : H →* (H ⧸ A₂.subgroupOf H) := QuotientGroup.mk' (A₂.subgroupOf H)
    have hvu_pow : (dia v' u') ^ orderOf (dia u' v') = 1 := by
      rw [orderOf_dia, dia_pow, Nat.lcm_comm]
      have h1 : v' ^ Nat.lcm (orderOf v') (orderOf u') = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
      have h2 : u' ^ Nat.lcm (orderOf v') (orderOf u') = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
      rw [h1, h2, dia_one_one]
    have hq_dvd1 : orderOf (q ⟨dia v' u', hconj_in⟩) ∣ Nat.card A₂ := by
      rw [hcardA₂]
      refine orderOf_dvd_iff_pow_eq_one.mpr ?_
      rw [← map_pow, show (⟨dia v' u', hconj_in⟩ : H) ^ orderOf (dia u' v') = 1 from
        Subtype.ext hvu_pow, map_one]
    have hq_dvd2 : orderOf (q ⟨dia v' u', hconj_in⟩) ∣ Nat.card B := by
      rw [← hq_idx, Subgroup.index_eq_card]
      exact orderOf_dvd_natCard _
    have hq1 : q ⟨dia v' u', hconj_in⟩ = 1 :=
      orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcopB_A₂.symm hq_dvd1 hq_dvd2)
    have hmemA₂ : dia v' u' ∈ A₂ :=
      Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hq1)
    have heq_sub : MulAut.conj (TauCeti.GL2WeylElement F) • A₂ = A₂ := by
      have hsub : Subgroup.zpowers (dia v' u') ≤ A₂ := Subgroup.zpowers_le.mpr hmemA₂
      have hcard_eq : Nat.card ↥(Subgroup.zpowers (dia v' u')) = Nat.card A₂ := by
        rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_dia, orderOf_dia, Nat.lcm_comm]
      have hz_eq := Subgroup.eq_of_le_of_card_ge hsub hcard_eq.ge
      change Subgroup.map (MulAut.conj (TauCeti.GL2WeylElement F)).toMonoidHom
        (Subgroup.zpowers (dia u' v')) = A₂
      rwa [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        weyl_mul_dia_mul_weyl_inv]
    exact hne heq_sub
  exact ⟨hHD, hcardH, hcubeH, coprime_ringChar_of_le_diagonalTorus hHD, hnot_norm⟩

end ReducibleRepresentatives

/-! ### 2. Imprimitive class representatives (`main.tex:421-425`) -/

section ImprimitiveRepresentatives

/-- **Section 5 (`main.tex:421-425`), imprimitive representatives**:
Given a Weyl-invariant diagonal subgroup $L \le D(2, F)$ and an element
$g = \mathrm{dia}(\mu, u \mu^{-1}) a$ with $u = 1$ (order $2$) or $u = -1 \ne 1$ and $|L|$ odd
(order $4$), the subgroup $H = L \sqcup \langle g \rangle \le M(2, F)$ satisfies
$L \trianglelefteq H$, $L \cap \langle g \rangle = 1$, $|H| = |L| \cdot |\langle g \rangle|$,
and is imprimitive whenever $L$ is non-central (or when $u = -1$ and $-1$ is a non-square
in $F$). -/
theorem imprimitive_rep_properties {F : Type*} [Field F] [Finite F]
    {L : Subgroup (GL (Fin 2) F)} (hLD : L ≤ TauCeti.diagonalTorus F 2)
    (hLweyl : MulAut.conj (TauCeti.GL2WeylElement F) • L = L)
    (μ u : Fˣ) (hu : u = 1 ∨ (u = -1 ∧ (-1 : Fˣ) ≠ 1 ∧ Odd (Nat.card L))) :
    let g := dia μ (u * μ⁻¹) * TauCeti.GL2WeylElement F
    let P := Subgroup.zpowers g
    let H := L ⊔ P
    H ≤ monomialSubgroup F ∧ (L.subgroupOf H).Normal ∧ Disjoint L P ∧
      Nat.card H = Nat.card L * Nat.card P ∧
      (u = 1 → Nat.card P = 2) ∧
      (u = -1 → (-1 : Fˣ) ≠ 1 → Nat.card P = 4) ∧
      (¬ L ≤ Subgroup.center (GL (Fin 2) F) → IsImprimitiveGL2Subgroup H) ∧
      (u = -1 → (-1 : Fˣ) ≠ 1 → ¬ IsSquare (-1 : F) → IsImprimitiveGL2Subgroup H) := by
  let a := TauCeti.GL2WeylElement F
  let g := dia μ (u * μ⁻¹) * a
  let P := Subgroup.zpowers g
  let H := L ⊔ P
  have hgM : g ∈ monomialSubgroup F :=
    (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F (dia_mem_diagonalTorus _ _))
      (gl2WeylElement_mem_monomialSubgroup F)
  have hHM : H ≤ monomialSubgroup F :=
    sup_le (hLD.trans (diagonalTorus_le_monomialSubgroup F)) (Subgroup.zpowers_le.mpr hgM)
  have hnotD : g ∉ TauCeti.diagonalTorus F 2 := by
    intro hgD
    have haD : a ∈ TauCeti.diagonalTorus F 2 := by
      have heq : a = (dia μ (u * μ⁻¹))⁻¹ * g := (inv_mul_cancel_left _ _).symm
      rw [heq]
      exact (TauCeti.diagonalTorus F 2).mul_mem
        ((TauCeti.diagonalTorus F 2).inv_mem (dia_mem_diagonalTorus _ _)) hgD
    exact gl2WeylElement_notMem_diagonalTorus F haD
  have hsq : g ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
    rw [show g = dia μ (u * μ⁻¹) * a from rfl, dia_mul_weyl_sq_rep]
    congr 1; simp
  have hord2 (hu1 : u = 1) : orderOf g = 2 := by
    refine orderOf_eq_prime (by rw [hsq, hu1, map_one]) fun h1 ↦ ?_
    exact hnotD (h1 ▸ (TauCeti.diagonalTorus F 2).one_mem)
  have hord4 (huneg : u = -1) (hne1 : (-1 : Fˣ) ≠ 1) : orderOf g = 4 := by
    have h4 : g ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, huneg, ← map_pow, neg_one_sq, map_one]
    have hne2 : g ^ 2 ≠ 1 := by
      intro h2
      rw [hsq, huneg] at h2
      exact hne1 (scalar_fin_two_inj (h2.trans (map_one _).symm))
    obtain ⟨j, hj2, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (orderOf_dvd_iff_pow_eq_one.mpr h4 : orderOf g ∣ 2 ^ 2)
    have hgt1 : 1 < j := by
      by_contra hle
      exact hne2 (orderOf_dvd_iff_pow_eq_one.mp
        (by rw [hj, ← pow_one 2]; exact pow_dvd_pow 2 (by omega)))
    rw [hj, show j = 2 by omega]; norm_num
  have hcard2 (hu1 : u = 1) : Nat.card P = 2 := by rw [Nat.card_zpowers, hord2 hu1]
  have hcard4 (huneg : u = -1) (hne1 : (-1 : Fˣ) ≠ 1) : Nat.card P = 4 := by
    rw [Nat.card_zpowers, hord4 huneg hne1]
  have hdisj : Disjoint L P := by
    rcases hu with hu1 | ⟨huneg, hne1, hoddL⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hxL, hxP⟩
      have ho2 : orderOf g = 2 := hord2 hu1
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxP
      have hsq1 : g ^ (2 : ℤ) = 1 := by rw [zpow_two, ← sq, hsq, hu1, map_one]
      rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 : g ^ (k + k) = 1 := by rw [← two_mul, _root_.zpow_mul, hsq1, _root_.one_zpow]
        exact h1 ▸ Subgroup.mem_bot.mpr rfl
      · have hg1 : g ^ (2 * k + 1) = g := by
          rw [_root_.zpow_add, _root_.zpow_mul, hsq1, _root_.one_zpow, one_mul, zpow_one]
        rw [hg1] at hxL
        exact absurd (hLD hxL) hnotD
    · exact disjoint_of_coprime_natCard Nat.card_pos Nat.card_pos
        (by rw [hcard4 huneg hne1]; exact (hoddL.coprime_two_right.pow_right 2))
  have hLnorm : (L.subgroupOf H).Normal := by
    have _ := isMulCommutative_diagonalTorus F
    have haL (x : GL (Fin 2) F) (hx : x ∈ L) : a * x * a⁻¹ ∈ L := by
      have hm : MulAut.conj a x ∈ MulAut.conj a • L := Subgroup.smul_mem_pointwise_smul _ _ L hx
      rwa [hLweyl] at hm
    have hg_norm : g ∈ Subgroup.normalizer (L : Set (GL (Fin 2) F)) := by
      have hconj_g (x : GL (Fin 2) F) (hx : x ∈ L) : g * x * g⁻¹ ∈ L := by
        have hax : a * x * a⁻¹ ∈ L := haL x hx
        have heq : g * x * g⁻¹ = dia μ (u * μ⁻¹) * (a * x * a⁻¹) * (dia μ (u * μ⁻¹))⁻¹ := by
          dsimp only [g]; rw [_root_.mul_inv_rev]; group
        have hcomm := congrArg Subtype.val
          (mul_comm' (⟨dia μ (u * μ⁻¹), dia_mem_diagonalTorus _ _⟩ : TauCeti.diagonalTorus F 2)
            ⟨a * x * a⁻¹, hLD hax⟩)
        change dia μ (u * μ⁻¹) * (a * x * a⁻¹) = (a * x * a⁻¹) * dia μ (u * μ⁻¹) at hcomm
        rw [heq, hcomm, mul_inv_cancel_right]
        exact hax
      rw [Subgroup.mem_normalizer_iff]
      intro x
      refine ⟨hconj_g x, fun hx ↦ ?_⟩
      have hcomm_d : (dia μ (u * μ⁻¹))⁻¹ * (g * x * g⁻¹) * dia μ (u * μ⁻¹) = g * x * g⁻¹ := by
        have hc := congrArg Subtype.val
          (mul_comm' (⟨(dia μ (u * μ⁻¹))⁻¹,
            (TauCeti.diagonalTorus F 2).inv_mem (dia_mem_diagonalTorus _ _)⟩ :
            TauCeti.diagonalTorus F 2) ⟨g * x * g⁻¹, hLD hx⟩)
        change (dia μ (u * μ⁻¹))⁻¹ * (g * x * g⁻¹) =
          (g * x * g⁻¹) * (dia μ (u * μ⁻¹))⁻¹ at hc
        rw [hc, inv_mul_cancel_right]
      have hx_eq : x = a * ((dia μ (u * μ⁻¹))⁻¹ * (g * x * g⁻¹) * dia μ (u * μ⁻¹)) * a⁻¹ := by
        dsimp only [g]
        rw [TauCeti.gl2WeylElement_inv, _root_.mul_inv_rev, TauCeti.gl2WeylElement_inv]
        have hs := TauCeti.gl2WeylElement_mul_self F
        have ha_eq : a = TauCeti.GL2WeylElement F := rfl
        rw [← ha_eq] at hs ⊢
        calc x = (a * a) * ((dia μ (u * μ⁻¹))⁻¹ * dia μ (u * μ⁻¹)) * x *
              ((dia μ (u * μ⁻¹))⁻¹ * dia μ (u * μ⁻¹)) * (a * a) := by
                rw [hs, inv_mul_cancel]; group
          _ = _ := by group
      rw [hx_eq, hcomm_d]
      exact haL _ hx
    have hH_norm : H ≤ Subgroup.normalizer (L : Set (GL (Fin 2) F)) :=
      sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr hg_norm)
    exact ⟨fun ⟨x, _⟩ hx ⟨y, hy⟩ ↦
      Subgroup.mem_subgroupOf.mpr ((Subgroup.mem_normalizer_iff.mp (hH_norm hy) x).mp hx)⟩
  have hcardH : Nat.card H = Nat.card L * Nat.card P :=
    natCard_mul_normal_disjoint_sup le_sup_right hLnorm hdisj rfl
  have himp_noncent (hnc : ¬ L ≤ Subgroup.center (GL (Fin 2) F)) : IsImprimitiveGL2Subgroup H := by
    refine isImprimitiveGL2Subgroup_of_le_monomialSubgroup_of_isIrreducible hHM ?_
    rintro ⟨v, hv0, hv⟩
    rw [IsConcreteLE.not_le_iff_exists] at hnc
    obtain ⟨d, hdL, hdZ⟩ := hnc
    obtain ⟨d₁, d₂, rfl⟩ := mem_diagonalTorus_iff_exists_dia.mp (hLD hdL)
    have hdne : d₁ ≠ d₂ := fun heq ↦ hdZ (dia_mem_center_iff.mpr heq)
    obtain ⟨c, hc⟩ := hv (dia d₁ d₂) (Subgroup.mem_sup_left hdL)
    obtain ⟨c', hc'⟩ := hv g (Subgroup.mem_sup_right (Subgroup.mem_zpowers g))
    have hc0 : (d₁ : F) * v 0 = c * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hc 0
    have hc1 : (d₂ : F) * v 1 = c * v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hc 1
    have hg0 : (μ : F) * v 1 = c' * v 0 := by
      simpa [g, a, TauCeti.coe_gl2WeylElement, Units.val_mul, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hc' 0
    have hg1 : ((u * μ⁻¹ : Fˣ) : F) * v 0 = c' * v 1 := by
      simpa [g, a, TauCeti.coe_gl2WeylElement, Units.val_mul, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hc' 1
    have hv0_ne : v 0 ≠ 0 := fun h0 ↦ hv0 (funext fun i ↦ by
      fin_cases i
      · exact h0
      · have hmu : (μ : F) * v 1 = 0 := by rw [hg0, h0, mul_zero]
        exact (mul_eq_zero.mp hmu).resolve_left μ.ne_zero)
    have hv1_ne : v 1 ≠ 0 := fun h1 ↦ hv0 (funext fun i ↦ by
      fin_cases i
      · have hmu : ((u * μ⁻¹ : Fˣ) : F) * v 0 = 0 := by rw [hg1, h1, mul_zero]
        exact (mul_eq_zero.mp hmu).resolve_left (u * μ⁻¹).ne_zero
      · exact h1)
    exact hdne (Units.ext
      ((mul_right_cancel₀ hv0_ne hc0).trans (mul_right_cancel₀ hv1_ne hc1).symm))
  have himp_nonsq (huneg : u = -1) (_ : (-1 : Fˣ) ≠ 1) (hnsq : ¬ IsSquare (-1 : F)) :
      IsImprimitiveGL2Subgroup H := by
    refine isImprimitiveGL2Subgroup_of_le_monomialSubgroup_of_isIrreducible hHM ?_
    rintro ⟨v, hv0, hv⟩
    obtain ⟨c', hc'⟩ := hv g (Subgroup.mem_sup_right (Subgroup.mem_zpowers g))
    have hg0 : (μ : F) * v 1 = c' * v 0 := by
      simpa [g, a, TauCeti.coe_gl2WeylElement, Units.val_mul, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hc' 0
    have hg1 : ((u * μ⁻¹ : Fˣ) : F) * v 0 = c' * v 1 := by
      simpa [g, a, TauCeti.coe_gl2WeylElement, Units.val_mul, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hc' 1
    have hv0_ne : v 0 ≠ 0 := fun h0 ↦ hv0 (funext fun i ↦ by
      fin_cases i
      · exact h0
      · have hmu : (μ : F) * v 1 = 0 := by rw [hg0, h0, mul_zero]
        exact (mul_eq_zero.mp hmu).resolve_left μ.ne_zero)
    have hv1_ne : v 1 ≠ 0 := fun h1 ↦ hv0_ne (by
      have hmu : ((u * μ⁻¹ : Fˣ) : F) * v 0 = 0 := by rw [hg1, h1, mul_zero]
      exact (mul_eq_zero.mp hmu).resolve_left (u * μ⁻¹).ne_zero)
    have hprod : (c' ^ 2) * (v 0 * v 1) = (-1 : F) * (v 0 * v 1) := by
      calc (c' ^ 2) * (v 0 * v 1)
          = (c' * v 0) * (c' * v 1) := by ring
        _ = ((μ : F) * v 1) * (((u * μ⁻¹ : Fˣ) : F) * v 0) := by rw [← hg0, ← hg1]
        _ = ((μ * (u * μ⁻¹) : Fˣ) : F) * (v 0 * v 1) := by simp only [Units.val_mul]; ring
        _ = (-1 : F) * (v 0 * v 1) := by rw [huneg]; simp
    have hc_sq : c' * c' = -1 := by
      rw [← sq]
      exact mul_right_cancel₀ (mul_ne_zero hv0_ne hv1_ne) hprod
    exact hnsq ⟨c', hc_sq.symm⟩
  exact ⟨hHM, hLnorm, hdisj, hcardH, hord2_card hcard2, hord4_card hcard4,
    himp_noncent, himp_nonsq⟩
where
  hord2_card {P : Subgroup (GL (Fin 2) F)} {u : Fˣ} (h : u = 1 → Nat.card P = 2) :
      u = 1 → Nat.card P = 2 := h
  hord4_card {P : Subgroup (GL (Fin 2) F)} {u : Fˣ}
      (h : u = -1 → (-1 : Fˣ) ≠ 1 → Nat.card P = 4) :
      u = -1 → (-1 : Fˣ) ≠ 1 → Nat.card P = 4 := h

end ImprimitiveRepresentatives

end Papers.arxiv_2409_08571
