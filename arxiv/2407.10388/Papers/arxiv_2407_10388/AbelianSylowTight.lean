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

public import Papers.arxiv_2407_10388.TightPresentation

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Papers.arxiv_2407_10388.Section3

/-!
# Abelian Sylow $p$-Subgroup Implies Tightness and Canonical Form

Proves `isTightStringCGroup_and_exists_tightTuple_of_isMulCommutative`: if a non-degenerate
rank-$3$ string C-group $(G, \rho)$ of order $4p^m$ ($p$ odd prime) has an abelian Sylow
$p$-subgroup $P$, then $(G, \rho)$ is tight and isomorphic up to duality to `tightTuple p l₁ l₂`
($1 \le l_1 \le l_2$, $l_1 + l_2 = m$) via the $B \times D$ or $C \times D$ joint eigenspace
decomposition of $P$ under conjugation by $\rho_0, \rho_2$.

Formalizes the main forward implication of Section 4 (`\label{sec4}`, lines 392–450) of Hou,
Feng, Leemans, and Qu, *String C-groups of order $4p^m$* (`arXiv:2407.10388`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `isTightStringCGroup_and_exists_tightTuple_of_isMulCommutative`.

## Source correspondence

* `main.tex` (`arXiv:2407.10388`):
  * `\label{sec4}` (lines 392–451): eigenspace decomposition $P = A \times B \times C \times D$,
    elimination of $A \neq 1$, rank-$1$ components, and $B \times C$, and classification of
    $B \times D$ and $C \times D$ (`isTightStringCGroup_and_exists_tightTuple_of_isMulCommutative`).

## Formalization Notes

* Uses the consistent Section 4 relations $\rho_1 = x y \rho_2$ ($B \times D$) or
  $\rho_1 = x y \rho_0$ ($C \times D$) with $x^{p^{l_2}} = y^{p^{l_1}} = 1$ ($1 \le l_1 \le l_2$).
-/

public section

namespace Papers.arxiv_2407_10388

open PaperLib

private lemma coprime_two_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : Odd p) : p.Coprime 2 :=
  (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h2 ↦
    absurd ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left
      (Fact.out : p.Prime).ne_one ▸ hp) (by decide)

private lemma closure_pair_normal_of_sylow {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hp : Odd p) {ρ : Fin 3 → G} (hstr : Group.IsStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m)
    (P : Sylow p G) (hcomm : IsMulCommutative ↥(P : Subgroup G))
    {x y : G} (hxP : x ∈ (P : Subgroup G)) (hyP : y ∈ (P : Subgroup G))
    (hx0 : rightConj x (ρ 0) ∈ Subgroup.closure ({x, y} : Set G))
    (hx2 : rightConj x (ρ 2) ∈ Subgroup.closure ({x, y} : Set G))
    (hy0 : rightConj y (ρ 0) ∈ Subgroup.closure ({x, y} : Set G))
    (hy2 : rightConj y (ρ 2) ∈ Subgroup.closure ({x, y} : Set G)) :
    (Subgroup.closure ({x, y} : Set G)).Normal := by
  let H := Subgroup.closure ({x, y} : Set G)
  have hHP : H ≤ (P : Subgroup G) :=
    (Subgroup.closure_le _).mpr (by rintro z (rfl | rfl) <;> assumption)
  have hcomm_uw : ∀ {u w : G}, u ∈ (P : Subgroup G) → w ∈ (P : Subgroup G) →
      u * w * u⁻¹ = w := fun {u w} hu hw ↦ by
    have hc := congrArg Subtype.val (hcomm.is_comm.comm ⟨u, hu⟩ ⟨w, hw⟩)
    dsimp at hc; rw [hc]; group
  have hP_norm : (P : Subgroup G) ≤ Subgroup.normalizer (H : Set G) := fun u hu ↦ by
    rw [Subgroup.mem_normalizer_iff]; intro w; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · rwa [hcomm_uw hu (hHP hw)]
    · rw [← show u⁻¹ * (u * w * u⁻¹) * u⁻¹⁻¹ = w by group]
      rwa [hcomm_uw ((P : Subgroup G).inv_mem hu) (hHP hw)]
  have hinv_norm : ∀ {k : G}, k ^ 2 = 1 → rightConj x k ∈ H → rightConj y k ∈ H →
      k ∈ Subgroup.normalizer (H : Set G) := fun {k} hk hxk hyk ↦ by
    have hkinv : k⁻¹ = k := inv_eq_of_mul_eq_one_right (by simpa [sq] using hk)
    have hconj_eq : ∀ a : G, k * a * k⁻¹ = rightConj a k := fun a ↦ by
      rw [rightConj_def, hkinv]
    have hconj : ∀ w ∈ H, k * w * k⁻¹ ∈ H := fun w hw ↦
      ((Subgroup.closure_le _).mpr (by
        rintro z (hz | hz)
        · rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
            hz, hconj_eq]
          exact hxk
        · rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
            Set.mem_singleton_iff.mp hz, hconj_eq]
          exact hyk) :
        H ≤ H.comap (MulAut.conj k).toMonoidHom) hw
    rw [Subgroup.mem_normalizer_iff]; intro w
    refine ⟨hconj w, fun hw ↦ ?_⟩
    have h2 := hconj (k * w * k⁻¹) hw
    have hkk : k * k = 1 := by rwa [← sq]
    rwa [show k * (k * w * k⁻¹) * k⁻¹ = w by
      calc k * (k * w * k⁻¹) * k⁻¹ = (k * k) * w * (k * k) := by rw [hkinv]; group
        _ = w := by rw [hkk, one_mul, mul_one]] at h2
  have hK_norm : Subgroup.closure ({ρ 0, ρ 2} : Set G) ≤ Subgroup.normalizer (H : Set G) := by
    rw [Subgroup.closure_le]; rintro k (rfl | rfl)
    · exact hinv_norm (hstr.isInvolutionTuple.sq_eq_one 0) hx0 hy0
    · exact hinv_norm (hstr.isInvolutionTuple.sq_eq_one 2) hx2 hy2
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff,
    ← (sylow_isComplement'_closure_zero_two hp hstr hcard P).sup_eq_top]
  exact sup_le hP_norm hK_norm

private lemma extract_sylow_decomp_data {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime] (hp : Odd p)
    {ρ : Fin 3 → G} (hstr : Group.IsStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m)
    (P : Sylow p G) (hcomm : IsMulCommutative ↥(P : Subgroup G))
    {x y k : G} (hxP : x ∈ (P : Subgroup G)) (hyP : y ∈ (P : Subgroup G))
    (hkK : k ∈ Subgroup.closure ({ρ 0, ρ 2} : Set G)) (huk : x * y * k = ρ 1)
    (hdisj : Subgroup.zpowers (⟨x, hxP⟩ : ↥(P : Subgroup G)) ⊓
      Subgroup.zpowers ⟨y, hyP⟩ = ⊥)
    (hH_norm : (Subgroup.closure ({x, y} : Set G)).Normal) :
    Subgroup.closure ({x, y} : Set G) = (P : Subgroup G) ∧
      orderOf x * orderOf y = p ^ m ∧ Commute x y ∧
      k ∈ ({ρ 0, ρ 2, ρ 0 * ρ 2} : Set G) ∧ k ^ 2 = 1 ∧ rightConj (x * y) k = (x * y)⁻¹ := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hcompl := sylow_isComplement'_closure_zero_two hp hstr hcard P
  let K := Subgroup.closure ({ρ 0, ρ 2} : Set G)
  have hP_card : Nat.card ↥(P : Subgroup G) = p ^ m := sylow_natCard_eq
    (hcard.trans (mul_comm 4 (p ^ m))) ((coprime_two_of_odd_prime hp).pow_right 2) P
  have hsup : Subgroup.closure ({x, y} : Set G) ⊔ K = ⊤ := by
    rw [eq_top_iff, ← hstr.closure_range_eq_top, Subgroup.closure_le]
    rintro z ⟨i, rfl⟩; fin_cases i
    · exact Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
    · dsimp; rw [← huk]
      exact Subgroup.mul_mem_sup (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) hkK
    · exact Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
  have hH_le : Subgroup.closure ({x, y} : Set G) ≤ (P : Subgroup G) :=
    (Subgroup.closure_le _).mpr (by rintro z (rfl | rfl) <;> assumption)
  have hHK_inf : Subgroup.closure ({x, y} : Set G) ⊓ K = ⊥ :=
    le_bot_iff.mp (hcompl.disjoint.eq_bot ▸ inf_le_inf_right K hH_le)
  have hH_idx : (Subgroup.closure ({x, y} : Set G)).index = 4 := by
    rw [← Subgroup.relIndex_top_right _, ← hsup, sup_comm, Subgroup.relIndex_sup_right K,
      ← Subgroup.inf_relIndex_right _ K, hHK_inf]
    simpa [Subgroup.relIndex] using hstr.natCard_closure_zero_two
  have hxy_P : Subgroup.closure ({x, y} : Set G) = (P : Subgroup G) := by
    have hmul := (Subgroup.closure ({x, y} : Set G)).card_mul_index
    rw [hH_idx, hcard] at hmul
    exact Subgroup.eq_of_le_of_card_ge hH_le (by rw [hP_card]; omega)
  let x' : ↥(P : Subgroup G) := ⟨x, hxP⟩; let y' : ↥(P : Subgroup G) := ⟨y, hyP⟩
  let f : ↥(Subgroup.zpowers x') × ↥(Subgroup.zpowers y') →* ↥(P : Subgroup G) :=
    { toFun := fun q ↦ q.1.1 * q.2.1
      map_one' := mul_one 1
      map_mul' := fun q₁ q₂ ↦ by
        dsimp; rw [mul_assoc q₁.1.1, ← mul_assoc q₂.1.1, hcomm.is_comm.comm q₂.1.1 q₁.2.1]; group }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]; rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ huv
    dsimp [f] at huv
    have hu_eq : u = v⁻¹ := eq_inv_of_mul_eq_one_left huv
    have hmem : u ∈ Subgroup.zpowers x' ⊓ Subgroup.zpowers y' :=
      ⟨hu, hu_eq ▸ Subgroup.inv_mem _ hv⟩
    rw [hdisj, Subgroup.mem_bot] at hmem
    have hv1 : v = 1 := by rwa [hmem, one_mul] at huv
    exact Prod.ext (Subtype.ext hmem) (Subtype.ext hv1)
  have hf_surj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]; rintro ⟨z, hz⟩ _
    refine Subgroup.closure_induction
      (p := fun w hw ↦ (⟨w, hH_le hw⟩ : ↥(P : Subgroup G)) ∈ f.range)
      (by rintro w (hz | hz)
          · exact ⟨(⟨x', Subgroup.mem_zpowers x'⟩, 1), Subtype.ext (by simp [f, x', hz])⟩
          · exact ⟨(1, ⟨y', Subgroup.mem_zpowers y'⟩),
              Subtype.ext (by simp [f, y', Set.mem_singleton_iff.mp hz])⟩)
      f.range.one_mem (fun _ _ _ _ ↦ f.range.mul_mem) (fun _ _ ↦ f.range.inv_mem)
      (hxy_P.symm ▸ hz)
  have hord_mul : orderOf x * orderOf y = p ^ m := by
    have hc := Nat.card_congr (MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).toEquiv
    rwa [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, Subgroup.orderOf_mk,
      Subgroup.orderOf_mk, hP_card] at hc
  have hk_ne1 : k ≠ 1 := fun hk1 ↦ by
    subst hk1; rw [mul_one] at huk
    have hmemP : ρ 1 ∈ (P : Subgroup G) := huk ▸ (P : Subgroup G).mul_mem hxP hyP
    have hcop := P.isPGroup.orderOf_coprime (coprime_two_of_odd_prime hp) ⟨ρ 1, hmemP⟩
    rw [Subgroup.orderOf_mk, hstr.orderOf_eq_two 1] at hcop; exact absurd hcop (by decide)
  have hk_mem : k ∈ ({ρ 0, ρ 2, ρ 0 * ρ 2} : Set G) := by
    have hcoe : k ∈ ({1, ρ 0, ρ 2, ρ 0 * ρ 2} : Set G) := hstr.coe_closure_zero_two ▸ hkK
    rcases hcoe with rfl | hk0 | hk2 | hk02
    exacts [absurd rfl hk_ne1, Or.inl hk0, Or.inr (Or.inl hk2), Or.inr (Or.inr hk02)]
  have hk_sq : k ^ 2 = 1 := by
    have _ := hstr.isKleinFour_closure_zero_two
    exact Subtype.ext_iff.mp
      (by change (⟨k, hkK⟩ : ↥K) ^ 2 = 1; rw [sq]; exact IsKleinFour.mul_self _)
  have hk_inv : k⁻¹ = k := inv_eq_of_mul_eq_one_right (by simpa [sq] using hk_sq)
  have hrc : rightConj (x * y) k = (x * y)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    calc (x * y) * rightConj (x * y) k = (x * y * k) * (x * y * k) := by
          rw [rightConj_def, hk_inv]; group
      _ = 1 := by rw [huk, ← sq, hstr.isInvolutionTuple.sq_eq_one 1]
  exact ⟨hxy_P, hord_mul, congrArg Subtype.val (hcomm.is_comm.comm x' y'), hk_mem, hk_sq, hrc⟩

private lemma orderOf_mul_eq_lcm_of_disjoint {G : Type*} [Group G] {x y : G} (hxy : Commute x y)
    (hdisj : Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥) :
    orderOf (x * y) = Nat.lcm (orderOf x) (orderOf y) := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (Nat.lcm_dvd ?_ ?_)
  · rw [hxy.mul_pow, orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _),
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _), one_mul]
  · have hk : x ^ orderOf (x * y) * y ^ orderOf (x * y) = 1 := by
      rw [← hxy.mul_pow, pow_orderOf_eq_one]
    exact orderOf_dvd_of_pow_eq_one (Subgroup.mem_bot.mp (hdisj ▸ ⟨Subgroup.npow_mem_zpowers x _,
      (eq_inv_of_mul_eq_one_left hk) ▸ Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers y _)⟩))
  · have hk : x ^ orderOf (x * y) * y ^ orderOf (x * y) = 1 := by
      rw [← hxy.mul_pow, pow_orderOf_eq_one]
    exact orderOf_dvd_of_pow_eq_one (Subgroup.mem_bot.mp (hdisj ▸
      ⟨(eq_inv_of_mul_eq_one_right hk) ▸ Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers x _),
        Subgroup.npow_mem_zpowers y _⟩))

private lemma zpowers_inf_bot_of_sub {G : Type*} [Group G] {P : Subgroup G}
    {E₁ E₂ : Subgroup ↥P} (hinf : E₁ ⊓ E₂ = ⊥) {x y : G} (hxP : x ∈ P) (hyP : y ∈ P)
    (hx : (⟨x, hxP⟩ : ↥P) ∈ E₁) (hy : (⟨y, hyP⟩ : ↥P) ∈ E₂) :
    Subgroup.zpowers (⟨x, hxP⟩ : ↥P) ⊓ Subgroup.zpowers ⟨y, hyP⟩ = ⊥ :=
  le_bot_iff.mp (hinf ▸ inf_le_inf (Subgroup.zpowers_le.mpr hx) (Subgroup.zpowers_le.mpr hy))

private lemma isTight_and_iso_of_BD {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime] (hp : Odd p)
    {ρ : Fin 3 → G} (hstr : Group.IsStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m)
    (P : Sylow p G) [(P : Subgroup G).Normal] (hcomm : IsMulCommutative ↥(P : Subgroup G))
    {x y k : G} (hxP : x ∈ (P : Subgroup G)) (hyP : y ∈ (P : Subgroup G))
    (hx_ne : x ≠ 1) (hy_ne : y ≠ 1) (hkK : k ∈ Subgroup.closure ({ρ 0, ρ 2} : Set G))
    (huk : x * y * k = ρ 1)
    (hdisj : Subgroup.zpowers (⟨x, hxP⟩ : ↥(P : Subgroup G)) ⊓
      Subgroup.zpowers ⟨y, hyP⟩ = ⊥)
    (hx0 : rightConj x (ρ 0) = x) (hx2 : rightConj x (ρ 2) = x⁻¹)
    (hy0 : rightConj y (ρ 0) = y⁻¹) (hy2 : rightConj y (ρ 2) = y⁻¹) :
    Group.IsTightStringCGroup ρ ∧
      ∃ l₁ l₂ : ℕ, 1 ≤ l₁ ∧ l₁ ≤ l₂ ∧ l₁ + l₂ = m ∧
        Group.StringCGroupIso ρ (tightTuple p l₁ l₂) ∧
        ∃ x₀ y₀ : G, x₀ ∈ (P : Subgroup G) ∧ y₀ ∈ (P : Subgroup G) ∧
          x₀ ^ (p ^ l₂) = 1 ∧ y₀ ^ (p ^ l₁) = 1 ∧ Commute x₀ y₀ ∧
          (P : Subgroup G) = Subgroup.closure {x₀, y₀} ∧
          rightConj x₀ (ρ 0) = x₀ ∧ rightConj x₀ (ρ 2) = x₀⁻¹ ∧
          rightConj y₀ (ρ 0) = y₀⁻¹ ∧ rightConj y₀ (ρ 2) = y₀⁻¹ ∧
          ρ 1 = x₀ * y₀ * ρ 2 := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hH_norm := closure_pair_normal_of_sylow hp hstr hcard P hcomm hxP hyP
    (by rw [hx0]; exact Subgroup.subset_closure (by simp))
    (by rw [hx2]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
    (by rw [hy0]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
    (by rw [hy2]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
  obtain ⟨hxy_P, hord_mul, hcomm_xy, hk_mem, -, hrc⟩ :=
    extract_sylow_decomp_data hp hstr hcard P hcomm hxP hyP hkK huk hdisj hH_norm
  have hk_eq_r2 : k = ρ 2 := by
    rcases hk_mem with rfl | rfl | h02
    · have h1 : rightConj (x * y) (ρ 0) = x * y⁻¹ := by rw [mul_rightConj, hx0, hy0]
      rw [hrc, mul_inv_rev, hcomm_xy.symm.inv_left.inv_right.eq] at h1
      exact absurd (eq_one_of_eq_inv_of_odd_sylow hp P hxP
        (Eq.symm (by simpa [mul_assoc] using congrArg (· * y) h1))) hx_ne
    · rfl
    · rw [Set.mem_singleton_iff] at h02; subst h02
      have h1 : rightConj (x * y) (ρ 0 * ρ 2) = x⁻¹ * y := by
        rw [← rightConj_rightConj, mul_rightConj, hx0, hy0, mul_rightConj, hx2, inv_rightConj,
          hy2, inv_inv]
      rw [hrc, mul_inv_rev, hcomm_xy.symm.inv_left.inv_right.eq] at h1
      exact absurd (eq_one_of_eq_inv_of_odd_sylow hp P hyP
        (Eq.symm (by simpa [mul_assoc] using congrArg (x * ·) h1))) hy_ne
  have hr1_eq : ρ 1 = x * y * ρ 2 := by rw [← huk, hk_eq_r2]
  obtain ⟨l₂, -, hl₂_eq⟩ := (Nat.dvd_prime_pow Fact.out).mp ⟨orderOf y, hord_mul.symm⟩
  obtain ⟨l₁, -, hl₁_eq⟩ := (Nat.dvd_prime_pow Fact.out).mp
    ⟨orderOf x, Nat.mul_comm (orderOf x) (orderOf y) ▸ hord_mul.symm⟩
  have hl₁_pos : 1 ≤ l₁ := by
    by_contra h0; have : l₁ = 0 := by omega
    rw [this, pow_zero, orderOf_eq_one_iff] at hl₁_eq; exact hy_ne hl₁_eq
  have hsum_m : l₁ + l₂ = m := Nat.pow_right_injective (Fact.out : p.Prime).two_le
    (show p ^ (l₁ + l₂) = p ^ m by
      rw [pow_add, Nat.mul_comm (p ^ l₁), ← hl₂_eq, ← hl₁_eq, hord_mul])
  have hr01_ord : orderOf (ρ 0 * ρ 1) = 2 * p ^ l₁ := by
    have hr01 : ρ 0 * ρ 1 = (x * y⁻¹) * (ρ 0 * ρ 2) := by
      rw [hr1_eq, involution_mul_conj (hstr.isInvolutionTuple.sq_eq_one 0), hx0, hy0]
    have h02_sq : (ρ 0 * ρ 2) ^ 2 = 1 := by
      rw [(hstr.commute (by decide)).mul_pow, hstr.isInvolutionTuple.sq_eq_one 0,
        hstr.isInvolutionTuple.sq_eq_one 2, one_mul]
    rw [orderOf_mul_of_involution_repr hp hstr hcard P hxP hyP hcomm_xy
      (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      (hstr.isInvolutionTuple.mul_ne_one_of_ne (by decide)) h02_sq hr01
      (by rw [← rightConj_rightConj, hx0, hx2])
      (by rw [← rightConj_rightConj, hy0, inv_rightConj, hy2, inv_inv]), hl₁_eq]
  have hdisj_G : Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥ := by
    rw [eq_bot_iff]; rintro w ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    have hbd : (⟨w, (Subgroup.zpowers_le.mpr hxP) ⟨k₁, hk₁⟩⟩ : ↥(P : Subgroup G)) ∈
        Subgroup.zpowers (⟨x, hxP⟩ : ↥(P : Subgroup G)) ⊓ Subgroup.zpowers ⟨y, hyP⟩ :=
      ⟨⟨k₁, Subtype.ext hk₁⟩, ⟨k₂, Subtype.ext hk₂⟩⟩
    rw [hdisj, Subgroup.mem_bot] at hbd; exact Subgroup.mem_bot.mpr (Subtype.ext_iff.mp hbd)
  have hr12_ord : orderOf (ρ 1 * ρ 2) = Nat.lcm (p ^ l₂) (p ^ l₁) := by
    have heq : ρ 1 * ρ 2 = x * y := by
      rw [hr1_eq, mul_assoc, ← sq, hstr.isInvolutionTuple.sq_eq_one 2, mul_one]
    rw [heq, orderOf_mul_eq_lcm_of_disjoint hcomm_xy hdisj_G, hl₂_eq, hl₁_eq]
  have hl_le : l₁ ≤ l₂ := by
    by_contra hgt; have hl2_lt : l₂ < l₁ := Nat.lt_of_not_le hgt
    have hlcm : Nat.lcm (p ^ l₂) (p ^ l₁) = p ^ l₁ :=
      Nat.lcm_eq_right (Nat.pow_dvd_pow p hl2_lt.le)
    have hle := schlafli_prod_le_two_mul_prime_pow hstr hcard
      (by rw [Group.schlafliType_three_zero, hr01_ord]
          exact Nat.mul_pos (by decide) (pow_pos (Fact.out : p.Prime).pos l₁))
      (by rw [Group.schlafliType_three_one, hr12_ord, hlcm]
          exact pow_pos (Fact.out : p.Prime).pos l₁)
    rw [Group.schlafliType_three_zero, Group.schlafliType_three_one, hr01_ord, hr12_ord, hlcm,
      ← hsum_m, pow_add] at hle
    have := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hl2_lt; nlinarith
  have hr12_eq : orderOf (ρ 1 * ρ 2) = p ^ l₂ := by
    rw [hr12_ord, Nat.lcm_eq_left (Nat.pow_dvd_pow p hl_le)]
  have htight : Group.IsTightStringCGroup ρ := by
    rw [Group.isTightStringCGroup_fin_three_iff]; refine ⟨hstr, ?_⟩
    rw [Group.schlafliType_three_zero, Group.schlafliType_three_one, hr01_ord, hr12_eq,
      hcard, ← hsum_m, pow_add]; ring
  have hx_pow : x ^ (p ^ l₂) = 1 := by rw [← hl₂_eq, pow_orderOf_eq_one]
  have hy_pow : y ^ (p ^ l₁) = 1 := by rw [← hl₁_eq, pow_orderOf_eq_one]
  have hgen_4 : Subgroup.closure ({x, y, ρ 0, ρ 2} : Set G) = ⊤ := by
    rw [eq_top_iff, ← (sylow_isComplement'_closure_zero_two hp hstr hcard P).sup_eq_top, sup_le_iff]
    refine ⟨?_, ?_⟩
    · rw [← hxy_P, Subgroup.closure_le]
      rintro z (rfl | rfl) <;> exact Subgroup.subset_closure (by simp)
    · rw [Subgroup.closure_le]; rintro z (rfl | rfl) <;> exact Subgroup.subset_closure (by simp)
  have hiso : Group.StringCGroupIso ρ (tightTuple p l₁ l₂) :=
    stringCGroupIso_tightTuple_of_presentation hx_pow hy_pow hcomm_xy
      (hstr.isInvolutionTuple.sq_eq_one 0) (hstr.isInvolutionTuple.sq_eq_one 2)
      (hstr.commute (by decide)) hx0 hx2 hy0 hy2 hr1_eq hgen_4 (by rw [hcard, hsum_m])
  exact ⟨htight, l₁, l₂, hl₁_pos, hl_le, hsum_m, hiso, x, y, hxP, hyP, hx_pow, hy_pow,
    hcomm_xy, hxy_P.symm, hx0, hx2, hy0, hy2, hr1_eq⟩

private lemma absurd_BC_case {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime] (hp : Odd p)
    {ρ : Fin 3 → G} (hstr : Group.IsStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m)
    (P : Sylow p G) [(P : Subgroup G).Normal] (hcomm : IsMulCommutative ↥(P : Subgroup G))
    {x y k : G} (hxP : x ∈ (P : Subgroup G)) (hyP : y ∈ (P : Subgroup G))
    (hx_ne : x ≠ 1) (hy_ne : y ≠ 1) (hkK : k ∈ Subgroup.closure ({ρ 0, ρ 2} : Set G))
    (huk : x * y * k = ρ 1)
    (hdisj : Subgroup.zpowers (⟨x, hxP⟩ : ↥(P : Subgroup G)) ⊓
      Subgroup.zpowers ⟨y, hyP⟩ = ⊥)
    (hx0 : rightConj x (ρ 0) = x) (hx2 : rightConj x (ρ 2) = x⁻¹)
    (hy0 : rightConj y (ρ 0) = y⁻¹) (hy2 : rightConj y (ρ 2) = y) : False := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hH_norm := closure_pair_normal_of_sylow hp hstr hcard P hcomm hxP hyP
    (by rw [hx0]; exact Subgroup.subset_closure (by simp))
    (by rw [hx2]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
    (by rw [hy0]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
    (by rw [hy2]; exact Subgroup.subset_closure (by simp))
  obtain ⟨_, _, hcomm_xy, hk_mem, -, hrc⟩ :=
    extract_sylow_decomp_data hp hstr hcard P hcomm hxP hyP hkK huk hdisj hH_norm
  have hk_eq : k = ρ 0 * ρ 2 := by
    rcases hk_mem with rfl | rfl | h02
    · have h1 : rightConj (x * y) (ρ 0) = x * y⁻¹ := by rw [mul_rightConj, hx0, hy0]
      rw [hrc, mul_inv_rev, hcomm_xy.symm.inv_left.inv_right.eq] at h1
      exact absurd (eq_one_of_eq_inv_of_odd_sylow hp P hxP
        (Eq.symm (by simpa [mul_assoc] using congrArg (· * y) h1))) hx_ne
    · have h1 : rightConj (x * y) (ρ 2) = x⁻¹ * y := by rw [mul_rightConj, hx2, hy2]
      rw [hrc, mul_inv_rev, hcomm_xy.symm.inv_left.inv_right.eq] at h1
      exact absurd (eq_one_of_eq_inv_of_odd_sylow hp P hyP
        (Eq.symm (by simpa [mul_assoc] using congrArg (x * ·) h1))) hy_ne
    · rw [Set.mem_singleton_iff] at h02; exact h02
  have hr1_eq : ρ 1 = x * y * (ρ 0 * ρ 2) := by rw [← huk, hk_eq]
  have hr01_ord : orderOf (ρ 0 * ρ 1) = 2 * orderOf y :=
    orderOf_mul_of_involution_repr hp hstr hcard P hxP hyP hcomm_xy
      (Subgroup.subset_closure (by simp)) (hstr.isInvolutionTuple.ne_one 2)
      (hstr.isInvolutionTuple.sq_eq_one 2)
      (by rw [hr1_eq, involution_mul_conj (hstr.isInvolutionTuple.sq_eq_one 0), hx0, hy0,
        ← mul_assoc (ρ 0) (ρ 0) (ρ 2), ← sq, hstr.isInvolutionTuple.sq_eq_one 0, one_mul])
      hx2 hy2
  have hr12_ord : orderOf (ρ 1 * ρ 2) = 2 * orderOf x := by
    have heq := orderOf_mul_of_involution_repr (a := ρ 1) (b := ρ 2) hp hstr hcard P hyP
      ((P : Subgroup G).inv_mem hxP) hcomm_xy.symm.inv_right (Subgroup.subset_closure (by simp))
      (hstr.isInvolutionTuple.ne_one 0) (hstr.isInvolutionTuple.sq_eq_one 0)
      (by rw [hr1_eq, inv_inv, mul_assoc (x * y), mul_assoc (ρ 0), ← sq,
        hstr.isInvolutionTuple.sq_eq_one 2, mul_one, hcomm_xy.symm.eq])
      hy0 (by rw [inv_rightConj, hx0])
    rwa [orderOf_inv] at heq
  have hle := schlafli_prod_le_two_mul_prime_pow hstr hcard
    (by rw [Group.schlafliType_three_zero, hr01_ord]
        exact Nat.mul_pos (by decide) (orderOf_pos_iff.mpr (isOfFinOrder_of_finite y)))
    (by rw [Group.schlafliType_three_one, hr12_ord]
        exact Nat.mul_pos (by decide) (orderOf_pos_iff.mpr (isOfFinOrder_of_finite x)))
  rw [Group.schlafliType_three_zero, Group.schlafliType_three_one, hr01_ord, hr12_ord] at hle
  have hpos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  nlinarith

private lemma ne_one_of_closure_eq_of_inf_bot {G : Type*} [Group G] {P : Subgroup G}
    {E₁ E₂ : Subgroup ↥P} (hinf : E₁ ⊓ E₂ = ⊥) (h1 : E₁ ≠ ⊥) (h2 : E₂ ≠ ⊥)
    {x y : G} (hxP : x ∈ P) (hyP : y ∈ P) (hx : (⟨x, hxP⟩ : ↥P) ∈ E₁)
    (hy : (⟨y, hyP⟩ : ↥P) ∈ E₂) (hgen : Subgroup.closure ({x, y} : Set G) = P) :
    x ≠ 1 ∧ y ≠ 1 := by
  have haux : ∀ {A B : Subgroup ↥P} {a b : G} (hbP : b ∈ P),
      A ⊓ B = ⊥ → A ≠ ⊥ → (⟨b, hbP⟩ : ↥P) ∈ B →
      Subgroup.closure ({a, b} : Set G) = P → a ≠ 1 := by
    intro A B a b hbP hAB hAne hbB hcl ha1
    have hP_le : ∀ w ∈ P, w ∈ Subgroup.map P.subtype B := fun w hw ↦ by
      rw [← hcl] at hw
      refine Subgroup.closure_induction (p := fun z _ ↦ z ∈ Subgroup.map P.subtype B)
        (by rintro z (hz | hz)
            · rw [hz, ha1]; exact Subgroup.one_mem _
            · rw [Set.mem_singleton_iff.mp hz]; exact ⟨⟨b, hbP⟩, hbB, rfl⟩)
        (Subgroup.one_mem _) (fun _ _ _ _ ↦ Subgroup.mul_mem _) (fun _ _ ↦ Subgroup.inv_mem _) hw
    have hA_le_B : A ≤ B := fun w _ ↦ by
      obtain ⟨w', hw', hwe⟩ := hP_le w.1 w.2; exact (Subtype.ext hwe) ▸ hw'
    exact hAne (eq_bot_iff.mpr (hAB ▸ le_inf le_rfl hA_le_B))
  exact ⟨haux hyP hinf h1 hy hgen,
    haux hxP (inf_comm E₁ E₂ ▸ hinf) h2 hx (by rw [Set.pair_comm]; exact hgen)⟩

/-- If the Sylow $p$-subgroup $P$ of a non-degenerate rank-$3$ string C-group $(G, \rho)$ of
order $4p^m$ ($p$ odd prime) is abelian, then $(G, \rho)$ is tight and isomorphic up to duality
to `tightTuple p l₁ l₂` with $1 \le l_1 \le l_2$ and $l_1 + l_2 = m$, generated by the explicit
$B \times D$ or $C \times D$ presentation elements $x, y \in P$. -/
theorem isTightStringCGroup_and_exists_tightTuple_of_isMulCommutative {G : Type*} [Group G]
    {p m : ℕ} [Fact p.Prime] (hp : Odd p) {ρ : Fin 3 → G}
    (hρ : Group.IsNondegenerateStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G)
    (hcomm : IsMulCommutative ↥(P : Subgroup G)) :
    Group.IsTightStringCGroup ρ ∧
      ∃ l₁ l₂ : ℕ, 1 ≤ l₁ ∧ l₁ ≤ l₂ ∧ l₁ + l₂ = m ∧
        Group.StringCGroupEquivUpToDuality ρ (tightTuple p l₁ l₂) ∧
        ∃ x y : G, x ∈ (P : Subgroup G) ∧ y ∈ (P : Subgroup G) ∧
          x ^ (p ^ l₂) = 1 ∧ y ^ (p ^ l₁) = 1 ∧ Commute x y ∧
          (P : Subgroup G) = Subgroup.closure {x, y} ∧
          ((rightConj x (ρ 0) = x ∧ rightConj x (ρ 2) = x⁻¹ ∧
            rightConj y (ρ 0) = y⁻¹ ∧ rightConj y (ρ 2) = y⁻¹ ∧
            ρ 1 = x * y * ρ 2) ∨
           (rightConj x (ρ 0) = x⁻¹ ∧ rightConj x (ρ 2) = x ∧
            rightConj y (ρ 0) = y⁻¹ ∧ rightConj y (ρ 2) = y⁻¹ ∧
            ρ 1 = x * y * ρ 0)) := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have _ : Group.FG ↥(P : Subgroup G) := sylow_fg_of_natCard_eq_four_mul_prime_pow hcard P
  have hstr := hρ.isStringCGroup
  have hnorm : (P : Subgroup G).Normal :=
    sylow_normal_of_natCard_eq_four_mul_prime_pow hp hstr hcard P
  have hrank := sylow_rank_eq_two_of_fg_of_natCard_eq_four_mul_prime_pow hp hρ hcard P
  let hP_comm : CommGroup ↥(P : Subgroup G) :=
    { (inferInstance : Group ↥(P : Subgroup G)) with mul_comm := hcomm.is_comm.comm }
  have hoddP : Odd (Nat.card ↥(P : Subgroup G)) := odd_natCard hp P.isPGroup
  let α : MulAut ↥(P : Subgroup G) := MulAut.conjNormal (ρ 0)
  let β : MulAut ↥(P : Subgroup G) := MulAut.conjNormal (ρ 2)
  let A := @eigenSubgroup _ hP_comm α β false false
  let B := @eigenSubgroup _ hP_comm α β false true
  let C := @eigenSubgroup _ hP_comm α β true false
  let D := @eigenSubgroup _ hP_comm α β true true
  have hα_sq : α ^ 2 = 1 := by
    change MulAut.conjNormal (ρ 0) ^ 2 = 1
    rw [← map_pow, hstr.isInvolutionTuple.sq_eq_one 0, map_one]
  have hβ_sq : β ^ 2 = 1 := by
    change MulAut.conjNormal (ρ 2) ^ 2 = 1
    rw [← map_pow, hstr.isInvolutionTuple.sq_eq_one 2, map_one]
  have hαβ : Commute α β := (hstr.commute (by decide)).map MulAut.conjNormal
  let e := @fourEigenEquiv ↥(P : Subgroup G) hP_comm α β hoddP hα_sq hβ_sq hαβ
  have hrank_sum := @rank_eq_sum_eigenSubgroup ↥(P : Subgroup G) hP_comm _ p _ P.isPGroup hoddP
    α β hα_sq hβ_sq hαβ
  rw [hrank] at hrank_sum
  change 2 = Group.rank ↥A + Group.rank ↥B + Group.rank ↥C + Group.rank ↥D at hrank_sum
  have hbot : ∀ {E : Subgroup ↥(P : Subgroup G)} (x : ↥E), E = ⊥ → x = 1 := fun {E} x hE ↦
    Subtype.ext (Subgroup.mem_bot.mp (hE ▸ (x.2 : (x : ↥(P : Subgroup G)) ∈ E)))
  have hmem_e : ∀ (b₁ b₂ : Bool) (w : ↥(@eigenSubgroup _ hP_comm α β b₁ b₂)),
      α w.1 = (if b₁ then w.1⁻¹ else w.1) ∧ β w.1 = (if b₂ then w.1⁻¹ else w.1) :=
    fun b₁ b₂ w ↦ (@mem_eigenSubgroup _ hP_comm α β b₁ b₂ w.1).mp w.2
  have hno_fix_0 : ¬ (C = ⊥ ∧ D = ⊥) := fun ⟨hC0, hD0⟩ ↦
    not_mem_center_of_closure_zero_two hp hρ hcard P (Set.mem_insert _ _)
      (mem_center_of_conjNormal_eq_self hp hstr hcard P
        (Subgroup.subset_closure (Set.mem_insert _ _)) fun u ↦ by
          obtain ⟨⟨a, b, c, d⟩, habcd⟩ := e.surjective u
          have hu_eq : u = a.1 * b.1 := by
            rw [← habcd, @fourEigenEquiv_apply _ hP_comm, hbot c hC0, hbot d hD0]; simp
          have ha0 : α a.1 = a.1 := by simpa using (hmem_e false false a).1
          have hb0 : α b.1 = b.1 := by simpa using (hmem_e false true b).1
          change α u = u; rw [hu_eq, map_mul, ha0, hb0])
  have hno_fix_2 : ¬ (B = ⊥ ∧ D = ⊥) := fun ⟨hB0, hD0⟩ ↦
    not_mem_center_of_closure_zero_two hp hρ hcard P (Or.inr (Set.mem_insert _ _))
      (mem_center_of_conjNormal_eq_self hp hstr hcard P
        (Subgroup.subset_closure (Or.inr (Set.mem_singleton _))) fun u ↦ by
          obtain ⟨⟨a, b, c, d⟩, habcd⟩ := e.surjective u
          have hu_eq : u = a.1 * c.1 := by
            rw [← habcd, @fourEigenEquiv_apply _ hP_comm, hbot b hB0, hbot d hD0]; simp
          have ha0 : β a.1 = a.1 := by simpa using (hmem_e false false a).2
          have hc0 : β c.1 = c.1 := by simpa using (hmem_e true false c).2
          change β u = u; rw [hu_eq, map_mul, ha0, hc0])
  have hno_fix_02 : ¬ (B = ⊥ ∧ C = ⊥) := fun ⟨hB0, hC0⟩ ↦
    not_mem_center_of_closure_zero_two hp hρ hcard P (Or.inr (Or.inr (Set.mem_singleton _)))
      (mem_center_of_conjNormal_eq_self hp hstr hcard P (Subgroup.mul_mem _
        (Subgroup.subset_closure (Set.mem_insert _ _))
        (Subgroup.subset_closure (Or.inr (Set.mem_singleton _)))) fun u ↦ by
          obtain ⟨⟨a, b, c, d⟩, habcd⟩ := e.surjective u
          have hu_eq : u = a.1 * d.1 := by
            rw [← habcd, @fourEigenEquiv_apply _ hP_comm, hbot b hB0, hbot c hC0]; simp
          have ha_fix : (α * β) a.1 = a.1 := by
            have h1 := hmem_e false false a; simp only [Bool.false_eq_true, ↓reduceIte] at h1
            change α (β a.1) = a.1; rw [h1.2, h1.1]
          have hd_fix : (α * β) d.1 = d.1 := by
            have h1 := hmem_e true true d; simp only [↓reduceIte] at h1
            change α (β d.1) = d.1; rw [h1.2, map_inv, h1.1, inv_inv]
          rw [map_mul MulAut.conjNormal (ρ 0) (ρ 2), hu_eq, map_mul, ha_fix, hd_fix])
  have hrA0 : Group.rank ↥A = 0 := by
    by_contra hrA_ne
    rcases Nat.eq_zero_or_pos (Group.rank ↥B) with hB0 | _
    · rcases Nat.eq_zero_or_pos (Group.rank ↥C) with hC0 | _
      · exact hno_fix_02 ⟨(rank_eq_zero_iff_eq_bot P.isPGroup).mp hB0,
          (rank_eq_zero_iff_eq_bot P.isPGroup).mp hC0⟩
      · exact hno_fix_2 ⟨(rank_eq_zero_iff_eq_bot P.isPGroup).mp hB0,
          (rank_eq_zero_iff_eq_bot P.isPGroup).mp (by omega)⟩
    · exact hno_fix_0 ⟨(rank_eq_zero_iff_eq_bot P.isPGroup).mp (by omega),
        (rank_eq_zero_iff_eq_bot P.isPGroup).mp (by omega)⟩
  have hA_bot : A = ⊥ := (rank_eq_zero_iff_eq_bot P.isPGroup).mp hrA0
  have hrB_ne2 : Group.rank ↥B ≠ 2 := fun _ ↦ hno_fix_0
    ⟨(rank_eq_zero_iff_eq_bot P.isPGroup).mp (by omega),
     (rank_eq_zero_iff_eq_bot P.isPGroup).mp (by omega)⟩
  have hrC_ne2 : Group.rank ↥C ≠ 2 := fun _ ↦ hno_fix_2
    ⟨(rank_eq_zero_iff_eq_bot P.isPGroup).mp (by omega),
     (rank_eq_zero_iff_eq_bot P.isPGroup).mp (by omega)⟩
  have hrD_ne2 : Group.rank ↥D ≠ 2 := fun _ ↦ hno_fix_02
    ⟨(rank_eq_zero_iff_eq_bot P.isPGroup).mp (by omega),
     (rank_eq_zero_iff_eq_bot P.isPGroup).mp (by omega)⟩
  have hcompl := sylow_isComplement'_closure_zero_two hp hstr hcard P
  obtain ⟨⟨⟨u, hu⟩, ⟨k, hk⟩⟩, huk, -⟩ := hcompl.existsUnique (ρ 1); dsimp at huk
  obtain ⟨⟨a, b, c, d⟩, habcd⟩ := e.surjective ⟨u, hu⟩
  have ha1 := hbot a hA_bot
  have heigen_inf : ∀ {b₁ b₂ c₁ c₂ : Bool}, (b₁ ≠ c₁ ∨ b₂ ≠ c₂) →
      @eigenSubgroup _ hP_comm α β b₁ b₂ ⊓ @eigenSubgroup _ hP_comm α β c₁ c₂ = ⊥ := by
    intro b₁ b₂ c₁ c₂ hne; rw [eq_bot_iff]; rintro w ⟨hw1, hw2⟩
    have hm1 := (@mem_eigenSubgroup _ hP_comm α β b₁ b₂ w).mp hw1
    have hm2 := (@mem_eigenSubgroup _ hP_comm α β c₁ c₂ w).mp hw2
    have hinv : (w : G) = (w : G)⁻¹ := by
      rcases hne with h | h
      · have h' := congrArg Subtype.val (hm1.1.symm.trans hm2.1)
        cases b₁ <;> cases c₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h'
        exacts [absurd rfl h, h', h'.symm, absurd rfl h]
      · have h' := congrArg Subtype.val (hm1.2.symm.trans hm2.2)
        cases b₂ <;> cases c₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h'
        exacts [absurd rfl h, h', h'.symm, absurd rfl h]
    exact Subgroup.mem_bot.mpr (Subtype.ext (eq_one_of_eq_inv_of_odd_sylow hp P w.2 hinv))
  have hrc_of : ∀ (w : ↥(P : Subgroup G)) (b₁ b₂ : Bool),
      w ∈ @eigenSubgroup _ hP_comm α β b₁ b₂ →
      rightConj (w : G) (ρ 0) = (if b₁ then (w : G)⁻¹ else (w : G)) ∧
      rightConj (w : G) (ρ 2) = (if b₂ then (w : G)⁻¹ else (w : G)) := fun w b₁ b₂ hw ↦ by
    have hmem := (@mem_eigenSubgroup _ hP_comm α β b₁ b₂ w).mp hw
    have h0 := congrArg Subtype.val hmem.1; have h2 := congrArg Subtype.val hmem.2
    rw [conjNormal_coe_eq_rightConj (P : Subgroup G) (hstr.isInvolutionTuple.sq_eq_one 0)] at h0
    rw [conjNormal_coe_eq_rightConj (P : Subgroup G) (hstr.isInvolutionTuple.sq_eq_one 2)] at h2
    exact ⟨by cases b₁ <;> simpa using h0, by cases b₂ <;> simpa using h2⟩
  have hpair_prep : ∀ {b₁ b₂ c₁ c₂ : Bool} (hne : b₁ ≠ c₁ ∨ b₂ ≠ c₂)
      (hr1 : Group.rank ↥(@eigenSubgroup _ hP_comm α β b₁ b₂) = 1)
      (hr2 : Group.rank ↥(@eigenSubgroup _ hP_comm α β c₁ c₂) = 1)
      (x : ↥(@eigenSubgroup _ hP_comm α β b₁ b₂))
      (y : ↥(@eigenSubgroup _ hP_comm α β c₁ c₂))
      (huxy : u = x.1.1 * y.1.1),
      x.1.1 ≠ 1 ∧ y.1.1 ≠ 1 ∧
      Subgroup.zpowers x.1 ⊓ Subgroup.zpowers y.1 = ⊥ ∧
      rightConj x.1.1 (ρ 0) = (if b₁ then x.1.1⁻¹ else x.1.1) ∧
      rightConj x.1.1 (ρ 2) = (if b₂ then x.1.1⁻¹ else x.1.1) ∧
      rightConj y.1.1 (ρ 0) = (if c₁ then y.1.1⁻¹ else y.1.1) ∧
      rightConj y.1.1 (ρ 2) = (if c₂ then y.1.1⁻¹ else y.1.1) := by
    intro b₁ b₂ c₁ c₂ hne hr1 hr2 x y huxy
    have hinf := heigen_inf hne
    have hdisj := zpowers_inf_bot_of_sub hinf x.1.2 y.1.2 x.2 y.2
    have ⟨hx0, hx2⟩ := hrc_of x.1 b₁ b₂ x.2
    have ⟨hy0, hy2⟩ := hrc_of y.1 c₁ c₂ y.2
    have hH_norm := closure_pair_normal_of_sylow hp hstr hcard P hcomm x.1.2 y.1.2
      (by rw [hx0]; cases b₁ <;> [exact Subgroup.subset_closure (by simp);
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))])
      (by rw [hx2]; cases b₂ <;> [exact Subgroup.subset_closure (by simp);
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))])
      (by rw [hy0]; cases c₁ <;> [exact Subgroup.subset_closure (by simp);
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))])
      (by rw [hy2]; cases c₂ <;> [exact Subgroup.subset_closure (by simp);
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))])
    obtain ⟨hgen, _⟩ := extract_sylow_decomp_data hp hstr hcard P hcomm x.1.2 y.1.2 hk
      (huxy ▸ huk) hdisj hH_norm
    have ⟨hx_ne, hy_ne⟩ := ne_one_of_closure_eq_of_inf_bot hinf
      (fun h ↦ by have := (rank_eq_zero_iff_eq_bot P.isPGroup).mpr h; omega)
      (fun h ↦ by have := (rank_eq_zero_iff_eq_bot P.isPGroup).mpr h; omega)
      x.1.2 y.1.2 x.2 y.2 hgen
    exact ⟨hx_ne, hy_ne, hdisj, hx0, hx2, hy0, hy2⟩
  have hcases : (Group.rank ↥B = 1 ∧ Group.rank ↥C = 1 ∧ Group.rank ↥D = 0) ∨
      (Group.rank ↥B = 1 ∧ Group.rank ↥C = 0 ∧ Group.rank ↥D = 1) ∨
      (Group.rank ↥B = 0 ∧ Group.rank ↥C = 1 ∧ Group.rank ↥D = 1) := by omega
  rcases hcases with ⟨hrB1, hrC1, hrD0⟩ | ⟨hrB1, hrC0, hrD1⟩ | ⟨hrB0, hrC1, hrD1⟩
  · have hu_eq : u = b.1.1 * c.1.1 := congrArg Subtype.val
      (by rw [← habcd, @fourEigenEquiv_apply _ hP_comm, ha1,
        hbot d ((rank_eq_zero_iff_eq_bot P.isPGroup).mp hrD0)]; simp :
        (⟨u, hu⟩ : ↥(P : Subgroup G)) = b.1 * c.1)
    obtain ⟨hx_ne, hy_ne, hdisj, hb0, hb2, hc0, hc2⟩ :=
      hpair_prep (Or.inl (by decide)) hrB1 hrC1 b c hu_eq
    simp only [Bool.false_eq_true, ↓reduceIte] at hb0 hb2 hc0 hc2
    exact absurd (absurd_BC_case hp hstr hcard P hcomm b.1.2 c.1.2 hx_ne hy_ne hk
      (hu_eq ▸ huk) hdisj hb0 hb2 hc0 hc2) False.elim
  · have hu_eq : u = b.1.1 * d.1.1 := congrArg Subtype.val
      (by rw [← habcd, @fourEigenEquiv_apply _ hP_comm, ha1,
        hbot c ((rank_eq_zero_iff_eq_bot P.isPGroup).mp hrC0)]; simp :
        (⟨u, hu⟩ : ↥(P : Subgroup G)) = b.1 * d.1)
    obtain ⟨hx_ne, hy_ne, hdisj, hb0, hb2, hd0, hd2⟩ :=
      hpair_prep (Or.inl (by decide)) hrB1 hrD1 b d hu_eq
    simp only [Bool.false_eq_true, ↓reduceIte] at hb0 hb2 hd0 hd2
    obtain ⟨htight, l₁, l₂, hl₁, hl₂, hm, hiso, x, y, hxP, hyP, hxp, hyp, hxy, hgen',
      hx0, hx2, hy0, hy2, hr1⟩ :=
      isTight_and_iso_of_BD hp hstr hcard P hcomm b.1.2 d.1.2 hx_ne hy_ne hk (hu_eq ▸ huk)
        hdisj hb0 hb2 hd0 hd2
    exact ⟨htight, l₁, l₂, hl₁, hl₂, hm, Group.stringCGroupEquivUpToDuality_iff.mpr (Or.inl hiso),
      x, y, hxP, hyP, hxp, hyp, hxy, hgen', Or.inl ⟨hx0, hx2, hy0, hy2, hr1⟩⟩
  · have hu_eq : u = c.1.1 * d.1.1 := congrArg Subtype.val
      (by rw [← habcd, @fourEigenEquiv_apply _ hP_comm, ha1,
        hbot b ((rank_eq_zero_iff_eq_bot P.isPGroup).mp hrB0)]; simp :
        (⟨u, hu⟩ : ↥(P : Subgroup G)) = c.1 * d.1)
    obtain ⟨hx_ne, hy_ne, hdisj, hc0, hc2, hd0, hd2⟩ :=
      hpair_prep (Or.inr (by decide)) hrC1 hrD1 c d hu_eq
    simp only [Bool.false_eq_true, ↓reduceIte] at hc0 hc2 hd0 hd2
    have hstr_d : Group.IsStringCGroup (Group.dualTuple ρ) :=
      Group.isStringCGroup_dualTuple.mpr hstr
    have hk_d : k ∈ Subgroup.closure ({Group.dualTuple ρ 0, Group.dualTuple ρ 2} : Set G) := by
      rw [Group.dualTuple_three_zero, Group.dualTuple_three_two, Set.pair_comm]; exact hk
    have huk_d : c.1.1 * d.1.1 * k = Group.dualTuple ρ 1 := by
      rw [Group.dualTuple_three_one, ← huk, hu_eq]
    rw [← Group.dualTuple_three_zero ρ] at hc2 hd2
    rw [← Group.dualTuple_three_two ρ] at hc0 hd0
    obtain ⟨htight_d, l₁, l₂, hl₁, hl₂, hm, hiso_d, x, y, hxP, hyP, hxp, hyp, hxy, hgen',
      hx0, hx2, hy0, hy2, hr1⟩ :=
      isTight_and_iso_of_BD hp hstr_d hcard P hcomm c.1.2 d.1.2 hx_ne hy_ne hk_d huk_d
        hdisj hc2 hc0 hd2 hd0
    simp only [Group.dualTuple_three_zero, Group.dualTuple_three_one,
      Group.dualTuple_three_two] at hx0 hx2 hy0 hy2 hr1
    exact ⟨Group.isTightStringCGroup_dualTuple.mp htight_d, l₁, l₂, hl₁, hl₂, hm,
      Group.stringCGroupEquivUpToDuality_iff.mpr (Or.inr hiso_d), x, y, hxP, hyP, hxp, hyp, hxy,
      hgen', Or.inr ⟨hx2, hx0, hy2, hy0, hr1⟩⟩

end Papers.arxiv_2407_10388
