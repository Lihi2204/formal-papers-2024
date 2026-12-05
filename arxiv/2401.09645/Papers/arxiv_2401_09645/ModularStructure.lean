module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fawaz Aseeri and Julian Kaspczyk, "The
   conjugacy diameters of non-abelian finite $p$-groups with cyclic maximal subgroups",
   arXiv:2401.09645 (v1), https://arxiv.org/abs/2401.09645. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.ConjugacyDiameter
public import Papers.arxiv_2401_09645.Defs
public import Papers.arxiv_2401_09645.ModularGenerators

import PaperLib.GroupTheory.PGroup.Frattini
import TauCeti.GroupTheory.PGroup

/-!
# Structural Preliminaries, Normal Generation, and Conjugacy Classes of Modular $p$-Groups

This module formalizes all Section 2 modular $p$-group preliminaries from Aseeri--Kaspczyk
(`arXiv:2401.09645v1`) for $M_n(p) = \mathrm{ModularGroupOfOrderPrimePow}\ p\ n$ ($p$ prime,
$n \ge 4$ if $p = 2$, $n \ge 3$ if $p$ is odd), inside
`namespace Papers.«arxiv-2401.09645».Modular`:

- Frattini/center $\Phi(M_n(p)) = Z(M_n(p))$ and unique maximal subgroup of $\langle a \rangle$
  (`\label{uniquemaximalofmnp}`).
- Conjugation and power formulas (`\label{usefuleformnp1}`, `\label{misslemma31au}`).
- Standard generator extraction, $2$-element normal generation, and
  $\Delta_2(M_n(p)) = \Delta(M_n(p))$ (`\label{orderpn-1inmnp}`, `\label{lemmaformnpuse1230}`,
  `\label{standardgeneratorofmnp}`, `\label{delta2SDn=deltaSDn}`).
- Conjugacy classes of $a$, $a^{-1}$, $a^\ell b^j$, and $(a^\ell b^j)^{-1}$ (`\label{Mnp7-1}`).

## Main declarations

- `Papers.«arxiv-2401.09645».Modular.frattini_eq_center_of_modular`,
  `Papers.«arxiv-2401.09645».Modular.pow_prime_pow_sub_two_mem_center`,
  `Papers.«arxiv-2401.09645».Modular.maximal_lt_zpowers_iff_eq_center`.
- `Papers.«arxiv-2401.09645».Modular.zpow_b_mul_a_mul_zpow_neg_b`,
  `Papers.«arxiv-2401.09645».Modular.pow_zpow_mul_zpow_eq`,
  `Papers.«arxiv-2401.09645».Modular.exists_isModularStdGenPair_subset_normalGenSets`,
  `Papers.«arxiv-2401.09645».Modular.boundedConjDiameter_two_eq_conjugacyDiameter`.
- `Papers.«arxiv-2401.09645».Modular.setOf_isConj_a`,
  `Papers.«arxiv-2401.09645».Modular.setOf_isConj_pow_mul_pow`,
  `Papers.«arxiv-2401.09645».Modular.setOf_isConj_a_inv`,
  `Papers.«arxiv-2401.09645».Modular.setOf_isConj_pow_mul_pow_inv`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{uniquemaximalofmnp}`, `\label{usefuleformnp1}`, `\label{misslemma31au}`,
  `\label{orderpn-1inmnp}`, `\label{lemmaformnpuse1230}`, `\label{standardgeneratorofmnp}`,
  `\label{Mnp7-1}`, `\label{delta2SDn=deltaSDn}`).
-/

public section

namespace Papers.arxiv_2401_09645

open scoped Pointwise

namespace Modular

open ModularMaximalCyclicGroup

/-! ### 1. Section 2 Structure, Conjugation Relations, and Normal Generation -/

section Helpers

/-- Valid modular parameters imply $3 \le n$. -/
lemma three_le_of_valid {p n : ℕ} (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n)) : 3 ≤ n := by
  rcases hn with ⟨_, h4⟩ | ⟨_, h3⟩ <;> omega

private lemma two_dvd_mul_pred (k : ℕ) : 2 ∣ k * (k - 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m - 1), by ring⟩
  · exact ⟨(2 * m + 1) * m, by simp only [Nat.add_sub_cancel]; ring⟩

/-- The central element $z = a^{p^{n - 2}}$ has order $p$. -/
lemma orderOf_z_eq_prime {p n : ℕ} (hp : p.Prime) (hn3 : 3 ≤ n)
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b) :
    orderOf (a ^ (p ^ (n - 2))) = p := by
  have hle : n - 2 ≤ n - 1 := by omega
  rw [orderOf_pow' a (pow_ne_zero _ hp.ne_zero), hab.orderOf_a,
    Nat.gcd_eq_right (Nat.pow_dvd_pow p hle), Nat.pow_div hle hp.pos,
    show n - 1 - (n - 2) = 1 by omega, pow_one]

/-- Any integer power $z^m$ of an order-$p$ element equals $z^r$ ($0 \le r < p$). -/
lemma zpow_z_eq_pow_mod {p n : ℕ} (hp : p.Prime) {z : ModularGroupOfOrderPrimePow p n}
    (hz : orderOf z = p) (m : ℤ) : ∃ r < p, z ^ m = z ^ r := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨(m : ZMod p).val, ZMod.val_lt _, ?_⟩
  rw [← zpow_natCast z (m : ZMod p).val, zpow_eq_zpow_iff_modEq, hz,
    ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Characterization of $\langle z \rangle$ by exponents $0 \le r < p$. -/
lemma mem_zpowers_z_iff {p n : ℕ} (hp : p.Prime) {z : ModularGroupOfOrderPrimePow p n}
    (hz : orderOf z = p) (w : ModularGroupOfOrderPrimePow p n) :
    w ∈ Subgroup.zpowers z ↔ ∃ r < p, w = z ^ r :=
  ⟨fun hw ↦ let ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hw; hm ▸ zpow_z_eq_pow_mod hp hz m,
    fun ⟨r, _, hr⟩ ↦ hr ▸ pow_mem (Subgroup.mem_zpowers z) r⟩

/-- Elements of $\langle a \rangle$ have the form $a^r$ with $0 \le r < p^{n - 1}$. -/
lemma exists_lt_pow_of_mem_zpowers {p n : ℕ} (hp : p.Prime)
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b)
    {g : ModularGroupOfOrderPrimePow p n} (hg : g ∈ Subgroup.zpowers a) :
    ∃ r < p ^ (n - 1), g = a ^ r := by
  have hpos : 0 < orderOf a := by rw [hab.orderOf_a]; exact pow_pos hp.pos _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
  let r := Int.toNat (k % (orderOf a : ℤ))
  have hk0 := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hpos.ne')
  refine ⟨r, by rw [← hab.orderOf_a]; dsimp only [r]; exact_mod_cast
    (Int.toNat_of_nonneg hk0).symm ▸ Int.emod_lt_of_pos k (Nat.cast_pos.mpr hpos), ?_⟩
  rw [← hk, ← zpow_natCast, zpow_eq_zpow_iff_modEq]
  dsimp only [r]; rw [Int.toNat_of_nonneg hk0]; exact (Int.mod_modEq k (orderOf a : ℤ)).symm

/-- Equality criterion for integer-exponent normal forms $a^{s_1} b^{t_1} = a^{s_2} b^{t_2}$. -/
lemma zpow_a_mul_zpow_b_eq_iff {p n : ℕ} (hp : p.Prime) (hn3 : 3 ≤ n)
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b)
    {s₁ s₂ t₁ t₂ : ℤ} :
    a ^ s₁ * b ^ t₁ = a ^ s₂ * b ^ t₂ ↔
      ((p ^ (n - 1) : ℤ) ∣ s₁ - s₂) ∧ ((p : ℤ) ∣ t₁ - t₂) := by
  constructor
  · intro heq
    have hrel : a ^ (s₁ - s₂) = b ^ (t₂ - t₁) := by
      rw [zpow_sub, zpow_sub]
      calc a ^ s₁ * (a ^ s₂)⁻¹ = (a ^ s₂)⁻¹ * (a ^ s₁ * b ^ t₁) * (b ^ t₁)⁻¹ := by
              rw [mul_assoc (a ^ s₂)⁻¹]; group
        _ = b ^ t₂ * (b ^ t₁)⁻¹ := by rw [heq]; group
    have hmem : a ^ (s₁ - s₂) ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers b :=
      ⟨Subgroup.zpow_mem_zpowers a _, hrel ▸ Subgroup.zpow_mem_zpowers b _⟩
    rw [hab.zpowers_inf_eq_bot hp hn3, Subgroup.mem_bot] at hmem
    exact ⟨by simpa [hab.orderOf_a] using (orderOf_dvd_iff_zpow_eq_one (x := a)).mpr hmem,
      by simpa [neg_sub, hab.orderOf_b] using
        dvd_neg.mpr ((orderOf_dvd_iff_zpow_eq_one (x := b)).mpr (hrel.symm.trans hmem))⟩
  · rintro ⟨ha_dvd, hb_dvd⟩
    have ha_eq : a ^ s₁ = a ^ s₂ := by
      rw [zpow_eq_zpow_iff_modEq, hab.orderOf_a]
      exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr ha_dvd)
    have hb_eq : b ^ t₁ = b ^ t₂ := by
      rw [zpow_eq_zpow_iff_modEq, hab.orderOf_b]
      exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hb_dvd)
    rw [ha_eq, hb_eq]

end Helpers

/-! #### 1.1 Lemma 2.13 (`\label{uniquemaximalofmnp}`) -/

section Lemma213

/-- For every prime $p$ and $n \in \mathbb{N}$, the Frattini subgroup of $M_n(p)$ coincides with its
center: $\Phi(M_n(p)) = Z(M_n(p))$. -/
theorem frattini_eq_center_of_modular {p : ℕ} (hp : p.Prime) (n : ℕ) :
    frattini (ModularGroupOfOrderPrimePow p n) =
      Subgroup.center (ModularGroupOfOrderPrimePow p n) :=
  frattini_eq_center hp (n - 3)

/-- For any modular standard generator pair $(a, b)$ of $M_n(p)$, the element $z = a^{p^{n - 2}}$
lies in the center $Z(M_n(p))$. -/
theorem pow_prime_pow_sub_two_mem_center {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b) :
    a ^ (p ^ (n - 2)) ∈ Subgroup.center (ModularGroupOfOrderPrimePow p n) := by
  have hn3 := three_le_of_valid hn
  have hclosure := hab.closure_eq_top hp hn3 (natCard_modularGroupOfOrderPrimePow hn3)
  have hpow1 : a ^ (p ^ (n - 2) * p ^ (n - 2)) = 1 := by
    rw [← pow_add]; exact orderOf_dvd_iff_pow_eq_one.mp
      (hab.orderOf_a ▸ Nat.pow_dvd_pow p (by omega : n - 1 ≤ n - 2 + (n - 2)))
  have hcomm_b : b⁻¹ * a ^ (p ^ (n - 2)) * b = a ^ (p ^ (n - 2)) := by
    calc b⁻¹ * a ^ (p ^ (n - 2)) * b = (b⁻¹ * a * b) ^ (p ^ (n - 2)) := by
            simpa only [MulAut.conj_apply, inv_inv] using map_pow (MulAut.conj b⁻¹) a (p ^ (n - 2))
      _ = a ^ (p ^ (n - 2)) := by
            rw [hab.conj_eq, ← pow_mul, add_mul, one_mul, pow_add, hpow1, one_mul]
  have hle : Subgroup.closure ({a, b} : Set (ModularGroupOfOrderPrimePow p n)) ≤
      Subgroup.centralizer {a ^ (p ^ (n - 2))} := by
    rw [Subgroup.closure_le]
    rintro x (hx | hx) <;> rw [Set.mem_singleton_iff.mp hx, SetLike.mem_coe,
      Subgroup.mem_centralizer_singleton_iff]
    · exact (Commute.pow_right (Commute.refl a) _).eq
    · calc b * a ^ (p ^ (n - 2)) = b * (b⁻¹ * a ^ (p ^ (n - 2)) * b) := by rw [hcomm_b]
        _ = a ^ (p ^ (n - 2)) * b := by group
  exact Subgroup.mem_center_iff.mpr fun g ↦ ((hle (hclosure.symm ▸ Subgroup.mem_top g)) _ rfl).symm

/-- For any modular standard generator pair $(a, b)$ of $M_n(p)$, the center $Z(M_n(p))$ is
contained in $\langle a \rangle$. -/
theorem center_le_zpowers {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b) :
    Subgroup.center (ModularGroupOfOrderPrimePow p n) ≤ Subgroup.zpowers a := by
  have hn3 := three_le_of_valid hn
  have hidx : (Subgroup.zpowers a).index = p := by
    have hmul := (Subgroup.zpowers a).card_mul_index
    rw [Nat.card_zpowers, hab.orderOf_a, natCard_modularGroupOfOrderPrimePow hn3,
      show p ^ n = p ^ (n - 1) * p by rw [← pow_succ]; congr 1; omega] at hmul
    exact Nat.mul_left_cancel (pow_pos hp.pos _) hmul
  rw [← frattini_eq_center_of_modular hp n]
  exact frattini_le_coatom (Subgroup.isCoatom_of_index_prime (hidx.symm ▸ hp))

/-- Inside $\langle a \rangle$, the center $Z(M_n(p))$ forms a maximal subgroup (`IsCoatom`). -/
theorem isCoatom_center_subgroupOf_zpowers {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b) :
    IsCoatom
      ((Subgroup.center (ModularGroupOfOrderPrimePow p n)).subgroupOf (Subgroup.zpowers a)) := by
  have hn3 := three_le_of_valid hn
  let C₀ := (Subgroup.center (ModularGroupOfOrderPrimePow p n)).subgroupOf (Subgroup.zpowers a)
  have hle := center_le_zpowers hp hn hab
  have hcard_C₀ : Nat.card C₀ = p ^ (n - 2) := by
    let e : C₀ ≃* Subgroup.center (ModularGroupOfOrderPrimePow p n) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
    rw [Nat.card_congr e.toEquiv, natCard_center hp (n - 3), show n - 3 + 1 = n - 2 by omega]
  have hidx_C₀ : C₀.index = p := by
    have hmul := C₀.card_mul_index
    rw [hcard_C₀, Nat.card_zpowers, hab.orderOf_a,
      show p ^ (n - 1) = p ^ (n - 2) * p by rw [← pow_succ]; congr 1; omega] at hmul
    exact Nat.mul_left_cancel (pow_pos hp.pos _) hmul
  exact Subgroup.isCoatom_of_index_prime (hidx_C₀.symm ▸ hp)

/-- Uniqueness of the maximal subgroup of $\langle a \rangle$: every coatom of
`Subgroup (Subgroup.zpowers a)` equals $Z(M_n(p))$ viewed inside $\langle a \rangle$. -/
theorem eq_center_subgroupOf_of_isCoatom {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b)
    {M : Subgroup (Subgroup.zpowers a)} (hM : IsCoatom M) :
    M = (Subgroup.center (ModularGroupOfOrderPrimePow p n)).subgroupOf (Subgroup.zpowers a) := by
  have : Fact p.Prime := ⟨hp⟩
  let C₀ := (Subgroup.center (ModularGroupOfOrderPrimePow p n)).subgroupOf (Subgroup.zpowers a)
  have hC₀ := isCoatom_center_subgroupOf_zpowers hp hn hab
  rcases ((isPGroup p (n - 3)).to_subgroup _).le_total_of_isCyclic M C₀ with hMC | hCM
  · by_contra hne; exact hC₀.1 (hM.2 C₀ (lt_of_le_of_ne hMC hne))
  · by_contra hne; exact hM.1 (hC₀.2 M (lt_of_le_of_ne hCM (Ne.symm hne)))

/-- Among subgroups of $M_n(p)$, $Z(M_n(p)) = \Phi(M_n(p))$ is the unique maximal proper
subgroup of $\langle a \rangle$. -/
theorem maximal_lt_zpowers_iff_eq_center {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b)
    (M : Subgroup (ModularGroupOfOrderPrimePow p n)) :
    (M < Subgroup.zpowers a ∧ ∀ K : Subgroup (ModularGroupOfOrderPrimePow p n),
        M ≤ K → K < Subgroup.zpowers a → K = M) ↔
      M = Subgroup.center (ModularGroupOfOrderPrimePow p n) := by
  let Z := Subgroup.center (ModularGroupOfOrderPrimePow p n); let A := Subgroup.zpowers a
  have hZA := center_le_zpowers hp hn hab; have hC₀ := isCoatom_center_subgroupOf_zpowers hp hn hab
  have hZltA : Z < A := lt_of_le_of_ne hZA fun h ↦
    hC₀.1 (by change Z.subgroupOf A = ⊤; rw [h, Subgroup.subgroupOf_self])
  have hsub_map : ∀ K : Subgroup A, (K.map A.subtype).subgroupOf A = K := fun K ↦ by
    ext ⟨x, hxA⟩
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ (show y = ⟨x, hxA⟩ from Subtype.ext hxy) ▸ hy,
      fun hx ↦ ⟨⟨x, hxA⟩, hx, rfl⟩⟩
  constructor
  · rintro ⟨hMA, hmax⟩
    have hM_coat : IsCoatom (M.subgroupOf A) :=
      ⟨(lt_top_iff_ne_top.mpr fun htop ↦ hMA.not_ge (Subgroup.subgroupOf_eq_top.mp htop)).ne,
        fun K hMK ↦ by
          by_contra hK_ne
          have hK'A : K.map A.subtype < A := lt_of_le_of_ne (Subgroup.map_subtype_le K) fun h ↦
            hK_ne (by rw [← hsub_map K, h, Subgroup.subgroupOf_self])
          have hK'eq := hmax (K.map A.subtype) (fun x hx ↦ ⟨⟨x, hMA.le hx⟩, hMK.le hx, rfl⟩) hK'A
          exact hMK.ne' (by rw [← hsub_map K, hK'eq])⟩
    have hmap :=
      congrArg (Subgroup.map A.subtype) (eq_center_subgroupOf_of_isCoatom hp hn hab hM_coat)
    rwa [Subgroup.map_subgroupOf_eq_of_le hMA.le, Subgroup.map_subgroupOf_eq_of_le hZA] at hmap
  · rintro rfl; refine ⟨hZltA, fun K hZK hKA ↦ ?_⟩
    have hKA' := lt_top_iff_ne_top.mpr fun htop ↦ hKA.not_ge (Subgroup.subgroupOf_eq_top.mp htop)
    have heq : K.subgroupOf A = Z.subgroupOf A := by
      by_contra hne
      exact hKA'.ne (hC₀.2 _ (lt_of_le_of_ne (Subgroup.subgroupOf_mono A hZK) (Ne.symm hne)))
    have hmap := congrArg (Subgroup.map A.subtype) heq
    rwa [Subgroup.map_subgroupOf_eq_of_le hKA.le, Subgroup.map_subgroupOf_eq_of_le hZA] at hmap

end Lemma213

/-! #### 1.2 Lemmas 2.14 and 2.15 (`\label{usefuleformnp1}`, `\label{misslemma31au}`) -/

section ConjugationAndPower

/-- Conjugation relation for any integer power of $b$ on $a$ in $M_n(p)$:
$b^k a b^{-k} = (a^{p^{n - 2}})^{-k} a$ for all $k \in \mathbb{Z}$. -/
theorem zpow_b_mul_a_mul_zpow_neg_b {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b) (k : ℤ) :
    b ^ k * a * b ^ (-k) = (a ^ (p ^ (n - 2))) ^ (-k) * a := by
  let z := a ^ (p ^ (n - 2)); have hz_center := pow_prime_pow_sub_two_mem_center hp hn hab
  have hcomm : ∀ (e : ℤ) (g : ModularGroupOfOrderPrimePow p n), z ^ e * g = g * z ^ e :=
    fun e g ↦ (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz_center e) g).symm
  have h1_neg : b⁻¹ * a * b = z * a := by rw [hab.conj_eq, pow_add, pow_one]
  have h1_pos : b * a * b⁻¹ = z⁻¹ * a := by
    have hcomm1 : z * b = b * z := by simpa using hcomm 1 b
    have ha : a = z * (b * a * b⁻¹) := by
      calc a = b * (z * a) * b⁻¹ := by rw [← h1_neg]; group
        _ = z * (b * a * b⁻¹) := by rw [← mul_assoc, ← hcomm1]; group
    calc b * a * b⁻¹ = z⁻¹ * (z * (b * a * b⁻¹)) := by group
      _ = z⁻¹ * a := by rw [← ha]
  have hnat : ∀ m : ℕ, b ^ (m : ℤ) * a * b ^ (-(m : ℤ)) = z ^ (-(m : ℤ)) * a ∧
      b ^ (-(m : ℤ)) * a * b ^ (m : ℤ) = z ^ (m : ℤ) * a := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · calc b ^ ((m + 1 : ℕ) : ℤ) * a * b ^ (-((m + 1 : ℕ) : ℤ))
            = b * (b ^ (m : ℤ) * a * b ^ (-(m : ℤ))) * b⁻¹ := by
                rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add_one, zpow_add, zpow_neg_one]
                group
          _ = z ^ (-((m + 1 : ℕ) : ℤ)) * a := by
                rw [ih.1, ← mul_assoc b, ← hcomm (-(m : ℤ)) b, mul_assoc (z ^ (-(m : ℤ))) b a,
                  mul_assoc (z ^ (-(m : ℤ))) (b * a) b⁻¹, h1_pos, ← mul_assoc,
                  Nat.cast_add, Nat.cast_one, neg_add, zpow_add, zpow_neg_one]
      · calc b ^ (-((m + 1 : ℕ) : ℤ)) * a * b ^ ((m + 1 : ℕ) : ℤ)
            = b⁻¹ * (b ^ (-(m : ℤ)) * a * b ^ (m : ℤ)) * b := by
                rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add_one, zpow_add, zpow_neg_one]
                group
          _ = z ^ ((m + 1 : ℕ) : ℤ) * a := by
                rw [ih.2, ← mul_assoc b⁻¹, ← hcomm (m : ℤ) b⁻¹, mul_assoc (z ^ (m : ℤ)) b⁻¹ a,
                  mul_assoc (z ^ (m : ℤ)) (b⁻¹ * a) b, h1_neg, ← mul_assoc,
                  Nat.cast_add, Nat.cast_one, zpow_add_one]
  cases k with | ofNat m => exact (hnat m).1 | negSucc m => exact (hnat (m + 1)).2

/-- General conjugation $b^k a^m b^{-k} = (a^{p^{n - 2}})^{-k m} a^m$ for $k, m \in \mathbb{Z}$. -/
lemma zpow_b_mul_zpow_a_mul_zpow_neg_b {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b) (k m : ℤ) :
    b ^ k * a ^ m * b ^ (-k) = (a ^ (p ^ (n - 2))) ^ (-k * m) * a ^ m := by
  let z := a ^ (p ^ (n - 2))
  have hcomm : Commute (z ^ (-k)) a := (Subgroup.mem_center_iff.mp
    (Subgroup.zpow_mem _ (pow_prime_pow_sub_two_mem_center hp hn hab) (-k)) a).symm
  calc b ^ k * a ^ m * b ^ (-k) = (b ^ k * a * b ^ (-k)) ^ m := by
          simpa only [MulAut.conj_apply, zpow_neg] using map_zpow (MulAut.conj (b ^ k)) a m
    _ = z ^ (-k * m) * a ^ m := by
          rw [zpow_b_mul_a_mul_zpow_neg_b hp hn hab k, hcomm.mul_zpow m, ← zpow_mul]

private lemma zpow_neg_a_mul_b_mul_zpow_a {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b) (s : ℤ) :
    a ^ (-s) * b * a ^ s = (a ^ (p ^ (n - 2))) ^ (-s) * b := by
  let z := a ^ (p ^ (n - 2))
  have hb_mul : b * a ^ s = z ^ (-s) * a ^ s * b := by
    have h := zpow_b_mul_zpow_a_mul_zpow_neg_b hp hn hab 1 s
    simp only [zpow_one, neg_mul, one_mul] at h
    calc b * a ^ s = (b * a ^ s * b ^ (-1 : ℤ)) * b := by rw [zpow_neg_one]; group
      _ = z ^ (-s) * a ^ s * b := by rw [h]
  have hcomm : Commute (a ^ (-s)) (z ^ (-s)) := Subgroup.mem_center_iff.mp
    (Subgroup.zpow_mem _ (pow_prime_pow_sub_two_mem_center hp hn hab) (-s)) (a ^ (-s))
  calc a ^ (-s) * b * a ^ s = a ^ (-s) * (z ^ (-s) * a ^ s * b) := by rw [mul_assoc, hb_mul]
    _ = z ^ (-s) * b := by rw [← mul_assoc (a ^ (-s)), ← mul_assoc (a ^ (-s)), hcomm.eq,
        mul_assoc (z ^ (-s)), ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

/-- Power formula in $M_n(p)$: for all $\ell, j \in \mathbb{Z}$ and every integer $k \ge 1$,
$$(a^\ell b^j)^k = a^{k\ell} b^{kj} (a^{p^{n - 2}})^{-\frac{k(k - 1)}{2} j \ell}.$$ -/
theorem pow_zpow_mul_zpow_eq {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b)
    (l j : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    (a ^ l * b ^ j) ^ k = a ^ ((k : ℤ) * l) * b ^ ((k : ℤ) * j) *
      (a ^ (p ^ (n - 2))) ^ (-(((k * (k - 1) / 2 : ℕ) : ℤ) * j * l)) := by
  let z := a ^ (p ^ (n - 2)); have hz_center := pow_prime_pow_sub_two_mem_center hp hn hab
  have hz_comm : ∀ (e : ℤ) (g : ModularGroupOfOrderPrimePow p n), z ^ e * g = g * z ^ e :=
    fun e g ↦ (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz_center e) g).symm
  refine Nat.le_induction (by simp) (fun m _ ih ↦ ?_) k hk
  have htri : (m + 1) * ((m + 1) - 1) / 2 = m + m * (m - 1) / 2 := by
    have h2 : 2 * (m + m * (m - 1) / 2) = (m + 1) * ((m + 1) - 1) := by
      rw [mul_add, Nat.mul_div_cancel' (two_dvd_mul_pred m)]
      rcases m with _ | m'; · omega
      simp only [Nat.add_sub_cancel]; ring
    omega
  have hstep1 : b ^ j * a ^ ((m : ℤ) * l) =
      a ^ ((m : ℤ) * l) * b ^ j * z ^ (-j * ((m : ℤ) * l)) := by
    have hconj := zpow_b_mul_zpow_a_mul_zpow_neg_b hp hn hab j ((m : ℤ) * l)
    calc b ^ j * a ^ ((m : ℤ) * l) = (b ^ j * a ^ ((m : ℤ) * l) * b ^ (-j)) * b ^ j := by
            rw [mul_assoc (b ^ j * a ^ ((m : ℤ) * l)), zpow_neg, inv_mul_cancel, mul_one]
      _ = a ^ ((m : ℤ) * l) * b ^ j * z ^ (-j * ((m : ℤ) * l)) := by rw [hconj, mul_assoc, hz_comm]
  have ha1 : ∀ u₁ u₂ v₁ v₂ w₁ : ModularGroupOfOrderPrimePow p n,
      (u₁ * v₁) * (u₂ * v₂ * w₁) = u₁ * (v₁ * u₂) * v₂ * w₁ := fun _ _ _ _ _ ↦ by group
  have ha2 : ∀ u₁ u₂ v₁ v₂ w₁ w₂ : ModularGroupOfOrderPrimePow p n,
      u₁ * (u₂ * v₁ * w₂) * v₂ * w₁ = (u₁ * u₂) * (v₁ * (w₂ * v₂)) * w₁ :=
    fun _ _ _ _ _ _ ↦ by group
  have ha3 : ∀ u₁ v₁ v₂ w₁ w₂ : ModularGroupOfOrderPrimePow p n,
      u₁ * (v₁ * (v₂ * w₂)) * w₁ = u₁ * (v₁ * v₂) * (w₂ * w₁) := fun _ _ _ _ _ ↦ by group
  calc (a ^ l * b ^ j) ^ (m + 1) = (a ^ l * b ^ j) * (a ^ l * b ^ j) ^ m := pow_succ' _ m
    _ = a ^ l * (b ^ j * a ^ ((m : ℤ) * l)) * b ^ ((m : ℤ) * j) *
          z ^ (-(((m * (m - 1) / 2 : ℕ) : ℤ) * j * l)) := by rw [ih, ha1]
    _ = (a ^ l * a ^ ((m : ℤ) * l)) * (b ^ j * b ^ ((m : ℤ) * j)) *
          (z ^ (-j * ((m : ℤ) * l)) * z ^ (-(((m * (m - 1) / 2 : ℕ) : ℤ) * j * l))) := by
        rw [hstep1, ha2, hz_comm (-j * ((m : ℤ) * l)) (b ^ ((m : ℤ) * j)), ha3]
    _ = a ^ (((m + 1 : ℕ) : ℤ) * l) * b ^ (((m + 1 : ℕ) : ℤ) * j) *
          z ^ (-((((m + 1) * ((m + 1) - 1) / 2 : ℕ) : ℤ) * j * l)) := by
        rw [← zpow_add, ← zpow_add, ← zpow_add, htri]
        congr 1; · congr 1 <;> congr 1 <;> push_cast <;> ring
        · congr 1; push_cast; ring

end ConjugationAndPower

/-! #### 1.3 Lemmas 2.16–2.18 and 2.20 (`\label{orderpn-1inmnp}`–`\label{delta2SDn=deltaSDn}`) -/

section NormalGen

/-- Every finite normally generating subset $S \in \Gamma(M_n(p))$ contains an element of order
$p^{n - 1}$. -/
theorem exists_mem_orderOf_eq_of_mem_normalGenSets {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {S : Set (ModularGroupOfOrderPrimePow p n)}
    (hS : S ∈ Group.normalGenSets (ModularGroupOfOrderPrimePow p n)) :
    ∃ x ∈ S, orderOf x = p ^ (n - 1) := by
  have hn3 : 3 ≤ n := three_le_of_valid hn
  have hcard := natCard_modularGroupOfOrderPrimePow (p := p) hn3
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩
  let a : ModularGroupOfOrderPrimePow p n := SplitMetacyclicGroup.a _ _ _ _
  let b : ModularGroupOfOrderPrimePow p n := (SplitMetacyclicGroup.s _ _ _ _)⁻¹
  have hab := isModularStdGenPair_canonical hp hn3
  let π₁ : Multiplicative (ZMod (p ^ (n - 3 + 1))) →* Multiplicative (ZMod p) :=
    (ZMod.castHom (dvd_pow_self p (by omega : n - 3 + 1 ≠ 0)) (ZMod p)).toMultiplicative
  let χ : ModularGroupOfOrderPrimePow p n →* Multiplicative (ZMod p) :=
    π₁.comp ((MonoidHom.fst _ _).comp (abelianizationHom p (n - 3)))
  have hχa : χ a = Multiplicative.ofAdd (1 : ZMod p) := by
    change Multiplicative.ofAdd (ZMod.castHom (dvd_pow_self p (by omega : n - 3 + 1 ≠ 0))
      (ZMod p) (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (n - 3 + 1))) _ 1)) = _
    rw [map_one, map_one]
  have hχb : χ b = 1 := by
    have hχs : χ (SplitMetacyclicGroup.s (p ^ (n - 3 + 2)) p (scaleUnit p (n - 3))
        (scaleUnit_pow p (n - 3))) = 1 := by
      change Multiplicative.ofAdd (ZMod.castHom (dvd_pow_self p (by omega : n - 3 + 1 ≠ 0))
        (ZMod p) (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (n - 3 + 1))) _ 0)) = _
      rw [map_zero, map_zero, ofAdd_zero]
    dsimp only [b]; rw [map_inv, hχs, inv_one]
  have hχa_ne : χ a ≠ 1 := fun h0 ↦
    one_ne_zero (Multiplicative.ofAdd.injective ((hχa ▸ h0).trans ofAdd_zero.symm))
  have hnot_sub : ¬ S ⊆ (χ.ker : Set (ModularGroupOfOrderPrimePow p n)) := fun hsub ↦ by
    have hle := Subgroup.normalClosure_le_normal hsub
    rw [Group.normallyGenerates_iff.mp hS.2] at hle
    exact hχa_ne (MonoidHom.mem_ker.mp (hle (Subgroup.mem_top a)))
  obtain ⟨x, hxS, hxN⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨l, _, j, _, rfl⟩ := hab.exists_pow_mul_pow hp hn3 hcard x
  have hndvd_l : ¬ p ∣ l := fun ⟨q, hq⟩ ↦ hxN <| by
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_pow, map_pow, hχa, hχb, one_pow, mul_one,
      ← ofAdd_nsmul, nsmul_eq_mul, mul_one, hq, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      ofAdd_zero]
  refine ⟨a ^ l * b ^ j, hxS, ?_⟩
  have hbp1 := Eq.mpr (congrArg (fun k ↦ b ^ k = 1) hab.orderOf_b.symm) (pow_orderOf_eq_one b)
  have hzp1 := Eq.mpr (congrArg (fun k ↦ (a ^ (p ^ (n - 2))) ^ k = 1)
    (orderOf_z_eq_prime hp hn3 hab).symm) (pow_orderOf_eq_one _)
  have hxp_formula : (a ^ l * b ^ j) ^ p =
      a ^ ((p : ℤ) * l) * (a ^ (p ^ (n - 2))) ^ (-(((p * (p - 1) / 2 : ℕ) : ℤ) * j * l)) := by
    have h := pow_zpow_mul_zpow_eq hp hn hab (l : ℤ) (j : ℤ) hp.one_lt.le
    rw [zpow_mul b (p : ℤ) (j : ℤ), zpow_natCast b p, hbp1, one_zpow, mul_one] at h
    simpa only [zpow_natCast] using h
  have hord_xp : orderOf ((a ^ l * b ^ j) ^ p) = p ^ (n - 2) := by
    rcases hn with ⟨rfl, hn4⟩ | ⟨hp_odd, _⟩
    · rw [show 2 * (2 - 1) / 2 = 1 by decide, Nat.cast_one, one_mul] at hxp_formula
      let u : ℤ := (l : ℤ) * (1 - (2 ^ (n - 3) : ℤ) * j)
      have heq_a : (a ^ l * b ^ j) ^ 2 = a ^ (2 * u) := by
        rw [hxp_formula, ← zpow_natCast, ← zpow_mul, ← zpow_add]; congr 1
        rw [show ((2 ^ (n - 2) : ℕ) : ℤ) = 2 * (2 ^ (n - 3) : ℤ) by
          rw [show n - 2 = n - 3 + 1 by omega, pow_succ']; push_cast; ring]
        dsimp only [u]; ring
      have hu_odd : Odd u := (Int.odd_iff.mpr (by
        have := Nat.mod_two_ne_zero.mp fun h0 ↦ hndvd_l (Nat.dvd_of_mod_eq_zero h0); omega)).mul
        (odd_one.sub_even (Even.mul_right
          (even_iff_two_dvd.mpr (dvd_pow_self (2 : ℤ) (by omega))) _))
      have hcop : Nat.Coprime u.natAbs (2 ^ (n - 1)) :=
        (Nat.coprime_pow_right_iff (by omega : 0 < n - 1) _ 2).mpr <| by
          rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
          exact fun hdvd ↦ (Int.not_even_iff_odd.mpr hu_odd)
            (even_iff_two_dvd.mpr (Int.natCast_dvd.mpr hdvd))
      rw [heq_a, show (2 : ℤ) * u = u * (2 : ℕ) by ring, zpow_mul, zpow_natCast,
        orderOf_pow' (a ^ u) (by decide), orderOf_zpow a u, hab.orderOf_a,
        Nat.gcd_comm (2 ^ (n - 1)), hcop.gcd_eq_one, Nat.div_one,
        Nat.gcd_eq_right (dvd_pow_self 2 (by omega : n - 1 ≠ 0)),
        show 2 ^ (n - 1) / 2 = 2 ^ (n - 2) by
          rw [show n - 1 = n - 2 + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide)]]
    · obtain ⟨m, hm⟩ := Nat.Odd.sub_odd hp_odd odd_one
      obtain ⟨q, hq⟩ : p ∣ p * (p - 1) / 2 := ⟨m, by
        rw [hm, show p * (m + m) = 2 * (p * m) by ring, Nat.mul_div_cancel_left _ (by decide)]⟩
      have hz_tri : (a ^ (p ^ (n - 2))) ^ (-(((p * (p - 1) / 2 : ℕ) : ℤ) * j * l)) = 1 := by
        rw [hq, Nat.cast_mul, show -(((p : ℤ) * q) * j * l) = (p : ℤ) * (-(q * j * l)) by ring,
          zpow_mul, zpow_natCast, hzp1, one_zpow]
      rw [hz_tri, mul_one, zpow_mul, zpow_natCast, zpow_natCast] at hxp_formula
      have hcop := (hp.coprime_iff_not_dvd.mpr hndvd_l).symm.pow_right (n - 2)
      have hord_ap : orderOf (a ^ p) = p ^ (n - 2) := by
        rw [orderOf_pow' a hp.ne_zero, hab.orderOf_a,
          Nat.gcd_eq_right (dvd_pow_self p (by omega : n - 1 ≠ 0)),
          show p ^ (n - 1) / p = p ^ (n - 2) by
            rw [show n - 1 = n - 2 + 1 by omega, pow_succ, Nat.mul_div_cancel _ hp.pos]]
      have : Finite (ModularGroupOfOrderPrimePow p n) := finite hp (n - 3)
      rw [hxp_formula, orderOf_pow (a ^ p), hord_ap, Nat.gcd_comm, hcop.gcd_eq_one, Nat.div_one]
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ orderOf_dvd_natCard (a ^ l * b ^ j))
  have hm_pos : 1 ≤ m := by
    by_contra hm0; rw [show m = 0 by omega, pow_zero] at hm
    have h1 : orderOf ((a ^ l * b ^ j) ^ p) = 1 := by
      rw [orderOf_pow' _ hp.ne_zero, hm, Nat.gcd_one_left, Nat.div_one]
    rw [hord_xp] at h1; have := Nat.le_self_pow (by omega : n - 2 ≠ 0) p; have := hp.two_le; omega
  have hm_div : p ^ m / p = p ^ (m - 1) := by
    conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ]; exact Nat.mul_div_cancel _ hp.pos
  rw [orderOf_pow' _ hp.ne_zero, hm, Nat.gcd_eq_right (dvd_pow_self p (by omega : m ≠ 0)),
    hm_div] at hord_xp
  rw [hm, show m = n - 1 by have := Nat.pow_right_injective hp.two_le hord_xp; omega]

/-- Every element of order $p^{n - 1}$ in $M_n(p)$ extends to a modular standard generator pair. -/
theorem exists_isModularStdGenPair_of_orderOf {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {x : ModularGroupOfOrderPrimePow p n} (hx : orderOf x = p ^ (n - 1)) :
    ∃ y : ModularGroupOfOrderPrimePow p n, IsModularStdGenPair p n x y := by
  have hn3 := three_le_of_valid hn
  obtain ⟨y, hy_ord, hy_conj⟩ := exists_complement_generator hp (n - 3) (by rw [hx]; congr 1; omega)
  exact ⟨y, hx, hy_ord, by rw [hy_conj, show n - 3 + 1 = n - 2 by omega]⟩

/-- Every finite normally generating subset $S \in \Gamma(M_n(p))$ contains $x$ and $x^\ell y^j$
for some standard generator pair $(x, y)$ of $M_n(p)$ and some $0 \le \ell < p^{n - 1}$,
$0 < j < p$. -/
theorem exists_isModularStdGenPair_subset_normalGenSets {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {S : Set (ModularGroupOfOrderPrimePow p n)}
    (hS : S ∈ Group.normalGenSets (ModularGroupOfOrderPrimePow p n)) :
    ∃ x y : ModularGroupOfOrderPrimePow p n, IsModularStdGenPair p n x y ∧ x ∈ S ∧
        ∃ l < p ^ (n - 1), ∃ j, 0 < j ∧ j < p ∧ x ^ l * y ^ j ∈ S := by
  have hn3 := three_le_of_valid hn; have hcard := natCard_modularGroupOfOrderPrimePow (p := p) hn3
  obtain ⟨x, hxS, hx_ord⟩ := exists_mem_orderOf_eq_of_mem_normalGenSets hp hn hS
  obtain ⟨y, hxy⟩ := exists_isModularStdGenPair_of_orderOf hp hn hx_ord
  have hx_idx : (Subgroup.zpowers x).index = p := by
    have hmul := (Subgroup.zpowers x).card_mul_index
    rw [Nat.card_zpowers, hx_ord, hcard,
      show p ^ n = p ^ (n - 1) * p by rw [← pow_succ]; congr 1; omega] at hmul
    exact Nat.mul_left_cancel (pow_pos hp.pos _) hmul
  have : Fact p.Prime := ⟨hp⟩; have : Finite (ModularGroupOfOrderPrimePow p n) := finite hp (n - 3)
  have hx_norm := ((isPGroup p (n - 3) : IsPGroup p _).normal_and_index_eq_prime_of_isCoatom
    (Subgroup.isCoatom_of_index_prime (hx_idx.symm ▸ hp))).1
  have hnot_sub : ¬ S ⊆ (Subgroup.zpowers x : Set _) := fun hsub ↦ by
    have hle := Subgroup.normalClosure_le_normal hsub
    rw [Group.normallyGenerates_iff.mp hS.2] at hle
    exact hxy.b_notMem_zpowers_a hp hn3 (hle (Subgroup.mem_top y))
  obtain ⟨s, hsS, hs_notMem⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨l, hl, j, hj, rfl⟩ := hxy.exists_pow_mul_pow hp hn3 hcard s
  have hj0 : 0 < j := by
    by_contra hjle; rw [show j = 0 by omega, pow_zero, mul_one] at hs_notMem
    exact hs_notMem (pow_mem (Subgroup.mem_zpowers x) l)
  exact ⟨x, y, hxy, hxS, l, hl, j, hj0, hj, hsS⟩

/-- Any pair $\{a, a^\ell b^j\}$ built from a modular standard generator pair $(a, b)$ with
$0 < j < p$ belongs to $\Gamma_2(M_n(p))$. -/
theorem pair_mem_normalGenSetsBounded_two {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b)
    (l : ℕ) {j : ℕ} (hj0 : 0 < j) (hjp : j < p) :
    ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow p n)) ∈
      Group.normalGenSetsBounded (ModularGroupOfOrderPrimePow p n) 2 := by
  have hn3 := three_le_of_valid hn
  have : Finite (ModularGroupOfOrderPrimePow p n) := finite hp (n - 3)
  refine ⟨(Set.finite_singleton _).insert _, (Set.ncard_insert_le _ _).trans (by simp), ?_⟩
  rw [Group.normallyGenerates_iff, eq_top_iff,
    ← hab.closure_eq_top hp hn3 (natCard_modularGroupOfOrderPrimePow hn3), Subgroup.closure_le]
  let K := Subgroup.closure ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow p n))
  have hbjK : b ^ j ∈ K := by
    simpa only [inv_mul_cancel_left] using mul_mem
      (inv_mem (pow_mem (Subgroup.subset_closure (by simp) : a ∈ K) l))
      (Subgroup.subset_closure (by simp) : a ^ l * b ^ j ∈ K)
  have hord_bj : orderOf (b ^ j) = p := by
    rw [orderOf_pow' b hj0.ne', hab.orderOf_b,
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj0 hjp)).gcd_eq_one, Nat.div_one]
  have hzbj : Subgroup.zpowers (b ^ j) = Subgroup.zpowers b :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers b) j))
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hord_bj, hab.orderOf_b])
  have hbK : b ∈ K := Subgroup.zpowers_le.mpr hbjK (hzbj.symm ▸ Subgroup.mem_zpowers b)
  rintro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hx1
  · exact Subgroup.subset_normalClosure (by simp)
  · rw [Set.mem_singleton_iff.mp hx1]; exact Subgroup.closure_le_normalClosure hbK

/-- Every finite normally generating subset of $M_n(p)$ contains a normally generating subset of
cardinality at most $2$, so $\Delta_2(M_n(p)) = \Delta(M_n(p))$. -/
theorem boundedConjDiameter_two_eq_conjugacyDiameter {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n)) :
    Group.boundedConjDiameter (ModularGroupOfOrderPrimePow p n) 2 =
      Group.conjugacyDiameter (ModularGroupOfOrderPrimePow p n) := by
  refine Group.boundedConjDiameter_eq_conjugacyDiameter_of_exists_subset _ 2 fun S hS ↦ ?_
  obtain ⟨x, y, hxy, hxS, l, _, j, hj0, hjp, hxyS⟩ :=
    exists_isModularStdGenPair_subset_normalGenSets hp hn hS
  refine ⟨{x, x ^ l * y ^ j}, fun w hw ↦ (Set.mem_insert_iff.mp hw).elim (· ▸ hxS)
    (fun h ↦ Set.mem_singleton_iff.mp h ▸ hxyS),
    pair_mem_normalGenSetsBounded_two hp hn hxy l hj0 hjp⟩

end NormalGen

/-! #### 1.4 Lemma 2.19 (`\label{Mnp7-1}`, parts (i)–(iv)) -/

section ConjugacyClasses

/-- Conjugacy characterization $g^{-1} x g = w$. -/
lemma isConj_iff_exists_inv_mul_mul {G : Type*} [Group G] (x w : G) :
    IsConj x w ↔ ∃ g : G, g⁻¹ * x * g = w := by
  rw [isConj_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c⁻¹, by simpa using hc⟩, fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by simpa using hg⟩⟩

private lemma isConj_inv_iff {G : Type*} [Group G] (x w : G) : IsConj x⁻¹ w ↔ IsConj x w⁻¹ := by
  simp only [isConj_iff_exists_inv_mul_mul]
  constructor <;> rintro ⟨g, hg⟩ <;> refine ⟨g, ?_⟩
  · calc g⁻¹ * x * g = (g⁻¹ * x⁻¹ * g)⁻¹ := by group
      _ = w⁻¹ := by rw [hg]
  · calc g⁻¹ * x⁻¹ * g = (g⁻¹ * x * g)⁻¹ := by group
      _ = (w⁻¹)⁻¹ := by rw [hg]
      _ = w := inv_inv w

/-- Conjugacy class of $a$ in $M_n(p)$:
$\mathrm{Conj}_G(a) = \{z^r a \mid 0 \le r < p\}$ where $z = a^{p^{n - 2}}$. -/
theorem setOf_isConj_a {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b) :
    {w : ModularGroupOfOrderPrimePow p n | IsConj a w} =
      {w | ∃ r < p, w = (a ^ (p ^ (n - 2))) ^ r * a} := by
  have hn3 := three_le_of_valid hn
  ext w; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isConj_iff_exists_inv_mul_mul]
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨s, _, r, hr, rfl⟩ :=
      hab.exists_pow_mul_pow hp hn3 (natCard_modularGroupOfOrderPrimePow hn3) g
    have ha_s : a ^ (-(s : ℤ)) * a * a ^ (s : ℤ) = a := by
      rw [← ((Commute.refl a).zpow_right _).eq, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero,
        mul_one]
    refine ⟨r, hr, ?_⟩
    calc (a ^ s * b ^ r)⁻¹ * a * (a ^ s * b ^ r)
        = b ^ (-(r : ℤ)) * (a ^ (-(s : ℤ)) * a * a ^ (s : ℤ)) * b ^ (r : ℤ) := by
            simp only [mul_inv_rev, zpow_neg, zpow_natCast]; group
      _ = (a ^ (p ^ (n - 2))) ^ r * a := by
            rw [ha_s, show b ^ (-(r : ℤ)) * a * b ^ (r : ℤ) =
              b ^ (-(r : ℤ)) * a * b ^ (-(-(r : ℤ))) by rw [neg_neg],
              zpow_b_mul_a_mul_zpow_neg_b hp hn hab (-(r : ℤ)), neg_neg, zpow_natCast]
  · rintro ⟨r, _, rfl⟩
    exact ⟨b ^ r, by
      rw [← zpow_natCast b r, ← zpow_neg, show b ^ (-(r : ℤ)) * a * b ^ (r : ℤ) =
          b ^ (-(r : ℤ)) * a * b ^ (-(-(r : ℤ))) by rw [neg_neg],
        zpow_b_mul_a_mul_zpow_neg_b hp hn hab (-(r : ℤ)), neg_neg, zpow_natCast]⟩

/-- Conjugacy class of $a^\ell b^j$ in $M_n(p)$ for all $\ell \in \mathbb{N}$ and $0 < j < p$:
$\mathrm{Conj}_G(a^\ell b^j) = \{z^r a^\ell b^j \mid 0 \le r < p\}$. -/
theorem setOf_isConj_pow_mul_pow {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b)
    (l : ℕ) {j : ℕ} (hj0 : 0 < j) (hjp : j < p) :
    {w : ModularGroupOfOrderPrimePow p n | IsConj (a ^ l * b ^ j) w} =
      {w | ∃ r < p, w = (a ^ (p ^ (n - 2))) ^ r * a ^ l * b ^ j} := by
  have hn3 := three_le_of_valid hn; have : Fact p.Prime := ⟨hp⟩
  let z := a ^ (p ^ (n - 2)); have hz_ord := orderOf_z_eq_prime hp hn3 hab
  have hz_center := pow_prime_pow_sub_two_mem_center hp hn hab
  have hconj_a_s : ∀ s : ℤ,
      a ^ (-s) * (a ^ l * b ^ j) * a ^ s = z ^ (-s * (j : ℤ)) * a ^ l * b ^ j := fun s ↦ by
    have hcomm : Commute (z ^ (-s)) b :=
      (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz_center (-s)) b).symm
    have hconj1 : a ^ (-s) * b ^ (j : ℤ) * a ^ s = z ^ (-s * (j : ℤ)) * b ^ (j : ℤ) := by
      calc a ^ (-s) * b ^ (j : ℤ) * a ^ s = (a ^ (-s) * b * a ^ s) ^ (j : ℤ) := by
              simpa only [MulAut.conj_apply, inv_inv, zpow_neg] using
                map_zpow (MulAut.conj (a ^ (-s))) b (j : ℤ)
        _ = z ^ (-s * (j : ℤ)) * b ^ (j : ℤ) := by
            rw [zpow_neg_a_mul_b_mul_zpow_a hp hn hab s, hcomm.mul_zpow, ← zpow_mul]
    have hcomm_a : a ^ (-s) * a ^ l * a ^ s = a ^ l := by
      rw [← zpow_natCast a l, ← zpow_add, ← zpow_add]; simp
    have hcomm_z : Commute (a ^ l) (z ^ (-s * (j : ℤ))) :=
      Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz_center (-s * (j : ℤ))) (a ^ l)
    calc a ^ (-s) * (a ^ l * b ^ j) * a ^ s
        = (a ^ (-s) * a ^ l * a ^ s) * (a ^ (-s) * b ^ (j : ℤ) * a ^ s) := by
            rw [zpow_natCast]; group
      _ = z ^ (-s * (j : ℤ)) * a ^ l * b ^ j := by
            rw [hcomm_a, hconj1, zpow_natCast, ← mul_assoc, hcomm_z.eq]
  ext w; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isConj_iff_exists_inv_mul_mul]
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨s, _, t, _, rfl⟩ :=
      hab.exists_pow_mul_pow hp hn3 (natCard_modularGroupOfOrderPrimePow hn3) g
    have hbt_al : b ^ (-(t : ℤ)) * a ^ l * b ^ (t : ℤ) = z ^ ((t : ℤ) * l) * a ^ l := by
      simpa only [neg_neg, zpow_natCast] using
        zpow_b_mul_zpow_a_mul_zpow_neg_b hp hn hab (-(t : ℤ)) (l : ℤ)
    have hcomm_zb : Commute (b ^ (-(t : ℤ))) (z ^ (-(s : ℤ) * (j : ℤ))) :=
      Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz_center (-(s : ℤ) * (j : ℤ))) _
    have hbj_conj : b ^ (-(t : ℤ)) * b ^ j * b ^ (t : ℤ) = b ^ j := by
      rw [← zpow_natCast b j, ← zpow_add, ← zpow_add]; simp
    have hconj2 : (a ^ s * b ^ t)⁻¹ * (a ^ l * b ^ j) * (a ^ s * b ^ t) =
        z ^ ((t : ℤ) * l - (s : ℤ) * j) * a ^ l * b ^ j := by
      calc (a ^ s * b ^ t)⁻¹ * (a ^ l * b ^ j) * (a ^ s * b ^ t)
          = b ^ (-(t : ℤ)) * (a ^ (-(s : ℤ)) * (a ^ l * b ^ j) * a ^ (s : ℤ)) * b ^ (t : ℤ) := by
              simp only [mul_inv_rev, zpow_neg, zpow_natCast]; group
        _ = z ^ (-(s : ℤ) * (j : ℤ)) * (b ^ (-(t : ℤ)) * a ^ l * b ^ (t : ℤ)) *
              (b ^ (-(t : ℤ)) * b ^ j * b ^ (t : ℤ)) := by
              rw [hconj_a_s, ← mul_assoc (b ^ (-(t : ℤ))), ← mul_assoc (b ^ (-(t : ℤ))),
                hcomm_zb.eq]; group
        _ = z ^ ((t : ℤ) * l - (s : ℤ) * j) * a ^ l * b ^ j := by
              rw [hbt_al, hbj_conj, ← mul_assoc (z ^ (-(s : ℤ) * (j : ℤ))), ← zpow_add,
                show -(s : ℤ) * j + (t : ℤ) * l = (t : ℤ) * l - (s : ℤ) * j by ring]
    obtain ⟨r, hr, hzr⟩ := zpow_z_eq_pow_mod hp hz_ord ((t : ℤ) * l - (s : ℤ) * j)
    exact ⟨r, hr, hconj2.trans (by rw [hzr])⟩
  · rintro ⟨r, _, rfl⟩
    have hj_ne0 : (j : ZMod p) ≠ 0 := fun h0 ↦
      (Nat.not_dvd_of_pos_of_lt hj0 hjp) ((ZMod.natCast_eq_zero_iff j p).mp h0)
    let s : ℕ := (-(r : ZMod p) * (j : ZMod p)⁻¹).val; refine ⟨a ^ s, ?_⟩
    have hzs : z ^ (-(s : ℤ) * (j : ℤ)) = z ^ r := by
      rw [← zpow_natCast z r, zpow_eq_zpow_iff_modEq, hz_ord, ← ZMod.intCast_eq_intCast_iff]
      push_cast; simp only [s, ZMod.natCast_zmod_val]
      rw [show -(-(r : ZMod p) * (j : ZMod p)⁻¹) * (j : ZMod p) =
        (r : ZMod p) * ((j : ZMod p)⁻¹ * (j : ZMod p)) by ring, inv_mul_cancel₀ hj_ne0, mul_one]
    rw [← zpow_natCast a s, ← zpow_neg, hconj_a_s (s : ℤ), hzs]

/-- Conjugacy class of $a^{-1}$ in $M_n(p)$:
$\mathrm{Conj}_G(a^{-1}) = \{z^r a^{-1} \mid 0 \le r < p\}$. -/
theorem setOf_isConj_a_inv {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b) :
    {w : ModularGroupOfOrderPrimePow p n | IsConj a⁻¹ w} =
      {w | ∃ r < p, w = (a ^ (p ^ (n - 2))) ^ r * a⁻¹} := by
  have hn3 := three_le_of_valid hn; let z := a ^ (p ^ (n - 2))
  have hz_ord := orderOf_z_eq_prime hp hn3 hab
  have hz_center := pow_prime_pow_sub_two_mem_center hp hn hab
  ext w; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isConj_inv_iff]
  have hw := Set.ext_iff.mp (setOf_isConj_a hp hn hab) w⁻¹; simp only [Set.mem_ofPred_eq] at hw
  rw [hw]; constructor
  · rintro ⟨r₀, _, hr₀_eq⟩; obtain ⟨r, hr, hzr⟩ := zpow_z_eq_pow_mod hp hz_ord (-(r₀ : ℤ))
    have hcomm : Commute a⁻¹ (z ^ (-(r₀ : ℤ))) :=
      Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz_center (-(r₀ : ℤ))) a⁻¹
    exact ⟨r, hr, by
      rw [← inv_inv w, hr₀_eq, mul_inv_rev, ← zpow_natCast z r₀, ← zpow_neg, hcomm.eq, hzr]⟩
  · rintro ⟨r, _, rfl⟩; obtain ⟨r₀, hr₀, hzr₀⟩ := zpow_z_eq_pow_mod hp hz_ord (-(r : ℤ))
    have hcomm : Commute a (z ^ (-(r : ℤ))) :=
      Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz_center (-(r : ℤ))) a
    exact ⟨r₀, hr₀, by rw [mul_inv_rev, inv_inv, ← zpow_natCast z r, ← zpow_neg, hcomm.eq, hzr₀]⟩

/-- Conjugacy class of $(a^\ell b^j)^{-1}$ in $M_n(p)$ for all $\ell \in \mathbb{N}$ and
$0 < j < p$: $\mathrm{Conj}_G((a^\ell b^j)^{-1}) = \{z^r a^{-\ell} b^{-j} \mid 0 \le r < p\}$. -/
theorem setOf_isConj_pow_mul_pow_inv {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b)
    (l : ℕ) {j : ℕ} (hj0 : 0 < j) (hjp : j < p) :
    {w : ModularGroupOfOrderPrimePow p n | IsConj (a ^ l * b ^ j)⁻¹ w} =
      {w | ∃ r < p, w = (a ^ (p ^ (n - 2))) ^ r * (a ^ l)⁻¹ * (b ^ j)⁻¹} := by
  have hn3 := three_le_of_valid hn; let z := a ^ (p ^ (n - 2))
  have hz_ord := orderOf_z_eq_prime hp hn3 hab
  have hz_center := pow_prime_pow_sub_two_mem_center hp hn hab
  have hinv_ab : (a ^ l * b ^ j)⁻¹ = z ^ (-(j : ℤ) * l) * (a ^ l)⁻¹ * (b ^ j)⁻¹ := by
    have hconj := zpow_b_mul_zpow_a_mul_zpow_neg_b hp hn hab (-(j : ℤ)) (-(l : ℤ))
    rw [neg_neg, show (j : ℤ) * -(l : ℤ) = -(j : ℤ) * l by ring] at hconj
    calc (a ^ l * b ^ j)⁻¹ = (b ^ (-(j : ℤ)) * a ^ (-(l : ℤ)) * b ^ (j : ℤ)) * b ^ (-(j : ℤ)) := by
            rw [mul_inv_rev, ← zpow_natCast b j, ← zpow_natCast a l, ← zpow_neg, ← zpow_neg,
              mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
      _ = z ^ (-(j : ℤ) * l) * (a ^ l)⁻¹ * (b ^ j)⁻¹ := by
            rw [hconj, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_assoc]
  ext w; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isConj_inv_iff]
  have hw := Set.ext_iff.mp (setOf_isConj_pow_mul_pow hp hn hab l hj0 hjp) w⁻¹
  simp only [Set.mem_ofPred_eq] at hw; rw [hw]; constructor
  · rintro ⟨r₀, _, hr₀_eq⟩
    obtain ⟨r, hr, hzr⟩ := zpow_z_eq_pow_mod hp hz_ord (-(r₀ : ℤ) - (j : ℤ) * l)
    have hcomm : Commute ((a ^ l * b ^ j)⁻¹) (z ^ (-(r₀ : ℤ))) :=
      Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz_center (-(r₀ : ℤ))) _
    exact ⟨r, hr, by rw [← inv_inv w, hr₀_eq, mul_assoc, mul_inv_rev, ← zpow_natCast z r₀,
        ← zpow_neg, hcomm.eq, hinv_ab, ← mul_assoc, ← mul_assoc, ← zpow_add,
        show -(r₀ : ℤ) + -(j : ℤ) * l = -(r₀ : ℤ) - (j : ℤ) * l by ring, hzr]⟩
  · rintro ⟨r, _, rfl⟩
    obtain ⟨r₀, hr₀, hzr₀⟩ := zpow_z_eq_pow_mod hp hz_ord (-(r : ℤ) - (j : ℤ) * l)
    have hinv_rev : (a ^ l)⁻¹ * (b ^ j)⁻¹ = z ^ ((j : ℤ) * l) * (a ^ l * b ^ j)⁻¹ := by
      rw [hinv_ab, ← mul_assoc, ← mul_assoc, ← zpow_add,
        show (j : ℤ) * l + -(j : ℤ) * l = 0 by ring, zpow_zero, one_mul]
    have hcomm_ab : Commute (a ^ l * b ^ j) (z ^ (-(r : ℤ) - (j : ℤ) * l)) :=
      Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz_center (-(r : ℤ) - (j : ℤ) * l)) _
    exact ⟨r₀, hr₀, by rw [← zpow_natCast z r, mul_assoc (z ^ (r : ℤ)), hinv_rev, ← mul_assoc,
        ← zpow_add, mul_inv_rev, inv_inv, ← zpow_neg,
        show -((r : ℤ) + (j : ℤ) * l) = -(r : ℤ) - (j : ℤ) * l by ring, hcomm_ab.eq,
        hzr₀, mul_assoc]⟩

end ConjugacyClasses

end Modular

end Papers.arxiv_2401_09645

end
