module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Pavez-Cornejo, "On the
   abelianization of certain groups of formal power series", arXiv:2407.14019,
   https://arxiv.org/abs/2407.14019v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.Index
public import Papers.arxiv_2407_14019.JenningsQuotients

import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Reduction Quotient `\Gamma_k` and the Free Quotient `\mathcal{J}_k^{2k}(R)`

This module formalizes two algebraic pillars from Section 3 of `arXiv:2407.14019` (`v1`), proved
under standard Lean axioms:

1. From Section 3.2, the normal subgroup `reductionSubgroup R k hk`
   (`H_k ≤ \mathcal{J}_k^{c_k}(R)`), the quotient group `GammaGroup R k hk`
   (`\Gamma_k = \mathcal{J}_k^{c_k}(R) / H_k`), invariant coordinate projections (`exactCoeff`,
   `modTwoCoeff`, `zmodTwoCoeff`), and the `R`-module structure on `gammaTwoMulSubgroup R k hk`
   (`p'(\mathcal{J}_{2k}^{c_k}(R))`).
2. From Section 3.4, the commutative group structure and multiplication formula on
   `JenningsQuot R k (2 * k)` (`\mathcal{J}_k^{2k}(R)`), the residue homomorphism
   `jenningsResidueHom` (`\psi : \mathcal{J}_k^{2k}(R) → R^k`), its sharp injectivity criterion
   requiring `2` to be regular (plus a characteristic-`2` counterexample over `\mathbb{F}_2` at
   `k = 3`), `\mathbb{Z}^k / \mathrm{Im}(\psi) ≃+ \mathbb{Z}/2\mathbb{Z}`, and
   `JenningsQuot ℤ k (2 * k) ≃* Multiplicative (Fin k → ℤ)`.

## Main declarations

* `Papers.arxiv_2407_14019.reductionSubgroup`, `Papers.arxiv_2407_14019.GammaGroup`,
  `Papers.arxiv_2407_14019.gammaMk`, and `Papers.arxiv_2407_14019.jkToGamma`.
* `Papers.arxiv_2407_14019.GammaGroup.exactCoeff`,
  `Papers.arxiv_2407_14019.GammaGroup.modTwoCoeff`,
  `Papers.arxiv_2407_14019.GammaGroup.zmodTwoCoeff`, and
  `Papers.arxiv_2407_14019.GammaGroup.ext_coords`.
* `Papers.arxiv_2407_14019.gammaTwoMulSubgroup`,
  `Papers.arxiv_2407_14019.GammaGroup.ofCoeffs_mul_ofCoeffs`, and
  `Papers.arxiv_2407_14019.instModuleGammaTwoMulSubgroup`.
* `Papers.arxiv_2407_14019.jenningsResidueHom`,
  `Papers.arxiv_2407_14019.jenningsResidueHom_injective`,
  `Papers.arxiv_2407_14019.not_exists_injective_jenningsQuot_zmod_two_three`,
  `Papers.arxiv_2407_14019.jenningsResidueQuotientIntEquiv`,
  `Papers.arxiv_2407_14019.jenningsQuotTwoMulIntEquiv`, and
  `Papers.arxiv_2407_14019.jenningsQuotTwoMulIntAddEquiv`.

## Source correspondence

* Section 3.2, `H_k` and Proposition 3.2.1 (`reductionSubgroup`), Proposition 3.2.2
  (`instNormalReductionSubgroup`), `\Gamma_k` (`GammaGroup`, `gammaMk`, `jkToGamma`),
  Proposition 3.2.4 (`GammaGroup.ofCoeffs_mul_ofCoeffs`), and the `R`-module structure on
  `p'(\mathcal{J}_{2k}^{c_k}(R))` (`gammaTwoMulSubgroup`, `instModuleGammaTwoMulSubgroup`).
* Section 3.4, Proposition 3.4.3 (`jenningsResidueHom`, `jenningsResidueHom_injective`,
  `jenningsResidueRangeEquiv`, `not_exists_injective_jenningsQuot_zmod_two_three`) and
  Corollary 3.4.4 (`jenningsResidueQuotientIntEquiv`, `jenningsResidueRange_index`,
  `jenningsQuotTwoMulIntEquiv`, `jenningsQuotTwoMulIntAddEquiv`).

## Formalization Notes

* Section 3.4, Proposition 3.4.3 (`arXiv:2407.14019v2`, line 1216, under "Let `R` be a domain" on
  line 1188): deducing `\alpha_{2k-1} = 0` from `2 \alpha_{2k-1} = 0` requires `(2 : R) ≠ 0`. Over
  `R = \mathbb{F}_2` (`ZMod 2`) at `k = 3`, `(x + x^3 + O(x^6))^2 = x + x^5 + O(x^6)` has order `4`
  in `\mathcal{J}_3^6(\mathbb{F}_2)` while `\mathbb{F}_2^3` has exponent `2`, so no injective
  homomorphism `\mathcal{J}_3^6(\mathbb{F}_2) → \mathbb{F}_2^3` exists
  (`not_exists_injective_jenningsQuot_zmod_two_three`). Adding `(2 : R) ≠ 0` gives the sharp
  repaired statement (`jenningsResidueHom_injective`, `jenningsResidueHom_injective_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2407_14019

open PowerSeries
open scoped commutatorElement

/-! ### Arithmetic inequalities and `JenningsQuot` identity helpers -/

/-- Every `k : ℕ` satisfies `k ≤ reductionBound k`. -/
theorem le_reductionBound (k : ℕ) : k ≤ reductionBound k := by
  have := (reductionBound_bounds k).1; omega

/-- Every `k : ℕ` satisfies `2 * k < reductionBound k`. -/
theorem two_mul_lt_reductionBound (k : ℕ) : 2 * k < reductionBound k := by
  have := (reductionBound_bounds k).1; omega

/-- Every `k : ℕ` satisfies `commutatorBound k < 2 * reductionBound k - 1`. -/
theorem commutatorBound_lt_two_mul_reductionBound_sub_one (k : ℕ) :
    commutatorBound k < 2 * reductionBound k - 1 := by
  rw [commutatorBound_def, reductionBound_def]; split_ifs <;> omega

/-- Every `k : ℕ` satisfies `commutatorBound k ≤ k + reductionBound k`. -/
theorem commutatorBound_le_add_reductionBound (k : ℕ) :
    commutatorBound k ≤ k + reductionBound k := by
  rw [commutatorBound_def, reductionBound_def]; split_ifs <;> omega

/-- For `2 ≤ k`, `reductionBound k ≤ 4 * k - 1`. -/
theorem reductionBound_le_four_mul_sub_one {k : ℕ} (hk : 2 ≤ k) :
    reductionBound k ≤ 4 * k - 1 := by
  rw [reductionBound_def]; split_ifs <;> omega

/-- Evaluating `JenningsQuot.coeff` at `1` in degree `2 ≤ i < l` yields `0`. -/
@[simp]
theorem JenningsQuot.coeff_one {R : Type*} [CommRing R] {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l)
    {i : ℕ} (hi2 : 2 ≤ i) (hil : i < l) :
    JenningsQuot.coeff i hil (1 : JenningsQuot R k l) hk hkl = 0 := by
  change PowerSeries.coeff i (1 : Jk R k).1.val = 0
  rw [Subgroup.coe_one, JenningsGroup.one_val, coeff_X, ite_eq_right (by omega)]

/-- Evaluating `JenningsQuot.ofCoeffs` at the zero function yields `1`. -/
@[simp]
theorem JenningsQuot.ofCoeffs_zero {R : Type*} [CommRing R] {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) :
    JenningsQuot.ofCoeffs k l hk (0 : ℕ → R) = 1 := by
  apply JenningsQuot.ext_coeff hk hkl; intro i hik hil
  rw [JenningsQuot.coeff_ofCoeffs hk hkl _ hik hil, Pi.zero_apply,
    JenningsQuot.coeff_one hk hkl (hk.trans hik) hil]

/-! ### The normal subgroup `reductionSubgroup` (`H_k`) -/

section ReductionHelpers

variable {R : Type*} [CommRing R] {k : ℕ}

private theorem mem_jenningsSubgroup_reductionBound_of_coeff_zero (f : Jk R k)
    (hf : ∀ i, k ≤ i → i < reductionBound k → PowerSeries.coeff i f.1.val = 0) :
    f.1 ∈ jenningsSubgroup R (reductionBound k) := by
  rw [mem_jenningsSubgroup_iff_coeff]; intro i hi2 hid
  rcases lt_or_ge i k with hik | hik
  · exact mem_jenningsSubgroup_iff_coeff.mp f.2 i hi2 hik
  · exact hf i hik hid

private theorem coeff_mul_of_mem_reductionBound (hk : 2 ≤ k) {f g : Jk R k}
    (hf : f.1 ∈ jenningsSubgroup R (reductionBound k))
    (hg : g.1 ∈ jenningsSubgroup R (reductionBound k)) {i : ℕ} (hi2 : 2 ≤ i)
    (hic : i < commutatorBound k) :
    PowerSeries.coeff i (f * g).1.val =
      PowerSeries.coeff i f.1.val + PowerSeries.coeff i g.1.val := by
  have hd2 := hk.trans (le_reductionBound k)
  have hlt : i < reductionBound k + reductionBound k - 1 := by
    have := commutatorBound_lt_two_mul_reductionBound_sub_one k; omega
  rw [Subgroup.coe_mul, coeff_mul_of_lt_add_sub_one hd2 hd2 hf hg hlt,
    coeff_X, ite_eq_right (by omega), sub_zero]

private theorem coeff_inv_of_mem_reductionBound (hk : 2 ≤ k) {f : Jk R k}
    (hf : f.1 ∈ jenningsSubgroup R (reductionBound k)) {i : ℕ} (hi2 : 2 ≤ i)
    (hic : i < commutatorBound k) :
    PowerSeries.coeff i (f⁻¹).1.val = -PowerSeries.coeff i f.1.val := by
  have h0 := X_pow_dvd_iff.mp (X_pow_dvd_inv_val_sub (hk.trans (le_reductionBound k)) hf) i
    (hic.trans (commutatorBound_lt_two_mul_reductionBound_sub_one k))
  rw [Subgroup.coe_inv]
  rw [two_mul, map_sub, map_sub, map_add, coeff_X, ite_eq_right (by omega), add_zero, zero_sub,
    sub_neg_eq_add, add_eq_zero_iff_eq_neg] at h0
  exact h0

end ReductionHelpers

/-- The subgroup `H_k ≤ \mathcal{J}_k^{c_k}(R)` of cosets whose coefficients vanish in degrees
`k ≤ i < d_k` and lie in `2R` (`Ideal.span {(2 : R)}`) in odd degrees `d_k ≤ i < c_k`. -/
noncomputable def reductionSubgroup (R : Type*) [CommRing R] (k : ℕ) (hk : 2 ≤ k) :
    Subgroup (JenningsQuot R k (commutatorBound k)) where
  carrier := {q |
    (∀ i, k ≤ i → (hi : i < reductionBound k) →
      JenningsQuot.coeff i (hi.trans_le (reductionBound_bounds k).2) q hk
        (le_commutatorBound k) = 0) ∧
    (∀ i, reductionBound k ≤ i → (hi : i < commutatorBound k) → i % 2 = 1 →
      JenningsQuot.coeff i hi q hk (le_commutatorBound k) ∈ Ideal.span {(2 : R)})}
  one_mem' := ⟨fun _ hik _ ↦ JenningsQuot.coeff_one hk (le_commutatorBound k) (hk.trans hik) _,
    fun _ hid hi _ ↦ by
      rw [JenningsQuot.coeff_one hk (le_commutatorBound k)
        ((hk.trans (le_reductionBound k)).trans hid) hi]
      exact zero_mem _⟩
  mul_mem' {q₁ q₂} hq₁ hq₂ := by
    induction q₁ using Quotient.inductionOn' with | _ f => ?_
    induction q₂ using Quotient.inductionOn' with | _ g => ?_
    change jenningsQuotMk R k _ f * jenningsQuotMk R k _ g ∈ _; rw [← map_mul]
    have hf_d := mem_jenningsSubgroup_reductionBound_of_coeff_zero f hq₁.1
    have hg_d := mem_jenningsSubgroup_reductionBound_of_coeff_zero g hq₂.1
    refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
    · have h1 : PowerSeries.coeff i f.1.val = 0 := hq₁.1 i hik hid
      have h2 : PowerSeries.coeff i g.1.val = 0 := hq₂.1 i hik hid
      rw [JenningsQuot.coeff_mk, coeff_mul_of_mem_reductionBound hk hf_d hg_d
        (hk.trans hik) (hid.trans_le (reductionBound_bounds k).2), h1, h2, add_zero]
    · rw [JenningsQuot.coeff_mk, coeff_mul_of_mem_reductionBound hk hf_d hg_d
        ((hk.trans (le_reductionBound k)).trans hid) hic]
      exact add_mem (hq₁.2 i hid hic hodd) (hq₂.2 i hid hic hodd)
  inv_mem' {q} hq := by
    induction q using Quotient.inductionOn' with | _ f => ?_
    change (jenningsQuotMk R k _ f)⁻¹ ∈ _; rw [← map_inv]
    have hf_d := mem_jenningsSubgroup_reductionBound_of_coeff_zero f hq.1
    refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
    · have h1 : PowerSeries.coeff i f.1.val = 0 := hq.1 i hik hid
      rw [JenningsQuot.coeff_mk, coeff_inv_of_mem_reductionBound hk hf_d (hk.trans hik)
        (hid.trans_le (reductionBound_bounds k).2), h1, neg_zero]
    · rw [JenningsQuot.coeff_mk, coeff_inv_of_mem_reductionBound hk hf_d
        ((hk.trans (le_reductionBound k)).trans hid) hic]
      exact neg_mem (hq.2 i hid hic hodd)

section ReductionAPI

variable {R : Type*} [CommRing R] {k : ℕ}

/-- Explicit membership criterion for `reductionSubgroup R k hk`. -/
@[simp, grind =]
theorem mem_reductionSubgroup_iff (hk : 2 ≤ k) {q : JenningsQuot R k (commutatorBound k)} :
    q ∈ reductionSubgroup R k hk ↔
      (∀ i, k ≤ i → (hi : i < reductionBound k) →
        JenningsQuot.coeff i (hi.trans_le (reductionBound_bounds k).2) q hk
          (le_commutatorBound k) = 0) ∧
      (∀ i, reductionBound k ≤ i → (hi : i < commutatorBound k) → i % 2 = 1 →
        JenningsQuot.coeff i hi q hk (le_commutatorBound k) ∈ Ideal.span {(2 : R)}) := Iff.rfl

/-- Membership in `reductionSubgroup R k hk` expressed via explicit multiples `2 * r`. -/
theorem mem_reductionSubgroup_iff_exists (hk : 2 ≤ k) {q : JenningsQuot R k (commutatorBound k)} :
    q ∈ reductionSubgroup R k hk ↔
      (∀ i, k ≤ i → (hi : i < reductionBound k) →
        JenningsQuot.coeff i (hi.trans_le (reductionBound_bounds k).2) q hk
          (le_commutatorBound k) = 0) ∧
      (∀ i, reductionBound k ≤ i → (hi : i < commutatorBound k) → i % 2 = 1 →
        ∃ r : R, JenningsQuot.coeff i hi q hk (le_commutatorBound k) = 2 * r) := by
  simp only [mem_reductionSubgroup_iff, Ideal.mem_span_singleton, dvd_def]

/-- Membership criterion in `reductionSubgroup R k hk` for `jenningsQuotMk _ _ f`. -/
theorem mem_reductionSubgroup_mk_iff (hk : 2 ≤ k) {f : Jk R k} :
    jenningsQuotMk R k (commutatorBound k) f ∈ reductionSubgroup R k hk ↔
      (∀ i, k ≤ i → i < reductionBound k → PowerSeries.coeff i f.1.val = 0) ∧
      (∀ i, reductionBound k ≤ i → i < commutatorBound k → i % 2 = 1 →
        PowerSeries.coeff i f.1.val ∈ Ideal.span {(2 : R)}) := by
  rw [mem_reductionSubgroup_iff]; simp only [JenningsQuot.coeff_mk]

/-- Any representative `f : Jk R k` of `reductionSubgroup R k hk` lies in
`jenningsSubgroup R (reductionBound k)`. -/
theorem mem_jenningsSubgroup_reductionBound_of_mem_reductionSubgroup (hk : 2 ≤ k) {f : Jk R k}
    (hf : jenningsQuotMk R k (commutatorBound k) f ∈ reductionSubgroup R k hk) :
    f.1 ∈ jenningsSubgroup R (reductionBound k) :=
  mem_jenningsSubgroup_reductionBound_of_coeff_zero f ((mem_reductionSubgroup_mk_iff hk).mp hf).1

/-- Commutators with elements of `reductionSubgroup R k hk` lie in `reductionSubgroup R k hk`. -/
theorem commutatorElement_mem_reductionSubgroup (hk : 2 ≤ k)
    (p : JenningsQuot R k (commutatorBound k)) {q : JenningsQuot R k (commutatorBound k)}
    (hq : q ∈ reductionSubgroup R k hk) : ⁅p, q⁆ ∈ reductionSubgroup R k hk := by
  induction p using Quotient.inductionOn' with | _ f => ?_
  induction q using Quotient.inductionOn' with | _ g => ?_
  change ⁅jenningsQuotMk R k _ f, jenningsQuotMk R k _ g⁆ ∈ _
  have hg_d := mem_jenningsSubgroup_reductionBound_of_mem_reductionSubgroup hk hq
  rw [← map_commutatorElement, mem_reductionSubgroup_mk_iff hk]
  have hdvd := X_pow_dvd_commutator_val_sub_first hk (hk.trans (le_reductionBound k)) f.2 hg_d
  have hcomm (i : ℕ) (hi2 : 2 ≤ i) (hic : i < commutatorBound k) :
      PowerSeries.coeff i (⁅f, g⁆ : Jk R k).1.val =
        if i = k + reductionBound k - 1 then
          ((k : ℤ) - (reductionBound k : ℤ)) •
            (PowerSeries.coeff k f.1.val * PowerSeries.coeff (reductionBound k) g.1.val)
        else 0 := by
    have h0 := X_pow_dvd_iff.mp hdvd i (hic.trans_le (commutatorBound_le_add_reductionBound k))
    change PowerSeries.coeff i ⁅f.1, g.1⁆.val = _
    rw [map_sub, map_add, coeff_X, ite_eq_right (by omega), zero_add, coeff_C_mul,
      coeff_X_pow, mul_ite, mul_one, mul_zero, sub_eq_zero] at h0
    exact h0
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic _ ↦ ?_⟩
  · rw [hcomm i (hk.trans hik) (hid.trans_le (reductionBound_bounds k).2),
      ite_eq_right (by omega)]
  · rw [hcomm i ((hk.trans (le_reductionBound k)).trans hid) hic]; split_ifs with heq
    · have hk_mod : k % 4 ≠ 1 := by
        intro hk1; rw [commutatorBound_def] at hic; rw [reductionBound_def] at heq
        split_ifs at hic heq <;> omega
      have hd_eq := reductionBound_eq_sub_of_mod_four_ne_one hk_mod
      have hm : commutatorBound k = 2 * (commutatorBound k / 2) := by
        have := commutatorBound_mod_two k; omega
      have hkc := le_commutatorBound k
      have hint : (k : ℤ) - (reductionBound k : ℤ) =
          2 * ((k : ℤ) - (commutatorBound k / 2 : ℤ)) := by omega
      rw [hint, Ideal.mem_span_singleton]
      refine ⟨((k : ℤ) - (commutatorBound k / 2 : ℤ)) •
          (PowerSeries.coeff k f.1.val * PowerSeries.coeff (reductionBound k) g.1.val), ?_⟩
      rw [mul_zsmul, two_zsmul, two_mul]
    · exact zero_mem _

/-- `reductionSubgroup R k hk` (`H_k`) is normal in `JenningsQuot R k (commutatorBound k)`. -/
instance instNormalReductionSubgroup (hk : 2 ≤ k) : (reductionSubgroup R k hk).Normal where
  conj_mem q hq p := by
    rw [show p * q * p⁻¹ = ⁅p, q⁆ * q by group]
    exact (reductionSubgroup R k hk).mul_mem (commutatorElement_mem_reductionSubgroup hk p hq) hq

end ReductionAPI

/-! ### The quotient group `GammaGroup` (`\Gamma_k`) and coordinate extraction -/

/-- The quotient group `\Gamma_k = \mathcal{J}_k^{c_k}(R) / H_k`. -/
abbrev GammaGroup (R : Type*) [CommRing R] (k : ℕ) (hk : 2 ≤ k) : Type _ :=
  JenningsQuot R k (commutatorBound k) ⧸ reductionSubgroup R k hk

/-- Canonical quotient homomorphism `p' : \mathcal{J}_k^{c_k}(R) →* \Gamma_k`. -/
noncomputable def gammaMk (R : Type*) [CommRing R] (k : ℕ) (hk : 2 ≤ k) :
    JenningsQuot R k (commutatorBound k) →* GammaGroup R k hk :=
  QuotientGroup.mk' (reductionSubgroup R k hk)

/-- `gammaMk R k hk` is surjective. -/
theorem gammaMk_surjective {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    Function.Surjective (gammaMk R k hk) :=
  QuotientGroup.mk'_surjective (reductionSubgroup R k hk)

/-- Composite quotient homomorphism `p' ∘ p : \mathcal{J}_k(R) →* \Gamma_k`. -/
noncomputable def jkToGamma (R : Type*) [CommRing R] (k : ℕ) (hk : 2 ≤ k) :
    Jk R k →* GammaGroup R k hk :=
  (gammaMk R k hk).comp (jenningsQuotMk R k (commutatorBound k))

/-- Explicit evaluation of `jkToGamma`. -/
theorem jkToGamma_apply {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) (f : Jk R k) :
    jkToGamma R k hk f = gammaMk R k hk (jenningsQuotMk R k (commutatorBound k) f) := rfl

/-- `jkToGamma R k hk` is surjective. -/
theorem jkToGamma_surjective {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    Function.Surjective (jkToGamma R k hk) :=
  (gammaMk_surjective hk).comp (QuotientGroup.mk'_surjective _)

private theorem coeff_mul_sub_mem_span_two_of_mem_reductionBound {R : Type*} [CommRing R]
    {k : ℕ} (hk : 2 ≤ k) (f h : Jk R k) (hh_d : h.1 ∈ jenningsSubgroup R (reductionBound k))
    (hh_dk : reductionBound k % 2 = 1 →
      PowerSeries.coeff (reductionBound k) h.1.val ∈ Ideal.span {(2 : R)})
    {i : ℕ} (hid : reductionBound k ≤ i) (hic : i < commutatorBound k) :
    PowerSeries.coeff i (f * h).1.val -
        (PowerSeries.coeff i f.1.val + PowerSeries.coeff i h.1.val) ∈ Ideal.span {(2 : R)} := by
  have hd2 := hk.trans (le_reductionBound k)
  have h0 := X_pow_dvd_iff.mp (X_pow_dvd_mul_val_sub_first hk hd2 f.2 hh_d) i
    (hic.trans_le (commutatorBound_le_add_reductionBound k))
  rw [Subgroup.coe_mul]
  rw [map_sub, map_add, map_sub, map_add, coeff_X, ite_eq_right (by omega), sub_zero,
    coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sub_eq_zero] at h0
  rw [h0, add_sub_cancel_left]; split_ifs with heq
  · rcases Nat.mod_two_eq_zero_or_one k with hkeven | hkodd
    · refine Ideal.mem_span_singleton.mpr ⟨((k / 2 : ℕ) : R) * PowerSeries.coeff k f.1.val *
        PowerSeries.coeff (reductionBound k) h.1.val, ?_⟩
      have hk_cast : (k : R) = ((2 * (k / 2) : ℕ) : R) := congrArg Nat.cast (by omega)
      rw [hk_cast]; push_cast; ring
    · have hk_mod4 : k % 4 = 3 := by
        rw [commutatorBound_def] at hic; rw [reductionBound_def] at heq
        split_ifs at hic heq <;> omega
      exact Ideal.mul_mem_left _ _ (hh_dk (by rw [reductionBound_def, ite_eq_left hk_mod4]; omega))
  · exact zero_mem _

private theorem gammaMk_eq_iff_coeff {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    {q₁ q₂ : JenningsQuot R k (commutatorBound k)} :
    gammaMk R k hk q₁ = gammaMk R k hk q₂ ↔
      (∀ i, k ≤ i → (hi : i < reductionBound k) →
        JenningsQuot.coeff i (hi.trans_le (reductionBound_bounds k).2) q₁ hk
          (le_commutatorBound k) =
        JenningsQuot.coeff i (hi.trans_le (reductionBound_bounds k).2) q₂ hk
          (le_commutatorBound k)) ∧
      (∀ i, reductionBound k ≤ i → (hic : i < commutatorBound k) → i % 2 = 1 →
        Ideal.Quotient.mk (Ideal.span {(2 : R)})
          (JenningsQuot.coeff i hic q₁ hk (le_commutatorBound k)) =
        Ideal.Quotient.mk (Ideal.span {(2 : R)})
          (JenningsQuot.coeff i hic q₂ hk (le_commutatorBound k))) := by
  induction q₁ using Quotient.inductionOn' with | _ f => ?_
  induction q₂ using Quotient.inductionOn' with | _ g => ?_
  change gammaMk R k hk (jenningsQuotMk R k (commutatorBound k) f) =
      gammaMk R k hk (jenningsQuotMk R k (commutatorBound k) g) ↔
    (∀ i, k ≤ i → i < reductionBound k →
      PowerSeries.coeff i f.1.val = PowerSeries.coeff i g.1.val) ∧
    (∀ i, reductionBound k ≤ i → i < commutatorBound k → i % 2 = 1 →
      Ideal.Quotient.mk (Ideal.span {(2 : R)}) (PowerSeries.coeff i f.1.val) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)}) (PowerSeries.coeff i g.1.val))
  rw [gammaMk, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
    ← map_inv, ← map_mul, mem_reductionSubgroup_mk_iff hk]
  set h : Jk R k := f⁻¹ * g
  have hfg : f * h = g := mul_inv_cancel_left f g
  have hd2 := hk.trans (le_reductionBound k)
  have hdk_lt : reductionBound k < commutatorBound k := by
    rw [reductionBound_def, commutatorBound_def]; split_ifs <;> omega
  constructor
  · intro hh
    have hh_d := mem_jenningsSubgroup_reductionBound_of_coeff_zero h hh.1
    refine ⟨fun i _ hi ↦ ?_, fun i hid hic hodd ↦ ?_⟩
    · have hm := coeff_mul_of_lt_add_sub_one hk hd2 f.2 hh_d (i := i) (by omega)
      have hh_i : PowerSeries.coeff i h.1.val = PowerSeries.coeff i (X : R⟦X⟧) := by
        have h0 := X_pow_dvd_iff.mp (mem_jenningsSubgroup_iff_X_pow_dvd.mp hh_d) i hi
        rwa [map_sub, sub_eq_zero] at h0
      rw [← hfg, Subgroup.coe_mul, hm, hh_i, add_sub_cancel_right]
    · have hsub := coeff_mul_sub_mem_span_two_of_mem_reductionBound hk f h hh_d
        (fun hodd_dk ↦ hh.2 (reductionBound k) le_rfl hdk_lt hodd_dk) hid hic
      rw [hfg] at hsub; refine Ideal.Quotient.eq.mpr ?_
      convert neg_mem (add_mem hsub (hh.2 i hid hic hodd)) using 1; ring
  · rintro ⟨hexact, hmod⟩
    have hh_d : h.1 ∈ jenningsSubgroup R (reductionBound k) := by
      have heq_fg : jenningsQuotMk R k (reductionBound k) f =
          jenningsQuotMk R k (reductionBound k) g :=
        (jenningsQuotMk_eq_iff_coeff_eq hk (le_reductionBound k)).mpr hexact
      have heq_h : jenningsQuotMk R k (reductionBound k) h =
          jenningsQuotMk R k (reductionBound k) 1 := by
        rw [map_one, map_mul, map_inv, heq_fg, inv_mul_cancel]
      have hdvd := (jenningsQuotMk_eq_iff_X_pow_dvd hk (le_reductionBound k)).mp heq_h
      exact mem_jenningsSubgroup_iff_X_pow_dvd.mpr hdvd
    have hh_dk : reductionBound k % 2 = 1 →
        PowerSeries.coeff (reductionBound k) h.1.val ∈ Ideal.span {(2 : R)} := fun hdk_odd ↦ by
      have hm_eq := Ideal.Quotient.eq.mp (hmod (reductionBound k) le_rfl hdk_lt hdk_odd)
      have hg_dk : PowerSeries.coeff (reductionBound k) g.1.val =
          PowerSeries.coeff (reductionBound k) f.1.val +
            PowerSeries.coeff (reductionBound k) h.1.val := by
        rw [← hfg, Subgroup.coe_mul, coeff_mul_of_lt_add_sub_one hk hd2 f.2 hh_d
          (i := reductionBound k) (by omega), coeff_X, ite_eq_right (by omega), sub_zero]
      convert neg_mem hm_eq using 1; rw [hg_dk]; ring
    refine ⟨fun i hik hid ↦ mem_jenningsSubgroup_iff_coeff.mp hh_d i (hk.trans hik) hid,
      fun i hid hic hodd ↦ ?_⟩
    have hsub := coeff_mul_sub_mem_span_two_of_mem_reductionBound hk f h hh_d hh_dk hid hic
    rw [hfg] at hsub
    convert neg_mem (add_mem hsub (Ideal.Quotient.eq.mp (hmod i hid hic hodd))) using 1; ring

namespace GammaGroup

section Coords

variable {R : Type*} [CommRing R] {k : ℕ}

/-- Exact degree-`i` coefficient functional on `GammaGroup R k hk` for `i < reductionBound k`. -/
noncomputable def exactCoeff (hk : 2 ≤ k) (i : ℕ) (hi : i < reductionBound k)
    (x : GammaGroup R k hk) : R :=
  Quotient.liftOn' x
    (fun q : JenningsQuot R k (commutatorBound k) ↦
      JenningsQuot.coeff i (hi.trans_le (reductionBound_bounds k).2) q hk (le_commutatorBound k))
    fun q₁ q₂ hrel ↦ by
      rcases lt_or_ge i k with hik | hik
      · induction q₁ using Quotient.inductionOn' with | _ f => ?_
        induction q₂ using Quotient.inductionOn' with | _ g => ?_
        change PowerSeries.coeff i f.1.val = PowerSeries.coeff i g.1.val
        rcases eq_or_ne i 0 with rfl | hi0; · simp
        rcases eq_or_ne i 1 with rfl | hi1; · simp
        rw [mem_jenningsSubgroup_iff_coeff.mp f.2 i (by omega) hik,
          mem_jenningsSubgroup_iff_coeff.mp g.2 i (by omega) hik]
      · exact ((gammaMk_eq_iff_coeff hk).mp (Quotient.sound' hrel)).1 i hik hi

/-- Evaluating `GammaGroup.exactCoeff` on `gammaMk R k hk q`. -/
@[simp]
theorem exactCoeff_gammaMk (hk : 2 ≤ k) (i : ℕ) (hi : i < reductionBound k)
    (q : JenningsQuot R k (commutatorBound k)) :
    exactCoeff hk i hi (gammaMk R k hk q) =
      JenningsQuot.coeff i (hi.trans_le (reductionBound_bounds k).2) q hk (le_commutatorBound k) :=
  rfl

/-- Evaluating `GammaGroup.exactCoeff` on `jkToGamma R k hk f`. -/
@[simp]
theorem exactCoeff_jkToGamma (hk : 2 ≤ k) (i : ℕ) (hi : i < reductionBound k) (f : Jk R k) :
    exactCoeff hk i hi (jkToGamma R k hk f) = PowerSeries.coeff i f.1.val := rfl

/-- Evaluating `GammaGroup.exactCoeff` at `1` in degree `2 ≤ i < reductionBound k` gives `0`. -/
@[simp]
theorem exactCoeff_one (hk : 2 ≤ k) {i : ℕ} (hi2 : 2 ≤ i) (hi : i < reductionBound k) :
    exactCoeff hk i hi (1 : GammaGroup R k hk) = 0 := by
  change exactCoeff hk i hi (gammaMk R k hk 1) = 0
  rw [exactCoeff_gammaMk, JenningsQuot.coeff_one hk (le_commutatorBound k) hi2]

/-- Modulo-`2R` odd-degree coefficient functional on `GammaGroup R k hk`. -/
noncomputable def modTwoCoeff (hk : 2 ≤ k) (i : ℕ) (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) (x : GammaGroup R k hk) :
    R ⧸ Ideal.span {(2 : R)} :=
  Quotient.liftOn' x
    (fun q : JenningsQuot R k (commutatorBound k) ↦
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (JenningsQuot.coeff i hic q hk (le_commutatorBound k)))
    fun _ _ hrel ↦ by exact ((gammaMk_eq_iff_coeff hk).mp (Quotient.sound' hrel)).2 i hid hic hodd

/-- Evaluating `GammaGroup.modTwoCoeff` on `gammaMk R k hk q`. -/
@[simp]
theorem modTwoCoeff_gammaMk (hk : 2 ≤ k) (i : ℕ) (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1)
    (q : JenningsQuot R k (commutatorBound k)) :
    modTwoCoeff hk i hid hic hodd (gammaMk R k hk q) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (JenningsQuot.coeff i hic q hk (le_commutatorBound k)) := rfl

/-- Evaluating `GammaGroup.modTwoCoeff` on `jkToGamma R k hk f`. -/
@[simp]
theorem modTwoCoeff_jkToGamma (hk : 2 ≤ k) (i : ℕ) (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) (f : Jk R k) :
    modTwoCoeff hk i hid hic hodd (jkToGamma R k hk f) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)}) (PowerSeries.coeff i f.1.val) := rfl

/-- Evaluating `GammaGroup.modTwoCoeff` at `1` yields `0`. -/
@[simp]
theorem modTwoCoeff_one (hk : 2 ≤ k) (i : ℕ) (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) :
    modTwoCoeff hk i hid hic hodd (1 : GammaGroup R k hk) = 0 := by
  change modTwoCoeff hk i hid hic hodd (gammaMk R k hk 1) = 0
  rw [modTwoCoeff_gammaMk, JenningsQuot.coeff_one hk (le_commutatorBound k)
    ((hk.trans (le_reductionBound k)).trans hid) hic, map_zero]

/-- `ZMod 2`-valued odd-degree coefficient functional on `GammaGroup ℤ k hk`. -/
noncomputable def zmodTwoCoeff (hk : 2 ≤ k) (i : ℕ) (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) (x : GammaGroup ℤ k hk) : ZMod 2 :=
  Int.quotientSpanNatEquivZMod 2 (modTwoCoeff hk i hid hic hodd x)

/-- Explicit definition of `GammaGroup.zmodTwoCoeff` via `Int.quotientSpanNatEquivZMod 2`. -/
theorem zmodTwoCoeff_def (hk : 2 ≤ k) (i : ℕ) (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) (x : GammaGroup ℤ k hk) :
    zmodTwoCoeff hk i hid hic hodd x =
      Int.quotientSpanNatEquivZMod 2 (modTwoCoeff hk i hid hic hodd x) := rfl

/-- Evaluating `GammaGroup.zmodTwoCoeff` on `gammaMk ℤ k hk q`. -/
@[simp]
theorem zmodTwoCoeff_gammaMk (hk : 2 ≤ k) (i : ℕ) (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1)
    (q : JenningsQuot ℤ k (commutatorBound k)) :
    zmodTwoCoeff hk i hid hic hodd (gammaMk ℤ k hk q) =
      ((JenningsQuot.coeff i hic q hk (le_commutatorBound k) : ℤ) : ZMod 2) := rfl

/-- Evaluating `GammaGroup.zmodTwoCoeff` on `jkToGamma ℤ k hk f`. -/
@[simp]
theorem zmodTwoCoeff_jkToGamma (hk : 2 ≤ k) (i : ℕ) (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) (f : Jk ℤ k) :
    zmodTwoCoeff hk i hid hic hodd (jkToGamma ℤ k hk f) =
      ((PowerSeries.coeff i f.1.val : ℤ) : ZMod 2) := rfl

/-- Evaluating `GammaGroup.zmodTwoCoeff` at `1` yields `0`. -/
@[simp]
theorem zmodTwoCoeff_one (hk : 2 ≤ k) (i : ℕ) (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) :
    zmodTwoCoeff hk i hid hic hodd (1 : GammaGroup ℤ k hk) = 0 := by
  rw [zmodTwoCoeff_def, modTwoCoeff_one, map_zero]

/-- Two elements of `GammaGroup R k hk` are equal iff their `exactCoeff`s agree in degrees
`k ≤ i < reductionBound k` and their `modTwoCoeff`s agree in odd degrees `d_k ≤ i < c_k`. -/
theorem ext_coords (hk : 2 ≤ k) {x y : GammaGroup R k hk} :
    x = y ↔
      (∀ i, k ≤ i → (hi : i < reductionBound k) →
        exactCoeff hk i hi x = exactCoeff hk i hi y) ∧
      (∀ i, (hid : reductionBound k ≤ i) → (hic : i < commutatorBound k) → (hodd : i % 2 = 1) →
        modTwoCoeff hk i hid hic hodd x = modTwoCoeff hk i hid hic hodd y) := by
  obtain ⟨q₁, rfl⟩ := gammaMk_surjective hk x; obtain ⟨q₂, rfl⟩ := gammaMk_surjective hk y
  exact gammaMk_eq_iff_coeff hk

/-- Coordinate characterization of equality in `GammaGroup ℤ k hk` via `zmodTwoCoeff`. -/
theorem ext_coords_int (hk : 2 ≤ k) {x y : GammaGroup ℤ k hk} :
    x = y ↔
      (∀ i, k ≤ i → (hi : i < reductionBound k) →
        exactCoeff hk i hi x = exactCoeff hk i hi y) ∧
      (∀ i, (hid : reductionBound k ≤ i) → (hic : i < commutatorBound k) → (hodd : i % 2 = 1) →
        zmodTwoCoeff hk i hid hic hodd x = zmodTwoCoeff hk i hid hic hodd y) := by
  rw [ext_coords hk]
  refine and_congr_right' (forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_)
  exact (Int.quotientSpanNatEquivZMod 2).injective.eq_iff.symm

end Coords

/-- Construct an element of `GammaGroup R k hk` from a coefficient function `α : ℕ → R`. -/
noncomputable def ofCoeffs (R : Type*) [CommRing R] (k : ℕ) (hk : 2 ≤ k) (α : ℕ → R) :
    GammaGroup R k hk :=
  gammaMk R k hk (JenningsQuot.ofCoeffs k (commutatorBound k) hk α)

/-- Explicit unfolding of `GammaGroup.ofCoeffs`. -/
theorem ofCoeffs_def (R : Type*) [CommRing R] (k : ℕ) (hk : 2 ≤ k) (α : ℕ → R) :
    ofCoeffs R k hk α = gammaMk R k hk (JenningsQuot.ofCoeffs k (commutatorBound k) hk α) := rfl

section OfCoeffsAPI

variable {R : Type*} [CommRing R] {k : ℕ}

/-- Evaluating `GammaGroup.ofCoeffs` at `0` yields `1`. -/
@[simp]
theorem ofCoeffs_zero (hk : 2 ≤ k) : ofCoeffs R k hk (0 : ℕ → R) = 1 := by
  rw [ofCoeffs_def, JenningsQuot.ofCoeffs_zero hk (le_commutatorBound k), map_one]

/-- Exact coefficient of `GammaGroup.ofCoeffs R k hk α` in degree `k ≤ i < reductionBound k`. -/
@[simp]
theorem exactCoeff_ofCoeffs (hk : 2 ≤ k) (α : ℕ → R) {i : ℕ} (hik : k ≤ i)
    (hi : i < reductionBound k) : exactCoeff hk i hi (ofCoeffs R k hk α) = α i := by
  rw [ofCoeffs_def, exactCoeff_gammaMk, JenningsQuot.coeff_ofCoeffs hk (le_commutatorBound k) α hik]

/-- Modulo-`2R` odd-degree coefficient of `GammaGroup.ofCoeffs R k hk α`. -/
@[simp]
theorem modTwoCoeff_ofCoeffs (hk : 2 ≤ k) (α : ℕ → R) {i : ℕ} (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) :
    modTwoCoeff hk i hid hic hodd (ofCoeffs R k hk α) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)}) (α i) := by
  rw [ofCoeffs_def, modTwoCoeff_gammaMk,
    JenningsQuot.coeff_ofCoeffs hk (le_commutatorBound k) α ((le_reductionBound k).trans hid) hic]

/-- `ZMod 2`-valued odd-degree coefficient of `GammaGroup.ofCoeffs ℤ k hk α`. -/
@[simp]
theorem zmodTwoCoeff_ofCoeffs (hk : 2 ≤ k) (α : ℕ → ℤ) {i : ℕ} (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) :
    zmodTwoCoeff hk i hid hic hodd (ofCoeffs ℤ k hk α) = (α i : ZMod 2) := by
  rw [zmodTwoCoeff_def, modTwoCoeff_ofCoeffs]; rfl

/-- Every element of `GammaGroup R k hk` can be written as `ofCoeffs R k hk α`. -/
theorem exists_ofCoeffs (hk : 2 ≤ k) (x : GammaGroup R k hk) :
    ∃ α : ℕ → R, ofCoeffs R k hk α = x := by
  obtain ⟨q, rfl⟩ := gammaMk_surjective hk x
  refine ⟨fun i ↦ if hi : i < commutatorBound k then
      JenningsQuot.coeff i hi q hk (le_commutatorBound k) else 0, ?_⟩
  rw [ofCoeffs_def]; congr 1
  apply JenningsQuot.ext_coeff hk (le_commutatorBound k); intro i hik hic
  rw [JenningsQuot.coeff_ofCoeffs hk (le_commutatorBound k) _ hik hic, dite_eq_left hic]

end OfCoeffsAPI

end GammaGroup

/-! ### Coefficientwise multiplication and `R`-module structure on `p'(\mathcal{J}_{2k}^{c_k}(R))`
-/

/-- The subgroup `p'(\mathcal{J}_{2k}^{c_k}(R)) ≤ \Gamma_k`, defined as the image of
`(jenningsSubgroup R (2 * k)).subgroupOf (jenningsSubgroup R k)` under `jkToGamma R k hk`. -/
noncomputable def gammaTwoMulSubgroup (R : Type*) [CommRing R] (k : ℕ) (hk : 2 ≤ k) :
    Subgroup (GammaGroup R k hk) :=
  ((jenningsSubgroup R (2 * k)).subgroupOf (jenningsSubgroup R k)).map (jkToGamma R k hk)

section GammaTwoMulAPI

variable {R : Type*} [CommRing R] {k : ℕ}

/-- `gammaTwoMulSubgroup R k hk` agrees with `p'(\mathcal{J}_{2k}^{c_k}(R))`. -/
theorem gammaTwoMulSubgroup_eq_map_gammaMk (hk : 2 ≤ k) :
    gammaTwoMulSubgroup R k hk =
      ((jkNormalSubgroup R k (2 * k)).map (jenningsQuotMk R k (commutatorBound k))).map
        (gammaMk R k hk) := by
  change ((jenningsSubgroup R (2 * k)).subgroupOf (jenningsSubgroup R k)).map
      ((gammaMk R k hk).comp (jenningsQuotMk R k (commutatorBound k))) =
    (((jenningsSubgroup R (2 * k)).subgroupOf (jenningsSubgroup R k)).map
      (jenningsQuotMk R k (commutatorBound k))).map (gammaMk R k hk)
  rw [Subgroup.map_map]

/-- An element of `GammaGroup R k hk` belongs to `gammaTwoMulSubgroup R k hk` iff its `exactCoeff`
vanishes in all degrees `k ≤ i < 2 * k`. -/
theorem mem_gammaTwoMulSubgroup_iff (hk : 2 ≤ k) {x : GammaGroup R k hk} :
    x ∈ gammaTwoMulSubgroup R k hk ↔
      ∀ i, k ≤ i → (hi : i < 2 * k) →
        GammaGroup.exactCoeff hk i (hi.trans (two_mul_lt_reductionBound k)) x = 0 := by
  constructor
  · rintro ⟨f, hf, rfl⟩ i hik hi
    exact mem_jenningsSubgroup_iff_coeff.mp hf i (hk.trans hik) hi
  · intro hzero; obtain ⟨f, rfl⟩ := jkToGamma_surjective hk x
    refine ⟨f, ?_, rfl⟩; change f.1 ∈ jenningsSubgroup R (2 * k)
    rw [mem_jenningsSubgroup_iff_coeff]; intro i hi2 hi
    rcases lt_or_ge i k with hik | hik
    · exact mem_jenningsSubgroup_iff_coeff.mp f.2 i hi2 hik
    · exact hzero i hik hi

/-- `GammaGroup.ofCoeffs R k hk α ∈ gammaTwoMulSubgroup R k hk` iff `α i = 0` for `k ≤ i < 2 * k`.
-/
@[simp]
theorem ofCoeffs_mem_gammaTwoMulSubgroup_iff (hk : 2 ≤ k) {α : ℕ → R} :
    GammaGroup.ofCoeffs R k hk α ∈ gammaTwoMulSubgroup R k hk ↔
      ∀ i, k ≤ i → i < 2 * k → α i = 0 := by
  rw [mem_gammaTwoMulSubgroup_iff hk]
  refine forall_congr' fun i ↦ imp_congr_right fun hik ↦ forall_congr' fun hi ↦ ?_
  rw [GammaGroup.exactCoeff_ofCoeffs hk α hik (hi.trans (two_mul_lt_reductionBound k))]

/-- If `α` vanishes below `2 * k`, `GammaGroup.ofCoeffs R k hk α ∈ gammaTwoMulSubgroup R k hk`. -/
theorem ofCoeffs_mem_gammaTwoMulSubgroup (hk : 2 ≤ k) {α : ℕ → R} (hα : ∀ i < 2 * k, α i = 0) :
    GammaGroup.ofCoeffs R k hk α ∈ gammaTwoMulSubgroup R k hk :=
  (ofCoeffs_mem_gammaTwoMulSubgroup_iff hk).mpr fun i _ hi ↦ hα i hi

/-- Every element of `gammaTwoMulSubgroup R k hk` has a coefficient representative vanishing below
`2 * k`. -/
theorem exists_ofCoeffs_of_mem_gammaTwoMulSubgroup (hk : 2 ≤ k) {x : GammaGroup R k hk}
    (hx : x ∈ gammaTwoMulSubgroup R k hk) :
    ∃ α : ℕ → R, (∀ i < 2 * k, α i = 0) ∧ GammaGroup.ofCoeffs R k hk α = x := by
  obtain ⟨q, rfl⟩ := gammaMk_surjective hk x
  refine ⟨fun i ↦ if hi : 2 * k ≤ i ∧ i < commutatorBound k then
      JenningsQuot.coeff i hi.2 q hk (le_commutatorBound k) else 0,
    fun i hi ↦ dite_eq_right fun h ↦ absurd hi (not_lt.mpr h.1), ?_⟩
  rw [GammaGroup.ofCoeffs_def]; congr 1
  apply JenningsQuot.ext_coeff hk (le_commutatorBound k); intro i hik hic
  rw [JenningsQuot.coeff_ofCoeffs hk (le_commutatorBound k) _ hik hic]
  rcases lt_or_ge i (2 * k) with hi2k | hi2k
  · rw [dite_eq_right fun h ↦ absurd hi2k (not_lt.mpr h.1)]
    exact ((mem_gammaTwoMulSubgroup_iff hk).mp hx i hik hi2k).symm
  · exact dite_eq_left ⟨hi2k, hic⟩

end GammaTwoMulAPI

namespace GammaGroup

section MulOfVanish

variable {R : Type*} [CommRing R] {k : ℕ}

/-- Multiplying two `ofCoeffs` elements vanishing in degrees `k ≤ i < 2 * k` adds coefficients. -/
theorem ofCoeffs_mul_ofCoeffs_of_vanish (hk : 2 ≤ k) {α β : ℕ → R}
    (hα : ∀ i, k ≤ i → i < 2 * k → α i = 0) (hβ : ∀ i, k ≤ i → i < 2 * k → β i = 0) :
    ofCoeffs R k hk α * ofCoeffs R k hk β = ofCoeffs R k hk (fun i ↦ α i + β i) := by
  set f := JenningsQuot.mkOfCoeffs k (commutatorBound k) hk α
  set g := JenningsQuot.mkOfCoeffs k (commutatorBound k) hk β
  have hmem2k {γ : ℕ → R} (hγ : ∀ i, k ≤ i → i < 2 * k → γ i = 0) :
      (JenningsQuot.mkOfCoeffs k (commutatorBound k) hk γ).1 ∈ jenningsSubgroup R (2 * k) := by
    rw [mem_jenningsSubgroup_iff_coeff]; intro i hi2 hi2k
    rcases lt_or_ge i k with hik | hik
    · exact mem_jenningsSubgroup_iff_coeff.mp (JenningsQuot.mkOfCoeffs k _ hk γ).2 i hi2 hik
    · rw [JenningsQuot.coeff_mkOfCoeffs hk γ hik (hi2k.trans (two_mul_lt_commutatorBound k)),
        hγ i hik hi2k]
  have hdvd := X_pow_dvd_mul_val_sub_first (by omega : 2 ≤ 2 * k) (by omega)
    (hmem2k hα) (hmem2k hβ)
  rw [show 2 * k + 2 * k = 4 * k by omega] at hdvd
  have hmul_eq : ofCoeffs R k hk α * ofCoeffs R k hk β = jkToGamma R k hk (f * g) := by
    change gammaMk R k hk (jenningsQuotMk R k (commutatorBound k) f) *
        gammaMk R k hk (jenningsQuotMk R k (commutatorBound k) g) =
      gammaMk R k hk (jenningsQuotMk R k (commutatorBound k) (f * g))
    rw [← map_mul, ← map_mul]
  rw [hmul_eq, ext_coords hk]
  have hfg_coeff (i : ℕ) (hik : k ≤ i) (hic : i < commutatorBound k) :
      PowerSeries.coeff i (f * g).1.val = α i + β i +
        if i = 4 * k - 1 then ((2 * k : ℕ) : R) * PowerSeries.coeff (2 * k) f.1.val *
          PowerSeries.coeff (2 * k) g.1.val else 0 := by
    have h0 := X_pow_dvd_iff.mp hdvd i (hic.trans_le (commutatorBound_le_four_mul hk))
    rw [Subgroup.coe_mul]
    rw [map_sub, map_add, map_sub, map_add, coeff_X, ite_eq_right (by omega), sub_zero,
      coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      JenningsQuot.coeff_mkOfCoeffs hk α hik hic,
      JenningsQuot.coeff_mkOfCoeffs hk β hik hic, sub_eq_zero] at h0
    exact h0
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [exactCoeff_jkToGamma, exactCoeff_ofCoeffs hk _ hik hid,
      hfg_coeff i hik (hid.trans_le (reductionBound_bounds k).2)]
    have hlt := hid.trans_le (reductionBound_le_four_mul_sub_one hk)
    rw [ite_eq_right (by omega), add_zero]
  · rw [modTwoCoeff_jkToGamma, modTwoCoeff_ofCoeffs hk _ hid hic hodd,
      hfg_coeff i ((le_reductionBound k).trans hid) hic, map_add]
    have hmem : (if i = 4 * k - 1 then ((2 * k : ℕ) : R) * PowerSeries.coeff (2 * k) f.1.val *
        PowerSeries.coeff (2 * k) g.1.val else 0) ∈ Ideal.span {(2 : R)} := by
      split_ifs
      · refine Ideal.mem_span_singleton.mpr
          ⟨(k : R) * PowerSeries.coeff (2 * k) f.1.val * PowerSeries.coeff (2 * k) g.1.val, ?_⟩
        push_cast; ring
      · exact zero_mem _
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, add_zero]

/-- In `GammaGroup R k hk`, multiplying two `ofCoeffs` elements vanishing below `2 * k` adds their
coefficients coordinatewise. -/
theorem ofCoeffs_mul_ofCoeffs (hk : 2 ≤ k) {α β : ℕ → R} (hα : ∀ i < 2 * k, α i = 0)
    (hβ : ∀ i < 2 * k, β i = 0) :
    ofCoeffs R k hk α * ofCoeffs R k hk β = ofCoeffs R k hk (fun i ↦ α i + β i) :=
  ofCoeffs_mul_ofCoeffs_of_vanish hk (fun i _ hi ↦ hα i hi) (fun i _ hi ↦ hβ i hi)

/-- Inversion on `ofCoeffs` elements vanishing below `2 * k` negates coefficients coordinatewise. -/
theorem ofCoeffs_inv_of_vanish (hk : 2 ≤ k) {α : ℕ → R} (hα : ∀ i < 2 * k, α i = 0) :
    (ofCoeffs R k hk α)⁻¹ = ofCoeffs R k hk (fun i ↦ -α i) := by
  apply mul_left_cancel (a := ofCoeffs R k hk α)
  rw [mul_inv_cancel, ofCoeffs_mul_ofCoeffs hk hα fun i hi ↦ by rw [hα i hi, neg_zero],
    show (fun i ↦ α i + -α i) = (0 : ℕ → R) from funext fun i ↦ add_neg_cancel (α i), ofCoeffs_zero]

end MulOfVanish

end GammaGroup

section ModuleStructure

variable {R : Type*} [CommRing R] {k : ℕ}

/-- On `gammaTwoMulSubgroup R k hk`, `GammaGroup.exactCoeff` is multiplicative-to-additive. -/
theorem exactCoeff_mul_of_mem_gammaTwoMulSubgroup (hk : 2 ≤ k) {x y : GammaGroup R k hk}
    (hx : x ∈ gammaTwoMulSubgroup R k hk) (hy : y ∈ gammaTwoMulSubgroup R k hk)
    {i : ℕ} (hik : k ≤ i) (hi : i < reductionBound k) :
    GammaGroup.exactCoeff hk i hi (x * y) =
      GammaGroup.exactCoeff hk i hi x + GammaGroup.exactCoeff hk i hi y := by
  obtain ⟨α, hα, rfl⟩ := exists_ofCoeffs_of_mem_gammaTwoMulSubgroup hk hx
  obtain ⟨β, hβ, rfl⟩ := exists_ofCoeffs_of_mem_gammaTwoMulSubgroup hk hy
  rw [GammaGroup.ofCoeffs_mul_ofCoeffs hk hα hβ, GammaGroup.exactCoeff_ofCoeffs hk _ hik hi,
    GammaGroup.exactCoeff_ofCoeffs hk α hik hi, GammaGroup.exactCoeff_ofCoeffs hk β hik hi]

/-- On `gammaTwoMulSubgroup R k hk`, `GammaGroup.modTwoCoeff` is multiplicative-to-additive. -/
theorem modTwoCoeff_mul_of_mem_gammaTwoMulSubgroup (hk : 2 ≤ k) {x y : GammaGroup R k hk}
    (hx : x ∈ gammaTwoMulSubgroup R k hk) (hy : y ∈ gammaTwoMulSubgroup R k hk)
    {i : ℕ} (hid : reductionBound k ≤ i) (hic : i < commutatorBound k) (hodd : i % 2 = 1) :
    GammaGroup.modTwoCoeff hk i hid hic hodd (x * y) =
      GammaGroup.modTwoCoeff hk i hid hic hodd x + GammaGroup.modTwoCoeff hk i hid hic hodd y := by
  obtain ⟨α, hα, rfl⟩ := exists_ofCoeffs_of_mem_gammaTwoMulSubgroup hk hx
  obtain ⟨β, hβ, rfl⟩ := exists_ofCoeffs_of_mem_gammaTwoMulSubgroup hk hy
  rw [GammaGroup.ofCoeffs_mul_ofCoeffs hk hα hβ,
    GammaGroup.modTwoCoeff_ofCoeffs hk _ hid hic hodd,
    GammaGroup.modTwoCoeff_ofCoeffs hk α hid hic hodd,
    GammaGroup.modTwoCoeff_ofCoeffs hk β hid hic hodd, map_add]

/-- On `gammaTwoMulSubgroup ℤ k hk`, `GammaGroup.zmodTwoCoeff` is multiplicative-to-additive. -/
theorem zmodTwoCoeff_mul_of_mem_gammaTwoMulSubgroup (hk : 2 ≤ k) {x y : GammaGroup ℤ k hk}
    (hx : x ∈ gammaTwoMulSubgroup ℤ k hk) (hy : y ∈ gammaTwoMulSubgroup ℤ k hk)
    {i : ℕ} (hid : reductionBound k ≤ i) (hic : i < commutatorBound k) (hodd : i % 2 = 1) :
    GammaGroup.zmodTwoCoeff hk i hid hic hodd (x * y) =
      GammaGroup.zmodTwoCoeff hk i hid hic hodd x +
        GammaGroup.zmodTwoCoeff hk i hid hic hodd y := by
  simp only [GammaGroup.zmodTwoCoeff_def,
    modTwoCoeff_mul_of_mem_gammaTwoMulSubgroup hk hx hy hid hic hodd, map_add]

/-- Commutative group structure on `↥(gammaTwoMulSubgroup R k hk)`
(`p'(\mathcal{J}_{2k}^{c_k}(R))`), giving `AddCommGroup (Additive ↥(gammaTwoMulSubgroup R k hk))`.
-/
noncomputable instance instCommGroupGammaTwoMulSubgroup (hk : 2 ≤ k) :
    CommGroup ↥(gammaTwoMulSubgroup R k hk) :=
  { (gammaTwoMulSubgroup R k hk).toGroup with
    mul_comm := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
      ext1; change x * y = y * x; rw [GammaGroup.ext_coords hk]
      refine ⟨fun i hik hi ↦ ?_, fun i hid hic hodd ↦ ?_⟩
      · rw [exactCoeff_mul_of_mem_gammaTwoMulSubgroup hk hx hy hik hi,
          exactCoeff_mul_of_mem_gammaTwoMulSubgroup hk hy hx hik hi, add_comm]
      · rw [modTwoCoeff_mul_of_mem_gammaTwoMulSubgroup hk hx hy hid hic hodd,
          modTwoCoeff_mul_of_mem_gammaTwoMulSubgroup hk hy hx hid hic hodd, add_comm] }

/-- Scalar multiplication of `R` on `Additive ↥(gammaTwoMulSubgroup R k hk)` scaling coefficients
in degrees `2 * k ≤ i < commutatorBound k` by `r`. -/
noncomputable instance instSMulGammaTwoMulSubgroup (hk : 2 ≤ k) :
    SMul R (Additive ↥(gammaTwoMulSubgroup R k hk)) where
  smul r x := Additive.ofMul ⟨Quotient.liftOn' x.toMul.1
    (fun q : JenningsQuot R k (commutatorBound k) ↦
      GammaGroup.ofCoeffs R k hk fun i ↦
        if hi : 2 * k ≤ i ∧ i < commutatorBound k then
          r * JenningsQuot.coeff i hi.2 q hk (le_commutatorBound k) else 0)
    (fun q₁ q₂ hrel ↦ by
      have heq := (gammaMk_eq_iff_coeff hk).mp (Quotient.sound' hrel)
      rw [GammaGroup.ext_coords hk]; refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
      · rw [GammaGroup.exactCoeff_ofCoeffs hk _ hik hid,
          GammaGroup.exactCoeff_ofCoeffs hk _ hik hid]
        by_cases h2k : 2 * k ≤ i
        · rw [dite_eq_left ⟨h2k, hid.trans_le (reductionBound_bounds k).2⟩,
            dite_eq_left ⟨h2k, hid.trans_le (reductionBound_bounds k).2⟩, heq.1 i hik hid]
        · rw [dite_eq_right fun h ↦ h2k h.1, dite_eq_right fun h ↦ h2k h.1]
      · have h2k := (two_mul_lt_reductionBound k).le.trans hid
        rw [GammaGroup.modTwoCoeff_ofCoeffs hk _ hid hic hodd,
          GammaGroup.modTwoCoeff_ofCoeffs hk _ hid hic hodd,
          dite_eq_left ⟨h2k, hic⟩, dite_eq_left ⟨h2k, hic⟩, map_mul, map_mul,
          heq.2 i hid hic hodd]),
    by
      rcases x with ⟨xval, _⟩; change Quotient.liftOn' xval _ _ ∈ gammaTwoMulSubgroup R k hk
      induction xval using Quotient.inductionOn' with | _ _ => ?_
      exact ofCoeffs_mem_gammaTwoMulSubgroup hk fun i hi ↦
        dite_eq_right fun h ↦ absurd hi (not_lt.mpr h.1)⟩

/-- Exact coefficient of `r • x` on `Additive ↥(gammaTwoMulSubgroup R k hk)`. -/
@[simp]
theorem exactCoeff_smul_gammaTwoMulSubgroup (hk : 2 ≤ k) (r : R)
    (x : Additive ↥(gammaTwoMulSubgroup R k hk)) {i : ℕ} (hik : k ≤ i) (hi : i < reductionBound k) :
    GammaGroup.exactCoeff hk i hi (r • x).toMul.1 =
      r * GammaGroup.exactCoeff hk i hi x.toMul.1 := by
  rcases x with ⟨xval, hx⟩; obtain ⟨q, rfl⟩ := gammaMk_surjective hk xval
  change GammaGroup.exactCoeff hk i hi (GammaGroup.ofCoeffs R k hk _) =
    r * GammaGroup.exactCoeff hk i hi (gammaMk R k hk q)
  rw [GammaGroup.exactCoeff_ofCoeffs hk _ hik hi]
  rcases lt_or_ge i (2 * k) with hi2k | hi2k
  · rw [dite_eq_right fun h ↦ absurd hi2k (not_lt.mpr h.1),
      (mem_gammaTwoMulSubgroup_iff hk).mp hx i hik hi2k, mul_zero]
  · rw [dite_eq_left ⟨hi2k, hi.trans_le (reductionBound_bounds k).2⟩, GammaGroup.exactCoeff_gammaMk]

/-- Modulo-`2R` odd-degree coefficient of `r • x` on `Additive ↥(gammaTwoMulSubgroup R k hk)`. -/
@[simp]
theorem modTwoCoeff_smul_gammaTwoMulSubgroup (hk : 2 ≤ k) (r : R)
    (x : Additive ↥(gammaTwoMulSubgroup R k hk)) {i : ℕ} (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) :
    GammaGroup.modTwoCoeff hk i hid hic hodd (r • x).toMul.1 =
      Ideal.Quotient.mk (Ideal.span {(2 : R)}) r *
        GammaGroup.modTwoCoeff hk i hid hic hodd x.toMul.1 := by
  rcases x with ⟨xval, _⟩; obtain ⟨q, rfl⟩ := gammaMk_surjective hk xval
  change GammaGroup.modTwoCoeff hk i hid hic hodd (GammaGroup.ofCoeffs R k hk _) =
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) r *
      GammaGroup.modTwoCoeff hk i hid hic hodd (gammaMk R k hk q)
  rw [GammaGroup.modTwoCoeff_ofCoeffs hk _ hid hic hodd,
    dite_eq_left ⟨(two_mul_lt_reductionBound k).le.trans hid, hic⟩, map_mul,
    GammaGroup.modTwoCoeff_gammaMk]

private theorem ext_additive_gammaTwoMul (hk : 2 ≤ k)
    {x y : Additive ↥(gammaTwoMulSubgroup R k hk)}
    (hexact : ∀ i, k ≤ i → (hi : i < reductionBound k) →
      GammaGroup.exactCoeff hk i hi x.toMul.1 = GammaGroup.exactCoeff hk i hi y.toMul.1)
    (hmod : ∀ i, (hid : reductionBound k ≤ i) → (hic : i < commutatorBound k) →
      (hodd : i % 2 = 1) → GammaGroup.modTwoCoeff hk i hid hic hodd x.toMul.1 =
        GammaGroup.modTwoCoeff hk i hid hic hodd y.toMul.1) : x = y :=
  Additive.toMul.injective (Subtype.ext ((GammaGroup.ext_coords hk).mpr ⟨hexact, hmod⟩))

/-- Genuine `R`-module structure on `Additive ↥(gammaTwoMulSubgroup R k hk)`
(`p'(\mathcal{J}_{2k}^{c_k}(R))`) via coordinatewise scalar multiplication of coefficients. -/
noncomputable instance instModuleGammaTwoMulSubgroup (hk : 2 ≤ k) :
    Module R (Additive ↥(gammaTwoMulSubgroup R k hk)) where
  one_smul x := by
    refine ext_additive_gammaTwoMul hk (fun i hik hi ↦ ?_) (fun i hid hic hodd ↦ ?_)
    · rw [exactCoeff_smul_gammaTwoMulSubgroup hk 1 x hik hi, one_mul]
    · rw [modTwoCoeff_smul_gammaTwoMulSubgroup hk 1 x hid hic hodd, map_one, one_mul]
  mul_smul r s x := by
    refine ext_additive_gammaTwoMul hk (fun i hik hi ↦ ?_) (fun i hid hic hodd ↦ ?_)
    · simp only [exactCoeff_smul_gammaTwoMulSubgroup hk _ _ hik hi, mul_assoc]
    · simp only [modTwoCoeff_smul_gammaTwoMulSubgroup hk _ _ hid hic hodd, map_mul, mul_assoc]
  smul_zero r := by
    refine ext_additive_gammaTwoMul hk (fun i hik hi ↦ ?_) (fun i hid hic hodd ↦ ?_)
    · rw [exactCoeff_smul_gammaTwoMulSubgroup hk r 0 hik hi, toMul_zero, Subgroup.coe_one,
        GammaGroup.exactCoeff_one hk (hk.trans hik) hi, mul_zero]
    · rw [modTwoCoeff_smul_gammaTwoMulSubgroup hk r 0 hid hic hodd, toMul_zero, Subgroup.coe_one,
        GammaGroup.modTwoCoeff_one hk i hid hic hodd, mul_zero]
  smul_add r x y := by
    refine ext_additive_gammaTwoMul hk (fun i hik hi ↦ ?_) (fun i hid hic hodd ↦ ?_)
    · simp only [exactCoeff_smul_gammaTwoMulSubgroup hk _ _ hik hi, toMul_add, Subgroup.coe_mul,
        exactCoeff_mul_of_mem_gammaTwoMulSubgroup hk x.toMul.2 y.toMul.2 hik hi,
        exactCoeff_mul_of_mem_gammaTwoMulSubgroup hk (r • x).toMul.2 (r • y).toMul.2 hik hi,
        mul_add]
    · simp only [modTwoCoeff_smul_gammaTwoMulSubgroup hk _ _ hid hic hodd, toMul_add,
        Subgroup.coe_mul,
        modTwoCoeff_mul_of_mem_gammaTwoMulSubgroup hk x.toMul.2 y.toMul.2 hid hic hodd,
        modTwoCoeff_mul_of_mem_gammaTwoMulSubgroup hk (r • x).toMul.2 (r • y).toMul.2 hid hic hodd,
        mul_add]
  add_smul r s x := by
    refine ext_additive_gammaTwoMul hk (fun i hik hi ↦ ?_) (fun i hid hic hodd ↦ ?_)
    · simp only [toMul_add, Subgroup.coe_mul,
        exactCoeff_mul_of_mem_gammaTwoMulSubgroup hk (r • x).toMul.2 (s • x).toMul.2 hik hi,
        exactCoeff_smul_gammaTwoMulSubgroup hk _ x hik hi, add_mul]
    · simp only [toMul_add, Subgroup.coe_mul,
        modTwoCoeff_mul_of_mem_gammaTwoMulSubgroup hk (r • x).toMul.2 (s • x).toMul.2 hid hic hodd,
        modTwoCoeff_smul_gammaTwoMulSubgroup hk _ x hid hic hodd, map_add, add_mul]
  zero_smul x := by
    refine ext_additive_gammaTwoMul hk (fun i hik hi ↦ ?_) (fun i hid hic hodd ↦ ?_)
    · rw [exactCoeff_smul_gammaTwoMulSubgroup hk 0 x hik hi, zero_mul, toMul_zero,
        Subgroup.coe_one, GammaGroup.exactCoeff_one hk (hk.trans hik) hi]
    · rw [modTwoCoeff_smul_gammaTwoMulSubgroup hk 0 x hid hic hodd, map_zero, zero_mul,
        toMul_zero, Subgroup.coe_one, GammaGroup.modTwoCoeff_one hk i hid hic hodd]

/-- Exact coefficient of `n • x` on `Additive ↥(gammaTwoMulSubgroup ℤ k hk)`. -/
theorem exactCoeff_zsmul_gammaTwoMulSubgroup (hk : 2 ≤ k) (n : ℤ)
    (x : Additive ↥(gammaTwoMulSubgroup ℤ k hk)) {i : ℕ} (hik : k ≤ i) (hi : i < reductionBound k) :
    GammaGroup.exactCoeff hk i hi (n • x).toMul.1 =
      n * GammaGroup.exactCoeff hk i hi x.toMul.1 := by
  let φ : Additive ↥(gammaTwoMulSubgroup ℤ k hk) →+ ℤ :=
    { toFun := fun y ↦ GammaGroup.exactCoeff hk i hi y.toMul.1
      map_zero' := GammaGroup.exactCoeff_one hk (hk.trans hik) hi
      map_add' := fun a b ↦
        exactCoeff_mul_of_mem_gammaTwoMulSubgroup hk a.toMul.2 b.toMul.2 hik hi }
  simpa [φ, zsmul_eq_mul] using map_zsmul φ n x

/-- `ZMod 2`-valued odd-degree coefficient of `n • x` on `Additive ↥(gammaTwoMulSubgroup ℤ k hk)`.
-/
theorem zmodTwoCoeff_zsmul_gammaTwoMulSubgroup (hk : 2 ≤ k) (n : ℤ)
    (x : Additive ↥(gammaTwoMulSubgroup ℤ k hk)) {i : ℕ} (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) :
    GammaGroup.zmodTwoCoeff hk i hid hic hodd (n • x).toMul.1 =
      (n : ZMod 2) * GammaGroup.zmodTwoCoeff hk i hid hic hodd x.toMul.1 := by
  let φ : Additive ↥(gammaTwoMulSubgroup ℤ k hk) →+ ZMod 2 :=
    { toFun := fun y ↦ GammaGroup.zmodTwoCoeff hk i hid hic hodd y.toMul.1
      map_zero' := GammaGroup.zmodTwoCoeff_one hk i hid hic hodd
      map_add' := fun a b ↦
        zmodTwoCoeff_mul_of_mem_gammaTwoMulSubgroup hk a.toMul.2 b.toMul.2 hid hic hodd }
  simpa [φ, zsmul_eq_mul] using map_zsmul φ n x

/-- Explicit action of `R`-scalar multiplication on `ofCoeffs` elements of
`Additive ↥(gammaTwoMulSubgroup R k hk)`. -/
@[simp]
theorem smul_ofCoeffs_gammaTwoMulSubgroup (hk : 2 ≤ k) (r : R) {α : ℕ → R}
    (hα : ∀ i < 2 * k, α i = 0) :
    r • Additive.ofMul (⟨GammaGroup.ofCoeffs R k hk α,
        ofCoeffs_mem_gammaTwoMulSubgroup hk hα⟩ : ↥(gammaTwoMulSubgroup R k hk)) =
      Additive.ofMul (⟨GammaGroup.ofCoeffs R k hk (fun i ↦ r * α i),
        ofCoeffs_mem_gammaTwoMulSubgroup hk fun i hi ↦ by rw [hα i hi, mul_zero]⟩ :
        ↥(gammaTwoMulSubgroup R k hk)) := by
  refine ext_additive_gammaTwoMul hk (fun i hik hi ↦ ?_) (fun i hid hic hodd ↦ ?_)
  · simp only [exactCoeff_smul_gammaTwoMulSubgroup hk r _ hik hi, toMul_ofMul,
      GammaGroup.exactCoeff_ofCoeffs hk _ hik hi]
  · simp only [modTwoCoeff_smul_gammaTwoMulSubgroup hk r _ hid hic hodd, toMul_ofMul,
      GammaGroup.modTwoCoeff_ofCoeffs hk _ hid hic hodd, map_mul]

end ModuleStructure

/-! ### The free quotient `\mathcal{J}_k^{2k}(R)`, residue embedding, and `\mathcal{J}_k^{2k}(ℤ)` -/

namespace JenningsQuot

/-- Below degree `2 * k - 1`, coefficients in `JenningsQuot R k (2 * k)` (`2 ≤ k`) add. -/
theorem coeff_mul_lt_two_mul_sub_one {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (q₁ q₂ : JenningsQuot R k (2 * k)) {i : ℕ} (hik : k ≤ i) (hi : i < 2 * k - 1) :
    JenningsQuot.coeff i (by omega) (q₁ * q₂) hk (by omega) =
      JenningsQuot.coeff i (by omega) q₁ hk (by omega) +
        JenningsQuot.coeff i (by omega) q₂ hk (by omega) := by
  induction q₁ using Quotient.inductionOn' with | _ f => ?_
  induction q₂ using Quotient.inductionOn' with | _ g => ?_
  change PowerSeries.coeff i (f * g).1.val =
    PowerSeries.coeff i f.1.val + PowerSeries.coeff i g.1.val
  rw [Subgroup.coe_mul, coeff_mul_of_lt_add_sub_one hk hk f.2 g.2 (by omega),
    coeff_X, ite_eq_right (by omega), sub_zero]

/-- At degree `2 * k - 1`, the coefficient of `q₁ * q₂` in `JenningsQuot R k (2 * k)` (`2 ≤ k`) is
`α_{2k-1} + β_{2k-1} + k * α_k * β_k`. -/
theorem coeff_mul_two_mul_sub_one {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (q₁ q₂ : JenningsQuot R k (2 * k)) :
    JenningsQuot.coeff (2 * k - 1) (by omega) (q₁ * q₂) hk (by omega) =
      JenningsQuot.coeff (2 * k - 1) (by omega) q₁ hk (by omega) +
        JenningsQuot.coeff (2 * k - 1) (by omega) q₂ hk (by omega) +
        (k : R) * JenningsQuot.coeff k (by omega) q₁ hk (by omega) *
          JenningsQuot.coeff k (by omega) q₂ hk (by omega) := by
  induction q₁ using Quotient.inductionOn' with | _ f => ?_
  induction q₂ using Quotient.inductionOn' with | _ g => ?_
  change PowerSeries.coeff (2 * k - 1) (f * g).1.val =
    PowerSeries.coeff (2 * k - 1) f.1.val + PowerSeries.coeff (2 * k - 1) g.1.val +
      (k : R) * PowerSeries.coeff k f.1.val * PowerSeries.coeff k g.1.val
  rw [Subgroup.coe_mul, show 2 * k - 1 = k + k - 1 by omega, coeff_mul_add_sub_one hk hk f.2 g.2]

/-- Explicit multiplication law on `ofCoeffs` elements of `JenningsQuot R k (2 * k)` (`2 ≤ k`). -/
theorem ofCoeffs_two_mul_mul {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) (α β : ℕ → R) :
    ofCoeffs k (2 * k) hk α * ofCoeffs k (2 * k) hk β =
      ofCoeffs k (2 * k) hk fun i ↦
        if i = 2 * k - 1 then α (2 * k - 1) + β (2 * k - 1) + (k : R) * α k * β k
        else α i + β i := by
  apply ext_coeff hk (by omega); intro i hik hi2k; rw [coeff_ofCoeffs hk (by omega) _ hik hi2k]
  rcases eq_or_ne i (2 * k - 1) with rfl | hne
  · rw [ite_eq_left rfl, coeff_mul_two_mul_sub_one hk,
      coeff_ofCoeffs hk (by omega) α (by omega) (by omega),
      coeff_ofCoeffs hk (by omega) β (by omega) (by omega),
      coeff_ofCoeffs hk (by omega) α le_rfl (by omega),
      coeff_ofCoeffs hk (by omega) β le_rfl (by omega)]
  · rw [ite_eq_right hne, coeff_mul_lt_two_mul_sub_one hk _ _ hik (by omega),
      coeff_ofCoeffs hk (by omega) α hik (by omega), coeff_ofCoeffs hk (by omega) β hik (by omega)]

end JenningsQuot

/-- The truncated quotient `JenningsQuot R k (2 * k)` (`\mathcal{J}_k^{2k}(R)`) is an abelian
group for every `k : ℕ`. -/
noncomputable instance instCommGroupJenningsQuotTwoMul {R : Type*} [CommRing R] (k : ℕ) :
    CommGroup (JenningsQuot R k (2 * k)) :=
  { (inferInstance : Group (JenningsQuot R k (2 * k))) with
    mul_comm := fun q₁ q₂ ↦ by
      rcases lt_or_ge k 2 with hk2 | hk2
      · induction q₁ using Quotient.inductionOn' with | _ f => ?_
        induction q₂ using Quotient.inductionOn' with | _ g => ?_
        change (QuotientGroup.mk' (jkNormalSubgroup R k (2 * k))) (f * g) =
          (QuotientGroup.mk' (jkNormalSubgroup R k (2 * k))) (g * f)
        rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
        change ((f * g)⁻¹ * (g * f)).1 ∈ jenningsSubgroup R (2 * k)
        rw [jenningsSubgroup_eq_top_of_le_two (by omega)]; trivial
      · apply JenningsQuot.ext_coeff hk2 (by omega); intro i hik _
        rcases eq_or_ne i (2 * k - 1) with rfl | hne
        · rw [JenningsQuot.coeff_mul_two_mul_sub_one hk2,
            JenningsQuot.coeff_mul_two_mul_sub_one hk2]; ring
        · rw [JenningsQuot.coeff_mul_lt_two_mul_sub_one hk2 _ _ hik (by omega),
            JenningsQuot.coeff_mul_lt_two_mul_sub_one hk2 _ _ hik (by omega), add_comm] }

/-- The residue group homomorphism `\psi : \mathcal{J}_k^{2k}(R) →* Multiplicative (Fin k → R)`
sending `q` to `(α_k, ..., α_{2k-2}, k * α_k^2 - 2 * α_{2k-1})`. -/
noncomputable def jenningsResidueHom (R : Type*) [CommRing R] (k : ℕ) (hk : 2 ≤ k) :
    JenningsQuot R k (2 * k) →* Multiplicative (Fin k → R) where
  toFun q := Multiplicative.ofAdd fun j : Fin k ↦
    if j.1 + 1 < k then JenningsQuot.coeff (k + j.1) (by omega) q hk (by omega)
    else (k : R) * JenningsQuot.coeff k (by omega) q hk (by omega) ^ 2 -
      2 * JenningsQuot.coeff (2 * k - 1) (by omega) q hk (by omega)
  map_one' := by
    apply Multiplicative.toAdd.injective; funext j
    simp only [toAdd_ofAdd, toAdd_one, Pi.zero_apply]; split_ifs
    · exact JenningsQuot.coeff_one hk (by omega) (by omega) (by omega)
    · rw [JenningsQuot.coeff_one hk (by omega) hk (by omega),
        JenningsQuot.coeff_one hk (by omega) (by omega) (by omega)]; ring
  map_mul' q₁ q₂ := by
    apply Multiplicative.toAdd.injective; funext j
    simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply]; split_ifs with hj
    · exact JenningsQuot.coeff_mul_lt_two_mul_sub_one hk q₁ q₂ (by omega) (by omega)
    · rw [JenningsQuot.coeff_mul_lt_two_mul_sub_one hk q₁ q₂ le_rfl (by omega),
        JenningsQuot.coeff_mul_two_mul_sub_one hk q₁ q₂]; ring

section ResidueAPI

variable {R : Type*} [CommRing R] {k : ℕ}

/-- Coordinate formula for `jenningsResidueHom R k hk`. -/
theorem jenningsResidueHom_apply (hk : 2 ≤ k) (q : JenningsQuot R k (2 * k)) (j : Fin k) :
    (jenningsResidueHom R k hk q).toAdd j =
      if j.1 + 1 < k then JenningsQuot.coeff (k + j.1) (by omega) q hk (by omega)
      else (k : R) * JenningsQuot.coeff k (by omega) q hk (by omega) ^ 2 -
        2 * JenningsQuot.coeff (2 * k - 1) (by omega) q hk (by omega) := rfl

/-- Coordinate formula for `jenningsResidueHom R k hk` on `JenningsQuot.ofCoeffs`. -/
@[simp]
theorem jenningsResidueHom_ofCoeffs (hk : 2 ≤ k) (α : ℕ → R) (j : Fin k) :
    (jenningsResidueHom R k hk (JenningsQuot.ofCoeffs k (2 * k) hk α)).toAdd j =
      if j.1 + 1 < k then α (k + j.1) else (k : R) * α k ^ 2 - 2 * α (2 * k - 1) := by
  rw [jenningsResidueHom_apply]; split_ifs
  · exact JenningsQuot.coeff_ofCoeffs hk (by omega) α (by omega) (by omega)
  · rw [JenningsQuot.coeff_ofCoeffs hk (by omega) α le_rfl (by omega),
      JenningsQuot.coeff_ofCoeffs hk (by omega) α (by omega) (by omega)]

/-- Sharp criterion for injectivity of `jenningsResidueHom R k hk`: for any commutative ring `R` and
`2 ≤ k`, `jenningsResidueHom R k hk` is injective if and only if `(2 : R)` is not a zero-divisor. -/
theorem jenningsResidueHom_injective_iff (hk : 2 ≤ k) :
    Function.Injective (jenningsResidueHom R k hk) ↔ ∀ r : R, (2 : R) * r = 0 → r = 0 := by
  rw [injective_iff_map_eq_one]; constructor
  · intro hinj r hr
    set α : ℕ → R := fun i ↦ if i = 2 * k - 1 then r else 0
    set q := JenningsQuot.ofCoeffs k (2 * k) hk α
    have hq1 : jenningsResidueHom R k hk q = 1 := by
      apply Multiplicative.toAdd.injective; funext j
      rw [toAdd_one, Pi.zero_apply, jenningsResidueHom_ofCoeffs]
      by_cases hj : j.1 + 1 < k
      · rw [ite_eq_left hj]; exact ite_eq_right (by omega)
      · rw [ite_eq_right hj, show α k = 0 from ite_eq_right (by omega),
          show α (2 * k - 1) = r from ite_eq_left rfl, sq, zero_mul, mul_zero, zero_sub, hr,
          neg_zero]
    have h2k_lt : 2 * k - 1 < 2 * k := by omega
    have hc := congrArg (fun x ↦ JenningsQuot.coeff (2 * k - 1) h2k_lt x hk (by omega)) (hinj q hq1)
    dsimp only [q] at hc
    rw [JenningsQuot.coeff_ofCoeffs hk (by omega) α (by omega) h2k_lt,
      JenningsQuot.coeff_one hk (by omega) (by omega) h2k_lt] at hc
    rwa [show α (2 * k - 1) = r from ite_eq_left rfl] at hc
  · intro hreg q hq
    apply JenningsQuot.ext_coeff hk (by omega); intro i hik hi2k
    rw [JenningsQuot.coeff_one hk (by omega) (hk.trans hik) hi2k]
    have hcoord (j : Fin k) : (jenningsResidueHom R k hk q).toAdd j = 0 := by
      rw [hq, toAdd_one, Pi.zero_apply]
    have hbelow (m : ℕ) (hm : m + 1 < k) :
        JenningsQuot.coeff (k + m) (by omega) q hk (by omega) = 0 := by
      have hm0 := hcoord ⟨m, by omega⟩
      have hcond : (⟨m, by omega⟩ : Fin k).1 + 1 < k := hm
      rwa [jenningsResidueHom_apply, ite_eq_left hcond] at hm0
    rcases eq_or_ne i (2 * k - 1) with rfl | hne
    · have hk0 : JenningsQuot.coeff k (by omega) q hk (by omega) = 0 := by
        simpa using hbelow 0 (by omega)
      have hlast := hcoord ⟨k - 1, by omega⟩
      have hncond : ¬((⟨k - 1, by omega⟩ : Fin k).1 + 1 < k) := by dsimp only; omega
      rw [jenningsResidueHom_apply, ite_eq_right hncond, hk0, sq, zero_mul, mul_zero,
        zero_sub, neg_eq_zero] at hlast
      exact hreg _ hlast
    · have heq_km : k + (i - k) = i := by omega
      simpa [heq_km] using hbelow (i - k) (by omega)

/-- Over an integral domain `R` with `(2 : R) ≠ 0`, `jenningsResidueHom R k hk` is injective. -/
theorem jenningsResidueHom_injective [IsDomain R] (hk : 2 ≤ k) (h2 : (2 : R) ≠ 0) :
    Function.Injective (jenningsResidueHom R k hk) :=
  (jenningsResidueHom_injective_iff hk).mpr fun _ hr ↦ (mul_eq_zero.mp hr).resolve_left h2

/-- Over a characteristic-zero domain `R`, `jenningsResidueHom R k hk` is injective. -/
theorem jenningsResidueHom_injective_of_charZero [IsDomain R] [CharZero R] (hk : 2 ≤ k) :
    Function.Injective (jenningsResidueHom R k hk) :=
  jenningsResidueHom_injective hk two_ne_zero

/-- Isomorphism of `JenningsQuot R k (2 * k)` onto `(jenningsResidueHom R k hk).range` whenever
`(2 : R)` is not a zero-divisor. -/
noncomputable def jenningsResidueRangeEquiv (hk : 2 ≤ k) (h2 : ∀ r : R, (2 : R) * r = 0 → r = 0) :
    JenningsQuot R k (2 * k) ≃* ↥(jenningsResidueHom R k hk).range :=
  MulEquiv.ofBijective (jenningsResidueHom R k hk).rangeRestrict
    ⟨fun _ _ hab ↦ (jenningsResidueHom_injective_iff hk).mpr h2 (congrArg Subtype.val hab),
      fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

end ResidueAPI

/-- Characteristic-`2` counterexample: over `ZMod 2` (`\mathbb{F}_2`) at `k = 3`, there does not
exist any injective group homomorphism `JenningsQuot (ZMod 2) 3 6 →* Multiplicative (Fin 3 →
ZMod 2)`. -/
theorem not_exists_injective_jenningsQuot_zmod_two_three :
    ¬∃ φ : JenningsQuot (ZMod 2) 3 6 →* Multiplicative (Fin 3 → ZMod 2),
      Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  have hk3 : (2 : ℕ) ≤ 3 := by decide
  set g : JenningsQuot (ZMod 2) 3 (2 * 3) :=
    JenningsQuot.ofCoeffs 3 (2 * 3) hk3 fun i ↦ if i = 3 then 1 else 0
  have hg_sq_ne_one : g * g ≠ 1 := by
    intro h1
    have hc := congrArg (fun q : JenningsQuot (ZMod 2) 3 (2 * 3) ↦
      JenningsQuot.coeff (2 * 3 - 1) (by decide) q hk3 (by decide)) h1
    rw [JenningsQuot.coeff_mul_two_mul_sub_one hk3,
      JenningsQuot.coeff_ofCoeffs hk3 (by decide) _ (by decide) (by decide),
      JenningsQuot.coeff_ofCoeffs hk3 (by decide) _ le_rfl (by decide),
      JenningsQuot.coeff_one hk3 (by decide) (by decide) (by decide)] at hc
    change (0 : ZMod 2) + 0 + (3 : ZMod 2) * 1 * 1 = 0 at hc; revert hc; decide
  have hφ_sq : φ (g * g) = 1 := by
    rw [map_mul]; apply Multiplicative.toAdd.injective; funext j
    rw [toAdd_mul, toAdd_one, Pi.add_apply, Pi.zero_apply]
    exact (by decide : ∀ x : ZMod 2, x + x = 0) ((φ g).toAdd j)
  exact hg_sq_ne_one (hφ (hφ_sq.trans (map_one φ).symm))

/-! ### Integer specialization: cokernel `ℤ^k / Im(ψ) ≃+ ZMod 2` and `\mathcal{J}_k^{2k}(ℤ) ≃ ℤ^k`
-/

private theorem zmod_two_sq_eq_self (x : ZMod 2) : x ^ 2 = x := by revert x; decide

private theorem jenningsResidueParity_surjective {k : ℕ} (hk : 2 ≤ k) :
    Function.Surjective
      ({ toFun := fun v : Fin k → ℤ ↦
          (k : ZMod 2) * (v ⟨0, by omega⟩ : ZMod 2) - (v ⟨k - 1, by omega⟩ : ZMod 2)
         map_zero' := by simp
         map_add' := fun u v ↦ by simp only [Pi.add_apply, Int.cast_add]; ring } :
        (Fin k → ℤ) →+ ZMod 2) := by
  intro z; classical
  refine ⟨Pi.single ⟨k - 1, by omega⟩ (-(z.val : ℤ)), ?_⟩
  have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  simp [Pi.single_eq_of_ne hne]

private theorem jenningsResidueParity_ker {k : ℕ} (hk : 2 ≤ k) :
    ({ toFun := fun v : Fin k → ℤ ↦
        (k : ZMod 2) * (v ⟨0, by omega⟩ : ZMod 2) - (v ⟨k - 1, by omega⟩ : ZMod 2)
       map_zero' := by simp
       map_add' := fun u v ↦ by simp only [Pi.add_apply, Int.cast_add]; ring } :
      (Fin k → ℤ) →+ ZMod 2).ker =
      (jenningsResidueHom ℤ k hk).toAdditiveLeft.range := by
  ext v; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]; constructor
  · intro hv; dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hv
    have hv' : (((k : ℤ) * v ⟨0, by omega⟩ ^ 2 - v ⟨k - 1, by omega⟩ : ℤ) : ZMod 2) = 0 := by
      push_cast; rw [zmod_two_sq_eq_self]; exact hv
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hv'
    push_cast at hm
    set α : ℕ → ℤ := fun i ↦ if hi : k ≤ i ∧ i < 2 * k - 1 then v ⟨i - k, by omega⟩
      else if i = 2 * k - 1 then m else 0
    refine ⟨Additive.ofMul (JenningsQuot.ofCoeffs k (2 * k) hk α), funext fun j ↦ ?_⟩
    change (jenningsResidueHom ℤ k hk (JenningsQuot.ofCoeffs k (2 * k) hk α)).toAdd j = v j
    rw [jenningsResidueHom_ofCoeffs hk]; by_cases hj : j.1 + 1 < k
    · rw [ite_eq_left hj, show α (k + j.1) = v ⟨k + j.1 - k, by omega⟩ from
        dite_eq_left ⟨by omega, by omega⟩]
      exact congrArg v (Fin.ext (by dsimp only; omega))
    · rw [ite_eq_right hj]
      have hαk : α k = v ⟨0, by omega⟩ :=
        (dite_eq_left ⟨le_rfl, by omega⟩).trans (congrArg v (Fin.ext (by dsimp only; omega)))
      have hα2k : α (2 * k - 1) = m := by
        dsimp only [α]; rw [dite_eq_right (by omega), ite_eq_left rfl]
      rw [hαk, hα2k, congrArg v (Fin.ext (by dsimp only; omega) : j = ⟨k - 1, by omega⟩)]
      linear_combination hm
  · rintro ⟨x, rfl⟩
    change (k : ZMod 2) * (((jenningsResidueHom ℤ k hk x.toMul).toAdd ⟨0, by omega⟩ : ℤ) : ZMod 2) -
      (((jenningsResidueHom ℤ k hk x.toMul).toAdd ⟨k - 1, by omega⟩ : ℤ) : ZMod 2) = 0
    have h0cond : (⟨0, by omega⟩ : Fin k).1 + 1 < k := by dsimp only; omega
    have hkcond : ¬((⟨k - 1, by omega⟩ : Fin k).1 + 1 < k) := by dsimp only; omega
    rw [jenningsResidueHom_apply hk _ ⟨0, by omega⟩, ite_eq_left h0cond,
      jenningsResidueHom_apply hk _ ⟨k - 1, by omega⟩, ite_eq_right hkcond]
    dsimp only; simp only [Nat.add_zero]; push_cast
    rw [zmod_two_sq_eq_self, show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero, sub_self]

/-- Over `ℤ`, the quotient of `Fin k → ℤ` (`ℤ^k`) by the image of `jenningsResidueHom ℤ k hk` is
additively isomorphic to `ZMod 2` (`ℤ / 2ℤ`). -/
noncomputable def jenningsResidueQuotientIntEquiv (k : ℕ) (hk : 2 ≤ k) :
    ((Fin k → ℤ) ⧸ AddSubgroup.map (jenningsResidueHom ℤ k hk).toAdditiveLeft ⊤) ≃+ ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq
      (by exact (AddMonoidHom.range_eq_map _).symm.trans (jenningsResidueParity_ker hk).symm)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      { toFun := fun v : Fin k → ℤ ↦
          (k : ZMod 2) * (v ⟨0, by omega⟩ : ZMod 2) - (v ⟨k - 1, by omega⟩ : ZMod 2)
        map_zero' := by simp
        map_add' := fun u v ↦ by simp only [Pi.add_apply, Int.cast_add]; ring }
      (by exact jenningsResidueParity_surjective hk))

/-- The image of `jenningsResidueHom ℤ k hk` has index `2` inside `Fin k → ℤ`. -/
theorem jenningsResidueRange_index (k : ℕ) (hk : 2 ≤ k) :
    (jenningsResidueHom ℤ k hk).toAdditiveLeft.range.index = 2 := by
  rw [AddSubgroup.index_eq_card, AddMonoidHom.range_eq_map,
    Nat.card_congr (jenningsResidueQuotientIntEquiv k hk).toEquiv, Nat.card_zmod]

private theorem two_mul_ediv_two_sub_one (a : ℤ) : 2 * (a * (a - 1) / 2) = a * (a - 1) := by
  refine Int.mul_ediv_cancel' ?_
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m - 1), by ring⟩
  · exact ⟨(2 * m + 1) * m, by ring⟩

private theorem ediv_two_sub_one_add (a b : ℤ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  have h2 : 2 * ((a + b) * (a + b - 1) / 2) =
      2 * (a * (a - 1) / 2 + b * (b - 1) / 2 + a * b) := by
    rw [mul_add, mul_add, two_mul_ediv_two_sub_one, two_mul_ediv_two_sub_one,
      two_mul_ediv_two_sub_one]; ring
  omega

/-- Explicit multiplicative group isomorphism `\mathcal{J}_k^{2k}(ℤ) ≃* Multiplicative (Fin k → ℤ)`
sending `q` to `(α_k, ..., α_{2k-2}, α_{2k-1} - k * (α_k * (α_k - 1) / 2))`. -/
noncomputable def jenningsQuotTwoMulIntEquiv (k : ℕ) (hk : 2 ≤ k) :
    JenningsQuot ℤ k (2 * k) ≃* Multiplicative (Fin k → ℤ) where
  toFun q := Multiplicative.ofAdd fun j : Fin k ↦
    if j.1 + 1 < k then JenningsQuot.coeff (k + j.1) (by omega) q hk (by omega)
    else JenningsQuot.coeff (2 * k - 1) (by omega) q hk (by omega) -
      (k : ℤ) * (JenningsQuot.coeff k (by omega) q hk (by omega) *
        (JenningsQuot.coeff k (by omega) q hk (by omega) - 1) / 2)
  invFun u := JenningsQuot.ofCoeffs k (2 * k) hk fun i ↦
    if hi : k ≤ i ∧ i < 2 * k - 1 then u.toAdd ⟨i - k, by omega⟩
    else if i = 2 * k - 1 then u.toAdd ⟨k - 1, by omega⟩ +
      (k : ℤ) * (u.toAdd ⟨0, by omega⟩ * (u.toAdd ⟨0, by omega⟩ - 1) / 2)
    else 0
  left_inv q := by
    apply JenningsQuot.ext_coeff hk (by omega); intro i hik hi2k
    rw [JenningsQuot.coeff_ofCoeffs hk (by omega) _ hik hi2k]
    rcases eq_or_ne i (2 * k - 1) with rfl | hne
    · rw [dite_eq_right (by omega), ite_eq_left rfl]
      have h0cond : (⟨0, by omega⟩ : Fin k).1 + 1 < k := by dsimp only; omega
      have hkcond : ¬((⟨k - 1, by omega⟩ : Fin k).1 + 1 < k) := by dsimp only; omega
      simp only [toAdd_ofAdd]; rw [ite_eq_right hkcond, ite_eq_left h0cond]
      simp only [Nat.add_zero]; ring
    · rw [dite_eq_left ⟨hik, by omega⟩]
      have hicond : (⟨i - k, by omega⟩ : Fin k).1 + 1 < k := by dsimp only; omega
      simp only [toAdd_ofAdd]; rw [ite_eq_left hicond]
      have hik_eq : k + (i - k) = i := by omega
      simp only [hik_eq]
  right_inv u := by
    apply Multiplicative.toAdd.injective; funext j; simp only [toAdd_ofAdd]
    by_cases hj : j.1 + 1 < k
    · rw [ite_eq_left hj, JenningsQuot.coeff_ofCoeffs hk (by omega) _ (by omega) (by omega),
        dite_eq_left ⟨by omega, by omega⟩]
      exact congrArg u.toAdd (Fin.ext (by dsimp only; omega))
    · rw [ite_eq_right hj]
      have h2k_lt : 2 * k - 1 < 2 * k := by omega
      have hk_lt : k < 2 * k := by omega
      rw [JenningsQuot.coeff_ofCoeffs hk (by omega) _ (by omega) h2k_lt,
        JenningsQuot.coeff_ofCoeffs hk (by omega) _ le_rfl hk_lt,
        dite_eq_right (by omega), ite_eq_left rfl, dite_eq_left ⟨le_rfl, by omega⟩,
        congrArg u.toAdd (Fin.ext (by dsimp only; omega) : j = ⟨k - 1, by omega⟩),
        congrArg u.toAdd (Fin.ext (by dsimp only; omega) :
          (⟨k - k, by omega⟩ : Fin k) = ⟨0, by omega⟩)]
      ring
  map_mul' q₁ q₂ := by
    apply Multiplicative.toAdd.injective; funext j
    simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply]; split_ifs with hj
    · exact JenningsQuot.coeff_mul_lt_two_mul_sub_one hk q₁ q₂ (by omega) (by omega)
    · rw [JenningsQuot.coeff_mul_two_mul_sub_one hk q₁ q₂,
        JenningsQuot.coeff_mul_lt_two_mul_sub_one hk q₁ q₂ le_rfl (by omega),
        ediv_two_sub_one_add]; ring

/-- Additive group isomorphism `Additive (JenningsQuot ℤ k (2 * k)) ≃+ (Fin k → ℤ)`. -/
noncomputable def jenningsQuotTwoMulIntAddEquiv (k : ℕ) (hk : 2 ≤ k) :
    Additive (JenningsQuot ℤ k (2 * k)) ≃+ (Fin k → ℤ) :=
  (jenningsQuotTwoMulIntEquiv k hk).toAdditiveLeft

end Papers.arxiv_2407_14019
