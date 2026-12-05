module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Pavez-Cornejo, "On the
   abelianization of certain groups of formal power series", arXiv:2407.14019,
   https://arxiv.org/abs/2407.14019v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.Finiteness
public import Papers.arxiv_2407_14019.CommutatorBound
public import Papers.arxiv_2407_14019.GammaQuotient
public import Papers.arxiv_2407_14019.TorsionSubgroup

import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Factored `\Gamma_k` Abelianization, PID Torsion Bound, and Free Splitting

This module formalizes the second half of Section 3.2 and the first half of Section 3.4 of
`arXiv:2407.14019` (`v1`) under standard Lean axioms:

1. From Section 3.2 (lines 805–917), we prove that `H_k = reductionSubgroup R k hk` is contained
   in `\ker(\tilde{\pi})`, construct the factored surjective homomorphism
   `\rho = gammaToAbelianization R k hk : \Gamma_k →* H_1(\mathcal{J}_k(R))` together with its
   commutative diagrams and uniqueness, identify `\ker(\rho) = [\Gamma_k, \Gamma_k]` under
   discrete topology on `R`, establish the induced quotient isomorphism
   `p'(\mathcal{J}_{2k}^{c_k}(R)) / [\Gamma_k, \Gamma_k] ≃* \pi(\mathcal{J}_{2k}(R))` (and onto
   `T(H_1(\mathcal{J}_k(R)))` over a torsion-free domain), and prove the Smith normal form
   classification bound for `T(H_1(\mathcal{J}_k(R)))` over a torsion-free PID whenever
   `[\Gamma_k, \Gamma_k]` is invariant under `R`-scalar multiplication on
   `p'(\mathcal{J}_{2k}^{c_k}(R))`.
2. From Section 3.4 (lines 1188–1215), we construct the factored surjection
   `\varphi = abelianizationToJenningsQuotTwoMul R k hk : H_1(\mathcal{J}_k(R)) →*
   \mathcal{J}_k^{2k}(R)` over any `T_1` commutative topological ring, identify
   `\ker(\varphi) = \pi(\mathcal{J}_{2k}(R))`, deduce `H_1(\mathcal{J}_k(R)) ≃*
   \mathcal{J}_k^{2k}(R)` when `2 ∈ Rˣ`, establish the short exact sequence
   `1 → T(H_1(\mathcal{J}_k(R))) → H_1(\mathcal{J}_k(R)) → \mathcal{J}_k^{2k}(R) → 1` over a
   torsion-free `T_1` topological domain, prove finite generation of `H_1(\mathcal{J}_k(ℤ))` from
   its explicit finite elementary generating set, and construct the direct-product splitting
   `H_1(\mathcal{J}_k(ℤ)) ≃* \mathcal{J}_k^{2k}(ℤ) × T(H_1(\mathcal{J}_k(ℤ)))`.

## Main declarations

* `Papers.arxiv_2407_14019.reductionSubgroup_le_ker_jenningsQuotToAbelianization` and
  `Papers.arxiv_2407_14019.gammaToAbelianization`: containment `H_k ≤ \ker(\tilde{\pi})` and
  factored projection `\rho : \Gamma_k →* H_1(\mathcal{J}_k(R))`.
* `Papers.arxiv_2407_14019.commutator_gammaGroup_le_gammaTwoMulSubgroup` and
  `Papers.arxiv_2407_14019.map_gammaTwoMulSubgroup_gammaToAbelianization`: containment
  `[\Gamma_k, \Gamma_k] ≤ p'(\mathcal{J}_{2k}^{c_k}(R))` and image identity
  `\rho(p'(\mathcal{J}_{2k}^{c_k}(R))) = \pi(\mathcal{J}_{2k}(R))`.
* `Papers.arxiv_2407_14019.ker_gammaToAbelianization`,
  `Papers.arxiv_2407_14019.gammaTwoMulQuotCommutatorEquivPiSubgroup`, and
  `Papers.arxiv_2407_14019.gammaTwoMulQuotCommutatorEquivTorsion`: discrete-topology kernel
  `\ker(\rho) = [\Gamma_k, \Gamma_k]` and induced torsion quotient isomorphisms.
* `Papers.arxiv_2407_14019.gammaCommutatorSubmodule`,
  `Papers.arxiv_2407_14019.exists_gammaTwoMulQuotient_linearEquiv_pi_quotient`,
  `Papers.arxiv_2407_14019.exists_torsion_jenningsAbelianization_equiv_pi_quotient`, and
  `Papers.arxiv_2407_14019.exists_torsion_jenningsAbelianization_int_equiv_pi_quotient`:
  classification of `T(H_1(\mathcal{J}_k(R)))` over a torsion-free PID (and unconditionally over
  `ℤ`) as a finite product of at most `(c_k - 2k) / 2` cyclic quotients `R ⧸ (p_i)` with `p_i ∣ 4`.
* `Papers.arxiv_2407_14019.abelianizationToJenningsQuotTwoMul`,
  `Papers.arxiv_2407_14019.ker_abelianizationToJenningsQuotTwoMul`,
  `Papers.arxiv_2407_14019.jenningsAbelianizationEquivOfIsUnitTwo`,
  `Papers.arxiv_2407_14019.mulExact_torsion_subtype_abelianizationToJenningsQuotTwoMul`, and
  `Papers.arxiv_2407_14019.exact_torsion_subtype_abelianizationToJenningsQuotTwoMul`: the
  factored projection `\varphi : H_1(\mathcal{J}_k(R)) →* \mathcal{J}_k^{2k}(R)`, its `2 ∈ Rˣ`
  isomorphism, and the torsion-free exact sequence.
* `Papers.arxiv_2407_14019.jenningsAbelianization_int_eq_closure`,
  `Papers.arxiv_2407_14019.fg_jenningsAbelianization_int`,
  `Papers.arxiv_2407_14019.jenningsAbelianizationIntSection`, and
  `Papers.arxiv_2407_14019.jenningsAbelianizationIntSplitEquiv`: explicit finite generation and
  splitting of `H_1(\mathcal{J}_k(ℤ))`.

## Source correspondence

* Section 3.2, Proposition 3.2.3 (`reductionSubgroup_le_ker_jenningsQuotToAbelianization`,
  `jenningsAbelianizationMk_jkElem_two_mul_add_two_eq_one`), `\rho` and commutative diagrams on
  lines 855–873 (`gammaToAbelianization`, `gammaToAbelianization_comp_gammaMk`,
  `gammaToAbelianization_comp_jkToGamma`, `gammaToAbelianization_unique`,
  `map_gammaTwoMulSubgroup_gammaToAbelianization`), kernel and quotient identification on lines
  898–906 (`ker_gammaToAbelianization`, `gammaTwoMulToPiSubgroup`,
  `gammaTwoMulQuotCommutatorEquivPiSubgroup`, `gammaTwoMulQuotCommutatorEquivTorsion`), and
  Proposition 3.2.5 (`\label{prop:clasi}`,
  `exists_gammaTwoMulQuotient_linearEquiv_pi_quotient`,
  `exists_torsion_jenningsAbelianization_equiv_pi_quotient`,
  `instSMulGammaTwoMulSubgroup_int_eq_zsmul`,
  `exists_torsion_jenningsAbelianization_int_equiv_pi_quotient`).
* Section 3.4, `\varphi` and commutative diagram on lines 1188–1197
  (`abelianizationToJenningsQuotTwoMul`, `abelianizationToJenningsQuotTwoMul_comp_mk`,
  `abelianizationToJenningsQuotTwoMul_surjective`, `ker_abelianizationToJenningsQuotTwoMul`),
  Proposition 3.4.1 on line 1199 (`piSubgroupTwoMul_eq_bot_of_isUnit_two`,
  `jenningsAbelianizationEquivOfIsUnitTwo`), Proposition 3.4.2 on line 1205
  (`ker_abelianizationToJenningsQuotTwoMul_eq_torsion`,
  `mulExact_torsion_subtype_abelianizationToJenningsQuotTwoMul`,
  `exact_torsion_subtype_abelianizationToJenningsQuotTwoMul`), and lines 1210–1214
  (`jenningsAbelianization_int_eq_closure`, `fg_jenningsAbelianization_int`,
  `jenningsAbelianizationIntSection`, `jenningsAbelianizationIntSplitEquiv`,
  `jenningsAbelianizationIntSplitPiEquiv`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_14019

open PowerSeries
open scoped commutatorElement

/-! ### Containment `H_k ≤ \ker(\tilde{\pi})` and factored projection `\rho` -/

/-- Congruence helper for `jkElem` along equal degrees. -/
private theorem jkElem_congr_deg' {R : Type*} [CommRing R] {k n₁ n₂ : ℕ} (hk : 2 ≤ k)
    (h₁ : k ≤ n₁) (h₂ : k ≤ n₂) (hn : n₁ = n₂) (α : R) :
    jkElem R hk n₁ h₁ α = jkElem R hk n₂ h₂ α := by
  subst hn
  rfl

/-- When `2 ≤ k` and `k % 4 ≠ 0`, the elementary class `\pi(X + α X^{2k+2})` vanishes in
`JenningsAbelianization R k` for all `α ∈ R`. -/
theorem jenningsAbelianizationMk_jkElem_two_mul_add_two_eq_one {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) (hk4 : k % 4 ≠ 0) (α : R) :
    jenningsAbelianizationMk R k (jkElem R hk (2 * k + 2) (by omega) α) = 1 := by
  set u := ⁅jkElem R hk (k + 2) (by omega) α, jkElem R hk (k + 1) (by omega) 1⁆
  have hcb_le : commutatorBound k ≤ 3 * k + 2 := by
    rw [commutatorBound_def]
    split_ifs <;> omega
  have hd1 := (pow_dvd_pow X (by omega : commutatorBound k ≤ 3 * (k + 1))).trans
    (X_pow_dvd_commutator_jkElem_succ hk (l := k + 1) (by omega) α)
  change X ^ commutatorBound k ∣ u.1.val - _ at hd1
  rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hd1
  have hd2 : X ^ commutatorBound k ∣
      C (commutatorConst (k + 2) (k + 1) • α) * X ^ (3 * (k + 1) - 1) :=
    (pow_dvd_pow X (by omega : commutatorBound k ≤ 3 * (k + 1) - 1)).mul_left _
  have hdvd : X ^ commutatorBound k ∣
      u.1.val - (jkElem R hk (2 * k + 2) (by omega) α).1.val := by
    rw [jkElem_coe, jenningsElem_val]
    exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
  rw [← jenningsAbelianizationMk_eq_of_X_pow_dvd hk hdvd, jenningsAbelianizationMk_commutator]

/-- Elementary generators in degrees `m ≥ reductionBound k` whose odd-degree coefficients lie in
`Ideal.span {(2 : R)}` map to `1` in `JenningsAbelianization R k`. -/
private theorem jenningsAbelianizationMk_jkElem_eq_one_of_reductionBound_le {R : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {k m : ℕ} (hk : 2 ≤ k)
    (hm : reductionBound k ≤ m) {α : R} (hodd_two : m % 2 = 1 → α ∈ Ideal.span {(2 : R)}) :
    jenningsAbelianizationMk R k (jkElem R hk m ((le_reductionBound k).trans hm) α) = 1 := by
  have hkm : k ≤ m := (le_reductionBound k).trans hm
  have h2k1 : 2 * k + 1 ≤ m := (reductionBound_bounds k).1.trans hm
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rcases eq_or_lt_of_le (by omega : k + 1 ≤ j) with rfl | hj
    · have hk4 : k % 4 ≠ 0 := by
        intro hk0
        rw [reductionBound_def] at hm
        split_ifs at hm <;> omega
      rw [jkElem_congr_deg' hk hkm (by omega) (show (k + 1) + (k + 1) = 2 * k + 2 by omega) α]
      exact jenningsAbelianizationMk_jkElem_two_mul_add_two_eq_one hk hk4 α
    · rw [jkElem_congr_deg' hk hkm (by omega) (show j + j = 2 * j by omega) α]
      exact jenningsAbelianizationMk_jkElem_two_mul_eq_one hk (by omega) α
  · obtain ⟨β, rfl⟩ := Ideal.mem_span_singleton.mp (hodd_two (by omega))
    rw [← jenningsAbelianizationMk_jkElem_sq hk hkm h2k1 β]
    rcases eq_or_lt_of_le (by omega : k ≤ j) with rfl | hj1
    · have hk4 : k % 4 = 3 := by
        rw [reductionBound_def] at hm
        split_ifs at hm <;> omega
      exact jenningsAbelianizationMk_jkElem_two_mul_add_one_sq_of_mod_four_eq_three hk hk4 β
    rcases eq_or_lt_of_le (by omega : k + 1 ≤ j) with rfl | hj2
    · have hk4 : k % 4 ≠ 0 := by
        intro hk0
        rw [reductionBound_def] at hm
        split_ifs at hm <;> omega
      rw [jkElem_congr_deg' hk hkm (by omega) (show 2 * (k + 1) + 1 = 2 * k + 3 by omega) β]
      exact jenningsAbelianizationMk_jkElem_two_mul_add_three_sq hk hk4 β
    · exact jenningsAbelianizationMk_jkElem_two_mul_add_one_sq hk (by omega) β

/-- The normal subgroup `reductionSubgroup R k hk` (`H_k`) is contained in the kernel of
`jenningsQuotToAbelianization R k hk` (`\tilde{\pi}`). -/
theorem reductionSubgroup_le_ker_jenningsQuotToAbelianization {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) :
    reductionSubgroup R k hk ≤ (jenningsQuotToAbelianization R k hk).ker := by
  intro q hq
  rw [mem_reductionSubgroup_iff] at hq
  have hd2 : 2 ≤ reductionBound k := hk.trans (le_reductionBound k)
  have hbuild : ∀ d : ℕ, (hd : reductionBound k + d ≤ commutatorBound k) →
      ∃ g : Jk R k, g.1 ∈ jenningsSubgroup R (reductionBound k) ∧
        jenningsAbelianizationMk R k g = 1 ∧
        (∀ i, reductionBound k ≤ i → (hi : i < reductionBound k + d) →
          coeff i g.1.val =
            JenningsQuot.coeff i (hi.trans_le hd) q hk (le_commutatorBound k)) ∧
        (∀ i, reductionBound k + d ≤ i → i < commutatorBound k → coeff i g.1.val = 0) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨1, one_mem _, map_one _, fun _ hid hi ↦ absurd hi (by omega), fun i hid _ ↦ ?_⟩
      change coeff i (X : R⟦X⟧) = 0
      rw [coeff_X, ite_eq_right (by omega)]
    | succ d ih =>
      intro hd
      set m := reductionBound k + d
      have hm_lt : m < commutatorBound k := by omega
      have hm_ge : reductionBound k ≤ m := Nat.le_add_right _ _
      obtain ⟨g, hg_d, hg_pi, hg_lt, hg_ge⟩ := ih (by omega)
      set α := JenningsQuot.coeff m hm_lt q hk (le_commutatorBound k)
      set e := jkElem R hk m ((le_reductionBound k).trans hm_ge) α
      have he_d : e.1 ∈ jenningsSubgroup R (reductionBound k) :=
        jkElem_mem_jenningsSubgroup hk ((le_reductionBound k).trans hm_ge) hm_ge α
      have he_pi : jenningsAbelianizationMk R k e = 1 :=
        jenningsAbelianizationMk_jkElem_eq_one_of_reductionBound_le hk hm_ge
          (hq.2 m hm_ge hm_lt)
      refine ⟨g * e, mul_mem hg_d he_d, by rw [map_mul, hg_pi, he_pi, mul_one],
        fun i hid hi ↦ ?_, fun i hid hic ↦ ?_⟩
      · have hlt_add : i < reductionBound k + reductionBound k - 1 := by
          have := commutatorBound_lt_two_mul_reductionBound_sub_one k; omega
        change coeff i (g.1 * e.1).val = _
        rw [coeff_mul_of_lt_add_sub_one hd2 hd2 hg_d he_d hlt_add,
          coeff_X, ite_eq_right (by omega), sub_zero]
        rcases eq_or_lt_of_le (by omega : i ≤ m) with rfl | him
        · rw [hg_ge m le_rfl hm_lt, zero_add, jkElem_coe,
            coeff_jenningsElem_self m (hd2.trans hm_ge) α]
        · rw [hg_lt i hid him, jkElem_coe, coeff_jenningsElem, ite_eq_right (by omega),
            ite_eq_right (by omega), add_zero, add_zero]
      · have hlt_add : i < reductionBound k + reductionBound k - 1 := by
          have := commutatorBound_lt_two_mul_reductionBound_sub_one k; omega
        change coeff i (g.1 * e.1).val = 0
        rw [coeff_mul_of_lt_add_sub_one hd2 hd2 hg_d he_d hlt_add,
          coeff_X, ite_eq_right (by omega), sub_zero, hg_ge i (by omega) hic, zero_add,
          jkElem_coe, coeff_jenningsElem, ite_eq_right (by omega), ite_eq_right (by omega),
          add_zero]
  have hsum : reductionBound k + (commutatorBound k - reductionBound k) = commutatorBound k := by
    have := (reductionBound_bounds k).2; omega
  obtain ⟨g, hg_d, hg_pi, hg_lt, -⟩ := hbuild (commutatorBound k - reductionBound k) hsum.le
  have hq_eq : jenningsQuotMk R k (commutatorBound k) g = q := by
    apply JenningsQuot.ext_coeff hk (le_commutatorBound k)
    intro i hik hic
    rw [JenningsQuot.coeff_mk]
    rcases lt_or_ge i (reductionBound k) with hid | hid
    · rw [mem_jenningsSubgroup_iff_coeff.mp hg_d i (hk.trans hik) hid, hq.1 i hik hid]
    · exact hg_lt i hid (hsum.symm ▸ hic)
  rw [MonoidHom.mem_ker, ← hq_eq, jenningsQuotToAbelianization_mk]
  exact hg_pi

/-- The factored surjective group homomorphism
`\rho : \Gamma_k →* H_1(\mathcal{J}_k(R))` induced on `GammaGroup R k hk` by
`jenningsQuotToAbelianization R k hk`. -/
noncomputable def gammaToAbelianization (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) (hk : 2 ≤ k) :
    GammaGroup R k hk →* JenningsAbelianization R k :=
  QuotientGroup.lift (reductionSubgroup R k hk) (jenningsQuotToAbelianization R k hk)
    (reductionSubgroup_le_ker_jenningsQuotToAbelianization hk)

/-- Explicit definition of `gammaToAbelianization`. -/
theorem gammaToAbelianization_def (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) (hk : 2 ≤ k) :
    gammaToAbelianization R k hk =
      QuotientGroup.lift (reductionSubgroup R k hk) (jenningsQuotToAbelianization R k hk)
        (reductionSubgroup_le_ker_jenningsQuotToAbelianization hk) :=
  rfl

/-- Evaluating `gammaToAbelianization` on `gammaMk R k hk q`. -/
@[simp, grind =]
theorem gammaToAbelianization_gammaMk {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k)
    (q : JenningsQuot R k (commutatorBound k)) :
    gammaToAbelianization R k hk (gammaMk R k hk q) =
      jenningsQuotToAbelianization R k hk q :=
  rfl

/-- Evaluating `gammaToAbelianization` on `jkToGamma R k hk f`. -/
@[simp, grind =]
theorem gammaToAbelianization_jkToGamma {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) (f : Jk R k) :
    gammaToAbelianization R k hk (jkToGamma R k hk f) =
      jenningsAbelianizationMk R k f :=
  rfl

/-- Commutative diagram identity `\rho ∘ p' = \tilde{\pi}`. -/
@[simp]
theorem gammaToAbelianization_comp_gammaMk (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) (hk : 2 ≤ k) :
    (gammaToAbelianization R k hk).comp (gammaMk R k hk) =
      jenningsQuotToAbelianization R k hk := by
  ext q
  rfl

/-- Commutative diagram identity `\rho ∘ (p' ∘ p) = \pi`. -/
@[simp]
theorem gammaToAbelianization_comp_jkToGamma (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) (hk : 2 ≤ k) :
    (gammaToAbelianization R k hk).comp (jkToGamma R k hk) =
      jenningsAbelianizationMk R k := by
  ext f
  rfl

/-- Uniqueness of `\rho`: any group homomorphism `\psi : \Gamma_k →* H_1(\mathcal{J}_k(R))`
satisfying `\psi ∘ p' = \tilde{\pi}` equals `gammaToAbelianization R k hk`. -/
theorem gammaToAbelianization_unique {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k)
    {ψ : GammaGroup R k hk →* JenningsAbelianization R k}
    (hψ : ψ.comp (gammaMk R k hk) = jenningsQuotToAbelianization R k hk) :
    ψ = gammaToAbelianization R k hk := by
  apply DFunLike.ext
  intro x
  obtain ⟨q, rfl⟩ := gammaMk_surjective hk x
  exact DFunLike.congr_fun hψ q

/-- `gammaToAbelianization R k hk` is surjective. -/
theorem gammaToAbelianization_surjective (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) (hk : 2 ≤ k) :
    Function.Surjective (gammaToAbelianization R k hk) := by
  intro y
  obtain ⟨f, rfl⟩ := jenningsAbelianizationMk_surjective R k y
  exact ⟨jkToGamma R k hk f, rfl⟩

/-- The commutator subgroup `[\Gamma_k, \Gamma_k]` is contained in `gammaTwoMulSubgroup R k hk`
(`p'(\mathcal{J}_{2k}^{c_k}(R))`). -/
theorem commutator_gammaGroup_le_gammaTwoMulSubgroup {R : Type*} [CommRing R] {k : ℕ}
    (hk : 2 ≤ k) :
    commutator (GammaGroup R k hk) ≤ gammaTwoMulSubgroup R k hk := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨f, rfl⟩ := jkToGamma_surjective hk x
  obtain ⟨g, rfl⟩ := jkToGamma_surjective hk y
  rw [← map_commutatorElement]
  exact ⟨⁅f, g⁆, commutator_jk_le hk
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top f) (Subgroup.mem_top g)), rfl⟩

/-- The image of `gammaTwoMulSubgroup R k hk` (`p'(\mathcal{J}_{2k}^{c_k}(R))`) under
`gammaToAbelianization R k hk` (`\rho`) equals `piSubgroupTwoMul R k` (`\pi(\mathcal{J}_{2k}(R))`).
-/
theorem map_gammaTwoMulSubgroup_gammaToAbelianization (R : Type*) [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (k : ℕ) (hk : 2 ≤ k) :
    (gammaTwoMulSubgroup R k hk).map (gammaToAbelianization R k hk) = piSubgroupTwoMul R k := by
  ext y
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, hf, gammaToAbelianization_jkToGamma hk f⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨jkToGamma R k hk f, ⟨f, hf, rfl⟩, gammaToAbelianization_jkToGamma hk f⟩

/-! ### Discrete-topology kernel of `\rho` and induced torsion quotient isomorphisms -/

/-- Under discrete topology on `R`, the kernel of `\rho : \Gamma_k →* H_1(\mathcal{J}_k(R))` is the
algebraic commutator subgroup `commutator (GammaGroup R k hk)`. -/
theorem ker_gammaToAbelianization {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [DiscreteTopology R] {k : ℕ} (hk : 2 ≤ k) :
    (gammaToAbelianization R k hk).ker = commutator (GammaGroup R k hk) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨q, rfl⟩ := gammaMk_surjective hk x
    rw [MonoidHom.mem_ker, gammaToAbelianization_gammaMk, ← MonoidHom.mem_ker,
      ker_jenningsQuotToAbelianization hk] at hx
    have hmap : (commutator (JenningsQuot R k (commutatorBound k))).map (gammaMk R k hk) ≤
        commutator (GammaGroup R k hk) := by
      rw [commutator_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact hmap ⟨q, hx, rfl⟩
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

/-- Restricted homomorphism `p'(\mathcal{J}_{2k}^{c_k}(R)) →* \pi(\mathcal{J}_{2k}(R))` induced by
`gammaToAbelianization R k hk`. -/
noncomputable def gammaTwoMulToPiSubgroup (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) (hk : 2 ≤ k) :
    ↥(gammaTwoMulSubgroup R k hk) →* ↥(piSubgroupTwoMul R k) where
  toFun x := ⟨gammaToAbelianization R k hk x.1, by
    exact map_gammaTwoMulSubgroup_gammaToAbelianization R k hk ▸ ⟨x.1, x.2, rfl⟩⟩
  map_one' := by exact Subtype.ext (map_one _)
  map_mul' x y := by exact Subtype.ext (map_mul _ x.1 y.1)

/-- `gammaTwoMulToPiSubgroup R k hk` is surjective. -/
theorem gammaTwoMulToPiSubgroup_surjective {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) :
    Function.Surjective (gammaTwoMulToPiSubgroup R k hk) := by
  rintro ⟨y, hy⟩
  rw [← map_gammaTwoMulSubgroup_gammaToAbelianization R k hk] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨⟨x, hx⟩, rfl⟩

/-- Under discrete topology on `R`, the kernel of `gammaTwoMulToPiSubgroup R k hk` is
`(commutator (GammaGroup R k hk)).subgroupOf (gammaTwoMulSubgroup R k hk)`. -/
theorem ker_gammaTwoMulToPiSubgroup {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [DiscreteTopology R] {k : ℕ} (hk : 2 ≤ k) :
    (gammaTwoMulToPiSubgroup R k hk).ker =
      (commutator (GammaGroup R k hk)).subgroupOf (gammaTwoMulSubgroup R k hk) := by
  ext x
  rw [MonoidHom.mem_ker, Subtype.ext_iff]
  change gammaToAbelianization R k hk x.1 = 1 ↔ x.1 ∈ commutator (GammaGroup R k hk)
  rw [← MonoidHom.mem_ker, ker_gammaToAbelianization hk]

/-- Under discrete topology on `R`, `\rho` induces a multiplicative group isomorphism
`p'(\mathcal{J}_{2k}^{c_k}(R)) / [\Gamma_k, \Gamma_k] ≃* \pi(\mathcal{J}_{2k}(R))`. -/
noncomputable def gammaTwoMulQuotCommutatorEquivPiSubgroup {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [DiscreteTopology R] {k : ℕ} (hk : 2 ≤ k) :
    ↥(gammaTwoMulSubgroup R k hk) ⧸
        (commutator (GammaGroup R k hk)).subgroupOf (gammaTwoMulSubgroup R k hk) ≃*
      ↥(piSubgroupTwoMul R k) :=
  MulEquiv.ofBijective
    (QuotientGroup.lift
      ((commutator (GammaGroup R k hk)).subgroupOf (gammaTwoMulSubgroup R k hk))
      (gammaTwoMulToPiSubgroup R k hk)
      (by
        intro x hx
        rwa [ker_gammaTwoMulToPiSubgroup hk]))
    (by
      refine ⟨?_, ?_⟩
      · rw [injective_iff_map_eq_one]
        intro q hq
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        rw [QuotientGroup.lift_mk, ← MonoidHom.mem_ker, ker_gammaTwoMulToPiSubgroup hk] at hq
        exact (QuotientGroup.eq_one_iff x).mpr hq
      · intro y
        obtain ⟨x, rfl⟩ := gammaTwoMulToPiSubgroup_surjective hk y
        exact ⟨QuotientGroup.mk x, rfl⟩)

/-- Evaluating `gammaTwoMulQuotCommutatorEquivPiSubgroup` on a coset representative. -/
@[simp]
theorem gammaTwoMulQuotCommutatorEquivPiSubgroup_mk {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [DiscreteTopology R] {k : ℕ} (hk : 2 ≤ k)
    (x : ↥(gammaTwoMulSubgroup R k hk)) :
    (gammaTwoMulQuotCommutatorEquivPiSubgroup hk (QuotientGroup.mk x)).1 =
      gammaToAbelianization R k hk x.1 :=
  rfl

/-- Over a discrete torsion-free integral domain `R` (`[IsDomain R] [CharZero R]
[DiscreteTopology R]`), `\rho` induces a multiplicative group isomorphism
`p'(\mathcal{J}_{2k}^{c_k}(R)) / [\Gamma_k, \Gamma_k] ≃* T(H_1(\mathcal{J}_k(R)))`. -/
noncomputable def gammaTwoMulQuotCommutatorEquivTorsion {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [TopologicalSpace R] [IsTopologicalRing R] [DiscreteTopology R] {k : ℕ}
    (hk : 2 ≤ k) :
    ↥(gammaTwoMulSubgroup R k hk) ⧸
        (commutator (GammaGroup R k hk)).subgroupOf (gammaTwoMulSubgroup R k hk) ≃*
      ↥(CommGroup.torsion (JenningsAbelianization R k)) :=
  (gammaTwoMulQuotCommutatorEquivPiSubgroup hk).trans
    (MulEquiv.subgroupCongr (torsion_jenningsAbelianization_eq hk).symm)

/-- Evaluating `gammaTwoMulQuotCommutatorEquivTorsion` on a coset representative. -/
@[simp]
theorem gammaTwoMulQuotCommutatorEquivTorsion_mk {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [TopologicalSpace R] [IsTopologicalRing R] [DiscreteTopology R] {k : ℕ}
    (hk : 2 ≤ k) (x : ↥(gammaTwoMulSubgroup R k hk)) :
    (gammaTwoMulQuotCommutatorEquivTorsion hk (QuotientGroup.mk x)).1 =
      gammaToAbelianization R k hk x.1 := by
  have hsub : ∀ {A B : Subgroup (JenningsAbelianization R k)} (h : A = B) (u : A),
      (MulEquiv.subgroupCongr h u).1 = u.1 := by
    rintro _ _ rfl _
    rfl
  rw [gammaTwoMulQuotCommutatorEquivTorsion, MulEquiv.trans_apply,
    hsub (torsion_jenningsAbelianization_eq hk).symm, gammaTwoMulQuotCommutatorEquivPiSubgroup_mk]

/-! ### Smith normal form classification of `T(H_1(\mathcal{J}_k(R)))` over a torsion-free PID -/

/-- When `commutator (GammaGroup R k hk)` is closed under the `R`-module action on
`Additive ↥(gammaTwoMulSubgroup R k hk)`, it forms an `R`-submodule of
`Additive ↥(gammaTwoMulSubgroup R k hk)`. -/
noncomputable def gammaCommutatorSubmodule {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (hsub : ∀ (r : R) (x : Additive ↥(gammaTwoMulSubgroup R k hk)),
      x.toMul.1 ∈ commutator (GammaGroup R k hk) →
        (r • x).toMul.1 ∈ commutator (GammaGroup R k hk)) :
    Submodule R (Additive ↥(gammaTwoMulSubgroup R k hk)) where
  carrier := {x | x.toMul.1 ∈ commutator (GammaGroup R k hk)}
  zero_mem' := (commutator (GammaGroup R k hk)).one_mem
  add_mem' hx hy := (commutator (GammaGroup R k hk)).mul_mem hx hy
  smul_mem' r x hx := hsub r x hx

/-- Explicit membership criterion for `gammaCommutatorSubmodule`. -/
@[simp, grind =]
theorem mem_gammaCommutatorSubmodule_iff {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    {hsub : ∀ (r : R) (x : Additive ↥(gammaTwoMulSubgroup R k hk)),
      x.toMul.1 ∈ commutator (GammaGroup R k hk) →
        (r • x).toMul.1 ∈ commutator (GammaGroup R k hk)}
    {x : Additive ↥(gammaTwoMulSubgroup R k hk)} :
    x ∈ gammaCommutatorSubmodule hk hsub ↔ x.toMul.1 ∈ commutator (GammaGroup R k hk) :=
  Iff.rfl

/-- Scalar multiplication by `r : R` on the elementary element of degree `2 * k ≤ m` in
`Additive ↥(gammaTwoMulSubgroup R k hk)` multiplies its degree-`m` coefficient by `r`. -/
private theorem smul_jkToGamma_jkElem {R : Type*} [CommRing R] {k m : ℕ} (hk : 2 ≤ k)
    (h2k : 2 * k ≤ m) (r : R) :
    r • Additive.ofMul (⟨jkToGamma R k hk (jkElem R hk m (by omega) 1),
        ⟨jkElem R hk m (by omega) 1,
          jkElem_mem_jenningsSubgroup hk (by omega) h2k 1, rfl⟩⟩ :
          ↥(gammaTwoMulSubgroup R k hk)) =
      Additive.ofMul (⟨jkToGamma R k hk (jkElem R hk m (by omega) r),
        ⟨jkElem R hk m (by omega) r,
          jkElem_mem_jenningsSubgroup hk (by omega) h2k r, rfl⟩⟩ :
          ↥(gammaTwoMulSubgroup R k hk)) := by
  have hm2 : 2 ≤ m := by omega
  apply Additive.toMul.injective
  ext1
  rw [GammaGroup.ext_coords hk]
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · have hi2 : 2 ≤ i := hk.trans hik
    rw [exactCoeff_smul_gammaTwoMulSubgroup hk r _ hik hid]
    change r * coeff i (jenningsElem R m hm2 1).val =
      coeff i (jenningsElem R m hm2 r).val
    rw [coeff_jenningsElem, coeff_jenningsElem, ite_eq_right (by omega), zero_add, zero_add]
    split_ifs <;> ring
  · have hi2 : 2 ≤ i := (hk.trans (le_reductionBound k)).trans hid
    have heq : r * coeff i (jenningsElem R m hm2 1).val =
        coeff i (jenningsElem R m hm2 r).val := by
      rw [coeff_jenningsElem, coeff_jenningsElem, ite_eq_right (by omega), zero_add, zero_add]
      split_ifs <;> ring
    rw [modTwoCoeff_smul_gammaTwoMulSubgroup hk r _ hid hic hodd]
    change Ideal.Quotient.mk (Ideal.span {(2 : R)}) r *
        Ideal.Quotient.mk (Ideal.span {(2 : R)}) (coeff i (jenningsElem R m hm2 1).val) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)}) (coeff i (jenningsElem R m hm2 r).val)
    rw [← map_mul, heq]

/-- Additive group isomorphism between `(Additive ↥(gammaTwoMulSubgroup R k hk)) ⧸
gammaCommutatorSubmodule hk hsub` and `Additive ↥(piSubgroupTwoMul R k)` under discrete topology. -/
private noncomputable def gammaCommutatorQuotientAddEquivPi {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [DiscreteTopology R] {k : ℕ} (hk : 2 ≤ k)
    (hsub : ∀ (r : R) (x : Additive ↥(gammaTwoMulSubgroup R k hk)),
      x.toMul.1 ∈ commutator (GammaGroup R k hk) →
        (r • x).toMul.1 ∈ commutator (GammaGroup R k hk)) :
    ((Additive ↥(gammaTwoMulSubgroup R k hk)) ⧸ gammaCommutatorSubmodule hk hsub) ≃+
      Additive ↥(piSubgroupTwoMul R k) := by
  set W := gammaCommutatorSubmodule hk hsub
  let f : Additive ↥(gammaTwoMulSubgroup R k hk) →+ Additive ↥(piSubgroupTwoMul R k) :=
    MonoidHom.toAdditive (gammaTwoMulToPiSubgroup R k hk)
  have hf_ker : ∀ x ∈ W.toAddSubgroup, f x = 0 := by
    intro x hx
    change x ∈ W at hx
    rw [mem_gammaCommutatorSubmodule_iff, ← Subgroup.mem_subgroupOf,
      ← ker_gammaTwoMulToPiSubgroup hk, MonoidHom.mem_ker] at hx
    exact congrArg Additive.ofMul hx
  let ψ : ((Additive ↥(gammaTwoMulSubgroup R k hk)) ⧸ W) →+ Additive ↥(piSubgroupTwoMul R k) :=
    QuotientAddGroup.lift W.toAddSubgroup f hf_ker
  refine AddEquiv.ofBijective ψ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W q
    rw [Submodule.Quotient.mk_eq_zero, mem_gammaCommutatorSubmodule_iff,
      ← Subgroup.mem_subgroupOf, ← ker_gammaTwoMulToPiSubgroup hk, MonoidHom.mem_ker]
    exact Additive.ofMul.injective hq
  · intro y
    obtain ⟨u, hu⟩ := gammaTwoMulToPiSubgroup_surjective hk y.toMul
    exact ⟨Submodule.Quotient.mk (Additive.ofMul u), by
      change Additive.ofMul (gammaTwoMulToPiSubgroup R k hk u) = y
      rw [hu, ofMul_toMul]⟩

/-- Over a discrete torsion-free PID `R`, if `[\Gamma_k, \Gamma_k]` is closed under `R`-scalar
multiplication on `p'(\mathcal{J}_{2k}^{c_k}(R))`, then the quotient `R`-module
`p'(\mathcal{J}_{2k}^{c_k}(R)) / [\Gamma_k, \Gamma_k]` is `R`-linearly isomorphic to a product
`(i : Fin ((commutatorBound k - 2 * k) / 2)) → R ⧸ Ideal.span {p i}` with `p i ∣ 4` for all `i`. -/
theorem exists_gammaTwoMulQuotient_linearEquiv_pi_quotient {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [CharZero R] [TopologicalSpace R] [IsTopologicalRing R]
    [DiscreteTopology R] {k : ℕ} (hk : 2 ≤ k)
    (hsub : ∀ (r : R) (x : Additive ↥(gammaTwoMulSubgroup R k hk)),
      x.toMul.1 ∈ commutator (GammaGroup R k hk) →
        (r • x).toMul.1 ∈ commutator (GammaGroup R k hk)) :
    ∃ p : Fin ((commutatorBound k - 2 * k) / 2) → R,
      (∀ i, p i ∣ (4 : R)) ∧
        Nonempty
          (((Additive ↥(gammaTwoMulSubgroup R k hk)) ⧸ gammaCommutatorSubmodule hk hsub) ≃ₗ[R]
            ((i : Fin ((commutatorBound k - 2 * k) / 2)) → R ⧸ Ideal.span {p i})) := by
  classical
  set W := gammaCommutatorSubmodule hk hsub
  set Q := (Additive ↥(gammaTwoMulSubgroup R k hk)) ⧸ W
  set d := (commutatorBound k - 2 * k) / 2
  have hcb_even : commutatorBound k % 2 = 0 := commutatorBound_mod_two k
  have h2k_lt : 2 * k < commutatorBound k := two_mul_lt_commutatorBound k
  have hd_eq : 2 * d = commutatorBound k - 2 * k := by omega
  let g (j : Fin d) : Additive ↥(gammaTwoMulSubgroup R k hk) :=
    Additive.ofMul ⟨jkToGamma R k hk (jkElem R hk (2 * (k + j.1) + 1) (by omega) 1),
      ⟨jkElem R hk (2 * (k + j.1) + 1) (by omega) 1,
        jkElem_mem_jenningsSubgroup hk (by omega) (by omega) 1, rfl⟩⟩
  let Φ : (Fin d → R) →ₗ[R] Q :=
    { toFun := fun v ↦ ∑ j : Fin d, v j • W.mkQ (g j)
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  let bar_ψ := gammaCommutatorQuotientAddEquivPi hk hsub
  have hΦ_single (j : Fin d) (r : R) :
      bar_ψ (Φ (Pi.single j r)) =
        Additive.ofMul ⟨jenningsAbelianizationMk R k
          (jkElem R hk (2 * (k + j.1) + 1) (by omega) r),
          ⟨jkElem R hk (2 * (k + j.1) + 1) (by omega) r,
            jkElem_mem_jenningsSubgroup hk (by omega) (by omega) r, rfl⟩⟩ := by
    have hsum : Φ (Pi.single j r) = W.mkQ (r • g j) := by
      change (∑ i : Fin d, (Pi.single j r : Fin d → R) i • W.mkQ (g i)) = W.mkQ (r • g j)
      rw [Finset.sum_eq_single j
        (fun i _ hij ↦ by rw [Pi.single_eq_of_ne hij, zero_smul])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same, map_smul]
    rw [hsum, smul_jkToGamma_jkElem hk (by omega) r]
    rfl
  have hΦ_surj : Function.Surjective Φ := by
    let S : Subgroup (JenningsAbelianization R k) :=
      { carrier := {y | ∃ hy : y ∈ piSubgroupTwoMul R k,
          bar_ψ.symm (Additive.ofMul ⟨y, hy⟩) ∈ LinearMap.range Φ}
        one_mem' := ⟨one_mem _, 0, by change Φ 0 = bar_ψ.symm 0; rw [map_zero, map_zero]⟩
        mul_mem' := by
          rintro a b ⟨ha, haΦ⟩ ⟨hb, hbΦ⟩
          refine ⟨mul_mem ha hb, ?_⟩
          have hmul : (Additive.ofMul (⟨a * b, mul_mem ha hb⟩ : ↥(piSubgroupTwoMul R k))) =
              Additive.ofMul ⟨a, ha⟩ + Additive.ofMul ⟨b, hb⟩ := rfl
          rw [hmul, map_add]
          exact add_mem haΦ hbΦ
        inv_mem' := by
          rintro a ⟨ha, haΦ⟩
          refine ⟨inv_mem ha, ?_⟩
          have hinv : (Additive.ofMul (⟨a⁻¹, inv_mem ha⟩ : ↥(piSubgroupTwoMul R k))) =
              -Additive.ofMul ⟨a, ha⟩ := rfl
          rw [hinv, map_neg]
          exact neg_mem haΦ }
    have hpi_le : piSubgroupTwoMul R k ≤ S := by
      rw [piSubgroupTwoMul_eq_closure_odd hk, Subgroup.closure_le]
      rintro _ ⟨i, hki, hicb, r, rfl⟩
      let j : Fin d := ⟨i - k, by omega⟩
      have hdeg : 2 * (k + j.1) + 1 = 2 * i + 1 := by dsimp only [j]; omega
      have hmem_pi : jenningsAbelianizationMk R k (jkElem R hk (2 * i + 1) (by omega) r) ∈
          piSubgroupTwoMul R k :=
        ⟨jkElem R hk (2 * i + 1) (by omega) r,
          jkElem_mem_jenningsSubgroup hk (by omega) (by omega) r, rfl⟩
      refine ⟨hmem_pi, Pi.single j r, ?_⟩
      apply bar_ψ.injective
      rw [bar_ψ.apply_symm_apply, hΦ_single j r]
      apply Additive.toMul.injective
      ext1
      exact congrArg (jenningsAbelianizationMk R k)
        (jkElem_congr_deg' hk (by omega) (by omega) hdeg r)
    intro q
    obtain ⟨hq_pi, hq_mem⟩ := hpi_le (bar_ψ q).toMul.2
    have hq_eq : bar_ψ.symm (Additive.ofMul ⟨(bar_ψ q).toMul.1, hq_pi⟩) = q := by
      rw [Subtype.coe_eta, ofMul_toMul, bar_ψ.symm_apply_apply]
    rwa [hq_eq] at hq_mem
  have hfour_zero : ∀ q : Q, (4 : R) • q = 0 := fun q ↦ by
    rw [show (4 : R) = ((4 : ℕ) : R) by norm_num, Nat.cast_smul_eq_nsmul]
    apply bar_ψ.injective
    rw [map_nsmul, map_zero]
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    ext1
    exact pow_four_eq_one_of_mem_piSubgroupTwoMul hk (bar_ψ q).toMul.2
  set K : Submodule R (Fin d → R) := LinearMap.ker Φ
  have hfour_ker : ∀ v : Fin d → R, (4 : R) • v ∈ K := fun v ↦ by
    rw [LinearMap.mem_ker, map_smul, hfour_zero]
  have hrank : Module.finrank R K = Module.finrank R (Fin d → R) :=
    le_antisymm
      (K.subtype.finrank_le_finrank_of_injective K.subtype_injective)
      (((LinearMap.lsmul R (Fin d → R) (4 : R)).codRestrict K
        hfour_ker).finrank_le_finrank_of_injective
        ((LinearMap.lsmul_injective (by norm_num : (4 : R) ≠ 0)).codRestrict _))
  set b := Pi.basisFun R (Fin d)
  set p : Fin d → R := Submodule.smithNormalFormCoeffs b hrank
  set b' := Submodule.smithNormalFormTopBasis b hrank
  set ab := Submodule.smithNormalFormBotBasis b hrank
  have ab_eq : ∀ j, (ab j : Fin d → R) = p j • b' j := Submodule.smithNormalFormBotBasis_def b hrank
  refine ⟨p, fun i ↦ ?_, ⟨(Φ.quotKerEquivOfSurjective hΦ_surj).symm.trans
    (K.quotientEquivPiSpan b hrank)⟩⟩
  obtain ⟨c, hc⟩ := ab.mem_submodule_iff'.mp (hfour_ker (b' i))
  have hrepr := congrArg (fun v ↦ b'.repr v i) hc
  simp_rw [ab_eq, ← mul_smul, b'.repr_sum_self] at hrepr
  rw [map_smul, b'.repr_self, Finsupp.smul_single_one, Finsupp.single_eq_same] at hrepr
  exact ⟨c i, by linear_combination hrepr⟩

/-- Classification bound for `T(H_1(\mathcal{J}_k(R)))` over a discrete torsion-free PID `R`:
if `commutator (GammaGroup R k hk)` is invariant under `R`-scalar multiplication on
`Additive ↥(gammaTwoMulSubgroup R k hk)`, then there exist `n ≤ (commutatorBound k - 2 * k) / 2`
and divisors `p : Fin n → R` of `4` such that
`T(H_1(\mathcal{J}_k(R))) ≃* Multiplicative ((i : Fin n) → R ⧸ Ideal.span {p i})`. -/
theorem exists_torsion_jenningsAbelianization_equiv_pi_quotient {R : Type*} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] [CharZero R] [TopologicalSpace R] [IsTopologicalRing R]
    [DiscreteTopology R] {k : ℕ} (hk : 2 ≤ k)
    (hsub : ∀ (r : R) (x : Additive ↥(gammaTwoMulSubgroup R k hk)),
      x.toMul.1 ∈ commutator (GammaGroup R k hk) →
        (r • x).toMul.1 ∈ commutator (GammaGroup R k hk)) :
    ∃ (n : ℕ) (_ : n ≤ (commutatorBound k - 2 * k) / 2) (p : Fin n → R),
      (∀ i, p i ∣ (4 : R)) ∧
        Nonempty (↥(CommGroup.torsion (JenningsAbelianization R k)) ≃*
          Multiplicative ((i : Fin n) → R ⧸ Ideal.span {p i})) := by
  obtain ⟨p, hp, ⟨e_lin⟩⟩ := exists_gammaTwoMulQuotient_linearEquiv_pi_quotient hk hsub
  refine ⟨(commutatorBound k - 2 * k) / 2, le_rfl, p, hp, ⟨?_⟩⟩
  let e_pi : ↥(CommGroup.torsion (JenningsAbelianization R k)) ≃* ↥(piSubgroupTwoMul R k) :=
    MulEquiv.subgroupCongr (torsion_jenningsAbelianization_eq hk)
  let e_quot : ↥(piSubgroupTwoMul R k) ≃*
      Multiplicative ((i : Fin ((commutatorBound k - 2 * k) / 2)) → R ⧸ Ideal.span {p i}) :=
    AddEquiv.toMultiplicativeRight
      ((gammaCommutatorQuotientAddEquivPi hk hsub).symm.trans e_lin.toAddEquiv)
  exact e_pi.trans e_quot

/-- Over `R = ℤ`, the `R`-module scalar multiplication `instSMulGammaTwoMulSubgroup` on
`Additive ↥(gammaTwoMulSubgroup ℤ k hk)` coincides with standard integer scalar multiplication
(`zsmul`). -/
theorem instSMulGammaTwoMulSubgroup_int_eq_zsmul {k : ℕ} (hk : 2 ≤ k) (r : ℤ)
    (x : Additive ↥(gammaTwoMulSubgroup ℤ k hk)) :
    @HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ (instSMulGammaTwoMulSubgroup hk)) r x = r • x := by
  apply Additive.toMul.injective
  ext1
  rw [toMul_zsmul, Subgroup.coe_zpow, GammaGroup.ext_coords hk]
  refine ⟨fun i hik hi ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [@exactCoeff_smul_gammaTwoMulSubgroup ℤ _ k hk r x i hik hi]
    let φ : ↥(gammaTwoMulSubgroup ℤ k hk) →* Multiplicative ℤ :=
      { toFun := fun y ↦ Multiplicative.ofAdd (GammaGroup.exactCoeff hk i hi y.1)
        map_one' := by rw [Subgroup.coe_one, GammaGroup.exactCoeff_one hk (hk.trans hik) hi,
          ofAdd_zero]
        map_mul' := fun a b ↦ by
          rw [Subgroup.coe_mul, exactCoeff_mul_of_mem_gammaTwoMulSubgroup hk a.2 b.2 hik hi,
            ofAdd_add] }
    have hz := congrArg Multiplicative.toAdd (map_zpow φ x.toMul r)
    rw [toAdd_zpow] at hz
    dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_zpow, toAdd_ofAdd] at hz
    rw [smul_eq_mul] at hz
    exact hz.symm
  · rw [@modTwoCoeff_smul_gammaTwoMulSubgroup ℤ _ k hk r x i hid hic hodd]
    let ψ : ↥(gammaTwoMulSubgroup ℤ k hk) →* Multiplicative (ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
      { toFun := fun y ↦ Multiplicative.ofAdd (GammaGroup.modTwoCoeff hk i hid hic hodd y.1)
        map_one' := by rw [Subgroup.coe_one, GammaGroup.modTwoCoeff_one hk i hid hic hodd,
          ofAdd_zero]
        map_mul' := fun a b ↦ by
          rw [Subgroup.coe_mul,
            modTwoCoeff_mul_of_mem_gammaTwoMulSubgroup hk a.2 b.2 hid hic hodd, ofAdd_add] }
    have hz := congrArg Multiplicative.toAdd (map_zpow ψ x.toMul r)
    rw [toAdd_zpow] at hz
    dsimp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_zpow, toAdd_ofAdd] at hz
    rw [zsmul_eq_mul] at hz
    exact hz.symm

/-- Unconditional specialization of `exists_torsion_jenningsAbelianization_equiv_pi_quotient` to
`R = ℤ`: for every `2 ≤ k`, `T(H_1(\mathcal{J}_k(ℤ)))` is isomorphic to a product of at most
`(commutatorBound k - 2 * k) / 2` cyclic quotients `ℤ ⧸ Ideal.span {p i}` with `p i ∣ 4`. -/
theorem exists_torsion_jenningsAbelianization_int_equiv_pi_quotient {k : ℕ} (hk : 2 ≤ k) :
    ∃ (n : ℕ) (_ : n ≤ (commutatorBound k - 2 * k) / 2) (p : Fin n → ℤ),
      (∀ i, p i ∣ (4 : ℤ)) ∧
        Nonempty (↥(CommGroup.torsion (JenningsAbelianization ℤ k)) ≃*
          Multiplicative ((i : Fin n) → ℤ ⧸ Ideal.span {p i})) := by
  refine exists_torsion_jenningsAbelianization_equiv_pi_quotient (R := ℤ) hk fun r x hx ↦ ?_
  rw [instSMulGammaTwoMulSubgroup_int_eq_zsmul hk r x, toMul_zsmul, Subgroup.coe_zpow]
  exact (commutator (GammaGroup ℤ k hk)).zpow_mem hx r

/-! ### Section 3.4: The factored projection `\varphi : H_1(\mathcal{J}_k(R)) →*
\mathcal{J}_k^{2k}(R)` -/

/-- Over any `T_1` commutative topological ring `R` and `2 ≤ k`, the canonical projection
`jenningsQuotMk R k (2 * k)` factors through `JenningsAbelianization R k` to give a surjective
homomorphism `\varphi : H_1(\mathcal{J}_k(R)) →* \mathcal{J}_k^{2k}(R)`. -/
noncomputable def abelianizationToJenningsQuotTwoMul (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T1Space R] (k : ℕ) (hk : 2 ≤ k) :
    JenningsAbelianization R k →* JenningsQuot R k (2 * k) :=
  QuotientGroup.lift (jkDerivedClosure R k) (jenningsQuotMk R k (2 * k)) fun _ hx ↦
    (QuotientGroup.ker_mk' (jkNormalSubgroup R k (2 * k))).symm ▸
      topologicalClosure_commutator_jk_le hk hx

/-- Explicit definition of `abelianizationToJenningsQuotTwoMul`. -/
theorem abelianizationToJenningsQuotTwoMul_def (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T1Space R] (k : ℕ) (hk : 2 ≤ k) :
    abelianizationToJenningsQuotTwoMul R k hk =
      QuotientGroup.lift (jkDerivedClosure R k) (jenningsQuotMk R k (2 * k)) fun _ hx ↦
        (QuotientGroup.ker_mk' (jkNormalSubgroup R k (2 * k))).symm ▸
          topologicalClosure_commutator_jk_le hk hx :=
  rfl

/-- Evaluating `abelianizationToJenningsQuotTwoMul` on `jenningsAbelianizationMk R k f`. -/
@[simp, grind =]
theorem abelianizationToJenningsQuotTwoMul_mk {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T1Space R] {k : ℕ} (hk : 2 ≤ k) (f : Jk R k) :
    abelianizationToJenningsQuotTwoMul R k hk (jenningsAbelianizationMk R k f) =
      jenningsQuotMk R k (2 * k) f :=
  rfl

/-- Commutative diagram identity `\varphi ∘ \pi = p_{2k}`. -/
@[simp]
theorem abelianizationToJenningsQuotTwoMul_comp_mk (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T1Space R] (k : ℕ) (hk : 2 ≤ k) :
    (abelianizationToJenningsQuotTwoMul R k hk).comp (jenningsAbelianizationMk R k) =
      jenningsQuotMk R k (2 * k) := by
  ext f
  rfl

/-- Uniqueness of `\varphi`: any group homomorphism `\psi : H_1(\mathcal{J}_k(R)) →*
\mathcal{J}_k^{2k}(R)` satisfying `\psi ∘ \pi = p_{2k}` equals
`abelianizationToJenningsQuotTwoMul R k hk`. -/
theorem abelianizationToJenningsQuotTwoMul_unique {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T1Space R] {k : ℕ} (hk : 2 ≤ k)
    {ψ : JenningsAbelianization R k →* JenningsQuot R k (2 * k)}
    (hψ : ψ.comp (jenningsAbelianizationMk R k) = jenningsQuotMk R k (2 * k)) :
    ψ = abelianizationToJenningsQuotTwoMul R k hk := by
  apply DFunLike.ext
  intro x
  obtain ⟨f, rfl⟩ := jenningsAbelianizationMk_surjective R k x
  exact DFunLike.congr_fun hψ f

/-- `abelianizationToJenningsQuotTwoMul R k hk` is surjective. -/
theorem abelianizationToJenningsQuotTwoMul_surjective (R : Type*) [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] (k : ℕ) (hk : 2 ≤ k) :
    Function.Surjective (abelianizationToJenningsQuotTwoMul R k hk) := by
  intro q
  obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective (jkNormalSubgroup R k (2 * k)) q
  exact ⟨jenningsAbelianizationMk R k f, rfl⟩

/-- The kernel of `\varphi = abelianizationToJenningsQuotTwoMul R k hk` is `piSubgroupTwoMul R k`
(`\pi(\mathcal{J}_{2k}(R))`). -/
@[simp]
theorem ker_abelianizationToJenningsQuotTwoMul (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T1Space R] (k : ℕ) (hk : 2 ≤ k) :
    (abelianizationToJenningsQuotTwoMul R k hk).ker = piSubgroupTwoMul R k := by
  ext x
  obtain ⟨f, rfl⟩ := jenningsAbelianizationMk_surjective R k x
  rw [MonoidHom.mem_ker, abelianizationToJenningsQuotTwoMul_mk]
  constructor
  · intro hf
    have hmem : f ∈ jkNormalSubgroup R k (2 * k) := by
      rwa [← QuotientGroup.ker_mk' (jkNormalSubgroup R k (2 * k)), MonoidHom.mem_ker]
    exact ⟨f, hmem, rfl⟩
  · rintro ⟨g, hg, hgf⟩
    have hinv : g⁻¹ * f ∈ jkDerivedClosure R k := jenningsAbelianizationMk_eq_iff.mp hgf
    have hg_ker : g⁻¹ * f ∈ jkNormalSubgroup R k (2 * k) :=
      topologicalClosure_commutator_jk_le hk hinv
    have hf_mem : f ∈ jkNormalSubgroup R k (2 * k) := by
      simpa only [mul_inv_cancel_left] using (jkNormalSubgroup R k (2 * k)).mul_mem hg hg_ker
    exact (QuotientGroup.eq_one_iff f).mpr hf_mem

/-- When `2` is a unit in a `T_1` commutative topological ring `R` and `2 ≤ k`, the image subgroup
`piSubgroupTwoMul R k` (`\pi(\mathcal{J}_{2k}(R))`) is trivial (`⊥`). -/
theorem piSubgroupTwoMul_eq_bot_of_isUnit_two {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T1Space R] (h2 : IsUnit (2 : R)) {k : ℕ} (hk : 2 ≤ k) :
    piSubgroupTwoMul R k = ⊥ := by
  rw [piSubgroupTwoMul_def, ← jkDerivedClosure_eq_two_mul_of_isUnit_two h2 hk,
    ← ker_jenningsAbelianizationMk, Subgroup.map_eq_bot_iff]

/-- When `2` is a unit in a `T_1` commutative topological ring `R` (for instance any `T_1`
topological domain with `2 ∈ Rˣ`) and `2 ≤ k`, `abelianizationToJenningsQuotTwoMul R k hk` induces
an isomorphism `H_1(\mathcal{J}_k(R)) ≃* \mathcal{J}_k^{2k}(R)`. -/
noncomputable def jenningsAbelianizationEquivOfIsUnitTwo {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] (h2 : IsUnit (2 : R)) {k : ℕ}
    (hk : 2 ≤ k) :
    JenningsAbelianization R k ≃* JenningsQuot R k (2 * k) :=
  MulEquiv.ofBijective (abelianizationToJenningsQuotTwoMul R k hk)
    ⟨(MonoidHom.ker_eq_bot_iff _).mp
        ((ker_abelianizationToJenningsQuotTwoMul R k hk).trans
          (piSubgroupTwoMul_eq_bot_of_isUnit_two h2 hk)),
      abelianizationToJenningsQuotTwoMul_surjective R k hk⟩

/-- `jenningsAbelianizationEquivOfIsUnitTwo` agrees pointwise with
`abelianizationToJenningsQuotTwoMul`. -/
@[simp]
theorem jenningsAbelianizationEquivOfIsUnitTwo_apply {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T1Space R] (h2 : IsUnit (2 : R)) {k : ℕ} (hk : 2 ≤ k)
    (x : JenningsAbelianization R k) :
    jenningsAbelianizationEquivOfIsUnitTwo h2 hk x =
      abelianizationToJenningsQuotTwoMul R k hk x :=
  rfl

/-- Over a torsion-free `T_1` topological domain `R` and `2 ≤ k`, the kernel of
`\varphi = abelianizationToJenningsQuotTwoMul R k hk` equals the torsion subgroup
`CommGroup.torsion (JenningsAbelianization R k)`. -/
theorem ker_abelianizationToJenningsQuotTwoMul_eq_torsion {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] {k : ℕ} (hk : 2 ≤ k) :
    (abelianizationToJenningsQuotTwoMul R k hk).ker =
      CommGroup.torsion (JenningsAbelianization R k) := by
  rw [ker_abelianizationToJenningsQuotTwoMul, torsion_jenningsAbelianization_eq hk]

/-- Multiplicative exactness of
`1 → T(H_1(\mathcal{J}_k(R))) → H_1(\mathcal{J}_k(R)) → \mathcal{J}_k^{2k}(R) → 1`
at `H_1(\mathcal{J}_k(R))` over any torsion-free `T_1` topological domain `R`. -/
theorem mulExact_torsion_subtype_abelianizationToJenningsQuotTwoMul {R : Type*} [CommRing R]
    [IsDomain R] [CharZero R] [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] {k : ℕ}
    (hk : 2 ≤ k) :
    Function.MulExact (CommGroup.torsion (JenningsAbelianization R k)).subtype
      (abelianizationToJenningsQuotTwoMul R k hk) := by
  intro y
  rw [← MonoidHom.mem_ker, ker_abelianizationToJenningsQuotTwoMul_eq_torsion hk,
    Subgroup.coe_subtype, Subtype.range_coe]
  rfl

/-- Additive exactness of
`0 → T(H_1(\mathcal{J}_k(R))) → H_1(\mathcal{J}_k(R)) → \mathcal{J}_k^{2k}(R) → 0`
at `H_1(\mathcal{J}_k(R))` over any torsion-free `T_1` topological domain `R`. -/
theorem exact_torsion_subtype_abelianizationToJenningsQuotTwoMul {R : Type*} [CommRing R]
    [IsDomain R] [CharZero R] [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] {k : ℕ}
    (hk : 2 ≤ k) :
    Function.Exact (MonoidHom.toAdditive (CommGroup.torsion (JenningsAbelianization R k)).subtype)
      (MonoidHom.toAdditive (abelianizationToJenningsQuotTwoMul R k hk)) := by
  intro y
  change Additive.ofMul (abelianizationToJenningsQuotTwoMul R k hk y.toMul) = 0 ↔ _
  rw [ofMul_eq_zero, mulExact_torsion_subtype_abelianizationToJenningsQuotTwoMul hk]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨Additive.ofMul t, Additive.toMul.injective ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t.toMul, rfl⟩

/-- Full short-exact-sequence package for the group extension
`1 → T(H_1(\mathcal{J}_k(R))) → H_1(\mathcal{J}_k(R)) → \mathcal{J}_k^{2k}(R) → 1`
over a torsion-free `T_1` topological domain `R`. -/
theorem shortExact_torsion_abelianizationToJenningsQuotTwoMul {R : Type*} [CommRing R]
    [IsDomain R] [CharZero R] [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] {k : ℕ}
    (hk : 2 ≤ k) :
    Function.Injective (CommGroup.torsion (JenningsAbelianization R k)).subtype ∧
      Function.MulExact (CommGroup.torsion (JenningsAbelianization R k)).subtype
        (abelianizationToJenningsQuotTwoMul R k hk) ∧
      Function.Surjective (abelianizationToJenningsQuotTwoMul R k hk) :=
  ⟨Subgroup.subtype_injective _,
    mulExact_torsion_subtype_abelianizationToJenningsQuotTwoMul hk,
    abelianizationToJenningsQuotTwoMul_surjective R k hk⟩

/-! ### Finite generation and direct-product splitting of `H_1(\mathcal{J}_k(ℤ))` -/

/-- Integer-power identity in `JenningsAbelianization ℤ k` for degrees `l ≥ 2 * k + 1`:
`\pi(X + X^l)^m = \pi(X + m X^l)`. -/
private theorem jenningsAbelianizationMk_jkElem_int_zpow {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l)
    (hl : 2 * k + 1 ≤ l) (m : ℤ) :
    (jenningsAbelianizationMk ℤ k (jkElem ℤ hk l hkl 1)) ^ m =
      jenningsAbelianizationMk ℤ k (jkElem ℤ hk l hkl m) := by
  rw [← map_zpow]
  apply jenningsAbelianizationMk_eq_of_X_pow_dvd hk
  have hl2 : 2 ≤ l := hk.trans hkl
  have hcb_le : commutatorBound k ≤ 2 * l - 1 := by
    have := commutatorBound_le_four_mul hk; omega
  have hp := (pow_dvd_pow X hcb_le).trans
    (X_pow_dvd_zpow_val_sub hl2 (le_level_jenningsElem l hl2 (1 : ℤ)) m)
  change X ^ commutatorBound k ∣
    (jenningsElem ℤ l hl2 1 ^ m).val - (jenningsElem ℤ l hl2 m).val
  refine hp.trans ⟨1, ?_⟩
  rw [jenningsElem_val, jenningsElem_val, map_one, one_mul, mul_one,
    smul_add, sub_smul, one_smul, show (C m : ℤ⟦X⟧) * X ^ l = m • X ^ l from
      (Algebra.smul_def m (X ^ l)).symm]
  abel

/-- The finite union `\{\pi(X + X^i) \mid k ≤ i < 2k\} ∪ \{\pi(X + X^{2i+1}) \mid k ≤ i < c_k / 2\}`
generates `JenningsAbelianization ℤ k` (`H_1(\mathcal{J}_k(ℤ))`). -/
theorem jenningsAbelianization_int_eq_closure {k : ℕ} (hk : 2 ≤ k) :
    Subgroup.closure
      ({x : JenningsAbelianization ℤ k |
          ∃ (i : ℕ) (hki : k ≤ i), i < 2 * k ∧
            x = jenningsAbelianizationMk ℤ k (jkElem ℤ hk i hki 1)} ∪
        {x : JenningsAbelianization ℤ k |
          ∃ (i : ℕ) (_ : k ≤ i), i < commutatorBound k / 2 ∧
            x = jenningsAbelianizationMk ℤ k (jkElem ℤ hk (2 * i + 1) (by omega) 1)}) = ⊤ := by
  set Gen :=
    {x : JenningsAbelianization ℤ k |
        ∃ (i : ℕ) (hki : k ≤ i), i < 2 * k ∧
          x = jenningsAbelianizationMk ℤ k (jkElem ℤ hk i hki 1)} ∪
      {x : JenningsAbelianization ℤ k |
        ∃ (i : ℕ) (_ : k ≤ i), i < commutatorBound k / 2 ∧
          x = jenningsAbelianizationMk ℤ k (jkElem ℤ hk (2 * i + 1) (by omega) 1)}
  set S := Subgroup.closure Gen
  have hpi_le : piSubgroupTwoMul ℤ k ≤ S := by
    rw [piSubgroupTwoMul_eq_closure_odd hk, Subgroup.closure_le]
    rintro _ ⟨i, hki, hicb, m, rfl⟩
    rw [← jenningsAbelianizationMk_jkElem_int_zpow hk (by omega) (by omega) m]
    exact S.zpow_mem (Subgroup.subset_closure (Or.inr ⟨i, hki, hicb, rfl⟩)) m
  rw [eq_top_iff]
  intro x _
  set q := abelianizationToJenningsQuotTwoMul ℤ k hk x
  set y₀ : JenningsAbelianization ℤ k :=
    ∏ i ∈ (Finset.Ico k (2 * k - 1)).attach,
      (jenningsAbelianizationMk ℤ k
        (jkElem ℤ hk i.1 (Finset.mem_Ico.mp i.2).1 1)) ^
        (JenningsQuot.coeff i.1 (by have := (Finset.mem_Ico.mp i.2).2; omega) q hk (by omega))
  have hy₀_mem : y₀ ∈ S := by
    refine Subgroup.prod_mem S fun i _ ↦ S.zpow_mem (Subgroup.subset_closure (Or.inl ?_)) _
    exact ⟨i.1, (Finset.mem_Ico.mp i.2).1, by have := (Finset.mem_Ico.mp i.2).2; omega, rfl⟩
  set q₀ := abelianizationToJenningsQuotTwoMul ℤ k hk y₀
  have hq₀_below (j : ℕ) (hkj : k ≤ j) (hj : j < 2 * k - 1) :
      JenningsQuot.coeff j (by omega) q₀ hk (by omega) =
        JenningsQuot.coeff j (by omega) q hk (by omega) := by
    let cj : JenningsQuot ℤ k (2 * k) →* Multiplicative ℤ :=
      { toFun := fun u ↦ Multiplicative.ofAdd (JenningsQuot.coeff j (by omega) u hk (by omega))
        map_one' := by
          rw [JenningsQuot.coeff_one hk (by omega) (hk.trans hkj) (by omega), ofAdd_zero]
        map_mul' := fun u v ↦ by
          rw [JenningsQuot.coeff_mul_lt_two_mul_sub_one hk u v hkj hj, ofAdd_add] }
    have hmap_prod : JenningsQuot.coeff j (by omega) q₀ hk (by omega) =
        ∑ i ∈ (Finset.Ico k (2 * k - 1)).attach,
          JenningsQuot.coeff i.1 (by have := (Finset.mem_Ico.mp i.2).2; omega) q hk (by omega) *
            JenningsQuot.coeff j (by omega)
              (jenningsQuotMk ℤ k (2 * k) (jkElem ℤ hk i.1 (Finset.mem_Ico.mp i.2).1 1))
              hk (by omega) := by
      change (cj (abelianizationToJenningsQuotTwoMul ℤ k hk y₀)).toAdd = _
      simp only [y₀, map_prod, map_zpow, abelianizationToJenningsQuotTwoMul_mk, toAdd_prod,
        toAdd_zpow, zsmul_eq_mul]
      rfl
    rw [hmap_prod, Finset.sum_eq_single ⟨j, Finset.mem_Ico.mpr ⟨hkj, hj⟩⟩]
    · rw [JenningsQuot.coeff_mk, jkElem_coe, coeff_jenningsElem_self j (hk.trans hkj) 1, mul_one]
    · rintro ⟨i, hi⟩ _ hij
      have hine : j ≠ i := fun h ↦ hij (Subtype.ext h.symm)
      rw [JenningsQuot.coeff_mk, jkElem_coe, coeff_jenningsElem, ite_eq_right (by omega),
        ite_eq_right hine, add_zero, mul_zero]
    · intro hj_not
      exact absurd (Finset.mem_attach _ _) hj_not
  set δ : ℤ := JenningsQuot.coeff (2 * k - 1) (by omega) q hk (by omega) -
    JenningsQuot.coeff (2 * k - 1) (by omega) q₀ hk (by omega)
  set e_top := jkElem ℤ hk (2 * k - 1) (by omega) 1
  set y : JenningsAbelianization ℤ k := y₀ * (jenningsAbelianizationMk ℤ k e_top) ^ δ
  have hy_mem : y ∈ S :=
    S.mul_mem hy₀_mem
      (S.zpow_mem (Subgroup.subset_closure (Or.inl ⟨2 * k - 1, by omega, by omega, rfl⟩)) δ)
  have he_top_zpow : jenningsQuotMk ℤ k (2 * k) (e_top ^ δ) =
      jenningsQuotMk ℤ k (2 * k) (jkElem ℤ hk (2 * k - 1) (by omega) δ) := by
    rw [jenningsQuotMk_eq_iff_X_pow_dvd hk (by omega)]
    have hp := (pow_dvd_pow X (by omega : 2 * k ≤ 2 * (2 * k - 1) - 1)).trans
      (X_pow_dvd_zpow_val_sub (by omega) (le_level_jenningsElem (2 * k - 1) (by omega) (1 : ℤ)) δ)
    change X ^ (2 * k) ∣
      (jenningsElem ℤ (2 * k - 1) (by omega) 1 ^ δ).val -
        (jenningsElem ℤ (2 * k - 1) (by omega) δ).val
    refine hp.trans ⟨1, ?_⟩
    rw [jenningsElem_val, jenningsElem_val, map_one, one_mul, mul_one,
      smul_add, sub_smul δ (1 : ℤ) X, one_smul,
      show (C δ : ℤ⟦X⟧) * X ^ (2 * k - 1) = δ • X ^ (2 * k - 1) from
        (Algebra.smul_def δ (X ^ (2 * k - 1))).symm]
    abel
  have hφ_y : abelianizationToJenningsQuotTwoMul ℤ k hk y = q := by
    rw [map_mul, ← map_zpow, abelianizationToJenningsQuotTwoMul_mk, he_top_zpow]
    apply JenningsQuot.ext_coeff hk (by omega)
    intro j hkj hj2k
    rcases eq_or_ne j (2 * k - 1) with rfl | hj_ne
    · rw [JenningsQuot.coeff_mul_two_mul_sub_one hk, JenningsQuot.coeff_mk, jkElem_coe,
        coeff_jenningsElem_self (2 * k - 1) (by omega) δ, JenningsQuot.coeff_mk, jkElem_coe,
        coeff_jenningsElem, ite_eq_right (by omega), ite_eq_right (by omega), add_zero,
        mul_zero, add_zero]
      ring
    · rw [JenningsQuot.coeff_mul_lt_two_mul_sub_one hk _ _ hkj (by omega), hq₀_below j hkj
        (by omega), JenningsQuot.coeff_mk, jkElem_coe, coeff_jenningsElem,
        ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
  have hker_mem : y⁻¹ * x ∈ piSubgroupTwoMul ℤ k := by
    rw [← ker_abelianizationToJenningsQuotTwoMul ℤ k hk, MonoidHom.mem_ker, map_mul, map_inv,
      hφ_y, inv_mul_cancel]
  simpa only [mul_inv_cancel_left] using S.mul_mem hy_mem (hpi_le hker_mem)

/-- For every `2 ≤ k`, `JenningsAbelianization ℤ k` (`H_1(\mathcal{J}_k(ℤ))`) is a finitely
generated group (`Group.FG`). -/
theorem fg_jenningsAbelianization_int {k : ℕ} (hk : 2 ≤ k) :
    Group.FG (JenningsAbelianization ℤ k) := by
  classical
  let G₁ : Finset (JenningsAbelianization ℤ k) :=
    (Finset.Ico k (2 * k)).attach.image fun i ↦
      jenningsAbelianizationMk ℤ k (jkElem ℤ hk i.1 (Finset.mem_Ico.mp i.2).1 1)
  let G₂ : Finset (JenningsAbelianization ℤ k) :=
    (Finset.Ico k (commutatorBound k / 2)).attach.image fun i ↦
      jenningsAbelianizationMk ℤ k
        (jkElem ℤ hk (2 * i.1 + 1) (by have := (Finset.mem_Ico.mp i.2).1; omega) 1)
  refine Group.fg_iff'.mpr ⟨(G₁ ∪ G₂).card, G₁ ∪ G₂, rfl, ?_⟩
  rw [eq_top_iff, ← jenningsAbelianization_int_eq_closure hk]
  refine Subgroup.closure_mono ?_
  rintro x (⟨i, hki, hi2k, rfl⟩ | ⟨i, hki, hicb, rfl⟩)
  · exact Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨i, Finset.mem_Ico.mpr ⟨hki, hi2k⟩⟩, Finset.mem_attach _ _, rfl⟩))
  · exact Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨⟨i, Finset.mem_Ico.mpr ⟨hki, hicb⟩⟩, Finset.mem_attach _ _, rfl⟩))

/-- Group-homomorphism section `s : \mathcal{J}_k^{2k}(ℤ) →* H_1(\mathcal{J}_k(ℤ))` splitting
`abelianizationToJenningsQuotTwoMul ℤ k hk` along the free abelian basis of
`jenningsQuotTwoMulIntEquiv k hk`. -/
noncomputable def jenningsAbelianizationIntSection {k : ℕ} (hk : 2 ≤ k) :
    JenningsQuot ℤ k (2 * k) →* JenningsAbelianization ℤ k := by
  classical
  let b (j : Fin k) : JenningsAbelianization ℤ k :=
    (abelianizationToJenningsQuotTwoMul_surjective ℤ k hk
      ((jenningsQuotTwoMulIntEquiv k hk).symm (Multiplicative.ofAdd (Pi.single j (1 : ℤ))))).choose
  let σ : Multiplicative (Fin k → ℤ) →* JenningsAbelianization ℤ k :=
    { toFun := fun u ↦ ∏ j : Fin k, (b j) ^ (u.toAdd j)
      map_one' := by simp
      map_mul' := fun u v ↦ by
        simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }
  exact σ.comp (jenningsQuotTwoMulIntEquiv k hk).toMonoidHom

/-- `jenningsAbelianizationIntSection hk` is a right inverse to
`abelianizationToJenningsQuotTwoMul ℤ k hk`. -/
@[simp]
theorem abelianizationToJenningsQuotTwoMul_section {k : ℕ} (hk : 2 ≤ k)
    (q : JenningsQuot ℤ k (2 * k)) :
    abelianizationToJenningsQuotTwoMul ℤ k hk (jenningsAbelianizationIntSection hk q) = q := by
  classical
  apply (jenningsQuotTwoMulIntEquiv k hk).injective
  apply Multiplicative.toAdd.injective
  funext i
  let b (j : Fin k) : JenningsAbelianization ℤ k :=
    (abelianizationToJenningsQuotTwoMul_surjective ℤ k hk
      ((jenningsQuotTwoMulIntEquiv k hk).symm (Multiplicative.ofAdd (Pi.single j (1 : ℤ))))).choose
  have hb (j : Fin k) :
      jenningsQuotTwoMulIntEquiv k hk (abelianizationToJenningsQuotTwoMul ℤ k hk (b j)) =
        Multiplicative.ofAdd (Pi.single j (1 : ℤ)) := by
    rw [(abelianizationToJenningsQuotTwoMul_surjective ℤ k hk _).choose_spec,
      MulEquiv.apply_symm_apply]
  change (jenningsQuotTwoMulIntEquiv k hk
    (abelianizationToJenningsQuotTwoMul ℤ k hk
      (∏ j : Fin k, (b j) ^ ((jenningsQuotTwoMulIntEquiv k hk q).toAdd j)))).toAdd i =
    (jenningsQuotTwoMulIntEquiv k hk q).toAdd i
  simp only [map_prod, map_zpow, hb]
  change (∏ j : Fin k, (Multiplicative.ofAdd (Pi.single j (1 : ℤ))) ^
      ((jenningsQuotTwoMulIntEquiv k hk q).toAdd j)).toAdd i = _
  rw [toAdd_prod, Finset.sum_apply]
  simp only [toAdd_zpow, toAdd_ofAdd, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji.symm, mul_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same, mul_one]

/-- Direct-product splitting isomorphism
`H_1(\mathcal{J}_k(ℤ)) ≃* \mathcal{J}_k^{2k}(ℤ) × T(H_1(\mathcal{J}_k(ℤ)))` for `2 ≤ k`. -/
noncomputable def jenningsAbelianizationIntSplitEquiv {k : ℕ} (hk : 2 ≤ k) :
    JenningsAbelianization ℤ k ≃*
      JenningsQuot ℤ k (2 * k) × ↥(CommGroup.torsion (JenningsAbelianization ℤ k)) where
  toFun g :=
    (abelianizationToJenningsQuotTwoMul ℤ k hk g,
      ⟨g * (jenningsAbelianizationIntSection hk (abelianizationToJenningsQuotTwoMul ℤ k hk g))⁻¹,
        by
          rw [← ker_abelianizationToJenningsQuotTwoMul_eq_torsion hk, MonoidHom.mem_ker,
            map_mul, map_inv, abelianizationToJenningsQuotTwoMul_section, mul_inv_cancel]⟩)
  invFun p := jenningsAbelianizationIntSection hk p.1 * p.2.1
  left_inv g := by
    dsimp only
    rw [mul_comm, inv_mul_cancel_right]
  right_inv := fun ⟨q, ⟨t, ht⟩⟩ ↦ by
    have hφt : abelianizationToJenningsQuotTwoMul ℤ k hk t = 1 := by
      rwa [← MonoidHom.mem_ker, ker_abelianizationToJenningsQuotTwoMul_eq_torsion hk]
    have hφ_prod :
        abelianizationToJenningsQuotTwoMul ℤ k hk (jenningsAbelianizationIntSection hk q * t) =
          q := by
      rw [map_mul, abelianizationToJenningsQuotTwoMul_section, hφt, mul_one]
    ext
    · exact hφ_prod
    · dsimp only
      rw [hφ_prod, mul_comm (jenningsAbelianizationIntSection hk q) t, mul_inv_cancel_right]
  map_mul' g₁ g₂ := by
    ext
    · exact map_mul _ g₁ g₂
    · dsimp only [Prod.snd_mul, Subgroup.coe_mul]
      rw [map_mul, map_mul, mul_inv]
      ac_rfl

/-- First projection of `jenningsAbelianizationIntSplitEquiv hk`. -/
@[simp]
theorem jenningsAbelianizationIntSplitEquiv_fst {k : ℕ} (hk : 2 ≤ k)
    (g : JenningsAbelianization ℤ k) :
    (jenningsAbelianizationIntSplitEquiv hk g).1 =
      abelianizationToJenningsQuotTwoMul ℤ k hk g :=
  rfl

/-- Inverse formula for `jenningsAbelianizationIntSplitEquiv hk`. -/
@[simp]
theorem jenningsAbelianizationIntSplitEquiv_symm_apply {k : ℕ} (hk : 2 ≤ k)
    (p : JenningsQuot ℤ k (2 * k) × ↥(CommGroup.torsion (JenningsAbelianization ℤ k))) :
    (jenningsAbelianizationIntSplitEquiv hk).symm p =
      jenningsAbelianizationIntSection hk p.1 * p.2.1 :=
  rfl

/-- Variant of `jenningsAbelianizationIntSplitEquiv` written with `piSubgroupTwoMul ℤ k`
(`\pi(\mathcal{J}_{2k}(ℤ))`) as the torsion factor. -/
noncomputable def jenningsAbelianizationIntSplitPiEquiv {k : ℕ} (hk : 2 ≤ k) :
    JenningsAbelianization ℤ k ≃*
      JenningsQuot ℤ k (2 * k) × ↥(piSubgroupTwoMul ℤ k) :=
  (jenningsAbelianizationIntSplitEquiv hk).trans
    (MulEquiv.prodCongr (MulEquiv.refl _)
      (MulEquiv.subgroupCongr (torsion_jenningsAbelianization_eq hk)))

end Papers.arxiv_2407_14019
