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

public import Mathlib.GroupTheory.Torsion
public import Papers.arxiv_2407_14019.CommutatorBound

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Identifying the Torsion Subgroup of `H_1(\mathcal{J}_k(R))`

This module formalizes Section 3.1 of `arXiv:2407.14019` under standard Lean axioms. Given a
commutative topological ring `R` and `2 ≤ k`, let `\pi = jenningsAbelianizationMk R k` be the
canonical projection `\mathcal{J}_k(R) →* H_1(\mathcal{J}_k(R))`, and let `piSubgroupTwoMul R k`
denote the image `\pi(\mathcal{J}_{2k}(R))`.

We establish the finite generating set of `\pi(\mathcal{J}_{2k}(R))`, reduce it to odd-degree
elementary generators `\pi(X + α X^{2i+1})` for `k ≤ i < c_k / 2`, determine the exact order bounds
(`≤ 2` or dividing `4`) of all generators according to `k mod 4`, deduce that `\pi(\mathcal{J}_{2k}
(R))` has exponent dividing `4` (hence lies in the torsion subgroup `CommGroup.torsion`), and prove
that over any `T_1` torsion-free topological domain (`[IsDomain R] [CharZero R] [T1Space R]`),
`T(H_1(\mathcal{J}_k(R))) = \pi(\mathcal{J}_{2k}(R))`.

## Main declarations

* `Papers.arxiv_2407_14019.piSubgroupTwoMul`: the subgroup `\pi(\mathcal{J}_{2k}(R))` of
  `JenningsAbelianization R k`.
* `Papers.arxiv_2407_14019.torsion_jenningsAbelianization_le_piSubgroupTwoMul`: over a `T_1`
  torsion-free topological domain, `T(H_1(\mathcal{J}_k(R))) ≤ \pi(\mathcal{J}_{2k}(R))`.
* `Papers.arxiv_2407_14019.piSubgroupTwoMul_eq_closure` and
  `Papers.arxiv_2407_14019.piSubgroupTwoMul_eq_closure_odd`: generation of `\pi(\mathcal{J}_{2k}
  (R))` by elementary classes in degrees `2k ≤ n < c_k` and by odd-degree classes `2i + 1`
  (`k ≤ i < c_k / 2`).
* `Papers.arxiv_2407_14019.jenningsAbelianizationMk_jkElem_sq`: squaring identity
  `\pi(X + α X^l)^2 = \pi(X + 2α X^l)` for `2k + 1 ≤ l`.
* `Papers.arxiv_2407_14019.jenningsAbelianizationMk_jkElem_two_mul_eq_one` and
  `Papers.arxiv_2407_14019.orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_one_le_two`:
  vanishing of even generators `\pi(X + α X^{2l}) = 1` and order `≤ 2` of odd generators
  `\pi(X + α X^{2l+1})` for `k + 2 ≤ l`.
* `Papers.arxiv_2407_14019.orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_three_le_two`,
  `Papers.arxiv_2407_14019.orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_three_dvd_four`,
  `Papers.arxiv_2407_14019.orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_one_dvd_four`, and
  `jenningsAbelianizationMk_jkElem_two_mul_add_one_sq_of_mod_four_eq_three`: order bounds for
  `\pi(X + α X^{2k+3})` and `\pi(X + α X^{2k+1})` by `k mod 4`.
* `Papers.arxiv_2407_14019.piSubgroupTwoMul_le_torsion` and
  `Papers.arxiv_2407_14019.torsion_jenningsAbelianization_eq`: containment
  `\pi(\mathcal{J}_{2k}(R)) ≤ T(H_1(\mathcal{J}_k(R)))` and equality
  `T(H_1(\mathcal{J}_k(R))) = \pi(\mathcal{J}_{2k}(R))`.

## Source correspondence

* Section 3.1, Proposition 3.1.2 (`torsion_jenningsAbelianization_eq`,
  `torsion_jenningsAbelianization_eq_map`), Proposition 3.1.3
  (`torsion_jenningsAbelianization_le_piSubgroupTwoMul`), Remark 3.1.4
  (`piSubgroupTwoMul_eq_closure`), Lemma 3.1.5 (`jenningsAbelianizationMk_jkElem_sq`),
  Proposition 3.1.6 (`jenningsAbelianizationMk_jkElem_two_mul_eq_one`,
  `jenningsAbelianizationMk_jkElem_two_mul_add_one_sq`,
  `orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_one_le_two`), Proposition 3.1.7
  (`piSubgroupTwoMul_eq_closure_odd`), Proposition 3.1.8
  (`jenningsAbelianizationMk_jkElem_two_mul_add_three_sq`,
  `orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_three_le_two`), Proposition 3.1.9
  (`jenningsAbelianizationMk_jkElem_two_mul_add_three_pow_four`,
  `orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_three_dvd_four`), Proposition 3.1.10
  (`jenningsAbelianizationMk_jkElem_two_mul_add_one_pow_four`,
  `orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_one_dvd_four`), Proposition 3.1.11
  (`jenningsAbelianizationMk_jkElem_two_mul_add_one_sq_of_mod_four_eq_three`,
  `orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_one_le_two_of_mod_four_eq_three`),
  Proposition 3.1.12 (`piSubgroupTwoMul_le_torsion`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_14019

open PowerSeries
open scoped commutatorElement

/-! ### The image subgroup `\pi(\mathcal{J}_{2k}(R))` and upper torsion containment -/

/-- Congruence helper for `jkElem` along equal degrees. -/
private theorem jkElem_congr_deg {R : Type*} [CommRing R] {k n₁ n₂ : ℕ} (hk : 2 ≤ k)
    (h₁ : k ≤ n₁) (h₂ : k ≤ n₂) (hn : n₁ = n₂) (α : R) :
    jkElem R hk n₁ h₁ α = jkElem R hk n₂ h₂ α := by
  subst hn
  rfl

/-- The subgroup `\pi(\mathcal{J}_{2k}(R))` inside the topological abelianization
`JenningsAbelianization R k`. -/
noncomputable def piSubgroupTwoMul (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) : Subgroup (JenningsAbelianization R k) :=
  (jkNormalSubgroup R k (2 * k)).map (jenningsAbelianizationMk R k)

/-- Explicit unfolding of `piSubgroupTwoMul` via `jkNormalSubgroup`. -/
theorem piSubgroupTwoMul_def (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (k : ℕ) :
    piSubgroupTwoMul R k = (jkNormalSubgroup R k (2 * k)).map (jenningsAbelianizationMk R k) :=
  rfl

/-- Unfolding of `piSubgroupTwoMul` as the image of `(jenningsSubgroup R (2 * k)).subgroupOf
(jenningsSubgroup R k)`. -/
theorem piSubgroupTwoMul_eq_map_subgroupOf (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) :
    piSubgroupTwoMul R k =
      ((jenningsSubgroup R (2 * k)).subgroupOf (jenningsSubgroup R k)).map
        (jenningsAbelianizationMk R k) :=
  rfl

/-- Two elements of `Jk R k` whose underlying power series agree modulo `X ^ (commutatorBound k)`
map to the same element in `JenningsAbelianization R k`. -/
theorem jenningsAbelianizationMk_eq_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) {f g : Jk R k}
    (hdvd : X ^ (commutatorBound k) ∣ f.1.val - g.1.val) :
    jenningsAbelianizationMk R k f = jenningsAbelianizationMk R k g := by
  have hk_cb : k ≤ commutatorBound k := by have := (commutatorBound_bounds k).1; omega
  have hq : jenningsQuotMk R k (commutatorBound k) f = jenningsQuotMk R k (commutatorBound k) g :=
    (jenningsQuotMk_eq_iff_X_pow_dvd hk hk_cb).mpr hdvd
  simpa only [jenningsQuotToAbelianization_mk] using
    congrArg (jenningsQuotToAbelianization R k hk) hq

/-- Over a `T_1` torsion-free topological domain (`[IsDomain R] [CharZero R] [T1Space R]`) with
`2 ≤ k`, every torsion element of `H_1(\mathcal{J}_k(R))` lies in `\pi(\mathcal{J}_{2k}(R))`. -/
theorem torsion_jenningsAbelianization_le_piSubgroupTwoMul {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] {k : ℕ} (hk : 2 ≤ k) :
    CommGroup.torsion (JenningsAbelianization R k) ≤ piSubgroupTwoMul R k := by
  intro q hq
  obtain ⟨f, rfl⟩ := jenningsAbelianizationMk_surjective R k q
  rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one] at hq
  obtain ⟨n, hn_pos, hn⟩ := hq
  rw [← map_pow, jenningsAbelianizationMk_eq_one_iff] at hn
  have hmem : f ^ n ∈ (jenningsSubgroup R (2 * k)).subgroupOf (jenningsSubgroup R k) :=
    topologicalClosure_commutator_jk_le hk hn
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow, mem_jenningsSubgroup_iff,
    level_pow f.1 hn_pos, ← mem_jenningsSubgroup_iff] at hmem
  exact ⟨f, hmem, rfl⟩

/-! ### Elementary generation of `\pi(\mathcal{J}_m(R))` and squaring of elementary classes -/

/-- For any `2 ≤ k` and `k ≤ m`, the image `\pi(\mathcal{J}_m(R))` in `JenningsAbelianization R k`
is generated by the classes `\pi(jkElem R hk n _ α)` with `m ≤ n < commutatorBound k` and
`α ∈ R`. -/
theorem map_jkNormalSubgroup_eq_closure {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k m : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) :
    (jkNormalSubgroup R k m).map (jenningsAbelianizationMk R k) =
      Subgroup.closure
        {q : JenningsAbelianization R k | ∃ (n : ℕ) (hkn : k ≤ n),
          m ≤ n ∧ n < commutatorBound k ∧
            ∃ α : R, q = jenningsAbelianizationMk R k (jkElem R hk n hkn α)} := by
  set T := Subgroup.closure
    {q : JenningsAbelianization R k | ∃ (n : ℕ) (hkn : k ≤ n),
      m ≤ n ∧ n < commutatorBound k ∧
        ∃ α : R, q = jenningsAbelianizationMk R k (jkElem R hk n hkn α)}
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, mem_jkNormalSubgroup_iff] at hf
    have hm2 : 2 ≤ m := hk.trans hkm
    obtain ⟨g, hg_mem, hg_eq⟩ :=
      exists_jenningsElemSubgroup_coeff_eq hm2 hf (commutatorBound k)
    have hle_m : Subgroup.closure
        {h : JenningsGroup R | ∃ (n : ℕ) (hn : 2 ≤ n), m ≤ n ∧ n < commutatorBound k ∧
          ∃ α : R, h = jenningsElem R n hn α} ≤ jenningsSubgroup R m := by
      rw [Subgroup.closure_le]
      rintro _ ⟨n, hn, hmn, -, α, rfl⟩
      exact jenningsElem_mem_jenningsSubgroup hn hmn α
    have hg_k : g ∈ jenningsSubgroup R k := jenningsSubgroup_antitone hkm (hle_m hg_mem)
    have hk_cb : k ≤ commutatorBound k := by have := (commutatorBound_bounds k).1; omega
    have hq_eq : jenningsQuotMk R k (commutatorBound k) ⟨g, hg_k⟩ =
        jenningsQuotMk R k (commutatorBound k) f :=
      (jenningsQuotMk_eq_iff_coeff_eq hk hk_cb).mpr fun i _ hil ↦ hg_eq i hil
    have hpi_eq : jenningsAbelianizationMk R k ⟨g, hg_k⟩ = jenningsAbelianizationMk R k f := by
      simpa only [jenningsQuotToAbelianization_mk] using
        congrArg (jenningsQuotToAbelianization R k hk) hq_eq
    rw [← hpi_eq]
    let H : Subgroup (JenningsGroup R) :=
      { carrier := {x | ∃ hx : x ∈ jenningsSubgroup R k,
          jenningsAbelianizationMk R k ⟨x, hx⟩ ∈ T}
        one_mem' := ⟨one_mem _, by
          change jenningsAbelianizationMk R k 1 ∈ T
          rw [map_one]
          exact T.one_mem⟩
        mul_mem' := by
          rintro a b ⟨ha, haT⟩ ⟨hb, hbT⟩
          refine ⟨mul_mem ha hb, ?_⟩
          change jenningsAbelianizationMk R k (⟨a, ha⟩ * ⟨b, hb⟩) ∈ T
          rw [map_mul]
          exact T.mul_mem haT hbT
        inv_mem' := by
          rintro a ⟨ha, haT⟩
          refine ⟨inv_mem ha, ?_⟩
          change jenningsAbelianizationMk R k (⟨a, ha⟩⁻¹) ∈ T
          rw [map_inv]
          exact T.inv_mem haT }
    have hsub_H : Subgroup.closure
        {h : JenningsGroup R | ∃ (n : ℕ) (hn : 2 ≤ n), m ≤ n ∧ n < commutatorBound k ∧
          ∃ α : R, h = jenningsElem R n hn α} ≤ H := by
      rw [Subgroup.closure_le]
      rintro _ ⟨n, -, hmn, hncb, α, rfl⟩
      have hkn : k ≤ n := hkm.trans hmn
      exact ⟨jenningsElem_mem_jenningsSubgroup (hk.trans hkn) hkn α,
        Subgroup.subset_closure ⟨n, hkn, hmn, hncb, α, rfl⟩⟩
    exact (hsub_H hg_mem).2
  · rw [Subgroup.closure_le]
    rintro _ ⟨n, hkn, hmn, -, α, rfl⟩
    exact ⟨jkElem R hk n hkn α, jkElem_mem_jenningsSubgroup hk hkn hmn α, rfl⟩

/-- `\pi(\mathcal{J}_{2k}(R))` is generated by `\pi(X + α X^n)` for `2k ≤ n < commutatorBound k`
and `α ∈ R`. -/
theorem piSubgroupTwoMul_eq_closure {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) :
    piSubgroupTwoMul R k =
      Subgroup.closure
        {q : JenningsAbelianization R k | ∃ (n : ℕ) (hkn : k ≤ n),
          2 * k ≤ n ∧ n < commutatorBound k ∧
            ∃ α : R, q = jenningsAbelianizationMk R k (jkElem R hk n hkn α)} :=
  map_jkNormalSubgroup_eq_closure hk (by omega)

/-- Squaring formula in `H_1(\mathcal{J}_k(R))`: for `2 ≤ k`, `2 * k + 1 ≤ l`, and `α ∈ R`,
`\pi(X + α X^l)^2 = \pi(X + 2α X^l)`. -/
theorem jenningsAbelianizationMk_jkElem_sq {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) (hl : 2 * k + 1 ≤ l) (α : R) :
    (jenningsAbelianizationMk R k (jkElem R hk l hkl α)) ^ 2 =
      jenningsAbelianizationMk R k (jkElem R hk l hkl (2 * α)) := by
  rw [← map_pow]
  apply jenningsAbelianizationMk_eq_of_X_pow_dvd hk
  have hl2 : 2 ≤ l := hk.trans hkl
  have hcb_le : commutatorBound k ≤ 2 * l - 1 := by
    rw [commutatorBound_def]
    split_ifs <;> omega
  have hp := (pow_dvd_pow X hcb_le).trans
    (X_pow_dvd_pow_val_sub hl2 (le_level_jenningsElem l hl2 α) 2)
  change X ^ commutatorBound k ∣
    (jenningsElem R l hl2 α ^ 2).val - (jenningsElem R l hl2 (2 * α)).val
  refine hp.trans ⟨1, ?_⟩
  rw [jenningsElem_val, jenningsElem_val, Nat.cast_ofNat, two_zsmul,
    show ((2 : ℤ) - 1) • (X : R⟦X⟧) = X by rw [sub_smul, two_zsmul, one_smul]; abel,
    map_mul, map_ofNat]
  ring

/-! ### Vanishing and order bounds for degrees `≥ 2(k + 2)` and reduction to odd generators -/

/-- For `2 ≤ k`, `k + 2 ≤ l`, and `α ∈ R`, `\pi(X + α X^{2l}) = 1`. -/
theorem jenningsAbelianizationMk_jkElem_two_mul_eq_one {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {k l : ℕ} (hk : 2 ≤ k) (hl : k + 2 ≤ l)
    (α : R) :
    jenningsAbelianizationMk R k (jkElem R hk (2 * l) (by omega) α) = 1 := by
  set u := ⁅jkElem R hk (l + 1) (by omega) α, jkElem R hk l (by omega) 1⁆
  have hcb_le1 : commutatorBound k ≤ 3 * l := by
    have := (commutatorBound_bounds k).2; omega
  have hcb_le2 : commutatorBound k ≤ 3 * l - 1 := by
    have := (commutatorBound_bounds k).2; omega
  have hd1 := (pow_dvd_pow X hcb_le1).trans
    (X_pow_dvd_commutator_jkElem_succ hk (l := l) (by omega) α)
  have hd2 : X ^ commutatorBound k ∣ C (commutatorConst (l + 1) l • α) * X ^ (3 * l - 1) :=
    (pow_dvd_pow X hcb_le2).mul_left _
  have hdvd : X ^ commutatorBound k ∣ u.1.val - (jkElem R hk (2 * l) (by omega) α).1.val := by
    rw [jkElem_coe, jenningsElem_val]
    exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
  rw [← jenningsAbelianizationMk_eq_of_X_pow_dvd hk hdvd, jenningsAbelianizationMk_commutator]

/-- For `2 ≤ k`, `k + 2 ≤ l`, and `α ∈ R`, `\pi(X + α X^{2l+1})^2 = 1`. -/
theorem jenningsAbelianizationMk_jkElem_two_mul_add_one_sq {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {k l : ℕ} (hk : 2 ≤ k) (hl : k + 2 ≤ l)
    (α : R) :
    (jenningsAbelianizationMk R k (jkElem R hk (2 * l + 1) (by omega) α)) ^ 2 = 1 := by
  rw [jenningsAbelianizationMk_jkElem_sq hk (by omega) (by omega) α]
  set v := ⁅jkElem R hk (l + 2) (by omega) α, jkElem R hk l (by omega) 1⁆
  have hcb_le1 : commutatorBound k ≤ 3 * l + 1 := by
    have := (commutatorBound_bounds k).2; omega
  have hcb_le2 : commutatorBound k ≤ 3 * l := by
    have := (commutatorBound_bounds k).2; omega
  have hd1 := (pow_dvd_pow X hcb_le1).trans
    (X_pow_dvd_commutator_jkElem_add_two hk (l := l) (by omega) α)
  have hd2 : X ^ commutatorBound k ∣ C (commutatorConst (l + 2) l • α) * X ^ (3 * l) :=
    (pow_dvd_pow X hcb_le2).mul_left _
  have hdvd : X ^ commutatorBound k ∣
      v.1.val - (jkElem R hk (2 * l + 1) (by omega) (2 * α)).1.val := by
    rw [jkElem_coe, jenningsElem_val, two_mul, ← two_zsmul]
    exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
  rw [← jenningsAbelianizationMk_eq_of_X_pow_dvd hk hdvd, jenningsAbelianizationMk_commutator]

/-- For `2 ≤ k`, `k + 2 ≤ l`, and `α ∈ R`, `orderOf (\pi(X + α X^{2l+1})) ≤ 2`. -/
theorem orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_one_le_two {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {k l : ℕ} (hk : 2 ≤ k) (hl : k + 2 ≤ l)
    (α : R) :
    orderOf (jenningsAbelianizationMk R k (jkElem R hk (2 * l + 1) (by omega) α)) ≤ 2 :=
  Nat.le_of_dvd (by decide) <| orderOf_dvd_of_pow_eq_one <|
    jenningsAbelianizationMk_jkElem_two_mul_add_one_sq hk hl α

/-- Odd-generator reduction: for `2 ≤ k`, `\pi(\mathcal{J}_{2k}(R))` is generated by the odd-degree
classes `\pi(X + α X^{2i+1})` with `k ≤ i < commutatorBound k / 2` and `α ∈ R`. -/
theorem piSubgroupTwoMul_eq_closure_odd {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) :
    piSubgroupTwoMul R k =
      Subgroup.closure
        {q : JenningsAbelianization R k | ∃ (i : ℕ) (hki : k ≤ i),
          i < commutatorBound k / 2 ∧
            ∃ α : R, q = jenningsAbelianizationMk R k (jkElem R hk (2 * i + 1) (by omega) α)} := by
  set OddGen := Subgroup.closure
    {q : JenningsAbelianization R k | ∃ (i : ℕ) (hki : k ≤ i),
      i < commutatorBound k / 2 ∧
        ∃ α : R, q = jenningsAbelianizationMk R k (jkElem R hk (2 * i + 1) (by omega) α)}
  have hcb_even : commutatorBound k % 2 = 0 := commutatorBound_mod_two k
  have hodd_mem : ∀ (i : ℕ) (hki : k ≤ i), 2 * i + 1 < commutatorBound k → ∀ α : R,
      jenningsAbelianizationMk R k (jkElem R hk (2 * i + 1) (by omega) α) ∈ OddGen := by
    intro i hki hicb α
    exact Subgroup.subset_closure ⟨i, hki, by omega, α, rfl⟩
  have h2k2_mem : ∀ α : R,
      jenningsAbelianizationMk R k (jkElem R hk (2 * k + 2) (by omega) α) ∈ OddGen := by
    intro α
    set u := ⁅jkElem R hk (k + 2) (by omega) α, jkElem R hk (k + 1) (by omega) 1⁆
    set e := jkElem R hk (2 * k + 2) (by omega) α
    have hd1 := (pow_dvd_pow X (by omega : 3 * k + 2 ≤ 3 * (k + 1))).trans
      (X_pow_dvd_commutator_jkElem_succ hk (l := k + 1) (by omega) α)
    change X ^ (3 * k + 2) ∣ u.1.val - _ at hd1
    rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hd1
    have hd2 : X ^ (3 * k + 2) ∣ C (commutatorConst (k + 2) (k + 1) • α) * X ^ (3 * (k + 1) - 1) :=
      (pow_dvd_pow X (by omega : 3 * k + 2 ≤ 3 * (k + 1) - 1)).mul_left _
    have hdvd : X ^ (3 * k + 2) ∣ u.1.val - e.1.val := by
      rw [jkElem_coe, jenningsElem_val]
      exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
    have hq_eq : jenningsQuotMk R k (3 * k + 2) u = jenningsQuotMk R k (3 * k + 2) e :=
      (jenningsQuotMk_eq_iff_X_pow_dvd hk (by omega)).mpr hdvd
    have hmem_norm : u⁻¹ * e ∈ jkNormalSubgroup R k (3 * k + 2) := QuotientGroup.eq.mp hq_eq
    have hpi_eq : jenningsAbelianizationMk R k e = jenningsAbelianizationMk R k (u⁻¹ * e) := by
      rw [map_mul, map_inv, jenningsAbelianizationMk_commutator, inv_one, one_mul]
    rw [hpi_eq]
    have hmap : jenningsAbelianizationMk R k (u⁻¹ * e) ∈
        (jkNormalSubgroup R k (3 * k + 2)).map (jenningsAbelianizationMk R k) :=
      ⟨u⁻¹ * e, hmem_norm, rfl⟩
    rw [map_jkNormalSubgroup_eq_closure hk (by omega)] at hmap
    refine (Subgroup.closure_le _).mpr ?_ hmap
    rintro _ ⟨n, hkn, hn_ge, hn_lt, β, rfl⟩
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [jkElem_congr_deg hk hkn (by omega) (show j + j = 2 * j by omega) β,
        jenningsAbelianizationMk_jkElem_two_mul_eq_one hk (by omega) β]
      exact OddGen.one_mem
    · exact hodd_mem j (by omega) hn_lt β
  have h2k_mem : ∀ α : R,
      jenningsAbelianizationMk R k (jkElem R hk (2 * k) (by omega) α) ∈ OddGen := by
    intro α
    set u := ⁅jkElem R hk (k + 1) (by omega) α, jkElem R hk k le_rfl 1⁆
    set e := jkElem R hk (2 * k) (by omega) α
    have hd1 := (pow_dvd_pow X (by omega : 3 * k - 1 ≤ 3 * k)).trans
      (X_pow_dvd_commutator_jkElem_succ hk (l := k) le_rfl α)
    change X ^ (3 * k - 1) ∣ u.1.val - _ at hd1
    have hd2 : X ^ (3 * k - 1) ∣ C (commutatorConst (k + 1) k • α) * X ^ (3 * k - 1) :=
      dvd_mul_left _ _
    have hdvd : X ^ (3 * k - 1) ∣ u.1.val - e.1.val := by
      rw [jkElem_coe, jenningsElem_val]
      exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
    have hq_eq : jenningsQuotMk R k (3 * k - 1) u = jenningsQuotMk R k (3 * k - 1) e :=
      (jenningsQuotMk_eq_iff_X_pow_dvd hk (by omega)).mpr hdvd
    have hmem_norm : u⁻¹ * e ∈ jkNormalSubgroup R k (3 * k - 1) := QuotientGroup.eq.mp hq_eq
    have hpi_eq : jenningsAbelianizationMk R k e = jenningsAbelianizationMk R k (u⁻¹ * e) := by
      rw [map_mul, map_inv, jenningsAbelianizationMk_commutator, inv_one, one_mul]
    rw [hpi_eq]
    have hmap : jenningsAbelianizationMk R k (u⁻¹ * e) ∈
        (jkNormalSubgroup R k (3 * k - 1)).map (jenningsAbelianizationMk R k) :=
      ⟨u⁻¹ * e, hmem_norm, rfl⟩
    rw [map_jkNormalSubgroup_eq_closure hk (by omega)] at hmap
    refine (Subgroup.closure_le _).mpr ?_ hmap
    rintro _ ⟨n, hkn, hn_ge, hn_lt, β, rfl⟩
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rcases eq_or_lt_of_le (by omega : k + 1 ≤ j) with rfl | hj_gt
      · rw [jkElem_congr_deg hk hkn (by omega) (show (k + 1) + (k + 1) = 2 * k + 2 by omega) β]
        exact h2k2_mem β
      · rw [jkElem_congr_deg hk hkn (by omega) (show j + j = 2 * j by omega) β,
          jenningsAbelianizationMk_jkElem_two_mul_eq_one hk (by omega) β]
        exact OddGen.one_mem
    · exact hodd_mem j (by omega) hn_lt β
  apply le_antisymm
  · rw [piSubgroupTwoMul_eq_closure hk, Subgroup.closure_le]
    rintro _ ⟨n, hkn, hn_ge, hn_lt, α, rfl⟩
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rcases eq_or_lt_of_le (by omega : k ≤ j) with rfl | hj1
      · rw [jkElem_congr_deg hk hkn (by omega) (show k + k = 2 * k by omega) α]
        exact h2k_mem α
      rcases eq_or_lt_of_le (by omega : k + 1 ≤ j) with rfl | hj2
      · rw [jkElem_congr_deg hk hkn (by omega) (show (k + 1) + (k + 1) = 2 * k + 2 by omega) α]
        exact h2k2_mem α
      · rw [jkElem_congr_deg hk hkn (by omega) (show j + j = 2 * j by omega) α,
          jenningsAbelianizationMk_jkElem_two_mul_eq_one hk (by omega) α]
        exact OddGen.one_mem
    · exact hodd_mem j (by omega) hn_lt α
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, hki, _, α, rfl⟩
    exact ⟨jkElem R hk (2 * i + 1) (by omega) α,
      jkElem_mem_jenningsSubgroup hk (by omega) (by omega) α, rfl⟩

/-! ### Order bounds for degrees `2k + 3` and `2k + 1`, and `T(H_1(\mathcal{J}_k(R)))` -/

/-- Helper: in any commutative group `G`, the elements `x` with `x ^ n = 1` form a subgroup, so if
every generator in `S` satisfies `s ^ n = 1`, every element of `Subgroup.closure S` satisfies
`x ^ n = 1`. -/
private theorem pow_eq_one_of_mem_closure {G : Type*} [CommGroup G] {S : Set G} {n : ℕ}
    (hS : ∀ s ∈ S, s ^ n = 1) {x : G} (hx : x ∈ Subgroup.closure S) :
    x ^ n = 1 := by
  let P : Subgroup G := (powMonoidHom n).ker
  have hle : Subgroup.closure S ≤ P := (Subgroup.closure_le P).mpr hS
  exact hle hx

/-- Every elementary class `\pi(X + α X^d)` of degree `d ≥ 2 * k + 4` satisfies `^ 2 = 1`. -/
private theorem jenningsAbelianizationMk_jkElem_sq_eq_one_of_two_mul_add_four_le {R : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {k d : ℕ} (hk : 2 ≤ k)
    (hkd : k ≤ d) (hd : 2 * k + 4 ≤ d) (α : R) :
    (jenningsAbelianizationMk R k (jkElem R hk d hkd α)) ^ 2 = 1 := by
  rcases Nat.even_or_odd d with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [jkElem_congr_deg hk hkd (by omega) (show j + j = 2 * j by omega) α,
      jenningsAbelianizationMk_jkElem_two_mul_eq_one hk (by omega) α, one_pow]
  · exact jenningsAbelianizationMk_jkElem_two_mul_add_one_sq hk (by omega) α

/-- If `2 ≤ k` and `k % 4 ≠ 0`, then `\pi(X + α X^{2k+3})^2 = 1` for all `α ∈ R`. -/
theorem jenningsAbelianizationMk_jkElem_two_mul_add_three_sq {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) (hk4 : k % 4 ≠ 0) (α : R) :
    (jenningsAbelianizationMk R k (jkElem R hk (2 * k + 3) (by omega) α)) ^ 2 = 1 := by
  rw [jenningsAbelianizationMk_jkElem_sq hk (by omega) (by omega) α]
  set u := ⁅jkElem R hk (k + 3) (by omega) α, jkElem R hk (k + 1) (by omega) 1⁆
  have hcb_le : commutatorBound k ≤ 3 * k + 2 := by
    rw [commutatorBound_def]; split_ifs <;> omega
  have hd1 := (pow_dvd_pow X (by omega : commutatorBound k ≤ 3 * (k + 1) + 1)).trans
    (X_pow_dvd_commutator_jkElem_add_two hk (l := k + 1) (by omega) α)
  change X ^ commutatorBound k ∣ u.1.val - _ at hd1
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] at hd1
  have hd2 : X ^ commutatorBound k ∣
      C (commutatorConst (k + 3) (k + 1) • α) * X ^ (3 * (k + 1)) :=
    (pow_dvd_pow X (by omega : commutatorBound k ≤ 3 * (k + 1))).mul_left _
  have hdvd : X ^ commutatorBound k ∣
      u.1.val - (jkElem R hk (2 * k + 3) (by omega) (2 * α)).1.val := by
    rw [jkElem_coe, jenningsElem_val, two_mul, ← two_zsmul]
    exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
  rw [← jenningsAbelianizationMk_eq_of_X_pow_dvd hk hdvd, jenningsAbelianizationMk_commutator]

/-- If `2 ≤ k` and `k % 4 ≠ 0`, then `orderOf (\pi(X + α X^{2k+3})) ≤ 2` for all `α ∈ R`. -/
theorem orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_three_le_two {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) (hk4 : k % 4 ≠ 0) (α : R) :
    orderOf (jenningsAbelianizationMk R k (jkElem R hk (2 * k + 3) (by omega) α)) ≤ 2 :=
  Nat.le_of_dvd (by decide) <| orderOf_dvd_of_pow_eq_one <|
    jenningsAbelianizationMk_jkElem_two_mul_add_three_sq hk hk4 α

/-- If `2 ≤ k` and `k % 4 = 0`, then `\pi(X + α X^{2k+3})^4 = 1` for all `α ∈ R`. -/
theorem jenningsAbelianizationMk_jkElem_two_mul_add_three_pow_four {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) (hk4 : k % 4 = 0) (α : R) :
    (jenningsAbelianizationMk R k (jkElem R hk (2 * k + 3) (by omega) α)) ^ 4 = 1 := by
  have hk_ge4 : 4 ≤ k := by omega
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
    jenningsAbelianizationMk_jkElem_sq hk (by omega) (by omega) α]
  set u := ⁅jkElem R hk (k + 3) (by omega) α, jkElem R hk (k + 1) (by omega) 1⁆
  set e := jkElem R hk (2 * k + 3) (by omega) (2 * α)
  have hd1 := (pow_dvd_pow X (by omega : 3 * k + 3 ≤ 3 * (k + 1) + 1)).trans
    (X_pow_dvd_commutator_jkElem_add_two hk (l := k + 1) (by omega) α)
  change X ^ (3 * k + 3) ∣ u.1.val - _ at hd1
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] at hd1
  have hd2 : X ^ (3 * k + 3) ∣ C (commutatorConst (k + 3) (k + 1) • α) * X ^ (3 * (k + 1)) :=
    (pow_dvd_pow X (by omega : 3 * k + 3 ≤ 3 * (k + 1))).mul_left _
  have hdvd : X ^ (3 * k + 3) ∣ u.1.val - e.1.val := by
    rw [jkElem_coe, jenningsElem_val, two_mul, ← two_zsmul]
    exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
  have hmem_norm : u⁻¹ * e ∈ jkNormalSubgroup R k (3 * k + 3) :=
    QuotientGroup.eq.mp ((jenningsQuotMk_eq_iff_X_pow_dvd hk (by omega)).mpr hdvd)
  have hpi_eq : jenningsAbelianizationMk R k e = jenningsAbelianizationMk R k (u⁻¹ * e) := by
    rw [map_mul, map_inv, jenningsAbelianizationMk_commutator, inv_one, one_mul]
  rw [hpi_eq]
  have hmap : jenningsAbelianizationMk R k (u⁻¹ * e) ∈
      (jkNormalSubgroup R k (3 * k + 3)).map (jenningsAbelianizationMk R k) :=
    ⟨u⁻¹ * e, hmem_norm, rfl⟩
  rw [map_jkNormalSubgroup_eq_closure hk (by omega)] at hmap
  refine pow_eq_one_of_mem_closure ?_ hmap
  rintro _ ⟨d, hkd, hd_ge, -, β, rfl⟩
  exact jenningsAbelianizationMk_jkElem_sq_eq_one_of_two_mul_add_four_le hk hkd (by omega) β

/-- If `2 ≤ k` and `k % 4 = 0`, then `orderOf (\pi(X + α X^{2k+3})) ∣ 4` for all `α ∈ R`. -/
theorem orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_three_dvd_four {R : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 0) (α : R) :
    orderOf (jenningsAbelianizationMk R k (jkElem R hk (2 * k + 3) (by omega) α)) ∣ 4 :=
  orderOf_dvd_of_pow_eq_one <|
    jenningsAbelianizationMk_jkElem_two_mul_add_three_pow_four hk hk4 α

/-- If `2 ≤ k` and `k % 4 ≠ 3`, then `\pi(X + α X^{2k+1})^4 = 1` for all `α ∈ R`. -/
theorem jenningsAbelianizationMk_jkElem_two_mul_add_one_pow_four {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) (hk4 : k % 4 ≠ 3) (α : R) :
    (jenningsAbelianizationMk R k (jkElem R hk (2 * k + 1) (by omega) α)) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
    jenningsAbelianizationMk_jkElem_sq hk (by omega) le_rfl α]
  set u := ⁅jkElem R hk (k + 2) (by omega) α, jkElem R hk k le_rfl 1⁆
  set e := jkElem R hk (2 * k + 1) (by omega) (2 * α)
  have hd1 := (pow_dvd_pow X (by omega : 3 * k ≤ 3 * k + 1)).trans
    (X_pow_dvd_commutator_jkElem_add_two hk (l := k) le_rfl α)
  change X ^ (3 * k) ∣ u.1.val - _ at hd1
  have hd2 : X ^ (3 * k) ∣ C (commutatorConst (k + 2) k • α) * X ^ (3 * k) := dvd_mul_left _ _
  have hdvd : X ^ (3 * k) ∣ u.1.val - e.1.val := by
    rw [jkElem_coe, jenningsElem_val, two_mul, ← two_zsmul]
    exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
  have hmem_norm : u⁻¹ * e ∈ jkNormalSubgroup R k (3 * k) :=
    QuotientGroup.eq.mp ((jenningsQuotMk_eq_iff_X_pow_dvd hk (by omega)).mpr hdvd)
  have hpi_eq : jenningsAbelianizationMk R k e = jenningsAbelianizationMk R k (u⁻¹ * e) := by
    rw [map_mul, map_inv, jenningsAbelianizationMk_commutator, inv_one, one_mul]
  rw [hpi_eq]
  have hmap : jenningsAbelianizationMk R k (u⁻¹ * e) ∈
      (jkNormalSubgroup R k (3 * k)).map (jenningsAbelianizationMk R k) :=
    ⟨u⁻¹ * e, hmem_norm, rfl⟩
  rw [map_jkNormalSubgroup_eq_closure hk (by omega)] at hmap
  refine pow_eq_one_of_mem_closure ?_ hmap
  rintro _ ⟨d, hkd, hd_ge, hd_lt, β, rfl⟩
  by_cases hk4_2 : k % 4 = 2
  · have hcb : commutatorBound k = 3 * k + 2 := by rw [commutatorBound_def]; split_ifs <;> omega
    rcases (by omega : d = 3 * k ∨ d = 3 * k + 1) with rfl | rfl
    · set m := 3 * k / 2
      have hm_eq : 2 * m = 3 * k := by omega
      set w := ⁅jkElem R hk (m + 1) (by omega) β, jkElem R hk m (by omega) 1⁆
      have hw1 := (pow_dvd_pow X (by omega : commutatorBound k ≤ 3 * m)).trans
        (X_pow_dvd_commutator_jkElem_succ hk (l := m) (by omega) β)
      change X ^ commutatorBound k ∣ w.1.val - _ at hw1
      have hw2 : X ^ commutatorBound k ∣ C (commutatorConst (m + 1) m • β) * X ^ (3 * m - 1) :=
        (pow_dvd_pow X (by omega : commutatorBound k ≤ 3 * m - 1)).mul_left _
      have hw_dvd : X ^ commutatorBound k ∣ w.1.val - (jkElem R hk (3 * k) hkd β).1.val := by
        rw [jkElem_coe, jenningsElem_val, ← hm_eq]
        exact (dvd_add hw1 hw2).trans ⟨1, by ring⟩
      rw [← jenningsAbelianizationMk_eq_of_X_pow_dvd hk hw_dvd,
        jenningsAbelianizationMk_commutator, one_pow]
    · rcases eq_or_lt_of_le hk with rfl | hk_gt2
      · exact jenningsAbelianizationMk_jkElem_two_mul_add_three_sq (by decide) (by decide) β
      · exact jenningsAbelianizationMk_jkElem_sq_eq_one_of_two_mul_add_four_le hk hkd
          (by omega) β
  · have hk_ge4 : 4 ≤ k := by omega
    exact jenningsAbelianizationMk_jkElem_sq_eq_one_of_two_mul_add_four_le hk hkd (by omega) β

/-- If `2 ≤ k` and `k % 4 ≠ 3`, then `orderOf (\pi(X + α X^{2k+1})) ∣ 4` for all `α ∈ R`. -/
theorem orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_one_dvd_four {R : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 ≠ 3) (α : R) :
    orderOf (jenningsAbelianizationMk R k (jkElem R hk (2 * k + 1) (by omega) α)) ∣ 4 :=
  orderOf_dvd_of_pow_eq_one <|
    jenningsAbelianizationMk_jkElem_two_mul_add_one_pow_four hk hk4 α

/-- If `2 ≤ k` and `k % 4 = 3`, then `\pi(X + α X^{2k+1})^2 = 1` for all `α ∈ R`. -/
theorem jenningsAbelianizationMk_jkElem_two_mul_add_one_sq_of_mod_four_eq_three {R : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 3) (α : R) :
    (jenningsAbelianizationMk R k (jkElem R hk (2 * k + 1) (by omega) α)) ^ 2 = 1 := by
  have hk3 : 3 ≤ k := by omega
  have hcb : commutatorBound k = 3 * k + 1 := by rw [commutatorBound_def]; split_ifs <;> omega
  rw [jenningsAbelianizationMk_jkElem_sq hk (by omega) le_rfl α]
  have heven_c : Even (commutatorConst (k + 2) k) := by
    rw [Int.even_iff]
    have hnot : commutatorConst (k + 2) k % 2 ≠ 1 := by
      intro h1
      rw [commutatorConst_emod_two_eq_one_iff] at h1
      omega
    omega
  obtain ⟨q, hq⟩ := heven_c
  set g₁ := ⁅jkElem R hk (k + 2) (by omega) α, jkElem R hk k le_rfl 1⁆
  have hg₁_dvd := X_pow_dvd_commutator_jkElem_add_two hk (l := k) le_rfl α
  change X ^ (3 * k + 1) ∣ g₁.1.val - _ at hg₁_dvd
  set m := (3 * k - 1) / 2
  have hm_eq : 2 * m + 1 = 3 * k := by omega
  set u := ⁅jkElem R hk (m + 2) (by omega) α, jkElem R hk m (by omega) 1⁆
  have hu1 := (pow_dvd_pow X (by omega : 3 * k + 1 ≤ 3 * m + 1)).trans
    (X_pow_dvd_commutator_jkElem_add_two hk (l := m) (by omega) α)
  change X ^ (3 * k + 1) ∣ u.1.val - _ at hu1
  rw [hm_eq] at hu1
  have hu2 : X ^ (3 * k + 1) ∣ C (commutatorConst (m + 2) m • α) * X ^ (3 * m) :=
    (pow_dvd_pow X (by omega : 3 * k + 1 ≤ 3 * m)).mul_left _
  have hu_dvd : X ^ (3 * k + 1) ∣ u.1.val - (X + C ((2 : ℤ) • α) * X ^ (3 * k)) :=
    (dvd_add hu1 hu2).trans ⟨1, by ring⟩
  have hu_lvl : u.1 ∈ jenningsSubgroup R (3 * k) := by
    rw [mem_jenningsSubgroup_iff_X_pow_dvd]
    have hd1 := (pow_dvd_pow X (by omega : 3 * k ≤ 3 * k + 1)).trans hu_dvd
    have hd2 : X ^ (3 * k) ∣ C ((2 : ℤ) • α) * X ^ (3 * k) := dvd_mul_left _ _
    exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
  have huz := (pow_dvd_pow X (by omega : 3 * k + 1 ≤ 2 * (3 * k) - 1)).trans
    (X_pow_dvd_zpow_val_sub (by omega) hu_lvl (-q))
  obtain ⟨wu, hwu⟩ := hu_dvd
  have huz_rem : X ^ (3 * k + 1) ∣ (-q) • (u.1.val - (X + C ((2 : ℤ) • α) * X ^ (3 * k))) :=
    ⟨(-q) • wu, by rw [hwu, mul_smul_comm]⟩
  have huz_dvd : X ^ (3 * k + 1) ∣
      (u ^ (-q)).1.val - (X - C (commutatorConst (k + 2) k • α) * X ^ (3 * k)) := by
    change X ^ (3 * k + 1) ∣ (u.1 ^ (-q)).val - _
    refine (dvd_add huz huz_rem).trans ⟨1, ?_⟩
    have hq_eq : commutatorConst (k + 2) k = 2 * q := by omega
    rw [hq_eq]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_neg, Int.cast_sub, Int.cast_one,
      Int.cast_ofNat, map_mul, map_ofNat, map_intCast]
    ring
  have hg₁_lvl : g₁.1 ∈ jenningsSubgroup R (2 * k + 1) := by
    rw [mem_jenningsSubgroup_iff_X_pow_dvd]
    have hd1 := (pow_dvd_pow X (by omega : 2 * k + 1 ≤ 3 * k + 1)).trans hg₁_dvd
    have hd2 : X ^ (2 * k + 1) ∣
        C ((2 : ℤ) • α) * X ^ (2 * k + 1) + C (commutatorConst (k + 2) k • α) * X ^ (3 * k) :=
      dvd_add (dvd_mul_left _ _) ((pow_dvd_pow X (by omega : 2 * k + 1 ≤ 3 * k)).mul_left _)
    exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
  have huz_lvl : (u ^ (-q)).1 ∈ jenningsSubgroup R (3 * k) :=
    (jenningsSubgroup R (3 * k)).zpow_mem hu_lvl (-q)
  have hmul := (pow_dvd_pow X (by omega : 3 * k + 1 ≤ (2 * k + 1) + (3 * k) - 1)).trans
    (X_pow_dvd_mul_val_sub (by omega) (by omega) hg₁_lvl huz_lvl)
  have hcomb : X ^ commutatorBound k ∣
      (g₁ * u ^ (-q)).1.val - (jkElem R hk (2 * k + 1) (by omega) (2 * α)).1.val := by
    rw [hcb, jkElem_coe, jenningsElem_val, two_mul, ← two_zsmul]
    change X ^ (3 * k + 1) ∣ (g₁.1 * (u ^ (-q)).1).val - _
    exact (dvd_add hmul (dvd_add hg₁_dvd huz_dvd)).trans ⟨1, by ring⟩
  rw [← jenningsAbelianizationMk_eq_of_X_pow_dvd hk hcomb, map_mul, map_zpow,
    jenningsAbelianizationMk_commutator, jenningsAbelianizationMk_commutator, one_zpow, mul_one]

/-- If `2 ≤ k` and `k % 4 = 3`, then `orderOf (\pi(X + α X^{2k+1})) ≤ 2` for all `α ∈ R`. -/
theorem orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_one_le_two_of_mod_four_eq_three
    {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 3) (α : R) :
    orderOf (jenningsAbelianizationMk R k (jkElem R hk (2 * k + 1) (by omega) α)) ≤ 2 :=
  Nat.le_of_dvd (by decide) <| orderOf_dvd_of_pow_eq_one <|
    jenningsAbelianizationMk_jkElem_two_mul_add_one_sq_of_mod_four_eq_three hk hk4 α

/-- Every element of `\pi(\mathcal{J}_{2k}(R))` has exponent dividing `4` (`x ^ 4 = 1`). -/
theorem pow_four_eq_one_of_mem_piSubgroupTwoMul {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) {x : JenningsAbelianization R k}
    (hx : x ∈ piSubgroupTwoMul R k) :
    x ^ 4 = 1 := by
  rw [piSubgroupTwoMul_eq_closure_odd hk] at hx
  refine pow_eq_one_of_mem_closure ?_ hx
  rintro _ ⟨i, hki, _, α, rfl⟩
  rcases eq_or_lt_of_le hki with rfl | hi1
  · by_cases hk4 : k % 4 = 3
    · rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
        jenningsAbelianizationMk_jkElem_two_mul_add_one_sq_of_mod_four_eq_three hk hk4 α,
        one_pow]
    · exact jenningsAbelianizationMk_jkElem_two_mul_add_one_pow_four hk hk4 α
  rcases eq_or_lt_of_le (by omega : k + 1 ≤ i) with rfl | hi2
  · rw [jkElem_congr_deg hk (by omega) (by omega) (show 2 * (k + 1) + 1 = 2 * k + 3 by omega) α]
    by_cases hk4 : k % 4 = 0
    · exact jenningsAbelianizationMk_jkElem_two_mul_add_three_pow_four hk hk4 α
    · rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
        jenningsAbelianizationMk_jkElem_two_mul_add_three_sq hk hk4 α, one_pow]
  · rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
      jenningsAbelianizationMk_jkElem_two_mul_add_one_sq hk (by omega) α, one_pow]

/-- For any commutative topological ring `R` (and in particular any torsion-free topological
domain) and `2 ≤ k`, `\pi(\mathcal{J}_{2k}(R))` is contained in the torsion subgroup
`CommGroup.torsion (JenningsAbelianization R k)`. -/
theorem piSubgroupTwoMul_le_torsion {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) :
    piSubgroupTwoMul R k ≤ CommGroup.torsion (JenningsAbelianization R k) := by
  intro x hx
  rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  exact ⟨4, by decide, pow_four_eq_one_of_mem_piSubgroupTwoMul hk hx⟩

/-- Identification of the torsion subgroup of `H_1(\mathcal{J}_k(R))`: over any `T_1` torsion-free
topological domain (`[CommRing R] [IsDomain R] [CharZero R] [TopologicalSpace R]
[IsTopologicalRing R] [T1Space R]`) and `2 ≤ k`, `T(H_1(\mathcal{J}_k(R))) =
\pi(\mathcal{J}_{2k}(R))`. -/
theorem torsion_jenningsAbelianization_eq {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] {k : ℕ} (hk : 2 ≤ k) :
    CommGroup.torsion (JenningsAbelianization R k) = piSubgroupTwoMul R k :=
  le_antisymm (torsion_jenningsAbelianization_le_piSubgroupTwoMul hk)
    (piSubgroupTwoMul_le_torsion hk)

/-- Explicit `Subgroup.map` form of `torsion_jenningsAbelianization_eq`. -/
theorem torsion_jenningsAbelianization_eq_map {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] {k : ℕ} (hk : 2 ≤ k) :
    CommGroup.torsion (JenningsAbelianization R k) =
      ((jenningsSubgroup R (2 * k)).subgroupOf (jenningsSubgroup R k)).map
        (jenningsAbelianizationMk R k) :=
  torsion_jenningsAbelianization_eq hk

end Papers.arxiv_2407_14019
