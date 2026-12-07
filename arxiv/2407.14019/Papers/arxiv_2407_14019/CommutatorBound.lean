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

public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Papers.arxiv_2407_14019.JenningsQuotients

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Commutator Containment Bounds and the Factored Abelianization Projection

This module formalizes Section 2.2 (and Corollary 3.1.1) of `arXiv:2407.14019` under standard
Lean axioms. Given a commutative topological ring `R` and `k ≥ 2`, let `jkDerivedClosure R k`
denote the topological closure `\overline{[\mathcal{J}_k(R), \mathcal{J}_k(R)]}` of the commutator
subgroup of `Jk R k` (`\mathcal{J}_k(R)`), and let `JenningsAbelianization R k` denote the
topological abelianization `H_1(\mathcal{J}_k(R)) = \mathcal{J}_k(R) / [\mathcal{J}_k(R),
\mathcal{J}_k(R)]` (`TopologicalAbelianization (Jk R k)`).

We prove the filtration-closure equivalence criterion, manufacture commutators with prescribed
leading degrees and odd `commutatorConst` parity via `k`-useful pairs, establish
`\mathcal{J}_{c_k}(R) ⊆ [\mathcal{J}_k(R), \mathcal{J}_k(R)]` (`commutatorBound k`), construct the
factored abelianization projection `\tilde{\pi} : \mathcal{J}_k^{c_k}(R) →* H_1(\mathcal{J}_k(R))`,
and prove that under discrete topology on `R` its kernel is the algebraic commutator subgroup
`commutator (JenningsQuot R k (commutatorBound k))`.

## Main declarations

* `Papers.arxiv_2407_14019.jkElem`: elementary formal power series `X + C α * X ^ n` in `Jk R k`.
* `Papers.arxiv_2407_14019.jkDerivedClosure`, `Papers.arxiv_2407_14019.JenningsAbelianization`,
  and `Papers.arxiv_2407_14019.jenningsAbelianizationMk`: the closed commutator subgroup
  `[\mathcal{J}_k(R), \mathcal{J}_k(R)]`, the topological abelianization `H_1(\mathcal{J}_k(R))`,
  and the canonical quotient homomorphism `\pi`.
* `Papers.arxiv_2407_14019.jkNormalSubgroup_le_jkDerivedClosure_of_exists_coeff` and
  `Papers.arxiv_2407_14019.forall_jkElem_mem_jkDerivedClosure_iff`: the recursive closure
  criterion for `\mathcal{J}_c(R) ⊆ [\mathcal{J}_k(R), \mathcal{J}_k(R)]`.
* `Papers.arxiv_2407_14019.exists_commutator_coeff_two_mul`,
  `Papers.arxiv_2407_14019.exists_jkDerivedClosure_coeff_two_mul_add_one_of_odd`,
  `Papers.arxiv_2407_14019.jkNormalSubgroup_two_mul_le_jkDerivedClosure_of_isUnit_two`, and
  `Papers.arxiv_2407_14019.jkDerivedClosure_eq_two_mul_of_isUnit_two`: commutator realization in
  even and odd degrees and the `2 ∈ Rˣ` identity `[\mathcal{J}_k(R), \mathcal{J}_k(R)] =
  \mathcal{J}_{2k}(R)`.
* `Papers.arxiv_2407_14019.exists_commutator_coeff_commutatorConst`,
  `Papers.arxiv_2407_14019.commutatorConst_emod_two_eq_one_iff`,
  `Papers.arxiv_2407_14019.pairLen`, `Papers.arxiv_2407_14019.IsUsefulPair`,
  `Papers.arxiv_2407_14019.IsKUsefulPair`, and
  `Papers.arxiv_2407_14019.exists_isKUsefulPair_odd_commutatorConst`: second-order commutator
  manufacture and existence of `k`-useful pairs.
* `Papers.arxiv_2407_14019.jkNormalSubgroup_commutatorBound_le_jkDerivedClosure`,
  `Papers.arxiv_2407_14019.jenningsQuotToAbelianization`,
  `Papers.arxiv_2407_14019.jkDerivedClosure_eq_sup_of_discreteTopology`, and
  `Papers.arxiv_2407_14019.ker_jenningsQuotToAbelianization`: the `c_k` commutator containment,
  the factored projection `\tilde{\pi}`, and its discrete-topology kernel characterization.

## Source correspondence

* Section 2.2, Proposition 2.2.1 (`forall_jkElem_mem_jkDerivedClosure_iff`,
  `jkNormalSubgroup_le_jkDerivedClosure_of_exists_coeff`), Proposition 2.2.2
  (`exists_commutator_coeff_two_mul`, `exists_jkDerivedClosure_coeff_two_mul_add_one_of_odd`,
  `exists_commutator_coeff_two_mul_add_one_of_isUnit_two`), Remark 2.2.3
  (`jkNormalSubgroup_two_mul_le_jkDerivedClosure_of_isUnit_two`), Proposition 2.2.4
  (`exists_commutator_coeff_commutatorConst`), Proposition 2.2.5
  (`commutatorConst_emod_two_eq_one_iff`), Definitions 2.2.6–2.2.7 (`IsUsefulPair`,
  `IsKUsefulPair`), Remark 2.2.8 (`pairLen_sub_two_add_one`, `commutatorConst_sub_two_emod_two`),
  Proposition 2.2.9 (`exists_usefulPair_mod_three_zero_mod_four_one`,
  `exists_usefulPair_mod_three_zero_mod_four_three`, `exists_usefulPair_mod_three_one`,
  `exists_usefulPair_mod_three_two`), Corollary 2.2.10
  (`exists_isKUsefulPair_odd_commutatorConst`), Lemma 2.2.11
  (`jkNormalSubgroup_commutatorBound_le_jkDerivedClosure`), Remark 2.2.12
  (`jenningsQuotToAbelianization`, `jenningsQuotToAbelianization_comp_mk`).
* Section 3.1, Corollary 3.1.1 (`jkDerivedClosure_eq_two_mul_of_isUnit_two`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_14019

open PowerSeries
open scoped commutatorElement PowerSeries.WithPiTopology

/-! ### Elementary elements in `Jk`, closed commutator subgroup, and topological abelianization -/

/-- The elementary formal power series `X + C α * X ^ n` viewed as an element of `Jk R k` for
`2 ≤ k` and `k ≤ n`. -/
noncomputable def jkElem (R : Type*) [CommRing R] {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (hkn : k ≤ n)
    (α : R) : Jk R k :=
  ⟨jenningsElem R n (hk.trans hkn) α, jenningsElem_mem_jenningsSubgroup (hk.trans hkn) hkn α⟩

/-- Coercion of `jkElem` to `JenningsGroup R`. -/
@[simp, grind =]
theorem jkElem_coe {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (hkn : k ≤ n) (α : R) :
    (jkElem R hk n hkn α).1 = jenningsElem R n (hk.trans hkn) α :=
  rfl

/-- At coefficient `0`, `jkElem` is the identity element `1` of `Jk R k`. -/
@[simp]
theorem jkElem_zero {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (hkn : k ≤ n) :
    jkElem R hk n hkn (0 : R) = 1 := by
  ext1
  exact jenningsElem_zero n (hk.trans hkn)

/-- Membership of the underlying power series of `jkElem R hk n hkn α` in `jenningsSubgroup R l`
whenever `l ≤ n`. -/
theorem jkElem_mem_jenningsSubgroup {R : Type*} [CommRing R] {k l n : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n) (hln : l ≤ n) (α : R) :
    (jkElem R hk n hkn α).1 ∈ jenningsSubgroup R l :=
  jenningsElem_mem_jenningsSubgroup (hk.trans hkn) hln α

/-- The closed commutator subgroup `[\mathcal{J}_k(R), \mathcal{J}_k(R)]` of `Jk R k`, defined as
the topological closure of the algebraic commutator subgroup `commutator (Jk R k)`. -/
noncomputable def jkDerivedClosure (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) : Subgroup (Jk R k) :=
  (commutator (Jk R k)).topologicalClosure

/-- Explicit definition of `jkDerivedClosure`. -/
theorem jkDerivedClosure_def (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (k : ℕ) :
    jkDerivedClosure R k = (commutator (Jk R k)).topologicalClosure :=
  rfl

/-- `jkDerivedClosure R k` is a normal subgroup of `Jk R k`. -/
instance instNormalJkDerivedClosure {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) : (jkDerivedClosure R k).Normal :=
  Subgroup.is_normal_topologicalClosure (commutator (Jk R k))

/-- `jkDerivedClosure R k` is closed in `Jk R k`. -/
theorem isClosed_jkDerivedClosure {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) :
    IsClosed (jkDerivedClosure R k : Set (Jk R k)) :=
  Subgroup.isClosed_topologicalClosure (commutator (Jk R k))

/-- Every algebraic commutator element in `commutator (Jk R k)` lies in `jkDerivedClosure R k`. -/
theorem commutator_le_jkDerivedClosure {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) :
    commutator (Jk R k) ≤ jkDerivedClosure R k :=
  Subgroup.le_topologicalClosure (commutator (Jk R k))

/-- The topological abelianization `H_1(\mathcal{J}_k(R)) = \mathcal{J}_k(R) /
[\mathcal{J}_k(R), \mathcal{J}_k(R)]` of `Jk R k`. -/
abbrev JenningsAbelianization (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) : Type _ :=
  TopologicalAbelianization (Jk R k)

/-- The canonical surjective quotient homomorphism `\pi : \mathcal{J}_k(R) →* H_1(\mathcal{J}_k(R))`
onto the topological abelianization. -/
noncomputable def jenningsAbelianizationMk (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) : Jk R k →* JenningsAbelianization R k :=
  QuotientGroup.mk' (jkDerivedClosure R k)

/-- `jenningsAbelianizationMk R k` is surjective. -/
theorem jenningsAbelianizationMk_surjective (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) :
    Function.Surjective (jenningsAbelianizationMk R k) :=
  QuotientGroup.mk'_surjective (jkDerivedClosure R k)

/-- The kernel of `jenningsAbelianizationMk R k` is `jkDerivedClosure R k`. -/
@[simp]
theorem ker_jenningsAbelianizationMk (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) :
    (jenningsAbelianizationMk R k).ker = jkDerivedClosure R k :=
  QuotientGroup.ker_mk' (jkDerivedClosure R k)

/-- An element `f : Jk R k` maps to `1` in `JenningsAbelianization R k` if and only if
`f ∈ jkDerivedClosure R k`. -/
@[simp, grind =]
theorem jenningsAbelianizationMk_eq_one_iff {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k : ℕ} {f : Jk R k} :
    jenningsAbelianizationMk R k f = 1 ↔ f ∈ jkDerivedClosure R k := by
  rw [← MonoidHom.mem_ker, ker_jenningsAbelianizationMk]

/-- Two elements `f, g : Jk R k` map to the same class in `JenningsAbelianization R k` if and only
if `f⁻¹ * g ∈ jkDerivedClosure R k`. -/
theorem jenningsAbelianizationMk_eq_iff {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k : ℕ} {f g : Jk R k} :
    jenningsAbelianizationMk R k f = jenningsAbelianizationMk R k g ↔
      f⁻¹ * g ∈ jkDerivedClosure R k :=
  QuotientGroup.eq

/-- Every commutator `⁅f, g⁆` in `Jk R k` maps to `1` under `jenningsAbelianizationMk R k`. -/
theorem jenningsAbelianizationMk_commutator {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k : ℕ} (f g : Jk R k) :
    jenningsAbelianizationMk R k ⁅f, g⁆ = 1 := by
  rw [jenningsAbelianizationMk_eq_one_iff]
  exact commutator_le_jkDerivedClosure k
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top f) (Subgroup.mem_top g))

/-! ### Section 2.2: Filtration-closure criterion and parity commutator lemmas -/

/-- Membership in `jkNormalSubgroup R k l` is equivalent to membership of the underlying power
series in `jenningsSubgroup R l`. -/
@[simp, grind =]
theorem mem_jkNormalSubgroup_iff {R : Type*} [CommRing R] {k l : ℕ} {f : Jk R k} :
    f ∈ jkNormalSubgroup R k l ↔ f.1 ∈ jenningsSubgroup R l :=
  Iff.rfl

/-- Recursive approximation inside `jkDerivedClosure R k`: if for every `l ≥ c` and `α ∈ R` there
exists an element of `jkDerivedClosure R k` of level at least `l` with degree-`l` coefficient `α`,
then the entire normal subgroup `jkNormalSubgroup R k c` (`\mathcal{J}_c(R)`) is contained in
`jkDerivedClosure R k`. -/
theorem jkNormalSubgroup_le_jkDerivedClosure_of_exists_coeff {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {k c : ℕ} (hk : 2 ≤ k) (hkc : k ≤ c)
    (hex : ∀ l, c ≤ l → ∀ α : R, ∃ h ∈ jkDerivedClosure R k,
      h.1 ∈ jenningsSubgroup R l ∧ coeff l h.1.val = α) :
    jkNormalSubgroup R k c ≤ jkDerivedClosure R k := by
  classical
  intro f hf
  rw [mem_jkNormalSubgroup_iff] at hf
  have happrox : ∀ n : ℕ, ∃ g ∈ jkDerivedClosure R k,
      g.1 ∈ jenningsSubgroup R c ∧ ∀ i < n, coeff i g.1.val = coeff i f.1.val := by
    intro n
    induction n with
    | zero =>
      exact ⟨1, (jkDerivedClosure R k).one_mem, (jenningsSubgroup R c).one_mem,
        fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨g, hg_mem, hg_c, hg_eq⟩ := ih
      by_cases hmc : m < c
      · refine ⟨g, hg_mem, hg_c, fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
        · exact hg_eq i him
        · rcases eq_or_ne i 0 with rfl | hi0
          · simp
          rcases eq_or_ne i 1 with rfl | hi1
          · simp
          rw [mem_jenningsSubgroup_iff_coeff.mp hg_c i (by omega) hmc,
            mem_jenningsSubgroup_iff_coeff.mp hf i (by omega) hmc]
      · have hcm : c ≤ m := not_lt.mp hmc
        have hm2 : 2 ≤ m := (hk.trans hkc).trans hcm
        have hc2 : 2 ≤ c := hk.trans hkc
        obtain ⟨u, hu_mem, hu_m, hu_coeff⟩ := hex m hcm (coeff m f.1.val - coeff m g.1.val)
        refine ⟨g * u, (jkDerivedClosure R k).mul_mem hg_mem hu_mem,
          (jenningsSubgroup R c).mul_mem hg_c (jenningsSubgroup_antitone hcm hu_m),
          fun i hi ↦ ?_⟩
        have hmul := coeff_mul_of_lt_add_sub_one hc2 hm2 hg_c hu_m (i := i) (by omega)
        change coeff i (g.1 * u.1).val = coeff i f.1.val
        rw [hmul]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
        · rcases eq_or_ne i 0 with rfl | hi0
          · simp
          rcases eq_or_ne i 1 with rfl | hi1
          · simp
          rw [mem_jenningsSubgroup_iff_coeff.mp hu_m i (by omega) him,
            coeff_X, ite_eq_right hi1, hg_eq i him, add_zero, sub_zero]
        · rw [hu_coeff, coeff_X, ite_eq_right (by omega)]
          ring
  have htend : Filter.Tendsto (fun n : ℕ ↦ (happrox n).choose) Filter.atTop (nhds f) := by
    rw [Topology.IsInducing.tendsto_nhds_iff ⟨rfl⟩, isInducing_val.tendsto_nhds_iff,
      PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    refine tendsto_atTop_of_eventually_const (i₀ := d + 1) fun n hn ↦ ?_
    exact (happrox n).choose_spec.2.2 d (by omega)
  exact (isClosed_jkDerivedClosure k).mem_of_tendsto htend
    (Filter.Eventually.of_forall fun n ↦ (happrox n).choose_spec.1)

/-- Equivalence between containment of all elementary series `X + α X^l` (`l ≥ c`) in
`jkDerivedClosure R k` and existence of arbitrary elements `X + α X^l + ⋯` (`l ≥ c`) in
`jkDerivedClosure R k`. -/
theorem forall_jkElem_mem_jkDerivedClosure_iff {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k c : ℕ} (hk : 2 ≤ k) (hkc : k ≤ c) :
    (∀ (l : ℕ) (hl : c ≤ l) (α : R), jkElem R hk l (hkc.trans hl) α ∈ jkDerivedClosure R k) ↔
      ∀ (l : ℕ), c ≤ l → ∀ α : R, ∃ h ∈ jkDerivedClosure R k,
        h.1 ∈ jenningsSubgroup R l ∧ coeff l h.1.val = α := by
  constructor
  · intro h l hl α
    refine ⟨jkElem R hk l (hkc.trans hl) α, h l hl α,
      jkElem_mem_jenningsSubgroup hk (hkc.trans hl) le_rfl α, ?_⟩
    exact coeff_jenningsElem_self l ((hk.trans hkc).trans hl) α
  · intro hex l hl α
    apply jkNormalSubgroup_le_jkDerivedClosure_of_exists_coeff hk hkc hex
    rw [mem_jkNormalSubgroup_iff]
    exact jkElem_mem_jenningsSubgroup hk (hkc.trans hl) hl α

/-- Commutator expansion of `⁅jkElem (l + 1) α, jkElem l 1⁆`: modulo `X ^ (3 * l)`, it equals
`X + α X^{2l} + C(l + 1, l) α X^{3l - 1}`. -/
theorem X_pow_dvd_commutator_jkElem_succ {R : Type*} [CommRing R] {k l : ℕ} (hk : 2 ≤ k)
    (hkl : k ≤ l) (α : R) :
    X ^ (3 * l) ∣ (⁅jkElem R hk (l + 1) (by omega) α, jkElem R hk l hkl 1⁆).1.val -
      (X + C α * X ^ (2 * l) + C (commutatorConst (l + 1) l • α) * X ^ (3 * l - 1)) := by
  have hl2 : 2 ≤ l := hk.trans hkl
  have h := X_pow_dvd_commutator_jenningsElem (R := R) (m := l + 1) (n := l)
    (by omega) hl2 (by omega) α 1
  have hexp1 : l + 1 + 2 * (l - 1) + 1 = 3 * l := by omega
  have hexp2 : l + 1 + l - 1 = 2 * l := by omega
  have hexp3 : l + 1 + 2 * (l - 1) = 3 * l - 1 := by omega
  have hc1 : (((l + 1 : ℕ) : ℤ) - (l : ℤ)) • (α * 1) = α := by
    have hsub : ((l + 1 : ℕ) : ℤ) - (l : ℤ) = 1 := by omega
    rw [hsub, one_smul, mul_one]
  have hc2 : commutatorConst (l + 1) l • (α * (1 : R) ^ 2) = commutatorConst (l + 1) l • α := by
    rw [one_pow, mul_one]
  change X ^ (3 * l) ∣
    ⁅jenningsElem R (l + 1) (by omega) α, jenningsElem R l hl2 1⁆.val - _
  rwa [hexp1, hexp2, hexp3, hc1, hc2] at h

/-- Commutator expansion of `⁅jkElem (l + 2) α, jkElem l 1⁆`: modulo `X ^ (3 * l + 1)`, it equals
`X + 2 α X^{2l + 1} + C(l + 2, l) α X^{3l}`. -/
theorem X_pow_dvd_commutator_jkElem_add_two {R : Type*} [CommRing R] {k l : ℕ} (hk : 2 ≤ k)
    (hkl : k ≤ l) (α : R) :
    X ^ (3 * l + 1) ∣ (⁅jkElem R hk (l + 2) (by omega) α, jkElem R hk l hkl 1⁆).1.val -
      (X + C ((2 : ℤ) • α) * X ^ (2 * l + 1) +
        C (commutatorConst (l + 2) l • α) * X ^ (3 * l)) := by
  have hl2 : 2 ≤ l := hk.trans hkl
  have h := X_pow_dvd_commutator_jenningsElem (R := R) (m := l + 2) (n := l)
    (by omega) hl2 (by omega) α 1
  have hexp1 : l + 2 + 2 * (l - 1) + 1 = 3 * l + 1 := by omega
  have hexp2 : l + 2 + l - 1 = 2 * l + 1 := by omega
  have hexp3 : l + 2 + 2 * (l - 1) = 3 * l := by omega
  have hc1 : (((l + 2 : ℕ) : ℤ) - (l : ℤ)) • (α * 1) = (2 : ℤ) • α := by
    have hsub : ((l + 2 : ℕ) : ℤ) - (l : ℤ) = 2 := by omega
    rw [hsub, mul_one]
  have hc2 : commutatorConst (l + 2) l • (α * (1 : R) ^ 2) = commutatorConst (l + 2) l • α := by
    rw [one_pow, mul_one]
  change X ^ (3 * l + 1) ∣
    ⁅jenningsElem R (l + 2) (by omega) α, jenningsElem R l hl2 1⁆.val - _
  rwa [hexp1, hexp2, hexp3, hc1, hc2] at h

/-- Helper extracting membership in `jenningsSubgroup R m` and degree-`m` coefficient from a
congruence `X ^ N ∣ f.val - (X + C α * X ^ m + C β * X ^ r)` with `2 ≤ m`, `m < r`, `m < N`. -/
private theorem mem_and_coeff_of_X_pow_dvd_two_terms {R : Type*} [CommRing R]
    {f : JenningsGroup R} {m r N : ℕ} {α β : R}
    (hdvd : X ^ N ∣ f.val - (X + C α * X ^ m + C β * X ^ r))
    (hm : 2 ≤ m) (hmr : m < r) (hmN : m < N) :
    f ∈ jenningsSubgroup R m ∧ coeff m f.val = α := by
  refine ⟨?_, ?_⟩
  · rw [mem_jenningsSubgroup_iff_X_pow_dvd]
    have hd1 : X ^ m ∣ f.val - (X + C α * X ^ m + C β * X ^ r) :=
      (pow_dvd_pow X hmN.le).trans hdvd
    have hd2 : X ^ m ∣ C α * X ^ m + C β * X ^ r :=
      dvd_add (dvd_mul_left _ _) ((pow_dvd_pow X hmr.le).mul_left _)
    exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
  · have h0 := X_pow_dvd_iff.mp hdvd m hmN
    rw [map_sub, map_add, map_add, coeff_X, ite_eq_right (by omega), coeff_C_mul,
      coeff_X_pow_self, mul_one, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega),
      mul_zero, zero_add, add_zero, sub_eq_zero] at h0
    exact h0

/-- Even-degree commutator realization: for `2 ≤ k`, `k ≤ l`, and `α ∈ R`, there exists an element
in the algebraic commutator subgroup `commutator (Jk R k)` of level at least `2 * l` whose
degree-`2 * l` coefficient is `α`. -/
theorem exists_commutator_coeff_two_mul {R : Type*} [CommRing R] {k l : ℕ} (hk : 2 ≤ k)
    (hkl : k ≤ l) (α : R) :
    ∃ h ∈ commutator (Jk R k), h.1 ∈ jenningsSubgroup R (2 * l) ∧ coeff (2 * l) h.1.val = α := by
  have hl2 : 2 ≤ l := hk.trans hkl
  set h := ⁅jkElem R hk (l + 1) (by omega) α, jkElem R hk l hkl 1⁆
  have hmem : h ∈ commutator (Jk R k) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact ⟨h, hmem, mem_and_coeff_of_X_pow_dvd_two_terms
    (X_pow_dvd_commutator_jkElem_succ hk hkl α) (by omega) (by omega) (by omega)⟩

/-- Topological closure corollary of even-degree commutator realization. -/
theorem exists_jkDerivedClosure_coeff_two_mul {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) (α : R) :
    ∃ h ∈ jkDerivedClosure R k, h.1 ∈ jenningsSubgroup R (2 * l) ∧ coeff (2 * l) h.1.val = α := by
  obtain ⟨h, hh, hlvl, hc⟩ := exists_commutator_coeff_two_mul hk hkl α
  exact ⟨h, commutator_le_jkDerivedClosure k hh, hlvl, hc⟩

/-- Odd-multiple cancellation in an arbitrary subgroup containing `commutator (Jk R k)`: if an odd
integer multiple `n • α` appears as the degree-`2l + 1` leading coefficient of an element in `S`,
then `α` itself appears as the degree-`2l + 1` leading coefficient of an element in `S`. -/
private theorem exists_subgroup_coeff_two_mul_add_one_of_odd {R : Type*} [CommRing R]
    {k l : ℕ} {S : Subgroup (Jk R k)} (hcomm : commutator (Jk R k) ≤ S) (hk : 2 ≤ k)
    (hkl : k ≤ l) {α : R} {n : ℤ} (hn : Odd n)
    (h₁ : ∃ g ∈ S, g.1 ∈ jenningsSubgroup R (2 * l + 1) ∧ coeff (2 * l + 1) g.1.val = n • α) :
    ∃ g ∈ S, g.1 ∈ jenningsSubgroup R (2 * l + 1) ∧ coeff (2 * l + 1) g.1.val = α := by
  obtain ⟨g₁, hg₁S, hg₁_lvl, hg₁_c⟩ := h₁
  obtain ⟨m, rfl⟩ := hn
  have hl2 : 2 ≤ l := hk.trans hkl
  set u := ⁅jkElem R hk (l + 2) (by omega) α, jkElem R hk l hkl 1⁆
  have huS : u ∈ S :=
    hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have hu_dvd := X_pow_dvd_commutator_jkElem_add_two hk hkl α
  obtain ⟨hu_lvl, hu_c⟩ :=
    mem_and_coeff_of_X_pow_dvd_two_terms hu_dvd (by omega) (by omega) (by omega)
  set w := u ^ (-m)
  have hwS : w ∈ S := S.zpow_mem huS (-m)
  have hw_zpow := X_pow_dvd_zpow_val_sub (by omega : 2 ≤ 2 * l + 1) hu_lvl (-m)
  have hw_lvl : w.1 ∈ jenningsSubgroup R (2 * l + 1) := (jenningsSubgroup R (2 * l + 1)).zpow_mem
    hu_lvl (-m)
  refine ⟨g₁ * w, S.mul_mem hg₁S hwS, (jenningsSubgroup R (2 * l + 1)).mul_mem hg₁_lvl hw_lvl, ?_⟩
  change coeff (2 * l + 1) (g₁.1 * w.1).val = α
  rw [coeff_mul_of_lt_add_sub_one (by omega) (by omega) hg₁_lvl hw_lvl (i := 2 * l + 1) (by omega)]
  have hw_c : coeff (2 * l + 1) w.1.val = (-m) • ((2 : ℤ) • α) := by
    have h0 := X_pow_dvd_iff.mp hw_zpow (2 * l + 1) (by omega)
    change coeff (2 * l + 1) ((u.1 ^ (-m)).val - ((-m) • u.1.val - (-m - 1) • X)) = 0 at h0
    rw [map_sub, map_sub, map_zsmul, map_zsmul, coeff_X, ite_eq_right (by omega),
      smul_zero, sub_zero, sub_eq_zero, hu_c] at h0
    exact h0
  rw [hg₁_c, hw_c, coeff_X, ite_eq_right (by omega), sub_zero, smul_smul]
  have hring : (2 * m + 1 : ℤ) • α + (-m * 2) • α = (1 : ℤ) • α := by
    rw [← add_smul]
    congr 1
    ring
  rw [hring, one_smul]

/-- Algebraic odd-multiple reduction in `commutator (Jk R k)`: if `n` is odd and `n • α` occurs at
degree `2 * l + 1` in `commutator (Jk R k)`, then `α` occurs at degree `2 * l + 1` in
`commutator (Jk R k)`. -/
theorem exists_commutator_coeff_two_mul_add_one_of_odd {R : Type*} [CommRing R] {k l : ℕ}
    (hk : 2 ≤ k) (hkl : k ≤ l) {α : R} {n : ℤ} (hn : Odd n)
    (h₁ : ∃ g ∈ commutator (Jk R k),
      g.1 ∈ jenningsSubgroup R (2 * l + 1) ∧ coeff (2 * l + 1) g.1.val = n • α) :
    ∃ g ∈ commutator (Jk R k),
      g.1 ∈ jenningsSubgroup R (2 * l + 1) ∧ coeff (2 * l + 1) g.1.val = α :=
  exists_subgroup_coeff_two_mul_add_one_of_odd le_rfl hk hkl hn h₁

/-- Topological odd-multiple reduction in `jkDerivedClosure R k`: if `n` is odd and `n • α` occurs
at degree `2 * l + 1` in `jkDerivedClosure R k`, then `α` occurs at degree `2 * l + 1` in
`jkDerivedClosure R k`. -/
theorem exists_jkDerivedClosure_coeff_two_mul_add_one_of_odd {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) {α : R}
    {n : ℤ} (hn : Odd n)
    (h₁ : ∃ g ∈ jkDerivedClosure R k,
      g.1 ∈ jenningsSubgroup R (2 * l + 1) ∧ coeff (2 * l + 1) g.1.val = n • α) :
    ∃ g ∈ jkDerivedClosure R k,
      g.1 ∈ jenningsSubgroup R (2 * l + 1) ∧ coeff (2 * l + 1) g.1.val = α :=
  exists_subgroup_coeff_two_mul_add_one_of_odd (commutator_le_jkDerivedClosure k) hk hkl hn h₁

/-- Odd-degree commutator realization when `2` is invertible in `R`: for `2 ≤ k`, `k ≤ l`, and
`α ∈ R`, there exists `h ∈ commutator (Jk R k)` of level at least `2 * l + 1` with
degree-`2 * l + 1` coefficient `α`. -/
theorem exists_commutator_coeff_two_mul_add_one_of_isUnit_two {R : Type*} [CommRing R]
    (h2 : IsUnit (2 : R)) {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) (α : R) :
    ∃ h ∈ commutator (Jk R k),
      h.1 ∈ jenningsSubgroup R (2 * l + 1) ∧ coeff (2 * l + 1) h.1.val = α := by
  have hl2 : 2 ≤ l := hk.trans hkl
  let inv2 : R := ↑(h2.unit⁻¹)
  have hinv2 : (2 : R) * inv2 = 1 := h2.mul_val_inv
  set h := ⁅jkElem R hk (l + 2) (by omega) inv2, jkElem R hk l hkl α⁆
  have hmem : h ∈ commutator (Jk R k) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hdvd := X_pow_dvd_commutator_jenningsElem (R := R) (m := l + 2) (n := l)
    (by omega) hl2 (by omega) inv2 α
  have hexp1 : l + 2 + 2 * (l - 1) + 1 = 3 * l + 1 := by omega
  have hexp2 : l + 2 + l - 1 = 2 * l + 1 := by omega
  have hexp3 : l + 2 + 2 * (l - 1) = 3 * l := by omega
  have hc1 : (((l + 2 : ℕ) : ℤ) - (l : ℤ)) • (inv2 * α) = α := by
    have hsub : ((l + 2 : ℕ) : ℤ) - (l : ℤ) = 2 := by omega
    rw [hsub, two_zsmul]
    linear_combination α * hinv2
  rw [hexp1, hexp2, hexp3, hc1] at hdvd
  exact ⟨h, hmem, mem_and_coeff_of_X_pow_dvd_two_terms hdvd (by omega) (by omega) (by omega)⟩

/-- When `2` is invertible in a commutative topological ring `R` and `2 ≤ k`, the subgroup
`\mathcal{J}_{2k}(R)` is contained in `jkDerivedClosure R k`. -/
theorem jkNormalSubgroup_two_mul_le_jkDerivedClosure_of_isUnit_two {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (h2 : IsUnit (2 : R)) {k : ℕ} (hk : 2 ≤ k) :
    jkNormalSubgroup R k (2 * k) ≤ jkDerivedClosure R k := by
  refine jkNormalSubgroup_le_jkDerivedClosure_of_exists_coeff hk (by omega) fun l hl α ↦ ?_
  rcases Nat.even_or_odd l with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega] at hl ⊢
    exact exists_jkDerivedClosure_coeff_two_mul hk (l := m) (by omega) α
  · obtain ⟨h, hh, hlvl, hc⟩ :=
      exists_commutator_coeff_two_mul_add_one_of_isUnit_two h2 hk (l := m) (by omega) α
    exact ⟨h, commutator_le_jkDerivedClosure k hh, hlvl, hc⟩

/-- When `R` is a `T_1` topological commutative ring in which `2` is a unit (`IsUnit (2 : R)` —
for example any topological domain with `2 ∈ Rˣ`) and `2 ≤ k`, the closed commutator subgroup
`[\mathcal{J}_k(R), \mathcal{J}_k(R)]` equals `\mathcal{J}_{2k}(R)`. -/
theorem jkDerivedClosure_eq_two_mul_of_isUnit_two {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T1Space R] (h2 : IsUnit (2 : R)) {k : ℕ} (hk : 2 ≤ k) :
    jkDerivedClosure R k = jkNormalSubgroup R k (2 * k) :=
  le_antisymm (topologicalClosure_commutator_jk_le hk)
    (jkNormalSubgroup_two_mul_le_jkDerivedClosure_of_isUnit_two h2 hk)

/-! ### Second-order commutator manufacture, parity of `C(m, n)`, and `k`-useful pairs -/

/-- Helper computing `(u ^ z).val` modulo `X ^ N` when `X ^ N ∣ u.val - (X + C β * X ^ d)` and
`N ≤ 2 * d - 1`. -/
private theorem X_pow_dvd_zpow_of_X_pow_dvd_single {R : Type*} [CommRing R]
    {u : JenningsGroup R} {d N : ℕ} {β : R}
    (hdvd : X ^ N ∣ u.val - (X + C β * X ^ d))
    (hd : 2 ≤ d) (hdN : d ≤ N) (hN : N ≤ 2 * d - 1) (z : ℤ) :
    X ^ N ∣ (u ^ z).val - (X + C (z • β) * X ^ d) := by
  have hu_lvl : (d : ℕ∞) ≤ level u := by
    rw [le_level_iff_X_pow_dvd]
    have hd1 : X ^ d ∣ u.val - (X + C β * X ^ d) := (pow_dvd_pow X hdN).trans hdvd
    have hd2 : X ^ d ∣ C β * X ^ d := dvd_mul_left _ _
    exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
  have hzpow := (pow_dvd_pow X hN).trans (X_pow_dvd_zpow_val_sub hd hu_lvl z)
  obtain ⟨q, hq⟩ := hdvd
  have hzu : z • (u.val - (X + C β * X ^ d)) = X ^ N * (z • q) := by
    rw [hq, mul_smul_comm]
  have hdvd_z : X ^ N ∣ z • (u.val - (X + C β * X ^ d)) := ⟨z • q, hzu⟩
  refine (dvd_add hzpow hdvd_z).trans ⟨1, ?_⟩
  have hC : z • (C β * (X : R⟦X⟧) ^ d) = C (z • β) * X ^ d := by
    rw [zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]
    ring
  rw [mul_one, smul_sub, smul_add, hC, sub_smul, one_smul]
  abel

/-- Manufacture of second-order commutator elements: for any commutative ring `R` (and in
particular any torsion-free domain), `2 ≤ k`, `k ≤ n`, `n + 2 < m`, and `α ∈ R`, there exists an
algebraic commutator product `h ∈ commutator (Jk R k)` of level at least `m + 2 * (n - 1)` whose
degree-`m + 2 * (n - 1)` coefficient is `commutatorConst m n • α`. -/
theorem exists_commutator_coeff_commutatorConst {R : Type*} [CommRing R] {k m n : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hnm : n + 2 < m) (α : R) :
    ∃ h ∈ commutator (Jk R k),
      h.1 ∈ jenningsSubgroup R (m + 2 * (n - 1)) ∧
        coeff (m + 2 * (n - 1)) h.1.val = commutatorConst m n • α := by
  have hn2 : 2 ≤ n := hk.trans hkn
  have hm2 : 2 ≤ m := by omega
  set d := m + n - 1
  set L := m + 2 * (n - 1)
  set N := L + 1
  set g₀ := ⁅jkElem R hk m (by omega) α, jkElem R hk n hkn 1⁆
  have hg₀_mem : g₀ ∈ commutator (Jk R k) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hg₀_dvd : X ^ N ∣ g₀.1.val -
      (X + C (((m : ℤ) - (n : ℤ)) • α) * X ^ d + C (commutatorConst m n • α) * X ^ L) := by
    have h := X_pow_dvd_commutator_jenningsElem hm2 hn2 (by omega) α 1
    change X ^ N ∣ ⁅jenningsElem R m hm2 α, jenningsElem R n hn2 1⁆.val - _
    simpa only [mul_one, one_pow, N, L, d] using h
  have hg₀_lvl : g₀.1 ∈ jenningsSubgroup R d :=
    (mem_and_coeff_of_X_pow_dvd_two_terms hg₀_dvd (by omega) (by omega) (by omega)).1
  have hw_ex : ∃ w ∈ commutator (Jk R k),
      X ^ N ∣ w.1.val - (X + C (-(((m : ℤ) - (n : ℤ)) • α)) * X ^ d) := by
    rcases Nat.even_or_odd d with ⟨l, hl⟩ | ⟨l, hl⟩
    · have hl_eq : 2 * l = d := by omega
      have hkl : k ≤ l := by omega
      set u := ⁅jkElem R hk (l + 1) (by omega) α, jkElem R hk l hkl 1⁆
      have hu_mem : u ∈ commutator (Jk R k) :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      have hu_dvd1 := (pow_dvd_pow X (by omega : N ≤ 3 * l)).trans
        (X_pow_dvd_commutator_jkElem_succ hk hkl α)
      have hu_dvd2 : X ^ N ∣ C (commutatorConst (l + 1) l • α) * X ^ (3 * l - 1) :=
        (pow_dvd_pow X (by omega : N ≤ 3 * l - 1)).mul_left _
      have hu_dvd : X ^ N ∣ u.1.val - (X + C α * X ^ d) := by
        rw [← hl_eq]
        exact (dvd_add hu_dvd1 hu_dvd2).trans ⟨1, by ring⟩
      set z : ℤ := -((m : ℤ) - (n : ℤ))
      refine ⟨u ^ z, (commutator (Jk R k)).zpow_mem hu_mem z, ?_⟩
      have hz_eq : z • α = -(((m : ℤ) - (n : ℤ)) • α) := neg_smul _ _
      rw [← hz_eq]
      exact X_pow_dvd_zpow_of_X_pow_dvd_single hu_dvd (by omega) (by omega) (by omega) z
    · have hkl : k ≤ l := by omega
      have hmn_even : Even ((m : ℤ) - (n : ℤ)) := by
        refine Int.even_iff.mpr ?_
        omega
      obtain ⟨q, hq⟩ := hmn_even
      set u := ⁅jkElem R hk (l + 2) (by omega) α, jkElem R hk l hkl 1⁆
      have hu_mem : u ∈ commutator (Jk R k) :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      have hu_dvd1 := (pow_dvd_pow X (by omega : N ≤ 3 * l + 1)).trans
        (X_pow_dvd_commutator_jkElem_add_two hk hkl α)
      have hu_dvd2 : X ^ N ∣ C (commutatorConst (l + 2) l • α) * X ^ (3 * l) :=
        (pow_dvd_pow X (by omega : N ≤ 3 * l)).mul_left _
      have hu_dvd : X ^ N ∣ u.1.val - (X + C ((2 : ℤ) • α) * X ^ d) := by
        rw [hl]
        exact (dvd_add hu_dvd1 hu_dvd2).trans ⟨1, by ring⟩
      refine ⟨u ^ (-q), (commutator (Jk R k)).zpow_mem hu_mem (-q), ?_⟩
      have hq_eq : (-q) • ((2 : ℤ) • α) = -(((m : ℤ) - (n : ℤ)) • α) := by
        rw [smul_smul, ← neg_smul]
        congr 1
        omega
      rw [← hq_eq]
      exact X_pow_dvd_zpow_of_X_pow_dvd_single hu_dvd (by omega) (by omega) (by omega) (-q)
  obtain ⟨w, hw_mem, hw_dvd⟩ := hw_ex
  have hw_lvl : w.1 ∈ jenningsSubgroup R d := by
    rw [mem_jenningsSubgroup_iff_X_pow_dvd]
    have hd1 := (pow_dvd_pow X (by omega : d ≤ N)).trans hw_dvd
    have hd2 : X ^ d ∣ C (-(((m : ℤ) - (n : ℤ)) • α)) * X ^ d := dvd_mul_left _ _
    exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
  have hmul_dvd := (pow_dvd_pow X (by omega : N ≤ d + d - 1)).trans
    (X_pow_dvd_mul_val_sub (by omega) (by omega) hg₀_lvl hw_lvl)
  have hprod_dvd : X ^ N ∣ (g₀ * w).1.val -
      (X + C (commutatorConst m n • α) * X ^ L + C (0 : R) * X ^ N) := by
    change X ^ N ∣ (g₀.1 * w.1).val - _
    refine (dvd_add hmul_dvd (dvd_add hg₀_dvd hw_dvd)).trans ⟨1, ?_⟩
    rw [map_neg, map_zero, zero_mul, add_zero]
    ring
  exact ⟨g₀ * w, (commutator (Jk R k)).mul_mem hg₀_mem hw_mem,
    mem_and_coeff_of_X_pow_dvd_two_terms hprod_dvd (by omega) (by omega) (by omega)⟩

/-- Topological closure corollary of `exists_commutator_coeff_commutatorConst`. -/
theorem exists_jkDerivedClosure_coeff_commutatorConst {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {k m n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hnm : n + 2 < m) (α : R) :
    ∃ h ∈ jkDerivedClosure R k,
      h.1 ∈ jenningsSubgroup R (m + 2 * (n - 1)) ∧
        coeff (m + 2 * (n - 1)) h.1.val = commutatorConst m n • α := by
  obtain ⟨h, hh, hlvl, hc⟩ := exists_commutator_coeff_commutatorConst hk hkn hnm α
  exact ⟨h, commutator_le_jkDerivedClosure k hh, hlvl, hc⟩

/-- Parity of `(m.choose 2 : ℤ)` in terms of `m % 4`. -/
theorem choose_two_emod_two (m : ℕ) :
    (m.choose 2 : ℤ) % 2 = if m % 4 = 2 ∨ m % 4 = 3 then 1 else 0 := by
  rw [Nat.choose_two_right]
  obtain ⟨q, hm_eq⟩ : ∃ q, m = 4 * q + m % 4 := ⟨m / 4, (Nat.div_add_mod m 4).symm⟩
  set r := m % 4
  have hr : r < 4 := Nat.mod_lt m (by decide)
  rw [hm_eq]
  interval_cases r
  · have hdiv : 4 * q * (4 * q - 1) / 2 = 2 * (q * (4 * q - 1)) := by
      rw [show 4 * q * (4 * q - 1) = 2 * (2 * (q * (4 * q - 1))) by ring,
        Nat.mul_div_right _ (by decide)]
    rw [Nat.add_zero, hdiv, Int.natCast_mul]
    set K : ℤ := ↑(q * (4 * q - 1)); clear_value K
    omega
  · have hdiv : (4 * q + 1) * (4 * q) / 2 = 2 * ((4 * q + 1) * q) := by
      rw [show (4 * q + 1) * (4 * q) = 2 * (2 * ((4 * q + 1) * q)) by ring,
        Nat.mul_div_right _ (by decide)]
    rw [show 4 * q + 1 - 1 = 4 * q by omega, hdiv, Int.natCast_mul]
    set K : ℤ := ↑((4 * q + 1) * q); clear_value K
    omega
  · have hdiv : (4 * q + 2) * (4 * q + 1) / 2 = 2 * (4 * q ^ 2 + 3 * q) + 1 := by
      rw [show (4 * q + 2) * (4 * q + 1) = 2 * (2 * (4 * q ^ 2 + 3 * q) + 1) by ring,
        Nat.mul_div_right _ (by decide)]
    rw [show 4 * q + 2 - 1 = 4 * q + 1 by omega, hdiv, Int.natCast_add, Int.natCast_mul]
    set K : ℤ := ((4 * q ^ 2 + 3 * q : ℕ) : ℤ); clear_value K
    omega
  · have hdiv : (4 * q + 3) * (4 * q + 2) / 2 = 2 * (4 * q ^ 2 + 5 * q + 1) + 1 := by
      rw [show (4 * q + 3) * (4 * q + 2) = 2 * (2 * (4 * q ^ 2 + 5 * q + 1) + 1) by ring,
        Nat.mul_div_right _ (by decide)]
    rw [show 4 * q + 3 - 1 = 4 * q + 2 by omega, hdiv, Int.natCast_add, Int.natCast_mul]
    set K : ℤ := ((4 * q ^ 2 + 5 * q + 1 : ℕ) : ℤ); clear_value K
    omega

/-- Modulo `2`, `commutatorConst m n` agrees with `(m.choose 2 : ℤ)`. -/
theorem commutatorConst_emod_two_eq_choose_two (m n : ℕ) :
    commutatorConst m n % 2 = (m.choose 2 : ℤ) % 2 := by
  rw [commutatorConst_def]
  have heven : ((m : ℤ) - (n : ℤ)) * ((m : ℤ) + (n : ℤ) - 1) % 2 = 0 := by
    rcases Int.even_or_odd ((m : ℤ) - (n : ℤ)) with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [hq, show (q + q) * ((m : ℤ) + (n : ℤ) - 1) =
        2 * (q * ((m : ℤ) + (n : ℤ) - 1)) by ring]
      omega
    · have hsum : (m : ℤ) + (n : ℤ) - 1 = 2 * (q + (n : ℤ)) := by omega
      rw [hsum, show ((m : ℤ) - (n : ℤ)) * (2 * (q + (n : ℤ))) =
        2 * (((m : ℤ) - (n : ℤ)) * (q + (n : ℤ))) by ring]
      omega
  omega

/-- Parity characterization of `commutatorConst m n`: `C(m, n) ≡ 1 (mod 2)` if and only if
`m ≡ 2 (mod 4)` or `m ≡ 3 (mod 4)`. -/
theorem commutatorConst_emod_two_eq_one_iff (m n : ℕ) :
    commutatorConst m n % 2 = 1 ↔ m % 4 = 2 ∨ m % 4 = 3 := by
  rw [commutatorConst_emod_two_eq_choose_two, choose_two_emod_two]
  split_ifs with h <;> simp [h]

/-- `Odd (commutatorConst m n)` holds if and only if `m % 4 = 2` or `m % 4 = 3`. -/
theorem odd_commutatorConst_iff (m n : ℕ) :
    Odd (commutatorConst m n) ↔ m % 4 = 2 ∨ m % 4 = 3 := by
  rw [Int.odd_iff, commutatorConst_emod_two_eq_one_iff]

/-- The degree function `\ell(m, n) = m + 2(n - 1)` on integer pairs. -/
def pairLen (m n : ℤ) : ℤ :=
  m + 2 * (n - 1)

/-- Explicit unfolding of `pairLen`. -/
@[simp, grind =]
theorem pairLen_apply (m n : ℤ) : pairLen m n = m + 2 * (n - 1) :=
  rfl

/-- Parity of `pairLen m n`: `\ell(m, n) ≡ m (mod 2)`. -/
theorem pairLen_emod_two (m n : ℤ) : pairLen m n % 2 = m % 2 := by
  rw [pairLen_apply]
  omega

/-- Invariance of `pairLen` under the shift `(m, n) ↦ (m - 2, n + 1)`. -/
theorem pairLen_sub_two_add_one (m n : ℤ) : pairLen (m - 2) (n + 1) = pairLen m n := by
  simp only [pairLen_apply]
  ring

/-- Shifting `(m, n) ↦ (m - 2, n + 1)` for `2 ≤ m` flips the parity of `commutatorConst`. -/
theorem commutatorConst_sub_two_emod_two {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    commutatorConst (m - 2) (n + 1) % 2 = 1 - commutatorConst m n % 2 := by
  rw [commutatorConst_emod_two_eq_choose_two, commutatorConst_emod_two_eq_choose_two,
    choose_two_emod_two, choose_two_emod_two]
  split_ifs <;> omega

/-- A pair `(m, n) ∈ ℤ × ℤ` is useful if `n + 2 < m` and `m` is odd (`m % 2 = 1`). -/
def IsUsefulPair (m n : ℤ) : Prop :=
  n + 2 < m ∧ m % 2 = 1

/-- Explicit characterization of `IsUsefulPair`. -/
@[simp, grind =]
theorem isUsefulPair_iff {m n : ℤ} : IsUsefulPair m n ↔ n + 2 < m ∧ m % 2 = 1 :=
  Iff.rfl

/-- Given `k`, a pair `(m, n) ∈ ℤ × ℤ` is `k`-useful if it is useful and `k ≤ n`. -/
def IsKUsefulPair (k m n : ℤ) : Prop :=
  IsUsefulPair m n ∧ k ≤ n

/-- Explicit characterization of `IsKUsefulPair`. -/
@[simp, grind =]
theorem isKUsefulPair_iff {k m n : ℤ} : IsKUsefulPair k m n ↔ IsUsefulPair m n ∧ k ≤ n :=
  Iff.rfl

/-- Useful-pair decomposition for `l ≡ 0 (mod 3)` and `l ≡ 1 (mod 4)`. -/
theorem exists_usefulPair_mod_three_zero_mod_four_one {l : ℤ}
    (h3 : l % 3 = 0) (h4 : l % 4 = 1) :
    ∃ n : ℤ, n % 4 = 2 ∧ l = pairLen (n + 5) n ∧ IsUsefulPair (n + 5) n := by
  refine ⟨4 * ((l - 9) / 12) + 2, by omega, ?_, ?_⟩
  · rw [pairLen_apply]; omega
  · rw [isUsefulPair_iff]; omega

/-- Useful-pair decomposition for `l ≡ 0 (mod 3)` and `l ≡ 3 (mod 4)`. -/
theorem exists_usefulPair_mod_three_zero_mod_four_three {l : ℤ}
    (h3 : l % 3 = 0) (h4 : l % 4 = 3) :
    ∃ n : ℤ, n % 4 = 3 ∧ l = pairLen (n + 8) n ∧ IsUsefulPair (n + 8) n := by
  refine ⟨4 * ((l - 3) / 12 - 1) + 3, by omega, ?_, ?_⟩
  · rw [pairLen_apply]; omega
  · rw [isUsefulPair_iff]; omega

/-- Useful-pair decomposition for odd `l ≡ 1 (mod 3)`. -/
theorem exists_usefulPair_mod_three_one {l : ℤ} (h2 : l % 2 = 1) (h3 : l % 3 = 1) :
    ∃ n : ℤ, n % 2 = 1 ∧ l = pairLen (n + 6) n ∧ IsUsefulPair (n + 6) n := by
  refine ⟨(l - 1) / 3 - 1, by omega, ?_, ?_⟩
  · rw [pairLen_apply]; omega
  · rw [isUsefulPair_iff]; omega

/-- Useful-pair decomposition for odd `l ≡ 2 (mod 3)`. -/
theorem exists_usefulPair_mod_three_two {l : ℤ} (h2 : l % 2 = 1) (h3 : l % 3 = 2) :
    ∃ n : ℤ, n % 2 = 0 ∧ l = pairLen (n + 7) n ∧ IsUsefulPair (n + 7) n := by
  refine ⟨(l - 2) / 3 - 1, by omega, ?_, ?_⟩
  · rw [pairLen_apply]; omega
  · rw [isUsefulPair_iff]; omega

/-- Existence of a `k`-useful pair with odd `commutatorConst` for every odd `l ≥ 3 * k + 5`. -/
theorem exists_isKUsefulPair_odd_commutatorConst_of_le {k : ℕ} (hk : 2 ≤ k) {l : ℤ}
    (hl_odd : l % 2 = 1) (hl_ge : 3 * (k : ℤ) + 5 ≤ l) :
    ∃ m n : ℤ, IsKUsefulPair (k : ℤ) m n ∧ l = pairLen m n ∧
      commutatorConst m.toNat n.toNat % 2 = 1 := by
  have hmod3 : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
  rcases hmod3 with h3 | h3 | h3
  · have hmod4 : l % 4 = 1 ∨ l % 4 = 3 := by omega
    rcases hmod4 with h4 | h4
    · obtain ⟨n, hn4, hl_eq, huse⟩ := exists_usefulPair_mod_three_zero_mod_four_one h3 h4
      refine ⟨n + 5, n, ⟨huse, ?_⟩, hl_eq, ?_⟩
      · simp only [pairLen_apply] at hl_eq; omega
      · rw [commutatorConst_emod_two_eq_one_iff]
        right
        simp only [pairLen_apply] at hl_eq
        omega
    · obtain ⟨n, hn4, hl_eq, huse⟩ := exists_usefulPair_mod_three_zero_mod_four_three h3 h4
      refine ⟨n + 8, n, ⟨huse, ?_⟩, hl_eq, ?_⟩
      · simp only [pairLen_apply] at hl_eq; omega
      · rw [commutatorConst_emod_two_eq_one_iff]
        right
        simp only [pairLen_apply] at hl_eq
        omega
  · obtain ⟨n, hn2, hl_eq, huse⟩ := exists_usefulPair_mod_three_one hl_odd h3
    have hkn : (k : ℤ) ≤ n := by simp only [pairLen_apply] at hl_eq; omega
    by_cases hm4 : (n + 6) % 4 = 3
    · refine ⟨n + 6, n, ⟨huse, hkn⟩, hl_eq, ?_⟩
      rw [commutatorConst_emod_two_eq_one_iff]
      right
      omega
    · refine ⟨n + 4, n + 1, ⟨⟨by omega, by omega⟩, by omega⟩, ?_, ?_⟩
      · rw [show n + 4 = n + 6 - 2 by ring, pairLen_sub_two_add_one, hl_eq]
      · rw [commutatorConst_emod_two_eq_one_iff]
        right
        omega
  · obtain ⟨n, hn2, hl_eq, huse⟩ := exists_usefulPair_mod_three_two hl_odd h3
    have hkn : (k : ℤ) ≤ n := by simp only [pairLen_apply] at hl_eq; omega
    by_cases hm4 : (n + 7) % 4 = 3
    · refine ⟨n + 7, n, ⟨huse, hkn⟩, hl_eq, ?_⟩
      rw [commutatorConst_emod_two_eq_one_iff]
      right
      omega
    · refine ⟨n + 5, n + 1, ⟨⟨by omega, by omega⟩, by omega⟩, ?_, ?_⟩
      · rw [show n + 5 = n + 7 - 2 by ring, pairLen_sub_two_add_one, hl_eq]
      · rw [commutatorConst_emod_two_eq_one_iff]
        right
        omega

/-- Existence of a `k`-useful pair with odd `commutatorConst` for every odd `l > 3 * k + 5`. -/
theorem exists_isKUsefulPair_odd_commutatorConst {k : ℕ} (hk : 2 ≤ k) {l : ℤ}
    (hl_odd : l % 2 = 1) (hl_gt : 3 * (k : ℤ) + 5 < l) :
    ∃ m n : ℤ, IsKUsefulPair (k : ℤ) m n ∧ l = pairLen m n ∧
      commutatorConst m.toNat n.toNat % 2 = 1 :=
  exists_isKUsefulPair_odd_commutatorConst_of_le hk hl_odd hl_gt.le

/-- Algebraic commutator realization for all degrees `l ≥ 3 * k + 5` (`2 ≤ k`). -/
theorem exists_commutator_coeff_of_three_mul_add_five_le {R : Type*} [CommRing R] {k l : ℕ}
    (hk : 2 ≤ k) (hl : 3 * k + 5 ≤ l) (α : R) :
    ∃ h ∈ commutator (Jk R k), h.1 ∈ jenningsSubgroup R l ∧ coeff l h.1.val = α := by
  rcases Nat.even_or_odd l with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [show q + q = 2 * q by omega] at hl ⊢
    exact exists_commutator_coeff_two_mul hk (l := q) (by omega) α
  · obtain ⟨m, n, hkuse, hl_eq, hodd⟩ := exists_isKUsefulPair_odd_commutatorConst_of_le hk
      (l := (2 * q + 1 : ℕ)) (by omega) (by omega)
    rw [isKUsefulPair_iff, isUsefulPair_iff] at hkuse
    have hm_pos : 0 ≤ m := by omega
    have hn_pos : 0 ≤ n := by omega
    set mn := m.toNat
    set nn := n.toNat
    have hl_nat : mn + 2 * (nn - 1) = 2 * q + 1 := by
      simp only [pairLen_apply] at hl_eq
      omega
    obtain ⟨g, hg_mem, hg_lvl, hg_c⟩ :=
      exists_commutator_coeff_commutatorConst (R := R) hk (m := mn) (n := nn)
        (by omega) (by omega) α
    rw [hl_nat] at hg_lvl hg_c
    exact exists_commutator_coeff_two_mul_add_one_of_odd hk (l := q) (by omega)
      (Int.odd_iff.mpr hodd) ⟨g, hg_mem, hg_lvl, hg_c⟩

/-- Preliminary containment `\mathcal{J}_{3k+5}(R) ≤ [\mathcal{J}_k(R), \mathcal{J}_k(R)]` for
`2 ≤ k`. -/
theorem jkNormalSubgroup_three_mul_add_five_le_jkDerivedClosure {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) :
    jkNormalSubgroup R k (3 * k + 5) ≤ jkDerivedClosure R k := by
  refine jkNormalSubgroup_le_jkDerivedClosure_of_exists_coeff hk (by omega) fun l hl α ↦ ?_
  obtain ⟨h, hh, hlvl, hc⟩ := exists_commutator_coeff_of_three_mul_add_five_le hk hl α
  exact ⟨h, commutator_le_jkDerivedClosure k hh, hlvl, hc⟩

/-! ### The sharp bound `c_k` (`commutatorBound`), factored `\tilde{\pi}`, and discrete closure -/

/-- Vanishing of the degree-`3 * k + 2` coefficient of `⁅jenningsElem R (k + 3) _ α,
jenningsElem R k _ 1⁆` for `5 ≤ k`. -/
private theorem coeff_three_mul_add_two_commutator_add_three {R : Type*} [CommRing R]
    {k : ℕ} (hk5 : 5 ≤ k) (α : R) :
    coeff (3 * k + 2)
      (⁅jenningsElem R (k + 3) (by omega) α, jenningsElem R k (by omega) 1⁆).val = 0 := by
  set f := jenningsElem R (k + 3) (by omega) α
  set g := jenningsElem R k (by omega) (1 : R)
  set g₁ := ⁅f, g⁆
  have hfg_c : coeff (3 * k + 2) (f * g).val = 0 := by
    change coeff (3 * k + 2) ((X + C α * X ^ (k + 3)).subst g.val) = 0
    rw [subst_add g.hasSubst, subst_X g.hasSubst, subst_mul g.hasSubst,
      subst_pow g.hasSubst, subst_X g.hasSubst, subst_C]
    have hC : (MvPowerSeries.C α : R⟦X⟧) = C α := rfl
    rw [hC, jenningsElem_val, map_one, one_mul, map_add, map_add, coeff_X,
      ite_eq_right (by omega), coeff_X_pow, ite_eq_right (by omega), zero_add, zero_add,
      coeff_C_mul, add_comm (X : R⟦X⟧) (X ^ k), add_pow, map_sum]
    have hsum0 : ∑ x ∈ Finset.range (k + 3 + 1),
        coeff (3 * k + 2)
          ((X ^ k) ^ x * X ^ (k + 3 - x) * (((k + 3).choose x : ℕ) : R⟦X⟧)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ k + 3 := by have := Finset.mem_range.mp hj; omega
      have hterm : ((X : R⟦X⟧) ^ k) ^ j * X ^ (k + 3 - j) * (((k + 3).choose j : ℕ) : R⟦X⟧) =
          C (((k + 3).choose j : ℕ) : R) * X ^ (k * j + (k + 3 - j)) := by
        rw [← pow_mul, ← pow_add, map_natCast, mul_comm]
      rw [hterm, coeff_C_mul, coeff_X_pow, ite_eq_right ?_, mul_zero]
      rcases lt_or_ge j 3 with hj3 | hj3
      · interval_cases j <;> omega
      · have hk_eq : k * j + (k + 3 - j) = 4 * k + (k - 1) * (j - 3) := by
          zify [hj_le, hj3, show 1 ≤ k by omega]
          ring
        rw [hk_eq]
        have : 0 ≤ (k - 1) * (j - 3) := Nat.zero_le _
        omega
    rw [hsum0, mul_zero]
  have hgf_formula (i : ℕ) (hi1 : i ≠ 1) (hik : i ≠ k) (hik3 : i ≠ k + 3)
      (hi_sum : ∀ j ≤ k, i ≠ (k + 3) * j + (k - j)) :
      coeff i (g * f).val = 0 := by
    change coeff i ((X + C (1 : R) * X ^ k).subst f.val) = 0
    rw [map_one, one_mul, subst_add f.hasSubst, subst_X f.hasSubst, subst_pow f.hasSubst,
      subst_X f.hasSubst, jenningsElem_val, map_add, map_add, coeff_X, ite_eq_right hi1,
      coeff_C_mul, coeff_X_pow, ite_eq_right hik3, mul_zero, zero_add, zero_add,
      add_comm (X : R⟦X⟧) (C α * X ^ (k + 3)), add_pow, map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ k := by have := Finset.mem_range.mp hj; omega
    have hterm : (C α * (X : R⟦X⟧) ^ (k + 3)) ^ j * X ^ (k - j) * ((k.choose j : ℕ) : R⟦X⟧) =
        C (α ^ j * ((k.choose j : ℕ) : R)) * X ^ ((k + 3) * j + (k - j)) := by
      rw [mul_pow, ← pow_mul, map_mul, map_pow, map_natCast]
      have hx : (X : R⟦X⟧) ^ ((k + 3) * j + (k - j)) = X ^ ((k + 3) * j) * X ^ (k - j) :=
        pow_add _ _ _
      rw [hx]
      ring
    rw [hterm, coeff_C_mul, coeff_X_pow, ite_eq_right (hi_sum j hj_le), mul_zero]
  have hgf_lt : ∀ i, 2 ≤ i → i < k → coeff i (g * f).val = 0 := by
    intro i hi2 hik
    refine hgf_formula i (by omega) (by omega) (by omega) fun j hj ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · omega
    · have : k + 3 ≤ (k + 3) * j := Nat.le_mul_of_pos_right (k + 3) (by omega)
      omega
  have hgf_mid : ∀ i, k < i → i < k + 3 → coeff i (g * f).val = 0 := by
    intro i hik hik3
    refine hgf_formula i (by omega) (by omega) (by omega) fun j hj ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · omega
    · have : k + 3 ≤ (k + 3) * j := Nat.le_mul_of_pos_right (k + 3) (by omega)
      omega
  have hgf_c : coeff (3 * k + 2) (g * f).val = 0 := by
    refine hgf_formula (3 * k + 2) (by omega) (by omega) (by omega) fun j hj ↦ ?_
    rcases lt_or_ge j 2 with hj2 | hj2
    · interval_cases j <;> omega
    · have hk_eq : (k + 3) * j + (k - j) = 3 * k + 4 + (k + 2) * (j - 2) := by
        zify [hj, hj2]
        ring
      rw [hk_eq]
      have : 0 ≤ (k + 2) * (j - 2) := Nat.zero_le _
      omega
  have hg₁_dvd := X_pow_dvd_commutator_jenningsElem (R := R) (m := k + 3) (n := k)
    (by omega) (by omega) (by omega) α 1
  have hg₁_lt : ∀ i, 2 ≤ i → i < 2 * k + 2 → coeff i g₁.val = 0 := by
    intro i hi2 hi
    have h0 := X_pow_dvd_iff.mp hg₁_dvd i (by omega)
    rw [map_sub, map_add, map_add, coeff_X, ite_eq_right (by omega), coeff_C_mul, coeff_X_pow,
      ite_eq_right (by omega), coeff_C_mul, coeff_X_pow, ite_eq_right (by omega),
      mul_zero, mul_zero, zero_add, add_zero, sub_zero] at h0
    exact h0
  have hg₁_mid : ∀ i, 2 * k + 2 < i → i < 2 * k + 2 + (k - 1) → coeff i g₁.val = 0 := by
    intro i hi1 hi2
    have h0 := X_pow_dvd_iff.mp hg₁_dvd i (by omega)
    rw [map_sub, map_add, map_add, coeff_X, ite_eq_right (by omega), coeff_C_mul, coeff_X_pow,
      ite_eq_right (by omega), coeff_C_mul, coeff_X_pow, ite_eq_right (by omega),
      mul_zero, mul_zero, zero_add, add_zero, sub_zero] at h0
    exact h0
  have hexp := X_pow_dvd_mul_val_sub_expansion (f := g₁) (g := g * f)
    (m := 2 * k + 2) (s := k - 1) (n := k) (r := 3)
    (by omega) (by omega) (by omega) (by omega) hg₁_lt hg₁_mid hgf_lt hgf_mid
  dsimp only at hexp
  have ht : min (k - 1) (min 3 (k - 1)) = 3 := by omega
  rw [ht, show ⁅f, g⁆ * (g * f) = f * g by group] at hexp
  have h0 := X_pow_dvd_iff.mp hexp (3 * k + 2) (by omega)
  rw [map_sub, map_add, map_add, map_sub, map_add, hfg_c, hgf_c, coeff_X,
    ite_eq_right (by omega : ¬3 * k + 2 = 1), coeff_C_mul, coeff_X_pow,
    ite_eq_right (by omega : ¬3 * k + 2 = 2 * k + 2 + k - 1), mul_zero,
    coeff_C_mul, coeff_X_pow,
    ite_eq_right (by omega : ¬3 * k + 2 = 2 * k + 2 + k + 3 - 1), mul_zero] at h0
  linear_combination -h0

/-- Algebraic commutator realization at `l = 3 * k + 2` when `2 ≤ k` and `k % 4 = 1`. -/
private theorem exists_commutator_coeff_three_mul_add_two_of_mod_four_one {R : Type*}
    [CommRing R] {k : ℕ} (hk : 2 ≤ k) (hk4 : k % 4 = 1) (α : R) :
    ∃ h ∈ commutator (Jk R k),
      h.1 ∈ jenningsSubgroup R (3 * k + 2) ∧ coeff (3 * k + 2) h.1.val = α := by
  have hk5 : 5 ≤ k := by omega
  set g₁ := ⁅jkElem R hk (k + 3) (by omega) α, jkElem R hk k le_rfl 1⁆
  set g₂ := ⁅jkElem R hk (k + 2) (by omega) α, jkElem R hk (k + 1) (by omega) 1⁆
  have hg₁_mem : g₁ ∈ commutator (Jk R k) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hg₂_mem : g₂ ∈ commutator (Jk R k) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hg₁_dvd : X ^ (3 * k + 2) ∣ g₁.1.val -
      (X + C ((3 : ℤ) • α) * X ^ (2 * k + 2) +
        C (commutatorConst (k + 3) k • α) * X ^ (3 * k + 1)) := by
    have h := X_pow_dvd_commutator_jenningsElem (R := R) (m := k + 3) (n := k)
      (by omega) hk (by omega) α 1
    have hexp1 : k + 3 + 2 * (k - 1) + 1 = 3 * k + 2 := by omega
    have hexp2 : k + 3 + k - 1 = 2 * k + 2 := by omega
    have hexp3 : k + 3 + 2 * (k - 1) = 3 * k + 1 := by omega
    have hc1 : (((k + 3 : ℕ) : ℤ) - (k : ℤ)) • (α * 1) = (3 : ℤ) • α := by
      rw [show ((k + 3 : ℕ) : ℤ) - (k : ℤ) = 3 by omega, mul_one]
    have hc2 : commutatorConst (k + 3) k • (α * (1 : R) ^ 2) =
        commutatorConst (k + 3) k • α := by rw [one_pow, mul_one]
    change X ^ (3 * k + 2) ∣
      ⁅jenningsElem R (k + 3) (by omega) α, jenningsElem R k hk 1⁆.val - _
    rwa [hexp1, hexp2, hexp3, hc1, hc2] at h
  have hg₁_c3k2 : coeff (3 * k + 2) g₁.1.val = 0 :=
    coeff_three_mul_add_two_commutator_add_three hk5 α
  have hg₁_dvd_ext : X ^ (3 * k + 3) ∣ g₁.1.val -
      (X + C ((3 : ℤ) • α) * X ^ (2 * k + 2) +
        C (commutatorConst (k + 3) k • α) * X ^ (3 * k + 1)) := by
    rw [X_pow_dvd_iff]
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl
    · exact X_pow_dvd_iff.mp hg₁_dvd i hi_lt
    · rw [map_sub, hg₁_c3k2, map_add, map_add, coeff_X, ite_eq_right (by omega),
        coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), coeff_C_mul, coeff_X_pow,
        ite_eq_right (by omega), mul_zero, mul_zero, zero_add, add_zero, sub_self]
  have hg₂_dvd : X ^ (3 * k + 3) ∣ g₂.1.val -
      (X + C α * X ^ (2 * k + 2) +
        C (commutatorConst (k + 2) (k + 1) • α) * X ^ (3 * k + 2)) := by
    have h := X_pow_dvd_commutator_jkElem_succ hk (l := k + 1) (by omega) α
    have hexp1 : 3 * (k + 1) = 3 * k + 3 := by omega
    have hexp2 : 2 * (k + 1) = 2 * k + 2 := by omega
    have hexp3 : 3 * k + 3 - 1 = 3 * k + 2 := by omega
    rw [hexp1, hexp2, hexp3] at h
    exact h
  have hg₁_lvl : g₁.1 ∈ jenningsSubgroup R (2 * k + 2) :=
    (mem_and_coeff_of_X_pow_dvd_two_terms hg₁_dvd (by omega) (by omega) (by omega)).1
  have hg₂_lvl : g₂.1 ∈ jenningsSubgroup R (2 * k + 2) :=
    (mem_and_coeff_of_X_pow_dvd_two_terms hg₂_dvd (by omega) (by omega) (by omega)).1
  have hg₂_pow : X ^ (3 * k + 3) ∣ (g₂ ^ (3 : ℕ)).1.val -
      (X + C ((3 : ℤ) • α) * X ^ (2 * k + 2) +
        C ((3 * commutatorConst (k + 2) (k + 1)) • α) * X ^ (3 * k + 2)) := by
    have hp := (pow_dvd_pow X (by omega : 3 * k + 3 ≤ 2 * (2 * k + 2) - 1)).trans
      (X_pow_dvd_pow_val_sub (by omega) hg₂_lvl 3)
    obtain ⟨q, hq⟩ := hg₂_dvd
    have hd3 : X ^ (3 * k + 3) ∣ (3 : ℤ) • (g₂.1.val -
        (X + C α * X ^ (2 * k + 2) +
          C (commutatorConst (k + 2) (k + 1) • α) * X ^ (3 * k + 2))) :=
      ⟨(3 : ℤ) • q, by rw [hq, mul_smul_comm]⟩
    change X ^ (3 * k + 3) ∣ (g₂.1 ^ 3).val - _
    refine (dvd_add hp hd3).trans ⟨1, ?_⟩
    have hC1 : (3 : ℤ) • (C α * (X : R⟦X⟧) ^ (2 * k + 2)) = C ((3 : ℤ) • α) * X ^ (2 * k + 2) := by
      rw [zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]; ring
    have hC2 : (3 : ℤ) • (C (commutatorConst (k + 2) (k + 1) • α) * (X : R⟦X⟧) ^ (3 * k + 2)) =
        C ((3 * commutatorConst (k + 2) (k + 1)) • α) * X ^ (3 * k + 2) := by
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat, map_mul, map_ofNat, map_intCast]
      ring
    rw [mul_one, Nat.cast_ofNat, smul_sub, smul_add, smul_add, hC1, hC2,
      show ((3 : ℤ) - 1) • (X : R⟦X⟧) = (3 : ℤ) • X - X by rw [sub_smul, one_smul]]
    abel
  have hg₁_inv : X ^ (3 * k + 3) ∣ (g₁⁻¹).1.val -
      (X - C ((3 : ℤ) • α) * X ^ (2 * k + 2) -
        C (commutatorConst (k + 3) k • α) * X ^ (3 * k + 1)) := by
    have hi := (pow_dvd_pow X (by omega : 3 * k + 3 ≤ 2 * (2 * k + 2) - 1)).trans
      (X_pow_dvd_inv_val_sub (by omega) hg₁_lvl)
    change X ^ (3 * k + 3) ∣ (g₁.1⁻¹).val - _
    refine (dvd_sub hi hg₁_dvd_ext).trans ⟨1, ?_⟩
    ring
  set h₀ := g₂ ^ (3 : ℕ) * g₁⁻¹
  have hh₀_mem : h₀ ∈ commutator (Jk R k) :=
    (commutator (Jk R k)).mul_mem ((commutator (Jk R k)).pow_mem hg₂_mem 3)
      ((commutator (Jk R k)).inv_mem hg₁_mem)
  have hh₀_dvd : X ^ (3 * k + 3) ∣ h₀.1.val -
      (X - C (commutatorConst (k + 3) k • α) * X ^ (3 * k + 1) +
        C ((3 * commutatorConst (k + 2) (k + 1)) • α) * X ^ (3 * k + 2)) := by
    have hl1 : (g₂ ^ (3 : ℕ)).1 ∈ jenningsSubgroup R (2 * k + 2) :=
      (jenningsSubgroup R (2 * k + 2)).pow_mem hg₂_lvl 3
    have hl2 : (g₁⁻¹).1 ∈ jenningsSubgroup R (2 * k + 2) :=
      (jenningsSubgroup R (2 * k + 2)).inv_mem hg₁_lvl
    have hm := (pow_dvd_pow X (by omega : 3 * k + 3 ≤ (2 * k + 2) + (2 * k + 2) - 1)).trans
      (X_pow_dvd_mul_val_sub (by omega) (by omega) hl1 hl2)
    change X ^ (3 * k + 3) ∣ ((g₂ ^ (3 : ℕ)).1 * (g₁⁻¹).1).val - _
    exact (dvd_add hm (dvd_add hg₂_pow hg₁_inv)).trans ⟨1, by ring⟩
  set l' := (3 * k + 1) / 2
  have hl'_eq : 2 * l' = 3 * k + 1 := by omega
  set u₀ := ⁅jkElem R hk (l' + 1) (by omega) α, jkElem R hk l' (by omega) 1⁆
  have hu₀_mem : u₀ ∈ commutator (Jk R k) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hu₀_dvd : X ^ (3 * k + 3) ∣ u₀.1.val - (X + C α * X ^ (3 * k + 1)) := by
    have hd1 := (pow_dvd_pow X (by omega : 3 * k + 3 ≤ 3 * l')).trans
      (X_pow_dvd_commutator_jkElem_succ hk (l := l') (by omega) α)
    have hd2 : X ^ (3 * k + 3) ∣ C (commutatorConst (l' + 1) l' • α) * X ^ (3 * l' - 1) :=
      (pow_dvd_pow X (by omega : 3 * k + 3 ≤ 3 * l' - 1)).mul_left _
    rw [← hl'_eq]
    exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
  set z := commutatorConst (k + 3) k
  have hu_dvd : X ^ (3 * k + 3) ∣ (u₀ ^ z).1.val - (X + C (z • α) * X ^ (3 * k + 1)) :=
    X_pow_dvd_zpow_of_X_pow_dvd_single hu₀_dvd (by omega) (by omega) (by omega) z
  have hh₀_lvl : h₀.1 ∈ jenningsSubgroup R (3 * k + 1) := by
    have hh₀_dvd' : X ^ (3 * k + 3) ∣ h₀.1.val -
        (X + C (-(z • α)) * X ^ (3 * k + 1) +
          C ((3 * commutatorConst (k + 2) (k + 1)) • α) * X ^ (3 * k + 2)) := by
      refine hh₀_dvd.trans ⟨1, ?_⟩
      rw [map_neg]
      ring
    exact (mem_and_coeff_of_X_pow_dvd_two_terms hh₀_dvd' (by omega) (by omega) (by omega)).1
  have hu_lvl : (u₀ ^ z).1 ∈ jenningsSubgroup R (3 * k + 1) := by
    rw [mem_jenningsSubgroup_iff_X_pow_dvd]
    have hd1 := (pow_dvd_pow X (by omega : 3 * k + 1 ≤ 3 * k + 3)).trans hu_dvd
    have hd2 : X ^ (3 * k + 1) ∣ C (z • α) * X ^ (3 * k + 1) := dvd_mul_left _ _
    exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩
  set h₁ := h₀ * u₀ ^ z
  have hh₁_mem : h₁ ∈ commutator (Jk R k) :=
    (commutator (Jk R k)).mul_mem hh₀_mem ((commutator (Jk R k)).zpow_mem hu₀_mem z)
  have hh₁_dvd : X ^ (3 * k + 3) ∣ h₁.1.val -
      (X + C ((3 * commutatorConst (k + 2) (k + 1)) • α) * X ^ (3 * k + 2) +
        C (0 : R) * X ^ (3 * k + 3)) := by
    have hm := (pow_dvd_pow X (by omega : 3 * k + 3 ≤ (3 * k + 1) + (3 * k + 1) - 1)).trans
      (X_pow_dvd_mul_val_sub (by omega) (by omega) hh₀_lvl hu_lvl)
    change X ^ (3 * k + 3) ∣ (h₀.1 * (u₀ ^ z).1).val - _
    refine (dvd_add hm (dvd_add hh₀_dvd hu_dvd)).trans ⟨1, ?_⟩
    rw [map_zero, zero_mul, add_zero]
    ring
  obtain ⟨hh₁_lvl, hh₁_c⟩ :=
    mem_and_coeff_of_X_pow_dvd_two_terms hh₁_dvd (by omega) (by omega) (by omega)
  have hodd_c : Odd (3 * commutatorConst (k + 2) (k + 1)) := by
    refine Odd.mul (by decide) ?_
    rw [odd_commutatorConst_iff]
    right
    omega
  have hl'2 : 3 * k + 2 = 2 * l' + 1 := by omega
  rw [hl'2] at hh₁_lvl hh₁_c ⊢
  exact exists_commutator_coeff_two_mul_add_one_of_odd hk (l := l') (by omega) hodd_c
    ⟨h₁, hh₁_mem, hh₁_lvl, hh₁_c⟩

/-- Algebraic commutator realization for every degree `l ≥ commutatorBound k` (`2 ≤ k`). -/
theorem exists_commutator_coeff_of_commutatorBound_le {R : Type*} [CommRing R] {k l : ℕ}
    (hk : 2 ≤ k) (hl : commutatorBound k ≤ l) (α : R) :
    ∃ h ∈ commutator (Jk R k), h.1 ∈ jenningsSubgroup R l ∧ coeff l h.1.val = α := by
  rcases le_or_gt (3 * k + 5) l with hl5 | hl5
  · exact exists_commutator_coeff_of_three_mul_add_five_le hk hl5 α
  have hmod4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod4 with hk4 | hk4 | hk4 | hk4
  · have hl_eq : l = 3 * k + 4 := by
      have hcb : commutatorBound k = 3 * k + 4 := by rw [commutatorBound_def]; split_ifs <;> omega
      omega
    subst hl_eq
    have hev : 3 * k + 4 = 2 * (3 * (k / 4) * 2 + 2) := by omega
    rw [hev]
    exact exists_commutator_coeff_two_mul hk (by omega) α
  · have hcb : commutatorBound k = 3 * k + 1 := by rw [commutatorBound_def]; split_ifs <;> omega
    have hcases : l = 3 * k + 1 ∨ l = 3 * k + 2 ∨ l = 3 * k + 3 ∨ l = 3 * k + 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hev : 3 * k + 1 = 2 * ((3 * k + 1) / 2) := by omega
      rw [hev]
      exact exists_commutator_coeff_two_mul hk (by omega) α
    · exact exists_commutator_coeff_three_mul_add_two_of_mod_four_one hk hk4 α
    · have hev : 3 * k + 3 = 2 * ((3 * k + 3) / 2) := by omega
      rw [hev]
      exact exists_commutator_coeff_two_mul hk (by omega) α
    · obtain ⟨g, hg_mem, hg_lvl, hg_c⟩ :=
        exists_commutator_coeff_commutatorConst (R := R) hk (m := k + 6) (n := k)
          le_rfl (by omega) α
      have hexp : k + 6 + 2 * (k - 1) = 2 * ((3 * k + 3) / 2) + 1 := by omega
      have hl_eq : 3 * k + 4 = 2 * ((3 * k + 3) / 2) + 1 := by omega
      rw [hexp] at hg_lvl hg_c
      rw [hl_eq]
      exact exists_commutator_coeff_two_mul_add_one_of_odd hk (by omega)
        ((odd_commutatorConst_iff _ _).mpr (Or.inr (by omega))) ⟨g, hg_mem, hg_lvl, hg_c⟩
  · have hcb : commutatorBound k = 3 * k + 2 := by rw [commutatorBound_def]; split_ifs <;> omega
    have hcases : l = 3 * k + 2 ∨ l = 3 * k + 3 ∨ l = 3 * k + 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hev : 3 * k + 2 = 2 * ((3 * k + 2) / 2) := by omega
      rw [hev]
      exact exists_commutator_coeff_two_mul hk (by omega) α
    · obtain ⟨g, hg_mem, hg_lvl, hg_c⟩ :=
        exists_commutator_coeff_commutatorConst (R := R) hk (m := k + 5) (n := k)
          le_rfl (by omega) α
      have hexp : k + 5 + 2 * (k - 1) = 2 * ((3 * k + 2) / 2) + 1 := by omega
      have hl_eq : 3 * k + 3 = 2 * ((3 * k + 2) / 2) + 1 := by omega
      rw [hexp] at hg_lvl hg_c
      rw [hl_eq]
      exact exists_commutator_coeff_two_mul_add_one_of_odd hk (by omega)
        ((odd_commutatorConst_iff _ _).mpr (Or.inr (by omega))) ⟨g, hg_mem, hg_lvl, hg_c⟩
    · have hev : 3 * k + 4 = 2 * ((3 * k + 4) / 2) := by omega
      rw [hev]
      exact exists_commutator_coeff_two_mul hk (by omega) α
  · have hcb : commutatorBound k = 3 * k + 1 := by rw [commutatorBound_def]; split_ifs <;> omega
    have hcases : l = 3 * k + 1 ∨ l = 3 * k + 2 ∨ l = 3 * k + 3 ∨ l = 3 * k + 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hev : 3 * k + 1 = 2 * ((3 * k + 1) / 2) := by omega
      rw [hev]
      exact exists_commutator_coeff_two_mul hk (by omega) α
    · obtain ⟨g, hg_mem, hg_lvl, hg_c⟩ :=
        exists_commutator_coeff_commutatorConst (R := R) hk (m := k + 4) (n := k)
          le_rfl (by omega) α
      have hexp : k + 4 + 2 * (k - 1) = 2 * ((3 * k + 1) / 2) + 1 := by omega
      have hl_eq : 3 * k + 2 = 2 * ((3 * k + 1) / 2) + 1 := by omega
      rw [hexp] at hg_lvl hg_c
      rw [hl_eq]
      exact exists_commutator_coeff_two_mul_add_one_of_odd hk (by omega)
        ((odd_commutatorConst_iff _ _).mpr (Or.inr (by omega))) ⟨g, hg_mem, hg_lvl, hg_c⟩
    · have hev : 3 * k + 3 = 2 * ((3 * k + 3) / 2) := by omega
      rw [hev]
      exact exists_commutator_coeff_two_mul hk (by omega) α
    · obtain ⟨g, hg_mem, hg_lvl, hg_c⟩ :=
        exists_commutator_coeff_commutatorConst (R := R) hk (m := k + 4) (n := k + 1)
          (by omega) (by omega) α
      have hexp : k + 4 + 2 * (k + 1 - 1) = 2 * ((3 * k + 3) / 2) + 1 := by omega
      have hl_eq : 3 * k + 4 = 2 * ((3 * k + 3) / 2) + 1 := by omega
      rw [hexp] at hg_lvl hg_c
      rw [hl_eq]
      exact exists_commutator_coeff_two_mul_add_one_of_odd hk (by omega)
        ((odd_commutatorConst_iff _ _).mpr (Or.inr (by omega))) ⟨g, hg_mem, hg_lvl, hg_c⟩

/-- Commutator containment bound `\mathcal{J}_{c_k}(R) ≤ [\mathcal{J}_k(R), \mathcal{J}_k(R)]`
for any commutative topological ring `R` (and in particular any torsion-free topological domain)
and `2 ≤ k`. -/
theorem jkNormalSubgroup_commutatorBound_le_jkDerivedClosure {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) :
    jkNormalSubgroup R k (commutatorBound k) ≤ jkDerivedClosure R k := by
  have hk_cb : k ≤ commutatorBound k := by have := (commutatorBound_bounds k).1; omega
  refine jkNormalSubgroup_le_jkDerivedClosure_of_exists_coeff hk hk_cb fun l hl α ↦ ?_
  obtain ⟨h, hh, hlvl, hc⟩ := exists_commutator_coeff_of_commutatorBound_le hk hl α
  exact ⟨h, commutator_le_jkDerivedClosure k hh, hlvl, hc⟩

/-- The factored surjective abelianization homomorphism
`\tilde{\pi} : \mathcal{J}_k^{c_k}(R) →* H_1(\mathcal{J}_k(R))` induced by `\mathcal{J}_{c_k}(R) ≤
[\mathcal{J}_k(R), \mathcal{J}_k(R)]`. -/
noncomputable def jenningsQuotToAbelianization (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) (hk : 2 ≤ k) :
    JenningsQuot R k (commutatorBound k) →* JenningsAbelianization R k :=
  QuotientGroup.lift (jkNormalSubgroup R k (commutatorBound k)) (jenningsAbelianizationMk R k)
    fun _ hx ↦ jenningsAbelianizationMk_eq_one_iff.mpr
      (jkNormalSubgroup_commutatorBound_le_jkDerivedClosure hk hx)

/-- Evaluation of `jenningsQuotToAbelianization` on a coset `jenningsQuotMk R k (commutatorBound k)
f`. -/
@[simp, grind =]
theorem jenningsQuotToAbelianization_mk {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {k : ℕ} (hk : 2 ≤ k) (f : Jk R k) :
    jenningsQuotToAbelianization R k hk (jenningsQuotMk R k (commutatorBound k) f) =
      jenningsAbelianizationMk R k f :=
  rfl

/-- Commutative diagram identity `\tilde{\pi} ∘ p = \pi`. -/
@[simp]
theorem jenningsQuotToAbelianization_comp_mk (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) (hk : 2 ≤ k) :
    (jenningsQuotToAbelianization R k hk).comp (jenningsQuotMk R k (commutatorBound k)) =
      jenningsAbelianizationMk R k := by
  ext f
  rfl

/-- `jenningsQuotToAbelianization R k hk` is surjective. -/
theorem jenningsQuotToAbelianization_surjective (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (k : ℕ) (hk : 2 ≤ k) :
    Function.Surjective (jenningsQuotToAbelianization R k hk) := by
  intro y
  obtain ⟨f, rfl⟩ := jenningsAbelianizationMk_surjective R k y
  exact ⟨jenningsQuotMk R k (commutatorBound k) f, rfl⟩

/-- When `R` carries the discrete topology, every filtration subgroup `jenningsSubgroup R l` is an
open subset of `JenningsGroup R`. -/
theorem isOpen_jenningsSubgroup_of_discreteTopology {R : Type*} [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] (l : ℕ) :
    IsOpen (jenningsSubgroup R l : Set (JenningsGroup R)) := by
  have h_eq : (jenningsSubgroup R l : Set (JenningsGroup R)) =
      ⋂ i ∈ Finset.Ico 2 l, (fun f : JenningsGroup R ↦ coeff i f.val) ⁻¹' {0} := by
    ext f
    simp only [SetLike.mem_coe, mem_jenningsSubgroup_iff_coeff, Set.mem_iInter, Finset.mem_Ico,
      Set.mem_preimage, Set.mem_singleton_iff, and_imp]
  rw [h_eq]
  exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete {0}).preimage (continuous_coeff_val i)

/-- When `R` carries the discrete topology, `jkNormalSubgroup R k l` is an open subgroup of
`Jk R k`. -/
theorem isOpen_jkNormalSubgroup_of_discreteTopology {R : Type*} [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] (k l : ℕ) :
    IsOpen (jkNormalSubgroup R k l : Set (Jk R k)) :=
  (isOpen_jenningsSubgroup_of_discreteTopology l).preimage continuous_subtype_val

/-- General topological-group closure bound: if `U` is an open subgroup of `G`, then for any
subgroup `S ≤ G`, `S.topologicalClosure ≤ S ⊔ U`. -/
private theorem topologicalClosure_le_sup_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {S U : Subgroup G} (hU : IsOpen (U : Set G)) :
    S.topologicalClosure ≤ S ⊔ U := by
  intro x hx
  have hopen : IsOpen ((fun y : G ↦ x⁻¹ * y) ⁻¹' (U : Set G)) :=
    hU.preimage (continuous_const.mul continuous_id)
  have hx_mem : x ∈ (fun y : G ↦ x⁻¹ * y) ⁻¹' (U : Set G) := by
    simp [U.one_mem]
  obtain ⟨s, hsU, hsS⟩ := mem_closure_iff.mp hx _ hopen hx_mem
  have hmul : x = s * (x⁻¹ * s)⁻¹ := by group
  rw [hmul]
  exact (S ⊔ U).mul_mem (Subgroup.mem_sup_left hsS) (Subgroup.mem_sup_right (U.inv_mem hsU))

/-- When `R` carries the discrete topology (e.g. `R = ℤ`) and `2 ≤ k`, the closed commutator
subgroup `jkDerivedClosure R k` equals the algebraic join
`commutator (Jk R k) ⊔ jkNormalSubgroup R k (commutatorBound k)`. -/
theorem jkDerivedClosure_eq_sup_of_discreteTopology {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [DiscreteTopology R] {k : ℕ} (hk : 2 ≤ k) :
    jkDerivedClosure R k = commutator (Jk R k) ⊔ jkNormalSubgroup R k (commutatorBound k) := by
  apply le_antisymm
  · exact topologicalClosure_le_sup_of_isOpen
      (isOpen_jkNormalSubgroup_of_discreteTopology k (commutatorBound k))
  · exact sup_le (commutator_le_jkDerivedClosure k)
      (jkNormalSubgroup_commutatorBound_le_jkDerivedClosure hk)

/-- When `R` carries the discrete topology and `2 ≤ k`, the kernel of the factored projection
`\tilde{\pi} : \mathcal{J}_k^{c_k}(R) →* H_1(\mathcal{J}_k(R))` is precisely the algebraic
commutator subgroup `commutator (JenningsQuot R k (commutatorBound k))`. -/
theorem ker_jenningsQuotToAbelianization {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [DiscreteTopology R] {k : ℕ} (hk : 2 ≤ k) :
    (jenningsQuotToAbelianization R k hk).ker =
      commutator (JenningsQuot R k (commutatorBound k)) := by
  set p := jenningsQuotMk R k (commutatorBound k)
  have hp_surj : Function.Surjective p := QuotientGroup.mk'_surjective _
  apply le_antisymm
  · intro q hq
    obtain ⟨f, rfl⟩ := hp_surj q
    rw [MonoidHom.mem_ker, jenningsQuotToAbelianization_mk, jenningsAbelianizationMk_eq_one_iff]
      at hq
    have hopen : IsOpen ((fun y : Jk R k ↦ y⁻¹ * f) ⁻¹'
        (jkNormalSubgroup R k (commutatorBound k) : Set (Jk R k))) :=
      (isOpen_jkNormalSubgroup_of_discreteTopology k (commutatorBound k)).preimage
        (continuous_inv.mul continuous_const)
    have hf_mem : f ∈ (fun y : Jk R k ↦ y⁻¹ * f) ⁻¹'
        (jkNormalSubgroup R k (commutatorBound k) : Set (Jk R k)) := by
      simp [(jkNormalSubgroup R k (commutatorBound k)).one_mem]
    obtain ⟨s, hsU, hsC⟩ := mem_closure_iff.mp hq _ hopen hf_mem
    have hps : p s = p f := QuotientGroup.eq.mpr hsU
    rw [← hps]
    have hmap : (commutator (Jk R k)).map p ≤
        commutator (JenningsQuot R k (commutatorBound k)) := by
      rw [commutator_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact hmap ⟨s, hsC, rfl⟩
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

end Papers.arxiv_2407_14019
