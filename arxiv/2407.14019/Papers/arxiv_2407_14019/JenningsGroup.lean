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

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.RingTheory.PowerSeries.SubstInv
public import TauCeti.RingTheory.PowerSeries.Substitution

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Jennings Group of Formal Power Series

For a commutative ring `R`, the Jennings group `JenningsGroup R` (`\mathcal{J}(R)`) consists of
formal power series `f ∈ R⟦X⟧` of the form `X + ∑_{i ≥ 2} α_i X^i`, equipped with the group
operation given by formal power series composition `(f * g)(X) = f(g(X))` (`f.val.subst g.val`)
and the subspace topology inherited from the coefficientwise product topology on `R⟦X⟧`.

This module develops the foundational structure of `JenningsGroup R`, the level filtration
`jenningsSubgroup R k` (`\mathcal{J}_k(R)`), low-degree composition and commutator expansion
formulas, and normality of the filtration subgroups, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_14019.JenningsGroup`: the group `\mathcal{J}(R)` of formal power series
  with constant coefficient `0` and linear coefficient `1`, with its `Group`, `TopologicalSpace`,
  and `IsTopologicalGroup` instances.
* `Papers.arxiv_2407_14019.JenningsGroup.map`: functorial group homomorphism
  `JenningsGroup R →* JenningsGroup S` induced by a ring homomorphism `R →+* S`.
* `Papers.arxiv_2407_14019.jenningsElem`: elementary series `X + C α * X ^ n ∈ JenningsGroup R`
  for `2 ≤ n`.
* `Papers.arxiv_2407_14019.level`: the level `\mathrm{lvl}(f) = \mathrm{ord}(f - X) ∈ ℕ∞`.
* `Papers.arxiv_2407_14019.jenningsSubgroup` and `Papers.arxiv_2407_14019.Jk`: the filtration
  subgroups `\mathcal{J}_k(R) = \{f ∈ \mathcal{J}(R) \mid k ≤ \mathrm{lvl}(f)\}` and their
  coerced carrier types.
* `Papers.arxiv_2407_14019.commutatorConst`: the integer constant
  `C(m, n) = m.choose 2 - (m - n) * (m + n - 1)` governing the second nontrivial term of `[f, g]`.
* `Papers.arxiv_2407_14019.X_pow_dvd_mul_val_sub_expansion` and
  `Papers.arxiv_2407_14019.X_pow_dvd_commutator_val_sub_expansion`: the two-term asymptotic
  expansions of `f ∘ g` and `[f, g]`.
* `Papers.arxiv_2407_14019.commutator_jk_le` and
  `Papers.arxiv_2407_14019.topologicalClosure_commutator_jk_le`: algebraic and topological
  commutator containment `[\mathcal{J}_k(R), \mathcal{J}_k(R)] ⊆ \mathcal{J}_{2k}(R)`.

## Source correspondence

* Section 1, `\mathcal{J}(R)` and `\mathcal{J}_k(R)` (`JenningsGroup`, `jenningsSubgroup`, `Jk`),
  Proposition 1.1 (`commutator_jk_le`, `topologicalClosure_commutator_jk_le`).
* Section 2.1, Proposition 2.1.1 (`commutatorConst`, `X_pow_dvd_mul_val_sub_expansion`,
  `X_pow_dvd_commutator_val_sub_expansion`, `X_pow_dvd_commutator_jenningsElem`),
  Definition 2.1.2 (`level`, `level_eq_sInf`), Corollary 2.1.3 (`min_level_le_level_mul`,
  `level_inv`, `X_pow_dvd_zpow_val_sub`, `level_zpow`, `add_sub_one_le_level_commutator`),
  Proposition 2.1.4 (`jenningsSubgroup_normal`, `jenningsSubgroup_le_and_normal_iff`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_14019

open PowerSeries
open scoped commutatorElement

/-! ### Group structure, functoriality, elementary series, and topology on `JenningsGroup` -/

/-- The Jennings group `\mathcal{J}(R)` over a commutative ring `R`, consisting of formal power
series `f ∈ R⟦X⟧` with constant coefficient `0` and linear coefficient `1`. -/
abbrev JenningsGroup (R : Type*) [CommRing R] : Type _ :=
  {f : R⟦X⟧ // constantCoeff f = 0 ∧ coeff 1 f = 1}

namespace JenningsGroup

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Two elements of `JenningsGroup R` are equal if and only if their underlying power series are
equal. -/
@[ext]
theorem ext {f g : JenningsGroup R} (h : f.val = g.val) : f = g :=
  Subtype.ext h

/-- A power series in `JenningsGroup R` has constant coefficient `0`. -/
@[simp, grind =]
theorem constantCoeff_val (f : JenningsGroup R) : constantCoeff f.val = 0 :=
  f.property.1

/-- A power series in `JenningsGroup R` has degree-`0` coefficient `0`. -/
@[simp, grind =]
theorem coeff_zero_val (f : JenningsGroup R) : coeff 0 f.val = 0 := by
  rw [coeff_zero_eq_constantCoeff, f.constantCoeff_val]

/-- A power series in `JenningsGroup R` has linear coefficient `1`. -/
@[simp, grind =]
theorem coeff_one_val (f : JenningsGroup R) : coeff 1 f.val = 1 :=
  f.property.2

/-- Every element of `JenningsGroup R` can be substituted into formal power series. -/
theorem hasSubst (f : JenningsGroup R) : HasSubst f.val :=
  .of_constantCoeff_zero' f.constantCoeff_val

/-- The linear coefficient of an element of `JenningsGroup R` is a unit. -/
theorem isUnit_coeff_one (f : JenningsGroup R) : IsUnit (coeff 1 f.val) := by
  rw [f.coeff_one_val]
  exact isUnit_one

end JenningsGroup

/-- Group structure on `JenningsGroup R` under formal power series composition
`(f * g)(X) = f(g(X))`. -/
noncomputable instance instGroupJenningsGroup {R : Type*} [CommRing R] :
    Group (JenningsGroup R) where
  one := ⟨X, constantCoeff_X, coeff_one_X⟩
  mul f g := ⟨f.val.subst g.val, by
    refine ⟨?_, ?_⟩
    · have h := constantCoeff_subst_eq_zero g.constantCoeff_val f.val f.constantCoeff_val
      rwa [← constantCoeff_eq] at h
    · rw [coeff_one_subst g.constantCoeff_val, Algebra.algebraMap_self, RingHom.id_apply,
        f.coeff_one_val, g.coeff_one_val, mul_one]⟩
  inv f := ⟨f.val.substInvOfIsUnit f.isUnit_coeff_one,
    constantCoeff_substInvOfIsUnit f.val f.isUnit_coeff_one, by
      have h := subst_substInvOfIsUnit_right f.val f.constantCoeff_val f.isUnit_coeff_one
      have h1 := congrArg (coeff 1) h
      rwa [coeff_one_subst (constantCoeff_substInvOfIsUnit f.val f.isUnit_coeff_one),
        Algebra.algebraMap_self, RingHom.id_apply, f.coeff_one_val, one_mul, coeff_one_X] at h1⟩
  mul_assoc f g h := JenningsGroup.ext <|
    subst_comp_subst_apply g.hasSubst h.hasSubst f.val
  one_mul f := JenningsGroup.ext <| subst_X f.hasSubst
  mul_one f := JenningsGroup.ext <| X_subst f.val
  inv_mul_cancel f := JenningsGroup.ext <|
    subst_substInvOfIsUnit_left f.val f.constantCoeff_val f.isUnit_coeff_one

namespace JenningsGroup

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- The identity element of `JenningsGroup R` is the power series `X`. -/
@[simp]
theorem one_val : ((1 : JenningsGroup R) : R⟦X⟧) = X := rfl

/-- Multiplication in `JenningsGroup R` is formal power series substitution `f.val.subst g.val`. -/
@[simp, grind =]
theorem mul_val (f g : JenningsGroup R) : (f * g).val = f.val.subst g.val := rfl

/-- Inversion in `JenningsGroup R` is given by `PowerSeries.substInvOfIsUnit`. -/
theorem inv_val (f : JenningsGroup R) :
    (f⁻¹).val = f.val.substInvOfIsUnit f.isUnit_coeff_one := rfl

/-- Substituting `f⁻¹` on the right into `f` yields `X`. -/
@[simp]
theorem subst_inv_right (f : JenningsGroup R) : f.val.subst (f⁻¹).val = X :=
  congrArg Subtype.val (mul_inv_cancel f)

/-- Substituting `f` on the right into `f⁻¹` yields `X`. -/
@[simp]
theorem subst_inv_left (f : JenningsGroup R) : (f⁻¹).val.subst f.val = X :=
  congrArg Subtype.val (inv_mul_cancel f)

/-- Functorial group homomorphism `JenningsGroup R →* JenningsGroup S` induced by applying a ring
homomorphism `φ : R →+* S` coefficientwise. -/
noncomputable def map (φ : R →+* S) : JenningsGroup R →* JenningsGroup S where
  toFun f := ⟨f.val.map φ,
    by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, f.coeff_zero_val, map_zero],
    by rw [coeff_map, f.coeff_one_val, map_one]⟩
  map_one' := ext <| map_X φ
  map_mul' f g := ext <| map_subst g.hasSubst f.val

/-- The underlying power series of `JenningsGroup.map φ f` is `f.val.map φ`. -/
@[simp, grind =]
theorem map_val (φ : R →+* S) (f : JenningsGroup R) :
    (map φ f).val = f.val.map φ := rfl

/-- Coefficientwise action of `JenningsGroup.map φ`. -/
@[simp]
theorem coeff_map_val (φ : R →+* S) (f : JenningsGroup R) (n : ℕ) :
    coeff n (map φ f).val = φ (coeff n f.val) :=
  coeff_map φ n f.val

/-- `JenningsGroup.map` respects the identity ring homomorphism. -/
@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (JenningsGroup R) := by
  ext f n
  simp

/-- `JenningsGroup.map` respects composition of ring homomorphisms. -/
theorem map_comp (ψ : S →+* T) (φ : R →+* S) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext f n
  simp

end JenningsGroup

private theorem commutatorElement_mul_swap {G : Type*} [Group G] (f g : G) :
    ⁅f, g⁆ * (g * f) = f * g := by
  group

/-- The elementary formal power series `X + C α * X ^ n` as an element of `JenningsGroup R` for
`2 ≤ n`. -/
noncomputable def jenningsElem (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) (α : R) :
    JenningsGroup R :=
  ⟨X + C α * X ^ n, by
    have hn0 : n ≠ 0 := by omega
    simp [map_pow, zero_pow hn0], by
    rw [map_add, coeff_one_X, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero,
      add_zero]⟩

/-- The underlying power series of `jenningsElem R n hn α` is `X + C α * X ^ n`. -/
@[grind =]
theorem jenningsElem_val {R : Type*} [CommRing R] (n : ℕ) (hn : 2 ≤ n) (α : R) :
    (jenningsElem R n hn α).val = X + C α * X ^ n := rfl

/-- `jenningsElem` at coefficient `0` gives the identity element `1`. -/
@[simp]
theorem jenningsElem_zero {R : Type*} [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    jenningsElem R n hn 0 = 1 := by
  ext
  simp [jenningsElem_val]

/-- Coefficient formula for `jenningsElem R n hn α`. -/
theorem coeff_jenningsElem {R : Type*} [CommRing R] (n : ℕ) (hn : 2 ≤ n) (α : R) (i : ℕ) :
    coeff i (jenningsElem R n hn α).val =
      (if i = 1 then 1 else 0) + (if i = n then α else 0) := by
  rw [jenningsElem_val, map_add, coeff_X, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

/-- At degree `n`, the coefficient of `jenningsElem R n hn α` is `α`. -/
@[simp]
theorem coeff_jenningsElem_self {R : Type*} [CommRing R] (n : ℕ) (hn : 2 ≤ n) (α : R) :
    coeff n (jenningsElem R n hn α).val = α := by
  rw [coeff_jenningsElem, ite_eq_right (by omega), ite_eq_left rfl, zero_add]

/-- Action of `JenningsGroup.map` on `jenningsElem`. -/
@[simp]
theorem map_jenningsElem {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (hn : 2 ≤ n) (α : R) :
    JenningsGroup.map φ (jenningsElem R n hn α) = jenningsElem S n hn (φ α) := by
  ext i
  simp only [JenningsGroup.coeff_map_val, coeff_jenningsElem, map_add]
  split_ifs <;> simp

section Topology

open scoped PowerSeries.WithPiTopology

/-- Topological space structure on `JenningsGroup R`, induced via `Subtype.val` from the
coefficientwise product topology (`PowerSeries.WithPiTopology`) on `R⟦X⟧`. -/
instance instTopologicalSpaceJenningsGroup {R : Type*} [CommRing R] [TopologicalSpace R] :
    TopologicalSpace (JenningsGroup R) :=
  TopologicalSpace.induced Subtype.val (PowerSeries.WithPiTopology.instTopologicalSpace R)

/-- The coercion `Subtype.val : JenningsGroup R → R⟦X⟧` is inducing for the product topology on
`R⟦X⟧`. -/
theorem isInducing_val {R : Type*} [CommRing R] [TopologicalSpace R] :
    Topology.IsInducing (Subtype.val : JenningsGroup R → R⟦X⟧) :=
  ⟨rfl⟩

/-- Every coefficient functional `f ↦ coeff n f.val` is continuous on `JenningsGroup R`. -/
theorem continuous_coeff_val {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    Continuous (fun f : JenningsGroup R ↦ coeff n f.val) :=
  (PowerSeries.WithPiTopology.continuous_coeff R n).comp isInducing_val.continuous

/-- A map into `JenningsGroup R` is continuous if and only if each coefficient is continuous. -/
theorem continuous_iff_continuous_coeff {R A : Type*} [CommRing R] [TopologicalSpace R]
    [TopologicalSpace A] {g : A → JenningsGroup R} :
    Continuous g ↔ ∀ n : ℕ, Continuous (fun a ↦ coeff n (g a).val) := by
  rw [isInducing_val.continuous_iff]
  constructor
  · intro hg n
    exact (PowerSeries.WithPiTopology.continuous_coeff R n).comp hg
  · intro h
    rw [continuous_iff_continuousAt]
    intro a
    rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    exact fun n ↦ (h n).continuousAt

/-- `JenningsGroup R` inherits the `T1Space` separation property from `R`. -/
instance instT1SpaceJenningsGroup {R : Type*} [CommRing R] [TopologicalSpace R] [T1Space R] :
    T1Space (JenningsGroup R) where
  t1 f := by
    have h_eq : ({f} : Set (JenningsGroup R)) =
        ⋂ n : ℕ, (fun g : JenningsGroup R ↦ coeff n g.val) ⁻¹' {coeff n f.val} := by
      ext g
      simp [JenningsGroup.ext_iff, PowerSeries.ext_iff]
    rw [h_eq]
    exact isClosed_iInter fun n ↦ isClosed_singleton.preimage (continuous_coeff_val n)

/-- `JenningsGroup R` inherits the `T2Space` separation property from `R`. -/
instance instT2SpaceJenningsGroup {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    T2Space (JenningsGroup R) where
  t2 f g hfg := by
    have hval : f.val ≠ g.val := fun h ↦ hfg (JenningsGroup.ext h)
    obtain ⟨U, V, hU, hV, hfU, hgV, hdisj⟩ := t2_separation hval
    exact ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V, hU.preimage isInducing_val.continuous,
      hV.preimage isInducing_val.continuous, hfU, hgV, hdisj.preimage Subtype.val⟩

private theorem coeff_pow_eq_coeff_sum_range {R : Type*} [CommRing R] {g : R⟦X⟧}
    (hg : constantCoeff g = 0) (k n : ℕ) (hk : 2 ≤ k) :
    coeff n (g ^ k) = coeff n ((∑ i ∈ Finset.range n, C (coeff i g) * X ^ i) ^ k) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [map_pow, hg, zero_pow (by omega : k ≠ 0)]
  set B : R⟦X⟧ := ∑ i ∈ Finset.range n, C (coeff i g) * X ^ i
  have hdvd1 : X ^ n ∣ g - B := by
    rw [X_pow_dvd_iff]
    intro m hm
    simp only [B, map_sub, map_sum, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single m (fun b _ hbm ↦ ite_eq_right (Ne.symm hbm))
      (fun hm' ↦ absurd (Finset.mem_range.mpr hm) hm'), ite_eq_left rfl, sub_self]
  have hdvdB : X ∣ B := by
    rw [X_dvd_iff]
    simp only [B, map_sum, map_mul, constantCoeff_C, map_pow, constantCoeff_X]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi
    · simp [hg]
    · simp [zero_pow hi]
  have hdvdg : X ∣ g := X_dvd_iff.mpr hg
  have hdvd_sum : X ∣ ∑ j ∈ Finset.range k, g ^ j * B ^ (k - 1 - j) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · exact (dvd_pow hdvdB (by omega : k - 1 ≠ 0)).mul_left _
    · exact (dvd_pow hdvdg hj0).mul_right _
  have hpow : X ^ (n + 1) ∣ g ^ k - B ^ k := by
    rw [← geom_sum₂_mul g B k, pow_succ']
    exact mul_dvd_mul hdvd_sum hdvd1
  have hzero := X_pow_dvd_iff.mp hpow n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at hzero

private theorem continuous_coeff_inv_val {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (n : ℕ) :
    Continuous (fun f : JenningsGroup R ↦ coeff n (f⁻¹).val) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · exact continuous_const.congr fun f ↦ (f⁻¹.coeff_zero_val).symm
    · exact continuous_const.congr fun f ↦ (f⁻¹.coeff_one_val).symm
    · have hrec (f : JenningsGroup R) :
          coeff (m + 2) (f⁻¹).val =
            - ∑ k ∈ Finset.Icc 2 (m + 2), coeff k f.val *
              coeff (m + 2) ((∑ i ∈ Finset.range (m + 2),
                C (coeff i (f⁻¹).val) * X ^ i) ^ k) := by
        have hX := congrArg (coeff (m + 2)) (JenningsGroup.subst_inv_right f)
        rw [coeff_subst_eq_sum_range f.val (f⁻¹).constantCoeff_val (m + 2),
          coeff_X, ite_eq_right (by omega)] at hX
        have hsplit : Finset.range (m + 2 + 1) = {0, 1} ∪ Finset.Icc 2 (m + 2) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_Icc]
          omega
        have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 (m + 2)) := by
          simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_Icc]
          omega
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair zero_ne_one] at hX
        simp only [f.coeff_zero_val, f.coeff_one_val, pow_one, smul_eq_mul] at hX
        have hsum_eq : ∑ x ∈ Finset.Icc 2 (m + 2), coeff x f.val * coeff (m + 2) ((f⁻¹).val ^ x) =
            ∑ k ∈ Finset.Icc 2 (m + 2), coeff k f.val *
              coeff (m + 2) ((∑ i ∈ Finset.range (m + 2),
                C (coeff i (f⁻¹).val) * X ^ i) ^ k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [coeff_pow_eq_coeff_sum_range (f⁻¹).constantCoeff_val k (m + 2)
            (Finset.mem_Icc.mp hk).1]
        rw [hsum_eq] at hX
        linear_combination hX
      simp_rw [hrec]
      refine Continuous.neg <| continuous_finsetSum _ fun k _ ↦
        (continuous_coeff_val k).mul ?_
      have hB : Continuous (fun f : JenningsGroup R ↦
          (∑ i ∈ Finset.range (m + 2), C (coeff i (f⁻¹).val) * X ^ i : R⟦X⟧)) := by
        refine continuous_finsetSum _ fun i hi ↦ ?_
        have hC : Continuous (C : R → R⟦X⟧) := by
          rw [continuous_iff_continuousAt]
          intro r
          rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
          intro d
          simp only [coeff_C]
          split_ifs
          · exact continuousAt_id
          · exact continuousAt_const
        exact (hC.comp (ih i (Finset.mem_range.mp hi))).mul continuous_const
      exact (PowerSeries.WithPiTopology.continuous_coeff R (m + 2)).comp (hB.pow k)

/-- When `R` is a topological ring, `JenningsGroup R` is a topological group with respect to the
subspace topology inherited from `R⟦X⟧`. -/
instance instIsTopologicalGroupJenningsGroup {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] : IsTopologicalGroup (JenningsGroup R) where
  continuous_mul := by
    rw [isInducing_val.continuous_iff]
    exact (isInducing_val.continuous.comp continuous_fst).powerSeries_subst
      (isInducing_val.continuous.comp continuous_snd)
      (fun p ↦ p.2.constantCoeff_val)
  continuous_inv := continuous_iff_continuous_coeff.mpr continuous_coeff_inv_val

end Topology

/-! ### Level, filtration subgroups `\mathcal{J}_k(R)`, and basic expansions -/

/-- The level `\mathrm{lvl}(f)` of an element `f ∈ JenningsGroup R`, defined as the multiplicity
`PowerSeries.order (f.val - X) ∈ ℕ∞`. -/
noncomputable def level {R : Type*} [CommRing R] (f : JenningsGroup R) : ℕ∞ :=
  (f.val - X).order

/-- Explicit unfolding of `level`. -/
theorem level_def {R : Type*} [CommRing R] (f : JenningsGroup R) :
    level f = (f.val - X).order := rfl

/-- The identity element has infinite level `\mathrm{lvl}(1) = ⊤`. -/
@[simp]
theorem level_one {R : Type*} [CommRing R] : level (1 : JenningsGroup R) = ⊤ := by
  simp [level_def]

/-- An element has infinite level if and only if it is the identity element `1`. -/
@[simp]
theorem level_eq_top_iff {R : Type*} [CommRing R] {f : JenningsGroup R} :
    level f = ⊤ ↔ f = 1 := by
  rw [level_def, order_eq_top, sub_eq_zero, JenningsGroup.ext_iff, JenningsGroup.one_val]

/-- Every element of `JenningsGroup R` has level at least `2`. -/
theorem two_le_level {R : Type*} [CommRing R] (f : JenningsGroup R) :
    (2 : ℕ∞) ≤ level f := by
  refine nat_le_order _ 2 fun i hi ↦ ?_
  interval_cases i <;> simp

/-- Characterization of `(k : ℕ∞) ≤ level f` by vanishing of coefficients in degrees `2 ≤ i < k`. -/
theorem le_level_iff {R : Type*} [CommRing R] {f : JenningsGroup R} {k : ℕ} :
    (k : ℕ∞) ≤ level f ↔ ∀ i, 2 ≤ i → i < k → coeff i f.val = 0 := by
  rw [level_def, nat_le_order_iff]
  constructor
  · intro h i hi2 hik
    have h0 := h i hik
    rwa [map_sub, coeff_X, ite_eq_right (by omega), sub_zero] at h0
  · intro h i hik
    rcases i with _ | _ | i
    · simp
    · simp
    · rw [map_sub, coeff_X, ite_eq_right (by omega), sub_zero]
      exact h (i + 2) (by omega) hik

/-- Divisibility characterization: `(k : ℕ∞) ≤ level f` if and only if `X ^ k ∣ f.val - X`. -/
theorem le_level_iff_X_pow_dvd {R : Type*} [CommRing R] {f : JenningsGroup R} {k : ℕ} :
    (k : ℕ∞) ≤ level f ↔ X ^ k ∣ f.val - X := by
  rw [level_def, nat_le_order_iff, X_pow_dvd_iff]

/-- Exact finite-level characterization: `level f = (m : ℕ∞)` (`2 ≤ m`) if and only if
`coeff m f.val ≠ 0` and `coeff i f.val = 0` for `2 ≤ i < m`. -/
theorem level_eq_nat_iff {R : Type*} [CommRing R] {f : JenningsGroup R} {m : ℕ} (hm : 2 ≤ m) :
    level f = (m : ℕ∞) ↔ coeff m f.val ≠ 0 ∧ ∀ i, 2 ≤ i → i < m → coeff i f.val = 0 := by
  rw [level_def, order_eq_nat, ← nat_le_order_iff, ← level_def, le_level_iff]
  rw [map_sub, coeff_X, ite_eq_right (by omega), sub_zero]

/-- Equivalence with the `sInf` definition `\min \{i ≥ 2 \mid \alpha_i ≠ 0\}` in `ℕ∞`:
for every `f : JenningsGroup R` (including `f = 1`, where the set is empty and `sInf ∅ = ⊤`),
`level f = sInf {(i : ℕ∞) | ∃ n : ℕ, 2 ≤ n ∧ coeff n f.val ≠ 0 ∧ i = n}`. -/
theorem level_eq_sInf {R : Type*} [CommRing R] (f : JenningsGroup R) :
    level f = sInf {x : ℕ∞ | ∃ i : ℕ, 2 ≤ i ∧ coeff i f.val ≠ 0 ∧ x = (i : ℕ∞)} := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨i, hi2, hne, rfl⟩
    rw [level_def]
    refine order_le i ?_
    rwa [map_sub, coeff_X, ite_eq_right (by omega), sub_zero]
  · by_cases hf : f = 1
    · subst hf
      simp
    · have htop : level f ≠ ⊤ := level_eq_top_iff.not.mpr hf
      set m := (level f).toNat
      have hm_eq : (m : ℕ∞) = level f := ENat.natCast_toNat htop
      have hm2 : 2 ≤ m := by
        have := two_le_level f
        rw [← hm_eq] at this
        exact_mod_cast this
      have hm_ne : coeff m f.val ≠ 0 := by
        exact ((level_eq_nat_iff hm2).mp hm_eq.symm).1
      rw [← hm_eq]
      exact sInf_le ⟨m, hm2, hm_ne, rfl⟩

/-- Level of an elementary series `jenningsElem R n hn α` when `α ≠ 0`. -/
@[simp]
theorem level_jenningsElem_of_ne_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    {α : R} (hα : α ≠ 0) :
    level (jenningsElem R n hn α) = (n : ℕ∞) := by
  rw [level_eq_nat_iff hn]
  refine ⟨by rw [coeff_jenningsElem_self]; exact hα, fun i hi2 hin ↦ ?_⟩
  rw [coeff_jenningsElem, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- Any elementary series `jenningsElem R n hn α` has level at least `n`. -/
theorem le_level_jenningsElem {R : Type*} [CommRing R] (n : ℕ) (hn : 2 ≤ n) (α : R) :
    (n : ℕ∞) ≤ level (jenningsElem R n hn α) := by
  rw [le_level_iff_X_pow_dvd, jenningsElem_val, add_sub_cancel_left]
  exact dvd_mul_left (X ^ n) (C α)

private theorem X_pow_dvd_pow_X_add_sub_two_terms {R : Type*} [CommRing R] (v : R⟦X⟧)
    (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    X ^ (m + 2 * n - 1) ∣
      (X + X ^ n * v) ^ m - X ^ m - C (m : R) * X ^ (m - 1) * (X ^ n * v) -
        C (m.choose 2 : R) * X ^ (m - 2) * (X ^ n * v) ^ 2 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hch : Nat.choose 1 2 = 0 := by decide
    rw [hch]
    simp
  · rw [add_comm X (X ^ n * v), add_pow]
    have hsplit : Finset.range (m + 1) =
        {0, 1, 2} ∪ (Finset.range (m + 1) \ {0, 1, 2}) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_sdiff]
      omega
    have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.range (m + 1) \ {0, 1, 2}) :=
      Finset.disjoint_sdiff
    rw [hsplit, Finset.sum_union hdisj]
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by decide)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right]
    set S : R⟦X⟧ := ∑ x ∈ Finset.range (m + 1) \ {0, 1, 2},
      (X ^ n * v) ^ x * X ^ (m - x) * (m.choose x : R⟦X⟧)
    have hring : X ^ m + (X ^ n * v * X ^ (m - 1) * (m : R⟦X⟧) +
          (X ^ n * v) ^ 2 * X ^ (m - 2) * (m.choose 2 : R⟦X⟧)) + S -
          X ^ m - C (m : R) * X ^ (m - 1) * (X ^ n * v) -
          C (m.choose 2 : R) * X ^ (m - 2) * (X ^ n * v) ^ 2 = S := by
      simp only [map_natCast]
      ring
    rw [hring]
    refine Finset.dvd_sum fun k hk ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hk
    have hk3 : 3 ≤ k := by omega
    have hexp : m + 2 * n - 1 ≤ n * k + (m - k) := by
      have hnk : 2 * n - 1 + k ≤ n * k := by
        have hk' : k = 3 + (k - 3) := by omega
        have hmul_le : 3 * n + (k - 3) * 2 ≤ 3 * n + (k - 3) * n :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (k - 3) hn) (3 * n)
        have hexpand : 3 * n + (k - 3) * n = n * k := by
          nth_rw 2 [hk']
          ring
        omega
      omega
    rw [mul_pow, ← pow_mul]
    have hexp_dvd : X ^ (m + 2 * n - 1) ∣
        X ^ (n * k) * v ^ k * X ^ (m - k) * ((m.choose k : ℕ) : R⟦X⟧) := by
      have hre : X ^ (n * k) * v ^ k * X ^ (m - k) * ((m.choose k : ℕ) : R⟦X⟧) =
          X ^ (n * k + (m - k)) * (v ^ k * ((m.choose k : ℕ) : R⟦X⟧)) := by
        rw [pow_add]
        ring
      rw [hre]
      exact (pow_dvd_pow X hexp).mul_right _
    exact hexp_dvd

private theorem exists_two_term_decomp {R : Type*} [CommRing R] (f : JenningsGroup R)
    (m s : ℕ) (hm : 2 ≤ m) (hs : 1 ≤ s)
    (hf₁ : ∀ i, 2 ≤ i → i < m → coeff i f.val = 0)
    (hf₂ : ∀ i, m < i → i < m + s → coeff i f.val = 0) :
    ∃ r : R⟦X⟧, f.val = X + C (coeff m f.val) * X ^ m +
      C (coeff (m + s) f.val) * X ^ (m + s) + X ^ (m + s + 1) * r := by
  suffices hdvd : X ^ (m + s + 1) ∣
      f.val - (X + C (coeff m f.val) * X ^ m + C (coeff (m + s) f.val) * X ^ (m + s)) by
    obtain ⟨r, hr⟩ := hdvd
    exact ⟨r, by linear_combination hr⟩
  rw [X_pow_dvd_iff]
  intro i hi
  simp only [map_sub, map_add, coeff_X, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [ite_eq_right (by omega : ¬(0 : ℕ) = m), ite_eq_right (by omega : ¬(0 : ℕ) = m + s)]
  rcases eq_or_ne i 1 with rfl | hi1
  · simp [ite_eq_right (by omega : ¬(1 : ℕ) = m), ite_eq_right (by omega : ¬(1 : ℕ) = m + s)]
  rw [ite_eq_right hi1, zero_add]
  rcases eq_or_ne i m with rfl | him
  · rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero, sub_self]
  rcases eq_or_ne i (m + s) with rfl | hims
  · rw [ite_eq_right him, ite_eq_left rfl, zero_add, sub_self]
  rw [ite_eq_right him, ite_eq_right hims, add_zero, sub_zero]
  rcases lt_or_gt_of_ne him with hlt | hgt
  · exact hf₁ i (by omega) hlt
  · exact hf₂ i hgt (by omega)

/-- Two-term asymptotic expansion for formal power series composition in `JenningsGroup R`:
if `f = X + α_m X^m + α_{m+s} X^{m+s} + O(X^{m+s+1})` and
`g = X + β_n X^n + β_{n+r} X^{n+r} + O(X^{n+r+1})` with `2 ≤ m`, `1 ≤ s`, `2 ≤ n`, `1 ≤ r`,
and `t = min s (min r (n - 1))`, then modulo `X ^ (m + n + t)` the product `f * g` equals
`f + g - X + m α_m β_n X^{m+n-1} + (γ₁ + γ₂ + γ₃) X^{m+n+t-1}`. -/
theorem X_pow_dvd_mul_val_sub_expansion {R : Type*} [CommRing R] {f g : JenningsGroup R}
    {m s n r : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hf₁ : ∀ i, 2 ≤ i → i < m → coeff i f.val = 0)
    (hf₂ : ∀ i, m < i → i < m + s → coeff i f.val = 0)
    (hg₁ : ∀ i, 2 ≤ i → i < n → coeff i g.val = 0)
    (hg₂ : ∀ i, n < i → i < n + r → coeff i g.val = 0) :
    let t := min s (min r (n - 1))
    let αm := coeff m f.val
    let αms := coeff (m + s) f.val
    let βn := coeff n g.val
    let βnr := coeff (n + r) g.val
    let γ₁ : R := if t = s then (m + s : R) * αms * βn else 0
    let γ₂ : R := if t = r then (m : R) * αm * βnr else 0
    let γ₃ : R := if t = n - 1 then (m.choose 2 : R) * αm * βn ^ 2 else 0
    X ^ (m + n + t) ∣ (f * g).val -
      (f.val + g.val - X + C ((m : R) * αm * βn) * X ^ (m + n - 1) +
        C (γ₁ + γ₂ + γ₃) * X ^ (m + n + t - 1)) := by
  intro t αm αms βn βnr γ₁ γ₂ γ₃
  have ht_s : t ≤ s := Nat.min_le_left _ _
  have ht_r : t ≤ r := (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)
  have ht_n : t ≤ n - 1 := (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
  obtain ⟨rf, hrf⟩ := exists_two_term_decomp f m s hm hs hf₁ hf₂
  obtain ⟨rg, hrg⟩ := exists_two_term_decomp g n r hn hr hg₁ hg₂
  set vg : R⟦X⟧ := C βn + C βnr * X ^ r + X ^ (r + 1) * rg
  have hg_eq : g.val = X + X ^ n * vg := by
    rw [hrg]
    simp only [vg]
    have h1 : (X : R⟦X⟧) ^ (n + r) = X ^ n * X ^ r := pow_add X n r
    have h2 : (X : R⟦X⟧) ^ (n + r + 1) = X ^ n * X ^ (r + 1) := by
      rw [← pow_add, show n + (r + 1) = n + r + 1 by omega]
    rw [h1, h2]
    ring
  have hfg_diff : (f * g).val - (f.val + g.val - X) =
      C αm * (g.val ^ m - X ^ m) +
      C αms * (g.val ^ (m + s) - X ^ (m + s)) +
      ((X ^ (m + s + 1) * rf).subst g.val - X ^ (m + s + 1) * rf) := by
    rw [JenningsGroup.mul_val]
    conv_lhs => enter [1]; rw [hrf]
    conv_lhs => enter [2, 1, 1]; rw [hrf]
    rw [subst_add g.hasSubst, subst_add g.hasSubst, subst_add g.hasSubst,
      subst_X g.hasSubst, subst_mul g.hasSubst, subst_pow g.hasSubst, subst_X g.hasSubst,
      subst_C, subst_mul g.hasSubst, subst_pow g.hasSubst, subst_X g.hasSubst, subst_C]
    have hC1 : (MvPowerSeries.C αm : R⟦X⟧) = C αm := rfl
    have hC2 : (MvPowerSeries.C αms : R⟦X⟧) = C αms := rfl
    rw [hC1, hC2]
    ring
  have hpiece3 : X ^ (m + n + t) ∣
      (X ^ (m + s + 1) * rf).subst g.val - X ^ (m + s + 1) * rf := by
    rw [subst_mul g.hasSubst, subst_pow g.hasSubst, subst_X g.hasSubst]
    have hdvd_pow : X ^ (m + s + n) ∣ g.val ^ (m + s + 1) - X ^ (m + s + 1) := by
      obtain ⟨w, hw⟩ := X_pow_dvd_pow_X_add_sub_two_terms vg (m + s + 1) n (by omega) hn
      have hsub_eq : g.val ^ (m + s + 1) - X ^ (m + s + 1) =
          C ((m + s + 1 : ℕ) : R) * X ^ (m + s + 1 - 1) * (X ^ n * vg) +
          C ((m + s + 1).choose 2 : R) * X ^ (m + s + 1 - 2) * (X ^ n * vg) ^ 2 +
          X ^ (m + s + 1 + 2 * n - 1) * w := by
        rw [hg_eq]
        linear_combination hw
      rw [hsub_eq]
      refine dvd_add (dvd_add ?_ ?_) ?_
      · rw [mul_assoc, ← mul_assoc (X ^ _), ← pow_add, show m + s + 1 - 1 + n = m + s + n by omega,
          mul_left_comm]
        exact dvd_mul_right _ _
      · rw [mul_pow, ← pow_mul, mul_assoc, ← mul_assoc (X ^ _), ← pow_add,
          show m + s + 1 - 2 + n * 2 = m + s + 1 - 2 + 2 * n by omega, mul_left_comm]
        exact (pow_dvd_pow X (by omega : m + s + n ≤ m + s + 1 - 2 + 2 * n)).trans
          (dvd_mul_right _ _)
      · exact (pow_dvd_pow X (by omega : m + s + n ≤ m + s + 1 + 2 * n - 1)).trans
          (dvd_mul_right _ _)
    have hdvd_rf : X ^ n ∣ rf.subst g.val - rf := by
      obtain ⟨q, hq, -⟩ := exists_subst_add_X_pow_mul rf constantCoeff_X vg (by omega : n ≠ 0)
      use q
      rw [hg_eq, hq, X_subst, add_sub_cancel_left]
    have hsplit_p3 : g.val ^ (m + s + 1) * rf.subst g.val - X ^ (m + s + 1) * rf =
        (g.val ^ (m + s + 1) - X ^ (m + s + 1)) * rf.subst g.val +
        X ^ (m + s + 1) * (rf.subst g.val - rf) := by ring
    rw [hsplit_p3]
    refine (pow_dvd_pow X (by omega : m + n + t ≤ m + s + n)).trans (dvd_add ?_ ?_)
    · exact hdvd_pow.mul_right _
    · obtain ⟨q, hq⟩ := hdvd_rf
      rw [hq, ← mul_assoc, ← pow_add]
      exact (pow_dvd_pow X (by omega : m + s + n ≤ m + s + 1 + n)).mul_right _
  have hpiece2 : X ^ (m + n + t) ∣
      C αms * (g.val ^ (m + s) - X ^ (m + s)) - C γ₁ * X ^ (m + n + t - 1) := by
    obtain ⟨w, hw⟩ := X_pow_dvd_pow_X_add_sub_two_terms vg (m + s) n (by omega) hn
    have hvg_split : X ^ (m + s + n - 1) * vg =
        C βn * X ^ (m + s + n - 1) +
        X ^ (m + s + n) * (C βnr * X ^ (r - 1) + X ^ r * rg) := by
      simp only [vg, mul_add]
      have h1 : X ^ (m + s + n - 1) * C βn = C βn * X ^ (m + s + n - 1) := mul_comm _ _
      have h2 : X ^ (m + s + n - 1) * (C βnr * X ^ r) =
          X ^ (m + s + n) * (C βnr * X ^ (r - 1)) := by
        rw [mul_left_comm, ← pow_add, ← mul_left_comm, ← pow_add,
          show m + s + n - 1 + r = m + s + n + (r - 1) by omega]
      have h3 : X ^ (m + s + n - 1) * (X ^ (r + 1) * rg) =
          X ^ (m + s + n) * (X ^ r * rg) := by
        rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add,
          show m + s + n - 1 + (r + 1) = m + s + n + r by omega]
      rw [h1, h2, h3]
      ring
    have hgms : g.val ^ (m + s) - X ^ (m + s) =
        C ((m + s : ℕ) : R) * (C βn * X ^ (m + s + n - 1) +
          X ^ (m + s + n) * (C βnr * X ^ (r - 1) + X ^ r * rg)) +
        C ((m + s).choose 2 : R) * X ^ (m + s - 2) * (X ^ n * vg) ^ 2 +
        X ^ (m + s + 2 * n - 1) * w := by
      have h1 : g.val ^ (m + s) - X ^ (m + s) =
          C ((m + s : ℕ) : R) * X ^ (m + s - 1) * (X ^ n * vg) +
          C ((m + s).choose 2 : R) * X ^ (m + s - 2) * (X ^ n * vg) ^ 2 +
          X ^ (m + s + 2 * n - 1) * w := by
        rw [hg_eq]
        linear_combination hw
      rw [h1, mul_assoc (C ((m + s : ℕ) : R)), ← mul_assoc (X ^ (m + s - 1)), ← pow_add,
        show m + s - 1 + n = m + s + n - 1 by omega, hvg_split]
    have hdvd_rem2 : X ^ (m + n + t) ∣
        C αms * (C ((m + s : ℕ) : R) * (X ^ (m + s + n) * (C βnr * X ^ (r - 1) + X ^ r * rg)) +
          C ((m + s).choose 2 : R) * X ^ (m + s - 2) * (X ^ n * vg) ^ 2 +
          X ^ (m + s + 2 * n - 1) * w) := by
      refine dvd_mul_of_dvd_right (dvd_add (dvd_add ?_ ?_) ?_) _
      · rw [mul_left_comm]
        exact (pow_dvd_pow X (by omega : m + n + t ≤ m + s + n)).trans (dvd_mul_right _ _)
      · rw [mul_pow, ← pow_mul, mul_assoc, ← mul_assoc (X ^ _), ← pow_add,
          show m + s - 2 + n * 2 = m + s - 2 + 2 * n by omega, mul_left_comm]
        exact (pow_dvd_pow X (by omega : m + n + t ≤ m + s - 2 + 2 * n)).trans
          (dvd_mul_right _ _)
      · exact (pow_dvd_pow X (by omega : m + n + t ≤ m + s + 2 * n - 1)).trans (dvd_mul_right _ _)
    have hlead2 : X ^ (m + n + t) ∣
        C αms * (C ((m + s : ℕ) : R) * (C βn * X ^ (m + s + n - 1))) -
          C γ₁ * X ^ (m + n + t - 1) := by
      dsimp only [γ₁]
      by_cases hts : t = s
      · rw [hts, ite_eq_left rfl]
        have heq : C αms * (C ((m + s : ℕ) : R) * (C βn * X ^ (m + s + n - 1))) -
            C ((m + s : R) * αms * βn) * X ^ (m + n + s - 1) = 0 := by
          rw [show m + s + n - 1 = m + n + s - 1 by omega]
          simp only [Nat.cast_add, map_add, map_mul]
          ring
        rw [heq]
        exact dvd_zero _
      · rw [ite_eq_right hts, map_zero, zero_mul, sub_zero, ← mul_assoc, ← mul_assoc]
        exact (pow_dvd_pow X (by omega : m + n + t ≤ m + s + n - 1)).mul_left _
    have hcomb := dvd_add hlead2 hdvd_rem2
    rw [hgms]
    refine hcomb.trans ⟨1, ?_⟩
    ring
  have hpiece1 : X ^ (m + n + t) ∣
      C αm * (g.val ^ m - X ^ m) - C ((m : R) * αm * βn) * X ^ (m + n - 1) -
        C (γ₂ + γ₃) * X ^ (m + n + t - 1) := by
    obtain ⟨w, hw⟩ := X_pow_dvd_pow_X_add_sub_two_terms vg m n (by omega) hn
    have hvg1 : X ^ (m + n - 1) * vg =
        C βn * X ^ (m + n - 1) + C βnr * X ^ (m + n + r - 1) + X ^ (m + n + r) * rg := by
      simp only [vg, mul_add]
      have h1 : X ^ (m + n - 1) * C βn = C βn * X ^ (m + n - 1) := mul_comm _ _
      have h2 : X ^ (m + n - 1) * (C βnr * X ^ r) = C βnr * X ^ (m + n + r - 1) := by
        rw [mul_left_comm, ← pow_add, show m + n - 1 + r = m + n + r - 1 by omega]
      have h3 : X ^ (m + n - 1) * (X ^ (r + 1) * rg) = X ^ (m + n + r) * rg := by
        rw [← mul_assoc, ← pow_add, show m + n - 1 + (r + 1) = m + n + r by omega]
      rw [h1, h2, h3]
    have hvg2 : X ^ (m - 2) * (X ^ n * vg) ^ 2 =
        C (βn ^ 2) * X ^ (m + 2 * n - 2) +
        X ^ (m + 2 * n - 2 + r) *
          (2 * C βn * (C βnr + X * rg) + X ^ r * (C βnr + X * rg) ^ 2) := by
      have hvg_rw : vg = C βn + X ^ r * (C βnr + X * rg) := by
        simp only [vg, pow_succ]
        ring
      rw [hvg_rw, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add,
        show m - 2 + n * 2 = m + 2 * n - 2 by omega]
      have hsq : (C βn + X ^ r * (C βnr + X * rg)) ^ 2 =
          C (βn ^ 2) + X ^ r * (2 * C βn * (C βnr + X * rg) + X ^ r * (C βnr + X * rg) ^ 2) := by
        rw [map_pow]
        ring
      rw [hsq, mul_add, mul_comm (X ^ (m + 2 * n - 2)) (C (βn ^ 2)), ← mul_assoc, ← pow_add]
    have hgm : g.val ^ m - X ^ m =
        C (m : R) * (C βn * X ^ (m + n - 1) + C βnr * X ^ (m + n + r - 1) +
          X ^ (m + n + r) * rg) +
        C (m.choose 2 : R) * (C (βn ^ 2) * X ^ (m + 2 * n - 2) +
          X ^ (m + 2 * n - 2 + r) *
            (2 * C βn * (C βnr + X * rg) + X ^ r * (C βnr + X * rg) ^ 2)) +
        X ^ (m + 2 * n - 1) * w := by
      have h1 : g.val ^ m - X ^ m =
          C (m : R) * X ^ (m - 1) * (X ^ n * vg) +
          C (m.choose 2 : R) * X ^ (m - 2) * (X ^ n * vg) ^ 2 +
          X ^ (m + 2 * n - 1) * w := by
        rw [hg_eq]
        linear_combination hw
      rw [h1, mul_assoc (C (m : R)), ← mul_assoc (X ^ (m - 1)), ← pow_add,
        show m - 1 + n = m + n - 1 by omega, hvg1, mul_assoc (C (m.choose 2 : R)), hvg2]
    have hlead_γ₂ : X ^ (m + n + t) ∣
        C αm * (C (m : R) * (C βnr * X ^ (m + n + r - 1))) - C γ₂ * X ^ (m + n + t - 1) := by
      dsimp only [γ₂]
      by_cases htr : t = r
      · rw [htr, ite_eq_left rfl]
        have heq : C αm * (C (m : R) * (C βnr * X ^ (m + n + r - 1))) -
            C ((m : R) * αm * βnr) * X ^ (m + n + r - 1) = 0 := by
          simp only [map_mul]
          ring
        rw [heq]
        exact dvd_zero _
      · rw [ite_eq_right htr, map_zero, zero_mul, sub_zero, ← mul_assoc, ← mul_assoc]
        exact (pow_dvd_pow X (by omega : m + n + t ≤ m + n + r - 1)).mul_left _
    have hlead_γ₃ : X ^ (m + n + t) ∣
        C αm * (C (m.choose 2 : R) * (C (βn ^ 2) * X ^ (m + 2 * n - 2))) -
          C γ₃ * X ^ (m + n + t - 1) := by
      dsimp only [γ₃]
      by_cases htn : t = n - 1
      · rw [htn, ite_eq_left rfl, show m + n + (n - 1) - 1 = m + 2 * n - 2 by omega]
        have heq : C αm * (C (m.choose 2 : R) * (C (βn ^ 2) * X ^ (m + 2 * n - 2))) -
            C ((m.choose 2 : R) * αm * βn ^ 2) * X ^ (m + 2 * n - 2) = 0 := by
          simp only [map_mul]
          ring
        rw [heq]
        exact dvd_zero _
      · rw [ite_eq_right htn, map_zero, zero_mul, sub_zero, ← mul_assoc, ← mul_assoc]
        exact (pow_dvd_pow X (by omega : m + n + t ≤ m + 2 * n - 2)).mul_left _
    have hdvd_rem1 : X ^ (m + n + t) ∣
        C αm * (C (m : R) * (X ^ (m + n + r) * rg) +
          C (m.choose 2 : R) * (X ^ (m + 2 * n - 2 + r) *
            (2 * C βn * (C βnr + X * rg) + X ^ r * (C βnr + X * rg) ^ 2)) +
          X ^ (m + 2 * n - 1) * w) := by
      refine dvd_mul_of_dvd_right (dvd_add (dvd_add ?_ ?_) ?_) _
      · rw [mul_left_comm]
        exact (pow_dvd_pow X (by omega : m + n + t ≤ m + n + r)).trans (dvd_mul_right _ _)
      · rw [mul_left_comm]
        exact (pow_dvd_pow X (by omega : m + n + t ≤ m + 2 * n - 2 + r)).trans
          (dvd_mul_right _ _)
      · exact (pow_dvd_pow X (by omega : m + n + t ≤ m + 2 * n - 1)).trans (dvd_mul_right _ _)
    have hcomb1 := dvd_add (dvd_add hlead_γ₂ hlead_γ₃) hdvd_rem1
    rw [hgm]
    refine hcomb1.trans ⟨1, ?_⟩
    simp only [map_add, map_mul]
    ring
  have hall := dvd_add (dvd_add hpiece1 hpiece2) hpiece3
  have hrearr : (f * g).val - (f.val + g.val - X + C ((m : R) * αm * βn) * X ^ (m + n - 1) +
      C (γ₁ + γ₂ + γ₃) * X ^ (m + n + t - 1)) =
      (C αm * (g.val ^ m - X ^ m) - C ((m : R) * αm * βn) * X ^ (m + n - 1) -
        C (γ₂ + γ₃) * X ^ (m + n + t - 1)) +
      (C αms * (g.val ^ (m + s) - X ^ (m + s)) - C γ₁ * X ^ (m + n + t - 1)) +
      ((X ^ (m + s + 1) * rf).subst g.val - X ^ (m + s + 1) * rf) := by
    have hsub : (f * g).val - (f.val + g.val - X) -
        (C ((m : R) * αm * βn) * X ^ (m + n - 1) + C (γ₁ + γ₂ + γ₃) * X ^ (m + n + t - 1)) =
        (f * g).val - (f.val + g.val - X + C ((m : R) * αm * βn) * X ^ (m + n - 1) +
        C (γ₁ + γ₂ + γ₃) * X ^ (m + n + t - 1)) := by ring
    rw [← hsub, hfg_diff]
    have hγ : C (γ₁ + γ₂ + γ₃) = C γ₁ + C (γ₂ + γ₃) := by rw [← map_add, add_assoc]
    rw [hγ]
    ring
  rw [hrearr]
  exact hall

/-- Simplified composition congruence: if `(m : ℕ∞) ≤ level f` and `(n : ℕ∞) ≤ level g` with
`2 ≤ m` and `2 ≤ n`, then `X ^ (m + n) ∣ (f * g).val - (f.val + g.val - X +
C (m * coeff m f.val * coeff n g.val) * X ^ (m + n - 1))`. -/
theorem X_pow_dvd_mul_val_sub_first {R : Type*} [CommRing R] {f g : JenningsGroup R}
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hf : (m : ℕ∞) ≤ level f) (hg : (n : ℕ∞) ≤ level g) :
    X ^ (m + n) ∣ (f * g).val -
      (f.val + g.val - X + C ((m : R) * coeff m f.val * coeff n g.val) * X ^ (m + n - 1)) := by
  have hexp := X_pow_dvd_mul_val_sub_expansion (f := f) (g := g)
    (m := m) (s := 1) (n := n) (r := 1) hm le_rfl hn le_rfl
    (fun i hi2 him ↦ le_level_iff.mp hf i hi2 him) (fun i h1 h2 ↦ by omega)
    (fun i hi2 hin ↦ le_level_iff.mp hg i hi2 hin) (fun i h1 h2 ↦ by omega)
  dsimp only at hexp
  have hmin : min 1 (min 1 (n - 1)) = 1 := by omega
  rw [hmin] at hexp
  have hdvd2 : X ^ (m + n) ∣
      C ((if 1 = 1 then (m + 1 : R) * coeff (m + 1) f.val * coeff n g.val else 0) +
        (if 1 = 1 then (m : R) * coeff m f.val * coeff (n + 1) g.val else 0) +
        (if 1 = n - 1 then (m.choose 2 : R) * coeff m f.val * coeff n g.val ^ 2 else 0)) *
        X ^ (m + n + 1 - 1) := by
    rw [show m + n + 1 - 1 = m + n by omega]
    exact dvd_mul_left _ _
  have hdvd1 := (pow_dvd_pow X (by omega : m + n ≤ m + n + 1)).trans hexp
  have hdvd1' : X ^ (m + n) ∣ (f * g).val -
      (f.val + g.val - X + C ((m : R) * coeff m f.val * coeff n g.val) * X ^ (m + n - 1) +
        C ((if 1 = 1 then ((m : R) + 1) * coeff (m + 1) f.val * coeff n g.val else 0) +
          (if 1 = 1 then (m : R) * coeff m f.val * coeff (n + 1) g.val else 0) +
          (if 1 = n - 1 then (m.choose 2 : R) * coeff m f.val * coeff n g.val ^ 2 else 0)) *
          X ^ (m + n + 1 - 1)) := by
    simpa only [Nat.cast_one] using hdvd1
  have hsub : (f * g).val -
      (f.val + g.val - X + C ((m : R) * coeff m f.val * coeff n g.val) * X ^ (m + n - 1)) =
      ((f * g).val - (f.val + g.val - X + C ((m : R) * coeff m f.val * coeff n g.val) *
        X ^ (m + n - 1) +
        C ((if 1 = 1 then ((m : R) + 1) * coeff (m + 1) f.val * coeff n g.val else 0) +
          (if 1 = 1 then (m : R) * coeff m f.val * coeff (n + 1) g.val else 0) +
          (if 1 = n - 1 then (m.choose 2 : R) * coeff m f.val * coeff n g.val ^ 2 else 0)) *
          X ^ (m + n + 1 - 1))) +
      C ((if 1 = 1 then ((m : R) + 1) * coeff (m + 1) f.val * coeff n g.val else 0) +
        (if 1 = 1 then (m : R) * coeff m f.val * coeff (n + 1) g.val else 0) +
        (if 1 = n - 1 then (m.choose 2 : R) * coeff m f.val * coeff n g.val ^ 2 else 0)) *
        X ^ (m + n + 1 - 1) := by ring
  rw [hsub]
  exact dvd_add hdvd1' (by simpa only [Nat.cast_one] using hdvd2)

/-- Modulo `X ^ (m + n - 1)`, composition in `JenningsGroup R` acts linearly as `f + g - X` for
elements of levels at least `m` and `n` (`2 ≤ m`, `2 ≤ n`). -/
theorem X_pow_dvd_mul_val_sub {R : Type*} [CommRing R] {f g : JenningsGroup R}
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hf : (m : ℕ∞) ≤ level f) (hg : (n : ℕ∞) ≤ level g) :
    X ^ (m + n - 1) ∣ (f * g).val - (f.val + g.val - X) := by
  have h1 := (pow_dvd_pow X (by omega : m + n - 1 ≤ m + n)).trans
    (X_pow_dvd_mul_val_sub_first hm hn hf hg)
  have h2 : X ^ (m + n - 1) ∣
      C ((m : R) * coeff m f.val * coeff n g.val) * X ^ (m + n - 1) := dvd_mul_left _ _
  exact (dvd_add h1 h2).trans ⟨1, by ring⟩

/-- Exact degree `m + n - 1` coefficient of `(f * g).val` for `(m : ℕ∞) ≤ level f` and
`(n : ℕ∞) ≤ level g` (`2 ≤ m`, `2 ≤ n`). -/
theorem coeff_mul_add_sub_one {R : Type*} [CommRing R] {f g : JenningsGroup R}
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hf : (m : ℕ∞) ≤ level f) (hg : (n : ℕ∞) ≤ level g) :
    coeff (m + n - 1) (f * g).val =
      coeff (m + n - 1) f.val + coeff (m + n - 1) g.val +
        (m : R) * coeff m f.val * coeff n g.val := by
  have h := X_pow_dvd_iff.mp (X_pow_dvd_mul_val_sub_first hm hn hf hg)
    (m + n - 1) (by omega)
  rw [map_sub, map_add, map_sub, map_add, coeff_X, ite_eq_right (by omega),
    coeff_C_mul, coeff_X_pow_self, mul_one, sub_zero, sub_eq_zero] at h
  exact h

/-- Below degree `m + n - 1`, the coefficients of `(f * g).val` equal `coeff i f.val +
coeff i g.val - coeff i X` when `(m : ℕ∞) ≤ level f` and `(n : ℕ∞) ≤ level g`. -/
theorem coeff_mul_of_lt_add_sub_one {R : Type*} [CommRing R] {f g : JenningsGroup R}
    {m n i : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hf : (m : ℕ∞) ≤ level f) (hg : (n : ℕ∞) ≤ level g)
    (hi : i < m + n - 1) :
    coeff i (f * g).val = coeff i f.val + coeff i g.val - coeff i X := by
  have h := X_pow_dvd_iff.mp (X_pow_dvd_mul_val_sub hm hn hf hg) i hi
  rwa [map_sub, map_sub, map_add, sub_eq_zero] at h

/-- The integer constant `C(m, n) = \binom{m}{2} - (m - n)(m + n - 1)` governing the second
non-vanishing term of the commutator `[f, g]`. -/
def commutatorConst (m n : ℕ) : ℤ :=
  (m.choose 2 : ℤ) - ((m : ℤ) - (n : ℤ)) * ((m : ℤ) + (n : ℤ) - 1)

/-- Explicit unfolding of `commutatorConst`. -/
theorem commutatorConst_def (m n : ℕ) :
    commutatorConst m n = (m.choose 2 : ℤ) - ((m : ℤ) - (n : ℤ)) * ((m : ℤ) + (n : ℤ) - 1) := rfl

/-! ### Level of products, inverses, powers, and commutators -/

/-- Level of a product: `\min(\mathrm{lvl}(f), \mathrm{lvl}(g)) ≤ \mathrm{lvl}(f * g)`. -/
theorem min_level_le_level_mul {R : Type*} [CommRing R] (f g : JenningsGroup R) :
    min (level f) (level g) ≤ level (f * g) := by
  have hsplit : (f * g).val - X = (f.val - X).subst g.val + (g.val - X) := by
    rw [JenningsGroup.mul_val, subst_sub g.hasSubst, subst_X g.hasSubst]
    ring
  rw [level_def (f * g), hsplit, level_def f, level_def g]
  refine le_trans ?_ (min_order_le_order_add _ _)
  exact min_le_min_right _ (le_order_subst_left' g.constantCoeff_val)

/-- First-order inverse expansion: if `(m : ℕ∞) ≤ level f` (`2 ≤ m`), then
`X ^ (2 * m - 1) ∣ (f⁻¹).val - (2 * X - f.val)`. -/
theorem X_pow_dvd_inv_val_sub {R : Type*} [CommRing R] {f : JenningsGroup R}
    {m : ℕ} (hm : 2 ≤ m) (hf : (m : ℕ∞) ≤ level f) :
    X ^ (2 * m - 1) ∣ (f⁻¹).val - (2 * X - f.val) := by
  have hfinv : (m : ℕ∞) ≤ level f⁻¹ := by
    rw [le_level_iff]
    intro i hi2 him
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      have hk : (i : ℕ∞) ≤ level f⁻¹ := le_level_iff.mpr fun j hj2 hji ↦ ih j hji hj2 (by omega)
      have hmul := coeff_mul_of_lt_add_sub_one hm hi2 hf hk (i := i) (by omega)
      rw [mul_inv_cancel, JenningsGroup.one_val, coeff_X, ite_eq_right (by omega),
        le_level_iff.mp hf i hi2 him, zero_add, sub_zero] at hmul
      exact hmul.symm
  have hdvd := X_pow_dvd_mul_val_sub hm hm hf hfinv
  rw [mul_inv_cancel, JenningsGroup.one_val, show m + m - 1 = 2 * m - 1 by omega] at hdvd
  exact (dvd_neg.mpr hdvd).trans ⟨1, by ring⟩

/-- Inversion preserves level: `level f⁻¹ = level f`. -/
@[simp]
theorem level_inv {R : Type*} [CommRing R] (f : JenningsGroup R) :
    level f⁻¹ = level f := by
  have hle (h : JenningsGroup R) : level h ≤ level h⁻¹ := by
    rcases eq_or_ne h 1 with rfl | hh
    · simp
    · have htop : level h ≠ ⊤ := level_eq_top_iff.not.mpr hh
      set m := (level h).toNat
      have hm_eq : (m : ℕ∞) = level h := ENat.natCast_toNat htop
      have hm2 : 2 ≤ m := by
        have := two_le_level h
        rw [← hm_eq] at this
        exact_mod_cast this
      rw [← hm_eq, le_level_iff_X_pow_dvd]
      have hdvd := (pow_dvd_pow X (by omega : m ≤ 2 * m - 1)).trans
        (X_pow_dvd_inv_val_sub hm2 (hm_eq.le))
      have hdvd_f : X ^ m ∣ h.val - X := le_level_iff_X_pow_dvd.mp hm_eq.le
      exact (dvd_sub hdvd hdvd_f).trans ⟨1, by ring⟩
  exact le_antisymm (by simpa using hle f⁻¹) (hle f)

/-- First-order expansion of integer powers: for any `f : JenningsGroup R`, `(m : ℕ∞) ≤ level f`
(`2 ≤ m`), and `l : ℤ`, `X ^ (2 * m - 1)` divides `(f ^ l).val - (l • f.val - (l - 1) • X)`. -/
theorem X_pow_dvd_zpow_val_sub {R : Type*} [CommRing R] {f : JenningsGroup R}
    {m : ℕ} (hm : 2 ≤ m) (hf : (m : ℕ∞) ≤ level f) (l : ℤ) :
    X ^ (2 * m - 1) ∣ (f ^ l).val - (l • f.val - (l - 1) • X) := by
  have hnat (k : ℕ) : (m : ℕ∞) ≤ level (f ^ k) ∧
      X ^ (2 * m - 1) ∣ (f ^ k).val - ((k : ℤ) • f.val - ((k : ℤ) - 1) • X) := by
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp
    | succ k ih =>
      have hlvl : (m : ℕ∞) ≤ level (f ^ (k + 1)) := by
        rw [pow_succ]
        exact le_trans (le_min ih.1 hf) (min_level_le_level_mul _ _)
      refine ⟨hlvl, ?_⟩
      rw [pow_succ]
      have hmul := X_pow_dvd_mul_val_sub hm hm ih.1 hf
      rw [show m + m - 1 = 2 * m - 1 by omega] at hmul
      have hmod : (f ^ k * f).val - ((f ^ k).val + f.val - X) +
          ((f ^ k).val - ((k : ℤ) • f.val - ((k : ℤ) - 1) • X)) =
          (f ^ k * f).val - (((k + 1 : ℕ) : ℤ) • f.val - (((k + 1 : ℕ) : ℤ) - 1) • X) := by
        push_cast
        simp only [add_smul, sub_smul, one_smul]
        abel
      have hdvd := dvd_add hmul ih.2
      rw [hmod] at hdvd
      exact hdvd
  rcases Int.eq_nat_or_neg l with ⟨k, rfl | rfl⟩
  · exact (hnat k).2
  · rw [zpow_neg]
    have hfk := hnat k
    have hinv := X_pow_dvd_inv_val_sub hm hfk.1
    have hmod : ((f ^ k)⁻¹).val - (2 * X - (f ^ k).val) -
        ((f ^ k).val - ((k : ℤ) • f.val - ((k : ℤ) - 1) • X)) =
        ((f ^ k)⁻¹).val - ((-(k : ℤ)) • f.val - ((-(k : ℤ) - 1) • X)) := by
      have h2 : (2 : ℤ) • (X : R⟦X⟧) = 2 * X := by
        rw [two_zsmul]
        ring
      rw [← h2]
      simp only [neg_smul, sub_smul, one_smul]
      abel
    have hdvd := dvd_sub hinv hfk.2
    rw [hmod] at hdvd
    simpa using hdvd

/-- First-order expansion of natural powers: for `(m : ℕ∞) ≤ level f` (`2 ≤ m`) and `l : ℕ`,
`X ^ (2 * m - 1)` divides `(f ^ l).val - ((l : ℤ) • f.val - ((l : ℤ) - 1) • X)`. -/
theorem X_pow_dvd_pow_val_sub {R : Type*} [CommRing R] {f : JenningsGroup R}
    {m : ℕ} (hm : 2 ≤ m) (hf : (m : ℕ∞) ≤ level f) (l : ℕ) :
    X ^ (2 * m - 1) ∣ (f ^ l).val - ((l : ℤ) • f.val - ((l : ℤ) - 1) • X) := by
  simpa using X_pow_dvd_zpow_val_sub hm hf (l : ℤ)

/-- Over a torsion-free domain (`[IsDomain R] [CharZero R]`), taking any nonzero integer power
preserves the level: `level (f ^ l) = level f` for `l ≠ 0`. -/
theorem level_zpow {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (f : JenningsGroup R) {l : ℤ} (hl : l ≠ 0) :
    level (f ^ l) = level f := by
  rcases eq_or_ne f 1 with rfl | hf
  · simp
  · have htop : level f ≠ ⊤ := level_eq_top_iff.not.mpr hf
    set m := (level f).toNat
    have hm_eq : (m : ℕ∞) = level f := ENat.natCast_toNat htop
    have hm2 : 2 ≤ m := by
      have := two_le_level f
      rw [← hm_eq] at this
      exact_mod_cast this
    obtain ⟨hm_ne, hm_lt⟩ := (level_eq_nat_iff hm2).mp hm_eq.symm
    rw [← hm_eq, level_eq_nat_iff hm2]
    have hdvd := X_pow_dvd_zpow_val_sub hm2 hm_eq.le l
    have hcoeff (i : ℕ) (hi : i < 2 * m - 1) :
        coeff i (f ^ l).val = l • coeff i f.val - (l - 1) • coeff i X := by
      have h0 := X_pow_dvd_iff.mp hdvd i hi
      rwa [map_sub, map_sub, map_zsmul, map_zsmul, sub_eq_zero] at h0
    refine ⟨?_, fun i hi2 him ↦ ?_⟩
    · rw [hcoeff m (by omega), coeff_X, ite_eq_right (by omega), smul_zero, sub_zero, zsmul_eq_mul]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hl) hm_ne
    · rw [hcoeff i (by omega), hm_lt i hi2 him, coeff_X, ite_eq_right (by omega),
        smul_zero, smul_zero, sub_zero]

/-- Over a torsion-free domain (`[IsDomain R] [CharZero R]`), taking any positive natural power
preserves the level: `level (f ^ l) = level f` for `0 < l`. -/
theorem level_pow {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (f : JenningsGroup R) {l : ℕ} (hl : 0 < l) :
    level (f ^ l) = level f := by
  simpa using level_zpow f (Int.natCast_ne_zero.mpr hl.ne')

/-- Two-term commutator asymptotic expansion:
if `f = X + α_m X^m + α_{m+s} X^{m+s} + O(X^{m+s+1})` and
`g = X + β_n X^n + β_{n+r} X^{n+r} + O(X^{n+r+1})` with `2 ≤ n`, `n < m`, `n ≤ s`, and `s < r`,
then modulo `X ^ (m + 2 * (n - 1) + 1)` the commutator `⁅f, g⁆` equals
`X + (m - n) α_m β_n X^{m+n-1} + C(m, n) α_m β_n^2 X^{m+2(n-1)}`. -/
theorem X_pow_dvd_commutator_val_sub_expansion {R : Type*} [CommRing R] {f g : JenningsGroup R}
    {m s n r : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hns : n ≤ s) (hsr : s < r)
    (hf₁ : ∀ i, 2 ≤ i → i < m → coeff i f.val = 0)
    (hf₂ : ∀ i, m < i → i < m + s → coeff i f.val = 0)
    (hg₁ : ∀ i, 2 ≤ i → i < n → coeff i g.val = 0)
    (hg₂ : ∀ i, n < i → i < n + r → coeff i g.val = 0) :
    let αm := coeff m f.val
    let βn := coeff n g.val
    X ^ (m + 2 * (n - 1) + 1) ∣ ⁅f, g⁆.val -
      (X + C (((m : ℤ) - (n : ℤ)) • (αm * βn)) * X ^ (m + n - 1) +
        C (commutatorConst m n • (αm * βn ^ 2)) * X ^ (m + 2 * (n - 1))) := by
  intro αm βn
  have hm : 2 ≤ m := by omega
  have hs : 1 ≤ s := by omega
  have hr : 1 ≤ r := by omega
  set N := m + 2 * (n - 1) + 1
  have hfg := X_pow_dvd_mul_val_sub_expansion hm hs hn hr hf₁ hf₂ hg₁ hg₂
  dsimp only at hfg
  have ht1 : min s (min r (n - 1)) = n - 1 := by omega
  rw [ht1, ite_eq_right (by omega : ¬n - 1 = s), ite_eq_right (by omega : ¬n - 1 = r),
    ite_eq_left rfl, zero_add, zero_add,
    show m + n + (n - 1) - 1 = m + 2 * (n - 1) by omega,
    show m + n + (n - 1) = N by omega] at hfg
  have hgf_raw := X_pow_dvd_mul_val_sub_expansion hn hr hm hs hg₁ hg₂ hf₁ hf₂
  dsimp only at hgf_raw
  have ht2_ge : N ≤ n + m + min r (min s (m - 1)) := by omega
  have ht2_term : N ≤ n + m + min r (min s (m - 1)) - 1 := by omega
  have hgf : X ^ N ∣ (g * f).val -
      (g.val + f.val - X + C ((n : R) * βn * αm) * X ^ (m + n - 1)) := by
    have h1 := (pow_dvd_pow X ht2_ge).trans hgf_raw
    have h2 : X ^ N ∣ C ((if min r (min s (m - 1)) = r then
          (n + r : R) * coeff (n + r) g.val * αm else 0) +
        (if min r (min s (m - 1)) = s then (n : R) * βn * coeff (m + s) f.val else 0) +
        (if min r (min s (m - 1)) = m - 1 then (n.choose 2 : R) * βn * αm ^ 2 else 0)) *
        X ^ (n + m + min r (min s (m - 1)) - 1) :=
      (pow_dvd_pow X ht2_term).mul_left _
    have hcomb := dvd_add h1 h2
    rw [show n + m - 1 = m + n - 1 by omega] at hcomb
    exact hcomb.trans ⟨1, by ring⟩
  set c1 : R := ((m : ℤ) - (n : ℤ)) • (αm * βn)
  set c2 : R := commutatorConst m n • (αm * βn ^ 2)
  set P : R⟦X⟧ := X + C c1 * X ^ (m + n - 1) + C c2 * X ^ (m + 2 * (n - 1))
  have hgf_lvl_n : (n : ℕ∞) ≤ level (g * f) := by
    have hf_lvl : (m : ℕ∞) ≤ level f := le_level_iff.mpr hf₁
    have hg_lvl : (n : ℕ∞) ≤ level g := le_level_iff.mpr hg₁
    have hmin_eq : min (level g) (level f) ≥ (n : ℕ∞) :=
      le_min hg_lvl (le_trans (Nat.cast_le.mpr hnm.le) hf_lvl)
    exact le_trans hmin_eq (min_level_le_level_mul g f)
  have hgf_coeff_n : coeff n (g * f).val = βn := by
    have hf_lvl : (m : ℕ∞) ≤ level f := le_level_iff.mpr hf₁
    have hg_lvl : (n : ℕ∞) ≤ level g := le_level_iff.mpr hg₁
    have hc := coeff_mul_of_lt_add_sub_one hn hm hg_lvl hf_lvl (i := n) (by omega)
    rw [hf₁ n hn hnm, coeff_X, ite_eq_right (by omega), add_zero, sub_zero] at hc
    exact hc
  obtain ⟨vgf, hvgf⟩ := le_level_iff_X_pow_dvd.mp hgf_lvl_n
  have hgf_eq : (g * f).val = X + X ^ n * vgf := by linear_combination hvgf
  have hvgf0 : constantCoeff vgf = βn := by
    have hc := congrArg (coeff n) hgf_eq
    rwa [map_add, coeff_X, ite_eq_right (by omega), zero_add, coeff_X_pow_mul',
      ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hgf_coeff_n,
      eq_comm] at hc
  obtain ⟨vgf1, hvgf1⟩ : X ∣ vgf - C βn := by
    rw [X_dvd_iff, map_sub, hvgf0, constantCoeff_C, sub_self]
  have hvgf_split : vgf = C βn + X * vgf1 := by linear_combination hvgf1
  have hpow1 : X ^ N ∣ (g * f).val ^ (m + n - 1) -
      (X ^ (m + n - 1) + C ((m + n - 1 : ℕ) : R) * C βn * X ^ (m + 2 * (n - 1))) := by
    obtain ⟨w1, hw1⟩ := X_pow_dvd_pow_X_add_sub_two_terms vgf (m + n - 1) n (by omega) hn
    have h1 : (g * f).val ^ (m + n - 1) - X ^ (m + n - 1) =
        C ((m + n - 1 : ℕ) : R) * X ^ (m + n - 1 - 1) * (X ^ n * vgf) +
        C ((m + n - 1).choose 2 : R) * X ^ (m + n - 1 - 2) * (X ^ n * vgf) ^ 2 +
        X ^ (m + n - 1 + 2 * n - 1) * w1 := by
      rw [hgf_eq]
      linear_combination hw1
    have hlin : C ((m + n - 1 : ℕ) : R) * X ^ (m + n - 1 - 1) * (X ^ n * vgf) =
        C ((m + n - 1 : ℕ) : R) * C βn * X ^ (m + 2 * (n - 1)) +
        C ((m + n - 1 : ℕ) : R) * X ^ N * vgf1 := by
      rw [hvgf_split, mul_assoc (C ((m + n - 1 : ℕ) : R)), ← mul_assoc (X ^ _), ← pow_add,
        show m + n - 1 - 1 + n = m + 2 * (n - 1) by omega, mul_add, mul_add]
      have ha : X ^ (m + 2 * (n - 1)) * C βn = C βn * X ^ (m + 2 * (n - 1)) := mul_comm _ _
      have hb : X ^ (m + 2 * (n - 1)) * (X * vgf1) = X ^ N * vgf1 := by
        rw [← mul_assoc, ← pow_succ, show m + 2 * (n - 1) + 1 = N by omega]
      rw [ha, hb]
      ring
    have hsub_eq : (g * f).val ^ (m + n - 1) -
        (X ^ (m + n - 1) + C ((m + n - 1 : ℕ) : R) * C βn * X ^ (m + 2 * (n - 1))) =
        C ((m + n - 1 : ℕ) : R) * X ^ N * vgf1 +
        C ((m + n - 1).choose 2 : R) * X ^ (m + n - 1 - 2) * (X ^ n * vgf) ^ 2 +
        X ^ (m + n - 1 + 2 * n - 1) * w1 := by
      linear_combination h1 + hlin
    rw [hsub_eq]
    refine dvd_add (dvd_add ?_ ?_) ?_
    · rw [mul_assoc, mul_left_comm]
      exact dvd_mul_right _ _
    · rw [mul_pow, ← pow_mul, mul_assoc, ← mul_assoc (X ^ _), ← pow_add,
        show m + n - 1 - 2 + n * 2 = m + n - 1 - 2 + 2 * n by omega, mul_left_comm]
      exact (pow_dvd_pow X (by omega : N ≤ m + n - 1 - 2 + 2 * n)).trans (dvd_mul_right _ _)
    · exact (pow_dvd_pow X (by omega : N ≤ m + n - 1 + 2 * n - 1)).trans (dvd_mul_right _ _)
  have hpow2 : X ^ N ∣ (g * f).val ^ (m + 2 * (n - 1)) - X ^ (m + 2 * (n - 1)) := by
    obtain ⟨w2, hw2⟩ := X_pow_dvd_pow_X_add_sub_two_terms vgf (m + 2 * (n - 1)) n (by omega) hn
    have hsub_eq : (g * f).val ^ (m + 2 * (n - 1)) - X ^ (m + 2 * (n - 1)) =
        C ((m + 2 * (n - 1) : ℕ) : R) * X ^ (m + 2 * (n - 1) - 1) * (X ^ n * vgf) +
        C ((m + 2 * (n - 1)).choose 2 : R) * X ^ (m + 2 * (n - 1) - 2) * (X ^ n * vgf) ^ 2 +
        X ^ (m + 2 * (n - 1) + 2 * n - 1) * w2 := by
      rw [hgf_eq]
      linear_combination hw2
    rw [hsub_eq]
    refine dvd_add (dvd_add ?_ ?_) ?_
    · rw [mul_assoc, ← mul_assoc (X ^ _), ← pow_add, mul_left_comm]
      exact (pow_dvd_pow X (by omega : N ≤ m + 2 * (n - 1) - 1 + n)).trans (dvd_mul_right _ _)
    · rw [mul_pow, ← pow_mul, mul_assoc, ← mul_assoc (X ^ _), ← pow_add,
        show m + 2 * (n - 1) - 2 + n * 2 = m + 2 * (n - 1) - 2 + 2 * n by omega, mul_left_comm]
      exact (pow_dvd_pow X (by omega : N ≤ m + 2 * (n - 1) - 2 + 2 * n)).trans (dvd_mul_right _ _)
    · exact (pow_dvd_pow X (by omega : N ≤ m + 2 * (n - 1) + 2 * n - 1)).trans
        (dvd_mul_right _ _)
  have hP_subst : P.subst (g * f).val =
      (g * f).val + C c1 * (g * f).val ^ (m + n - 1) + C c2 * (g * f).val ^ (m + 2 * (n - 1)) := by
    simp only [P]
    rw [subst_add (g * f).hasSubst, subst_add (g * f).hasSubst, subst_X (g * f).hasSubst,
      subst_mul (g * f).hasSubst, subst_pow (g * f).hasSubst, subst_X (g * f).hasSubst, subst_C,
      subst_mul (g * f).hasSubst, subst_pow (g * f).hasSubst, subst_X (g * f).hasSubst, subst_C]
    rfl
  have hdiff_comp : X ^ N ∣ (f * g).val - P.subst (g * f).val := by
    rw [hP_subst]
    have hcomb := dvd_sub hfg (dvd_add hgf (dvd_add (hpow1.mul_left (C c1))
      (hpow2.mul_left (C c2))))
    refine hcomb.trans ⟨1, ?_⟩
    have hc1_eq : (n : R) * βn * αm + c1 = (m : R) * αm * βn := by
      simp only [c1, zsmul_eq_mul, Int.cast_sub, Int.cast_natCast]
      ring
    have hc2_eq : c1 * (((m + n - 1 : ℕ) : R) * βn) + c2 = (m.choose 2 : R) * αm * βn ^ 2 := by
      simp only [c1, c2, commutatorConst_def, zsmul_eq_mul, Int.cast_sub, Int.cast_mul,
        Int.cast_add, Int.cast_one, Int.cast_natCast, Nat.cast_sub (by omega : 1 ≤ m + n),
        Nat.cast_add, Nat.cast_one]
      ring
    have hC1 : C ((n : R) * βn * αm) + C c1 = C ((m : R) * αm * βn) := by
      rw [← map_add, hc1_eq]
    have hC2 : C c1 * (C ((m + n - 1 : ℕ) : R) * C βn) + C c2 =
        C ((m.choose 2 : R) * αm * βn ^ 2) := by
      rw [← map_mul, ← map_mul, ← map_add, hc2_eq]
    linear_combination -X ^ (m + n - 1) * hC1 - X ^ (m + 2 * (n - 1)) * hC2
  have hcomm_eq : PowerSeries.subst ((g * f)⁻¹).val (f * g).val = ⁅f, g⁆.val := by
    rw [← JenningsGroup.mul_val]
    have heq : f * g * (g * f)⁻¹ = ⁅f, g⁆ := by
      rw [← commutatorElement_mul_swap f g, mul_inv_cancel_right]
    rw [heq]
  have hP_cancel : PowerSeries.subst ((g * f)⁻¹).val (PowerSeries.subst (g * f).val P) = P := by
    rw [PowerSeries.subst_comp_subst_apply (g * f).hasSubst (g * f)⁻¹.hasSubst P,
      JenningsGroup.subst_inv_right, X_subst]
  have hdvd_final := X_pow_dvd_subst ((g * f)⁻¹).constantCoeff_val hdiff_comp
  have hsub_s : PowerSeries.subst ((g * f)⁻¹).val (f * g).val -
      PowerSeries.subst ((g * f)⁻¹).val (PowerSeries.subst (g * f).val P) =
      PowerSeries.subst ((g * f)⁻¹).val ((f * g).val - PowerSeries.subst (g * f).val P) :=
    (PowerSeries.subst_sub (g * f)⁻¹.hasSubst _ _).symm
  rw [hcomm_eq, hP_cancel] at hsub_s
  rw [hsub_s]
  exact hdvd_final

/-- Specialization of the commutator expansion to elementary series `jenningsElem`:
for `2 ≤ n` and `n < m`, modulo `X ^ (m + 2 * (n - 1) + 1)` the commutator
`⁅jenningsElem R m hm α, jenningsElem R n hn β⁆` equals
`X + (m - n) α β X^{m+n-1} + C(m, n) α β^2 X^{m+2(n-1)}`. -/
theorem X_pow_dvd_commutator_jenningsElem {R : Type*} [CommRing R]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hnm : n < m) (α β : R) :
    X ^ (m + 2 * (n - 1) + 1) ∣ ⁅jenningsElem R m hm α, jenningsElem R n hn β⁆.val -
      (X + C (((m : ℤ) - (n : ℤ)) • (α * β)) * X ^ (m + n - 1) +
        C (commutatorConst m n • (α * β ^ 2)) * X ^ (m + 2 * (n - 1))) := by
  have h := X_pow_dvd_commutator_val_sub_expansion (f := jenningsElem R m hm α)
    (g := jenningsElem R n hn β) (m := m) (s := n) (n := n) (r := n + 1)
    hn hnm le_rfl (Nat.lt_succ_self n)
    (fun i hi2 him ↦ by
      rw [coeff_jenningsElem, ite_eq_right (by omega), ite_eq_right (by omega), add_zero])
    (fun i him hi ↦ by
      rw [coeff_jenningsElem, ite_eq_right (by omega), ite_eq_right (by omega), add_zero])
    (fun i hi2 hin ↦ by
      rw [coeff_jenningsElem, ite_eq_right (by omega), ite_eq_right (by omega), add_zero])
    (fun i hin hi ↦ by
      rw [coeff_jenningsElem, ite_eq_right (by omega), ite_eq_right (by omega), add_zero])
  simpa only [coeff_jenningsElem_self] using h

/-- First-order commutator congruence for arbitrary elements of levels at least `m` and `n`
(`2 ≤ m`, `2 ≤ n`): modulo `X ^ (m + n)`, `⁅f, g⁆.val` equals
`X + ((m - n) • (coeff m f.val * coeff n g.val)) X ^ (m + n - 1)`. -/
theorem X_pow_dvd_commutator_val_sub_first {R : Type*} [CommRing R] {f g : JenningsGroup R}
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hf : (m : ℕ∞) ≤ level f) (hg : (n : ℕ∞) ≤ level g) :
    X ^ (m + n) ∣ ⁅f, g⁆.val -
      (X + C (((m : ℤ) - (n : ℤ)) • (coeff m f.val * coeff n g.val)) * X ^ (m + n - 1)) := by
  have hfg := X_pow_dvd_mul_val_sub_first hm hn hf hg
  have hgf := X_pow_dvd_mul_val_sub_first hn hm hg hf
  rw [show n + m = m + n by omega] at hgf
  set c : R := ((m : ℤ) - (n : ℤ)) • (coeff m f.val * coeff n g.val)
  set P : R⟦X⟧ := X + C c * X ^ (m + n - 1)
  have hP_subst : P.subst (g * f).val = (g * f).val + C c * (g * f).val ^ (m + n - 1) := by
    simp only [P]
    rw [subst_add (g * f).hasSubst, subst_X (g * f).hasSubst, subst_mul (g * f).hasSubst,
      subst_pow (g * f).hasSubst, subst_X (g * f).hasSubst, subst_C]
    rfl
  have hgf_2 : (2 : ℕ∞) ≤ level (g * f) := two_le_level (g * f)
  obtain ⟨v, hv⟩ := le_level_iff_X_pow_dvd.mp hgf_2
  have hgf_eq : (g * f).val = X + X ^ 2 * v := by linear_combination hv
  have hpow : X ^ (m + n) ∣ (g * f).val ^ (m + n - 1) - X ^ (m + n - 1) := by
    obtain ⟨w, hw⟩ := X_pow_dvd_pow_X_add_sub_two_terms v (m + n - 1) 2 (by omega) le_rfl
    have hsub_eq : (g * f).val ^ (m + n - 1) - X ^ (m + n - 1) =
        C ((m + n - 1 : ℕ) : R) * X ^ (m + n - 1 - 1) * (X ^ 2 * v) +
        C ((m + n - 1).choose 2 : R) * X ^ (m + n - 1 - 2) * (X ^ 2 * v) ^ 2 +
        X ^ (m + n - 1 + 4 - 1) * w := by
      rw [hgf_eq]
      linear_combination hw
    rw [hsub_eq]
    refine dvd_add (dvd_add ?_ ?_) ?_
    · rw [mul_assoc, ← mul_assoc (X ^ _), ← pow_add, mul_left_comm]
      exact (pow_dvd_pow X (by omega : m + n ≤ m + n - 1 - 1 + 2)).trans (dvd_mul_right _ _)
    · rw [mul_pow, ← pow_mul, mul_assoc, ← mul_assoc (X ^ _), ← pow_add, mul_left_comm]
      exact (pow_dvd_pow X (by omega : m + n ≤ m + n - 1 - 2 + 2 * 2)).trans (dvd_mul_right _ _)
    · exact (pow_dvd_pow X (by omega : m + n ≤ m + n - 1 + 4 - 1)).trans (dvd_mul_right _ _)
  have hdiff : X ^ (m + n) ∣ (f * g).val - P.subst (g * f).val := by
    rw [hP_subst]
    refine (dvd_sub hfg (dvd_add hgf (hpow.mul_left (C c)))).trans ⟨1, ?_⟩
    have hc_eq : C ((n : R) * coeff n g.val * coeff m f.val) + C c =
        C ((m : R) * coeff m f.val * coeff n g.val) := by
      rw [← map_add]
      congr 1
      simp only [c, zsmul_eq_mul, Int.cast_sub, Int.cast_natCast]
      ring
    linear_combination -X ^ (m + n - 1) * hc_eq
  have hcomm_eq : PowerSeries.subst ((g * f)⁻¹).val (f * g).val = ⁅f, g⁆.val := by
    rw [← JenningsGroup.mul_val]
    have heq : f * g * (g * f)⁻¹ = ⁅f, g⁆ := by
      rw [← commutatorElement_mul_swap f g, mul_inv_cancel_right]
    rw [heq]
  have hP_cancel : PowerSeries.subst ((g * f)⁻¹).val (PowerSeries.subst (g * f).val P) = P := by
    rw [PowerSeries.subst_comp_subst_apply (g * f).hasSubst (g * f)⁻¹.hasSubst P,
      JenningsGroup.subst_inv_right, X_subst]
  have hdvd_final := X_pow_dvd_subst ((g * f)⁻¹).constantCoeff_val hdiff
  have hsub_s : PowerSeries.subst ((g * f)⁻¹).val (f * g).val -
      PowerSeries.subst ((g * f)⁻¹).val (PowerSeries.subst (g * f).val P) =
      PowerSeries.subst ((g * f)⁻¹).val ((f * g).val - PowerSeries.subst (g * f).val P) :=
    (PowerSeries.subst_sub (g * f)⁻¹.hasSubst _ _).symm
  rw [hcomm_eq, hP_cancel] at hsub_s
  rw [hsub_s]
  exact hdvd_final

/-- Level bound for commutators: `level f + level g - 1 ≤ level ⁅f, g⁆`. -/
theorem add_sub_one_le_level_commutator {R : Type*} [CommRing R] (f g : JenningsGroup R) :
    level f + level g - 1 ≤ level ⁅f, g⁆ := by
  rcases eq_or_ne f 1 with rfl | hf
  · simp
  rcases eq_or_ne g 1 with rfl | hg
  · simp
  have hft : level f ≠ ⊤ := level_eq_top_iff.not.mpr hf
  have hgt : level g ≠ ⊤ := level_eq_top_iff.not.mpr hg
  set m := (level f).toNat
  set n := (level g).toNat
  have hm_eq : (m : ℕ∞) = level f := ENat.natCast_toNat hft
  have hn_eq : (n : ℕ∞) = level g := ENat.natCast_toNat hgt
  have hm2 : 2 ≤ m := by have := two_le_level f; rw [← hm_eq] at this; exact_mod_cast this
  have hn2 : 2 ≤ n := by have := two_le_level g; rw [← hn_eq] at this; exact_mod_cast this
  rw [← hm_eq, ← hn_eq, ← Nat.cast_add]
  have hsub : ((m + n : ℕ) : ℕ∞) - ((1 : ℕ) : ℕ∞) = ((m + n - 1 : ℕ) : ℕ∞) :=
    (ENat.natCast_sub (m + n) 1).symm
  change ((m + n : ℕ) : ℕ∞) - ((1 : ℕ) : ℕ∞) ≤ level ⁅f, g⁆
  rw [hsub, le_level_iff_X_pow_dvd]
  have hd1 := (pow_dvd_pow X (by omega : m + n - 1 ≤ m + n)).trans
    (X_pow_dvd_commutator_val_sub_first hm2 hn2 hm_eq.le hn_eq.le)
  have hd2 : X ^ (m + n - 1) ∣
      C (((m : ℤ) - (n : ℤ)) • (coeff m f.val * coeff n g.val)) * X ^ (m + n - 1) :=
    dvd_mul_left _ _
  exact (dvd_add hd1 hd2).trans ⟨1, by ring⟩

/-! ### The filtration subgroups `jenningsSubgroup R k` (`\mathcal{J}_k(R)`) and normality -/

/-- The filtration subgroup `\mathcal{J}_k(R) ≤ \mathcal{J}(R)` consisting of formal power series
of level at least `k` (equivalently, vanishing in degrees `2 ≤ i < k`). -/
noncomputable def jenningsSubgroup (R : Type*) [CommRing R] (k : ℕ) :
    Subgroup (JenningsGroup R) where
  carrier := {f | (k : ℕ∞) ≤ level f}
  one_mem' := by simp
  mul_mem' {f g} hf hg := le_trans (le_min hf hg) (min_level_le_level_mul f g)
  inv_mem' {f} hf := by simpa using hf

/-- Type abbreviation for the coerced subgroup `↥(jenningsSubgroup R k)` (`\mathcal{J}_k(R)`). -/
abbrev Jk (R : Type*) [CommRing R] (k : ℕ) : Type _ :=
  ↥(jenningsSubgroup R k)

/-- Membership in `jenningsSubgroup R k` is `(k : ℕ∞) ≤ level f`. -/
@[simp, grind =]
theorem mem_jenningsSubgroup_iff {R : Type*} [CommRing R] {k : ℕ} {f : JenningsGroup R} :
    f ∈ jenningsSubgroup R k ↔ (k : ℕ∞) ≤ level f := Iff.rfl

/-- Coefficientwise characterization of membership in `jenningsSubgroup R k`. -/
theorem mem_jenningsSubgroup_iff_coeff {R : Type*} [CommRing R] {k : ℕ} {f : JenningsGroup R} :
    f ∈ jenningsSubgroup R k ↔ ∀ i, 2 ≤ i → i < k → coeff i f.val = 0 :=
  le_level_iff

/-- Divisibility characterization of membership in `jenningsSubgroup R k`. -/
theorem mem_jenningsSubgroup_iff_X_pow_dvd {R : Type*} [CommRing R] {k : ℕ} {f : JenningsGroup R} :
    f ∈ jenningsSubgroup R k ↔ X ^ k ∣ f.val - X :=
  le_level_iff_X_pow_dvd

/-- For `k ≤ 2`, `jenningsSubgroup R k` is the entire group `JenningsGroup R` (`\mathcal{J}_2(R) =
\mathcal{J}(R)`). -/
theorem jenningsSubgroup_eq_top_of_le_two {R : Type*} [CommRing R] {k : ℕ} (hk : k ≤ 2) :
    jenningsSubgroup R k = ⊤ := by
  ext f
  simp only [mem_jenningsSubgroup_iff, Subgroup.mem_top, iff_true]
  exact le_trans (Nat.cast_le.mpr hk) (two_le_level f)

/-- `\mathcal{J}_2(R) = \mathcal{J}(R)`. -/
@[simp]
theorem jenningsSubgroup_two {R : Type*} [CommRing R] :
    jenningsSubgroup R 2 = ⊤ :=
  jenningsSubgroup_eq_top_of_le_two le_rfl

/-- `jenningsSubgroup R` is antitone in `k`: if `k ≤ l`, then `\mathcal{J}_l(R) ≤
\mathcal{J}_k(R)`. -/
theorem jenningsSubgroup_antitone {R : Type*} [CommRing R] :
    Antitone (jenningsSubgroup R) := by
  intro k l hkl f hf
  rw [mem_jenningsSubgroup_iff] at hf ⊢
  exact le_trans (Nat.cast_le.mpr hkl) hf

/-- Canonical inclusion homomorphism `\mathcal{J}_l(R) →* \mathcal{J}_k(R)` for `k ≤ l`. -/
noncomputable def jenningsInclusion {R : Type*} [CommRing R] {k l : ℕ} (hkl : k ≤ l) :
    Jk R l →* Jk R k :=
  Subgroup.inclusion (jenningsSubgroup_antitone hkl)

/-- Elementary series `jenningsElem R n hn α` belong to `jenningsSubgroup R k` whenever `k ≤ n`. -/
theorem jenningsElem_mem_jenningsSubgroup {R : Type*} [CommRing R] {k n : ℕ} (hn : 2 ≤ n)
    (hkn : k ≤ n) (α : R) :
    jenningsElem R n hn α ∈ jenningsSubgroup R k :=
  le_trans (Nat.cast_le.mpr hkn) (le_level_jenningsElem n hn α)

/-- Commutator containment across filtration levels: for `f ∈ \mathcal{J}_m(R)` and
`g ∈ \mathcal{J}_n(R)`, `⁅f, g⁆ ∈ \mathcal{J}_{m+n-1}(R)`. -/
theorem commutator_mem_jenningsSubgroup_add_sub_one {R : Type*} [CommRing R]
    {m n : ℕ} {f g : JenningsGroup R}
    (hf : f ∈ jenningsSubgroup R m) (hg : g ∈ jenningsSubgroup R n) :
    ⁅f, g⁆ ∈ jenningsSubgroup R (m + n - 1) := by
  rw [mem_jenningsSubgroup_iff] at hf hg ⊢
  refine le_trans ?_ (add_sub_one_le_level_commutator f g)
  have hle : ((m : ℕ∞) + (n : ℕ∞)) - ((1 : ℕ) : ℕ∞) ≤ level f + level g - 1 :=
    tsub_le_tsub_right (add_le_add hf hg) 1
  refine le_trans ?_ hle
  rw [← Nat.cast_add, ← ENat.natCast_sub]

/-- Improved diagonal commutator containment: if `f, g ∈ \mathcal{J}_k(R)` (`2 ≤ k`), then the
degree `2k - 1` terms `(k - k) α_k β_k` cancel by commutativity of `R`, so
`⁅f, g⁆ ∈ \mathcal{J}_{2k}(R)`. -/
theorem commutator_mem_jenningsSubgroup_two_mul {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    {f g : JenningsGroup R} (hf : f ∈ jenningsSubgroup R k) (hg : g ∈ jenningsSubgroup R k) :
    ⁅f, g⁆ ∈ jenningsSubgroup R (2 * k) := by
  rw [mem_jenningsSubgroup_iff_X_pow_dvd, show 2 * k = k + k by omega]
  simpa [sub_self] using X_pow_dvd_commutator_val_sub_first hk hk hf hg

/-- Algebraic commutator containment: the commutator subgroup of `Jk R k` is contained in
`(jenningsSubgroup R (2 * k)).subgroupOf (jenningsSubgroup R k)` for `2 ≤ k`. -/
theorem commutator_jk_le {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    commutator (Jk R k) ≤ (jenningsSubgroup R (2 * k)).subgroupOf (jenningsSubgroup R k) := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨f, g, rfl⟩
  simp only [SetLike.mem_coe, Subgroup.mem_subgroupOf]
  exact commutator_mem_jenningsSubgroup_two_mul hk f.2 g.2

/-- When `R` is a `T1Space`, every filtration subgroup `jenningsSubgroup R k` is closed in
`JenningsGroup R`. -/
theorem isClosed_jenningsSubgroup {R : Type*} [CommRing R] [TopologicalSpace R] [T1Space R]
    (k : ℕ) : IsClosed (jenningsSubgroup R k : Set (JenningsGroup R)) := by
  have h_eq : (jenningsSubgroup R k : Set (JenningsGroup R)) =
      ⋂ i ∈ Finset.Ico 2 k, (fun f : JenningsGroup R ↦ coeff i f.val) ⁻¹' {0} := by
    ext f
    simp only [SetLike.mem_coe, mem_jenningsSubgroup_iff_coeff, Set.mem_iInter, Finset.mem_Ico,
      Set.mem_preimage, Set.mem_singleton_iff, and_imp]
  rw [h_eq]
  exact isClosed_biInter fun i _ ↦ isClosed_singleton.preimage (continuous_coeff_val i)

/-- Topological commutator containment (`[\mathcal{J}_k(R), \mathcal{J}_k(R)] ⊆
\mathcal{J}_{2k}(R)`): when `R` is a `T1` topological ring and `2 ≤ k`, the topological closure
of the commutator subgroup of `Jk R k` is contained in
`(jenningsSubgroup R (2 * k)).subgroupOf (jenningsSubgroup R k)`. -/
theorem topologicalClosure_commutator_jk_le {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T1Space R] {k : ℕ} (hk : 2 ≤ k) :
    (commutator (Jk R k)).topologicalClosure ≤
      (jenningsSubgroup R (2 * k)).subgroupOf (jenningsSubgroup R k) :=
  Subgroup.topologicalClosure_minimal _ (commutator_jk_le hk)
    ((isClosed_jenningsSubgroup (2 * k)).preimage continuous_subtype_val)

/-- Every filtration subgroup `jenningsSubgroup R l` is normal in `JenningsGroup R`. -/
instance jenningsSubgroup_normal {R : Type*} [CommRing R] (l : ℕ) :
    (jenningsSubgroup R l).Normal where
  conj_mem f hf g := by
    rw [show g * f * g⁻¹ = ⁅g, f⁆ * f by group]
    refine (jenningsSubgroup R l).mul_mem ?_ hf
    rcases le_or_gt l 2 with hl2 | hl2
    · rw [jenningsSubgroup_eq_top_of_le_two hl2]; trivial
    · have hg2 : g ∈ jenningsSubgroup R 2 := by rw [jenningsSubgroup_two]; trivial
      exact jenningsSubgroup_antitone (by omega : l ≤ 2 + l - 1)
        (commutator_mem_jenningsSubgroup_add_sub_one hg2 hf)

/-- For any `k` and `l`, `(jenningsSubgroup R l).subgroupOf (jenningsSubgroup R k)` is normal in
`Jk R k`. -/
instance instNormalJkSubgroupOf {R : Type*} [CommRing R] (k l : ℕ) :
    ((jenningsSubgroup R l).subgroupOf (jenningsSubgroup R k)).Normal :=
  Subgroup.normal_subgroupOf

/-- Normality characterization: for a nontrivial commutative ring `R`, `k : ℕ`, and `2 ≤ l`,
`\mathcal{J}_l(R) ◁ \mathcal{J}_k(R)` holds if and only if `k ≤ l`. -/
theorem jenningsSubgroup_le_and_normal_iff {R : Type*} [CommRing R] [Nontrivial R]
    {k l : ℕ} (hl : 2 ≤ l) :
    (jenningsSubgroup R l ≤ jenningsSubgroup R k ∧
      ((jenningsSubgroup R l).subgroupOf (jenningsSubgroup R k)).Normal) ↔ k ≤ l := by
  constructor
  · rintro ⟨hle, -⟩
    by_contra! hlk
    have hzero := (mem_jenningsSubgroup_iff_coeff.mp (hle
      (jenningsElem_mem_jenningsSubgroup hl le_rfl 1))) l hl hlk
    rw [coeff_jenningsElem_self] at hzero
    exact one_ne_zero hzero
  · exact fun hkl ↦ ⟨jenningsSubgroup_antitone hkl, inferInstance⟩

end Papers.arxiv_2407_14019
