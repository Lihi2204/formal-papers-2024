module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, "Zeta functions of certain
   quadratic orders", arXiv:2402.08007, https://arxiv.org/abs/2402.08007, DOI:
   https://doi.org/10.1016/j.jnt.2023.06.002. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08007.PrincipalZeta
public import Papers.arxiv_2402_08007.TravelingMap
public import Papers.arxiv_2402_08007.UnitIndex

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Equivariant Type Bijections, Principal Expansion, and Unconditional Zeta Recurrence

This module completes Section 4 (*Study of the Principal Part*) of Malors Espinosa,
*Zeta Functions of Certain Quadratic Orders* (`arXiv:2402.08007v1`):

1. **High-type equivariant bijections and fiber cardinalities**: for every high type $\omega$,
   $\mathcal{O}_n^\times$-equivariant bijections `nonsplitHighEquiv` ($\Psi_\omega(x) =
   \pi^{-\omega} x$) and `splitHighEquiv` ($\Psi_\omega(x_1, x_2) = (p^{-\omega_1} x_1,
   p^{-\omega_2} x_2)$) onto ambient unit groups, yielding $|X_\omega| = [\mathcal{O}_0^\times :
   \mathcal{O}_n^\times]$.
2. **Low-type equivariant bijections and fiber cardinalities**: for every linear low type
   ($d e$ or $(d, d)$ with $d < n$), $\mathcal{O}_n^\times$-equivariant bijections
   `nonsplitLowEquiv` and `splitLowEquiv` ($\Psi_\omega(x) = p^{-d} x$) onto
   $\mathcal{O}_{n-d}^\times$, yielding $|X_\omega| = [\mathcal{O}_{n-d}^\times :
   \mathcal{O}_n^\times] = [\mathcal{O}_0^\times : \mathcal{O}_n^\times] /
   [\mathcal{O}_0^\times : \mathcal{O}_{n-d}^\times]$ and finiteness of all ideal fibers
   $X_\omega$.
3. **Euler factors, summability, fiber grouping, and principal-part expansion**: Euler factors
   `nonsplitEulerFactor` ($1 - q^{-f s}$) and `splitEulerFactor` ($(1 - q^{-s})^2$), absolute
   summability of $\zeta_n^P(s)$ for $\mathrm{Re}(s) > 0$, type-fiber grouping
   $\zeta_n^P(s) = \sum_\omega |X_\omega| q^{-c(\omega) s}$, and the closed-form principal
   expansion separating low and high ideal contributions.
4. **Full Dirichlet summability and unconditional zeta recurrence**: vanishing of nonprincipal
   finite-index ideals at $n = 0$, inductive summability of $\zeta_n(s)$ for $\mathrm{Re}(s) > 0$
   via the traveling map, and the unconditional recurrence $\zeta_n(s) = \zeta_n^P(s) +
   q^{-s} \zeta_{n-1}(s)$ for all $n \ge 1$.

## Main declarations

- `Papers.«arxiv-2402.08007».nonsplitHighEquiv`, `Papers.«arxiv-2402.08007».nonsplitHighEquiv_smul`,
  `Papers.«arxiv-2402.08007».natCard_nonsplitIdealsOfType_of_isHighType`,
  `Papers.«arxiv-2402.08007».splitHighEquiv`, `Papers.«arxiv-2402.08007».splitHighEquiv_smul`,
  `Papers.«arxiv-2402.08007».natCard_splitIdealsOfType_of_isHighType`.
- `Papers.«arxiv-2402.08007».nonsplitLowEquiv`, `Papers.«arxiv-2402.08007».nonsplitLowEquiv_smul`,
  `Papers.«arxiv-2402.08007».natCard_nonsplitIdealsOfType_low`,
  `Papers.«arxiv-2402.08007».finite_nonsplitIdealsOfType`,
  `Papers.«arxiv-2402.08007».splitLowEquiv`, `Papers.«arxiv-2402.08007».splitLowEquiv_smul`,
  `Papers.«arxiv-2402.08007».natCard_splitIdealsOfType_low`,
  `Papers.«arxiv-2402.08007».finite_splitIdealsOfType`.
- `Papers.«arxiv-2402.08007».nonsplitEulerFactor`, `Papers.«arxiv-2402.08007».splitEulerFactor`,
  `Papers.«arxiv-2402.08007».nonsplit_summable_orderZetaPrincipal`,
  `Papers.«arxiv-2402.08007».split_summable_orderZetaPrincipal`,
  `Papers.«arxiv-2402.08007».nonsplit_orderZetaPrincipal_eq_tsum_types`,
  `Papers.«arxiv-2402.08007».split_orderZetaPrincipal_eq_tsum_types`,
  `Papers.«arxiv-2402.08007».nonsplit_orderZetaPrincipal_eq`,
  `Papers.«arxiv-2402.08007».split_orderZetaPrincipal_eq`.
- `Papers.«arxiv-2402.08007».nonsplit_summable_orderZeta`,
  `Papers.«arxiv-2402.08007».split_summable_orderZeta`,
  `Papers.«arxiv-2402.08007».nonsplit_orderZeta_recurrence`,
  `Papers.«arxiv-2402.08007».split_orderZeta_recurrence`.

## Source correspondence

- Section 4 (`highequivariant`): `nonsplitHighEquiv`, `nonsplitHighEquiv_mul_pow`,
  `coe_nonsplitHighEquiv`, `nonsplitHighEquiv_smul`, `natCard_nonsplitIdealsOfType_of_isHighType`,
  `splitHighEquiv`, `splitHighEquiv_mul_pow`, `coe_splitHighEquiv`, `splitHighEquiv_smul`,
  `natCard_splitIdealsOfType_of_isHighType`.
- Section 4 (low-type equivariant bijection): `nonsplitLowEquiv`,
  `algebraMap_pow_mul_nonsplitLowEquiv`, `coe_nonsplitLowEquiv`, `nonsplitLowEquiv_smul`,
  `natCard_nonsplitIdealsOfType_low_eq_relIndex`, `natCard_nonsplitIdealsOfType_low_mul`,
  `natCard_nonsplitIdealsOfType_low`, `splitLowEquiv`, `algebraMap_pow_mul_splitLowEquiv`,
  `coe_splitLowEquiv`, `splitLowEquiv_smul`, `natCard_splitIdealsOfType_low_eq_relIndex`,
  `natCard_splitIdealsOfType_low_mul`, `natCard_splitIdealsOfType_low`.
- Section 4 (type-fiber grouping and `recurrenceshape`): `nonsplitEulerFactor`,
  `splitEulerFactor`, `nonsplit_orderZetaPrincipal_eq_tsum_types`,
  `split_orderZetaPrincipal_eq_tsum_types`, `nonsplit_orderZetaPrincipal_eq`,
  `split_orderZetaPrincipal_eq`.
- Section 4 (`recurrencestatement`): `nonsplit_summable_orderZeta`, `split_summable_orderZeta`,
  `nonsplit_orderZeta_succ`, `nonsplit_orderZeta_recurrence`, `split_orderZeta_succ`,
  `split_orderZeta_recurrence`.
-/

public section

open ValuativeRel IsLocalRing

namespace Papers.arxiv_2402_08007

/-! ### Part 1: High-type equivariant bijections and fiber cardinalities -/

section NonsplitHigh

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

private lemma nonsplit_existsUnique_highUnit (hdeg : Module.finrank K L = 2) {n ω : ℕ}
    {π : 𝒪[L]} (hπ : Irreducible π) (α : NonsplitRepOfType K L n ω) :
    ∃! u : 𝒪[L]ˣ, (u : 𝒪[L]) * π ^ ω = (α.val : 𝒪[L]) := by
  have hval : IsDiscreteValuationRing.addVal 𝒪[L] (α.val : 𝒪[L]) = (ω : ℕ∞) := by
    rw [← nonsplitElemType_def]
    exact (mem_nonsplitRepsOfType_iff_elemType_eq hdeg).mp α.property
  obtain ⟨u, hu⟩ := (dvr_addVal_eq_coe_iff_exists_unit_mul_pow hπ).mp hval
  exact ⟨u, hu.symm, fun v hv ↦ Units.ext <|
    mul_right_cancel₀ (pow_ne_zero ω hπ.ne_zero) (hv.trans hu)⟩

private lemma nonsplit_high_inv_mem {n ω : ℕ} {π : 𝒪[L]} (hπ : Irreducible π)
    (hω : IsNonsplitHighType K L n ω) (u : 𝒪[L]ˣ) :
    nonsplitElemType ((u : 𝒪[L]) * π ^ ω) = (ω : ℕ∞) ∧
      (u : 𝒪[L]) * π ^ ω ∈ mainOrder K 𝒪[L] n := by
  have hval : nonsplitElemType ((u : 𝒪[L]) * π ^ ω) = (ω : ℕ∞) := by
    rw [nonsplitElemType_def]
    exact (dvr_addVal_eq_coe_iff_exists_unit_mul_pow hπ).mpr ⟨u, rfl⟩
  have hmem : (u : 𝒪[L]) * π ^ ω ∈ mainOrder K 𝒪[L] n :=
    nonsplit_mem_mainOrder_of_threshold_le <| by
      rw [nonsplitEta_def, hval]
      exact Nat.cast_le.mpr ((isNonsplitHighType_iff K L n ω).mp hω)
  exact ⟨hval, hmem⟩

/-- For a quadratic extension `L / K`, a uniformizer `π` of `𝒪[L]`, and a high type `ω ≥ n e`,
the `𝒪_nˣ`-equivariant bijection `Ψ_ω : 𝒪_n^[ω] ≃ 𝒪[L]ˣ` sending `x` to `π ^ (-ω) * x`. -/
noncomputable def nonsplitHighEquiv (hdeg : Module.finrank K L = 2) {n ω : ℕ}
    {π : 𝒪[L]} (hπ : Irreducible π) (hω : IsNonsplitHighType K L n ω) :
    NonsplitRepOfType K L n ω ≃ 𝒪[L]ˣ where
  toFun α := (nonsplit_existsUnique_highUnit hdeg hπ α).choose
  invFun u :=
    ⟨⟨(u : 𝒪[L]) * π ^ ω, (nonsplit_high_inv_mem hπ hω u).2⟩,
      (mem_nonsplitRepsOfType_iff_elemType_eq hdeg).mpr (nonsplit_high_inv_mem hπ hω u).1⟩
  left_inv α := NonsplitRepOfType.ext <| Subtype.ext
    (nonsplit_existsUnique_highUnit hdeg hπ α).choose_spec.1
  right_inv u := ((nonsplit_existsUnique_highUnit hdeg hπ
    ⟨⟨(u : 𝒪[L]) * π ^ ω, (nonsplit_high_inv_mem hπ hω u).2⟩,
      (mem_nonsplitRepsOfType_iff_elemType_eq hdeg).mpr
        (nonsplit_high_inv_mem hπ hω u).1⟩).choose_spec.2 u rfl).symm

/-- Multiplicative characterization of `nonsplitHighEquiv` in `𝒪[L]`: `Ψ_ω(α) * π ^ ω = α`. -/
theorem nonsplitHighEquiv_mul_pow (hdeg : Module.finrank K L = 2) {n ω : ℕ}
    {π : 𝒪[L]} (hπ : Irreducible π) (hω : IsNonsplitHighType K L n ω)
    (α : NonsplitRepOfType K L n ω) :
    ((nonsplitHighEquiv hdeg hπ hω α : 𝒪[L]ˣ) : 𝒪[L]) * π ^ ω = (α.val : 𝒪[L]) :=
  (nonsplit_existsUnique_highUnit hdeg hπ α).choose_spec.1

@[simp]
lemma nonsplitHighEquiv_symm_val (hdeg : Module.finrank K L = 2) {n ω : ℕ}
    {π : 𝒪[L]} (hπ : Irreducible π) (hω : IsNonsplitHighType K L n ω) (u : 𝒪[L]ˣ) :
    (((nonsplitHighEquiv hdeg hπ hω).symm u).val : 𝒪[L]) = (u : 𝒪[L]) * π ^ ω := by rfl

/-- Field-level formula for `nonsplitHighEquiv` in `L`: `Ψ_ω(α) = (π ^ ω)⁻¹ * α`. -/
theorem coe_nonsplitHighEquiv (hdeg : Module.finrank K L = 2) {n ω : ℕ}
    {π : 𝒪[L]} (hπ : Irreducible π) (hω : IsNonsplitHighType K L n ω)
    (α : NonsplitRepOfType K L n ω) :
    (((nonsplitHighEquiv hdeg hπ hω α : 𝒪[L]ˣ) : 𝒪[L]) : L) =
      ((π : L) ^ ω)⁻¹ * ((α.val : 𝒪[L]) : L) := by
  have hπ_ne : (π : L) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hmul : (((nonsplitHighEquiv hdeg hπ hω α : 𝒪[L]ˣ) : 𝒪[L]) : L) * (π : L) ^ ω =
      ((α.val : 𝒪[L]) : L) := by
    have h := congrArg (Subtype.val : 𝒪[L] → L) (nonsplitHighEquiv_mul_pow hdeg hπ hω α)
    simpa only [MulMemClass.coe_mul, SubmonoidClass.coe_pow] using h
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero ω hπ_ne), mul_comm, hmul]

/-- Left-multiplication `𝒪_nˣ`-equivariance of `nonsplitHighEquiv`. -/
theorem nonsplitHighEquiv_smul (hdeg : Module.finrank K L = 2) {n ω : ℕ}
    {π : 𝒪[L]} (hπ : Irreducible π) (hω : IsNonsplitHighType K L n ω)
    (u : (mainOrder K 𝒪[L] n)ˣ) (α : NonsplitRepOfType K L n ω) :
    nonsplitHighEquiv hdeg hπ hω (u • α) =
      Units.map (mainOrder K 𝒪[L] n).val.toMonoidHom u * nonsplitHighEquiv hdeg hπ hω α := by
  apply Units.ext
  apply mul_right_cancel₀ (pow_ne_zero ω hπ.ne_zero)
  calc
    ((nonsplitHighEquiv hdeg hπ hω (u • α) : 𝒪[L]ˣ) : 𝒪[L]) * π ^ ω
        = ((u : mainOrder K 𝒪[L] n) : 𝒪[L]) * (α.val : 𝒪[L]) := by
          rw [nonsplitHighEquiv_mul_pow, nonsplitRepOfType_smul_val, Subalgebra.coe_mul]
    _ = ((u : mainOrder K 𝒪[L] n) : 𝒪[L]) *
          (((nonsplitHighEquiv hdeg hπ hω α : 𝒪[L]ˣ) : 𝒪[L]) * π ^ ω) := by
          rw [nonsplitHighEquiv_mul_pow]
    _ = (((Units.map (mainOrder K 𝒪[L] n).val.toMonoidHom u *
          nonsplitHighEquiv hdeg hπ hω α : 𝒪[L]ˣ) : 𝒪[L])) * π ^ ω := by
          rw [Units.val_mul, mul_assoc]; rfl

/-- For every high type `ω ≥ n e` in the nonsplit case, `|X_ω| = [𝒪[L]ˣ : 𝒪_nˣ]`. -/
theorem natCard_nonsplitIdealsOfType_of_isHighType (hdeg : Module.finrank K L = 2) {n ω : ℕ}
    (hω : IsNonsplitHighType K L n ω) :
    Nat.card (nonsplitIdealsOfType K L n ω) = unitSubgroupIndex K 𝒪[L] n := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  let φ : (mainOrder K 𝒪[L] n)ˣ →* 𝒪[L]ˣ := Units.map (mainOrder K 𝒪[L] n).val.toMonoidHom
  have hφ : Function.Injective φ := fun _ _ h ↦ Units.ext (Subtype.ext (congrArg Units.val h))
  rw [Nat.card_congr (nonsplitOrbitEquivIdealsOfType K L n ω).symm,
    natCard_orbitRelQuotient_eq_range_index φ hφ (nonsplitHighEquiv hdeg hπ hω)
      (nonsplitHighEquiv_smul hdeg hπ hω),
    unitSubgroupIndex_def, mainOrderUnitSubgroup_def]

end NonsplitHigh

section SplitHigh

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma split_existsUnique_highUnit {n : ℕ} {ω : ℕ × ℕ} {p : 𝒪[K]} (hp : Irreducible p)
    (α : SplitRepOfType K n ω) :
    ∃! u : (𝒪[K] × 𝒪[K])ˣ,
      (u : 𝒪[K] × 𝒪[K]) * (p ^ ω.1, p ^ ω.2) = (α.val : 𝒪[K] × 𝒪[K]) := by
  have htype := mem_splitRepsOfType_iff_elemType_eq.mp α.property
  obtain ⟨u₁, hu₁⟩ := (dvr_addVal_eq_coe_iff_exists_unit_mul_pow hp).mp
    ((splitElemType_fst _).symm.trans (congrArg Prod.fst htype))
  obtain ⟨u₂, hu₂⟩ := (dvr_addVal_eq_coe_iff_exists_unit_mul_pow hp).mp
    ((splitElemType_snd _).symm.trans (congrArg Prod.snd htype))
  let u : (𝒪[K] × 𝒪[K])ˣ := MulEquiv.prodUnits.symm (u₁, u₂)
  have hu : (u : 𝒪[K] × 𝒪[K]) * (p ^ ω.1, p ^ ω.2) = (α.val : 𝒪[K] × 𝒪[K]) :=
    Prod.ext hu₁.symm hu₂.symm
  exact ⟨u, hu, fun v hv ↦ Units.ext <| Prod.ext
    (mul_right_cancel₀ (pow_ne_zero ω.1 hp.ne_zero)
      ((congrArg Prod.fst hv).trans (congrArg Prod.fst hu).symm))
    (mul_right_cancel₀ (pow_ne_zero ω.2 hp.ne_zero)
      ((congrArg Prod.snd hv).trans (congrArg Prod.snd hu).symm))⟩

private lemma split_high_inv_mem {n : ℕ} {ω : ℕ × ℕ} {p : 𝒪[K]} (hp : Irreducible p)
    (hω : IsSplitHighType n ω) (u : (𝒪[K] × 𝒪[K])ˣ) :
    let x : 𝒪[K] × 𝒪[K] := (u : 𝒪[K] × 𝒪[K]) * (p ^ ω.1, p ^ ω.2)
    splitElemType x = ((ω.1 : ℕ∞), (ω.2 : ℕ∞)) ∧ x ∈ mainOrder K (𝒪[K] × 𝒪[K]) n := by
  intro x
  have htype : splitElemType x = ((ω.1 : ℕ∞), (ω.2 : ℕ∞)) := Prod.ext
    ((dvr_addVal_eq_coe_iff_exists_unit_mul_pow hp).mpr ⟨(MulEquiv.prodUnits u).1, rfl⟩)
    ((dvr_addVal_eq_coe_iff_exists_unit_mul_pow hp).mpr ⟨(MulEquiv.prodUnits u).2, rfl⟩)
  obtain ⟨hω₁, hω₂⟩ := (isSplitHighType_iff n ω).mp hω
  refine ⟨htype, split_mem_mainOrder_of_threshold_le ?_⟩
  rw [splitThreshold_def, splitEta_def, htype, le_min_iff]
  exact ⟨Nat.cast_le.mpr hω₁, Nat.cast_le.mpr hω₂⟩

/-- For a uniformizer `p` of `𝒪[K]` and a split high type `ω = (ω₁, ω₂)` with `n ≤ ω₁, ω₂`,
the `𝒪_nˣ`-equivariant bijection `Ψ_ω : 𝒪_n^[ω] ≃ (𝒪[K] × 𝒪[K])ˣ` sending `(x₁, x₂)` to
`(p ^ (-ω₁) * x₁, p ^ (-ω₂) * x₂)`. -/
noncomputable def splitHighEquiv {n : ℕ} {ω : ℕ × ℕ} {p : 𝒪[K]} (hp : Irreducible p)
    (hω : IsSplitHighType n ω) :
    SplitRepOfType K n ω ≃ (𝒪[K] × 𝒪[K])ˣ where
  toFun α := (split_existsUnique_highUnit hp α).choose
  invFun u :=
    ⟨⟨(u : 𝒪[K] × 𝒪[K]) * (p ^ ω.1, p ^ ω.2), (split_high_inv_mem hp hω u).2⟩,
      mem_splitRepsOfType_iff_elemType_eq.mpr (split_high_inv_mem hp hω u).1⟩
  left_inv α := SplitRepOfType.ext <| Subtype.ext (split_existsUnique_highUnit hp α).choose_spec.1
  right_inv u := ((split_existsUnique_highUnit hp
    ⟨⟨(u : 𝒪[K] × 𝒪[K]) * (p ^ ω.1, p ^ ω.2), (split_high_inv_mem hp hω u).2⟩,
      mem_splitRepsOfType_iff_elemType_eq.mpr (split_high_inv_mem hp hω u).1⟩).choose_spec.2
    u rfl).symm

/-- Multiplicative characterization of `splitHighEquiv` in `𝒪[K] × 𝒪[K]`:
`Ψ_ω(α) * (p ^ ω.1, p ^ ω.2) = α`. -/
theorem splitHighEquiv_mul_pow {n : ℕ} {ω : ℕ × ℕ} {p : 𝒪[K]} (hp : Irreducible p)
    (hω : IsSplitHighType n ω) (α : SplitRepOfType K n ω) :
    ((splitHighEquiv hp hω α : (𝒪[K] × 𝒪[K])ˣ) : 𝒪[K] × 𝒪[K]) * (p ^ ω.1, p ^ ω.2) =
      (α.val : 𝒪[K] × 𝒪[K]) :=
  (split_existsUnique_highUnit hp α).choose_spec.1

@[simp]
lemma splitHighEquiv_symm_val {n : ℕ} {ω : ℕ × ℕ} {p : 𝒪[K]} (hp : Irreducible p)
    (hω : IsSplitHighType n ω) (u : (𝒪[K] × 𝒪[K])ˣ) :
    (((splitHighEquiv hp hω).symm u).val : 𝒪[K] × 𝒪[K]) =
      (u : 𝒪[K] × 𝒪[K]) * (p ^ ω.1, p ^ ω.2) := by rfl

/-- Field-level formula for `splitHighEquiv` in `K × K`:
`Ψ_ω(x₁, x₂) = ((p⁻¹) ^ ω₁ * x₁, (p⁻¹) ^ ω₂ * x₂)`. -/
theorem coe_splitHighEquiv {n : ℕ} {ω : ℕ × ℕ} {p : 𝒪[K]} (hp : Irreducible p)
    (hω : IsSplitHighType n ω) (α : SplitRepOfType K n ω) :
    ((((splitHighEquiv hp hω α : (𝒪[K] × 𝒪[K])ˣ) : 𝒪[K] × 𝒪[K]).1 : K),
      (((splitHighEquiv hp hω α : (𝒪[K] × 𝒪[K])ˣ) : 𝒪[K] × 𝒪[K]).2 : K)) =
      (((p : K)⁻¹ ^ ω.1) * ((α.val : 𝒪[K] × 𝒪[K]).1 : K),
        ((p : K)⁻¹ ^ ω.2) * ((α.val : 𝒪[K] × 𝒪[K]).2 : K)) := by
  have hp_ne : (p : K) ≠ 0 := fun h ↦ hp.ne_zero (Subtype.ext h)
  have h1 := congrArg (fun z : 𝒪[K] × 𝒪[K] ↦ (z.1 : K)) (splitHighEquiv_mul_pow hp hω α)
  have h2 := congrArg (fun z : 𝒪[K] × 𝒪[K] ↦ (z.2 : K)) (splitHighEquiv_mul_pow hp hω α)
  simp only [Prod.fst_mul, Prod.snd_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow] at h1 h2
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero ω.1 hp_ne), mul_comm, h1]
  · rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero ω.2 hp_ne), mul_comm, h2]

/-- Left-multiplication `𝒪_nˣ`-equivariance of `splitHighEquiv`. -/
theorem splitHighEquiv_smul {n : ℕ} {ω : ℕ × ℕ} {p : 𝒪[K]} (hp : Irreducible p)
    (hω : IsSplitHighType n ω) (u : (mainOrder K (𝒪[K] × 𝒪[K]) n)ˣ)
    (α : SplitRepOfType K n ω) :
    splitHighEquiv hp hω (u • α) =
      Units.map (mainOrder K (𝒪[K] × 𝒪[K]) n).val.toMonoidHom u * splitHighEquiv hp hω α := by
  apply Units.ext
  have hmul : ((splitHighEquiv hp hω (u • α) : (𝒪[K] × 𝒪[K])ˣ) : 𝒪[K] × 𝒪[K]) *
        (p ^ ω.1, p ^ ω.2) =
      (((Units.map (mainOrder K (𝒪[K] × 𝒪[K]) n).val.toMonoidHom u *
          splitHighEquiv hp hω α : (𝒪[K] × 𝒪[K])ˣ) : 𝒪[K] × 𝒪[K])) * (p ^ ω.1, p ^ ω.2) := by
    calc
      ((splitHighEquiv hp hω (u • α) : (𝒪[K] × 𝒪[K])ˣ) : 𝒪[K] × 𝒪[K]) * (p ^ ω.1, p ^ ω.2)
          = ((u : mainOrder K (𝒪[K] × 𝒪[K]) n) : 𝒪[K] × 𝒪[K]) * (α.val : 𝒪[K] × 𝒪[K]) := by
            rw [splitHighEquiv_mul_pow, splitRepOfType_smul_val, Subalgebra.coe_mul]
      _ = ((u : mainOrder K (𝒪[K] × 𝒪[K]) n) : 𝒪[K] × 𝒪[K]) *
            (((splitHighEquiv hp hω α : (𝒪[K] × 𝒪[K])ˣ) : 𝒪[K] × 𝒪[K]) * (p ^ ω.1, p ^ ω.2)) := by
            rw [splitHighEquiv_mul_pow]
      _ = _ := by rw [Units.val_mul, mul_assoc]; rfl
  exact Prod.ext
    (mul_right_cancel₀ (pow_ne_zero ω.1 hp.ne_zero) (congrArg Prod.fst hmul))
    (mul_right_cancel₀ (pow_ne_zero ω.2 hp.ne_zero) (congrArg Prod.snd hmul))

/-- For every split high type `ω` (`n ≤ ω.1 ∧ n ≤ ω.2`), `|X_ω| = [(𝒪[K] × 𝒪[K])ˣ : 𝒪_nˣ]`. -/
theorem natCard_splitIdealsOfType_of_isHighType {n : ℕ} {ω : ℕ × ℕ} (hω : IsSplitHighType n ω) :
    Nat.card (splitIdealsOfType K n ω) = unitSubgroupIndex K (𝒪[K] × 𝒪[K]) n := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let φ : (mainOrder K (𝒪[K] × 𝒪[K]) n)ˣ →* (𝒪[K] × 𝒪[K])ˣ :=
    Units.map (mainOrder K (𝒪[K] × 𝒪[K]) n).val.toMonoidHom
  have hφ : Function.Injective φ := fun _ _ h ↦ Units.ext (Subtype.ext (congrArg Units.val h))
  rw [Nat.card_congr (splitOrbitEquivIdealsOfType K n ω).symm,
    natCard_orbitRelQuotient_eq_range_index φ hφ (splitHighEquiv hp hω) (splitHighEquiv_smul hp hω),
    unitSubgroupIndex_def, mainOrderUnitSubgroup_def]

end SplitHigh

/-! ### Part 2: Low-type equivariant bijections and fiber finiteness -/

section NonsplitLow

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- Positivity of the unit subgroup index `[𝒪[L]ˣ : 𝒪_nˣ]` for any quadratic extension `L / K`. -/
theorem nonsplit_unitSubgroupIndex_pos (hdeg : Module.finrank K L = 2) (n : ℕ) :
    0 < unitSubgroupIndex K 𝒪[L] n := by
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  exact unitSubgroupIndex_pos pb hdim n

private lemma algebraMap_uniformizer_pow_ne_zero {p : 𝒪[K]} (hp : Irreducible p) (d : ℕ) :
    algebraMap 𝒪[K] 𝒪[L] (p ^ d) ≠ 0 := by
  intro h
  have hv := congrArg (IsDiscreteValuationRing.addVal 𝒪[L]) h
  rw [TauCeti.addVal_algebraMap, hp.addVal_pow, IsDiscreteValuationRing.addVal_zero, nsmul_eq_mul,
    ← Nat.cast_mul] at hv
  exact ENat.natCast_ne_top _ hv

private lemma nonsplit_existsUnique_lowUnit (hdeg : Module.finrank K L = 2) {n d : ℕ} (hd : d < n)
    {p : 𝒪[K]} (hp : Irreducible p)
    (α : NonsplitRepOfType K L n (d * TauCeti.ramificationIndex K L)) :
    ∃! v : (mainOrder K 𝒪[L] (n - d))ˣ,
      algebraMap 𝒪[K] 𝒪[L] (p ^ d) * ((v : mainOrder K 𝒪[L] (n - d)) : 𝒪[L]) = (α.val : 𝒪[L]) := by
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  obtain ⟨I, hI, hαI⟩ := mem_nonsplitRepsOfType_iff.mp α.property
  have hI_type : nonsplitIdealType I = d * TauCeti.ramificationIndex K L :=
    mem_nonsplitIdealsOfType_iff.mp hI
  have hlow : IsNonsplitLowIdeal I := by
    rw [isNonsplitLowIdeal_iff, nonsplitIdealEta_def, hI_type, nonsplitThreshold_def]
    exact Nat.mul_lt_mul_of_pos_right hd TauCeti.ramificationIndex_pos
  have heta : nonsplitLowEtaP hdeg hlow = d := by
    have hmul := nonsplitIdealEta_eq_mul_lowEtaP hdeg hlow
    rw [nonsplitIdealEta_def, hI_type, mul_comm d] at hmul
    exact (Nat.eq_of_mul_eq_mul_left TauCeti.ramificationIndex_pos hmul).symm
  obtain ⟨⟨a, b⟩, hdecomp, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp n α.val.1).mp α.val.2
  have ha_val : IsDiscreteValuationRing.addVal 𝒪[K] a = (d : ℕ∞) :=
    heta ▸ (coe_nonsplitLowEtaP_eq_addVal hdeg pb hp hlow hαI hdecomp).symm
  obtain ⟨u₀, hu₀⟩ := (dvr_addVal_eq_coe_iff_exists_unit_mul_pow hp).mp ha_val
  let z : 𝒪[L] := algebraMap 𝒪[K] 𝒪[L] (u₀ : 𝒪[K]) +
    algebraMap 𝒪[K] 𝒪[L] (b * p ^ (n - d)) * pb.gen
  have hz_mem : z ∈ mainOrder K 𝒪[L] (n - d) :=
    (mem_mainOrder_iff_exists_unique pb hdim hp (n - d) z).mpr
      ⟨((u₀ : 𝒪[K]), b), rfl, fun _ h' ↦
        Prod.ext (mainOrder_coords_eq pb hdim hp (n - d) h'.symm).1
          (mainOrder_coords_eq pb hdim hp (n - d) h'.symm).2⟩
  have hz_unit : IsUnit (⟨z, hz_mem⟩ : mainOrder K 𝒪[L] (n - d)) :=
    (isUnit_mainOrder_iff_fst_isUnit pb hdim hp (by omega) ⟨z, hz_mem⟩ (u₀ : 𝒪[K]) b rfl).mpr
      u₀.isUnit
  have hmul : algebraMap 𝒪[K] 𝒪[L] (p ^ d) * z = (α.val : 𝒪[L]) := by
    have hpow : p ^ d * (b * p ^ (n - d)) = b * p ^ n := by
      calc p ^ d * (b * p ^ (n - d)) = b * (p ^ (n - d) * p ^ d) := by ring
        _ = b * p ^ n := by rw [← pow_add, Nat.sub_add_cancel hd.le]
    calc
      algebraMap 𝒪[K] 𝒪[L] (p ^ d) * z
          = algebraMap 𝒪[K] 𝒪[L] ((u₀ : 𝒪[K]) * p ^ d) +
              algebraMap 𝒪[K] 𝒪[L] (p ^ d * (b * p ^ (n - d))) * pb.gen := by
            simp only [z, map_mul, mul_add]; ring
      _ = (α.val : 𝒪[L]) := by rw [← hu₀, hpow, ← hdecomp]
  exact ⟨hz_unit.unit, by simpa only [IsUnit.unit_spec] using hmul, fun w hw ↦ Units.ext <|
    Subtype.ext <| mul_left_cancel₀ (algebraMap_uniformizer_pow_ne_zero (L := L) hp d)
      (hw.trans (by simpa only [IsUnit.unit_spec] using hmul.symm))⟩

private lemma nonsplit_low_inv_mem (hdeg : Module.finrank K L = 2) {n d : ℕ} (hd : d < n)
    {p : 𝒪[K]} (hp : Irreducible p) (v : (mainOrder K 𝒪[L] (n - d))ˣ) :
    let x : 𝒪[L] := algebraMap 𝒪[K] 𝒪[L] (p ^ d) * ((v : mainOrder K 𝒪[L] (n - d)) : 𝒪[L])
    nonsplitElemType x = ((d * TauCeti.ramificationIndex K L : ℕ) : ℕ∞) ∧
      x ∈ mainOrder K 𝒪[L] n := by
  intro x
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  have hmem : x ∈ mainOrder K 𝒪[L] n := by
    rw [show x = ((v : mainOrder K 𝒪[L] (n - d)) : 𝒪[L]) * algebraMap 𝒪[K] 𝒪[L] (p ^ d) from
      mul_comm _ _]
    exact mul_uniformizer_pow_mem_mainOrder pb hdim hp hd.le (v : mainOrder K 𝒪[L] (n - d)).2
  obtain ⟨u, hu⟩ := v.isUnit.map (mainOrder K 𝒪[L] (n - d)).val
  have hu' : ((v : mainOrder K 𝒪[L] (n - d)) : 𝒪[L]) = (u : 𝒪[L]) := hu.symm
  have hu_val :
      IsDiscreteValuationRing.addVal 𝒪[L] ((v : mainOrder K 𝒪[L] (n - d)) : 𝒪[L]) = 0 := by
    rw [hu']
    exact (add_eq_zero.mp (by rw [← IsDiscreteValuationRing.addVal_mul, Units.mul_inv,
      IsDiscreteValuationRing.addVal_one])).1
  refine ⟨?_, hmem⟩
  rw [nonsplitElemType_def, IsDiscreteValuationRing.addVal_mul, TauCeti.addVal_algebraMap,
    hp.addVal_pow, hu_val, add_zero, nsmul_eq_mul, Nat.cast_mul, mul_comm]

/-- For a quadratic extension `L / K`, `d < n`, and a uniformizer `p` of `𝒪[K]`, the
`𝒪_nˣ`-equivariant bijection `Ψ_{d e} : 𝒪_n^[d e] ≃ 𝒪_{n - d}ˣ` sending `x` to `p ^ (-d) * x`. -/
noncomputable def nonsplitLowEquiv (hdeg : Module.finrank K L = 2) {n d : ℕ} (hd : d < n)
    {p : 𝒪[K]} (hp : Irreducible p) :
    NonsplitRepOfType K L n (d * TauCeti.ramificationIndex K L) ≃
      (mainOrder K 𝒪[L] (n - d))ˣ where
  toFun α := (nonsplit_existsUnique_lowUnit hdeg hd hp α).choose
  invFun v :=
    ⟨⟨algebraMap 𝒪[K] 𝒪[L] (p ^ d) * ((v : mainOrder K 𝒪[L] (n - d)) : 𝒪[L]),
        (nonsplit_low_inv_mem hdeg hd hp v).2⟩,
      (mem_nonsplitRepsOfType_iff_elemType_eq hdeg).mpr (nonsplit_low_inv_mem hdeg hd hp v).1⟩
  left_inv α := NonsplitRepOfType.ext <| Subtype.ext
    (nonsplit_existsUnique_lowUnit hdeg hd hp α).choose_spec.1
  right_inv v := ((nonsplit_existsUnique_lowUnit hdeg hd hp
    ⟨⟨algebraMap 𝒪[K] 𝒪[L] (p ^ d) * ((v : mainOrder K 𝒪[L] (n - d)) : 𝒪[L]),
        (nonsplit_low_inv_mem hdeg hd hp v).2⟩,
      (mem_nonsplitRepsOfType_iff_elemType_eq hdeg).mpr
        (nonsplit_low_inv_mem hdeg hd hp v).1⟩).choose_spec.2 v rfl).symm

/-- Multiplicative characterization of `nonsplitLowEquiv` in `𝒪[L]`: `p ^ d * Ψ_{d e}(α) = α`. -/
theorem algebraMap_pow_mul_nonsplitLowEquiv (hdeg : Module.finrank K L = 2) {n d : ℕ}
    (hd : d < n) {p : 𝒪[K]} (hp : Irreducible p)
    (α : NonsplitRepOfType K L n (d * TauCeti.ramificationIndex K L)) :
    algebraMap 𝒪[K] 𝒪[L] (p ^ d) *
        (((nonsplitLowEquiv hdeg hd hp α : (mainOrder K 𝒪[L] (n - d))ˣ) :
          mainOrder K 𝒪[L] (n - d)) : 𝒪[L]) = (α.val : 𝒪[L]) :=
  (nonsplit_existsUnique_lowUnit hdeg hd hp α).choose_spec.1

@[simp]
lemma nonsplitLowEquiv_symm_val (hdeg : Module.finrank K L = 2) {n d : ℕ} (hd : d < n)
    {p : 𝒪[K]} (hp : Irreducible p) (v : (mainOrder K 𝒪[L] (n - d))ˣ) :
    (((nonsplitLowEquiv hdeg hd hp).symm v).val : 𝒪[L]) =
      algebraMap 𝒪[K] 𝒪[L] (p ^ d) * ((v : mainOrder K 𝒪[L] (n - d)) : 𝒪[L]) := by rfl

/-- Field-level formula for `nonsplitLowEquiv` in `L`: `Ψ_{d e}(α) = (p⁻¹) ^ d * α`. -/
theorem coe_nonsplitLowEquiv (hdeg : Module.finrank K L = 2) {n d : ℕ} (hd : d < n)
    {p : 𝒪[K]} (hp : Irreducible p)
    (α : NonsplitRepOfType K L n (d * TauCeti.ramificationIndex K L)) :
    ((((nonsplitLowEquiv hdeg hd hp α : (mainOrder K 𝒪[L] (n - d))ˣ) :
        mainOrder K 𝒪[L] (n - d)) : 𝒪[L]) : L) =
      ((algebraMap K L (p : K))⁻¹ ^ d) * ((α.val : 𝒪[L]) : L) := by
  have hp_ne : algebraMap K L (p : K) ≠ 0 := fun h ↦
    hp.ne_zero (Subtype.ext ((algebraMap K L).injective (by simpa using h)))
  have hcoe_p : ((algebraMap 𝒪[K] 𝒪[L] (p ^ d) : 𝒪[L]) : L) = (algebraMap K L (p : K)) ^ d := by
    rw [map_pow, SubmonoidClass.coe_pow]; rfl
  have hmul := congrArg (Subtype.val : 𝒪[L] → L)
    (algebraMap_pow_mul_nonsplitLowEquiv hdeg hd hp α)
  rw [MulMemClass.coe_mul, hcoe_p] at hmul
  rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero d hp_ne), hmul]

/-- Left-multiplication `𝒪_nˣ`-equivariance of `nonsplitLowEquiv`. -/
theorem nonsplitLowEquiv_smul (hdeg : Module.finrank K L = 2) {n d : ℕ} (hd : d < n)
    {p : 𝒪[K]} (hp : Irreducible p) (u : (mainOrder K 𝒪[L] n)ˣ)
    (α : NonsplitRepOfType K L n (d * TauCeti.ramificationIndex K L)) :
    nonsplitLowEquiv hdeg hd hp (u • α) =
      Units.map (Subalgebra.inclusion (mainOrder_antitone K 𝒪[L] (Nat.sub_le n d))).toMonoidHom u *
        nonsplitLowEquiv hdeg hd hp α := by
  apply Units.ext; apply Subtype.ext
  apply mul_left_cancel₀ (algebraMap_uniformizer_pow_ne_zero (L := L) hp d)
  rw [algebraMap_pow_mul_nonsplitLowEquiv, nonsplitRepOfType_smul_val, Subalgebra.coe_mul,
    ← algebraMap_pow_mul_nonsplitLowEquiv hdeg hd hp α, Units.val_mul, Subalgebra.coe_mul,
    mul_left_comm]
  rfl

/-- Relative-index formula for nonsplit linear low-type fibers:
`|X_{d e}| = [𝒪_{n - d}ˣ : 𝒪_nˣ]` for `d < n`. -/
theorem natCard_nonsplitIdealsOfType_low_eq_relIndex (hdeg : Module.finrank K L = 2) {n d : ℕ}
    (hd : d < n) :
    Nat.card (nonsplitIdealsOfType K L n (d * TauCeti.ramificationIndex K L)) =
      (mainOrderUnitSubgroup K 𝒪[L] n).relIndex (mainOrderUnitSubgroup K 𝒪[L] (n - d)) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let φ : (mainOrder K 𝒪[L] n)ˣ →* (mainOrder K 𝒪[L] (n - d))ˣ :=
    Units.map (Subalgebra.inclusion (mainOrder_antitone K 𝒪[L] (Nat.sub_le n d))).toMonoidHom
  have hφ : Function.Injective φ := fun _ _ h ↦
    Units.ext (Subtype.ext (congrArg (fun x : (mainOrder K 𝒪[L] (n - d))ˣ ↦ (x.1 : 𝒪[L])) h))
  rw [Nat.card_congr (nonsplitOrbitEquivIdealsOfType K L n _).symm,
    natCard_orbitRelQuotient_eq_range_index φ hφ (nonsplitLowEquiv hdeg hd hp)
      (nonsplitLowEquiv_smul hdeg hd hp),
    inclusion_units_range_index_eq_relIndex (Nat.sub_le n d)]

/-- Multiplicative unit-index formula for nonsplit linear low-type fibers:
`|X_{d e}| * [𝒪[L]ˣ : 𝒪_{n - d}ˣ] = [𝒪[L]ˣ : 𝒪_nˣ]` for `d < n`. -/
theorem natCard_nonsplitIdealsOfType_low_mul (hdeg : Module.finrank K L = 2) {n d : ℕ}
    (hd : d < n) :
    Nat.card (nonsplitIdealsOfType K L n (d * TauCeti.ramificationIndex K L)) *
        unitSubgroupIndex K 𝒪[L] (n - d) = unitSubgroupIndex K 𝒪[L] n := by
  rw [natCard_nonsplitIdealsOfType_low_eq_relIndex hdeg hd]
  exact relIndex_mainOrderUnitSubgroup_mul_unitSubgroupIndex K 𝒪[L] (Nat.sub_le n d)

/-- Exact ratio formula for nonsplit linear low-type fibers:
`|X_{d e}| = [𝒪[L]ˣ : 𝒪_nˣ] / [𝒪[L]ˣ : 𝒪_{n - d}ˣ]` for `d < n`. -/
theorem natCard_nonsplitIdealsOfType_low (hdeg : Module.finrank K L = 2) {n d : ℕ} (hd : d < n) :
    Nat.card (nonsplitIdealsOfType K L n (d * TauCeti.ramificationIndex K L)) =
      unitSubgroupIndex K 𝒪[L] n / unitSubgroupIndex K 𝒪[L] (n - d) := by
  rw [← natCard_nonsplitIdealsOfType_low_mul hdeg hd,
    Nat.mul_div_cancel _ (nonsplit_unitSubgroupIndex_pos hdeg (n - d))]

/-- Every nonsplit low type `ω < n e` not of the form `d * e` has empty ideal fiber `X_ω`. -/
theorem nonsplitIdealsOfType_eq_empty_of_low_ne_mul (hdeg : Module.finrank K L = 2) {n ω : ℕ}
    (hlow : IsNonsplitLowType K L n ω)
    (hne : ∀ d : ℕ, ω ≠ d * TauCeti.ramificationIndex K L) :
    nonsplitIdealsOfType K L n ω = ∅ :=
  nonsplitIdealsOfType_eq_empty_of_not_dvd hdeg hlow fun ⟨d, hd⟩ ↦
    hne d (hd.trans (mul_comm _ _))

/-- Every ideal fiber `X_ω` in the nonsplit case is finite, for all `ω : ℕ`. -/
theorem finite_nonsplitIdealsOfType (hdeg : Module.finrank K L = 2) (n ω : ℕ) :
    Finite (nonsplitIdealsOfType K L n ω) := by
  by_cases hhigh : IsNonsplitHighType K L n ω
  · apply Nat.finite_of_card_ne_zero
    rw [natCard_nonsplitIdealsOfType_of_isHighType hdeg hhigh]
    exact (nonsplit_unitSubgroupIndex_pos hdeg n).ne'
  · have hlow : IsNonsplitLowType K L n ω := by
      rwa [← not_isNonsplitLowType_iff, not_not] at hhigh
    by_cases hdvd : TauCeti.ramificationIndex K L ∣ ω
    · obtain ⟨d, rfl⟩ := hdvd
      have hd_lt : d < n := by
        rw [isNonsplitLowType_iff, nonsplitThreshold_def, mul_comm] at hlow
        exact Nat.lt_of_mul_lt_mul_right hlow
      have hmul := natCard_nonsplitIdealsOfType_low_mul hdeg hd_lt
      rw [mul_comm d] at hmul
      refine Nat.finite_of_card_ne_zero fun h0 ↦ ?_
      rw [h0, zero_mul] at hmul
      exact (nonsplit_unitSubgroupIndex_pos hdeg n).ne' hmul.symm
    · have hempty := nonsplitIdealsOfType_eq_empty_of_not_dvd hdeg hlow hdvd
      have : IsEmpty (nonsplitIdealsOfType K L n ω) :=
        ⟨fun ⟨_, hI⟩ ↦ by rw [hempty] at hI; exact hI⟩
      infer_instance

end NonsplitLow

section SplitLow

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable (K) in
/-- Positivity of the unit subgroup index `[(𝒪[K] × 𝒪[K])ˣ : 𝒪_nˣ]`. -/
theorem split_unitSubgroupIndex_pos (n : ℕ) :
    0 < unitSubgroupIndex K (𝒪[K] × 𝒪[K]) n :=
  unitSubgroupIndex_pos (splitPowerBasis K) (splitPowerBasis_dim K) n

private lemma split_existsUnique_lowUnit {n d : ℕ} (hd : d < n) {p : 𝒪[K]} (hp : Irreducible p)
    (α : SplitRepOfType K n (d, d)) :
    ∃! v : (mainOrder K (𝒪[K] × 𝒪[K]) (n - d))ˣ,
      algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ d) *
          ((v : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]) =
        (α.val : 𝒪[K] × 𝒪[K]) := by
  obtain ⟨I, hI, hαI⟩ := mem_splitRepsOfType_iff.mp α.property
  have hI_type : splitIdealType I = (d, d) := mem_splitIdealsOfType_iff.mp hI
  have hlow : IsSplitLowIdeal I := by
    rw [isSplitLowIdeal_iff, isSplitLowType_iff, hI_type]; exact Or.inl hd
  have heta : splitLowEtaP hlow = d :=
    congrArg Prod.fst ((splitIdealType_eq_lowEtaP hlow).symm.trans hI_type)
  obtain ⟨⟨a, b⟩, hdecomp, _⟩ :=
    (mem_mainOrder_iff_exists_unique (splitPowerBasis K) (splitPowerBasis_dim K) hp n α.val.1).mp
      α.val.2
  have ha_val : IsDiscreteValuationRing.addVal 𝒪[K] a = (d : ℕ∞) :=
    heta ▸ (coe_splitLowEtaP_eq_addVal (splitPowerBasis K) hp hlow hαI hdecomp).symm
  obtain ⟨u₀, hu₀⟩ := (dvr_addVal_eq_coe_iff_exists_unit_mul_pow hp).mp ha_val
  let z : 𝒪[K] × 𝒪[K] := algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (u₀ : 𝒪[K]) +
    algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (b * p ^ (n - d)) * (splitPowerBasis K).gen
  have hz_mem : z ∈ mainOrder K (𝒪[K] × 𝒪[K]) (n - d) :=
    (mem_mainOrder_iff_exists_unique (splitPowerBasis K) (splitPowerBasis_dim K) hp (n - d) z).mpr
      ⟨((u₀ : 𝒪[K]), b), rfl, fun _ h' ↦
        Prod.ext
          (mainOrder_coords_eq (splitPowerBasis K) (splitPowerBasis_dim K) hp (n - d) h'.symm).1
          (mainOrder_coords_eq (splitPowerBasis K) (splitPowerBasis_dim K) hp (n - d) h'.symm).2⟩
  have hz_unit : IsUnit (⟨z, hz_mem⟩ : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) :=
    (isUnit_mainOrder_iff_fst_isUnit (splitPowerBasis K) (splitPowerBasis_dim K) hp (by omega)
      ⟨z, hz_mem⟩ (u₀ : 𝒪[K]) b rfl).mpr u₀.isUnit
  have hmul : algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ d) * z = (α.val : 𝒪[K] × 𝒪[K]) := by
    have hpow : p ^ d * (b * p ^ (n - d)) = b * p ^ n := by
      calc p ^ d * (b * p ^ (n - d)) = b * (p ^ (n - d) * p ^ d) := by ring
        _ = b * p ^ n := by rw [← pow_add, Nat.sub_add_cancel hd.le]
    calc
      algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ d) * z
          = algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) ((u₀ : 𝒪[K]) * p ^ d) +
              algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ d * (b * p ^ (n - d))) *
                (splitPowerBasis K).gen := by
            simp only [z, map_mul, mul_add]; ring
      _ = (α.val : 𝒪[K] × 𝒪[K]) := by rw [← hu₀, hpow, ← hdecomp]
  refine ⟨hz_unit.unit, by simpa only [IsUnit.unit_spec] using hmul, fun w hw ↦ Units.ext <|
    Subtype.ext ?_⟩
  have hEq : algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ d) *
      ((w : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]) =
      algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ d) *
        ((hz_unit.unit : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]) :=
    hw.trans (by simpa only [IsUnit.unit_spec] using hmul.symm)
  exact Prod.ext
    (mul_left_cancel₀ (pow_ne_zero d hp.ne_zero) (congrArg Prod.fst hEq))
    (mul_left_cancel₀ (pow_ne_zero d hp.ne_zero) (congrArg Prod.snd hEq))

private lemma split_low_inv_mem {n d : ℕ} (hd : d < n) {p : 𝒪[K]} (hp : Irreducible p)
    (v : (mainOrder K (𝒪[K] × 𝒪[K]) (n - d))ˣ) :
    let x : 𝒪[K] × 𝒪[K] :=
      algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ d) *
        ((v : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K])
    splitElemType x = ((d : ℕ∞), (d : ℕ∞)) ∧ x ∈ mainOrder K (𝒪[K] × 𝒪[K]) n := by
  intro x
  have hmem : x ∈ mainOrder K (𝒪[K] × 𝒪[K]) n := by
    rw [show x = ((v : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]) *
      algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ d) from mul_comm _ _]
    exact mul_uniformizer_pow_mem_mainOrder (splitPowerBasis K) (splitPowerBasis_dim K) hp hd.le
      (v : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)).2
  obtain ⟨u, hu⟩ := v.isUnit.map (mainOrder K (𝒪[K] × 𝒪[K]) (n - d)).val
  have hu' : ((v : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]) = (u : 𝒪[K] × 𝒪[K]) :=
    hu.symm
  refine ⟨Prod.ext ?_ ?_, hmem⟩
  · exact (dvr_addVal_eq_coe_iff_exists_unit_mul_pow hp).mpr ⟨(MulEquiv.prodUnits u).1, by
      change p ^ d * ((v : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]).1 =
        ((MulEquiv.prodUnits u).1 : 𝒪[K]) * p ^ d
      rw [hu', mul_comm]; rfl⟩
  · exact (dvr_addVal_eq_coe_iff_exists_unit_mul_pow hp).mpr ⟨(MulEquiv.prodUnits u).2, by
      change p ^ d * ((v : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]).2 =
        ((MulEquiv.prodUnits u).2 : 𝒪[K]) * p ^ d
      rw [hu', mul_comm]; rfl⟩

/-- For `d < n` and a uniformizer `p` of `𝒪[K]`, the `𝒪_nˣ`-equivariant bijection
`Ψ_{(d, d)} : 𝒪_n^[(d, d)] ≃ 𝒪_{n - d}ˣ` sending `x` to `p ^ (-d) * x` in the split case. -/
noncomputable def splitLowEquiv {n d : ℕ} (hd : d < n) {p : 𝒪[K]} (hp : Irreducible p) :
    SplitRepOfType K n (d, d) ≃ (mainOrder K (𝒪[K] × 𝒪[K]) (n - d))ˣ where
  toFun α := (split_existsUnique_lowUnit hd hp α).choose
  invFun v :=
    ⟨⟨algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ d) *
          ((v : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]),
        (split_low_inv_mem hd hp v).2⟩,
      mem_splitRepsOfType_iff_elemType_eq.mpr (split_low_inv_mem hd hp v).1⟩
  left_inv α := SplitRepOfType.ext <| Subtype.ext
    (split_existsUnique_lowUnit hd hp α).choose_spec.1
  right_inv v := ((split_existsUnique_lowUnit hd hp
    ⟨⟨algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ d) *
          ((v : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]),
        (split_low_inv_mem hd hp v).2⟩,
      mem_splitRepsOfType_iff_elemType_eq.mpr (split_low_inv_mem hd hp v).1⟩).choose_spec.2
    v rfl).symm

/-- Multiplicative characterization of `splitLowEquiv` in `𝒪[K] × 𝒪[K]`:
`p ^ d * Ψ_{(d, d)}(α) = α`. -/
theorem algebraMap_pow_mul_splitLowEquiv {n d : ℕ} (hd : d < n) {p : 𝒪[K]} (hp : Irreducible p)
    (α : SplitRepOfType K n (d, d)) :
    algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ d) *
        (((splitLowEquiv hd hp α : (mainOrder K (𝒪[K] × 𝒪[K]) (n - d))ˣ) :
          mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]) =
      (α.val : 𝒪[K] × 𝒪[K]) :=
  (split_existsUnique_lowUnit hd hp α).choose_spec.1

@[simp]
lemma splitLowEquiv_symm_val {n d : ℕ} (hd : d < n) {p : 𝒪[K]} (hp : Irreducible p)
    (v : (mainOrder K (𝒪[K] × 𝒪[K]) (n - d))ˣ) :
    (((splitLowEquiv hd hp).symm v).val : 𝒪[K] × 𝒪[K]) =
      algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ d) *
        ((v : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]) := by rfl

/-- Field-level formula for `splitLowEquiv` in `K × K`:
`Ψ_{(d, d)}(x₁, x₂) = ((p⁻¹) ^ d * x₁, (p⁻¹) ^ d * x₂)`. -/
theorem coe_splitLowEquiv {n d : ℕ} (hd : d < n) {p : 𝒪[K]} (hp : Irreducible p)
    (α : SplitRepOfType K n (d, d)) :
    (((((splitLowEquiv hd hp α : (mainOrder K (𝒪[K] × 𝒪[K]) (n - d))ˣ) :
        mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]).1 : K),
      ((((splitLowEquiv hd hp α : (mainOrder K (𝒪[K] × 𝒪[K]) (n - d))ˣ) :
        mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]).2 : K)) =
      (((p : K)⁻¹ ^ d) * ((α.val : 𝒪[K] × 𝒪[K]).1 : K),
        ((p : K)⁻¹ ^ d) * ((α.val : 𝒪[K] × 𝒪[K]).2 : K)) := by
  have hp_ne : (p : K) ≠ 0 := fun h ↦ hp.ne_zero (Subtype.ext h)
  have h1' : p ^ d * (((splitLowEquiv hd hp α : (mainOrder K (𝒪[K] × 𝒪[K]) (n - d))ˣ) :
      mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]).1 = (α.val : 𝒪[K] × 𝒪[K]).1 :=
    congrArg Prod.fst (algebraMap_pow_mul_splitLowEquiv hd hp α)
  have h2' : p ^ d * (((splitLowEquiv hd hp α : (mainOrder K (𝒪[K] × 𝒪[K]) (n - d))ˣ) :
      mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]).2 = (α.val : 𝒪[K] × 𝒪[K]).2 :=
    congrArg Prod.snd (algebraMap_pow_mul_splitLowEquiv hd hp α)
  have h1 := congrArg (Subtype.val : 𝒪[K] → K) h1'
  have h2 := congrArg (Subtype.val : 𝒪[K] → K) h2'
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at h1 h2
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero d hp_ne), h1]
  · rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero d hp_ne), h2]

/-- Left-multiplication `𝒪_nˣ`-equivariance of `splitLowEquiv`. -/
theorem splitLowEquiv_smul {n d : ℕ} (hd : d < n) {p : 𝒪[K]} (hp : Irreducible p)
    (u : (mainOrder K (𝒪[K] × 𝒪[K]) n)ˣ) (α : SplitRepOfType K n (d, d)) :
    splitLowEquiv hd hp (u • α) =
      Units.map (Subalgebra.inclusion
        (mainOrder_antitone K (𝒪[K] × 𝒪[K]) (Nat.sub_le n d))).toMonoidHom u *
        splitLowEquiv hd hp α := by
  apply Units.ext; apply Subtype.ext
  let ι := Units.map
    (Subalgebra.inclusion (mainOrder_antitone K (𝒪[K] × 𝒪[K]) (Nat.sub_le n d))).toMonoidHom
  have hmul : algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ d) *
        (((splitLowEquiv hd hp (u • α) : _) : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]) =
      algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ d) *
        (((ι u * splitLowEquiv hd hp α : _) : mainOrder K (𝒪[K] × 𝒪[K]) (n - d)) : 𝒪[K] × 𝒪[K]) :=
    by
      rw [algebraMap_pow_mul_splitLowEquiv, splitRepOfType_smul_val, Subalgebra.coe_mul,
        ← algebraMap_pow_mul_splitLowEquiv hd hp α, Units.val_mul, Subalgebra.coe_mul,
        mul_left_comm]
      rfl
  exact Prod.ext
    (mul_left_cancel₀ (pow_ne_zero d hp.ne_zero) (congrArg Prod.fst hmul))
    (mul_left_cancel₀ (pow_ne_zero d hp.ne_zero) (congrArg Prod.snd hmul))

/-- Relative-index formula for split diagonal low-type fibers:
`|X_{(d, d)}| = [𝒪_{n - d}ˣ : 𝒪_nˣ]` for `d < n`. -/
theorem natCard_splitIdealsOfType_low_eq_relIndex {n d : ℕ} (hd : d < n) :
    Nat.card (splitIdealsOfType K n (d, d)) =
      (mainOrderUnitSubgroup K (𝒪[K] × 𝒪[K]) n).relIndex
        (mainOrderUnitSubgroup K (𝒪[K] × 𝒪[K]) (n - d)) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let φ : (mainOrder K (𝒪[K] × 𝒪[K]) n)ˣ →* (mainOrder K (𝒪[K] × 𝒪[K]) (n - d))ˣ :=
    Units.map (Subalgebra.inclusion
      (mainOrder_antitone K (𝒪[K] × 𝒪[K]) (Nat.sub_le n d))).toMonoidHom
  have hφ : Function.Injective φ := fun _ _ h ↦ Units.ext (Subtype.ext
    (congrArg (fun x : (mainOrder K (𝒪[K] × 𝒪[K]) (n - d))ˣ ↦ (x.1 : 𝒪[K] × 𝒪[K])) h))
  rw [Nat.card_congr (splitOrbitEquivIdealsOfType K n (d, d)).symm,
    natCard_orbitRelQuotient_eq_range_index φ hφ (splitLowEquiv hd hp) (splitLowEquiv_smul hd hp),
    inclusion_units_range_index_eq_relIndex (Nat.sub_le n d)]

/-- Multiplicative unit-index formula for split diagonal low-type fibers:
`|X_{(d, d)}| * [(𝒪[K] × 𝒪[K])ˣ : 𝒪_{n - d}ˣ] = [(𝒪[K] × 𝒪[K])ˣ : 𝒪_nˣ]` for `d < n`. -/
theorem natCard_splitIdealsOfType_low_mul {n d : ℕ} (hd : d < n) :
    Nat.card (splitIdealsOfType K n (d, d)) * unitSubgroupIndex K (𝒪[K] × 𝒪[K]) (n - d) =
      unitSubgroupIndex K (𝒪[K] × 𝒪[K]) n := by
  rw [natCard_splitIdealsOfType_low_eq_relIndex hd]
  exact relIndex_mainOrderUnitSubgroup_mul_unitSubgroupIndex K (𝒪[K] × 𝒪[K]) (Nat.sub_le n d)

/-- Exact ratio formula for split diagonal low-type fibers:
`|X_{(d, d)}| = [(𝒪[K] × 𝒪[K])ˣ : 𝒪_nˣ] / [(𝒪[K] × 𝒪[K])ˣ : 𝒪_{n - d}ˣ]` for `d < n`. -/
theorem natCard_splitIdealsOfType_low {n d : ℕ} (hd : d < n) :
    Nat.card (splitIdealsOfType K n (d, d)) =
      unitSubgroupIndex K (𝒪[K] × 𝒪[K]) n / unitSubgroupIndex K (𝒪[K] × 𝒪[K]) (n - d) := by
  rw [← natCard_splitIdealsOfType_low_mul hd,
    Nat.mul_div_cancel _ (split_unitSubgroupIndex_pos K (n - d))]

variable (K) in
/-- Every ideal fiber `X_ω` in the split case is finite, for all `ω : ℕ × ℕ`. -/
theorem finite_splitIdealsOfType (n : ℕ) (ω : ℕ × ℕ) :
    Finite (splitIdealsOfType K n ω) := by
  by_cases hhigh : IsSplitHighType n ω
  · apply Nat.finite_of_card_ne_zero
    rw [natCard_splitIdealsOfType_of_isHighType hhigh]
    exact (split_unitSubgroupIndex_pos K n).ne'
  · have hlow : IsSplitLowType n ω := by
      rwa [← not_isSplitLowType_iff, not_not] at hhigh
    by_cases heq : ω.1 = ω.2
    · rcases ω with ⟨d, d'⟩; dsimp only at heq; subst heq
      have hd : d < n := by rcases (isSplitLowType_iff n (d, d)).mp hlow with h | h <;> exact h
      have hmul := natCard_splitIdealsOfType_low_mul (K := K) hd
      refine Nat.finite_of_card_ne_zero fun h0 ↦ ?_
      rw [h0, zero_mul] at hmul
      exact (split_unitSubgroupIndex_pos K n).ne' hmul.symm
    · have hempty := splitIdealsOfType_eq_empty_of_ne (K := K) hlow heq
      have : IsEmpty (splitIdealsOfType K n ω) := ⟨fun ⟨_, hI⟩ ↦ by rw [hempty] at hI; exact hI⟩
      infer_instance

end SplitLow

/-! ### Part 3: Euler factors, summability, fiber grouping, and principal expansion -/

section EulerAndCpow

private lemma norm_cpow_neg_mul_lt_one {q k : ℕ} (hq : 1 < q) (hk : 0 < k) {s : ℂ}
    (hs : 0 < s.re) :
    ‖(q : ℂ) ^ (-(k : ℂ) * s)‖ < 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr hq
  rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
  have hneg : (-(k : ℂ) * s).re < 0 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    simp only [Complex.mul_re, Complex.neg_re, Complex.natCast_re, Complex.neg_im,
      Complex.natCast_im, neg_zero, zero_mul, sub_zero]
    nlinarith
  simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hq_gt1 hneg

private lemma cpow_nat_mul_eq_pow {q : ℕ} (hq : 0 < q) (z : ℂ) (m : ℕ) :
    (q : ℂ) ^ ((m : ℂ) * z) = ((q : ℂ) ^ z) ^ m := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← ih, ← Complex.cpow_add _ _ hq0]
    congr 1; push_cast; ring

private lemma cpow_neg_nat_mul_eq_pow {q : ℕ} (hq : 0 < q) (m : ℕ) (z : ℂ) :
    (q : ℂ) ^ (-(m : ℂ) * z) = ((q : ℂ) ^ (-z)) ^ m := by
  rw [← cpow_nat_mul_eq_pow hq (-z) m]; congr 1; ring

private lemma tsum_const_of_finite {α : Type*} [Finite α] (c : ℂ) :
    ∑' _ : α, c = (Nat.card α : ℂ) * c := by
  have := Fintype.ofFinite α
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

private lemma tsum_const_real_of_finite {α : Type*} [Finite α] (c : ℝ) :
    ∑' _ : α, c = (Nat.card α : ℝ) * c := by
  have := Fintype.ofFinite α
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- The Euler denominator factor `V(s) = 1 - q ^ (-f s)` in the nonsplit quadratic case, where
`q = Nat.card 𝓀[K]` and `f = TauCeti.inertiaDegree K L`. -/
noncomputable def nonsplitEulerFactor (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] (s : ℂ) : ℂ :=
  1 - (Nat.card 𝓀[K] : ℂ) ^ (-(TauCeti.inertiaDegree K L : ℂ) * s)

lemma nonsplitEulerFactor_def (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] (s : ℂ) :
    nonsplitEulerFactor K L s =
      1 - (Nat.card 𝓀[K] : ℂ) ^ (-(TauCeti.inertiaDegree K L : ℂ) * s) := by rfl

/-- The nonsplit Euler factor `1 - q ^ (-f s)` is nonzero whenever `0 < s.re`. -/
theorem nonsplitEulerFactor_ne_zero (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] {s : ℂ}
    (hs : 0 < s.re) :
    nonsplitEulerFactor K L s ≠ 0 := by
  rw [nonsplitEulerFactor_def, sub_ne_zero]
  intro h
  have hlt := norm_cpow_neg_mul_lt_one (Finite.one_lt_card (α := 𝓀[K]))
    (TauCeti.inertiaDegree_pos (K := K) (L := L)) hs
  rw [← h, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- The Euler denominator factor `V(s) = (1 - q ^ (-s)) ^ 2` in the split quadratic case, where
`q = Nat.card 𝓀[K]`. -/
noncomputable def splitEulerFactor (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (s : ℂ) : ℂ :=
  (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2

lemma splitEulerFactor_def (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (s : ℂ) :
    splitEulerFactor K s = (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 := by rfl

/-- The split Euler factor `(1 - q ^ (-s)) ^ 2` is nonzero whenever `0 < s.re`. -/
theorem splitEulerFactor_ne_zero (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {s : ℂ} (hs : 0 < s.re) :
    splitEulerFactor K s ≠ 0 := by
  rw [splitEulerFactor_def]
  refine pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ ?_)
  have hlt := norm_cpow_neg_mul_lt_one (Finite.one_lt_card (α := 𝓀[K])) Nat.zero_lt_one hs
  simp only [Nat.cast_one, neg_mul, one_mul] at hlt
  rw [← h, norm_one] at hlt
  exact lt_irrefl 1 hlt

end EulerAndCpow

section NonsplitPrincipalExpansion

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

private lemma natCard_nonsplitIdealsOfType_le (hdeg : Module.finrank K L = 2) (n ω : ℕ) :
    Nat.card (nonsplitIdealsOfType K L n ω) ≤ unitSubgroupIndex K 𝒪[L] n := by
  by_cases hhigh : IsNonsplitHighType K L n ω
  · exact (natCard_nonsplitIdealsOfType_of_isHighType hdeg hhigh).le
  · have hlow : IsNonsplitLowType K L n ω := by
      rwa [← not_isNonsplitLowType_iff, not_not] at hhigh
    by_cases hdvd : TauCeti.ramificationIndex K L ∣ ω
    · obtain ⟨d, rfl⟩ := hdvd
      have hd_lt : d < n := by
        rw [isNonsplitLowType_iff, nonsplitThreshold_def, mul_comm] at hlow
        exact Nat.lt_of_mul_lt_mul_right hlow
      have hmul := natCard_nonsplitIdealsOfType_low_mul hdeg hd_lt
      rw [mul_comm d] at hmul
      calc Nat.card (nonsplitIdealsOfType K L n (TauCeti.ramificationIndex K L * d))
          ≤ Nat.card (nonsplitIdealsOfType K L n (TauCeti.ramificationIndex K L * d)) *
              unitSubgroupIndex K 𝒪[L] (n - d) :=
            Nat.le_mul_of_pos_right _ (nonsplit_unitSubgroupIndex_pos hdeg (n - d))
        _ = unitSubgroupIndex K 𝒪[L] n := hmul
    · rw [nonsplitIdealsOfType_eq_empty_of_not_dvd hdeg hlow hdvd]
      simp

private noncomputable def nonsplitSigmaEquiv (n : ℕ) :
    (Σ ω : ℕ, nonsplitIdealsOfType K L n ω) ≃
      finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n) where
  toFun p := p.2.1
  invFun I := ⟨nonsplitIdealType I, ⟨I, mem_nonsplitIdealsOfType_iff.mpr rfl⟩⟩
  left_inv := fun ⟨ω, ⟨I, hI⟩⟩ ↦ by
    have hEq : nonsplitIdealType I = ω := mem_nonsplitIdealsOfType_iff.mp hI
    subst hEq; rfl
  right_inv _ := rfl

private lemma nonsplit_summable_typeTerms (hdeg : Module.finrank K L = 2) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    Summable (fun ω : ℕ ↦
      (Nat.card (nonsplitIdealsOfType K L n ω) : ℝ) *
        ‖(Nat.card 𝓀[K] : ℂ) ^ (-(nonsplitTypeContribution K L ω : ℂ) * s)‖) := by
  let r : ℂ := (Nat.card 𝓀[K] : ℂ) ^ (-(TauCeti.inertiaDegree K L : ℂ) * s)
  have hr_lt : ‖r‖ < 1 :=
    norm_cpow_neg_mul_lt_one (Finite.one_lt_card (α := 𝓀[K]))
      (TauCeti.inertiaDegree_pos (K := K) (L := L)) hs
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    (fun ω ↦ ?_) ((summable_geometric_of_lt_one (norm_nonneg r) hr_lt).mul_left
      (unitSubgroupIndex K 𝒪[L] n : ℝ))
  have hpow : (Nat.card 𝓀[K] : ℂ) ^ (-(nonsplitTypeContribution K L ω : ℂ) * s) = r ^ ω := by
    rw [nonsplitTypeContribution_def, Nat.cast_mul,
      show -((TauCeti.inertiaDegree K L : ℂ) * (ω : ℂ)) * s =
        (ω : ℂ) * (-(TauCeti.inertiaDegree K L : ℂ) * s) by ring]
    exact cpow_nat_mul_eq_pow (Nat.card_pos (α := 𝓀[K])) _ ω
  rw [hpow, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (natCard_nonsplitIdealsOfType_le hdeg n ω)) (pow_nonneg (norm_nonneg r) ω)

/-- For every quadratic extension `L / K`, `n : ℕ`, and `s : ℂ` with `0 < s.re`, the principal
ideal Dirichlet series `orderZetaPrincipal (mainOrder K 𝒪[L] n) s` is summable. -/
theorem nonsplit_summable_orderZetaPrincipal (hdeg : Module.finrank K L = 2) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    Summable (fun I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n) ↦
      ((Nat.card (mainOrder K 𝒪[L] n ⧸ I.1) : ℂ) ^ s)⁻¹) := by
  let g : (Σ ω : ℕ, nonsplitIdealsOfType K L n ω) → ℂ :=
    fun p ↦ ((Nat.card (mainOrder K 𝒪[L] n ⧸ p.2.1.1) : ℂ) ^ s)⁻¹
  have hnorm_sigma : Summable (fun p ↦ ‖g p‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun ω ↦ ?_, ?_⟩
    · have := finite_nonsplitIdealsOfType hdeg n ω
      exact Summable.of_finite
    · convert nonsplit_summable_typeTerms hdeg n hs using 1
      ext ω
      have := finite_nonsplitIdealsOfType hdeg n ω
      have hcon : ∀ I : nonsplitIdealsOfType K L n ω,
          ‖g ⟨ω, I⟩‖ = ‖(Nat.card 𝓀[K] : ℂ) ^ (-(nonsplitTypeContribution K L ω : ℂ) * s)‖ := by
        intro I
        simp only [g, nonsplit_cpow_quotient_inv_eq hdeg n I.1 s,
          mem_nonsplitIdealsOfType_iff.mp I.2]
      simp_rw [hcon]
      exact tsum_const_real_of_finite _
  exact (nonsplitSigmaEquiv (K := K) (L := L) n).summable_iff.mp hnorm_sigma.of_norm

/-- Type-fiber grouping of the principal zeta function in the nonsplit case:
`ζ_n^P(s) = ∑' ω, |X_ω| * q ^ (-c(ω) * s)` for `0 < s.re`. -/
theorem nonsplit_orderZetaPrincipal_eq_tsum_types (hdeg : Module.finrank K L = 2) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    orderZetaPrincipal (mainOrder K 𝒪[L] n) s =
      ∑' ω : ℕ, (Nat.card (nonsplitIdealsOfType K L n ω) : ℂ) *
        (Nat.card 𝓀[K] : ℂ) ^ (-(nonsplitTypeContribution K L ω : ℂ) * s) := by
  let e := nonsplitSigmaEquiv (K := K) (L := L) n
  have hsum : Summable (fun p : Σ ω : ℕ, nonsplitIdealsOfType K L n ω ↦
      ((Nat.card (mainOrder K 𝒪[L] n ⧸ (e p).1) : ℂ) ^ s)⁻¹) :=
    e.summable_iff.mpr (nonsplit_summable_orderZetaPrincipal hdeg n hs)
  rw [orderZetaPrincipal_def, ← e.tsum_eq,
    hsum.tsum_sigma' (fun ω ↦ by
      have := finite_nonsplitIdealsOfType hdeg n ω
      exact Summable.of_finite)]
  refine tsum_congr fun ω ↦ ?_
  have := finite_nonsplitIdealsOfType hdeg n ω
  have hcon : ∀ I : nonsplitIdealsOfType K L n ω,
      ((Nat.card (mainOrder K 𝒪[L] n ⧸ (e ⟨ω, I⟩).1) : ℂ) ^ s)⁻¹ =
        (Nat.card 𝓀[K] : ℂ) ^ (-(nonsplitTypeContribution K L ω : ℂ) * s) := fun I ↦ by
    change ((Nat.card (mainOrder K 𝒪[L] n ⧸ I.1.1) : ℂ) ^ s)⁻¹ = _
    rw [nonsplit_cpow_quotient_inv_eq hdeg n I.1 s, mem_nonsplitIdealsOfType_iff.mp I.2]
  simp_rw [hcon]
  exact tsum_const_of_finite _

/-- Closed-form principal expansion in the nonsplit case: for every quadratic extension `L / K`,
`n : ℕ`, and `s : ℂ` with `0 < s.re`,
`ζ_n^P(s) = ∑_{d < n} ([𝒪_0ˣ : 𝒪_nˣ] / [𝒪_0ˣ : 𝒪_{n-d}ˣ]) * (q^(2 d s))⁻¹ + [𝒪_0ˣ : 𝒪_nˣ] /
(q^(2 n s) * V(s))`. -/
theorem nonsplit_orderZetaPrincipal_eq (hdeg : Module.finrank K L = 2) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    orderZetaPrincipal (mainOrder K 𝒪[L] n) s =
      (∑ d ∈ Finset.range n,
        ((unitSubgroupIndex K 𝒪[L] n : ℂ) / (unitSubgroupIndex K 𝒪[L] (n - d) : ℂ)) *
          ((Nat.card 𝓀[K] : ℂ) ^ ((2 * d : ℂ) * s))⁻¹) +
      (unitSubgroupIndex K 𝒪[L] n : ℂ) /
        (((Nat.card 𝓀[K] : ℂ) ^ ((2 * n : ℂ) * s)) * nonsplitEulerFactor K L s) := by
  have hef : TauCeti.ramificationIndex K L * TauCeti.inertiaDegree K L = 2 :=
    (TauCeti.ramificationIndex_mul_inertiaDegree K L).trans hdeg
  have he_pos : 0 < TauCeti.ramificationIndex K L := TauCeti.ramificationIndex_pos
  have hq_pos : 0 < Nat.card 𝓀[K] := Nat.card_pos
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  let f : ℕ → ℂ := fun ω ↦
    (Nat.card (nonsplitIdealsOfType K L n ω) : ℂ) *
      (Nat.card 𝓀[K] : ℂ) ^ (-(nonsplitTypeContribution K L ω : ℂ) * s)
  have hf_sum : Summable f := Summable.of_norm <| by
    convert nonsplit_summable_typeTerms hdeg n hs using 1
    ext ω; simp [f]
  rw [nonsplit_orderZetaPrincipal_eq_tsum_types hdeg n hs]
  change ∑' ω, f ω = _
  rw [← hf_sum.sum_add_tsum_nat_add (n * TauCeti.ramificationIndex K L)]
  congr 1
  · let e := TauCeti.ramificationIndex K L
    have hinj : Set.InjOn (fun d : ℕ ↦ d * e) (Finset.range n : Set ℕ) :=
      fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right he_pos h
    have hsub : (Finset.range n).image (fun d ↦ d * e) ⊆ Finset.range (n * e) := by
      intro ω hω; rcases Finset.mem_image.mp hω with ⟨d, hd, rfl⟩
      exact Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hd) he_pos)
    have hzero : ∀ ω ∈ Finset.range (n * e),
        ω ∉ (Finset.range n).image (fun d ↦ d * e) → f ω = 0 := by
      intro ω hω hnot
      have hlow : IsNonsplitLowType K L n ω := by
        rw [isNonsplitLowType_iff, nonsplitThreshold_def]; exact Finset.mem_range.mp hω
      have hndvd : ¬ e ∣ ω := by
        rintro ⟨d, rfl⟩
        exact hnot <| Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr <|
          Nat.lt_of_mul_lt_mul_left (by simpa only [mul_comm n e] using Finset.mem_range.mp hω),
          mul_comm d e⟩
      simp [f, nonsplitIdealsOfType_eq_empty_of_not_dvd hdeg hlow hndvd]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hcard_c : (Nat.card (nonsplitIdealsOfType K L n (d * e)) : ℂ) =
        (unitSubgroupIndex K 𝒪[L] n : ℂ) / (unitSubgroupIndex K 𝒪[L] (n - d) : ℂ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (nonsplit_unitSubgroupIndex_pos hdeg (n - d)).ne')]
      exact_mod_cast natCard_nonsplitIdealsOfType_low_mul hdeg (Finset.mem_range.mp hd)
    have hc_eq : nonsplitTypeContribution K L (d * e) = 2 * d := by
      rw [nonsplitTypeContribution_def]
      calc TauCeti.inertiaDegree K L * (d * e) = (e * TauCeti.inertiaDegree K L) * d := by ring
        _ = 2 * d := by rw [hef]
    simp only [f, hcard_c, hc_eq, Nat.cast_mul, Nat.cast_ofNat, ← Complex.cpow_neg, neg_mul]
  · let r : ℂ := (Nat.card 𝓀[K] : ℂ) ^ (-(TauCeti.inertiaDegree K L : ℂ) * s)
    have hr_lt : ‖r‖ < 1 :=
      norm_cpow_neg_mul_lt_one (Finite.one_lt_card (α := 𝓀[K]))
        (TauCeti.inertiaDegree_pos (K := K) (L := L)) hs
    have hterm : ∀ j : ℕ,
        f (j + n * TauCeti.ramificationIndex K L) =
          ((unitSubgroupIndex K 𝒪[L] n : ℂ) *
            ((Nat.card 𝓀[K] : ℂ) ^ ((2 * n : ℂ) * s))⁻¹) * r ^ j := fun j ↦ by
      have hhigh : IsNonsplitHighType K L n (j + n * TauCeti.ramificationIndex K L) := by
        rw [isNonsplitHighType_iff, nonsplitThreshold_def]; exact Nat.le_add_left _ _
      have hc_eq : nonsplitTypeContribution K L (j + n * TauCeti.ramificationIndex K L) =
          2 * n + j * TauCeti.inertiaDegree K L := by
        rw [nonsplitTypeContribution_def]
        calc TauCeti.inertiaDegree K L * (j + n * TauCeti.ramificationIndex K L)
            = (TauCeti.ramificationIndex K L * TauCeti.inertiaDegree K L) * n +
                j * TauCeti.inertiaDegree K L := by ring
          _ = 2 * n + j * TauCeti.inertiaDegree K L := by rw [hef]
      simp only [f, natCard_nonsplitIdealsOfType_of_isHighType hdeg hhigh, hc_eq]
      rw [mul_assoc]
      congr 1
      rw [← Complex.cpow_neg, ← cpow_nat_mul_eq_pow hq_pos _ j, ← Complex.cpow_add _ _ hq0]
      congr 1; push_cast; ring
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hr_lt, ← nonsplitEulerFactor_def,
      div_eq_mul_inv, mul_inv, mul_assoc]

end NonsplitPrincipalExpansion

section SplitPrincipalExpansion

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma natCard_splitIdealsOfType_le (n : ℕ) (ω : ℕ × ℕ) :
    Nat.card (splitIdealsOfType K n ω) ≤ unitSubgroupIndex K (𝒪[K] × 𝒪[K]) n := by
  by_cases hhigh : IsSplitHighType n ω
  · exact (natCard_splitIdealsOfType_of_isHighType hhigh).le
  · have hlow : IsSplitLowType n ω := by
      rwa [← not_isSplitLowType_iff, not_not] at hhigh
    by_cases heq : ω.1 = ω.2
    · rcases ω with ⟨d, d'⟩; dsimp only at heq; subst heq
      have hd : d < n := by rcases (isSplitLowType_iff n (d, d)).mp hlow with h | h <;> exact h
      calc Nat.card (splitIdealsOfType K n (d, d))
          ≤ Nat.card (splitIdealsOfType K n (d, d)) *
              unitSubgroupIndex K (𝒪[K] × 𝒪[K]) (n - d) :=
            Nat.le_mul_of_pos_right _ (split_unitSubgroupIndex_pos K (n - d))
        _ = unitSubgroupIndex K (𝒪[K] × 𝒪[K]) n := natCard_splitIdealsOfType_low_mul (K := K) hd
    · rw [splitIdealsOfType_eq_empty_of_ne (K := K) hlow heq]
      simp

private noncomputable def splitSigmaEquiv (n : ℕ) :
    (Σ ω : ℕ × ℕ, splitIdealsOfType K n ω) ≃
      finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n) where
  toFun p := p.2.1
  invFun I := ⟨splitIdealType I, ⟨I, mem_splitIdealsOfType_iff.mpr rfl⟩⟩
  left_inv := fun ⟨ω, ⟨I, hI⟩⟩ ↦ by
    have hEq : splitIdealType I = ω := mem_splitIdealsOfType_iff.mp hI
    subst hEq; rfl
  right_inv _ := rfl

private lemma split_summable_geomProd {s : ℂ} (hs : 0 < s.re) :
    Summable (fun ω : ℕ × ℕ ↦
      ‖(Nat.card 𝓀[K] : ℂ) ^ (-s)‖ ^ ω.1 * ‖(Nat.card 𝓀[K] : ℂ) ^ (-s)‖ ^ ω.2) := by
  let r : ℂ := (Nat.card 𝓀[K] : ℂ) ^ (-s)
  have hr_lt : ‖r‖ < 1 := by
    simpa only [Nat.cast_one, neg_mul, one_mul] using
      norm_cpow_neg_mul_lt_one (Finite.one_lt_card (α := 𝓀[K])) Nat.zero_lt_one hs
  have hgeom : Summable (fun k : ℕ ↦ ‖r‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg r) hr_lt
  exact hgeom.mul_of_nonneg hgeom (fun _ ↦ pow_nonneg (norm_nonneg r) _)
    (fun _ ↦ pow_nonneg (norm_nonneg r) _)

private lemma split_summable_typeTerms (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun ω : ℕ × ℕ ↦
      (Nat.card (splitIdealsOfType K n ω) : ℝ) *
        ‖(Nat.card 𝓀[K] : ℂ) ^ (-(splitTypeContribution ω : ℂ) * s)‖) := by
  have hq_pos : 0 < Nat.card 𝓀[K] := Nat.card_pos
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    (fun ω ↦ ?_) ((split_summable_geomProd (K := K) hs).mul_left
      (unitSubgroupIndex K (𝒪[K] × 𝒪[K]) n : ℝ))
  have hpow : (Nat.card 𝓀[K] : ℂ) ^ (-(splitTypeContribution ω : ℂ) * s) =
      ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ ω.1 * ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ ω.2 := by
    rw [← cpow_neg_nat_mul_eq_pow hq_pos ω.1 s, ← cpow_neg_nat_mul_eq_pow hq_pos ω.2 s,
      ← Complex.cpow_add _ _ hq0, splitTypeContribution_def]
    congr 1; push_cast; ring
  rw [hpow, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (natCard_splitIdealsOfType_le (K := K) n ω))
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))

variable (K) in
/-- For every `n : ℕ` and `s : ℂ` with `0 < s.re`, the principal ideal Dirichlet series
`orderZetaPrincipal (mainOrder K (𝒪[K] × 𝒪[K]) n) s` is summable. -/
theorem split_summable_orderZetaPrincipal (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n) ↦
      ((Nat.card (mainOrder K (𝒪[K] × 𝒪[K]) n ⧸ I.1) : ℂ) ^ s)⁻¹) := by
  let g : (Σ ω : ℕ × ℕ, splitIdealsOfType K n ω) → ℂ :=
    fun p ↦ ((Nat.card (mainOrder K (𝒪[K] × 𝒪[K]) n ⧸ p.2.1.1) : ℂ) ^ s)⁻¹
  have hnorm_sigma : Summable (fun p ↦ ‖g p‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun ω ↦ ?_, ?_⟩
    · have := finite_splitIdealsOfType K n ω
      exact Summable.of_finite
    · convert split_summable_typeTerms (K := K) n hs using 1
      ext ω
      have := finite_splitIdealsOfType K n ω
      have hcon : ∀ I : splitIdealsOfType K n ω,
          ‖g ⟨ω, I⟩‖ = ‖(Nat.card 𝓀[K] : ℂ) ^ (-(splitTypeContribution ω : ℂ) * s)‖ := by
        intro I
        simp only [g, split_cpow_quotient_inv_eq K n I.1 s, mem_splitIdealsOfType_iff.mp I.2]
      simp_rw [hcon]
      exact tsum_const_real_of_finite _
  exact (splitSigmaEquiv (K := K) n).summable_iff.mp hnorm_sigma.of_norm

variable (K) in
/-- Type-fiber grouping of the principal zeta function in the split case:
`ζ_n^P(s) = ∑' ω, |X_ω| * q ^ (-c(ω) * s)` for `0 < s.re`. -/
theorem split_orderZetaPrincipal_eq_tsum_types (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    orderZetaPrincipal (mainOrder K (𝒪[K] × 𝒪[K]) n) s =
      ∑' ω : ℕ × ℕ, (Nat.card (splitIdealsOfType K n ω) : ℂ) *
        (Nat.card 𝓀[K] : ℂ) ^ (-(splitTypeContribution ω : ℂ) * s) := by
  let e := splitSigmaEquiv (K := K) n
  have hsum : Summable (fun p : Σ ω : ℕ × ℕ, splitIdealsOfType K n ω ↦
      ((Nat.card (mainOrder K (𝒪[K] × 𝒪[K]) n ⧸ (e p).1) : ℂ) ^ s)⁻¹) :=
    e.summable_iff.mpr (split_summable_orderZetaPrincipal K n hs)
  rw [orderZetaPrincipal_def, ← e.tsum_eq,
    hsum.tsum_sigma' (fun ω ↦ by
      have := finite_splitIdealsOfType K n ω
      exact Summable.of_finite)]
  refine tsum_congr fun ω ↦ ?_
  have := finite_splitIdealsOfType K n ω
  have hcon : ∀ I : splitIdealsOfType K n ω,
      ((Nat.card (mainOrder K (𝒪[K] × 𝒪[K]) n ⧸ (e ⟨ω, I⟩).1) : ℂ) ^ s)⁻¹ =
        (Nat.card 𝓀[K] : ℂ) ^ (-(splitTypeContribution ω : ℂ) * s) := fun I ↦ by
    change ((Nat.card (mainOrder K (𝒪[K] × 𝒪[K]) n ⧸ I.1.1) : ℂ) ^ s)⁻¹ = _
    rw [split_cpow_quotient_inv_eq K n I.1 s, mem_splitIdealsOfType_iff.mp I.2]
  simp_rw [hcon]
  exact tsum_const_of_finite _

private lemma split_low_tsum_eq (n : ℕ) (s : ℂ) :
    ∑' ω : {ω : ℕ × ℕ // IsSplitLowType n ω},
        (Nat.card (splitIdealsOfType K n ω.1) : ℂ) *
          (Nat.card 𝓀[K] : ℂ) ^ (-(splitTypeContribution ω.1 : ℂ) * s) =
      ∑ d ∈ Finset.range n,
        ((unitSubgroupIndex K (𝒪[K] × 𝒪[K]) n : ℂ) /
          (unitSubgroupIndex K (𝒪[K] × 𝒪[K]) (n - d) : ℂ)) *
          ((Nat.card 𝓀[K] : ℂ) ^ ((2 * d : ℂ) * s))⁻¹ := by
  classical
  let f : ℕ × ℕ → ℂ := fun ω ↦
    (Nat.card (splitIdealsOfType K n ω) : ℂ) *
      (Nat.card 𝓀[K] : ℂ) ^ (-(splitTypeContribution ω : ℂ) * s)
  let emb : Fin n → {ω : ℕ × ℕ // IsSplitLowType n ω} :=
    fun d ↦ ⟨(d.1, d.1), (isSplitLowType_iff n (d.1, d.1)).mpr (Or.inl d.2)⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Fin.ext (congrArg (fun x : {ω : ℕ × ℕ // IsSplitLowType n ω} ↦ x.1.1) h)
  have hsupp : ∀ ω : {ω : ℕ × ℕ // IsSplitLowType n ω}, ω ∉ Finset.univ.image emb → f ω.1 = 0 := by
    rintro ⟨⟨a, b⟩, hlow⟩ hnot
    have hne : a ≠ b := by
      rintro rfl
      have ha : a < n := by rcases (isSplitLowType_iff n (a, a)).mp hlow with h | h <;> exact h
      exact hnot (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩)
    simp [f, splitIdealsOfType_eq_empty_of_ne (K := K) hlow hne]
  change ∑' ω : {ω : ℕ × ℕ // IsSplitLowType n ω}, f ω.1 = _
  rw [tsum_eq_sum hsupp, Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h),
    Fin.sum_univ_eq_sum_range (fun d ↦ f (d, d)) n]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hcard_c : (Nat.card (splitIdealsOfType K n (d, d)) : ℂ) =
      (unitSubgroupIndex K (𝒪[K] × 𝒪[K]) n : ℂ) /
        (unitSubgroupIndex K (𝒪[K] × 𝒪[K]) (n - d) : ℂ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (split_unitSubgroupIndex_pos K (n - d)).ne')]
    exact_mod_cast natCard_splitIdealsOfType_low_mul (K := K) (Finset.mem_range.mp hd)
  have hc_eq : splitTypeContribution (d, d) = 2 * d := by
    rw [splitTypeContribution_def, two_mul]
  simp only [f, hcard_c, hc_eq, Nat.cast_mul, Nat.cast_ofNat, ← Complex.cpow_neg, neg_mul]

private lemma split_high_tsum_eq (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∑' ω : {ω : ℕ × ℕ // IsSplitHighType n ω},
        (Nat.card (splitIdealsOfType K n ω.1) : ℂ) *
          (Nat.card 𝓀[K] : ℂ) ^ (-(splitTypeContribution ω.1 : ℂ) * s) =
      (unitSubgroupIndex K (𝒪[K] × 𝒪[K]) n : ℂ) /
        (((Nat.card 𝓀[K] : ℂ) ^ ((2 * n : ℂ) * s)) * splitEulerFactor K s) := by
  have hq_pos : 0 < Nat.card 𝓀[K] := Nat.card_pos
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  let eHigh : ℕ × ℕ ≃ {ω : ℕ × ℕ // IsSplitHighType n ω} :=
    { toFun := fun ij ↦ ⟨(n + ij.1, n + ij.2),
        (isSplitHighType_iff n _).mpr ⟨Nat.le_add_right n ij.1, Nat.le_add_right n ij.2⟩⟩
      invFun := fun ω ↦ (ω.1.1 - n, ω.1.2 - n)
      left_inv := fun ⟨i, j⟩ ↦ Prod.ext (Nat.add_sub_cancel_left n i) (Nat.add_sub_cancel_left n j)
      right_inv := fun ⟨⟨a, b⟩, h⟩ ↦ Subtype.ext <| Prod.ext
        (Nat.add_sub_of_le ((isSplitHighType_iff n (a, b)).mp h).1)
        (Nat.add_sub_of_le ((isSplitHighType_iff n (a, b)).mp h).2) }
  rw [← eHigh.tsum_eq]
  let r : ℂ := (Nat.card 𝓀[K] : ℂ) ^ (-s)
  have hr_lt : ‖r‖ < 1 := by
    simpa only [Nat.cast_one, neg_mul, one_mul] using
      norm_cpow_neg_mul_lt_one (Finite.one_lt_card (α := 𝓀[K])) Nat.zero_lt_one hs
  have hterm : ∀ ij : ℕ × ℕ,
      (Nat.card (splitIdealsOfType K n (eHigh ij).1) : ℂ) *
          (Nat.card 𝓀[K] : ℂ) ^ (-(splitTypeContribution (eHigh ij).1 : ℂ) * s) =
        ((unitSubgroupIndex K (𝒪[K] × 𝒪[K]) n : ℂ) *
          ((Nat.card 𝓀[K] : ℂ) ^ ((2 * n : ℂ) * s))⁻¹) * (r ^ ij.1 * r ^ ij.2) := fun ij ↦ by
    have hhigh : IsSplitHighType n (n + ij.1, n + ij.2) :=
      (isSplitHighType_iff n _).mpr ⟨Nat.le_add_right n ij.1, Nat.le_add_right n ij.2⟩
    change (Nat.card (splitIdealsOfType K n (n + ij.1, n + ij.2)) : ℂ) *
        (Nat.card 𝓀[K] : ℂ) ^ (-(splitTypeContribution (n + ij.1, n + ij.2) : ℂ) * s) = _
    rw [natCard_splitIdealsOfType_of_isHighType (K := K) hhigh, mul_assoc]
    congr 1
    rw [← Complex.cpow_neg, ← cpow_neg_nat_mul_eq_pow hq_pos ij.1 s,
      ← cpow_neg_nat_mul_eq_pow hq_pos ij.2 s, ← Complex.cpow_add _ _ hq0,
      ← Complex.cpow_add _ _ hq0, splitTypeContribution_def]
    congr 1; push_cast; ring
  have hprod_sum : Summable (fun ij : ℕ × ℕ ↦ r ^ ij.1 * r ^ ij.2) :=
    Summable.of_norm <| by simpa only [norm_mul, norm_pow] using split_summable_geomProd (K := K) hs
  have hprod_eval : (∑' ij : ℕ × ℕ, r ^ ij.1 * r ^ ij.2) = (splitEulerFactor K s)⁻¹ := by
    rw [hprod_sum.tsum_prod]
    have hinner : ∀ i : ℕ, (∑' j : ℕ, r ^ i * r ^ j) = r ^ i * (1 - r)⁻¹ := fun i ↦ by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hr_lt]
    simp_rw [hinner]
    rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hr_lt, ← sq, inv_pow,
      ← splitEulerFactor_def]
  rw [tsum_congr hterm, tsum_mul_left, hprod_eval, div_eq_mul_inv, mul_inv, mul_assoc]

private def splitLowHighEquiv (n : ℕ) :
    {ω : ℕ × ℕ // IsSplitLowType n ω} ⊕ {ω : ℕ × ℕ // IsSplitHighType n ω} ≃ ℕ × ℕ where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun ω := if h : ω.1 < n ∨ ω.2 < n then Sum.inl ⟨ω, (isSplitLowType_iff n ω).mpr h⟩
    else Sum.inr ⟨ω, (not_isSplitLowType_iff n ω).mp (fun hl ↦ h ((isSplitLowType_iff n ω).mp hl))⟩
  left_inv x := by
    rcases x with ⟨ω, h⟩ | ⟨ω, h⟩
    · have h1 : ω.1 < n ∨ ω.2 < n := (isSplitLowType_iff n ω).mp h
      dsimp only [Sum.elim_inl]
      simp only [h1, ↓reduceDIte]
    · have h1 : ¬ (ω.1 < n ∨ ω.2 < n) := fun hl ↦
        (not_isSplitLowType_iff n ω).mpr h ((isSplitLowType_iff n ω).mpr hl)
      dsimp only [Sum.elim_inr]
      simp only [h1, ↓reduceDIte]
  right_inv ω := by
    dsimp only
    split_ifs <;> rfl

variable (K) in
/-- Closed-form principal expansion in the split case: for every `n : ℕ` and `s : ℂ` with
`0 < s.re`,
`ζ_n^P(s) = ∑_{d < n} ([𝒪_0ˣ : 𝒪_nˣ] / [𝒪_0ˣ : 𝒪_{n-d}ˣ]) * (q^(2 d s))⁻¹ + [𝒪_0ˣ : 𝒪_nˣ] /
(q^(2 n s) * (1 - q^(-s))^2)`. -/
theorem split_orderZetaPrincipal_eq (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    orderZetaPrincipal (mainOrder K (𝒪[K] × 𝒪[K]) n) s =
      (∑ d ∈ Finset.range n,
        ((unitSubgroupIndex K (𝒪[K] × 𝒪[K]) n : ℂ) /
          (unitSubgroupIndex K (𝒪[K] × 𝒪[K]) (n - d) : ℂ)) *
          ((Nat.card 𝓀[K] : ℂ) ^ ((2 * d : ℂ) * s))⁻¹) +
      (unitSubgroupIndex K (𝒪[K] × 𝒪[K]) n : ℂ) /
        (((Nat.card 𝓀[K] : ℂ) ^ ((2 * n : ℂ) * s)) * splitEulerFactor K s) := by
  let f : ℕ × ℕ → ℂ := fun ω ↦
    (Nat.card (splitIdealsOfType K n ω) : ℂ) *
      (Nat.card 𝓀[K] : ℂ) ^ (-(splitTypeContribution ω : ℂ) * s)
  have hf_sum : Summable f := Summable.of_norm <| by
    have hnorm : (fun ω : ℕ × ℕ ↦ ‖f ω‖) = fun ω : ℕ × ℕ ↦
        (Nat.card (splitIdealsOfType K n ω) : ℝ) *
          ‖(Nat.card 𝓀[K] : ℂ) ^ (-(splitTypeContribution ω : ℂ) * s)‖ := by
      ext ω; simp [f]
    rw [hnorm]
    exact split_summable_typeTerms (K := K) n hs
  have hsum_comp : Summable (f ∘ splitLowHighEquiv n) :=
    hf_sum.comp_injective (splitLowHighEquiv n).injective
  have hsum_low : Summable ((f ∘ splitLowHighEquiv n) ∘ Sum.inl) :=
    hsum_comp.comp_injective Sum.inl_injective
  have hsum_high : Summable ((f ∘ splitLowHighEquiv n) ∘ Sum.inr) :=
    hsum_comp.comp_injective Sum.inr_injective
  have hsplit : (∑' ω, f ω) =
      (∑' ω : {ω : ℕ × ℕ // IsSplitLowType n ω}, f ω.1) +
        (∑' ω : {ω : ℕ × ℕ // IsSplitHighType n ω}, f ω.1) := by
    rw [← (splitLowHighEquiv n).tsum_eq f]
    exact Summable.tsum_sum hsum_low hsum_high
  rw [split_orderZetaPrincipal_eq_tsum_types K n hs]
  exact hsplit.trans (congrArg₂ (· + ·) (split_low_tsum_eq (K := K) n s)
    (split_high_tsum_eq (K := K) n hs))

end SplitPrincipalExpansion

/-! ### Part 4: Summability of `Ideal.idealZeta` and unconditional recurrence -/

section UnconditionalRecurrence

private lemma summable_ideals_of_principal_and_nonprincipal {O : Type*} [CommRing O] {s : ℂ}
    (hP : Summable (fun I : finiteIndexPrincipalIdeals O ↦ ((Nat.card (O ⧸ I.1) : ℂ) ^ s)⁻¹))
    (hNP : Summable (fun I : finiteIndexNonprincipalIdeals O ↦ ((Nat.card (O ⧸ I.1) : ℂ) ^ s)⁻¹)) :
    Summable (fun I : Ideal.finiteIndexIdeals O ↦ ((Nat.card (O ⧸ I.1) : ℂ) ^ s)⁻¹) := by
  classical
  let ePart : finiteIndexPrincipalIdeals O ⊕ finiteIndexNonprincipalIdeals O ≃
      Ideal.finiteIndexIdeals O :=
    { toFun := Sum.elim (fun I ↦ ⟨I.1, I.2.1⟩) (fun I ↦ ⟨I.1, I.2.1⟩)
      invFun := fun I ↦
        if h : I.1.IsPrincipal then Sum.inl ⟨I.1, I.2, h⟩ else Sum.inr ⟨I.1, I.2, h⟩
      left_inv := fun x ↦ by rcases x with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h]
      right_inv := fun ⟨I, _⟩ ↦ by by_cases h : I.IsPrincipal <;> simp [h] }
  let g : Ideal.finiteIndexIdeals O → ℂ := fun I ↦ ((Nat.card (O ⧸ I.1) : ℂ) ^ s)⁻¹
  exact ePart.summable_iff.mp (Summable.sum (g ∘ ePart) hP hNP)

private def principalEquivOfNonprincipalEmpty {O : Type*} [CommRing O]
    (h : finiteIndexNonprincipalIdeals O = ∅) :
    finiteIndexPrincipalIdeals O ≃ Ideal.finiteIndexIdeals O where
  toFun I := ⟨I.1, I.2.1⟩
  invFun I := ⟨I.1, I.2, by
    by_contra hnp
    have hmem : I.1 ∈ finiteIndexNonprincipalIdeals O := ⟨I.2, hnp⟩
    rw [h] at hmem; exact hmem⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma summable_nonprincipal_of_traveling {K O₀ : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing O₀] [Algebra 𝒪[K] O₀]
    (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) {s : ℂ}
    (eqv : Ideal.finiteIndexIdeals (mainOrder K O₀ n) ≃
      finiteIndexNonprincipalIdeals (mainOrder K O₀ (n + 1)))
    (heqv : ∀ J, (eqv J : Ideal (mainOrder K O₀ (n + 1))) = travelingIdeal K O₀ n J.1)
    (ih : Summable (fun J : Ideal.finiteIndexIdeals (mainOrder K O₀ n) ↦
      ((Nat.card (mainOrder K O₀ n ⧸ J.1) : ℂ) ^ s)⁻¹)) :
    Summable (fun I : finiteIndexNonprincipalIdeals (mainOrder K O₀ (n + 1)) ↦
      ((Nat.card (mainOrder K O₀ (n + 1) ⧸ I.1) : ℂ) ^ s)⁻¹) := by
  rw [← eqv.summable_iff]
  change Summable (fun J : Ideal.finiteIndexIdeals (mainOrder K O₀ n) ↦
    ((Nat.card (mainOrder K O₀ (n + 1) ⧸ (eqv J).1) : ℂ) ^ s)⁻¹)
  have hscale :
      (fun J : Ideal.finiteIndexIdeals (mainOrder K O₀ n) ↦
        ((Nat.card (mainOrder K O₀ (n + 1) ⧸ (eqv J).1) : ℂ) ^ s)⁻¹) =
      (fun J : Ideal.finiteIndexIdeals (mainOrder K O₀ n) ↦
        (Nat.card 𝓀[K] : ℂ) ^ (-s) * ((Nat.card (mainOrder K O₀ n ⧸ J.1) : ℂ) ^ s)⁻¹) := by
    ext J
    rw [heqv J, natCard_quotient_travelingIdeal pb hdim n J.2]
    have hcast : ((Nat.card 𝓀[K] * Nat.card (mainOrder K O₀ n ⧸ J.1) : ℕ) : ℂ) =
        ((Nat.card 𝓀[K] : ℝ) : ℂ) * ((Nat.card (mainOrder K O₀ n ⧸ J.1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) s,
      mul_inv, Complex.cpow_neg]
    push_cast; rfl
  rw [hscale]
  exact ih.mul_left _

section NonsplitRecurrence

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- At `n = 0`, `mainOrder K 𝒪[L] 0` has no finite-index nonprincipal ideals. -/
theorem nonsplit_finiteIndexNonprincipalIdeals_zero (hdeg : Module.finrank K L = 2) :
    finiteIndexNonprincipalIdeals (mainOrder K 𝒪[L] 0) = ∅ := by
  ext I
  simp only [mem_finiteIndexNonprincipalIdeals_iff, Set.mem_empty_iff_false, iff_false, not_and,
    not_not]
  intro hfin
  obtain ⟨x, hx⟩ := exists_isNonsplitRepresentative I
  obtain ⟨i, ⟨hi_le, hi_eq⟩, _⟩ := nonsplit_existsUnique_ideal_eq_mul_mainOrder hdeg hfin hx
  exact (nonsplit_isPrincipal_iff_eq_of_representative hdeg hi_le hfin hx hi_eq).mpr
    (Nat.eq_zero_of_le_zero hi_le)

/-- At `n = 0`, the full order zeta function equals its principal part for every `s : ℂ`. -/
theorem nonsplit_orderZeta_zero_eq_principal (hdeg : Module.finrank K L = 2) (s : ℂ) :
    Ideal.idealZeta (mainOrder K 𝒪[L] 0) s = orderZetaPrincipal (mainOrder K 𝒪[L] 0) s := by
  let e := principalEquivOfNonprincipalEmpty (nonsplit_finiteIndexNonprincipalIdeals_zero hdeg)
  rw [Ideal.idealZeta_def, orderZetaPrincipal_def, ← e.tsum_eq]
  rfl

/-- For every quadratic extension `L / K`, `n : ℕ`, and `s : ℂ` with `0 < s.re`, the full order
zeta Dirichlet series `Ideal.idealZeta (mainOrder K 𝒪[L] n) s` is summable. -/
theorem nonsplit_summable_orderZeta (hdeg : Module.finrank K L = 2) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    Summable (fun I : Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] n) ↦
      ((Nat.card (mainOrder K 𝒪[L] n ⧸ I.1) : ℂ) ^ s)⁻¹) := by
  induction n with
  | zero =>
    exact (principalEquivOfNonprincipalEmpty
      (nonsplit_finiteIndexNonprincipalIdeals_zero hdeg)).summable_iff.mp
      (nonsplit_summable_orderZetaPrincipal hdeg 0 hs)
  | succ n ih =>
    obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
    exact summable_ideals_of_principal_and_nonprincipal
      (nonsplit_summable_orderZetaPrincipal hdeg (n + 1) hs)
      (summable_nonprincipal_of_traveling pb hdim n (nonsplitTravelingEquiv hdeg n)
        (nonsplitTravelingEquiv_apply hdeg n) ih)

/-- Unconditional order-zeta recurrence (`n + 1` form) in the nonsplit case: for every `n : ℕ`
and `s : ℂ` with `0 < s.re`,
`ζ_{n + 1}(s) = ζ_{n + 1}^P(s) + q ^ (-s) * ζ_n(s)`. -/
theorem nonsplit_orderZeta_succ (hdeg : Module.finrank K L = 2) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder K 𝒪[L] (n + 1)) s =
      orderZetaPrincipal (mainOrder K 𝒪[L] (n + 1)) s +
        (Nat.card 𝓀[K] : ℂ) ^ (-s) * Ideal.idealZeta (mainOrder K 𝒪[L] n) s :=
  nonsplit_orderZeta_succ_of_summable hdeg n (nonsplit_summable_orderZeta hdeg (n + 1) hs)

/-- Unconditional order-zeta recurrence (`1 ≤ n` form) in the nonsplit case: for every `n ≥ 1`
and `s : ℂ` with `0 < s.re`,
`ζ_n(s) = ζ_n^P(s) + q ^ (-s) * ζ_{n - 1}(s)`. -/
theorem nonsplit_orderZeta_recurrence (hdeg : Module.finrank K L = 2) {n : ℕ} (hn : 1 ≤ n)
    {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder K 𝒪[L] n) s =
      orderZetaPrincipal (mainOrder K 𝒪[L] n) s +
        (Nat.card 𝓀[K] : ℂ) ^ (-s) * Ideal.idealZeta (mainOrder K 𝒪[L] (n - 1)) s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  exact nonsplit_orderZeta_succ hdeg m hs

end NonsplitRecurrence

section SplitRecurrence

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- At `n = 0`, `mainOrder K (𝒪[K] × 𝒪[K]) 0` has no finite-index nonprincipal ideals. -/
theorem split_finiteIndexNonprincipalIdeals_zero :
    finiteIndexNonprincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) 0) = ∅ := by
  ext I
  simp only [mem_finiteIndexNonprincipalIdeals_iff, Set.mem_empty_iff_false, iff_false, not_and,
    not_not]
  intro hfin
  obtain ⟨x, hx⟩ := exists_isSplitRepresentative I
  obtain ⟨i, ⟨hi_le, hi_eq⟩, _⟩ := split_existsUnique_ideal_eq_mul_mainOrder hfin hx
  exact (split_isPrincipal_iff_eq_of_representative hi_le hfin hx hi_eq).mpr
    (Nat.eq_zero_of_le_zero hi_le)

/-- At `n = 0`, the split order zeta function equals its principal part for every `s : ℂ`. -/
theorem split_orderZeta_zero_eq_principal (s : ℂ) :
    Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) 0) s =
      orderZetaPrincipal (mainOrder K (𝒪[K] × 𝒪[K]) 0) s := by
  rw [Ideal.idealZeta_def, orderZetaPrincipal_def,
    ← (principalEquivOfNonprincipalEmpty (split_finiteIndexNonprincipalIdeals_zero K)).tsum_eq]
  rfl

/-- For every `n : ℕ` and `s : ℂ` with `0 < s.re`, the full split order zeta Dirichlet series
`Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) n) s` is summable. -/
theorem split_summable_orderZeta (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun I : Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n) ↦
      ((Nat.card (mainOrder K (𝒪[K] × 𝒪[K]) n ⧸ I.1) : ℂ) ^ s)⁻¹) := by
  induction n with
  | zero =>
    exact (principalEquivOfNonprincipalEmpty
      (split_finiteIndexNonprincipalIdeals_zero K)).summable_iff.mp
      (split_summable_orderZetaPrincipal K 0 hs)
  | succ n ih =>
    exact summable_ideals_of_principal_and_nonprincipal
      (split_summable_orderZetaPrincipal K (n + 1) hs)
      (summable_nonprincipal_of_traveling (splitPowerBasis K) (splitPowerBasis_dim K) n
        (splitTravelingEquiv K n) (splitTravelingEquiv_apply n) ih)

/-- Unconditional order-zeta recurrence (`n + 1` form) in the split case: for every `n : ℕ` and
`s : ℂ` with `0 < s.re`,
`ζ_{n + 1}(s) = ζ_{n + 1}^P(s) + q ^ (-s) * ζ_n(s)`. -/
theorem split_orderZeta_succ (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) (n + 1)) s =
      orderZetaPrincipal (mainOrder K (𝒪[K] × 𝒪[K]) (n + 1)) s +
        (Nat.card 𝓀[K] : ℂ) ^ (-s) * Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) n) s :=
  split_orderZeta_succ_of_summable n (split_summable_orderZeta K (n + 1) hs)

/-- Unconditional order-zeta recurrence (`1 ≤ n` form) in the split case: for every `n ≥ 1` and
`s : ℂ` with `0 < s.re`,
`ζ_n(s) = ζ_n^P(s) + q ^ (-s) * ζ_{n - 1}(s)`. -/
theorem split_orderZeta_recurrence {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) n) s =
      orderZetaPrincipal (mainOrder K (𝒪[K] × 𝒪[K]) n) s +
        (Nat.card 𝓀[K] : ℂ) ^ (-s) * Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) (n - 1)) s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  exact split_orderZeta_succ K m hs

end SplitRecurrence

end UnconditionalRecurrence

end Papers.arxiv_2402_08007
