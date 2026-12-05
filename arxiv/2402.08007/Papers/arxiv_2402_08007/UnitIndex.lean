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

public import Papers.arxiv_2402_08007.IdealRankQuotient
public import PaperLib.RingTheory.EtaleOrder.FiniteTateKernel
public import Papers.arxiv_2402_08007.ModulesUnits
public import TauCeti.NumberTheory.LocalField.InertiaDegree

import TauCeti.NumberTheory.LocalField.Monogenic

/-!
# Unit Subgroup Indices for Quadratic Orders over Local Fields

This module computes the unit subgroup indices $[\mathcal{O}_0^\times : \mathcal{O}_n^\times]$ for
the canonical sequence of orders $\mathcal{O}_n = \mathcal{O}_K + \mathfrak{m}_K^n \mathcal{O}_0$
inside a quadratic $\mathcal{O}_K$-algebra $\mathcal{O}_0$ over a nonarchimedean local field $K$:

1. **Unit subgroups and relative indices**: `mainOrderUnitSubgroup` embedding
   $\mathcal{O}_n^\times$ into $\mathcal{O}_0^\times$, its membership characterization
   `mem_mainOrderUnitSubgroup_iff_coe_mem`, antitonicity `mainOrderUnitSubgroup_antitone`, the
   index `unitSubgroupIndex`, and the index tower identity
   `relIndex_mainOrderUnitSubgroup_mul_unitSubgroupIndex`.
2. **Conductor unit-group quotient formula**: surjectivity of unit reduction modulo the conductor
   `units_map_quotientMk_cond_surjective`, the canonical multiplicative equivalence
   `unitQuotientCondMulEquiv`, the product and ratio formulas
   `unitSubgroupIndex_mul_natCard_condQuotient_units` and
   `unitSubgroupIndex_eq_div_natCard_units`, positivity `unitSubgroupIndex_pos`, finiteness of
   index `mainOrderUnitSubgroup_finiteIndex`, and `relIndex_mainOrderUnitSubgroup_eq_div`.
3. **Conductor quotient unit cardinalities**: `natCard_condQuotient_units_eq`, reusing
   `IsNonarchimedeanLocalField.natCard_quotient_maximalIdeal_pow_units`.
4. **Explicit ramified, unramified, and split unit indices**: the general nonsplit formula
   `unitSubgroupIndex_nonsplit`, the ramified formula `unitSubgroupIndex_ramified`
   ($[\mathcal{O}_L^\times : \mathcal{O}_n^\times] = q^n$ for all $n \ge 0$), the unramified
   formula `unitSubgroupIndex_unramified` ($[\mathcal{O}_L^\times : \mathcal{O}_n^\times] =
   (q + 1) q^{n - 1}$ for $n \ge 1$), and the split formula `unitSubgroupIndex_split`
   ($[(\mathcal{O}_K \times \mathcal{O}_K)^\times : \mathcal{O}_n^\times] = (q - 1) q^{n - 1}$ for
   $n \ge 1$).

## Main declarations

- `Papers.«arxiv-2402.08007».mainOrderUnitSubgroup`,
  `Papers.«arxiv-2402.08007».mem_mainOrderUnitSubgroup_iff_coe_mem`,
  `Papers.«arxiv-2402.08007».mainOrderUnitSubgroup_antitone`,
  `Papers.«arxiv-2402.08007».unitSubgroupIndex`,
  `Papers.«arxiv-2402.08007».relIndex_mainOrderUnitSubgroup_mul_unitSubgroupIndex`:
  unit subgroups $\mathcal{O}_n^\times \le \mathcal{O}_0^\times$ and unit subgroup indices.
- `Papers.«arxiv-2402.08007».units_map_quotientMk_cond_surjective`,
  `Papers.«arxiv-2402.08007».unitQuotientCondMulEquiv`,
  `Papers.«arxiv-2402.08007».unitSubgroupIndex_mul_natCard_condQuotient_units`,
  `Papers.«arxiv-2402.08007».unitSubgroupIndex_eq_div_natCard_units`,
  `Papers.«arxiv-2402.08007».natCard_condQuotient_units_pos`,
  `Papers.«arxiv-2402.08007».unitSubgroupIndex_pos`,
  `Papers.«arxiv-2402.08007».mainOrderUnitSubgroup_finiteIndex`,
  `Papers.«arxiv-2402.08007».relIndex_mainOrderUnitSubgroup_eq_div`:
  conductor unit-group quotient equivalence and cardinality formulas.
- `Papers.«arxiv-2402.08007».natCard_condQuotient_units_eq`: unit group cardinality of the
  conductor quotient $\mathcal{O}_n / \mathfrak{m}_K^n \mathcal{O}_0$.
- `Papers.«arxiv-2402.08007».unitSubgroupIndex_nonsplit`,
  `Papers.«arxiv-2402.08007».unitSubgroupIndex_ramified`,
  `Papers.«arxiv-2402.08007».unitSubgroupIndex_unramified`,
  `Papers.«arxiv-2402.08007».unitSubgroupIndex_split`:
  explicit evaluation of $[\mathcal{O}_0^\times : \mathcal{O}_n^\times]$ in the ramified,
  unramified, and split quadratic cases.

## Source correspondence

- `solutionoftherecurrence` (first proposition, conductor unit-quotient index formula):
  `mainOrderUnitSubgroup`, `unitSubgroupIndex`, `units_map_quotientMk_cond_surjective`,
  `unitQuotientCondMulEquiv`, `unitSubgroupIndex_mul_natCard_condQuotient_units`,
  `unitSubgroupIndex_eq_div_natCard_units`, `mainOrderUnitSubgroup_finiteIndex`,
  `relIndex_mainOrderUnitSubgroup_mul_unitSubgroupIndex`,
  `relIndex_mainOrderUnitSubgroup_eq_div`.
- `valuesindices`: `natCard_condQuotient_units_eq`, `unitSubgroupIndex_nonsplit`,
  `unitSubgroupIndex_ramified`, `unitSubgroupIndex_unramified`, `unitSubgroupIndex_split`.
-/

@[expose] public section

open ValuativeRel IsLocalRing

namespace Papers.arxiv_2402_08007

/-! ### Part 1: Unit subgroups `mainOrderUnitSubgroup` and unit subgroup index -/

section UnitSubgroupDef

variable {K O₀ : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing O₀] [Algebra 𝒪[K] O₀]

variable (K O₀) in
/-- The subgroup of `O₀ˣ` consisting of the image of `(mainOrder K O₀ n)ˣ` under the subalgebra
inclusion `mainOrder K O₀ n → O₀`. -/
noncomputable def mainOrderUnitSubgroup (n : ℕ) : Subgroup O₀ˣ :=
  (Units.map (mainOrder K O₀ n).val.toMonoidHom).range

variable (K O₀) in
lemma mainOrderUnitSubgroup_def (n : ℕ) :
    mainOrderUnitSubgroup K O₀ n = (Units.map (mainOrder K O₀ n).val.toMonoidHom).range := rfl

@[simp, grind =]
lemma mem_mainOrderUnitSubgroup_iff {n : ℕ} {u : O₀ˣ} :
    u ∈ mainOrderUnitSubgroup K O₀ n ↔
      ∃ v : (mainOrder K O₀ n)ˣ, Units.map (mainOrder K O₀ n).val.toMonoidHom v = u := Iff.rfl

variable (K O₀) in
/-- At `n = 0`, the unit subgroup `mainOrderUnitSubgroup K O₀ 0` is the whole unit group `O₀ˣ`. -/
@[simp]
theorem mainOrderUnitSubgroup_zero : mainOrderUnitSubgroup K O₀ 0 = ⊤ := by
  rw [eq_top_iff]
  intro u _
  rw [mem_mainOrderUnitSubgroup_iff]
  have hu : (u : O₀) ∈ mainOrder K O₀ 0 := by
    rw [mainOrder_zero]
    exact Algebra.mem_top
  have hinv : (↑u⁻¹ : O₀) ∈ mainOrder K O₀ 0 := by
    rw [mainOrder_zero]
    exact Algebra.mem_top
  exact ⟨⟨⟨(u : O₀), hu⟩, ⟨(↑u⁻¹ : O₀), hinv⟩, Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩,
    Units.ext rfl⟩

variable (K O₀) in
/-- The sequence `n ↦ mainOrderUnitSubgroup K O₀ n` is antitone: for `m ≤ n`,
`mainOrderUnitSubgroup K O₀ n ≤ mainOrderUnitSubgroup K O₀ m`. -/
theorem mainOrderUnitSubgroup_antitone : Antitone (mainOrderUnitSubgroup K O₀) := by
  intro m n hmn u hu
  rw [mem_mainOrderUnitSubgroup_iff] at hu ⊢
  rcases hu with ⟨v, rfl⟩
  refine ⟨Units.map (Subalgebra.inclusion (mainOrder_antitone K O₀ hmn)).toMonoidHom v, ?_⟩
  ext
  rfl

variable (K O₀) in
/-- The index `[O₀ˣ : O_nˣ]` of `(mainOrder K O₀ n)ˣ` inside `O₀ˣ`. -/
noncomputable def unitSubgroupIndex (n : ℕ) : ℕ :=
  (mainOrderUnitSubgroup K O₀ n).index

variable (K O₀) in
lemma unitSubgroupIndex_def (n : ℕ) :
    unitSubgroupIndex K O₀ n = (mainOrderUnitSubgroup K O₀ n).index := rfl

variable (K O₀) in
/-- At `n = 0`, the unit subgroup index `[O₀ˣ : O₀ˣ]` equals `1`. -/
@[simp]
theorem unitSubgroupIndex_zero : unitSubgroupIndex K O₀ 0 = 1 := by
  rw [unitSubgroupIndex_def, mainOrderUnitSubgroup_zero, Subgroup.index_top]

variable (K O₀) in
/-- Lagrange's index tower formula for the unit subgroups of the main order sequence: for `m ≤ n`,
`[O_mˣ : O_nˣ] * [O₀ˣ : O_mˣ] = [O₀ˣ : O_nˣ]`. -/
theorem relIndex_mainOrderUnitSubgroup_mul_unitSubgroupIndex {m n : ℕ} (hmn : m ≤ n) :
    (mainOrderUnitSubgroup K O₀ n).relIndex (mainOrderUnitSubgroup K O₀ m) *
      unitSubgroupIndex K O₀ m = unitSubgroupIndex K O₀ n := by
  rw [unitSubgroupIndex_def, unitSubgroupIndex_def]
  exact Subgroup.relIndex_mul_index (mainOrderUnitSubgroup_antitone K O₀ hmn)

end UnitSubgroupDef

/-! ### Part 2: Conductor unit-group quotient formula -/

section ConductorUnitQuotient

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField
K]
variable {O₀ : Type*} [CommRing O₀] [Algebra 𝒪[K] O₀]

/-- When `O₀` admits a rank-2 power basis over `𝒪[K]`, a unit `u ∈ O₀ˣ` lies in
`mainOrderUnitSubgroup K O₀ n` if and only if its underlying element `(u : O₀)` belongs to
`mainOrder K O₀ n`. -/
theorem mem_mainOrderUnitSubgroup_iff_coe_mem (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) (u : O₀ˣ) :
    u ∈ mainOrderUnitSubgroup K O₀ n ↔ (u : O₀) ∈ mainOrder K O₀ n := by
  rw [mem_mainOrderUnitSubgroup_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact (v : mainOrder K O₀ n).2
  · intro hu
    obtain ⟨v, hv⟩ := (isUnit_mainOrder_iff_isUnit_ambient pb hdim n ⟨(u : O₀), hu⟩).mpr u.isUnit
    refine ⟨v, Units.ext ?_⟩
    exact congrArg Subtype.val hv

/-- For a rank-2 `𝒪[K]`-power basis of `O₀`, the quotient `O₀ ⧸ (𝓂[K]^n).map (algebraMap 𝒪[K] O₀)`
is finite for every `n : ℕ`. -/
private lemma finite_ambientQuotient_cond (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) :
    Finite (O₀ ⧸ (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)) := by
  let B : Module.Basis (Fin 2) 𝒪[K] O₀ := pb.basis.reindex (finCongr hdim)
  let I : Ideal O₀ := (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)
  let Q := 𝒪[K] ⧸ 𝓂[K] ^ n
  let f : Q × Q → O₀ ⧸ I := fun xy ↦
    Quotient.liftOn₂' xy.1 xy.2
      (fun a b ↦ Ideal.Quotient.mk I (a • B 0 + b • B 1))
      (fun a₁ b₁ a₂ b₂ ha hb ↦ by
        rw [Ideal.Quotient.eq]
        have ha' : a₁ - a₂ ∈ 𝓂[K] ^ n := (Submodule.quotientRel_def _).mp ha
        have hb' : b₁ - b₂ ∈ 𝓂[K] ^ n := (Submodule.quotientRel_def _).mp hb
        have hrew : (a₁ • B 0 + b₁ • B 1) - (a₂ • B 0 + b₂ • B 1) =
            algebraMap 𝒪[K] O₀ (a₁ - a₂) * B 0 + algebraMap 𝒪[K] O₀ (b₁ - b₂) * B 1 := by
          simp only [Algebra.smul_def, map_sub]
          ring
        rw [hrew]
        exact I.add_mem
          (I.mul_mem_right (B 0) (Ideal.mem_map_of_mem _ ha'))
          (I.mul_mem_right (B 1) (Ideal.mem_map_of_mem _ hb')))
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨(Ideal.Quotient.mk (𝓂[K] ^ n) (B.repr z 0),
      Ideal.Quotient.mk (𝓂[K] ^ n) (B.repr z 1)), ?_⟩
    change Ideal.Quotient.mk I (B.repr z 0 • B 0 + B.repr z 1 • B 1) = Ideal.Quotient.mk I z
    have hsum := B.sum_repr z
    rw [Fin.sum_univ_two] at hsum
    rw [hsum]
  exact Finite.of_surjective f hsurj

/-- Reduction modulo `(𝓂[K]^n) O₀` induces a surjective homomorphism on unit groups
`O₀ˣ → (O₀ ⧸ (𝓂[K]^n) O₀)ˣ` for every `n : ℕ` and every `𝒪[K]`-algebra `O₀` with a rank-2 power
basis. -/
theorem units_map_quotientMk_cond_surjective (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) :
    Function.Surjective
      (Units.map (Ideal.Quotient.mk ((𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)) :
        O₀ →* O₀ ⧸ (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀))) := by
  let I : Ideal O₀ := (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)
  intro w
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hItop : I = ⊤ := by
      change (𝓂[K] ^ 0).map (algebraMap 𝒪[K] O₀) = ⊤
      rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
    have hsub : Subsingleton (O₀ ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr hItop
    exact ⟨1, Subsingleton.elim _ _⟩
  · obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (w : O₀ ⧸ I)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑w⁻¹ : O₀ ⧸ I)
    have hdiff : a * b - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ha, hb, Units.mul_inv,
        sub_self]
    have hab_mem : a * b ∈ mainOrder K O₀ n := by
      rw [mem_mainOrder_iff]
      refine ⟨1, a * b - 1, hdiff, ?_⟩
      rw [map_one]
      ring
    obtain ⟨⟨c, y⟩, hab_eq, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp n (a * b)).mp
      hab_mem
    have hz_cond : (⟨a * b, hab_mem⟩ - 1 : mainOrder K O₀ n) ∈ condIdeal K O₀ n := by
      rw [mem_condIdeal_iff]
      exact hdiff
    rw [← ker_psiHom pb hdim n, RingHom.mem_ker, map_sub, map_one, sub_eq_zero,
      psiHom_apply pb hdim n ⟨a * b, hab_mem⟩ c (y * p ^ n) hab_eq] at hz_cond
    have hc_sub : c - 1 ∈ 𝓂[K] := by
      have hpow : c - 1 ∈ 𝓂[K] ^ n := by
        rwa [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
      exact Ideal.pow_le_self (by omega : n ≠ 0) hpow
    have hc_unit : IsUnit c := by
      by_contra hc_not
      have hc_max : c ∈ 𝓂[K] := by
        rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      have h1_max : (1 : 𝒪[K]) ∈ 𝓂[K] := by
        have hsub := 𝓂[K].sub_mem hc_max hc_sub
        rwa [sub_sub_cancel] at hsub
      exact (Ideal.IsMaximal.ne_top inferInstance) ((Ideal.eq_top_iff_one 𝓂[K]).mpr h1_max)
    have hab_unit : IsUnit (a * b) := by
      rw [hab_eq]
      exact (isUnit_ambient_iff_fst_isUnit pb hdim hp hn c y).mpr hc_unit
    have ha_unit : IsUnit a := isUnit_of_mul_isUnit_left hab_unit
    refine ⟨ha_unit.unit, Units.ext ?_⟩
    change Ideal.Quotient.mk I (ha_unit.unit : O₀) = (w : O₀ ⧸ I)
    rw [IsUnit.unit_spec, ha]

/-- Canonical multiplicative equivalence identifying `O₀ˣ ⧸ O_nˣ` with the quotient of
`(O₀ ⧸ 𝓂[K]^n O₀)ˣ` by the image of `(O_n ⧸ (𝓂[K]^n O₀ ∩ O_n))ˣ`, obtained from
`Subalgebra.unitQuotientMulEquiv`. -/
noncomputable def unitQuotientCondMulEquiv (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) :
    O₀ˣ ⧸ mainOrderUnitSubgroup K O₀ n ≃*
      (O₀ ⧸ (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀))ˣ ⧸
        (Units.map (((mainOrder K O₀ n).quotientComapToQuotientRingHom
          ((𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀))) :
          (mainOrder K O₀ n ⧸
            ((𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)).comap
              (algebraMap (mainOrder K O₀ n) O₀)) →*
            (O₀ ⧸ (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)))).range :=
  (mainOrder K O₀ n).unitQuotientMulEquiv
    (I := (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀))
    (conductorIdeal_mainOrder pb hdim n).symm.le
    (units_map_quotientMk_cond_surjective pb hdim n)

lemma unitQuotientCondMulEquiv_def (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) :
    unitQuotientCondMulEquiv pb hdim n =
      (mainOrder K O₀ n).unitQuotientMulEquiv
        (I := (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀))
        (conductorIdeal_mainOrder pb hdim n).symm.le
        (units_map_quotientMk_cond_surjective pb hdim n) := rfl

@[simp, grind =]
lemma unitQuotientCondMulEquiv_mk (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ)
    (u : O₀ˣ) :
    unitQuotientCondMulEquiv pb hdim n (QuotientGroup.mk u) =
      QuotientGroup.mk
        (Units.map (Ideal.Quotient.mk ((𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)) :
          O₀ →* O₀ ⧸ (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)) u) := rfl

@[simp, grind =]
lemma unitQuotientCondMulEquiv_symm_mk (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ)
    (u : O₀ˣ) :
    (unitQuotientCondMulEquiv pb hdim n).symm
        (QuotientGroup.mk
          (Units.map (Ideal.Quotient.mk ((𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)) :
            O₀ →* O₀ ⧸ (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)) u)) =
      QuotientGroup.mk u := by
  apply (unitQuotientCondMulEquiv pb hdim n).injective
  rw [MulEquiv.apply_symm_apply, unitQuotientCondMulEquiv_mk]

/-- The cardinality of the conductor quotient unit group `(mainOrder K O₀ n ⧸ condIdeal K O₀ n)ˣ`
is positive for every `n : ℕ`. -/
theorem natCard_condQuotient_units_pos (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) :
    0 < Nat.card (mainOrder K O₀ n ⧸ condIdeal K O₀ n)ˣ := by
  have hfin : Finite (𝒪[K] ⧸ 𝓂[K] ^ n)ˣ :=
    Finite.of_injective (Units.val : (𝒪[K] ⧸ 𝓂[K] ^ n)ˣ → 𝒪[K] ⧸ 𝓂[K] ^ n) Units.val_injective
  rw [Nat.card_congr (Units.mapEquiv (mainOrderQuotientCondEquiv pb hdim n).toMulEquiv).toEquiv]
  exact Nat.card_pos

/-- Multiplication form of the conductor unit-group index formula:
`[O₀ˣ : O_nˣ] * |(O_n ⧸ 𝓂[K]^n O₀)ˣ| = |(O₀ ⧸ 𝓂[K]^n O₀)ˣ|`. -/
theorem unitSubgroupIndex_mul_natCard_condQuotient_units (pb : PowerBasis 𝒪[K] O₀)
    (hdim : pb.dim = 2) (n : ℕ) :
    unitSubgroupIndex K O₀ n * Nat.card (mainOrder K O₀ n ⧸ condIdeal K O₀ n)ˣ =
      Nat.card (O₀ ⧸ (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀))ˣ := by
  let S := mainOrder K O₀ n
  let I : Ideal O₀ := (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)
  let f := Units.map (S.quotientComapToQuotientRingHom I :
    (S ⧸ I.comap (algebraMap S O₀)) →* (O₀ ⧸ I))
  have hf_inj : Function.Injective f := S.unitsMap_quotientComapToQuotientRingHom_injective I
  have hcomap : I.comap (algebraMap S O₀) = condIdeal K O₀ n := by
    rw [condIdeal_def]
    rfl
  have hcard_range : Nat.card f.range = Nat.card (S ⧸ condIdeal K O₀ n)ˣ := by
    have e₁ : (S ⧸ I.comap (algebraMap S O₀))ˣ ≃ f.range := Equiv.ofInjective f hf_inj
    have e₂ : (S ⧸ I.comap (algebraMap S O₀))ˣ ≃* (S ⧸ condIdeal K O₀ n)ˣ :=
      Units.mapEquiv (Ideal.quotEquivOfEq hcomap).toMulEquiv
    exact (Nat.card_congr e₁).symm.trans (Nat.card_congr e₂.toEquiv)
  have hindex : unitSubgroupIndex K O₀ n = f.range.index := by
    rw [unitSubgroupIndex_def, Subgroup.index_eq_card, Subgroup.index_eq_card]
    exact Nat.card_congr (unitQuotientCondMulEquiv pb hdim n).toEquiv
  rw [hindex, ← hcard_range]
  exact f.range.index_mul_card

/-- Conductor quotient formula for the unit subgroup index:
`[O₀ˣ : O_nˣ] = |(O₀ ⧸ 𝓂[K]^n O₀)ˣ| / |(O_n ⧸ 𝓂[K]^n O₀)ˣ|`. -/
theorem unitSubgroupIndex_eq_div_natCard_units (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) :
    unitSubgroupIndex K O₀ n =
      Nat.card (O₀ ⧸ (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀))ˣ /
        Nat.card (mainOrder K O₀ n ⧸ condIdeal K O₀ n)ˣ := by
  rw [← unitSubgroupIndex_mul_natCard_condQuotient_units pb hdim n,
    Nat.mul_div_cancel _ (natCard_condQuotient_units_pos pb hdim n)]

/-- The unit subgroup index `[O₀ˣ : O_nˣ]` is positive for every `n : ℕ`. -/
theorem unitSubgroupIndex_pos (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) :
    0 < unitSubgroupIndex K O₀ n := by
  let I : Ideal O₀ := (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)
  have hfinQ : Finite (O₀ ⧸ I) := finite_ambientQuotient_cond pb hdim n
  have hfinU : Finite (O₀ ⧸ I)ˣ :=
    Finite.of_injective (Units.val : (O₀ ⧸ I)ˣ → O₀ ⧸ I) Units.val_injective
  have hpos_rhs : 0 < Nat.card (O₀ ⧸ I)ˣ := Nat.card_pos
  rw [← unitSubgroupIndex_mul_natCard_condQuotient_units pb hdim n] at hpos_rhs
  exact Nat.pos_of_mul_pos_right hpos_rhs

/-- For every `n : ℕ`, `mainOrderUnitSubgroup K O₀ n` has finite index in `O₀ˣ`. -/
theorem mainOrderUnitSubgroup_finiteIndex (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) :
    (mainOrderUnitSubgroup K O₀ n).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff]
  have hpos := unitSubgroupIndex_pos pb hdim n
  rw [unitSubgroupIndex_def] at hpos
  exact hpos.ne'

/-- Ratio form of Lagrange's index tower formula for `m ≤ n`:
`[O_mˣ : O_nˣ] = [O₀ˣ : O_nˣ] / [O₀ˣ : O_mˣ]`. -/
theorem relIndex_mainOrderUnitSubgroup_eq_div (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    {m n : ℕ} (hmn : m ≤ n) :
    (mainOrderUnitSubgroup K O₀ n).relIndex (mainOrderUnitSubgroup K O₀ m) =
      unitSubgroupIndex K O₀ n / unitSubgroupIndex K O₀ m := by
  rw [← relIndex_mainOrderUnitSubgroup_mul_unitSubgroupIndex K O₀ hmn,
    Nat.mul_div_cancel _ (unitSubgroupIndex_pos pb hdim m)]

end ConductorUnitQuotient

/-! ### Part 3: Discrete valuation ring quotient unit cardinalities -/

section DVRQuotientUnits

/-- For `n ≥ 1` and any `𝒪[K]`-algebra `O₀` with a rank-2 power basis, the unit group of the
conductor quotient `mainOrder K O₀ n ⧸ condIdeal K O₀ n` has cardinality `(q - 1) * q ^ (n - 1)`,
where `q = Nat.card 𝓀[K]`. -/
theorem natCard_condQuotient_units_eq {K O₀ : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing O₀] [Algebra 𝒪[K] O₀]
    (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (mainOrder K O₀ n ⧸ condIdeal K O₀ n)ˣ =
      (Nat.card 𝓀[K] - 1) * (Nat.card 𝓀[K]) ^ (n - 1) := by
  rw [Nat.card_congr (Units.mapEquiv (mainOrderQuotientCondEquiv pb hdim n).toMulEquiv).toEquiv,
    IsNonarchimedeanLocalField.natCard_quotient_maximalIdeal_pow_units hn]

end DVRQuotientUnits

/-! ### Part 4: Explicit unit subgroup indices in the ramified, unramified, and split cases -/

section NonsplitIndices

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

private lemma nonsplit_mul_condQuotient_units (hdeg : Module.finrank K L = 2) {n : ℕ}
    (hn : 1 ≤ n) :
    unitSubgroupIndex K 𝒪[L] n * ((Nat.card 𝓀[K] - 1) * (Nat.card 𝓀[K]) ^ (n - 1)) =
      (Nat.card 𝓀[L] - 1) * (Nat.card 𝓀[L]) ^ (TauCeti.ramificationIndex K L * n - 1) := by
  obtain ⟨pb, _, hdim⟩ :=
    TauCeti.exists_integerRing_powerBasis_intermediateField_adjoin_eq_top_and_dim_eq_finrank K L
  have hdim2 : pb.dim = 2 := hdim.trans hdeg
  have hmap : (𝓂[K] ^ n).map (algebraMap 𝒪[K] 𝒪[L]) =
      𝓂[L] ^ (TauCeti.ramificationIndex K L * n) := by
    rw [Ideal.map_pow, TauCeti.map_maximalIdeal_eq_maximalIdeal_pow K L, ← pow_mul]
  have hen : 1 ≤ TauCeti.ramificationIndex K L * n := by
    have he : 1 ≤ TauCeti.ramificationIndex K L := TauCeti.ramificationIndex_pos
    exact Nat.mul_le_mul he hn
  rw [← natCard_condQuotient_units_eq pb hdim2 hn,
    unitSubgroupIndex_mul_natCard_condQuotient_units pb hdim2 n,
    Nat.card_congr (Units.mapEquiv (Ideal.quotEquivOfEq hmap).toMulEquiv).toEquiv,
    IsNonarchimedeanLocalField.natCard_quotient_maximalIdeal_pow_units hen]

/-- General nonsplit formula for the unit subgroup index `[𝒪[L]ˣ : O_nˣ]` of a quadratic extension
`L / K` of nonarchimedean local fields for `n ≥ 1`, in terms of `Nat.card 𝓀[L]` and the
ramification index `e(L/K)`. -/
theorem unitSubgroupIndex_nonsplit (hdeg : Module.finrank K L = 2) {n : ℕ} (hn : 1 ≤ n) :
    unitSubgroupIndex K 𝒪[L] n =
      ((Nat.card 𝓀[L] - 1) * (Nat.card 𝓀[L]) ^ (TauCeti.ramificationIndex K L * n - 1)) /
        ((Nat.card 𝓀[K] - 1) * (Nat.card 𝓀[K]) ^ (n - 1)) := by
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hpos : 0 < (Nat.card 𝓀[K] - 1) * (Nat.card 𝓀[K]) ^ (n - 1) :=
    Nat.mul_pos (by omega) (pow_pos (by omega) _)
  rw [← nonsplit_mul_condQuotient_units hdeg hn, Nat.mul_div_cancel _ hpos]

/-- In the ramified quadratic case (`[L : K] = 2` and `e(L/K) = 2`), the unit subgroup index
`[𝒪[L]ˣ : O_nˣ]` equals `q^n` for every `n : ℕ` (including `n = 0`), where `q = Nat.card 𝓀[K]`. -/
theorem unitSubgroupIndex_ramified (hdeg : Module.finrank K L = 2)
    (hram : TauCeti.ramificationIndex K L = 2) (n : ℕ) :
    unitSubgroupIndex K 𝒪[L] n = (Nat.card 𝓀[K]) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [unitSubgroupIndex_zero, pow_zero]
  · have hef := TauCeti.ramificationIndex_mul_inertiaDegree K L
    rw [hram, hdeg] at hef
    have hf : TauCeti.inertiaDegree K L = 1 := by omega
    have hcardL : Nat.card 𝓀[L] = Nat.card 𝓀[K] := by
      rw [TauCeti.natCard_residueField K L, hf, pow_one]
    have hmul := nonsplit_mul_condQuotient_units hdeg hn
    rw [hram, hcardL, show 2 * n - 1 = n + (n - 1) by omega, pow_add] at hmul
    have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
    have hpos : 0 < (Nat.card 𝓀[K] - 1) * (Nat.card 𝓀[K]) ^ (n - 1) :=
      Nat.mul_pos (by omega) (pow_pos (by omega) _)
    refine Nat.eq_of_mul_eq_mul_right hpos (hmul.trans ?_)
    ring

/-- In the unramified quadratic case (`[L : K] = 2` and `e(L/K) = 1`), the unit subgroup index
`[𝒪[L]ˣ : O_nˣ]` equals `(q + 1) * q ^ (n - 1)` for every `n ≥ 1`, where `q = Nat.card 𝓀[K]`. -/
theorem unitSubgroupIndex_unramified (hdeg : Module.finrank K L = 2)
    (hunram : TauCeti.ramificationIndex K L = 1) {n : ℕ} (hn : 1 ≤ n) :
    unitSubgroupIndex K 𝒪[L] n = (Nat.card 𝓀[K] + 1) * (Nat.card 𝓀[K]) ^ (n - 1) := by
  have hef := TauCeti.ramificationIndex_mul_inertiaDegree K L
  rw [hunram, one_mul, hdeg] at hef
  have hcardL : Nat.card 𝓀[L] = (Nat.card 𝓀[K]) ^ 2 := by
    rw [TauCeti.natCard_residueField K L, hef]
  have hmul := nonsplit_mul_condQuotient_units hdeg hn
  rw [hunram, one_mul, hcardL, ← pow_mul, two_mul, pow_add] at hmul
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hsq_sub : (Nat.card 𝓀[K]) ^ 2 - 1 = (Nat.card 𝓀[K] + 1) * (Nat.card 𝓀[K] - 1) := by
    have hq1 : 1 ≤ Nat.card 𝓀[K] := hq.le
    have hq2 : 1 ≤ (Nat.card 𝓀[K]) ^ 2 := by nlinarith
    zify [hq1, hq2]
    ring
  rw [hsq_sub] at hmul
  have hpos : 0 < (Nat.card 𝓀[K] - 1) * (Nat.card 𝓀[K]) ^ (n - 1) :=
    Nat.mul_pos (by omega) (pow_pos (by omega) _)
  refine Nat.eq_of_mul_eq_mul_right hpos (hmul.trans ?_)
  ring

end NonsplitIndices

section SplitIndex

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- In the split quadratic case `O₀ = 𝒪[K] × 𝒪[K]`, the unit subgroup index
`[(𝒪[K] × 𝒪[K])ˣ : O_nˣ]` equals `(q - 1) * q ^ (n - 1)` for every `n ≥ 1`, where
`q = Nat.card 𝓀[K]`. -/
theorem unitSubgroupIndex_split {n : ℕ} (hn : 1 ≤ n) :
    unitSubgroupIndex K (𝒪[K] × 𝒪[K]) n = (Nat.card 𝓀[K] - 1) * (Nat.card 𝓀[K]) ^ (n - 1) := by
  let I : Ideal (𝒪[K] × 𝒪[K]) := (𝓂[K] ^ n).map (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]))
  let πMap : (𝒪[K] × 𝒪[K]) →+* (𝒪[K] ⧸ 𝓂[K] ^ n) × (𝒪[K] ⧸ 𝓂[K] ^ n) :=
    (Ideal.Quotient.mk (𝓂[K] ^ n)).prodMap (Ideal.Quotient.mk (𝓂[K] ^ n))
  have hsurj : Function.Surjective πMap := by
    rintro ⟨y₁, y₂⟩
    obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
    obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
    exact ⟨(x₁, x₂), rfl⟩
  have hker : RingHom.ker πMap = I := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      have hx₁ : x.1 ∈ 𝓂[K] ^ n :=
        Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hx)
      have hx₂ : x.2 ∈ 𝓂[K] ^ n :=
        Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd hx)
      have hdecomp : x = algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) x.1 * (1, 0) +
          algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) x.2 * (0, 1) := by
        ext <;> simp
      rw [hdecomp]
      exact I.add_mem
        (I.mul_mem_right (1, 0) (Ideal.mem_map_of_mem _ hx₁))
        (I.mul_mem_right (0, 1) (Ideal.mem_map_of_mem _ hx₂))
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      ext <;> exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
  let eRing : ((𝒪[K] × 𝒪[K]) ⧸ I) ≃+* (𝒪[K] ⧸ 𝓂[K] ^ n) × (𝒪[K] ⧸ 𝓂[K] ^ n) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  let eUnits : ((𝒪[K] × 𝒪[K]) ⧸ I)ˣ ≃* (𝒪[K] ⧸ 𝓂[K] ^ n)ˣ × (𝒪[K] ⧸ 𝓂[K] ^ n)ˣ :=
    (Units.mapEquiv eRing.toMulEquiv).trans MulEquiv.prodUnits
  have hcard_amb : Nat.card ((𝒪[K] × 𝒪[K]) ⧸ I)ˣ =
      ((Nat.card 𝓀[K] - 1) * (Nat.card 𝓀[K]) ^ (n - 1)) *
        ((Nat.card 𝓀[K] - 1) * (Nat.card 𝓀[K]) ^ (n - 1)) := by
    rw [Nat.card_congr eUnits.toEquiv, Nat.card_prod,
      IsNonarchimedeanLocalField.natCard_quotient_maximalIdeal_pow_units hn]
  have hmul := unitSubgroupIndex_mul_natCard_condQuotient_units
    (splitPowerBasis K) (splitPowerBasis_dim K) n
  rw [natCard_condQuotient_units_eq (splitPowerBasis K) (splitPowerBasis_dim K) hn,
    hcard_amb] at hmul
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hpos : 0 < (Nat.card 𝓀[K] - 1) * (Nat.card 𝓀[K]) ^ (n - 1) :=
    Nat.mul_pos (by omega) (pow_pos (by omega) _)
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

end SplitIndex

end Papers.arxiv_2402_08007
