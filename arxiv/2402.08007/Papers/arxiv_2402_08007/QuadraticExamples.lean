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

public import PaperLib.RingTheory.EtaleOrder.Basic
public import PaperLib.RingTheory.EtaleOrder.ProductOrderDuality
public import Papers.arxiv_2402_08007.UnitIndex
public import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Criterion
public import TauCeti.RingTheory.AdjoinRoot.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Etale.Field
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.RingTheory.Etale.Idempotent

/-!
# Split Self-Duality, Order Instances, and Concrete Triadic Quadratic Witnesses

This module formalizes the split dual-order basis and module isomorphism in Section 3 of Malors
Espinosa, *Zeta Functions of Certain Quadratic Orders* (`arXiv:2402.08007v1`), connects `mainOrder`
to `IsMonogenicOrder`, `TauCeti.IntegralOrder.IsOrder`, and `Subalgebra.IsEtaleOrder` in both the
nonsplit and split quadratic settings, and constructs concrete quadratic local-field witnesses over
`ℚ_[3]` establishing joint intended-domain non-vacuity across all three branches (ramified,
unramified, and split) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2402.08007».splitTraceForm`,
  `Papers.«arxiv-2402.08007».splitIntegerInclusion`,
  `Papers.«arxiv-2402.08007».splitMaximalSubmodule`,
  `Papers.«arxiv-2402.08007».dualSubmodule_splitMaximalSubmodule`,
  `Papers.«arxiv-2402.08007».mainOrderSplitSubalgebra`,
  `Papers.«arxiv-2402.08007».mainOrderSplitSubalgebraEquiv`,
  `Papers.«arxiv-2402.08007».splitDualBasis`,
  `Papers.«arxiv-2402.08007».splitDualOrderEquiv`, `Papers.«arxiv-2402.08007».splitDualPaperHom`:
  coordinate trace functional `x₁ + x₂` and its multiplication pairing
  `(splitTraceForm K).mulBilinForm` on `K × K`, self-duality of `𝒪[K] × 𝒪[K]`, canonical
  `𝒪[K]`-basis `(v, w)` of `Subalgebra.dualOrderSubmodule (splitTraceForm K)
  (mainOrderSplitSubalgebra K n)`, the explicit `mainOrderSplitSubalgebra K n`-linear isomorphism
  `splitDualOrderEquiv`, and the linear map `R(v) = p^{2n} δ_Δ`, `R(w) = p^n Δ`.
- `Papers.«arxiv-2402.08007».mainOrderNonsplitSubalgebra`,
  `Papers.«arxiv-2402.08007».isOrder_mainOrder_nonsplit`,
  `Papers.«arxiv-2402.08007».isMonogenicOrder_mainOrder_nonsplit`,
  `Papers.«arxiv-2402.08007».isEtaleOrder_mainOrder_nonsplit`,
  `Papers.«arxiv-2402.08007».isOrder_mainOrder_split`,
  `Papers.«arxiv-2402.08007».isMonogenicOrder_mainOrder_split`,
  `Papers.«arxiv-2402.08007».isEtaleOrder_mainOrder_split`:
  monogenic and étale order properties of `mainOrder` inside `L` and `K × K`.
- `Papers.«arxiv-2402.08007».PadicThreeRamified`,
  `Papers.«arxiv-2402.08007».finrank_padicThreeRamified`,
  `Papers.«arxiv-2402.08007».ramificationIndex_padicThreeRamified`,
  `Papers.«arxiv-2402.08007».inertiaDegree_padicThreeRamified`,
  `Papers.«arxiv-2402.08007».unitSubgroupIndex_padicThreeRamified`,
  `Papers.«arxiv-2402.08007».PadicThreeUnramified`,
  `Papers.«arxiv-2402.08007».finrank_padicThreeUnramified`,
  `Papers.«arxiv-2402.08007».ramificationIndex_padicThreeUnramified`,
  `Papers.«arxiv-2402.08007».inertiaDegree_padicThreeUnramified`,
  `Papers.«arxiv-2402.08007».unitSubgroupIndex_padicThreeUnramified`,
  `Papers.«arxiv-2402.08007».unitSubgroupIndex_padicThreeSplit`:
  concrete ramified (`ℚ_[3](√3)`), unramified (`ℚ_[3](√(-1))`), and split (`𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]`)
  quadratic witnesses over `ℚ_[3]`.

## Source correspondence

- Section 2 (`sectionzetafunctionsoforders`) and Section 3 (`sectionarithmetic`, `mainOrder`):
  `isOrder_mainOrder_nonsplit`, `isMonogenicOrder_mainOrder_nonsplit`,
  `isEtaleOrder_mainOrder_nonsplit`, `isOrder_mainOrder_split`,
  `isMonogenicOrder_mainOrder_split`, `isEtaleOrder_mainOrder_split`.
- Section 3 (`sectionarithmetic`, split dual-order remark after `mainOrder`):
  `splitTraceForm`, `dualSubmodule_splitMaximalSubmodule`, `splitDualBasis`,
  `dualOrderSubmodule_mainOrderSplit_eq_span_vw`, `splitDualOrderEquiv`, `splitDualPaperHom`,
  `not_surjective_splitDualPaperHom_of_pos`, `not_surjective_splitDualPaperHom_padicThree`.
- Section 5 (`valuesindices`, concrete intended-domain instantiations over `ℚ_[3]`):
  `PadicThreeRamified`, `unitSubgroupIndex_padicThreeRamified`, `PadicThreeUnramified`,
  `unitSubgroupIndex_padicThreeUnramified`, `unitSubgroupIndex_padicThreeSplit`.

## Formalization notes

In `arXiv:2402.08007v1`, Section 3 (`main.tex` lines 335–339), the split dual-order remark states
that the `𝒪_n`-module isomorphism `R : \check{𝒪}_n → 𝒪_n` is characterized on the `𝒪[K]`-basis
`v = (Δ₂ - Δ₁)⁻¹ (Δ₂, -Δ₁)` and `w = p⁻ⁿ (Δ₂ - Δ₁)⁻¹ (1, -1)` by `R(v) = p^{2n} δ_Δ` and
`R(w) = p^n Δ`. Those two values are scaled by an extra factor of `p^n Δ` (they equal the values
on `(p^n Δ) • v` and `(p^n Δ) • w` of the `𝒪_n`-linear isomorphism sending `v ↦ p^n τ_Δ - p^n Δ`
and `w ↦ 1`): for `n ≥ 1`, any `𝒪_n`-linear map satisfying `R(v) = p^{2n} δ_Δ` and `R(w) = p^n Δ`
has image `(p^n Δ) 𝒪_n ⊊ 𝒪_n` and is not surjective (`not_surjective_splitDualPaperHom_of_pos`,
`not_surjective_splitDualPaperHom_padicThree`), and at `n = 0` it also fails bijectivity whenever
`δ_Δ` is not a unit (for instance `Δ = (1, 0)`). The repaired isomorphism `splitDualOrderEquiv`
sends `v ↦ p^n τ_Δ - p^n Δ` and `w ↦ 1` (`splitDualOrderEquiv_apply_vecV`,
`splitDualOrderEquiv_apply_vecW`), and satisfies `R((p^n Δ) • v) = p^{2n} δ_Δ` and
`R((p^n Δ) • w) = p^n Δ` (`splitDualOrderEquiv_apply_gen_smul_vecV`,
`splitDualOrderEquiv_apply_gen_smul_vecW`).
-/

public section

open Polynomial ValuativeRel IsLocalRing
open scoped IntermediateField

namespace Papers.arxiv_2402_08007

/-! ### Part 1: Split-case self-duality pairing and dual-order isomorphism -/

/-- The coordinate sum functional `ℓ(x) = x.1 + x.2` on `K × K`, inducing the standard coordinate
pairing `ℓ.mulBilinForm x y = x.1 * y.1 + x.2 * y.2`. -/
@[expose] def splitTraceForm (K : Type*) [Field K] : (K × K) →ₗ[K] K :=
  LinearMap.fst K K K + LinearMap.snd K K K

@[simp, grind =]
lemma splitTraceForm_apply (K : Type*) [Field K] (x : K × K) :
    splitTraceForm K x = x.1 + x.2 := rfl

section SplitSelfDualityVal

variable (K : Type*) [Field K] [ValuativeRel K]

/-- The canonical `𝒪[K]`-algebra embedding `𝒪[K] × 𝒪[K] →ₐ[𝒪[K]] K × K`. -/
@[expose] noncomputable def splitIntegerInclusion : (𝒪[K] × 𝒪[K]) →ₐ[𝒪[K]] K × K :=
  (Algebra.ofId 𝒪[K] K).prodMap (Algebra.ofId 𝒪[K] K)

@[simp, grind =]
lemma splitIntegerInclusion_apply (x : 𝒪[K] × 𝒪[K]) :
    splitIntegerInclusion K x = ((x.1 : K), (x.2 : K)) := rfl

lemma splitIntegerInclusion_injective : Function.Injective (splitIntegerInclusion K) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Subtype.ext (congrArg Prod.snd h))

/-- The image of `𝒪[K] × 𝒪[K]` inside `K × K` as an `𝒪[K]`-submodule. -/
@[expose] noncomputable def splitMaximalSubmodule : Submodule 𝒪[K] (K × K) :=
  ((⊤ : Subalgebra 𝒪[K] (𝒪[K] × 𝒪[K])).map (splitIntegerInclusion K)).toSubmodule

@[simp, grind =]
lemma mem_splitMaximalSubmodule_iff {x : K × K} :
    x ∈ splitMaximalSubmodule K ↔ x.1 ∈ 𝒪[K] ∧ x.2 ∈ 𝒪[K] := by
  rw [splitMaximalSubmodule, Subalgebra.mem_toSubmodule, Subalgebra.mem_map]
  exact ⟨fun ⟨⟨a, b⟩, _, h⟩ ↦ ⟨congrArg Prod.fst h ▸ a.2, congrArg Prod.snd h ▸ b.2⟩,
    fun ⟨hx1, hx2⟩ ↦ ⟨(⟨x.1, hx1⟩, ⟨x.2, hx2⟩), Algebra.mem_top, rfl⟩⟩

/-- Under `(splitTraceForm K).mulBilinForm`, the maximal order `𝒪[K] × 𝒪[K]` inside `K × K` is
self-dual. -/
theorem dualSubmodule_splitMaximalSubmodule :
    (splitTraceForm K).mulBilinForm.dualSubmodule (splitMaximalSubmodule K) =
      splitMaximalSubmodule K := by
  have h1 (c : K) : c ∈ (1 : Submodule 𝒪[K] K) ↔ c ∈ 𝒪[K] := by
    rw [Submodule.mem_one]; exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hc ↦ ⟨⟨c, hc⟩, rfl⟩⟩
  ext ⟨x₁, x₂⟩; rw [LinearMap.BilinForm.mem_dualSubmodule, mem_splitMaximalSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hx1, hx2⟩ ⟨y₁, y₂⟩ hy ↦ ?_⟩
  · have ha := (h1 _).mp (h (1, 0) ((mem_splitMaximalSubmodule_iff K).mpr ⟨one_mem _, zero_mem _⟩))
    have hb := (h1 _).mp (h (0, 1) ((mem_splitMaximalSubmodule_iff K).mpr ⟨zero_mem _, one_mem _⟩))
    simp only [LinearMap.mulBilinForm_apply, splitTraceForm_apply, Prod.fst_mul, Prod.snd_mul,
      mul_one, mul_zero, add_zero, zero_add] at ha hb
    exact ⟨ha, hb⟩
  · rw [mem_splitMaximalSubmodule_iff] at hy
    rw [h1, LinearMap.mulBilinForm_apply, splitTraceForm_apply, Prod.fst_mul, Prod.snd_mul]
    exact add_mem (mul_mem hx1 hy.1) (mul_mem hx2 hy.2)

/-- Scoped coordinatewise `𝒪[K] × 𝒪[K]`-algebra structure on `K × K`, extending `𝒪[K]`-scalars. -/
noncomputable scoped instance instAlgebraSplitIntegerProd : Algebra (𝒪[K] × 𝒪[K]) (K × K) :=
  (splitIntegerInclusion K).toRingHom.toAlgebra

/-- Scoped scalar-tower compatibility `𝒪[K] → 𝒪[K] × 𝒪[K] → K × K`. -/
scoped instance instIsScalarTowerSplitIntegerProd : IsScalarTower 𝒪[K] (𝒪[K] × 𝒪[K]) (K × K) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ Prod.ext rfl rfl

end SplitSelfDualityVal

section SplitSubalgebraOrder

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Image of `mainOrder K (𝒪[K] × 𝒪[K]) n` as an `𝒪[K]`-subalgebra of `K × K`. -/
@[expose] noncomputable def mainOrderSplitSubalgebra (n : ℕ) : Subalgebra 𝒪[K] (K × K) :=
  (mainOrder K (𝒪[K] × 𝒪[K]) n).map (splitIntegerInclusion K)

theorem mainOrderSplitSubalgebra_def (n : ℕ) :
    mainOrderSplitSubalgebra K n =
      (mainOrder K (𝒪[K] × 𝒪[K]) n).map (splitIntegerInclusion K) := by rfl

@[simp]
theorem mem_mainOrderSplitSubalgebra_iff {n : ℕ} {x : K × K} :
    x ∈ mainOrderSplitSubalgebra K n ↔
      ∃ y ∈ mainOrder K (𝒪[K] × 𝒪[K]) n, ((y.1 : K), (y.2 : K)) = x := by
  rw [mainOrderSplitSubalgebra_def, Subalgebra.mem_map]
  rfl

/-- Canonical `𝒪[K]`-algebra equivalence `mainOrder K (𝒪[K] × 𝒪[K]) n ≃ₐ[𝒪[K]]
mainOrderSplitSubalgebra K n`. -/
@[expose] noncomputable def mainOrderSplitSubalgebraEquiv (n : ℕ) :
    mainOrder K (𝒪[K] × 𝒪[K]) n ≃ₐ[𝒪[K]] mainOrderSplitSubalgebra K n :=
  (Subalgebra.equivMapOfInjective (mainOrder K (𝒪[K] × 𝒪[K]) n) (splitIntegerInclusion K)
    (splitIntegerInclusion_injective K)).trans
    (Subalgebra.equivOfEq _ _ (mainOrderSplitSubalgebra_def K n).symm)

@[simp, grind =]
lemma coe_mainOrderSplitSubalgebraEquiv_apply (n : ℕ)
    (y : mainOrder K (𝒪[K] × 𝒪[K]) n) :
    (mainOrderSplitSubalgebraEquiv K n y : K × K) = splitIntegerInclusion K y.1 := by
  simp [mainOrderSplitSubalgebraEquiv]

end SplitSubalgebraOrder

section SplitPowerBasisProps

variable {K : Type*} [Field K] [ValuativeRel K]

/-- For any rank-2 power basis `pb` of `𝒪[K] × 𝒪[K]` over `𝒪[K]`, `Δ₂ - Δ₁` is a unit in `𝒪[K]`. -/
theorem isUnit_snd_sub_fst_of_powerBasis (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K]))
    (hdim : pb.dim = 2) : IsUnit (pb.gen.2 - pb.gen.1) := by
  obtain ⟨a, b, hab⟩ := powerBasis_exists_decomp pb hdim ((0 : 𝒪[K]), (1 : 𝒪[K]))
  have h1 : (0 : 𝒪[K]) = a + b * pb.gen.1 := congrArg Prod.fst hab
  have h2 : (1 : 𝒪[K]) = a + b * pb.gen.2 := congrArg Prod.snd hab
  exact isUnit_of_dvd_one ⟨b, by linear_combination h2 - h1⟩

private lemma split_gen_coeffs_eq (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2) :
    -(quadNorm pb hdim) = -(pb.gen.1 * pb.gen.2) ∧ quadTrace pb hdim = pb.gen.1 + pb.gen.2 := by
  have hid : pb.gen ^ 2 = algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (pb.gen.1 + pb.gen.2) * pb.gen -
      algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (pb.gen.1 * pb.gen.2) := Prod.ext
    (by change pb.gen.1 ^ 2 = (pb.gen.1 + pb.gen.2) * pb.gen.1 - pb.gen.1 * pb.gen.2; ring)
    (by change pb.gen.2 ^ 2 = (pb.gen.1 + pb.gen.2) * pb.gen.2 - pb.gen.1 * pb.gen.2; ring)
  apply powerBasis_eq_iff pb hdim
  simp only [map_neg]; linear_combination -(gen_sq_eq pb hdim) + hid

/-- Explicit formula `τ_Δ = Δ₁ + Δ₂` for a rank-2 power basis of `𝒪[K] × 𝒪[K]`. -/
theorem quadTrace_split_eq (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2) :
    quadTrace pb hdim = pb.gen.1 + pb.gen.2 := (split_gen_coeffs_eq pb hdim).2

/-- Explicit formula `δ_Δ = Δ₁ * Δ₂` for a rank-2 power basis of `𝒪[K] × 𝒪[K]`. -/
theorem quadNorm_split_eq (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2) :
    quadNorm pb hdim = pb.gen.1 * pb.gen.2 := neg_injective (split_gen_coeffs_eq pb hdim).1

/-- The first dual-basis generator `v = ((Δ₂ - Δ₁)⁻¹ Δ₂, -(Δ₂ - Δ₁)⁻¹ Δ₁) ∈ K × K`. -/
@[expose] noncomputable def splitDualVecV (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) : K × K :=
  (((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹ * (pb.gen.2 : K),
    -((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹ * (pb.gen.1 : K))

lemma splitDualVecV_def (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) :
    splitDualVecV pb = (((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹ * (pb.gen.2 : K),
      -((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹ * (pb.gen.1 : K)) := rfl

/-- The second dual-basis generator `w = (p : K) ^ (-(n : ℤ)) • ((Δ₂ - Δ₁)⁻¹, -(Δ₂ - Δ₁)⁻¹)`. -/
@[expose] noncomputable def splitDualVecW (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K]))
    (p : 𝒪[K]) (n : ℕ) : K × K :=
  (p : K) ^ (-(n : ℤ)) • (((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹,
    -((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹)

lemma splitDualVecW_def (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (p : 𝒪[K]) (n : ℕ) :
    splitDualVecW pb p n = (p : K) ^ (-(n : ℤ)) • (((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹,
      -((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹) := rfl

private lemma diff_ne_zero_of_powerBasis (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2) :
    (pb.gen.2 : K) - (pb.gen.1 : K) ≠ 0 := fun h ↦
  (isUnit_snd_sub_fst_of_powerBasis pb hdim).ne_zero <| Subtype.ext <| by
    change ((pb.gen.2 - pb.gen.1 : 𝒪[K]) : K) = 0; rwa [AddSubgroupClass.coe_sub]

private lemma splitDualComb_pairings (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) (a b : 𝒪[K]) :
    (a • splitDualVecV pb + b • splitDualVecW pb p n).1 +
        (a • splitDualVecV pb + b • splitDualVecW pb p n).2 = (a : K) ∧
      (a • splitDualVecV pb + b • splitDualVecW pb p n).1 * ((p : K) ^ n * (pb.gen.1 : K)) +
        (a • splitDualVecV pb + b • splitDualVecW pb p n).2 * ((p : K) ^ n * (pb.gen.2 : K)) =
          -(b : K) := by
  have hd := diff_ne_zero_of_powerBasis pb hdim
  have hpn : (p : K) ^ n ≠ 0 := pow_ne_zero n (fun h ↦ hp.ne_zero (Subtype.ext h))
  rw [splitDualVecV_def, splitDualVecW_def]
  change (a : K) * (((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹ * (pb.gen.2 : K)) +
      (b : K) * ((p : K) ^ (-(n : ℤ)) * ((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹) +
    ((a : K) * (-((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹ * (pb.gen.1 : K)) +
      (b : K) * ((p : K) ^ (-(n : ℤ)) * -((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹)) = (a : K) ∧
    ((a : K) * (((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹ * (pb.gen.2 : K)) +
      (b : K) * ((p : K) ^ (-(n : ℤ)) * ((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹)) *
        ((p : K) ^ n * (pb.gen.1 : K)) +
    ((a : K) * (-((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹ * (pb.gen.1 : K)) +
      (b : K) * ((p : K) ^ (-(n : ℤ)) * -((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹)) *
        ((p : K) ^ n * (pb.gen.2 : K)) = -(b : K)
  rw [zpow_neg, zpow_natCast]
  exact ⟨by field_simp [hd, hpn]; ring, by field_simp [hd, hpn]; ring⟩

private noncomputable def splitDualScaleElem (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K]))
    (p : 𝒪[K]) (n : ℕ) : 𝒪[K] × 𝒪[K] :=
  (p ^ n * (pb.gen.2 - pb.gen.1), -(p ^ n * (pb.gen.2 - pb.gen.1)))

private lemma splitDualScaleElem_smul_comb (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K]))
    (hdim : pb.dim = 2) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) (a b : 𝒪[K]) :
    splitDualScaleElem pb p n • (a • splitDualVecV pb + b • splitDualVecW pb p n) =
      splitIntegerInclusion K
        (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (b + a * p ^ n * quadTrace pb hdim) +
          algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (-a * p ^ n) * pb.gen) := by
  have hd := diff_ne_zero_of_powerBasis pb hdim
  have hpn : (p : K) ^ n ≠ 0 := pow_ne_zero n (fun h ↦ hp.ne_zero (Subtype.ext h))
  rw [quadTrace_split_eq pb hdim, splitDualVecV_def, splitDualVecW_def, splitDualScaleElem]
  refine Prod.ext ?_ ?_
  · change ((p ^ n * (pb.gen.2 - pb.gen.1) : 𝒪[K]) : K) *
        ((a : K) * (((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹ * (pb.gen.2 : K)) +
          (b : K) * ((p : K) ^ (-(n : ℤ)) * ((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹)) =
      ((b + a * p ^ n * (pb.gen.1 + pb.gen.2) + -a * p ^ n * pb.gen.1 : 𝒪[K]) : K)
    push_cast; rw [zpow_neg, zpow_natCast]; field_simp [hd, hpn]; ring
  · change ((-(p ^ n * (pb.gen.2 - pb.gen.1)) : 𝒪[K]) : K) *
        ((a : K) * (-((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹ * (pb.gen.1 : K)) +
          (b : K) * ((p : K) ^ (-(n : ℤ)) * -((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹)) =
      ((b + a * p ^ n * (pb.gen.1 + pb.gen.2) + -a * p ^ n * pb.gen.2 : 𝒪[K]) : K)
    push_cast; rw [zpow_neg, zpow_natCast]; field_simp [hd, hpn]; ring

end SplitPowerBasisProps

section SplitDualOrder

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

section SplitDualBasisAndEquiv

variable {K}

private lemma mem_dualOrderSubmodule_mainOrderSplit_iff {n : ℕ} {x : K × K} :
    x ∈ Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n) ↔
      ∀ y ∈ mainOrder K (𝒪[K] × 𝒪[K]) n, x.1 * (y.1 : K) + x.2 * (y.2 : K) ∈ 𝒪[K] := by
  have h1 (c : K) : c ∈ (1 : Submodule 𝒪[K] K) ↔ c ∈ 𝒪[K] := by
    rw [Submodule.mem_one]; exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hc ↦ ⟨⟨c, hc⟩, rfl⟩⟩
  simp only [Subalgebra.mem_dualOrderSubmodule_iff, mem_mainOrderSplitSubalgebra_iff,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, splitTraceForm_apply,
    Prod.fst_mul, Prod.snd_mul, h1]

private lemma splitDualComb_mem (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) (a b : 𝒪[K]) :
    a • splitDualVecV pb + b • splitDualVecW pb p n ∈
      Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n) := by
  rw [mem_dualOrderSubmodule_mainOrderSplit_iff]
  intro y hy; obtain ⟨⟨c, d⟩, rfl, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp n y).mp hy
  obtain ⟨h1, h2⟩ := splitDualComb_pairings pb hdim hp n a b
  set x := a • splitDualVecV pb + b • splitDualVecW pb p n
  have hpair : x.1 * ((algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) c +
        algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (d * p ^ n) * pb.gen).1 : K) +
      x.2 * ((algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) c +
        algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (d * p ^ n) * pb.gen).2 : K) =
        ((a * c - b * d : 𝒪[K]) : K) := by
    change x.1 * ((c + d * p ^ n * pb.gen.1 : 𝒪[K]) : K) +
      x.2 * ((c + d * p ^ n * pb.gen.2 : 𝒪[K]) : K) = ((a * c - b * d : 𝒪[K]) : K)
    push_cast; linear_combination (c : K) * h1 + (d : K) * h2
  exact hpair ▸ (a * c - b * d).2

/-- The vector `v = ((Δ₂ - Δ₁)⁻¹ Δ₂, -(Δ₂ - Δ₁)⁻¹ Δ₁)` belongs to
`Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n)`. -/
theorem splitDualVecV_mem (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2) (n : ℕ) :
    splitDualVecV pb ∈
      Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  simpa using splitDualComb_mem pb hdim hp n 1 0

/-- The vector `w = p⁻ⁿ ((Δ₂ - Δ₁)⁻¹, -(Δ₂ - Δ₁)⁻¹)` belongs to
`Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n)`. -/
theorem splitDualVecW_mem (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    splitDualVecW pb p n ∈
      Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n) := by
  simpa using splitDualComb_mem pb hdim hp n 0 1

/-- Unique decomposition of elements of
`Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n)` in `(v, w)`. -/
theorem mem_dualOrderSubmodule_mainOrderSplit_iff_exists_unique
    (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2) {p : 𝒪[K]} (hp : Irreducible p)
    (n : ℕ) (x : K × K) :
    x ∈ Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n) ↔
      ∃! ab : 𝒪[K] × 𝒪[K], x = ab.1 • splitDualVecV pb + ab.2 • splitDualVecW pb p n := by
  rw [mem_dualOrderSubmodule_mainOrderSplit_iff]
  have hd := diff_ne_zero_of_powerBasis pb hdim
  have hpn : (p : K) ^ n ≠ 0 := pow_ne_zero n (fun h ↦ hp.ne_zero (Subtype.ext h))
  have hmemG : algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n) * pb.gen ∈ mainOrder K (𝒪[K] × 𝒪[K]) n := by
    rw [mainOrder_eq_adjoin pb hdim hp n]; exact Algebra.subset_adjoin rfl
  refine ⟨fun hx ↦ ?_, fun ⟨⟨a, b⟩, h, _⟩ ↦
    (mem_dualOrderSubmodule_mainOrderSplit_iff.mp (h ▸ splitDualComb_mem pb hdim hp n a b))⟩
  have ha_mem : x.1 + x.2 ∈ 𝒪[K] := by simpa using hx 1 (mainOrder K (𝒪[K] × 𝒪[K]) n).one_mem
  have hb_neg_mem : x.1 * ((p : K) ^ n * (pb.gen.1 : K)) +
      x.2 * ((p : K) ^ n * (pb.gen.2 : K)) ∈ 𝒪[K] := by
    convert hx _ hmemG using 1
    change x.1 * ((p : K) ^ n * (pb.gen.1 : K)) + x.2 * ((p : K) ^ n * (pb.gen.2 : K)) =
      x.1 * ((p ^ n * pb.gen.1 : 𝒪[K]) : K) + x.2 * ((p ^ n * pb.gen.2 : 𝒪[K]) : K)
    push_cast; rfl
  let a : 𝒪[K] := ⟨x.1 + x.2, ha_mem⟩
  let b : 𝒪[K] := -⟨x.1 * ((p : K) ^ n * (pb.gen.1 : K)) +
    x.2 * ((p : K) ^ n * (pb.gen.2 : K)), hb_neg_mem⟩
  have hx_eq : x = a • splitDualVecV pb + b • splitDualVecW pb p n := by
    have haK : (a : K) = x.1 + x.2 := rfl
    have hbK : (b : K) = -(x.1 * ((p : K) ^ n * (pb.gen.1 : K)) +
        x.2 * ((p : K) ^ n * (pb.gen.2 : K))) := rfl
    rw [splitDualVecV_def, splitDualVecW_def]; apply Prod.ext
    · change x.1 = (a : K) * (((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹ * (pb.gen.2 : K)) +
        (b : K) * ((p : K) ^ (-(n : ℤ)) * ((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹)
      rw [haK, hbK, zpow_neg, zpow_natCast]; field_simp [hd, hpn]; ring
    · change x.2 = (a : K) * (-((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹ * (pb.gen.1 : K)) +
        (b : K) * ((p : K) ^ (-(n : ℤ)) * -((pb.gen.2 : K) - (pb.gen.1 : K))⁻¹)
      rw [haK, hbK, zpow_neg, zpow_natCast]; field_simp [hd, hpn]; ring
  refine ⟨(a, b), hx_eq, fun ⟨a', b'⟩ hx' ↦ ?_⟩
  have hcomb := hx'.symm.trans hx_eq
  have h1 := congrArg (fun z : K × K ↦ z.1 + z.2) hcomb
  have h2 := congrArg (fun z : K × K ↦
    z.1 * ((p : K) ^ n * (pb.gen.1 : K)) + z.2 * ((p : K) ^ n * (pb.gen.2 : K))) hcomb
  dsimp only at h1 h2
  rw [(splitDualComb_pairings pb hdim hp n a' b').1,
    (splitDualComb_pairings pb hdim hp n a b).1] at h1
  rw [(splitDualComb_pairings pb hdim hp n a' b').2,
    (splitDualComb_pairings pb hdim hp n a b).2, neg_inj] at h2
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- `𝒪[K]`-linear coordinate equivalence `(Fin 2 → 𝒪[K]) ≃ₗ[𝒪[K]]
(Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n)).restrictScalars
𝒪[K]`. -/
noncomputable def splitDualCoordEquiv (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    (Fin 2 → 𝒪[K]) ≃ₗ[𝒪[K]]
      (Subalgebra.dualOrderSubmodule (splitTraceForm K)
        (mainOrderSplitSubalgebra K n)).restrictScalars 𝒪[K] where
  toFun c := ⟨c 0 • splitDualVecV pb + c 1 • splitDualVecW pb p n,
    splitDualComb_mem pb hdim hp n (c 0) (c 1)⟩
  map_add' c d := Subtype.ext <| by
    change (c 0 + d 0) • splitDualVecV pb + (c 1 + d 1) • splitDualVecW pb p n =
      (c 0 • splitDualVecV pb + c 1 • splitDualVecW pb p n) +
        (d 0 • splitDualVecV pb + d 1 • splitDualVecW pb p n); rw [add_smul, add_smul]; abel
  map_smul' r c := Subtype.ext <| by
    change (r * c 0) • splitDualVecV pb + (r * c 1) • splitDualVecW pb p n =
      r • (c 0 • splitDualVecV pb + c 1 • splitDualVecW pb p n); rw [smul_add, mul_smul, mul_smul]
  invFun x :=
    let ab := ((mem_dualOrderSubmodule_mainOrderSplit_iff_exists_unique
      pb hdim hp n x.1).mp x.2).choose
    ![ab.1, ab.2]
  left_inv c := by
    have heq := ((mem_dualOrderSubmodule_mainOrderSplit_iff_exists_unique pb hdim hp n _).mp
      (splitDualComb_mem pb hdim hp n (c 0) (c 1))).choose_spec.2 (c 0, c 1) rfl
    funext i; fin_cases i <;> [exact congrArg Prod.fst heq.symm; exact congrArg Prod.snd heq.symm]
  right_inv x := Subtype.ext <|
    ((mem_dualOrderSubmodule_mainOrderSplit_iff_exists_unique
      pb hdim hp n x.1).mp x.2).choose_spec.1.symm

/-- Explicit `𝒪[K]`-basis `(v, w)` of
`(Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n)).restrictScalars
𝒪[K]`. -/
noncomputable def splitDualBasis (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    Module.Basis (Fin 2) 𝒪[K]
      ((Subalgebra.dualOrderSubmodule (splitTraceForm K)
        (mainOrderSplitSubalgebra K n)).restrictScalars 𝒪[K]) :=
  Module.Basis.ofEquivFun (splitDualCoordEquiv pb hdim hp n).symm

lemma splitDualBasis_zero (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    ((splitDualBasis pb hdim hp n 0 :
      (Subalgebra.dualOrderSubmodule (splitTraceForm K)
        (mainOrderSplitSubalgebra K n)).restrictScalars 𝒪[K]) : K × K) =
      splitDualVecV pb := by
  rw [splitDualBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  change (Pi.single (M := fun _ : Fin 2 ↦ 𝒪[K]) 0 1) 0 • splitDualVecV pb +
    (Pi.single (M := fun _ : Fin 2 ↦ 𝒪[K]) 0 1) 1 • splitDualVecW pb p n = splitDualVecV pb; simp

lemma splitDualBasis_one (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    ((splitDualBasis pb hdim hp n 1 :
      (Subalgebra.dualOrderSubmodule (splitTraceForm K)
        (mainOrderSplitSubalgebra K n)).restrictScalars 𝒪[K]) : K × K) =
      splitDualVecW pb p n := by
  rw [splitDualBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  change (Pi.single (M := fun _ : Fin 2 ↦ 𝒪[K]) 1 1) 0 • splitDualVecV pb +
    (Pi.single (M := fun _ : Fin 2 ↦ 𝒪[K]) 1 1) 1 • splitDualVecW pb p n = splitDualVecW pb p n
  simp

/-- `(Subalgebra.dualOrderSubmodule (splitTraceForm K)
(mainOrderSplitSubalgebra K n)).restrictScalars 𝒪[K]` equals `𝒪[K] • v + 𝒪[K] • w`. -/
theorem dualOrderSubmodule_mainOrderSplit_eq_span_vw (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K]))
    (hdim : pb.dim = 2) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    (Subalgebra.dualOrderSubmodule (splitTraceForm K)
        (mainOrderSplitSubalgebra K n)).restrictScalars 𝒪[K] =
      Submodule.span 𝒪[K] {splitDualVecV pb, splitDualVecW pb p n} := by
  ext x
  change x ∈ Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n) ↔ _
  rw [Submodule.mem_span_pair]
  exact ⟨fun hx ↦ let ⟨⟨a, b⟩, h, _⟩ :=
      (mem_dualOrderSubmodule_mainOrderSplit_iff_exists_unique pb hdim hp n x).mp hx
    ⟨a, b, h.symm⟩,
    fun ⟨a, b, h⟩ ↦ h ▸ splitDualComb_mem pb hdim hp n a b⟩

private lemma exists_splitDualScale_mem (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K]))
    (hdim : pb.dim = 2) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n)) :
    ∃ y : mainOrderSplitSubalgebra K n,
      (y : K × K) = splitDualScaleElem pb p n • x.1 := by
  obtain ⟨⟨a, b⟩, hx_eq, _⟩ :=
    (mem_dualOrderSubmodule_mainOrderSplit_iff_exists_unique pb hdim hp n x.1).mp x.2
  let y₀ : 𝒪[K] × 𝒪[K] :=
    algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (b + a * p ^ n * quadTrace pb hdim) +
      algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (-a * p ^ n) * pb.gen
  have hy₀ : y₀ ∈ mainOrder K (𝒪[K] × 𝒪[K]) n := by
    rw [mainOrder_eq_adjoin pb hdim hp n]
    dsimp only [y₀]
    rw [show algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (-a * p ^ n) * pb.gen =
        algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (-a) *
          (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n) * pb.gen) by rw [map_mul, mul_assoc]]
    exact add_mem (Subalgebra.algebraMap_mem _ _)
      (mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl))
  refine ⟨mainOrderSplitSubalgebraEquiv K n ⟨y₀, hy₀⟩, ?_⟩
  rw [coe_mainOrderSplitSubalgebraEquiv_apply, hx_eq, splitDualScaleElem_smul_comb pb hdim hp n a b]

/-- The explicit `mainOrderSplitSubalgebra K n`-linear isomorphism
`Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n)
≃ₗ[mainOrderSplitSubalgebra K n] mainOrderSplitSubalgebra K n` given by multiplication in
`K × K` by `p^n (Δ₂ - Δ₁) (1, -1)` (valid for every rank-2 power basis `pb` of `𝒪[K] × 𝒪[K]`,
sending `v ↦ p^n τ_Δ - p^n Δ` and `w ↦ 1`). -/
noncomputable def splitDualOrderEquiv (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n) ≃ₗ[
      mainOrderSplitSubalgebra K n] mainOrderSplitSubalgebra K n :=
  let toF := fun x ↦ (exists_splitDualScale_mem pb hdim hp n x).choose
  have hspec : ∀ x, (toF x : K × K) = splitDualScaleElem pb p n • x.1 :=
    fun x ↦ (exists_splitDualScale_mem pb hdim hp n x).choose_spec
  let invF : mainOrderSplitSubalgebra K n →
      Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n) := fun z ↦
    let z₀ := (mainOrderSplitSubalgebraEquiv K n).symm z
    let cd := ((mem_mainOrder_iff_exists_unique pb hdim hp n z₀.1).mp z₀.2).choose
    ⟨(-cd.2) • splitDualVecV pb + (cd.1 + cd.2 * p ^ n * quadTrace pb hdim) • splitDualVecW pb p n,
      splitDualComb_mem pb hdim hp n (-cd.2) (cd.1 + cd.2 * p ^ n * quadTrace pb hdim)⟩
  have hright : ∀ z, (toF (invF z) : K × K) = (z : K × K) := fun z ↦ by
    let z₀ := (mainOrderSplitSubalgebraEquiv K n).symm z
    have hz := ((mem_mainOrder_iff_exists_unique pb hdim hp n z₀.1).mp z₀.2).choose_spec
    set cd := ((mem_mainOrder_iff_exists_unique pb hdim hp n z₀.1).mp z₀.2).choose
    rw [hspec (invF z)]
    change splitDualScaleElem pb p n • ((-cd.2) • splitDualVecV pb +
      (cd.1 + cd.2 * p ^ n * quadTrace pb hdim) • splitDualVecW pb p n) = _
    rw [splitDualScaleElem_smul_comb pb hdim hp n (-cd.2)
      (cd.1 + cd.2 * p ^ n * quadTrace pb hdim), neg_neg,
      show cd.1 + cd.2 * p ^ n * quadTrace pb hdim + -cd.2 * p ^ n * quadTrace pb hdim = cd.1 by
        ring, ← hz.1]
    have happly := congrArg (fun y : mainOrderSplitSubalgebra K n ↦ (y : K × K))
      ((mainOrderSplitSubalgebraEquiv K n).apply_symm_apply z)
    rwa [coe_mainOrderSplitSubalgebraEquiv_apply] at happly
  { toFun := toF
    map_add' := fun x y ↦ Subtype.ext <| by
      change (toF (x + y) : K × K) = (toF x : K × K) + (toF y : K × K)
      rw [hspec (x + y), hspec x, hspec y]
      exact smul_add (splitDualScaleElem pb p n) x.1 y.1
    map_smul' := fun r x ↦ Subtype.ext <| by
      change (toF (r • x) : K × K) = (r : K × K) * (toF x : K × K)
      rw [hspec (r • x), hspec x]
      change splitIntegerInclusion K (splitDualScaleElem pb p n) * ((r : K × K) * x.1) =
        (r : K × K) * (splitIntegerInclusion K (splitDualScaleElem pb p n) * x.1)
      ring
    invFun := invF
    left_inv := fun x ↦ Subtype.ext <| by
      have h1 := hright (toF x); rw [hspec (invF (toF x)), hspec x] at h1
      have hs : ((p ^ n * (pb.gen.2 - pb.gen.1) : 𝒪[K]) : K) ≠ 0 := by
        have hpn : (p : K) ^ n ≠ 0 := pow_ne_zero n (fun h0 ↦ hp.ne_zero (Subtype.ext h0))
        have hcoe : ((p ^ n * (pb.gen.2 - pb.gen.1) : 𝒪[K]) : K) =
            (p : K) ^ n * ((pb.gen.2 : K) - (pb.gen.1 : K)) := by push_cast; rfl
        exact hcoe ▸ mul_ne_zero hpn (diff_ne_zero_of_powerBasis pb hdim)
      have hs_neg : ((-(p ^ n * (pb.gen.2 - pb.gen.1)) : 𝒪[K]) : K) ≠ 0 := by
        rw [NegMemClass.coe_neg]; exact neg_ne_zero.mpr hs
      exact Prod.ext (mul_left_cancel₀ hs (congrArg Prod.fst h1))
        (mul_left_cancel₀ hs_neg (congrArg Prod.snd h1))
    right_inv := fun z ↦ Subtype.ext (hright z) }

private lemma splitDualOrderEquiv_coe_eq (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n)) :
    (splitDualOrderEquiv pb hdim hp n x : K × K) = splitDualScaleElem pb p n • x.1 :=
  (exists_splitDualScale_mem pb hdim hp n x).choose_spec

@[simp]
theorem splitDualOrderEquiv_apply_vecV (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    (splitDualOrderEquiv pb hdim hp n
        ⟨splitDualVecV pb, splitDualVecV_mem pb hdim n⟩ : K × K) =
      splitIntegerInclusion K
        (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n * quadTrace pb hdim) -
          algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n) * pb.gen) := by
  rw [splitDualOrderEquiv_coe_eq pb hdim hp n]
  have hcomb := splitDualScaleElem_smul_comb pb hdim hp n 1 0
  simp only [one_smul, zero_smul, add_zero, zero_add, one_mul, map_neg, neg_mul] at hcomb
  change splitDualScaleElem pb p n • splitDualVecV pb = _; rw [hcomb, sub_eq_add_neg]

@[simp]
theorem splitDualOrderEquiv_apply_vecW (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    (splitDualOrderEquiv pb hdim hp n
        ⟨splitDualVecW pb p n, splitDualVecW_mem pb hdim hp n⟩ : K × K) = 1 := by
  rw [splitDualOrderEquiv_coe_eq pb hdim hp n]
  have hcomb := splitDualScaleElem_smul_comb pb hdim hp n 0 1
  simp only [zero_smul, one_smul, zero_add, zero_mul, add_zero, neg_zero, map_zero,
    zero_mul, map_one] at hcomb
  exact hcomb

/-- The generator `p^n Δ` viewed inside `mainOrderSplitSubalgebra K n`. -/
noncomputable def splitMainOrderGen (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) : mainOrderSplitSubalgebra K n :=
  mainOrderSplitSubalgebraEquiv K n ⟨algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n) * pb.gen, by
    rw [mainOrder_eq_adjoin pb hdim hp n]; exact Algebra.subset_adjoin rfl⟩

/-- The `mainOrderSplitSubalgebra K n`-linear map `R : \check{𝒪}_n →ₗ[𝒪_n] 𝒪_n` sending
`v ↦ p^(2n) δ_Δ` and `w ↦ p^n Δ`: it equals `(p^n Δ) • splitDualOrderEquiv`. -/
noncomputable def splitDualPaperHom (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    Subalgebra.dualOrderSubmodule (splitTraceForm K) (mainOrderSplitSubalgebra K n) →ₗ[
      mainOrderSplitSubalgebra K n] mainOrderSplitSubalgebra K n :=
  splitMainOrderGen pb hdim hp n • (splitDualOrderEquiv pb hdim hp n).toLinearMap

@[simp]
theorem splitDualPaperHom_apply_vecV (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    (splitDualPaperHom pb hdim hp n
        ⟨splitDualVecV pb, splitDualVecV_mem pb hdim n⟩ : K × K) =
      splitIntegerInclusion K (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ (2 * n) * quadNorm pb hdim)) := by
  change splitIntegerInclusion K (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n) * pb.gen) *
      (splitDualOrderEquiv pb hdim hp n
        ⟨splitDualVecV pb, splitDualVecV_mem pb hdim n⟩ : K × K) = _
  rw [splitDualOrderEquiv_apply_vecV pb hdim hp n, ← map_mul]
  congr 1
  calc
    (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n) * pb.gen) *
        (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n * quadTrace pb hdim) -
          algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n) * pb.gen)
        = (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n)) ^ 2 *
            (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (quadTrace pb hdim) * pb.gen - pb.gen ^ 2) := by
          simp only [map_mul]; ring
    _ = (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n)) ^ 2 *
          algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (quadNorm pb hdim) := by rw [gen_sq_eq pb hdim]; ring
    _ = algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ (2 * n) * quadNorm pb hdim) := by
          rw [← map_pow, ← pow_mul, mul_comm n 2, map_mul]

@[simp]
theorem splitDualPaperHom_apply_vecW (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    (splitDualPaperHom pb hdim hp n
        ⟨splitDualVecW pb p n, splitDualVecW_mem pb hdim hp n⟩ : K × K) =
      splitIntegerInclusion K (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n) * pb.gen) := by
  change splitIntegerInclusion K (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n) * pb.gen) *
      (splitDualOrderEquiv pb hdim hp n
        ⟨splitDualVecW pb p n, splitDualVecW_mem pb hdim hp n⟩ : K × K) = _
  rw [splitDualOrderEquiv_apply_vecW pb hdim hp n, mul_one]

/-- Under `splitDualOrderEquiv`, the `𝒪_n`-action of `p^n Δ` on `v` maps to `p^(2n) δ_Δ`. -/
theorem splitDualOrderEquiv_apply_gen_smul_vecV (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K]))
    (hdim : pb.dim = 2) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    (splitDualOrderEquiv pb hdim hp n
        (splitMainOrderGen pb hdim hp n •
          (⟨splitDualVecV pb, splitDualVecV_mem pb hdim n⟩ :
            Subalgebra.dualOrderSubmodule (splitTraceForm K)
              (mainOrderSplitSubalgebra K n))) : K × K) =
      splitIntegerInclusion K (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ (2 * n) * quadNorm pb hdim)) := by
  rw [(splitDualOrderEquiv pb hdim hp n).map_smul]; exact splitDualPaperHom_apply_vecV pb hdim hp n

/-- Under `splitDualOrderEquiv`, the `𝒪_n`-action of `p^n Δ` on `w` maps to `p^n Δ`. -/
theorem splitDualOrderEquiv_apply_gen_smul_vecW (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K]))
    (hdim : pb.dim = 2) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    (splitDualOrderEquiv pb hdim hp n
        (splitMainOrderGen pb hdim hp n •
          (⟨splitDualVecW pb p n, splitDualVecW_mem pb hdim hp n⟩ :
            Subalgebra.dualOrderSubmodule (splitTraceForm K)
              (mainOrderSplitSubalgebra K n))) : K × K) =
      splitIntegerInclusion K (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n) * pb.gen) := by
  rw [(splitDualOrderEquiv pb hdim hp n).map_smul]; exact splitDualPaperHom_apply_vecW pb hdim hp n

/-- When `n ≥ 1`, `splitDualPaperHom` has image `(p^n Δ) 𝒪_n` and is not surjective onto `𝒪_n`. -/
theorem not_surjective_splitDualPaperHom_of_pos (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K]))
    (hdim : pb.dim = 2) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) :
    ¬ Function.Surjective (splitDualPaperHom pb hdim hp n) := by
  intro hsurj; obtain ⟨x, hx⟩ := hsurj 1
  have hmul_K : splitIntegerInclusion K (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n) * pb.gen) *
      (splitDualOrderEquiv pb hdim hp n x : K × K) = 1 :=
    congrArg Subtype.val hx
  have hmul : (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n) * pb.gen) *
      ((mainOrderSplitSubalgebraEquiv K n).symm
        (splitDualOrderEquiv pb hdim hp n x) : 𝒪[K] × 𝒪[K]) = 1 := by
    apply splitIntegerInclusion_injective K
    rw [map_mul, map_one]
    have hcoe := (coe_mainOrderSplitSubalgebraEquiv_apply K n
      ((mainOrderSplitSubalgebraEquiv K n).symm (splitDualOrderEquiv pb hdim hp n x))).symm
    rw [AlgEquiv.apply_symm_apply] at hcoe
    rwa [← hcoe] at hmul_K
  have hunit : IsUnit (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) 0 +
      algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (1 * p ^ n) * pb.gen) := by
    rw [map_zero, zero_add, one_mul]; exact IsUnit.of_mul_eq_one _ hmul
  exact not_isUnit_zero ((isUnit_ambient_iff_fst_isUnit pb hdim hp hn 0 1).mp hunit)

end SplitDualBasisAndEquiv

end SplitDualOrder

/-! ### Part 2: Connection of `mainOrder` to `IsMonogenicOrder`, `IsOrder`, and `IsEtaleOrder` -/

section MainOrderBridges

/-- Image of `mainOrder K 𝒪[L] n` as an `𝒪[K]`-subalgebra of `L` for a quadratic extension `L/K`. -/
noncomputable def mainOrderNonsplitSubalgebra (K L : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L] (n : ℕ) : Subalgebra 𝒪[K] L :=
  (mainOrder K 𝒪[L] n).map (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L)

theorem mainOrderNonsplitSubalgebra_def (K L : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L] (n : ℕ) :
    mainOrderNonsplitSubalgebra K L n =
      (mainOrder K 𝒪[L] n).map (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L) := by rfl

@[simp]
theorem mem_mainOrderNonsplitSubalgebra_iff {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L] {n : ℕ} {x : L} :
    x ∈ mainOrderNonsplitSubalgebra K L n ↔
      ∃ y ∈ mainOrder K 𝒪[L] n, (y : L) = x := by
  rw [mainOrderNonsplitSubalgebra_def, Subalgebra.mem_map]
  rfl

/-- For a quadratic extension `L/K` of nonarchimedean local fields, `mainOrderNonsplitSubalgebra`
is an `𝒪[K]`-order in `L`. -/
theorem isOrder_mainOrder_nonsplit (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (hdeg : Module.finrank K L = 2) (n : ℕ) :
    TauCeti.IntegralOrder.IsOrder K (mainOrderNonsplitSubalgebra K L n) := by
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [TauCeti.IntegralOrder.isOrder_iff]
  refine ⟨?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · have : Module.Finite 𝒪[K] (mainOrder K 𝒪[L] n) := mainOrder_moduleFinite pb hdim n
    exact Module.Finite.of_surjective
      ((IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L).subalgebraMap (mainOrder K 𝒪[L] n)).toLinearMap
      (AlgHom.subalgebraMap_surjective _ _)
  · obtain ⟨a, ha0, hax⟩ := TauCeti.exists_algebraMap_mul_mem_integerRing K L x
    have hpn_a : ((p ^ n * a : 𝒪[K]) : K) ≠ 0 := by
      simpa using mul_ne_zero (pow_ne_zero n hp.ne_zero) ha0
    let y₀ : 𝒪[L] := ⟨algebraMap K L a * x, hax⟩
    have hy_mem : algebraMap 𝒪[K] 𝒪[L] (p ^ n) * y₀ ∈ mainOrder K 𝒪[L] n := by
      rw [mem_mainOrder_iff]; refine ⟨0, algebraMap 𝒪[K] 𝒪[L] (p ^ n) * y₀, ?_, by simp⟩
      rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
        Ideal.mem_span_singleton]; exact ⟨y₀, rfl⟩
    have hx_eq : x = ((p ^ n * a : 𝒪[K]) : K)⁻¹ •
        ((algebraMap 𝒪[K] 𝒪[L] (p ^ n) * y₀ : 𝒪[L]) : L) := by
      rw [Algebra.smul_def, map_inv₀]
      have hmul : (((algebraMap 𝒪[K] 𝒪[L] (p ^ n) * y₀ : 𝒪[L]) : L)) =
          algebraMap K L ((p ^ n * a : 𝒪[K]) : K) * x := by
        have hcoe : ((algebraMap 𝒪[K] 𝒪[L] (p ^ n) : 𝒪[L]) : L) =
            algebraMap K L ((p ^ n : 𝒪[K]) : K) := by
          change algebraMap 𝒪[L] L (algebraMap 𝒪[K] 𝒪[L] (p ^ n)) =
            algebraMap K L (algebraMap 𝒪[K] K (p ^ n))
          rw [← IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[L] L,
            IsScalarTower.algebraMap_apply 𝒪[K] K L]
        change (((algebraMap 𝒪[K] 𝒪[L] (p ^ n) : 𝒪[L]) : L) * (algebraMap K L a * x)) = _
        rw [hcoe, Subring.coe_mul, map_mul, mul_assoc]
      rw [hmul, inv_mul_cancel_left₀ ((map_ne_zero (algebraMap K L)).mpr hpn_a)]
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Subalgebra.mem_map.mpr ⟨_, hy_mem, rfl⟩))

/-- `mainOrderNonsplitSubalgebra K L n` is a monogenic order in `L`. -/
theorem isMonogenicOrder_mainOrder_nonsplit (K L : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (hdeg : Module.finrank K L = 2) (n : ℕ) :
    IsMonogenicOrder K (mainOrderNonsplitSubalgebra K L n) := by
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  refine ⟨isOrder_mainOrder_nonsplit K L hdeg n,
    ((algebraMap 𝒪[K] 𝒪[L] (p ^ n) * pb.gen : 𝒪[L]) : L), ?_⟩
  rw [mainOrderNonsplitSubalgebra, mainOrder_eq_adjoin pb hdim hp n, AlgHom.map_adjoin_singleton]
  rfl

/-- For a separable quadratic extension `L/K` of nonarchimedean local fields,
`mainOrderNonsplitSubalgebra K L n` is an étale `𝒪[K]`-order in `L`. -/
theorem isEtaleOrder_mainOrder_nonsplit (K L : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsSeparable K L] (hdeg : Module.finrank K L = 2) (n : ℕ) :
    (mainOrderNonsplitSubalgebra K L n).IsEtaleOrder 𝒪[K] K := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  have : Algebra.Etale K L :=
    { formallyEtale := Algebra.FormallyEtale.of_isSeparable K L
      finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  exact (isOrder_mainOrder_nonsplit K L hdeg n).isEtaleOrder

/-- `mainOrderSplitSubalgebra K n` is an `𝒪[K]`-order in `K × K`. -/
theorem isOrder_mainOrder_split (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) :
    TauCeti.IntegralOrder.IsOrder K (mainOrderSplitSubalgebra K n) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hp0 : (p : K) ^ n ≠ 0 := pow_ne_zero n (fun h ↦ hp.ne_zero (Subtype.ext h))
  rw [TauCeti.IntegralOrder.isOrder_iff]
  refine ⟨?_, eq_top_iff.mpr ?_⟩
  · have : Module.Finite 𝒪[K] (mainOrder K (𝒪[K] × 𝒪[K]) n) :=
      mainOrder_moduleFinite (splitPowerBasis K) (splitPowerBasis_dim K) n
    exact Module.Finite.of_surjective
      ((splitIntegerInclusion K).subalgebraMap (mainOrder K (𝒪[K] × 𝒪[K]) n)).toLinearMap
      (AlgHom.subalgebraMap_surjective _ _)
  · rintro ⟨x₁, x₂⟩ _
    have he1 : (((p : K) ^ n), (0 : K)) ∈ mainOrderSplitSubalgebra K n := by
      refine Subalgebra.mem_map.mpr ⟨algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n) *
        (splitPowerBasis K).gen, ?_, by ext <;> simp⟩
      rw [mainOrder_eq_adjoin (splitPowerBasis K) (splitPowerBasis_dim K) hp n]
      exact Algebra.subset_adjoin rfl
    have he2 : ((1 : K), (1 : K)) ∈ mainOrderSplitSubalgebra K n :=
      Subalgebra.mem_map.mpr ⟨1, (mainOrder K (𝒪[K] × 𝒪[K]) n).one_mem, rfl⟩
    have hdecomp : (x₁, x₂) = ((x₁ - x₂) * ((p : K) ^ n)⁻¹) • (((p : K) ^ n), (0 : K)) +
        x₂ • ((1 : K), (1 : K)) := by
      ext
      · change x₁ = (x₁ - x₂) * ((p : K) ^ n)⁻¹ * (p : K) ^ n + x₂ * 1; field_simp [hp0]; ring
      · simp
    rw [hdecomp]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span he1))
      (Submodule.smul_mem _ _ (Submodule.subset_span he2))

/-- `mainOrderSplitSubalgebra K n` is a monogenic order in `K × K`. -/
theorem isMonogenicOrder_mainOrder_split (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) :
    IsMonogenicOrder K (mainOrderSplitSubalgebra K n) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  refine ⟨isOrder_mainOrder_split K n,
    splitIntegerInclusion K (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (p ^ n) * (splitPowerBasis K).gen), ?_⟩
  rw [mainOrderSplitSubalgebra,
    mainOrder_eq_adjoin (splitPowerBasis K) (splitPowerBasis_dim K) hp n,
    AlgHom.map_adjoin_singleton]

/-- `mainOrderSplitSubalgebra K n` is an étale `𝒪[K]`-order in `K × K`. -/
theorem isEtaleOrder_mainOrder_split (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) :
    (mainOrderSplitSubalgebra K n).IsEtaleOrder 𝒪[K] K :=
  (isOrder_mainOrder_split K n).isEtaleOrder

end MainOrderBridges

/-! ### Part 3: Concrete intended-domain quadratic local-field witnesses over `ℚ_[3]` -/

section TriadicWitnesses

/-- Scoped `Fact (Nat.Prime 3)` instance enabling triadic `ℚ_[3]` carrier signatures. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! #### 3a. Ramified quadratic extension `PadicThreeRamified` (`ℚ_[3](√3)`) -/

/-- The concrete ramified quadratic local-field extension `ℚ_[3](√3)` over `ℚ_[3]`. -/
def PadicThreeRamified : Type := AdjoinRoot (X ^ 2 - C 3 : ℚ_[3][X])

private lemma irreducible_X_sq_sub_three_padicThree : Irreducible (X ^ 2 - C 3 : ℚ_[3][X]) := by
  have h := TauCeti.X_pow_sub_C_irreducible_of_irreducible (R := ℤ_[3]) (K := ℚ_[3])
    PadicInt.irreducible_p two_ne_zero
  rwa [map_natCast, Nat.cast_ofNat] at h

local instance instFactIrreducibleRamifiedPoly :
    Fact (Irreducible (X ^ 2 - C 3 : ℚ_[3][X])) := ⟨irreducible_X_sq_sub_three_padicThree⟩

/-- Field structure on `PadicThreeRamified`. -/
noncomputable instance instFieldPadicThreeRamified : Field PadicThreeRamified :=
  inferInstanceAs (Field (AdjoinRoot (X ^ 2 - C 3 : ℚ_[3][X])))

/-- `ℚ_[3]`-algebra structure on `PadicThreeRamified`. -/
noncomputable instance instAlgebraPadicThreeRamified : Algebra ℚ_[3] PadicThreeRamified :=
  inferInstanceAs (Algebra ℚ_[3] (AdjoinRoot (X ^ 2 - C 3 : ℚ_[3][X])))

private noncomputable def padicThreeRamifiedPowerBasis : PowerBasis ℚ_[3] PadicThreeRamified :=
  AdjoinRoot.powerBasis irreducible_X_sq_sub_three_padicThree.ne_zero

/-- Finite-dimensionality of `PadicThreeRamified` over `ℚ_[3]`. -/
instance instFiniteDimensionalPadicThreeRamified :
    FiniteDimensional ℚ_[3] PadicThreeRamified := padicThreeRamifiedPowerBasis.finite

/-- Characteristic-zero structure on `PadicThreeRamified`. -/
instance instCharZeroPadicThreeRamified : CharZero PadicThreeRamified :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[3] PadicThreeRamified).injective

/-- Canonical extended valuative relation on `PadicThreeRamified`. -/
noncomputable instance instValuativeRelPadicThreeRamified : ValuativeRel PadicThreeRamified :=
  TauCeti.algebraicExtensionValuativeRel ℚ_[3] PadicThreeRamified

/-- Canonical valuation topology on `PadicThreeRamified`. -/
noncomputable instance instTopologicalSpacePadicThreeRamified :
    TopologicalSpace PadicThreeRamified :=
  TauCeti.algebraicExtensionNormedFieldTopology ℚ_[3] PadicThreeRamified

/-- Compatibility of valuations for `PadicThreeRamified / ℚ_[3]`. -/
instance instValuativeExtensionPadicThreeRamified :
    ValuativeExtension ℚ_[3] PadicThreeRamified :=
  TauCeti.algebraicExtension_valuativeExtension ℚ_[3] PadicThreeRamified

/-- `PadicThreeRamified` is a nonarchimedean local field. -/
instance instIsNonarchimedeanLocalFieldPadicThreeRamified :
    IsNonarchimedeanLocalField PadicThreeRamified :=
  TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[3] PadicThreeRamified

/-- The degree `[ℚ_[3](√3) : ℚ_[3]]` equals `2`. -/
@[simp]
theorem finrank_padicThreeRamified : Module.finrank ℚ_[3] PadicThreeRamified = 2 := by
  rw [padicThreeRamifiedPowerBasis.finrank, padicThreeRamifiedPowerBasis,
    AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]

private lemma exists_eisenstein_root_padicThreeRamified :
    ∃ π : 𝒪[PadicThreeRamified],
      ((X ^ 2 - C 3 : 𝒪[ℚ_[3]][X]).map (algebraMap 𝒪[ℚ_[3]] 𝒪[PadicThreeRamified])).IsRoot π ∧
        ℚ_[3]⟮(π : PadicThreeRamified)⟯ = ⊤ := by
  let r : PadicThreeRamified := AdjoinRoot.root (X ^ 2 - C 3 : ℚ_[3][X])
  have hr_sq : r ^ 2 = 3 := (AdjoinRoot.root_X_pow_sub_C_pow 2 (3 : ℚ_[3])).trans (map_ofNat _ 3)
  have hint : IsIntegral 𝒪[ℚ_[3]] r := ⟨X ^ 2 - C 3, by monicity!, by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hr_sq, map_ofNat, sub_self]⟩
  let π : 𝒪[PadicThreeRamified] := ⟨r, (Valuation.Integers.isIntegral_iff_valuation_le_one
    (Valuation.integer.integers (valuation ℚ_[3])) _).1 hint⟩
  have hπ_coe : (π : PadicThreeRamified) = r := rfl
  have hroot : ((X ^ 2 - C 3 : 𝒪[ℚ_[3]][X]).map
      (algebraMap 𝒪[ℚ_[3]] 𝒪[PadicThreeRamified])).IsRoot π := by
    rw [IsRoot.def, eval_map]; apply Subtype.ext
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_ofNat, AddSubgroupClass.coe_sub,
      SubmonoidClass.coe_pow, ZeroMemClass.coe_zero, hπ_coe, hr_sq]
    exact sub_eq_zero.mpr (map_ofNat (Subring.subtype 𝒪[PadicThreeRamified]) 3).symm
  have hf := TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible
    (TauCeti.Padic.irreducible_natCast_self 3) (by decide : 0 < 2)
  exact ⟨π, hroot, TauCeti.adjoin_eq_top_of_eisenstein_of_natDegree_eq_finrank hf
    (by rw [natDegree_X_pow_sub_C, finrank_padicThreeRamified]) hroot⟩

/-- The ramification index `e(ℚ_[3](√3) / ℚ_[3])` equals `2`. -/
@[simp]
theorem ramificationIndex_padicThreeRamified :
    TauCeti.ramificationIndex ℚ_[3] PadicThreeRamified = 2 := by
  obtain ⟨π, hroot, hgen⟩ := exists_eisenstein_root_padicThreeRamified
  simpa using TauCeti.ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top
    (X ^ 2 - C 3 : 𝒪[ℚ_[3]][X]) (TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible
      (TauCeti.Padic.irreducible_natCast_self 3) (by decide : 0 < 2)) π hroot hgen

/-- The inertia degree `f(ℚ_[3](√3) / ℚ_[3])` equals `1`. -/
@[simp]
theorem inertiaDegree_padicThreeRamified :
    TauCeti.inertiaDegree ℚ_[3] PadicThreeRamified = 1 := by
  obtain ⟨π, hroot, hgen⟩ := exists_eisenstein_root_padicThreeRamified
  exact TauCeti.inertiaDegree_eq_one_of_eisenstein_adjoin_eq_top
    (X ^ 2 - C 3 : 𝒪[ℚ_[3]][X]) (TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible
      (TauCeti.Padic.irreducible_natCast_self 3) (by decide : 0 < 2)) π hroot hgen

/-- Concrete unit-subgroup index evaluation `[𝒪[ℚ_[3](√3)]ˣ : 𝒪_nˣ] = 3 ^ n` for all `n : ℕ`. -/
theorem unitSubgroupIndex_padicThreeRamified (n : ℕ) :
    unitSubgroupIndex ℚ_[3] 𝒪[PadicThreeRamified] n = 3 ^ n := by
  rw [unitSubgroupIndex_ramified finrank_padicThreeRamified ramificationIndex_padicThreeRamified n,
    Padic.natCard_residueField]

/-! #### 3b. Unramified quadratic extension `PadicThreeUnramified` (`ℚ_[3](√(-1))`) -/

/-- The concrete unramified quadratic local-field extension `ℚ_[3](√(-1))` over `ℚ_[3]`. -/
def PadicThreeUnramified : Type := AdjoinRoot (X ^ 2 + 1 : ℚ_[3][X])

private lemma irreducible_X_sq_add_one_padicThree : Irreducible (X ^ 2 + 1 : ℚ_[3][X]) := by
  have hdeg : (X ^ 2 + 1 : ℚ_[3][X]).natDegree = 2 := by compute_degree!
  have hmonic : (X ^ 2 + 1 : ℚ_[3][X]).Monic := by monicity!
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr; rw [mem_roots hmonic.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_one] at hr
  have hsq : r ^ 2 = -1 := by linear_combination hr
  have hnorm_sq : ‖r‖ ^ 2 = 1 := by
    rw [← norm_pow, hsq, norm_neg, norm_one]
  have hnorm : ‖r‖ ≤ 1 := by nlinarith [norm_nonneg r]
  let r₀ : ℤ_[3] := ⟨r, hnorm⟩
  have hr₀ : r₀ ^ 2 + 1 = 0 := by
    apply PadicInt.ext
    push_cast
    exact hr
  have hz : (PadicInt.toZMod r₀) ^ 2 + 1 = 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg (PadicInt.toZMod (p := 3)) hr₀
  have hne : ∀ x : ZMod 3, x ^ 2 + 1 ≠ 0 := by decide
  exact hne (PadicInt.toZMod r₀) hz

local instance instFactIrreducibleUnramifiedPoly :
    Fact (Irreducible (X ^ 2 + 1 : ℚ_[3][X])) := ⟨irreducible_X_sq_add_one_padicThree⟩

/-- Field structure on `PadicThreeUnramified`. -/
noncomputable instance instFieldPadicThreeUnramified : Field PadicThreeUnramified :=
  inferInstanceAs (Field (AdjoinRoot (X ^ 2 + 1 : ℚ_[3][X])))

/-- `ℚ_[3]`-algebra structure on `PadicThreeUnramified`. -/
noncomputable instance instAlgebraPadicThreeUnramified : Algebra ℚ_[3] PadicThreeUnramified :=
  inferInstanceAs (Algebra ℚ_[3] (AdjoinRoot (X ^ 2 + 1 : ℚ_[3][X])))

private noncomputable def padicThreeUnramifiedPowerBasis : PowerBasis ℚ_[3] PadicThreeUnramified :=
  AdjoinRoot.powerBasis irreducible_X_sq_add_one_padicThree.ne_zero

/-- Finite-dimensionality of `PadicThreeUnramified` over `ℚ_[3]`. -/
instance instFiniteDimensionalPadicThreeUnramified :
    FiniteDimensional ℚ_[3] PadicThreeUnramified := padicThreeUnramifiedPowerBasis.finite

/-- Characteristic-zero structure on `PadicThreeUnramified`. -/
instance instCharZeroPadicThreeUnramified : CharZero PadicThreeUnramified :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[3] PadicThreeUnramified).injective

/-- Canonical extended valuative relation on `PadicThreeUnramified`. -/
noncomputable instance instValuativeRelPadicThreeUnramified : ValuativeRel PadicThreeUnramified :=
  TauCeti.algebraicExtensionValuativeRel ℚ_[3] PadicThreeUnramified

/-- Canonical valuation topology on `PadicThreeUnramified`. -/
noncomputable instance instTopologicalSpacePadicThreeUnramified :
    TopologicalSpace PadicThreeUnramified :=
  TauCeti.algebraicExtensionNormedFieldTopology ℚ_[3] PadicThreeUnramified

/-- Compatibility of valuations for `PadicThreeUnramified / ℚ_[3]`. -/
instance instValuativeExtensionPadicThreeUnramified :
    ValuativeExtension ℚ_[3] PadicThreeUnramified :=
  TauCeti.algebraicExtension_valuativeExtension ℚ_[3] PadicThreeUnramified

/-- `PadicThreeUnramified` is a nonarchimedean local field. -/
instance instIsNonarchimedeanLocalFieldPadicThreeUnramified :
    IsNonarchimedeanLocalField PadicThreeUnramified :=
  TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[3] PadicThreeUnramified

/-- The degree `[ℚ_[3](√(-1)) : ℚ_[3]]` equals `2`. -/
@[simp]
theorem finrank_padicThreeUnramified : Module.finrank ℚ_[3] PadicThreeUnramified = 2 := by
  rw [padicThreeUnramifiedPowerBasis.finrank, padicThreeUnramifiedPowerBasis,
    AdjoinRoot.powerBasis_dim]; compute_degree!

private lemma isUnramified_padicThreeUnramified :
    TauCeti.IsUnramified ℚ_[3] PadicThreeUnramified := by
  let iRoot : PadicThreeUnramified := AdjoinRoot.root (X ^ 2 + 1 : ℚ_[3][X])
  have hi_sq : iRoot ^ 2 = algebraMap ℚ_[3] PadicThreeUnramified ((-1 : ℚ_[3]ˣ) : ℚ_[3]) := by
    rw [Units.val_neg, Units.val_one, map_neg, map_one]
    have h : AdjoinRoot.root (X ^ 2 + 1 : ℚ_[3][X]) ^ 2 + 1 = 0 := by
      have hr := AdjoinRoot.eval₂_root (X ^ 2 + 1 : ℚ_[3][X])
      rwa [eval₂_add, eval₂_X_pow, eval₂_one] at hr
    exact eq_neg_of_add_eq_zero_left h
  have hnot_dvd : ¬ ringChar 𝓀[ℚ_[3]] ∣ 2 := IsLocalRing.isUnit_natCast_iff_not_dvd.1
    (by exact_mod_cast Padic.isUnit_two_integerRing (p := 3) (by decide))
  have hval : (2 : ℤ) ∣ (TauCeti.normalizedValuation ℚ_[3] (-1 : ℚ_[3]ˣ)).toAdd := by
    rw [Padic.toAdd_normalizedValuation_eq_zero_of_coe_eq (p := 3)
      (a := (-1 : ℚ_[3]ˣ)) (u := (-1 : ℤ_[3]ˣ)) (by simp)]
    exact dvd_zero 2
  exact TauCeti.isUnramified_of_adjoin_eq_top_of_pow_eq hnot_dvd
    (IntermediateField.adjoin_root_eq_top (X ^ 2 + 1 : ℚ_[3][X])) hi_sq hval

/-- The ramification index `e(ℚ_[3](√(-1)) / ℚ_[3])` equals `1`. -/
@[simp]
theorem ramificationIndex_padicThreeUnramified :
    TauCeti.ramificationIndex ℚ_[3] PadicThreeUnramified = 1 :=
  (TauCeti.isUnramified_iff_ramificationIndex_eq_one ℚ_[3] PadicThreeUnramified).mp
    isUnramified_padicThreeUnramified

/-- The inertia degree `f(ℚ_[3](√(-1)) / ℚ_[3])` equals `2`. -/
@[simp]
theorem inertiaDegree_padicThreeUnramified :
    TauCeti.inertiaDegree ℚ_[3] PadicThreeUnramified = 2 := by
  have hef := TauCeti.ramificationIndex_mul_inertiaDegree ℚ_[3] PadicThreeUnramified
  rwa [ramificationIndex_padicThreeUnramified, one_mul, finrank_padicThreeUnramified] at hef

/-- Concrete unit-subgroup index `[𝒪[ℚ_[3](√(-1))]ˣ : 𝒪_nˣ] = 4 * 3 ^ (n - 1)` for `1 ≤ n`. -/
theorem unitSubgroupIndex_padicThreeUnramified {n : ℕ} (hn : 1 ≤ n) :
    unitSubgroupIndex ℚ_[3] 𝒪[PadicThreeUnramified] n = 4 * 3 ^ (n - 1) := by
  rw [unitSubgroupIndex_unramified finrank_padicThreeUnramified
    ramificationIndex_padicThreeUnramified hn, Padic.natCard_residueField]

/-! #### 3c. Split quadratic algebra `𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]` and concrete non-surjectivity witness -/

/-- Concrete unit-subgroup index `[(𝒪[ℚ_[3]] × 𝒪[ℚ_[3]])ˣ : 𝒪_nˣ] = 2 * 3 ^ (n - 1)` for `1 ≤ n`. -/
theorem unitSubgroupIndex_padicThreeSplit {n : ℕ} (hn : 1 ≤ n) :
    unitSubgroupIndex ℚ_[3] (𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]) n = 2 * 3 ^ (n - 1) := by
  rw [unitSubgroupIndex_split ℚ_[3] hn, Padic.natCard_residueField]

/-- Concrete triadic counterexample at `n = 1` to surjectivity of the unscaled formula
`R(v) = p^(2n) δ_Δ`, `R(w) = p^n Δ` on `𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]`. -/
theorem not_surjective_splitDualPaperHom_padicThree :
    ¬ Function.Surjective
      (splitDualPaperHom (splitPowerBasis ℚ_[3]) (splitPowerBasis_dim ℚ_[3])
        (TauCeti.Padic.irreducible_natCast_self 3) 1) :=
  not_surjective_splitDualPaperHom_of_pos (splitPowerBasis ℚ_[3]) (splitPowerBasis_dim ℚ_[3])
    (TauCeti.Padic.irreducible_natCast_self 3) le_rfl

end TriadicWitnesses

end Papers.arxiv_2402_08007
