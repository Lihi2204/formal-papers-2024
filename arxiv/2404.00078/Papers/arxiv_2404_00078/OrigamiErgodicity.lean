module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.Defs
public import Papers.arxiv_2404_00078.SkewErgodicity
public import PaperLib.Dynamics.Ergodic.UniqueErgodicity

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unique Ergodicity and Flow Ergodicity on Connected Origamis

This module establishes unique ergodicity and ergodicity of irrational slope-`α` geodesic flow and
its left-edge return map `origamiEdgeMap O α` on a finite connected origami
`O : Dynamics.Origami Sq`, reducing the edge dynamics to `twoIntervalSkew_no_invariant_set`:

- **Two-interval bridge**: `origamiEdgeMap_eq_twoInterval` and
  `isPretransitive_twoInterval_generators` identify `origamiEdgeMap O α` on `Sq × [0, 1)` with
  `twoIntervalStep 1 β` and cocycle `twoIntervalPerm 1 β g₀ g₁` (`β = Int.fract α`,
  `g₀ = O.σa * O.σb ^ ⌊α⌋.toNat`, `g₁ = O.σa * O.σb ^ (⌊α⌋.toNat + 1)`), and show
  `⟨g₀, g₁⟩ = O.monodromySubgroup`.
- **Invariant probability measures and unique ergodicity**: `origamiEdgeMeasure`,
  `origamiEdgeCircleMeasure`, `measurePreserving_origamiEdgeMap`,
  `isUniquelyErgodic_origamiEdgeMapCircle`, `ergodic_origamiEdgeMap`, and `ergodic_flowWithHoriz`
  establish unique ergodicity and ergodicity of both the discrete edge map and the continuous-time
  flow `flowWithHoriz O (fun c _ ↦ O.σa c) α`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section BridgeAndLeftContinuous

variable {Sq : Type*}

/-- Fractional residue in `(0, 1]` via ceiling: `fractIoc x = x - (⌈x⌉ - 1)`. -/
@[expose]
noncomputable def fractIoc (x : ℝ) : ℝ := x - ((⌈x⌉ - 1 : ℤ) : ℝ)

lemma fractIoc_def (x : ℝ) : fractIoc x = x - ((⌈x⌉ - 1 : ℤ) : ℝ) := rfl

lemma fractIoc_mem_Ioc (x : ℝ) : fractIoc x ∈ Ioc 0 1 := by
  have hlt : ((⌈x⌉ - 1 : ℤ) : ℝ) < x := Int.lt_ceil.mp (by omega)
  dsimp only [fractIoc]; push_cast at hlt ⊢; exact ⟨by linarith, by linarith [Int.le_ceil x]⟩

private lemma coe_sub_intCast (x : ℝ) (k : ℤ) :
    (↑(x - (k : ℝ)) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  rw [sub_eq_add_neg, AddCircle.coe_add, ← Int.cast_neg, ← zsmul_one (-k), AddCircle.coe_zsmul,
    AddCircle.coe_period 1, smul_zero, add_zero]

lemma coe_fractIoc (x : ℝ) : (↑(fractIoc x) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) :=
  coe_sub_intCast x (⌈x⌉ - 1)

private lemma coe_fract (x : ℝ) : (↑(Int.fract x) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) :=
  coe_sub_intCast x ⌊x⌋

lemma fractIoc_eq_fract {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) : fractIoc x = Int.fract x := by
  have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx ⌊x⌋).symm
  have hc : ⌈x⌉ = ⌊x⌋ + 1 := Int.ceil_eq_iff.mpr
    ⟨by push_cast; linarith, by push_cast; linarith [Int.lt_floor_add_one x]⟩
  dsimp only [fractIoc, Int.fract]; rw [hc]; push_cast; ring

/-- Left-continuous version of `origamiEdgeMap O α` on `Sq × (0, 1]`. -/
@[expose]
noncomputable def origamiEdgeMapLeft (O : Dynamics.Origami Sq) (α : ℝ) (p : Sq × ℝ) : Sq × ℝ :=
  (O.σa ((O.σb ^ (⌈p.2 + α⌉ - 1).toNat) p.1), fractIoc (p.2 + α))

lemma origamiEdgeMapLeft_def (O : Dynamics.Origami Sq) (α : ℝ) (p : Sq × ℝ) :
    origamiEdgeMapLeft O α p =
      (O.σa ((O.σb ^ (⌈p.2 + α⌉ - 1).toNat) p.1), fractIoc (p.2 + α)) := rfl

/-- Left-continuous version of `origamiEdgeInv O α` on `Sq × (0, 1]`. -/
@[expose]
noncomputable def origamiEdgeInvLeft (O : Dynamics.Origami Sq) (α : ℝ) (p : Sq × ℝ) : Sq × ℝ :=
  ((O.σb ^ (-(⌈p.2 - α⌉ - 1)).toNat)⁻¹ (O.σa⁻¹ p.1), fractIoc (p.2 - α))

lemma origamiEdgeInvLeft_def (O : Dynamics.Origami Sq) (α : ℝ) (p : Sq × ℝ) :
    origamiEdgeInvLeft O α p =
      ((O.σb ^ (-(⌈p.2 - α⌉ - 1)).toNat)⁻¹ (O.σa⁻¹ p.1), fractIoc (p.2 - α)) := rfl

/-- Circle lift of the right-continuous edge map `origamiEdgeMap O α` to `Sq × AddCircle 1`. -/
@[expose]
noncomputable def origamiEdgeMapCircle (O : Dynamics.Origami Sq) (α : ℝ)
    (p : Sq × AddCircle (1 : ℝ)) : Sq × AddCircle (1 : ℝ) :=
  (O.σa ((O.σb ^ ⌊(AddCircle.equivIco (1 : ℝ) 0 p.2 : ℝ) + α⌋.toNat) p.1),
    (↑α : AddCircle (1 : ℝ)) + p.2)

lemma origamiEdgeMapCircle_def (O : Dynamics.Origami Sq) (α : ℝ)
    (p : Sq × AddCircle (1 : ℝ)) :
    origamiEdgeMapCircle O α p =
      (O.σa ((O.σb ^ ⌊(AddCircle.equivIco (1 : ℝ) 0 p.2 : ℝ) + α⌋.toNat) p.1),
        (↑α : AddCircle (1 : ℝ)) + p.2) := rfl

/-- Circle lift of the left-continuous edge map `origamiEdgeMapLeft O α` to `Sq × AddCircle 1`. -/
@[expose]
noncomputable def origamiEdgeMapCircleLeft (O : Dynamics.Origami Sq) (α : ℝ)
    (p : Sq × AddCircle (1 : ℝ)) : Sq × AddCircle (1 : ℝ) :=
  (O.σa ((O.σb ^ (⌈(AddCircle.equivIoc (1 : ℝ) 0 p.2 : ℝ) + α⌉ - 1).toNat) p.1),
    (↑α : AddCircle (1 : ℝ)) + p.2)

lemma origamiEdgeMapCircleLeft_def (O : Dynamics.Origami Sq) (α : ℝ)
    (p : Sq × AddCircle (1 : ℝ)) :
    origamiEdgeMapCircleLeft O α p =
      (O.σa ((O.σb ^ (⌈(AddCircle.equivIoc (1 : ℝ) 0 p.2 : ℝ) + α⌉ - 1).toNat) p.1),
        (↑α : AddCircle (1 : ℝ)) + p.2) := rfl

/-- Circle lift of the right-continuous inverse edge map `origamiEdgeInv O α`. -/
@[expose]
noncomputable def origamiEdgeInvCircle (O : Dynamics.Origami Sq) (α : ℝ)
    (p : Sq × AddCircle (1 : ℝ)) : Sq × AddCircle (1 : ℝ) :=
  ((O.σb ^ (-⌊(AddCircle.equivIco (1 : ℝ) 0 p.2 : ℝ) - α⌋).toNat)⁻¹ (O.σa⁻¹ p.1),
    p.2 - (↑α : AddCircle (1 : ℝ)))

lemma origamiEdgeInvCircle_def (O : Dynamics.Origami Sq) (α : ℝ)
    (p : Sq × AddCircle (1 : ℝ)) :
    origamiEdgeInvCircle O α p =
      ((O.σb ^ (-⌊(AddCircle.equivIco (1 : ℝ) 0 p.2 : ℝ) - α⌋).toNat)⁻¹ (O.σa⁻¹ p.1),
        p.2 - (↑α : AddCircle (1 : ℝ))) := rfl

/-- Circle lift of the left-continuous inverse edge map `origamiEdgeInvLeft O α`. -/
@[expose]
noncomputable def origamiEdgeInvCircleLeft (O : Dynamics.Origami Sq) (α : ℝ)
    (p : Sq × AddCircle (1 : ℝ)) : Sq × AddCircle (1 : ℝ) :=
  ((O.σb ^ (-(⌈(AddCircle.equivIoc (1 : ℝ) 0 p.2 : ℝ) - α⌉ - 1)).toNat)⁻¹ (O.σa⁻¹ p.1),
    p.2 - (↑α : AddCircle (1 : ℝ)))

lemma origamiEdgeInvCircleLeft_def (O : Dynamics.Origami Sq) (α : ℝ)
    (p : Sq × AddCircle (1 : ℝ)) :
    origamiEdgeInvCircleLeft O α p =
      ((O.σb ^ (-(⌈(AddCircle.equivIoc (1 : ℝ) 0 p.2 : ℝ) - α⌉ - 1)).toNat)⁻¹ (O.σa⁻¹ p.1),
        p.2 - (↑α : AddCircle (1 : ℝ))) := rfl

lemma fract_pos_of_irrational {α : ℝ} (hα : Irrational α) : 0 < Int.fract α := by
  refine lt_of_le_of_ne (Int.fract_nonneg α) fun h ↦ ?_
  have hfl : (⌊α⌋ : ℝ) = α := by linarith [Int.fract_add_floor α]
  exact hα.ne_int ⌊α⌋ hfl.symm

lemma addOrderOf_coe_unitCircle_eq_zero {α : ℝ} (hα : Irrational α) :
    addOrderOf (↑α : AddCircle (1 : ℝ)) = 0 := by
  rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
  intro q hq
  rw [div_one] at hq; exact hα.ne_rat q hq.symm

private lemma alpha_eq_toNat_add_fract {α : ℝ} (hα : 0 ≤ α) :
    α = ((⌊α⌋.toNat : ℤ) : ℝ) + Int.fract α := by
  rw [Int.toNat_of_nonneg (Int.floor_nonneg.mpr hα), Int.fract]; ring

/-- On `Sq × [0, 1)` for `α ≥ 0`, `origamiEdgeMap O α` coincides with the two-interval skew
product `(twoIntervalPerm 1 β g₀ g₁ y c, twoIntervalStep 1 β y)` where `β = Int.fract α`,
`g₀ = O.σa * O.σb ^ ⌊α⌋.toNat`, and `g₁ = O.σa * O.σb ^ (⌊α⌋.toNat + 1)`. -/
theorem origamiEdgeMap_eq_twoInterval (O : Dynamics.Origami Sq) {α : ℝ} (hα : 0 ≤ α)
    {c : Sq} {y : ℝ} (hy : y ∈ Ico 0 1) :
    origamiEdgeMap O α (c, y) =
      (twoIntervalPerm 1 (Int.fract α) (O.σa * O.σb ^ ⌊α⌋.toNat)
          (O.σa * O.σb ^ (⌊α⌋.toNat + 1)) y c,
        twoIntervalStep 1 (Int.fract α) y) := by
  let β := Int.fract α; let k₀ := ⌊α⌋.toNat
  have hsum : y + α = (y + β) + ((k₀ : ℤ) : ℝ) := by rw [alpha_eq_toNat_add_fract hα]; ring
  have hfr : Int.fract (y + α) = Int.fract (y + β) := by rw [hsum, Int.fract_add_intCast]
  have hfl : ⌊y + α⌋ = ⌊y + β⌋ + (k₀ : ℤ) := by rw [hsum, Int.floor_add_intCast]
  by_cases hlt : y < 1 - β
  · have hyb : 0 ≤ y + β ∧ y + β < 1 := ⟨add_nonneg hy.1 (Int.fract_nonneg α), by linarith⟩
    rw [origamiEdgeMap_def, show ⌊y + α⌋.toNat = k₀ by
      rw [hfl, Int.floor_eq_zero_iff.mpr hyb]; omega, hfr, Int.fract_eq_self.mpr hyb,
      twoIntervalPerm_of_lt _ _ hlt, twoIntervalStep_of_lt hlt]; rfl
  · push Not at hlt
    have hfl1 : ⌊y + β⌋ = 1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith, by push_cast; linarith [hy.2, Int.fract_lt_one α]⟩
    rw [origamiEdgeMap_def, show ⌊y + α⌋.toNat = k₀ + 1 by rw [hfl, hfl1]; omega, hfr,
      Int.fract, hfl1, Int.cast_one, twoIntervalPerm_of_le _ _ hlt, twoIntervalStep_of_le hlt]; rfl

/-- On `Sq × [0, 1)` for `α ≥ 0` with `0 < Int.fract α`, `origamiEdgeInv O α` coincides with
the two-interval skew product of length `1 - Int.fract α` and permutations `g₁⁻¹`, `g₀⁻¹`. -/
theorem origamiEdgeInv_eq_twoInterval (O : Dynamics.Origami Sq) {α : ℝ} (hα : 0 ≤ α)
    (hβ0 : 0 < Int.fract α) {c : Sq} {y : ℝ} (hy : y ∈ Ico 0 1) :
    origamiEdgeInv O α (c, y) =
      (twoIntervalPerm 1 (1 - Int.fract α) (O.σa * O.σb ^ (⌊α⌋.toNat + 1))⁻¹
          (O.σa * O.σb ^ ⌊α⌋.toNat)⁻¹ y c,
        twoIntervalStep 1 (1 - Int.fract α) y) := by
  let β := Int.fract α; let k₀ := ⌊α⌋.toNat
  have hsub : y - α = (y - β) + ((-(k₀ : ℤ) : ℤ) : ℝ) := by
    rw [alpha_eq_toNat_add_fract hα]; push_cast; ring
  have hfr : Int.fract (y - α) = Int.fract (y - β) := by rw [hsub, Int.fract_add_intCast]
  have hfl : ⌊y - α⌋ = ⌊y - β⌋ + (-(k₀ : ℤ)) := by rw [hsub, Int.floor_add_intCast]
  by_cases hlt : y < 1 - (1 - β)
  · have hfl1 : ⌊y - β⌋ = -1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith [hy.1, Int.fract_lt_one α], by push_cast; linarith⟩
    rw [origamiEdgeInv_def, show (-⌊y - α⌋).toNat = k₀ + 1 by rw [hfl, hfl1]; omega,
      show Int.fract (y - α) = y + (1 - β) by rw [hfr, Int.fract, hfl1]; push_cast; ring,
      twoIntervalPerm_of_lt _ _ hlt, twoIntervalStep_of_lt hlt]; simp [k₀, Equiv.Perm.mul_apply]
  · push Not at hlt
    have hfl0 : ⌊y - β⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith [hy.2, hβ0]⟩
    rw [origamiEdgeInv_def, show (-⌊y - α⌋).toNat = k₀ by rw [hfl, hfl0]; omega,
      show Int.fract (y - α) = y + (1 - β) - 1 by
        rw [hfr, Int.fract_eq_self.mpr ⟨by linarith, by linarith [hy.2, hβ0]⟩]; ring,
      twoIntervalPerm_of_le _ _ hlt, twoIntervalStep_of_le hlt]; simp [k₀, Equiv.Perm.mul_apply]

/-- For every `k : ℕ`, `O.σa * O.σb ^ k` and `O.σa * O.σb ^ (k + 1)` generate
`O.monodromySubgroup`. -/
theorem closure_twoInterval_generators_eq_monodromySubgroup (O : Dynamics.Origami Sq) (k : ℕ) :
    Subgroup.closure {O.σa * O.σb ^ k, O.σa * O.σb ^ (k + 1)} = O.monodromySubgroup := by
  let g₀ := O.σa * O.σb ^ k; let g₁ := O.σa * O.σb ^ (k + 1)
  have hσb : O.σb ∈ Subgroup.closure {g₀, g₁} :=
    (show O.σb = g₀⁻¹ * g₁ from by simp [g₀, g₁, pow_succ, ← mul_assoc]) ▸ Subgroup.mul_mem _
      (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
  have hσa : O.σa ∈ Subgroup.closure {g₀, g₁} :=
    (show O.σa = g₀ * (O.σb ^ k)⁻¹ from by simp [g₀]) ▸ Subgroup.mul_mem _
      (Subgroup.subset_closure (by simp)) (Subgroup.inv_mem _ (Subgroup.pow_mem _ hσb k))
  refine le_antisymm ?_ ?_ <;>
    [rw [Subgroup.closure_le]; rw [O.monodromySubgroup_def, Subgroup.closure_le]] <;>
    rintro x (rfl | rfl)
  · exact Subgroup.mul_mem _ O.σa_mem_monodromySubgroup
      (Subgroup.pow_mem _ O.σb_mem_monodromySubgroup _)
  · exact Subgroup.mul_mem _ O.σa_mem_monodromySubgroup
      (Subgroup.pow_mem _ O.σb_mem_monodromySubgroup _)
  · exact hσa
  · exact hσb

/-- When `O` is connected, the subgroup generated by `O.σa * O.σb ^ k` and `O.σa * O.σb ^ (k + 1)`
acts pretransitively on `Sq`. -/
theorem isPretransitive_twoInterval_generators (O : Dynamics.Origami Sq)
    (hconn : O.IsConnected) (k : ℕ) :
    MulAction.IsPretransitive (Subgroup.closure {O.σa * O.σb ^ k, O.σa * O.σb ^ (k + 1)}) Sq :=
  (closure_twoInterval_generators_eq_monodromySubgroup O k).symm ▸ hconn.isPretransitive

/-- The inverse generators `(O.σa * O.σb ^ (k + 1))⁻¹` and `(O.σa * O.σb ^ k)⁻¹` also generate
`O.monodromySubgroup`. -/
theorem closure_inv_generators_eq_monodromySubgroup (O : Dynamics.Origami Sq) (k : ℕ) :
    Subgroup.closure {(O.σa * O.σb ^ (k + 1))⁻¹, (O.σa * O.σb ^ k)⁻¹} =
      O.monodromySubgroup := by
  rw [← closure_twoInterval_generators_eq_monodromySubgroup O k]
  refine le_antisymm ?_ ?_ <;> rw [Subgroup.closure_le] <;> rintro x (rfl | rfl) <;>
    [skip; skip; rw [← inv_inv (O.σa * O.σb ^ k)]; rw [← inv_inv (O.σa * O.σb ^ (k + 1))]] <;>
    exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))

/-- When `O` is connected, the inverse generator pair acts pretransitively on `Sq`. -/
theorem isPretransitive_inv_generators (O : Dynamics.Origami Sq)
    (hconn : O.IsConnected) (k : ℕ) :
    MulAction.IsPretransitive
      (Subgroup.closure {(O.σa * O.σb ^ (k + 1))⁻¹, (O.σa * O.σb ^ k)⁻¹}) Sq :=
  (closure_inv_generators_eq_monodromySubgroup O k).symm ▸ hconn.isPretransitive

end BridgeAndLeftContinuous

section CircleBridge

variable {Sq : Type*}

private lemma ae_eq_of_supp_compl {α β : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    (hS : μ Sᶜ = 0) {f g : α → β} (h : ∀ x ∈ S, f x = g x) : f =ᵐ[μ] g :=
  ae_iff.mpr (measure_mono_null (fun x hx ↦ mt (h x) hx) hS)

/-- Canonical measurable projection from `Sq × AddCircle 1` to `Sq × [0, 1) ⊆ Sq × ℝ`. -/
@[expose]
noncomputable def fromCircle (p : Sq × AddCircle (1 : ℝ)) : Sq × ℝ :=
  (p.1, (AddCircle.equivIco (1 : ℝ) 0 p.2 : ℝ))

lemma fromCircle_def (p : Sq × AddCircle (1 : ℝ)) :
    fromCircle p = (p.1, (AddCircle.equivIco (1 : ℝ) 0 p.2 : ℝ)) := rfl

/-- Canonical quotient map from `Sq × ℝ` to `Sq × AddCircle 1`. -/
@[expose]
noncomputable def toCircle (p : Sq × ℝ) : Sq × AddCircle (1 : ℝ) :=
  (p.1, (p.2 : AddCircle (1 : ℝ)))

lemma toCircle_def (p : Sq × ℝ) : toCircle p = (p.1, (p.2 : AddCircle (1 : ℝ))) := rfl

lemma fromCircle_snd_mem_Ico (p : Sq × AddCircle (1 : ℝ)) : (fromCircle p).2 ∈ Ico 0 1 := by
  simpa [fromCircle] using (AddCircle.equivIco (1 : ℝ) 0 p.2).2

@[simp]
lemma toCircle_fromCircle (p : Sq × AddCircle (1 : ℝ)) : toCircle (fromCircle p) = p := by
  ext <;> simp [toCircle, fromCircle]

lemma fromCircle_toCircle_of_mem_Ico {p : Sq × ℝ} (hp : p.2 ∈ Ico 0 1) :
    fromCircle (toCircle p) = p :=
  Prod.ext rfl (AddCircle.equivIco_coe_of_mem (by simpa using hp))

lemma measurable_fromCircle [MeasurableSpace Sq] :
    Measurable (fromCircle : Sq × AddCircle (1 : ℝ) → Sq × ℝ) :=
  measurable_fst.prodMk (measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco 1 0).measurable.comp measurable_snd))

lemma measurable_toCircle [MeasurableSpace Sq] :
    Measurable (toCircle : Sq × ℝ → Sq × AddCircle (1 : ℝ)) :=
  measurable_fst.prodMk (AddCircle.measurable_mk'.comp measurable_snd)

lemma semiconj_fromCircle_origamiEdgeMap (O : Dynamics.Origami Sq) (α : ℝ) :
    Function.Semiconj (fromCircle (Sq := Sq)) (origamiEdgeMapCircle O α)
      (origamiEdgeMap O α) := fun ⟨_, z⟩ ↦ by
  dsimp only [fromCircle, origamiEdgeMapCircle]; rw [origamiEdgeMap_def,
    show (↑α : AddCircle (1 : ℝ)) + z = ↑((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) + α) from by
      rw [AddCircle.coe_add, AddCircle.coe_equivIco, add_comm]]
  exact Prod.ext rfl (by simp only [AddCircle.coe_equivIco_mk_apply, div_one, mul_one])

lemma semiconj_toCircle_origamiEdgeMap_of_mem_Ico (O : Dynamics.Origami Sq) (α : ℝ)
    {p : Sq × ℝ} (hp : p.2 ∈ Ico 0 1) :
    toCircle (origamiEdgeMap O α p) = origamiEdgeMapCircle O α (toCircle p) := by
  dsimp only [toCircle, origamiEdgeMapCircle]; rw [origamiEdgeMap_def,
    AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) (by simpa using hp),
    coe_fract, AddCircle.coe_add, add_comm (↑p.2 : AddCircle (1 : ℝ))]

lemma semiconj_toCircle_origamiEdgeMapLeft_of_mem_Ioc (O : Dynamics.Origami Sq) (α : ℝ)
    {p : Sq × ℝ} (hp : p.2 ∈ Ioc 0 1) :
    toCircle (origamiEdgeMapLeft O α p) = origamiEdgeMapCircleLeft O α (toCircle p) := by
  dsimp only [toCircle, origamiEdgeMapCircleLeft, origamiEdgeMapLeft]
  rw [AddCircle.equivIoc_coe_of_mem (p := (1 : ℝ)) (a := 0) (by simpa using hp),
    coe_fractIoc, AddCircle.coe_add, add_comm (↑p.2 : AddCircle (1 : ℝ))]

lemma semiconj_toCircle_origamiEdgeInv_of_mem_Ico (O : Dynamics.Origami Sq) (α : ℝ)
    {p : Sq × ℝ} (hp : p.2 ∈ Ico 0 1) :
    toCircle (origamiEdgeInv O α p) = origamiEdgeInvCircle O α (toCircle p) := by
  dsimp only [toCircle, origamiEdgeInvCircle]; rw [origamiEdgeInv_def,
    AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) (by simpa using hp),
    coe_fract, AddCircle.coe_sub]

lemma semiconj_toCircle_origamiEdgeInvLeft_of_mem_Ioc (O : Dynamics.Origami Sq) (α : ℝ)
    {p : Sq × ℝ} (hp : p.2 ∈ Ioc 0 1) :
    toCircle (origamiEdgeInvLeft O α p) = origamiEdgeInvCircleLeft O α (toCircle p) := by
  dsimp only [toCircle, origamiEdgeInvCircleLeft, origamiEdgeInvLeft]
  rw [AddCircle.equivIoc_coe_of_mem (p := (1 : ℝ)) (a := 0) (by simpa using hp),
    coe_fractIoc, AddCircle.coe_sub]

lemma haarAddCircle_singleton (z : AddCircle (1 : ℝ)) :
    (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) {z} = 0 := by
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) {z} = 0 := by
    rw [show ({z} : Set (AddCircle (1 : ℝ))) = Metric.closedBall z 0 from by ext; simp,
      AddCircle.volume_closedBall]; simp
  rwa [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at hvol

lemma measurePreserving_equivIco_coe :
    MeasurePreserving (fun z : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ))
      AddCircle.haarAddCircle (volume.restrict (Ico 0 1)) := by
  have h1 := AddCircle.measurePreserving_equivIoc (T := (1 : ℝ)) (a := 0)
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at h1
  have hc := (measurePreserving_subtype_coe measurableSet_Ioc).comp h1
  rw [show volume.restrict (Ioc (0 : ℝ) (0 + 1)) = volume.restrict (Ico (0 : ℝ) 1) from by
    rw [zero_add]; exact Measure.restrict_congr_set Ico_ae_eq_Ioc.symm] at hc
  refine ⟨measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable, ?_⟩
  rw [← hc.map_eq]; exact Measure.map_congr (ae_eq_of_supp_compl
    (S := ({0} : Set (AddCircle (1 : ℝ)))ᶜ) (by rw [compl_compl]; exact haarAddCircle_singleton 0)
    fun _ hz ↦ AddCircle.liftIoc_eq_liftIco_of_ne (f := id) hz).symm

lemma measurePreserving_fract_add (h : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ Int.fract (x + h))
      (volume.restrict (Ico 0 1)) (volume.restrict (Ico 0 1)) := by
  have hm : Measurable (fun x : ℝ ↦ Int.fract (x + h)) :=
    measurable_fract.comp (measurable_id.add_const h)
  have hcomp : (fun x : ℝ ↦ Int.fract (x + h)) ∘
      (fun z : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) =
      (fun z ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) ∘ ((↑h : AddCircle (1 : ℝ)) + ·) := by
    ext z; rw [Function.comp_apply, Function.comp_apply, show (↑h : AddCircle (1 : ℝ)) + z =
      ↑((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) + h) from by
        rw [AddCircle.coe_add, AddCircle.coe_equivIco, add_comm]]
    simp only [AddCircle.coe_equivIco_mk_apply, div_one, mul_one]
  refine ⟨hm, ?_⟩
  rw [← measurePreserving_equivIco_coe.map_eq,
    Measure.map_map hm measurePreserving_equivIco_coe.measurable, hcomp,
    ← Measure.map_map measurePreserving_equivIco_coe.measurable (measurable_const_add _),
    (measurePreserving_add_left AddCircle.haarAddCircle (↑h : AddCircle (1 : ℝ))).map_eq,
    measurePreserving_equivIco_coe.map_eq]

private lemma measurable_nat_indexed {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : ℕ → α → β} (hg : ∀ n : ℕ, Measurable (g n)) {k : α → ℕ} (hk : Measurable k) :
    Measurable (fun a ↦ g (k a) a) := fun s hs ↦ by
  rw [show (fun a ↦ g (k a) a) ⁻¹' s = ⋃ n : ℕ, k ⁻¹' {n} ∩ g n ⁻¹' s from by ext a; simp [eq_comm]]
  exact MeasurableSet.iUnion fun n ↦ (hk (measurableSet_singleton n)).inter (hg n hs)

lemma measurable_origamiEdgeMap [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    [Countable Sq] (O : Dynamics.Origami Sq) (α : ℝ) : Measurable (origamiEdgeMap O α) :=
  (measurable_nat_indexed (g := fun k (p : Sq × ℝ) ↦ O.σa ((O.σb ^ k) p.1))
    (fun k ↦ (measurable_of_countable fun c : Sq ↦ O.σa ((O.σb ^ k) c)).comp measurable_fst)
    ((measurable_of_countable Int.toNat).comp
      (Int.measurable_floor.comp (measurable_snd.add_const α)))).prodMk
    (measurable_fract.comp (measurable_snd.add_const α))

lemma measurable_origamiEdgeMapCircle [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    [Countable Sq] (O : Dynamics.Origami Sq) (α : ℝ) :
    Measurable (origamiEdgeMapCircle O α) :=
  (measurable_fst.comp ((measurable_origamiEdgeMap O α).comp measurable_fromCircle)).prodMk
    (measurable_snd.const_add (↑α : AddCircle (1 : ℝ)))

end CircleBridge

section UniformMeasuresAndPreserving

/-- Uniform probability measure on `Sq × [0, 1)` normalized by `(Fintype.card Sq)⁻¹`. -/
@[expose]
noncomputable def origamiEdgeMeasure (Sq : Type*) [Fintype Sq] [MeasurableSpace Sq] :
    Measure (Sq × ℝ) :=
  ((Fintype.card Sq : ℝ≥0∞)⁻¹) • (Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1)))

lemma origamiEdgeMeasure_def (Sq : Type*) [Fintype Sq] [MeasurableSpace Sq] :
    origamiEdgeMeasure Sq =
      ((Fintype.card Sq : ℝ≥0∞)⁻¹) • (Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1))) := rfl

/-- Uniform probability measure on `Sq × AddCircle 1` normalized by `(Fintype.card Sq)⁻¹`. -/
@[expose]
noncomputable def origamiEdgeCircleMeasure (Sq : Type*) [Fintype Sq] [MeasurableSpace Sq] :
    Measure (Sq × AddCircle (1 : ℝ)) :=
  ((Fintype.card Sq : ℝ≥0∞)⁻¹) • (Measure.count.prod AddCircle.haarAddCircle)

lemma origamiEdgeCircleMeasure_def (Sq : Type*) [Fintype Sq] [MeasurableSpace Sq] :
    origamiEdgeCircleMeasure Sq =
      ((Fintype.card Sq : ℝ≥0∞)⁻¹) • (Measure.count.prod AddCircle.haarAddCircle) := rfl

variable {Sq : Type*} [Fintype Sq]

instance instIsProbabilityMeasureOrigamiEdgeMeasure [Nonempty Sq] [MeasurableSpace Sq] :
    IsProbabilityMeasure (origamiEdgeMeasure Sq) := ⟨by
  rw [origamiEdgeMeasure, smul_apply, smul_eq_mul, ← univ_prod_univ, Measure.prod_prod,
    Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
    Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]⟩

instance instIsProbabilityMeasureOrigamiEdgeCircleMeasure [Nonempty Sq] [MeasurableSpace Sq] :
    IsProbabilityMeasure (origamiEdgeCircleMeasure Sq) := ⟨by
  rw [origamiEdgeCircleMeasure, smul_apply, smul_eq_mul, ← univ_prod_univ, Measure.prod_prod,
    Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, measure_univ, mul_one,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]⟩

lemma measurePreserving_fromCircle [MeasurableSpace Sq] :
    MeasurePreserving (fromCircle (Sq := Sq)) (origamiEdgeCircleMeasure Sq)
      (origamiEdgeMeasure Sq) :=
  ((MeasurePreserving.id Measure.count).prod measurePreserving_equivIco_coe).smul_measure _

lemma measurePreserving_toCircle [MeasurableSpace Sq] :
    MeasurePreserving (toCircle (Sq := Sq)) (origamiEdgeMeasure Sq)
      (origamiEdgeCircleMeasure Sq) :=
  ⟨measurable_toCircle, by
    rw [← (measurePreserving_fromCircle (Sq := Sq)).map_eq,
      Measure.map_map measurable_toCircle measurable_fromCircle,
      show (toCircle (Sq := Sq)) ∘ fromCircle = id from funext toCircle_fromCircle, Measure.map_id]⟩

omit [Fintype Sq] in
private lemma volume_inter_Ico_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {A : Set ℝ}
    (hAm : MeasurableSet A) :
    volume (A ∩ Ico a c) = volume (A ∩ Ico a b) + volume (A ∩ Ico b c) := by
  rw [← Ico_union_Ico_eq_Ico hab hbc, inter_union_distrib_left]
  exact measure_union (Disjoint.mono inter_subset_right inter_subset_right
    (disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2.1)) (hAm.inter measurableSet_Ico)

omit [Fintype Sq] in
private lemma fract_add_eq_twoIntervalStep {β x : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hx : x ∈ Ico 0 1) : Int.fract (x + β) = twoIntervalStep 1 β x := by
  by_cases hlt : x < 1 - β
  · rw [twoIntervalStep_of_lt hlt, Int.fract_eq_self.mpr ⟨add_nonneg hx.1 hβ0, by linarith⟩]
  · have hfl : ⌊x + β⌋ = 1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith [not_lt.mp hlt], by push_cast; linarith [hx.2, hβ1]⟩
    rw [twoIntervalStep_of_le (not_lt.mp hlt), Int.fract, hfl, Int.cast_one]

omit [Fintype Sq] in
/-- `twoIntervalStep 1 β` preserves `volume.restrict (Ico 0 1)` for `0 < β < 1`. -/
theorem measurePreserving_twoIntervalStep {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    MeasurePreserving (twoIntervalStep 1 β) (volume.restrict (Ico 0 1))
      (volume.restrict (Ico 0 1)) := by
  have hm : Measurable (twoIntervalStep 1 β) := Measurable.ite measurableSet_Iio
    (measurable_id.add_const _) ((measurable_id.add_const _).sub_const _)
  refine ⟨hm, ?_⟩; ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs,
    volume_inter_Ico_split (sub_nonneg.mpr hβ1.le) (by linarith) (hm hs),
    volume_inter_Ico_split hβ0.le hβ1.le hs]
  have h1 : (twoIntervalStep 1 β) ⁻¹' s ∩ Ico 0 (1 - β) = (· + β) ⁻¹' (s ∩ Ico β 1) := by
    ext y; simp only [mem_inter_iff, mem_preimage, mem_Ico]
    exact ⟨fun ⟨h, _, hy1⟩ ↦ ⟨(twoIntervalStep_of_lt hy1).symm ▸ h, by linarith, by linarith⟩,
      fun ⟨h, hy⟩ ↦
        ⟨by rw [twoIntervalStep_of_lt (by linarith)]; exact h, by linarith, by linarith⟩⟩
  have h2 : (twoIntervalStep 1 β) ⁻¹' s ∩ Ico (1 - β) 1 = (· + (β - 1)) ⁻¹' (s ∩ Ico 0 β) := by
    ext y; simp only [mem_inter_iff, mem_preimage, mem_Ico]
    exact ⟨fun ⟨h, hy0, _⟩ ↦ ⟨by rw [twoIntervalStep_of_le hy0] at h; simpa [add_sub_assoc] using h,
        by linarith, by linarith⟩, fun ⟨h, hy⟩ ↦
        ⟨by rw [twoIntervalStep_of_le (by linarith)]; simpa [add_sub_assoc] using h,
          by linarith, by linarith⟩⟩
  rw [h1, h2, measure_preimage_add_right, measure_preimage_add_right, add_comm]

omit [Fintype Sq] in
/-- `twoIntervalStep 1 β` is ergodic on `(Ico 0 1, volume.restrict (Ico 0 1))` when `β ∈ (0, 1)`
is irrational. -/
theorem ergodic_twoIntervalStep {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβ : Irrational β) :
    Ergodic (twoIntervalStep 1 β) (volume.restrict (Ico 0 1)) := by
  refine measurePreserving_equivIco_coe.ergodic_of_ergodic_semiconj
    (AddCircle.ergodic_add_left_haarAddCircle.mpr (addOrderOf_coe_unitCircle_eq_zero hβ))
    (measurePreserving_twoIntervalStep hβ0 hβ1).measurable fun z ↦ ?_
  change (AddCircle.equivIco (1 : ℝ) 0 ((↑β : AddCircle (1 : ℝ)) + z) : ℝ) = twoIntervalStep 1 β _
  rw [show (↑β : AddCircle (1 : ℝ)) + z = ↑((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) + β) from by
    rw [AddCircle.coe_add, AddCircle.coe_equivIco, add_comm]]
  simp only [AddCircle.coe_equivIco_mk_apply, div_one, mul_one]
  exact fract_add_eq_twoIntervalStep hβ0.le hβ1 (by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2)

/-- `origamiEdgeMap O α` preserves `origamiEdgeMeasure Sq` for every `α ≥ 0`. -/
theorem measurePreserving_origamiEdgeMap [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (O : Dynamics.Origami Sq) {α : ℝ} (hα : 0 ≤ α) :
    MeasurePreserving (origamiEdgeMap O α) (origamiEdgeMeasure Sq) (origamiEdgeMeasure Sq) := by
  have hm := measurable_origamiEdgeMap O α; refine ⟨hm, ?_⟩; ext E hEm
  rw [Measure.map_apply hm hEm]; simp only [origamiEdgeMeasure, smul_apply, smul_eq_mul]; congr 1
  rw [Measure.prod_apply (hm hEm), Measure.prod_apply hEm, lintegral_count, lintegral_count,
    tsum_fintype, tsum_fintype]
  let β := Int.fract α; let k₀ := ⌊α⌋.toNat
  have hβ0 : 0 ≤ β := Int.fract_nonneg α; have hβ1 : β < 1 := Int.fract_lt_one α
  have hpiece (a b t : ℝ) (σ : Equiv.Perm Sq)
      (hp : ∀ c y, y ∈ Ico a b → origamiEdgeMap O α (c, y) = (σ c, y + t)) :
      ∑ c : Sq, volume (Prod.mk c ⁻¹' ((origamiEdgeMap O α) ⁻¹' E) ∩ Ico a b) =
        ∑ c : Sq, volume (Prod.mk c ⁻¹' E ∩ Ico (a + t) (b + t)) := by
    have h1 (c : Sq) : Prod.mk c ⁻¹' ((origamiEdgeMap O α) ⁻¹' E) ∩ Ico a b =
        (· + t) ⁻¹' (Prod.mk (σ c) ⁻¹' E ∩ Ico (a + t) (b + t)) := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_Ico]
      exact ⟨fun ⟨hE, hy⟩ ↦ ⟨(hp c y hy ▸ hE : _ ∈ E), by linarith [hy.1], by linarith [hy.2]⟩,
        fun ⟨hE, hy⟩ ↦ ⟨(by
          rw [hp c y ⟨by linarith [hy.1], by linarith [hy.2]⟩]
          exact hE), by linarith [hy.1], by linarith [hy.2]⟩⟩
    simp_rw [h1, measure_preimage_add_right]; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
  simp_rw [Measure.restrict_apply (measurable_prodMk_left (hm hEm)),
    Measure.restrict_apply (measurable_prodMk_left hEm),
    fun c ↦ volume_inter_Ico_split (sub_nonneg.mpr hβ1.le) (sub_le_self 1 hβ0)
      (measurable_prodMk_left (x := c) (hm hEm)),
    fun c ↦ volume_inter_Ico_split hβ0 hβ1.le (measurable_prodMk_left (x := c) hEm),
    Finset.sum_add_distrib, hpiece 0 (1 - β) β (O.σa * O.σb ^ k₀) (fun c y hy ↦ by
      rw [origamiEdgeMap_eq_twoInterval O hα ⟨hy.1, by linarith [hy.2, hβ0]⟩,
        twoIntervalPerm_of_lt _ _ hy.2, twoIntervalStep_of_lt hy.2]),
    hpiece (1 - β) 1 (β - 1) (O.σa * O.σb ^ (k₀ + 1)) (fun c y hy ↦ by
      rw [origamiEdgeMap_eq_twoInterval O hα ⟨by linarith [hy.1, hβ1], hy.2⟩,
        twoIntervalPerm_of_le _ _ hy.1, twoIntervalStep_of_le hy.1, add_sub_assoc])]
  norm_num [add_comm]

/-- `origamiEdgeMapCircle O α` preserves `origamiEdgeCircleMeasure Sq` for every `α ≥ 0`. -/
theorem measurePreserving_origamiEdgeMapCircle [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (O : Dynamics.Origami Sq) {α : ℝ} (hα : 0 ≤ α) :
    MeasurePreserving (origamiEdgeMapCircle O α) (origamiEdgeCircleMeasure Sq)
      (origamiEdgeCircleMeasure Sq) := by
  have hm := measurable_origamiEdgeMapCircle O α
  have hsupp : origamiEdgeMeasure Sq (univ ×ˢ Ico (0 : ℝ) 1 : Set (Sq × ℝ))ᶜ = 0 := by
    rw [show (univ ×ˢ Ico (0 : ℝ) 1 : Set (Sq × ℝ))ᶜ = univ ×ˢ (Ico (0 : ℝ) 1)ᶜ from by
      ext ⟨_, _⟩; simp, origamiEdgeMeasure, smul_apply, smul_eq_mul, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty, mul_zero,
      mul_zero]
  have hae : (toCircle (Sq := Sq)) ∘ origamiEdgeMap O α =ᵐ[origamiEdgeMeasure Sq]
      origamiEdgeMapCircle O α ∘ toCircle := ae_eq_of_supp_compl hsupp fun _ hp ↦
    semiconj_toCircle_origamiEdgeMap_of_mem_Ico O α hp.2
  refine ⟨hm, ?_⟩; nth_rw 1 [← measurePreserving_toCircle.map_eq]
  rw [Measure.map_map hm measurable_toCircle, ← Measure.map_congr hae,
    ← Measure.map_map measurable_toCircle (measurable_origamiEdgeMap O α),
    (measurePreserving_origamiEdgeMap O hα).map_eq, measurePreserving_toCircle.map_eq]

end UniformMeasuresAndPreserving

section UniqueErgodicityAndErgodicity

variable {Sq : Type*}

private lemma measurableSet_finset_eq [Fintype Sq] {P : Sq → ℝ → Prop}
    [∀ c y, Decidable (P c y)] (hPm : ∀ c : Sq, MeasurableSet { y | P c y }) (S : Finset Sq) :
    MeasurableSet { y | Finset.univ.filter (fun c ↦ P c y) = S } := by
  rw [show { y | Finset.univ.filter (fun c ↦ P c y) = S } =
      (⋂ c ∈ S, { y | P c y }) ∩ (⋂ (c : Sq) (_ : c ∉ S), { y | ¬ P c y }) from by
    ext y; simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun c hc ↦ (h c).mpr hc, fun c hc hp ↦ hc ((h c).mp hp)⟩,
      fun ⟨h1, h2⟩ c ↦ ⟨fun hp ↦ by_contra fun hc ↦ h2 c hc hp, h1 c⟩⟩]
  exact (MeasurableSet.biInter (Finset.countable_toSet _) fun c _ ↦ hPm c).inter
    (MeasurableSet.iInter fun c ↦ MeasurableSet.iInter fun _ ↦ (hPm c).compl)

/-- Dichotomy for measurable `Finset Sq`-valued invariants of the two-interval skew product: almost
everywhere `∅` or almost everywhere `Finset.univ`. -/
theorem twoIntervalSkew_ae_empty_or_univ [Fintype Sq] [DecidableEq Sq]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβ : Irrational β) (g₀ g₁ : Equiv.Perm Sq)
    (htrans : MulAction.IsPretransitive (Subgroup.closure {g₀, g₁}) Sq)
    {E : ℝ → Finset Sq} (hEm : ∀ S : Finset Sq, MeasurableSet { y | E y = S })
    (heq : ∀ᵐ y ∂(volume.restrict (Ico 0 1)),
      E (twoIntervalStep 1 β y) = (E y).image (twoIntervalPerm 1 β g₀ g₁ y)) :
    (∀ᵐ y ∂(volume.restrict (Ico 0 1)), E y = ∅) ∨
      (∀ᵐ y ∂(volume.restrict (Ico 0 1)), E y = Finset.univ) := by
  let A (k : ℕ) : Set ℝ := { y | (E y).card = k }
  have hAm k : MeasurableSet (A k) := by
    rw [show A k = ⋃ S ∈ Finset.univ.filter (fun S : Finset Sq ↦ S.card = k), { y | E y = S }
      from by ext y; simp [A]]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun S _ ↦ hEm S
  obtain ⟨n, hn_mem, hn_ne⟩ : ∃ n ∈ Finset.range (Fintype.card Sq + 1),
      (volume.restrict (Ico (0 : ℝ) 1)) (A n) ≠ 0 := by
    by_contra! hall
    have hle := (measure_mono (fun y _ ↦ mem_biUnion (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_univ (E y)))) rfl : (univ : Set ℝ) ⊆ _)).trans_eq
      ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr hall)
    rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at hle
    exact one_ne_zero (le_antisymm hle zero_le)
  have h01 := (ergodic_twoIntervalStep hβ0 hβ1 hβ).measure_self_or_compl_eq_zero
    (hAm n).nullMeasurableSet (heq.mono fun y hy ↦ by
      simp [A, hy, Finset.card_image_of_injective _ (twoIntervalPerm 1 β g₀ g₁ y).injective])
  have hcard : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)), (E y).card = n :=
    ae_iff.mpr (h01.resolve_left hn_ne)
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Or.inl (hcard.mono fun _ hy ↦ Finset.card_eq_zero.mp hy)
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_mem)) with rfl | hn_lt
    · exact Or.inr (hcard.mono fun _ hy ↦ Finset.eq_univ_of_card _ hy)
    · exact False.elim (twoIntervalSkew_no_invariant_set hβ0 hβ1 hβ g₀ g₁ htrans hEm
        (hcard.mono fun _ hy ↦ ⟨hy ▸ Nat.pos_of_ne_zero hn0, hy ▸ hn_lt⟩) heq)

private lemma exists_rat_between_ennreal {a b : ℝ≥0∞} (hab : a < b) :
    ∃ q : ℚ, 0 ≤ q ∧ a ≤ ENNReal.ofReal q ∧ ENNReal.ofReal q < b := by
  rcases eq_or_ne a 0 with rfl | ha0; · exact ⟨0, le_rfl, by simp, by simpa using hab⟩
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 hab.ne_top
  by_cases hb_top : b = ⊤
  · obtain ⟨q, hq⟩ := exists_rat_gt a.toReal
    exact ⟨q, by exact_mod_cast (ha_pos.trans hq).le,
      (ENNReal.ofReal_toReal hab.ne_top).symm ▸ ENNReal.ofReal_le_ofReal hq.le,
      hb_top ▸ ENNReal.ofReal_lt_top⟩
  · obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (ENNReal.toReal_strict_mono hb_top hab)
    exact ⟨q, by exact_mod_cast (ha_pos.trans hqa).le,
      (ENNReal.ofReal_toReal hab.ne_top).symm ▸ ENNReal.ofReal_le_ofReal hqa.le,
      (ENNReal.ofReal_toReal hb_top).symm ▸
        (ENNReal.ofReal_lt_ofReal_iff (ha_pos.trans (hqa.trans hqb))).mpr hqb⟩

private lemma rnDeriv_twoInterval_piece
    (O : Dynamics.Origami Sq) {α : ℝ} (hα : 0 ≤ α) (μ_c : Sq → Measure ℝ)
    (ρ : Sq → ℝ → ℝ≥0∞) (hρ_meas : ∀ c : Sq, Measurable (ρ c))
    (hρ_dens : ∀ c : Sq, (volume.restrict (Ico (0 : ℝ) 1)).withDensity (ρ c) = μ_c c)
    (h_pull : ∀ {c : Sq} {σ : Equiv.Perm Sq} {B A₀ : Set ℝ}, MeasurableSet B → MeasurableSet A₀ →
      ((origamiEdgeMap O α) ⁻¹' ({σ c} ×ˢ B)) ∩ (univ ×ˢ Ico 0 1) = {c} ×ˢ A₀ →
      μ_c (σ c) B = μ_c c A₀)
    {a b t : ℝ} (hab : Ico a b ⊆ Ico 0 1) (ht : (· + t) '' Ico a b ⊆ Ico 0 1) (σ : Equiv.Perm Sq)
    (h_piece : ∀ {y : ℝ}, y ∈ Ico a b →
      twoIntervalPerm 1 (Int.fract α) (O.σa * O.σb ^ ⌊α⌋.toNat)
          (O.σa * O.σb ^ (⌊α⌋.toNat + 1)) y = σ ∧ twoIntervalStep 1 (Int.fract α) y = y + t)
    (h_out : ∀ {y : ℝ}, y ∈ Ico 0 1 → y ∉ Ico a b →
      twoIntervalStep 1 (Int.fract α) y ∉ (· + t) '' Ico a b) (c : Sq) :
    ∀ᵐ y ∂(volume.restrict (Ico a b)), ρ (σ c) (y + t) = ρ c y := by
  have : IsFiniteMeasure (volume.restrict (Ico a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    ((hρ_meas (σ c)).comp (measurable_id.add_const _)).aemeasurable
    (hρ_meas c).aemeasurable fun A hAm _ ↦ ?_
  let A₀ := A ∩ Ico a b; let B := (· + t) '' A₀
  have hA₀m : MeasurableSet A₀ := hAm.inter measurableSet_Ico
  have hBm : MeasurableSet B :=
    (MeasurableEquiv.addRight t).measurableEmbedding.measurableSet_image.mpr hA₀m
  have hsetL : ∫⁻ y' in B, ρ (σ c) y' ∂volume = ∫⁻ y in A₀, ρ (σ c) (y + t) ∂volume := by
    rw [← lintegral_indicator hBm, ← lintegral_indicator hA₀m,
      ← (measurePreserving_add_right volume t).lintegral_comp_emb
        (MeasurableEquiv.addRight t).measurableEmbedding]
    exact lintegral_congr fun y ↦ by by_cases hy : y ∈ A₀ <;> simp [B, hy]
  have hres {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Ico 0 1) :
      volume.restrict S = (volume.restrict (Ico (0 : ℝ) 1)).restrict S := by
    rw [Measure.restrict_restrict hSm, inter_eq_left.mpr hS]
  rw [Measure.restrict_restrict hAm]
  change ∫⁻ y in A₀, ρ (σ c) (y + t) ∂volume = ∫⁻ y in A₀, ρ c y ∂volume
  rw [← hsetL, hres hBm ((image_mono inter_subset_right).trans ht),
    hres hA₀m (inter_subset_right.trans hab), ← withDensity_apply _ hBm,
    ← withDensity_apply _ hA₀m, hρ_dens (σ c), hρ_dens c]
  refine h_pull hBm hA₀m ?_
  ext ⟨c', y⟩; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff, mem_univ,
    true_and]
  refine ⟨fun ⟨⟨hc', hyB⟩, hyI⟩ ↦ ?_, fun ⟨rfl, hyA, hya⟩ ↦ ?_⟩
  · rw [origamiEdgeMap_eq_twoInterval O hα hyI] at hc' hyB
    have hya : y ∈ Ico a b := by_contra fun hna ↦ h_out hyI hna (image_mono inter_subset_right hyB)
    obtain ⟨hp, hs⟩ := h_piece hya; rw [hp, hs] at hc' hyB
    exact ⟨σ.injective hc', ((add_left_injective t).preimage_image A₀ ▸ hyB : y ∈ A₀).1, hya⟩
  · obtain ⟨hp, hs⟩ := h_piece hya; rw [origamiEdgeMap_eq_twoInterval O hα (hab hya), hp, hs]
    exact ⟨⟨rfl, ⟨y, ⟨hyA, hya⟩, rfl⟩⟩, hab hya⟩

private lemma rnDeriv_twoInterval_inv [Countable Sq]
    (O : Dynamics.Origami Sq) {α : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 < Int.fract α)
    (hβ1 : Int.fract α < 1) (μ_c : Sq → Measure ℝ) (ρ : Sq → ℝ → ℝ≥0∞)
    (hρ_meas : ∀ c : Sq, Measurable (ρ c))
    (hρ_dens : ∀ c : Sq, (volume.restrict (Ico (0 : ℝ) 1)).withDensity (ρ c) = μ_c c)
    (h_pull : ∀ {c : Sq} {σ : Equiv.Perm Sq} {B A₀ : Set ℝ}, MeasurableSet B → MeasurableSet A₀ →
      ((origamiEdgeMap O α) ⁻¹' ({σ c} ×ˢ B)) ∩ (univ ×ˢ Ico 0 1) = {c} ×ˢ A₀ →
      μ_c (σ c) B = μ_c c A₀) :
    ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)), ∀ c : Sq,
      ρ (twoIntervalPerm 1 (Int.fract α) (O.σa * O.σb ^ ⌊α⌋.toNat)
          (O.σa * O.σb ^ (⌊α⌋.toNat + 1)) y c)
        (twoIntervalStep 1 (Int.fract α) y) = ρ c y := by
  let β := Int.fract α; let g₀ := O.σa * O.σb ^ ⌊α⌋.toNat; let g₁ := O.σa * O.σb ^ (⌊α⌋.toNat + 1)
  have hL := rnDeriv_twoInterval_piece O hα0 μ_c ρ hρ_meas hρ_dens h_pull
    (a := 0) (b := 1 - β) (t := β) (fun _ hy ↦ ⟨hy.1, by linarith [hy.2, hβ0]⟩)
    (by rw [image_add_Ico]; exact fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) g₀
    (fun hy ↦ ⟨twoIntervalPerm_of_lt g₀ g₁ hy.2, twoIntervalStep_of_lt hy.2⟩)
    fun {y} hy hna ⟨x, hx, hxe⟩ ↦ by
      rw [twoIntervalStep_of_le (not_lt.mp fun hlt ↦ hna ⟨hy.1, hlt⟩)] at hxe; linarith [hx.1, hy.2]
  have hR := rnDeriv_twoInterval_piece O hα0 μ_c ρ hρ_meas hρ_dens h_pull
    (a := 1 - β) (b := 1) (t := β - 1) (fun _ hy ↦ ⟨by linarith [hy.1, hβ1], hy.2⟩)
    (by rw [image_add_Ico]; exact fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) g₁
    (fun hy ↦ ⟨twoIntervalPerm_of_le g₀ g₁ hy.1, by rw [twoIntervalStep_of_le hy.1, add_sub_assoc]⟩)
    fun {y} hy hna ⟨x, hx, hxe⟩ ↦ by
      rw [twoIntervalStep_of_lt (lt_of_not_ge fun hge ↦ hna ⟨hge, hy.2⟩)] at hxe
      linarith [hx.2, hy.1]
  refine ae_all_iff.mpr fun c ↦ ?_
  rw [← Ico_union_Ico_eq_Ico (sub_nonneg.mpr hβ1.le) (by linarith), ae_restrict_union_iff]
  exact ⟨(ae_restrict_mem measurableSet_Ico |>.and (hL c)).mono fun y ⟨hy, heq⟩ ↦ by
    rw [twoIntervalPerm_of_lt g₀ g₁ hy.2, twoIntervalStep_of_lt hy.2]; exact heq,
    (ae_restrict_mem measurableSet_Ico |>.and (hR c)).mono fun y ⟨hy, heq⟩ ↦ by
    rw [twoIntervalPerm_of_le g₀ g₁ hy.1, twoIntervalStep_of_le hy.1, add_sub_assoc]; exact heq⟩

private lemma ae_const_of_level_dichotomy [Fintype Sq] [Nonempty Sq]
    {μ : Measure ℝ} {ρ : Sq → ℝ → ℝ≥0∞} (hρ_sum : (fun y ↦ ∑ c : Sq, ρ c y) =ᵐ[μ] 1)
    (h_level : ∀ q : ℚ, 0 ≤ q → (∀ᵐ y ∂μ, ∀ c : Sq, ρ c y ≤ ENNReal.ofReal q) ∨
      (∀ᵐ y ∂μ, ∀ c : Sq, ENNReal.ofReal q < ρ c y)) :
    ∀ c : Sq, ρ c =ᵐ[μ] fun _ ↦ (Fintype.card Sq : ℝ≥0∞)⁻¹ := by
  have hlt_null (c₁ c₂ : Sq) : μ { y | ρ c₁ y < ρ c₂ y } = 0 := by
    refine measure_mono_null (fun y hy ↦ by
      obtain ⟨q, hq0, h1, h2⟩ := exists_rat_between_ennreal hy
      exact mem_iUnion.mpr ⟨⟨q, hq0⟩, h1, h2⟩ : { y | ρ c₁ y < ρ c₂ y } ⊆
        ⋃ q : { q : ℚ // 0 ≤ q }, { y | ρ c₁ y ≤ ENNReal.ofReal q.1 ∧ ENNReal.ofReal q.1 < ρ c₂ y })
      (measure_iUnion_null fun ⟨q, hq0⟩ ↦ ?_)
    rcases h_level q hq0 with hle | hgt
    · exact measure_mono_null (fun _ hy ↦ not_le.mpr hy.2) (ae_iff.mp (hle.mono fun _ h ↦ h c₂))
    · exact measure_mono_null (fun _ hy ↦ not_lt.mpr hy.1) (ae_iff.mp (hgt.mono fun _ h ↦ h c₁))
  have hρ_eq (c₁ c₂ : Sq) : ρ c₁ =ᵐ[μ] ρ c₂ := ae_iff.mpr (measure_mono_null
    (fun _ hy ↦ lt_or_gt_of_ne hy) (measure_union_null (hlt_null c₁ c₂) (hlt_null c₂ c₁)))
  intro c; filter_upwards [hρ_sum, ae_all_iff.mpr fun c' ↦ hρ_eq c' c] with y hy1 hy2
  dsimp only [Pi.one_apply] at hy1
  rw [← one_mul (Fintype.card Sq : ℝ≥0∞)⁻¹, ← hy1]
  simp_rw [hy2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm _ (ρ c y), mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]

private lemma eq_origamiEdgeMeasure_of_snd [Fintype Sq] [Nonempty Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (O : Dynamics.Origami Sq) (hconn : O.IsConnected)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) {μ : Measure (Sq × ℝ)}
    (hμ_mp : MeasurePreserving (origamiEdgeMap O α) μ μ)
    (hμ_snd : μ.map Prod.snd = volume.restrict (Ico (0 : ℝ) 1)) :
    μ = origamiEdgeMeasure Sq := by
  classical
  let μI : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ico]⟩
  let μ_c (c : Sq) : Measure ℝ := (μ.restrict ({c} ×ˢ univ)).map Prod.snd
  have hμ_c_apply c {B : Set ℝ} (hBm : MeasurableSet B) : μ_c c B = μ ({c} ×ˢ B) := by
    rw [Measure.map_apply measurable_snd hBm,
      Measure.restrict_apply' ((measurableSet_singleton c).prod MeasurableSet.univ)]
    congr 1; ext ⟨_, _⟩; simp [and_comm]
  have hμ_c_le c : μ_c c ≤ μI := Measure.le_iff.mpr fun B hBm ↦ by
    rw [hμ_c_apply c hBm]; change μ ({c} ×ˢ B) ≤ (volume.restrict (Ico (0 : ℝ) 1)) B
    rw [← hμ_snd, Measure.map_apply measurable_snd hBm]; exact measure_mono fun _ hy ↦ hy.2
  have hdisj (T : Sq → Set ℝ) : (↑(Finset.univ : Finset Sq) : Set Sq).PairwiseDisjoint
      fun c ↦ {c} ×ˢ T c := fun _ _ _ _ hne ↦
    disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  let ρ (c : Sq) : ℝ → ℝ≥0∞ := (μ_c c).rnDeriv μI
  have hρ_meas c : Measurable (ρ c) := Measure.measurable_rnDeriv _ _
  have hρ_dens c : μI.withDensity (ρ c) = μ_c c :=
    have : IsFiniteMeasure (μ_c c) := isFiniteMeasure_of_le μI (hμ_c_le c)
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (hμ_c_le c))
  have hρ_sum : (fun y ↦ ∑ c : Sq, ρ c y) =ᵐ[μI] 1 :=
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (μ := μI)
      (Finset.measurable_sum _ fun c _ ↦ hρ_meas c).aemeasurable measurable_const.aemeasurable
      fun B hBm _ ↦ by
        rw [lintegral_finsetSum _ fun c _ ↦ hρ_meas c]; simp only [Pi.one_apply, setLIntegral_const,
          one_mul]; simp_rw [← withDensity_apply _ hBm, hρ_dens, hμ_c_apply _ hBm]
        rw [← measure_biUnion_finset (hdisj fun _ ↦ B) fun c _ ↦
            (measurableSet_singleton c).prod hBm,
          show (⋃ c ∈ (Finset.univ : Finset Sq), {c} ×ˢ B) = Prod.snd ⁻¹' B from by
            ext ⟨_, _⟩; simp,
          ← Measure.map_apply measurable_snd hBm, hμ_snd]
  have hμ_supp : μ (univ ×ˢ Ico (0 : ℝ) 1 : Set (Sq × ℝ))ᶜ = 0 := by
    rw [show (univ ×ˢ Ico (0 : ℝ) 1 : Set (Sq × ℝ))ᶜ = Prod.snd ⁻¹' (Ico (0 : ℝ) 1)ᶜ from by
      ext ⟨_, _⟩; simp, ← Measure.map_apply measurable_snd measurableSet_Ico.compl, hμ_snd,
      Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty]
  have h_pull {c : Sq} {σ : Equiv.Perm Sq} {B A₀ : Set ℝ} (hBm : MeasurableSet B)
      (hA₀m : MeasurableSet A₀)
      (hpre : ((origamiEdgeMap O α) ⁻¹' ({σ c} ×ˢ B)) ∩ (univ ×ˢ Ico 0 1) = {c} ×ˢ A₀) :
      μ_c (σ c) B = μ_c c A₀ := by
    rw [hμ_c_apply (σ c) hBm, hμ_c_apply c hA₀m, ← hμ_mp.measure_preimage
      ((measurableSet_singleton (σ c)).prod hBm).nullMeasurableSet, ← measure_inter_add_sdiff
      ((origamiEdgeMap O α) ⁻¹' ({σ c} ×ˢ B)) (MeasurableSet.univ.prod measurableSet_Ico),
      Set.sdiff_eq, hpre, measure_mono_null inter_subset_right hμ_supp, add_zero]
  let β := Int.fract α; let k₀ := ⌊α⌋.toNat
  let g₀ := O.σa * O.σb ^ k₀; let g₁ := O.σa * O.σb ^ (k₀ + 1)
  have hβ0 : 0 < β := fract_pos_of_irrational hα; have hβ1 : β < 1 := Int.fract_lt_one α
  have hρ_inv := rnDeriv_twoInterval_inv O hα0.le hβ0 hβ1 μ_c ρ hρ_meas hρ_dens h_pull
  have hρ_const := ae_const_of_level_dichotomy hρ_sum fun q _ ↦ by
    let E (y : ℝ) : Finset Sq := Finset.univ.filter fun c ↦ ENNReal.ofReal q < ρ c y
    have hE_eq : ∀ᵐ y ∂(volume.restrict (Ico 0 1)),
        E (twoIntervalStep 1 β y) = (E y).image (twoIntervalPerm 1 β g₀ g₁ y) := by
      filter_upwards [hρ_inv] with y hy; ext c'
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hlt ↦ ⟨(twoIntervalPerm 1 β g₀ g₁ y).symm c', ?_, Equiv.apply_symm_apply _ _⟩,
        fun ⟨c, hc, hce⟩ ↦ by rwa [← hce, hy c]⟩
      have hy' := hy ((twoIntervalPerm 1 β g₀ g₁ y).symm c'); rw [Equiv.apply_symm_apply] at hy'
      rwa [← hy']
    rcases twoIntervalSkew_ae_empty_or_univ hβ0 hβ1 (hα.sub_intCast ⌊α⌋) g₀ g₁
        (isPretransitive_twoInterval_generators O hconn k₀) (E := E)
        (measurableSet_finset_eq (P := fun c y ↦ ENNReal.ofReal q < ρ c y)
          fun c ↦ measurableSet_Ioi.preimage (hρ_meas c)) hE_eq with h | h
    · exact Or.inl (h.mono fun y hy c ↦ le_of_not_gt fun hlt ↦
        Finset.notMem_empty c (hy ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    · exact Or.inr (h.mono fun y hy c ↦ (Finset.mem_filter.mp (hy ▸ Finset.mem_univ c : c ∈ E y)).2)
  ext E hEm
  nth_rw 1 [show E = ⋃ c ∈ (Finset.univ : Finset Sq), {c} ×ˢ (Prod.mk c ⁻¹' E) from by
    ext ⟨_, _⟩; simp]
  rw [measure_biUnion_finset (hdisj fun c ↦ Prod.mk c ⁻¹' E)
    fun c _ ↦ (measurableSet_singleton c).prod (measurable_prodMk_left hEm)]
  simp_rw [Finset.sum_congr rfl fun c _ ↦ (show μ ({c} ×ˢ (Prod.mk c ⁻¹' E)) =
      ((Fintype.card Sq : ℝ≥0∞)⁻¹) * μI (Prod.mk c ⁻¹' E) by
    rw [← hμ_c_apply c (measurable_prodMk_left hEm), ← hρ_dens c,
      withDensity_congr_ae (hρ_const c), withDensity_const, smul_apply, smul_eq_mul]),
    ← Finset.mul_sum, origamiEdgeMeasure, smul_apply, smul_eq_mul, Measure.prod_apply hEm,
    lintegral_count, tsum_fintype]; rfl

/-- **Unique ergodicity of `origamiEdgeMapCircle`**: for any finite connected origami `O` and
irrational `α > 0`, `origamiEdgeCircleMeasure Sq` is the unique invariant Borel probability
measure of `origamiEdgeMapCircle O α` on `Sq × AddCircle 1`. -/
theorem isUniquelyErgodic_origamiEdgeMapCircle [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (O : Dynamics.Origami Sq) (hconn : O.IsConnected)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    IsUniquelyErgodic (origamiEdgeMapCircle O α) := by
  let : Fintype Sq := Fintype.ofFinite Sq; have : Nonempty Sq := hconn.nonempty
  refine ⟨origamiEdgeCircleMeasure Sq,
    ⟨measurePreserving_origamiEdgeMapCircle O hα0.le, inferInstance⟩, ?_⟩
  rintro ν ⟨hν_mp, hν_prob⟩; have : IsProbabilityMeasure ν := hν_prob
  have hue := AddCircle.isUniquelyErgodic_add_left_iff.mpr (addOrderOf_coe_unitCircle_eq_zero hα)
  have h_snd : ν.map Prod.snd = AddCircle.haarAddCircle := by
    have hrot := (⟨measurable_snd, rfl⟩ : MeasurePreserving Prod.snd ν _).of_semiconj hν_mp
      (fun _ ↦ rfl) (measurable_const_add (↑α : AddCircle (1 : ℝ)))
    rw [hue.eq_uniqueErgodicMeasure hrot inferInstance, AddCircle.uniqueErgodicMeasure_add_left hue]
  have hμ_mp : MeasurePreserving (origamiEdgeMap O α) (ν.map fromCircle) (ν.map fromCircle) :=
    (⟨measurable_fromCircle, rfl⟩ : MeasurePreserving (fromCircle (Sq := Sq)) ν _).of_semiconj
      hν_mp (semiconj_fromCircle_origamiEdgeMap O α) (measurable_origamiEdgeMap O α)
  have hμ_snd : (ν.map fromCircle).map Prod.snd = volume.restrict (Ico (0 : ℝ) 1) := by
    rw [Measure.map_map measurable_snd measurable_fromCircle,
      show (Prod.snd ∘ fromCircle : Sq × AddCircle (1 : ℝ) → ℝ) =
        (fun z : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) ∘ Prod.snd from rfl,
      ← Measure.map_map measurePreserving_equivIco_coe.measurable measurable_snd, h_snd,
      measurePreserving_equivIco_coe.map_eq]
  calc ν = ν.map (toCircle ∘ fromCircle) := by
        rw [show (toCircle (Sq := Sq)) ∘ fromCircle = id from funext toCircle_fromCircle,
          Measure.map_id]
    _ = (ν.map fromCircle).map toCircle :=
        (Measure.map_map measurable_toCircle measurable_fromCircle).symm
    _ = origamiEdgeCircleMeasure Sq := (eq_origamiEdgeMeasure_of_snd O hconn hα0 hα hμ_mp hμ_snd) ▸
        measurePreserving_toCircle.map_eq

/-- The unique invariant probability measure of `origamiEdgeMapCircle O α` equals
`origamiEdgeCircleMeasure Sq`. -/
theorem uniqueErgodicMeasure_origamiEdgeMapCircle [Fintype Sq]
    [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) :
    (isUniquelyErgodic_origamiEdgeMapCircle O hconn hα0 hα).uniqueErgodicMeasure =
      origamiEdgeCircleMeasure Sq :=
  have : Nonempty Sq := hconn.nonempty
  ((isUniquelyErgodic_origamiEdgeMapCircle O hconn hα0 hα).eq_uniqueErgodicMeasure
    (measurePreserving_origamiEdgeMapCircle O hα0.le) inferInstance).symm

/-- `origamiEdgeMapCircle O α` is ergodic with respect to `origamiEdgeCircleMeasure Sq`. -/
theorem ergodic_origamiEdgeMapCircle [Fintype Sq] [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) :
    Ergodic (origamiEdgeMapCircle O α) (origamiEdgeCircleMeasure Sq) :=
  have : Nonempty Sq := hconn.nonempty
  (isUniquelyErgodic_origamiEdgeMapCircle O hconn hα0 hα).ergodic_of_measurePreserving
    (measurePreserving_origamiEdgeMapCircle O hα0.le)

/-- **Unique ergodicity of `origamiEdgeMap O α`** on `Sq × ℝ`: `origamiEdgeMeasure Sq` is the
unique invariant Borel probability measure. -/
theorem isUniquelyErgodic_origamiEdgeMap [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (O : Dynamics.Origami Sq) (hconn : O.IsConnected)
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    IsUniquelyErgodic (origamiEdgeMap O α) := by
  let : Fintype Sq := Fintype.ofFinite Sq; have : Nonempty Sq := hconn.nonempty
  refine ⟨origamiEdgeMeasure Sq, ⟨measurePreserving_origamiEdgeMap O hα0.le, inferInstance⟩, ?_⟩
  rintro μ ⟨hμ_mp, hμ_prob⟩; have : IsProbabilityMeasure μ := hμ_prob
  have hμ_supp : μ (univ ×ˢ Ico (0 : ℝ) 1 : Set (Sq × ℝ))ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.univ.prod measurableSet_Ico) (measure_ne_top _ _),
      ← hμ_mp.measure_preimage (MeasurableSet.univ.prod measurableSet_Ico).nullMeasurableSet,
      show (origamiEdgeMap O α) ⁻¹' (univ ×ˢ Ico (0 : ℝ) 1) = univ from by
        ext p; simp [origamiEdgeMap_snd_mem_Ico O α], tsub_self]
  have hae : (toCircle (Sq := Sq)) ∘ origamiEdgeMap O α =ᵐ[μ] origamiEdgeMapCircle O α ∘ toCircle :=
    ae_eq_of_supp_compl hμ_supp fun _ hp ↦ semiconj_toCircle_origamiEdgeMap_of_mem_Ico O α hp.2
  have hν_mp : MeasurePreserving (origamiEdgeMapCircle O α) (μ.map toCircle) (μ.map toCircle) :=
    ⟨measurable_origamiEdgeMapCircle O α, by
      rw [Measure.map_map (measurable_origamiEdgeMapCircle O α) measurable_toCircle,
        ← Measure.map_congr hae, ← Measure.map_map measurable_toCircle hμ_mp.measurable,
        hμ_mp.map_eq]⟩
  have hν_eq : μ.map toCircle = origamiEdgeCircleMeasure Sq :=
    (isUniquelyErgodic_origamiEdgeMapCircle O hconn hα0 hα).eq_uniqueErgodicMeasure hν_mp
      inferInstance |>.trans (uniqueErgodicMeasure_origamiEdgeMapCircle O hconn hα0 hα)
  calc μ = μ.map (fromCircle ∘ toCircle) := Measure.map_id.symm.trans (Measure.map_congr
        (ae_eq_of_supp_compl hμ_supp fun _ hp ↦ fromCircle_toCircle_of_mem_Ico hp.2).symm)
    _ = (μ.map toCircle).map fromCircle :=
        (Measure.map_map measurable_fromCircle measurable_toCircle).symm
    _ = origamiEdgeMeasure Sq := hν_eq ▸ measurePreserving_fromCircle.map_eq

/-- `origamiEdgeMap O α` is ergodic with respect to `origamiEdgeMeasure Sq`. -/
theorem ergodic_origamiEdgeMap [Fintype Sq] [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) :
    Ergodic (origamiEdgeMap O α) (origamiEdgeMeasure Sq) :=
  have : Nonempty Sq := hconn.nonempty
  (isUniquelyErgodic_origamiEdgeMap O hconn hα0 hα).ergodic_of_measurePreserving
    (measurePreserving_origamiEdgeMap O hα0.le)

private lemma count_prod_restrict_apply {α : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] [MeasurableSpace α] (ν : Measure α) [SFinite ν]
    {T : Set α} {S : Set (Sq × α)} (hSm : MeasurableSet S) (hS : S ⊆ univ ×ˢ T) :
    (Measure.count.prod ν) S = (Measure.count.prod (ν.restrict T)) S := by
  rw [Measure.prod_apply hSm, Measure.prod_apply hSm, lintegral_count, lintegral_count]
  refine tsum_congr fun c ↦ ?_
  rw [Measure.restrict_apply (measurable_prodMk_left hSm),
    inter_eq_left (s := Prod.mk c ⁻¹' S) (t := T) |>.mpr fun _ hy ↦ (hS hy).2]

/-- Measure dichotomy on `Sq × [0, 1)`: any measurable `origamiEdgeMap O α`-invariant subset
`S ⊆ Sq × [0, 1)` has `(Measure.count.prod volume) S` equal to `0` or `Fintype.card Sq`. -/
theorem origamiEdgeMap_invariant_measure_eq_zero_or_card [Fintype Sq]
    [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) {S : Set (Sq × ℝ)} (hSm : MeasurableSet S)
    (hS_sub : S ⊆ univ ×ˢ Ico 0 1)
    (hS_inv : (origamiEdgeMap O α) ⁻¹' S =ᵐ[Measure.count.prod (volume.restrict (Ico 0 1))] S) :
    (Measure.count.prod volume) S = 0 ∨
      (Measure.count.prod volume) S = (Fintype.card Sq : ℝ≥0∞) := by
  have : Nonempty Sq := hconn.nonempty
  have hc0 : (Fintype.card Sq : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsmul : (Fintype.card Sq : ℝ≥0∞) • origamiEdgeMeasure Sq =
      Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1)) := by
    rw [origamiEdgeMeasure, smul_smul, ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _),
      one_smul]
  have h_ae : (origamiEdgeMap O α) ⁻¹' S =ᵐ[origamiEdgeMeasure Sq] S := by
    refine measure_symmDiff_eq_zero_iff.mp ((mul_eq_zero.mp ?_).resolve_left hc0)
    rw [← smul_eq_mul, ← smul_apply, hsmul]; exact measure_symmDiff_eq_zero_iff.mpr hS_inv
  rw [count_prod_restrict_apply volume hSm hS_sub, ← hsmul, smul_apply, smul_eq_mul]
  rcases (ergodic_origamiEdgeMap O hconn hα0 hα).measure_self_or_compl_eq_zero
      hSm.nullMeasurableSet h_ae with h0 | hc
  · exact Or.inl (by rw [h0, mul_zero])
  · right; have hu := measure_add_measure_compl (μ := origamiEdgeMeasure Sq) hSm
    rw [hc, add_zero, measure_univ] at hu; rw [hu, mul_one]

end UniqueErgodicityAndErgodicity

section ContinuousFlowErgodicity

variable {Sq : Type*}

private noncomputable def flowStraighten (O : Dynamics.Origami Sq) (α : ℝ) (p : Sq × ℝ × ℝ) :
    Sq × ℝ × ℝ :=
  ((O.σb ^ ⌊p.2.2 + α * p.2.1⌋.toNat) p.1, p.2.1, Int.fract (p.2.2 + α * p.2.1))

private noncomputable def straightFlow (O : Dynamics.Origami Sq) (α h : ℝ) (p : Sq × ℝ × ℝ) :
    Sq × ℝ × ℝ :=
  let q := (origamiEdgeMap O α)^[⌊p.2.1 + h⌋.toNat] (p.1, p.2.2)
  (q.1, Int.fract (p.2.1 + h), q.2)

private lemma flowWithHoriz_eq_ite (O : Dynamics.Origami Sq) (α h : ℝ) (p : Sq × ℝ × ℝ) :
    flowWithHoriz O (fun c _ ↦ O.σa c) α h p = if p.2.1 + h < 1 then
      ((O.σb ^ ⌊p.2.2 + α * h⌋.toNat) p.1, p.2.1 + h, Int.fract (p.2.2 + α * h))
    else
      let a := (origamiEdgeMap O α)^[⌊p.2.1 + h⌋.toNat - 1]
        (O.σa ((O.σb ^ ⌊p.2.2 + α * (1 - p.2.1)⌋.toNat) p.1), Int.fract (p.2.2 + α * (1 - p.2.1)))
      let x' := Int.fract (p.2.1 + h)
      ((O.σb ^ ⌊a.2 + α * x'⌋.toNat) a.1, x', Int.fract (a.2 + α * x')) := by
  by_cases hp : p.2.1 + h < 1
  · exact (ite_eq_left (c := p.2.1 + h < 1) hp).trans (ite_eq_left hp).symm
  · exact (ite_eq_right (c := p.2.1 + h < 1) hp).trans (ite_eq_right hp).symm

private lemma flowWithHoriz_natCast_leftEdge (O : Dynamics.Origami Sq) {α : ℝ} (hα : 0 ≤ α)
    {c : Sq} {y : ℝ} (hy : y ∈ Ico 0 1) : ∀ k : ℕ,
    flowWithHoriz O (fun c _ ↦ O.σa c) α (k : ℝ) (c, 0, y) =
      (((origamiEdgeMap O α)^[k] (c, y)).1, 0, ((origamiEdgeMap O α)^[k] (c, y)).2)
  | 0 => by rw [Nat.cast_zero, flowWithHoriz_zero _ _ _ ⟨le_rfl, one_pos⟩ hy]; rfl
  | k + 1 => by
    rw [Nat.cast_add, Nat.cast_one, ← flowWithHoriz_add O _ hα (Nat.cast_nonneg k) zero_le_one
      ⟨le_rfl, one_pos⟩ hy, flowWithHoriz_natCast_leftEdge O hα hy k, flowWithHoriz_eq_ite,
      ite_eq_right (by norm_num : ¬ ((0 : ℝ) + 1 < 1))]
    simp [Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      origamiEdgeMap_def, Function.iterate_succ_apply']

private lemma flowWithHoriz_flowStraighten (O : Dynamics.Origami Sq) {α h : ℝ} (hα : 0 ≤ α)
    (hh : 0 ≤ h) {p : Sq × ℝ × ℝ} (hx : p.2.1 ∈ Ico 0 1) (hy₀ : p.2.2 ∈ Ico 0 1) :
    flowWithHoriz O (fun c _ ↦ O.σa c) α h (flowStraighten O α p) =
      flowStraighten O α (straightFlow O α h p) := by
  rcases p with ⟨c₀, x, y₀⟩; dsimp only at hx hy₀
  let k := ⌊x + h⌋.toNat; let x' := Int.fract (x + h)
  have hfs {c : Sq} {z y : ℝ} (hz : z ∈ Ico 0 1) :
      flowStraighten O α (c, z, y) = flowWithHoriz O (fun c _ ↦ O.σa c) α z (c, 0, y) := by
    rw [flowWithHoriz_eq_ite, ite_eq_left (by simpa using hz.2 : (0 : ℝ) + z < 1)]
    simp [flowStraighten]
  have hk : x + h = (k : ℝ) + x' := by
    dsimp only [k, x']; rw [← Int.cast_natCast, Int.toNat_of_nonneg
      (Int.floor_nonneg.mpr (add_nonneg hx.1 hh)), Int.fract]; ring
  have hx' : x' ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [hfs hx, flowWithHoriz_add O _ hα hx.1 hh ⟨le_rfl, one_pos⟩ hy₀, hk,
    ← flowWithHoriz_add O _ hα (Nat.cast_nonneg k) hx'.1 ⟨le_rfl, one_pos⟩ hy₀,
    flowWithHoriz_natCast_leftEdge O hα hy₀ k, ← hfs hx']; rfl

private lemma measurable_σb_pow [MeasurableSpace Sq] [MeasurableSingletonClass Sq] [Countable Sq]
    {α : Type*} [MeasurableSpace α] (π : Equiv.Perm Sq) (f : α → Sq) (hf : Measurable f)
    (k : α → ℝ) (hk : Measurable k) : Measurable fun p ↦ (π ^ ⌊k p⌋.toNat) (f p) :=
  measurable_nat_indexed (fun n ↦ (measurable_of_countable (⇑(π ^ n))).comp hf)
    ((measurable_of_countable Int.toNat).comp (Int.measurable_floor.comp hk))

private lemma measurable_flowStraighten [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    [Countable Sq] (O : Dynamics.Origami Sq) (α : ℝ) : Measurable (flowStraighten O α) :=
  have hy : Measurable fun p : Sq × ℝ × ℝ ↦ p.2.2 + α * p.2.1 :=
    (measurable_snd.comp measurable_snd).add ((measurable_fst.comp measurable_snd).const_mul α)
  (measurable_σb_pow O.σb Prod.fst measurable_fst _ hy).prodMk
    ((measurable_fst.comp measurable_snd).prodMk (measurable_fract.comp hy))

private lemma measurable_straightFlow [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    [Countable Sq] (O : Dynamics.Origami Sq) (α h : ℝ) : Measurable (straightFlow O α h) :=
  have hp : Measurable fun p : Sq × ℝ × ℝ ↦ (p.1, p.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  measurable_nat_indexed (fun k ↦ (((measurable_origamiEdgeMap O α).iterate k).comp hp).fst.prodMk
    ((measurable_fract.comp ((measurable_fst.comp measurable_snd).add_const h)).prodMk
      (((measurable_origamiEdgeMap O α).iterate k).comp hp).snd))
    ((measurable_of_countable Int.toNat).comp
      (Int.measurable_floor.comp ((measurable_fst.comp measurable_snd).add_const h)))

private lemma measurable_flowWithHoriz [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    [Countable Sq] (O : Dynamics.Origami Sq) (α h : ℝ) :
    Measurable (flowWithHoriz O (fun c _ ↦ O.σa c) α h) := by
  have hx : Measurable fun p : Sq × ℝ × ℝ ↦ p.2.1 := measurable_fst.comp measurable_snd
  have hy : Measurable fun p : Sq × ℝ × ℝ ↦ p.2.2 := measurable_snd.comp measurable_snd
  have hs : Measurable fun p : Sq × ℝ × ℝ ↦
      (O.σa ((O.σb ^ ⌊p.2.2 + α * (1 - p.2.1)⌋.toNat) p.1), Int.fract (p.2.2 + α * (1 - p.2.1))) :=
    ((measurable_of_countable ⇑O.σa).comp (measurable_σb_pow O.σb Prod.fst measurable_fst _
      (hy.add ((measurable_const.sub hx).const_mul α)))).prodMk
      (measurable_fract.comp (hy.add ((measurable_const.sub hx).const_mul α)))
  let aFn : Sq × ℝ × ℝ → Sq × ℝ := fun p ↦ (origamiEdgeMap O α)^[⌊p.2.1 + h⌋.toNat - 1]
    (O.σa ((O.σb ^ ⌊p.2.2 + α * (1 - p.2.1)⌋.toNat) p.1), Int.fract (p.2.2 + α * (1 - p.2.1)))
  have ha : Measurable aFn := measurable_nat_indexed
    (fun k ↦ ((measurable_origamiEdgeMap O α).iterate k).comp hs)
    ((measurable_of_countable fun k : ℕ ↦ k - 1).comp
      ((measurable_of_countable Int.toNat).comp (Int.measurable_floor.comp (hx.add_const h))))
  have hx' := measurable_fract.comp (hx.add_const h)
  rw [funext (flowWithHoriz_eq_ite O α h)]
  exact Measurable.ite (measurableSet_Iio.preimage (hx.add_const h))
    ((measurable_σb_pow O.σb Prod.fst measurable_fst _ (hy.add_const (α * h))).prodMk
      ((hx.add_const h).prodMk (measurable_fract.comp (hy.add_const (α * h)))))
    ((measurable_σb_pow O.σb (fun p ↦ (aFn p).1) (measurable_fst.comp ha) _
      ((measurable_snd.comp ha).add (hx'.const_mul α))).prodMk
      (hx'.prodMk (measurable_fract.comp ((measurable_snd.comp ha).add (hx'.const_mul α)))))

/-- Uniform probability measure on `Sq × [0, 1) × [0, 1)` normalized by `(Fintype.card Sq)⁻¹`. -/
@[expose]
noncomputable def origamiFlowMeasure (Sq : Type*) [Fintype Sq] [MeasurableSpace Sq] :
    Measure (Sq × ℝ × ℝ) :=
  ((Fintype.card Sq : ℝ≥0∞)⁻¹) •
    (Measure.count.prod ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1))))

lemma origamiFlowMeasure_def (Sq : Type*) [Fintype Sq] [MeasurableSpace Sq] :
    origamiFlowMeasure Sq =
      ((Fintype.card Sq : ℝ≥0∞)⁻¹) •
        (Measure.count.prod
          ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1)))) := rfl

variable [Fintype Sq]

instance instIsProbabilityMeasureOrigamiFlowMeasure [Nonempty Sq] [MeasurableSpace Sq] :
    IsProbabilityMeasure (origamiFlowMeasure Sq) := ⟨by
  rw [origamiFlowMeasure, smul_apply, smul_eq_mul, ← univ_prod_univ, Measure.prod_prod,
    Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, ← univ_prod_univ,
    Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
    mul_one, mul_one, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)]⟩

private noncomputable def swapCYX (Sq : Type*) [MeasurableSpace Sq] :
    (Sq × ℝ) × ℝ ≃ᵐ Sq × ℝ × ℝ :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl Sq).prodCongr MeasurableEquiv.prodComm)

private lemma measurable_slice_measure [Nonempty Sq] [MeasurableSpace Sq]
    {E : Set (Sq × ℝ × ℝ)} (hEm : MeasurableSet E) :
    Measurable fun x : ℝ ↦ origamiEdgeMeasure Sq { p : Sq × ℝ | (p.1, x, p.2) ∈ E } :=
  measurable_measure_prodMk_left (ν := origamiEdgeMeasure Sq)
    (((swapCYX Sq).measurable hEm).preimage measurable_swap)

private lemma origamiFlowMeasure_eq_lintegral_slices [Nonempty Sq] [MeasurableSpace Sq]
    {E : Set (Sq × ℝ × ℝ)} (hEm : MeasurableSet E) :
    origamiFlowMeasure Sq E = ∫⁻ x : ℝ, origamiEdgeMeasure Sq { p : Sq × ℝ | (p.1, x, p.2) ∈ E }
        ∂(volume.restrict (Ico (0 : ℝ) 1)) := by
  let μI := volume.restrict (Ico (0 : ℝ) 1)
  have hswap : MeasurePreserving (swapCYX Sq) ((origamiEdgeMeasure Sq).prod μI)
      (origamiFlowMeasure Sq) := ⟨(swapCYX Sq).measurable, by
    rw [origamiEdgeMeasure, Measure.prod_smul_left]
    exact (((MeasurePreserving.id Measure.count).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc (Measure.count : Measure Sq) μI μI)).smul_measure _ |>.map_eq⟩
  rw [← hswap.measure_preimage hEm.nullMeasurableSet, ← Measure.prod_swap,
    Measure.map_apply measurable_swap ((swapCYX Sq).measurable hEm),
    Measure.prod_apply (((swapCYX Sq).measurable hEm).preimage measurable_swap)]; rfl

private lemma origamiFlowMeasure_supp [Nonempty Sq] [MeasurableSpace Sq] :
    origamiFlowMeasure Sq (univ ×ˢ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) : Set (Sq × ℝ × ℝ))ᶜ = 0 := by
  have hm : MeasurableSet (univ ×ˢ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) : Set (Sq × ℝ × ℝ))ᶜ :=
    (MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico)).compl
  rw [origamiFlowMeasure_eq_lintegral_slices hm,
    lintegral_eq_zero_iff (measurable_slice_measure hm)]
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [Pi.zero_apply, show { p : Sq × ℝ | (p.1, x, p.2) ∈ (univ ×ˢ (Ico (0 : ℝ) 1 ×ˢ
      Ico (0 : ℝ) 1) : Set (Sq × ℝ × ℝ))ᶜ } = univ ×ˢ (Ico (0 : ℝ) 1)ᶜ from by
      ext ⟨_, _⟩; simp [hx],
    origamiEdgeMeasure, smul_apply, smul_eq_mul, Measure.prod_prod,
    Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty, mul_zero,
    mul_zero]

private lemma measurePreserving_origamiFlow_of_slices [Nonempty Sq] [MeasurableSpace Sq]
    {F : Sq × ℝ × ℝ → Sq × ℝ × ℝ} (hFm : Measurable F)
    {φ : ℝ → ℝ} (hφ : MeasurePreserving φ (volume.restrict (Ico 0 1)) (volume.restrict (Ico 0 1)))
    (hslice : ∀ x ∈ Ico (0 : ℝ) 1, ∃ T : Sq × ℝ → Sq × ℝ,
      MeasurePreserving T (origamiEdgeMeasure Sq) (origamiEdgeMeasure Sq) ∧
      ∀ c y, F (c, x, y) = ((T (c, y)).1, φ x, (T (c, y)).2)) :
    MeasurePreserving F (origamiFlowMeasure Sq) (origamiFlowMeasure Sq) := by
  refine ⟨hFm, ?_⟩; ext E hEm
  rw [Measure.map_apply hFm hEm, origamiFlowMeasure_eq_lintegral_slices (hFm hEm),
    origamiFlowMeasure_eq_lintegral_slices hEm]
  refine (lintegral_congr_ae ?_).trans (hφ.lintegral_comp (measurable_slice_measure hEm))
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  obtain ⟨T, hTmp, hTeq⟩ := hslice x hx
  have hgm : Measurable (fun p : Sq × ℝ ↦ (p.1, φ x, p.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  rw [show { p : Sq × ℝ | (p.1, x, p.2) ∈ F ⁻¹' E } =
    T ⁻¹' ((fun p : Sq × ℝ ↦ (p.1, φ x, p.2)) ⁻¹' E) from by ext ⟨c, y⟩; simp [hTeq],
    hTmp.measure_preimage (hgm hEm).nullMeasurableSet]; rfl

private lemma measurePreserving_flowStraighten [Nonempty Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (O : Dynamics.Origami Sq) {α : ℝ} (hα : 0 ≤ α) :
    MeasurePreserving (flowStraighten O α) (origamiFlowMeasure Sq) (origamiFlowMeasure Sq) :=
  measurePreserving_origamiFlow_of_slices (measurable_flowStraighten O α) (MeasurePreserving.id _)
    fun x hx ↦ ⟨origamiEdgeMap ⟨1, O.σb⟩ (α * x),
      measurePreserving_origamiEdgeMap ⟨1, O.σb⟩ (mul_nonneg hα hx.1),
      fun _ _ ↦ by simp [flowStraighten, origamiEdgeMap_def]⟩

private lemma measurePreserving_straightFlow [Nonempty Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (O : Dynamics.Origami Sq) {α : ℝ} (hα : 0 ≤ α) (h : ℝ) :
    MeasurePreserving (straightFlow O α h) (origamiFlowMeasure Sq) (origamiFlowMeasure Sq) :=
  measurePreserving_origamiFlow_of_slices (measurable_straightFlow O α h)
    (measurePreserving_fract_add h) fun x _ ↦ ⟨(origamiEdgeMap O α)^[⌊x + h⌋.toNat],
      (measurePreserving_origamiEdgeMap O hα).iterate _, fun _ _ ↦ rfl⟩

/-- `flowWithHoriz O (fun c _ ↦ O.σa c) α h` preserves `origamiFlowMeasure Sq` for all
`α ≥ 0` and `h ≥ 0`. -/
theorem measurePreserving_flowWithHoriz [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (O : Dynamics.Origami Sq) {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) :
    MeasurePreserving (flowWithHoriz O (fun c _ ↦ O.σa c) α h)
      (origamiFlowMeasure Sq) (origamiFlowMeasure Sq) := by
  have hm := measurable_flowWithHoriz O α h
  rcases isEmpty_or_nonempty Sq with hEm | _
  · have : IsEmpty (Sq × ℝ × ℝ) := isEmpty_prod.mpr (Or.inl hEm)
    exact ⟨hm, by rw [Measure.eq_zero_of_isEmpty (origamiFlowMeasure Sq), Measure.map_zero]⟩
  · have hmp_s := measurePreserving_flowStraighten O hα
    have hmp_f := measurePreserving_straightFlow O hα h
    have hae : (flowWithHoriz O (fun c _ ↦ O.σa c) α h) ∘ flowStraighten O α =ᵐ[
        origamiFlowMeasure Sq] flowStraighten O α ∘ straightFlow O α h :=
      ae_eq_of_supp_compl origamiFlowMeasure_supp fun _ hp ↦
        flowWithHoriz_flowStraighten O hα hh hp.2.1 hp.2.2
    refine ⟨hm, ?_⟩; nth_rw 1 [← hmp_s.map_eq]
    rw [Measure.map_map hm hmp_s.measurable, Measure.map_congr hae,
      ← Measure.map_map hmp_s.measurable hmp_f.measurable, hmp_f.map_eq, hmp_s.map_eq]

/-- **Ergodicity of the continuous-time origami flow**: for any finite connected origami `O` and
irrational `α > 0`, any measurable subset `S ⊆ Sq × ℝ × ℝ` that is a.e. invariant under
`flowWithHoriz O (fun c _ ↦ O.σa c) α h` for all `h ≥ 0` has `origamiFlowMeasure Sq S` equal to
`0` or `1`. -/
theorem ergodic_flowWithHoriz [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) {S : Set (Sq × ℝ × ℝ)} (hSm : MeasurableSet S)
    (hS_inv : ∀ h : ℝ, 0 ≤ h →
      (flowWithHoriz O (fun c _ ↦ O.σa c) α h) ⁻¹' S =ᵐ[origamiFlowMeasure Sq] S) :
    origamiFlowMeasure Sq S = 0 ∨ origamiFlowMeasure Sq S = 1 := by
  have : Nonempty Sq := hconn.nonempty; let S' := (flowStraighten O α) ⁻¹' S
  have hS'm : MeasurableSet S' := (measurable_flowStraighten O α) hSm
  have hS'_meas :=
    (measurePreserving_flowStraighten O hα0.le).measure_preimage hSm.nullMeasurableSet
  have hS'_inv (h : ℝ) (hh : 0 ≤ h) : (straightFlow O α h) ⁻¹' S' =ᵐ[origamiFlowMeasure Sq] S' := by
    have h1 : (straightFlow O α h) ⁻¹' S' =ᵐ[origamiFlowMeasure Sq]
        (flowStraighten O α) ⁻¹' ((flowWithHoriz O (fun c _ ↦ O.σa c) α h) ⁻¹' S) := by
      refine ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_) origamiFlowMeasure_supp)
      intro hmem
      exact hp (by
        change flowStraighten O α (straightFlow O α h p) ∈ S ↔
          flowWithHoriz O (fun c _ ↦ O.σa c) α h (flowStraighten O α p) ∈ S
        rw [flowWithHoriz_flowStraighten O hα0.le hh hmem.2.1 hmem.2.2])
    exact h1.trans
      ((measurePreserving_flowStraighten O hα0.le).quasiMeasurePreserving.preimage_ae_eq
        (hS_inv h hh))
  let slice (x : ℝ) : Set (Sq × ℝ) := { p : Sq × ℝ | (p.1, x, p.2) ∈ S' }
  have hsm (x : ℝ) : MeasurableSet (slice x) :=
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)) hS'm
  let g (x : ℝ) : ℝ≥0∞ := origamiEdgeMeasure Sq (slice x)
  have h_ae_symm (h : ℝ) (hh : 0 ≤ h) : ∀ᵐ x ∂(volume.restrict (Ico 0 1)),
      ((origamiEdgeMap O α)^[⌊x + h⌋.toNat] ⁻¹' (slice (Int.fract (x + h)))) =ᵐ[
        origamiEdgeMeasure Sq] slice x := by
    have hm := ((measurable_straightFlow O α h) hS'm).symmDiff hS'm
    have h0 := measure_symmDiff_eq_zero_iff.mpr (hS'_inv h hh)
    rw [origamiFlowMeasure_eq_lintegral_slices hm,
      lintegral_eq_zero_iff (measurable_slice_measure hm)] at h0
    exact h0.mono fun _ hx ↦ measure_symmDiff_eq_zero_iff.mp hx
  have hg_01 : ∀ᵐ x ∂(volume.restrict (Ico 0 1)), g x = 0 ∨ g x = 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, h_ae_symm 1 zero_le_one] with x hx hs
    rw [show ⌊x + 1⌋.toNat = 1 by rw [← Int.cast_one, Int.floor_add_intCast,
      Int.floor_eq_zero_iff.mpr hx]; rfl, show Int.fract (x + 1) = x by
      rw [← Int.cast_one, Int.fract_add_intCast, Int.fract_eq_self.mpr hx],
      Function.iterate_one] at hs
    rcases (ergodic_origamiEdgeMap O hconn hα0 hα).measure_self_or_compl_eq_zero
        (hsm x).nullMeasurableSet hs with h0 | hc
    · exact Or.inl h0
    · right; have hu := measure_add_measure_compl (μ := origamiEdgeMeasure Sq) (hsm x)
      rwa [hc, add_zero, measure_univ] at hu
  let β := Int.fract α; have hβ0 : 0 < β := fract_pos_of_irrational hα
  have hβ1 : β < 1 := Int.fract_lt_one α
  have hg_rot : ∀ᵐ x ∂(volume.restrict (Ico 0 1)), g (twoIntervalStep 1 β x) = g x := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, h_ae_symm β hβ0.le] with x hx hs
    have hm_inv := measure_congr hs
    rwa [fract_add_eq_twoIntervalStep hβ0.le hβ1 hx,
      ((measurePreserving_origamiEdgeMap O hα0.le).iterate ⌊x + β⌋.toNat).measure_preimage
        (hsm (twoIntervalStep 1 β x)).nullMeasurableSet] at hm_inv
  rcases (ergodic_twoIntervalStep hβ0 hβ1 (hα.sub_intCast ⌊α⌋)).measure_self_or_compl_eq_zero
      ((measurableSet_singleton 1).preimage (measurable_slice_measure hS'm)).nullMeasurableSet
      (hg_rot.mono fun x hx ↦ by simp [g, slice, hx]) with h0 | hc
  · left; rw [← hS'_meas, origamiFlowMeasure_eq_lintegral_slices hS'm, lintegral_congr_ae
      ((hg_01.and (ae_iff.mpr (by rw [show {a | ¬ g a ≠ 1} = (fun x ↦ origamiEdgeMeasure Sq
        {p | (p.1, x, p.2) ∈ S'}) ⁻¹' {1} from by ext; simp [g, slice]]; exact h0))).mono
        fun _ ⟨h01, hne⟩ ↦ h01.resolve_right hne)]; simp
  · right; rw [← hS'_meas, origamiFlowMeasure_eq_lintegral_slices hS'm,
      lintegral_congr_ae (ae_iff.mpr hc)]; simp [Real.volume_Ico]

/-- Measure dichotomy on `Sq × [0, 1) × [0, 1)` for `flowWithHoriz`: any measurable invariant
subset `S ⊆ Sq × [0, 1) × [0, 1)` has `(Measure.count.prod volume) S` equal to `0` or
`Fintype.card Sq`. -/
theorem flowWithHoriz_invariant_measure_eq_zero_or_card
    [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) {S : Set (Sq × ℝ × ℝ)} (hSm : MeasurableSet S)
    (hS_sub : S ⊆ univ ×ˢ (Ico 0 1 ×ˢ Ico 0 1))
    (hS_inv : ∀ h : ℝ, 0 ≤ h →
      (flowWithHoriz O (fun c _ ↦ O.σa c) α h) ⁻¹' S =ᵐ[origamiFlowMeasure Sq] S) :
    (Measure.count.prod volume) S = 0 ∨
      (Measure.count.prod volume) S = (Fintype.card Sq : ℝ≥0∞) := by
  have : Nonempty Sq := hconn.nonempty
  rw [show (Measure.count.prod (volume : Measure (ℝ × ℝ))) S =
      (Fintype.card Sq : ℝ≥0∞) * origamiFlowMeasure Sq S from by
    rw [origamiFlowMeasure, smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul,
      count_prod_restrict_apply (volume : Measure (ℝ × ℝ)) hSm hS_sub,
      Measure.volume_eq_prod, Measure.prod_restrict]]
  rcases ergodic_flowWithHoriz O hconn hα0 hα hSm hS_inv with h0 | h1
  exacts [Or.inl (by rw [h0, mul_zero]), Or.inr (by rw [h1, mul_one])]

/-- Ergodicity of the Euclidean unit-speed flow `flowWithTime O (fun c _ ↦ O.σa c) α`. -/
theorem ergodic_flowWithTime [MeasurableSpace Sq] [MeasurableSingletonClass Sq]
    (O : Dynamics.Origami Sq) (hconn : O.IsConnected) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) {S : Set (Sq × ℝ × ℝ)} (hSm : MeasurableSet S)
    (hS_inv : ∀ t : ℝ, 0 ≤ t →
      (flowWithTime O (fun c _ ↦ O.σa c) α t) ⁻¹' S =ᵐ[origamiFlowMeasure Sq] S) :
    origamiFlowMeasure Sq S = 0 ∨ origamiFlowMeasure Sq S = 1 := by
  refine ergodic_flowWithHoriz O hconn hα0 hα hSm fun h hh ↦ ?_
  have hden : 0 < √(1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hfn : flowWithTime O (fun c _ ↦ O.σa c) α (h * √(1 + α ^ 2)) =
      flowWithHoriz O (fun c _ ↦ O.σa c) α h := by
    ext1 p; exact congrArg (fun x ↦ flowWithHoriz O (fun c _ ↦ O.σa c) α x p)
      (mul_div_cancel_right₀ h hden.ne')
  exact hfn ▸ hS_inv (h * √(1 + α ^ 2)) (mul_nonneg hh hden.le)

end ContinuousFlowErgodicity


end Papers.arxiv_2404_00078
