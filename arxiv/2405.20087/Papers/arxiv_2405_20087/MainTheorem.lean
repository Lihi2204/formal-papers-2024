module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "Characterization of
   probability distributions on some locally compact Abelian groups containing an element of
   order 2", arXiv:2405.20087, https://arxiv.org/abs/2405.20087, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128579. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.20087/README.md.
-/

public import Papers.arxiv_2405_20087.CharFunAndCondSymmetry
public import Papers.arxiv_2405_20087.ClassTheta
public import Papers.arxiv_2405_20087.EntireRidges
public import Papers.arxiv_2405_20087.FiniteAbelianHeyde
public import Papers.arxiv_2405_20087.ProductCharacters
public import Papers.arxiv_2405_20087.RealZModTwoHeyde

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Main Theorem: Heyde's Theorem on `ℝ × ZMod 2 × G`

Formalization of Section 3 (`main.tex:470-938`) of Gennadiy Feldman, *Characterization of
probability distributions on some locally compact Abelian groups containing an element of order 2*
(`arXiv:2405.20087`, `main.tex`), proved unconditionally under
standard Lean axioms:

1. **General linear-form reduction, `F ≃+ ZMod 2 × G`, and `Aut(ℝ × ZMod 2 × G)`**
   (`main.tex:470-497`): `isCondSymm_comp_aut_iff`, `isCondSymm_general_linearForms_iff`,
   `isCondSymm_general_linearForms_iff_heydeEq`, `twoPrimarySubgroup`, `oddOrderSubgroup`,
   `finiteAbelian_equiv_zmodTwo_prod_odd`, `realZModTwoGroupAut`,
   `adjointAut_realZModTwoGroupAut_apply`, `exists_realZModTwoGroupAut_of_aut`,
   `embedRealZModTwo`, `embedZModTwo`.
2. **Theorem 3.1 (`\label{th1}`, `main.tex:500-938`)**: `main_heyde_charFun_ne_neg_one`,
   `main_heyde_charFun_eq_neg_one`, `main_heyde_theorem`, following Steps 1–8 for both `a ≠ -1`
   (Part I) and `a = -1` (Part II).
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal

namespace Papers.arxiv_2405_20087

private lemma zmodTwo_cases (n : ZMod 2) : n = 0 ∨ n = 1 := by
  fin_cases n <;> first | exact Or.inl rfl | exact Or.inr rfl

/-! ### Part 1: Linear-Form Reduction, Finite Abelian Splitting, and `Aut(ℝ × ZMod 2 × G)` -/

section LinearFormsAndStructure

section CondSymmReduction

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Applying a topological automorphism `φ : X ≃ₜ+ X` to the target random variable preserves
conditional symmetry given `L₁`. -/
theorem isCondSymm_comp_aut_iff (φ : X ≃ₜ+ X) {L₂ L₁ : Ω → X}
    (hL₁ : Measurable L₁) (hL₂ : Measurable L₂) :
    IsCondSymm (fun ω ↦ φ (L₂ ω)) L₁ P ↔ IsCondSymm L₂ L₁ P := by
  have hφL₂ : Measurable (fun ω ↦ φ (L₂ ω)) := (map_continuous φ).measurable.comp hL₂
  rw [isCondSymm_iff_map_prod_neg hL₁ hφL₂, isCondSymm_iff_map_prod_neg hL₁ hL₂]
  let f : X × X → X × X := fun p ↦ (p.1, φ p.2)
  let g : X × X → X × X := fun p ↦ (p.1, φ.symm p.2)
  have hf : Measurable f :=
    measurable_fst.prodMk ((map_continuous φ).measurable.comp measurable_snd)
  have hg : Measurable g :=
    measurable_fst.prodMk ((map_continuous φ.symm).measurable.comp measurable_snd)
  have hm : Measurable (fun ω ↦ (L₁ ω, -L₂ ω)) := hL₁.prodMk hL₂.neg
  have hneg : (fun ω ↦ (L₁ ω, -(φ (L₂ ω)))) = f ∘ (fun ω ↦ (L₁ ω, -L₂ ω)) := by
    funext ω; simp [f, map_neg]
  have hpos : (fun ω ↦ (L₁ ω, φ (L₂ ω))) = f ∘ (fun ω ↦ (L₁ ω, L₂ ω)) := rfl
  constructor
  · intro h; have hmap := congrArg (Measure.map g) h
    rw [hneg, hpos, ← Measure.map_map hf hm, ← Measure.map_map hf (hL₁.prodMk hL₂),
      Measure.map_map hg hf, Measure.map_map hg hf] at hmap
    simpa [show g ∘ f = id by funext ⟨x, y⟩; simp [f, g]] using hmap
  · intro h; rw [hneg, hpos, ← Measure.map_map hf hm, ← Measure.map_map hf (hL₁.prodMk hL₂), h]

/-- **General linear-form reduction**: conditional symmetry of
`β₁ ∘ ξ₁ + β₂ ∘ ξ₂` given `α₁ ∘ ξ₁ + α₂ ∘ ξ₂` reduces to conditional symmetry of `η₁ + α ∘ η₂`
given `η₁ + η₂`, where `η₁ = α₁ ∘ ξ₁`, `η₂ = α₂ ∘ ξ₂`, and
`α = α₂.symm.trans (β₂.trans (β₁.symm.trans α₁))`. -/
theorem isCondSymm_general_linearForms_iff (α₁ α₂ β₁ β₂ : X ≃ₜ+ X) {ξ₁ ξ₂ : Ω → X}
    (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) :
    IsCondSymm (fun ω ↦ β₁ (ξ₁ ω) + β₂ (ξ₂ ω)) (fun ω ↦ α₁ (ξ₁ ω) + α₂ (ξ₂ ω)) P ↔
      IsCondSymm
        (fun ω ↦ α₁ (ξ₁ ω) + (α₂.symm.trans (β₂.trans (β₁.symm.trans α₁))) (α₂ (ξ₂ ω)))
        (fun ω ↦ α₁ (ξ₁ ω) + α₂ (ξ₂ ω)) P := by
  have hL₁ : Measurable (fun ω ↦ α₁ (ξ₁ ω) + α₂ (ξ₂ ω)) :=
    ((map_continuous α₁).measurable.comp hξ₁).add ((map_continuous α₂).measurable.comp hξ₂)
  have hL₂ : Measurable (fun ω ↦ β₁ (ξ₁ ω) + β₂ (ξ₂ ω)) :=
    ((map_continuous β₁).measurable.comp hξ₁).add ((map_continuous β₂).measurable.comp hξ₂)
  rw [← show (fun ω ↦ (β₁.symm.trans α₁) (β₁ (ξ₁ ω) + β₂ (ξ₂ ω))) =
      fun ω ↦ α₁ (ξ₁ ω) + (α₂.symm.trans (β₂.trans (β₁.symm.trans α₁))) (α₂ (ξ₂ ω)) by
        funext ω; simp [map_add],
    isCondSymm_comp_aut_iff (β₁.symm.trans α₁) hL₁ hL₂]

/-- Equivalent Heyde functional-equation form of `isCondSymm_general_linearForms_iff` for
independent measurable random variables `ξ₁, ξ₂`. -/
theorem isCondSymm_general_linearForms_iff_heydeEq (α₁ α₂ β₁ β₂ : X ≃ₜ+ X) {ξ₁ ξ₂ : Ω → X}
    (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P) :
    IsCondSymm (fun ω ↦ β₁ (ξ₁ ω) + β₂ (ξ₂ ω)) (fun ω ↦ α₁ (ξ₁ ω) + α₂ (ξ₂ ω)) P ↔
      heydeEq (α₂.symm.trans (β₂.trans (β₁.symm.trans α₁)))
        (P.map (fun ω ↦ α₁ (ξ₁ ω))) (P.map (fun ω ↦ α₂ (ξ₂ ω))) := by
  rw [isCondSymm_general_linearForms_iff α₁ α₂ β₁ β₂ hξ₁ hξ₂]
  exact isCondSymm_iff_heydeEq _ (ξ₁ := fun ω ↦ α₁ (ξ₁ ω)) (ξ₂ := fun ω ↦ α₂ (ξ₂ ω))
    ((map_continuous α₁).measurable.comp hξ₁) ((map_continuous α₂).measurable.comp hξ₂)
    (hindep.comp (map_continuous α₁).measurable (map_continuous α₂).measurable)

end CondSymmReduction

/-- The `2`-primary subgroup `{x : F | ∃ k : ℕ, 2 ^ k • x = 0}` of an Abelian group `F`. -/
def twoPrimarySubgroup (F : Type*) [AddCommGroup F] : AddSubgroup F where
  carrier := {x : F | ∃ k : ℕ, 2 ^ k • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩; exact ⟨k + l, by
      rw [smul_add, pow_add, mul_comm (2 ^ k), mul_smul, hk, smul_zero, zero_add,
        mul_comm (2 ^ l), mul_smul, hl, smul_zero]⟩
  neg_mem' := by rintro x ⟨k, hk⟩; exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

/-- Membership criterion for `twoPrimarySubgroup F`. -/
@[simp]
theorem mem_twoPrimarySubgroup_iff {F : Type*} [AddCommGroup F] {x : F} :
    x ∈ twoPrimarySubgroup F ↔ ∃ k : ℕ, 2 ^ k • x = 0 := Iff.rfl

/-- The odd-order subgroup `{x : F | Odd (addOrderOf x)}` of an Abelian group `F`. -/
def oddOrderSubgroup (F : Type*) [AddCommGroup F] : AddSubgroup F where
  carrier := {x : F | Odd (addOrderOf x)}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy ↦ (hx.mul hy).of_dvd_nat <| addOrderOf_dvd_of_nsmul_eq_zero <| by
    rw [smul_add, mul_comm (addOrderOf x), mul_smul, addOrderOf_nsmul_eq_zero, smul_zero,
      zero_add, mul_comm (addOrderOf y), mul_smul, addOrderOf_nsmul_eq_zero, smul_zero]
  neg_mem' := fun {_} hx ↦ by simpa [addOrderOf_neg] using hx

/-- Membership criterion for `oddOrderSubgroup F`. -/
@[simp]
theorem mem_oddOrderSubgroup_iff {F : Type*} [AddCommGroup F] {x : F} :
    x ∈ oddOrderSubgroup F ↔ Odd (addOrderOf x) := Iff.rfl

/-- **Finite Abelian splitting**: if `F` is a finite Abelian group whose `2`-primary subgroup is
isomorphic to `ZMod 2`, then its odd-order subgroup `G = oddOrderSubgroup F` contains no elements
of order `2` and `F ≃+ ZMod 2 × G`. -/
theorem finiteAbelian_equiv_zmodTwo_prod_odd {F : Type*} [AddCommGroup F] [Finite F]
    (h2 : Nonempty (twoPrimarySubgroup F ≃+ ZMod 2)) :
    (∀ g : oddOrderSubgroup F, g + g = 0 → g = 0) ∧
      Nonempty (F ≃+ ZMod 2 × oddOrderSubgroup F) := by
  refine ⟨fun g hg ↦ Subtype.ext (AddMonoid.addOrderOf_eq_one_iff.mp
    ((Nat.coprime_two_right.mpr g.2).eq_one_of_dvd (addOrderOf_dvd_of_nsmul_eq_zero
      (by rw [two_nsmul]; exact congrArg Subtype.val hg)))), ?_⟩
  let _ : Fintype F := Fintype.ofFinite F; obtain ⟨e2⟩ := h2
  set n : ℕ := Fintype.card F; set k : ℕ := n.factorization 2; set m : ℕ := ordCompl[2] n
  have hkm : 2 ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hcop2m : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two Fintype.card_ne_zero
  let φ : twoPrimarySubgroup F × oddOrderSubgroup F →+ F :=
    { toFun := fun p ↦ (p.1 : F) + (p.2 : F)
      map_zero' := by simp
      map_add' := fun p q ↦ by
        change ((p.1 : F) + (q.1 : F)) + ((p.2 : F) + (q.2 : F)) = _; abel }
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab ↦ ?_, fun x ↦ ?_⟩
    · have hdiff : ((a₁ - a₂ : twoPrimarySubgroup F) : F) = -((b₁ - b₂ : oddOrderSubgroup F) : F) :=
        eq_neg_of_add_eq_zero_left <| by
          simp only [AddSubgroup.coe_sub]
          have h0 : ((a₁ : F) + (b₁ : F)) - ((a₂ : F) + (b₂ : F)) = 0 := sub_eq_zero.mpr hab
          rw [← h0]; abel
      obtain ⟨r, hr⟩ := (a₁ - a₂).2
      have hodd : Odd (addOrderOf ((a₁ - a₂ : twoPrimarySubgroup F) : F)) := by
        rw [hdiff, addOrderOf_neg]; exact (b₁ - b₂).2
      have ha0 : ((a₁ - a₂ : twoPrimarySubgroup F) : F) = 0 := AddMonoid.addOrderOf_eq_one_iff.mp
        (((Nat.coprime_two_right.mpr hodd).pow_right r).eq_one_of_dvd
          (addOrderOf_dvd_of_nsmul_eq_zero hr))
      have hb0 : ((b₁ - b₂ : oddOrderSubgroup F) : F) = 0 := by
        rw [ha0] at hdiff; exact neg_eq_zero.mp hdiff.symm
      exact Prod.ext (sub_eq_zero.mp (Subtype.ext ha0)) (sub_eq_zero.mp (Subtype.ext hb0))
    · let u : ℤ := Nat.gcdA (2 ^ k) m; let v : ℤ := Nat.gcdB (2 ^ k) m
      have hbez : (1 : ℤ) = (2 ^ k : ℕ) * u + (m : ℕ) * v := by
        have hg := Nat.gcd_eq_gcd_ab (2 ^ k) m
        rwa [(hcop2m.pow_left k).gcd_eq_one, Nat.cast_one] at hg
      have ha_mem : (((m : ℕ) : ℤ) * v) • x ∈ twoPrimarySubgroup F := ⟨k, by
        rw [← natCast_zsmul, ← mul_zsmul,
          show ((2 ^ k : ℕ) : ℤ) * (((m : ℕ) : ℤ) * v) = v * ((n : ℕ) : ℤ) by
            rw [← hkm, Nat.cast_mul]; ring,
          mul_zsmul, natCast_zsmul, card_nsmul_eq_zero, smul_zero]⟩
      have hb_mem : (((2 ^ k : ℕ) : ℤ) * u) • x ∈ oddOrderSubgroup F :=
        (Nat.coprime_two_left.mp hcop2m).of_dvd_nat <| addOrderOf_dvd_of_nsmul_eq_zero <| by
          rw [← natCast_zsmul, ← mul_zsmul,
            show ((m : ℕ) : ℤ) * (((2 ^ k : ℕ) : ℤ) * u) = u * ((n : ℕ) : ℤ) by
              rw [← hkm, Nat.cast_mul]; ring,
            mul_zsmul, natCast_zsmul, card_nsmul_eq_zero, smul_zero]
      exact ⟨(⟨_, ha_mem⟩, ⟨_, hb_mem⟩), by
        change (((m : ℕ) : ℤ) * v) • x + (((2 ^ k : ℕ) : ℤ) * u) • x = x
        rw [← add_zsmul, add_comm, ← hbez, one_zsmul]⟩
  exact ⟨(AddEquiv.ofBijective φ hφ_bij).symm.trans
    (e2.prodCongr (AddEquiv.refl (oddOrderSubgroup F)))⟩

section RealZModTwoGroupAut

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- The topological automorphism `(t, m, g) ↦ (a * t, m, α_G g)` of `ℝ × ZMod 2 × G` for `a ≠ 0`
and an automorphism `α_G : G ≃+ G` of a discrete Abelian group `G`. -/
def realZModTwoGroupAut (a : ℝ) (ha : a ≠ 0) (α_G : G ≃+ G) :
    (ℝ × ZMod 2 × G) ≃ₜ+ (ℝ × ZMod 2 × G) where
  toFun p := (a * p.1, p.2.1, α_G p.2.2)
  invFun p := (a⁻¹ * p.1, p.2.1, α_G.symm p.2.2)
  left_inv p := by ext <;> simp [ha]
  right_inv p := by ext <;> simp [ha]
  map_add' p q := by ext <;> simp [mul_add, map_add]
  continuous_toFun := (continuous_const.mul continuous_fst).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_of_discreteTopology.comp (continuous_snd.comp continuous_snd)))
  continuous_invFun := (continuous_const.mul continuous_fst).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_of_discreteTopology.comp (continuous_snd.comp continuous_snd)))

/-- Definitional expansion of `realZModTwoGroupAut`. -/
theorem realZModTwoGroupAut_def (a : ℝ) (ha : a ≠ 0) (α_G : G ≃+ G) (p : ℝ × ZMod 2 × G) :
    realZModTwoGroupAut a ha α_G p = (a * p.1, p.2.1, α_G p.2.2) := by rfl

/-- Evaluation of `realZModTwoGroupAut a ha α_G`. -/
@[simp]
theorem realZModTwoGroupAut_apply (a : ℝ) (ha : a ≠ 0) (α_G : G ≃+ G) (p : ℝ × ZMod 2 × G) :
    realZModTwoGroupAut a ha α_G p = (a * p.1, p.2.1, α_G p.2.2) := by rfl

/-- Evaluation of `(realZModTwoGroupAut a ha α_G).symm`. -/
@[simp]
theorem realZModTwoGroupAut_symm_apply (a : ℝ) (ha : a ≠ 0) (α_G : G ≃+ G) (p : ℝ × ZMod 2 × G) :
    (realZModTwoGroupAut a ha α_G).symm p = (a⁻¹ * p.1, p.2.1, α_G.symm p.2.2) := by rfl

/-- Action of the Pontryagin adjoint of `realZModTwoGroupAut a ha α_G` on product
characters. -/
@[simp]
theorem adjointAut_realZModTwoGroupAut_apply (a : ℝ) (ha : a ≠ 0) (α_G : G ≃+ G) (s : ℝ)
    (n : ZMod 2) (h : PontryaginDual (Multiplicative G)) :
    adjointAut (realZModTwoGroupAut a ha α_G) (realZModTwoGroupChar s n h) =
      realZModTwoGroupChar (a * s) n (adjointAut (discreteContinuousAddEquiv α_G) h) :=
  PontryaginDual.ext fun x ↦ by
    rw [← ofAdd_toAdd x]; rcases x.toAdd with ⟨t, m, g⟩
    rw [adjointAut_apply, realZModTwoGroupAut_apply, realZModTwoGroupChar_apply,
      realZModTwoGroupChar_apply, adjointAut_apply, discreteContinuousAddEquiv_apply]
    congr 3; ring

end RealZModTwoGroupAut

private lemma aut_maps_odd_factor {G : Type*} [AddCommGroup G] [Finite G] [TopologicalSpace G]
    (hno2 : ∀ g : G, g + g = 0 → g = 0)
    (α : (ℝ × ZMod 2 × G) ≃ₜ+ (ℝ × ZMod 2 × G)) (g : G) :
    (α ((0 : ℝ), (0 : ZMod 2), g)).1 = 0 ∧ (α ((0 : ℝ), (0 : ZMod 2), g)).2.1 = 0 := by
  let _ : Fintype G := Fintype.ofFinite G; set k : ℕ := addOrderOf g
  have hk_pos : 0 < k := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite g)
  have hk_odd : Odd k := by
    by_contra hnot; rw [Nat.not_odd_iff_even] at hnot; obtain ⟨r, hr⟩ := hnot
    have hrg0 : r • g = 0 := hno2 _ (by rw [← add_nsmul, ← hr, addOrderOf_nsmul_eq_zero])
    exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero hrg0))
      (by omega)
  have hαk : k • α ((0 : ℝ), (0 : ZMod 2), g) = 0 := by
    rw [← map_nsmul, show k • ((0 : ℝ), (0 : ZMod 2), g) = 0 by ext <;> simp [k], map_zero]
  refine ⟨?_, ?_⟩
  · have h1 := congrArg Prod.fst hαk; simp only [Prod.smul_fst, nsmul_eq_mul, Prod.fst_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hk_pos.ne')
  · have h2 := congrArg (fun p : ℝ × ZMod 2 × G ↦ p.2.1) hαk
    simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_zero, Prod.fst_zero] at h2
    rcases zmodTwo_cases (α ((0 : ℝ), (0 : ZMod 2), g)).2.1 with h0 | h1
    · exact h0
    · exfalso; obtain ⟨r, hr⟩ := hk_odd
      rw [h1, hr, add_nsmul, one_nsmul, mul_nsmul, two_nsmul,
        show (1 : ZMod 2) + 1 = 0 by decide, smul_zero, zero_add] at h2; exact one_ne_zero h2

/-- **Classification of `Aut(ℝ × ZMod 2 × G)`**: for any finite discrete Abelian group `G`
containing no elements of order `2`, every topological automorphism of `ℝ × ZMod 2 × G` has the
form `(t, m, g) ↦ (a * t, m, α_G g)` for some `a ≠ 0` and `α_G : G ≃+ G`. -/
theorem exists_realZModTwoGroupAut_of_aut {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] (hno2 : ∀ g : G, g + g = 0 → g = 0)
    (α : (ℝ × ZMod 2 × G) ≃ₜ+ (ℝ × ZMod 2 × G)) :
    ∃ (a : ℝ) (ha : a ≠ 0) (α_G : G ≃+ G), α = realZModTwoGroupAut a ha α_G := by
  have hreal_snd : ∀ t : ℝ, (α (t, (0 : ZMod 2), (0 : G))).2 = ((0 : ZMod 2), (0 : G)) := by
    let φ : ℝ → ZMod 2 × G := fun t ↦ (α (t, (0 : ZMod 2), (0 : G))).2
    have hcl : IsClopen (φ ⁻¹' {((0 : ZMod 2), (0 : G))}) := (isClopen_discrete _).preimage <|
      continuous_snd.comp ((map_continuous α).comp
        (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
    have h0 : (0 : ℝ) ∈ φ ⁻¹' {((0 : ZMod 2), (0 : G))} := by change (α 0).2 = 0; simp
    rcases isClopen_iff.mp hcl with h | h
    · rw [h] at h0; exact False.elim h0
    · intro t; exact show t ∈ φ ⁻¹' {((0 : ZMod 2), (0 : G))} by rw [h]; trivial
  have horder2 : α ((0 : ℝ), (1 : ZMod 2), (0 : G)) = ((0 : ℝ), (1 : ZMod 2), (0 : G)) := by
    have h2 : α ((0 : ℝ), (1 : ZMod 2), (0 : G)) + α ((0 : ℝ), (1 : ZMod 2), (0 : G)) = 0 := by
      rw [← map_add, show ((0 : ℝ), (1 : ZMod 2), (0 : G)) + (0, 1, 0) = 0 by
        ext <;> simp [show (1 : ZMod 2) + 1 = 0 by decide], map_zero]
    have hne : α ((0 : ℝ), (1 : ZMod 2), (0 : G)) ≠ 0 := fun h0 ↦ one_ne_zero
      (congrArg (fun p : ℝ × ZMod 2 × G ↦ p.2.1) (α.injective (h0.trans (map_zero α).symm)))
    have hfst : (α ((0 : ℝ), (1 : ZMod 2), (0 : G))).1 = 0 := by
      have h1 := congrArg Prod.fst h2; simp only [Prod.fst_add, Prod.fst_zero] at h1; linarith
    have hG : (α ((0 : ℝ), (1 : ZMod 2), (0 : G))).2.2 = 0 :=
      hno2 _ (by simpa using congrArg (fun p : ℝ × ZMod 2 × G ↦ p.2.2) h2)
    rcases zmodTwo_cases (α ((0 : ℝ), (1 : ZMod 2), (0 : G))).2.1 with hm0 | hm1
    · exact absurd (Prod.ext hfst (Prod.ext hm0 hG)) hne
    · exact Prod.ext hfst (Prod.ext hm1 hG)
  let f : ℝ →+ ℝ :=
    { toFun := fun t ↦ (α (t, (0 : ZMod 2), (0 : G))).1
      map_zero' := by change (α 0).1 = 0; simp
      map_add' := fun t₁ t₂ ↦ by
        rw [show (t₁ + t₂, (0 : ZMod 2), (0 : G)) = (t₁, 0, 0) + (t₂, 0, 0) by ext <;> simp,
          map_add, Prod.fst_add] }
  have hf_mul : ∀ t : ℝ, f t = f 1 * t := fun t ↦ by
    have hf_cont : Continuous f := continuous_fst.comp ((map_continuous α).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
    simpa [smul_eq_mul, mul_comm] using (f.toRealLinearMap hf_cont).map_smul t (1 : ℝ)
  have ha0 : f 1 ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Prod.fst
    (α.injective ((Prod.ext h0 (hreal_snd 1)).trans (map_zero α).symm)))
  have hG_α := aut_maps_odd_factor hno2 α; have hG_αs := aut_maps_odd_factor hno2 α.symm
  let α_G : G ≃+ G :=
    { toFun := fun g ↦ (α ((0 : ℝ), (0 : ZMod 2), g)).2.2
      invFun := fun g ↦ (α.symm ((0 : ℝ), (0 : ZMod 2), g)).2.2
      left_inv := fun g ↦ by
        dsimp only; rw [show ((0 : ℝ), (0 : ZMod 2), (α ((0 : ℝ), (0 : ZMod 2), g)).2.2) =
          α (0, 0, g) from Prod.ext (hG_α g).1.symm (Prod.ext (hG_α g).2.symm rfl),
          α.symm_apply_apply]
      right_inv := fun g ↦ by
        dsimp only; rw [show ((0 : ℝ), (0 : ZMod 2), (α.symm ((0 : ℝ), (0 : ZMod 2), g)).2.2) =
          α.symm (0, 0, g) from Prod.ext (hG_αs g).1.symm (Prod.ext (hG_αs g).2.symm rfl),
          α.apply_symm_apply]
      map_add' := fun g₁ g₂ ↦ by
        rw [show ((0 : ℝ), (0 : ZMod 2), g₁ + g₂) = ((0 : ℝ), 0, g₁) + ((0 : ℝ), 0, g₂) by
          ext <;> simp, map_add, Prod.snd_add, Prod.snd_add] }
  have hα_m : ∀ m : ZMod 2, α ((0 : ℝ), m, (0 : G)) = ((0 : ℝ), m, (0 : G)) := fun m ↦ by
    rcases zmodTwo_cases m with rfl | rfl <;> [exact map_zero α; exact horder2]
  refine ⟨f 1, ha0, α_G, ?_⟩
  ext ⟨t, m, g⟩ <;>
    rw [show (t, m, g) = ((t, (0 : ZMod 2), (0 : G)) + ((0 : ℝ), m, (0 : G))) +
      ((0 : ℝ), (0 : ZMod 2), g) by ext <;> simp, map_add, map_add]
  · simp only [Prod.fst_add, hα_m m]; change f t + 0 + (α ((0 : ℝ), (0 : ZMod 2), g)).1 = _
    rw [hf_mul t, (hG_α g).1]; simp
  · simp [congrArg Prod.fst (hreal_snd t), hα_m m, (hG_α g).2]
  · simp [congrArg Prod.snd (hreal_snd t), hα_m m, α_G]

/-- Canonical subgroup embedding `ℝ × ZMod 2 →+ ℝ × ZMod 2 × G` sending `(t, m) ↦ (t, m, 0)`. -/
def embedRealZModTwo (G : Type*) [AddCommGroup G] : ℝ × ZMod 2 →+ ℝ × ZMod 2 × G where
  toFun p := (p.1, p.2, 0)
  map_zero' := by simp
  map_add' p q := by ext <;> simp

/-- Definitional expansion of `embedRealZModTwo`. -/
theorem embedRealZModTwo_def (G : Type*) [AddCommGroup G] (p : ℝ × ZMod 2) :
    embedRealZModTwo G p = (p.1, p.2, 0) := by rfl

/-- Evaluation of `embedRealZModTwo G`. -/
@[simp]
theorem embedRealZModTwo_apply (G : Type*) [AddCommGroup G] (p : ℝ × ZMod 2) :
    embedRealZModTwo G p = (p.1, p.2, 0) := by rfl

/-- Continuity of `embedRealZModTwo G`. -/
theorem continuous_embedRealZModTwo (G : Type*) [AddCommGroup G] [TopologicalSpace G] :
    Continuous (embedRealZModTwo G) :=
  continuous_fst.prodMk (continuous_snd.prodMk continuous_const)

/-- Measurability of `embedRealZModTwo G`. -/
theorem measurable_embedRealZModTwo (G : Type*) [AddCommGroup G] [MeasurableSpace G] :
    Measurable (embedRealZModTwo G) :=
  measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

private lemma aestronglyMeasurable_realZModTwoGroupChar {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure (ℝ × ZMod 2 × G))
    (s : ℝ) (n : ZMod 2) (h : PontryaginDual (Multiplicative G)) :
    AEStronglyMeasurable (fun p : ℝ × ZMod 2 × G ↦
      (realZModTwoGroupChar s n h (Multiplicative.ofAdd p) : ℂ)) μ :=
  (continuous_subtype_val.comp
    ((map_continuous (realZModTwoGroupChar s n h)).comp continuous_ofAdd)).aestronglyMeasurable

/-- Characteristic function of a measure pushed forward along `embedRealZModTwo G`. -/
theorem pontryaginCharFun_map_embedRealZModTwo {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (γ : Measure (ℝ × ZMod 2))
    (s : ℝ) (n : ZMod 2) (h : PontryaginDual (Multiplicative G)) :
    (γ.map (embedRealZModTwo G)).pontryaginCharFun (realZModTwoGroupChar s n h) =
      γ.pontryaginCharFun (realZModTwoChar s n) := by
  rw [Measure.pontryaginCharFun_apply, Measure.pontryaginCharFun_apply,
    integral_map (measurable_embedRealZModTwo G).aemeasurable
      (aestronglyMeasurable_realZModTwoGroupChar _ s n h)]
  exact integral_congr_ae (.of_forall fun ⟨t, m⟩ ↦ by
    simp [realZModTwoGroupChar_apply, realZModTwoChar_apply])

/-- Canonical subgroup embedding `ZMod 2 →+ ℝ × ZMod 2 × G` sending `m ↦ (0, m, 0)`. -/
def embedZModTwo (G : Type*) [AddCommGroup G] : ZMod 2 →+ ℝ × ZMod 2 × G where
  toFun m := (0, m, 0)
  map_zero' := by simp
  map_add' m₁ m₂ := by ext <;> simp

/-- Definitional expansion of `embedZModTwo`. -/
theorem embedZModTwo_def (G : Type*) [AddCommGroup G] (m : ZMod 2) :
    embedZModTwo G m = (0, m, 0) := by rfl

/-- Evaluation of `embedZModTwo G`. -/
@[simp]
theorem embedZModTwo_apply (G : Type*) [AddCommGroup G] (m : ZMod 2) :
    embedZModTwo G m = (0, m, 0) := by rfl

/-- Continuity of `embedZModTwo G`. -/
theorem continuous_embedZModTwo (G : Type*) [AddCommGroup G] [TopologicalSpace G] :
    Continuous (embedZModTwo G) :=
  continuous_const.prodMk (continuous_id.prodMk continuous_const)

/-- Measurability of `embedZModTwo G`. -/
theorem measurable_embedZModTwo (G : Type*) [AddCommGroup G] [MeasurableSpace G] :
    Measurable (embedZModTwo G) :=
  measurable_const.prodMk (measurable_id.prodMk measurable_const)

/-- Characteristic function of a measure pushed forward along `embedZModTwo G`. -/
theorem pontryaginCharFun_map_embedZModTwo {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (ϑ : Measure (ZMod 2))
    (s : ℝ) (n : ZMod 2) (h : PontryaginDual (Multiplicative G)) :
    (ϑ.map (embedZModTwo G)).pontryaginCharFun (realZModTwoGroupChar s n h) =
      ϑ.pontryaginCharFun (zmodTwoChar n) := by
  rw [Measure.pontryaginCharFun_apply, Measure.pontryaginCharFun_apply,
    integral_map (measurable_embedZModTwo G).aemeasurable
      (aestronglyMeasurable_realZModTwoGroupChar _ s n h)]
  exact integral_congr_ae (.of_forall fun m ↦ by
    simp [realZModTwoGroupChar_apply, zmodTwoChar_apply])

end LinearFormsAndStructure

/-! ### Part 2: Theorem 3.1 (`\label{th1}`) — Proof Helpers (Steps 1–8) -/

section MainTheoremHelpers

private def zeroFstHom (G : Type*) [AddCommGroup G] [TopologicalSpace G] :
    (ℝ × ZMod 2 × G) →ₜ+ (ℝ × ZMod 2 × G) :=
  (ContinuousAddMonoidHom.inr ℝ (ZMod 2 × G)).comp (ContinuousAddMonoidHom.snd ℝ (ZMod 2 × G))

section BasicHelpers

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

private def zmodTwoGroupChar (n : ZMod 2) (h : PontryaginDual (Multiplicative G)) :
    PontryaginDual (Multiplicative (ZMod 2 × G)) where
  toFun x := zmodTwoChar n (Multiplicative.ofAdd x.toAdd.1) * h (Multiplicative.ofAdd x.toAdd.2)
  map_one' := by simp
  map_mul' x y := by
    change zmodTwoChar n (Multiplicative.ofAdd (x.toAdd.1 + y.toAdd.1)) *
        h (Multiplicative.ofAdd (x.toAdd.2 + y.toAdd.2)) = _
    rw [ofAdd_add, ofAdd_add, map_mul, map_mul]; ac_rfl
  continuous_toFun :=
    ((map_continuous (zmodTwoChar n)).comp
      (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd))).mul
    ((map_continuous h).comp (continuous_ofAdd.comp (continuous_snd.comp continuous_toAdd)))

private lemma realGroupChar_zmodTwoGroupChar (s : ℝ) (n : ZMod 2)
    (h : PontryaginDual (Multiplicative G)) :
    realGroupChar s (zmodTwoGroupChar n h) = realZModTwoGroupChar s n h := by
  refine PontryaginDual.ext fun x ↦ ?_; rw [← ofAdd_toAdd x]; rcases x.toAdd with ⟨t, m, g⟩
  rw [realGroupChar_apply, realZModTwoGroupChar_apply]
  change Circle.exp (s * t) *
    (zmodTwoChar n (Multiplicative.ofAdd m) * h (Multiplicative.ofAdd g)) = _
  rw [zmodTwoChar_apply, mul_assoc]

private lemma adjointAut_neg_discrete [DiscreteTopology G]
    (h : PontryaginDual (Multiplicative G)) :
    adjointAut (discreteContinuousAddEquiv (AddEquiv.neg G)) h = h⁻¹ :=
  PontryaginDual.ext fun x ↦ by
    rw [← ofAdd_toAdd x, adjointAut_apply, discreteContinuousAddEquiv_apply, AddEquiv.neg_apply,
      ofAdd_neg, map_inv, PontryaginDual.inv_apply]

private abbrev HeydeZeroEq [MeasurableSpace G] (θ₁ θ₂ : Measure (ℝ × ZMod 2 × G)) : Prop :=
  ∀ (n₁ n₂ : ZMod 2) (h₁ h₂ : PontryaginDual (Multiplicative G)),
    θ₁.pontryaginCharFun (realZModTwoGroupChar 0 (n₁ + n₂) (h₁ * h₂)) *
        θ₂.pontryaginCharFun (realZModTwoGroupChar 0 (n₁ + n₂) (h₁ * h₂⁻¹)) =
      θ₁.pontryaginCharFun (realZModTwoGroupChar 0 (n₁ + n₂) (h₁ * h₂⁻¹)) *
        θ₂.pontryaginCharFun (realZModTwoGroupChar 0 (n₁ + n₂) (h₁ * h₂))

private abbrev ThetaDecomp [MeasurableSpace G]
    (α_G : G ≃+ G) (θ₁ θ₂ : Measure (ℝ × ZMod 2 × G)) : Prop :=
  ∃ (γ₁ γ₂ : Measure (ℝ × ZMod 2)) (ω₁ ω₂ : Measure (ℝ × ZMod 2 × G)),
    InClassTheta γ₁ ∧ InClassTheta γ₂ ∧
    IsProbabilityMeasure ω₁ ∧ IsProbabilityMeasure ω₂ ∧
    ω₁ {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧
    ω₂ {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧
    ((∃ (ϑ₂ : Measure (ZMod 2)), IsProbabilityMeasure ϑ₂ ∧ ω₁ = ω₂ ∗ ϑ₂.map (embedZModTwo G)) ∨
      (∃ (ϑ₁ : Measure (ZMod 2)), IsProbabilityMeasure ϑ₁ ∧ ω₂ = ω₁ ∗ ϑ₁.map (embedZModTwo G))) ∧
    θ₁ = γ₁.map (embedRealZModTwo G) ∗ ω₁ ∧ θ₂ = γ₂.map (embedRealZModTwo G) ∗ ω₂

private lemma zeroFstHom_char (s : ℝ) (n : ZMod 2) (h : PontryaginDual (Multiplicative G)) :
    PontryaginDual.map (zeroFstHom G).toMultiplicative (realZModTwoGroupChar s n h) =
      realZModTwoGroupChar 0 n h :=
  PontryaginDual.ext fun x ↦ by
    rw [← ofAdd_toAdd x]; rcases x.toAdd with ⟨t, m, g⟩; simp [zeroFstHom]

private lemma map_zeroFstHom_fst_zero [MeasurableSpace G] [BorelSpace G]
    (θ : Measure (ℝ × ZMod 2 × G)) : (θ.map (zeroFstHom G)) {p | p.1 = 0}ᶜ = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ZMod 2 × G | p.1 = 0}ᶜ :=
    ((measurableSet_singleton (0 : ℝ)).preimage measurable_fst).compl
  rw [Measure.map_apply (map_continuous (zeroFstHom G)).measurable hmeas,
    show (zeroFstHom G) ⁻¹' {p : ℝ × ZMod 2 × G | p.1 = 0}ᶜ = ∅ by ext ⟨t, m, g⟩; simp [zeroFstHom],
    measure_empty]

private lemma map_zeroFstHom_charFun_ne [MeasurableSpace G] [BorelSpace G]
    {θ : Measure (ℝ × ZMod 2 × G)} (hne : ∀ y, θ.pontryaginCharFun y ≠ 0)
    (y : PontryaginDual (Multiplicative (ℝ × ZMod 2 × G))) :
    (θ.map (zeroFstHom G)).pontryaginCharFun y ≠ 0 := by
  obtain ⟨⟨s, n, h⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar y
  dsimp only; rw [Measure.pontryaginCharFun_map, zeroFstHom_char]; exact hne _

private lemma measurableSet_fst_zero_kerOneAdd_compl [DiscreteTopology G] [MeasurableSpace G]
    [BorelSpace G] (α_G : G ≃+ G) :
    MeasurableSet {p : ℝ × ZMod 2 × G | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ :=
  (((measurableSet_singleton (0 : ℝ)).preimage measurable_fst).inter
    ((isOpen_discrete _).measurableSet.preimage (measurable_snd.comp measurable_snd))).compl

private lemma pontryaginCharFun_tauDiscreteMeasure [Fintype G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G] {a b : G → ℝ} (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g)
    (s : ℝ) (n : ZMod 2) (h : PontryaginDual (Multiplicative G)) :
    (tauDiscreteMeasure a b).pontryaginCharFun (realZModTwoGroupChar s n h) =
      ∑ g : G, (((a g + (-1 : ℝ) ^ n.val * b g : ℝ) : ℂ) * (h (Multiplicative.ofAdd g) : ℂ)) := by
  let χ := realZModTwoGroupChar s n h
  let f : ℝ × ZMod 2 × G → ℂ := fun p ↦ (χ (Multiplicative.ofAdd p) : ℂ)
  have hf_int : ∀ (μ : Measure (ℝ × ZMod 2 × G)) [IsFiniteMeasure μ], Integrable f μ := fun μ _ ↦
    (integrable_const (1 : ℝ)).mono'
      (continuous_subtype_val.comp ((map_continuous χ).comp continuous_ofAdd)).aestronglyMeasurable
      (.of_forall fun p ↦ by simp [f])
  have hsum : ∀ (t : Finset G) (w : G → ℝ) (m₀ : ZMod 2), (∀ g, 0 ≤ w g) →
      IsFiniteMeasure (∑ g ∈ t, ENNReal.ofReal (w g) • Measure.dirac ((0 : ℝ), m₀, g)) ∧
      ∫ p, f p ∂(∑ g ∈ t, ENNReal.ofReal (w g) • Measure.dirac ((0 : ℝ), m₀, g)) =
        ∑ g ∈ t, (w g : ℂ) * (f ((0 : ℝ), m₀, g)) := by
    classical
    intro t w m₀ hw; induction t using Finset.induction with
    | empty => exact ⟨by simp only [Finset.sum_empty]; infer_instance, by simp⟩
    | insert g₀ t hg₀ ih =>
      obtain ⟨hfin_t, hint_t⟩ := ih
      have _ : IsFiniteMeasure (ENNReal.ofReal (w g₀) • Measure.dirac ((0 : ℝ), m₀, g₀)) :=
        ⟨by simp [ENNReal.ofReal_lt_top]⟩
      refine ⟨⟨by rw [Finset.sum_insert hg₀, add_apply]
                  exact ENNReal.add_lt_top.mpr ⟨by simp [ENNReal.ofReal_lt_top], hfin_t.1⟩⟩, ?_⟩
      rw [Finset.sum_insert hg₀, Finset.sum_insert hg₀,
        integral_add_measure (hf_int _) (hf_int _), hint_t, integral_smul_measure,
        integral_dirac, ENNReal.toReal_ofReal (hw g₀), Complex.real_smul]
  obtain ⟨_, ha_int⟩ := hsum Finset.univ a 0 ha; obtain ⟨_, hb_int⟩ := hsum Finset.univ b 1 hb
  rw [Measure.pontryaginCharFun_apply]; change ∫ p, f p ∂(tauDiscreteMeasure a b) = _
  rw [tauDiscreteMeasure_def, integral_add_measure (hf_int _) (hf_int _), ha_int, hb_int,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [f, χ, realZModTwoGroupChar_coe_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul, ZMod.val_zero, zero_mul, pow_zero, ZMod.val_one]; push_cast; ring

private lemma dual_sq_surjective_of_no_order_two [Finite G] (hno2 : ∀ g : G, g + g = 0 → g = 0) :
    Function.Surjective (fun k : PontryaginDual (Multiplicative G) ↦ k * k) := by
  let _ : Fintype G := Fintype.ofFinite G
  have hodd : Odd (Fintype.card G) := by
    by_contra hnot; rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hnot
    obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card 2 hnot
    have hg0 : g = 0 := hno2 g (by rw [← two_nsmul, ← hg, addOrderOf_nsmul_eq_zero])
    rw [hg0, addOrderOf_zero] at hg; omega
  obtain ⟨r, hr⟩ := hodd; intro h; refine ⟨h ^ (r + 1), ?_⟩
  have hpow_eval : ∀ (m : ℕ) (x : Multiplicative G), (h ^ m) x = h x ^ m := fun m x ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, PontryaginDual.mul_apply, ih]
  have hpow_card : h ^ (Fintype.card G) = 1 := PontryaginDual.ext fun x ↦ by
    rw [← ofAdd_toAdd x, hpow_eval, PontryaginDual.one_apply, ← map_pow, ← ofAdd_nsmul,
      card_nsmul_eq_zero, ofAdd_zero, map_one]
  calc h ^ (r + 1) * h ^ (r + 1) = h ^ (2 * r + 1 + 1) := by rw [← pow_add]; congr 1; omega
    _ = h ^ (Fintype.card G) * h := by rw [pow_succ, ← hr]
    _ = h := by rw [hpow_card, one_mul]

private lemma kappa_ne_zero_of_marg [MeasurableSpace G] {θ : Measure (ℝ × ZMod 2 × G)}
    {σ σ' m m' κ : ℝ} (hne : ∀ y, θ.pontryaginCharFun y ≠ 0)
    (hm : ∀ s n, θ.pontryaginCharFun (realZModTwoGroupChar s n 1) =
      phiGaussianZModTwo σ σ' m m' κ s n) : (κ : ℂ) ≠ 0 := by
  have h0 := hm 0 1
  simp only [phiGaussianZModTwo_one, Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero,
    add_zero, Complex.exp_zero, mul_one] at h0
  rw [← h0]; exact hne _

end BasicHelpers

private lemma quadratic_params_balance {σ₁ σ₂ m₁ m₂ a : ℝ}
    (h : ∀ s₁ s₂ : ℝ,
      Complex.exp (-(σ₁ : ℂ) * ((s₁ + s₂ : ℝ) : ℂ) ^ 2 +
          Complex.I * (m₁ : ℂ) * ((s₁ + s₂ : ℝ) : ℂ)) *
        Complex.exp (-(σ₂ : ℂ) * ((s₁ + a * s₂ : ℝ) : ℂ) ^ 2 +
          Complex.I * (m₂ : ℂ) * ((s₁ + a * s₂ : ℝ) : ℂ)) =
      Complex.exp (-(σ₁ : ℂ) * ((s₁ - s₂ : ℝ) : ℂ) ^ 2 +
          Complex.I * (m₁ : ℂ) * ((s₁ - s₂ : ℝ) : ℂ)) *
        Complex.exp (-(σ₂ : ℂ) * ((s₁ - a * s₂ : ℝ) : ℂ) ^ 2 +
          Complex.I * (m₂ : ℂ) * ((s₁ - a * s₂ : ℝ) : ℂ))) :
    σ₁ + a * σ₂ = 0 ∧ m₁ + a * m₂ = 0 := by
  let Q : ℝ → ℝ → ℝ → ℂ := fun σ m u ↦ -(σ : ℂ) * (u : ℂ) ^ 2 + Complex.I * (m : ℂ) * (u : ℂ)
  have hdiff : ∀ s₁ s₂ : ℝ, -4 * ((σ₁ + a * σ₂ : ℝ) : ℂ) * (s₁ : ℂ) * (s₂ : ℂ) +
      2 * Complex.I * ((m₁ + a * m₂ : ℝ) : ℂ) * (s₂ : ℂ) = 0 := fun s₁ s₂ ↦ by
    let ψ : ℝ → ℂ := fun t ↦ -4 * ((σ₁ + a * σ₂ : ℝ) : ℂ) * (s₁ : ℂ) * (t : ℂ) +
      2 * Complex.I * ((m₁ + a * m₂ : ℝ) : ℂ) * (t : ℂ)
    have hψ_exp : ∀ t : ℝ, Complex.exp (ψ t) = Complex.exp 0 := fun t ↦ by
      have ht : Complex.exp (Q σ₁ m₁ (s₁ + t) + Q σ₂ m₂ (s₁ + a * t)) =
          Complex.exp (Q σ₁ m₁ (s₁ - t) + Q σ₂ m₂ (s₁ - a * t)) := by
        simpa [Q, Complex.exp_add] using h s₁ t
      have hsub : (Q σ₁ m₁ (s₁ + t) + Q σ₂ m₂ (s₁ + a * t)) -
          (Q σ₁ m₁ (s₁ - t) + Q σ₂ m₂ (s₁ - a * t)) = ψ t := by dsimp only [Q, ψ]; push_cast; ring
      rw [← hsub, Complex.exp_sub, ht, div_self (Complex.exp_ne_zero _), Complex.exp_zero]
    exact congrFun (continuous_eq_of_exp_eq_of_zero (ψ₁ := ψ) (ψ₂ := fun _ ↦ 0)
      (by unfold ψ; fun_prop) continuous_const hψ_exp (by simp [ψ])) s₂
  have hm : m₁ + a * m₂ = 0 := by
    have h01 := hdiff 0 1
    simp only [Complex.ofReal_zero, mul_zero, Complex.ofReal_one, mul_one, zero_add] at h01
    exact Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp h01).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have hσ : σ₁ + a * σ₂ = 0 := by
    have h11 := hdiff 1 1; rw [hm] at h11
    simp only [Complex.ofReal_zero, mul_zero, Complex.ofReal_one, mul_one, add_zero] at h11
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h11).resolve_left (by norm_num))
  exact ⟨hσ, hm⟩

section FiniteGHelpers

variable {G : Type*} [AddCommGroup G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma isProbabilityMeasure_conv_dirac (μ : Measure (ℝ × ZMod 2 × G))
    [IsProbabilityMeasure μ] (x : ℝ × ZMod 2 × G) :
    IsProbabilityMeasure (μ ∗ Measure.dirac x) := by
  rw [Measure.conv_comm, Measure.dirac_conv]; infer_instance

private lemma conv_dirac_charFun_ne {μ : Measure (ℝ × ZMod 2 × G)} [IsProbabilityMeasure μ]
    (x : ℝ × ZMod 2 × G) (hne : ∀ y, μ.pontryaginCharFun y ≠ 0)
    (y : PontryaginDual (Multiplicative (ℝ × ZMod 2 × G))) :
    (μ ∗ Measure.dirac x).pontryaginCharFun y ≠ 0 := by
  rw [Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_dirac]
  exact mul_ne_zero (hne y) (Circle.coe_ne_zero _)

private lemma negAut_heyde_zmodTwo_factor (hno2 : ∀ g : G, g + g = 0 → g = 0)
    {ω₁ ω₂ : Measure (ℝ × ZMod 2 × G)} [IsProbabilityMeasure ω₁] [IsProbabilityMeasure ω₂]
    (hω₁_ne : ∀ y, ω₁.pontryaginCharFun y ≠ 0) (hω₂_ne : ∀ y, ω₂.pontryaginCharFun y ≠ 0)
    (hheyde : heydeEq (negAut (ℝ × ZMod 2 × G)) ω₁ ω₂) :
    (∃ (ϑ₂ : Measure (ZMod 2)), IsProbabilityMeasure ϑ₂ ∧ ω₁ = ω₂ ∗ ϑ₂.map (embedZModTwo G)) ∨
      (∃ (ϑ₁ : Measure (ZMod 2)), IsProbabilityMeasure ϑ₁ ∧ ω₂ = ω₁ ∗ ϑ₁.map (embedZModTwo G)) := by
  have hp_ne : ((0 : ℝ), (1 : ZMod 2), (0 : G)) ≠ 0 :=
    fun h ↦ one_ne_zero (congrArg (fun q : ℝ × ZMod 2 × G ↦ q.2.1) h)
  have hp_two : ((0 : ℝ), (1 : ZMod 2), (0 : G)) + (0, 1, 0) = 0 := by
    ext <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]
  have hp_uniq : ∀ x : ℝ × ZMod 2 × G, x ≠ 0 → x + x = 0 → x = (0, 1, 0) := by
    rintro ⟨t, m, g⟩ hne h2
    have ht : t = 0 := by
      have h1 := congrArg Prod.fst h2; simp only [Prod.fst_add, Prod.fst_zero] at h1; linarith
    have hg : g = 0 := hno2 g (by simpa using congrArg (fun q : ℝ × ZMod 2 × G ↦ q.2.2) h2)
    rcases zmodTwo_cases m with rfl | rfl
    · exact absurd (Prod.ext ht (Prod.ext rfl hg) : (t, (0 : ZMod 2), g) = 0) hne
    · exact Prod.ext ht (Prod.ext rfl hg)
  have hlift : ∀ (δ : Measure (ℝ × ZMod 2 × G)) [IsProbabilityMeasure δ],
      δ (AddSubgroup.zmultiples ((0 : ℝ), (1 : ZMod 2), (0 : G)) : Set _)ᶜ = 0 →
      ∃ (ϑ : Measure (ZMod 2)), IsProbabilityMeasure ϑ ∧ δ = ϑ.map (embedZModTwo G) := by
    intro δ _ hδ; let projZ : ℝ × ZMod 2 × G → ZMod 2 := fun p ↦ p.2.1
    have hprojZ : Measurable projZ := measurable_fst.comp measurable_snd
    refine ⟨δ.map projZ, inferInstance, ?_⟩
    have hcomp_ae : (embedZModTwo G ∘ projZ) =ᵐ[δ] id := by
      filter_upwards [mem_ae_iff.mpr hδ] with p hp
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hp
      rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [add_zsmul, ← zsmul_add, hp_two, smul_zero]; simp [projZ]
      · rw [add_zsmul, two_mul, add_zsmul, ← zsmul_add, hp_two, smul_zero, zero_add, one_zsmul]
        simp [projZ]
    rw [Measure.map_map (measurable_embedZModTwo G) hprojZ,
      Measure.map_congr hcomp_ae, Measure.map_id]
  rcases (heydeEq_negAut_iff_exists_orderTwo_factor hp_ne hp_two hp_uniq hω₁_ne hω₂_ne).mp
      hheyde with ⟨δ₂, _, hδ₂_supp, hEq⟩ | ⟨δ₁, _, hδ₁_supp, hEq⟩
  · left; obtain ⟨ϑ₂, hϑ₂_p, rfl⟩ := hlift δ₂ hδ₂_supp; exact ⟨ϑ₂, hϑ₂_p, hEq⟩
  · right; obtain ⟨ϑ₁, hϑ₁_p, rfl⟩ := hlift δ₁ hδ₁_supp; exact ⟨ϑ₁, hϑ₁_p, hEq⟩

private lemma exists_zmodTwo_factor_of_ae_fst_zero_heyde (hno2 : ∀ g : G, g + g = 0 → g = 0)
    {τ₁ τ₂ : Measure (ℝ × ZMod 2 × G)} [IsProbabilityMeasure τ₁] [IsProbabilityMeasure τ₂]
    (hτ₁_ne : ∀ y, τ₁.pontryaginCharFun y ≠ 0) (hτ₂_ne : ∀ y, τ₂.pontryaginCharFun y ≠ 0)
    (hτ₁_fst : τ₁ {p | p.1 = 0}ᶜ = 0) (hτ₂_fst : τ₂ {p | p.1 = 0}ᶜ = 0)
    (hheyde0 : HeydeZeroEq τ₁ τ₂) :
    (∃ (ϑ₂ : Measure (ZMod 2)), IsProbabilityMeasure ϑ₂ ∧ τ₁ = τ₂ ∗ ϑ₂.map (embedZModTwo G)) ∨
      (∃ (ϑ₁ : Measure (ZMod 2)), IsProbabilityMeasure ϑ₁ ∧ τ₂ = τ₁ ∗ ϑ₁.map (embedZModTwo G)) := by
  have hchar0 : ∀ (τ : Measure (ℝ × ZMod 2 × G)), τ {p | p.1 = 0}ᶜ = 0 →
      ∀ s n h, τ.pontryaginCharFun (realZModTwoGroupChar s n h) =
        τ.pontryaginCharFun (realZModTwoGroupChar 0 n h) := fun τ h0 s n h ↦ by
    rw [Measure.pontryaginCharFun_apply, Measure.pontryaginCharFun_apply]
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.mpr h0] with ⟨t, m, g⟩ ht; simp [show t = 0 from ht]
  refine negAut_heyde_zmodTwo_factor hno2 hτ₁_ne hτ₂_ne ?_
  rw [heydeEq_def]; intro u v
  obtain ⟨⟨s₁, n₁, h₁⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar u
  obtain ⟨⟨s₂, n₂, h₂⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar v; dsimp only
  simp only [adjointAut_neg, inv_inv, realZModTwoGroupChar_inv, ← realZModTwoGroupChar_mul,
    hchar0 τ₁ hτ₁_fst, hchar0 τ₂ hτ₂_fst]
  exact hheyde0 n₁ n₂ h₁ h₂

/-- Reduction of `α_G` to negation on `kerOneAdd α_G`: project to `G`, apply odd-order finite
Abelian Heyde factorization, and shift by `(0, 0, -g_j)` so the shifted distributions are
supported in `ℝ × ZMod 2 × kerOneAdd α_G`. -/
private lemma step1_reduce_to_kerOneAdd_neg (hno2 : ∀ g : G, g + g = 0 → g = 0)
    {a : ℝ} (ha0 : a ≠ 0) (α_G : G ≃+ G)
    {μ₁ μ₂ : Measure (ℝ × ZMod 2 × G)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_ne : ∀ y, μ₁.pontryaginCharFun y ≠ 0) (hμ₂_ne : ∀ y, μ₂.pontryaginCharFun y ≠ 0)
    (hheyde : heydeEq (realZModTwoGroupAut a ha0 α_G) μ₁ μ₂) :
    ∃ (θ₁ θ₂ : Measure (ℝ × ZMod 2 × G)) (_ : IsProbabilityMeasure θ₁)
      (_ : IsProbabilityMeasure θ₂) (g₁ g₂ : G),
      (∀ y, θ₁.pontryaginCharFun y ≠ 0) ∧ (∀ y, θ₂.pontryaginCharFun y ≠ 0) ∧
      θ₁ {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧ θ₂ {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧
      μ₁ = θ₁ ∗ Measure.dirac (0, 0, g₁) ∧ μ₂ = θ₂ ∗ Measure.dirac (0, 0, g₂) ∧
      heydeEq (realZModTwoGroupAut a ha0 (AddEquiv.neg G)) θ₁ θ₂ := by
  let projG : (ℝ × ZMod 2 × G) →ₜ+ G :=
    (ContinuousAddMonoidHom.snd (ZMod 2) G).comp (ContinuousAddMonoidHom.snd ℝ (ZMod 2 × G))
  have hG_char : ∀ (μ : Measure (ℝ × ZMod 2 × G)) (h : PontryaginDual (Multiplicative G)),
      (μ.map projG).pontryaginCharFun h = μ.pontryaginCharFun (realZModTwoGroupChar 0 0 h) :=
    fun μ h ↦ by
      rw [Measure.pontryaginCharFun_map]; congr 1
      exact PontryaginDual.ext fun x ↦ by
        rw [← ofAdd_toAdd x]; rcases x.toAdd with ⟨t, m, g⟩; simp [projG]
  have hG_heyde : heydeEq (discreteContinuousAddEquiv α_G) (μ₁.map projG) (μ₂.map projG) := by
    rw [heydeEq_def]; intro h₁ h₂
    have hspec := (heydeEq_def _ _ _).mp hheyde
      (realZModTwoGroupChar 0 0 h₁) (realZModTwoGroupChar 0 0 h₂)
    simp only [adjointAut_realZModTwoGroupAut_apply, mul_zero, realZModTwoGroupChar_inv,
      ← realZModTwoGroupChar_mul, neg_zero, add_zero] at hspec
    rwa [hG_char, hG_char, hG_char, hG_char]
  obtain ⟨ωG, _, g₁, g₂, hωG_supp, hμ₁G, hμ₂G, hbal⟩ :=
    finiteAbelian_odd_heyde_charFun_factor_balanced hno2 α_G
      (fun h ↦ by rw [hG_char]; exact hμ₁_ne _) (fun h ↦ by rw [hG_char]; exact hμ₂_ne _) hG_heyde
  let θ₁ : Measure (ℝ × ZMod 2 × G) := μ₁ ∗ Measure.dirac ((0 : ℝ), (0 : ZMod 2), -g₁)
  let θ₂ : Measure (ℝ × ZMod 2 × G) := μ₂ ∗ Measure.dirac ((0 : ℝ), (0 : ZMod 2), -g₂)
  have hθ₁_prob : IsProbabilityMeasure θ₁ := isProbabilityMeasure_conv_dirac μ₁ _
  have hθ₂_prob : IsProbabilityMeasure θ₂ := isProbabilityMeasure_conv_dirac μ₂ _
  have hθ_supp : ∀ (μ : Measure (ℝ × ZMod 2 × G)) [IsProbabilityMeasure μ] (g : G),
      μ.map projG = ωG ∗ Measure.dirac g →
      (μ ∗ Measure.dirac ((0 : ℝ), (0 : ZMod 2), -g)) {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 := by
    intro μ _ g hmap; have _ := isProbabilityMeasure_conv_dirac μ ((0 : ℝ), (0 : ZMod 2), -g)
    have hproj_eq : (μ ∗ Measure.dirac ((0 : ℝ), (0 : ZMod 2), -g)).map projG = ωG :=
      Measure.ext_of_forall_pontryaginCharFun_eq fun h ↦ by
        rw [hG_char, Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_dirac, ← hG_char,
          hmap, Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_dirac,
          realZModTwoGroupChar_apply, mul_zero, Circle.exp_zero, ZMod.val_zero, zero_mul, pow_zero,
          one_mul, one_mul, mul_assoc, ← Circle.coe_mul, ← map_mul, ← ofAdd_add, add_neg_cancel,
          ofAdd_zero, map_one, Circle.coe_one, mul_one]
    rw [← show projG ⁻¹' (kerOneAdd α_G : Set G)ᶜ =
          {p : ℝ × ZMod 2 × G | p.2.2 ∈ kerOneAdd α_G}ᶜ from rfl,
      ← Measure.map_apply (map_continuous projG).measurable MeasurableSet.of_discrete,
      hproj_eq, hωG_supp]
  have hθ_rec : ∀ (μ : Measure (ℝ × ZMod 2 × G)) [IsProbabilityMeasure μ] (g : G),
      μ = (μ ∗ Measure.dirac ((0 : ℝ), (0 : ZMod 2), -g)) ∗ Measure.dirac (0, 0, g) :=
    fun μ _ g ↦ by
      rw [Measure.conv_assoc, Measure.dirac_conv,
        Measure.map_dirac' (measurable_const_add _) ((0 : ℝ), (0 : ZMod 2), g),
        show ((0 : ℝ), (0 : ZMod 2), -g) + (0, 0, g) = 0 by ext <;> simp, Measure.conv_dirac_zero]
  have hθ_heyde_α : heydeEq (realZModTwoGroupAut a ha0 α_G) θ₁ θ₂ := by
    rw [heydeEq_def]; intro u v; have hspec := (heydeEq_def _ _ _).mp hheyde u v
    have hfactor : ∀ w : PontryaginDual (Multiplicative (ℝ × ZMod 2 × G)),
        (w (Multiplicative.ofAdd ((0 : ℝ), (0 : ZMod 2), -g₁)) : ℂ) *
          ((adjointAut (realZModTwoGroupAut a ha0 α_G) w)
            (Multiplicative.ofAdd ((0 : ℝ), (0 : ZMod 2), -g₂)) : ℂ) = 1 := fun w ↦ by
      rw [adjointAut_apply, realZModTwoGroupAut_apply, ← Circle.coe_mul, ← map_mul, ← ofAdd_add,
        show ((0 : ℝ), (0 : ZMod 2), -g₁) + (a * 0, 0, α_G (-g₂)) = 0 by
          ext <;> simp [map_neg, ← neg_add, hbal], ofAdd_zero, map_one, Circle.coe_one]
    have hfac_v := hfactor v; have hfac_vinv := hfactor v⁻¹; rw [map_inv] at hfac_vinv
    dsimp only [θ₁, θ₂]
    simp only [Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_dirac,
      PontryaginDual.mul_apply, Circle.coe_mul]
    linear_combination
      ((u (Multiplicative.ofAdd ((0 : ℝ), (0 : ZMod 2), -g₁)) : ℂ) *
        (u (Multiplicative.ofAdd ((0 : ℝ), (0 : ZMod 2), -g₂)) : ℂ)) *
      (hspec + μ₁.pontryaginCharFun (u * v) *
        μ₂.pontryaginCharFun (u * adjointAut (realZModTwoGroupAut a ha0 α_G) v) * hfac_v -
        μ₁.pontryaginCharFun (u * v⁻¹) *
        μ₂.pontryaginCharFun (u * (adjointAut (realZModTwoGroupAut a ha0 α_G) v)⁻¹) * hfac_vinv)
  have hθ₂_supp := hθ_supp μ₂ g₂ hμ₂G
  have hθ₂_swap : ∀ u v : PontryaginDual (Multiplicative (ℝ × ZMod 2 × G)),
      θ₂.pontryaginCharFun (u * adjointAut (realZModTwoGroupAut a ha0 α_G) v) =
        θ₂.pontryaginCharFun (u * adjointAut (realZModTwoGroupAut a ha0 (AddEquiv.neg G)) v) := by
    intro u v; rw [Measure.pontryaginCharFun_apply, Measure.pontryaginCharFun_apply]
    refine integral_congr_ae ?_; filter_upwards [mem_ae_iff.mpr hθ₂_supp] with ⟨t, m, g⟩ hg
    have hαg : α_G g = -g := eq_neg_of_add_eq_zero_right ((mem_kerOneAdd_iff α_G).mp hg)
    change ((u * adjointAut (realZModTwoGroupAut a ha0 α_G) v)
      (Multiplicative.ofAdd (t, m, g)) : ℂ) = _
    simp [PontryaginDual.mul_apply, hαg]
  have hθ_heyde_neg : heydeEq (realZModTwoGroupAut a ha0 (AddEquiv.neg G)) θ₁ θ₂ := by
    rw [heydeEq_def]; intro u v; have h := (heydeEq_def _ _ _).mp hθ_heyde_α u v
    rwa [hθ₂_swap u v, ← map_inv, hθ₂_swap u v⁻¹, map_inv] at h
  exact ⟨θ₁, θ₂, hθ₁_prob, hθ₂_prob, g₁, g₂, conv_dirac_charFun_ne _ hμ₁_ne,
    conv_dirac_charFun_ne _ hμ₂_ne, hθ_supp μ₁ g₁ hμ₁G, hθ₂_supp, hθ_rec μ₁ g₁, hθ_rec μ₂ g₂,
    hθ_heyde_neg⟩

/-- Positive-variance Hadamard factorization: when `0 < σ₁` and `0 < σ₂`, entire slice
extensions, complexified Heyde nonvanishing, order-2 Hadamard representation, and surjectivity of
squaring on `PontryaginDual (Multiplicative G)` separate the continuous and discrete frequencies
of `θ₁` and `θ₂`. -/
private lemma step2_3_hadamard_factorization (hno2 : ∀ g : G, g + g = 0 → g = 0)
    {a : ℝ} (ha0 : a ≠ 0) (han1 : a ≠ -1)
    {θ₁ θ₂ : Measure (ℝ × ZMod 2 × G)} [IsProbabilityMeasure θ₁] [IsProbabilityMeasure θ₂]
    (hθ₁_ne : ∀ y, θ₁.pontryaginCharFun y ≠ 0) (hθ₂_ne : ∀ y, θ₂.pontryaginCharFun y ≠ 0)
    (hheyde : heydeEq (realZModTwoGroupAut a ha0 (AddEquiv.neg G)) θ₁ θ₂)
    {σ₁ σ₁' m₁ m₁' κ₁ σ₂ σ₂' m₂ m₂' κ₂ : ℝ} (hσ₁_pos : 0 < σ₁) (hσ₂_pos : 0 < σ₂)
    (hθ₁_marg : ∀ s n, θ₁.pontryaginCharFun (realZModTwoGroupChar s n 1) =
      phiGaussianZModTwo σ₁ σ₁' m₁ m₁' κ₁ s n)
    (hθ₂_marg : ∀ s n, θ₂.pontryaginCharFun (realZModTwoGroupChar s n 1) =
      phiGaussianZModTwo σ₂ σ₂' m₂ m₂' κ₂ s n)
    (hσ_bal : σ₁ + a * σ₂ = 0) (hm_bal : m₁ + a * m₂ = 0) (hm'_bal : m₁' + a * m₂' = 0) :
    (∀ s n h, θ₁.pontryaginCharFun (realZModTwoGroupChar s n h) =
        phiGaussianZModTwo σ₁ σ₁' m₁ m₁' 1 s n *
          θ₁.pontryaginCharFun (realZModTwoGroupChar 0 n h)) ∧
      (∀ s n h, θ₂.pontryaginCharFun (realZModTwoGroupChar s n h) =
        phiGaussianZModTwo σ₂ σ₂' m₂ m₂' 1 s n *
          θ₂.pontryaginCharFun (realZModTwoGroupChar 0 n h)) := by
  have ha_neg : a < 0 := by nlinarith
  have ha_sq_ne : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
    have hr : (1 : ℝ) - a ^ 2 = 0 := by exact_mod_cast h0
    rcases sq_eq_one_iff.mp (by linarith : a ^ 2 = 1) with rfl | rfl <;> [linarith; exact han1 rfl]
  have h1a_ne : (1 : ℂ) + (a : ℂ) ≠ 0 :=
    fun h0 ↦ han1 (eq_neg_of_add_eq_zero_right (show (1 : ℝ) + a = 0 by exact_mod_cast h0))
  let F₁ : ℂ → ℂ := fun z ↦ Complex.exp (-(σ₁ : ℂ) * z ^ 2 + Complex.I * (m₁ : ℂ) * z)
  let F₂ : ℂ → ℂ := fun z ↦ Complex.exp (-(σ₂ : ℂ) * z ^ 2 + Complex.I * (m₂ : ℂ) * z)
  have hF₁_diff : Differentiable ℂ F₁ := by unfold F₁; fun_prop
  have hF₂_diff : Differentiable ℂ F₂ := by unfold F₂; fun_prop
  have hrg1 : ∀ s : ℝ, realGroupChar (K := ZMod 2 × G) s 1 = realZModTwoGroupChar s 0 1 := by
    have h0 : zmodTwoGroupChar (G := G) 0 1 = 1 := PontryaginDual.ext fun x ↦ by
      rw [← ofAdd_toAdd x]; rcases x.toAdd with ⟨m, g⟩
      change zmodTwoChar 0 (Multiplicative.ofAdd m) * 1 = 1; simp
    intro s; rw [← h0, realGroupChar_zmodTwoGroupChar]
  have hF₁_real : ∀ s : ℝ, F₁ (s : ℂ) = θ₁.pontryaginCharFun (realGroupChar s 1) :=
    fun s ↦ by rw [hrg1, hθ₁_marg s 0, phiGaussianZModTwo_zero]
  have hF₂_real : ∀ s : ℝ, F₂ (s : ℂ) = θ₂.pontryaginCharFun (realGroupChar s 1) :=
    fun s ↦ by rw [hrg1, hθ₂_marg s 0, phiGaussianZModTwo_zero]
  let φ₁ := fun n h ↦ charFunSliceComplex θ₁ (zmodTwoGroupChar n h)
  let φ₂ := fun n h ↦ charFunSliceComplex θ₂ (zmodTwoGroupChar n h)
  have hφ₁_diff : ∀ n h, Differentiable ℂ (φ₁ n h) :=
    fun n h ↦ differentiable_charFunSliceComplex θ₁ hF₁_diff hF₁_real (zmodTwoGroupChar n h)
  have hφ₂_diff : ∀ n h, Differentiable ℂ (φ₂ n h) :=
    fun n h ↦ differentiable_charFunSliceComplex θ₂ hF₂_diff hF₂_real (zmodTwoGroupChar n h)
  have hφ₁_real : ∀ n h (s : ℝ), φ₁ n h (s : ℂ) =
      θ₁.pontryaginCharFun (realZModTwoGroupChar s n h) :=
    fun n h s ↦ by dsimp only [φ₁]; rw [charFunSliceComplex_ofReal, realGroupChar_zmodTwoGroupChar]
  have hφ₂_real : ∀ n h (s : ℝ), φ₂ n h (s : ℂ) =
      θ₂.pontryaginCharFun (realZModTwoGroupChar s n h) :=
    fun n h s ↦ by dsimp only [φ₂]; rw [charFunSliceComplex_ofReal, realGroupChar_zmodTwoGroupChar]
  have hheyde_real : ∀ (s₁ s₂ : ℝ) (n₁ n₂ : ZMod 2) (h₁ h₂ : PontryaginDual (Multiplicative G)),
      θ₁.pontryaginCharFun (realZModTwoGroupChar (s₁ + s₂) (n₁ + n₂) (h₁ * h₂)) *
          θ₂.pontryaginCharFun (realZModTwoGroupChar (s₁ + a * s₂) (n₁ + n₂) (h₁ * h₂⁻¹)) =
        θ₁.pontryaginCharFun (realZModTwoGroupChar (s₁ - s₂) (n₁ + n₂) (h₁ * h₂⁻¹)) *
          θ₂.pontryaginCharFun (realZModTwoGroupChar (s₁ - a * s₂) (n₁ + n₂) (h₁ * h₂)) :=
    fun s₁ s₂ n₁ n₂ h₁ h₂ ↦ by
      simpa [adjointAut_realZModTwoGroupAut_apply, adjointAut_neg_discrete,
        realZModTwoGroupChar_inv, inv_inv, ← realZModTwoGroupChar_mul, sub_eq_add_neg] using
        (heydeEq_def _ _ _).mp hheyde
          (realZModTwoGroupChar s₁ n₁ h₁) (realZModTwoGroupChar s₂ n₂ h₂)
  let E : ℂ → ℂ → ℝ → ℂ := fun A B u ↦ A * (u : ℂ) ^ 2 + B * (u : ℂ)
  have hquad_exists : ∀ n h,
      (∃ A B C : ℂ, ∀ s : ℝ, θ₁.pontryaginCharFun (realZModTwoGroupChar s n h) =
        Complex.exp (E A B s + C)) ∧
      (∃ A B C : ℂ, ∀ s : ℝ, θ₂.pontryaginCharFun (realZModTwoGroupChar s n h) =
        Complex.exp (E A B s + C)) := fun n h ↦ by
    have hslice := heydeEq_complex_extension (hφ₁_diff n h) (hφ₂_diff n h) (hφ₁_diff n h)
      (hφ₂_diff n h) fun s₁ s₂ ↦ by
        rw [hφ₁_real, hφ₂_real, hφ₁_real, hφ₂_real]; simpa using hheyde_real s₁ s₂ n 0 h 1
    obtain ⟨hφ₁_ne, hφ₂_ne⟩ := entire_heyde_ne_zero (hφ₁_diff n h) (hφ₂_diff n h) ha0 han1
      (by rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hφ₁_real]; exact hθ₁_ne _)
      (by rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hφ₂_real]; exact hθ₂_ne _) hslice
    obtain ⟨A₁, B₁, C₁, h1⟩ := entire_zeroFree_order_two_eq_exp_quadratic (hφ₁_diff n h) hφ₁_ne <|
      entire_quadratic_bound_of_max_le_exp_quadratic (f := φ₁ n h) (σ := σ₁) (m := m₁)
        fun r _ z hz ↦ norm_charFunSliceComplex_le_sSup_closedBall θ₁ hF₁_diff hF₁_real _ hz
    obtain ⟨A₂, B₂, C₂, h2⟩ := entire_zeroFree_order_two_eq_exp_quadratic (hφ₂_diff n h) hφ₂_ne <|
      entire_quadratic_bound_of_max_le_exp_quadratic (f := φ₂ n h) (σ := σ₂) (m := m₂)
        fun r _ z hz ↦ norm_charFunSliceComplex_le_sSup_closedBall θ₂ hF₂_diff hF₂_real _ hz
    exact ⟨⟨A₁, B₁, C₁, fun s ↦ by rw [← hφ₁_real, h1]⟩,
      ⟨A₂, B₂, C₂, fun s ↦ by rw [← hφ₂_real, h2]⟩⟩
  have hcoeff_id : ∀ (n : ZMod 2) (h : PontryaginDual (Multiplicative G))
      {A₁ B₁ C₁ A₂ B₂ C₂ : ℂ} (s₁₀ s₂₀ m₁₀ m₂₀ : ℝ), m₁₀ + a * m₂₀ = 0 →
      (∀ s : ℝ, θ₁.pontryaginCharFun (realZModTwoGroupChar s n h) = Complex.exp (E A₁ B₁ s + C₁)) →
      (∀ s : ℝ, θ₂.pontryaginCharFun (realZModTwoGroupChar s n h) = Complex.exp (E A₂ B₂ s + C₂)) →
      (∃ C₁₀ : ℂ, ∀ s : ℝ, θ₁.pontryaginCharFun (realZModTwoGroupChar s n 1) =
        Complex.exp (E (-(s₁₀ : ℂ)) (Complex.I * (m₁₀ : ℂ)) s + C₁₀)) →
      (∃ C₂₀ : ℂ, ∀ s : ℝ, θ₂.pontryaginCharFun (realZModTwoGroupChar s n 1) =
        Complex.exp (E (-(s₂₀ : ℂ)) (Complex.I * (m₂₀ : ℂ)) s + C₂₀)) →
      A₁ = -(s₁₀ : ℂ) ∧ A₂ = -(s₂₀ : ℂ) ∧
        B₁ = Complex.I * (m₁₀ : ℂ) ∧ B₂ = Complex.I * (m₂₀ : ℂ) := by
    intro n h A₁ B₁ C₁ A₂ B₂ C₂ s₁₀ s₂₀ m₁₀ m₂₀ hm_b h1h h2h ⟨C₁₀, h10⟩ ⟨C₂₀, h20⟩
    obtain ⟨k, rfl⟩ := dual_sq_surjective_of_no_order_two hno2 h
    let P : ℝ → ℝ → ℂ := fun u v ↦
      (E A₁ B₁ (u + v) + E (-(s₂₀ : ℂ)) (Complex.I * (m₂₀ : ℂ)) (u + a * v)) -
        (E (-(s₁₀ : ℂ)) (Complex.I * (m₁₀ : ℂ)) (u - v) + E A₂ B₂ (u - a * v))
    have hP_zero : ∀ s₁ s₂ : ℝ, P s₁ s₂ = 0 := fun s₁ s₂ ↦ by
      have hexp_eq : ∀ u v : ℝ, Complex.exp (P u v + (C₁ + C₂₀ - (C₁₀ + C₂))) = 1 := fun u v ↦ by
        have hrel := hheyde_real u v n 0 k k
        rw [add_zero, mul_inv_cancel, h1h, h20, h10, h2h, ← Complex.exp_add, ← Complex.exp_add]
          at hrel
        have harg : P u v + (C₁ + C₂₀ - (C₁₀ + C₂)) =
            (E A₁ B₁ (u + v) + C₁ + (E (-(s₂₀ : ℂ)) (Complex.I * (m₂₀ : ℂ)) (u + a * v) + C₂₀)) -
            (E (-(s₁₀ : ℂ)) (Complex.I * (m₁₀ : ℂ)) (u - v) + C₁₀ +
              (E A₂ B₂ (u - a * v) + C₂)) := by dsimp only [P]; ring
        rw [harg, Complex.exp_sub, hrel, div_self (Complex.exp_ne_zero _)]
      have hC : Complex.exp (C₁ + C₂₀ - (C₁₀ + C₂)) = 1 := by simpa [P, E] using hexp_eq 0 0
      let g : ℝ → ℂ := fun t ↦ P (t * s₁) (t * s₂)
      have hg0 := continuous_eq_of_exp_eq_of_zero (ψ₁ := g) (ψ₂ := fun _ ↦ 0)
        (by unfold g P E; fun_prop) continuous_const (fun t ↦ by
          have h1 := hexp_eq (t * s₁) (t * s₂); rw [Complex.exp_add, hC, mul_one] at h1
          simpa [g, Complex.exp_zero] using h1) (by simp [g, P, E])
      simpa [g] using congrFun hg0 1
    have h10' := hP_zero 1 0; have hm10' := hP_zero (-1) 0
    have h01' := hP_zero 0 1; have h0m1' := hP_zero 0 (-1)
    dsimp only [P, E] at h10' hm10' h01' h0m1'; push_cast at h10' hm10' h01' h0m1'
    have hA1 : (A₁ + (s₁₀ : ℂ)) - (A₂ + (s₂₀ : ℂ)) = 0 := (mul_eq_zero.mp
      (show (2 : ℂ) * _ = 0 by linear_combination h10' + hm10')).resolve_left two_ne_zero
    have hA2 : (A₁ + (s₁₀ : ℂ)) - (a : ℂ) ^ 2 * (A₂ + (s₂₀ : ℂ)) = 0 := (mul_eq_zero.mp
      (show (2 : ℂ) * _ = 0 by linear_combination h01' + h0m1')).resolve_left two_ne_zero
    have hA₂ : A₂ = -(s₂₀ : ℂ) := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
      (show ((1 : ℂ) - (a : ℂ) ^ 2) * _ = 0 by linear_combination hA2 - hA1)).resolve_left ha_sq_ne)
    have hB1 : (B₁ - Complex.I * (m₁₀ : ℂ)) - (B₂ - Complex.I * (m₂₀ : ℂ)) = 0 := (mul_eq_zero.mp
      (show (2 : ℂ) * _ = 0 by linear_combination h10' - hm10')).resolve_left two_ne_zero
    have hm_c : (m₁₀ : ℂ) + (a : ℂ) * (m₂₀ : ℂ) = 0 := by exact_mod_cast hm_b
    have hB2 : (B₁ - Complex.I * (m₁₀ : ℂ)) + (a : ℂ) * (B₂ - Complex.I * (m₂₀ : ℂ)) = 0 :=
      (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by
        linear_combination (h01' - h0m1') - 4 * Complex.I * hm_c)).resolve_left two_ne_zero
    have hB₂ : B₂ = Complex.I * (m₂₀ : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp
      (show ((1 : ℂ) + (a : ℂ)) * _ = 0 by linear_combination hB2 - hB1)).resolve_left h1a_ne)
    exact ⟨by linear_combination hA1 + hA₂, hA₂, by linear_combination hB1 + hB₂, hB₂⟩
  have hκ₁_ne := kappa_ne_zero_of_marg hθ₁_ne hθ₁_marg
  have hκ₂_ne := kappa_ne_zero_of_marg hθ₂_ne hθ₂_marg
  have hexp_split : ∀ (f : ℝ → ℂ) (A B C : ℂ), (∀ s : ℝ, f s = Complex.exp (E A B s + C)) →
      ∀ s : ℝ, f s = Complex.exp (E A B s) * f 0 := fun f A B C hf s ↦ by
    have h0 := hf 0; simp only [E, Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, zero_add]
      at h0; rw [hf s, Complex.exp_add, ← h0]
  have hform : ∀ n h,
      (∀ s : ℝ, θ₁.pontryaginCharFun (realZModTwoGroupChar s n h) =
        phiGaussianZModTwo σ₁ σ₁' m₁ m₁' 1 s n *
          θ₁.pontryaginCharFun (realZModTwoGroupChar 0 n h)) ∧
      (∀ s : ℝ, θ₂.pontryaginCharFun (realZModTwoGroupChar s n h) =
        phiGaussianZModTwo σ₂ σ₂' m₂ m₂' 1 s n *
          θ₂.pontryaginCharFun (realZModTwoGroupChar 0 n h)) := fun n h ↦ by
    obtain ⟨⟨A₁, B₁, C₁, h1⟩, ⟨A₂, B₂, C₂, h2⟩⟩ := hquad_exists n h
    rcases zmodTwo_cases n with rfl | rfl
    · obtain ⟨hA₁, hA₂, hB₁, hB₂⟩ := hcoeff_id 0 h σ₁ σ₂ m₁ m₂ hm_bal h1 h2
        ⟨0, fun s ↦ by simpa [E, phiGaussianZModTwo_zero] using hθ₁_marg s 0⟩
        ⟨0, fun s ↦ by simpa [E, phiGaussianZModTwo_zero] using hθ₂_marg s 0⟩
      exact ⟨fun s ↦ by rw [hexp_split _ A₁ B₁ C₁ h1 s, hA₁, hB₁, phiGaussianZModTwo_zero],
        fun s ↦ by rw [hexp_split _ A₂ B₂ C₂ h2 s, hA₂, hB₂, phiGaussianZModTwo_zero]⟩
    · obtain ⟨hA₁, hA₂, hB₁, hB₂⟩ := hcoeff_id 1 h σ₁' σ₂' m₁' m₂' hm'_bal h1 h2
        ⟨Complex.log (κ₁ : ℂ), fun s ↦ by
          rw [hθ₁_marg s 1, phiGaussianZModTwo_one, Complex.exp_add (E _ _ s),
            Complex.exp_log hκ₁_ne, mul_comm]⟩
        ⟨Complex.log (κ₂ : ℂ), fun s ↦ by
          rw [hθ₂_marg s 1, phiGaussianZModTwo_one, Complex.exp_add (E _ _ s),
            Complex.exp_log hκ₂_ne, mul_comm]⟩
      exact ⟨fun s ↦ by
          rw [hexp_split _ A₁ B₁ C₁ h1 s, hA₁, hB₁, phiGaussianZModTwo_one, Complex.ofReal_one,
            one_mul],
        fun s ↦ by
          rw [hexp_split _ A₂ B₂ C₂ h2 s, hA₂, hB₂, phiGaussianZModTwo_one, Complex.ofReal_one,
            one_mul]⟩
  exact ⟨fun s n h ↦ (hform n h).1 s, fun s n h ↦ (hform n h).2 s⟩

private lemma zmodTwo_rescaled_factor {ω₁ ω₂ τ₁ τ₂ : Measure (ℝ × ZMod 2 × G)}
    [IsProbabilityMeasure ω₁] [IsProbabilityMeasure ω₂] [IsProbabilityMeasure τ₂]
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hω₁_char : ∀ s n h, ω₁.pontryaginCharFun (realZModTwoGroupChar s n h) =
      (if n = 0 then (1 : ℂ) else (ρ₁⁻¹ : ℂ)) * τ₁.pontryaginCharFun (realZModTwoGroupChar s n h))
    (hω₂_char : ∀ s n h, ω₂.pontryaginCharFun (realZModTwoGroupChar s n h) =
      (if n = 0 then (1 : ℂ) else (ρ₂⁻¹ : ℂ)) * τ₂.pontryaginCharFun (realZModTwoGroupChar s n h))
    (hτ₁_ne : τ₁.pontryaginCharFun (realZModTwoGroupChar 0 1 1) ≠ 0)
    {d : Measure (ZMod 2)} [IsProbabilityMeasure d] (hτ_eq : τ₁ = τ₂ ∗ d.map (embedZModTwo G)) :
    (∃ (ϑ₂ : Measure (ZMod 2)), IsProbabilityMeasure ϑ₂ ∧ ω₁ = ω₂ ∗ ϑ₂.map (embedZModTwo G)) ∨
      (∃ (ϑ₁ : Measure (ZMod 2)), IsProbabilityMeasure ϑ₁ ∧ ω₂ = ω₁ ∗ ϑ₁.map (embedZModTwo G)) := by
  set cd : ℝ := (d.pontryaginCharFun (zmodTwoChar 1)).re
  have hcd_eq : d.pontryaginCharFun (zmodTwoChar 1) = (cd : ℂ) := Complex.ext rfl <| by
    have him := congrArg Complex.im (show d.pontryaginCharFun (zmodTwoChar 1) =
      conj (d.pontryaginCharFun (zmodTwoChar 1)) by
        rw [← Measure.pontryaginCharFun_inv, zmodTwoChar_inv])
    simp only [Complex.conj_im, Complex.ofReal_im] at him ⊢; linarith
  have hcd_ne : cd ≠ 0 := fun h0 ↦ hτ₁_ne <| by
    rw [hτ_eq, Measure.pontryaginCharFun_conv, pontryaginCharFun_map_embedZModTwo, hcd_eq, h0,
      Complex.ofReal_zero, mul_zero]
  set c : ℝ := cd * ρ₂ / ρ₁
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero hcd_ne hρ₂.ne') hρ₁.ne'
  have hratio : ∀ s n h, ω₁.pontryaginCharFun (realZModTwoGroupChar s n h) =
      ω₂.pontryaginCharFun (realZModTwoGroupChar s n h) *
        (zmodTwoSignedMeasure c).pontryaginCharFun (zmodTwoChar n) := fun s n h ↦ by
    rw [hω₁_char, hω₂_char, hτ_eq, Measure.pontryaginCharFun_conv,
      pontryaginCharFun_map_embedZModTwo]
    rcases zmodTwo_cases n with rfl | rfl
    · rw [zmodTwoSignedMeasure_pontryaginCharFun_zero, zmodTwoChar_zero,
        Measure.pontryaginCharFun_one, probReal_univ, Complex.ofReal_one]; simp
    · simp only [one_ne_zero, ↓reduceIte, zmodTwoSignedMeasure_pontryaginCharFun_one, hcd_eq]
      have hcoef : (ρ₁⁻¹ : ℂ) * (cd : ℂ) = (ρ₂⁻¹ : ℂ) * (c : ℂ) := by
        dsimp only [c]; push_cast; field_simp [hρ₁.ne', hρ₂.ne']
      linear_combination τ₂.pontryaginCharFun (realZModTwoGroupChar s 1 h) * hcoef
  rcases isProb_zmodTwoSignedMeasure_or_inv c with ⟨ϑ₂, hϑ₂_prob, hϑ₂⟩ | ⟨ϑ₁, hϑ₁_prob, hϑ₁⟩
  · left; refine ⟨ϑ₂, hϑ₂_prob, Measure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_⟩
    obtain ⟨⟨s, n, h⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar χ; dsimp only
    rw [Measure.pontryaginCharFun_conv, pontryaginCharFun_map_embedZModTwo,
      ← Measure.pontryaginCharFun_toSignedMeasure ϑ₂, hϑ₂, hratio s n h]
  · right; refine ⟨ϑ₁, hϑ₁_prob, Measure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_⟩
    obtain ⟨⟨s, n, h⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar χ; dsimp only
    rw [Measure.pontryaginCharFun_conv, pontryaginCharFun_map_embedZModTwo,
      ← Measure.pontryaginCharFun_toSignedMeasure ϑ₁, hϑ₁, hratio s n h, mul_assoc]
    rcases zmodTwo_cases n with rfl | rfl
    · simp only [zmodTwoSignedMeasure_pontryaginCharFun_zero, mul_one]
    · simp only [zmodTwoSignedMeasure_pontryaginCharFun_one]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hc_ne, Complex.ofReal_one, mul_one]

section Step4567

variable (hno2 : ∀ g : G, g + g = 0 → g = 0) (α_G : G ≃+ G)
  {θ₁ θ₂ : Measure (ℝ × ZMod 2 × G)} [IsProbabilityMeasure θ₁] [IsProbabilityMeasure θ₂]
  (hθ₁_ne : ∀ y, θ₁.pontryaginCharFun y ≠ 0) (hθ₂_ne : ∀ y, θ₂.pontryaginCharFun y ≠ 0)
  (hθ₁_supp : θ₁ {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0)
  (hθ₂_supp : θ₂ {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0)
include hno2 hθ₁_ne hθ₂_ne hθ₁_supp hθ₂_supp

/-- Factorization in the strict-variance regime `0 < σ'_j < σ_j` via signed-convolution
positivity and the `ZMod 2` signed-measure convolution group. -/
private lemma step4_5_6_strict_case (hheyde0 : HeydeZeroEq θ₁ θ₂) {σ₁ σ₁' m₁ m₁' σ₂ σ₂' m₂ m₂' : ℝ}
    (hσ₁' : 0 < σ₁') (hσ₁_lt : σ₁' < σ₁) (hσ₂' : 0 < σ₂') (hσ₂_lt : σ₂' < σ₂)
    (hθ₁_fac : ∀ s n h, θ₁.pontryaginCharFun (realZModTwoGroupChar s n h) =
      phiGaussianZModTwo σ₁ σ₁' m₁ m₁' 1 s n * θ₁.pontryaginCharFun (realZModTwoGroupChar 0 n h))
    (hθ₂_fac : ∀ s n h, θ₂.pontryaginCharFun (realZModTwoGroupChar s n h) =
      phiGaussianZModTwo σ₂ σ₂' m₂ m₂' 1 s n * θ₂.pontryaginCharFun (realZModTwoGroupChar 0 n h)) :
    ThetaDecomp α_G θ₁ θ₂ := by
  let _ : Fintype G := Fintype.ofFinite G
  have hbuild : ∀ (θ : Measure (ℝ × ZMod 2 × G)) [IsProbabilityMeasure θ]
      (σ σ' m m' : ℝ) (_ : 0 < σ') (_ : σ' < σ),
      θ {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 →
      (∀ s n h, θ.pontryaginCharFun (realZModTwoGroupChar s n h) =
        phiGaussianZModTwo σ σ' m m' 1 s n * θ.pontryaginCharFun (realZModTwoGroupChar 0 n h)) →
      let ρ := Real.sqrt (σ' / σ) * Real.exp (-((m - m') ^ 2 / (4 * (σ - σ'))))
      ∃ (γ : Measure (ℝ × ZMod 2)) (ω : Measure (ℝ × ZMod 2 × G)),
        0 < ρ ∧ InClassTheta γ ∧ IsProbabilityMeasure ω ∧
        ω {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧
        θ = γ.map (embedRealZModTwo G) ∗ ω ∧
        ∀ s n h, ω.pontryaginCharFun (realZModTwoGroupChar s n h) =
          (if n = 0 then (1 : ℂ) else (ρ⁻¹ : ℂ)) *
            (θ.map (zeroFstHom G)).pontryaginCharFun (realZModTwoGroupChar s n h) := by
    intro θ _ σ σ' m m' hσ' hσ_lt hθ_supp hθ_fac ρ
    have hσ_pos : 0 < σ := hσ'.trans hσ_lt
    have hρ_pos : 0 < ρ := mul_pos (Real.sqrt_pos.mpr (div_pos hσ' hσ_pos)) (Real.exp_pos _)
    let τ : Measure (ℝ × ZMod 2 × G) := θ.map (zeroFstHom G)
    have hτ_char : ∀ s n h, τ.pontryaginCharFun (realZModTwoGroupChar s n h) =
        θ.pontryaginCharFun (realZModTwoGroupChar 0 n h) :=
      fun s n h ↦ by rw [Measure.pontryaginCharFun_map, zeroFstHom_char]
    obtain ⟨ha_nn, hb_nn, hab_sum, hτ_disc⟩ :=
      eq_tauDiscreteMeasure_of_ae_fst_eq_zero (mem_ae_iff.mpr (map_zeroFstHom_fst_zero θ))
    set a_w : G → ℝ := fun g ↦ τ.real {((0 : ℝ), (0 : ZMod 2), g)}
    set b_w : G → ℝ := fun g ↦ τ.real {((0 : ℝ), (1 : ZMod 2), g)}
    have hθ_signed : θ.toSignedMeasure =
        (lambdaSigned G σ σ' m m').conv (tauDiscreteMeasure a_w b_w).toSignedMeasure :=
      SignedMeasure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ by
        obtain ⟨⟨s, n, h⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar χ; dsimp only
        rw [Measure.pontryaginCharFun_toSignedMeasure, SignedMeasure.pontryaginCharFun_conv,
          lambdaSigned_pontryaginCharFun hσ_pos.le hσ'.le m m' s n h,
          Measure.pontryaginCharFun_toSignedMeasure, ← hτ_disc, hτ_char, hθ_fac]
    have hbound := (isProb_conv_lambda_tau_iff hσ' hσ_lt m m' ha_nn hb_nn hab_sum).mp
      ⟨θ, inferInstance, hθ_signed⟩
    obtain ⟨γ, _, hγ_theta, hγ_signed⟩ := exists_inClassTheta_of_strict hσ' hσ_lt
      (abs_pos.mpr hρ_pos.ne') (by rw [abs_of_pos hρ_pos])
    let u_w : G → ℝ := fun g ↦ ((a_w g + b_w g) * ρ + (a_w g - b_w g)) / (2 * ρ)
    let v_w : G → ℝ := fun g ↦ ((a_w g + b_w g) * ρ + (b_w g - a_w g)) / (2 * ρ)
    have hnn_uv : ∀ g, 0 ≤ u_w g ∧ 0 ≤ v_w g := fun g ↦ by
      dsimp only [u_w, v_w]
      rcases eq_or_lt_of_le (add_nonneg (ha_nn g) (hb_nn g)) with hz | hpos
      · simp [show a_w g = 0 by linarith [ha_nn g, hb_nn g],
          show b_w g = 0 by linarith [ha_nn g, hb_nn g]]
      · have hle := hbound g hpos; rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hle
        exact ⟨div_nonneg (by nlinarith [(abs_le.mp hle).1]) (by positivity),
          div_nonneg (by nlinarith [(abs_le.mp hle).2]) (by positivity)⟩
    have huv_add : ∀ g, u_w g + v_w g = a_w g + b_w g :=
      fun g ↦ by dsimp only [u_w, v_w]; field_simp [hρ_pos.ne']; ring
    have huv_sub : ∀ g, u_w g - v_w g = ρ⁻¹ * (a_w g - b_w g) :=
      fun g ↦ by dsimp only [u_w, v_w]; field_simp [hρ_pos.ne']; ring
    let ω : Measure (ℝ × ZMod 2 × G) := tauDiscreteMeasure u_w v_w
    have hω_prob : IsProbabilityMeasure ω := isProbabilityMeasure_tauDiscreteMeasure
      (fun g ↦ (hnn_uv g).1) (fun g ↦ (hnn_uv g).2) (by simp_rw [huv_add]; exact hab_sum)
    have hτ_zero_out : ∀ g, g ∉ kerOneAdd α_G → a_w g = 0 ∧ b_w g = 0 := fun g hg ↦ by
      have hsing : ∀ m₀ : ZMod 2, τ {((0 : ℝ), m₀, g)} = 0 := fun m₀ ↦ by
        rw [Measure.map_apply (map_continuous (zeroFstHom G)).measurable
          (measurableSet_singleton _)]
        refine measure_mono_null (fun ⟨t, m₁, g₁⟩ hmem ↦ ?_) hθ_supp
        simp only [Set.mem_preimage, Set.mem_singleton_iff, zeroFstHom] at hmem
        have hg1 : g₁ = g := congrArg (fun p : ℝ × ZMod 2 × G ↦ p.2.2) hmem
        change g₁ ∉ kerOneAdd α_G; rw [hg1]; exact hg
      exact ⟨by simp [a_w, Measure.real, hsing 0], by simp [b_w, Measure.real, hsing 1]⟩
    have hω_supp : ω {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 := by
      have hsum_apply : ∀ (t : Finset G) (w : G → ℝ) (m₀ : ZMod 2),
          (∀ g, g ∉ kerOneAdd α_G → w g = 0) →
          (∑ g ∈ t, ENNReal.ofReal (w g) • Measure.dirac ((0 : ℝ), m₀, g))
            {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 := by
        classical
        intro t w m₀ hw0; induction t using Finset.induction with
        | empty => simp
        | insert g t hg ih =>
          rw [Finset.sum_insert hg, add_apply, ih, add_zero, smul_apply, smul_eq_mul]
          by_cases hmem : g ∈ kerOneAdd α_G
          · have hnot : ((0 : ℝ), m₀, g) ∉
                {p : ℝ × ZMod 2 × G | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ := fun h ↦ h ⟨rfl, hmem⟩
            rw [Measure.dirac_apply' _ (measurableSet_fst_zero_kerOneAdd_compl α_G),
              Set.indicator_of_notMem hnot, mul_zero]
          · rw [hw0 g hmem, ENNReal.ofReal_zero, zero_mul]
      rw [show ω = tauDiscreteMeasure u_w v_w from rfl, tauDiscreteMeasure_def, add_apply,
        hsum_apply Finset.univ u_w 0 (fun g hg ↦ by
          obtain ⟨h1, h2⟩ := hτ_zero_out g hg; simp [u_w, h1, h2]),
        hsum_apply Finset.univ v_w 1 (fun g hg ↦ by
          obtain ⟨h1, h2⟩ := hτ_zero_out g hg; simp [v_w, h1, h2]), add_zero]
    have hω_char : ∀ s n h, ω.pontryaginCharFun (realZModTwoGroupChar s n h) =
        (if n = 0 then (1 : ℂ) else (ρ⁻¹ : ℂ)) *
          τ.pontryaginCharFun (realZModTwoGroupChar s n h) := fun s n h ↦ by
      dsimp only [ω, τ]
      rw [hτ_disc, pontryaginCharFun_tauDiscreteMeasure (fun g ↦ (hnn_uv g).1)
        (fun g ↦ (hnn_uv g).2), pontryaginCharFun_tauDiscreteMeasure ha_nn hb_nn]
      rcases zmodTwo_cases n with rfl | rfl
      · simp only [↓reduceIte, one_mul, ZMod.val_zero, pow_zero, huv_add]
      · simp only [one_ne_zero, ↓reduceIte, ZMod.val_one, pow_one, neg_mul, one_mul,
          ← sub_eq_add_neg, huv_sub, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ ↦ by push_cast; ring
    have hθ_eq : θ = γ.map (embedRealZModTwo G) ∗ ω :=
      Measure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ by
        obtain ⟨⟨s, n, h⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar χ; dsimp only
        rw [Measure.pontryaginCharFun_conv, pontryaginCharFun_map_embedRealZModTwo,
          ← Measure.pontryaginCharFun_toSignedMeasure γ, hγ_signed,
          realZModTwoGaussianMix_pontryaginCharFun hσ_pos.le hσ'.le m m' ρ s n,
          hω_char, hτ_char, hθ_fac]
        rcases zmodTwo_cases n with rfl | rfl
        · simp
        · simp only [phiGaussianZModTwo_one, one_ne_zero, ↓reduceIte, Complex.ofReal_one, one_mul]
          have hρc : (ρ : ℂ) * ((ρ : ℂ)⁻¹) = 1 :=
            mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')
          linear_combination
            Complex.exp (-(σ' : ℂ) * (s : ℂ) ^ 2 + Complex.I * (m' : ℂ) * (s : ℂ)) *
              θ.pontryaginCharFun (realZModTwoGroupChar 0 1 h) * (-hρc)
    exact ⟨γ, ω, hρ_pos, hγ_theta, hω_prob, hω_supp, hθ_eq, hω_char⟩
  obtain ⟨γ₁, ω₁, hρ₁_pos, hγ₁_th, hω₁_prob, hω₁_supp, hθ₁_eq, hω₁_char⟩ :=
    hbuild θ₁ σ₁ σ₁' m₁ m₁' hσ₁' hσ₁_lt hθ₁_supp hθ₁_fac
  obtain ⟨γ₂, ω₂, hρ₂_pos, hγ₂_th, hω₂_prob, hω₂_supp, hθ₂_eq, hω₂_char⟩ :=
    hbuild θ₂ σ₂ σ₂' m₂ m₂' hσ₂' hσ₂_lt hθ₂_supp hθ₂_fac
  refine ⟨γ₁, γ₂, ω₁, ω₂, hγ₁_th, hγ₂_th, hω₁_prob, hω₂_prob, hω₁_supp, hω₂_supp, ?_,
    hθ₁_eq, hθ₂_eq⟩
  rcases exists_zmodTwo_factor_of_ae_fst_zero_heyde hno2
      (map_zeroFstHom_charFun_ne hθ₁_ne) (map_zeroFstHom_charFun_ne hθ₂_ne)
      (map_zeroFstHom_fst_zero θ₁) (map_zeroFstHom_fst_zero θ₂) (fun n₁ n₂ h₁ h₂ ↦ by
        simp only [Measure.pontryaginCharFun_map, zeroFstHom_char]; exact hheyde0 n₁ n₂ h₁ h₂)
    with ⟨d₂, _, hEq⟩ | ⟨d₁, _, hEq⟩
  · exact zmodTwo_rescaled_factor hρ₁_pos hρ₂_pos hω₁_char hω₂_char
      (map_zeroFstHom_charFun_ne hθ₁_ne _) hEq
  · exact (zmodTwo_rescaled_factor hρ₂_pos hρ₁_pos hω₂_char hω₁_char
      (map_zeroFstHom_charFun_ne hθ₂_ne _) hEq).symm

/-- Factorization in the equal-variance positive regime `0 < σ_j = σ'_j`, `m_j = m'_j`. -/
private lemma step6_equal_case (hheyde0 : HeydeZeroEq θ₁ θ₂) {σ₁ m₁ σ₂ m₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (hθ₁_fac : ∀ s n h, θ₁.pontryaginCharFun (realZModTwoGroupChar s n h) =
      phiGaussianZModTwo σ₁ σ₁ m₁ m₁ 1 s n * θ₁.pontryaginCharFun (realZModTwoGroupChar 0 n h))
    (hθ₂_fac : ∀ s n h, θ₂.pontryaginCharFun (realZModTwoGroupChar s n h) =
      phiGaussianZModTwo σ₂ σ₂ m₂ m₂ 1 s n * θ₂.pontryaginCharFun (realZModTwoGroupChar 0 n h)) :
    ThetaDecomp α_G θ₁ θ₂ := by
  have hγ_char : ∀ (σ m : ℝ) (_ : 0 ≤ σ) (s : ℝ) (n : ZMod 2),
      ((feldmanGaussian σ m).map (ContinuousAddMonoidHom.inl ℝ (ZMod 2))).pontryaginCharFun
          (realZModTwoChar s n) = phiGaussianZModTwo σ σ m m 1 s n := fun σ m hσ s n ↦ by
    rw [Measure.pontryaginCharFun_map, show PontryaginDual.map
        (ContinuousAddMonoidHom.inl ℝ (ZMod 2)).toMultiplicative (realZModTwoChar s n) =
        PontryaginDual.realChar s from PontryaginDual.ext fun t ↦ by
          rw [← ofAdd_toAdd t, PontryaginDual.realChar_apply]; simp [ContinuousAddMonoidHom.inl],
      feldmanGaussian_pontryaginCharFun hσ m s]
    rcases zmodTwo_cases n with rfl | rfl <;> simp
  have hω_supp : ∀ (θ : Measure (ℝ × ZMod 2 × G)), θ {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 →
      (θ.map (zeroFstHom G)) {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 := fun θ hsupp ↦ by
    rw [Measure.map_apply (map_continuous (zeroFstHom G)).measurable
      (measurableSet_fst_zero_kerOneAdd_compl α_G)]
    exact measure_mono_null (fun ⟨t, m, g⟩ hmem ↦ by simpa [zeroFstHom] using hmem) hsupp
  have hconv : ∀ (θ : Measure (ℝ × ZMod 2 × G)) [IsProbabilityMeasure θ] (σ m : ℝ) (_ : 0 ≤ σ),
      (∀ s n h, θ.pontryaginCharFun (realZModTwoGroupChar s n h) =
        phiGaussianZModTwo σ σ m m 1 s n * θ.pontryaginCharFun (realZModTwoGroupChar 0 n h)) →
      θ = ((feldmanGaussian σ m).map (ContinuousAddMonoidHom.inl ℝ (ZMod 2))).map
        (embedRealZModTwo G) ∗ θ.map (zeroFstHom G) := fun θ _ σ m hσ hfac ↦
    Measure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ by
      obtain ⟨⟨s, n, h⟩, rfl, -⟩ := existsUnique_realZModTwoGroupChar χ; dsimp only
      rw [Measure.pontryaginCharFun_conv, pontryaginCharFun_map_embedRealZModTwo,
        hγ_char σ m hσ, Measure.pontryaginCharFun_map, zeroFstHom_char, hfac]
  exact ⟨(feldmanGaussian σ₁ m₁).map (ContinuousAddMonoidHom.inl ℝ (ZMod 2)),
    (feldmanGaussian σ₂ m₂).map (ContinuousAddMonoidHom.inl ℝ (ZMod 2)),
    θ₁.map (zeroFstHom G), θ₂.map (zeroFstHom G),
    inClassTheta_of_charFun_eq_phiGaussianZModTwo hσ₁ hσ₁ (hγ_char σ₁ m₁ hσ₁),
    inClassTheta_of_charFun_eq_phiGaussianZModTwo hσ₂ hσ₂ (hγ_char σ₂ m₂ hσ₂),
    inferInstance, inferInstance, hω_supp θ₁ hθ₁_supp, hω_supp θ₂ hθ₂_supp,
    exists_zmodTwo_factor_of_ae_fst_zero_heyde hno2 (map_zeroFstHom_charFun_ne hθ₁_ne)
      (map_zeroFstHom_charFun_ne hθ₂_ne) (map_zeroFstHom_fst_zero θ₁) (map_zeroFstHom_fst_zero θ₂)
      (fun n₁ n₂ h₁ h₂ ↦ by
        simp only [Measure.pontryaginCharFun_map, zeroFstHom_char]; exact hheyde0 n₁ n₂ h₁ h₂),
    hconv θ₁ σ₁ m₁ hσ₁ hθ₁_fac, hconv θ₂ σ₂ m₂ hσ₂ hθ₂_fac⟩

/-- Factorization in the zero-variance regime `σ₁ = σ₂ = 0`: shift by `(-m_j, 0, 0)`, deduce
support in `{0} × ZMod 2 × kerOneAdd α_G` from the annihilator support criterion, and apply the
unique order-2 factorization theorem. -/
private lemma step7_zero_variance_case (hheyde0 : HeydeZeroEq θ₁ θ₂) {m₁ m₂ : ℝ}
    (hθ₁_0 : ∀ s : ℝ, θ₁.pontryaginCharFun (realZModTwoGroupChar s 0 1) =
      Complex.exp (Complex.I * (m₁ : ℂ) * (s : ℂ)))
    (hθ₂_0 : ∀ s : ℝ, θ₂.pontryaginCharFun (realZModTwoGroupChar s 0 1) =
      Complex.exp (Complex.I * (m₂ : ℂ) * (s : ℂ))) :
    ThetaDecomp α_G θ₁ θ₂ := by
  let d : ℝ → Measure (ℝ × ZMod 2 × G) := fun m ↦ Measure.dirac (-m, (0 : ZMod 2), (0 : G))
  let ω₁ := θ₁ ∗ d m₁; let ω₂ := θ₂ ∗ d m₂
  have hω₁_prob : IsProbabilityMeasure ω₁ := isProbabilityMeasure_conv_dirac θ₁ _
  have hω₂_prob : IsProbabilityMeasure ω₂ := isProbabilityMeasure_conv_dirac θ₂ _
  have hann_sub : (annihilator (ℝ × ZMod 2 × G)
      {χ | ∃ s : ℝ, χ = realZModTwoGroupChar s 0 1} : Set (ℝ × ZMod 2 × G)) ⊆ {p | p.1 = 0} := by
    rintro ⟨t, n, g⟩ ht; change t = 0; by_contra ht0
    have hmem := (mem_annihilator_iff.mp ht) (realZModTwoGroupChar (Real.pi / t) 0 1) ⟨_, rfl⟩
    rw [realZModTwoGroupChar_apply, ZMod.val_zero, mul_zero, pow_zero, mul_one,
      PontryaginDual.one_apply, mul_one, div_mul_cancel₀ _ ht0] at hmem
    have hcoe := congrArg Subtype.val hmem
    rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at hcoe; norm_num at hcoe
  have hω_fst : ∀ (θ : Measure (ℝ × ZMod 2 × G)) [IsProbabilityMeasure θ] (m : ℝ),
      (∀ s : ℝ, θ.pontryaginCharFun (realZModTwoGroupChar s 0 1) =
        Complex.exp (Complex.I * (m : ℂ) * (s : ℂ))) → (θ ∗ d m) {p | p.1 = 0}ᶜ = 0 := by
    intro θ _ m h0; have _ := isProbabilityMeasure_conv_dirac θ (-m, (0 : ZMod 2), (0 : G))
    refine measure_mono_null (Set.compl_subset_compl.mpr hann_sub)
      (ae_mem_annihilator_of_charFun_eq_one ?_)
    rintro _ ⟨s, rfl⟩
    rw [Measure.pontryaginCharFun_conv, h0 s, Measure.pontryaginCharFun_dirac,
      realZModTwoGroupChar_coe_apply]
    simp only [ZMod.val_zero, mul_zero, pow_zero, mul_one, PontryaginDual.one_apply,
      Circle.coe_one, ← Complex.exp_add]
    rw [show Complex.I * (m : ℂ) * (s : ℂ) + Complex.I * ((-m : ℝ) : ℂ) * (s : ℂ) = 0 by
      push_cast; ring, Complex.exp_zero]
  have hω_supp : ∀ (θ : Measure (ℝ × ZMod 2 × G)) [IsProbabilityMeasure θ] (m : ℝ),
      θ {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 → (θ ∗ d m) {p | p.1 = 0}ᶜ = 0 →
      (θ ∗ d m) {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 := fun θ _ m hK hfst ↦ by
    have hmeasK : MeasurableSet {p : ℝ × ZMod 2 × G | p.2.2 ∈ kerOneAdd α_G}ᶜ :=
      ((isOpen_discrete _).measurableSet.preimage (measurable_snd.comp measurable_snd)).compl
    have hK' : (θ ∗ d m) {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 := by
      rw [Measure.conv_comm, Measure.dirac_conv, Measure.map_apply (measurable_const_add _) hmeasK,
        show (fun p : ℝ × ZMod 2 × G ↦ (-m, (0 : ZMod 2), (0 : G)) + p) ⁻¹'
          {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = {p | p.2.2 ∈ kerOneAdd α_G}ᶜ by ext ⟨t, n, g⟩; simp]
      exact hK
    rw [show {p : ℝ × ZMod 2 × G | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ =
        {p | p.1 = 0}ᶜ ∪ {p | p.2.2 ∈ kerOneAdd α_G}ᶜ from by ext p; exact not_and_or]
    exact measure_union_null hfst hK'
  have hω_heyde0 : HeydeZeroEq ω₁ ω₂ := fun n₁ n₂ h₁ h₂ ↦ by
    have hdir0 : ∀ (m : ℝ) n h, (d m).pontryaginCharFun (realZModTwoGroupChar 0 n h) = 1 :=
      fun m n h ↦ by rw [Measure.pontryaginCharFun_dirac, realZModTwoGroupChar_coe_apply]; simp
    dsimp only [ω₁, ω₂]; simp only [Measure.pontryaginCharFun_conv, hdir0, mul_one]
    exact hheyde0 n₁ n₂ h₁ h₂
  have hω₁_fst := hω_fst θ₁ m₁ hθ₁_0; have hω₂_fst := hω_fst θ₂ m₂ hθ₂_0
  have hγ_th : ∀ m : ℝ, InClassTheta (Measure.dirac (m, (0 : ZMod 2))) := fun m ↦
    inClassTheta_of_charFun_eq_phiGaussianZModTwo (σ := 0) (σ' := 0) (m := m) (m' := m) (κ := 1)
      le_rfl le_rfl fun s n ↦ by
        rw [Measure.pontryaginCharFun_dirac, realZModTwoChar_coe_apply]
        rcases zmodTwo_cases n with rfl | rfl <;> simp [mul_comm, mul_left_comm]
  have hθ_rec : ∀ (θ : Measure (ℝ × ZMod 2 × G)) [IsProbabilityMeasure θ] (m : ℝ),
      θ = (Measure.dirac (m, (0 : ZMod 2))).map (embedRealZModTwo G) ∗ (θ ∗ d m) := fun θ _ m ↦ by
    rw [Measure.map_dirac' (measurable_embedRealZModTwo G) (m, (0 : ZMod 2)),
      embedRealZModTwo_apply, Measure.conv_comm, Measure.conv_assoc, Measure.dirac_conv,
      Measure.map_dirac' (measurable_const_add _) (m, (0 : ZMod 2), (0 : G)),
      show (-m, (0 : ZMod 2), (0 : G)) + (m, 0, 0) = 0 by ext <;> simp, Measure.conv_dirac_zero]
  exact ⟨Measure.dirac (m₁, 0), Measure.dirac (m₂, 0), ω₁, ω₂, hγ_th m₁, hγ_th m₂, hω₁_prob,
    hω₂_prob, hω_supp θ₁ m₁ hθ₁_supp hω₁_fst, hω_supp θ₂ m₂ hθ₂_supp hω₂_fst,
    exists_zmodTwo_factor_of_ae_fst_zero_heyde hno2 (conv_dirac_charFun_ne _ hθ₁_ne)
      (conv_dirac_charFun_ne _ hθ₂_ne) hω₁_fst hω₂_fst hω_heyde0, hθ_rec θ₁ m₁, hθ_rec θ₂ m₂⟩

end Step4567

end FiniteGHelpers

end MainTheoremHelpers

/-! ### Part 3: Main Theorem (`\label{th1}`, `main.tex:500-938`) -/

section MainTheorem

/-- **Heyde characterization on `ℝ × ZMod 2 × G` (characteristic-function form, `a ≠ -1`)**:
for a finite discrete Abelian group `G` without elements of order `2`, a topological automorphism
`realZModTwoGroupAut a ha0 α_G` with `a ≠ -1`, and probability distributions `μ₁, μ₂` on
`ℝ × ZMod 2 × G` with nonvanishing characteristic functions satisfying the Heyde functional
equation, `μ_j = γ_j ∗ ω_j ∗ dirac (0, 0, g_j)` where `γ_j ∈ InClassTheta` on `ℝ × ZMod 2`,
`ω_j` are probability measures supported on `{0} × ZMod 2 × kerOneAdd α_G`, and either
`ω₁ = ω₂ ∗ ϑ₂` or `ω₂ = ω₁ ∗ ϑ₁` for a probability measure `ϑ_j` on `ZMod 2`. -/
theorem main_heyde_charFun_ne_neg_one {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (hno2 : ∀ g : G, g + g = 0 → g = 0) {a : ℝ} (ha0 : a ≠ 0) (han1 : a ≠ -1) (α_G : G ≃+ G)
    {μ₁ μ₂ : Measure (ℝ × ZMod 2 × G)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_ne : ∀ y, μ₁.pontryaginCharFun y ≠ 0) (hμ₂_ne : ∀ y, μ₂.pontryaginCharFun y ≠ 0)
    (hheyde : heydeEq (realZModTwoGroupAut a ha0 α_G) μ₁ μ₂) :
    ∃ (γ₁ γ₂ : Measure (ℝ × ZMod 2)) (ω₁ ω₂ : Measure (ℝ × ZMod 2 × G)) (g₁ g₂ : G),
      InClassTheta γ₁ ∧ InClassTheta γ₂ ∧
      IsProbabilityMeasure ω₁ ∧ IsProbabilityMeasure ω₂ ∧
      ω₁ {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧
      ω₂ {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧
      ((∃ ϑ₂ : Measure (ZMod 2), IsProbabilityMeasure ϑ₂ ∧ ω₁ = ω₂ ∗ ϑ₂.map (embedZModTwo G)) ∨
        (∃ ϑ₁ : Measure (ZMod 2), IsProbabilityMeasure ϑ₁ ∧ ω₂ = ω₁ ∗ ϑ₁.map (embedZModTwo G))) ∧
      μ₁ = γ₁.map (embedRealZModTwo G) ∗ ω₁ ∗ Measure.dirac (0, 0, g₁) ∧
      μ₂ = γ₂.map (embedRealZModTwo G) ∗ ω₂ ∗ Measure.dirac (0, 0, g₂) := by
  obtain ⟨θ₁, θ₂, _, _, g₁, g₂, hθ₁_ne, hθ₂_ne, hθ₁_supp, hθ₂_supp, hμ₁_eq, hμ₂_eq, hθ_heyde⟩ :=
    step1_reduce_to_kerOneAdd_neg hno2 ha0 α_G hμ₁_ne hμ₂_ne hheyde
  suffices htd : ThetaDecomp α_G θ₁ θ₂ by
    obtain ⟨γ₁, γ₂, ω₁, ω₂, hγ₁, hγ₂, hω₁_p, hω₂_p, hω₁_s, hω₂_s, hrel, hθ₁_e, hθ₂_e⟩ := htd
    exact ⟨γ₁, γ₂, ω₁, ω₂, g₁, g₂, hγ₁, hγ₂, hω₁_p, hω₂_p, hω₁_s, hω₂_s, hrel,
      by rw [hμ₁_eq, hθ₁_e, Measure.conv_assoc], by rw [hμ₂_eq, hθ₂_e, Measure.conv_assoc]⟩
  let projRZ : (ℝ × ZMod 2 × G) →ₜ+ (ℝ × ZMod 2) :=
    (ContinuousAddMonoidHom.fst ℝ (ZMod 2 × G)).prod
      ((ContinuousAddMonoidHom.fst (ZMod 2) G).comp (ContinuousAddMonoidHom.snd ℝ (ZMod 2 × G)))
  have hRZ_char : ∀ (θ : Measure (ℝ × ZMod 2 × G)) (s : ℝ) (n : ZMod 2),
      (θ.map projRZ).pontryaginCharFun (realZModTwoChar s n) =
        θ.pontryaginCharFun (realZModTwoGroupChar s n 1) := fun θ s n ↦ by
    rw [Measure.pontryaginCharFun_map]; congr 1
    exact PontryaginDual.ext fun x ↦ by
      rw [← ofAdd_toAdd x]; rcases x.toAdd with ⟨t, m, g⟩; simp [projRZ]
  have hRZ_heyde : heydeEq (realZModTwoAut a ha0) (θ₁.map projRZ) (θ₂.map projRZ) := by
    rw [heydeEq_def]; intro u v
    obtain ⟨⟨s₁, n₁⟩, rfl, -⟩ := existsUnique_realZModTwoChar u
    obtain ⟨⟨s₂, n₂⟩, rfl, -⟩ := existsUnique_realZModTwoChar v; dsimp only
    have hspec := (heydeEq_def _ _ _).mp hθ_heyde
      (realZModTwoGroupChar s₁ n₁ 1) (realZModTwoGroupChar s₂ n₂ 1)
    simp only [adjointAut_realZModTwoGroupAut_apply, map_one, realZModTwoGroupChar_inv, inv_one,
      ← realZModTwoGroupChar_mul, mul_one] at hspec
    simpa only [adjointAut_realZModTwoAut_apply, realZModTwoChar_inv, ← realZModTwoChar_add,
      hRZ_char] using hspec
  have hRZ_ne : ∀ (θ : Measure (ℝ × ZMod 2 × G)), (∀ y, θ.pontryaginCharFun y ≠ 0) →
      ∀ y, (θ.map projRZ).pontryaginCharFun y ≠ 0 := fun θ hne y ↦ by
    obtain ⟨⟨s, n⟩, rfl, -⟩ := existsUnique_realZModTwoChar y
    dsimp only; rw [hRZ_char]; exact hne _
  have hth := realZModTwo_heyde_charFun_inClassTheta (hRZ_ne θ₁ hθ₁_ne) (hRZ_ne θ₂ hθ₂_ne)
    ha0 han1 hRZ_heyde
  rw [inClassTheta_iff, inClassTheta_iff] at hth
  obtain ⟨⟨_, σ₁, σ₁', m₁, m₁', κ₁, hσ₁_nn, _, hθ₁_m, hcase₁⟩,
    ⟨_, σ₂, σ₂', m₂, m₂', κ₂, hσ₂_nn, _, hθ₂_m, hcase₂⟩⟩ := hth
  have hθ₁_marg : ∀ s n, θ₁.pontryaginCharFun (realZModTwoGroupChar s n 1) =
      phiGaussianZModTwo σ₁ σ₁' m₁ m₁' κ₁ s n := fun s n ↦ by rw [← hRZ_char]; exact hθ₁_m s n
  have hθ₂_marg : ∀ s n, θ₂.pontryaginCharFun (realZModTwoGroupChar s n 1) =
      phiGaussianZModTwo σ₂ σ₂' m₂ m₂' κ₂ s n := fun s n ↦ by rw [← hRZ_char]; exact hθ₂_m s n
  have hslice_n : ∀ (n : ZMod 2) (s₁ s₂ : ℝ),
      θ₁.pontryaginCharFun (realZModTwoGroupChar (s₁ + s₂) n 1) *
          θ₂.pontryaginCharFun (realZModTwoGroupChar (s₁ + a * s₂) n 1) =
        θ₁.pontryaginCharFun (realZModTwoGroupChar (s₁ - s₂) n 1) *
          θ₂.pontryaginCharFun (realZModTwoGroupChar (s₁ - a * s₂) n 1) := fun n s₁ s₂ ↦ by
    simpa only [adjointAut_realZModTwoAut_apply, realZModTwoChar_inv, ← realZModTwoChar_add,
      add_zero, hRZ_char, ← sub_eq_add_neg] using
      (heydeEq_def _ _ _).mp hRZ_heyde (realZModTwoChar s₁ n) (realZModTwoChar s₂ 0)
  obtain ⟨hσ_bal, hm_bal⟩ := quadratic_params_balance (σ₁ := σ₁) (σ₂ := σ₂) (m₁ := m₁) (m₂ := m₂)
    (a := a) fun s₁ s₂ ↦ by
      simpa only [hθ₁_marg, hθ₂_marg, phiGaussianZModTwo_zero] using hslice_n 0 s₁ s₂
  obtain ⟨hσ'_bal, hm'_bal⟩ := quadratic_params_balance (σ₁ := σ₁') (σ₂ := σ₂') (m₁ := m₁')
    (m₂ := m₂') (a := a) fun s₁ s₂ ↦ by
      have h := hslice_n 1 s₁ s₂; simp only [hθ₁_marg, hθ₂_marg, phiGaussianZModTwo_one] at h
      exact mul_left_cancel₀ (mul_ne_zero (kappa_ne_zero_of_marg hθ₁_ne hθ₁_marg)
        (kappa_ne_zero_of_marg hθ₂_ne hθ₂_marg)) (by linear_combination h)
  have hheyde0 : HeydeZeroEq θ₁ θ₂ := fun n₁ n₂ h₁ h₂ ↦ by
    simpa [adjointAut_realZModTwoGroupAut_apply, adjointAut_neg_discrete, mul_zero,
      realZModTwoGroupChar_inv, neg_zero, inv_inv, ← realZModTwoGroupChar_mul, add_zero] using
      (heydeEq_def _ _ _).mp hθ_heyde (realZModTwoGroupChar 0 n₁ h₁) (realZModTwoGroupChar 0 n₂ h₂)
  rcases eq_or_lt_of_le hσ₁_nn with hσ₁_zero | hσ₁_pos
  · have hσ₂_zero : σ₂ = 0 := by
      rw [← hσ₁_zero, zero_add] at hσ_bal; exact (mul_eq_zero.mp hσ_bal).resolve_left ha0
    exact step7_zero_variance_case hno2 α_G hθ₁_ne hθ₂_ne hθ₁_supp hθ₂_supp hheyde0
      (fun s ↦ by simpa [← hσ₁_zero, phiGaussianZModTwo_zero] using hθ₁_marg s 0)
      (fun s ↦ by simpa [hσ₂_zero, phiGaussianZModTwo_zero] using hθ₂_marg s 0)
  · have hσ₂_pos : 0 < σ₂ := (eq_or_lt_of_le hσ₂_nn).resolve_left fun h0 ↦ by
      rw [← h0, mul_zero, add_zero] at hσ_bal; linarith
    obtain ⟨hθ₁_fac, hθ₂_fac⟩ := step2_3_hadamard_factorization hno2 ha0 han1 hθ₁_ne hθ₂_ne
      hθ_heyde hσ₁_pos hσ₂_pos hθ₁_marg hθ₂_marg hσ_bal hm_bal hm'_bal
    rcases hcase₁ with ⟨hσ₁', hσ₁_lt, -, -⟩ | ⟨hσ₁_eq, hm₁_eq, -⟩
    · rcases hcase₂ with ⟨hσ₂', hσ₂_lt, -, -⟩ | ⟨hσ₂_eq, -, -⟩
      · exact step4_5_6_strict_case hno2 α_G hθ₁_ne hθ₂_ne hθ₁_supp hθ₂_supp hheyde0
          hσ₁' hσ₁_lt hσ₂' hσ₂_lt hθ₁_fac hθ₂_fac
      · exfalso; have : (σ₁ - σ₁') + a * (σ₂ - σ₂') = 0 := by linarith
        rw [hσ₂_eq, sub_self, mul_zero, add_zero] at this; linarith
    · rcases hcase₂ with ⟨-, hσ₂_lt, -, -⟩ | ⟨hσ₂_eq, hm₂_eq, -⟩
      · exfalso; have : (σ₁ - σ₁') + a * (σ₂ - σ₂') = 0 := by linarith
        rw [hσ₁_eq, sub_self, zero_add] at this
        have : σ₂ - σ₂' = 0 := (mul_eq_zero.mp this).resolve_left ha0; linarith
      · rw [← hσ₁_eq, ← hm₁_eq] at hθ₁_fac; rw [← hσ₂_eq, ← hm₂_eq] at hθ₂_fac
        exact step6_equal_case hno2 α_G hθ₁_ne hθ₂_ne hθ₁_supp hθ₂_supp hheyde0
          hσ₁_pos.le hσ₂_pos.le hθ₁_fac hθ₂_fac

/-- **Heyde characterization on `ℝ × ZMod 2 × G` (characteristic-function form, `a = -1`)**:
when `a = -1`, `μ_j = ω_j ∗ dirac (0, 0, g_j)` where `ω_j` are probability measures supported on
`ℝ × ZMod 2 × kerOneAdd α_G` and either `ω₁ = ω₂ ∗ ϑ₂` or `ω₂ = ω₁ ∗ ϑ₁` for a probability measure
`ϑ_j` on `ZMod 2`. -/
theorem main_heyde_charFun_eq_neg_one {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (hno2 : ∀ g : G, g + g = 0 → g = 0) (α_G : G ≃+ G)
    {μ₁ μ₂ : Measure (ℝ × ZMod 2 × G)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_ne : ∀ y, μ₁.pontryaginCharFun y ≠ 0) (hμ₂_ne : ∀ y, μ₂.pontryaginCharFun y ≠ 0)
    (hheyde : heydeEq (realZModTwoGroupAut (-1) (neg_ne_zero.mpr one_ne_zero) α_G) μ₁ μ₂) :
    ∃ (ω₁ ω₂ : Measure (ℝ × ZMod 2 × G)) (g₁ g₂ : G),
      IsProbabilityMeasure ω₁ ∧ IsProbabilityMeasure ω₂ ∧
      ω₁ {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧ ω₂ {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧
      ((∃ ϑ₂ : Measure (ZMod 2), IsProbabilityMeasure ϑ₂ ∧ ω₁ = ω₂ ∗ ϑ₂.map (embedZModTwo G)) ∨
        (∃ ϑ₁ : Measure (ZMod 2), IsProbabilityMeasure ϑ₁ ∧ ω₂ = ω₁ ∗ ϑ₁.map (embedZModTwo G))) ∧
      μ₁ = ω₁ ∗ Measure.dirac (0, 0, g₁) ∧ μ₂ = ω₂ ∗ Measure.dirac (0, 0, g₂) := by
  obtain ⟨ω₁, ω₂, hω₁_prob, hω₂_prob, g₁, g₂, hω₁_ne, hω₂_ne, hω₁_supp, hω₂_supp,
    hμ₁_eq, hμ₂_eq, hω_heyde⟩ :=
    step1_reduce_to_kerOneAdd_neg hno2 (neg_ne_zero.mpr one_ne_zero) α_G hμ₁_ne hμ₂_ne hheyde
  rw [show realZModTwoGroupAut (-1) (neg_ne_zero.mpr one_ne_zero) (AddEquiv.neg G) =
      negAut (ℝ × ZMod 2 × G) by ext ⟨t, m, g⟩ <;> simp] at hω_heyde
  exact ⟨ω₁, ω₂, g₁, g₂, hω₁_prob, hω₂_prob, hω₁_supp, hω₂_supp,
    negAut_heyde_zmodTwo_factor hno2 hω₁_ne hω₂_ne hω_heyde, hμ₁_eq, hμ₂_eq⟩

/-- **Group analogue of Heyde's theorem on `ℝ × ZMod 2 × G`**: for a finite discrete Abelian
group `G` containing no elements of order `2` and `α = realZModTwoGroupAut a ha0 α_G`, conditional
symmetry of `ξ₁ + α ∘ ξ₂` given `ξ₁ + ξ₂` for independent random variables with nonvanishing
characteristic functions forces `μ_j = γ_j ∗ ω_j ∗ dirac (0, 0, g_j)` (`γ_j ∈ InClassTheta`) when
`a ≠ -1`, and `μ_j = ω_j ∗ dirac (0, 0, g_j)` on `ℝ × ZMod 2 × kerOneAdd α_G` when `a = -1`. -/
theorem main_heyde_theorem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Type*} [AddCommGroup G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (hno2 : ∀ g : G, g + g = 0 → g = 0) {a : ℝ} (ha0 : a ≠ 0) (α_G : G ≃+ G)
    {ξ₁ ξ₂ : Ω → ℝ × ZMod 2 × G} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hindep : IndepFun ξ₁ ξ₂ P)
    (hμ₁_ne : ∀ y, (P.map ξ₁).pontryaginCharFun y ≠ 0)
    (hμ₂_ne : ∀ y, (P.map ξ₂).pontryaginCharFun y ≠ 0)
    (hsymm : IsCondSymm (fun ω ↦ ξ₁ ω + realZModTwoGroupAut a ha0 α_G (ξ₂ ω))
      (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    (a ≠ -1 →
      ∃ (γ₁ γ₂ : Measure (ℝ × ZMod 2)) (ω₁ ω₂ : Measure (ℝ × ZMod 2 × G)) (g₁ g₂ : G),
        InClassTheta γ₁ ∧ InClassTheta γ₂ ∧
        IsProbabilityMeasure ω₁ ∧ IsProbabilityMeasure ω₂ ∧
        ω₁ {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧
        ω₂ {p | p.1 = 0 ∧ p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧
        ((∃ ϑ₂ : Measure (ZMod 2), IsProbabilityMeasure ϑ₂ ∧ ω₁ = ω₂ ∗ ϑ₂.map (embedZModTwo G)) ∨
          (∃ ϑ₁ : Measure (ZMod 2), IsProbabilityMeasure ϑ₁ ∧ ω₂ = ω₁ ∗ ϑ₁.map (embedZModTwo G))) ∧
        P.map ξ₁ = γ₁.map (embedRealZModTwo G) ∗ ω₁ ∗ Measure.dirac (0, 0, g₁) ∧
        P.map ξ₂ = γ₂.map (embedRealZModTwo G) ∗ ω₂ ∗ Measure.dirac (0, 0, g₂)) ∧
    (a = -1 →
      ∃ (ω₁ ω₂ : Measure (ℝ × ZMod 2 × G)) (g₁ g₂ : G),
        IsProbabilityMeasure ω₁ ∧ IsProbabilityMeasure ω₂ ∧
        ω₁ {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧ ω₂ {p | p.2.2 ∈ kerOneAdd α_G}ᶜ = 0 ∧
        ((∃ ϑ₂ : Measure (ZMod 2), IsProbabilityMeasure ϑ₂ ∧ ω₁ = ω₂ ∗ ϑ₂.map (embedZModTwo G)) ∨
          (∃ ϑ₁ : Measure (ZMod 2), IsProbabilityMeasure ϑ₁ ∧ ω₂ = ω₁ ∗ ϑ₁.map (embedZModTwo G))) ∧
        P.map ξ₁ = ω₁ ∗ Measure.dirac (0, 0, g₁) ∧ P.map ξ₂ = ω₂ ∗ Measure.dirac (0, 0, g₂)) := by
  have hheyde : heydeEq (realZModTwoGroupAut a ha0 α_G) (P.map ξ₁) (P.map ξ₂) :=
    (isCondSymm_iff_heydeEq (realZModTwoGroupAut a ha0 α_G) hξ₁ hξ₂ hindep).mp hsymm
  refine ⟨fun han1 ↦ main_heyde_charFun_ne_neg_one hno2 ha0 han1 α_G hμ₁_ne hμ₂_ne hheyde,
    fun h ↦ by subst h; exact main_heyde_charFun_eq_neg_one hno2 α_G hμ₁_ne hμ₂_ne hheyde⟩

end MainTheorem

end Papers.arxiv_2405_20087

end
