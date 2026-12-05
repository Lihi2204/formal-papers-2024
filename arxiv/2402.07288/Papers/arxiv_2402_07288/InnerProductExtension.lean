module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "On large submodules in
   Hilbert C⁎-modules", arXiv:2402.07288, https://arxiv.org/abs/2402.07288, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128781. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07288.Defs
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-!
# Extending the Inner Product by Essential Right Ideals

This file formalizes Section 7 of V. Manuilov's paper on large submodules in Hilbert $C^*$-modules:
positivity and norm characterization via essential right ideals (Lemmas 7.5 and 7.6), the
intermediate right $A$-submodules `M₁`, `M₀`, and `M̃ = closure M₀` inside the dual module `M'`
(Lemmas 7.1–7.3), the $A$-valued pre-Hilbert $C^*$-module inner product on `M₀` (Lemma 7.4),
coincidence of the inner-product norm with the dual norm on `M₀` (Theorem 7.7), and the unique
Hilbert $C^*$-module inner product on `M̃` extending the inner product of `M` (Theorem 7.8).

All proofs use standard Lean axioms.
-/

public section

open MulOpposite Filter Topology
open scoped ComplexOrder

namespace Papers.arxiv_2402_07288

/-! ### Helper Lemmas on Right Ideals and $C^*$-Algebras -/

/-- The whole algebra `A` viewed as a right ideal. -/
def RightIdeal.top (A : Type*) [NonUnitalCStarAlgebra A] : RightIdeal A where
  toSubmodule := ⊤
  mul_mem_right' _ _ := trivial

section Helpers

variable {A : Type*} [NonUnitalCStarAlgebra A]

private lemma eq_zero_of_star_mul_self_eq_zero {x : A} (h : star x * x = 0) : x = 0 := by
  have hnorm : ‖x‖ * ‖x‖ = 0 := by
    rw [← CStarRing.norm_star_mul_self, h, norm_zero]
  exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)

private lemma eq_zero_of_mul_star_self_eq_zero {x : A} (h : x * star x = 0) : x = 0 := by
  have h1 : star (star x) * star x = 0 := by simpa using h
  have h2 : star x = 0 := eq_zero_of_star_mul_self_eq_zero h1
  simpa using congrArg star h2

@[simp]
lemma RightIdeal.mem_top (x : A) : x ∈ RightIdeal.top A := trivial

lemma RightIdeal.isClosed_top : IsClosed ((RightIdeal.top A : RightIdeal A) : Set A) :=
  isClosed_univ

lemma isEssential_top : IsEssentialRightIdeal (RightIdeal.top A) := by
  rw [isEssentialRightIdeal_def]
  intro I ⟨x, hxI, hx0⟩
  exact ⟨x, trivial, hxI, hx0⟩

/-- The pullback right ideal `{x ∈ A | a * x ∈ J}` of a right ideal `J` along left multiplication
by `a`. -/
def RightIdeal.pullbackLeft (a : A) (J : RightIdeal A) : RightIdeal A where
  toSubmodule :=
    { carrier := {x : A | a * x ∈ J}
      add_mem' := fun hx hy ↦ by
        change a * (_ + _) ∈ J; rw [mul_add]; exact J.add_mem hx hy
      zero_mem' := by change a * 0 ∈ J; rw [mul_zero]; exact J.zero_mem
      smul_mem' := fun c _ hx ↦ by
        change a * (c • _) ∈ J; rw [mul_smul_comm]; exact J.smul_mem c hx }
  mul_mem_right' := fun {x} hx b ↦ by
    change a * (x * b) ∈ J; rw [← mul_assoc]; exact J.mul_mem_right hx b

@[simp]
lemma RightIdeal.mem_pullbackLeft {a : A} {J : RightIdeal A} {x : A} :
    x ∈ RightIdeal.pullbackLeft a J ↔ a * x ∈ J := by rfl

lemma RightIdeal.isClosed_pullbackLeft (a : A) {J : RightIdeal A} (hJ : IsClosed (J : Set A)) :
    IsClosed ((RightIdeal.pullbackLeft a J : RightIdeal A) : Set A) :=
  hJ.preimage (continuous_const.mul continuous_id)

lemma isEssential_pullbackLeft (a : A) {J : RightIdeal A} (hJ : IsEssentialRightIdeal J) :
    IsEssentialRightIdeal (RightIdeal.pullbackLeft a J) := by
  rw [isEssentialRightIdeal_iff_prime, isEssentialRightIdeal'_def] at hJ ⊢
  intro b hb
  by_cases hab : a * b = 0
  · refine ⟨star b, ?_, fun h0 ↦ hb (eq_zero_of_mul_star_self_eq_zero h0)⟩
    change a * (b * star b) ∈ J
    rw [← mul_assoc, hab, zero_mul]
    exact J.zero_mem
  · obtain ⟨c, hcJ, hc0⟩ := hJ (a * b) hab
    refine ⟨c, ?_, fun hbc ↦ hc0 (by rw [mul_assoc, hbc, mul_zero])⟩
    change a * (b * c) ∈ J
    rwa [← mul_assoc]

/-- Two elements of a $C^*$-algebra whose sesquilinear forms `x* a y` agree on an essential right
ideal `J` must be equal. -/
lemma eq_of_forall_star_mul_mul_eq {J : RightIdeal A} (hJ : IsEssentialRightIdeal J)
    {a b : A} (h : ∀ x ∈ J, ∀ y ∈ J, star x * a * y = star x * b * y) : a = b := by
  have hthick := isThick_of_isEssential hJ
  rw [isThickRightIdeal_def] at hthick
  have hleft : ∀ x ∈ J, star x * (a - b) = 0 := fun x hx ↦
    hthick (star x * (a - b)) fun y hy ↦ by
      rw [mul_sub, sub_mul, sub_eq_zero]
      exact h x hx y hy
  have hstar : star (a - b) = 0 :=
    hthick (star (a - b)) fun x hx ↦ by
      simpa [star_mul] using congrArg star (hleft x hx)
  exact sub_eq_zero.mp (by simpa using congrArg star hstar)

/-- The canonical map `ι_J : A → (J × A → A)` sending `a` to `(x, y) ↦ x* a y`. -/
def iotaMap (J : RightIdeal A) (a : A) (x : J) (y : A) : A :=
  star x.1 * a * y

@[simp]
lemma iotaMap_apply (J : RightIdeal A) (a : A) (x : J) (y : A) :
    iotaMap J a x y = star x.1 * a * y := by rfl

/-- When `J` is essential, `ι_J` is injective. -/
theorem iotaMap_injective {J : RightIdeal A} (hJ : IsEssentialRightIdeal J) :
    Function.Injective (iotaMap J) := fun _ _ hab ↦
  eq_of_forall_star_mul_mul_eq hJ fun x hx y _ ↦ by
    simpa [iotaMap_apply] using congrFun (congrFun hab ⟨x, hx⟩) y

/-- The hereditary $C^*$-subalgebra `J ∩ J*` associated to a right ideal `J`. -/
private def rightIdealStarSubalgebra (J : RightIdeal A) : NonUnitalStarSubalgebra ℂ A where
  carrier := {x : A | x ∈ J ∧ star x ∈ J}
  add_mem' hx hy := ⟨J.add_mem hx.1 hy.1, by rw [star_add]; exact J.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨J.zero_mem, by rw [star_zero]; exact J.zero_mem⟩
  smul_mem' c _ hx := ⟨J.smul_mem c hx.1, by rw [star_smul]; exact J.smul_mem (star c) hx.2⟩
  mul_mem' hx hy := ⟨J.mul_mem_right hx.1 _, by rw [star_mul]; exact J.mul_mem_right hy.2 _⟩
  star_mem' hx := ⟨hx.2, by simpa using hx.1⟩

private lemma isClosed_rightIdealStarSubalgebra {J : RightIdeal A} (hJcl : IsClosed (J : Set A)) :
    IsClosed ((rightIdealStarSubalgebra J : NonUnitalStarSubalgebra ℂ A) : Set A) :=
  hJcl.inter (hJcl.preimage continuous_star)

private lemma norm_star_mul_mul_le (a x : A) : ‖star x * a * x‖ ≤ ‖x‖ ^ 2 * ‖a‖ := by
  calc ‖star x * a * x‖ ≤ ‖star x * a‖ * ‖x‖ := norm_mul_le _ _
    _ ≤ (‖star x‖ * ‖a‖) * ‖x‖ := by gcongr; exact norm_mul_le _ _
    _ = ‖x‖ ^ 2 * ‖a‖ := by rw [norm_star]; ring

end Helpers

/-! ### Lemma 7.5 and Lemma 7.6: Positivity and Norm Formula via Essential Right Ideals -/

section PositivityAndNorm

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Lemma 7.5**: If `c ∈ A` is self-adjoint and `x* c x ≥ 0` for all `x` in an
essential right ideal `J`, then `c ≥ 0`. -/
theorem nonneg_of_forall_conj_nonneg {c : A} (hc : IsSelfAdjoint c)
    {J : RightIdeal A} (hJ : IsEssentialRightIdeal J)
    (hpos : ∀ x ∈ J, 0 ≤ star x * c * x) : 0 ≤ c := by
  rw [CStarAlgebra.nonneg_iff_isSelfAdjoint_and_negPart_eq_zero]
  refine ⟨hc, ?_⟩
  by_contra hc_neg
  have hJ' := (isEssentialRightIdeal_iff_prime J).mp hJ
  rw [isEssentialRightIdeal'_def] at hJ'
  obtain ⟨a, hxaJ, hxa0⟩ := hJ' c⁻ hc_neg
  set x : A := c⁻ * a
  have hcn_nonneg : 0 ≤ c⁻ := CFC.negPart_nonneg c
  have hcn_sa : IsSelfAdjoint c⁻ := hcn_nonneg.isSelfAdjoint
  have hcp_mul : c⁻ * c⁺ = 0 := CFC.negPart_mul_posPart c
  have hdecomp : c⁺ - c⁻ = c := CFC.posPart_sub_negPart c hc
  set s : A := CFC.sqrt c⁻
  have hs_sa : IsSelfAdjoint s := (CFC.sqrt_nonneg c⁻).isSelfAdjoint
  have hs_sq : s * s = c⁻ := CFC.sqrt_mul_sqrt_self c⁻ hcn_nonneg
  set t : A := s * c⁻ * a
  have hstar_t : star t * t = star a * (c⁻ * c⁻ * c⁻) * a := by
    calc star t * t = (star a * star c⁻ * star s) * (s * c⁻ * a) := by
          simp [t, star_mul, mul_assoc]
      _ = star a * c⁻ * (s * s) * c⁻ * a := by
          rw [hcn_sa.star_eq, hs_sa.star_eq]; simp [mul_assoc]
      _ = star a * (c⁻ * c⁻ * c⁻) * a := by rw [hs_sq]; simp [mul_assoc]
  have hconj : star x * c * x = -(star t * t) := by
    calc star x * c * x = (star a * star c⁻) * (c⁺ - c⁻) * (c⁻ * a) := by
          simp [x, star_mul, hdecomp]
      _ = star a * (c⁻ * c⁺ - c⁻ * c⁻) * (c⁻ * a) := by
          rw [hcn_sa.star_eq, mul_sub, ← mul_assoc, mul_assoc (star a)]
          simp [mul_assoc]
      _ = -(star a * (c⁻ * c⁻ * c⁻) * a) := by rw [hcp_mul, zero_sub]; simp [mul_assoc]
      _ = -(star t * t) := by rw [hstar_t]
  have ht0 : t = 0 := eq_zero_of_star_mul_self_eq_zero <|
    le_antisymm (neg_nonneg.mp (hconj ▸ hpos x hxaJ)) (star_mul_self_nonneg t)
  have hcn2a : c⁻ * c⁻ * a = 0 := by
    calc c⁻ * c⁻ * a = (s * s) * c⁻ * a := by rw [hs_sq]
      _ = s * t := by simp [t, mul_assoc]
      _ = 0 := by rw [ht0, mul_zero]
  set b : A := a * star a
  have hb_nonneg : 0 ≤ b := mul_star_self_nonneg a
  have hb_sa : IsSelfAdjoint b := hb_nonneg.isSelfAdjoint
  have hcn2b : c⁻ * c⁻ * b = 0 := by
    calc c⁻ * c⁻ * b = (c⁻ * c⁻ * a) * star a := by simp [b, mul_assoc]
      _ = 0 := by rw [hcn2a, zero_mul]
  have hcnb_ne : c⁻ * b ≠ 0 := fun h0 ↦ hxa0 <| eq_zero_of_mul_star_self_eq_zero <| by
    calc x * star x = (c⁻ * a) * (star a * star c⁻) := by simp [x, star_mul]
      _ = (c⁻ * b) * c⁻ := by rw [hcn_sa.star_eq]; simp [b, mul_assoc]
      _ = 0 := by rw [h0, zero_mul]
  set y : A := c⁻ * b * c⁻
  have hy_sa : IsSelfAdjoint y := by
    rw [IsSelfAdjoint]; simp [y, star_mul, hcn_sa.star_eq, hb_sa.star_eq, mul_assoc]
  have hy0 : c⁻ * b * c⁻ = 0 := eq_zero_of_star_mul_self_eq_zero <| by
    rw [hy_sa.star_eq]
    calc y * y = c⁻ * b * (c⁻ * c⁻ * b) * c⁻ := by simp [y, mul_assoc]
      _ = 0 := by rw [hcn2b, mul_zero, zero_mul]
  set r : A := CFC.sqrt b
  have hr_sa : IsSelfAdjoint r := (CFC.sqrt_nonneg b).isSelfAdjoint
  have hr_sq : r * r = b := CFC.sqrt_mul_sqrt_self b hb_nonneg
  have hw0 : r * c⁻ = 0 := eq_zero_of_star_mul_self_eq_zero <| by
    calc star (r * c⁻) * (r * c⁻) = c⁻ * (r * r) * c⁻ := by
          simp [star_mul, hcn_sa.star_eq, hr_sa.star_eq, mul_assoc]
      _ = 0 := by rw [hr_sq, hy0]
  have hcnr : c⁻ * r = 0 := by
    simpa [star_mul, hcn_sa.star_eq, hr_sa.star_eq] using congrArg star hw0
  exact hcnb_ne <| by rw [← hr_sq, ← mul_assoc, hcnr, zero_mul]

private lemma conjugate_nonneg_of_nonneg {a : A} (ha : 0 ≤ a) (x : A) :
    0 ≤ star x * a * x := by
  set s : A := CFC.sqrt a
  have hs_sa : IsSelfAdjoint s := (CFC.sqrt_nonneg a).isSelfAdjoint
  have hs_sq : s * s = a := CFC.sqrt_mul_sqrt_self a ha
  have heq : star x * a * x = star (s * x) * (s * x) := by
    calc star x * a * x = star x * (s * s) * x := by rw [hs_sq]
      _ = star (s * x) * (s * x) := by simp [star_mul, hs_sa.star_eq, mul_assoc]
  rw [heq]
  exact star_mul_self_nonneg (s * x)

omit [PartialOrder A] [StarOrderedRing A] in
/-- Along the canonical increasing approximate unit of `B = J ∩ J*`, left multiplication
approximates the identity on every element of the closed right ideal `J`. -/
private lemma tendsto_approxUnit_mul_of_mem {J : RightIdeal A} (hJcl : IsClosed (J : Set A))
    {x : A} (hx : x ∈ J) :
    let B := rightIdealStarSubalgebra J
    have : IsClosed (B : Set A) := isClosed_rightIdealStarSubalgebra hJcl
    let _ : PartialOrder B := CStarAlgebra.spectralOrder B
    let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    Tendsto (fun u : B ↦ (u : A) * x) (CStarAlgebra.approximateUnit B) (𝓝 x) := by
  intro B hBcl _ _
  have hl := CStarAlgebra.increasingApproximateUnit B
  set z : B := ⟨x * star x, J.mul_mem_right hx (star x), by
    simpa [star_mul] using J.mul_mem_right hx (star x)⟩
  have hsub : Tendsto (fun u : B ↦ ‖u * z - z‖) (CStarAlgebra.approximateUnit B) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hl.tendsto_mul_right z)
  have hsq : Tendsto (fun u : B ↦ ‖(u : A) * x - x‖ * ‖(u : A) * x - x‖)
      (CStarAlgebra.approximateUnit B) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hsub.const_mul (2 : ℝ))
    filter_upwards [hl.eventually_star_eq, hl.eventually_norm] with u hu_star hu_norm
    have hu_starA : star (u : A) = (u : A) := congrArg Subtype.val hu_star
    have hy : ((u : A) * x - x) * star ((u : A) * x - x) =
        (((u * z - z) * u - (u * z - z) : B) : A) := by
      simp only [star_sub, star_mul, hu_starA, mul_sub, sub_mul, AddSubgroupClass.coe_sub,
        MulMemClass.coe_mul, z, mul_assoc]
    rw [Real.norm_of_nonneg (mul_self_nonneg _)]
    have hcstar : ‖(u : A) * x - x‖ * ‖(u : A) * x - x‖ =
        ‖((u : A) * x - x) * star ((u : A) * x - x)‖ := by
      have h1 := CStarRing.norm_star_mul_self (x := star ((u : A) * x - x))
      rw [star_star, norm_star] at h1
      exact h1.symm
    rw [hcstar, hy]
    change ‖(u * z - z) * u - (u * z - z)‖ ≤ 2 * ‖u * z - z‖
    calc ‖(u * z - z) * u - (u * z - z)‖
        ≤ ‖(u * z - z) * u‖ + ‖u * z - z‖ := norm_sub_le _ _
      _ ≤ ‖u * z - z‖ * ‖u‖ + ‖u * z - z‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖u * z - z‖ * 1 + ‖u * z - z‖ := by gcongr
      _ = 2 * ‖u * z - z‖ := by ring
  have hnorm0 : Tendsto (fun u : B ↦ ‖(u : A) * x - x‖)
      (CStarAlgebra.approximateUnit B) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_mul_self (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0

private lemma conj_le_star_mul_self_of_forall_conj_norm_le_one
    {a : A} (ha : 0 ≤ a) {J : RightIdeal A} (hJcl : IsClosed (J : Set A))
    (hle : ∀ x ∈ J, ‖x‖ ≤ 1 → ‖star x * a * x‖ ≤ 1) :
    ∀ x ∈ J, star x * a * x ≤ star x * x := by
  set B := rightIdealStarSubalgebra J
  have : IsClosed (B : Set A) := isClosed_rightIdealStarSubalgebra hJcl
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have hl := CStarAlgebra.increasingApproximateUnit B
  intro x hx
  have hux : Tendsto (fun u : B ↦ (u : A) * x) (CStarAlgebra.approximateUnit B) (𝓝 x) :=
    tendsto_approxUnit_mul_of_mem hJcl hx
  have htend : Tendsto (fun u : B ↦ star ((u : A) * x) * a * ((u : A) * x))
      (CStarAlgebra.approximateUnit B) (𝓝 (star x * a * x)) :=
    (hux.star.mul tendsto_const_nhds).mul hux
  refine le_of_tendsto htend ?_
  filter_upwards [hl.eventually_star_eq, hl.eventually_norm] with u hu_star hu_norm
  have hu_starA : star (u : A) = (u : A) := congrArg Subtype.val hu_star
  have huau_le1 : ((star (u : A) * a * (u : A) : A) : Unitization ℂ A) ≤ 1 :=
    (CStarAlgebra.inr_mem_Icc_iff_norm_le.mpr
      ⟨conjugate_nonneg_of_nonneg ha (u : A), hle (u : A) u.2.1 hu_norm⟩).2
  have hconj_u := conjugate_nonneg_of_nonneg (sub_nonneg.mpr huau_le1) (x : Unitization ℂ A)
  have heq_u : star (x : Unitization ℂ A) *
      ((1 : Unitization ℂ A) - ((star (u : A) * a * (u : A) : A) : Unitization ℂ A)) *
      (x : Unitization ℂ A) =
      ((star x * x - star ((u : A) * x) * a * ((u : A) * x) : A) : Unitization ℂ A) := by
    rw [mul_sub, sub_mul, mul_one]
    simp only [Unitization.inr_sub, Unitization.inr_mul, Unitization.inr_star, star_mul, hu_starA,
      mul_assoc]
  rw [heq_u, Unitization.inr_nonneg_iff] at hconj_u
  exact sub_nonneg.mp hconj_u

private lemma norm_le_one_of_forall_conj_norm_le_one
    {a : A} (ha : 0 ≤ a) {J : RightIdeal A} (hJcl : IsClosed (J : Set A))
    (hJ : IsEssentialRightIdeal J)
    (hle : ∀ x ∈ J, ‖x‖ ≤ 1 → ‖star x * a * x‖ ≤ 1) : ‖a‖ ≤ 1 := by
  have hconj := conj_le_star_mul_self_of_forall_conj_norm_le_one ha hJcl hle
  by_cases hunital : ∃ e : A, ∀ y : A, e * y = y
  · obtain ⟨e, he⟩ := hunital
    have hre : ∀ y : A, y * star e = y := fun y ↦ by
      simpa [star_mul] using congrArg star (he (star y))
    have hse : star e = e := (he (star e)).symm.trans (hre e)
    have hpos : ∀ x ∈ J, 0 ≤ star x * (e - a) * x := fun x hx ↦ by
      have h1 : star x * (e - a) * x = star x * x - star x * a * x := by
        rw [mul_sub, sub_mul, mul_assoc (star x) e x, he x]
      rw [h1]
      exact sub_nonneg.mpr (hconj x hx)
    have hale : a ≤ e :=
      sub_nonneg.mp (nonneg_of_forall_conj_nonneg (IsSelfAdjoint.sub hse ha.isSelfAdjoint) hJ hpos)
    have hne_sq : ‖e‖ * ‖e‖ = ‖e‖ := by
      have h1 := CStarRing.norm_star_mul_self (x := e)
      rw [hse, he e] at h1; exact h1.symm
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hale ha).trans (by nlinarith [norm_nonneg e])
  · let Jplus : RightIdeal (Unitization ℂ A) :=
      { toSubmodule :=
          { carrier := Unitization.inr '' (J : Set A)
            add_mem' := by
              rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
              exact ⟨x + y, J.add_mem hx hy, by simp⟩
            zero_mem' := ⟨0, J.zero_mem, by simp⟩
            smul_mem' := by rintro c _ ⟨x, hx, rfl⟩; exact ⟨c • x, J.smul_mem c hx, by simp⟩ }
        mul_mem_right' := by
          rintro _ ⟨x, hx, rfl⟩ z
          refine ⟨z.fst • x + x * z.snd, J.add_mem (J.smul_mem z.fst hx) (J.mul_mem_right hx z.snd),
            ?_⟩
          ext <;> simp [add_comm] }
    have hJplus_ess : IsEssentialRightIdeal Jplus := by
      rw [isEssentialRightIdeal_def]
      intro I ⟨z, hzI, hz0⟩
      by_cases hA : ∃ y : A, (y : Unitization ℂ A) ∈ I ∧ y ≠ 0
      · let I' : RightIdeal A :=
          { toSubmodule :=
              { carrier := {y : A | (y : Unitization ℂ A) ∈ I}
                add_mem' := fun hx hy ↦ by simpa [Unitization.inr_add] using I.add_mem hx hy
                zero_mem' := by simp [Unitization.inr_zero]
                smul_mem' := fun c _ hx ↦ by
                  simpa [Unitization.inr_smul] using I.smul_mem c hx }
            mul_mem_right' := fun {y} hy b ↦ by
              change ((y * b : A) : Unitization ℂ A) ∈ I
              rw [Unitization.inr_mul]; exact I.mul_mem_right hy (b : Unitization ℂ A) }
        rw [isEssentialRightIdeal_def] at hJ
        obtain ⟨x, hxJ, hxI', hx0⟩ := hJ I' hA
        exact ⟨(x : Unitization ℂ A), ⟨x, hxJ, rfl⟩, hxI',
          fun h0 ↦ hx0 (Unitization.inr_injective (by simpa using h0))⟩
      · exfalso
        push Not at hA
        have hfst : z.fst ≠ 0 := fun h0 ↦ by
          have hz_inr : z = (z.snd : Unitization ℂ A) := by ext <;> simp [h0]
          exact hz0 (by rw [hz_inr, hA z.snd (hz_inr ▸ hzI), Unitization.inr_zero])
        refine hunital ⟨-(z.fst⁻¹ • z.snd), fun y ↦ ?_⟩
        have hwI : (z.fst⁻¹ • z) * (y : Unitization ℂ A) ∈ I :=
          I.mul_mem_right (I.smul_mem z.fst⁻¹ hzI) (y : Unitization ℂ A)
        have hw_eq : (z.fst⁻¹ • z) * (y : Unitization ℂ A) =
            ((y - -(z.fst⁻¹ • z.snd) * y : A) : Unitization ℂ A) := by
          ext
          · simp
          · simp [smul_smul, inv_mul_cancel₀ hfst, add_comm]
        exact (sub_eq_zero.mp (hA _ (hw_eq ▸ hwI))).symm
    have hpos_u : ∀ w ∈ Jplus,
        0 ≤ star w * ((1 : Unitization ℂ A) - (a : Unitization ℂ A)) * w := by
      rintro _ ⟨x, hx, rfl⟩
      have heq : star (x : Unitization ℂ A) * ((1 : Unitization ℂ A) - (a : Unitization ℂ A)) *
          (x : Unitization ℂ A) = ((star x * x - star x * a * x : A) : Unitization ℂ A) := by
        rw [mul_sub, sub_mul, mul_one]
        simp [Unitization.inr_sub, Unitization.inr_mul, Unitization.inr_star]
      rw [heq, Unitization.inr_nonneg_iff]
      exact sub_nonneg.mpr (hconj x hx)
    have h1a : 0 ≤ (1 : Unitization ℂ A) - (a : Unitization ℂ A) :=
      nonneg_of_forall_conj_nonneg
        ((IsSelfAdjoint.one (Unitization ℂ A)).sub (Unitization.inr_nonneg a ha).isSelfAdjoint)
        hJplus_ess hpos_u
    exact (CStarAlgebra.inr_mem_Icc_iff_norm_le.mp
      ⟨Unitization.inr_nonneg a ha, sub_nonneg.mp h1a⟩).2

/-- **Lemma 7.6 (general scaled form)**: For a positive element `a ∈ A` and an essential closed
right ideal `J`, `‖a‖ = sup {‖x* a x‖ | x ∈ J, ‖x‖ ≤ 1}`. -/
theorem norm_eq_sSup_conj_rightIdeal {a : A} (ha : 0 ≤ a)
    {J : RightIdeal A} (hJcl : IsClosed (J : Set A)) (hJ : IsEssentialRightIdeal J) :
    ‖a‖ = sSup {‖star x * a * x‖ | (x : A) (_ : x ∈ J) (_ : ‖x‖ ≤ 1)} := by
  set S : Set ℝ := {‖star x * a * x‖ | (x : A) (_ : x ∈ J) (_ : ‖x‖ ≤ 1)}
  have hS_ne : S.Nonempty := ⟨0, 0, J.zero_mem, by simp, by simp⟩
  have hS_bdd : BddAbove S := ⟨‖a‖, by
    rintro _ ⟨x, _, hx1, rfl⟩
    have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    exact (norm_star_mul_mul_le a x).trans (by nlinarith [norm_nonneg a])⟩
  apply le_antisymm
  · set s : ℝ := sSup S
    have hs_nonneg : 0 ≤ s := le_csSup hS_bdd ⟨0, J.zero_mem, by simp, by simp⟩
    rcases eq_or_lt_of_le hs_nonneg with hs0 | hspos
    · have hzero : ∀ x ∈ J, star x * a * x = 0 := fun x hx ↦ by
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          set y : A := (‖x‖⁻¹ : ℝ) • x
          have hyJ : y ∈ J := by
            have hyc : y = ((‖x‖⁻¹ : ℝ) : ℂ) • x := (Complex.coe_smul _ _).symm
            rw [hyc]
            exact J.smul_mem _ hx
          have hy1 : ‖y‖ ≤ 1 := by simp [y, norm_smul, inv_mul_cancel₀ hxn.ne']
          have hy_eq : star y * a * y = 0 :=
            norm_le_zero_iff.mp (hs0.symm ▸ le_csSup hS_bdd ⟨y, hyJ, hy1, rfl⟩)
          have hscale : star y * a * y = (‖x‖⁻¹ * ‖x‖⁻¹ : ℝ) • (star x * a * x) := by
            simp [y, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
          rw [hscale, smul_eq_zero] at hy_eq
          exact hy_eq.resolve_left (mul_ne_zero (inv_ne_zero hxn.ne') (inv_ne_zero hxn.ne'))
      have hneg : 0 ≤ -a :=
        nonneg_of_forall_conj_nonneg ha.isSelfAdjoint.neg hJ fun x hx ↦ by simp [hzero x hx]
      rw [le_antisymm (neg_nonneg.mp hneg) ha, norm_zero]
      exact hs_nonneg
    · set a' : A := s⁻¹ • a
      have ha'_le : ∀ x ∈ J, ‖x‖ ≤ 1 → ‖star x * a' * x‖ ≤ 1 := fun x hx hx1 ↦ by
        have h1 : star x * a' * x = s⁻¹ • (star x * a * x) := by
          simp [a', mul_smul_comm, smul_mul_assoc]
        rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspos.le)]
        calc s⁻¹ * ‖star x * a * x‖ ≤ s⁻¹ * s := by
              gcongr; exact le_csSup hS_bdd ⟨x, hx, hx1, rfl⟩
          _ = 1 := inv_mul_cancel₀ hspos.ne'
      have hnorm_a' := norm_le_one_of_forall_conj_norm_le_one
        (smul_nonneg (inv_nonneg.mpr hspos.le) ha) hJcl hJ ha'_le
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspos.le)] at hnorm_a'
      calc ‖a‖ = s * (s⁻¹ * ‖a‖) := by rw [← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul]
        _ ≤ s * 1 := by gcongr
        _ = s := mul_one s
  · refine csSup_le hS_ne ?_
    rintro _ ⟨x, _, hx1, rfl⟩
    have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    exact (norm_star_mul_mul_le a x).trans (by nlinarith [norm_nonneg a])

/-- **Lemma 7.6**: If `a ≥ 0`, `J` is an essential closed right ideal, and
`sup {‖x* a x‖ | x ∈ J, ‖x‖ = 1} = 1`, then `‖a‖ = 1`. -/
theorem norm_eq_one_of_sSup_conj_eq_one {a : A} (ha : 0 ≤ a)
    {J : RightIdeal A} (hJcl : IsClosed (J : Set A)) (hJ : IsEssentialRightIdeal J)
    (hsup : sSup {‖star x * a * x‖ | (x : A) (_ : x ∈ J) (_ : ‖x‖ = 1)} = 1) :
    ‖a‖ = 1 := by
  set S1 : Set ℝ := {‖star x * a * x‖ | (x : A) (_ : x ∈ J) (_ : ‖x‖ = 1)}
  have hS1_ne : S1.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Real.sSup_empty] at hsup
    norm_num at hsup
  have hS1_bdd : BddAbove S1 := ⟨‖a‖, by
    rintro _ ⟨x, _, hx1, rfl⟩
    simpa [hx1] using norm_star_mul_mul_le a x⟩
  apply le_antisymm
  · rw [norm_eq_sSup_conj_rightIdeal ha hJcl hJ]
    refine csSup_le ⟨0, 0, J.zero_mem, by simp, by simp⟩ ?_
    rintro _ ⟨x, hxJ, hx1, rfl⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set y : A := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hy1 : ‖y‖ = 1 := by simp [y, norm_smul, inv_mul_cancel₀ hxn.ne']
      have hy_le : ‖star y * a * y‖ ≤ 1 := hsup ▸ le_csSup hS1_bdd ⟨y, J.smul_mem _ hxJ, hy1, rfl⟩
      have hscale : ‖star x * a * x‖ = ‖x‖ ^ 2 * ‖star y * a * y‖ := by
        have hx_eq : x = ((‖x‖ : ℝ) : ℂ) • y := by simp [y, smul_smul, mul_inv_cancel₀ hxn.ne']
        conv_lhs => rw [hx_eq]
        simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
          Complex.conj_ofReal]
        rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hxn.le, sq]
      rw [hscale]
      have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      calc ‖x‖ ^ 2 * ‖star y * a * y‖ ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
  · rw [← hsup]
    refine csSup_le hS1_ne ?_
    rintro _ ⟨x, _, hx1, rfl⟩
    simpa [hx1] using norm_star_mul_mul_le a x

end PositivityAndNorm

/-! ### Subspaces `M₁`, `M₀`, `M̃` and Sesquilinear Form `B^{f,g}` (Lemmas 7.1–7.3) -/

/-- The intermediate subspace `M₁ ⊆ M'` of functionals `f` for which `f · J ⊆ j(M)` on some
essential closed right ideal `J` of `A`. -/
def M1 (A M : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M] :
    Set (DualModule A M) :=
  {f | ∃ J : RightIdeal A, IsClosed (J : Set A) ∧ IsEssentialRightIdeal J ∧
    ∀ x ∈ J, ∃ m : M, op x • f = DualModule.embed m}

/-- **Lemma 7.1**: `M₁` is a complex linear subspace of `M'` (and closed under the right
$A$-action via `op_smul_mem_M1`). -/
def M1Submodule (A M : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M] :
    Submodule ℂ (DualModule A M) where
  carrier := M1 A M
  zero_mem' := ⟨RightIdeal.top A, RightIdeal.isClosed_top, isEssential_top,
    fun _ _ ↦ ⟨0, by rw [DualModule.op_smul_zero, DualModule.embed_zero]⟩⟩
  add_mem' := by
    rintro f g ⟨J₁, hJ₁cl, hJ₁, hf⟩ ⟨J₂, hJ₂cl, hJ₂, hg⟩
    refine ⟨J₁.inf J₂, RightIdeal.isClosed_inf hJ₁cl hJ₂cl, isEssential_inf hJ₁ hJ₂, fun x hx ↦ ?_⟩
    rw [RightIdeal.mem_inf] at hx
    obtain ⟨m₁, hm₁⟩ := hf x hx.1
    obtain ⟨m₂, hm₂⟩ := hg x hx.2
    exact ⟨m₁ + m₂, by rw [DualModule.op_smul_add, hm₁, hm₂, DualModule.embed_add]⟩
  smul_mem' := by
    rintro c f ⟨J, hJcl, hJ, hf⟩
    refine ⟨J, hJcl, hJ, fun x hx ↦ ?_⟩
    obtain ⟨m, hm⟩ := hf x hx
    exact ⟨c • m, by rw [DualModule.op_smul_smul_complex, hm, DualModule.embed_smul_complex]⟩

section BFormSection

variable {A M : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]

lemma mem_M1_iff {f : DualModule A M} :
    f ∈ M1 A M ↔ ∃ J : RightIdeal A, IsClosed (J : Set A) ∧ IsEssentialRightIdeal J ∧
      ∀ x ∈ J, ∃ m : M, op x • f = DualModule.embed m := by rfl

@[simp]
lemma mem_M1Submodule {f : DualModule A M} : f ∈ M1Submodule A M ↔ f ∈ M1 A M := by rfl

lemma embed_mem_M1 (m : M) : DualModule.embed (A := A) m ∈ M1 A M :=
  ⟨RightIdeal.top A, RightIdeal.isClosed_top, isEssential_top,
    fun x _ ↦ ⟨op x • m, (DualModule.embed_op_smul x m).symm⟩⟩

lemma op_smul_mem_M1 (a : A) {f : DualModule A M} (hf : f ∈ M1 A M) :
    op a • f ∈ M1 A M := by
  obtain ⟨J, hJcl, hJ, hfJ⟩ := hf
  refine ⟨RightIdeal.pullbackLeft a J, RightIdeal.isClosed_pullbackLeft a hJcl,
    isEssential_pullbackLeft a hJ, fun x hx ↦ ?_⟩
  obtain ⟨m, hm⟩ := hfJ (a * x) hx
  exact ⟨m, by rw [← DualModule.op_smul_mul, hm]⟩

/-- The unique element `m ∈ M` representing `g · x ∈ j(M)` when `x ∈ J` and `g · J ⊆ j(M)`. -/
noncomputable def liftElem (g : DualModule A M) {J : RightIdeal A}
    (hg : ∀ x ∈ J, ∃ m : M, op x • g = DualModule.embed m) {x : A} (hx : x ∈ J) : M :=
  Classical.choose (hg x hx)

lemma embed_liftElem (g : DualModule A M) {J : RightIdeal A}
    (hg : ∀ x ∈ J, ∃ m : M, op x • g = DualModule.embed m) {x : A} (hx : x ∈ J) :
    DualModule.embed (liftElem g hg hx) = op x • g :=
  (Classical.choose_spec (hg x hx)).symm

lemma liftElem_eq_of_embed_eq (g : DualModule A M) {J : RightIdeal A}
    (hg : ∀ x ∈ J, ∃ m : M, op x • g = DualModule.embed m) {x : A} (hx : x ∈ J) {m : M}
    (hm : op x • g = DualModule.embed m) : liftElem g hg hx = m :=
  DualModule.embed_injective ((embed_liftElem g hg hx).trans hm)

/-- The $A$-sesquilinear form `B^{f,g}(x, y) = (f · y)(g · x) = f(g · x) * y` on `J × A`. -/
noncomputable def BForm (f g : DualModule A M) (J : RightIdeal A)
    (hg : ∀ x ∈ J, ∃ m : M, op x • g = DualModule.embed m) (x : J) (y : A) : A :=
  f (liftElem g hg x.2) * y

lemma BForm_apply (f g : DualModule A M) (J : RightIdeal A)
    (hg : ∀ x ∈ J, ∃ m : M, op x • g = DualModule.embed m) (x : J) (y : A) :
    BForm f g J hg x y = f (liftElem g hg x.2) * y := by rfl

/-- **Lemma 7.2**: If `B^{f,g}` equals `ι_{J₁}(a)` on `J₁` and
`ι_{J₂}(a')` on `J₂` for essential right ideals `J₁, J₂`, then `a = a'`. -/
theorem BForm_repr_unique (f g : DualModule A M)
    {J₁ J₂ : RightIdeal A} (hJ₁ : IsEssentialRightIdeal J₁) (hJ₂ : IsEssentialRightIdeal J₂)
    (hg₁ : ∀ x ∈ J₁, ∃ m : M, op x • g = DualModule.embed m)
    (hg₂ : ∀ x ∈ J₂, ∃ m : M, op x • g = DualModule.embed m)
    {a a' : A}
    (h₁ : ∀ (x : J₁) (y : A), BForm f g J₁ hg₁ x y = iotaMap J₁ a x y)
    (h₂ : ∀ (x : J₂) (y : A), BForm f g J₂ hg₂ x y = iotaMap J₂ a' x y) :
    a = a' := by
  refine eq_of_forall_star_mul_mul_eq (isEssential_inf hJ₁ hJ₂) fun x hx y _ ↦ ?_
  rw [RightIdeal.mem_inf] at hx
  have hlift : liftElem g hg₁ hx.1 = liftElem g hg₂ hx.2 :=
    DualModule.embed_injective ((embed_liftElem g hg₁ hx.1).trans (embed_liftElem g hg₂ hx.2).symm)
  have e1 := h₁ ⟨x, hx.1⟩ y
  have e2 := h₂ ⟨x, hx.2⟩ y
  rw [BForm_apply, hlift] at e1
  rw [BForm_apply] at e2
  exact e1.symm.trans e2

private lemma BForm_eq_iotaMap_of_exists (f g : DualModule A M)
    {J₀ J : RightIdeal A} (hJ₀ : IsEssentialRightIdeal J₀)
    (hg₀ : ∀ x ∈ J₀, ∃ m : M, op x • g = DualModule.embed m)
    (hg : ∀ x ∈ J, ∃ m : M, op x • g = DualModule.embed m)
    {a : A} (h₀ : ∀ (x : J₀) (y : A), BForm f g J₀ hg₀ x y = iotaMap J₀ a x y)
    (x : J) (y : A) :
    BForm f g J hg x y = iotaMap J a x y := by
  set m : M := liftElem g hg x.2
  have hm : op x.1 • g = DualModule.embed m := (embed_liftElem g hg x.2).symm
  have hthick := isThick_of_isEssential (isEssential_pullbackLeft x.1 hJ₀)
  rw [isThickRightIdeal_def] at hthick
  set d : A := f m * y - star x.1 * a * y
  have hstar_d : star d = 0 := hthick (star d) fun z hz ↦ by
    have hlift_xz : liftElem g hg₀ hz = op z • m :=
      liftElem_eq_of_embed_eq g hg₀ hz
        (by rw [DualModule.op_smul_mul, hm, DualModule.embed_op_smul])
    have h1 := h₀ ⟨x.1 * z, hz⟩ y
    rw [BForm_apply, hlift_xz, f.map_op_smul, iotaMap_apply] at h1
    have h2 : star z * d = 0 := by
      calc star z * d = star z * (f m * y) - star z * (star x.1 * a * y) := mul_sub _ _ _
        _ = star z * f m * y - star (x.1 * z) * a * y := by simp [star_mul, mul_assoc]
        _ = 0 := sub_eq_zero.mpr h1
    simpa [star_mul] using congrArg star h2
  rw [BForm_apply, iotaMap_apply]
  exact sub_eq_zero.mp (by simpa [d] using congrArg star hstar_d)

end BFormSection

/-- The pre-Hilbert $C^*$-submodule `M₀ = {f ∈ M₁ | B^{f,g} ∈ ι(A) ∀ g ∈ M₁}`. -/
def M0 (A M : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M] :
    Set (DualModule A M) :=
  {f ∈ M1 A M | ∀ g ∈ M1 A M, ∀ (J : RightIdeal A), IsClosed (J : Set A) →
    IsEssentialRightIdeal J → (hg : ∀ x ∈ J, ∃ m : M, op x • g = DualModule.embed m) →
    ∃ a : A, ∀ (x : J) (y : A), BForm f g J hg x y = iotaMap J a x y}

/-- **Lemma 7.3 (part 1)**: `M₀` is a complex linear subspace of `M'`. -/
def M0Submodule (A M : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M] :
    Submodule ℂ (DualModule A M) where
  carrier := M0 A M
  zero_mem' := ⟨(M1Submodule A M).zero_mem, fun _ _ _ _ _ _ ↦
    ⟨0, fun x y ↦ by simp [BForm_apply, iotaMap_apply]⟩⟩
  add_mem' := by
    rintro f₁ f₂ ⟨hf₁1, hf₁0⟩ ⟨hf₂1, hf₂0⟩
    refine ⟨(M1Submodule A M).add_mem hf₁1 hf₂1, fun g hg1 J hJcl hJ hg ↦ ?_⟩
    obtain ⟨a₁, ha₁⟩ := hf₁0 g hg1 J hJcl hJ hg
    obtain ⟨a₂, ha₂⟩ := hf₂0 g hg1 J hJcl hJ hg
    refine ⟨a₁ + a₂, fun x y ↦ ?_⟩
    rw [BForm_apply, DualModule.add_apply, add_mul, ← BForm_apply, ← BForm_apply, ha₁ x y, ha₂ x y]
    simp [iotaMap_apply, mul_add, add_mul]
  smul_mem' := by
    rintro c f ⟨hf1, hf0⟩
    refine ⟨(M1Submodule A M).smul_mem c hf1, fun g hg1 J hJcl hJ hg ↦ ?_⟩
    obtain ⟨a, ha⟩ := hf0 g hg1 J hJcl hJ hg
    refine ⟨c • a, fun x y ↦ ?_⟩
    rw [BForm_apply, DualModule.smul_complex_apply, smul_mul_assoc, ← BForm_apply, ha x y]
    simp [iotaMap_apply, mul_smul_comm, smul_mul_assoc]

/-- The norm closure `M̃ = closure M₀` in the dual module `M'`. -/
noncomputable def Mtilde (A M : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M]
    [CStarModule Aᵐᵒᵖ M] : Set (DualModule A M) :=
  closure (M0 A M)

/-- **Lemma 7.3 (part 2)**: `M̃` is a closed complex linear subspace of `M'`. -/
noncomputable def MtildeSubmodule (A M : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M]
    [CStarModule Aᵐᵒᵖ M] : Submodule ℂ (DualModule A M) :=
  (M0Submodule A M).topologicalClosure

section M0MtildeBasic

variable {A M : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]

lemma mem_M0_iff {f : DualModule A M} :
    f ∈ M0 A M ↔ f ∈ M1 A M ∧ ∀ g ∈ M1 A M, ∀ (J : RightIdeal A), IsClosed (J : Set A) →
      IsEssentialRightIdeal J → (hg : ∀ x ∈ J, ∃ m : M, op x • g = DualModule.embed m) →
      ∃ a : A, ∀ (x : J) (y : A), BForm f g J hg x y = iotaMap J a x y := by rfl

@[simp]
lemma mem_M0Submodule {f : DualModule A M} : f ∈ M0Submodule A M ↔ f ∈ M0 A M := by rfl

/-- By Lemma 7.2, membership in `M₀` is equivalent to `B^{f,g} ∈ ι(A)` on *some* essential closed
right ideal `J` for each `g ∈ M₁`. -/
theorem mem_M0_iff_exists {f : DualModule A M} :
    f ∈ M0 A M ↔ f ∈ M1 A M ∧ ∀ g ∈ M1 A M,
      ∃ (J : RightIdeal A) (_ : IsClosed (J : Set A)) (_ : IsEssentialRightIdeal J)
        (hg : ∀ x ∈ J, ∃ m : M, op x • g = DualModule.embed m) (a : A),
        ∀ (x : J) (y : A), BForm f g J hg x y = iotaMap J a x y := by
  constructor
  · rintro ⟨hf1, hf0⟩
    refine ⟨hf1, fun g hg1 ↦ ?_⟩
    obtain ⟨J, hJcl, hJ, hgJ⟩ := hg1
    obtain ⟨a, ha⟩ := hf0 g ⟨J, hJcl, hJ, hgJ⟩ J hJcl hJ hgJ
    exact ⟨J, hJcl, hJ, hgJ, a, ha⟩
  · rintro ⟨hf1, hfex⟩
    refine ⟨hf1, fun g hg1 J _ _ hgJ ↦ ?_⟩
    obtain ⟨J₀, _, hJ₀, hg₀, a, ha⟩ := hfex g hg1
    exact ⟨a, fun x y ↦ BForm_eq_iotaMap_of_exists f g hJ₀ hg₀ hgJ ha x y⟩

/-- Every element of `M` embeds into `M₀`. -/
theorem embed_mem_M0 (m : M) : DualModule.embed (A := A) m ∈ M0 A M := by
  refine ⟨embed_mem_M1 m, fun g _ J _ _ hg ↦ ⟨star (g m), fun x y ↦ ?_⟩⟩
  rw [BForm_apply, iotaMap_apply, DualModule.embed_apply]
  have h1 : cstarInner A (liftElem g hg x.2) m = star x.1 * star (g m) := by
    calc cstarInner A (liftElem g hg x.2) m
        = star (cstarInner A m (liftElem g hg x.2)) := (star_cstarInner _ _).symm
      _ = star (DualModule.embed (liftElem g hg x.2) m) := by rw [DualModule.embed_apply]
      _ = star ((op x.1 • g) m) := by rw [embed_liftElem]
      _ = star (g m * x.1) := by rw [DualModule.op_smul_apply]
      _ = star x.1 * star (g m) := star_mul _ _
  rw [h1]

/-- **Lemma 7.3 (part 1, $A$-invariance)**: `M₀` is closed under the right $A$-action. -/
theorem op_smul_mem_M0 (a : A) {f : DualModule A M} (hf : f ∈ M0 A M) :
    op a • f ∈ M0 A M := by
  refine ⟨op_smul_mem_M1 a hf.1, fun g hg1 J hJcl hJ hg ↦ ?_⟩
  obtain ⟨b, hb⟩ := hf.2 g hg1 J hJcl hJ hg
  refine ⟨b * a, fun x y ↦ ?_⟩
  calc BForm (op a • f) g J hg x y
      = f (liftElem g hg x.2) * a * y := by rw [BForm_apply, DualModule.op_smul_apply]
    _ = BForm f g J hg x (a * y) := by rw [BForm_apply, mul_assoc]
    _ = star x.1 * b * (a * y) := hb x (a * y)
    _ = iotaMap J (b * a) x y := by simp [iotaMap_apply, mul_assoc]

lemma Mtilde_def : Mtilde A M = closure (M0 A M) := by rfl

lemma subset_Mtilde {f : DualModule A M} (hf : f ∈ M0 A M) : f ∈ Mtilde A M :=
  subset_closure hf

lemma embed_mem_Mtilde (m : M) : DualModule.embed (A := A) m ∈ Mtilde A M :=
  subset_Mtilde (embed_mem_M0 m)

lemma isClosed_Mtilde : IsClosed (Mtilde A M) := isClosed_closure

@[simp]
lemma mem_MtildeSubmodule {f : DualModule A M} : f ∈ MtildeSubmodule A M ↔ f ∈ Mtilde A M := by rfl

/-- **Lemma 7.3 (part 2, $A$-invariance)**: `M̃` is closed under the right $A$-action, hence is a
closed right $A$-submodule of `M'`. -/
theorem op_smul_mem_Mtilde (a : A) {f : DualModule A M} (hf : f ∈ Mtilde A M) :
    op a • f ∈ Mtilde A M := by
  have hmem : op a • f ∈ closure ((fun g : DualModule A M ↦ op a • g) '' (M0 A M)) :=
    image_closure_subset_closure_image (DualModule.continuous_op_smul a) ⟨f, hf, rfl⟩
  refine closure_mono ?_ hmem
  rintro _ ⟨g, hg, rfl⟩
  exact op_smul_mem_M0 a hg

end M0MtildeBasic

/-! ### Inner Product on `M₀` (Lemma 7.4) and Norm Equality (Theorem 7.7) -/

section M0Instances

variable {A M : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]

instance M0.instAddCommGroup : AddCommGroup (M0 A M) :=
  let _ : Zero (M0 A M) := ⟨⟨0, mem_M0Submodule.mp (M0Submodule A M).zero_mem⟩⟩
  let _ : Add (M0 A M) := ⟨fun f g ↦ ⟨f.1 + g.1, mem_M0Submodule.mp
    ((M0Submodule A M).add_mem (mem_M0Submodule.mpr f.2) (mem_M0Submodule.mpr g.2))⟩⟩
  let _ : Neg (M0 A M) := ⟨fun f ↦ ⟨-f.1, mem_M0Submodule.mp
    ((M0Submodule A M).neg_mem (mem_M0Submodule.mpr f.2))⟩⟩
  let _ : Sub (M0 A M) := ⟨fun f g ↦ ⟨f.1 - g.1, mem_M0Submodule.mp
    ((M0Submodule A M).sub_mem (mem_M0Submodule.mpr f.2) (mem_M0Submodule.mpr g.2))⟩⟩
  let _ : SMul ℕ (M0 A M) := ⟨fun n f ↦ ⟨n • f.1, mem_M0Submodule.mp
    ((M0Submodule A M).nsmul_mem (mem_M0Submodule.mpr f.2) n)⟩⟩
  let _ : SMul ℤ (M0 A M) := ⟨fun n f ↦ ⟨n • f.1, mem_M0Submodule.mp
    ((M0Submodule A M).toAddSubgroup.zsmul_mem (mem_M0Submodule.mpr f.2) n)⟩⟩
  Subtype.val_injective.addCommGroup Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] lemma M0.coe_zero : ((0 : M0 A M) : DualModule A M) = 0 := by rfl
@[simp] lemma M0.coe_add (f g : M0 A M) :
    ((f + g : M0 A M) : DualModule A M) = (f : DualModule A M) + (g : DualModule A M) := by rfl
@[simp] lemma M0.coe_neg (f : M0 A M) :
    ((-f : M0 A M) : DualModule A M) = -(f : DualModule A M) := by rfl
@[simp] lemma M0.coe_sub (f g : M0 A M) :
    ((f - g : M0 A M) : DualModule A M) = (f : DualModule A M) - (g : DualModule A M) := by rfl

instance M0.instModuleComplex : Module ℂ (M0 A M) :=
  let _ : SMul ℂ (M0 A M) := ⟨fun c f ↦ ⟨c • f.1, mem_M0Submodule.mp
    ((M0Submodule A M).smul_mem c (mem_M0Submodule.mpr f.2))⟩⟩
  let f : M0 A M →+ DualModule A M :=
    { toFun := Subtype.val, map_zero' := M0.coe_zero, map_add' := M0.coe_add }
  Subtype.val_injective.module ℂ f (fun _ _ ↦ rfl)

@[simp] lemma M0.coe_smul_complex (c : ℂ) (f : M0 A M) :
    ((c • f : M0 A M) : DualModule A M) = c • (f : DualModule A M) := by rfl

noncomputable instance M0.instNormedAddCommGroup : NormedAddCommGroup (M0 A M) where
  norm f := ‖(f : DualModule A M)‖
  dist_eq f g := by
    rw [Subtype.dist_eq, dist_comm, dist_eq_norm]
    simp [M0.coe_add, M0.coe_neg, sub_eq_neg_add]

@[simp] lemma M0.norm_coe (f : M0 A M) : ‖f‖ = ‖(f : DualModule A M)‖ := by rfl

noncomputable instance M0.instNormedSpaceComplex : NormedSpace ℂ (M0 A M) where
  norm_smul_le c f := by
    rw [M0.norm_coe, M0.coe_smul_complex, M0.norm_coe]
    exact norm_smul_le c (f : DualModule A M)

noncomputable instance M0.instSMulOp : SMul Aᵐᵒᵖ (M0 A M) where
  smul a f := ⟨a • (f : DualModule A M), op_smul_mem_M0 (unop a) f.2⟩

@[simp] lemma M0.coe_op_smul (a : A) (f : M0 A M) :
    ((op a • f : M0 A M) : DualModule A M) = op a • (f : DualModule A M) := by rfl

private lemma M0Inner_exists (g f : M0 A M) :
    ∃ a : A, ∀ (J : RightIdeal A), IsClosed (J : Set A) → IsEssentialRightIdeal J →
      (hg : ∀ x ∈ J, ∃ m : M, op x • g.1 = DualModule.embed m) →
      ∀ (x : J) (y : A), BForm f.1 g.1 J hg x y = iotaMap J a x y := by
  obtain ⟨J₀, hJ₀cl, hJ₀, hg₀⟩ := g.2.1
  obtain ⟨a, ha⟩ := f.2.2 g.1 g.2.1 J₀ hJ₀cl hJ₀ hg₀
  exact ⟨a, fun J _ _ hg x y ↦ BForm_eq_iotaMap_of_exists f.1 g.1 hJ₀ hg₀ hg ha x y⟩

/-- The $A$-valued inner product `⟨g, f⟩` on `M₀`, defined as the unique `a ∈ A` with
`B^{f,g} = ι(a)`. -/
noncomputable def M0Inner (g f : M0 A M) : A :=
  Classical.choose (M0Inner_exists g f)

theorem BForm_eq_iotaMap_M0Inner (g f : M0 A M)
    (J : RightIdeal A) (hJcl : IsClosed (J : Set A)) (hJ : IsEssentialRightIdeal J)
    (hg : ∀ x ∈ J, ∃ m : M, op x • g.1 = DualModule.embed m) (x : J) (y : A) :
    BForm f.1 g.1 J hg x y = iotaMap J (M0Inner g f) x y :=
  Classical.choose_spec (M0Inner_exists g f) J hJcl hJ hg x y

theorem M0Inner_eq_of_BForm_eq_iotaMap (g f : M0 A M)
    {J : RightIdeal A} (hJ : IsEssentialRightIdeal J)
    (hg : ∀ x ∈ J, ∃ m : M, op x • g.1 = DualModule.embed m) {a : A}
    (h : ∀ (x : J) (y : A), BForm f.1 g.1 J hg x y = iotaMap J a x y) :
    M0Inner g f = a := by
  obtain ⟨J₀, hJ₀cl, hJ₀, hg₀⟩ := g.2.1
  exact BForm_repr_unique f.1 g.1 hJ₀ hJ hg₀ hg
    (BForm_eq_iotaMap_M0Inner g f J₀ hJ₀cl hJ₀ hg₀) h

lemma M0Inner_embed_left (m : M) (f : M0 A M) :
    M0Inner ⟨DualModule.embed m, embed_mem_M0 m⟩ f = f.1 m := by
  have hg : ∀ x ∈ RightIdeal.top A, ∃ m' : M, op x • DualModule.embed m = DualModule.embed m' :=
    fun x _ ↦ ⟨op x • m, (DualModule.embed_op_smul x m).symm⟩
  refine M0Inner_eq_of_BForm_eq_iotaMap ⟨DualModule.embed m, embed_mem_M0 m⟩ f
    isEssential_top hg fun x y ↦ ?_
  have hlift : liftElem (DualModule.embed m) hg x.2 = op x.1 • m :=
    liftElem_eq_of_embed_eq _ hg x.2 (DualModule.embed_op_smul x.1 m).symm
  rw [BForm_apply, hlift, f.1.map_op_smul, iotaMap_apply]

lemma M0Inner_embed_embed (m₁ m₂ : M) :
    M0Inner ⟨DualModule.embed m₁, embed_mem_M0 m₁⟩ ⟨DualModule.embed m₂, embed_mem_M0 m₂⟩ =
      cstarInner A m₁ m₂ := by
  rw [M0Inner_embed_left, DualModule.embed_apply]

/-- **Lemma 7.4 (additivity in the second argument)**. -/
theorem M0Inner_add_right (g f₁ f₂ : M0 A M) :
    M0Inner g (f₁ + f₂) = M0Inner g f₁ + M0Inner g f₂ := by
  obtain ⟨J, hJcl, hJ, hg⟩ := g.2.1
  refine M0Inner_eq_of_BForm_eq_iotaMap g (f₁ + f₂) hJ hg fun x y ↦ ?_
  rw [BForm_apply, M0.coe_add, DualModule.add_apply, add_mul, ← BForm_apply, ← BForm_apply,
    BForm_eq_iotaMap_M0Inner g f₁ J hJcl hJ hg x y,
    BForm_eq_iotaMap_M0Inner g f₂ J hJcl hJ hg x y]
  simp [iotaMap_apply, mul_add, add_mul]

/-- **Lemma 7.4 (`ℂ`-linearity in the second argument)**. -/
theorem M0Inner_smul_right_complex (c : ℂ) (g f : M0 A M) :
    M0Inner g (c • f) = c • M0Inner g f := by
  obtain ⟨J, hJcl, hJ, hg⟩ := g.2.1
  refine M0Inner_eq_of_BForm_eq_iotaMap g (c • f) hJ hg fun x y ↦ ?_
  rw [BForm_apply, M0.coe_smul_complex, DualModule.smul_complex_apply, smul_mul_assoc,
    ← BForm_apply, BForm_eq_iotaMap_M0Inner g f J hJcl hJ hg x y]
  simp [iotaMap_apply, mul_smul_comm, smul_mul_assoc]

/-- **Lemma 7.4 (right $A$-linearity in the second argument)**. -/
theorem M0Inner_op_smul_right (a : A) (g f : M0 A M) :
    M0Inner g (op a • f) = M0Inner g f * a := by
  obtain ⟨J, hJcl, hJ, hg⟩ := g.2.1
  refine M0Inner_eq_of_BForm_eq_iotaMap g (op a • f) hJ hg fun x y ↦ ?_
  calc BForm (op a • f).1 g.1 J hg x y
      = f.1 (liftElem g.1 hg x.2) * a * y := by
        rw [BForm_apply, M0.coe_op_smul, DualModule.op_smul_apply]
    _ = BForm f.1 g.1 J hg x (a * y) := by rw [BForm_apply, mul_assoc]
    _ = star x.1 * M0Inner g f * (a * y) := BForm_eq_iotaMap_M0Inner g f J hJcl hJ hg x (a * y)
    _ = iotaMap J (M0Inner g f * a) x y := by simp [iotaMap_apply, mul_assoc]

/-- **Lemma 7.4 (conjugate symmetry)**. -/
theorem star_M0Inner (f g : M0 A M) : star (M0Inner f g) = M0Inner g f := by
  obtain ⟨J₁, hJ₁cl, hJ₁, hf⟩ := f.2.1
  obtain ⟨J₂, hJ₂cl, hJ₂, hg⟩ := g.2.1
  set J : RightIdeal A := J₁.inf J₂
  have hJcl : IsClosed (J : Set A) := RightIdeal.isClosed_inf hJ₁cl hJ₂cl
  have hJ : IsEssentialRightIdeal J := isEssential_inf hJ₁ hJ₂
  have hf' : ∀ x ∈ J, ∃ m : M, op x • f.1 = DualModule.embed m :=
    fun x hx ↦ hf x ((RightIdeal.mem_inf.mp hx).1)
  have hg' : ∀ x ∈ J, ∃ m : M, op x • g.1 = DualModule.embed m :=
    fun x hx ↦ hg x ((RightIdeal.mem_inf.mp hx).2)
  refine eq_of_forall_star_mul_mul_eq hJ fun x hx y hy ↦ ?_
  have hfg : star x * M0Inner g f * y =
      cstarInner A (liftElem g.1 hg' hx) (liftElem f.1 hf' hy) := by
    calc star x * M0Inner g f * y
        = BForm f.1 g.1 J hg' ⟨x, hx⟩ y :=
          (BForm_eq_iotaMap_M0Inner g f J hJcl hJ hg' ⟨x, hx⟩ y).symm
      _ = (op y • f.1) (liftElem g.1 hg' hx) := by rw [BForm_apply, DualModule.op_smul_apply]
      _ = DualModule.embed (liftElem f.1 hf' hy) (liftElem g.1 hg' hx) := by rw [embed_liftElem]
      _ = cstarInner A (liftElem g.1 hg' hx) (liftElem f.1 hf' hy) := DualModule.embed_apply _ _
  have hgf : star y * M0Inner f g * x =
      cstarInner A (liftElem f.1 hf' hy) (liftElem g.1 hg' hx) := by
    calc star y * M0Inner f g * x
        = BForm g.1 f.1 J hf' ⟨y, hy⟩ x :=
          (BForm_eq_iotaMap_M0Inner f g J hJcl hJ hf' ⟨y, hy⟩ x).symm
      _ = (op x • g.1) (liftElem f.1 hf' hy) := by rw [BForm_apply, DualModule.op_smul_apply]
      _ = DualModule.embed (liftElem g.1 hg' hx) (liftElem f.1 hf' hy) := by rw [embed_liftElem]
      _ = cstarInner A (liftElem f.1 hf' hy) (liftElem g.1 hg' hx) := DualModule.embed_apply _ _
  have hstar_gf := congrArg star hgf
  rw [star_cstarInner, ← hfg] at hstar_gf
  simpa [star_mul, mul_assoc] using hstar_gf

/-- **Lemma 7.4 (positivity)**, proved via Lemma 7.5. -/
theorem M0Inner_self_nonneg (f : M0 A M) : 0 ≤ M0Inner f f := by
  obtain ⟨J, hJcl, hJ, hf⟩ := f.2.1
  refine nonneg_of_forall_conj_nonneg (star_M0Inner f f) hJ fun x hx ↦ ?_
  have hxx : star x * M0Inner f f * x =
      cstarInner A (liftElem f.1 hf hx) (liftElem f.1 hf hx) := by
    calc star x * M0Inner f f * x
        = BForm f.1 f.1 J hf ⟨x, hx⟩ x :=
          (BForm_eq_iotaMap_M0Inner f f J hJcl hJ hf ⟨x, hx⟩ x).symm
      _ = (op x • f.1) (liftElem f.1 hf hx) := by rw [BForm_apply, DualModule.op_smul_apply]
      _ = DualModule.embed (liftElem f.1 hf hx) (liftElem f.1 hf hx) := by rw [embed_liftElem]
      _ = cstarInner A (liftElem f.1 hf hx) (liftElem f.1 hf hx) := DualModule.embed_apply _ _
  rw [hxx]
  exact cstarInner_self_nonneg _

/-- **Lemma 7.4 (definiteness)**. -/
theorem M0Inner_self_eq_zero (f : M0 A M) : M0Inner f f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    obtain ⟨J, hJcl, hJ, hf⟩ := f.2.1
    have hzero_x : ∀ x ∈ J, op x • f.1 = 0 := fun x hx ↦ by
      have hxx : cstarInner A (liftElem f.1 hf hx) (liftElem f.1 hf hx) = 0 := by
        calc cstarInner A (liftElem f.1 hf hx) (liftElem f.1 hf hx)
            = DualModule.embed (liftElem f.1 hf hx) (liftElem f.1 hf hx) :=
              (DualModule.embed_apply _ _).symm
          _ = (op x • f.1) (liftElem f.1 hf hx) := by rw [embed_liftElem]
          _ = BForm f.1 f.1 J hf ⟨x, hx⟩ x := by rw [BForm_apply, DualModule.op_smul_apply]
          _ = star x * M0Inner f f * x := BForm_eq_iotaMap_M0Inner f f J hJcl hJ hf ⟨x, hx⟩ x
          _ = 0 := by rw [h0, mul_zero, zero_mul]
      rw [← embed_liftElem f.1 hf hx, (cstarInner_self_eq_zero _).mp hxx, DualModule.embed_zero]
    have hthick := isThick_of_isEssential hJ
    rw [isThickRightIdeal_def] at hthick
    have hf0 : f.1 = 0 := by
      ext m
      exact hthick (f.1 m) fun x hx ↦ by
        simpa using congrArg (fun g : DualModule A M ↦ g m) (hzero_x x hx)
    exact Subtype.ext (by simpa [M0.coe_zero] using hf0)
  · rintro rfl
    obtain ⟨J, _, hJ, hg⟩ := (0 : M0 A M).2.1
    exact M0Inner_eq_of_BForm_eq_iotaMap 0 0 hJ hg fun x y ↦ by
      simp [BForm_apply, iotaMap_apply]

lemma M0Inner_add_left (g₁ g₂ f : M0 A M) :
    M0Inner (g₁ + g₂) f = M0Inner g₁ f + M0Inner g₂ f := by
  rw [← star_M0Inner f (g₁ + g₂), M0Inner_add_right, star_add, star_M0Inner, star_M0Inner]

lemma M0Inner_smul_left_complex (c : ℂ) (g f : M0 A M) :
    M0Inner (c • g) f = star c • M0Inner g f := by
  rw [← star_M0Inner f (c • g), M0Inner_smul_right_complex, star_smul, star_M0Inner]

end M0Instances

/-- Private pre-Hilbert norm wrapper on `M₀` used to invoke Mathlib's $C^*$-module Cauchy–Schwarz
inequality before establishing `norm_M0_eq_dualNorm`. -/
private structure M0Pre (A M : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M]
    [CStarModule Aᵐᵒᵖ M] where
  val : M0 A M

section M0Theorem77

variable {A M : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]

private lemma M0Pre.val_injective : Function.Injective (M0Pre.val (A := A) (M := M)) := by
  rintro ⟨x⟩ ⟨y⟩ h; congr

private instance M0Pre.instZero : Zero (M0Pre A M) := ⟨⟨0⟩⟩
private instance M0Pre.instAdd : Add (M0Pre A M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
private instance M0Pre.instNeg : Neg (M0Pre A M) := ⟨fun x ↦ ⟨-x.val⟩⟩
private instance M0Pre.instSub : Sub (M0Pre A M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
private instance M0Pre.instSMulNat : SMul ℕ (M0Pre A M) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
private instance M0Pre.instSMulInt : SMul ℤ (M0Pre A M) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
private instance M0Pre.instSMulComplex : SMul ℂ (M0Pre A M) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

private instance M0Pre.instAddCommGroup : AddCommGroup (M0Pre A M) :=
  M0Pre.val_injective.addCommGroup M0Pre.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def M0Pre.valAddHom : M0Pre A M →+ M0 A M where
  toFun := M0Pre.val
  map_zero' := rfl
  map_add' _ _ := rfl

private instance M0Pre.instModuleComplex : Module ℂ (M0Pre A M) :=
  M0Pre.val_injective.module ℂ M0Pre.valAddHom (fun _ _ ↦ rfl)

private noncomputable instance M0Pre.instSMulOp : SMul Aᵐᵒᵖ (M0Pre A M) :=
  ⟨fun a x ↦ ⟨a • x.val⟩⟩

private noncomputable instance M0Pre.instInner : Inner Aᵐᵒᵖ (M0Pre A M) :=
  ⟨fun g f ↦ op (M0Inner g.val f.val)⟩

private noncomputable instance M0Pre.instNorm : Norm (M0Pre A M) :=
  CStarModule.norm Aᵐᵒᵖ

private noncomputable instance M0Pre.instCStarModule : CStarModule Aᵐᵒᵖ (M0Pre A M) where
  inner_add_right := fun {x y z} ↦ by
    change op (M0Inner x.val (y.val + z.val)) = op (M0Inner x.val y.val) + op (M0Inner x.val z.val)
    rw [M0Inner_add_right, op_add]
  inner_self_nonneg := fun {x} ↦ MulOpposite.op_nonneg.mpr (M0Inner_self_nonneg x.val)
  inner_self := fun {x} ↦ by
    change op (M0Inner x.val x.val) = 0 ↔ x = ⟨0⟩
    rw [MulOpposite.op_eq_zero_iff, M0Inner_self_eq_zero]
    exact ⟨fun h ↦ M0Pre.val_injective h, fun h ↦ congrArg M0Pre.val h⟩
  inner_op_smul_right := fun {a x y} ↦ by
    change op (M0Inner x.val (op (unop a) • y.val)) = a * op (M0Inner x.val y.val)
    rw [M0Inner_op_smul_right, op_mul, op_unop]
  inner_smul_right_complex := fun {z x y} ↦ by
    change op (M0Inner x.val (z • y.val)) = z • op (M0Inner x.val y.val)
    rw [M0Inner_smul_right_complex, op_smul]
  star_inner x y := by
    change star (op (M0Inner x.val y.val)) = op (M0Inner y.val x.val)
    rw [← op_star, star_M0Inner]
  norm_eq_sqrt_norm_inner_self _ := rfl

private lemma norm_M0Inner_le_sqrt_mul_sqrt (g f : M0 A M) :
    ‖M0Inner g f‖ ≤ Real.sqrt ‖M0Inner g g‖ * Real.sqrt ‖M0Inner f f‖ := by
  have h := CStarModule.norm_inner_le (A := Aᵐᵒᵖ) (x := (⟨g⟩ : M0Pre A M)) (y := ⟨f⟩)
  rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := Aᵐᵒᵖ) (⟨g⟩ : M0Pre A M),
    CStarModule.norm_eq_sqrt_norm_inner_self (A := Aᵐᵒᵖ) (⟨f⟩ : M0Pre A M)] at h
  change ‖op (M0Inner g f)‖ ≤ Real.sqrt ‖op (M0Inner g g)‖ * Real.sqrt ‖op (M0Inner f f)‖ at h
  simpa [MulOpposite.norm_op] using h

/-- **Theorem 7.7**: On `M₀`, the inner-product norm `√‖⟨f, f⟩‖` agrees
with the dual-module operator norm `‖f‖_{M'}`. -/
theorem norm_M0_eq_dualNorm (f : M0 A M) :
    Real.sqrt ‖M0Inner f f‖ = ‖(f : DualModule A M)‖ := by
  set c : A := M0Inner f f
  have hc_sa : IsSelfAdjoint c := star_M0Inner f f
  apply le_antisymm
  · rw [Real.sqrt_le_left (norm_nonneg _)]
    obtain ⟨J, hJcl, hJ, hf⟩ := f.2.1
    have hcc_nonneg : 0 ≤ c * c := by
      have h1 : c * c = star c * c := by rw [hc_sa.star_eq]
      rw [h1]; exact star_mul_self_nonneg c
    have hnorm_cc : ‖c * c‖ = ‖c‖ ^ 2 := by
      have h1 := CStarRing.norm_star_mul_self (x := c)
      rw [hc_sa.star_eq, ← sq] at h1; exact h1
    have hsq_le : ‖c‖ ^ 2 ≤ ‖(f : DualModule A M)‖ ^ 2 * ‖c‖ := by
      rw [← hnorm_cc, norm_eq_sSup_conj_rightIdeal hcc_nonneg hJcl hJ]
      refine csSup_le ⟨0, 0, J.zero_mem, by simp, by simp⟩ ?_
      rintro _ ⟨x, hxJ, hx1, rfl⟩
      set m : M := liftElem f.1 hf hxJ
      have hm_norm_sq : ‖m‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖c‖ := by
        have h1 : cstarInner A m m = star x * c * x := by
          calc cstarInner A m m = DualModule.embed m m := (DualModule.embed_apply m m).symm
            _ = (op x • f.1) m := by rw [embed_liftElem]
            _ = BForm f.1 f.1 J hf ⟨x, hxJ⟩ x := by rw [BForm_apply, DualModule.op_smul_apply]
            _ = star x * c * x := BForm_eq_iotaMap_M0Inner f f J hJcl hJ hf ⟨x, hxJ⟩ x
        rw [norm_sq_eq_norm_cstarInner (A := A), h1]
        exact norm_star_mul_mul_le c x
      have hfm : f.1 m = star x * c := by
        have hdiff : ∀ y : A, (f.1 m - star x * c) * y = 0 := fun y ↦ by
          have h1 := BForm_eq_iotaMap_M0Inner f f J hJcl hJ hf ⟨x, hxJ⟩ y
          rw [BForm_apply, iotaMap_apply] at h1
          rw [sub_mul, sub_eq_zero]; exact h1
        exact sub_eq_zero.mp (eq_zero_of_mul_star_self_eq_zero (hdiff (star (f.1 m - star x * c))))
      have hconj_eq : ‖star x * (c * c) * x‖ = ‖f.1 m‖ ^ 2 := by
        have h1 : star x * (c * c) * x = star (c * x) * (c * x) := by
          simp [star_mul, hc_sa.star_eq, mul_assoc]
        rw [h1, CStarRing.norm_star_mul_self, ← sq, ← norm_star (c * x), star_mul, hc_sa.star_eq,
          ← hfm]
      rw [hconj_eq]
      have hfm_le : ‖f.1 m‖ ≤ ‖(f : DualModule A M)‖ * ‖m‖ := f.1.norm_apply_le m
      have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      calc ‖f.1 m‖ ^ 2 ≤ (‖(f : DualModule A M)‖ * ‖m‖) ^ 2 := by gcongr
        _ = ‖(f : DualModule A M)‖ ^ 2 * ‖m‖ ^ 2 := by ring
        _ ≤ ‖(f : DualModule A M)‖ ^ 2 * (‖x‖ ^ 2 * ‖c‖) := by gcongr
        _ ≤ ‖(f : DualModule A M)‖ ^ 2 * (1 * ‖c‖) := by gcongr
        _ = ‖(f : DualModule A M)‖ ^ 2 * ‖c‖ := by rw [one_mul]
    rcases eq_or_lt_of_le (norm_nonneg c) with hc0 | hcpos
    · rw [← hc0]; exact sq_nonneg _
    · nlinarith
  · rw [DualModule.norm_le_iff (Real.sqrt_nonneg _)]
    intro m
    have hcs := norm_M0Inner_le_sqrt_mul_sqrt ⟨DualModule.embed m, embed_mem_M0 m⟩ f
    rw [M0Inner_embed_left, M0Inner_embed_embed, ← norm_sq_eq_norm_cstarInner,
      Real.sqrt_sq (norm_nonneg m), mul_comm] at hcs
    exact hcs

noncomputable instance M0.instInner : Inner Aᵐᵒᵖ (M0 A M) where
  inner g f := op (M0Inner g f)

@[simp]
lemma M0.inner_eq (g f : M0 A M) : inner Aᵐᵒᵖ g f = op (M0Inner g f) := by rfl

noncomputable instance M0.instCStarModule : CStarModule Aᵐᵒᵖ (M0 A M) where
  inner_add_right := fun {x y z} ↦ by simp [M0Inner_add_right]
  inner_self_nonneg := fun {x} ↦ MulOpposite.op_nonneg.mpr (M0Inner_self_nonneg x)
  inner_self := fun {x} ↦ by simp [M0Inner_self_eq_zero]
  inner_op_smul_right := fun {a x y} ↦ by
    change op (M0Inner x (op (unop a) • y)) = a * op (M0Inner x y)
    rw [M0Inner_op_smul_right, op_mul, op_unop]
  inner_smul_right_complex := fun {z x y} ↦ by simp [M0Inner_smul_right_complex]
  star_inner x y := by
    change star (op (M0Inner x y)) = op (M0Inner y x)
    rw [← op_star, star_M0Inner]
  norm_eq_sqrt_norm_inner_self x := by
    rw [M0.norm_coe, M0.inner_eq, MulOpposite.norm_op, norm_M0_eq_dualNorm]

lemma norm_M0Inner_le (g f : M0 A M) : ‖M0Inner g f‖ ≤ ‖g‖ * ‖f‖ := by
  have h := CStarModule.norm_inner_le (A := Aᵐᵒᵖ) (x := g) (y := f)
  rwa [M0.inner_eq, MulOpposite.norm_op] at h

end M0Theorem77

/-! ### Theorem 7.8: Hilbert $C^*$-Module Structure on `M̃` and Uniqueness -/

section MtildeExtension

variable {A M : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]

noncomputable instance Mtilde.instAddCommGroup : AddCommGroup (Mtilde A M) :=
  let _ : Zero (Mtilde A M) := ⟨⟨0, mem_MtildeSubmodule.mp (MtildeSubmodule A M).zero_mem⟩⟩
  let _ : Add (Mtilde A M) := ⟨fun f g ↦ ⟨f.1 + g.1, mem_MtildeSubmodule.mp
    ((MtildeSubmodule A M).add_mem (mem_MtildeSubmodule.mpr f.2) (mem_MtildeSubmodule.mpr g.2))⟩⟩
  let _ : Neg (Mtilde A M) := ⟨fun f ↦ ⟨-f.1, mem_MtildeSubmodule.mp
    ((MtildeSubmodule A M).neg_mem (mem_MtildeSubmodule.mpr f.2))⟩⟩
  let _ : Sub (Mtilde A M) := ⟨fun f g ↦ ⟨f.1 - g.1, mem_MtildeSubmodule.mp
    ((MtildeSubmodule A M).sub_mem (mem_MtildeSubmodule.mpr f.2) (mem_MtildeSubmodule.mpr g.2))⟩⟩
  let _ : SMul ℕ (Mtilde A M) := ⟨fun n f ↦ ⟨n • f.1, mem_MtildeSubmodule.mp
    ((MtildeSubmodule A M).nsmul_mem (mem_MtildeSubmodule.mpr f.2) n)⟩⟩
  let _ : SMul ℤ (Mtilde A M) := ⟨fun n f ↦ ⟨n • f.1, mem_MtildeSubmodule.mp
    ((MtildeSubmodule A M).toAddSubgroup.zsmul_mem (mem_MtildeSubmodule.mpr f.2) n)⟩⟩
  Subtype.val_injective.addCommGroup Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] lemma Mtilde.coe_zero : ((0 : Mtilde A M) : DualModule A M) = 0 := by rfl
@[simp] lemma Mtilde.coe_add (f g : Mtilde A M) :
    ((f + g : Mtilde A M) : DualModule A M) = (f : DualModule A M) + (g : DualModule A M) := by
  rfl
@[simp] lemma Mtilde.coe_neg (f : Mtilde A M) :
    ((-f : Mtilde A M) : DualModule A M) = -(f : DualModule A M) := by rfl
@[simp] lemma Mtilde.coe_sub (f g : Mtilde A M) :
    ((f - g : Mtilde A M) : DualModule A M) = (f : DualModule A M) - (g : DualModule A M) := by
  rfl

noncomputable instance Mtilde.instModuleComplex : Module ℂ (Mtilde A M) :=
  let _ : SMul ℂ (Mtilde A M) := ⟨fun c f ↦ ⟨c • f.1, mem_MtildeSubmodule.mp
    ((MtildeSubmodule A M).smul_mem c (mem_MtildeSubmodule.mpr f.2))⟩⟩
  let f : Mtilde A M →+ DualModule A M :=
    { toFun := Subtype.val, map_zero' := Mtilde.coe_zero, map_add' := Mtilde.coe_add }
  Subtype.val_injective.module ℂ f (fun _ _ ↦ rfl)

@[simp] lemma Mtilde.coe_smul_complex (c : ℂ) (f : Mtilde A M) :
    ((c • f : Mtilde A M) : DualModule A M) = c • (f : DualModule A M) := by rfl

noncomputable instance Mtilde.instNormedAddCommGroup : NormedAddCommGroup (Mtilde A M) where
  norm f := ‖(f : DualModule A M)‖
  dist_eq f g := by
    rw [Subtype.dist_eq, dist_comm, dist_eq_norm]
    simp [Mtilde.coe_add, Mtilde.coe_neg, sub_eq_neg_add]

@[simp] lemma Mtilde.norm_coe (f : Mtilde A M) : ‖f‖ = ‖(f : DualModule A M)‖ := by rfl

noncomputable instance Mtilde.instNormedSpaceComplex : NormedSpace ℂ (Mtilde A M) where
  norm_smul_le c f := by
    rw [Mtilde.norm_coe, Mtilde.coe_smul_complex, Mtilde.norm_coe]
    exact norm_smul_le c (f : DualModule A M)

instance Mtilde.instCompleteSpace : CompleteSpace (Mtilde A M) :=
  isClosed_Mtilde.completeSpace_coe

noncomputable instance Mtilde.instSMulOp : SMul Aᵐᵒᵖ (Mtilde A M) where
  smul a f := ⟨a • (f : DualModule A M), op_smul_mem_Mtilde (unop a) f.2⟩

@[simp] lemma Mtilde.coe_op_smul (a : A) (f : Mtilde A M) :
    ((op a • f : Mtilde A M) : DualModule A M) = op a • (f : DualModule A M) := by rfl

/-- The canonical isometric embedding of `M` into `M̃`. -/
noncomputable def embedMtilde (m : M) : Mtilde A M :=
  ⟨DualModule.embed m, embed_mem_Mtilde m⟩

@[simp]
lemma coe_embedMtilde (m : M) :
    ((embedMtilde (A := A) m : Mtilde A M) : DualModule A M) = DualModule.embed m := by rfl

/-- The dense isometric linear inclusion `M₀ →ₗ[ℂ] M̃`. -/
noncomputable def M0ToMtilde : M0 A M →ₗ[ℂ] Mtilde A M where
  toFun f := ⟨f.1, subset_Mtilde f.2⟩
  map_add' f g := Subtype.ext (by rw [Mtilde.coe_add, M0.coe_add])
  map_smul' c f := Subtype.ext (by
    change ((c • f : M0 A M) : DualModule A M) = ((c • ⟨f.1, subset_Mtilde f.2⟩ : Mtilde A M) :
      DualModule A M)
    rw [M0.coe_smul_complex, Mtilde.coe_smul_complex])

@[simp]
lemma coe_M0ToMtilde (f : M0 A M) :
    ((M0ToMtilde f : Mtilde A M) : DualModule A M) = (f : DualModule A M) := by rfl

lemma norm_M0ToMtilde (f : M0 A M) : ‖M0ToMtilde f‖ = ‖f‖ := by
  rw [Mtilde.norm_coe, coe_M0ToMtilde, M0.norm_coe]

lemma denseRange_M0ToMtilde : DenseRange (M0ToMtilde (A := A) (M := M)) := by
  intro f
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨y, hy0, hydist⟩ := Metric.mem_closure_iff.mp f.2 ε hε
  exact ⟨⟨y, hy0⟩, by simpa [Subtype.dist_eq, coe_M0ToMtilde] using hydist⟩

private lemma continuous_Mtilde_op_smul (a : A) :
    Continuous (fun f : Mtilde A M ↦ op a • f) :=
  continuous_induced_rng.mpr ((DualModule.continuous_op_smul a).comp continuous_subtype_val)

private noncomputable def M0InnerRightLM (g : M0 A M) : M0 A M →ₗ[ℂ] A where
  toFun f := M0Inner g f
  map_add' := M0Inner_add_right g
  map_smul' c f := M0Inner_smul_right_complex c g f

private lemma M0InnerRightLM_apply (g f : M0 A M) : M0InnerRightLM g f = M0Inner g f := rfl

private noncomputable def MtildeInnerRightCLM (g : M0 A M) : Mtilde A M →L[ℂ] A :=
  (M0InnerRightLM g).extendOfNorm (M0ToMtilde (A := A) (M := M))

private lemma MtildeInnerRightCLM_apply_M0 (g f : M0 A M) :
    MtildeInnerRightCLM g (M0ToMtilde f) = M0Inner g f :=
  LinearMap.extendOfNorm_eq denseRange_M0ToMtilde
    ⟨‖g‖, fun x ↦ by
      rw [M0InnerRightLM_apply, norm_M0ToMtilde]; exact norm_M0Inner_le g x⟩ f

private lemma opNorm_MtildeInnerRightCLM_le (g : M0 A M) :
    ‖MtildeInnerRightCLM g‖ ≤ ‖g‖ :=
  LinearMap.opNorm_extendOfNorm_le denseRange_M0ToMtilde (norm_nonneg g) fun x ↦ by
    rw [M0InnerRightLM_apply, norm_M0ToMtilde]; exact norm_M0Inner_le g x

private lemma MtildeInnerRightCLM_add (g₁ g₂ : M0 A M) :
    MtildeInnerRightCLM (g₁ + g₂) = MtildeInnerRightCLM g₁ + MtildeInnerRightCLM g₂ := by
  refine LinearMap.extendOfNorm_unique denseRange_M0ToMtilde ‖g₁ + g₂‖
    (fun x ↦ by rw [M0InnerRightLM_apply, norm_M0ToMtilde]; exact norm_M0Inner_le (g₁ + g₂) x) _ ?_
  ext f
  change MtildeInnerRightCLM g₁ (M0ToMtilde f) + MtildeInnerRightCLM g₂ (M0ToMtilde f) =
    M0Inner (g₁ + g₂) f
  rw [MtildeInnerRightCLM_apply_M0, MtildeInnerRightCLM_apply_M0, M0Inner_add_left]

private lemma MtildeInnerRightCLM_smul (c : ℂ) (g : M0 A M) :
    MtildeInnerRightCLM (c • g) = star c • MtildeInnerRightCLM g := by
  refine LinearMap.extendOfNorm_unique denseRange_M0ToMtilde ‖c • g‖
    (fun x ↦ by rw [M0InnerRightLM_apply, norm_M0ToMtilde]; exact norm_M0Inner_le (c • g) x) _ ?_
  ext f
  change star c • MtildeInnerRightCLM g (M0ToMtilde f) = M0Inner (c • g) f
  rw [MtildeInnerRightCLM_apply_M0, M0Inner_smul_left_complex]

private noncomputable def MtildeInnerPreLM : M0 A M →ₗ⋆[ℂ] (Mtilde A M →L[ℂ] A) where
  toFun := MtildeInnerRightCLM
  map_add' := MtildeInnerRightCLM_add
  map_smul' := MtildeInnerRightCLM_smul

private lemma MtildeInnerPreLM_apply (g : M0 A M) :
    MtildeInnerPreLM g = MtildeInnerRightCLM g := rfl

private noncomputable def MtildeInnerCLM : Mtilde A M →L⋆[ℂ] (Mtilde A M →L[ℂ] A) :=
  MtildeInnerPreLM.extendOfNorm (M0ToMtilde (A := A) (M := M))

/-- The extended $A$-valued inner product on `M̃ = closure M₀`. -/
noncomputable def MtildeInner (g f : Mtilde A M) : A :=
  MtildeInnerCLM g f

lemma MtildeInner_add_right (g f₁ f₂ : Mtilde A M) :
    MtildeInner g (f₁ + f₂) = MtildeInner g f₁ + MtildeInner g f₂ :=
  map_add (MtildeInnerCLM g) f₁ f₂

lemma MtildeInner_smul_right_complex (c : ℂ) (g f : Mtilde A M) :
    MtildeInner g (c • f) = c • MtildeInner g f :=
  map_smul (MtildeInnerCLM g) c f

lemma MtildeInner_M0 (g f : M0 A M) :
    MtildeInner (M0ToMtilde g) (M0ToMtilde f) = M0Inner g f := by
  have h1 : MtildeInnerCLM (M0ToMtilde g) = MtildeInnerRightCLM g :=
    LinearMap.extendOfNorm_eq denseRange_M0ToMtilde
      ⟨1, fun x ↦ by
        rw [MtildeInnerPreLM_apply, norm_M0ToMtilde, one_mul]
        exact opNorm_MtildeInnerRightCLM_le x⟩ g
  rw [MtildeInner, h1, MtildeInnerRightCLM_apply_M0]

lemma continuous_MtildeInner :
    Continuous (fun p : Mtilde A M × Mtilde A M ↦ MtildeInner p.1 p.2) := by
  change Continuous (fun p : Mtilde A M × Mtilde A M ↦ MtildeInnerCLM p.1 p.2)
  fun_prop

lemma MtildeInner_op_smul_right (a : A) (g f : Mtilde A M) :
    MtildeInner g (op a • f) = MtildeInner g f * a := by
  have hdense :=
    (denseRange_M0ToMtilde (A := A) (M := M)).prodMap (denseRange_M0ToMtilde (A := A) (M := M))
  have heq : (fun p : Mtilde A M × Mtilde A M ↦ MtildeInner p.1 (op a • p.2)) =
      (fun p : Mtilde A M × Mtilde A M ↦ MtildeInner p.1 p.2 * a) := by
    refine hdense.equalizer
      (continuous_MtildeInner.comp (continuous_fst.prodMk
        ((continuous_Mtilde_op_smul a).comp continuous_snd)))
      (continuous_MtildeInner.mul continuous_const) ?_
    funext ⟨g₀, f₀⟩
    have hcomm : op a • M0ToMtilde f₀ = M0ToMtilde (op a • f₀) := Subtype.ext (by simp)
    change MtildeInner (M0ToMtilde g₀) (op a • M0ToMtilde f₀) =
      MtildeInner (M0ToMtilde g₀) (M0ToMtilde f₀) * a
    rw [hcomm, MtildeInner_M0, MtildeInner_M0, M0Inner_op_smul_right]
  exact congrFun heq (g, f)

lemma star_MtildeInner (g f : Mtilde A M) :
    star (MtildeInner g f) = MtildeInner f g := by
  have hdense :=
    (denseRange_M0ToMtilde (A := A) (M := M)).prodMap (denseRange_M0ToMtilde (A := A) (M := M))
  have heq : (fun p : Mtilde A M × Mtilde A M ↦ star (MtildeInner p.1 p.2)) =
      (fun p : Mtilde A M × Mtilde A M ↦ MtildeInner p.2 p.1) := by
    refine hdense.equalizer
      (continuous_star.comp continuous_MtildeInner)
      (continuous_MtildeInner.comp continuous_swap) ?_
    funext ⟨g₀, f₀⟩
    change star (MtildeInner (M0ToMtilde g₀) (M0ToMtilde f₀)) =
      MtildeInner (M0ToMtilde f₀) (M0ToMtilde g₀)
    rw [MtildeInner_M0, MtildeInner_M0, star_M0Inner]
  exact congrFun heq (g, f)

lemma MtildeInner_self_nonneg (f : Mtilde A M) : 0 ≤ MtildeInner f f := by
  have hclosed : IsClosed {g : Mtilde A M | 0 ≤ MtildeInner g g} :=
    CStarAlgebra.isClosed_nonneg.preimage
      (continuous_MtildeInner.comp (continuous_id.prodMk continuous_id))
  refine (hclosed.closure_subset_iff.mpr ?_) (denseRange_M0ToMtilde f)
  rintro _ ⟨f₀, rfl⟩
  change 0 ≤ MtildeInner (M0ToMtilde f₀) (M0ToMtilde f₀)
  rw [MtildeInner_M0]
  exact M0Inner_self_nonneg f₀

lemma norm_Mtilde_eq_sqrt (f : Mtilde A M) :
    ‖f‖ = Real.sqrt ‖MtildeInner f f‖ := by
  have hcont : Continuous (fun g : Mtilde A M ↦ Real.sqrt ‖MtildeInner g g‖) :=
    Real.continuous_sqrt.comp (continuous_norm.comp
      (continuous_MtildeInner.comp (continuous_id.prodMk continuous_id)))
  have heq : (fun g : Mtilde A M ↦ ‖g‖) = (fun g : Mtilde A M ↦ Real.sqrt ‖MtildeInner g g‖) := by
    refine denseRange_M0ToMtilde.equalizer continuous_norm hcont ?_
    funext f₀
    change ‖M0ToMtilde f₀‖ = Real.sqrt ‖MtildeInner (M0ToMtilde f₀) (M0ToMtilde f₀)‖
    rw [norm_M0ToMtilde, M0.norm_coe, MtildeInner_M0, norm_M0_eq_dualNorm]
  exact congrFun heq f

/-- **Theorem 7.8 (existence)**: `M̃` carries the $A$-valued inner product extending `M₀`
and `M`. -/
noncomputable instance Mtilde.instInner : Inner Aᵐᵒᵖ (Mtilde A M) where
  inner g f := op (MtildeInner g f)

@[simp]
lemma Mtilde.inner_eq (g f : Mtilde A M) : inner Aᵐᵒᵖ g f = op (MtildeInner g f) := by rfl

/-- **Theorem 7.8 (Hilbert $C^*$-module structure)**: `M̃` with the extended inner product and
the dual-module norm is a (complete) Hilbert $C^*$-module over `A`. -/
noncomputable instance Mtilde.instCStarModule : CStarModule Aᵐᵒᵖ (Mtilde A M) where
  inner_add_right := fun {x y z} ↦ by
    rw [Mtilde.inner_eq, Mtilde.inner_eq, Mtilde.inner_eq, MtildeInner_add_right, op_add]
  inner_self_nonneg := fun {x} ↦ MulOpposite.op_nonneg.mpr (MtildeInner_self_nonneg x)
  inner_self := fun {x} ↦ by
    rw [Mtilde.inner_eq, MulOpposite.op_eq_zero_iff]
    constructor
    · intro h0
      exact norm_eq_zero.mp (by rw [norm_Mtilde_eq_sqrt, h0, norm_zero, Real.sqrt_zero])
    · rintro rfl
      exact norm_eq_zero.mp <| (Real.sqrt_eq_zero (norm_nonneg _)).mp <| by
        rw [← norm_Mtilde_eq_sqrt, norm_zero]
  inner_op_smul_right := fun {a x y} ↦ by
    change op (MtildeInner x (op (unop a) • y)) = a * op (MtildeInner x y)
    rw [MtildeInner_op_smul_right, op_mul, op_unop]
  inner_smul_right_complex := fun {z x y} ↦ by
    rw [Mtilde.inner_eq, Mtilde.inner_eq, MtildeInner_smul_right_complex, op_smul]
  star_inner x y := by
    rw [Mtilde.inner_eq, Mtilde.inner_eq, ← op_star, star_MtildeInner]
  norm_eq_sqrt_norm_inner_self x := by
    rw [Mtilde.inner_eq, MulOpposite.norm_op, norm_Mtilde_eq_sqrt]

/-- **Theorem 7.8 (extension of inner product on `M`)**: The inner product on `M̃` extends the
original $A$-valued inner product on `M`. -/
theorem MtildeInner_embed (m₁ m₂ : M) :
    cstarInner A (embedMtilde (A := A) m₁) (embedMtilde (A := A) m₂) = cstarInner A m₁ m₂ := by
  have h1 : embedMtilde (A := A) m₁ = M0ToMtilde ⟨DualModule.embed m₁, embed_mem_M0 m₁⟩ :=
    Subtype.ext (by rw [coe_embedMtilde, coe_M0ToMtilde])
  have h2 : embedMtilde (A := A) m₂ = M0ToMtilde ⟨DualModule.embed m₂, embed_mem_M0 m₂⟩ :=
    Subtype.ext (by rw [coe_embedMtilde, coe_M0ToMtilde])
  rw [cstarInner_def, Mtilde.inner_eq, unop_op, h1, h2, MtildeInner_M0, M0Inner_embed_embed]

/-- **Theorem 7.8 (uniqueness)**: Any two Hilbert $C^*$-module inner products on `M̃` (for the same
normed space and right $A$-action) that agree on `M` must agree on all of `M̃`. -/
theorem Mtilde_inner_unique
    (inst₁ inst₂ : CStarModule Aᵐᵒᵖ (Mtilde A M))
    (hagree : ∀ m₁ m₂ : M,
      @inner Aᵐᵒᵖ (Mtilde A M) inst₁.toInner (embedMtilde m₁) (embedMtilde m₂) =
      @inner Aᵐᵒᵖ (Mtilde A M) inst₂.toInner (embedMtilde m₁) (embedMtilde m₂)) :
    ∀ g f : Mtilde A M,
      @inner Aᵐᵒᵖ (Mtilde A M) inst₁.toInner g f =
      @inner Aᵐᵒᵖ (Mtilde A M) inst₂.toInner g f := by
  have hM0 : ∀ g f : M0 A M,
      @inner Aᵐᵒᵖ (Mtilde A M) inst₁.toInner (M0ToMtilde g) (M0ToMtilde f) =
      @inner Aᵐᵒᵖ (Mtilde A M) inst₂.toInner (M0ToMtilde g) (M0ToMtilde f) := by
    intro g f
    obtain ⟨J₁, _, hJ₁, hf⟩ := f.2.1
    obtain ⟨J₂, _, hJ₂, hg⟩ := g.2.1
    set J : RightIdeal A := J₁.inf J₂
    have hJ : IsEssentialRightIdeal J := isEssential_inf hJ₁ hJ₂
    have hf' : ∀ x ∈ J, ∃ m : M, op x • f.1 = DualModule.embed m :=
      fun x hx ↦ hf x ((RightIdeal.mem_inf.mp hx).1)
    have hg' : ∀ x ∈ J, ∃ m : M, op x • g.1 = DualModule.embed m :=
      fun x hx ↦ hg x ((RightIdeal.mem_inf.mp hx).2)
    refine MulOpposite.unop_injective (eq_of_forall_star_mul_mul_eq hJ fun x hx y hy ↦ ?_)
    set mg : M := liftElem g.1 hg' hx
    set mf : M := liftElem f.1 hf' hy
    have hgx : op x • M0ToMtilde g = embedMtilde mg :=
      Subtype.ext (by rw [Mtilde.coe_op_smul, coe_M0ToMtilde, coe_embedMtilde,
        ← embed_liftElem g.1 hg' hx])
    have hfy : op y • M0ToMtilde f = embedMtilde mf :=
      Subtype.ext (by rw [Mtilde.coe_op_smul, coe_M0ToMtilde, coe_embedMtilde,
        ← embed_liftElem f.1 hf' hy])
    have hcalc : ∀ (inst : CStarModule Aᵐᵒᵖ (Mtilde A M)),
        star x * unop (@inner Aᵐᵒᵖ (Mtilde A M) inst.toInner (M0ToMtilde g) (M0ToMtilde f)) * y =
        unop (@inner Aᵐᵒᵖ (Mtilde A M) inst.toInner (embedMtilde mg) (embedMtilde mf)) := by
      intro inst
      rw [← hgx, ← hfy]
      have h1 := inst.inner_op_smul_right (a := op y) (x := op x • M0ToMtilde g) (y := M0ToMtilde f)
      have h2 : @inner Aᵐᵒᵖ (Mtilde A M) inst.toInner (op x • M0ToMtilde g) (M0ToMtilde f) =
          @inner Aᵐᵒᵖ (Mtilde A M) inst.toInner (M0ToMtilde g) (M0ToMtilde f) * star (op x) := by
        rw [← inst.star_inner, inst.inner_op_smul_right, star_mul, inst.star_inner]
      rw [h1, h2]
      simp [unop_mul, unop_star, mul_assoc]
    rw [hcalc inst₁, hcalc inst₂, hagree mg mf]
  have hdense :=
    (denseRange_M0ToMtilde (A := A) (M := M)).prodMap (denseRange_M0ToMtilde (A := A) (M := M))
  have hcont₁ : Continuous (fun p : Mtilde A M × Mtilde A M ↦
      @inner Aᵐᵒᵖ (Mtilde A M) inst₁.toInner p.1 p.2) :=
    @CStarModule.continuous_inner Aᵐᵒᵖ (Mtilde A M) _ _ _ _ _ _ inst₁
  have hcont₂ : Continuous (fun p : Mtilde A M × Mtilde A M ↦
      @inner Aᵐᵒᵖ (Mtilde A M) inst₂.toInner p.1 p.2) :=
    @CStarModule.continuous_inner Aᵐᵒᵖ (Mtilde A M) _ _ _ _ _ _ inst₂
  have heq : (fun p : Mtilde A M × Mtilde A M ↦
      @inner Aᵐᵒᵖ (Mtilde A M) inst₁.toInner p.1 p.2) =
      (fun p : Mtilde A M × Mtilde A M ↦
      @inner Aᵐᵒᵖ (Mtilde A M) inst₂.toInner p.1 p.2) :=
    hdense.equalizer hcont₁ hcont₂ (funext fun ⟨g₀, f₀⟩ ↦ hM0 g₀ f₀)
  exact fun g f ↦ congrFun heq (g, f)

end MtildeExtension

end Papers.arxiv_2402_07288
