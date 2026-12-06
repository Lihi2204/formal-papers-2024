module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ergun Akleman, Somyung (David) Oh,
   Youyou Wang, Bekir Tevfik Akgun, Jianer Chen, "Projective Holder-Minkowski Colors:
   A Generalized Set of Commutative & Associative Operations with Inverse Elements for
   Representing and Manipulating Colors", arXiv:2402.10934, https://arxiv.org/abs/2402.10934.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraized Projective Color Space and Additive Operations

Formalizes the algebraized homogeneous color space `(x, a)` from Sections 6.1, 7, and Appendix A
of Akleman et al. (`arXiv:2402.10934`). Elements `HMColor α` carry a coordinate `x : α` (color or
luminance component) and a homogeneous weight `a : α` without identifying `(b * x, b * a)` with
`(x, a)` prior to projection `C(x, a) = x / a`, giving an `AddCommGroup` and `Module α` structure.

## Main declarations

- `Papers.arxiv_2402_10934.IsDistanceFunction`: distance-function axioms on a real vector space
  (bridged to Mathlib's `AddGroupNorm`).
- `Papers.arxiv_2402_10934.piLp_isDistanceFunction`,
  `Papers.arxiv_2402_10934.piLp_norm_eq_rpow_sum`: `ℓ_p` norm `(∑ |xᵢ|^p)^(1/p)` on `PiLp`
  (`1 ≤ p`) is a distance function.
- `Papers.arxiv_2402_10934.HMColor`: homogeneous color pair `(x, a)` with `AddCommGroup` and
  `Module` instances.
- `Papers.arxiv_2402_10934.HMColor.proj`, `Papers.arxiv_2402_10934.HMColor.projPair`:
  projective normalization `C(x, a) = x / a` and `(x / a, 1)`.
- `Papers.arxiv_2402_10934.proj_sum_eq_weighted_avg`,
  `Papers.arxiv_2402_10934.projPair_sum_eq_weighted_avg`,
  `Papers.arxiv_2402_10934.proj_sum_partitionOfUnity_iff_nonneg`,
  `Papers.arxiv_2402_10934.proj_sum_strict_partitionOfUnity_iff_pos`: weighted-average and
  partition-of-unity characterizations for finite sums of homogeneous points.
- `Papers.arxiv_2402_10934.proj_add_two_points_eq_line`,
  `Papers.arxiv_2402_10934.proj_add_two_points_mem_segment_iff`,
  `Papers.arxiv_2402_10934.exists_ratio_proj_add_eq`: line and segment parametrization by the
  ratio `a₁ / a₀`.
- `Papers.arxiv_2402_10934.linear_barycentric_eq_poly`,
  `Papers.arxiv_2402_10934.bilinear_barycentric_eq_poly`: linear and bilinear homogeneous
  barycentric-to-polynomial identities.

## Source correspondence

- Section 6.1 (`subsec_Lp` in `article.tex`):
  `IsDistanceFunction`, `IsDistanceFunction.toAddGroupNorm`, `addGroupNorm_isDistanceFunction`,
  `piLp_isDistanceFunction`, `piLp_norm_eq_rpow_sum`, `rpow_sum_isDistanceFunction`.
- Section 7 (`sec_AoCPS` in `article.tex`): `HMColor`, `proj`,
  `projPair`, `proj_smul`, `smul_unit_ne_self`.
- Appendix A (`section_APAPS`):
  `proj_sum_eq_weighted_avg`, `projPair_sum_eq_weighted_avg`,
  `proj_sum_partitionOfUnity_iff_nonneg`, `proj_sum_strict_partitionOfUnity_iff_pos`,
  `proj_add_two_points_eq_line`, `exists_ratio_proj_add_eq`, `exists_complex_ratio_proj_add_eq`,
  `hmColor_add_assoc`, `linear_barycentric_eq_poly`, `bilinear_barycentric_eq_poly`.

## Formalization Notes

- Theorem A.2 (`them01`) asserts that every point on the affine line (resp. complex plane) is
  realized by `C((a₀ x₀, a₀) + (a₁ x₁, a₁))`; when `a₀ ≠ 0` and `x₀ ≠ x₁`, the endpoint `x₁`
  (`t = 1`) is unattainable for finite `a₁` with `a₀ + a₁ ≠ 0` (see
  `README.md#formalization-notes` and `Errata.lean`).
-/

public section

namespace Papers.arxiv_2402_10934

section DistanceFunction

/-- A distance function (or norm-like gauge without scaling homogeneity) on an additive commutative
group `V` (in particular any real vector space), satisfying nonnegativity, definiteness, sign
symmetry, and the triangle inequality. -/
structure IsDistanceFunction {V : Type*} [AddCommGroup V] (f : V → ℝ) : Prop where
  /-- Nonnegativity of distance values. -/
  nonneg : ∀ v, 0 ≤ f v
  /-- Vanishing characterizes the zero vector. -/
  eq_zero_iff : ∀ v, f v = 0 ↔ v = 0
  /-- Symmetry under negation. -/
  neg_eq : ∀ v, f (-v) = f v
  /-- Triangle inequality. -/
  add_le : ∀ v₁ v₂, f (v₁ + v₂) ≤ f v₁ + f v₂

/-- Any `IsDistanceFunction` packages directly as a Mathlib `AddGroupNorm`. -/
def IsDistanceFunction.toAddGroupNorm {V : Type*} [AddCommGroup V] {f : V → ℝ}
    (hf : IsDistanceFunction f) : AddGroupNorm V where
  toFun := f
  map_zero' := (hf.eq_zero_iff 0).mpr rfl
  add_le' := hf.add_le
  neg' := hf.neg_eq
  eq_zero_of_map_eq_zero' _ h := (hf.eq_zero_iff _).mp h

/-- Every Mathlib `AddGroupNorm` satisfies `IsDistanceFunction`. -/
theorem addGroupNorm_isDistanceFunction {V : Type*} [AddCommGroup V] (n : AddGroupNorm V) :
    IsDistanceFunction n :=
  ⟨apply_nonneg n, fun _ ↦ map_eq_zero_iff_eq_zero n, fun v ↦ map_neg_eq_map n v,
    fun v₁ v₂ ↦ map_add_le_add n v₁ v₂⟩

/-- Equivalence between `IsDistanceFunction f` and realization as a Mathlib `AddGroupNorm`. -/
theorem isDistanceFunction_iff_exists_addGroupNorm {V : Type*} [AddCommGroup V] (f : V → ℝ) :
    IsDistanceFunction f ↔ ∃ n : AddGroupNorm V, ∀ v, n v = f v := by
  constructor
  · intro hf
    exact ⟨hf.toAddGroupNorm, fun _ ↦ rfl⟩
  · rintro ⟨n, hn⟩
    refine ⟨fun v ↦ hn v ▸ apply_nonneg n v, fun v ↦ ?_, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
    · simpa [hn v] using map_eq_zero_iff_eq_zero n (x := v)
    · simpa [hn (-v), hn v] using map_neg_eq_map n v
    · simpa [hn (v₁ + v₂), hn v₁, hn v₂] using map_add_le_add n v₁ v₂

/-- The `ℓ_p` norm on `PiLp p (fun _ : Fin n ↦ ℝ)` satisfies `IsDistanceFunction` for
`1 ≤ p`. -/
theorem piLp_isDistanceFunction {n : ℕ} {p : ENNReal} [Fact (1 ≤ p)] :
    IsDistanceFunction (fun v : PiLp p (fun _ : Fin n ↦ ℝ) ↦ ‖v‖) :=
  ⟨norm_nonneg, fun _ ↦ norm_eq_zero, norm_neg, norm_add_le⟩

/-- For finite `1 ≤ p : ℝ`, the `PiLp` norm on `Fin n → ℝ` equals `(∑ i, |v i| ^ p) ^ (1 / p)`. -/
theorem piLp_norm_eq_rpow_sum {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (v : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) :
    ‖v‖ = (∑ i : Fin n, |v.ofLp i| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hpreal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hpos : 0 < (ENNReal.ofReal p).toReal := hpreal.symm ▸ hp0
  rw [PiLp.norm_eq_sum hpos, hpreal]
  simp only [Real.norm_eq_abs]

/-- The explicit finite-dimensional `L_p` formula `v ↦ (∑ i, |v i| ^ p) ^ (1 / p)` is a distance
function on `Fin n → ℝ` for every `1 ≤ p`. -/
theorem rpow_sum_isDistanceFunction {n : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    IsDistanceFunction (fun v : Fin n → ℝ ↦ (∑ i : Fin n, |v i| ^ p) ^ (1 / p)) := by
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have h := @piLp_isDistanceFunction n (ENNReal.ofReal p) hfact
  have hnorm : ∀ v : Fin n → ℝ,
      (∑ i : Fin n, |v i| ^ p) ^ (1 / p) = ‖WithLp.toLp (ENNReal.ofReal p) v‖ :=
    fun v ↦ (piLp_norm_eq_rpow_sum hp (WithLp.toLp (ENNReal.ofReal p) v)).symm
  refine ⟨fun v ↦ (hnorm v).symm ▸ h.nonneg _, fun v ↦ ?_, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
  · rw [hnorm v, h.eq_zero_iff]
    exact ⟨fun hv ↦ funext fun i ↦ congrArg (fun x : PiLp _ _ ↦ x.ofLp i) hv,
      fun hv ↦ by subst hv; rfl⟩
  · rw [hnorm (-v), hnorm v]
    exact h.neg_eq (WithLp.toLp (ENNReal.ofReal p) v)
  · rw [hnorm (v₁ + v₂), hnorm v₁, hnorm v₂]
    exact h.add_le (WithLp.toLp (ENNReal.ofReal p) v₁) (WithLp.toLp (ENNReal.ofReal p) v₂)

end DistanceFunction

/-- Homogeneous color element `(x, a)` over a scalar type `α`, representing a color/luminance
component `x` together with a homogeneous weight `a`. Points have `a ≠ 0` and vectors (Minkowski
elements) have `a = 0`. -/
@[ext]
structure HMColor (α : Type*) where
  /-- Color or luminance numerator component. -/
  x : α
  /-- Homogeneous weight / projective denominator component. -/
  a : α
  deriving DecidableEq

namespace HMColor

section Algebra

variable {α : Type*}

/-- Predicate asserting that a homogeneous element `(x, a)` is a point (`a ≠ 0`). -/
@[expose] def isPoint [Zero α] (v : HMColor α) : Prop := v.a ≠ 0

/-- Predicate asserting that a homogeneous element `(x, a)` is a Minkowski vector (`a = 0`). -/
@[expose] def isVector [Zero α] (v : HMColor α) : Prop := v.a = 0

/-- Predicate asserting that a homogeneous element `(x, a)` represents a pure material `(0, a)`. -/
@[expose] def isMaterial [Zero α] (v : HMColor α) : Prop := v.x = 0

@[simp] theorem isPoint_iff [Zero α] (v : HMColor α) : v.isPoint ↔ v.a ≠ 0 := by rfl
@[simp] theorem isVector_iff [Zero α] (v : HMColor α) : v.isVector ↔ v.a = 0 := by rfl
@[simp] theorem isMaterial_iff [Zero α] (v : HMColor α) : v.isMaterial ↔ v.x = 0 := by rfl

instance [Zero α] : Zero (HMColor α) := ⟨⟨0, 0⟩⟩
instance [Add α] : Add (HMColor α) := ⟨fun u v ↦ ⟨u.x + v.x, u.a + v.a⟩⟩
instance [Neg α] : Neg (HMColor α) := ⟨fun v ↦ ⟨-v.x, -v.a⟩⟩
instance [Sub α] : Sub (HMColor α) := ⟨fun u v ↦ ⟨u.x - v.x, u.a - v.a⟩⟩
instance [SMul α α] : SMul α (HMColor α) := ⟨fun b v ↦ ⟨b • v.x, b • v.a⟩⟩

@[simp] theorem zero_x [Zero α] : (0 : HMColor α).x = 0 := rfl
@[simp] theorem zero_a [Zero α] : (0 : HMColor α).a = 0 := rfl
@[simp] theorem add_x [Add α] (u v : HMColor α) : (u + v).x = u.x + v.x := rfl
@[simp] theorem add_a [Add α] (u v : HMColor α) : (u + v).a = u.a + v.a := rfl
@[simp] theorem neg_x [Neg α] (v : HMColor α) : (-v).x = -v.x := rfl
@[simp] theorem neg_a [Neg α] (v : HMColor α) : (-v).a = -v.a := rfl
@[simp] theorem sub_x [Sub α] (u v : HMColor α) : (u - v).x = u.x - v.x := rfl
@[simp] theorem sub_a [Sub α] (u v : HMColor α) : (u - v).a = u.a - v.a := rfl
@[simp] theorem smul_x [SMul α α] (b : α) (v : HMColor α) : (b • v).x = b • v.x := rfl
@[simp] theorem smul_a [SMul α α] (b : α) (v : HMColor α) : (b • v).a = b • v.a := rfl

instance [AddCommMonoid α] : AddCommMonoid (HMColor α) where
  add_assoc u v w := by ext <;> simp [add_assoc]
  zero_add v := by ext <;> simp
  add_zero v := by ext <;> simp
  nsmul := nsmulRec
  add_comm u v := by ext <;> simp [add_comm]

instance [AddCommGroup α] : AddCommGroup (HMColor α) where
  zsmul := zsmulRec
  neg_add_cancel v := by ext <;> simp
  sub_eq_add_neg u v := by ext <;> simp [sub_eq_add_neg]

instance [Semiring α] : Module α (HMColor α) where
  one_smul v := by ext <;> simp
  mul_smul b c v := by ext <;> simp [mul_assoc]
  smul_zero b := by ext <;> simp
  smul_add b u v := by ext <;> simp [mul_add]
  add_smul b c v := by ext <;> simp [add_mul]
  zero_smul v := by ext <;> simp

@[simp]
theorem sum_x {ι : Type*} [AddCommMonoid α] (s : Finset ι) (f : ι → HMColor α) :
    (∑ i ∈ s, f i).x = ∑ i ∈ s, (f i).x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem sum_a {ι : Type*} [AddCommMonoid α] (s : Finset ι) (f : ι → HMColor α) :
    (∑ i ∈ s, f i).a = ∑ i ∈ s, (f i).a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end Algebra

section Projection

variable {α : Type*} [DivisionRing α]

/-- Scalar projection operator `C((x, a)) = x / a` on homogeneous colors (valid on points
`a ≠ 0`). -/
@[expose] def proj (v : HMColor α) : α := v.x / v.a

/-- Homogeneous pair projection `C((x, a)) = (x / a, 1)`. -/
@[expose] def projPair (v : HMColor α) : HMColor α := ⟨v.x / v.a, 1⟩

@[simp] theorem proj_mk (x a : α) : (HMColor.mk x a).proj = x / a := rfl
@[simp] theorem projPair_mk (x a : α) : (HMColor.mk x a).projPair = ⟨x / a, 1⟩ := rfl

/-- Unfolding lemma for `HMColor.proj`. -/
theorem proj_eq_div (v : HMColor α) : v.proj = v.x / v.a := rfl

end Projection

section FieldProperties

variable {α : Type*} [Field α]

/-- Multiplying a homogeneous point by a nonzero scalar preserves its projection:
`C(b • v) = C(v)`. -/
theorem proj_smul {b : α} (hb : b ≠ 0) (v : HMColor α) : (b • v).proj = v.proj := by
  simp only [proj_eq_div, smul_x, smul_a, smul_eq_mul]
  exact mul_div_mul_left v.x v.a hb

/-- Multiplying a homogeneous point by a nonzero scalar preserves `projPair`. -/
theorem projPair_smul {b : α} (hb : b ≠ 0) (v : HMColor α) :
    (b • v).projPair = v.projPair := by
  ext
  · exact proj_smul hb v
  · rfl

/-- In the algebraized projective space, scaling `(x, 1)` by `b ≠ 1` produces a distinct
element `b • (x, 1) ≠ (x, 1)`, even though both have the same projection. -/
theorem smul_unit_ne_self {b : α} (hb : b ≠ 1) (x : α) :
    b • HMColor.mk x 1 ≠ HMColor.mk x 1 := by
  intro h
  have ha : (b • HMColor.mk x 1).a = (HMColor.mk x 1).a := congrArg HMColor.a h
  simp only [smul_a, smul_eq_mul, mul_one] at ha
  exact hb ha

/-- Any point `(a * x, a)` with `a ≠ 0` projects to `x`. -/
theorem proj_point (x : α) {a : α} (ha : a ≠ 0) : (HMColor.mk (a * x) a).proj = x := by
  rw [proj_mk, mul_div_cancel_left₀ _ ha]

end FieldProperties

end HMColor

section AppendixA

/-- Addition of homogeneous colors is associative, commutative, has identity `(0, 0)`, and
additive inverse `(-x, -a)`. -/
theorem hmColor_add_assoc {α : Type*} [AddCommGroup α] (u v w : HMColor α) :
    (u + v) + w = u + (v + w) :=
  add_assoc u v w

/-- Commutativity of homogeneous color addition. -/
theorem hmColor_add_comm {α : Type*} [AddCommGroup α] (u v : HMColor α) :
    u + v = v + u :=
  add_comm u v

/-- Additive identity `(0, 0)` for homogeneous color addition. -/
theorem hmColor_add_zero {α : Type*} [AddCommGroup α] (v : HMColor α) :
    v + 0 = v :=
  add_zero v

/-- Additive inverse `(-x, -a)` for homogeneous color addition. -/
theorem hmColor_add_neg {α : Type*} [AddCommGroup α] (v : HMColor α) :
    v + (-v) = 0 :=
  add_neg_cancel v

/-- Projection of a finite sum of weighted homogeneous points `(aᵢ xᵢ, aᵢ)` equals the
weighted average `∑ i, (aᵢ / ∑ j, aⱼ) * xᵢ` (with both sides equal to `0` by field division
convention when `∑ j, aⱼ = 0`). -/
theorem proj_sum_eq_weighted_avg {α ι : Type*} [Field α] (s : Finset ι) (a x : ι → α) :
    (∑ i ∈ s, HMColor.mk (a i * x i) (a i)).proj =
      ∑ i ∈ s, (a i / ∑ j ∈ s, a j) * x i := by
  rw [HMColor.proj_eq_div, HMColor.sum_x, HMColor.sum_a, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Pair-projection weighted-average formula:
`C(∑ i, (aᵢ xᵢ, aᵢ)) = (∑ i, (aᵢ / ∑ j, aⱼ) * xᵢ, 1)` (agreeing with `⟨0, 1⟩` on both sides
by field division convention when `∑ j, aⱼ = 0`). -/
theorem projPair_sum_eq_weighted_avg {α ι : Type*} [Field α] (s : Finset ι) (a x : ι → α) :
    (∑ i ∈ s, HMColor.mk (a i * x i) (a i)).projPair =
      ⟨∑ i ∈ s, (a i / ∑ j ∈ s, a j) * x i, 1⟩ := by
  ext
  · exact proj_sum_eq_weighted_avg s a x
  · rfl

/-- Predicate asserting that a complex number is a nonnegative real (`0 ≤ z.re` and
`z.im = 0`). -/
@[expose] def isNonnegReal (z : ℂ) : Prop := 0 ≤ z.re ∧ z.im = 0

/-- Predicate asserting that a complex number is a strictly positive real (`0 < z.re` and
`z.im = 0`). -/
@[expose] def isPosReal (z : ℂ) : Prop := 0 < z.re ∧ z.im = 0

/-- Characterization of `isNonnegReal` as an image of a nonnegative real number under coercion. -/
theorem isNonnegReal_iff_exists_real {z : ℂ} :
    isNonnegReal z ↔ ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) := by
  constructor
  · rintro ⟨hr, hi⟩
    refine ⟨z.re, hr, Complex.ext rfl (by simp [hi])⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨hr, rfl⟩

/-- Characterization of `isPosReal` as an image of a positive real number under coercion. -/
theorem isPosReal_iff_exists_real {z : ℂ} :
    isPosReal z ↔ ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) := by
  constructor
  · rintro ⟨hr, hi⟩
    refine ⟨z.re, hr, Complex.ext rfl (by simp [hi])⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨hr, rfl⟩

/-- Partition-of-unity characterization (nonnegative weights): for `n > 0` and weights
`a : Fin n → ℂ` with `a 0 ≠ 0`, the barycentric weights `wᵢ = aᵢ / ∑ j, aⱼ` form a nonnegative
real partition of unity (`0 ≤ wᵢ`, `∑ wᵢ = 1`) if and only if every ratio `sᵢ = aᵢ / a₀` is a
nonnegative real number. -/
theorem proj_sum_partitionOfUnity_iff_nonneg {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ)
    (ha0 : a ⟨0, hn⟩ ≠ 0) :
    ((∀ i, isNonnegReal (a i / ∑ j, a j)) ∧ ∑ i, a i / ∑ j, a j = 1) ↔
      ∀ i, isNonnegReal (a i / a ⟨0, hn⟩) := by
  let i0 : Fin n := ⟨0, hn⟩
  constructor
  · rintro ⟨hw, hwsum⟩ i
    have hsum : ∑ j, a j ≠ 0 := by
      intro h0
      simp [h0] at hwsum
    rcases isNonnegReal_iff_exists_real.mp (hw i0) with ⟨r0, hr0, h0eq⟩
    rcases isNonnegReal_iff_exists_real.mp (hw i) with ⟨ri, hri, hieq⟩
    have hr0_pos : 0 < r0 := by
      rcases eq_or_lt_of_le hr0 with rfl | hlt
      · exfalso
        have hzero : a i0 / ∑ j, a j = 0 := by simpa using h0eq
        exact ha0 ((div_eq_zero_iff.mp hzero).resolve_right hsum)
      · exact hlt
    have hratio : a i / a i0 = ((ri / r0 : ℝ) : ℂ) := by
      have h0' : a i0 = (r0 : ℂ) * ∑ j, a j := by
        rw [← h0eq, div_mul_cancel₀ _ hsum]
      have hi' : a i = (ri : ℂ) * ∑ j, a j := by
        rw [← hieq, div_mul_cancel₀ _ hsum]
      rw [hi', h0', mul_div_mul_right _ _ hsum]
      push_cast
      rfl
    exact isNonnegReal_iff_exists_real.mpr ⟨ri / r0, div_nonneg hri hr0, hratio⟩
  · intro hs
    choose r hr_nonneg hr_eq using fun i ↦ isNonnegReal_iff_exists_real.mp (hs i)
    have hr0 : r i0 = 1 := by
      have h := hr_eq i0
      rw [div_self ha0] at h
      rw [← Complex.ofReal_one] at h
      exact Complex.ofReal_inj.mp h.symm
    have hsum_r_pos : 0 < ∑ j, r j := by
      have hle : r i0 ≤ ∑ j, r j :=
        Finset.single_le_sum (fun j _ ↦ hr_nonneg j) (Finset.mem_univ i0)
      linarith
    have hsum_eq : ∑ j, a j = a i0 * ((∑ j, r j : ℝ) : ℂ) := by
      have ha_eq : ∀ j, a j = a i0 * (r j : ℂ) := fun j ↦ by
        rw [← hr_eq j, mul_div_cancel₀ _ ha0]
      rw [Finset.sum_congr rfl fun j _ ↦ ha_eq j, ← Finset.mul_sum]
      push_cast
      rfl
    have hsum : ∑ j, a j ≠ 0 :=
      hsum_eq ▸ mul_ne_zero ha0 (Complex.ofReal_ne_zero.mpr hsum_r_pos.ne')
    refine ⟨fun i ↦ ?_, by rw [← Finset.sum_div, div_self hsum]⟩
    have hw_eq : a i / ∑ j, a j = ((r i / ∑ j, r j : ℝ) : ℂ) := by
      have ha_eq : a i = a i0 * (r i : ℂ) := by
        rw [← hr_eq i, mul_div_cancel₀ _ ha0]
      rw [ha_eq, hsum_eq, mul_div_mul_left _ _ ha0]
      push_cast
      rfl
    exact isNonnegReal_iff_exists_real.mpr
      ⟨r i / ∑ j, r j, div_nonneg (hr_nonneg i) hsum_r_pos.le, hw_eq⟩

/-- Strict positive partition-of-unity characterization: for `n > 0` and weights
`a : Fin n → ℂ` with `a 0 ≠ 0`, every weight `wᵢ = aᵢ / ∑ j, aⱼ` is a strictly positive real
number (and `∑ wᵢ = 1`) if and only if every ratio `sᵢ = aᵢ / a₀` is a strictly positive real
number. -/
theorem proj_sum_strict_partitionOfUnity_iff_pos {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ)
    (ha0 : a ⟨0, hn⟩ ≠ 0) :
    ((∀ i, isPosReal (a i / ∑ j, a j)) ∧ ∑ i, a i / ∑ j, a j = 1) ↔
      ∀ i, isPosReal (a i / a ⟨0, hn⟩) := by
  let i0 : Fin n := ⟨0, hn⟩
  constructor
  · rintro ⟨hw, hwsum⟩ i
    have hsum : ∑ j, a j ≠ 0 := by
      intro h0
      simp [h0] at hwsum
    rcases isPosReal_iff_exists_real.mp (hw i0) with ⟨r0, hr0, h0eq⟩
    rcases isPosReal_iff_exists_real.mp (hw i) with ⟨ri, hri, hieq⟩
    have hratio : a i / a i0 = ((ri / r0 : ℝ) : ℂ) := by
      have h0' : a i0 = (r0 : ℂ) * ∑ j, a j := by
        rw [← h0eq, div_mul_cancel₀ _ hsum]
      have hi' : a i = (ri : ℂ) * ∑ j, a j := by
        rw [← hieq, div_mul_cancel₀ _ hsum]
      rw [hi', h0', mul_div_mul_right _ _ hsum]
      push_cast
      rfl
    exact isPosReal_iff_exists_real.mpr ⟨ri / r0, div_pos hri hr0, hratio⟩
  · intro hs
    choose r hr_pos hr_eq using fun i ↦ isPosReal_iff_exists_real.mp (hs i)
    have hr0 : r i0 = 1 := by
      have h := hr_eq i0
      rw [div_self ha0] at h
      rw [← Complex.ofReal_one] at h
      exact Complex.ofReal_inj.mp h.symm
    have hsum_r_pos : 0 < ∑ j, r j := by
      have hle : r i0 ≤ ∑ j, r j :=
        Finset.single_le_sum (fun j _ ↦ (hr_pos j).le) (Finset.mem_univ i0)
      linarith
    have hsum_eq : ∑ j, a j = a i0 * ((∑ j, r j : ℝ) : ℂ) := by
      have ha_eq : ∀ j, a j = a i0 * (r j : ℂ) := fun j ↦ by
        rw [← hr_eq j, mul_div_cancel₀ _ ha0]
      rw [Finset.sum_congr rfl fun j _ ↦ ha_eq j, ← Finset.mul_sum]
      push_cast
      rfl
    have hsum : ∑ j, a j ≠ 0 :=
      hsum_eq ▸ mul_ne_zero ha0 (Complex.ofReal_ne_zero.mpr hsum_r_pos.ne')
    refine ⟨fun i ↦ ?_, by rw [← Finset.sum_div, div_self hsum]⟩
    have hw_eq : a i / ∑ j, a j = ((r i / ∑ j, r j : ℝ) : ℂ) := by
      have ha_eq : a i = a i0 * (r i : ℂ) := by
        rw [← hr_eq i, mul_div_cancel₀ _ ha0]
      rw [ha_eq, hsum_eq, mul_div_mul_left _ _ ha0]
      push_cast
      rfl
    exact isPosReal_iff_exists_real.mpr
      ⟨r i / ∑ j, r j, div_pos (hr_pos i) hsum_r_pos, hw_eq⟩

/-- Line parametrization for the projection of the sum of two homogeneous points:
for `a₀ ≠ 0`, `s₁ = a₁ / a₀`, and `1 + s₁ ≠ 0`,
`C((a₀ x₀, a₀) + (a₁ x₁, a₁)) = x₀ + (s₁ / (1 + s₁)) * (x₁ - x₀)`. -/
theorem proj_add_two_points_eq_line {α : Type*} [Field α] (a₀ a₁ x₀ x₁ : α)
    (ha₀ : a₀ ≠ 0) (hs : 1 + a₁ / a₀ ≠ 0) :
    (HMColor.mk (a₀ * x₀) a₀ + HMColor.mk (a₁ * x₁) a₁).proj =
      x₀ + ((a₁ / a₀) / (1 + a₁ / a₀)) * (x₁ - x₀) := by
  have ha_sum : a₀ + a₁ ≠ 0 := by
    intro h
    apply hs
    rw [← div_self ha₀, ← add_div, h, zero_div]
  simp only [HMColor.proj_eq_div, HMColor.add_x, HMColor.add_a]
  field_simp [ha₀, ha_sum, hs]
  ring

/-- For positive real ratio `s₁ = a₁ / a₀ > 0`, the affine parameter `t = s₁ / (1 + s₁)` lies in
`(0, 1)`, placing the projected sum strictly on the open segment between `x₀` and `x₁`. -/
theorem proj_add_two_points_mem_segment_iff {s₁ : ℝ} :
    (0 < s₁) ↔ (0 < s₁ / (1 + s₁) ∧ s₁ / (1 + s₁) < 1) := by
  constructor
  · intro hs
    have h1 : 0 < 1 + s₁ := by linarith
    exact ⟨div_pos hs h1, (div_lt_one h1).mpr (by linarith)⟩
  · rintro ⟨h0, h1⟩
    by_cases hden : 0 < 1 + s₁
    · exact (div_pos_iff_of_pos_right hden).mp h0
    · have hle : 1 + s₁ ≤ 0 := not_lt.mp hden
      have hden_ne : 1 + s₁ ≠ 0 := by
        intro hz
        rw [hz, div_zero] at h0
        exact lt_irrefl 0 h0
      have hden_lt : 1 + s₁ < 0 := lt_of_le_of_ne hle hden_ne
      have hgt : 1 < s₁ / (1 + s₁) := by
        rw [lt_div_iff_of_neg hden_lt]
        linarith
      linarith

/-- Every parameter `t ∈ ℝ \ {1}` is realized as `s₁ / (1 + s₁)` for `s₁ = t / (1 - t) ≠ -1`,
so real ratios `s₁ ∈ ℝ \ {-1}` sweep the entire affine line through `x₀` and `x₁` except `x₁`. -/
theorem exists_ratio_div_one_add_eq {t : ℝ} (ht : t ≠ 1) :
    ∃ s₁ : ℝ, 1 + s₁ ≠ 0 ∧ s₁ / (1 + s₁) = t := by
  have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  refine ⟨t / (1 - t), ?_, ?_⟩
  · have hsum : 1 + t / (1 - t) = 1 / (1 - t) := by
      field_simp [h1]
      ring
    rw [hsum]
    exact div_ne_zero one_ne_zero h1
  · field_simp [h1]
    ring

/-- Every affine line point `x₀ + t * (x₁ - x₀)` (`t ≠ 1`) is realized as the projection
`C((x₀, 1) + (s₁ * x₁, s₁))` for `s₁ = t / (1 - t) ≠ -1`. -/
theorem exists_ratio_proj_add_eq {t : ℝ} (ht : t ≠ 1) (x₀ x₁ : ℝ) :
    ∃ s₁ : ℝ, 1 + s₁ ≠ 0 ∧
      (HMColor.mk x₀ 1 + HMColor.mk (s₁ * x₁) s₁).proj = x₀ + t * (x₁ - x₀) := by
  rcases exists_ratio_div_one_add_eq ht with ⟨s₁, hs₁, hst⟩
  refine ⟨s₁, hs₁, ?_⟩
  have hline := proj_add_two_points_eq_line 1 s₁ x₀ x₁ one_ne_zero (by simpa using hs₁)
  simpa [hst] using hline

/-- General base-weight version of `exists_ratio_proj_add_eq`: for any `a₀ ≠ 0` and `t ≠ 1`,
`x₀ + t * (x₁ - x₀)` is realized as `C((a₀ * x₀, a₀) + (a₁ * x₁, a₁))` with `s₁ = a₁ / a₀`. -/
theorem exists_ratio_proj_add_eq_of_ne_zero {a₀ t : ℝ} (ha₀ : a₀ ≠ 0) (ht : t ≠ 1) (x₀ x₁ : ℝ) :
    ∃ a₁ : ℝ, a₀ + a₁ ≠ 0 ∧
      (HMColor.mk (a₀ * x₀) a₀ + HMColor.mk (a₁ * x₁) a₁).proj = x₀ + t * (x₁ - x₀) := by
  rcases exists_ratio_div_one_add_eq ht with ⟨s₁, hs₁, hst⟩
  refine ⟨a₀ * s₁, ?_, ?_⟩
  · have : a₀ + a₀ * s₁ = a₀ * (1 + s₁) := by ring
    rw [this]
    exact mul_ne_zero ha₀ hs₁
  · have hs : 1 + (a₀ * s₁) / a₀ ≠ 0 := by
      rwa [mul_div_cancel_left₀ _ ha₀]
    have hline := proj_add_two_points_eq_line a₀ (a₀ * s₁) x₀ x₁ ha₀ hs
    simpa [mul_div_cancel_left₀ _ ha₀, hst] using hline

/-- Complex line parametrization: for distinct `x₀ ≠ x₁ : ℂ`, `a₀ ≠ 0`, and any `y ≠ x₁ : ℂ`,
there is `a₁ : ℂ` with `a₀ + a₁ ≠ 0` such that `C((a₀ x₀, a₀) + (a₁ x₁, a₁)) = y`. -/
theorem exists_complex_ratio_proj_add_eq {a₀ x₀ x₁ y : ℂ} (ha₀ : a₀ ≠ 0) (hx : x₀ ≠ x₁)
    (hy : y ≠ x₁) :
    ∃ a₁ : ℂ, a₀ + a₁ ≠ 0 ∧
      (HMColor.mk (a₀ * x₀) a₀ + HMColor.mk (a₁ * x₁) a₁).proj = y := by
  let t : ℂ := (y - x₀) / (x₁ - x₀)
  have hx_ne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  have ht1 : t ≠ 1 := by
    intro h
    apply hy
    have h1 : y - x₀ = x₁ - x₀ := (div_eq_one_iff_eq hx_ne).mp h
    linear_combination h1
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  let s₁ : ℂ := t / (1 - t)
  have hs1 : 1 + s₁ ≠ 0 := by
    have : 1 + s₁ = 1 / (1 - t) := by dsimp [s₁]; field_simp [h1t]; ring
    rw [this]
    exact div_ne_zero one_ne_zero h1t
  refine ⟨a₀ * s₁, ?_, ?_⟩
  · have : a₀ + a₀ * s₁ = a₀ * (1 + s₁) := by ring
    rw [this]
    exact mul_ne_zero ha₀ hs1
  · have hs : 1 + (a₀ * s₁) / a₀ ≠ 0 := by rwa [mul_div_cancel_left₀ _ ha₀]
    have hline := proj_add_two_points_eq_line a₀ (a₀ * s₁) x₀ x₁ ha₀ hs
    have hst : s₁ / (1 + s₁) = t := by dsimp [s₁]; field_simp [h1t]; ring
    rw [mul_div_cancel_left₀ _ ha₀, hst] at hline
    rw [hline]
    dsimp [t]
    field_simp [hx_ne]
    ring

/-- Linear barycentric interpolation equals polynomial form with difference vector
`(c₁, 1) - (c₀, 1)`: `(1 - t) • (c₀, 1) + t • (c₁, 1) = (c₀, 1) + t • ((c₁, 1) - (c₀, 1))`. -/
theorem linear_barycentric_eq_poly {α : Type*} [CommRing α] (c₀ c₁ t : α) :
    (1 - t) • HMColor.mk c₀ 1 + t • HMColor.mk c₁ 1 =
      HMColor.mk c₀ 1 + t • (HMColor.mk c₁ 1 - HMColor.mk c₀ 1) := by
  ext
  · simp; ring
  · simp

/-- Bilinear barycentric interpolation equals polynomial form with difference vectors and bilinear
cross-difference `(c₁₁, 1) - (c₁₀, 1) - (c₀₁, 1) + (c₀₀, 1)`. -/
theorem bilinear_barycentric_eq_poly {α : Type*} [CommRing α]
    (c₀₀ c₀₁ c₁₀ c₁₁ t₀ t₁ : α) :
    ((1 - t₀) * (1 - t₁)) • HMColor.mk c₀₀ 1 +
        ((1 - t₀) * t₁) • HMColor.mk c₀₁ 1 +
        (t₀ * (1 - t₁)) • HMColor.mk c₁₀ 1 +
        (t₀ * t₁) • HMColor.mk c₁₁ 1 =
      HMColor.mk c₀₀ 1 +
        t₁ • (HMColor.mk c₀₁ 1 - HMColor.mk c₀₀ 1) +
        t₀ • (HMColor.mk c₁₀ 1 - HMColor.mk c₀₀ 1) +
        (t₀ * t₁) • (HMColor.mk c₁₁ 1 - HMColor.mk c₁₀ 1 -
          HMColor.mk c₀₁ 1 + HMColor.mk c₀₀ 1) := by
  ext
  · simp; ring
  · simp; ring

end AppendixA

end Papers.arxiv_2402_10934
