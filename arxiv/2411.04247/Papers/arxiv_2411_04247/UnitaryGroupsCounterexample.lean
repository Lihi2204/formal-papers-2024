module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagarello, Sergiusz Kuzel, "On
   Positive Vectors in Indefinite Inner Product Spaces", arXiv:2411.04247,
   https://arxiv.org/abs/2411.04247. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_04247/README.md.
-/

public import Papers.arxiv_2411_04247.Defs
public import Papers.arxiv_2411_04247.Decompositions
public import Papers.arxiv_2411_04247.UnitaryGroups
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.ProjIcc

/-!
# Worst-Case Remark, Vacuity Note, and Counterexample Space for Section 3.3 (`uf53`)

Formalization of the Section 3.3 worst-case remark (`main.tex:924-929`), strict-inequality
vacuity (`\label{uman8}`, `main.tex:941`), and the uncompleted counterexample space `JumpSpace`
with its uniformly bounded `jumpForm`-unitary group `jumpGroup` (`main.tex:938-952, 983-986`).
The impossibility of any `jumpGroup`-invariant fundamental decomposition on `JumpSpace` is proved
in `JumpGroupImpossibility.lean`.

## Main declarations

- **Worst-case remark & vacuity**: `exists_unbounded_of_evolvedSymm_unbounded`,
  `uf53_strict_ineq_vacuous`.
- **Counterexample space & group**: `JumpSpace`, `proj01`, `jumpForm`, `jumpDecomp`,
  `jumpGroup`, `jumpGroup_evolvedSymm_uniform_bound` (`‖J_t f‖_L ≤ 16 ‖f‖_L`).

## Source correspondence

From `main.tex` (`arXiv:2411.04247v1`, L915--986):
- Worst-case unboundedness remark (`L924-929`).
- Strict inequality `\label{uman8}` (`L940-942`) and Theorem `\ref{uf53}` (`L938-952, 983-986`).
-/

public section

noncomputable section

open Complex MeasureTheory

open scoped ComplexConjugate

namespace Papers.arxiv_2411_04247

section WorstCaseAndVacuity

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ}

/-- Section 3.3 worst-case remark (`main.tex:924-929`): if some evolved fundamental symmetry
`J_t` (`t > 0`) is unbounded in `(H, ⟨·, ·⟩_L)`, then either `U(t)` or `U(-t)` is unbounded in
`(H, ⟨·, ·⟩_L)`. -/
theorem exists_unbounded_of_evolvedSymm_unbounded (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H)) {t : ℝ} (ht : 0 < t)
    (hunb : ¬ ∃ C : ℝ, 0 < C ∧
      ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ C * L.decompNorm f) :
    (¬ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ f : H, L.decompNorm (U t f) ≤ C₁ * L.decompNorm f) ∨
      (¬ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ f : H, L.decompNorm (U (-t) f) ≤ C₂ * L.decompNorm f) := by
  by_contra hboth
  push Not at hboth
  have heq := (lemma_new1 hB L U hU0 hUadd hU t ht.ne').mp hboth
  exact hunb (((ups131b_tfae hB L (evolvedDecomp L U hU t)).out 1 2).mp heq)

/-- Vacuity note for `\label{uman8}` (`main.tex:941`): strict inequality `‖J_t f‖_L < c ‖f‖_L`
cannot hold for all `f : H` since equality holds at `f = 0`. -/
theorem uf53_strict_ineq_vacuous (L : FundamentalDecomp B) (J : H →ₗ[ℂ] H) (c : ℝ) :
    ¬ ∀ f : H, L.decompNorm (J f) < c * L.decompNorm f := by
  intro hlt
  have h0 := hlt 0
  have hnz : L.decompNorm 0 = 0 := by
    simp [L.decompNorm_def, L.decompInner_def]
  rw [map_zero, hnz, mul_zero] at h0
  exact lt_irrefl 0 h0

end WorstCaseAndVacuity

section JumpCounterexample

/-- Uncompleted continuous-function Krein pre-Hilbert space `C([0, 1], ℂ) × C([0, 1], ℂ)`
demonstrating that Theorem `\ref{uf53}` fails without completeness (`main.tex:943-951, 983-986`).
-/
abbrev JumpSpace : Type := C(Set.Icc (0 : ℝ) 1, ℂ) × C(Set.Icc (0 : ℝ) 1, ℂ)

/-- Projection of `ℝ` onto `Set.Icc (0 : ℝ) 1`. -/
def proj01 (x : ℝ) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one x

theorem proj01_def (x : ℝ) : proj01 x = Set.projIcc 0 1 zero_le_one x := by
  rw [proj01]

theorem continuous_proj01 : Continuous proj01 := by
  rw [funext proj01_def]
  exact continuous_projIcc

theorem proj01_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : proj01 x = ⟨x, hx⟩ :=
  Set.projIcc_of_mem zero_le_one hx

/-- Indefinite Hermitian form `[f, g] = ∫_0^1 (conj f₁ · g₁ - conj f₂ · g₂) dx` on `JumpSpace`.
-/
def jumpForm : JumpSpace →ₗ⋆[ℂ] JumpSpace →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun f g ↦
      (∫ x in (0 : ℝ)..1, conj (f.1 (proj01 x)) * g.1 (proj01 x)) -
        (∫ x in (0 : ℝ)..1, conj (f.2 (proj01 x)) * g.2 (proj01 x)))
    (fun f₁ f₂ g ↦ by
      have hf1 : IntervalIntegrable (fun x ↦ conj (f₁.1 (proj01 x)) * g.1 (proj01 x))
          volume 0 1 :=
        ((f₁.1.continuous.comp continuous_proj01).star.mul
          (g.1.continuous.comp continuous_proj01)).intervalIntegrable 0 1
      have hf2 : IntervalIntegrable (fun x ↦ conj (f₂.1 (proj01 x)) * g.1 (proj01 x))
          volume 0 1 :=
        ((f₂.1.continuous.comp continuous_proj01).star.mul
          (g.1.continuous.comp continuous_proj01)).intervalIntegrable 0 1
      have hg1 : IntervalIntegrable (fun x ↦ conj (f₁.2 (proj01 x)) * g.2 (proj01 x))
          volume 0 1 :=
        ((f₁.2.continuous.comp continuous_proj01).star.mul
          (g.2.continuous.comp continuous_proj01)).intervalIntegrable 0 1
      have hg2 : IntervalIntegrable (fun x ↦ conj (f₂.2 (proj01 x)) * g.2 (proj01 x))
          volume 0 1 :=
        ((f₂.2.continuous.comp continuous_proj01).star.mul
          (g.2.continuous.comp continuous_proj01)).intervalIntegrable 0 1
      simp only [Prod.fst_add, Prod.snd_add, ContinuousMap.add_apply, map_add, add_mul]
      rw [intervalIntegral.integral_add hf1 hf2, intervalIntegral.integral_add hg1 hg2]
      ring)
    (fun c f g ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, ContinuousMap.smul_apply, smul_eq_mul, map_mul,
        mul_assoc]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring)
    (fun f g₁ g₂ ↦ by
      have hf1 : IntervalIntegrable (fun x ↦ conj (f.1 (proj01 x)) * g₁.1 (proj01 x))
          volume 0 1 :=
        ((f.1.continuous.comp continuous_proj01).star.mul
          (g₁.1.continuous.comp continuous_proj01)).intervalIntegrable 0 1
      have hf2 : IntervalIntegrable (fun x ↦ conj (f.1 (proj01 x)) * g₂.1 (proj01 x))
          volume 0 1 :=
        ((f.1.continuous.comp continuous_proj01).star.mul
          (g₂.1.continuous.comp continuous_proj01)).intervalIntegrable 0 1
      have hg1 : IntervalIntegrable (fun x ↦ conj (f.2 (proj01 x)) * g₁.2 (proj01 x))
          volume 0 1 :=
        ((f.2.continuous.comp continuous_proj01).star.mul
          (g₁.2.continuous.comp continuous_proj01)).intervalIntegrable 0 1
      have hg2 : IntervalIntegrable (fun x ↦ conj (f.2 (proj01 x)) * g₂.2 (proj01 x))
          volume 0 1 :=
        ((f.2.continuous.comp continuous_proj01).star.mul
          (g₂.2.continuous.comp continuous_proj01)).intervalIntegrable 0 1
      simp only [Prod.fst_add, Prod.snd_add, ContinuousMap.add_apply, mul_add]
      rw [intervalIntegral.integral_add hf1 hf2, intervalIntegral.integral_add hg1 hg2]
      ring)
    (fun c f g ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, ContinuousMap.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      have h1 : (fun x ↦ conj (f.1 (proj01 x)) * (c * g.1 (proj01 x))) =
          fun x ↦ c * (conj (f.1 (proj01 x)) * g.1 (proj01 x)) := by ext x; ring
      have h2 : (fun x ↦ conj (f.2 (proj01 x)) * (c * g.2 (proj01 x))) =
          fun x ↦ c * (conj (f.2 (proj01 x)) * g.2 (proj01 x)) := by ext x; ring
      rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring)

theorem jumpForm_apply (f g : JumpSpace) :
    jumpForm f g =
      (∫ x in (0 : ℝ)..1, conj (f.1 (proj01 x)) * g.1 (proj01 x)) -
        (∫ x in (0 : ℝ)..1, conj (f.2 (proj01 x)) * g.2 (proj01 x)) := by
  rfl

theorem jumpForm_isSymm : jumpForm.IsSymm := ⟨fun f g ↦ by
  rw [jumpForm_apply, jumpForm_apply, map_sub]
  have hi1 : IntervalIntegrable (fun x ↦ conj (f.1 (proj01 x)) * g.1 (proj01 x)) volume 0 1 :=
    ((f.1.continuous.comp continuous_proj01).star.mul
      (g.1.continuous.comp continuous_proj01)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x ↦ conj (f.2 (proj01 x)) * g.2 (proj01 x)) volume 0 1 :=
    ((f.2.continuous.comp continuous_proj01).star.mul
      (g.2.continuous.comp continuous_proj01)).intervalIntegrable 0 1
  have hc1 := (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hi1).symm
  have hc2 := (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hi2).symm
  change starRingEnd ℂ (∫ x in (0 : ℝ)..1, conj (f.1 (proj01 x)) * g.1 (proj01 x)) =
      ∫ x in (0 : ℝ)..1, starRingEnd ℂ (conj (f.1 (proj01 x)) * g.1 (proj01 x)) at hc1
  change starRingEnd ℂ (∫ x in (0 : ℝ)..1, conj (f.2 (proj01 x)) * g.2 (proj01 x)) =
      ∫ x in (0 : ℝ)..1, starRingEnd ℂ (conj (f.2 (proj01 x)) * g.2 (proj01 x)) at hc2
  congr 1
  · rw [hc1]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [mul_comm]
  · rw [hc2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [mul_comm]⟩

theorem jumpForm_isIndefinite : IsIndefiniteForm jumpForm := by
  rw [isIndefiniteForm_iff]
  refine ⟨⟨(1, 0), ?_⟩, ⟨(0, 1), ?_⟩⟩
  · rw [mem_posVecSet_iff, jumpForm_apply]
    simp
  · rw [mem_negVecSet_iff, jumpForm_apply]
    simp

private lemma intervalIntegral_norm_sq_pos_of_ne_zero (h : C(Set.Icc (0 : ℝ) 1, ℂ)) (hne : h ≠ 0) :
    0 < ∫ x in (0 : ℝ)..1, ‖h (proj01 x)‖ ^ 2 := by
  have hne' : ∃ c : Set.Icc (0 : ℝ) 1, h c ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (ContinuousMap.ext h0)
  obtain ⟨c, hc⟩ := hne'
  refine intervalIntegral.integral_pos zero_lt_one ?_ (fun _ _ ↦ sq_nonneg _) ⟨c.1, c.2, ?_⟩
  · exact ((h.continuous.comp continuous_proj01).norm.pow 2).continuousOn
  · rw [proj01_of_mem c.2]
    exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr hc)

private lemma intervalIntegral_conj_mul_self_re (h : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    (∫ x in (0 : ℝ)..1, conj (h (proj01 x)) * h (proj01 x)).re =
      ∫ x in (0 : ℝ)..1, ‖h (proj01 x)‖ ^ 2 := by
  have hi : IntervalIntegrable (fun x ↦ conj (h (proj01 x)) * h (proj01 x)) volume 0 1 :=
    ((h.continuous.comp continuous_proj01).star.mul
      (h.continuous.comp continuous_proj01)).intervalIntegrable 0 1
  have hre := (Complex.reCLM.intervalIntegral_comp_comm hi).symm
  simp only [Complex.reCLM_apply] at hre
  rw [hre]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [mul_comm (conj (h (proj01 x))), ← RCLike.inner_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem jumpForm_self_re_eq (f : JumpSpace) :
    (jumpForm f f).re =
      (∫ x in (0 : ℝ)..1, ‖f.1 (proj01 x)‖ ^ 2) - (∫ x in (0 : ℝ)..1, ‖f.2 (proj01 x)‖ ^ 2) := by
  rw [jumpForm_apply, Complex.sub_re,
    intervalIntegral_conj_mul_self_re f.1, intervalIntegral_conj_mul_self_re f.2]

/-- Canonical positive/negative fundamental decomposition of `JumpSpace`. -/
def jumpDecomp : FundamentalDecomp jumpForm where
  posSub := LinearMap.ker (LinearMap.snd ℂ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ))
  negSub := LinearMap.ker (LinearMap.fst ℂ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ))
  pos_pos := by
    rw [isPositiveSubspace_iff]
    intro f hf hne
    have hf2 : f.2 = 0 := hf
    have hf1 : f.1 ≠ 0 := fun h1 ↦ hne (Prod.ext h1 hf2)
    change 0 < (jumpForm f f).re
    rw [jumpForm_self_re_eq, hf2]
    simpa using intervalIntegral_norm_sq_pos_of_ne_zero f.1 hf1
  neg_neg := by
    rw [isNegativeSubspace_iff]
    intro f hf hne
    have hf1 : f.1 = 0 := hf
    have hf2 : f.2 ≠ 0 := fun h2 ↦ hne (Prod.ext hf1 h2)
    change (jumpForm f f).re < 0
    rw [jumpForm_self_re_eq, hf1]
    simpa using intervalIntegral_norm_sq_pos_of_ne_zero f.2 hf2
  ortho := by
    intro f hf g hg
    have hf2 : f.2 = 0 := hf
    have hg1 : g.1 = 0 := hg
    simp [jumpForm_apply, hf2, hg1]
  compl := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      rintro ⟨f1, f2⟩ ⟨h1, h2⟩
      exact (Submodule.mem_bot ℂ).mpr (Prod.ext h2 h1)
    · rw [eq_top_iff]
      intro f _
      rw [Submodule.mem_sup]
      refine ⟨(f.1, 0), rfl, (0, f.2), rfl, Prod.ext (add_zero _) (zero_add _)⟩

@[simp]
theorem jumpDecomp_toSymm (f : JumpSpace) : jumpDecomp.toSymm f = (f.1, -f.2) := by
  have h1 : (f.1, (0 : C(Set.Icc (0 : ℝ) 1, ℂ))) ∈ jumpDecomp.posSub := rfl
  have h2 : ((0 : C(Set.Icc (0 : ℝ) 1, ℂ)), f.2) ∈ jumpDecomp.negSub := rfl
  have hsplit : f = (f.1, 0) + (0, f.2) := Prod.ext (add_zero _).symm (zero_add _).symm
  conv_lhs => rw [hsplit, jumpDecomp.toSymm_apply]
  rw [map_add, jumpDecomp.posProj_eq_self_of_mem h1,
    jumpDecomp.posProj_eq_zero_of_mem_neg h2, add_zero]
  rw [map_add, jumpDecomp.negProj_eq_zero_of_mem_pos h1,
    jumpDecomp.negProj_eq_self_of_mem h2, zero_add]
  ext <;> simp

theorem jumpDecomp_decompNorm_sq (f : JumpSpace) :
    jumpDecomp.decompNorm f ^ 2 =
      (∫ x in (0 : ℝ)..1, ‖f.1 (proj01 x)‖ ^ 2) + (∫ x in (0 : ℝ)..1, ‖f.2 (proj01 x)‖ ^ 2) := by
  rw [jumpDecomp.decompNorm_sq jumpForm_isSymm, jumpDecomp.decompInner_def, jumpDecomp_toSymm,
    jumpForm_apply, Complex.sub_re, intervalIntegral_conj_mul_self_re f.1]
  have hi : IntervalIntegrable (fun x ↦ conj ((-f.2) (proj01 x)) * f.2 (proj01 x)) volume 0 1 :=
    (((-f.2).continuous.comp continuous_proj01).star.mul
      (f.2.continuous.comp continuous_proj01)).intervalIntegrable 0 1
  have hre := (Complex.reCLM.intervalIntegral_comp_comm hi).symm
  simp only [Complex.reCLM_apply] at hre
  have h2 : (∫ x in (0 : ℝ)..1, conj ((-f.2) (proj01 x)) * f.2 (proj01 x)).re =
      -(∫ x in (0 : ℝ)..1, ‖f.2 (proj01 x)‖ ^ 2) := by
    rw [hre, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change (conj ((-f.2) (proj01 x)) * f.2 (proj01 x)).re = -(‖f.2 (proj01 x)‖ ^ 2)
    rw [ContinuousMap.neg_apply, map_neg, neg_mul, Complex.neg_re,
      mul_comm (conj (f.2 (proj01 x))), ← RCLike.inner_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h2]
  ring

private def jumpMat (t x : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  if x ≤ 1 / 2 then
    (Complex.exp (-Complex.I * 100 * ((1 / 2 - x : ℝ) : ℂ) * (t : ℂ)) * z.1,
      Complex.exp (-Complex.I * ((1 / 2 - x : ℝ) : ℂ) * (t : ℂ)) * z.2)
  else
    let u1 : ℂ := (5 / 4 : ℂ) * z.1 - (3 / 4 : ℂ) * z.2
    let u2 : ℂ := -(3 / 4 : ℂ) * z.1 + (5 / 4 : ℂ) * z.2
    let v1 : ℂ := Complex.exp (Complex.I * 100 * ((x - 1 / 2 : ℝ) : ℂ) * (t : ℂ)) * u1
    let v2 : ℂ := Complex.exp (Complex.I * ((x - 1 / 2 : ℝ) : ℂ) * (t : ℂ)) * u2
    ((5 / 4 : ℂ) * v1 + (3 / 4 : ℂ) * v2, (3 / 4 : ℂ) * v1 + (5 / 4 : ℂ) * v2)

private lemma jumpMat_at_half (t : ℝ) (z : ℂ × ℂ) :
    (Complex.exp (-Complex.I * 100 * ((1 / 2 - (1 / 2 : ℝ) : ℝ) : ℂ) * (t : ℂ)) * z.1,
      Complex.exp (-Complex.I * ((1 / 2 - (1 / 2 : ℝ) : ℝ) : ℂ) * (t : ℂ)) * z.2) =
    (let u1 : ℂ := (5 / 4 : ℂ) * z.1 - (3 / 4 : ℂ) * z.2
     let u2 : ℂ := -(3 / 4 : ℂ) * z.1 + (5 / 4 : ℂ) * z.2
     let v1 : ℂ := Complex.exp (Complex.I * 100 * (((1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ) * (t : ℂ)) * u1
     let v2 : ℂ := Complex.exp (Complex.I * (((1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ) * (t : ℂ)) * u2
     ((5 / 4 : ℂ) * v1 + (3 / 4 : ℂ) * v2, (3 / 4 : ℂ) * v1 + (5 / 4 : ℂ) * v2)) := by
  ext <;> simp <;> ring

private lemma continuous_jumpMat (t : ℝ) (f : JumpSpace) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 ↦ jumpMat t p.1 (f.1 p, f.2 p)) := by
  refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const fun p hp ↦ ?_
  · fun_prop
  · fun_prop
  · dsimp only at hp ⊢
    rw [hp]
    exact jumpMat_at_half t (f.1 p, f.2 p)

private lemma jumpMat_add (t x : ℝ) (z w : ℂ × ℂ) :
    jumpMat t x (z + w) = jumpMat t x z + jumpMat t x w := by
  by_cases hx : x ≤ 1 / 2
  · simp only [jumpMat, hx, ↓reduceIte, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    ext <;> simp <;> ring
  · simp only [jumpMat, hx, ↓reduceIte, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    ext <;> simp <;> ring

private lemma jumpMat_smul (t x : ℝ) (c : ℂ) (z : ℂ × ℂ) :
    jumpMat t x (c • z) = c • jumpMat t x z := by
  by_cases hx : x ≤ 1 / 2
  · simp only [jumpMat, hx, ↓reduceIte, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
    ext <;> simp <;> ring
  · simp only [jumpMat, hx, ↓reduceIte, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
    ext <;> simp <;> ring

private lemma jumpMat_zero (x : ℝ) (z : ℂ × ℂ) : jumpMat 0 x z = z := by
  by_cases hx : x ≤ 1 / 2
  · rw [jumpMat]; split_ifs
    · ext <;> simp
    · contradiction
  · rw [jumpMat]; split_ifs
    · contradiction
    · ext <;> dsimp only <;> simp <;> ring

private lemma jumpMat_comp (s t x : ℝ) (z : ℂ × ℂ) :
    jumpMat s x (jumpMat t x z) = jumpMat (s + t) x z := by
  by_cases hx : x ≤ 1 / 2
  · simp only [jumpMat, hx, ↓reduceIte]
    ext
    · dsimp only
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    · dsimp only
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
  · simp only [jumpMat, hx, ↓reduceIte]
    have ha : ∀ a b : ℂ, (5 / 4 : ℂ) * ((5 / 4 : ℂ) * a + (3 / 4 : ℂ) * b) -
        (3 / 4 : ℂ) * ((3 / 4 : ℂ) * a + (5 / 4 : ℂ) * b) = a := fun _ _ ↦ by ring
    have hb : ∀ a b : ℂ, -(3 / 4 : ℂ) * ((5 / 4 : ℂ) * a + (3 / 4 : ℂ) * b) +
        (5 / 4 : ℂ) * ((3 / 4 : ℂ) * a + (5 / 4 : ℂ) * b) = b := fun _ _ ↦ by ring
    rw [ha, hb]
    have he1 : Complex.exp (Complex.I * 100 * ((x - 1 / 2 : ℝ) : ℂ) * (s : ℂ)) *
        (Complex.exp (Complex.I * 100 * ((x - 1 / 2 : ℝ) : ℂ) * (t : ℂ)) *
          ((5 / 4 : ℂ) * z.1 - (3 / 4 : ℂ) * z.2)) =
        Complex.exp (Complex.I * 100 * ((x - 1 / 2 : ℝ) : ℂ) * ((s + t : ℝ) : ℂ)) *
          ((5 / 4 : ℂ) * z.1 - (3 / 4 : ℂ) * z.2) := by
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have he2 : Complex.exp (Complex.I * ((x - 1 / 2 : ℝ) : ℂ) * (s : ℂ)) *
        (Complex.exp (Complex.I * ((x - 1 / 2 : ℝ) : ℂ) * (t : ℂ)) *
          (-(3 / 4 : ℂ) * z.1 + (5 / 4 : ℂ) * z.2)) =
        Complex.exp (Complex.I * ((x - 1 / 2 : ℝ) : ℂ) * ((s + t : ℝ) : ℂ)) *
          (-(3 / 4 : ℂ) * z.1 + (5 / 4 : ℂ) * z.2) := by
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    ext
    · rw [he1, he2]
    · rw [he1, he2]

private lemma conj_exp_mul_exp (r : ℝ) :
    conj (Complex.exp ((r : ℂ) * Complex.I)) * Complex.exp ((r : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_conj]
  simp [← Complex.exp_add]

private lemma jumpMat_form_eq (t x : ℝ) (z w : ℂ × ℂ) :
    conj (jumpMat t x z).1 * (jumpMat t x w).1 - conj (jumpMat t x z).2 * (jumpMat t x w).2 =
      conj z.1 * w.1 - conj z.2 * w.2 := by
  by_cases hx : x ≤ 1 / 2
  · simp only [jumpMat, hx, ↓reduceIte, map_mul]
    have h1 : Complex.exp (-Complex.I * 100 * ((1 / 2 - x : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (((-(100 * (1 / 2 - x) * t) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have h2 : Complex.exp (-Complex.I * ((1 / 2 - x : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (((-((1 / 2 - x) * t) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [h1, h2]
    calc conj (Complex.exp (((-(100 * (1 / 2 - x) * t) : ℝ) : ℂ) * Complex.I)) * conj z.1 *
          (Complex.exp (((-(100 * (1 / 2 - x) * t) : ℝ) : ℂ) * Complex.I) * w.1) -
        conj (Complex.exp (((-((1 / 2 - x) * t) : ℝ) : ℂ) * Complex.I)) * conj z.2 *
          (Complex.exp (((-((1 / 2 - x) * t) : ℝ) : ℂ) * Complex.I) * w.2)
      = (conj (Complex.exp (((-(100 * (1 / 2 - x) * t) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((-(100 * (1 / 2 - x) * t) : ℝ) : ℂ) * Complex.I)) *
          (conj z.1 * w.1) -
        (conj (Complex.exp (((-((1 / 2 - x) * t) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((-((1 / 2 - x) * t) : ℝ) : ℂ) * Complex.I)) *
          (conj z.2 * w.2) := by ring
      _ = conj z.1 * w.1 - conj z.2 * w.2 := by
          rw [conj_exp_mul_exp, conj_exp_mul_exp, one_mul, one_mul]
  · simp only [jumpMat, hx, ↓reduceIte]
    have h1 : Complex.exp (Complex.I * 100 * ((x - 1 / 2 : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (((100 * (x - 1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have h2 : Complex.exp (Complex.I * ((x - 1 / 2 : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp ((((x - 1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [h1, h2]
    set e1 := Complex.exp (((100 * (x - 1 / 2) * t : ℝ) : ℂ) * Complex.I)
    set e2 := Complex.exp ((((x - 1 / 2) * t : ℝ) : ℂ) * Complex.I)
    have he1 : conj e1 * e1 = 1 := conj_exp_mul_exp _
    have he2 : conj e2 * e2 = 1 := conj_exp_mul_exp _
    have hS : ∀ v1 v2 v1' v2' : ℂ,
        conj ((5 / 4 : ℂ) * v1 + (3 / 4 : ℂ) * v2) * ((5 / 4 : ℂ) * v1' + (3 / 4 : ℂ) * v2') -
          conj ((3 / 4 : ℂ) * v1 + (5 / 4 : ℂ) * v2) * ((3 / 4 : ℂ) * v1' + (5 / 4 : ℂ) * v2') =
        conj v1 * v1' - conj v2 * v2' := by
      intro v1 v2 v1' v2'
      simp only [map_add, map_mul, map_div₀, map_ofNat]
      ring
    rw [hS]
    have hD : ∀ u1 u2 u1' u2' : ℂ,
        conj (e1 * u1) * (e1 * u1') - conj (e2 * u2) * (e2 * u2') =
          conj u1 * u1' - conj u2 * u2' := by
      intro u1 u2 u1' u2'
      calc conj (e1 * u1) * (e1 * u1') - conj (e2 * u2) * (e2 * u2')
          = (conj e1 * e1) * (conj u1 * u1') - (conj e2 * e2) * (conj u2 * u2') := by
              simp only [map_mul]; ring
        _ = conj u1 * u1' - conj u2 * u2' := by rw [he1, he2, one_mul, one_mul]
    rw [hD]
    simp only [map_sub, map_add, map_mul, map_neg, map_div₀, map_ofNat]
    ring

private lemma sMat_norm_sq_le (a b : ℂ) :
    ‖(5 / 4 : ℂ) * a + (3 / 4 : ℂ) * b‖ ^ 2 + ‖(3 / 4 : ℂ) * a + (5 / 4 : ℂ) * b‖ ^ 2 ≤
      4 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : ‖(5 / 4 : ℂ) * a + (3 / 4 : ℂ) * b‖ ≤ (5 / 4 : ℝ) * ‖a‖ + (3 / 4 : ℝ) * ‖b‖ := by
    calc ‖(5 / 4 : ℂ) * a + (3 / 4 : ℂ) * b‖
        ≤ ‖(5 / 4 : ℂ) * a‖ + ‖(3 / 4 : ℂ) * b‖ := norm_add_le _ _
      _ = (5 / 4 : ℝ) * ‖a‖ + (3 / 4 : ℝ) * ‖b‖ := by rw [norm_mul, norm_mul]; norm_num
  have h2 : ‖(3 / 4 : ℂ) * a + (5 / 4 : ℂ) * b‖ ≤ (3 / 4 : ℝ) * ‖a‖ + (5 / 4 : ℝ) * ‖b‖ := by
    calc ‖(3 / 4 : ℂ) * a + (5 / 4 : ℂ) * b‖
        ≤ ‖(3 / 4 : ℂ) * a‖ + ‖(5 / 4 : ℂ) * b‖ := norm_add_le _ _
      _ = (3 / 4 : ℝ) * ‖a‖ + (5 / 4 : ℝ) * ‖b‖ := by rw [norm_mul, norm_mul]; norm_num
  have hs1 : ‖(5 / 4 : ℂ) * a + (3 / 4 : ℂ) * b‖ ^ 2 ≤
      ((5 / 4 : ℝ) * ‖a‖ + (3 / 4 : ℝ) * ‖b‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by linarith [norm_nonneg a, norm_nonneg b])).mpr h1
  have hs2 : ‖(3 / 4 : ℂ) * a + (5 / 4 : ℂ) * b‖ ^ 2 ≤
      ((3 / 4 : ℝ) * ‖a‖ + (5 / 4 : ℝ) * ‖b‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by linarith [norm_nonneg a, norm_nonneg b])).mpr h2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma sMatInv_norm_sq_le (a b : ℂ) :
    ‖(5 / 4 : ℂ) * a - (3 / 4 : ℂ) * b‖ ^ 2 + ‖-(3 / 4 : ℂ) * a + (5 / 4 : ℂ) * b‖ ^ 2 ≤
      4 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : ‖(5 / 4 : ℂ) * a - (3 / 4 : ℂ) * b‖ ≤ (5 / 4 : ℝ) * ‖a‖ + (3 / 4 : ℝ) * ‖b‖ := by
    calc ‖(5 / 4 : ℂ) * a - (3 / 4 : ℂ) * b‖
        ≤ ‖(5 / 4 : ℂ) * a‖ + ‖(3 / 4 : ℂ) * b‖ := norm_sub_le _ _
      _ = (5 / 4 : ℝ) * ‖a‖ + (3 / 4 : ℝ) * ‖b‖ := by rw [norm_mul, norm_mul]; norm_num
  have h2 : ‖-(3 / 4 : ℂ) * a + (5 / 4 : ℂ) * b‖ ≤ (3 / 4 : ℝ) * ‖a‖ + (5 / 4 : ℝ) * ‖b‖ := by
    calc ‖-(3 / 4 : ℂ) * a + (5 / 4 : ℂ) * b‖
        ≤ ‖-(3 / 4 : ℂ) * a‖ + ‖(5 / 4 : ℂ) * b‖ := norm_add_le _ _
      _ = (3 / 4 : ℝ) * ‖a‖ + (5 / 4 : ℝ) * ‖b‖ := by rw [norm_mul, norm_mul, norm_neg]; norm_num
  have hs1 : ‖(5 / 4 : ℂ) * a - (3 / 4 : ℂ) * b‖ ^ 2 ≤
      ((5 / 4 : ℝ) * ‖a‖ + (3 / 4 : ℝ) * ‖b‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by linarith [norm_nonneg a, norm_nonneg b])).mpr h1
  have hs2 : ‖-(3 / 4 : ℂ) * a + (5 / 4 : ℂ) * b‖ ^ 2 ≤
      ((3 / 4 : ℝ) * ‖a‖ + (5 / 4 : ℝ) * ‖b‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by linarith [norm_nonneg a, norm_nonneg b])).mpr h2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma jumpMat_norm_sq_le (t x : ℝ) (z : ℂ × ℂ) :
    ‖(jumpMat t x z).1‖ ^ 2 + ‖(jumpMat t x z).2‖ ^ 2 ≤ 16 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
  by_cases hx : x ≤ 1 / 2
  · simp only [jumpMat, hx, ↓reduceIte]
    have h1 : Complex.exp (-Complex.I * 100 * ((1 / 2 - x : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (((-(100 * (1 / 2 - x) * t) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have h2 : Complex.exp (-Complex.I * ((1 / 2 - x : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (((-((1 / 2 - x) * t) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [h1, h2, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      one_mul, one_mul]
    nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  · simp only [jumpMat, hx, ↓reduceIte]
    have h1 : Complex.exp (Complex.I * 100 * ((x - 1 / 2 : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (((100 * (x - 1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have h2 : Complex.exp (Complex.I * ((x - 1 / 2 : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp ((((x - 1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [h1, h2]
    set u1 := (5 / 4 : ℂ) * z.1 - (3 / 4 : ℂ) * z.2
    set u2 := -(3 / 4 : ℂ) * z.1 + (5 / 4 : ℂ) * z.2
    set e1 := Complex.exp (((100 * (x - 1 / 2) * t : ℝ) : ℂ) * Complex.I)
    set e2 := Complex.exp ((((x - 1 / 2) * t : ℝ) : ℂ) * Complex.I)
    have hS := sMat_norm_sq_le (e1 * u1) (e2 * u2)
    have he1 : ‖e1 * u1‖ = ‖u1‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have he2 : ‖e2 * u2‖ = ‖u2‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [he1, he2] at hS
    have hbd := sMatInv_norm_sq_le z.1 z.2
    linarith

private def jumpGroupLM (t : ℝ) : JumpSpace →ₗ[ℂ] JumpSpace where
  toFun f :=
    (⟨fun p ↦ (jumpMat t p.1 (f.1 p, f.2 p)).1, (continuous_jumpMat t f).fst⟩,
     ⟨fun p ↦ (jumpMat t p.1 (f.1 p, f.2 p)).2, (continuous_jumpMat t f).snd⟩)
  map_add' f g := by
    ext p
    · exact congrArg Prod.fst (jumpMat_add t p.1 (f.1 p, f.2 p) (g.1 p, g.2 p))
    · exact congrArg Prod.snd (jumpMat_add t p.1 (f.1 p, f.2 p) (g.1 p, g.2 p))
  map_smul' c f := by
    ext p
    · exact congrArg Prod.fst (jumpMat_smul t p.1 c (f.1 p, f.2 p))
    · exact congrArg Prod.snd (jumpMat_smul t p.1 c (f.1 p, f.2 p))

/-- One-parameter `jumpForm`-unitary group on `JumpSpace` whose evolved symmetries `J_t` are
uniformly bounded (`‖J_t f‖_L ≤ 16 ‖f‖_L`), yet which admits no invariant fundamental
decomposition (`jumpGroup_no_invariant_decomp`). -/
def jumpGroup (t : ℝ) : JumpSpace ≃ₗ[ℂ] JumpSpace :=
  LinearEquiv.ofLinearMap (jumpGroupLM t) (jumpGroupLM (-t))
    (LinearMap.ext fun f ↦ Prod.ext
      (ContinuousMap.ext fun p ↦
        (congrArg Prod.fst (jumpMat_comp t (-t) p.1 (f.1 p, f.2 p))).trans
          (by rw [add_neg_cancel, jumpMat_zero]; rfl))
      (ContinuousMap.ext fun p ↦
        (congrArg Prod.snd (jumpMat_comp t (-t) p.1 (f.1 p, f.2 p))).trans
          (by rw [add_neg_cancel, jumpMat_zero]; rfl)))
    (LinearMap.ext fun f ↦ Prod.ext
      (ContinuousMap.ext fun p ↦
        (congrArg Prod.fst (jumpMat_comp (-t) t p.1 (f.1 p, f.2 p))).trans
          (by rw [neg_add_cancel, jumpMat_zero]; rfl))
      (ContinuousMap.ext fun p ↦
        (congrArg Prod.snd (jumpMat_comp (-t) t p.1 (f.1 p, f.2 p))).trans
          (by rw [neg_add_cancel, jumpMat_zero]; rfl)))

theorem jumpGroup_apply_left (t : ℝ) (f : JumpSpace) {p : Set.Icc (0 : ℝ) 1} (hp : p.1 ≤ 1 / 2) :
    (jumpGroup t f).1 p =
        Complex.exp (-Complex.I * 100 * ((1 / 2 - p.1 : ℝ) : ℂ) * (t : ℂ)) * f.1 p ∧
      (jumpGroup t f).2 p =
        Complex.exp (-Complex.I * ((1 / 2 - p.1 : ℝ) : ℂ) * (t : ℂ)) * f.2 p := by
  change (jumpMat t p.1 (f.1 p, f.2 p)).1 = _ ∧ (jumpMat t p.1 (f.1 p, f.2 p)).2 = _
  rw [jumpMat]; split_ifs
  · exact ⟨rfl, rfl⟩
  · contradiction

theorem jumpGroup_apply_right (t : ℝ) (f : JumpSpace) {p : Set.Icc (0 : ℝ) 1}
    (hp : ¬ p.1 ≤ 1 / 2) :
    let u1 : ℂ := (5 / 4 : ℂ) * f.1 p - (3 / 4 : ℂ) * f.2 p
    let u2 : ℂ := -(3 / 4 : ℂ) * f.1 p + (5 / 4 : ℂ) * f.2 p
    let v1 : ℂ := Complex.exp (Complex.I * 100 * ((p.1 - 1 / 2 : ℝ) : ℂ) * (t : ℂ)) * u1
    let v2 : ℂ := Complex.exp (Complex.I * ((p.1 - 1 / 2 : ℝ) : ℂ) * (t : ℂ)) * u2
    (jumpGroup t f).1 p = (5 / 4 : ℂ) * v1 + (3 / 4 : ℂ) * v2 ∧
      (jumpGroup t f).2 p = (3 / 4 : ℂ) * v1 + (5 / 4 : ℂ) * v2 := by
  change (jumpMat t p.1 (f.1 p, f.2 p)).1 = _ ∧ (jumpMat t p.1 (f.1 p, f.2 p)).2 = _
  rw [jumpMat]; split_ifs
  · contradiction
  · exact ⟨rfl, rfl⟩

theorem jumpGroup_zero : jumpGroup 0 = 1 := by
  ext f p
  · exact congrArg Prod.fst (jumpMat_zero p.1 (f.1 p, f.2 p))
  · exact congrArg Prod.snd (jumpMat_zero p.1 (f.1 p, f.2 p))

theorem jumpGroup_add (s t : ℝ) : jumpGroup (s + t) = jumpGroup s * jumpGroup t := by
  ext f p
  · exact (congrArg Prod.fst (jumpMat_comp s t p.1 (f.1 p, f.2 p))).symm
  · exact (congrArg Prod.snd (jumpMat_comp s t p.1 (f.1 p, f.2 p))).symm

theorem jumpGroup_isFormUnitary (t : ℝ) :
    IsFormUnitary jumpForm (jumpGroup t : JumpSpace →ₗ[ℂ] JumpSpace) := by
  rw [isFormUnitary_iff]
  refine ⟨(jumpGroup t).bijective, fun f g ↦ ?_⟩
  simp only [jumpForm_apply, LinearEquiv.coe_coe]
  have hi1 : IntervalIntegrable
      (fun x ↦ conj ((jumpGroup t f).1 (proj01 x)) * (jumpGroup t g).1 (proj01 x)) volume 0 1 :=
    ((((jumpGroup t f).1.continuous.comp continuous_proj01).star.mul
      ((jumpGroup t g).1.continuous.comp continuous_proj01))).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun x ↦ conj ((jumpGroup t f).2 (proj01 x)) * (jumpGroup t g).2 (proj01 x)) volume 0 1 :=
    ((((jumpGroup t f).2.continuous.comp continuous_proj01).star.mul
      ((jumpGroup t g).2.continuous.comp continuous_proj01))).intervalIntegrable 0 1
  have hj1 : IntervalIntegrable (fun x ↦ conj (f.1 (proj01 x)) * g.1 (proj01 x)) volume 0 1 :=
    ((f.1.continuous.comp continuous_proj01).star.mul
      (g.1.continuous.comp continuous_proj01)).intervalIntegrable 0 1
  have hj2 : IntervalIntegrable (fun x ↦ conj (f.2 (proj01 x)) * g.2 (proj01 x)) volume 0 1 :=
    ((f.2.continuous.comp continuous_proj01).star.mul
      (g.2.continuous.comp continuous_proj01)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_sub hj1 hj2]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  exact jumpMat_form_eq t (proj01 x).1 (f.1 (proj01 x), f.2 (proj01 x))
    (g.1 (proj01 x), g.2 (proj01 x))

theorem jumpGroup_decompNorm_le (t : ℝ) (f : JumpSpace) :
    jumpDecomp.decompNorm (jumpGroup t f) ≤ 4 * jumpDecomp.decompNorm f := by
  have hsq : jumpDecomp.decompNorm (jumpGroup t f) ^ 2 ≤ (4 * jumpDecomp.decompNorm f) ^ 2 := by
    rw [jumpDecomp_decompNorm_sq, mul_pow, jumpDecomp_decompNorm_sq]
    have hi1 : IntervalIntegrable (fun x ↦ ‖(jumpGroup t f).1 (proj01 x)‖ ^ 2) volume 0 1 :=
      (((jumpGroup t f).1.continuous.comp continuous_proj01).norm.pow 2).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun x ↦ ‖(jumpGroup t f).2 (proj01 x)‖ ^ 2) volume 0 1 :=
      (((jumpGroup t f).2.continuous.comp continuous_proj01).norm.pow 2).intervalIntegrable 0 1
    have hj1 : IntervalIntegrable (fun x ↦ ‖f.1 (proj01 x)‖ ^ 2) volume 0 1 :=
      ((f.1.continuous.comp continuous_proj01).norm.pow 2).intervalIntegrable 0 1
    have hj2 : IntervalIntegrable (fun x ↦ ‖f.2 (proj01 x)‖ ^ 2) volume 0 1 :=
      ((f.2.continuous.comp continuous_proj01).norm.pow 2).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_add hi1 hi2,
      show (4 : ℝ) ^ 2 * ((∫ x in (0 : ℝ)..1, ‖f.1 (proj01 x)‖ ^ 2) +
        (∫ x in (0 : ℝ)..1, ‖f.2 (proj01 x)‖ ^ 2)) =
        ∫ x in (0 : ℝ)..1, (16 * (‖f.1 (proj01 x)‖ ^ 2 + ‖f.2 (proj01 x)‖ ^ 2)) by
      rw [← intervalIntegral.integral_add hj1 hj2, ← intervalIntegral.integral_const_mul]
      norm_num]
    refine intervalIntegral.integral_mono_on zero_le_one (hi1.add hi2)
      ((hj1.add hj2).const_mul 16) fun x _ ↦ ?_
    exact jumpMat_norm_sq_le t (proj01 x).1 (f.1 (proj01 x), f.2 (proj01 x))
  exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (jumpDecomp.decompNorm_nonneg f))

/-- All evolved fundamental symmetries `J_t` of `jumpGroup` are uniformly bounded in
`(JumpSpace, ⟨·, ·⟩_L)` with constant `c = 16`. -/
theorem jumpGroup_evolvedSymm_uniform_bound (t : ℝ) (_ht : 0 < t) (f : JumpSpace) :
    jumpDecomp.decompNorm
        ((evolvedDecomp jumpDecomp jumpGroup jumpGroup_isFormUnitary t).toSymm f) ≤
      16 * jumpDecomp.decompNorm f := by
  have hneg : jumpGroup t (jumpGroup (-t) f) = f := by
    change (jumpGroup t * jumpGroup (-t)) f = f
    rw [← jumpGroup_add t (-t), add_neg_cancel, jumpGroup_zero]
    rfl
  have hjt : (evolvedDecomp jumpDecomp jumpGroup jumpGroup_isFormUnitary t).toSymm f =
      jumpGroup t (jumpDecomp.toSymm (jumpGroup (-t) f)) := by
    calc (evolvedDecomp jumpDecomp jumpGroup jumpGroup_isFormUnitary t).toSymm f
        = (evolvedDecomp jumpDecomp jumpGroup jumpGroup_isFormUnitary t).toSymm
            (jumpGroup t (jumpGroup (-t) f)) := by rw [hneg]
      _ = jumpGroup t (jumpDecomp.toSymm (jumpGroup (-t) f)) :=
          evolvedSymm_apply_map jumpDecomp jumpGroup jumpGroup_isFormUnitary t _
  rw [hjt]
  calc jumpDecomp.decompNorm (jumpGroup t (jumpDecomp.toSymm (jumpGroup (-t) f)))
      ≤ 4 * jumpDecomp.decompNorm (jumpDecomp.toSymm (jumpGroup (-t) f)) :=
        jumpGroup_decompNorm_le t _
    _ = 4 * jumpDecomp.decompNorm (jumpGroup (-t) f) := by
        rw [jumpDecomp.decompNorm_toSymm jumpForm_isSymm]
    _ ≤ 4 * (4 * jumpDecomp.decompNorm f) :=
        mul_le_mul_of_nonneg_left (jumpGroup_decompNorm_le (-t) f) (by norm_num)
    _ = 16 * jumpDecomp.decompNorm f := by ring

end JumpCounterexample

end Papers.arxiv_2411_04247

end
