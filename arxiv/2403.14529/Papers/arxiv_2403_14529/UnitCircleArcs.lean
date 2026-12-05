module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PolynomialHull.DegreeOne
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2403_14529.UnitCircleNearBoundary

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Section 4 (Part 3): Unit-Circle Arcs $A_\alpha$ and Chebyshev Extremality of $z^n$

Formalization of the unit-circle arc propositions and Chebyshev remark in Section 4 of Marko
Slapar, *"Polynomial convexity with degree bounds"* (`arXiv:2403.14529v1`, lines 585–591, 684):
* **Unit-circle arcs (`main.tex:585`)**:
  `unitCircleArc α = {z : ℂ | ‖z‖ = 1 ∧ -α ≤ z.arg ∧ z.arg ≤ α}`.
* **Non-$n$-convexity for $\alpha > \frac{n - 1}{n}\pi$ (`main.tex:585–588`)**:
  `not_isPolynomiallyConvexDeg₁_unitCircleArc`, covering $n = 1$ ($\alpha > 0$) and $n > 1$
  via either $0 \in \mathcal{P}_n(S^1)$ (when $\alpha \ge \pi$) or the reflected near-boundary
  family from `exists_nearBoundary_circlePts_mem_polyHullDeg₁` (when $\alpha < \pi$).
* **$2$-polynomial convexity for $\alpha < \pi / 4$ (`main.tex:590–591`)**:
  `isPolynomiallyConvexDeg₁_two_unitCircleArc`, handling the empty arc ($\alpha < 0$) and, for
  $\alpha \ge 0$, separating every interior sector point $r e^{i\phi}$ ($0 \le r < 1$,
  $|\phi| \le \alpha$) via $p(z) = z^2 - 2 e^{i\phi} z + e^{2i\phi}(a^2 + 1)$ for sufficiently
  large $a > 0$, while handling exterior/outside-sector points via real convexity
  (`polyHullDeg₁ 1 (unitCircleArc α)`).
* **Chebyshev extremality and uniqueness of $z^n$ (`main.tex:684`)**:
  `chebyshev_norm_ge_one_of_zero_mem_polyHullDeg₁`,
  `chebyshev_eq_X_pow_of_norm_le_one_of_zero_mem_polyHullDeg₁`,
  `chebyshev_X_pow_on_unitCircleArc` (for $\alpha > \frac{n}{n+1}\pi$ on $A_\alpha$), and
  `chebyshev_X_pow_of_subset_rotated_rootsOfUnity` (for any compact symmetric
  $A = \overline{A} \subset S^1$ containing $n + 1$ equally spaced points on $S^1$).

## Source correspondence

In `main.tex` (Section 4, `arXiv:2403.14529v1`):
* Proposition (`main.tex:585–588`):
  `Papers.arxiv_2403_14529.unitCircleArc`,
  `Papers.arxiv_2403_14529.not_isPolynomiallyConvexDeg₁_unitCircleArc`.
* Remark (`main.tex:590–591`):
  `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_two_unitCircleArc`.
* Remark (`main.tex:684`, Chebyshev optimality and uniqueness of $z^n$):
  `Papers.arxiv_2403_14529.chebyshev_norm_ge_one_of_zero_mem_polyHullDeg₁`,
  `Papers.arxiv_2403_14529.chebyshev_eq_X_pow_of_norm_le_one_of_zero_mem_polyHullDeg₁`,
  `Papers.arxiv_2403_14529.chebyshev_X_pow_on_unitCircleArc`,
  `Papers.arxiv_2403_14529.chebyshev_X_pow_of_subset_rotated_rootsOfUnity`.

## Formalization Notes

None (note minor local proof typos at `main.tex:587` writing $\alpha < 2\pi/n$ instead of the
complement gap $\pi - \alpha < \pi/n$ used in the proof of the $\alpha > \frac{n-1}{n}\pi$
proposition, and at `main.tex:590` writing $p(x) = z^2 - \dots$; see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2403_14529

open Complex Polynomial Set
open scoped Polynomial Real

/-! ### Section 4.4: Circular Arcs $A_\alpha$ on $S^1$ (`main.tex:585–591`) -/

/-- The closed circular arc $A_\alpha = \{z \in S^1 \mid -\alpha \le \arg z \le \alpha\}$
(`main.tex:585`). -/
@[expose] noncomputable def unitCircleArc (α : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ = 1 ∧ -α ≤ z.arg ∧ z.arg ≤ α}

theorem unitCircleArc_def (α : ℝ) :
    unitCircleArc α = {z : ℂ | ‖z‖ = 1 ∧ -α ≤ z.arg ∧ z.arg ≤ α} :=
  rfl

@[simp, grind =]
theorem mem_unitCircleArc_iff {α : ℝ} {z : ℂ} :
    z ∈ unitCircleArc α ↔ ‖z‖ = 1 ∧ -α ≤ z.arg ∧ z.arg ≤ α :=
  Iff.rfl

theorem unitCircleArc_subset_sphere (α : ℝ) : unitCircleArc α ⊆ Metric.sphere (0 : ℂ) 1 :=
  fun z hz ↦ by simpa [Metric.mem_sphere] using hz.1

theorem unitCircleArc_eq_sphere {α : ℝ} (hα : π ≤ α) :
    unitCircleArc α = Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp only [mem_unitCircleArc_iff, Metric.mem_sphere, dist_zero_right]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_, (Complex.arg_le_pi z).trans hα⟩⟩
  linarith [Complex.neg_pi_lt_arg z]

theorem unitCircleArc_symm_conj {α : ℝ} {z : ℂ} (hz : z ∈ unitCircleArc α) :
    starRingEnd ℂ z ∈ unitCircleArc α := by
  simp only [mem_unitCircleArc_iff, Complex.norm_conj, Complex.arg_conj] at hz ⊢
  refine ⟨hz.1, ?_, ?_⟩
  · split_ifs with hpi
    · linarith [Real.pi_pos, hz.2.1, hz.2.2]
    · linarith [hz.2.1, hz.2.2]
  · split_ifs with hpi
    · rw [← hpi]; exact hz.2.2
    · linarith [hz.2.1, hz.2.2]

theorem image_conj_unitCircleArc (α : ℝ) :
    starRingEnd ℂ '' unitCircleArc α = unitCircleArc α := by
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact unitCircleArc_symm_conj hw
  · intro hz
    exact ⟨starRingEnd ℂ z, unitCircleArc_symm_conj hz, Complex.conj_conj z⟩

theorem isClosed_unitCircleArc (α : ℝ) : IsClosed (unitCircleArc α) := by
  have heq : unitCircleArc α =
      if α < 0 then ∅ else
        (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * I)) '' Set.Icc (-min α π) (min α π) := by
    split_ifs with hneg
    · ext z
      simp only [mem_unitCircleArc_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, h1, h2⟩; linarith
    · ext z
      simp only [mem_unitCircleArc_iff, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨hnz, hlo, hhi⟩
        refine ⟨z.arg, ⟨?_, ?_⟩, ?_⟩
        · have h1 : -π ≤ z.arg := (Complex.neg_pi_lt_arg z).le
          rw [neg_le]
          exact le_min (neg_le.mp hlo) (neg_le.mp h1)
        · exact le_min hhi (Complex.arg_le_pi z)
        · conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
          rw [hnz, Complex.ofReal_one, one_mul]
      · rintro ⟨θ, ⟨hlo, hhi⟩, rfl⟩
        refine ⟨Complex.norm_exp_ofReal_mul_I θ, ?_, ?_⟩
        · by_cases hπ : θ = -π
          · subst hπ
            rw [show ((-π : ℝ) : ℂ) * I = -(π * I) by push_cast; ring, Complex.exp_neg,
              Complex.exp_pi_mul_I, inv_neg, inv_one, Complex.arg_neg_one]
            linarith [Real.pi_pos, min_le_left α π, hlo, hhi]
          · have hmem : θ ∈ Set.Ioc (-π) π :=
              ⟨lt_of_le_of_ne (by linarith [min_le_right α π]) (Ne.symm hπ),
                hhi.trans (min_le_right α π)⟩
            rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hmem]
            exact (neg_le_neg (min_le_left α π)).trans hlo
        · by_cases hπ : θ = -π
          · subst hπ
            rw [show ((-π : ℝ) : ℂ) * I = -(π * I) by push_cast; ring, Complex.exp_neg,
              Complex.exp_pi_mul_I, inv_neg, inv_one, Complex.arg_neg_one]
            linarith [min_le_left α π, hlo]
          · have hmem : θ ∈ Set.Ioc (-π) π :=
              ⟨lt_of_le_of_ne (by linarith [min_le_right α π]) (Ne.symm hπ),
                hhi.trans (min_le_right α π)⟩
            rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hmem]
            exact hhi.trans (min_le_left α π)
  rw [heq]
  split_ifs
  · exact isClosed_empty
  · refine (isCompact_Icc.image ?_).isClosed
    exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

theorem isCompact_unitCircleArc (α : ℝ) : IsCompact (unitCircleArc α) :=
  (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset (isClosed_unitCircleArc α)
    (unitCircleArc_subset_sphere α)

theorem exp_mem_unitCircleArc_iff {α θ : ℝ} (hθ : θ ∈ Set.Ioc (-π) π) :
    Complex.exp ((θ : ℂ) * I) ∈ unitCircleArc α ↔ -α ≤ θ ∧ θ ≤ α := by
  rw [mem_unitCircleArc_iff, Complex.norm_exp_ofReal_mul_I, Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I hθ]
  simp

private lemma neg_exp_mem_unitCircleArc_of_mem {α : ℝ} (_hα : 0 ≤ α) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (π - α) (π + α)) (hαπ : α < π) :
    -Complex.exp ((θ : ℂ) * I) ∈ unitCircleArc α := by
  have hneg : -Complex.exp ((θ : ℂ) * I) = Complex.exp (((θ - π : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  have hdiff : θ - π ∈ Set.Ioc (-π) π := by
    constructor <;> linarith [hθ.1, hθ.2, _hα, hαπ]
  rw [hneg, exp_mem_unitCircleArc_iff hdiff]
  constructor <;> linarith [hθ.1, hθ.2]

/-- **Proposition** (`main.tex:585–588`): for $n \ge 1$, if $\alpha > \frac{n - 1}{n}\pi$, then the
circular arc $A_\alpha = \{z \in S^1 \mid -\alpha \le \arg z \le \alpha\}$ is **not**
$n$-polynomially convex. -/
theorem not_isPolynomiallyConvexDeg₁_unitCircleArc {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : (n - 1 : ℝ) * π / (n : ℝ) < α) :
    ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) (unitCircleArc α) := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · have hα_pos : 0 < α := by simpa using hα
    let θ := min α (π / 2)
    have hθ_pos : 0 < θ := lt_min hα_pos (half_pos Real.pi_pos)
    have hθ_le : θ ≤ α := min_le_left _ _
    have hθ_pi2 : θ ≤ π / 2 := min_le_right _ _
    have hp : Complex.exp ((θ : ℂ) * I) ∈ unitCircleArc α :=
      (exp_mem_unitCircleArc_iff ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).mpr
        ⟨by linarith, hθ_le⟩
    have hm : Complex.exp (((-θ : ℝ) : ℂ) * I) ∈ unitCircleArc α :=
      (exp_mem_unitCircleArc_iff ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).mpr
        ⟨by linarith, by linarith⟩
    let w : ℂ := ((Real.cos θ : ℝ) : ℂ)
    have hw_mid : w = ((1 / 2 : ℝ) • Complex.exp ((θ : ℂ) * I) +
        (1 / 2 : ℝ) • Complex.exp (((-θ : ℝ) : ℂ) * I)) := by
      have hre1 : (Complex.exp ((θ : ℂ) * I)).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
      have him1 : (Complex.exp ((θ : ℂ) * I)).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
      have hre2 : (Complex.exp (((-θ : ℝ) : ℂ) * I)).re = Real.cos (-θ) :=
        Complex.exp_ofReal_mul_I_re (-θ)
      have him2 : (Complex.exp (((-θ : ℝ) : ℂ) * I)).im = Real.sin (-θ) :=
        Complex.exp_ofReal_mul_I_im (-θ)
      apply Complex.ext
      · simp only [w, Complex.ofReal_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_im, zero_mul, sub_zero, hre1, hre2, Real.cos_neg]
        ring
      · simp only [w, Complex.ofReal_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, zero_mul, add_zero, him1, him2, Real.sin_neg]
        ring
    have hw_hull : w ∈ polyHullDeg₁ ((1 : ℕ) : ℕ∞) (unitCircleArc α) := by
      rw [show ((1 : ℕ) : ℕ∞) = 1 from rfl,
        polyHullDeg₁_one_eq_convexHull (isCompact_unitCircleArc α), hw_mid]
      exact (convex_convexHull ℝ (unitCircleArc α))
        (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hm)
        (by norm_num) (by norm_num) (by norm_num)
    have hw_norm : ‖w‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_pi2⟩)]
      exact (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ hθ_pos).trans_eq Real.cos_zero
    intro hconv
    have h1 := (hconv hw_hull).1
    linarith
  · by_cases hpi : π ≤ α
    · rw [unitCircleArc_eq_sphere hpi]
      intro hconv
      have h0 := hconv (polyHullDeg₁_sphere_mem_zero (n : ℕ∞))
      simp only [Metric.mem_sphere, dist_zero_left, norm_zero] at h0
      norm_num at h0
    · have hαπ : α < π := lt_of_not_ge hpi
      have hα_pos : 0 ≤ α := by
        have h1 : (0 : ℝ) ≤ (n - 1 : ℝ) * π / (n : ℝ) := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          positivity
        exact h1.trans hα.le
      have hn_pos : (0 : ℝ) < n := by positivity
      have hgap_lt : π - α < π / (n : ℝ) := by
        have h1 : ((n : ℝ) - 1) * π / (n : ℝ) = π - π / (n : ℝ) := by field_simp [hn_pos.ne']
        linarith
      let t := (π - α + π / (n : ℝ)) / 2
      have ht0 : 0 < t := by dsimp [t]; linarith [Real.pi_pos]
      have htn : t < π / (n : ℝ) := by dsimp [t]; linarith
      have ht_gt : π - α < t := by dsimp [t]; linarith
      obtain ⟨φ, hmono, hφ0, hφn, _, _, hr_ioo, _, _, hr_hull, _⟩ :=
        exists_nearBoundary_circlePts_mem_polyHullDeg₁ hn1 ht0 htn
      let r : ℝ := Real.cos (((n : ℝ) + 1) / 2 * t) / Real.cos (((n : ℝ) - 1) / 2 * t)
      have hsub : (fun w ↦ -w) '' Set.range (circlePts φ) ⊆ unitCircleArc α := by
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        rw [circlePts_apply]
        have hlo : π - α ≤ φ k := by
          have hle : φ 0 ≤ φ k := hmono.monotone (Fin.zero_le k)
          rw [hφ0] at hle
          exact ht_gt.le.trans hle
        have hhi : φ k ≤ π + α := by
          have hle : φ k ≤ φ (Fin.last n) := hmono.monotone (Fin.le_last k)
          rw [hφn] at hle
          linarith
        exact neg_exp_mem_unitCircleArc_of_mem hα_pos ⟨hlo, hhi⟩ hαπ
      have hneg_hull : (-(r : ℂ)) ∈ polyHullDeg₁ (n : ℕ∞) (unitCircleArc α) := by
        refine polyHullDeg₁_mono (n : ℕ∞) hsub ?_
        have haff := (mem_polyHullDeg₁_image_affine (d := (n : ℕ∞)) (K := Set.range (circlePts φ))
          (a := (-1 : ℂ)) (b := 0) (by norm_num) (z := (r : ℂ))).mpr hr_hull
        simpa using haff
      intro hconv
      have h1 := (hconv hneg_hull).1
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at h1
      have h_abs : |r| < 1 := abs_lt.mpr hr_ioo
      linarith

private lemma quad_arc_bound {α φ r a : ℝ} (hα : 0 ≤ α) (hα4 : α < π / 4)
    (hφ : |φ| ≤ α) (_hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha : (Real.cos (2 * α))⁻¹ ≤ a ^ 2) :
    ∀ θ ∈ Set.Icc (-α) α,
      ‖(Complex.exp ((θ : ℂ) * I)) ^ 2 -
          2 * Complex.exp ((φ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) +
          Complex.exp ((2 * φ : ℂ) * I) * (((a ^ 2 + 1 : ℝ) : ℂ))‖ ^ 2 <
        ‖(↑r * Complex.exp ((φ : ℂ) * I)) ^ 2 -
          2 * Complex.exp ((φ : ℂ) * I) * (↑r * Complex.exp ((φ : ℂ) * I)) +
          Complex.exp ((2 * φ : ℂ) * I) * (((a ^ 2 + 1 : ℝ) : ℂ))‖ ^ 2 := by
  intro θ hθ
  set u := θ - φ
  have h2α_lt : 2 * α < π / 2 := by linarith
  have h2α_nn : 0 ≤ 2 * α := by linarith
  have hcos2α_pos : 0 < Real.cos (2 * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2α_lt⟩
  have hu_le : |u| ≤ 2 * α := by
    have hθa : |θ| ≤ α := abs_le.mpr ⟨hθ.1, hθ.2⟩
    simpa [u] using (abs_sub θ φ).trans (by linarith)
  have hcos_u : Real.cos (2 * α) ≤ Real.cos u := by
    rw [← Real.cos_abs u]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg u, hu_le.trans (h2α_lt.le.trans (by linarith [Real.pi_pos]))⟩
      ⟨h2α_nn, h2α_lt.le.trans (by linarith [Real.pi_pos])⟩
      hu_le
  have hrot_lhs : Complex.exp ((θ : ℂ) * I) ^ 2 -
      2 * Complex.exp ((φ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) +
      Complex.exp ((2 * φ : ℂ) * I) * (((a ^ 2 + 1 : ℝ) : ℂ)) =
      Complex.exp (((2 * φ : ℝ) : ℂ) * I) *
        (Complex.exp (((2 * u : ℝ) : ℂ) * I) - 2 * Complex.exp ((u : ℂ) * I) +
          (((a ^ 2 + 1 : ℝ) : ℂ))) := by
    have he1 : Complex.exp ((θ : ℂ) * I) ^ 2 =
        Complex.exp (((2 * φ : ℝ) : ℂ) * I) * Complex.exp (((2 * u : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; simp only [u]; push_cast; ring
    have he2 : 2 * Complex.exp ((φ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) =
        Complex.exp (((2 * φ : ℝ) : ℂ) * I) * (2 * Complex.exp ((u : ℂ) * I)) := by
      have h1 : Complex.exp ((φ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) =
          Complex.exp (((2 * φ : ℝ) : ℂ) * I) * Complex.exp ((u : ℂ) * I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; simp only [u]; push_cast; ring
      calc (2 : ℂ) * Complex.exp ((φ : ℂ) * I) * Complex.exp ((θ : ℂ) * I)
          = 2 * (Complex.exp ((φ : ℂ) * I) * Complex.exp ((θ : ℂ) * I)) := by ring
        _ = Complex.exp (((2 * φ : ℝ) : ℂ) * I) * (2 * Complex.exp ((u : ℂ) * I)) := by
            rw [h1]; ring
    have he3 : Complex.exp ((2 * φ : ℂ) * I) = Complex.exp (((2 * φ : ℝ) : ℂ) * I) := by
      push_cast; rfl
    rw [he1, he2, he3]; ring
  have hrot_rhs : (↑r * Complex.exp ((φ : ℂ) * I)) ^ 2 -
      2 * Complex.exp ((φ : ℂ) * I) * (↑r * Complex.exp ((φ : ℂ) * I)) +
      Complex.exp ((2 * φ : ℂ) * I) * (((a ^ 2 + 1 : ℝ) : ℂ)) =
      Complex.exp (((2 * φ : ℝ) : ℂ) * I) * (((r ^ 2 - 2 * r + (a ^ 2 + 1) : ℝ) : ℂ)) := by
    have he1 : (↑r * Complex.exp ((φ : ℂ) * I)) ^ 2 =
        (r : ℂ) ^ 2 * Complex.exp (((2 * φ : ℝ) : ℂ) * I) := by
      rw [mul_pow, ← Complex.exp_nat_mul]; congr 1; congr 1; push_cast; ring
    have he2 : 2 * Complex.exp ((φ : ℂ) * I) * (↑r * Complex.exp ((φ : ℂ) * I)) =
        2 * (r : ℂ) * Complex.exp (((2 * φ : ℝ) : ℂ) * I) := by
      rw [show (2 : ℂ) * Complex.exp ((φ : ℂ) * I) * (↑r * Complex.exp ((φ : ℂ) * I)) =
          2 * (r : ℂ) * (Complex.exp ((φ : ℂ) * I) * Complex.exp ((φ : ℂ) * I)) by ring,
        ← Complex.exp_add]
      congr 1; congr 1; push_cast; ring
    have he3 : Complex.exp ((2 * φ : ℂ) * I) = Complex.exp (((2 * φ : ℝ) : ℂ) * I) := by
      push_cast; rfl
    rw [he1, he2, he3]; push_cast; ring
  have hn_lhs : ‖Complex.exp ((θ : ℂ) * I) ^ 2 -
      2 * Complex.exp ((φ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) +
      Complex.exp ((2 * φ : ℂ) * I) * (((a ^ 2 + 1 : ℝ) : ℂ))‖ ^ 2 =
      ((Real.cos (2 * u) - 2 * Real.cos u + a ^ 2 + 1) ^ 2 +
        (Real.sin (2 * u) - 2 * Real.sin u) ^ 2) := by
    rw [hrot_lhs, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, ← sq, ← sq]
    have hre : (Complex.exp (((2 * u : ℝ) : ℂ) * I) - 2 * Complex.exp ((u : ℂ) * I) +
        (((a ^ 2 + 1 : ℝ) : ℂ))).re = Real.cos (2 * u) - 2 * Real.cos u + a ^ 2 + 1 := by
      have h2re : ((2 : ℂ) * Complex.exp ((u : ℂ) * I)).re = 2 * Real.cos u := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul,
          Complex.exp_ofReal_mul_I_re]
      rw [Complex.add_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re, h2re, Complex.ofReal_re]
      ring
    have him : (Complex.exp (((2 * u : ℝ) : ℂ) * I) - 2 * Complex.exp ((u : ℂ) * I) +
        (((a ^ 2 + 1 : ℝ) : ℂ))).im = Real.sin (2 * u) - 2 * Real.sin u := by
      have h2im : ((2 : ℂ) * Complex.exp ((u : ℂ) * I)).im = 2 * Real.sin u := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.im_ofReal_mul,
          Complex.exp_ofReal_mul_I_im]
      rw [Complex.add_im, Complex.sub_im, Complex.exp_ofReal_mul_I_im, h2im, Complex.ofReal_im,
        add_zero]
    rw [hre, him]
  have hn_rhs : ‖(↑r * Complex.exp ((φ : ℂ) * I)) ^ 2 -
      2 * Complex.exp ((φ : ℂ) * I) * (↑r * Complex.exp ((φ : ℂ) * I)) +
      Complex.exp ((2 * φ : ℂ) * I) * (((a ^ 2 + 1 : ℝ) : ℂ))‖ ^ 2 =
      (a ^ 2 + 1 + r ^ 2 - 2 * r) ^ 2 := by
    rw [hrot_rhs, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    ring_nf
  rw [hn_lhs, hn_rhs]
  have hcos_2u : Real.cos (2 * u) = 2 * Real.cos u ^ 2 - 1 := Real.cos_two_mul u
  have hsin_2u : Real.sin (2 * u) = 2 * Real.sin u * Real.cos u := Real.sin_two_mul u
  have htrig : (Real.cos (2 * u) - 2 * Real.cos u + a ^ 2 + 1) ^ 2 +
      (Real.sin (2 * u) - 2 * Real.sin u) ^ 2 =
      (a ^ 2) ^ 2 - 4 * a ^ 2 * Real.cos u * (1 - Real.cos u) + 4 * (1 - Real.cos u) ^ 2 := by
    rw [hcos_2u, hsin_2u]
    have hsc := Real.sin_sq_add_cos_sq u
    linear_combination 4 * (Real.cos u - 1) ^ 2 * hsc
  rw [htrig]
  have h_1_sub : 0 ≤ 1 - Real.cos u := sub_nonneg.mpr (Real.cos_le_one u)
  have hcos_a : 1 - Real.cos u ≤ a ^ 2 * Real.cos u := by
    have h1 : 1 ≤ a ^ 2 * Real.cos (2 * α) := by
      rwa [← inv_le_iff_one_le_mul₀ hcos2α_pos]
    have h2 : 1 ≤ a ^ 2 * Real.cos u := h1.trans (mul_le_mul_of_nonneg_left hcos_u (sq_nonneg a))
    linarith [Real.cos_le_one u]
  have hcomb : 0 ≤ 4 * (1 - Real.cos u) * (a ^ 2 * Real.cos u - (1 - Real.cos u)) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hcos_a)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have ha_pos : 0 < a ^ 2 := lt_of_lt_of_le (inv_pos.mpr hcos2α_pos) ha
  have hpos_r : 0 < 2 * a ^ 2 * (1 - r) ^ 2 + (1 - r) ^ 4 := by positivity
  linarith

/-- **Remark** (`main.tex:590–591`): for every $\alpha < \pi / 4$, the circular arc
$A_\alpha = \{z \in S^1 \mid -\alpha \le \arg z \le \alpha\}$ is $2$-polynomially convex
($A_\alpha = \emptyset$ when $\alpha < 0$). -/
theorem isPolynomiallyConvexDeg₁_two_unitCircleArc {α : ℝ} (hα4 : α < π / 4) :
    IsPolynomiallyConvexDeg₁ (2 : ℕ∞) (unitCircleArc α) := by
  by_cases hα_neg : α < 0
  · have h_empty : unitCircleArc α = ∅ := by
      ext z
      simp only [mem_unitCircleArc_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, h1, h2⟩
      linarith
    rw [h_empty]
    intro w hw
    have hle := mem_polyHullDeg₁_iff.mp hw (1 : ℂ[X]) (by simp) (-1) (by simp)
    simp only [eval_one, norm_one] at hle
    linarith
  have hα : 0 ≤ α := not_lt.mp hα_neg
  intro w hw_hull
  by_contra hw_not
  have hcomp := isCompact_unitCircleArc α
  have hw_conv : w ∈ convexHull ℝ (unitCircleArc α) := by
    rw [← polyHullDeg₁_one_eq_convexHull hcomp]
    exact polyHullDeg₁_anti (by norm_num : (1 : ℕ∞) ≤ (2 : ℕ∞)) _ hw_hull
  have hsub_disk : convexHull ℝ (unitCircleArc α) ⊆ Metric.closedBall (0 : ℂ) 1 :=
    convexHull_min (fun z hz ↦ by simpa [Metric.mem_closedBall] using hz.1.le)
      (convex_closedBall (0 : ℂ) 1)
  have hw_ball : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hsub_disk hw_conv
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hz_re_ge : ∀ z ∈ unitCircleArc α, Real.cos α ≤ z.re := fun z hz ↦ by
    rw [← Complex.norm_mul_cos_arg z, hz.1, one_mul, ← Real.cos_abs z.arg]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg z.arg, (abs_le.mpr ⟨hz.2.1, hz.2.2⟩).trans
        (hα4.trans (by linarith [Real.pi_pos])).le⟩
      ⟨hα, (hα4.trans (by linarith [Real.pi_pos])).le⟩
      (abs_le.mpr ⟨hz.2.1, hz.2.2⟩)
  have hw_re_ge : Real.cos α ≤ w.re := by
    have hconv_S : Convex ℝ {z : ℂ | Real.cos α ≤ z.re} := fun x hx y hy a b ha hb _ ↦ by
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
      nlinarith
    exact convexHull_min (s := unitCircleArc α) (fun z hz ↦ hz_re_ge z hz) hconv_S hw_conv
  have hw_re_pos : 0 < w.re := lt_of_lt_of_le hcos_pos hw_re_ge
  have hw_ne0 : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re_pos; exact hw_re_pos.false
  have hw_lt1 : ‖w‖ < 1 := by
    refine lt_of_le_of_ne hw_ball fun h1 ↦ ?_
    have hcos_le : Real.cos α ≤ Real.cos w.arg := by
      rwa [← Complex.norm_mul_cos_arg w, h1, one_mul] at hw_re_ge
    have harg_le : |w.arg| ≤ α := by
      by_contra hnot
      have hlt_abs : α < |w.arg| := lt_of_not_ge hnot
      have hlt_cos := Real.strictAntiOn_cos
        ⟨hα, (hα4.trans (by linarith [Real.pi_pos])).le⟩
        ⟨abs_nonneg _, Complex.abs_arg_le_pi w⟩ hlt_abs
      rw [Real.cos_abs] at hlt_cos
      linarith
    exact hw_not ⟨h1, (abs_le.mp harg_le).1, (abs_le.mp harg_le).2⟩
  have htan_sub : ∀ z ∈ unitCircleArc α, |z.im| ≤ Real.tan α * z.re := fun z hz ↦ by
    have hz_re := hz_re_ge z hz
    have hsin_le : |Real.sin z.arg| ≤ Real.sin α := by
      have hsub : |z.arg| ≤ α := abs_le.mpr ⟨hz.2.1, hz.2.2⟩
      have hlo_arg : -(π / 2) ≤ z.arg := by linarith [(abs_le.mp hsub).1]
      have hhi_arg : z.arg ≤ π / 2 := by linarith [(abs_le.mp hsub).2]
      have hle1 : Real.sin z.arg ≤ Real.sin α :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨hlo_arg, hhi_arg⟩ ⟨by linarith [Real.pi_pos], by linarith⟩
          (le_trans (le_abs_self _) hsub)
      have hle2 : -Real.sin α ≤ Real.sin z.arg := by
        rw [← Real.sin_neg]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨hlo_arg, hhi_arg⟩
          (by linarith [(abs_le.mp hsub).1])
      exact abs_le.mpr ⟨hle2, hle1⟩
    rw [← Complex.norm_mul_sin_arg z, ← Complex.norm_mul_cos_arg z, hz.1, one_mul, one_mul]
    have hcos_z : Real.cos α ≤ Real.cos z.arg := by
      rw [← Complex.norm_mul_cos_arg z, hz.1, one_mul] at hz_re
      exact hz_re
    rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, le_div_iff₀ hcos_pos]
    calc |Real.sin z.arg| * Real.cos α ≤ Real.sin α * Real.cos α :=
          mul_le_mul_of_nonneg_right hsin_le hcos_pos.le
      _ ≤ Real.sin α * Real.cos z.arg :=
          mul_le_mul_of_nonneg_left hcos_z (Real.sin_nonneg_of_nonneg_of_le_pi hα (by linarith))
  have hconv_cone : Convex ℝ {z : ℂ | |z.im| ≤ Real.tan α * z.re} := fun x hx y hy a b ha hb _ ↦ by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
    rw [him, hre]
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (Real.tan α * x.re) + b * (Real.tan α * y.re) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = Real.tan α * (a * x.re + b * y.re) := by ring
  have hw_cone : |w.im| ≤ Real.tan α * w.re :=
    convexHull_min (s := unitCircleArc α) (fun z hz ↦ htan_sub z hz) hconv_cone hw_conv
  have hw_arg_le : |w.arg| ≤ α := by
    have hw_tan_le : Real.tan |w.arg| ≤ Real.tan α := by
      have hdiv_le : |w.im| / w.re ≤ Real.tan α := (div_le_iff₀ hw_re_pos).mpr hw_cone
      have hsin_eq : Real.sin w.arg = w.im / ‖w‖ := Complex.sin_arg w
      have hcos_eq : Real.cos w.arg = w.re / ‖w‖ := Complex.cos_arg hw_ne0
      have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne0
      by_cases h0 : 0 ≤ w.arg
      · rw [abs_of_nonneg h0, Real.tan_eq_sin_div_cos, hsin_eq, hcos_eq]
        have him_nn : 0 ≤ w.im := Complex.arg_nonneg_iff.mp h0
        have hquo : w.im / ‖w‖ / (w.re / ‖w‖) = |w.im| / w.re := by
          rw [abs_of_nonneg him_nn]; field_simp [hw_norm_pos.ne', hw_re_pos.ne']
        rwa [hquo]
      · have hneg := lt_of_not_ge h0
        rw [abs_of_neg hneg, Real.tan_neg, Real.tan_eq_sin_div_cos, hsin_eq, hcos_eq]
        have him_neg : w.im < 0 := Complex.arg_neg_iff.mp hneg
        have hquo : -(w.im / ‖w‖ / (w.re / ‖w‖)) = |w.im| / w.re := by
          rw [abs_of_neg him_neg]; field_simp [hw_norm_pos.ne', hw_re_pos.ne']
        rwa [hquo]
    have hw_arg_lt : |w.arg| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)
    by_contra hnot
    have hlt : α < |w.arg| := lt_of_not_ge hnot
    have htan_lt := Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos, abs_nonneg w.arg], hw_arg_lt⟩ hlt
    linarith
  set φ := w.arg
  set r := ‖w‖
  have hw_polar : w = (r : ℂ) * Complex.exp ((φ : ℂ) * I) :=
    (Complex.norm_mul_exp_arg_mul_I w).symm
  have h2α_lt : 2 * α < π / 2 := by linarith
  have hcos2α_pos : 0 < Real.cos (2 * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2α_lt⟩
  let a : ℝ := Real.sqrt (Real.cos (2 * α))⁻¹
  have ha_sq : a ^ 2 = (Real.cos (2 * α))⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hcos2α_pos.le)
  let eφ := Complex.exp ((φ : ℂ) * I)
  let P : ℂ[X] := X ^ 2 - C (2 * eφ) * X + C (eφ ^ 2 * ((a ^ 2 + 1 : ℝ) : ℂ))
  have hP_deg : (P.natDegree : ℕ∞) ≤ (2 : ℕ∞) := by
    refine Nat.cast_le.mpr ?_
    have hc1 : (X ^ 2 - C (2 * eφ) * X : ℂ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hc2 : (C (eφ ^ 2 * ((a ^ 2 + 1 : ℝ) : ℂ)) : ℂ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_C _).le.trans (by omega)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hc1 hc2)
  have hP_eval : ∀ z : ℂ, P.eval z =
      z ^ 2 - 2 * Complex.exp ((φ : ℂ) * I) * z +
        Complex.exp ((2 * φ : ℂ) * I) * (((a ^ 2 + 1 : ℝ) : ℂ)) := fun z ↦ by
    simp only [P, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
    have he2 : eφ ^ 2 = Complex.exp ((2 * φ : ℂ) * I) := by
      dsimp only [eφ]
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [he2]
  have hbd_sq : ∀ z ∈ unitCircleArc α, ‖P.eval z‖ ^ 2 < ‖P.eval w‖ ^ 2 := fun z hz ↦ by
    have hz_eq : z = Complex.exp ((z.arg : ℂ) * I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [hz.1, Complex.ofReal_one, one_mul]
    rw [hP_eval z, hP_eval w, hz_eq, hw_polar]
    exact quad_arc_bound hα hα4 hw_arg_le (norm_nonneg w) hw_lt1 ha_sq.ge
      z.arg ⟨hz.2.1, hz.2.2⟩
  have hne_arc : (unitCircleArc α).Nonempty := ⟨1, by simp [unitCircleArc_def, hα]⟩
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖P.eval z‖) (unitCircleArc α) :=
    (Polynomial.continuous P).norm.continuousOn
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hcomp.exists_isMaxOn hne_arc hcont
  have hle_arc : ∀ z ∈ unitCircleArc α, ‖P.eval z‖ ≤ ‖P.eval z₀‖ := fun z hz ↦ hz₀_max hz
  have hPw_le := mem_polyHullDeg₁_iff.mp hw_hull P hP_deg ‖P.eval z₀‖ hle_arc
  have hlt := hbd_sq z₀ hz₀_mem
  have hz₀_lt_w : ‖P.eval z₀‖ < ‖P.eval w‖ := by
    nlinarith [norm_nonneg (P.eval z₀), norm_nonneg (P.eval w)]
  linarith

/-! ### Section 4.5: Chebyshev Extremality and Uniqueness of $z^n$ (`main.tex:684`) -/

private lemma eval_reflect_one_unitCircle {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(p.reflect n).eval z‖ = ‖p.eval z⁻¹‖ := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz_ne)
  have h' := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ n p hp
  have hinv' : (⅟(z⁻¹)) = z := by rw [invOf_eq_inv, inv_inv]
  have hev' : (p.reflect n).eval z * (z⁻¹) ^ n = p.eval z⁻¹ := by
    simpa [Polynomial.eval₂_id, hinv'] using h'
  rw [← hev', norm_mul, norm_pow, norm_inv, hz, inv_one, one_pow, mul_one]

/-- **Chebyshev lower bound** (`main.tex:684`): if $A \subseteq S^1$ satisfies
$\overline{A} = A$ (`starRingEnd ℂ '' A = A`) and $0 \in \mathcal{P}_n(A)$, then every monic
polynomial $q \in \mathbb{C}[X]$ of degree $n$ satisfies $\sup_{z \in A} |q(z)| \ge 1$
(if $|q(z)| \le M$ on $A$, then $1 \le M$). -/
theorem chebyshev_norm_ge_one_of_zero_mem_polyHullDeg₁ {n : ℕ} {A : Set ℂ}
    (hA_sphere : A ⊆ Metric.sphere (0 : ℂ) 1)
    (hA_conj : starRingEnd ℂ '' A = A)
    (h0 : (0 : ℂ) ∈ polyHullDeg₁ (n : ℕ∞) A)
    {q : ℂ[X]} (hq_monic : q.Monic) (hq_deg : q.natDegree = n)
    {M : ℝ} (hq_bd : ∀ z ∈ A, ‖q.eval z‖ ≤ M) :
    1 ≤ M := by
  let p : ℂ[X] := q.reflect n
  have hp_deg : (p.natDegree : ℕ∞) ≤ (n : ℕ∞) := by
    refine Nat.cast_le.mpr ?_
    exact (Polynomial.natDegree_reflect_le).trans (by rw [hq_deg, max_self])
  have hp0 : p.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero,
      ← hq_deg]
    exact hq_monic.leadingCoeff
  have hp_bd : ∀ z ∈ A, ‖p.eval z‖ ≤ M := fun z hz ↦ by
    have hz_norm : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hA_sphere hz
    have hz_inv : z⁻¹ = starRingEnd ℂ z := by
      have hz_nsq : Complex.normSq z = 1 := by
        rw [Complex.normSq_eq_norm_sq, hz_norm, one_pow]
      rw [Complex.inv_def, hz_nsq]
      simp
    have hinv_mem : z⁻¹ ∈ A := by
      rw [hz_inv, ← hA_conj]
      exact ⟨z, hz, rfl⟩
    rw [eval_reflect_one_unitCircle hq_deg.le hz_norm]
    exact hq_bd z⁻¹ hinv_mem
  have h0_le := mem_polyHullDeg₁_iff.mp h0 p hp_deg M hp_bd
  simpa [hp0] using h0_le

private lemma norm_one_add_half_sq_le {v : ℂ} (h1v : ‖1 + v‖ ≤ 1) :
    ‖1 + (1 / 2 : ℂ) * v‖ ^ 2 ≤ 1 - (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
  have hsq : ‖1 + v‖ ^ 2 ≤ 1 := by
    calc ‖1 + v‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg (1 + v)]) h1v
      _ = 1 := one_pow 2
  have hid : ‖1 + (1 / 2 : ℂ) * v‖ ^ 2 =
      1 / 2 + 1 / 2 * ‖1 + v‖ ^ 2 - (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, one_div, zero_add]
    norm_num; ring
  linarith

/-- **Chebyshev uniqueness of $z^n$** (`main.tex:684`): let $A \subseteq S^1$ be compact with
$\overline{A} = A$ and $0 \in \mathcal{P}_n(A)$. Any monic degree-$n$ polynomial
$q \in \mathbb{C}[X]$ satisfying $|q(z)| \le 1$ on $A$ equals $X^n$. -/
theorem chebyshev_eq_X_pow_of_norm_le_one_of_zero_mem_polyHullDeg₁ {n : ℕ} {A : Set ℂ}
    (hA_comp : IsCompact A) (hA_sphere : A ⊆ Metric.sphere (0 : ℂ) 1)
    (hA_conj : starRingEnd ℂ '' A = A)
    (h0 : (0 : ℂ) ∈ polyHullDeg₁ (n : ℕ∞) A)
    {q : ℂ[X]} (hq_monic : q.Monic) (hq_deg : q.natDegree = n)
    (hq_bd : ∀ z ∈ A, ‖q.eval z‖ ≤ 1) :
    q = X ^ n := by
  by_contra hq_ne
  let p : ℂ[X] := q.reflect n
  have hp_deg : p.natDegree ≤ n :=
    (Polynomial.natDegree_reflect_le).trans (by rw [hq_deg, max_self])
  have hp0 : p.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero,
      ← hq_deg]
    exact hq_monic.leadingCoeff
  have hp_ne : p ≠ 1 := by
    intro h1
    apply hq_ne
    have hq_refl : q = (q.reflect n).reflect n := Polynomial.reflect_reflect.symm
    rw [hq_refl, show q.reflect n = p from rfl, h1, Polynomial.reflect_one]
  have hp_bd : ∀ z ∈ A, ‖p.eval z‖ ≤ 1 := fun z hz ↦ by
    have hz_norm : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hA_sphere hz
    have hz_inv : z⁻¹ = starRingEnd ℂ z := by
      have hz_nsq : Complex.normSq z = 1 := by
        rw [Complex.normSq_eq_norm_sq, hz_norm, one_pow]
      rw [Complex.inv_def, hz_nsq]
      simp
    have hinv_mem : z⁻¹ ∈ A := by
      rw [hz_inv, ← hA_conj]
      exact ⟨z, hz, rfl⟩
    rw [eval_reflect_one_unitCircle hq_deg.le hz_norm]
    exact hq_bd z⁻¹ hinv_mem
  have hA_ne : A.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hle := mem_polyHullDeg₁_iff.mp h0 (1 : ℂ[X]) (by simp) (-1) (by simp [h_empty])
    simp only [eval_one, norm_one] at hle
    linarith
  let r : ℂ[X] := p - 1
  have hr_ne : r ≠ 0 := sub_ne_zero.mpr hp_ne
  have hr0 : r.eval 0 = 0 := by simp [r, hp0]
  have hr_deg : r.natDegree ≤ n := (Polynomial.natDegree_sub_le p 1).trans (by simpa using hp_deg)
  have h0_root : (0 : ℂ) ∈ r.roots := (Polynomial.mem_roots hr_ne).mpr hr0
  let Z₀ : Finset ℂ := r.roots.toFinset.erase 0
  have hZ₀_card : Z₀.card ≤ n - 1 := by
    have h0_mem_tf : (0 : ℂ) ∈ r.roots.toFinset := Multiset.mem_toFinset.mpr h0_root
    calc Z₀.card = r.roots.toFinset.card - 1 := Finset.card_erase_of_mem h0_mem_tf
      _ ≤ r.roots.card - 1 := Nat.sub_le_sub_right (Multiset.toFinset_card_le _) 1
      _ ≤ r.natDegree - 1 := Nat.sub_le_sub_right (Polynomial.card_roots' r) 1
      _ ≤ n - 1 := Nat.sub_le_sub_right hr_deg 1
  have hZ₀_mem : ∀ z ∈ A, r.eval z = 0 → z ∈ Z₀ := fun z hz hrz ↦ by
    have hz_ne : z ≠ 0 := by
      have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hA_sphere hz
      exact norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
    exact Finset.mem_erase.mpr
      ⟨hz_ne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr_ne).mpr hrz)⟩
  have hZ₀_ne : ∀ z ∈ Z₀, z ≠ 0 := fun z hz ↦ (Finset.mem_erase.mp hz).1
  let S : Finset ℂ := insert 0 Z₀
  have hS_card : S.card ≤ n := by
    have h0_not : (0 : ℂ) ∉ Z₀ := Finset.notMem_erase 0 _
    rw [Finset.card_insert_of_notMem h0_not]
    have hn_pos : 1 ≤ n := by
      have hpos : 0 < r.roots.card := Multiset.card_pos.mpr (by
        intro he
        rw [he] at h0_root
        exact Multiset.notMem_zero 0 h0_root)
      exact hpos.trans_le ((Polynomial.card_roots' r).trans hr_deg)
    omega
  let h : ℂ[X] :=
    if Z₀.Nonempty then Lagrange.interpolate S id (fun x ↦ if x = 0 then (0 : ℂ) else 1) else 0
  have hh_deg : h.natDegree ≤ n := by
    dsimp only [h]
    split_ifs with hne
    · by_cases hi0 : Lagrange.interpolate S id (fun x ↦ if x = 0 then (0 : ℂ) else 1) = 0
      · simp [hi0]
      · have hd := Lagrange.degree_interpolate_le (s := S)
          (fun x ↦ if x = 0 then (0 : ℂ) else (1 : ℂ)) (Set.injOn_id _)
        rw [Polynomial.degree_eq_natDegree hi0, Nat.cast_le] at hd
        omega
    · simp
  have hh0 : h.eval 0 = 0 := by
    dsimp only [h]
    split_ifs with hne
    · have h0_mem_S : (0 : ℂ) ∈ S := Finset.mem_insert_self 0 Z₀
      have hev := Lagrange.eval_interpolate_at_node (s := S) (v := id)
        (fun x ↦ if x = 0 then (0 : ℂ) else (1 : ℂ)) (Set.injOn_id _) h0_mem_S
      simpa using hev
    · simp
  have hhZ₀ : ∀ z ∈ Z₀, z ≠ 0 → h.eval z = 1 := fun z hz hzne ↦ by
    have hne : Z₀.Nonempty := ⟨z, hz⟩
    have hz_mem_S : z ∈ S := Finset.mem_insert_of_mem hz
    have hev := Lagrange.eval_interpolate_at_node (s := S) (v := id)
      (fun x ↦ if x = 0 then (0 : ℂ) else (1 : ℂ)) (Set.injOn_id _) hz_mem_S
    dsimp only [h]
    simp only [hne, ↓reduceIte]
    simpa [hzne] using hev
  let u : ℂ[X] := 1 + C (1 / 2 : ℂ) * r
  have hu_deg : u.natDegree ≤ n := by
    refine (Polynomial.natDegree_add_le 1 (C (1 / 2 : ℂ) * r)).trans ?_
    simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
    exact (Polynomial.natDegree_C_mul_le _ _).trans hr_deg
  have hu0 : u.eval 0 = 1 := by simp [u, hr0]
  have hu_bd : ∀ z ∈ A, ‖u.eval z‖ ^ 2 ≤ 1 - (1 / 4 : ℝ) * ‖r.eval z‖ ^ 2 := fun z hz ↦ by
    have h1r : (1 : ℂ) + r.eval z = p.eval z := by simp [r]
    have hu_ev : u.eval z = 1 + (1 / 2 : ℂ) * r.eval z := by simp [u]
    rw [hu_ev]
    exact norm_one_add_half_sq_le (by rw [h1r]; exact hp_bd z hz)
  have hu_le1 : ∀ z ∈ A, ‖u.eval z‖ ≤ 1 := fun z hz ↦ by
    have h1 := hu_bd z hz
    have h2 : ‖u.eval z‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖r.eval z‖]
    nlinarith [norm_nonneg (u.eval z)]
  let U : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < (starRingEnd ℂ (u.eval z) * h.eval z).re}
  have hU_open : IsOpen U := by
    have hcont : Continuous (fun z : ℂ ↦ (starRingEnd ℂ (u.eval z) * h.eval z).re) :=
      Complex.continuous_re.comp
        ((continuous_star.comp (Polynomial.continuous u)).mul (Polynomial.continuous h))
    exact isOpen_lt continuous_const hcont
  have hZ₀_sub_U : ∀ z ∈ A, r.eval z = 0 → z ∈ U := fun z hz hrz ↦ by
    have hzZ : z ∈ Z₀ := hZ₀_mem z hz hrz
    have hz_ne : z ≠ 0 := by
      have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hA_sphere hz
      exact norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
    have huz : u.eval z = 1 := by simp [u, hrz]
    change (1 / 2 : ℝ) < (starRingEnd ℂ (u.eval z) * h.eval z).re
    rw [huz, hhZ₀ z hzZ hz_ne]
    norm_num
  let K' : Set ℂ := A \ U
  have hK'_comp : IsCompact K' := hA_comp.diff hU_open
  obtain ⟨M₁, hM₁_lt1, hM₁_bd⟩ : ∃ M₁ : ℝ, M₁ < 1 ∧ ∀ z ∈ K', ‖u.eval z‖ ≤ M₁ := by
    by_cases hK'_ne : K'.Nonempty
    · obtain ⟨z₁, hz₁_mem, hz₁_max⟩ :=
        hK'_comp.exists_isMaxOn hK'_ne (Polynomial.continuous u).norm.continuousOn
      have hr_nz : r.eval z₁ ≠ 0 := fun hrz ↦ hz₁_mem.2 (hZ₀_sub_U z₁ hz₁_mem.1 hrz)
      have hsq_lt : ‖u.eval z₁‖ ^ 2 < 1 := by
        have hpos : 0 < (1 / 4 : ℝ) * ‖r.eval z₁‖ ^ 2 :=
          mul_pos (by norm_num) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hr_nz))
        linarith [hu_bd z₁ hz₁_mem.1]
      refine ⟨‖u.eval z₁‖, ?_, fun z hz ↦ hz₁_max hz⟩
      nlinarith [norm_nonneg (u.eval z₁)]
    · exact ⟨0, by norm_num, fun z hz ↦ (hK'_ne ⟨z, hz⟩).elim⟩
  obtain ⟨zH, _, hzH_max⟩ :=
    hA_comp.exists_isMaxOn hA_ne (Polynomial.continuous h).norm.continuousOn
  let H : ℝ := max 1 ‖h.eval zH‖
  have hH_ge1 : 1 ≤ H := le_max_left _ _
  have hH_bd : ∀ z ∈ A, ‖h.eval z‖ ≤ H := fun z hz ↦ (hzH_max hz).trans (le_max_right _ _)
  let ε : ℝ := min (1 / (2 * H ^ 2)) ((1 - M₁) / (2 * H))
  have hε_pos : 0 < ε := lt_min (by positivity) (div_pos (sub_pos.mpr hM₁_lt1) (by positivity))
  let Pε : ℂ[X] := u - C (ε : ℂ) * h
  have hPε_deg : (Pε.natDegree : ℕ∞) ≤ (n : ℕ∞) := by
    refine Nat.cast_le.mpr ((Polynomial.natDegree_sub_le _ _).trans (max_le hu_deg ?_))
    exact (Polynomial.natDegree_C_mul_le _ _).trans hh_deg
  have hPε_0 : Pε.eval 0 = 1 := by simp [Pε, hu0, hh0]
  have hPε_lt1 : ∀ z ∈ A, ‖Pε.eval z‖ < 1 := fun z hz ↦ by
    by_cases hzU : z ∈ U
    · change (1 / 2 : ℝ) < (starRingEnd ℂ (u.eval z) * h.eval z).re at hzU
      have hsq_exp : ‖Pε.eval z‖ ^ 2 =
          ‖u.eval z‖ ^ 2 - 2 * ε * (starRingEnd ℂ (u.eval z) * h.eval z).re +
            ε ^ 2 * ‖h.eval z‖ ^ 2 := by
        have hP_ev : Pε.eval z = u.eval z - (ε : ℂ) * h.eval z := by simp [Pε]
        rw [hP_ev, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        ring
      have hsq_u : ‖u.eval z‖ ^ 2 ≤ 1 := by
        nlinarith [hu_le1 z hz, norm_nonneg (u.eval z)]
      have hsq_h : ‖h.eval z‖ ^ 2 ≤ H ^ 2 := by
        exact sq_le_sq' (by linarith [norm_nonneg (h.eval z)]) (hH_bd z hz)
      have hεH : ε ≤ 1 / (2 * H ^ 2) := min_le_left _ _
      have h_mul : ε * H ^ 2 ≤ 1 / 2 := by
        have hH2 : (0 : ℝ) < H ^ 2 := by positivity
        calc ε * H ^ 2 ≤ (1 / (2 * H ^ 2)) * H ^ 2 := mul_le_mul_of_nonneg_right hεH hH2.le
          _ = 1 / 2 := by field_simp [hH2.ne']
      have h_εh : ε ^ 2 * ‖h.eval z‖ ^ 2 ≤ ε * (1 / 2) := by
        calc ε ^ 2 * ‖h.eval z‖ ^ 2 ≤ ε ^ 2 * H ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_h (sq_nonneg ε)
          _ = ε * (ε * H ^ 2) := by ring
          _ ≤ ε * (1 / 2) := mul_le_mul_of_nonneg_left h_mul hε_pos.le
      have h_sq_lt : ‖Pε.eval z‖ ^ 2 < 1 := by
        nlinarith [hsq_exp, hsq_u, hzU, h_εh, hε_pos]
      nlinarith [norm_nonneg (Pε.eval z)]
    · have hzK' : z ∈ K' := ⟨hz, hzU⟩
      have htri : ‖Pε.eval z‖ ≤ ‖u.eval z‖ + ε * ‖h.eval z‖ := by
        have hP_ev : Pε.eval z = u.eval z - (ε : ℂ) * h.eval z := by simp [Pε]
        rw [hP_ev]
        calc ‖u.eval z - (ε : ℂ) * h.eval z‖ ≤ ‖u.eval z‖ + ‖(ε : ℂ) * h.eval z‖ :=
              norm_sub_le _ _
          _ = ‖u.eval z‖ + ε * ‖h.eval z‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      have hεH : ε ≤ (1 - M₁) / (2 * H) := min_le_right _ _
      have hεH_mul : ε * H ≤ (1 - M₁) / 2 := by
        calc ε * H ≤ ((1 - M₁) / (2 * H)) * H := mul_le_mul_of_nonneg_right hεH (by positivity)
          _ = (1 - M₁) / 2 := by field_simp [show H ≠ 0 by positivity]
      have h_mul : ε * ‖h.eval z‖ ≤ (1 - M₁) / 2 :=
        (mul_le_mul_of_nonneg_left (hH_bd z hz) hε_pos.le).trans hεH_mul
      linarith [hM₁_bd z hzK', htri, h_mul, hM₁_lt1]
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ :=
    hA_comp.exists_isMaxOn hA_ne (Polynomial.continuous Pε).norm.continuousOn
  have hle_hull :=
    mem_polyHullDeg₁_iff.mp h0 Pε hPε_deg ‖Pε.eval zStar‖ fun z hz ↦ hzStar_max hz
  rw [hPε_0, norm_one] at hle_hull
  linarith [hPε_lt1 zStar hzStar_mem]

/-- **Chebyshev extremality on circular arcs $A_\alpha$** (`main.tex:684`): for $n \ge 1$ and
$\alpha > \frac{n}{n + 1}\pi$, $0 \in \mathcal{P}_n(A_\alpha)$, every monic polynomial $q$ of
degree $n$ satisfies $\sup_{z \in A_\alpha} |q(z)| \ge 1$, and $X^n$ is the unique monic
degree-$n$ polynomial with $\sup_{z \in A_\alpha} |q(z)| \le 1$. -/
theorem chebyshev_X_pow_on_unitCircleArc {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : (n : ℝ) * π / ((n : ℝ) + 1) < α) :
    (0 : ℂ) ∈ polyHullDeg₁ (n : ℕ∞) (unitCircleArc α) ∧
    (∀ (q : ℂ[X]), q.Monic → q.natDegree = n → ∀ M : ℝ, (∀ z ∈ unitCircleArc α, ‖q.eval z‖ ≤ M) →
      1 ≤ M) ∧
    (∀ (q : ℂ[X]), q.Monic → q.natDegree = n → (∀ z ∈ unitCircleArc α, ‖q.eval z‖ ≤ 1) →
      q = X ^ n) := by
  have h0_mem : (0 : ℂ) ∈ polyHullDeg₁ (n : ℕ∞) (unitCircleArc α) := by
    by_cases hpi : π ≤ α
    · rw [unitCircleArc_eq_sphere hpi]
      exact polyHullDeg₁_sphere_mem_zero (n : ℕ∞)
    · have hαπ : α < π := lt_of_not_ge hpi
      let c : ℂ := Complex.exp (((-(n : ℝ) * π / ((n : ℝ) + 1) : ℝ) : ℂ) * I)
      have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
      have hsub : (fun w ↦ c * w) '' rootsOfUnitySet n ⊆ unitCircleArc α := by
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        let θ : ℝ := ((2 * (k : ℝ) - (n : ℝ)) * π / ((n : ℝ) + 1))
        have hmul_eq : c * Complex.exp (((2 * π * (k : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * I) =
            Complex.exp ((θ : ℂ) * I) := by
          dsimp only [c, θ]
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k.val
        have hkn : (k.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
        have hθ_ge : -((n : ℝ) * π / ((n : ℝ) + 1)) ≤ θ := by
          dsimp only [θ]
          rw [← neg_div, ← neg_mul]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith [Real.pi_pos]
        have hθ_le : θ ≤ (n : ℝ) * π / ((n : ℝ) + 1) := by
          dsimp only [θ]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith [Real.pi_pos]
        have hθ_lo : -α ≤ θ := by linarith
        have hθ_hi : θ ≤ α := by linarith
        have hθ_ioc : θ ∈ Set.Ioc (-π) π := by
          have h1 : (n : ℝ) * π / ((n : ℝ) + 1) < π := by
            rw [div_lt_iff₀ (by positivity)]
            nlinarith [Real.pi_pos]
          exact ⟨by linarith, by linarith⟩
        change c * Complex.exp (((2 * π * (k : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * I) ∈ unitCircleArc α
        rw [hmul_eq, exp_mem_unitCircleArc_iff hθ_ioc]
        exact ⟨hθ_lo, hθ_hi⟩
      refine polyHullDeg₁_mono (n : ℕ∞) hsub ?_
      have h0_rot := (mem_polyHullDeg₁_image_affine (d := (n : ℕ∞)) (K := rootsOfUnitySet n)
        (a := c) (b := 0) hc_ne (z := 0)).mpr (zero_mem_polyHullDeg₁_rootsOfUnitySet hn).1
      simpa using h0_rot
  refine ⟨h0_mem, fun q hqm hqd M hqb ↦
    chebyshev_norm_ge_one_of_zero_mem_polyHullDeg₁ (unitCircleArc_subset_sphere α)
      (image_conj_unitCircleArc α) h0_mem hqm hqd hqb,
    fun q hqm hqd hqb ↦
      chebyshev_eq_X_pow_of_norm_le_one_of_zero_mem_polyHullDeg₁ (isCompact_unitCircleArc α)
        (unitCircleArc_subset_sphere α) (image_conj_unitCircleArc α) h0_mem hqm hqd hqb⟩

/-- **Chebyshev extremality for symmetric compact subsets containing rotated roots of unity**
(`main.tex:684`): for $n \ge 1$ and any compact set $A \subseteq S^1$ with $\overline{A} = A$
containing $n + 1$ equally spaced points on $S^1$ (`(fun w ↦ c * w) '' rootsOfUnitySet n ⊆ A`,
`‖c‖ = 1`), $0 \in \mathcal{P}_n(A)$, every monic polynomial $q$ of degree $n$ satisfies
$\sup_{z \in A} |q(z)| \ge 1$, and $X^n$ is the unique monic degree-$n$ polynomial with
$\sup_{z \in A} |q(z)| \le 1$. -/
theorem chebyshev_X_pow_of_subset_rotated_rootsOfUnity {n : ℕ} (hn : 1 ≤ n) {A : Set ℂ}
    (hA_comp : IsCompact A) (hA_sphere : A ⊆ Metric.sphere (0 : ℂ) 1)
    (hA_conj : starRingEnd ℂ '' A = A)
    (hA_rot : ∃ c : ℂ, ‖c‖ = 1 ∧ (fun w ↦ c * w) '' rootsOfUnitySet n ⊆ A) :
    (0 : ℂ) ∈ polyHullDeg₁ (n : ℕ∞) A ∧
    (∀ (q : ℂ[X]), q.Monic → q.natDegree = n → ∀ M : ℝ, (∀ z ∈ A, ‖q.eval z‖ ≤ M) →
      1 ≤ M) ∧
    (∀ (q : ℂ[X]), q.Monic → q.natDegree = n → (∀ z ∈ A, ‖q.eval z‖ ≤ 1) →
      q = X ^ n) := by
  obtain ⟨c, hc, hsub⟩ := hA_rot
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have h0_mem : (0 : ℂ) ∈ polyHullDeg₁ (n : ℕ∞) A := by
    refine polyHullDeg₁_mono (n : ℕ∞) hsub ?_
    have h0_rot := (mem_polyHullDeg₁_image_affine (d := (n : ℕ∞)) (K := rootsOfUnitySet n)
      (a := c) (b := 0) hc_ne (z := 0)).mpr (zero_mem_polyHullDeg₁_rootsOfUnitySet hn).1
    simpa using h0_rot
  refine ⟨h0_mem,
    fun q hqm hqd M hqb ↦
      chebyshev_norm_ge_one_of_zero_mem_polyHullDeg₁ hA_sphere hA_conj h0_mem hqm hqd hqb,
    fun q hqm hqd hqb ↦
      chebyshev_eq_X_pow_of_norm_le_one_of_zero_mem_polyHullDeg₁ hA_comp hA_sphere hA_conj
        h0_mem hqm hqd hqb⟩

end Papers.arxiv_2403_14529
