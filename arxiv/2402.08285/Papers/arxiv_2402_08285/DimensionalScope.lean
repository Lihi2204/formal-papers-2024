module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Nagy, Petra Laketa, "Theoretical
   properties of angular halfspace depth", arXiv:2402.08285v1, https://arxiv.org/abs/2402.08285v1,
   DOI: https://doi.org/10.3150/24-bej1756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08285.Desiderata
public import Papers.arxiv_2402_08285.Gnomonic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Dimensional Scope Counterexamples for Desiderata `(D₆)` and `(D₇)`

Formalization of the dimensional scope limitations and counterexamples for `(D₆)` (raw spherical
quasi-concavity at `α ≤ min ahD`) and `(D₇)` (non-rigidity in dimensions `d = 1` and `d = 2`)
for Stanislav Nagy and Petra Laketa, *Theoretical properties of angular halfspace depth*
(`arXiv:2402.08285v1`).

## Main declarations

* `not_satisfiesSphericalQuasiConcavity_angularHalfspaceDepth_euclideanFinTwo`
* `isClosedSphericalCap_of_isSphericalConvex_euclideanFinOne`
* `isSphericalCap_of_isSphericalConvex_euclideanFinOne`
* `not_satisfiesNonRigidity_angularHalfspaceDepth_euclideanFinOne`
* `isClosedSphericalCap_of_isClosed_isSphericalConvex_euclideanFinTwo`
* `isSphericalCap_of_isClosed_isSphericalConvex_euclideanFinTwo`
* `not_satisfiesNonRigidity_angularHalfspaceDepth_euclideanFinTwo`

## Source correspondence & formalization notes

* `arxiv.tex`: Section 3 desiderata `(D₆)` and `(D₇)` (lines
  259–265), Section 3.6 (line 459), and Appendix A.5 (`\label{app: example}`, lines 693–720).
* `Papers/arxiv_2402_08285/README.md` (`## Formalization Notes`): `(D₆)` at `α ≤ min ahD` and `(D₇)`
  in `d = 1, 2`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2402_08285

private lemma sphere_coe_ne_zero {E : Type*} [NormedAddCommGroup E] (x : Metric.sphere (0 : E) 1) :
    (x : E) ≠ 0 := fun h ↦ by
  have hn := norm_eq_of_mem_sphere x; rw [h, norm_zero] at hn; norm_num at hn

private lemma sphere_eq_neg_of_inner_eq_neg_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : Metric.sphere (0 : E) 1} (h : ⟪(x : E), (y : E)⟫ = -1) :
    x = -y := Subtype.ext <| by
  rw [coe_neg_sphere]; exact (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_eq_of_mem_sphere x)
    (by rw [norm_neg, norm_eq_of_mem_sphere y])).1 (by rw [inner_neg_right, h]; norm_num)

/-! ### Dimensional Scope Counterexamples -/

section DimensionalScope

/-- Failure of raw spherical quasi-concavity `(D₆)` at level `α = 0` (`α ≤ min ahD`): the
zero-level region is `Set.univ`, which is not spherically convex. -/
theorem not_satisfiesSphericalQuasiConcavity_angularHalfspaceDepth_euclideanFinTwo :
    ¬ SatisfiesSphericalQuasiConcavity
      (ProbabilityTheory.angularHalfspaceDepth (E := EuclideanSpace ℝ (Fin 2))) := by
  rw [satisfiesSphericalQuasiConcavity_iff]; intro hD6
  let P := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  have huniv : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      (0 : ℝ) ≤ ProbabilityTheory.angularHalfspaceDepth P x} = Set.univ := by
    ext x; simp [ProbabilityTheory.angularHalfspaceDepth_nonneg P x]
  have hconv := hD6 P 0 le_rfl; rw [huniv] at hconv; exact Metric.not_isSphericalConvex_univ hconv

private lemma euclideanFinOne_sphere_eq_eLast_or_neg
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : x = eLast 1 ∨ x = -eLast 1 := by
  have hnorm : (x : EuclideanSpace ℝ (Fin 1)) 0 ^ 2 = 1 := by
    have h := norm_sq_eq_norm_sq_dropLastCoord_add 1 (x : EuclideanSpace ℝ (Fin 1))
    have hdrop : dropLastCoord 1 (x : EuclideanSpace ℝ (Fin 1)) = 0 := by
      ext i; exact absurd i.2 (Nat.not_lt_zero i.1)
    rw [norm_eq_of_mem_sphere x, one_pow, hdrop, norm_zero, sq, zero_mul, zero_add,
      inner_eLast_right] at h; exact h.symm
  rcases sq_eq_one_iff.1 hnorm with hpos | hneg
  · left; apply Subtype.ext; ext i; fin_cases i
    change (x : EuclideanSpace ℝ (Fin 1)) 0 = (eLast 1 : EuclideanSpace ℝ (Fin 1)) 0
    simp [coe_eLast, hpos]
  · right; apply Subtype.ext; ext i; fin_cases i
    change (x : EuclideanSpace ℝ (Fin 1)) 0 = -(eLast 1 : EuclideanSpace ℝ (Fin 1)) 0
    simp [coe_eLast, hneg]

/-- Every spherically convex subset of `Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` is a
closed spherical cap. -/
theorem isClosedSphericalCap_of_isSphericalConvex_euclideanFinOne
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))
    (hA : Metric.IsSphericalConvex A) : IsClosedSphericalCap A := by
  have hne : eLast 1 ≠ -eLast 1 := fun h ↦ by
    have := congrArg (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
      (w : EuclideanSpace ℝ (Fin 1)) 0) h
    simp [coe_eLast, coe_neg_sphere] at this; norm_num at this
  rw [isClosedSphericalCap_iff]; by_cases hp : eLast 1 ∈ A <;> by_cases hm : -eLast 1 ∈ A
  · have huniv : A = Set.univ := by
      ext x; rcases euclideanFinOne_sphere_eq_eLast_or_neg x with rfl | rfl <;> simp [hp, hm]
    exact absurd (huniv ▸ hA) Metric.not_isSphericalConvex_univ
  · have heq : A = {eLast 1} := by
      ext x; rcases euclideanFinOne_sphere_eq_eLast_or_neg x with rfl | rfl <;>
        simp [hp, hm, hne.symm]
    rw [heq, ← Metric.closedSphericalCap_one (eLast 1)]
    exact ⟨(eLast 1 : EuclideanSpace ℝ (Fin 1)), 1, rfl⟩
  · have heq : A = {-eLast 1} := by
      ext x; rcases euclideanFinOne_sphere_eq_eLast_or_neg x with rfl | rfl <;> simp [hp, hm, hne]
    rw [heq, ← Metric.closedSphericalCap_neg_one (eLast 1)]
    exact ⟨-(eLast 1 : EuclideanSpace ℝ (Fin 1)), 1, rfl⟩
  · have heq : A = ∅ := by
      ext x; rcases euclideanFinOne_sphere_eq_eLast_or_neg x with rfl | rfl <;> simp [hp, hm]
    rw [heq, ← Metric.closedSphericalCap_eq_empty_of_one_lt (eLast 1) one_lt_two]
    exact ⟨(eLast 1 : EuclideanSpace ℝ (Fin 1)), 2, rfl⟩

/-- Every spherically convex subset of `Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` is a
spherical cap. -/
theorem isSphericalCap_of_isSphericalConvex_euclideanFinOne
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))
    (hA : Metric.IsSphericalConvex A) : IsSphericalCap A :=
  (isClosedSphericalCap_of_isSphericalConvex_euclideanFinOne A hA).isSphericalCap

/-- Non-rigidity `(D₇)` fails for angular halfspace depth in dimension `d = 1`. -/
theorem not_satisfiesNonRigidity_angularHalfspaceDepth_euclideanFinOne :
    ¬ SatisfiesNonRigidity
      (ProbabilityTheory.angularHalfspaceDepth (E := EuclideanSpace ℝ (Fin 1))) := by
  rw [satisfiesNonRigidity_iff]; rintro ⟨P, _, α, _, hnot⟩
  let R := {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 |
    α ≤ ProbabilityTheory.angularHalfspaceDepth P x}
  by_cases hR : R = Set.univ
  · apply hnot; rw [isClosedSphericalCap_iff,
      show {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 |
        α ≤ ProbabilityTheory.angularHalfspaceDepth P x} = R from rfl, hR,
      ← Metric.closedSphericalCap_eq_univ_of_le_neg_one (eLast 1) le_rfl]
    exact ⟨(eLast 1 : EuclideanSpace ℝ (Fin 1)), -1, rfl⟩
  · exact hnot (isClosedSphericalCap_of_isSphericalConvex_euclideanFinOne R
      (ProbabilityTheory.isSphericalConvex_angularHalfspaceRegion_of_ne_univ hR))

private lemma fin2_unit_norm_sq (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (p : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
  have hsq : ‖(p : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere p, one_pow]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq; simpa using hsq

private noncomputable def fin2Perp (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![-(p : EuclideanSpace ℝ (Fin 2)) 1, (p : EuclideanSpace ℝ (Fin 2)) 0], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![-(p : EuclideanSpace ℝ (Fin 2)) 1,
        (p : EuclideanSpace ℝ (Fin 2)) 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [fin2_unit_norm_sq p, add_comm]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-(p : EuclideanSpace ℝ (Fin 2)) 1,
      (p : EuclideanSpace ℝ (Fin 2)) 0] : EuclideanSpace ℝ (Fin 2))]⟩

private lemma inner_fin2Perp (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ⟪(p : EuclideanSpace ℝ (Fin 2)), (fin2Perp p : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [fin2Perp]; ring

private lemma exists_greatCircle_eq_of_ne_neg
    (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hq : q ≠ -p) :
    ∃ s ∈ Set.Ioo (-Real.pi) Real.pi,
      TauCeti.greatCircle p (fin2Perp p) (inner_fin2Perp p) s = q := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have hp := fin2_unit_norm_sq p; have hq_norm := fin2_unit_norm_sq q
  set c := ⟪(q : E₂), (p : E₂)⟫; set d := ⟪(q : E₂), (fin2Perp p : E₂)⟫
  have hc_expr : c = (q : E₂) 0 * (p : E₂) 0 + (q : E₂) 1 * (p : E₂) 1 := by
    dsimp only [c]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hd_expr : d = -(q : E₂) 0 * (p : E₂) 1 + (q : E₂) 1 * (p : E₂) 0 := by
    dsimp only [d]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [fin2Perp, mul_comm]
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    rw [hc_expr, hd_expr]; linear_combination ((q : E₂) 0 ^ 2 + (q : E₂) 1 ^ 2) * hp + hq_norm
  have hc_bounds : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have h_arccos_lt : Real.arccos c < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi c) fun hpi ↦
    hq (sphere_eq_neg_of_inner_eq_neg_one (by
      have := congrArg Real.cos hpi
      rwa [Real.cos_arccos hc_bounds.1 hc_bounds.2, Real.cos_pi] at this))
  have hsin_sq : Real.sin (Real.arccos c) = |d| := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = d ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  let s := if 0 ≤ d then Real.arccos c else -Real.arccos c
  have hs_mem : s ∈ Set.Ioo (-Real.pi) Real.pi := by
    dsimp only [s]; split_ifs with hd_nn
    · exact ⟨by linarith [Real.arccos_nonneg c, Real.pi_pos], h_arccos_lt⟩
    · push Not at hd_nn
      have h_arccos_pos : 0 < Real.arccos c :=
        lt_of_le_of_ne (Real.arccos_nonneg c) fun h0 ↦ hd_nn.ne (by
          have := congrArg Real.cos h0.symm
          rw [Real.cos_arccos hc_bounds.1 hc_bounds.2, Real.cos_zero] at this; nlinarith)
      exact ⟨neg_lt_neg h_arccos_lt, by linarith⟩
  have hcos_s : Real.cos s = c := by
    dsimp only [s]; split_ifs <;> simp [Real.cos_arccos hc_bounds.1 hc_bounds.2]
  have hsin_s : Real.sin s = d := by
    dsimp only [s]; split_ifs with hd_nn
    · rw [hsin_sq, abs_of_nonneg hd_nn]
    · push Not at hd_nn; rw [Real.sin_neg, hsin_sq, abs_of_neg hd_nn, neg_neg]
  refine ⟨s, hs_mem, Subtype.ext ?_⟩; ext i; fin_cases i
  · simp [TauCeti.coe_greatCircle_apply, fin2Perp, hcos_s, hsin_s, hc_expr, hd_expr]
    linear_combination (q : E₂) 0 * hp
  · simp [TauCeti.coe_greatCircle_apply, fin2Perp, hcos_s, hsin_s, hc_expr, hd_expr]
    linear_combination (q : E₂) 1 * hp

private lemma greatCircle_mem_of_isSphericalConvex
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : Set (Metric.sphere (0 : V) 1)} (hA : Metric.IsSphericalConvex A)
    {p q : Metric.sphere (0 : V) 1} (hpq : ⟪(p : V), (q : V)⟫ = 0)
    {s₁ s₂ t : ℝ} (hs₁ : TauCeti.greatCircle p q hpq s₁ ∈ A)
    (hs₂ : TauCeti.greatCircle p q hpq s₂ ∈ A)
    (hlt : s₁ < s₂) (hpi : s₂ - s₁ < Real.pi) (ht : t ∈ Set.Icc s₁ s₂) :
    TauCeti.greatCircle p q hpq t ∈ A := by
  let g := TauCeti.greatCircle p q hpq
  have hsin_tot : 0 < Real.sin (s₂ - s₁) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hlt) hpi
  have hsin₁ : 0 ≤ Real.sin (s₂ - t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 ht.2) (by linarith [ht.1])
  have hsin₂ : 0 ≤ Real.sin (t - s₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 ht.1) (by linarith [ht.2])
  have hlin : Real.sin (s₂ - s₁) • (g t : V) =
      Real.sin (s₂ - t) • (g s₁ : V) + Real.sin (t - s₁) • (g s₂ : V) := by
    simp only [g, TauCeti.coe_greatCircle_apply, smul_add, smul_smul, Real.sin_sub]
    match_scalars <;> ring
  have hsum_pos : 0 < Real.sin (s₂ - t) + Real.sin (t - s₁) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht1
    · rw [sub_self, Real.sin_zero, add_zero]; exact hsin_tot
    · exact add_pos_of_nonneg_of_pos hsin₁
        (Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 ht1) (by linarith [ht.2]))
  obtain ⟨a, haA, r, hr, heq⟩ := Metric.mem_posRadialCone.1
    ((Metric.isSphericalConvex_iff.1 hA)
      (Metric.subset_posRadialCone _ (Set.mem_image_of_mem Subtype.val hs₁))
      (Metric.subset_posRadialCone _ (Set.mem_image_of_mem Subtype.val hs₂))
      (div_nonneg hsin₁ hsum_pos.le) (div_nonneg hsin₂ hsum_pos.le)
      (by rw [← add_div, div_self hsum_pos.ne']))
  have hcomb : Real.sin (s₂ - s₁) • (g t : V) ∈ Metric.posRadialCone (Subtype.val '' A) := by
    rw [hlin]; refine Metric.mem_posRadialCone.2 ⟨a, haA,
      (Real.sin (s₂ - t) + Real.sin (t - s₁)) * r, mul_pos hsum_pos hr, ?_⟩
    rw [mul_smul, ← heq, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ hsum_pos.ne', mul_div_cancel₀ _ hsum_pos.ne']
  obtain ⟨a', ha'A, r', hr', heq'⟩ := Metric.mem_posRadialCone.1 hcomb
  refine Metric.coe_mem_posRadialCone_iff.1 (Metric.mem_posRadialCone.2 ⟨a', ha'A,
    (Real.sin (s₂ - s₁))⁻¹ * r', mul_pos (inv_pos.2 hsin_tot) hr', ?_⟩)
  rw [mul_smul, ← heq', inv_smul_smul₀ hsin_tot.ne']

/-- Every closed spherically convex subset of `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` is
a closed spherical cap. -/
theorem isClosedSphericalCap_of_isClosed_isSphericalConvex_euclideanFinTwo
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hA_closed : IsClosed A) (hA_conv : Metric.IsSphericalConvex A) :
    IsClosedSphericalCap A := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  rw [isClosedSphericalCap_iff]; rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · rw [← Metric.closedSphericalCap_eq_empty_of_one_lt (eLast 2) one_lt_two]
    exact ⟨(eLast 2 : E₂), 2, rfl⟩
  let g := TauCeti.greatCircle p (fin2Perp p) (inner_fin2Perp p)
  have hg_zero : g 0 = p := TauCeti.greatCircle_zero _ _ _
  have hg_pi : ∀ s, g (s + Real.pi) = -g s := TauCeti.greatCircle_add_pi _ _ _
  have hg_neg_pi : g Real.pi = -p := by simpa [hg_zero] using hg_pi 0
  have hg_2pi : ∀ s, g (s + 2 * Real.pi) = g s := fun s ↦ by
    rw [show s + 2 * Real.pi = (s + Real.pi) + Real.pi by ring, hg_pi, hg_pi, neg_neg]
  have hzero_not : (0 : E₂) ∉ Metric.posRadialCone (Subtype.val '' A) :=
    Metric.zero_notMem_posRadialCone fun ⟨x, _, hx⟩ ↦ sphere_coe_ne_zero x hx
  have hneg_not : ∀ q ∈ A, -q ∉ A := fun q hq hnq ↦ by
    have h0 := (Metric.isSphericalConvex_iff.1 hA_conv)
      (Metric.subset_posRadialCone _ (Set.mem_image_of_mem Subtype.val hq))
      (Metric.subset_posRadialCone _ (Set.mem_image_of_mem Subtype.val hnq))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hsum0 : (1 / 2 : ℝ) • (q : E₂) + (1 / 2 : ℝ) • ((-q : Metric.sphere (0 : E₂) 1) : E₂) =
        0 := by simp [coe_neg_sphere]
    rw [hsum0] at h0; exact hzero_not h0
  let I : Set ℝ := {s ∈ Set.Ioo (-Real.pi) Real.pi | g s ∈ A}
  have h0I : (0 : ℝ) ∈ I := ⟨⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩, by rwa [hg_zero]⟩
  have hI_bdd_below : BddBelow I := ⟨-Real.pi, fun _ hs ↦ hs.1.1.le⟩
  have hI_bdd_above : BddAbove I := ⟨Real.pi, fun _ hs ↦ hs.1.2.le⟩
  set α := sInf I; set β := sSup I
  have hα_le_zero : α ≤ 0 := csInf_le hI_bdd_below h0I
  have hzero_le_β : 0 ≤ β := le_csSup hI_bdd_above h0I
  have hα_ge_neg_pi : -Real.pi ≤ α := le_csInf ⟨0, h0I⟩ fun _ hs ↦ hs.1.1.le
  have hβ_le_pi : β ≤ Real.pi := csSup_le ⟨0, h0I⟩ fun _ hs ↦ hs.1.2.le
  have hcont : Continuous g := continuous_induced_rng.2 (by
    have heq : (fun s ↦ (g s : E₂)) =
        fun s ↦ Real.cos s • (p : E₂) + Real.sin s • (fin2Perp p : E₂) :=
      funext fun s ↦ TauCeti.coe_greatCircle_apply p (fin2Perp p) (inner_fin2Perp p) s
    change Continuous (fun s ↦ (g s : E₂))
    rw [heq]; exact (Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const))
  have hclosed_pre : IsClosed (g ⁻¹' A) := hA_closed.preimage hcont
  have hα_mem_A : g α ∈ A := hclosed_pre.closure_subset
    (closure_mono (fun (_ : ℝ) (hs : _ ∈ I) ↦ hs.2) (csInf_mem_closure ⟨0, h0I⟩ hI_bdd_below))
  have hβ_mem_A : g β ∈ A := hclosed_pre.closure_subset
    (closure_mono (fun (_ : ℝ) (hs : _ ∈ I) ↦ hs.2) (csSup_mem_closure ⟨0, h0I⟩ hI_bdd_above))
  have hlen_lt : β - α < Real.pi := by
    by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with heq | hgt
    · have hβ_eq : g β = -g α := by rw [show β = α + Real.pi by linarith, hg_pi]
      exact hneg_not (g α) hα_mem_A (hβ_eq ▸ hβ_mem_A)
    · set δ := (β - α - Real.pi) / 3; have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
      obtain ⟨s₁, hs₁I, hs₁_lt⟩ := exists_lt_of_csInf_lt ⟨0, h0I⟩ (by linarith : α < α + δ)
      obtain ⟨s₂, hs₂I, hs₂_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0I⟩ (by linarith : β - δ < β)
      have h3 : 3 * δ = β - α - Real.pi := by dsimp only [δ]; ring
      have hmem_pi := greatCircle_mem_of_isSphericalConvex hA_conv (inner_fin2Perp p) hs₂I.2
        (show TauCeti.greatCircle p (fin2Perp p) (inner_fin2Perp p) (s₁ + 2 * Real.pi) ∈ A from by
          change g (s₁ + 2 * Real.pi) ∈ A; rw [hg_2pi]; exact hs₁I.2)
        (by linarith [hs₁I.1.1, hs₂I.1.2]) (by linarith) ⟨hs₂I.1.2.le, by linarith [hs₁I.1.1]⟩
      change g Real.pi ∈ A at hmem_pi; rw [hg_neg_pi] at hmem_pi; exact hneg_not p hp hmem_pi
  have hα_gt_neg_pi : -Real.pi < α := lt_of_le_of_ne hα_ge_neg_pi fun heq ↦ hneg_not p hp (by
    have hpi : g (-Real.pi) = -p := by
      rw [← hg_2pi (-Real.pi), show -Real.pi + 2 * Real.pi = Real.pi by ring, hg_neg_pi]
    rwa [← heq, hpi] at hα_mem_A)
  have hβ_lt_pi : β < Real.pi :=
    lt_of_le_of_ne hβ_le_pi fun heq ↦ hneg_not p hp (by rwa [heq, hg_neg_pi] at hβ_mem_A)
  have hI_eq : I = Set.Icc α β := by
    refine Set.Subset.antisymm (fun s hs ↦ ⟨csInf_le hI_bdd_below hs, le_csSup hI_bdd_above hs⟩)
      fun s hs ↦ ⟨⟨lt_of_lt_of_le hα_gt_neg_pi hs.1, lt_of_le_of_lt hs.2 hβ_lt_pi⟩, ?_⟩
    rcases eq_or_lt_of_le (hα_le_zero.trans hzero_le_β) with heq | hlt
    · have hs_eq : s = α := le_antisymm (heq ▸ hs.2) hs.1; rwa [hs_eq]
    · exact greatCircle_mem_of_isSphericalConvex hA_conv (inner_fin2Perp p) hα_mem_A hβ_mem_A hlt
        hlen_lt hs
  let m := (α + β) / 2; let r := (β - α) / 2
  have hr_nn : 0 ≤ r := by dsimp only [r]; linarith
  have hr_lt_pi_half : r < Real.pi / 2 := by dsimp only [r]; linarith
  refine ⟨(g m : E₂), Real.cos r, ?_⟩
  ext q; rw [Metric.mem_closedSphericalCap]; by_cases hq_neg : q = -p
  · subst hq_neg; refine iff_of_false (hneg_not p hp) (not_le.2 ?_)
    have hinner : ⟪((-p : Metric.sphere (0 : E₂) 1) : E₂), (g m : E₂)⟫ = -Real.cos m := by
      rw [coe_neg_sphere, inner_neg_left]
      have h0m := TauCeti.inner_greatCircle p (fin2Perp p) (inner_fin2Perp p) 0 m
      rw [TauCeti.greatCircle_zero, zero_sub, Real.cos_neg] at h0m; rw [h0m]
    rw [hinner]
    have hcos_gt : Real.cos (Real.pi - r) < Real.cos |m| :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg m) (by linarith)
        (by rw [abs_lt]; dsimp only [m, r]; constructor <;> linarith)
    rw [Real.cos_pi_sub, Real.cos_abs] at hcos_gt; linarith
  · obtain ⟨s, hs_oo, rfl⟩ := exists_greatCircle_eq_of_ne_neg p q hq_neg
    rw [TauCeti.inner_greatCircle, show g s ∈ A ↔ s ∈ Set.Icc α β from by
        rw [← hI_eq]; exact ⟨fun h ↦ ⟨hs_oo, h⟩, fun h ↦ h.2⟩,
      show s ∈ Set.Icc α β ↔ |s - m| ≤ r from by
        rw [abs_le]; dsimp only [m, r]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith]
    have hcos_gt : ∀ u : ℝ, r < u → u ≤ Real.pi → Real.cos u < Real.cos r :=
      fun u hu1 hu2 ↦ Real.cos_lt_cos_of_nonneg_of_le_pi hr_nn hu2 hu1
    refine ⟨fun hsm ↦ ?_, fun hcos ↦ ?_⟩
    · rw [← Real.cos_abs (s - m)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hsm
    · by_contra hgt; push Not at hgt
      by_cases hsm_pi : |s - m| ≤ Real.pi
      · have hlt := hcos_gt |s - m| hgt hsm_pi; rw [Real.cos_abs] at hlt; linarith
      · push Not at hsm_pi; rcases lt_or_ge (s - m) 0 with hneg | hpos
        · have h2 : s - m + 2 * Real.pi ≤ Real.pi := by
            have := (lt_abs.1 hsm_pi).resolve_left (by linarith); linarith
          have hlt := hcos_gt (s - m + 2 * Real.pi)
            (by dsimp only [m, r]; linarith [hs_oo.1, hβ_lt_pi]) h2
          rw [show s - m + 2 * Real.pi = (s - m) + 2 * Real.pi by ring,
            Real.cos_add_two_pi] at hlt; linarith
        · have h2 : 2 * Real.pi - (s - m) ≤ Real.pi := by
            have := (lt_abs.1 hsm_pi).resolve_right (by linarith); linarith
          have hlt := hcos_gt (2 * Real.pi - (s - m))
            (by dsimp only [m, r]; linarith [hs_oo.2, hα_gt_neg_pi]) h2
          rw [← Real.cos_neg (2 * Real.pi - (s - m)),
            show -(2 * Real.pi - (s - m)) = (s - m) - 2 * Real.pi by ring,
            Real.cos_sub_two_pi] at hlt; linarith

/-- Every closed spherically convex subset of `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` is
a spherical cap. -/
theorem isSphericalCap_of_isClosed_isSphericalConvex_euclideanFinTwo
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hA_closed : IsClosed A) (hA_conv : Metric.IsSphericalConvex A) : IsSphericalCap A :=
  (isClosedSphericalCap_of_isClosed_isSphericalConvex_euclideanFinTwo A hA_closed
    hA_conv).isSphericalCap

/-- Non-rigidity `(D₇)` fails for angular halfspace depth in dimension `d = 2`. -/
theorem not_satisfiesNonRigidity_angularHalfspaceDepth_euclideanFinTwo :
    ¬ SatisfiesNonRigidity
      (ProbabilityTheory.angularHalfspaceDepth (E := EuclideanSpace ℝ (Fin 2))) := by
  rw [satisfiesNonRigidity_iff]; rintro ⟨P, _, α, _, hnot⟩
  let R := {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
    α ≤ ProbabilityTheory.angularHalfspaceDepth P x}
  have hR_closed : IsClosed R :=
    (satisfiesSphericalUSC_iff.1 angularHalfspaceDepth_satisfiesSphericalUSC P).isClosed_preimage α
  by_cases hR : R = Set.univ
  · apply hnot; rw [isClosedSphericalCap_iff,
      show {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        α ≤ ProbabilityTheory.angularHalfspaceDepth P x} = R from rfl, hR,
      ← Metric.closedSphericalCap_eq_univ_of_le_neg_one (eLast 2) le_rfl]
    exact ⟨(eLast 2 : EuclideanSpace ℝ (Fin 2)), -1, rfl⟩
  · exact hnot (isClosedSphericalCap_of_isClosed_isSphericalConvex_euclideanFinTwo R hR_closed
      (ProbabilityTheory.isSphericalConvex_angularHalfspaceRegion_of_ne_univ hR))

end DimensionalScope

end Papers.arxiv_2402_08285
