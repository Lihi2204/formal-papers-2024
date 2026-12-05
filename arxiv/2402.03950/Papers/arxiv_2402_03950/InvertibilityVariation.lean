module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Schulz, "Banach algebra mappings
   preserving the invertibility of linear pencils", arXiv:2402.03950,
   https://arxiv.org/abs/2402.03950, DOI: https://doi.org/10.1016/j.laa.2024.03.017. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.SocleTrace
public import PaperLib.Analysis.BanachAlgebra.SpectralRank
public import PaperLib.Analysis.BanachAlgebra.SpectralVariation

/-!
# Variation of Elements in Terms of Invertibility

Formalization of Section 2 (*Variation of elements in terms of invertibility*) of Francois Schulz,
"Banach algebra mappings preserving the invertibility of linear pencils" (`arXiv:2402.03950`,
DOI `10.1016/j.laa.2024.03.017`).

We establish characterizations of the Jacobson radical and uniqueness principles for elements
whose additive translates share the same invertibility behavior across all elements, all
invertible elements, or all spectral rank-one elements of a semisimple complex unital Banach
algebra (with essential socle in the rank-one case).

## Main declarations

* `Papers.arxiv_2402_03950.mem_jacobson_iff_forall_isUnit_add`: an element `x` lies in the
  Jacobson radical iff `x + y` is invertible for every invertible `y`.
* `Papers.arxiv_2402_03950.eq_of_forall_isUnit_add_iff`: in a semisimple complex unital Banach
  algebra, two elements whose translates by every unit have identical invertibility are equal.
* `Papers.arxiv_2402_03950.eq_of_forall_add_isUnit_iff`: in a semisimple complex unital Banach
  algebra, two elements whose translates by every algebra element have identical invertibility
  are equal.
* `Papers.arxiv_2402_03950.socleTrace_nondegenerate`: non-degeneracy of the Aupetit–Mouton
  generalized trace on the socle of a semisimple complex unital Banach algebra.
* `Papers.arxiv_2402_03950.eq_of_forall_spectralRank_one_add_isUnit_iff`: in a semisimple
  complex unital Banach algebra with essential socle, two units whose translates by every
  spectral rank-one element have identical invertibility are equal.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2402.03950`):
* `\label{prop1}`: `Papers.arxiv_2402_03950.mem_jacobson_iff_forall_isUnit_add`.
* `\label{prop2}`: `Papers.arxiv_2402_03950.eq_of_forall_add_isUnit_iff`.
* `\label{thrm1}`: `Papers.arxiv_2402_03950.eq_of_forall_isUnit_add_iff`.
* `\label{trprop}`: `Papers.arxiv_2402_03950.socleTrace_nondegenerate`.
* `\label{prop3}`: `Papers.arxiv_2402_03950.eq_of_forall_spectralRank_one_add_isUnit_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_03950

open Filter Metric Set Topology
open BanachAlgebra
open scoped ENNReal NNReal

section InvertibilityVariation

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-! ### Spectral and unit helpers -/

private lemma isUnit_algebraMap_add_of_gelfandRadius_lt {x : A} {c : ℂ}
    (hc : gelfandRadius x < ‖c‖) : IsUnit (algebraMap ℂ A c + x) := by
  have hc_pos : 0 < ‖c‖ := (gelfandRadius_nonneg x).trans_lt hc
  have hc0 : c ≠ 0 := norm_pos_iff.mp hc_pos
  have hlt : gelfandRadius ((-c⁻¹) • x) < 1 := by
    rw [gelfandRadius_smul, norm_neg, norm_inv, inv_mul_lt_iff₀ hc_pos, mul_one]
    exact hc
  have hfac : algebraMap ℂ A c + x = algebraMap ℂ A c * (1 - (-c⁻¹) • x) := by
    rw [mul_sub, mul_one, ← Algebra.smul_def, smul_smul, mul_neg, mul_inv_cancel₀ hc0,
      neg_smul, one_smul, sub_neg_eq_add]
  rw [hfac]
  exact ((Units.mk0 c hc0).isUnit.map (algebraMap ℂ A)).mul
    (isUnit_one_sub_of_gelfandRadius_lt_one hlt)

private lemma norm_le_gelfandRadius_of_mem_spectrum {x : A} {c : ℂ}
    (hc : c ∈ spectrum ℂ x) : ‖c‖ ≤ gelfandRadius x := by
  have hle : (‖c‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ x := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ x) ↦ (‖z‖₊ : ℝ≥0∞)) c hc
  rwa [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg x)] at hle

private lemma gelfandRadius_le_of_forall_mem_spectrum {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ c ∈ spectrum ℂ x, ‖c‖ ≤ M) : gelfandRadius x ≤ M := by
  have hle : spectralRadius ℂ x ≤ ENNReal.ofReal M := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun c hc ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (h c hc)
  rwa [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_le_ofReal_iff hM] at hle

/-! ### Radical characterization by invertibility of translates -/

/-- In a complex unital Banach algebra `A`, an element `x` belongs to the Jacobson radical
`Ring.jacobson A` if and only if `x + y` is a unit for every unit `y : A`. -/
theorem mem_jacobson_iff_forall_isUnit_add {x : A} :
    x ∈ Ring.jacobson A ↔ ∀ y : A, IsUnit y → IsUnit (x + y) := by
  constructor
  · rintro hx _ ⟨u, rfl⟩
    have hfac : x + (u : A) = (u : A) * (1 - (-(↑u⁻¹ : A)) * x) := by
      rw [mul_sub, mul_one, neg_mul, mul_neg, sub_neg_eq_add, ← mul_assoc, Units.mul_inv,
        one_mul, add_comm]
    rw [hfac]
    exact u.isUnit.mul ((mem_jacobson_iff_forall_isUnit_one_sub_mul.mp hx) (-(↑u⁻¹ : A)))
  · intro hx
    have hunit_qn : ∀ u : Aˣ, IsQuasinilpotent ((u : A) * x) := fun u ↦
      isQuasinilpotent_iff_spectrum_subset_singleton_zero.mpr fun c hc ↦ by
        by_contra hc0
        rw [spectrum.mem_iff] at hc
        apply hc
        have hfac : algebraMap ℂ A c - (u : A) * x =
            (-(u : A)) * (x + algebraMap ℂ A (-c) * (↑u⁻¹ : A)) := by
          rw [neg_mul, mul_add, neg_add, ← mul_assoc, ← Algebra.commutes, mul_assoc,
            Units.mul_inv, mul_one, map_neg, neg_neg, sub_eq_neg_add]
        rw [hfac]
        exact u.isUnit.neg.mul (hx _
          (((Units.mk0 (-c) (neg_ne_zero.mpr hc0)).isUnit.map (algebraMap ℂ A)).mul u⁻¹.isUnit))
    rw [mem_jacobson_iff_forall_isQuasinilpotent_mul]
    intro w
    rw [isQuasinilpotent_iff]
    let f : ℂ → A := fun z ↦ (algebraMap ℂ A z + w) * x
    let R : ℝ := gelfandRadius w + 1
    have hR : 0 < R := by linarith [gelfandRadius_nonneg w]
    have hf : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) R) :=
      (((Algebra.linearMap ℂ A).toContinuousLinearMap.differentiable.add_const w).mul_const x
        ).diffContOnCl
    have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) R), gelfandRadius (f z) ≤ 0 := by
      intro z hz
      have hz_norm : ‖z‖ = R := by
        simpa [Metric.mem_sphere, dist_zero_right] using frontier_ball_subset_sphere hz
      have hgt : gelfandRadius w < ‖z‖ := by linarith
      obtain ⟨u, hu⟩ := isUnit_algebraMap_add_of_gelfandRadius_lt hgt
      have hqn : IsQuasinilpotent (f z) := by simpa [f, hu] using hunit_qn u
      rw [isQuasinilpotent_iff.mp hqn]
    have hle := gelfandRadius_le_of_forall_mem_frontier_le Metric.isBounded_ball hf le_rfl
      hfront (subset_closure (Metric.mem_ball_self hR))
    exact le_antisymm (by simpa [f] using hle) (gelfandRadius_nonneg _)

/-! ### Variation by units and arbitrary elements -/

private lemma mem_spectrum_add_iff_of_gelfandRadius_lt {a b : A}
    (h : ∀ x : A, IsUnit x → (IsUnit (x + a) ↔ IsUnit (x + b))) {x : A} {c : ℂ}
    (hc : gelfandRadius x < ‖c‖) :
    c ∈ spectrum ℂ (x + a) ↔ c ∈ spectrum ℂ (x + b) := by
  have hunit : IsUnit (algebraMap ℂ A (-c) + x) :=
    isUnit_algebraMap_add_of_gelfandRadius_lt (by simpa [norm_neg] using hc)
  have hiff := h (algebraMap ℂ A (-c) + x) hunit
  have hrew : ∀ y : A, algebraMap ℂ A (-c) + x + y = -(algebraMap ℂ A c - (x + y)) := fun y ↦ by
    rw [map_neg, neg_sub, sub_eq_neg_add, add_assoc]
  rw [hrew a, hrew b, IsUnit.neg_iff, IsUnit.neg_iff] at hiff
  simp only [spectrum.mem_iff, hiff]

private lemma gelfandRadius_add_le_max_of_forall_isUnit_add_iff {a b : A}
    (h : ∀ x : A, IsUnit x → (IsUnit (x + a) ↔ IsUnit (x + b))) (x : A) :
    gelfandRadius (x + a) ≤ max (gelfandRadius x) (gelfandRadius (x + b)) := by
  refine gelfandRadius_le_of_forall_mem_spectrum
    ((gelfandRadius_nonneg x).trans (le_max_left _ _)) fun c hc ↦ ?_
  by_contra hgt
  push Not at hgt
  have hcx : gelfandRadius x < ‖c‖ := (le_max_left _ _).trans_lt hgt
  have hcb : c ∈ spectrum ℂ (x + b) :=
    (mem_spectrum_add_iff_of_gelfandRadius_lt h hcx).mp hc
  have hle : ‖c‖ ≤ gelfandRadius (x + b) := norm_le_gelfandRadius_of_mem_spectrum hcb
  exact (hle.trans (le_max_right _ _)).not_gt hgt

private lemma gelfandRadius_add_right_le_max_of_forall_isUnit_add_iff {a b : A}
    (h : ∀ x : A, IsUnit x → (IsUnit (x + a) ↔ IsUnit (x + b))) (x : A) :
    gelfandRadius (x + b) ≤ max (gelfandRadius x) (gelfandRadius (x + a)) :=
  gelfandRadius_add_le_max_of_forall_isUnit_add_iff (fun y hy ↦ (h y hy).symm) x

private lemma gelfandRadius_induction_step {a b : A}
    (h : ∀ x : A, IsUnit x → (IsUnit (x + a) ↔ IsUnit (x + b))) {q : A}
    (hq : IsQuasinilpotent q) (n : ℕ) :
    max (gelfandRadius ((n + 1 : ℕ) • (b - a) + q))
      (gelfandRadius ((n + 1 : ℕ) • b - n • a + q)) ≤ ‖b‖ + ‖q‖ := by
  induction n with
  | zero =>
    have hbq : gelfandRadius (b + q) ≤ ‖b‖ + ‖q‖ :=
      (gelfandRadius_le_norm (b + q)).trans (norm_add_le b q)
    have hbaq : gelfandRadius (b - a + q) ≤ gelfandRadius (b + q) := by
      have h1 := gelfandRadius_add_le_max_of_forall_isUnit_add_iff h (-(b + q))
      have hxa : -(b + q) + a = -(b - a + q) := by abel
      have hxb : -(b + q) + b = -q := by abel
      rw [hxa, hxb, gelfandRadius_neg, gelfandRadius_neg, gelfandRadius_neg,
        isQuasinilpotent_iff.mp hq, max_eq_left (gelfandRadius_nonneg _)] at h1
      exact h1
    simpa [one_smul, zero_smul] using max_le (hbaq.trans hbq) hbq
  | succ k ih =>
    have ih₁ : gelfandRadius ((k + 1 : ℕ) • (b - a) + q) ≤ ‖b‖ + ‖q‖ :=
      (le_max_left _ _).trans ih
    have ih₂ : gelfandRadius ((k + 1 : ℕ) • b - k • a + q) ≤ ‖b‖ + ‖q‖ :=
      (le_max_right _ _).trans ih
    have hstep₂ : gelfandRadius ((k + 2 : ℕ) • b - (k + 1 : ℕ) • a + q) ≤ ‖b‖ + ‖q‖ := by
      have h1 := gelfandRadius_add_right_le_max_of_forall_isUnit_add_iff h
        ((k + 1 : ℕ) • (b - a) + q)
      have hxb : (k + 1 : ℕ) • (b - a) + q + b = (k + 2 : ℕ) • b - (k + 1 : ℕ) • a + q := by
        simp only [smul_sub, succ_nsmul]; abel
      have hxa : (k + 1 : ℕ) • (b - a) + q + a = (k + 1 : ℕ) • b - k • a + q := by
        simp only [smul_sub, succ_nsmul]; abel
      rw [hxb, hxa] at h1
      exact h1.trans (max_le ih₁ ih₂)
    have hstep₁ : gelfandRadius ((k + 2 : ℕ) • (b - a) + q) ≤ ‖b‖ + ‖q‖ := by
      have h1 := gelfandRadius_add_le_max_of_forall_isUnit_add_iff h
        (-((k + 2 : ℕ) • b - (k + 1 : ℕ) • a + q))
      have hxa : -((k + 2 : ℕ) • b - (k + 1 : ℕ) • a + q) + a =
          -((k + 2 : ℕ) • (b - a) + q) := by
        simp only [smul_sub, succ_nsmul]; abel
      have hxb : -((k + 2 : ℕ) • b - (k + 1 : ℕ) • a + q) + b =
          -((k + 1 : ℕ) • (b - a) + q) := by
        simp only [smul_sub, succ_nsmul]; abel
      rw [hxa, hxb, gelfandRadius_neg, gelfandRadius_neg, gelfandRadius_neg] at h1
      exact h1.trans (max_le hstep₂ ih₁)
    exact max_le hstep₁ hstep₂

omit [CompleteSpace A] in
private lemma forall_isUnit_add_smul_iff {a b : A}
    (h : ∀ x : A, IsUnit x → (IsUnit (x + a) ↔ IsUnit (x + b))) (c : ℂ) :
    ∀ x : A, IsUnit x → (IsUnit (x + c • a) ↔ IsUnit (x + c • b)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · intro x _; simp
  · intro x hx
    have hcu : IsUnit (algebraMap ℂ A c) := (Units.mk0 c hc).isUnit.map (algebraMap ℂ A)
    have hcinvu : IsUnit (algebraMap ℂ A c⁻¹) :=
      (Units.mk0 c⁻¹ (inv_ne_zero hc)).isUnit.map (algebraMap ℂ A)
    have hcx : IsUnit (c⁻¹ • x) := by
      rw [Algebra.smul_def]
      exact hcinvu.mul hx
    have hiff := h (c⁻¹ • x) hcx
    have hmul : ∀ y : A, IsUnit (x + c • y) ↔ IsUnit (c⁻¹ • x + y) := fun y ↦ by
      have heq : x + c • y = algebraMap ℂ A c * (c⁻¹ • x + y) := by
        rw [mul_add, ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hc,
          one_smul]
      rw [heq]
      exact ⟨fun hu ↦ by
        have := hcinvu.mul hu
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this,
        fun hu ↦ hcu.mul hu⟩
    rw [hmul a, hmul b]
    exact hiff

private lemma gelfandRadius_smul_sub_add_le {a b : A}
    (h : ∀ x : A, IsUnit x → (IsUnit (x + a) ↔ IsUnit (x + b))) {q : A}
    (hq : IsQuasinilpotent q) (c : ℂ) :
    gelfandRadius (c • (b - a) + q) ≤ ‖q‖ := by
  have hbound : ∀ n : ℕ, gelfandRadius (c • (b - a) + q) ≤ ‖c • b‖ / ((n : ℝ) + 1) + ‖q‖ := by
    intro n
    have hqn : IsQuasinilpotent (((n + 1 : ℕ) : ℂ) • q) := hq.smul _
    have hE2 := (le_max_left _ _).trans
      (gelfandRadius_induction_step (forall_isUnit_add_smul_iff h c) hqn n)
    have hrew : (n + 1 : ℕ) • (c • b - c • a) + ((n + 1 : ℕ) : ℂ) • q =
        ((n + 1 : ℕ) : ℂ) • (c • (b - a) + q) := by
      rw [← smul_sub, ← Nat.cast_smul_eq_nsmul ℂ, ← smul_add]
    rw [hrew, gelfandRadius_smul, norm_smul (((n + 1 : ℕ) : ℂ)) q] at hE2
    have hnorm_nat : ‖((n + 1 : ℕ) : ℂ)‖ = (n : ℝ) + 1 := by
      rw [Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    rw [hnorm_nat] at hE2
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiv := div_le_div_of_nonneg_right hE2 hpos.le
    rw [mul_div_cancel_left₀ _ hpos.ne', add_div, mul_div_cancel_left₀ _ hpos.ne'] at hdiv
    exact hdiv
  have hlim : Tendsto (fun n : ℕ ↦ ‖c • b‖ / ((n : ℝ) + 1) + ‖q‖) atTop (𝓝 (0 + ‖q‖)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have hdiv : Tendsto (fun n : ℕ ↦ ‖c • b‖ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul ‖c • b‖
    exact hdiv.add tendsto_const_nhds
  rw [zero_add] at hlim
  exact ge_of_tendsto' hlim hbound

/-- In a Jacobson-semisimple complex unital Banach algebra `A`, if two elements `a` and `b`
satisfy `IsUnit (x + a) ↔ IsUnit (x + b)` for every unit `x : A`, then `a = b`. -/
theorem eq_of_forall_isUnit_add_iff (hJ : Ring.jacobson A = ⊥) {a b : A}
    (h : ∀ x : A, IsUnit x → (IsUnit (x + a) ↔ IsUnit (x + b))) : a = b := by
  have hmem : b - a ∈ Ring.jacobson A := by
    rw [mem_jacobson_iff_forall_isQuasinilpotent_add]
    intro q hq
    let f : ℂ → A := fun c ↦ c • (b - a) + q
    have hf : Differentiable ℂ f := (differentiable_id.smul_const (b - a)).add_const q
    have hconst := gelfandRadius_eq_of_differentiable_of_le hf
      (gelfandRadius_smul_sub_add_le h hq) 1 0
    rw [isQuasinilpotent_iff]
    simpa [f, isQuasinilpotent_iff.mp hq] using hconst
  rw [hJ, Submodule.mem_bot] at hmem
  exact (sub_eq_zero.mp hmem).symm

/-- In a Jacobson-semisimple complex unital Banach algebra `A`, if two elements `a` and `b`
satisfy `IsUnit (x + a) ↔ IsUnit (x + b)` for every `x : A`, then `a = b`. -/
theorem eq_of_forall_add_isUnit_iff (hJ : Ring.jacobson A = ⊥) {a b : A}
    (h : ∀ x : A, IsUnit (x + a) ↔ IsUnit (x + b)) : a = b :=
  eq_of_forall_isUnit_add_iff hJ fun x _ ↦ h x

/-! ### Non-degeneracy of the trace and variation by rank-one elements -/

/-- Non-degeneracy of the generalized trace `BanachAlgebra.socleTrace` on a Jacobson-semisimple
complex unital Banach algebra `A`: if `socleTrace (x * a) = 0` for all `a ∈ TauCeti.socle A A`,
then `x` left-annihilates `TauCeti.socle A A`, and moreover `x = 0` whenever
`x ∈ TauCeti.socle A A`. -/
theorem socleTrace_nondegenerate (hJ : Ring.jacobson A = ⊥) {x : A}
    (h : ∀ a ∈ TauCeti.socle A A, socleTrace (x * a) = 0) :
    (∀ a ∈ TauCeti.socle A A, x * a = 0) ∧ (x ∈ TauCeti.socle A A → x = 0) :=
  ⟨forall_mul_eq_zero_of_forall_socleTrace_mul_eq_zero hJ h,
    fun hx ↦ eq_zero_of_mem_socle_of_forall_socleTrace_mul_eq_zero hJ hx h⟩

omit [CompleteSpace A] in
private lemma isUnit_one_sub_smul_mul_iff_of_spectralRank_one {a b : A} (ua ub : Aˣ)
    (ha : (ua : A) = a) (hb : (ub : A) = b)
    (h : ∀ x : A, spectralRank x = 1 → (IsUnit (x + a) ↔ IsUnit (x + b)))
    {x : A} (hx : spectralRank x = 1) (α : ℂ) :
    IsUnit (1 - α • ((↑ua⁻¹ : A) * x)) ↔ IsUnit (1 - α • ((↑ub⁻¹ : A) * x)) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · have hneg : -α ≠ 0 := neg_ne_zero.mpr hα
    have hrank : spectralRank ((-α) • x) = 1 := by
      rw [spectralRank_smul_of_ne_zero hneg, hx]
    have hiff := h ((-α) • x) hrank
    have hfac : ∀ (u : Aˣ) (y : A), (u : A) = y →
        (IsUnit (1 - α • ((↑u⁻¹ : A) * x)) ↔ IsUnit ((-α) • x + y)) := fun u y huy ↦ by
      have heq : 1 - α • ((↑u⁻¹ : A) * x) = (↑u⁻¹ : A) * ((-α) • x + y) := by
        rw [← huy, mul_add, mul_smul_comm, neg_smul, Units.inv_mul, add_comm, ← sub_eq_add_neg]
      rw [heq]
      exact ⟨fun hu ↦ by
        have := u.isUnit.mul hu
        rwa [← mul_assoc, Units.mul_inv, one_mul] at this,
        fun hu ↦ u⁻¹.isUnit.mul hu⟩
    rw [hfac ua a ha, hfac ub b hb]
    exact hiff

omit [CompleteSpace A] in
private lemma spectrum_sdiff_zero_inv_mul_eq {a b : A} (ua ub : Aˣ)
    (ha : (ua : A) = a) (hb : (ub : A) = b)
    (h : ∀ x : A, spectralRank x = 1 → (IsUnit (x + a) ↔ IsUnit (x + b)))
    {x : A} (hx : spectralRank x = 1) :
    spectrum ℂ ((↑ua⁻¹ : A) * x) \ {0} = spectrum ℂ ((↑ub⁻¹ : A) * x) \ {0} := by
  ext c
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_congr_left_iff]
  intro hc0
  have hspec : ∀ y : A, c ∈ spectrum ℂ y ↔ ¬IsUnit (1 - c⁻¹ • y) := fun y ↦ by
    rw [spectrum.mem_iff]
    have hcu : IsUnit (algebraMap ℂ A c) := (Units.mk0 c hc0).isUnit.map (algebraMap ℂ A)
    have hcinvu : IsUnit (algebraMap ℂ A c⁻¹) :=
      (Units.mk0 c⁻¹ (inv_ne_zero hc0)).isUnit.map (algebraMap ℂ A)
    have heq : algebraMap ℂ A c - y = algebraMap ℂ A c * (1 - c⁻¹ • y) := by
      rw [mul_sub, mul_one, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    rw [heq]
    exact not_congr ⟨fun hu ↦ by
      have := hcinvu.mul hu
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul] at this,
      fun hu ↦ hcu.mul hu⟩
  rw [hspec, hspec]
  exact not_congr (isUnit_one_sub_smul_mul_iff_of_spectralRank_one ua ub ha hb h hx c⁻¹)

private lemma socleTrace_inv_mul_eq_of_spectralRank_one (hJ : Ring.jacobson A = ⊥) {a b : A}
    (ua ub : Aˣ) (ha : (ua : A) = a) (hb : (ub : A) = b)
    (h : ∀ x : A, spectralRank x = 1 → (IsUnit (x + a) ↔ IsUnit (x + b)))
    {x : A} (hx : spectralRank x = 1) :
    socleTrace ((↑ua⁻¹ : A) * x) = socleTrace ((↑ub⁻¹ : A) * x) := by
  have h1a : spectralRank ((↑ua⁻¹ : A) * x) = 1 := by rw [spectralRank_unit_mul, hx]
  have h1b : spectralRank ((↑ub⁻¹ : A) * x) = 1 := by rw [spectralRank_unit_mul, hx]
  have hspec_eq := spectrum_sdiff_zero_inv_mul_eq ua ub ha hb h hx
  rcases Set.eq_empty_or_nonempty (spectrum ℂ ((↑ua⁻¹ : A) * x) \ {0}) with hemp | ⟨c, hc⟩
  · have hemp' : spectrum ℂ ((↑ub⁻¹ : A) * x) \ {0} = ∅ := hspec_eq.symm.trans hemp
    rw [socleTrace_eq_zero_of_spectralRank_eq_one hJ h1a hemp,
      socleTrace_eq_zero_of_spectralRank_eq_one hJ h1b hemp']
  · have hle : (spectrum ℂ ((↑ua⁻¹ : A) * x) \ {0}).encard ≤ 1 := by
      simpa only [h1a] using encard_spectrum_self_sdiff_zero_le_spectralRank ((↑ua⁻¹ : A) * x)
    have hsub : (spectrum ℂ ((↑ua⁻¹ : A) * x) \ {0}).Subsingleton :=
      Set.encard_le_one_iff_subsingleton.mp hle
    have hsing : spectrum ℂ ((↑ua⁻¹ : A) * x) \ {0} = {c} := hsub.eq_singleton_of_mem hc
    have hsing' : spectrum ℂ ((↑ub⁻¹ : A) * x) \ {0} = {c} := hspec_eq.symm.trans hsing
    rw [socleTrace_eq_of_spectralRank_eq_one hJ h1a hsing,
      socleTrace_eq_of_spectralRank_eq_one hJ h1b hsing']

/-- In a Jacobson-semisimple complex unital Banach algebra `A` whose socle `TauCeti.socle A A` is
an essential left ideal, if two units `a` and `b` satisfy `IsUnit (x + a) ↔ IsUnit (x + b)` for
every spectral rank-one element `x : A`, then `a = b`. -/
theorem eq_of_forall_spectralRank_one_add_isUnit_iff (hJ : Ring.jacobson A = ⊥)
    (hess : TauCeti.IsEssential (TauCeti.socle A A)) {a b : A} (ha : IsUnit a) (hb : IsUnit b)
    (h : ∀ x : A, spectralRank x = 1 → (IsUnit (x + a) ↔ IsUnit (x + b))) : a = b := by
  obtain ⟨ua, hua⟩ := ha
  obtain ⟨ub, hub⟩ := hb
  have htr : ∀ y ∈ TauCeti.socle A A, socleTrace (((↑ua⁻¹ : A) - (↑ub⁻¹ : A)) * y) = 0 := by
    intro y hy
    refine Submodule.span_induction
      (p := fun z _ ↦ socleTrace (((↑ua⁻¹ : A) - (↑ub⁻¹ : A)) * z) = 0) ?_ ?_ ?_ ?_
      ((mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mp hy)
    · rintro z ⟨p, hp, hzp⟩
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [mul_zero, socleTrace_zero]
      · have hz1 : spectralRank z = 1 :=
          (spectralRank_eq_one_iff hJ).mpr ⟨hz0, p, hp, hzp⟩
        have hzS : z ∈ TauCeti.socle A A :=
          (mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mpr
            (Submodule.subset_span ⟨p, hp, hzp⟩)
        rw [sub_mul, socleTrace_sub hJ (Ideal.mul_mem_left (TauCeti.socle A A) _ hzS)
          (Ideal.mul_mem_left (TauCeti.socle A A) _ hzS),
          socleTrace_inv_mul_eq_of_spectralRank_one hJ ua ub hua hub h hz1, sub_self]
    · rw [mul_zero, socleTrace_zero]
    · intro u v hu hv htr_u htr_v
      have huS : u ∈ TauCeti.socle A A :=
        (mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mpr hu
      have hvS : v ∈ TauCeti.socle A A :=
        (mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mpr hv
      rw [mul_add, socleTrace_add hJ (Ideal.mul_mem_left (TauCeti.socle A A) _ huS)
        (Ideal.mul_mem_left (TauCeti.socle A A) _ hvS), htr_u, htr_v, add_zero]
    · intro c u hu htr_u
      have huS : u ∈ TauCeti.socle A A :=
        (mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mpr hu
      rw [mul_smul_comm, socleTrace_smul hJ (Ideal.mul_mem_left (TauCeti.socle A A) _ huS),
        htr_u, mul_zero]
  have hann : ∀ y ∈ TauCeti.socle A A, ((↑ua⁻¹ : A) - (↑ub⁻¹ : A)) * y = 0 :=
    (socleTrace_nondegenerate hJ htr).1
  have hsub0 : (↑ua⁻¹ : A) - (↑ub⁻¹ : A) = 0 :=
    (isEssential_socle_iff_forall_mul_eq_zero hJ).mp hess _ hann
  have hinv_eq : ua⁻¹ = ub⁻¹ := Units.ext (sub_eq_zero.mp hsub0)
  have hu_eq : ua = ub := inv_injective hinv_eq
  rw [← hua, ← hub, hu_eq]

end InvertibilityVariation

end Papers.arxiv_2402_03950
