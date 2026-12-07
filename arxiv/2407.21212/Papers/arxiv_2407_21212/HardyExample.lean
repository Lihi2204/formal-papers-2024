module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iván Jiménez and Dragan Vukotić, "Non-normable spaces of analytic functions",
arXiv:2407.21212 (v2), https://arxiv.org/abs/2407.21212v2. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2407_21212.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Hardy Space Counterexample to the Triangle Inequality ($0 < p < 1$)

Formalizes Section 3.1 of Iván Jiménez and Dragan Vukotić,
*Non-normable spaces of analytic functions* (`arXiv:2407.21212v2`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Sharp Hardy-bound threshold $(1 - z)^{-1} \in H^p(\mathbb{D}) \iff p < 1$ ($0 < p$) and
  construction of the canonical $H^p(\mathbb{D})$ functions $h(z) = (1 - z)^{-1}$,
  $f(z) = (1 + z) / (1 - z)$, and $g(z) = -f(-z) = -(1 - z) / (1 + z)$ in
  `Complex.DiskHardySpace p` for $0 < p < 1$.
* Explicit failure of the triangle inequality $\|f + g\|_{H^p} > \|f\|_{H^p} + \|g\|_{H^p}$
  ( in Section 3.1) via the boundary radial-mean limit for
  $\varphi(z) / (1 - z)$ and squaring-composition invariance.
* The concluding remark in Section 3.1 that the naive pair $h(z) = (1 - z)^{-1}$ and
  $k(z) = -h(-z)$ satisfies exact equality $\|h + k\|_{H^p} = \|h\|_{H^p} + \|k\|_{H^p}$.

## Main declarations

* `Papers.arxiv_2407_21212.hardyAdd`: pointwise addition on `Complex.DiskHardySpace p` for
  $0 < p$ (lifting addition from `PolydiscHardy p 1`).
* `Papers.arxiv_2407_21212.satisfiesHardyBound_recipOneSub_iff`,
  `Papers.arxiv_2407_21212.hardyRecipOneSub`: sharp threshold $p < 1$ and the element
  $h(z) = (1 - z)^{-1}$ in `Complex.DiskHardySpace p` ($0 < p < 1$).
* `Papers.arxiv_2407_21212.differentiableOn_one_add_div_one_sub`,
  `Papers.arxiv_2407_21212.satisfiesHardyBound_one_add_div_one_sub`,
  `Papers.arxiv_2407_21212.hardyExampleF`, `Papers.arxiv_2407_21212.hardyExampleG`:
  the functions $f(z) = (1 + z) / (1 - z)$ and $g(z) = -f(-z)$ in `Complex.DiskHardySpace p`
  ($0 < p < 1$).
* `Papers.arxiv_2407_21212.norm_hardyExampleG_eq`,
  `Papers.arxiv_2407_21212.hardyExampleF_add_hardyExampleG_apply_of_mem`:
  reflection quasi-norm symmetry $\|g\|_{H^p} = \|f\|_{H^p}$ and the algebraic identity
  $(f + g)(z) = 4z / (1 - z^2)$ on $\mathbb{D}$.
* `Papers.arxiv_2407_21212.hardy_triangle_inequality_fails`,
  `Papers.arxiv_2407_21212.hardy_triangle_inequality_fails_exists`: strict failure of the
  triangle inequality $\|f\|_{H^p} + \|g\|_{H^p} < \|f + g\|_{H^p}$.
* `Papers.arxiv_2407_21212.hardyCounterRemarkK`,
  `Papers.arxiv_2407_21212.norm_hardyCounterRemarkK_eq`,
  `Papers.arxiv_2407_21212.hardyCounterRemark_norm_add_eq`: exact triangle equality
  $\|h + k\|_{H^p} = \|h\|_{H^p} + \|k\|_{H^p}$ for $h(z) = (1 - z)^{-1}$ and $k(z) = -h(-z)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.21212v2`, Section 3.1,
):
*  (Section 3.1):
  `Papers.arxiv_2407_21212.satisfiesHardyBound_recipOneSub_iff`,
  `Papers.arxiv_2407_21212.hardyRecipOneSub`,
  `Papers.arxiv_2407_21212.differentiableOn_one_add_div_one_sub`,
  `Papers.arxiv_2407_21212.satisfiesHardyBound_one_add_div_one_sub`,
  `Papers.arxiv_2407_21212.hardyExampleF`, `Papers.arxiv_2407_21212.hardyExampleG`,
  `Papers.arxiv_2407_21212.norm_hardyExampleG_eq`,
  `Papers.arxiv_2407_21212.hardyExampleF_add_hardyExampleG_apply_of_mem`,
  `Papers.arxiv_2407_21212.hardy_triangle_inequality_fails`,
  `Papers.arxiv_2407_21212.hardy_triangle_inequality_fails_exists`.
* Section 3.1 concluding remark:
  `Papers.arxiv_2407_21212.hardyCounterRemarkK`,
  `Papers.arxiv_2407_21212.norm_hardyCounterRemarkK_eq`,
  `Papers.arxiv_2407_21212.hardyCounterRemark_norm_add_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2407_21212

/-! ### Pointwise Addition on `DiskHardySpace p` for $0 < p$ -/

/-- Pointwise addition on `Complex.DiskHardySpace p` for any `0 < p`, defined via the canonical
identification with `PolydiscHardy p 1`. -/
def hardyAdd {p : ℝ} (hp : 0 < p) (f g : DiskHardySpace p) : DiskHardySpace p :=
  let _ : Fact (0 < p) := ⟨hp⟩
  DiskHardySpace.ofPolydisc (f.toPolydisc + g.toPolydisc)

/-- Definitional expansion of `hardyAdd`. -/
theorem hardyAdd_def {p : ℝ} [Fact (0 < p)] (hp : 0 < p) (f g : DiskHardySpace p) :
    hardyAdd hp f g = DiskHardySpace.ofPolydisc (f.toPolydisc + g.toPolydisc) := by rfl

@[simp] theorem toPolydisc_hardyAdd {p : ℝ} [Fact (0 < p)] (hp : 0 < p)
    (f g : DiskHardySpace p) :
    (hardyAdd hp f g).toPolydisc = f.toPolydisc + g.toPolydisc := by rfl

@[simp] theorem hardyAdd_apply {p : ℝ} (hp : 0 < p) (f g : DiskHardySpace p) (z : ℂ) :
    hardyAdd hp f g z = f z + g z := by
  let _ : Fact (0 < p) := ⟨hp⟩
  rw [hardyAdd_def, DiskHardySpace.ofPolydisc_apply, PolydiscHardy.add_apply,
    DiskHardySpace.apply_eq_toPolydisc, DiskHardySpace.apply_eq_toPolydisc]

/-! ### Explicit Hardy-Space Elements for $0 < p < 1$ -/

private lemma one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  intro h; rw [(sub_eq_zero.mp h).symm, mem_ball_zero_iff, norm_one] at hz; exact lt_irrefl 1 hz

private lemma one_add_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 + z ≠ 0 := by
  intro h; rw [eq_neg_of_add_eq_zero_right h, mem_ball_zero_iff, norm_neg, norm_one] at hz
  exact lt_irrefl 1 hz

private lemma one_sub_sq_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ^ 2 ≠ 0 := by
  rw [show (1 : ℂ) - z ^ 2 = (1 - z) * (1 + z) by ring]
  exact mul_ne_zero (one_sub_ne_zero_of_mem_ball hz) (one_add_ne_zero_of_mem_ball hz)

/-- Holomorphicity of the Cayley function `z ↦ (1 + z) / (1 - z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_one_add_div_one_sub :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 + z) / (1 - z)) (ball (0 : ℂ) 1) :=
  ((differentiableOn_const (1 : ℂ)).add differentiableOn_id).div
    ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id)
    fun _ hz ↦ one_sub_ne_zero_of_mem_ball hz

/-- Sharp Hardy-bound threshold for the reciprocal function $h(z) = (1 - z)^{-1}$: for $0 < p$,
`z ↦ (1 - z)⁻¹` satisfies the radial-mean $H^p(\mathbb{D})$ bound if and only if $p < 1$. -/
theorem satisfiesHardyBound_recipOneSub_iff {p : ℝ} (hp0 : 0 < p) :
    DiskHardySpace.SatisfiesHardyBound p (fun z : ℂ ↦ (1 - z)⁻¹) ↔ p < 1 :=
  DiskHardySpace.satisfiesHardyBound_inv_one_sub_iff hp0

/-- For `0 < p < 1`, the Cayley function `z ↦ (1 + z) / (1 - z)` satisfies the radial-mean
$H^p(\mathbb{D})$ bound. -/
theorem satisfiesHardyBound_one_add_div_one_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    DiskHardySpace.SatisfiesHardyBound p (fun z : ℂ ↦ (1 + z) / (1 - z)) := by
  have hinv := (satisfiesHardyBound_recipOneSub_iff hp0).mpr hp1
  rw [DiskHardySpace.satisfiesHardyBound_iff] at hinv ⊢
  rcases hinv with ⟨M, hM⟩
  refine ⟨(2 : ℝ) ^ p * M, fun r hr ↦ ?_⟩
  have hmean : DiskHardySpace.radialMean p (fun z : ℂ ↦ (1 + z) / (1 - z)) r ≤
      (2 : ℝ) ^ p * DiskHardySpace.radialMean p (fun z : ℂ ↦ (1 - z)⁻¹) r := by
    rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def,
      ← MeasureTheory.integral_const_mul]
    have hmaps : ∀ θ : AddCircle (1 : ℝ),
        (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        PolydiscHardyCore.norm_circleChar, mul_one]
      exact hr.2
    have hcont1 : Continuous (fun θ : AddCircle (1 : ℝ) ↦
        ‖((1 : ℂ) + (r : ℂ) * PolydiscHardyCore.circleChar θ) /
          (1 - (r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p) :=
      ((differentiableOn_one_add_div_one_sub.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hmaps).norm).rpow_const
        fun _ ↦ Or.inr hp0.le
    have hcont2 : Continuous (fun θ : AddCircle (1 : ℝ) ↦
        ‖((1 : ℂ) - (r : ℂ) * PolydiscHardyCore.circleChar θ)⁻¹‖ ^ p) := by
      have hdiff_inv : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (ball (0 : ℂ) 1) :=
        ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).inv
          fun _ hz ↦ one_sub_ne_zero_of_mem_ball hz
      exact ((hdiff_inv.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hmaps).norm).rpow_const
        fun _ ↦ Or.inr hp0.le
    refine MeasureTheory.integral_mono
      (hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
      fun θ ↦ ?_
    set w : ℂ := (r : ℂ) * PolydiscHardyCore.circleChar θ
    have hw_norm : ‖w‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        PolydiscHardyCore.norm_circleChar, mul_one]
    have h1w : ‖1 + w‖ ≤ 2 :=
      (norm_add_le (1 : ℂ) w).trans (by rw [norm_one, hw_norm]; linarith [hr.2])
    rw [div_eq_mul_inv, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) h1w hp0.le)
      (Real.rpow_nonneg (norm_nonneg _) p)
  exact hmean.trans (mul_le_mul_of_nonneg_left (hM r hr) (by positivity))

/-- The Hardy space element $h(z) = (1 - z)^{-1}$ in `Complex.DiskHardySpace p` for $0 < p < 1$. -/
def hardyRecipOneSub (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : DiskHardySpace p :=
  DiskHardySpace.powerSubOneOfPos p hp0 1
    (Complex.one_re.trans_lt (one_lt_one_div hp0 hp1))

/-- Definitional expansion of `hardyRecipOneSub`. -/
theorem hardyRecipOneSub_def (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    hardyRecipOneSub p hp0 hp1 =
      DiskHardySpace.powerSubOneOfPos p hp0 1
        (Complex.one_re.trans_lt (one_lt_one_div hp0 hp1)) := by rfl

@[simp] theorem hardyRecipOneSub_apply_of_mem (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyRecipOneSub p hp0 hp1 z = (1 - z)⁻¹ := by
  rw [hardyRecipOneSub_def, DiskHardySpace.powerSubOneOfPos_apply_of_mem p hp0 1 _ hz,
    Complex.cpow_neg_one]

@[simp] theorem hardyRecipOneSub_apply_of_notMem (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    hardyRecipOneSub p hp0 hp1 z = 0 :=
  (hardyRecipOneSub p hp0 hp1).eq_zero_of_notMem hz

/-- The Hardy space element $f(z) = (1 + z) / (1 - z)$ in `Complex.DiskHardySpace p` for
$0 < p < 1$. -/
def hardyExampleF (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : DiskHardySpace p :=
  DiskHardySpace.mkOfDifferentiableOn (fun z : ℂ ↦ (1 + z) / (1 - z))
    differentiableOn_one_add_div_one_sub
    (satisfiesHardyBound_one_add_div_one_sub hp0 hp1)

/-- Definitional expansion of `hardyExampleF`. -/
theorem hardyExampleF_def (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    hardyExampleF p hp0 hp1 =
      DiskHardySpace.mkOfDifferentiableOn (fun z : ℂ ↦ (1 + z) / (1 - z))
        differentiableOn_one_add_div_one_sub
        (satisfiesHardyBound_one_add_div_one_sub hp0 hp1) := by rfl

@[simp] theorem hardyExampleF_apply_of_mem (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyExampleF p hp0 hp1 z = (1 + z) / (1 - z) :=
  DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp] theorem hardyExampleF_apply_of_notMem (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    hardyExampleF p hp0 hp1 z = 0 :=
  DiskHardySpace.mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- The reflected-negated Hardy space element $g(z) = -f(-z) = -(1 - z) / (1 + z)$ in
`Complex.DiskHardySpace p` for $0 < p < 1$. -/
def hardyExampleG (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : DiskHardySpace p :=
  let _ : Fact (0 < p) := ⟨hp0⟩;
  -(DiskHardySpace.compNeg p (hardyExampleF p hp0 hp1))

/-- Identity expressing `hardyExampleG` in terms of `Complex.DiskHardySpace.compNeg`. -/
theorem hardyExampleG_eq_neg_compNeg (p : ℝ) [Fact (0 < p)] (hp0 : 0 < p) (hp1 : p < 1) :
    hardyExampleG p hp0 hp1 = -(DiskHardySpace.compNeg p (hardyExampleF p hp0 hp1)) := by rfl

@[simp] theorem hardyExampleG_apply_of_mem (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyExampleG p hp0 hp1 z = -((1 - z) / (1 + z)) := by
  let _ : Fact (0 < p) := ⟨hp0⟩
  have hneg : -z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
  rw [hardyExampleG_eq_neg_compNeg, DiskHardySpace.neg_apply,
    DiskHardySpace.compNeg_apply_of_mem p _ hz,
    hardyExampleF_apply_of_mem p hp0 hp1 hneg, ← sub_eq_add_neg, sub_neg_eq_add]

@[simp] theorem hardyExampleG_apply_of_notMem (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    hardyExampleG p hp0 hp1 z = 0 :=
  (hardyExampleG p hp0 hp1).eq_zero_of_notMem hz

/-- Quasi-norm symmetry $\|g\|_{H^p} = \|f\|_{H^p}$ for $g(z) = -f(-z)$. -/
theorem norm_hardyExampleG_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ‖hardyExampleG p hp0 hp1‖ = ‖hardyExampleF p hp0 hp1‖ := by
  let _ : Fact (0 < p) := ⟨hp0⟩
  rw [hardyExampleG_eq_neg_compNeg, DiskHardySpace.norm_eq_toPolydisc]
  change ‖-(DiskHardySpace.compNeg p (hardyExampleF p hp0 hp1)).toPolydisc‖ = _
  rw [PolydiscHardy.norm_neg, ← DiskHardySpace.norm_eq_toPolydisc,
    DiskHardySpace.norm_compNeg]

/-- Pointwise sum identity $(f + g)(z) = 4 z / (1 - z^2)$ on the open unit disc. -/
theorem hardyExampleF_add_hardyExampleG_apply_of_mem (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyAdd hp0 (hardyExampleF p hp0 hp1) (hardyExampleG p hp0 hp1) z = 4 * z / (1 - z ^ 2) := by
  rw [hardyAdd_apply, hardyExampleF_apply_of_mem p hp0 hp1 hz,
    hardyExampleG_apply_of_mem p hp0 hp1 hz]
  have h1 : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have h2 : 1 + z ≠ 0 := one_add_ne_zero_of_mem_ball hz
  have h3 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_ball hz
  field_simp [h1, h2, h3]
  ring

/-! ### Exact Boundary Formulas and Failure of the Triangle Inequality -/

private lemma norm_recipOneSub_rpow_eq_integral {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ‖hardyRecipOneSub p hp0 hp1‖ ^ p =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p) := by
  let _ : Fact (0 < p) := ⟨hp0⟩
  have hlim1 : Tendsto (fun r : ℝ ↦ DiskHardySpace.radialMean p (hardyRecipOneSub p hp0 hp1) r)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖hardyRecipOneSub p hp0 hp1‖ ^ p)) :=
    DiskHardySpace.tendsto_radialMean_pos _
  have hlim2 : Tendsto (fun r : ℝ ↦ DiskHardySpace.radialMean p (fun z : ℂ ↦ (1 : ℂ) / (1 - z)) r)
      (𝓝[<] (1 : ℝ))
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        ‖(1 : ℂ) / (1 - Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p)) :=
    DiskHardySpace.tendsto_radialMean_continuous_div_one_sub hp0 hp1 continuousOn_const
  have hev : (fun r : ℝ ↦ DiskHardySpace.radialMean p (hardyRecipOneSub p hp0 hp1) r) =ᶠ[
      𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦ DiskHardySpace.radialMean p (fun z : ℂ ↦ (1 : ℂ) / (1 - z)) r := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    have hz : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        PolydiscHardyCore.norm_circleChar, mul_one]
      exact hr.2
    rw [hardyRecipOneSub_apply_of_mem p hp0 hp1 hz, one_div]
  have heq := tendsto_nhds_unique (hlim1.congr' hev) hlim2
  rw [heq]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [norm_div, norm_one, one_div, Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]

private lemma norm_hardyExampleF_rpow_eq_integral {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ‖hardyExampleF p hp0 hp1‖ ^ p =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        ‖((1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))) /
          (1 - Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p := by
  let _ : Fact (0 < p) := ⟨hp0⟩
  have hlim1 : Tendsto (fun r : ℝ ↦ DiskHardySpace.radialMean p (hardyExampleF p hp0 hp1) r)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖hardyExampleF p hp0 hp1‖ ^ p)) :=
    DiskHardySpace.tendsto_radialMean_pos _
  have hlim2 : Tendsto
      (fun r : ℝ ↦ DiskHardySpace.radialMean p (fun z : ℂ ↦ (1 + z) / (1 - z)) r)
      (𝓝[<] (1 : ℝ))
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        ‖((1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))) /
          (1 - Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p)) :=
    DiskHardySpace.tendsto_radialMean_continuous_div_one_sub hp0 hp1
      (continuous_const.add continuous_id).continuousOn
  have hev : (fun r : ℝ ↦ DiskHardySpace.radialMean p (hardyExampleF p hp0 hp1) r) =ᶠ[
      𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦ DiskHardySpace.radialMean p (fun z : ℂ ↦ (1 + z) / (1 - z)) r := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    have hz : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        PolydiscHardyCore.norm_circleChar, mul_one]
      exact hr.2
    rw [hardyExampleF_apply_of_mem p hp0 hp1 hz]
  exact tendsto_nhds_unique (hlim1.congr' hev) hlim2

private lemma norm_one_sub_exp_sq (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_comm Complex.I (θ : ℂ)]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith
  have hsc := Real.sin_sq_add_cos_sq θ
  calc (1 - Real.cos θ) * (1 - Real.cos θ) + (0 - Real.sin θ) * (0 - Real.sin θ)
      = 1 - 2 * Real.cos θ + (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = 1 - 2 * (1 - 2 * Real.sin (θ / 2) ^ 2) + 1 := by rw [hsc, hcos]
    _ = 4 * Real.sin (θ / 2) ^ 2 := by ring

private lemma norm_one_sub_exp_ge_linear {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    (2 / Real.pi) * |θ| ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ := by
  have habs : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
      div_le_div_iff_of_pos_right (two_pos : (0 : ℝ) < 2)]
    exact abs_le.mpr hθ
  have h := Real.mul_le_sin (abs_nonneg (θ / 2)) habs
  have hsin_abs : Real.sin |θ / 2| = |Real.sin (θ / 2)| := by
    rcases le_or_gt 0 (θ / 2) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
        (by linarith [hθ.2]))]
    · rw [abs_of_neg h0, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
        h0.le (by linarith [hθ.1]))]
  rw [hsin_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
  have hlin : (2 / Real.pi) * |θ| ≤ 2 * |Real.sin (θ / 2)| := by
    linarith [show 2 / Real.pi * (|θ| / 2) = 1 / Real.pi * |θ| by ring]
  have hsq : (2 * |Real.sin (θ / 2)|) ^ 2 =
      ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
    rw [norm_one_sub_exp_sq, mul_pow, sq_abs]; norm_num
  have hnorm_eq : 2 * |Real.sin (θ / 2)| =
      ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ := by
    nlinarith [abs_nonneg (Real.sin (θ / 2)),
      norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)))]
  linarith

private lemma intervalIntegrable_abs_rpow_neg_pi {p : ℝ} (hp1 : p < 1) :
    IntervalIntegrable (fun θ : ℝ ↦ |θ| ^ (-p)) volume (-Real.pi) Real.pi := by
  have hint0 : IntervalIntegrable (fun θ : ℝ ↦ θ ^ (-p)) volume 0 Real.pi :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpos : IntervalIntegrable (fun θ : ℝ ↦ |θ| ^ (-p)) volume 0 Real.pi := by
    refine hint0.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    rw [abs_of_pos hθ.1]
  have hneg : IntervalIntegrable (fun θ : ℝ ↦ |θ| ^ (-p)) volume (-Real.pi) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (a := (0 : ℝ)) (b := Real.pi)
      (f := fun θ : ℝ ↦ |θ| ^ (-p))).mp hpos
    simpa only [neg_zero, abs_neg] using h.symm
  exact hneg.trans hpos

private lemma norm_one_add_exp_sq (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 2 + 2 * Real.cos θ := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_comm Complex.I (θ : ℂ),
    zero_add]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc (1 + Real.cos θ) * (1 + Real.cos θ) + Real.sin θ * Real.sin θ
      = 1 + 2 * Real.cos θ + (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = 2 + 2 * Real.cos θ := by rw [hsc]; ring

private lemma norm_hardyExampleF_lt_two_mul_recip {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ‖hardyExampleF p hp0 hp1‖ < 2 * ‖hardyRecipOneSub p hp0 hp1‖ := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let g₁ : ℝ → ℝ := fun θ ↦
    ‖((1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))) /
      (1 - Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
  let g₂ : ℝ → ℝ := fun θ ↦
    (2 : ℝ) ^ p * ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p)
  have hcont_exp : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hne0 : ∀ᵐ θ ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), θ ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hdom_int : Integrable (fun θ : ℝ ↦ (2 / Real.pi) ^ (-p) * |θ| ^ (-p))
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mp
      ((intervalIntegrable_abs_rpow_neg_pi hp1).const_mul ((2 / Real.pi) ^ (-p)))
  have hg2_dom : ∀ᵐ θ ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ‖g₂ θ‖ ≤ ‖(2 : ℝ) ^ p * ((2 / Real.pi) ^ (-p) * |θ| ^ (-p))‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne0] with θ hθ hθ0
    have hθ_icc : θ ∈ Set.Icc (-Real.pi) Real.pi := Set.Ioc_subset_Icc_self hθ
    have hlb := norm_one_sub_exp_ge_linear hθ_icc
    have hc_pos : (0 : ℝ) < 2 / Real.pi := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)),
      Real.norm_of_nonneg (by positivity)]
    calc g₂ θ = (2 : ℝ) ^ p * ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p) := rfl
      _ ≤ (2 : ℝ) ^ p * ((2 / Real.pi) * |θ|) ^ (-p) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (mul_pos hc_pos (abs_pos.mpr hθ0)) hlb
              (neg_nonpos.mpr hp0.le))
            (by positivity)
      _ = (2 : ℝ) ^ p * ((2 / Real.pi) ^ (-p) * |θ| ^ (-p)) := by
          rw [Real.mul_rpow hc_pos.le (abs_nonneg θ)]
  have h2_int : IntervalIntegrable g₂ volume (-Real.pi) Real.pi := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mpr ?_
    have hg2_meas : AEStronglyMeasurable g₂ (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      (measurable_const.mul (((continuous_const.sub hcont_exp).norm.measurable).pow
        measurable_const)).aestronglyMeasurable
    exact (hdom_int.const_mul ((2 : ℝ) ^ p)).mono hg2_meas hg2_dom
  have hg1_le_g2 : ∀ θ : ℝ, g₁ θ ≤ g₂ θ := fun θ ↦ by
    dsimp only [g₁, g₂]
    have hexp_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
    have hnum_le : ‖(1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 2 :=
      (norm_add_le (1 : ℂ) _).trans (by rw [norm_one, hexp_norm]; norm_num)
    rw [norm_div, div_eq_mul_inv,
      Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)),
      Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) hnum_le hp0.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have h1_int : IntervalIntegrable g₁ volume (-Real.pi) Real.pi := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mpr ?_
    have hg1_meas : AEStronglyMeasurable g₁ (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      (((((continuous_const.add hcont_exp).measurable.div
        (continuous_const.sub hcont_exp).measurable).norm).pow
        measurable_const)).aestronglyMeasurable
    refine (hdom_int.const_mul ((2 : ℝ) ^ p)).mono hg1_meas ?_
    filter_upwards [hg2_dom] with θ hθ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact (hg1_le_g2 θ).trans (le_trans (le_abs_self _) hθ)
  have hdiff_pos : 0 < ∫ θ in (-Real.pi)..Real.pi, (g₂ θ - g₁ θ) := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ ↦ sub_nonneg.mpr (hg1_le_g2 θ)) (h2_int.sub h1_int)]
    refine ⟨by linarith [Real.pi_pos], ?_⟩
    have hsub : Set.Icc (Real.pi / 2) Real.pi ⊆
        Function.support (fun θ ↦ g₂ θ - g₁ θ) ∩ Set.Ioc (-Real.pi) Real.pi := by
      intro θ hθ
      have hcos : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hnum_le_sqrt : ‖(1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))‖ ≤ Real.sqrt 2 := by
        have hsq : ‖(1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤ 2 := by
          rw [norm_one_add_exp_sq]; linarith
        rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
        nlinarith [Real.sqrt_nonneg 2, norm_nonneg ((1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ)))]
      have hsqrt_lt : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hpow_lt : ‖(1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))‖ ^ p < (2 : ℝ) ^ p :=
        (Real.rpow_le_rpow (norm_nonneg _) hnum_le_sqrt hp0.le).trans_lt
          (Real.rpow_lt_rpow (Real.sqrt_nonneg _) hsqrt_lt hp0)
      have hθ_icc : θ ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hden_pos : 0 < ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ := by
        have hlb := norm_one_sub_exp_ge_linear hθ_icc
        have hpos : 0 < (2 / Real.pi) * |θ| :=
          mul_pos (by positivity) (abs_pos.mpr (by linarith [hθ.1, Real.pi_pos]))
        exact lt_of_lt_of_le hpos hlb
      have hg_diff_pos : 0 < g₂ θ - g₁ θ := by
        dsimp only [g₁, g₂]
        rw [norm_div, div_eq_mul_inv,
          Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)),
          Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _), ← sub_mul]
        exact mul_pos (sub_pos.mpr hpow_lt) (Real.rpow_pos_of_pos hden_pos _)
      exact ⟨Function.mem_support.mpr hg_diff_pos.ne',
        ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩⟩
    have hmeas_pos : 0 < volume (Set.Icc (Real.pi / 2) Real.pi) := by
      rw [Real.volume_Icc, ENNReal.ofReal_pos]; linarith [Real.pi_pos]
    exact hmeas_pos.trans_le (measure_mono hsub)
  have hint_lt : ∫ θ in (-Real.pi)..Real.pi, g₁ θ < ∫ θ in (-Real.pi)..Real.pi, g₂ θ := by
    have hsub_eq := intervalIntegral.integral_sub h2_int h1_int
    linarith
  have hpow_lt : ‖hardyExampleF p hp0 hp1‖ ^ p < (2 * ‖hardyRecipOneSub p hp0 hp1‖) ^ p := by
    rw [norm_hardyExampleF_rpow_eq_integral hp0 hp1,
      Real.mul_rpow (by norm_num) (DiskHardySpace.norm_nonneg _),
      norm_recipOneSub_rpow_eq_integral hp0 hp1]
    have h2eq : (2 : ℝ) ^ p *
        ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p)) =
        (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, g₂ θ := by
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ p) (2 * Real.pi)⁻¹, mul_assoc,
        ← intervalIntegral.integral_const_mul]
    rw [h2eq]
    exact mul_lt_mul_of_pos_left hint_lt (inv_pos.mpr Real.two_pi_pos)
  by_contra hle
  have hle' : 2 * ‖hardyRecipOneSub p hp0 hp1‖ ≤ ‖hardyExampleF p hp0 hp1‖ := not_lt.mp hle
  have hpow_ge := Real.rpow_le_rpow (mul_nonneg (by norm_num) (DiskHardySpace.norm_nonneg _))
    hle' hp0.le
  linarith

private lemma norm_eq_const_mul_recip_of_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c : ℝ} (hc : 0 ≤ c) (s : DiskHardySpace p)
    (hs : ∀ z ∈ ball (0 : ℂ) 1, s z = (c : ℂ) * z / (1 - z ^ 2)) :
    ‖s‖ = c * ‖hardyRecipOneSub p hp0 hp1‖ := by
  let _ : Fact (0 < p) := ⟨hp0⟩
  have hmean_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      DiskHardySpace.radialMean p s r =
        (c * r) ^ p * DiskHardySpace.radialMean p (hardyRecipOneSub p hp0 hp1) (r ^ 2) := by
    intro r hr
    have hcomp : DiskHardySpace.radialMean p s r =
        (c * r) ^ p * DiskHardySpace.radialMean p (fun w : ℂ ↦ (1 - w ^ 2)⁻¹) r := by
      rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def,
        ← MeasureTheory.integral_const_mul]
      congr 1; funext θ
      set w : ℂ := (r : ℂ) * PolydiscHardyCore.circleChar θ
      have hw_norm : ‖w‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          PolydiscHardyCore.norm_circleChar, mul_one]
      have hw_mem : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw_norm]; exact hr.2
      rw [hs w hw_mem, div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc, hw_norm,
        Real.mul_rpow (mul_nonneg hc hr.1.le) (norm_nonneg _)]
    rw [hcomp, DiskHardySpace.radialMean_comp_sq p (fun w : ℂ ↦ (1 - w)⁻¹) r]
    congr 1
    rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    have hw2_mem : (r ^ 2 : ℝ) • PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.real_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg r), PolydiscHardyCore.norm_circleChar, mul_one]
      nlinarith [hr.1, hr.2]
    have hw2_mem' : ((r ^ 2 : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
      simpa only [Complex.real_smul] using hw2_mem
    rw [hardyRecipOneSub_apply_of_mem p hp0 hp1 hw2_mem']
  have hsq_tend : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) ^ 2)) :=
        (continuous_pow 2).tendsto 1
      rw [one_pow] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      change r ^ 2 < 1
      nlinarith [hr.1, hr.2]
  have hrhs_tend : Tendsto
      (fun r : ℝ ↦ (c * r) ^ p * DiskHardySpace.radialMean p (hardyRecipOneSub p hp0 hp1) (r ^ 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (c ^ p * ‖hardyRecipOneSub p hp0 hp1‖ ^ p)) := by
    have hc_tend : Tendsto (fun r : ℝ ↦ (c * r) ^ p) (𝓝[<] (1 : ℝ)) (𝓝 (c ^ p)) := by
      have hcr : Tendsto (fun r : ℝ ↦ c * r) (𝓝 (1 : ℝ)) (𝓝 (c * 1)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [mul_one] at hcr
      exact (((continuous_id.rpow_const (p := p) fun _ ↦ Or.inr hp0.le).tendsto c).comp
        hcr).mono_left nhdsWithin_le_nhds
    have hmean_tend : Tendsto
        (fun r : ℝ ↦ DiskHardySpace.radialMean p (hardyRecipOneSub p hp0 hp1) (r ^ 2))
        (𝓝[<] (1 : ℝ)) (𝓝 (‖hardyRecipOneSub p hp0 hp1‖ ^ p)) :=
      (DiskHardySpace.tendsto_radialMean_pos (hardyRecipOneSub p hp0 hp1)).comp hsq_tend
    exact hc_tend.mul hmean_tend
  have hlhs_tend : Tendsto (fun r : ℝ ↦ DiskHardySpace.radialMean p s r)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖s‖ ^ p)) :=
    DiskHardySpace.tendsto_radialMean_pos s
  have hev : (fun r : ℝ ↦ DiskHardySpace.radialMean p s r) =ᶠ[𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦ (c * r) ^ p *
        DiskHardySpace.radialMean p (hardyRecipOneSub p hp0 hp1) (r ^ 2) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact hmean_eq r hr
  have hpow_eq : ‖s‖ ^ p = (c * ‖hardyRecipOneSub p hp0 hp1‖) ^ p := by
    rw [tendsto_nhds_unique (hlhs_tend.congr' hev) hrhs_tend,
      Real.mul_rpow hc (DiskHardySpace.norm_nonneg _)]
  calc ‖s‖ = (‖s‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (DiskHardySpace.norm_nonneg _), mul_one_div_cancel hp0.ne',
          Real.rpow_one]
    _ = ((c * ‖hardyRecipOneSub p hp0 hp1‖) ^ p) ^ (1 / p) := by rw [hpow_eq]
    _ = c * ‖hardyRecipOneSub p hp0 hp1‖ := by
        rw [← Real.rpow_mul (mul_nonneg hc (DiskHardySpace.norm_nonneg _)),
          mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Strict failure of the triangle inequality in $H^p(\mathbb{D})$ for $0 < p < 1$:
for `f(z) = (1 + z) / (1 - z)` and `g(z) = -f(-z) = -(1 - z) / (1 + z)`, we have
`‖f‖ + ‖g‖ < ‖f + g‖` (and hence `‖f + g‖ ≤ ‖f‖ + ‖g‖` fails). -/
theorem hardy_triangle_inequality_fails (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ‖hardyExampleF p hp0 hp1‖ + ‖hardyExampleG p hp0 hp1‖ <
      ‖hardyAdd hp0 (hardyExampleF p hp0 hp1) (hardyExampleG p hp0 hp1)‖ := by
  have hfg_norm :
      ‖hardyAdd hp0 (hardyExampleF p hp0 hp1) (hardyExampleG p hp0 hp1)‖ =
        4 * ‖hardyRecipOneSub p hp0 hp1‖ :=
    norm_eq_const_mul_recip_of_apply hp0 hp1 (by norm_num)
      (hardyAdd hp0 (hardyExampleF p hp0 hp1) (hardyExampleG p hp0 hp1))
      fun z hz ↦ by
        simpa only [Complex.ofReal_ofNat] using
          hardyExampleF_add_hardyExampleG_apply_of_mem p hp0 hp1 hz
  have hlt : ‖hardyExampleF p hp0 hp1‖ < 2 * ‖hardyRecipOneSub p hp0 hp1‖ :=
    norm_hardyExampleF_lt_two_mul_recip hp0 hp1
  have hsym : ‖hardyExampleG p hp0 hp1‖ = ‖hardyExampleF p hp0 hp1‖ :=
    norm_hardyExampleG_eq p hp0 hp1
  linarith

/-- For every `0 < p < 1`, the triangle inequality fails on `Complex.DiskHardySpace p`:
there exist `f g : DiskHardySpace p` with `‖f‖ + ‖g‖ < ‖hardyAdd hp0 f g‖`. -/
theorem hardy_triangle_inequality_fails_exists (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ f g : DiskHardySpace p, ‖f‖ + ‖g‖ < ‖hardyAdd hp0 f g‖ :=
  ⟨hardyExampleF p hp0 hp1, hardyExampleG p hp0 hp1,
    hardy_triangle_inequality_fails p hp0 hp1⟩

/-! ### Triangle Equality for the Reciprocal Pair (Section 3.1 Concluding Remark) -/

/-- The reflected-negated reciprocal element $k(z) = -h(-z) = -(1 + z)^{-1}$ in
`Complex.DiskHardySpace p` for $0 < p < 1$. -/
def hardyCounterRemarkK (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : DiskHardySpace p :=
  let _ : Fact (0 < p) := ⟨hp0⟩;
  -(DiskHardySpace.compNeg p (hardyRecipOneSub p hp0 hp1))

/-- Identity expressing `hardyCounterRemarkK` in terms of `Complex.DiskHardySpace.compNeg`. -/
theorem hardyCounterRemarkK_eq_neg_compNeg (p : ℝ) [Fact (0 < p)] (hp0 : 0 < p) (hp1 : p < 1) :
    hardyCounterRemarkK p hp0 hp1 =
      -(DiskHardySpace.compNeg p (hardyRecipOneSub p hp0 hp1)) := by rfl

@[simp] theorem hardyCounterRemarkK_apply_of_mem (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyCounterRemarkK p hp0 hp1 z = -(1 + z)⁻¹ := by
  let _ : Fact (0 < p) := ⟨hp0⟩
  have hneg : -z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
  rw [hardyCounterRemarkK_eq_neg_compNeg, DiskHardySpace.neg_apply,
    DiskHardySpace.compNeg_apply_of_mem p _ hz,
    hardyRecipOneSub_apply_of_mem p hp0 hp1 hneg, sub_neg_eq_add]

@[simp] theorem hardyCounterRemarkK_apply_of_notMem (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    hardyCounterRemarkK p hp0 hp1 z = 0 :=
  (hardyCounterRemarkK p hp0 hp1).eq_zero_of_notMem hz

/-- Quasi-norm symmetry `‖hardyCounterRemarkK‖ = ‖hardyRecipOneSub‖`. -/
theorem norm_hardyCounterRemarkK_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ‖hardyCounterRemarkK p hp0 hp1‖ = ‖hardyRecipOneSub p hp0 hp1‖ := by
  let _ : Fact (0 < p) := ⟨hp0⟩
  rw [hardyCounterRemarkK_eq_neg_compNeg, DiskHardySpace.norm_eq_toPolydisc]
  change ‖-(DiskHardySpace.compNeg p (hardyRecipOneSub p hp0 hp1)).toPolydisc‖ = _
  rw [PolydiscHardy.norm_neg, ← DiskHardySpace.norm_eq_toPolydisc,
    DiskHardySpace.norm_compNeg]

/-- For `h(z) = (1 - z)⁻¹` and `k(z) = -h(-z) = -(1 + z)⁻¹` in `Complex.DiskHardySpace p`
($0 < p < 1$), exact equality holds in the triangle inequality: `‖h + k‖ = ‖h‖ + ‖k‖`. -/
theorem hardyCounterRemark_norm_add_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ‖hardyAdd hp0 (hardyRecipOneSub p hp0 hp1) (hardyCounterRemarkK p hp0 hp1)‖ =
      ‖hardyRecipOneSub p hp0 hp1‖ + ‖hardyCounterRemarkK p hp0 hp1‖ := by
  have hk_norm : ‖hardyCounterRemarkK p hp0 hp1‖ = ‖hardyRecipOneSub p hp0 hp1‖ :=
    norm_hardyCounterRemarkK_eq p hp0 hp1
  have hhk_apply : ∀ z ∈ ball (0 : ℂ) 1,
      hardyAdd hp0 (hardyRecipOneSub p hp0 hp1) (hardyCounterRemarkK p hp0 hp1) z =
        (2 : ℂ) * z / (1 - z ^ 2) := fun z hz ↦ by
    rw [hardyAdd_apply, hardyRecipOneSub_apply_of_mem p hp0 hp1 hz,
      hardyCounterRemarkK_apply_of_mem p hp0 hp1 hz]
    have h1 : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
    have h2 : 1 + z ≠ 0 := one_add_ne_zero_of_mem_ball hz
    have h3 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_ball hz
    field_simp [h1, h2, h3]
    ring
  have hhk_norm :
      ‖hardyAdd hp0 (hardyRecipOneSub p hp0 hp1) (hardyCounterRemarkK p hp0 hp1)‖ =
        2 * ‖hardyRecipOneSub p hp0 hp1‖ :=
    norm_eq_const_mul_recip_of_apply hp0 hp1 (by norm_num)
      (hardyAdd hp0 (hardyRecipOneSub p hp0 hp1) (hardyCounterRemarkK p hp0 hp1))
      fun z hz ↦ by
        simpa only [Complex.ofReal_ofNat] using hhk_apply z hz
  linarith

end Papers.arxiv_2407_21212
