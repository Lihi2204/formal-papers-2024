module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iván Jiménez and Dragan Vukotić, "Non-normable spaces of analytic functions",
arXiv:2407.21212 (v1), https://arxiv.org/abs/2407.21212v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.DiskSpace.QuasiHardy
public import PaperLib.Analysis.Complex.DiskSpace.QuasiBergman
public import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit

/-!
# Preliminary Facts on Quasi-Normed Disc Hardy and Bergman Spaces

Formalizes Section 2 of Iván Jiménez and Dragan Vukotić,
*Non-normable spaces of analytic functions* (`arXiv:2407.21212v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Section 2.1**: monotonicity and limit characterization of the radial
  $p$-th means on `Complex.DiskHardySpace p` ($0 < p < \infty$), almost-everywhere existence of
  radial boundary limits $\tilde{f}(e^{i\theta}) = \lim_{r \to 1^-} f(r e^{i\theta})$ and the
  boundary integral representation
  $\|f\|_{H^p} = (\int_0^{2\pi} |\tilde{f}(e^{i\theta})|^p \frac{\mathrm{d}\theta}{2\pi})^{1/p}$,
  rotation and reflection invariance (`Complex.DiskHardySpace.norm_compUnitCircle`,
  `Complex.DiskHardySpace.norm_compNeg`), and isometry of precomposition with $z \mapsto z^2$.
* **Section 2.2**: polar-radial integral representation of the Bergman
  quasi-norm, Taylor-coefficient Parseval identity on $A^2(\mathbb{D})$, rotation and reflection
  invariance of the Bergman quasi-norm, the
  squaring area change-of-variables formula, and the sharp exponent criterion
  $p \alpha < 2$ for $(1 - z)^{-\alpha} \in A^p(\mathbb{D})$ with $\alpha > 0$.

## Main declarations

* `Papers.arxiv_2407_21212.radialMean_mono_hardy`,
  `Papers.arxiv_2407_21212.tendsto_radialMean_hardy`:
  increasing radial $p$-th means and radial limit formula
  $\|f\|_{H^p}^p = \lim_{r \to 1^-} M_p^p(r; f)$.
* `Papers.arxiv_2407_21212.ae_tendsto_radialLimit_hardy`,
  `Papers.arxiv_2407_21212.ae_tendsto_radialLimit_real_hardy`,
  `Papers.arxiv_2407_21212.norm_eq_integral_radialLimit_hardy`,
  `Papers.arxiv_2407_21212.norm_eq_intervalIntegral_radialLimit_hardy`:
  almost-everywhere radial boundary limits
  $\tilde{f}(e^{i\theta}) = \lim_{r \to 1^-} f(re^{i\theta})$ and boundary integral
  representations of $\|f\|_{H^p}$ for all $0 < p < \infty$.
* `Papers.arxiv_2407_21212.norm_compUnitCircle_hardy`,
  `Papers.arxiv_2407_21212.norm_compNeg_hardy`:
  rotation and $z \mapsto -z$ quasi-norm invariance on `Complex.DiskHardySpace p`.
* `Papers.arxiv_2407_21212.norm_compSq_hardy`:
  isometry $\|f \circ (\cdot^2)\|_{H^p} = \|f\|_{H^p}$ for all $0 < p < \infty$.
* `Papers.arxiv_2407_21212.bergman_quasiNorm_rpow_eq_area_and_radial`:
  area and radial-mean formula,
  $\|f\|_{A^p}^p = \int_{\mathbb{D}} |f|^p\,\mathrm{d}A = \int_0^1 2r M_p^p(r; f)\,\mathrm{d}r$.
* `Papers.arxiv_2407_21212.bergmanTwo_norm_sq_eq_tsum_taylor`:
  Taylor Parseval formula,
  $\|f\|_{A^2}^2 = \sum_{n=0}^\infty |a_n|^2 / (n + 1)$.
* `Papers.arxiv_2407_21212.quasiNorm_compUnitCircle_bergman`,
  `Papers.arxiv_2407_21212.compNegBergman`,
  `Papers.arxiv_2407_21212.quasiNorm_compNeg_bergman`:
  rotation and $z \mapsto -z$ quasi-norm invariance on `Complex.DiskBergmanSpace p`.
* `Papers.arxiv_2407_21212.bergman_integral_eq_two_mul_integral_comp_sq`:
  squaring area change-of-variables,
  $\int_{\mathbb{D}} |h(z)|^p\,\mathrm{d}A(z) =
  2 \int_{\mathbb{D}} |h(z^2)|^p |z|^2\,\mathrm{d}A(z)$.
* `Papers.arxiv_2407_21212.memLp_one_sub_neg_real_iff`,
  `Papers.arxiv_2407_21212.bergmanPowerSubOne`:
  sharp power-function threshold, $(1 - z)^{-\alpha} \in A^p(\mathbb{D}) \iff
  p \alpha < 2$ for $0 < p < \infty$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.21212v1`, Section 2,
):
* : `Papers.arxiv_2407_21212.radialMean_mono_hardy`,
  `Papers.arxiv_2407_21212.tendsto_radialMean_hardy`,
  `Papers.arxiv_2407_21212.ae_tendsto_radialLimit_hardy`,
  `Papers.arxiv_2407_21212.ae_tendsto_radialLimit_real_hardy`,
  `Papers.arxiv_2407_21212.norm_eq_integral_radialLimit_hardy`,
  `Papers.arxiv_2407_21212.norm_eq_intervalIntegral_radialLimit_hardy`,
  `Papers.arxiv_2407_21212.norm_compUnitCircle_hardy`,
  `Papers.arxiv_2407_21212.norm_compNeg_hardy`.
* : `Papers.arxiv_2407_21212.norm_compSq_hardy`.
* : `Papers.arxiv_2407_21212.bergman_quasiNorm_rpow_eq_area_and_radial`.
* : `Papers.arxiv_2407_21212.bergmanTwo_norm_sq_eq_tsum_taylor`.
*  (rotation invariance):
  `Papers.arxiv_2407_21212.quasiNorm_compUnitCircle_bergman`,
  `Papers.arxiv_2407_21212.compNegBergman`,
  `Papers.arxiv_2407_21212.quasiNorm_compNeg_bergman`.
* : `Papers.arxiv_2407_21212.bergman_integral_eq_two_mul_integral_comp_sq`.
* : `Papers.arxiv_2407_21212.memLp_one_sub_neg_real_iff`,
  `Papers.arxiv_2407_21212.bergmanPowerSubOne`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2407_21212

/-! ### Section 2.1: Preliminary Facts on Hardy Spaces $H^p(\mathbb{D})$ -/

section HardyPreliminaries

/-- For any holomorphic function `f` on `Metric.ball (0 : ℂ) 1` and `0 < p < ∞`, the radial
$p$-th power mean `r ↦ radialMean p f r` is nondecreasing on `[0, 1)`. -/
theorem radialMean_mono_hardy {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    DiskHardySpace.radialMean p f r₁ ≤ DiskHardySpace.radialMean p f r₂ :=
  DiskHardySpace.radialMean_mono hp hf hr₁ hr₁₂ hr₂

/-- For every `0 < p < ∞` and `f : DiskHardySpace p`, the radial $p$-th power means converge to
`‖f‖ ^ p` as `r → 1⁻`. -/
theorem tendsto_radialMean_hardy {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) :
    Tendsto (fun r : ℝ ↦ DiskHardySpace.radialMean p f r) (𝓝[<] (1 : ℝ)) (𝓝 (‖f‖ ^ p)) :=
  DiskHardySpace.tendsto_radialMean_pos f

/-- Almost everywhere on the normalized unit circle `AddCircle (1 : ℝ)`, every
`f : DiskHardySpace p` ($0 < p < \infty$) converges radially as `r → 1⁻` to its boundary
function `DiskHardySpace.radialLimit f`. -/
theorem ae_tendsto_radialLimit_hardy {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ))
        (𝓝[<] (1 : ℝ)) (𝓝 (DiskHardySpace.radialLimit f θ)) :=
  DiskHardySpace.ae_tendsto_radialLimit f

/-- Almost everywhere in `θ : ℝ` with respect to Lebesgue measure, `r ↦ f (r e^{i θ})` converges
radially as `r → 1⁻` for every `f : DiskHardySpace p` ($0 < p < \infty$). -/
theorem ae_tendsto_radialLimit_real_hardy {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) :
    ∀ᵐ θ : ℝ ∂volume,
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        (𝓝[<] (1 : ℝ))
        (𝓝 (limUnder (𝓝[<] (1 : ℝ))
          (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))) :=
  DiskHardySpace.ae_tendsto_radialLimit_real f

/-- Representation of the $H^p(\mathbb{D})$ quasi-norm ($0 < p < \infty$) via the radial boundary
limit on `AddCircle (1 : ℝ)`:
`‖f‖ = (∫ θ, ‖radialLimit f θ‖ ^ p ∂unitCircleMeasure) ^ (1 / p)`. -/
theorem norm_eq_integral_radialLimit_hardy {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) :
    ‖f‖ =
      (∫ θ, ‖DiskHardySpace.radialLimit f θ‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure) ^
        (1 / p) :=
  DiskHardySpace.norm_eq_integral_radialLimit_rpow f

/-- Angular `[0, 2π]` integral representation of the $H^p(\mathbb{D})$ quasi-norm
($0 < p < \infty$) in terms of radial boundary limits:
`‖f‖ = ((2 * π)⁻¹ * ∫ θ in 0..(2 * π), ‖lim_{r → 1⁻} f(r e^{i θ})‖ ^ p) ^ (1 / p)`. -/
theorem norm_eq_intervalIntegral_radialLimit_hardy {p : ℝ} [Fact (0 < p)]
    (f : DiskHardySpace p) :
    ‖f‖ =
      ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖limUnder (𝓝[<] (1 : ℝ))
            (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p) ^
        (1 / p) :=
  DiskHardySpace.norm_eq_intervalIntegral_radialLimit_rpow f

/-- Rotation invariance of the Hardy quasi-norm for every `0 < p < ∞` and unit-modulus `u : ℂ`. -/
theorem norm_compUnitCircle_hardy {p : ℝ} [Fact (0 < p)] {u : ℂ} (hu : ‖u‖ = 1)
    (f : DiskHardySpace p) :
    ‖DiskHardySpace.compUnitCircle p u hu f‖ = ‖f‖ :=
  DiskHardySpace.norm_compUnitCircle p u hu f

/-- Reflection invariance `‖f(-·)‖_{H^p} = ‖f‖_{H^p}` on `DiskHardySpace p` for all `0 < p < ∞`. -/
theorem norm_compNeg_hardy {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) :
    ‖DiskHardySpace.compNeg p f‖ = ‖f‖ :=
  DiskHardySpace.norm_compNeg p f

/-- Precomposition with `z ↦ z ^ 2` maps `DiskHardySpace p` into itself and preserves the
$H^p(\mathbb{D})$ quasi-norm: for `h(z) = f(z^2)` on `𝔻`, `‖h‖ = ‖f‖` (`0 < p < ∞`). -/
theorem norm_compSq_hardy {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) :
    (∀ z ∈ ball (0 : ℂ) 1, DiskHardySpace.compSq p f z = f (z ^ 2)) ∧
      ‖DiskHardySpace.compSq p f‖ = ‖f‖ :=
  ⟨fun _ hz ↦ DiskHardySpace.compSq_apply_of_mem p f hz, DiskHardySpace.norm_compSq p f⟩

end HardyPreliminaries

/-! ### Section 2.2: Preliminary Facts on Bergman Spaces $A^p(\mathbb{D})$ -/

section BergmanPreliminaries

/-- Area and polar-radial integral formulas for the $A^p(\mathbb{D})$ quasi-norm ($0 < p < \infty$):
`‖f‖_{A^p}^p = ∫_{𝔻} |f(z)|^p dA(z) = ∫_{0}^{1} 2 r M_p^p(r, f) dr`. -/
theorem bergman_quasiNorm_rpow_eq_area_and_radial {p : ℝ} (hp : 0 < p)
    (f : DiskBergmanSpace p) :
    f.quasiNorm ^ p = ∫ z, ‖f z‖ ^ p ∂diskAreaMeasure ∧
      f.quasiNorm ^ p =
        ∫ r in Ioo (0 : ℝ) 1, 2 * r * DiskHardySpace.radialMean p f r :=
  ⟨DiskBergmanSpace.quasiNorm_rpow_eq_integral hp f,
    DiskBergmanSpace.quasiNorm_rpow_eq_integral_radialMean hp f⟩

/-- Taylor-coefficient Parseval formula on $A^2(\mathbb{D})$: for every `f : DiskBergmanSpace 2`,
`f(z) = ∑_{n=0}^∞ a_n(f) z^n` on `𝔻` and `‖f‖_{A^2}^2 = ∑_{n=0}^∞ |a_n(f)|^2 / (n + 1)`. -/
theorem bergmanTwo_norm_sq_eq_tsum_taylor (f : DiskBergmanSpace 2) :
    (∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ DiskBergmanSpace.taylorCoeffCLM 2 n f * z ^ n) (f z)) ∧
      ‖f‖ ^ 2 =
        ∑' n : ℕ, ‖DiskBergmanSpace.taylorCoeffCLM 2 n f‖ ^ 2 / ((n : ℝ) + 1) :=
  ⟨fun _ hz ↦ f.hasSum_taylorCoeffCLM_mul_pow hz,
    DiskBergmanSpace.norm_sq_eq_tsum_taylorCoeff_div f⟩

/-- Rotation invariance of the Bergman quasi-norm for every `p : ℝ` and unit-modulus `u : ℂ`. -/
theorem quasiNorm_compUnitCircle_bergman {p : ℝ} {u : ℂ} (hu : ‖u‖ = 1)
    (f : DiskBergmanSpace p) :
    (DiskBergmanSpace.compUnitCircle p u hu f).quasiNorm = f.quasiNorm :=
  DiskBergmanSpace.quasiNorm_compUnitCircle u hu f

/-- Reflection `f ↦ (z ↦ f(-z))` on `DiskBergmanSpace p`. -/
def compNegBergman (p : ℝ) : DiskBergmanSpace p →ₗ[ℂ] DiskBergmanSpace p :=
  DiskBergmanSpace.compUnitCircle p (-1) ((norm_neg (1 : ℂ)).trans norm_one)

/-- Definitional expansion of `compNegBergman` as rotation by `-1`. -/
theorem compNegBergman_def (p : ℝ) :
    compNegBergman p =
      DiskBergmanSpace.compUnitCircle p (-1) ((norm_neg (1 : ℂ)).trans norm_one) := by
  rfl

@[simp]
theorem compNegBergman_apply_of_mem (p : ℝ) (f : DiskBergmanSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    compNegBergman p f z = f (-z) := by
  simpa [compNegBergman_def] using
    DiskBergmanSpace.compUnitCircle_apply_of_mem p (-1) ((norm_neg (1 : ℂ)).trans norm_one) f hz

/-- Global evaluation identity `compNegBergman p f z = f (-z)` on all of `ℂ`. -/
theorem compNegBergman_apply (p : ℝ) (f : DiskBergmanSpace p) (z : ℂ) :
    compNegBergman p f z = f (-z) := by
  simpa [compNegBergman_def] using
    DiskBergmanSpace.compUnitCircle_apply p (-1) ((norm_neg (1 : ℂ)).trans norm_one) f z

/-- Reflection invariance `‖f(-·)‖_{A^p} = ‖f‖_{A^p}` on `DiskBergmanSpace p`. -/
@[simp]
theorem quasiNorm_compNeg_bergman {p : ℝ} (f : DiskBergmanSpace p) :
    (compNegBergman p f).quasiNorm = f.quasiNorm :=
  DiskBergmanSpace.quasiNorm_compUnitCircle (-1) ((norm_neg (1 : ℂ)).trans norm_one) f

/-- Squaring area change-of-variables identity on $A^p(\mathbb{D})$ ($0 < p < \infty$):
for every `h : DiskBergmanSpace p`,
`∫_{𝔻} |h(z)|^p dA(z) = 2 ∫_{𝔻} |h(z^2)|^p |z|^2 dA(z)`. -/
theorem bergman_integral_eq_two_mul_integral_comp_sq {p : ℝ} (hp : 0 < p)
    (h : DiskBergmanSpace p) :
    ∫ z, ‖h z‖ ^ p ∂diskAreaMeasure =
      2 * ∫ z, ‖h (z ^ 2)‖ ^ p * ‖z‖ ^ 2 ∂diskAreaMeasure :=
  DiskBergmanSpace.integral_rpow_eq_two_mul_integral_comp_sq hp h

/-- Sharp membership threshold for real-exponent power functions in $A^p(\mathbb{D})$
($0 < p < \infty$, $\alpha \in \mathbb{R}$): `z ↦ (1 - z) ^ (-(α : ℂ))` is holomorphic on the open
unit disc and belongs to $L^p(\mathbb{D}, \mathrm{d}A)$ (and hence defines an element of
`DiskBergmanSpace p`) if and only if `p * α < 2`. -/
theorem memLp_one_sub_neg_real_iff {p α : ℝ} (hp : 0 < p) :
    (DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) ^ (-(α : ℂ))) (ball (0 : ℂ) 1) ∧
      MemLp (fun z : ℂ ↦ (1 - z) ^ (-(α : ℂ))) (ENNReal.ofReal p) diskAreaMeasure) ↔
      p * α < 2 := by
  constructor
  · rintro ⟨_, hmem⟩
    simpa [Complex.ofReal_re] using (DiskBergmanSpace.memLp_one_sub_cpow_iff hp (α : ℂ)).mp hmem
  · intro hpα
    refine ⟨DiskBergmanSpace.differentiableOn_one_sub_cpow_neg (α : ℂ), ?_⟩
    exact (DiskBergmanSpace.memLp_one_sub_cpow_iff hp (α : ℂ)).mpr (by simpa using hpα)

/-- The canonical element `h(z) = (1 - z) ^ (-(α : ℂ))` in `DiskBergmanSpace p` when
`0 < p` and `p * α < 2`. -/
def bergmanPowerSubOne (p : ℝ) (hp : 0 < p) (α : ℝ) (hpα : p * α < 2) :
    DiskBergmanSpace p :=
  DiskBergmanSpace.powerSubOneOfPos p hp (α : ℂ)
    ((congrArg (p * ·) (Complex.ofReal_re α)).trans_lt hpα)

/-- Definitional expansion of `bergmanPowerSubOne`. -/
theorem bergmanPowerSubOne_def (p : ℝ) (hp : 0 < p) (α : ℝ) (hpα : p * α < 2) :
    bergmanPowerSubOne p hp α hpα =
      DiskBergmanSpace.powerSubOneOfPos p hp (α : ℂ)
        ((congrArg (p * ·) (Complex.ofReal_re α)).trans_lt hpα) := by
  rfl

@[simp]
theorem bergmanPowerSubOne_apply_of_mem (p : ℝ) (hp : 0 < p) (α : ℝ) (hpα : p * α < 2)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanPowerSubOne p hp α hpα z = (1 - z) ^ (-(α : ℂ)) :=
  DiskBergmanSpace.powerSubOneOfPos_apply_of_mem p hp (α : ℂ) _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `bergmanPowerSubOne` vanishes. -/
theorem bergmanPowerSubOne_apply_of_notMem (p : ℝ) (hp : 0 < p) (α : ℝ) (hpα : p * α < 2)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    bergmanPowerSubOne p hp α hpα z = 0 :=
  DiskBergmanSpace.powerSubOneOfPos_apply_of_notMem p hp (α : ℂ) _ hz

end BergmanPreliminaries

end Papers.arxiv_2407_21212
