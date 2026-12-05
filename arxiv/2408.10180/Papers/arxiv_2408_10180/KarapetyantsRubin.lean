module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho-Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces III",
   arXiv:2408.10180, https://arxiv.org/abs/2408.10180, DOI:
   https://doi.org/10.1016/j.jmaa.2024.129023. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2408_10180.LocalLebesgue

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Vector-Valued Karapetyants–Rubin Spaces on Bounded Intervals

Develops the Bochner–Karapetyants–Rubin space $K_\gamma(t_0, t_1; X)$ of measurable functions
$f : \mathbb{R} \to X$ on $(t_0, t_1)$ satisfying
$$\|f\|_{K_\gamma(t_0, t_1; X)} = \sup_{r \ge 1} r^{-\gamma} \|f\|_{L^r(t_0, t_1; X)} < \infty,$$
establishes its Banach-space structure, and proves the continuous scale inclusions
$K_{\gamma_1}(t_0, t_1; X) \hookrightarrow K_{\gamma_2}(t_0, t_1; X)$ ($\gamma_1 \le \gamma_2$) and
the bounded inclusion $L^\infty(t_0, t_1; X) \subseteq K_\gamma(t_0, t_1; X)$ ($\gamma \ge 0$).

## Main declarations

- `Papers.«arxiv-2408.10180».krENorm`, `Papers.«arxiv-2408.10180».krNorm`,
  `Papers.«arxiv-2408.10180».MemKR`: extended-nonnegative seminorm, real norm, and membership
  predicate for $K_\gamma(t_0, t_1; X)$.
- `Papers.«arxiv-2408.10180».krSubmodule`, `Papers.«arxiv-2408.10180».KarapetyantsRubin`,
  `Papers.«arxiv-2408.10180».completeSpace_karapetyantsRubin`: $\mathbb{R}$-submodule inside
  $\mathbb{R} \to_{\mathrm{volume}|_{(t_0, t_1)}} X$ and bundled Banach space
  $K_\gamma(t_0, t_1; X)$.
- `Papers.«arxiv-2408.10180».krSubmodule_mono`,
  `Papers.«arxiv-2408.10180».KarapetyantsRubin.inclusionCLM`,
  `Papers.«arxiv-2408.10180».KarapetyantsRubin.norm_inclusionCLM_le`: monotonicity of
  $K_\gamma(t_0, t_1; X)$ in $\gamma$ and continuous norm-at-most-one linear inclusion
  $K_{\gamma_1}(t_0, t_1; X) \hookrightarrow K_{\gamma_2}(t_0, t_1; X)$.
- `Papers.«arxiv-2408.10180».memKR_of_memLp_top`,
  `Papers.«arxiv-2408.10180».krNorm_le_max_mul_norm_lp_top`,
  `Papers.«arxiv-2408.10180».lpSubmodule_top_le_krSubmodule`: bounded inclusion of
  $L^\infty(t_0, t_1; X)$ into $K_\gamma(t_0, t_1; X)$ for $\gamma \ge 0$.

## Source correspondence

* `main.tex` (Section 4.2, Definition 19, lines 373–378):
  - `Papers.«arxiv-2408.10180».krENorm`, `Papers.«arxiv-2408.10180».krNorm`,
    `Papers.«arxiv-2408.10180».MemKR`, `Papers.«arxiv-2408.10180».krSubmodule`,
    `Papers.«arxiv-2408.10180».krSubmodule_le_interAllLpSubmodule`.
* `main.tex` (Section 4.2, Theorem 20, `\label{inclurubin}`,
  lines 382–410):
  - `Papers.«arxiv-2408.10180».KarapetyantsRubin`,
    `Papers.«arxiv-2408.10180».KarapetyantsRubin.instNormedAddCommGroup`,
    `Papers.«arxiv-2408.10180».KarapetyantsRubin.instNormedSpace`,
    `Papers.«arxiv-2408.10180».KarapetyantsRubin.instCompleteSpace`,
    `Papers.«arxiv-2408.10180».completeSpace_karapetyantsRubin`.
* `main.tex` (Section 4.2, Theorem 21, `\label{incluaux001}`,
  lines 412–416, continuous inclusion):
  - `Papers.«arxiv-2408.10180».krSubmodule_mono`,
    `Papers.«arxiv-2408.10180».KarapetyantsRubin.inclusionCLM`,
    `Papers.«arxiv-2408.10180».KarapetyantsRubin.inclusionCLM_injective`,
    `Papers.«arxiv-2408.10180».KarapetyantsRubin.norm_inclusionCLM_le`.
* `main.tex` (Section 4.2, Theorem 24, lines 457–461, inclusion):
  - `Papers.«arxiv-2408.10180».memKR_of_memLp_top`,
    `Papers.«arxiv-2408.10180».krNorm_le_max_mul_norm_lp_top`,
    `Papers.«arxiv-2408.10180».lpSubmodule_top_le_krSubmodule`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Karapetyants–Rubin space $K_\gamma(t_0, t_1; X)$ and Banach completeness -/

section SeminormAndMembership

variable {X : Type*} [NormedAddCommGroup X]

/-- Extended-nonnegative Karapetyants–Rubin seminorm
$\sup_{r \ge 1} r^{-\gamma} \|f\|_{L^r(t_0, t_1; X)}$ on $(t_0, t_1)$. -/
noncomputable def krENorm (γ t₀ t₁ : ℝ) (f : ℝ → X) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 1 ≤ r),
    ENNReal.ofReal (r ^ (-γ)) * eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))

lemma krENorm_def (γ t₀ t₁ : ℝ) (f : ℝ → X) :
    krENorm γ t₀ t₁ f = ⨆ (r : ℝ) (_ : 1 ≤ r),
      ENNReal.ofReal (r ^ (-γ)) * eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) := by
  rfl

/-- Real-valued Karapetyants–Rubin norm on $(t_0, t_1)$, defined as `(krENorm γ t₀ t₁ f).toReal`. -/
noncomputable def krNorm (γ t₀ t₁ : ℝ) (f : ℝ → X) : ℝ := (krENorm γ t₀ t₁ f).toReal

lemma krNorm_def (γ t₀ t₁ : ℝ) (f : ℝ → X) : krNorm γ t₀ t₁ f = (krENorm γ t₀ t₁ f).toReal := by rfl

/-- Membership of $f : \mathbb{R} \to X$ in $K_\gamma(t_0, t_1; X)$:
$f \in \bigcap_{r \ge 1} L^r(t_0, t_1; X)$ and $\|f\|_{K_\gamma(t_0, t_1; X)} < \infty$. -/
def MemKR (γ t₀ t₁ : ℝ) (f : ℝ → X) : Prop :=
  (∀ r : ℝ, 1 ≤ r → MemLp f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))) ∧
    krENorm γ t₀ t₁ f < ⊤

lemma memKR_def (γ t₀ t₁ : ℝ) (f : ℝ → X) :
    MemKR γ t₀ t₁ f = ((∀ r : ℝ, 1 ≤ r → MemLp f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))) ∧
      krENorm γ t₀ t₁ f < ⊤) := by rfl

@[grind =]
theorem memKR_iff {γ t₀ t₁ : ℝ} {f : ℝ → X} :
    MemKR γ t₀ t₁ f ↔ (∀ r : ℝ, 1 ≤ r → MemLp f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))) ∧
      krENorm γ t₀ t₁ f < ⊤ := by rfl

theorem krNorm_nonneg (γ t₀ t₁ : ℝ) (f : ℝ → X) : 0 ≤ krNorm γ t₀ t₁ f := ENNReal.toReal_nonneg

theorem le_krENorm_of_one_le {γ t₀ t₁ r : ℝ} (hr : 1 ≤ r) (f : ℝ → X) :
    ENNReal.ofReal (r ^ (-γ)) * eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) ≤
      krENorm γ t₀ t₁ f :=
  le_iSup₂ (f := fun (r : ℝ) (_ : 1 ≤ r) ↦
    ENNReal.ofReal (r ^ (-γ)) * eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))) r hr

theorem krENorm_le_iff {γ t₀ t₁ : ℝ} {f : ℝ → X} {c : ℝ≥0∞} :
    krENorm γ t₀ t₁ f ≤ c ↔ ∀ r : ℝ, 1 ≤ r →
      ENNReal.ofReal (r ^ (-γ)) * eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) ≤ c :=
  iSup₂_le_iff

/-- For every $r \ge 1$, $\|f\|_{L^r(t_0, t_1; X)} \le r^\gamma \|f\|_{K_\gamma(t_0, t_1; X)}$. -/
theorem eLpNorm_le_rpow_mul_krENorm {γ t₀ t₁ r : ℝ} (hr : 1 ≤ r) (f : ℝ → X) :
    eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) ≤
      ENNReal.ofReal (r ^ γ) * krENorm γ t₀ t₁ f := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hmul : ENNReal.ofReal (r ^ γ) * ENNReal.ofReal (r ^ (-γ)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _), ← Real.rpow_add hr_pos,
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  calc
    eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))
      = ENNReal.ofReal (r ^ γ) * (ENNReal.ofReal (r ^ (-γ)) *
          eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))) := by
        rw [← mul_assoc, hmul, one_mul]
    _ ≤ ENNReal.ofReal (r ^ γ) * krENorm γ t₀ t₁ f := by gcongr; exact le_krENorm_of_one_le hr f

theorem eLpNorm_one_le_krENorm (γ t₀ t₁ : ℝ) (f : ℝ → X) :
    eLpNorm f 1 (volume.restrict (Ioo t₀ t₁)) ≤ krENorm γ t₀ t₁ f := by
  simpa using eLpNorm_le_rpow_mul_krENorm (γ := γ) (t₀ := t₀) (t₁ := t₁) le_rfl f

theorem MemKR.of_krENorm_lt_top {γ t₀ t₁ : ℝ} {f : ℝ → X} (hlt : krENorm γ t₀ t₁ f < ⊤) :
    MemKR γ t₀ t₁ f :=
  ⟨fun _ hr ↦ memLp_iff.mpr <|
    (eLpNorm_le_rpow_mul_krENorm hr f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt), hlt⟩

theorem memKR_iff_krENorm_lt_top {γ t₀ t₁ : ℝ} {f : ℝ → X} :
    MemKR γ t₀ t₁ f ↔ krENorm γ t₀ t₁ f < ⊤ :=
  ⟨fun h ↦ h.2, MemKR.of_krENorm_lt_top⟩

theorem MemKR.memLp {γ t₀ t₁ : ℝ} {f : ℝ → X} (hf : MemKR γ t₀ t₁ f) {r : ℝ} (hr : 1 ≤ r) :
    MemLp f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) := hf.1 r hr

theorem MemKR.aestronglyMeasurable {γ t₀ t₁ : ℝ} {f : ℝ → X} (hf : MemKR γ t₀ t₁ f) :
    AEStronglyMeasurable f (volume.restrict (Ioo t₀ t₁)) := (hf.memLp le_rfl).aestronglyMeasurable

theorem MemKR.krENorm_lt_top {γ t₀ t₁ : ℝ} {f : ℝ → X} (hf : MemKR γ t₀ t₁ f) :
    krENorm γ t₀ t₁ f < ⊤ := hf.2

theorem MemKR.krENorm_ne_top {γ t₀ t₁ : ℝ} {f : ℝ → X} (hf : MemKR γ t₀ t₁ f) :
    krENorm γ t₀ t₁ f ≠ ⊤ := hf.2.ne

theorem MemKR.ofReal_krNorm {γ t₀ t₁ : ℝ} {f : ℝ → X} (hf : MemKR γ t₀ t₁ f) :
    ENNReal.ofReal (krNorm γ t₀ t₁ f) = krENorm γ t₀ t₁ f :=
  ENNReal.ofReal_toReal hf.krENorm_ne_top

/-- Every $f \in K_\gamma(t_0, t_1; X)$ is Bochner integrable on $(t_0, t_1)$. -/
theorem MemKR.integrableOn {γ t₀ t₁ : ℝ} {f : ℝ → X} (hf : MemKR γ t₀ t₁ f) :
    IntegrableOn f (Ioo t₀ t₁) := by
  have h1 := hf.memLp le_rfl; rwa [ENNReal.ofReal_one, memLp_one_iff_integrable] at h1

/-- Real upper-bound characterization of `krNorm` for $f \in K_\gamma(t_0, t_1; X)$, $c \ge 0$. -/
theorem krNorm_le_iff {γ t₀ t₁ c : ℝ} {f : ℝ → X} (hf : MemKR γ t₀ t₁ f) (hc : 0 ≤ c) :
    krNorm γ t₀ t₁ f ≤ c ↔
      ∀ (r : ℝ) (hr : 1 ≤ r), r ^ (-γ) * ‖(hf.memLp hr).toLp f‖ ≤ c := by
  rw [krNorm_def, ← ENNReal.le_ofReal_iff_toReal_le hf.krENorm_ne_top hc, krENorm_le_iff]
  refine forall₂_congr fun r hr ↦ ?_
  rw [Lp.norm_toLp, ← ENNReal.ofReal_le_ofReal_iff hc,
    ENNReal.ofReal_mul (Real.rpow_nonneg (zero_lt_one.trans_le hr).le _),
    ENNReal.ofReal_toReal (memLp_iff.mp (hf.memLp hr)).ne]

/-- For $f \in K_\gamma(t_0, t_1; X)$ and $r \ge 1$,
$\|f\|_{L^r(t_0, t_1; X)} \le r^\gamma \|f\|_{K_\gamma(t_0, t_1; X)}$. -/
theorem norm_toLp_le_rpow_mul_krNorm {γ t₀ t₁ r : ℝ} {f : ℝ → X}
    (hf : MemKR γ t₀ t₁ f) (hr : 1 ≤ r) :
    ‖(hf.memLp hr).toLp f‖ ≤ r ^ γ * krNorm γ t₀ t₁ f := by
  rw [Lp.norm_toLp, krNorm_def,
    ← ENNReal.toReal_ofReal (Real.rpow_nonneg (zero_lt_one.trans_le hr).le γ),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.krENorm_ne_top)
    (eLpNorm_le_rpow_mul_krENorm hr f)

/-- For $f \in K_\gamma(t_0, t_1; X)$, $\int_{t_0}^{t_1} \|f(s)\|\,ds \le \|f\|_{K_\gamma}$. -/
theorem integral_norm_le_krNorm {γ t₀ t₁ : ℝ} {f : ℝ → X} (hf : MemKR γ t₀ t₁ f) :
    ∫ s in Ioo t₀ t₁, ‖f s‖ ≤ krNorm γ t₀ t₁ f := by
  have h1 := norm_toLp_le_rpow_mul_krNorm hf le_rfl
  rw [Real.one_rpow, one_mul, Lp.norm_toLp, ENNReal.ofReal_one,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable] at h1
  have heq : ∫ s in Ioo t₀ t₁, ‖f s‖ = (∫⁻ s in Ioo t₀ t₁, ‖f s‖ₑ).toReal := by
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hf.integrableOn.norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact congrArg ENNReal.toReal (lintegral_congr fun s ↦ ofReal_norm (f s))
  exact heq.trans_le h1

@[simp] theorem krENorm_zero (γ t₀ t₁ : ℝ) : krENorm γ t₀ t₁ (0 : ℝ → X) = 0 := by
  simp [krENorm_def]

@[simp] theorem krNorm_zero (γ t₀ t₁ : ℝ) : krNorm γ t₀ t₁ (0 : ℝ → X) = 0 := by simp [krNorm_def]

@[simp] theorem memKR_zero (γ t₀ t₁ : ℝ) : MemKR γ t₀ t₁ (0 : ℝ → X) :=
  ⟨fun _ _ ↦ MemLp.zero, by simp⟩

theorem krENorm_congr_ae {γ t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Ioo t₀ t₁)] g) : krENorm γ t₀ t₁ f = krENorm γ t₀ t₁ g := by
  simp_rw [krENorm_def, eLpNorm_congr_ae hfg]

theorem krNorm_congr_ae {γ t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Ioo t₀ t₁)] g) : krNorm γ t₀ t₁ f = krNorm γ t₀ t₁ g := by
  rw [krNorm_def, krENorm_congr_ae hfg, ← krNorm_def]

theorem MemKR.congr_ae {γ t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemKR γ t₀ t₁ f) (hfg : f =ᵐ[volume.restrict (Ioo t₀ t₁)] g) : MemKR γ t₀ t₁ g :=
  ⟨fun r hr ↦ (hf.1 r hr).ae_eq hfg, by rw [← krENorm_congr_ae hfg]; exact hf.2⟩

theorem memKR_congr_ae {γ t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Ioo t₀ t₁)] g) : MemKR γ t₀ t₁ f ↔ MemKR γ t₀ t₁ g :=
  ⟨fun h ↦ h.congr_ae hfg, fun h ↦ h.congr_ae hfg.symm⟩

@[simp] theorem krENorm_neg (γ t₀ t₁ : ℝ) (f : ℝ → X) :
    krENorm γ t₀ t₁ (-f) = krENorm γ t₀ t₁ f := by simp_rw [krENorm_def, eLpNorm_neg]

@[simp] theorem krNorm_neg (γ t₀ t₁ : ℝ) (f : ℝ → X) :
    krNorm γ t₀ t₁ (-f) = krNorm γ t₀ t₁ f := by rw [krNorm_def, krENorm_neg, ← krNorm_def]

theorem MemKR.neg {γ t₀ t₁ : ℝ} {f : ℝ → X} (hf : MemKR γ t₀ t₁ f) : MemKR γ t₀ t₁ (-f) :=
  ⟨fun r hr ↦ (hf.1 r hr).neg, by simpa using hf.2⟩

/-- Triangle inequality for `krENorm`. -/
theorem krENorm_add_le (γ t₀ t₁ : ℝ) (f g : ℝ → X) :
    krENorm γ t₀ t₁ (f + g) ≤ krENorm γ t₀ t₁ f + krENorm γ t₀ t₁ g := by
  rw [krENorm_le_iff]; intro r hr
  calc
    ENNReal.ofReal (r ^ (-γ)) * eLpNorm (f + g) (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))
      ≤ ENNReal.ofReal (r ^ (-γ)) * (eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) +
          eLpNorm g (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))) := by
        gcongr; exact eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hr)
    _ ≤ krENorm γ t₀ t₁ f + krENorm γ t₀ t₁ g := by
        rw [mul_add]; exact add_le_add (le_krENorm_of_one_le hr f) (le_krENorm_of_one_le hr g)

theorem MemKR.add {γ t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemKR γ t₀ t₁ f) (hg : MemKR γ t₀ t₁ g) : MemKR γ t₀ t₁ (f + g) :=
  MemKR.of_krENorm_lt_top <|
    (krENorm_add_le γ t₀ t₁ f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)

theorem MemKR.sub {γ t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemKR γ t₀ t₁ f) (hg : MemKR γ t₀ t₁ g) : MemKR γ t₀ t₁ (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Triangle inequality for `krNorm` on $K_\gamma(t_0, t_1; X)$. -/
theorem krNorm_add_le {γ t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemKR γ t₀ t₁ f) (hg : MemKR γ t₀ t₁ g) :
    krNorm γ t₀ t₁ (f + g) ≤ krNorm γ t₀ t₁ f + krNorm γ t₀ t₁ g := by
  rw [krNorm_def, krNorm_def, krNorm_def, ← ENNReal.toReal_add hf.krENorm_ne_top hg.krENorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.krENorm_ne_top, hg.krENorm_ne_top⟩)
    (krENorm_add_le γ t₀ t₁ f g)

/-- Extending $f$ by zero outside $(a, b) \subseteq (t_0, t_1)$ preserves `krENorm`. -/
theorem krENorm_indicator_Ioo_eq {a b t₀ t₁ : ℝ} (ha : t₀ ≤ a) (hb : b ≤ t₁) (γ : ℝ) (f : ℝ → X) :
    krENorm γ t₀ t₁ ((Ioo a b).indicator f) = krENorm γ a b f := by
  have hmeas : (volume.restrict (Ioo t₀ t₁)).restrict (Ioo a b) = volume.restrict (Ioo a b) := by
    rw [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo ha hb)]
  simp_rw [krENorm_def,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet, hmeas]

theorem krNorm_indicator_Ioo_eq {a b t₀ t₁ : ℝ} (ha : t₀ ≤ a) (hb : b ≤ t₁) (γ : ℝ) (f : ℝ → X) :
    krNorm γ t₀ t₁ ((Ioo a b).indicator f) = krNorm γ a b f := by
  rw [krNorm_def, krENorm_indicator_Ioo_eq ha hb, ← krNorm_def]

theorem memKR_indicator_Ioo_iff {a b t₀ t₁ γ : ℝ} (ha : t₀ ≤ a) (hb : b ≤ t₁) {f : ℝ → X} :
    MemKR γ t₀ t₁ ((Ioo a b).indicator f) ↔ MemKR γ a b f := by
  rw [memKR_iff_krENorm_lt_top, memKR_iff_krENorm_lt_top, krENorm_indicator_Ioo_eq ha hb]

/-- Essential-supremum upper bound on `krENorm` for $\gamma \ge 0$:
$\|f\|_{K_\gamma(t_0, t_1; X)} \le \max(1, t_1 - t_0) \|f\|_{L^\infty(t_0, t_1; X)}$. -/
theorem krENorm_le_max_mul_eLpNorm_top {γ : ℝ} (hγ : 0 ≤ γ) (t₀ t₁ : ℝ)
    {f : ℝ → X} (hf : AEStronglyMeasurable f (volume.restrict (Ioo t₀ t₁))) :
    krENorm γ t₀ t₁ f ≤
      ENNReal.ofReal (max 1 (t₁ - t₀)) * eLpNorm f ⊤ (volume.restrict (Ioo t₀ t₁)) := by
  rw [krENorm_le_iff]; intro r hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hrγ : ENNReal.ofReal (r ^ (-γ)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      ((Real.rpow_le_rpow_of_exponent_le hr (neg_nonpos.mpr hγ)).trans_eq (Real.rpow_zero r))
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := ENNReal.ofReal r) (q := ⊤) le_top hf
  simp only [ENNReal.toReal_ofReal hr_pos.le, ENNReal.toReal_top, div_zero, sub_zero,
    Measure.restrict_apply_univ, Real.volume_Ioo] at hcomp
  have hM1 : 1 ≤ max 1 (t₁ - t₀) := le_max_left _ _
  have hvol : ENNReal.ofReal (t₁ - t₀) ^ (1 / r) ≤ ENNReal.ofReal (max 1 (t₁ - t₀)) :=
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (by positivity)).trans <|
      (ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le hM1)).trans_le <|
        ENNReal.ofReal_le_ofReal
          (by simpa using Real.rpow_le_rpow_of_exponent_le hM1 (div_le_one_of_le₀ hr hr_pos.le))
  calc
    ENNReal.ofReal (r ^ (-γ)) * eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))
      ≤ 1 * (eLpNorm f ⊤ (volume.restrict (Ioo t₀ t₁)) * ENNReal.ofReal (t₁ - t₀) ^ (1 / r)) :=
        mul_le_mul' hrγ hcomp
    _ ≤ 1 * (eLpNorm f ⊤ (volume.restrict (Ioo t₀ t₁)) * ENNReal.ofReal (max 1 (t₁ - t₀))) := by
        gcongr
    _ = ENNReal.ofReal (max 1 (t₁ - t₀)) * eLpNorm f ⊤ (volume.restrict (Ioo t₀ t₁)) := by ring

/-- Every $L^\infty(t_0, t_1; X)$ function belongs to $K_\gamma(t_0, t_1; X)$ for $\gamma \ge 0$. -/
theorem memKR_of_memLp_top {γ t₀ t₁ : ℝ} {f : ℝ → X} (hγ : 0 ≤ γ)
    (hf : MemLp f ⊤ (volume.restrict (Ioo t₀ t₁))) : MemKR γ t₀ t₁ f :=
  MemKR.of_krENorm_lt_top <|
    (krENorm_le_max_mul_eLpNorm_top hγ t₀ t₁ hf.aestronglyMeasurable).trans_lt <|
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hf)

/-- Constant functions belong to $K_\gamma(t_0, t_1; X)$ for every $\gamma \ge 0$. -/
theorem memKR_const {γ : ℝ} (hγ : 0 ≤ γ) (t₀ t₁ : ℝ) (x : X) : MemKR γ t₀ t₁ (fun _ ↦ x) :=
  memKR_of_memLp_top hγ (memLp_top_const x)

end SeminormAndMembership

section NormedSpaceAPI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem krENorm_const_smul (γ t₀ t₁ c : ℝ) (f : ℝ → X) :
    krENorm γ t₀ t₁ (c • f) = ENNReal.ofReal |c| * krENorm γ t₀ t₁ f := by
  have hc : ‖c‖ₑ = ENNReal.ofReal |c| := by rw [← ofReal_norm, Real.norm_eq_abs]
  simp_rw [krENorm_def, ENNReal.mul_iSup, eLpNorm_const_smul, hc]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ by ring

theorem krNorm_const_smul (γ t₀ t₁ c : ℝ) (f : ℝ → X) :
    krNorm γ t₀ t₁ (c • f) = |c| * krNorm γ t₀ t₁ f := by
  rw [krNorm_def, krENorm_const_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c),
    ← krNorm_def]

theorem MemKR.const_smul {γ t₀ t₁ : ℝ} {f : ℝ → X} (hf : MemKR γ t₀ t₁ f) (c : ℝ) :
    MemKR γ t₀ t₁ (c • f) :=
  MemKR.of_krENorm_lt_top <| by
    rw [krENorm_const_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2

variable (X) in
/-- The Karapetyants–Rubin $\mathbb{R}$-submodule $K_\gamma(t_0, t_1; X)$ inside the ambient
almost-everywhere equivalence-class space $\mathbb{R} \to_{\mathrm{volume}|_{(t_0, t_1)}} X$. -/
noncomputable def krSubmodule (γ t₀ t₁ : ℝ) :
    Submodule ℝ (ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) where
  carrier := {f | MemKR γ t₀ t₁ (⇑f)}
  zero_mem' := (memKR_zero γ t₀ t₁).congr_ae AEEqFun.coeFn_zero.symm
  add_mem' {f g} hf hg := (hf.add hg).congr_ae (AEEqFun.coeFn_add f g).symm
  smul_mem' c {f} hf := (hf.const_smul c).congr_ae (AEEqFun.coeFn_smul c f).symm

@[simp, grind =]
theorem mem_krSubmodule_iff {γ t₀ t₁ : ℝ} {f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X} :
    f ∈ krSubmodule X γ t₀ t₁ ↔ MemKR γ t₀ t₁ (⇑f) := by rfl

/-- $K_\gamma(t_0, t_1; X)$ is contained in $\bigcap_{r \ge 1} L^r(t_0, t_1; X)$. -/
theorem krSubmodule_le_interAllLpSubmodule (γ t₀ t₁ : ℝ) :
    krSubmodule X γ t₀ t₁ ≤ interAllLpSubmodule X t₀ t₁ :=
  fun _ hf ↦ mem_interAllLpSubmodule_iff.mpr hf.1

variable (X) in
/-- Bundled Karapetyants–Rubin Banach space $K_\gamma(t_0, t_1; X)$ of almost-everywhere
equivalence classes on $(t_0, t_1)$ with finite Karapetyants–Rubin norm. -/
@[ext]
structure KarapetyantsRubin (γ t₀ t₁ : ℝ) where
  /-- Underlying almost-everywhere equivalence class in
  $\mathbb{R} \to_{\mathrm{volume}|_{(t_0, t_1)}} X$. -/
  toAEEqFun : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X
  /-- Proof that `toAEEqFun` belongs to `krSubmodule X γ t₀ t₁`. -/
  mem_kr : toAEEqFun ∈ krSubmodule X γ t₀ t₁

namespace KarapetyantsRubin

variable {γ t₀ t₁ : ℝ}

theorem memKR (f : KarapetyantsRubin X γ t₀ t₁) : MemKR γ t₀ t₁ (⇑f.toAEEqFun) := f.mem_kr

theorem toAEEqFun_injective : Function.Injective (toAEEqFun : KarapetyantsRubin X γ t₀ t₁ → _) :=
  fun _ _ ↦ KarapetyantsRubin.ext

/-- Zero element of $K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instZero : Zero (KarapetyantsRubin X γ t₀ t₁) :=
  ⟨⟨0, (krSubmodule X γ t₀ t₁).zero_mem⟩⟩

/-- Addition on $K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instAdd : Add (KarapetyantsRubin X γ t₀ t₁) :=
  ⟨fun f g ↦ ⟨f.toAEEqFun + g.toAEEqFun, (krSubmodule X γ t₀ t₁).add_mem f.mem_kr g.mem_kr⟩⟩

/-- Negation on $K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instNeg : Neg (KarapetyantsRubin X γ t₀ t₁) :=
  ⟨fun f ↦ ⟨-f.toAEEqFun, (krSubmodule X γ t₀ t₁).neg_mem f.mem_kr⟩⟩

/-- Subtraction on $K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instSub : Sub (KarapetyantsRubin X γ t₀ t₁) :=
  ⟨fun f g ↦ ⟨f.toAEEqFun - g.toAEEqFun, (krSubmodule X γ t₀ t₁).sub_mem f.mem_kr g.mem_kr⟩⟩

/-- Natural-number scalar multiplication on $K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instSMulNat : SMul ℕ (KarapetyantsRubin X γ t₀ t₁) :=
  ⟨fun n f ↦ ⟨n • f.toAEEqFun, (krSubmodule X γ t₀ t₁).nsmul_mem f.mem_kr n⟩⟩

/-- Integer scalar multiplication on $K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instSMulInt : SMul ℤ (KarapetyantsRubin X γ t₀ t₁) :=
  ⟨fun n f ↦ ⟨n • f.toAEEqFun, (krSubmodule X γ t₀ t₁).toAddSubgroup.zsmul_mem f.mem_kr n⟩⟩

/-- Real scalar multiplication on $K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instSMulReal : SMul ℝ (KarapetyantsRubin X γ t₀ t₁) :=
  ⟨fun c f ↦ ⟨c • f.toAEEqFun, (krSubmodule X γ t₀ t₁).smul_mem c f.mem_kr⟩⟩

@[simp, grind =] theorem zero_toAEEqFun : (0 : KarapetyantsRubin X γ t₀ t₁).toAEEqFun = 0 := by rfl
@[simp, grind =] theorem add_toAEEqFun (f g : KarapetyantsRubin X γ t₀ t₁) :
    (f + g).toAEEqFun = f.toAEEqFun + g.toAEEqFun := by rfl
@[simp, grind =] theorem neg_toAEEqFun (f : KarapetyantsRubin X γ t₀ t₁) :
    (-f).toAEEqFun = -f.toAEEqFun := by rfl
@[simp, grind =] theorem sub_toAEEqFun (f g : KarapetyantsRubin X γ t₀ t₁) :
    (f - g).toAEEqFun = f.toAEEqFun - g.toAEEqFun := by rfl
@[simp, grind =] theorem smul_toAEEqFun (c : ℝ) (f : KarapetyantsRubin X γ t₀ t₁) :
    (c • f).toAEEqFun = c • f.toAEEqFun := by rfl

/-- Norm on $K_\gamma(t_0, t_1; X)$ given by `krNorm γ t₀ t₁`. -/
noncomputable instance instNorm : Norm (KarapetyantsRubin X γ t₀ t₁) :=
  ⟨fun f ↦ krNorm γ t₀ t₁ (⇑f.toAEEqFun)⟩

theorem norm_def (f : KarapetyantsRubin X γ t₀ t₁) : ‖f‖ = krNorm γ t₀ t₁ (⇑f.toAEEqFun) := by rfl

/-- Normed additive commutative group structure on $K_\gamma(t_0, t_1; X)$ with
$\|f\| = \sup_{r \ge 1} r^{-\gamma} \|f\|_{L^r(t_0, t_1; X)}$. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (KarapetyantsRubin X γ t₀ t₁) := by
  let grp : AddCommGroup (KarapetyantsRubin X γ t₀ t₁) :=
    toAEEqFun_injective.addCommGroup toAEEqFun (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
      (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)
  let N : AddGroupNorm (KarapetyantsRubin X γ t₀ t₁) :=
    { toFun := Norm.norm
      map_zero' := by
        rw [norm_def, zero_toAEEqFun, krNorm_congr_ae AEEqFun.coeFn_zero, krNorm_zero]
      add_le' := fun f g ↦ by
        rw [norm_def, norm_def, norm_def, add_toAEEqFun,
          krNorm_congr_ae (AEEqFun.coeFn_add f.toAEEqFun g.toAEEqFun)]
        exact krNorm_add_le f.memKR g.memKR
      neg' := fun f ↦ by
        rw [norm_def, norm_def, neg_toAEEqFun,
          krNorm_congr_ae (AEEqFun.coeFn_neg f.toAEEqFun), krNorm_neg]
      eq_zero_of_map_eq_zero' := fun f hf0 ↦ by
        ext1; rw [norm_def, krNorm_def] at hf0
        have hen0 : krENorm γ t₀ t₁ (⇑f.toAEEqFun) = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp hf0).resolve_right f.memKR.krENorm_ne_top
        have hl1 : eLpNorm (⇑f.toAEEqFun) 1 (volume.restrict (Ioo t₀ t₁)) = 0 :=
          le_antisymm ((eLpNorm_one_le_krENorm γ t₀ t₁ _).trans_eq hen0) bot_le
        exact AEEqFun.ext
          (((eLpNorm_eq_zero_iff one_ne_zero).mp hl1).trans AEEqFun.coeFn_zero.symm) }
  exact N.toNormedAddCommGroup

theorem ofReal_norm (f : KarapetyantsRubin X γ t₀ t₁) :
    ENNReal.ofReal ‖f‖ = krENorm γ t₀ t₁ (⇑f.toAEEqFun) := by
  rw [norm_def]; exact f.memKR.ofReal_krNorm

/-- Normed $\mathbb{R}$-vector space structure on $K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (KarapetyantsRubin X γ t₀ t₁) :=
  { toAEEqFun_injective.module ℝ
      { toFun := toAEEqFun, map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
      (fun _ _ ↦ by rfl) with
    norm_smul_le := fun c f ↦ by
      rw [norm_def, smul_toAEEqFun, krNorm_congr_ae (AEEqFun.coeFn_smul c f.toAEEqFun),
        krNorm_const_smul, Real.norm_eq_abs, norm_def] }

/-- Canonical projection from $K_\gamma(t_0, t_1; X)$ to $L^r(t_0, t_1; X)$ for $r \ge 1$. -/
noncomputable def toLp (f : KarapetyantsRubin X γ t₀ t₁) (r : ℝ) (hr : 1 ≤ r) :
    Lp X (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) :=
  ⟨f.toAEEqFun, Lp.mem_Lp_iff_memLp.mpr (f.memKR.memLp hr)⟩

@[simp, grind =] theorem coe_toLp (f : KarapetyantsRubin X γ t₀ t₁) (r : ℝ) (hr : 1 ≤ r) :
    (f.toLp r hr : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) = f.toAEEqFun := by rfl
@[simp] theorem toLp_zero (r : ℝ) (hr : 1 ≤ r) :
    (0 : KarapetyantsRubin X γ t₀ t₁).toLp r hr = 0 := by rfl
@[simp] theorem toLp_add (f g : KarapetyantsRubin X γ t₀ t₁) (r : ℝ) (hr : 1 ≤ r) :
    (f + g).toLp r hr = f.toLp r hr + g.toLp r hr := by rfl
@[simp] theorem toLp_sub (f g : KarapetyantsRubin X γ t₀ t₁) (r : ℝ) (hr : 1 ≤ r) :
    (f - g).toLp r hr = f.toLp r hr - g.toLp r hr := by rfl
@[simp] theorem toLp_smul (c : ℝ) (f : KarapetyantsRubin X γ t₀ t₁) (r : ℝ) (hr : 1 ≤ r) :
    (c • f).toLp r hr = c • f.toLp r hr := by rfl

/-- For every $f \in K_\gamma(t_0, t_1; X)$ and $r \ge 1$,
$\|f\|_{L^r(t_0, t_1; X)} \le r^\gamma \|f\|_{K_\gamma(t_0, t_1; X)}$. -/
theorem norm_toLp_le (f : KarapetyantsRubin X γ t₀ t₁) {r : ℝ} (hr : 1 ≤ r) :
    ‖f.toLp r hr‖ ≤ r ^ γ * ‖f‖ := by
  have heq : f.toLp r hr = (f.memKR.memLp hr).toLp (⇑f.toAEEqFun) := by
    ext1; exact (AEEqFun.coeFn_mk _ _).symm
  rw [heq, norm_def]; exact norm_toLp_le_rpow_mul_krNorm f.memKR hr

/-- When $X$ is a Banach space, $K_\gamma(t_0, t_1; X)$ is complete for all $\gamma, t_0, t_1$. -/
noncomputable instance instCompleteSpace [CompleteSpace X] :
    CompleteSpace (KarapetyantsRubin X γ t₀ t₁) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let μ : Measure ℝ := volume.restrict (Ioo t₀ t₁)
  let I := {r : ℝ // 1 ≤ r}
  have hfact (r : I) : Fact (1 ≤ ENNReal.ofReal r.1) := ⟨ENNReal.one_le_ofReal.mpr r.2⟩
  have hlim_ex (r : I) :
      ∃ g : Lp X (ENNReal.ofReal r.1) μ, Tendsto (fun n ↦ (u n).toLp r.1 r.2) atTop (𝓝 g) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hrγ : 0 < r.1 ^ γ := Real.rpow_pos_of_pos (zero_lt_one.trans_le r.2) γ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / r.1 ^ γ) (div_pos hε hrγ)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm, ← toLp_sub]
    calc
      ‖(u n - u m).toLp r.1 r.2‖ ≤ r.1 ^ γ * ‖u n - u m‖ := norm_toLp_le (u n - u m) r.2
      _ < r.1 ^ γ * (ε / r.1 ^ γ) := by gcongr; rw [← dist_eq_norm]; exact hN n hn m hm
      _ = ε := mul_div_cancel₀ ε hrγ.ne'
  choose gLp hgLp using hlim_ex
  let oneI : I := ⟨1, le_rfl⟩
  let g₀ : ℝ →ₘ[μ] X := (gLp oneI : ℝ →ₘ[μ] X)
  have hg_coe (r : I) : (gLp r : ℝ →ₘ[μ] X) = g₀ := by
    let ι : Lp X (ENNReal.ofReal r.1) μ → Lp X (ENNReal.ofReal oneI.1) μ :=
      fun h ↦ ⟨(h : ℝ →ₘ[μ] X), Lp.antitone (ENNReal.ofReal_le_ofReal r.2) h.2⟩
    have hι_tendsto : Tendsto (fun n ↦ ι ((u n).toLp r.1 r.2)) atTop (𝓝 (ι (gLp r))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      let C : ℝ := (μ univ ^ (1 / (ENNReal.ofReal oneI.1).toReal -
        1 / (ENNReal.ofReal r.1).toReal)).toReal
      have hg_zero : Tendsto (fun n ↦ ‖(u n).toLp r.1 r.2 - gLp r‖ * C) atTop (𝓝 0) := by
        simpa [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp (hgLp r)).mul_const C
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hg_zero
      have hdiff : ι ((u n).toLp r.1 r.2) - ι (gLp r) = ι ((u n).toLp r.1 r.2 - gLp r) := rfl
      rw [hdiff, Lp.norm_def, Lp.norm_def]
      have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := ENNReal.ofReal oneI.1) (q := ENNReal.ofReal r.1) (ENNReal.ofReal_le_ofReal r.2)
        ((u n).toLp r.1 r.2 - gLp r).1.aestronglyMeasurable
      have hlt_r : eLpNorm (⇑((u n).toLp r.1 r.2 - gLp r)) (ENNReal.ofReal r.1) μ ≠ ⊤ :=
        (Lp.mem_Lp_iff_eLpNorm_lt_top.mp ((u n).toLp r.1 r.2 - gLp r).2).ne
      have hlt_pow : μ univ ^ (1 / (ENNReal.ofReal oneI.1).toReal -
          1 / (ENNReal.ofReal r.1).toReal) ≠ ⊤ := by
        refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top μ univ)
        rw [ENNReal.toReal_ofReal zero_le_one,
          ENNReal.toReal_ofReal (zero_lt_one.trans_le r.2).le, sub_nonneg]
        exact one_div_le_one_div_of_le zero_lt_one r.2
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hlt_r hlt_pow) hcomp).trans_eq
        ENNReal.toReal_mul
    have hι_eq (n : ℕ) : ι ((u n).toLp r.1 r.2) = (u n).toLp oneI.1 oneI.2 := rfl
    simp_rw [hι_eq] at hι_tendsto
    exact congrArg Subtype.val (tendsto_nhds_unique hι_tendsto (hgLp oneI))
  have hkey (n : ℕ) {C : ℝ} (hbound : ∀ᶠ m in atTop, ‖u n - u m‖ ≤ C) :
      krENorm γ t₀ t₁ (⇑((u n).toAEEqFun - g₀)) ≤ ENNReal.ofReal C := by
    rw [krENorm_le_iff]; intro r hr
    let rI : I := ⟨r, hr⟩
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hsub_val : (u n).toAEEqFun - g₀ = ((u n).toLp rI.1 rI.2 - gLp rI).1 := by
      change (u n).toAEEqFun - g₀ = (u n).toAEEqFun - (gLp rI : ℝ →ₘ[μ] X); rw [hg_coe rI]
    have heLp : eLpNorm (⇑((u n).toAEEqFun - g₀)) (ENNReal.ofReal r) μ =
        ENNReal.ofReal ‖(u n).toLp rI.1 rI.2 - gLp rI‖ := by
      rw [hsub_val]
      change eLpNorm (⇑((u n).toLp rI.1 rI.2 - gLp rI)) (ENNReal.ofReal rI.1) μ = _
      rw [Lp.norm_def, ENNReal.ofReal_toReal]
      exact (Lp.mem_Lp_iff_eLpNorm_lt_top.mp ((u n).toLp rI.1 rI.2 - gLp rI).2).ne
    rw [heLp, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htend : Tendsto (fun m ↦ r ^ (-γ) * ‖(u n).toLp rI.1 rI.2 - (u m).toLp rI.1 rI.2‖)
        atTop (𝓝 (r ^ (-γ) * ‖(u n).toLp rI.1 rI.2 - gLp rI‖)) :=
      ((tendsto_const_nhds.sub (hgLp rI)).norm).const_mul (r ^ (-γ))
    refine le_of_tendsto htend (hbound.mono fun m hm ↦ ?_)
    rw [← toLp_sub]
    calc
      r ^ (-γ) * ‖(u n - u m).toLp rI.1 rI.2‖
        ≤ r ^ (-γ) * (r ^ γ * ‖u n - u m‖) := by gcongr; exact norm_toLp_le (u n - u m) hr
      _ = ‖u n - u m‖ := by
          rw [← mul_assoc, ← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ C := hm
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  have hdiff_kr : (u N₁).toAEEqFun - g₀ ∈ krSubmodule X γ t₀ t₁ := by
    rw [mem_krSubmodule_iff]
    refine MemKR.of_krENorm_lt_top ((hkey N₁ (C := 1) ?_).trans_lt ENNReal.ofReal_lt_top)
    filter_upwards [eventually_ge_atTop N₁] with m hm
    rw [← dist_eq_norm]; exact (hN₁ N₁ le_rfl m hm).le
  have hg₀_kr : g₀ ∈ krSubmodule X γ t₀ t₁ := by
    rw [show g₀ = (u N₁).toAEEqFun - ((u N₁).toAEEqFun - g₀) by abel]
    exact (krSubmodule X γ t₀ t₁).sub_mem (u N₁).mem_kr hdiff_kr
  refine ⟨⟨g₀, hg₀_kr⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_def, sub_toAEEqFun, krNorm_def]
  have hle : krENorm γ t₀ t₁ (⇑((u n).toAEEqFun - g₀)) ≤ ENNReal.ofReal (ε / 2) := by
    refine hkey n ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    rw [← dist_eq_norm]; exact (hN n hn m hm).le
  linarith [(ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (half_pos hε).le)]

end KarapetyantsRubin

variable (X) in
/-- When $X$ is a Banach space, $K_\gamma(t_0, t_1; X)$ equipped with $\|\cdot\|_{K_\gamma}$ is a
Banach space. -/
theorem completeSpace_karapetyantsRubin [CompleteSpace X] (γ t₀ t₁ : ℝ) :
    CompleteSpace (KarapetyantsRubin X γ t₀ t₁) := inferInstance

end NormedSpaceAPI

/-! ### Continuous scale inclusions and $L^\infty$ embedding -/

section Inclusions

variable {X : Type*} [NormedAddCommGroup X]

theorem krENorm_mono_right {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (t₀ t₁ : ℝ) (f : ℝ → X) :
    krENorm γ₂ t₀ t₁ f ≤ krENorm γ₁ t₀ t₁ f := by
  rw [krENorm_le_iff]; intro r hr
  exact (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le hr (neg_le_neg hγ))) le_rfl).trans
    (le_krENorm_of_one_le hr f)

theorem MemKR.mono_exponent {γ₁ γ₂ t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemKR γ₁ t₀ t₁ f) (hγ : γ₁ ≤ γ₂) : MemKR γ₂ t₀ t₁ f :=
  ⟨hf.1, (krENorm_mono_right hγ t₀ t₁ f).trans_lt hf.2⟩

/-- For $f \in K_{\gamma_1}(t_0, t_1; X)$ and $\gamma_1 \le \gamma_2$,
$\|f\|_{K_{\gamma_2}(t_0, t_1; X)} \le \|f\|_{K_{\gamma_1}(t_0, t_1; X)}$. -/
theorem krNorm_mono_right {γ₁ γ₂ t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemKR γ₁ t₀ t₁ f) (hγ : γ₁ ≤ γ₂) : krNorm γ₂ t₀ t₁ f ≤ krNorm γ₁ t₀ t₁ f :=
  ENNReal.toReal_mono hf.krENorm_ne_top (krENorm_mono_right hγ t₀ t₁ f)

/-- For $\gamma \ge 0$ and $f \in L^\infty(t_0, t_1; X)$,
$\|f\|_{K_\gamma(t_0, t_1; X)} \le \max(1, t_1 - t_0) \|f\|_{L^\infty(t_0, t_1; X)}$. -/
theorem krNorm_le_max_mul_norm_lp_top {γ t₀ t₁ : ℝ} (hγ : 0 ≤ γ)
    (f : Lp X ⊤ (volume.restrict (Ioo t₀ t₁))) :
    krNorm γ t₀ t₁ (⇑f) ≤ max 1 (t₁ - t₀) * ‖f‖ := by
  have hf_top : MemLp (⇑f) ⊤ (volume.restrict (Ioo t₀ t₁)) := Lp.mem_Lp_iff_memLp.mp f.2
  rw [krNorm_def, Lp.norm_def,
    ← ENNReal.toReal_ofReal (zero_le_one.trans (le_max_left 1 (t₁ - t₀))), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLp_iff.mp hf_top).ne)
    (krENorm_le_max_mul_eLpNorm_top hγ t₀ t₁ hf_top.aestronglyMeasurable)

variable [NormedSpace ℝ X]

variable (X) in
/-- Monotonicity of Karapetyants–Rubin submodules: for $\gamma_1 \le \gamma_2$,
$K_{\gamma_1}(t_0, t_1; X) \le K_{\gamma_2}(t_0, t_1; X)$. -/
theorem krSubmodule_mono {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (t₀ t₁ : ℝ) :
    krSubmodule X γ₁ t₀ t₁ ≤ krSubmodule X γ₂ t₀ t₁ := fun _ hf ↦ hf.mono_exponent hγ

namespace KarapetyantsRubin

variable (X) in
/-- Continuous linear inclusion $K_{\gamma_1}(t_0, t_1; X) \hookrightarrow
K_{\gamma_2}(t_0, t_1; X)$ for $\gamma_1 \le \gamma_2$, with operator norm at most $1$. -/
noncomputable def inclusionCLM {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (t₀ t₁ : ℝ) :
    KarapetyantsRubin X γ₁ t₀ t₁ →L[ℝ] KarapetyantsRubin X γ₂ t₀ t₁ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ KarapetyantsRubin.mk f.toAEEqFun (krSubmodule_mono X hγ t₀ t₁ f.mem_kr)
      map_add' := fun _ _ ↦ by rfl
      map_smul' := fun _ _ ↦ by rfl }
    1 fun f ↦ by
      change krNorm γ₂ t₀ t₁ (⇑f.toAEEqFun) ≤ 1 * ‖f‖
      rw [one_mul, norm_def]; exact krNorm_mono_right f.memKR hγ

@[simp, grind =]
theorem inclusionCLM_toAEEqFun {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (t₀ t₁ : ℝ)
    (f : KarapetyantsRubin X γ₁ t₀ t₁) : (inclusionCLM X hγ t₀ t₁ f).toAEEqFun = f.toAEEqFun := by
  rfl

/-- The scale inclusion $K_{\gamma_1}(t_0, t_1; X) \hookrightarrow K_{\gamma_2}(t_0, t_1; X)$ is
injective. -/
theorem inclusionCLM_injective {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (t₀ t₁ : ℝ) :
    Function.Injective (inclusionCLM X hγ t₀ t₁) :=
  fun _ _ h ↦ KarapetyantsRubin.ext (by simpa using congrArg toAEEqFun h)

/-- The scale inclusion $K_{\gamma_1}(t_0, t_1; X) \hookrightarrow K_{\gamma_2}(t_0, t_1; X)$ has
operator norm at most $1$. -/
theorem norm_inclusionCLM_le {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (t₀ t₁ : ℝ) :
    ‖inclusionCLM X hγ t₀ t₁‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

end KarapetyantsRubin

variable (X) in
/-- For $\gamma \ge 0$, $L^\infty(t_0, t_1; X)$ is contained in $K_\gamma(t_0, t_1; X)$. -/
theorem lpSubmodule_top_le_krSubmodule {γ : ℝ} (hγ : 0 ≤ γ) (t₀ t₁ : ℝ) :
    Lp.LpSubmodule ℝ X ⊤ (volume.restrict (Ioo t₀ t₁)) ≤ krSubmodule X γ t₀ t₁ :=
  fun _ hf ↦ memKR_of_memLp_top hγ (Lp.mem_Lp_iff_memLp.mp hf)

end Inclusions

end Papers.arxiv_2408_10180
