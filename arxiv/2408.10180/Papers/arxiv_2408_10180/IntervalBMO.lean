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

public import Mathlib.MeasureTheory.Integral.Average
public import Papers.arxiv_2408_10180.LocalLebesgue

import TauCeti.MeasureTheory.Integral.Average

/-!
# Vector-Valued Interval BMO Spaces on Bounded Intervals

Develops the vector-valued space $BMO(t_0, t_1; X)$ of functions of bounded mean oscillation over
compact subintervals $[a, b] \subset (t_0, t_1)$, constructs a dyadic compact-subinterval exhaustion
of $(t_0, t_1)$ to prove automatic global $L^1(t_0, t_1; X)$ integrability on bounded intervals,
establishes the continuous $L^\infty(t_0, t_1; X) \subseteq BMO(t_0, t_1; X)$ inclusion with
seminorm factor $2$, and proves affine-rescaling invariance of the interval BMO seminorm from
$(0, 1)$ to $(t_0, t_1)$.

## Main declarations

- `Papers.«arxiv-2408.10180».intervalAvg`, `Papers.«arxiv-2408.10180».intervalBMOENorm`,
  `Papers.«arxiv-2408.10180».intervalBMOSeminorm`, `Papers.«arxiv-2408.10180».MemIntervalBMO`:
  subinterval Bochner mean, extended-nonnegative and real BMO seminorms, and membership predicate
  on $(t_0, t_1)$.
- `Papers.«arxiv-2408.10180».intervalExhaustion`,
  `Papers.«arxiv-2408.10180».lintegral_Ioo_eq_iSup_intervalExhaustion`: dyadic compact-subinterval
  exhaustion of $(t_0, t_1)$ and monotone Lebesgue-integral supremum identity.
- `Papers.«arxiv-2408.10180».MemIntervalBMO.integrableOn`,
  `Papers.«arxiv-2408.10180».intervalBMOSubmodule`,
  `Papers.«arxiv-2408.10180».intervalBMOSubmodule_le_lpSubmodule_one`: global $L^1(t_0, t_1; X)$
  integrability and the $\mathbb{R}$-submodule $BMO(t_0, t_1; X)$.
- `Papers.«arxiv-2408.10180».memIntervalBMO_of_memLp_top`,
  `Papers.«arxiv-2408.10180».intervalBMOSeminorm_le_two_mul_norm_lp_top`,
  `Papers.«arxiv-2408.10180».lpSubmodule_top_le_intervalBMOSubmodule`: factor-$2$ seminorm bound
  and submodule inclusion $L^\infty(t_0, t_1; X) \le BMO(t_0, t_1; X)$.
- `Papers.«arxiv-2408.10180».intervalBMOENorm_comp_affine`,
  `Papers.«arxiv-2408.10180».intervalBMOSeminorm_comp_affine`: affine-rescaling invariance of the
  interval BMO seminorm from $(0, 1)$ to $(t_0, t_1)$.

## Source correspondence

* `main.tex` (Section 4.1, Definition 12 & Remark 13, lines 270–288):
  `Papers.«arxiv-2408.10180».intervalAvg`, `Papers.«arxiv-2408.10180».intervalBMOENorm`,
  `Papers.«arxiv-2408.10180».intervalBMOSeminorm`,
  `Papers.«arxiv-2408.10180».intervalBMOSeminorm_le_iff`,
  `Papers.«arxiv-2408.10180».MemIntervalBMO`, `Papers.«arxiv-2408.10180».intervalBMOSubmodule`,
  `Papers.«arxiv-2408.10180».intervalBMOSeminorm_const`,
  `Papers.«arxiv-2408.10180».exists_ne_zero_intervalBMOSeminorm_eq_zero`.
* `main.tex` (Section 4.1, Proposition 14, `\label{propaux04}`,
  lines 292–299, $L^\infty \subseteq BMO$ inclusion):
  `Papers.«arxiv-2408.10180».intervalBMOENorm_le_two_mul_eLpNorm_top`,
  `Papers.«arxiv-2408.10180».memIntervalBMO_of_memLp_top`,
  `Papers.«arxiv-2408.10180».intervalBMOSeminorm_le_two_mul_norm_lp_top`,
  `Papers.«arxiv-2408.10180».lpSubmodule_top_le_intervalBMOSubmodule`,
  `Papers.«arxiv-2408.10180».intervalBMOENorm_comp_affine`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Interval averages, BMO seminorm, and global $L^1$ integrability -/

section IntervalBMO

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Subinterval Bochner mean $\mathrm{avg}_{[a, b]}(f) = (b - a)^{-1} \int_{[a, b]} f(s)\,ds$. -/
noncomputable def intervalAvg (a b : ℝ) (f : ℝ → X) : X :=
  (b - a)⁻¹ • ∫ s in Icc a b, f s

/-- Definitional unfolding of `intervalAvg`. -/
lemma intervalAvg_def (a b : ℝ) (f : ℝ → X) :
    intervalAvg a b f = (b - a)⁻¹ • ∫ s in Icc a b, f s := by
  rfl

/-- For $a < b$, `intervalAvg a b f` agrees with `⨍ s in Icc a b, f s`. -/
theorem intervalAvg_eq_setAverage {a b : ℝ} (hab : a < b) (f : ℝ → X) :
    intervalAvg a b f = ⨍ s in Icc a b, f s := by
  rw [intervalAvg_def, setAverage_eq, Real.volume_real_Icc_of_le hab.le]

/-- For $a < b$, `intervalAvg a b f` agrees with `⨍ s in Ioo a b, f s`. -/
theorem intervalAvg_eq_setAverage_Ioo {a b : ℝ} (hab : a < b) (f : ℝ → X) :
    intervalAvg a b f = ⨍ s in Ioo a b, f s := by
  rw [intervalAvg_eq_setAverage hab, setAverage_congr Ioo_ae_eq_Icc]

/-- The subinterval Bochner mean of the zero function vanishes. -/
@[simp]
theorem intervalAvg_zero (a b : ℝ) : intervalAvg a b (0 : ℝ → X) = 0 := by
  simp [intervalAvg_def]

/-- On a nondegenerate interval $a < b$ in a Banach space, the subinterval Bochner mean of a
constant function equals that constant. -/
theorem intervalAvg_const [CompleteSpace X] {a b : ℝ} (hab : a < b) (x : X) :
    intervalAvg a b (fun _ ↦ x) = x := by
  rw [intervalAvg_eq_setAverage hab,
    setAverage_const (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
      measure_Icc_lt_top.ne x]

/-- Scalar homogeneity of `intervalAvg`. -/
theorem intervalAvg_const_smul (a b c : ℝ) (f : ℝ → X) :
    intervalAvg a b (c • f) = c • intervalAvg a b f := by
  rw [intervalAvg_def, intervalAvg_def, Pi.smul_def, integral_smul, smul_comm]

/-- Extended-nonnegative interval BMO seminorm
$\sup_{[a, b] \subset (t_0, t_1)} \fint_{[a, b]} \|f(s) - \fint_{[a, b]} f\|_e\,ds$. -/
noncomputable def intervalBMOENorm (t₀ t₁ : ℝ) (f : ℝ → X) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : t₀ < a) (_ : a < b) (_ : b < t₁),
    ⨍⁻ s in Icc a b, ‖f s - ⨍ u in Icc a b, f u‖ₑ

/-- Definitional unfolding of `intervalBMOENorm`. -/
lemma intervalBMOENorm_def (t₀ t₁ : ℝ) (f : ℝ → X) :
    intervalBMOENorm t₀ t₁ f = ⨆ (a : ℝ) (b : ℝ) (_ : t₀ < a) (_ : a < b) (_ : b < t₁),
      ⨍⁻ s in Icc a b, ‖f s - ⨍ u in Icc a b, f u‖ₑ := by
  rfl

/-- Real-valued interval BMO seminorm $[f]_{BMO(t_0, t_1; X)}$, defined as
`(intervalBMOENorm t₀ t₁ f).toReal`. -/
noncomputable def intervalBMOSeminorm (t₀ t₁ : ℝ) (f : ℝ → X) : ℝ :=
  (intervalBMOENorm t₀ t₁ f).toReal

/-- Definitional unfolding of `intervalBMOSeminorm`. -/
lemma intervalBMOSeminorm_def (t₀ t₁ : ℝ) (f : ℝ → X) :
    intervalBMOSeminorm t₀ t₁ f = (intervalBMOENorm t₀ t₁ f).toReal := by
  rfl

/-- Membership of $f : \mathbb{R} \to X$ in $BMO(t_0, t_1; X)$: $f$ is locally Bochner integrable
on $(t_0, t_1)$ and has finite extended-nonnegative BMO seminorm on $(t_0, t_1)$. -/
def MemIntervalBMO (t₀ t₁ : ℝ) (f : ℝ → X) : Prop :=
  LocallyIntegrableOn f (Ioo t₀ t₁) ∧ intervalBMOENorm t₀ t₁ f < ⊤

/-- Definitional unfolding of `MemIntervalBMO`. -/
lemma memIntervalBMO_def (t₀ t₁ : ℝ) (f : ℝ → X) :
    MemIntervalBMO t₀ t₁ f =
      (LocallyIntegrableOn f (Ioo t₀ t₁) ∧ intervalBMOENorm t₀ t₁ f < ⊤) := by
  rfl

/-- Logical equivalence characterization of `MemIntervalBMO`. -/
@[grind =]
theorem memIntervalBMO_iff {t₀ t₁ : ℝ} {f : ℝ → X} :
    MemIntervalBMO t₀ t₁ f ↔
      LocallyIntegrableOn f (Ioo t₀ t₁) ∧ intervalBMOENorm t₀ t₁ f < ⊤ := by
  rfl

/-- On any compact subinterval $[a, b] \subset (t_0, t_1)$ with $a < b$, the extended-nonnegative
mean oscillation is bounded by `intervalBMOENorm t₀ t₁ f`. -/
theorem setLAverage_Icc_le_intervalBMOENorm {t₀ t₁ a b : ℝ}
    (ha : t₀ < a) (hab : a < b) (hb : b < t₁) (f : ℝ → X) :
    ⨍⁻ s in Icc a b, ‖f s - ⨍ u in Icc a b, f u‖ₑ ≤ intervalBMOENorm t₀ t₁ f := by
  rw [intervalBMOENorm_def]
  exact le_iSup₂_of_le a b (le_iSup₂_of_le ha hab (le_iSup_of_le hb le_rfl))

/-- Supremum upper-bound characterization of `intervalBMOENorm`. -/
theorem intervalBMOENorm_le_iff {t₀ t₁ : ℝ} {f : ℝ → X} {c : ℝ≥0∞} :
    intervalBMOENorm t₀ t₁ f ≤ c ↔
      ∀ a b, t₀ < a → a < b → b < t₁ → ⨍⁻ s in Icc a b, ‖f s - ⨍ u in Icc a b, f u‖ₑ ≤ c := by
  simp only [intervalBMOENorm_def, iSup_le_iff]

/-- When $t_1 \le t_0$, $(t_0, t_1)$ contains no proper subinterval $[a, b]$ with $a < b$, so
`intervalBMOENorm t₀ t₁ f = 0`. -/
theorem intervalBMOENorm_of_ge {t₀ t₁ : ℝ} (ht : t₁ ≤ t₀) (f : ℝ → X) :
    intervalBMOENorm t₀ t₁ f = 0 :=
  nonpos_iff_eq_zero.mp <| intervalBMOENorm_le_iff.mpr fun _ _ ha hab hb ↦ False.elim (by linarith)

/-- Nonnegativity of the real interval BMO seminorm $[f]_{BMO(t_0, t_1; X)}$. -/
theorem intervalBMOSeminorm_nonneg (t₀ t₁ : ℝ) (f : ℝ → X) : 0 ≤ intervalBMOSeminorm t₀ t₁ f :=
  ENNReal.toReal_nonneg

/-- Every function in $BMO(t_0, t_1; X)$ is locally Bochner integrable on $(t_0, t_1)$. -/
theorem MemIntervalBMO.locallyIntegrableOn {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) : LocallyIntegrableOn f (Ioo t₀ t₁) :=
  hf.1

/-- Every function in $BMO(t_0, t_1; X)$ is almost-everywhere strongly measurable on
$(t_0, t_1)$. -/
theorem MemIntervalBMO.aestronglyMeasurable {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) : AEStronglyMeasurable f (volume.restrict (Ioo t₀ t₁)) :=
  hf.1.aestronglyMeasurable

/-- Finiteness `< ⊤` of `intervalBMOENorm` for $f \in BMO(t_0, t_1; X)$. -/
theorem MemIntervalBMO.intervalBMOENorm_lt_top {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) : intervalBMOENorm t₀ t₁ f < ⊤ :=
  hf.2

/-- Non-topness `≠ ⊤` of `intervalBMOENorm` for $f \in BMO(t_0, t_1; X)$. -/
theorem MemIntervalBMO.intervalBMOENorm_ne_top {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) : intervalBMOENorm t₀ t₁ f ≠ ⊤ :=
  hf.2.ne

/-- Coercion of `intervalBMOSeminorm` back to `ℝ≥0∞` for $f \in BMO(t_0, t_1; X)$. -/
theorem MemIntervalBMO.ofReal_intervalBMOSeminorm {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) :
    ENNReal.ofReal (intervalBMOSeminorm t₀ t₁ f) = intervalBMOENorm t₀ t₁ f :=
  ENNReal.ofReal_toReal hf.intervalBMOENorm_ne_top

omit [NormedSpace ℝ X] in
/-- On an open interval $(t_0, t_1)$, $L^1_{\mathrm{loc}}(t_0, t_1; X)$ coincides with
`MeasureTheory.LocallyIntegrableOn`. -/
theorem locallyMemLpOn_one_iff_locallyIntegrableOn_Ioo {t₀ t₁ : ℝ} {f : ℝ → X} :
    LocallyMemLpOn f 1 (Ioo t₀ t₁) ↔ LocallyIntegrableOn f (Ioo t₀ t₁) :=
  locallyMemLpOn_one_iff_locallyIntegrableOn isOpen_Ioo.isLocallyClosed

/-- Restricting Lebesgue measure to $[a, b]$ with $t_0 < a$ and $b < t_1$ coincides with
restricting $\mathrm{volume}|_{(t_0, t_1)}$ to $(a, b)$. -/
theorem restrict_Icc_eq_restrict_Ioo_of_subinterval {t₀ t₁ a b : ℝ}
    (ha : t₀ < a) (hb : b < t₁) :
    volume.restrict (Icc a b) = (volume.restrict (Ioo t₀ t₁)).restrict (Ioo a b) := by
  rw [Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo ha.le hb.le),
    Measure.restrict_congr_set Ioo_ae_eq_Icc]

omit [NormedSpace ℝ X] in
/-- Any function locally Bochner integrable on $(t_0, t_1)$ is Bochner integrable on every
subinterval $[a, b]$ with $t_0 < a$ and $b < t_1$. -/
theorem integrableOn_Icc_of_locallyIntegrableOn {t₀ t₁ a b : ℝ} {f : ℝ → X}
    (hf : LocallyIntegrableOn f (Ioo t₀ t₁)) (ha : t₀ < a) (hb : b < t₁) :
    IntegrableOn f (Icc a b) := by
  rcases le_or_gt a b with hab | hab
  · exact (locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed).mp hf (Icc a b)
      (fun x hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩) isCompact_Icc
  · simp [Icc_eq_empty hab.not_ge]

/-- On every compact subinterval $[a, b] \subset (t_0, t_1)$ of a locally integrable function $f$,
the extended-nonnegative mean oscillation coincides with `ENNReal.ofReal` of
$(b - a)^{-1} \int_{[a, b]} \|f(s) - \mathrm{avg}_{[a, b]}(f)\|\,ds$. -/
theorem setLAverage_Icc_eq_ofReal_mul_setIntegral {t₀ t₁ a b : ℝ} {f : ℝ → X}
    (hf : LocallyIntegrableOn f (Ioo t₀ t₁)) (ha : t₀ < a) (hab : a < b) (hb : b < t₁) :
    ⨍⁻ s in Icc a b, ‖f s - ⨍ u in Icc a b, f u‖ₑ =
      ENNReal.ofReal ((b - a)⁻¹ * ∫ s in Icc a b, ‖f s - intervalAvg a b f‖) := by
  have hint : IntegrableOn (fun s ↦ f s - ⨍ u in Icc a b, f u) (Icc a b) :=
    (integrableOn_Icc_of_locallyIntegrableOn hf ha hb).sub
      (integrableOn_const measure_Icc_lt_top.ne)
  rw [TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hint, ← intervalAvg_eq_setAverage hab f,
    setAverage_eq, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]

/-- Characterization of `intervalBMOENorm t₀ t₁ f ≤ ENNReal.ofReal c` ($c \ge 0$) in terms of real
subinterval mean oscillations for locally integrable $f$. -/
theorem intervalBMOENorm_le_ofReal_iff {t₀ t₁ c : ℝ} {f : ℝ → X}
    (hf : LocallyIntegrableOn f (Ioo t₀ t₁)) (hc : 0 ≤ c) :
    intervalBMOENorm t₀ t₁ f ≤ ENNReal.ofReal c ↔ ∀ a b, t₀ < a → a < b → b < t₁ →
      (b - a)⁻¹ * ∫ s in Icc a b, ‖f s - intervalAvg a b f‖ ≤ c := by
  rw [intervalBMOENorm_le_iff]
  refine forall₂_congr fun a b ↦ imp_congr_right fun ha ↦ imp_congr_right fun hab ↦
    imp_congr_right fun hb ↦ ?_
  rw [setLAverage_Icc_eq_ofReal_mul_setIntegral hf ha hab hb, ENNReal.ofReal_le_ofReal_iff hc]

/-- For $f \in BMO(t_0, t_1; X)$ and any $[a, b] \subset (t_0, t_1)$,
$(b - a)^{-1} \int_{[a, b]} \|f(s) - \mathrm{avg}_{[a, b]}(f)\|\,ds \le [f]_{BMO(t_0, t_1; X)}$. -/
theorem setAverage_norm_sub_intervalAvg_le_intervalBMOSeminorm {t₀ t₁ a b : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (ha : t₀ < a) (hab : a < b) (hb : b < t₁) :
    (b - a)⁻¹ * ∫ s in Icc a b, ‖f s - intervalAvg a b f‖ ≤ intervalBMOSeminorm t₀ t₁ f := by
  have hle := setLAverage_Icc_le_intervalBMOENorm ha hab hb f
  rwa [setLAverage_Icc_eq_ofReal_mul_setIntegral hf.1 ha hab hb, ← hf.ofReal_intervalBMOSeminorm,
    ENNReal.ofReal_le_ofReal_iff (intervalBMOSeminorm_nonneg t₀ t₁ f)] at hle

/-- Real supremum characterization of $[f]_{BMO(t_0, t_1; X)} \le c$ for $f \in BMO(t_0, t_1; X)$
and $c \ge 0$. -/
theorem intervalBMOSeminorm_le_iff {t₀ t₁ c : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (hc : 0 ≤ c) :
    intervalBMOSeminorm t₀ t₁ f ≤ c ↔ ∀ a b, t₀ < a → a < b → b < t₁ →
      (b - a)⁻¹ * ∫ s in Icc a b, ‖f s - intervalAvg a b f‖ ≤ c := by
  rw [intervalBMOSeminorm_def, ← ENNReal.le_ofReal_iff_toReal_le hf.intervalBMOENorm_ne_top hc,
    intervalBMOENorm_le_ofReal_iff hf.1 hc]

/-- Sufficient criterion for `MemIntervalBMO` and a real bound on `intervalBMOSeminorm` from a
uniform real bound on all subinterval mean oscillations. -/
theorem memIntervalBMO_and_intervalBMOSeminorm_le_of_forall_Icc {t₀ t₁ c : ℝ} {f : ℝ → X}
    (hf : LocallyIntegrableOn f (Ioo t₀ t₁)) (hc : 0 ≤ c)
    (h : ∀ a b, t₀ < a → a < b → b < t₁ →
      (b - a)⁻¹ * ∫ s in Icc a b, ‖f s - intervalAvg a b f‖ ≤ c) :
    MemIntervalBMO t₀ t₁ f ∧ intervalBMOSeminorm t₀ t₁ f ≤ c := by
  have hmem : MemIntervalBMO t₀ t₁ f :=
    ⟨hf, ((intervalBMOENorm_le_ofReal_iff hf hc).mpr h).trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hmem, (intervalBMOSeminorm_le_iff hmem hc).mpr h⟩

/-- The extended-nonnegative interval BMO seminorm of the zero function vanishes. -/
@[simp]
theorem intervalBMOENorm_zero (t₀ t₁ : ℝ) : intervalBMOENorm t₀ t₁ (0 : ℝ → X) = 0 := by
  simp [intervalBMOENorm_def]

/-- The real interval BMO seminorm of the zero function vanishes. -/
@[simp]
theorem intervalBMOSeminorm_zero (t₀ t₁ : ℝ) : intervalBMOSeminorm t₀ t₁ (0 : ℝ → X) = 0 := by
  simp [intervalBMOSeminorm_def]

/-- The zero function belongs to $BMO(t_0, t_1; X)$. -/
@[simp]
theorem memIntervalBMO_zero (t₀ t₁ : ℝ) : MemIntervalBMO t₀ t₁ (0 : ℝ → X) :=
  ⟨locallyMemLpOn_one_iff_locallyIntegrableOn_Ioo.mp (locallyMemLpOn_zero 1 (Ioo t₀ t₁) volume),
    by simp⟩

/-- Almost-everywhere congruence invariance of `intervalBMOENorm` on $(t_0, t_1)$. -/
theorem intervalBMOENorm_congr_ae {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Ioo t₀ t₁)] g) :
    intervalBMOENorm t₀ t₁ f = intervalBMOENorm t₀ t₁ g := by
  rw [intervalBMOENorm_def, intervalBMOENorm_def]
  refine iSup_congr fun a ↦ iSup_congr fun b ↦ iSup_congr fun ha ↦ iSup_congr fun _ ↦
    iSup_congr fun hb ↦ ?_
  have hsub : f =ᵐ[volume.restrict (Icc a b)] g := by
    rw [restrict_Icc_eq_restrict_Ioo_of_subinterval ha hb]; exact ae_restrict_of_ae hfg
  rw [average_congr hsub]; exact laverage_congr (hsub.mono fun s hs ↦ by dsimp only; rw [hs])

/-- Almost-everywhere congruence invariance of `intervalBMOSeminorm` on $(t_0, t_1)$. -/
theorem intervalBMOSeminorm_congr_ae {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Ioo t₀ t₁)] g) :
    intervalBMOSeminorm t₀ t₁ f = intervalBMOSeminorm t₀ t₁ g := by
  rw [intervalBMOSeminorm_def, intervalBMOENorm_congr_ae hfg, ← intervalBMOSeminorm_def]

/-- `MemIntervalBMO` is preserved under almost-everywhere equality on $(t_0, t_1)$. -/
theorem MemIntervalBMO.congr_ae {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (hfg : f =ᵐ[volume.restrict (Ioo t₀ t₁)] g) :
    MemIntervalBMO t₀ t₁ g :=
  ⟨locallyMemLpOn_one_iff_locallyIntegrableOn_Ioo.mp
      ((locallyMemLpOn_one_iff_locallyIntegrableOn_Ioo.mpr hf.1).congr_ae hfg),
    by rw [← intervalBMOENorm_congr_ae hfg]; exact hf.2⟩

/-- Almost-everywhere congruence equivalence for `MemIntervalBMO` on $(t_0, t_1)$. -/
theorem memIntervalBMO_congr_ae {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Ioo t₀ t₁)] g) :
    MemIntervalBMO t₀ t₁ f ↔ MemIntervalBMO t₀ t₁ g :=
  ⟨fun h ↦ h.congr_ae hfg, fun h ↦ h.congr_ae hfg.symm⟩

/-- Scalar homogeneity of `intervalBMOENorm`. -/
theorem intervalBMOENorm_const_smul (t₀ t₁ c : ℝ) (f : ℝ → X) :
    intervalBMOENorm t₀ t₁ (c • f) = ENNReal.ofReal |c| * intervalBMOENorm t₀ t₁ f := by
  have hc : ‖c‖ₑ = ENNReal.ofReal |c| := by rw [← ofReal_norm, Real.norm_eq_abs]
  simp only [intervalBMOENorm_def, Pi.smul_apply,
    TauCeti.setLAverage_enorm_const_smul_sub_setAverage, hc, ENNReal.mul_iSup]

/-- Scalar homogeneity of `intervalBMOSeminorm`. -/
theorem intervalBMOSeminorm_const_smul (t₀ t₁ c : ℝ) (f : ℝ → X) :
    intervalBMOSeminorm t₀ t₁ (c • f) = |c| * intervalBMOSeminorm t₀ t₁ f := by
  rw [intervalBMOSeminorm_def, intervalBMOENorm_const_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), ← intervalBMOSeminorm_def]

/-- `MemIntervalBMO` is closed under real scalar multiplication. -/
theorem MemIntervalBMO.const_smul {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (c : ℝ) : MemIntervalBMO t₀ t₁ (c • f) :=
  ⟨locallyMemLpOn_one_iff_locallyIntegrableOn_Ioo.mp
      ((locallyMemLpOn_one_iff_locallyIntegrableOn_Ioo.mpr hf.1).const_smul c),
    by rw [intervalBMOENorm_const_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2⟩

/-- Negation invariance of `intervalBMOENorm`. -/
@[simp]
theorem intervalBMOENorm_neg (t₀ t₁ : ℝ) (f : ℝ → X) :
    intervalBMOENorm t₀ t₁ (-f) = intervalBMOENorm t₀ t₁ f := by
  simpa using intervalBMOENorm_const_smul t₀ t₁ (-1) f

/-- Negation invariance of `intervalBMOSeminorm`. -/
@[simp]
theorem intervalBMOSeminorm_neg (t₀ t₁ : ℝ) (f : ℝ → X) :
    intervalBMOSeminorm t₀ t₁ (-f) = intervalBMOSeminorm t₀ t₁ f := by
  rw [intervalBMOSeminorm_def, intervalBMOENorm_neg, ← intervalBMOSeminorm_def]

/-- `MemIntervalBMO` is closed under negation. -/
theorem MemIntervalBMO.neg {t₀ t₁ : ℝ} {f : ℝ → X} (hf : MemIntervalBMO t₀ t₁ f) :
    MemIntervalBMO t₀ t₁ (-f) := by
  simpa using hf.const_smul (-1 : ℝ)

/-- Subadditivity of `intervalBMOENorm` for almost-everywhere strongly measurable functions on
$(t_0, t_1)$. -/
theorem intervalBMOENorm_add_le {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo t₀ t₁)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo t₀ t₁))) :
    intervalBMOENorm t₀ t₁ (f + g) ≤ intervalBMOENorm t₀ t₁ f + intervalBMOENorm t₀ t₁ g := by
  rw [intervalBMOENorm_le_iff]; intro a b ha hab hb
  have hf' : AEStronglyMeasurable f (volume.restrict (Icc a b)) := by
    rw [restrict_Icc_eq_restrict_Ioo_of_subinterval ha hb]; exact hf.restrict
  have hg' : AEStronglyMeasurable g (volume.restrict (Icc a b)) := by
    rw [restrict_Icc_eq_restrict_Ioo_of_subinterval ha hb]; exact hg.restrict
  exact (TauCeti.setLAverage_enorm_add_sub_le hf' hg').trans
    (add_le_add (setLAverage_Icc_le_intervalBMOENorm ha hab hb f)
      (setLAverage_Icc_le_intervalBMOENorm ha hab hb g))

/-- `MemIntervalBMO` is closed under addition. -/
theorem MemIntervalBMO.add {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (hg : MemIntervalBMO t₀ t₁ g) : MemIntervalBMO t₀ t₁ (f + g) :=
  ⟨locallyMemLpOn_one_iff_locallyIntegrableOn_Ioo.mp
      ((locallyMemLpOn_one_iff_locallyIntegrableOn_Ioo.mpr hf.1).add
        (locallyMemLpOn_one_iff_locallyIntegrableOn_Ioo.mpr hg.1)),
    (intervalBMOENorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩

/-- `MemIntervalBMO` is closed under subtraction. -/
theorem MemIntervalBMO.sub {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (hg : MemIntervalBMO t₀ t₁ g) : MemIntervalBMO t₀ t₁ (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Subadditivity of `intervalBMOSeminorm` on $BMO(t_0, t_1; X)$. -/
theorem intervalBMOSeminorm_add_le {t₀ t₁ : ℝ} {f g : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (hg : MemIntervalBMO t₀ t₁ g) :
    intervalBMOSeminorm t₀ t₁ (f + g) ≤
      intervalBMOSeminorm t₀ t₁ f + intervalBMOSeminorm t₀ t₁ g := by
  rw [intervalBMOSeminorm_def, intervalBMOSeminorm_def, intervalBMOSeminorm_def,
    ← ENNReal.toReal_add hf.intervalBMOENorm_ne_top hg.intervalBMOENorm_ne_top]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.intervalBMOENorm_ne_top, hg.intervalBMOENorm_ne_top⟩)
    (intervalBMOENorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable)

/-- Every constant function in a Banach space has vanishing extended-nonnegative interval BMO
seminorm. -/
@[simp]
theorem intervalBMOENorm_const [CompleteSpace X] (t₀ t₁ : ℝ) (x : X) :
    intervalBMOENorm t₀ t₁ (fun _ ↦ x) = 0 := by
  refine nonpos_iff_eq_zero.mp (intervalBMOENorm_le_iff.mpr fun a b _ hab _ ↦ ?_)
  rw [← intervalAvg_eq_setAverage hab (fun _ ↦ x), intervalAvg_const hab x]; simp

/-- Every constant function in a Banach space has vanishing real interval BMO seminorm:
$[x]_{BMO(t_0, t_1; X)} = 0$. -/
@[simp]
theorem intervalBMOSeminorm_const [CompleteSpace X] (t₀ t₁ : ℝ) (x : X) :
    intervalBMOSeminorm t₀ t₁ (fun _ ↦ x) = 0 := by
  simp [intervalBMOSeminorm_def]

/-- Every constant function in a Banach space belongs to $BMO(t_0, t_1; X)$. -/
theorem memIntervalBMO_const [CompleteSpace X] (t₀ t₁ : ℝ) (x : X) :
    MemIntervalBMO t₀ t₁ (fun _ ↦ x) :=
  ⟨(locallyIntegrable_const x).locallyIntegrableOn _, by simp⟩

/-- When $X$ is a nontrivial Banach space and $t_0 < t_1$, there exists a nonzero element in
$BMO(t_0, t_1; X)$ with vanishing BMO seminorm, witnessing that $[\cdot]_{BMO}$ is not a norm. -/
theorem exists_ne_zero_intervalBMOSeminorm_eq_zero [CompleteSpace X] [Nontrivial X]
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ∃ f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X,
      f ≠ 0 ∧ MemIntervalBMO t₀ t₁ (⇑f) ∧ intervalBMOSeminorm t₀ t₁ (⇑f) = 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X := AEEqFun.mk (fun _ ↦ x) aestronglyMeasurable_const
  refine ⟨f, fun hf0 ↦ ?_, (memIntervalBMO_const t₀ t₁ x).congr_ae (AEEqFun.coeFn_mk _ _).symm, ?_⟩
  · have hae : (fun _ : ℝ ↦ x) =ᵐ[volume.restrict (Ioo t₀ t₁)] (0 : ℝ → X) :=
      (AEEqFun.coeFn_mk (fun _ ↦ x) _).symm.trans (hf0 ▸ AEEqFun.coeFn_zero)
    have hpos : volume (Ioo t₀ t₁) ≠ 0 := by
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)).ne'
    have : NeBot (ae (volume.restrict (Ioo t₀ t₁))) :=
      ae_neBot.mpr (by simpa [Measure.restrict_eq_zero] using hpos)
    obtain ⟨_, hs⟩ := hae.exists; exact hx hs
  · rw [intervalBMOSeminorm_congr_ae (AEEqFun.coeFn_mk _ _), intervalBMOSeminorm_const]

/-- Dyadic compact-subinterval exhaustion
$K_n = [t_0 + (t_1 - t_0)/2^{n + 3},\, t_1 - (t_1 - t_0)/2^{n + 3}]$ of $(t_0, t_1)$. -/
noncomputable def intervalExhaustion (t₀ t₁ : ℝ) (n : ℕ) : Set ℝ :=
  Icc (t₀ + (t₁ - t₀) / 2 ^ (n + 3)) (t₁ - (t₁ - t₀) / 2 ^ (n + 3))

/-- Definitional unfolding of `intervalExhaustion`. -/
lemma intervalExhaustion_def (t₀ t₁ : ℝ) (n : ℕ) :
    intervalExhaustion t₀ t₁ n =
      Icc (t₀ + (t₁ - t₀) / 2 ^ (n + 3)) (t₁ - (t₁ - t₀) / 2 ^ (n + 3)) := by
  rfl

/-- Every stage `intervalExhaustion t₀ t₁ n` is a measurable compact interval. -/
theorem measurableSet_intervalExhaustion (t₀ t₁ : ℝ) (n : ℕ) :
    MeasurableSet (intervalExhaustion t₀ t₁ n) :=
  measurableSet_Icc

/-- Endpoint ordering, minimum half-length, and volume upper bound for `intervalExhaustion t₀ t₁ n`
when $t_0 < t_1$. -/
theorem intervalExhaustion_bounds {t₀ t₁ : ℝ} (ht : t₀ < t₁) (n : ℕ) :
    t₀ < t₀ + (t₁ - t₀) / 2 ^ (n + 3) ∧
      t₀ + (t₁ - t₀) / 2 ^ (n + 3) < t₁ - (t₁ - t₀) / 2 ^ (n + 3) ∧
      t₁ - (t₁ - t₀) / 2 ^ (n + 3) < t₁ ∧
      (t₁ - t₀) / 2 ≤ (t₁ - t₀) - 2 * ((t₁ - t₀) / 2 ^ (n + 3)) ∧
      volume (intervalExhaustion t₀ t₁ n) ≤ ENNReal.ofReal (t₁ - t₀) := by
  have hd : 0 < t₁ - t₀ := sub_pos.mpr ht
  have hpow8 : (8 : ℝ) ≤ 2 ^ (n + 3) :=
    (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le (pow_le_pow_right₀ one_le_two (by omega))
  have hstep_le : (t₁ - t₀) / 2 ^ (n + 3) ≤ (t₁ - t₀) / 8 :=
    div_le_div_of_nonneg_left hd.le (by norm_num) hpow8
  have hstep_pos : 0 < (t₁ - t₀) / 2 ^ (n + 3) := by positivity
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by rw [intervalExhaustion_def, Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩

/-- Monotonicity of the compact-subinterval exhaustion `intervalExhaustion t₀ t₁` for
$t_0 < t_1$. -/
theorem intervalExhaustion_mono {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    Monotone (intervalExhaustion t₀ t₁) := fun m n hmn s hs ↦ by
  rw [intervalExhaustion_def] at hs ⊢
  have hdiv : (t₁ - t₀) / 2 ^ (n + 3) ≤ (t₁ - t₀) / 2 ^ (m + 3) :=
    div_le_div_of_nonneg_left (sub_pos.mpr ht).le (by positivity)
      (pow_le_pow_right₀ one_le_two (Nat.add_le_add_right hmn 3))
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The union of `intervalExhaustion t₀ t₁ n` over $n \in \mathbb{N}$ equals $(t_0, t_1)$ whenever
$t_0 < t_1$. -/
theorem iUnion_intervalExhaustion {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ⋃ n : ℕ, intervalExhaustion t₀ t₁ n = Ioo t₀ t₁ := by
  ext s; simp only [mem_iUnion, intervalExhaustion_def, mem_Icc, mem_Ioo]
  refine ⟨fun ⟨n, h1, h2⟩ ↦ ?_, fun ⟨hs1, hs2⟩ ↦ ?_⟩
  · have hpos : 0 < (t₁ - t₀) / 2 ^ (n + 3) := div_pos (sub_pos.mpr ht) (by positivity)
    exact ⟨by linarith, by linarith⟩
  · let δ := min (s - t₀) (t₁ - s); have hδ : 0 < δ := lt_min (sub_pos.mpr hs1) (sub_pos.mpr hs2)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((t₁ - t₀) / δ) one_lt_two
    have hlt : (t₁ - t₀) / 2 ^ (n + 3) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : t₁ - t₀ < δ * 2 ^ n := by rwa [div_lt_iff₀ hδ, mul_comm] at hn
      nlinarith [pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (by omega : n ≤ n + 3)]
    exact ⟨n, by linarith [min_le_left (s - t₀) (t₁ - s)],
      by linarith [min_le_right (s - t₀) (t₁ - s)]⟩

/-- Monotone-convergence exhaustion formula for the lower Lebesgue integral over $(t_0, t_1)$ along
`intervalExhaustion t₀ t₁`. -/
theorem lintegral_Ioo_eq_iSup_intervalExhaustion {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (Ioo t₀ t₁))) :
    ∫⁻ s in Ioo t₀ t₁, g s = ⨆ n : ℕ, ∫⁻ s in intervalExhaustion t₀ t₁ n, g s := by
  have hsub (n : ℕ) : intervalExhaustion t₀ t₁ n ⊆ Ioo t₀ t₁ := by
    rw [← iUnion_intervalExhaustion ht]; exact subset_iUnion _ n
  have hmono (s : ℝ) : Monotone fun n ↦ (intervalExhaustion t₀ t₁ n).indicator g s :=
    fun m n hmn ↦ Set.indicator_le_indicator_of_subset (intervalExhaustion_mono ht hmn)
      (fun _ ↦ zero_le) s
  refine (lintegral_congr_ae (g := fun s ↦ ⨆ n : ℕ,
      (intervalExhaustion t₀ t₁ n).indicator g s) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [← iUnion_intervalExhaustion ht] at hs; obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hs
    exact le_antisymm (le_iSup_of_le n₀ (by simp [hn₀]))
      (iSup_le fun n ↦ by by_cases h : s ∈ intervalExhaustion t₀ t₁ n <;> simp [h])
  · rw [lintegral_iSup' (fun n ↦ hg.indicator (measurableSet_intervalExhaustion t₀ t₁ n))
      (Eventually.of_forall hmono)]
    exact iSup_congr fun n ↦ by
      rw [lintegral_indicator (measurableSet_intervalExhaustion t₀ t₁ n),
        Measure.restrict_restrict (measurableSet_intervalExhaustion t₀ t₁ n),
        inter_eq_self_of_subset_left (hsub n)]

/-- Every function in $BMO(t_0, t_1; X)$ on a bounded interval $(t_0, t_1)$ is automatically
globally Bochner integrable on $(t_0, t_1)$. -/
theorem MemIntervalBMO.integrableOn {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) : IntegrableOn f (Ioo t₀ t₁) := by
  rcases le_or_gt t₁ t₀ with ht | ht
  · rw [Ioo_eq_empty ht.not_gt]; exact integrableOn_empty
  refine ⟨hf.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  let d := t₁ - t₀; have hd : 0 < d := sub_pos.mpr ht
  let I₀ := Icc (t₀ + d / 4) (t₁ - d / 4)
  let c₀ : X := ⨍ u in I₀, f u; let M : ℝ≥0∞ := intervalBMOENorm t₀ t₁ f
  rw [lintegral_Ioo_eq_iSup_intervalExhaustion ht hf.aestronglyMeasurable.eNorm]
  refine (iSup_le fun n ↦ ?_).trans_lt (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := d))
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num : (3 : ℝ≥0∞) < ⊤) hf.2,
      eNorm_lt_top (x := c₀)⟩))
  obtain ⟨haₙ, habₙ, hbₙ, _, hvol_Kn⟩ := intervalExhaustion_bounds ht n
  rw [intervalExhaustion_def] at hvol_Kn ⊢
  let Kₙ := Icc (t₀ + d / 2 ^ (n + 3)) (t₁ - d / 2 ^ (n + 3)); let cₙ : X := ⨍ u in Kₙ, f u
  have hosc_Kn : ∫⁻ s in Kₙ, ‖f s - cₙ‖ₑ ≤ ENNReal.ofReal d * M := by
    rw [← measure_mul_setLAverage _ measure_Icc_lt_top.ne]
    exact mul_le_mul' hvol_Kn (setLAverage_Icc_le_intervalBMOENorm haₙ habₙ hbₙ f)
  have hcₙ_le : ‖cₙ‖ₑ ≤ 2 * M + ‖c₀‖ₑ := by
    by_cases hX : CompleteSpace X
    · have hI₀_Kn : I₀ ⊆ Kₙ := by
        have h0 : I₀ ⊆ intervalExhaustion t₀ t₁ 0 := fun s hs ↦ by
          rw [intervalExhaustion_def]
          exact ⟨by dsimp [I₀, d] at hs; linarith [hs.1], by dsimp [I₀, d] at hs; linarith [hs.2]⟩
        simpa only [intervalExhaustion_def] using
          h0.trans (intervalExhaustion_mono ht (Nat.zero_le n))
      have hvol_I₀ : volume I₀ = ENNReal.ofReal (d / 2) := by
        rw [Real.volume_Icc, show (t₁ - d / 4) - (t₀ + d / 4) = d / 2 by dsimp [d]; ring]
      have hI₀_ne0 : volume I₀ ≠ 0 := by
        rw [hvol_I₀]; exact (ENNReal.ofReal_pos.mpr (half_pos hd)).ne'
      have hratio : volume Kₙ / volume I₀ ≤ 2 :=
        ENNReal.div_le_of_le_mul (hvol_Kn.trans_eq (by
          rw [hvol_I₀, show t₁ - t₀ = 2 * (d / 2) by dsimp [d]; ring,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm]))
      have hdiff_c : ‖c₀ - cₙ‖ₑ ≤ 2 * M :=
        (TauCeti.enorm_setAverage_sub_le_of_subset hI₀_Kn hI₀_ne0 measure_Icc_lt_top.ne
          (integrableOn_Icc_of_locallyIntegrableOn hf.1 (by dsimp [d]; linarith)
            (by dsimp [d]; linarith)).aestronglyMeasurable cₙ).trans
          (mul_le_mul' hratio (setLAverage_Icc_le_intervalBMOENorm haₙ habₙ hbₙ f))
      calc ‖cₙ‖ₑ = ‖c₀ - (c₀ - cₙ)‖ₑ := by rw [sub_sub_cancel]
        _ ≤ ‖c₀‖ₑ + ‖c₀ - cₙ‖ₑ := eNorm_sub_le
        _ ≤ ‖c₀‖ₑ + 2 * M := add_le_add le_rfl hdiff_c
        _ = 2 * M + ‖c₀‖ₑ := add_comm _ _
    · simp [cₙ, setAverage_eq, integral_of_not_completeSpace hX]
  calc ∫⁻ s in Kₙ, ‖f s‖ₑ
      ≤ ∫⁻ s in Kₙ, (‖f s - cₙ‖ₑ + ‖cₙ‖ₑ) :=
        lintegral_mono fun s ↦ by simpa [sub_add_cancel] using eNorm_add_le (f s - cₙ) cₙ
    _ = (∫⁻ s in Kₙ, ‖f s - cₙ‖ₑ) + ‖cₙ‖ₑ * volume Kₙ := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal d * M + (2 * M + ‖c₀‖ₑ) * ENNReal.ofReal d :=
        add_le_add hosc_Kn (mul_le_mul' hcₙ_le hvol_Kn)
    _ = ENNReal.ofReal d * ((3 : ℝ≥0∞) * M + ‖c₀‖ₑ) := by ring

variable (X) in
/-- The interval BMO $\mathbb{R}$-submodule $BMO(t_0, t_1; X)$ inside the ambient space
$\mathbb{R} \to_{\mathrm{volume}|_{(t_0, t_1)}} X$. -/
noncomputable def intervalBMOSubmodule (t₀ t₁ : ℝ) :
    Submodule ℝ (ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) where
  carrier := {f | MemIntervalBMO t₀ t₁ (⇑f)}
  zero_mem' := (memIntervalBMO_zero t₀ t₁).congr_ae AEEqFun.coeFn_zero.symm
  add_mem' {f g} hf hg := (hf.add hg).congr_ae (AEEqFun.coeFn_add f g).symm
  smul_mem' c {f} hf := (hf.const_smul c).congr_ae (AEEqFun.coeFn_smul c f).symm

/-- Membership equivalence for `intervalBMOSubmodule`. -/
@[simp, grind =]
theorem mem_intervalBMOSubmodule_iff {t₀ t₁ : ℝ}
    {f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X} :
    f ∈ intervalBMOSubmodule X t₀ t₁ ↔ MemIntervalBMO t₀ t₁ (⇑f) := by
  rfl

variable (X) in
/-- On any bounded interval $(t_0, t_1)$, $BMO(t_0, t_1; X)$ is contained in $L^1(t_0, t_1; X)$. -/
theorem intervalBMOSubmodule_le_lpSubmodule_one (t₀ t₁ : ℝ) :
    intervalBMOSubmodule X t₀ t₁ ≤ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) :=
  fun _ hf ↦ Lp.mem_Lp_iff_memLp.mpr <| memLp_one_iff_integrable.mpr
    (mem_intervalBMOSubmodule_iff.mp hf).integrableOn

variable (X) in
/-- Intersecting $BMO(t_0, t_1; X)$ with $L^1(t_0, t_1; X)$ leaves $BMO(t_0, t_1; X)$ unchanged:
$BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) = BMO(t_0, t_1; X)$. -/
theorem intervalBMOSubmodule_inf_lpSubmodule_one_eq (t₀ t₁ : ℝ) :
    intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) =
      intervalBMOSubmodule X t₀ t₁ :=
  inf_eq_left.mpr (intervalBMOSubmodule_le_lpSubmodule_one X t₀ t₁)

end IntervalBMO

/-! ### Essential-supremum inclusion and affine-rescaling invariance -/

section LInftyAndAffine

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For every $f : \mathbb{R} \to X$, $[f]_{BMO(t_0, t_1; X)} \le 2 \|f\|_{L^\infty(t_0, t_1; X)}$
in `ℝ≥0∞`. -/
theorem intervalBMOENorm_le_two_mul_eLpNorm_top (t₀ t₁ : ℝ) (f : ℝ → X) :
    intervalBMOENorm t₀ t₁ f ≤ 2 * eLpNorm f ⊤ (volume.restrict (Ioo t₀ t₁)) := by
  rw [intervalBMOENorm_le_iff]; intro a b ha _ hb
  have hae : ∀ᵐ s ∂volume.restrict (Icc a b),
      ‖f s‖ₑ ≤ eLpNorm f ⊤ (volume.restrict (Ioo t₀ t₁)) := by
    rw [restrict_Icc_eq_restrict_Ioo_of_subinterval ha hb]
    exact ae_restrict_of_ae
      (ae_le_eLpNormEssSup.mono fun _ hs ↦ hs.trans eLpNormEssSup_le_eLpNorm_top)
  have havg : ‖⨍ u in Icc a b, f u‖ₑ ≤ eLpNorm f ⊤ (volume.restrict (Ioo t₀ t₁)) :=
    (TauCeti.enorm_setAverage_le_setLAverage _ _ _).trans
      ((laverage_le_essSup _).trans (essSup_le_of_ae_le _ hae))
  refine (laverage_le_essSup _).trans (essSup_le_of_ae_le _ (hae.mono fun s hs ↦ ?_))
  rw [two_mul]; exact eNorm_sub_le.trans (add_le_add hs havg)

/-- Every $L^\infty(t_0, t_1; X)$ function belongs to $BMO(t_0, t_1; X)$. -/
theorem memIntervalBMO_of_memLp_top {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemLp f ⊤ (volume.restrict (Ioo t₀ t₁))) : MemIntervalBMO t₀ t₁ f :=
  ⟨locallyMemLpOn_one_iff_locallyIntegrableOn_Ioo.mp
      ((locallyMemLpOn_of_memLp hf).mono_exponent le_top),
    (intervalBMOENorm_le_two_mul_eLpNorm_top t₀ t₁ f).trans_lt
      (ENNReal.mul_lt_top (by simp) (memLp_iff.mp hf))⟩

/-- For every $f \in L^\infty(t_0, t_1; X)$,
$[f]_{BMO(t_0, t_1; X)} \le 2 \|f\|_{L^\infty(t_0, t_1; X)}$. -/
theorem intervalBMOSeminorm_le_two_mul_norm_lp_top (t₀ t₁ : ℝ)
    (f : Lp X ⊤ (volume.restrict (Ioo t₀ t₁))) :
    intervalBMOSeminorm t₀ t₁ (⇑f) ≤ 2 * ‖f‖ := by
  have hf : MemLp (⇑f) ⊤ (volume.restrict (Ioo t₀ t₁)) := Lp.mem_Lp_iff_memLp.mp f.2
  rw [intervalBMOSeminorm_def, Lp.norm_def, ← ENNReal.toReal_ofNat 2, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (memLp_iff.mp hf).ne)
    (intervalBMOENorm_le_two_mul_eLpNorm_top t₀ t₁ (⇑f))

variable (X) in
/-- $L^\infty(t_0, t_1; X)$ is contained in $BMO(t_0, t_1; X)$. -/
theorem lpSubmodule_top_le_intervalBMOSubmodule (t₀ t₁ : ℝ) :
    Lp.LpSubmodule ℝ X ⊤ (volume.restrict (Ioo t₀ t₁)) ≤ intervalBMOSubmodule X t₀ t₁ :=
  fun _ hf ↦ memIntervalBMO_of_memLp_top (Lp.mem_Lp_iff_memLp.mp hf)

/-- Affine-rescaling invariance of `intervalBMOENorm` from $(0, 1)$ to $(t_0, t_1)$. -/
theorem intervalBMOENorm_comp_affine {t₀ t₁ : ℝ} (ht : t₀ < t₁) (g : ℝ → X) :
    intervalBMOENorm t₀ t₁ (fun t ↦ g ((t - t₀) / (t₁ - t₀))) = intervalBMOENorm 0 1 g := by
  have hd : 0 < t₁ - t₀ := sub_pos.mpr ht
  let e : ℝ ≃ᵐ ℝ :=
    ((Homeomorph.mulLeft₀ (t₁ - t₀) hd.ne').trans (Homeomorph.addLeft t₀)).toMeasurableEquiv
  have he_apply (u : ℝ) : e u = t₀ + (t₁ - t₀) * u := rfl
  have he_map : (volume : Measure ℝ).map e = ENNReal.ofReal (t₁ - t₀)⁻¹ • volume := by
    rw [show ⇑e = (t₀ + ·) ∘ ((t₁ - t₀) * ·) from funext he_apply,
      ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
      Real.map_volume_mul_left hd.ne', Measure.map_smul, map_add_left_eq_self,
      abs_of_pos (inv_pos.mpr hd)]
    exact (measurable_const_add _).aemeasurable
  have ha0 : ENNReal.ofReal (t₁ - t₀)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hd)).ne'
  have hpre (a' b' : ℝ) : e ⁻¹' Icc (e a') (e b') = Icc a' b' := by
    ext u; simp only [mem_preimage, mem_Icc, he_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  let f : ℝ → X := fun t ↦ g ((t - t₀) / (t₁ - t₀))
  have hfe : f ∘ e = g := by
    ext u; simp [Function.comp_apply, f, he_apply, mul_div_cancel_left₀ u hd.ne']
  have hosc (a' b' : ℝ) : ⨍⁻ u in Icc a' b', ‖g u - ⨍ z in Icc a' b', g z‖ₑ =
      ⨍⁻ t in Icc (e a') (e b'), ‖f t - ⨍ z in Icc (e a') (e b'), f z‖ₑ := by
    rw [← hfe, ← hpre a' b']
    exact TauCeti.setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul
      he_map ha0 ENNReal.ofReal_ne_top f (Icc (e a') (e b'))
  refine le_antisymm (intervalBMOENorm_le_iff.mpr fun a b ha hab hb ↦ ?_)
    (intervalBMOENorm_le_iff.mpr fun a' b' ha' hab' hb' ↦ ?_)
  · let a' := (a - t₀) / (t₁ - t₀); let b' := (b - t₀) / (t₁ - t₀)
    have hea : e a' = a := by dsimp [a']; rw [he_apply, mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    have heb : e b' = b := by dsimp [b']; rw [he_apply, mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    rw [← hea, ← heb, ← hosc a' b']
    exact setLAverage_Icc_le_intervalBMOENorm (div_pos (sub_pos.mpr ha) hd)
      ((div_lt_div_iff_of_pos_right hd).mpr (by linarith)) ((div_lt_one hd).mpr (by linarith)) g
  · rw [hosc a' b']
    exact setLAverage_Icc_le_intervalBMOENorm (by rw [he_apply]; nlinarith)
      (by rw [he_apply, he_apply]; nlinarith) (by rw [he_apply]; nlinarith) f

/-- Affine-rescaling invariance of `intervalBMOSeminorm` from $(0, 1)$ to $(t_0, t_1)$. -/
theorem intervalBMOSeminorm_comp_affine {t₀ t₁ : ℝ} (ht : t₀ < t₁) (g : ℝ → X) :
    intervalBMOSeminorm t₀ t₁ (fun t ↦ g ((t - t₀) / (t₁ - t₀))) = intervalBMOSeminorm 0 1 g := by
  rw [intervalBMOSeminorm_def, intervalBMOENorm_comp_affine ht g, ← intervalBMOSeminorm_def]

end LInftyAndAffine

end Papers.arxiv_2408_10180
