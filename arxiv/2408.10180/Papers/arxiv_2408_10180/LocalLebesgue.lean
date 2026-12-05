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

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Local Bochner–Lebesgue Spaces and Intersection Submodules on Bounded Intervals

Develops the local Bochner–Lebesgue membership predicate $L^p_{\mathrm{loc}}(s; X)$ over compact
subsets and embeds $L^p_{\mathrm{loc}}(t_0, t_1; X)$, $\bigcap_{r \ge 1} L^r(t_0, t_1; X)$, and
$\bigcap_{r \ge 1} L^r_{\mathrm{loc}}(t_0, t_1; X)$ as canonical $\mathbb{R}$-submodules of the
ambient almost-everywhere equivalence-class space
$\mathbb{R} \to_{\mu} X$ for $\mu = \mathrm{volume}|_{(t_0, t_1)}$.

## Main declarations

- `Papers.«arxiv-2408.10180».LocallyMemLpOn`: membership in $L^p(K; X)$ on every compact subset
  $K \subseteq s$.
- `Papers.«arxiv-2408.10180».locallyMemLpOn_one_iff_locallyIntegrableOn`: on any locally closed
  subset of a locally compact space, $L^1_{\mathrm{loc}}$ over compact subsets coincides with
  `MeasureTheory.LocallyIntegrableOn`.
- `Papers.«arxiv-2408.10180».locallyMemLpSubmodule`: the $\mathbb{R}$-submodule
  $L^p_{\mathrm{loc}}(t_0, t_1; X) \le (\mathbb{R} \to_{\mu} X)$.
- `Papers.«arxiv-2408.10180».interAllLpSubmodule`: the intersection $\mathbb{R}$-submodule
  $\bigcap_{r \ge 1} L^r(t_0, t_1; X) \le (\mathbb{R} \to_{\mu} X)$.
- `Papers.«arxiv-2408.10180».interAllLocallyMemLpSubmodule`: the intersection $\mathbb{R}$-submodule
  $\bigcap_{r \ge 1} L^r_{\mathrm{loc}}(t_0, t_1; X) \le (\mathbb{R} \to_{\mu} X)$.
- `Papers.«arxiv-2408.10180».toAEEqFunIoo`: canonical projection of a function locally integrable on
  $(t_0, t_1)$ to $\mathbb{R} \to_{\mathrm{volume}|_{(t_0, t_1)}} X$.

## Source correspondence

* `main.tex` (Section 2, Definition 1, lines 92–98):
  - `Papers.«arxiv-2408.10180».LocallyMemLpOn`,
    `Papers.«arxiv-2408.10180».locallyMemLpSubmodule`,
    `Papers.«arxiv-2408.10180».locallyMemLpOn_one_iff_locallyIntegrableOn`,
    `Papers.«arxiv-2408.10180».lpSubmodule_le_locallyMemLpSubmodule`.
* `main.tex` (Section 4, Proposition 16, Theorem 17, Definition 19):
  - `Papers.«arxiv-2408.10180».interAllLpSubmodule`,
    `Papers.«arxiv-2408.10180».interAllLocallyMemLpSubmodule`,
    `Papers.«arxiv-2408.10180».interAllLpSubmodule_le_interAllLocallyMemLpSubmodule`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal Topology

section LocallyMemLpOn

variable {α X : Type*} [TopologicalSpace α] [MeasurableSpace α]
  [NormedAddCommGroup X]

/-- Membership of $f : \alpha \to X$ in the local Bochner–Lebesgue space $L^p_{\mathrm{loc}}(s; X)$:
$f$ belongs to $L^p(K, \mu|_K; X)$ for every compact subset $K \subseteq s$. -/
def LocallyMemLpOn (f : α → X) (p : ℝ≥0∞) (s : Set α)
    (μ : Measure α := by volume_tac) : Prop :=
  ∀ ⦃K : Set α⦄, K ⊆ s → IsCompact K → MemLp f p (μ.restrict K)

/-- Definitional unfolding of `LocallyMemLpOn`. -/
lemma locallyMemLpOn_def (f : α → X) (p : ℝ≥0∞) (s : Set α) (μ : Measure α) :
    LocallyMemLpOn f p s μ =
      ∀ ⦃K : Set α⦄, K ⊆ s → IsCompact K → MemLp f p (μ.restrict K) := by
  rw [LocallyMemLpOn]

/-- Compact-subset membership equivalence for `LocallyMemLpOn`. -/
@[grind =]
theorem locallyMemLpOn_iff {f : α → X} {p : ℝ≥0∞} {s : Set α} {μ : Measure α} :
    LocallyMemLpOn f p s μ ↔
      ∀ ⦃K : Set α⦄, K ⊆ s → IsCompact K → MemLp f p (μ.restrict K) := by
  rw [LocallyMemLpOn]

/-- The zero function belongs to $L^p_{\mathrm{loc}}(s; X)$ for every $p$, $s$, and $\mu$. -/
@[simp]
theorem locallyMemLpOn_zero (p : ℝ≥0∞) (s : Set α) (μ : Measure α) :
    LocallyMemLpOn (0 : α → X) p s μ :=
  fun _ _ _ ↦ MemLp.zero

/-- `LocallyMemLpOn` respects almost-everywhere equality on $\mu|_s$ when compact sets are
measurable. -/
theorem LocallyMemLpOn.congr_ae [OpensMeasurableSpace α] [T2Space α]
    {f g : α → X} {p : ℝ≥0∞} {s : Set α} {μ : Measure α}
    (hf : LocallyMemLpOn f p s μ) (hfg : f =ᵐ[μ.restrict s] g) :
    LocallyMemLpOn g p s μ := by
  intro K hKs hK
  have hK_ae : f =ᵐ[μ.restrict K] g := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hK.isClosed.measurableSet]
    rw [Filter.EventuallyEq] at hfg
    filter_upwards [ae_imp_of_ae_restrict hfg] with x hx hxK
    exact hx (hKs hxK)
  exact (hf hKs hK).ae_eq hK_ae

/-- Almost-everywhere congruence equivalence for `LocallyMemLpOn`. -/
theorem locallyMemLpOn_congr_ae [OpensMeasurableSpace α] [T2Space α]
    {f g : α → X} {p : ℝ≥0∞} {s : Set α} {μ : Measure α}
    (hfg : f =ᵐ[μ.restrict s] g) :
    LocallyMemLpOn f p s μ ↔ LocallyMemLpOn g p s μ :=
  ⟨fun h ↦ h.congr_ae hfg, fun h ↦ h.congr_ae hfg.symm⟩

/-- `LocallyMemLpOn` is closed under negation. -/
theorem LocallyMemLpOn.neg {f : α → X} {p : ℝ≥0∞} {s : Set α} {μ : Measure α}
    (hf : LocallyMemLpOn f p s μ) : LocallyMemLpOn (-f) p s μ :=
  fun _ hKs hK ↦ (hf hKs hK).neg

/-- `LocallyMemLpOn` is closed under addition. -/
theorem LocallyMemLpOn.add {f g : α → X} {p : ℝ≥0∞} {s : Set α} {μ : Measure α}
    (hf : LocallyMemLpOn f p s μ) (hg : LocallyMemLpOn g p s μ) :
    LocallyMemLpOn (f + g) p s μ :=
  fun _ hKs hK ↦ (hf hKs hK).add (hg hKs hK)

/-- `LocallyMemLpOn` is closed under subtraction. -/
theorem LocallyMemLpOn.sub {f g : α → X} {p : ℝ≥0∞} {s : Set α} {μ : Measure α}
    (hf : LocallyMemLpOn f p s μ) (hg : LocallyMemLpOn g p s μ) :
    LocallyMemLpOn (f - g) p s μ :=
  fun _ hKs hK ↦ (hf hKs hK).sub (hg hKs hK)

/-- `LocallyMemLpOn` is closed under scalar multiplication. -/
theorem LocallyMemLpOn.const_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 X] [IsBoundedSMul 𝕜 X]
    {f : α → X} {p : ℝ≥0∞} {s : Set α} {μ : Measure α}
    (hf : LocallyMemLpOn f p s μ) (c : 𝕜) : LocallyMemLpOn (c • f) p s μ :=
  fun _ hKs hK ↦ (hf hKs hK).const_smul c

/-- Every global $L^p(\mu|_s; X)$ function belongs to $L^p_{\mathrm{loc}}(s; X)$. -/
theorem locallyMemLpOn_of_memLp {f : α → X} {p : ℝ≥0∞} {s : Set α} {μ : Measure α}
    (hf : MemLp f p (μ.restrict s)) : LocallyMemLpOn f p s μ :=
  fun _ hKs _ ↦ hf.mono_measure (Measure.restrict_mono hKs le_rfl)

/-- Monotonicity of $L^p_{\mathrm{loc}}(s; X)$ in the exponent $p \le q$ on measures finite on
compact sets. -/
theorem LocallyMemLpOn.mono_exponent
    {f : α → X} {p q : ℝ≥0∞} {s : Set α} {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    (hf : LocallyMemLpOn f q s μ) (hpq : p ≤ q) : LocallyMemLpOn f p s μ := by
  intro K hKs hK
  have : Fact (μ K < ∞) := ⟨hK.measure_lt_top⟩
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  exact (hf hKs hK).mono_exponent hpq

/-- On any locally closed subset $s$ of a locally compact space, $L^1_{\mathrm{loc}}(s; X)$
coincides with `MeasureTheory.LocallyIntegrableOn`. -/
theorem locallyMemLpOn_one_iff_locallyIntegrableOn [LocallyCompactSpace α]
    {f : α → X} {s : Set α} {μ : Measure α} (hs : IsLocallyClosed s) :
    LocallyMemLpOn f 1 s μ ↔ LocallyIntegrableOn f s μ := by
  rw [locallyIntegrableOn_iff hs, locallyMemLpOn_iff]
  exact ⟨fun h K hKs hK ↦ memLp_one_iff_integrable.mp (h hKs hK),
    fun h K hKs hK ↦ memLp_one_iff_integrable.mpr (h K hKs hK)⟩

/-- For $1 \le p$, every $f \in L^p_{\mathrm{loc}}(s; X)$ on a locally closed set in a locally
compact space with locally finite measure is locally integrable on $s$. -/
theorem LocallyMemLpOn.locallyIntegrableOn [LocallyCompactSpace α]
    {f : α → X} {p : ℝ≥0∞} {s : Set α} {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    (hs : IsLocallyClosed s) (hp : 1 ≤ p) (hf : LocallyMemLpOn f p s μ) :
    LocallyIntegrableOn f s μ :=
  (locallyMemLpOn_one_iff_locallyIntegrableOn hs).mp (hf.mono_exponent hp)

end LocallyMemLpOn

section IntervalSubmodules

variable {X : Type*} [NormedAddCommGroup X]

/-- Canonical projection of a function $f : \mathbb{R} \to X$ locally integrable on $(t_0, t_1)$
to its almost-everywhere equivalence class in $\mathbb{R} \to_{\mathrm{volume}|_{(t_0, t_1)}} X$. -/
noncomputable def toAEEqFunIoo {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : LocallyIntegrableOn f (Ioo t₀ t₁)) : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X :=
  AEEqFun.mk f hf.aestronglyMeasurable

/-- Almost-everywhere representative specification for `toAEEqFunIoo`. -/
theorem coeFn_toAEEqFunIoo {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : LocallyIntegrableOn f (Ioo t₀ t₁)) :
    ⇑(toAEEqFunIoo hf) =ᵐ[volume.restrict (Ioo t₀ t₁)] f :=
  AEEqFun.coeFn_mk f hf.aestronglyMeasurable

variable [NormedSpace ℝ X]

variable (X)

/-- The $\mathbb{R}$-submodule $L^p_{\mathrm{loc}}(t_0, t_1; X)$ inside the ambient space
$\mathbb{R} \to_{\mathrm{volume}|_{(t_0, t_1)}} X$. -/
noncomputable def locallyMemLpSubmodule (p : ℝ≥0∞) (t₀ t₁ : ℝ) :
    Submodule ℝ (ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) where
  carrier := {f | LocallyMemLpOn (⇑f) p (Ioo t₀ t₁)}
  zero_mem' := by
    change LocallyMemLpOn (⇑(0 : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X)) p (Ioo t₀ t₁)
    exact (locallyMemLpOn_zero p (Ioo t₀ t₁) volume).congr_ae AEEqFun.coeFn_zero.symm
  add_mem' {f g} hf hg := by
    change LocallyMemLpOn (⇑(f + g)) p (Ioo t₀ t₁)
    exact (LocallyMemLpOn.add hf hg).congr_ae (AEEqFun.coeFn_add f g).symm
  smul_mem' c {f} hf := by
    change LocallyMemLpOn (⇑(c • f)) p (Ioo t₀ t₁)
    exact (LocallyMemLpOn.const_smul hf c).congr_ae (AEEqFun.coeFn_smul c f).symm

/-- The intersection $\mathbb{R}$-submodule $\bigcap_{r \ge 1} L^r(t_0, t_1; X)$ inside
$\mathbb{R} \to_{\mathrm{volume}|_{(t_0, t_1)}} X$. -/
noncomputable def interAllLpSubmodule (t₀ t₁ : ℝ) :
    Submodule ℝ (ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) :=
  ⨅ (r : ℝ) (_ : 1 ≤ r),
    Lp.LpSubmodule ℝ X (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))

/-- The intersection $\mathbb{R}$-submodule $\bigcap_{r \ge 1} L^r_{\mathrm{loc}}(t_0, t_1; X)$
inside $\mathbb{R} \to_{\mathrm{volume}|_{(t_0, t_1)}} X$. -/
noncomputable def interAllLocallyMemLpSubmodule (t₀ t₁ : ℝ) :
    Submodule ℝ (ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) :=
  ⨅ (r : ℝ) (_ : 1 ≤ r), locallyMemLpSubmodule X (ENNReal.ofReal r) t₀ t₁

variable {X}

@[simp, grind =]
theorem mem_locallyMemLpSubmodule_iff {p : ℝ≥0∞} {t₀ t₁ : ℝ}
    {f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X} :
    f ∈ locallyMemLpSubmodule X p t₀ t₁ ↔ LocallyMemLpOn (⇑f) p (Ioo t₀ t₁) := by
  rw [locallyMemLpSubmodule]
  rfl

@[simp, grind =]
theorem mem_interAllLpSubmodule_iff {t₀ t₁ : ℝ}
    {f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X} :
    f ∈ interAllLpSubmodule X t₀ t₁ ↔
      ∀ r : ℝ, 1 ≤ r → MemLp (⇑f) (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) := by
  rw [interAllLpSubmodule, Submodule.mem_iInf]
  refine forall_congr' fun r ↦ ?_
  rw [Submodule.mem_iInf]
  refine forall_congr' fun _ ↦ ?_
  change f ∈ Lp X (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) ↔ _
  exact Lp.mem_Lp_iff_memLp

/-- Characterization of $\bigcap_{r \ge 1} L^r(t_0, t_1; X)$ over finite extended-nonnegative
exponents $1 \le p < \infty$. -/
theorem mem_interAllLpSubmodule_iff_ennreal {t₀ t₁ : ℝ}
    {f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X} :
    f ∈ interAllLpSubmodule X t₀ t₁ ↔
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → MemLp (⇑f) p (volume.restrict (Ioo t₀ t₁)) := by
  rw [mem_interAllLpSubmodule_iff]
  refine ⟨fun h p hp₁ hpt ↦ ?_, fun h r hr ↦ ?_⟩
  · have htr : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono hpt hp₁
    simpa [ENNReal.ofReal_toReal hpt] using h p.toReal htr
  · exact h (ENNReal.ofReal r) (ENNReal.one_le_ofReal.mpr hr) ENNReal.ofReal_ne_top

@[simp, grind =]
theorem mem_interAllLocallyMemLpSubmodule_iff {t₀ t₁ : ℝ}
    {f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X} :
    f ∈ interAllLocallyMemLpSubmodule X t₀ t₁ ↔
      ∀ r : ℝ, 1 ≤ r → LocallyMemLpOn (⇑f) (ENNReal.ofReal r) (Ioo t₀ t₁) := by
  simp only [interAllLocallyMemLpSubmodule, Submodule.mem_iInf, mem_locallyMemLpSubmodule_iff]

/-- Every $L^p(t_0, t_1; X)$ function belongs to $L^p_{\mathrm{loc}}(t_0, t_1; X)$. -/
theorem lpSubmodule_le_locallyMemLpSubmodule (p : ℝ≥0∞) (t₀ t₁ : ℝ) :
    Lp.LpSubmodule ℝ X p (volume.restrict (Ioo t₀ t₁)) ≤ locallyMemLpSubmodule X p t₀ t₁ := by
  intro f hf
  rw [mem_locallyMemLpSubmodule_iff]
  have hf' : MemLp (⇑f) p (volume.restrict (Ioo t₀ t₁)) :=
    Lp.mem_Lp_iff_memLp.mp hf
  exact locallyMemLpOn_of_memLp hf'

/-- For $p \le q$ on the bounded interval $(t_0, t_1)$, $L^q(t_0, t_1; X) \le L^p(t_0, t_1; X)$. -/
theorem lpSubmodule_anti {p q : ℝ≥0∞} (t₀ t₁ : ℝ) (hpq : p ≤ q) :
    Lp.LpSubmodule ℝ X q (volume.restrict (Ioo t₀ t₁)) ≤
      Lp.LpSubmodule ℝ X p (volume.restrict (Ioo t₀ t₁)) := by
  intro f hf
  have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Ioo t₀ t₁)) := inferInstance
  change f ∈ Lp X p (volume.restrict (Ioo t₀ t₁))
  rw [Lp.mem_Lp_iff_memLp]
  exact (Lp.mem_Lp_iff_memLp.mp hf).mono_exponent hpq

/-- $L^\infty(t_0, t_1; X)$ is contained in $\bigcap_{r \ge 1} L^r(t_0, t_1; X)$. -/
theorem lpSubmodule_top_le_interAllLpSubmodule (t₀ t₁ : ℝ) :
    Lp.LpSubmodule ℝ X ⊤ (volume.restrict (Ioo t₀ t₁)) ≤ interAllLpSubmodule X t₀ t₁ := by
  rw [interAllLpSubmodule]
  exact le_iInf₂ fun r _ ↦ lpSubmodule_anti t₀ t₁ le_top

/-- $\bigcap_{r \ge 1} L^r(t_0, t_1; X)$ is contained in $L^r(t_0, t_1; X)$ for each $r \ge 1$. -/
theorem interAllLpSubmodule_le_lpSubmodule {r : ℝ} (hr : 1 ≤ r) (t₀ t₁ : ℝ) :
    interAllLpSubmodule X t₀ t₁ ≤
      Lp.LpSubmodule ℝ X (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) := by
  rw [interAllLpSubmodule]
  exact iInf₂_le r hr

/-- $\bigcap_{r \ge 1} L^r(t_0, t_1; X)$ is contained in
$\bigcap_{r \ge 1} L^r_{\mathrm{loc}}(t_0, t_1; X)$. -/
theorem interAllLpSubmodule_le_interAllLocallyMemLpSubmodule (t₀ t₁ : ℝ) :
    interAllLpSubmodule X t₀ t₁ ≤ interAllLocallyMemLpSubmodule X t₀ t₁ := by
  rw [interAllLpSubmodule, interAllLocallyMemLpSubmodule]
  exact iInf₂_mono fun r _ ↦ lpSubmodule_le_locallyMemLpSubmodule (ENNReal.ofReal r) t₀ t₁

end IntervalSubmodules

end Papers.arxiv_2408_10180
