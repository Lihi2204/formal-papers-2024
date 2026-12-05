module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.PeriodFunction
public import Papers.arxiv_2406_06722.OrbitQuadrature
public import Papers.arxiv_2406_06722.PhasePortrait
public import Papers.arxiv_2406_06722.PeakedWave

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LocalExtr

/-!
# Existence, Uniqueness, and Bifurcation Branches of Traveling Periodic Waves (Theorem 1)

Formalizes Theorem 1 (`theorem-1`), the smooth energy branch $\mathcal{E}(c)$, the small-amplitude
limit (`small-amplitude`), the uniqueness and derivative jump of the critical peaked wave
(`quadratic`, Remark 3), the upper speed threshold $c_\infty \in (c_*, \infty)$, the singular
single-lobe wave branch with $|u|^{2/3}$ cusp singularity (`2-3-singularity`, Remark 4), and the
secondary upper singular branch (Remark 2) of Spencer Locke and Dmitry E. Pelinovsky, *On smooth
and peaked traveling waves in a local model for shallow water waves* (`arXiv:2406.06722`).

## Main declarations
- `smoothWaveEnergy`, `smoothWaveEnergy_spec`, `smoothWaveEnergy_strictMono`,
  `contDiffOn_smoothWaveEnergy`, `deriv_smoothWaveEnergy_pos`: $C^1$ strictly increasing smooth wave
  energy branch $\mathcal{E}(c) \in (0, \mathcal{E}_c)$ solving $T(\mathcal{E}(c), c) = 2\pi$ on
  $(1, c_*)$.
- `smoothWave`, `smoothWave_props`, `smoothWave_unique`, `tendsto_smoothWave_supNorm_one`: unique
  smooth $2\pi$-periodic single-lobe wave family and small-amplitude limit as $c \to 1^+$.
- `peakedProfile_deriv_jump`, `peakedProfile_unique`: derivative jump $\mp \pi / 4$ at $u = 0$
  (Remark 3) and uniqueness of `peakedProfile` at $c = c_*$.
- `cInfty`, `singularWaveEnergy`, `singularWave`, `singularWave_props`,
  `remark_2_upper_singular_branch`, `remark_4_singular_wave_peak_height`: upper threshold
  $c_\infty > c_*$, singular single-lobe waves with $|u|^{2/3}$ cusp expansion, peak height
  $\eta(0) = c^2 / 2$, and the upper singular branch for $c \in (0, c_\infty)$.
- `theorem_1_existence_of_waves`: main existence and classification theorem (`theorem-1`).

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `theorem-1` (lines 272–290), `small-amplitude` (line 276), `2-3-singularity` (line 281),
    `quadratic` (line 286): `smoothWave`, `singularWave`, `peakedProfile_unique`,
    `theorem_1_existence_of_waves`.
  - Remark 2 (lines 304–307): `remark_2_upper_singular_branch`.
  - Remark 3 (lines 316–319): `peakedProfile_deriv_jump`.
  - Remark 4 (lines 321–328): `remark_4_singular_wave_peak_height`.
  - Proof of Theorem 1 (lines 590–603): `smoothWaveEnergy`, `cInfty`, `singularWaveEnergy`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral
open scoped Topology Asymptotics

/-! ### Smooth energy branch $\mathcal{E}(c)$ for $c \in (1, c_*)$ -/

private lemma strictAntiOn_Icc_of_Ioo {f : ℝ → ℝ} {a b : ℝ} (_hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Ioo a b)) :
    StrictAntiOn f (Icc a b) := by
  intro x hx y hy hxy; rw [mem_Icc] at hx hy
  set m₁ := (2 * x + y) / 3; set m₂ := (x + 2 * y) / 3
  have hm₁ : m₁ ∈ Ioo a b := by dsimp only [m₁]; exact ⟨by linarith, by linarith⟩
  have hm₂ : m₂ ∈ Ioo a b := by dsimp only [m₂]; exact ⟨by linarith, by linarith⟩
  have hmid : f m₂ < f m₁ := by
    have : m₁ < m₂ := by dsimp only [m₁, m₂]; linarith
    exact hanti hm₁ hm₂ this
  have hleft : f m₁ ≤ f x :=
    ge_of_tendsto
      ((hcont x hx).mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsGT (by linarith : x < b))
          ((Ioo_subset_Ioo_left hx.1).trans Ioo_subset_Icc_self))))
      (Filter.Eventually.mono
        (Ioo_mem_nhdsGT (by dsimp only [m₁]; linarith : x < m₁))
        fun t ht ↦ hanti.antitoneOn
          ⟨lt_of_le_of_lt hx.1 ht.1, lt_trans ht.2 hm₁.2⟩ hm₁ (le_of_lt ht.2))
  have hright : f y ≤ f m₂ :=
    le_of_tendsto ((hcont y hy).mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ioo_mem_nhdsLT (by linarith : a < y))
        ((Ioo_subset_Ioo_right hy.2).trans Ioo_subset_Icc_self))))
      (Filter.Eventually.mono
        (Ioo_mem_nhdsLT (by dsimp only [m₂]; linarith : m₂ < y))
        fun t ht ↦ hanti.antitoneOn
          hm₂ ⟨lt_trans hm₂.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩ (le_of_lt ht.1))
  linarith
private lemma Icc_eq_insert_Ioc {a b : ℝ} (hab : a ≤ b) : Icc a b = insert a (Ioc a b) := by
  ext x; simp only [mem_Icc, mem_insert_iff, mem_Ioc]; grind
private lemma halfPeriodIntegral_eq_pi_of_period {E c : ℝ} (hE : 0 < E)
    (hper : periodFunction E c = 2 * Real.pi) : halfPeriodIntegral E c = Real.pi := by
  rw [periodFunction_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hE.ne')] at hper; linarith

/-- Continuity of $\mathcal{E} \mapsto T(\mathcal{E}, c)$ on $[0, \mathcal{E}_c]$ for $c > 0$. -/
lemma periodFunction_energy_continuousOn_Icc {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun E ↦ periodFunction E c) (Icc 0 (energyCrit c)) := by
  have hEc_pos : 0 < energyCrit c := energyCrit_pos hc
  intro E hE
  rcases eq_or_lt_of_le hE.1 with rfl | hE0
  · rw [ContinuousWithinAt, Icc_eq_insert_Ioc hEc_pos.le, nhdsWithin_insert]
    refine (tendsto_pure_nhds (fun E ↦ periodFunction E c) 0).sup ?_
    rw [periodFunction_zero]
    exact (tendsto_periodFunction_zero hc).mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)
  · rcases eq_or_lt_of_le hE.2 with rfl | hEc
    · rw [ContinuousWithinAt,
        show Icc 0 (energyCrit c) = insert (energyCrit c) (Ico 0 (energyCrit c)) by
          ext x; simp; grind,
        nhdsWithin_insert]
      refine (tendsto_pure_nhds (fun E ↦ periodFunction E c) (energyCrit c)).sup ?_
      rw [periodFunction_energyCrit hc]
      exact (tendsto_periodFunction_energyCrit hc).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset
          (nhdsWithin_mono (energyCrit c) Ico_subset_Iio_self (Ioo_mem_nhdsLT hEc_pos))
          fun _ hx ↦ hx.1))
    · exact (hasDerivAt_periodFunction_energy_smooth hc ⟨hE0, hEc⟩).differentiableAt.continuousAt
        |>.continuousWithinAt

/-- Strict decrease of $\mathcal{E} \mapsto T(\mathcal{E}, c)$ on $[0, \mathcal{E}_c]$, $c > 0$. -/
lemma periodFunction_energy_strictAntiOn_Icc {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (fun E ↦ periodFunction E c) (Icc 0 (energyCrit c)) := by
  obtain ⟨ℰ_star, hℰ_star_gt, hanti, _⟩ := (lemma_4_period_properties hc).1
  exact strictAntiOn_Icc_of_Ioo (energyCrit_pos hc) (periodFunction_energy_continuousOn_Icc hc)
    (hanti.mono (Ioo_subset_Ioo_right hℰ_star_gt.le))
private lemma four_sqrt_two_mul_cStar : 4 * Real.sqrt 2 * cStar = 2 * Real.pi := by
  rw [cStar_def]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; ring

/-- Existence and uniqueness of $\mathcal{E} \in (0, \mathcal{E}_c)$ solving
$T(\mathcal{E}, c) = 2\pi$ for every $c \in (1, c_*)$. -/
theorem existsUnique_smooth_period_energy {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    ∃! E ∈ Ioo 0 (energyCrit c), periodFunction E c = 2 * Real.pi := by
  have hc0 : 0 < c := by linarith [hc.1]
  have hT0 : 2 * Real.pi < periodFunction 0 c := by
    rw [periodFunction_zero]; nlinarith [Real.pi_pos, hc.1]
  have hTc : periodFunction (energyCrit c) c < 2 * Real.pi := by
    rw [periodFunction_energyCrit hc0, ← four_sqrt_two_mul_cStar]
    exact mul_lt_mul_of_pos_left hc.2 (by positivity)
  obtain ⟨E, hE_mem, hE_eq⟩ := intermediate_value_Icc' (energyCrit_pos hc0).le
    (periodFunction_energy_continuousOn_Icc hc0) ⟨hTc.le, hT0.le⟩
  have hE_ioo : E ∈ Ioo 0 (energyCrit c) :=
    ⟨lt_of_le_of_ne hE_mem.1 fun h ↦ by rw [← h] at hE_eq; linarith,
     lt_of_le_of_ne hE_mem.2 fun h ↦ by rw [h] at hE_eq; linarith⟩
  exact ⟨E, ⟨hE_ioo, hE_eq⟩, fun E' ⟨hE'_ioo, hE'_eq⟩ ↦
    ((periodFunction_energy_strictAntiOn_Icc hc0).mono Ioo_subset_Icc_self).injOn
      hE'_ioo hE_ioo (hE'_eq.trans hE_eq.symm)⟩

/-- Smooth single-lobe wave energy branch $\mathcal{E}(c) \in (0, \mathcal{E}_c)$ solving
$T(\mathcal{E}(c), c) = 2\pi$ for $c \in (1, c_*)$. -/
@[expose] noncomputable def smoothWaveEnergy (c : ℝ) : ℝ :=
  Function.invFunOn (fun E ↦ periodFunction E c) (Ioo 0 (energyCrit c)) (2 * Real.pi)

/-- Definitional unfolding of `smoothWaveEnergy`. -/
theorem smoothWaveEnergy_def (c : ℝ) : smoothWaveEnergy c =
    Function.invFunOn (fun E ↦ periodFunction E c) (Ioo 0 (energyCrit c)) (2 * Real.pi) := rfl

/-- Specification of `smoothWaveEnergy c` for $c \in (1, c_*)$:
$\mathcal{E}(c) \in (0, \mathcal{E}_c)$ and $T(\mathcal{E}(c), c) = 2\pi$. -/
theorem smoothWaveEnergy_spec {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    smoothWaveEnergy c ∈ Ioo 0 (energyCrit c) ∧
      periodFunction (smoothWaveEnergy c) c = 2 * Real.pi := by
  obtain ⟨E, ⟨hE, hEq⟩, _⟩ := existsUnique_smooth_period_energy hc
  have himg : 2 * Real.pi ∈ (fun E' ↦ periodFunction E' c) '' Ioo 0 (energyCrit c) := ⟨E, hE, hEq⟩
  exact ⟨Function.invFunOn_mem himg, Function.invFunOn_eq himg⟩

/-- Uniqueness of `smoothWaveEnergy c` on $(0, \mathcal{E}_c)$ for $c \in (1, c_*)$. -/
theorem smoothWaveEnergy_unique {c E : ℝ} (hc : c ∈ Ioo 1 cStar)
    (hE : E ∈ Ioo 0 (energyCrit c)) (hper : periodFunction E c = 2 * Real.pi) :
    E = smoothWaveEnergy c := by
  obtain ⟨_, _, huniq⟩ := existsUnique_smooth_period_energy hc
  exact (huniq E ⟨hE, hper⟩).trans (huniq (smoothWaveEnergy c) (smoothWaveEnergy_spec hc)).symm
private lemma energyCrit_lt_of_lt {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hlt : c₁ < c₂) :
    energyCrit c₁ < energyCrit c₂ := by
  rw [energyCrit_def, energyCrit_def]; have h2 : c₁ ^ 2 < c₂ ^ 2 := by nlinarith
  nlinarith [sq_nonneg c₁, sq_nonneg c₂]

/-- Strict monotonicity of $c \mapsto \mathcal{E}(c)$ on $(1, c_*)$. -/
theorem smoothWaveEnergy_strictMono : StrictMonoOn smoothWaveEnergy (Ioo 1 cStar) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have h1 := smoothWaveEnergy_spec hc₁; have h2 := smoothWaveEnergy_spec hc₂
  by_contra hle; push Not at hle
  have hEc_lt := energyCrit_lt_of_lt (by linarith [hc₁.1]) hlt
  have hspeed := periodFunction_strictMono_speed h1.1.1 (mem_Ioi.mpr (by linarith [hc₁.1]))
    (mem_Ioi.mpr (by linarith [hc₂.1])) hlt
  have henergy := ((periodFunction_energy_strictAntiOn_Icc (by linarith [hc₂.1])).mono
    Ioo_subset_Icc_self).antitoneOn h2.1 ⟨h1.1.1, h1.1.2.trans hEc_lt⟩ hle
  linarith [h1.2, h2.2]
private lemma lt_smoothWaveEnergy_of_gt {c E : ℝ} (hc : c ∈ Ioo 1 cStar)
    (hE : E ∈ Ioo 0 (energyCrit c)) (hT : 2 * Real.pi < periodFunction E c) :
    E < smoothWaveEnergy c := by
  by_contra hle; push Not at hle
  have := ((periodFunction_energy_strictAntiOn_Icc (by linarith [hc.1])).mono
    Ioo_subset_Icc_self).antitoneOn (smoothWaveEnergy_spec hc).1 hE hle
  linarith [(smoothWaveEnergy_spec hc).2]
private lemma smoothWaveEnergy_lt_of_lt {c E : ℝ} (hc : c ∈ Ioo 1 cStar)
    (hE : E ∈ Ioo 0 (energyCrit c)) (hT : periodFunction E c < 2 * Real.pi) :
    smoothWaveEnergy c < E := by
  by_contra hle; push Not at hle
  have := ((periodFunction_energy_strictAntiOn_Icc (by linarith [hc.1])).mono
    Ioo_subset_Icc_self).antitoneOn hE (smoothWaveEnergy_spec hc).1 hle
  linarith [(smoothWaveEnergy_spec hc).2]

/-- Small-amplitude energy limit $\lim_{c \to 1^+} \mathcal{E}(c) = 0$. -/
theorem tendsto_smoothWaveEnergy_one :
    Tendsto smoothWaveEnergy (nhdsWithin 1 (Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set E₀ := min (ε / 2) (energyCrit 1 / 2)
  have hE₀_pos : 0 < E₀ := lt_min (half_pos hε) (half_pos (energyCrit_pos zero_lt_one))
  have hE₀_lt_Ec1 : E₀ < energyCrit 1 :=
    (min_le_right _ _).trans_lt (half_lt_self (energyCrit_pos zero_lt_one))
  have hT_lt : periodFunction E₀ 1 < 2 * Real.pi := by
    have h := periodFunction_energy_strictAntiOn_Icc zero_lt_one
      ⟨le_rfl, (energyCrit_pos zero_lt_one).le⟩ ⟨hE₀_pos.le, hE₀_lt_Ec1.le⟩ hE₀_pos
    dsimp only at h; rwa [periodFunction_zero, mul_one] at h
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp
    ((hasDerivAt_periodFunction_speed_smooth zero_lt_one ⟨hE₀_pos, hE₀_lt_Ec1⟩).differentiableAt
      |>.continuousAt) (2 * Real.pi - periodFunction E₀ 1) (by linarith)
  refine ⟨min (cStar - 1) δ₁, lt_min (by linarith [one_lt_cStar]) hδ₁, fun s hs_ioi hs_dist ↦ ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_ioi)] at hs_dist
  have hs_mem : s ∈ Ioo 1 cStar := ⟨hs_ioi, by linarith [min_le_left (cStar - 1) δ₁]⟩
  have hT_s : periodFunction E₀ s < 2 * Real.pi := by
    have h := hb₁ (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_ioi)]
                      exact hs_dist.trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at h; linarith
  have hEs_lt := smoothWaveEnergy_lt_of_lt hs_mem
    ⟨hE₀_pos, hE₀_lt_Ec1.trans (energyCrit_lt_of_lt zero_lt_one hs_ioi)⟩ hT_s
  rw [Real.dist_eq, sub_zero, abs_of_pos (smoothWaveEnergy_spec hs_mem).1.1]
  exact hEs_lt.trans_le ((min_le_left _ _).trans (by linarith))

private lemma continuous_energyCrit : Continuous energyCrit := by
  have : energyCrit = fun c : ℝ ↦ c ^ 4 / 8 := funext energyCrit_def
  rw [this]; fun_prop

/-- Critical-speed energy limit $\lim_{c \to c_*^-} \mathcal{E}(c) = \mathcal{E}_{c_*}$. -/
theorem tendsto_smoothWaveEnergy_cStar :
    Tendsto smoothWaveEnergy (nhdsWithin cStar (Iio cStar)) (nhds (energyCrit cStar)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  have hEc_pos : 0 < energyCrit cStar := energyCrit_pos cStar_pos
  set E₀ := max (energyCrit cStar - ε / 2) (energyCrit cStar / 2)
  have hE₀_pos : 0 < E₀ := (half_pos hEc_pos).trans_le (le_max_right _ _)
  have hE₀_lt : E₀ < energyCrit cStar := max_lt (by linarith) (half_lt_self hEc_pos)
  have hT_gt : 2 * Real.pi < periodFunction E₀ cStar := by
    have h := periodFunction_energy_strictAntiOn_Icc cStar_pos
      ⟨hE₀_pos.le, hE₀_lt.le⟩ ⟨hEc_pos.le, le_rfl⟩ hE₀_lt
    dsimp only at h; rwa [periodFunction_energyCrit cStar_pos, four_sqrt_two_mul_cStar] at h
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp
    ((hasDerivAt_periodFunction_speed_smooth cStar_pos ⟨hE₀_pos, hE₀_lt⟩).differentiableAt
      |>.continuousAt) (periodFunction E₀ cStar - 2 * Real.pi) (by linarith)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp
    continuous_energyCrit.continuousAt (energyCrit cStar - E₀) (by linarith)
  refine ⟨min (min (cStar - 1) δ₁) δ₂,
    lt_min (lt_min (by linarith [one_lt_cStar]) hδ₁) hδ₂, fun s hs_iio hs_dist ↦ ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_iio)] at hs_dist
  have hs_mem : s ∈ Ioo 1 cStar :=
    ⟨by linarith [min_le_left (cStar - 1) δ₁, min_le_left (min (cStar - 1) δ₁) δ₂], hs_iio⟩
  have hT_s : 2 * Real.pi < periodFunction E₀ s := by
    have h := hb₁ (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_iio)]
                      exact hs_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq, abs_lt] at h; linarith
  have hE₀_lt_Ecs : E₀ < energyCrit s := by
    have h := hb₂ (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_iio)]
                      exact hs_dist.trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at h; linarith
  have hE₀_lt_Es := lt_smoothWaveEnergy_of_gt hs_mem ⟨hE₀_pos, hE₀_lt_Ecs⟩ hT_s
  have hEs_lt_Ec : smoothWaveEnergy s < energyCrit cStar :=
    (smoothWaveEnergy_spec hs_mem).1.2.trans (energyCrit_lt_of_lt (by linarith [hs_mem.1]) hs_iio)
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hEs_lt_Ec)]
  have : energyCrit cStar - ε / 2 ≤ E₀ := le_max_left _ _; linarith

/-- Continuity of $c \mapsto \mathcal{E}(c)$ on $(1, c_*)$. -/
theorem continuousOn_smoothWaveEnergy : ContinuousOn smoothWaveEnergy (Ioo 1 cStar) := by
  intro c₀ hc₀; refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]; intro ε hε
  have hc₀_pos : 0 < c₀ := by linarith [hc₀.1]
  have hspec₀ := smoothWaveEnergy_spec hc₀
  set E₀ := smoothWaveEnergy c₀; set E_lo := max (E₀ - ε / 2) (E₀ / 2)
  set E_hi := min (E₀ + ε / 2) ((E₀ + energyCrit c₀) / 2)
  have hE_lo_pos : 0 < E_lo := (half_pos hspec₀.1.1).trans_le (le_max_right _ _)
  have hE_lo_lt : E_lo < E₀ := max_lt (by linarith) (half_lt_self hspec₀.1.1)
  have hE_hi_gt : E₀ < E_hi := lt_min (by linarith) (by linarith [hspec₀.1.2])
  have hE_hi_lt : E_hi < energyCrit c₀ := (min_le_right _ _).trans_lt (by linarith [hspec₀.1.2])
  have hT_lo : 2 * Real.pi < periodFunction E_lo c₀ := by
    have h := ((periodFunction_energy_strictAntiOn_Icc hc₀_pos).mono Ioo_subset_Icc_self)
      ⟨hE_lo_pos, hE_lo_lt.trans hspec₀.1.2⟩ hspec₀.1 hE_lo_lt
    dsimp only at h; rwa [hspec₀.2] at h
  have hT_hi : periodFunction E_hi c₀ < 2 * Real.pi := by
    have h := ((periodFunction_energy_strictAntiOn_Icc hc₀_pos).mono Ioo_subset_Icc_self)
      hspec₀.1 ⟨hspec₀.1.1.trans hE_hi_gt, hE_hi_lt⟩ hE_hi_gt
    dsimp only at h; rwa [hspec₀.2] at h
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp
    ((hasDerivAt_periodFunction_speed_smooth hc₀_pos
      ⟨hE_lo_pos, hE_lo_lt.trans hspec₀.1.2⟩).differentiableAt.continuousAt)
    (periodFunction E_lo c₀ - 2 * Real.pi) (by linarith)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp
    ((hasDerivAt_periodFunction_speed_smooth hc₀_pos
      ⟨hspec₀.1.1.trans hE_hi_gt, hE_hi_lt⟩).differentiableAt.continuousAt)
    (2 * Real.pi - periodFunction E_hi c₀) (by linarith)
  obtain ⟨δ₃, hδ₃, hb₃⟩ := Metric.continuousAt_iff.mp
    continuous_energyCrit.continuousAt (energyCrit c₀ - E_hi) (by linarith)
  refine ⟨min (min (c₀ - 1) (cStar - c₀)) (min (min δ₁ δ₂) δ₃),
    lt_min (lt_min (by linarith [hc₀.1]) (by linarith [hc₀.2]))
      (lt_min (lt_min hδ₁ hδ₂) hδ₃), fun s hs_dist ↦ ?_⟩
  have hs_sub := abs_lt.mp (by rwa [Real.dist_eq] at hs_dist)
  have hs_mem : s ∈ Ioo 1 cStar :=
    ⟨by linarith [min_le_left (c₀ - 1) (cStar - c₀),
       min_le_left (min (c₀ - 1) (cStar - c₀)) (min (min δ₁ δ₂) δ₃)],
     by linarith [min_le_right (c₀ - 1) (cStar - c₀),
       min_le_left (min (c₀ - 1) (cStar - c₀)) (min (min δ₁ δ₂) δ₃)]⟩
  have h1 := hb₁ (hs_dist.trans_le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have h2 := hb₂ (hs_dist.trans_le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have h3 := hb₃ (hs_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq, abs_lt] at h1 h2 h3
  have hEs_gt := lt_smoothWaveEnergy_of_gt hs_mem
    ⟨hE_lo_pos, hE_lo_lt.trans (by linarith)⟩ (by linarith)
  have hEs_lt := smoothWaveEnergy_lt_of_lt hs_mem
    ⟨hspec₀.1.1.trans hE_hi_gt, by linarith⟩ (by linarith)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by have : E₀ - ε / 2 ≤ E_lo := le_max_left _ _; linarith,
    by have : E_hi ≤ E₀ + ε / 2 := min_le_left _ _; linarith⟩

private lemma continuousAt_smooth_period_integral {E₀ c₀ : ℝ}
    (hc₀ : 0 < c₀) (hE₀ : E₀ ∈ Ioo 0 (energyCrit c₀)) {k : ℝ → ℝ}
    (hk_cont : Continuous k) (hk_bound : ∀ θ : ℝ, |k θ| ≤ 1) :
    ContinuousAt (fun p : ℝ × ℝ ↦
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        k θ / Real.sqrt (p.2 ^ 2 - 2 * Real.sqrt (2 * p.1) * Real.sin θ)) (E₀, c₀) := by
  set E₁ := E₀ / 2; set E₂ := (E₀ + energyCrit c₀) / 2
  have hE₂_lt : E₂ < energyCrit c₀ := by dsimp only [E₂]; linarith [hE₀.2]
  have ha₂_lt : Real.sqrt (2 * E₂) < c₀ ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc₀ hE₂_lt
  set c₁ := Real.sqrt ((c₀ ^ 2 + 2 * Real.sqrt (2 * E₂)) / 2)
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (by positivity)
  have hc₁_lt : c₁ < c₀ := by rw [Real.sqrt_lt' hc₀]; nlinarith
  have hc₁_sq : c₁ ^ 2 = (c₀ ^ 2 + 2 * Real.sqrt (2 * E₂)) / 2 := Real.sq_sqrt (by positivity)
  set m_rad := c₁ ^ 2 - 2 * Real.sqrt (2 * E₂)
  have hm_pos : 0 < m_rad := by dsimp only [m_rad]; linarith
  set U : Set (ℝ × ℝ) := Ioo E₁ E₂ ×ˢ Ioo c₁ (c₀ + 1)
  have hU_mem : U ∈ 𝓝 (E₀, c₀) := by
    refine (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ?_
    simp only [mem_prod, mem_Ioo, E₁, E₂]
    exact ⟨⟨half_lt_self hE₀.1, by linarith [hE₀.2]⟩, ⟨hc₁_lt, by linarith⟩⟩
  have hrad_lb : ∀ p ∈ U, ∀ θ : ℝ, m_rad ≤ p.2 ^ 2 - 2 * Real.sqrt (2 * p.1) * Real.sin θ :=
    fun p hp θ ↦ by
      have hsq : c₁ ^ 2 ≤ p.2 ^ 2 := by nlinarith [hp.2.1, hc₁_pos]
      have ha_le : Real.sqrt (2 * p.1) ≤ Real.sqrt (2 * E₂) :=
        Real.sqrt_le_sqrt (by linarith [hp.1.2])
      dsimp only [m_rad]; nlinarith [Real.sin_le_one θ, Real.sqrt_nonneg (2 * p.1)]
  simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2)]
  refine continuousAt_of_dominated
    (F := fun (p : ℝ × ℝ) (θ : ℝ) ↦
      k θ / Real.sqrt (p.2 ^ 2 - 2 * Real.sqrt (2 * p.1) * Real.sin θ))
    (bound := fun _ ↦ 1 / Real.sqrt m_rad)
    (Filter.Eventually.of_forall fun p ↦
      (hk_cont.measurable.div (by measurability)).aestronglyMeasurable)
    ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · filter_upwards [hU_mem] with p hp; filter_upwards with θ
    have hr := hrad_lb p hp θ
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith))]
    exact (div_le_div_of_nonneg_right (hk_bound θ) (by positivity)).trans
      (one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt hr))
  · filter_upwards with θ
    have hrad0 : 0 < c₀ ^ 2 - 2 * Real.sqrt (2 * E₀) * Real.sin θ :=
      hm_pos.trans_le (hrad_lb (E₀, c₀) (mem_of_mem_nhds hU_mem) θ)
    have hinner : ContinuousAt (fun p : ℝ × ℝ ↦ 2 * p.1) (E₀, c₀) := by fun_prop
    have hrad_cont : ContinuousAt
        (fun p : ℝ × ℝ ↦ p.2 ^ 2 - 2 * Real.sqrt (2 * p.1) * Real.sin θ) (E₀, c₀) :=
      (by fun_prop : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 ^ 2) (E₀, c₀)).sub
        ((hinner.sqrt.const_mul 2).mul continuousAt_const)
    exact ContinuousAt.div (f := fun _ : ℝ × ℝ ↦ k θ)
      (g := fun p : ℝ × ℝ ↦ Real.sqrt (p.2 ^ 2 - 2 * Real.sqrt (2 * p.1) * Real.sin θ))
      continuousAt_const hrad_cont.sqrt (Real.sqrt_pos.mpr hrad0).ne'
private lemma eventually_smooth_pair {E₀ c₀ : ℝ}
    (hc₀ : 0 < c₀) (hE₀ : E₀ ∈ Ioo 0 (energyCrit c₀)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀, c₀), 0 < p.2 ∧ p.1 ∈ Ioo 0 (energyCrit p.2) :=
  Filter.mem_of_superset
    (Filter.inter_mem ((continuousAt_snd (p := (E₀, c₀))).preimage_mem_nhds (Ioi_mem_nhds hc₀))
      (Filter.inter_mem
        ((continuousAt_fst (p := (E₀, c₀))).preimage_mem_nhds (Ioi_mem_nhds hE₀.1))
        (isOpen_lt continuous_fst (continuous_energyCrit.comp continuous_snd) |>.mem_nhds hE₀.2)))
    fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩
private lemma continuousAt_periodFunction_deriv_energy_smooth {E₀ c₀ : ℝ}
    (hc₀ : 0 < c₀) (hE₀ : E₀ ∈ Ioo 0 (energyCrit c₀)) :
    ContinuousAt (fun p : ℝ × ℝ ↦ deriv (fun E ↦ periodFunction E p.2) p.1) (E₀, c₀) := by
  have hint := continuousAt_smooth_period_integral hc₀ hE₀ Real.continuous_sin Real.abs_sin_le_one
  have hinner : ContinuousAt (fun p : ℝ × ℝ ↦ 2 * p.1) (E₀, c₀) := by fun_prop
  have hfront : ContinuousAt (fun p : ℝ × ℝ ↦ -(2 / Real.sqrt (2 * p.1))) (E₀, c₀) :=
    (continuousAt_const.div hinner.sqrt
      (Real.sqrt_pos.mpr (by linarith [hE₀.1] : 0 < 2 * E₀)).ne').neg
  refine (hfront.mul hint).congr_of_eventuallyEq ?_
  filter_upwards [eventually_smooth_pair hc₀ hE₀] with p ⟨hp2, hp1⟩
  exact (hasDerivAt_periodFunction_energy_smooth hp2 hp1).deriv

/-- Differentiability of $c \mapsto \mathcal{E}(c)$ on $(1, c_*)$ with explicit implicit derivative
$\mathcal{E}'(c) = -\partial_c T(\mathcal{E}(c), c) / \partial_{\mathcal{E}} T(\mathcal{E}(c), c)$.
-/
theorem hasDerivAt_smoothWaveEnergy {c₀ : ℝ} (hc₀ : c₀ ∈ Ioo 1 cStar) :
    HasDerivAt smoothWaveEnergy
      (-deriv (fun s ↦ periodFunction (smoothWaveEnergy c₀) s) c₀ /
        deriv (fun E ↦ periodFunction E c₀) (smoothWaveEnergy c₀)) c₀ := by
  have hc₀_pos : 0 < c₀ := by linarith [hc₀.1]
  have hspec₀ := smoothWaveEnergy_spec hc₀
  obtain ⟨E₀, hE₀_eq⟩ : ∃ E₀, smoothWaveEnergy c₀ = E₀ := ⟨_, rfl⟩
  rw [hE₀_eq] at hspec₀ ⊢
  have hE₀_pos : 0 < E₀ := hspec₀.1.1
  set L_E := deriv (fun E ↦ periodFunction E c₀) E₀
  set L_c := deriv (fun s ↦ periodFunction E₀ s) c₀
  have hLE_neg : L_E < 0 := periodFunction_deriv_energy_neg_smooth hc₀_pos hspec₀.1
  have hLc_deriv : HasDerivAt (fun s ↦ periodFunction E₀ s) L_c c₀ :=
    (hasDerivAt_periodFunction_speed_smooth hc₀_pos hspec₀.1).differentiableAt.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set m := -L_E / 2; have hm_pos : 0 < m := by dsimp only [m]; linarith
  set η₁ := min (m / 2) (ε * m ^ 2 / (2 * (|L_c| + 1)))
  have hη₁_pos : 0 < η₁ := lt_min (half_pos hm_pos) (by positivity)
  set η₂ := min 1 (ε * m / 2); have hη₂_pos : 0 < η₂ := lt_min zero_lt_one (by positivity)
  obtain ⟨δ_E, hδ_E, hb_LE⟩ := Metric.continuousAt_iff.mp
    (continuousAt_periodFunction_deriv_energy_smooth hc₀_pos hspec₀.1) η₁ hη₁_pos
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp
    (continuousOn_smoothWaveEnergy.continuousAt (isOpen_Ioo.mem_nhds hc₀))
    (min δ_E (min (E₀ / 2) ((energyCrit c₀ - E₀) / 4)))
    (lt_min hδ_E (lt_min (half_pos hE₀_pos) (by linarith [hspec₀.1.2])))
  rw [hE₀_eq] at hb₁
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp
    continuous_energyCrit.continuousAt ((energyCrit c₀ - E₀) / 4) (by linarith [hspec₀.1.2])
  obtain ⟨δ₃, hδ₃, hb₃⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hLc_deriv) η₂ hη₂_pos
  refine ⟨min (min (c₀ - 1) (cStar - c₀)) (min (min δ_E δ₁) (min δ₂ δ₃)),
    lt_min (lt_min (by linarith [hc₀.1]) (by linarith [hc₀.2]))
      (lt_min (lt_min hδ_E hδ₁) (lt_min hδ₂ hδ₃)), fun c hc_ne hc_dist ↦ ?_⟩
  have hlt_c1 : dist c c₀ < c₀ - 1 :=
    hc_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt_cs : dist c c₀ < cStar - c₀ :=
    hc_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlt_dE : dist c c₀ < δ_E :=
    hc_dist.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hlt_d1 : dist c c₀ < δ₁ :=
    hc_dist.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hlt_d2 : dist c c₀ < δ₂ :=
    hc_dist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hlt_d3 : dist c c₀ < δ₃ :=
    hc_dist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq, abs_lt] at hlt_c1 hlt_cs
  have hc_mem : c ∈ Ioo 1 cStar := ⟨by linarith, by linarith⟩
  have hc_pos : 0 < c := by linarith [hc_mem.1]
  have hspec_c := smoothWaveEnergy_spec hc_mem
  have hE_dist := hb₁ hlt_d1; have hEc_dist := hb₂ hlt_d2
  rw [Real.dist_eq, abs_lt] at hE_dist hEc_dist
  have hE_lo : E₀ / 2 < smoothWaveEnergy c := by
    have : min δ_E (min (E₀ / 2) ((energyCrit c₀ - E₀) / 4)) ≤ E₀ / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith [hE_dist.1]
  have hE_hi : smoothWaveEnergy c < (E₀ + energyCrit c₀) / 2 := by
    have : min δ_E (min (E₀ / 2) ((energyCrit c₀ - E₀) / 4)) ≤ (energyCrit c₀ - E₀) / 4 :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith [hE_dist.2]
  have hE_dE : |smoothWaveEnergy c - E₀| < δ_E := by
    have : min δ_E (min (E₀ / 2) ((energyCrit c₀ - E₀) / 4)) ≤ δ_E := min_le_left _ _
    rw [abs_lt]; exact ⟨by linarith [hE_dist.1], by linarith [hE_dist.2]⟩
  have hsub_ioo : Icc (min E₀ (smoothWaveEnergy c)) (max E₀ (smoothWaveEnergy c)) ⊆
      Ioo 0 (energyCrit c) := fun x hx ↦
    ⟨lt_of_lt_of_le (lt_min hE₀_pos (by linarith)) hx.1,
     lt_of_le_of_lt hx.2 (max_lt (by linarith [hspec₀.1.2, hEc_dist.1]) (by linarith [hEc_dist.1]))⟩
  set D := periodFunction (smoothWaveEnergy c) c - periodFunction E₀ c
  set ΔE := smoothWaveEnergy c - E₀
  have hmv_abs : |D - L_E * ΔE| ≤ η₁ * |ΔE| := by
    let g : ℝ → ℝ := fun E' ↦ periodFunction E' c - L_E * E'
    have hg_deriv : ∀ x ∈ Icc (min E₀ (smoothWaveEnergy c)) (max E₀ (smoothWaveEnergy c)),
        HasDerivAt g (deriv (fun E' ↦ periodFunction E' c) x - L_E) x := fun x hx ↦
      ((hasDerivAt_periodFunction_energy_smooth hc_pos (hsub_ioo hx)).differentiableAt
        |>.hasDerivAt).sub (by simpa using (hasDerivAt_id x).const_mul L_E)
    have hbnd : ∀ x ∈ Icc (min E₀ (smoothWaveEnergy c)) (max E₀ (smoothWaveEnergy c)),
        ‖deriv g x‖ ≤ η₁ := fun x hx ↦ by
      rw [(hg_deriv x hx).deriv, Real.norm_eq_abs, abs_le]
      have hx_dist : dist x E₀ < δ_E := by
        rw [Real.dist_eq, abs_lt]
        rcases abs_lt.mp hE_dE with ⟨hE_dE1, hE_dE2⟩
        rcases le_total E₀ (smoothWaveEnergy c) with hle | hge
        · rw [min_eq_left hle, max_eq_right hle, mem_Icc] at hx
          exact ⟨by linarith [hx.1, hδ_E], by linarith [hx.2, hE_dE2]⟩
        · rw [min_eq_right hge, max_eq_left hge, mem_Icc] at hx
          exact ⟨by linarith [hx.1, hE_dE1], by linarith [hx.2, hδ_E]⟩
      have hp := hb_LE (show dist (x, c) (E₀, c₀) < δ_E from max_lt hx_dist hlt_dE)
      rw [Real.dist_eq, abs_lt] at hp; exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hmem_E₀ : E₀ ∈ Icc (min E₀ (smoothWaveEnergy c)) (max E₀ (smoothWaveEnergy c)) :=
      ⟨min_le_left _ _, le_max_left _ _⟩
    have hmem_Ec : smoothWaveEnergy c ∈
        Icc (min E₀ (smoothWaveEnergy c)) (max E₀ (smoothWaveEnergy c)) :=
      ⟨min_le_right _ _, le_max_right _ _⟩
    have hmv := (convex_Icc (min E₀ (smoothWaveEnergy c)) (max E₀ (smoothWaveEnergy c)))
      |>.norm_image_sub_le_of_norm_deriv_le (fun x hx ↦ (hg_deriv x hx).differentiableAt) hbnd
      hmem_E₀ hmem_Ec
    simpa only [g, D, ΔE, Real.norm_eq_abs, sub_sub_sub_comm, ← mul_sub] using hmv
  have hslope_c := hb₃ hc_ne hlt_d3; rw [Real.dist_eq, slope_def_field] at hslope_c
  set Δc := c - c₀; have hΔc_ne : Δc ≠ 0 := sub_ne_zero.mpr hc_ne
  have hD_eq : D = -(periodFunction E₀ c - periodFunction E₀ c₀) := by
    dsimp only [D]; linarith [hspec_c.2, hspec₀.2]
  have hD_c : |D / Δc + L_c| < η₂ := by
    have : D / Δc + L_c = -((periodFunction E₀ c - periodFunction E₀ c₀) / Δc - L_c) := by
      rw [hD_eq]; ring
    rw [this, abs_neg]; exact hslope_c
  have hm_lb : m * |ΔE| ≤ |D| := by
    have hη₁_le : η₁ ≤ m / 2 := min_le_left _ _
    have h1 := abs_sub_abs_le_abs_sub (L_E * ΔE) D
    rw [abs_mul, abs_of_neg hLE_neg, abs_sub_comm (L_E * ΔE) D] at h1
    have hη₁_mul : η₁ * |ΔE| ≤ (m / 2) * |ΔE| := mul_le_mul_of_nonneg_right hη₁_le (abs_nonneg ΔE)
    have hm_split : (-L_E) * |ΔE| - (m / 2) * |ΔE| = (3 / 2 : ℝ) * (m * |ΔE|) := by
      dsimp only [m]; ring
    have hm_nn : 0 ≤ m * |ΔE| := mul_nonneg hm_pos.le (abs_nonneg ΔE)
    linarith [h1, hmv_abs, hη₁_mul, hm_split, hm_nn]
  have hΔE_div_ub : |ΔE / Δc| ≤ (|L_c| + 1) / m := by
    have hDc_ub : |D / Δc| ≤ |L_c| + 1 := by
      have hη₂_le : η₂ ≤ 1 := min_le_left _ _
      have hsub := abs_sub_abs_le_abs_sub (D / Δc) (-L_c)
      rw [sub_neg_eq_add, abs_neg] at hsub; linarith [hsub, hD_c, hη₂_le]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hΔc_ne)] at hDc_ub
    rw [abs_div, div_le_div_iff₀ (abs_pos.mpr hΔc_ne) hm_pos]
    have hstep1 : |ΔE| * m ≤ |D| := by linarith [hm_lb, show |ΔE| * m = m * |ΔE| by ring]
    linarith [hstep1, hDc_ub]
  rw [Real.dist_eq, slope_def_field, hE₀_eq,
    show ΔE / Δc - -L_c / L_E = ((L_E * ΔE - D) / Δc + (D / Δc + L_c)) / L_E by
      field_simp [hLE_neg.ne, hΔc_ne]; ring,
    abs_div, abs_of_neg hLE_neg, div_lt_iff₀ (by linarith [hLE_neg])]
  have hterm1 : |(L_E * ΔE - D) / Δc| ≤ η₁ * ((|L_c| + 1) / m) := by
    rw [abs_div, abs_sub_comm, div_le_iff₀ (abs_pos.mpr hΔc_ne)]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hΔc_ne)] at hΔE_div_ub
    have h1 := mul_le_mul_of_nonneg_left hΔE_div_ub hη₁_pos.le
    have hassoc : η₁ * ((|L_c| + 1) / m * |Δc|) = η₁ * ((|L_c| + 1) / m) * |Δc| := by ring
    linarith [hmv_abs, h1, hassoc]
  have hη₁_bound : η₁ * ((|L_c| + 1) / m) ≤ ε * m / 2 := by
    have hη₁_r : η₁ ≤ ε * m ^ 2 / (2 * (|L_c| + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hη₁_r
    rw [mul_div_assoc', div_le_iff₀ hm_pos]
    have hring : (ε * m / 2) * m * 2 = ε * m ^ 2 := by ring
    linarith [hη₁_r, hring, show η₁ * (|L_c| + 1) * 2 = η₁ * (2 * (|L_c| + 1)) by ring]
  have hη₂_bound : η₂ ≤ ε * m / 2 := min_le_right _ _
  have htri := abs_add_le ((L_E * ΔE - D) / Δc) (D / Δc + L_c)
  have hεm_pos : 0 < ε * m := mul_pos hε hm_pos
  have hsum : ε * -L_E = 2 * (ε * m) := by dsimp only [m]; ring
  linarith [htri, hterm1, hη₁_bound, hη₂_bound, hD_c, hεm_pos, hsum]

/-- Strict positivity $\mathcal{E}'(c) > 0$ on $(1, c_*)$. -/
theorem deriv_smoothWaveEnergy_pos {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    0 < deriv smoothWaveEnergy c := by
  have hc_pos : 0 < c := by linarith [hc.1]
  have hspec := smoothWaveEnergy_spec hc
  rw [(hasDerivAt_smoothWaveEnergy hc).deriv]
  exact div_pos_of_neg_of_neg
    (neg_lt_zero.mpr (periodFunction_deriv_speed_pos_smooth hc_pos hspec.1))
    (periodFunction_deriv_energy_neg_smooth hc_pos hspec.1)
private lemma continuousAt_periodFunction_deriv_speed_smooth {E₀ c₀ : ℝ}
    (hc₀ : 0 < c₀) (hE₀ : E₀ ∈ Ioo 0 (energyCrit c₀)) :
    ContinuousAt (fun p : ℝ × ℝ ↦ deriv (fun s ↦ periodFunction p.1 s) p.2) (E₀, c₀) := by
  have hint := continuousAt_smooth_period_integral hc₀ hE₀ (k := fun _ ↦ 1)
    continuous_const fun _ ↦ by norm_num
  have hprod : ContinuousAt (fun p : ℝ × ℝ ↦
      2 * p.2 * ∫ θ in -Real.pi / 2..Real.pi / 2,
        1 / Real.sqrt (p.2 ^ 2 - 2 * Real.sqrt (2 * p.1) * Real.sin θ)) (E₀, c₀) :=
    (continuousAt_snd.const_mul 2).mul hint
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [eventually_smooth_pair hc₀ hE₀] with p hp
  exact (hasDerivAt_periodFunction_speed_smooth hp.1 hp.2).deriv

private lemma continuousOn_smoothWaveEnergy_deriv :
    ContinuousOn (deriv smoothWaveEnergy) (Ioo 1 cStar) := by
  intro c hc
  have hc_pos : 0 < c := by linarith [hc.1]
  have hspec := smoothWaveEnergy_spec hc
  have hpair : ContinuousAt (fun s ↦ (smoothWaveEnergy s, s)) c :=
    (continuousOn_smoothWaveEnergy.continuousAt (isOpen_Ioo.mem_nhds hc)).prodMk continuousAt_id
  have hnum :=
    ((continuousAt_periodFunction_deriv_speed_smooth hc_pos hspec.1).tendsto.comp hpair).neg
  have hden := (continuousAt_periodFunction_deriv_energy_smooth hc_pos hspec.1).tendsto.comp hpair
  have hdiv := hnum.div hden (periodFunction_deriv_energy_neg_smooth hc_pos hspec.1).ne
  rw [ContinuousWithinAt, (hasDerivAt_smoothWaveEnergy hc).deriv]
  refine (hdiv.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hc)] with s hs
  exact (hasDerivAt_smoothWaveEnergy hs).deriv.symm

/-- Continuous differentiability ($C^1$) of $c \mapsto \mathcal{E}(c)$ on $(1, c_*)$. -/
theorem contDiffOn_smoothWaveEnergy : ContDiffOn ℝ 1 smoothWaveEnergy (Ioo 1 cStar) :=
  (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mpr
    ⟨fun c hc ↦ (hasDerivAt_smoothWaveEnergy hc).differentiableAt.differentiableWithinAt,
     fun h ↦ absurd h (by decide),
     contDiffOn_zero.mpr continuousOn_smoothWaveEnergy_deriv⟩

/-! ### Smooth single-lobe wave family and small-amplitude limit -/

/-- Canonical smooth $2\pi$-periodic single-lobe traveling wave $\eta(u; \mathcal{E}(c))$ for
$c \in (1, c_*)$. -/
@[expose] noncomputable def smoothWave (c u : ℝ) : ℝ :=
  smoothOrbit c (smoothWaveEnergy c) u

/-- Definitional unfolding of `smoothWave`. -/
theorem smoothWave_def (c u : ℝ) : smoothWave c u = smoothOrbit c (smoothWaveEnergy c) u := rfl

/-- Properties of `smoothWave c` for $c \in (1, c_*)$: smooth $2\pi$-periodic single-lobe wave
solving the stationary ODE with crest $\eta(0) = \sqrt{2\mathcal{E}(c)}$, trough
$\eta(\pi) = -\sqrt{2\mathcal{E}(c)}$, and constant energy $\mathcal{E}(c)$. -/
theorem smoothWave_props {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    IsSmoothSingleLobeWave c (smoothWave c) ∧
      smoothWave c 0 = Real.sqrt (2 * smoothWaveEnergy c) ∧
      smoothWave c Real.pi = -Real.sqrt (2 * smoothWaveEnergy c) ∧
      ∀ u : ℝ, firstIntegral c (smoothWave c u) (deriv (smoothWave c) u) = smoothWaveEnergy c := by
  have hc0 : 0 < c := by linarith [hc.1]
  have hspec := smoothWaveEnergy_spec hc
  have hhalf := halfPeriodIntegral_eq_pi_of_period hspec.1.1 hspec.2
  obtain ⟨h0, _, hsmooth, heven, hper, hanti, hode, hen⟩ := smoothOrbit_props hc0 hspec.1
  rw [hhalf] at hper hanti; have hwave_eq : smoothOrbit c (smoothWaveEnergy c) = smoothWave c := rfl
  rw [hwave_eq] at h0 hsmooth heven hper hanti hode hen
  have hpi : smoothWave c Real.pi = -Real.sqrt (2 * smoothWaveEnergy c) := by
    have hdpi : deriv (smoothWave c) Real.pi = 0 :=
      IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun u ↦ by
        obtain ⟨x, hx, heq⟩ := periodic_even_range_Icc hper heven u
        rw [heq]; exact hanti.antitoneOn hx ⟨Real.pi_pos.le, le_rfl⟩ hx.2)
    have hpi_sq : smoothWave c Real.pi ^ 2 = 2 * smoothWaveEnergy c := by
      have := hen Real.pi; rw [firstIntegral_def, hdpi] at this; linarith
    have hlt_pi : smoothWave c Real.pi < smoothWave c 0 :=
      hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos
    rw [h0] at hlt_pi
    nlinarith [Real.sq_sqrt (by linarith [hspec.1.1] : 0 ≤ 2 * smoothWaveEnergy c)]
  exact ⟨isSmoothSingleLobeWave_iff.mpr
    ⟨isSingleLobeProfile_iff.mpr ⟨hper, heven, hsmooth.continuous, hanti⟩, hsmooth, hode⟩,
    h0, hpi, hen⟩

/-- Uniqueness of `smoothWave c` among all smooth $2\pi$-periodic single-lobe traveling waves for
$c \in (1, c_*)$. -/
theorem smoothWave_unique {c : ℝ} {η : ℝ → ℝ} (hc : c ∈ Ioo 1 cStar)
    (hwave : IsSmoothSingleLobeWave c η) : η = smoothWave c := by
  have hc0 : 0 < c := by linarith [hc.1]
  obtain ⟨hprof, _, hode⟩ := isSmoothSingleLobeWave_iff.mp hwave
  obtain ⟨hper, _, _, hanti⟩ := isSingleLobeProfile_iff.mp hprof
  have hnonconst : ∃ u v, η u ≠ η v :=
    ⟨0, Real.pi, (hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos).ne'⟩
  obtain ⟨E, hE, hen, _⟩ := lemma_2_smooth_periodic_energy_range hc0 hnonconst hper hode
  obtain ⟨hhalf, horb⟩ := smoothOrbit_unique_of_singleLobe hc0 hE hprof hode hen
  have hper_E : periodFunction E c = 2 * Real.pi := by
    rw [periodFunction_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hE.1.ne'), hhalf]
  rw [horb, smoothWaveEnergy_unique hc hE hper_E]; rfl

/-- Uniform amplitude bound $|\eta(u)| \le \sqrt{2\mathcal{E}(c)}$ for `smoothWave c`. -/
lemma smoothWave_abs_le {c : ℝ} (hc : c ∈ Ioo 1 cStar) (u : ℝ) :
    |smoothWave c u| ≤ Real.sqrt (2 * smoothWaveEnergy c) := by
  obtain ⟨hwave, h0, hpi, _⟩ := smoothWave_props hc
  obtain ⟨hper, heven, _, hanti⟩ :=
    isSingleLobeProfile_iff.mp (isSmoothSingleLobeWave_iff.mp hwave).1
  obtain ⟨x, hx, heq⟩ := periodic_even_range_Icc hper heven u
  rw [heq]; exact abs_le.mpr ⟨hpi ▸ hanti.antitoneOn hx ⟨Real.pi_pos.le, le_rfl⟩ hx.2,
    h0 ▸ hanti.antitoneOn ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1⟩

/-- Supremum norm $\|\eta\|_{L^\infty} = \sqrt{2\mathcal{E}(c)}$ of `smoothWave c`. -/
theorem smoothWave_supNorm_eq {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    sSup (Set.range (fun u ↦ |smoothWave c u|)) = Real.sqrt (2 * smoothWaveEnergy c) := by
  have hbdd : BddAbove (Set.range (fun u ↦ |smoothWave c u|)) :=
    ⟨Real.sqrt (2 * smoothWaveEnergy c), by rintro _ ⟨u, rfl⟩; exact smoothWave_abs_le hc u⟩
  refine le_antisymm
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact smoothWave_abs_le hc u)) ?_
  have h0 : |smoothWave c 0| = Real.sqrt (2 * smoothWaveEnergy c) := by
    rw [(smoothWave_props hc).2.1,
      abs_of_pos (Real.sqrt_pos.mpr (by linarith [(smoothWaveEnergy_spec hc).1.1]))]
  exact h0 ▸ le_csSup hbdd ⟨0, rfl⟩

/-- Small-amplitude limit (`small-amplitude`): $\|\eta\|_{L^\infty} \to 0$ as $c \to 1^+$. -/
theorem tendsto_smoothWave_supNorm_one :
    Tendsto (fun c ↦ sSup (Set.range (fun u ↦ |smoothWave c u|)))
      (nhdsWithin 1 (Ioi 1)) (nhds 0) := by
  refine (by simpa using (tendsto_smoothWaveEnergy_one.const_mul 2).sqrt :
    Tendsto (fun c ↦ Real.sqrt (2 * smoothWaveEnergy c)) (nhdsWithin 1 (Ioi 1)) (nhds 0)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_lt_cStar] with c hc
  exact (smoothWave_supNorm_eq hc).symm

/-! ### Upper speed threshold $c_\infty$, singular waves, Remark 2, and Remark 4 -/

/-- Critical energy threshold $\mathcal{E}_* > \mathcal{E}_{c_*}$ at $c = c_*$ below which
$\mathcal{E} \mapsto T(\mathcal{E}, c_*)$ is strictly decreasing. -/
noncomputable def cStarEnergyThreshold : ℝ :=
  Classical.choose (periodFunction_deriv_energy_neg_near_crit cStar_pos)

private lemma cStarEnergyThreshold_spec :
    energyCrit cStar < cStarEnergyThreshold ∧
      StrictAntiOn (fun E ↦ periodFunction E cStar) (Ioo 0 cStarEnergyThreshold) :=
  ⟨(Classical.choose_spec (periodFunction_deriv_energy_neg_near_crit cStar_pos)).1,
   (Classical.choose_spec (periodFunction_deriv_energy_neg_near_crit cStar_pos)).2.1⟩

/-- Upper speed $c_1 = (8\mathcal{E}_*)^{1/4} > c_*$ at which
$\mathcal{E}_{c_1} = \mathcal{E}_*$. -/
noncomputable def cStarUpperSpeed : ℝ := (8 * cStarEnergyThreshold) ^ ((1 : ℝ) / 4)

private lemma cStarUpperSpeed_pos : 0 < cStarUpperSpeed := by
  have := (energyCrit_pos cStar_pos).trans cStarEnergyThreshold_spec.1
  unfold cStarUpperSpeed; positivity
private lemma energyCrit_cStarUpperSpeed : energyCrit cStarUpperSpeed = cStarEnergyThreshold := by
  have := (energyCrit_pos cStar_pos).trans cStarEnergyThreshold_spec.1
  rw [energyCrit_def]; unfold cStarUpperSpeed
  rw [show ((8 * cStarEnergyThreshold) ^ ((1 : ℝ) / 4)) ^ 4 =
      ((8 * cStarEnergyThreshold) ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) by norm_num,
    ← Real.rpow_mul (by positivity), show ((1 : ℝ) / 4) * 4 = 1 by norm_num, Real.rpow_one]; ring
private lemma cStar_lt_cStarUpperSpeed : cStar < cStarUpperSpeed := by
  by_contra hle; push Not at hle
  have hEc_le : energyCrit cStarUpperSpeed ≤ energyCrit cStar := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact (energyCrit_lt_of_lt cStarUpperSpeed_pos hlt).le
  linarith [energyCrit_cStarUpperSpeed, cStarEnergyThreshold_spec.1]
private lemma inv_sqrt_one_sub_sq_intervalIntegrable :
    IntervalIntegrable (fun y : ℝ ↦ 1 / Real.sqrt (1 - y ^ 2)) volume 0 1 := by
  have hrpow0 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hsub1 : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    simpa using (hrpow0.comp_sub_left 1).symm
  refine hsub1.mono_fun'
    (by measurability : Measurable fun y : ℝ ↦ 1 / Real.sqrt (1 - y ^ 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  rw [uIoc_of_le zero_le_one] at hy
  rw [Real.norm_of_nonneg (by positivity), show (1 : ℝ) - y ^ 2 = (1 - y) * (1 + y) by ring,
    Real.sqrt_mul (sub_nonneg.mpr hy.2), Real.rpow_neg (sub_nonneg.mpr hy.2), ← Real.sqrt_eq_rpow]
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · simp
  · exact (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (sub_pos.mpr hlt))
      (le_mul_of_one_le_right (Real.sqrt_nonneg _)
        (Real.one_le_sqrt.mpr (by linarith [hy.1])))).trans_eq (one_div _)
private lemma periodFunction_cStarEnergyThreshold_continuousOn :
    ContinuousOn (fun s ↦ periodFunction cStarEnergyThreshold s) (Icc cStar cStarUpperSpeed) := by
  have hE₀_pos : 0 < cStarEnergyThreshold :=
    (energyCrit_pos cStar_pos).trans cStarEnergyThreshold_spec.1
  intro s hs
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · rw [ContinuousWithinAt, ← energyCrit_cStarUpperSpeed,
      show Icc cStar cStarUpperSpeed = insert cStarUpperSpeed (Ico cStar cStarUpperSpeed) by
        ext x; simp; grind,
      nhdsWithin_insert]
    refine (tendsto_pure_nhds (fun s ↦ periodFunction (energyCrit cStarUpperSpeed) s)
      cStarUpperSpeed).sup ?_
    rw [periodFunction_energyCrit cStarUpperSpeed_pos]
    set a := Real.sqrt (2 * cStarEnergyThreshold)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have ha_sq : a ^ 2 = 2 * cStarEnergyThreshold := Real.sq_sqrt (by positivity)
    have ha_c1 : cStarUpperSpeed ^ 2 = 2 * a := by
      have h1 := energyCrit_cStarUpperSpeed; rw [energyCrit_def] at h1
      have h2 : (cStarUpperSpeed ^ 2) ^ 2 = (2 * a) ^ 2 := by linarith
      nlinarith [sq_nonneg cStarUpperSpeed]
    have hfront_val : 4 * Real.sqrt (cStarUpperSpeed ^ 2 + 2 * a) =
        4 * Real.sqrt 2 * cStarUpperSpeed := by
      rw [← ha_c1, show cStarUpperSpeed ^ 2 + cStarUpperSpeed ^ 2 = 2 * cStarUpperSpeed ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq cStarUpperSpeed_pos.le]; ring
    have hdom := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (a := 0) (b := 1) (μ := volume)
      (F := fun x y ↦ y ^ 2 / (Real.sqrt (1 - y ^ 2) *
        Real.sqrt (y ^ 2 + (2 * a - x ^ 2) / (2 * a + x ^ 2))))
      (f := fun y ↦ y / Real.sqrt (1 - y ^ 2))
      (l := nhdsWithin cStarUpperSpeed (Ico cStar cStarUpperSpeed))
      (bound := fun y ↦ 1 / Real.sqrt (1 - y ^ 2))
      (Filter.Eventually.of_forall fun x ↦
        (by measurability : Measurable fun y : ℝ ↦ y ^ 2 / (Real.sqrt (1 - y ^ 2) *
          Real.sqrt (y ^ 2 + (2 * a - x ^ 2) / (2 * a + x ^ 2)))).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with x hx; filter_upwards with y hy
        rw [uIoc_of_le zero_le_one, mem_Ioc] at hy
        rcases eq_or_lt_of_le hy.2 with rfl | hy1
        · simp
        · have hx_pos : 0 < x := cStar_pos.trans_le hx.1
          have hlt_Ec : energyCrit x < cStarEnergyThreshold :=
            energyCrit_cStarUpperSpeed ▸ energyCrit_lt_of_lt hx_pos hx.2
          have hle_sqrt : x ^ 2 / 2 ≤ a :=
            Real.le_sqrt_of_sq_le (by rw [energyCrit_def] at hlt_Ec; linarith)
          have hδ_nn : 0 ≤ (2 * a - x ^ 2) / (2 * a + x ^ 2) :=
            div_nonneg (by linarith) (by positivity)
          have hyd_ge : y ≤ Real.sqrt (y ^ 2 + (2 * a - x ^ 2) / (2 * a + x ^ 2)) :=
            (Real.sqrt_sq hy.1.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
          have h1y_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by
            rw [show (1 : ℝ) - y ^ 2 = (1 - y) * (1 + y) by ring]
            exact mul_pos (sub_pos.mpr hy1) (by linarith [hy.1]))
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc y ^ 2 / (Real.sqrt (1 - y ^ 2) *
                  Real.sqrt (y ^ 2 + (2 * a - x ^ 2) / (2 * a + x ^ 2)))
                ≤ y ^ 2 / (Real.sqrt (1 - y ^ 2) * y) :=
              div_le_div_of_nonneg_left (sq_nonneg y) (mul_pos h1y_pos hy.1)
                (mul_le_mul_of_nonneg_left hyd_ge h1y_pos.le)
            _ = y / Real.sqrt (1 - y ^ 2) := by field_simp [hy.1.ne', h1y_pos.ne']
            _ ≤ 1 / Real.sqrt (1 - y ^ 2) := div_le_div_of_nonneg_right hy1.le h1y_pos.le)
      inv_sqrt_one_sub_sq_intervalIntegrable
      (Filter.Eventually.of_forall fun y hy ↦ by
        rw [uIoc_of_le zero_le_one, mem_Ioc] at hy
        rcases eq_or_lt_of_le hy.2 with rfl | hy1
        · simpa using tendsto_const_nhds
        · have h1y_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by
            rw [show (1 : ℝ) - y ^ 2 = (1 - y) * (1 + y) by ring]
            exact mul_pos (sub_pos.mpr hy1) (by linarith [hy.1]))
          have hlim_x : Tendsto id (nhdsWithin cStarUpperSpeed (Ico cStar cStarUpperSpeed))
              (nhds cStarUpperSpeed) := tendsto_id.mono_left nhdsWithin_le_nhds
          have hquot := ((tendsto_const_nhds (x := y ^ 2)).add
            (((tendsto_const_nhds (x := 2 * a)).sub (hlim_x.pow 2)).div
              ((tendsto_const_nhds (x := 2 * a)).add (hlim_x.pow 2)) (by positivity))).sqrt
          rw [show (2 * a - cStarUpperSpeed ^ 2) / (2 * a + cStarUpperSpeed ^ 2) = 0 by
            rw [ha_c1]; ring, add_zero, Real.sqrt_sq hy.1.le] at hquot
          have hlim_y : Tendsto (fun x : ℝ ↦ y ^ 2 / (Real.sqrt (1 - y ^ 2) *
              Real.sqrt (y ^ 2 + (2 * a - x ^ 2) / (2 * a + x ^ 2))))
              (nhdsWithin cStarUpperSpeed (Ico cStar cStarUpperSpeed))
              (nhds (y ^ 2 / (Real.sqrt (1 - y ^ 2) * y))) :=
            (tendsto_const_nhds (x := y ^ 2)).div
              ((tendsto_const_nhds (x := Real.sqrt (1 - y ^ 2))).mul hquot)
              (mul_ne_zero h1y_pos.ne' hy.1.ne')
          rwa [show y ^ 2 / (Real.sqrt (1 - y ^ 2) * y) = y / Real.sqrt (1 - y ^ 2) by
            field_simp [hy.1.ne', h1y_pos.ne']] at hlim_y)
    have hfront : Tendsto (fun x ↦ 4 * Real.sqrt (x ^ 2 + 2 * a))
        (nhdsWithin cStarUpperSpeed (Ico cStar cStarUpperSpeed))
        (nhds (4 * Real.sqrt 2 * cStarUpperSpeed)) := by
      have h1 : Tendsto (fun x ↦ 4 * Real.sqrt (x ^ 2 + 2 * a))
          (nhds cStarUpperSpeed) (nhds (4 * Real.sqrt (cStarUpperSpeed ^ 2 + 2 * a))) :=
        (by fun_prop : Continuous fun x : ℝ ↦ 4 * Real.sqrt (x ^ 2 + 2 * a)).tendsto _
      rw [hfront_val] at h1; exact h1.mono_left nhdsWithin_le_nhds
    have hint_id : ∫ y in (0 : ℝ)..1, y / Real.sqrt (1 - y ^ 2) = 1 := by
      have h1 := periodFunction_eq_reg_sing cStarUpperSpeed_pos
        (le_of_eq energyCrit_cStarUpperSpeed)
      have h1_lhs : periodFunction cStarEnergyThreshold cStarUpperSpeed =
          4 * Real.sqrt 2 * cStarUpperSpeed := by
        rw [← energyCrit_cStarUpperSpeed, periodFunction_energyCrit cStarUpperSpeed_pos]
      rw [h1_lhs] at h1
      have h3 : (2 * a - cStarUpperSpeed ^ 2) / (2 * a + cStarUpperSpeed ^ 2) = 0 := by
        rw [ha_c1]; ring
      dsimp only [a] at hfront_val h3; rw [hfront_val, h3] at h1; simp only [add_zero] at h1
      have hcongr : (∫ y in (0 : ℝ)..1, y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2))) =
          ∫ y in (0 : ℝ)..1, y / Real.sqrt (1 - y ^ 2) :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le zero_le_one] at hy
          rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
          · simp
          · rw [Real.sqrt_sq hy_pos.le]; field_simp [hy_pos.ne']
      rw [hcongr] at h1
      have hpos : 0 < 4 * Real.sqrt 2 * cStarUpperSpeed :=
        mul_pos (by positivity) cStarUpperSpeed_pos
      nlinarith [h1, hpos]
    have hprod := hfront.mul hdom; rw [hint_id, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_pos : 0 < x := cStar_pos.trans_le hx.1
    dsimp only [a]; rw [energyCrit_cStarUpperSpeed]
    exact (periodFunction_eq_reg_sing hx_pos
      (energyCrit_cStarUpperSpeed ▸ energyCrit_lt_of_lt hx_pos hx.2).le).symm
  · have hs_pos : 0 < s := cStar_pos.trans_le hs.1
    exact (hasDerivAt_periodFunction_speed_sing hs_pos
      (energyCrit_cStarUpperSpeed ▸ energyCrit_lt_of_lt hs_pos hlt)).differentiableAt.continuousAt
      |>.continuousWithinAt

/-- Upper wave-speed threshold $c_\infty \in (c_*, \infty)$ determined by
$T(\mathcal{E}_*, c_\infty) = 2\pi$ (`theorem-1`). -/
@[expose] noncomputable def cInfty : ℝ :=
  Function.invFunOn (fun s ↦ periodFunction cStarEnergyThreshold s)
    (Ioo cStar cStarUpperSpeed) (2 * Real.pi)

/-- Definitional unfolding of `cInfty`. -/
theorem cInfty_def :
    cInfty = Function.invFunOn (fun s ↦ periodFunction cStarEnergyThreshold s)
      (Ioo cStar cStarUpperSpeed) (2 * Real.pi) := rfl
private lemma cInfty_spec_aux :
    cInfty ∈ Ioo cStar cStarUpperSpeed ∧
      periodFunction cStarEnergyThreshold cInfty = 2 * Real.pi := by
  have hE₀_pos : 0 < cStarEnergyThreshold :=
    (energyCrit_pos cStar_pos).trans cStarEnergyThreshold_spec.1
  have hcont_cStar : ContinuousOn (fun E ↦ periodFunction E cStar)
      (Icc 0 cStarEnergyThreshold) := by
    intro E hE
    rcases lt_trichotomy E (energyCrit cStar) with hlt | rfl | hgt
    · exact (periodFunction_energy_continuousOn_Icc cStar_pos E ⟨hE.1, hlt.le⟩).mono_left
        (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
          ⟨Iio (energyCrit cStar), isOpen_Iio, hlt, fun x ⟨hx1, hx2⟩ ↦ ⟨hx2.1, hx1.le⟩⟩))
    · refine ContinuousAt.continuousWithinAt (continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩)
      · exact (periodFunction_energy_continuousOn_Icc cStar_pos (energyCrit cStar)
          ⟨(energyCrit_pos cStar_pos).le, le_rfl⟩).mono_left (nhdsWithin_le_of_mem
            (mem_of_superset (Ioo_mem_nhdsLT (energyCrit_pos cStar_pos)) Ioo_subset_Icc_self))
      · rw [ContinuousWithinAt, periodFunction_energyCrit cStar_pos]
        exact (tendsto_periodFunction_energyCrit cStar_pos).mono_left
          (nhdsWithin_mono _ fun x hx ↦ (energyCrit_pos cStar_pos).trans hx)
    · exact (hasDerivAt_periodFunction_energy_sing cStar_pos hgt).differentiableAt.continuousAt
        |>.continuousWithinAt
  have hT_left : periodFunction cStarEnergyThreshold cStar < 2 * Real.pi := by
    have h := (strictAntiOn_Icc_of_Ioo hE₀_pos hcont_cStar cStarEnergyThreshold_spec.2)
      ⟨(energyCrit_pos cStar_pos).le, cStarEnergyThreshold_spec.1.le⟩
      ⟨hE₀_pos.le, le_rfl⟩ cStarEnergyThreshold_spec.1
    dsimp only at h; rwa [periodFunction_energyCrit cStar_pos, four_sqrt_two_mul_cStar] at h
  have hT_right : 2 * Real.pi < periodFunction cStarEnergyThreshold cStarUpperSpeed := by
    rw [← energyCrit_cStarUpperSpeed, periodFunction_energyCrit cStarUpperSpeed_pos,
      ← four_sqrt_two_mul_cStar]
    exact mul_lt_mul_of_pos_left cStar_lt_cStarUpperSpeed (by positivity)
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc cStar_lt_cStarUpperSpeed.le
    periodFunction_cStarEnergyThreshold_continuousOn ⟨hT_left.le, hT_right.le⟩
  have himg : 2 * Real.pi ∈ (fun x ↦ periodFunction cStarEnergyThreshold x) ''
      Ioo cStar cStarUpperSpeed :=
    ⟨s, ⟨lt_of_le_of_ne hs_mem.1 fun h ↦ by rw [← h] at hs_eq; linarith,
         lt_of_le_of_ne hs_mem.2 fun h ↦ by rw [h] at hs_eq; linarith⟩, hs_eq⟩
  exact ⟨Function.invFunOn_mem himg, Function.invFunOn_eq himg⟩

/-- Lower bound $c_* < c_\infty$. -/
theorem cStar_lt_cInfty : cStar < cInfty := cInfty_spec_aux.1.1
private lemma energyCrit_lt_cStarEnergyThreshold_of_lt_cInfty {c : ℝ}
    (hc_pos : 0 < c) (hc_lt : c < cInfty) : energyCrit c < cStarEnergyThreshold :=
  energyCrit_cStarUpperSpeed ▸ energyCrit_lt_of_lt hc_pos (hc_lt.trans cInfty_spec_aux.1.2)

/-- Singular single-lobe wave energy branch $\mathcal{E}(c) \in (\mathcal{E}_c, \mathcal{E}_*)$
solving $T(\mathcal{E}(c), c) = 2\pi$ for $c \in (c_*, c_\infty)$. -/
@[expose] noncomputable def singularWaveEnergy (c : ℝ) : ℝ :=
  Function.invFunOn (fun E ↦ periodFunction E c)
    (Ioo (energyCrit c) cStarEnergyThreshold) (2 * Real.pi)

/-- Definitional unfolding of `singularWaveEnergy`. -/
theorem singularWaveEnergy_def (c : ℝ) : singularWaveEnergy c = Function.invFunOn
    (fun E ↦ periodFunction E c) (Ioo (energyCrit c) cStarEnergyThreshold) (2 * Real.pi) := rfl

/-- Specification of `singularWaveEnergy c` for $c \in (c_*, c_\infty)$:
$\mathcal{E}_c < \mathcal{E}(c) < \mathcal{E}_*$ and $T(\mathcal{E}(c), c) = 2\pi$. -/
theorem singularWaveEnergy_spec {c : ℝ} (hc : c ∈ Ioo cStar cInfty) :
    singularWaveEnergy c ∈ Ioo (energyCrit c) cStarEnergyThreshold ∧
      periodFunction (singularWaveEnergy c) c = 2 * Real.pi := by
  have hc_pos : 0 < c := cStar_pos.trans hc.1
  have hEc_lt := energyCrit_lt_cStarEnergyThreshold_of_lt_cInfty hc_pos hc.2
  have hT_left : 2 * Real.pi < periodFunction (energyCrit c) c := by
    rw [periodFunction_energyCrit hc_pos, ← four_sqrt_two_mul_cStar]
    exact mul_lt_mul_of_pos_left hc.1 (by positivity)
  have hT_right : periodFunction cStarEnergyThreshold c < 2 * Real.pi := by
    rw [← cInfty_spec_aux.2]
    exact periodFunction_strictMono_speed ((energyCrit_pos hc_pos).trans hEc_lt) hc_pos
      (cStar_pos.trans cStar_lt_cInfty) hc.2
  have hcont : ContinuousOn (fun E ↦ periodFunction E c)
      (Icc (energyCrit c) cStarEnergyThreshold) := fun E hE ↦ by
    rcases eq_or_lt_of_le hE.1 with rfl | hgt
    · rw [ContinuousWithinAt, Icc_eq_insert_Ioc hEc_lt.le, nhdsWithin_insert]
      refine (tendsto_pure_nhds (fun E ↦ periodFunction E c) (energyCrit c)).sup ?_
      rw [periodFunction_energyCrit hc_pos]
      exact (tendsto_periodFunction_energyCrit hc_pos).mono_left
        (nhdsWithin_mono _ fun x (hx : x ∈ Ioc (energyCrit c) cStarEnergyThreshold) ↦
          (energyCrit_pos hc_pos).trans hx.1)
    · exact (hasDerivAt_periodFunction_energy_sing hc_pos hgt).differentiableAt.continuousAt
        |>.continuousWithinAt
  obtain ⟨E, hE_mem, hE_eq⟩ := intermediate_value_Icc' hEc_lt.le hcont ⟨hT_right.le, hT_left.le⟩
  have himg : 2 * Real.pi ∈ (fun E' ↦ periodFunction E' c) ''
      Ioo (energyCrit c) cStarEnergyThreshold :=
    ⟨E, ⟨lt_of_le_of_ne hE_mem.1 fun h ↦ by rw [← h] at hE_eq; linarith,
         lt_of_le_of_ne hE_mem.2 fun h ↦ by rw [h] at hE_eq; linarith⟩, hE_eq⟩
  exact ⟨Function.invFunOn_mem himg, Function.invFunOn_eq himg⟩

/-- Leading cusp coefficient $A(c, \mathcal{E}) = (3/2)^{2/3} (\mathcal{E} - \mathcal{E}_c)^{1/3}$
in the $|u|^{2/3}$ expansion (`2-3-singularity`). -/
@[expose] noncomputable def singularLeadingCoeff (c ℰ : ℝ) : ℝ :=
  (3 / 2 : ℝ) ^ ((2 : ℝ) / 3) * (ℰ - energyCrit c) ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `singularLeadingCoeff`. -/
theorem singularLeadingCoeff_def (c ℰ : ℝ) : singularLeadingCoeff c ℰ =
    (3 / 2 : ℝ) ^ ((2 : ℝ) / 3) * (ℰ - energyCrit c) ^ ((1 : ℝ) / 3) := rfl

/-- Positivity of `singularLeadingCoeff c ℰ` for $\mathcal{E} > \mathcal{E}_c$. -/
lemma singularLeadingCoeff_pos {c ℰ : ℝ} (hℰ : energyCrit c < ℰ) :
    0 < singularLeadingCoeff c ℰ := by
  unfold singularLeadingCoeff; have : 0 < ℰ - energyCrit c := sub_pos.mpr hℰ; positivity
private lemma singularOrbit_cusp_right {c ℰ : ℝ} (hc : 0 < c) (hℰ : energyCrit c < ℰ)
    (hhalf : halfPeriodIntegral ℰ c = Real.pi) :
    (fun u ↦ singularOrbit c ℰ u -
      (c ^ 2 / 2 - singularLeadingCoeff c ℰ * |u| ^ ((2 : ℝ) / 3))) =O[nhdsWithin 0 (Ioi 0)]
      (fun u ↦ |u| ^ ((4 : ℝ) / 3)) := by
  have hℰ_sub : 0 < ℰ - energyCrit c := sub_pos.mpr hℰ; set η := singularOrbit c ℰ
  obtain ⟨h0, _, hcont, _, hanti, hode, hlt, hen⟩ := singularOrbit_props hc hℰ
  rw [hhalf] at hanti hode hlt hen; obtain ⟨hode_c2, _⟩ := isTravelingWaveODEOn_iff.mp hode
  have hdiff : DifferentiableOn ℝ η (Ioo 0 Real.pi) := hode_c2.differentiableOn (by decide)
  have hderiv_eq : ∀ u ∈ Ioo 0 Real.pi,
      deriv η u = -Real.sqrt (2 * ℰ - η u ^ 2) / Real.sqrt (c ^ 2 - 2 * η u) := fun u hu ↦
    neg_deriv_of_energy_and_nonpos (by linarith [hlt u hu]) (hen u hu)
      (antitoneOn_deriv_nonpos hanti.antitoneOn hu
        (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hu)))
  set α : ℝ := 8 * (ℰ - energyCrit c); have hα : 0 < α := by linarith
  have hy_cont : ContinuousOn (fun u ↦ c ^ 2 - 2 * η u) (Icc 0 Real.pi) :=
    continuousOn_const.sub (continuousOn_const.mul hcont.continuousOn)
  have hy_zero : c ^ 2 - 2 * η 0 = 0 := by dsimp only [η]; rw [h0]; ring
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousWithinAt_iff.mp
    (hy_cont 0 ⟨le_rfl, Real.pi_pos.le⟩) (c ^ 2) (sq_pos_of_pos hc)
  set u₂ : ℝ := min (Real.pi / 2) (δ / 2)
  have hu₂_pos : 0 < u₂ := lt_min (half_pos Real.pi_pos) (half_pos hδ)
  have hu₂_lt : u₂ < Real.pi := (min_le_left _ _).trans_lt (half_lt_self Real.pi_pos)
  have hy_le_csq : ∀ u ∈ Icc 0 u₂, c ^ 2 - 2 * η u ≤ c ^ 2 := fun u hu ↦ by
    have hdist : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
    have hb := hδ_bound ⟨hu.1, hu.2.trans hu₂_lt.le⟩ hdist
    rw [hy_zero, Real.dist_eq, sub_zero] at hb; exact (abs_lt.mp hb).2.le
  set z : ℝ → ℝ := fun u ↦ (c ^ 2 - 2 * η u) ^ ((3 / 2 : ℝ))
  have hz_zero : z 0 = 0 := by simp [z, hy_zero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hz_cont : ContinuousOn z (Icc 0 Real.pi) := hy_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hz_deriv : ∀ u ∈ Ioo 0 Real.pi,
      HasDerivAt z ((3 / 2 : ℝ) *
        Real.sqrt (α + 2 * c ^ 2 * (c ^ 2 - 2 * η u) - (c ^ 2 - 2 * η u) ^ 2)) u := fun u hu ↦ by
    set y := c ^ 2 - 2 * η u; have hy_pos : 0 < y := by linarith [hlt u hu]
    have hy_deriv : HasDerivAt (fun t ↦ c ^ 2 - 2 * η t) (-2 * deriv η u) u := by
      convert (hasDerivAt_const u (c ^ 2)).sub
        ((hdiff.differentiableAt (isOpen_Ioo.mem_nhds hu)).hasDerivAt.const_mul 2) using 1; ring
    convert hy_deriv.rpow_const (Or.inl hy_pos.ne') using 1
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hderiv_eq u hu]
    have hrad : 2 * ℰ - η u ^ 2 = (α + 2 * c ^ 2 * y - y ^ 2) / 4 := by
      dsimp only [α, y]; rw [energyCrit_def]; ring
    have hrad_nn : 0 ≤ α + 2 * c ^ 2 * y - y ^ 2 := by
      have : 0 ≤ 2 * ℰ - η u ^ 2 := by
        have he := hen u hu; rw [firstIntegral_def] at he; nlinarith [sq_nonneg (deriv η u)]
      linarith
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hy_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
    dsimp only [y] at hrad hrad_nn hy_ne ⊢
    rw [hrad, Real.sqrt_div hrad_nn, hsq4]; field_simp [hy_ne]
  set Mz : ℝ := (3 / 2 : ℝ) * Real.sqrt (α + 2 * c ^ 4)
  have hMz_pos : 0 < Mz := by dsimp only [Mz]; positivity
  have hz_bounds1 : ∀ u ∈ Icc 0 u₂, (3 / 2 : ℝ) * Real.sqrt α * u ≤ z u ∧ z u ≤ Mz * u :=
    fun u hu ↦ by
      have hy_sub : ∀ x ∈ Ioo 0 u, 0 ≤ c ^ 2 - 2 * η x ∧ c ^ 2 - 2 * η x ≤ c ^ 2 := fun x hx ↦
        ⟨by linarith [hlt x ⟨hx.1, hx.2.trans_le (hu.2.trans hu₂_lt.le)⟩],
         hy_le_csq x ⟨hx.1.le, hx.2.le.trans hu.2⟩⟩
      have h1 := le_mul_sub_of_hasDerivAt (m := (3 / 2 : ℝ) * Real.sqrt α)
        hu.1 (hz_cont.mono (Icc_subset_Icc_right (hu.2.trans hu₂_lt.le)))
        (fun x hx ↦ hz_deriv x ⟨hx.1, hx.2.trans_le (hu.2.trans hu₂_lt.le)⟩) hz_zero fun x hx ↦ by
          obtain ⟨hy_nn, hy_ub⟩ := hy_sub x hx
          nlinarith [Real.sqrt_le_sqrt (by nlinarith :
            α ≤ α + 2 * c ^ 2 * (c ^ 2 - 2 * η x) - (c ^ 2 - 2 * η x) ^ 2)]
      have h2 := mul_sub_ge_of_hasDerivAt (M := Mz)
        hu.1 (hz_cont.mono (Icc_subset_Icc_right (hu.2.trans hu₂_lt.le)))
        (fun x hx ↦ hz_deriv x ⟨hx.1, hx.2.trans_le (hu.2.trans hu₂_lt.le)⟩) hz_zero fun x hx ↦ by
          obtain ⟨hy_nn, hy_ub⟩ := hy_sub x hx
          dsimp only [Mz]
          nlinarith [Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c ^ 2 - 2 * η x)] :
            α + 2 * c ^ 2 * (c ^ 2 - 2 * η x) - (c ^ 2 - 2 * η x) ^ 2 ≤ α + 2 * c ^ 4)]
      rw [sub_zero] at h1 h2; exact ⟨h1, h2⟩
  have hy_rpow : ∀ u ∈ Icc 0 u₂, c ^ 2 - 2 * η u = z u ^ ((2 : ℝ) / 3) := fun u hu ↦ by
    have hy_nn : 0 ≤ c ^ 2 - 2 * η u := by
      rcases eq_or_lt_of_le hu.1 with rfl | hgt
      · linarith [hy_zero]
      · linarith [hlt u ⟨hgt, hu.2.trans_lt hu₂_lt⟩]
    dsimp only [z]
    rw [← Real.rpow_mul hy_nn, show ((3 / 2 : ℝ) * ((2 : ℝ) / 3)) = 1 by norm_num, Real.rpow_one]
  set K : ℝ := (9 * c ^ 2 / (10 * Real.sqrt α)) * Mz ^ ((2 : ℝ) / 3)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hz_upper2 : ∀ u ∈ Icc 0 u₂,
      z u ≤ (3 / 2 : ℝ) * Real.sqrt α * u + K * u ^ ((5 : ℝ) / 3) := fun u hu ↦ by
    have h := le_of_hasDerivAt_le (f := z)
      (g := (fun x ↦ (3 / 2 : ℝ) * Real.sqrt α * x) + (fun x ↦ K * x ^ ((5 : ℝ) / 3)))
      hu.1 (hz_cont.mono (Icc_subset_Icc_right (hu.2.trans hu₂_lt.le)))
      ((by fun_prop : ContinuousOn (fun x ↦ (3 / 2 : ℝ) * Real.sqrt α * x) (Icc 0 u)).add
        ((continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr (by norm_num)).const_mul K))
      (fun x hx ↦ hz_deriv x ⟨hx.1, hx.2.trans_le (hu.2.trans hu₂_lt.le)⟩)
      (fun x hx ↦ by
        have hsum := ((hasDerivAt_id x).const_mul ((3 / 2 : ℝ) * Real.sqrt α)).add
          (((hasDerivAt_id x).rpow_const (p := (5 : ℝ) / 3) (Or.inl hx.1.ne')).const_mul K)
        rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num] at hsum; exact hsum)
      (fun x hx ↦ by
        have hx' : x ∈ Ioo 0 u₂ := ⟨hx.1, hx.2.trans_le hu.2⟩
        have hy_nn : 0 ≤ c ^ 2 - 2 * η x := by linarith [hlt x ⟨hx'.1, hx'.2.trans hu₂_lt⟩]
        have hexp : (Real.sqrt α + (c ^ 2 / Real.sqrt α) * (c ^ 2 - 2 * η x)) ^ 2 =
            α + 2 * c ^ 2 * (c ^ 2 - 2 * η x) +
              (c ^ 2 / Real.sqrt α) ^ 2 * (c ^ 2 - 2 * η x) ^ 2 := by
          calc _ = Real.sqrt α ^ 2 + 2 * Real.sqrt α * ((c ^ 2 / Real.sqrt α) * (c ^ 2 - 2 * η x)) +
                (c ^ 2 / Real.sqrt α) ^ 2 * (c ^ 2 - 2 * η x) ^ 2 := by ring
            _ = _ := by rw [Real.sq_sqrt hα.le]; field_simp [(Real.sqrt_pos.mpr hα).ne']
        have hsqrt_le : Real.sqrt (α + 2 * c ^ 2 * (c ^ 2 - 2 * η x) - (c ^ 2 - 2 * η x) ^ 2) ≤
            Real.sqrt α + (c ^ 2 / Real.sqrt α) * (c ^ 2 - 2 * η x) :=
          Real.sqrt_le_iff.mpr ⟨by positivity,
            by rw [hexp]; nlinarith [sq_nonneg (c ^ 2 - 2 * η x), sq_nonneg (c ^ 2 / Real.sqrt α)]⟩
        have hy_ub : c ^ 2 - 2 * η x ≤ Mz ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) := by
          rw [hy_rpow x (Ioo_subset_Icc_self hx'), ← Real.mul_rpow hMz_pos.le hx'.1.le]
          exact Real.rpow_le_rpow (by positivity) (hz_bounds1 x (Ioo_subset_Icc_self hx')).2
            (by norm_num)
        have hK_eq : K * (5 / 3 : ℝ) =
            (3 / 2 : ℝ) * (c ^ 2 / Real.sqrt α) * Mz ^ ((2 : ℝ) / 3) := by dsimp only [K]; ring
        dsimp only [id_eq]
        calc (3 / 2 : ℝ) * Real.sqrt (α + 2 * c ^ 2 * (c ^ 2 - 2 * η x) - (c ^ 2 - 2 * η x) ^ 2)
            ≤ (3 / 2 : ℝ) * (Real.sqrt α + (c ^ 2 / Real.sqrt α) * (c ^ 2 - 2 * η x)) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
          _ ≤ (3 / 2 : ℝ) * (Real.sqrt α +
                (c ^ 2 / Real.sqrt α) * (Mz ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3))) := by gcongr
          _ = (3 / 2 : ℝ) * Real.sqrt α * 1 + K * (1 * (5 / 3) * x ^ ((2 : ℝ) / 3)) := by
              linear_combination -x ^ ((2 : ℝ) / 3) * hK_eq)
    dsimp only [Pi.add_apply] at h
    simp only [hz_zero, mul_zero, Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0),
      add_zero, sub_zero] at h; exact h
  set A₀ : ℝ := ((3 / 2 : ℝ) * Real.sqrt α) ^ ((2 : ℝ) / 3)
  have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; positivity
  have hA₀_eq : (1 / 2 : ℝ) * A₀ = singularLeadingCoeff c ℰ := by
    refine (Real.rpow_left_inj (by linarith : (0 : ℝ) ≤ (1 / 2 : ℝ) * A₀)
      (singularLeadingCoeff_pos hℰ).le (by norm_num : (3 : ℝ) ≠ 0)).mp ?_
    have hL : ((1 / 2 : ℝ) * A₀) ^ (3 : ℝ) = (9 / 4 : ℝ) * (ℰ - energyCrit c) := by
      dsimp only [A₀]; rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul (by positivity), show ((2 : ℝ) / 3) * 3 = 2 by norm_num,
        Real.rpow_two, mul_pow, Real.sq_sqrt hα.le]; dsimp only [α]; norm_num; ring
    have hR : (singularLeadingCoeff c ℰ) ^ (3 : ℝ) = (9 / 4 : ℝ) * (ℰ - energyCrit c) := by
      unfold singularLeadingCoeff
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul hℰ_sub.le, show ((2 : ℝ) / 3) * 3 = 2 by norm_num,
        show ((1 : ℝ) / 3) * 3 = 1 by norm_num, Real.rpow_two, Real.rpow_one]; norm_num
    rw [hL, hR]
  set C : ℝ := (1 / 3 : ℝ) * A₀ * (K / ((3 / 2 : ℝ) * Real.sqrt α))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT hu₂_pos] with u hu
  have hu_pos : 0 < u := hu.1; have habs_u : |u| = u := abs_of_pos hu_pos
  set ε : ℝ := (K / ((3 / 2 : ℝ) * Real.sqrt α)) * u ^ ((2 : ℝ) / 3)
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
  have h1ε_pos : 0 < 1 + ε := by linarith
  have h123ε_pos : 0 < 1 + (2 / 3 : ℝ) * ε := by linarith
  have hsqα_pos : 0 < (3 / 2 : ℝ) * Real.sqrt α := by positivity
  have hz_factor : z u ≤ ((3 / 2 : ℝ) * Real.sqrt α * u) * (1 + ε) := by
    have hpow53 : u ^ ((5 : ℝ) / 3) = u * u ^ ((2 : ℝ) / 3) := by
      conv_lhs => rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add hu_pos, Real.rpow_one]
    have hmul : ((3 / 2 : ℝ) * Real.sqrt α * u) * (1 + ε) =
        (3 / 2 : ℝ) * Real.sqrt α * u + K * u ^ ((5 : ℝ) / 3) := by
      dsimp only [ε]; rw [hpow53]; field_simp [(Real.sqrt_pos.mpr hα).ne']
    rw [hmul]; exact hz_upper2 u (Ioo_subset_Icc_self hu)
  have hy_lb : A₀ * u ^ ((2 : ℝ) / 3) ≤ c ^ 2 - 2 * η u := by
    rw [hy_rpow u (Ioo_subset_Icc_self hu)]; dsimp only [A₀]
    rw [← Real.mul_rpow hsqα_pos.le hu_pos.le]
    exact Real.rpow_le_rpow (mul_nonneg hsqα_pos.le hu_pos.le)
      (hz_bounds1 u (Ioo_subset_Icc_self hu)).1 (by norm_num)
  have hz_nn : 0 ≤ z u :=
    le_trans (mul_nonneg hsqα_pos.le hu_pos.le) (hz_bounds1 u (Ioo_subset_Icc_self hu)).1
  have hy_ub : c ^ 2 - 2 * η u ≤ A₀ * u ^ ((2 : ℝ) / 3) * (1 + (2 / 3 : ℝ) * ε) := by
    rw [hy_rpow u (Ioo_subset_Icc_self hu)]
    calc z u ^ ((2 : ℝ) / 3) ≤ (((3 / 2 : ℝ) * Real.sqrt α * u) * (1 + ε)) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow hz_nn hz_factor (by norm_num)
      _ = A₀ * u ^ ((2 : ℝ) / 3) * (1 + ε) ^ ((2 : ℝ) / 3) := by
          rw [Real.mul_rpow (mul_nonneg hsqα_pos.le hu_pos.le) h1ε_pos.le,
            Real.mul_rpow hsqα_pos.le hu_pos.le]
      _ ≤ A₀ * u ^ ((2 : ℝ) / 3) * (1 + (2 / 3 : ℝ) * ε) := by
          have hcube : ((1 + ε) ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) ≤ (1 + (2 / 3 : ℝ) * ε) ^ (3 : ℝ) := by
            rw [← Real.rpow_mul h1ε_pos.le, show ((2 : ℝ) / 3) * 3 = (2 : ℝ) by norm_num,
              Real.rpow_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have : 0 ≤ (1 / 3 : ℝ) * ε ^ 2 + (8 / 27 : ℝ) * ε ^ 3 := by positivity
            linarith [show (1 + (2 / 3 : ℝ) * ε) ^ 3 - (1 + ε) ^ 2 =
              (1 / 3 : ℝ) * ε ^ 2 + (8 / 27 : ℝ) * ε ^ 3 by ring]
          exact mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow_iff (Real.rpow_nonneg h1ε_pos.le _) h123ε_pos.le
              (by norm_num : (0 : ℝ) < 3)).mp hcube)
            (mul_nonneg hA₀_pos.le (Real.rpow_nonneg hu_pos.le _))
  rw [show η u - (c ^ 2 / 2 - singularLeadingCoeff c ℰ * |u| ^ ((2 : ℝ) / 3)) =
      (-(1 / 2 : ℝ)) * ((c ^ 2 - 2 * η u) - A₀ * u ^ ((2 : ℝ) / 3))
      by rw [habs_u, ← hA₀_eq]; ring,
    habs_u, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _), Real.norm_eq_abs, abs_mul,
    abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), abs_of_nonneg (by linarith)]
  have hpow43 : u ^ ((2 : ℝ) / 3) * u ^ ((2 : ℝ) / 3) = u ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_add hu_pos, show (2 / 3 : ℝ) + 2 / 3 = 4 / 3 by norm_num]
  have hprod : (1 / 2 : ℝ) * (A₀ * u ^ ((2 : ℝ) / 3) * ((2 / 3 : ℝ) * ε)) =
      C * u ^ ((4 : ℝ) / 3) := by dsimp only [C, ε]; rw [← hpow43]; ring
  nlinarith

/-- Two-sided $|u|^{2/3}$ cusp asymptotic expansion (`2-3-singularity`) at $u = 0$ for any
$2\pi$-periodic singular orbit `singularOrbit c ℰ`. -/
theorem singularOrbit_cusp_expansion {c ℰ : ℝ} (hc : 0 < c) (hℰ : energyCrit c < ℰ)
    (hhalf : halfPeriodIntegral ℰ c = Real.pi) :
    (fun u ↦ singularOrbit c ℰ u -
      (c ^ 2 / 2 - singularLeadingCoeff c ℰ * |u| ^ ((2 : ℝ) / 3))) =O[nhds 0]
      (fun u ↦ |u| ^ ((4 : ℝ) / 3)) := by
  obtain ⟨h0, heven, _, _, _, _, _, _⟩ := singularOrbit_props hc hℰ
  have hexp_r0 := singularOrbit_cusp_right hc hℰ hhalf
  have hexp_l0 : (fun u ↦ singularOrbit c ℰ u -
      (c ^ 2 / 2 - singularLeadingCoeff c ℰ * |u| ^ ((2 : ℝ) / 3))) =O[nhdsWithin 0 (Iio 0)]
      (fun u ↦ |u| ^ ((4 : ℝ) / 3)) := by
    have hmap : Tendsto (fun u : ℝ ↦ -u) (nhdsWithin 0 (Iio 0)) (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by convert ((tendsto_id (α := ℝ)).neg.mono_left nhdsWithin_le_nhds) using 2 <;> simp,
         by filter_upwards [self_mem_nhdsWithin] with u hu
            simp only [mem_Iio, mem_Ioi] at hu ⊢; linarith⟩
    exact (hexp_r0.comp_tendsto hmap).congr'
      (Eventually.of_forall fun u ↦ by simp only [Function.comp_apply, heven u, abs_neg])
      (Eventually.of_forall fun u ↦ by simp only [Function.comp_apply, abs_neg])
  have hsup : (fun u ↦ singularOrbit c ℰ u -
      (c ^ 2 / 2 - singularLeadingCoeff c ℰ * |u| ^ ((2 : ℝ) / 3))) =O[nhdsWithin 0 {0}ᶜ]
      (fun u ↦ |u| ^ ((4 : ℝ) / 3)) := by
    rw [show ({(0 : ℝ)}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 by
      ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
      exact @ne_iff_lt_or_gt ℝ _ x 0, nhdsWithin_union]
    exact hexp_l0.sup hexp_r0
  obtain ⟨C, hC⟩ := hsup.bound; rw [eventually_nhdsWithin_iff] at hC
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [hC] with u hu
  rcases eq_or_ne u 0 with rfl | hne
  · simp [h0, Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0),
      Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0)]
  · exact (hu hne).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))

/-- Derivative blowup $\lim_{u \to 0^+} |\eta'(u)| = +\infty$ for any supercritical singular orbit
`singularOrbit c ℰ`. -/
lemma singularOrbit_deriv_blowup {c ℰ : ℝ} (hc : 0 < c) (hℰ : energyCrit c < ℰ) :
    Tendsto (fun u ↦ |deriv (singularOrbit c ℰ) u|) (nhdsWithin 0 (Ioi 0)) atTop := by
  obtain ⟨h0, _, hcont, _, _, _, hlt, hen⟩ := singularOrbit_props hc hℰ
  set η := singularOrbit c ℰ
  set L := halfPeriodIntegral ℰ c
  have hL_pos : 0 < L := halfPeriodIntegral_pos hc ((energyCrit_pos hc).trans hℰ)
  set α : ℝ := ℰ - energyCrit c
  have hα_pos : 0 < α := sub_pos.mpr hℰ
  have hc_num : Continuous (fun u ↦ 2 * ℰ - η u ^ 2) := by fun_prop
  have hc_den : Continuous (fun u ↦ c ^ 2 - 2 * η u) := by fun_prop
  have hnum_at0 : 2 * ℰ - η 0 ^ 2 = 2 * α := by
    dsimp only [α]; rw [h0, energyCrit_def]; ring
  have hden_at0 : c ^ 2 - 2 * η 0 = 0 := by rw [h0]; ring
  refine Filter.tendsto_atTop.mpr fun b ↦ ?_
  set B : ℝ := max b 0 + 1
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hnum_ev : ∀ᶠ u in nhdsWithin 0 (Ioi 0), α < 2 * ℰ - η u ^ 2 := by
    have hball := (hc_num.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (hnum_at0 ▸ Metric.ball_mem_nhds (2 * α) hα_pos)
    filter_upwards [hball] with u hu
    simp only [Set.mem_preimage, hnum_at0, Metric.mem_ball, Real.dist_eq] at hu
    linarith [(abs_lt.mp hu).1]
  have hden_ev : ∀ᶠ u in nhdsWithin 0 (Ioi 0), |c ^ 2 - 2 * η u| < α / B ^ 2 := by
    have hball := (hc_den.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (hden_at0 ▸ Metric.ball_mem_nhds 0 (div_pos hα_pos (sq_pos_of_pos hB_pos)))
    filter_upwards [hball] with u hu
    simpa only [Set.mem_preimage, hden_at0, Metric.mem_ball, Real.dist_eq, sub_zero] using hu
  filter_upwards [Ioo_mem_nhdsGT hL_pos, hnum_ev, hden_ev] with u hu hnum hden
  have hden_pos : 0 < c ^ 2 - 2 * η u := sub_pos.mpr (by linarith [hlt u hu])
  have hden_lt : c ^ 2 - 2 * η u < α / B ^ 2 := by
    rwa [abs_of_pos hden_pos] at hden
  have h1 := hen u hu; rw [firstIntegral_def] at h1
  have heq_mul : (c ^ 2 - 2 * η u) * (deriv η u) ^ 2 = 2 * ℰ - η u ^ 2 := by linarith
  have hB2_mul : B ^ 2 * (c ^ 2 - 2 * η u) < α := by
    linarith [(lt_div_iff₀ (sq_pos_of_pos hB_pos)).mp hden_lt]
  have hlt_sq : B ^ 2 < |deriv η u| ^ 2 := by
    rw [sq_abs]
    nlinarith [mul_lt_mul_of_pos_left hden_lt (sq_pos_of_pos hB_pos)]
  have hB_le : B ≤ |deriv η u| := by nlinarith [abs_nonneg (deriv η u)]
  exact (le_max_left b 0).trans (le_trans (by linarith) hB_le)

/-- Canonical singular $2\pi$-periodic single-lobe traveling wave $\eta(u; \mathcal{E}(c))$ for
$c \in (c_*, c_\infty)$ (`theorem-1`). -/
@[expose] noncomputable def singularWave (c u : ℝ) : ℝ := singularOrbit c (singularWaveEnergy c) u

/-- Definitional unfolding of `singularWave`. -/
theorem singularWave_def (c u : ℝ) :
    singularWave c u = singularOrbit c (singularWaveEnergy c) u := rfl

/-- Properties of `singularWave c` for $c \in (c_*, c_\infty)$: singular $2\pi$-periodic
single-lobe wave with peak height $\eta(0) = c^2 / 2$ (Remark 4) and $|u|^{2/3}$ cusp expansion
(`2-3-singularity`). -/
theorem singularWave_props {c : ℝ} (hc : c ∈ Ioo cStar cInfty) :
    IsSingularSingleLobeWave c (singularWave c) ∧ singularWave c 0 = c ^ 2 / 2 ∧
      0 < singularLeadingCoeff c (singularWaveEnergy c) ∧
      (fun u ↦ singularWave c u -
        (c ^ 2 / 2 - singularLeadingCoeff c (singularWaveEnergy c) * |u| ^ ((2 : ℝ) / 3)))
        =O[nhds 0] (fun u ↦ |u| ^ ((4 : ℝ) / 3)) := by
  have hc_pos : 0 < c := cStar_pos.trans hc.1; have hspec := singularWaveEnergy_spec hc
  have hhalf := halfPeriodIntegral_eq_pi_of_period ((energyCrit_pos hc_pos).trans hspec.1.1) hspec.2
  obtain ⟨h0, heven, hcont, hper, hanti, hode, hlt, hen⟩ := singularOrbit_props hc_pos hspec.1.1
  have hblowup := singularOrbit_deriv_blowup hc_pos hspec.1.1
  rw [hhalf] at hper hanti hode hlt hen
  exact ⟨isSingularSingleLobeWave_iff.mpr
    ⟨isSingleLobeProfile_iff.mpr ⟨hper, heven, hcont, hanti⟩, hode, hlt,
     ⟨singularWaveEnergy c, hspec.1.1, hen⟩, hblowup⟩,
    h0, singularLeadingCoeff_pos hspec.1.1, singularOrbit_cusp_expansion hc_pos hspec.1.1 hhalf⟩

/-- **Remark 2** (lines 304–307): for every $c \in (0, c_\infty)$, there exists a secondary
singular $2\pi$-periodic single-lobe traveling wave at a supercritical energy
$\mathcal{E}_{\mathrm{upper}} > \max(\mathcal{E}_*, \mathcal{E}_{**})$ satisfying the same
$|u|^{2/3}$ cusp asymptotic (`2-3-singularity`). -/
theorem remark_2_upper_singular_branch {c : ℝ} (hc : c ∈ Ioo 0 cInfty) :
    ∃ ℰ_upper > energyCrit c,
      IsSingularSingleLobeWave c (singularOrbit c ℰ_upper) ∧
      (c ∈ Ioo cStar cInfty → singularWaveEnergy c < ℰ_upper) ∧
      ∃ A > 0,
        (fun u ↦ singularOrbit c ℰ_upper u - (c ^ 2 / 2 - A * |u| ^ ((2 : ℝ) / 3))) =O[nhds 0]
          (fun u ↦ |u| ^ ((4 : ℝ) / 3)) := by
  have hEc_lt := energyCrit_lt_cStarEnergyThreshold_of_lt_cInfty hc.1 hc.2
  have hE₀_pos : 0 < cStarEnergyThreshold := (energyCrit_pos hc.1).trans hEc_lt
  have hT_low : periodFunction cStarEnergyThreshold c < 2 * Real.pi := by
    rw [← cInfty_spec_aux.2]
    exact periodFunction_strictMono_speed hE₀_pos hc.1 (cStar_pos.trans cStar_lt_cInfty) hc.2
  obtain ⟨E_high, hE_high⟩ := Filter.eventually_atTop.mp
    ((lemma_4_period_properties hc.1).2.2.2.2.1.eventually
      (eventually_gt_atTop (max (2 * Real.pi) cStarEnergyThreshold)))
  set E_hi := max E_high (cStarEnergyThreshold + 1)
  have hE_hi_gt : cStarEnergyThreshold < E_hi := lt_max_of_lt_right (by linarith)
  have hT_high : 2 * Real.pi < periodFunction E_hi c :=
    (le_max_left _ _).trans_lt (hE_high E_hi (le_max_left _ _))
  have hcont : ContinuousOn (fun E ↦ periodFunction E c) (Icc cStarEnergyThreshold E_hi) :=
    fun E hE ↦ (hasDerivAt_periodFunction_energy_sing hc.1 (hEc_lt.trans_le hE.1)).differentiableAt
      |>.continuousAt.continuousWithinAt
  obtain ⟨E_up, hE_up_mem, hE_up_eq⟩ := intermediate_value_Icc hE_hi_gt.le hcont
    ⟨hT_low.le, hT_high.le⟩
  have hE_up_gt : cStarEnergyThreshold < E_up :=
    lt_of_le_of_ne hE_up_mem.1 fun h ↦ by rw [← h] at hE_up_eq; linarith
  have hE_up_crit : energyCrit c < E_up := hEc_lt.trans hE_up_gt
  have hhalf := halfPeriodIntegral_eq_pi_of_period ((energyCrit_pos hc.1).trans hE_up_crit) hE_up_eq
  obtain ⟨_, heven, hcont_o, hper, hanti, hode, hlt, hen⟩ := singularOrbit_props hc.1 hE_up_crit
  have hblowup := singularOrbit_deriv_blowup hc.1 hE_up_crit
  rw [hhalf] at hper hanti hode hlt hen
  exact ⟨E_up, hE_up_crit, isSingularSingleLobeWave_iff.mpr ⟨isSingleLobeProfile_iff.mpr
      ⟨hper, heven, hcont_o, hanti⟩, hode, hlt, ⟨E_up, hE_up_crit, hen⟩, hblowup⟩,
    fun hc_sing ↦ (singularWaveEnergy_spec hc_sing).1.2.trans hE_up_gt,
    singularLeadingCoeff c E_up, singularLeadingCoeff_pos hE_up_crit,
    singularOrbit_cusp_expansion hc.1 hE_up_crit hhalf⟩

/-- **Remark 4** (lines 321–328): every singular single-lobe wave attains its global maximum at
$u = 0$ with peak height $\max_{u \in \mathbb{T}} \eta(u) = \eta(0) = \frac{c^2}{2}$. -/
theorem remark_4_singular_wave_peak_height {c : ℝ} {η : ℝ → ℝ}
    (hwave : IsSingularSingleLobeWave c η) :
    (∀ u : ℝ, η u ≤ η 0) ∧ sSup (Set.range η) = η 0 ∧ η 0 = c ^ 2 / 2 := by
  obtain ⟨hprof, _, hlt, ⟨ℰ, _, hen⟩, hblowup⟩ := isSingularSingleLobeWave_iff.mp hwave
  obtain ⟨hper, heven, hcont, hanti⟩ := isSingleLobeProfile_iff.mp hprof
  have hmax : ∀ u : ℝ, η u ≤ η 0 := fun u ↦ by
    obtain ⟨x, hx, heq⟩ := periodic_even_range_Icc hper heven u
    rw [heq]; exact hanti.antitoneOn ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1
  have h0_le : η 0 ≤ c ^ 2 / 2 := by
    refine le_of_tendsto (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with u hu
    exact (hlt u hu).le
  have h0 : η 0 = c ^ 2 / 2 := by
    by_contra hne
    have h0_lt : η 0 < c ^ 2 / 2 := lt_of_le_of_ne h0_le hne
    set δ : ℝ := c ^ 2 - 2 * η 0
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hc_den : Continuous (fun u ↦ c ^ 2 - 2 * η u) := by fun_prop
    have hden_ev : ∀ᶠ u in nhdsWithin 0 (Ioi 0), δ / 2 ≤ c ^ 2 - 2 * η u := by
      have hball := (hc_den.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
        (Metric.ball_mem_nhds (c ^ 2 - 2 * η 0) (half_pos hδ_pos))
      filter_upwards [hball] with u hu
      simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hu
      dsimp only [δ] at hu ⊢
      linarith [(abs_lt.mp hu).1]
    set B : ℝ := 4 * |ℰ| / δ + 1
    have hB_ge1 : 1 ≤ B := by
      dsimp only [B]
      linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg ℰ)) hδ_pos.le]
    have hioo_ev : ∀ᶠ u in nhdsWithin 0 (Ioi 0), u ∈ Ioo 0 Real.pi := Ioo_mem_nhdsGT Real.pi_pos
    have hev_bd := hioo_ev.and (hden_ev.and (hblowup (Filter.Ici_mem_atTop B)))
    obtain ⟨u, hu, hden_u, hdu_ge⟩ := hev_bd.exists
    have h1 := hen u hu; rw [firstIntegral_def] at h1
    have hsq_eq : (c ^ 2 - 2 * η u) * (deriv η u) ^ 2 = 2 * ℰ - η u ^ 2 := by linarith
    have hmul_le : (δ / 2) * (deriv η u) ^ 2 ≤ 2 * |ℰ| := by
      calc (δ / 2) * (deriv η u) ^ 2 ≤ (c ^ 2 - 2 * η u) * (deriv η u) ^ 2 :=
            mul_le_mul_of_nonneg_right hden_u (sq_nonneg _)
        _ = 2 * ℰ - η u ^ 2 := hsq_eq
        _ ≤ 2 * |ℰ| := by linarith [le_abs_self ℰ, sq_nonneg (η u)]
    have hsq_le : (deriv η u) ^ 2 ≤ 4 * |ℰ| / δ := by
      rw [le_div_iff₀ hδ_pos]; linarith
    have hB_sq : B ≤ |deriv η u| ^ 2 := by
      calc B = B * 1 := (mul_one B).symm
        _ ≤ B * B := mul_le_mul_of_nonneg_left hB_ge1 (by linarith)
        _ ≤ |deriv η u| * |deriv η u| :=
          mul_le_mul hdu_ge hdu_ge (by linarith) (abs_nonneg _)
        _ = |deriv η u| ^ 2 := (sq _).symm
    rw [sq_abs] at hB_sq
    linarith
  exact ⟨hmax, le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact hmax u))
    (le_csSup ⟨η 0, by rintro _ ⟨u, rfl⟩; exact hmax u⟩ ⟨0, rfl⟩), h0⟩

/-! ### Main Theorem 1 (`theorem-1`) -/

/-- **Theorem 1** (`theorem-1`): Existence, uniqueness, small-amplitude limit (`small-amplitude`),
critical quadratic peaked wave (`quadratic`), and $|u|^{2/3}$ cusped singular wave branch
(`2-3-singularity`) for $(c^2 - 2\eta)\eta'' - (\eta')^2 + \eta = 0$. -/
theorem theorem_1_existence_of_waves :
    cStar = Real.pi / (2 * Real.sqrt 2) ∧ cInfty ∈ Ioi cStar ∧
      ((∀ c ∈ Ioo 1 cStar, IsSmoothSingleLobeWave c (smoothWave c) ∧
          ∀ η : ℝ → ℝ, IsSmoothSingleLobeWave c η → η = smoothWave c) ∧
        Tendsto (fun c ↦ sSup (Set.range (fun u ↦ |smoothWave c u|)))
          (nhdsWithin 1 (Ioi 1)) (nhds 0)) ∧
      (∀ c ∈ Ioo cStar cInfty, IsSingularSingleLobeWave c (singularWave c) ∧
        ∃ A > 0, (fun u ↦ singularWave c u - (c ^ 2 / 2 - A * |u| ^ ((2 : ℝ) / 3))) =O[nhds 0]
          (fun u ↦ |u| ^ ((4 : ℝ) / 3))) ∧
      (IsPeakedSingleLobeWave cStar peakedProfile ∧
        (∀ u ∈ Icc (-Real.pi) Real.pi,
          peakedProfile u = (1 / 16 : ℝ) * (Real.pi ^ 2 - 4 * Real.pi * |u| + 2 * u ^ 2)) ∧
        ∀ η : ℝ → ℝ, IsPeakedSingleLobeWave cStar η → η = peakedProfile) := by
  have heven_p := (isSingleLobeProfile_iff.mp
    (isPeakedSingleLobeWave_iff.mp isPeakedSingleLobeWave_peakedProfile).1).2.1
  refine ⟨cStar_def, cStar_lt_cInfty,
    ⟨fun c hc ↦ ⟨(smoothWave_props hc).1, fun η hη ↦ smoothWave_unique hc hη⟩,
     tendsto_smoothWave_supNorm_one⟩,
    fun c hc ↦ let ⟨hwave, _, hA_pos, hexp⟩ := singularWave_props hc
      ⟨hwave, singularLeadingCoeff c (singularWaveEnergy c), hA_pos, hexp⟩,
    isPeakedSingleLobeWave_peakedProfile, fun u hu ↦ ?_, fun η hη ↦ peakedProfile_unique hη⟩
  rcases lt_or_ge u 0 with hu0 | hu0
  · rw [← heven_p u, peakedProfile_eq_of_mem_Icc ⟨by linarith, by linarith [hu.1]⟩, abs_of_neg hu0]
    ring
  · rw [peakedProfile_eq_of_mem_Icc ⟨hu0, hu.2⟩, abs_of_nonneg hu0]
end Papers.arxiv_2406_06722
