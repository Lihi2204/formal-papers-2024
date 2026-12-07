module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Maggi, Alois Herzog, Azra
   Zejnilagic, Christophe Grangeat, "Smooth Actual EIRP Control for EMF Compliance with Minimum
   Traffic Guarantees", arXiv:2404.06624 (v5), https://arxiv.org/abs/2404.06624. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.AlphaFairness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Notation

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Problem Formulation: Actual EIRP Control and $\alpha$-Fairness

This module formalizes Section II ("Problem formulation") of Lorenzo Maggi, Aloïs Herzog,
Azra Zejnilagic, and Christophe Grangeat, *Smooth Actual EIRP Control for EMF Compliance with
Minimum Traffic Guarantees* (`arXiv:2404.06624v5`).

## Main declarations

- `Papers.«arxiv-2404.06624».eirp`: Equivalent Isotropic Radiated Power
  $\mathrm{EIRP}(\phi, \theta) = P \, G(\phi, \theta)$ in direction $(\phi, \theta)$.
- `Papers.«arxiv-2404.06624».powerDensity`: Free-space power density
  $S(\phi, \theta) = \mathrm{EIRP}(\phi, \theta) / (4 \pi R^2)$ at distance $R$.
- `Papers.«arxiv-2404.06624».slotAvgEirp`, `Papers.«arxiv-2404.06624».segmentConsumption`:
  Period-averaged EIRP $\langle \mathrm{EIRP}(\phi, \theta) \rangle_t$ across sub-slots and
  period-$t$ EIRP consumption
  $c_t = \max_{(\phi, \theta) \in \mathcal{A}} \langle \mathrm{EIRP}(\phi, \theta) \rangle_t$
  over a finite angular segment $\mathcal{A}$.
- `Papers.«arxiv-2404.06624».windowSum`, `Papers.«arxiv-2404.06624».actualEirp`,
  `Papers.«arxiv-2404.06624».mem_window_iff_exists_sub`:
  Sliding-window consumption sum and average over the last $\min(t + 1, W)$ periods and
  characterization of all sliding windows containing period $t$.
- `Papers.«arxiv-2404.06624».SatisfiesEmfAt`, `Papers.«arxiv-2404.06624».SatisfiesEmf`:
  Actual EIRP compliance constraint $\frac{1}{W} \sum_{i=t-\min(t,W-1)}^t c_i \le \overline{C}$.
- `Papers.«arxiv-2404.06624».SatisfiesCapAt`, `Papers.«arxiv-2404.06624».SatisfiesCap`:
  Control capping constraint $0 \le c_t \le \gamma_t$.
- `Papers.«arxiv-2404.06624».SatisfiesMinServiceAt`,
  `Papers.«arxiv-2404.06624».SatisfiesMinService`:
  Minimum guaranteed EIRP constraint $\gamma_t \ge \rho \overline{C}$.
- `Papers.«arxiv-2404.06624».IsFeasibleTrajectory`,
  `Papers.«arxiv-2404.06624».isFeasibleTrajectory_nonvacuous`:
  Joint fulfillment of the EMF compliance, consumption cap, and minimum service constraints for
  all periods $t \ge 0$, together with an unconditional strict-slackness witness.
- `Papers.«arxiv-2404.06624».avgAlphaFair`, `Papers.«arxiv-2404.06624».expectedAvgAlphaFair`,
  `Papers.«arxiv-2404.06624».strictMonoOn_alphaUtilityReal`,
  `Papers.«arxiv-2404.06624».concaveOn_alphaUtilityReal`,
  `Papers.«arxiv-2404.06624».strictConcaveOn_alphaUtilityReal`:
  Deterministic and stochastic time-averaged $\alpha$-fairness built on the canonical
  `Optimization.alphaUtilityReal` carrier (from `PaperLib.Optimization.AlphaFairness`),
  together with monotonicity and concavity properties on $(0, \infty)$.

## Source correspondence

- Equation (1) (`EIRP_control_arxiv.tex:95`): `eirp`
- Equation (2) (`EIRP_control_arxiv.tex:99`): `powerDensity`
- Equation (`eq:c_EIRP`) (`EIRP_control_arxiv.tex:104-106`): `slotAvgEirp`, `segmentConsumption`
- Equation (`eq:EMFconstr`) (`EIRP_control_arxiv.tex:109`, Appendix A `462, 466`):
  `SatisfiesEmfAt`, `SatisfiesEmf`, `mem_window_iff_exists_sub`
- Equation (`eq:cap`) (`EIRP_control_arxiv.tex:113`): `SatisfiesCapAt`, `SatisfiesCap`
- Equation (`eq:rhoC`) (`EIRP_control_arxiv.tex:121`): `SatisfiesMinServiceAt`,
  `SatisfiesMinService`
- Equation (7) (`EIRP_control_arxiv.tex:135-141`): `Optimization.alphaUtilityReal`
- Equation (`eq:obj`) (`EIRP_control_arxiv.tex:144-145`): `avgAlphaFair`, `expectedAvgAlphaFair`,
  `IsFeasibleTrajectory`, `isFeasibleTrajectory_nonvacuous`
- Analytical properties of $f$ (`EIRP_control_arxiv.tex:150-151`):
  `Optimization.hasDerivAt_alphaUtilityReal`, `strictMonoOn_alphaUtilityReal`,
  `concaveOn_alphaUtilityReal`, `strictConcaveOn_alphaUtilityReal`
-/

public section

namespace Papers.arxiv_2404_06624

open Finset Real MeasureTheory
open scoped ProbabilityTheory

/-! ### Section II: Directional EIRP, Power Density, and Segment Consumption -/

/-- The Equivalent Isotropic Radiated Power $\mathrm{EIRP}(\phi, \theta) := P \, G(\phi, \theta)$
emitted in direction $(\phi, \theta)$ as the product of input power $P$ and antenna gain
$G(\phi, \theta)$ relative to an isotropic radiator (`EIRP_control_arxiv.tex:95`, Eq. (1)). -/
def eirp {Ω : Type*} (P : ℝ) (G : Ω → ℝ) (ω : Ω) : ℝ :=
  P * G ω

lemma eirp_def {Ω : Type*} (P : ℝ) (G : Ω → ℝ) (ω : Ω) :
    eirp P G ω = P * G ω := by rfl

@[simp]
lemma eirp_zero_power {Ω : Type*} (G : Ω → ℝ) (ω : Ω) :
    eirp 0 G ω = 0 := by
  simp [eirp]

lemma eirp_nonneg {Ω : Type*} {P : ℝ} {G : Ω → ℝ} {ω : Ω}
    (hP : 0 ≤ P) (hG : 0 ≤ G ω) : 0 ≤ eirp P G ω :=
  mul_nonneg hP hG

lemma eirp_mono_power {Ω : Type*} {P₁ P₂ : ℝ} {G : Ω → ℝ} {ω : Ω}
    (hP : P₁ ≤ P₂) (hG : 0 ≤ G ω) : eirp P₁ G ω ≤ eirp P₂ G ω :=
  mul_le_mul_of_nonneg_right hP hG

/-- The free-space power density $S(\phi, \theta) := \mathrm{EIRP}(\phi, \theta) / (4 \pi R^2)$
at distance $R$ from the antenna radiation center (`EIRP_control_arxiv.tex:99`, Eq. (2)). -/
noncomputable def powerDensity {Ω : Type*} (P : ℝ) (G : Ω → ℝ) (R : ℝ) (ω : Ω) : ℝ :=
  eirp P G ω / (4 * Real.pi * R ^ 2)

lemma powerDensity_def {Ω : Type*} (P : ℝ) (G : Ω → ℝ) (R : ℝ) (ω : Ω) :
    powerDensity P G R ω = eirp P G ω / (4 * Real.pi * R ^ 2) := by rfl

lemma powerDensity_nonneg {Ω : Type*} {P R : ℝ} {G : Ω → ℝ} {ω : Ω}
    (hP : 0 ≤ P) (hG : 0 ≤ G ω) : 0 ≤ powerDensity P G R ω := by
  rw [powerDensity_def]
  refine div_nonneg (eirp_nonneg hP hG) ?_
  positivity

/-- Recovering directional EIRP from free-space power density at any nonzero distance $R \ne 0$:
$\mathrm{EIRP}(\phi, \theta) = 4 \pi R^2 S(\phi, \theta)$. -/
theorem eirp_eq_four_pi_sq_mul_powerDensity {Ω : Type*} (P : ℝ) (G : Ω → ℝ) {R : ℝ}
    (hR : R ≠ 0) (ω : Ω) :
    4 * Real.pi * R ^ 2 * powerDensity P G R ω = eirp P G ω := by
  rw [powerDensity_def]
  have hpi : 4 * Real.pi * R ^ 2 ≠ 0 := by
    have h1 : (4 : ℝ) * Real.pi > 0 := by positivity
    have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
    exact mul_ne_zero (ne_of_gt h1) h2
  exact mul_div_cancel₀ (eirp P G ω) hpi

/-- Period-$t$ EIRP consumption $c_t := \max_{(\phi, \theta) \in \mathcal{A}}
\langle \mathrm{EIRP}(\phi, \theta) \rangle_t$ defined as the maximum period-averaged EIRP over a
nonempty finite angular segment $\mathcal{A}$ (`EIRP_control_arxiv.tex:104`, Eq. (3)). -/
def segmentConsumption {Ω : Type*} (A : Finset Ω) (hA : A.Nonempty)
    (avgEirp : ℕ → Ω → ℝ) (t : ℕ) : ℝ :=
  A.sup' hA (avgEirp t)

lemma segmentConsumption_def {Ω : Type*} (A : Finset Ω) (hA : A.Nonempty)
    (avgEirp : ℕ → Ω → ℝ) (t : ℕ) :
    segmentConsumption A hA avgEirp t = A.sup' hA (avgEirp t) := by rfl

lemma le_segmentConsumption {Ω : Type*} {A : Finset Ω} (hA : A.Nonempty)
    (avgEirp : ℕ → Ω → ℝ) (t : ℕ) {ω : Ω} (hω : ω ∈ A) :
    avgEirp t ω ≤ segmentConsumption A hA avgEirp t :=
  Finset.le_sup' (avgEirp t) hω

lemma segmentConsumption_le_iff {Ω : Type*} {A : Finset Ω} (hA : A.Nonempty)
    (avgEirp : ℕ → Ω → ℝ) (t : ℕ) (γ : ℝ) :
    segmentConsumption A hA avgEirp t ≤ γ ↔ ∀ ω ∈ A, avgEirp t ω ≤ γ :=
  Finset.sup'_le_iff hA (avgEirp t)

lemma segmentConsumption_nonneg {Ω : Type*} {A : Finset Ω} (hA : A.Nonempty)
    {avgEirp : ℕ → Ω → ℝ} {t : ℕ} (h_nonneg : ∀ ω ∈ A, 0 ≤ avgEirp t ω) :
    0 ≤ segmentConsumption A hA avgEirp t := by
  rcases hA with ⟨ω₀, hω₀⟩
  exact le_trans (h_nonneg ω₀ hω₀) (le_segmentConsumption ⟨ω₀, hω₀⟩ avgEirp t hω₀)

/-- Period-$t$ time-averaged directional EIRP
$\langle \mathrm{EIRP}(\phi, \theta) \rangle_t := \frac{1}{|S|} \sum_{s \in S}
\mathrm{EIRP}(P_{t,s}, G_{t,s})(\phi, \theta)$ averaged over a nonempty finite sub-slot index
set $S$ within period $t$ (`EIRP_control_arxiv.tex:104-106`, Eqs. (1) and (3)). -/
noncomputable def slotAvgEirp {Ω ι : Type*} (S : Finset ι) (_hS : S.Nonempty)
    (P : ℕ → ι → ℝ) (G : ℕ → ι → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (∑ s ∈ S, eirp (P t s) (G t s) ω) / (S.card : ℝ)

lemma slotAvgEirp_def {Ω ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (P : ℕ → ι → ℝ) (G : ℕ → ι → Ω → ℝ) (t : ℕ) (ω : Ω) :
    slotAvgEirp S hS P G t ω = (∑ s ∈ S, eirp (P t s) (G t s) ω) / (S.card : ℝ) := by
  rfl

lemma slotAvgEirp_nonneg {Ω ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {P : ℕ → ι → ℝ} {G : ℕ → ι → Ω → ℝ} {t : ℕ} {ω : Ω}
    (hP : ∀ s ∈ S, 0 ≤ P t s) (hG : ∀ s ∈ S, 0 ≤ G t s ω) :
    0 ≤ slotAvgEirp S hS P G t ω := by
  rw [slotAvgEirp_def]
  refine div_nonneg ?_ (Nat.cast_nonneg S.card)
  exact Finset.sum_nonneg (fun s hs ↦ eirp_nonneg (hP s hs) (hG s hs))

/-- Nonnegativity of period-$t$ EIRP consumption
$c_t = \max_{(\phi, \theta) \in \mathcal{A}} \langle \mathrm{EIRP}(\phi, \theta) \rangle_t$
when input powers and directional antenna gains are nonnegative across sub-slots $S$ and
angular segment $\mathcal{A}$ (`EIRP_control_arxiv.tex:104`, Eq. (3)). -/
lemma segmentConsumption_slotAvgEirp_nonneg {Ω ι : Type*} {A : Finset Ω} (hA : A.Nonempty)
    {S : Finset ι} (hS : S.Nonempty) {P : ℕ → ι → ℝ} {G : ℕ → ι → Ω → ℝ} {t : ℕ}
    (hP : ∀ s ∈ S, 0 ≤ P t s) (hG : ∀ ω ∈ A, ∀ s ∈ S, 0 ≤ G t s ω) :
    0 ≤ segmentConsumption A hA (slotAvgEirp S hS P G) t :=
  segmentConsumption_nonneg hA (fun ω hω ↦ slotAvgEirp_nonneg hS hP (hG ω hω))

/-- Upper bound on period-$t$ EIRP consumption
$c_t = \max_{(\phi, \theta) \in \mathcal{A}} \langle \mathrm{EIRP}(\phi, \theta) \rangle_t \le
\gamma$
whenever instantaneous directional EIRP satisfies $\mathrm{EIRP}(P_{t,s}, G_{t,s})(\phi, \theta) \le
\gamma$
across all sub-slots $s \in S$ and angles $(\phi, \theta) \in \mathcal{A}$
(`EIRP_control_arxiv.tex:104, 113`, Eqs. (3) and (5)). -/
lemma segmentConsumption_slotAvgEirp_le {Ω ι : Type*} {A : Finset Ω} (hA : A.Nonempty)
    {S : Finset ι} (hS : S.Nonempty) {P : ℕ → ι → ℝ} {G : ℕ → ι → Ω → ℝ} {t : ℕ} {γ : ℝ}
    (h_le : ∀ ω ∈ A, ∀ s ∈ S, eirp (P t s) (G t s) ω ≤ γ) :
    segmentConsumption A hA (slotAvgEirp S hS P G) t ≤ γ := by
  rw [segmentConsumption_le_iff]
  intro ω hω
  rw [slotAvgEirp_def]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [div_le_iff₀ hS_pos]
  calc ∑ s ∈ S, eirp (P t s) (G t s) ω
      ≤ ∑ _s ∈ S, γ := Finset.sum_le_sum (fun s hs ↦ h_le ω hω s hs)
    _ = (S.card : ℝ) * γ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = γ * (S.card : ℝ) := mul_comm _ _

/-! ### Sliding-Window Actual EIRP, Control Cap, and Minimum Service Constraints -/

/-- Sum of EIRP consumptions over the active sliding window
$\{t - \min(t, W - 1), \dots, t\}$ of length at most $W$ ending at period $t$
(`EIRP_control_arxiv.tex:109`, numerator of Eq. (4)). -/
def windowSum (c : ℕ → ℝ) (W t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (t - min t (W - 1)) t, c i

lemma windowSum_def (c : ℕ → ℝ) (W t : ℕ) :
    windowSum c W t = ∑ i ∈ Finset.Icc (t - min t (W - 1)) t, c i := by rfl

@[simp]
lemma windowSum_zero_time (c : ℕ → ℝ) (W : ℕ) :
    windowSum c W 0 = c 0 := by
  simp [windowSum]

/-- Reindexing the sliding-window sum backwards from period $t$:
$\sum_{i = t - \min(t, W-1)}^t c_i = \sum_{j = 0}^{\min(t, W-1)} c_{t - j}$. -/
theorem windowSum_eq_sum_Iic_sub (c : ℕ → ℝ) (W t : ℕ) :
    windowSum c W t = ∑ j ∈ Finset.Iic (min t (W - 1)), c (t - j) := by
  rw [windowSum_def]
  set m := min t (W - 1)
  have hm : m ≤ t := Nat.min_le_left t (W - 1)
  refine Finset.sum_bij (fun i _ ↦ t - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_Iic]
    omega
  · intro i₁ hi₁ i₂ hi₂ h_eq
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_Iic] at hj
    refine ⟨t - j, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    congr 1
    omega

/-- Separating the current consumption $c_t$ from the past $\min(t, W-1)$ samples in the
sliding-window sum:
$\sum_{i = t - \min(t, W-1)}^t c_i = c_t + \sum_{i = 1}^{\min(t, W-1)} c_{t - i}$. -/
theorem windowSum_eq_add_sum_Icc_sub (c : ℕ → ℝ) (W t : ℕ) :
    windowSum c W t = c t + ∑ i ∈ Finset.Icc 1 (min t (W - 1)), c (t - i) := by
  rw [windowSum_eq_sum_Iic_sub]
  set m := min t (W - 1)
  have h_disj : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 m) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_Icc]
    omega
  have h_union : Finset.Iic m = ({0} : Finset ℕ) ∪ Finset.Icc 1 m := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    omega
  rw [h_union, Finset.sum_union h_disj, Finset.sum_singleton, Nat.sub_zero]

/-- For any $k \le W - 1$ with $W \ge 1$, the sliding window ending at future period
$s = t + (W - 1 - k)$ decomposes into the past $\min(t, k)$ periods before $t$, period $t$ itself,
and the future $W - 1 - k$ periods after $t$ (`EIRP_control_arxiv.tex:463-466`). -/
theorem windowSum_future_decomp (c : ℕ → ℝ) {W t k : ℕ} (hW : 0 < W) (hk : k ≤ W - 1) :
    windowSum c W (t + (W - 1 - k)) =
      (∑ i ∈ Finset.Icc 1 (min t k), c (t - i)) + c t +
        (∑ i ∈ Finset.Icc 1 (W - 1 - k), c (t + i)) := by
  rw [windowSum_def]
  set s := t + (W - 1 - k)
  have h_start : s - min s (W - 1) = t - min t k := by omega
  rw [h_start]
  have h_le1 : t - min t k ≤ t := Nat.sub_le t (min t k)
  have h_le2 : t ≤ s := Nat.le_add_right t (W - 1 - k)
  have h_split1 : Finset.Icc (t - min t k) s =
      Finset.Ico (t - min t k) t ∪ Finset.Icc t s := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have h_disj1 : Disjoint (Finset.Ico (t - min t k) t) (Finset.Icc t s) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_Ico] at hi1
    rw [Finset.mem_Icc] at hi2
    omega
  rw [h_split1, Finset.sum_union h_disj1]
  have h_split2 : Finset.Icc t s = ({t} : Finset ℕ) ∪ Finset.Ioc t s := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc]
    omega
  have h_disj2 : Disjoint ({t} : Finset ℕ) (Finset.Ioc t s) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_Ioc]
    omega
  rw [h_split2, Finset.sum_union h_disj2, Finset.sum_singleton]
  have h_past : ∑ i ∈ Finset.Ico (t - min t k) t, c i =
      ∑ i ∈ Finset.Icc 1 (min t k), c (t - i) := by
    refine Finset.sum_bij (fun i _ ↦ t - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ hi₁ i₂ hi₂ h_eq
      rw [Finset.mem_Ico] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨t - j, ?_, ?_⟩
      · rw [Finset.mem_Ico]
        omega
      · omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      congr 1
      omega
  have h_fut : ∑ i ∈ Finset.Ioc t s, c i =
      ∑ i ∈ Finset.Icc 1 (W - 1 - k), c (t + i) := by
    refine Finset.sum_bij (fun i _ ↦ i - t) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ioc] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ hi₁ i₂ hi₂ h_eq
      rw [Finset.mem_Ioc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨t + j, ?_, ?_⟩
      · rw [Finset.mem_Ioc]
        omega
      · omega
    · intro i hi
      rw [Finset.mem_Ioc] at hi
      congr 1
      omega
  rw [h_past, h_fut, add_assoc]

/-- Period $t$ belongs to the sliding window $\{s - \min(s, W - 1), \dots, s\}$ ending at
period $s$ (for $W \ge 1$) if and only if $s = t + (W - 1 - k)$ for some $k \le W - 1$
(`EIRP_control_arxiv.tex:462, 466`, Appendix A). -/
theorem mem_window_iff_exists_sub {W : ℕ} (hW : 0 < W) (t s : ℕ) :
    t ∈ Finset.Icc (s - min s (W - 1)) s ↔ ∃ k ≤ W - 1, s = t + (W - 1 - k) := by
  rw [Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(W - 1) - (s - t), by omega, by omega⟩
  · rintro ⟨k, hk, hs⟩
    omega

/-- The actual EIRP consumption at period $t$, defined as the sliding-window average
$\frac{1}{W} \sum_{i = t - \min(t, W-1)}^t c_i$ over a window of $W$ periods
(`EIRP_control_arxiv.tex:109`, LHS of Eq. (4)). -/
noncomputable def actualEirp (c : ℕ → ℝ) (W t : ℕ) : ℝ :=
  windowSum c W t / (W : ℝ)

lemma actualEirp_def (c : ℕ → ℝ) (W t : ℕ) :
    actualEirp c W t = windowSum c W t / (W : ℝ) := by rfl

/-- Single-period actual EIRP compliance predicate at period $t$:
$\frac{1}{W} \sum_{i = t - \min(t, W-1)}^t c_i \le \overline{C}$
(`EIRP_control_arxiv.tex:109`, Eq. (4)). -/
def SatisfiesEmfAt (c : ℕ → ℝ) (C_bar : ℝ) (W t : ℕ) : Prop :=
  actualEirp c W t ≤ C_bar

/-- All-time actual EIRP compliance predicate holding for every period $t \ge 0$
(`EIRP_control_arxiv.tex:109`, Eq. (4)). -/
def SatisfiesEmf (c : ℕ → ℝ) (C_bar : ℝ) (W : ℕ) : Prop :=
  ∀ t : ℕ, SatisfiesEmfAt c C_bar W t

@[simp]
lemma satisfiesEmfAt_iff (c : ℕ → ℝ) (C_bar : ℝ) (W t : ℕ) :
    SatisfiesEmfAt c C_bar W t ↔ actualEirp c W t ≤ C_bar := by exact Iff.rfl

lemma satisfiesEmf_iff (c : ℕ → ℝ) (C_bar : ℝ) (W : ℕ) :
    SatisfiesEmf c C_bar W ↔ ∀ t : ℕ, SatisfiesEmfAt c C_bar W t := by exact Iff.rfl

/-- For positive window length $W > 0$, the actual EIRP constraint at period $t$ is equivalent to
the sliding-window sum bound $\sum_{i = t - \min(t, W-1)}^t c_i \le W \overline{C}$. -/
theorem satisfiesEmfAt_iff_windowSum_le {c : ℕ → ℝ} {C_bar : ℝ} {W t : ℕ} (hW : 0 < W) :
    SatisfiesEmfAt c C_bar W t ↔ windowSum c W t ≤ (W : ℝ) * C_bar := by
  rw [satisfiesEmfAt_iff, actualEirp_def]
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  rw [div_le_iff₀ hW_pos, mul_comm C_bar (W : ℝ)]

/-- Single-period control capping constraint $0 \le c_t \le \gamma_t$ at period $t$
(`EIRP_control_arxiv.tex:113`, Eq. (5)). -/
def SatisfiesCapAt (c γ : ℕ → ℝ) (t : ℕ) : Prop :=
  0 ≤ c t ∧ c t ≤ γ t

/-- All-time control capping constraint $0 \le c_t \le \gamma_t$ for all $t \ge 0$
(`EIRP_control_arxiv.tex:113`, Eq. (5)). -/
def SatisfiesCap (c γ : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, SatisfiesCapAt c γ t

@[simp]
lemma satisfiesCapAt_iff (c γ : ℕ → ℝ) (t : ℕ) :
    SatisfiesCapAt c γ t ↔ 0 ≤ c t ∧ c t ≤ γ t := by exact Iff.rfl

lemma satisfiesCap_iff (c γ : ℕ → ℝ) :
    SatisfiesCap c γ ↔ ∀ t : ℕ, SatisfiesCapAt c γ t := by exact Iff.rfl

/-- Single-period minimum guaranteed service level constraint $\gamma_t \ge \rho \overline{C}$
at period $t$ (`EIRP_control_arxiv.tex:121`, Eq. (6)). -/
def SatisfiesMinServiceAt (γ : ℕ → ℝ) (ρ C_bar : ℝ) (t : ℕ) : Prop :=
  ρ * C_bar ≤ γ t

/-- All-time minimum guaranteed service level constraint $\gamma_t \ge \rho \overline{C}$
for all $t \ge 0$ (`EIRP_control_arxiv.tex:121`, Eq. (6)). -/
def SatisfiesMinService (γ : ℕ → ℝ) (ρ C_bar : ℝ) : Prop :=
  ∀ t : ℕ, SatisfiesMinServiceAt γ ρ C_bar t

@[simp]
lemma satisfiesMinServiceAt_iff (γ : ℕ → ℝ) (ρ C_bar : ℝ) (t : ℕ) :
    SatisfiesMinServiceAt γ ρ C_bar t ↔ ρ * C_bar ≤ γ t := by exact Iff.rfl

lemma satisfiesMinService_iff (γ : ℕ → ℝ) (ρ C_bar : ℝ) :
    SatisfiesMinService γ ρ C_bar ↔ ∀ t : ℕ, SatisfiesMinServiceAt γ ρ C_bar t := by exact Iff.rfl

/-- Joint feasibility of a consumption-control pair $(c, \gamma)$ with respect to the actual EIRP
threshold $\overline{C}$, window length $W$, and guaranteed service ratio $\rho$, requiring
Equations (4), (5), and (6) for all periods $t \ge 0$ (`EIRP_control_arxiv.tex:145`). -/
def IsFeasibleTrajectory (c γ : ℕ → ℝ) (ρ C_bar : ℝ) (W : ℕ) : Prop :=
  SatisfiesEmf c C_bar W ∧ SatisfiesCap c γ ∧ SatisfiesMinService γ ρ C_bar

lemma isFeasibleTrajectory_iff (c γ : ℕ → ℝ) (ρ C_bar : ℝ) (W : ℕ) :
    IsFeasibleTrajectory c γ ρ C_bar W ↔
      SatisfiesEmf c C_bar W ∧ SatisfiesCap c γ ∧ SatisfiesMinService γ ρ C_bar := Iff.rfl

/-- The cautious control policy $\gamma_t := \overline{C}$ for all $t \ge 0$
(`EIRP_control_arxiv.tex:328`). -/
def cautiousControl (C_bar : ℝ) (_t : ℕ) : ℝ := C_bar

@[simp]
lemma cautiousControl_apply (C_bar : ℝ) (t : ℕ) :
    cautiousControl C_bar t = C_bar := by rfl

/-- The cautious control policy $\gamma_t = \overline{C}$ fulfills all three constraints
(Equations (4)--(6)) for any consumption sequence $0 \le c_t \le \overline{C}$ when
$\rho \le 1$, $\overline{C} \ge 0$, and $W \ge 1$ (`EIRP_control_arxiv.tex:328-329`). -/
theorem cautiousControl_isFeasibleTrajectory {c : ℕ → ℝ} {ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (hC : 0 ≤ C_bar) (hρ : ρ ≤ 1)
    (h_cap : SatisfiesCap c (cautiousControl C_bar)) :
    IsFeasibleTrajectory c (cautiousControl C_bar) ρ C_bar W := by
  rw [isFeasibleTrajectory_iff]
  refine ⟨?_, h_cap, ?_⟩
  · intro t
    rw [satisfiesEmfAt_iff_windowSum_le hW, windowSum_def]
    have h_card : (Finset.Icc (t - min t (W - 1)) t).card ≤ W := by
      rw [Nat.card_Icc]
      omega
    calc ∑ i ∈ Finset.Icc (t - min t (W - 1)) t, c i
        ≤ ∑ _i ∈ Finset.Icc (t - min t (W - 1)) t, C_bar :=
          Finset.sum_le_sum (fun i _ ↦ (h_cap i).2)
      _ = ((Finset.Icc (t - min t (W - 1)) t).card : ℝ) * C_bar := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (W : ℝ) * C_bar :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h_card) hC
  · intro t
    rw [satisfiesMinServiceAt_iff, cautiousControl_apply]
    nlinarith

/-! ### The $\alpha$-Fairness Utility Objective and Strict Monotonicity -/

/-- Finite-horizon time-averaged $\alpha$-fairness
$\frac{1}{T} \sum_{t=0}^{T-1} f^{(\alpha)}(\gamma_t)$ over horizon $T$, using the canonical
`Optimization.alphaUtilityReal` carrier from `PaperLib.Optimization.AlphaFairness`
(`EIRP_control_arxiv.tex:135-144`, Eqs. (7)--(8)). -/
noncomputable def avgAlphaFair (α : ℝ) (γ : ℕ → ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, Optimization.alphaUtilityReal α (γ t)) / (T : ℝ)

lemma avgAlphaFair_def (α : ℝ) (γ : ℕ → ℝ) (T : ℕ) :
    avgAlphaFair α γ T =
      (∑ t ∈ Finset.range T, Optimization.alphaUtilityReal α (γ t)) / (T : ℝ) := by rfl

/-- The $\alpha$-fair utility function `Optimization.alphaUtilityReal α` is strictly increasing on
$(0, \infty)$ for every $\alpha \in \mathbb{R}$ (`EIRP_control_arxiv.tex:151`: "since $f(.)$ is
increasing, higher values of the control are preferred"). Concavity on $(0, \infty)$ for
$\alpha \ge 0$ is provided upstream by `Optimization.concaveOn_Ioi_alphaUtilityReal`. -/
theorem strictMonoOn_alphaUtilityReal (α : ℝ) :
    StrictMonoOn (Optimization.alphaUtilityReal α) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
  · intro x hx
    exact (Optimization.hasDerivAt_alphaUtilityReal α hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(Optimization.hasDerivAt_alphaUtilityReal α hx).deriv]
    exact Real.rpow_pos_of_pos hx (-α)

/-- The $\alpha$-fair utility function `Optimization.alphaUtilityReal α` is concave on $(0, \infty)$
for every $\alpha \ge 0$ (`EIRP_control_arxiv.tex:150`: "Since $f(.)$ is concave, small values of
$\gamma$ are severely penalized, thus encouraging $\gamma$ to evolve smoothly over time"). -/
theorem concaveOn_alphaUtilityReal {α : ℝ} (hα : 0 ≤ α) :
    ConcaveOn ℝ (Set.Ioi 0) (Optimization.alphaUtilityReal α) :=
  Optimization.concaveOn_Ioi_alphaUtilityReal hα

/-- The $\alpha$-fair utility function `Optimization.alphaUtilityReal α` is strictly concave on
$(0, \infty)$ for every $\alpha > 0$ (`EIRP_control_arxiv.tex:150`). -/
theorem strictConcaveOn_alphaUtilityReal {α : ℝ} (hα : 0 < α) :
    StrictConcaveOn ℝ (Set.Ioi 0) (Optimization.alphaUtilityReal α) :=
  Optimization.strictConcaveOn_Ioi_alphaUtilityReal hα

/-- Finite-horizon expected time-averaged $\alpha$-fairness
$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}[f^{(\alpha)}(\gamma_t)]$ over horizon $T$ with respect
to the canonical measure $\mathbb{P}$ on $\Omega$ (`EIRP_control_arxiv.tex:144`, Eq. (8)). -/
noncomputable def expectedAvgAlphaFair {Ω : Type*} [MeasureSpace Ω]
    (α : ℝ) (γ : ℕ → Ω → ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, ∫ ω, Optimization.alphaUtilityReal α (γ t ω) ∂ℙ) / (T : ℝ)

lemma expectedAvgAlphaFair_def {Ω : Type*} [MeasureSpace Ω]
    (α : ℝ) (γ : ℕ → Ω → ℝ) (T : ℕ) :
    expectedAvgAlphaFair α γ T =
      (∑ t ∈ Finset.range T, ∫ ω, Optimization.alphaUtilityReal α (γ t ω) ∂ℙ) / (T : ℝ) := by
  rfl

/-- Linearity of expectation equates the finite-horizon expected time-averaged $\alpha$-fairness
$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}[f^{(\alpha)}(\gamma_t)]$ with the expectation of the
sample-path time average
$\mathbb{E}\!\left[\frac{1}{T} \sum_{t=0}^{T-1} f^{(\alpha)}(\gamma_t)\right]$
whenever each period utility $f^{(\alpha)}(\gamma_t)$ is integrable (`EIRP_control_arxiv.tex:144`,
Eq. (8)). -/
theorem expectedAvgAlphaFair_eq_integral_avgAlphaFair {Ω : Type*} [MeasureSpace Ω]
    (α : ℝ) (γ : ℕ → Ω → ℝ) (T : ℕ)
    (h_int : ∀ t < T, Integrable (fun ω ↦ Optimization.alphaUtilityReal α (γ t ω))) :
    expectedAvgAlphaFair α γ T = ∫ ω, avgAlphaFair α (fun t ↦ γ t ω) T ∂ℙ := by
  rw [expectedAvgAlphaFair_def]
  simp_rw [avgAlphaFair_def]
  rw [MeasureTheory.integral_div]
  congr 1
  have h_sum : ∀ s : Finset ℕ, (∀ t ∈ s, t < T) →
      Integrable (fun ω ↦ ∑ t ∈ s, Optimization.alphaUtilityReal α (γ t ω)) ∧
      (∫ ω, ∑ t ∈ s, Optimization.alphaUtilityReal α (γ t ω)) =
        ∑ t ∈ s, ∫ ω, Optimization.alphaUtilityReal α (γ t ω) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      simp
    · intro t s hts ih hsub
      have ht : t < T := hsub t (Finset.mem_insert_self t s)
      have hs : ∀ u ∈ s, u < T := fun u hu ↦ hsub u (Finset.mem_insert_of_mem hu)
      rcases ih hs with ⟨h_int_s, h_eq_s⟩
      have h_ins : (fun ω ↦ ∑ u ∈ insert t s, Optimization.alphaUtilityReal α (γ u ω)) =
          (fun ω ↦ Optimization.alphaUtilityReal α (γ t ω)) +
            (fun ω ↦ ∑ u ∈ s, Optimization.alphaUtilityReal α (γ u ω)) := by
        ext ω
        simp [Finset.sum_insert hts]
      refine ⟨?_, ?_⟩
      · rw [h_ins]
        exact (h_int t ht).add h_int_s
      · simp_rw [Finset.sum_insert hts]
        rw [MeasureTheory.integral_add (h_int t ht) h_int_s, h_eq_s]
  exact (h_sum (Finset.range T) (fun t ht ↦ Finset.mem_range.mp ht)).2.symm

/-- Monotonicity of finite-horizon time-averaged $\alpha$-fairness with respect to pointwise
dominance of positive control trajectories (`EIRP_control_arxiv.tex:144, 151`). -/
theorem avgAlphaFair_mono (α : ℝ) {γ₁ γ₂ : ℕ → ℝ} {T : ℕ}
    (hγ : ∀ t < T, 0 < γ₁ t ∧ γ₁ t ≤ γ₂ t) :
    avgAlphaFair α γ₁ T ≤ avgAlphaFair α γ₂ T := by
  rw [avgAlphaFair_def, avgAlphaFair_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg T)
  refine Finset.sum_le_sum (fun t ht ↦ ?_)
  rcases hγ t (Finset.mem_range.mp ht) with ⟨hpos, hle⟩
  exact (strictMonoOn_alphaUtilityReal α).monotoneOn
    (Set.mem_Ioi.mpr hpos) (Set.mem_Ioi.mpr (lt_of_lt_of_le hpos hle)) hle

/-- Monotonicity of finite-horizon expected time-averaged $\alpha$-fairness with respect to
pointwise dominance of positive stochastic control processes (`EIRP_control_arxiv.tex:144, 151`). -/
theorem expectedAvgAlphaFair_mono {Ω : Type*} [MeasureSpace Ω] (α : ℝ)
    {γ₁ γ₂ : ℕ → Ω → ℝ} {T : ℕ}
    (hγ : ∀ t < T, ∀ ω, 0 < γ₁ t ω ∧ γ₁ t ω ≤ γ₂ t ω)
    (h_int₁ : ∀ t < T, Integrable (fun ω ↦ Optimization.alphaUtilityReal α (γ₁ t ω)))
    (h_int₂ : ∀ t < T, Integrable (fun ω ↦ Optimization.alphaUtilityReal α (γ₂ t ω))) :
    expectedAvgAlphaFair α γ₁ T ≤ expectedAvgAlphaFair α γ₂ T := by
  rw [expectedAvgAlphaFair_def, expectedAvgAlphaFair_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg T)
  refine Finset.sum_le_sum (fun t ht ↦ ?_)
  have ht' : t < T := Finset.mem_range.mp ht
  refine MeasureTheory.integral_mono (h_int₁ t ht') (h_int₂ t ht') (fun ω ↦ ?_)
  rcases hγ t ht' ω with ⟨hpos, hle⟩
  exact (strictMonoOn_alphaUtilityReal α).monotoneOn
    (Set.mem_Ioi.mpr hpos) (Set.mem_Ioi.mpr (lt_of_lt_of_le hpos hle)) hle

/-! ### Non-Vacuity of Feasible Trajectories -/

/-- Non-vacuity and strict slackness of the joint feasibility region (`EIRP_control_arxiv.tex:145`,
Eq. (8)): for every window $W \ge 1$, horizon $T \ge 1$, threshold $\overline{C} > 0$, guaranteed
service ratio $\rho \in [0, 1)$, and fairness parameter $\alpha \in \mathbb{R}$, there exist a
consumption sequence $c$ and cautious control $\gamma_t = \overline{C} > 0$ that are jointly
feasible and satisfy $c_t < \gamma_t$ at every slot as well as strictly higher time-averaged
$\alpha$-fairness for $\gamma$ than for $c$. -/
theorem isFeasibleTrajectory_nonvacuous {W T : ℕ} (hW : 0 < W) (hT : 0 < T)
    {ρ C_bar : ℝ} (hC : 0 < C_bar) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (α : ℝ) :
    ∃ c γ : ℕ → ℝ,
      (∀ t, c t < γ t) ∧
      IsFeasibleTrajectory c γ ρ C_bar W ∧
      (∀ t, 0 < γ t) ∧
      avgAlphaFair α c T < avgAlphaFair α γ T := by
  let c₀ : ℝ := (ρ * C_bar + C_bar) / 2
  have hc₀_pos : 0 < c₀ := by
    have h1 : 0 ≤ ρ * C_bar := mul_nonneg hρ0 (le_of_lt hC)
    dsimp [c₀]
    linarith
  have hc₀_lt : c₀ < C_bar := by
    have h1 : ρ * C_bar < 1 * C_bar := mul_lt_mul_of_pos_right hρ1 hC
    dsimp [c₀]
    linarith
  refine ⟨fun _ ↦ c₀, cautiousControl C_bar, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [cautiousControl_apply]
    exact hc₀_lt
  · refine cautiousControl_isFeasibleTrajectory hW (le_of_lt hC) (le_of_lt hρ1) (fun t ↦ ?_)
    rw [satisfiesCapAt_iff, cautiousControl_apply]
    exact ⟨le_of_lt hc₀_pos, le_of_lt hc₀_lt⟩
  · intro t
    rw [cautiousControl_apply]
    exact hC
  · rw [avgAlphaFair_def, avgAlphaFair_def]
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    refine div_lt_div_of_pos_right ?_ hT_pos
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (ne_of_gt hT)) ?_
    intro t _
    rw [cautiousControl_apply]
    exact strictMonoOn_alphaUtilityReal α (Set.mem_Ioi.mpr hc₀_pos) (Set.mem_Ioi.mpr hC) hc₀_lt

end Papers.arxiv_2404_06624
