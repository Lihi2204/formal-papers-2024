module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu,
   "Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control",
   arXiv:2406.11264, https://arxiv.org/abs/2406.11264. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Domains, Essential-Supremum Norms, Parabolic Regularity, and Kernel PDE Predicates

Core mathematical domains (`kernelTriangle`, `qtOpen`, `qtClosed`, `qInftyOpen`, `qInftyClosed`),
canonical Lebesgue `L^∞` norms (`linfNorm01`, `linfNormTime`, `linfNormSpacetime`), admissible
reaction coefficients (`IsAdmissibleLambda`, `cFun`, `cUnder`), classical parabolic `C^{2,1}`
regularity (`IsC21On`), triangular kernel PDE predicates (`IsKernelKTypeSolOn`,
`IsKernelMTypeSolOn`), and Volterra integral transforms (`volterraFwd`, `volterraBwd`).

## Main declarations

* `kernelTriangle`, `kernelTriangleOpen`, `qtOpen`, `qtClosed`, `qInftyOpen`, `qInftyClosed`:
  spatial-temporal and triangular domains `D`, `D°`, `Q_T`, `\overline{Q}_T`, `Q_∞`,
  `\overline{Q}_∞`.
* `linfNorm01`, `linfNormTime`, `linfNormSpacetime`: `L^∞(0,1)`, `L^∞(0,T)`, and
  `L^∞((0,T); L^∞(0,1))` norms defined via `MeasureTheory.eLpNorm`.
* `cFun`, `cUnder`, `IsAdmissibleLambda`: admissible time-varying reaction coefficients `λ(t)` and
  uniform lower bound `cUnder λ c₀ > 0` for `c(t) = c₀ - λ(t)`.
* `spatialDeriv`, `IsC21On`: classical parabolic regularity `C^{2,1}(Q_T) ∩ C(\overline{Q}_T)`
  with continuous spatial derivative up to the Robin boundary `x = 0`.
* `IsKernelKTypeSolOn`, `IsKernelMTypeSolOn`: `C^2(D)` kernel PDE solution predicates for `(k, l)`
  and `(m, n)`.
* `volterraFwd`, `volterraBwd`, `volterraFwd01`: spatial Volterra integral transformations.

## Source correspondence

* `ISS_Dirichlet_arxiv_0617.tex` (`arXiv:2406.11264`, §1 Notation,
  §2 `(2a)-(2c)`, §3 `(3)-(4)`, `(5)-(11)`, §4 `(22)`, `(27)-(28)`, `(31)-(32)`, §5 `(34)-(36)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2406_11264

/-! ### 1. Spatial-Temporal and Triangular Domains -/

/-- Closed triangular kernel domain `D := {(x, z) ∈ ℝ² | 0 ≤ z ≤ x ≤ 1}`. -/
def kernelTriangle : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}

/-- Open interior `D° := {(x, z) ∈ ℝ² | 0 < z < x < 1}` of `kernelTriangle`. -/
def kernelTriangleOpen : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1}

/-- Open space-time cylinder `Q_T := (0, 1) × (0, T)`. -/
def qtOpen (T : ℝ) : Set (ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T

/-- Closed space-time cylinder `\overline{Q}_T := [0, 1] × [0, T]`. -/
def qtClosed (T : ℝ) : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T

/-- Global open space-time cylinder `Q_∞ := (0, 1) × (0, ∞)`. -/
def qInftyOpen : Set (ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)

/-- Global closed space-time cylinder `\overline{Q}_∞ := [0, 1] × [0, ∞)`. -/
def qInftyClosed : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)

theorem kernelTriangle_def :
    kernelTriangle = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} := by rfl

theorem kernelTriangleOpen_def :
    kernelTriangleOpen = {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1} := by rfl

theorem qtOpen_def (T : ℝ) : qtOpen T = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T := by rfl

theorem qtClosed_def (T : ℝ) : qtClosed T = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T := by rfl

theorem qInftyOpen_def : qInftyOpen = Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) := by rfl

theorem qInftyClosed_def : qInftyClosed = Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) := by rfl

@[simp]
theorem mem_kernelTriangle_iff {p : ℝ × ℝ} :
    p ∈ kernelTriangle ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 := by rfl

@[simp]
theorem mem_kernelTriangleOpen_iff {p : ℝ × ℝ} :
    p ∈ kernelTriangleOpen ↔ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 := by rfl

@[simp]
theorem mem_qtOpen_iff {T : ℝ} {p : ℝ × ℝ} :
    p ∈ qtOpen T ↔ p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) T := by rfl

@[simp]
theorem mem_qtClosed_iff {T : ℝ} {p : ℝ × ℝ} :
    p ∈ qtClosed T ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) T := by rfl

@[simp]
theorem mem_qInftyOpen_iff {p : ℝ × ℝ} :
    p ∈ qInftyOpen ↔ p.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < p.2 := by rfl

@[simp]
theorem mem_qInftyClosed_iff {p : ℝ × ℝ} :
    p ∈ qInftyClosed ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ p.2 := by rfl

/-- `kernelTriangleOpen` is open in `ℝ × ℝ`. -/
theorem isOpen_kernelTriangleOpen : IsOpen kernelTriangleOpen := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h2 : IsOpen {p : ℝ × ℝ | p.2 < p.1} := isOpen_lt continuous_snd continuous_fst
  have h3 : IsOpen {p : ℝ × ℝ | p.1 < 1} := isOpen_lt continuous_fst continuous_const
  simpa [kernelTriangleOpen_def, Set.ofPred_and] using h1.inter (h2.inter h3)

/-- `kernelTriangle` is closed in `ℝ × ℝ`. -/
theorem isClosed_kernelTriangle : IsClosed kernelTriangle := by
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h2 : IsClosed {p : ℝ × ℝ | p.2 ≤ p.1} := isClosed_le continuous_snd continuous_fst
  have h3 : IsClosed {p : ℝ × ℝ | p.1 ≤ 1} := isClosed_le continuous_fst continuous_const
  simpa [kernelTriangle_def, Set.ofPred_and] using h1.inter (h2.inter h3)

/-- `kernelTriangle` is compact. -/
theorem isCompact_kernelTriangle : IsCompact kernelTriangle := by
  have hsq : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  refine hsq.of_isClosed_subset isClosed_kernelTriangle fun p hp ↦ ?_
  rw [mem_kernelTriangle_iff] at hp
  exact ⟨⟨by linarith, hp.2.2⟩, ⟨hp.1, by linarith⟩⟩

/-- `kernelTriangle` is convex. -/
theorem convex_kernelTriangle : Convex ℝ kernelTriangle := by
  intro x hx y hy a b ha hb hab
  rw [mem_kernelTriangle_iff] at hx hy ⊢
  simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Prod.smul_fst, Prod.fst_add]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- `kernelTriangleOpen` is contained in `interior kernelTriangle`. -/
theorem kernelTriangleOpen_subset_interior :
    kernelTriangleOpen ⊆ interior kernelTriangle :=
  interior_maximal (fun _ hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩) isOpen_kernelTriangleOpen

/-- `kernelTriangle` has unique differentiation everywhere. -/
theorem uniqueDiffOn_kernelTriangle : UniqueDiffOn ℝ kernelTriangle := by
  refine uniqueDiffOn_convex convex_kernelTriangle ?_
  refine ⟨((1 / 2 : ℝ), (1 / 4 : ℝ)), kernelTriangleOpen_subset_interior ?_⟩
  simp only [mem_kernelTriangleOpen_iff]
  norm_num

/-- `kernelTriangle` is nonempty (e.g. `(0, 0) ∈ kernelTriangle`). -/
theorem kernelTriangle_nonempty : kernelTriangle.Nonempty :=
  ⟨(0, 0), by simp⟩

/-- `qtOpen T` is open. -/
theorem isOpen_qtOpen (T : ℝ) : IsOpen (qtOpen T) :=
  isOpen_Ioo.prod isOpen_Ioo

/-- `qtClosed T` is compact. -/
theorem isCompact_qtClosed (T : ℝ) : IsCompact (qtClosed T) :=
  isCompact_Icc.prod isCompact_Icc

/-- `qtOpen T ⊆ qtClosed T`. -/
theorem qtOpen_subset_qtClosed (T : ℝ) : qtOpen T ⊆ qtClosed T :=
  Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-- `qtClosed s ⊆ qtClosed T` when `s ≤ T`. -/
theorem qtClosed_mono {s T : ℝ} (hsT : s ≤ T) : qtClosed s ⊆ qtClosed T :=
  Set.prod_mono Subset.rfl (Icc_subset_Icc_right hsT)

/-- `qtOpen s ⊆ qtOpen T` when `s ≤ T`. -/
theorem qtOpen_mono {s T : ℝ} (hsT : s ≤ T) : qtOpen s ⊆ qtOpen T :=
  Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right hsT)

/-- `qtClosed T ⊆ qInftyClosed`. -/
theorem qtClosed_subset_qInftyClosed (T : ℝ) : qtClosed T ⊆ qInftyClosed :=
  Set.prod_mono Subset.rfl Icc_subset_Ici_self

/-- `qtOpen T ⊆ qInftyOpen`. -/
theorem qtOpen_subset_qInftyOpen (T : ℝ) : qtOpen T ⊆ qInftyOpen :=
  Set.prod_mono Subset.rfl Ioo_subset_Ioi_self

/-! ### 2. Essential-Supremum Norms `L^∞(0,1)`, `L^∞(0,T)`, and `L^∞((0,T); L^∞(0,1))` -/

/-- Spatial `L^∞(0, 1)` norm `‖v‖_{L^∞(0,1)} := ess sup_{x ∈ (0,1)} |v x|`. -/
def linfNorm01 (v : ℝ → ℝ) : ℝ :=
  (eLpNorm v ⊤ (volume.restrict (Ioo (0 : ℝ) 1))).toReal

/-- Temporal `L^∞(0, T)` norm `‖d‖_{L^∞(0,T)} := ess sup_{t ∈ (0,T)} |d t|`. -/
def linfNormTime (T : ℝ) (d : ℝ → ℝ) : ℝ :=
  (eLpNorm d ⊤ (volume.restrict (Ioo (0 : ℝ) T))).toReal

/-- Mixed space-time norm `‖f‖_{L^∞((0,T); L^∞(0,1))} := ess sup_{t ∈ (0,T)} ‖f[t]‖_{L^∞(0,1)}`. -/
def linfNormSpacetime (T : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  (eLpNorm (fun t ↦ linfNorm01 (fun x ↦ f (x, t))) ⊤
    (volume.restrict (Ioo (0 : ℝ) T))).toReal

theorem linfNorm01_def (v : ℝ → ℝ) :
    linfNorm01 v = (eLpNorm v ⊤ (volume.restrict (Ioo (0 : ℝ) 1))).toReal := by rfl

theorem linfNormTime_def (T : ℝ) (d : ℝ → ℝ) :
    linfNormTime T d = (eLpNorm d ⊤ (volume.restrict (Ioo (0 : ℝ) T))).toReal := by rfl

theorem linfNormSpacetime_def (T : ℝ) (f : ℝ × ℝ → ℝ) :
    linfNormSpacetime T f =
      (eLpNorm (fun t ↦ linfNorm01 (fun x ↦ f (x, t))) ⊤
        (volume.restrict (Ioo (0 : ℝ) T))).toReal := by rfl

@[simp]
theorem linfNorm01_nonneg (v : ℝ → ℝ) : 0 ≤ linfNorm01 v :=
  ENNReal.toReal_nonneg

@[simp]
theorem linfNormTime_nonneg (T : ℝ) (d : ℝ → ℝ) : 0 ≤ linfNormTime T d :=
  ENNReal.toReal_nonneg

@[simp]
theorem linfNormSpacetime_nonneg (T : ℝ) (f : ℝ × ℝ → ℝ) : 0 ≤ linfNormSpacetime T f :=
  ENNReal.toReal_nonneg

private theorem continuousOn_abs_le_eLpNorm_top_Icc {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    ∀ x ∈ Icc a b, |g x| ≤ (eLpNorm g ⊤ (volume.restrict (Ioo a b))).toReal := by
  have hmeas : AEStronglyMeasurable g (volume.restrict (Ioo a b)) :=
    (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hne : (eLpNorm g ⊤ (volume.restrict (Ioo a b))) ≠ ⊤ := by
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.2 hab.le⟩ hg.abs
    rw [eLpNorm_exponent_top hmeas]
    refine (eLpNormEssSup_lt_top_of_ae_bound (C := |g x₀|) ?_).ne
    refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ ?_
    exact hx₀ (Ioo_subset_Icc_self hy)
  intro x hx
  by_contra! hlt
  set M := (eLpNorm g ⊤ (volume.restrict (Ioo a b))).toReal
  have hM : ENNReal.ofReal M = eLpNorm g ⊤ (volume.restrict (Ioo a b)) :=
    ENNReal.ofReal_toReal hne
  have hcont_at : ContinuousWithinAt (fun y ↦ |g y|) (Icc a b) x := hg.abs x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 hcont_at (|g x| - M) (by linarith)
  have hinter : (Ioo a b ∩ Metric.ball x δ).Nonempty := by
    by_cases hx_gt : a < x
    · refine ⟨max ((a + x) / 2) (x - δ / 2), ?_, ?_⟩
      · constructor
        · exact lt_max_of_lt_left (by linarith)
        · exact max_lt (by linarith [hx.2]) (by linarith [hx.2])
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_right ((a + x) / 2) (x - δ / 2),
          max_le (show (a + x) / 2 ≤ x by linarith) (show x - δ / 2 ≤ x by linarith)]
    · have hxa : x = a := le_antisymm (not_lt.1 hx_gt) hx.1
      refine ⟨min ((a + b) / 2) (a + δ / 2), ?_, ?_⟩
      · constructor
        · exact lt_min (by linarith) (by linarith)
        · exact min_lt_of_left_lt (by linarith)
      · rw [hxa, Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [le_min (show a ≤ (a + b) / 2 by linarith)
          (show a ≤ a + δ / 2 by linarith), min_le_right ((a + b) / 2) (a + δ / 2)]
  have hopen : IsOpen (Ioo a b ∩ Metric.ball x δ) := isOpen_Ioo.inter Metric.isOpen_ball
  have hpos : 0 < volume (Ioo a b ∩ Metric.ball x δ) := hopen.measure_pos volume hinter
  have hae : ∀ᵐ y ∂(volume.restrict (Ioo a b)), ‖g y‖ₑ ≤ ENNReal.ofReal M := by
    have hM' : ENNReal.ofReal M = eLpNormEssSup g (volume.restrict (Ioo a b)) := by
      rwa [← eLpNorm_exponent_top hmeas]
    simpa [hM'] using ae_le_eLpNormEssSup (f := g) (μ := volume.restrict (Ioo a b))
  have hbad : (Ioo a b ∩ Metric.ball x δ) ⊆
      {y ∈ Ioo a b | ¬ (‖g y‖ₑ ≤ ENNReal.ofReal M)} := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    have hyIcc : y ∈ Icc a b := Ioo_subset_Icc_self hy.1
    have hdist : dist (|g y|) (|g x|) < |g x| - M := hball hyIcc hy.2
    rw [Real.dist_eq, abs_lt] at hdist
    have hgt : M < |g y| := by linarith
    rw [not_le, Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hgt)).2 hgt
  have hmeas_zero : volume.restrict (Ioo a b) {y | ¬ (‖g y‖ₑ ≤ ENNReal.ofReal M)} = 0 :=
    ae_iff.1 hae
  have hsub_zero : volume (Ioo a b ∩ Metric.ball x δ) = 0 := by
    have hle : volume (Ioo a b ∩ Metric.ball x δ) ≤
        volume.restrict (Ioo a b) {y | ¬ (‖g y‖ₑ ≤ ENNReal.ofReal M)} := by
      calc volume (Ioo a b ∩ Metric.ball x δ)
          = volume.restrict (Ioo a b) (Ioo a b ∩ Metric.ball x δ) := by
            rw [Measure.restrict_apply hopen.measurableSet, Set.inter_comm, Set.inter_assoc,
              Set.inter_self]
        _ ≤ volume.restrict (Ioo a b) {y | ¬ (‖g y‖ₑ ≤ ENNReal.ofReal M)} :=
            measure_mono fun y hy ↦ (hbad hy).2
    rw [hmeas_zero] at hle
    exact le_antisymm hle zero_le
  exact hpos.ne' hsub_zero

private theorem eLpNorm_top_Ioo_le_of_forall {a b C : ℝ} (hC : 0 ≤ C) {g : ℝ → ℝ}
    (hg : ∀ x ∈ Ioo a b, |g x| ≤ C) :
    (eLpNorm g ⊤ (volume.restrict (Ioo a b))).toReal ≤ C := by
  by_cases hmeas : AEStronglyMeasurable g (volume.restrict (Ioo a b))
  · rw [eLpNorm_exponent_top hmeas]
    have hle : eLpNormEssSup g (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal C := by
      refine eLpNormEssSup_le_of_ae_bound ?_
      refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
      simpa [Real.norm_eq_abs] using hg x hx
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hC)
  · have htop : eLpNorm g ⊤ (volume.restrict (Ioo a b)) = ⊤ := by simp [eLpNorm, hmeas]
    simpa [htop] using hC

/-- Pointwise bound on `[0, 1]` by `linfNorm01` for continuous functions. -/
theorem abs_le_linfNorm01_of_continuousOn {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |v x| ≤ linfNorm01 v :=
  continuousOn_abs_le_eLpNorm_top_Icc zero_lt_one hv x hx

/-- Upper bound for `linfNorm01` from a uniform pointwise bound on `(0, 1)`. -/
theorem linfNorm01_le_of_forall {v : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ x ∈ Ioo (0 : ℝ) 1, |v x| ≤ C) :
    linfNorm01 v ≤ C :=
  eLpNorm_top_Ioo_le_of_forall hC hv

/-- Triangle inequality for `linfNorm01` on continuous functions. -/
theorem linfNorm01_add_le {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) :
    linfNorm01 (fun x ↦ u x + v x) ≤ linfNorm01 u + linfNorm01 v := by
  refine linfNorm01_le_of_forall (add_nonneg (linfNorm01_nonneg u) (linfNorm01_nonneg v))
    fun x hx ↦ ?_
  have hx' := Ioo_subset_Icc_self hx
  exact (abs_add_le _ _).trans (add_le_add (abs_le_linfNorm01_of_continuousOn hu hx')
    (abs_le_linfNorm01_of_continuousOn hv hx'))

/-- Triangle inequality for `linfNorm01` on subtraction of continuous functions. -/
theorem linfNorm01_sub_le {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) :
    linfNorm01 (fun x ↦ u x - v x) ≤ linfNorm01 u + linfNorm01 v := by
  refine linfNorm01_le_of_forall (add_nonneg (linfNorm01_nonneg u) (linfNorm01_nonneg v))
    fun x hx ↦ ?_
  have hx' := Ioo_subset_Icc_self hx
  exact (abs_sub _ _).trans (add_le_add (abs_le_linfNorm01_of_continuousOn hu hx')
    (abs_le_linfNorm01_of_continuousOn hv hx'))

/-- Pointwise bound on `[0, T]` by `linfNormTime T` for continuous functions when `0 < T`. -/
theorem abs_le_linfNormTime_of_continuousOn {T : ℝ} (hT : 0 < T) {d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |d t| ≤ linfNormTime T d :=
  continuousOn_abs_le_eLpNorm_top_Icc hT hd t ht

/-- Upper bound for `linfNormTime T` from a uniform pointwise bound on `(0, T)`. -/
theorem linfNormTime_le_of_forall {T C : ℝ} {d : ℝ → ℝ} (hC : 0 ≤ C)
    (hd : ∀ t ∈ Ioo (0 : ℝ) T, |d t| ≤ C) :
    linfNormTime T d ≤ C :=
  eLpNorm_top_Ioo_le_of_forall hC hd

/-- Monotonicity of `linfNormTime` in the horizon `T` for bounded continuous functions. -/
theorem linfNormTime_mono {s T : ℝ} (hsT : s ≤ T) {d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc 0 T)) :
    linfNormTime s d ≤ linfNormTime T d := by
  rcases le_or_gt T 0 with hT0 | hTpos
  · have hs0 : s ≤ 0 := hsT.trans hT0
    have hI : Ioo (0 : ℝ) s = ∅ := Ioo_eq_empty (not_lt.2 hs0)
    simp [linfNormTime_def, hI]
  · refine linfNormTime_le_of_forall (linfNormTime_nonneg T d) fun t ht ↦ ?_
    exact abs_le_linfNormTime_of_continuousOn hTpos hd
      (Icc_subset_Icc_right hsT (Ioo_subset_Icc_self ht))

/-- Pointwise bound on `[0, 1] × [0, T]` by `linfNormSpacetime T` for continuous functions. -/
theorem abs_le_linfNormSpacetime_of_continuousOn {T : ℝ} (hT : 0 < T) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (qtClosed T)) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) T) :
    |f (x, t)| ≤ linfNormSpacetime T f := by
  have hslice_cont : ∀ s ∈ Icc (0 : ℝ) T, ContinuousOn (fun y ↦ f (y, s)) (Icc 0 1) := by
    intro s hs
    exact hf.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, hs⟩
  have hnorm_cont : ContinuousOn (fun s ↦ linfNorm01 (fun y ↦ f (y, s))) (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨s, hs⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hunif : UniformContinuousOn f (qtClosed T) :=
      (isCompact_qtClosed T).uniformContinuousOn_of_continuous hf
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ, hball⟩ := hunif (ε / 2) (by positivity)
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨s', hs'⟩ hss'
    rw [Subtype.dist_eq, Real.dist_eq] at hss'
    have hdiff : ∀ y ∈ Icc (0 : ℝ) 1, |f (y, s') - f (y, s)| ≤ ε / 2 := by
      intro y hy
      have hxy : dist (y, s') (y, s) < δ := by
        simpa [Prod.dist_eq, Real.dist_eq] using hss'
      exact (hball (y, s') ⟨hy, hs'⟩ (y, s) ⟨hy, hs⟩ hxy).le
    have hle1 : linfNorm01 (fun y ↦ f (y, s')) ≤ linfNorm01 (fun y ↦ f (y, s)) + ε / 2 := by
      refine linfNorm01_le_of_forall (by linarith [linfNorm01_nonneg (fun y ↦ f (y, s))])
        fun y hy ↦ ?_
      have hy' := Ioo_subset_Icc_self hy
      calc |f (y, s')| = |f (y, s) + (f (y, s') - f (y, s))| := by ring_nf
        _ ≤ |f (y, s)| + |f (y, s') - f (y, s)| := abs_add_le _ _
        _ ≤ linfNorm01 (fun y ↦ f (y, s)) + ε / 2 :=
            add_le_add (abs_le_linfNorm01_of_continuousOn (hslice_cont s hs) hy') (hdiff y hy')
    have hle2 : linfNorm01 (fun y ↦ f (y, s)) ≤ linfNorm01 (fun y ↦ f (y, s')) + ε / 2 := by
      refine linfNorm01_le_of_forall (by linarith [linfNorm01_nonneg (fun y ↦ f (y, s'))])
        fun y hy ↦ ?_
      have hy' := Ioo_subset_Icc_self hy
      calc |f (y, s)| = |f (y, s') - (f (y, s') - f (y, s))| := by ring_nf
        _ ≤ |f (y, s')| + |f (y, s') - f (y, s)| := abs_sub _ _
        _ ≤ linfNorm01 (fun y ↦ f (y, s')) + ε / 2 :=
            add_le_add (abs_le_linfNorm01_of_continuousOn (hslice_cont s' hs') hy') (hdiff y hy')
    rw [Real.dist_eq, abs_lt]
    constructor <;>
      simp only [Set.domRestrict_apply] <;>
      linarith
  have h1 : |f (x, t)| ≤ linfNorm01 (fun y ↦ f (y, t)) :=
    abs_le_linfNorm01_of_continuousOn (hslice_cont t ht) hx
  have h2 : |linfNorm01 (fun y ↦ f (y, t))| ≤ linfNormSpacetime T f :=
    continuousOn_abs_le_eLpNorm_top_Icc hT hnorm_cont t ht
  rw [abs_of_nonneg (linfNorm01_nonneg _)] at h2
  exact h1.trans h2

/-- Upper bound for `linfNormSpacetime T` from a uniform pointwise bound on `Q_T`. -/
theorem linfNormSpacetime_le_of_forall {T C : ℝ} {f : ℝ × ℝ → ℝ} (hC : 0 ≤ C)
    (hf : ∀ p ∈ qtOpen T, |f p| ≤ C) :
    linfNormSpacetime T f ≤ C := by
  refine eLpNorm_top_Ioo_le_of_forall hC fun t ht ↦ ?_
  rw [abs_of_nonneg (linfNorm01_nonneg _)]
  exact linfNorm01_le_of_forall hC fun x hx ↦ hf (x, t) ⟨hx, ht⟩

/-- Monotonicity of `linfNormSpacetime` in the horizon `T` for continuous functions. -/
theorem linfNormSpacetime_mono {s T : ℝ} (hsT : s ≤ T) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (qtClosed T)) :
    linfNormSpacetime s f ≤ linfNormSpacetime T f := by
  rcases le_or_gt T 0 with hT0 | hTpos
  · have hs0 : s ≤ 0 := hsT.trans hT0
    have hI : Ioo (0 : ℝ) s = ∅ := Ioo_eq_empty (not_lt.2 hs0)
    simp [linfNormSpacetime_def, hI]
  · refine linfNormSpacetime_le_of_forall (linfNormSpacetime_nonneg T f) fun p hp ↦ ?_
    exact abs_le_linfNormSpacetime_of_continuousOn hTpos hf (Ioo_subset_Icc_self hp.1)
      (Icc_subset_Icc_right hsT (Ioo_subset_Icc_self hp.2))

/-! ### 3. Time-Varying Reaction Coefficient and Kernel Bounds -/

/-- Shifted reaction coefficient `c(t) := c₀ - λ(t)` from `(4)`. -/
def cFun (lam : ℝ → ℝ) (c₀ t : ℝ) : ℝ := c₀ - lam t

/-- Uniform lower bound `\underline{c} := inf_{t ≥ 0} (c₀ - λ(t))` from `(4)`. -/
def cUnder (lam : ℝ → ℝ) (c₀ : ℝ) : ℝ :=
  sInf ((fun t ↦ c₀ - lam t) '' Ici (0 : ℝ))

/-- Standing assumptions on `λ : ℝ → ℝ` and design parameter `c₀ > 0` from `(2a)` and `(3)-(4)`:
`λ` is continuous on `[0, ∞)`, bounded above on `[0, ∞)`, `c₀ > 0`, and `sup_{t ≥ 0} λ(t) < c₀`. -/
def IsAdmissibleLambda (lam : ℝ → ℝ) (c₀ : ℝ) : Prop :=
  ContinuousOn lam (Ici (0 : ℝ)) ∧ BddAbove (lam '' Ici (0 : ℝ)) ∧
    0 < c₀ ∧ sSup (lam '' Ici (0 : ℝ)) < c₀

theorem cFun_def (lam : ℝ → ℝ) (c₀ t : ℝ) : cFun lam c₀ t = c₀ - lam t := by rfl

@[simp]
theorem cFun_apply (lam : ℝ → ℝ) (c₀ t : ℝ) : cFun lam c₀ t = c₀ - lam t := by rfl

theorem cUnder_def (lam : ℝ → ℝ) (c₀ : ℝ) :
    cUnder lam c₀ = sInf ((fun t ↦ c₀ - lam t) '' Ici (0 : ℝ)) := by rfl

theorem isAdmissibleLambda_def (lam : ℝ → ℝ) (c₀ : ℝ) :
    IsAdmissibleLambda lam c₀ =
      (ContinuousOn lam (Ici (0 : ℝ)) ∧ BddAbove (lam '' Ici (0 : ℝ)) ∧
        0 < c₀ ∧ sSup (lam '' Ici (0 : ℝ)) < c₀) := by rfl

@[simp]
theorem isAdmissibleLambda_iff {lam : ℝ → ℝ} {c₀ : ℝ} :
    IsAdmissibleLambda lam c₀ ↔
      ContinuousOn lam (Ici (0 : ℝ)) ∧ BddAbove (lam '' Ici (0 : ℝ)) ∧
        0 < c₀ ∧ sSup (lam '' Ici (0 : ℝ)) < c₀ := by rfl

/-- Under `IsAdmissibleLambda lam c₀`, `cUnder lam c₀ > 0`. -/
theorem IsAdmissibleLambda.cUnder_pos {lam : ℝ → ℝ} {c₀ : ℝ} (h : IsAdmissibleLambda lam c₀) :
    0 < cUnder lam c₀ := by
  have hne : ((fun t ↦ c₀ - lam t) '' Ici (0 : ℝ)).Nonempty :=
    ⟨c₀ - lam 0, 0, mem_Ici.2 le_rfl, rfl⟩
  have hsub : 0 < c₀ - sSup (lam '' Ici (0 : ℝ)) := sub_pos.2 h.2.2.2
  refine lt_of_lt_of_le hsub (le_csInf hne ?_)
  rintro _ ⟨t, ht, rfl⟩
  have hle : lam t ≤ sSup (lam '' Ici (0 : ℝ)) :=
    le_csSup h.2.1 ⟨t, ht, rfl⟩
  linarith

/-- Under `IsAdmissibleLambda lam c₀`, `cUnder lam c₀ ≤ cFun lam c₀ t` for all `t ≥ 0`. -/
theorem IsAdmissibleLambda.cUnder_le {lam : ℝ → ℝ} {c₀ : ℝ} (h : IsAdmissibleLambda lam c₀)
    {t : ℝ} (ht : 0 ≤ t) :
    cUnder lam c₀ ≤ cFun lam c₀ t := by
  refine csInf_le ?_ ⟨t, ht, rfl⟩
  refine ⟨c₀ - sSup (lam '' Ici (0 : ℝ)), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hle : lam s ≤ sSup (lam '' Ici (0 : ℝ)) := le_csSup h.2.1 ⟨s, hs, rfl⟩
  linarith

/-- Uniform supremum `max_{(x,z) ∈ D} |K(x,z)|` on `kernelTriangle`. -/
def kernelMaxNorm (K : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun p ↦ |K p|) '' kernelTriangle)

theorem kernelMaxNorm_def (K : ℝ × ℝ → ℝ) :
    kernelMaxNorm K = sSup ((fun p ↦ |K p|) '' kernelTriangle) := by rfl

@[simp]
theorem kernelMaxNorm_nonneg (K : ℝ × ℝ → ℝ) : 0 ≤ kernelMaxNorm K := by
  by_cases hbdd : BddAbove ((fun p ↦ |K p|) '' kernelTriangle)
  · exact le_csSup_of_le hbdd ⟨(0, 0), by simp, rfl⟩ (abs_nonneg _)
  · simp [kernelMaxNorm_def, Real.sSup_of_not_bddAbove hbdd]

/-- For a function continuous on `kernelTriangle`, `|K p| ≤ kernelMaxNorm K` for all `p ∈ D`. -/
theorem abs_le_kernelMaxNorm_of_continuousOn {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K kernelTriangle) {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    |K p| ≤ kernelMaxNorm K := by
  have hbdd : BddAbove ((fun q ↦ |K q|) '' kernelTriangle) :=
    (isCompact_kernelTriangle.image_of_continuousOn hK.abs).bddAbove
  exact le_csSup hbdd ⟨p, hp, rfl⟩

/-! ### 4. Classical Parabolic Regularity and Kernel PDE Predicates -/

/-- Spatial derivative `u_x(x, t)` computed within `[0, ∞)` so that `x = 0` gives the
right-hand Robin boundary derivative and `x ∈ (0, 1)` agrees with `partialFst u (x, t)`. -/
def spatialDeriv (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  derivWithin (fun x ↦ u (x, p.2)) (Ici (0 : ℝ)) p.1

theorem spatialDeriv_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    spatialDeriv u p = derivWithin (fun x ↦ u (x, p.2)) (Ici (0 : ℝ)) p.1 := by rfl

@[simp]
theorem spatialDeriv_eq_partialFst {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hx : 0 < p.1) :
    spatialDeriv u p = partialFst u p := by
  rw [spatialDeriv_def, partialFst_def]
  exact derivWithin_of_mem_nhds (Ici_mem_nhds hx)

/-- Classical parabolic regularity `C^{2,1}(Q_T) ∩ C(\overline{Q}_T)` together with continuity
of the first spatial derivative up to the Robin boundary `[0, 1) × (0, T)`. -/
def IsC21On (u : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  ContinuousOn u (qtClosed T) ∧
    (∀ p ∈ qtOpen T, DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1) ∧
    ContinuousOn (partialFst u) (qtOpen T) ∧
    (∀ p ∈ qtOpen T, DifferentiableAt ℝ (fun x ↦ partialFst u (x, p.2)) p.1) ∧
    ContinuousOn (partialFst (partialFst u)) (qtOpen T) ∧
    (∀ p ∈ qtOpen T, DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2) ∧
    ContinuousOn (partialSnd u) (qtOpen T) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, DifferentiableWithinAt ℝ (fun x ↦ u (x, t)) (Ici (0 : ℝ)) 0) ∧
    ContinuousOn (spatialDeriv u) (Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T)

theorem isC21On_def (u : ℝ × ℝ → ℝ) (T : ℝ) :
    IsC21On u T =
      (ContinuousOn u (qtClosed T) ∧
        (∀ p ∈ qtOpen T, DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1) ∧
        ContinuousOn (partialFst u) (qtOpen T) ∧
        (∀ p ∈ qtOpen T, DifferentiableAt ℝ (fun x ↦ partialFst u (x, p.2)) p.1) ∧
        ContinuousOn (partialFst (partialFst u)) (qtOpen T) ∧
        (∀ p ∈ qtOpen T, DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2) ∧
        ContinuousOn (partialSnd u) (qtOpen T) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, DifferentiableWithinAt ℝ (fun x ↦ u (x, t)) (Ici (0 : ℝ)) 0) ∧
        ContinuousOn (spatialDeriv u) (Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T)) := by rfl

@[simp]
theorem isC21On_iff {u : ℝ × ℝ → ℝ} {T : ℝ} :
    IsC21On u T ↔
      ContinuousOn u (qtClosed T) ∧
        (∀ p ∈ qtOpen T, DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1) ∧
        ContinuousOn (partialFst u) (qtOpen T) ∧
        (∀ p ∈ qtOpen T, DifferentiableAt ℝ (fun x ↦ partialFst u (x, p.2)) p.1) ∧
        ContinuousOn (partialFst (partialFst u)) (qtOpen T) ∧
        (∀ p ∈ qtOpen T, DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2) ∧
        ContinuousOn (partialSnd u) (qtOpen T) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, DifferentiableWithinAt ℝ (fun x ↦ u (x, t)) (Ici (0 : ℝ)) 0) ∧
        ContinuousOn (spatialDeriv u) (Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) := by rfl

/-- Restriction of `IsC21On` to a smaller positive horizon `0 < s ≤ T`. -/
theorem IsC21On.mono {u : ℝ × ℝ → ℝ} {s T : ℝ} (hu : IsC21On u T) (hsT : s ≤ T) :
    IsC21On u s := by
  rw [isC21On_iff] at hu ⊢
  refine ⟨hu.1.mono (qtClosed_mono hsT), fun p hp ↦ hu.2.1 p (qtOpen_mono hsT hp),
    hu.2.2.1.mono (qtOpen_mono hsT), fun p hp ↦ hu.2.2.2.1 p (qtOpen_mono hsT hp),
    hu.2.2.2.2.1.mono (qtOpen_mono hsT), fun p hp ↦ hu.2.2.2.2.2.1 p (qtOpen_mono hsT hp),
    hu.2.2.2.2.2.2.1.mono (qtOpen_mono hsT),
    fun t ht ↦ hu.2.2.2.2.2.2.2.1 t (Ioo_subset_Ioo_right hsT ht),
    hu.2.2.2.2.2.2.2.2.mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right hsT))⟩

/-- Within-`D` first partial derivatives `K_x` computed from `fderivWithin ℝ K D`,
completely independent of values of `K` outside `kernelTriangle`. -/
def triPartialFst (K : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ K kernelTriangle p (1, 0)

/-- Within-`D` second-coordinate derivative `K_z` computed from `fderivWithin ℝ K D`. -/
def triPartialSnd (K : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ K kernelTriangle p (0, 1)

theorem triPartialFst_def (K : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    triPartialFst K p = fderivWithin ℝ K kernelTriangle p (1, 0) := by rfl

theorem triPartialSnd_def (K : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    triPartialSnd K p = fderivWithin ℝ K kernelTriangle p (0, 1) := by rfl

/-- `C^2(D)` solution predicate for kernel PDEs `(5)` and `(10)` (`k` and `l`):
`K_{xx} - K_{zz} = μ K` on `D`, `d/dx K(x, x) = diagCoeff`, `K_z(x, 0) = q K(x, 0)`,
and `K(0, 0) = 0`. -/
def IsKernelKTypeSolOn (μ diagCoeff q : ℝ) (K : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 K kernelTriangle ∧
    (∀ p ∈ kernelTriangle,
      triPartialFst (triPartialFst K) p - triPartialSnd (triPartialSnd K) p = μ * K p) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      triPartialFst K (x, x) + triPartialSnd K (x, x) = diagCoeff) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, triPartialSnd K (x, 0) = q * K (x, 0)) ∧
    K (0, 0) = 0

theorem isKernelKTypeSolOn_def (μ diagCoeff q : ℝ) (K : ℝ × ℝ → ℝ) :
    IsKernelKTypeSolOn μ diagCoeff q K =
      (ContDiffOn ℝ 2 K kernelTriangle ∧
        (∀ p ∈ kernelTriangle,
          triPartialFst (triPartialFst K) p - triPartialSnd (triPartialSnd K) p = μ * K p) ∧
        (∀ x ∈ Icc (0 : ℝ) 1,
          triPartialFst K (x, x) + triPartialSnd K (x, x) = diagCoeff) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, triPartialSnd K (x, 0) = q * K (x, 0)) ∧
        K (0, 0) = 0) := by rfl

@[simp]
theorem isKernelKTypeSolOn_iff {μ diagCoeff q : ℝ} {K : ℝ × ℝ → ℝ} :
    IsKernelKTypeSolOn μ diagCoeff q K ↔
      ContDiffOn ℝ 2 K kernelTriangle ∧
        (∀ p ∈ kernelTriangle,
          triPartialFst (triPartialFst K) p - triPartialSnd (triPartialSnd K) p = μ * K p) ∧
        (∀ x ∈ Icc (0 : ℝ) 1,
          triPartialFst K (x, x) + triPartialSnd K (x, x) = diagCoeff) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, triPartialSnd K (x, 0) = q * K (x, 0)) ∧
        K (0, 0) = 0 := by rfl

/-- `C^2(D)` solution predicate for observer kernel PDEs `(22)` and `(31)` (`m` and `n`):
`M_{xx} - M_{zz} = μ M` on `D`, `d/dx M(x, x) = diagCoeff`, and `M(1, z) = 0`. -/
def IsKernelMTypeSolOn (μ diagCoeff : ℝ) (M : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 M kernelTriangle ∧
    (∀ p ∈ kernelTriangle,
      triPartialFst (triPartialFst M) p - triPartialSnd (triPartialSnd M) p = μ * M p) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      triPartialFst M (x, x) + triPartialSnd M (x, x) = diagCoeff) ∧
    (∀ z ∈ Icc (0 : ℝ) 1, M (1, z) = 0)

theorem isKernelMTypeSolOn_def (μ diagCoeff : ℝ) (M : ℝ × ℝ → ℝ) :
    IsKernelMTypeSolOn μ diagCoeff M =
      (ContDiffOn ℝ 2 M kernelTriangle ∧
        (∀ p ∈ kernelTriangle,
          triPartialFst (triPartialFst M) p - triPartialSnd (triPartialSnd M) p = μ * M p) ∧
        (∀ x ∈ Icc (0 : ℝ) 1,
          triPartialFst M (x, x) + triPartialSnd M (x, x) = diagCoeff) ∧
        (∀ z ∈ Icc (0 : ℝ) 1, M (1, z) = 0)) := by rfl

@[simp]
theorem isKernelMTypeSolOn_iff {μ diagCoeff : ℝ} {M : ℝ × ℝ → ℝ} :
    IsKernelMTypeSolOn μ diagCoeff M ↔
      ContDiffOn ℝ 2 M kernelTriangle ∧
        (∀ p ∈ kernelTriangle,
          triPartialFst (triPartialFst M) p - triPartialSnd (triPartialSnd M) p = μ * M p) ∧
        (∀ x ∈ Icc (0 : ℝ) 1,
          triPartialFst M (x, x) + triPartialSnd M (x, x) = diagCoeff) ∧
        (∀ z ∈ Icc (0 : ℝ) 1, M (1, z) = 0) := by rfl

/-! ### 5. Spatial Volterra Integral Transforms -/

/-- Forward Volterra transform `w(x, t) := u(x, t) - ∫_0^x K(x, z) u(z, t) dz`. -/
def volterraFwd (K : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p - ∫ z in (0 : ℝ)..p.1, K (p.1, z) * u (z, p.2)

/-- Inverse Volterra transform `u(x, t) := w(x, t) + ∫_0^x L(x, z) w(z, t) dz`. -/
def volterraBwd (L : ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  w p + ∫ z in (0 : ℝ)..p.1, L (p.1, z) * w (z, p.2)

/-- Spatial-only forward Volterra transform `w₀(x) := u₀(x) - ∫_0^x K(x, z) u₀(z) dz`. -/
def volterraFwd01 (K : ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  u₀ x - ∫ z in (0 : ℝ)..x, K (x, z) * u₀ z

/-- Spatial-only inverse Volterra transform `u₀(x) := w₀(x) + ∫_0^x L(x, z) w₀(z) dz`. -/
def volterraBwd01 (L : ℝ × ℝ → ℝ) (w₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  w₀ x + ∫ z in (0 : ℝ)..x, L (x, z) * w₀ z

theorem volterraFwd_def (K u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    volterraFwd K u p = u p - ∫ z in (0 : ℝ)..p.1, K (p.1, z) * u (z, p.2) := by rfl

@[simp]
theorem volterraFwd_apply (K u : ℝ × ℝ → ℝ) (x t : ℝ) :
    volterraFwd K u (x, t) = u (x, t) - ∫ z in (0 : ℝ)..x, K (x, z) * u (z, t) := by rfl

theorem volterraBwd_def (L w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    volterraBwd L w p = w p + ∫ z in (0 : ℝ)..p.1, L (p.1, z) * w (z, p.2) := by rfl

@[simp]
theorem volterraBwd_apply (L w : ℝ × ℝ → ℝ) (x t : ℝ) :
    volterraBwd L w (x, t) = w (x, t) + ∫ z in (0 : ℝ)..x, L (x, z) * w (z, t) := by rfl

theorem volterraFwd01_def (K : ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    volterraFwd01 K u₀ x = u₀ x - ∫ z in (0 : ℝ)..x, K (x, z) * u₀ z := by rfl

@[simp]
theorem volterraFwd01_apply (K : ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    volterraFwd01 K u₀ x = u₀ x - ∫ z in (0 : ℝ)..x, K (x, z) * u₀ z := by rfl

theorem volterraBwd01_def (L : ℝ × ℝ → ℝ) (w₀ : ℝ → ℝ) (x : ℝ) :
    volterraBwd01 L w₀ x = w₀ x + ∫ z in (0 : ℝ)..x, L (x, z) * w₀ z := by rfl

@[simp]
theorem volterraBwd01_apply (L : ℝ × ℝ → ℝ) (w₀ : ℝ → ℝ) (x : ℝ) :
    volterraBwd01 L w₀ x = w₀ x + ∫ z in (0 : ℝ)..x, L (x, z) * w₀ z := by rfl

/-- `L^∞(0, 1)` bound for the forward Volterra transform:
`‖volterraFwd01 K u₀‖_{L^∞(0,1)} ≤ (1 + kernelMaxNorm K) * ‖u₀‖_{L^∞(0,1)}`. -/
theorem linfNorm01_volterraFwd01_le {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K kernelTriangle)
    {u₀ : ℝ → ℝ} (hu₀ : ContinuousOn u₀ (Icc 0 1)) :
    linfNorm01 (volterraFwd01 K u₀) ≤ (1 + kernelMaxNorm K) * linfNorm01 u₀ := by
  refine linfNorm01_le_of_forall
    (mul_nonneg (by linarith [kernelMaxNorm_nonneg K]) (linfNorm01_nonneg u₀)) fun x hx ↦ ?_
  have hx' := Ioo_subset_Icc_self hx
  have hbound : ∀ z ∈ Icc (0 : ℝ) x, ‖K (x, z) * u₀ z‖ ≤ kernelMaxNorm K * linfNorm01 u₀ := by
    intro z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_le_kernelMaxNorm_of_continuousOn hK ⟨hz.1, hz.2, hx'.2⟩)
      (abs_le_linfNorm01_of_continuousOn hu₀ ⟨hz.1, hz.2.trans hx'.2⟩)
      (abs_nonneg _) (kernelMaxNorm_nonneg K)
  have hInt : |∫ z in (0 : ℝ)..x, K (x, z) * u₀ z| ≤ kernelMaxNorm K * linfNorm01 u₀ * x := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
      (C := kernelMaxNorm K * linfNorm01 u₀) fun z hz ↦ by
        rw [Set.uIoc_of_le hx'.1] at hz
        exact hbound z ⟨hz.1.le, hz.2⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx'.1] at hle
    exact hle
  have hInt' : |∫ z in (0 : ℝ)..x, K (x, z) * u₀ z| ≤ kernelMaxNorm K * linfNorm01 u₀ :=
    hInt.trans (mul_le_of_le_one_right (mul_nonneg (kernelMaxNorm_nonneg K) (linfNorm01_nonneg u₀))
      hx'.2)
  rw [volterraFwd01_apply]
  calc |u₀ x - ∫ z in (0 : ℝ)..x, K (x, z) * u₀ z|
      ≤ |u₀ x| + |∫ z in (0 : ℝ)..x, K (x, z) * u₀ z| := abs_sub _ _
    _ ≤ linfNorm01 u₀ + kernelMaxNorm K * linfNorm01 u₀ :=
        add_le_add (abs_le_linfNorm01_of_continuousOn hu₀ hx') hInt'
    _ = (1 + kernelMaxNorm K) * linfNorm01 u₀ := by ring

/-- `L^∞(0, 1)` bound for the inverse Volterra transform:
`‖volterraBwd01 L w₀‖_{L^∞(0,1)} ≤ (1 + kernelMaxNorm L) * ‖w₀‖_{L^∞(0,1)}`. -/
theorem linfNorm01_volterraBwd01_le {L : ℝ × ℝ → ℝ} (hL : ContinuousOn L kernelTriangle)
    {w₀ : ℝ → ℝ} (hw₀ : ContinuousOn w₀ (Icc 0 1)) :
    linfNorm01 (volterraBwd01 L w₀) ≤ (1 + kernelMaxNorm L) * linfNorm01 w₀ := by
  refine linfNorm01_le_of_forall
    (mul_nonneg (by linarith [kernelMaxNorm_nonneg L]) (linfNorm01_nonneg w₀)) fun x hx ↦ ?_
  have hx' := Ioo_subset_Icc_self hx
  have hbound : ∀ z ∈ Icc (0 : ℝ) x, ‖L (x, z) * w₀ z‖ ≤ kernelMaxNorm L * linfNorm01 w₀ := by
    intro z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_le_kernelMaxNorm_of_continuousOn hL ⟨hz.1, hz.2, hx'.2⟩)
      (abs_le_linfNorm01_of_continuousOn hw₀ ⟨hz.1, hz.2.trans hx'.2⟩)
      (abs_nonneg _) (kernelMaxNorm_nonneg L)
  have hInt : |∫ z in (0 : ℝ)..x, L (x, z) * w₀ z| ≤ kernelMaxNorm L * linfNorm01 w₀ * x := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
      (C := kernelMaxNorm L * linfNorm01 w₀) fun z hz ↦ by
        rw [Set.uIoc_of_le hx'.1] at hz
        exact hbound z ⟨hz.1.le, hz.2⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx'.1] at hle
    exact hle
  have hInt' : |∫ z in (0 : ℝ)..x, L (x, z) * w₀ z| ≤ kernelMaxNorm L * linfNorm01 w₀ :=
    hInt.trans (mul_le_of_le_one_right (mul_nonneg (kernelMaxNorm_nonneg L) (linfNorm01_nonneg w₀))
      hx'.2)
  rw [volterraBwd01_apply]
  calc |w₀ x + ∫ z in (0 : ℝ)..x, L (x, z) * w₀ z|
      ≤ |w₀ x| + |∫ z in (0 : ℝ)..x, L (x, z) * w₀ z| := abs_add_le _ _
    _ ≤ linfNorm01 w₀ + kernelMaxNorm L * linfNorm01 w₀ :=
        add_le_add (abs_le_linfNorm01_of_continuousOn hw₀ hx') hInt'
    _ = (1 + kernelMaxNorm L) * linfNorm01 w₀ := by ring

end Papers.arxiv_2406_11264
