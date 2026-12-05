module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v1),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.BorsukUlam.KuhnParity
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

/-!
# Shared Definitions and Nonlinear Width Foundations for `arXiv:2405.15992v1`

This module defines the canonical shared carriers and approximation-theoretic quantities used
throughout the formalization of Kovachki, Lanthaler, and Mhaskar (`arXiv:2405.15992v1`):

* Continuous nonlinear $n$-widths `contNonlinearWidth` ($d_n(K)_X$) and sampling nonlinear
  $n$-widths `samplingNonlinearWidth` ($s_n(K)_X$), defined via extended-nonnegative-real lattice
  extrema `eContNonlinearWidth` and `eSamplingNonlinearWidth` so unbounded decoders contribute `⊤`
  rather than totalized `0`.
* The DeVore–Howard–Micchelli Bernstein-width lower bound `bernstein_le_contNonlinearWidth`
  proved under standard Lean axioms from the combinatorial Borsuk–Ulam theorem
  `no_antipodal_map_sphere_succ`.
* Finite-dimensional cube domains `unitCube` and `unitOpenCube`, multi-index coordinate partial
  derivatives `multiPartialDeriv`, $C^k$ spaces and unit balls on $[0,1]^d$ and $\mathbb{R}^d$,
  Adams–Fournier multi-index Sobolev norms on `TauCeti.Wkp` and Gaussian-weighted Sobolev balls on
  `ProbabilityTheory.stdGaussian`.
* Infinite-dimensional Fréchet $C^k(\mathcal{X})$ norms and trace unit balls `ckTraceUnitBall`,
  together with $M$-bounded biorthogonal systems `IsBoundedBiorthogonalSystem` and
  $\alpha$-hypercubes `ContainsAlphaHypercubes`.

## Main declarations

* `Papers.«arxiv-2405.15992».contNonlinearWidth`,
  `Papers.«arxiv-2405.15992».samplingNonlinearWidth`
* `Papers.«arxiv-2405.15992».contNonlinearWidth_le_samplingNonlinearWidth_of_continuousOn`,
  `Papers.«arxiv-2405.15992».bernstein_le_contNonlinearWidth`
* `Papers.«arxiv-2405.15992».unitCube`, `Papers.«arxiv-2405.15992».unitOpenCube`,
  `Papers.«arxiv-2405.15992».multiIndexFinset`, `Papers.«arxiv-2405.15992».multiPartialDeriv`
* `Papers.«arxiv-2405.15992».ckCubeUnitBall`, `Papers.«arxiv-2405.15992».ckZeroCubeUnitBall`,
  `Papers.«arxiv-2405.15992».ckRdUnitBall`, `Papers.«arxiv-2405.15992».wkpMultiUnitBall`,
  `Papers.«arxiv-2405.15992».gaussianWkpUnitBallLp`
* `Papers.«arxiv-2405.15992».MemCkUnitBall`, `Papers.«arxiv-2405.15992».ckTraceUnitBall`,
  `Papers.«arxiv-2405.15992».IsBoundedBiorthogonalSystem`,
  `Papers.«arxiv-2405.15992».ContainsAlphaHypercubes`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v1`):
  - Section 2.1 (lines 140–150): continuous nonlinear $n$-width $d_n(K)_X$, sampling nonlinear
    $n$-width $s_n(K)_X$, and inequality $s_n(K)_X \ge d_n(K)_X$ under $X$-continuous point
    evaluation.
  - Section 2.3 (lines 275–301) and Appendix A (`sec:notation`, lines 854–909): function and
    Fréchet $C^k$ spaces, trace unit balls $\mathcal{U}(C^k(\mathcal{K}))$, $M$-bounded
    biorthogonal systems, and $\alpha$-hypercubes.
  - Appendix C.1.3 (line 1156): Bernstein-width lower bound on $d_n(K)_X$ citing DeVore, Howard,
    and Micchelli (1989), Theorem 3.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff Topology BoundedContinuousFunction

/-! ### Continuous and Sampling Nonlinear $n$-Widths -/

/-- Point-evaluation encoding vector $\delta_z(f) = (f(z_1), \dots, f(z_n)) \in \mathbb{R}^n$
induced by a point-evaluation map `eval : X → Ω → ℝ` and sample tuple `z : Fin n → Ω`. -/
def sampleEvalVec {X Ω : Type*} (eval : X → Ω → ℝ) {n : ℕ} (z : Fin n → Ω) (f : X) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ eval f (z i))

theorem sampleEvalVec_def {X Ω : Type*} (eval : X → Ω → ℝ) {n : ℕ} (z : Fin n → Ω) (f : X) :
    sampleEvalVec eval z f = WithLp.toLp 2 (fun i : Fin n ↦ eval f (z i)) := by rfl

@[simp]
theorem sampleEvalVec_apply {X Ω : Type*} (eval : X → Ω → ℝ) {n : ℕ} (z : Fin n → Ω)
    (f : X) (i : Fin n) :
    (sampleEvalVec eval z f) i = eval f (z i) := by rfl

theorem sampleEvalVec_eq_of_forall_eq {X Ω : Type*} {eval : X → Ω → ℝ} {n : ℕ} {z : Fin n → Ω}
    {f g : X} (h : ∀ i : Fin n, eval f (z i) = eval g (z i)) :
    sampleEvalVec eval z f = sampleEvalVec eval z g := by
  ext i
  exact h i

section NonlinearWidths

variable {X Ω : Type*} [PseudoMetricSpace X]

/-- Extended worst-case reconstruction error of `(enc, dec)` over `K : Set X`. -/
def eWorstError {Z : Type*} (K : Set X) (enc : X → Z) (dec : Z → X) : ℝ≥0∞ :=
  ⨆ f ∈ K, edist f (dec (enc f))

theorem eWorstError_def {Z : Type*} (K : Set X) (enc : X → Z) (dec : Z → X) :
    eWorstError K enc dec = ⨆ f ∈ K, edist f (dec (enc f)) := by rfl

@[simp]
theorem eWorstError_empty {Z : Type*} (enc : X → Z) (dec : Z → X) :
    eWorstError (∅ : Set X) enc dec = 0 := by
  simp [eWorstError]

theorem edist_le_eWorstError {Z : Type*} {K : Set X} {enc : X → Z} {dec : Z → X}
    {f : X} (hf : f ∈ K) :
    edist f (dec (enc f)) ≤ eWorstError K enc dec :=
  le_biSup (fun g ↦ edist g (dec (enc g))) hf

theorem eWorstError_le_of_forall_dist_le {Z : Type*} {K : Set X} {enc : X → Z} {dec : Z → X}
    {r : ℝ} (h : ∀ f ∈ K, dist f (dec (enc f)) ≤ r) :
    eWorstError K enc dec ≤ ENNReal.ofReal r := by
  refine iSup₂_le fun f hf ↦ ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (h f hf)

/-- Extended continuous nonlinear $n$-width of `K : Set X`, taking the infimum over encoders
`enc : X → EuclideanSpace ℝ (Fin n)` continuous on `K` and arbitrary decoders
`dec : EuclideanSpace ℝ (Fin n) → X`. -/
def eContNonlinearWidth (K : Set X) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (enc : {E : X → EuclideanSpace ℝ (Fin n) // ContinuousOn E K})
    (dec : EuclideanSpace ℝ (Fin n) → X), eWorstError K enc.1 dec

theorem eContNonlinearWidth_def (K : Set X) (n : ℕ) :
    eContNonlinearWidth K n =
      ⨅ (enc : {E : X → EuclideanSpace ℝ (Fin n) // ContinuousOn E K})
        (dec : EuclideanSpace ℝ (Fin n) → X), eWorstError K enc.1 dec := by rfl

/-- Real-valued continuous nonlinear $n$-width $d_n(K)_X$. -/
def contNonlinearWidth (K : Set X) (n : ℕ) : ℝ :=
  (eContNonlinearWidth K n).toReal

theorem contNonlinearWidth_def (K : Set X) (n : ℕ) :
    contNonlinearWidth K n = (eContNonlinearWidth K n).toReal := by rfl

@[simp]
theorem contNonlinearWidth_nonneg (K : Set X) (n : ℕ) :
    0 ≤ contNonlinearWidth K n :=
  ENNReal.toReal_nonneg

/-- Extended sampling nonlinear $n$-width of `K : Set X` with respect to point-evaluation map
`eval : X → Ω → ℝ`. -/
def eSamplingNonlinearWidth (K : Set X) (eval : X → Ω → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (z : Fin n → Ω) (dec : EuclideanSpace ℝ (Fin n) → X),
    eWorstError K (sampleEvalVec eval z) dec

theorem eSamplingNonlinearWidth_def (K : Set X) (eval : X → Ω → ℝ) (n : ℕ) :
    eSamplingNonlinearWidth K eval n =
      ⨅ (z : Fin n → Ω) (dec : EuclideanSpace ℝ (Fin n) → X),
        eWorstError K (sampleEvalVec eval z) dec := by rfl

/-- Real-valued sampling nonlinear $n$-width $s_n(K)_X$. -/
def samplingNonlinearWidth (K : Set X) (eval : X → Ω → ℝ) (n : ℕ) : ℝ :=
  (eSamplingNonlinearWidth K eval n).toReal

theorem samplingNonlinearWidth_def (K : Set X) (eval : X → Ω → ℝ) (n : ℕ) :
    samplingNonlinearWidth K eval n = (eSamplingNonlinearWidth K eval n).toReal := by rfl

@[simp]
theorem samplingNonlinearWidth_nonneg (K : Set X) (eval : X → Ω → ℝ) (n : ℕ) :
    0 ≤ samplingNonlinearWidth K eval n :=
  ENNReal.toReal_nonneg

/-- On a bounded subset `K` of a nonempty metric space `X`, `eContNonlinearWidth K n` is finite. -/
theorem eContNonlinearWidth_lt_top [Nonempty X] {K : Set X} (hK : Bornology.IsBounded K) (n : ℕ) :
    eContNonlinearWidth K n < ⊤ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨R, hR⟩ := hK.subset_closedBall x₀
  let enc₀ : {E : X → EuclideanSpace ℝ (Fin n) // ContinuousOn E K} :=
    ⟨fun _ ↦ 0, continuousOn_const⟩
  have hle : eContNonlinearWidth K n ≤
      eWorstError K enc₀.1 (fun _ : EuclideanSpace ℝ (Fin n) ↦ x₀) :=
    iInf_le_of_le enc₀ (iInf_le _ (fun _ ↦ x₀))
  refine hle.trans_lt ?_
  refine (eWorstError_le_of_forall_dist_le (r := max R 0) fun f hf ↦ ?_).trans_lt
    ENNReal.ofReal_lt_top
  exact (Metric.mem_closedBall.mp (hR hf)).trans (le_max_left R 0)

/-- On a bounded subset `K` of a nonempty space `X` over a nonempty sample domain `Ω`,
`eSamplingNonlinearWidth K eval n` is finite. -/
theorem eSamplingNonlinearWidth_lt_top [Nonempty X] [Nonempty Ω] {K : Set X}
    (hK : Bornology.IsBounded K) (eval : X → Ω → ℝ) (n : ℕ) :
    eSamplingNonlinearWidth K eval n < ⊤ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z₀⟩ := ‹Nonempty Ω›
  obtain ⟨R, hR⟩ := hK.subset_closedBall x₀
  have hle : eSamplingNonlinearWidth K eval n ≤
      eWorstError K (sampleEvalVec eval (fun _ : Fin n ↦ z₀)) (fun _ ↦ x₀) :=
    iInf_le_of_le (fun _ ↦ z₀) (iInf_le _ (fun _ ↦ x₀))
  refine hle.trans_lt ?_
  refine (eWorstError_le_of_forall_dist_le (r := max R 0) fun f hf ↦ ?_).trans_lt
    ENNReal.ofReal_lt_top
  exact (Metric.mem_closedBall.mp (hR hf)).trans (le_max_left R 0)

/-- Upper-bound criterion for `contNonlinearWidth K n` from a concrete `(enc, dec)` pair. -/
theorem contNonlinearWidth_le_of_forall_dist_le {K : Set X} {n : ℕ}
    {enc : X → EuclideanSpace ℝ (Fin n)} (henc : ContinuousOn enc K)
    (dec : EuclideanSpace ℝ (Fin n) → X) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ f ∈ K, dist f (dec (enc f)) ≤ r) :
    contNonlinearWidth K n ≤ r := by
  let encS : {E : X → EuclideanSpace ℝ (Fin n) // ContinuousOn E K} := ⟨enc, henc⟩
  have he : eContNonlinearWidth K n ≤ ENNReal.ofReal r :=
    (iInf_le_of_le encS (iInf_le _ dec)).trans (eWorstError_le_of_forall_dist_le h)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hr)

/-- Upper-bound criterion for `samplingNonlinearWidth K eval n` from sample points `z` and
decoder `dec`. -/
theorem samplingNonlinearWidth_le_of_forall_dist_le {K : Set X} {eval : X → Ω → ℝ} {n : ℕ}
    (z : Fin n → Ω) (dec : EuclideanSpace ℝ (Fin n) → X) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ f ∈ K, dist f (dec (sampleEvalVec eval z f)) ≤ r) :
    samplingNonlinearWidth K eval n ≤ r := by
  have he : eSamplingNonlinearWidth K eval n ≤ ENNReal.ofReal r :=
    (iInf_le_of_le z (iInf_le _ dec)).trans (eWorstError_le_of_forall_dist_le h)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hr)

/-- Lower-bound criterion for `contNonlinearWidth K n` on a bounded set `K`. -/
theorem le_contNonlinearWidth_of_forall [Nonempty X] {K : Set X} (hK : Bornology.IsBounded K)
    {n : ℕ} {r : ℝ}
    (h : ∀ (enc : X → EuclideanSpace ℝ (Fin n)), ContinuousOn enc K →
      ∀ (dec : EuclideanSpace ℝ (Fin n) → X), ENNReal.ofReal r ≤ eWorstError K enc dec) :
    r ≤ contNonlinearWidth K n := by
  by_cases hr : r ≤ 0
  · exact hr.trans (contNonlinearWidth_nonneg K n)
  · push Not at hr
    have hlt := eContNonlinearWidth_lt_top hK n
    have he : ENNReal.ofReal r ≤ eContNonlinearWidth K n :=
      le_iInf₂ fun enc dec ↦ h enc.1 enc.2 dec
    exact (ENNReal.toReal_ofReal hr.le).symm.trans_le (ENNReal.toReal_mono hlt.ne he)

/-- Lower-bound criterion for `samplingNonlinearWidth K eval n` on a bounded set `K`. -/
theorem le_samplingNonlinearWidth_of_forall [Nonempty X] [Nonempty Ω] {K : Set X}
    (hK : Bornology.IsBounded K) {eval : X → Ω → ℝ} {n : ℕ} {r : ℝ}
    (h : ∀ (z : Fin n → Ω) (dec : EuclideanSpace ℝ (Fin n) → X),
      ENNReal.ofReal r ≤ eWorstError K (sampleEvalVec eval z) dec) :
    r ≤ samplingNonlinearWidth K eval n := by
  by_cases hr : r ≤ 0
  · exact hr.trans (samplingNonlinearWidth_nonneg K eval n)
  · push Not at hr
    have hlt := eSamplingNonlinearWidth_lt_top hK eval n
    have he : ENNReal.ofReal r ≤ eSamplingNonlinearWidth K eval n :=
      le_iInf₂ fun z dec ↦ h z dec
    exact (ENNReal.toReal_ofReal hr.le).symm.trans_le (ENNReal.toReal_mono hlt.ne he)

/-- Two-point collision lower bound for `samplingNonlinearWidth`: if for every $n$-tuple of sample
points `z` there exist `f, g ∈ K` with identical sample values and `2 * r ≤ dist f g`, then
`r ≤ samplingNonlinearWidth K eval n`. -/
theorem le_samplingNonlinearWidth_of_collision_pair [Nonempty X] [Nonempty Ω] {K : Set X}
    (hK : Bornology.IsBounded K) {eval : X → Ω → ℝ} {n : ℕ} {r : ℝ}
    (hpair : ∀ z : Fin n → Ω, ∃ f ∈ K, ∃ g ∈ K,
      (∀ i : Fin n, eval f (z i) = eval g (z i)) ∧ 2 * r ≤ dist f g) :
    r ≤ samplingNonlinearWidth K eval n := by
  refine le_samplingNonlinearWidth_of_forall hK fun z dec ↦ ?_
  obtain ⟨f, hf, g, hg, heq, hdist⟩ := hpair z
  have hvec : sampleEvalVec eval z f = sampleEvalVec eval z g :=
    sampleEvalVec_eq_of_forall_eq heq
  set w := dec (sampleEvalVec eval z f)
  have htri : dist f g ≤ dist f w + dist g w := by
    calc
      dist f g ≤ dist f w + dist w g := dist_triangle f w g
      _ = dist f w + dist g w := by rw [dist_comm w g]
  have hmax : r ≤ dist f w ∨ r ≤ dist g w := by
    by_contra! hlt
    linarith
  rcases hmax with hfw | hgw
  · exact (ENNReal.ofReal_le_ofReal hfw).trans
      (edist_dist f w ▸ edist_le_eWorstError hf)
  · have hgw' : ENNReal.ofReal r ≤ edist g (dec (sampleEvalVec eval z g)) := by
      rw [← hvec, edist_dist]
      exact ENNReal.ofReal_le_ofReal hgw
    exact hgw'.trans (edist_le_eWorstError hg)

/-- When point evaluation at every point of `Ω` is continuous on `K` in the topology of `X`,
the continuous nonlinear $n$-width is at most the sampling nonlinear $n$-width
($d_n(K)_X \le s_n(K)_X$). -/
theorem contNonlinearWidth_le_samplingNonlinearWidth_of_continuousOn [Nonempty X] [Nonempty Ω]
    {K : Set X} (hK : Bornology.IsBounded K) {eval : X → Ω → ℝ}
    (hcont : ∀ z₀ : Ω, ContinuousOn (fun f : X ↦ eval f z₀) K) (n : ℕ) :
    contNonlinearWidth K n ≤ samplingNonlinearWidth K eval n := by
  have hlt := eSamplingNonlinearWidth_lt_top hK eval n
  have he : eContNonlinearWidth K n ≤ eSamplingNonlinearWidth K eval n := by
    refine le_iInf₂ fun z dec ↦ ?_
    have hz : ContinuousOn (sampleEvalVec eval z) K := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_continuousOn ?_
      exact continuousOn_pi.mpr fun i ↦ hcont (z i)
    let encZ : {E : X → EuclideanSpace ℝ (Fin n) // ContinuousOn E K} := ⟨sampleEvalVec eval z, hz⟩
    exact iInf_le_of_le encZ (iInf_le _ dec)
  exact ENNReal.toReal_mono hlt.ne he

end NonlinearWidths

/-! ### Bernstein Width Lower Bound via Borsuk–Ulam -/

section BernsteinWidth

private lemma val_gen_smul_antipodalSphere {n : ℕ} (u : AntipodalSphere n) :
    (Multiplicative.ofAdd (1 : ZMod 2) • u).1 = -u.1 := by
  rw [AntipodalSphere.val_smul_eq_intUnits_smul, zmod2MulEquivIntUnits_gen]
  ext i
  simp

private lemma zmod2_mul_eq_one_or_gen (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  set a : ZMod 2 := Multiplicative.toAdd g with ha
  have hval : a.val < 2 := a.val_lt
  interval_cases h : a.val
  · left
    apply Multiplicative.toAdd.injective
    rw [← ha, toAdd_one]
    exact ZMod.val_injective 2 h
  · right
    apply Multiplicative.toAdd.injective
    rw [← ha, toAdd_ofAdd]
    exact ZMod.val_injective 2 h

/-- Continuous odd maps from `AntipodalSphere (n + 1)` to `EuclideanSpace ℝ (Fin n)` vanish
somewhere (`Borsuk–Ulam` corollary of `no_antipodal_map_sphere_succ`). -/
theorem exists_zero_of_continuous_odd_antipodalSphere {n : ℕ}
    {G : AntipodalSphere (n + 1) → EuclideanSpace ℝ (Fin n)} (hG_cont : Continuous G)
    (hG_odd : ∀ u : AntipodalSphere (n + 1),
      G (Multiplicative.ofAdd (1 : ZMod 2) • u) = -G u) :
    ∃ u : AntipodalSphere (n + 1), G u = 0 := by
  by_contra! hne
  cases n with
  | zero =>
    let u₀ : AntipodalSphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    exact hne u₀ (Subsingleton.elim (G u₀) 0)
  | succ m =>
    have hnorm_ne : ∀ u : AntipodalSphere (m + 2), ‖G u‖ ≠ 0 :=
      fun u ↦ norm_ne_zero_iff.mpr (hne u)
    let F : AntipodalSphere (m + 2) → AntipodalSphere (m + 1) := fun u ↦
      ⟨(‖G u‖)⁻¹ • G u, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (hnorm_ne u)]⟩
    have hF_cont : Continuous F := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_norm.comp hG_cont).inv₀ hnorm_ne |>.smul hG_cont
    have hF_anti : ∀ (g : Multiplicative (ZMod 2)) (u : AntipodalSphere (m + 2)),
        F (g • u) = g • F u := by
      intro g u
      rcases zmod2_mul_eq_one_or_gen g with rfl | rfl
      · simp only [one_smul]
      · apply AntipodalSphere.ext
        intro i
        have hval_rhs := val_gen_smul_antipodalSphere (F u)
        have hrhs : (Multiplicative.ofAdd (1 : ZMod 2) • F u).1 i = -((F u).1 i) :=
          congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v i) hval_rhs
        rw [hrhs]
        change ((‖G (Multiplicative.ofAdd (1 : ZMod 2) • u)‖)⁻¹ •
          G (Multiplicative.ofAdd (1 : ZMod 2) • u)) i = -(((‖G u‖)⁻¹ • G u) i)
        rw [hG_odd u, norm_neg, smul_neg, PiLp.neg_apply]
    exact no_antipodal_map_sphere_succ (m + 1) F hF_cont hF_anti

/-- **DeVore–Howard–Micchelli Bernstein-Width Lower Bound** (DeVore, Howard, and Micchelli,
*Manuscripta Math.* 63, 1989, p. 473):
if `T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] X` maps every nonzero vector to a vector of positive
seminorm and maps the radius-`r` `X`-ball in its image into `K`, then
`r ≤ contNonlinearWidth K n`. -/
theorem bernstein_le_contNonlinearWidth {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK : Bornology.IsBounded K) {n : ℕ} {r : ℝ}
    (T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] X)
    (hT_pos : ∀ α : EuclideanSpace ℝ (Fin (n + 1)), α ≠ 0 → 0 < ‖T α‖)
    (hT_mem : ∀ α : EuclideanSpace ℝ (Fin (n + 1)), ‖T α‖ ≤ r → T α ∈ K) :
    r ≤ contNonlinearWidth K n := by
  by_cases hr : r ≤ 0
  · exact hr.trans (contNonlinearWidth_nonneg K n)
  · push Not at hr
    refine le_contNonlinearWidth_of_forall hK fun enc henc dec ↦ ?_
    have hT_cont : Continuous T := T.continuous_of_finiteDimensional
    have hu_ne : ∀ u : AntipodalSphere (n + 1), (u : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by
      intro u hu0
      have hn1 := AntipodalSphere.norm_val u
      rw [hu0, norm_zero] at hn1
      norm_num at hn1
    have hTu_ne : ∀ u : AntipodalSphere (n + 1), ‖T u.1‖ ≠ 0 :=
      fun u ↦ (hT_pos u.1 (hu_ne u)).ne'
    let ψ : AntipodalSphere (n + 1) → X := fun u ↦ (r / ‖T u.1‖) • T u.1
    have hψ_cont : Continuous ψ := by
      refine (continuous_const.div (continuous_norm.comp (hT_cont.comp
        AntipodalSphere.continuous_val)) hTu_ne).smul
        (hT_cont.comp AntipodalSphere.continuous_val)
    have hψ_norm : ∀ u : AntipodalSphere (n + 1), ‖ψ u‖ = r := by
      intro u
      have hpos : 0 < ‖T u.1‖ := hT_pos u.1 (hu_ne u)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hpos.le),
        div_mul_cancel₀ r hpos.ne']
    have hψ_mem : ∀ u : AntipodalSphere (n + 1), ψ u ∈ K := by
      intro u
      have heq : ψ u = T ((r / ‖T u.1‖) • u.1) := (T.map_smul _ _).symm
      rw [heq]
      exact hT_mem _ (heq ▸ (hψ_norm u).le)
    have hψ_anti : ∀ u : AntipodalSphere (n + 1),
        ψ (Multiplicative.ofAdd (1 : ZMod 2) • u) = -ψ u := by
      intro u
      simp only [ψ, val_gen_smul_antipodalSphere u, map_neg, norm_neg, smul_neg]
    have henc_ψ : Continuous (fun u ↦ enc (ψ u)) :=
      henc.comp_continuous hψ_cont hψ_mem
    let G : AntipodalSphere (n + 1) → EuclideanSpace ℝ (Fin n) :=
      fun u ↦ enc (ψ u) - enc (ψ (Multiplicative.ofAdd (1 : ZMod 2) • u))
    have hG_cont : Continuous G :=
      henc_ψ.sub (henc_ψ.comp (AntipodalSphere.continuous_const_smul_antipodalSphere _))
    have hG_odd : ∀ u : AntipodalSphere (n + 1),
        G (Multiplicative.ofAdd (1 : ZMod 2) • u) = -G u := by
      intro u
      have hinv : Multiplicative.ofAdd (1 : ZMod 2) •
          (Multiplicative.ofAdd (1 : ZMod 2) • u) = u := by
        rw [← mul_smul]
        have hm : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
          rw [← ofAdd_add]
          decide
        rw [hm, one_smul]
      simp only [G, hinv, neg_sub]
    obtain ⟨u₀, hu₀⟩ := exists_zero_of_continuous_odd_antipodalSphere hG_cont hG_odd
    have henc_eq : enc (ψ u₀) = enc (-ψ u₀) := by
      have hsub := sub_eq_zero.mp hu₀
      rwa [hψ_anti u₀] at hsub
    set w := dec (enc (ψ u₀))
    have h2r : 2 * r ≤ dist (ψ u₀) w + dist (-ψ u₀) w := by
      have hd : dist (ψ u₀) (-ψ u₀) = 2 * r := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ (ψ u₀), norm_smul,
          Real.norm_ofNat, hψ_norm u₀]
      calc
        2 * r = dist (ψ u₀) (-ψ u₀) := hd.symm
        _ ≤ dist (ψ u₀) w + dist w (-ψ u₀) := dist_triangle _ _ _
        _ = dist (ψ u₀) w + dist (-ψ u₀) w := by rw [dist_comm w]
    have hmax : r ≤ dist (ψ u₀) w ∨ r ≤ dist (-ψ u₀) w := by
      by_contra! hlt
      linarith
    rcases hmax with h1 | h2
    · exact (ENNReal.ofReal_le_ofReal h1).trans
        (edist_dist (ψ u₀) w ▸ edist_le_eWorstError (hψ_mem u₀))
    · have hmem_neg : -ψ u₀ ∈ K := hψ_anti u₀ ▸ hψ_mem _
      have h2' : ENNReal.ofReal r ≤ edist (-ψ u₀) (dec (enc (-ψ u₀))) := by
        rw [← henc_eq, edist_dist]
        exact ENNReal.ofReal_le_ofReal h2
      exact h2'.trans (edist_le_eWorstError hmem_neg)

end BernsteinWidth

/-! ### Cube Domains, Multi-Index Partial Derivatives, and Function-Space Unit Balls -/

/-- Closed unit cube $[0, 1]^d \subset \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

theorem unitCube_def (d : ℕ) :
    unitCube d = {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp]
theorem mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1 := by rfl

theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have heq : unitCube d =
      (WithLp.toLp 2) '' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [unitCube, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))

instance instCompactSpaceUnitCube (d : ℕ) : CompactSpace (unitCube d) :=
  isCompact_iff_compactSpace.mp (isCompact_unitCube d)

instance instNonemptyUnitCube (d : ℕ) : Nonempty (unitCube d) :=
  ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩

/-- Open unit cube $(0, 1)^d \subset \mathbb{R}^d$ as an `Opens` domain for `TauCeti.Wkp`. -/
def unitOpenCube (d : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1}
  is_open' := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1} =
        ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Ioo 0 1 := by
      ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

@[simp]
theorem mem_unitOpenCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitOpenCube d ↔ ∀ i : Fin d, 0 < x i ∧ x i < 1 := by rfl

theorem unitOpenCube_subset_unitCube (d : ℕ) :
    (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d :=
  fun _ hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩

/-- $\ell^1$ length $|\nu|_1 = \sum_{i=1}^d \nu_i$ of a multi-index $\nu \in \mathbb{N}^d$. -/
def multiIndexLen {d : ℕ} (ν : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, ν i

theorem multiIndexLen_def {d : ℕ} (ν : Fin d → ℕ) :
    multiIndexLen ν = ∑ i : Fin d, ν i := by rfl

@[simp]
theorem multiIndexLen_zero (d : ℕ) :
    multiIndexLen (0 : Fin d → ℕ) = 0 := by
  simp [multiIndexLen]

/-- Finite set of all multi-indices $\nu \in \mathbb{N}^d$ with $|\nu|_1 \le k$. -/
def multiIndexFinset (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
    (fun ν ↦ multiIndexLen ν ≤ k)

theorem multiIndexFinset_def (d k : ℕ) :
    multiIndexFinset d k =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
        (fun ν ↦ multiIndexLen ν ≤ k) := by rfl

@[simp]
theorem mem_multiIndexFinset_iff {d k : ℕ} {ν : Fin d → ℕ} :
    ν ∈ multiIndexFinset d k ↔ multiIndexLen ν ≤ k := by
  simp only [multiIndexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hle i
  have hi : ν i ≤ multiIndexLen ν :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- One-dimensional iterated partial derivative of order `m` in coordinate `i : Fin d` at `x`. -/
def coordIteratedDeriv {d : ℕ} (i : Fin d) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedDeriv m (fun t : ℝ ↦ f (WithLp.toLp 2 (Function.update x.ofLp i t))) (x i)

theorem coordIteratedDeriv_def {d : ℕ} (i : Fin d) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordIteratedDeriv i m f x =
      iteratedDeriv m (fun t : ℝ ↦ f (WithLp.toLp 2 (Function.update x.ofLp i t))) (x i) := by rfl

@[simp]
theorem coordIteratedDeriv_zero {d : ℕ} (i : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordIteratedDeriv i 0 f x = f x := by
  simp [coordIteratedDeriv]

/-- Mixed partial derivative operator $D^\nu f$ for $\nu \in \mathbb{N}^d$, applying
`coordIteratedDeriv i (ν i)` across coordinates `0, …, d - 1`. -/
def multiPartialDeriv {d : ℕ} (ν : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Fin.foldr d (fun i g ↦ coordIteratedDeriv i (ν i) g) f

theorem multiPartialDeriv_def {d : ℕ} (ν : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiPartialDeriv ν f = Fin.foldr d (fun i g ↦ coordIteratedDeriv i (ν i) g) f := by rfl

private lemma foldr_id_eq {α : Type*} : ∀ (n : ℕ) (a : α), Fin.foldr n (fun _ g ↦ g) a = a
  | 0, _ => rfl
  | n + 1, a => (Fin.foldr_succ _ _).trans (foldr_id_eq n a)

@[simp]
theorem multiPartialDeriv_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiPartialDeriv (0 : Fin d → ℕ) f = f := by
  have hfun : (fun (i : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ) ↦
      coordIteratedDeriv i ((0 : Fin d → ℕ) i) g) = fun _ g ↦ g := by
    funext i g
    ext x
    exact coordIteratedDeriv_zero i g x
  rw [multiPartialDeriv_def, hfun, foldr_id_eq]

/-- Standard exponent factor $\left(1 + \frac{d}{k p}\right)^{-k} d^{-k/q} n^{-k/d}$ appearing in
width lower bounds, handling $p = \infty$ (`(p⁻¹).toReal = 0`) and $q = \infty$
(`(q⁻¹).toReal = 0`) uniformly without division-by-zero conventions when $k \ge 1$. -/
def widthLowerRate (d k : ℕ) (p q : ℝ≥0∞) (n : ℕ) : ℝ :=
  if k = 0 then 1
  else
    (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (-(k : ℝ)) *
      (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) *
      (n : ℝ) ^ (-((k : ℝ) / (d : ℝ)))

theorem widthLowerRate_def (d k : ℕ) (p q : ℝ≥0∞) (n : ℕ) :
    widthLowerRate d k p q n =
      if k = 0 then 1
      else
        (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (-(k : ℝ)) *
          (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) *
          (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) := by rfl

theorem widthLowerRate_pos {d k n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (p q : ℝ≥0∞) :
    0 < widthLowerRate d k p q n := by
  rw [widthLowerRate_def]
  split_ifs with hk
  · exact one_pos
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hbase : 0 < 1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ) := by positivity
    positivity

/-- Unit ball $\mathcal{U}(C^k([0,1]^d)) \subset C([0,1]^d)$ under the multi-index $C^k$ norm. -/
def ckCubeUnitBall (d k : ℕ) : Set C(unitCube d, ℝ) :=
  {g | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ k f ∧ (∀ x : unitCube d, g x = f x.1) ∧
    ∀ ν ∈ multiIndexFinset d k, ∀ x ∈ unitCube d, |multiPartialDeriv ν f x| ≤ 1}

theorem mem_ckCubeUnitBall_iff {d k : ℕ} {g : C(unitCube d, ℝ)} :
    g ∈ ckCubeUnitBall d k ↔
      ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ k f ∧ (∀ x : unitCube d, g x = f x.1) ∧
        ∀ ν ∈ multiIndexFinset d k, ∀ x ∈ unitCube d, |multiPartialDeriv ν f x| ≤ 1 := by rfl

/-- Unit ball $\mathcal{U}(C^k_0([0,1]^d)) \subset C([0,1]^d)$ of $C^k$ functions vanishing with
their derivatives up to order $k$ outside $[0,1]^d$. -/
def ckZeroCubeUnitBall (d k : ℕ) : Set C(unitCube d, ℝ) :=
  {g | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ k f ∧ (∀ x ∉ unitCube d, f x = 0) ∧ (∀ x : unitCube d, g x = f x.1) ∧
    ∀ ν ∈ multiIndexFinset d k, ∀ x : EuclideanSpace ℝ (Fin d),
      |multiPartialDeriv ν f x| ≤ 1}

theorem mem_ckZeroCubeUnitBall_iff {d k : ℕ} {g : C(unitCube d, ℝ)} :
    g ∈ ckZeroCubeUnitBall d k ↔
      ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ k f ∧ (∀ x ∉ unitCube d, f x = 0) ∧ (∀ x : unitCube d, g x = f x.1) ∧
        ∀ ν ∈ multiIndexFinset d k, ∀ x : EuclideanSpace ℝ (Fin d),
          |multiPartialDeriv ν f x| ≤ 1 := by rfl

theorem ckZeroCubeUnitBall_subset_ckCubeUnitBall (d k : ℕ) :
    ckZeroCubeUnitBall d k ⊆ ckCubeUnitBall d k := by
  rintro g ⟨f, hf, -, hgf, hbd⟩
  exact ⟨f, hf, hgf, fun ν hν x _ ↦ hbd ν hν x⟩

/-- Unit ball $\mathcal{U}(C^k(\mathbb{R}^d)) \subset C_b(\mathbb{R}^d)$ of bounded $k$-times
continuously differentiable functions on $\mathbb{R}^d$ with multi-index derivatives bounded by
`1`. -/
def ckRdUnitBall (d k : ℕ) : Set (EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :=
  {g | ContDiff ℝ k (g : EuclideanSpace ℝ (Fin d) → ℝ) ∧
    ∀ ν ∈ multiIndexFinset d k, ∀ x : EuclideanSpace ℝ (Fin d),
      |multiPartialDeriv ν g x| ≤ 1}

theorem mem_ckRdUnitBall_iff {d k : ℕ} {g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ} :
    g ∈ ckRdUnitBall d k ↔
      ContDiff ℝ k (g : EuclideanSpace ℝ (Fin d) → ℝ) ∧
      ∀ ν ∈ multiIndexFinset d k, ∀ x : EuclideanSpace ℝ (Fin d),
        |multiPartialDeriv ν g x| ≤ 1 := by rfl

/-- Multi-index Sobolev norm $\|u\|_{W^{k,q}_\mu} = \left(\sum_{|\nu|_1 \le k}
\|D^\nu u\|_{L^q_\mu}^q\right)^{1/q}$ (and $\max_{|\nu|_1 \le k} \|D^\nu u\|_{L^\infty_\mu}$ for
$q = \infty$) on a family of weak partial derivatives `D : (Fin d → ℕ) → α → ℝ`. -/
def multiDerivSobolevENorm {α : Type*} [MeasurableSpace α] (μ : Measure α) (q : ℝ≥0∞)
    (d k : ℕ) (D : (Fin d → ℕ) → α → ℝ) : ℝ≥0∞ :=
  if q = ⊤ then
    ⨆ ν ∈ multiIndexFinset d k, eLpNorm (D ν) ⊤ μ
  else
    (∑ ν ∈ multiIndexFinset d k,
      (eLpNorm (D ν) q μ) ^ q.toReal) ^ (1 / q.toReal)

theorem multiDerivSobolevENorm_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (q : ℝ≥0∞)
    (d k : ℕ) (D : (Fin d → ℕ) → α → ℝ) :
    multiDerivSobolevENorm μ q d k D =
      if q = ⊤ then
        ⨆ ν ∈ multiIndexFinset d k, eLpNorm (D ν) ⊤ μ
      else
        (∑ ν ∈ multiIndexFinset d k,
          (eLpNorm (D ν) q μ) ^ q.toReal) ^ (1 / q.toReal) := by rfl

/-- Distributional multi-index weak partial derivative relation on an open set `Ω ⊆ ℝ^d`:
`HasWeakMultiDeriv k Ω f D` states that for every $|\nu|_1 \le k$, `D ν` satisfies integration by
parts against all smooth compactly supported test functions `φ` supported in `Ω`. -/
def HasWeakMultiDeriv {d : ℕ} (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  D 0 =ᵐ[volume.restrict Ω] f ∧
  ∀ ν ∈ multiIndexFinset d k, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, D ν x * φ x =
        (-1 : ℝ) ^ multiIndexLen ν * ∫ x in Ω, f x * multiPartialDeriv ν φ x

theorem hasWeakMultiDeriv_iff {d : ℕ} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ} :
    HasWeakMultiDeriv k Ω f D ↔
      D 0 =ᵐ[volume.restrict Ω] f ∧
      ∀ ν ∈ multiIndexFinset d k, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          ∫ x in Ω, D ν x * φ x =
            (-1 : ℝ) ^ multiIndexLen ν * ∫ x in Ω, f x * multiPartialDeriv ν φ x := by rfl

/-- Adams–Fournier multi-index unit ball $\mathcal{U}(W^{k,q}((0,1)^d))$ realized inside
`TauCeti.Wkp volume (unitOpenCube d) q k`. -/
def wkpMultiUnitBall (d k : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Set (TauCeti.Wkp volume (unitOpenCube d) q k) :=
  {u | ∃ D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ ν ∈ multiIndexFinset d k, MemLp (D ν) q (volume.restrict (unitOpenCube d))) ∧
    HasWeakMultiDeriv k (unitOpenCube d) (TauCeti.Wkp.value k u) D ∧
    multiDerivSobolevENorm (volume.restrict (unitOpenCube d)) q d k D ≤ 1}

theorem mem_wkpMultiUnitBall_iff {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {u : TauCeti.Wkp volume (unitOpenCube d) q k} :
    u ∈ wkpMultiUnitBall d k q ↔
      ∃ D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ ν ∈ multiIndexFinset d k, MemLp (D ν) q (volume.restrict (unitOpenCube d))) ∧
        HasWeakMultiDeriv k (unitOpenCube d) (TauCeti.Wkp.value k u) D ∧
        multiDerivSobolevENorm (volume.restrict (unitOpenCube d)) q d k D ≤ 1 := by rfl

/-- Gaussian-weighted Sobolev unit-ball membership $\mathcal{U}(W^{k,q}_{\rho_d}(\mathbb{R}^d))$
with respect to `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
def MemGaussianWkpUnitBall (d k : ℕ) (q : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ ν ∈ multiIndexFinset d k, MemLp (D ν) q (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
    HasWeakMultiDeriv k Set.univ f D ∧
    multiDerivSobolevENorm (stdGaussian (EuclideanSpace ℝ (Fin d))) q d k D ≤ 1

theorem memGaussianWkpUnitBall_iff {d k : ℕ} {q : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemGaussianWkpUnitBall d k q f ↔
      ∃ D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ ν ∈ multiIndexFinset d k, MemLp (D ν) q (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
        HasWeakMultiDeriv k Set.univ f D ∧
        multiDerivSobolevENorm (stdGaussian (EuclideanSpace ℝ (Fin d))) q d k D ≤ 1 := by rfl

/-- Subset $\mathcal{U}(W^{k,q}_{\rho_d}(\mathbb{R}^d)) \cap C_b(\mathbb{R}^d)$ inside
$L^p_{\rho_d}(\mathbb{R}^d)$ for Gaussian sampling widths. -/
def gaussianWkpContUnitBallLp (d k : ℕ) (q p : ℝ≥0∞) :
    Set (Lp ℝ p (stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
  {h | ∃ g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ,
    MemGaussianWkpUnitBall d k q g ∧
    (h : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin d))] g}

theorem mem_gaussianWkpContUnitBallLp_iff {d k : ℕ} {q p : ℝ≥0∞}
    {h : Lp ℝ p (stdGaussian (EuclideanSpace ℝ (Fin d)))} :
    h ∈ gaussianWkpContUnitBallLp d k q p ↔
      ∃ g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ,
        MemGaussianWkpUnitBall d k q g ∧
        (h : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin d))] g := by rfl

/-- Subset $\mathcal{U}(W^{k,q}_{\rho_d}(\mathbb{R}^d)) \cap L^p_{\rho_d}(\mathbb{R}^d)$ inside
$L^p_{\rho_d}(\mathbb{R}^d)$ for Gaussian continuous widths. -/
def gaussianWkpUnitBallLp (d k : ℕ) (q p : ℝ≥0∞) :
    Set (Lp ℝ p (stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
  {h | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
    MemGaussianWkpUnitBall d k q f ∧
    (h : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin d))] f}

theorem mem_gaussianWkpUnitBallLp_iff {d k : ℕ} {q p : ℝ≥0∞}
    {h : Lp ℝ p (stdGaussian (EuclideanSpace ℝ (Fin d)))} :
    h ∈ gaussianWkpUnitBallLp d k q p ↔
      ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        MemGaussianWkpUnitBall d k q f ∧
        (h : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin d))] f := by rfl

/-! ### Infinite-Dimensional $C^k(\mathcal{X})$ Spaces, Biorthogonal Systems, and Hypercubes -/

section InfiniteDim

variable {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]

/-- Extended $C^k(\mathcal{X})$ norm
$\max_{0 \le \ell \le k} \sup_{u \in \mathcal{X}} \|d^\ell \mathcal{G}(u)\|$. -/
def ckOperatorENorm (k : ℕ) (G : 𝒳 → ℝ) : ℝ≥0∞ :=
  ⨆ ℓ ∈ Finset.range (k + 1), ⨆ u : 𝒳, ‖iteratedFDeriv ℝ ℓ G u‖ₑ

theorem ckOperatorENorm_def (k : ℕ) (G : 𝒳 → ℝ) :
    ckOperatorENorm k G = ⨆ ℓ ∈ Finset.range (k + 1), ⨆ u : 𝒳, ‖iteratedFDeriv ℝ ℓ G u‖ₑ := by rfl

/-- Membership in the unit ball $\mathcal{U}(C^k(\mathcal{X}))$: $k$-times continuously Fréchet
differentiable functionals $\mathcal{G} : \mathcal{X} \to \mathbb{R}$ with
$\sup_{u \in \mathcal{X}} \|d^\ell \mathcal{G}(u)\| \le 1$ for all $0 \le \ell \le k$. -/
def MemCkUnitBall (k : ℕ) (G : 𝒳 → ℝ) : Prop :=
  ContDiff ℝ k G ∧ ∀ ℓ ≤ k, ∀ u : 𝒳, ‖iteratedFDeriv ℝ ℓ G u‖ ≤ 1

theorem memCkUnitBall_iff {k : ℕ} {G : 𝒳 → ℝ} :
    MemCkUnitBall k G ↔ ContDiff ℝ k G ∧ ∀ ℓ ≤ k, ∀ u : 𝒳, ‖iteratedFDeriv ℝ ℓ G u‖ ≤ 1 := by rfl

theorem MemCkUnitBall.abs_apply_le_one {k : ℕ} {G : 𝒳 → ℝ} (hG : MemCkUnitBall k G) (u : 𝒳) :
    |G u| ≤ 1 := by
  have h0 := hG.2 0 (Nat.zero_le k) u
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0

theorem MemCkUnitBall.toBoundedContinuousFunction {k : ℕ} {G : 𝒳 → ℝ} (hG : MemCkUnitBall k G) :
    ∃ Gb : 𝒳 →ᵇ ℝ, (Gb : 𝒳 → ℝ) = G ∧ ‖Gb‖ ≤ 1 := by
  let Gb : 𝒳 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup G hG.1.continuous 1
    fun u ↦ by simpa [Real.norm_eq_abs] using hG.abs_apply_le_one u
  refine ⟨Gb, rfl, (BoundedContinuousFunction.norm_le zero_le_one).mpr fun u ↦ ?_⟩
  simpa [Gb, Real.norm_eq_abs] using hG.abs_apply_le_one u

/-- Trace-functional unit ball $\mathcal{U}(C^k(\mathcal{K})) := \{\mathcal{G}|_{\mathcal{K}} :
\mathcal{G} \in \mathcal{U}(C^k(\mathcal{X}))\} \subset C(\mathcal{K}; \mathbb{R})$. -/
def ckTraceUnitBall (𝒦 : Set 𝒳) (k : ℕ) : Set C(𝒦, ℝ) :=
  {g | ∃ G : 𝒳 → ℝ, MemCkUnitBall k G ∧ ∀ u : 𝒦, g u = G u.1}

theorem mem_ckTraceUnitBall_iff {𝒦 : Set 𝒳} {k : ℕ} {g : C(𝒦, ℝ)} :
    g ∈ ckTraceUnitBall 𝒦 k ↔ ∃ G : 𝒳 → ℝ, MemCkUnitBall k G ∧ ∀ u : 𝒦, g u = G u.1 := by rfl

/-- An $M$-bounded biorthogonal system $(\phi_1, \dots, \phi_n)$ in $\mathcal{X}$ with dual
functionals $(\phi_1^*, \dots, \phi_n^*)$ in $\mathcal{X}^*$. -/
def IsBoundedBiorthogonalSystem {n : ℕ} (M : ℝ) (φ : Fin n → 𝒳)
    (φStar : Fin n → StrongDual ℝ 𝒳) : Prop :=
  (∀ j : Fin n, ‖φ j‖ ≤ 1) ∧
  (∀ j k : Fin n, φStar k (φ j) = if k = j then 1 else 0) ∧
  (∀ j : Fin n, ‖φStar j‖ ≤ M)

theorem isBoundedBiorthogonalSystem_iff {n : ℕ} {M : ℝ} {φ : Fin n → 𝒳}
    {φStar : Fin n → StrongDual ℝ 𝒳} :
    IsBoundedBiorthogonalSystem M φ φStar ↔
      (∀ j : Fin n, ‖φ j‖ ≤ 1) ∧
      (∀ j k : Fin n, φStar k (φ j) = if k = j then 1 else 0) ∧
      (∀ j : Fin n, ‖φStar j‖ ≤ M) := by rfl

/-- Predicate that $\mathcal{K} \subseteq \mathcal{X}$ contains $\alpha$-hypercubes of arbitrary
dimension with decay rate $\alpha > 0$. -/
def ContainsAlphaHypercubes (𝒦 : Set 𝒳) (α : ℝ) : Prop :=
  0 < α ∧ ∃ M > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
    ∃ (φ : Fin n → 𝒳) (φStar : Fin n → StrongDual ℝ 𝒳),
      IsBoundedBiorthogonalSystem M φ φStar ∧
      ∀ y : Fin n → ℝ, (∀ j : Fin n, y j ∈ Set.Icc (0 : ℝ) 1) →
        (c * (n : ℝ) ^ (-α)) • (∑ j : Fin n, y j • φ j) ∈ 𝒦

theorem containsAlphaHypercubes_iff {𝒦 : Set 𝒳} {α : ℝ} :
    ContainsAlphaHypercubes 𝒦 α ↔
      0 < α ∧ ∃ M > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
        ∃ (φ : Fin n → 𝒳) (φStar : Fin n → StrongDual ℝ 𝒳),
          IsBoundedBiorthogonalSystem M φ φStar ∧
          ∀ y : Fin n → ℝ, (∀ j : Fin n, y j ∈ Set.Icc (0 : ℝ) 1) →
            (c * (n : ℝ) ^ (-α)) • (∑ j : Fin n, y j • φ j) ∈ 𝒦 := by rfl

end InfiniteDim

end Papers.arxiv_2405_15992

end
