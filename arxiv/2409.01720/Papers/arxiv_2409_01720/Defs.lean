module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Knopova, Yana Mokanu, "On ergodic
   property of the solution to a Lévy-driven SDE", arXiv:2409.01720,
   https://arxiv.org/abs/2409.01720. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01720/README.md.
-/

public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Topology.Bornology.Basic

/-!
# Core Definitions for Ergodicity of Lévy-Driven SDEs with Unbounded Coefficients

Formalizes the definitions from Sections 1–3 and Section 5 of Victoria Knopova and Yana Mokanu,
*On ergodic property of the solution to a Lévy-driven SDE* (`arXiv:2409.01720`).

## Main declarations

- `Papers.arxiv_2409_01720.State`: Euclidean state space $\mathbb{R}^d$.
- `Papers.arxiv_2409_01720.extendedGenerator`: Extended generator $\mathcal{L}f(x)$ (eq. (3)).
- `Papers.arxiv_2409_01720.IsStronglyErgodic`, `Papers.arxiv_2409_01720.IsPsiErgodic`:
  Strong and $\psi$-ergodicity in total variation (eqs. (4)–(5)).
- `Papers.arxiv_2409_01720.SatisfiesLocalDobrushin`,
  `Papers.arxiv_2409_01720.SatisfiesDiscreteLyapunov`,
  `Papers.arxiv_2409_01720.SatisfiesGeneratorLyapunov`:
  Dobrushin and Lyapunov conditions (eqs. (6)–(9)).
- `Papers.arxiv_2409_01720.IsSmoothRadialLyapunovBase`,
  `Papers.arxiv_2409_01720.radialLyapunov`:
  Radial Lyapunov function $V(x) = 1 + \phi^p(x)$ (eq. (11)).
- `Papers.arxiv_2409_01720.driftGeneratorPart`, `Papers.arxiv_2409_01720.ballGeneratorPart`,
  `Papers.arxiv_2409_01720.bigGeneratorPart`, `Papers.arxiv_2409_01720.largeGeneratorPart`:
  Generator decomposition components (eqs. (14)–(18)).
- `Papers.arxiv_2409_01720.phiDrift`, `Papers.arxiv_2409_01720.phiBallPlus`,
  `Papers.arxiv_2409_01720.phiBallMinus`, `Papers.arxiv_2409_01720.phiBig`,
  `Papers.arxiv_2409_01720.phiLarge`, `Papers.arxiv_2409_01720.phiAnn`:
  Asymptotic growth comparison functions (eqs. (15), (19)–(21), Section 5).
- `Papers.arxiv_2409_01720.constBall`, `Papers.arxiv_2409_01720.constBig`,
  `Papers.arxiv_2409_01720.constLarge`, `Papers.arxiv_2409_01720.constTildeDriftPlus`,
  `Papers.arxiv_2409_01720.constTildeDriftMinus`, `Papers.arxiv_2409_01720.constTildeBallPlus`,
  `Papers.arxiv_2409_01720.constTildeBallMinus`, `Papers.arxiv_2409_01720.constTildeBall`:
  Limit superior and limit inferior comparison constants (eqs. (23)–(26)).
-/

public section

namespace Papers.arxiv_2409_01720

open MeasureTheory ProbabilityTheory Filter Bornology
open scoped Topology

/-- Euclidean state space $\mathbb{R}^d$. -/
abbrev State (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Punctured state space $\mathbb{R}^d \setminus \{0\}$. -/
def puncturedState (d : ℕ) : Set (State d) := {u : State d | u ≠ 0}

lemma puncturedState_def (d : ℕ) : puncturedState d = {u : State d | u ≠ 0} := by rfl

@[simp]
lemma mem_puncturedState_iff {d : ℕ} {u : State d} : u ∈ puncturedState d ↔ u ≠ 0 := Iff.rfl

/-- Extended generator $(\mathcal{L}, C^2(\mathbb{R}^d))$ of the Lévy-driven SDE (eq. (3)):
$$\mathcal{L}f(x) = \ell(x) \cdot \nabla f(x) + \int_{\mathbb{R}^d \setminus \{0\}}
  \left(f(x + k(x, u)) - f(x) - \nabla f(x) \cdot k(x, u) \mathbf{1}_{|k(x, u)| \le 1}\right)
  \nu(du).$$ -/
noncomputable def extendedGenerator {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    (f : State d → ℝ) (x : State d) : ℝ :=
  fderiv ℝ f x (ℓ x) +
    ∫ u in puncturedState d,
      (f (x + k x u) - f x - if ‖k x u‖ ≤ 1 then fderiv ℝ f x (k x u) else 0) ∂ν

lemma extendedGenerator_def {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    (f : State d → ℝ) (x : State d) :
    extendedGenerator ℓ k ν f x =
      fderiv ℝ f x (ℓ x) +
        ∫ u in puncturedState d,
          (f (x + k x u) - f x - if ‖k x u‖ ≤ 1 then fderiv ℝ f x (k x u) else 0) ∂ν := by
  rfl

/-- Strong ergodicity in total variation of a Markov transition semigroup $(P_t)_{t \ge 0}$
with invariant probability measure $\pi$ (eq. (4)):
$\lim_{t \to \infty} \|P_t(x, \cdot) - \pi(\cdot)\|_{TV} = 0$ for all $x \in \mathbb{R}^d$. -/
def IsStronglyErgodic {d : ℕ} (P : ℝ → Kernel (State d) (State d))
    (π : Measure (State d)) : Prop :=
  IsProbabilityMeasure π ∧
    (∀ t ≥ 0, IsMarkovKernel (P t)) ∧
    (∀ t ≥ 0, (P t).Invariant π) ∧
    ∀ x : State d, Tendsto (fun t ↦ tvDist (P t x) π) atTop (𝓝 0)

lemma isStronglyErgodic_def {d : ℕ} (P : ℝ → Kernel (State d) (State d))
    (π : Measure (State d)) :
    IsStronglyErgodic P π ↔
      IsProbabilityMeasure π ∧
        (∀ t ≥ 0, IsMarkovKernel (P t)) ∧
        (∀ t ≥ 0, (P t).Invariant π) ∧
        ∀ x : State d, Tendsto (fun t ↦ tvDist (P t x) π) atTop (𝓝 0) :=
  Iff.rfl

/-- Non-uniform $\psi$-ergodicity in total variation (eq. (5)):
$\|P_t(x, \cdot) - \pi(\cdot)\|_{TV} \le C(x)\psi(t)$ for $t \ge 1$ with $\psi(t) \to 0$. -/
def IsPsiErgodic {d : ℕ} (P : ℝ → Kernel (State d) (State d))
    (π : Measure (State d)) (ψ : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure π ∧
    (∀ t ≥ 0, IsMarkovKernel (P t)) ∧
    (∀ t ≥ 0, (P t).Invariant π) ∧
    (∀ t ≥ 1, 0 ≤ ψ t) ∧
    Tendsto ψ atTop (𝓝 0) ∧
    ∃ C : State d → ℝ, (∀ x, 0 ≤ C x) ∧ ∀ x : State d, ∀ t ≥ 1, tvDist (P t x) π ≤ C x * ψ t

lemma isPsiErgodic_def {d : ℕ} (P : ℝ → Kernel (State d) (State d))
    (π : Measure (State d)) (ψ : ℝ → ℝ) :
    IsPsiErgodic P π ψ ↔
      IsProbabilityMeasure π ∧
        (∀ t ≥ 0, IsMarkovKernel (P t)) ∧
        (∀ t ≥ 0, (P t).Invariant π) ∧
        (∀ t ≥ 1, 0 ≤ ψ t) ∧
        Tendsto ψ atTop (𝓝 0) ∧
        ∃ C : State d → ℝ, (∀ x, 0 ≤ C x) ∧
          ∀ x : State d, ∀ t ≥ 1, tvDist (P t x) π ≤ C x * ψ t :=
  Iff.rfl

/-- Local Dobrushin condition on $B \subseteq \mathbb{R}^d$ (eq. (6)):
$\sup_{x, y \in B} \|\mathbb{P}(x, \cdot) - \mathbb{P}(y, \cdot)\|_{TV} < 2$. -/
def SatisfiesLocalDobrushin {d : ℕ} (P : Kernel (State d) (State d))
    (B : Set (State d)) : Prop :=
  ∃ δ : ℝ, δ < 2 ∧ ∀ x ∈ B, ∀ y ∈ B, tvDist (P x) (P y) ≤ δ

lemma satisfiesLocalDobrushin_def {d : ℕ} (P : Kernel (State d) (State d))
    (B : Set (State d)) :
    SatisfiesLocalDobrushin P B ↔
      ∃ δ : ℝ, δ < 2 ∧ ∀ x ∈ B, ∀ y ∈ B, tvDist (P x) (P y) ≤ δ :=
  Iff.rfl

/-- Norm-like function $V : \mathbb{R}^d \to \mathbb{R}$ ($V(x) \to \infty$ as $\|x\| \to \infty$,
bounded above on compact sets; Section 2). -/
def IsNormLike {d : ℕ} (V : State d → ℝ) : Prop :=
  Tendsto V (cobounded (State d)) atTop ∧ ∀ K : Set (State d), IsCompact K → BddAbove (V '' K)

lemma isNormLike_def {d : ℕ} (V : State d → ℝ) :
    IsNormLike V ↔
      Tendsto V (cobounded (State d)) atTop ∧
        ∀ K : Set (State d), IsCompact K → BddAbove (V '' K) :=
  Iff.rfl

/-- Rate function $f : [1, \infty) \to (0, \infty)$ admitting a non-negative, increasing,
concave extension to $[0, \infty)$ (Section 2). -/
def IsValidRateFunction (f : ℝ → ℝ) : Prop :=
  (∀ u ≥ 1, 0 < f u) ∧
    ∃ f_ext : ℝ → ℝ,
      (∀ u ≥ 1, f_ext u = f u) ∧
      (∀ u ≥ 0, 0 ≤ f_ext u) ∧
      MonotoneOn f_ext (Set.Ici 0) ∧
      ConcaveOn ℝ (Set.Ici 0) f_ext

lemma isValidRateFunction_def (f : ℝ → ℝ) :
    IsValidRateFunction f ↔
      (∀ u ≥ 1, 0 < f u) ∧
        ∃ f_ext : ℝ → ℝ,
          (∀ u ≥ 1, f_ext u = f u) ∧
          (∀ u ≥ 0, 0 ≤ f_ext u) ∧
          MonotoneOn f_ext (Set.Ici 0) ∧
          ConcaveOn ℝ (Set.Ici 0) f_ext :=
  Iff.rfl

/-- Discrete-time skeleton Lyapunov condition (eqs. (7)–(8)). -/
def SatisfiesDiscreteLyapunov {d : ℕ} (P : Kernel (State d) (State d))
    (V : State d → ℝ) (f : ℝ → ℝ) (C : ℝ) (K : Set (State d)) : Prop :=
  0 < C ∧ IsCompact K ∧ IsNormLike V ∧ IsValidRateFunction f ∧
    (∀ x, 1 ≤ V x) ∧
    (∀ x, Integrable V (P x)) ∧
    (∀ x, ∫ y, V y ∂(P x) - V x ≤ -f (V x) + C) ∧
    Kᶜ.Nonempty ∧ 2 * C < f (1 + sInf (V '' Kᶜ))

lemma satisfiesDiscreteLyapunov_def {d : ℕ} (P : Kernel (State d) (State d))
    (V : State d → ℝ) (f : ℝ → ℝ) (C : ℝ) (K : Set (State d)) :
    SatisfiesDiscreteLyapunov P V f C K ↔
      0 < C ∧ IsCompact K ∧ IsNormLike V ∧ IsValidRateFunction f ∧
        (∀ x, 1 ≤ V x) ∧
        (∀ x, Integrable V (P x)) ∧
        (∀ x, ∫ y, V y ∂(P x) - V x ≤ -f (V x) + C) ∧
        Kᶜ.Nonempty ∧ 2 * C < f (1 + sInf (V '' Kᶜ)) :=
  Iff.rfl

/-- Continuous-time generator Lyapunov condition (eq. (9)):
$\mathcal{L} V(x) \le -f(V(x)) + C$ for all $x \in \mathbb{R}^d$. -/
def SatisfiesGeneratorLyapunov {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    (V : State d → ℝ) (f : ℝ → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ IsNormLike V ∧ IsValidRateFunction f ∧
    (∀ x, 1 ≤ V x) ∧
    ∀ x, extendedGenerator ℓ k ν V x ≤ -f (V x) + C

lemma satisfiesGeneratorLyapunov_def {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    (V : State d → ℝ) (f : ℝ → ℝ) (C : ℝ) :
    SatisfiesGeneratorLyapunov ℓ k ν V f C ↔
      0 < C ∧ IsNormLike V ∧ IsValidRateFunction f ∧
        (∀ x, 1 ≤ V x) ∧
        ∀ x, extendedGenerator ℓ k ν V x ≤ -f (V x) + C :=
  Iff.rfl

/-- Primitive $F(t) := \int_1^t \frac{dw}{f(w)}$ in Kulik's convergence rate formula (eq. (10)). -/
noncomputable def kulikPrimitive (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ w in (1 : ℝ)..t, (f w)⁻¹

lemma kulikPrimitive_def (f : ℝ → ℝ) (t : ℝ) :
    kulikPrimitive f t = ∫ w in (1 : ℝ)..t, (f w)⁻¹ := by
  rfl

/-- Kulik's convergence rate function $\psi(t) := (f(F^{-1}(\gamma t)))^{-\delta}$ (eq. (10)). -/
noncomputable def kulikRateFunction (f : ℝ → ℝ) (γ δ t : ℝ) : ℝ :=
  (f (Function.invFunOn (kulikPrimitive f) (Set.Ici (1 : ℝ)) (γ * t)))⁻¹ ^ δ

lemma kulikRateFunction_def (f : ℝ → ℝ) (γ δ t : ℝ) :
    kulikRateFunction f γ δ t =
      (f (Function.invFunOn (kulikPrimitive f) (Set.Ici (1 : ℝ)) (γ * t)))⁻¹ ^ δ := by
  rfl

/-- Smoothed radial base function $\phi : \mathbb{R}^d \to \mathbb{R}_+$ of class
$C^2(\mathbb{R}^d)$ satisfying $\phi(x) = \|x\|$ for $\|x\| > 1$ and
$0 \le \phi(x) \le \|x\|$ for $\|x\| \le 1$ (Section 3, eq. (11)). -/
def IsSmoothRadialLyapunovBase {d : ℕ} (φ : State d → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧
    (∀ x, 0 ≤ φ x) ∧
    (∀ x, 1 < ‖x‖ → φ x = ‖x‖) ∧
    (∀ x, ‖x‖ ≤ 1 → φ x ≤ ‖x‖)

lemma isSmoothRadialLyapunovBase_def {d : ℕ} (φ : State d → ℝ) :
    IsSmoothRadialLyapunovBase φ ↔
      ContDiff ℝ 2 φ ∧
        (∀ x, 0 ≤ φ x) ∧
        (∀ x, 1 < ‖x‖ → φ x = ‖x‖) ∧
        (∀ x, ‖x‖ ≤ 1 → φ x ≤ ‖x‖) :=
  Iff.rfl

/-- Radial Lyapunov function $V(x) = 1 + \phi^p(x)$ for $p \in (0, 1)$ (eq. (11)). -/
noncomputable def radialLyapunov {d : ℕ} (φ : State d → ℝ) (p : ℝ) (x : State d) : ℝ :=
  1 + φ x ^ p

lemma radialLyapunov_def {d : ℕ} (φ : State d → ℝ) (p : ℝ) (x : State d) :
    radialLyapunov φ p x = 1 + φ x ^ p := by
  rfl

lemma one_le_radialLyapunov {d : ℕ} {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    (p : ℝ) (x : State d) :
    1 ≤ radialLyapunov φ p x := by
  rw [radialLyapunov_def]
  linarith [Real.rpow_nonneg (hφ.2.1 x) p]

lemma radialLyapunov_eq_of_one_lt_norm {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) (p : ℝ) {x : State d} (hx : 1 < ‖x‖) :
    radialLyapunov φ p x = 1 + ‖x‖ ^ p := by
  rw [radialLyapunov_def, hφ.2.2.1 x hx]

/-- Unit vector $e_x := x / \|x\|$ for $x \ne 0$, and $0$ for $x = 0$ (Section 3). -/
noncomputable def unitVec {d : ℕ} (x : State d) : State d :=
  if x = 0 then 0 else ‖x‖⁻¹ • x

lemma unitVec_def {d : ℕ} (x : State d) :
    unitVec x = if x = 0 then 0 else ‖x‖⁻¹ • x := by
  rfl

@[simp]
lemma unitVec_zero {d : ℕ} : unitVec (0 : State d) = 0 := by
  simp [unitVec]

lemma unitVec_of_ne_zero {d : ℕ} {x : State d} (hx : x ≠ 0) :
    unitVec x = ‖x‖⁻¹ • x := by
  simp [unitVec, hx]

lemma norm_unitVec_of_ne_zero {d : ℕ} {x : State d} (hx : x ≠ 0) :
    ‖unitVec x‖ = 1 := by
  rw [unitVec_of_ne_zero hx, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Cosine of the angle $\gamma_{x, u} := \cos \angle(e_x, e_u) = \langle e_x, e_u \rangle$
(eq. (12)). -/
noncomputable def angleCos {d : ℕ} (x u : State d) : ℝ :=
  inner ℝ (unitVec x) (unitVec u)

lemma angleCos_def {d : ℕ} (x u : State d) :
    angleCos x u = inner ℝ (unitVec x) (unitVec u) := by
  rfl

lemma angleCos_eq_inner_div {d : ℕ} {x u : State d} (hx : x ≠ 0) (hu : u ≠ 0) :
    angleCos x u = inner ℝ x u / (‖x‖ * ‖u‖) := by
  rw [angleCos_def, unitVec_of_ne_zero hx, unitVec_of_ne_zero hu,
    inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hu]

lemma abs_angleCos_le_one {d : ℕ} (x u : State d) : |angleCos x u| ≤ 1 := by
  by_cases hx : x = 0
  · simp [angleCos_def, hx]
  · by_cases hu : u = 0
    · simp [angleCos_def, hu]
    · rw [angleCos_def]
      calc |inner ℝ (unitVec x) (unitVec u)|
          ≤ ‖unitVec x‖ * ‖unitVec u‖ := abs_real_inner_le_norm _ _
        _ = 1 * 1 := by rw [norm_unitVec_of_ne_zero hx, norm_unitVec_of_ne_zero hu]
        _ = 1 := mul_one 1

/-- Jump ball $\mathcal{B}_x(r) := \{u \in \mathbb{R}^d : \|k(x, u)\| \le r\}$ (eq. (13)). -/
def jumpBall {d : ℕ} (k : State d → State d → State d) (x : State d) (r : ℝ) : Set (State d) :=
  {u | ‖k x u‖ ≤ r}

lemma jumpBall_def {d : ℕ} (k : State d → State d → State d) (x : State d) (r : ℝ) :
    jumpBall k x r = {u | ‖k x u‖ ≤ r} := by
  rfl

@[simp]
lemma mem_jumpBall_iff {d : ℕ} {k : State d → State d → State d} {x u : State d} {r : ℝ} :
    u ∈ jumpBall k x r ↔ ‖k x u‖ ≤ r :=
  Iff.rfl

/-- Jump annulus $\mathcal{A}_x(r, R) := \{u \in \mathbb{R}^d : r < \|k(x, u)\| \le R\}$
(eq. (13)). -/
def jumpAnnulus {d : ℕ} (k : State d → State d → State d)
    (x : State d) (r R : ℝ) : Set (State d) :=
  {u | r < ‖k x u‖ ∧ ‖k x u‖ ≤ R}

lemma jumpAnnulus_def {d : ℕ} (k : State d → State d → State d)
    (x : State d) (r R : ℝ) :
    jumpAnnulus k x r R = {u | r < ‖k x u‖ ∧ ‖k x u‖ ≤ R} := by
  rfl

@[simp]
lemma mem_jumpAnnulus_iff {d : ℕ} {k : State d → State d → State d} {x u : State d} {r R : ℝ} :
    u ∈ jumpAnnulus k x r R ↔ r < ‖k x u‖ ∧ ‖k x u‖ ≤ R :=
  Iff.rfl

/-- Drift component $\mathcal{L}^{drift} f(x)$ of the generator decomposition (eq. (14)). -/
noncomputable def driftGeneratorPart {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    (f : State d → ℝ) (x : State d) : ℝ :=
  fderiv ℝ f x (ℓ x + ∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖, k x u ∂ν)

lemma driftGeneratorPart_def {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    (f : State d → ℝ) (x : State d) :
    driftGeneratorPart ℓ k ν f x =
      fderiv ℝ f x (ℓ x + ∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖, k x u ∂ν) := by
  rfl

/-- Kernel component $\mathcal{L}^{ker} f(x)$ of the generator decomposition (eq. (14)). -/
noncomputable def kernelGeneratorPart {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (f : State d → ℝ) (x : State d) : ℝ :=
  ∫ u in puncturedState d,
    (f (x + k x u) - f x - if ‖k x u‖ ≤ ‖x‖ then fderiv ℝ f x (k x u) else 0) ∂ν

lemma kernelGeneratorPart_def {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (f : State d → ℝ) (x : State d) :
    kernelGeneratorPart k ν f x =
      ∫ u in puncturedState d,
        (f (x + k x u) - f x - if ‖k x u‖ ≤ ‖x‖ then fderiv ℝ f x (k x u) else 0) ∂ν := by
  rfl

/-- Small-jump "ball" component $\mathcal{L}^{ball} f(x)$ over $\mathcal{B}_x(\|x\|^\lambda)$
(eq. (17)). -/
noncomputable def ballGeneratorPart {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (lam : ℝ) (f : State d → ℝ) (x : State d) : ℝ :=
  ∫ u in puncturedState d ∩ jumpBall k x (‖x‖ ^ lam),
    (f (x + k x u) - f x - fderiv ℝ f x (k x u)) ∂ν

lemma ballGeneratorPart_def {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (lam : ℝ) (f : State d → ℝ) (x : State d) :
    ballGeneratorPart k ν lam f x =
      ∫ u in puncturedState d ∩ jumpBall k x (‖x‖ ^ lam),
        (f (x + k x u) - f x - fderiv ℝ f x (k x u)) ∂ν := by
  rfl

/-- Tail component $\mathcal{L}^{tail} f(x)$ over $\mathcal{B}_x(\|x\|^\lambda)^c$ (eq. (17)). -/
noncomputable def tailGeneratorPart {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (lam : ℝ) (f : State d → ℝ) (x : State d) : ℝ :=
  ∫ u in puncturedState d ∩ (jumpBall k x (‖x‖ ^ lam))ᶜ,
    (f (x + k x u) - f x -
      if ‖x‖ ^ lam < ‖k x u‖ ∧ ‖k x u‖ ≤ ‖x‖ then fderiv ℝ f x (k x u) else 0) ∂ν

lemma tailGeneratorPart_def {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (lam : ℝ) (f : State d → ℝ) (x : State d) :
    tailGeneratorPart k ν lam f x =
      ∫ u in puncturedState d ∩ (jumpBall k x (‖x‖ ^ lam))ᶜ,
        (f (x + k x u) - f x -
          if ‖x‖ ^ lam < ‖k x u‖ ∧ ‖k x u‖ ≤ ‖x‖ then fderiv ℝ f x (k x u) else 0) ∂ν := by
  rfl

/-- Intermediate "big-jump" component $\mathcal{L}^{big} f(x)$ over
$\mathcal{A}_x(\|x\|^\lambda, \|x\|)$ (eq. (18)). -/
noncomputable def bigGeneratorPart {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (lam : ℝ) (f : State d → ℝ) (x : State d) : ℝ :=
  ∫ u in puncturedState d ∩ jumpAnnulus k x (‖x‖ ^ lam) ‖x‖,
    (f (x + k x u) - f x - fderiv ℝ f x (k x u)) ∂ν

lemma bigGeneratorPart_def {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (lam : ℝ) (f : State d → ℝ) (x : State d) :
    bigGeneratorPart k ν lam f x =
      ∫ u in puncturedState d ∩ jumpAnnulus k x (‖x‖ ^ lam) ‖x‖,
        (f (x + k x u) - f x - fderiv ℝ f x (k x u)) ∂ν := by
  rfl

/-- Large-jump component $\mathcal{L}^{large} f(x)$ over $\mathcal{B}_x(\|x\|)^c$ (eq. (18)). -/
noncomputable def largeGeneratorPart {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (f : State d → ℝ) (x : State d) : ℝ :=
  ∫ u in puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ, (f (x + k x u) - f x) ∂ν

lemma largeGeneratorPart_def {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (f : State d → ℝ) (x : State d) :
    largeGeneratorPart k ν f x =
      ∫ u in puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ, (f (x + k x u) - f x) ∂ν := by
  rfl

/-- Drift growth comparison function $\phi^{drift}(x)$ (Section 3, eq. (15)):
$$\phi^{drift}(x) := \|x\|^{p-1} \max\left(\|\ell(x)\|,
  \int_{\mathcal{A}_x(1, \|x\|)} \|k(x, u)\| \nu(du)\right).$$ -/
noncomputable def phiDrift {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    (p : ℝ) (x : State d) : ℝ :=
  ‖x‖ ^ (p - 1) * max ‖ℓ x‖ (∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖, ‖k x u‖ ∂ν)

lemma phiDrift_def {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    (p : ℝ) (x : State d) :
    phiDrift ℓ k ν p x =
      ‖x‖ ^ (p - 1) * max ‖ℓ x‖ (∫ u in puncturedState d ∩ jumpAnnulus k x 1 ‖x‖, ‖k x u‖ ∂ν) := by
  rfl

/-- Small-jump upper growth function $\phi^{ball}_+(x)$ (eq. (19)). -/
noncomputable def phiBallPlus {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p lam : ℝ) (x : State d) : ℝ :=
  ‖x‖ ^ (p - 2) * ∫ u in puncturedState d ∩ jumpBall k x (‖x‖ ^ lam), ‖k x u‖ ^ 2 ∂ν

lemma phiBallPlus_def {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p lam : ℝ) (x : State d) :
    phiBallPlus k ν p lam x =
      ‖x‖ ^ (p - 2) * ∫ u in puncturedState d ∩ jumpBall k x (‖x‖ ^ lam), ‖k x u‖ ^ 2 ∂ν := by
  rfl

/-- Small-jump directional growth function $\phi^{ball}_-(x)$ (eq. (19)). -/
noncomputable def phiBallMinus {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p lam : ℝ) (x : State d) : ℝ :=
  ‖x‖ ^ (p - 2) *
    ∫ u in puncturedState d ∩ jumpBall k x (‖x‖ ^ lam), ‖k x u‖ ^ 2 * angleCos x (k x u) ^ 2 ∂ν

lemma phiBallMinus_def {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p lam : ℝ) (x : State d) :
    phiBallMinus k ν p lam x =
      ‖x‖ ^ (p - 2) *
        ∫ u in puncturedState d ∩ jumpBall k x (‖x‖ ^ lam),
          ‖k x u‖ ^ 2 * angleCos x (k x u) ^ 2 ∂ν := by
  rfl

/-- Big-jump growth function $\phi^{big}(x)$ (eq. (20)). -/
noncomputable def phiBig {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p lam : ℝ) (x : State d) : ℝ :=
  (p / 2) * ‖x‖ ^ (p - 1) *
    ∫ u in puncturedState d ∩ jumpAnnulus k x (‖x‖ ^ lam) ‖x‖, ‖k x u‖ ∂ν

lemma phiBig_def {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p lam : ℝ) (x : State d) :
    phiBig k ν p lam x =
      (p / 2) * ‖x‖ ^ (p - 1) *
        ∫ u in puncturedState d ∩ jumpAnnulus k x (‖x‖ ^ lam) ‖x‖, ‖k x u‖ ∂ν := by
  rfl

/-- Large-jump growth function $\phi^{large}(x)$ (eq. (21)). -/
noncomputable def phiLarge {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p : ℝ) (x : State d) : ℝ :=
  ∫ u in puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ, ‖k x u‖ ^ p ∂ν

lemma phiLarge_def {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p : ℝ) (x : State d) :
    phiLarge k ν p x =
      ∫ u in puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ, ‖k x u‖ ^ p ∂ν := by
  rfl

/-- Auxiliary annulus growth function $\phi^{ann}_\tau(x)$ (Section 5, eq. (35)):
$$\phi^{ann}_\tau(x) := \|x\|^{p-1}
  \int_{\mathcal{A}_x(\|x\|^\tau, \|x\|)} \|k(x, u)\| \, \nu(du).$$ -/
noncomputable def phiAnn {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p τ : ℝ) (x : State d) : ℝ :=
  ‖x‖ ^ (p - 1) *
    ∫ u in puncturedState d ∩ jumpAnnulus k x (‖x‖ ^ τ) ‖x‖, ‖k x u‖ ∂ν

lemma phiAnn_def {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p τ : ℝ) (x : State d) :
    phiAnn k ν p τ x =
      ‖x‖ ^ (p - 1) *
        ∫ u in puncturedState d ∩ jumpAnnulus k x (‖x‖ ^ τ) ‖x‖, ‖k x u‖ ∂ν := by
  rfl

/-- Directional thickness ratio $C^{ball} := \limsup_{\|x\| \to \infty}
\frac{\phi^{ball}_+(x)}{\phi^{ball}_-(x)}$ (eq. (23)). -/
noncomputable def constBall {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p lam : ℝ) : EReal :=
  limsup (fun x : State d ↦ ((phiBallPlus k ν p lam x / phiBallMinus k ν p lam x : ℝ) : EReal))
    (cobounded (State d))

lemma constBall_def {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p lam : ℝ) :
    constBall k ν p lam =
      limsup (fun x : State d ↦ ((phiBallPlus k ν p lam x / phiBallMinus k ν p lam x : ℝ) : EReal))
        (cobounded (State d)) := by
  rfl

/-- Big-to-drift ratio $C^{big} := \limsup_{\|x\| \to \infty}
\frac{\phi^{big}(x)}{\phi^{drift}(x)}$ (Section 3, eq. (24)). -/
noncomputable def constBig {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d)) (p lam : ℝ) : EReal :=
  limsup (fun x : State d ↦ ((phiBig k ν p lam x / phiDrift ℓ k ν p x : ℝ) : EReal))
    (cobounded (State d))

lemma constBig_def {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d)) (p lam : ℝ) :
    constBig ℓ k ν p lam =
      limsup (fun x : State d ↦ ((phiBig k ν p lam x / phiDrift ℓ k ν p x : ℝ) : EReal))
        (cobounded (State d)) := by
  rfl

/-- Large-to-drift ratio $C^{large} := \limsup_{\|x\| \to \infty}
\frac{\phi^{large}(x)}{\phi^{drift}(x)}$ (Section 3, eq. (24)). -/
noncomputable def constLarge {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d)) (p : ℝ) : EReal :=
  limsup (fun x : State d ↦ ((phiLarge k ν p x / phiDrift ℓ k ν p x : ℝ) : EReal))
    (cobounded (State d))

lemma constLarge_def {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d)) (p : ℝ) :
    constLarge ℓ k ν p =
      limsup (fun x : State d ↦ ((phiLarge k ν p x / phiDrift ℓ k ν p x : ℝ) : EReal))
        (cobounded (State d)) := by
  rfl

/-- Upper ball-to-drift ratio $\tilde{C}^{drift}_+ := \limsup_{\|x\| \to \infty}
\frac{\phi^{ball}_+(x)}{\phi^{drift}(x)}$ (Section 3, eq. (25)). -/
noncomputable def constTildeDriftPlus {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d)) (p lam : ℝ) : EReal :=
  limsup (fun x : State d ↦ ((phiBallPlus k ν p lam x / phiDrift ℓ k ν p x : ℝ) : EReal))
    (cobounded (State d))

lemma constTildeDriftPlus_def {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d)) (p lam : ℝ) :
    constTildeDriftPlus ℓ k ν p lam =
      limsup (fun x : State d ↦ ((phiBallPlus k ν p lam x / phiDrift ℓ k ν p x : ℝ) : EReal))
        (cobounded (State d)) := by
  rfl

/-- Lower ball-to-drift ratio $\tilde{C}^{drift}_- := \liminf_{\|x\| \to \infty}
\frac{\phi^{ball}_-(x)}{\phi^{drift}(x)}$ (Section 3, eq. (25)). -/
noncomputable def constTildeDriftMinus {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d)) (p lam : ℝ) : EReal :=
  liminf (fun x : State d ↦ ((phiBallMinus k ν p lam x / phiDrift ℓ k ν p x : ℝ) : EReal))
    (cobounded (State d))

lemma constTildeDriftMinus_def {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d)) (p lam : ℝ) :
    constTildeDriftMinus ℓ k ν p lam =
      liminf (fun x : State d ↦ ((phiBallMinus k ν p lam x / phiDrift ℓ k ν p x : ℝ) : EReal))
        (cobounded (State d)) := by
  rfl

/-- Lower drift-to-ball ratio $\tilde{C}^{ball}_+ := \liminf_{\|x\| \to \infty}
\frac{\phi^{drift}(x)}{\phi^{ball}_-(x)}$ (Section 3, eq. (26)). -/
noncomputable def constTildeBallPlus {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d)) (p lam : ℝ) : EReal :=
  liminf (fun x : State d ↦ ((phiDrift ℓ k ν p x / phiBallMinus k ν p lam x : ℝ) : EReal))
    (cobounded (State d))

lemma constTildeBallPlus_def {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d)) (p lam : ℝ) :
    constTildeBallPlus ℓ k ν p lam =
      liminf (fun x : State d ↦ ((phiDrift ℓ k ν p x / phiBallMinus k ν p lam x : ℝ) : EReal))
        (cobounded (State d)) := by
  rfl

/-- Upper drift-to-ball ratio $\tilde{C}^{ball}_- := \limsup_{\|x\| \to \infty}
\frac{\phi^{drift}(x)}{\phi^{ball}_-(x)}$ (Section 3, eq. (26)). -/
noncomputable def constTildeBallMinus {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d)) (p lam : ℝ) : EReal :=
  limsup (fun x : State d ↦ ((phiDrift ℓ k ν p x / phiBallMinus k ν p lam x : ℝ) : EReal))
    (cobounded (State d))

lemma constTildeBallMinus_def {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d)) (p lam : ℝ) :
    constTildeBallMinus ℓ k ν p lam =
      limsup (fun x : State d ↦ ((phiDrift ℓ k ν p x / phiBallMinus k ν p lam x : ℝ) : EReal))
        (cobounded (State d)) := by
  rfl

/-- Tail-to-ball ratio $\tilde{C}^{ball} := \limsup_{\|x\| \to \infty}
\frac{\max(\phi^{big}(x), \phi^{large}(x))}{\phi^{ball}_-(x)}$ (Theorem 1, Case 2). -/
noncomputable def constTildeBall {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p lam : ℝ) : EReal :=
  limsup (fun x : State d ↦
    ((max (phiBig k ν p lam x) (phiLarge k ν p x) / phiBallMinus k ν p lam x : ℝ) : EReal))
    (cobounded (State d))

lemma constTildeBall_def {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p lam : ℝ) :
    constTildeBall k ν p lam =
      limsup (fun x : State d ↦
        ((max (phiBig k ν p lam x) (phiLarge k ν p x) / phiBallMinus k ν p lam x : ℝ) : EReal))
        (cobounded (State d)) := by
  rfl

/-- Polynomial lower bound on $\phi^{drift}(x)$ for large $\|x\|$ (eq. (27)):
$\phi^{drift}(x) \ge K^{drift} \|x\|^{\gamma^{drift}}$ for $\|x\| \ge R$. -/
def HasDriftPowerLowerBound {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    (p K_drift γ_drift : ℝ) : Prop :=
  0 < K_drift ∧ ∃ R > 1, ∀ x : State d, R ≤ ‖x‖ → K_drift * ‖x‖ ^ γ_drift ≤ phiDrift ℓ k ν p x

lemma hasDriftPowerLowerBound_def {d : ℕ} (ℓ : State d → State d)
    (k : State d → State d → State d) (ν : Measure (State d))
    (p K_drift γ_drift : ℝ) :
    HasDriftPowerLowerBound ℓ k ν p K_drift γ_drift ↔
      0 < K_drift ∧ ∃ R > 1, ∀ x : State d, R ≤ ‖x‖ →
        K_drift * ‖x‖ ^ γ_drift ≤ phiDrift ℓ k ν p x :=
  Iff.rfl

/-- Polynomial lower bound on $\phi^{ball}_-(x)$ for large $\|x\|$ (eq. (28)):
$\phi^{ball}_-(x) \ge K^{ball} \|x\|^{\gamma^{ball}}$ for $\|x\| \ge R$. -/
def HasBallPowerLowerBound {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p lam K_ball γ_ball : ℝ) : Prop :=
  0 < K_ball ∧ ∃ R > 1, ∀ x : State d, R ≤ ‖x‖ → K_ball * ‖x‖ ^ γ_ball ≤ phiBallMinus k ν p lam x

lemma hasBallPowerLowerBound_def {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p lam K_ball γ_ball : ℝ) :
    HasBallPowerLowerBound k ν p lam K_ball γ_ball ↔
      0 < K_ball ∧ ∃ R > 1, ∀ x : State d, R ≤ ‖x‖ →
        K_ball * ‖x‖ ^ γ_ball ≤ phiBallMinus k ν p lam x :=
  Iff.rfl

end Papers.arxiv_2409_01720
