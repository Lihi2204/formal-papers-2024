module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Mendelson, Grigoris Paouris, Roman
   Vershynin, "Can we spot a fake?", arXiv:2410.18880 (v2), https://arxiv.org/abs/2410.18880.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Normed.Group.Pointwise

/-!
# Core Definitions for "Can we spot a fake?" (`arXiv:2410.18880v2`)

This module defines the geometric and probabilistic quantities introduced in Mendelson, Paouris,
and Vershynin, *Can we spot a fake?* (`arXiv:2410.18880v2`):

- `isOriginSymmetric` and `IsHighlySymmetric`: symmetry classes of adversary trick sets $T$.
- `inradius`: the Euclidean inradius $\rho(T) = \inf_{t \in T} \|t\|_2$.
- `width`, `gaussianWidth`, `scaledWidth`, and `scaledGaussianWidth`: $X$-width $w_X(T)$,
  Gaussian width $w(T)$, scaled $X$-width $\bar{w}_X(T)$, and scaled Gaussian width $\bar{w}(T)$.
- `IsDetectable` and `detectabilityRadius`: hypothesis-testing feasibility and detectability
  radius $r(T)$ under Minkowski difference $A - rT$.
- `proximityAcceptSet` and `polarHalfSpaceSet`: the proximity test acceptance region.
- `IsFocusedCover`, `focusedWidth`, and `focusedGaussianWidth`: focused $X$-width
  $\widetilde{w}_X(T)$ and focused Gaussian width $\widetilde{w}(T)$.
- `FocusedWidthLowerBoundConjecture` and `DetectabilityMonotonicityConjecture`: the two open
  questions posed in Section 5.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2410_18880

section Definitions

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A subset `T ⊆ ℝⁿ` is origin-symmetric if `t ∈ T` implies `-t ∈ T`. -/
@[expose] def isOriginSymmetric (T : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ t ∈ T, -t ∈ T

/-- The coordinate support `supp(x) = {i | xᵢ ≠ 0}` of a vector `x ∈ ℝⁿ`. -/
@[expose] def supportSet (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x.ofLp i ≠ 0

/-- **Definition 3.1**: a set `T ⊆ ℝⁿ` is *highly symmetric*
if whenever `x ∈ T`, every `y ∈ ℝⁿ` with `supp(y) = supp(x)` and `‖y‖₂ ≥ ‖x‖₂` also belongs to
`T`. -/
@[expose] def IsHighlySymmetric (T : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ T, ∀ y : EuclideanSpace ℝ (Fin n), supportSet y = supportSet x → ‖x‖ ≤ ‖y‖ → y ∈ T

/-- **Equation (2.1)**: the Euclidean inradius
`ρ(T) = inf_{t ∈ T} ‖t‖₂`. -/
@[expose] def inradius (T : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf (norm '' T)

/-- **Equation (1.5) & Section 4**: the `X`-width
`w_X(T) = 𝔼[sup_{t ∈ T} ⟪X, t⟫]` of a set `T ⊆ ℝⁿ` with respect to a random vector `X`. -/
@[expose] def width (X : Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω)
    (T : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ ω, sSup ((fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ (X ω) t) '' T) ∂P

/-- **Equation (1.5)**: the standard Gaussian width `w(T)` of `T ⊆ ℝⁿ`. -/
@[expose] def gaussianWidth (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  width id (stdGaussian (EuclideanSpace ℝ (Fin n))) T

/-- **Equation (1.4) & Section 4**: the scaled `X`-width
`w̄_X(T) = 𝔼[sup_{t ∈ T} ⟪X, t / ‖t‖₂²⟫]`. -/
@[expose] def scaledWidth (X : Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω)
    (T : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ ω, sSup ((fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ (X ω) t / ‖t‖ ^ 2) '' T) ∂P

/-- **Equation (1.4)**: the scaled Gaussian width `w̄(T)` of `T ⊆ ℝⁿ`. -/
@[expose] def scaledGaussianWidth (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  scaledWidth id (stdGaussian (EuclideanSpace ℝ (Fin n))) T

/-- **Equations (1.1)–(1.2)**: feasibility
of distinguishing real data `X` from insider-corrupted data `X + r t` (`t ∈ T`) at false-positive
level `α` and false-negative level `β` via a measurable acceptance region `A ⊆ ℝⁿ`. -/
@[expose] def IsDetectable (X : Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω)
    (T : Set (EuclideanSpace ℝ (Fin n))) (r α β : ℝ) : Prop :=
  ∃ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A ∧
    1 - α ≤ P.real {ω | X ω ∈ A} ∧ P.real {ω | X ω ∈ A - r • T} ≤ β

/-- **Section 1.1**: the detectability radius
`r(T) = sup { r > 0 : no measurable A satisfies γₙ(A) ≥ 0.9 and γₙ(A - rT) ≤ 0.1 }`. -/
@[expose] def detectabilityRadius (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup {r : ℝ | 0 < r ∧
    ¬ IsDetectable id (stdGaussian (EuclideanSpace ℝ (Fin n))) T r (1 / 10) (1 / 10)}

/-- **Section 2.1**: the proximity test acceptance region
`{ x ∈ ℝⁿ : ‖x‖₂ < ‖x - r t‖₂ for all t ∈ T }`. -/
@[expose] def proximityAcceptSet (r : ℝ) (T : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ t ∈ T, ‖x‖ < ‖x - r • t‖}

/-- The polar-scaled open half-space intersection
`K = { x ∈ ℝⁿ : ⟪x, t⟫ < ‖t‖₂² for all t ∈ T }` used in Theorem 2.1. -/
@[expose] def polarHalfSpaceSet (T : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ t ∈ T, inner ℝ x t < ‖t‖ ^ 2}

/-- **Definition 5.1**: an origin-symmetric focus set `S`
covering `T` in the sense that `∀ t ∈ T, ∃ s ∈ S, ⟪t, s⟫ ≥ 1`. -/
@[expose] def IsFocusedCover (T S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  isOriginSymmetric S ∧ ∀ t ∈ T, ∃ s ∈ S, 1 ≤ inner ℝ t s

/-- **Definition 5.1**: the focused `X`-width
`w̃_X(T) = inf { 𝔼[sup_{s ∈ S} ⟪X, s⟫₊] : S origin-symmetric with ∀ t ∈ T, ∃ s ∈ S, ⟪t, s⟫ ≥ 1 }`
taking values in `ℝ≥0∞`. -/
@[expose] def focusedWidth (X : Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω)
    (T : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ (S : Set (EuclideanSpace ℝ (Fin n))) (_ : IsFocusedCover T S),
    ∫⁻ ω, ⨆ s ∈ S, ENNReal.ofReal (inner ℝ (X ω) s) ∂P

/-- **Definition 5.1**: the focused Gaussian width `w̃(T)` of `T ⊆ ℝⁿ`. -/
@[expose] def focusedGaussianWidth (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  focusedWidth id (stdGaussian (EuclideanSpace ℝ (Fin n))) T

/-- **Equation (5.4)**: dual scaled focus set `H` (avoiding `0`) satisfying
`∀ t ∈ T, ∃ h ∈ H, ⟪t, h⟫ ≥ ‖h‖₂²`. -/
@[expose] def IsScaledFocusedCover (T H : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  isOriginSymmetric H ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ H ∧
    ∀ t ∈ T, ∃ h ∈ H, ‖h‖ ^ 2 ≤ inner ℝ t h

/-- **Section 5.5 (Open Conjecture 1)**: whether a lower bound analogous to Theorem 3.2 holds for
every origin-symmetric set `T` across all dimensions `n` with `w̄(T)` replaced by `w̃(T)` and
universal constants `c, C > 0`. -/
@[expose] def FocusedWidthLowerBoundConjecture : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))), isOriginSymmetric T → 0 < inradius T →
      ∀ (u r : ℝ), 0 < u → 0 ≤ r →
        r ≤ c * (focusedGaussianWidth n T).toReal - C * u / inradius T →
        ∀ (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A →
          (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A - r • T) ≥
            (stdGaussian (EuclideanSpace ℝ (Fin n))).real A - Real.exp (-u ^ 2 / 8)

/-- **Section 5.5 (Open Conjecture 2)**: monotonicity of detectability in the radius `r` for the
standard Gaussian distribution across all dimensions `n`. -/
@[expose] def DetectabilityMonotonicityConjecture : Prop :=
  ∀ (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))) (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ →
    IsDetectable id (stdGaussian (EuclideanSpace ℝ (Fin n))) T r₁ (1 / 10) (1 / 10) →
      IsDetectable id (stdGaussian (EuclideanSpace ℝ (Fin n))) T r₂ (1 / 10) (1 / 10)

end Definitions

/-! ### Basic Unfolding & Structural API -/

section API

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem isOriginSymmetric_def (T : Set (EuclideanSpace ℝ (Fin n))) :
    isOriginSymmetric T ↔ ∀ t ∈ T, -t ∈ T :=
  Iff.rfl

@[simp]
theorem mem_supportSet_iff (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    i ∈ supportSet x ↔ x.ofLp i ≠ 0 := by
  simp [supportSet]

@[simp]
theorem supportSet_zero : supportSet (0 : EuclideanSpace ℝ (Fin n)) = ∅ := by
  ext i; simp

theorem supportSet_smul {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    supportSet (c • x) = supportSet x := by
  ext i; simp [hc]

theorem isHighlySymmetric_def (T : Set (EuclideanSpace ℝ (Fin n))) :
    IsHighlySymmetric T ↔
      ∀ x ∈ T, ∀ y : EuclideanSpace ℝ (Fin n), supportSet y = supportSet x → ‖x‖ ≤ ‖y‖ → y ∈ T :=
  Iff.rfl

theorem inradius_def (T : Set (EuclideanSpace ℝ (Fin n))) :
    inradius T = sInf (norm '' T) :=
  rfl

theorem width_def (X : Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω)
    (T : Set (EuclideanSpace ℝ (Fin n))) :
    width X P T = ∫ ω, sSup ((fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ (X ω) t) '' T) ∂P :=
  rfl

theorem gaussianWidth_def (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))) :
    gaussianWidth n T = width id (stdGaussian (EuclideanSpace ℝ (Fin n))) T :=
  rfl

theorem scaledWidth_def (X : Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω)
    (T : Set (EuclideanSpace ℝ (Fin n))) :
    scaledWidth X P T =
      ∫ ω, sSup ((fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ (X ω) t / ‖t‖ ^ 2) '' T) ∂P :=
  rfl

theorem scaledGaussianWidth_def (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))) :
    scaledGaussianWidth n T = scaledWidth id (stdGaussian (EuclideanSpace ℝ (Fin n))) T :=
  rfl

theorem isDetectable_def (X : Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω)
    (T : Set (EuclideanSpace ℝ (Fin n))) (r α β : ℝ) :
    IsDetectable X P T r α β ↔
      ∃ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A ∧
        1 - α ≤ P.real {ω | X ω ∈ A} ∧ P.real {ω | X ω ∈ A - r • T} ≤ β :=
  Iff.rfl

theorem detectabilityRadius_def (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))) :
    detectabilityRadius n T = sSup {r : ℝ | 0 < r ∧
      ¬ IsDetectable id (stdGaussian (EuclideanSpace ℝ (Fin n))) T r (1 / 10) (1 / 10)} :=
  rfl

theorem proximityAcceptSet_def (r : ℝ) (T : Set (EuclideanSpace ℝ (Fin n))) :
    proximityAcceptSet r T = {x | ∀ t ∈ T, ‖x‖ < ‖x - r • t‖} :=
  rfl

theorem polarHalfSpaceSet_def (T : Set (EuclideanSpace ℝ (Fin n))) :
    polarHalfSpaceSet T = {x | ∀ t ∈ T, inner ℝ x t < ‖t‖ ^ 2} :=
  rfl

theorem isFocusedCover_def (T S : Set (EuclideanSpace ℝ (Fin n))) :
    IsFocusedCover T S ↔
      isOriginSymmetric S ∧ ∀ t ∈ T, ∃ s ∈ S, 1 ≤ inner ℝ t s :=
  Iff.rfl

theorem focusedWidth_def (X : Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω)
    (T : Set (EuclideanSpace ℝ (Fin n))) :
    focusedWidth X P T =
      ⨅ (S : Set (EuclideanSpace ℝ (Fin n))) (_ : IsFocusedCover T S),
        ∫⁻ ω, ⨆ s ∈ S, ENNReal.ofReal (inner ℝ (X ω) s) ∂P :=
  rfl

theorem focusedGaussianWidth_def (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))) :
    focusedGaussianWidth n T = focusedWidth id (stdGaussian (EuclideanSpace ℝ (Fin n))) T :=
  rfl

theorem isScaledFocusedCover_def (T H : Set (EuclideanSpace ℝ (Fin n))) :
    IsScaledFocusedCover T H ↔
      isOriginSymmetric H ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ H ∧
        ∀ t ∈ T, ∃ h ∈ H, ‖h‖ ^ 2 ≤ inner ℝ t h :=
  Iff.rfl

theorem focusedWidthLowerBoundConjecture_def :
    FocusedWidthLowerBoundConjecture ↔
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))), isOriginSymmetric T → 0 < inradius T →
          ∀ (u r : ℝ), 0 < u → 0 ≤ r →
            r ≤ c * (focusedGaussianWidth n T).toReal - C * u / inradius T →
            ∀ (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A →
              (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A - r • T) ≥
                (stdGaussian (EuclideanSpace ℝ (Fin n))).real A - Real.exp (-u ^ 2 / 8) :=
  Iff.rfl

theorem detectabilityMonotonicityConjecture_def :
    DetectabilityMonotonicityConjecture ↔
      ∀ (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))) (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ →
        IsDetectable id (stdGaussian (EuclideanSpace ℝ (Fin n))) T r₁ (1 / 10) (1 / 10) →
          IsDetectable id (stdGaussian (EuclideanSpace ℝ (Fin n))) T r₂ (1 / 10) (1 / 10) :=
  Iff.rfl

theorem inradius_nonneg (T : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ inradius T := by
  by_cases hT : T.Nonempty
  · exact le_csInf (hT.image norm) fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  · rw [Set.not_nonempty_iff_eq_empty] at hT
    simp [inradius, hT]

theorem nonempty_of_inradius_pos {T : Set (EuclideanSpace ℝ (Fin n))} (hρ : 0 < inradius T) :
    T.Nonempty := by
  by_contra hT
  rw [Set.not_nonempty_iff_eq_empty] at hT
  simp [inradius, hT] at hρ

theorem inradius_le {T : Set (EuclideanSpace ℝ (Fin n))} {t : EuclideanSpace ℝ (Fin n)}
    (ht : t ∈ T) : inradius T ≤ ‖t‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨t, ht, rfl⟩

theorem norm_pos_of_inradius_pos {T : Set (EuclideanSpace ℝ (Fin n))} (hρ : 0 < inradius T)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ T) : 0 < ‖t‖ :=
  lt_of_lt_of_le hρ (inradius_le ht)

theorem ne_zero_of_inradius_pos {T : Set (EuclideanSpace ℝ (Fin n))} (hρ : 0 < inradius T)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ T) : t ≠ 0 :=
  norm_pos_iff.mp (norm_pos_of_inradius_pos hρ ht)

/-- For any set `T` with `0 < inradius T`, the scaled support function
`x ↦ sup_{t ∈ T} ⟪x, t / ‖t‖₂²⟫` is `(1 / inradius T)`-Lipschitz on `ℝⁿ`. -/
theorem lipschitzWith_scaledSup {T : Set (EuclideanSpace ℝ (Fin n))} (hρ : 0 < inradius T) :
    LipschitzWith ⟨1 / inradius T, by positivity⟩
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        sSup ((fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x t / ‖t‖ ^ 2) '' T)) := by
  have hT_ne : T.Nonempty := nonempty_of_inradius_pos hρ
  have hterm_lip : ∀ t ∈ T, LipschitzWith ⟨1 / inradius T, by positivity⟩
      (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x t / ‖t‖ ^ 2) := by
    intro t ht
    have ht_pos : 0 < ‖t‖ := norm_pos_of_inradius_pos hρ ht
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, ← sub_div, ← inner_sub_left]
    calc |inner ℝ (x - y) t / ‖t‖ ^ 2|
        = |inner ℝ (x - y) t| / ‖t‖ ^ 2 := by rw [abs_div, abs_sq]
      _ ≤ (‖x - y‖ * ‖t‖) / ‖t‖ ^ 2 :=
          div_le_div_of_nonneg_right (abs_real_inner_le_norm (x - y) t) (sq_nonneg _)
      _ = ‖x - y‖ / ‖t‖ := by field_simp [ht_pos.ne']
      _ ≤ (1 / inradius T) * dist x y := by
          rw [dist_eq_norm, one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (norm_nonneg _) hρ (inradius_le ht)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hbdd : ∀ z : EuclideanSpace ℝ (Fin n),
      BddAbove ((fun t ↦ inner ℝ z t / ‖t‖ ^ 2) '' T) := by
    intro z
    refine ⟨‖z‖ / inradius T, fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_⟩
    have ht_pos : 0 < ‖t‖ := norm_pos_of_inradius_pos hρ ht
    calc inner ℝ z t / ‖t‖ ^ 2
        ≤ (‖z‖ * ‖t‖) / ‖t‖ ^ 2 :=
          div_le_div_of_nonneg_right (real_inner_le_norm z t) (sq_nonneg _)
      _ = ‖z‖ / ‖t‖ := by field_simp [ht_pos.ne']
      _ ≤ ‖z‖ / inradius T := div_le_div_of_nonneg_left (norm_nonneg _) hρ (inradius_le ht)
  rw [Real.dist_eq, abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    refine csSup_le (hT_ne.image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_
    have h1 := (hterm_lip t ht).dist_le_mul x y
    rw [Real.dist_eq, abs_le] at h1
    have h2 : inner ℝ x t / ‖t‖ ^ 2 ≤
        sSup ((fun s ↦ inner ℝ x s / ‖s‖ ^ 2) '' T) := le_csSup (hbdd x) ⟨t, ht, rfl⟩
    linarith
  · rw [tsub_le_iff_right]
    refine csSup_le (hT_ne.image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_
    have h1 := (hterm_lip t ht).dist_le_mul x y
    rw [Real.dist_eq, abs_le] at h1
    have h2 : inner ℝ y t / ‖t‖ ^ 2 ≤
        sSup ((fun s ↦ inner ℝ y s / ‖s‖ ^ 2) '' T) := le_csSup (hbdd y) ⟨t, ht, rfl⟩
    linarith

/-- Any Minkowski difference `A - B` with `A` open is open (and hence measurable) for any `B`. -/
theorem isOpen_sub_of_isOpen {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : IsOpen A) :
    IsOpen (A - B) := by
  have heq : A - B = ⋃ b ∈ B, (fun x ↦ x + b) ⁻¹' A := by
    ext x
    simp only [Set.mem_sub, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨b, hb, by simpa using ha⟩
    · rintro ⟨b, hb, hxb⟩
      exact ⟨x + b, hxb, b, hb, add_sub_cancel_right x b⟩
  rw [heq]
  exact isOpen_biUnion fun b _ ↦ hA.preimage (by fun_prop)

/-- **Section 2.1**: for `r > 0`, the proximity test acceptance region equals `(r / 2) • K`. -/
theorem proximityAcceptSet_eq_smul_polarHalfSpaceSet {r : ℝ} (hr : 0 < r)
    (T : Set (EuclideanSpace ℝ (Fin n))) :
    proximityAcceptSet r T = (r / 2) • polarHalfSpaceSet T := by
  have hr2 : 0 < r / 2 := by positivity
  ext x
  simp only [proximityAcceptSet, polarHalfSpaceSet, Set.mem_ofPred_eq,
    Set.mem_smul_set_iff_inv_smul_mem₀ hr2.ne']
  refine forall₂_congr fun t _ ↦ ?_
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul,
    Real.norm_of_nonneg hr.le, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
    inv_mul_lt_iff₀ hr2]
  constructor
  · intro h
    have h1 : 0 < r * (r * ‖t‖ ^ 2 - 2 * inner ℝ x t) := by nlinarith
    have h2 : 0 < r * ‖t‖ ^ 2 - 2 * inner ℝ x t := pos_of_mul_pos_right h1 hr.le
    nlinarith
  · intro h
    have h2 : 0 < r * ‖t‖ ^ 2 - 2 * inner ℝ x t := by nlinarith
    have h1 : 0 < r * (r * ‖t‖ ^ 2 - 2 * inner ℝ x t) := mul_pos hr h2
    nlinarith

end API

end Papers.arxiv_2410_18880
