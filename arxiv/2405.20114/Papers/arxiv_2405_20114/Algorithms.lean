module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yuan Gao, Sebastian U.
   Stich, "Towards Faster Decentralized Stochastic Optimization with Communication Compression",
   arXiv:2405.20114 (v2), https://arxiv.org/abs/2405.20114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20114.Defs
public import Papers.arxiv_2405_20114.Compressors
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Algorithms 1 & 2 (`MoTEF` & `MoTEF-VR`), Tracking Invariants, History, and Error Functionals

Formalization in Lean with standard Lean axioms of the joint state `MotefState`, single-step
updates and iterates for `MoTEF` and `MoTEF-VR`,
the gradient-tracking conservation invariants (Lemma 6), filtration history predicates
(`DependsOnHistory`, `DependsOnPostGradHistory`), componentwise `L^2(μ)` integrability, and all
Lyapunov error functionals from `arXiv:2405.20114v2`.

## Main declarations

* `Papers.arxiv_2405_20114.MotefState`, `Papers.arxiv_2405_20114.nextX`,
  `Papers.arxiv_2405_20114.stochGradMatrix`, `Papers.arxiv_2405_20114.trackingStep`,
  `Papers.arxiv_2405_20114.motefStep`, `Papers.arxiv_2405_20114.motefIter`,
  `Papers.arxiv_2405_20114.motefVRStep`, `Papers.arxiv_2405_20114.motefVRIter`: state
  transitions and trajectories for Algorithms 1 and 2.
* `Papers.arxiv_2405_20114.avgCol_motefIter_V`,
  `Papers.arxiv_2405_20114.avgCol_motefIter_X_succ`,
  `Papers.arxiv_2405_20114.avgCol_motefVRIter_V`,
  `Papers.arxiv_2405_20114.avgCol_motefVRIter_X_succ`: Lemma 6 gradient-tracking invariants.
* `Papers.arxiv_2405_20114.SameHistory`, `Papers.arxiv_2405_20114.DependsOnHistory`,
  `Papers.arxiv_2405_20114.SamePostGradHistory`,
  `Papers.arxiv_2405_20114.DependsOnPostGradHistory`: step-`t` and post-gradient adaptedness.
* `Papers.arxiv_2405_20114.MatrixMemLp`, `Papers.arxiv_2405_20114.StateMemLp`: `L^2(μ)`
  integrability predicates on random matrices and algorithmic states.
* `Papers.arxiv_2405_20114.F_err`, `Papers.arxiv_2405_20114.hatG_err`,
  `Papers.arxiv_2405_20114.tildeG_err`, `Papers.arxiv_2405_20114.Omega1_err`–
  `Papers.arxiv_2405_20114.Omega5_err`, `Papers.arxiv_2405_20114.expectedGradSq`: Lyapunov
  error functionals.

## Source correspondence

* Section 3:
  * Algorithm 1: `motefStep`, `motefIter`.
  * Algorithm 2: `motefVRStep`, `motefVRIter`.
  * Equations (7)–(9): `F_err`, `hatG_err`, `tildeG_err`, `Omega1_err`–`Omega5_err`,
    `expectedGradSq`.
* Appendix B, Lemma 6 (lines 708–732):
  `avgCol_trackingStep_V`, `avgCol_nextX`, `avgCol_motefIter_V`, `avgCol_motefIter_X_succ`,
  `avgCol_motefVRIter_V`, `avgCol_motefVRIter_X_succ`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2405_20114

section StatesAndTransitions

variable {d n : ℕ} {Ω : Type*}

/-- Joint algorithmic state `(X^t, H^t, M^t, V^t, G^t)` of `MoTEF` and `MoTEF-VR`. -/
@[ext]
structure MotefState (d n : ℕ) where
  /-- Stacked local model parameters `X^t ∈ ℝ^{d × n}`. -/
  X : Matrix (Fin d) (Fin n) ℝ
  /-- Stacked error-feedback communication buffers `H^t ∈ ℝ^{d × n}` for model gossip. -/
  H : Matrix (Fin d) (Fin n) ℝ
  /-- Stacked local momentum / variance-reduced gradient estimators `M^t ∈ ℝ^{d × n}`. -/
  M : Matrix (Fin d) (Fin n) ℝ
  /-- Stacked gradient-tracking buffers `V^t ∈ ℝ^{d × n}`. -/
  V : Matrix (Fin d) (Fin n) ℝ
  /-- Stacked error-feedback communication buffers `G^t ∈ ℝ^{d × n}` for gradient tracking. -/
  G : Matrix (Fin d) (Fin n) ℝ

/-- Primal parameter update `X^{t+1} = X^t + γ H^t (W - I) - η V^t`. -/
def nextX (γ η : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (s : MotefState d n) : Matrix (Fin d) (Fin n) ℝ :=
  s.X + γ • (s.H * (W - 1)) - η • s.V

/-- Defining formula for `nextX`. -/
theorem nextX_def (γ η : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (s : MotefState d n) :
    nextX γ η W s = s.X + γ • (s.H * (W - 1)) - η • s.V := by rfl

/-- Stacked local stochastic gradient matrix `∇̃F(X) = [g_1(x_1), …, g_n(x_n)] ∈ ℝ^{d × n}`. -/
def stochGradMatrix (g : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  ofCols (fun i ↦ g i ω (colVec X i))

/-- Defining formula for `stochGradMatrix`. -/
theorem stochGradMatrix_def (g : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (X : Matrix (Fin d) (Fin n) ℝ) :
    stochGradMatrix g ω X = ofCols (fun i ↦ g i ω (colVec X i)) := by rfl

/-- The `i`-th column of `stochGradMatrix g ω X` is `g i ω (colVec X i)`. -/
@[simp, grind =] theorem colVec_stochGradMatrix
    (g : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    colVec (stochGradMatrix g ω X) i = g i ω (colVec X i) := by simp [stochGradMatrix_def]

/-- Shared error-feedback and gradient-tracking transition step given `M_next = M^{t+1}`. -/
def trackingStep (γ η : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M_next : Matrix (Fin d) (Fin n) ℝ) (ω : Ω) (s : MotefState d n) : MotefState d n :=
  let X' := nextX γ η W s
  let H' := s.H + compressMatrix Ch ω (X' - s.H)
  let V' := s.V + γ • (s.G * (W - 1)) + M_next - s.M
  let G' := s.G + compressMatrix Cg ω (V' - s.G)
  ⟨X', H', M_next, V', G'⟩

/-- `X`-component of `trackingStep`. -/
@[simp, grind =] theorem trackingStep_X (γ η : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M_next : Matrix (Fin d) (Fin n) ℝ) (ω : Ω) (s : MotefState d n) :
    (trackingStep γ η W Ch Cg M_next ω s).X = nextX γ η W s := by rfl

/-- `H`-component of `trackingStep`. -/
@[simp, grind =] theorem trackingStep_H (γ η : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M_next : Matrix (Fin d) (Fin n) ℝ) (ω : Ω) (s : MotefState d n) :
    (trackingStep γ η W Ch Cg M_next ω s).H =
      s.H + compressMatrix Ch ω (nextX γ η W s - s.H) := by rfl

/-- `M`-component of `trackingStep`. -/
@[simp, grind =] theorem trackingStep_M (γ η : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M_next : Matrix (Fin d) (Fin n) ℝ) (ω : Ω) (s : MotefState d n) :
    (trackingStep γ η W Ch Cg M_next ω s).M = M_next := by rfl

/-- `V`-component of `trackingStep`. -/
@[simp, grind =] theorem trackingStep_V (γ η : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M_next : Matrix (Fin d) (Fin n) ℝ) (ω : Ω) (s : MotefState d n) :
    (trackingStep γ η W Ch Cg M_next ω s).V =
      s.V + γ • (s.G * (W - 1)) + M_next - s.M := by rfl

/-- `G`-component of `trackingStep`. -/
@[simp, grind =] theorem trackingStep_G (γ η : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M_next : Matrix (Fin d) (Fin n) ℝ) (ω : Ω) (s : MotefState d n) :
    (trackingStep γ η W Ch Cg M_next ω s).G =
      s.G + compressMatrix Cg ω ((s.V + γ • (s.G * (W - 1)) + M_next - s.M) - s.G) := by
  rfl

/-- One iteration step of `MoTEF` with Polyak momentum update
`M^{t+1} = (1 - lmb) M^t + lmb ∇̃F(X^{t+1})`. -/
def motefStep (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (s : MotefState d n) : MotefState d n :=
  trackingStep γ η W Ch Cg ((1 - lmb) • s.M + lmb • stochGradMatrix g ω (nextX γ η W s)) ω s

/-- Defining formula for `motefStep`. -/
theorem motefStep_def (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (s : MotefState d n) :
    motefStep γ η lmb W Ch Cg g ω s =
      trackingStep γ η W Ch Cg
        ((1 - lmb) • s.M + lmb • stochGradMatrix g ω (nextX γ η W s)) ω s := by rfl

/-- Trajectory iterates of `MoTEF` starting from initial state `s₀ : Ω → MotefState d n`. -/
def motefIter (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) : ℕ → Ω → MotefState d n
  | 0, ω => s₀ ω
  | t + 1, ω => motefStep γ η lmb W (Ch t) (Cg t) (g t) ω (motefIter γ η lmb W Ch Cg g s₀ t ω)

/-- Initial iterate of `motefIter`. -/
@[simp, grind =] theorem motefIter_zero (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) (ω : Ω) : motefIter γ η lmb W Ch Cg g s₀ 0 ω = s₀ ω := by rfl

/-- Successor step of `motefIter`. -/
@[simp, grind =] theorem motefIter_succ (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) (t : ℕ) (ω : Ω) :
    motefIter γ η lmb W Ch Cg g s₀ (t + 1) ω =
      motefStep γ η lmb W (Ch t) (Cg t) (g t) ω
        (motefIter γ η lmb W Ch Cg g s₀ t ω) := by rfl

/-- One iteration step of `MoTEF-VR` with `STORM`-type variance-reduced
momentum update `M^{t+1} = ∇̃F(X^{t+1}, Ξ^{t+1}) + (1 - lmb) (M^t - ∇̃F(X^t, Ξ^{t+1}))`. -/
def motefVRStep (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (s : MotefState d n) : MotefState d n :=
  trackingStep γ η W Ch Cg
    (stochGradMatrix g ω (nextX γ η W s) + (1 - lmb) • (s.M - stochGradMatrix g ω s.X)) ω s

/-- Defining formula for `motefVRStep`. -/
theorem motefVRStep_def (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (s : MotefState d n) :
    motefVRStep γ η lmb W Ch Cg g ω s =
      trackingStep γ η W Ch Cg
        (stochGradMatrix g ω (nextX γ η W s) +
          (1 - lmb) • (s.M - stochGradMatrix g ω s.X)) ω s := by rfl

/-- Trajectory iterates of `MoTEF-VR` starting from initial state `s₀ : Ω → MotefState d n`. -/
def motefVRIter (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) : ℕ → Ω → MotefState d n
  | 0, ω => s₀ ω
  | t + 1, ω => motefVRStep γ η lmb W (Ch t) (Cg t) (g t) ω (motefVRIter γ η lmb W Ch Cg g s₀ t ω)

/-- Initial iterate of `motefVRIter`. -/
@[simp, grind =] theorem motefVRIter_zero (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) (ω : Ω) : motefVRIter γ η lmb W Ch Cg g s₀ 0 ω = s₀ ω := by rfl

/-- Successor step of `motefVRIter`. -/
@[simp, grind =] theorem motefVRIter_succ (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) (t : ℕ) (ω : Ω) :
    motefVRIter γ η lmb W Ch Cg g s₀ (t + 1) ω =
      motefVRStep γ η lmb W (Ch t) (Cg t) (g t) ω
        (motefVRIter γ η lmb W Ch Cg g s₀ t ω) := by rfl

end StatesAndTransitions

/-! ### Tracking invariants (Lemma 6) -/

section TrackingInvariants

variable {d n : ℕ} {Ω : Type*}

/-- Column sum of `nextX γ η W s` under a mixing matrix `W`. -/
theorem sumCols_nextX {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hW : IsMixingMatrix W ρ)
    (γ η : ℝ) (s : MotefState d n) :
    sumCols (nextX γ η W s) = sumCols s.X - η • sumCols s.V := by
  simp [nextX_def, hW.sumCols_mul_sub_one]

/-- Column average of `nextX γ η W s` under a mixing matrix `W`. -/
theorem avgCol_nextX {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hW : IsMixingMatrix W ρ)
    (γ η : ℝ) (s : MotefState d n) :
    avgCol (nextX γ η W s) = avgCol s.X - η • avgCol s.V := by
  simp [nextX_def, hW.avgCol_mul_sub_one]

/-- One-step column-sum tracking conservation `sumCols V' = sumCols M'`. -/
theorem sumCols_trackingStep_V {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hW : IsMixingMatrix W ρ)
    (γ η : ℝ) (Ch Cg : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M_next : Matrix (Fin d) (Fin n) ℝ) (ω : Ω) (s : MotefState d n)
    (hVM : sumCols s.V = sumCols s.M) :
    sumCols (trackingStep γ η W Ch Cg M_next ω s).V =
      sumCols (trackingStep γ η W Ch Cg M_next ω s).M := by
  simp [hW.sumCols_mul_sub_one, hVM]

/-- One-step column-average tracking conservation `avgCol V' = avgCol M'`. -/
theorem avgCol_trackingStep_V {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hW : IsMixingMatrix W ρ)
    (γ η : ℝ) (Ch Cg : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M_next : Matrix (Fin d) (Fin n) ℝ) (ω : Ω) (s : MotefState d n)
    (hVM : avgCol s.V = avgCol s.M) :
    avgCol (trackingStep γ η W Ch Cg M_next ω s).V =
      avgCol (trackingStep γ η W Ch Cg M_next ω s).M := by
  simp [hW.avgCol_mul_sub_one, hVM]

/-- Gradient-tracking conservation `avgCol V^t = avgCol M^t` for `MoTEF` iterates. -/
theorem avgCol_motefIter_V {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hW : IsMixingMatrix W ρ)
    (γ η lmb : ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {s₀ : Ω → MotefState d n} (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    (t : ℕ) (ω : Ω) :
    avgCol (motefIter γ η lmb W Ch Cg g s₀ t ω).V =
      avgCol (motefIter γ η lmb W Ch Cg g s₀ t ω).M := by
  induction t with
  | zero => exact hinit ω
  | succ t ih =>
    rw [motefIter_succ, motefStep_def]
    exact avgCol_trackingStep_V hW γ η (Ch t) (Cg t) _ ω _ ih

/-- Column-sum tracking conservation `sumCols V^t = sumCols M^t` for `MoTEF` iterates when
`n ≠ 0`. -/
theorem sumCols_motefIter_V [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hW : IsMixingMatrix W ρ) (γ η lmb : ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {s₀ : Ω → MotefState d n} (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    (t : ℕ) (ω : Ω) :
    sumCols (motefIter γ η lmb W Ch Cg g s₀ t ω).V =
      sumCols (motefIter γ η lmb W Ch Cg g s₀ t ω).M := by
  rw [sumCols_eq_smul_avgCol, sumCols_eq_smul_avgCol, avgCol_motefIter_V hW γ η lmb Ch Cg g hinit]

/-- Average-iterate recursion `x̄^{t+1} = x̄^t - η m̄^t` for `MoTEF`. -/
theorem avgCol_motefIter_X_succ {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hW : IsMixingMatrix W ρ)
    (γ η lmb : ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {s₀ : Ω → MotefState d n} (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    (t : ℕ) (ω : Ω) :
    avgCol (motefIter γ η lmb W Ch Cg g s₀ (t + 1) ω).X =
      avgCol (motefIter γ η lmb W Ch Cg g s₀ t ω).X -
        η • avgCol (motefIter γ η lmb W Ch Cg g s₀ t ω).M := by
  rw [motefIter_succ, motefStep_def, trackingStep_X, avgCol_nextX hW,
    avgCol_motefIter_V hW γ η lmb Ch Cg g hinit t ω]

/-- Gradient-tracking conservation `avgCol V^t = avgCol M^t` for `MoTEF-VR` iterates. -/
theorem avgCol_motefVRIter_V {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hW : IsMixingMatrix W ρ)
    (γ η lmb : ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {s₀ : Ω → MotefState d n} (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    (t : ℕ) (ω : Ω) :
    avgCol (motefVRIter γ η lmb W Ch Cg g s₀ t ω).V =
      avgCol (motefVRIter γ η lmb W Ch Cg g s₀ t ω).M := by
  induction t with
  | zero => exact hinit ω
  | succ t ih =>
    rw [motefVRIter_succ, motefVRStep_def]
    exact avgCol_trackingStep_V hW γ η (Ch t) (Cg t) _ ω _ ih

/-- Column-sum tracking conservation `sumCols V^t = sumCols M^t` for `MoTEF-VR` iterates when
`n ≠ 0`. -/
theorem sumCols_motefVRIter_V [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hW : IsMixingMatrix W ρ) (γ η lmb : ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {s₀ : Ω → MotefState d n} (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    (t : ℕ) (ω : Ω) :
    sumCols (motefVRIter γ η lmb W Ch Cg g s₀ t ω).V =
      sumCols (motefVRIter γ η lmb W Ch Cg g s₀ t ω).M := by
  rw [sumCols_eq_smul_avgCol, sumCols_eq_smul_avgCol,
    avgCol_motefVRIter_V hW γ η lmb Ch Cg g hinit]

/-- Average-iterate recursion `x̄^{t+1} = x̄^t - η m̄^t` for `MoTEF-VR`. -/
theorem avgCol_motefVRIter_X_succ {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hW : IsMixingMatrix W ρ) (γ η lmb : ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {s₀ : Ω → MotefState d n} (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    (t : ℕ) (ω : Ω) :
    avgCol (motefVRIter γ η lmb W Ch Cg g s₀ (t + 1) ω).X =
      avgCol (motefVRIter γ η lmb W Ch Cg g s₀ t ω).X -
        η • avgCol (motefVRIter γ η lmb W Ch Cg g s₀ t ω).M := by
  rw [motefVRIter_succ, motefVRStep_def, trackingStep_X, avgCol_nextX hW,
    avgCol_motefVRIter_V hW γ η lmb Ch Cg g hinit t ω]

end TrackingInvariants

/-! ### Filtration history and post-gradient adaptedness -/

section HistoryAdaptedness

variable {d n : ℕ} {Ω : Type*}

/-- Two sample paths `ω₁, ω₂ : Ω` share the same filtration history up to iteration `t` if they
agree on `s₀` and on `(Ch k i, Cg k i, g k i)` for all `k < t` and `i : Fin n`. -/
def SameHistory (s₀ : Ω → MotefState d n)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω₁ ω₂ : Ω) : Prop :=
  s₀ ω₁ = s₀ ω₂ ∧
    ∀ k < t, ∀ i : Fin n, Ch k i ω₁ = Ch k i ω₂ ∧ Cg k i ω₁ = Cg k i ω₂ ∧ g k i ω₁ = g k i ω₂

/-- Defining formula for `SameHistory`. -/
theorem sameHistory_def (s₀ : Ω → MotefState d n)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω₁ ω₂ : Ω) :
    SameHistory s₀ Ch Cg g t ω₁ ω₂ =
      (s₀ ω₁ = s₀ ω₂ ∧
        ∀ k < t, ∀ i : Fin n,
          Ch k i ω₁ = Ch k i ω₂ ∧ Cg k i ω₁ = Cg k i ω₂ ∧ g k i ω₁ = g k i ω₂) := by rfl

/-- Unfolding equivalence for `SameHistory`. -/
@[simp, grind =] theorem sameHistory_iff {s₀ : Ω → MotefState d n}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℕ} {ω₁ ω₂ : Ω} :
    SameHistory s₀ Ch Cg g t ω₁ ω₂ ↔
      s₀ ω₁ = s₀ ω₂ ∧
        ∀ k < t, ∀ i : Fin n,
          Ch k i ω₁ = Ch k i ω₂ ∧ Cg k i ω₁ = Cg k i ω₂ ∧ g k i ω₁ = g k i ω₂ := by rfl

/-- Two sample paths `ω₁, ω₂ : Ω` share the same post-gradient history at step `t` if they
satisfy `SameHistory s₀ Ch Cg g t ω₁ ω₂` and also agree on `g t i` for all `i : Fin n`. -/
def SamePostGradHistory (s₀ : Ω → MotefState d n)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω₁ ω₂ : Ω) : Prop :=
  SameHistory s₀ Ch Cg g t ω₁ ω₂ ∧ ∀ i : Fin n, g t i ω₁ = g t i ω₂

/-- Defining formula for `SamePostGradHistory`. -/
theorem samePostGradHistory_def (s₀ : Ω → MotefState d n)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω₁ ω₂ : Ω) :
    SamePostGradHistory s₀ Ch Cg g t ω₁ ω₂ =
      (SameHistory s₀ Ch Cg g t ω₁ ω₂ ∧ ∀ i : Fin n, g t i ω₁ = g t i ω₂) := by rfl

/-- Unfolding equivalence for `SamePostGradHistory`. -/
@[simp, grind =] theorem samePostGradHistory_iff {s₀ : Ω → MotefState d n}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℕ} {ω₁ ω₂ : Ω} :
    SamePostGradHistory s₀ Ch Cg g t ω₁ ω₂ ↔
      SameHistory s₀ Ch Cg g t ω₁ ω₂ ∧ ∀ i : Fin n, g t i ω₁ = g t i ω₂ := by rfl

/-- A random variable `Y : Ω → α` is adapted to the history up to step `t` if `Y ω₁ = Y ω₂`
whenever `SameHistory s₀ Ch Cg g t ω₁ ω₂`. -/
def DependsOnHistory {α : Type*} (s₀ : Ω → MotefState d n)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (Y : Ω → α) : Prop :=
  ∀ ⦃ω₁ ω₂ : Ω⦄, SameHistory s₀ Ch Cg g t ω₁ ω₂ → Y ω₁ = Y ω₂

/-- Defining formula for `DependsOnHistory`. -/
theorem dependsOnHistory_def {α : Type*} (s₀ : Ω → MotefState d n)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (Y : Ω → α) :
    DependsOnHistory s₀ Ch Cg g t Y =
      (∀ ⦃ω₁ ω₂ : Ω⦄, SameHistory s₀ Ch Cg g t ω₁ ω₂ → Y ω₁ = Y ω₂) := by rfl

/-- A random variable `Y : Ω → α` is adapted to the post-gradient history at step `t` if
`Y ω₁ = Y ω₂` whenever `SamePostGradHistory s₀ Ch Cg g t ω₁ ω₂`. -/
def DependsOnPostGradHistory {α : Type*} (s₀ : Ω → MotefState d n)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (Y : Ω → α) : Prop :=
  ∀ ⦃ω₁ ω₂ : Ω⦄, SamePostGradHistory s₀ Ch Cg g t ω₁ ω₂ → Y ω₁ = Y ω₂

/-- Defining formula for `DependsOnPostGradHistory`. -/
theorem dependsOnPostGradHistory_def {α : Type*} (s₀ : Ω → MotefState d n)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (Y : Ω → α) :
    DependsOnPostGradHistory s₀ Ch Cg g t Y =
      (∀ ⦃ω₁ ω₂ : Ω⦄, SamePostGradHistory s₀ Ch Cg g t ω₁ ω₂ → Y ω₁ = Y ω₂) := by rfl

namespace DependsOnHistory

variable {α β γ_ty : Type*} {s₀ : Ω → MotefState d n}
  {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}

/-- Every constant random variable depends on history at any step `t`. -/
theorem const (c : α) : DependsOnHistory s₀ Ch Cg g t (fun _ : Ω ↦ c) := by
  rw [dependsOnHistory_def]; exact fun _ _ _ ↦ rfl

/-- The initial state `s₀` depends on history at step `0`. -/
theorem init : DependsOnHistory s₀ Ch Cg g 0 s₀ := by
  rw [dependsOnHistory_def]; exact fun _ _ h ↦ (sameHistory_iff.1 h).1

/-- Monotonicity of `DependsOnHistory` in the time index `t₁ ≤ t₂`. -/
theorem mono {t₁ t₂ : ℕ} {Y : Ω → α} (hY : DependsOnHistory s₀ Ch Cg g t₁ Y) (hle : t₁ ≤ t₂) :
    DependsOnHistory s₀ Ch Cg g t₂ Y := by
  rw [dependsOnHistory_def] at hY ⊢
  intro ω₁ ω₂ h
  obtain ⟨h0, hhist⟩ := sameHistory_iff.1 h
  exact hY (sameHistory_iff.2 ⟨h0, fun k hk ↦ hhist k (hk.trans_le hle)⟩)

/-- Post-composition of a history-adapted random variable with a deterministic function. -/
theorem comp {Y : Ω → α} (hY : DependsOnHistory s₀ Ch Cg g t Y) (F : α → β) :
    DependsOnHistory s₀ Ch Cg g t (fun ω ↦ F (Y ω)) := by
  rw [dependsOnHistory_def] at hY ⊢
  exact fun _ _ h ↦ congrArg F (hY h)

/-- Binary composition of two history-adapted random variables. -/
theorem comp₂ {Y₁ : Ω → α} {Y₂ : Ω → β} (hY₁ : DependsOnHistory s₀ Ch Cg g t Y₁)
    (hY₂ : DependsOnHistory s₀ Ch Cg g t Y₂) (F : α → β → γ_ty) :
    DependsOnHistory s₀ Ch Cg g t (fun ω ↦ F (Y₁ ω) (Y₂ ω)) := by
  rw [dependsOnHistory_def] at hY₁ hY₂ ⊢
  exact fun _ _ h ↦ congrArg₂ F (hY₁ h) (hY₂ h)

/-- Any step-`t` history-adapted variable is also post-gradient history-adapted at step `t`. -/
theorem dependsOnPostGradHistory {Y : Ω → α} (hY : DependsOnHistory s₀ Ch Cg g t Y) :
    DependsOnPostGradHistory s₀ Ch Cg g t Y := by
  rw [dependsOnHistory_def] at hY
  rw [dependsOnPostGradHistory_def]
  exact fun _ _ h ↦ hY (samePostGradHistory_iff.1 h).1

/-- Applying `stochGradMatrix (g t)` to a step-`t` adapted matrix yields a step-`t` post-gradient
adapted matrix. -/
theorem stochGradMatrix_postGrad {X : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hX : DependsOnHistory s₀ Ch Cg g t X) :
    DependsOnPostGradHistory s₀ Ch Cg g t
      (fun ω ↦ Papers.arxiv_2405_20114.stochGradMatrix (g t) ω (X ω)) := by
  rw [dependsOnHistory_def] at hX
  rw [dependsOnPostGradHistory_def]
  intro ω₁ ω₂ h
  obtain ⟨hhist, hg⟩ := samePostGradHistory_iff.1 h
  have hX_eq : X ω₁ = X ω₂ := hX hhist
  ext j i
  simp [Papers.arxiv_2405_20114.stochGradMatrix_def, hX_eq, hg i]

/-- Applying `stochGradMatrix (g t)` to a step-`t` adapted matrix yields a step-`(t + 1)` adapted
matrix. -/
theorem stochGradMatrix {X : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hX : DependsOnHistory s₀ Ch Cg g t X) :
    DependsOnHistory s₀ Ch Cg g (t + 1)
      (fun ω ↦ Papers.arxiv_2405_20114.stochGradMatrix (g t) ω (X ω)) := by
  rw [dependsOnHistory_def] at hX ⊢
  intro ω₁ ω₂ h
  obtain ⟨h0, hhist⟩ := sameHistory_iff.1 h
  have hX_eq : X ω₁ = X ω₂ := hX (sameHistory_iff.2 ⟨h0, fun k hk ↦ hhist k (Nat.lt_succ_of_lt hk)⟩)
  ext j i
  have hg_eq : g t i ω₁ = g t i ω₂ := (hhist t (Nat.lt_succ_self t) i).2.2
  simp [Papers.arxiv_2405_20114.stochGradMatrix_def, hX_eq, hg_eq]

/-- Applying `trackingStep` at time `t` to a step-`t` adapted state and a step-`(t + 1)` adapted
momentum matrix yields a step-`(t + 1)` adapted state. -/
theorem trackingStep (γ η : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    {M_next : Ω → Matrix (Fin d) (Fin n) ℝ} {S : Ω → MotefState d n}
    (hM : DependsOnHistory s₀ Ch Cg g (t + 1) M_next) (hS : DependsOnHistory s₀ Ch Cg g t S) :
    DependsOnHistory s₀ Ch Cg g (t + 1)
      (fun ω ↦ Papers.arxiv_2405_20114.trackingStep γ η W (Ch t) (Cg t) (M_next ω) ω (S ω)) := by
  rw [dependsOnHistory_def] at hM hS ⊢
  intro ω₁ ω₂ h
  obtain ⟨h0, hhist⟩ := sameHistory_iff.1 h
  have hS_eq : S ω₁ = S ω₂ := hS (sameHistory_iff.2 ⟨h0, fun k hk ↦ hhist k (Nat.lt_succ_of_lt hk)⟩)
  have hM_eq : M_next ω₁ = M_next ω₂ := hM h
  have hCh (i : Fin n) : Ch t i ω₁ = Ch t i ω₂ := (hhist t (Nat.lt_succ_self t) i).1
  have hCg (i : Fin n) : Cg t i ω₁ = Cg t i ω₂ := (hhist t (Nat.lt_succ_self t) i).2.1
  ext <;> simp [Papers.arxiv_2405_20114.trackingStep, compressMatrix_def,
    hS_eq, hM_eq, hCh, hCg]

end DependsOnHistory

namespace DependsOnPostGradHistory

variable {α β γ_ty : Type*} {s₀ : Ω → MotefState d n}
  {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}

/-- Every constant random variable depends on post-gradient history at step `t`. -/
theorem const (c : α) : DependsOnPostGradHistory s₀ Ch Cg g t (fun _ : Ω ↦ c) :=
  (DependsOnHistory.const c).dependsOnPostGradHistory

/-- Post-composition of a post-gradient history-adapted variable with a deterministic function. -/
theorem comp {Y : Ω → α} (hY : DependsOnPostGradHistory s₀ Ch Cg g t Y) (F : α → β) :
    DependsOnPostGradHistory s₀ Ch Cg g t (fun ω ↦ F (Y ω)) := by
  rw [dependsOnPostGradHistory_def] at hY ⊢
  exact fun _ _ h ↦ congrArg F (hY h)

/-- Binary composition of two post-gradient history-adapted random variables. -/
theorem comp₂ {Y₁ : Ω → α} {Y₂ : Ω → β} (hY₁ : DependsOnPostGradHistory s₀ Ch Cg g t Y₁)
    (hY₂ : DependsOnPostGradHistory s₀ Ch Cg g t Y₂) (F : α → β → γ_ty) :
    DependsOnPostGradHistory s₀ Ch Cg g t (fun ω ↦ F (Y₁ ω) (Y₂ ω)) := by
  rw [dependsOnPostGradHistory_def] at hY₁ hY₂ ⊢
  exact fun _ _ h ↦ congrArg₂ F (hY₁ h) (hY₂ h)

/-- Every post-gradient history-adapted variable at step `t` is step-`(t + 1)` history-adapted. -/
theorem dependsOnHistory_succ {Y : Ω → α} (hY : DependsOnPostGradHistory s₀ Ch Cg g t Y) :
    DependsOnHistory s₀ Ch Cg g (t + 1) Y := by
  rw [dependsOnPostGradHistory_def] at hY
  rw [dependsOnHistory_def]
  intro ω₁ ω₂ h
  obtain ⟨h0, hhist⟩ := sameHistory_iff.1 h
  refine hY (samePostGradHistory_iff.2 ⟨sameHistory_iff.2 ⟨h0, ?_⟩, ?_⟩)
  · exact fun k hk ↦ hhist k (Nat.lt_succ_of_lt hk)
  · exact fun i ↦ (hhist t (Nat.lt_succ_self t) i).2.2

end DependsOnPostGradHistory

/-- Every iterate `motefIter γ η lmb W Ch Cg g s₀ t` depends only on the history up to step `t`. -/
theorem dependsOnHistory_motefIter (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) (t : ℕ) :
    DependsOnHistory s₀ Ch Cg g t (motefIter γ η lmb W Ch Cg g s₀ t) := by
  induction t with
  | zero => exact DependsOnHistory.init
  | succ t ih =>
    have hX' := ih.comp (nextX γ η W)
    have hM' := DependsOnHistory.comp₂ ((ih.comp MotefState.M).mono (Nat.le_succ t))
      hX'.stochGradMatrix (fun A B ↦ (1 - lmb) • A + lmb • B)
    exact DependsOnHistory.trackingStep γ η W hM' ih

/-- The pre-compression gradient-tracking target `V^{t+1} - G^t` of `MoTEF` at step `t` depends
only on the post-gradient history at step `t`. -/
theorem dependsOnPostGradHistory_motefIter_V_succ_sub_G (γ η lmb : ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) (t : ℕ) :
    DependsOnPostGradHistory s₀ Ch Cg g t
      (fun ω ↦
        ((motefIter γ η lmb W Ch Cg g s₀ t ω).V +
          γ • ((motefIter γ η lmb W Ch Cg g s₀ t ω).G * (W - 1)) +
          ((1 - lmb) • (motefIter γ η lmb W Ch Cg g s₀ t ω).M +
            lmb • stochGradMatrix (g t) ω (nextX γ η W (motefIter γ η lmb W Ch Cg g s₀ t ω))) -
          (motefIter γ η lmb W Ch Cg g s₀ t ω).M) -
          (motefIter γ η lmb W Ch Cg g s₀ t ω).G) := by
  have hdS := dependsOnHistory_motefIter γ η lmb W Ch Cg g s₀ t
  have hX' := hdS.comp (nextX γ η W)
  have hM' := ((hdS.comp MotefState.M).dependsOnPostGradHistory).comp₂ hX'.stochGradMatrix_postGrad
    (fun A B ↦ (1 - lmb) • A + lmb • B)
  exact (hdS.dependsOnPostGradHistory).comp₂ hM'
    (fun s M_next ↦ (s.V + γ • (s.G * (W - 1)) + M_next - s.M) - s.G)

/-- Every iterate `motefVRIter` at step `t` depends only on the history up to step `t`. -/
theorem dependsOnHistory_motefVRIter (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) (t : ℕ) :
    DependsOnHistory s₀ Ch Cg g t (motefVRIter γ η lmb W Ch Cg g s₀ t) := by
  induction t with
  | zero => exact DependsOnHistory.init
  | succ t ih =>
    have hX := ih.comp MotefState.X
    have hX' := ih.comp (nextX γ η W)
    have hM' := DependsOnHistory.comp₂ hX'.stochGradMatrix
      (DependsOnHistory.comp₂ ((ih.comp MotefState.M).mono (Nat.le_succ t))
        hX.stochGradMatrix (fun A B ↦ A - B)) (fun A B ↦ A + (1 - lmb) • B)
    exact DependsOnHistory.trackingStep γ η W hM' ih

/-- The pre-compression gradient-tracking target `V^{t+1} - G^t` of `MoTEF-VR` at step `t`
depends only on the post-gradient history at step `t`. -/
theorem dependsOnPostGradHistory_motefVRIter_V_succ_sub_G (γ η lmb : ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n) (t : ℕ) :
    DependsOnPostGradHistory s₀ Ch Cg g t
      (fun ω ↦
        ((motefVRIter γ η lmb W Ch Cg g s₀ t ω).V +
          γ • ((motefVRIter γ η lmb W Ch Cg g s₀ t ω).G * (W - 1)) +
          (stochGradMatrix (g t) ω (nextX γ η W (motefVRIter γ η lmb W Ch Cg g s₀ t ω)) +
            (1 - lmb) • ((motefVRIter γ η lmb W Ch Cg g s₀ t ω).M -
              stochGradMatrix (g t) ω (motefVRIter γ η lmb W Ch Cg g s₀ t ω).X)) -
          (motefVRIter γ η lmb W Ch Cg g s₀ t ω).M) -
          (motefVRIter γ η lmb W Ch Cg g s₀ t ω).G) := by
  have hdS := dependsOnHistory_motefVRIter γ η lmb W Ch Cg g s₀ t
  have hX := hdS.comp MotefState.X
  have hX' := hdS.comp (nextX γ η W)
  have hM' := hX'.stochGradMatrix_postGrad.comp₂
    (((hdS.comp MotefState.M).dependsOnPostGradHistory).comp₂ hX.stochGradMatrix_postGrad
      (fun A B ↦ A - B))
    (fun A B ↦ A + (1 - lmb) • B)
  exact (hdS.dependsOnPostGradHistory).comp₂ hM'
    (fun s M_next ↦ (s.V + γ • (s.G * (W - 1)) + M_next - s.M) - s.G)

end HistoryAdaptedness

/-! ### Componentwise `L^2(μ)` integrability and error functionals -/

section MemLpAndErrors

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_two_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

private lemma memLp_two_integrable_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ := by
  have h_eq : (fun ω ↦ ⟪f ω, g ω⟫_ℝ) =
      fun ω ↦ (2 : ℝ)⁻¹ * (‖f ω + g ω‖ ^ 2 - ‖f ω‖ ^ 2 - ‖g ω‖ ^ 2) := by
    ext ω; linarith [norm_add_sq_real (f ω) (g ω)]
  rw [h_eq]
  exact (((memLp_two_integrable_norm_sq (hf.add hg)).sub
    (memLp_two_integrable_norm_sq hf)).sub (memLp_two_integrable_norm_sq hg)).const_mul _

/-- Column-wise `L^2(μ)` integrability of a random matrix `X : Ω → Matrix (Fin d) (Fin n) ℝ`. -/
def MatrixMemLp (X : Ω → Matrix (Fin d) (Fin n) ℝ) (μ : Measure Ω) : Prop :=
  ∀ i : Fin n, MemLp (fun ω ↦ colVec (X ω) i) 2 μ

/-- Defining formula for `MatrixMemLp`. -/
theorem matrixMemLp_def (X : Ω → Matrix (Fin d) (Fin n) ℝ) (μ : Measure Ω) :
    MatrixMemLp X μ = (∀ i : Fin n, MemLp (fun ω ↦ colVec (X ω) i) 2 μ) := by rfl

/-- Unfolding equivalence for `MatrixMemLp`. -/
@[simp, grind =] theorem matrixMemLp_iff {X : Ω → Matrix (Fin d) (Fin n) ℝ} {μ : Measure Ω} :
    MatrixMemLp X μ ↔ ∀ i : Fin n, MemLp (fun ω ↦ colVec (X ω) i) 2 μ := by rfl

namespace MatrixMemLp

variable {μ : Measure Ω} {X Y : Ω → Matrix (Fin d) (Fin n) ℝ}

/-- Addition of `MatrixMemLp` random matrices. -/
theorem add (hX : MatrixMemLp X μ) (hY : MatrixMemLp Y μ) :
    MatrixMemLp (fun ω ↦ X ω + Y ω) μ := by
  intro i; simp_rw [colVec_add]
  exact ((matrixMemLp_iff.1 hX) i).add ((matrixMemLp_iff.1 hY) i)

/-- Subtraction of `MatrixMemLp` random matrices. -/
theorem sub (hX : MatrixMemLp X μ) (hY : MatrixMemLp Y μ) :
    MatrixMemLp (fun ω ↦ X ω - Y ω) μ := by
  intro i; simp_rw [colVec_sub]
  exact ((matrixMemLp_iff.1 hX) i).sub ((matrixMemLp_iff.1 hY) i)

/-- Scalar multiplication of a `MatrixMemLp` random matrix. -/
theorem smul (c : ℝ) (hX : MatrixMemLp X μ) :
    MatrixMemLp (fun ω ↦ c • X ω) μ := by
  intro i; simp_rw [colVec_smul]
  exact ((matrixMemLp_iff.1 hX) i).const_smul c

/-- Right multiplication of a `MatrixMemLp` random matrix by a deterministic matrix `A`. -/
theorem mul_const (hX : MatrixMemLp X μ) (A : Matrix (Fin n) (Fin n) ℝ) :
    MatrixMemLp (fun ω ↦ X ω * A) μ := by
  intro i; simp_rw [colVec_mul]
  exact memLp_finsetSum Finset.univ fun k _ ↦ ((matrixMemLp_iff.1 hX) k).const_smul (A k i)

/-- `sumCols` of a `MatrixMemLp` random matrix belongs to `MemLp · 2 μ`. -/
theorem sumCols (hX : MatrixMemLp X μ) :
    MemLp (fun ω ↦ Papers.arxiv_2405_20114.sumCols (X ω)) 2 μ := by
  simp_rw [sumCols_def]
  exact memLp_finsetSum Finset.univ fun i _ ↦ (matrixMemLp_iff.1 hX) i

/-- `avgCol` of a `MatrixMemLp` random matrix belongs to `MemLp · 2 μ`. -/
theorem avgCol (hX : MatrixMemLp X μ) :
    MemLp (fun ω ↦ Papers.arxiv_2405_20114.avgCol (X ω)) 2 μ := by
  simp_rw [avgCol_def]; exact hX.sumCols.const_smul (n : ℝ)⁻¹

/-- `replicateCol` of an `L^2(μ)` random vector satisfies `MatrixMemLp`. -/
theorem replicateCol {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : MemLp v 2 μ) :
    MatrixMemLp (fun ω ↦ Papers.arxiv_2405_20114.replicateCol (n := n) (v ω)) μ := by
  intro i; simp_rw [colVec_replicateCol]; exact hv

/-- The Frobenius inner product of two `MatrixMemLp` random matrices is integrable. -/
theorem integrable_frobenius_inner (hX : MatrixMemLp X μ) (hY : MatrixMemLp Y μ) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) μ := by
  simp_rw [frobenius_inner_eq_sum_colVec]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    memLp_two_integrable_inner ((matrixMemLp_iff.1 hX) i) ((matrixMemLp_iff.1 hY) i)

/-- The squared Frobenius norm of a `MatrixMemLp` random matrix is integrable. -/
theorem integrable_frobenius_norm_sq (hX : MatrixMemLp X μ) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ := by
  simp_rw [frobenius_norm_sq_eq_sum_colVec]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    memLp_two_integrable_norm_sq ((matrixMemLp_iff.1 hX) i)

end MatrixMemLp

/-- Componentwise `L^2(μ)` integrability of a random algorithm state `S : Ω → MotefState d n`. -/
def StateMemLp (S : Ω → MotefState d n) (μ : Measure Ω) : Prop :=
  MatrixMemLp (fun ω ↦ (S ω).X) μ ∧ MatrixMemLp (fun ω ↦ (S ω).H) μ ∧
    MatrixMemLp (fun ω ↦ (S ω).M) μ ∧ MatrixMemLp (fun ω ↦ (S ω).V) μ ∧
    MatrixMemLp (fun ω ↦ (S ω).G) μ

/-- Defining formula for `StateMemLp`. -/
theorem stateMemLp_def (S : Ω → MotefState d n) (μ : Measure Ω) :
    StateMemLp S μ =
      (MatrixMemLp (fun ω ↦ (S ω).X) μ ∧ MatrixMemLp (fun ω ↦ (S ω).H) μ ∧
        MatrixMemLp (fun ω ↦ (S ω).M) μ ∧ MatrixMemLp (fun ω ↦ (S ω).V) μ ∧
        MatrixMemLp (fun ω ↦ (S ω).G) μ) := by rfl

/-- Unfolding equivalence for `StateMemLp`. -/
@[simp, grind =] theorem stateMemLp_iff {S : Ω → MotefState d n} {μ : Measure Ω} :
    StateMemLp S μ ↔
      MatrixMemLp (fun ω ↦ (S ω).X) μ ∧ MatrixMemLp (fun ω ↦ (S ω).H) μ ∧
        MatrixMemLp (fun ω ↦ (S ω).M) μ ∧ MatrixMemLp (fun ω ↦ (S ω).V) μ ∧
        MatrixMemLp (fun ω ↦ (S ω).G) μ := by rfl

namespace StateMemLp

variable {μ : Measure Ω} {S : Ω → MotefState d n}

/-- `X`-component is `MatrixMemLp`. -/
theorem X (hS : StateMemLp S μ) : MatrixMemLp (fun ω ↦ (S ω).X) μ :=
  (stateMemLp_iff.1 hS).1
/-- `H`-component is `MatrixMemLp`. -/
theorem H (hS : StateMemLp S μ) : MatrixMemLp (fun ω ↦ (S ω).H) μ :=
  (stateMemLp_iff.1 hS).2.1
/-- `M`-component is `MatrixMemLp`. -/
theorem M (hS : StateMemLp S μ) : MatrixMemLp (fun ω ↦ (S ω).M) μ :=
  (stateMemLp_iff.1 hS).2.2.1
/-- `V`-component is `MatrixMemLp`. -/
theorem V (hS : StateMemLp S μ) : MatrixMemLp (fun ω ↦ (S ω).V) μ :=
  (stateMemLp_iff.1 hS).2.2.2.1
/-- `G`-component is `MatrixMemLp`. -/
theorem G (hS : StateMemLp S μ) : MatrixMemLp (fun ω ↦ (S ω).G) μ :=
  (stateMemLp_iff.1 hS).2.2.2.2

/-- `nextX` preserves `MatrixMemLp`. -/
theorem nextX (hS : StateMemLp S μ) (γ η : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    MatrixMemLp (fun ω ↦ Papers.arxiv_2405_20114.nextX γ η W (S ω)) μ := by
  simp_rw [nextX_def]
  exact (hS.X.add ((hS.H.mul_const (W - 1)).smul γ)).sub (hS.V.smul η)

end StateMemLp

/-- Expected function suboptimality gap `F^t = 𝔼[f(x̄^t) - f^⋆]`. -/
def F_err (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) : ℝ :=
  ∫ ω, (globalObj f (avgCol (S t ω).X) - fStar) ∂μ

/-- Defining formula for `F_err`. -/
theorem F_err_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    F_err f fStar μ S t = ∫ ω, (globalObj f (avgCol (S t ω).X) - fStar) ∂μ := by rfl

/-- Column-sum momentum error `Ĝ^t = 𝔼[‖∇F(X^t) 1 - M^t 1‖^2]`. -/
def hatG_err (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) : ℝ :=
  ∫ ω, ‖sumCols (gradMatrix gradF (S t ω).X) - sumCols (S t ω).M‖ ^ 2 ∂μ

/-- Defining formula for `hatG_err`. -/
theorem hatG_err_def (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    hatG_err gradF μ S t =
      ∫ ω, ‖sumCols (gradMatrix gradF (S t ω).X) - sumCols (S t ω).M‖ ^ 2 ∂μ := by rfl

/-- Frobenius momentum error `G̃^t = 𝔼[‖∇F(X^t) - M^t‖_F^2]`. -/
def tildeG_err (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) : ℝ :=
  ∫ ω, ‖gradMatrix gradF (S t ω).X - (S t ω).M‖ ^ 2 ∂μ

/-- Defining formula for `tildeG_err`. -/
theorem tildeG_err_def (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    tildeG_err gradF μ S t = ∫ ω, ‖gradMatrix gradF (S t ω).X - (S t ω).M‖ ^ 2 ∂μ := by rfl

/-- Primal compression error `Ω_1^t = 𝔼[‖H^t - X^t‖_F^2]`. -/
def Omega1_err (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) : ℝ :=
  ∫ ω, ‖(S t ω).H - (S t ω).X‖ ^ 2 ∂μ

/-- Defining formula for `Omega1_err`. -/
theorem Omega1_err_def (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    Omega1_err μ S t = ∫ ω, ‖(S t ω).H - (S t ω).X‖ ^ 2 ∂μ := by rfl

/-- Gradient-tracking compression error `Ω_2^t = 𝔼[‖G^t - V^t‖_F^2]`. -/
def Omega2_err (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) : ℝ :=
  ∫ ω, ‖(S t ω).G - (S t ω).V‖ ^ 2 ∂μ

/-- Defining formula for `Omega2_err`. -/
theorem Omega2_err_def (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    Omega2_err μ S t = ∫ ω, ‖(S t ω).G - (S t ω).V‖ ^ 2 ∂μ := by rfl

/-- Primal consensus error `Ω_3^t = 𝔼[‖X^t - x̄^t 1ᵀ‖_F^2]`. -/
def Omega3_err (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) : ℝ :=
  ∫ ω, ‖(S t ω).X - replicateCol (avgCol (S t ω).X)‖ ^ 2 ∂μ

/-- Defining formula for `Omega3_err`. -/
theorem Omega3_err_def (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    Omega3_err μ S t = ∫ ω, ‖(S t ω).X - replicateCol (avgCol (S t ω).X)‖ ^ 2 ∂μ := by rfl

/-- Gradient-tracking consensus error `Ω_4^t = 𝔼[‖V^t - v̄^t 1ᵀ‖_F^2]`. -/
def Omega4_err (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) : ℝ :=
  ∫ ω, ‖(S t ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2 ∂μ

/-- Defining formula for `Omega4_err`. -/
theorem Omega4_err_def (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    Omega4_err μ S t = ∫ ω, ‖(S t ω).V - replicateCol (avgCol (S t ω).V)‖ ^ 2 ∂μ := by rfl

/-- Average tracking direction energy `Ω_5^t = 𝔼[‖v̄^t‖^2]`. -/
def Omega5_err (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) : ℝ :=
  ∫ ω, ‖avgCol (S t ω).V‖ ^ 2 ∂μ

/-- Defining formula for `Omega5_err`. -/
theorem Omega5_err_def (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    Omega5_err μ S t = ∫ ω, ‖avgCol (S t ω).V‖ ^ 2 ∂μ := by rfl

/-- Expected squared global gradient norm `𝔼[‖∇f(x̄^t)‖^2]`. -/
def expectedGradSq (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) : ℝ :=
  ∫ ω, ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2 ∂μ

/-- Defining formula for `expectedGradSq`. -/
theorem expectedGradSq_def (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    expectedGradSq gradF μ S t = ∫ ω, ‖globalGrad gradF (avgCol (S t ω).X)‖ ^ 2 ∂μ := by rfl

/-- Nonnegativity of `F_err` when `fStar` is a global lower bound on `globalObj f`. -/
theorem F_err_nonneg {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ}
    (hfStar : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ globalObj f x)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    0 ≤ F_err f fStar μ S t :=
  integral_nonneg fun ω ↦ sub_nonneg.2 (hfStar (avgCol (S t ω).X))

/-- Nonnegativity of `hatG_err`. -/
theorem hatG_err_nonneg (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    0 ≤ hatG_err gradF μ S t := integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `tildeG_err`. -/
theorem tildeG_err_nonneg (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    0 ≤ tildeG_err gradF μ S t := integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `Omega1_err`. -/
theorem Omega1_err_nonneg (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    0 ≤ Omega1_err μ S t := integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `Omega2_err`. -/
theorem Omega2_err_nonneg (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    0 ≤ Omega2_err μ S t := integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `Omega3_err`. -/
theorem Omega3_err_nonneg (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    0 ≤ Omega3_err μ S t := integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `Omega4_err`. -/
theorem Omega4_err_nonneg (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    0 ≤ Omega4_err μ S t := integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `Omega5_err`. -/
theorem Omega5_err_nonneg (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    0 ≤ Omega5_err μ S t := integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `expectedGradSq`. -/
theorem expectedGradSq_nonneg
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    0 ≤ expectedGradSq gradF μ S t := integral_nonneg fun _ ↦ sq_nonneg _

end MemLpAndErrors

end Papers.arxiv_2405_20114
