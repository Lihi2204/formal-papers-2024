module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "On the generalization
   ability of coarse-grained molecular dynamics models for non-equilibrium processes",
   arXiv:2409.11519 (v1), https://arxiv.org/abs/2409.11519. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2409_11519.LinearCG
public import Papers.arxiv_2409_11519.SymmetryAndDissipation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mori–Zwanzig Projection Formalism, Restrained Dynamics, and Non-Equilibrium Flow Models

Formalizes the Hamiltonian symplectic conservation law, Zwanzig conditional expectation
projection operators $\mathcal{P}$ and $\mathcal{Q} = \mathbf{I} - \mathcal{P}$, positive
definiteness of the CG mass matrix, TICA time-lagged correlation objective, $C^1$ smoothness of
the radial cutoff, non-invariance of the CG free energy under CG-index permutations, Lyapunov
energy dissipation for the non-Markovian CGMD system, restrained dynamics orthogonality
$\mathcal{P}\mathcal{R} \equiv 0$, and the WCA/FENE potentials and external flow fields from
Sections 2.1–2.4 and Section 3 of Lyu and Lei (`arXiv:2409.11519v1`).

## Main declarations

- `Papers.arxiv_2409_11519.symplecticMatrix`,
  `Papers.arxiv_2409_11519.hamiltonian_energy_conservation`: canonical symplectic matrix
  $\mathbf{S}$ and energy conservation $(\nabla H)^T \mathbf{S} \nabla H = 0$.
- `Papers.arxiv_2409_11519.zwanzigProj`, `Papers.arxiv_2409_11519.zwanzigOrthProj`: Zwanzig
  conditional expectation projection $\mathcal{P}$ and orthogonal projection $\mathcal{Q}$,
  satisfying idempotence and $\mathcal{P}\mathcal{Q} \equiv 0$.
- `Papers.arxiv_2409_11519.cgMassMatrix_posSemidef`,
  `Papers.arxiv_2409_11519.cgMassMatrix_posDef`: positive semidefiniteness and positive
  definiteness of $M = W^T W$.
- `Papers.arxiv_2409_11519.radialCutoff_taper_hasDerivAt_rcs`,
  `Papers.arxiv_2409_11519.radialCutoff_taper_hasDerivAt_rc`: $C^1$ derivative matching of the
  inter-molecular radial cutoff $s(r)$ at $r = r_{cs}$ and $r = r_c$.
- `Papers.arxiv_2409_11519.totalFreeEnergy_not_cgCoord_perm_invariant`: counterexample showing
  that $U(\mathbf{Q})$ is not invariant under arbitrary permutations of CG coordinates.
- `Papers.arxiv_2409_11519.nonMarkovianCGMD_energy_dissipation`: exact Lyapunov energy
  dissipation rate $-\frac{1}{2}\boldsymbol{\zeta}^T(\boldsymbol{\Lambda} + \boldsymbol{\Lambda}^T)
  \boldsymbol{\zeta} \le 0$ for the non-Markovian extended CGMD equations.
- `Papers.arxiv_2409_11519.restraintProjector`,
  `Papers.arxiv_2409_11519.restrainedDynamics_conserves_cgPos`,
  `Papers.arxiv_2409_11519.restrainedDynamics_conserves_cgMom`: orthogonal projector
  $\mathbf{P}_\perp = \mathbf{I} - \mathbf{W}(\mathbf{W}^T\mathbf{W})^{-1}\mathbf{W}^T$ and
  exact conservation of CG positions and momenta along restrained trajectories.
- `Papers.arxiv_2409_11519.wcaPotential`, `Papers.arxiv_2409_11519.fenePotential`,
  `Papers.arxiv_2409_11519.transverseProjector`,
  `Papers.arxiv_2409_11519.reversePoiseuilleForce`,
  `Papers.arxiv_2409_11519.taylorVortexForce`: benchmark potentials, transverse fluctuation
  projector, and divergence-free external flow fields from Section 3.

## Source correspondence

- `main.tex`, Section 2.1 (`sec:preliminary`, Eqs. 1–5),
  Section 2.2 (`sec:auxiliary_CG`, Eqs. 7–9), Section 2.3 (`sec:free_energy`, Eqs. 10–13),
  Section 2.4 (`sec:memory`, Eqs. 16, 18, 20), and Section 3 (`sec:numerical_results`, Eqs. 23–25).

## Formalization Notes

- `restraintProjector_mul_weights`, `restraintProjector_idempotent`,
  `restrainedDynamics_conserves_cgPos`, and `restrainedDynamics_conserves_cgMom` include the
  nonsingularity guard `IsUnit (cgMassMatrix W).det` so that $(\mathbf{W}^T\mathbf{W})^{-1}$ is a
  genuine matrix inverse rather than a totalized fallback at determinant zero.
-/

public section

namespace Papers.arxiv_2409_11519

open Matrix
open scoped BigOperators MeasureTheory

section HamiltonianAndZwanzig

/-- Canonical $2N \times 2N$ symplectic block matrix
$\mathbf{S} = \begin{pmatrix} 0 & I_N \\ -I_N & 0 \end{pmatrix}$ governing Hamiltonian dynamics
$\dot{\mathbf{z}} = \mathbf{S}\nabla H(\mathbf{z})$. -/
@[nolint defsWithUnderscore]
def symplecticMatrix (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem symplecticMatrix_def (N : ℕ) :
    symplecticMatrix N = Matrix.fromBlocks 0 1 (-1) 0 := by
  rfl

theorem symplecticMatrix_transpose (N : ℕ) :
    (symplecticMatrix N)ᵀ = -symplecticMatrix N := by
  rw [symplecticMatrix, Matrix.fromBlocks_transpose]
  ext i j
  cases i <;> cases j <;> simp

theorem symplecticMatrix_sq (N : ℕ) :
    symplecticMatrix N * symplecticMatrix N = -1 := by
  rw [symplecticMatrix, Matrix.fromBlocks_multiply]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

private theorem dotProduct_mulVec_eq_transpose {p q : ℕ}
    (u : Fin p → ℝ) (A : Matrix (Fin p) (Fin q) ℝ) (w : Fin q → ℝ) :
    dotProduct u (A *ᵥ w) = dotProduct (Aᵀ *ᵥ u) w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact Hamiltonian energy conservation along $\dot{\mathbf{z}} = \mathbf{S}\nabla H(\mathbf{z})$:
$(\nabla H)^T \mathbf{S} \nabla H = 0$ by skew-symmetry of $\mathbf{S}$. -/
theorem hamiltonian_energy_conservation (N : ℕ) (gradH : Fin N ⊕ Fin N → ℝ) :
    dotProduct gradH (symplecticMatrix N *ᵥ gradH) = 0 := by
  have h1 : dotProduct gradH (symplecticMatrix N *ᵥ gradH) =
      dotProduct ((symplecticMatrix N)ᵀ *ᵥ gradH) gradH := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h2 : dotProduct ((symplecticMatrix N)ᵀ *ᵥ gradH) gradH =
      -dotProduct gradH (symplecticMatrix N *ᵥ gradH) := by
    rw [symplecticMatrix_transpose, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Bijection $\mu = I \cdot m + j$ identifying local molecule-coordinate pairs `(Fin M × Fin m)`
with global CG coordinate indices `Fin (M * m)`. -/
@[nolint defsWithUnderscore]
def globalCGIndexEquiv (M m : ℕ) : Fin M × Fin m ≃ Fin (M * m) :=
  finProdFinEquiv

theorem globalCGIndexEquiv_def (M m : ℕ) :
    globalCGIndexEquiv M m = finProdFinEquiv := by
  rfl

/-- Zwanzig conditional expectation projection operator $\mathcal{P} f = \mu[f \mid m_0]$ with
respect to a resolved $\sigma$-algebra $m_0$ and phase-space measure $\mu$. -/
@[nolint defsWithUnderscore]
noncomputable def zwanzigProj {Ω : Type*} {m : MeasurableSpace Ω}
    (m₀ : MeasurableSpace Ω) (μ : @MeasureTheory.Measure Ω m) (f : Ω → ℝ) : Ω → ℝ :=
  μ[f | m₀]

theorem zwanzigProj_def {Ω : Type*} {m : MeasurableSpace Ω}
    (m₀ : MeasurableSpace Ω) (μ : @MeasureTheory.Measure Ω m) (f : Ω → ℝ) :
    zwanzigProj m₀ μ f = μ[f | m₀] := by
  rfl

/-- Orthogonal complement projector $\mathcal{Q} = \mathbf{I} - \mathcal{P}$ defined by
$(\mathcal{Q} f)(\mathbf{z}) = f(\mathbf{z}) - (\mathcal{P} f)(\mathbf{z})$. -/
@[nolint defsWithUnderscore]
noncomputable def zwanzigOrthProj {Ω : Type*} {m : MeasurableSpace Ω}
    (m₀ : MeasurableSpace Ω) (μ : @MeasureTheory.Measure Ω m) (f : Ω → ℝ) : Ω → ℝ :=
  f - zwanzigProj m₀ μ f

theorem zwanzigOrthProj_def {Ω : Type*} {m : MeasurableSpace Ω}
    (m₀ : MeasurableSpace Ω) (μ : @MeasureTheory.Measure Ω m) (f : Ω → ℝ) :
    zwanzigOrthProj m₀ μ f = f - zwanzigProj m₀ μ f := by
  rfl

/-- Idempotence $\mathcal{P}^2 = \mathcal{P}$ almost everywhere of the Zwanzig projection
operator. -/
theorem zwanzigProj_idempotent {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m₀ ≤ m)
    (μ : @MeasureTheory.Measure Ω m) [MeasureTheory.SigmaFinite (μ.trim hm)] (f : Ω → ℝ) :
    zwanzigProj m₀ μ (zwanzigProj m₀ μ f) =ᵐ[μ] zwanzigProj m₀ μ f :=
  MeasureTheory.condExp_condExp_of_le le_rfl hm

/-- Orthogonality identity $\mathcal{P}\mathcal{Q} = 0$ almost everywhere when $\mu$ is
$\sigma$-finite on $m_0$ and $f$ is integrable. -/
theorem zwanzigProj_comp_orthProj {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m₀ ≤ m)
    {μ : @MeasureTheory.Measure Ω m} [MeasureTheory.SigmaFinite (μ.trim hm)]
    {f : Ω → ℝ} (hf : MeasureTheory.Integrable f μ) :
    zwanzigProj m₀ μ (zwanzigOrthProj m₀ μ f) =ᵐ[μ] 0 := by
  unfold zwanzigOrthProj zwanzigProj
  filter_upwards [MeasureTheory.condExp_sub hf (MeasureTheory.integrable_condExp (μ := μ)
    (m := m₀) (f := f)) m₀,
    MeasureTheory.condExp_condExp_of_le le_rfl hm (μ := μ) (f := f)] with ω hω1 hω2
  simp [hω1, hω2]

/-- Resolution of the identity $\mathcal{P} f + \mathcal{Q} f = f$. -/
theorem zwanzigProj_add_orthProj {Ω : Type*} {m : MeasurableSpace Ω}
    (m₀ : MeasurableSpace Ω) (μ : @MeasureTheory.Measure Ω m) (f : Ω → ℝ) :
    zwanzigProj m₀ μ f + zwanzigOrthProj m₀ μ f = f :=
  add_sub_cancel _ _

end HamiltonianAndZwanzig

section MassMatrixAndTICA

variable {N_m m M T d : ℕ}

/-- The coarse-grained mass matrix $M = W^T W$ is symmetric positive semidefinite for every
weight matrix $W \in \mathbb{R}^{N_m \times m}$. -/
theorem cgMassMatrix_posSemidef (W : Matrix (Fin N_m) (Fin m) ℝ) :
    (cgMassMatrix W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    simp [cgMassMatrix_apply, mul_comm]
  · have hquad : star x ⬝ᵥ (cgMassMatrix W *ᵥ x) =
        ∑ n : Fin N_m, (∑ i : Fin m, W n i * x i) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, cgMassMatrix_apply, Finset.mul_sum,
        Finset.sum_mul, sq]
      trans ∑ i : Fin m, ∑ n : Fin N_m, ∑ j : Fin m, x i * (W n i * W n j * x j)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm (f := fun j n ↦ x i * (W n i * W n j * x j))]
      · rw [Finset.sum_comm (f := fun i n ↦ ∑ j : Fin m, x i * (W n i * W n j * x j))]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    rw [hquad]
    exact Finset.sum_nonneg fun n _ ↦ sq_nonneg _

/-- When the columns of $W \in \mathbb{R}^{N_m \times m}$ are linearly independent, the CG mass
matrix $M = W^T W$ is symmetric positive definite. -/
theorem cgMassMatrix_posDef (W : Matrix (Fin N_m) (Fin m) ℝ)
    (hcol : LinearIndependent ℝ (fun j : Fin m ↦ fun n : Fin N_m ↦ W n j)) :
    (cgMassMatrix W).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(cgMassMatrix_posSemidef W).1, fun x hx ↦ ?_⟩
  have hnonneg : 0 ≤ star x ⬝ᵥ (cgMassMatrix W *ᵥ x) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp (cgMassMatrix_posSemidef W)).2 x
  refine lt_of_le_of_ne hnonneg (fun hzero ↦ hx ?_)
  have hquad : star x ⬝ᵥ (cgMassMatrix W *ᵥ x) =
      ∑ n : Fin N_m, (∑ i : Fin m, W n i * x i) ^ 2 := by
    simp only [dotProduct, star_trivial, Matrix.mulVec, cgMassMatrix_apply, Finset.mul_sum,
      Finset.sum_mul, sq]
    trans ∑ i : Fin m, ∑ n : Fin N_m, ∑ j : Fin m, x i * (W n i * W n j * x j)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm (f := fun j n ↦ x i * (W n i * W n j * x j))]
    · rw [Finset.sum_comm (f := fun i n ↦ ∑ j : Fin m, x i * (W n i * W n j * x j))]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  rw [hquad] at hzero
  have hlin : (∑ i : Fin m, x i • (fun n : Fin N_m ↦ W n i)) = 0 := by
    ext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hzero.symm n
      (Finset.mem_univ n)
    have hsum0 := sq_eq_zero_iff.mp hsq
    simpa [mul_comm] using hsum0
  ext i
  exact Fintype.linearIndependent_iff.mp hcol x hlin i

/-- Time-lagged velocity autocorrelation objective $J(V)$ maximized during CG variable training:
$J(V) = \frac{\sum_{\tau=0}^{T-1} \sum_{t=0}^{t_c} \sum_{I, j}
\langle \mathbf{V}^I_j(\tau), \mathbf{V}^I_j(\tau + t) \rangle}
{\sum_{\tau=0}^{T-1} \sum_{I, j} \|\mathbf{V}^I_j(\tau)\|^2}$. -/
@[nolint defsWithUnderscore]
noncomputable def ticaCorrelationObjective (T t_c : ℕ)
    (V : ℕ → Fin M → Fin m → Fin d → ℝ) : ℝ :=
  (∑ τ ∈ Finset.range T, ∑ t ∈ Finset.range (t_c + 1), ∑ I : Fin M, ∑ j : Fin m,
    ∑ α : Fin d, V τ I j α * V (τ + t) I j α) /
  (∑ τ ∈ Finset.range T, ∑ I : Fin M, ∑ j : Fin m, ∑ α : Fin d, V τ I j α ^ 2)

theorem ticaCorrelationObjective_def (T t_c : ℕ)
    (V : ℕ → Fin M → Fin m → Fin d → ℝ) :
    ticaCorrelationObjective T t_c V =
      (∑ τ ∈ Finset.range T, ∑ t ∈ Finset.range (t_c + 1), ∑ I : Fin M, ∑ j : Fin m,
        ∑ α : Fin d, V τ I j α * V (τ + t) I j α) /
      (∑ τ ∈ Finset.range T, ∑ I : Fin M, ∑ j : Fin m, ∑ α : Fin d, V τ I j α ^ 2) := by
  rfl

/-- Scale invariance of the TICA correlation objective under uniform nonzero rescaling
$\mathbf{V} \mapsto c\,\mathbf{V}$ ($c \neq 0$). -/
theorem ticaCorrelationObjective_scale_invariant (T t_c : ℕ)
    (V : ℕ → Fin M → Fin m → Fin d → ℝ) {c : ℝ} (hc : c ≠ 0) :
    ticaCorrelationObjective T t_c (fun τ I j α ↦ c * V τ I j α) =
      ticaCorrelationObjective T t_c V := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  unfold ticaCorrelationObjective
  have hnum :
      (∑ τ ∈ Finset.range T, ∑ t ∈ Finset.range (t_c + 1), ∑ I : Fin M, ∑ j : Fin m,
        ∑ α : Fin d, (c * V τ I j α) * (c * V (τ + t) I j α)) =
      c ^ 2 * (∑ τ ∈ Finset.range T, ∑ t ∈ Finset.range (t_c + 1), ∑ I : Fin M, ∑ j : Fin m,
        ∑ α : Fin d, V τ I j α * V (τ + t) I j α) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  have hden :
      (∑ τ ∈ Finset.range T, ∑ I : Fin M, ∑ j : Fin m, ∑ α : Fin d, (c * V τ I j α) ^ 2) =
      c ^ 2 * (∑ τ ∈ Finset.range T, ∑ I : Fin M, ∑ j : Fin m, ∑ α : Fin d, V τ I j α ^ 2) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun I _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hc2]

/-- Upper bound $J(V) \le t_c + 1$ when every lag-$t$ ($0 \le t \le t_c$) autocovariance is
bounded above by the zero-lag kinetic energy. -/
theorem ticaCorrelationObjective_le_of_bounded_lags (T t_c : ℕ)
    (V : ℕ → Fin M → Fin m → Fin d → ℝ)
    (hden : 0 < ∑ τ ∈ Finset.range T, ∑ I : Fin M, ∑ j : Fin m, ∑ α : Fin d, V τ I j α ^ 2)
    (hlag : ∀ t ∈ Finset.range (t_c + 1),
      (∑ τ ∈ Finset.range T, ∑ I : Fin M, ∑ j : Fin m, ∑ α : Fin d, V τ I j α * V (τ + t) I j α) ≤
      (∑ τ ∈ Finset.range T, ∑ I : Fin M, ∑ j : Fin m, ∑ α : Fin d, V τ I j α ^ 2)) :
    ticaCorrelationObjective T t_c V ≤ (t_c : ℝ) + 1 := by
  unfold ticaCorrelationObjective
  rw [div_le_iff₀ hden]
  have hswap :
      (∑ τ ∈ Finset.range T, ∑ t ∈ Finset.range (t_c + 1), ∑ I : Fin M, ∑ j : Fin m,
        ∑ α : Fin d, V τ I j α * V (τ + t) I j α) =
      ∑ t ∈ Finset.range (t_c + 1), ∑ τ ∈ Finset.range T, ∑ I : Fin M, ∑ j : Fin m,
        ∑ α : Fin d, V τ I j α * V (τ + t) I j α :=
    Finset.sum_comm
  rw [hswap]
  have hsum_le :
      (∑ t ∈ Finset.range (t_c + 1), ∑ τ ∈ Finset.range T, ∑ I : Fin M, ∑ j : Fin m,
        ∑ α : Fin d, V τ I j α * V (τ + t) I j α) ≤
      ∑ _t ∈ Finset.range (t_c + 1),
        (∑ τ ∈ Finset.range T, ∑ I : Fin M, ∑ j : Fin m, ∑ α : Fin d, V τ I j α ^ 2) :=
    Finset.sum_le_sum hlag
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    at hsum_le
  exact hsum_le

end MassMatrixAndTICA

section CutoffSmoothnessAndFreeEnergyNonInvariance

/-- Derivative of the inter-molecular cosine-taper function
$f(r) = \frac{1}{2r}\bigl(1 + \cos\frac{\pi(r - r_{cs})}{r_c - r_{cs}}\bigr)$ at the inner
transition radius $r = r_{cs}$ equals $-1 / r_{cs}^2$, matching the derivative of $1/r$. -/
theorem radialCutoff_taper_hasDerivAt_rcs {rcs rc : ℝ} (hrcs : rcs ≠ 0) (hlt : rcs < rc) :
    HasDerivAt
      (fun r ↦ (1 / (2 * r)) * (1 + Real.cos (Real.pi * (r - rcs) / (rc - rcs))))
      (-1 / rcs ^ 2) rcs := by
  have hdiff : rc - rcs ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  have h2rcs : 2 * rcs ≠ 0 := mul_ne_zero two_ne_zero hrcs
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 / (2 * r)) (-2 / (2 * rcs) ^ 2) rcs := by
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 rcs := by
      simpa using (hasDerivAt_id rcs).const_mul 2
    have hinv : HasDerivAt (fun r : ℝ ↦ (2 * r)⁻¹) (-2 / (2 * rcs) ^ 2) rcs := hlin.inv h2rcs
    simpa only [one_div] using hinv
  have harg : HasDerivAt (fun r : ℝ ↦ Real.pi * (r - rcs) / (rc - rcs))
      (Real.pi / (rc - rcs)) rcs := by
    have hsub : HasDerivAt (fun r : ℝ ↦ r - rcs) 1 rcs := (hasDerivAt_id rcs).sub_const rcs
    have hmul : HasDerivAt (fun r : ℝ ↦ Real.pi * (r - rcs)) (Real.pi * 1) rcs :=
      hsub.const_mul Real.pi
    simpa [mul_one] using hmul.div_const (rc - rcs)
  have hcos : HasDerivAt
      (fun r : ℝ ↦ 1 + Real.cos (Real.pi * (r - rcs) / (rc - rcs)))
      (-Real.sin (Real.pi * (rcs - rcs) / (rc - rcs)) * (Real.pi / (rc - rcs))) rcs :=
    (Real.hasDerivAt_cos _).comp rcs harg |>.const_add 1
  have hprod := h1.mul hcos
  convert hprod using 1
  simp only [sub_self, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul,
    mul_zero, add_zero]
  field_simp [hrcs]
  ring

/-- Derivative of the inter-molecular cosine-taper function
$f(r) = \frac{1}{2r}\bigl(1 + \cos\frac{\pi(r - r_{cs})}{r_c - r_{cs}}\bigr)$ at the outer
cutoff radius $r = r_c$ equals $0$, ensuring $C^1$ smoothness across $r = r_c$. -/
theorem radialCutoff_taper_hasDerivAt_rc {rcs rc : ℝ} (hrc : rc ≠ 0) (hlt : rcs < rc) :
    HasDerivAt
      (fun r ↦ (1 / (2 * r)) * (1 + Real.cos (Real.pi * (r - rcs) / (rc - rcs))))
      0 rc := by
  have hdiff : rc - rcs ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  have h2rc : 2 * rc ≠ 0 := mul_ne_zero two_ne_zero hrc
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 / (2 * r)) (-2 / (2 * rc) ^ 2) rc := by
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 rc := by
      simpa using (hasDerivAt_id rc).const_mul 2
    have hinv : HasDerivAt (fun r : ℝ ↦ (2 * r)⁻¹) (-2 / (2 * rc) ^ 2) rc := hlin.inv h2rc
    simpa only [one_div] using hinv
  have harg : HasDerivAt (fun r : ℝ ↦ Real.pi * (r - rcs) / (rc - rcs))
      (Real.pi / (rc - rcs)) rc := by
    have hsub : HasDerivAt (fun r : ℝ ↦ r - rcs) 1 rc := (hasDerivAt_id rc).sub_const rcs
    have hmul : HasDerivAt (fun r : ℝ ↦ Real.pi * (r - rcs)) (Real.pi * 1) rc :=
      hsub.const_mul Real.pi
    simpa [mul_one] using hmul.div_const (rc - rcs)
  have hcos : HasDerivAt
      (fun r : ℝ ↦ 1 + Real.cos (Real.pi * (r - rcs) / (rc - rcs)))
      (-Real.sin (Real.pi * (rc - rcs) / (rc - rcs)) * (Real.pi / (rc - rcs))) rc :=
    (Real.hasDerivAt_cos _).comp rc harg |>.const_add 1
  have hprod := h1.mul hcos
  have hpi : Real.pi * (rc - rcs) / (rc - rcs) = Real.pi := by
    field_simp [hdiff]
  convert hprod using 1
  rw [hpi, Real.cos_pi, Real.sin_pi]
  ring

/-- Non-invariance of the CG free energy $U(\mathbf{Q})$ under general CG-coordinate index
permutations (Section 2.3): swapping two CG coordinates $(\mathbf{Q}^1_2, \mathbf{Q}^2_1)$ can
strictly alter $U(\mathbf{Q})$ because intra- and inter-molecular interactions distinguish
coordinate types and molecule membership. -/
theorem totalFreeEnergy_not_cgCoord_perm_invariant :
    ∃ (rcs rc : ℝ) (g₁ g₂ : (Fin 4 → ℝ) → Fin 1 → ℝ)
      (uLocal : Matrix (Fin 1) (Fin 1) ℝ → ℝ) (Q Qswap : GlobalCGPos 2 2),
      Qswap (0, 0) = Q (0, 0) ∧
      Qswap (0, 1) = Q (1, 0) ∧
      Qswap (1, 0) = Q (0, 1) ∧
      Qswap (1, 1) = Q (1, 1) ∧
      totalFreeEnergy rcs rc g₁ g₂ uLocal Qswap ≠ totalFreeEnergy rcs rc g₁ g₂ uLocal Q := by
  let g : (Fin 4 → ℝ) → Fin 1 → ℝ := fun x _ ↦
    if x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 1 then 1 else 0
  let uLocal : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun D ↦ D 0 0
  let Q : GlobalCGPos 2 2 := Matrix.of fun μ α ↦
    if (μ = (1, 0) ∨ μ = (1, 1)) ∧ α = 0 then 4 else 0
  let Qswap : GlobalCGPos 2 2 := Matrix.of fun μ α ↦
    if (μ = (0, 1) ∨ μ = (1, 1)) ∧ α = 0 then 4 else 0
  refine ⟨1, 2, g, g, uLocal, Q, Qswap, ?_, ?_, ?_, ?_, ?_⟩
  · ext α; fin_cases α <;> simp [Q, Qswap]
  · ext α; fin_cases α <;> simp [Q, Qswap]
  · ext α; fin_cases α <;> simp [Q, Qswap]
  · ext α; fin_cases α <;> simp [Q, Qswap]
  · have hQ : totalFreeEnergy 1 2 g g uLocal Q = 4 := by
      rw [totalFreeEnergy_def]
      simp only [localEnvFeature_def, isNeighbor_def, scalarPairTuple_def, localEnvRowDot_def,
        molPairSign_def, scaledDisp_def, radialCutoff_def, pairDist_def, pairSqDist_def]
      simp [uLocal, g, Q, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num
    have hQswap : totalFreeEnergy 1 2 g g uLocal Qswap = 0 := by
      rw [totalFreeEnergy_def]
      simp only [localEnvFeature_def, isNeighbor_def, scalarPairTuple_def, localEnvRowDot_def,
        molPairSign_def, scaledDisp_def, radialCutoff_def, pairDist_def, pairSqDist_def]
      simp [uLocal, g, Qswap, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num
    rw [hQ, hQswap]
    norm_num

end CutoffSmoothnessAndFreeEnergyNonInvariance

section NonMarkovianDissipationAndRestraint

/-- Positive semidefiniteness of the Markovian friction matrix
$\boldsymbol{\Gamma}(\mathbf{Q}) = \boldsymbol{\Xi}(\mathbf{Q})\boldsymbol{\Xi}(\mathbf{Q})^T$
and zero-lag non-Markovian memory kernel $\mathbf{K}_{CG}(\mathbf{Q}, 0)$. -/
theorem frictionGram_posSemidef {n m : ℕ} (Ξ : Matrix (Fin n) (Fin m) ℝ) :
    (Ξ * Ξᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  · have hquad : star x ⬝ᵥ ((Ξ * Ξᵀ) *ᵥ x) = ∑ k : Fin m, (∑ i : Fin n, Ξ i k * x i) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul, sq]
      trans ∑ i : Fin n, ∑ k : Fin m, ∑ j : Fin n, x i * (Ξ i k * Ξ j k * x j)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm (f := fun j k ↦ x i * (Ξ i k * Ξ j k * x j))]
      · rw [Finset.sum_comm (f := fun i k ↦ ∑ j : Fin n, x i * (Ξ i k * Ξ j k * x j))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    rw [hquad]
    exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- Exact Lyapunov energy dissipation rate for the deterministic non-Markovian extended CGMD
system $\dot{\mathbf{Q}} = \mathbf{M}^{-1}\mathbf{P}$,
$\dot{\mathbf{P}} = -\nabla U(\mathbf{Q}) + \boldsymbol{\Xi}\boldsymbol{\zeta}$,
$\dot{\boldsymbol{\zeta}} =
-\boldsymbol{\Xi}^T \dot{\mathbf{Q}} - \boldsymbol{\Lambda}\boldsymbol{\zeta}$:
the rate of change of total energy
$\dot{E} = \nabla U \cdot \dot{\mathbf{Q}} + (\mathbf{M}^{-1}\mathbf{P}) \cdot \dot{\mathbf{P}} +
\boldsymbol{\zeta} \cdot \dot{\boldsymbol{\zeta}}$
equals
$-\frac{1}{2}\boldsymbol{\zeta}^T(\boldsymbol{\Lambda} + \boldsymbol{\Lambda}^T)\boldsymbol{\zeta}
\le 0$
whenever $\boldsymbol{\Lambda} + \boldsymbol{\Lambda}^T$ is positive semidefinite. -/
theorem nonMarkovianCGMD_energy_dissipation {N_dof N_aux : ℕ}
    (Minv : Matrix (Fin N_dof) (Fin N_dof) ℝ)
    (Ξ : Matrix (Fin N_dof) (Fin N_aux) ℝ)
    (Λ : Matrix (Fin N_aux) (Fin N_aux) ℝ)
    (hΛ : (Λ + Λᵀ).PosSemidef)
    (P gradU : Fin N_dof → ℝ) (ζ : Fin N_aux → ℝ) :
    let Qdot := Minv *ᵥ P
    let Pdot := -gradU + Ξ *ᵥ ζ
    let ζdot := -(Ξᵀ *ᵥ Qdot) - Λ *ᵥ ζ
    dotProduct gradU Qdot + dotProduct Qdot Pdot + dotProduct ζ ζdot ≤ 0 := by
  intro Qdot Pdot ζdot
  have h1 : dotProduct gradU Qdot + dotProduct Qdot Pdot =
      dotProduct Qdot (Ξ *ᵥ ζ) := by
    simp only [Pdot, dotProduct_add, dotProduct_neg]
    rw [dotProduct_comm gradU Qdot]
    ring
  have h2 : dotProduct Qdot (Ξ *ᵥ ζ) = dotProduct ζ (Ξᵀ *ᵥ Qdot) := by
    rw [dotProduct_mulVec_eq_transpose, dotProduct_comm]
  have h3 : dotProduct gradU Qdot + dotProduct Qdot Pdot + dotProduct ζ ζdot =
      -dotProduct ζ (Λ *ᵥ ζ) := by
    rw [h1, h2]
    simp only [ζdot, dotProduct_sub, dotProduct_neg]
    ring
  have h4 : 2 * dotProduct ζ (Λ *ᵥ ζ) = star ζ ⬝ᵥ ((Λ + Λᵀ) *ᵥ ζ) := by
    simp only [star_trivial, Matrix.add_mulVec, dotProduct_add]
    have hT : dotProduct ζ (Λᵀ *ᵥ ζ) = dotProduct ζ (Λ *ᵥ ζ) := by
      rw [dotProduct_mulVec_eq_transpose, Matrix.transpose_transpose, dotProduct_comm]
    linarith
  have hnonneg : 0 ≤ star ζ ⬝ᵥ ((Λ + Λᵀ) *ᵥ ζ) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΛ).2 ζ
  linarith

/-- Orthogonal projector
$\mathbf{P}_\perp = \mathbf{I}_{N_m} - \mathbf{W}(\mathbf{W}^T\mathbf{W})^{-1}\mathbf{W}^T$
onto the orthogonal complement of $\mathrm{colspace}(\mathbf{W})$ used in restrained MD
simulations (Eq. `eq:restraint`). -/
@[nolint defsWithUnderscore]
noncomputable def restraintProjector {N_m m : ℕ} (W : Matrix (Fin N_m) (Fin m) ℝ) :
    Matrix (Fin N_m) (Fin N_m) ℝ :=
  1 - W * (cgMassMatrix W)⁻¹ * Wᵀ

theorem restraintProjector_def {N_m m : ℕ} (W : Matrix (Fin N_m) (Fin m) ℝ) :
    restraintProjector W = 1 - W * (cgMassMatrix W)⁻¹ * Wᵀ := by
  rfl

/-- Symmetry $\mathbf{P}_\perp^T = \mathbf{P}_\perp$ of the restraint projector. -/
theorem restraintProjector_isSymm {N_m m : ℕ} (W : Matrix (Fin N_m) (Fin m) ℝ) :
    (restraintProjector W)ᵀ = restraintProjector W := by
  have hM : (cgMassMatrix W)ᵀ = cgMassMatrix W := by
    rw [cgMassMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [restraintProjector, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hM,
    Matrix.mul_assoc]

/-- Annihilation of the CG weight columns $\mathbf{P}_\perp \mathbf{W} = 0$ and
$\mathbf{W}^T \mathbf{P}_\perp = 0$ whenever $M = \mathbf{W}^T\mathbf{W}$ is invertible. -/
theorem restraintProjector_mul_weights {N_m m : ℕ} {W : Matrix (Fin N_m) (Fin m) ℝ}
    (hM : IsUnit (cgMassMatrix W).det) :
    restraintProjector W * W = 0 ∧ Wᵀ * restraintProjector W = 0 := by
  have hinv1 : (cgMassMatrix W)⁻¹ * cgMassMatrix W = 1 := Matrix.nonsing_inv_mul _ hM
  have hinv2 : cgMassMatrix W * (cgMassMatrix W)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hM
  constructor
  · calc
      restraintProjector W * W
        = W - W * ((cgMassMatrix W)⁻¹ * cgMassMatrix W) := by
          simp only [restraintProjector, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
          nth_rw 3 [cgMassMatrix_def]
      _ = 0 := by rw [hinv1, Matrix.mul_one, sub_self]
  · calc
      Wᵀ * restraintProjector W
        = Wᵀ - (cgMassMatrix W * (cgMassMatrix W)⁻¹) * Wᵀ := by
          simp only [restraintProjector, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
          nth_rw 2 [cgMassMatrix_def]
      _ = 0 := by rw [hinv2, Matrix.one_mul, sub_self]

/-- Idempotence $\mathbf{P}_\perp^2 = \mathbf{P}_\perp$ of the restraint projector whenever
$M = \mathbf{W}^T\mathbf{W}$ is invertible. -/
theorem restraintProjector_idempotent {N_m m : ℕ} {W : Matrix (Fin N_m) (Fin m) ℝ}
    (hM : IsUnit (cgMassMatrix W).det) :
    restraintProjector W * restraintProjector W = restraintProjector W := by
  have hW : Wᵀ * restraintProjector W = 0 := (restraintProjector_mul_weights hM).2
  calc
    restraintProjector W * restraintProjector W
      = restraintProjector W - W * (cgMassMatrix W)⁻¹ * (Wᵀ * restraintProjector W) := by
        simp only [restraintProjector, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = restraintProjector W := by rw [hW, Matrix.mul_zero, sub_zero]

/-- Restrained dynamics conservation of CG positions ($\mathcal{P}\mathcal{R} \equiv 0$):
along $\dot{\mathbf{q}}^I = \mathbf{P}_\perp \mathbf{p}^I$, the time derivative of the linear
CG positions $\phi^Q_W(\dot{\mathbf{q}}^I) = 0$ vanishes identically. -/
theorem restrainedDynamics_conserves_cgPos {N_m m d : ℕ}
    {W : Matrix (Fin N_m) (Fin m) ℝ} (hM : IsUnit (cgMassMatrix W).det)
    (p : Matrix (Fin N_m) (Fin d) ℝ) :
    cgPosMap W (restraintProjector W * p) = 0 := by
  have hW : Wᵀ * restraintProjector W = 0 := (restraintProjector_mul_weights hM).2
  ext j α
  simp only [cgPosMap_apply, Matrix.zero_apply]
  have hsum : ∑ n : Fin N_m, W n j * (restraintProjector W * p) n α =
      ((Wᵀ * restraintProjector W) * p) j α := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, hW, Matrix.zero_mul, Matrix.zero_apply, zero_div]

/-- Restrained dynamics conservation of CG momenta ($\mathcal{P}\mathcal{R} \equiv 0$):
along $\dot{\mathbf{p}}^I = \mathbf{P}_\perp \mathbf{f}^I$, the time derivative of the linear
CG momenta $\phi^P_W(\dot{\mathbf{p}}^I) = 0$ vanishes identically. -/
theorem restrainedDynamics_conserves_cgMom {N_m m d : ℕ}
    {W : Matrix (Fin N_m) (Fin m) ℝ} (hM : IsUnit (cgMassMatrix W).det)
    (f : Matrix (Fin N_m) (Fin d) ℝ) :
    cgMomMap W (restraintProjector W * f) = 0 := by
  rw [cgMomMap_def, restrainedDynamics_conserves_cgPos hM f, Matrix.mul_zero]

end NonMarkovianDissipationAndRestraint

section PolymerPotentialsAndFlows

/-- Atom count $N_m = 1 + a \cdot \ell + a \cdot b \cdot \ell$ of a two-generation star-branched
dendrimer polymer molecule with central atom, $a$ primary arms of length $\ell$, and $b$
secondary arms of length $\ell$ attached to each primary arm tip. -/
@[nolint defsWithUnderscore]
def dendrimerAtomCount (arms branches armLen : ℕ) : ℕ :=
  1 + arms * armLen + arms * branches * armLen

theorem dendrimerAtomCount_def (arms branches armLen : ℕ) :
    dendrimerAtomCount arms branches armLen = 1 + arms * armLen + arms * branches * armLen := by
  rfl

/-- Benchmark polymer molecule size $N_m = 106$ ($1$ central atom + $3 \times 5$ primary arm
atoms + $3 \times 6 \times 5$ secondary arm atoms). -/
theorem dendrimerAtomCount_benchmark : dendrimerAtomCount 3 6 5 = 106 := by
  decide

/-- Lennard–Jones pair potential
$V_{\mathrm{LJ}}(r) = 4\epsilon[(\sigma/r)^{12} - (\sigma/r)^6]$. -/
@[nolint defsWithUnderscore]
noncomputable def lennardJonesPotential (ε σ r : ℝ) : ℝ :=
  4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)

theorem lennardJonesPotential_def (ε σ r : ℝ) :
    lennardJonesPotential ε σ r = 4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6) := by
  rfl

/-- Weeks–Chandler–Andersen (WCA) repulsive pair potential $V_p(r)$ truncated and shifted at the
potential minimum $r_c = 2^{1/6}\sigma$. -/
@[nolint defsWithUnderscore]
noncomputable def wcaPotential (ε σ r : ℝ) : ℝ :=
  let rc := (2 : ℝ) ^ ((1 : ℝ) / 6) * σ
  if r < rc then lennardJonesPotential ε σ r - lennardJonesPotential ε σ rc else 0

theorem wcaPotential_def (ε σ r : ℝ) :
    wcaPotential ε σ r =
      let rc := (2 : ℝ) ^ ((1 : ℝ) / 6) * σ
      if r < rc then lennardJonesPotential ε σ r - lennardJonesPotential ε σ rc else 0 := by
  rfl

/-- Continuity of the WCA potential at the cutoff $r_c = 2^{1/6}\sigma$: $V_p(r_c) = 0$. -/
theorem wcaPotential_at_cutoff (ε σ : ℝ) :
    wcaPotential ε σ ((2 : ℝ) ^ ((1 : ℝ) / 6) * σ) = 0 := by
  simp [wcaPotential]

/-- Nonnegativity of the WCA potential $V_p(r) \ge 0$ for all $\epsilon > 0, \sigma > 0$,
and $r \in \mathbb{R}$. -/
theorem wcaPotential_nonneg {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (r : ℝ) :
    0 ≤ wcaPotential ε σ r := by
  simp only [wcaPotential]
  split_ifs with hlt
  · have hratio : σ / ((2 : ℝ) ^ ((1 : ℝ) / 6) * σ) = ((2 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ := by
      field_simp [ne_of_gt hσ]
    have hpow6 : (((2 : ℝ) ^ ((1 : ℝ) / 6))⁻¹) ^ 6 = (1 : ℝ) / 2 := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hpow12 : (((2 : ℝ) ^ ((1 : ℝ) / 6))⁻¹) ^ 12 = (1 : ℝ) / 4 := by
      have h12 : (((2 : ℝ) ^ ((1 : ℝ) / 6))⁻¹) ^ 12 =
          ((((2 : ℝ) ^ ((1 : ℝ) / 6))⁻¹) ^ 6) ^ 2 := by ring
      rw [h12, hpow6]
      norm_num
    have hmin : lennardJonesPotential ε σ ((2 : ℝ) ^ ((1 : ℝ) / 6) * σ) = -ε := by
      simp only [lennardJonesPotential, hratio, hpow12, hpow6]
      ring
    rw [hmin]
    have hdiff : lennardJonesPotential ε σ r - -ε = ε * (2 * (σ / r) ^ 6 - 1) ^ 2 := by
      simp only [lennardJonesPotential]
      ring
    rw [hdiff]
    exact mul_nonneg (le_of_lt hε) (sq_nonneg _)
  · exact le_rfl

/-- Finitely Extensible Nonlinear Elastic (FENE) bond potential
$V_b(r) = -\frac{1}{2} K R_0^2 \ln\bigl(1 - (r/R_0)^2\bigr)$. -/
@[nolint defsWithUnderscore]
noncomputable def fenePotential (K R₀ r : ℝ) : ℝ :=
  -(1 / 2) * K * R₀ ^ 2 * Real.log (1 - (r / R₀) ^ 2)

theorem fenePotential_def (K R₀ r : ℝ) :
    fenePotential K R₀ r = -(1 / 2) * K * R₀ ^ 2 * Real.log (1 - (r / R₀) ^ 2) := by
  rfl

/-- Vanishing of the FENE bond potential at zero extension: $V_b(0) = 0$. -/
theorem fenePotential_zero (K R₀ : ℝ) : fenePotential K R₀ 0 = 0 := by
  simp [fenePotential]

/-- Nonnegativity of the FENE bond potential $V_b(r) \ge 0$ for $K \ge 0$ and $0 \le r < R_0$. -/
theorem fenePotential_nonneg {K R₀ r : ℝ} (hK : 0 ≤ K) (hR₀ : 0 < R₀)
    (hr0 : 0 ≤ r) (hr : r < R₀) :
    0 ≤ fenePotential K R₀ r := by
  have hdiv0 : 0 ≤ r / R₀ := div_nonneg hr0 (le_of_lt hR₀)
  have hdiv1 : r / R₀ < 1 := (div_lt_one hR₀).mpr hr
  have hsq_nonneg : 0 ≤ (r / R₀) ^ 2 := sq_nonneg _
  have hsq_lt : (r / R₀) ^ 2 < 1 := by nlinarith
  have hlog_nonpos : Real.log (1 - (r / R₀) ^ 2) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith)
  have hcoeff : 0 ≤ (1 / 2) * K * R₀ ^ 2 := by positivity
  simp only [fenePotential]
  have hrew : -(1 / 2) * K * R₀ ^ 2 * Real.log (1 - (r / R₀) ^ 2) =
      ((1 / 2) * K * R₀ ^ 2) * (-Real.log (1 - (r / R₀) ^ 2)) := by ring
  rw [hrew]
  exact mul_nonneg hcoeff (neg_nonneg.mpr hlog_nonpos)

/-- Transverse orthogonal projector $\mathbf{I}_3 - \mathbf{e}\mathbf{e}^T$ isolating
fluctuation forces perpendicular to the unit inter-particle axis $\mathbf{e} \in \mathbb{R}^3$. -/
@[nolint defsWithUnderscore]
def transverseProjector (e : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - Matrix.of fun α β ↦ e α * e β

theorem transverseProjector_def (e : Fin 3 → ℝ) :
    transverseProjector e = 1 - Matrix.of fun α β ↦ e α * e β := by
  rfl

/-- Idempotence $(\mathbf{I}_3 - \mathbf{e}\mathbf{e}^T)^2 = \mathbf{I}_3 - \mathbf{e}\mathbf{e}^T$
for any unit vector $\mathbf{e} \in \mathbb{R}^3$ ($\|\mathbf{e}\|_2^2 = 1$). -/
theorem transverseProjector_idempotent {e : Fin 3 → ℝ} (he : ∑ α : Fin 3, e α ^ 2 = 1) :
    transverseProjector e * transverseProjector e = transverseProjector e := by
  simp only [Fin.sum_univ_three] at he
  ext α β
  simp only [transverseProjector, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases α <;> fin_cases β <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero, Fin.reduceEq] <;>
    first
    | linear_combination e 0 ^ 2 * he
    | linear_combination e 1 ^ 2 * he
    | linear_combination e 2 ^ 2 * he
    | linear_combination e 0 * e 1 * he
    | linear_combination e 0 * e 2 * he
    | linear_combination e 1 * e 2 * he

/-- Nonnegativity of the transverse fluctuation force quadratic form
$\delta\mathbf{F}^T (\mathbf{I}_3 - \mathbf{e}\mathbf{e}^T)\delta\mathbf{F} \ge 0$
for any unit axis vector $\mathbf{e} \in \mathbb{R}^3$. -/
theorem transverseProjector_quad_nonneg {e : Fin 3 → ℝ} (he : ∑ α : Fin 3, e α ^ 2 = 1)
    (df : Fin 3 → ℝ) :
    0 ≤ dotProduct df (transverseProjector e *ᵥ df) := by
  have hid : dotProduct df (transverseProjector e *ᵥ df) =
      (∑ α : Fin 3, e α ^ 2) * (∑ α : Fin 3, df α ^ 2) - (∑ α : Fin 3, e α * df α) ^ 2 := by
    rw [he, one_mul]
    simp only [dotProduct, Matrix.mulVec, transverseProjector, Matrix.sub_apply,
      Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      Fin.reduceEq]
    ring
  rw [hid]
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (e 0 * df 1 - e 1 * df 0), sq_nonneg (e 0 * df 2 - e 2 * df 0),
    sq_nonneg (e 1 * df 2 - e 2 * df 1)]

/-- Reverse Poiseuille external body force $f_x(y)$ driving counter-flowing shear layers on
$(0, L/2)$ and $(L/2, L)$. -/
@[nolint defsWithUnderscore]
noncomputable def reversePoiseuilleForce (f₀ L y : ℝ) : ℝ :=
  if 0 < y ∧ y < L / 2 then f₀ else -f₀

theorem reversePoiseuilleForce_def (f₀ L y : ℝ) :
    reversePoiseuilleForce f₀ L y = if 0 < y ∧ y < L / 2 then f₀ else -f₀ := by
  rfl

/-- Antisymmetry $f_x(L/2 + y) = -f_x(y)$ of the reverse Poiseuille force across the channel
midplane $y = L/2$ for $0 < y < L/2$, ensuring zero net momentum injection. -/
theorem reversePoiseuilleForce_antisymm {f₀ L y : ℝ} (hy0 : 0 < y) (hyL : y < L / 2) :
    reversePoiseuilleForce f₀ L (L / 2 + y) = -reversePoiseuilleForce f₀ L y := by
  have hnot : ¬ (0 < L / 2 + y ∧ L / 2 + y < L / 2) := fun h ↦ by linarith
  simp only [reversePoiseuilleForce, hy0, hyL, and_self, ↓reduceIte, hnot]

/-- Two-dimensional Taylor vortex external force field
$\mathbf{f}(x, y) = \bigl(-f_0 \sin\frac{2\pi x}{L}\cos\frac{2\pi y}{L},\,
f_0 \cos\frac{2\pi x}{L}\sin\frac{2\pi y}{L}\bigr)$. -/
@[nolint defsWithUnderscore]
noncomputable def taylorVortexForce (f₀ L x y : ℝ) : ℝ × ℝ :=
  (-f₀ * Real.sin (2 * Real.pi * x / L) * Real.cos (2 * Real.pi * y / L),
   f₀ * Real.cos (2 * Real.pi * x / L) * Real.sin (2 * Real.pi * y / L))

theorem taylorVortexForce_def (f₀ L x y : ℝ) :
    taylorVortexForce f₀ L x y =
      (-f₀ * Real.sin (2 * Real.pi * x / L) * Real.cos (2 * Real.pi * y / L),
       f₀ * Real.cos (2 * Real.pi * x / L) * Real.sin (2 * Real.pi * y / L)) := by
  rfl

/-- Incompressibility (divergence-free property $\partial_x f_x + \partial_y f_y = 0$) of the
2D Taylor vortex external force field. -/
theorem taylorVortexForce_div_free (f₀ L x y : ℝ) :
    ∃ dfx dfy : ℝ,
      HasDerivAt (fun x' ↦ (taylorVortexForce f₀ L x' y).1) dfx x ∧
      HasDerivAt (fun y' ↦ (taylorVortexForce f₀ L x y').2) dfy y ∧
      dfx + dfy = 0 := by
  have hargx : HasDerivAt (fun x' : ℝ ↦ 2 * Real.pi * x' / L) (2 * Real.pi / L) x := by
    have hlin : HasDerivAt (fun x' : ℝ ↦ 2 * Real.pi * x') (2 * Real.pi * 1) x :=
      (hasDerivAt_id x).const_mul (2 * Real.pi)
    simpa [mul_one] using hlin.div_const L
  have hargy : HasDerivAt (fun y' : ℝ ↦ 2 * Real.pi * y' / L) (2 * Real.pi / L) y := by
    have hlin : HasDerivAt (fun y' : ℝ ↦ 2 * Real.pi * y') (2 * Real.pi * 1) y :=
      (hasDerivAt_id y).const_mul (2 * Real.pi)
    simpa [mul_one] using hlin.div_const L
  have hsinx : HasDerivAt (fun x' : ℝ ↦ Real.sin (2 * Real.pi * x' / L))
      (Real.cos (2 * Real.pi * x / L) * (2 * Real.pi / L)) x :=
    (Real.hasDerivAt_sin _).comp x hargx
  have hsiny : HasDerivAt (fun y' : ℝ ↦ Real.sin (2 * Real.pi * y' / L))
      (Real.cos (2 * Real.pi * y / L) * (2 * Real.pi / L)) y :=
    (Real.hasDerivAt_sin _).comp y hargy
  have hfx : HasDerivAt (fun x' : ℝ ↦ (taylorVortexForce f₀ L x' y).1)
      (-f₀ * (Real.cos (2 * Real.pi * x / L) * (2 * Real.pi / L)) *
        Real.cos (2 * Real.pi * y / L)) x := by
    simpa [taylorVortexForce] using
      (hsinx.const_mul (-f₀)).mul_const (Real.cos (2 * Real.pi * y / L))
  have hfy : HasDerivAt (fun y' : ℝ ↦ (taylorVortexForce f₀ L x y').2)
      ((f₀ * Real.cos (2 * Real.pi * x / L)) *
        (Real.cos (2 * Real.pi * y / L) * (2 * Real.pi / L))) y := by
    simpa [taylorVortexForce] using
      hsiny.const_mul (f₀ * Real.cos (2 * Real.pi * x / L))
  exact ⟨_, _, hfx, hfy, by ring⟩

end PolymerPotentialsAndFlows

end Papers.arxiv_2409_11519
