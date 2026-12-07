module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, Khairul Saleh, "New
   averaged type algorithms for solving split common fixed-point problem for demicontractive
   mappings", arXiv:2406.15366 (v1), https://arxiv.org/abs/2406.15366. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.BaillonBruckReich
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2406_15366.Preliminaries

/-!
# Strong Convergence of Hybrid Averaged Split Common Fixed-Point Algorithms

This module formalizes the strong-convergence algorithms and main theorems in Section 3 of Vasile
Berinde and Khairul Saleh, *"New averaged type algorithms for solving split common fixed-point
problem for demicontractive mappings"*, `arXiv:2406.15366v1`, under standard Lean axioms:

- **Hybrid shrinking-projection averaged split algorithms**: defines the step operators and
  recursive sequence/set pairs `avgSplitStrongSet`, `avgSplitStrongSeq`, `avgSplitStrongZSeq`, and
  `avgSplitStrongYSeq`, together with the finite-family shrinking-projection iteration
  `familySplitStrongSet` / `familySplitStrongSeq`, the repaired common-fixed-point iteration
  `commonFixedPtStrongSeq`, and the literal printed variant `corSplitStrongSeq`.
- **Strong convergence theorems for two-constant, single-constant, family, and common fixed-point
  problems**: establishes closedness, convexity, nestedness, and solution-set inclusion for the
  shrinking-projection domains $D_p$, the quadratic $z_p$-step bound, Cauchy convergence via
  Hilbert projection orthogonality, asymptotic regularity, and strong convergence to a split
  common fixed point $u^* \in \Gamma$ (respectively $\Omega$ or $\mathrm{Fix}(F) \cap
  \mathrm{Fix}(G)$).

(See `Papers/arxiv_2406_15366/StrongConvergenceExamples.lean` for statement-discrepancy
counterexamples and an infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ witness.)

## Main declarations

- `avgSplitStrongZStep`, `avgSplitStrongYStep`, `avgSplitStrongNextSet`,
  `avgSplitStrongSet`, `avgSplitStrongSeq`, `avgSplitStrongZSeq`, `avgSplitStrongYSeq`
- `familySplitStrongSet`, `familySplitStrongSeq`, `familySplitStrongZSeq`,
  `familySplitStrongYSeq`, `commonFixedPtStrongSet`, `commonFixedPtStrongSeq`,
  `corSplitStrongSet`, `corSplitStrongSeq`
- `avgSplitStrongNextSet_isClosed_and_convex`, `avgSplitStrongSet_invariant`,
  `norm_avgSplitStrongZSeq_sub_sq_le`, `avgSplitStrongSeq_strong_convergence_general`,
  `avgSplitStrongSeq_strong_convergence_two_const`, `avgSplitStrongSeq_strong_convergence`,
  `avgSplitStrongSeq_strong_convergence_of_ne_zero`,
  `familySplitStrongSeq_strong_convergence`,
  `familySplitStrongSeq_strong_convergence_of_ne_zero`,
  `commonFixedPtStrongSeq_strong_convergence`

## Source correspondence

Anchored to `main.tex` (`arXiv:2406.15366v1`, lines 295--445):
- Eqs. (3.5) and (3.8) (lines 300--308 and 431--439):
  `avgSplitStrongZStep`, `avgSplitStrongYStep`, `avgSplitStrongNextSet`, `avgSplitStrongSet`,
  `avgSplitStrongSeq`, `avgSplitStrongZSeq`, `avgSplitStrongYSeq`.
- Theorem 3.2 and Eq. (3.6) (lines 297--378):
  `avgSplitStrongSet_invariant`, `norm_avgSplitStrongZSeq_sub_sq_le`,
  `avgSplitStrongSeq_strong_convergence`, `avgSplitStrongSeq_strong_convergence_of_ne_zero`.
- Eq. (3.7) and Theorem 3.3 (lines 382--408):
  `familySplitStrongSet`, `familySplitStrongSeq`, `familySplitStrongZSeq`,
  `familySplitStrongYSeq`, `familySplitStrongSeq_strong_convergence`,
  `familySplitStrongSeq_strong_convergence_of_ne_zero`.
- Corollary 3.1 (lines 413--426): `commonFixedPtStrongSet`, `commonFixedPtStrongSeq`,
  `commonFixedPtStrongSeq_strong_convergence`, `corSplitStrongSet`, `corSplitStrongSeq`.
- Theorem 3.4 (lines 428--444):
  `avgSplitStrongSeq_strong_convergence_general`,
  `avgSplitStrongSeq_strong_convergence_two_const`.
-/

public section

open Bornology Filter Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2406_15366

/-! ### Bisector Half-Spaces and Hilbert Projection Inequalities -/

section ProjectionGeometry

private lemma isClosed_and_convex_bisector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    IsClosed {u : H | ‖a - u‖ ≤ ‖b - u‖} ∧ Convex ℝ {u : H | ‖a - u‖ ≤ ‖b - u‖} := by
  refine ⟨isClosed_le (continuous_const.sub continuous_id).norm
    (continuous_const.sub continuous_id).norm, ?_⟩
  have heq : {u : H | ‖a - u‖ ≤ ‖b - u‖} =
      {u : H | 2 * ⟪b - a, u⟫_ℝ ≤ ‖b‖ ^ 2 - ‖a‖ ^ 2} := by
    ext u
    dsimp only [Set.mem_ofPred_eq]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
      inner_sub_left]
    constructor <;> intro h <;> linarith
  rw [heq]
  intro x hx y hy s t hs ht hst
  dsimp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith

private lemma norm_convexProjection_sub_sq_add_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x : H) {v : H} (hv : v ∈ K) :
    ‖x - convexProjection K x‖ ^ 2 + ‖convexProjection K x - v‖ ^ 2 ≤ ‖x - v‖ ^ 2 := by
  set p : H := convexProjection K x
  have hinner : ⟪x - p, v - p⟫_ℝ ≤ 0 := convexProjection_inner_le_zero hKne hKcl hKconv x hv
  have hdecomp : x - v = (x - p) - (v - p) := by abel
  have hsq : ‖x - v‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, v - p⟫_ℝ + ‖v - p‖ ^ 2 := by
    rw [hdecomp, norm_sub_sq_real]
  rw [norm_sub_rev v p] at hsq
  linarith

private lemma norm_convexProjection_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x : H) {v : H} (hv : v ∈ K) :
    ‖convexProjection K x - v‖ ≤ ‖x - v‖ := by
  have hsq := norm_convexProjection_sub_sq_add_le hKne hKcl hKconv x hv
  have hle : ‖convexProjection K x - v‖ ^ 2 ≤ ‖x - v‖ ^ 2 := by
    linarith [sq_nonneg ‖x - convexProjection K x‖]
  exact (abs_le_of_sq_le_sq' hle (norm_nonneg _)).2

end ProjectionGeometry

/-! ### Hybrid Shrinking-Projection Algorithm Definitions -/

section AlgorithmDefs

/-- Auxiliary state-set recursion `(u_p, D_p)` shared by the hybrid shrinking-projection
iterations. -/
@[expose] noncomputable def hybridStrongPair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (D : Set H) (zStep : H → H) (F : H → H)
    (α : ℕ → ℝ) (u₀ : H) : ℕ → H × Set H
  | 0 => (u₀, D)
  | p + 1 =>
      let st := hybridStrongPair D zStep F α u₀ p
      let z := zStep st.1
      let y := α p • z + (1 - α p) • F z
      let Dnext := {u ∈ st.2 | ‖y - u‖ ≤ ‖z - u‖ ∧ ‖z - u‖ ≤ ‖st.1 - u‖}
      (convexProjection Dnext u₀, Dnext)

/-- Initial pair `(u₀, D)` for `hybridStrongPair`. -/
@[simp]
theorem hybridStrongPair_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (D : Set H) (zStep : H → H) (F : H → H)
    (α : ℕ → ℝ) (u₀ : H) : hybridStrongPair D zStep F α u₀ 0 = (u₀, D) := rfl

/-- Recursive step for `hybridStrongPair`. -/
@[simp]
theorem hybridStrongPair_succ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (D : Set H) (zStep : H → H) (F : H → H)
    (α : ℕ → ℝ) (u₀ : H) (p : ℕ) :
    hybridStrongPair D zStep F α u₀ (p + 1) =
      let st := hybridStrongPair D zStep F α u₀ p
      let z := zStep st.1
      let y := α p • z + (1 - α p) • F z
      let Dnext := {u ∈ st.2 | ‖y - u‖ ≤ ‖z - u‖ ∧ ‖z - u‖ ≤ ‖st.1 - u‖}
      (convexProjection Dnext u₀, Dnext) := rfl

section SplitAlgorithm

section YAndNext

variable {H₁ : Type*} [NormedAddCommGroup H₁]

/-- Second relaxation step $y = \alpha z + (1 - \alpha) F(z)$ of the hybrid shrinking-projection
split common fixed-point algorithm. -/
@[expose] def avgSplitStrongYStep [Module ℝ H₁] (F : H₁ → H₁) (α : ℝ) (z : H₁) : H₁ :=
  α • z + (1 - α) • F z

/-- Definitional equality for `avgSplitStrongYStep`. -/
theorem avgSplitStrongYStep_def [Module ℝ H₁] (F : H₁ → H₁) (α : ℝ) :
    avgSplitStrongYStep F α = fun z ↦ α • z + (1 - α) • F z := rfl

/-- Pointwise evaluation formula for `avgSplitStrongYStep`. -/
@[simp, grind =]
theorem avgSplitStrongYStep_apply [Module ℝ H₁] (F : H₁ → H₁) (α : ℝ) (z : H₁) :
    avgSplitStrongYStep F α z = α • z + (1 - α) • F z := rfl

/-- Identification of `avgSplitStrongYStep F α` with `krasnoselskiiAvg (1 - α) F`. -/
theorem avgSplitStrongYStep_eq_krasnoselskiiAvg [Module ℝ H₁] (F : H₁ → H₁) (α : ℝ) (z : H₁) :
    avgSplitStrongYStep F α z = krasnoselskiiAvg (1 - α) F z := by
  rw [avgSplitStrongYStep_apply, krasnoselskiiAvg_apply, sub_sub_cancel]

/-- Next shrinking-projection set $D_{p+1} = \{u \in D_p \mid \|y_p - u\| \le \|z_p - u\| \le
\|u_p - u\|\}$. -/
@[expose] def avgSplitStrongNextSet (D_p : Set H₁) (u_p z_p y_p : H₁) : Set H₁ :=
  {u ∈ D_p | ‖y_p - u‖ ≤ ‖z_p - u‖ ∧ ‖z_p - u‖ ≤ ‖u_p - u‖}

/-- Definitional equality for `avgSplitStrongNextSet`. -/
theorem avgSplitStrongNextSet_def (D_p : Set H₁) (u_p z_p y_p : H₁) :
    avgSplitStrongNextSet D_p u_p z_p y_p =
      {u ∈ D_p | ‖y_p - u‖ ≤ ‖z_p - u‖ ∧ ‖z_p - u‖ ≤ ‖u_p - u‖} := rfl

/-- Membership characterization of `avgSplitStrongNextSet`. -/
@[simp, grind =]
theorem mem_avgSplitStrongNextSet_iff {D_p : Set H₁} {u_p z_p y_p u : H₁} :
    u ∈ avgSplitStrongNextSet D_p u_p z_p y_p ↔
      u ∈ D_p ∧ ‖y_p - u‖ ≤ ‖z_p - u‖ ∧ ‖z_p - u‖ ≤ ‖u_p - u‖ := Iff.rfl

end YAndNext

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Auxiliary projection step $z = P_D(u + \lambda A^\dagger (b (G(A u) - A u)))$ of the hybrid
shrinking-projection split common fixed-point algorithm. -/
@[expose] noncomputable def avgSplitStrongZStep (D : Set H₁) (A : H₁ →L[ℝ] H₂) (G : H₂ → H₂)
    (lam b : ℝ) (u : H₁) : H₁ :=
  convexProjection D (u + lam • ContinuousLinearMap.adjoint A (b • (G (A u) - A u)))

/-- Definitional equality for `avgSplitStrongZStep`. -/
theorem avgSplitStrongZStep_def (D : Set H₁) (A : H₁ →L[ℝ] H₂) (G : H₂ → H₂) (lam b : ℝ) :
    avgSplitStrongZStep D A G lam b = fun u ↦
      convexProjection D (u + lam • ContinuousLinearMap.adjoint A (b • (G (A u) - A u))) := rfl

/-- Pointwise evaluation formula for `avgSplitStrongZStep`. -/
@[simp, grind =]
theorem avgSplitStrongZStep_apply (D : Set H₁) (A : H₁ →L[ℝ] H₂) (G : H₂ → H₂)
    (lam b : ℝ) (u : H₁) :
    avgSplitStrongZStep D A G lam b u =
      convexProjection D (u + lam • ContinuousLinearMap.adjoint A (b • (G (A u) - A u))) := rfl

/-- Rewriting `avgSplitStrongZStep` via the Krasnoselskii averaged operator $G_b = (1 - b) I +
b G$. -/
theorem avgSplitStrongZStep_eq_krasnoselskiiAvg (D : Set H₁) (A : H₁ →L[ℝ] H₂) (G : H₂ → H₂)
    (lam b : ℝ) (u : H₁) :
    avgSplitStrongZStep D A G lam b u =
      convexProjection D
        (u + lam • ContinuousLinearMap.adjoint A (krasnoselskiiAvg b G (A u) - A u)) := by
  rw [avgSplitStrongZStep_apply, krasnoselskiiAvg_sub_self]

/-- Sequence of closed convex subsets $(D_p)_{p \in \mathbb{N}}$ generated by the hybrid
shrinking-projection averaged split common fixed-point algorithm. -/
@[expose]
noncomputable def avgSplitStrongSet (D : Set H₁) (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (lam b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) : Set H₁ :=
  (hybridStrongPair D (avgSplitStrongZStep D A G lam b) F α u₀ p).2

/-- Sequence $(u_p)_{p \in \mathbb{N}}$ generated by the hybrid shrinking-projection averaged split
common fixed-point algorithm from initial point $u_0 \in D$. -/
@[expose]
noncomputable def avgSplitStrongSeq (D : Set H₁) (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (lam b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) : H₁ :=
  (hybridStrongPair D (avgSplitStrongZStep D A G lam b) F α u₀ p).1

/-- Intermediate projection sequence $(z_p)_{p \in \mathbb{N}}$ accompanying `avgSplitStrongSeq`. -/
@[expose]
noncomputable def avgSplitStrongZSeq (D : Set H₁) (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (lam b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) : H₁ :=
  avgSplitStrongZStep D A G lam b (avgSplitStrongSeq D A F G lam b α u₀ p)

/-- Intermediate relaxation sequence $(y_p)_{p \in \mathbb{N}}$ accompanying `avgSplitStrongSeq`. -/
@[expose]
noncomputable def avgSplitStrongYSeq (D : Set H₁) (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (lam b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) : H₁ :=
  avgSplitStrongYStep F (α p) (avgSplitStrongZSeq D A F G lam b α u₀ p)

/-- Definitional equality for `avgSplitStrongZSeq`. -/
theorem avgSplitStrongZSeq_def (D : Set H₁) (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (lam b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    avgSplitStrongZSeq D A F G lam b α u₀ = fun p ↦
      avgSplitStrongZStep D A G lam b (avgSplitStrongSeq D A F G lam b α u₀ p) := rfl

/-- Pointwise evaluation formula for `avgSplitStrongZSeq`. -/
@[simp, grind =]
theorem avgSplitStrongZSeq_apply (D : Set H₁) (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (lam b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) :
    avgSplitStrongZSeq D A F G lam b α u₀ p =
      convexProjection D (avgSplitStrongSeq D A F G lam b α u₀ p +
        lam • ContinuousLinearMap.adjoint A
          (b • (G (A (avgSplitStrongSeq D A F G lam b α u₀ p)) -
            A (avgSplitStrongSeq D A F G lam b α u₀ p)))) := rfl

/-- Definitional equality for `avgSplitStrongYSeq`. -/
theorem avgSplitStrongYSeq_def (D : Set H₁) (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (lam b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    avgSplitStrongYSeq D A F G lam b α u₀ = fun p ↦
      avgSplitStrongYStep F (α p) (avgSplitStrongZSeq D A F G lam b α u₀ p) := rfl

/-- Pointwise evaluation formula for `avgSplitStrongYSeq`. -/
@[simp, grind =]
theorem avgSplitStrongYSeq_apply (D : Set H₁) (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (lam b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) :
    avgSplitStrongYSeq D A F G lam b α u₀ p =
      α p • avgSplitStrongZSeq D A F G lam b α u₀ p +
        (1 - α p) • F (avgSplitStrongZSeq D A F G lam b α u₀ p) := rfl

/-- Initial subset $D_0 = D$ for `avgSplitStrongSet`. -/
@[simp, grind =]
theorem avgSplitStrongSet_zero (D : Set H₁) (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (lam b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    avgSplitStrongSet D A F G lam b α u₀ 0 = D := rfl

/-- Initial iterate $u_0$ for `avgSplitStrongSeq`. -/
@[simp, grind =]
theorem avgSplitStrongSeq_zero (D : Set H₁) (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (lam b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    avgSplitStrongSeq D A F G lam b α u₀ 0 = u₀ := rfl

/-- Recursive shrinking-set step $D_{p+1} = \{u \in D_p \mid \|y_p - u\| \le \|z_p - u\| \le
\|u_p - u\|\}$ for `avgSplitStrongSet`. -/
@[simp, grind =]
theorem avgSplitStrongSet_succ (D : Set H₁) (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (lam b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) :
    avgSplitStrongSet D A F G lam b α u₀ (p + 1) =
      {u ∈ avgSplitStrongSet D A F G lam b α u₀ p |
        ‖avgSplitStrongYSeq D A F G lam b α u₀ p - u‖ ≤
          ‖avgSplitStrongZSeq D A F G lam b α u₀ p - u‖ ∧
        ‖avgSplitStrongZSeq D A F G lam b α u₀ p - u‖ ≤
          ‖avgSplitStrongSeq D A F G lam b α u₀ p - u‖} := rfl

/-- Recursive projection step $u_{p+1} = P_{D_{p+1}}(u_0)$ for `avgSplitStrongSeq`. -/
@[simp, grind =]
theorem avgSplitStrongSeq_succ (D : Set H₁) (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (lam b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) :
    avgSplitStrongSeq D A F G lam b α u₀ (p + 1) =
      convexProjection (avgSplitStrongSet D A F G lam b α u₀ (p + 1)) u₀ := rfl

/-- Definitional recursion characterization for `avgSplitStrongSet`. -/
theorem avgSplitStrongSet_def (D : Set H₁) (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (lam b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    avgSplitStrongSet D A F G lam b α u₀ 0 = D ∧
      ∀ p : ℕ, avgSplitStrongSet D A F G lam b α u₀ (p + 1) =
        avgSplitStrongNextSet (avgSplitStrongSet D A F G lam b α u₀ p)
          (avgSplitStrongSeq D A F G lam b α u₀ p)
          (avgSplitStrongZSeq D A F G lam b α u₀ p)
          (avgSplitStrongYSeq D A F G lam b α u₀ p) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Definitional recursion characterization for `avgSplitStrongSeq`. -/
theorem avgSplitStrongSeq_def (D : Set H₁) (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (lam b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    avgSplitStrongSeq D A F G lam b α u₀ 0 = u₀ ∧
      ∀ p : ℕ, avgSplitStrongSeq D A F G lam b α u₀ (p + 1) =
        convexProjection (avgSplitStrongSet D A F G lam b α u₀ (p + 1)) u₀ :=
  ⟨rfl, fun _ ↦ rfl⟩

end SplitAlgorithm

section FamilyAlgorithm

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Shrinking-projection set sequence $(D_p)_{p \in \mathbb{N}}$ for the finite-family averaged
split common fixed-point algorithm. -/
@[expose] noncomputable def familySplitStrongSet {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Set H₁)
    (A : H₁ →L[ℝ] H₂) (c ϑ a : ι → ℝ) (F : ι → H₁ → H₁) (d φ b : κ → ℝ) (G : κ → H₂ → H₂)
    (lam : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) : Set H₁ :=
  avgSplitStrongSet D A
    (convexCombKrasnoselskiiAvg c ϑ (fun i ↦ krasnoselskiiAvg (a i) (F i)))
    (convexCombKrasnoselskiiAvg d φ (fun j ↦ krasnoselskiiAvg (b j) (G j)))
    lam 1 α u₀ p

/-- Iterate sequence $(u_p)_{p \in \mathbb{N}}$ for the finite-family averaged split common
fixed-point algorithm. -/
@[expose] noncomputable def familySplitStrongSeq {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Set H₁)
    (A : H₁ →L[ℝ] H₂) (c ϑ a : ι → ℝ) (F : ι → H₁ → H₁) (d φ b : κ → ℝ) (G : κ → H₂ → H₂)
    (lam : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) : H₁ :=
  avgSplitStrongSeq D A
    (convexCombKrasnoselskiiAvg c ϑ (fun i ↦ krasnoselskiiAvg (a i) (F i)))
    (convexCombKrasnoselskiiAvg d φ (fun j ↦ krasnoselskiiAvg (b j) (G j)))
    lam 1 α u₀ p

/-- Intermediate projection sequence $(z_p)_{p \in \mathbb{N}}$ for `familySplitStrongSeq`. -/
@[expose] noncomputable def familySplitStrongZSeq {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Set H₁)
    (A : H₁ →L[ℝ] H₂) (c ϑ a : ι → ℝ) (F : ι → H₁ → H₁) (d φ b : κ → ℝ) (G : κ → H₂ → H₂)
    (lam : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) : H₁ :=
  avgSplitStrongZSeq D A
    (convexCombKrasnoselskiiAvg c ϑ (fun i ↦ krasnoselskiiAvg (a i) (F i)))
    (convexCombKrasnoselskiiAvg d φ (fun j ↦ krasnoselskiiAvg (b j) (G j)))
    lam 1 α u₀ p

/-- Intermediate relaxation sequence $(y_p)_{p \in \mathbb{N}}$ for `familySplitStrongSeq`. -/
@[expose] noncomputable def familySplitStrongYSeq {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Set H₁)
    (A : H₁ →L[ℝ] H₂) (c ϑ a : ι → ℝ) (F : ι → H₁ → H₁) (d φ b : κ → ℝ) (G : κ → H₂ → H₂)
    (lam : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) : H₁ :=
  avgSplitStrongYSeq D A
    (convexCombKrasnoselskiiAvg c ϑ (fun i ↦ krasnoselskiiAvg (a i) (F i)))
    (convexCombKrasnoselskiiAvg d φ (fun j ↦ krasnoselskiiAvg (b j) (G j)))
    lam 1 α u₀ p

/-- Definitional equality for `familySplitStrongSet`. -/
theorem familySplitStrongSet_def {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Set H₁)
    (A : H₁ →L[ℝ] H₂) (c ϑ a : ι → ℝ) (F : ι → H₁ → H₁) (d φ b : κ → ℝ) (G : κ → H₂ → H₂)
    (lam : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    familySplitStrongSet D A c ϑ a F d φ b G lam α u₀ =
      avgSplitStrongSet D A
        (convexCombKrasnoselskiiAvg c ϑ (fun i ↦ krasnoselskiiAvg (a i) (F i)))
        (convexCombKrasnoselskiiAvg d φ (fun j ↦ krasnoselskiiAvg (b j) (G j)))
        lam 1 α u₀ := rfl

/-- Definitional equality for `familySplitStrongSeq`. -/
theorem familySplitStrongSeq_def {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Set H₁)
    (A : H₁ →L[ℝ] H₂) (c ϑ a : ι → ℝ) (F : ι → H₁ → H₁) (d φ b : κ → ℝ) (G : κ → H₂ → H₂)
    (lam : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    familySplitStrongSeq D A c ϑ a F d φ b G lam α u₀ =
      avgSplitStrongSeq D A
        (convexCombKrasnoselskiiAvg c ϑ (fun i ↦ krasnoselskiiAvg (a i) (F i)))
        (convexCombKrasnoselskiiAvg d φ (fun j ↦ krasnoselskiiAvg (b j) (G j)))
        lam 1 α u₀ := rfl

/-- Initial subset $D_0 = D$ for `familySplitStrongSet`. -/
@[simp, grind =]
theorem familySplitStrongSet_zero {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Set H₁)
    (A : H₁ →L[ℝ] H₂) (c ϑ a : ι → ℝ) (F : ι → H₁ → H₁) (d φ b : κ → ℝ) (G : κ → H₂ → H₂)
    (lam : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    familySplitStrongSet D A c ϑ a F d φ b G lam α u₀ 0 = D := rfl

/-- Initial iterate $u_0$ for `familySplitStrongSeq`. -/
@[simp, grind =]
theorem familySplitStrongSeq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Set H₁)
    (A : H₁ →L[ℝ] H₂) (c ϑ a : ι → ℝ) (F : ι → H₁ → H₁) (d φ b : κ → ℝ) (G : κ → H₂ → H₂)
    (lam : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    familySplitStrongSeq D A c ϑ a F d φ b G lam α u₀ 0 = u₀ := rfl

/-- Pointwise evaluation formula for `familySplitStrongZSeq`. -/
@[simp, grind =]
theorem familySplitStrongZSeq_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Set H₁)
    (A : H₁ →L[ℝ] H₂) (c ϑ a : ι → ℝ) (F : ι → H₁ → H₁) (d φ b : κ → ℝ) (G : κ → H₂ → H₂)
    (lam : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) :
    familySplitStrongZSeq D A c ϑ a F d φ b G lam α u₀ p =
      convexProjection D (familySplitStrongSeq D A c ϑ a F d φ b G lam α u₀ p +
        lam • ContinuousLinearMap.adjoint A
          (convexCombKrasnoselskiiAvg d φ (fun j ↦ krasnoselskiiAvg (b j) (G j))
              (A (familySplitStrongSeq D A c ϑ a F d φ b G lam α u₀ p)) -
            A (familySplitStrongSeq D A c ϑ a F d φ b G lam α u₀ p))) := by
  change avgSplitStrongZSeq D A
    (convexCombKrasnoselskiiAvg c ϑ (fun i ↦ krasnoselskiiAvg (a i) (F i)))
    (convexCombKrasnoselskiiAvg d φ (fun j ↦ krasnoselskiiAvg (b j) (G j)))
    lam 1 α u₀ p = _
  rw [avgSplitStrongZSeq_apply, one_smul]
  rfl

/-- Pointwise evaluation formula for `familySplitStrongYSeq`. -/
@[simp, grind =]
theorem familySplitStrongYSeq_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Set H₁)
    (A : H₁ →L[ℝ] H₂) (c ϑ a : ι → ℝ) (F : ι → H₁ → H₁) (d φ b : κ → ℝ) (G : κ → H₂ → H₂)
    (lam : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) :
    familySplitStrongYSeq D A c ϑ a F d φ b G lam α u₀ p =
      α p • familySplitStrongZSeq D A c ϑ a F d φ b G lam α u₀ p +
        (1 - α p) • convexCombKrasnoselskiiAvg c ϑ (fun i ↦ krasnoselskiiAvg (a i) (F i))
          (familySplitStrongZSeq D A c ϑ a F d φ b G lam α u₀ p) := rfl

/-- Recursive shrinking-set step for `familySplitStrongSet`. -/
@[simp, grind =]
theorem familySplitStrongSet_succ {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Set H₁)
    (A : H₁ →L[ℝ] H₂) (c ϑ a : ι → ℝ) (F : ι → H₁ → H₁) (d φ b : κ → ℝ) (G : κ → H₂ → H₂)
    (lam : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) :
    familySplitStrongSet D A c ϑ a F d φ b G lam α u₀ (p + 1) =
      {u ∈ familySplitStrongSet D A c ϑ a F d φ b G lam α u₀ p |
        ‖familySplitStrongYSeq D A c ϑ a F d φ b G lam α u₀ p - u‖ ≤
          ‖familySplitStrongZSeq D A c ϑ a F d φ b G lam α u₀ p - u‖ ∧
        ‖familySplitStrongZSeq D A c ϑ a F d φ b G lam α u₀ p - u‖ ≤
          ‖familySplitStrongSeq D A c ϑ a F d φ b G lam α u₀ p - u‖} := rfl

/-- Recursive projection step $u_{p+1} = P_{D_{p+1}}(u_0)$ for `familySplitStrongSeq`. -/
@[simp, grind =]
theorem familySplitStrongSeq_succ {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Set H₁)
    (A : H₁ →L[ℝ] H₂) (c ϑ a : ι → ℝ) (F : ι → H₁ → H₁) (d φ b : κ → ℝ) (G : κ → H₂ → H₂)
    (lam : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) :
    familySplitStrongSeq D A c ϑ a F d φ b G lam α u₀ (p + 1) =
      convexProjection (familySplitStrongSet D A c ϑ a F d φ b G lam α u₀ (p + 1)) u₀ := rfl

end FamilyAlgorithm

section CommonFixedPtAlgorithms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Shrinking-projection set sequence $(D_p)_{p \in \mathbb{N}}$ for the repaired common
fixed-point iteration with $z_p = P_D((1 - \lambda) u_p + \lambda ((1 - a) u_p + a G u_p))$. -/
@[expose] noncomputable def commonFixedPtStrongSet (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ)
    (u₀ : H) (p : ℕ) : Set H :=
  avgSplitStrongSet D (ContinuousLinearMap.id ℝ H) F G lam a α u₀ p

/-- Iterate sequence $(u_p)_{p \in \mathbb{N}}$ for the repaired common fixed-point iteration. -/
@[expose] noncomputable def commonFixedPtStrongSeq (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ)
    (u₀ : H) (p : ℕ) : H :=
  avgSplitStrongSeq D (ContinuousLinearMap.id ℝ H) F G lam a α u₀ p

/-- Intermediate projection sequence $(z_p)_{p \in \mathbb{N}}$ for `commonFixedPtStrongSeq`. -/
@[expose]
noncomputable def commonFixedPtStrongZSeq (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ)
    (u₀ : H) (p : ℕ) : H :=
  avgSplitStrongZSeq D (ContinuousLinearMap.id ℝ H) F G lam a α u₀ p

/-- Intermediate relaxation sequence $(y_p)_{p \in \mathbb{N}}$ for `commonFixedPtStrongSeq`. -/
@[expose]
noncomputable def commonFixedPtStrongYSeq (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ)
    (u₀ : H) (p : ℕ) : H :=
  avgSplitStrongYSeq D (ContinuousLinearMap.id ℝ H) F G lam a α u₀ p

/-- Definitional equality for `commonFixedPtStrongSet`. -/
theorem commonFixedPtStrongSet_def (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ) (u₀ : H) :
    commonFixedPtStrongSet D F G lam a α u₀ =
      avgSplitStrongSet D (ContinuousLinearMap.id ℝ H) F G lam a α u₀ := rfl

/-- Definitional equality for `commonFixedPtStrongSeq`. -/
theorem commonFixedPtStrongSeq_def (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ) (u₀ : H) :
    commonFixedPtStrongSeq D F G lam a α u₀ =
      avgSplitStrongSeq D (ContinuousLinearMap.id ℝ H) F G lam a α u₀ := rfl

/-- Initial subset $D_0 = D$ for `commonFixedPtStrongSet`. -/
@[simp, grind =]
theorem commonFixedPtStrongSet_zero (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ)
    (u₀ : H) :
    commonFixedPtStrongSet D F G lam a α u₀ 0 = D := rfl

/-- Initial iterate $u_0$ for `commonFixedPtStrongSeq`. -/
@[simp, grind =]
theorem commonFixedPtStrongSeq_zero (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ)
    (u₀ : H) :
    commonFixedPtStrongSeq D F G lam a α u₀ 0 = u₀ := rfl

/-- Pointwise evaluation formula $z_p = P_D((1 - \lambda) u_p + \lambda ((1 - a) u_p + a G u_p))$
for `commonFixedPtStrongZSeq`. -/
@[simp, grind =]
theorem commonFixedPtStrongZSeq_apply (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ)
    (u₀ : H) (p : ℕ) :
    commonFixedPtStrongZSeq D F G lam a α u₀ p =
      convexProjection D
        ((1 - lam) • commonFixedPtStrongSeq D F G lam a α u₀ p +
          lam • ((1 - a) • commonFixedPtStrongSeq D F G lam a α u₀ p +
            a • G (commonFixedPtStrongSeq D F G lam a α u₀ p))) := by
  change avgSplitStrongZSeq D (ContinuousLinearMap.id ℝ H) F G lam a α u₀ p = _
  rw [avgSplitStrongZSeq_apply, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  congr 1
  change commonFixedPtStrongSeq D F G lam a α u₀ p +
      lam • (a • (G (commonFixedPtStrongSeq D F G lam a α u₀ p) -
        commonFixedPtStrongSeq D F G lam a α u₀ p)) = _
  module

/-- Pointwise evaluation formula for `commonFixedPtStrongYSeq`. -/
@[simp, grind =]
theorem commonFixedPtStrongYSeq_apply (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ)
    (u₀ : H) (p : ℕ) :
    commonFixedPtStrongYSeq D F G lam a α u₀ p =
      α p • commonFixedPtStrongZSeq D F G lam a α u₀ p +
        (1 - α p) • F (commonFixedPtStrongZSeq D F G lam a α u₀ p) := rfl

/-- Recursive shrinking-set step for `commonFixedPtStrongSet`. -/
@[simp, grind =]
theorem commonFixedPtStrongSet_succ (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ)
    (u₀ : H) (p : ℕ) :
    commonFixedPtStrongSet D F G lam a α u₀ (p + 1) =
      {u ∈ commonFixedPtStrongSet D F G lam a α u₀ p |
        ‖commonFixedPtStrongYSeq D F G lam a α u₀ p - u‖ ≤
          ‖commonFixedPtStrongZSeq D F G lam a α u₀ p - u‖ ∧
        ‖commonFixedPtStrongZSeq D F G lam a α u₀ p - u‖ ≤
          ‖commonFixedPtStrongSeq D F G lam a α u₀ p - u‖} := rfl

/-- Recursive projection step for `commonFixedPtStrongSeq`. -/
@[simp, grind =]
theorem commonFixedPtStrongSeq_succ (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ)
    (u₀ : H) (p : ℕ) :
    commonFixedPtStrongSeq D F G lam a α u₀ (p + 1) =
      convexProjection (commonFixedPtStrongSet D F G lam a α u₀ (p + 1)) u₀ := rfl

/-- Shrinking-projection set sequence $(D_p)_{p \in \mathbb{N}}$ for the unscaled common
fixed-point iteration with $z_p = P_D((1 - \lambda) u_p + \lambda ((1 - a) u_p + G u_p))$. -/
@[expose] noncomputable def corSplitStrongSet (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ)
    (u₀ : H) (p : ℕ) : Set H :=
  (hybridStrongPair D
    (fun u ↦ convexProjection D ((1 - lam) • u + lam • ((1 - a) • u + G u))) F α u₀ p).2

/-- Iterate sequence $(u_p)_{p \in \mathbb{N}}$ for the unscaled common fixed-point iteration with
$z_p = P_D((1 - \lambda) u_p + \lambda ((1 - a) u_p + G u_p))$. -/
@[expose] noncomputable def corSplitStrongSeq (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ)
    (u₀ : H) (p : ℕ) : H :=
  (hybridStrongPair D
    (fun u ↦ convexProjection D ((1 - lam) • u + lam • ((1 - a) • u + G u))) F α u₀ p).1

/-- Intermediate projection sequence $(z_p)_{p \in \mathbb{N}}$ for `corSplitStrongSeq`. -/
@[expose] noncomputable def corSplitStrongZSeq (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ)
    (u₀ : H) (p : ℕ) : H :=
  convexProjection D ((1 - lam) • corSplitStrongSeq D F G lam a α u₀ p +
    lam • ((1 - a) • corSplitStrongSeq D F G lam a α u₀ p +
      G (corSplitStrongSeq D F G lam a α u₀ p)))

/-- Intermediate relaxation sequence $(y_p)_{p \in \mathbb{N}}$ for `corSplitStrongSeq`. -/
@[expose] noncomputable def corSplitStrongYSeq (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ)
    (u₀ : H) (p : ℕ) : H :=
  α p • corSplitStrongZSeq D F G lam a α u₀ p +
    (1 - α p) • F (corSplitStrongZSeq D F G lam a α u₀ p)

/-- Definitional equality for `corSplitStrongSet`. -/
theorem corSplitStrongSet_def (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ) (u₀ : H) :
    corSplitStrongSet D F G lam a α u₀ = fun p ↦ (hybridStrongPair D
      (fun u ↦ convexProjection D ((1 - lam) • u + lam • ((1 - a) • u + G u)))
      F α u₀ p).2 := rfl

/-- Definitional equality for `corSplitStrongSeq`. -/
theorem corSplitStrongSeq_def (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ) (u₀ : H) :
    corSplitStrongSeq D F G lam a α u₀ = fun p ↦ (hybridStrongPair D
      (fun u ↦ convexProjection D ((1 - lam) • u + lam • ((1 - a) • u + G u)))
      F α u₀ p).1 := rfl

/-- Initial subset $D_0 = D$ for `corSplitStrongSet`. -/
@[simp, grind =]
theorem corSplitStrongSet_zero (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ) (u₀ : H) :
    corSplitStrongSet D F G lam a α u₀ 0 = D := rfl

/-- Initial iterate $u_0$ for `corSplitStrongSeq`. -/
@[simp, grind =]
theorem corSplitStrongSeq_zero (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ) (u₀ : H) :
    corSplitStrongSeq D F G lam a α u₀ 0 = u₀ := rfl

/-- Pointwise evaluation formula for `corSplitStrongZSeq`. -/
@[simp, grind =]
theorem corSplitStrongZSeq_apply (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ) (u₀ : H)
    (p : ℕ) :
    corSplitStrongZSeq D F G lam a α u₀ p =
      convexProjection D ((1 - lam) • corSplitStrongSeq D F G lam a α u₀ p +
        lam • ((1 - a) • corSplitStrongSeq D F G lam a α u₀ p +
          G (corSplitStrongSeq D F G lam a α u₀ p))) := rfl

/-- Pointwise evaluation formula for `corSplitStrongYSeq`. -/
@[simp, grind =]
theorem corSplitStrongYSeq_apply (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ) (u₀ : H)
    (p : ℕ) :
    corSplitStrongYSeq D F G lam a α u₀ p =
      α p • corSplitStrongZSeq D F G lam a α u₀ p +
        (1 - α p) • F (corSplitStrongZSeq D F G lam a α u₀ p) := rfl

/-- Recursive shrinking-set step for `corSplitStrongSet`. -/
@[simp, grind =]
theorem corSplitStrongSet_succ (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ) (u₀ : H)
    (p : ℕ) :
    corSplitStrongSet D F G lam a α u₀ (p + 1) =
      {u ∈ corSplitStrongSet D F G lam a α u₀ p |
        ‖corSplitStrongYSeq D F G lam a α u₀ p - u‖ ≤
          ‖corSplitStrongZSeq D F G lam a α u₀ p - u‖ ∧
        ‖corSplitStrongZSeq D F G lam a α u₀ p - u‖ ≤
          ‖corSplitStrongSeq D F G lam a α u₀ p - u‖} := rfl

/-- Recursive projection step for `corSplitStrongSeq`. -/
@[simp, grind =]
theorem corSplitStrongSeq_succ (D : Set H) (F G : H → H) (lam a : ℝ) (α : ℕ → ℝ) (u₀ : H)
    (p : ℕ) :
    corSplitStrongSeq D F G lam a α u₀ (p + 1) =
      convexProjection (corSplitStrongSet D F G lam a α u₀ (p + 1)) u₀ := rfl

end CommonFixedPtAlgorithms

end AlgorithmDefs

/-! ### Strong Convergence Theorems for Shrinking-Projection Split Algorithms -/

section ConvergenceProofs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma norm_avgSplitStrongZStep_sub_sq_le {D : Set H₁} (hDne : D.Nonempty)
    (hDcl : IsClosed D) (hDconv : Convex ℝ D) {E : Set H₂} {A : H₁ →L[ℝ] H₂} {β : ℝ}
    {G : H₂ → H₂} (hG : IsDemicontractiveOn E β G) {lam b : ℝ} (hlam : 0 ≤ lam)
    (hb : b ∈ Set.Ioc 0 (1 - β)) {u v : H₁} (hvD : v ∈ D) (hAuE : A u ∈ E)
    (hvG : A v ∈ fixedPointsOn E G) :
    ‖avgSplitStrongZStep D A G lam b u - v‖ ^ 2 ≤
      ‖u - v‖ ^ 2 - lam * (1 - lam * ‖ContinuousLinearMap.adjoint A‖ ^ 2) *
        ‖krasnoselskiiAvg b G (A u) - A u‖ ^ 2 := by
  set w : H₂ := krasnoselskiiAvg b G (A u) - A u
  have hproj : ‖avgSplitStrongZStep D A G lam b u - v‖ ≤
      ‖(u + lam • ContinuousLinearMap.adjoint A w) - v‖ := by
    rw [avgSplitStrongZStep_eq_krasnoselskiiAvg]
    exact norm_convexProjection_sub_le hDne hDcl hDconv _ hvD
  have hsq : ‖avgSplitStrongZStep D A G lam b u - v‖ ^ 2 ≤
      ‖(u - v) + lam • ContinuousLinearMap.adjoint A w‖ ^ 2 := by
    have hrew : (u + lam • ContinuousLinearMap.adjoint A w) - v =
        (u - v) + lam • ContinuousLinearMap.adjoint A w := by abel
    rw [← hrew]
    exact pow_le_pow_left₀ (norm_nonneg _) hproj 2
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hlam, mul_pow,
    real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, map_sub] at hsq
  have hGb : IsQuasiNonexpansiveOn E (krasnoselskiiAvg b G) :=
    isQuasiNonexpansiveOn_krasnoselskiiAvg_of_mem_Ioc hG hb
  have hvGb : A v ∈ fixedPointsOn E (krasnoselskiiAvg b G) :=
    ⟨hvG.1, isFixedPt_krasnoselskiiAvg_of_isFixedPt hvG.2 b⟩
  have h1 := IsQuasiNonexpansiveOn.inner_sub_apply_sub_fixedPt_ge hGb hAuE hvGb
  have hrev : ⟪A u - krasnoselskiiAvg b G (A u), A u - A v⟫_ℝ = -⟪A u - A v, w⟫_ℝ := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  have hnorm_w : ‖A u - krasnoselskiiAvg b G (A u)‖ = ‖w‖ := norm_sub_rev _ _
  rw [hrev, hnorm_w] at h1
  have hadj : ‖ContinuousLinearMap.adjoint A w‖ ^ 2 ≤
      ‖ContinuousLinearMap.adjoint A‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ w) 2
  have hterm1 : lam ^ 2 * ‖ContinuousLinearMap.adjoint A w‖ ^ 2 ≤
      lam ^ 2 * (‖ContinuousLinearMap.adjoint A‖ ^ 2 * ‖w‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hadj (sq_nonneg _)
  have hterm2 : 2 * (lam * ⟪A u - A v, w⟫_ℝ) ≤ -lam * ‖w‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 hlam
    linarith
  nlinarith

omit [CompleteSpace H₁] in
/-- Closedness and convexity of a single shrinking-projection step `avgSplitStrongNextSet`. -/
theorem avgSplitStrongNextSet_isClosed_and_convex {D_p : Set H₁} (hDcl : IsClosed D_p)
    (hDconv : Convex ℝ D_p) (u_p z_p y_p : H₁) :
    IsClosed (avgSplitStrongNextSet D_p u_p z_p y_p) ∧
      Convex ℝ (avgSplitStrongNextSet D_p u_p z_p y_p) := by
  have heq : avgSplitStrongNextSet D_p u_p z_p y_p =
      D_p ∩ ({u : H₁ | ‖y_p - u‖ ≤ ‖z_p - u‖} ∩ {u : H₁ | ‖z_p - u‖ ≤ ‖u_p - u‖}) := by
    ext u
    simp only [mem_avgSplitStrongNextSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [heq]
  have h1 := isClosed_and_convex_bisector y_p z_p
  have h2 := isClosed_and_convex_bisector z_p u_p
  exact ⟨hDcl.inter (h1.1.inter h2.1), hDconv.inter (h1.2.inter h2.2)⟩

/-- Closedness, convexity, nestedness, solution-set inclusion, and iterate membership for the
shrinking-projection domains $D_p$ of `avgSplitStrongSet`. -/
theorem avgSplitStrongSet_invariant {D : Set H₁} (hDcl : IsClosed D) (hDconv : Convex ℝ D)
    {E : Set H₂} {A : H₁ →L[ℝ] H₂} (hMaps : Set.MapsTo A D E) {αF β : ℝ} {F : H₁ → H₁}
    {G : H₂ → H₂} (hF : IsDemicontractiveOn D αF F) (hG : IsDemicontractiveOn E β G)
    (hΓ : (splitCommonFixedPointsOn D E A F G).Nonempty) {lam b : ℝ} (hlam : 0 ≤ lam)
    (hlam_le : lam * ‖ContinuousLinearMap.adjoint A‖ ^ 2 ≤ 1) (hb : b ∈ Set.Ioc 0 (1 - β))
    {α : ℕ → ℝ} (hα_low : ∀ p, αF ≤ α p) (hα_lt : ∀ p, α p < 1) {u₀ : H₁} (hu₀ : u₀ ∈ D) :
    ∀ p : ℕ,
      IsClosed (avgSplitStrongSet D A F G lam b α u₀ p) ∧
        Convex ℝ (avgSplitStrongSet D A F G lam b α u₀ p) ∧
        splitCommonFixedPointsOn D E A F G ⊆ avgSplitStrongSet D A F G lam b α u₀ p ∧
        avgSplitStrongSet D A F G lam b α u₀ p ⊆ D ∧
        avgSplitStrongSeq D A F G lam b α u₀ p ∈ avgSplitStrongSet D A F G lam b α u₀ p := by
  intro p
  induction p with
  | zero =>
      refine ⟨hDcl, hDconv, fun v hv ↦ hv.1.1, Subset.rfl, hu₀⟩
  | succ p ih =>
      rcases ih with ⟨hDp_cl, hDp_conv, hΓDp, hDpD, huDp⟩
      set Dp := avgSplitStrongSet D A F G lam b α u₀ p
      set up := avgSplitStrongSeq D A F G lam b α u₀ p
      set zp := avgSplitStrongZSeq D A F G lam b α u₀ p
      set yp := avgSplitStrongYSeq D A F G lam b α u₀ p
      have hDne : D.Nonempty := ⟨u₀, hu₀⟩
      have hupD : up ∈ D := hDpD huDp
      have hzpD : zp ∈ D := convexProjection_mem hDne hDcl hDconv _
      have hNext_cc := avgSplitStrongNextSet_isClosed_and_convex hDp_cl hDp_conv up zp yp
      have hΓ_sub : splitCommonFixedPointsOn D E A F G ⊆ avgSplitStrongNextSet Dp up zp yp := by
        intro v hv
        refine ⟨hΓDp hv, ?_, ?_⟩
        · have h1mp : 1 - α p ∈ Set.Ioc 0 (1 - αF) :=
            ⟨sub_pos.mpr (hα_lt p), by linarith [hα_low p]⟩
          have hFqne : IsQuasiNonexpansiveOn D (krasnoselskiiAvg (1 - α p) F) :=
            isQuasiNonexpansiveOn_krasnoselskiiAvg_of_mem_Ioc hF h1mp
          have hvF : v ∈ fixedPointsOn D (krasnoselskiiAvg (1 - α p) F) := by
            rw [fixedPointsOn_krasnoselskiiAvg h1mp.1.ne']; exact hv.1
          change ‖avgSplitStrongYStep F (α p) zp - v‖ ≤ ‖zp - v‖
          rw [avgSplitStrongYStep_eq_krasnoselskiiAvg]
          exact (isQuasiNonexpansiveOn_iff.mp hFqne).2 hzpD hvF
        · have hzsq := norm_avgSplitStrongZStep_sub_sq_le hDne hDcl hDconv hG hlam hb hv.1.1
            (hMaps hupD) hv.2
          have hnn : 0 ≤ lam * (1 - lam * ‖ContinuousLinearMap.adjoint A‖ ^ 2) *
              ‖krasnoselskiiAvg b G (A up) - A up‖ ^ 2 :=
            mul_nonneg (mul_nonneg hlam (sub_nonneg.mpr hlam_le)) (sq_nonneg _)
          have hle : ‖zp - v‖ ^ 2 ≤ ‖up - v‖ ^ 2 := by
            change ‖avgSplitStrongZStep D A G lam b up - v‖ ^ 2 ≤ _
            linarith
          exact (abs_le_of_sq_le_sq' hle (norm_nonneg _)).2
      have hNext_ne : (avgSplitStrongNextSet Dp up zp yp).Nonempty := hΓ.mono hΓ_sub
      have hsucc_eq : avgSplitStrongSet D A F G lam b α u₀ (p + 1) =
          avgSplitStrongNextSet Dp up zp yp := rfl
      refine ⟨hsucc_eq ▸ hNext_cc.1, hsucc_eq ▸ hNext_cc.2, hsucc_eq ▸ hΓ_sub, ?_, ?_⟩
      · exact hsucc_eq ▸ Subset.trans (fun _ h ↦ h.1) hDpD
      · rw [avgSplitStrongSeq_succ, hsucc_eq]
        exact convexProjection_mem hNext_ne hNext_cc.1 hNext_cc.2 u₀

/-- Quadratic descent estimate for `avgSplitStrongZSeq`: for any $v \in \Gamma$,
$\|z_p - v\|^2 \le \|u_p - v\|^2 - \lambda (1 - \lambda \|A^\dagger\|^2)
\|G_b(A u_p) - A u_p\|^2$. -/
theorem norm_avgSplitStrongZSeq_sub_sq_le {D : Set H₁} (hDcl : IsClosed D) (hDconv : Convex ℝ D)
    {E : Set H₂} {A : H₁ →L[ℝ] H₂} (hMaps : Set.MapsTo A D E) {αF β : ℝ} {F : H₁ → H₁}
    {G : H₂ → H₂} (hF : IsDemicontractiveOn D αF F) (hG : IsDemicontractiveOn E β G)
    (hΓ : (splitCommonFixedPointsOn D E A F G).Nonempty) {lam b : ℝ} (hlam : 0 ≤ lam)
    (hlam_le : lam * ‖ContinuousLinearMap.adjoint A‖ ^ 2 ≤ 1) (hb : b ∈ Set.Ioc 0 (1 - β))
    {α : ℕ → ℝ} (hα_low : ∀ p, αF ≤ α p) (hα_lt : ∀ p, α p < 1) {u₀ : H₁} (hu₀ : u₀ ∈ D)
    {v : H₁} (hv : v ∈ splitCommonFixedPointsOn D E A F G) (p : ℕ) :
    ‖avgSplitStrongZSeq D A F G lam b α u₀ p - v‖ ^ 2 ≤
      ‖avgSplitStrongSeq D A F G lam b α u₀ p - v‖ ^ 2 -
        lam * (1 - lam * ‖ContinuousLinearMap.adjoint A‖ ^ 2) *
          ‖krasnoselskiiAvg b G (A (avgSplitStrongSeq D A F G lam b α u₀ p)) -
            A (avgSplitStrongSeq D A F G lam b α u₀ p)‖ ^ 2 := by
  have hinv := avgSplitStrongSet_invariant hDcl hDconv hMaps hF hG hΓ hlam hlam_le hb hα_low hα_lt
    hu₀ p
  have hupD : avgSplitStrongSeq D A F G lam b α u₀ p ∈ D := hinv.2.2.2.1 hinv.2.2.2.2
  exact norm_avgSplitStrongZStep_sub_sq_le ⟨u₀, hu₀⟩ hDcl hDconv hG hlam hb hv.1.1 (hMaps hupD)
    hv.2

/-- General two-constant strong convergence theorem without requiring $A \ne 0$: for an
$\alpha_F$-demicontractive map $F$ on $D$ and $\beta$-demicontractive map $G$ on $E$ with
$A(D) \subseteq E$, $F - I$ demiclosed at $0$ on $D$, $G - I$ demiclosed at $0$ on $E$,
$b \in (0, 1 - \beta]$, $\lambda > 0$ with $\lambda \|A^\dagger\|^2 < 1$, $\eta < 1$,
$\alpha_p \in [\alpha_F, \eta)$ for all $p$, and $\Gamma \ne \emptyset$, the sequence
`avgSplitStrongSeq` converges strongly to some $u^* \in \Gamma$ and $(A u_p)$ converges strongly
to $A u^* \in E \cap \mathrm{Fix}(G)$. -/
theorem avgSplitStrongSeq_strong_convergence_general {D : Set H₁} (hDcl : IsClosed D)
    (hDconv : Convex ℝ D) {E : Set H₂} {A : H₁ →L[ℝ] H₂} (hMaps : Set.MapsTo A D E)
    {αF β : ℝ} {F : H₁ → H₁} {G : H₂ → H₂} (hF : IsDemicontractiveOn D αF F)
    (hG : IsDemicontractiveOn E β G) (hF_demi : IsDemiclosedAtOn D (fun u ↦ F u - u) 0)
    (hG_demi : IsDemiclosedAtOn E (fun w ↦ G w - w) 0)
    (hΓ : (splitCommonFixedPointsOn D E A F G).Nonempty) {lam b η : ℝ} (hlam : 0 < lam)
    (hlam_lt : lam * ‖ContinuousLinearMap.adjoint A‖ ^ 2 < 1) (hb : b ∈ Set.Ioc 0 (1 - β))
    (hη : η < 1) {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ico αF η) {u₀ : H₁} (hu₀ : u₀ ∈ D) :
    ∃ uStar ∈ splitCommonFixedPointsOn D E A F G,
      Tendsto (avgSplitStrongSeq D A F G lam b α u₀) atTop (𝓝 uStar) ∧
        Tendsto (fun p ↦ A (avgSplitStrongSeq D A F G lam b α u₀ p)) atTop (𝓝 (A uStar)) ∧
        A uStar ∈ fixedPointsOn E G := by
  set Dseq := avgSplitStrongSet D A F G lam b α u₀
  set u := avgSplitStrongSeq D A F G lam b α u₀
  set z := avgSplitStrongZSeq D A F G lam b α u₀
  set y := avgSplitStrongYSeq D A F G lam b α u₀
  have hα_low : ∀ p, αF ≤ α p := fun p ↦ (hα p).1
  have hα_lt : ∀ p, α p < 1 := fun p ↦ (hα p).2.trans hη
  have hinv : ∀ p, IsClosed (Dseq p) ∧ Convex ℝ (Dseq p) ∧
      splitCommonFixedPointsOn D E A F G ⊆ Dseq p ∧ Dseq p ⊆ D ∧ u p ∈ Dseq p :=
    avgSplitStrongSet_invariant hDcl hDconv hMaps hF hG hΓ hlam.le hlam_lt.le hb hα_low hα_lt hu₀
  have hDseq_anti : ∀ ⦃p q : ℕ⦄, p ≤ q → Dseq q ⊆ Dseq p := by
    intro p q hpq
    induction hpq with
    | refl => exact Subset.rfl
    | @step k _ ih => exact Subset.trans (fun _ h ↦ h.1) ih
  have hu_mem_prev : ∀ ⦃p q : ℕ⦄, p ≤ q → u q ∈ Dseq p := fun p q hpq ↦
    hDseq_anti hpq (hinv q).2.2.2.2
  have hpyth_zero : ∀ p {w : H₁}, w ∈ Dseq (p + 1) →
      ‖u (p + 1) - u₀‖ ^ 2 + ‖u (p + 1) - w‖ ^ 2 ≤ ‖w - u₀‖ ^ 2 := by
    intro p w hw
    have hinv_s := hinv (p + 1)
    have hDne : (Dseq (p + 1)).Nonempty := ⟨w, hw⟩
    have hle := norm_convexProjection_sub_sq_add_le hDne hinv_s.1 hinv_s.2.1 u₀ hw
    have hup1 : u (p + 1) = convexProjection (Dseq (p + 1)) u₀ := rfl
    rw [← hup1, norm_sub_rev u₀ (u (p + 1)), norm_sub_rev u₀ w] at hle
    exact hle
  have hpyth : ∀ p q, 1 ≤ p → p ≤ q →
      ‖u p - u₀‖ ^ 2 + ‖u p - u q‖ ^ 2 ≤ ‖u q - u₀‖ ^ 2 := by
    intro p q hp hpq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp)
    exact hpyth_zero k (hu_mem_prev hpq)
  obtain ⟨v, hv⟩ := hΓ
  have hnorm_bdd : ∀ p, ‖u p - u₀‖ ≤ ‖v - u₀‖ := by
    intro p
    cases p with
    | zero => simp [u]
    | succ k =>
        have hle := hpyth_zero k ((hinv (k + 1)).2.2.1 hv)
        have hsq : ‖u (k + 1) - u₀‖ ^ 2 ≤ ‖v - u₀‖ ^ 2 := by linarith [sq_nonneg ‖u (k + 1) - v‖]
        exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  have hmono : Monotone (fun p ↦ ‖u p - u₀‖ ^ 2) := by
    refine monotone_nat_of_le_succ fun p ↦ ?_
    cases p with
    | zero => simp [u]
    | succ k =>
        have hle := hpyth (k + 1) (k + 2) (Nat.succ_pos k) (Nat.le_succ _)
        linarith [sq_nonneg ‖u (k + 1) - u (k + 2)‖]
  have hbdd : BddAbove (range fun p ↦ ‖u p - u₀‖ ^ 2) := by
    refine ⟨‖v - u₀‖ ^ 2, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_bdd p) 2
  have hsq_tend : Tendsto (fun p ↦ ‖u p - u₀‖ ^ 2) atTop (𝓝 (⨆ p, ‖u p - u₀‖ ^ 2)) :=
    tendsto_atTop_ciSup hmono hbdd
  have hsq_cauchy : CauchySeq (fun p ↦ ‖u p - u₀‖ ^ 2) := hsq_tend.cauchySeq
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsq_cauchy (ε ^ 2) hεsq
    refine ⟨max N 1, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n with H
    · rw [dist_comm]
      exact H n hn m hm (le_of_not_ge hmn)
    have hm1 : 1 ≤ m := (le_max_right N 1).trans hm
    have hle := hpyth m n hm1 hmn
    have hdist_sq : ‖u n - u₀‖ ^ 2 - ‖u m - u₀‖ ^ 2 < ε ^ 2 := by
      have hmN : N ≤ m := (le_max_left N 1).trans hm
      have hnN : N ≤ n := (le_max_left N 1).trans hn
      have hd := hN n hnN m hmN
      rw [Real.dist_eq] at hd
      exact (abs_lt.mp hd).2
    have hsub_sq : dist (u m) (u n) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm]
      linarith
    have hsq_root := Real.sqrt_lt_sqrt (sq_nonneg (dist (u m) (u n))) hsub_sq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hε.le] at hsq_root
  obtain ⟨uStar, hu_tend⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hu_step0 : Tendsto (fun p ↦ ‖u (p + 1) - u p‖) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun p ↦ u (p + 1) - u p) atTop (𝓝 (uStar - uStar)) :=
      (hu_tend.comp (tendsto_add_atTop_nat 1)).sub hu_tend
    rw [sub_self] at hdiff
    exact tendsto_zero_iff_norm_tendsto_zero.mp hdiff
  have hzu1 : ∀ p, ‖z p - u (p + 1)‖ ≤ ‖u p - u (p + 1)‖ := fun p ↦
    ((hinv (p + 1)).2.2.2.2).2.2
  have hyz1 : ∀ p, ‖y p - z p‖ ≤ 4 * ‖u (p + 1) - u p‖ := fun p ↦ by
    have hmem := (hinv (p + 1)).2.2.2.2
    have h1 : ‖y p - u (p + 1)‖ ≤ ‖z p - u (p + 1)‖ := hmem.2.1
    have h2 : ‖z p - u (p + 1)‖ ≤ ‖u p - u (p + 1)‖ := hmem.2.2
    have hzu : ‖z p - u p‖ ≤ 2 * ‖u (p + 1) - u p‖ := by
      calc ‖z p - u p‖ = ‖(z p - u (p + 1)) + (u (p + 1) - u p)‖ := by congr 1; abel
        _ ≤ ‖z p - u (p + 1)‖ + ‖u (p + 1) - u p‖ := norm_add_le _ _
        _ ≤ ‖u p - u (p + 1)‖ + ‖u (p + 1) - u p‖ := add_le_add h2 le_rfl
        _ = 2 * ‖u (p + 1) - u p‖ := by rw [norm_sub_rev (u p) (u (p + 1)), two_mul]
    have hyu : ‖y p - u p‖ ≤ 2 * ‖u (p + 1) - u p‖ := by
      calc ‖y p - u p‖ = ‖(y p - u (p + 1)) + (u (p + 1) - u p)‖ := by congr 1; abel
        _ ≤ ‖y p - u (p + 1)‖ + ‖u (p + 1) - u p‖ := norm_add_le _ _
        _ ≤ ‖z p - u (p + 1)‖ + ‖u (p + 1) - u p‖ := add_le_add h1 le_rfl
        _ ≤ ‖u p - u (p + 1)‖ + ‖u (p + 1) - u p‖ := add_le_add h2 le_rfl
        _ = 2 * ‖u (p + 1) - u p‖ := by rw [norm_sub_rev (u p) (u (p + 1)), two_mul]
    calc ‖y p - z p‖ = ‖(y p - u p) + (u p - z p)‖ := by congr 1; abel
      _ ≤ ‖y p - u p‖ + ‖u p - z p‖ := norm_add_le _ _
      _ = ‖y p - u p‖ + ‖z p - u p‖ := by rw [norm_sub_rev (u p) (z p)]
      _ ≤ 2 * ‖u (p + 1) - u p‖ + 2 * ‖u (p + 1) - u p‖ := add_le_add hyu hzu
      _ = 4 * ‖u (p + 1) - u p‖ := by ring
  have hzu0 : Tendsto (fun p ↦ ‖u p - z p‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (by simpa using hu_step0.const_mul 2)
    rw [norm_sub_rev]
    calc ‖z p - u p‖ = ‖(z p - u (p + 1)) + (u (p + 1) - u p)‖ := by congr 1; abel
      _ ≤ ‖z p - u (p + 1)‖ + ‖u (p + 1) - u p‖ := norm_add_le _ _
      _ ≤ ‖u p - u (p + 1)‖ + ‖u (p + 1) - u p‖ := add_le_add (hzu1 p) le_rfl
      _ = 2 * ‖u (p + 1) - u p‖ := by rw [norm_sub_rev (u p) (u (p + 1)), two_mul]
  have hz_tend : Tendsto z atTop (𝓝 uStar) := by
    have hz_diff : Tendsto (fun p ↦ z p - u p) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_sub_rev] using hzu0
    simpa only [sub_add_cancel, zero_add] using hz_diff.add hu_tend
  have hz_weak : Tendsto (fun p ↦ toWeakSpace ℝ H₁ (z p)) atTop (𝓝 (toWeakSpace ℝ H₁ uStar)) :=
    ((toWeakSpaceCLM ℝ H₁).continuous.tendsto uStar).comp hz_tend
  have hyz0 : Tendsto (fun p ↦ ‖y p - z p‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hyz1 (by simpa using hu_step0.const_mul 4)
  have hFz0 : Tendsto (fun p ↦ ‖F (z p) - z p‖) atTop (𝓝 0) := by
    have hη_pos : 0 < 1 - η := sub_pos.mpr hη
    have hbd : ∀ p, ‖F (z p) - z p‖ ≤ (1 - η)⁻¹ * ‖y p - z p‖ := fun p ↦ by
      have hsub : y p - z p = (1 - α p) • (F (z p) - z p) := by
        change avgSplitStrongYStep F (α p) (z p) - z p = _
        rw [avgSplitStrongYStep_eq_krasnoselskiiAvg, krasnoselskiiAvg_sub_self]
      have h1a : 1 - η ≤ 1 - α p := by linarith [(hα p).2]
      have hnorm : ‖y p - z p‖ = (1 - α p) * ‖F (z p) - z p‖ := by
        rw [hsub, norm_smul, Real.norm_of_nonneg (hη_pos.le.trans h1a)]
      calc ‖F (z p) - z p‖
          = (1 - η)⁻¹ * ((1 - η) * ‖F (z p) - z p‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul]
        _ ≤ (1 - η)⁻¹ * ((1 - α p) * ‖F (z p) - z p‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1a (norm_nonneg _))
              (inv_nonneg.mpr hη_pos.le)
        _ = (1 - η)⁻¹ * ‖y p - z p‖ := by rw [hnorm]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd (by simpa using hyz0.const_mul (1 - η)⁻¹)
  have hzD : ∀ p, z p ∈ D := fun p ↦ convexProjection_mem ⟨u₀, hu₀⟩ hDcl hDconv _
  have huStarF : uStar ∈ fixedPointsOn D F :=
    mem_fixedPointsOn_of_isDemiclosedAtOn_sub_id hF_demi hzD hz_weak hFz0
  have hAu_tend : Tendsto (fun p ↦ A (u p)) atTop (𝓝 (A uStar)) :=
    (A.continuous.tendsto uStar).comp hu_tend
  have hAu_weak : Tendsto (fun p ↦ toWeakSpace ℝ H₂ (A (u p))) atTop
      (𝓝 (toWeakSpace ℝ H₂ (A uStar))) :=
    ((toWeakSpaceCLM ℝ H₂).continuous.tendsto (A uStar)).comp hAu_tend
  have hGb0 : Tendsto (fun p ↦ ‖krasnoselskiiAvg b G (A (u p)) - A (u p)‖) atTop (𝓝 0) := by
    set c : ℝ := lam * (1 - lam * ‖ContinuousLinearMap.adjoint A‖ ^ 2)
    have hc : 0 < c := mul_pos hlam (sub_pos.mpr hlam_lt)
    have hupper : Tendsto (fun p ↦ c⁻¹ * (‖u p - z p‖ * (‖u p - v‖ + ‖z p - v‖))) atTop
        (𝓝 0) := by
      have hbd : Tendsto (fun p ↦ ‖u p - v‖ + ‖z p - v‖) atTop
          (𝓝 (‖uStar - v‖ + ‖uStar - v‖)) :=
        (hu_tend.sub_const v).norm.add (hz_tend.sub_const v).norm
      simpa using (hzu0.mul hbd).const_mul c⁻¹
    have hsq_le : ∀ p, ‖krasnoselskiiAvg b G (A (u p)) - A (u p)‖ ^ 2 ≤
        c⁻¹ * (‖u p - z p‖ * (‖u p - v‖ + ‖z p - v‖)) := fun p ↦ by
      have hzq := norm_avgSplitStrongZSeq_sub_sq_le hDcl hDconv hMaps hF hG ⟨v, hv⟩ hlam.le
        hlam_lt.le hb hα_low hα_lt hu₀ hv p
      have hdiff_sq : ‖u p - v‖ ^ 2 - ‖z p - v‖ ^ 2 ≤
          ‖u p - z p‖ * (‖u p - v‖ + ‖z p - v‖) := by
        have htri : ‖u p - v‖ - ‖z p - v‖ ≤ ‖u p - z p‖ := by
          have h1 : ‖u p - v‖ ≤ ‖u p - z p‖ + ‖z p - v‖ := by
            calc ‖u p - v‖ = ‖(u p - z p) + (z p - v)‖ := by congr 1; abel
              _ ≤ ‖u p - z p‖ + ‖z p - v‖ := norm_add_le _ _
          linarith
        nlinarith [norm_nonneg (u p - v), norm_nonneg (z p - v)]
      rw [le_inv_mul_iff₀ hc]
      linarith
    have hsq0 : Tendsto (fun p ↦ ‖krasnoselskiiAvg b G (A (u p)) - A (u p)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le hupper
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq0
  have hG0 : Tendsto (fun p ↦ ‖G (A (u p)) - A (u p)‖) atTop (𝓝 0) := by
    have hmul := hGb0.const_mul b⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr fun p ↦ ?_
    rw [krasnoselskiiAvg_sub_self, norm_smul, Real.norm_of_nonneg hb.1.le,
      inv_mul_cancel_left₀ hb.1.ne']
  have hAuE : ∀ p, A (u p) ∈ E := fun p ↦ hMaps ((hinv p).2.2.2.1 (hinv p).2.2.2.2)
  have hAuStarG : A uStar ∈ fixedPointsOn E G :=
    mem_fixedPointsOn_of_isDemiclosedAtOn_sub_id hG_demi hAuE hAu_weak hG0
  exact ⟨uStar, ⟨huStarF, hAuStarG⟩, hu_tend, hAu_tend, hAuStarG⟩

/-- Two-constant strong convergence theorem for $A \ne 0$: for an $\alpha_F$-demicontractive map
$F : D \to H_1$ and $\beta$-demicontractive map $G : E \to H_2$ with $A(D) \subseteq E$, $F - I$
demiclosed at $0$ on $D$, $G - I$ demiclosed at $0$ on $E$, $b \in (0, 1 - \beta)$,
$\lambda \in (0, 1 / \|A^\dagger\|^2)$, $\eta < 1$, $\alpha_p \in [\alpha_F, \eta)$ for all $p$,
and $\Gamma \ne \emptyset$, the sequence `avgSplitStrongSeq` converges strongly to $u^* \in \Gamma$
and $(A u_p)$ converges strongly to $A u^* \in E \cap \mathrm{Fix}(G)$. -/
theorem avgSplitStrongSeq_strong_convergence_two_const {D : Set H₁} (hDcl : IsClosed D)
    (hDconv : Convex ℝ D) {E : Set H₂} {A : H₁ →L[ℝ] H₂} (hA : A ≠ 0) (hMaps : Set.MapsTo A D E)
    {αF β : ℝ} {F : H₁ → H₁} {G : H₂ → H₂} (hF : IsDemicontractiveOn D αF F)
    (hG : IsDemicontractiveOn E β G) (hF_demi : IsDemiclosedAtOn D (fun u ↦ F u - u) 0)
    (hG_demi : IsDemiclosedAtOn E (fun w ↦ G w - w) 0)
    (hΓ : (splitCommonFixedPointsOn D E A F G).Nonempty) {lam b η : ℝ}
    (hlam : lam ∈ Set.Ioo 0 (1 / ‖ContinuousLinearMap.adjoint A‖ ^ 2))
    (hb : b ∈ Set.Ioo 0 (1 - β)) (hη : η < 1) {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ico αF η)
    {u₀ : H₁} (hu₀ : u₀ ∈ D) :
    ∃ uStar ∈ splitCommonFixedPointsOn D E A F G,
      Tendsto (avgSplitStrongSeq D A F G lam b α u₀) atTop (𝓝 uStar) ∧
        Tendsto (fun p ↦ A (avgSplitStrongSeq D A F G lam b α u₀ p)) atTop (𝓝 (A uStar)) ∧
        A uStar ∈ fixedPointsOn E G := by
  have hadj_pos : 0 < ‖ContinuousLinearMap.adjoint A‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map]
    exact sq_pos_of_pos (norm_pos_iff.mpr hA)
  have hlam_lt : lam * ‖ContinuousLinearMap.adjoint A‖ ^ 2 < 1 := (lt_div_iff₀ hadj_pos).mp hlam.2
  exact avgSplitStrongSeq_strong_convergence_general hDcl hDconv hMaps hF hG hF_demi hG_demi hΓ
    hlam.1 hlam_lt ⟨hb.1, hb.2.le⟩ hη hα hu₀

/-- Single-constant strong convergence theorem for general $A$ (including $A = 0$): specialization
of `avgSplitStrongSeq_strong_convergence_general` with $\alpha_F = \beta$. -/
theorem avgSplitStrongSeq_strong_convergence {D : Set H₁} (hDcl : IsClosed D)
    (hDconv : Convex ℝ D) {E : Set H₂} {A : H₁ →L[ℝ] H₂} (hMaps : Set.MapsTo A D E) {β : ℝ}
    {F : H₁ → H₁} {G : H₂ → H₂} (hF : IsDemicontractiveOn D β F) (hG : IsDemicontractiveOn E β G)
    (hF_demi : IsDemiclosedAtOn D (fun u ↦ F u - u) 0)
    (hG_demi : IsDemiclosedAtOn E (fun w ↦ G w - w) 0)
    (hΓ : (splitCommonFixedPointsOn D E A F G).Nonempty) {lam b η : ℝ} (hlam : 0 < lam)
    (hlam_lt : lam * ‖ContinuousLinearMap.adjoint A‖ ^ 2 < 1) (hb : b ∈ Set.Ioo 0 (1 - β))
    (hη : η < 1) {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ico β η) {u₀ : H₁} (hu₀ : u₀ ∈ D) :
    ∃ uStar ∈ splitCommonFixedPointsOn D E A F G,
      Tendsto (avgSplitStrongSeq D A F G lam b α u₀) atTop (𝓝 uStar) ∧
        Tendsto (fun p ↦ A (avgSplitStrongSeq D A F G lam b α u₀ p)) atTop (𝓝 (A uStar)) ∧
        A uStar ∈ fixedPointsOn E G :=
  avgSplitStrongSeq_strong_convergence_general hDcl hDconv hMaps hF hG hF_demi hG_demi hΓ hlam
    hlam_lt ⟨hb.1, hb.2.le⟩ hη hα hu₀

/-- Single-constant strong convergence theorem for $A \ne 0$ with the step-size hypothesis written
as $\lambda \in (0, 1 / \|A^\dagger\|^2)$. -/
theorem avgSplitStrongSeq_strong_convergence_of_ne_zero {D : Set H₁} (hDcl : IsClosed D)
    (hDconv : Convex ℝ D) {E : Set H₂} {A : H₁ →L[ℝ] H₂} (hA : A ≠ 0) (hMaps : Set.MapsTo A D E)
    {β : ℝ} {F : H₁ → H₁} {G : H₂ → H₂} (hF : IsDemicontractiveOn D β F)
    (hG : IsDemicontractiveOn E β G) (hF_demi : IsDemiclosedAtOn D (fun u ↦ F u - u) 0)
    (hG_demi : IsDemiclosedAtOn E (fun w ↦ G w - w) 0)
    (hΓ : (splitCommonFixedPointsOn D E A F G).Nonempty) {lam b η : ℝ}
    (hlam : lam ∈ Set.Ioo 0 (1 / ‖ContinuousLinearMap.adjoint A‖ ^ 2))
    (hb : b ∈ Set.Ioo 0 (1 - β)) (hη : η < 1) {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ico β η)
    {u₀ : H₁} (hu₀ : u₀ ∈ D) :
    ∃ uStar ∈ splitCommonFixedPointsOn D E A F G,
      Tendsto (avgSplitStrongSeq D A F G lam b α u₀) atTop (𝓝 uStar) ∧
        Tendsto (fun p ↦ A (avgSplitStrongSeq D A F G lam b α u₀ p)) atTop (𝓝 (A uStar)) ∧
        A uStar ∈ fixedPointsOn E G :=
  avgSplitStrongSeq_strong_convergence_two_const hDcl hDconv hA hMaps hF hG hF_demi hG_demi hΓ hlam
    hb hη hα hu₀

/-- Strong convergence theorem for finite families of $\beta$-demicontractive mappings and general
$A$: given finite families $(F_i)_{i \in \mathrm{Fin}\,n}$ on $D$ and
$(G_j)_{j \in \mathrm{Fin}\,k}$ on $H_2$ with $\bigcap_i (D \cap \mathrm{Fix}(F_i)) \ne \emptyset$,
$\bigcap_j \mathrm{Fix}(G_j) \ne \emptyset$, demiclosed differences $F_i - I$ and $G_j - I$ at $0$,
weights $a_i, b_j \in (0, 1 - \beta)$, $c_i, d_j > 0$ summing to $1$, $\vartheta_i, \varphi_j \in
(0, 1)$, $\lambda > 0$ with $\lambda \|A^\dagger\|^2 < 1$, $\eta \in (0, 1)$,
$\alpha_p \in (0, \eta)$, and nonempty family split common fixed-point locus $\Omega$,
`familySplitStrongSeq` converges strongly to some $u^* \in \Omega$. -/
theorem familySplitStrongSeq_strong_convergence {n k : ℕ} {D : Set H₁} (hDcl : IsClosed D)
    (hDconv : Convex ℝ D) (A : H₁ →L[ℝ] H₂) {β : ℝ} {F : Fin n → H₁ → H₁} {G : Fin k → H₂ → H₂}
    (hF : ∀ i, IsDemicontractiveOn D β (F i)) (hG : ∀ j, IsDemicontractiveOn Set.univ β (G j))
    (hFixF : (⋂ i, fixedPointsOn D (F i)).Nonempty)
    (hFixG : (⋂ j, Function.fixedPoints (G j)).Nonempty)
    (hF_demi : ∀ i, IsDemiclosedAtOn D (fun u ↦ F i u - u) 0)
    (hG_demi : ∀ j, IsDemiclosedAtOn Set.univ (fun w ↦ G j w - w) 0)
    (hΩ : (familySplitCommonFixedPointsOn D Set.univ A F G).Nonempty)
    {c ϑ a : Fin n → ℝ} {d φ b : Fin k → ℝ}
    (hc_pos : ∀ i, 0 < c i) (hc_sum : ∑ i, c i = 1) (hϑ : ∀ i, ϑ i ∈ Set.Ioo (0 : ℝ) 1)
    (ha : ∀ i, a i ∈ Set.Ioo 0 (1 - β))
    (hd_pos : ∀ j, 0 < d j) (hd_sum : ∑ j, d j = 1) (hφ : ∀ j, φ j ∈ Set.Ioo (0 : ℝ) 1)
    (hb : ∀ j, b j ∈ Set.Ioo 0 (1 - β))
    {lam η : ℝ} (hlam : 0 < lam) (hlam_lt : lam * ‖ContinuousLinearMap.adjoint A‖ ^ 2 < 1)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ioo 0 η)
    {u₀ : H₁} (hu₀ : u₀ ∈ D) :
    ∃ uStar ∈ familySplitCommonFixedPointsOn D Set.univ A F G,
      Tendsto (familySplitStrongSeq D A c ϑ a F d φ b G lam α u₀) atTop (𝓝 uStar) := by
  have hn_ne : Nonempty (Fin n) := by by_contra! h; simp at hc_sum
  have hk_ne : Nonempty (Fin k) := by by_contra! h; simp at hd_sum
  set Fhat : Fin n → H₁ → H₁ := fun i ↦ krasnoselskiiAvg (a i) (F i)
  set Ghat : Fin k → H₂ → H₂ := fun j ↦ krasnoselskiiAvg (b j) (G j)
  set T₁ : H₁ → H₁ := convexCombKrasnoselskiiAvg c ϑ Fhat
  set T₂ : H₂ → H₂ := convexCombKrasnoselskiiAvg d φ Ghat
  have hFhat_qne : ∀ i, IsQuasiNonexpansiveOn D (Fhat i) := fun i ↦
    isQuasiNonexpansiveOn_krasnoselskiiAvg_of_lt (hF i) (ha i)
  have hGhat_qne : ∀ j, IsQuasiNonexpansiveOn Set.univ (Ghat j) := fun j ↦
    isQuasiNonexpansiveOn_krasnoselskiiAvg_of_lt (hG j) (hb j)
  have hFhat_fix : (⋂ i, fixedPointsOn D (Fhat i)).Nonempty := by
    simpa only [Fhat, fun i ↦ fixedPointsOn_krasnoselskiiAvg (ha i).1.ne' D (F i)] using hFixF
  have hGhat_fix : (⋂ j, fixedPointsOn Set.univ (Ghat j)).Nonempty := by
    have hsub : (⋂ j, fixedPointsOn Set.univ (Ghat j)) = ⋂ j, Function.fixedPoints (G j) := by
      refine Set.iInter_congr fun j ↦ ?_
      rw [fixedPointsOn_univ, fixedPoints_krasnoselskiiAvg (hb j).1.ne']
    simpa only [hsub] using hFixG
  have hT₁_prop := convexCombKrasnoselskiiAvg_properties hFhat_qne hFhat_fix hc_pos hc_sum hϑ
  have hT₂_prop := convexCombKrasnoselskiiAvg_properties hGhat_qne hGhat_fix hd_pos hd_sum hφ
  have hT₁_demi : IsDemiclosedAtOn D (fun u ↦ T₁ u - u) 0 :=
    isDemiclosedAtOn_convexComb_sub_id_of_isQuasiNonexpansiveOn hFhat_qne hFhat_fix
      (fun i ↦ (isDemiclosedAtOn_krasnoselskiiAvg_sub_id_iff (ha i).1.ne').mpr (hF_demi i))
      hc_pos hc_sum hϑ
  have hT₂_demi : IsDemiclosedAtOn Set.univ (fun w ↦ T₂ w - w) 0 :=
    isDemiclosedAtOn_convexComb_sub_id_of_isQuasiNonexpansiveOn hGhat_qne hGhat_fix
      (fun j ↦ (isDemiclosedAtOn_krasnoselskiiAvg_sub_id_iff (hb j).1.ne').mpr (hG_demi j))
      hd_pos hd_sum hφ
  have hFixT₁ : fixedPointsOn D T₁ = ⋂ i, fixedPointsOn D (F i) := by
    rw [hT₁_prop.2.1]
    exact Set.iInter_congr fun i ↦ fixedPointsOn_krasnoselskiiAvg (ha i).1.ne' D (F i)
  have hFixT₂ : fixedPointsOn Set.univ T₂ = ⋂ j, fixedPointsOn Set.univ (G j) := by
    rw [hT₂_prop.2.1]
    exact Set.iInter_congr fun j ↦ fixedPointsOn_krasnoselskiiAvg (hb j).1.ne' Set.univ (G j)
  have hΓeq : splitCommonFixedPointsOn D Set.univ A T₁ T₂ =
      familySplitCommonFixedPointsOn D Set.univ A F G := by
    ext u
    simp only [mem_splitCommonFixedPointsOn_iff, mem_familySplitCommonFixedPointsOn_iff,
      hFixT₁, hFixT₂]
  have hΓne : (splitCommonFixedPointsOn D Set.univ A T₁ T₂).Nonempty := by rwa [hΓeq]
  obtain ⟨uStar, huStar, hu_tend, _, _⟩ :=
    avgSplitStrongSeq_strong_convergence_general hDcl hDconv (Set.mapsTo_univ A D)
      hT₁_prop.1.isDemicontractiveOn_zero hT₂_prop.1.isDemicontractiveOn_zero
      hT₁_demi hT₂_demi hΓne hlam hlam_lt ⟨zero_lt_one, by norm_num⟩ hη.2
      (fun p ↦ Set.Ioo_subset_Ico_self (hα p)) hu₀
  rw [hΓeq] at huStar
  exact ⟨uStar, huStar, hu_tend⟩

/-- Finite-family strong convergence theorem for $A \ne 0$ with
$\lambda \in (0, 1 / \|A^\dagger\|^2)$. -/
theorem familySplitStrongSeq_strong_convergence_of_ne_zero {n k : ℕ} {D : Set H₁}
    (hDcl : IsClosed D) (hDconv : Convex ℝ D) {A : H₁ →L[ℝ] H₂} (hA : A ≠ 0) {β : ℝ}
    {F : Fin n → H₁ → H₁} {G : Fin k → H₂ → H₂} (hF : ∀ i, IsDemicontractiveOn D β (F i))
    (hG : ∀ j, IsDemicontractiveOn Set.univ β (G j))
    (hFixF : (⋂ i, fixedPointsOn D (F i)).Nonempty)
    (hFixG : (⋂ j, Function.fixedPoints (G j)).Nonempty)
    (hF_demi : ∀ i, IsDemiclosedAtOn D (fun u ↦ F i u - u) 0)
    (hG_demi : ∀ j, IsDemiclosedAtOn Set.univ (fun w ↦ G j w - w) 0)
    (hΩ : (familySplitCommonFixedPointsOn D Set.univ A F G).Nonempty)
    {c ϑ a : Fin n → ℝ} {d φ b : Fin k → ℝ}
    (hc_pos : ∀ i, 0 < c i) (hc_sum : ∑ i, c i = 1) (hϑ : ∀ i, ϑ i ∈ Set.Ioo (0 : ℝ) 1)
    (ha : ∀ i, a i ∈ Set.Ioo 0 (1 - β))
    (hd_pos : ∀ j, 0 < d j) (hd_sum : ∑ j, d j = 1) (hφ : ∀ j, φ j ∈ Set.Ioo (0 : ℝ) 1)
    (hb : ∀ j, b j ∈ Set.Ioo 0 (1 - β))
    {lam η : ℝ} (hlam : lam ∈ Set.Ioo 0 (1 / ‖ContinuousLinearMap.adjoint A‖ ^ 2))
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ioo 0 η)
    {u₀ : H₁} (hu₀ : u₀ ∈ D) :
    ∃ uStar ∈ familySplitCommonFixedPointsOn D Set.univ A F G,
      Tendsto (familySplitStrongSeq D A c ϑ a F d φ b G lam α u₀) atTop (𝓝 uStar) := by
  have hadj_pos : 0 < ‖ContinuousLinearMap.adjoint A‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map]
    exact sq_pos_of_pos (norm_pos_iff.mpr hA)
  have hlam_lt : lam * ‖ContinuousLinearMap.adjoint A‖ ^ 2 < 1 := (lt_div_iff₀ hadj_pos).mp hlam.2
  exact familySplitStrongSeq_strong_convergence hDcl hDconv A hF hG hFixF hFixG hF_demi hG_demi
    hΩ hc_pos hc_sum hϑ ha hd_pos hd_sum hφ hb hlam.1 hlam_lt hη hα hu₀

/-- Common fixed-point strong convergence theorem: in a real Hilbert space $H$, for a nonempty
closed convex subset $D \subseteq H$, $\beta$-demicontractive operators $F : D \to H$ and
$G : H \to H$ with $F - I$ demiclosed at $0$ on $D$, $G - I$ demiclosed at $0$ on $H$,
$(D \cap \mathrm{Fix}(F)) \cap \mathrm{Fix}(G) \ne \emptyset$, $a \in (0, 1 - \beta)$,
$\lambda \in (0, 1)$, $\eta < 1$, $\alpha_p \in [\beta, \eta)$, and $u_0 \in D$, the
averaged iteration `commonFixedPtStrongSeq` converges strongly to some
$u^* \in (D \cap \mathrm{Fix}(F)) \cap \mathrm{Fix}(G)$. -/
theorem commonFixedPtStrongSeq_strong_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D : Set H} (hDcl : IsClosed D)
    (hDconv : Convex ℝ D) {β : ℝ} {F G : H → H} (hF : IsDemicontractiveOn D β F)
    (hG : IsDemicontractiveOn Set.univ β G) (hF_demi : IsDemiclosedAtOn D (fun u ↦ F u - u) 0)
    (hG_demi : IsDemiclosedAtOn Set.univ (fun w ↦ G w - w) 0)
    (hFix : (fixedPointsOn D F ∩ Function.fixedPoints G).Nonempty)
    {lam a η : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (ha : a ∈ Set.Ioo 0 (1 - β))
    (hη : η < 1) {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ico β η) {u₀ : H} (hu₀ : u₀ ∈ D) :
    ∃ uStar ∈ fixedPointsOn D F ∩ Function.fixedPoints G,
      Tendsto (commonFixedPtStrongSeq D F G lam a α u₀) atTop (𝓝 uStar) := by
  have hΓeq : splitCommonFixedPointsOn D Set.univ (ContinuousLinearMap.id ℝ H) F G =
      fixedPointsOn D F ∩ Function.fixedPoints G := by
    ext u
    simp [mem_splitCommonFixedPointsOn_iff, fixedPointsOn_univ]
  have hΓne : (splitCommonFixedPointsOn D Set.univ (ContinuousLinearMap.id ℝ H) F G).Nonempty := by
    rwa [hΓeq]
  have hadj_le : ‖ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ H)‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint_id]
    exact ContinuousLinearMap.norm_id_le
  have hlam_lt : lam * ‖ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ H)‖ ^ 2 < 1 := by
    have hsq : ‖ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ H)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ H))]
    nlinarith [hlam.1, hlam.2]
  obtain ⟨uStar, huStar, hu_tend, _, _⟩ :=
    avgSplitStrongSeq_strong_convergence hDcl hDconv (Set.mapsTo_univ _ D) hF hG hF_demi hG_demi
      hΓne hlam.1 hlam_lt ha hη hα hu₀
  rw [hΓeq] at huStar
  exact ⟨uStar, huStar, hu_tend⟩

end ConvergenceProofs

end Papers.arxiv_2406_15366
