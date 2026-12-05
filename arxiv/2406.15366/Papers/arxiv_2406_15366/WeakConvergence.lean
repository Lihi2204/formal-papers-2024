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

public import Papers.arxiv_2406_15366.Preliminaries
public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Convergence of Averaged Split Common Fixed-Point Algorithms

This module formalizes Section 1 (Moudafi's iteration) and the first half of Section 3 (Fejér
monotonicity, the averaged split common fixed-point iteration, weak convergence, statement
discrepancies, and an infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ witness) of Vasile
Berinde and Khairul Saleh, *"New averaged type algorithms for solving split common fixed-point
problem for demicontractive mappings"*, `arXiv:2406.15366v1`, under standard Lean axioms:

- **Norm characterization of Fejér monotonicity**: bridges `Metric.IsFejerMonotone` directly to
  $\|u_{p+1} - v\| \le \|u_p - v\|$ for all $v \in \Gamma$ and $p \in \mathbb{N}$
  (`isFejerMonotone_iff_forall_norm_sub_le`).
- **Spectral radius of $A^\dagger \circ_L A$ and step-size bounds**: defines
  `normalSpectralRadius A` as `(spectralRadius ℝ (ContinuousLinearMap.adjoint A ∘L A)).toReal`,
  proves `normalSpectralRadius_eq_norm_sq` ($\lambda = \|A\|^2$), bounds $\|A^\dagger w\|^2 \le
  \lambda \|w\|^2$, and relates $\gamma \in (0, 1 / (\lambda \mu))$ to $0 < \gamma \wedge
  \lambda \gamma \mu < 1$ when $A \ne 0$ and $\mu > 0$ (`gamma_mem_Ioo_iff_mul_lt_one`).
- **Averaged split iteration and Moudafi's quasi-nonexpansive weak convergence**: defines
  `avgSplitWeakAux`, `avgSplitWeakStep`, `avgSplitWeakSeq`, `avgSplitWeakYSeq`, and
  `moudafiSplitSeq`, proving one-step squared-norm descent, Fejér monotonicity, asymptotic
  regularity, and weak convergence (`moudafi_split_weak_convergence`,
  `avgSplitWeakSeq_weak_convergence`, `avgSplitWeakSeq_weak_convergence_of_ne_zero`,
  `avgSplitWeakSeq_weak_convergence_of_bdd_below_above`).
- **Statement-discrepancy counterexamples and $\ell^2(\mathbb{N}, \mathbb{R})$ witness**: proves
  `counterexample_thm3_1_empty_gamma`, `counterexample_thm3_1_alpha_exceeds_one_sub_beta`, and
  `lp_two_avgSplitWeakSeq_witness`.

## Main declarations

- `isFejerMonotone_iff_forall_norm_sub_le`
- `normalSpectralRadius`, `normalSpectralRadius_def`, `normalSpectralRadius_eq_norm_sq`,
  `normalSpectralRadius_zero`, `normalSpectralRadius_nonneg`, `normalSpectralRadius_pos_iff`,
  `norm_adjoint_apply_sq_le_normalSpectralRadius`, `gamma_mem_Ioo_iff_mul_lt_one`
- `avgSplitWeakAux`, `avgSplitWeakStep`, `avgSplitWeakSeq`, `avgSplitWeakYSeq`, `moudafiSplitSeq`
- `norm_avgSplitWeakSeq_succ_sub_sq_le`, `isFejerMonotone_avgSplitWeakSeq`,
  `tendsto_avgSplitWeakSeq_residuals_zero`, `moudafi_split_weak_convergence`,
  `avgSplitWeakSeq_weak_convergence`, `avgSplitWeakSeq_weak_convergence_exists`,
  `avgSplitWeakSeq_weak_convergence_of_ne_zero`,
  `avgSplitWeakSeq_weak_convergence_of_bdd_below_above`
- `counterexample_thm3_1_empty_gamma`, `counterexample_thm3_1_alpha_exceeds_one_sub_beta`,
  `lp_two_avgSplitWeakSeq_witness`

## Source correspondence

Anchored to `main.tex` (`arXiv:2406.15366v1`, lines 113--123 and
189--292):
- `\label{eq-1}` (Moudafi's iteration, lines 113--123): `moudafiSplitSeq`, `moudafiSplitSeq_def`,
  `moudafi_split_weak_convergence`, `moudafi_split_weak_convergence_exists`.
- Definition 3.1 (Fejér monotonicity, lines 194--199): `Metric.IsFejerMonotone`,
  `isFejerMonotone_iff_forall_norm_sub_le`.
- `\label{Alg1}` (Algorithm (3.1), lines 206--212): `avgSplitWeakAux`,
  `avgSplitWeakAux_eq_krasnoselskiiAvg`, `avgSplitWeakStep`, `avgSplitWeakStep_eq_krasnoselskiiAvg`,
  `avgSplitWeakSeq`, `avgSplitWeakYSeq`.
- `\label{MT1}`, `\label{EqN}`, `\label{Eqeq}`, `\label{Eqeq2}` (Theorem 3.1, lines 201--291):
  `norm_avgSplitWeakSeq_succ_sub_sq_le`, `isFejerMonotone_avgSplitWeakSeq`,
  `tendsto_avgSplitWeakSeq_residuals_zero`, `avgSplitWeakSeq_weak_convergence`,
  `avgSplitWeakSeq_weak_convergence_exists`, `avgSplitWeakSeq_weak_convergence_of_ne_zero`,
  `avgSplitWeakSeq_weak_convergence_of_bdd_below_above`, and `lp_two_avgSplitWeakSeq_witness`.
-/

@[expose] public section

open Bornology Filter Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology lp

namespace Papers.arxiv_2406_15366

/-! ### Norm Characterization of Fejér Monotonicity -/

section FejerMonotoneNorm

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Norm characterization of `Metric.IsFejerMonotone` on a seminormed group: $u$ is Fejér monotone
with respect to $\Gamma \subseteq E$ iff $\|u_{p+1} - v\| \le \|u_p - v\|$ for all $v \in \Gamma$
and $p \in \mathbb{N}$. -/
theorem isFejerMonotone_iff_forall_norm_sub_le {Γ : Set E} {u : ℕ → E} :
    Metric.IsFejerMonotone Γ u ↔ ∀ v ∈ Γ, ∀ p : ℕ, ‖u (p + 1) - v‖ ≤ ‖u p - v‖ := by
  simp only [Metric.isFejerMonotone_iff, dist_eq_norm]

end FejerMonotoneNorm

/-! ### Spectral Radius of $A^\dagger \circ_L A$ and Step-Size Conditions -/

section NormalSpectralRadius

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Real spectral radius $\lambda$ of $A^\dagger \circ_L A$ for $A : H_1 \toL[\mathbb{R}] H_2$. -/
noncomputable def normalSpectralRadius (A : H₁ →L[ℝ] H₂) : ℝ :=
  (spectralRadius ℝ (ContinuousLinearMap.adjoint A ∘L A)).toReal

/-- Definitional equality for `normalSpectralRadius`. -/
theorem normalSpectralRadius_def (A : H₁ →L[ℝ] H₂) :
    normalSpectralRadius A = (spectralRadius ℝ (ContinuousLinearMap.adjoint A ∘L A)).toReal := rfl

/-- The spectral radius of $A^\dagger \circ_L A$ equals the squared operator norm $\|A\|^2$. -/
@[simp]
theorem normalSpectralRadius_eq_norm_sq (A : H₁ →L[ℝ] H₂) :
    normalSpectralRadius A = ‖A‖ ^ 2 := by
  have hsa : IsSelfAdjoint (ContinuousLinearMap.adjoint A ∘L A) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  rw [normalSpectralRadius_def, ContinuousLinearMap.spectralRadius_eq_nnNorm _ hsa,
    ENNReal.coe_toReal, coe_nnNorm, ContinuousLinearMap.norm_adjoint_comp_self, sq]

/-- The spectral radius of the zero operator's normal product $0^\dagger \circ_L 0$ is $0$. -/
theorem normalSpectralRadius_zero : normalSpectralRadius (0 : H₁ →L[ℝ] H₂) = 0 := by simp

/-- Nonnegativity of `normalSpectralRadius`. -/
theorem normalSpectralRadius_nonneg (A : H₁ →L[ℝ] H₂) : 0 ≤ normalSpectralRadius A := by
  rw [normalSpectralRadius_eq_norm_sq]; exact sq_nonneg ‖A‖

/-- `normalSpectralRadius A` is strictly positive if and only if $A \ne 0$. -/
theorem normalSpectralRadius_pos_iff {A : H₁ →L[ℝ] H₂} :
    0 < normalSpectralRadius A ↔ A ≠ 0 := by
  rw [normalSpectralRadius_eq_norm_sq, sq_pos_iff, norm_ne_zero_iff]

/-- Squared-norm bound $\|A^\dagger w\|^2 \le \lambda \|w\|^2$ via `normalSpectralRadius`. -/
theorem norm_adjoint_apply_sq_le_normalSpectralRadius (A : H₁ →L[ℝ] H₂) (w : H₂) :
    ‖ContinuousLinearMap.adjoint A w‖ ^ 2 ≤ normalSpectralRadius A * ‖w‖ ^ 2 := by
  rw [normalSpectralRadius_eq_norm_sq, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa only [LinearIsometryEquiv.norm_map] using
    ContinuousLinearMap.le_opNorm (ContinuousLinearMap.adjoint A) w

/-- Inner-product bound $\langle w, A (A^\dagger w) \rangle \le \lambda \|w\|^2$. -/
theorem inner_apply_adjoint_le_normalSpectralRadius (A : H₁ →L[ℝ] H₂) (w : H₂) :
    ⟪w, A (ContinuousLinearMap.adjoint A w)⟫_ℝ ≤ normalSpectralRadius A * ‖w‖ ^ 2 := by
  rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  exact norm_adjoint_apply_sq_le_normalSpectralRadius A w

/-- When $A \ne 0$ and $\mu > 0$, $\gamma \in (0, 1 / (\lambda \mu))$ iff $\gamma > 0$ and
$\lambda \gamma \mu < 1$. -/
theorem gamma_mem_Ioo_iff_mul_lt_one {A : H₁ →L[ℝ] H₂} (hA : A ≠ 0) {μ γ : ℝ} (hμ : 0 < μ) :
    γ ∈ Set.Ioo 0 (1 / (normalSpectralRadius A * μ)) ↔
      0 < γ ∧ normalSpectralRadius A * γ * μ < 1 := by
  have hprod : 0 < normalSpectralRadius A * μ := mul_pos (normalSpectralRadius_pos_iff.mpr hA) hμ
  rw [Set.mem_Ioo, lt_div_iff₀ hprod]
  exact and_congr_right fun _ ↦ by rw [show γ * (normalSpectralRadius A * μ) =
    normalSpectralRadius A * γ * μ by ring]

end NormalSpectralRadius

/-! ### Averaged Split Common Fixed-Point Iteration and Moudafi's Specialization -/

section IterationDefs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Auxiliary inner point $y = u + (\gamma \mu) A^\dagger (b (G(A u) - A u))$ of the averaged split
common fixed-point iteration. -/
noncomputable def avgSplitWeakAux (A : H₁ →L[ℝ] H₂) (G : H₂ → H₂) (γ μ b : ℝ) (u : H₁) : H₁ :=
  u + (γ * μ) • ContinuousLinearMap.adjoint A (b • (G (A u) - A u))

/-- Definitional equality for `avgSplitWeakAux`. -/
theorem avgSplitWeakAux_def (A : H₁ →L[ℝ] H₂) (G : H₂ → H₂) (γ μ b : ℝ) :
    avgSplitWeakAux A G γ μ b =
      fun u ↦ u + (γ * μ) • ContinuousLinearMap.adjoint A (b • (G (A u) - A u)) := rfl

@[simp, grind =]
theorem avgSplitWeakAux_apply (A : H₁ →L[ℝ] H₂) (G : H₂ → H₂) (γ μ b : ℝ) (u : H₁) :
    avgSplitWeakAux A G γ μ b u =
      u + (γ * μ) • ContinuousLinearMap.adjoint A (b • (G (A u) - A u)) := rfl

/-- Reformulation of `avgSplitWeakAux` via $G_b = (1 - b) I + b G$. -/
theorem avgSplitWeakAux_eq_krasnoselskiiAvg (A : H₁ →L[ℝ] H₂) (G : H₂ → H₂) (γ μ b : ℝ) (u : H₁) :
    avgSplitWeakAux A G γ μ b u =
      u + (γ * μ) • ContinuousLinearMap.adjoint A (krasnoselskiiAvg b G (A u) - A u) := by
  rw [avgSplitWeakAux_apply, krasnoselskiiAvg_sub_self]

/-- Single step $(1 - \alpha) y + \alpha F(y)$ of the averaged split common fixed-point
iteration. -/
noncomputable def avgSplitWeakStep (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (γ μ b α : ℝ) (u : H₁) : H₁ :=
  (1 - α) • avgSplitWeakAux A G γ μ b u + α • F (avgSplitWeakAux A G γ μ b u)

/-- Definitional equality for `avgSplitWeakStep`. -/
theorem avgSplitWeakStep_def (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂) (γ μ b α : ℝ) :
    avgSplitWeakStep A F G γ μ b α = fun u ↦
      (1 - α) • avgSplitWeakAux A G γ μ b u + α • F (avgSplitWeakAux A G γ μ b u) := rfl

@[simp, grind =]
theorem avgSplitWeakStep_apply (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (γ μ b α : ℝ) (u : H₁) :
    avgSplitWeakStep A F G γ μ b α u =
      (1 - α) • avgSplitWeakAux A G γ μ b u + α • F (avgSplitWeakAux A G γ μ b u) := rfl

/-- Multiplicative reparametrization $(1 - t) y + t F_a(y) = (1 - a t) y + (a t) F(y)$ for
`avgSplitWeakStep`. -/
theorem avgSplitWeakStep_eq_krasnoselskiiAvg (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (γ μ b a t : ℝ) (u : H₁) :
    avgSplitWeakStep A (krasnoselskiiAvg a F) G γ μ b t u =
      avgSplitWeakStep A F G γ μ b (a * t) u := by
  change krasnoselskiiAvg t (krasnoselskiiAvg a F) (avgSplitWeakAux A G γ μ b u) =
    krasnoselskiiAvg (a * t) F (avgSplitWeakAux A G γ μ b u)
  rw [krasnoselskiiAvg_krasnoselskiiAvg, mul_comm t a]

/-- Recursive sequence $(u_p)_{p \in \mathbb{N}}$ generated by the averaged split common fixed-point
algorithm from initial state $u_0 \in H_1$. -/
noncomputable def avgSplitWeakSeq (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (γ μ b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) : ℕ → H₁
  | 0 => u₀
  | p + 1 => avgSplitWeakStep A F G γ μ b (α p) (avgSplitWeakSeq A F G γ μ b α u₀ p)

/-- Definitional recursion characterization for `avgSplitWeakSeq`. -/
theorem avgSplitWeakSeq_def (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (γ μ b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    avgSplitWeakSeq A F G γ μ b α u₀ 0 = u₀ ∧
      ∀ p : ℕ, avgSplitWeakSeq A F G γ μ b α u₀ (p + 1) =
        avgSplitWeakStep A F G γ μ b (α p) (avgSplitWeakSeq A F G γ μ b α u₀ p) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem avgSplitWeakSeq_zero (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (γ μ b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    avgSplitWeakSeq A F G γ μ b α u₀ 0 = u₀ := rfl

@[simp, grind =]
theorem avgSplitWeakSeq_succ (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (γ μ b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) :
    avgSplitWeakSeq A F G γ μ b α u₀ (p + 1) =
      avgSplitWeakStep A F G γ μ b (α p) (avgSplitWeakSeq A F G γ μ b α u₀ p) := rfl

/-- Auxiliary sequence $y_p = u_p + (\gamma \mu) A^\dagger (b (G(A u_p) - A u_p))$ accompanying
`avgSplitWeakSeq`. -/
noncomputable def avgSplitWeakYSeq (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (γ μ b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) : H₁ :=
  avgSplitWeakAux A G γ μ b (avgSplitWeakSeq A F G γ μ b α u₀ p)

/-- Definitional equality for `avgSplitWeakYSeq`. -/
theorem avgSplitWeakYSeq_def (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (γ μ b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    avgSplitWeakYSeq A F G γ μ b α u₀ =
      fun p ↦ avgSplitWeakAux A G γ μ b (avgSplitWeakSeq A F G γ μ b α u₀ p) := rfl

@[simp, grind =]
theorem avgSplitWeakYSeq_apply (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (γ μ b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) :
    avgSplitWeakYSeq A F G γ μ b α u₀ p =
      avgSplitWeakAux A G γ μ b (avgSplitWeakSeq A F G γ μ b α u₀ p) := rfl

/-- Moudafi's unaveraged split common fixed-point sequence ($b = 1$ specialization of
`avgSplitWeakSeq`). -/
noncomputable def moudafiSplitSeq (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (γ μ : ℝ) (α : ℕ → ℝ) (u₀ : H₁) : ℕ → H₁ :=
  avgSplitWeakSeq A F G γ μ 1 α u₀

/-- Definitional equality for `moudafiSplitSeq`. -/
theorem moudafiSplitSeq_def (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (γ μ : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    moudafiSplitSeq A F G γ μ α u₀ = avgSplitWeakSeq A F G γ μ 1 α u₀ := rfl

@[simp]
theorem moudafiSplitSeq_zero (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (γ μ : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    moudafiSplitSeq A F G γ μ α u₀ 0 = u₀ := rfl

@[simp]
theorem moudafiSplitSeq_succ (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    (γ μ : ℝ) (α : ℕ → ℝ) (u₀ : H₁) (p : ℕ) :
    moudafiSplitSeq A F G γ μ α u₀ (p + 1) =
      avgSplitWeakStep A F G γ μ 1 (α p) (moudafiSplitSeq A F G γ μ α u₀ p) := rfl

/-- Equivalence between `avgSplitWeakSeq` with parameter $b$ and `moudafiSplitSeq` applied to
$G_b = (1 - b) I + b G$. -/
theorem avgSplitWeakSeq_eq_moudafiSplitSeq_krasnoselskiiAvg (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁)
    (G : H₂ → H₂) (γ μ b : ℝ) (α : ℕ → ℝ) (u₀ : H₁) :
    avgSplitWeakSeq A F G γ μ b α u₀ = moudafiSplitSeq A F (krasnoselskiiAvg b G) γ μ α u₀ := by
  ext p; induction p with
  | zero => rfl
  | succ p ih =>
      simp only [moudafiSplitSeq_succ, avgSplitWeakSeq_succ, ← ih, avgSplitWeakStep_apply]
      rw [avgSplitWeakAux_eq_krasnoselskiiAvg, avgSplitWeakAux_apply, one_smul]

end IterationDefs

/-! ### Descent Estimates, Asymptotic Regularity, and Weak Convergence -/

section WeakConvergence

private lemma tendsto_toWeakSpace_clm {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L : E₁ →L[ℝ] E₂) {u : ℕ → E₁} {x : E₁}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E₁ (u n)) atTop (𝓝 (toWeakSpace ℝ E₁ x))) :
    Tendsto (fun n ↦ toWeakSpace ℝ E₂ (L (u n))) atTop (𝓝 (toWeakSpace ℝ E₂ (L x))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  exact fun f ↦ hu (f.comp L)

private lemma tendsto_toWeakSpace_add_of_norm_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u d : ℕ → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hd : Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n + d n)) atTop (𝓝 (toWeakSpace ℝ E x)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  intro f
  have hfd : Tendsto (fun n ↦ f (d n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using
      (f.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr hd)
  simpa only [map_add, add_zero] using (hu f).add hfd

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Auxiliary squared-norm descent estimate for `avgSplitWeakAux`: if $G$ is $\beta$-demicontractive
on $H_2$, $b \in [0, 1 - \beta]$, $\gamma \ge 0$, $\mu \ge 0$, and $A v \in \mathrm{Fix}(G)$, then
$\|y - v\|^2 \le \|u - v\|^2 - \gamma \mu (1 - \lambda \gamma \mu) \|G_b(A u) - A u\|^2$. -/
theorem norm_avgSplitWeakAux_sub_sq_le {A : H₁ →L[ℝ] H₂} {β : ℝ} {G : H₂ → H₂}
    (hG : IsDemicontractiveOn Set.univ β G) {γ μ b : ℝ} (hγ : 0 ≤ γ) (hμ : 0 ≤ μ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 - β) (u : H₁) {v : H₁}
    (hvG : A v ∈ Function.fixedPoints G) :
    ‖avgSplitWeakAux A G γ μ b u - v‖ ^ 2 ≤
      ‖u - v‖ ^ 2 -
        γ * μ * (1 - normalSpectralRadius A * γ * μ) * ‖krasnoselskiiAvg b G (A u) - A u‖ ^ 2 := by
  set w : H₂ := krasnoselskiiAvg b G (A u) - A u
  have hy : avgSplitWeakAux A G γ μ b u - v =
      (u - v) + (γ * μ) • ContinuousLinearMap.adjoint A w := by
    rw [avgSplitWeakAux_eq_krasnoselskiiAvg]
    abel
  rw [hy, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (mul_nonneg hγ hμ), mul_pow,
    real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, map_sub]
  have hadj : ‖ContinuousLinearMap.adjoint A w‖ ^ 2 ≤ normalSpectralRadius A * ‖w‖ ^ 2 :=
    norm_adjoint_apply_sq_le_normalSpectralRadius A w
  have hinner : ⟪A u - A v, w⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    by_cases hb_zero : b = 0
    · have hw0 : w = 0 := by simp [w, hb_zero]
      simp [hw0]
    · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_zero)
      have hGb : IsQuasiNonexpansiveOn Set.univ (krasnoselskiiAvg b G) :=
        isQuasiNonexpansiveOn_krasnoselskiiAvg_of_mem_Ioc hG ⟨hb_pos, hb1⟩
      have hvGb : A v ∈ fixedPointsOn Set.univ (krasnoselskiiAvg b G) :=
        ⟨Set.mem_univ _, isFixedPt_krasnoselskiiAvg_of_isFixedPt hvG b⟩
      have h1 := IsQuasiNonexpansiveOn.inner_sub_apply_sub_fixedPt_ge hGb (Set.mem_univ (A u)) hvGb
      have hrev : ⟪A u - krasnoselskiiAvg b G (A u), A u - A v⟫_ℝ = -⟪A u - A v, w⟫_ℝ := by
        rw [real_inner_comm, ← inner_neg_right, neg_sub]
      have hnorm_w : ‖A u - krasnoselskiiAvg b G (A u)‖ = ‖w‖ := norm_sub_rev _ _
      rw [hrev, hnorm_w] at h1
      linarith
  have hterm1 : (γ * μ) ^ 2 * ‖ContinuousLinearMap.adjoint A w‖ ^ 2 ≤
      (γ * μ) ^ 2 * (normalSpectralRadius A * ‖w‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hadj (sq_nonneg _)
  have hterm2 : 2 * ((γ * μ) * ⟪A u - A v, w⟫_ℝ) ≤ -γ * μ * ‖w‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg hγ hμ)
    linarith
  have hid : -γ * μ * ‖w‖ ^ 2 + (γ * μ) ^ 2 * (normalSpectralRadius A * ‖w‖ ^ 2) =
      -(γ * μ * (1 - normalSpectralRadius A * γ * μ) * ‖w‖ ^ 2) := by ring
  linarith

/-- One-step squared-norm contraction inequality for `avgSplitWeakSeq`: for $\beta$-demicontractive
$F$ and $G$, $b \in [0, 1 - \beta]$, $\mu \ge 0$, $\gamma \ge 0$, $\alpha_p \ge 0$, and
$v \in \Gamma$,
$\|u_{p+1} - v\|^2 \le \|u_p - v\|^2 - \gamma \mu (1 - \lambda \gamma \mu) \|G_b(A u_p) - A u_p\|^2
- \alpha_p (1 - \beta - \alpha_p) \|F(y_p) - y_p\|^2$. -/
theorem norm_avgSplitWeakSeq_succ_sub_sq_le {A : H₁ →L[ℝ] H₂} {β : ℝ} {F : H₁ → H₁} {G : H₂ → H₂}
    (hF : IsDemicontractiveOn Set.univ β F) (hG : IsDemicontractiveOn Set.univ β G)
    {γ μ b : ℝ} (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hb : b ∈ Set.Icc 0 (1 - β))
    {α : ℕ → ℝ} (hα : ∀ p, 0 ≤ α p) (u₀ : H₁) {v : H₁} (hv : v ∈ splitCommonFixedPoints A F G)
    (p : ℕ) :
    ‖avgSplitWeakSeq A F G γ μ b α u₀ (p + 1) - v‖ ^ 2 ≤
      ‖avgSplitWeakSeq A F G γ μ b α u₀ p - v‖ ^ 2 -
        γ * μ * (1 - normalSpectralRadius A * γ * μ) *
          ‖krasnoselskiiAvg b G (A (avgSplitWeakSeq A F G γ μ b α u₀ p)) -
            A (avgSplitWeakSeq A F G γ μ b α u₀ p)‖ ^ 2 -
        α p * (1 - β - α p) *
          ‖F (avgSplitWeakYSeq A F G γ μ b α u₀ p) - avgSplitWeakYSeq A F G γ μ b α u₀ p‖ ^ 2 := by
  obtain ⟨hvF, hvG⟩ := mem_splitCommonFixedPoints_iff.mp hv
  set u_p := avgSplitWeakSeq A F G γ μ b α u₀ p
  set y_p := avgSplitWeakYSeq A F G γ μ b α u₀ p
  have hstepF : ‖krasnoselskiiAvg (α p) F y_p - v‖ ^ 2 ≤
      ‖y_p - v‖ ^ 2 - α p * (1 - β - α p) * ‖y_p - F y_p‖ ^ 2 :=
    IsDemicontractiveOn.norm_krasnoselskiiAvg_sub_fixedPt_sq_le hF (hα p) (Set.mem_univ y_p)
      ⟨Set.mem_univ v, hvF⟩
  have hstepG : ‖y_p - v‖ ^ 2 ≤ ‖u_p - v‖ ^ 2 -
      γ * μ * (1 - normalSpectralRadius A * γ * μ) *
        ‖krasnoselskiiAvg b G (A u_p) - A u_p‖ ^ 2 :=
    norm_avgSplitWeakAux_sub_sq_le hG hγ hμ hb.1 hb.2 u_p hvG
  have hrev : ‖y_p - F y_p‖ = ‖F y_p - y_p‖ := norm_sub_rev _ _
  rw [hrev] at hstepF
  change ‖krasnoselskiiAvg (α p) F y_p - v‖ ^ 2 ≤ _
  linarith

/-- Fejér monotonicity of `avgSplitWeakSeq` with respect to the split common fixed-point set
$\Gamma$ whenever $b \in [0, 1 - \beta]$, $\mu \ge 0$, $\gamma \ge 0$,
$\lambda \gamma \mu \le 1$, and $\alpha_p \in [0, 1 - \beta]$. -/
theorem isFejerMonotone_avgSplitWeakSeq {A : H₁ →L[ℝ] H₂} {β : ℝ} {F : H₁ → H₁} {G : H₂ → H₂}
    (hF : IsDemicontractiveOn Set.univ β F) (hG : IsDemicontractiveOn Set.univ β G)
    {γ μ b : ℝ} (hγ : 0 ≤ γ) (hγ_le : normalSpectralRadius A * γ * μ ≤ 1)
    (hμ : 0 ≤ μ) (hb : b ∈ Set.Icc 0 (1 - β))
    {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Icc 0 (1 - β)) (u₀ : H₁) :
    Metric.IsFejerMonotone (splitCommonFixedPoints A F G) (avgSplitWeakSeq A F G γ μ b α u₀) := by
  rw [isFejerMonotone_iff_forall_norm_sub_le]
  intro v hv p
  have hsq := norm_avgSplitWeakSeq_succ_sub_sq_le hF hG hγ hμ hb (fun k ↦ (hα k).1) u₀ hv p
  have ht1 : 0 ≤ γ * μ * (1 - normalSpectralRadius A * γ * μ) *
      ‖krasnoselskiiAvg b G (A (avgSplitWeakSeq A F G γ μ b α u₀ p)) -
        A (avgSplitWeakSeq A F G γ μ b α u₀ p)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hγ hμ) (sub_nonneg.mpr hγ_le)) (sq_nonneg _)
  have ht2 : 0 ≤ α p * (1 - β - α p) *
      ‖F (avgSplitWeakYSeq A F G γ μ b α u₀ p) - avgSplitWeakYSeq A F G γ μ b α u₀ p‖ ^ 2 :=
    mul_nonneg (mul_nonneg (hα p).1 (sub_nonneg.mpr (hα p).2)) (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _)).2

/-- Asymptotic regularity of the split and operator residuals along `avgSplitWeakSeq` when
$\Gamma \ne \emptyset$, $b \in (0, 1 - \beta]$, $\mu > 0$, $\gamma > 0$ with
$\lambda \gamma \mu < 1$, $\delta > 0$, and $\alpha_p \in (\delta, 1 - \beta - \delta)$. -/
theorem tendsto_avgSplitWeakSeq_residuals_zero {A : H₁ →L[ℝ] H₂} {β : ℝ} {F : H₁ → H₁}
    {G : H₂ → H₂} (hF : IsDemicontractiveOn Set.univ β F) (hG : IsDemicontractiveOn Set.univ β G)
    (hΓ : (splitCommonFixedPoints A F G).Nonempty)
    {γ μ b δ : ℝ} (hγ : 0 < γ) (hγ_lt : normalSpectralRadius A * γ * μ < 1)
    (hμ : 0 < μ) (hb : b ∈ Set.Ioc 0 (1 - β)) (hδ : 0 < δ)
    {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ioo δ (1 - β - δ)) (u₀ : H₁) :
    Tendsto (fun p ↦ ‖krasnoselskiiAvg b G (A (avgSplitWeakSeq A F G γ μ b α u₀ p)) -
      A (avgSplitWeakSeq A F G γ μ b α u₀ p)‖) atTop (𝓝 0) ∧
    Tendsto (fun p ↦ ‖G (A (avgSplitWeakSeq A F G γ μ b α u₀ p)) -
      A (avgSplitWeakSeq A F G γ μ b α u₀ p)‖) atTop (𝓝 0) ∧
    Tendsto (fun p ↦ ‖F (avgSplitWeakYSeq A F G γ μ b α u₀ p) -
      avgSplitWeakYSeq A F G γ μ b α u₀ p‖) atTop (𝓝 0) ∧
    Tendsto (fun p ↦ ‖avgSplitWeakYSeq A F G γ μ b α u₀ p -
      avgSplitWeakSeq A F G γ μ b α u₀ p‖) atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := hΓ
  set u := avgSplitWeakSeq A F G γ μ b α u₀
  set y := avgSplitWeakYSeq A F G γ μ b α u₀
  set c₁ : ℝ := γ * μ * (1 - normalSpectralRadius A * γ * μ)
  have hc₁ : 0 < c₁ := mul_pos (mul_pos hγ hμ) (sub_pos.mpr hγ_lt)
  have hc₂ : 0 < δ ^ 2 := sq_pos_of_pos hδ
  set diss : ℕ → ℝ := fun p ↦
    c₁ * ‖krasnoselskiiAvg b G (A (u p)) - A (u p)‖ ^ 2 + δ ^ 2 * ‖F (y p) - y p‖ ^ 2
  have hdiss_nn : ∀ p, 0 ≤ diss p := fun p ↦
    add_nonneg (mul_nonneg hc₁.le (sq_nonneg _)) (mul_nonneg hc₂.le (sq_nonneg _))
  have hrec : ∀ p, ‖u (p + 1) - v‖ ^ 2 ≤ ‖u p - v‖ ^ 2 - diss p + 0 := fun p ↦ by
    have hstep : ‖u (p + 1) - v‖ ^ 2 ≤ ‖u p - v‖ ^ 2 -
        c₁ * ‖krasnoselskiiAvg b G (A (u p)) - A (u p)‖ ^ 2 -
        α p * (1 - β - α p) * ‖F (y p) - y p‖ ^ 2 :=
      norm_avgSplitWeakSeq_succ_sub_sq_le hF hG hγ.le hμ.le ⟨hb.1.le, hb.2⟩
        (fun k ↦ (hδ.trans (hα k).1).le) u₀ hv p
    have hα_prod : δ ^ 2 ≤ α p * (1 - β - α p) := by
      rw [sq]
      exact mul_le_mul (hα p).1.le (by linarith [(hα p).2]) hδ.le (hδ.trans (hα p).1).le
    have htermF := mul_le_mul_of_nonneg_right hα_prod (sq_nonneg ‖F (y p) - y p‖)
    have hdiss_def : diss p =
        c₁ * ‖krasnoselskiiAvg b G (A (u p)) - A (u p)‖ ^ 2 + δ ^ 2 * ‖F (y p) - y p‖ ^ 2 := rfl
    linarith
  have hdiss0 : Tendsto diss atTop (𝓝 0) :=
    (quasi_fejer_additive (fun p ↦ sq_nonneg ‖u p - v‖) hdiss_nn (fun _ ↦ le_rfl) hrec
      summable_zero).2.1
  have hGb_sq0 : Tendsto (fun p ↦ ‖krasnoselskiiAvg b G (A (u p)) - A (u p)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun p ↦ (le_inv_mul_iff₀ hc₁).mpr ?_) (by simpa using hdiss0.const_mul c₁⁻¹)
    have hdiss_def : diss p =
        c₁ * ‖krasnoselskiiAvg b G (A (u p)) - A (u p)‖ ^ 2 + δ ^ 2 * ‖F (y p) - y p‖ ^ 2 := rfl
    linarith [mul_nonneg hc₂.le (sq_nonneg ‖F (y p) - y p‖)]
  have hF_sq0 : Tendsto (fun p ↦ ‖F (y p) - y p‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun p ↦ (le_inv_mul_iff₀ hc₂).mpr ?_) (by simpa using hdiss0.const_mul (δ ^ 2)⁻¹)
    have hdiss_def : diss p =
        c₁ * ‖krasnoselskiiAvg b G (A (u p)) - A (u p)‖ ^ 2 + δ ^ 2 * ‖F (y p) - y p‖ ^ 2 := rfl
    linarith [mul_nonneg hc₁.le (sq_nonneg ‖krasnoselskiiAvg b G (A (u p)) - A (u p)‖)]
  have hGb0 : Tendsto (fun p ↦ ‖krasnoselskiiAvg b G (A (u p)) - A (u p)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hGb_sq0
  have hF0 : Tendsto (fun p ↦ ‖F (y p) - y p‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hF_sq0
  have hG0 : Tendsto (fun p ↦ ‖G (A (u p)) - A (u p)‖) atTop (𝓝 0) := by
    have hmul := hGb0.const_mul b⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr fun p ↦ ?_
    rw [krasnoselskiiAvg_sub_self, norm_smul, Real.norm_of_nonneg hb.1.le,
      inv_mul_cancel_left₀ hb.1.ne']
  have hyu0 : Tendsto (fun p ↦ ‖y p - u p‖) atTop (𝓝 0) := by
    have hupper0 : Tendsto
        (fun p ↦ (γ * μ * ‖A‖) * ‖krasnoselskiiAvg b G (A (u p)) - A (u p)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hGb0.const_mul (γ * μ * ‖A‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hupper0
    have hdiff : y p - u p =
        (γ * μ) • ContinuousLinearMap.adjoint A (krasnoselskiiAvg b G (A (u p)) - A (u p)) := by
      change avgSplitWeakAux A G γ μ b (u p) - u p = _
      rw [avgSplitWeakAux_eq_krasnoselskiiAvg, add_sub_cancel_left]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (mul_pos hγ hμ).le]
    have hop := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_opNorm (ContinuousLinearMap.adjoint A)
        (krasnoselskiiAvg b G (A (u p)) - A (u p))) (mul_pos hγ hμ).le
    rwa [LinearIsometryEquiv.norm_map, ← mul_assoc] at hop
  exact ⟨hGb0, hG0, hF0, hyu0⟩

private theorem avgSplitWeakSeq_weak_convergence_of_mem_Ioc {A : H₁ →L[ℝ] H₂} {β : ℝ}
    {F : H₁ → H₁} {G : H₂ → H₂}
    (hF : IsDemicontractiveOn Set.univ β F) (hG : IsDemicontractiveOn Set.univ β G)
    (hF_demi : IsDemiclosedAtOn Set.univ (fun u ↦ F u - u) 0)
    (hG_demi : IsDemiclosedAtOn Set.univ (fun w ↦ G w - w) 0)
    (hΓ : (splitCommonFixedPoints A F G).Nonempty)
    {γ μ b δ : ℝ} (hγ : 0 < γ) (hγ_lt : normalSpectralRadius A * γ * μ < 1)
    (hμ : 0 < μ) (hb : b ∈ Set.Ioc 0 (1 - β)) (hδ : 0 < δ)
    {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ioo δ (1 - β - δ)) (u₀ : H₁) :
    Metric.IsFejerMonotone (splitCommonFixedPoints A F G) (avgSplitWeakSeq A F G γ μ b α u₀) ∧
      ∃! uStar : H₁, uStar ∈ splitCommonFixedPoints A F G ∧
        Tendsto (fun p ↦ toWeakSpace ℝ H₁ (avgSplitWeakSeq A F G γ μ b α u₀ p))
          atTop (𝓝 (toWeakSpace ℝ H₁ uStar)) := by
  have hα_Icc : ∀ p, α p ∈ Set.Icc 0 (1 - β) := fun p ↦
    ⟨(hδ.trans (hα p).1).le, by linarith [(hα p).2]⟩
  have hfejer := isFejerMonotone_avgSplitWeakSeq hF hG hγ.le hγ_lt.le hμ.le ⟨hb.1.le, hb.2⟩
    hα_Icc u₀
  obtain ⟨_, hG0, hF0, hyu0⟩ :=
    tendsto_avgSplitWeakSeq_residuals_zero hF hG hΓ hγ hγ_lt hμ hb hδ hα u₀
  refine ⟨hfejer, hfejer.existsUnique_mem_and_tendsto_toWeakSpace hΓ fun φ hφ uStar hu_weak ↦ ?_⟩
  set u := avgSplitWeakSeq A F G γ μ b α u₀
  set y := avgSplitWeakYSeq A F G γ μ b α u₀
  have hAu_fix : A uStar ∈ Function.fixedPoints G :=
    (mem_fixedPointsOn_of_isDemiclosedAtOn_sub_id hG_demi (fun _ ↦ Set.mem_univ _)
      (tendsto_toWeakSpace_clm A hu_weak) (hG0.comp hφ.tendsto_atTop)).2
  have hy_weak : Tendsto (fun j ↦ toWeakSpace ℝ H₁ (y (φ j)))
      atTop (𝓝 (toWeakSpace ℝ H₁ uStar)) :=
    (tendsto_toWeakSpace_add_of_norm_tendsto_zero hu_weak (d := fun j ↦ y (φ j) - u (φ j))
      (hyu0.comp hφ.tendsto_atTop)).congr fun _ ↦ add_sub_cancel _ _
  have hu_fix : uStar ∈ Function.fixedPoints F :=
    (mem_fixedPointsOn_of_isDemiclosedAtOn_sub_id hF_demi (fun _ ↦ Set.mem_univ _)
      hy_weak (hF0.comp hφ.tendsto_atTop)).2
  exact ⟨hu_fix, hAu_fix⟩

/-- Weak convergence of `avgSplitWeakSeq` for $\beta$-demicontractive mappings $F : H_1 \to H_1$
and $G : H_2 \to H_2$ with $F - I$ and $G - I$ demiclosed at $0$, nonempty split common fixed-point
set $\Gamma$, $b \in (0, 1 - \beta)$, $\mu \in (0, 1)$, $\gamma > 0$ with $\lambda \gamma \mu < 1$,
$\delta > 0$, and $\alpha_p \in (\delta, 1 - \beta - \delta)$: the sequence is Fejér monotone with
respect to $\Gamma$ and converges weakly to a unique $u^* \in \Gamma$. -/
theorem avgSplitWeakSeq_weak_convergence {A : H₁ →L[ℝ] H₂} {β : ℝ} {F : H₁ → H₁} {G : H₂ → H₂}
    (hF : IsDemicontractiveOn Set.univ β F) (hG : IsDemicontractiveOn Set.univ β G)
    (hF_demi : IsDemiclosedAtOn Set.univ (fun u ↦ F u - u) 0)
    (hG_demi : IsDemiclosedAtOn Set.univ (fun w ↦ G w - w) 0)
    (hΓ : (splitCommonFixedPoints A F G).Nonempty)
    {γ μ b δ : ℝ} (hγ : 0 < γ) (hγ_lt : normalSpectralRadius A * γ * μ < 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo 0 (1 - β)) (hδ : 0 < δ)
    {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ioo δ (1 - β - δ)) (u₀ : H₁) :
    Metric.IsFejerMonotone (splitCommonFixedPoints A F G) (avgSplitWeakSeq A F G γ μ b α u₀) ∧
      ∃! uStar : H₁, uStar ∈ splitCommonFixedPoints A F G ∧
        Tendsto (fun p ↦ toWeakSpace ℝ H₁ (avgSplitWeakSeq A F G γ μ b α u₀ p))
          atTop (𝓝 (toWeakSpace ℝ H₁ uStar)) :=
  avgSplitWeakSeq_weak_convergence_of_mem_Ioc hF hG hF_demi hG_demi hΓ hγ hγ_lt hμ.1
    ⟨hb.1, hb.2.le⟩ hδ hα u₀

/-- Existential weak convergence form of `avgSplitWeakSeq_weak_convergence`: under the same
hypotheses, there exists $u^* \in \Gamma$ to which `avgSplitWeakSeq` converges weakly. -/
theorem avgSplitWeakSeq_weak_convergence_exists {A : H₁ →L[ℝ] H₂} {β : ℝ} {F : H₁ → H₁}
    {G : H₂ → H₂} (hF : IsDemicontractiveOn Set.univ β F) (hG : IsDemicontractiveOn Set.univ β G)
    (hF_demi : IsDemiclosedAtOn Set.univ (fun u ↦ F u - u) 0)
    (hG_demi : IsDemiclosedAtOn Set.univ (fun w ↦ G w - w) 0)
    (hΓ : (splitCommonFixedPoints A F G).Nonempty)
    {γ μ b δ : ℝ} (hγ : 0 < γ) (hγ_lt : normalSpectralRadius A * γ * μ < 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo 0 (1 - β)) (hδ : 0 < δ)
    {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ioo δ (1 - β - δ)) (u₀ : H₁) :
    ∃ uStar ∈ splitCommonFixedPoints A F G,
      Tendsto (fun p ↦ toWeakSpace ℝ H₁ (avgSplitWeakSeq A F G γ μ b α u₀ p))
        atTop (𝓝 (toWeakSpace ℝ H₁ uStar)) := by
  obtain ⟨_, uStar, ⟨huΓ, hu_weak⟩, _⟩ :=
    avgSplitWeakSeq_weak_convergence hF hG hF_demi hG_demi hΓ hγ hγ_lt hμ hb hδ hα u₀
  exact ⟨uStar, huΓ, hu_weak⟩

/-- Nonzero-operator interval specialization of `avgSplitWeakSeq_weak_convergence`: when $A \ne 0$,
the step-size condition may be written directly as $\gamma \in (0, 1 / (\lambda \mu))$. -/
theorem avgSplitWeakSeq_weak_convergence_of_ne_zero {A : H₁ →L[ℝ] H₂} (hA : A ≠ 0) {β : ℝ}
    {F : H₁ → H₁} {G : H₂ → H₂}
    (hF : IsDemicontractiveOn Set.univ β F) (hG : IsDemicontractiveOn Set.univ β G)
    (hF_demi : IsDemiclosedAtOn Set.univ (fun u ↦ F u - u) 0)
    (hG_demi : IsDemiclosedAtOn Set.univ (fun w ↦ G w - w) 0)
    (hΓ : (splitCommonFixedPoints A F G).Nonempty)
    {γ μ b δ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo 0 (1 / (normalSpectralRadius A * μ)))
    (hb : b ∈ Set.Ioo 0 (1 - β)) (hδ : 0 < δ)
    {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ioo δ (1 - β - δ)) (u₀ : H₁) :
    Metric.IsFejerMonotone (splitCommonFixedPoints A F G) (avgSplitWeakSeq A F G γ μ b α u₀) ∧
      ∃! uStar : H₁, uStar ∈ splitCommonFixedPoints A F G ∧
        Tendsto (fun p ↦ toWeakSpace ℝ H₁ (avgSplitWeakSeq A F G γ μ b α u₀ p))
          atTop (𝓝 (toWeakSpace ℝ H₁ uStar)) := by
  obtain ⟨hγ_pos, hγ_lt⟩ := (gamma_mem_Ioo_iff_mul_lt_one hA hμ.1).mp hγ
  exact avgSplitWeakSeq_weak_convergence hF hG hF_demi hG_demi hΓ hγ_pos hγ_lt hμ hb hδ hα u₀

/-- Asymmetric interval variant of `avgSplitWeakSeq_weak_convergence` assuming $\delta > 0$,
$\eta < 1 - \beta$, and $\alpha_p \in (\delta, \eta)$ for all $p \in \mathbb{N}$ (which covers every
reparametrization $\alpha_p = a t_p$ with $a \in (0, 1 - \beta)$ and $t_p \in (\delta_0,
1 - \delta_0)$). -/
theorem avgSplitWeakSeq_weak_convergence_of_bdd_below_above {A : H₁ →L[ℝ] H₂} {β : ℝ}
    {F : H₁ → H₁} {G : H₂ → H₂}
    (hF : IsDemicontractiveOn Set.univ β F) (hG : IsDemicontractiveOn Set.univ β G)
    (hF_demi : IsDemiclosedAtOn Set.univ (fun u ↦ F u - u) 0)
    (hG_demi : IsDemiclosedAtOn Set.univ (fun w ↦ G w - w) 0)
    (hΓ : (splitCommonFixedPoints A F G).Nonempty)
    {γ μ b δ η : ℝ} (hγ : 0 < γ) (hγ_lt : normalSpectralRadius A * γ * μ < 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo 0 (1 - β))
    (hδ : 0 < δ) (hη : η < 1 - β)
    {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ioo δ η) (u₀ : H₁) :
    Metric.IsFejerMonotone (splitCommonFixedPoints A F G) (avgSplitWeakSeq A F G γ μ b α u₀) ∧
      ∃! uStar : H₁, uStar ∈ splitCommonFixedPoints A F G ∧
        Tendsto (fun p ↦ toWeakSpace ℝ H₁ (avgSplitWeakSeq A F G γ μ b α u₀ p))
          atTop (𝓝 (toWeakSpace ℝ H₁ uStar)) := by
  set δ' : ℝ := min δ ((1 - β - η) / 2)
  have hδ' : 0 < δ' := lt_min hδ (by linarith)
  have hα' : ∀ p, α p ∈ Set.Ioo δ' (1 - β - δ') := fun p ↦
    ⟨lt_of_le_of_lt (min_le_left _ _) (hα p).1,
      lt_of_lt_of_le (hα p).2 (by linarith [min_le_right δ ((1 - β - η) / 2)])⟩
  exact avgSplitWeakSeq_weak_convergence hF hG hF_demi hG_demi hΓ hγ hγ_lt hμ hb hδ' hα' u₀

/-- Moudafi's weak convergence theorem for two quasi-nonexpansive operators $F : H_1 \to H_1$ and
$G : H_2 \to H_2$ with $F - I$ and $G - I$ demiclosed at $0$, nonempty split common fixed-point set
$\Gamma$, $\mu \in (0, 1)$, $\gamma > 0$ with $\lambda \gamma \mu < 1$, $\delta > 0$, and
$\alpha_p \in (\delta, 1 - \delta)$. -/
theorem moudafi_split_weak_convergence {A : H₁ →L[ℝ] H₂} {F : H₁ → H₁} {G : H₂ → H₂}
    (hF : IsQuasiNonexpansiveOn Set.univ F) (hG : IsQuasiNonexpansiveOn Set.univ G)
    (hF_demi : IsDemiclosedAtOn Set.univ (fun u ↦ F u - u) 0)
    (hG_demi : IsDemiclosedAtOn Set.univ (fun w ↦ G w - w) 0)
    (hΓ : (splitCommonFixedPoints A F G).Nonempty)
    {γ μ δ : ℝ} (hγ : 0 < γ) (hγ_lt : normalSpectralRadius A * γ * μ < 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ioo δ (1 - δ)) (u₀ : H₁) :
    Metric.IsFejerMonotone (splitCommonFixedPoints A F G) (moudafiSplitSeq A F G γ μ α u₀) ∧
      ∃! uStar : H₁, uStar ∈ splitCommonFixedPoints A F G ∧
        Tendsto (fun p ↦ toWeakSpace ℝ H₁ (moudafiSplitSeq A F G γ μ α u₀ p))
          atTop (𝓝 (toWeakSpace ℝ H₁ uStar)) :=
  avgSplitWeakSeq_weak_convergence_of_mem_Ioc hF.isDemicontractiveOn_zero
    hG.isDemicontractiveOn_zero hF_demi hG_demi hΓ hγ hγ_lt hμ.1 ⟨zero_lt_one, by norm_num⟩ hδ
    (fun p ↦ by simpa only [sub_zero] using hα p) u₀

/-- Existential weak convergence wrapper for `moudafi_split_weak_convergence`. -/
theorem moudafi_split_weak_convergence_exists {A : H₁ →L[ℝ] H₂} {F : H₁ → H₁} {G : H₂ → H₂}
    (hF : IsQuasiNonexpansiveOn Set.univ F) (hG : IsQuasiNonexpansiveOn Set.univ G)
    (hF_demi : IsDemiclosedAtOn Set.univ (fun u ↦ F u - u) 0)
    (hG_demi : IsDemiclosedAtOn Set.univ (fun w ↦ G w - w) 0)
    (hΓ : (splitCommonFixedPoints A F G).Nonempty)
    {γ μ δ : ℝ} (hγ : 0 < γ) (hγ_lt : normalSpectralRadius A * γ * μ < 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    {α : ℕ → ℝ} (hα : ∀ p, α p ∈ Set.Ioo δ (1 - δ)) (u₀ : H₁) :
    ∃ uStar ∈ splitCommonFixedPoints A F G,
      Tendsto (fun p ↦ toWeakSpace ℝ H₁ (moudafiSplitSeq A F G γ μ α u₀ p))
        atTop (𝓝 (toWeakSpace ℝ H₁ uStar)) := by
  obtain ⟨_, uStar, ⟨huΓ, hu_weak⟩, _⟩ :=
    moudafi_split_weak_convergence hF hG hF_demi hG_demi hΓ hγ hγ_lt hμ hδ hα u₀
  exact ⟨uStar, huΓ, hu_weak⟩

end WeakConvergence

/-! ### Statement-Discrepancy Counterexamples -/

section Counterexamples

/-- Counterexample on $H_1 = H_2 = \mathbb{R}$ showing that $\Gamma \ne \emptyset$ is essential for
weak convergence to a point of $\Gamma$: $F = 0$ and $G = 1$ are $\frac{1}{2}$-demicontractive with
$F - I$ and $G - I$ are demiclosed at $0$, yet $\Gamma = \emptyset$ for
$A = \mathrm{id}_{\mathbb{R}}$. -/
theorem counterexample_thm3_1_empty_gamma :
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let F : ℝ → ℝ := fun _ ↦ 0
    let G : ℝ → ℝ := fun _ ↦ 1
    let β : ℝ := 1 / 2
    let b : ℝ := 1 / 4
    let μ : ℝ := 1 / 2
    let γ : ℝ := 1
    let δ : ℝ := 1 / 8
    let α : ℕ → ℝ := fun _ ↦ 3 / 16
    A ≠ 0 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsDemicontractiveOn Set.univ β F ∧ IsDemicontractiveOn Set.univ β G ∧
      IsDemiclosedAtOn Set.univ (fun u ↦ F u - u) 0 ∧
      IsDemiclosedAtOn Set.univ (fun w ↦ G w - w) 0 ∧
      b ∈ Set.Ioo 0 (1 - β) ∧ μ ∈ Set.Ioo (0 : ℝ) 1 ∧
      γ ∈ Set.Ioo 0 (1 / (normalSpectralRadius A * μ)) ∧
      0 < δ ∧ (∀ p, α p ∈ Set.Ioo δ (1 - β - δ)) ∧ (∀ p, α p ∈ Set.Ioo δ (1 - δ)) ∧
      splitCommonFixedPoints A F G = ∅ ∧
      ∀ u₀ : ℝ, ¬ ∃ uStar ∈ splitCommonFixedPoints A F G,
        Tendsto (fun p ↦ toWeakSpace ℝ ℝ (avgSplitWeakSeq A F G γ μ b α u₀ p))
          atTop (𝓝 (toWeakSpace ℝ ℝ uStar)) := by
  intro A F G β b μ γ δ α
  have hA_ne : A ≠ 0 := fun h0 ↦ by have h1 : A 1 = 0 := by rw [h0]; rfl
                                    norm_num [A] at h1
  have hF : IsDemicontractiveOn Set.univ β F := isDemicontractiveOn_iff.mpr
    ⟨⟨0, Set.mem_univ 0, rfl⟩, by norm_num [β], fun u _ v hv ↦ by
      have hv0 : v = 0 := hv.2.symm; subst hv0; simp only [F, β]; norm_num; positivity⟩
  have hG : IsDemicontractiveOn Set.univ β G := isDemicontractiveOn_iff.mpr
    ⟨⟨1, Set.mem_univ 1, rfl⟩, by norm_num [β], fun u _ v hv ↦ by
      have hv1 : v = 1 := hv.2.symm; subst hv1; simp only [G, β]; norm_num; positivity⟩
  have hF_demi : IsDemiclosedAtOn Set.univ (fun u ↦ F u - u) 0 :=
    (isDemiclosedOn_of_properSpace isClosed_univ (by fun_prop)).isDemiclosedAtOn 0
  have hG_demi : IsDemiclosedAtOn Set.univ (fun w ↦ G w - w) 0 :=
    (isDemiclosedOn_of_properSpace isClosed_univ (by fun_prop)).isDemiclosedAtOn 0
  have hγ : γ ∈ Set.Ioo 0 (1 / (normalSpectralRadius A * μ)) := by
    rw [normalSpectralRadius_eq_norm_sq, ContinuousLinearMap.norm_id]; norm_num [γ, μ]
  have hΓ_empty : splitCommonFixedPoints A F G = ∅ := by
    ext u
    simp only [mem_splitCommonFixedPoints_iff, Function.mem_fixedPoints, Function.IsFixedPt,
      Set.mem_empty_iff_false, iff_false, A, F, G, ContinuousLinearMap.id_apply]
    rintro ⟨h0, h1⟩; linarith
  exact ⟨hA_ne, by norm_num [β], hF, hG, hF_demi, hG_demi, by norm_num [b, β], by norm_num [μ],
    hγ, by norm_num [δ], fun _ ↦ by norm_num [α, δ, β], fun _ ↦ by norm_num [α, δ], hΓ_empty,
    fun _ ⟨_, huΓ, _⟩ ↦ by rw [hΓ_empty] at huΓ; exact huΓ⟩

/-- Counterexample on $H_1 = H_2 = \mathbb{R}$ showing that $\alpha_p \in (\delta, 1 - \delta)$
without the upper bound $1 - \beta$ breaks Fejér monotonicity and weak convergence: for $A =
\mathrm{id}_{\mathbb{R}}$, $F(u) = -2 u$, $G = 0$, $\beta = b = \frac{1}{3}$, $\mu = \gamma =
\frac{1}{2}$, $\delta = \frac{1}{10}$, $\alpha_p = \frac{4}{5}$, and $u_0 = 1$, $\Gamma = \{0\}$
yet $u_p = (-77/60)^p$ diverges. -/
theorem counterexample_thm3_1_alpha_exceeds_one_sub_beta :
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let F : ℝ → ℝ := fun u ↦ -2 * u
    let G : ℝ → ℝ := fun _ ↦ 0
    let β : ℝ := 1 / 3
    let b : ℝ := 1 / 3
    let μ : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    let δ : ℝ := 1 / 10
    let α : ℕ → ℝ := fun _ ↦ 4 / 5
    A ≠ 0 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsDemicontractiveOn Set.univ β F ∧ IsDemicontractiveOn Set.univ β G ∧
      IsDemiclosedAtOn Set.univ (fun u ↦ F u - u) 0 ∧
      IsDemiclosedAtOn Set.univ (fun w ↦ G w - w) 0 ∧
      splitCommonFixedPoints A F G = {0} ∧ (splitCommonFixedPoints A F G).Nonempty ∧
      b ∈ Set.Ioo 0 (1 - β) ∧ μ ∈ Set.Ioo (0 : ℝ) 1 ∧
      γ ∈ Set.Ioo 0 (1 / (normalSpectralRadius A * μ)) ∧
      0 < δ ∧ (∀ p, α p ∈ Set.Ioo δ (1 - δ)) ∧
      (∀ p : ℕ, avgSplitWeakSeq A F G γ μ b α 1 p = (-77 / 60 : ℝ) ^ p) ∧
      ¬ Metric.IsFejerMonotone (splitCommonFixedPoints A F G) (avgSplitWeakSeq A F G γ μ b α 1) ∧
      ¬ ∃ uStar ∈ splitCommonFixedPoints A F G,
        Tendsto (fun p ↦ toWeakSpace ℝ ℝ (avgSplitWeakSeq A F G γ μ b α 1 p))
          atTop (𝓝 (toWeakSpace ℝ ℝ uStar)) := by
  intro A F G β b μ γ δ α
  have hA_ne : A ≠ 0 := fun h0 ↦ by have h1 : A 1 = 0 := by rw [h0]; rfl
                                    norm_num [A] at h1
  have hF : IsDemicontractiveOn Set.univ β F := isDemicontractiveOn_iff.mpr
    ⟨⟨0, Set.mem_univ 0, by norm_num [Function.IsFixedPt, F]⟩, by norm_num [β], fun u _ v hv ↦ by
      have hv0 : v = 0 := by have h : -2 * v = v := hv.2; linarith
      subst hv0; simp only [F, β, sub_zero, Real.norm_eq_abs, sq_abs]; linarith⟩
  have hG : IsDemicontractiveOn Set.univ β G := isDemicontractiveOn_iff.mpr
    ⟨⟨0, Set.mem_univ 0, rfl⟩, by norm_num [β], fun u _ v hv ↦ by
      have hv0 : v = 0 := hv.2.symm; subst hv0; simp only [G, β]; norm_num; positivity⟩
  have hF_demi : IsDemiclosedAtOn Set.univ (fun u ↦ F u - u) 0 :=
    (isDemiclosedOn_of_properSpace isClosed_univ (by fun_prop)).isDemiclosedAtOn 0
  have hG_demi : IsDemiclosedAtOn Set.univ (fun w ↦ G w - w) 0 :=
    (isDemiclosedOn_of_properSpace isClosed_univ (by fun_prop)).isDemiclosedAtOn 0
  have hΓ : splitCommonFixedPoints A F G = {0} := by
    ext u
    simp only [mem_splitCommonFixedPoints_iff, Function.mem_fixedPoints, Function.IsFixedPt,
      Set.mem_singleton_iff, A, F, G, ContinuousLinearMap.id_apply]
    exact ⟨fun ⟨h1, _⟩ ↦ by linarith, fun h ↦ by subst h; norm_num⟩
  have hγ : γ ∈ Set.Ioo 0 (1 / (normalSpectralRadius A * μ)) := by
    rw [normalSpectralRadius_eq_norm_sq, ContinuousLinearMap.norm_id]; norm_num [γ, μ]
  have hseq : ∀ p : ℕ, avgSplitWeakSeq A F G γ μ b α 1 p = (-77 / 60 : ℝ) ^ p := fun p ↦ by
    induction p with
    | zero => simp
    | succ p ih =>
        rw [avgSplitWeakSeq_succ, ih, avgSplitWeakStep_apply, avgSplitWeakAux_apply,
          ContinuousLinearMap.adjoint_id]
        simp only [A, F, G, γ, μ, b, α, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  have hnot_fejer :
      ¬ Metric.IsFejerMonotone (splitCommonFixedPoints A F G)
        (avgSplitWeakSeq A F G γ μ b α 1) := by
    rw [isFejerMonotone_iff_forall_norm_sub_le, hΓ]
    intro h; have h0 := h 0 (Set.mem_singleton 0) 0; rw [hseq 1, hseq 0] at h0; norm_num at h0
  have hnot_weak :
      ¬ ∃ uStar ∈ splitCommonFixedPoints A F G,
        Tendsto (fun p ↦ toWeakSpace ℝ ℝ (avgSplitWeakSeq A F G γ μ b α 1 p))
          atTop (𝓝 (toWeakSpace ℝ ℝ uStar)) := by
    rintro ⟨_, _, hu_weak⟩
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
    have hbound : ∀ p : ℕ, (77 / 60 : ℝ) ^ p ≤ B := fun p ↦ by
      have hp := hB (avgSplitWeakSeq A F G γ μ b α 1 p) (Set.mem_range_self p)
      rwa [hseq p, Real.norm_eq_abs, abs_pow, show |(-77 / 60 : ℝ)| = 77 / 60 by norm_num] at hp
    obtain ⟨p₀, hp₀⟩ := (Filter.tendsto_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt (r := (77 / 60 : ℝ)) (by norm_num)) (B + 1)).exists
    linarith [hbound p₀]
  exact ⟨hA_ne, by norm_num [β], hF, hG, hF_demi, hG_demi, hΓ, hΓ ▸ Set.singleton_nonempty 0,
    by norm_num [b, β], by norm_num [μ], hγ, by norm_num [δ], fun _ ↦ by norm_num [α, δ],
    hseq, hnot_fejer, hnot_weak⟩

end Counterexamples

/-! ### Infinite-Dimensional Intended-Domain Witness on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section InfiniteDimensionalWitness

private lemma neg_two_smul_demicontractive_and_demiclosed
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsDemicontractiveOn Set.univ (1 / 3) (fun u : E ↦ (-2 : ℝ) • u) ∧
      IsDemiclosedAtOn Set.univ (fun u : E ↦ (-2 : ℝ) • u - u) 0 := by
  have hFix : fixedPointsOn Set.univ (fun u : E ↦ (-2 : ℝ) • u) = {0} := by
    ext u
    simp only [mem_fixedPointsOn_iff, Set.mem_univ, true_and, Function.IsFixedPt,
      Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
    have h3 : (-3 : ℝ) • u = 0 := by
      calc (-3 : ℝ) • u = (-2 : ℝ) • u - (1 : ℝ) • u := by rw [← sub_smul]; norm_num
        _ = 0 := by rw [h, one_smul, sub_self]
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  refine ⟨isDemicontractiveOn_iff.mpr ⟨hFix ▸ Set.singleton_nonempty 0, by norm_num,
      fun u _ v hv ↦ ?_⟩, isDemiclosedAtOn_iff.mpr fun u x _ hu_weak hu_sub ↦ ?_⟩
  · rw [hFix, Set.mem_singleton_iff] at hv; subst hv
    have hdiff : u - (-2 : ℝ) • u = (3 : ℝ) • u := by
      calc u - (-2 : ℝ) • u = (1 : ℝ) • u - (-2 : ℝ) • u := by rw [one_smul]
        _ = (3 : ℝ) • u := by rw [← sub_smul]; norm_num
    rw [sub_zero, sub_zero, hdiff, norm_smul, norm_smul,
      show ‖(-2 : ℝ)‖ = 2 by norm_num, show ‖(3 : ℝ)‖ = 3 by norm_num]
    linarith [sq_nonneg ‖u‖]
  · have heq : (fun n ↦ (-2 : ℝ) • u n - u n) = fun n ↦ (-3 : ℝ) • u n := by
      ext n
      calc (-2 : ℝ) • u n - u n = (-2 : ℝ) • u n - (1 : ℝ) • u n := by rw [one_smul]
        _ = (-3 : ℝ) • u n := by rw [← sub_smul]; norm_num
    rw [heq] at hu_sub
    have hu_norm0 : Tendsto u atTop (𝓝 0) := by
      simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (-3 : ℝ) ≠ 0), one_smul,
        smul_zero] using hu_sub.const_smul (-3 : ℝ)⁻¹
    have hx0 : x = 0 := (toWeakSpace ℝ E).injective (tendsto_nhds_unique hu_weak
      (((toWeakSpaceCLM ℝ E).continuous.tendsto 0).comp hu_norm0))
    subst hx0; simp

/-- Non-degenerate infinite-dimensional witness on $H_1 = H_2 = \ell^2(\mathbb{N}, \mathbb{R})$:
for $A = \frac{1}{2} \mathrm{id}$ ($\lambda = \frac{1}{4}$), $F(u) = -2 u$, and $G(w) = -2 w$,
both $F$ and $G$ are $\frac{1}{3}$-demicontractive with $F - I$ and $G - I$ demiclosed at $0$ yet
not quasi-nonexpansive, and from $u_0 = e_0 \ne 0$ `avgSplitWeakSeq` converges weakly to the unique
point of $\Gamma$. -/
theorem lp_two_avgSplitWeakSeq_witness :
    let A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    let F : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦ (-2 : ℝ) • u
    let G : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun w ↦ (-2 : ℝ) • w
    let β : ℝ := 1 / 3
    let b : ℝ := 1 / 3
    let μ : ℝ := 1 / 2
    let γ : ℝ := 2
    let δ : ℝ := 1 / 12
    let α : ℕ → ℝ := fun _ ↦ 1 / 3
    let u₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧ A ≠ 0 ∧ normalSpectralRadius A = 1 / 4 ∧
      u₀ ≠ 0 ∧ IsDemicontractiveOn Set.univ β F ∧ ¬ IsQuasiNonexpansiveOn Set.univ F ∧
      IsDemicontractiveOn Set.univ β G ∧ ¬ IsQuasiNonexpansiveOn Set.univ G ∧
      IsDemiclosedAtOn Set.univ (fun u ↦ F u - u) 0 ∧
      IsDemiclosedAtOn Set.univ (fun w ↦ G w - w) 0 ∧
      (splitCommonFixedPoints A F G).Nonempty ∧
      b ∈ Set.Ioo 0 (1 - β) ∧ μ ∈ Set.Ioo (0 : ℝ) 1 ∧
      γ ∈ Set.Ioo 0 (1 / (normalSpectralRadius A * μ)) ∧
      0 < δ ∧ (∀ p, α p ∈ Set.Ioo δ (1 - β - δ)) ∧
      Metric.IsFejerMonotone (splitCommonFixedPoints A F G) (avgSplitWeakSeq A F G γ μ b α u₀) ∧
      ∃! uStar : lp (fun _ : ℕ ↦ ℝ) 2, uStar ∈ splitCommonFixedPoints A F G ∧
        Tendsto (fun p ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
            (avgSplitWeakSeq A F G γ μ b α u₀ p))
          atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) uStar)) := by
  intro A F G β b μ γ δ α u₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    change ‖(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1
    rw [lp.norm_single two_pos, norm_one]
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀_norm]; norm_num)
  have _ : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨⟨u₀, 0, hu₀_ne⟩⟩
  have hnot_fin : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun _ ↦ by
    have hli : LinearIndependent ℝ
        (fun n : ℕ ↦ (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) :=
      linearIndependent_iff'.mpr fun s c hsum i hi ↦ by
        have h0 : (∑ j ∈ s, c j • (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) i = 0 := by
          rw [hsum]; rfl
        simpa only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          hi, ↓reduceIte] using h0
    have _ : Finite ℕ := hli.finite
    exact not_finite ℕ
  have hnorm_A : ‖A‖ = 1 / 2 := by
    dsimp [A]; rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]; norm_num
  have hA_ne : A ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_A]; norm_num)
  have hrad : normalSpectralRadius A = 1 / 4 := by
    rw [normalSpectralRadius_eq_norm_sq, hnorm_A]; norm_num
  obtain ⟨hF, hF_demi⟩ := neg_two_smul_demicontractive_and_demiclosed (lp (fun _ : ℕ ↦ ℝ) 2)
  have hnot_qne : ¬ IsQuasiNonexpansiveOn Set.univ F := fun hqne ↦ by
    have h0_mem : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ fixedPointsOn Set.univ F :=
      ⟨Set.mem_univ 0, by simp [Function.IsFixedPt, F]⟩
    have hle := (isQuasiNonexpansiveOn_iff.mp hqne).2 (Set.mem_univ u₀) h0_mem
    dsimp [F] at hle; rw [sub_zero, sub_zero, norm_smul, hu₀_norm] at hle; norm_num at hle
  have hΓ : (splitCommonFixedPoints A F G).Nonempty :=
    ⟨0, by simp [mem_splitCommonFixedPoints_iff, Function.IsFixedPt, F, G]⟩
  have hμ : μ ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [μ]
  have hγ : γ ∈ Set.Ioo 0 (1 / (normalSpectralRadius A * μ)) := by rw [hrad]; norm_num [γ, μ]
  have hb : b ∈ Set.Ioo 0 (1 - β) := by norm_num [b, β]
  have hδ : 0 < δ := by norm_num [δ]
  have hα : ∀ p, α p ∈ Set.Ioo δ (1 - β - δ) := fun _ ↦ by norm_num [α, δ, β]
  obtain ⟨hfejer, hconv⟩ := avgSplitWeakSeq_weak_convergence_of_ne_zero hA_ne hF hF hF_demi
    hF_demi hΓ hμ hγ hb hδ hα u₀
  exact ⟨hnot_fin, hA_ne, hrad, hu₀_ne, hF, hnot_qne, hF, hnot_qne, hF_demi, hF_demi, hΓ,
    hb, hμ, hγ, hδ, hα, hfejer, hconv⟩

end InfiniteDimensionalWitness

end Papers.arxiv_2406_15366
