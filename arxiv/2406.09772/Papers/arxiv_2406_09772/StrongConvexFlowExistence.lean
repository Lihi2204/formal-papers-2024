module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingrong Wei, Long Chen, "Accelerated
   Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
   Generalization", arXiv:2406.09772 (v2), https://arxiv.org/abs/2406.09772v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09772.StrongConvexFlow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz

import TauCeti.Analysis.ODE.GlobalSolution
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Global Existence, Uniqueness, and Unconditional Decay for Heavy-Ball and AGD Flows

Global Picard–Lindelöf IVP existence and uniqueness (on `ℝ` and on `[0, ∞)`) for the velocity
heavy-ball flow (`IsVelocityHeavyBallFlow`), second-order heavy-ball flow (`IsHeavyBallFlow`),
and accelerated gradient flow (`IsAGDFlow`) under globally Lipschitz gradient fields on arbitrary
real Banach spaces, together with unconditional Hilbert-space exponential Lyapunov and norm decay
from arbitrary initial states, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Heavy-ball ODEs**: `velocityHeavyBallFlowField`, `lipschitzWith_velocityHeavyBallFlowField`,
  `velocityHeavyBallFlowSol`, `velocityHeavyBallFlowSol_zero`,
  `velocityHeavyBallFlowSol_isVelocityHeavyBallFlow`, `velocityHeavyBallFlowSol_continuous`,
  `eqOn_Ici_of_isVelocityHeavyBallFlow_Ici`, `existsUnique_isVelocityHeavyBallFlow`,
  `existsUnique_isHeavyBallFlow`.
- **AGD ODE**: `lipschitzWith_agdFlowField`, `agdFlowSol`, `agdFlowSol_zero`,
  `agdFlowSol_isAGDFlow`, `agdFlowSol_continuous`, `eqOn_Ici_of_isAGDFlow_Ici`,
  `existsUnique_isAGDFlow`.
- **Hilbert unconditional decay & witness**: `lipschitzWith_of_hasLipschitzGrad`,
  `existsUnique_isAGDFlow_of_hasLipschitzGrad`,
  `existsUnique_isVelocityHeavyBallFlow_of_hasLipschitzGrad`,
  `existsUnique_isHeavyBallFlow_of_hasLipschitzGrad`, `agdFlowSol_exp_decay`,
  `agdFlow_unconditional_exp_decay`, `velocityHeavyBallFlow_unconditional_exp_decay`,
  `heavyBallFlow_unconditional_exp_decay`, `exists_nontrivial_agdFlow_and_velocityHB_witness`.

## Source correspondence

From `AOR-HB-ICLR.tex` (`arXiv:2406.09772v2`):
Section 1 (Eqs. (3), (6)–(7)) and Appendix C (Lemma C.1, Eq. (36)).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_09772

/-! ### Global existence and uniqueness for heavy-ball flows -/

section VelocityHeavyBallField

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Vector field `(x, v) ↦ (v, -θ • v - η • gradf x)` of the velocity heavy-ball ODE. -/
def velocityHeavyBallFlowField (θ η : ℝ) (gradf : E → E) (z : E × E) : E × E :=
  (z.2, -θ • z.2 - η • gradf z.1)

/-- Defining formula for `velocityHeavyBallFlowField`. -/
theorem velocityHeavyBallFlowField_def (θ η : ℝ) (gradf : E → E) (z : E × E) :
    velocityHeavyBallFlowField θ η gradf z = (z.2, -θ • z.2 - η • gradf z.1) := by rfl

/-- First component of `velocityHeavyBallFlowField`. -/
@[simp, grind =] theorem velocityHeavyBallFlowField_fst (θ η : ℝ) (gradf : E → E) (z : E × E) :
    (velocityHeavyBallFlowField θ η gradf z).1 = z.2 := by rfl

/-- Second component of `velocityHeavyBallFlowField`. -/
@[simp, grind =] theorem velocityHeavyBallFlowField_snd (θ η : ℝ) (gradf : E → E) (z : E × E) :
    (velocityHeavyBallFlowField θ η gradf z).2 = -θ • z.2 - η • gradf z.1 := by rfl

end VelocityHeavyBallField

section VelocityHeavyBallWellPosedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global Lipschitz continuity of `velocityHeavyBallFlowField` from a Lipschitz gradient field. -/
theorem lipschitzWith_velocityHeavyBallFlowField (θ η : ℝ) {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) :
    LipschitzWith (max 1 (‖θ‖₊ + ‖η‖₊ * K)) (velocityHeavyBallFlowField θ η gradf) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro z w
  have h1 : ‖z.1 - w.1‖ ≤ ‖z - w‖ := le_max_left _ _
  have h2 : ‖z.2 - w.2‖ ≤ ‖z - w‖ := le_max_right _ _
  have hle1 : (1 : ℝ) ≤ (max 1 (‖θ‖₊ + ‖η‖₊ * K) : ℝ≥0) := by
    exact_mod_cast le_max_left (1 : ℝ≥0) (‖θ‖₊ + ‖η‖₊ * K)
  have hle2 : ((‖θ‖₊ + ‖η‖₊ * K : ℝ≥0) : ℝ) ≤ (max 1 (‖θ‖₊ + ‖η‖₊ * K) : ℝ≥0) := by
    exact_mod_cast le_max_right (1 : ℝ≥0) (‖θ‖₊ + ‖η‖₊ * K)
  have hg : ‖gradf z.1 - gradf w.1‖ ≤ (K : ℝ) * ‖z - w‖ :=
    ((lipschitzWith_iff_norm_sub_le.mp hgrad) z.1 w.1).trans
      (mul_le_mul_of_nonneg_left h1 K.coe_nonneg)
  refine max_le ((by simpa using h2 : ‖z.2 - w.2‖ ≤ 1 * ‖z - w‖).trans (by gcongr)) ?_
  rw [show (velocityHeavyBallFlowField θ η gradf z -
      velocityHeavyBallFlowField θ η gradf w).2 =
      -(θ • (z.2 - w.2)) - η • (gradf z.1 - gradf w.1) by
    simp only [Prod.snd_sub, velocityHeavyBallFlowField_snd]; module]
  calc ‖-(θ • (z.2 - w.2)) - η • (gradf z.1 - gradf w.1)‖
      ≤ ‖-(θ • (z.2 - w.2))‖ + ‖η • (gradf z.1 - gradf w.1)‖ := norm_sub_le _ _
    _ = ‖θ‖ * ‖z.2 - w.2‖ + ‖η‖ * ‖gradf z.1 - gradf w.1‖ := by
        rw [norm_neg, norm_smul, norm_smul]
    _ ≤ ((‖θ‖₊ + ‖η‖₊ * K : ℝ≥0) : ℝ) * ‖z - w‖ := by
        push_cast; nlinarith [norm_nonneg θ, norm_nonneg η]
    _ ≤ (max 1 (‖θ‖₊ + ‖η‖₊ * K) : ℝ≥0) * ‖z - w‖ := by gcongr

/-- Forward-time uniqueness on `[0, ∞)` for the velocity heavy-ball ODE. -/
theorem eqOn_Ici_of_isVelocityHeavyBallFlow_Ici {θ η : ℝ} {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) {x₁ v₁ x₂ v₂ : ℝ → E}
    (h₁ : ∀ t ≥ (0 : ℝ), HasDerivAt x₁ (v₁ t) t ∧
      HasDerivAt v₁ (-θ • v₁ t - η • gradf (x₁ t)) t)
    (h₂ : ∀ t ≥ (0 : ℝ), HasDerivAt x₂ (v₂ t) t ∧
      HasDerivAt v₂ (-θ • v₂ t - η • gradf (x₂ t)) t)
    (hx₀ : x₁ 0 = x₂ 0) (hv₀ : v₁ 0 = v₂ 0) :
    ∀ t ≥ (0 : ℝ), x₁ t = x₂ t ∧ v₁ t = v₂ t := fun t ht ↦ by
  have hz₁ : ∀ s ≥ (0 : ℝ), HasDerivAt (fun r ↦ (x₁ r, v₁ r))
      (velocityHeavyBallFlowField θ η gradf (x₁ s, v₁ s)) s :=
    fun s hs ↦ (h₁ s hs).1.prodMk (h₁ s hs).2
  have hz₂ : ∀ s ≥ (0 : ℝ), HasDerivAt (fun r ↦ (x₂ r, v₂ r))
      (velocityHeavyBallFlowField θ η gradf (x₂ s, v₂ s)) s :=
    fun s hs ↦ (h₂ s hs).1.prodMk (h₂ s hs).2
  have hzt := (ODE_solution_unique (v := fun _ z ↦ velocityHeavyBallFlowField θ η gradf z)
    (fun _ ↦ lipschitzWith_velocityHeavyBallFlowField θ η hgrad)
    (fun s hs ↦ (hz₁ s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hz₁ s hs.1).hasDerivWithinAt)
    (fun s hs ↦ (hz₂ s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hz₂ s hs.1).hasDerivWithinAt) (Prod.ext hx₀ hv₀)) (right_mem_Icc.mpr ht)
  exact ⟨congrArg Prod.fst hzt, congrArg Prod.snd hzt⟩

variable [CompleteSpace E]

/-- Canonical global solution `(x, v)` of the velocity heavy-ball ODE from `(x₀, v₀)`. -/
def velocityHeavyBallFlowSol (θ η : ℝ) {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) (x₀ v₀ : E) : (ℝ → E) × (ℝ → E) :=
  let γ := ODE.globalSolution (velocityHeavyBallFlowField θ η gradf)
    (lipschitzWith_velocityHeavyBallFlowField θ η hgrad) (x₀, v₀)
  (fun t ↦ (γ t).1, fun t ↦ (γ t).2)

/-- Initial values of `velocityHeavyBallFlowSol` at `t = 0`. -/
theorem velocityHeavyBallFlowSol_zero (θ η : ℝ) {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) (x₀ v₀ : E) :
    (velocityHeavyBallFlowSol θ η hgrad x₀ v₀).1 0 = x₀ ∧
      (velocityHeavyBallFlowSol θ η hgrad x₀ v₀).2 0 = v₀ :=
  have h0 := ODE.globalSolution_zero (velocityHeavyBallFlowField θ η gradf)
    (lipschitzWith_velocityHeavyBallFlowField θ η hgrad) (x₀, v₀)
  ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩

/-- `velocityHeavyBallFlowSol` satisfies `IsVelocityHeavyBallFlow` globally on `ℝ`. -/
theorem velocityHeavyBallFlowSol_isVelocityHeavyBallFlow (θ η : ℝ) {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) (x₀ v₀ : E) :
    IsVelocityHeavyBallFlow θ η gradf (velocityHeavyBallFlowSol θ η hgrad x₀ v₀).1
      (velocityHeavyBallFlowSol θ η hgrad x₀ v₀).2 := fun t ↦
  have hγ := ODE.hasDerivAt_globalSolution (velocityHeavyBallFlowField θ η gradf)
    (lipschitzWith_velocityHeavyBallFlowField θ η hgrad) (x₀, v₀) t
  ⟨(ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hγ,
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hγ⟩

/-- Global continuity of both components of `velocityHeavyBallFlowSol`. -/
theorem velocityHeavyBallFlowSol_continuous (θ η : ℝ) {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) (x₀ v₀ : E) :
    Continuous (velocityHeavyBallFlowSol θ η hgrad x₀ v₀).1 ∧
      Continuous (velocityHeavyBallFlowSol θ η hgrad x₀ v₀).2 :=
  have hc := ODE.continuous_globalSolution_apply (velocityHeavyBallFlowField θ η gradf)
    (lipschitzWith_velocityHeavyBallFlowField θ η hgrad) (x₀, v₀)
  ⟨continuous_fst.comp hc, continuous_snd.comp hc⟩

/-- Global existence and uniqueness of solutions to `IsVelocityHeavyBallFlow` on any Banach space.
-/
theorem existsUnique_isVelocityHeavyBallFlow (θ η : ℝ) {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) (x₀ v₀ : E) :
    ∃! p : (ℝ → E) × (ℝ → E),
      p.1 0 = x₀ ∧ p.2 0 = v₀ ∧ IsVelocityHeavyBallFlow θ η gradf p.1 p.2 := by
  refine ⟨velocityHeavyBallFlowSol θ η hgrad x₀ v₀,
    ⟨(velocityHeavyBallFlowSol_zero θ η hgrad x₀ v₀).1,
     (velocityHeavyBallFlowSol_zero θ η hgrad x₀ v₀).2,
     velocityHeavyBallFlowSol_isVelocityHeavyBallFlow θ η hgrad x₀ v₀⟩, ?_⟩
  rintro ⟨x, v⟩ ⟨hx₀, hv₀, hp⟩
  have heq := ODE.eq_globalSolution (velocityHeavyBallFlowField θ η gradf)
    (lipschitzWith_velocityHeavyBallFlowField θ η hgrad) fun t ↦ (hp t).1.prodMk (hp t).2
  rw [show (x 0, v 0) = (x₀, v₀) from Prod.ext hx₀ hv₀] at heq
  exact Prod.ext (funext fun t ↦ congrArg (fun f ↦ (f t).1) heq)
    (funext fun t ↦ congrArg (fun f ↦ (f t).2) heq)

/-- Global existence and uniqueness for the second-order heavy-ball ODE `IsHeavyBallFlow`. -/
theorem existsUnique_isHeavyBallFlow (θ η : ℝ) {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) (x₀ v₀ : E) :
    ∃! x : ℝ → E, x 0 = x₀ ∧ HasDerivAt x v₀ 0 ∧ IsHeavyBallFlow θ η gradf x := by
  obtain ⟨⟨x, v⟩, ⟨hx₀, hv₀, hflow⟩, huniq⟩ :=
    existsUnique_isVelocityHeavyBallFlow θ η hgrad x₀ v₀
  refine ⟨x, ⟨hx₀, hv₀ ▸ (hflow 0).1, isVelocityHeavyBallFlow_implies_isHeavyBallFlow hflow⟩, ?_⟩
  rintro y ⟨hy₀, hy'₀, hy⟩
  obtain ⟨w, hw⟩ := (isHeavyBallFlow_iff_exists_isVelocityHeavyBallFlow θ η gradf y).mp hy
  exact congrArg Prod.fst (huniq (y, w) ⟨hy₀, (hw 0).1.unique hy'₀, hw⟩)

end VelocityHeavyBallWellPosedness

/-! ### Global existence and uniqueness for the accelerated gradient flow -/

section AGDFlowWellPosedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global Lipschitz continuity of `agdFlowField` on `WithLp 2 (E × E)` from a Lipschitz gradient.
-/
theorem lipschitzWith_agdFlowField (μ : ℝ) {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) :
    LipschitzWith (4 + ‖μ⁻¹‖₊ * K) (agdFlowField μ gradf) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro p q
  have hsq_pq : ‖p - q‖ ^ 2 = ‖p.fst - q.fst‖ ^ 2 + ‖p.snd - q.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (p - q)
  have hfst_le : ‖p.fst - q.fst‖ ≤ ‖p - q‖ := by
    nlinarith [norm_nonneg (p - q), norm_nonneg (p.fst - q.fst), norm_nonneg (p.snd - q.snd)]
  have hsnd_le : ‖p.snd - q.snd‖ ≤ ‖p - q‖ := by
    nlinarith [norm_nonneg (p - q), norm_nonneg (p.fst - q.fst), norm_nonneg (p.snd - q.snd)]
  have h1 : ‖(agdFlowField μ gradf p - agdFlowField μ gradf q).fst‖ ≤ 2 * ‖p - q‖ := by
    rw [show (agdFlowField μ gradf p - agdFlowField μ gradf q).fst =
        (p.snd - q.snd) - (p.fst - q.fst) by simp only [WithLp.sub_fst, agdFlowField_fst]; abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have h2 : ‖(agdFlowField μ gradf p - agdFlowField μ gradf q).snd‖ ≤
      (2 + ‖μ⁻¹‖ * (K : ℝ)) * ‖p - q‖ := by
    rw [show (agdFlowField μ gradf p - agdFlowField μ gradf q).snd =
        ((p.fst - q.fst) - (p.snd - q.snd)) - μ⁻¹ • (gradf p.fst - gradf q.fst) by
      simp only [WithLp.sub_snd, agdFlowField_snd]; module]
    have hg : ‖gradf p.fst - gradf q.fst‖ ≤ (K : ℝ) * ‖p - q‖ :=
      ((lipschitzWith_iff_norm_sub_le.mp hgrad) p.fst q.fst).trans
        (mul_le_mul_of_nonneg_left hfst_le K.coe_nonneg)
    calc ‖((p.fst - q.fst) - (p.snd - q.snd)) - μ⁻¹ • (gradf p.fst - gradf q.fst)‖
        ≤ ‖(p.fst - q.fst) - (p.snd - q.snd)‖ + ‖μ⁻¹ • (gradf p.fst - gradf q.fst)‖ :=
          norm_sub_le _ _
      _ ≤ (‖p.fst - q.fst‖ + ‖p.snd - q.snd‖) + ‖μ⁻¹‖ * ‖gradf p.fst - gradf q.fst‖ := by
          rw [norm_smul]; gcongr; exact norm_sub_le _ _
      _ ≤ (2 + ‖μ⁻¹‖ * (K : ℝ)) * ‖p - q‖ := by nlinarith [norm_nonneg μ⁻¹]
  have hsq : ‖agdFlowField μ gradf p - agdFlowField μ gradf q‖ ^ 2 =
      ‖(agdFlowField μ gradf p - agdFlowField μ gradf q).fst‖ ^ 2 +
        ‖(agdFlowField μ gradf p - agdFlowField μ gradf q).snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  have hsum : ‖agdFlowField μ gradf p - agdFlowField μ gradf q‖ ≤
      ‖(agdFlowField μ gradf p - agdFlowField μ gradf q).fst‖ +
        ‖(agdFlowField μ gradf p - agdFlowField μ gradf q).snd‖ :=
    by nlinarith [norm_nonneg (agdFlowField μ gradf p - agdFlowField μ gradf q),
      norm_nonneg (agdFlowField μ gradf p - agdFlowField μ gradf q).fst,
      norm_nonneg (agdFlowField μ gradf p - agdFlowField μ gradf q).snd]
  calc ‖agdFlowField μ gradf p - agdFlowField μ gradf q‖
      ≤ 2 * ‖p - q‖ + (2 + ‖μ⁻¹‖ * (K : ℝ)) * ‖p - q‖ := by linarith
    _ = ((4 + ‖μ⁻¹‖₊ * K : ℝ≥0) : ℝ) * ‖p - q‖ := by push_cast; ring

/-- Forward-time uniqueness on `[0, ∞)` for the accelerated gradient ODE. -/
theorem eqOn_Ici_of_isAGDFlow_Ici {μ : ℝ} {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) {x₁ y₁ x₂ y₂ : ℝ → E}
    (h₁ : ∀ t ≥ (0 : ℝ), HasDerivAt x₁ (y₁ t - x₁ t) t ∧
      HasDerivAt y₁ (x₁ t - y₁ t - μ⁻¹ • gradf (x₁ t)) t)
    (h₂ : ∀ t ≥ (0 : ℝ), HasDerivAt x₂ (y₂ t - x₂ t) t ∧
      HasDerivAt y₂ (x₂ t - y₂ t - μ⁻¹ • gradf (x₂ t)) t)
    (hx₀ : x₁ 0 = x₂ 0) (hy₀ : y₁ 0 = y₂ 0) :
    ∀ t ≥ (0 : ℝ), x₁ t = x₂ t ∧ y₁ t = y₂ t := fun t ht ↦ by
  let L : E × E →L[ℝ] WithLp 2 (E × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap
  have hz₁ : ∀ s ≥ (0 : ℝ), HasDerivAt (fun r ↦ WithLp.toLp 2 (x₁ r, y₁ r))
      (agdFlowField μ gradf (WithLp.toLp 2 (x₁ s, y₁ s))) s := fun s hs ↦ by
    simpa [L, Function.comp_def, agdFlowField_apply] using
      L.hasFDerivAt.comp_hasDerivAt s ((h₁ s hs).1.prodMk (h₁ s hs).2)
  have hz₂ : ∀ s ≥ (0 : ℝ), HasDerivAt (fun r ↦ WithLp.toLp 2 (x₂ r, y₂ r))
      (agdFlowField μ gradf (WithLp.toLp 2 (x₂ s, y₂ s))) s := fun s hs ↦ by
    simpa [L, Function.comp_def, agdFlowField_apply] using
      L.hasFDerivAt.comp_hasDerivAt s ((h₂ s hs).1.prodMk (h₂ s hs).2)
  have hzt := (ODE_solution_unique (v := fun _ z ↦ agdFlowField μ gradf z)
    (fun _ ↦ lipschitzWith_agdFlowField μ hgrad)
    (fun s hs ↦ (hz₁ s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hz₁ s hs.1).hasDerivWithinAt)
    (fun s hs ↦ (hz₂ s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hz₂ s hs.1).hasDerivWithinAt)
    (congrArg (WithLp.toLp 2) (Prod.ext hx₀ hy₀))) (right_mem_Icc.mpr ht)
  exact ⟨congrArg (fun p : WithLp 2 (E × E) ↦ p.fst) hzt,
    congrArg (fun p : WithLp 2 (E × E) ↦ p.snd) hzt⟩

variable [CompleteSpace E]

/-- Canonical global solution `(x, y)` of the accelerated gradient ODE from `(x₀, y₀)`. -/
def agdFlowSol (μ : ℝ) {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) (x₀ y₀ : E) : (ℝ → E) × (ℝ → E) :=
  let γ := ODE.globalSolution (agdFlowField μ gradf)
    (lipschitzWith_agdFlowField μ hgrad) (WithLp.toLp 2 (x₀, y₀))
  (fun t ↦ (γ t).fst, fun t ↦ (γ t).snd)

/-- Initial values of `agdFlowSol` at `t = 0`. -/
theorem agdFlowSol_zero (μ : ℝ) {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) (x₀ y₀ : E) :
    (agdFlowSol μ hgrad x₀ y₀).1 0 = x₀ ∧ (agdFlowSol μ hgrad x₀ y₀).2 0 = y₀ :=
  have h0 := ODE.globalSolution_zero (agdFlowField μ gradf)
    (lipschitzWith_agdFlowField μ hgrad) (WithLp.toLp 2 (x₀, y₀))
  ⟨congrArg (fun p : WithLp 2 (E × E) ↦ p.fst) h0,
    congrArg (fun p : WithLp 2 (E × E) ↦ p.snd) h0⟩

/-- `agdFlowSol` satisfies `IsAGDFlow` globally on `ℝ`. -/
theorem agdFlowSol_isAGDFlow (μ : ℝ) {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) (x₀ y₀ : E) :
    IsAGDFlow μ gradf (agdFlowSol μ hgrad x₀ y₀).1 (agdFlowSol μ hgrad x₀ y₀).2 := fun t ↦
  have hγ := ODE.hasDerivAt_globalSolution (agdFlowField μ gradf)
    (lipschitzWith_agdFlowField μ hgrad) (WithLp.toLp 2 (x₀, y₀)) t
  ⟨(WithLp.fstL 2 ℝ E E).hasFDerivAt.comp_hasDerivAt t hγ,
    (WithLp.sndL 2 ℝ E E).hasFDerivAt.comp_hasDerivAt t hγ⟩

/-- Global continuity of both components of `agdFlowSol`. -/
theorem agdFlowSol_continuous (μ : ℝ) {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) (x₀ y₀ : E) :
    Continuous (agdFlowSol μ hgrad x₀ y₀).1 ∧ Continuous (agdFlowSol μ hgrad x₀ y₀).2 :=
  have hc := ODE.continuous_globalSolution_apply (agdFlowField μ gradf)
    (lipschitzWith_agdFlowField μ hgrad) (WithLp.toLp 2 (x₀, y₀))
  ⟨(WithLp.fstL 2 ℝ E E).continuous.comp hc, (WithLp.sndL 2 ℝ E E).continuous.comp hc⟩

/-- Global existence and uniqueness of solutions to `IsAGDFlow` on any Banach space. -/
theorem existsUnique_isAGDFlow (μ : ℝ) {gradf : E → E} {K : ℝ≥0}
    (hgrad : LipschitzWith K gradf) (x₀ y₀ : E) :
    ∃! p : (ℝ → E) × (ℝ → E), p.1 0 = x₀ ∧ p.2 0 = y₀ ∧ IsAGDFlow μ gradf p.1 p.2 := by
  refine ⟨agdFlowSol μ hgrad x₀ y₀,
    ⟨(agdFlowSol_zero μ hgrad x₀ y₀).1, (agdFlowSol_zero μ hgrad x₀ y₀).2,
     agdFlowSol_isAGDFlow μ hgrad x₀ y₀⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx₀, hy₀, hp⟩
  let L : E × E →L[ℝ] WithLp 2 (E × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap
  have hγ : ∀ t : ℝ, HasDerivAt (fun s ↦ WithLp.toLp 2 (x s, y s))
      (agdFlowField μ gradf (WithLp.toLp 2 (x t, y t))) t := fun t ↦ by
    simpa [L, Function.comp_def, agdFlowField_apply] using
      L.hasFDerivAt.comp_hasDerivAt t ((hp t).1.prodMk (hp t).2)
  have heq := ODE.eq_globalSolution (agdFlowField μ gradf)
    (lipschitzWith_agdFlowField μ hgrad) hγ
  rw [show (WithLp.toLp 2 (x 0, y 0) : WithLp 2 (E × E)) = WithLp.toLp 2 (x₀, y₀) from
    congrArg (WithLp.toLp 2) (Prod.ext hx₀ hy₀)] at heq
  exact Prod.ext
    (funext fun t ↦ congrArg (fun f : ℝ → WithLp 2 (E × E) ↦ (f t).fst) heq)
    (funext fun t ↦ congrArg (fun f : ℝ → WithLp 2 (E × E) ↦ (f t).snd) heq)

end AGDFlowWellPosedness

/-! ### Hilbert-space `HasLipschitzGrad` well-posedness and unconditional decay -/

section HilbertUnconditionalDecay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every `L`-smooth potential has a globally `⟨L, hsmooth.nonneg⟩`-Lipschitz gradient field. -/
theorem lipschitzWith_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) :
    LipschitzWith ⟨L, hsmooth.nonneg⟩ gradf :=
  lipschitzWith_iff_norm_sub_le.mpr hsmooth.lipschitz

private lemma quad_norm_le_agdLyapunov {μ : ℝ} {f : H → ℝ} {gradf : H → H} {xStar : H}
    (hf : StrongConvexOn univ μ f) (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar)
    (hmin : IsMinOn f univ xStar) (x y : H) :
    (μ / 2) * (‖x - xStar‖ ^ 2 + ‖y - xStar‖ ^ 2) ≤ agdLyapunov μ f xStar x y := by
  rw [agdLyapunov_eq_bregmanDivergence_add_of_isMinOn μ hxStar hmin x y]
  have hbd := half_mul_norm_sub_sq_le_bregmanDivergence hf hxStar x
  rw [norm_sub_rev xStar x] at hbd
  linarith

variable [CompleteSpace H]

/-- Global existence and uniqueness for `IsAGDFlow` from `TauCeti.HasLipschitzGrad`. -/
theorem existsUnique_isAGDFlow_of_hasLipschitzGrad (μ : ℝ) {L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (x₀ y₀ : H) :
    ∃! p : (ℝ → H) × (ℝ → H), p.1 0 = x₀ ∧ p.2 0 = y₀ ∧ IsAGDFlow μ gradf p.1 p.2 :=
  existsUnique_isAGDFlow μ (lipschitzWith_of_hasLipschitzGrad hsmooth) x₀ y₀

/-- Global existence and uniqueness for `IsVelocityHeavyBallFlow` from `TauCeti.HasLipschitzGrad`.
-/
theorem existsUnique_isVelocityHeavyBallFlow_of_hasLipschitzGrad (θ η : ℝ) {L : ℝ} {f : H → ℝ}
    {gradf : H → H} (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (x₀ v₀ : H) :
    ∃! p : (ℝ → H) × (ℝ → H),
      p.1 0 = x₀ ∧ p.2 0 = v₀ ∧ IsVelocityHeavyBallFlow θ η gradf p.1 p.2 :=
  existsUnique_isVelocityHeavyBallFlow θ η (lipschitzWith_of_hasLipschitzGrad hsmooth) x₀ v₀

/-- Global existence and uniqueness for `IsHeavyBallFlow` from `TauCeti.HasLipschitzGrad`. -/
theorem existsUnique_isHeavyBallFlow_of_hasLipschitzGrad (θ η : ℝ) {L : ℝ} {f : H → ℝ}
    {gradf : H → H} (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (x₀ v₀ : H) :
    ∃! x : ℝ → H, x 0 = x₀ ∧ HasDerivAt x v₀ 0 ∧ IsHeavyBallFlow θ η gradf x :=
  existsUnique_isHeavyBallFlow θ η (lipschitzWith_of_hasLipschitzGrad hsmooth) x₀ v₀

/-- Exponential Lyapunov decay for the canonical global solution `agdFlowSol`. -/
theorem agdFlowSol_exp_decay {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (xStar x₀ y₀ : H) :
    let p := agdFlowSol μ (lipschitzWith_of_hasLipschitzGrad hsmooth) x₀ y₀
    ∀ t ≥ (0 : ℝ), agdLyapunov μ f xStar (p.1 t) (p.2 t) ≤
      Real.exp (-t) * agdLyapunov μ f xStar x₀ y₀ := fun t ht ↦ by
  have h0 := agdFlowSol_zero μ (lipschitzWith_of_hasLipschitzGrad hsmooth) x₀ y₀
  simpa [h0.1, h0.2] using agdFlow_exp_decay hμ hf hsmooth.hasFDerivAt xStar
    (agdFlowSol_isAGDFlow μ (lipschitzWith_of_hasLipschitzGrad hsmooth) x₀ y₀) t ht

/-- Unconditional global existence, uniqueness, and exponential Lyapunov and norm decay for
`IsAGDFlow` from arbitrary initial states `(x₀, y₀)` on any real Hilbert space. -/
theorem agdFlow_unconditional_exp_decay {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (x₀ y₀ : H) :
    ∃! xStar : H, IsMinOn f univ xStar ∧
      ∃! p : (ℝ → H) × (ℝ → H),
        p.1 0 = x₀ ∧ p.2 0 = y₀ ∧ IsAGDFlow μ gradf p.1 p.2 ∧
        ∀ t ≥ (0 : ℝ),
          agdLyapunov μ f xStar (p.1 t) (p.2 t) ≤
            Real.exp (-t) * agdLyapunov μ f xStar x₀ y₀ ∧
          (μ / 2) * (‖p.1 t - xStar‖ ^ 2 + ‖p.2 t - xStar‖ ^ 2) ≤
            Real.exp (-t) * agdLyapunov μ f xStar x₀ y₀ := by
  obtain ⟨xStar, hmin, huniqMin⟩ :=
    existsUnique_isMinOn_of_strongConvexOn_of_hasFDerivAt hμ hf hsmooth.hasFDerivAt
  obtain ⟨p, ⟨hp1, hp2, hflow⟩, huniqFlow⟩ :=
    existsUnique_isAGDFlow_of_hasLipschitzGrad μ hsmooth x₀ y₀
  refine ⟨xStar, ⟨hmin, p, ⟨hp1, hp2, hflow, fun t ht ↦ ?_⟩,
    fun q ⟨hq1, hq2, hqflow, _⟩ ↦ huniqFlow q ⟨hq1, hq2, hqflow⟩⟩,
    fun y ⟨hymin, _⟩ ↦ huniqMin y hymin⟩
  have hE : agdLyapunov μ f xStar (p.1 t) (p.2 t) ≤
      Real.exp (-t) * agdLyapunov μ f xStar x₀ y₀ := by
    simpa [hp1, hp2] using agdFlow_exp_decay hμ hf hsmooth.hasFDerivAt xStar hflow t ht
  exact ⟨hE, (quad_norm_le_agdLyapunov hf (hsmooth.hasFDerivAt xStar) hmin (p.1 t) (p.2 t)).trans
    hE⟩

/-- Unconditional global existence, uniqueness, and exponential Lyapunov and norm decay for
`IsVelocityHeavyBallFlow 2 μ⁻¹ gradf` from arbitrary initial states `(x₀, v₀)`. -/
theorem velocityHeavyBallFlow_unconditional_exp_decay {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (x₀ v₀ : H) :
    ∃! xStar : H, IsMinOn f univ xStar ∧
      ∃! p : (ℝ → H) × (ℝ → H),
        p.1 0 = x₀ ∧ p.2 0 = v₀ ∧ IsVelocityHeavyBallFlow 2 μ⁻¹ gradf p.1 p.2 ∧
        ∀ t ≥ (0 : ℝ),
          agdLyapunov μ f xStar (p.1 t) (p.1 t + p.2 t) ≤
            Real.exp (-t) * agdLyapunov μ f xStar x₀ (x₀ + v₀) ∧
          (μ / 2) * (‖p.1 t - xStar‖ ^ 2 + ‖p.1 t + p.2 t - xStar‖ ^ 2) ≤
            Real.exp (-t) * agdLyapunov μ f xStar x₀ (x₀ + v₀) := by
  obtain ⟨xStar, hmin, huniqMin⟩ :=
    existsUnique_isMinOn_of_strongConvexOn_of_hasFDerivAt hμ hf hsmooth.hasFDerivAt
  obtain ⟨p, ⟨hp1, hp2, hflow⟩, huniqFlow⟩ :=
    existsUnique_isVelocityHeavyBallFlow_of_hasLipschitzGrad 2 μ⁻¹ hsmooth x₀ v₀
  have hagd : IsAGDFlow μ gradf p.1 (fun t ↦ p.1 t + p.2 t) :=
    (isAGDFlow_iff_isVelocityHeavyBallFlow μ gradf p.1 p.2).mpr hflow
  refine ⟨xStar, ⟨hmin, p, ⟨hp1, hp2, hflow, fun t ht ↦ ?_⟩,
    fun q ⟨hq1, hq2, hqflow, _⟩ ↦ huniqFlow q ⟨hq1, hq2, hqflow⟩⟩,
    fun y ⟨hymin, _⟩ ↦ huniqMin y hymin⟩
  have hE : agdLyapunov μ f xStar (p.1 t) (p.1 t + p.2 t) ≤
      Real.exp (-t) * agdLyapunov μ f xStar x₀ (x₀ + v₀) := by
    simpa [hp1, hp2] using agdFlow_exp_decay hμ hf hsmooth.hasFDerivAt xStar hagd t ht
  exact ⟨hE, (quad_norm_le_agdLyapunov hf (hsmooth.hasFDerivAt xStar) hmin
    (p.1 t) (p.1 t + p.2 t)).trans hE⟩

/-- Unconditional global existence, uniqueness, and exponential Lyapunov and norm decay for
`IsHeavyBallFlow 2 μ⁻¹ gradf` from arbitrary initial position and velocity `(x₀, v₀)`. -/
theorem heavyBallFlow_unconditional_exp_decay {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (x₀ v₀ : H) :
    ∃! xStar : H, IsMinOn f univ xStar ∧
      ∃! x : ℝ → H,
        x 0 = x₀ ∧ HasDerivAt x v₀ 0 ∧ IsHeavyBallFlow 2 μ⁻¹ gradf x ∧
        ∀ t ≥ (0 : ℝ),
          agdLyapunov μ f xStar (x t) (x t + deriv x t) ≤
            Real.exp (-t) * agdLyapunov μ f xStar x₀ (x₀ + v₀) ∧
          (μ / 2) * (‖x t - xStar‖ ^ 2 + ‖x t + deriv x t - xStar‖ ^ 2) ≤
            Real.exp (-t) * agdLyapunov μ f xStar x₀ (x₀ + v₀) := by
  obtain ⟨xStar, hmin, huniqMin⟩ :=
    existsUnique_isMinOn_of_strongConvexOn_of_hasFDerivAt hμ hf hsmooth.hasFDerivAt
  obtain ⟨⟨x, v⟩, ⟨hx₀, hv₀, hflow⟩, _⟩ :=
    existsUnique_isVelocityHeavyBallFlow_of_hasLipschitzGrad 2 μ⁻¹ hsmooth x₀ v₀
  dsimp only at hx₀ hv₀
  obtain ⟨_, _, huniqHB⟩ := existsUnique_isHeavyBallFlow_of_hasLipschitzGrad 2 μ⁻¹ hsmooth x₀ v₀
  have hagd : IsAGDFlow μ gradf x (fun t ↦ x t + v t) :=
    (isAGDFlow_iff_isVelocityHeavyBallFlow μ gradf x v).mpr hflow
  have hxHB : x 0 = x₀ ∧ HasDerivAt x v₀ 0 ∧ IsHeavyBallFlow 2 μ⁻¹ gradf x :=
    ⟨hx₀, hv₀ ▸ (hflow 0).1, isVelocityHeavyBallFlow_implies_isHeavyBallFlow hflow⟩
  refine ⟨xStar, ⟨hmin, x, ⟨hxHB.1, hxHB.2.1, hxHB.2.2, fun t ht ↦ ?_⟩,
    fun y ⟨hy₀, hy'₀, hyHB, _⟩ ↦ (huniqHB y ⟨hy₀, hy'₀, hyHB⟩).trans (huniqHB x hxHB).symm⟩,
    fun y ⟨hymin, _⟩ ↦ huniqMin y hymin⟩
  have hE : agdLyapunov μ f xStar (x t) (x t + deriv x t) ≤
      Real.exp (-t) * agdLyapunov μ f xStar x₀ (x₀ + v₀) := by
    rw [(hflow t).1.deriv]
    simpa [hx₀, hv₀] using agdFlow_exp_decay hμ hf hsmooth.hasFDerivAt xStar hagd t ht
  exact ⟨hE, (quad_norm_le_agdLyapunov hf (hsmooth.hasFDerivAt xStar) hmin
    (x t) (x t + deriv x t)).trans hE⟩

end HilbertUnconditionalDecay

/-! ### Non-degenerate two-dimensional witness -/

section NontrivialWitness

private def witnessObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * (x 0) ^ 2 + 2 * (x 1) ^ 2 - x 0 - 4 * x 1

private def witnessGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0 - 1, 4 * x 1 - 4]

private lemma witness_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma witness_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt witnessObj (innerSL ℝ (witnessGrad x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp_rw [show ∀ h : EuclideanSpace ℝ (Fin 2),
      witnessObj (x + h) - witnessObj x - innerSL ℝ (witnessGrad x) h =
        (1 / 2) * (h 0) ^ 2 + 2 * (h 1) ^ 2 from fun h ↦ by
    simp only [witnessObj, witnessGrad, PiLp.add_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; ring]
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
    (by positivity : 0 < c / 2)] with h hh
  rw [mem_ball_zero_iff] at hh
  have hnorm : (h 0) ^ 2 + (h 1) ^ 2 = ‖h‖ ^ 2 := (witness_norm_sq h).symm
  have habs : |(1 / 2) * (h 0) ^ 2 + 2 * (h 1) ^ 2| ≤ 2 * (‖h‖ * ‖h‖) := by
    rw [abs_of_nonneg (by positivity), ← sq]; nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)]
  rw [Real.norm_eq_abs]; nlinarith [norm_nonneg h, hh]

private lemma witness_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 4 witnessObj witnessGrad := by
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, witness_hasFDerivAt, fun x y ↦ ?_⟩
  have hsq : ‖witnessGrad x - witnessGrad y‖ ^ 2 ≤ (4 * ‖x - y‖) ^ 2 := by
    rw [witness_norm_sq, mul_pow, witness_norm_sq]
    simp only [PiLp.sub_apply, witnessGrad, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  nlinarith [norm_nonneg (witnessGrad x - witnessGrad y), norm_nonneg (x - y)]

private lemma witness_strongConvexOn : StrongConvexOn univ 1 witnessObj := by
  rw [strongConvexOn_univ_iff_bregmanDivergence_ge witness_hasFDerivAt]
  intro x y
  rw [bregmanDivergence_eq_sub_inner (witness_hasFDerivAt x) y, witness_norm_sq]
  simp only [witnessObj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    PiLp.sub_apply, witnessGrad, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
  nlinarith [sq_nonneg (y 1 - x 1)]

/-- Non-degenerate anisotropic 2D witness exercising `agdFlow_unconditional_exp_decay` and
`velocityHeavyBallFlow_unconditional_exp_decay` on `f(x) = (1/2) x₀² + 2 x₁² - x₀ - 4 x₁`
(`μ = 1`, `L = 4`, unique minimizer `xStar = (1, 1) ≠ 0`, `x₀ = 0 ≠ xStar`, `y₀ = (1, -1) ≠ x₀`)
with strictly positive initial Lyapunov energy `9 / 2`. -/
theorem exists_nontrivial_agdFlow_and_velocityHB_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 2) * (x 0) ^ 2 + 2 * (x 1) ^ 2 - x 0 - 4 * x 1
    let gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[x 0 - 1, 4 * x 1 - 4]
    let xStar : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let y₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -1]
    xStar ≠ 0 ∧ x₀ ≠ xStar ∧ y₀ ≠ x₀ ∧ 0 < agdLyapunov 1 f xStar x₀ y₀ ∧ IsMinOn f univ xStar ∧
      (∃! p : (ℝ → EuclideanSpace ℝ (Fin 2)) × (ℝ → EuclideanSpace ℝ (Fin 2)),
        p.1 0 = x₀ ∧ p.2 0 = y₀ ∧ IsAGDFlow 1 gradf p.1 p.2 ∧
        ∀ t ≥ (0 : ℝ),
          agdLyapunov 1 f xStar (p.1 t) (p.2 t) ≤
            Real.exp (-t) * agdLyapunov 1 f xStar x₀ y₀ ∧
          (1 / 2) * (‖p.1 t - xStar‖ ^ 2 + ‖p.2 t - xStar‖ ^ 2) ≤
            Real.exp (-t) * agdLyapunov 1 f xStar x₀ y₀) ∧
      (∃! p : (ℝ → EuclideanSpace ℝ (Fin 2)) × (ℝ → EuclideanSpace ℝ (Fin 2)),
        p.1 0 = x₀ ∧ p.2 0 = y₀ ∧ IsVelocityHeavyBallFlow 2 (1 : ℝ)⁻¹ gradf p.1 p.2 ∧
        ∀ t ≥ (0 : ℝ),
          agdLyapunov 1 f xStar (p.1 t) (p.1 t + p.2 t) ≤
            Real.exp (-t) * agdLyapunov 1 f xStar x₀ (x₀ + y₀) ∧
          (1 / 2) * (‖p.1 t - xStar‖ ^ 2 + ‖p.1 t + p.2 t - xStar‖ ^ 2) ≤
            Real.exp (-t) * agdLyapunov 1 f xStar x₀ (x₀ + y₀)) := by
  intro f gradf xStar x₀ y₀
  have hmin : IsMinOn f univ xStar := fun x _ ↦ by
    change witnessObj xStar ≤ witnessObj x
    simp only [witnessObj, xStar, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 1)]
  have huniq : ∀ z, IsMinOn witnessObj univ z → z = xStar := by
    obtain ⟨w, _, hw⟩ := existsUnique_isMinOn_of_strongConvexOn_of_hasFDerivAt
      (by norm_num : (0 : ℝ) < 1) witness_strongConvexOn witness_hasFDerivAt
    exact fun z hz ↦ (hw z hz).trans (hw xStar hmin).symm
  have hxStar_ne : xStar ≠ 0 :=
    fun h ↦ by simpa [xStar] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hy₀_ne : y₀ ≠ x₀ :=
    fun h ↦ by simpa [y₀, x₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hEpos : 0 < agdLyapunov 1 f xStar x₀ y₀ := by
    rw [agdLyapunov_def, witness_norm_sq]
    simp only [f, xStar, x₀, y₀, PiLp.zero_apply, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  obtain ⟨z₁, ⟨hz₁_min, hagd⟩, _⟩ := agdFlow_unconditional_exp_decay
    (by norm_num : (0 : ℝ) < 1) witness_strongConvexOn witness_hasLipschitzGrad x₀ y₀
  obtain ⟨z₂, ⟨hz₂_min, hvhb⟩, _⟩ := velocityHeavyBallFlow_unconditional_exp_decay
    (by norm_num : (0 : ℝ) < 1) witness_strongConvexOn witness_hasLipschitzGrad x₀ y₀
  rw [huniq z₁ hz₁_min] at hagd; rw [huniq z₂ hz₂_min] at hvhb
  exact ⟨hxStar_ne, Ne.symm hxStar_ne, hy₀_ne, hEpos, hmin, hagd, hvhb⟩

end NontrivialWitness
end Papers.arxiv_2406_09772
