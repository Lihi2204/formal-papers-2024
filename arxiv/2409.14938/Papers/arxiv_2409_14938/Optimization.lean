module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmela Scalone, Lukas Einkemmer, Jonas
   Kusch, Ryan G. McClarren, "A Multi-fidelity Adaptive Dynamical Low-Rank Based Optimization
   Algorithm for Fission Criticality Problems", arXiv:2409.14938,
   https://arxiv.org/abs/2409.14938, DOI: https://doi.org/10.1007/s10915-025-02907-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14938.MultigroupDiffusion
public import Papers.arxiv_2409_14938.LowRankPower
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import PaperLib.Optimization.BoxProjection.ExtendedBox

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Criticality Distance Optimization, Armijo Backtracking, and Rank-Adaptive Algorithms 2–3

Formalization of Section 4 (*Optimization*) of Scalone, Einkemmer, Kusch, and McClarren (2025),
*A Multi-fidelity Adaptive Dynamical Low-Rank Based Optimization Algorithm for Fission Criticality
Problems* (`arXiv:2409.14938`, `template.tex`, lines 572–636):

1. **Criticality distance objective**: `critObjective`, `critUnitObjective`,
   nonnegativity, zero-characterization, global optimality on any feasible set `S` at
   `kEff αStar = kStar`, and Fréchet differentiability away from `kEff α = kStar`.
2. **Forward finite-difference gradient approximation (Algorithm 2)**: `fdPartialDeriv` and
   `fdGrad`, with sharp coordinate error `|fdPartialDeriv f α δ i - g α i| ≤ (L / 2) * |δ|` and
   Euclidean norm error `‖fdGrad f α δ - g α‖ ≤ Real.sqrt n * (L / 2) * |δ|`.
3. **Armijo backtracking line search (Algorithm 2)**: `armijoLineObj`, bridge to
   `Optimization.SatisfiesArmijo` and `Optimization.backtrackArmijoExp`, finite backtracking
   termination (`exists_armijo_backtrack_step`), strict decrease, and quadratic smoothness step
   lower bound (`armijo_quad_step_lower_bound`).
4. **Nonnegative orthant box projection (`\alpha_1, \dots, \alpha_n \geq 0`)**: `nonnegOrthant`
   and `projNonnegOrthant` built on `BoxProjection.extendedBox` and
   `BoxProjection.extendedEuclideanBoxProj`, positive-part formula `max (x i) 0`,
   nonexpansiveness, variational inequality descent, and KKT stationarity equivalence.
5. **Errata 4a & 4b disproofs and Repaired Algorithms 2 & 3**: counterexamples refuting the
   inverted outer `while` guard `f < tol` (Erratum 4a) and parameter re-initialization /
   unprojected steps (Erratum 4b), paired with repaired `projectedArmijoStep` and
   `rankAdaptiveOptStage` preserving `nonnegOrthant n`, growing rank `r₀ + m * κ`, decaying
   tolerance `ρ ^ m * tol₀`, terminating in finitely many stages, and instantiated on `Fin 2`.

## Source correspondence

Corresponds to `template.tex`, Section 4 (`Optimization`):
`\label{optpb}` (ll. 577–582), Algorithm 2 `\label{algorithm2}` (ll. 591–613), and Algorithm 3
`\label{algorithm3}` (ll. 621–635).

## Formalization Notes

1. **Erratum 4a (`template.tex`, l. 626)**: Algorithm 3 writes `\While{$f < tol$}` instead of
   `f > tol`, terminating immediately before any rank adaptation whenever `f ≥ tol`
   (`erratum4a_inverted_while_guard_false`).
2. **Erratum 4b (`template.tex`, ll. 599, 605, 629, 632)**: Algorithm 3 line 629 resets
   `α_i = α_i^0` instead of warm-starting `α^0 ← α`, and Algorithm 2 lines 599 and 605 take
   unprojected steps `α_i^0 - h ∇_{α_i} f_0` that can leave `nonnegOrthant n`
   (`erratum4b_reinit_and_unprojected_false`).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2409_14938

/-! ### 1. Criticality distance objective -/

section CriticalityObjective

/-- Criticality distance objective `f(α) = |kEff α - kStar|` from Eq. `\eqref{optpb}`
(`template.tex`, line 581). -/
@[expose] def critObjective {E : Type*} (kEff : E → ℝ) (kStar : ℝ) (α : E) : ℝ :=
  |kEff α - kStar|

/-- Definitional unfolding of `critObjective`. -/
theorem critObjective_def {E : Type*} (kEff : E → ℝ) (kStar : ℝ) (α : E) :
    critObjective kEff kStar α = |kEff α - kStar| := rfl

@[simp, grind =]
theorem critObjective_apply {E : Type*} (kEff : E → ℝ) (kStar : ℝ) (α : E) :
    critObjective kEff kStar α = |kEff α - kStar| := rfl

/-- Unit-criticality distance objective `|kEff α - 1|` (`kStar = 1`, `template.tex`, line 582). -/
@[expose] def critUnitObjective {E : Type*} (kEff : E → ℝ) (α : E) : ℝ :=
  critObjective kEff 1 α

/-- Definitional unfolding of `critUnitObjective`. -/
theorem critUnitObjective_def {E : Type*} (kEff : E → ℝ) (α : E) :
    critUnitObjective kEff α = |kEff α - 1| := rfl

@[simp, grind =]
theorem critUnitObjective_apply {E : Type*} (kEff : E → ℝ) (α : E) :
    critUnitObjective kEff α = |kEff α - 1| := rfl

/-- The criticality distance objective is everywhere nonnegative. -/
theorem critObjective_nonneg {E : Type*} (kEff : E → ℝ) (kStar : ℝ) (α : E) :
    0 ≤ critObjective kEff kStar α :=
  abs_nonneg _

/-- `critObjective kEff kStar α = 0` if and only if `kEff α = kStar`. -/
theorem critObjective_eq_zero_iff {E : Type*} (kEff : E → ℝ) (kStar : ℝ) (α : E) :
    critObjective kEff kStar α = 0 ↔ kEff α = kStar := by
  rw [critObjective_apply, abs_eq_zero, sub_eq_zero]

/-- Any feasible point `αStar ∈ S` achieving `kEff αStar = kStar` globally minimizes
`critObjective kEff kStar` over `S`. -/
theorem critObjective_le_of_eq {E : Type*} {kEff : E → ℝ} {kStar : ℝ} {S : Set E}
    {αStar α : E} (_hmem : αStar ∈ S) (heq : kEff αStar = kStar) (_hα : α ∈ S) :
    critObjective kEff kStar αStar ≤ critObjective kEff kStar α := by
  rw [(critObjective_eq_zero_iff kEff kStar αStar).mpr heq]
  exact critObjective_nonneg kEff kStar α

/-- Fréchet differentiability of `critObjective kEff kStar` on the supercritical locus
`kStar < kEff α`. -/
theorem hasFDerivAt_critObjective_of_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {kEff : E → ℝ} {kStar : ℝ} {α : E} {dk : E →L[ℝ] ℝ}
    (hk : HasFDerivAt kEff dk α) (hgt : kStar < kEff α) :
    HasFDerivAt (critObjective kEff kStar) dk α := by
  refine (hk.sub_const kStar).congr_of_eventuallyEq ?_
  filter_upwards [hk.continuousAt.eventually (Ioi_mem_nhds hgt)] with x hx
  rw [critObjective_apply, abs_of_pos (sub_pos.mpr hx)]

/-- Fréchet differentiability of `critObjective kEff kStar` on the subcritical locus
`kEff α < kStar`. -/
theorem hasFDerivAt_critObjective_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {kEff : E → ℝ} {kStar : ℝ} {α : E} {dk : E →L[ℝ] ℝ}
    (hk : HasFDerivAt kEff dk α) (hlt : kEff α < kStar) :
    HasFDerivAt (critObjective kEff kStar) (-dk) α := by
  refine (hk.sub_const kStar).neg.congr_of_eventuallyEq ?_
  filter_upwards [hk.continuousAt.eventually (Iio_mem_nhds hlt)] with x hx
  simp only [Pi.neg_apply, critObjective_apply, abs_of_neg (sub_neg.mpr hx), neg_sub]

end CriticalityObjective

/-! ### 2. Forward finite-difference gradient approximation (Algorithm 2) -/

section FiniteDifferenceGradient

/-- Forward finite-difference partial derivative `(f(α + δ e_i) - f(α)) / δ` (`template.tex`,
Algorithm 2, line 598). -/
@[expose] noncomputable def fdPartialDeriv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (i : Fin n) : ℝ :=
  (f (α + δ • EuclideanSpace.single i 1) - f α) / δ

/-- Definitional unfolding of `fdPartialDeriv`. -/
theorem fdPartialDeriv_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (i : Fin n) :
    fdPartialDeriv f α δ i = (f (α + δ • EuclideanSpace.single i 1) - f α) / δ := rfl

@[simp, grind =]
theorem fdPartialDeriv_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (i : Fin n) :
    fdPartialDeriv f α δ i = (f (α + δ • EuclideanSpace.single i 1) - f α) / δ := rfl

/-- Forward finite-difference gradient vector in `EuclideanSpace ℝ (Fin n)` (`template.tex`,
Algorithm 2, line 598). -/
@[expose] noncomputable def fdGrad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fdPartialDeriv f α δ)

/-- Definitional unfolding of `fdGrad`. -/
theorem fdGrad_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    fdGrad f α δ = WithLp.toLp 2 (fdPartialDeriv f α δ) := rfl

@[simp, grind =]
theorem fdGrad_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (i : Fin n) :
    fdGrad f α δ i = fdPartialDeriv f α δ i := rfl

private lemma inner_single_one_eq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    inner ℝ v (EuclideanSpace.single i (1 : ℝ)) = v i := by
  simp [EuclideanSpace.single, PiLp.inner_apply, PiLp.single_apply]

private lemma norm_single_one_eq {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

private lemma abs_fd_remainder_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (_hL : 0 ≤ L) (α : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (i : Fin n) :
    |f (α + δ • EuclideanSpace.single i 1) - f α - (g α i) * δ| ≤ (L / 2) * δ ^ 2 := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have he_norm : ‖e‖ = 1 := norm_single_one_eq i
  let ψ : ℝ → ℝ := fun t ↦ f (α + t • e) - (g α i) * t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (g (α + t • e) i - g α i) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ α + s • e) e t := by
      simpa using ((hasDerivAt_id' t).smul_const e).const_add α
    have hc := (hf (α + t • e)).comp_hasDerivAt t hline
    simp only [Function.comp_def, innerSL_apply_apply] at hc
    rw [inner_single_one_eq _ i] at hc
    exact hc.sub (by simpa using (hasDerivAt_id' t).const_mul (g α i))
  have hquad : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2) (L * t) t := by
    intro t
    have hp := (hasDerivAt_pow 2 t).const_mul (L / 2)
    have hring : (L / 2) * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) = L * t := by ring
    exact hring ▸ hp
  have hbound : ∀ t : ℝ, |g (α + t • e) i - g α i| ≤ L * |t| := fun t ↦
    calc |g (α + t • e) i - g α i|
      _ ≤ ‖g (α + t • e) - g α‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g (α + t • e) - g α) i
      _ ≤ L * ‖(α + t • e) - α‖ := hg _ _
      _ = L * |t| := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
  rcases le_total 0 δ with hδ | hδ
  · have hup := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ)
      (fun t _ ↦ ((hquad t).sub (hψ_deriv t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hquad t).sub (hψ_deriv t)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := (interior_Icc (a := (0 : ℝ)) (b := δ) ▸ ht).1.le
        have hb := (abs_le.mp (hbound t)).2; rw [abs_of_nonneg ht0] at hb; linarith))
      ⟨le_rfl, hδ⟩ ⟨hδ, le_rfl⟩ hδ
    have hlo := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ)
      (fun t _ ↦ ((hψ_deriv t).add (hquad t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hψ_deriv t).add (hquad t)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := (interior_Icc (a := (0 : ℝ)) (b := δ) ▸ ht).1.le
        have hb := (abs_le.mp (hbound t)).1; rw [abs_of_nonneg ht0] at hb; linarith))
      ⟨le_rfl, hδ⟩ ⟨hδ, le_rfl⟩ hδ
    dsimp only [Pi.sub_apply, Pi.add_apply, ψ] at hup hlo
    simp only [zero_smul, add_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hup hlo
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hup := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc δ 0)
      (fun t _ ↦ ((hψ_deriv t).sub (hquad t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hψ_deriv t).sub (hquad t)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht0 : t ≤ 0 := (interior_Icc (a := δ) (b := (0 : ℝ)) ▸ ht).2.le
        have hb := (abs_le.mp (hbound t)).1; rw [abs_of_nonpos ht0] at hb; linarith))
      ⟨le_rfl, hδ⟩ ⟨hδ, le_rfl⟩ hδ
    have hlo := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc δ 0)
      (fun t _ ↦ (((hquad t).neg).sub (hψ_deriv t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ (((hquad t).neg).sub (hψ_deriv t)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht0 : t ≤ 0 := (interior_Icc (a := δ) (b := (0 : ℝ)) ▸ ht).2.le
        have hb := (abs_le.mp (hbound t)).2; rw [abs_of_nonpos ht0] at hb; linarith))
      ⟨le_rfl, hδ⟩ ⟨hδ, le_rfl⟩ hδ
    dsimp only [Pi.sub_apply, Pi.neg_apply, ψ] at hup hlo
    simp only [zero_smul, add_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hup hlo
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **First-order forward finite-difference coordinate error bound**: if `f` has `L`-Lipschitz
gradient `g`, then `|fdPartialDeriv f α δ i - g α i| ≤ (L / 2) * |δ|` for every `δ ≠ 0`. -/
theorem abs_fdPartialDeriv_sub_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (α : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : δ ≠ 0) (i : Fin n) :
    |fdPartialDeriv f α δ i - g α i| ≤ (L / 2) * |δ| := by
  have hδ_pos : 0 < |δ| := abs_pos.mpr hδ
  have hL : 0 ≤ L := by
    have h1 := hg (α + δ • EuclideanSpace.single i 1) α
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_single_one_eq, mul_one] at h1
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) hδ_pos
  have hrem := abs_fd_remainder_le hf hg hL α δ i
  have hquot : fdPartialDeriv f α δ i - g α i =
      (f (α + δ • EuclideanSpace.single i 1) - f α - g α i * δ) / δ := by
    rw [fdPartialDeriv_apply]; field_simp [hδ]
  rw [hquot, abs_div, div_le_iff₀ hδ_pos]
  calc |f (α + δ • EuclideanSpace.single i 1) - f α - g α i * δ|
    _ ≤ (L / 2) * δ ^ 2 := hrem
    _ = (L / 2) * |δ| * |δ| := by rw [← sq_abs δ]; ring

/-- **Euclidean norm forward finite-difference gradient error bound**:
`‖fdGrad f α δ - g α‖ ≤ Real.sqrt n * (L / 2) * |δ|` for `L`-Lipschitz gradient `g`. -/
theorem norm_fdGrad_sub_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hL : 0 ≤ L) (α : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : δ ≠ 0) :
    ‖fdGrad f α δ - g α‖ ≤ Real.sqrt n * (L / 2) * |δ| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ i : Fin n, (fdGrad f α δ - g α).ofLp i ^ 2 ≤
      ∑ _i : Fin n, ((L / 2) * |δ|) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs ((fdGrad f α δ - g α).ofLp i), PiLp.sub_apply, fdGrad_apply]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_fdPartialDeriv_sub_le hf hg α hδ i) 2
  refine hsum.trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

end FiniteDifferenceGradient

/-! ### 3. Armijo backtracking line search (Algorithm 2) -/

section ArmijoBacktracking

/-- Scalar backtracking objective `φ(t) = f(x + (t * h₀) • d)` along direction `d` with initial
step `h₀` (`template.tex`, Algorithm 2, lines 603–607). -/
@[expose] def armijoLineObj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x d : E) (h₀ : ℝ) : ℝ → ℝ :=
  fun t ↦ f (x + (t * h₀) • d)

/-- Definitional unfolding of `armijoLineObj`. -/
theorem armijoLineObj_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x d : E) (h₀ : ℝ) :
    armijoLineObj f x d h₀ = fun t ↦ f (x + (t * h₀) • d) := rfl

@[simp, grind =]
theorem armijoLineObj_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x d : E) (h₀ t : ℝ) :
    armijoLineObj f x d h₀ t = f (x + (t * h₀) • d) := rfl

/-- Derivative of `armijoLineObj f x d h₀` at `t = 0`. -/
theorem hasDerivAt_armijoLineObj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x d : E} {f' : E →L[ℝ] ℝ} (hf : HasFDerivAt f f' x) (h₀ : ℝ) :
    HasDerivAt (armijoLineObj f x d h₀) (h₀ * f' d) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + (t * h₀) • d) (h₀ • d) 0 := by
    have hm : HasDerivAt (fun t : ℝ ↦ t * h₀) h₀ 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const h₀
    simpa using (hm.smul_const d).const_add x
  have hf0 : HasFDerivAt f f' (x + ((0 : ℝ) * h₀) • d) := by simpa using hf
  have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hline
  change HasDerivAt (armijoLineObj f x d h₀) (f' (h₀ • d)) 0 at hcomp
  simpa [map_smul, smul_eq_mul, mul_comm] using hcomp

/-- Bridge between `Optimization.SatisfiesArmijo` on `armijoLineObj f x d h₀` and the directional
Armijo inequality at step `t * h₀`. -/
theorem satisfiesArmijo_armijoLineObj_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x d : E} (hf : DifferentiableAt ℝ f x) {h₀ c t : ℝ} (ht : 0 < t) :
    Optimization.SatisfiesArmijo (armijoLineObj f x d h₀) c t ↔
      f (x + (t * h₀) • d) ≤ f x + c * (t * h₀) * fderiv ℝ f x d := by
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt (hasDerivAt_armijoLineObj hf.hasFDerivAt h₀)]
  simp only [armijoLineObj_apply, zero_mul, zero_smul, add_zero, ht, true_and]
  ring_nf

/-- **Finite Armijo backtracking termination**: for any descent direction `fderiv ℝ f x d < 0`,
initial step `h₀ > 0`, `c < 1`, and `0 < p < 1`, there exists `ℓ : ℕ` satisfying Armijo decrease
at `h = p ^ ℓ * h₀`. -/
theorem exists_armijo_backtrack_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x d : E} (hf : DifferentiableAt ℝ f x)
    {h₀ c p : ℝ} (hh₀ : 0 < h₀) (_hc0 : 0 < c) (hc1 : c < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hdesc : fderiv ℝ f x d < 0) :
    ∃ ℓ : ℕ, f (x + (p ^ ℓ * h₀) • d) ≤ f x + c * (p ^ ℓ * h₀) * fderiv ℝ f x d := by
  obtain ⟨ℓ, hℓ⟩ := Optimization.exists_armijo_backtrack_of_hasDerivWithinAt
    (hasDerivAt_armijoLineObj hf.hasFDerivAt h₀).hasDerivWithinAt
    (mul_neg_of_pos_of_neg hh₀ hdesc) hc1 hp0 hp1
  refine ⟨ℓ, ?_⟩
  simp only [armijoLineObj_apply, zero_mul, zero_smul, add_zero] at hℓ
  linarith

/-- Strict objective decrease at `Optimization.backtrackArmijoExp`. -/
theorem armijo_backtrack_strict_decrease {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x d : E} (hf : DifferentiableAt ℝ f x)
    {h₀ c p : ℝ} (hh₀ : 0 < h₀) (hc0 : 0 < c) (hc1 : c < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hdesc : fderiv ℝ f x d < 0) :
    let ℓ := Optimization.backtrackArmijoExp (armijoLineObj f x d h₀) p c (h₀ * fderiv ℝ f x d)
    f (x + (p ^ ℓ * h₀) • d) < f x := by
  intro ℓ
  have hspec := Optimization.backtrackArmijoExp_spec
    (Optimization.exists_armijo_backtrack_of_hasDerivWithinAt
      (hasDerivAt_armijoLineObj hf.hasFDerivAt h₀).hasDerivWithinAt
      (mul_neg_of_pos_of_neg hh₀ hdesc) hc1 hp0 hp1)
  simp only [armijoLineObj_apply, zero_mul, zero_smul, add_zero] at hspec
  have hneg : c * (p ^ ℓ * h₀) * fderiv ℝ f x d < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hc0 (mul_pos (pow_pos hp0 ℓ) hh₀)) hdesc
  linarith

private lemma line_quad_upper_bound {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hf : ∀ y, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ∀ y z, ‖g y - g z‖ ≤ L * ‖y - z‖)
    (_hL : 0 ≤ L) (x d : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 ≤ s) :
    f (x + s • d) ≤ f x + s * inner ℝ (g x) d + (L * ‖d‖ ^ 2 / 2) * s ^ 2 := by
  let ψ : ℝ → ℝ := fun t ↦ (L * ‖d‖ ^ 2 / 2) * t ^ 2 + f x + t * inner ℝ (g x) d - f (x + t • d)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
      (L * ‖d‖ ^ 2 * t + inner ℝ (g x) d - inner ℝ (g (x + t • d)) d) t := by
    intro t
    have hq : HasDerivAt (fun u : ℝ ↦ (L * ‖d‖ ^ 2 / 2) * u ^ 2) (L * ‖d‖ ^ 2 * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul (L * ‖d‖ ^ 2 / 2)
      have hr : (L * ‖d‖ ^ 2 / 2) * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) = L * ‖d‖ ^ 2 * t := by ring
      exact hr ▸ hp
    have hl : HasDerivAt (fun u : ℝ ↦ f x + u * inner ℝ (g x) d) (inner ℝ (g x) d) t := by
      simpa using ((hasDerivAt_id' t).mul_const (inner ℝ (g x) d)).const_add (f x)
    have hline : HasDerivAt (fun u : ℝ ↦ x + u • d) d t := by
      simpa using ((hasDerivAt_id' t).smul_const d).const_add x
    have hf_line : HasDerivAt (fun u : ℝ ↦ f (x + u • d)) (inner ℝ (g (x + t • d)) d) t := by
      simpa [Function.comp_def, innerSL_apply_apply] using
        (hf (x + t • d)).comp_hasDerivAt t hline
    convert (hq.add hl).sub hf_line using 1
    ext u; simp [ψ]; ring
  have h0s := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
    (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hψ_deriv t).hasDerivWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := (interior_Icc (a := (0 : ℝ)) (b := s) ▸ ht).1.le
      have hcs : inner ℝ (g (x + t • d)) d - inner ℝ (g x) d ≤ L * ‖d‖ ^ 2 * t :=
        calc inner ℝ (g (x + t • d)) d - inner ℝ (g x) d
          _ = inner ℝ (g (x + t • d) - g x) d := by rw [inner_sub_left]
          _ ≤ ‖g (x + t • d) - g x‖ * ‖d‖ := real_inner_le_norm _ _
          _ ≤ (L * ‖(x + t • d) - x‖) * ‖d‖ :=
              mul_le_mul_of_nonneg_right (hg _ _) (norm_nonneg d)
          _ = L * ‖d‖ ^ 2 * t := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]; ring
      linarith))
    ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  simp only [ψ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    zero_smul, add_zero] at h0s
  linarith

/-- **Quadratic-smoothness Armijo step-length lower bound**: when `f` has `L`-Lipschitz gradient
`g` (`0 < L`), the accepted backtracking step `h = p ^ ℓ * h₀` satisfies
`min h₀ (2 * p * (1 - c) * (-inner ℝ (g x) d) / (L * ‖d‖ ^ 2)) ≤ p ^ ℓ * h₀`. -/
theorem armijo_quad_step_lower_bound {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hf : ∀ y, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ∀ y z, ‖g y - g z‖ ≤ L * ‖y - z‖)
    (hL : 0 < L) {x d : EuclideanSpace ℝ (Fin n)} (hd : d ≠ 0)
    {h₀ c p : ℝ} (hh₀ : 0 < h₀) (hc1 : c < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hdesc : inner ℝ (g x) d < 0) :
    let ℓ := Optimization.backtrackArmijoExp (armijoLineObj f x d h₀) p c (h₀ * inner ℝ (g x) d)
    min h₀ (2 * p * (1 - c) * (-inner ℝ (g x) d) / (L * ‖d‖ ^ 2)) ≤ p ^ ℓ * h₀ := by
  intro ℓ
  have hd_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hd)
  have hC_pos : 0 < L * h₀ ^ 2 * ‖d‖ ^ 2 / 2 := by positivity
  let αStar : ℝ := 2 * (1 - c) * (-inner ℝ (g x) d) / (L * h₀ * ‖d‖ ^ 2)
  have hαStar_pos : 0 < αStar := by
    have hnum : 0 < 2 * (1 - c) * (-inner ℝ (g x) d) :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hc1)) (neg_pos.mpr hdesc)
    exact div_pos hnum (mul_pos (mul_pos hL hh₀) hd_sq_pos)
  have harm : ∀ t ∈ Ioc 0 αStar,
      armijoLineObj f x d h₀ t ≤
        armijoLineObj f x d h₀ 0 + c * t * (h₀ * inner ℝ (g x) d) := by
    intro t ht
    have hquad := line_quad_upper_bound hf hg hL.le x d (mul_nonneg ht.1.le hh₀.le)
    simp only [armijoLineObj_apply, zero_mul, zero_smul, add_zero]
    have hqb := Optimization.armijo_of_quad_bound
      (φ := fun u ↦ f (x + (u * h₀) • d)) (σ := c) (D := h₀ * inner ℝ (g x) d)
      (C := L * h₀ ^ 2 * ‖d‖ ^ 2 / 2) ht.1 ?_ ?_
    · simpa only [zero_mul, zero_smul, add_zero] using hqb
    · calc f (x + (t * h₀) • d)
        _ ≤ f x + (t * h₀) * inner ℝ (g x) d + (L * ‖d‖ ^ 2 / 2) * (t * h₀) ^ 2 := hquad
        _ = f (x + (0 * h₀) • d) + t * (h₀ * inner ℝ (g x) d) +
            (L * h₀ ^ 2 * ‖d‖ ^ 2 / 2) * t ^ 2 := by simp only [zero_mul, zero_smul, add_zero]; ring
    · have hmul : (L * h₀ ^ 2 * ‖d‖ ^ 2 / 2) * t ≤ (L * h₀ ^ 2 * ‖d‖ ^ 2 / 2) * αStar :=
        mul_le_mul_of_nonneg_left ht.2 hC_pos.le
      have hα_eq : (L * h₀ ^ 2 * ‖d‖ ^ 2 / 2) * αStar =
          (1 - c) * -(h₀ * inner ℝ (g x) d) := by
        dsimp [αStar]; field_simp [hL.ne', hh₀.ne', hd_sq_pos.ne']
      linarith
  have hmin := (Optimization.min_one_mul_le_pow_backtrackArmijoExp hp0 hp1 hαStar_pos harm).2
  change min 1 (p * αStar) ≤ p ^ ℓ at hmin
  have hscale : min h₀ (p * αStar * h₀) ≤ p ^ ℓ * h₀ := by
    have h1 := mul_le_mul_of_nonneg_right hmin hh₀.le
    rwa [min_mul_of_nonneg _ _ hh₀.le, one_mul] at h1
  have hpα_eq : p * αStar * h₀ = 2 * p * (1 - c) * (-inner ℝ (g x) d) / (L * ‖d‖ ^ 2) := by
    dsimp [αStar]; field_simp [hL.ne', hh₀.ne', hd_sq_pos.ne']
  rwa [hpα_eq] at hscale

end ArmijoBacktracking

/-! ### 4. Nonnegative orthant box projection (`\alpha_1, \dots, \alpha_n \geq 0`) -/

section NonnegOrthantProjection

/-- Nonnegative orthant `{α ∈ ℝⁿ | ∀ i, 0 ≤ α i}` from Eq. `\eqref{optpb}` (`template.tex`,
line 579), represented as `BoxProjection.extendedBox (fun _ ↦ 0) (fun _ ↦ ⊤)`. -/
@[expose] noncomputable def nonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  BoxProjection.extendedBox (fun _ ↦ (0 : EReal)) (fun _ ↦ ⊤)

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (n : ℕ) :
    nonnegOrthant n = BoxProjection.extendedBox (fun _ ↦ (0 : EReal)) (fun _ ↦ ⊤) := rfl

@[simp, grind =]
theorem mem_nonnegOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ x i := by
  rw [nonnegOrthant_def, BoxProjection.mem_extendedBox_iff]
  simp

/-- Euclidean projection onto `nonnegOrthant n` via `BoxProjection.extendedEuclideanBoxProj`. -/
@[expose] noncomputable def projNonnegOrthant {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  BoxProjection.extendedEuclideanBoxProj (fun _ ↦ (0 : EReal)) (fun _ ↦ ⊤) x

/-- Definitional unfolding of `projNonnegOrthant`. -/
theorem projNonnegOrthant_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    projNonnegOrthant x =
      BoxProjection.extendedEuclideanBoxProj (fun _ ↦ (0 : EReal)) (fun _ ↦ ⊤) x := rfl

@[simp, grind =]
theorem projNonnegOrthant_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    projNonnegOrthant x i = max (x i) 0 := by
  rw [projNonnegOrthant_def, BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_zero_top]

/-- `nonnegOrthant n` satisfies `BoxProjection.IsExtendedBox`. -/
theorem isExtendedBox_nonnegOrthant (n : ℕ) :
    BoxProjection.IsExtendedBox (fun _ : Fin n ↦ (0 : EReal)) (fun _ ↦ ⊤) :=
  fun _ ↦ ⟨le_top, EReal.coe_ne_top 0, top_ne_bot⟩

/-- `projNonnegOrthant x` always lies in `nonnegOrthant n`. -/
theorem projNonnegOrthant_mem {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    projNonnegOrthant x ∈ nonnegOrthant n :=
  BoxProjection.extendedEuclideanBoxProj_mem (isExtendedBox_nonnegOrthant n) x

/-- Points already in `nonnegOrthant n` are fixed by `projNonnegOrthant`. -/
@[simp]
theorem projNonnegOrthant_eq_self {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) : projNonnegOrthant x = x :=
  BoxProjection.extendedEuclideanBoxProj_eq_self hx

/-- Nonexpansiveness of `projNonnegOrthant` in Euclidean norm. -/
theorem norm_projNonnegOrthant_sub_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖projNonnegOrthant x - projNonnegOrthant y‖ ≤ ‖x - y‖ :=
  BoxProjection.norm_extendedEuclideanBoxProj_sub_le _ _ x y

/-- **Variational inequality sufficient-descent property**: for `x ∈ nonnegOrthant n` and `0 < h`,
`inner ℝ g (projNonnegOrthant (x - h • g) - x) ≤
-(1 / h) * ‖projNonnegOrthant (x - h • g) - x‖ ^ 2`. -/
theorem inner_grad_projNonnegOrthant_step_le {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) {h : ℝ} (hh : 0 < h) :
    inner ℝ g (projNonnegOrthant (x - h • g) - x) ≤
      -(1 / h) * ‖projNonnegOrthant (x - h • g) - x‖ ^ 2 := by
  have hvi := (BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj
    (isExtendedBox_nonnegOrthant n) (x - h • g)).2 x hx
  change 0 ≤ inner ℝ (projNonnegOrthant (x - h • g) - (x - h • g))
    (x - projNonnegOrthant (x - h • g)) at hvi
  set p := projNonnegOrthant (x - h • g)
  have hsplit : p - (x - h • g) = h • g - (x - p) := by abel
  rw [hsplit, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq] at hvi
  simp only [conj_trivial] at hvi
  have hnorm_eq : ‖p - x‖ ^ 2 = ‖x - p‖ ^ 2 := by rw [norm_sub_rev]
  have hinner_neg : inner ℝ g (p - x) = -inner ℝ g (x - p) := by
    rw [show p - x = -(x - p) by abel, inner_neg_right]
  rw [hnorm_eq, hinner_neg]
  have hdiv : ‖x - p‖ ^ 2 / h ≤ inner ℝ g (x - p) := (div_le_iff₀ hh).mpr (by linarith)
  have hneg_div : -(1 / h) * ‖x - p‖ ^ 2 = -(‖x - p‖ ^ 2 / h) := by ring
  linarith

/-- **KKT first-order stationarity equivalence** on `nonnegOrthant n`: for `0 < h`,
`projNonnegOrthant (x - h • g) = x` if and only if `0 ≤ x i`, `0 ≤ g i`, and `x i * g i = 0` for
all `i`. -/
theorem projNonnegOrthant_step_eq_self_iff_kkt {n : ℕ} {x g : EuclideanSpace ℝ (Fin n)}
    {h : ℝ} (hh : 0 < h) :
    projNonnegOrthant (x - h • g) = x ↔ ∀ i, 0 ≤ x i ∧ 0 ≤ g i ∧ x i * g i = 0 := by
  constructor
  · intro heq i
    have hi : max (x i - h * g i) 0 = x i := by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) heq
      simpa [projNonnegOrthant_apply] using h0
    have hxi : 0 ≤ x i := by linarith [le_max_right (x i - h * g i) 0, hi]
    have hle : x i - h * g i ≤ x i := by linarith [le_max_left (x i - h * g i) 0, hi]
    have hgi : 0 ≤ g i := nonneg_of_mul_nonneg_right (by linarith) hh
    refine ⟨hxi, hgi, ?_⟩
    rcases hxi.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · have hge0 : 0 ≤ x i - h * g i := by
        by_contra hlt; push Not at hlt
        rw [max_eq_right hlt.le] at hi; linarith
      rw [max_eq_left hge0] at hi
      have hgi0 : g i = 0 := (mul_eq_zero.mp (by linarith : h * g i = 0)).resolve_left hh.ne'
      rw [hgi0, mul_zero]
  · intro hkkt
    ext i
    rcases hkkt i with ⟨hxi, hgi, hcomp⟩
    rw [projNonnegOrthant_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rcases mul_eq_zero.mp hcomp with h0 | hg0
    · rw [h0, zero_sub, max_eq_right (neg_nonpos.mpr (mul_nonneg hh.le hgi))]
    · rw [hg0, mul_zero, sub_zero, max_eq_left hxi]

end NonnegOrthantProjection

/-! ### 5. Errata 4a & 4b disproofs and Repaired Algorithms 2 & 3 -/

section ErrataAndRepairedAlgorithms

/-- Verbatim outer-loop guard `f < tol` written in Algorithm 3 (`template.tex`, line 626). -/
@[expose] def paperAlg3Guard (fVal tol : ℝ) : Prop :=
  fVal < tol

/-- Definitional unfolding of `paperAlg3Guard`. -/
theorem paperAlg3Guard_def (fVal tol : ℝ) :
    paperAlg3Guard fVal tol = (fVal < tol) := rfl

@[simp, grind =]
theorem paperAlg3Guard_iff (fVal tol : ℝ) :
    paperAlg3Guard fVal tol ↔ fVal < tol := Iff.rfl

/-- **Erratum 4a disproof (`template.tex`, line 626)**: on `f(α) = |α - 1|` (`α₀ = 0`, `f(0) = 1`,
`tol = 1 / 100`), the verbatim outer `while` guard `f < tol` in Algorithm 3 evaluates to `False`,
executing `0` outer iterations and leaving `f(α₀) = 1 > tol`. -/
theorem erratum4a_inverted_while_guard_false :
    let kEff : EuclideanSpace ℝ (Fin 1) → ℝ := fun α ↦ α 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := critUnitObjective kEff
    let α₀ : EuclideanSpace ℝ (Fin 1) := !₂[(0 : ℝ)]
    let tol : ℝ := (1 : ℝ) / 100
    α₀ ∈ nonnegOrthant 1 ∧ f α₀ = 1 ∧ tol < f α₀ ∧ ¬ paperAlg3Guard (f α₀) tol := by
  intro kEff f α₀ tol
  have hf0 : f α₀ = 1 := by simp [f, kEff, α₀]
  refine ⟨?_, hf0, ?_, ?_⟩
  · rw [mem_nonnegOrthant_iff]; intro i; fin_cases i; simp [α₀]
  · rw [hf0]; norm_num [tol]
  · rw [paperAlg3Guard_iff, hf0]; norm_num [tol]

/-- Verbatim parameter reset `α_i = α_i^0` at Algorithm 3 line 629 (`template.tex`). -/
@[expose] def paperAlg3StageReset {n : ℕ} (α₀ _αStage : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  α₀

/-- Definitional unfolding of `paperAlg3StageReset`. -/
theorem paperAlg3StageReset_def {n : ℕ} (α₀ αStage : EuclideanSpace ℝ (Fin n)) :
    paperAlg3StageReset α₀ αStage = α₀ := rfl

@[simp, grind =]
theorem paperAlg3StageReset_apply {n : ℕ} (α₀ αStage : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    paperAlg3StageReset α₀ αStage i = α₀ i := rfl

/-- Verbatim unprojected gradient step `α_i = α_i^0 - h ∇_{α_i} f_0` from Algorithm 2 lines 599
and 605 (`template.tex`). -/
@[expose] def unprojectedGradStep {n : ℕ} (α g : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  α - h • g

/-- Definitional unfolding of `unprojectedGradStep`. -/
theorem unprojectedGradStep_def {n : ℕ} (α g : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    unprojectedGradStep α g h = α - h • g := rfl

@[simp, grind =]
theorem unprojectedGradStep_apply {n : ℕ} (α g : EuclideanSpace ℝ (Fin n)) (h : ℝ) (i : Fin n) :
    unprojectedGradStep α g h i = α i - h * g i := rfl

/-- **Erratum 4b disproof (`template.tex`, lines 599, 605, 629, 632)**:
(i) resetting `α ← α₀` at Algorithm 3 line 629 discards the stage-1 optimal solution `α₁ = 1`
(`f(1) = 0`) and reverts to `f(α₀) = 1`; and
(ii) taking an unprojected step `α₀ - h ∇f(α₀)` for `f(α) = |α + 1|` at `α₀ = 0` (`∇f(0) = 1`,
`h = 1`) leaves `nonnegOrthant 1` (`-1 ∉ nonnegOrthant 1`). -/
theorem erratum4b_reinit_and_unprojected_false :
    let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := critUnitObjective (fun α ↦ α 0)
    let α₀ : EuclideanSpace ℝ (Fin 1) := !₂[(0 : ℝ)]
    let α₁ : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
    let f₂ : EuclideanSpace ℝ (Fin 1) → ℝ := critObjective (fun α ↦ α 0 + 1) 0
    let g₂ : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
    (f₁ α₁ = 0 ∧ paperAlg3StageReset α₀ α₁ = α₀ ∧ f₁ (paperAlg3StageReset α₀ α₁) = 1) ∧
      (α₀ ∈ nonnegOrthant 1 ∧ HasFDerivAt f₂ (innerSL ℝ g₂) α₀ ∧
        unprojectedGradStep α₀ g₂ 1 = !₂[(-1 : ℝ)] ∧
        unprojectedGradStep α₀ g₂ 1 ∉ nonnegOrthant 1) := by
  intro f₁ α₀ α₁ f₂ g₂
  refine ⟨⟨by simp [f₁, α₁], rfl, by simp [f₁, α₀]⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [mem_nonnegOrthant_iff]; intro i; fin_cases i; simp [α₀]
  · have hcoord : HasFDerivAt (fun α : EuclideanSpace ℝ (Fin 1) ↦ α 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) α₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have heq : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) = innerSL ℝ g₂ := by
      ext v; simp [g₂, PiLp.inner_apply]
    rw [heq] at hcoord
    exact hasFDerivAt_critObjective_of_gt (hcoord.add_const 1) (by simp [α₀])
  · ext i; fin_cases i; simp [unprojectedGradStep_apply, α₀, g₂]
  · rw [mem_nonnegOrthant_iff, not_forall]
    exact ⟨0, by simp [unprojectedGradStep_apply, α₀, g₂]⟩

/-- Projected gradient step `projNonnegOrthant (α - h • g)` repairing Algorithm 2 lines 599 and 605.
-/
@[expose] noncomputable def projectedGradStep {n : ℕ} (α g : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  projNonnegOrthant (α - h • g)

/-- Definitional unfolding of `projectedGradStep`. -/
theorem projectedGradStep_def {n : ℕ} (α g : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    projectedGradStep α g h = projNonnegOrthant (α - h • g) := rfl

@[simp, grind =]
theorem projectedGradStep_apply {n : ℕ} (α g : EuclideanSpace ℝ (Fin n)) (h : ℝ) (i : Fin n) :
    projectedGradStep α g h i = max (α i - h * g i) 0 := by
  rw [projectedGradStep_def, projNonnegOrthant_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

/-- Every projected gradient step belongs to `nonnegOrthant n`. -/
theorem projectedGradStep_mem {n : ℕ} (α g : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    projectedGradStep α g h ∈ nonnegOrthant n :=
  projNonnegOrthant_mem (α - h • g)

/-- Projected Armijo sufficient-decrease condition along the projection arc. -/
@[expose] def projectedArmijoCond {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α g : EuclideanSpace ℝ (Fin n)) (c h : ℝ) : Prop :=
  f (projectedGradStep α g h) ≤ f α + c * inner ℝ g (projectedGradStep α g h - α)

/-- Definitional unfolding of `projectedArmijoCond`. -/
theorem projectedArmijoCond_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α g : EuclideanSpace ℝ (Fin n)) (c h : ℝ) :
    projectedArmijoCond f α g c h =
      (f (projectedGradStep α g h) ≤ f α + c * inner ℝ g (projectedGradStep α g h - α)) := rfl

@[simp, grind =]
theorem projectedArmijoCond_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α g : EuclideanSpace ℝ (Fin n)) (c h : ℝ) :
    projectedArmijoCond f α g c h ↔
      f (projectedGradStep α g h) ≤ f α + c * inner ℝ g (projectedGradStep α g h - α) := Iff.rfl

/-- Smallest backtracking exponent `ℓ : ℕ` satisfying `projectedArmijoCond f α g c (p ^ ℓ * h₀)`
(defaulting to `0` if none exists). -/
@[expose] noncomputable def projectedBacktrackExp {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α g : EuclideanSpace ℝ (Fin n)) (h₀ c p : ℝ) : ℕ := by
  classical
  exact if h : ∃ ℓ : ℕ, projectedArmijoCond f α g c (p ^ ℓ * h₀) then Nat.find h else 0

/-- Definitional unfolding of `projectedBacktrackExp`. -/
theorem projectedBacktrackExp_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α g : EuclideanSpace ℝ (Fin n)) (h₀ c p : ℝ) :
    projectedBacktrackExp f α g h₀ c p = by
      classical
      exact if h : ∃ ℓ : ℕ, projectedArmijoCond f α g c (p ^ ℓ * h₀) then Nat.find h else 0 := rfl

/-- Repaired Algorithm 2 projected Armijo step. -/
@[expose] noncomputable def projectedArmijoStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α g : EuclideanSpace ℝ (Fin n)) (h₀ c p : ℝ) : EuclideanSpace ℝ (Fin n) :=
  projectedGradStep α g (p ^ projectedBacktrackExp f α g h₀ c p * h₀)

/-- Definitional unfolding of `projectedArmijoStep`. -/
theorem projectedArmijoStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α g : EuclideanSpace ℝ (Fin n)) (h₀ c p : ℝ) :
    projectedArmijoStep f α g h₀ c p =
      projectedGradStep α g (p ^ projectedBacktrackExp f α g h₀ c p * h₀) := rfl

/-- Every repaired Algorithm 2 step `projectedArmijoStep` remains feasible in `nonnegOrthant n`. -/
theorem projectedArmijoStep_mem {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α g : EuclideanSpace ℝ (Fin n)) (h₀ c p : ℝ) :
    projectedArmijoStep f α g h₀ c p ∈ nonnegOrthant n :=
  projectedGradStep_mem _ _ _

/-- **Projected Armijo backtracking termination (Repaired Algorithm 2)**: if `α ∈ nonnegOrthant n`
is not KKT-stationary (`projectedGradStep α g h₀ ≠ α` for `h₀ > 0`), `0 < c < 1`, and `0 < p < 1`,
then geometric backtracking along the projection arc terminates in finitely many steps. -/
theorem exists_projectedArmijo_backtrack {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {α g : EuclideanSpace ℝ (Fin n)} (hf : HasFDerivAt f (innerSL ℝ g) α)
    (hx : α ∈ nonnegOrthant n) {h₀ c p : ℝ} (hh₀ : 0 < h₀)
    (hne : projectedGradStep α g h₀ ≠ α) (_hc0 : 0 < c) (hc1 : c < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ℓ : ℕ, projectedArmijoCond f α g c (p ^ ℓ * h₀) := by
  let v : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ if 0 < α i then -g i else max (-g i) 0
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hne
    rw [projectedGradStep_def, projNonnegOrthant_step_eq_self_iff_kkt hh₀]
    intro i
    have hvi : v i = 0 := congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) hv0
    simp only [v] at hvi
    have hxi : 0 ≤ α i := mem_nonnegOrthant_iff.mp hx i
    split_ifs at hvi with hpos
    · have hgi : g i = 0 := neg_eq_zero.mp hvi
      exact ⟨hxi, hgi.ge, by rw [hgi, mul_zero]⟩
    · have hxi0 : α i = 0 := le_antisymm (not_lt.mp hpos) hxi
      have hgi : 0 ≤ g i := by linarith [le_max_left (-g i) (0 : ℝ), hvi]
      exact ⟨hxi, hgi, by rw [hxi0, zero_mul]⟩
  have hgv : inner ℝ g v = -‖v‖ ^ 2 := by
    rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [v, RCLike.inner_apply, conj_trivial]
    split_ifs
    · ring
    · rcases le_total (g i) 0 with hgi | hgi
      · rw [max_eq_left (neg_nonneg.mpr hgi)]; ring
      · rw [max_eq_right (neg_nonpos.mpr hgi)]; ring
  have hev_step : ∀ᶠ t in 𝓝[>] (0 : ℝ), projectedGradStep α g t = α + t • v := by
    have hfin : ∀ i : Fin n, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        projectedGradStep α g t i = (α + t • v) i := by
      intro i
      have hxi : 0 ≤ α i := mem_nonnegOrthant_iff.mp hx i
      by_cases hpos : 0 < α i
      · have hopen : IsOpen {t : ℝ | 0 < α i - t * g i} :=
          isOpen_lt continuous_const (continuous_const.sub (continuous_id.mul continuous_const))
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simpa using hpos))] with t ht
        have ht' : 0 < α i - t * g i := ht
        simp only [projectedGradStep_apply, max_eq_left ht'.le, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, v, hpos, ↓reduceIte]
        ring
      · have hxi0 : α i = 0 := le_antisymm (not_lt.mp hpos) hxi
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
        have ht' : 0 < t := ht
        simp only [projectedGradStep_apply, hxi0, zero_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, zero_add, v, lt_irrefl, ↓reduceIte]
        rcases le_total (g i) 0 with hgi | hgi
        · rw [show -(t * g i) = t * (-g i) by ring,
            max_eq_left (mul_nonneg ht'.le (neg_nonneg.mpr hgi)),
            max_eq_left (neg_nonneg.mpr hgi)]
        · rw [show -(t * g i) = t * (-g i) by ring,
            max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht'.le (neg_nonpos.mpr hgi)),
            max_eq_right (neg_nonpos.mpr hgi), mul_zero]
    rw [← eventually_all] at hfin
    filter_upwards [hfin] with t ht
    ext i; exact ht i
  let φ : ℝ → ℝ := fun t ↦ f (α + t • v)
  have hφ_deriv : HasDerivAt φ (-‖v‖ ^ 2) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ α + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add α
    have hf0 : HasFDerivAt f (innerSL ℝ g) (α + (0 : ℝ) • v) := by simpa using hf
    simpa [φ, Function.comp_def, innerSL_apply_apply, hgv] using hf0.comp_hasDerivAt (0 : ℝ) hline
  have hd_neg : -‖v‖ ^ 2 < 0 := neg_lt_zero.mpr (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hv_ne))
  have hpow : Tendsto (fun ℓ : ℕ ↦ p ^ ℓ * h₀) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1).mul_const h₀,
        .of_forall fun ℓ ↦ mul_pos (pow_pos hp0 ℓ) hh₀⟩
  have hslope : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 (-‖v‖ ^ 2)) := by
    have h := hφ_deriv.hasDerivWithinAt (s := Ici 0)
    have hsdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext t; simp [lt_iff_le_and_ne, ne_comm]
    rwa [hasDerivWithinAt_iff_tendsto_slope, hsdiff] at h
  have hev_arm : ∀ᶠ t in 𝓝[>] (0 : ℝ), projectedArmijoCond f α g c t := by
    filter_upwards [hev_step,
      hslope.eventually (Iio_mem_nhds (by nlinarith : -‖v‖ ^ 2 < c * (-‖v‖ ^ 2))),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hst hsl ht0
    have ht_pos : 0 < t := ht0
    rw [projectedArmijoCond_iff, hst, add_sub_cancel_left, inner_smul_right, hgv]
    change slope φ 0 t < c * (-‖v‖ ^ 2) at hsl
    rw [slope_def_field, sub_zero, div_lt_iff₀ ht_pos] at hsl
    dsimp [φ] at hsl
    simp only [zero_smul, add_zero] at hsl
    linarith
  exact (hpow.eventually hev_arm).exists

/-- Outer state of the repaired rank-adaptive optimization algorithm (`template.tex`, Algorithm 3,
lines 621–635). -/
structure RankAdaptiveOptState (n : ℕ) where
  /-- Current parameter vector in `ℝⁿ`. -/
  α : EuclideanSpace ℝ (Fin n)
  /-- Current objective value `f(α)`. -/
  fVal : ℝ
  /-- Current dynamical low-rank truncation rank. -/
  r : ℕ
  /-- Current stage tolerance. -/
  tol : ℝ

/-- One outer stage of the repaired Algorithm 3 (`template.tex`, lines 626–632):
continues while `tol < fVal` (fixing Erratum 4a), increases rank `r ↦ r + κ`, decays tolerance
`tol ↦ ρ * tol`, and warm-starts the inner solver at `s.α` (fixing Erratum 4b). -/
@[expose] noncomputable def rankAdaptiveOptStage {n : ℕ}
    (stageSolve : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (κ : ℕ) (ρ : ℝ)
    (s : RankAdaptiveOptState n) : RankAdaptiveOptState n := by
  classical
  exact if s.tol < s.fVal then
    let rNext := s.r + κ
    let αNext := stageSolve rNext s.α
    { α := αNext, fVal := f αNext, r := rNext, tol := ρ * s.tol }
  else s

/-- Definitional unfolding of `rankAdaptiveOptStage`. -/
theorem rankAdaptiveOptStage_def {n : ℕ}
    (stageSolve : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (κ : ℕ) (ρ : ℝ)
    (s : RankAdaptiveOptState n) :
    rankAdaptiveOptStage stageSolve f κ ρ s = by
      classical
      exact if s.tol < s.fVal then
        let rNext := s.r + κ
        let αNext := stageSolve rNext s.α
        { α := αNext, fVal := f αNext, r := rNext, tol := ρ * s.tol }
      else s := rfl

/-- `m`-step iteration of `rankAdaptiveOptStage`. -/
@[expose] noncomputable def rankAdaptiveOptIter {n : ℕ}
    (stageSolve : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (κ : ℕ) (ρ : ℝ)
    (s₀ : RankAdaptiveOptState n) : ℕ → RankAdaptiveOptState n
  | 0 => s₀
  | m + 1 => rankAdaptiveOptStage stageSolve f κ ρ (rankAdaptiveOptIter stageSolve f κ ρ s₀ m)

/-- Feasibility invariance of `rankAdaptiveOptIter` in `nonnegOrthant n`. -/
theorem rankAdaptiveOptIter_mem {n : ℕ}
    {stageSolve : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfeas : ∀ r α, α ∈ nonnegOrthant n → stageSolve r α ∈ nonnegOrthant n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (κ : ℕ) (ρ : ℝ)
    {s₀ : RankAdaptiveOptState n} (hs₀ : s₀.α ∈ nonnegOrthant n) (m : ℕ) :
    (rankAdaptiveOptIter stageSolve f κ ρ s₀ m).α ∈ nonnegOrthant n := by
  induction m with
  | zero => exact hs₀
  | succ m ih =>
    classical
    simp only [rankAdaptiveOptIter, rankAdaptiveOptStage_def]
    split_ifs
    · exact hfeas _ _ ih
    · exact ih

/-- Once `fVal ≤ tol`, `rankAdaptiveOptIter` remains stationary at all subsequent indices. -/
theorem rankAdaptiveOptIter_stationary {n : ℕ}
    (stageSolve : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (κ : ℕ) (ρ : ℝ)
    (s₀ : RankAdaptiveOptState n) {k m : ℕ} (hkm : k ≤ m)
    (hstop : (rankAdaptiveOptIter stageSolve f κ ρ s₀ k).fVal ≤
      (rankAdaptiveOptIter stageSolve f κ ρ s₀ k).tol) :
    rankAdaptiveOptIter stageSolve f κ ρ s₀ m = rankAdaptiveOptIter stageSolve f κ ρ s₀ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp
  | succ d ih =>
    have hd := ih (Nat.le_add_right k d)
    have hstep : rankAdaptiveOptIter stageSolve f κ ρ s₀ (k + (d + 1)) =
        rankAdaptiveOptStage stageSolve f κ ρ
          (rankAdaptiveOptIter stageSolve f κ ρ s₀ (k + d)) := rfl
    rw [hstep, hd]
    classical
    simp only [rankAdaptiveOptStage_def, ite_eq_right_iff]
    intro hlt
    exact (not_lt.mpr hstop hlt).elim

/-- Active-stage rank growth `r_m = r₀ + m * κ` and geometric tolerance decay
`tol_m = ρ ^ m * tol₀`. -/
theorem rankAdaptiveOptIter_rank_and_tol {n : ℕ}
    (stageSolve : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (κ : ℕ) (ρ : ℝ)
    (s₀ : RankAdaptiveOptState n) {m : ℕ}
    (hact : ∀ k < m, (rankAdaptiveOptIter stageSolve f κ ρ s₀ k).tol <
      (rankAdaptiveOptIter stageSolve f κ ρ s₀ k).fVal) :
    (rankAdaptiveOptIter stageSolve f κ ρ s₀ m).r = s₀.r + m * κ ∧
      (rankAdaptiveOptIter stageSolve f κ ρ s₀ m).tol = ρ ^ m * s₀.tol := by
  induction m with
  | zero => simp [rankAdaptiveOptIter]
  | succ m ih =>
    obtain ⟨hr, htol⟩ := ih (fun k hk ↦ hact k (Nat.lt_succ_of_lt hk))
    have hm := hact m (Nat.lt_succ_self m)
    classical
    have hstep : rankAdaptiveOptIter stageSolve f κ ρ s₀ (m + 1) =
        { α := stageSolve ((rankAdaptiveOptIter stageSolve f κ ρ s₀ m).r + κ)
            (rankAdaptiveOptIter stageSolve f κ ρ s₀ m).α,
          fVal := f (stageSolve ((rankAdaptiveOptIter stageSolve f κ ρ s₀ m).r + κ)
            (rankAdaptiveOptIter stageSolve f κ ρ s₀ m).α),
          r := (rankAdaptiveOptIter stageSolve f κ ρ s₀ m).r + κ,
          tol := ρ * (rankAdaptiveOptIter stageSolve f κ ρ s₀ m).tol } := by
      simp only [rankAdaptiveOptIter, rankAdaptiveOptStage_def, ite_eq_left_iff]
      intro hnot
      exact (hnot hm).elim
    rw [hstep, hr, htol]
    exact ⟨by rw [Nat.succ_mul, Nat.add_assoc], by rw [pow_succ', mul_assoc]⟩

/-- **Finite outer termination of repaired Algorithm 3**: if `0 < s₀.tol`, `0 < ρ < 1`, `0 < κ`,
and the stage solver attains exact criticality (`f (stageSolve r α) ≤ 0`) once `r ≥ R`, then the
outer loop terminates with `fVal ≤ tol` in finitely many stages. -/
theorem exists_rankAdaptiveOpt_terminates {n : ℕ}
    {stageSolve : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfeas : ∀ r α, α ∈ nonnegOrthant n → stageSolve r α ∈ nonnegOrthant n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {R : ℕ}
    (hexact : ∀ r α, R ≤ r → α ∈ nonnegOrthant n → f (stageSolve r α) ≤ 0)
    {κ : ℕ} (hκ : 0 < κ) {ρ : ℝ} (hρ0 : 0 < ρ) (_hρ1 : ρ < 1)
    {s₀ : RankAdaptiveOptState n} (hs₀_mem : s₀.α ∈ nonnegOrthant n) (htol₀ : 0 < s₀.tol) :
    ∃ m : ℕ, (rankAdaptiveOptIter stageSolve f κ ρ s₀ m).fVal ≤
      (rankAdaptiveOptIter stageSolve f κ ρ s₀ m).tol := by
  let M : ℕ := (R - s₀.r) / κ + 1
  by_cases hearly : ∃ k < M, (rankAdaptiveOptIter stageSolve f κ ρ s₀ k).fVal ≤
      (rankAdaptiveOptIter stageSolve f κ ρ s₀ k).tol
  · rcases hearly with ⟨k, _, hk⟩; exact ⟨k, hk⟩
  · push Not at hearly
    refine ⟨M, ?_⟩
    obtain ⟨hr, htol⟩ := rankAdaptiveOptIter_rank_and_tol stageSolve f κ ρ s₀ (m := M - 1)
      (fun k hk ↦ hearly k (lt_of_lt_of_le hk (Nat.sub_le M 1)))
    have hM_guard := hearly (M - 1) (Nat.sub_lt (Nat.succ_pos _) Nat.one_pos)
    have hM_succ : M - 1 + 1 = M := Nat.sub_add_cancel (Nat.succ_pos _)
    have hrM : R ≤ (rankAdaptiveOptIter stageSolve f κ ρ s₀ (M - 1)).r + κ := by
      have hdiv : R - s₀.r < M * κ := by
        simpa [M, Nat.mul_comm] using Nat.lt_mul_div_succ (R - s₀.r) hκ
      have hmul_eq : (M - 1) * κ + κ = M * κ := by
        calc (M - 1) * κ + κ
          _ = (M - 1 + 1) * κ := by rw [Nat.succ_mul]
          _ = M * κ := by rw [hM_succ]
      rw [hr, Nat.add_assoc, hmul_eq]
      omega
    classical
    have hstep : rankAdaptiveOptIter stageSolve f κ ρ s₀ (M - 1 + 1) =
        { α := stageSolve ((rankAdaptiveOptIter stageSolve f κ ρ s₀ (M - 1)).r + κ)
            (rankAdaptiveOptIter stageSolve f κ ρ s₀ (M - 1)).α,
          fVal := f (stageSolve ((rankAdaptiveOptIter stageSolve f κ ρ s₀ (M - 1)).r + κ)
            (rankAdaptiveOptIter stageSolve f κ ρ s₀ (M - 1)).α),
          r := (rankAdaptiveOptIter stageSolve f κ ρ s₀ (M - 1)).r + κ,
          tol := ρ * (rankAdaptiveOptIter stageSolve f κ ρ s₀ (M - 1)).tol } := by
      simp only [rankAdaptiveOptIter, rankAdaptiveOptStage_def, ite_eq_left_iff]
      intro hnot
      exact (hnot hM_guard).elim
    rw [← hM_succ, hstep, htol, ← mul_assoc, ← pow_succ', hM_succ]
    exact (hexact _ _ hrM (rankAdaptiveOptIter_mem hfeas f κ ρ hs₀_mem (M - 1))).trans
      (mul_pos (pow_pos hρ0 M) htol₀).le

/-- **Concrete `Fin 2` criticality-optimization and projected Armijo witness**:
models `kEff(α₀, α₁) = 2 α₀ + α₁ - 3` (`kStar = 1`, critical at `(1, 2)`), verifying global
optimality, exact forward FD gradient `fdGrad`, interior projected Armijo step with strict
decrease, and boundary-clamping projection where unprojected `α₁ - 3 • g₁` exits `nonnegOrthant 2`.
-/
theorem exists_fin_two_projected_armijo_witness :
    let kEff : EuclideanSpace ℝ (Fin 2) → ℝ := fun α ↦ 2 * α 0 + α 1 - 3
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := critUnitObjective kEff
    let αStar : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 2]
    let α₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
    let g₀ : EuclideanSpace ℝ (Fin 2) := !₂[(-2 : ℝ), -1]
    let α₁ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 2]
    let g₁ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 1]
    αStar ∈ nonnegOrthant 2 ∧ f αStar = 0 ∧ (∀ α, f αStar ≤ f α) ∧
      α₀ ∈ nonnegOrthant 2 ∧ f α₀ = 3 ∧
      HasFDerivAt f (innerSL ℝ g₀) α₀ ∧ fdGrad f α₀ ((1 : ℝ) / 10) = g₀ ∧
      projectedArmijoStep f α₀ g₀ 1 ((1 : ℝ) / 10) ((1 : ℝ) / 2) = α₁ ∧
      α₁ ∈ nonnegOrthant 2 ∧ f α₁ = 2 ∧ f α₁ < f α₀ ∧
      unprojectedGradStep α₁ g₁ 3 ∉ nonnegOrthant 2 ∧
      projectedGradStep α₁ g₁ 3 = !₂[(0 : ℝ), 0] ∧
      projectedGradStep α₁ g₁ 3 ∈ nonnegOrthant 2 := by
  intro kEff f αStar α₀ g₀ α₁ g₁
  have hk_deriv : HasFDerivAt kEff (innerSL ℝ g₁) α₀ := by
    have h0 : HasFDerivAt (fun α : EuclideanSpace ℝ (Fin 2) ↦ 2 * α 0)
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) α₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).const_mul 2
    have h1 : HasFDerivAt (fun α : EuclideanSpace ℝ (Fin 2) ↦ α 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) α₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hsum := (h0.add h1).sub_const 3
    have heq : ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) = innerSL ℝ g₁ := by
      ext v; simp [g₁, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rwa [heq] at hsum
  have hf_α₀ : f α₀ = 3 := by simp [f, kEff, α₀]
  have hf_α₁ : f α₁ = 2 := by simp [f, kEff, α₁]; norm_num
  have hstep₀ : projectedGradStep α₀ g₀ 1 = α₁ := by
    ext i; fin_cases i
    · simp [projectedGradStep_apply, α₀, g₀, α₁]
    · simp [projectedGradStep_apply, α₀, g₀, α₁]; norm_num
  have harm₀ : projectedArmijoCond f α₀ g₀ ((1 : ℝ) / 10) (((1 : ℝ) / 2) ^ 0 * 1) := by
    rw [projectedArmijoCond_iff, pow_zero, one_mul, hstep₀, hf_α₁, hf_α₀]
    have hinner : inner ℝ g₀ (α₁ - α₀) = -5 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, g₀, α₁, α₀]; norm_num
    linarith
  refine ⟨?_, ?_, ?_, ?_, hf_α₀, ?_, ?_, ?_, ?_, hf_α₁, by linarith, ?_, ?_,
    projectedGradStep_mem _ _ _⟩
  · rw [mem_nonnegOrthant_iff]; intro i; fin_cases i <;> simp [αStar]
  · simp [f, kEff, αStar]; norm_num
  · intro α
    exact critObjective_le_of_eq (S := univ) (mem_univ _)
      (by simp [kEff, αStar]; norm_num) (mem_univ _)
  · rw [mem_nonnegOrthant_iff]; intro i; fin_cases i <;> simp [α₀]
  · have hneg : -innerSL ℝ g₁ = innerSL ℝ g₀ := by
      ext v; simp [g₁, g₀, PiLp.inner_apply, Fin.sum_univ_two]; ring
    rw [← hneg]
    exact hasFDerivAt_critObjective_of_lt hk_deriv (by simp [kEff, α₀])
  · ext i; fin_cases i
    · simp [fdGrad_apply, fdPartialDeriv_apply, f, kEff, α₀, g₀, EuclideanSpace.single]; norm_num
    · simp [fdGrad_apply, fdPartialDeriv_apply, f, kEff, α₀, g₀, EuclideanSpace.single]; norm_num
  · have hexp : projectedBacktrackExp f α₀ g₀ 1 ((1 : ℝ) / 10) ((1 : ℝ) / 2) = 0 := by
      classical
      have hex : ∃ ℓ : ℕ, projectedArmijoCond f α₀ g₀ ((1 : ℝ) / 10) (((1 : ℝ) / 2) ^ ℓ * 1) :=
        ⟨0, harm₀⟩
      simp only [projectedBacktrackExp_def, hex, ↓reduceDIte, Nat.find_eq_zero]
      exact harm₀
    rw [projectedArmijoStep_def, hexp, pow_zero, one_mul, hstep₀]
  · rw [mem_nonnegOrthant_iff]; intro i; fin_cases i <;> simp [α₁]
  · rw [mem_nonnegOrthant_iff, not_forall]
    exact ⟨0, by simp [unprojectedGradStep_apply, α₁, g₁]⟩
  · ext i; fin_cases i
    · simp [projectedGradStep_apply, α₁, g₁]
    · simp [projectedGradStep_apply, α₁, g₁]; norm_num

end ErrataAndRepairedAlgorithms

end Papers.arxiv_2409_14938
