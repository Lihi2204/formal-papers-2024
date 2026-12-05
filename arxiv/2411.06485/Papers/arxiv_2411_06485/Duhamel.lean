module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Dubus, Joseph Cunningham, Jérémie
   Roland, "New random compiler for Hamiltonians via Markov Chains", arXiv:2411.06485,
   https://arxiv.org/abs/2411.06485. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06485.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-!
# Product-state residual, variable-rate Grönwall, Duhamel estimates, and contraction

Formalization of the residual equations of Section 3 (`main.tex:300-348`), variable-rate integral
Grönwall, the unitary-interaction Duhamel estimate, **Eq. (17)** (`Eq:Ev_NormDelta0`), and the
unitarily-invariant-norm Master Contraction Theorem for Dubus–Cunningham–Roland
(`arXiv:2411.06485`, `main.tex`).
-/

public section

open Matrix Cslib.Quantum MeasureTheory Set
open scoped ENNReal Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2411_06485

/-- Local real normed-algebra instance on square complex matrices with the `ℓ²` operator norm. -/
noncomputable local instance instDuhamelL2OpNormedAlgebraReal {n : Type*} [Fintype n]
    [DecidableEq n] : NormedAlgebra ℝ (Matrix n n ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- Interval integral commutes with finite sums of continuous real-valued functions. -/
theorem intervalIntegral_finset_sum_of_continuous {β : Type*} (s : Finset β)
    (f : β → ℝ → ℝ) (a b : ℝ) (hf : ∀ k ∈ s, Continuous (f k)) :
    ∫ x in a..b, ∑ k ∈ s, f k x = ∑ k ∈ s, ∫ x in a..b, f k x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    have h1 : (fun x ↦ ∑ j ∈ insert k s, f j x) = fun x ↦ f k x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hk
    have hcont_rest : Continuous fun x ↦ ∑ j ∈ s, f j x :=
      continuous_finset_sum_of_continuous s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfk := (hf k (Finset.mem_insert_self k s)).intervalIntegrable (μ := volume) a b
    rw [h1, intervalIntegral.integral_add hfk (hcont_rest.intervalIntegrable (μ := volume) a b),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hk]

/-- **Variable-rate integral Grönwall inequality**: if `f, α, g` are continuous with `α ≥ 0` and
`f t ≤ c + ∫ τ in 0..t, (α τ * f τ + g τ)` for all `t ≥ 0`, then
`f t ≤ c * exp (∫ s in 0..t, α s) + ∫ τ in 0..t, exp (∫ s in τ..t, α s) * g τ` for `t ≥ 0`. -/
theorem integral_gronwall_var {f α g : ℝ → ℝ} {c : ℝ}
    (hf : Continuous f) (hα : Continuous α) (hg : Continuous g)
    (hα_nonneg : ∀ t, 0 ≤ α t)
    (hle : ∀ t, 0 ≤ t → f t ≤ c + ∫ τ in 0..t, (α τ * f τ + g τ))
    {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ c * Real.exp (∫ s in 0..t, α s) +
      ∫ τ in 0..t, Real.exp (∫ s in τ..t, α s) * g τ := by
  let F : ℝ → ℝ := fun s ↦ c + ∫ τ in 0..s, (α τ * f τ + g τ)
  let A : ℝ → ℝ := fun s ↦ ∫ u in 0..s, α u
  let H : ℝ → ℝ := fun s ↦ Real.exp (-A s) * F s - ∫ τ in 0..s, Real.exp (-A τ) * g τ
  have hF_deriv : ∀ s, HasDerivAt F (α s * f s + g s) s := fun s ↦
    (((hα.mul hf).add hg).integral_hasStrictDerivAt 0 s).hasDerivAt.const_add c
  have hA_deriv : ∀ s, HasDerivAt A (α s) s := fun s ↦
    (hα.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun s ↦ (hA_deriv s).continuousAt
  have hH_deriv : ∀ s, HasDerivAt H (Real.exp (-A s) * α s * (f s - F s)) s := fun s ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (-A u)) (-(Real.exp (-A s) * α s)) s :=
      ((hA_deriv s).neg.exp).congr_deriv (by change Real.exp (-A s) * -α s = _; ring)
    have h1 : HasDerivAt (fun u ↦ Real.exp (-A u) * F u)
        (-(Real.exp (-A s) * α s) * F s + Real.exp (-A s) * (α s * f s + g s)) s :=
      hexp.mul (hF_deriv s)
    have h2 : HasDerivAt (fun u ↦ ∫ τ in 0..u, Real.exp (-A τ) * g τ)
        (Real.exp (-A s) * g s) s :=
      (((Real.continuous_exp.comp hA_cont.neg).mul hg).integral_hasStrictDerivAt 0 s).hasDerivAt
    exact (h1.sub h2).congr_deriv (by ring)
  have hH_anti : AntitoneOn H (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun s ↦ (hH_deriv s).continuousAt).continuousOn
      (fun s _ ↦ (hH_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hH_deriv s).deriv]
        have hs0 : 0 ≤ s := (interior_subset hs : s ∈ Ici 0)
        have hsub : f s - F s ≤ 0 := sub_nonpos.mpr (hle s hs0)
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.exp_pos _).le (hα_nonneg s)) hsub)
  have hHt : H t ≤ H 0 := hH_anti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hH0 : H 0 = c := by simp [H, F, A]
  rw [hH0] at hHt
  have hFt : F t ≤ c * Real.exp (A t) +
      Real.exp (A t) * ∫ τ in 0..t, Real.exp (-A τ) * g τ := by
    have h1 : Real.exp (-A t) * F t ≤ c + ∫ τ in 0..t, Real.exp (-A τ) * g τ := by
      dsimp only [H] at hHt; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (A t)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_add] at h2
    linarith
  have hrew : Real.exp (A t) * ∫ τ in 0..t, Real.exp (-A τ) * g τ =
      ∫ τ in 0..t, Real.exp (∫ s in τ..t, α s) * g τ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    have hsplit : (∫ s in 0..τ, α s) + ∫ s in τ..t, α s = ∫ s in 0..t, α s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hα.intervalIntegrable 0 τ) (hα.intervalIntegrable τ t)
    dsimp only [A]
    linarith
  rw [hrew] at hFt
  exact (hle t ht).trans hFt

section ProjPi

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Projector `Π_w(X) := X - tr_M(X) ⊗ W` onto the zero-Markov-trace subspace (`main.tex:316`). -/
def projPi (w : κ → ℝ) (X : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  X - partialTraceRight X ⊗ₖ Matrix.diagonal (fun k ↦ (w k : ℂ))

/-- Unfolding formula for `projPi`. -/
theorem projPi_eq (w : κ → ℝ) (X : Matrix (ι × κ) (ι × κ) ℂ) :
    projPi w X = X - partialTraceRight X ⊗ₖ Matrix.diagonal (fun k ↦ (w k : ℂ)) := by
  simp [projPi]

/-- `tr_M(Π_w(X)) = 0` whenever `∑ k, w k = 1` (`main.tex:318`). -/
theorem partialTraceRight_projPi {w : κ → ℝ} (hw : ∑ k, w k = 1)
    (X : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight (projPi w X) = 0 := by
  unfold projPi
  rw [sub_eq_add_neg, partialTraceRight_add, ← neg_one_smul ℂ, partialTraceRight_smul,
    partialTraceRight_kronecker, Matrix.trace_diagonal]
  have hsum : ∑ k : κ, (w k : ℂ) = 1 := by exact_mod_cast hw
  rw [hsum, one_smul, neg_one_smul, add_neg_cancel]

/-- `Π_w` is idempotent whenever `∑ k, w k = 1`. -/
theorem projPi_idem {w : κ → ℝ} (hw : ∑ k, w k = 1) (X : Matrix (ι × κ) (ι × κ) ℂ) :
    projPi w (projPi w X) = projPi w X := by
  change projPi w X - partialTraceRight (projPi w X) ⊗ₖ Matrix.diagonal (fun k ↦ (w k : ℂ)) =
    projPi w X
  rw [partialTraceRight_projPi hw, Matrix.zero_kronecker, sub_zero]

end ProjPi

section ResidualAndDuhamel

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Product-state residual `𝓡(t) := 𝓟(t) - ρ(t) ⊗ W(t)` (`main.tex:304`). -/
noncomputable def residualState (H : ℝ → κ → Matrix ι ι ℂ) (A : ℝ → Matrix κ κ ℝ)
    (w : ℝ → κ → ℝ) (t : ℝ) (σ : Matrix ι ι ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  coupledState H A (w 0) t σ -
    partialTraceRight (coupledState H A (w 0) t σ) ⊗ₖ Matrix.diagonal (fun k ↦ (w t k : ℂ))

/-- Unfolding formula for `residualState`. -/
theorem residualState_eq (H : ℝ → κ → Matrix ι ι ℂ) (A : ℝ → Matrix κ κ ℝ)
    (w : ℝ → κ → ℝ) (t : ℝ) (σ : Matrix ι ι ℂ) :
    residualState H A w t σ = coupledState H A (w 0) t σ -
      partialTraceRight (coupledState H A (w 0) t σ) ⊗ₖ
        Matrix.diagonal (fun k ↦ (w t k : ℂ)) := by
  simp [residualState]

/-- Continuity of `s ↦ residualState H A w s σ`. -/
theorem continuous_residualState {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ}
    {w : ℝ → κ → ℝ} (hH : Continuous H) (hA : Continuous A) (hw : Continuous w)
    (σ : Matrix ι ι ℂ) :
    Continuous fun s ↦ residualState H A w s σ := by
  have hP := continuous_coupledState hH hA (w 0) σ
  exact hP.sub (continuous_kronecker (continuous_partialTraceRight hP) (continuous_diagonalReal hw))

/-- Property 3 (`main.tex:344`): `𝓡(0) = 0` whenever `∑ k, w 0 k = 1`. -/
theorem residualState_zero {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ}
    {w : ℝ → κ → ℝ} (hw0 : ∑ k, w 0 k = 1) (σ : Matrix ι ι ℂ) :
    residualState H A w 0 σ = 0 := by
  unfold residualState
  rw [coupledState_zero, partialTraceRight_kronecker, Matrix.trace_diagonal]
  have hsum : ∑ k : κ, (w 0 k : ℂ) = 1 := by exact_mod_cast hw0
  rw [hsum, one_smul, sub_self]

/-- Property 3 (`main.tex:344`): `𝓡(t)` is block-diagonal for every `t`. -/
theorem residualState_eq_blockDiag {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ}
    (hH : Continuous H) (hA : Continuous A) (w : ℝ → κ → ℝ) (σ : Matrix ι ι ℂ) (t : ℝ) :
    residualState H A w t σ = blockDiag (fun k ↦ diagBlock (residualState H A w t σ) k) := by
  unfold residualState
  rw [coupledState_eq_blockDiag hH hA (w 0) σ t, kronecker_diagonal_eq_blockDiag, ← blockDiag_sub]
  congr 1
  funext k
  rw [diagBlock_blockDiag]

/-- Property 5 (`main.tex:346`): `tr_M(𝓡(t)) = 0` whenever `∑ k, w t k = 1`. -/
theorem partialTraceRight_residualState {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ}
    {w : ℝ → κ → ℝ} {t : ℝ} (hwt : ∑ k, w t k = 1) (σ : Matrix ι ι ℂ) :
    partialTraceRight (residualState H A w t σ) = 0 :=
  partialTraceRight_projPi hwt (coupledState H A (w 0) t σ)

/-- Property 4 (`main.tex:345`): if `A` tracks `w` (`∂_t w = A(t)ᵀ w`) and `tr(σ) = 1`, then
`tr_Q(𝓟(t)) = W(t)` for all `t`. -/
theorem partialTraceLeft_coupledState_eq_weightDiag {H : ℝ → κ → Matrix ι ι ℂ}
    {A : ℝ → Matrix κ κ ℝ} {w : ℝ → κ → ℝ}
    (hH : Continuous H) (hA : Continuous A) (hRate : ∀ s, IsRateMatrix (A s))
    (hw : ∀ s i, HasDerivAt (fun u ↦ w u i) (((A s)ᵀ *ᵥ w s) i) s)
    {σ : Matrix ι ι ℂ} (hσ : σ.trace = 1) (t : ℝ) :
    partialTraceLeft (coupledState H A (w 0) t σ) = Matrix.diagonal (fun k ↦ (w t k : ℂ)) := by
  let L : ℝ → Matrix κ κ ℂ →L[ℝ] Matrix κ κ ℂ := fun s ↦
    ({ toFun := ctmcDissipator (A s)
       map_add' := fun P Q ↦ ctmcDissipator_add (A s) P Q
       map_smul' := fun r P ↦ by
         simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
           ctmcDissipator_smul] } : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ).toContinuousLinearMap
  have hL_cont : Continuous L := by
    let Φ : Matrix κ κ ℝ →L[ℝ] (Matrix κ κ ℂ →L[ℝ] Matrix κ κ ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦
            ({ toFun := ctmcDissipator M
               map_add' := fun P Q ↦ ctmcDissipator_add M P Q
               map_smul' := fun r P ↦ by
                 simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
                   ctmcDissipator_smul] } :
              Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ).toContinuousLinearMap
          map_add' := fun M₁ M₂ ↦ by
            ext P a b
            exact congrFun (congrFun (ctmcDissipator_add_left M₁ M₂ P) a) b
          map_smul' := fun r M ↦ by
            ext P a b
            exact congrFun (congrFun (ctmcDissipator_smul_left r M P) a) b }
    exact Φ.continuous.comp hA
  have hf_deriv : ∀ s, HasDerivAt (fun u ↦ partialTraceLeft (coupledState H A (w 0) u σ))
      (L s (partialTraceLeft (coupledState H A (w 0) s σ))) s := fun s ↦ by
    refine (hasDerivAt_partialTraceLeft (hasDerivAt_coupledState hH hA (w 0) σ s)).congr_deriv ?_
    change partialTraceLeft (totalLindbladian (H s) (A s) (coupledState H A (w 0) s σ)) =
      ctmcDissipator (A s) (partialTraceLeft (coupledState H A (w 0) s σ))
    rw [coupledState_eq_blockDiag hH hA (w 0) σ s]
    exact partialTraceLeft_totalLindbladian_blockDiag (H s) (A s) _
  have hg_deriv : ∀ s, HasDerivAt (fun u ↦ Matrix.diagonal (fun k ↦ (w u k : ℂ)))
      (L s (Matrix.diagonal (fun k ↦ (w s k : ℂ)))) s := fun s ↦ by
    refine (hasDerivAt_diagonalReal (hw s)).congr_deriv ?_
    change Matrix.diagonal (fun k ↦ ((((A s)ᵀ *ᵥ w s) k : ℝ) : ℂ)) =
      ctmcDissipator (A s) (Matrix.diagonal (fun k ↦ (w s k : ℂ)))
    exact (ctmcDissipator_diagonal_eq (hRate s) (w s)).1.symm
  have h0 : partialTraceLeft (coupledState H A (w 0) 0 σ) =
      Matrix.diagonal (fun k ↦ (w 0 k : ℂ)) := by
    rw [coupledState_zero, partialTraceLeft_kronecker, hσ, one_smul]
  exact congrFun (hL_cont.eq_of_hasDerivAt_clm_apply hf_deriv hg_deriv h0) t

/-- Property 5 (`main.tex:346`): each diagonal block of `𝓡(t)` is traceless when `tr(σ) = 1`. -/
theorem trace_diagBlock_residualState {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ}
    {w : ℝ → κ → ℝ} (hH : Continuous H) (hA : Continuous A) (hRate : ∀ s, IsRateMatrix (A s))
    (hw : ∀ s i, HasDerivAt (fun u ↦ w u i) (((A s)ᵀ *ᵥ w s) i) s)
    (hwsum : ∀ s, ∑ k, w s k = 1)
    {σ : Matrix ι ι ℂ} (hσ : σ.trace = 1) (t : ℝ) (k : κ) :
    (diagBlock (residualState H A w t σ) k).trace = 0 := by
  have hP := partialTraceLeft_coupledState_eq_weightDiag hH hA hRate hw hσ t
  have hρ_tr : (partialTraceRight (coupledState H A (w 0) t σ)).trace = 1 := by
    rw [trace_partialTraceRight, ← trace_partialTraceLeft, hP, Matrix.trace_diagonal]
    exact_mod_cast hwsum t
  have hP_tr : (diagBlock (coupledState H A (w 0) t σ) k).trace = (w t k : ℂ) := by
    have hdiag := congrFun (congrFun hP k) k
    rw [coupledState_eq_blockDiag hH hA (w 0) σ t, partialTraceLeft_blockDiag] at hdiag
    simpa [Matrix.diagonal_apply] using hdiag
  have hsub : diagBlock (residualState H A w t σ) k =
      diagBlock (coupledState H A (w 0) t σ) k -
        (w t k : ℂ) • partialTraceRight (coupledState H A (w 0) t σ) := by
    ext i j
    simp [residualState, diagBlock_apply, Matrix.kroneckerMap_apply, mul_comm]
  rw [hsub, Matrix.trace_sub, Matrix.trace_smul, hP_tr, hρ_tr, smul_eq_mul, mul_one, sub_self]

/-- **Eq. (14)** (`Eq:Evol_rho`, `main.tex:302`): governing ODE for the simulated quantum state
`ρ(t) = S_t(σ)`:
`∂_t ρ(t) = -i [H(t), ρ(t)] - i tr_M([ℋ(t), 𝓡(t)])`. -/
theorem hasDerivAt_simChannel {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ}
    {w : ℝ → κ → ℝ} (hH : Continuous H) (hA : Continuous A) (σ : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun s ↦ simChannel H A (w 0) hH hA s σ)
      ((-Complex.I) • (targetHam (w t) (H t) * simChannel H A (w 0) hH hA t σ -
          simChannel H A (w 0) hH hA t σ * targetHam (w t) (H t)) +
        (-Complex.I) • partialTraceRight
          (controlledHam (H t) * residualState H A w t σ -
            residualState H A w t σ * controlledHam (H t))) t := by
  have hd : HasDerivAt (fun s ↦ partialTraceRight (coupledState H A (w 0) s σ))
      (partialTraceRight (totalLindbladian (H t) (A t) (coupledState H A (w 0) t σ))) t :=
    hasDerivAt_partialTraceRight (hasDerivAt_coupledState hH hA (w 0) σ t)
  simp_rw [simChannel_apply]
  refine hd.congr_deriv ?_
  rw [totalLindbladian_eq, partialTraceRight_add, partialTraceRight_coupledDissipator, add_zero,
    partialTraceRight_smul]
  set P := coupledState H A (w 0) t σ
  set ρ := partialTraceRight P
  set W : Matrix κ κ ℂ := Matrix.diagonal (fun k ↦ (w t k : ℂ))
  have hP : P = residualState H A w t σ + ρ ⊗ₖ W := by
    simp [residualState, P, ρ, W]
  have hcomm_prod : partialTraceRight (controlledHam (H t) * (ρ ⊗ₖ W) -
      (ρ ⊗ₖ W) * controlledHam (H t)) =
      targetHam (w t) (H t) * ρ - ρ * targetHam (w t) (H t) := by
    rw [controlledHam_eq_blockDiag, kronecker_diagonal_eq_blockDiag, blockDiag_commutator,
      partialTraceRight_blockDiag, targetHam_eq_sum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by
      simp only [Matrix.smul_mul, Matrix.mul_smul]
  conv_lhs => rw [hP]
  rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, partialTraceRight_add, hcomm_prod,
    smul_add, add_comm]

/-- **Eq. (15)** (`Eq:Evol_STP_Gen`, `main.tex:308-311`): general ODE for the product-state
residual `𝓡(t)` whenever `A(t)` tracks `w(t)` (`∂_t w = A(t)ᵀ w`). -/
theorem hasDerivAt_residualState_general {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ}
    {w : ℝ → κ → ℝ} (hH : Continuous H) (hA : Continuous A) (hRate : ∀ s, IsRateMatrix (A s))
    (hw : ∀ s i, HasDerivAt (fun u ↦ w u i) (((A s)ᵀ *ᵥ w s) i) s)
    (σ : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun s ↦ residualState H A w s σ)
      ((-Complex.I) • projPi (w t) (controlledHam (H t) * residualState H A w t σ -
          residualState H A w t σ * controlledHam (H t)) +
        coupledDissipator (A t) (residualState H A w t σ) +
        (-Complex.I) • ((controlledHam (H t) - targetHam (w t) (H t) ⊗ₖ (1 : Matrix κ κ ℂ)) *
          (simChannel H A (w 0) hH hA t σ ⊗ₖ Matrix.diagonal (fun k ↦ (w t k : ℂ))) -
          (simChannel H A (w 0) hH hA t σ ⊗ₖ Matrix.diagonal (fun k ↦ (w t k : ℂ))) *
          (controlledHam (H t) - targetHam (w t) (H t) ⊗ₖ (1 : Matrix κ κ ℂ)))) t := by
  have hP_d := hasDerivAt_coupledState hH hA (w 0) σ t
  have hρ_d := hasDerivAt_simChannel (w := w) hH hA σ t
  have hW_d : HasDerivAt (fun s ↦ Matrix.diagonal (fun k ↦ (w s k : ℂ)))
      (Matrix.diagonal (fun k ↦ ((((A t)ᵀ *ᵥ w t) k : ℝ) : ℂ))) t :=
    hasDerivAt_diagonalReal (hw t)
  have hprod_d := hasDerivAt_kronecker hρ_d hW_d
  have hsub := hP_d.sub hprod_d
  simp only [simChannel_apply] at hsub
  refine hsub.congr_deriv ?_
  set P := coupledState H A (w 0) t σ
  set ρ := partialTraceRight P
  set W : Matrix κ κ ℂ := Matrix.diagonal (fun k ↦ (w t k : ℂ))
  set R := residualState H A w t σ
  set ℋ := controlledHam (H t)
  set Hbar := targetHam (w t) (H t)
  have hdiss_prod : coupledDissipator (A t) (ρ ⊗ₖ W) =
      ρ ⊗ₖ Matrix.diagonal (fun k ↦ ((((A t)ᵀ *ᵥ w t) k : ℝ) : ℂ)) := by
    rw [kronecker_diagonal_eq_blockDiag, coupledDissipator_blockDiag,
      kronecker_diagonal_eq_blockDiag]
    congr 1
    funext k
    rw [(hRate t).transpose_mulVec_eq_flux (w t) k]
    push_cast
    rw [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
    simp_rw [smul_smul]
    rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_mul]
  have hdiss_P : coupledDissipator (A t) P =
      coupledDissipator (A t) R + ρ ⊗ₖ Matrix.diagonal (fun k ↦ ((((A t)ᵀ *ᵥ w t) k : ℝ) : ℂ)) := by
    have hPeq : P = R + ρ ⊗ₖ W := by simp [R, residualState, P, ρ, W]
    conv_lhs => rw [hPeq]
    rw [coupledDissipator_add, hdiss_prod]
  have hcomm_kron : (Hbar ⊗ₖ (1 : Matrix κ κ ℂ)) * (ρ ⊗ₖ W) -
      (ρ ⊗ₖ W) * (Hbar ⊗ₖ (1 : Matrix κ κ ℂ)) = (Hbar * ρ - ρ * Hbar) ⊗ₖ W := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply]
    ring
  have hPeq : P = R + ρ ⊗ₖ W := by simp [R, residualState, P, ρ, W]
  simp only [totalLindbladian_eq, projPi, simChannel_apply, hdiss_P]
  conv_lhs => rw [hPeq]
  rw [Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul]
  have hcomm_cancel :
      (ℋ * (ρ ⊗ₖ W) - Hbar ⊗ₖ (1 : Matrix κ κ ℂ) * (ρ ⊗ₖ W)) -
        ((ρ ⊗ₖ W) * ℋ - (ρ ⊗ₖ W) * (Hbar ⊗ₖ (1 : Matrix κ κ ℂ))) =
      (ℋ * (ρ ⊗ₖ W) - (ρ ⊗ₖ W) * ℋ) - (Hbar * ρ - ρ * Hbar) ⊗ₖ W := by
    rw [← hcomm_kron]; abel
  rw [hcomm_cancel]
  simp only [smul_sub, smul_add]
  abel

/-- **Eq. (18)** (`Eq:Evol_ST_Sym`, `main.tex:335`): for the balanced scheme with rates
`a_j(t) = w'_j(t) + λ(t) w_j(t)` (where `∑ w_j(t) = 1`), the residual `𝓡(t)` satisfies
`∂_t 𝓡 = -i Π_w([ℋ, 𝓡]) - λ 𝓡 - i [ℋ - H ⊗ 1, ρ ⊗ W]` (exact even for time-dependent `w`). -/
theorem hasDerivAt_residualState_balanced {H : ℝ → κ → Matrix ι ι ℂ}
    {w w' : ℝ → κ → ℝ} {lam : ℝ → ℝ}
    (hH : Continuous H) (hw' : Continuous w') (hlam : Continuous lam)
    (hw_deriv : ∀ s i, HasDerivAt (fun u ↦ w u i) (w' s i) s)
    (hw_sum : ∀ s, ∑ k, w s k = 1)
    (ha_nonneg : ∀ s k, 0 ≤ w' s k + lam s * w s k)
    (σ : Matrix ι ι ℂ) (t : ℝ) :
    let a : ℝ → κ → ℝ := fun s k ↦ w' s k + lam s * w s k
    let A : ℝ → Matrix κ κ ℝ := fun s ↦ balancedRateMatrix (a s)
    HasDerivAt (fun s ↦ residualState H A w s σ)
      ((-Complex.I) • projPi (w t) (controlledHam (H t) * residualState H A w t σ -
          residualState H A w t σ * controlledHam (H t)) -
        lam t • residualState H A w t σ +
        (-Complex.I) • ((controlledHam (H t) - targetHam (w t) (H t) ⊗ₖ (1 : Matrix κ κ ℂ)) *
          (partialTraceRight (coupledState H A (w 0) t σ) ⊗ₖ
            Matrix.diagonal (fun k ↦ (w t k : ℂ))) -
          (partialTraceRight (coupledState H A (w 0) t σ) ⊗ₖ
            Matrix.diagonal (fun k ↦ (w t k : ℂ))) *
          (controlledHam (H t) - targetHam (w t) (H t) ⊗ₖ (1 : Matrix κ κ ℂ)))) t := by
  intro a A
  have hw_cont : Continuous w :=
    continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s k).continuousAt
  have ha_cont : Continuous a :=
    continuous_pi fun k ↦ ((continuous_apply k).comp hw').add
      (hlam.mul ((continuous_apply k).comp hw_cont))
  have hA_cont : Continuous A := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [A, balancedRateMatrix_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact ((continuous_apply j).comp ha_cont).sub
        (continuous_finset_sum_of_continuous Finset.univ (fun k s ↦ a s k)
          fun k _ ↦ (continuous_apply k).comp ha_cont)
    · simp only [hij, ↓reduceIte]
      exact (continuous_apply j).comp ha_cont
  have hw'_sum : ∀ s, ∑ k, w' s k = 0 := fun s ↦ by
    have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ hw_deriv s k)
    have hconst : (fun u ↦ ∑ k : κ, w u k) = fun _ ↦ (1 : ℝ) := funext hw_sum
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const s (1 : ℝ))
  have ha_sum : ∀ s, ∑ k, a s k = lam s := fun s ↦ by
    simp only [a, Finset.sum_add_distrib, hw'_sum s, zero_add, ← Finset.mul_sum, hw_sum s, mul_one]
  have hw_tracks : ∀ s i, HasDerivAt (fun u ↦ w u i) (((A s)ᵀ *ᵥ w s) i) s := fun s i ↦ by
    refine (hw_deriv s i).congr_deriv ?_
    rw [balancedRateMatrix_transpose_mulVec (a s) (w s) (hw_sum s) i, ha_sum s]
    dsimp only [a]
    ring
  have hRate : ∀ s, IsRateMatrix (A s) := fun s ↦ isRateMatrix_balancedRateMatrix (ha_nonneg s)
  have hgen := hasDerivAt_residualState_general hH hA_cont hRate hw_tracks σ t
  refine hgen.congr_deriv ?_
  have hR_bd := residualState_eq_blockDiag hH hA_cont w σ t
  have hR_tr : partialTraceRight (residualState H A w t σ) = 0 :=
    partialTraceRight_residualState (hw_sum t) σ
  have hdiss_R : coupledDissipator (A t) (residualState H A w t σ) =
      -(lam t • residualState H A w t σ) := by
    have h1 := totalLindbladian_balanced_blockDiag (H t) (a t)
      (fun k ↦ diagBlock (residualState H A w t σ) k)
    rw [← hR_bd, totalLindbladian_eq, hR_tr, Matrix.zero_kronecker, add_zero, ha_sum t] at h1
    have h2 : coupledDissipator (A t) (residualState H A w t σ) =
        -((lam t : ℂ) • residualState H A w t σ) := by
      have h3 : (-Complex.I) • (controlledHam (H t) * residualState H A w t σ -
          residualState H A w t σ * controlledHam (H t)) +
          coupledDissipator (A t) (residualState H A w t σ) =
        (-Complex.I) • (controlledHam (H t) * residualState H A w t σ -
          residualState H A w t σ * controlledHam (H t)) -
          (lam t : ℂ) • residualState H A w t σ := h1
      rw [sub_eq_add_neg] at h3
      exact add_left_cancel h3
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact h2
  rw [hdiss_R, simChannel_apply]
  abel

/-- **Universal unitary-interaction Duhamel estimate**: if a smooth matrix curve `X` solves
`X'(t) = -i [H(t), X(t)] - λ(t) X(t) + F(t)` with continuous Hermitian `H`, continuous `λ`, and
continuous `F`, then for ANY unitarily invariant seminorm `N` and every `0 ≤ t`,
`N(X(t)) ≤ exp(-∫_0^t λ) N(X(0)) + ∫_0^t exp(-∫_τ^t λ) N(F(τ)) dτ`. -/
theorem unitarilyInvariantSeminorm_le_of_hasDerivAt_commutator_damped
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι))
    {H X F : ℝ → Matrix ι ι ℂ} {lam : ℝ → ℝ}
    (hH : Continuous H) (hHerm : ∀ s, (H s).IsHermitian)
    (hlam : Continuous lam) (hF : Continuous F)
    (hX : ∀ s, HasDerivAt X
      ((-Complex.I) • (H s * X s - X s * H s) - lam s • X s + F s) s)
    {t : ℝ} (ht : 0 ≤ t) :
    N (X t).toEuclideanLin ≤
      Real.exp (-∫ s in 0..t, lam s) * N (X 0).toEuclideanLin +
        ∫ τ in 0..t, Real.exp (-∫ s in τ..t, lam s) * N (F τ).toEuclideanLin := by
  let U : ℝ → Matrix ι ι ℂ := unitaryPropagator H
  have hU_mem : ∀ s, U s ∈ unitaryGroup ι ℂ := unitaryPropagator_mem_unitaryGroup hH hHerm
  have hU_deriv : ∀ s, HasDerivAt U ((-Complex.I) • H s * U s) s :=
    hasDerivAt_unitaryPropagator hH
  have hUstar_deriv : ∀ s, HasDerivAt (fun u ↦ (U u)ᴴ) ((U s)ᴴ * (Complex.I • H s)) s := fun s ↦ by
    refine (hasDerivAt_conjTranspose (hU_deriv s)).congr_deriv ?_
    rw [conjTranspose_mul, conjTranspose_smul, (hHerm s).eq, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg]
  let L : ℝ → ℝ := fun s ↦ ∫ u in 0..s, lam u
  have hL_deriv : ∀ s, HasDerivAt L (lam s) s := fun s ↦
    (hlam.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hL_cont : Continuous L := continuous_iff_continuousAt.mpr fun s ↦ (hL_deriv s).continuousAt
  let Y : ℝ → Matrix ι ι ℂ := fun s ↦ Real.exp (L s) • ((U s)ᴴ * X s * U s)
  have hY_deriv : ∀ s, HasDerivAt Y (Real.exp (L s) • ((U s)ᴴ * F s * U s)) s := fun s ↦ by
    have hconj : HasDerivAt (fun u ↦ (U u)ᴴ * X u * U u)
        ((U s)ᴴ * (-lam s • X s + F s) * U s) s := by
      have h1 := ((hUstar_deriv s).mul (hX s)).mul (hU_deriv s)
      refine h1.congr_deriv ?_
      simp only [Pi.mul_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, neg_smul,
        Matrix.mul_assoc]
      module
    have h2 := ((hL_deriv s).exp).smul hconj
    refine h2.congr_deriv ?_
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
    module
  have hF_integrand_cont : Continuous fun s ↦ Real.exp (L s) • ((U s)ᴴ * F s * U s) :=
    (Real.continuous_exp.comp hL_cont).smul
      (((continuous_conjTranspose (continuous_unitaryPropagator hH)).mul hF).mul
        (continuous_unitaryPropagator hH))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ ↦ hY_deriv s) (hF_integrand_cont.intervalIntegrable 0 t)
  have hY0 : Y 0 = X 0 := by simp [Y, U, L]
  have hYt : Y t = X 0 + ∫ τ in 0..t, Real.exp (L τ) • ((U τ)ᴴ * F τ * U τ) := by
    rw [hY0] at hftc
    exact eq_add_of_sub_eq' hftc.symm
  have hN_Yt : N (Y t).toEuclideanLin = Real.exp (L t) * N (X t).toEuclideanLin := by
    dsimp only [Y]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_smul_eq_mul, RCLike.norm_ofReal,
      abs_of_pos (Real.exp_pos _)]
    have hUstar : (U t)ᴴ ∈ unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp (hU_mem t)
    rw [unitarilyInvariantSeminorm_unitary_mul_mul_unitary N (X t) hUstar (hU_mem t)]
  have hN_le : Real.exp (L t) * N (X t).toEuclideanLin ≤
      N (X 0).toEuclideanLin + ∫ τ in 0..t, Real.exp (L τ) * N (F τ).toEuclideanLin := by
    rw [← hN_Yt, hYt, map_add]
    refine (map_add_le_add _ _ _).trans (add_le_add le_rfl ?_)
    refine (unitarilyInvariantSeminorm_intervalIntegral_le N hF_integrand_cont ht).trans_eq ?_
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_smul_eq_mul, RCLike.norm_ofReal,
      abs_of_pos (Real.exp_pos _)]
    have hUstar : (U τ)ᴴ ∈ unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp (hU_mem τ)
    rw [unitarilyInvariantSeminorm_unitary_mul_mul_unitary N (F τ) hUstar (hU_mem τ)]
  have hmul := mul_le_mul_of_nonneg_left hN_le (Real.exp_pos (-L t)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_add,
    ← intervalIntegral.integral_const_mul] at hmul
  refine hmul.trans_eq ?_
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  have hsplit : (∫ s in 0..τ, lam s) + ∫ s in τ..t, lam s = ∫ s in 0..t, lam s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hlam.intervalIntegrable 0 τ) (hlam.intervalIntegrable τ t)
  have hexp_eq : -L t + L τ = -∫ s in τ..t, lam s := by
    dsimp only [L]; linarith
  rw [hexp_eq]

/-- **Eq. (17)** (`Eq:Ev_NormDelta0`, `main.tex:327`): for any unitarily invariant seminorm `N`
and `0 ≤ t`,
`N((E_t - S_t)(σ)) ≤ ∫_0^t N(tr_M([ℋ(τ), 𝓡(τ)])) dτ`. -/
theorem unitarilyInvariantSeminorm_exact_sub_sim_le
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι))
    {H : ℝ → κ → Matrix ι ι ℂ} {A : ℝ → Matrix κ κ ℝ} {w : ℝ → κ → ℝ}
    (hH : Continuous H) (hHerm : ∀ s k, (H s k).IsHermitian)
    (hA : Continuous A) (hw : Continuous w) (hw0 : ∑ k, w 0 k = 1)
    (σ : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    N (exactChannel (fun s ↦ targetHam (w s) (H s)) t σ -
        simChannel H A (w 0) hH hA t σ).toEuclideanLin ≤
      ∫ τ in 0..t, N (partialTraceRight
        (controlledHam (H τ) * residualState H A w τ σ -
          residualState H A w τ σ * controlledHam (H τ))).toEuclideanLin := by
  let Hbar : ℝ → Matrix ι ι ℂ := fun s ↦ targetHam (w s) (H s)
  have hHbar_cont : Continuous Hbar := continuous_targetHam hw hH
  have hHbar_herm : ∀ s, (Hbar s).IsHermitian := fun s ↦ isHermitian_targetHam (w s) (hHerm s)
  let Δρ : ℝ → Matrix ι ι ℂ := fun s ↦
    exactChannel Hbar s σ - simChannel H A (w 0) hH hA s σ
  let F : ℝ → Matrix ι ι ℂ := fun s ↦
    Complex.I • partialTraceRight
      (controlledHam (H s) * residualState H A w s σ -
        residualState H A w s σ * controlledHam (H s))
  have hR_cont : Continuous fun s ↦ residualState H A w s σ :=
    continuous_residualState hH hA hw σ
  have hF_cont : Continuous F := by
    have hctrl := continuous_controlledHam hH
    exact (continuous_partialTraceRight
      ((hctrl.mul hR_cont).sub (hR_cont.mul hctrl))).const_smul Complex.I
  have hΔ_deriv : ∀ s, HasDerivAt Δρ
      ((-Complex.I) • (Hbar s * Δρ s - Δρ s * Hbar s) - (0 : ℝ) • Δρ s + F s) s := fun s ↦ by
    refine ((hasDerivAt_exactChannel hHbar_cont hHbar_herm σ s).sub
      (hasDerivAt_simChannel (w := w) hH hA σ s)).congr_deriv ?_
    simp only [Δρ, F, zero_smul, sub_zero, Matrix.mul_sub, Matrix.sub_mul]
    module
  have hbound := unitarilyInvariantSeminorm_le_of_hasDerivAt_commutator_damped N
    hHbar_cont hHbar_herm continuous_const hF_cont hΔ_deriv ht
  have hΔ0 : Δρ 0 = 0 := by
    dsimp only [Δρ]
    rw [exactChannel_zero, simChannel_zero hw0 hH hA σ, sub_self]
  simp only [hΔ0, map_zero, intervalIntegral.integral_zero, neg_zero, Real.exp_zero, mul_zero,
    zero_add, one_mul] at hbound
  refine hbound.trans_eq ?_
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [F, map_smul, map_smul_eq_mul, Complex.norm_I, one_mul]

/-- **Master Contraction Theorem**: for any balanced scheme with nonnegative rates `a_k(t) ≥ 0`,
Hermitian Hamiltonians `H_k(t)`, initial probability distribution `w₀`, ANY unitarily invariant
seminorm `N`, every `t ≥ 0`, and EVERY matrix `σ`, `N(S_t(σ)) ≤ N(σ)`. -/
theorem unitarilyInvariantSeminorm_simChannel_le
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι))
    {H : ℝ → κ → Matrix ι ι ℂ} {a : ℝ → κ → ℝ} {w0 : κ → ℝ}
    (hH : Continuous H) (hHerm : ∀ s k, (H s k).IsHermitian)
    (ha : Continuous a) (ha_nonneg : ∀ s k, 0 ≤ a s k)
    (hw0_nonneg : ∀ k, 0 ≤ w0 k) (hw0_sum : ∑ k, w0 k = 1)
    (σ : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let A : ℝ → Matrix κ κ ℝ := fun s ↦ balancedRateMatrix (a s)
    N (partialTraceRight (coupledState H A w0 t σ)).toEuclideanLin ≤ N σ.toEuclideanLin := by
  intro A
  have hA_cont : Continuous A := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [A, balancedRateMatrix_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact ((continuous_apply j).comp ha).sub
        (continuous_finset_sum_of_continuous Finset.univ (fun k s ↦ a s k)
          fun k _ ↦ (continuous_apply k).comp ha)
    · simp only [hij, ↓reduceIte]
      exact (continuous_apply j).comp ha
  let lam : ℝ → ℝ := fun s ↦ ∑ k, a s k
  have hlam_cont : Continuous lam :=
    continuous_finset_sum_of_continuous Finset.univ (fun k s ↦ a s k)
      fun k _ ↦ (continuous_apply k).comp ha
  have hlam_nonneg : ∀ s, 0 ≤ lam s := fun s ↦ Finset.sum_nonneg fun k _ ↦ ha_nonneg s k
  let P : ℝ → Matrix (ι × κ) (ι × κ) ℂ := fun s ↦ coupledState H A w0 s σ
  let ρ : ℝ → Matrix ι ι ℂ := fun s ↦ partialTraceRight (P s)
  have hP_cont : Continuous P := continuous_coupledState hH hA_cont w0 σ
  have hρ_cont : Continuous ρ := continuous_partialTraceRight hP_cont
  have hblock_le : ∀ k (s : ℝ), 0 ≤ s →
      N (diagBlock (P s) k).toEuclideanLin ≤
        Real.exp (-∫ u in 0..s, lam u) * (w0 k * N σ.toEuclideanLin) +
          ∫ τ in 0..s, Real.exp (-∫ u in τ..s, lam u) * (a τ k * N (ρ τ).toEuclideanLin) := by
    intro k s hs
    have hHk_cont : Continuous fun u ↦ H u k := (continuous_apply k).comp hH
    have hFk_cont : Continuous fun u ↦ a u k • ρ u :=
      ((continuous_apply k).comp ha).smul hρ_cont
    have hderiv_k : ∀ u, HasDerivAt (fun v ↦ diagBlock (P v) k)
        ((-Complex.I) • (H u k * diagBlock (P u) k - diagBlock (P u) k * H u k) -
          lam u • diagBlock (P u) k + a u k • ρ u) u := fun u ↦ by
      refine (hasDerivAt_diagBlock k (hasDerivAt_coupledState hH hA_cont w0 σ u)).congr_deriv ?_
      have hbd := coupledState_eq_blockDiag hH hA_cont w0 σ u
      dsimp only [P, ρ]
      conv_lhs => rw [hbd]
      rw [totalLindbladian_balanced_blockDiag (H u) (a u), controlledHam_eq_blockDiag,
        blockDiag_commutator, ← blockDiag_smul, ← blockDiag_smul, ← blockDiag_sub,
        kronecker_diagonal_eq_blockDiag, ← blockDiag_add, diagBlock_blockDiag, ← hbd]
      simp only [lam, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    have hduhamel := unitarilyInvariantSeminorm_le_of_hasDerivAt_commutator_damped N
      hHk_cont (fun u ↦ hHerm u k) hlam_cont hFk_cont hderiv_k hs
    refine hduhamel.trans_eq ?_
    have h0 : diagBlock (P 0) k = (w0 k : ℂ) • σ := by
      simp [P, coupledState_zero, kronecker_diagonal_eq_blockDiag]
    rw [h0, map_smul, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (hw0_nonneg k)]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_smul_eq_mul, RCLike.norm_ofReal,
      abs_of_nonneg (ha_nonneg τ k)]
  let L : ℝ → ℝ := fun s ↦ ∫ u in 0..s, lam u
  have hL_cont : Continuous L := continuous_iff_continuousAt.mpr fun s ↦
    (hlam_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  let f : ℝ → ℝ := fun s ↦ Real.exp (L s) * N (ρ s).toEuclideanLin
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp hL_cont).mul ((continuous_unitarilyInvariantSeminorm N).comp hρ_cont)
  have hf_le : ∀ s, 0 ≤ s → f s ≤ N σ.toEuclideanLin + ∫ τ in 0..s, (lam τ * f τ + 0) := by
    intro s hs
    have hρ_sum : ρ s = ∑ k : κ, diagBlock (P s) k := by
      dsimp only [ρ, P]
      conv_lhs => rw [coupledState_eq_blockDiag hH hA_cont w0 σ s]
      exact partialTraceRight_blockDiag _
    have hN_sum : N (ρ s).toEuclideanLin ≤ ∑ k : κ, N (diagBlock (P s) k).toEuclideanLin := by
      rw [hρ_sum, map_sum]
      clear hρ_sum
      induction (Finset.univ : Finset κ) using Finset.induction with
      | empty => simp
      | insert k S hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        exact (map_add_le_add _ _ _).trans (add_le_add le_rfl ih)
    have hsum_le : N (ρ s).toEuclideanLin ≤
        Real.exp (-L s) * N σ.toEuclideanLin +
          ∫ τ in 0..s, Real.exp (-∫ u in τ..s, lam u) * (lam τ * N (ρ τ).toEuclideanLin) := by
      calc N (ρ s).toEuclideanLin
          ≤ ∑ k : κ, N (diagBlock (P s) k).toEuclideanLin := hN_sum
        _ ≤ ∑ k : κ, (Real.exp (-L s) * (w0 k * N σ.toEuclideanLin) +
              ∫ τ in 0..s, Real.exp (-∫ u in τ..s, lam u) *
                (a τ k * N (ρ τ).toEuclideanLin)) :=
            Finset.sum_le_sum fun k _ ↦ hblock_le k s hs
        _ = Real.exp (-L s) * N σ.toEuclideanLin +
              ∫ τ in 0..s, Real.exp (-∫ u in τ..s, lam u) *
                (lam τ * N (ρ τ).toEuclideanLin) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.mul_sum, ← Finset.sum_mul, hw0_sum, one_mul]
            · rw [← intervalIntegral_finset_sum_of_continuous Finset.univ
                (fun k τ ↦ Real.exp (-∫ u in τ..s, lam u) * (a τ k * N (ρ τ).toEuclideanLin))]
              · refine intervalIntegral.integral_congr fun τ _ ↦ ?_
                rw [← Finset.mul_sum, ← Finset.sum_mul]
              · intro k _
                have hcont_exp : Continuous fun τ ↦ Real.exp (-∫ u in τ..s, lam u) := by
                  have hrew : (fun τ ↦ Real.exp (-∫ u in τ..s, lam u)) =
                      fun τ ↦ Real.exp (L τ - L s) := by
                    funext τ
                    congr 1
                    have hsp : (∫ u in 0..τ, lam u) + ∫ u in τ..s, lam u = ∫ u in 0..s, lam u :=
                      intervalIntegral.integral_add_adjacent_intervals
                        (hlam_cont.intervalIntegrable 0 τ) (hlam_cont.intervalIntegrable τ s)
                    dsimp only [L]; linarith
                  rw [hrew]
                  exact Real.continuous_exp.comp (hL_cont.sub continuous_const)
                exact hcont_exp.mul (((continuous_apply k).comp ha).mul
                  ((continuous_unitarilyInvariantSeminorm N).comp hρ_cont))
    have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (L s)).le
    rw [mul_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      ← intervalIntegral.integral_const_mul] at hmul
    refine hmul.trans_eq ?_
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [add_zero, f]
    have hsp : (∫ u in 0..τ, lam u) + ∫ u in τ..s, lam u = ∫ u in 0..s, lam u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hlam_cont.intervalIntegrable 0 τ) (hlam_cont.intervalIntegrable τ s)
    have hsub : L s + -(∫ u in τ..s, lam u) = L τ := by dsimp only [L]; linarith
    rw [← mul_assoc, ← Real.exp_add, hsub]
    ring
  have hgr := integral_gronwall_var hf_cont hlam_cont continuous_const hlam_nonneg hf_le ht
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hgr
  have hpos : 0 < Real.exp (L t) := Real.exp_pos (L t)
  dsimp only [f] at hgr
  nlinarith

/-- Specialization of the Master Contraction Theorem to all Schatten `p`-norms (`1 ≤ p ≤ ∞`):
`‖S_t(σ)‖_p ≤ ‖σ‖_p` for every `t ≥ 0` and every matrix `σ`. -/
theorem schattenNorm_simChannel_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : ℝ → κ → Matrix ι ι ℂ} {a : ℝ → κ → ℝ} {w0 : κ → ℝ}
    (hH : Continuous H) (hHerm : ∀ s k, (H s k).IsHermitian)
    (ha : Continuous a) (ha_nonneg : ∀ s k, 0 ≤ a s k)
    (hw0_nonneg : ∀ k, 0 ≤ w0 k) (hw0_sum : ∑ k, w0 k = 1)
    (σ : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    schattenNorm p (partialTraceRight (coupledState H (fun s ↦ balancedRateMatrix (a s)) w0 t σ)) ≤
      schattenNorm p σ := by
  rw [schattenNorm_eq_uis, schattenNorm_eq_uis]
  exact unitarilyInvariantSeminorm_simChannel_le _ hH hHerm ha ha_nonneg hw0_nonneg hw0_sum σ ht

end ResidualAndDuhamel

end Papers.arxiv_2411_06485
