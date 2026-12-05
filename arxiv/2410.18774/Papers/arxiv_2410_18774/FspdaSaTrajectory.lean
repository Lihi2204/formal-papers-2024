module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18774.FspdaSaPl

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Horizon Stochastic Trajectories and Iterated PL Convergence for `FSPDA-SA`

This module constructs the finite-horizon primal-dual trajectory API for `FSPDA-SA`
(`arXiv:2410.18774`) on the canonical finite product sample space `Fin T → ((∀ i, Ξ_i i) × Ξ_a)`
equipped with `Measure.pi (fun _ : Fin T ↦ (Measure.pi P_i).prod P_a)` under standard Lean axioms,
proves exact agreement with the infinite-horizon recursion `fspdaSaTraj`, establishes multi-step
$L^1$ integrability and expected Lyapunov descent across any horizon $t$, and derives the $T$-step
geometric Polyak–Łojasiewicz convergence bound.

## Main declarations

- **Finite-horizon product-measure trajectory API**:
  `fspdaSaTermState`, `fspdaSaTermState_zero`, `fspdaSaTermState_succ`, `fspdaSaFinTraj`,
  `fspdaSaFinTraj_def`, `fspdaSaFinTraj_zero`, `fspdaSaFinTraj_last`,
  `fspdaSaFinTraj_eq_fspdaSaTraj`.
- **Multi-step integrability and unconditional expected Lyapunov descent**:
  `fspdaSaTermState_potential_integrable_and_step`.
- **Iterated $T$-step Polyak–Łojasiewicz geometric convergence**:
  `fspdaSa_pl_iterated_convergence`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`):
- Section 3 (`\label{thm:main}`, lines 523–583)
  and Appendix C (line 1388) and Appendix C.6 (`\label{app:pl_proof}`, lines 1737–1757):
  `fspdaSaTermState`, `fspdaSaFinTraj`, `fspdaSaFinTraj_eq_fspdaSaTraj`,
  `fspdaSaTermState_potential_integrable_and_step`, `fspdaSa_pl_iterated_convergence`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2410_18774

/-! ### 1. Finite-Horizon Stochastic Trajectory API -/

/-- Terminal primal-dual state $(\mathbf{x}^t, \bm{\lambda}^t)$ of `FSPDA-SA` after $t$ steps
driven by the finite sample tuple `ω : Fin t → ((∀ i, Ξ_i i) × Ξ_a)`. -/
def fspdaSaTermState {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (mask : Ξ_a → E × Fin d → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d)) :
    (t : ℕ) → (Fin t → (∀ i, Ξ_i i) × Ξ_a) →
      EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (E × Fin d)
  | 0, _ => (x₀, lam₀)
  | t + 1, ω =>
    let cur := fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t (Fin.init ω)
    let ω_last := ω (Fin.last t)
    (fspdaSaPrimalStep α η γ A cur.1 cur.2 (stackedStocGrad stocGrad cur.1 ω_last.1)
        (mask ω_last.2),
      fspdaSaDualStep β A cur.1 cur.2 (mask ω_last.2))

/-- Initial state of `fspdaSaTermState` at horizon $t = 0$. -/
@[simp] theorem fspdaSaTermState_zero {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (mask : Ξ_a → E × Fin d → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d))
    (ω : Fin 0 → (∀ i, Ξ_i i) × Ξ_a) :
    fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ 0 ω = (x₀, lam₀) := rfl

/-- One-step unfolding of `fspdaSaTermState` at horizon $t + 1$. -/
@[simp] theorem fspdaSaTermState_succ {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (mask : Ξ_a → E × Fin d → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d))
    (t : ℕ) (ω : Fin (t + 1) → (∀ i, Ξ_i i) × Ξ_a) :
    fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ (t + 1) ω =
      let cur := fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t (Fin.init ω)
      let ω_last := ω (Fin.last t)
      (fspdaSaPrimalStep α η γ A cur.1 cur.2 (stackedStocGrad stocGrad cur.1 ω_last.1)
          (mask ω_last.2),
        fspdaSaDualStep β A cur.1 cur.2 (mask ω_last.2)) := rfl

/-- Finite-horizon primal-dual trajectory $(\mathbf{x}^k, \bm{\lambda}^k)_{0 \le k \le T}$ of
`FSPDA-SA` indexed by `k : Fin (T + 1)` on the canonical finite product sample space
`Fin T → ((∀ i, Ξ_i i) × Ξ_a)`. -/
def fspdaSaFinTraj {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (mask : Ξ_a → E × Fin d → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d))
    (T : ℕ) (ω : Fin T → (∀ i, Ξ_i i) × Ξ_a) (k : Fin (T + 1)) :
    EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (E × Fin d) :=
  fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ k.val
    (fun s : Fin k.val ↦ ω (Fin.castLE (Nat.le_of_lt_succ k.isLt) s))

/-- Definitional unfolding of `fspdaSaFinTraj`. -/
theorem fspdaSaFinTraj_def {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (mask : Ξ_a → E × Fin d → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d))
    (T : ℕ) (ω : Fin T → (∀ i, Ξ_i i) × Ξ_a) (k : Fin (T + 1)) :
    fspdaSaFinTraj α β η γ stocGrad A mask x₀ lam₀ T ω k =
      fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ k.val
        (fun s : Fin k.val ↦ ω (Fin.castLE (Nat.le_of_lt_succ k.isLt) s)) := rfl

/-- Initial state of `fspdaSaFinTraj` at index `0 : Fin (T + 1)`. -/
@[simp] theorem fspdaSaFinTraj_zero {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (mask : Ξ_a → E × Fin d → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d))
    (T : ℕ) (ω : Fin T → (∀ i, Ξ_i i) × Ξ_a) :
    fspdaSaFinTraj α β η γ stocGrad A mask x₀ lam₀ T ω 0 = (x₀, lam₀) := rfl

/-- Terminal state of `fspdaSaFinTraj` at index `Fin.last T`. -/
@[simp] theorem fspdaSaFinTraj_last {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (mask : Ξ_a → E × Fin d → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d))
    (T : ℕ) (ω : Fin T → (∀ i, Ξ_i i) × Ξ_a) :
    fspdaSaFinTraj α β η γ stocGrad A mask x₀ lam₀ T ω (Fin.last T) =
      fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ T ω := by
  rw [fspdaSaFinTraj_def]; rfl

private theorem fspdaSaTermState_eq_fspdaSaTraj {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (mask : Ξ_a → E × Fin d → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d)) :
    ∀ (t : ℕ) (ω : Fin t → (∀ i, Ξ_i i) × Ξ_a)
      (ζ : ℕ → ∀ i : Fin n, Ξ_i i) (ξ_a : ℕ → E × Fin d → ℝ),
      (∀ s : Fin t, ζ s.val = (ω s).1 ∧ ξ_a s.val = mask (ω s).2) →
      fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t ω =
        fspdaSaTraj α β η γ stocGrad A x₀ lam₀ ζ ξ_a t
  | 0, _, _, _, _ => rfl
  | t + 1, ω, ζ, ξ_a, h => by
    have ih := fspdaSaTermState_eq_fspdaSaTraj α β η γ stocGrad A mask x₀ lam₀ t
      (Fin.init ω) ζ ξ_a (fun s ↦ h s.castSucc)
    obtain ⟨hζ, hξ⟩ := h (Fin.last t)
    simp only [Fin.val_last] at hζ hξ
    ext <;> simp [fspdaSaTermState_succ, ih, hζ, hξ]

/-- Agreement between the finite-horizon trajectory `fspdaSaFinTraj` and the infinite-horizon
canonical recursion `fspdaSaTraj` whenever the sample sequences `(ζ, ξ_a)` extend `ω` on
$\{0, \ldots, T - 1\}$. -/
theorem fspdaSaFinTraj_eq_fspdaSaTraj {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (mask : Ξ_a → E × Fin d → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d))
    {T : ℕ} (ω : Fin T → (∀ i, Ξ_i i) × Ξ_a)
    (ζ : ℕ → ∀ i : Fin n, Ξ_i i) (ξ_a : ℕ → E × Fin d → ℝ)
    (h : ∀ s : Fin T, ζ s.val = (ω s).1 ∧ ξ_a s.val = mask (ω s).2) (k : Fin (T + 1)) :
    fspdaSaFinTraj α β η γ stocGrad A mask x₀ lam₀ T ω k =
      fspdaSaTraj α β η γ stocGrad A x₀ lam₀ ζ ξ_a k.val :=
  fspdaSaTermState_eq_fspdaSaTraj α β η γ stocGrad A mask x₀ lam₀ k.val _ ζ ξ_a
    (fun s ↦ h (Fin.castLE (Nat.le_of_lt_succ k.isLt) s))

/-! ### 2. Measurability and Continuity Helpers -/

private theorem measurable_euclideanSpace_of_coord {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {f : Ω → EuclideanSpace ℝ ι} (hf : ∀ e : ι, Measurable (fun ω ↦ f ω e)) : Measurable f := by
  cases nonempty_fintype ι
  classical
  have hsum : f = fun ω ↦ ∑ x : ι, (f ω x) • EuclideanSpace.single x 1 := by
    ext ω e; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single e]
    · simp
    · intro x _ hxe
      rw [WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, Pi.single_eq_of_ne' hxe, smul_zero]
    · intro he; exact False.elim (he (Finset.mem_univ e))
  rw [hsum]
  exact Finset.measurable_sum Finset.univ fun e _ ↦ (hf e).smul_const _

private theorem continuous_finsetSum {X ι E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_euclideanSpace_of_coord {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {f : X → EuclideanSpace ℝ ι} (hf : ∀ e : ι, Continuous (fun x ↦ f x e)) : Continuous f := by
  cases nonempty_fintype ι
  classical
  have hsum : f = fun x ↦ ∑ y : ι, (f x y) • EuclideanSpace.single y 1 := by
    ext x e; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single e]
    · simp
    · intro y _ hye
      rw [WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, Pi.single_eq_of_ne' hye, smul_zero]
    · intro he; exact False.elim (he (Finset.mem_univ e))
  rw [hsum]
  exact continuous_finsetSum Finset.univ fun e _ ↦ (hf e).smul continuous_const

private theorem measurable_fspdaSaTermState {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (α β η γ : ℝ)
    {stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    (hm_g : ∀ i, Measurable (Function.uncurry (stocGrad i)))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    {mask : Ξ_a → E × Fin d → ℝ} (hm_m : Measurable mask)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d)) :
    ∀ t : ℕ, Measurable (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t)
  | 0 => measurable_const
  | t + 1 => by
    have hinit : Measurable
        (Fin.init : (Fin (t + 1) → (∀ i, Ξ_i i) × Ξ_a) → Fin t → (∀ i, Ξ_i i) × Ξ_a) :=
      measurable_pi_iff.mpr fun s ↦
        measurable_pi_apply (X := fun _ : Fin (t + 1) ↦ (∀ i, Ξ_i i) × Ξ_a) s.castSucc
    have hcur := (measurable_fspdaSaTermState α β η γ hm_g A hm_m x₀ lam₀ t).comp hinit
    have hx := hcur.fst
    have hlam := hcur.snd
    have hlast : Measurable
        (fun ω : Fin (t + 1) → (∀ i, Ξ_i i) × Ξ_a ↦ ω (Fin.last t)) :=
      measurable_pi_apply (Fin.last t)
    have hsg : Measurable (fun ω : Fin (t + 1) → (∀ i, Ξ_i i) × Ξ_a ↦
        stackedStocGrad stocGrad
          (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t (Fin.init ω)).1
          (ω (Fin.last t)).1) := by
      refine measurable_euclideanSpace_of_coord fun ⟨i, l⟩ ↦ ?_
      have hblk : Measurable (fun ω : Fin (t + 1) → (∀ j, Ξ_i j) × Ξ_a ↦
          agentBlock (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t (Fin.init ω)).1 i) :=
        measurable_euclideanSpace_of_coord fun r ↦
          (PiLp.continuous_apply 2 _ (i, r)).measurable.comp hx
      have hxi := (measurable_pi_apply i).comp hlast.fst
      have hg_i := (hm_g i).comp (hblk.prodMk hxi)
      simpa [stackedStocGrad_def, ofAgentBlocks_apply, Function.uncurry, Function.comp_def] using
        (PiLp.continuous_apply 2 _ l).measurable.comp hg_i
    have hrand : Measurable (fun ω : Fin (t + 1) → (∀ i, Ξ_i i) × Ξ_a ↦
        (randIncidence A (mask (ω (Fin.last t)).2)).toEuclideanLin
          (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t (Fin.init ω)).1) := by
      refine measurable_euclideanSpace_of_coord fun e ↦ ?_
      simp only [randIncidence_def, toEuclideanLin_mul, toEuclideanLin_maskDiag_apply]
      exact (((measurable_pi_apply e).comp (hm_m.comp hlast.snd)).mul
        ((PiLp.continuous_apply 2 _ e).measurable.comp
          (A.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hx)))
    have hAT_rand : Measurable (fun ω : Fin (t + 1) → (∀ i, Ξ_i i) × Ξ_a ↦
        (Aᵀ * randIncidence A (mask (ω (Fin.last t)).2)).toEuclideanLin
          (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t (Fin.init ω)).1) := by
      simp only [toEuclideanLin_mul]
      exact Aᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hrand
    have hp1 := ((hx.sub (hsg.const_smul α)).sub
      ((Aᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hlam).const_smul η)).sub
      (hAT_rand.const_smul γ)
    have hp2 := hlam.add (hrand.const_smul β)
    have hfn : fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ (t + 1) =
        fun ω ↦
          (let cur := fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t (Fin.init ω)
           let ω_last := ω (Fin.last t)
           (cur.1 - α • stackedStocGrad stocGrad cur.1 ω_last.1 - η • Aᵀ.toEuclideanLin cur.2 -
               γ • (Aᵀ * randIncidence A (mask ω_last.2)).toEuclideanLin cur.1,
             cur.2 + β • (randIncidence A (mask ω_last.2)).toEuclideanLin cur.1)) := by
      funext ω
      simp only [fspdaSaTermState_succ, fspdaSaPrimalStep_def, fspdaSaDualStep_def]
    rw [hfn]
    exact hp1.prodMk hp2

private theorem continuous_netAvg {n d : ℕ} :
    Continuous (netAvg : EuclideanSpace ℝ (Fin n × Fin d) → EuclideanSpace ℝ (Fin d)) := by
  refine continuous_euclideanSpace_of_coord fun l ↦ ?_
  simp_rw [netAvg_apply]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
    PiLp.continuous_apply 2 _ (i, l))

private theorem continuous_fspdaSaPointPotential {E : Type*} [Fintype E] [DecidableEq E]
    {n d : ℕ} {L f_star : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (a b c d_coef α η : ℝ)
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (R : Matrix (E × Fin d) (E × Fin d) ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (E × Fin d) ↦
      fspdaSaPointPotential a b c d_coef α η f gradf A R p.1 p.2) := by
  have hf_cont : ∀ i : Fin n, Continuous (f i) := fun i ↦
    continuous_iff_continuousAt.mpr fun z ↦ ((hsmooth.1 i).2.1 z).continuousAt
  have hobj_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ globalObj f z) := by
    simp_rw [globalObj_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ hf_cont i)
  have hv_cont : Continuous
      (fun p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (E × Fin d) ↦
        dualTrackVec α η gradf A p.1 p.2) := by
    simp_rw [dualTrackVec_def]
    exact (Aᵀ.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd).add
      (((continuous_stackedGrad_oneTensor hsmooth).comp
        (continuous_netAvg.comp continuous_fst)).const_smul (α / η))
  have hwK_cont : Continuous (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq u) := by
    simp_rw [ContinuousLinearMap.weightedNormSq_def]
    exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).continuous
  have hwQ_cont : Continuous (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (lapPinv A R + c • consensusMat n d)).weightedNormSq u) := by
    simp_rw [ContinuousLinearMap.weightedNormSq_def]
    exact continuous_id.inner
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (lapPinv A R + c • consensusMat n d)).continuous
  have hi_cont : Continuous
      (fun p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (E × Fin d) ↦
        (consensusMat n d).weightedInner p.1 (dualTrackVec α η gradf A p.1 p.2)) := by
    simp_rw [Matrix.weightedInner_def, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
    exact continuous_fst.inner
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).continuous.comp hv_cont)
  simp_rw [fspdaSaPointPotential_def]
  exact (((hobj_cont.comp (continuous_netAvg.comp continuous_fst)).add
    (continuous_const.mul (hwK_cont.comp continuous_fst))).add
    (continuous_const.mul (hwQ_cont.comp hv_cont))).add (continuous_const.mul hi_cont)

private theorem continuous_globalGrad_netAvg_sq {n d : ℕ} {L f_star : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n × Fin d) ↦
      ‖globalGrad gradf (netAvg x)‖ ^ 2) := by
  have hg_cont : Continuous (fun z ↦ globalGrad gradf z) := by
    simp_rw [← netAvg_stackedGrad_oneTensor]
    exact continuous_netAvg.comp (continuous_stackedGrad_oneTensor hsmooth)
  exact ((continuous_pow 2).comp continuous_norm).comp (hg_cont.comp continuous_netAvg)

private theorem measurePreserving_integral_comp {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hmp : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Integrable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  have hae : AEStronglyMeasurable g (μ.map f) := by
    rw [hmp.map_eq]; exact hg.aestronglyMeasurable
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hae]

/-! ### 3. Multi-Step Expectation Recursion and Iterated PL Convergence -/

private theorem fspdaSaNoiseConst_nonneg {n : ℕ} {L ρ_min a b c d_coef α η : ℝ}
    (hL : 0 ≤ L) (hρ : 0 < ρ_min) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d_coef) (hα : 0 ≤ α) (hη : 0 ≤ η) :
    0 ≤ fspdaSaNoiseConst n L ρ_min a b c d_coef α η := by
  rw [fspdaSaNoiseConst_def]; positivity

/-- Multi-step $L^1$ integrability of the Lyapunov potential, squared global gradient norm, and
consensus error along `fspdaSaTermState`, together with the unconditional expected Lyapunov
descent inequality from step $t$ to step $t + 1$. -/
theorem fspdaSaTermState_potential_integrable_and_step {n d : ℕ}
    {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hvarA : HasBoundedGraphVar P_a mask A σ_A) (hn : 0 < n)
    {a δ_1 α β η γ : ℝ} (ha : 0 < a)
    (hvalid : IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d)) (t : ℕ) :
    let μ_step := (Measure.pi P_i).prod P_a
    let μ_t := Measure.pi (fun _ : Fin t ↦ μ_step)
    let μ_t1 := Measure.pi (fun _ : Fin (t + 1) ↦ μ_step)
    let R := expectedMask P_a mask
    let K := consensusMat n d
    let b := a * η / β
    let d_coef := δ_1 * η * a
    let c := ((η * β + γ) * d_coef - 2 * η * γ * a) / (2 * β * b)
    let s_t := fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t
    let s_t1 := fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ (t + 1)
    let F_pot (p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (E × Fin d)) :=
      fspdaSaPointPotential a b c d_coef α η f gradf A R p.1 p.2
    let C_noise := fspdaSaNoiseConst n L ρ_min a b c d_coef α η * α ^ 2 * avgVar σ / (n : ℝ)
    Integrable (fun ω ↦ F_pot (s_t ω) - f_star) μ_t ∧
      Integrable (fun ω ↦ F_pot (s_t ω)) μ_t ∧
      Integrable (fun ω ↦ ‖globalGrad gradf (netAvg (s_t ω).1)‖ ^ 2) μ_t ∧
      Integrable (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_t ω).1) μ_t ∧
      (∫ ω, F_pot (s_t1 ω) ∂μ_t1 ≤
        (∫ ω, F_pot (s_t ω) ∂μ_t) -
          (α / 8) * (∫ ω, ‖globalGrad gradf (netAvg (s_t ω).1)‖ ^ 2 ∂μ_t) -
          (a * γ * ρ_min / 8) *
            (∫ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_t ω).1 ∂μ_t) +
          C_noise) ∧
      (∀ ω_init : Fin t → (∀ i, Ξ_i i) × Ξ_a,
        Integrable (fun ω_last : (∀ i, Ξ_i i) × Ξ_a ↦
          F_pot (fspdaSaPrimalStep α η γ A (s_t ω_init).1 (s_t ω_init).2
              (stackedStocGrad stocGrad (s_t ω_init).1 ω_last.1) (mask ω_last.2),
            fspdaSaDualStep β A (s_t ω_init).1 (s_t ω_init).2 (mask ω_last.2)) - f_star) μ_step) ∧
      Integrable (fun p : ((∀ i, Ξ_i i) × Ξ_a) × (Fin t → (∀ i, Ξ_i i) × Ξ_a) ↦
        F_pot (fspdaSaPrimalStep α η γ A (s_t p.2).1 (s_t p.2).2
            (stackedStocGrad stocGrad (s_t p.2).1 p.1.1) (mask p.1.2),
          fspdaSaDualStep β A (s_t p.2).1 (s_t p.2).2 (mask p.1.2)) - f_star)
        (μ_step.prod μ_t) := by
  let μ_step := (Measure.pi P_i).prod P_a
  let R := expectedMask P_a mask
  let K := consensusMat n d
  let b := a * η / β
  let d_coef := δ_1 * η * a
  let c := ((η * β + γ) * d_coef - 2 * η * γ * a) / (2 * β * b)
  let F_pot (p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (E × Fin d)) :=
    fspdaSaPointPotential a b c d_coef α η f gradf A R p.1 p.2
  let C_noise := fspdaSaNoiseConst n L ρ_min a b c d_coef α η * α ^ 2 * avgVar σ / (n : ℝ)
  have hvalid_cp := hvalid
  rcases hvalid_cp with ⟨hα0, hβ0, hη0, hγ0, hδ8, _, _, _, _, _, _, hηβ_γ, _⟩
  have hL0 : 0 ≤ L := (hsmooth.1 ⟨0, hn⟩).1
  have hρ0 : 0 < ρ_min := hspec.1
  have hb0 : 0 < b := div_pos (mul_pos ha hη0) hβ0
  have hd0 : 0 < d_coef := mul_pos (mul_pos (by linarith only [hδ8]) hη0) ha
  have hc0 : 0 < c := by
    have hc_eq : c = ((η * β + γ) * δ_1 - 2 * γ) / 2 := by
      dsimp only [c, b, d_coef]; field_simp [ha.ne', hβ0.ne', hη0.ne']
    rw [hc_eq]
    linarith only [mul_pos (mul_pos hη0 hβ0) (by linarith only [hδ8] : 0 < δ_1),
      mul_nonneg (by linarith only [hδ8] : 0 ≤ δ_1 - 2) hγ0.le]
  have hC_nn : 0 ≤ C_noise := by
    dsimp only [C_noise]
    have h1 := fspdaSaNoiseConst_nonneg (n := n) hL0 hρ0 ha.le hb0.le hc0.le hd0.le hα0.le hη0.le
    have h2 := avgVar_nonneg σ
    positivity
  have hF_nonneg : ∀ p, 0 ≤ F_pot p - f_star := fun p ↦
    sub_nonneg.mpr
      (fspdaSa_potential_step P_i P_a hsmooth hspec hvar hvarA hn ha hvalid p.1 p.2).1.2
  have hF_cont : Continuous F_pot :=
    continuous_fspdaSaPointPotential hsmooth a b c d_coef α η A R
  have hp_bound : ∀ p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (E × Fin d),
      (α / 8) * ‖globalGrad gradf (netAvg p.1)‖ ^ 2 +
        (a * γ * ρ_min / 8) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq p.1 ≤
      (F_pot p - f_star) + C_noise := fun p ↦ by
    have hstep := (fspdaSa_potential_step P_i P_a hsmooth hspec hvar hvarA hn ha hvalid
      p.1 p.2).2.1
    have hint := integrable_fspdaSaPointPotential_next P_i P_a hsmooth hvar hvarA.1 hn
      hspec.netAvg_toEuclideanLin_transpose a b c d_coef α β η γ p.1 p.2
    have hlb : f_star ≤ ∫ ω, F_pot
        (fspdaSaPrimalStep α η γ A p.1 p.2 (stackedStocGrad stocGrad p.1 ω.1) (mask ω.2),
          fspdaSaDualStep β A p.1 p.2 (mask ω.2)) ∂μ_step := by
      calc f_star = ∫ _, f_star ∂μ_step := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ ω, F_pot
            (fspdaSaPrimalStep α η γ A p.1 p.2 (stackedStocGrad stocGrad p.1 ω.1) (mask ω.2),
              fspdaSaDualStep β A p.1 p.2 (mask ω.2)) ∂μ_step :=
          integral_mono (integrable_const f_star) hint fun ω ↦
            (fspdaSa_potential_step P_i P_a hsmooth hspec hvar hvarA hn ha hvalid _ _).1.2
    have hv_nn : 0 ≤ a * η ^ 2 *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (dualTrackVec α η gradf A p.1 p.2) :=
      mul_nonneg (by positivity)
        (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _)
    linarith only [hstep, hlb, hv_nn]
  have hint_sub : ∀ k : ℕ,
      Integrable (fun ω ↦ F_pot (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ k ω) - f_star)
        (Measure.pi (fun _ : Fin k ↦ μ_step)) := by
    intro k; induction k with
    | zero =>
      simp only [fspdaSaTermState_zero]
      exact integrable_const (F_pot (x₀, lam₀) - f_star)
    | succ k ih =>
      let μ_k := Measure.pi (fun _ : Fin k ↦ μ_step)
      let s_k := fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ k
      let e := MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ (∀ i, Ξ_i i) × Ξ_a) (Fin.last k)
      have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (k + 1) ↦ μ_step))
          (μ_step.prod μ_k) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ_step) (Fin.last k)
      let G : ((∀ i, Ξ_i i) × Ξ_a) × (Fin k → (∀ i, Ξ_i i) × Ξ_a) → ℝ := fun q ↦
        F_pot (fspdaSaPrimalStep α η γ A (s_k q.2).1 (s_k q.2).2
            (stackedStocGrad stocGrad (s_k q.2).1 q.1.1) (mask q.1.2),
          fspdaSaDualStep β A (s_k q.2).1 (s_k q.2).2 (mask q.1.2)) - f_star
      have hG_eq : (fun ω ↦
          F_pot (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ (k + 1) ω) - f_star) =
          fun ω ↦ G (e ω) := by
        funext ω
        have he2 : (e ω).2 = Fin.init ω := by funext j; simp [e, Fin.init]
        have he1 : (e ω).1 = ω (Fin.last k) := rfl
        simp only [G, fspdaSaTermState_succ, he2, he1]; rfl
      have hG_meas : Measurable G := by
        have hcomp : Measurable (fun ω ↦ G (e ω)) := by
          rw [← hG_eq]
          exact (hF_cont.measurable.comp
            (measurable_fspdaSaTermState α β η γ hvar.1 A hvarA.1.1 x₀ lam₀ (k + 1))).sub
            measurable_const
        simpa [Function.comp_def] using hcomp.comp e.symm.measurable
      have hG_int : Integrable G (μ_step.prod μ_k) := by
        rw [integrable_prod_iff' hG_meas.aestronglyMeasurable]
        refine ⟨Filter.Eventually.of_forall fun ω_init ↦
            (integrable_fspdaSaPointPotential_next P_i P_a hsmooth hvar hvarA.1 hn
              hspec.netAvg_toEuclideanLin_transpose a b c d_coef α β η γ
              (s_k ω_init).1 (s_k ω_init).2).sub (integrable_const f_star), ?_⟩
        refine (ih.add (integrable_const C_noise)).mono'
          hG_meas.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω_init ↦ ?_)
        have hnorm_eq : (fun ω_last ↦ ‖G (ω_last, ω_init)‖) = fun ω_last ↦ G (ω_last, ω_init) :=
          funext fun ω_last ↦ Real.norm_of_nonneg (hF_nonneg _)
        rw [hnorm_eq]
        have hint_slice := integrable_fspdaSaPointPotential_next P_i P_a hsmooth hvar hvarA.1 hn
          hspec.netAvg_toEuclideanLin_transpose a b c d_coef α β η γ
          (s_k ω_init).1 (s_k ω_init).2
        have hint_nn : 0 ≤ ∫ ω_last, G (ω_last, ω_init) ∂μ_step :=
          integral_nonneg fun ω_last ↦ hF_nonneg _
        rw [Real.norm_of_nonneg hint_nn]
        dsimp only [G, Pi.add_apply]
        rw [integral_sub hint_slice (integrable_const f_star),
          integral_const, probReal_univ, one_smul]
        have hstep := (fspdaSa_potential_step P_i P_a hsmooth hspec hvar hvarA hn ha hvalid
          (s_k ω_init).1 (s_k ω_init).2).2.1
        have hg_nn : 0 ≤ (α / 8) * ‖globalGrad gradf (netAvg (s_k ω_init).1)‖ ^ 2 := by positivity
        have hx_nn : 0 ≤ (a * γ * ρ_min / 8) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_k ω_init).1 :=
          mul_nonneg (by positivity)
            (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _)
        have hv_nn : 0 ≤ a * η ^ 2 *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
              (dualTrackVec α η gradf A (s_k ω_init).1 (s_k ω_init).2) :=
          mul_nonneg (by positivity)
            (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _)
        linarith only [hstep, hg_nn, hx_nn, hv_nn]
      rw [hG_eq]
      exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hG_int
  let μ_t := Measure.pi (fun _ : Fin t ↦ μ_step)
  let s_t := fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ t
  have hsub_t := hint_sub t
  have hF_t : Integrable (fun ω ↦ F_pot (s_t ω)) μ_t := by
    convert hsub_t.add (integrable_const f_star) using 1
    funext ω; simp [s_t]
  have hm_st := measurable_fspdaSaTermState α β η γ hvar.1 A hvarA.1.1 x₀ lam₀ t
  have hgrad_t : Integrable (fun ω ↦ ‖globalGrad gradf (netAvg (s_t ω).1)‖ ^ 2) μ_t := by
    refine (((hsub_t.add (integrable_const C_noise)).const_mul (8 / α)).mono'
      ((continuous_globalGrad_netAvg_sq hsmooth).measurable.comp hm_st.fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have hpb := hp_bound (s_t ω)
    have hx_nn : 0 ≤ (a * γ * ρ_min / 8) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_t ω).1 :=
      mul_nonneg (by positivity)
        (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _)
    have h1 : ‖globalGrad gradf (netAvg (s_t ω).1)‖ ^ 2 ≤
        (8 / α) * ((α / 8) * ‖globalGrad gradf (netAvg (s_t ω).1)‖ ^ 2) := by
      field_simp [hα0.ne']; exact le_rfl
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hpb, hx_nn]) (by positivity))
  have hcons_t : Integrable (fun ω ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_t ω).1) μ_t := by
    have hw_cont : Continuous (fun u : EuclideanSpace ℝ (Fin n × Fin d) ↦
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq u) := by
      simp_rw [ContinuousLinearMap.weightedNormSq_def]
      exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) K).continuous
    refine (((hsub_t.add (integrable_const C_noise)).const_mul (8 / (a * γ * ρ_min))).mono'
      (hw_cont.measurable.comp hm_st.fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_))
    rw [Real.norm_of_nonneg
      (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _)]
    dsimp only [Pi.add_apply]
    have hpb := hp_bound (s_t ω)
    have hg_nn : 0 ≤ (α / 8) * ‖globalGrad gradf (netAvg (s_t ω).1)‖ ^ 2 := by positivity
    have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_t ω).1 ≤
        (8 / (a * γ * ρ_min)) *
          ((a * γ * ρ_min / 8) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_t ω).1) := by
      field_simp [ha.ne', hγ0.ne', hρ0.ne']; exact le_rfl
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hpb, hg_nn]) (by positivity))
  let e := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (t + 1) ↦ (∀ i, Ξ_i i) × Ξ_a) (Fin.last t)
  have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (t + 1) ↦ μ_step))
      (μ_step.prod μ_t) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ μ_step) (Fin.last t)
  let G_sub : ((∀ i, Ξ_i i) × Ξ_a) × (Fin t → (∀ i, Ξ_i i) × Ξ_a) → ℝ := fun q ↦
    F_pot (fspdaSaPrimalStep α η γ A (s_t q.2).1 (s_t q.2).2
        (stackedStocGrad stocGrad (s_t q.2).1 q.1.1) (mask q.1.2),
      fspdaSaDualStep β A (s_t q.2).1 (s_t q.2).2 (mask q.1.2)) - f_star
  have hG_eq : (fun ω ↦
      F_pot (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ (t + 1) ω) - f_star) =
      fun ω ↦ G_sub (e ω) := by
    funext ω
    have he2 : (e ω).2 = Fin.init ω := by funext j; simp [e, Fin.init]
    have he1 : (e ω).1 = ω (Fin.last t) := rfl
    simp only [G_sub, fspdaSaTermState_succ, he2, he1]; rfl
  have hG_sub_int : Integrable G_sub (μ_step.prod μ_t) := by
    have hcomp_int := hint_sub (t + 1)
    rw [hG_eq] at hcomp_int
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hcomp_int
  have hG_raw_int : Integrable (fun q : ((∀ i, Ξ_i i) × Ξ_a) × (Fin t → (∀ i, Ξ_i i) × Ξ_a) ↦
      F_pot (fspdaSaPrimalStep α η γ A (s_t q.2).1 (s_t q.2).2
          (stackedStocGrad stocGrad (s_t q.2).1 q.1.1) (mask q.1.2),
        fspdaSaDualStep β A (s_t q.2).1 (s_t q.2).2 (mask q.1.2))) (μ_step.prod μ_t) := by
    convert hG_sub_int.add (integrable_const f_star) using 1
    funext q; simp [G_sub]
  have hslice_int : ∀ ω_init : Fin t → (∀ i, Ξ_i i) × Ξ_a,
      Integrable (fun ω_last ↦ G_sub (ω_last, ω_init)) μ_step := fun ω_init ↦
    (integrable_fspdaSaPointPotential_next P_i P_a hsmooth hvar hvarA.1 hn
      hspec.netAvg_toEuclideanLin_transpose a b c d_coef α β η γ
      (s_t ω_init).1 (s_t ω_init).2).sub (integrable_const f_star)
  refine ⟨hsub_t, hF_t, hgrad_t, hcons_t, ?_, hslice_int, hG_sub_int⟩
  have hF_eq : (fun ω ↦ F_pot (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ (t + 1) ω)) =
      fun ω ↦ (fun q : ((∀ i, Ξ_i i) × Ξ_a) × (Fin t → (∀ i, Ξ_i i) × Ξ_a) ↦
        F_pot (fspdaSaPrimalStep α η γ A (s_t q.2).1 (s_t q.2).2
            (stackedStocGrad stocGrad (s_t q.2).1 q.1.1) (mask q.1.2),
          fspdaSaDualStep β A (s_t q.2).1 (s_t q.2).2 (mask q.1.2))) (e ω) := by
    funext ω
    have he2 : (e ω).2 = Fin.init ω := by funext j; simp [e, Fin.init]
    have he1 : (e ω).1 = ω (Fin.last t) := rfl
    simp only [fspdaSaTermState_succ, he2, he1]; rfl
  change ∫ ω, F_pot (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ (t + 1) ω) ∂_ ≤ _
  rw [hF_eq, measurePreserving_integral_comp hmp hG_raw_int, integral_prod_symm _ hG_raw_int]
  let rhs : (Fin t → (∀ i, Ξ_i i) × Ξ_a) → ℝ := fun ω_init ↦
    F_pot (s_t ω_init) - (α / 8) * ‖globalGrad gradf (netAvg (s_t ω_init).1)‖ ^ 2 -
      (a * γ * ρ_min / 8) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_t ω_init).1 +
      C_noise
  have hrhs_int : Integrable rhs μ_t :=
    ((hF_t.sub (hgrad_t.const_mul (α / 8))).sub
      (hcons_t.const_mul (a * γ * ρ_min / 8))).add (integrable_const C_noise)
  have hmono := integral_mono hG_raw_int.integral_prod_right hrhs_int fun ω_init ↦ by
    have hstep := (fspdaSa_potential_step P_i P_a hsmooth hspec hvar hvarA hn ha hvalid
      (s_t ω_init).1 (s_t ω_init).2).2.1
    have hv_nn : 0 ≤ a * η ^ 2 *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
          (dualTrackVec α η gradf A (s_t ω_init).1 (s_t ω_init).2) :=
      mul_nonneg (by positivity)
        (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _)
    dsimp only [rhs]; linarith only [hstep, hv_nn]
  have hrhs_eval : ∫ ω_init, rhs ω_init ∂μ_t =
      (∫ ω, F_pot (s_t ω) ∂μ_t) -
        (α / 8) * (∫ ω, ‖globalGrad gradf (netAvg (s_t ω).1)‖ ^ 2 ∂μ_t) -
        (a * γ * ρ_min / 8) *
          (∫ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_t ω).1 ∂μ_t) +
        C_noise := by
    change ∫ ω_init, (((F_pot (s_t ω_init) -
        (α / 8) * ‖globalGrad gradf (netAvg (s_t ω_init).1)‖ ^ 2) -
        (a * γ * ρ_min / 8) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_t ω_init).1) + C_noise) ∂μ_t = _
    have hp1 : Integrable (fun ω ↦ F_pot (s_t ω) -
        (α / 8) * ‖globalGrad gradf (netAvg (s_t ω).1)‖ ^ 2) μ_t :=
      hF_t.sub (hgrad_t.const_mul (α / 8))
    have hp2 : Integrable (fun ω ↦ (F_pot (s_t ω) -
        (α / 8) * ‖globalGrad gradf (netAvg (s_t ω).1)‖ ^ 2) -
        (a * γ * ρ_min / 8) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (s_t ω).1) μ_t :=
      hp1.sub (hcons_t.const_mul (a * γ * ρ_min / 8))
    rw [integral_add hp2 (integrable_const C_noise),
      integral_sub hp1 (hcons_t.const_mul (a * γ * ρ_min / 8)),
      integral_sub hF_t (hgrad_t.const_mul (α / 8)),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  exact hmono.trans_eq hrhs_eval

/-- Iterated $T$-step geometric Polyak–Łojasiewicz convergence of `FSPDA-SA` over the finite-horizon
product law `Measure.pi (fun _ : Fin T ↦ (Measure.pi P_i).prod P_a)`. -/
theorem fspdaSa_pl_iterated_convergence {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L μ f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hvarA : HasBoundedGraphVar P_a mask A σ_A)
    (hpl : TauCeti.IsPolyakLojasiewicz μ f_star (globalObj f) (globalGrad gradf)) (hn : 0 < n)
    {a δ_1 α β η γ : ℝ} (ha : 0 < a)
    (hvalid : IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d)) (T : ℕ) :
    let R := expectedMask P_a mask
    let b := a * η / β
    let d_coef := δ_1 * η * a
    let c := ((η * β + γ) * d_coef - 2 * η * γ * a) / (2 * β * b)
    let δ := fspdaSaPlRate μ ρ_min δ_1 α β η γ
    let C_σ := fspdaSaNoiseConst n L ρ_min a b c d_coef α η
    let μ_traj := Measure.pi (fun _ : Fin T ↦ (Measure.pi P_i).prod P_a)
    let s_T := fun ω : Fin T → (∀ i, Ξ_i i) × Ξ_a ↦
      fspdaSaFinTraj α β η γ stocGrad A mask x₀ lam₀ T ω (Fin.last T)
    (0 < δ ∧ δ < 1) ∧
      ∫ ω : Fin T → (∀ i, Ξ_i i) × Ξ_a,
        (fspdaSaPointPotential a b c d_coef α η f gradf A R (s_T ω).1 (s_T ω).2 - f_star)
        ∂μ_traj ≤
      (1 - δ) ^ T * (fspdaSaPointPotential a b c d_coef α η f gradf A R x₀ lam₀ - f_star) +
        (C_σ * α ^ 2 * avgVar σ / (n : ℝ)) / δ := by
  intro R b d_coef c δ C_σ μ_traj s_T
  have hδ : 0 < δ ∧ δ < 1 := fspdaSaPlRate_pos_and_lt_one hpl.pos hspec.1 hvalid
  refine ⟨hδ, ?_⟩
  let μ_step := (Measure.pi P_i).prod P_a
  let F_pot (p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (E × Fin d)) :=
    fspdaSaPointPotential a b c d_coef α η f gradf A R p.1 p.2
  let N := C_σ * α ^ 2 * avgVar σ / (n : ℝ)
  have hvalid_cp := hvalid
  rcases hvalid_cp with ⟨hα0, hβ0, hη0, hγ0, hδ8, _⟩
  have hc0 : 0 < c := by
    have hc_eq : c = ((η * β + γ) * δ_1 - 2 * γ) / 2 := by
      dsimp only [c, b, d_coef]; field_simp [ha.ne', hβ0.ne', hη0.ne']
    rw [hc_eq]
    linarith only [mul_pos (mul_pos hη0 hβ0) (by linarith only [hδ8] : 0 < δ_1),
      mul_nonneg (by linarith only [hδ8] : 0 ≤ δ_1 - 2) hγ0.le]
  have hN_nn : 0 ≤ N := by
    dsimp only [N, C_σ]
    have hC := fspdaSaNoiseConst_nonneg (n := n) (hsmooth.1 ⟨0, hn⟩).1 hspec.1 ha.le
      (div_pos (mul_pos ha hη0) hβ0).le hc0.le
      (mul_pos (mul_pos (by linarith only [hδ8]) hη0) ha).le hα0.le hη0.le
    have hv := avgVar_nonneg σ
    positivity
  have hind : ∀ k : ℕ,
      ∫ ω : Fin k → (∀ i, Ξ_i i) × Ξ_a,
        (F_pot (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ k ω) - f_star)
        ∂(Measure.pi (fun _ : Fin k ↦ μ_step)) ≤
      (1 - δ) ^ k * (F_pot (x₀, lam₀) - f_star) + N * ((1 - (1 - δ) ^ k) / δ) := by
    intro k; induction k with
    | zero =>
      simp only [fspdaSaTermState_zero, pow_zero, one_mul, sub_self, zero_div, mul_zero, add_zero]
      rw [integral_const, probReal_univ, one_smul]
    | succ k ih =>
      obtain ⟨hsub_k, _, _, _, _, _, hG_sub_int⟩ :=
        fspdaSaTermState_potential_integrable_and_step P_i P_a hsmooth hspec hvar hvarA hn ha
          hvalid x₀ lam₀ k
      let μ_k := Measure.pi (fun _ : Fin k ↦ μ_step)
      let s_k := fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ k
      let e := MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ (∀ i, Ξ_i i) × Ξ_a) (Fin.last k)
      have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (k + 1) ↦ μ_step))
          (μ_step.prod μ_k) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ_step) (Fin.last k)
      have heq : (fun ω ↦
          F_pot (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ (k + 1) ω) - f_star) =
          fun ω ↦ (fun q : ((∀ i, Ξ_i i) × Ξ_a) × (Fin k → (∀ i, Ξ_i i) × Ξ_a) ↦
            F_pot (fspdaSaPrimalStep α η γ A (s_k q.2).1 (s_k q.2).2
                (stackedStocGrad stocGrad (s_k q.2).1 q.1.1) (mask q.1.2),
              fspdaSaDualStep β A (s_k q.2).1 (s_k q.2).2 (mask q.1.2)) - f_star) (e ω) := by
        funext ω
        have he2 : (e ω).2 = Fin.init ω := by funext j; simp [e, Fin.init]
        have he1 : (e ω).1 = ω (Fin.last k) := rfl
        simp only [fspdaSaTermState_succ, he2, he1]; rfl
      rw [heq, measurePreserving_integral_comp hmp hG_sub_int, integral_prod_symm _ hG_sub_int]
      have hmono := integral_mono hG_sub_int.integral_prod_right
        ((hsub_k.const_mul (1 - δ)).add (integrable_const N)) fun ω_init ↦
        (fspdaSa_pl_contraction P_i P_a hsmooth hspec hvar hvarA hpl hn ha hvalid
          (s_k ω_init).1 (s_k ω_init).2).2
      have hrhs : ∫ ω_init, ((1 - δ) * (F_pot (s_k ω_init) - f_star) + N) ∂μ_k =
          (1 - δ) * (∫ ω_init, (F_pot (s_k ω_init) - f_star) ∂μ_k) + N := by
        rw [integral_add (hsub_k.const_mul (1 - δ)) (integrable_const N),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      have h1m : 0 ≤ 1 - δ := by linarith only [hδ.2]
      have hstep := (hmono.trans_eq hrhs).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left ih h1m) N)
      have hδ0 : δ ≠ 0 := hδ.1.ne'
      exact hstep.trans_eq (by rw [pow_succ']; field_simp [hδ0]; ring)
  have hT := hind T
  have h1m_nn : 0 ≤ (1 - δ) ^ T := pow_nonneg (by linarith only [hδ.2]) T
  have hgeom_le : N * ((1 - (1 - δ) ^ T) / δ) ≤ N / δ := by
    rw [show N / δ = N * (1 / δ) by ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith only [h1m_nn]) hδ.1.le) hN_nn
  simpa only [s_T, fspdaSaFinTraj_last] using hT.trans (by linarith only [hgeom_le])

end Papers.arxiv_2410_18774

end
