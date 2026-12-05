module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, "Principle of
   structural analogy of solutions and its application to nonlinear PDEs and delay PDEs",
   arXiv:2405.20474 (v1), https://arxiv.org/abs/2405.20474v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20474.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Variable-Delay Evolution PDEs via Constant-Delay Reductions

Formalization of Section 4 of Polyanin (`arXiv:2405.20474v1`): transferring generalized and
functional separable solutions from nonlinear evolution PDEs with constant delay `τ₀` to
nonlinear evolution PDEs with arbitrary variable delay `τ(t)`.

## Main declarations

- `Papers.arxiv_2405_20474.invariantDelaySubspace_of_constDelay_reduction`: method-of-steps and
  Picard–Lindelöf bridge deriving two-argument spatial subspace invariance from constant-delay
  solvability.
- `Papers.arxiv_2405_20474.statement5_invariant` and `Papers.arxiv_2405_20474.statement5`:
  Statement 5 (`\eqref{bla1***}`–`\eqref{bla5***}`), transferring generalized separable
  solutions `u(x, t) = ∑_{k=1}^m φ_k(x) ψ_k(t)` from constant to variable delay.
- `Papers.arxiv_2405_20474.statement5_remark2`: Remark 2, extending Statement 5 to arbitrary
  linear time-differential operators `L[u] = ∑_{i=1}^s a_i(t) u_t^{(i)}`.
- `Papers.arxiv_2405_20474.statement6_invariant` and `Papers.arxiv_2405_20474.statement6`:
  Statement 6 (`\eqref{new1}`), transferring functional separable solutions
  `u(x, t) = U(∑_{k=1}^m φ_k(x) ψ_k(t))` from constant to variable delay.
- `Papers.arxiv_2405_20474.example4_constDelay` and `Papers.arxiv_2405_20474.example4_varDelay`:
  Example 4 (`\eqref{xeq:01aa}`–`\eqref{xeq:06aa}`), `u_t = a (u u_x)_x + b ū`.
- `Papers.arxiv_2405_20474.example5_constDelay` and `Papers.arxiv_2405_20474.example5_varDelay`:
  Example 5 (`\eqref{xeq12:09***}`–`\eqref{xeq12:12***}`), `u_t = u_{xx} + u (a ln^2 u + b ln ū)`.

## Source correspondence

- `main.tex` (`arXiv:2405.20474v1`), Section 4:
  Example 4 (`\eqref{xeq:01aa}`–`\eqref{xeq:06aa}`), Statement 5
  (`\eqref{bla1***}`–`\eqref{bla5***}`), Remark 2, Example 5
  (`\eqref{xeq12:09***}`–`\eqref{xeq12:12***}`), and Statement 6 (`\eqref{new1}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_20474

open Filter Topology

private lemma continuousAt_sum_univ {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    {x₀ : X} (f : ι → X → ℝ) (hf : ∀ i, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i : ι, f i x) x₀ := by
  classical
  refine Finset.univ.induction_on continuousAt_const fun i s hi ih ↦ ?_
  have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
    ext x; exact Finset.sum_insert hi
  rw [heq]; exact (hf i).add ih

private lemma continuous_sum_univ {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_sum_univ f fun i ↦ (hf i).continuousAt

private lemma iteratedDeriv_one_const (c x : ℝ) : iteratedDeriv 1 (fun _ : ℝ ↦ c) x = 0 := by
  rw [iteratedDeriv_one]; exact deriv_const x c

private lemma iteratedDeriv_two_const (c x : ℝ) : iteratedDeriv 2 (fun _ : ℝ ↦ c) x = 0 := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  have hfun : deriv (fun _ : ℝ ↦ c) = fun _ : ℝ ↦ (0 : ℝ) := by ext ξ; exact deriv_const ξ c
  rw [hfun]; exact deriv_const x (0 : ℝ)

/-! ### Method-of-Steps and Picard–Lindelöf Invariant-Subspace Bridge -/

/-- Method-of-steps and Picard–Lindelöf reduction: if every local constant-delay ODE solution
`ψ` on `(0, ε)` lifts via `generalizedSeparableAnsatz φ ψ` to a classical solution of the
constant-delay PDE on `Ωx × (0, ε)`, then `(φ, f)` satisfies `IsInvariantDelaySubspace`. -/
theorem invariantDelaySubspace_of_constDelay_reduction {m n q : ℕ}
    {F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ}
    {φ : Fin m → ℝ → ℝ} {f : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {Ωx : Set ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hφn : ∀ k : Fin m, ContDiff ℝ n (φ k)) (hφq : ∀ k : Fin m, ContDiff ℝ q (φ k))
    (hF : ∀ x ∈ Ωx, Continuous (Function.uncurry (F x)))
    (hred : ∀ (ε : ℝ), 0 < ε → ∀ (ψ : Fin m → ℝ → ℝ),
      SolvesConstDelayODE f τ₀ ψ (Set.Ioo 0 ε) →
      SolvesConstDelayPDE F τ₀ (generalizedSeparableAnsatz φ ψ) Ωx (Set.Ioo 0 ε)) :
    IsInvariantDelaySubspace F φ f Ωx := by
  rw [isInvariantDelaySubspace_iff]
  intro c cbar x hx
  let h : ℝ → (Fin m → ℝ) := fun s ↦ c + (s / τ₀) • (c - cbar)
  have hh0 : h 0 = c := by simp [h]
  have hhτ : h (-τ₀) = cbar := by
    have hdiv : (-τ₀) / τ₀ = -1 := by field_simp [ne_of_gt hτ₀]
    simp [h, hdiv]
  have hh_cd : ContDiff ℝ 1 h := contDiff_const.add ((contDiff_id.div_const τ₀).smul contDiff_const)
  let G : ℝ × (Fin m → ℝ) → ℝ × (Fin m → ℝ) := fun p ↦ (1, f p.2 (h (p.1 - τ₀)))
  have hG_cd : ContDiff ℝ 1 G := contDiff_const.prodMk
    (hf.comp (contDiff_snd.prodMk (hh_cd.comp (contDiff_fst.sub contDiff_const))))
  have hG_at : ContDiffAt ℝ 1 G (0, c) := hG_cd.contDiffAt
  obtain ⟨α, hα0, ε₁, hε₁, hα⟩ :=
    hG_at.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at hα
  have hα_fst : ∀ t ∈ Set.Ioo (-ε₁) ε₁, (α t).1 = t := by
    have hfst : ∀ t ∈ Set.Ioo (-ε₁) ε₁, HasDerivAt (fun s ↦ (α s).1) (G (α t)).1 t := fun t ht ↦
      (ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).hasFDerivAt.comp_hasDerivAt t (hα t ht)
    have hdiff : DifferentiableOn ℝ (fun t ↦ (α t).1 - t) (Set.Ioo (-ε₁) ε₁) := fun t ht ↦
      ((hfst t ht).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
    have hderiv0 : (Set.Ioo (-ε₁) ε₁).EqOn (deriv (fun t ↦ (α t).1 - t)) 0 := by
      intro t ht
      have hd0 : deriv (fun s ↦ (α s).1 - s) t = (G (α t)).1 - 1 :=
        ((hfst t ht).sub (hasDerivAt_id t)).deriv
      rw [hd0]; simp [G]
    intro t ht
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hderiv0 ht
      ⟨by linarith, hε₁⟩
    have h0val : (α 0).1 - 0 = 0 := by simp [hα0]
    linarith [hconst]
  let y : ℝ → (Fin m → ℝ) := fun t ↦ (α t).2
  have hy0 : y 0 = c := by simp [y, hα0]
  have hy_deriv : ∀ t ∈ Set.Ioo (-ε₁) ε₁, HasDerivAt y (f (y t) (h (t - τ₀))) t := by
    intro t ht
    have hsnd : HasDerivAt (fun s ↦ (α s).2) (G (α t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)).hasFDerivAt.comp_hasDerivAt t (hα t ht)
    simpa [y, G, hα_fst t ht] using hsnd
  let ε : ℝ := min ε₁ τ₀
  have hε : 0 < ε := lt_min hε₁ hτ₀
  let ψ : Fin m → ℝ → ℝ := fun k t ↦ if t < 0 then h t k else y t k
  have hψ_pos : ∀ {t : ℝ}, 0 < t → (fun i ↦ ψ i t) = y t := fun ht ↦ by
    ext i; simp [ψ, not_lt.mpr (le_of_lt ht)]
  have hψ_neg : ∀ {t : ℝ}, t < 0 → (fun i ↦ ψ i t) = h t := fun ht ↦ by ext i; simp [ψ, ht]
  have hψ_deriv : ∀ t ∈ Set.Ioo 0 ε, ∀ k : Fin m, HasDerivAt (ψ k) (f (y t) (h (t - τ₀)) k) t := by
    intro t ht k
    have ht1 : t ∈ Set.Ioo (-ε₁) ε₁ := ⟨by linarith [ht.1], lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have hev : ψ k =ᶠ[𝓝 t] fun s ↦ y s k := by
      filter_upwards [Ioi_mem_nhds ht.1] with s hs; simp [ψ, not_lt.mpr (le_of_lt hs)]
    exact ((hasDerivAt_pi.mp (hy_deriv t ht1)) k).congr_of_eventuallyEq hev
  have hODE : SolvesConstDelayODE f τ₀ ψ (Set.Ioo 0 ε) := by
    rw [solvesConstDelayODE_iff]; intro t ht k
    have hψk := hψ_deriv t ht k
    have hdel : t - τ₀ < 0 := by linarith [ht.2, min_le_right ε₁ τ₀]
    rwa [hψ_pos ht.1, hψ_neg hdel]
  have hPDE := (solvesConstDelayPDE_iff _ _ _ _ _).mp (hred ε hε ψ hODE)
  have heq_Ioo : ∀ t ∈ Set.Ioo 0 ε,
      F x (fun j ↦ ∑ k : Fin m, y t k * iteratedDeriv (j : ℕ) (φ k) x)
          (fun j ↦ ∑ k : Fin m, h (t - τ₀) k * iteratedDeriv (j : ℕ) (φ k) x) =
        ∑ k : Fin m, f (y t) (h (t - τ₀)) k * φ k x := by
    intro t ht
    have hdel : t - τ₀ < 0 := by linarith [ht.2, min_le_right ε₁ τ₀]
    have huniq := (hPDE x hx t ht).unique
      (hasDerivAt_generalizedSeparable_time φ ψ (fun k s ↦ f (y s) (h (s - τ₀)) k) x t
        (hψ_deriv t ht))
    rw [spatialJet_generalizedSeparable n ψ φ hφn x t,
      spatialJet_generalizedSeparable q ψ φ hφq x (t - τ₀)] at huniq
    simpa [congrFun (hψ_pos ht.1), congrFun (hψ_neg hdel)] using huniq
  have hy_cont : ContinuousAt y 0 := (hy_deriv 0 ⟨by linarith, hε₁⟩).continuousAt
  have hh_del_cont : ContinuousAt (fun t ↦ h (t - τ₀)) 0 :=
    (hh_cd.continuous.comp (continuous_id.sub continuous_const)).continuousAt
  let LHS : ℝ → ℝ := fun t ↦
    F x (fun j ↦ ∑ k : Fin m, y t k * iteratedDeriv (j : ℕ) (φ k) x)
        (fun j ↦ ∑ k : Fin m, h (t - τ₀) k * iteratedDeriv (j : ℕ) (φ k) x)
  let RHS : ℝ → ℝ := fun t ↦ ∑ k : Fin m, f (y t) (h (t - τ₀)) k * φ k x
  have hLHS_cont : ContinuousAt LHS 0 :=
    (hF x hx).continuousAt.comp
      ((continuousAt_pi.mpr fun j ↦ continuousAt_sum_univ _ fun k ↦
        (continuousAt_pi.mp hy_cont k).mul continuousAt_const).prodMk
      (continuousAt_pi.mpr fun j ↦ continuousAt_sum_univ _ fun k ↦
        (continuousAt_pi.mp hh_del_cont k).mul continuousAt_const))
  have hRHS_cont : ContinuousAt RHS 0 := continuousAt_sum_univ _ fun k ↦
    (continuousAt_pi.mp (hf.continuous.continuousAt.comp (hy_cont.prodMk hh_del_cont)) k).mul
      continuousAt_const
  have hev_nhds : LHS =ᶠ[nhdsWithin 0 (Set.Ioi 0)] RHS := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hε)] with t ht
    exact heq_Ioo t ht
  have hlim : LHS 0 = RHS 0 := tendsto_nhds_unique (hLHS_cont.tendsto.mono_left nhdsWithin_le_nhds)
    ((hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_nhds.symm)
  simpa [LHS, RHS, hy0, hhτ] using hlim

/-! ### Statement 5 and Remark 2: Generalized Separable Solutions with Variable Delay -/

/-- Statement 5 (invariant-subspace form): if `span {φ_1, ..., φ_m}` is invariant under `F` with
coefficients `f`, then for any variable delay `τ` and any solution `ψ` of
`ψ_k' = f_k(ψ(t); ψ(t - τ(t)))`, `u(x, t) = ∑ k, ψ_k(t) φ_k(x)` solves the variable-delay PDE. -/
theorem statement5_invariant {m n q : ℕ}
    {F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ}
    {φ : Fin m → ℝ → ℝ} {f : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {Ωx Ωt : Set ℝ} (hinv : IsInvariantDelaySubspace F φ f Ωx)
    (hφn : ∀ k : Fin m, ContDiff ℝ n (φ k)) (hφq : ∀ k : Fin m, ContDiff ℝ q (φ k))
    (τ : ℝ → ℝ) (ψ : Fin m → ℝ → ℝ) (hODE : SolvesVarDelayODE f τ ψ Ωt) :
    SolvesVarDelayPDE F τ (generalizedSeparableAnsatz φ ψ) Ωx Ωt := by
  rw [solvesVarDelayPDE_iff]; intro x hx t ht
  have htime : HasDerivAt (fun s ↦ generalizedSeparableAnsatz φ ψ x s)
      (∑ k : Fin m, f (fun i ↦ ψ i t) (fun i ↦ ψ i (t - τ t)) k * φ k x) t :=
    hasDerivAt_generalizedSeparable_time φ ψ
      (fun k s ↦ f (fun i ↦ ψ i s) (fun i ↦ ψ i (s - τ s)) k) x t
      ((solvesVarDelayODE_iff _ _ _ _).mp hODE t ht)
  have hsp := (isInvariantDelaySubspace_iff _ _ _ _).mp hinv
    (fun i ↦ ψ i t) (fun i ↦ ψ i (t - τ t)) x hx
  rw [← spatialJet_generalizedSeparable n ψ φ hφn x t,
    ← spatialJet_generalizedSeparable q ψ φ hφq x (t - τ t)] at hsp
  rwa [← hsp] at htime

/-- Statement 5 (`\eqref{bla1***}`–`\eqref{bla5***}`): if generalized separable solutions of
the constant-delay PDE (`τ₀ > 0`) are governed by the constant-delay ODE system `f`, then
`u(x, t) = ∑_{k=1}^m φ_k(x) ψ_k(t)` solves the variable-delay PDE for any `τ` and any
solution `ψ` of the variable-delay ODE system `f`. -/
theorem statement5 {m n q : ℕ}
    {F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ}
    {φ : Fin m → ℝ → ℝ} {f : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {Ωx Ωt : Set ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hφn : ∀ k : Fin m, ContDiff ℝ n (φ k)) (hφq : ∀ k : Fin m, ContDiff ℝ q (φ k))
    (hF : ∀ x ∈ Ωx, Continuous (Function.uncurry (F x)))
    (hred : ∀ (ε : ℝ), 0 < ε → ∀ (ψ : Fin m → ℝ → ℝ),
      SolvesConstDelayODE f τ₀ ψ (Set.Ioo 0 ε) →
      SolvesConstDelayPDE F τ₀ (generalizedSeparableAnsatz φ ψ) Ωx (Set.Ioo 0 ε))
    (τ : ℝ → ℝ) (ψ : Fin m → ℝ → ℝ) (hODE : SolvesVarDelayODE f τ ψ Ωt) :
    SolvesVarDelayPDE F τ (generalizedSeparableAnsatz φ ψ) Ωx Ωt :=
  statement5_invariant (invariantDelaySubspace_of_constDelay_reduction hτ₀ hf hφn hφq hF hred)
    hφn hφq τ ψ hODE

/-- Solution predicate for `L[u](x, t) = F(x, u, ..., u_x^{(n)}; ū, ..., ū_x^{(q)})`. -/
def SolvesGeneralTimeVarDelayPDE {s n q : ℕ} (a : Fin s → ℝ → ℝ)
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ) (τ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (Ωx Ωt : Set ℝ) : Prop :=
  ∀ x ∈ Ωx, ∀ t ∈ Ωt,
    linearTimeOperator a (fun r ↦ u x r) t = F x (spatialJet n u x t) (spatialJet q u x (t - τ t))

@[simp] lemma SolvesGeneralTimeVarDelayPDE_iff {s n q : ℕ} (a : Fin s → ℝ → ℝ)
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ) (τ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (Ωx Ωt : Set ℝ) :
    SolvesGeneralTimeVarDelayPDE a F τ u Ωx Ωt ↔ ∀ x ∈ Ωx, ∀ t ∈ Ωt,
      linearTimeOperator a (fun r ↦ u x r) t =
        F x (spatialJet n u x t) (spatialJet q u x (t - τ t)) := Iff.rfl

/-- Solution predicate for `L[ψ_k](t) = f_k(ψ(t); ψ(t - τ(t)))`. -/
def SolvesGeneralTimeVarDelayODE {s m : ℕ} (a : Fin s → ℝ → ℝ)
    (f : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (τ : ℝ → ℝ)
    (ψ : Fin m → ℝ → ℝ) (Ωt : Set ℝ) : Prop :=
  ∀ t ∈ Ωt, ∀ k : Fin m, linearTimeOperator a (ψ k) t = f (fun i ↦ ψ i t) (fun i ↦ ψ i (t - τ t)) k

@[simp] lemma SolvesGeneralTimeVarDelayODE_iff {s m : ℕ} (a : Fin s → ℝ → ℝ)
    (f : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (τ : ℝ → ℝ)
    (ψ : Fin m → ℝ → ℝ) (Ωt : Set ℝ) :
    SolvesGeneralTimeVarDelayODE a f τ ψ Ωt ↔ ∀ t ∈ Ωt, ∀ k : Fin m,
      linearTimeOperator a (ψ k) t = f (fun i ↦ ψ i t) (fun i ↦ ψ i (t - τ t)) k := Iff.rfl

/-- Linearity of `linearTimeOperator a` in the time variable on `generalizedSeparableAnsatz`. -/
lemma linearTimeOperator_generalizedSeparable {s m : ℕ} (a : Fin s → ℝ → ℝ)
    (φ : Fin m → ℝ → ℝ) (ψ : Fin m → ℝ → ℝ) (hψ : ∀ k : Fin m, ContDiff ℝ s (ψ k)) (x t : ℝ) :
    linearTimeOperator a (fun r ↦ generalizedSeparableAnsatz φ ψ x r) t =
      ∑ k : Fin m, linearTimeOperator a (ψ k) t * φ k x := by
  simp only [linearTimeOperator_apply]
  have hterm : ∀ i : Fin s,
      a i t * iteratedDeriv ((i : ℕ) + 1) (fun r ↦ generalizedSeparableAnsatz φ ψ x r) t =
        ∑ k : Fin m, a i t * iteratedDeriv ((i : ℕ) + 1) (ψ k) t * φ k x := by
    intro i
    rw [iteratedDeriv_generalizedSeparable_time ((i : ℕ) + 1) φ ψ
      (fun k ↦ (hψ k).of_le (by exact_mod_cast i.2)) x t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul]

/-- Remark 2: Statement 5 extends verbatim when `∂_t` is replaced on both sides by a general
linear time-differential operator `L[u] = ∑_{i=1}^s a_i(t) u_t^{(i)}`. -/
theorem statement5_remark2 {s m n q : ℕ} (a : Fin s → ℝ → ℝ)
    {F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ}
    {φ : Fin m → ℝ → ℝ} {f : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {Ωx Ωt : Set ℝ} (hinv : IsInvariantDelaySubspace F φ f Ωx)
    (hφn : ∀ k : Fin m, ContDiff ℝ n (φ k)) (hφq : ∀ k : Fin m, ContDiff ℝ q (φ k))
    (τ : ℝ → ℝ) (ψ : Fin m → ℝ → ℝ) (hψ : ∀ k : Fin m, ContDiff ℝ s (ψ k))
    (hODE : SolvesGeneralTimeVarDelayODE a f τ ψ Ωt) :
    SolvesGeneralTimeVarDelayPDE a F τ (generalizedSeparableAnsatz φ ψ) Ωx Ωt := by
  intro x hx t ht; rw [linearTimeOperator_generalizedSeparable a φ ψ hψ x t]
  have hsum : ∑ k : Fin m, linearTimeOperator a (ψ k) t * φ k x =
      ∑ k : Fin m, f (fun i ↦ ψ i t) (fun i ↦ ψ i (t - τ t)) k * φ k x :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hODE t ht k]
  rw [hsum, ← (isInvariantDelaySubspace_iff _ _ _ _).mp hinv
      (fun i ↦ ψ i t) (fun i ↦ ψ i (t - τ t)) x hx,
    spatialJet_generalizedSeparable n ψ φ hφn x t,
    spatialJet_generalizedSeparable q ψ φ hφq x (t - τ t)]

/-! ### Statement 6: Functional Separable Solutions with Variable Delay -/

/-- Degree-`d` Taylor polynomial centered at `x` with prescribed derivatives `ζ_0, ..., ζ_d`. -/
@[expose] noncomputable def taylorPoly (x : ℝ) {d : ℕ} (ζ : Fin (d + 1) → ℝ) (ξ : ℝ) : ℝ :=
  ∑ r : Fin (d + 1), (ζ r / (Nat.factorial r : ℝ)) * (ξ - x) ^ (r : ℕ)

@[simp] lemma taylorPoly_apply (x : ℝ) {d : ℕ} (ζ : Fin (d + 1) → ℝ) (ξ : ℝ) :
    taylorPoly x ζ ξ = ∑ r : Fin (d + 1), (ζ r / (Nat.factorial r : ℝ)) * (ξ - x) ^ (r : ℕ) := rfl

private lemma contDiff_nat_deriv {k : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (k + 1 : ℕ) g) :
    ContDiff ℝ k (deriv g) := by
  rw [contDiff_nat_iff_iteratedDeriv] at hg ⊢
  exact ⟨fun m hm ↦ by simpa [iteratedDeriv_succ'] using hg.1 (m + 1) (Nat.add_le_add_right hm 1),
    fun m hm ↦ by simpa [iteratedDeriv_succ'] using hg.2 (m + 1) (Nat.add_lt_add_right hm 1)⟩

private lemma contDiff_taylorPoly (x : ℝ) {d : ℕ} (ζ : Fin (d + 1) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (taylorPoly x ζ) :=
  ContDiff.sum fun r _ ↦ contDiff_const.mul ((contDiff_id.sub contDiff_const).pow r)

private lemma iteratedDeriv_taylorPoly (x : ℝ) {d : ℕ} (ζ : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    iteratedDeriv (j : ℕ) (taylorPoly x ζ) x = ζ j := by
  have hfun : taylorPoly x ζ =
      ∑ r : Fin (d + 1), fun ξ ↦ (ζ r / (Nat.factorial r : ℝ)) * (ξ - x) ^ (r : ℕ) := by
    ext ξ; simp
  rw [hfun, iteratedDeriv_sum]
  · have hterm : ∀ r : Fin (d + 1),
        iteratedDeriv (j : ℕ) (fun ξ ↦ (ζ r / (Nat.factorial r : ℝ)) * (ξ - x) ^ (r : ℕ)) x =
          if r = j then ζ j else 0 := fun r ↦ by
      have hsub : iteratedDeriv (j : ℕ) (fun ξ : ℝ ↦ (ξ - x) ^ (r : ℕ)) x =
          iteratedDeriv (j : ℕ) (fun z : ℝ ↦ z ^ (r : ℕ)) (x - x) :=
        congrFun (iteratedDeriv_comp_sub_const (n := (j : ℕ))
          (f := fun z : ℝ ↦ z ^ (r : ℕ)) (s := x)) x
      rw [iteratedDeriv_const_mul_field, hsub, sub_self, iteratedDeriv_fun_pow_zero]
      by_cases hrj : r = j
      · subst hrj; simp [Nat.factorial_ne_zero]
      · have hval : (j : ℕ) ≠ (r : ℕ) := fun h ↦ hrj (Fin.ext h.symm)
        simp [hrj, hval]
    simp_rw [hterm]; simp
  · intro r _
    exact ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow r)).contDiffAt).of_le
      (WithTop.coe_le_coe.mpr le_top)

private lemma iteratedDeriv_comp_congr_jet :
    ∀ (j : ℕ) {U g h : ℝ → ℝ} {x : ℝ},
      ContDiff ℝ j U → ContDiff ℝ j g → ContDiff ℝ j h →
      (∀ r ≤ j, iteratedDeriv r g x = iteratedDeriv r h x) →
      iteratedDeriv j (U ∘ g) x = iteratedDeriv j (U ∘ h) x
  | 0, U, _, _, x, _, _, _, hjet => by simpa using congrArg U (hjet 0 le_rfl)
  | j + 1, U, g, h, x, hU, hg, hh, hjet => by
    have hU' : ContDiff ℝ j (deriv U) := contDiff_nat_deriv hU
    have hg' : ContDiff ℝ j (deriv g) := contDiff_nat_deriv hg
    have hh' : ContDiff ℝ j (deriv h) := contDiff_nat_deriv hh
    have hUg_eq : deriv (U ∘ g) = (deriv U ∘ g) * deriv g := by
      ext ξ; exact ((hU.differentiable (by positivity)).differentiableAt.hasDerivAt.comp ξ
        (hg.differentiable (by positivity)).differentiableAt.hasDerivAt).deriv
    have hUh_eq : deriv (U ∘ h) = (deriv U ∘ h) * deriv h := by
      ext ξ; exact ((hU.differentiable (by positivity)).differentiableAt.hasDerivAt.comp ξ
        (hh.differentiable (by positivity)).differentiableAt.hasDerivAt).deriv
    rw [iteratedDeriv_succ', hUg_eq, iteratedDeriv_succ', hUh_eq]
    have hg_j : ContDiff ℝ j g := hg.of_le (by exact_mod_cast Nat.le_succ j)
    have hh_j : ContDiff ℝ j h := hh.of_le (by exact_mod_cast Nat.le_succ j)
    rw [iteratedDeriv_mul (hU'.comp hg_j).contDiffAt hg'.contDiffAt,
      iteratedDeriv_mul (hU'.comp hh_j).contDiffAt hh'.contDiffAt]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hIH := iteratedDeriv_comp_congr_jet r (hU'.of_le (by exact_mod_cast hr_le))
      (hg_j.of_le (by exact_mod_cast hr_le)) (hh_j.of_le (by exact_mod_cast hr_le))
      (fun s hs ↦ hjet s (le_trans hs (Nat.le_succ_of_le hr_le)))
    have htail : iteratedDeriv (j - r) (deriv g) x = iteratedDeriv (j - r) (deriv h) x := by
      rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
      exact hjet (j - r + 1) (Nat.add_le_add_right (Nat.sub_le j r) 1)
    rw [hIH, htail]

private lemma continuous_iteratedDeriv_comp_taylorPoly (x : ℝ) (d : ℕ) :
    ∀ (j : ℕ), j ≤ d → ∀ {U : ℝ → ℝ}, ContDiff ℝ j U →
      Continuous (fun ζ : Fin (d + 1) → ℝ ↦ iteratedDeriv j (fun ξ ↦ U (taylorPoly x ζ ξ)) x)
  | 0, _, U, hU => by
    have h0 : (fun ζ : Fin (d + 1) → ℝ ↦
        iteratedDeriv 0 (fun ξ ↦ U (taylorPoly x ζ ξ)) x) = fun ζ ↦ U (ζ 0) := by
      ext ζ; have hval := iteratedDeriv_taylorPoly x ζ 0
      simp only [Fin.val_zero, iteratedDeriv_zero] at hval; rw [iteratedDeriv_zero, hval]
    rw [h0]; exact hU.continuous.comp (continuous_apply 0)
  | j + 1, hjd, U, hU => by
    have hU1 : ContDiff ℝ (1 : ℕ) U := hU.of_le (by exact_mod_cast Nat.le_add_left 1 j)
    have hU' : ContDiff ℝ j (deriv U) := contDiff_nat_deriv hU
    have hstep : ∀ ζ : Fin (d + 1) → ℝ,
        iteratedDeriv (j + 1) (fun ξ ↦ U (taylorPoly x ζ ξ)) x =
          ∑ r : Fin (j + 1), (j.choose (r : ℕ) : ℝ) *
            iteratedDeriv (r : ℕ) (fun ξ ↦ deriv U (taylorPoly x ζ ξ)) x *
            ζ ⟨j - (r : ℕ) + 1, by omega⟩ := fun ζ ↦ by
      have hpoly_j : ContDiff ℝ j (taylorPoly x ζ) :=
        (contDiff_taylorPoly x ζ).of_le (WithTop.coe_le_coe.mpr le_top)
      have hpoly_d : ContDiff ℝ j (deriv (taylorPoly x ζ)) := contDiff_nat_deriv
        ((contDiff_taylorPoly x ζ).of_le (WithTop.coe_le_coe.mpr le_top))
      have hder : deriv (fun ξ ↦ U (taylorPoly x ζ ξ)) =
          (deriv U ∘ taylorPoly x ζ) * deriv (taylorPoly x ζ) := by
        ext ξ
        exact ((hU1.differentiable one_ne_zero).differentiableAt.hasDerivAt.comp ξ
          ((contDiff_taylorPoly x ζ).differentiable (by simp)).differentiableAt.hasDerivAt).deriv
      rw [iteratedDeriv_succ', hder,
        iteratedDeriv_mul (hU'.comp hpoly_j).contDiffAt hpoly_d.contDiffAt,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr_lt : j - (r : ℕ) + 1 < d + 1 :=
        Nat.lt_succ_of_le (le_trans (Nat.add_le_add_right (Nat.sub_le j _) 1) hjd)
      have htail : iteratedDeriv (j - (r : ℕ)) (deriv (taylorPoly x ζ)) x =
          ζ ⟨j - (r : ℕ) + 1, hr_lt⟩ := by
        rw [← iteratedDeriv_succ']; exact iteratedDeriv_taylorPoly x ζ ⟨j - (r : ℕ) + 1, hr_lt⟩
      rw [htail]; rfl
    simp_rw [hstep]
    refine continuous_sum_univ
      (fun (r : Fin (j + 1)) (ζ : Fin (d + 1) → ℝ) ↦ (j.choose (r : ℕ) : ℝ) *
        iteratedDeriv (r : ℕ) (fun ξ ↦ deriv U (taylorPoly x ζ ξ)) x *
        ζ ⟨j - (r : ℕ) + 1, by omega⟩) fun r ↦ ?_
    have hr_le : (r : ℕ) ≤ j := Nat.lt_succ_iff.mp r.2
    have hIH := continuous_iteratedDeriv_comp_taylorPoly x d (r : ℕ) (by omega)
      (hU'.of_le (by exact_mod_cast hr_le))
    exact Continuous.mul
      (f := fun ζ : Fin (d + 1) → ℝ ↦ (j.choose (r : ℕ) : ℝ) *
        iteratedDeriv (r : ℕ) (fun ξ ↦ deriv U (taylorPoly x ζ ξ)) x)
      (g := fun ζ : Fin (d + 1) → ℝ ↦ ζ ⟨j - (r : ℕ) + 1, Nat.lt_succ_of_le (by omega)⟩)
      (continuous_const.mul hIH) (continuous_apply _)

/-- Spatial operator induced on `z` by the functional substitution `u(x, t) = U(z(x, t))`:
`F̃(x, ζ, ζ̄) = (U'(ζ_0))⁻¹ F(x, J^n_x(U ∘ P_{x, ζ})(x), J^q_x(U ∘ P_{x, ζ̄})(x))`. -/
@[expose] noncomputable def transformedSpatialOperator {n q : ℕ}
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ) (U : ℝ → ℝ)
    (x : ℝ) (ζ : Fin (n + 1) → ℝ) (ζbar : Fin (q + 1) → ℝ) : ℝ :=
  (deriv U (ζ 0))⁻¹ * F x (spatialJetOfFun n (fun ξ ↦ U (taylorPoly x ζ ξ)) x)
    (spatialJetOfFun q (fun ξ ↦ U (taylorPoly x ζbar ξ)) x)

@[simp] lemma transformedSpatialOperator_apply {n q : ℕ}
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ) (U : ℝ → ℝ)
    (x : ℝ) (ζ : Fin (n + 1) → ℝ) (ζbar : Fin (q + 1) → ℝ) :
    transformedSpatialOperator F U x ζ ζbar =
      (deriv U (ζ 0))⁻¹ * F x (spatialJetOfFun n (fun ξ ↦ U (taylorPoly x ζ ξ)) x)
        (spatialJetOfFun q (fun ξ ↦ U (taylorPoly x ζbar ξ)) x) := rfl

private lemma spatialJetOfFun_comp_eq_taylorPoly {d : ℕ} {U g : ℝ → ℝ}
    (hU : ContDiff ℝ d U) (hg : ContDiff ℝ d g) (x : ℝ) :
    spatialJetOfFun d (fun ξ ↦ U (g ξ)) x =
      spatialJetOfFun d (fun ξ ↦ U (taylorPoly x (spatialJetOfFun d g x) ξ)) x := by
  ext j; simp only [spatialJetOfFun_apply]
  refine iteratedDeriv_comp_congr_jet (j : ℕ)
    (hU.of_le (by exact_mod_cast Nat.le_of_lt_succ j.2))
    (hg.of_le (by exact_mod_cast Nat.le_of_lt_succ j.2))
    ((contDiff_taylorPoly x (spatialJetOfFun d g x)).of_le (WithTop.coe_le_coe.mpr le_top))
    fun r hr ↦ ?_
  have h0 := iteratedDeriv_taylorPoly x (spatialJetOfFun d g x) ⟨r, lt_of_le_of_lt hr j.2⟩
  simp only [spatialJetOfFun_apply] at h0; exact h0.symm

private lemma spatialJet_functionalSeparable_eq_taylor {m n : ℕ} {U : ℝ → ℝ}
    {φ : Fin m → ℝ → ℝ} (hU : ContDiff ℝ n U) (hφ : ∀ k : Fin m, ContDiff ℝ n (φ k))
    (ψ : Fin m → ℝ → ℝ) (x s : ℝ) :
    spatialJet n (fun ξ r ↦ U (generalizedSeparableAnsatz φ ψ ξ r)) x s =
      spatialJetOfFun n (fun ξ ↦
        U (taylorPoly x (spatialJet n (generalizedSeparableAnsatz φ ψ) x s) ξ)) x := by
  have hzs : ContDiff ℝ n (fun ξ ↦ generalizedSeparableAnsatz φ ψ ξ s) := by
    rw [generalizedSeparableAnsatz_def]; exact ContDiff.sum fun k _ ↦ contDiff_const.mul (hφ k)
  rw [spatialJet_eq_spatialJetOfFun, spatialJet_eq_spatialJetOfFun]
  exact spatialJetOfFun_comp_eq_taylorPoly hU hzs x

/-- Statement 6 (invariant-subspace form): if `(φ, f)` is invariant under
`transformedSpatialOperator F U` on `Ωx` and `U'(z(x, t)) ≠ 0`, then
`u(x, t) = U(∑ k, ψ_k(t) φ_k(x))` solves the variable-delay PDE whenever `ψ` solves `f`. -/
theorem statement6_invariant {m n q : ℕ}
    {F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ}
    {U : ℝ → ℝ} {φ : Fin m → ℝ → ℝ} {f : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {Ωx Ωt : Set ℝ} (hinv : IsInvariantDelaySubspace (transformedSpatialOperator F U) φ f Ωx)
    (hφn : ∀ k : Fin m, ContDiff ℝ n (φ k)) (hφq : ∀ k : Fin m, ContDiff ℝ q (φ k))
    (hU : ContDiff ℝ (max (max n q) 1) U) (τ : ℝ → ℝ) (ψ : Fin m → ℝ → ℝ)
    (hU' : ∀ x ∈ Ωx, ∀ t ∈ Ωt, deriv U (generalizedSeparableAnsatz φ ψ x t) ≠ 0)
    (hODE : SolvesVarDelayODE f τ ψ Ωt) :
    SolvesVarDelayPDE F τ (functionalSeparableAnsatz U φ ψ) Ωx Ωt := by
  have hzPDE := (solvesVarDelayPDE_iff _ _ _ _ _).mp (statement5_invariant hinv hφn hφq τ ψ hODE)
  have hUn : ContDiff ℝ n U :=
    hU.of_le (le_trans (le_max_left (n : WithTop ℕ∞) q) (le_max_left _ 1))
  have hUq : ContDiff ℝ q U :=
    hU.of_le (le_trans (le_max_right (n : WithTop ℕ∞) q) (le_max_left _ 1))
  have hU1 : ContDiff ℝ (1 : ℕ) U := hU.of_le (le_max_right (max (n : WithTop ℕ∞) q) 1)
  rw [solvesVarDelayPDE_iff, functionalSeparableAnsatz_def]; intro x hx t ht
  set z : ℝ → ℝ → ℝ := generalizedSeparableAnsatz φ ψ
  have hcomp : HasDerivAt (fun s ↦ U (z x s)) (deriv U (z x t) *
      transformedSpatialOperator F U x (spatialJet n z x t) (spatialJet q z x (t - τ t))) t :=
    ((hU1.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp t (hzPDE x hx t ht)
  rw [transformedSpatialOperator_apply, spatialJet_zero,
    ← spatialJet_functionalSeparable_eq_taylor hUn hφn ψ x t,
    ← spatialJet_functionalSeparable_eq_taylor hUq hφq ψ x (t - τ t),
    mul_inv_cancel_left₀ (hU' x hx t ht)] at hcomp
  exact hcomp

/-- Statement 6 (`\eqref{new1}`): if functional separable solutions
`u(x, t) = U(∑ k, φ_k(x) ψ_k(t))` of the constant-delay PDE (`τ₀ > 0`, `U' ≠ 0`) are
governed by the constant-delay ODE system `f`, then `u(x, t) = U(∑_{k=1}^m φ_k(x) ψ_k(t))`
solves the variable-delay PDE for any `τ` and any solution `ψ` of `f`. -/
theorem statement6 {m n q : ℕ}
    {F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ}
    {U : ℝ → ℝ} {φ : Fin m → ℝ → ℝ} {f : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {Ωx Ωt : Set ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hφn : ∀ k : Fin m, ContDiff ℝ n (φ k)) (hφq : ∀ k : Fin m, ContDiff ℝ q (φ k))
    (hU : ContDiff ℝ (max (max n q) 1) U) (hUne : ∀ z : ℝ, deriv U z ≠ 0)
    (hF : ∀ x ∈ Ωx, Continuous (Function.uncurry (F x)))
    (hred : ∀ (ε : ℝ), 0 < ε → ∀ (ψ : Fin m → ℝ → ℝ),
      SolvesConstDelayODE f τ₀ ψ (Set.Ioo 0 ε) →
      SolvesConstDelayPDE F τ₀ (functionalSeparableAnsatz U φ ψ) Ωx (Set.Ioo 0 ε))
    (τ : ℝ → ℝ) (ψ : Fin m → ℝ → ℝ) (hODE : SolvesVarDelayODE f τ ψ Ωt) :
    SolvesVarDelayPDE F τ (functionalSeparableAnsatz U φ ψ) Ωx Ωt := by
  have hUn : ContDiff ℝ n U :=
    hU.of_le (le_trans (le_max_left (n : WithTop ℕ∞) q) (le_max_left _ 1))
  have hUq : ContDiff ℝ q U :=
    hU.of_le (le_trans (le_max_right (n : WithTop ℕ∞) q) (le_max_left _ 1))
  have hU1 : ContDiff ℝ (1 : ℕ) U := hU.of_le (le_max_right (max (n : WithTop ℕ∞) q) 1)
  have hF_trans : ∀ x ∈ Ωx, Continuous (Function.uncurry (transformedSpatialOperator F U x)) :=
    fun x hx ↦ by
      have hdU_cont : Continuous (deriv U) := by
        rw [← iteratedDeriv_one]; exact hU1.continuous_iteratedDeriv 1 le_rfl
      have hinv : Continuous (fun p : (Fin (n + 1) → ℝ) × (Fin (q + 1) → ℝ) ↦
          (deriv U (p.1 0))⁻¹) :=
        (hdU_cont.comp ((continuous_apply 0).comp continuous_fst)).inv₀ fun p ↦ hUne (p.1 0)
      have hj1 : Continuous (fun p : (Fin (n + 1) → ℝ) × (Fin (q + 1) → ℝ) ↦
          spatialJetOfFun n (fun ξ ↦ U (taylorPoly x p.1 ξ)) x) := continuous_pi fun j ↦ by
        simp only [spatialJetOfFun_apply]
        exact (continuous_iteratedDeriv_comp_taylorPoly x n j (Nat.le_of_lt_succ j.2)
          (hUn.of_le (by exact_mod_cast Nat.le_of_lt_succ j.2))).comp continuous_fst
      have hj2 : Continuous (fun p : (Fin (n + 1) → ℝ) × (Fin (q + 1) → ℝ) ↦
          spatialJetOfFun q (fun ξ ↦ U (taylorPoly x p.2 ξ)) x) := continuous_pi fun j ↦ by
        simp only [spatialJetOfFun_apply]
        exact (continuous_iteratedDeriv_comp_taylorPoly x q j (Nat.le_of_lt_succ j.2)
          (hUq.of_le (by exact_mod_cast Nat.le_of_lt_succ j.2))).comp continuous_snd
      exact hinv.mul ((hF x hx).comp (hj1.prodMk hj2))
  have hred_z : ∀ (ε : ℝ), 0 < ε → ∀ (ψ : Fin m → ℝ → ℝ),
      SolvesConstDelayODE f τ₀ ψ (Set.Ioo 0 ε) → SolvesConstDelayPDE
        (transformedSpatialOperator F U) τ₀ (generalizedSeparableAnsatz φ ψ) Ωx (Set.Ioo 0 ε) := by
    intro ε hε ψ hODE_c; rw [solvesConstDelayPDE_iff]; intro x hx t ht
    set z : ℝ → ℝ → ℝ := generalizedSeparableAnsatz φ ψ
    have hPDE_u := (solvesConstDelayPDE_iff _ _ _ _ _).mp (hred ε hε ψ hODE_c) x hx t ht
    rw [functionalSeparableAnsatz_def] at hPDE_u
    have hzt : HasDerivAt (fun s ↦ z x s)
        (∑ k : Fin m, f (fun i ↦ ψ i t) (fun i ↦ ψ i (t - τ₀)) k * φ k x) t :=
      hasDerivAt_generalizedSeparable_time φ ψ
        (fun k s ↦ f (fun i ↦ ψ i s) (fun i ↦ ψ i (s - τ₀)) k) x t
        ((solvesConstDelayODE_iff _ _ _ _).mp hODE_c t ht)
    have heq := hPDE_u.unique
      (((hU1.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp t hzt)
    rw [show transformedSpatialOperator F U x (spatialJet n z x t) (spatialJet q z x (t - τ₀)) =
        ∑ k : Fin m, f (fun i ↦ ψ i t) (fun i ↦ ψ i (t - τ₀)) k * φ k x by
      rw [transformedSpatialOperator_apply, spatialJet_zero,
        ← spatialJet_functionalSeparable_eq_taylor hUn hφn ψ x t,
        ← spatialJet_functionalSeparable_eq_taylor hUq hφq ψ x (t - τ₀),
        heq, inv_mul_cancel_left₀ (hUne (z x t))]]
    exact hzt
  exact statement6_invariant
    (invariantDelaySubspace_of_constDelay_reduction hτ₀ hf hφn hφq hF_trans hred_z)
    hφn hφq hU τ ψ (fun x _ t _ ↦ hUne _) hODE

/-! ### Example 4: Quadratic Reaction-Diffusion Equation with Delay -/

/-- Spatial operator `a (u u_x)_x + b ū = a (u_x^2 + u u_{xx}) + b ū` of Example 4. -/
@[expose] def example4Op (a b : ℝ) (_x : ℝ) (j : Fin 3 → ℝ) (jbar : Fin 1 → ℝ) : ℝ :=
  a * (j 1 ^ 2 + j 0 * j 2) + b * jbar 0

@[simp] lemma example4Op_apply (a b x : ℝ) (j : Fin 3 → ℝ) (jbar : Fin 1 → ℝ) :
    example4Op a b x j jbar = a * (j 1 ^ 2 + j 0 * j 2) + b * jbar 0 := rfl

/-- Spatial basis `(x^2, 1)` of Example 4 (`\eqref{xeq:04aa}`). -/
@[expose] def example4Basis : Fin 2 → ℝ → ℝ := ![fun x ↦ x ^ 2, fun _ ↦ 1]

@[simp] lemma example4Basis_zero (x : ℝ) : example4Basis 0 x = x ^ 2 := rfl
@[simp] lemma example4Basis_one (x : ℝ) : example4Basis 1 x = 1 := rfl

/-- Delay ODE right-hand side `(6 a ψ_1^2 + b ψ̄_1, 2 a ψ_1 ψ_2 + b ψ̄_2)` of Example 4. -/
@[expose] def example4ODE (a b : ℝ) (c cbar : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![6 * a * c 0 ^ 2 + b * cbar 0, 2 * a * c 0 * c 1 + b * cbar 1]

@[simp] lemma example4ODE_apply (a b : ℝ) (c cbar : Fin 2 → ℝ) :
    example4ODE a b c cbar = ![6 * a * c 0 ^ 2 + b * cbar 0, 2 * a * c 0 * c 1 + b * cbar 1] := rfl

private lemma contDiff_example4Basis (n : ℕ) (k : Fin 2) : ContDiff ℝ n (example4Basis k) := by
  fin_cases k; exacts [contDiff_id.pow 2, contDiff_const]

private lemma example4_invariant (a b : ℝ) (Ωx : Set ℝ) :
    IsInvariantDelaySubspace (example4Op a b) example4Basis (example4ODE a b) Ωx := by
  rw [isInvariantDelaySubspace_iff]; intro c cbar x _
  have hd0_1 : iteratedDeriv 1 (example4Basis 0) x = 2 * x := by
    rw [iteratedDeriv_one]
    exact (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2) (2 * x) x).deriv
  have hd0_2 : iteratedDeriv 2 (example4Basis 0) x = 2 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    have hfun : deriv (example4Basis 0) = fun ξ : ℝ ↦ 2 * ξ := funext fun ξ ↦
      (by simpa using hasDerivAt_pow 2 ξ : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * ξ) ξ).deriv
    rw [hfun]
    exact (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ) :
      HasDerivAt (fun ξ : ℝ ↦ 2 * ξ) 2 x).deriv
  have hd1_1 : iteratedDeriv 1 (example4Basis 1) x = 0 := iteratedDeriv_one_const 1 x
  have hd1_2 : iteratedDeriv 2 (example4Basis 1) x = 0 := iteratedDeriv_two_const 1 x
  simp only [example4Op_apply, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, iteratedDeriv_zero, example4Basis_zero, example4Basis_one, hd0_1, hd0_2,
    hd1_1, hd1_2, example4ODE_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Example 4 (`\eqref{xeq:01aa}`–`\eqref{xeq:05aa}`): `u(x, t) = ψ_1(t) x^2 + ψ_2(t)` solves
`u_t = a (u u_x)_x + b u(x, t - τ₀)` whenever `(ψ_1, ψ_2)` solves the constant-delay ODE. -/
theorem example4_constDelay (a b τ₀ : ℝ) (ψ : Fin 2 → ℝ → ℝ) (Ωx Ωt : Set ℝ)
    (hODE : SolvesConstDelayODE (example4ODE a b) τ₀ ψ Ωt) :
    SolvesConstDelayPDE (example4Op a b) τ₀ (generalizedSeparableAnsatz example4Basis ψ) Ωx Ωt := by
  rw [solvesConstDelayPDE_iff]
  exact (solvesVarDelayPDE_iff _ _ _ _ _).mp (statement5_invariant (example4_invariant a b Ωx)
    (contDiff_example4Basis 2) (contDiff_example4Basis 0) (fun _ ↦ τ₀) ψ (by simpa using hODE))

/-- Example 4 (`\eqref{xeq:04aa}`–`\eqref{xeq:06aa}`): `u(x, t) = ψ_1(t) x^2 + ψ_2(t)` solves
`u_t = a (u u_x)_x + b u(x, t - τ(t))` whenever `(ψ_1, ψ_2)` solves the variable-delay ODE. -/
theorem example4_varDelay (a b : ℝ) (τ : ℝ → ℝ) (ψ : Fin 2 → ℝ → ℝ) (Ωx Ωt : Set ℝ)
    (hODE : SolvesVarDelayODE (example4ODE a b) τ ψ Ωt) :
    SolvesVarDelayPDE (example4Op a b) τ (generalizedSeparableAnsatz example4Basis ψ) Ωx Ωt :=
  statement5_invariant (example4_invariant a b Ωx) (contDiff_example4Basis 2)
    (contDiff_example4Basis 0) τ ψ hODE

/-! ### Example 5: Logarithmic Reaction-Diffusion Equation with Delay -/

/-- Spatial operator `u_{xx} + u (a ln^2 u + b ln ū)` of Example 5. -/
@[expose] noncomputable def example5Op (a b : ℝ) (_x : ℝ)
    (j : Fin 3 → ℝ) (jbar : Fin 1 → ℝ) : ℝ :=
  j 2 + j 0 * (a * (Real.log (j 0)) ^ 2 + b * Real.log (jbar 0))

@[simp] lemma example5Op_apply (a b x : ℝ) (j : Fin 3 → ℝ) (jbar : Fin 1 → ℝ) :
    example5Op a b x j jbar = j 2 + j 0 * (a * (Real.log (j 0)) ^ 2 + b * Real.log (jbar 0)) := rfl

/-- Coordinate function `φ(x) = C_1 cos(√a x) + C_2 sin(√a x)` of Example 5. -/
@[expose] noncomputable def example5Phi (a C₁ C₂ x : ℝ) : ℝ :=
  C₁ * Real.cos (Real.sqrt a * x) + C₂ * Real.sin (Real.sqrt a * x)

@[simp] lemma example5Phi_apply (a C₁ C₂ x : ℝ) :
    example5Phi a C₁ C₂ x = C₁ * Real.cos (Real.sqrt a * x) + C₂ * Real.sin (Real.sqrt a * x) := rfl

/-- Spatial basis `(φ(x), 1)` of Example 5 (`\eqref{xeq12:10***}`). -/
@[expose] noncomputable def example5Basis (a C₁ C₂ : ℝ) : Fin 2 → ℝ → ℝ :=
  ![example5Phi a C₁ C₂, fun _ ↦ 1]

@[simp] lemma example5Basis_zero (a C₁ C₂ x : ℝ) :
    example5Basis a C₁ C₂ 0 x = example5Phi a C₁ C₂ x := rfl
@[simp] lemma example5Basis_one (a C₁ C₂ x : ℝ) : example5Basis a C₁ C₂ 1 x = 1 := rfl

/-- Delay ODE right-hand side of Example 5 (`\eqref{xeq12:11***}`). -/
@[expose] def example5ODE (a b C₁ C₂ : ℝ) (c cbar : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![2 * a * c 0 * c 1 - a * c 0 + b * cbar 0,
    a * (C₁ ^ 2 + C₂ ^ 2) * c 0 ^ 2 + a * c 1 ^ 2 + b * cbar 1]

@[simp] lemma example5ODE_apply (a b C₁ C₂ : ℝ) (c cbar : Fin 2 → ℝ) :
    example5ODE a b C₁ C₂ c cbar = ![2 * a * c 0 * c 1 - a * c 0 + b * cbar 0,
      a * (C₁ ^ 2 + C₂ ^ 2) * c 0 ^ 2 + a * c 1 ^ 2 + b * cbar 1] := rfl

private lemma contDiff_example5Phi (a C₁ C₂ : ℝ) (n : ℕ) : ContDiff ℝ n (example5Phi a C₁ C₂) := by
  have hlin : ContDiff ℝ n (fun x : ℝ ↦ Real.sqrt a * x) := contDiff_const.mul contDiff_id
  have hcos : ContDiff ℝ n (fun x : ℝ ↦ C₁ * Real.cos (Real.sqrt a * x)) :=
    contDiff_const.mul ((Real.contDiff_cos.of_le (WithTop.coe_le_coe.mpr le_top)).comp hlin)
  have hsin : ContDiff ℝ n (fun x : ℝ ↦ C₂ * Real.sin (Real.sqrt a * x)) :=
    contDiff_const.mul ((Real.contDiff_sin.of_le (WithTop.coe_le_coe.mpr le_top)).comp hlin)
  exact hcos.add hsin

private lemma contDiff_example5Basis (a C₁ C₂ : ℝ) (n : ℕ) (k : Fin 2) :
    ContDiff ℝ n (example5Basis a C₁ C₂ k) := by
  fin_cases k
  · exact contDiff_example5Phi a C₁ C₂ n
  · exact contDiff_const

private lemma deriv_example5Phi (a C₁ C₂ x : ℝ) :
    deriv (example5Phi a C₁ C₂) x =
      Real.sqrt a * (-C₁ * Real.sin (Real.sqrt a * x) + C₂ * Real.cos (Real.sqrt a * x)) := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ Real.sqrt a * ξ) (Real.sqrt a) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.sqrt a)
  have hcos := ((Real.hasDerivAt_cos (Real.sqrt a * x)).comp x hlin).const_mul C₁
  have hsin := ((Real.hasDerivAt_sin (Real.sqrt a * x)).comp x hlin).const_mul C₂
  have hd : HasDerivAt
      (fun ξ : ℝ ↦ C₁ * Real.cos (Real.sqrt a * ξ) + C₂ * Real.sin (Real.sqrt a * ξ))
      (C₁ * (-Real.sin (Real.sqrt a * x) * Real.sqrt a) +
        C₂ * (Real.cos (Real.sqrt a * x) * Real.sqrt a)) x := hcos.add hsin
  change deriv (fun ξ : ℝ ↦ C₁ * Real.cos (Real.sqrt a * ξ) +
    C₂ * Real.sin (Real.sqrt a * ξ)) x = _
  rw [hd.deriv]; ring

private lemma iteratedDeriv2_example5Phi {a : ℝ} (ha : 0 < a) (C₁ C₂ x : ℝ) :
    iteratedDeriv 2 (example5Phi a C₁ C₂) x = -a * example5Phi a C₁ C₂ x := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  have hfun : deriv (example5Phi a C₁ C₂) = fun ξ ↦
      Real.sqrt a * (-C₁ * Real.sin (Real.sqrt a * ξ) + C₂ * Real.cos (Real.sqrt a * ξ)) := by
    ext ξ; exact deriv_example5Phi a C₁ C₂ ξ
  rw [hfun]
  have hlin : HasDerivAt (fun ξ : ℝ ↦ Real.sqrt a * ξ) (Real.sqrt a) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.sqrt a)
  have hsin := ((Real.hasDerivAt_sin (Real.sqrt a * x)).comp x hlin).const_mul (-C₁)
  have hcos := ((Real.hasDerivAt_cos (Real.sqrt a * x)).comp x hlin).const_mul C₂
  have hd : HasDerivAt
      (fun ξ ↦ Real.sqrt a * (-C₁ * Real.sin (Real.sqrt a * ξ) + C₂ * Real.cos (Real.sqrt a * ξ)))
      (Real.sqrt a * (-C₁ * (Real.cos (Real.sqrt a * x) * Real.sqrt a) +
        C₂ * (-Real.sin (Real.sqrt a * x) * Real.sqrt a))) x :=
    (hsin.add hcos).const_mul (Real.sqrt a)
  rw [hd.deriv, example5Phi_apply, show Real.sqrt a * (-C₁ * (Real.cos (Real.sqrt a * x) *
      Real.sqrt a) + C₂ * (-Real.sin (Real.sqrt a * x) * Real.sqrt a)) =
      -(Real.sqrt a * Real.sqrt a) * (C₁ * Real.cos (Real.sqrt a * x) +
        C₂ * Real.sin (Real.sqrt a * x)) by ring, Real.mul_self_sqrt (le_of_lt ha)]

private lemma example5_invariant {a : ℝ} (ha : 0 < a) (b C₁ C₂ : ℝ) (Ωx : Set ℝ) :
    IsInvariantDelaySubspace (transformedSpatialOperator (example5Op a b) Real.exp)
      (example5Basis a C₁ C₂) (example5ODE a b C₁ C₂) Ωx := by
  rw [isInvariantDelaySubspace_iff]; intro c cbar x _
  let ζ : Fin 3 → ℝ := fun j ↦
    ∑ k : Fin 2, c k * iteratedDeriv (j : ℕ) (example5Basis a C₁ C₂ k) x
  let ζbar : Fin 1 → ℝ := fun j ↦
    ∑ k : Fin 2, cbar k * iteratedDeriv (j : ℕ) (example5Basis a C₁ C₂ k) x
  let g : ℝ → ℝ := taylorPoly x ζ; let gbar : ℝ → ℝ := taylorPoly x ζbar
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_taylorPoly x ζ
  have hphi0 : example5Basis a C₁ C₂ 0 = example5Phi a C₁ C₂ := rfl
  have hphi1 : example5Basis a C₁ C₂ 1 = fun _ ↦ 1 := rfl
  have hg0 : g x = c 0 * example5Phi a C₁ C₂ x + c 1 := by
    rw [show g x = ζ 0 by simpa [g, iteratedDeriv_zero] using iteratedDeriv_taylorPoly x ζ 0]
    simp [ζ, Fin.sum_univ_two, Fin.isValue]
  have hg1 : deriv g x = c 0 * deriv (example5Phi a C₁ C₂) x := by
    rw [show deriv g x = ζ 1 by simpa [iteratedDeriv_one] using iteratedDeriv_taylorPoly x ζ 1]
    simp [ζ, Fin.sum_univ_two, Fin.isValue, hphi0, hphi1, iteratedDeriv_one]
  have hg2 : iteratedDeriv 2 g x = c 0 * (-a * example5Phi a C₁ C₂ x) := by
    rw [show iteratedDeriv 2 g x = ζ 2 by simpa using iteratedDeriv_taylorPoly x ζ 2]
    simp [ζ, Fin.sum_univ_two, Fin.isValue, hphi0, hphi1,
      iteratedDeriv2_example5Phi ha C₁ C₂ x, iteratedDeriv_two_const]
  have hgbar0 : gbar x = cbar 0 * example5Phi a C₁ C₂ x + cbar 1 := by
    rw [show gbar x = ζbar 0 by simp [gbar]]; simp [ζbar, Fin.sum_univ_two, Fin.isValue]
  have hexp_d1 : deriv (fun ξ ↦ Real.exp (g ξ)) = fun ξ ↦ Real.exp (g ξ) * deriv g ξ := by
    ext ξ; exact ((Real.hasDerivAt_exp (g ξ)).comp ξ
      ((hg_cd.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv
  have hexp_d2 : iteratedDeriv 2 (fun ξ ↦ Real.exp (g ξ)) x =
      Real.exp (g x) * (deriv g x ^ 2 + iteratedDeriv 2 g x) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hexp_d1]
    have h1 : HasDerivAt (fun ξ ↦ Real.exp (g ξ)) (Real.exp (g x) * deriv g x) x :=
      (Real.hasDerivAt_exp (g x)).comp x
        ((hg_cd.differentiable (by simp)).differentiableAt.hasDerivAt)
    have h2 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
      have hg3 : ContDiff ℝ (3 : ℕ) g := hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)
      have hdiff : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
        ((contDiff_nat_deriv hg3).differentiable (by simp)).differentiableAt.hasDerivAt
      rwa [show deriv (deriv g) x = iteratedDeriv 2 g x by
        rw [iteratedDeriv_succ', iteratedDeriv_one]] at hdiff
    have hm : deriv (fun ξ ↦ Real.exp (g ξ) * deriv g ξ) x =
        (Real.exp (g x) * deriv g x) * deriv g x + Real.exp (g x) * iteratedDeriv 2 g x :=
      (h1.mul h2).deriv
    rw [hm]; ring
  have htrig : (deriv (example5Phi a C₁ C₂) x) ^ 2 =
      a * (C₁ ^ 2 + C₂ ^ 2 - (example5Phi a C₁ C₂ x) ^ 2) := by
    rw [deriv_example5Phi, example5Phi_apply]; set θ : ℝ := Real.sqrt a * x
    rw [show (Real.sqrt a * (-C₁ * Real.sin θ + C₂ * Real.cos θ)) ^ 2 = Real.sqrt a ^ 2 *
        ((C₁ ^ 2 + C₂ ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
          (C₁ * Real.cos θ + C₂ * Real.sin θ) ^ 2) by ring,
      Real.sq_sqrt (le_of_lt ha), Real.cos_sq_add_sin_sq θ]; ring
  rw [transformedSpatialOperator_apply, Real.deriv_exp]
  simp only [spatialJetOfFun_apply, Fin.val_zero, Fin.val_two, example5Op_apply]
  have hsum0 : (∑ k : Fin 2, c k * iteratedDeriv 0 (example5Basis a C₁ C₂ k) x) = g x := by
    rw [hg0]; simp [Fin.sum_univ_two, Fin.isValue]
  rw [hsum0, iteratedDeriv_zero, iteratedDeriv_zero]
  change (Real.exp (g x))⁻¹ * (iteratedDeriv 2 (fun ξ ↦ Real.exp (g ξ)) x +
      Real.exp (g x) * (a * (Real.log (Real.exp (g x))) ^ 2 + b * Real.log (Real.exp (gbar x)))) =
    ∑ k : Fin 2, example5ODE a b C₁ C₂ c cbar k * example5Basis a C₁ C₂ k x
  rw [hexp_d2, Real.log_exp, Real.log_exp, hg0, hg1, hg2, hgbar0]
  have hcancel : (Real.exp (c 0 * example5Phi a C₁ C₂ x + c 1))⁻¹ *
      (Real.exp (c 0 * example5Phi a C₁ C₂ x + c 1) *
        ((c 0 * deriv (example5Phi a C₁ C₂) x) ^ 2 + c 0 * (-a * example5Phi a C₁ C₂ x)) +
       Real.exp (c 0 * example5Phi a C₁ C₂ x + c 1) * (a * (c 0 * example5Phi a C₁ C₂ x + c 1) ^ 2 +
          b * (cbar 0 * example5Phi a C₁ C₂ x + cbar 1))) =
      (c 0 * deriv (example5Phi a C₁ C₂) x) ^ 2 + c 0 * (-a * example5Phi a C₁ C₂ x) +
        (a * (c 0 * example5Phi a C₁ C₂ x + c 1) ^ 2 +
          b * (cbar 0 * example5Phi a C₁ C₂ x + cbar 1)) := by
    field_simp [Real.exp_ne_zero (c 0 * example5Phi a C₁ C₂ x + c 1)]
  rw [hcancel, show (c 0 * deriv (example5Phi a C₁ C₂) x) ^ 2 =
      c 0 ^ 2 * (deriv (example5Phi a C₁ C₂) x) ^ 2 by ring, htrig]
  simp only [Fin.sum_univ_two, Fin.isValue, example5ODE_apply, example5Basis_zero,
    example5Basis_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Example 5 (`\eqref{xeq12:09***}`–`\eqref{xeq12:11***}`): for `a > 0`,
`u(x, t) = exp(ψ_1(t) φ(x) + ψ_2(t))` solves `u_t = u_{xx} + u (a ln^2 u + b ln u(x, t - τ₀))`
whenever `(ψ_1, ψ_2)` solves the constant-delay ODE system `example5ODE a b C₁ C₂`. -/
theorem example5_constDelay {a : ℝ} (ha : 0 < a) (b C₁ C₂ τ₀ : ℝ) (ψ : Fin 2 → ℝ → ℝ)
    (Ωx Ωt : Set ℝ) (hODE : SolvesConstDelayODE (example5ODE a b C₁ C₂) τ₀ ψ Ωt) :
    SolvesConstDelayPDE (example5Op a b) τ₀
      (functionalSeparableAnsatz Real.exp (example5Basis a C₁ C₂) ψ) Ωx Ωt := by
  rw [solvesConstDelayPDE_iff]
  exact (solvesVarDelayPDE_iff _ _ _ _ _).mp (statement6_invariant
    (example5_invariant ha b C₁ C₂ Ωx) (contDiff_example5Basis a C₁ C₂ 2)
    (contDiff_example5Basis a C₁ C₂ 0) (Real.contDiff_exp.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun _ ↦ τ₀) ψ (fun x _ t _ ↦ by rw [Real.deriv_exp]; exact Real.exp_ne_zero _)
    (by simpa using hODE))

/-- Example 5 (`\eqref{xeq12:10***}`–`\eqref{xeq12:12***}`): for `a > 0`,
`u(x, t) = exp(ψ_1(t) φ(x) + ψ_2(t))` solves `u_t = u_{xx} + u (a ln^2 u + b ln u(x, t - τ(t)))`
whenever `(ψ_1, ψ_2)` solves the variable-delay ODE system `example5ODE a b C₁ C₂`. -/
theorem example5_varDelay {a : ℝ} (ha : 0 < a) (b C₁ C₂ : ℝ) (τ : ℝ → ℝ)
    (ψ : Fin 2 → ℝ → ℝ) (Ωx Ωt : Set ℝ)
    (hODE : SolvesVarDelayODE (example5ODE a b C₁ C₂) τ ψ Ωt) :
    SolvesVarDelayPDE (example5Op a b) τ
      (functionalSeparableAnsatz Real.exp (example5Basis a C₁ C₂) ψ) Ωx Ωt :=
  statement6_invariant (example5_invariant ha b C₁ C₂ Ωx)
    (contDiff_example5Basis a C₁ C₂ 2) (contDiff_example5Basis a C₁ C₂ 0)
    (Real.contDiff_exp.of_le (WithTop.coe_le_coe.mpr le_top)) τ ψ
    (fun x _ t _ ↦ by rw [Real.deriv_exp]; exact Real.exp_ne_zero _) hODE

end Papers.arxiv_2405_20474
