module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranab Sarkar, Pratik Majhi, Madan Mohan
   Panja, Benoy Talukdar, "Inverse variational problem for equations in the Riccati chain",
   arXiv:2406.17529 (v1), https://arxiv.org/abs/2406.17529v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LinearScalar
public import PaperLib.Analysis.ODE.Riccati
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Riccati Differential Operator, Riccati Chain, and Cole–Hopf Linearization

Formalizes the `N`-th order Riccati hierarchy (`ϑ = d/dx + ω(x)`), explicit expansions for
orders `1` and `3`, Cole–Hopf linearization `ω = (log |y|)'` to the `(N + 1)`-th order scalar
linear ODE via `ODE.nthOrderLinearOp`, and nontrivial constant and trigonometric witnesses.

## Main declarations
* `riccatiDiffOp`, `iterRiccatiOp`, `riccatiChainExpr`: operator `ϑ`, iterates `ϑ^N ω`, chain.
* `IsRiccatiChainSolOn`, `IsRiccatiChainSol`: solution predicates on `S ⊆ ℝ` and `ℝ`.
* `riccatiChainExpr_one`, `isRiccatiChainSol_one_iff_isRiccatiSol`, `riccatiChainExpr_three`.
* `iterRiccatiOp_logDeriv_eq`, `iterRiccatiOp_deriv_exp`,
  `isRiccatiChainSolOn_iff_nthOrderLinearOp`, `isRiccatiChainSolOn_iff_isNthOrderLinearSolOn`,
  `isRiccatiChainSol_deriv_exp_iff`: Cole–Hopf linearization.
* `isRiccatiChainSol_const_iff`, `witness_const_neg_one_order_three`,
  `witness_neg_tan_order_one_and_three`: positive and negative solution witnesses.

## Source correspondence (`apstemplate.tex`, `arXiv:2406.17529v1`)
* `\label{psbtrhdrafteq1}`, `\label{psbtrhdrafteq2}`: `riccatiChainExpr`, `riccatiDiffOp`,
  `iterRiccatiOp`.
* `\label{psbtrhdrafteq3}`: `riccatiChainExpr_one`, `isRiccatiChainSol_one_iff_isRiccatiSol`.
* `\label{psbtrhdrafteq4}`, `\label{psbtrhdrafteq5}`: `iterRiccatiOp_logDeriv_eq`,
  `deriv_log_abs_eq_div`, `isRiccatiChainSolOn_iff_nthOrderLinearOp`.
* `\label{psbtrhdrafteq19}`: `riccatiChainExpr_three`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2406_17529

open Filter Set Topology

/-! ### 1. Riccati Differential Operator and Iterates -/

/-- Riccati differential operator `ϑ(f)(x) = f'(x) + ω(x) * f(x)`. -/
noncomputable def riccatiDiffOp (ω f : ℝ → ℝ) (x : ℝ) : ℝ := deriv f x + ω x * f x
theorem riccatiDiffOp_def (ω f : ℝ → ℝ) :
    riccatiDiffOp ω f = fun x ↦ deriv f x + ω x * f x := rfl
@[simp, grind =] theorem riccatiDiffOp_apply (ω f : ℝ → ℝ) (x : ℝ) :
    riccatiDiffOp ω f x = deriv f x + ω x * f x := rfl

/-- Local neighborhood congruence for `riccatiDiffOp`. -/
theorem riccatiDiffOp_congr_nhds {ω₁ ω₂ f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (hω : ω₁ =ᶠ[𝓝 x] ω₂) (hf : f₁ =ᶠ[𝓝 x] f₂) :
    riccatiDiffOp ω₁ f₁ =ᶠ[𝓝 x] riccatiDiffOp ω₂ f₂ := by
  filter_upwards [hf.deriv, hω, hf] with t hdt hωt hft
  simp only [riccatiDiffOp_apply, hdt, hωt, hft]

/-- `N`-th iterate `ϑ^N ω` of the Riccati differential operator applied to `ω`. -/
noncomputable def iterRiccatiOp (N : ℕ) (ω : ℝ → ℝ) : ℝ → ℝ := (riccatiDiffOp ω)^[N] ω
theorem iterRiccatiOp_def (N : ℕ) (ω : ℝ → ℝ) :
    iterRiccatiOp N ω = (riccatiDiffOp ω)^[N] ω := rfl
theorem iterRiccatiOp_apply (N : ℕ) (ω : ℝ → ℝ) (x : ℝ) :
    iterRiccatiOp N ω x = (riccatiDiffOp ω)^[N] ω x := rfl
@[simp, grind =] theorem iterRiccatiOp_zero (ω : ℝ → ℝ) : iterRiccatiOp 0 ω = ω := rfl

/-- Recurrence relation `ϑ^(N + 1) ω = ϑ(ϑ^N ω)`. -/
theorem iterRiccatiOp_succ (N : ℕ) (ω : ℝ → ℝ) :
    iterRiccatiOp (N + 1) ω = riccatiDiffOp ω (iterRiccatiOp N ω) :=
  Function.iterate_succ_apply' (riccatiDiffOp ω) N ω

/-- Pointwise recurrence `ϑ^(N + 1) ω x = (ϑ^N ω)'(x) + ω(x) * ϑ^N ω x`. -/
theorem iterRiccatiOp_succ_apply (N : ℕ) (ω : ℝ → ℝ) (x : ℝ) :
    iterRiccatiOp (N + 1) ω x = deriv (iterRiccatiOp N ω) x + ω x * iterRiccatiOp N ω x := by
  rw [iterRiccatiOp_succ, riccatiDiffOp_apply]

/-- First iterate `ϑ^1 ω = ϑ(ω)`. -/
theorem iterRiccatiOp_one (ω : ℝ → ℝ) : iterRiccatiOp 1 ω = riccatiDiffOp ω ω := rfl

/-- Pointwise first iterate `ϑ^1 ω x = ω'(x) + ω(x) ^ 2`. -/
theorem iterRiccatiOp_one_apply (ω : ℝ → ℝ) (x : ℝ) :
    iterRiccatiOp 1 ω x = deriv ω x + ω x ^ 2 := by
  rw [iterRiccatiOp_one, riccatiDiffOp_apply, sq]

/-- Local neighborhood congruence for `iterRiccatiOp`. -/
theorem iterRiccatiOp_congr_nhds {ω₁ ω₂ : ℝ → ℝ} {x : ℝ} (N : ℕ) (hω : ω₁ =ᶠ[𝓝 x] ω₂) :
    iterRiccatiOp N ω₁ =ᶠ[𝓝 x] iterRiccatiOp N ω₂ := by
  induction N with
  | zero => simpa only [iterRiccatiOp_zero] using hω
  | succ N ih =>
    rw [iterRiccatiOp_succ, iterRiccatiOp_succ]
    exact riccatiDiffOp_congr_nhds hω ih

/-- Pointwise equality of `iterRiccatiOp N` from neighborhood agreement. -/
theorem iterRiccatiOp_congr_nhds_eq {ω₁ ω₂ : ℝ → ℝ} {x : ℝ} (N : ℕ) (hω : ω₁ =ᶠ[𝓝 x] ω₂) :
    iterRiccatiOp N ω₁ x = iterRiccatiOp N ω₂ x :=
  (iterRiccatiOp_congr_nhds N hω).eq_of_nhds

/-- Open-set congruence for `iterRiccatiOp`. -/
theorem iterRiccatiOp_eqOn_of_isOpen {ω₁ ω₂ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hω : Set.EqOn ω₁ ω₂ U) (N : ℕ) :
    Set.EqOn (iterRiccatiOp N ω₁) (iterRiccatiOp N ω₂) U :=
  fun _ hx ↦ iterRiccatiOp_congr_nhds_eq N (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hω)

private lemma contDiffAt_iteratedDeriv {m j : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (m + j : ℕ) f x) : ContDiffAt ℝ m (iteratedDeriv j f) x := by
  induction j generalizing f with
  | zero => simpa only [iteratedDeriv_zero, Nat.add_zero] using hf
  | succ j ih => rw [iteratedDeriv_succ']; exact ih (hf.derivWithin (by norm_cast))

/-- Regularity preservation: `ω` `C^(m + k)` at `x` implies `iterRiccatiOp k ω` is `C^m` at `x`. -/
theorem contDiffAt_iterRiccatiOp {m k : ℕ} {ω : ℝ → ℝ} {x : ℝ}
    (hω : ContDiffAt ℝ (m + k : ℕ) ω x) : ContDiffAt ℝ m (iterRiccatiOp k ω) x := by
  induction k generalizing m with
  | zero => simpa only [iterRiccatiOp_zero, Nat.add_zero] using hω
  | succ k ih =>
    have hih : ContDiffAt ℝ (m + 1 : ℕ) (iterRiccatiOp k ω) x :=
      ih (hω.of_le (by norm_cast; omega))
    have hfn : iterRiccatiOp (k + 1) ω =
        fun t ↦ deriv (iterRiccatiOp k ω) t + ω t * iterRiccatiOp k ω t :=
      funext fun t ↦ iterRiccatiOp_succ_apply k ω t
    rw [hfn]
    exact (hih.derivWithin (by norm_cast)).add
      ((hω.of_le (by norm_cast; omega)).mul (hih.of_le (by norm_cast; omega)))

/-! ### 2. Riccati Chain Expression and Solution Predicates -/

/-- The `N`-th order Riccati chain expression
`ϑ^N ω(x) + ∑ j : Fin N, α_{j + 1}(x) * ϑ^j ω(x) + α_0(x)`. -/
noncomputable def riccatiChainExpr (N : ℕ) (α : Fin (N + 1) → ℝ → ℝ) (ω : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  iterRiccatiOp N ω x + ∑ j : Fin N, α j.succ x * iterRiccatiOp j.1 ω x + α 0 x
theorem riccatiChainExpr_def (N : ℕ) (α : Fin (N + 1) → ℝ → ℝ) (ω : ℝ → ℝ) :
    riccatiChainExpr N α ω =
      fun x ↦ iterRiccatiOp N ω x + ∑ j : Fin N, α j.succ x * iterRiccatiOp j.1 ω x + α 0 x :=
  rfl
@[simp, grind =]
theorem riccatiChainExpr_apply (N : ℕ) (α : Fin (N + 1) → ℝ → ℝ) (ω : ℝ → ℝ) (x : ℝ) :
    riccatiChainExpr N α ω x =
      iterRiccatiOp N ω x + ∑ j : Fin N, α j.succ x * iterRiccatiOp j.1 ω x + α 0 x :=
  rfl

/-- Zeroth-order Riccati chain expression `ω(x) + α_0(x)`. -/
theorem riccatiChainExpr_zero (α : Fin 1 → ℝ → ℝ) (ω : ℝ → ℝ) (x : ℝ) :
    riccatiChainExpr 0 α ω x = ω x + α 0 x := by simp [riccatiChainExpr_apply]

/-- Pointwise congruence for `riccatiChainExpr` when `ω₁` and `ω₂` agree near `x`. -/
theorem riccatiChainExpr_congr_nhds {N : ℕ} (α : Fin (N + 1) → ℝ → ℝ) {ω₁ ω₂ : ℝ → ℝ} {x : ℝ}
    (hω : ω₁ =ᶠ[𝓝 x] ω₂) : riccatiChainExpr N α ω₁ x = riccatiChainExpr N α ω₂ x := by
  simp only [riccatiChainExpr_apply, iterRiccatiOp_congr_nhds_eq N hω]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [iterRiccatiOp_congr_nhds_eq j.1 hω]

/-- A function `ω : ℝ → ℝ` solves the `N`-th order Riccati chain equation with coefficients `α` on
`S ⊆ ℝ` if at every `x ∈ S`, `ω` has the classical regularity needed to evaluate the `N`-th order
operator (for `N ≥ 1`, `ContDiffAt ℝ (N - 1) ω x` and
`DifferentiableAt ℝ (iteratedDeriv (N - 1) ω) x`) and `riccatiChainExpr N α ω x = 0`. -/
def IsRiccatiChainSolOn (N : ℕ) (α : Fin (N + 1) → ℝ → ℝ) (ω : ℝ → ℝ) (S : Set ℝ) : Prop :=
  (∀ x ∈ S, N ≠ 0 → ContDiffAt ℝ (N - 1 : ℕ) ω x ∧
    DifferentiableAt ℝ (iteratedDeriv (N - 1) ω) x) ∧
    ∀ x ∈ S, riccatiChainExpr N α ω x = 0
theorem isRiccatiChainSolOn_def (N : ℕ) (α : Fin (N + 1) → ℝ → ℝ) (ω : ℝ → ℝ) (S : Set ℝ) :
    IsRiccatiChainSolOn N α ω S =
      ((∀ x ∈ S, N ≠ 0 → ContDiffAt ℝ (N - 1 : ℕ) ω x ∧
        DifferentiableAt ℝ (iteratedDeriv (N - 1) ω) x) ∧
        ∀ x ∈ S, riccatiChainExpr N α ω x = 0) :=
  rfl
@[simp, grind =]
theorem isRiccatiChainSolOn_iff {N : ℕ} {α : Fin (N + 1) → ℝ → ℝ} {ω : ℝ → ℝ} {S : Set ℝ} :
    IsRiccatiChainSolOn N α ω S ↔
      (∀ x ∈ S, N ≠ 0 → ContDiffAt ℝ (N - 1 : ℕ) ω x ∧
        DifferentiableAt ℝ (iteratedDeriv (N - 1) ω) x) ∧
        ∀ x ∈ S, riccatiChainExpr N α ω x = 0 :=
  Iff.rfl

/-- A function `ω : ℝ → ℝ` solves the `N`-th order Riccati chain equation globally on `ℝ` if it has
the required regularity on `ℝ` and `riccatiChainExpr N α ω x = 0` for all `x : ℝ`. -/
def IsRiccatiChainSol (N : ℕ) (α : Fin (N + 1) → ℝ → ℝ) (ω : ℝ → ℝ) : Prop :=
  (N ≠ 0 → ContDiff ℝ (N - 1 : ℕ) ω ∧ Differentiable ℝ (iteratedDeriv (N - 1) ω)) ∧
    ∀ x : ℝ, riccatiChainExpr N α ω x = 0
theorem isRiccatiChainSol_def (N : ℕ) (α : Fin (N + 1) → ℝ → ℝ) (ω : ℝ → ℝ) :
    IsRiccatiChainSol N α ω =
      ((N ≠ 0 → ContDiff ℝ (N - 1 : ℕ) ω ∧ Differentiable ℝ (iteratedDeriv (N - 1) ω)) ∧
        ∀ x : ℝ, riccatiChainExpr N α ω x = 0) :=
  rfl
@[simp, grind =]
theorem isRiccatiChainSol_iff {N : ℕ} {α : Fin (N + 1) → ℝ → ℝ} {ω : ℝ → ℝ} :
    IsRiccatiChainSol N α ω ↔
      (N ≠ 0 → ContDiff ℝ (N - 1 : ℕ) ω ∧ Differentiable ℝ (iteratedDeriv (N - 1) ω)) ∧
        ∀ x : ℝ, riccatiChainExpr N α ω x = 0 :=
  Iff.rfl

/-- Subset monotonicity for `IsRiccatiChainSolOn`. -/
theorem IsRiccatiChainSolOn.mono {N : ℕ} {α : Fin (N + 1) → ℝ → ℝ} {ω : ℝ → ℝ} {S T : Set ℝ}
    (h : IsRiccatiChainSolOn N α ω T) (hST : S ⊆ T) : IsRiccatiChainSolOn N α ω S :=
  ⟨fun x hx hN ↦ h.1 x (hST hx) hN, fun x hx ↦ h.2 x (hST hx)⟩

/-- Restricting a global Riccati chain solution to a subset `S ⊆ ℝ`. -/
theorem IsRiccatiChainSol.on {N : ℕ} {α : Fin (N + 1) → ℝ → ℝ} {ω : ℝ → ℝ}
    (h : IsRiccatiChainSol N α ω) (S : Set ℝ) : IsRiccatiChainSolOn N α ω S :=
  ⟨fun x _ hN ↦ ⟨(h.1 hN).1.contDiffAt, (h.1 hN).2 x⟩, fun x _ ↦ h.2 x⟩

/-- Global Riccati chain solutions coincide with solutions on `Set.univ`. -/
theorem isRiccatiChainSolOn_univ {N : ℕ} {α : Fin (N + 1) → ℝ → ℝ} {ω : ℝ → ℝ} :
    IsRiccatiChainSolOn N α ω Set.univ ↔ IsRiccatiChainSol N α ω := by
  simp only [isRiccatiChainSolOn_iff, isRiccatiChainSol_iff, Set.mem_univ, forall_true_left,
    contDiff_iff_contDiffAt]
  exact ⟨fun ⟨hreg, heq⟩ ↦ ⟨fun hN ↦ ⟨fun x ↦ (hreg x hN).1, fun x ↦ (hreg x hN).2⟩, heq⟩,
    fun ⟨hreg, heq⟩ ↦ ⟨fun x hN ↦ ⟨(hreg hN).1 x, (hreg hN).2 x⟩, heq⟩⟩

/-! ### 3. Explicit Formulas for `N = 1` and `N = 3` -/

/-- First-order Riccati chain expression `ω'(x) + ω(x)^2 + α_1(x) * ω(x) + α_0(x)`. -/
theorem riccatiChainExpr_one (α : Fin 2 → ℝ → ℝ) (ω : ℝ → ℝ) (x : ℝ) :
    riccatiChainExpr 1 α ω x = deriv ω x + ω x ^ 2 + α 1 x * ω x + α 0 x := by
  simp only [riccatiChainExpr_apply, Fin.sum_univ_one, Fin.val_zero, Fin.succ_zero_eq_one,
    iterRiccatiOp_zero, iterRiccatiOp_one_apply]

/-- Global equivalence between the first-order Riccati chain equation and `ODE.IsRiccatiSol`. -/
theorem isRiccatiChainSol_one_iff_isRiccatiSol (α : Fin 2 → ℝ → ℝ) (ω : ℝ → ℝ) :
    IsRiccatiChainSol 1 α ω ↔
      ODE.IsRiccatiSol (fun x ↦ -α 0 x) (fun x ↦ -α 1 x) (fun _ ↦ -1) ω := by
  rw [isRiccatiChainSol_iff, ODE.isRiccatiSol_iff]
  constructor
  · rintro ⟨hreg, heq⟩ x
    have hdiff : Differentiable ℝ ω := by
      simpa only [Nat.sub_self, iteratedDeriv_zero] using (hreg one_ne_zero).2
    refine (hdiff x).hasDerivAt.congr_deriv ?_
    have hx := heq x; rw [riccatiChainExpr_one] at hx; linarith
  · intro h
    have hdiff : Differentiable ℝ ω := fun x ↦ (h x).differentiableAt
    refine ⟨fun _ ↦ ⟨contDiff_zero.mpr hdiff.continuous, by simpa using hdiff⟩, fun x ↦ ?_⟩
    rw [riccatiChainExpr_one, (h x).deriv]; ring

/-- Open-set equivalence between the first-order Riccati chain equation and `ODE.IsRiccatiSolOn`. -/
theorem isRiccatiChainSolOn_one_iff_isRiccatiSolOn (α : Fin 2 → ℝ → ℝ) {ω : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) :
    IsRiccatiChainSolOn 1 α ω U ↔
      ODE.IsRiccatiSolOn (fun x ↦ -α 0 x) (fun x ↦ -α 1 x) (fun _ ↦ -1) ω U := by
  rw [isRiccatiChainSolOn_iff, ODE.isRiccatiSolOn_iff]
  constructor
  · rintro ⟨hreg, heq⟩ x hx
    have hdiff : DifferentiableAt ℝ ω x := by
      simpa only [Nat.sub_self, iteratedDeriv_zero] using (hreg x hx one_ne_zero).2
    refine hdiff.hasDerivAt.hasDerivWithinAt.congr_deriv ?_
    have hxeq := heq x hx; rw [riccatiChainExpr_one] at hxeq; linarith
  · intro h
    refine ⟨fun x hx _ ↦ ⟨contDiffAt_zero.mpr ⟨U, hU.mem_nhds hx, fun t ht ↦
      (h t ht).continuousWithinAt⟩, ?_⟩, fun x hx ↦ ?_⟩
    · simpa only [Nat.sub_self, iteratedDeriv_zero] using
        ((h x hx).hasDerivAt (hU.mem_nhds hx)).differentiableAt
    · rw [riccatiChainExpr_one, ((h x hx).hasDerivAt (hU.mem_nhds hx)).deriv]; ring

/-- Explicit expansion of `iterRiccatiOp 2 ω x` when `ω` is `C^2` at `x`. -/
theorem iterRiccatiOp_two_eq {ω : ℝ → ℝ} {x : ℝ} (hω : ContDiffAt ℝ 2 ω x) :
    iterRiccatiOp 2 ω x = iteratedDeriv 2 ω x + 3 * ω x * deriv ω x + ω x ^ 3 := by
  have hd0 : DifferentiableAt ℝ ω x := hω.differentiableAt (by simp)
  have hd1 : DifferentiableAt ℝ (deriv ω) x :=
    (hω.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : HasDerivAt (iterRiccatiOp 1 ω)
      (deriv (deriv ω) x + (deriv ω x * ω x + ω x * deriv ω x)) x := by
    rw [show iterRiccatiOp 1 ω = fun t ↦ deriv ω t + ω t * ω t from
      funext fun t ↦ by rw [iterRiccatiOp_one, riccatiDiffOp_apply]]
    exact hd1.hasDerivAt.add (hd0.hasDerivAt.mul hd0.hasDerivAt)
  rw [iterRiccatiOp_succ_apply, h1.deriv, iterRiccatiOp_one_apply,
    iteratedDeriv_succ, iteratedDeriv_one]; ring

/-- Explicit expansion of `iterRiccatiOp 3 ω x` from `C^2` local smoothness and differentiability
of `iteratedDeriv 2 ω` at `x`. -/
theorem iterRiccatiOp_three_eq_of_iteratedDeriv {ω : ℝ → ℝ} {x : ℝ}
    (hω₂ : ContDiffAt ℝ 2 ω x) (hω₃ : DifferentiableAt ℝ (iteratedDeriv 2 ω) x) :
    iterRiccatiOp 3 ω x =
      iteratedDeriv 3 ω x + 4 * ω x * iteratedDeriv 2 ω x +
        3 * deriv ω x ^ 2 + 6 * ω x ^ 2 * deriv ω x + ω x ^ 4 := by
  have hnhds : iterRiccatiOp 2 ω =ᶠ[𝓝 x]
      fun t ↦ iteratedDeriv 2 ω t + 3 * ω t * deriv ω t + ω t ^ 3 :=
    (hω₂.eventually (by simp)).mono fun _ ht ↦ iterRiccatiOp_two_eq ht
  have hd0 : DifferentiableAt ℝ ω x := hω₂.differentiableAt (by simp)
  have hd1 : DifferentiableAt ℝ (deriv ω) x :=
    (hω₂.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hterm : HasDerivAt (fun t ↦ iteratedDeriv 2 ω t + 3 * ω t * deriv ω t + ω t ^ 3)
      (deriv (iteratedDeriv 2 ω) x + ((3 * deriv ω x) * deriv ω x + 3 * ω x * deriv (deriv ω) x) +
        (3 : ℕ) * ω x ^ 2 * deriv ω x) x :=
    (hω₃.hasDerivAt.add ((hd0.hasDerivAt.const_mul 3).mul hd1.hasDerivAt)).add
      ((hasDerivAt_pow 3 (ω x)).comp x hd0.hasDerivAt)
  rw [iterRiccatiOp_succ_apply, hnhds.deriv_eq, hterm.deriv, hnhds.eq_of_nhds,
    show iteratedDeriv 3 ω x = deriv (iteratedDeriv 2 ω) x from
      congrFun (iteratedDeriv_succ (n := 2) (f := ω)) x,
    show iteratedDeriv 2 ω x = deriv (deriv ω) x from by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  norm_num; ring

/-- Third-order Riccati chain expression from `C^2` local smoothness and differentiability of
`iteratedDeriv 2 ω` at `x`. -/
theorem riccatiChainExpr_three_of_iteratedDeriv (α : Fin 4 → ℝ → ℝ) {ω : ℝ → ℝ} {x : ℝ}
    (hω₂ : ContDiffAt ℝ 2 ω x) (hω₃ : DifferentiableAt ℝ (iteratedDeriv 2 ω) x) :
    riccatiChainExpr 3 α ω x =
      iteratedDeriv 3 ω x + (α 3 x + 4 * ω x) * iteratedDeriv 2 ω x +
        3 * deriv ω x ^ 2 + (6 * ω x ^ 2 + 3 * α 3 x * ω x + α 2 x) * deriv ω x +
        ω x ^ 4 + α 3 x * ω x ^ 3 + α 2 x * ω x ^ 2 + α 1 x * ω x + α 0 x := by
  simp only [riccatiChainExpr_apply, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [iterRiccatiOp_three_eq_of_iteratedDeriv hω₂ hω₃, iterRiccatiOp_two_eq hω₂,
    iterRiccatiOp_one_apply, iterRiccatiOp_zero]
  change _ + (_ + _ + α 3 x * _) + _ = _; ring

/-- Third-order Riccati chain expression when `ω` is `C^3` at `x`. -/
theorem riccatiChainExpr_three (α : Fin 4 → ℝ → ℝ) {ω : ℝ → ℝ} {x : ℝ}
    (hω : ContDiffAt ℝ 3 ω x) :
    riccatiChainExpr 3 α ω x =
      iteratedDeriv 3 ω x + (α 3 x + 4 * ω x) * iteratedDeriv 2 ω x +
        3 * deriv ω x ^ 2 + (6 * ω x ^ 2 + 3 * α 3 x * ω x + α 2 x) * deriv ω x +
        ω x ^ 4 + α 3 x * ω x ^ 3 + α 2 x * ω x ^ 2 + α 1 x * ω x + α 0 x :=
  riccatiChainExpr_three_of_iteratedDeriv α (hω.of_le (by norm_num)) <| by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hω.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by simp)

/-! ### 4. Cole–Hopf Linearization -/

/-- Core Cole–Hopf identity: if `y` is `C^(k + 1)` at `x` with `y x ≠ 0` and `ω` agrees with
`y' / y` near `x`, then `ϑ^k ω x = y^(k + 1)(x) / y(x)`. -/
theorem iterRiccatiOp_logDeriv_eq {k : ℕ} {y ω : ℝ → ℝ} {x : ℝ}
    (hy : ContDiffAt ℝ (k + 1 : ℕ) y x) (hy0 : y x ≠ 0)
    (hω : ω =ᶠ[𝓝 x] fun t ↦ deriv y t / y t) :
    iterRiccatiOp k ω x = iteratedDeriv (k + 1) y x / y x := by
  induction k generalizing x with
  | zero => simpa only [iterRiccatiOp_zero, Nat.zero_add, iteratedDeriv_one] using hω.eq_of_nhds
  | succ k ih =>
    have hev : iterRiccatiOp k ω =ᶠ[𝓝 x] fun t ↦ iteratedDeriv (k + 1) y t / y t := by
      filter_upwards [hy.eventually (by simp), hy.continuousAt.eventually_ne hy0,
        hω.eventually_nhds] with t hyt hy0t hωt
      exact ih (hyt.of_le (by norm_cast; omega)) hy0t hωt
    have hd_num : DifferentiableAt ℝ (iteratedDeriv (k + 1) y) x :=
      (contDiffAt_iteratedDeriv (m := 1) (j := k + 1)
        (by simpa only [Nat.add_comm 1 (k + 1)] using hy)).differentiableAt (by simp)
    have hquot : HasDerivAt (fun t ↦ iteratedDeriv (k + 1) y t / y t)
        ((deriv (iteratedDeriv (k + 1) y) x * y x - iteratedDeriv (k + 1) y x * deriv y x) /
          y x ^ 2) x :=
      hd_num.hasDerivAt.fun_div (hy.differentiableAt (by simp)).hasDerivAt hy0
    rw [iterRiccatiOp_succ_apply, hev.deriv_eq, hquot.deriv, hev.eq_of_nhds, hω.eq_of_nhds,
      ← iteratedDeriv_succ]
    field_simp [hy0]; ring

/-- Logarithmic derivative identity `d/dt (log |y t|) = y'(t) / y(t)` when `y` is differentiable
and nonvanishing at `t`. -/
theorem deriv_log_abs_eq_div {y : ℝ → ℝ} {t : ℝ} (hy : DifferentiableAt ℝ y t) (hy0 : y t ≠ 0) :
    deriv (fun s ↦ Real.log |y s|) t = deriv y t / y t := by
  simp_rw [Real.log_abs]; exact deriv.log hy hy0

/-- Exponential Cole–Hopf identity: for `a ≠ 0` and `W` locally `C^(k + 1)` at `x`,
`ϑ^k (W') x = (d^(k + 1)/dx^(k + 1) (a * exp(W(x)))) / (a * exp(W(x)))`. -/
theorem iterRiccatiOp_deriv_exp {k : ℕ} {a : ℝ} (ha : a ≠ 0) {W : ℝ → ℝ} {x : ℝ}
    (hW : ContDiffAt ℝ (k + 1 : ℕ) W x) :
    iterRiccatiOp k (deriv W) x =
      iteratedDeriv (k + 1) (fun t ↦ a * Real.exp (W t)) x / (a * Real.exp (W x)) := by
  have hy : ContDiffAt ℝ (k + 1 : ℕ) (fun t ↦ a * Real.exp (W t)) x := contDiffAt_const.mul hW.exp
  have hy0 : a * Real.exp (W x) ≠ 0 := mul_ne_zero ha (Real.exp_ne_zero _)
  have hω : deriv W =ᶠ[𝓝 x]
      fun t ↦ deriv (fun s ↦ a * Real.exp (W s)) t / (a * Real.exp (W t)) := by
    filter_upwards [hW.eventually (by simp)] with t ht
    have hderiv : HasDerivAt (fun s ↦ a * Real.exp (W s))
        (a * (Real.exp (W t) * deriv W t)) t :=
      (ht.differentiableAt (by simp)).hasDerivAt.exp.const_mul a
    rw [hderiv.deriv]
    have hexp : a * Real.exp (W t) ≠ 0 := mul_ne_zero ha (Real.exp_ne_zero _)
    field_simp [hexp]
  exact iterRiccatiOp_logDeriv_eq hy hy0 hω

/-- Monic `(N + 1)`-th order linear differential operator expansion for `Fin.snoc α (fun _ ↦ 1)`. -/
theorem nthOrderLinearOp_snoc_one (N : ℕ) (α : Fin (N + 1) → ℝ → ℝ) (y : ℝ → ℝ) (x : ℝ) :
    ODE.nthOrderLinearOp (N + 1) (Fin.snoc α (fun _ ↦ 1)) y x =
      iteratedDeriv (N + 1) y x + ∑ j : Fin (N + 1), α j x * iteratedDeriv (j : ℕ) y x := by
  rw [ODE.nthOrderLinearOp_apply, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last, one_mul]; ring

/-- Decomposition of `ODE.nthOrderLinearOp (N + 1) (Fin.snoc α (fun _ ↦ 1)) y x / y x` into
normalized derivatives of `y`. -/
theorem nthOrderLinearOp_snoc_one_div (N : ℕ) (α : Fin (N + 1) → ℝ → ℝ) (y : ℝ → ℝ)
    {x : ℝ} (hy0 : y x ≠ 0) :
    ODE.nthOrderLinearOp (N + 1) (Fin.snoc α (fun _ ↦ 1)) y x / y x =
      iteratedDeriv (N + 1) y x / y x +
        ∑ j : Fin N, α j.succ x * (iteratedDeriv (j.1 + 1) y x / y x) + α 0 x := by
  rw [nthOrderLinearOp_snoc_one, Fin.sum_univ_succ]
  simp only [Fin.val_zero, iteratedDeriv_zero, Fin.val_succ, add_div, Finset.sum_div]
  rw [mul_div_cancel_right₀ _ hy0,
    Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ mul_div_assoc (α j.succ x) _ (y x)]
  ring

/-- Local Cole–Hopf operator identity near `x`: when `y` is `C^(N + 1)` at `x` with `y x ≠ 0` and
`ω =ᶠ[𝓝 x] deriv y / y`, `riccatiChainExpr N α ω x` equals `L_{N + 1}(y)(x) / y(x)`. -/
theorem riccatiChainExpr_eq_nthOrderLinearOp_div_nhds {N : ℕ} (α : Fin (N + 1) → ℝ → ℝ)
    {y ω : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ (N + 1 : ℕ) y x) (hy0 : y x ≠ 0)
    (hω : ω =ᶠ[𝓝 x] fun t ↦ deriv y t / y t) :
    riccatiChainExpr N α ω x =
      ODE.nthOrderLinearOp (N + 1) (Fin.snoc α (fun _ ↦ 1)) y x / y x := by
  rw [nthOrderLinearOp_snoc_one_div N α y hy0, riccatiChainExpr_apply,
    iterRiccatiOp_logDeriv_eq hy hy0 hω]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iterRiccatiOp_logDeriv_eq (hy.of_le (by norm_cast; omega)) hy0 hω]

/-- Open-set Cole–Hopf identity: on an open set `U` where `y` is `C^(N + 1)` and nonvanishing and
`ω = deriv y / y` on `U`, `riccatiChainExpr N α ω x = L_{N + 1}(y)(x) / y(x)` for all `x ∈ U`. -/
theorem riccatiChainExpr_eq_nthOrderLinearOp_div {N : ℕ} (α : Fin (N + 1) → ℝ → ℝ)
    {y ω : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hy : ∀ t ∈ U, ContDiffAt ℝ (N + 1 : ℕ) y t ∧ y t ≠ 0)
    (hω : Set.EqOn ω (fun t ↦ deriv y t / y t) U) {x : ℝ} (hx : x ∈ U) :
    riccatiChainExpr N α ω x =
      ODE.nthOrderLinearOp (N + 1) (Fin.snoc α (fun _ ↦ 1)) y x / y x :=
  riccatiChainExpr_eq_nthOrderLinearOp_div_nhds α (hy x hx).1 (hy x hx).2
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hω)

private lemma reg_of_contDiffAt {N : ℕ} {ω : ℝ → ℝ} {x : ℝ} (hω : ContDiffAt ℝ N ω x)
    (hN : N ≠ 0) :
    ContDiffAt ℝ (N - 1 : ℕ) ω x ∧ DifferentiableAt ℝ (iteratedDeriv (N - 1) ω) x := by
  have h1 : ContDiffAt ℝ 1 (iteratedDeriv (N - 1) ω) x :=
    contDiffAt_iteratedDeriv (m := 1) (j := N - 1)
      (by simpa only [Nat.add_sub_cancel' (Nat.pos_of_ne_zero hN)] using hω)
  exact ⟨hω.of_le (by norm_cast; omega), h1.differentiableAt (by simp)⟩

/-- **Cole–Hopf Linearization Equivalence**: on an open set `U` where `y` is `C^(N + 1)` and
nonvanishing and `ω = deriv y / y` on `U`, `ω` solves the `N`-th order Riccati chain on `U` iff
`ODE.nthOrderLinearOp (N + 1) (Fin.snoc α (fun _ ↦ 1)) y x = 0` for all `x ∈ U`. -/
theorem isRiccatiChainSolOn_iff_nthOrderLinearOp {N : ℕ} (α : Fin (N + 1) → ℝ → ℝ)
    {y ω : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hy : ∀ t ∈ U, ContDiffAt ℝ (N + 1 : ℕ) y t ∧ y t ≠ 0)
    (hω : Set.EqOn ω (fun t ↦ deriv y t / y t) U) :
    IsRiccatiChainSolOn N α ω U ↔
      ∀ x ∈ U, ODE.nthOrderLinearOp (N + 1) (Fin.snoc α (fun _ ↦ 1)) y x = 0 := by
  rw [isRiccatiChainSolOn_iff]
  have hreg : ∀ x ∈ U, N ≠ 0 → ContDiffAt ℝ (N - 1 : ℕ) ω x ∧
      DifferentiableAt ℝ (iteratedDeriv (N - 1) ω) x := fun x hx hN ↦ reg_of_contDiffAt
    ((((hy x hx).1.derivWithin (by norm_cast)).div ((hy x hx).1.of_le (by norm_cast; omega))
      (hy x hx).2).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hω)) hN
  constructor
  · rintro ⟨_, heq⟩ x hx
    have hdiv := riccatiChainExpr_eq_nthOrderLinearOp_div α hU hy hω hx
    rw [heq x hx] at hdiv
    exact div_eq_zero_iff.mp hdiv.symm |>.resolve_right (hy x hx).2
  · intro heq
    refine ⟨hreg, fun x hx ↦ ?_⟩
    rw [riccatiChainExpr_eq_nthOrderLinearOp_div α hU hy hω hx, heq x hx, zero_div]

/-- **Cole–Hopf equivalence with `ODE.IsNthOrderLinearSolOn`**: on open `U`, `ω` solves the
`N`-th order Riccati chain on `U` iff `y` solves `ODE.nthOrderLinearOp (N + 1) (snoc α 1)`
homogeneously on `U`. -/
theorem isRiccatiChainSolOn_iff_isNthOrderLinearSolOn {N : ℕ} (α : Fin (N + 1) → ℝ → ℝ)
    {y ω : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hy : ∀ t ∈ U, ContDiffAt ℝ (N + 1 : ℕ) y t ∧ y t ≠ 0)
    (hω : Set.EqOn ω (fun t ↦ deriv y t / y t) U) :
    IsRiccatiChainSolOn N α ω U ↔
      ODE.IsNthOrderLinearSolOn (N + 1) (Fin.snoc α (fun _ ↦ 1)) 0 U y := by
  rw [isRiccatiChainSolOn_iff_nthOrderLinearOp α hU hy hω, ODE.isNthOrderLinearSolOn_iff]
  exact ⟨fun h ↦ ⟨fun t ht ↦ (hy t ht).1, h⟩, fun h ↦ h.2⟩

/-- Pointwise exponential Cole–Hopf identity for `y(t) = a * exp(W(t))` (`a ≠ 0`). -/
theorem riccatiChainExpr_deriv_exp_eq {N : ℕ} (α : Fin (N + 1) → ℝ → ℝ) {a : ℝ} (ha : a ≠ 0)
    {W : ℝ → ℝ} {x : ℝ} (hW : ContDiffAt ℝ (N + 1 : ℕ) W x) :
    riccatiChainExpr N α (deriv W) x =
      ODE.nthOrderLinearOp (N + 1) (Fin.snoc α (fun _ ↦ 1))
        (fun t ↦ a * Real.exp (W t)) x / (a * Real.exp (W x)) := by
  have hy0 : a * Real.exp (W x) ≠ 0 := mul_ne_zero ha (Real.exp_ne_zero _)
  rw [nthOrderLinearOp_snoc_one_div N α (fun t ↦ a * Real.exp (W t)) hy0,
    riccatiChainExpr_apply, iterRiccatiOp_deriv_exp ha hW]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦
    by rw [iterRiccatiOp_deriv_exp ha (hW.of_le (by norm_cast; omega))]

/-- Subset equivalence for the exponential Cole–Hopf transformation `y = a * exp ∘ W`. -/
theorem isRiccatiChainSolOn_deriv_exp_iff {N : ℕ} (α : Fin (N + 1) → ℝ → ℝ) {a : ℝ}
    (ha : a ≠ 0) {W : ℝ → ℝ} {S : Set ℝ} (hW : ∀ t ∈ S, ContDiffAt ℝ (N + 1 : ℕ) W t) :
    IsRiccatiChainSolOn N α (deriv W) S ↔
      ∀ x ∈ S, ODE.nthOrderLinearOp (N + 1) (Fin.snoc α (fun _ ↦ 1))
        (fun t ↦ a * Real.exp (W t)) x = 0 := by
  rw [isRiccatiChainSolOn_iff]
  have hreg : ∀ x ∈ S, N ≠ 0 → ContDiffAt ℝ (N - 1 : ℕ) (deriv W) x ∧
      DifferentiableAt ℝ (iteratedDeriv (N - 1) (deriv W)) x :=
    fun x hx hN ↦ reg_of_contDiffAt ((hW x hx).derivWithin (by norm_cast)) hN
  constructor
  · rintro ⟨_, heq⟩ x hx
    have hdiv := riccatiChainExpr_deriv_exp_eq α ha (hW x hx)
    rw [heq x hx] at hdiv
    exact (div_eq_zero_iff.mp hdiv.symm).resolve_right (mul_ne_zero ha (Real.exp_ne_zero _))
  · intro heq
    refine ⟨hreg, fun x hx ↦ ?_⟩
    rw [riccatiChainExpr_deriv_exp_eq α ha (hW x hx), heq x hx, zero_div]

/-- Global equivalence for `y = a * exp ∘ W` (`a ≠ 0`, `ContDiff ℝ (N + 1) W`) with
`ODE.IsNthOrderLinearSol`. -/
theorem isRiccatiChainSol_deriv_exp_iff {N : ℕ} (α : Fin (N + 1) → ℝ → ℝ) {a : ℝ}
    (ha : a ≠ 0) {W : ℝ → ℝ} (hW : ContDiff ℝ (N + 1 : ℕ) W) :
    IsRiccatiChainSol N α (deriv W) ↔
      ODE.IsNthOrderLinearSol (N + 1) (Fin.snoc α (fun _ ↦ 1)) 0
        (fun t ↦ a * Real.exp (W t)) := by
  rw [← isRiccatiChainSolOn_univ, ODE.isNthOrderLinearSol_iff,
    isRiccatiChainSolOn_deriv_exp_iff α ha fun t _ ↦ hW.contDiffAt]
  exact ⟨fun h ↦ ⟨contDiff_const.mul hW.exp, fun t ↦ h t (Set.mem_univ t)⟩, fun h t _ ↦ h.2 t⟩

/-! ### 5. Non-Vacuity Witnesses -/

/-- Every iterate `ϑ^k` on a constant function `c` evaluates to `c ^ (k + 1)`. -/
@[simp] theorem iterRiccatiOp_const (k : ℕ) (c x : ℝ) :
    iterRiccatiOp k (fun _ ↦ c) x = c ^ (k + 1) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iterRiccatiOp_succ_apply, show iterRiccatiOp k (fun _ ↦ c) = fun _ ↦ c ^ (k + 1) from
      funext ih, deriv_const']; simp [pow_succ']

/-- Evaluation of `riccatiChainExpr N α` on a constant function `c`. -/
theorem riccatiChainExpr_const (N : ℕ) (α : Fin (N + 1) → ℝ → ℝ) (c x : ℝ) :
    riccatiChainExpr N α (fun _ ↦ c) x =
      c ^ (N + 1) + ∑ j : Fin (N + 1), α j x * c ^ (j : ℕ) := by
  rw [riccatiChainExpr_apply, iterRiccatiOp_const, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, iterRiccatiOp_const]; ring

/-- Global characterization of constant solutions `ω ≡ c` of the `N`-th order Riccati chain. -/
theorem isRiccatiChainSol_const_iff (N : ℕ) (α : Fin (N + 1) → ℝ → ℝ) (c : ℝ) :
    IsRiccatiChainSol N α (fun _ ↦ c) ↔
      ∀ x : ℝ, c ^ (N + 1) + ∑ j : Fin (N + 1), α j x * c ^ (j : ℕ) = 0 := by
  rw [isRiccatiChainSol_iff]
  have hreg : N ≠ 0 → ContDiff ℝ (N - 1 : ℕ) (fun _ : ℝ ↦ c) ∧
      Differentiable ℝ (iteratedDeriv (N - 1) (fun _ : ℝ ↦ c)) := fun _ ↦
    ⟨contDiff_const, fun _ ↦ by
      rw [show iteratedDeriv (N - 1) (fun _ : ℝ ↦ c) = fun _ ↦ if N - 1 = 0 then c else 0 from
        funext fun _ ↦ iteratedDeriv_const]
      exact differentiableAt_const _⟩
  simp only [riccatiChainExpr_const]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hreg, h⟩⟩

/-- Constant positive and negative witnesses for the third-order Riccati chain associated with
`y^(4) - y = 0`: `ω ≡ -1` (from `y = exp(-x)`) is a solution while `ω ≡ 0` is not. -/
theorem witness_const_neg_one_order_three :
    let α : Fin 4 → ℝ → ℝ := ![fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0]
    IsRiccatiChainSol 3 α (fun _ ↦ -1) ∧ ¬ IsRiccatiChainSol 3 α 0 := by
  intro α
  refine ⟨(isRiccatiChainSol_const_iff 3 α (-1)).mpr fun _ ↦ ?_, fun h ↦ ?_⟩
  · simp [α, Fin.sum_univ_four]; norm_num
  · have h0 := h.2 0; change riccatiChainExpr 3 α (fun _ ↦ 0) 0 = 0 at h0
    rw [riccatiChainExpr_const] at h0; simp [α, Fin.sum_univ_four] at h0

/-- Non-constant trigonometric witnesses via `y(x) = Real.cos x` on `(-π / 2, π / 2)` (so
`ω(x) = -Real.tan x`): `ω` solves the first-order equation `ω' + ω^2 + 1 = 0` (`y'' + y = 0`) and
the third-order equations associated with `y^(4) - y = 0` and `y^(4) + 5 y'' + 4 y = 0`, whereas
`0` does not solve the `y^(4) - y = 0` Riccati chain on `(-π / 2, π / 2)`. -/
theorem witness_neg_tan_order_one_and_three :
    let U : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    let ω : ℝ → ℝ := fun x ↦ -Real.tan x
    IsRiccatiChainSolOn 1 ![fun _ ↦ 1, fun _ ↦ 0] ω U ∧
      IsRiccatiChainSolOn 3 ![fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0] ω U ∧
      IsRiccatiChainSolOn 3 ![fun _ ↦ 4, fun _ ↦ 0, fun _ ↦ 5, fun _ ↦ 0] ω U ∧
      ¬ IsRiccatiChainSolOn 3 ![fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0] 0 U := by
  intro U ω
  have hcos_ne : ∀ t ∈ U, Real.cos t ≠ 0 := fun t ht ↦ (Real.cos_pos_of_mem_Ioo ht).ne'
  have hEq : Set.EqOn ω (fun t ↦ deriv Real.cos t / Real.cos t) U := fun t _ ↦ by
    simp [ω, Real.tan_eq_sin_div_cos, neg_div]
  have hy {n : ℕ} : ∀ t ∈ U, ContDiffAt ℝ (n + 1 : ℕ) Real.cos t ∧ Real.cos t ≠ 0 :=
    fun t ht ↦ ⟨Real.contDiff_cos.contDiffAt, hcos_ne t ht⟩
  have h2 x : iteratedDeriv 2 Real.cos x = -Real.cos x := by simp [Real.iteratedDeriv_even_cos 1]
  have h4 x : iteratedDeriv 4 Real.cos x = Real.cos x := by simp [Real.iteratedDeriv_even_cos 2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isRiccatiChainSolOn_iff_nthOrderLinearOp _ isOpen_Ioo hy hEq]
    intro x _; rw [nthOrderLinearOp_snoc_one, Fin.sum_univ_two]; simp [h2]
  · rw [isRiccatiChainSolOn_iff_nthOrderLinearOp _ isOpen_Ioo hy hEq]
    intro x _; rw [nthOrderLinearOp_snoc_one, Fin.sum_univ_four]; simp [h4]
  · rw [isRiccatiChainSolOn_iff_nthOrderLinearOp _ isOpen_Ioo hy hEq]
    intro x _; rw [nthOrderLinearOp_snoc_one, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Matrix.cons_val_zero, iteratedDeriv_zero, Fin.val_one,
      Matrix.cons_val_one, iteratedDeriv_one, Fin.val_two, Matrix.cons_val_two, Matrix.cons_val,
      h2, h4]; norm_num; ring
  · intro h
    have h0 := h.2 0 ⟨neg_lt_zero.mpr (half_pos Real.pi_pos), half_pos Real.pi_pos⟩
    change riccatiChainExpr 3 _ (fun _ ↦ 0) 0 = 0 at h0
    rw [riccatiChainExpr_const] at h0; simp [Fin.sum_univ_four] at h0

end Papers.arxiv_2406_17529

end
