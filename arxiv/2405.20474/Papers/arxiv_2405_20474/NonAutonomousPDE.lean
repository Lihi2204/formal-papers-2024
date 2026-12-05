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
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Structural Analogy for Non-Autonomous Nonlinear PDEs

Formalization of Section 3 of `arXiv:2405.20474v1`: constructing exact generalized and functional
separable solutions of non-autonomous evolution PDEs `u_t = F(x, u, ..., u_x^{(n)}; a(t))` from
solutions of simpler autonomous evolution PDEs `u_t = F(x, u, ..., u_x^{(n)}; a)`.

## Main declarations

- `Papers.arxiv_2405_20474.invariantSpatialSubspace_of_autonomous_reduction`: Picard–Lindelöf
  bridge deducing invariant-subspace relation `\eqref{eqg:118}` from autonomous ODE reductions.
- `Papers.arxiv_2405_20474.statement2_invariant`, `Papers.arxiv_2405_20474.statement2`,
  `Papers.arxiv_2405_20474.statement2a`, `Papers.arxiv_2405_20474.statement1`, and
  `Papers.arxiv_2405_20474.statement2_remark1`: Statements 1, 2, 2a (`\eqref{bla1*}`–
  `\eqref{bla6*}`) and Remark 1 for generalized and polynomial separable solutions.
- `Papers.arxiv_2405_20474.statement4_invariant`, `Papers.arxiv_2405_20474.statement4`,
  `Papers.arxiv_2405_20474.statement4a`, and `Papers.arxiv_2405_20474.statement3`: Statements
  3, 4, and 4a (`\eqref{bla7*}`–`\eqref{bla8*}`) for functional separable solutions.
- `Papers.arxiv_2405_20474.example1_autonomous`,
  `Papers.arxiv_2405_20474.example1_nonautonomous`,
  `Papers.arxiv_2405_20474.example2_autonomous`,
  `Papers.arxiv_2405_20474.example2_nonautonomous`,
  `Papers.arxiv_2405_20474.example2_time_dependent_b_counterexample`,
  `Papers.arxiv_2405_20474.example3_autonomous`, and
  `Papers.arxiv_2405_20474.example3_nonautonomous`: Examples 1–3 (`\eqref{xeq12:01}`–
  `\eqref{xeq12:12}`) and the non-constant `b(t)` counterexample in Example 2.

## Source correspondence

- `main.tex` (`arXiv:2405.20474v1`), Section 3 (lines 259–514).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_20474

/-! ### Invariant-subspace bridge and Statement 2 -/

/-- If `f` is `C¹` in its state argument, `φ` are `Cⁿ`, and every local autonomous ODE solution
`ψ` on `(-ε, ε)` yields a generalized separable solution of the autonomous PDE for every constant
parameter vector `a`, then `span {φ_1, ..., φ_m}` is invariant under `F[·](·; a)` with expansion
coefficients `f` (`\eqref{eqg:118}`). -/
theorem invariantSpatialSubspace_of_autonomous_reduction {m n p : ℕ}
    {F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ}
    {φ : Fin m → ℝ → ℝ} {f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ)} {Ωx : Set ℝ}
    (hf : ∀ (c : Fin m → ℝ) (a : Fin p → ℝ), ContDiffAt ℝ 1 (fun y ↦ f y a) c)
    (hφ : ∀ k : Fin m, ContDiff ℝ n (φ k))
    (hred : ∀ (a : Fin p → ℝ) (ε : ℝ), 0 < ε → ∀ ψ : Fin m → ℝ → ℝ,
      SolvesAutonomousODE f a ψ (Set.Ioo (-ε) ε) →
      SolvesAutonomousPDE F a (generalizedSeparableAnsatz φ ψ) Ωx (Set.Ioo (-ε) ε)) :
    IsInvariantSpatialSubspace F φ f Ωx := by
  rw [isInvariantSpatialSubspace_iff]
  intro c a x hx
  obtain ⟨ε, hε, a₀, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one (hf c a)
  obtain ⟨α, hα0, hα⟩ :=
    (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self hr.le)
  let ψ : Fin m → ℝ → ℝ := fun k t ↦ α t k
  have hψ0 : (fun i ↦ ψ i 0) = c := funext fun i ↦ congrFun hα0 i
  have hODE : SolvesAutonomousODE f a ψ (Set.Ioo (-ε) ε) := by
    rw [solvesAutonomousODE_iff]
    intro t ht k
    have ht_icc : t ∈ Set.Icc (0 - ε) (0 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hnhds : Set.Icc (0 - ε) (0 + ε) ∈ nhds t :=
      Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    exact (hasDerivAt_pi.mp ((hα t ht_icc).hasDerivAt hnhds)) k
  have hred0 := hred a ε hε ψ hODE
  rw [solvesAutonomousPDE_iff] at hred0
  rw [solvesAutonomousODE_iff] at hODE
  have hPDE := hred0 x hx 0 ⟨by linarith, hε⟩
  have htime := hasDerivAt_generalizedSeparable_time φ ψ
    (fun k τ ↦ f (fun i ↦ ψ i τ) a k) x 0 (fun k ↦ hODE 0 ⟨by linarith, hε⟩ k)
  have huniq := hPDE.unique htime
  have hψk : ∀ k : Fin m, ψ k 0 = c k := congrFun hψ0
  rw [spatialJet_generalizedSeparable n ψ φ hφ x 0, hψ0] at huniq
  simp_rw [hψk] at huniq
  exact huniq

/-- **Statement 2** (invariant-subspace form, `\eqref{bla4*}`–`\eqref{bla6*}`): if
`span {φ_1, ..., φ_m}` is invariant under `F[·](·; a)` with coefficient map `f`, then any solution
`ψ` of the non-autonomous ODE system `ψ_k' = f_k(ψ; a(t))` yields a generalized separable
solution `u(x, t) = ∑_{k=1}^m ψ_k(t) φ_k(x)` of the non-autonomous PDE. -/
theorem statement2_invariant {m n p : ℕ}
    {F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ}
    {φ : Fin m → ℝ → ℝ} {f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ)}
    {Ωx Ωt : Set ℝ} {a : ℝ → Fin p → ℝ} {ψ : Fin m → ℝ → ℝ}
    (hinv : IsInvariantSpatialSubspace F φ f Ωx) (hφ : ∀ k : Fin m, ContDiff ℝ n (φ k))
    (hODE : SolvesNonAutonomousODE f a ψ Ωt) :
    SolvesNonAutonomousPDE F a (generalizedSeparableAnsatz φ ψ) Ωx Ωt := by
  rw [solvesNonAutonomousPDE_iff]
  rw [solvesNonAutonomousODE_iff] at hODE
  rw [isInvariantSpatialSubspace_iff] at hinv
  intro x hx t ht
  have htime := hasDerivAt_generalizedSeparable_time φ ψ
    (fun k τ ↦ f (fun i ↦ ψ i τ) (a τ) k) x t (fun k ↦ hODE t ht k)
  have hsp := hinv (fun i ↦ ψ i t) (a t) x hx
  rw [← spatialJet_generalizedSeparable n ψ φ hφ x t] at hsp
  rwa [← hsp] at htime

/-- **Statement 2** (`\eqref{bla4*}`–`\eqref{bla6*}`): transferring generalized separable
solutions from autonomous PDEs to non-autonomous PDEs with arbitrary `a(t)`. -/
theorem statement2 {m n p : ℕ}
    {F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ}
    {φ : Fin m → ℝ → ℝ} {f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ)}
    {Ωx Ωt : Set ℝ} {a : ℝ → Fin p → ℝ} {ψ : Fin m → ℝ → ℝ}
    (hf : ∀ (c : Fin m → ℝ) (a : Fin p → ℝ), ContDiffAt ℝ 1 (fun y ↦ f y a) c)
    (hφ : ∀ k : Fin m, ContDiff ℝ n (φ k))
    (hred : ∀ (a : Fin p → ℝ) (ε : ℝ), 0 < ε → ∀ ψ : Fin m → ℝ → ℝ,
      SolvesAutonomousODE f a ψ (Set.Ioo (-ε) ε) →
      SolvesAutonomousPDE F a (generalizedSeparableAnsatz φ ψ) Ωx (Set.Ioo (-ε) ε))
    (hODE : SolvesNonAutonomousODE f a ψ Ωt) :
    SolvesNonAutonomousPDE F a (generalizedSeparableAnsatz φ ψ) Ωx Ωt :=
  statement2_invariant (invariantSpatialSubspace_of_autonomous_reduction hf hφ hred) hφ hODE

/-! ### Statement 2a, Statement 1, and Remark 1 -/

/-- Unique ODE right-hand side `f(c; a)` induced on `span {φ_1, ..., φ_m}` via
`LinearIndependent.repr` when `φ` is linearly independent and `span {φ_1, ..., φ_m}` is
invariant under `F[·](·; a)`. -/
noncomputable def inducedODEFromSpan {m n p : ℕ} (F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ)
    (φ : Fin m → ℝ → ℝ) (hli : LinearIndependent ℝ φ)
    (hspan : ∀ (c : Fin m → ℝ) (a : Fin p → ℝ),
      (fun x ↦ F x (fun j ↦ ∑ k : Fin m, c k * iteratedDeriv (j : ℕ) (φ k) x) a) ∈
        Submodule.span ℝ (Set.range φ))
    (c : Fin m → ℝ) (a : Fin p → ℝ) : Fin m → ℝ :=
  fun k ↦ hli.repr ⟨_, hspan c a⟩ k

lemma inducedODEFromSpan_def {m n p : ℕ} (F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ)
    (φ : Fin m → ℝ → ℝ) (hli : LinearIndependent ℝ φ)
    (hspan : ∀ (c : Fin m → ℝ) (a : Fin p → ℝ),
      (fun x ↦ F x (fun j ↦ ∑ k : Fin m, c k * iteratedDeriv (j : ℕ) (φ k) x) a) ∈
        Submodule.span ℝ (Set.range φ)) :
    inducedODEFromSpan F φ hli hspan = fun c a k ↦ hli.repr ⟨_, hspan c a⟩ k := by
  unfold inducedODEFromSpan; rfl

@[simp] lemma inducedODEFromSpan_apply {m n p : ℕ} (F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ)
    (φ : Fin m → ℝ → ℝ) (hli : LinearIndependent ℝ φ)
    (hspan : ∀ (c : Fin m → ℝ) (a : Fin p → ℝ),
      (fun x ↦ F x (fun j ↦ ∑ k : Fin m, c k * iteratedDeriv (j : ℕ) (φ k) x) a) ∈
        Submodule.span ℝ (Set.range φ)) (c : Fin m → ℝ) (a : Fin p → ℝ) (k : Fin m) :
    inducedODEFromSpan F φ hli hspan c a k = hli.repr ⟨_, hspan c a⟩ k := by
  unfold inducedODEFromSpan; rfl

/-- **Statement 2a**: given linearly independent coordinate functions `φ_1, ..., φ_m` whose span
is invariant under `F[·](·; a)`, the unique induced ODE system `f(c; a)` via
`LinearIndependent.repr` yields generalized separable solutions of the non-autonomous PDE. -/
theorem statement2a {m n p : ℕ} {F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ}
    {φ : Fin m → ℝ → ℝ} {Ωx Ωt : Set ℝ} (hli : LinearIndependent ℝ φ)
    (hφ : ∀ k : Fin m, ContDiff ℝ n (φ k))
    (hspan : ∀ (c : Fin m → ℝ) (a : Fin p → ℝ),
      (fun x ↦ F x (fun j ↦ ∑ k : Fin m, c k * iteratedDeriv (j : ℕ) (φ k) x) a) ∈
        Submodule.span ℝ (Set.range φ)) :
    ∃ f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ),
      IsInvariantSpatialSubspace F φ f Ωx ∧
      ∀ (a : ℝ → Fin p → ℝ) (ψ : Fin m → ℝ → ℝ),
        SolvesNonAutonomousODE f a ψ Ωt →
        SolvesNonAutonomousPDE F a (generalizedSeparableAnsatz φ ψ) Ωx Ωt := by
  have hinv : IsInvariantSpatialSubspace F φ (inducedODEFromSpan F φ hli hspan) Ωx := by
    rw [isInvariantSpatialSubspace_iff]
    intro c a x _
    have hval := congrFun (hli.linearCombination_repr ⟨_, hspan c a⟩) x
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype] at hval
    · simpa [smul_eq_mul] using hval.symm
    · intro k; simp
  exact ⟨inducedODEFromSpan F φ hli hspan, hinv,
    fun a ψ hODE ↦ statement2_invariant hinv hφ hODE⟩

/-- The monomials `x ↦ x^k` (`k = 0, ..., m`) are linearly independent over `ℝ`. -/
theorem linearIndependent_monomials (m : ℕ) :
    LinearIndependent ℝ (fun (k : Fin (m + 1)) (x : ℝ) ↦ x ^ (k : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hsum : (∑ k : Fin (m + 1), g k • (fun x : ℝ ↦ x ^ (k : ℕ))) =
      ∑ k : Fin (m + 1), (fun x : ℝ ↦ g k * x ^ (k : ℕ)) := funext fun x ↦ by simp [smul_eq_mul]
  have hzero : (0 : ℝ → ℝ) = fun _ : ℝ ↦ (0 : ℝ) := rfl
  have hderiv : iteratedDeriv (j : ℕ)
      (∑ k : Fin (m + 1), (fun x : ℝ ↦ g k * x ^ (k : ℕ))) 0 = 0 := by
    rw [← hsum, hg, hzero, iteratedDeriv_const]; simp
  rw [iteratedDeriv_sum] at hderiv
  · simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero] at hderiv
    rw [Finset.sum_eq_single j] at hderiv
    · simp only [↓reduceIte, mul_eq_zero, Nat.cast_eq_zero] at hderiv
      exact hderiv.resolve_right (Nat.factorial_ne_zero _)
    · intro k _ hkj; simp [Fin.val_inj.ne.mpr hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _; exact (contDiff_const.mul (contDiff_id.pow (k : ℕ))).contDiffAt

/-- **Statement 1** (`\eqref{bla1*}`–`\eqref{bla3*}`): specialization of Statement 2 to
polynomial separable solutions `u(x, t) = ∑_{k=0}^m ψ_k(t) x^k`. -/
theorem statement1 {m n p : ℕ} {F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ}
    {f : (Fin (m + 1) → ℝ) → (Fin p → ℝ) → (Fin (m + 1) → ℝ)}
    {Ωx Ωt : Set ℝ} {a : ℝ → Fin p → ℝ} {ψ : Fin (m + 1) → ℝ → ℝ}
    (hf : ∀ (c : Fin (m + 1) → ℝ) (a : Fin p → ℝ), ContDiffAt ℝ 1 (fun y ↦ f y a) c)
    (hred : ∀ (a : Fin p → ℝ) (ε : ℝ), 0 < ε → ∀ ψ : Fin (m + 1) → ℝ → ℝ,
      SolvesAutonomousODE f a ψ (Set.Ioo (-ε) ε) →
      SolvesAutonomousPDE F a (polynomialSeparableAnsatz ψ) Ωx (Set.Ioo (-ε) ε))
    (hODE : SolvesNonAutonomousODE f a ψ Ωt) :
    SolvesNonAutonomousPDE F a (polynomialSeparableAnsatz ψ) Ωx Ωt := by
  have _ := linearIndependent_monomials m
  rw [polynomialSeparableAnsatz_eq_generalized]
  refine statement2 hf (fun k ↦ contDiff_id.pow (k : ℕ)) (fun a' ε hε ψ' h' ↦ ?_) hODE
  rw [← polynomialSeparableAnsatz_eq_generalized]
  exact hred a' ε hε ψ' h'

/-- **Remark 1** (lines 408–413): replacing `u_t` and `ψ_k'` by a general linear
time-differential operator `L[g](t) = ∑_{i=1}^s c_i(t) g^{(i)}(t)` preserves generalized separable
solutions under spatial subspace invariance. -/
theorem statement2_remark1 {s m n p : ℕ} {c : Fin s → ℝ → ℝ}
    {F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ}
    {φ : Fin m → ℝ → ℝ} {f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ)}
    {Ωx Ωt : Set ℝ} {a : ℝ → Fin p → ℝ} {ψ : Fin m → ℝ → ℝ}
    (hinv : IsInvariantSpatialSubspace F φ f Ωx) (hφ : ∀ k : Fin m, ContDiff ℝ n (φ k))
    (hψ : ∀ k : Fin m, ContDiff ℝ s (ψ k))
    (hODE : SolvesGeneralTimeNonAutonomousODE c f a ψ Ωt) :
    SolvesGeneralTimeNonAutonomousPDE c F a (generalizedSeparableAnsatz φ ψ) Ωx Ωt := by
  rw [solvesGeneralTimeNonAutonomousPDE_iff]
  rw [solvesGeneralTimeNonAutonomousODE_iff] at hODE
  rw [isInvariantSpatialSubspace_iff] at hinv
  intro x hx t ht
  rw [linearTimeOperator_apply]
  have hterm : ∀ i : Fin s,
      c i t * iteratedDeriv ((i : ℕ) + 1) (fun τ ↦ generalizedSeparableAnsatz φ ψ x τ) t =
        ∑ k : Fin m, (c i t * iteratedDeriv ((i : ℕ) + 1) (ψ k) t) * φ k x := by
    intro i
    have hle : (((i : ℕ) + 1 : ℕ) : WithTop ℕ∞) ≤ (s : WithTop ℕ∞) := by
      exact_mod_cast Nat.succ_le_of_lt i.2
    rw [iteratedDeriv_generalizedSeparable_time ((i : ℕ) + 1) φ ψ
      (fun k ↦ (hψ k).of_le hle) x t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum1 : (∑ i : Fin s,
      c i t * iteratedDeriv ((i : ℕ) + 1) (fun τ ↦ generalizedSeparableAnsatz φ ψ x τ) t) =
      ∑ i : Fin s, ∑ k : Fin m, (c i t * iteratedDeriv ((i : ℕ) + 1) (ψ k) t) * φ k x :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum1, Finset.sum_comm]
  have hsum2 : (∑ k : Fin m, ∑ i : Fin s, (c i t * iteratedDeriv ((i : ℕ) + 1) (ψ k) t) * φ k x) =
      ∑ k : Fin m, f (fun i ↦ ψ i t) (a t) k * φ k x := Finset.sum_congr rfl fun k _ ↦ by
    rw [← Finset.sum_mul, ← linearTimeOperator_apply, hODE t ht k]
  rw [hsum2, ← hinv (fun i ↦ ψ i t) (a t) x hx, ← spatialJet_generalizedSeparable n ψ φ hφ x t]

/-! ### Statements 4, 4a, and 3 (Functional separable solutions) -/

/-- Taylor polynomial `∑_{r=0}^n (ζ_r / r!) y^r` matching a prescribed spatial jet `ζ` at `0`. -/
noncomputable def taylorJetPoly (n : ℕ) (ζ : Fin (n + 1) → ℝ) (y : ℝ) : ℝ :=
  ∑ r : Fin (n + 1), (ζ r / ((r : ℕ).factorial : ℝ)) * y ^ (r : ℕ)

lemma taylorJetPoly_def (n : ℕ) (ζ : Fin (n + 1) → ℝ) : taylorJetPoly n ζ =
    fun y ↦ ∑ r : Fin (n + 1), (ζ r / ((r : ℕ).factorial : ℝ)) * y ^ (r : ℕ) := by
  unfold taylorJetPoly; rfl

@[simp] lemma taylorJetPoly_apply (n : ℕ) (ζ : Fin (n + 1) → ℝ) (y : ℝ) : taylorJetPoly n ζ y =
    ∑ r : Fin (n + 1), (ζ r / ((r : ℕ).factorial : ℝ)) * y ^ (r : ℕ) := by
  unfold taylorJetPoly; rfl

private lemma iteratedDeriv_taylorJetPoly_zero (n : ℕ) (ζ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    iteratedDeriv (j : ℕ) (taylorJetPoly n ζ) 0 = ζ j := by
  have hsum : taylorJetPoly n ζ =
      ∑ r : Fin (n + 1), (fun y : ℝ ↦ (ζ r / ((r : ℕ).factorial : ℝ)) * y ^ (r : ℕ)) :=
    funext fun y ↦ by simp [taylorJetPoly_apply]
  rw [hsum, iteratedDeriv_sum]
  · simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    · intro r _ hrj; simp [Fin.val_inj.ne.mpr hrj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro r _; exact (contDiff_const.mul (contDiff_id.pow (r : ℕ))).contDiffAt

private lemma contDiff_deriv_of_succ {k : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (k + 1) g) :
    ContDiff ℝ k (deriv g) := by
  have hg' : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g := by simpa using hg
  rw [contDiff_nat_iff_iteratedDeriv] at hg' ⊢
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · simpa [iteratedDeriv_succ'] using hg'.1 (m + 1) (Nat.add_le_add_right hm 1)
  · simpa [iteratedDeriv_succ'] using hg'.2 (m + 1) (Nat.add_lt_add_right hm 1)

private lemma iteratedDeriv_comp_eq_of_jet_eq : ∀ (k : ℕ) {U g₁ g₂ : ℝ → ℝ} {x₁ x₂ : ℝ},
    ContDiff ℝ k U → ContDiff ℝ k g₁ → ContDiff ℝ k g₂ →
    (∀ r ≤ k, iteratedDeriv r g₁ x₁ = iteratedDeriv r g₂ x₂) →
    iteratedDeriv k (U ∘ g₁) x₁ = iteratedDeriv k (U ∘ g₂) x₂
  | 0, U, g₁, g₂, x₁, x₂, _, _, _, hjet => by simpa using congrArg U (hjet 0 le_rfl)
  | k + 1, U, g₁, g₂, x₁, x₂, hU, hg₁, hg₂, hjet => by
    have hU1 : ContDiff ℝ 1 U := hU.of_le (by exact_mod_cast Nat.succ_pos k)
    have hg₁1 : ContDiff ℝ 1 g₁ := hg₁.of_le (by exact_mod_cast Nat.succ_pos k)
    have hg₂1 : ContDiff ℝ 1 g₂ := hg₂.of_le (by exact_mod_cast Nat.succ_pos k)
    have hd1 : deriv (U ∘ g₁) = (deriv U ∘ g₁) * deriv g₁ := funext fun y ↦
      deriv_comp y (hU1.differentiable one_ne_zero (g₁ y)) (hg₁1.differentiable one_ne_zero y)
    have hd2 : deriv (U ∘ g₂) = (deriv U ∘ g₂) * deriv g₂ := funext fun y ↦
      deriv_comp y (hU1.differentiable one_ne_zero (g₂ y)) (hg₂1.differentiable one_ne_zero y)
    rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2]
    have hU' := contDiff_deriv_of_succ hU
    have hg₁' := contDiff_deriv_of_succ hg₁
    have hg₂' := contDiff_deriv_of_succ hg₂
    have hg₁k : ContDiff ℝ k g₁ := hg₁.of_le (by exact_mod_cast Nat.le_succ k)
    have hg₂k : ContDiff ℝ k g₂ := hg₂.of_le (by exact_mod_cast Nat.le_succ k)
    rw [iteratedDeriv_mul (hU'.comp hg₁k).contDiffAt hg₁'.contDiffAt,
      iteratedDeriv_mul (hU'.comp hg₂k).contDiffAt hg₂'.contDiffAt]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hcomp := iteratedDeriv_comp_eq_of_jet_eq i
      (hU'.of_le (by exact_mod_cast hik))
      (hg₁.of_le (by exact_mod_cast Nat.le_succ_of_le hik))
      (hg₂.of_le (by exact_mod_cast Nat.le_succ_of_le hik))
      (fun r hr ↦ hjet r (Nat.le_succ_of_le (le_trans hr hik)))
    have hdg : iteratedDeriv (k - i) (deriv g₁) x₁ = iteratedDeriv (k - i) (deriv g₂) x₂ := by
      simpa [iteratedDeriv_succ'] using hjet (k - i + 1) (Nat.add_le_add_right (Nat.sub_le k i) 1)
    rw [hcomp, hdg]

private lemma spatialJetOfFun_comp_taylor (n : ℕ) {U g : ℝ → ℝ}
    (hU : ContDiff ℝ n U) (hg : ContDiff ℝ n g) (x : ℝ) :
    spatialJetOfFun n (U ∘ g) x =
      spatialJetOfFun n (U ∘ taylorJetPoly n (spatialJetOfFun n g x)) 0 := by
  ext j
  rw [spatialJetOfFun_apply, spatialJetOfFun_apply]
  have htp : ContDiff ℝ n (taylorJetPoly n (spatialJetOfFun n g x)) := by
    rw [taylorJetPoly_def]
    exact ContDiff.sum fun r _ ↦ contDiff_const.mul (contDiff_id.pow (r : ℕ))
  refine iteratedDeriv_comp_eq_of_jet_eq (j : ℕ)
    (hU.of_le (by exact_mod_cast Nat.le_of_lt_succ j.2))
    (hg.of_le (by exact_mod_cast Nat.le_of_lt_succ j.2))
    (htp.of_le (by exact_mod_cast Nat.le_of_lt_succ j.2)) ?_
  intro r hr
  let rfin : Fin (n + 1) := ⟨r, Nat.lt_succ_of_le (le_trans hr (Nat.le_of_lt_succ j.2))⟩
  have h1 := iteratedDeriv_taylorJetPoly_zero n (spatialJetOfFun n g x) rfin
  rw [spatialJetOfFun_apply] at h1
  exact h1.symm

/-- Transformed spatial differential operator `F_U(x, ζ; a) = F(x, jet(U ∘ P_ζ, 0); a) / U'(ζ_0)`
induced by the functional substitution `u = U(z)` (`\eqref{bla8*}`). -/
noncomputable def transformedOperator (U : ℝ → ℝ) (n : ℕ) {p : ℕ}
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ)
    (x : ℝ) (ζ : Fin (n + 1) → ℝ) (a : Fin p → ℝ) : ℝ :=
  F x (spatialJetOfFun n (U ∘ taylorJetPoly n ζ) 0) a / deriv U (ζ 0)

lemma transformedOperator_def (U : ℝ → ℝ) (n : ℕ) {p : ℕ}
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ) : transformedOperator U n F =
    fun x ζ a ↦ F x (spatialJetOfFun n (U ∘ taylorJetPoly n ζ) 0) a / deriv U (ζ 0) := by
  unfold transformedOperator; rfl

@[simp] lemma transformedOperator_apply (U : ℝ → ℝ) (n : ℕ) {p : ℕ}
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ) (x : ℝ) (ζ : Fin (n + 1) → ℝ) (a : Fin p → ℝ) :
    transformedOperator U n F x ζ a =
      F x (spatialJetOfFun n (U ∘ taylorJetPoly n ζ) 0) a / deriv U (ζ 0) := by
  unfold transformedOperator; rfl

private lemma functional_spatialJet_eq {m n : ℕ} {U : ℝ → ℝ} {φ ψ : Fin m → ℝ → ℝ}
    (hUn : ContDiff ℝ n U) (hφ : ∀ k : Fin m, ContDiff ℝ n (φ k)) (x t : ℝ) :
    spatialJet n (functionalSeparableAnsatz U φ ψ) x t =
      spatialJetOfFun n
        (U ∘ taylorJetPoly n (spatialJet n (generalizedSeparableAnsatz φ ψ) x t)) 0 := by
  have hgz : ContDiff ℝ n (fun ξ ↦ generalizedSeparableAnsatz φ ψ ξ t) := by
    rw [generalizedSeparableAnsatz_def]
    exact ContDiff.sum fun k _ ↦ contDiff_const.mul (hφ k)
  have h1 := spatialJetOfFun_comp_taylor n hUn hgz x
  have hlhs : spatialJet n (functionalSeparableAnsatz U φ ψ) x t =
      spatialJetOfFun n (U ∘ fun ξ ↦ generalizedSeparableAnsatz φ ψ ξ t) x := by
    ext j
    simp only [spatialJet_apply, spatialJetOfFun_apply, functionalSeparableAnsatz_apply]
    rfl
  have hrhs : spatialJetOfFun n (fun ξ ↦ generalizedSeparableAnsatz φ ψ ξ t) x =
      spatialJet n (generalizedSeparableAnsatz φ ψ) x t := by
    ext j; simp [spatialJet_apply, spatialJetOfFun_apply]
  rw [hlhs, h1, hrhs]

private lemma functional_hasDerivAt_of_z {m n p : ℕ}
    {F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ}
    {U : ℝ → ℝ} {φ ψ : Fin m → ℝ → ℝ}
    (hU : ContDiff ℝ (max n 1) U) (hU' : ∀ z : ℝ, deriv U z ≠ 0)
    (hφ : ∀ k : Fin m, ContDiff ℝ n (φ k))
    {a : Fin p → ℝ} {x t : ℝ}
    (hz : HasDerivAt (fun τ ↦ generalizedSeparableAnsatz φ ψ x τ)
      (transformedOperator U n F x (spatialJet n (generalizedSeparableAnsatz φ ψ) x t) a) t) :
    HasDerivAt (fun τ ↦ functionalSeparableAnsatz U φ ψ x τ)
      (F x (spatialJet n (functionalSeparableAnsatz U φ ψ) x t) a) t := by
  have hU1 : ContDiff ℝ 1 U := hU.of_le (le_max_right (n : WithTop ℕ∞) 1)
  have hUn : ContDiff ℝ n U := hU.of_le (le_max_left (n : WithTop ℕ∞) 1)
  have hU_deriv : HasDerivAt U (deriv U (generalizedSeparableAnsatz φ ψ x t))
      (generalizedSeparableAnsatz φ ψ x t) :=
    (hU1.differentiable one_ne_zero _).hasDerivAt
  have hcomp := hU_deriv.comp t hz
  have hfun_eq : (fun τ ↦ functionalSeparableAnsatz U φ ψ x τ) =
      U ∘ (fun τ ↦ generalizedSeparableAnsatz φ ψ x τ) :=
    funext fun τ ↦ by simp [functionalSeparableAnsatz_apply]
  rw [hfun_eq]
  convert hcomp using 1
  rw [transformedOperator_apply, ← functional_spatialJet_eq hUn hφ x t, spatialJet_zero,
    mul_div_cancel₀ _ (hU' _)]

/-- **Statement 4** (invariant-subspace form, `\eqref{bla8*}`): if `U(∑ c_k φ_k)` satisfies the
functional invariant-subspace relation on `Ωx`, then any non-autonomous ODE solution `ψ` produces
a functional separable solution `u(x, t) = U(∑_{k=1}^m ψ_k(t) φ_k(x))`. -/
theorem statement4_invariant {m n p : ℕ} {F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ}
    {U : ℝ → ℝ} {φ : Fin m → ℝ → ℝ} {f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ)}
    {Ωx Ωt : Set ℝ} {a : ℝ → Fin p → ℝ} {ψ : Fin m → ℝ → ℝ} (hU : ContDiff ℝ (max n 1) U)
    (hinv : ∀ (c : Fin m → ℝ) (a : Fin p → ℝ), ∀ x ∈ Ωx,
      F x (spatialJetOfFun n (fun ξ ↦ U (∑ k : Fin m, c k * φ k ξ)) x) a =
        deriv U (∑ k : Fin m, c k * φ k x) * ∑ k : Fin m, f c a k * φ k x)
    (hODE : SolvesNonAutonomousODE f a ψ Ωt) :
    SolvesNonAutonomousPDE F a (functionalSeparableAnsatz U φ ψ) Ωx Ωt := by
  rw [solvesNonAutonomousPDE_iff]
  rw [solvesNonAutonomousODE_iff] at hODE
  intro x hx t ht
  have hU1 : ContDiff ℝ 1 U := hU.of_le (le_max_right (n : WithTop ℕ∞) 1)
  have hz_deriv := hasDerivAt_generalizedSeparable_time φ ψ
    (fun k τ ↦ f (fun i ↦ ψ i τ) (a τ) k) x t (fun k ↦ hODE t ht k)
  have hU_deriv : HasDerivAt U (deriv U (generalizedSeparableAnsatz φ ψ x t))
      (generalizedSeparableAnsatz φ ψ x t) :=
    (hU1.differentiable one_ne_zero (generalizedSeparableAnsatz φ ψ x t)).hasDerivAt
  have hcomp := hU_deriv.comp t hz_deriv
  have hjet : spatialJet n (functionalSeparableAnsatz U φ ψ) x t =
      spatialJetOfFun n (fun ξ ↦ U (∑ k : Fin m, ψ k t * φ k ξ)) x := by
    ext j; simp [spatialJet_apply, spatialJetOfFun_apply, functionalSeparableAnsatz_apply,
      generalizedSeparableAnsatz_apply]
  have hfun_eq : (fun τ ↦ functionalSeparableAnsatz U φ ψ x τ) =
      U ∘ (fun τ ↦ generalizedSeparableAnsatz φ ψ x τ) :=
    funext fun τ ↦ by simp [functionalSeparableAnsatz_apply]
  rw [hfun_eq, hjet, hinv (fun i ↦ ψ i t) (a t) x hx]
  simpa [Function.comp_def] using hcomp

private lemma functional_z_of_autonomous {m n p : ℕ}
    {F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ}
    {U : ℝ → ℝ} {φ : Fin m → ℝ → ℝ} {f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ)}
    {ψ : Fin m → ℝ → ℝ} (hU : ContDiff ℝ (max n 1) U) (hU' : ∀ z : ℝ, deriv U z ≠ 0)
    (hφ : ∀ k : Fin m, ContDiff ℝ n (φ k)) {a : Fin p → ℝ} {x t : ℝ}
    (hPDE : HasDerivAt (fun τ ↦ functionalSeparableAnsatz U φ ψ x τ)
      (F x (spatialJet n (functionalSeparableAnsatz U φ ψ) x t) a) t)
    (hODE : ∀ k : Fin m, HasDerivAt (ψ k) (f (fun i ↦ ψ i t) a k) t) :
    HasDerivAt (fun τ ↦ generalizedSeparableAnsatz φ ψ x τ)
      (transformedOperator U n F x (spatialJet n (generalizedSeparableAnsatz φ ψ) x t) a) t := by
  have hU1 : ContDiff ℝ 1 U := hU.of_le (le_max_right (n : WithTop ℕ∞) 1)
  have hUn : ContDiff ℝ n U := hU.of_le (le_max_left (n : WithTop ℕ∞) 1)
  have htime := hasDerivAt_generalizedSeparable_time φ ψ
    (fun k τ ↦ f (fun i ↦ ψ i τ) a k) x t hODE
  have hU_deriv : HasDerivAt U (deriv U (generalizedSeparableAnsatz φ ψ x t))
      (generalizedSeparableAnsatz φ ψ x t) :=
    (hU1.differentiable one_ne_zero _).hasDerivAt
  have hfun_eq : (fun τ ↦ functionalSeparableAnsatz U φ ψ x τ) =
      U ∘ (fun τ ↦ generalizedSeparableAnsatz φ ψ x τ) :=
    funext fun τ ↦ by simp [functionalSeparableAnsatz_apply]
  rw [hfun_eq] at hPDE
  have huniq := hPDE.unique (hU_deriv.comp t htime)
  rw [transformedOperator_apply, ← functional_spatialJet_eq hUn hφ x t, spatialJet_zero, huniq,
    mul_div_cancel_left₀ _ (hU' _)]
  exact htime

/-- **Statement 4** (`\eqref{bla8*}`): passing to `z = ∑_{k=1}^m φ_k(x) ψ_k(t)` via `u = U(z)`
reduces functional separable solutions to Statement 2 and transfers them from autonomous PDEs to
non-autonomous PDEs with arbitrary `a(t)`. -/
theorem statement4 {m n p : ℕ} {F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ}
    {U : ℝ → ℝ} {φ : Fin m → ℝ → ℝ} {f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ)}
    {Ωx Ωt : Set ℝ} {a : ℝ → Fin p → ℝ} {ψ : Fin m → ℝ → ℝ}
    (hU : ContDiff ℝ (max n 1) U) (hU' : ∀ z : ℝ, deriv U z ≠ 0)
    (hf : ∀ (c : Fin m → ℝ) (a : Fin p → ℝ), ContDiffAt ℝ 1 (fun y ↦ f y a) c)
    (hφ : ∀ k : Fin m, ContDiff ℝ n (φ k))
    (hred : ∀ (a : Fin p → ℝ) (ε : ℝ), 0 < ε → ∀ ψ : Fin m → ℝ → ℝ,
      SolvesAutonomousODE f a ψ (Set.Ioo (-ε) ε) →
      SolvesAutonomousPDE F a (functionalSeparableAnsatz U φ ψ) Ωx (Set.Ioo (-ε) ε))
    (hODE : SolvesNonAutonomousODE f a ψ Ωt) :
    SolvesNonAutonomousPDE F a (functionalSeparableAnsatz U φ ψ) Ωx Ωt := by
  have hPDE_z : SolvesNonAutonomousPDE (transformedOperator U n F) a
      (generalizedSeparableAnsatz φ ψ) Ωx Ωt := by
    refine statement2 hf hφ (fun a' ε hε ψ' hODE' ↦ ?_) hODE
    have hred' := hred a' ε hε ψ' hODE'
    rw [solvesAutonomousPDE_iff] at hred' ⊢
    rw [solvesAutonomousODE_iff] at hODE'
    exact fun x hx t ht ↦ functional_z_of_autonomous hU hU' hφ (hred' x hx t ht)
      (fun k ↦ hODE' t ht k)
  rw [solvesNonAutonomousPDE_iff] at hPDE_z ⊢
  exact fun x hx t ht ↦ functional_hasDerivAt_of_z hU hU' hφ (hPDE_z x hx t ht)

/-- **Statement 4a** (lines 506–514): given linearly independent `φ_1, ..., φ_m` whose span is
invariant under the transformed operator `F_U`, the unique induced ODE system via
`LinearIndependent.repr` yields functional separable solutions
`u(x, t) = U(∑_{k=1}^m ψ_k(t) φ_k(x))` for arbitrary `a(t)`. -/
theorem statement4a {m n p : ℕ} {F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ}
    {U : ℝ → ℝ} {φ : Fin m → ℝ → ℝ} {Ωx Ωt : Set ℝ} (hli : LinearIndependent ℝ φ)
    (hU : ContDiff ℝ (max n 1) U) (hU' : ∀ z : ℝ, deriv U z ≠ 0)
    (hφ : ∀ k : Fin m, ContDiff ℝ n (φ k))
    (hspan : ∀ (c : Fin m → ℝ) (a : Fin p → ℝ),
      (fun x ↦ transformedOperator U n F x
        (fun j ↦ ∑ k : Fin m, c k * iteratedDeriv (j : ℕ) (φ k) x) a) ∈
        Submodule.span ℝ (Set.range φ)) :
    ∃ f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ),
      ∀ (a : ℝ → Fin p → ℝ) (ψ : Fin m → ℝ → ℝ),
        SolvesNonAutonomousODE f a ψ Ωt →
        SolvesNonAutonomousPDE F a (functionalSeparableAnsatz U φ ψ) Ωx Ωt := by
  obtain ⟨f, _, hfPDE⟩ := statement2a hli hφ hspan
  refine ⟨f, fun a ψ hODE ↦ ?_⟩
  have hPDE_z := hfPDE a ψ hODE
  rw [solvesNonAutonomousPDE_iff] at hPDE_z ⊢
  exact fun x hx t ht ↦ functional_hasDerivAt_of_z hU hU' hφ (hPDE_z x hx t ht)

/-- **Statement 3** (`\eqref{bla7*}`): specialization of Statement 4 to polynomial functional
separable solutions `u(x, t) = U(∑_{k=0}^m ψ_k(t) x^k)`. -/
theorem statement3 {m n p : ℕ} {F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ}
    {U : ℝ → ℝ} {f : (Fin (m + 1) → ℝ) → (Fin p → ℝ) → (Fin (m + 1) → ℝ)}
    {Ωx Ωt : Set ℝ} {a : ℝ → Fin p → ℝ} {ψ : Fin (m + 1) → ℝ → ℝ}
    (hU : ContDiff ℝ (max n 1) U) (hU' : ∀ z : ℝ, deriv U z ≠ 0)
    (hf : ∀ (c : Fin (m + 1) → ℝ) (a : Fin p → ℝ), ContDiffAt ℝ 1 (fun y ↦ f y a) c)
    (hred : ∀ (a : Fin p → ℝ) (ε : ℝ), 0 < ε → ∀ ψ : Fin (m + 1) → ℝ → ℝ,
      SolvesAutonomousODE f a ψ (Set.Ioo (-ε) ε) →
      SolvesAutonomousPDE F a (polynomialFunctionalAnsatz U ψ) Ωx (Set.Ioo (-ε) ε))
    (hODE : SolvesNonAutonomousODE f a ψ Ωt) :
    SolvesNonAutonomousPDE F a (polynomialFunctionalAnsatz U ψ) Ωx Ωt := by
  rw [polynomialFunctionalAnsatz_eq_functional]
  refine statement4 hU hU' hf (fun k ↦ contDiff_id.pow (k : ℕ)) (fun a' ε hε ψ' h' ↦ ?_) hODE
  rw [← polynomialFunctionalAnsatz_eq_functional]
  exact hred a' ε hε ψ' h'

/-! ### Illustrative Examples 1–3 (`\eqref{xeq12:01}`–`\eqref{xeq12:12}`) -/

/-- Spatial differential operator `a_1 u u_{xx} + a_2` in Example 1 (`\eqref{xeq12:01}`). -/
def example1Op (_x : ℝ) (ζ : Fin 3 → ℝ) (a : Fin 2 → ℝ) : ℝ := a 0 * (ζ 0 * ζ 2) + a 1
@[simp] lemma example1Op_apply (x : ℝ) (ζ : Fin 3 → ℝ) (a : Fin 2 → ℝ) :
    example1Op x ζ a = a 0 * (ζ 0 * ζ 2) + a 1 := by unfold example1Op; rfl

/-- Coordinate functions `φ_1(x) = x^2`, `φ_2(x) = 1` in Example 1 (`\eqref{xeq12:02}`). -/
def example1Basis : Fin 2 → ℝ → ℝ := ![fun x ↦ x ^ 2, fun _ ↦ 1]
@[simp] lemma example1Basis_zero (x : ℝ) : example1Basis 0 x = x ^ 2 := by simp [example1Basis]
@[simp] lemma example1Basis_one (x : ℝ) : example1Basis 1 x = 1 := by simp [example1Basis]

/-- ODE right-hand side `(2 a_1 ψ_1^2, 2 a_1 ψ_1 ψ_2 + a_2)` in Example 1 (`\eqref{xeq12:03}`). -/
def example1ODE (c a : Fin 2 → ℝ) : Fin 2 → ℝ := ![2 * a 0 * c 0 ^ 2, 2 * a 0 * c 0 * c 1 + a 1]
@[simp] lemma example1ODE_zero (c a : Fin 2 → ℝ) : example1ODE c a 0 = 2 * a 0 * c 0 ^ 2 := by
  simp [example1ODE]
@[simp] lemma example1ODE_one (c a : Fin 2 → ℝ) :
    example1ODE c a 1 = 2 * a 0 * c 0 * c 1 + a 1 := by simp [example1ODE]

private lemma example1_contDiff : ∀ k : Fin 2, ContDiff ℝ 2 (example1Basis k)
  | 0 => by simp only [example1Basis]; exact contDiff_id.pow 2
  | 1 => by simp only [example1Basis]; exact contDiff_const

private lemma example1_invariant :
    IsInvariantSpatialSubspace example1Op example1Basis example1ODE Set.univ := by
  rw [isInvariantSpatialSubspace_iff]; intro c a x _
  have hb0 : example1Basis 0 = fun ξ : ℝ ↦ ξ ^ 2 := funext example1Basis_zero
  have hb1 : example1Basis 1 = fun _ : ℝ ↦ 1 := funext example1Basis_one
  simp only [example1Op_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_two,
    iteratedDeriv_zero, hb0, hb1, example1ODE_zero, example1ODE_one]
  have hd2 : iteratedDeriv 2 (fun ξ : ℝ ↦ ξ ^ 2) x = 2 := by
    rw [iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  have hc2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := by simp [iteratedDeriv_const]
  rw [hd2, hc2]; ring

/-- **Example 1** (autonomous, `\eqref{xeq12:01}`–`\eqref{xeq12:03}`): `u = ψ_1(t) x^2 + ψ_2(t)`
solves `u_t = a_1 u u_{xx} + a_2` whenever `ψ` solves `\eqref{xeq12:03}`. -/
theorem example1_autonomous {a : Fin 2 → ℝ} {ψ : Fin 2 → ℝ → ℝ} {Ωt : Set ℝ}
    (hODE : SolvesAutonomousODE example1ODE a ψ Ωt) :
    SolvesAutonomousPDE example1Op a (generalizedSeparableAnsatz example1Basis ψ) Set.univ Ωt := by
  rw [solvesAutonomousODE_iff] at hODE
  have h1 : SolvesNonAutonomousODE example1ODE (fun _ ↦ a) ψ Ωt := by
    rw [solvesNonAutonomousODE_iff]; exact hODE
  have h2 := statement2_invariant example1_invariant example1_contDiff h1
  rw [solvesNonAutonomousPDE_iff] at h2; rw [solvesAutonomousPDE_iff]; exact h2

/-- **Example 1** (non-autonomous, `\eqref{xeq12:04}`): `u = ψ_1(t) x^2 + ψ_2(t)` solves
`u_t = a_1(t) u u_{xx} + a_2(t)` whenever `ψ` solves `\eqref{xeq12:03}` with `a_i(t)`. -/
theorem example1_nonautonomous {a : ℝ → Fin 2 → ℝ} {ψ : Fin 2 → ℝ → ℝ} {Ωt : Set ℝ}
    (hODE : SolvesNonAutonomousODE example1ODE a ψ Ωt) :
    SolvesNonAutonomousPDE example1Op a (generalizedSeparableAnsatz example1Basis ψ) Set.univ Ωt :=
  statement2_invariant example1_invariant example1_contDiff hODE

/-- Spatial operator `a_1 u_{xx} + u_x^2 + b u^2 + a_2` in Example 2 (`\eqref{xeq12:05}`). -/
def example2Op (b _x : ℝ) (ζ : Fin 3 → ℝ) (a : Fin 2 → ℝ) : ℝ :=
  a 0 * ζ 2 + ζ 1 ^ 2 + b * ζ 0 ^ 2 + a 1
@[simp] lemma example2Op_apply (b x : ℝ) (ζ : Fin 3 → ℝ) (a : Fin 2 → ℝ) :
    example2Op b x ζ a = a 0 * ζ 2 + ζ 1 ^ 2 + b * ζ 0 ^ 2 + a 1 := by unfold example2Op; rfl

/-- Coordinate functions `φ_1(x) = cos(√b x)`, `φ_2(x) = 1` in Example 2 (`\eqref{xeq12:06}`). -/
noncomputable def example2Basis (b : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun x ↦ Real.cos (Real.sqrt b * x), fun _ ↦ 1]
@[simp] lemma example2Basis_zero (b x : ℝ) : example2Basis b 0 x = Real.cos (Real.sqrt b * x) := by
  simp [example2Basis]
@[simp] lemma example2Basis_one (b x : ℝ) : example2Basis b 1 x = 1 := by simp [example2Basis]

/-- ODE right-hand side `(2 b ψ_1 ψ_2 - a_1 b ψ_1, b (ψ_1^2 + ψ_2^2) + a_2)` in Example 2. -/
def example2ODE (b : ℝ) (c a : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![2 * b * c 0 * c 1 - a 0 * b * c 0, b * (c 0 ^ 2 + c 1 ^ 2) + a 1]
@[simp] lemma example2ODE_zero (b : ℝ) (c a : Fin 2 → ℝ) :
    example2ODE b c a 0 = 2 * b * c 0 * c 1 - a 0 * b * c 0 := by simp [example2ODE]
@[simp] lemma example2ODE_one (b : ℝ) (c a : Fin 2 → ℝ) :
    example2ODE b c a 1 = b * (c 0 ^ 2 + c 1 ^ 2) + a 1 := by simp [example2ODE]

private lemma example2_contDiff (b : ℝ) : ∀ k : Fin 2, ContDiff ℝ 2 (example2Basis b k)
  | 0 => by simp only [example2Basis]; exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  | 1 => by simp only [example2Basis]; exact contDiff_const

private lemma example2_invariant {b : ℝ} (hb : 0 < b) :
    IsInvariantSpatialSubspace (example2Op b) (example2Basis b) (example2ODE b) Set.univ := by
  rw [isInvariantSpatialSubspace_iff]; intro c a x _
  have hb0 : example2Basis b 0 = fun ξ : ℝ ↦ Real.cos (Real.sqrt b * ξ) :=
    funext (example2Basis_zero b)
  have hb1 : example2Basis b 1 = fun _ : ℝ ↦ 1 := funext (example2Basis_one b)
  simp only [example2Op_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two,
    iteratedDeriv_zero, iteratedDeriv_one, hb0, hb1, example2ODE_zero, example2ODE_one]
  have hd1 : deriv (fun ξ : ℝ ↦ Real.cos (Real.sqrt b * ξ)) =
      fun ξ ↦ -Real.sqrt b * Real.sin (Real.sqrt b * ξ) := funext fun ξ ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.sqrt b * s) (Real.sqrt b) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (Real.sqrt b)
    convert h1.cos.deriv using 1; ring
  have hd2 : iteratedDeriv 2 (fun ξ : ℝ ↦ Real.cos (Real.sqrt b * ξ)) x =
      -b * Real.cos (Real.sqrt b * x) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd1]
    have h1 : HasDerivAt (fun s ↦ Real.sqrt b * s) (Real.sqrt b) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.sqrt b)
    rw [(h1.sin.const_mul (-Real.sqrt b)).deriv]
    calc -Real.sqrt b * (Real.cos (Real.sqrt b * x) * Real.sqrt b)
        = -(Real.sqrt b * Real.sqrt b) * Real.cos (Real.sqrt b * x) := by ring
      _ = -b * Real.cos (Real.sqrt b * x) := by rw [Real.mul_self_sqrt hb.le]
  have hc1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := deriv_const x 1
  have hc2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := by simp [iteratedDeriv_const]
  rw [hd1, hd2, hc1, hc2]
  have htrig := Real.sin_sq_add_cos_sq (Real.sqrt b * x)
  calc a 0 * (c 0 * (-b * Real.cos (Real.sqrt b * x)) + c 1 * 0) +
        (c 0 * (-Real.sqrt b * Real.sin (Real.sqrt b * x)) + c 1 * 0) ^ 2 +
        b * (c 0 * Real.cos (Real.sqrt b * x) + c 1 * 1) ^ 2 + a 1
      = (2 * b * c 0 * c 1 - a 0 * b * c 0) * Real.cos (Real.sqrt b * x) +
          c 0 ^ 2 * (Real.sqrt b ^ 2 * Real.sin (Real.sqrt b * x) ^ 2 +
            b * Real.cos (Real.sqrt b * x) ^ 2) + b * c 1 ^ 2 + a 1 := by ring
    _ = (2 * b * c 0 * c 1 - a 0 * b * c 0) * Real.cos (Real.sqrt b * x) +
          b * c 0 ^ 2 * (Real.sin (Real.sqrt b * x) ^ 2 + Real.cos (Real.sqrt b * x) ^ 2) +
          b * c 1 ^ 2 + a 1 := by rw [Real.sq_sqrt hb.le]; ring
    _ = (2 * b * c 0 * c 1 - a 0 * b * c 0) * Real.cos (Real.sqrt b * x) +
          (b * (c 0 ^ 2 + c 1 ^ 2) + a 1) * 1 := by rw [htrig]; ring

/-- **Example 2** (autonomous, `\eqref{xeq12:05}`–`\eqref{xeq12:07}`): for constant `b > 0`,
`u = ψ_1(t) cos(√b x) + ψ_2(t)` solves `u_t = a_1 u_{xx} + u_x^2 + b u^2 + a_2` whenever `ψ`
solves `\eqref{xeq12:07}`. -/
theorem example2_autonomous {b : ℝ} (hb : 0 < b) {a : Fin 2 → ℝ} {ψ : Fin 2 → ℝ → ℝ}
    {Ωt : Set ℝ} (hODE : SolvesAutonomousODE (example2ODE b) a ψ Ωt) :
    SolvesAutonomousPDE (example2Op b) a
      (generalizedSeparableAnsatz (example2Basis b) ψ) Set.univ Ωt := by
  rw [solvesAutonomousODE_iff] at hODE
  have h1 : SolvesNonAutonomousODE (example2ODE b) (fun _ ↦ a) ψ Ωt := by
    rw [solvesNonAutonomousODE_iff]; exact hODE
  have h2 := statement2_invariant (example2_invariant hb) (example2_contDiff b) h1
  rw [solvesNonAutonomousPDE_iff] at h2; rw [solvesAutonomousPDE_iff]; exact h2

/-- **Example 2** (non-autonomous, `\eqref{xeq12:08}`): for constant `b > 0` and arbitrary `a(t)`,
`u = ψ_1(t) cos(√b x) + ψ_2(t)` solves `u_t = a_1(t) u_{xx} + u_x^2 + b u^2 + a_2(t)` whenever `ψ`
solves `\eqref{xeq12:07}` with `a(t)`. -/
theorem example2_nonautonomous {b : ℝ} (hb : 0 < b) {a : ℝ → Fin 2 → ℝ} {ψ : Fin 2 → ℝ → ℝ}
    {Ωt : Set ℝ} (hODE : SolvesNonAutonomousODE (example2ODE b) a ψ Ωt) :
    SolvesNonAutonomousPDE (example2Op b) a
      (generalizedSeparableAnsatz (example2Basis b) ψ) Set.univ Ωt :=
  statement2_invariant (example2_invariant hb) (example2_contDiff b) hODE

/-- **Example 2 counterexample** (lines 355–357): replacing constant `b` by a time-dependent `b(t)`
in `\eqref{xeq12:05}`–`\eqref{xeq12:06}` fails at `(x₀, t₀)` whenever `b'(t₀) ≠ 0`, `ψ_1(t₀) ≠ 0`,
`x₀ ≠ 0`, and `sin(√(b(t₀)) x₀) ≠ 0`, since `cos(√(b(t)) x)` depends explicitly on `b(t)`. -/
theorem example2_time_dependent_b_counterexample
    {b : ℝ → ℝ} {b' x₀ t₀ : ℝ} {a : ℝ → Fin 2 → ℝ} {ψ : Fin 2 → ℝ → ℝ}
    (hb0 : 0 < b t₀) (hb' : HasDerivAt b b' t₀) (hb'_ne : b' ≠ 0)
    (hψ₀ : ψ 0 t₀ ≠ 0) (hx₀ : x₀ ≠ 0) (hsin : Real.sin (Real.sqrt (b t₀) * x₀) ≠ 0)
    (hODE0 : HasDerivAt (ψ 0) (example2ODE (b t₀) (fun i ↦ ψ i t₀) (a t₀) 0) t₀)
    (hODE1 : HasDerivAt (ψ 1) (example2ODE (b t₀) (fun i ↦ ψ i t₀) (a t₀) 1) t₀) :
    let u : ℝ → ℝ → ℝ := fun x t ↦ ψ 0 t * Real.cos (Real.sqrt (b t) * x) + ψ 1 t
    ¬ HasDerivAt (fun τ ↦ u x₀ τ) (example2Op (b t₀) x₀ (spatialJet 2 u x₀ t₀) (a t₀)) t₀ := by
  intro u hPDE
  have harg : HasDerivAt (fun τ ↦ Real.sqrt (b τ) * x₀)
      (1 / (2 * Real.sqrt (b t₀)) * b' * x₀) t₀ :=
    ((Real.hasDerivAt_sqrt hb0.ne').comp t₀ hb').mul_const x₀
  have hut : HasDerivAt (fun τ ↦ u x₀ τ)
      (example2ODE (b t₀) (fun i ↦ ψ i t₀) (a t₀) 0 * Real.cos (Real.sqrt (b t₀) * x₀) +
        ψ 0 t₀ * (-Real.sin (Real.sqrt (b t₀) * x₀) * (1 / (2 * Real.sqrt (b t₀)) * b' * x₀)) +
        example2ODE (b t₀) (fun i ↦ ψ i t₀) (a t₀) 1) t₀ :=
    (hODE0.fun_mul harg.cos).fun_add hODE1
  have hjet : spatialJet 2 u x₀ t₀ =
      spatialJet 2 (generalizedSeparableAnsatz (example2Basis (b t₀)) ψ) x₀ t₀ := by
    ext j; simp [spatialJet_apply, u, generalizedSeparableAnsatz_apply, Fin.sum_univ_two]
  have hinv_all := example2_invariant hb0; rw [isInvariantSpatialSubspace_iff] at hinv_all
  have hinv := hinv_all (fun i ↦ ψ i t₀) (a t₀) x₀ (Set.mem_univ x₀)
  rw [← spatialJet_generalizedSeparable 2 ψ (example2Basis (b t₀))
    (example2_contDiff (b t₀)) x₀ t₀] at hinv
  rw [hjet, hinv, Fin.sum_univ_two] at hPDE
  simp only [example2Basis_zero, example2Basis_one, mul_one] at hPDE
  have heq := hPDE.unique hut
  have hzero : ψ 0 t₀ * (-Real.sin (Real.sqrt (b t₀) * x₀) *
      (1 / (2 * Real.sqrt (b t₀)) * b' * x₀)) = 0 := by linarith
  exact mul_ne_zero hψ₀ (mul_ne_zero (neg_ne_zero.mpr hsin)
    (mul_ne_zero (mul_ne_zero
      (one_div_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hb0).ne')) hb'_ne) hx₀)) hzero

/-- Spatial differential operator `a_1 u_{xx} + a_2 u \ln u` in Example 3 (`\eqref{xeq12:09}`). -/
noncomputable def example3Op (_x : ℝ) (ζ : Fin 3 → ℝ) (a : Fin 2 → ℝ) : ℝ :=
  a 0 * ζ 2 + a 1 * (ζ 0 * Real.log (ζ 0))
@[simp] lemma example3Op_apply (x : ℝ) (ζ : Fin 3 → ℝ) (a : Fin 2 → ℝ) :
    example3Op x ζ a = a 0 * ζ 2 + a 1 * (ζ 0 * Real.log (ζ 0)) := by unfold example3Op; rfl

/-- Coordinate functions `φ_1(x) = x^2`, `φ_2(x) = x`, `φ_3(x) = 1` in Example 3. -/
def example3Basis : Fin 3 → ℝ → ℝ := ![fun x ↦ x ^ 2, fun x ↦ x, fun _ ↦ 1]
@[simp] lemma example3Basis_zero (x : ℝ) : example3Basis 0 x = x ^ 2 := by simp [example3Basis]
@[simp] lemma example3Basis_one (x : ℝ) : example3Basis 1 x = x := by simp [example3Basis]
@[simp] lemma example3Basis_two (x : ℝ) : example3Basis 2 x = 1 := by simp [example3Basis]

/-- ODE right-hand side in Example 3 (`\eqref{xeq12:11}`). -/
def example3ODE (c : Fin 3 → ℝ) (a : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![4 * a 0 * c 0 ^ 2 + a 1 * c 0, 4 * a 0 * c 0 * c 1 + a 1 * c 1,
    a 1 * c 2 + 2 * a 0 * c 0 + a 0 * c 1 ^ 2]
@[simp] lemma example3ODE_zero (c : Fin 3 → ℝ) (a : Fin 2 → ℝ) :
    example3ODE c a 0 = 4 * a 0 * c 0 ^ 2 + a 1 * c 0 := by simp [example3ODE]
@[simp] lemma example3ODE_one (c : Fin 3 → ℝ) (a : Fin 2 → ℝ) :
    example3ODE c a 1 = 4 * a 0 * c 0 * c 1 + a 1 * c 1 := by simp [example3ODE]
@[simp] lemma example3ODE_two (c : Fin 3 → ℝ) (a : Fin 2 → ℝ) :
    example3ODE c a 2 = a 1 * c 2 + 2 * a 0 * c 0 + a 0 * c 1 ^ 2 := by simp [example3ODE]

private lemma example3_contDiff : ∀ k : Fin 3, ContDiff ℝ 2 (example3Basis k)
  | 0 => by simp only [example3Basis]; exact contDiff_id.pow 2
  | 1 => by simp only [example3Basis]; exact contDiff_id
  | 2 => by simp only [example3Basis]; exact contDiff_const

private lemma example3_quad_deriv (c : Fin 3 → ℝ) (ξ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c 0 * s ^ 2 + c 1 * s + c 2) (2 * c 0 * ξ + c 1) ξ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c 0 * s ^ 2) (c 0 * (2 * ξ)) ξ :=
    ((hasDerivAt_pow 2 ξ).const_mul (c 0)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ c 1 * s) (c 1) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (c 1)
  exact ((h1.fun_add h2).add_const (c 2)).congr_deriv (by ring)

private lemma example3_functional_invariant :
    ∀ (c : Fin 3 → ℝ) (a : Fin 2 → ℝ), ∀ x ∈ (Set.univ : Set ℝ),
      example3Op x
        (spatialJetOfFun 2 (fun ξ ↦ Real.exp (∑ k : Fin 3, c k * example3Basis k ξ)) x) a =
        deriv Real.exp (∑ k : Fin 3, c k * example3Basis k x) *
          ∑ k : Fin 3, example3ODE c a k * example3Basis k x := by
  intro c a x _
  let z : ℝ → ℝ := fun ξ ↦ c 0 * ξ ^ 2 + c 1 * ξ + c 2
  have hz_pt : ∀ ξ : ℝ, ∑ k : Fin 3, c k * example3Basis k ξ = z ξ := fun ξ ↦ by
    simp [Fin.sum_univ_three, z]
  simp_rw [hz_pt]
  have hd1 : deriv (fun ξ ↦ Real.exp (z ξ)) =
      fun ξ ↦ (2 * c 0 * ξ + c 1) * Real.exp (z ξ) := funext fun ξ ↦ by
    rw [(example3_quad_deriv c ξ).exp.deriv]; ring
  have hd2 : iteratedDeriv 2 (fun ξ ↦ Real.exp (z ξ)) x =
      (2 * c 0 + (2 * c 0 * x + c 1) ^ 2) * Real.exp (z x) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd1]
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * c 0 * s + c 1) (2 * c 0) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 * c 0)).add_const (c 1)
    rw [(hlin.fun_mul (example3_quad_deriv c x).exp).deriv]; ring
  simp only [example3Op_apply, spatialJetOfFun_apply, Fin.val_zero, Fin.val_two,
    iteratedDeriv_zero, Real.log_exp, Real.deriv_exp, Fin.sum_univ_three,
    example3ODE_zero, example3ODE_one, example3ODE_two,
    example3Basis_zero, example3Basis_one, example3Basis_two]
  rw [hd2]; dsimp only [z]; ring

/-- **Example 3** (autonomous, `\eqref{xeq12:09}`–`\eqref{xeq12:11}`):
`u = exp(ψ_1(t) x^2 + ψ_2(t) x + ψ_3(t))` solves `u_t = a_1 u_{xx} + a_2 u \ln u` whenever `ψ`
solves `\eqref{xeq12:11}`. -/
theorem example3_autonomous {a : Fin 2 → ℝ} {ψ : Fin 3 → ℝ → ℝ} {Ωt : Set ℝ}
    (hODE : SolvesAutonomousODE example3ODE a ψ Ωt) :
    SolvesAutonomousPDE example3Op a
      (functionalSeparableAnsatz Real.exp example3Basis ψ) Set.univ Ωt := by
  have _ := example3_contDiff; rw [solvesAutonomousODE_iff] at hODE
  have h1 : SolvesNonAutonomousODE example3ODE (fun _ ↦ a) ψ Ωt := by
    rw [solvesNonAutonomousODE_iff]; exact hODE
  have h2 := statement4_invariant Real.contDiff_exp example3_functional_invariant h1
  rw [solvesNonAutonomousPDE_iff] at h2; rw [solvesAutonomousPDE_iff]; exact h2

/-- **Example 3** (non-autonomous, `\eqref{xeq12:12}`): `u = exp(ψ_1(t) x^2 + ψ_2(t) x + ψ_3(t))`
solves `u_t = a_1(t) u_{xx} + a_2(t) u \ln u` whenever `ψ` solves `\eqref{xeq12:11}` with `a(t)`. -/
theorem example3_nonautonomous {a : ℝ → Fin 2 → ℝ} {ψ : Fin 3 → ℝ → ℝ} {Ωt : Set ℝ}
    (hODE : SolvesNonAutonomousODE example3ODE a ψ Ωt) :
    SolvesNonAutonomousPDE example3Op a
      (functionalSeparableAnsatz Real.exp example3Basis ψ) Set.univ Ωt :=
  statement4_invariant Real.contDiff_exp example3_functional_invariant hODE

end Papers.arxiv_2405_20474
