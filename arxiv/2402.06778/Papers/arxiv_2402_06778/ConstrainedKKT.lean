module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ola Shorinwa, Mac Schwager, "Distributed
   Quasi-Newton Method for Multi-Agent Optimization", arXiv:2402.06778,
   https://arxiv.org/abs/2402.06778. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2402_06778.MixingAndQuasiNewton

/-!
# Equality-Constrained KKT Equivalence and Local Saddle-Point Schur Solver

Formalizes the equality-constrained distributed optimization problem, Lagrangian and KKT
equivalence, local saddle-point Schur complement solver, and projected inverse-Hessian
operator-norm bound for `arXiv:2402.06778v1` (*Distributed Quasi-Newton Method for Multi-Agent
Optimization*, Ola Shorinwa & Mac Schwager), under standard Lean axioms.

## Main declarations

* **Constrained program & KKT equivalence**: `eqConstrainedProgram`,
  `isFeasible_eqConstrainedProgram_iff`, `hasGradientAt_constrainedLagrangian`,
  `isConstrainedKKT_implies_isMinOn`, `existsUnique_isConstrainedKKT_of_isMinOn`.
* **Local KKT saddle-point solver & projected-inverse bound**: `kktSaddleMatrix`,
  `posDef_kktSchurComplement`, `kktSchurStep`, `existsUnique_isLocalKKTStep`, `kktProjectedInv`,
  `kktLiftInv`, `kktSchurStep_fst_eq`, `isSymm_kktProjectedInv`, `mul_kktProjectedInv`,
  `kktProjectedInv_mul_transpose`, `mul_kktLiftInv`, `norm_kktProjectedInv_le`.

## Source correspondence

* `sections/distributed_constrained_optimization.tex` (`arXiv:2402.06778v1`):
  `eqConstrainedProgram` (`\label{eq:global_prob_cons}`), `hasGradientAt_constrainedLagrangian`
  (`\label{eq:lagrangian}`), `isConstrainedKKT_implies_isMinOn` /
  `existsUnique_isConstrainedKKT_of_isMinOn` (`\label{eq:KKT_stationarity}`–
  `\label{eq:root_finding_problem}`), and `kktSchurStep`
  (`\label{eq:dis_newton_update_direction}`).

## Formalization notes

None (builds on `Defs.lean` and `MixingAndQuasiNewton.lean`).
-/

namespace Papers.arxiv_2402_06778

open scoped InnerProductSpace Matrix

public section

/-! ### Internal Euclidean & Matrix Helpers -/

section Helpers

private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec _ _ _).symm

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin x = x :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec _)

private lemma toEuclideanLin_zero_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    (0 : Matrix m n ℝ).toEuclideanLin x = 0 := by
  rw [map_zero, LinearMap.zero_apply]

private lemma inner_toEuclideanLin_eq {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] (A : Matrix μ κ ℝ) (β : EuclideanSpace ℝ μ)
    (x : EuclideanSpace ℝ κ) :
    ⟪β, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin β, x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change (A *ᵥ x.ofLp) ⬝ᵥ β.ofLp = x.ofLp ⬝ᵥ (Aᵀ *ᵥ β.ofLp)
  rw [dotProduct_comm _ β.ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm]

private lemma inner_transpose_toEuclideanLin_right {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] (A : Matrix μ κ ℝ) (x : EuclideanSpace ℝ κ)
    (β : EuclideanSpace ℝ μ) :
    ⟪x, Aᵀ.toEuclideanLin β⟫_ℝ = ⟪A.toEuclideanLin x, β⟫_ℝ := by
  rw [real_inner_comm, ← inner_toEuclideanLin_eq, real_inner_comm]

end Helpers

/-! ### 1. Constrained Optimization Program, Lagrangian Gradient, and KKT Equivalence -/

section ConstrainedKKT

/-- Equality-constrained multi-agent optimization program `min {∑ i, f i x | A x = b}`
(`eq:global_prob_cons`) cast as an `Optimization.NonlinearProgram`. -/
noncomputable def eqConstrainedProgram {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → EuclideanSpace ℝ κ → ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ κ) μ Empty where
  obj := aggSumObj f
  eqCon j x := (A.toEuclideanLin x - b) j
  ineqCon := Empty.elim

theorem eqConstrainedProgram_def {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → EuclideanSpace ℝ κ → ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ) :
    eqConstrainedProgram f A b =
      ⟨aggSumObj f, fun j x ↦ (A.toEuclideanLin x - b) j, Empty.elim⟩ := (rfl)

@[simp]
theorem eqConstrainedProgram_obj {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → EuclideanSpace ℝ κ → ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ) :
    (eqConstrainedProgram f A b).obj = aggSumObj f := (rfl)

@[simp]
theorem eqConstrainedProgram_eqCon {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → EuclideanSpace ℝ κ → ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (j : μ) (x : EuclideanSpace ℝ κ) :
    (eqConstrainedProgram f A b).eqCon j x = (A.toEuclideanLin x - b) j := (rfl)

@[simp]
theorem eqConstrainedProgram_ineqCon {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → EuclideanSpace ℝ κ → ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (e : Empty) :
    (eqConstrainedProgram f A b).ineqCon e = Empty.elim e := (rfl)

theorem isFeasible_eqConstrainedProgram_iff {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (f : ι → EuclideanSpace ℝ κ → ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (x : EuclideanSpace ℝ κ) :
    (eqConstrainedProgram f A b).IsFeasible x ↔ A.toEuclideanLin x = b := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  refine ⟨fun ⟨h, _⟩ ↦ ?_, fun h ↦ ⟨fun j ↦ by simp [h], fun e ↦ e.elim⟩⟩
  rw [← sub_eq_zero]
  ext j
  simpa using h j

theorem feasibleSet_eqConstrainedProgram {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → EuclideanSpace ℝ κ → ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ) :
    (eqConstrainedProgram f A b).feasibleSet = {x | A.toEuclideanLin x = b} := by
  ext x
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasible_eqConstrainedProgram_iff]
  rfl

/-- Exact gradient of the equality-constrained Lagrangian `L(x, β) = ∑ i, f i x + ⟪β, A x - b⟫`
(`eq:lagrangian`). -/
theorem hasGradientAt_constrainedLagrangian {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (A : Matrix μ κ ℝ) (b β : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ κ) :
    HasGradientAt (constrainedLagrangian f A b β)
      ((∑ i : ι, g i x) + Aᵀ.toEuclideanLin β) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hobj : HasFDerivAt (aggSumObj f) (∑ i : ι, innerSL ℝ (g i x)) x := by
    have heq : aggSumObj f = ∑ i ∈ Finset.univ, f i := by ext z; simp [aggSumObj_def]
    rw [heq]
    simpa only [Finset.sum_apply] using
      HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ (hf i).hasFDerivAt x
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ κ ↦ ⟪β, A.toEuclideanLin y - b⟫_ℝ)
      (innerSL ℝ (Aᵀ.toEuclideanLin β)) x := by
    have heq : (fun y : EuclideanSpace ℝ κ ↦ ⟪β, A.toEuclideanLin y - b⟫_ℝ) =
        fun y ↦ innerSL ℝ (Aᵀ.toEuclideanLin β) y - ⟪β, b⟫_ℝ := by
      ext y
      rw [inner_sub_right, inner_toEuclideanLin_eq]
      rfl
    rw [heq]
    exact (innerSL ℝ (Aᵀ.toEuclideanLin β)).hasFDerivAt.sub_const _
  have hlag : constrainedLagrangian f A b β =
      aggSumObj f + fun y ↦ ⟪β, A.toEuclideanLin y - b⟫_ℝ := by
    ext y; rw [constrainedLagrangian_def]; rfl
  rw [hlag, map_add, map_sum]
  exact hobj.add hlin

/-- First-order KKT sufficiency for the convex equality-constrained problem `eq:global_prob_cons`:
any point `(xStar, βStar)` satisfying `IsConstrainedKKT` is feasible and a global minimizer. -/
theorem isConstrainedKKT_implies_isMinOn {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {A : Matrix μ κ ℝ} {b : EuclideanSpace ℝ μ}
    {xStar : EuclideanSpace ℝ κ} {βStar : EuclideanSpace ℝ μ}
    (hkkt : IsConstrainedKKT g A b xStar βStar) :
    A.toEuclideanLin xStar = b ∧
      IsMinOn (aggSumObj f) {x | A.toEuclideanLin x = b} xStar := by
  rw [isConstrainedKKT_iff] at hkkt
  refine ⟨hkkt.2, fun y hy ↦ ?_⟩
  have hy_eq : A.toEuclideanLin y = b := hy
  have hsum_le : aggSumObj f xStar + ⟪∑ i : ι, g i xStar, y - xStar⟫_ℝ ≤ aggSumObj f y := by
    have hpt : ∀ i : ι, f i xStar + ⟪g i xStar, y - xStar⟫_ℝ ≤ f i y := fun i ↦
      (hconv i).add_inner_le_of_hasFDerivAt ((hf i).hasFDerivAt xStar) y
    have hagg := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i
    simpa only [Finset.sum_add_distrib, aggSumObj_def, ← sum_inner] using hagg
  have hstat : ∑ i : ι, g i xStar = -Aᵀ.toEuclideanLin βStar := eq_neg_of_add_eq_zero_left hkkt.1
  have horth : ⟪∑ i : ι, g i xStar, y - xStar⟫_ℝ = 0 := by
    rw [hstat, inner_neg_left, ← inner_toEuclideanLin_eq, map_sub, hy_eq, hkkt.2, sub_self,
      inner_zero_right, neg_zero]
  rw [horth, add_zero] at hsum_le
  exact hsum_le

/-- Necessary and unique KKT multipliers at a global minimizer when `A` has full row rank
(`Function.Injective Aᵀ.mulVec`). -/
theorem existsUnique_isConstrainedKKT_of_isMinOn {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {b : EuclideanSpace ℝ μ} {xStar : EuclideanSpace ℝ κ}
    (hfeas : A.toEuclideanLin xStar = b)
    (hmin : IsMinOn (aggSumObj f) {x | A.toEuclideanLin x = b} xStar) :
    ∃! βStar : EuclideanSpace ℝ μ, IsConstrainedKKT g A b xStar βStar := by
  let P := eqConstrainedProgram f A b
  have hx : P.IsFeasible xStar := (isFeasible_eqConstrainedProgram_iff f A b xStar).mpr hfeas
  have hminP : IsLocalMinOn P.obj P.feasibleSet xStar := by
    rw [eqConstrainedProgram_obj, feasibleSet_eqConstrainedProgram]
    exact hmin.isLocalMinOn
  have hObj_deriv : HasFDerivAt P.obj (∑ i : ι, innerSL ℝ (g i xStar)) xStar := by
    have heq : P.obj = ∑ i ∈ Finset.univ, f i := by ext z; simp [P, aggSumObj_def]
    rw [heq]
    simpa only [Finset.sum_apply] using
      HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ (hf i).hasFDerivAt xStar
  have hEq_clm : ∀ j : μ, ∃ L_j : StrongDual ℝ (EuclideanSpace ℝ κ),
      (∀ x, L_j x = (A.toEuclideanLin x) j) ∧
      ∀ x, HasStrictFDerivAt (P.eqCon j) L_j x := by
    intro j
    let ej : EuclideanSpace ℝ μ := WithLp.toLp 2 fun i ↦ if i = j then 1 else 0
    let L_j : StrongDual ℝ (EuclideanSpace ℝ κ) := innerSL ℝ (Aᵀ.toEuclideanLin ej)
    have hL_j : ∀ x, L_j x = (A.toEuclideanLin x) j := fun x ↦ by
      change ⟪Aᵀ.toEuclideanLin ej, x⟫_ℝ = (A.toEuclideanLin x) j
      rw [← inner_toEuclideanLin_eq, PiLp.inner_apply]
      simp [ej, RCLike.inner_apply]
    refine ⟨L_j, hL_j, fun x ↦ ?_⟩
    have heq : P.eqCon j = fun y ↦ L_j y - b j := by ext y; simp [P, hL_j y]
    rw [heq]
    exact L_j.hasStrictFDerivAt.sub_const (b j)
  have hfderiv_eq : ∀ j : μ, ∀ x : EuclideanSpace ℝ κ,
      fderiv ℝ (P.eqCon j) x = (hEq_clm j).choose := fun j x ↦
    (hEq_clm j).choose_spec.2 x |>.hasFDerivAt.fderiv
  have hEq_strict : ∀ j : μ, HasStrictFDerivAt (P.eqCon j) (fderiv ℝ (P.eqCon j) xStar) xStar :=
    fun j ↦ by rw [hfderiv_eq j xStar]; exact (hEq_clm j).choose_spec.2 xStar
  have hIneq_strict : ∀ e : Empty,
      HasStrictFDerivAt (P.ineqCon e) (fderiv ℝ (P.ineqCon e) xStar) xStar := fun e ↦ e.elim
  have hlicq : P.HasLICQ xStar := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero xStar]
    intro μv lam _ hsum
    refine ⟨funext fun j ↦ ?_, funext fun e ↦ e.elim⟩
    have hsum' : ∑ j : μ, μv j • fderiv ℝ (P.eqCon j) xStar = 0 := by
      simpa using hsum
    let β : EuclideanSpace ℝ μ := WithLp.toLp 2 μv
    have hzero_x : ∀ x : EuclideanSpace ℝ κ, ⟪Aᵀ.toEuclideanLin β, x⟫_ℝ = 0 := fun x ↦ by
      rw [← inner_toEuclideanLin_eq, PiLp.inner_apply]
      have h0 := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ κ) ↦ L x) hsum'
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, zero_apply, hfderiv_eq] at h0
      have h1 : ∑ i : μ, (A.toEuclideanLin x) i * β i = 0 := by
        simpa only [(hEq_clm _).choose_spec.1 x, mul_comm] using h0
      simpa only [β, RCLike.inner_apply, conj_trivial] using h1
    have hAT0 : Aᵀ.toEuclideanLin β = 0 := by
      have hself := hzero_x (Aᵀ.toEuclideanLin β)
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
      exact hself
    have hmul0 : Aᵀ *ᵥ β.ofLp = Aᵀ *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      exact congrArg WithLp.ofLp hAT0
    exact congrFun (hA hmul0) j
  obtain ⟨⟨p1, p2⟩, hkktP, huniqP⟩ := P.existsUnique_isKKTPoint_of_isLocalMinOn_hasLICQ
    hx hminP hObj_deriv.differentiableAt hEq_strict hIneq_strict hlicq
  have hiff : ∀ q1 : μ → ℝ,
      P.IsKKTPoint xStar q1 Empty.elim ↔
        IsConstrainedKKT g A b xStar (-WithLp.toLp 2 q1) := by
    intro q1
    rw [P.isKKTPoint_iff, isConstrainedKKT_iff]
    refine ⟨fun ⟨_, _, _, hstat⟩ ↦ ⟨?_, hfeas⟩, fun ⟨hstat, _⟩ ↦
      ⟨hx, fun e ↦ e.elim, fun e ↦ e.elim, ?_⟩⟩
    · have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)
          ((∑ i : ι, g i xStar) + Aᵀ.toEuclideanLin (-WithLp.toLp 2 q1)) = 0 := by
        ext v
        have hstat_v := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ κ) ↦ L v) hstat
        simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul, zero_apply, hObj_deriv.fderiv, hfderiv_eq,
          (hEq_clm _).choose_spec.1 v, Fintype.sum_empty, sub_zero] at hstat_v
        have hsum_g : (∑ i : ι, (innerSL ℝ (g i xStar)) v) = ⟪∑ i : ι, g i xStar, v⟫_ℝ := by
          rw [sum_inner]; rfl
        have hsum_A : ∑ j : μ, q1 j * (A.toEuclideanLin v) j =
            ⟪Aᵀ.toEuclideanLin (WithLp.toLp 2 q1), v⟫_ℝ := by
          rw [← inner_toEuclideanLin_eq, PiLp.inner_apply]
          simp [RCLike.inner_apply, mul_comm]
        change ⟪(∑ i : ι, g i xStar) + Aᵀ.toEuclideanLin (-WithLp.toLp 2 q1), v⟫_ℝ = 0
        rw [inner_add_left, map_neg, inner_neg_left, ← hsum_g, ← hsum_A]
        linarith
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)).injective
        (by simpa using hdual)
    · ext v
      have hstat_v := congrArg (fun u : EuclideanSpace ℝ κ ↦ ⟪u, v⟫_ℝ) hstat
      rw [inner_zero_left, inner_add_left, map_neg, inner_neg_left,
        ← inner_toEuclideanLin_eq] at hstat_v
      simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, zero_apply, hObj_deriv.fderiv, hfderiv_eq,
        (hEq_clm _).choose_spec.1 v, Fintype.sum_empty, sub_zero]
      have hsum_g : (∑ i : ι, (innerSL ℝ (g i xStar)) v) = ⟪∑ i : ι, g i xStar, v⟫_ℝ := by
        rw [sum_inner]; rfl
      have hsum_A : ∑ j : μ, q1 j * (A.toEuclideanLin v) j =
          ⟪WithLp.toLp 2 q1, A.toEuclideanLin v⟫_ℝ := by
        rw [PiLp.inner_apply]
        simp [RCLike.inner_apply, mul_comm]
      rw [hsum_g, hsum_A]
      linarith
  refine ⟨-WithLp.toLp 2 p1,
    (hiff p1).mp (by simpa [Subsingleton.elim p2 Empty.elim] using hkktP),
    fun β' hβ' ↦ ?_⟩
  have hp' : (-β'.ofLp, Empty.elim) = (p1, p2) := huniqP (-β'.ofLp, Empty.elim)
    ((hiff (-β'.ofLp)).mpr (by simpa using hβ'))
  have h1 : -β'.ofLp = p1 := congrArg Prod.fst hp'
  ext j
  exact neg_eq_iff_eq_neg.mp (congrFun h1 j)

end ConstrainedKKT

/-! ### 2. Local KKT Saddle-Point System, Schur Solver, and Projected-Inverse Bounds -/

section LocalKKTSolver

/-- Local KKT saddle-point block matrix `[[B, Aᵀ], [A, 0]]` (`eq:dis_newton_update_direction`). -/
def kktSaddleMatrix {κ μ : Type*} (B : Matrix κ κ ℝ) (A : Matrix μ κ ℝ) :
    Matrix (κ ⊕ μ) (κ ⊕ μ) ℝ :=
  Matrix.fromBlocks B Aᵀ A 0

theorem kktSaddleMatrix_def {κ μ : Type*} (B : Matrix κ κ ℝ) (A : Matrix μ κ ℝ) :
    kktSaddleMatrix B A = Matrix.fromBlocks B Aᵀ A 0 := (rfl)

theorem isSymm_kktSaddleMatrix {κ μ : Type*} {B : Matrix κ κ ℝ} (hB : B.IsSymm)
    (A : Matrix μ κ ℝ) : (kktSaddleMatrix B A).IsSymm := by
  rw [kktSaddleMatrix_def]
  ext (i | i) (j | j) <;> simp [hB.apply]

theorem isLocalKKTStep_iff_kktSaddleMatrix {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (B : Matrix κ κ ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (x v Δx : EuclideanSpace ℝ κ) (β : EuclideanSpace ℝ μ) :
    IsLocalKKTStep B A b x v Δx β ↔
      kktSaddleMatrix B A *ᵥ Sum.elim Δx.ofLp β.ofLp =
        Sum.elim (-v.ofLp) (-(A.toEuclideanLin x - b).ofLp) := by
  rw [isLocalKKTStep_iff, kktSaddleMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : B *ᵥ Δx.ofLp + Aᵀ *ᵥ β.ofLp = -v.ofLp := congrArg WithLp.ofLp h1
    have h2' : A *ᵥ Δx.ofLp = -(A.toEuclideanLin x - b).ofLp := congrArg WithLp.ofLp h2
    ext (i | i) <;> simp [h1', h2']
  · intro h
    refine ⟨WithLp.ofLp_injective 2 ?_, WithLp.ofLp_injective 2 ?_⟩
    · ext i; simpa using congrFun h (Sum.inl i)
    · ext i; simpa using congrFun h (Sum.inr i)

/-- Positive definiteness of the local KKT Schur complement `A * B⁻¹ * Aᵀ` whenever `B` satisfies
spectral bounds and `A` has full row rank (`Function.Injective Aᵀ.mulVec`). -/
theorem posDef_kktSchurComplement {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) :
    (A * B⁻¹ * Aᵀ).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.mul_assoc] using hB.posDef.inv.conjTranspose_mul_mul_same hA

theorem isUnit_kktSaddleMatrix {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) :
    IsUnit (kktSaddleMatrix B A) := by
  let : Invertible B := hB.posDef.isUnit.invertible
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.posDef.isUnit
  have hS : (A * B⁻¹ * Aᵀ).PosDef := posDef_kktSchurComplement hB hA
  have hS_det : IsUnit (A * B⁻¹ * Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  rw [kktSaddleMatrix_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks₁₁]
  refine hB_det.mul ?_
  have hsub : (0 : Matrix μ μ ℝ) - A * ⅟B * Aᵀ = -(A * B⁻¹ * Aᵀ) := by
    rw [zero_sub, Matrix.invOf_eq_nonsing_inv]
  rw [hsub, Matrix.det_neg]
  exact (((IsUnit.neg_iff (1 : ℝ)).mpr isUnit_one).pow (Fintype.card μ)).mul hS_det

/-- Closed-form Schur complement solver `(Δx, β)` for the local KKT saddle-point system
`eq:dis_newton_update_direction`. -/
noncomputable def kktSchurStep {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (B : Matrix κ κ ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (x v : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ × EuclideanSpace ℝ μ :=
  let β : EuclideanSpace ℝ μ :=
    -(A * B⁻¹ * Aᵀ)⁻¹.toEuclideanLin ((A * B⁻¹).toEuclideanLin v - (A.toEuclideanLin x - b))
  let Δx : EuclideanSpace ℝ κ := -B⁻¹.toEuclideanLin (v + Aᵀ.toEuclideanLin β)
  (Δx, β)

theorem kktSchurStep_def {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (B : Matrix κ κ ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (x v : EuclideanSpace ℝ κ) :
    kktSchurStep B A b x v =
      (-B⁻¹.toEuclideanLin (v + Aᵀ.toEuclideanLin
          (-(A * B⁻¹ * Aᵀ)⁻¹.toEuclideanLin
            ((A * B⁻¹).toEuclideanLin v - (A.toEuclideanLin x - b)))),
        -(A * B⁻¹ * Aᵀ)⁻¹.toEuclideanLin
          ((A * B⁻¹).toEuclideanLin v - (A.toEuclideanLin x - b))) := (rfl)

theorem isLocalKKTStep_kktSchurStep {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    (b : EuclideanSpace ℝ μ) (x v : EuclideanSpace ℝ κ) :
    IsLocalKKTStep B A b x v (kktSchurStep B A b x v).1 (kktSchurStep B A b x v).2 := by
  have hB_unit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.posDef.isUnit
  have hS_pos : (A * B⁻¹ * Aᵀ).PosDef := posDef_kktSchurComplement hB hA
  have hS_unit : IsUnit (A * B⁻¹ * Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hS_pos.isUnit
  rw [isLocalKKTStep_iff, kktSchurStep_def]
  set β : EuclideanSpace ℝ μ :=
    -(A * B⁻¹ * Aᵀ)⁻¹.toEuclideanLin ((A * B⁻¹).toEuclideanLin v - (A.toEuclideanLin x - b))
  refine ⟨?_, ?_⟩
  · rw [map_neg, ← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hB_unit,
      toEuclideanLin_one_apply, neg_add, neg_add_cancel_right]
  · rw [map_neg, ← toEuclideanLin_mul_apply, map_add,
      ← toEuclideanLin_mul_apply (A * B⁻¹) Aᵀ]
    have hSβ : (A * B⁻¹ * Aᵀ).toEuclideanLin β =
        -((A * B⁻¹).toEuclideanLin v - (A.toEuclideanLin x - b)) := by
      dsimp only [β]
      rw [map_neg, ← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hS_unit,
        toEuclideanLin_one_apply]
    rw [hSβ]
    abel

theorem isLocalKKTStep_iff_eq_kktSchurStep {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    (b : EuclideanSpace ℝ μ) (x v Δx : EuclideanSpace ℝ κ) (β : EuclideanSpace ℝ μ) :
    IsLocalKKTStep B A b x v Δx β ↔ (Δx, β) = kktSchurStep B A b x v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    have h1 : Δx = (kktSchurStep B A b x v).1 := congrArg Prod.fst h
    have h2 : β = (kktSchurStep B A b x v).2 := congrArg Prod.snd h
    rw [h1, h2]; exact isLocalKKTStep_kktSchurStep hB hA b x v⟩
  have hB_unit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.posDef.isUnit
  have hS_pos : (A * B⁻¹ * Aᵀ).PosDef := posDef_kktSchurComplement hB hA
  have hS_unit : IsUnit (A * B⁻¹ * Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hS_pos.isUnit
  rw [isLocalKKTStep_iff] at h
  have hΔx : Δx = -B⁻¹.toEuclideanLin (v + Aᵀ.toEuclideanLin β) := by
    have h1 := congrArg B⁻¹.toEuclideanLin h.1
    have hadd : B⁻¹.toEuclideanLin (B.toEuclideanLin Δx + Aᵀ.toEuclideanLin β) =
        Δx + B⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin β) := by
      rw [map_add, ← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ hB_unit,
        toEuclideanLin_one_apply]
    rw [hadd, map_neg] at h1
    rw [map_add, neg_add]
    exact eq_sub_of_add_eq h1 |>.trans (by abel)
  have hβ : β = -(A * B⁻¹ * Aᵀ)⁻¹.toEuclideanLin
      ((A * B⁻¹).toEuclideanLin v - (A.toEuclideanLin x - b)) := by
    have h2 := h.2
    rw [hΔx, map_neg, map_add, map_add, ← toEuclideanLin_mul_apply A B⁻¹,
      ← toEuclideanLin_mul_apply A B⁻¹, ← toEuclideanLin_mul_apply (A * B⁻¹) Aᵀ] at h2
    have hS : (A * B⁻¹ * Aᵀ).toEuclideanLin β =
        -((A * B⁻¹).toEuclideanLin v - (A.toEuclideanLin x - b)) := by
      have hneg := congrArg Neg.neg h2
      rw [neg_neg, neg_neg] at hneg
      rw [← hneg]
      abel
    have hinv := congrArg (A * B⁻¹ * Aᵀ)⁻¹.toEuclideanLin hS
    rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ hS_unit, toEuclideanLin_one_apply,
      map_neg] at hinv
    exact hinv
  rw [kktSchurStep_def]
  exact Prod.ext (by rw [hΔx, hβ]) hβ

/-- Existence and uniqueness of the local KKT saddle-point solution `(Δx, β)` realized by
`kktSchurStep`. -/
theorem existsUnique_isLocalKKTStep {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec)
    (b : EuclideanSpace ℝ μ) (x v : EuclideanSpace ℝ κ) :
    ∃! p : EuclideanSpace ℝ κ × EuclideanSpace ℝ μ, IsLocalKKTStep B A b x v p.1 p.2 :=
  ⟨kktSchurStep B A b x v, isLocalKKTStep_kktSchurStep hB hA b x v,
    fun _ hp ↦ (isLocalKKTStep_iff_eq_kktSchurStep hB hA b x v _ _).mp hp⟩

/-- Null-space projected inverse-Hessian operator `B⁻¹ - B⁻¹ Aᵀ (A B⁻¹ Aᵀ)⁻¹ A B⁻¹`. -/
noncomputable def kktProjectedInv {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] (B : Matrix κ κ ℝ) (A : Matrix μ κ ℝ) : Matrix κ κ ℝ :=
  B⁻¹ - B⁻¹ * Aᵀ * (A * B⁻¹ * Aᵀ)⁻¹ * A * B⁻¹

theorem kktProjectedInv_def {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] (B : Matrix κ κ ℝ) (A : Matrix μ κ ℝ) :
    kktProjectedInv B A = B⁻¹ - B⁻¹ * Aᵀ * (A * B⁻¹ * Aᵀ)⁻¹ * A * B⁻¹ := (rfl)

/-- Constraint-lifting operator `B⁻¹ Aᵀ (A B⁻¹ Aᵀ)⁻¹` mapping primal residuals into the
primal update space. -/
noncomputable def kktLiftInv {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] (B : Matrix κ κ ℝ) (A : Matrix μ κ ℝ) : Matrix κ μ ℝ :=
  B⁻¹ * Aᵀ * (A * B⁻¹ * Aᵀ)⁻¹

theorem kktLiftInv_def {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] (B : Matrix κ κ ℝ) (A : Matrix μ κ ℝ) :
    kktLiftInv B A = B⁻¹ * Aᵀ * (A * B⁻¹ * Aᵀ)⁻¹ := (rfl)

/-- Exact decomposition `(kktSchurStep B A b x v).1 = -(kktProjectedInv B A) v -
(kktLiftInv B A) (A x - b)`. -/
theorem kktSchurStep_fst_eq {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (B : Matrix κ κ ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (x v : EuclideanSpace ℝ κ) :
    (kktSchurStep B A b x v).1 =
      -(kktProjectedInv B A).toEuclideanLin v -
        (kktLiftInv B A).toEuclideanLin (A.toEuclideanLin x - b) := by
  rw [kktSchurStep_def, kktProjectedInv_def, kktLiftInv_def]
  simp only [map_sub, map_add, map_neg, LinearMap.sub_apply]
  have hcomb : ∀ z : EuclideanSpace ℝ μ,
      B⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin ((A * B⁻¹ * Aᵀ)⁻¹.toEuclideanLin z)) =
        (B⁻¹ * Aᵀ * (A * B⁻¹ * Aᵀ)⁻¹).toEuclideanLin z := fun z ↦ by
    rw [← toEuclideanLin_mul_apply B⁻¹ Aᵀ, ← toEuclideanLin_mul_apply (B⁻¹ * Aᵀ)]
  rw [hcomb, hcomb, hcomb,
    ← toEuclideanLin_mul_apply (B⁻¹ * Aᵀ * (A * B⁻¹ * Aᵀ)⁻¹) (A * B⁻¹)]
  have hmul : B⁻¹ * Aᵀ * (A * B⁻¹ * Aᵀ)⁻¹ * (A * B⁻¹) =
      B⁻¹ * Aᵀ * (A * B⁻¹ * Aᵀ)⁻¹ * A * B⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [hmul]
  simp only [neg_add, sub_eq_add_neg, neg_neg, add_assoc]

theorem isSymm_kktProjectedInv {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) :
    (kktProjectedInv B A).IsSymm := by
  have hB_sym : B⁻¹.IsSymm := hB.posDef.inv.isHermitian.isSymm
  have hS_sym : (A * (B⁻¹ * Aᵀ))⁻¹.IsSymm := by
    simpa only [Matrix.mul_assoc] using (posDef_kktSchurComplement hB hA).inv.isHermitian.isSymm
  rw [kktProjectedInv_def, Matrix.IsSymm, Matrix.transpose_sub]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hB_sym.eq, Matrix.mul_assoc]
  rw [hS_sym.eq]

theorem mul_kktProjectedInv {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) :
    A * kktProjectedInv B A = 0 := by
  have hS_unit : IsUnit (A * B⁻¹ * Aᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_kktSchurComplement hB hA).isUnit
  rw [kktProjectedInv_def, Matrix.mul_sub]
  have h1 : A * (B⁻¹ * Aᵀ * (A * B⁻¹ * Aᵀ)⁻¹ * A * B⁻¹) = A * B⁻¹ := by
    calc A * (B⁻¹ * Aᵀ * (A * B⁻¹ * Aᵀ)⁻¹ * A * B⁻¹)
        = ((A * B⁻¹ * Aᵀ) * (A * B⁻¹ * Aᵀ)⁻¹) * (A * B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (1 : Matrix μ μ ℝ) * (A * B⁻¹) := by rw [Matrix.mul_nonsing_inv _ hS_unit]
      _ = A * B⁻¹ := Matrix.one_mul _
  rw [h1, sub_self]

theorem kktProjectedInv_mul_transpose {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) :
    kktProjectedInv B A * Aᵀ = 0 := by
  have h := congrArg Matrix.transpose (mul_kktProjectedInv hB hA)
  rwa [Matrix.transpose_mul, Matrix.transpose_zero, (isSymm_kktProjectedInv hB hA).eq] at h

theorem toEuclideanLin_kktProjectedInv_transpose {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) (p : EuclideanSpace ℝ μ) :
    (kktProjectedInv B A).toEuclideanLin (Aᵀ.toEuclideanLin p) = 0 := by
  rw [← toEuclideanLin_mul_apply, kktProjectedInv_mul_transpose hB hA, toEuclideanLin_zero_apply]

theorem mul_kktLiftInv {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) :
    A * kktLiftInv B A = 1 := by
  have hS_unit : IsUnit (A * B⁻¹ * Aᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_kktSchurComplement hB hA).isUnit
  rw [kktLiftInv_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ hS_unit

theorem toEuclideanLin_kktLiftInv {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) (r : EuclideanSpace ℝ μ) :
    A.toEuclideanLin ((kktLiftInv B A).toEuclideanLin r) = r := by
  rw [← toEuclideanLin_mul_apply, mul_kktLiftInv hB hA, toEuclideanLin_one_apply]

theorem kktProjectedInv_action_eq {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    (A : Matrix μ κ ℝ) (u : EuclideanSpace ℝ κ) :
    B.toEuclideanLin ((kktProjectedInv B A).toEuclideanLin u) =
      u - Aᵀ.toEuclideanLin (((A * B⁻¹ * Aᵀ)⁻¹ * A * B⁻¹).toEuclideanLin u) := by
  have hB_unit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.posDef.isUnit
  rw [← toEuclideanLin_mul_apply, kktProjectedInv_def, Matrix.mul_sub,
    Matrix.mul_nonsing_inv _ hB_unit]
  have hmul : B * (B⁻¹ * Aᵀ * (A * B⁻¹ * Aᵀ)⁻¹ * A * B⁻¹) =
      Aᵀ * ((A * B⁻¹ * Aᵀ)⁻¹ * A * B⁻¹) := by
    calc B * (B⁻¹ * Aᵀ * (A * B⁻¹ * Aᵀ)⁻¹ * A * B⁻¹)
        = (B * B⁻¹) * Aᵀ * ((A * B⁻¹ * Aᵀ)⁻¹ * A * B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * ((A * B⁻¹ * Aᵀ)⁻¹ * A * B⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hB_unit, Matrix.one_mul]
  rw [hmul, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply]

/-- Operator-norm bound `‖(kktProjectedInv B A) u‖ ≤ μB⁻¹ * ‖u‖` for `HasSpectralBounds B μB γB`
and full-row-rank `A`. -/
theorem norm_kktProjectedInv_le {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {B : Matrix κ κ ℝ} {μB γB : ℝ} (hB : HasSpectralBounds B μB γB)
    {A : Matrix μ κ ℝ} (hA : Function.Injective Aᵀ.mulVec) (u : EuclideanSpace ℝ κ) :
    ‖(kktProjectedInv B A).toEuclideanLin u‖ ≤ μB⁻¹ * ‖u‖ := by
  let w : EuclideanSpace ℝ κ := (kktProjectedInv B A).toEuclideanLin u
  have hAw : A.toEuclideanLin w = 0 := by
    change A.toEuclideanLin ((kktProjectedInv B A).toEuclideanLin u) = 0
    rw [← toEuclideanLin_mul_apply, mul_kktProjectedInv hB hA, toEuclideanLin_zero_apply]
  have hBw : B.toEuclideanLin w =
      u - Aᵀ.toEuclideanLin (((A * B⁻¹ * Aᵀ)⁻¹ * A * B⁻¹).toEuclideanLin u) :=
    kktProjectedInv_action_eq hB A u
  have hinner_eq : ⟪w, B.toEuclideanLin w⟫_ℝ = ⟪w, u⟫_ℝ := by
    rw [hBw, inner_sub_right, inner_transpose_toEuclideanLin_right, hAw, inner_zero_left,
      sub_zero]
  have hBspec := (hasSpectralBounds_iff B μB γB).mp hB
  have hlo : μB * ‖w‖ ^ 2 ≤ ⟪w, u⟫_ℝ := hinner_eq ▸ (hBspec.2.2.2 w).1
  have hcs : ⟪w, u⟫_ℝ ≤ ‖w‖ * ‖u‖ := real_inner_le_norm w u
  by_cases hw0 : w = 0
  · change ‖w‖ ≤ μB⁻¹ * ‖u‖
    rw [hw0, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hBspec.2.1.le) (norm_nonneg _)
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hμw : μB * ‖w‖ ≤ ‖u‖ := by nlinarith
    change ‖w‖ ≤ μB⁻¹ * ‖u‖
    rw [inv_mul_eq_div, le_div_iff₀ hBspec.2.1]
    linarith


end LocalKKTSolver

end

end Papers.arxiv_2402_06778
