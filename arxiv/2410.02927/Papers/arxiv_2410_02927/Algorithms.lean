module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor González-Tabernero, José Germán
   López-Salas, Manuel Jesús Castro-Díaz, José Antonio García-Rodríguez, "Boundary Treatment for
   High-Order IMEX Runge–Kutta Local Discontinuous Galerkin Schemes for Multidimensional
   Nonlinear Parabolic PDEs", arXiv:2410.02927, https://arxiv.org/abs/2410.02927, DOI:
   https://doi.org/10.1137/23m1612184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02927.FiniteDifferenceStencils
public import Papers.arxiv_2410_02927.IMEXScheme

import Mathlib.Analysis.Calculus.Taylor

/-!
# Numerical Boundary Treatment Algorithms for IMEX Runge–Kutta Schemes

Formalizes Section 4 (`\label{sec:numericalAlgs}`, 509–572) of González-Tabernero et al.
(`arXiv:2410.02927`): `algTaylor` primitives and remainder bounds, Algorithms 1–3
(`\label{alg:algShu}`, `\label{alg:generic1d}`, `\label{alg:generic2d}`, repaired/unrepaired),
equivalences (`alg2_eq_alg1_of_k_two_frozen`, `alg3_eq_alg2_of_y_independent`),
`\mathcal{O}(\tau^k)` stage bounds (`alg1_ux_taylor_isBigO`, `alg2_ux_taylor_isBigO`), PDE/FD bridge
(`alg2_ux_convHeat1DSol_fdForward2_isBigO`), and errata disproofs for `calvo3Tableau`.

## Main declarations

`algTaylor`, `algTaylor_one`, `algTaylor_two`, `algTaylor_moving_iteratedDeriv_sub_isBigO`,
`alg1Stage*`, `alg1_exact_boundary_stage_relation`, `alg2Stage*`, `alg2UnrepairedStageUx`,
`alg2_exact_boundary_stage_relation`, `alg2_eq_alg1_of_k_two_frozen`, `alg3Stage*`,
`alg3UnrepairedStageUx/Uy`, `alg3_exact_boundary_stage_relation`, `alg3_eq_alg2_of_y_independent`,
`exactIMEXStageUx`, `alg1_ux_taylor_isBigO`, `alg2_ux_taylor_isBigO`,
`alg2_ux_convHeat1DSol_fdForward2_isBigO`, `alg2Unrepaired_stage1_limit_ne`,
`alg2Unrepaired_stage1_not_tendsto`, `alg2_stage1_tendsto`, `alg3Unrepaired_stage1_not_tendsto`.

## Source correspondence

`main.tex`: Alg. 1 (`\label{alg:algShu}`, 518–533), Alg. 2
(`\label{alg:generic1d}`, 537–551), Alg. 3 (`\label{alg:generic2d}`, 556–571).

-/

@[expose] public section

open Filter NumericalAnalysis Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2410_02927

private lemma sum_fin_lt_eq_sum_filter {s : ℕ} (i : Fin (s + 1)) (f : Fin (s + 1) → ℝ) :
    (∑ j : Fin i.1, f ⟨j.1, lt_trans j.2 i.2⟩) = ∑ j ∈ Finset.univ.filter (· < i), f j :=
  Finset.sum_bij (fun j _ ↦ ⟨j.1, lt_trans j.2 i.2⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (s + 1) → ℕ) h))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun _ _ ↦ rfl
private lemma sum_filter_le_eq_filter_lt_add {s : ℕ} (i : Fin (s + 1)) (f : Fin (s + 1) → ℝ) :
    (∑ j ∈ Finset.univ.filter (· ≤ i), f j) = (∑ j ∈ Finset.univ.filter (· < i), f j) + f i := by
  have hp : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j; simp [le_iff_eq_or_lt, eq_comm]
  rw [hp, Finset.sum_insert (by simp), add_comm]
private lemma exact_imex_stage_sum_eq {s : ℕ} {T : IMEXButcherTableau (s + 1)}
    (hDIRK : T.IsDIRKExplicit) (u0 τ : ℝ) (ξStage ψStage : Fin (s + 1) → ℝ) (i : Fin (s + 1)) :
    u0 + τ * (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j * ξStage j +
        ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * ψStage j) =
      u0 + τ * (∑ j : Fin (s + 1), T.explicit.matrix i j * ξStage j +
        ∑ j : Fin (s + 1), T.implicit.matrix i j * ψStage j) := by
  have hDE := IMEXButcherTableau.isDIRKExplicit_iff.mp hDIRK
  rw [Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj ↦ by
      rw [ButcherTableau.isExplicit_iff.mp hDE.2 i j
        (le_of_not_gt fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), zero_mul]),
    Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj ↦ by
      rw [ButcherTableau.isDiagonallyImplicit_iff.mp hDE.1 i j
        (lt_of_not_ge fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), zero_mul])]
private lemma isBigO_finset_sum {ι : Type*} {l : Filter ℝ} {g : ℝ → ℝ} (S : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ j ∈ S, f j =O[l] g) : (fun τ ↦ ∑ j ∈ S, f j τ) =O[l] g := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Asymptotics.isBigO_zero g l
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### 1. Taylor-Expansion Primitives -/

/-- Truncated Taylor expansion $\sum_{r=0}^{n-1} \frac{\mathrm{dt}^r}{r!} \mathrm{derivAt}(r)$. -/
noncomputable def algTaylor (n : ℕ) (derivAt : ℕ → ℝ) (dt : ℝ) : ℝ :=
  ∑ r ∈ Finset.range n, ((r.factorial : ℝ)⁻¹ * derivAt r) * dt ^ r
lemma algTaylor_def (n : ℕ) (derivAt : ℕ → ℝ) : algTaylor n derivAt =
    fun dt ↦ ∑ r ∈ Finset.range n, ((r.factorial : ℝ)⁻¹ * derivAt r) * dt ^ r := rfl
@[simp, grind =] lemma algTaylor_apply (n : ℕ) (derivAt : ℕ → ℝ) (dt : ℝ) :
    algTaylor n derivAt dt = ∑ r ∈ Finset.range n, ((r.factorial : ℝ)⁻¹ * derivAt r) * dt ^ r :=
  rfl
/-- Zero-term `algTaylor` vanishes identically. -/
theorem algTaylor_zero (derivAt : ℕ → ℝ) (dt : ℝ) : algTaylor 0 derivAt dt = 0 := by simp
/-- Order-zero truncation `algTaylor 1` evaluates to `derivAt 0`. -/
theorem algTaylor_one (derivAt : ℕ → ℝ) (dt : ℝ) : algTaylor 1 derivAt dt = derivAt 0 := by simp
/-- Order-one truncation `algTaylor 2` evaluates to `derivAt 0 + derivAt 1 * dt`. -/
theorem algTaylor_two (derivAt : ℕ → ℝ) (dt : ℝ) :
    algTaylor 2 derivAt dt = derivAt 0 + derivAt 1 * dt := by simp [Finset.sum_range_succ]
/-- At `dt = 0`, `algTaylor n derivAt 0 = derivAt 0` whenever `1 ≤ n`. -/
theorem algTaylor_at_zero {n : ℕ} (hn : 1 ≤ n) (derivAt : ℕ → ℝ) :
    algTaylor n derivAt 0 = derivAt 0 := by
  cases n with | zero => omega | succ m => rw [algTaylor_apply, Finset.sum_range_succ']; simp
private lemma taylor_moving_bound_of_contDiff {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hf : ContDiff ℝ m f) (t₀ c₁ c₂ : ℝ) : ∃ C : ℝ, ∀ τ : ℝ, |τ| ≤ 1 → |f (t₀ + c₂ * τ) -
      algTaylor m (fun r ↦ iteratedDeriv r f (t₀ + c₁ * τ)) ((c₂ - c₁) * τ)| ≤ C * |τ| ^ m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let R := |c₁| + |c₂| + 1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hf.continuous_iteratedDeriv'
    (n + 1)).norm.continuousOn : ContinuousOn _ (Icc (t₀ - R) (t₀ + R)))
  refine ⟨M / ((n + 1).factorial : ℝ) * |c₂ - c₁| ^ (n + 1), fun τ hτ ↦ ?_⟩
  let x₀ := t₀ + c₁ * τ; let x := t₀ + c₂ * τ
  have hmem : ∀ c : ℝ, |c * τ| ≤ |c| := fun c ↦
    (abs_mul c τ).trans_le (mul_le_of_le_one_right (abs_nonneg c) hτ)
  have hx₀ : x₀ ∈ Icc (t₀ - R) (t₀ + R) :=
    ⟨by linarith [abs_nonneg c₂, (abs_le.mp (hmem c₁)).1],
      by linarith [abs_nonneg c₂, (abs_le.mp (hmem c₁)).2]⟩
  have hx : x ∈ Icc (t₀ - R) (t₀ + R) :=
    ⟨by linarith [abs_nonneg c₁, (abs_le.mp (hmem c₂)).1],
      by linarith [abs_nonneg c₁, (abs_le.mp (hmem c₂)).2]⟩
  rcases eq_or_ne x₀ x with hxx | hxx
  · rw [show (c₂ - c₁) * τ = 0 by dsimp [x₀, x] at hxx; linarith, algTaylor_at_zero (by omega),
      iteratedDeriv_zero]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀
      ⟨by linarith [abs_nonneg c₁, abs_nonneg c₂], by linarith [abs_nonneg c₁, abs_nonneg c₂]⟩)
    change |f x - f x₀| ≤ _; rw [hxx, sub_self, abs_zero]; positivity
  · obtain ⟨x', hx'_mem, hx'_eq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv hxx (hf.contDiffOn (s := uIcc x₀ x))
    have htay : algTaylor (n + 1) (fun r ↦ iteratedDeriv r f x₀) ((c₂ - c₁) * τ) =
        taylorWithinEval f n (uIcc x₀ x) x₀ x := by
      rw [show (c₂ - c₁) * τ = x - x₀ by dsimp [x₀, x]; ring, algTaylor_apply, taylor_within_apply]
      exact Finset.sum_congr rfl fun r hr ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxx) ((hf.of_le (by
          exact_mod_cast le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
            (Nat.le_succ n))).contDiffAt) left_mem_uIcc, smul_eq_mul]; ring
    have hbd : |iteratedDeriv (n + 1) f x'| ≤ M := by
      simpa [Real.norm_eq_abs] using hM x' (uIcc_subset_Icc hx₀ hx (Ioo_subset_Icc_self hx'_mem))
    rw [show t₀ + c₂ * τ = x from rfl, show t₀ + c₁ * τ = x₀ from rfl, htay, hx'_eq, abs_div,
      abs_mul, abs_pow, Nat.abs_cast, show x - x₀ = (c₂ - c₁) * τ by dsimp [x₀, x]; ring,
      abs_mul, mul_pow, div_eq_mul_inv]
    calc |iteratedDeriv (n + 1) f x'| * (|c₂ - c₁| ^ (n + 1) * |τ| ^ (n + 1)) *
          ((n + 1).factorial : ℝ)⁻¹
        ≤ M * (|c₂ - c₁| ^ (n + 1) * |τ| ^ (n + 1)) * ((n + 1).factorial : ℝ)⁻¹ := by gcongr
      _ = M / ((n + 1).factorial : ℝ) * |c₂ - c₁| ^ (n + 1) * |τ| ^ (n + 1) := by ring
/-- Taylor remainder estimate `O(τ^m)` for `algTaylor m` around moving basepoint `t₀ + c₁ * τ`. -/
theorem algTaylor_moving_iteratedDeriv_sub_isBigO {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hf : ContDiff ℝ m f) (t₀ c₁ c₂ : ℝ) :
    (fun τ : ℝ ↦ algTaylor m (fun r ↦ iteratedDeriv r f (t₀ + c₁ * τ)) ((c₂ - c₁) * τ) -
      f (t₀ + c₂ * τ)) =O[𝓝 0] (fun τ ↦ τ ^ m) := by
  obtain ⟨C, hC⟩ := taylor_moving_bound_of_contDiff hm hf t₀ c₁ c₂
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hτ
  simpa [Real.norm_eq_abs, abs_sub_comm, abs_pow] using hC τ hτ.le
/-- Taylor remainder estimate `O(τ^m)` for `algTaylor m` around a fixed basepoint `t₀`. -/
theorem algTaylor_iteratedDeriv_sub_isBigO {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hf : ContDiff ℝ m f) (t₀ c : ℝ) : (fun τ : ℝ ↦
      algTaylor m (fun r ↦ iteratedDeriv r f t₀) (c * τ) - f (t₀ + c * τ)) =O[𝓝 0] (· ^ m) := by
  simpa using algTaylor_moving_iteratedDeriv_sub_isBigO hm hf t₀ 0 c

/-! ### 2. Algorithm 1 (`\label{alg:algShu}`) -/

section Algorithm1

variable {s : ℕ} (k : ℕ) (T : IMEXButcherTableau (s + 1)) (uxHat0 : ℝ) (utDeriv0 : ℕ → ℝ)
  (utStage : Fin (s + 1) → ℝ) (uxxDeriv0 ψxDeriv0 : ℕ → ℝ) (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ) (τ : ℝ)

/-- Approximated second spatial derivative $u_{xx}^{n,j}$ in Algorithm 1. -/
noncomputable def alg1StageUxx (j : Fin (s + 1)) : ℝ :=
  algTaylor (k - 1) uxxDeriv0 (T.explicit.nodes j * τ)
lemma alg1StageUxx_def : alg1StageUxx k T uxxDeriv0 τ =
    fun j ↦ algTaylor (k - 1) uxxDeriv0 (T.explicit.nodes j * τ) := rfl
@[simp, grind =] lemma alg1StageUxx_apply (j : Fin (s + 1)) :
    alg1StageUxx k T uxxDeriv0 τ j = algTaylor (k - 1) uxxDeriv0 (T.explicit.nodes j * τ) := rfl
/-- Approximated diffusive spatial derivative $\psi_x^{n,j}$ in Algorithm 1. -/
noncomputable def alg1StagePsix (j : Fin (s + 1)) : ℝ :=
  if j.1 = 0 then ψxDeriv0 0 else algTaylor (k - 1) ψxDeriv0 (T.implicit.nodes j * τ)
lemma alg1StagePsix_def : alg1StagePsix k T ψxDeriv0 τ = fun j ↦
    if j.1 = 0 then ψxDeriv0 0 else algTaylor (k - 1) ψxDeriv0 (T.implicit.nodes j * τ) := rfl
@[simp, grind =] lemma alg1StagePsix_zero : alg1StagePsix k T ψxDeriv0 τ 0 = ψxDeriv0 0 := by
  simp [alg1StagePsix]
@[simp, grind =] lemma alg1StagePsix_apply_pos {j : Fin (s + 1)} (hj : j.1 ≠ 0) :
    alg1StagePsix k T ψxDeriv0 τ j = algTaylor (k - 1) ψxDeriv0 (T.implicit.nodes j * τ) := by
  simp [alg1StagePsix, hj]
/-- Recursively computed boundary spatial derivative $u_x^{n,i}$ in Algorithm 1. -/
noncomputable def alg1StageUx (i : Fin (s + 1)) : ℝ :=
  if i.1 = 0 then uxHat0
  else uxHat0 + τ * (∑ j : Fin i.1, T.explicit.matrix i ⟨j.1, lt_trans j.2 i.2⟩ *
      ξxOp (⟨j.1, lt_trans j.2 i.2⟩ : Fin (s + 1)).1
        (alg1StageUxx k T uxxDeriv0 τ ⟨j.1, lt_trans j.2 i.2⟩)
        (alg1StageUx ⟨j.1, lt_trans j.2 i.2⟩) +
    ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * alg1StagePsix k T ψxDeriv0 τ j)
termination_by i.1
@[simp, grind =] lemma alg1StageUx_zero :
    alg1StageUx k T uxHat0 uxxDeriv0 ψxDeriv0 ξxOp τ 0 = uxHat0 := by rw [alg1StageUx]; simp
theorem alg1StageUx_apply_pos {i : Fin (s + 1)} (hi : i.1 ≠ 0) :
    alg1StageUx k T uxHat0 uxxDeriv0 ψxDeriv0 ξxOp τ i = uxHat0 + τ *
      (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j * ξxOp j.1
        (alg1StageUxx k T uxxDeriv0 τ j) (alg1StageUx k T uxHat0 uxxDeriv0 ψxDeriv0 ξxOp τ j) +
      ∑ j ∈ Finset.univ.filter (· ≤ i),
        T.implicit.matrix i j * alg1StagePsix k T ψxDeriv0 τ j) := by
  conv_lhs => rw [alg1StageUx]
  rw [ite_eq_right hi, sum_fin_lt_eq_sum_filter i (fun j ↦ T.explicit.matrix i j *
    ξxOp j.1 (alg1StageUxx k T uxxDeriv0 τ j) (alg1StageUx k T uxHat0 uxxDeriv0 ψxDeriv0 ξxOp τ j))]
/-- Taylor-approximated boundary state $u_h^{n,i}$ in Algorithm 1. -/
noncomputable def alg1StageUh (i : Fin (s + 1)) : ℝ :=
  if i.1 = 0 then utDeriv0 0 else algTaylor k utDeriv0 (T.explicit.nodes i * τ)
lemma alg1StageUh_def : alg1StageUh k T utDeriv0 τ =
    fun i ↦ if i.1 = 0 then utDeriv0 0 else algTaylor k utDeriv0 (T.explicit.nodes i * τ) := rfl
@[simp, grind =] lemma alg1StageUh_zero : alg1StageUh k T utDeriv0 τ 0 = utDeriv0 0 := by
  simp [alg1StageUh]
@[simp, grind =] lemma alg1StageUh_apply_pos {i : Fin (s + 1)} (hi : i.1 ≠ 0) :
    alg1StageUh k T utDeriv0 τ i = algTaylor k utDeriv0 (T.explicit.nodes i * τ) := by
  simp [alg1StageUh, hi]
/-- Explicit boundary operator evaluation $\xi^{n,i}$ in Algorithm 1. -/
noncomputable def alg1StageXi (i : Fin (s + 1)) : ℝ :=
  ξOp i.1 (alg1StageUx k T uxHat0 uxxDeriv0 ψxDeriv0 ξxOp τ i) (alg1StageUh k T utDeriv0 τ i)
lemma alg1StageXi_def : alg1StageXi k T uxHat0 utDeriv0 uxxDeriv0 ψxDeriv0 ξOp ξxOp τ =
    fun i ↦ ξOp i.1 (alg1StageUx k T uxHat0 uxxDeriv0 ψxDeriv0 ξxOp τ i)
      (alg1StageUh k T utDeriv0 τ i) := rfl
@[simp, grind =] lemma alg1StageXi_apply (i : Fin (s + 1)) :
    alg1StageXi k T uxHat0 utDeriv0 uxxDeriv0 ψxDeriv0 ξOp ξxOp τ i = ξOp i.1
      (alg1StageUx k T uxHat0 uxxDeriv0 ψxDeriv0 ξxOp τ i) (alg1StageUh k T utDeriv0 τ i) := rfl
/-- Boundary stage value $u^{n,i}$ produced by Algorithm 1. -/
noncomputable def alg1StageU (i : Fin (s + 1)) : ℝ :=
  if i.1 = 0 then utDeriv0 0 else utDeriv0 0 + τ * (∑ j ∈ Finset.univ.filter (· < i),
    T.explicit.matrix i j * alg1StageXi k T uxHat0 utDeriv0 uxxDeriv0 ψxDeriv0 ξOp ξxOp τ j +
    ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j *
      (utStage j - alg1StageXi k T uxHat0 utDeriv0 uxxDeriv0 ψxDeriv0 ξOp ξxOp τ j))
lemma alg1StageU_def : alg1StageU k T uxHat0 utDeriv0 utStage uxxDeriv0 ψxDeriv0 ξOp ξxOp τ =
    fun i ↦ if i.1 = 0 then utDeriv0 0 else utDeriv0 0 + τ * (∑ j ∈ Finset.univ.filter (· < i),
      T.explicit.matrix i j * alg1StageXi k T uxHat0 utDeriv0 uxxDeriv0 ψxDeriv0 ξOp ξxOp τ j +
      ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j *
        (utStage j - alg1StageXi k T uxHat0 utDeriv0 uxxDeriv0 ψxDeriv0 ξOp ξxOp τ j)) := rfl
@[simp, grind =] lemma alg1StageU_zero : alg1StageU k T uxHat0 utDeriv0 utStage uxxDeriv0
    ψxDeriv0 ξOp ξxOp τ 0 = utDeriv0 0 := by simp [alg1StageU]
@[simp, grind =] lemma alg1StageU_apply_pos {i : Fin (s + 1)} (hi : i.1 ≠ 0) :
    alg1StageU k T uxHat0 utDeriv0 utStage uxxDeriv0 ψxDeriv0 ξOp ξxOp τ i = utDeriv0 0 + τ *
      (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j *
        alg1StageXi k T uxHat0 utDeriv0 uxxDeriv0 ψxDeriv0 ξOp ξxOp τ j +
      ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j *
        (utStage j - alg1StageXi k T uxHat0 utDeriv0 uxxDeriv0 ψxDeriv0 ξOp ξxOp τ j)) := by
  simp [alg1StageU, hi]
/-- Every positive stage `i ≠ 0` of Algorithm 1 satisfies the exact full-sum IMEX stage equation
when `T.IsDIRKExplicit`. -/
theorem alg1_exact_boundary_stage_relation (hDIRK : T.IsDIRKExplicit) {i : Fin (s + 1)}
    (hi : i.1 ≠ 0) :
    let ξStage := alg1StageXi k T uxHat0 utDeriv0 uxxDeriv0 ψxDeriv0 ξOp ξxOp τ
    alg1StageU k T uxHat0 utDeriv0 utStage uxxDeriv0 ψxDeriv0 ξOp ξxOp τ i = utDeriv0 0 + τ *
      (∑ j : Fin (s + 1), T.explicit.matrix i j * ξStage j +
        ∑ j : Fin (s + 1), T.implicit.matrix i j * (utStage j - ξStage j)) := by
  rw [alg1StageU_apply_pos (hi := hi)]; exact exact_imex_stage_sum_eq hDIRK _ _ _ _ i
end Algorithm1

/-! ### 3. Algorithm 2 (`\label{alg:generic1d}`, Repaired and Unrepaired) -/

section Algorithm2

variable {s : ℕ} (k : ℕ) (T : IMEXButcherTableau (s + 1)) (uxHat0 : ℝ) (utDeriv0 : ℕ → ℝ)
  (utStage uxxHat ψxHat : Fin (s + 1) → ℝ) (ψxDerivPrev : Fin (s + 1) → ℕ → ℝ)
  (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ) (τ : ℝ)

/-- Stagewise Taylor approximation $\psi_x^{n,i}$ expanded from `i - 1` in Algorithm 2. -/
noncomputable def alg2StagePsix (i : Fin (s + 1)) : ℝ :=
  if i.1 = 0 then ψxHat 0 else algTaylor (k - 1)
    (ψxDerivPrev ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)
    ((T.implicit.nodes i - T.implicit.nodes ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) * τ)
lemma alg2StagePsix_def : alg2StagePsix k T ψxHat ψxDerivPrev τ = fun i ↦ if i.1 = 0 then ψxHat 0
    else algTaylor (k - 1) (ψxDerivPrev ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)
      ((T.implicit.nodes i -
        T.implicit.nodes ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) * τ) := rfl
@[simp, grind =] lemma alg2StagePsix_zero : alg2StagePsix k T ψxHat ψxDerivPrev τ 0 = ψxHat 0 := by
  simp [alg2StagePsix]
@[simp, grind =] lemma alg2StagePsix_apply_pos {i : Fin (s + 1)} (hi : i.1 ≠ 0) :
    alg2StagePsix k T ψxHat ψxDerivPrev τ i =
      algTaylor (k - 1) (ψxDerivPrev ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)
        ((T.implicit.nodes i -
          T.implicit.nodes ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) * τ) := by
  simp [alg2StagePsix, hi]
/-- Repaired Algorithm 2 $u_x^{n,i}$ (including $\tau$ on $a_{ii}\psi_x^{n,i}$). -/
noncomputable def alg2StageUx (i : Fin (s + 1)) : ℝ :=
  if i.1 = 0 then uxHat0
  else uxHat0 + τ * (∑ j : Fin i.1, T.explicit.matrix i ⟨j.1, lt_trans j.2 i.2⟩ *
      ξxOp (⟨j.1, lt_trans j.2 i.2⟩ : Fin (s + 1)).1 (uxxHat ⟨j.1, lt_trans j.2 i.2⟩)
        (alg2StageUx ⟨j.1, lt_trans j.2 i.2⟩) +
    ∑ j : Fin i.1, T.implicit.matrix i ⟨j.1, lt_trans j.2 i.2⟩ * ψxHat ⟨j.1, lt_trans j.2 i.2⟩ +
    T.implicit.matrix i i * alg2StagePsix k T ψxHat ψxDerivPrev τ i)
termination_by i.1
@[simp, grind =] lemma alg2StageUx_zero :
    alg2StageUx k T uxHat0 uxxHat ψxHat ψxDerivPrev ξxOp τ 0 = uxHat0 := by rw [alg2StageUx]; simp
theorem alg2StageUx_apply_pos {i : Fin (s + 1)} (hi : i.1 ≠ 0) :
    alg2StageUx k T uxHat0 uxxHat ψxHat ψxDerivPrev ξxOp τ i = uxHat0 + τ *
      (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j *
        ξxOp j.1 (uxxHat j) (alg2StageUx k T uxHat0 uxxHat ψxHat ψxDerivPrev ξxOp τ j) +
      ∑ j ∈ Finset.univ.filter (· < i), T.implicit.matrix i j * ψxHat j +
      T.implicit.matrix i i * alg2StagePsix k T ψxHat ψxDerivPrev τ i) := by
  conv_lhs => rw [alg2StageUx]
  rw [ite_eq_right hi, sum_fin_lt_eq_sum_filter i (fun j ↦ T.explicit.matrix i j *
      ξxOp j.1 (uxxHat j) (alg2StageUx k T uxHat0 uxxHat ψxHat ψxDerivPrev ξxOp τ j)),
    sum_fin_lt_eq_sum_filter i (fun j ↦ T.implicit.matrix i j * ψxHat j)]
/-- Literal unrepaired Algorithm 2 $u_x^{n,i}$ (`main.tex` line 544, missing $\tau$). -/
noncomputable def alg2UnrepairedStageUx (i : Fin (s + 1)) : ℝ :=
  if i.1 = 0 then uxHat0
  else uxHat0 + τ * (∑ j : Fin i.1, T.explicit.matrix i ⟨j.1, lt_trans j.2 i.2⟩ *
      ξxOp (⟨j.1, lt_trans j.2 i.2⟩ : Fin (s + 1)).1 (uxxHat ⟨j.1, lt_trans j.2 i.2⟩)
        (alg2UnrepairedStageUx ⟨j.1, lt_trans j.2 i.2⟩) +
    ∑ j : Fin i.1, T.implicit.matrix i ⟨j.1, lt_trans j.2 i.2⟩ * ψxHat ⟨j.1, lt_trans j.2 i.2⟩) +
    T.implicit.matrix i i * alg2StagePsix k T ψxHat ψxDerivPrev τ i
termination_by i.1
@[simp, grind =] lemma alg2UnrepairedStageUx_zero : alg2UnrepairedStageUx k T uxHat0 uxxHat ψxHat
    ψxDerivPrev ξxOp τ 0 = uxHat0 := by rw [alg2UnrepairedStageUx]; simp
theorem alg2UnrepairedStageUx_apply_pos {i : Fin (s + 1)} (hi : i.1 ≠ 0) :
    alg2UnrepairedStageUx k T uxHat0 uxxHat ψxHat ψxDerivPrev ξxOp τ i = uxHat0 + τ *
      (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j * ξxOp j.1 (uxxHat j)
        (alg2UnrepairedStageUx k T uxHat0 uxxHat ψxHat ψxDerivPrev ξxOp τ j) +
      ∑ j ∈ Finset.univ.filter (· < i), T.implicit.matrix i j * ψxHat j) +
      T.implicit.matrix i i * alg2StagePsix k T ψxHat ψxDerivPrev τ i := by
  conv_lhs => rw [alg2UnrepairedStageUx]
  rw [ite_eq_right hi, sum_fin_lt_eq_sum_filter i (fun j ↦ T.explicit.matrix i j *
      ξxOp j.1 (uxxHat j) (alg2UnrepairedStageUx k T uxHat0 uxxHat ψxHat ψxDerivPrev ξxOp τ j)),
    sum_fin_lt_eq_sum_filter i (fun j ↦ T.implicit.matrix i j * ψxHat j)]
/-- Taylor-approximated boundary state $u_h^{n,i}$ in Repaired Algorithm 2. -/
noncomputable def alg2StageUh (i : Fin (s + 1)) : ℝ := alg1StageUh k T utDeriv0 τ i
lemma alg2StageUh_def : alg2StageUh k T utDeriv0 τ = alg1StageUh k T utDeriv0 τ := rfl
@[simp, grind =] lemma alg2StageUh_apply (i : Fin (s + 1)) :
    alg2StageUh k T utDeriv0 τ i = alg1StageUh k T utDeriv0 τ i := rfl
/-- Explicit operator evaluation $\xi^{n,i}$ in Repaired Algorithm 2. -/
noncomputable def alg2StageXi (i : Fin (s + 1)) : ℝ :=
  ξOp i.1 (alg2StageUx k T uxHat0 uxxHat ψxHat ψxDerivPrev ξxOp τ i) (alg2StageUh k T utDeriv0 τ i)
lemma alg2StageXi_def : alg2StageXi k T uxHat0 utDeriv0 uxxHat ψxHat ψxDerivPrev ξOp ξxOp τ =
    fun i ↦ ξOp i.1 (alg2StageUx k T uxHat0 uxxHat ψxHat ψxDerivPrev ξxOp τ i)
      (alg2StageUh k T utDeriv0 τ i) := rfl
@[simp, grind =] lemma alg2StageXi_apply (i : Fin (s + 1)) :
    alg2StageXi k T uxHat0 utDeriv0 uxxHat ψxHat ψxDerivPrev ξOp ξxOp τ i = ξOp i.1
      (alg2StageUx k T uxHat0 uxxHat ψxHat ψxDerivPrev ξxOp τ i)
      (alg2StageUh k T utDeriv0 τ i) := rfl
/-- Boundary stage value $u^{n,i}$ produced by Repaired Algorithm 2. -/
noncomputable def alg2StageU (i : Fin (s + 1)) : ℝ :=
  if i.1 = 0 then utDeriv0 0 else utDeriv0 0 + τ * (∑ j ∈ Finset.univ.filter (· < i),
    T.explicit.matrix i j * alg2StageXi k T uxHat0 utDeriv0 uxxHat ψxHat ψxDerivPrev ξOp ξxOp τ j +
    ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j *
      (utStage j - alg2StageXi k T uxHat0 utDeriv0 uxxHat ψxHat ψxDerivPrev ξOp ξxOp τ j))
lemma alg2StageU_def : alg2StageU k T uxHat0 utDeriv0 utStage uxxHat ψxHat ψxDerivPrev ξOp ξxOp τ =
    fun i ↦ if i.1 = 0 then utDeriv0 0 else utDeriv0 0 + τ *
      (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j *
        alg2StageXi k T uxHat0 utDeriv0 uxxHat ψxHat ψxDerivPrev ξOp ξxOp τ j +
      ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * (utStage j -
        alg2StageXi k T uxHat0 utDeriv0 uxxHat ψxHat ψxDerivPrev ξOp ξxOp τ j)) := rfl
@[simp, grind =] lemma alg2StageU_zero : alg2StageU k T uxHat0 utDeriv0 utStage uxxHat ψxHat
    ψxDerivPrev ξOp ξxOp τ 0 = utDeriv0 0 := by simp [alg2StageU]
@[simp, grind =] lemma alg2StageU_apply_pos {i : Fin (s + 1)} (hi : i.1 ≠ 0) :
    alg2StageU k T uxHat0 utDeriv0 utStage uxxHat ψxHat ψxDerivPrev ξOp ξxOp τ i = utDeriv0 0 + τ *
      (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j *
        alg2StageXi k T uxHat0 utDeriv0 uxxHat ψxHat ψxDerivPrev ξOp ξxOp τ j +
      ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * (utStage j -
        alg2StageXi k T uxHat0 utDeriv0 uxxHat ψxHat ψxDerivPrev ξOp ξxOp τ j)) := by
  simp [alg2StageU, hi]
/-- Every positive stage `i ≠ 0` of Repaired Algorithm 2 satisfies the exact full-sum IMEX stage
equation when `T.IsDIRKExplicit`. -/
theorem alg2_exact_boundary_stage_relation (hDIRK : T.IsDIRKExplicit) {i : Fin (s + 1)}
    (hi : i.1 ≠ 0) :
    let ξStage := alg2StageXi k T uxHat0 utDeriv0 uxxHat ψxHat ψxDerivPrev ξOp ξxOp τ
    alg2StageU k T uxHat0 utDeriv0 utStage uxxHat ψxHat ψxDerivPrev ξOp ξxOp τ i = utDeriv0 0 + τ *
      (∑ j : Fin (s + 1), T.explicit.matrix i j * ξStage j +
        ∑ j : Fin (s + 1), T.implicit.matrix i j * (utStage j - ξStage j)) := by
  rw [alg2StageU_apply_pos (hi := hi)]; exact exact_imex_stage_sum_eq hDIRK _ _ _ _ i

end Algorithm2

section Algorithm2Equiv

variable {s : ℕ} (T : IMEXButcherTableau (s + 1)) (uxHat0 : ℝ) (utDeriv0 : ℕ → ℝ)
  (utStage uxxHat ψxHat : Fin (s + 1) → ℝ) (ψxDerivPrev : Fin (s + 1) → ℕ → ℝ)
  (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ) (τ : ℝ)

/-- At `k = 2` with frozen spatial derivatives (`uxxHat j = uxxDeriv0 0`, `ψxHat j = ψxDeriv0 0`,
`ψxDerivPrev j 0 = ψxDeriv0 0`), Repaired Algorithm 2 coincides with Algorithm 1. -/
theorem alg2_eq_alg1_of_k_two_frozen (uxxDeriv0 ψxDeriv0 : ℕ → ℝ)
    (huxx : ∀ j, uxxHat j = uxxDeriv0 0) (hψx : ∀ j, ψxHat j = ψxDeriv0 0)
    (hψxPrev : ∀ j, ψxDerivPrev j 0 = ψxDeriv0 0) (i : Fin (s + 1)) :
    alg2StageUx 2 T uxHat0 uxxHat ψxHat ψxDerivPrev ξxOp τ i =
        alg1StageUx 2 T uxHat0 uxxDeriv0 ψxDeriv0 ξxOp τ i ∧
      alg2StageUh 2 T utDeriv0 τ i = alg1StageUh 2 T utDeriv0 τ i ∧
      alg2StageXi 2 T uxHat0 utDeriv0 uxxHat ψxHat ψxDerivPrev ξOp ξxOp τ i =
        alg1StageXi 2 T uxHat0 utDeriv0 uxxDeriv0 ψxDeriv0 ξOp ξxOp τ i ∧
      alg2StageU 2 T uxHat0 utDeriv0 utStage uxxHat ψxHat ψxDerivPrev ξOp ξxOp τ i =
        alg1StageU 2 T uxHat0 utDeriv0 utStage uxxDeriv0 ψxDeriv0 ξOp ξxOp τ i := by
  have hux : ∀ j : Fin (s + 1), alg2StageUx 2 T uxHat0 uxxHat ψxHat ψxDerivPrev ξxOp τ j =
      alg1StageUx 2 T uxHat0 uxxDeriv0 ψxDeriv0 ξxOp τ j := fun ⟨m, hm⟩ ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · change alg2StageUx _ _ _ _ _ _ _ _ 0 = alg1StageUx _ _ _ _ _ _ _ 0; simp
      · rw [alg2StageUx_apply_pos (hi := hm0), alg1StageUx_apply_pos (hi := hm0), add_assoc]
        congr 2; congr 1
        · exact Finset.sum_congr rfl fun r hr ↦ by rw [huxx r, ih r.1
            (Finset.mem_filter.mp hr).2 r.2, alg1StageUxx_apply, show 2 - 1 = 1 by rfl,
            algTaylor_one]
        · rw [sum_filter_le_eq_filter_lt_add, alg2StagePsix_apply_pos (hi := hm0),
            alg1StagePsix_apply_pos (hj := hm0), show 2 - 1 = 1 by rfl, algTaylor_one,
            algTaylor_one, hψxPrev]
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rcases eq_or_ne r.1 0 with hr0 | hr0
          · rw [show r = 0 from Fin.ext hr0, alg1StagePsix_zero, hψx]
          · rw [alg1StagePsix_apply_pos (hj := hr0), show 2 - 1 = 1 by rfl, algTaylor_one, hψx]
  have hxi : ∀ j : Fin (s + 1), alg2StageXi 2 T uxHat0 utDeriv0 uxxHat ψxHat ψxDerivPrev ξOp
      ξxOp τ j = alg1StageXi 2 T uxHat0 utDeriv0 uxxDeriv0 ψxDeriv0 ξOp ξxOp τ j := fun j ↦ by
    simp [alg2StageXi_apply, alg1StageXi_apply, hux j]
  refine ⟨hux i, rfl, hxi i, ?_⟩
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · rw [show i = 0 from Fin.ext hi0, alg2StageU_zero, alg1StageU_zero]
  · rw [alg2StageU_apply_pos (hi := hi0), alg1StageU_apply_pos (hi := hi0)]; simp only [hxi]
end Algorithm2Equiv

/-! ### 4. Algorithm 3 (`\label{alg:generic2d}`, Repaired and Unrepaired) -/

section Algorithm3

variable {s : ℕ} (k : ℕ) (T : IMEXButcherTableau (s + 1)) (uxHat0 uyHat0 : ℝ) (utDeriv0 : ℕ → ℝ)
  (utStage uxxHat uyxHat uxyHat uyyHat ψxHat ψyHat : Fin (s + 1) → ℝ)
  (ψxDerivPrev ψyDerivPrev : Fin (s + 1) → ℕ → ℝ) (ξOp ξxOp ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ) (τ : ℝ)

/-- Recursively computed $x$-derivative $u_x^{n,i}$ in Repaired Algorithm 3. -/
noncomputable def alg3StageUx (i : Fin (s + 1)) : ℝ :=
  if i.1 = 0 then uxHat0
  else uxHat0 + τ * (∑ j : Fin i.1, T.explicit.matrix i ⟨j.1, lt_trans j.2 i.2⟩ *
      ξxOp (⟨j.1, lt_trans j.2 i.2⟩ : Fin (s + 1)).1 (uxxHat ⟨j.1, lt_trans j.2 i.2⟩)
        (uyxHat ⟨j.1, lt_trans j.2 i.2⟩) (alg3StageUx ⟨j.1, lt_trans j.2 i.2⟩) +
    ∑ j : Fin i.1, T.implicit.matrix i ⟨j.1, lt_trans j.2 i.2⟩ * ψxHat ⟨j.1, lt_trans j.2 i.2⟩ +
    T.implicit.matrix i i * alg2StagePsix k T ψxHat ψxDerivPrev τ i)
termination_by i.1
@[simp, grind =] lemma alg3StageUx_zero :
    alg3StageUx k T uxHat0 uxxHat uyxHat ψxHat ψxDerivPrev ξxOp τ 0 = uxHat0 := by
  rw [alg3StageUx]; simp
theorem alg3StageUx_apply_pos {i : Fin (s + 1)} (hi : i.1 ≠ 0) :
    alg3StageUx k T uxHat0 uxxHat uyxHat ψxHat ψxDerivPrev ξxOp τ i = uxHat0 + τ *
      (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j * ξxOp j.1 (uxxHat j) (uyxHat j)
        (alg3StageUx k T uxHat0 uxxHat uyxHat ψxHat ψxDerivPrev ξxOp τ j) +
      ∑ j ∈ Finset.univ.filter (· < i), T.implicit.matrix i j * ψxHat j +
      T.implicit.matrix i i * alg2StagePsix k T ψxHat ψxDerivPrev τ i) := by
  conv_lhs => rw [alg3StageUx]
  rw [ite_eq_right hi, sum_fin_lt_eq_sum_filter i (fun j ↦ T.explicit.matrix i j * ξxOp j.1
    (uxxHat j) (uyxHat j) (alg3StageUx k T uxHat0 uxxHat uyxHat ψxHat ψxDerivPrev ξxOp τ j)),
    sum_fin_lt_eq_sum_filter i (fun j ↦ T.implicit.matrix i j * ψxHat j)]
/-- Recursively computed $y$-derivative $u_y^{n,i}$ in Repaired Algorithm 3. -/
noncomputable def alg3StageUy (i : Fin (s + 1)) : ℝ :=
  alg3StageUx k T uyHat0 uxyHat uyyHat ψyHat ψyDerivPrev ξyOp τ i
lemma alg3StageUy_def : alg3StageUy k T uyHat0 uxyHat uyyHat ψyHat ψyDerivPrev ξyOp τ =
    alg3StageUx k T uyHat0 uxyHat uyyHat ψyHat ψyDerivPrev ξyOp τ := rfl
@[simp, grind =] lemma alg3StageUy_zero : alg3StageUy k T uyHat0 uxyHat uyyHat ψyHat
    ψyDerivPrev ξyOp τ 0 = uyHat0 := alg3StageUx_zero k T uyHat0 uxyHat uyyHat ψyHat
  ψyDerivPrev ξyOp τ
/-- Literal unrepaired Algorithm 3 $x$-derivative $u_x^{n,i}$ (`main.tex` line 562). -/
noncomputable def alg3UnrepairedStageUx (i : Fin (s + 1)) : ℝ :=
  if i.1 = 0 then uxHat0
  else uxHat0 + τ * (∑ j : Fin i.1, T.explicit.matrix i ⟨j.1, lt_trans j.2 i.2⟩ *
      ξxOp (⟨j.1, lt_trans j.2 i.2⟩ : Fin (s + 1)).1 (uxxHat ⟨j.1, lt_trans j.2 i.2⟩)
        (uyxHat ⟨j.1, lt_trans j.2 i.2⟩) (alg3UnrepairedStageUx ⟨j.1, lt_trans j.2 i.2⟩) +
    ∑ j : Fin i.1, T.implicit.matrix i ⟨j.1, lt_trans j.2 i.2⟩ * ψxHat ⟨j.1, lt_trans j.2 i.2⟩) +
    T.implicit.matrix i i * alg2StagePsix k T ψxHat ψxDerivPrev τ i
termination_by i.1
@[simp, grind =] lemma alg3UnrepairedStageUx_zero :
    alg3UnrepairedStageUx k T uxHat0 uxxHat uyxHat ψxHat ψxDerivPrev ξxOp τ 0 = uxHat0 := by
  rw [alg3UnrepairedStageUx]; simp
theorem alg3UnrepairedStageUx_apply_pos {i : Fin (s + 1)} (hi : i.1 ≠ 0) :
    alg3UnrepairedStageUx k T uxHat0 uxxHat uyxHat ψxHat ψxDerivPrev ξxOp τ i = uxHat0 + τ *
      (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j * ξxOp j.1 (uxxHat j) (uyxHat j)
        (alg3UnrepairedStageUx k T uxHat0 uxxHat uyxHat ψxHat ψxDerivPrev ξxOp τ j) +
      ∑ j ∈ Finset.univ.filter (· < i), T.implicit.matrix i j * ψxHat j) +
      T.implicit.matrix i i * alg2StagePsix k T ψxHat ψxDerivPrev τ i := by
  conv_lhs => rw [alg3UnrepairedStageUx]
  rw [ite_eq_right hi, sum_fin_lt_eq_sum_filter i (fun j ↦ T.explicit.matrix i j *
      ξxOp j.1 (uxxHat j) (uyxHat j)
        (alg3UnrepairedStageUx k T uxHat0 uxxHat uyxHat ψxHat ψxDerivPrev ξxOp τ j)),
    sum_fin_lt_eq_sum_filter i (fun j ↦ T.implicit.matrix i j * ψxHat j)]
/-- Literal unrepaired Algorithm 3 $y$-derivative $u_y^{n,i}$ (`main.tex` line 564). -/
noncomputable def alg3UnrepairedStageUy (i : Fin (s + 1)) : ℝ :=
  alg3UnrepairedStageUx k T uyHat0 uxyHat uyyHat ψyHat ψyDerivPrev ξyOp τ i
lemma alg3UnrepairedStageUy_def :
    alg3UnrepairedStageUy k T uyHat0 uxyHat uyyHat ψyHat ψyDerivPrev ξyOp τ =
      alg3UnrepairedStageUx k T uyHat0 uxyHat uyyHat ψyHat ψyDerivPrev ξyOp τ := rfl
@[simp, grind =] lemma alg3UnrepairedStageUy_zero :
    alg3UnrepairedStageUy k T uyHat0 uxyHat uyyHat ψyHat ψyDerivPrev ξyOp τ 0 = uyHat0 :=
  alg3UnrepairedStageUx_zero k T uyHat0 uxyHat uyyHat ψyHat ψyDerivPrev ξyOp τ
/-- Taylor-approximated boundary state $u_h^{n,i}$ in Repaired Algorithm 3. -/
noncomputable def alg3StageUh (i : Fin (s + 1)) : ℝ := alg1StageUh k T utDeriv0 τ i
lemma alg3StageUh_def : alg3StageUh k T utDeriv0 τ = alg1StageUh k T utDeriv0 τ := rfl
@[simp, grind =] lemma alg3StageUh_apply (i : Fin (s + 1)) :
    alg3StageUh k T utDeriv0 τ i = alg1StageUh k T utDeriv0 τ i := rfl
/-- Explicit boundary operator evaluation $\xi^{n,i}$ in Repaired Algorithm 3. -/
noncomputable def alg3StageXi (i : Fin (s + 1)) : ℝ :=
  ξOp i.1 (alg3StageUx k T uxHat0 uxxHat uyxHat ψxHat ψxDerivPrev ξxOp τ i)
    (alg3StageUy k T uyHat0 uxyHat uyyHat ψyHat ψyDerivPrev ξyOp τ i) (alg3StageUh k T utDeriv0 τ i)
lemma alg3StageXi_def : alg3StageXi k T uxHat0 uyHat0 utDeriv0 uxxHat uyxHat uxyHat uyyHat ψxHat
    ψyHat ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ = fun i ↦ ξOp i.1
      (alg3StageUx k T uxHat0 uxxHat uyxHat ψxHat ψxDerivPrev ξxOp τ i)
      (alg3StageUy k T uyHat0 uxyHat uyyHat ψyHat ψyDerivPrev ξyOp τ i)
      (alg3StageUh k T utDeriv0 τ i) := rfl
@[simp, grind =] lemma alg3StageXi_apply (i : Fin (s + 1)) :
    alg3StageXi k T uxHat0 uyHat0 utDeriv0 uxxHat uyxHat uxyHat uyyHat ψxHat ψyHat
      ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ i = ξOp i.1
        (alg3StageUx k T uxHat0 uxxHat uyxHat ψxHat ψxDerivPrev ξxOp τ i)
        (alg3StageUy k T uyHat0 uxyHat uyyHat ψyHat ψyDerivPrev ξyOp τ i)
        (alg3StageUh k T utDeriv0 τ i) := rfl
/-- Boundary stage value $u^{n,i}$ produced by Repaired Algorithm 3. -/
noncomputable def alg3StageU (i : Fin (s + 1)) : ℝ :=
  if i.1 = 0 then utDeriv0 0 else utDeriv0 0 + τ * (∑ j ∈ Finset.univ.filter (· < i),
    T.explicit.matrix i j * alg3StageXi k T uxHat0 uyHat0 utDeriv0 uxxHat uyxHat uxyHat uyyHat
      ψxHat ψyHat ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ j +
    ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * (utStage j - alg3StageXi k T uxHat0
      uyHat0 utDeriv0 uxxHat uyxHat uxyHat uyyHat ψxHat ψyHat ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp
      τ j))
lemma alg3StageU_def : alg3StageU k T uxHat0 uyHat0 utDeriv0 utStage uxxHat uyxHat uxyHat uyyHat
    ψxHat ψyHat ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ = fun i ↦
      if i.1 = 0 then utDeriv0 0 else utDeriv0 0 + τ * (∑ j ∈ Finset.univ.filter (· < i),
        T.explicit.matrix i j * alg3StageXi k T uxHat0 uyHat0 utDeriv0 uxxHat uyxHat uxyHat uyyHat
          ψxHat ψyHat ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ j +
        ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * (utStage j -
          alg3StageXi k T uxHat0 uyHat0 utDeriv0 uxxHat uyxHat uxyHat uyyHat ψxHat ψyHat
            ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ j)) := rfl
@[simp, grind =] lemma alg3StageU_zero : alg3StageU k T uxHat0 uyHat0 utDeriv0 utStage uxxHat
    uyxHat uxyHat uyyHat ψxHat ψyHat ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ 0 = utDeriv0 0 := by
  simp [alg3StageU]
@[simp, grind =] lemma alg3StageU_apply_pos {i : Fin (s + 1)} (hi : i.1 ≠ 0) :
    alg3StageU k T uxHat0 uyHat0 utDeriv0 utStage uxxHat uyxHat uxyHat uyyHat ψxHat ψyHat
      ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ i = utDeriv0 0 + τ *
        (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j *
          alg3StageXi k T uxHat0 uyHat0 utDeriv0 uxxHat uyxHat uxyHat uyyHat ψxHat ψyHat
            ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ j +
        ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * (utStage j -
          alg3StageXi k T uxHat0 uyHat0 utDeriv0 uxxHat uyxHat uxyHat uyyHat ψxHat ψyHat
            ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ j)) := by simp [alg3StageU, hi]
/-- Every positive stage `i ≠ 0` of Repaired Algorithm 3 satisfies the exact full-sum IMEX stage
equation when `T.IsDIRKExplicit`. -/
theorem alg3_exact_boundary_stage_relation (hDIRK : T.IsDIRKExplicit) {i : Fin (s + 1)}
    (hi : i.1 ≠ 0) :
    let ξStage := alg3StageXi k T uxHat0 uyHat0 utDeriv0 uxxHat uyxHat uxyHat uyyHat
      ψxHat ψyHat ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ
    alg3StageU k T uxHat0 uyHat0 utDeriv0 utStage uxxHat uyxHat uxyHat uyyHat ψxHat ψyHat
      ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ i = utDeriv0 0 + τ *
        (∑ j : Fin (s + 1), T.explicit.matrix i j * ξStage j +
          ∑ j : Fin (s + 1), T.implicit.matrix i j * (utStage j - ξStage j)) := by
  rw [alg3StageU_apply_pos (hi := hi)]; exact exact_imex_stage_sum_eq hDIRK _ _ _ _ i
/-- Dimensional reduction of Repaired Algorithm 3 to Repaired Algorithm 2 when the problem is
`y`-independent. -/
theorem alg3_eq_alg2_of_y_independent (ξOp1D ξxOp1D : ℕ → ℝ → ℝ → ℝ)
    (huy0 : uyHat0 = 0) (huyx : ∀ j, uyxHat j = 0) (hξy : ∀ j a b c, ξyOp j a b c = 0)
    (hψy : ∀ j, ψyHat j = 0) (hψyPrev : ∀ j r, ψyDerivPrev j r = 0)
    (hξx : ∀ j uxx ux, ξxOp j uxx 0 ux = ξxOp1D j uxx ux)
    (hξ : ∀ j ux uh, ξOp j ux 0 uh = ξOp1D j ux uh) (i : Fin (s + 1)) :
    alg3StageUy k T uyHat0 uxyHat uyyHat ψyHat ψyDerivPrev ξyOp τ i = 0 ∧
      alg3StageUx k T uxHat0 uxxHat uyxHat ψxHat ψxDerivPrev ξxOp τ i =
        alg2StageUx k T uxHat0 uxxHat ψxHat ψxDerivPrev ξxOp1D τ i ∧
      alg3StageUh k T utDeriv0 τ i = alg2StageUh k T utDeriv0 τ i ∧
      alg3StageXi k T uxHat0 uyHat0 utDeriv0 uxxHat uyxHat uxyHat uyyHat ψxHat ψyHat
          ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ i =
        alg2StageXi k T uxHat0 utDeriv0 uxxHat ψxHat ψxDerivPrev ξOp1D ξxOp1D τ i ∧
      alg3StageU k T uxHat0 uyHat0 utDeriv0 utStage uxxHat uyxHat uxyHat uyyHat ψxHat ψyHat
          ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ i =
        alg2StageU k T uxHat0 utDeriv0 utStage uxxHat ψxHat ψxDerivPrev ξOp1D ξxOp1D τ i := by
  have huy_eq : ∀ j : Fin (s + 1),
      alg3StageUy k T uyHat0 uxyHat uyyHat ψyHat ψyDerivPrev ξyOp τ j = 0 := fun ⟨m, hm⟩ ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [show (⟨0, hm⟩ : Fin (s + 1)) = 0 from rfl, alg3StageUy_zero, huy0]
    · rw [alg3StageUy, alg3StageUx_apply_pos (hi := hm0), show alg2StagePsix k T ψyHat ψyDerivPrev
        τ ⟨m, hm⟩ = 0 from by rw [alg2StagePsix_apply_pos (hi := hm0)]; simp [hψyPrev]]
      simp [huy0, hξy, hψy]
  have hux_eq : ∀ j : Fin (s + 1), alg3StageUx k T uxHat0 uxxHat uyxHat ψxHat ψxDerivPrev ξxOp τ j =
      alg2StageUx k T uxHat0 uxxHat ψxHat ψxDerivPrev ξxOp1D τ j := fun ⟨m, hm⟩ ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · change alg3StageUx _ _ _ _ _ _ _ _ _ 0 = alg2StageUx _ _ _ _ _ _ _ _ 0; simp
      · rw [alg3StageUx_apply_pos (hi := hm0), alg2StageUx_apply_pos (hi := hm0)]
        congr 4; refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [huyx r, hξx, ih r.1 (Finset.mem_filter.mp hr).2 r.2]
  have hxi_eq : ∀ j : Fin (s + 1), alg3StageXi k T uxHat0 uyHat0 utDeriv0 uxxHat uyxHat uxyHat
      uyyHat ψxHat ψyHat ψxDerivPrev ψyDerivPrev ξOp ξxOp ξyOp τ j =
        alg2StageXi k T uxHat0 utDeriv0 uxxHat ψxHat ψxDerivPrev ξOp1D ξxOp1D τ j := fun j ↦ by
    simp [alg3StageXi_apply, alg2StageXi_apply, huy_eq j, hux_eq j, hξ]
  refine ⟨huy_eq i, hux_eq i, rfl, hxi_eq i, ?_⟩
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · rw [show i = 0 from Fin.ext hi0, alg3StageU_zero, alg2StageU_zero]
  · rw [alg3StageU_apply_pos (hi := hi0), alg2StageU_apply_pos (hi := hi0)]; simp only [hxi_eq]
end Algorithm3

/-! ### 5. Arbitrary-Order $\mathcal{O}(\tau^k)$ Stage Derivative Accuracy -/

section StageAccuracy

/-- Exact differentiated IMEX stage spatial derivative $u_x^{\mathrm{ex},i}(\tau)$. -/
noncomputable def exactIMEXStageUx {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 : ℝ)
    (uxx ψx : ℝ → ℝ) (ξxOp : ℕ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) (i : Fin (s + 1)) : ℝ :=
  if i.1 = 0 then ux0
  else ux0 + τ * (∑ j : Fin i.1, T.explicit.matrix i ⟨j.1, lt_trans j.2 i.2⟩ *
      ξxOp (⟨j.1, lt_trans j.2 i.2⟩ : Fin (s + 1)).1
        (uxx (t₀ + T.explicit.nodes ⟨j.1, lt_trans j.2 i.2⟩ * τ))
        (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ ⟨j.1, lt_trans j.2 i.2⟩) +
    ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * ψx (t₀ + T.implicit.nodes j * τ))
termination_by i.1

@[simp, grind =] lemma exactIMEXStageUx_zero {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 : ℝ)
    (uxx ψx : ℝ → ℝ) (ξxOp : ℕ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) :
    exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ 0 = ux0 := by rw [exactIMEXStageUx]; simp
theorem exactIMEXStageUx_apply_pos {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 : ℝ)
    (uxx ψx : ℝ → ℝ) (ξxOp : ℕ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) {i : Fin (s + 1)} (hi : i.1 ≠ 0) :
    exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ i = ux0 + τ * (∑ j ∈ Finset.univ.filter (· < i),
      T.explicit.matrix i j * ξxOp j.1 (uxx (t₀ + T.explicit.nodes j * τ))
        (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j) +
      ∑ j ∈ Finset.univ.filter (· ≤ i),
        T.implicit.matrix i j * ψx (t₀ + T.implicit.nodes j * τ)) := by
  conv_lhs => rw [exactIMEXStageUx]
  rw [ite_eq_right hi, sum_fin_lt_eq_sum_filter i (fun j ↦ T.explicit.matrix i j *
    ξxOp j.1 (uxx (t₀ + T.explicit.nodes j * τ)) (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j))]

private lemma tendsto_add_mul_zero (t₀ c : ℝ) : Tendsto (fun τ : ℝ ↦ t₀ + c * τ) (𝓝 0) (𝓝 t₀) := by
  simpa using (tendsto_const_nhds (x := t₀)).add
    ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul c)
private lemma continuous_comp_isBigO_one {f : ℝ → ℝ} (hf : Continuous f) (t₀ c : ℝ)
    {l : Filter ℝ} (hl : l ≤ 𝓝 0) : (fun τ ↦ f (t₀ + c * τ)) =O[l] (fun _ ↦ (1 : ℝ)) :=
  (((hf.tendsto t₀).comp (tendsto_add_mul_zero t₀ c)).mono_left hl).isBigO_one ℝ
private lemma tendsto_exactIMEXStageUx_zero {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 : ℝ)
    {uxx ψx : ℝ → ℝ} (huxx : Continuous uxx) (hψx : Continuous ψx) (ξxOp : ℕ → ℝ → ℝ → ℝ)
    (t₀ : ℝ) (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - uxx t₀| < R →
      |a₂ - uxx t₀| < R → |b₁ - ux0| < R → |b₂ - ux0| < R →
      |ξxOp j a₁ b₁ - ξxOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|)) (i : Fin (s + 1)) :
    Tendsto (fun τ ↦ exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ i) (𝓝 0) (𝓝 ux0) := by
  obtain ⟨R, hR, L, hL⟩ := hξx; obtain ⟨m, hm⟩ := i
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · change Tendsto (fun τ ↦ exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ 0) (𝓝 0) (𝓝 ux0); simp
    · let idx : Fin (s + 1) := ⟨m, hm⟩
      have hterm_xi : ∀ j ∈ Finset.univ.filter (· < idx), (fun τ ↦ T.explicit.matrix idx j *
          ξxOp j.1 (uxx (t₀ + T.explicit.nodes j * τ))
            (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j)) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := fun j hj ↦ by
        refine (Asymptotics.isBigO_iff.mpr
          ⟨‖ξxOp j.1 (uxx t₀) ux0‖ + |L| * (R + R), ?_⟩).const_mul_left _
        filter_upwards [((huxx.tendsto t₀).comp (tendsto_add_mul_zero t₀ (T.explicit.nodes j)))
            (Metric.ball_mem_nhds _ hR),
          (ih j.1 (Finset.mem_filter.mp hj).2 j.2) (Metric.ball_mem_nhds _ hR)] with τ h1 h2
        have hlip := (hL j.1 (Nat.lt_succ_iff.mp j.2) _ (uxx t₀) _ ux0 h1 (by simpa using hR) h2
          (by simpa using hR)).trans ((mul_le_mul_of_nonneg_right (le_abs_self L)
            (by positivity)).trans (mul_le_mul_of_nonneg_left (add_le_add h1.le h2.le)
            (abs_nonneg L)))
        simpa using (by simpa using abs_add_le (ξxOp j.1 (uxx t₀) ux0) (ξxOp j.1
          (uxx (t₀ + T.explicit.nodes j * τ)) (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j) -
            ξxOp j.1 (uxx t₀) ux0) : |ξxOp j.1 _ _| ≤ _).trans (add_le_add le_rfl hlip)
      have hmul_O : (fun τ : ℝ ↦ τ * (∑ j ∈ Finset.univ.filter (· < idx), T.explicit.matrix idx j *
            ξxOp j.1 (uxx (t₀ + T.explicit.nodes j * τ))
              (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j) +
          ∑ j ∈ Finset.univ.filter (· ≤ idx), T.implicit.matrix idx j *
            ψx (t₀ + T.implicit.nodes j * τ))) =O[𝓝 0] (fun τ : ℝ ↦ τ) := by
        simpa using (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) (𝓝 0)).mul
          ((isBigO_finset_sum _ _ hterm_xi).add (isBigO_finset_sum _ _ fun j _ ↦
            (continuous_comp_isBigO_one hψx t₀ (T.implicit.nodes j) le_rfl).const_mul_left _))
      refine Tendsto.congr (fun τ ↦ (exactIMEXStageUx_apply_pos T ux0 uxx ψx ξxOp t₀ τ hm0).symm)
        ?_
      simpa using (tendsto_const_nhds (x := ux0)).add
        (hmul_O.trans_tendsto (tendsto_id : Tendsto (fun τ : ℝ ↦ τ) (𝓝 0) (𝓝 0)))
private lemma xiOp_sub_isBigO {l : Filter ℝ} (hl : l ≤ 𝓝 0) {k : ℕ} (hk : 2 ≤ k)
    (ux0 ux0xx : ℝ) {ξxOp : ℕ → ℝ → ℝ → ℝ} {j s : ℕ} (hj : j ≤ s)
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j' ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - ux0xx| < R →
      |a₂ - ux0xx| < R → |b₁ - ux0| < R → |b₂ - ux0| < R →
      |ξxOp j' a₁ b₁ - ξxOp j' a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    {aAlg aEx bAlg bEx : ℝ → ℝ} (haEx : Tendsto aEx (𝓝 0) (𝓝 ux0xx))
    (hbEx : Tendsto bEx (𝓝 0) (𝓝 ux0)) (haO : (fun τ ↦ aAlg τ - aEx τ) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (hbO : (fun τ ↦ bAlg τ - bEx τ) =O[l] (fun τ ↦ τ ^ k)) :
    (fun τ ↦ ξxOp j (aAlg τ) (bAlg τ) - ξxOp j (aEx τ) (bEx τ)) =O[l] (fun τ ↦ τ ^ (k - 1)) := by
  obtain ⟨R, hR, L, hL⟩ := hξx
  have hsub : ∀ {f g : ℝ → ℝ} {m : ℕ} {L' : ℝ}, 1 ≤ m → (fun τ ↦ f τ - g τ) =O[l] (· ^ m) →
      Tendsto g (𝓝 0) (𝓝 L') → Tendsto f l (𝓝 L') := fun {f g m L'} hm hO hg ↦ by
    have h0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
    simpa using (hO.trans_tendsto
      (by simpa [h0] using ((continuous_pow m).tendsto 0).mono_left hl)).add (hg.mono_left hl)
  have hbSucc : (fun τ : ℝ ↦ τ ^ k) =O[l] (fun τ ↦ τ ^ (k - 1)) := (Asymptotics.isBigO_iff.mpr ⟨1,
    by filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
       rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hτ
       rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
         show k = (k - 1) + 1 from (Nat.sub_add_cancel (by omega)).symm, pow_succ, abs_mul]
       exact mul_le_of_le_one_right (abs_nonneg _) hτ.le⟩).mono hl
  obtain ⟨C, hC⟩ := ((haO.norm_left.add (hbO.trans hbSucc).norm_left).const_mul_left |L|).bound
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC, hsub (by omega : 1 ≤ k - 1) haO haEx (Metric.ball_mem_nhds _ hR),
    (haEx.mono_left hl) (Metric.ball_mem_nhds _ hR), hsub (by omega : 1 ≤ k) hbO hbEx
      (Metric.ball_mem_nhds _ hR), (hbEx.mono_left hl) (Metric.ball_mem_nhds _ hR)] with
    τ hCτ h1 h2 h3 h4
  have hlip := (hL j hj _ _ _ _ h1 h2 h3 h4).trans
    (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hCτ
  simp only [Real.norm_eq_abs] at hCτ ⊢; exact hlip.trans hCτ
private lemma imexStageUx_ind_step {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    {l : Filter ℝ} (hl : l ≤ 𝓝 0) (t₀ ux0 : ℝ) {uxx ψx : ℝ → ℝ}
    (huxx : ContDiff ℝ (k - 1) uxx) (hψx : ContDiff ℝ (k - 1) ψx) (ξxOp : ℕ → ℝ → ℝ → ℝ)
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - uxx t₀| < R → |a₂ - uxx t₀| < R →
      |b₁ - ux0| < R → |b₂ - ux0| < R →
      |ξxOp j a₁ b₁ - ξxOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (idx : Fin (s + 1)) (uxxHat uxAlg : ℝ → Fin (s + 1) → ℝ)
    (huxxO : ∀ j < idx, (fun τ ↦ uxxHat τ j - uxx (t₀ + T.explicit.nodes j * τ)) =O[l]
      (fun τ ↦ τ ^ (k - 1)))
    (huxO : ∀ j < idx, (fun τ ↦ uxAlg τ j - exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j) =O[l]
      (fun τ ↦ τ ^ k)) {psiTerm : ℝ → ℝ} (hpsiO : psiTerm =O[l] (fun τ ↦ τ ^ (k - 1))) :
    (fun τ : ℝ ↦ τ * (∑ j ∈ Finset.univ.filter (· < idx), T.explicit.matrix idx j *
        (ξxOp j.1 (uxxHat τ j) (uxAlg τ j) - ξxOp j.1 (uxx (t₀ + T.explicit.nodes j * τ))
          (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j)) + psiTerm τ)) =O[l] (· ^ k) := by
  exact ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) l).mul ((isBigO_finset_sum _ _ fun j hj ↦
    (xiOp_sub_isBigO hl hk ux0 (uxx t₀) (Nat.lt_succ_iff.mp j.2) hξx
      ((huxx.continuous.tendsto t₀).comp (tendsto_add_mul_zero t₀ _))
      (tendsto_exactIMEXStageUx_zero T ux0 huxx.continuous hψx.continuous ξxOp t₀ hξx j)
      (huxxO j (Finset.mem_filter.mp hj).2) (huxO j (Finset.mem_filter.mp hj).2)).const_mul_left
      _).add hpsiO)).congr_right fun τ ↦ by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
/-- Arbitrary-order $\mathcal{O}(\tau^k)$ approximation of `exactIMEXStageUx` by Algorithm 1. -/
theorem alg1_ux_taylor_isBigO {s k : ℕ} (hk : 2 ≤ k) {T : IMEXButcherTableau (s + 1)}
    (hc0 : T.implicit.nodes 0 = 0) (t₀ ux0 : ℝ) {uxx ψx : ℝ → ℝ}
    (huxx : ContDiff ℝ (k - 1) uxx) (hψx : ContDiff ℝ (k - 1) ψx) (ξxOp : ℕ → ℝ → ℝ → ℝ)
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - uxx t₀| < R → |a₂ - uxx t₀| < R →
      |b₁ - ux0| < R → |b₂ - ux0| < R →
      |ξxOp j a₁ b₁ - ξxOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|)) (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg1StageUx k T ux0 (fun r ↦ iteratedDeriv r uxx t₀)
        (fun r ↦ iteratedDeriv r ψx t₀) ξxOp τ i - exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ i)
      =O[𝓝 0] (fun τ ↦ τ ^ k) := by
  have hkm1 : 1 ≤ k - 1 := by omega
  obtain ⟨m, hm⟩ := i
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · change (fun τ ↦ alg1StageUx _ _ _ _ _ _ τ 0 - exactIMEXStageUx _ _ _ _ _ _ τ 0) =O[𝓝 0] _
      simp [Asymptotics.isBigO_zero]
    · let idx : Fin (s + 1) := ⟨m, hm⟩
      have hpsi : (fun τ ↦ ∑ j ∈ Finset.univ.filter (· ≤ idx), T.implicit.matrix idx j *
          (alg1StagePsix k T (fun r ↦ iteratedDeriv r ψx t₀) τ j -
            ψx (t₀ + T.implicit.nodes j * τ))) =O[𝓝 0] (fun τ ↦ τ ^ (k - 1)) :=
        isBigO_finset_sum _ _ fun j _ ↦ by
          rcases eq_or_ne j.1 0 with hj0 | hj0
          · obtain rfl : j = 0 := Fin.ext hj0
            simp [hc0, iteratedDeriv_zero, Asymptotics.isBigO_zero]
          · simpa [alg1StagePsix_apply_pos (hj := hj0)] using
              (algTaylor_iteratedDeriv_sub_isBigO hkm1 hψx t₀
                (T.implicit.nodes j)).const_mul_left _
      refine (imexStageUx_ind_step hk T le_rfl t₀ ux0 huxx hψx ξxOp hξx idx
        (fun τ j ↦ alg1StageUxx k T (fun r ↦ iteratedDeriv r uxx t₀) τ j)
        (fun τ j ↦ alg1StageUx k T ux0 (fun r ↦ iteratedDeriv r uxx t₀)
          (fun r ↦ iteratedDeriv r ψx t₀) ξxOp τ j)
        (fun j _ ↦ by simpa [alg1StageUxx_apply] using
          algTaylor_iteratedDeriv_sub_isBigO hkm1 huxx t₀ (T.explicit.nodes j))
        (fun j hj ↦ ih j.1 hj j.2) hpsi).congr_left fun τ ↦ ?_
      rw [alg1StageUx_apply_pos (hi := hm0), exactIMEXStageUx_apply_pos (hi := hm0)]
      simp only [Finset.sum_sub_distrib, mul_sub]; ring
/-- Arbitrary-order $\mathcal{O}(\tau^k)$ approximation of `exactIMEXStageUx` by Repaired
Algorithm 2 along any filter `l ≤ 𝓝 0`. -/
theorem alg2_ux_taylor_isBigO_of_filter {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    {l : Filter ℝ} (hl : l ≤ 𝓝 0) (t₀ ux0 : ℝ) {uxx ψx : ℝ → ℝ}
    (huxx : ContDiff ℝ (k - 1) uxx) (hψx : ContDiff ℝ (k - 1) ψx)
    (uxxHat ψxHat : ℝ → Fin (s + 1) → ℝ)
    (huxxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uxxHat τ j - uxx (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (hψxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ ψxHat τ j - ψx (t₀ + T.implicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (ξxOp : ℕ → ℝ → ℝ → ℝ)
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - uxx t₀| < R → |a₂ - uxx t₀| < R →
      |b₁ - ux0| < R → |b₂ - ux0| < R →
      |ξxOp j a₁ b₁ - ξxOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|)) (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg2StageUx k T ux0 (uxxHat τ) (ψxHat τ)
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) ξxOp τ i -
      exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ i) =O[l] (fun τ ↦ τ ^ k) := by
  have hkm1 : 1 ≤ k - 1 := by omega
  obtain ⟨m, hm⟩ := i
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · change (fun τ ↦ alg2StageUx _ _ _ _ _ _ _ τ 0 - exactIMEXStageUx _ _ _ _ _ _ τ 0) =O[l] _
      simp [Asymptotics.isBigO_zero]
    · let idx : Fin (s + 1) := ⟨m, hm⟩
      let prev : Fin (s + 1) := ⟨idx.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.2⟩
      have hpsi : (fun τ ↦ ∑ j ∈ Finset.univ.filter (· < idx), T.implicit.matrix idx j *
            (ψxHat τ j - ψx (t₀ + T.implicit.nodes j * τ)) +
          T.implicit.matrix idx idx * (alg2StagePsix k T (ψxHat τ)
            (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) τ idx -
            ψx (t₀ + T.implicit.nodes idx * τ))) =O[l] (fun τ ↦ τ ^ (k - 1)) :=
        (isBigO_finset_sum _ _ fun j _ ↦ (hψxHat j).const_mul_left _).add (by
          simpa [alg2StagePsix_apply_pos (i := idx) (hi := hm0)] using
            ((algTaylor_moving_iteratedDeriv_sub_isBigO hkm1 hψx t₀
              (T.implicit.nodes prev) (T.implicit.nodes idx)).mono hl).const_mul_left _)
      refine (imexStageUx_ind_step hk T hl t₀ ux0 huxx hψx ξxOp hξx idx uxxHat
        (fun τ j ↦ alg2StageUx k T ux0 (uxxHat τ) (ψxHat τ)
          (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) ξxOp τ j)
        (fun j _ ↦ huxxHat j) (fun j hj ↦ ih j.1 hj j.2) hpsi).congr_left fun τ ↦ ?_
      rw [alg2StageUx_apply_pos (hi := hm0), exactIMEXStageUx_apply_pos (hi := hm0),
        sum_filter_le_eq_filter_lt_add idx]
      simp only [Finset.sum_sub_distrib, mul_sub]; ring
/-- Arbitrary-order $\mathcal{O}(\tau^k)$ approximation of `exactIMEXStageUx` by Repaired
Algorithm 2 on exact stagewise interior profiles. -/
theorem alg2_ux_taylor_isBigO {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    (t₀ ux0 : ℝ) {uxx ψx : ℝ → ℝ} (huxx : ContDiff ℝ (k - 1) uxx) (hψx : ContDiff ℝ (k - 1) ψx)
    (ξxOp : ℕ → ℝ → ℝ → ℝ)
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - uxx t₀| < R → |a₂ - uxx t₀| < R →
      |b₁ - ux0| < R → |b₂ - ux0| < R →
      |ξxOp j a₁ b₁ - ξxOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|)) (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg2StageUx k T ux0 (fun j ↦ uxx (t₀ + T.explicit.nodes j * τ))
        (fun j ↦ ψx (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) ξxOp τ i -
      exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ i) =O[𝓝 0] (fun τ ↦ τ ^ k) :=
  alg2_ux_taylor_isBigO_of_filter hk T le_rfl t₀ ux0 huxx hψx _ _
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _) ξxOp hξx i
/-- Arbitrary-order $\mathcal{O}(\tau^k)$ accuracy of $u_h^{n,i}$ for `ContDiff ℝ k u`. -/
theorem alg1_uh_taylor_isBigO {s k : ℕ} (hk : 1 ≤ k) {T : IMEXButcherTableau (s + 1)}
    (hc0 : T.explicit.nodes 0 = 0) (t₀ : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ k u) (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg1StageUh k T (fun r ↦ iteratedDeriv r u t₀) τ i -
      u (t₀ + T.explicit.nodes i * τ)) =O[𝓝 0] (fun τ ↦ τ ^ k) := by
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · obtain rfl : i = 0 := Fin.ext hi0; simp [hc0, iteratedDeriv_zero, Asymptotics.isBigO_zero]
  · simpa [alg1StageUh_apply_pos (hi := hi0)] using
      algTaylor_iteratedDeriv_sub_isBigO hk hu t₀ (T.explicit.nodes i)
private lemma fdForward2_trig_isBigO (x lam : ℝ) (hlam : lam ≠ 0) {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (d2 : ℝ) (hd2 : iteratedDeriv 2 g x = d2) :
    (fun τ : ℝ ↦ fdForward2 (lam * τ) g x - d2) =O[𝓝[≠] 0] (fun τ : ℝ ↦ τ) := by
  have ht : Tendsto (fun τ : ℝ ↦ lam * τ) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨((tendsto_add_mul_zero 0 lam).mono_left nhdsWithin_le_nhds).congr (fun _ ↦ zero_add _),
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun _ h ↦ mul_ne_zero hlam h⟩
  have hO := (fdForward2_sub_iteratedDeriv_two_isBigO hg x).comp_tendsto ht
  rw [hd2] at hO; exact hO.trans ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) _).const_mul_left lam)
private lemma fdForward2_convHeat1D_psix_isBigO (C D x t₀ c lam : ℝ) (hlam : lam ≠ 0) :
    (fun τ ↦ D * fdForward2 (lam * τ)
        (fun x' ↦ deriv (fun y ↦ convHeat1DSol C y (t₀ + c * τ)) x') x -
      D * iteratedDeriv 3 (fun x' ↦ convHeat1DSol C x' (t₀ + c * τ)) x)
      =O[𝓝[≠] 0] (fun τ ↦ τ ^ 1) := by
  have hcos_bd : (fun τ ↦ Real.cos (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one Real.continuous_cos 0 (C * c) nhdsWithin_le_nhds
  have hsin_bd : (fun τ ↦ Real.sin (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one Real.continuous_sin 0 (C * c) nhdsWithin_le_nhds
  have hexp_bd : (fun τ : ℝ ↦ Real.exp (-(t₀ + c * τ))) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
    continuous_comp_isBigO_one (l := 𝓝[≠] 0) (Real.continuous_exp.comp continuous_neg) t₀ c
      nhdsWithin_le_nhds
  refine ((hexp_bd.mul ((hcos_bd.mul (fdForward2_trig_isBigO x lam hlam
      (by fun_prop : ContDiff ℝ 3 (fun x' ↦ Real.cos (x' + C * t₀))) (-Real.cos (x + C * t₀))
      (by rw [congrFun (iteratedDeriv_comp_add_const 2 Real.cos (C * t₀)) x,
        show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_cos]; simp))).sub
    (hsin_bd.mul (fdForward2_trig_isBigO x lam hlam
      (by fun_prop : ContDiff ℝ 3 (fun x' ↦ Real.sin (x' + C * t₀))) (-Real.sin (x + C * t₀))
      (by rw [congrFun (iteratedDeriv_comp_add_const 2 Real.sin (C * t₀)) x,
        show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_sin]; simp))))).const_mul_left
      D).congr (fun τ ↦ ?_) (fun τ ↦ by simp)
  have hd : ∀ x' : ℝ, deriv (fun y ↦ convHeat1DSol C y (t₀ + c * τ)) x' =
      Real.exp (-(t₀ + c * τ)) * Real.cos (x' + C * (t₀ + c * τ)) := fun x' ↦
    deriv_x_convHeat1DSol C x' (t₀ + c * τ)
  have h3 : iteratedDeriv 3 (fun x' ↦ convHeat1DSol C x' (t₀ + c * τ)) x =
      Real.exp (-(t₀ + c * τ)) * (-Real.cos (x + C * (t₀ + c * τ))) := by
    simpa [mul_neg] using iteratedDeriv_odd_x_convHeat1DSol C 1 x (t₀ + c * τ)
  have hsp : ∀ x' : ℝ, Real.cos (x' + C * (t₀ + c * τ)) = Real.cos (C * c * τ) *
      Real.cos (x' + C * t₀) - Real.sin (C * c * τ) * Real.sin (x' + C * t₀) := fun x' ↦ by
    rw [show x' + C * (t₀ + c * τ) = (x' + C * t₀) + C * c * τ by ring, Real.cos_add]; ring
  simp_rw [fdForward2_apply, hd, h3, hsp]; ring
/-- Finite-difference and PDE bridge for Repaired Algorithm 2 at `k = 2` on
`convHeat1DSol C` using `fdForward2` for $u_{xxx}$. -/
theorem alg2_ux_convHeat1DSol_fdForward2_isBigO {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (C D x t₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (i : Fin (s + 1)) :
    let u := convHeat1DSol C
    let ux0 := deriv (fun x' ↦ u x' t₀) x
    let uxx : ℝ → ℝ := fun t ↦ iteratedDeriv 2 (fun x' ↦ u x' t) x
    let ψx : ℝ → ℝ := fun t ↦ D * iteratedDeriv 3 (fun x' ↦ u x' t) x
    let ξxOp : ℕ → ℝ → ℝ → ℝ := fun _ uxxVal uxVal ↦ C * uxxVal + (D - 1) * uxVal
    let ψxFD : ℝ → Fin (s + 1) → ℝ := fun τ j ↦ D * fdForward2 (lam * τ)
      (fun x' ↦ deriv (fun y ↦ u y (t₀ + T.implicit.nodes j * τ)) x') x
    (fun τ : ℝ ↦ alg2StageUx 2 T ux0 (fun j ↦ uxx (t₀ + T.explicit.nodes j * τ)) (ψxFD τ)
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) ξxOp τ i -
      exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ i) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 2) := by
  intro u ux0 uxx ψx ξxOp ψxFD
  have huxx : uxx = fun t ↦ -(Real.exp (-t) * Real.sin (x + C * t)) := by
    ext t; dsimp only [uxx, u]
    rw [iteratedDeriv_two_x_convHeat1DSol C x t, convHeat1DSol_apply]
  have hψx : ψx = fun t ↦ D * (-(Real.exp (-t) * Real.cos (x + C * t))) := by
    ext t
    simpa [ψx, u] using congrArg (D * ·) (iteratedDeriv_odd_x_convHeat1DSol C 1 x t)
  exact alg2_ux_taylor_isBigO_of_filter (k := 2) (by norm_num) T nhdsWithin_le_nhds t₀ ux0
    ((by rw [huxx]; fun_prop : ContDiff ℝ 1 uxx).of_le (by norm_num))
    ((by rw [hψx]; fun_prop : ContDiff ℝ 1 ψx).of_le (by norm_num))
    (fun τ j ↦ uxx (t₀ + T.explicit.nodes j * τ)) ψxFD
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun j ↦ fdForward2_convHeat1D_psix_isBigO C D x t₀ (T.implicit.nodes j) lam hlam) ξxOp
    ⟨1, zero_lt_one, max |C| |D - 1|, fun _ _ a₁ a₂ b₁ b₂ _ _ _ _ ↦ by
      dsimp [ξxOp]
      rw [show C * a₁ + (D - 1) * b₁ - (C * a₂ + (D - 1) * b₂) =
        C * (a₁ - a₂) + (D - 1) * (b₁ - b₂) by ring]
      calc |C * (a₁ - a₂) + (D - 1) * (b₁ - b₂)| ≤ |C| * |a₁ - a₂| + |D - 1| * |b₁ - b₂| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ max |C| |D - 1| * (|a₁ - a₂| + |b₁ - b₂|) := by
            rw [mul_add]; gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]⟩ i
end StageAccuracy

/-! ### 6. Source Discrepancy Disproofs on `calvo3Tableau` -/

section ErrataDisproofs

private lemma tendsto_affine_add_const (a b c : ℝ) :
    Tendsto (fun τ : ℝ ↦ a + τ * b + c) (𝓝 0) (𝓝 (a + c)) := by
  simpa using ((tendsto_const_nhds (x := a)).add
    ((tendsto_id : Tendsto (fun τ : ℝ ↦ τ) (𝓝 0) (𝓝 0)).mul_const b)).add_const c
/-- Stage `1` of literal `alg2UnrepairedStageUx` on `convHeat1DSol 0.1` (`C = 0.1, D = 2`) with
`calvo3Tableau` (`k = 2`) converges as `τ → 0` to
`u_x(x, t) + dirk3Nu * (2 * iteratedDeriv 3 u(·, t) x)`. -/
theorem alg2Unrepaired_stage1_tendsto (x t : ℝ) :
    let u := convHeat1DSol 0.1
    let ux0 := deriv (fun x' ↦ u x' t) x
    let ψx : ℝ → ℝ := fun t' ↦ 2 * iteratedDeriv 3 (fun x' ↦ u x' t') x
    Tendsto (fun τ ↦ alg2UnrepairedStageUx 2 calvo3Tableau ux0
        (fun j ↦ iteratedDeriv 2 (fun x' ↦ u x' (t + calvo3Tableau.explicit.nodes j * τ)) x)
        (fun j ↦ ψx (t + calvo3Tableau.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψx (t + calvo3Tableau.implicit.nodes j * τ))
        (fun _ uxxVal uxVal ↦ 0.1 * uxxVal + (2 - 1) * uxVal) τ 1)
      (𝓝 0) (𝓝 (ux0 + dirk3Nu * ψx t)) := by
  intro u ux0 ψx
  refine (tendsto_affine_add_const ux0 (dirk3Nu * (0.1 * iteratedDeriv 2 (fun x' ↦ u x' t) x +
    (2 - 1) * ux0)) (dirk3Nu * ψx t)).congr fun τ ↦ ?_
  rw [alg2UnrepairedStageUx_apply_pos (hi := by decide),
    show Finset.univ.filter (· < (1 : Fin 4)) = {0} by decide]
  simp [Finset.sum_singleton, show 2 - 1 = 1 by rfl]
/-- Whenever `Real.cos (x + 0.1 * t) ≠ 0`, the `τ → 0` limit of `alg2UnrepairedStageUx ... 1`
on `convHeat1DSol 0.1` (`C = 0.1, D = 2`) differs from `u_x(x, t)` by
`dirk3Nu * (2 * iteratedDeriv 3 u(·, t) x) ≠ 0`. -/
theorem alg2Unrepaired_stage1_limit_ne {x t : ℝ} (hcos : Real.cos (x + 0.1 * t) ≠ 0) :
    let u := convHeat1DSol 0.1
    deriv (fun x' ↦ u x' t) x + dirk3Nu * (2 * iteratedDeriv 3 (fun x' ↦ u x' t) x) ≠
      deriv (fun x' ↦ u x' t) x := by
  intro u h
  have hzero : dirk3Nu * (2 * iteratedDeriv 3 (fun x' ↦ u x' t) x) = 0 := by linarith
  have h3 : iteratedDeriv 3 (fun x' ↦ u x' t) x = -(Real.exp (-t) * Real.cos (x + 0.1 * t)) := by
    simpa [u] using iteratedDeriv_odd_x_convHeat1DSol 0.1 1 x t
  have hpsi : 2 * iteratedDeriv 3 (fun x' ↦ u x' t) x ≠ 0 := by
    rw [h3]
    exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr (mul_ne_zero (Real.exp_ne_zero _) hcos))
  exact absurd (mul_eq_zero.mp hzero) (by push Not; exact ⟨dirk3Nu_pos.ne', hpsi⟩)
/-- **Source erratum disproof (`alg:generic1d`, line 544)**: on `convHeat1DSol 0.1` (`C = 0.1`,
`D = 2`) with `calvo3Tableau`, literal `alg2UnrepairedStageUx` fails to converge to `u_x(x, t)`
as `τ → 0` whenever `Real.cos (x + 0.1 * t) ≠ 0` (`x = 1, t = 0` via `Real.cos_one_pos`). -/
theorem alg2Unrepaired_stage1_not_tendsto {x t : ℝ} (hcos : Real.cos (x + 0.1 * t) ≠ 0) :
    let u := convHeat1DSol 0.1
    let ux0 := deriv (fun x' ↦ u x' t) x
    let ψx : ℝ → ℝ := fun t' ↦ 2 * iteratedDeriv 3 (fun x' ↦ u x' t') x
    ¬ Tendsto (fun τ ↦ alg2UnrepairedStageUx 2 calvo3Tableau ux0
        (fun j ↦ iteratedDeriv 2 (fun x' ↦ u x' (t + calvo3Tableau.explicit.nodes j * τ)) x)
        (fun j ↦ ψx (t + calvo3Tableau.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψx (t + calvo3Tableau.implicit.nodes j * τ))
        (fun _ uxxVal uxVal ↦ 0.1 * uxxVal + (2 - 1) * uxVal) τ 1) (𝓝 0) (𝓝 ux0) := fun hlim ↦
  alg2Unrepaired_stage1_limit_ne hcos (tendsto_nhds_unique (alg2Unrepaired_stage1_tendsto x t) hlim)
/-- Repaired `alg2StageUx` converges to `u_x(x, t)` as `τ → 0` on `convHeat1DSol 0.1`. -/
theorem alg2_stage1_tendsto (x t : ℝ) :
    let u := convHeat1DSol 0.1
    let ux0 := deriv (fun x' ↦ u x' t) x
    let ψx : ℝ → ℝ := fun t' ↦ 2 * iteratedDeriv 3 (fun x' ↦ u x' t') x
    Tendsto (fun τ ↦ alg2StageUx 2 calvo3Tableau ux0
        (fun j ↦ iteratedDeriv 2 (fun x' ↦ u x' (t + calvo3Tableau.explicit.nodes j * τ)) x)
        (fun j ↦ ψx (t + calvo3Tableau.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψx (t + calvo3Tableau.implicit.nodes j * τ))
        (fun _ uxxVal uxVal ↦ 0.1 * uxxVal + (2 - 1) * uxVal) τ 1) (𝓝 0) (𝓝 ux0) := by
  intro u ux0 ψx; rw [← add_zero ux0]
  refine (tendsto_affine_add_const ux0 (dirk3Nu * (0.1 * iteratedDeriv 2
      (fun x' ↦ u x' t) x + (2 - 1) * ux0) + dirk3Nu * ψx t) 0).congr fun τ ↦ ?_
  rw [alg2StageUx_apply_pos (hi := by decide),
    show Finset.univ.filter (· < (1 : Fin 4)) = {0} by decide]
  simp [Finset.sum_singleton, show 2 - 1 = 1 by rfl]
/-- **Source erratum disproof (`alg:generic2d`, line 562)**: on `convHeat2DSol 1 0.1` (`D = 1`) at
`(x, y, t) = (1, 0, 0)`, literal `alg3UnrepairedStageUx` fails to converge to `u_x(1, 0, 0)`. -/
theorem alg3Unrepaired_stage1_not_tendsto :
    let u := convHeat2DSol 1 0.1
    let ux0 := deriv (fun x' ↦ u x' 0 0) 1
    let ψx : ℝ → ℝ := fun t' ↦ iteratedDeriv 3 (fun x' ↦ u x' 0 t') 1 +
      deriv (fun x' ↦ iteratedDeriv 2 (fun y' ↦ u x' y' t') 0) 1
    ¬ Tendsto (fun τ ↦ alg3UnrepairedStageUx 2 calvo3Tableau ux0
        (fun j ↦ iteratedDeriv 2 (fun x' ↦ u x' 0 (0 + calvo3Tableau.explicit.nodes j * τ)) 1)
        (fun _ ↦ 0) (fun j ↦ ψx (0 + calvo3Tableau.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψx (0 + calvo3Tableau.implicit.nodes j * τ))
        (fun _ uxxVal uyxVal uxVal ↦ 0.1 * uxxVal + 0.1 * uyxVal + uxVal) τ 1) (𝓝 0) (𝓝 ux0) := by
  intro u ux0 ψx hlim
  have h1 : (fun x' ↦ u x' 0 0) = fun x' ↦ convHeat1DSol 0.1 x' 0 := by
    ext x'; simp [u]
  have h2 : (fun x' ↦ iteratedDeriv 2 (fun y' ↦ u x' y' 0) 0) =
      fun x' ↦ -convHeat1DSol 0.1 x' 0 := by
    ext x'; rw [iteratedDeriv_two_y_convHeat2DSol]; simp
  have hpsi0 : ψx 0 = -(2 * Real.cos 1) := by
    have ha : iteratedDeriv 3 (fun x' ↦ u x' 0 0) 1 = -Real.cos 1 := by
      rw [h1]; exact (iteratedDeriv_odd_x_convHeat1DSol 0.1 1 1 0).trans (by simp)
    have hb : deriv (fun x' ↦ iteratedDeriv 2 (fun y' ↦ u x' y' 0) 0) 1 = -Real.cos 1 := by
      rw [h2]; exact ((hasDerivAt_x_convHeat1DSol 0.1 1 0).neg).deriv.trans (by simp)
    dsimp [ψx]; rw [ha, hb]; ring
  have heq := tendsto_nhds_unique hlim ((tendsto_affine_add_const ux0 (dirk3Nu *
      (0.1 * iteratedDeriv 2 (fun x' ↦ u x' 0 0) 1 + 0.1 * 0 + ux0)) (dirk3Nu * ψx 0)).congr
    (fun τ ↦ by
      rw [alg3UnrepairedStageUx_apply_pos (hi := by decide),
        show Finset.univ.filter (· < (1 : Fin 4)) = {0} by decide]
      simp [Finset.sum_singleton, show 2 - 1 = 1 by rfl]))
  have hzero : dirk3Nu * ψx 0 = 0 := by linarith
  rw [hpsi0] at hzero; nlinarith [dirk3Nu_pos, Real.cos_one_pos]

end ErrataDisproofs

end Papers.arxiv_2410_02927
