module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zhang, Yun Hui Lin, Gerardo
   Berbeglia, "Approximate Resolution of Stochastic Choice-based Discrete Planning",
   arXiv:2409.12436, https://arxiv.org/abs/2409.12436. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import Papers.arxiv_2409_12436.Defs
public import Papers.arxiv_2409_12436.Formulation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benders Decomposition and Analytical Separation at Integer Solutions

Formalization of the Benders master problem `[MP]`, scenario choice subproblem `[SP_i]`, dual
subproblem `[DSP_i]`, weak and strong LP duality, analytical dual solution, and integer Benders
optimality cuts from Section 3.2, Section 3.2.1, and Appendix A.1.1 of Jiajie Zhang, Yun Hui Lin,
and Gerardo Berbeglia, *Approximate Resolution of Stochastic Choice-based Discrete Planning*
(`arXiv:2409.12436`).

## Main declarations

- **Subproblem `[SP_i]` and master problem `[MP]`**: `IsSPFeasible`,
  `isADPPFeasible_iff_forall_isSPFeasible`, `spObj`, `spOptVal`, `prop1PrimalY`,
  `isSPFeasible_prop1PrimalY`, `eq_prop1PrimalY_of_isSPFeasible`,
  `spOptVal_eq_sup'_utilityMaximizers`, `spOptVal_eq_of_unique`, `IsMPFeasible`, `mpObj`,
  `mpOptVal`, `mpOptVal_eq_adppOptVal`.
- **Dual subproblem `[DSP_i]` and weak duality**: `IsDSPFeasible`, `exists_isDSPFeasible`,
  `dspObj`, `dspObj_eq_alt`, `dspOptVal`, `sum_filter_gt_mul_eq_sum_mul_filter_lt`,
  `spObj_le_dspObj`, `spOptVal_le_dspObj`, `spOptVal_le_dspOptVal`, `isBendersCut_dspObj`.
- **Analytical dual solution and integer Benders cuts**: `prop1Lam`, `prop1Mu`, `prop1Nu`,
  `integerBendersCut`, `prop1_complementary_slackness_nu`, `prop1_complementary_slackness_mu`,
  `prop1_isDSPFeasible`, `prop1_dspObj_eq`, `prop1_dsp_optimal`,
  `spObj_le_integerBendersCut`, `spOptVal_le_integerBendersCut`,
  `integerBendersCut_valid_and_tight`, `isBendersCut_integerBendersCut`,
  `IsMPFeasible.theta_le_integerBendersCut`.
- **Non-vacuity sanity check**: `threeOptionIntegerBenders_check`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2409.12436`):
- Section 3.2, Eqs. `(16)`–`(18)` (`[MP]`) and Eqs. `(19a)`–`(19e)` (`[SP_i]`):
  `IsSPFeasible`, `isADPPFeasible_iff_forall_isSPFeasible`, `spObj`, `spOptVal`,
  `spOptVal_eq_sup'_utilityMaximizers`, `spOptVal_eq_of_unique`, `IsMPFeasible`, `mpObj`,
  `mpOptVal`, `mpOptVal_eq_adppOptVal`.
- Section 3.2.1, Eqs. `(20a)`–`(20c)` (`[DSP_i]`) and Cut `(21)`:
  `IsDSPFeasible`, `dspObj`, `dspObj_eq_alt`, `dspOptVal`, `spObj_le_dspObj`,
  `spOptVal_le_dspObj`, `spOptVal_le_dspOptVal`, `isBendersCut_dspObj`, `integerBendersCut`,
  `integerBendersCut_valid_and_tight`, `isBendersCut_integerBendersCut`,
  `IsMPFeasible.theta_le_integerBendersCut`.
- Section 3.2.1, Proposition 1 (`\label{prop:dsp}`, Eqs. `(22)`–`(24)`) and Appendix A.1.1,
  Eqs. `(A.1)`–`(A.5)`: `prop1PrimalY`, `prop1Lam`, `prop1Mu`, `prop1Nu`,
  `prop1_complementary_slackness_nu`, `prop1_complementary_slackness_mu`, `prop1_isDSPFeasible`,
  `prop1_dspObj_eq`, `prop1_dsp_optimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_12436

/-! ### Scenario subproblem and Benders master problem -/

section SubproblemAndMaster

/-- Kronecker-delta primal choice vector placing unit weight on option `jStar` and zero
elsewhere. -/
noncomputable def prop1PrimalY {𝒥 : Type*} (jStar : 𝒥) (j : 𝒥) : ℝ :=
  @ite ℝ (j = jStar) (Classical.propDecidable _) 1 0

lemma prop1PrimalY_def {𝒥 : Type*} (jStar : 𝒥) :
    prop1PrimalY jStar = fun j ↦ @ite ℝ (j = jStar) (Classical.propDecidable _) 1 0 := by
  ext j; simp only [prop1PrimalY]

@[simp, grind =]
lemma prop1PrimalY_apply {𝒥 : Type*} (jStar j : 𝒥) :
    prop1PrimalY jStar j = @ite ℝ (j = jStar) (Classical.propDecidable _) 1 0 := by
  simp only [prop1PrimalY]

/-- Sample-average objective `(Fintype.card ℐ : ℝ)⁻¹ * ∑ i, θ i` of the Benders master problem. -/
noncomputable def mpObj {ℐ : Type*} [Fintype ℐ] (θ : ℐ → ℝ) : ℝ :=
  (Fintype.card ℐ : ℝ)⁻¹ * ∑ i : ℐ, θ i

lemma mpObj_def {ℐ : Type*} [Fintype ℐ] :
    mpObj (ℐ := ℐ) = fun θ ↦ (Fintype.card ℐ : ℝ)⁻¹ * ∑ i : ℐ, θ i := by
  ext θ; simp only [mpObj]

@[simp, grind =]
lemma mpObj_apply {ℐ : Type*} [Fintype ℐ] (θ : ℐ → ℝ) :
    mpObj θ = (Fintype.card ℐ : ℝ)⁻¹ * ∑ i : ℐ, θ i := by simp only [mpObj]

variable {𝒥 ℐ : Type*} [Fintype 𝒥]

/-- Primal feasibility predicate for the single-scenario customer choice linear program:
`∑ j, y j = 1`, `y j ≤ x j`, `∑_{j : u j < u k} y j + x k ≤ 1`, and `0 ≤ y j`. -/
def IsSPFeasible (u x y : 𝒥 → ℝ) : Prop :=
  (∑ j : 𝒥, y j = 1) ∧ (∀ j : 𝒥, y j ≤ x j) ∧
    (∀ k : 𝒥,
      (∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u j < u k) (Classical.decPred _) Finset.univ, y j) +
        x k ≤ 1) ∧
    (∀ j : 𝒥, 0 ≤ y j)

lemma isSPFeasible_def (u x y : 𝒥 → ℝ) :
    IsSPFeasible u x y =
      ((∑ j : 𝒥, y j = 1) ∧ (∀ j : 𝒥, y j ≤ x j) ∧
        (∀ k : 𝒥,
          (∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u j < u k) (Classical.decPred _) Finset.univ, y j) +
            x k ≤ 1) ∧
        (∀ j : 𝒥, 0 ≤ y j)) := by simp only [IsSPFeasible]

@[simp, grind =]
lemma isSPFeasible_iff {u x y : 𝒥 → ℝ} :
    IsSPFeasible u x y ↔
      (∑ j : 𝒥, y j = 1) ∧ (∀ j : 𝒥, y j ≤ x j) ∧
      (∀ k : 𝒥,
        (∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u j < u k) (Classical.decPred _) Finset.univ, y j) +
          x k ≤ 1) ∧
      (∀ j : 𝒥, 0 ≤ y j) := Iff.rfl

/-- Joint feasibility in the sample-average MILP decomposes scenario-wise into membership `x ∈ Ω`
together with single-scenario subproblem feasibility for every `i : ℐ`. -/
theorem isADPPFeasible_iff_forall_isSPFeasible {Ω : Set (𝒥 → ℝ)} {u : ℐ → 𝒥 → ℝ}
    {x : 𝒥 → ℝ} {y : ℐ → 𝒥 → ℝ} :
    IsADPPFeasible Ω u x y ↔ x ∈ Ω ∧ ∀ i : ℐ, IsSPFeasible (u i) x (y i) := by
  simp only [isADPPFeasible_iff, isSPFeasible_iff, forall_and]

/-- Single-scenario primal subproblem objective `∑ j, r j * y j`. -/
def spObj (r y : 𝒥 → ℝ) : ℝ := ∑ j : 𝒥, r j * y j

lemma spObj_def (r : 𝒥 → ℝ) : spObj r = fun y ↦ ∑ j : 𝒥, r j * y j := by
  ext y; simp only [spObj]

@[simp, grind =]
lemma spObj_apply (r y : 𝒥 → ℝ) : spObj r y = ∑ j : 𝒥, r j * y j := by simp only [spObj]

/-- Optimal value `sSup {v | ∃ y, IsSPFeasible u x y ∧ v = spObj r y}` of the single-scenario
choice subproblem at decision vector `x`. -/
noncomputable def spOptVal (u r x : 𝒥 → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ y : 𝒥 → ℝ, IsSPFeasible u x y ∧ v = spObj r y}

lemma spOptVal_def (u r : 𝒥 → ℝ) :
    spOptVal u r = fun x ↦ sSup {v : ℝ | ∃ y : 𝒥 → ℝ, IsSPFeasible u x y ∧ v = spObj r y} := by
  ext x; simp only [spOptVal]

@[simp, grind =]
lemma spOptVal_apply (u r x : 𝒥 → ℝ) :
    spOptVal u r x = sSup {v : ℝ | ∃ y : 𝒥 → ℝ, IsSPFeasible u x y ∧ v = spObj r y} := by
  simp only [spOptVal]

/-- Evaluating `spObj r` on `prop1PrimalY jStar` yields `r jStar`. -/
theorem spObj_prop1PrimalY (r : 𝒥 → ℝ) (jStar : 𝒥) :
    spObj r (prop1PrimalY jStar) = r jStar := by
  classical
  have hsum : spObj r (prop1PrimalY jStar) = ∑ j : 𝒥, if j = jStar then r j else 0 := by
    rw [spObj_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [prop1PrimalY_apply]
    by_cases hjj : j = jStar
    · rw [ite_eq_left hjj, ite_eq_left hjj, mul_one]
    · rw [ite_eq_right hjj, ite_eq_right hjj, mul_zero]
  rw [hsum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ jStar)]

/-- For a binary vector `x` and any utility maximizer `jStar` on `offerSet x`, the unit vector
`prop1PrimalY jStar` is feasible for the single-scenario subproblem. -/
theorem isSPFeasible_prop1PrimalY {u x : 𝒥 → ℝ} {jStar : 𝒥}
    (hx_bin : Optimization.IsBinaryVec x)
    (hmax : IsUtilityMaximizer u (offerSet x) jStar) :
    IsSPFeasible u x (prop1PrimalY jStar) := by
  classical
  have hbin : ∀ j : 𝒥, Optimization.IsBinary (prop1PrimalY jStar j) := fun j ↦ by
    rw [prop1PrimalY_apply]; exact Optimization.isBinary_ite (j = jStar)
  have hsum1 : ∑ j : 𝒥, prop1PrimalY jStar j = 1 := by
    have heq : ∑ j : 𝒥, prop1PrimalY jStar j = ∑ j : 𝒥, if j = jStar then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ prop1PrimalY_apply jStar j
    rw [heq, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ jStar)]
  refine isSPFeasible_iff.mpr ⟨hsum1, fun j ↦ ?_, fun k ↦ ?_, fun j ↦ (hbin j).nonneg⟩
  · rw [prop1PrimalY_apply]
    by_cases hjj : j = jStar
    · rw [ite_eq_left hjj, hjj, mem_offerSet_iff.mp (isUtilityMaximizer_iff.mp hmax).1]
    · rw [ite_eq_right hjj]; exact (hx_bin j).nonneg
  · rcases Optimization.isBinary_iff (x k) |>.mp (hx_bin k) with h0 | h1
    · rw [h0, add_zero]
      exact (Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hbin j).nonneg).trans_eq hsum1
    · have hk_in : k ∈ offerSet x := mem_offerSet_iff.mpr h1
      have hsum0 :
          ∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u j < u k) (Classical.decPred _) Finset.univ,
            prop1PrimalY jStar j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hne : j ≠ jStar := fun heq ↦ by
          linarith [(isUtilityMaximizer_iff.mp hmax).2 k hk_in, heq ▸ hj]
        rw [prop1PrimalY_apply, ite_eq_right hne]
      rw [hsum0, h1, zero_add]

/-- When `jStar` uniquely maximizes `u` on `offerSet x` for binary `x`, `prop1PrimalY jStar` is
the unique feasible solution of the single-scenario subproblem. -/
theorem eq_prop1PrimalY_of_isSPFeasible {u x y : 𝒥 → ℝ} {jStar : 𝒥}
    (hx_bin : Optimization.IsBinaryVec x)
    (huniq : IsUniqueUtilityMaximizer u (offerSet x) jStar)
    (hSP : IsSPFeasible u x y) :
    y = prop1PrimalY jStar := by
  classical
  have hADPP : IsADPPFeasible Set.univ (fun _ : Unit ↦ u) x (fun _ ↦ y) :=
    isADPPFeasible_iff_forall_isSPFeasible.mpr ⟨Set.mem_univ x, fun _ ↦ hSP⟩
  obtain ⟨hjStar_in, huniq_lt⟩ := isUniqueUtilityMaximizer_iff.mp huniq
  have hy_zero : ∀ j ≠ jStar, y j = 0 := fun j hj ↦ by
    refine hADPP.y_eq_zero_of_not_max hx_bin (i := ()) ?_
    exact if hj_in : j ∈ offerSet x then Or.inr ⟨jStar, hjStar_in, huniq_lt j hj_in hj⟩
      else Or.inl hj_in
  have hy_one : y jStar = 1 := by
    have hsplit := (Finset.add_sum_erase Finset.univ y (Finset.mem_univ jStar)).symm
    have hrest : ∑ j ∈ Finset.univ.erase jStar, y j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hy_zero j (Finset.ne_of_mem_erase hj)
    linarith [(isSPFeasible_iff.mp hSP).1]
  ext j
  rw [prop1PrimalY_apply]
  by_cases hjj : j = jStar
  · rw [ite_eq_left hjj, hjj, hy_one]
  · rw [ite_eq_right hjj, hy_zero j hjj]

/-- For any binary vector `x` with nonempty `offerSet x`, the optimal subproblem value equals the
maximum reward among utility maximizers of `u` on `offerSet x`. -/
theorem spOptVal_eq_sup'_utilityMaximizers {u : 𝒥 → ℝ} (r : 𝒥 → ℝ) {x : 𝒥 → ℝ}
    (hx_bin : Optimization.IsBinaryVec x) (hx_ne : (offerSet x).Nonempty) :
    spOptVal u r x =
      (utilityMaximizers u (offerSet x)).sup' (utilityMaximizers_nonempty hx_ne) r := by
  let M := utilityMaximizers u (offerSet x)
  have hM : M.Nonempty := utilityMaximizers_nonempty hx_ne
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hM r
  have hy₀_feas : IsSPFeasible u x (prop1PrimalY j₀) :=
    isSPFeasible_prop1PrimalY hx_bin (mem_utilityMaximizers_iff.mp hj₀_mem)
  have hy₀_obj : spObj r (prop1PrimalY j₀) = M.sup' hM r := by rw [spObj_prop1PrimalY, hj₀_eq]
  have hupper : ∀ v ∈ {v : ℝ | ∃ y : 𝒥 → ℝ, IsSPFeasible u x y ∧ v = spObj r y},
      v ≤ M.sup' hM r := by
    rintro v ⟨y, hSP, rfl⟩
    have hADPP : IsADPPFeasible Set.univ (fun _ : Unit ↦ u) x (fun _ ↦ y) :=
      isADPPFeasible_iff_forall_isSPFeasible.mpr ⟨Set.mem_univ x, fun _ ↦ hSP⟩
    exact adppObj_le_max_reward (fun _ ↦ r) hx_bin hADPP () hM
  rw [spOptVal_apply]
  exact le_antisymm
    (csSup_le ⟨M.sup' hM r, prop1PrimalY j₀, hy₀_feas, hy₀_obj.symm⟩ hupper)
    (le_csSup ⟨M.sup' hM r, hupper⟩ ⟨prop1PrimalY j₀, hy₀_feas, hy₀_obj.symm⟩)

/-- Under a unique utility maximizer `jStar` on `offerSet x` for binary `x`, `prop1PrimalY jStar`
is the unique subproblem-feasible vector and the optimal subproblem value is `r jStar`. -/
theorem spOptVal_eq_of_unique {u : 𝒥 → ℝ} (r : 𝒥 → ℝ) {x : 𝒥 → ℝ} {jStar : 𝒥}
    (hx_bin : Optimization.IsBinaryVec x)
    (huniq : IsUniqueUtilityMaximizer u (offerSet x) jStar) :
    IsSPFeasible u x (prop1PrimalY jStar) ∧
      (∀ y : 𝒥 → ℝ, IsSPFeasible u x y → y = prop1PrimalY jStar) ∧
      spOptVal u r x = r jStar := by
  have hfeas : IsSPFeasible u x (prop1PrimalY jStar) :=
    isSPFeasible_prop1PrimalY hx_bin huniq.isUtilityMaximizer
  have huniq_y : ∀ y : 𝒥 → ℝ, IsSPFeasible u x y → y = prop1PrimalY jStar :=
    fun _ hy ↦ eq_prop1PrimalY_of_isSPFeasible hx_bin huniq hy
  have hset : {v : ℝ | ∃ y : 𝒥 → ℝ, IsSPFeasible u x y ∧ v = spObj r y} = {r jStar} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨y, hy, rfl⟩; rw [huniq_y y hy, spObj_prop1PrimalY],
      by rintro rfl; exact ⟨prop1PrimalY jStar, hfeas, (spObj_prop1PrimalY r jStar).symm⟩⟩
  refine ⟨hfeas, huniq_y, ?_⟩
  rw [spOptVal_apply, hset, csSup_singleton]

/-- Feasibility predicate for the Benders master problem: `x ∈ Ω` and
`θ i ≤ spOptVal (u i) (r i) x` for every scenario `i : ℐ`. -/
def IsMPFeasible (Ω : Set (𝒥 → ℝ)) (u r : ℐ → 𝒥 → ℝ) (x : 𝒥 → ℝ) (θ : ℐ → ℝ) : Prop :=
  x ∈ Ω ∧ ∀ i : ℐ, θ i ≤ spOptVal (u i) (r i) x

lemma isMPFeasible_def (Ω : Set (𝒥 → ℝ)) (u r : ℐ → 𝒥 → ℝ) (x : 𝒥 → ℝ) (θ : ℐ → ℝ) :
    IsMPFeasible Ω u r x θ = (x ∈ Ω ∧ ∀ i : ℐ, θ i ≤ spOptVal (u i) (r i) x) := by
  simp only [IsMPFeasible]

@[simp, grind =]
lemma isMPFeasible_iff {Ω : Set (𝒥 → ℝ)} {u r : ℐ → 𝒥 → ℝ} {x : 𝒥 → ℝ} {θ : ℐ → ℝ} :
    IsMPFeasible Ω u r x θ ↔ x ∈ Ω ∧ ∀ i : ℐ, θ i ≤ spOptVal (u i) (r i) x := Iff.rfl

/-- Optimal value `sSup {v | ∃ x θ, IsMPFeasible Ω u r x θ ∧ v = mpObj θ}` of the Benders master
problem. -/
noncomputable def mpOptVal [Fintype ℐ] (Ω : Set (𝒥 → ℝ)) (u r : ℐ → 𝒥 → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (x : 𝒥 → ℝ) (θ : ℐ → ℝ), IsMPFeasible Ω u r x θ ∧ v = mpObj θ}

lemma mpOptVal_def [Fintype ℐ] (Ω : Set (𝒥 → ℝ)) (u : ℐ → 𝒥 → ℝ) :
    mpOptVal Ω u = fun r ↦
      sSup {v : ℝ | ∃ (x : 𝒥 → ℝ) (θ : ℐ → ℝ), IsMPFeasible Ω u r x θ ∧ v = mpObj θ} := by
  ext r; simp only [mpOptVal]

@[simp, grind =]
lemma mpOptVal_apply [Fintype ℐ] (Ω : Set (𝒥 → ℝ)) (u r : ℐ → 𝒥 → ℝ) :
    mpOptVal Ω u r =
      sSup {v : ℝ | ∃ (x : 𝒥 → ℝ) (θ : ℐ → ℝ), IsMPFeasible Ω u r x θ ∧ v = mpObj θ} := by
  simp only [mpOptVal]

/-- Reformulation equivalence: when every `x ∈ Ω` is binary with a nonempty offer set, the Benders
master problem has the exact same optimal value as the full sample-average MILP. -/
theorem mpOptVal_eq_adppOptVal [Fintype ℐ] {Ω : Set (𝒥 → ℝ)} (u r : ℐ → 𝒥 → ℝ)
    (hΩ : ∀ x ∈ Ω, Optimization.IsBinaryVec x ∧ (offerSet x).Nonempty) :
    mpOptVal Ω u r = adppOptVal Ω u r := by
  by_cases hΩ_ne : Ω.Nonempty
  · let bestVal : (𝒥 → ℝ) → ℝ := fun x ↦ mpObj (fun i ↦ spOptVal (u i) (r i) x)
    have himg_fin : (bestVal '' Ω).Finite :=
      (finite_isBinaryVec.subset fun x hx ↦ (hΩ x hx).1).image bestVal
    obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ := Set.Nonempty.csSup_mem (hΩ_ne.image bestVal) himg_fin
    have hMP_feas : IsMPFeasible Ω u r xStar (fun i ↦ spOptVal (u i) (r i) xStar) :=
      isMPFeasible_iff.mpr ⟨hxStar_mem, fun _ ↦ le_rfl⟩
    have hMP_upper :
        ∀ v ∈ {v : ℝ | ∃ (x : 𝒥 → ℝ) (θ : ℐ → ℝ), IsMPFeasible Ω u r x θ ∧ v = mpObj θ},
          v ≤ bestVal xStar := by
      rintro v ⟨x, θ, hMP, rfl⟩
      obtain ⟨hx_mem, hθ⟩ := isMPFeasible_iff.mp hMP
      have hle_best : mpObj θ ≤ bestVal x := by
        dsimp only [bestVal]; rw [mpObj_apply, mpObj_apply]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hθ i) (by positivity)
      exact hle_best.trans (hxStar_eq.symm ▸ le_csSup himg_fin.bddAbove ⟨x, hx_mem, rfl⟩)
    have hMP_eq : mpOptVal Ω u r = bestVal xStar := by
      rw [mpOptVal_apply]
      exact le_antisymm
        (csSup_le ⟨bestVal xStar, xStar, _, hMP_feas, rfl⟩ hMP_upper)
        (le_csSup ⟨bestVal xStar, hMP_upper⟩ ⟨xStar, _, hMP_feas, rfl⟩)
    obtain ⟨yStar, hyStar_feas, _, hyStar_sc, _⟩ :=
      exists_binary_adpp_attaining_max_reward u r hxStar_mem
        (hΩ xStar hxStar_mem).1 (hΩ xStar hxStar_mem).2
    have hyStar_obj : adppObj r yStar = bestVal xStar := by
      dsimp only [bestVal]; rw [adppObj_apply, mpObj_apply]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hyStar_sc i,
        spOptVal_eq_sup'_utilityMaximizers (r i) (hΩ xStar hxStar_mem).1 (hΩ xStar hxStar_mem).2]
    have hADPP_upper :
        ∀ v ∈ {v : ℝ | ∃ x y, IsADPPFeasible Ω u x y ∧ v = adppObj r y},
          v ≤ bestVal xStar := by
      rintro v ⟨x, y, hFeas, rfl⟩
      have hx_mem : x ∈ Ω := (isADPPFeasible_iff.mp hFeas).1
      have hx := hΩ x hx_mem
      have hle_best : adppObj r y ≤ bestVal x := by
        dsimp only [bestVal]; rw [adppObj_apply, mpObj_apply]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        rw [spOptVal_eq_sup'_utilityMaximizers (r i) hx.1 hx.2]
        exact adppObj_le_max_reward r hx.1 hFeas i (utilityMaximizers_nonempty hx.2)
      exact hle_best.trans (hxStar_eq.symm ▸ le_csSup himg_fin.bddAbove ⟨x, hx_mem, rfl⟩)
    have hADPP_eq : adppOptVal Ω u r = bestVal xStar := by
      rw [adppOptVal_def]
      exact le_antisymm
        (csSup_le ⟨bestVal xStar, xStar, yStar, hyStar_feas, hyStar_obj.symm⟩ hADPP_upper)
        (le_csSup ⟨bestVal xStar, hADPP_upper⟩ ⟨xStar, yStar, hyStar_feas, hyStar_obj.symm⟩)
    exact hMP_eq.trans hADPP_eq.symm
  · have hΩ_empty : Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hΩ_ne
    subst hΩ_empty
    rw [mpOptVal_apply, adppOptVal_def]
    have h1 : {v : ℝ | ∃ (x : 𝒥 → ℝ) (θ : ℐ → ℝ), IsMPFeasible ∅ u r x θ ∧ v = mpObj θ} = ∅ := by
      ext v; simp [isMPFeasible_iff]
    have h2 : {v : ℝ | ∃ x y, IsADPPFeasible ∅ u x y ∧ v = adppObj r y} = ∅ := by
      ext v; simp [isADPPFeasible_iff]
    rw [h1, h2]

end SubproblemAndMaster

/-! ### Dual subproblem, weak LP duality, and Benders cut bridge -/

section DualSubproblem

variable {𝒥 : Type*} [Fintype 𝒥]

/-- Feasibility predicate for the single-scenario Benders dual subproblem with multipliers
`lam : ℝ` and `nu mu : 𝒥 → ℝ`. -/
def IsDSPFeasible (u r : 𝒥 → ℝ) (lam : ℝ) (nu mu : 𝒥 → ℝ) : Prop :=
  (∀ j : 𝒥,
    r j - lam - nu j -
      ∑ k ∈ @Finset.filter 𝒥 (fun k ↦ u k > u j) (Classical.decPred _) Finset.univ, mu k ≤ 0) ∧
    (∀ j : 𝒥, 0 ≤ nu j) ∧ (∀ j : 𝒥, 0 ≤ mu j)

lemma isDSPFeasible_def (u r : 𝒥 → ℝ) (lam : ℝ) (nu mu : 𝒥 → ℝ) :
    IsDSPFeasible u r lam nu mu =
      ((∀ j : 𝒥, r j - lam - nu j -
        ∑ k ∈ @Finset.filter 𝒥 (fun k ↦ u k > u j) (Classical.decPred _) Finset.univ, mu k ≤ 0) ∧
        (∀ j : 𝒥, 0 ≤ nu j) ∧ (∀ j : 𝒥, 0 ≤ mu j)) := by simp only [IsDSPFeasible]

@[simp, grind =]
lemma isDSPFeasible_iff {u r : 𝒥 → ℝ} {lam : ℝ} {nu mu : 𝒥 → ℝ} :
    IsDSPFeasible u r lam nu mu ↔
      (∀ j : 𝒥, r j - lam - nu j -
        ∑ k ∈ @Finset.filter 𝒥 (fun k ↦ u k > u j) (Classical.decPred _) Finset.univ, mu k ≤ 0) ∧
      (∀ j : 𝒥, 0 ≤ nu j) ∧ (∀ j : 𝒥, 0 ≤ mu j) := Iff.rfl

/-- The dual subproblem is unconditionally feasible for all utility and reward vectors `u, r`. -/
theorem exists_isDSPFeasible (u r : 𝒥 → ℝ) :
    ∃ (lam : ℝ) (nu mu : 𝒥 → ℝ), IsDSPFeasible u r lam nu mu := by
  refine ⟨0, fun j ↦ max (r j) 0, 0,
    isDSPFeasible_iff.mpr ⟨fun j ↦ ?_, fun j ↦ le_max_right (r j) 0, fun _ ↦ le_rfl⟩⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
  linarith [le_max_left (r j) 0]

/-- Dual subproblem objective `lam + ∑ j, mu j + ∑ j, (nu j - mu j) * x j`. -/
def dspObj (x : 𝒥 → ℝ) (lam : ℝ) (nu mu : 𝒥 → ℝ) : ℝ :=
  lam + ∑ j : 𝒥, mu j + ∑ j : 𝒥, (nu j - mu j) * x j

lemma dspObj_def (x : 𝒥 → ℝ) (lam : ℝ) (nu : 𝒥 → ℝ) :
    dspObj x lam nu = fun mu ↦ lam + ∑ j : 𝒥, mu j + ∑ j : 𝒥, (nu j - mu j) * x j := by
  ext mu; simp only [dspObj]

@[simp, grind =]
lemma dspObj_apply (x : 𝒥 → ℝ) (lam : ℝ) (nu mu : 𝒥 → ℝ) :
    dspObj x lam nu mu = lam + ∑ j : 𝒥, mu j + ∑ j : 𝒥, (nu j - mu j) * x j := by
  simp only [dspObj]

/-- Equivalent grouping of the dual objective isolating `x j` and `1 - x k`. -/
theorem dspObj_eq_alt (x : 𝒥 → ℝ) (lam : ℝ) (nu mu : 𝒥 → ℝ) :
    dspObj x lam nu mu = lam + ∑ j : 𝒥, nu j * x j + ∑ k : 𝒥, mu k * (1 - x k) := by
  rw [dspObj_apply]
  have hsplit : ∑ j : 𝒥, (nu j - mu j) * x j =
      ∑ j : 𝒥, nu j * x j - ∑ j : 𝒥, mu j * x j := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hmu : ∑ j : 𝒥, mu j - ∑ j : 𝒥, mu j * x j = ∑ k : 𝒥, mu k * (1 - x k) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Optimal value `sInf {v | ∃ lam nu mu, IsDSPFeasible u r lam nu mu ∧ v = dspObj x lam nu mu}`
of the dual subproblem at `x`. -/
noncomputable def dspOptVal (u r x : 𝒥 → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (lam : ℝ) (nu mu : 𝒥 → ℝ),
    IsDSPFeasible u r lam nu mu ∧ v = dspObj x lam nu mu}

lemma dspOptVal_def (u r : 𝒥 → ℝ) :
    dspOptVal u r =
      fun x ↦ sInf {v : ℝ | ∃ (lam : ℝ) (nu mu : 𝒥 → ℝ),
        IsDSPFeasible u r lam nu mu ∧ v = dspObj x lam nu mu} := by
  ext x; simp only [dspOptVal]

@[simp, grind =]
lemma dspOptVal_apply (u r x : 𝒥 → ℝ) :
    dspOptVal u r x =
      sInf {v : ℝ | ∃ (lam : ℝ) (nu mu : 𝒥 → ℝ),
        IsDSPFeasible u r lam nu mu ∧ v = dspObj x lam nu mu} := by simp only [dspOptVal]

/-- Double-sum transposition identity exchanging strict utility-order filters `u k > u j` and
`u j < u k`. -/
theorem sum_filter_gt_mul_eq_sum_mul_filter_lt (u mu y : 𝒥 → ℝ) :
    ∑ j : 𝒥,
      (∑ k ∈ @Finset.filter 𝒥 (fun k ↦ u k > u j) (Classical.decPred _) Finset.univ, mu k) * y j =
      ∑ k : 𝒥, mu k *
        (∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u j < u k) (Classical.decPred _) Finset.univ, y j) := by
  simp only [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite,
    mul_zero, gt_iff_lt]
  exact Finset.sum_comm

/-- Weak LP duality between the primal and dual scenario subproblems at an arbitrary vector
`x : 𝒥 → ℝ` (binary or fractional). -/
theorem spObj_le_dspObj {u r x y : 𝒥 → ℝ} {lam : ℝ} {nu mu : 𝒥 → ℝ}
    (hSP : IsSPFeasible u x y) (hDSP : IsDSPFeasible u r lam nu mu) :
    spObj r y ≤ dspObj x lam nu mu := by
  obtain ⟨hy_sum, hy_le_x, hy_pref, hy_nn⟩ := isSPFeasible_iff.mp hSP
  obtain ⟨hd_stat, hnu_nn, hmu_nn⟩ := isDSPFeasible_iff.mp hDSP
  let gtSet (j : 𝒥) := @Finset.filter 𝒥 (fun k ↦ u k > u j) (Classical.decPred _) Finset.univ
  let ltSet (k : 𝒥) := @Finset.filter 𝒥 (fun j ↦ u j < u k) (Classical.decPred _) Finset.univ
  have hstep1 : spObj r y ≤ ∑ j : 𝒥, (lam + nu j + ∑ k ∈ gtSet j, mu k) * y j := by
    rw [spObj_apply]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hy_nn j)
    linarith [hd_stat j]
  have hstep2 : ∑ j : 𝒥, (lam + nu j + ∑ k ∈ gtSet j, mu k) * y j =
      lam * (∑ j : 𝒥, y j) + ∑ j : 𝒥, nu j * y j + ∑ k : 𝒥, mu k * (∑ j ∈ ltSet k, y j) := by
    simp only [gtSet, ltSet, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_filter_gt_mul_eq_sum_mul_filter_lt]
  have hnu_bound : ∑ j : 𝒥, nu j * y j ≤ ∑ j : 𝒥, nu j * x j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_le_x j) (hnu_nn j)
  have hmu_bound : ∑ k : 𝒥, mu k * (∑ j ∈ ltSet k, y j) ≤ ∑ k : 𝒥, mu k * (1 - x k) :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by linarith [hy_pref k]) (hmu_nn k)
  rw [dspObj_eq_alt]
  have hsum_lam : lam * (∑ j : 𝒥, y j) = lam := by rw [hy_sum, mul_one]
  linarith [hstep1, hstep2, hnu_bound, hmu_bound, hsum_lam]

/-- Weak duality upper bound on `spOptVal u r x` for any dual-feasible `(lam, nu, mu)` when the
primal subproblem is feasible at `x`. -/
theorem spOptVal_le_dspObj {u r x : 𝒥 → ℝ} {lam : ℝ} {nu mu : 𝒥 → ℝ}
    (hSP : ∃ y : 𝒥 → ℝ, IsSPFeasible u x y) (hDSP : IsDSPFeasible u r lam nu mu) :
    spOptVal u r x ≤ dspObj x lam nu mu := by
  obtain ⟨y₀, hy₀⟩ := hSP
  rw [spOptVal_apply]
  refine csSup_le ⟨spObj r y₀, y₀, hy₀, rfl⟩ ?_
  rintro v ⟨y, hy, rfl⟩
  exact spObj_le_dspObj hy hDSP

/-- Weak LP duality between optimal subproblem values: whenever both the primal and dual
subproblems are feasible at `x`, `spOptVal u r x ≤ dspOptVal u r x`. -/
theorem spOptVal_le_dspOptVal {u r x : 𝒥 → ℝ}
    (hSP : ∃ y : 𝒥 → ℝ, IsSPFeasible u x y)
    (hDSP : ∃ (lam : ℝ) (nu mu : 𝒥 → ℝ), IsDSPFeasible u r lam nu mu) :
    spOptVal u r x ≤ dspOptVal u r x := by
  obtain ⟨lam₀, nu₀, mu₀, hDSP₀⟩ := hDSP
  rw [dspOptVal_apply]
  refine le_csInf ⟨dspObj x lam₀ nu₀ mu₀, lam₀, nu₀, mu₀, hDSP₀, rfl⟩ ?_
  rintro v ⟨lam, nu, mu, hFeas, rfl⟩
  exact spOptVal_le_dspObj hSP hFeas

/-- Bridge to generalized Benders decomposition: negating a dual-feasible functional gives a valid
`Optimization.IsBendersCut` for `x ↦ -spOptVal u r x` on any domain `P` where the primal
subproblem is feasible. -/
theorem isBendersCut_dspObj {P : Set (𝒥 → ℝ)} {u r : 𝒥 → ℝ} {lam : ℝ} {nu mu : 𝒥 → ℝ}
    (hP : ∀ x ∈ P, ∃ y : 𝒥 → ℝ, IsSPFeasible u x y)
    (hDSP : IsDSPFeasible u r lam nu mu) :
    PaperLib.Optimization.IsBendersCut P (fun x ↦ -spOptVal u r x)
      (fun x ↦ -dspObj x lam nu mu) :=
  PaperLib.Optimization.isBendersCut_iff.mpr fun x hx ↦
    neg_le_neg (spOptVal_le_dspObj (hP x hx) hDSP)

end DualSubproblem

/-! ### Analytical dual solution and integer Benders optimality cuts -/

section AnalyticalIntegerSeparation

/-- Analytical dual multiplier `lam = r jStar` associated with the unit-sum constraint at an
integer solution with chosen utility maximizer `jStar`. -/
def prop1Lam {𝒥 : Type*} (r : 𝒥 → ℝ) (jStar : 𝒥) : ℝ := r jStar

lemma prop1Lam_def {𝒥 : Type*} (r : 𝒥 → ℝ) : prop1Lam r = fun jStar ↦ r jStar := by
  ext jStar; simp only [prop1Lam]

@[simp, grind =]
lemma prop1Lam_apply {𝒥 : Type*} (r : 𝒥 → ℝ) (jStar : 𝒥) : prop1Lam r jStar = r jStar := by
  simp only [prop1Lam]

variable {𝒥 ℐ : Type*} [Fintype 𝒥]

/-- Analytical dual multiplier vector `mu` at an integer solution `xbar` with utility maximizer
`jStar`, supported on `jStar` with value `[max_{j ∈ 𝒞(xbar) \ {jStar}} r j - r jStar]_+` (and `0`
when `𝒞(xbar) \ {jStar}` is empty). -/
noncomputable def prop1Mu (r xbar : 𝒥 → ℝ) (jStar : 𝒥) (j : 𝒥) : ℝ :=
  @ite ℝ (j = jStar) (Classical.propDecidable _)
    (@dite ℝ ((@Finset.erase 𝒥 (Classical.decEq 𝒥) (offerSet xbar) jStar).Nonempty)
      (Classical.propDecidable _)
      (fun h ↦
        max ((@Finset.erase 𝒥 (Classical.decEq 𝒥) (offerSet xbar) jStar).sup' h r - r jStar) 0)
      (fun _ ↦ 0))
    0

lemma prop1Mu_def (r xbar : 𝒥 → ℝ) (jStar : 𝒥) :
    prop1Mu r xbar jStar = fun j ↦
      @ite ℝ (j = jStar) (Classical.propDecidable _)
        (@dite ℝ ((@Finset.erase 𝒥 (Classical.decEq 𝒥) (offerSet xbar) jStar).Nonempty)
          (Classical.propDecidable _) (fun h ↦
            max ((@Finset.erase 𝒥 (Classical.decEq 𝒥) (offerSet xbar) jStar).sup' h r - r jStar)
              0) (fun _ ↦ 0)) 0 := by ext j; simp only [prop1Mu]

@[simp, grind =]
lemma prop1Mu_apply (r xbar : 𝒥 → ℝ) (jStar j : 𝒥) :
    prop1Mu r xbar jStar j =
      @ite ℝ (j = jStar) (Classical.propDecidable _)
        (@dite ℝ ((@Finset.erase 𝒥 (Classical.decEq 𝒥) (offerSet xbar) jStar).Nonempty)
          (Classical.propDecidable _) (fun h ↦
            max ((@Finset.erase 𝒥 (Classical.decEq 𝒥) (offerSet xbar) jStar).sup' h r - r jStar)
              0) (fun _ ↦ 0)) 0 := by simp only [prop1Mu]

/-- `prop1Mu` vanishes at every coordinate `j ≠ jStar`. -/
theorem prop1Mu_eq_zero_of_ne (r xbar : 𝒥 → ℝ) {jStar j : 𝒥} (hne : j ≠ jStar) :
    prop1Mu r xbar jStar j = 0 := by rw [prop1Mu_apply, ite_eq_right hne]

/-- `prop1Mu` is nonnegative at every option `j : 𝒥`. -/
theorem prop1Mu_nonneg (r xbar : 𝒥 → ℝ) (jStar j : 𝒥) :
    0 ≤ prop1Mu r xbar jStar j := by
  rw [prop1Mu_apply]
  by_cases hjj : j = jStar
  · rw [ite_eq_left hjj]
    by_cases hS : (@Finset.erase 𝒥 (Classical.decEq 𝒥) (offerSet xbar) jStar).Nonempty
    · rw [dite_eq_left hS]; exact le_max_right _ 0
    · rw [dite_eq_right hS]
  · rw [ite_eq_right hjj]

/-- Analytical dual multiplier vector `nu` at an integer solution `xbar` with utility maximizer
`jStar`: zero on `offerSet xbar` and `[r j - prop1Lam r jStar - ∑_{k : u k > u j} prop1Mu k]_+`
outside `offerSet xbar`. -/
noncomputable def prop1Nu (u r xbar : 𝒥 → ℝ) (jStar : 𝒥) (j : 𝒥) : ℝ :=
  @ite ℝ (j ∈ offerSet xbar) (Classical.propDecidable _) 0
    (max (r j - prop1Lam r jStar -
      ∑ k ∈ @Finset.filter 𝒥 (fun k ↦ u k > u j) (Classical.decPred _) Finset.univ,
        prop1Mu r xbar jStar k) 0)

lemma prop1Nu_def (u r xbar : 𝒥 → ℝ) (jStar : 𝒥) :
    prop1Nu u r xbar jStar = fun j ↦
      @ite ℝ (j ∈ offerSet xbar) (Classical.propDecidable _) 0
        (max (r j - prop1Lam r jStar -
          ∑ k ∈ @Finset.filter 𝒥 (fun k ↦ u k > u j) (Classical.decPred _) Finset.univ,
            prop1Mu r xbar jStar k) 0) := by ext j; simp only [prop1Nu]

@[simp, grind =]
lemma prop1Nu_apply (u r xbar : 𝒥 → ℝ) (jStar j : 𝒥) :
    prop1Nu u r xbar jStar j =
      @ite ℝ (j ∈ offerSet xbar) (Classical.propDecidable _) 0
        (max (r j - prop1Lam r jStar -
          ∑ k ∈ @Finset.filter 𝒥 (fun k ↦ u k > u j) (Classical.decPred _) Finset.univ,
            prop1Mu r xbar jStar k) 0) := by simp only [prop1Nu]

/-- `prop1Nu` is nonnegative at every option `j : 𝒥`. -/
theorem prop1Nu_nonneg (u r xbar : 𝒥 → ℝ) (jStar j : 𝒥) :
    0 ≤ prop1Nu u r xbar jStar j := by
  rw [prop1Nu_apply]
  by_cases hj : j ∈ offerSet xbar
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj]; exact le_max_right _ 0

/-- Analytical integer Benders optimality cut functional induced by `(prop1Lam, prop1Nu, prop1Mu)`
at a binary candidate `xbar` with chosen utility maximizer `jStar`. -/
noncomputable def integerBendersCut (u r xbar : 𝒥 → ℝ) (jStar : 𝒥) (x : 𝒥 → ℝ) : ℝ :=
  dspObj x (prop1Lam r jStar) (prop1Nu u r xbar jStar) (prop1Mu r xbar jStar)

lemma integerBendersCut_def (u r xbar : 𝒥 → ℝ) (jStar : 𝒥) :
    integerBendersCut u r xbar jStar =
      fun x ↦ dspObj x (prop1Lam r jStar) (prop1Nu u r xbar jStar) (prop1Mu r xbar jStar) := by
  ext x; simp only [integerBendersCut]

@[simp, grind =]
lemma integerBendersCut_apply (u r xbar : 𝒥 → ℝ) (jStar : 𝒥) (x : 𝒥 → ℝ) :
    integerBendersCut u r xbar jStar x =
      dspObj x (prop1Lam r jStar) (prop1Nu u r xbar jStar) (prop1Mu r xbar jStar) := by
  simp only [integerBendersCut]

/-- Complementary slackness for the upper-bound multipliers `prop1Nu`: for binary `xbar` with
`jStar ∈ offerSet xbar`, `prop1Nu u r xbar jStar j * (xbar j - prop1PrimalY jStar j) = 0`. -/
theorem prop1_complementary_slackness_nu (u r : 𝒥 → ℝ) {xbar : 𝒥 → ℝ} {jStar : 𝒥}
    (hx_bin : Optimization.IsBinaryVec xbar) (hjStar : jStar ∈ offerSet xbar) (j : 𝒥) :
    prop1Nu u r xbar jStar j * (xbar j - prop1PrimalY jStar j) = 0 := by
  by_cases hj_in : j ∈ offerSet xbar
  · rw [prop1Nu_apply, ite_eq_left hj_in, zero_mul]
  · have hx0 : xbar j = 0 :=
      (hx_bin j).eq_zero_of_ne_one fun h1 ↦ hj_in (mem_offerSet_iff.mpr h1)
    have hne : j ≠ jStar := fun heq ↦ hj_in (heq ▸ hjStar)
    rw [hx0, prop1PrimalY_apply, ite_eq_right hne, sub_self, mul_zero]

/-- Complementary slackness for the preference multipliers `prop1Mu`: if `jStar ∈ offerSet xbar`,
`prop1Mu r xbar jStar k * (1 - xbar k - ∑_{j : u j < u k} prop1PrimalY jStar j) = 0`. -/
theorem prop1_complementary_slackness_mu (u r : 𝒥 → ℝ) {xbar : 𝒥 → ℝ} {jStar : 𝒥}
    (hjStar : jStar ∈ offerSet xbar) (k : 𝒥) :
    prop1Mu r xbar jStar k *
      (1 - xbar k -
        ∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u j < u k) (Classical.decPred _) Finset.univ,
          prop1PrimalY jStar j) = 0 := by
  by_cases hkj : k = jStar
  · subst hkj
    have hsum0 :
        ∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u j < u k) (Classical.decPred _) Finset.univ,
          prop1PrimalY k j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne : j ≠ k := fun heq ↦ (lt_irrefl (u k)) (heq ▸ hj)
      rw [prop1PrimalY_apply, ite_eq_right hne]
    rw [mem_offerSet_iff.mp hjStar, hsum0, sub_self, sub_zero, mul_zero]
  · rw [prop1Mu_eq_zero_of_ne r xbar hkj, zero_mul]

/-- Dual feasibility of the analytical tuple `(prop1Lam, prop1Nu, prop1Mu)` whenever `jStar`
uniquely maximizes `u` on `offerSet xbar` (valid both when `offerSet xbar` is a singleton and when
it has two or more elements). -/
theorem prop1_isDSPFeasible {u : 𝒥 → ℝ} (r : 𝒥 → ℝ) {xbar : 𝒥 → ℝ} {jStar : 𝒥}
    (huniq : IsUniqueUtilityMaximizer u (offerSet xbar) jStar) :
    IsDSPFeasible u r (prop1Lam r jStar) (prop1Nu u r xbar jStar) (prop1Mu r xbar jStar) := by
  classical
  obtain ⟨hjStar_in, huniq_lt⟩ := isUniqueUtilityMaximizer_iff.mp huniq
  refine isDSPFeasible_iff.mpr
    ⟨fun j ↦ ?_, fun j ↦ prop1Nu_nonneg u r xbar jStar j, fun j ↦ prop1Mu_nonneg r xbar jStar j⟩
  by_cases hj_in : j ∈ offerSet xbar
  · rw [prop1Nu_apply, ite_eq_left hj_in, prop1Lam_apply]
    by_cases hjj : j = jStar
    · subst hjj
      have hsum0 :
          ∑ k ∈ @Finset.filter 𝒥 (fun k ↦ u k > u j) (Classical.decPred _) Finset.univ,
            prop1Mu r xbar j k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact prop1Mu_eq_zero_of_ne r xbar fun heq ↦ (lt_irrefl (u j)) (heq ▸ hk)
      rw [hsum0]; linarith
    · have hjStar_filt :
          jStar ∈ @Finset.filter 𝒥 (fun k ↦ u k > u j) (Classical.decPred _) Finset.univ := by
        simp [huniq_lt j hj_in hjj]
      have hsum_eq :
          ∑ k ∈ @Finset.filter 𝒥 (fun k ↦ u k > u j) (Classical.decPred _) Finset.univ,
            prop1Mu r xbar jStar k = prop1Mu r xbar jStar jStar := by
        rw [← Finset.add_sum_erase _ _ hjStar_filt]
        have hrest := Finset.sum_eq_zero (s :=
          (@Finset.filter 𝒥 (fun k ↦ u k > u j) (Classical.decPred _) Finset.univ).erase jStar)
          fun k hk ↦ prop1Mu_eq_zero_of_ne r xbar (Finset.ne_of_mem_erase hk)
        linarith
      let S := @Finset.erase 𝒥 (Classical.decEq 𝒥) (offerSet xbar) jStar
      have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hjj, hj_in⟩
      have hS : S.Nonempty := ⟨j, hjS⟩
      rw [hsum_eq, prop1Mu_apply, ite_eq_left rfl, dite_eq_left hS]
      linarith [Finset.le_sup' r hjS, le_max_left (S.sup' hS r - r jStar) 0]
  · rw [prop1Nu_apply, ite_eq_right hj_in]
    linarith [le_max_left (r j - prop1Lam r jStar -
      ∑ k ∈ @Finset.filter 𝒥 (fun k ↦ u k > u j) (Classical.decPred _) Finset.univ,
        prop1Mu r xbar jStar k) 0]

/-- Evaluating the dual objective of `(prop1Lam, prop1Nu, prop1Mu)` at binary `xbar` with
`jStar ∈ offerSet xbar` recovers the chosen reward `r jStar`. -/
theorem prop1_dspObj_eq (u r : 𝒥 → ℝ) {xbar : 𝒥 → ℝ} {jStar : 𝒥}
    (hx_bin : Optimization.IsBinaryVec xbar) (hjStar : jStar ∈ offerSet xbar) :
    dspObj xbar (prop1Lam r jStar) (prop1Nu u r xbar jStar) (prop1Mu r xbar jStar) = r jStar := by
  rw [dspObj_eq_alt, prop1Lam_apply]
  have hnu_sum : ∑ j : 𝒥, prop1Nu u r xbar jStar j * xbar j = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj_in : j ∈ offerSet xbar
    · rw [prop1Nu_apply, ite_eq_left hj_in, zero_mul]
    · rw [(hx_bin j).eq_zero_of_ne_one fun h1 ↦ hj_in (mem_offerSet_iff.mpr h1), mul_zero]
  have hmu_sum : ∑ k : 𝒥, prop1Mu r xbar jStar k * (1 - xbar k) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : k = jStar
    · subst hkj; rw [mem_offerSet_iff.mp hjStar, sub_self, mul_zero]
    · rw [prop1Mu_eq_zero_of_ne r xbar hkj, zero_mul]
  rw [hnu_sum, hmu_sum, add_zero, add_zero]

/-- Analytical optimality of `(prop1Lam, prop1Nu, prop1Mu)` for the Benders dual subproblem and
strong LP duality at any binary decision `xbar` with unique utility maximizer `jStar`. -/
theorem prop1_dsp_optimal {u : 𝒥 → ℝ} (r : 𝒥 → ℝ) {xbar : 𝒥 → ℝ} {jStar : 𝒥}
    (hx_bin : Optimization.IsBinaryVec xbar)
    (huniq : IsUniqueUtilityMaximizer u (offerSet xbar) jStar) :
    IsDSPFeasible u r (prop1Lam r jStar) (prop1Nu u r xbar jStar) (prop1Mu r xbar jStar) ∧
      dspObj xbar (prop1Lam r jStar) (prop1Nu u r xbar jStar) (prop1Mu r xbar jStar) = r jStar ∧
      (∀ (lam : ℝ) (nu mu : 𝒥 → ℝ),
        IsDSPFeasible u r lam nu mu →
          dspObj xbar (prop1Lam r jStar) (prop1Nu u r xbar jStar) (prop1Mu r xbar jStar) ≤
            dspObj xbar lam nu mu) ∧
      (dspOptVal u r xbar = spOptVal u r xbar ∧ dspOptVal u r xbar = r jStar) := by
  have hd_feas := prop1_isDSPFeasible r huniq
  have hd_val := prop1_dspObj_eq u r hx_bin (isUniqueUtilityMaximizer_iff.mp huniq).1
  have hp_info := spOptVal_eq_of_unique r hx_bin huniq
  have hd_min :
      ∀ (lam : ℝ) (nu mu : 𝒥 → ℝ), IsDSPFeasible u r lam nu mu →
        dspObj xbar (prop1Lam r jStar) (prop1Nu u r xbar jStar) (prop1Mu r xbar jStar) ≤
          dspObj xbar lam nu mu := fun lam nu mu hFeas ↦ by
    rw [hd_val, ← spObj_prop1PrimalY r jStar]
    exact spObj_le_dspObj hp_info.1 hFeas
  have hd_opt : dspOptVal u r xbar = r jStar := by
    rw [dspOptVal_apply]
    have hmem : r jStar ∈ {v : ℝ | ∃ (lam : ℝ) (nu mu : 𝒥 → ℝ),
        IsDSPFeasible u r lam nu mu ∧ v = dspObj xbar lam nu mu} :=
      ⟨prop1Lam r jStar, prop1Nu u r xbar jStar, prop1Mu r xbar jStar, hd_feas, hd_val.symm⟩
    have hlb : ∀ v ∈ {v : ℝ | ∃ (lam : ℝ) (nu mu : 𝒥 → ℝ),
        IsDSPFeasible u r lam nu mu ∧ v = dspObj xbar lam nu mu}, r jStar ≤ v := by
      rintro v ⟨lam, nu, mu, hFeas, rfl⟩
      exact hd_val ▸ hd_min lam nu mu hFeas
    exact le_antisymm (csInf_le ⟨r jStar, hlb⟩ hmem) (le_csInf ⟨r jStar, hmem⟩ hlb)
  exact ⟨hd_feas, hd_val, hd_min, hd_opt.trans hp_info.2.2.symm, hd_opt⟩

/-- Global validity of `integerBendersCut` against every primal-feasible choice vector `y` at an
arbitrary vector `x : 𝒥 → ℝ`. -/
theorem spObj_le_integerBendersCut {u : 𝒥 → ℝ} (r : 𝒥 → ℝ) {xbar : 𝒥 → ℝ} {jStar : 𝒥}
    (huniq : IsUniqueUtilityMaximizer u (offerSet xbar) jStar) {x y : 𝒥 → ℝ}
    (hSP : IsSPFeasible u x y) :
    spObj r y ≤ integerBendersCut u r xbar jStar x := by
  rw [integerBendersCut_apply]; exact spObj_le_dspObj hSP (prop1_isDSPFeasible r huniq)

/-- Global validity of `integerBendersCut` as an upper bound on `spOptVal u r x` wherever the
primal subproblem is feasible. -/
theorem spOptVal_le_integerBendersCut {u : 𝒥 → ℝ} (r : 𝒥 → ℝ) {xbar : 𝒥 → ℝ} {jStar : 𝒥}
    (huniq : IsUniqueUtilityMaximizer u (offerSet xbar) jStar) {x : 𝒥 → ℝ}
    (hSP : ∃ y : 𝒥 → ℝ, IsSPFeasible u x y) :
    spOptVal u r x ≤ integerBendersCut u r xbar jStar x := by
  rw [integerBendersCut_apply]; exact spOptVal_le_dspObj hSP (prop1_isDSPFeasible r huniq)

/-- Validity and tightness of the analytical integer Benders cut at a binary point `xbar` with
unique utility maximizer `jStar`: the cut upper-bounds `spObj r y` and `spOptVal u r x` at every
primal-feasible point `x` and equals `spOptVal u r xbar` at `xbar`. -/
theorem integerBendersCut_valid_and_tight {u : 𝒥 → ℝ} (r : 𝒥 → ℝ) {xbar : 𝒥 → ℝ} {jStar : 𝒥}
    (hx_bin : Optimization.IsBinaryVec xbar)
    (huniq : IsUniqueUtilityMaximizer u (offerSet xbar) jStar) :
    (∀ (x y : 𝒥 → ℝ), IsSPFeasible u x y → spObj r y ≤ integerBendersCut u r xbar jStar x) ∧
      (∀ x : 𝒥 → ℝ, (∃ y : 𝒥 → ℝ, IsSPFeasible u x y) →
        spOptVal u r x ≤ integerBendersCut u r xbar jStar x) ∧
      integerBendersCut u r xbar jStar xbar = spOptVal u r xbar := by
  refine ⟨fun _ _ hSP ↦ spObj_le_integerBendersCut r huniq hSP,
    fun _ hSP ↦ spOptVal_le_integerBendersCut r huniq hSP, ?_⟩
  rw [integerBendersCut_apply,
    prop1_dspObj_eq u r hx_bin (isUniqueUtilityMaximizer_iff.mp huniq).1,
    (spOptVal_eq_of_unique r hx_bin huniq).2.2]

/-- Bridge from `integerBendersCut` to `PaperLib.Optimization.IsBendersCut` via sign negation. -/
theorem isBendersCut_integerBendersCut {P : Set (𝒥 → ℝ)} {u : 𝒥 → ℝ} (r : 𝒥 → ℝ)
    {xbar : 𝒥 → ℝ} {jStar : 𝒥}
    (hP : ∀ x ∈ P, ∃ y : 𝒥 → ℝ, IsSPFeasible u x y)
    (huniq : IsUniqueUtilityMaximizer u (offerSet xbar) jStar) :
    PaperLib.Optimization.IsBendersCut P (fun x ↦ -spOptVal u r x)
      (fun x ↦ -integerBendersCut u r xbar jStar x) :=
  isBendersCut_dspObj hP (prop1_isDSPFeasible r huniq)

/-- Any master-feasible pair `(x, θ)` whose scenario `i` subproblem is feasible satisfies the
integer Benders cut inequality `θ i ≤ integerBendersCut (u i) (r i) xbar jStar x`. -/
theorem IsMPFeasible.theta_le_integerBendersCut {Ω : Set (𝒥 → ℝ)} {u r : ℐ → 𝒥 → ℝ}
    {x : 𝒥 → ℝ} {θ : ℐ → ℝ} (hMP : IsMPFeasible Ω u r x θ) (i : ℐ)
    {xbar : 𝒥 → ℝ} {jStar : 𝒥}
    (huniq : IsUniqueUtilityMaximizer (u i) (offerSet xbar) jStar)
    (hSP : ∃ y : 𝒥 → ℝ, IsSPFeasible (u i) x y) :
    θ i ≤ integerBendersCut (u i) (r i) xbar jStar x :=
  ((isMPFeasible_iff.mp hMP).2 i).trans (spOptVal_le_integerBendersCut (r i) huniq hSP)

end AnalyticalIntegerSeparation

/-! ### Non-vacuity check on a 3-option assortment instance -/

section NonVacuityCheck

/-- Non-vacuity check on `Fin 3` with `u = ![1, 3, 4]`, `r = ![5, 2, 10]`, and non-singleton
incumbent `xbar = ![1, 1, 0]` (`jStar = 1`): both `prop1Mu` at `1` (`= 3`) and `prop1Nu` at `2`
(`= 8`) are strictly positive, strong duality holds at `xbar` (and at singleton `![1, 0, 0]`), the
integer Benders cut is tight at `xbar` (`= 2`) and at `![1, 0, 0]` (`= 5`), and is strictly valid
at `![1, 0, 1]` (`10 < 13`). -/
theorem threeOptionIntegerBenders_check :
    let u : Fin 3 → ℝ := ![1, 3, 4]
    let r : Fin 3 → ℝ := ![5, 2, 10]
    let xbar : Fin 3 → ℝ := ![1, 1, 0]
    let xAlt : Fin 3 → ℝ := ![1, 0, 1]
    let xSing : Fin 3 → ℝ := ![1, 0, 0]
    prop1Mu r xbar 1 1 = 3 ∧
      0 < prop1Mu r xbar 1 1 ∧
      prop1Nu u r xbar 1 2 = 8 ∧
      0 < prop1Nu u r xbar 1 2 ∧
      IsDSPFeasible u r (prop1Lam r 1) (prop1Nu u r xbar 1) (prop1Mu r xbar 1) ∧
      dspOptVal u r xbar = spOptVal u r xbar ∧
      integerBendersCut u r xbar 1 xbar = 2 ∧
      spOptVal u r xbar = 2 ∧
      spOptVal u r xAlt < integerBendersCut u r xbar 1 xAlt ∧
      spOptVal u r xSing ≤ integerBendersCut u r xbar 1 xSing ∧
      dspOptVal u r xSing = spOptVal u r xSing ∧
      spOptVal u r xSing = 5 := by
  intro u r xbar xAlt xSing
  have hxbar_bin : Optimization.IsBinaryVec xbar := fun j ↦ by
    fin_cases j <;> simp [xbar, Optimization.isBinary_iff]
  have hxAlt_bin : Optimization.IsBinaryVec xAlt := fun j ↦ by
    fin_cases j <;> simp [xAlt, Optimization.isBinary_iff]
  have hxSing_bin : Optimization.IsBinaryVec xSing := fun j ↦ by
    fin_cases j <;> simp [xSing, Optimization.isBinary_iff]
  have huniq_bar : IsUniqueUtilityMaximizer u (offerSet xbar) 1 := by
    refine isUniqueUtilityMaximizer_iff.mpr ⟨by simp [xbar], fun k hk hne ↦ ?_⟩
    fin_cases k <;> [norm_num [u]; exact absurd rfl hne; simp [xbar] at hk]
  have huniq_alt : IsUniqueUtilityMaximizer u (offerSet xAlt) 2 := by
    refine isUniqueUtilityMaximizer_iff.mpr ⟨by simp [xAlt], fun k hk hne ↦ ?_⟩
    fin_cases k <;> [norm_num [u]; simp [xAlt] at hk; exact absurd rfl hne]
  have huniq_sing : IsUniqueUtilityMaximizer u (offerSet xSing) 0 := by
    refine isUniqueUtilityMaximizer_iff.mpr ⟨by simp [xSing], fun k hk hne ↦ ?_⟩
    fin_cases k <;> [exact absurd rfl hne; simp [xSing] at hk; simp [xSing] at hk]
  let Sbar := @Finset.erase (Fin 3) (Classical.decEq (Fin 3)) (offerSet xbar) 1
  have h0_mem : (0 : Fin 3) ∈ Sbar :=
    (@Finset.mem_erase (Fin 3) (Classical.decEq (Fin 3)) 0 1 (offerSet xbar)).mpr
      ⟨by decide, by simp [xbar]⟩
  have hSbar_sub : ∀ j ∈ Sbar, j = 0 := fun j hj ↦ by
    have hj' := (@Finset.mem_erase (Fin 3) (Classical.decEq (Fin 3)) j 1 (offerSet xbar)).mp hj
    fin_cases j
    · rfl
    · exact absurd rfl hj'.1
    · have h2 := hj'.2; simp [xbar] at h2
  have hmu1 : prop1Mu r xbar 1 1 = 3 := by
    have hSbar_ne : Sbar.Nonempty := ⟨0, h0_mem⟩
    have hsup : Sbar.sup' hSbar_ne r = 5 := by
      refine le_antisymm (Finset.sup'_le hSbar_ne r fun j hj ↦ ?_) (Finset.le_sup' r h0_mem)
      rw [hSbar_sub j hj]; norm_num [r]
    rw [prop1Mu_apply, ite_eq_left rfl, dite_eq_left hSbar_ne, hsup]; norm_num [r]
  have hnu0 : prop1Nu u r xbar 1 0 = 0 :=
    (prop1Nu_apply u r xbar 1 0).trans (ite_eq_left (by simp [xbar]))
  have hnu1 : prop1Nu u r xbar 1 1 = 0 :=
    (prop1Nu_apply u r xbar 1 1).trans (ite_eq_left (by simp [xbar]))
  have hnu2 : prop1Nu u r xbar 1 2 = 8 := by
    have h2_out : (2 : Fin 3) ∉ offerSet xbar := by simp [xbar]
    have hfilt_empty :
        @Finset.filter (Fin 3) (fun k ↦ u k > u 2) (Classical.decPred _) Finset.univ = ∅ := by
      ext k; fin_cases k <;> norm_num [u]
    rw [prop1Nu_apply, ite_eq_right h2_out, hfilt_empty, Finset.sum_empty, prop1Lam_apply]
    norm_num [r]
  have hmu0 : prop1Mu r xbar 1 0 = 0 := prop1Mu_eq_zero_of_ne r xbar (by decide)
  have hmu2 : prop1Mu r xbar 1 2 = 0 := prop1Mu_eq_zero_of_ne r xbar (by decide)
  have hopt_bar := prop1_dsp_optimal r hxbar_bin huniq_bar
  have hopt_sing := prop1_dsp_optimal r hxSing_bin huniq_sing
  have hsp_bar : spOptVal u r xbar = 2 := by
    rw [(spOptVal_eq_of_unique r hxbar_bin huniq_bar).2.2]; norm_num [r]
  have hsp_alt : spOptVal u r xAlt = 10 := by
    rw [(spOptVal_eq_of_unique r hxAlt_bin huniq_alt).2.2]; norm_num [r]
  have hsp_sing : spOptVal u r xSing = 5 := by
    rw [(spOptVal_eq_of_unique r hxSing_bin huniq_sing).2.2]; norm_num [r]
  have hcut_bar : integerBendersCut u r xbar 1 xbar = 2 := by
    rw [(integerBendersCut_valid_and_tight r hxbar_bin huniq_bar).2.2, hsp_bar]
  have hcut_alt : integerBendersCut u r xbar 1 xAlt = 13 := by
    rw [integerBendersCut_apply, dspObj_apply, prop1Lam_apply, Fin.sum_univ_three,
      Fin.sum_univ_three, hmu0, hmu1, hmu2, hnu0, hnu1, hnu2]; norm_num [r, xAlt]
  have hcut_sing : integerBendersCut u r xbar 1 xSing = 5 := by
    rw [integerBendersCut_apply, dspObj_apply, prop1Lam_apply, Fin.sum_univ_three,
      Fin.sum_univ_three, hmu0, hmu1, hmu2, hnu0, hnu1, hnu2]; norm_num [r, xSing]
  exact ⟨hmu1, by linarith, hnu2, by linarith, hopt_bar.1, hopt_bar.2.2.2.1, hcut_bar, hsp_bar,
    by linarith, by linarith, hopt_sing.2.2.2.1, hsp_sing⟩

end NonVacuityCheck

end Papers.arxiv_2409_12436
