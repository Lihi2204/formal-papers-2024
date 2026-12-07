module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah K. Wyse, Eric Foxall, "Opinion
   response functions are key to understanding tipping of social conventions", arXiv:2407.20451
   (v3), https://arxiv.org/abs/2407.20451v3, DOI: https://doi.org/10.1088/1742-5468/ad86b6.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2407_20451.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ODE Equilibrium Characterization and Explicit Small-Memory Cases (`M = 1, 2, 3`)

Characterization of mean-field ODE equilibria via fixed points of the opinion response function
`Ψ_{C_M}` and explicit analysis of the `M = 1`, `M = 2`, modified `M = 2` (with combined
undecided compartments), and `M = 3` models from Wyse and Foxall (`arXiv:2407.20451v3`).

## Main declarations

- `ode_equilibrium_iff`: Theorem 2.1, characterizing ODE equilibria on the
  mass simplex `∑ x, y x = 1 - C_M` as product measures `(1 - C_M) π_r` at fixed points
  `r = Ψ_{C_M}(r)`.
- `state1A`, `state1B`, `odeVectorField_one_A`, `odeVectorField_one_B`, `solM1A`, `solM1B`,
  `solM1A_hasDerivAt`, `solM1B_hasDerivAt`, `solM1B_tendsto_zero`, `solM1A_tendsto_consensus`,
  `orfPhi_one_eq_id`: Explicit `M = 1` ODEs, closed-form exponential trajectories, asymptotic
  consensus convergence for `C_M > 0`, and `Φ_1(r) = r`.
- `state2AA`, `state2AB`, `state2BA`, `state2BB`, `odeVectorField_two_AA`, `odeVectorField_two_AB`,
  `odeVectorField_two_BA`, `odeVectorField_two_BB`, `orfPhi_two`,
  `equilibrium_two_unique_of_pos`: Four-compartment `M = 2` ODE equations, `Φ_2(r) = r`, and
  uniqueness of the consensus equilibrium `(1 - C_M, 0, 0, 0)` for `0 < C_M`.
- `ModM2State`, `modM2VectorField`, `modM2Stationary`, `modM2Phi`, `modM2Psi`,
  `modM2_equilibrium_iff`, `modM2Phi_hasDerivAt`, `modM2Phi_second_hasDerivAt`,
  `modM2Phi_strictMonoOn`, `modM2Phi_strictConvexOn`, `modM2Phi_strictConcaveOn`: Modified `M = 2`
  model with combined undecided compartment `U`, detailed balance, equilibrium characterization,
  and sigmoid convexity/concavity of `Φ^{mod}(r) = (r^2 + r) / (2 (r^2 - r + 1))`.
- `rateA_three`, `rateB_three`, `orfPhi_three`, `orfPhi_three_hasDerivAt`: Speaking rates and
  `Φ_3(r) = 3 r^2 - 2 r^3` with derivative `6 r (1 - r)` for `M = 3`.

## Source correspondence

- `main.tex` Sections 2.3.1–2.3.4, 2.4,
  3.2.1–3.2.4, Appendix A (`\eqref{sup:eq:Model_M=2_simp}`), and Appendix B.

## Formalization Notes

In `main.tex` Appendix B, the second
derivative of `Φ^{mod}(r) = (r^2 + r) / (2 (r^2 - r + 1))` is printed with numerator factor
`(-2r + 1)(-2r^2 + r + 2)`; differentiating `(r^2 + r) / (2 (r^2 - r + 1))` twice gives
`(-2r + 1)(-r^2 + r + 2) / (r^2 - r + 1)^3` (`modM2Phi_second_hasDerivAt`).
-/

public section

namespace Papers.arxiv_2407_20451

/-! ### Section 2.4: Equilibrium Characterization (`Theorem 2.1`) -/

private lemma rateOpinion_eq_ite {M : ℕ} {cM r : ℝ} {y : MemoryState M → ℝ}
    (hysum : ∑ x : MemoryState M, y x = 1 - cM) (hr : rateA cM y = r) (o : Opinion) :
    rateOpinion cM y o = if o = .A then r else 1 - r := by
  cases o with
  | A => simp [hr]
  | B => rw [rateOpinion_B, rateB_eq_one_sub_rateA hysum, hr]; simp

private lemma rateA_of_stationaryProduct {M : ℕ} (cM r : ℝ) {y : MemoryState M → ℝ}
    (hy : ∀ x : MemoryState M, y x = (1 - cM) * stationaryProduct r x) :
    rateA cM y = orfPsi M cM r := by
  rw [rateA_eq_cM_add_sum_speakProbA, orfPsi_def, orfPhi_def, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [hy x]; ring

private lemma stationaryProduct_appendTail {M : ℕ} (hm : 0 < M) (r : ℝ)
    (x : MemoryState M) (o : Opinion) :
    (if x ⟨0, hm⟩ = .A then r else 1 - r) * stationaryProduct r (appendTail x o) =
      stationaryProduct r x * (if o = .A then r else 1 - r) := by
  set f : Opinion → ℝ := fun a ↦ if a = .A then r else 1 - r
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, M = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [stationaryProduct_eq_prod, stationaryProduct_eq_prod]
  change f (x 0) * (∏ i : Fin (m + 1), f (appendTail x o i)) = (∏ i : Fin (m + 1), f (x i)) * f o
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  have htail :
      (∏ i : Fin m, f (appendTail x o (Fin.castSucc i))) = ∏ i : Fin m, f (x i.succ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hne : i.1 ≠ m := Nat.ne_of_lt i.2
    congr 1; simp [appendTail_def, hne]; rfl
  have hlast : appendTail x o (Fin.last m) = o := by simp [appendTail_def]
  rw [htail, hlast]; ring

private def prefixFilter {M : ℕ} (k : ℕ) (hk : k ≤ M)
    (p : Fin k → Opinion) : Finset (MemoryState M) :=
  Finset.univ.filter fun x : MemoryState M ↦ ∀ i : Fin k, x ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = p i

private lemma prefixFilter_sum_induction {M : ℕ} (hm : 0 < M) (cM : ℝ)
    {y : MemoryState M → ℝ} (hysum : ∑ x : MemoryState M, y x = 1 - cM)
    (heq : IsOdeEquilibrium hm cM y) :
    ∀ (k : ℕ) (hk : k ≤ M) (p : Fin k → Opinion),
      (∑ x ∈ prefixFilter k hk p, y x) = (1 - cM) * ∏ i : Fin k, rateOpinion cM y (p i) := by
  intro k; induction k with
  | zero =>
    intro hk p
    have huniv : prefixFilter (M := M) 0 hk p = Finset.univ := by
      ext x; simp only [prefixFilter, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact fun i ↦ Fin.elim0 i
    rw [huniv, hysum]; simp
  | succ k ih =>
    intro hk1 p; have hk : k ≤ M := Nat.le_of_succ_le hk1
    have hstep : (∑ x ∈ prefixFilter (k + 1) hk1 p, y x) =
        rateOpinion cM y (p 0) *
          ∑ x ∈ prefixFilter (k + 1) hk1 p, ∑ o : Opinion, y (appendTail x o) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx0 : x ⟨0, hm⟩ = p 0 := by
        simpa using (Finset.mem_filter.mp hx).2 ⟨0, Nat.zero_lt_succ k⟩
      have hode := (isOdeEquilibrium_iff hm cM y).mp heq x
      rw [odeVectorField_def, sum_preimageSet hm x y, hx0] at hode; linarith
    have hbij : (∑ x ∈ prefixFilter (k + 1) hk1 p, ∑ o : Opinion, y (appendTail x o)) =
        ∑ w ∈ prefixFilter k hk (Fin.tail p), y w := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun xo ↦ appendTail xo.1 xo.2)
        (fun w ↦ (updateState (p 0) w, w ⟨M - 1, Nat.sub_lt hm zero_lt_one⟩))
        ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro xo hxo; rcases Finset.mem_product.mp hxo with ⟨hx, _⟩
        rw [prefixFilter, Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, fun j ↦ ?_⟩
        have hjne : j.1 ≠ M - 1 := by omega
        have hxj := hx.2 j.succ
        simp only [appendTail_def, hjne, ↓reduceDIte]; simpa [Fin.tail] using hxj
      · intro w hw; rw [prefixFilter, Finset.mem_filter] at hw
        refine Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩, Finset.mem_univ _⟩
        rcases i with ⟨_ | j, hj⟩
        · simp
        · simpa [updateState_def, Fin.tail] using hw.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      · intro xo hxo; rcases Finset.mem_product.mp hxo with ⟨hx, _⟩
        have hx0 : xo.1 ⟨0, hm⟩ = p 0 := by
          simpa using (Finset.mem_filter.mp hx).2 ⟨0, Nat.zero_lt_succ k⟩
        refine Prod.ext ?_ (by simp [appendTail_def])
        ext i; rcases i with ⟨_ | j, hj⟩
        · simp [hx0]
        · have hjne : j ≠ M - 1 := by omega
          simp [updateState_def, appendTail_def, hjne]
      · intro w _; ext i; by_cases hi : i.1 = M - 1
        · have hfin : i = ⟨M - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext hi
          subst hfin; simp [appendTail_def]
        · simp [appendTail_def, updateState_def, hi]
    rw [hstep, hbij, ih hk (Fin.tail p), Fin.prod_univ_succ]; simp [Fin.tail]; ring

/-- **Theorem 2.1**: On the mass simplex `∑_{x ∈ S} y_x = 1 - C_M` with
`y ≥ 0` and `0 ≤ C_M`, `y` is an equilibrium of the mean-field ODE system `(6)` if and only if
`y = (1 - C_M) π_r` for some fixed point `r ∈ [0, 1]` of `Ψ_{C_M}`. -/
theorem ode_equilibrium_iff {M : ℕ} (hm : 0 < M) {cM : ℝ} (hc0 : 0 ≤ cM)
    {y : MemoryState M → ℝ} (hy0 : ∀ x, 0 ≤ y x) (hysum : ∑ x : MemoryState M, y x = 1 - cM) :
    IsOdeEquilibrium hm cM y ↔
      ∃ r : ℝ, IsOrfFixedPoint M cM r ∧
        ∀ x : MemoryState M, y x = (1 - cM) * stationaryProduct r x := by
  constructor
  · intro heq; set r : ℝ := rateA cM y
    have hr0 : 0 ≤ r := by
      have h1 : 0 ≤ ∑ x : MemoryState M, y x * speakProbA x :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (hy0 x) (speakProbA_nonneg x)
      have h2 := rateA_eq_cM_add_sum_speakProbA cM y; linarith
    have hr1 : r ≤ 1 := by
      have h1 : (∑ x : MemoryState M, y x * speakProbA x) ≤ ∑ x : MemoryState M, y x :=
        Finset.sum_le_sum fun x _ ↦ mul_le_of_le_one_right (hy0 x) (speakProbA_le_one x)
      have h2 := rateA_eq_cM_add_sum_speakProbA cM y; linarith
    have hy_prod : ∀ x : MemoryState M, y x = (1 - cM) * stationaryProduct r x := by
      intro x; have hM := prefixFilter_sum_induction hm cM hysum heq M (le_refl M) x
      have hsing : prefixFilter (M := M) M (le_refl M) x = {x} := by
        ext z; simp only [prefixFilter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun h ↦ funext fun i ↦ h i, fun h ↦ by subst h; intro i; rfl⟩
      rw [hsing, Finset.sum_singleton] at hM; rw [hM, stationaryProduct_eq_prod]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ rateOpinion_eq_ite hysum rfl (x i)
    refine ⟨r, (isOrfFixedPoint_iff M cM r).mpr ⟨⟨hr0, hr1⟩, ?_⟩, hy_prod⟩
    simpa [r] using rateA_of_stationaryProduct cM r hy_prod
  · rw [isOdeEquilibrium_iff]; rintro ⟨r, hr, hy_prod⟩ x
    have hr_fix : r = orfPsi M cM r := ((isOrfFixedPoint_iff M cM r).mp hr).2
    have hrateA : rateA cM y = r := by rw [rateA_of_stationaryProduct cM r hy_prod, ← hr_fix]
    have hsum_pre :
        (if x ⟨0, hm⟩ = .A then r else 1 - r) * ∑ o : Opinion, y (appendTail x o) = y x := by
      simp_rw [hy_prod]
      calc (if x ⟨0, hm⟩ = .A then r else 1 - r) *
              ∑ o : Opinion, (1 - cM) * stationaryProduct r (appendTail x o)
          = (1 - cM) * ∑ o : Opinion,
              ((if x ⟨0, hm⟩ = .A then r else 1 - r) * stationaryProduct r (appendTail x o)) := by
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ ↦ by ring
        _ = (1 - cM) * ∑ o : Opinion, (stationaryProduct r x * (if o = .A then r else 1 - r)) := by
              congr 1; refine Finset.sum_congr rfl fun o _ ↦ stationaryProduct_appendTail hm r x o
        _ = (1 - cM) * stationaryProduct r x * ∑ o : Opinion, (if o = .A then r else 1 - r) := by
              rw [← Finset.mul_sum]; ring
        _ = (1 - cM) * stationaryProduct r x := by rw [sum_opinion]; simp
    rw [odeVectorField_def, sum_preimageSet hm x y, rateOpinion_eq_ite hysum hrateA, hsum_pre,
      neg_add_cancel]

/-! ### Sections 2.3.1, 3.2.1, Appendix B: `M = 1` ODEs and Closed-Form Solution -/

/-- Memory bank of length `1` holding opinion `A`. -/
def state1A : MemoryState 1 := fun _ ↦ .A
/-- Memory bank of length `1` holding opinion `B`. -/
def state1B : MemoryState 1 := fun _ ↦ .B

@[simp] lemma state1A_apply (i : Fin 1) : state1A i = .A := by simp [state1A]
@[simp] lemma state1B_apply (i : Fin 1) : state1B i = .B := by simp [state1B]
lemma state1A_ne_state1B : state1A ≠ state1B := by intro h; have := congrFun h 0; simp at this

lemma sum_memoryState_one (f : MemoryState 1 → ℝ) :
    ∑ x : MemoryState 1, f x = f state1A + f state1B := by
  have huniv : (Finset.univ : Finset (MemoryState 1)) = {state1A, state1B} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hx : x 0 with
    | A => left; ext i; fin_cases i; simp [hx]
    | B => right; ext i; fin_cases i; simp [hx]
  rw [huniv, Finset.sum_pair state1A_ne_state1B]

@[simp] lemma countA_state1A : countA state1A = 1 := by rw [countA_def]; decide
@[simp] lemma countA_state1B : countA state1B = 0 := by rw [countA_def]; decide

/-- Speaking rate `r_A(y) = C_M + y_A` for `M = 1`. -/
lemma rateA_one (cM : ℝ) (y : MemoryState 1 → ℝ) : rateA cM y = cM + y state1A := by
  rw [rateA_eq_cM_add_sum_speakProbA, sum_memoryState_one, speakProbA_def, speakProbA_def]; simp

/-- Speaking rate `r_B(y) = y_B` for `M = 1`. -/
lemma rateB_one (y : MemoryState 1 → ℝ) : rateB y = y state1B := by
  rw [rateB_def, popB_def, popU_def, Finset.sum_filter, Finset.sum_filter,
    sum_memoryState_one, sum_memoryState_one]; simp

/-- Unreduced `M = 1` ODE vector field component for `y_A`. -/
theorem odeVectorField_one_A (hm : 0 < 1) (cM : ℝ) (y : MemoryState 1 → ℝ) :
    odeVectorField hm cM y state1A = -y state1A + (cM + y state1A) * (y state1A + y state1B) := by
  have hA : appendTail state1A .A = state1A := by ext i; fin_cases i; simp [appendTail_def]
  have hB : appendTail state1A .B = state1B := by ext i; fin_cases i; simp [appendTail_def]
  rw [odeVectorField_def, sum_preimageSet hm state1A y, sum_opinion, state1A_apply,
    rateOpinion_A, rateA_one, hA, hB]

/-- Unreduced `M = 1` ODE vector field component for `y_B`. -/
theorem odeVectorField_one_B (hm : 0 < 1) (cM : ℝ) (y : MemoryState 1 → ℝ) :
    odeVectorField hm cM y state1B = -y state1B + y state1B * (y state1A + y state1B) := by
  have hA : appendTail state1B .A = state1A := by ext i; fin_cases i; simp [appendTail_def]
  have hB : appendTail state1B .B = state1B := by ext i; fin_cases i; simp [appendTail_def]
  rw [odeVectorField_def, sum_preimageSet hm state1B y, sum_opinion, state1B_apply,
    rateOpinion_B, rateB_one, hA, hB]

/-- Reduced `M = 1` ODE equation `(7)` (`\eqref{eq:Model_M=1_simp}`) on `y_A + y_B = 1 - C_M`. -/
theorem odeVectorField_one_A_reduced (hm : 0 < 1) (cM : ℝ) {y : MemoryState 1 → ℝ}
    (hysum : y state1A + y state1B = 1 - cM) :
    odeVectorField hm cM y state1A = cM * (1 - y state1A - cM) := by
  rw [odeVectorField_one_A, hysum]; ring

/-- Simplified `M = 1` ODE equation `(5b)` on `y_A + y_B = 1 - C_M`: `dy_B/dt = -C_M y_B`. -/
theorem odeVectorField_one_B_reduced (hm : 0 < 1) (cM : ℝ) {y : MemoryState 1 → ℝ}
    (hysum : y state1A + y state1B = 1 - cM) :
    odeVectorField hm cM y state1B = -cM * y state1B := by
  rw [odeVectorField_one_B, hysum]; ring

/-- Closed-form trajectory `y_A(t) = 1 - C_M - D e^{-C_M t}` for the `M = 1` ODE system. -/
noncomputable def solM1A (cM D t : ℝ) : ℝ := 1 - cM - D * Real.exp (-cM * t)
lemma solM1A_def (cM D t : ℝ) : solM1A cM D t = 1 - cM - D * Real.exp (-cM * t) := by
  simp [solM1A]

/-- Closed-form trajectory `y_B(t) = D e^{-C_M t}` for the `M = 1` ODE system. -/
noncomputable def solM1B (cM D t : ℝ) : ℝ := D * Real.exp (-cM * t)
lemma solM1B_def (cM D t : ℝ) : solM1B cM D t = D * Real.exp (-cM * t) := by simp [solM1B]

/-- Closed-form state trajectory `t ↦ y(t) ∈ ℝ^S` for `M = 1`. -/
noncomputable def solM1 (cM D t : ℝ) : MemoryState 1 → ℝ :=
  fun x ↦ if x = state1A then solM1A cM D t else solM1B cM D t

@[simp] lemma solM1_state1A (cM D t : ℝ) : solM1 cM D t state1A = solM1A cM D t := by simp [solM1]
@[simp] lemma solM1_state1B (cM D t : ℝ) : solM1 cM D t state1B = solM1B cM D t := by
  simp [solM1, state1A_ne_state1B.symm]

lemma solM1_sum (cM D t : ℝ) : solM1A cM D t + solM1B cM D t = 1 - cM := by
  rw [solM1A_def, solM1B_def]; ring

/-- `solM1B` solves `dy_B/dt = -C_M y_B` for all `t : ℝ`. -/
theorem solM1B_hasDerivAt (cM D t : ℝ) : HasDerivAt (solM1B cM D) (-cM * solM1B cM D t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -cM * s) (-cM) t := by
    simpa using (hasDerivAt_id t).const_mul (-cM)
  have hmul : HasDerivAt (fun s : ℝ ↦ D * Real.exp (-cM * s)) (D * (Real.exp (-cM * t) * -cM)) t :=
    hlin.exp.const_mul D
  have hfn : (fun s : ℝ ↦ D * Real.exp (-cM * s)) = solM1B cM D :=
    funext fun s ↦ (solM1B_def cM D s).symm
  rw [hfn] at hmul; convert hmul using 1; rw [solM1B_def]; ring

/-- `solM1A` solves `dy_A/dt = C_M (1 - y_A - C_M)` for all `t : ℝ`. -/
theorem solM1A_hasDerivAt (cM D t : ℝ) :
    HasDerivAt (solM1A cM D) (cM * (1 - solM1A cM D t - cM)) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - cM - solM1B cM D s) (0 - -cM * solM1B cM D t) t :=
    (hasDerivAt_const t (1 - cM)).fun_sub (solM1B_hasDerivAt cM D t)
  have hfn : (fun s : ℝ ↦ 1 - cM - solM1B cM D s) = solM1A cM D :=
    funext fun s ↦ by rw [solM1A_def, solM1B_def]
  rw [hfn] at hsub; convert hsub using 1; rw [solM1A_def, solM1B_def]; ring

/-- The closed-form trajectory `solM1` solves the full `M = 1` ODE system `dy/dt = F(y)` for
every state `x : MemoryState 1` and every `t : ℝ`. -/
theorem solM1_hasDerivAt (hm : 0 < 1) (cM D t : ℝ) (x : MemoryState 1) :
    HasDerivAt (fun s ↦ solM1 cM D s x) (odeVectorField hm cM (solM1 cM D t) x) t := by
  have hsum : solM1 cM D t state1A + solM1 cM D t state1B = 1 - cM := by simp [solM1_sum]
  have hcases : x = state1A ∨ x = state1B := by
    cases hx : x 0 with
    | A => left; ext i; fin_cases i; simp [hx]
    | B => right; ext i; fin_cases i; simp [hx]
  rcases hcases with rfl | rfl
  · rw [odeVectorField_one_A_reduced hm cM hsum, solM1_state1A]
    simpa [solM1_state1A] using solM1A_hasDerivAt cM D t
  · rw [odeVectorField_one_B_reduced hm cM hsum, solM1_state1B]
    simpa [solM1_state1B] using solM1B_hasDerivAt cM D t

/-- For any positive committed minority `0 < C_M`, `y_B(t) → 0` as `t → ∞`. -/
theorem solM1B_tendsto_zero {cM : ℝ} (hc : 0 < cM) (D : ℝ) :
    Filter.Tendsto (solM1B cM D) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun t : ℝ ↦ -cM * t) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) Filter.tendsto_id
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-cM * t)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.comp Real.tendsto_exp_atBot (f := fun t : ℝ ↦ -cM * t) hlin
  have hmul : Filter.Tendsto (fun t : ℝ ↦ D * Real.exp (-cM * t)) Filter.atTop (nhds (D * 0)) :=
    hexp.const_mul D
  rw [mul_zero] at hmul
  have hfn : (fun t : ℝ ↦ D * Real.exp (-cM * t)) = solM1B cM D :=
    funext fun t ↦ (solM1B_def cM D t).symm
  rwa [hfn] at hmul

/-- For any positive committed minority `0 < C_M`, `y_A(t) → 1 - C_M` as `t → ∞`. -/
theorem solM1A_tendsto_consensus {cM : ℝ} (hc : 0 < cM) (D : ℝ) :
    Filter.Tendsto (solM1A cM D) Filter.atTop (nhds (1 - cM)) := by
  have hsub : Filter.Tendsto (fun t : ℝ ↦ 1 - cM - solM1B cM D t) Filter.atTop
      (nhds (1 - cM - 0)) :=
    (tendsto_const_nhds (x := 1 - cM)).sub (solM1B_tendsto_zero hc D)
  rw [sub_zero] at hsub
  have hfn : (fun t : ℝ ↦ 1 - cM - solM1B cM D t) = solM1A cM D :=
    funext fun t ↦ by rw [solM1A_def, solM1B_def]
  rwa [hfn] at hsub

/-- Appendix B (`M = 1`): `Φ_1(r) = r`. -/
theorem orfPhi_one_eq_id (r : ℝ) : orfPhi 1 r = r := by
  rw [orfPhi_def, sum_memoryState_one, stationaryProduct_def, stationaryProduct_def,
    speakProbA_def, speakProbA_def]; simp

/-! ### Sections 2.3.2, 3.2.2, Appendix B: `M = 2` Four-Compartment ODEs -/

/-- Memory bank `(A, A)` of length `2`. -/
def state2AA : MemoryState 2 := fun _ ↦ .A
/-- Memory bank `(A, B)` of length `2`. -/
def state2AB : MemoryState 2 := fun i ↦ if i.1 = 0 then .A else .B
/-- Memory bank `(B, A)` of length `2`. -/
def state2BA : MemoryState 2 := fun i ↦ if i.1 = 0 then .B else .A
/-- Memory bank `(B, B)` of length `2`. -/
def state2BB : MemoryState 2 := fun _ ↦ .B

@[simp] lemma state2AA_apply (i : Fin 2) : state2AA i = .A := by simp [state2AA]
@[simp] lemma state2AB_zero : state2AB 0 = .A := by simp [state2AB]
@[simp] lemma state2AB_one : state2AB 1 = .B := by simp [state2AB]
@[simp] lemma state2BA_zero : state2BA 0 = .B := by simp [state2BA]
@[simp] lemma state2BA_one : state2BA 1 = .A := by simp [state2BA]
@[simp] lemma state2BB_apply (i : Fin 2) : state2BB i = .B := by simp [state2BB]

lemma sum_memoryState_two (f : MemoryState 2 → ℝ) :
    ∑ x : MemoryState 2, f x = f state2AA + f state2AB + f state2BA + f state2BB := by
  have hbij : (∑ x : MemoryState 2, f x) =
      ∑ p : Opinion × Opinion, f (fun i : Fin 2 ↦ if i.1 = 0 then p.1 else p.2) := by
    refine Finset.sum_nbij' (fun x ↦ (x 0, x 1))
      (fun p i ↦ if i.1 = 0 then p.1 else p.2)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro x _; ext i; fin_cases i <;> rfl
    · intro p _; rfl
    · intro x _; congr 1; ext i; fin_cases i <;> rfl
  rw [hbij, Fintype.sum_prod_type, sum_opinion, sum_opinion, sum_opinion]
  have hAA : (fun i : Fin 2 ↦ if i.1 = 0 then Opinion.A else Opinion.A) = state2AA := by
    ext i; fin_cases i <;> simp
  have hAB : (fun i : Fin 2 ↦ if i.1 = 0 then Opinion.A else Opinion.B) = state2AB := by
    ext i; fin_cases i <;> simp
  have hBA : (fun i : Fin 2 ↦ if i.1 = 0 then Opinion.B else Opinion.A) = state2BA := by
    ext i; fin_cases i <;> simp
  have hBB : (fun i : Fin 2 ↦ if i.1 = 0 then Opinion.B else Opinion.B) = state2BB := by
    ext i; fin_cases i <;> simp
  rw [hAA, hAB, hBA, hBB]; ring

@[simp] lemma countA_state2AA : countA state2AA = 2 := by rw [countA_def]; decide
@[simp] lemma countA_state2AB : countA state2AB = 1 := by rw [countA_def]; decide
@[simp] lemma countA_state2BA : countA state2BA = 1 := by rw [countA_def]; decide
@[simp] lemma countA_state2BB : countA state2BB = 0 := by rw [countA_def]; decide

/-- Speaking rate `r_A(y) = C_M + y_{AA} + (1/2) (y_{AB} + y_{BA})` for `M = 2`. -/
theorem rateA_two (cM : ℝ) (y : MemoryState 2 → ℝ) :
    rateA cM y = cM + y state2AA + (1 / 2 : ℝ) * (y state2AB + y state2BA) := by
  rw [rateA_eq_cM_add_sum_speakProbA, sum_memoryState_two]
  simp only [speakProbA_def, countA_state2AA, countA_state2AB, countA_state2BA, countA_state2BB]
  norm_num; ring

/-- Speaking rate `r_B(y) = y_{BB} + (1/2) (y_{AB} + y_{BA})` for `M = 2`. -/
theorem rateB_two (y : MemoryState 2 → ℝ) :
    rateB y = y state2BB + (1 / 2 : ℝ) * (y state2AB + y state2BA) := by
  rw [rateB_def, popB_def, popU_def, Finset.sum_filter, Finset.sum_filter,
    sum_memoryState_two, sum_memoryState_two]
  simp only [countA_state2AA, countA_state2AB, countA_state2BA, countA_state2BB]
  norm_num

/-- `M = 2` ODE equation for compartment `AA`. -/
theorem odeVectorField_two_AA (hm : 0 < 2) (cM : ℝ) (y : MemoryState 2 → ℝ) :
    odeVectorField hm cM y state2AA = -y state2AA + rateA cM y * (y state2AA + y state2AB) := by
  have hA : appendTail state2AA .A = state2AA := by ext i; fin_cases i <;> simp [appendTail_def]
  have hB : appendTail state2AA .B = state2AB := by ext i; fin_cases i <;> simp [appendTail_def]
  rw [odeVectorField_def, sum_preimageSet hm state2AA y, sum_opinion, state2AA_apply,
    rateOpinion_A, hA, hB]

/-- `M = 2` ODE equation for compartment `AB`. -/
theorem odeVectorField_two_AB (hm : 0 < 2) (cM : ℝ) (y : MemoryState 2 → ℝ) :
    odeVectorField hm cM y state2AB = -y state2AB + rateA cM y * (y state2BA + y state2BB) := by
  have hA : appendTail state2AB .A = state2BA := by ext i; fin_cases i <;> simp [appendTail_def]
  have hB : appendTail state2AB .B = state2BB := by ext i; fin_cases i <;> simp [appendTail_def]
  rw [odeVectorField_def, sum_preimageSet hm state2AB y, sum_opinion,
    show state2AB ⟨0, hm⟩ = .A from state2AB_zero, rateOpinion_A, hA, hB]

/-- `M = 2` ODE equation for compartment `BA`. -/
theorem odeVectorField_two_BA (hm : 0 < 2) (cM : ℝ) (y : MemoryState 2 → ℝ) :
    odeVectorField hm cM y state2BA = -y state2BA + rateB y * (y state2AA + y state2AB) := by
  have hA : appendTail state2BA .A = state2AA := by ext i; fin_cases i <;> simp [appendTail_def]
  have hB : appendTail state2BA .B = state2AB := by ext i; fin_cases i <;> simp [appendTail_def]
  rw [odeVectorField_def, sum_preimageSet hm state2BA y, sum_opinion,
    show state2BA ⟨0, hm⟩ = .B from state2BA_zero, rateOpinion_B, hA, hB]

/-- `M = 2` ODE equation for compartment `BB`. -/
theorem odeVectorField_two_BB (hm : 0 < 2) (cM : ℝ) (y : MemoryState 2 → ℝ) :
    odeVectorField hm cM y state2BB = -y state2BB + rateB y * (y state2BA + y state2BB) := by
  have hA : appendTail state2BB .A = state2BA := by ext i; fin_cases i <;> simp [appendTail_def]
  have hB : appendTail state2BB .B = state2BB := by ext i; fin_cases i <;> simp [appendTail_def]
  rw [odeVectorField_def, sum_preimageSet hm state2BB y, sum_opinion, state2BB_apply,
    rateOpinion_B, hA, hB]

/-- Appendix B (`M = 2`): `Φ_2(r) = r`. -/
theorem orfPhi_two (r : ℝ) : orfPhi 2 r = r := by
  rw [orfPhi_def, sum_memoryState_two]
  simp only [stationaryProduct_def, speakProbA_def, countA_state2AA, countA_state2AB,
    countA_state2BA, countA_state2BB]
  norm_num; ring

/-- For `0 < C_M`, the unique equilibrium of the 4-compartment `M = 2` ODE system on the mass
simplex is consensus on `A`, namely `(y_{AA}, y_{AB}, y_{BA}, y_{BB}) = (1 - C_M, 0, 0, 0)`. -/
theorem equilibrium_two_unique_of_pos (hm : 0 < 2) {cM : ℝ} (hc0 : 0 < cM)
    {y : MemoryState 2 → ℝ} (hy0 : ∀ x, 0 ≤ y x) (hysum : ∑ x : MemoryState 2, y x = 1 - cM) :
    IsOdeEquilibrium hm cM y ↔
      y state2AA = 1 - cM ∧ y state2AB = 0 ∧ y state2BA = 0 ∧ y state2BB = 0 := by
  rw [ode_equilibrium_iff hm (le_of_lt hc0) hy0 hysum]
  constructor
  · rintro ⟨r, hr, hy_prod⟩
    have hr_fix : r = cM + (1 - cM) * r := by
      have h1 := ((isOrfFixedPoint_iff 2 cM r).mp hr).2; rwa [orfPsi_def, orfPhi_two] at h1
    have hr_eq : r = 1 := by
      have hfac : cM * (r - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hc | hsub <;> linarith
    subst hr_eq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hy_prod state2AA, stationaryProduct_def]; simp
    · rw [hy_prod state2AB, stationaryProduct_def]; simp
    · rw [hy_prod state2BA, stationaryProduct_def]; simp
    · rw [hy_prod state2BB, stationaryProduct_def]; simp
  · rintro ⟨hAA, hAB, hBA, hBB⟩
    refine ⟨1, (isOrfFixedPoint_iff 2 cM 1).mpr ⟨⟨zero_le_one, le_refl 1⟩, ?_⟩, ?_⟩
    · rw [orfPsi_def, orfPhi_two]; ring
    · intro x
      have hcases : x = state2AA ∨ x = state2AB ∨ x = state2BA ∨ x = state2BB := by
        cases hx0 : x 0 <;> cases hx1 : x 1
        · left; ext i; fin_cases i <;> simp [hx0, hx1]
        · right; left; ext i; fin_cases i <;> simp [hx0, hx1]
        · right; right; left; ext i; fin_cases i <;> simp [hx0, hx1]
        · right; right; right; ext i; fin_cases i <;> simp [hx0, hx1]
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [hAA, stationaryProduct_def]; simp
      · rw [hAB, stationaryProduct_def]; simp
      · rw [hBA, stationaryProduct_def]; simp
      · rw [hBB, stationaryProduct_def]; simp

/-! ### Sections 2.3.3, 3.2.3, Appendix A, Appendix B: Modified `M = 2` Model -/

/-- Compartment state space `{AA, U, BB}` for the modified `M = 2` ODE model with combined
undecided individuals (`Section 2.3.3`, `Appendix A`). -/
inductive ModM2State : Type | AA | U | BB deriving DecidableEq, Repr

instance : Fintype ModM2State where
  elems := {.AA, .U, .BB}
  complete := by rintro (_ | _ | _) <;> simp

@[simp] lemma card_modM2State : Fintype.card ModM2State = 3 := rfl

lemma sum_modM2State (f : ModM2State → ℝ) :
    ∑ s : ModM2State, f s = f .AA + f .U + f .BB := by
  change ∑ s ∈ ({.AA, .U, .BB} : Finset ModM2State), f s = f .AA + f .U + f .BB
  simp [Finset.sum_insert, add_assoc]

/-- Speaking/listening rate `r_A(y) = C_M + y_{AA} + (1/2) y_U` in the modified `M = 2` model. -/
noncomputable def modM2RateA (cM : ℝ) (y : ModM2State → ℝ) : ℝ := cM + y .AA + (1 / 2 : ℝ) * y .U
lemma modM2RateA_def (cM : ℝ) (y : ModM2State → ℝ) :
    modM2RateA cM y = cM + y .AA + (1 / 2 : ℝ) * y .U := by simp [modM2RateA]

/-- Speaking/listening rate `r_B(y) = y_{BB} + (1/2) y_U` in the modified `M = 2` model. -/
noncomputable def modM2RateB (y : ModM2State → ℝ) : ℝ := y .BB + (1 / 2 : ℝ) * y .U
lemma modM2RateB_def (y : ModM2State → ℝ) :
    modM2RateB y = y .BB + (1 / 2 : ℝ) * y .U := by simp [modM2RateB]

lemma modM2RateB_eq_one_sub_modM2RateA {cM : ℝ} {y : ModM2State → ℝ}
    (hy : ∑ s : ModM2State, y s = 1 - cM) :
    modM2RateB y = 1 - modM2RateA cM y := by
  rw [sum_modM2State] at hy; rw [modM2RateA_def, modM2RateB_def]; linarith

/-- Right-hand side of the modified `M = 2` ODE system `(A.1)` (`\eqref{sup:eq:Model_M=2_simp}`). -/
noncomputable def modM2VectorField (cM : ℝ) (y : ModM2State → ℝ) : ModM2State → ℝ
  | .AA => modM2RateA cM y * y .U - modM2RateB y * y .AA
  | .U  => modM2RateB y * y .AA + modM2RateA cM y * y .BB -
            (modM2RateA cM y + modM2RateB y) * y .U
  | .BB => modM2RateB y * y .U - modM2RateA cM y * y .BB

@[simp] lemma modM2VectorField_AA (cM : ℝ) (y : ModM2State → ℝ) :
    modM2VectorField cM y .AA = modM2RateA cM y * y .U - modM2RateB y * y .AA := by
  simp [modM2VectorField]
@[simp] lemma modM2VectorField_U (cM : ℝ) (y : ModM2State → ℝ) :
    modM2VectorField cM y .U = modM2RateB y * y .AA + modM2RateA cM y * y .BB -
      (modM2RateA cM y + modM2RateB y) * y .U := by simp [modM2VectorField]
@[simp] lemma modM2VectorField_BB (cM : ℝ) (y : ModM2State → ℝ) :
    modM2VectorField cM y .BB = modM2RateB y * y .U - modM2RateA cM y * y .BB := by
  simp [modM2VectorField]

/-- Equilibrium condition `F(y) = 0` for the modified `M = 2` ODE system `(A.1)`. -/
def IsModM2Equilibrium (cM : ℝ) (y : ModM2State → ℝ) : Prop :=
  ∀ s : ModM2State, modM2VectorField cM y s = 0

@[simp] lemma isModM2Equilibrium_iff (cM : ℝ) (y : ModM2State → ℝ) :
    IsModM2Equilibrium cM y ↔ ∀ s : ModM2State, modM2VectorField cM y s = 0 := Iff.rfl

private lemma denom_modM2_pos (r : ℝ) : 0 < r ^ 2 - r + 1 := by
  nlinarith [sq_nonneg (r - 1 / 2)]

/-- Stationary distribution `π_r` on `{AA, U, BB}` of the decoupled modified `M = 2` chain. -/
noncomputable def modM2Stationary (r : ℝ) : ModM2State → ℝ
  | .AA => r ^ 2 / (r ^ 2 - r + 1)
  | .U  => r * (1 - r) / (r ^ 2 - r + 1)
  | .BB => (1 - r) ^ 2 / (r ^ 2 - r + 1)

@[simp] lemma modM2Stationary_AA (r : ℝ) : modM2Stationary r .AA = r ^ 2 / (r ^ 2 - r + 1) := by
  simp [modM2Stationary]
@[simp] lemma modM2Stationary_U (r : ℝ) :
    modM2Stationary r .U = r * (1 - r) / (r ^ 2 - r + 1) := by simp [modM2Stationary]
@[simp] lemma modM2Stationary_BB (r : ℝ) :
    modM2Stationary r .BB = (1 - r) ^ 2 / (r ^ 2 - r + 1) := by simp [modM2Stationary]

lemma sum_modM2Stationary_eq_one (r : ℝ) : ∑ s : ModM2State, modM2Stationary r s = 1 := by
  have hden : r ^ 2 - r + 1 ≠ 0 := ne_of_gt (denom_modM2_pos r)
  rw [sum_modM2State, modM2Stationary_AA, modM2Stationary_U, modM2Stationary_BB,
    ← add_div, ← add_div, div_eq_iff hden]; ring

/-- Detailed balance between `AA` and `U`: `(1 - r) π_r(AA) = r π_r(U)`. -/
theorem modM2Stationary_detailed_balance_AU (r : ℝ) :
    (1 - r) * modM2Stationary r .AA = r * modM2Stationary r .U := by
  rw [modM2Stationary_AA, modM2Stationary_U]; ring

/-- Detailed balance between `U` and `BB`: `(1 - r) π_r(U) = r π_r(BB)`. -/
theorem modM2Stationary_detailed_balance_UB (r : ℝ) :
    (1 - r) * modM2Stationary r .U = r * modM2Stationary r .BB := by
  rw [modM2Stationary_U, modM2Stationary_BB]; ring

/-- Opinion response function `Φ^{mod}(r) = (r^2 + r) / (2 (r^2 - r + 1))` for the modified
`M = 2` model with combined undecided compartments (`Appendix B`). -/
noncomputable def modM2Phi (r : ℝ) : ℝ := (r ^ 2 + r) / (2 * (r ^ 2 - r + 1))
lemma modM2Phi_def (r : ℝ) : modM2Phi r = (r ^ 2 + r) / (2 * (r ^ 2 - r + 1)) := by simp [modM2Phi]

lemma modM2Phi_eq_stationary_sum (r : ℝ) :
    modM2Phi r = modM2Stationary r .AA + (1 / 2 : ℝ) * modM2Stationary r .U := by
  have hden : r ^ 2 - r + 1 ≠ 0 := ne_of_gt (denom_modM2_pos r)
  rw [modM2Phi_def, modM2Stationary_AA, modM2Stationary_U,
    div_eq_iff (mul_ne_zero two_ne_zero hden)]
  calc r ^ 2 + r = (2 * r ^ 2 + r * (1 - r)) * 1 := by ring
    _ = (2 * r ^ 2 + r * (1 - r)) * ((r ^ 2 - r + 1) / (r ^ 2 - r + 1)) := by rw [div_self hden]
    _ = (r ^ 2 / (r ^ 2 - r + 1) + 1 / 2 * (r * (1 - r) / (r ^ 2 - r + 1))) *
          (2 * (r ^ 2 - r + 1)) := by ring

/-- Opinion response function `Ψ^{mod}_{C_M}(r) = C_M + (1 - C_M) Φ^{mod}(r)` for the modified
`M = 2` model (`Appendix B`). -/
noncomputable def modM2Psi (cM r : ℝ) : ℝ := cM + (1 - cM) * modM2Phi r
lemma modM2Psi_def (cM r : ℝ) : modM2Psi cM r = cM + (1 - cM) * modM2Phi r := by simp [modM2Psi]

/-- **Appendix B**: On `y_{AA} + y_U + y_{BB} = 1 - C_M` with
`y ≥ 0` and `0 ≤ C_M`, `y` is an equilibrium of the modified `M = 2` ODE system `(A.1)` iff
`y = (1 - C_M) π_r` for some `r ∈ [0, 1]` satisfying `r = Ψ^{mod}_{C_M}(r)`. -/
theorem modM2_equilibrium_iff {cM : ℝ} (hc0 : 0 ≤ cM)
    {y : ModM2State → ℝ} (hy0 : ∀ s, 0 ≤ y s) (hysum : ∑ s : ModM2State, y s = 1 - cM) :
    IsModM2Equilibrium cM y ↔
      ∃ r ∈ Set.Icc (0 : ℝ) 1,
        r = modM2Psi cM r ∧ ∀ s : ModM2State, y s = (1 - cM) * modM2Stationary r s := by
  have hysum' : y .AA + y .U + y .BB - (1 - cM) = 0 := by rw [sum_modM2State] at hysum; linarith
  constructor
  · intro heq; obtain ⟨r, hr_def⟩ : ∃ r, r = modM2RateA cM y := ⟨_, rfl⟩
    have hr_eq : r = cM + y .AA + (1 / 2 : ℝ) * y .U := hr_def.trans (modM2RateA_def cM y)
    have hr0 : 0 ≤ r := by have := hy0 .AA; have := hy0 .U; linarith
    have hr1 : r ≤ 1 := by have := hy0 .U; have := hy0 .BB; linarith
    have hrB : modM2RateB y = 1 - r := by rw [modM2RateB_eq_one_sub_modM2RateA hysum, ← hr_def]
    have hE1 : (1 - r) * y .AA - r * y .U = 0 := by
      have h := heq .AA; rw [modM2VectorField_AA, ← hr_def, hrB] at h; linarith
    have hE2 : (1 - r) * y .U - r * y .BB = 0 := by
      have h := heq .BB; rw [modM2VectorField_BB, ← hr_def, hrB] at h; linarith
    have hden : r ^ 2 - r + 1 ≠ 0 := ne_of_gt (denom_modM2_pos r)
    have hAA_eq : y .AA = (1 - cM) * modM2Stationary r .AA := by
      rw [modM2Stationary_AA, mul_div_assoc', eq_div_iff hden]
      linear_combination hE1 + r * hE2 + r ^ 2 * hysum'
    have hU_eq : y .U = (1 - cM) * modM2Stationary r .U := by
      rw [modM2Stationary_U, mul_div_assoc', eq_div_iff hden]
      linear_combination -r * hE1 + (1 - r) * hE2 + r * (1 - r) * hysum'
    have hBB_eq : y .BB = (1 - cM) * modM2Stationary r .BB := by
      rw [modM2Stationary_BB, mul_div_assoc', eq_div_iff hden]
      linear_combination -(1 - r) * hE1 - hE2 + (1 - r) ^ 2 * hysum'
    have hy_stat : ∀ s : ModM2State, y s = (1 - cM) * modM2Stationary r s := by
      rintro (_ | _ | _) <;> assumption
    refine ⟨r, ⟨hr0, hr1⟩, ?_, hy_stat⟩
    rw [modM2Psi_def, modM2Phi_eq_stationary_sum]; conv_lhs => rw [hr_eq]
    rw [hAA_eq, hU_eq]; ring
  · rintro ⟨r, _, hr_fix, hy_stat⟩
    have hrA : modM2RateA cM y = r := by
      rw [modM2RateA_def, hy_stat .AA, hy_stat .U]
      have hpsi : cM + (1 - cM) * modM2Phi r = r := (modM2Psi_def cM r).symm.trans hr_fix.symm
      rw [modM2Phi_eq_stationary_sum] at hpsi; linarith
    have hrB : modM2RateB y = 1 - r := by rw [modM2RateB_eq_one_sub_modM2RateA hysum, hrA]
    rintro (_ | _ | _)
    · rw [modM2VectorField_AA, hrA, hrB, hy_stat .U, hy_stat .AA]
      have hdb := modM2Stationary_detailed_balance_AU r; linear_combination -(1 - cM) * hdb
    · rw [modM2VectorField_U, hrA, hrB, hy_stat .AA, hy_stat .BB, hy_stat .U]
      have hdb1 := modM2Stationary_detailed_balance_AU r
      have hdb2 := modM2Stationary_detailed_balance_UB r
      linear_combination (1 - cM) * (hdb1 - hdb2)
    · rw [modM2VectorField_BB, hrA, hrB, hy_stat .U, hy_stat .BB]
      have hdb := modM2Stationary_detailed_balance_UB r; linear_combination (1 - cM) * hdb

@[simp] lemma modM2Phi_zero : modM2Phi 0 = 0 := by rw [modM2Phi_def]; norm_num
lemma modM2Phi_half : modM2Phi (1 / 2) = 1 / 2 := by rw [modM2Phi_def]; norm_num
@[simp] lemma modM2Phi_one : modM2Phi 1 = 1 := by rw [modM2Phi_def]; norm_num

/-- Symmetry `Φ^{mod}(1 - r) = 1 - Φ^{mod}(r)`. -/
theorem modM2Phi_symm (r : ℝ) : modM2Phi (1 - r) = 1 - modM2Phi r := by
  have hd1 : 2 * (r ^ 2 - r + 1) ≠ 0 := by linarith [denom_modM2_pos r]
  have hd2 : 2 * ((1 - r) ^ 2 - (1 - r) + 1) ≠ 0 := by
    have := denom_modM2_pos (1 - r); linarith
  rw [modM2Phi_def, modM2Phi_def, eq_sub_iff_add_eq, div_add_div _ _ hd2 hd1,
    div_eq_iff (mul_ne_zero hd2 hd1)]; ring

/-- First derivative of `Φ^{mod}`: `(Φ^{mod})'(r) = (-2 r^2 + 2 r + 1) / (2 (r^2 - r + 1)^2)`. -/
theorem modM2Phi_hasDerivAt (r : ℝ) :
    HasDerivAt modM2Phi ((-2 * r ^ 2 + 2 * r + 1) / (2 * (r ^ 2 - r + 1) ^ 2)) r := by
  have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 + x) (2 * r + 1) r := hp2.fun_add (hasDerivAt_id r)
  have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 - x + 1) (2 * r - 1) r :=
    (hp2.fun_sub (hasDerivAt_id r)).add_const 1
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * (x ^ 2 - x + 1)) (2 * (2 * r - 1)) r :=
    hinner.const_mul 2
  have hne : 2 * (r ^ 2 - r + 1) ≠ 0 := by linarith [denom_modM2_pos r]
  have hdiv : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + x) / (2 * (x ^ 2 - x + 1))) _ r :=
    hnum.div hden hne
  have hfn : (fun x : ℝ ↦ (x ^ 2 + x) / (2 * (x ^ 2 - x + 1))) = modM2Phi :=
    funext fun x ↦ (modM2Phi_def x).symm
  rw [hfn] at hdiv; convert hdiv using 1; have hpos := denom_modM2_pos r; field_simp; ring

/-- Second derivative of `Φ^{mod}`:
`(Φ^{mod})''(r) = (-2 r + 1) (-r^2 + r + 2) / (r^2 - r + 1)^3`. -/
theorem modM2Phi_second_hasDerivAt (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (-2 * x ^ 2 + 2 * x + 1) / (2 * (x ^ 2 - x + 1) ^ 2))
      ((-2 * r + 1) * (-r ^ 2 + r + 2) / (r ^ 2 - r + 1) ^ 3) r := by
  have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have hnum : HasDerivAt (fun x : ℝ ↦ -2 * x ^ 2 + 2 * x + 1) (-2 * (2 * r) + 2 * 1) r :=
    ((hp2.const_mul (-2)).fun_add ((hasDerivAt_id r).const_mul 2)).add_const 1
  have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 - x + 1) (2 * r - 1) r :=
    (hp2.fun_sub (hasDerivAt_id r)).add_const 1
  have hsq : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - x + 1) ^ 2)
      (2 * (r ^ 2 - r + 1) * (2 * r - 1)) r := by simpa using hinner.fun_pow 2
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * (x ^ 2 - x + 1) ^ 2)
      (2 * (2 * (r ^ 2 - r + 1) * (2 * r - 1))) r := hsq.const_mul 2
  have hpos := denom_modM2_pos r
  have hne : 2 * (r ^ 2 - r + 1) ^ 2 ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun x : ℝ ↦ (-2 * x ^ 2 + 2 * x + 1) / (2 * (x ^ 2 - x + 1) ^ 2)) _ r :=
    hnum.div hden hne
  convert hdiv using 1; field_simp; ring

/-- `Φ^{mod}(r) > 0` for all `r > 0` (in particular on `(0, 1/2]`). -/
theorem modM2Phi_pos {r : ℝ} (hr : 0 < r) : 0 < modM2Phi r := by
  rw [modM2Phi_def]
  have hnum : 0 < r ^ 2 + r := by nlinarith
  have hden : 0 < 2 * (r ^ 2 - r + 1) := by linarith [denom_modM2_pos r]
  exact div_pos hnum hden

/-- `(Φ^{mod})'(r) > 0` for all `r ∈ [0, 1]` (in particular on `(0, 1/2]`). -/
theorem modM2Phi_deriv_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < (-2 * r ^ 2 + 2 * r + 1) / (2 * (r ^ 2 - r + 1) ^ 2) := by
  have hnum : 0 < -2 * r ^ 2 + 2 * r + 1 := by nlinarith
  have hpos := denom_modM2_pos r; have hden : 0 < 2 * (r ^ 2 - r + 1) ^ 2 := by positivity
  exact div_pos hnum hden

private lemma continuousOn_modM2Phi (s : Set ℝ) : ContinuousOn modM2Phi s :=
  (continuous_iff_continuousAt.mpr fun x ↦ (modM2Phi_hasDerivAt x).continuousAt).continuousOn

private lemma continuousOn_modM2Phi_deriv (s : Set ℝ) :
    ContinuousOn (fun x : ℝ ↦ (-2 * x ^ 2 + 2 * x + 1) / (2 * (x ^ 2 - x + 1) ^ 2)) s :=
  (continuous_iff_continuousAt.mpr fun x ↦ (modM2Phi_second_hasDerivAt x).continuousAt).continuousOn

/-- `(Φ^{mod})'` is strictly increasing on `[0, 1/2]`. -/
theorem modM2Phi_deriv_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ (-2 * x ^ 2 + 2 * x + 1) / (2 * (x ^ 2 - x + 1) ^ 2))
      (Set.Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) (1 / 2)) (continuousOn_modM2Phi_deriv _) ?_
  intro x hx; rw [interior_Icc] at hx; rw [(modM2Phi_second_hasDerivAt x).deriv]
  have h1 : 0 < -2 * x + 1 := by linarith [hx.2]
  have h2 : 0 < -x ^ 2 + x + 2 := by nlinarith [hx.1, hx.2]
  have hpos := denom_modM2_pos x; have hden : 0 < (x ^ 2 - x + 1) ^ 3 := by positivity
  exact div_pos (mul_pos h1 h2) hden

/-- `Φ^{mod}` is strictly increasing on `[0, 1]`. -/
theorem modM2Phi_strictMonoOn : StrictMonoOn modM2Phi (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) (continuousOn_modM2Phi _) ?_
  intro x hx; rw [interior_Icc] at hx; rw [(modM2Phi_hasDerivAt x).deriv]
  exact modM2Phi_deriv_pos (le_of_lt hx.1) (le_of_lt hx.2)

/-- `Φ^{mod}` is strictly convex on `[0, 1/2]`. -/
theorem modM2Phi_strictConvexOn : StrictConvexOn ℝ (Set.Icc 0 (1 / 2)) modM2Phi := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc (0 : ℝ) (1 / 2))
    (continuousOn_modM2Phi _) ?_
  have heq : Set.EqOn (deriv modM2Phi)
      (fun x : ℝ ↦ (-2 * x ^ 2 + 2 * x + 1) / (2 * (x ^ 2 - x + 1) ^ 2))
      (interior (Set.Icc (0 : ℝ) (1 / 2))) := fun x _ ↦ (modM2Phi_hasDerivAt x).deriv
  exact (modM2Phi_deriv_strictMonoOn.mono interior_subset).congr heq.symm

/-- `Φ^{mod}` is strictly concave on `[1/2, 1]`. -/
theorem modM2Phi_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc (1 / 2) 1) modM2Phi := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc (1 / 2 : ℝ) 1)
    (continuousOn_modM2Phi _) ?_
  have hanti :
      StrictAntiOn (fun x : ℝ ↦ (-2 * x ^ 2 + 2 * x + 1) / (2 * (x ^ 2 - x + 1) ^ 2))
        (Set.Icc (1 / 2) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 2 : ℝ) 1) (continuousOn_modM2Phi_deriv _) ?_
    intro x hx; rw [interior_Icc] at hx; rw [(modM2Phi_second_hasDerivAt x).deriv]
    have h1 : -2 * x + 1 < 0 := by linarith [hx.1]
    have h2 : 0 < -x ^ 2 + x + 2 := by nlinarith [hx.1, hx.2]
    have hpos := denom_modM2_pos x; have hden : 0 < (x ^ 2 - x + 1) ^ 3 := by positivity
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 h2) hden
  have heq : Set.EqOn (deriv modM2Phi)
      (fun x : ℝ ↦ (-2 * x ^ 2 + 2 * x + 1) / (2 * (x ^ 2 - x + 1) ^ 2))
      (interior (Set.Icc (1 / 2 : ℝ) 1)) := fun x _ ↦ (modM2Phi_hasDerivAt x).deriv
  exact (hanti.mono interior_subset).congr heq.symm

/-! ### Sections 2.3.4, Appendix B: `M = 3` Rates and Opinion Response Function -/

/-- Construct a length-`3` memory bank from three opinions `(o₁, o₂, o₃)`. -/
def mkState3 (o₁ o₂ o₃ : Opinion) : MemoryState 3 :=
  fun i ↦ if i.1 = 0 then o₁ else if i.1 = 1 then o₂ else o₃

/-- Memory bank `(A, A, A)` of length `3`. -/
def state3AAA : MemoryState 3 := mkState3 .A .A .A
/-- Memory bank `(A, A, B)` of length `3`. -/
def state3AAB : MemoryState 3 := mkState3 .A .A .B
/-- Memory bank `(A, B, A)` of length `3`. -/
def state3ABA : MemoryState 3 := mkState3 .A .B .A
/-- Memory bank `(A, B, B)` of length `3`. -/
def state3ABB : MemoryState 3 := mkState3 .A .B .B
/-- Memory bank `(B, A, A)` of length `3`. -/
def state3BAA : MemoryState 3 := mkState3 .B .A .A
/-- Memory bank `(B, A, B)` of length `3`. -/
def state3BAB : MemoryState 3 := mkState3 .B .A .B
/-- Memory bank `(B, B, A)` of length `3`. -/
def state3BBA : MemoryState 3 := mkState3 .B .B .A
/-- Memory bank `(B, B, B)` of length `3`. -/
def state3BBB : MemoryState 3 := mkState3 .B .B .B

lemma sum_memoryState_three (f : MemoryState 3 → ℝ) :
    ∑ x : MemoryState 3, f x =
      f state3AAA + f state3AAB + f state3ABA + f state3ABB +
        f state3BAA + f state3BAB + f state3BBA + f state3BBB := by
  have hbij : (∑ x : MemoryState 3, f x) =
      ∑ p : Opinion × Opinion × Opinion, f (mkState3 p.1 p.2.1 p.2.2) := by
    refine Finset.sum_nbij' (fun x ↦ (x 0, x 1, x 2)) (fun p ↦ mkState3 p.1 p.2.1 p.2.2)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro x _; ext i; fin_cases i <;> rfl
    · intro ⟨o₁, o₂, o₃⟩ _; rfl
    · intro x _; congr 1; ext i; fin_cases i <;> rfl
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [sum_opinion]
  simp_rw [sum_opinion]
  change f state3AAA + f state3AAB + (f state3ABA + f state3ABB) +
    (f state3BAA + f state3BAB + (f state3BBA + f state3BBB)) = _
  ring

@[simp] lemma countA_state3AAA : countA state3AAA = 3 := by rw [countA_def]; decide
@[simp] lemma countA_state3AAB : countA state3AAB = 2 := by rw [countA_def]; decide
@[simp] lemma countA_state3ABA : countA state3ABA = 2 := by rw [countA_def]; decide
@[simp] lemma countA_state3ABB : countA state3ABB = 1 := by rw [countA_def]; decide
@[simp] lemma countA_state3BAA : countA state3BAA = 2 := by rw [countA_def]; decide
@[simp] lemma countA_state3BAB : countA state3BAB = 1 := by rw [countA_def]; decide
@[simp] lemma countA_state3BBA : countA state3BBA = 1 := by rw [countA_def]; decide
@[simp] lemma countA_state3BBB : countA state3BBB = 0 := by rw [countA_def]; decide

/-- Section 2.3.4: `r_A(y) = C_M + y_{AAA} + y_{AAB} + y_{ABA} + y_{BAA}` for `M = 3`. -/
theorem rateA_three (cM : ℝ) (y : MemoryState 3 → ℝ) :
    rateA cM y = cM + y state3AAA + y state3AAB + y state3ABA + y state3BAA := by
  rw [rateA_eq_cM_add_sum_speakProbA, sum_memoryState_three]
  simp only [speakProbA_def, countA_state3AAA, countA_state3AAB, countA_state3ABA,
    countA_state3ABB, countA_state3BAA, countA_state3BAB, countA_state3BBA, countA_state3BBB]
  norm_num; ring

/-- Section 2.3.4: `r_B(y) = y_{BBB} + y_{BBA} + y_{BAB} + y_{ABB}` for `M = 3`. -/
theorem rateB_three (y : MemoryState 3 → ℝ) :
    rateB y = y state3BBB + y state3BBA + y state3BAB + y state3ABB := by
  rw [rateB_def, popB_def, popU_def, Finset.sum_filter, Finset.sum_filter,
    sum_memoryState_three, sum_memoryState_three]
  simp only [countA_state3AAA, countA_state3AAB, countA_state3ABA, countA_state3ABB,
    countA_state3BAA, countA_state3BAB, countA_state3BBA, countA_state3BBB]
  norm_num; ring

/-- Appendix B (`M = 3`): `Φ_3(r) = 3 r^2 - 2 r^3`. -/
theorem orfPhi_three (r : ℝ) : orfPhi 3 r = 3 * r ^ 2 - 2 * r ^ 3 := by
  rw [orfPhi_def, sum_memoryState_three]
  simp only [stationaryProduct_def, speakProbA_def, countA_state3AAA, countA_state3AAB,
    countA_state3ABA, countA_state3ABB, countA_state3BAA, countA_state3BAB, countA_state3BBA,
    countA_state3BBB]
  norm_num; ring

/-- Appendix B (`M = 3`): `Φ_3'(r) = 6 r (1 - r)`. -/
theorem orfPhi_three_hasDerivAt (r : ℝ) :
    HasDerivAt (orfPhi 3) (6 * r * (1 - r)) r := by
  have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * r ^ 2) r := by simpa using hasDerivAt_pow 3 r
  have hsub : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) (3 * (2 * r) - 2 * (3 * r ^ 2)) r :=
    (hp2.const_mul 3).fun_sub (hp3.const_mul 2)
  have hfn : (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) = orfPhi 3 :=
    funext fun x ↦ (orfPhi_three x).symm
  rw [hfn] at hsub; convert hsub using 1; ring

end Papers.arxiv_2407_20451
