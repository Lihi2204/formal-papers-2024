module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Campos, Daniil Rabinovich, Alexey
   Uvarov, "Depth scaling of unstructured search via quantum approximate optimization",
   arXiv:2403.15540, https://arxiv.org/abs/2403.15540, DOI:
   https://doi.org/10.1103/PhysRevA.110.012428. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2403_15540.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Order Suzuki-Trotter Product Formulas and Order Theorem (`arXiv:2403.15540`)

This module formalizes the recursive Suzuki-Trotter product formulas `S_2` and `S_{2k}`
(Section II.C, Eqs. 8–9), their step-time schedules and symmetries, and Suzuki's (1976) order-`2k`
approximation theorem (`suzukiOp_order`), providing the foundation for the commutator-scaling
error bound in `TrotterError.lean` and QAOA angle recovery in `QaoaRecovery.lean`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) directly from calculus and variation of parameters.

## Main definitions

- `suzukiCoeff`, `suzukiStages`, `suzukiTimes`: Suzuki recursion coefficient
  `u_k = 1 / (4 - 4^{1/(2k-1)})`, stage count `Υ_{2k} = 5^{k-1}`, and step-time weight list.
- `s2Matrix`, `suzukiMatrix`: matrix product formulas `S_2(t)` and `S_{2k}(t)` (Eqs. 8–9).
- `matComm`, `nestedCommNormSum`: Lie bracket `[A, B] = A B - B A` and nested commutator norm
  sum `δ_q(H_1, H_2) = ∑_{μ_1, ..., μ_{q+1}} ‖[H_{μ_{q+1}}, ..., [H_{μ_2}, H_{μ_1}]...]‖_2`
  (Eq. 12).
## Main results

- `suzukiCoeff_bounds`, `suzukiCoeff_cancel`: bounds `1/3 < u_k < 1/2` and cancellation
  `4 u_k^{2k-1} + (1 - 4 u_k)^{2k-1} = 0`.
- `suzukiTimes_length`, `suzukiTimes_sum`, `suzukiTimes_abs_sum_le`, `suzukiTimes_reverse`:
  stage count `5^{k-1}`, unit sum, `ℓ^1`-norm bound `≤ 5^{k-1}`, and palindromic symmetry.
- `exp_real_neg_mul`, `exp_real_mul_neg`: one-parameter operator-exponential inverse identities.
- `suzukiOp_order`: Suzuki's (1976) theorem `exp(-t(A + B)) S_{2k}(t) - 1 = O(t^{2k+1})`.
-/

public section

namespace Papers.arxiv_2403_15540

open Matrix Finset Filter Asymptotics Topology
open scoped Interval

/-! ### Suzuki-Trotter coefficients, stage counts, and step-time schedules (Eqs. 8–9) -/

/-- Suzuki's recursion coefficient `u_k = 1 / (4 - 4^{1 / (2k - 1)})` (Section II.C, Eq. 9). -/
noncomputable def suzukiCoeff (k : ℕ) : ℝ :=
  1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)))

/-- Number of `S_2` stages in `S_{2k}`: `Υ_{2k} = 5^{k - 1}` (Section III & Appendix C). -/
def suzukiStages (k : ℕ) : ℕ :=
  5 ^ (k - 1)

/-- Recursive list of normalized `S_2` step-time weights for `S_{2k}(t)`. -/
noncomputable def suzukiTimes : ℕ → List ℝ
  | 0 => [1]
  | 1 => [1]
  | k + 2 =>
    let u := suzukiCoeff (k + 2)
    let L := suzukiTimes (k + 1)
    L.map (u * ·) ++ L.map (u * ·) ++ L.map ((1 - 4 * u) * ·) ++
      L.map (u * ·) ++ L.map (u * ·)

/-- `suzukiTimes 1 = [1]`. -/
lemma suzukiTimes_one : suzukiTimes 1 = [1] := by rfl

/-- Recursion equation for `suzukiTimes (k + 1)` when `1 ≤ k`. -/
lemma suzukiTimes_succ {k : ℕ} (hk : 1 ≤ k) :
    suzukiTimes (k + 1) =
      let u := suzukiCoeff (k + 1)
      let L := suzukiTimes k
      L.map (u * ·) ++ L.map (u * ·) ++ L.map ((1 - 4 * u) * ·) ++
        L.map (u * ·) ++ L.map (u * ·) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Bounds on `4^{1/(2k - 1)}` for `k ≥ 2`: `1 < 4^{1/(2k - 1)} < 2`. -/
private lemma rpow_four_bounds {k : ℕ} (hk : 2 ≤ k) :
    1 < (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)) ∧
      (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)) < 2 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hexp_pos : (0 : ℝ) < 1 / (2 * (k : ℝ) - 1) := by positivity
  have hden_ge3 : (3 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
  have hexp_le : (1 : ℝ) / (2 * (k : ℝ) - 1) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) hden_ge3
  constructor
  · exact Real.one_lt_rpow (by norm_num) hexp_pos
  · have h1 : (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)) ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    have h2 : (4 : ℝ) ^ ((1 : ℝ) / 3) < 2 := by
      have hpow : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < (2 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hge
      push Not at hge
      have h3 : (2 : ℝ) ^ (3 : ℕ) ≤ ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    exact lt_of_le_of_lt h1 h2

/-- For `k ≥ 2`, `1/3 < u_k < 1/2`. -/
theorem suzukiCoeff_bounds {k : ℕ} (hk : 2 ≤ k) :
    1 / 3 < suzukiCoeff k ∧ suzukiCoeff k < 1 / 2 := by
  rcases rpow_four_bounds hk with ⟨hgt1, hlt2⟩
  rw [suzukiCoeff]
  constructor
  · rw [one_div_lt_one_div (by norm_num) (by linarith)]
    linarith
  · rw [one_div_lt_one_div (by linarith) (by norm_num)]
    linarith

/-- Suzuki's order-cancellation identity: `4 u_k^{2k - 1} + (1 - 4 u_k)^{2k - 1} = 0` (`k ≥ 2`). -/
theorem suzukiCoeff_cancel {k : ℕ} (hk : 2 ≤ k) :
    4 * (suzukiCoeff k) ^ (2 * k - 1) + (1 - 4 * suzukiCoeff k) ^ (2 * k - 1) = 0 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  set r : ℝ := (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1))
  have hr_lt2 : r < 2 := (rpow_four_bounds hk).2
  have h4r_ne : 4 - r ≠ 0 := by linarith
  have hu : suzukiCoeff k = 1 / (4 - r) := rfl
  have hv : 1 - 4 * suzukiCoeff k = -r * suzukiCoeff k := by
    rw [hu]; field_simp [h4r_ne]; ring
  have hr_pow : r ^ (2 * k - 1) = 4 := by
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      have h1 : 1 ≤ 2 * k := by omega
      rw [Nat.cast_sub h1]; push_cast; rfl
    rw [← Real.rpow_natCast, hcast, ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel hden_pos.ne', Real.rpow_one]
  have hodd : Odd (2 * k - 1) := by
    refine ⟨k - 1, ?_⟩
    omega
  rw [hv, mul_pow, hodd.neg_pow, hr_pow]
  ring

/-- `suzukiTimes k` has length `Υ_{2k} = 5^{k - 1}` for all `k ≥ 1`. -/
theorem suzukiTimes_length {k : ℕ} (hk : 1 ≤ k) :
    (suzukiTimes k).length = suzukiStages k := by
  induction k, hk using Nat.le_induction with
  | base => simp [suzukiTimes_one, suzukiStages]
  | succ m hm ih =>
    rw [suzukiTimes_succ hm]
    simp only [List.length_append, List.length_map, ih, suzukiStages]
    have h1 : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [h1, pow_succ]
    ring

/-- The normalized step-time weights in `suzukiTimes k` sum to `1` (`k ≥ 1`). -/
theorem suzukiTimes_sum {k : ℕ} (hk : 1 ≤ k) :
    (suzukiTimes k).sum = 1 := by
  have hmap_sum : ∀ (c : ℝ) (L : List ℝ), (L.map (c * ·)).sum = c * L.sum := by
    intro c L
    induction L with
    | nil => simp
    | cons x L ih => simp [ih, mul_add]
  induction k, hk using Nat.le_induction with
  | base => simp [suzukiTimes_one]
  | succ m hm ih =>
    rw [suzukiTimes_succ hm]
    simp only [List.sum_append, hmap_sum, ih]
    ring

/-- The `ℓ^1`-norm of `suzukiTimes k` is at most `Υ_{2k} = 5^{k - 1}` (`k ≥ 1`). -/
theorem suzukiTimes_abs_sum_le {k : ℕ} (hk : 1 ≤ k) :
    ((suzukiTimes k).map abs).sum ≤ (suzukiStages k : ℝ) := by
  have hmap_abs : ∀ (c : ℝ) (L : List ℝ),
      ((L.map (c * ·)).map abs).sum = |c| * (L.map abs).sum := by
    intro c L
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        abs_mul, ih, mul_add]
  induction k, hk using Nat.le_induction with
  | base => simp [suzukiTimes_one, suzukiStages]
  | succ m hm ih =>
    rw [suzukiTimes_succ hm]
    simp only [List.map_append, List.sum_append, hmap_abs]
    rcases suzukiCoeff_bounds (by omega : 2 ≤ m + 1) with ⟨hgt, hlt⟩
    set u := suzukiCoeff (m + 1)
    have hu_abs : |u| = u := abs_of_pos (by linarith)
    have hv_abs : |1 - 4 * u| = 4 * u - 1 := by
      rw [abs_of_neg (by linarith)]; ring
    have hcoeff : |u| + |u| + |1 - 4 * u| + |u| + |u| ≤ 5 := by
      rw [hu_abs, hv_abs]; linarith
    have hnn : 0 ≤ ((suzukiTimes m).map abs).sum :=
      List.sum_nonneg fun x hx ↦ by
        rw [List.mem_map] at hx
        rcases hx with ⟨y, _, rfl⟩
        exact abs_nonneg y
    have hfac :
        |u| * ((suzukiTimes m).map abs).sum + |u| * ((suzukiTimes m).map abs).sum +
            |1 - 4 * u| * ((suzukiTimes m).map abs).sum +
            |u| * ((suzukiTimes m).map abs).sum + |u| * ((suzukiTimes m).map abs).sum =
          (|u| + |u| + |1 - 4 * u| + |u| + |u|) * ((suzukiTimes m).map abs).sum := by ring
    rw [hfac]
    have hstage : (suzukiStages (m + 1) : ℝ) = 5 * (suzukiStages m : ℝ) := by
      simp only [suzukiStages]
      have h1 : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [h1, pow_succ']; push_cast; rfl
    rw [hstage]
    exact mul_le_mul hcoeff ih hnn (by norm_num)

/-- `suzukiTimes k` is palindromic (`k ≥ 1`). -/
theorem suzukiTimes_reverse {k : ℕ} (hk : 1 ≤ k) :
    (suzukiTimes k).reverse = suzukiTimes k := by
  induction k, hk using Nat.le_induction with
  | base => simp [suzukiTimes_one]
  | succ m hm ih =>
    rw [suzukiTimes_succ hm]
    simp only [List.reverse_append, ← List.map_reverse, ih, List.append_assoc]

/-! ### Operator-level Suzuki formulas and matrix counterparts -/

/-- Lie bracket `[A, B] = A * B - B * A`. -/
def matComm {R : Type*} [Ring R] (A B : R) : R := A * B - B * A

/-- Apply a list of left-nested commutators `[A_0, [A_1, ... [A_{m-1}, X]...]]`. -/
def applyAds {R : Type*} [Ring R] : List R → R → R
  | [], X => X
  | A :: ops, X => matComm A (applyAds ops X)

/-- Iterated commutator `ad_A^k(X)`. -/
def iterAd {R : Type*} [Ring R] : ℕ → R → R → R
  | 0, _, X => X
  | k + 1, A, X => matComm A (iterAd k A X)

/-- Second-order Suzuki-Trotter operator `S_2(t) = exp((t/2) B) exp(t A) exp((t/2) B)`. -/
noncomputable def s2Op {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp (((t / 2 : ℝ) : ℂ) • B) * NormedSpace.exp ((t : ℂ) • A) *
    NormedSpace.exp (((t / 2 : ℝ) : ℂ) • B)

/-- Order-`2k` Suzuki-Trotter operator `S_{2k}(t) = ∏_{w ∈ suzukiTimes k} S_2(w t)`. -/
noncomputable def suzukiOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℕ) (A B : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  ((suzukiTimes k).map fun w ↦ s2Op A B (w * t)).prod

/-- Matrix second-order Suzuki-Trotter formula `S_2(t) = exp((t/2) H_2) exp(t H_1) exp((t/2) H_2)`
(Section II.C Eq. 8 & Appendix C Eq. C2). -/
noncomputable def s2Matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₁ H₂ : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp (((t / 2 : ℝ) : ℂ) • H₂) * NormedSpace.exp ((t : ℂ) • H₁) *
    NormedSpace.exp (((t / 2 : ℝ) : ℂ) • H₂)

/-- Matrix order-`2k` Suzuki-Trotter formula `S_{2k}(t)` (Section II.C Eq. 9). -/
noncomputable def suzukiMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (H₁ H₂ : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  ((suzukiTimes k).map fun w ↦ s2Matrix H₁ H₂ (w * t)).prod

/-- Nested commutator norm sum `δ_q(H_1, H_2)` (Section II.C, Eq. 12):
`∑_{μ : Fin (q + 1) → Bool} ‖[H_{μ_q}, ..., [H_{μ_1}, H_{μ_0}]...]‖_2`. -/
noncomputable def nestedCommNormSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (H₁ H₂ : Matrix ι ι ℂ) : ℝ :=
  ∑ μ : Fin (q + 1) → Bool,
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
      (applyAds ((List.ofFn fun i : Fin q ↦ if μ i.succ then H₂ else H₁).reverse)
        (if μ 0 then H₂ else H₁))‖

/-- Formula for `matComm`. -/
lemma matComm_eq {R : Type*} [Ring R] (A B : R) : matComm A B = A * B - B * A := by rfl

/-- Base case of `applyAds`. -/
lemma applyAds_nil {R : Type*} [Ring R] (X : R) : applyAds [] X = X := by rfl

/-- Recursive step of `applyAds`. -/
lemma applyAds_cons {R : Type*} [Ring R] (A : R) (ops : List R) (X : R) :
    applyAds (A :: ops) X = matComm A (applyAds ops X) := by rfl

/-- Base case of `iterAd`. -/
lemma iterAd_zero {R : Type*} [Ring R] (A X : R) : iterAd 0 A X = X := by rfl

/-- Recursive step of `iterAd`. -/
lemma iterAd_succ {R : Type*} [Ring R] (k : ℕ) (A X : R) :
    iterAd (k + 1) A X = matComm A (iterAd k A X) := by rfl

/-- Formula for `s2Op`. -/
lemma s2Op_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : E →L[ℂ] E) (t : ℝ) :
    s2Op A B t =
      NormedSpace.exp (((t / 2 : ℝ) : ℂ) • B) * NormedSpace.exp ((t : ℂ) • A) *
        NormedSpace.exp (((t / 2 : ℝ) : ℂ) • B) := by rfl

/-- Formula for `suzukiOp`. -/
lemma suzukiOp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℕ) (A B : E →L[ℂ] E) (t : ℝ) :
    suzukiOp k A B t = ((suzukiTimes k).map fun w ↦ s2Op A B (w * t)).prod := by rfl

/-- Formula for `suzukiStages`. -/
lemma suzukiStages_eq (k : ℕ) : suzukiStages k = 5 ^ (k - 1) := by rfl

/-- Formula for `nestedCommNormSum`. -/
lemma nestedCommNormSum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (H₁ H₂ : Matrix ι ι ℂ) :
    nestedCommNormSum q H₁ H₂ =
      ∑ μ : Fin (q + 1) → Bool,
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          (applyAds ((List.ofFn fun i : Fin q ↦ if μ i.succ then H₂ else H₁).reverse)
            (if μ 0 then H₂ else H₁))‖ := by rfl

/-- Formula for `s2Matrix`. -/
lemma s2Matrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (H₁ H₂ : Matrix ι ι ℂ) (t : ℝ) :
    s2Matrix H₁ H₂ t =
      NormedSpace.exp (((t / 2 : ℝ) : ℂ) • H₂) * NormedSpace.exp ((t : ℂ) • H₁) *
        NormedSpace.exp (((t / 2 : ℝ) : ℂ) • H₂) := by rfl

/-- Formula for `suzukiMatrix`. -/
lemma suzukiMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (H₁ H₂ : Matrix ι ι ℂ) (t : ℝ) :
    suzukiMatrix k H₁ H₂ t = ((suzukiTimes k).map fun w ↦ s2Matrix H₁ H₂ (w * t)).prod := by rfl

/-- `suzukiMatrix` satisfies Suzuki's recursive identity (Eq. 9). -/
theorem suzukiMatrix_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    (H₁ H₂ : Matrix ι ι ℂ) (t : ℝ) :
    let u := suzukiCoeff (k + 1)
    suzukiMatrix (k + 1) H₁ H₂ t =
      suzukiMatrix k H₁ H₂ (u * t) * suzukiMatrix k H₁ H₂ (u * t) *
        suzukiMatrix k H₁ H₂ ((1 - 4 * u) * t) *
        suzukiMatrix k H₁ H₂ (u * t) * suzukiMatrix k H₁ H₂ (u * t) := by
  intro u
  rw [suzukiMatrix_eq, suzukiTimes_succ hk]
  have hmap : ∀ c : ℝ,
      (((suzukiTimes k).map (c * ·)).map fun w ↦ s2Matrix H₁ H₂ (w * t)).prod =
        suzukiMatrix k H₁ H₂ (c * t) := by
    intro c
    rw [suzukiMatrix_eq, List.map_map]
    congr 1
    refine List.map_congr_left fun w _ ↦ ?_
    simp only [Function.comp_apply]
    congr 1; ring
  simp only [List.map_append, List.prod_append, hmap, u]

/-- `toEuclideanCLM` maps `s2Matrix` to `s2Op`. -/
theorem toEuclideanCLM_s2Matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₁ H₂ : Matrix ι ι ℂ) (t : ℝ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (s2Matrix H₁ H₂ t) =
      s2Op (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H₁)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H₂) t := by
  simp only [s2Matrix_eq, s2Op, map_mul, toEuclideanCLM_exp, map_smul]

/-- `toEuclideanCLM` maps `suzukiMatrix` to `suzukiOp`. -/
theorem toEuclideanCLM_suzukiMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (H₁ H₂ : Matrix ι ι ℂ) (t : ℝ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (suzukiMatrix k H₁ H₂ t) =
      suzukiOp k (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H₁)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H₂) t := by
  rw [suzukiMatrix_eq, suzukiOp, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun w _ ↦ ?_
  exact toEuclideanCLM_s2Matrix H₁ H₂ (w * t)

/-! ### Real calculus and unitary-invariance helpers on `EuclideanSpace ℂ ι →L[ℂ] ...` -/

section OperatorCalculus

variable {ι : Type*} [Fintype ι]

/-- Bounded linear operators on `EuclideanSpace ℂ ι`. -/
abbrev EuclideanOp (ι : Type*) :=
  EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι

lemma hasDerivAt_exp_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • A))
      (NormedSpace.exp ((t : ℂ) • A) * A) t := by
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℂ) A (t : ℂ)).hasFDerivAt.restrictScalars ℝ
  have h2 := Complex.ofRealCLM.hasFDerivAt (x := t)
  have hcomp := (h1.comp t h2).hasDerivAt
  have hval : (ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (NormedSpace.exp ((t : ℂ) • A) * A)) ∘SL
      Complex.ofRealCLM) 1 = NormedSpace.exp ((t : ℂ) • A) * A := by simp
  rw [hval] at hcomp
  exact hcomp

lemma hasDerivAt_exp_real' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • A))
      (A * NormedSpace.exp ((t : ℂ) • A)) t := by
  have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) A (t : ℂ)).hasFDerivAt.restrictScalars ℝ
  have h2 := Complex.ofRealCLM.hasFDerivAt (x := t)
  have hcomp := (h1.comp t h2).hasDerivAt
  have hval : (ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (A * NormedSpace.exp ((t : ℂ) • A))) ∘SL
      Complex.ofRealCLM) 1 = A * NormedSpace.exp ((t : ℂ) • A) := by simp
  rw [hval] at hcomp
  exact hcomp

lemma hasDerivAt_exp_mul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (c : ℝ) (A : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (((c * u : ℝ) : ℂ) • A))
      (NormedSpace.exp (((c * t : ℝ) : ℂ) • A) * ((c : ℂ) • A)) t := by
  have heq : (fun u : ℝ ↦ NormedSpace.exp (((c * u : ℝ) : ℂ) • A)) =
      (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • ((c : ℂ) • A))) := by
    funext u; congr 1; rw [smul_smul]; congr 1; push_cast; ring
  rw [heq]
  convert hasDerivAt_exp_real ((c : ℂ) • A) t using 1
  congr 2; rw [smul_smul]; congr 1; push_cast; ring

lemma hasDerivAt_exp_mul_real' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (c : ℝ) (A : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (((c * u : ℝ) : ℂ) • A))
      (((c : ℂ) • A) * NormedSpace.exp (((c * t : ℝ) : ℂ) • A)) t := by
  have heq : (fun u : ℝ ↦ NormedSpace.exp (((c * u : ℝ) : ℂ) • A)) =
      (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • ((c : ℂ) • A))) := by
    funext u; congr 1; rw [smul_smul]; congr 1; push_cast; ring
  rw [heq]
  convert hasDerivAt_exp_real' ((c : ℂ) • A) t using 1
  congr 2; rw [smul_smul]; congr 1; push_cast; ring

lemma contDiff_exp_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) :
    ∀ m : ℕ, ContDiff ℝ m (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • A)) := by
  intro m
  induction m with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_real A t).continuousAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_exp_real A t).differentiableAt, ?_, ?_⟩
    · simp
    · have hderiv : deriv (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • A)) =
          fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • A) * A := by
        funext t; exact (hasDerivAt_exp_real A t).deriv
      rw [hderiv]
      exact ih.mul contDiff_const

lemma contDiff_exp_mul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (c : ℝ) (A : E →L[ℂ] E) (m : ℕ) :
    ContDiff ℝ m (fun u : ℝ ↦ NormedSpace.exp (((c * u : ℝ) : ℂ) • A)) := by
  have heq : (fun u : ℝ ↦ NormedSpace.exp (((c * u : ℝ) : ℂ) • A)) =
      (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • ((c : ℂ) • A))) := by
    funext u; congr 1; rw [smul_smul]; congr 1; push_cast; ring
  rw [heq]
  exact contDiff_exp_real ((c : ℂ) • A) m

lemma exp_real_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (s t : ℝ) :
    NormedSpace.exp (((s + t : ℝ) : ℂ) • A) =
      NormedSpace.exp ((s : ℂ) • A) * NormedSpace.exp ((t : ℂ) • A) := by
  rw [Complex.ofReal_add, add_smul]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
    (((Commute.refl A).smul_left _).smul_right _)
    ((NormedSpace.expSeries_radius_eq_top ℂ (E →L[ℂ] E)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ (E →L[ℂ] E)).symm ▸ edist_lt_top _ _)

lemma exp_real_neg_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (t : ℝ) :
    NormedSpace.exp (((-t : ℝ) : ℂ) • A) * NormedSpace.exp ((t : ℂ) • A) = 1 := by
  rw [← exp_real_add, neg_add_cancel, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]

lemma exp_real_mul_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • A) * NormedSpace.exp (((-t : ℝ) : ℂ) • A) = 1 := by
  rw [← exp_real_add, add_neg_cancel, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]

/-- A smooth function `f : ℝ → E` satisfying `f =O[𝓝 0] (t ^ m)` has `iteratedDeriv j f 0 = 0`
for all `j < m`, and satisfies `f(t) = t^m • R + O(t^{m+1})` at `0`. -/
private lemma isBigO_sub_taylor_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {m : ℕ} (hf : ContDiff ℝ (m + 1) f) :
    (fun t : ℝ ↦ f t - ∑ j ∈ Finset.range (m + 1),
      ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j f 0) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (m + 1)) := by
  have hcont : ContinuousOn (iteratedDeriv (m + 1) f) (Set.Icc (-1) 1) :=
    (hf.continuous_iteratedDeriv (m + 1) le_rfl).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C 0 / (m.factorial : ℝ), ?_⟩
  have hmem : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hmem] with t ht
  have htaylor : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖f x - taylorWithinEval f m (Set.Icc (-1) 1) 0 x‖ ≤
        (max C 0) * |x| ^ (m + 1) / (m.factorial : ℝ) := by
    intro x hx
    by_cases hx0 : 0 ≤ x
    · have h1 := taylor_mean_remainder_bound (a := 0) (b := 1) (n := m) (C := max C 0)
        hf.contDiffOn
        ⟨hx0, hx.2⟩
        (fun y hy ↦ by
          have hy' : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
            (hf.contDiffAt.contDiffWithinAt) hy]
          exact (hC y hy').trans (le_max_left _ _))
      have heq : taylorWithinEval f m (Set.Icc (0 : ℝ) 1) 0 x =
          taylorWithinEval f m (Set.Icc (-1 : ℝ) 1) 0 x := by
        simp only [taylor_within_apply]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1' := iteratedDerivWithin_eq_iteratedDeriv
          (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
          ((hf.of_le (by exact_mod_cast (Nat.le_succ_of_le hjm))).contDiffAt.contDiffWithinAt)
          (Set.left_mem_Icc.mpr (by norm_num))
        have h2' := iteratedDerivWithin_eq_iteratedDeriv
          (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1))
          ((hf.of_le (by exact_mod_cast (Nat.le_succ_of_le hjm))).contDiffAt.contDiffWithinAt)
          (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)
        rw [h1', h2']
      rw [← heq, abs_of_nonneg hx0]
      simpa [sub_zero] using h1
    · push Not at hx0
      let g : ℝ → E := fun u ↦ f (-u)
      have hg : ContDiff ℝ (m + 1) g := hf.comp contDiff_neg
      have h1 := taylor_mean_remainder_bound (a := 0) (b := 1) (x := -x) (n := m) (C := max C 0)
        hg.contDiffOn
        ⟨by linarith, by linarith [hx.1]⟩
        (fun y hy ↦ by
          have hy' : -y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
            (hg.contDiffAt.contDiffWithinAt) hy]
          have hiter : iteratedDeriv (m + 1) g y =
              ((-1 : ℝ) ^ (m + 1)) • iteratedDeriv (m + 1) f (-y) := by
            exact iteratedDeriv_comp_neg (m + 1) f y
          rw [hiter, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact (hC (-y) hy').trans (le_max_left _ _))
      have heq : taylorWithinEval g m (Set.Icc (0 : ℝ) 1) 0 (-x) =
          taylorWithinEval f m (Set.Icc (-1 : ℝ) 1) 0 x := by
        simp only [taylor_within_apply]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1' := iteratedDerivWithin_eq_iteratedDeriv
          (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
          ((hg.of_le (by exact_mod_cast (Nat.le_succ_of_le hjm))).contDiffAt.contDiffWithinAt)
          (Set.left_mem_Icc.mpr (by norm_num))
        have h2' := iteratedDerivWithin_eq_iteratedDeriv
          (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1))
          ((hf.of_le (by exact_mod_cast (Nat.le_succ_of_le hjm))).contDiffAt.contDiffWithinAt)
          (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)
        rw [h1', h2', iteratedDeriv_comp_neg j f 0, neg_zero, smul_smul]
        congr 1
        simp only [sub_zero]
        have : (-x) ^ j = (-1 : ℝ) ^ j * x ^ j := by rw [← mul_pow]; simp
        rw [this]
        have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (j.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ j * x ^ j) * (-1 : ℝ) ^ j
              = (j.factorial : ℝ)⁻¹ * x ^ j * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by ring
          _ = (j.factorial : ℝ)⁻¹ * x ^ j := by rw [hsq, mul_one]
      have hgx : g (-x) = f x := by simp [g]
      rw [hgx, heq] at h1
      rw [abs_of_neg hx0]
      simpa [sub_zero] using h1
  have hteq : taylorWithinEval f m (Set.Icc (-1 : ℝ) 1) 0 t =
      ∑ j ∈ Finset.range (m + 1), ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j f 0 := by
    simp only [taylor_within_apply, sub_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1))
      ((hf.of_le (by exact_mod_cast (Nat.le_succ_of_le hjm))).contDiffAt.contDiffWithinAt)
      (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)]
  rw [← hteq]
  have hb := htaylor t ht
  rw [Real.norm_eq_abs, abs_pow]
  calc
    ‖f t - taylorWithinEval f m (Set.Icc (-1) 1) 0 t‖
        ≤ max C 0 * |t| ^ (m + 1) / (m.factorial : ℝ) := hb
    _ = max C 0 / (m.factorial : ℝ) * |t| ^ (m + 1) := by ring

/-- If a polynomial `∑_{j < m} t^j • c_j` is `O(t^m)` as `t → 0`, then all `c_j = 0`. -/
lemma poly_coeff_eq_zero_of_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (c : ℕ → E)
    (h : (fun t : ℝ ↦ ∑ j ∈ Finset.range m, (t ^ j) • c j) =O[𝓝 0] (fun t : ℝ ↦ t ^ m)) :
    ∀ j < m, c j = 0 := by
  induction m generalizing c with
  | zero => intro j hj; omega
  | succ m ih =>
    have hc0 : c 0 = 0 := by
      have h0 : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1), (t ^ j) • c j)
          (𝓝 0) (𝓝 (c 0)) := by
        have hcont : Continuous (fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1), (t ^ j) • c j) :=
          by fun_prop
        have hval : (∑ j ∈ Finset.range (m + 1), ((0 : ℝ) ^ j) • c j) = c 0 := by
          rw [Finset.sum_range_succ']
          simp
        rw [← hval]
        exact hcont.continuousAt
      have hlim0 : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1), (t ^ j) • c j)
          (𝓝 0) (𝓝 0) := by
        have hp : Tendsto (fun t : ℝ ↦ t ^ (m + 1)) (𝓝 0) (𝓝 0) := by
          simpa [zero_pow (Nat.succ_ne_zero m)] using
            ((continuous_pow (m + 1)).continuousAt (x := (0 : ℝ))).tendsto
        exact h.trans_tendsto hp
      exact tendsto_nhds_unique h0 hlim0
    have hshift :
        (fun t : ℝ ↦ ∑ j ∈ Finset.range m, (t ^ j) • c (j + 1)) =O[𝓝 0] (fun t : ℝ ↦ t ^ m) := by
      rw [Asymptotics.isBigO_iff] at h ⊢
      rcases h with ⟨C, hC⟩
      refine ⟨max C 0, ?_⟩
      filter_upwards [hC] with t ht
      by_cases ht0 : t = 0
      · subst ht0
        have hlim : Tendsto (fun u : ℝ ↦ ‖∑ j ∈ Finset.range m, (u ^ j) • c (j + 1)‖)
            (𝓝[≠] 0) (𝓝 ‖∑ j ∈ Finset.range m, ((0 : ℝ) ^ j) • c (j + 1)‖) := by
          have hcont : Continuous (fun u : ℝ ↦ ‖∑ j ∈ Finset.range m, (u ^ j) • c (j + 1)‖) :=
            by fun_prop
          exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlimR : Tendsto (fun u : ℝ ↦ max C 0 * ‖u ^ m‖)
            (𝓝[≠] 0) (𝓝 (max C 0 * ‖(0 : ℝ) ^ m‖)) := by
          have hcont : Continuous (fun u : ℝ ↦ max C 0 * ‖u ^ m‖) :=
            continuous_const.mul (continuous_pow m).norm
          exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto_of_tendsto hlim hlimR ?_
        filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with u hu hu0
        have hfac : ∑ j ∈ Finset.range (m + 1), (u ^ j) • c j =
            u • ∑ j ∈ Finset.range m, (u ^ j) • c (j + 1) := by
          rw [Finset.sum_range_succ', hc0, smul_zero, add_zero, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, pow_succ']
        rw [hfac, norm_smul, pow_succ', norm_mul] at hu
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hle : ‖u‖ * ‖∑ j ∈ Finset.range m, (u ^ j) • c (j + 1)‖ ≤
            ‖u‖ * (max C 0 * ‖u ^ m‖) := by
          calc
            ‖u‖ * ‖∑ j ∈ Finset.range m, (u ^ j) • c (j + 1)‖
                ≤ C * (‖u‖ * ‖u ^ m‖) := hu
            _ ≤ max C 0 * (‖u‖ * ‖u ^ m‖) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            _ = ‖u‖ * (max C 0 * ‖u ^ m‖) := by ring
        exact le_of_mul_le_mul_left hle hu_pos
      · have hfac : ∑ j ∈ Finset.range (m + 1), (t ^ j) • c j =
            t • ∑ j ∈ Finset.range m, (t ^ j) • c (j + 1) := by
          rw [Finset.sum_range_succ', hc0, smul_zero, add_zero, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, pow_succ']
        rw [hfac, norm_smul, pow_succ', norm_mul] at ht
        have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
        have hle : ‖t‖ * ‖∑ j ∈ Finset.range m, (t ^ j) • c (j + 1)‖ ≤
            ‖t‖ * (max C 0 * ‖t ^ m‖) := by
          calc
            ‖t‖ * ‖∑ j ∈ Finset.range m, (t ^ j) • c (j + 1)‖
                ≤ C * (‖t‖ * ‖t ^ m‖) := ht
            _ ≤ max C 0 * (‖t‖ * ‖t ^ m‖) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            _ = ‖t‖ * (max C 0 * ‖t ^ m‖) := by ring
        exact le_of_mul_le_mul_left hle ht_pos
    have htail := ih (fun j ↦ c (j + 1)) hshift
    intro j hj
    cases j with
    | zero => exact hc0
    | succ j => exact htail j (Nat.lt_of_succ_lt_succ hj)

private lemma isBigO_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ) (v : E) :
    (fun t : ℝ ↦ (f t) • v) =O[𝓝 0] f := by
  rw [Asymptotics.isBigO_iff]
  exact ⟨‖v‖, Filter.Eventually.of_forall fun t ↦ by rw [norm_smul, mul_comm]⟩

private lemma pow_succ_isBigO_pow (m : ℕ) :
    (fun t : ℝ ↦ t ^ (m + 1)) =O[𝓝 0] (fun t : ℝ ↦ t ^ m) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  have hIcc : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hIcc] with t ht
  rw [pow_succ, norm_mul, one_mul]
  have ht1 : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; exact ht
  nlinarith [norm_nonneg (t ^ m)]

private lemma pow_mul_pow_isBigO_pow {a b c : ℕ} (h : c ≤ a + b) :
    (fun t : ℝ ↦ t ^ a * t ^ b) =O[𝓝 0] (fun t : ℝ ↦ t ^ c) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  have hIcc : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hIcc] with t ht
  have ht1 : |t| ≤ 1 := abs_le.mpr ht
  have hle : |t| ^ (a + b) ≤ |t| ^ c := pow_le_pow_of_le_one (abs_nonneg t) ht1 h
  have h1 : ‖t ^ a * t ^ b‖ = |t| ^ (a + b) := by
    rw [← pow_add, Real.norm_eq_abs, abs_pow]
  have h2 : ‖t ^ c‖ = |t| ^ c := by rw [Real.norm_eq_abs, abs_pow]
  rw [h1, h2, one_mul]
  exact hle

/-- If `f` is `C^{m+1}` and `f =O[𝓝 0] (t ^ m)`, then `iteratedDeriv j f 0 = 0` for `j < m`
and `∃ R, (f t - t^m • R) =O[𝓝 0] (t^{m+1})`. -/
private lemma exists_leading_term_of_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {m : ℕ} (hf : ContDiff ℝ (m + 1) f)
    (hO : f =O[𝓝 0] (fun t : ℝ ↦ t ^ m)) :
    (∀ j < m, iteratedDeriv j f 0 = 0) ∧
      ∃ R : E, (fun t : ℝ ↦ f t - (t ^ m) • R) =O[𝓝 0] (fun t : ℝ ↦ t ^ (m + 1)) := by
  have htay := isBigO_sub_taylor_of_contDiff hf
  have hpoly_O :
      (fun t : ℝ ↦ ∑ j ∈ Finset.range m,
        (t ^ j) • ((j.factorial : ℝ)⁻¹ • iteratedDeriv j f 0)) =O[𝓝 0] (fun t : ℝ ↦ t ^ m) := by
    have htail : (fun t : ℝ ↦ ((m.factorial : ℝ)⁻¹ * t ^ m) • iteratedDeriv m f 0) =O[𝓝 0]
        (fun t : ℝ ↦ t ^ m) := by
      have h1 : (fun t : ℝ ↦ ((m.factorial : ℝ)⁻¹ * t ^ m) • iteratedDeriv m f 0) =
          (fun t : ℝ ↦ (t ^ m) • ((m.factorial : ℝ)⁻¹ • iteratedDeriv m f 0)) := by
        funext t; rw [smul_smul]; ring_nf
      rw [h1]
      exact isBigO_smul_const (fun t : ℝ ↦ t ^ m) _
    have hpow_O : (fun t : ℝ ↦ t ^ (m + 1)) =O[𝓝 0] (fun t : ℝ ↦ t ^ m) :=
      pow_succ_isBigO_pow m
    have hsub := hO.sub (htay.trans hpow_O)
    have hsum_eq :
        (fun t : ℝ ↦ ∑ j ∈ Finset.range m,
          (t ^ j) • ((j.factorial : ℝ)⁻¹ • iteratedDeriv j f 0)) =
        fun t : ℝ ↦ (f t - (f t - ∑ j ∈ Finset.range (m + 1),
          ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j f 0)) -
          ((m.factorial : ℝ)⁻¹ * t ^ m) • iteratedDeriv m f 0 := by
      funext t
      rw [sub_sub_cancel, Finset.sum_range_succ, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_comm]
    rw [hsum_eq]
    exact hsub.sub htail
  have hzero_scaled := poly_coeff_eq_zero_of_isBigO m
    (fun j ↦ (j.factorial : ℝ)⁻¹ • iteratedDeriv j f 0) hpoly_O
  have hzero : ∀ j < m, iteratedDeriv j f 0 = 0 := by
    intro j hj
    have h1 := hzero_scaled j hj
    have hne : ((j.factorial : ℝ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    exact (smul_eq_zero.mp h1).resolve_left hne
  refine ⟨hzero, (m.factorial : ℝ)⁻¹ • iteratedDeriv m f 0, ?_⟩
  have heq :
      (fun t : ℝ ↦ f t - (t ^ m) • ((m.factorial : ℝ)⁻¹ • iteratedDeriv m f 0)) =
      (fun t : ℝ ↦ f t - ∑ j ∈ Finset.range (m + 1),
        ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j f 0) := by
    funext t
    rw [Finset.sum_range_succ]
    have hsum0 : ∑ j ∈ Finset.range m,
        ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j f 0 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hzero j (Finset.mem_range.mp hj), smul_zero]
    rw [hsum0, zero_add, smul_smul, mul_comm]
  rw [heq]
  exact htay

/-- If `f` is `C^{m+1}` and `f =O[𝓝 0] (t^{m+1})`, then `deriv f =O[𝓝 0] (t^m)`. -/
lemma deriv_isBigO_of_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {m : ℕ} (hf : ContDiff ℝ (m + 2) f)
    (hO : f =O[𝓝 0] (fun t : ℝ ↦ t ^ (m + 1))) :
    deriv f =O[𝓝 0] (fun t : ℝ ↦ t ^ m) := by
  have hzero := (exists_leading_term_of_isBigO hf hO).1
  have hdf : ContDiff ℝ (m + 1) (deriv f) := by
    have hf' : ContDiff ℝ (((m + 1 : ℕ) : WithTop ℕ∞) + 1) f := by
      have heq : (((m + 1 : ℕ) : WithTop ℕ∞) + 1) = (m : WithTop ℕ∞) + 2 := by
        push_cast; ring
      rw [heq]; exact hf
    exact ((contDiff_succ_iff_deriv (n := (m + 1 : ℕ))).mp hf').2.2
  have htay := isBigO_sub_taylor_of_contDiff (m := m) hdf
  have hsum0 : ∀ t : ℝ, ∑ j ∈ Finset.range m,
      ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j (deriv f) 0 = 0 := by
    intro t
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [← iteratedDeriv_succ', hzero (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj)), smul_zero]
  have hlead :
      (fun t : ℝ ↦ ((m.factorial : ℝ)⁻¹ * t ^ m) • iteratedDeriv m (deriv f) 0) =O[𝓝 0]
        (fun t : ℝ ↦ t ^ m) := by
    have h1 : (fun t : ℝ ↦ ((m.factorial : ℝ)⁻¹ * t ^ m) • iteratedDeriv m (deriv f) 0) =
        (fun t : ℝ ↦ (t ^ m) • ((m.factorial : ℝ)⁻¹ • iteratedDeriv m (deriv f) 0)) := by
      funext t; rw [smul_smul]; ring_nf
    rw [h1]
    exact isBigO_smul_const (fun t : ℝ ↦ t ^ m) _
  have hpow_O : (fun t : ℝ ↦ t ^ (m + 1)) =O[𝓝 0] (fun t : ℝ ↦ t ^ m) :=
    pow_succ_isBigO_pow m
  have heq : deriv f = fun t : ℝ ↦
      (deriv f t - ∑ j ∈ Finset.range (m + 1),
        ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j (deriv f) 0) +
      ((m.factorial : ℝ)⁻¹ * t ^ m) • iteratedDeriv m (deriv f) 0 := by
    funext t
    rw [Finset.sum_range_succ, hsum0 t, zero_add, sub_add_cancel]
  rw [heq]
  exact (htay.trans hpow_O).add hlead

/-! ### Suzuki order-`2k` theorem (Suzuki 1976) -/

private lemma contDiff_s2Op (A B : EuclideanOp ι) (m : ℕ) : ContDiff ℝ m (s2Op A B) := by
  have h1 : ContDiff ℝ m (fun t : ℝ ↦ NormedSpace.exp (((1 / 2 * t : ℝ) : ℂ) • B)) :=
    contDiff_exp_mul_real (1 / 2) B m
  have h2 : ContDiff ℝ m (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • A)) :=
    contDiff_exp_real A m
  have heq : s2Op A B = fun t : ℝ ↦
      NormedSpace.exp (((1 / 2 * t : ℝ) : ℂ) • B) * NormedSpace.exp ((t : ℂ) • A) *
        NormedSpace.exp (((1 / 2 * t : ℝ) : ℂ) • B) := by
    funext t; simp [s2Op, div_eq_inv_mul]
  rw [heq]
  exact (h1.mul h2).mul h1

lemma contDiff_suzukiOp (k : ℕ) (A B : EuclideanOp ι) (m : ℕ) :
    ContDiff ℝ m (suzukiOp k A B) := by
  have hlist : ∀ L : List ℝ, ContDiff ℝ m (fun t : ℝ ↦ (L.map fun w ↦ s2Op A B (w * t)).prod) := by
    intro L
    induction L with
    | nil => simp [contDiff_const]
    | cons w L ih =>
      simp only [List.map_cons, List.prod_cons]
      have hw : ContDiff ℝ m (fun t : ℝ ↦ s2Op A B (w * t)) :=
        (contDiff_s2Op A B m).comp (contDiff_const.mul contDiff_id)
      exact hw.mul ih
  exact hlist (suzukiTimes k)

private lemma s2Op_symm (A B : EuclideanOp ι) (t : ℝ) : s2Op A B (-t) * s2Op A B t = 1 := by
  simp only [s2Op]
  have hneg : (-t / 2 : ℝ) = -(t / 2) := by ring
  rw [hneg]
  calc
    NormedSpace.exp (((-(t / 2) : ℝ) : ℂ) • B) * NormedSpace.exp (((-t : ℝ) : ℂ) • A) *
        NormedSpace.exp (((-(t / 2) : ℝ) : ℂ) • B) *
        (NormedSpace.exp (((t / 2 : ℝ) : ℂ) • B) * NormedSpace.exp ((t : ℂ) • A) *
          NormedSpace.exp (((t / 2 : ℝ) : ℂ) • B))
        = NormedSpace.exp (((-(t / 2) : ℝ) : ℂ) • B) * NormedSpace.exp (((-t : ℝ) : ℂ) • A) *
            ((NormedSpace.exp (((-(t / 2) : ℝ) : ℂ) • B) *
              NormedSpace.exp (((t / 2 : ℝ) : ℂ) • B)) * NormedSpace.exp ((t : ℂ) • A)) *
            NormedSpace.exp (((t / 2 : ℝ) : ℂ) • B) := by simp only [mul_assoc]
    _ = NormedSpace.exp (((-(t / 2) : ℝ) : ℂ) • B) *
          (NormedSpace.exp (((-t : ℝ) : ℂ) • A) * NormedSpace.exp ((t : ℂ) • A)) *
          NormedSpace.exp (((t / 2 : ℝ) : ℂ) • B) := by
          rw [exp_real_neg_mul, one_mul]; simp only [mul_assoc]
    _ = 1 := by rw [exp_real_neg_mul, mul_one, exp_real_neg_mul]

lemma suzukiOp_symm {k : ℕ} (hk : 1 ≤ k) (A B : EuclideanOp ι) (t : ℝ) :
    suzukiOp k A B (-t) * suzukiOp k A B t = 1 := by
  have hpal : ∀ L : List ℝ, L.reverse = L →
      (L.map fun w ↦ s2Op A B (w * (-t))).prod * (L.map fun w ↦ s2Op A B (w * t)).prod = 1 := by
    intro L hrev
    have haux : ∀ M : List ℝ,
        (M.reverse.map fun w ↦ s2Op A B (w * (-t))).prod *
          (M.map fun w ↦ s2Op A B (w * t)).prod = 1 := by
      intro M
      induction M with
      | nil => simp
      | cons w M ih =>
        simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
          List.prod_cons]
        calc
          (M.reverse.map fun w ↦ s2Op A B (w * -t)).prod * s2Op A B (w * -t) *
              (s2Op A B (w * t) * (M.map fun w ↦ s2Op A B (w * t)).prod)
              = (M.reverse.map fun w ↦ s2Op A B (w * -t)).prod *
                  (s2Op A B (-(w * t)) * s2Op A B (w * t)) *
                  (M.map fun w ↦ s2Op A B (w * t)).prod := by
                simp only [mul_neg, mul_assoc]
          _ = 1 := by rw [s2Op_symm, mul_one, ih]
    conv_lhs => arg 1; rw [← hrev]
    exact haux L
  exact hpal (suzukiTimes k) (suzukiTimes_reverse hk)

/-- Time-symmetry upgrade: if `G(-t) G(t) = 1` and `e^{-t H} G(t) = 1 + O(t^{2k})` (`k ≥ 1`),
then `e^{-t H} G(t) = 1 + O(t^{2k + 1})`. -/
private lemma isBigO_even_upgrade {H : EuclideanOp ι} {G : ℝ → EuclideanOp ι} {k : ℕ} (hk : 1 ≤ k)
    (hG_smooth : ContDiff ℝ (2 * k + 1) G)
    (hsymm : ∀ t : ℝ, G (-t) * G t = 1)
    (hO : (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • H) * G t - 1) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (2 * k))) :
    (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • H) * G t - 1) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (2 * k + 1)) := by
  let E : ℝ → EuclideanOp ι := fun t ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • H) * G t
  have hE_smooth : ContDiff ℝ (2 * k + 1) (fun t ↦ E t - 1) := by
    have hexp : ContDiff ℝ (2 * k + 1) (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • H)) := by
      have heq : (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • H)) =
          fun t : ℝ ↦ NormedSpace.exp ((((-1 : ℝ) * t : ℝ) : ℂ) • H) := by
        funext t; simp
      rw [heq]; exact contDiff_exp_mul_real (-1) H (2 * k + 1)
    exact (hexp.mul hG_smooth).sub contDiff_const
  obtain ⟨_, R, hR⟩ := exists_leading_term_of_isBigO hE_smooth hO
  have hE_neg :
      (fun t : ℝ ↦ E (-t) - 1 - (t ^ (2 * k)) • R) =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * k + 1)) := by
    have hneg0 : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : ℝ)
    have hcomp := hR.comp_tendsto hneg0
    have heven : ∀ t : ℝ, (-t) ^ (2 * k) = t ^ (2 * k) := fun t ↦ (even_two_mul k).neg_pow t
    have hodd : ∀ t : ℝ, ‖(-t) ^ (2 * k + 1)‖ = ‖t ^ (2 * k + 1)‖ := fun t ↦ by
      simp [norm_pow, norm_neg]
    rw [Asymptotics.isBigO_iff] at hcomp ⊢
    rcases hcomp with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hC] with t ht
    simpa only [Function.comp_apply, heven, hodd] using ht
  have hconj_O :
      (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • H) * E (-t) *
        NormedSpace.exp ((t : ℂ) • H) - 1 - (t ^ (2 * k)) • R) =O[𝓝 0]
        (fun t : ℝ ↦ t ^ (2 * k + 1)) := by
    have hexp_sub : (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • H) - 1) =O[𝓝 0] (fun t : ℝ ↦ t) := by
      have hd := (hasDerivAt_exp_real H 0).isBigO_sub
      simpa [NormedSpace.exp_zero] using hd
    have hexp_neg_sub :
        (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • H) - 1) =O[𝓝 0] (fun t : ℝ ↦ t) := by
      have hd := (hasDerivAt_exp_mul_real (-1) H 0).isBigO_sub
      simpa [neg_one_mul, NormedSpace.exp_zero] using hd
    have hU_bdd : (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • H)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      ((contDiff_exp_real H 0).continuous.continuousAt (x := 0)).norm.isBoundedUnder_le |> fun _ ↦
        Asymptotics.isBigO_const_of_tendsto (y := NormedSpace.exp ((0 : ℂ) • H))
          ((contDiff_exp_real H 0).continuous.continuousAt) one_ne_zero
    have hUn_bdd :
        (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • H)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      Asymptotics.isBigO_const_of_tendsto
        (y := NormedSpace.exp (((-(0 : ℝ) : ℝ) : ℂ) • H))
        (((contDiff_exp_real H 0).continuous.comp continuous_neg).continuousAt) one_ne_zero
    have hR_comm :
        (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • H) * R * NormedSpace.exp ((t : ℂ) • H) - R)
          =O[𝓝 0] (fun t : ℝ ↦ t) := by
      have hid : ∀ t : ℝ,
          NormedSpace.exp (((-t : ℝ) : ℂ) • H) * R * NormedSpace.exp ((t : ℂ) • H) - R =
          (NormedSpace.exp (((-t : ℝ) : ℂ) • H) - 1) * R * NormedSpace.exp ((t : ℂ) • H) +
          R * (NormedSpace.exp ((t : ℂ) • H) - 1) := by
        intro t; noncomm_ring
      simp_rw [hid]
      have h1 : (fun t : ℝ ↦ (NormedSpace.exp (((-t : ℝ) : ℂ) • H) - 1) * R) =O[𝓝 0]
          (fun t : ℝ ↦ t) := by
        have hconst : (fun _ : ℝ ↦ R) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
          Asymptotics.isBigO_const_of_tendsto tendsto_const_nhds one_ne_zero
        simpa using hexp_neg_sub.mul hconst
      have h1' := h1.mul hU_bdd
      have h2 : (fun t : ℝ ↦ R * (NormedSpace.exp ((t : ℂ) • H) - 1)) =O[𝓝 0]
          (fun t : ℝ ↦ t) := by
        have hconst : (fun _ : ℝ ↦ R) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
          Asymptotics.isBigO_const_of_tendsto tendsto_const_nhds one_ne_zero
        simpa using hconst.mul hexp_sub
      have h1'' : (fun t : ℝ ↦ (NormedSpace.exp (((-t : ℝ) : ℂ) • H) - 1) * R *
          NormedSpace.exp ((t : ℂ) • H)) =O[𝓝 0] (fun t : ℝ ↦ t) := by simpa using h1'
      exact h1''.add h2
    have hsplit : ∀ t : ℝ,
        NormedSpace.exp (((-t : ℝ) : ℂ) • H) * E (-t) * NormedSpace.exp ((t : ℂ) • H) - 1 -
          (t ^ (2 * k)) • R =
        NormedSpace.exp (((-t : ℝ) : ℂ) • H) * (E (-t) - 1 - (t ^ (2 * k)) • R) *
          NormedSpace.exp ((t : ℂ) • H) +
        (t ^ (2 * k)) •
          (NormedSpace.exp (((-t : ℝ) : ℂ) • H) * R * NormedSpace.exp ((t : ℂ) • H) - R) := by
      intro t
      have h1 := exp_real_neg_mul H t
      simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, mul_one, h1]
      abel
    simp_rw [hsplit]
    have ht1 :
        (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • H) *
          (E (-t) - 1 - (t ^ (2 * k)) • R) * NormedSpace.exp ((t : ℂ) • H)) =O[𝓝 0]
          (fun t : ℝ ↦ t ^ (2 * k + 1)) := by
      have ha := hUn_bdd.mul hE_neg
      have hb := ha.mul hU_bdd
      simpa using hb
    have ht2 :
        (fun t : ℝ ↦ (t ^ (2 * k)) •
          (NormedSpace.exp (((-t : ℝ) : ℂ) • H) * R * NormedSpace.exp ((t : ℂ) • H) - R)) =O[𝓝 0]
          (fun t : ℝ ↦ t ^ (2 * k + 1)) := by
      have h := (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ (2 * k)) (𝓝 0)).smul hR_comm
      simpa [pow_succ] using h
    exact ht1.add ht2
  have hprod_eq_one : ∀ t : ℝ,
      (NormedSpace.exp (((-t : ℝ) : ℂ) • H) * E (-t) *
        NormedSpace.exp ((t : ℂ) • H)) * E t = 1 := by
    intro t
    simp only [E]
    calc
      NormedSpace.exp (((-t : ℝ) : ℂ) • H) *
          (NormedSpace.exp (((-(-t) : ℝ) : ℂ) • H) * G (-t)) *
          NormedSpace.exp ((t : ℂ) • H) *
          (NormedSpace.exp (((-t : ℝ) : ℂ) • H) * G t)
          = (NormedSpace.exp (((-t : ℝ) : ℂ) • H) * NormedSpace.exp ((t : ℂ) • H)) *
              G (-t) *
              (NormedSpace.exp ((t : ℂ) • H) * NormedSpace.exp (((-t : ℝ) : ℂ) • H)) *
              G t := by simp only [neg_neg, mul_assoc]
      _ = G (-t) * G t := by rw [exp_real_neg_mul, exp_real_mul_neg, one_mul, mul_one]
      _ = 1 := hsymm t
  have h2R_O : (fun t : ℝ ↦ (t ^ (2 * k)) • ((2 : ℝ) • R)) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (2 * k + 1)) := by
    let A : ℝ → EuclideanOp ι := fun t ↦
      NormedSpace.exp (((-t : ℝ) : ℂ) • H) * E (-t) * NormedSpace.exp ((t : ℂ) • H) - 1
    let B : ℝ → EuclideanOp ι := fun t ↦ E t - 1
    have hA_O : A =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * k)) := by
      have hpow : (fun t : ℝ ↦ t ^ (2 * k + 1)) =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * k)) :=
        pow_succ_isBigO_pow (2 * k)
      have hR_O : (fun t : ℝ ↦ (t ^ (2 * k)) • R) =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * k)) :=
        isBigO_smul_const (fun t : ℝ ↦ t ^ (2 * k)) R
      have h := (hconj_O.trans hpow).add hR_O
      simpa [A] using h
    have hAB_O : (fun t : ℝ ↦ A t * B t) =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * k + 1)) := by
      have hmul := hA_O.mul hO
      have hpow : (fun t : ℝ ↦ t ^ (2 * k) * t ^ (2 * k)) =O[𝓝 0]
          (fun t : ℝ ↦ t ^ (2 * k + 1)) :=
        pow_mul_pow_isBigO_pow (by omega)
      exact hmul.trans hpow
    have hid : ∀ t : ℝ, (t ^ (2 * k)) • ((2 : ℝ) • R) =
        -(A t - (t ^ (2 * k)) • R) - (B t - (t ^ (2 * k)) • R) - A t * B t := by
      intro t
      have h1 : A t + B t + A t * B t = 0 := by
        have hp := hprod_eq_one t
        have hexp : (A t + 1) * (B t + 1) = 1 := by simpa [A, B] using hp
        have h2 : A t * B t + A t + B t + 1 = 1 := by
          calc A t * B t + A t + B t + 1 = (A t + 1) * (B t + 1) := by noncomm_ring
            _ = 1 := hexp
        have h3 : A t + B t + A t * B t = (A t * B t + A t + B t + 1) - 1 := by abel
        rw [h3, h2, sub_self]
      have h2 : (t ^ (2 * k)) • ((2 : ℝ) • R) = (t ^ (2 * k)) • R + (t ^ (2 * k)) • R := by
        rw [two_smul, smul_add]
      rw [h2]
      have hgoal : (t ^ (2 * k)) • R + (t ^ (2 * k)) • R +
          ((A t - (t ^ (2 * k)) • R) + (B t - (t ^ (2 * k)) • R) + A t * B t) = 0 := by
        calc
          (t ^ (2 * k)) • R + (t ^ (2 * k)) • R +
              ((A t - (t ^ (2 * k)) • R) + (B t - (t ^ (2 * k)) • R) + A t * B t)
              = A t + B t + A t * B t := by abel
          _ = 0 := h1
      calc
        (t ^ (2 * k)) • R + (t ^ (2 * k)) • R
            = -((A t - (t ^ (2 * k)) • R) + (B t - (t ^ (2 * k)) • R) + A t * B t) :=
              eq_neg_of_add_eq_zero_left hgoal
        _ = -(A t - (t ^ (2 * k)) • R) - (B t - (t ^ (2 * k)) • R) - A t * B t := by abel
    simp_rw [hid]
    exact ((hconj_O.neg_left).sub hR).sub hAB_O
  have hR0 : R = 0 := by
    have hpoly :
        (fun t : ℝ ↦ ∑ j ∈ Finset.range (2 * k + 1),
          (t ^ j) • (if j = 2 * k then (2 : ℝ) • R else 0)) =O[𝓝 0]
          (fun t : ℝ ↦ t ^ (2 * k + 1)) := by
      have heq : (fun t : ℝ ↦ ∑ j ∈ Finset.range (2 * k + 1),
          (t ^ j) • (if j = 2 * k then (2 : ℝ) • R else 0)) =
          fun t : ℝ ↦ (t ^ (2 * k)) • ((2 : ℝ) • R) := by
        funext t
        rw [Finset.sum_eq_single (2 * k)]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
      rw [heq]
      exact h2R_O
    have h2R0 := poly_coeff_eq_zero_of_isBigO (2 * k + 1) _ hpoly (2 * k) (Nat.lt_succ_self _)
    simp only [↓reduceIte] at h2R0
    exact (smul_eq_zero.mp h2R0).resolve_left (by norm_num)
  simp only [hR0, smul_zero, sub_zero] at hR
  exact hR

/-- Suzuki's theorem (1976): `S_{2k}(t)` approximates `exp(t (A + B))` to order `2k`, i.e.,
`exp(-t (A + B)) S_{2k}(t) - 1 = O(t^{2k + 1})` as `t → 0`. -/
theorem suzukiOp_order {k : ℕ} (hk : 1 ≤ k) (A B : EuclideanOp ι) :
    (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • (A + B)) * suzukiOp k A B t - 1) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (2 * k + 1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    -- Base case k = 1: S_2(t) = exp((t/2) B) exp(t A) exp((t/2) B).
    have hS2 : suzukiOp 1 A B = s2Op A B := by
      funext t; simp [suzukiOp, suzukiTimes_one]
    rw [hS2]
    refine isBigO_even_upgrade (k := 1) le_rfl (contDiff_s2Op A B 3) (s2Op_symm A B) ?_
    -- Show exp(-t(A+B)) S_2(t) - 1 = O(t^2) via derivative at 0.
    let f : ℝ → EuclideanOp ι := fun t ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • (A + B)) * s2Op A B t - 1
    have hf0 : f 0 = 0 := by
      simp [f, s2Op, NormedSpace.exp_zero]
    have hderiv0 : HasDerivAt f 0 0 := by
      have h1 := hasDerivAt_exp_mul_real (-1) (A + B) 0
      have h2 := hasDerivAt_exp_mul_real (1 / 2) B 0
      have h3 := hasDerivAt_exp_real A 0
      have h1' : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • (A + B)))
          (-(A + B)) 0 := by
        have heq : (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • (A + B))) =
            fun t : ℝ ↦ NormedSpace.exp ((((-1 : ℝ) * t : ℝ) : ℂ) • (A + B)) := by
          funext t; simp
        rw [heq]
        convert h1 using 1
        simp [NormedSpace.exp_zero]; abel
      have h2' : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (((t / 2 : ℝ) : ℂ) • B))
          (((1 / 2 : ℝ) : ℂ) • B) 0 := by
        have heq : (fun t : ℝ ↦ NormedSpace.exp (((t / 2 : ℝ) : ℂ) • B)) =
            (fun t : ℝ ↦ NormedSpace.exp (((1 / 2 * t : ℝ) : ℂ) • B)) := by
          funext t; congr 3; ring
        rw [heq]
        simpa [NormedSpace.exp_zero] using h2
      have h3' : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • A)) A 0 := by
        simpa [NormedSpace.exp_zero] using h3
      have hS2d : HasDerivAt (s2Op A B) (A + B) 0 := by
        have hm := (h2'.mul h3').mul h2'
        have hfun : (((fun t : ℝ ↦ NormedSpace.exp (((t / 2 : ℝ) : ℂ) • B)) *
            (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • A))) *
            (fun t : ℝ ↦ NormedSpace.exp (((t / 2 : ℝ) : ℂ) • B))) = s2Op A B := rfl
        rw [hfun] at hm
        convert hm using 1
        simp only [Pi.mul_apply, zero_div, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero,
          mul_one, one_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        have hhalf : ((1 : ℂ) / 2) • B + ((1 : ℂ) / 2) • B = B := by
          rw [← add_smul]; norm_num
        calc
          A + B = A + (((1 : ℂ) / 2) • B + ((1 : ℂ) / 2) • B) := by rw [hhalf]
          _ = ((1 : ℂ) / 2) • B + A + ((1 : ℂ) / 2) • B := by abel
      have hprod := h1'.mul hS2d
      have hsub := hprod.sub (hasDerivAt_const (0 : ℝ) (1 : EuclideanOp ι))
      convert hsub using 1
      simp [s2Op, NormedSpace.exp_zero]
    have hsmooth : ContDiff ℝ 2 f := by
      have h1 : ContDiff ℝ 2 (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • (A + B))) := by
        have heq : (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • (A + B))) =
            (fun t : ℝ ↦ NormedSpace.exp ((((-1 : ℝ) * t : ℝ) : ℂ) • (A + B))) := by
          funext t; simp
        rw [heq]; exact contDiff_exp_mul_real (-1) (A + B) 2
      exact (h1.mul (contDiff_s2Op A B 2)).sub contDiff_const
    have htay := isBigO_sub_taylor_of_contDiff (m := 1) hsmooth
    have hsum0 : ∀ t : ℝ, ∑ j ∈ Finset.range 2,
        ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j f 0 = 0 := by
      intro t
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [hf0, iteratedDeriv_one, hderiv0.deriv]
    simpa only [hsum0, sub_zero] using htay
  | succ m hm ih =>
    -- Inductive step: S_{2m+2}(t) = S_{2m}(ut)^2 S_{2m}((1-4u)t) S_{2m}(ut)^2.
    refine isBigO_even_upgrade (k := m + 1) (by omega)
      (contDiff_suzukiOp (m + 1) A B (2 * (m + 1) + 1)) (suzukiOp_symm (by omega) A B) ?_
    set H : EuclideanOp ι := A + B
    set u : ℝ := suzukiCoeff (m + 1)
    set v : ℝ := 1 - 4 * u
    let Q : ℝ → EuclideanOp ι := fun t ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • H) * suzukiOp m A B t
    have hQ_smooth : ContDiff ℝ (2 * m + 2) (fun t ↦ Q t - 1) := by
      have h1 : ContDiff ℝ (2 * m + 2) (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • H)) := by
        have heq : (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • H)) =
            (fun t : ℝ ↦ NormedSpace.exp ((((-1 : ℝ) * t : ℝ) : ℂ) • H)) := by
          funext t; simp
        rw [heq]; exact contDiff_exp_mul_real (-1) H (2 * m + 2)
      exact (h1.mul (contDiff_suzukiOp m A B (2 * m + 2))).sub contDiff_const
    obtain ⟨_, R, hR⟩ := exists_leading_term_of_isBigO hQ_smooth ih
    -- Helper: conjugating Q(s * t) by exp(c * t * H) stays 1 + (s^{2m+1} t^{2m+1}) R + O(t^{2m+2}).
    have hconj : ∀ c s : ℝ,
        (fun t : ℝ ↦ NormedSpace.exp (((c * t : ℝ) : ℂ) • H) * Q (s * t) *
          NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H) - 1 -
          (t ^ (2 * m + 1)) • ((s ^ (2 * m + 1)) • R)) =O[𝓝 0]
          (fun t : ℝ ↦ t ^ (2 * m + 2)) := by
      intro c s
      have hQs : (fun t : ℝ ↦ Q (s * t) - 1 - (t ^ (2 * m + 1)) • ((s ^ (2 * m + 1)) • R)) =O[𝓝 0]
          (fun t : ℝ ↦ t ^ (2 * m + 2)) := by
        have hcomp := hR.comp_tendsto (by
          have : Tendsto (fun t : ℝ ↦ s * t) (𝓝 0) (𝓝 (s * 0)) :=
            (continuous_const.mul continuous_id).continuousAt
          simpa using this)
        have hmul_pow : (fun t : ℝ ↦ (s * t) ^ (2 * m + 2)) =O[𝓝 0]
            (fun t : ℝ ↦ t ^ (2 * m + 2)) := by
          rw [Asymptotics.isBigO_iff]
          refine ⟨|s| ^ (2 * m + 2), Filter.Eventually.of_forall fun t ↦ ?_⟩
          rw [mul_pow, norm_mul, Real.norm_eq_abs, abs_pow]
        have h1 := hcomp.trans hmul_pow
        have heq : (fun t : ℝ ↦ Q (s * t) - 1 - (t ^ (2 * m + 1)) • ((s ^ (2 * m + 1)) • R)) =
            (fun t : ℝ ↦ Q (s * t) - 1 - ((s * t) ^ (2 * m + 1)) • R) := by
          funext t; rw [mul_pow, smul_smul, mul_comm (t ^ (2 * m + 1))]
        rw [heq]; exact h1
      have hU_bdd : (fun t : ℝ ↦ NormedSpace.exp (((c * t : ℝ) : ℂ) • H)) =O[𝓝 0]
          (fun _ : ℝ ↦ (1 : ℝ)) :=
        Asymptotics.isBigO_const_of_tendsto
          (y := NormedSpace.exp (((c * 0 : ℝ) : ℂ) • H))
          ((contDiff_exp_mul_real c H 0).continuous.continuousAt) one_ne_zero
      have hUn_bdd : (fun t : ℝ ↦ NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H)) =O[𝓝 0]
          (fun _ : ℝ ↦ (1 : ℝ)) := by
        have heq : (fun t : ℝ ↦ NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H)) =
            (fun t : ℝ ↦ NormedSpace.exp ((((-c) * t : ℝ) : ℂ) • H)) := by
          funext t; simp [neg_mul]
        rw [heq]
        exact Asymptotics.isBigO_const_of_tendsto
          (y := NormedSpace.exp ((((-c) * 0 : ℝ) : ℂ) • H))
          ((contDiff_exp_mul_real (-c) H 0).continuous.continuousAt) one_ne_zero
      have hUc_sub : (fun t : ℝ ↦ NormedSpace.exp (((c * t : ℝ) : ℂ) • H) - 1) =O[𝓝 0]
          (fun t : ℝ ↦ t) := by
        simpa [NormedSpace.exp_zero] using (hasDerivAt_exp_mul_real c H 0).isBigO_sub
      have hUnc_sub : (fun t : ℝ ↦ NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H) - 1) =O[𝓝 0]
          (fun t : ℝ ↦ t) := by
        have heq : (fun t : ℝ ↦ NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H) - 1) =
            (fun t : ℝ ↦ NormedSpace.exp ((((-c) * t : ℝ) : ℂ) • H) - 1) := by
          funext t; simp [neg_mul]
        rw [heq]
        simpa [NormedSpace.exp_zero] using (hasDerivAt_exp_mul_real (-c) H 0).isBigO_sub
      set Rs : EuclideanOp ι := (s ^ (2 * m + 1)) • R
      have hRs_comm :
          (fun t : ℝ ↦ NormedSpace.exp (((c * t : ℝ) : ℂ) • H) * Rs *
            NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H) - Rs) =O[𝓝 0] (fun t : ℝ ↦ t) := by
        have hid : ∀ t : ℝ,
            NormedSpace.exp (((c * t : ℝ) : ℂ) • H) * Rs *
              NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H) - Rs =
            (NormedSpace.exp (((c * t : ℝ) : ℂ) • H) - 1) * Rs *
              NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H) +
            Rs * (NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H) - 1) := by
          intro t; noncomm_ring
        simp_rw [hid]
        have hconst : (fun _ : ℝ ↦ Rs) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
          Asymptotics.isBigO_const_of_tendsto tendsto_const_nhds one_ne_zero
        have h1 : (fun t : ℝ ↦ (NormedSpace.exp (((c * t : ℝ) : ℂ) • H) - 1) * Rs *
            NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H)) =O[𝓝 0] (fun t : ℝ ↦ t) := by
          simpa using (hUc_sub.mul hconst).mul hUn_bdd
        have h2 : (fun t : ℝ ↦ Rs * (NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H) - 1)) =O[𝓝 0]
            (fun t : ℝ ↦ t) := by
          simpa using hconst.mul hUnc_sub
        exact h1.add h2
      have hsplit : ∀ t : ℝ,
          NormedSpace.exp (((c * t : ℝ) : ℂ) • H) * Q (s * t) *
              NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H) - 1 - (t ^ (2 * m + 1)) • Rs =
          NormedSpace.exp (((c * t : ℝ) : ℂ) • H) *
              (Q (s * t) - 1 - (t ^ (2 * m + 1)) • Rs) *
              NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H) +
          (t ^ (2 * m + 1)) •
              (NormedSpace.exp (((c * t : ℝ) : ℂ) • H) * Rs *
                NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H) - Rs) := by
        intro t
        have h1 := exp_real_mul_neg H (c * t)
        simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, mul_one, h1]
        abel
      simp_rw [hsplit]
      have ht1 :
          (fun t : ℝ ↦ NormedSpace.exp (((c * t : ℝ) : ℂ) • H) *
            (Q (s * t) - 1 - (t ^ (2 * m + 1)) • Rs) *
            NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H)) =O[𝓝 0]
            (fun t : ℝ ↦ t ^ (2 * m + 2)) := by
        simpa using (hU_bdd.mul hQs).mul hUn_bdd
      have ht2 :
          (fun t : ℝ ↦ (t ^ (2 * m + 1)) •
            (NormedSpace.exp (((c * t : ℝ) : ℂ) • H) * Rs *
              NormedSpace.exp (((-(c * t) : ℝ) : ℂ) • H) - Rs)) =O[𝓝 0]
            (fun t : ℝ ↦ t ^ (2 * m + 2)) := by
        have h := (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ (2 * m + 1)) (𝓝 0)).smul hRs_comm
        simpa [pow_succ] using h
      exact ht1.add ht2
    -- Product rule for `1 + t^r A + O(t^{r+1})` factors.
    have hmul_lead : ∀ {f g : ℝ → EuclideanOp ι} {A₁ A₂ : EuclideanOp ι},
        (fun t : ℝ ↦ f t - 1 - (t ^ (2 * m + 1)) • A₁) =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * m + 2)) →
        (fun t : ℝ ↦ g t - 1 - (t ^ (2 * m + 1)) • A₂) =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * m + 2)) →
        (fun t : ℝ ↦ f t * g t - 1 - (t ^ (2 * m + 1)) • (A₁ + A₂)) =O[𝓝 0]
          (fun t : ℝ ↦ t ^ (2 * m + 2)) := by
      intro f g A₁ A₂ hf hg
      have hpow1 : (fun t : ℝ ↦ t ^ (2 * m + 2)) =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * m + 1)) :=
        pow_succ_isBigO_pow (2 * m + 1)
      have hf1 : (fun t : ℝ ↦ f t - 1) =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * m + 1)) := by
        have h := (hf.trans hpow1).add (isBigO_smul_const (fun t : ℝ ↦ t ^ (2 * m + 1)) A₁)
        simpa using h
      have hg1 : (fun t : ℝ ↦ g t - 1) =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * m + 1)) := by
        have h := (hg.trans hpow1).add (isBigO_smul_const (fun t : ℝ ↦ t ^ (2 * m + 1)) A₂)
        simpa using h
      have hcross : (fun t : ℝ ↦ (f t - 1) * (g t - 1)) =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * m + 2)) := by
        have hpow2 : (fun t : ℝ ↦ t ^ (2 * m + 1) * t ^ (2 * m + 1)) =O[𝓝 0]
            (fun t : ℝ ↦ t ^ (2 * m + 2)) :=
          pow_mul_pow_isBigO_pow (by omega)
        exact (hf1.mul hg1).trans hpow2
      have hid : ∀ t : ℝ, f t * g t - 1 - (t ^ (2 * m + 1)) • (A₁ + A₂) =
          (f t - 1 - (t ^ (2 * m + 1)) • A₁) + (g t - 1 - (t ^ (2 * m + 1)) • A₂) +
            (f t - 1) * (g t - 1) := by
        intro t; rw [smul_add]; noncomm_ring
      simp_rw [hid]
      exact (hf.add hg).add hcross
    -- Factor exp(-t H) S_{2m+2}(t) into 5 conjugated Q factors.
    let F₁ : ℝ → EuclideanOp ι := fun t ↦
      NormedSpace.exp ((((-1 + u) * t : ℝ) : ℂ) • H) * Q (u * t) *
        NormedSpace.exp (((-((-1 + u) * t) : ℝ) : ℂ) • H)
    let F₂ : ℝ → EuclideanOp ι := fun t ↦
      NormedSpace.exp ((((-1 + 2 * u) * t : ℝ) : ℂ) • H) * Q (u * t) *
        NormedSpace.exp (((-((-1 + 2 * u) * t) : ℝ) : ℂ) • H)
    let F₃ : ℝ → EuclideanOp ι := fun t ↦
      NormedSpace.exp ((((-1 + 2 * u + v) * t : ℝ) : ℂ) • H) * Q (v * t) *
        NormedSpace.exp (((-((-1 + 2 * u + v) * t) : ℝ) : ℂ) • H)
    let F₄ : ℝ → EuclideanOp ι := fun t ↦
      NormedSpace.exp ((((-1 + 3 * u + v) * t : ℝ) : ℂ) • H) * Q (u * t) *
        NormedSpace.exp (((-((-1 + 3 * u + v) * t) : ℝ) : ℂ) • H)
    let F₅ : ℝ → EuclideanOp ι := fun t ↦
      NormedSpace.exp (((0 * t : ℝ) : ℂ) • H) * Q (u * t) *
        NormedSpace.exp (((-(0 * t) : ℝ) : ℂ) • H)
    have hfactor : ∀ t : ℝ,
        NormedSpace.exp (((-t : ℝ) : ℂ) • H) * suzukiOp (m + 1) A B t =
          F₁ t * F₂ t * F₃ t * F₄ t * F₅ t := by
      intro t
      have hsucc : suzukiOp (m + 1) A B t =
          suzukiOp m A B (u * t) * suzukiOp m A B (u * t) * suzukiOp m A B (v * t) *
            suzukiOp m A B (u * t) * suzukiOp m A B (u * t) := by
        rw [suzukiOp, suzukiTimes_succ hm]
        have hmap : ∀ c : ℝ,
            (((suzukiTimes m).map (c * ·)).map fun w ↦ s2Op A B (w * t)).prod =
              suzukiOp m A B (c * t) := by
          intro c
          rw [suzukiOp, List.map_map]
          congr 1
          refine List.map_congr_left fun w _ ↦ ?_
          simp only [Function.comp_apply]; congr 1; ring
        simp only [List.map_append, List.prod_append, hmap, u, v]
      rw [hsucc]
      have hQ_eq : ∀ s : ℝ, suzukiOp m A B (s * t) =
          NormedSpace.exp (((s * t : ℝ) : ℂ) • H) * Q (s * t) := by
        intro s
        simp only [Q, ← mul_assoc, exp_real_mul_neg, one_mul]
      rw [hQ_eq u, hQ_eq v]
      simp only [F₁, F₂, F₃, F₄, F₅, zero_mul, neg_zero, Complex.ofReal_zero, zero_smul,
        NormedSpace.exp_zero, one_mul, mul_one]
      have he1 : NormedSpace.exp (((-t : ℝ) : ℂ) • H) *
          NormedSpace.exp (((u * t : ℝ) : ℂ) • H) =
          NormedSpace.exp ((((-1 + u) * t : ℝ) : ℂ) • H) := by
        rw [← exp_real_add]; congr 3; ring
      have he2 : NormedSpace.exp (((-((-1 + u) * t) : ℝ) : ℂ) • H) *
          NormedSpace.exp ((((-1 + 2 * u) * t : ℝ) : ℂ) • H) =
          NormedSpace.exp (((u * t : ℝ) : ℂ) • H) := by
        rw [← exp_real_add]; congr 3; ring
      have he3 : NormedSpace.exp (((-((-1 + 2 * u) * t) : ℝ) : ℂ) • H) *
          NormedSpace.exp ((((-1 + 2 * u + v) * t : ℝ) : ℂ) • H) =
          NormedSpace.exp (((v * t : ℝ) : ℂ) • H) := by
        rw [← exp_real_add]; congr 3; ring
      have he4 : NormedSpace.exp (((-((-1 + 2 * u + v) * t) : ℝ) : ℂ) • H) *
          NormedSpace.exp ((((-1 + 3 * u + v) * t : ℝ) : ℂ) • H) =
          NormedSpace.exp (((u * t : ℝ) : ℂ) • H) := by
        rw [← exp_real_add]; congr 3; ring
      have he5 : NormedSpace.exp (((-((-1 + 3 * u + v) * t) : ℝ) : ℂ) • H) =
          NormedSpace.exp (((u * t : ℝ) : ℂ) • H) := by
        congr 3; simp only [v]; ring
      calc
        NormedSpace.exp (((-t : ℝ) : ℂ) • H) *
            (NormedSpace.exp (((u * t : ℝ) : ℂ) • H) * Q (u * t) *
              (NormedSpace.exp (((u * t : ℝ) : ℂ) • H) * Q (u * t)) *
              (NormedSpace.exp (((v * t : ℝ) : ℂ) • H) * Q (v * t)) *
              (NormedSpace.exp (((u * t : ℝ) : ℂ) • H) * Q (u * t)) *
              (NormedSpace.exp (((u * t : ℝ) : ℂ) • H) * Q (u * t)))
            = (NormedSpace.exp (((-t : ℝ) : ℂ) • H) * NormedSpace.exp (((u * t : ℝ) : ℂ) • H)) *
                Q (u * t) * NormedSpace.exp (((u * t : ℝ) : ℂ) • H) * Q (u * t) *
                NormedSpace.exp (((v * t : ℝ) : ℂ) • H) * Q (v * t) *
                NormedSpace.exp (((u * t : ℝ) : ℂ) • H) * Q (u * t) *
                NormedSpace.exp (((u * t : ℝ) : ℂ) • H) * Q (u * t) := by
              simp only [mul_assoc]
        _ = NormedSpace.exp ((((-1 + u) * t : ℝ) : ℂ) • H) * Q (u * t) *
              (NormedSpace.exp (((-((-1 + u) * t) : ℝ) : ℂ) • H) *
                NormedSpace.exp ((((-1 + 2 * u) * t : ℝ) : ℂ) • H)) * Q (u * t) *
              (NormedSpace.exp (((-((-1 + 2 * u) * t) : ℝ) : ℂ) • H) *
                NormedSpace.exp ((((-1 + 2 * u + v) * t : ℝ) : ℂ) • H)) * Q (v * t) *
              (NormedSpace.exp (((-((-1 + 2 * u + v) * t) : ℝ) : ℂ) • H) *
                NormedSpace.exp ((((-1 + 3 * u + v) * t : ℝ) : ℂ) • H)) * Q (u * t) *
              NormedSpace.exp (((-((-1 + 3 * u + v) * t) : ℝ) : ℂ) • H) * Q (u * t) := by
              rw [he1, he2, he3, he4, he5]
        _ = _ := by simp only [mul_assoc]
    have hprod5 :=
      hmul_lead (hmul_lead (hmul_lead (hmul_lead (hconj (-1 + u) u) (hconj (-1 + 2 * u) u))
        (hconj (-1 + 2 * u + v) v)) (hconj (-1 + 3 * u + v) u)) (hconj 0 u)
    have hcancel :
        (u ^ (2 * m + 1)) • R + (u ^ (2 * m + 1)) • R + (v ^ (2 * m + 1)) • R +
          (u ^ (2 * m + 1)) • R + (u ^ (2 * m + 1)) • R = 0 := by
      have h1 :
          (u ^ (2 * m + 1)) • R + (u ^ (2 * m + 1)) • R + (v ^ (2 * m + 1)) • R +
            (u ^ (2 * m + 1)) • R + (u ^ (2 * m + 1)) • R =
          (4 * u ^ (2 * m + 1) + v ^ (2 * m + 1)) • R := by
        simp only [← add_smul]
        congr 1; ring
      rw [h1]
      have hc := suzukiCoeff_cancel (k := m + 1) (by omega)
      have he : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [he] at hc
      rw [show 4 * u ^ (2 * m + 1) + v ^ (2 * m + 1) = 0 from hc, zero_smul]
    simp only [hcancel, smul_zero, sub_zero] at hprod5
    have hrew : (fun t : ℝ ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • H) * suzukiOp (m + 1) A B t - 1) =
        fun t : ℝ ↦ F₁ t * F₂ t * F₃ t * F₄ t * F₅ t - 1 := by
      funext t; rw [hfactor t]
    rw [hrew]
    have he2 : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [he2]
    exact hprod5


end OperatorCalculus

end Papers.arxiv_2403_15540
