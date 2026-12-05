module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Tachi, "A Proper Definition of
   Higher Order Rigidity", arXiv:2410.15541, https://arxiv.org/abs/2410.15541. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2410_15541.OrderRigidity

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cusp Mechanism: Smooth Implicit Watt Branches and Hadamard Bifurcation

Smooth realization of the bifurcated finite motions of the connected Watt's cusp mechanism
(`arXiv:2410.15541`, `v1`, Section 4 and Figures 1--2):

* Counterexample to the Section 4 order-5 formula `-10 a₁ b₁²` at line 293
  (`erratum_watts_fifthOrder_counterexample`).
* Smooth implicit crank-rocker function `wattPhi` via `ContDiffAt.implicitFunction`, Taylor
  asymptotics of the midpoint curve `cuspQ`, and 6-fold Hadamard division of the connecting-bar
  defect `cuspH(t, u) = t^6 cuspF(t, u)` producing the two transverse smooth branches
  `cuspPathMode1` (`u₀ = √6`) and `cuspPathMode2` (`u₀ = -√6`).

## Main declarations

* `Papers.arxiv_2410_15541.erratum_watts_fifthOrder_counterexample`
* `Papers.arxiv_2410_15541.cuspPathMode1`,
  `Papers.arxiv_2410_15541.cuspPathMode2`
* `Papers.arxiv_2410_15541.cuspPathMode1_spec`,
  `Papers.arxiv_2410_15541.cuspPathMode2_spec`

## Source correspondence

* Section 4 (`high-order-flexibility.tex` lines 293, 373--385) and Figures 1--2
  (`cusp-mechanism.pdf`): `erratum_watts_fifthOrder_counterexample`, `cuspPathMode1`,
  `cuspPathMode2`.

## Formalization Notes

See `README.md#formalization-notes` for `erratum_watts_fifthOrder_counterexample`
(`high-order-flexibility.tex` line 293).
-/

public section

open scoped ContDiff EuclideanGeometry InnerProductSpace Topology
open Asymptotics Filter MeasureTheory

namespace Papers.arxiv_2410_15541

section TaylorAndWattsFifthOrder

private lemma iteratedDeriv_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ L (f t)) x = L (iteratedDeriv k f x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun t ↦ L (f t)) = fun t ↦ L (iteratedDeriv k f t) from funext ih]
    exact (L.hasFDerivAt.comp_hasDerivAt x (hf.differentiable_iteratedDeriv k
      (by exact_mod_cast ENat.natCast_lt_top k)).differentiableAt.hasDerivAt).deriv

private lemma iteratedDeriv_euclid2_coord {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (x : ℝ) (i : Fin 2) : iteratedDeriv k f x i = iteratedDeriv k (fun t ↦ f t i) x :=
  (iteratedDeriv_clm_apply ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap) hf k x).symm

private lemma iteratedDeriv_pi_apply {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → V → E} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) (u : V) :
    iteratedDeriv k f x u = iteratedDeriv k (fun t ↦ f t u) x :=
  (iteratedDeriv_clm_apply (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ E) u)
    hf k x).symm

private lemma contDiff_euclid2_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ fun x ↦ f x i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap).contDiff.comp hf

private lemma contDiff_euclid2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin 2)} (hf : ∀ i : Fin 2, ContDiff ℝ ∞ fun x ↦ f x i) :
    ContDiff ℝ ∞ f :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp (contDiff_pi.mpr hf)

private lemma poly_range_isLittleO_eq_zero {n : ℕ} {c : ℕ → ℝ}
    (ho : (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1), c k * t ^ k) =o[𝓝[>] 0] fun t ↦ t ^ n) :
    ∀ k ≤ n, c k = 0 := by
  intro k hk; induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hpow : (fun t : ℝ ↦ t ^ n) =O[𝓝[>] 0] fun t ↦ t ^ k := IsBigO.of_bound 1 (by
      filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
        t ht1 ht0
      rw [Real.norm_of_nonneg (pow_nonneg ht0.le n), Real.norm_of_nonneg (pow_nonneg ht0.le k),
        one_mul]; exact pow_le_pow_of_le_one ht0.le ht1 hk)
    have hok : (fun t : ℝ ↦ ∑ j ∈ Finset.Ico k (n + 1), c j * t ^ j) =o[𝓝[>] 0] fun t ↦ t ^ k := by
      refine (ho.trans_isBigO hpow).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      dsimp only; rw [show Finset.range (n + 1) = Finset.range k ∪ Finset.Ico k (n + 1) by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega),
        Finset.sum_eq_zero fun j hj ↦ by
          have hjk := Finset.mem_range.mp hj; rw [ih j hjk (hjk.le.trans hk), zero_mul], zero_add]
    have hdiv : (fun t : ℝ ↦ c k + ∑ j ∈ Finset.Ico (k + 1) (n + 1), c j * t ^ (j - k))
        =o[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) := by
      refine ((isBigO_refl (fun t : ℝ ↦ (t ^ k)⁻¹) (𝓝[>] 0)).mul_isLittleO hok).congr' ?_
        (by filter_upwards [self_mem_nhdsWithin] with t ht
            exact inv_mul_cancel₀ (pow_ne_zero k ht.ne'))
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [show Finset.Ico k (n + 1) = insert k (Finset.Ico (k + 1) (n + 1)) by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.sum_insert (by simp),
        mul_add, ← mul_assoc, mul_comm (t ^ k)⁻¹ (c k), mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero k ht.ne'), mul_one, Finset.mul_sum]
      refine congrArg (c k + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [← mul_assoc, mul_comm (t ^ k)⁻¹ (c j), mul_assoc, mul_comm (t ^ k)⁻¹ (t ^ j),
        ← pow_sub₀ t ht.ne' (Nat.le_trans (Nat.le_succ k) (Finset.mem_Ico.mp hj).1)]
    have ht_ck := ((by fun_prop : Continuous fun t : ℝ ↦
      c k + ∑ j ∈ Finset.Ico (k + 1) (n + 1), c j * t ^ (j - k)).continuousAt
      (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Finset.sum_eq_zero (fun j hj ↦ by
      have := (Finset.mem_Ico.mp hj).1; simp [zero_pow (by omega : j - k ≠ 0)]), add_zero] at ht_ck
    exact tendsto_nhds_unique ht_ck ((isLittleO_one_iff ℝ).mp hdiv)

private lemma iteratedDeriv_eq_of_isLittleO {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {n : ℕ}
    {c : ℕ → ℝ} (ho : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range (n + 1), c k * t ^ k) =o[𝓝 0]
      fun t ↦ t ^ n) : ∀ k ≤ n, iteratedDeriv k f 0 = (Nat.factorial k : ℝ) * c k := by
  have htay := taylor_isLittleO_univ (f := f) (x₀ := 0) (n := n) (hf.of_le (by simp))
  simp_rw [taylor_within_apply, sub_zero, iteratedDerivWithin_univ, smul_eq_mul] at htay
  have hzero := poly_range_isLittleO_eq_zero
    (c := fun k ↦ (Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f 0 - c k)
    (((ho.sub htay).mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).congr' (Eventually.of_forall fun t ↦
      by dsimp only; rw [Finset.sum_congr rfl fun k _ ↦ show ((Nat.factorial k : ℝ)⁻¹ *
          iteratedDeriv k f 0 - c k) * t ^ k = (Nat.factorial k : ℝ)⁻¹ * t ^ k *
            iteratedDeriv k f 0 - c k * t ^ k by ring, Finset.sum_sub_distrib]; ring)
      EventuallyEq.rfl)
  intro k hk; have hm : (Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f 0 = c k :=
    sub_eq_zero.mp (hzero k hk)
  rw [← hm, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

private lemma isBigO_pow_of_cont (f : ℝ → ℝ) {g : ℝ → ℝ} (hg : Continuous g) (k : ℕ)
    (hfg : ∀ x, f x = g x * x ^ k) : f =O[𝓝 0] fun x ↦ x ^ k :=
  ((isBigO_norm_left.mp ((hg.continuousAt (x := 0)).norm.isBigO_one ℝ)).mul
    (isBigO_refl (fun x : ℝ ↦ x ^ k) (𝓝 0))).congr'
    (Eventually.of_forall fun x ↦ (hfg x).symm) (Eventually.of_forall fun _ ↦ by simp)

private lemma isBigO_id_of_cont (f : ℝ → ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (hfg : ∀ x, f x = g x * x) : f =O[𝓝 0] fun x ↦ x := by
  simpa only [pow_one] using isBigO_pow_of_cont f hg 1 (fun x ↦ by simpa only [pow_one] using hfg x)

private lemma isLittleO_pow_of_cont (f : ℝ → ℝ) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0)
    (k : ℕ) (hfg : ∀ x, f x = g x * x ^ k) : f =o[𝓝 0] fun x ↦ x ^ k :=
  ((isBigO_refl (fun x : ℝ ↦ x ^ k) (𝓝 0)).mul_isLittleO ((isLittleO_one_iff ℝ).mpr
    (by simpa [hg0] using hg.continuousAt.tendsto (x := (0 : ℝ))))).congr'
    (Eventually.of_forall fun x ↦ by dsimp only; rw [hfg x, mul_comm])
    (Eventually.of_forall fun _ ↦ by simp)

private lemma cos_taylor3_isLittleO :
    (fun x : ℝ ↦ Real.cos x - (1 - x ^ 2 / 2)) =o[𝓝 0] fun x ↦ x ^ 3 := by
  refine (taylor_isLittleO_univ (f := Real.cos) (x₀ := 0) (n := 3) (@Real.contDiff_cos 3)).congr'
    (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ by ring)
  dsimp only; rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sub_zero,
    iteratedDerivWithin_univ, smul_eq_mul, iteratedDeriv_zero, iteratedDeriv_one, Real.cos_zero,
    Real.deriv_cos, Real.sin_zero, neg_zero]
  have hc2 := congrArg (fun f : ℝ → ℝ ↦ f 0) (Real.iteratedDeriv_even_cos 1)
  have hc3 := congrArg (fun f : ℝ → ℝ ↦ f 0) (Real.iteratedDeriv_odd_cos 1)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hc2 hc3; rw [hc2, hc3]; norm_num [Nat.factorial]; ring

private lemma sin_taylor3_isLittleO :
    (fun x : ℝ ↦ Real.sin x - (x - x ^ 3 / 6)) =o[𝓝 0] fun x ↦ x ^ 3 := by
  refine (taylor_isLittleO_univ (f := Real.sin) (x₀ := 0) (n := 3) (@Real.contDiff_sin 3)).congr'
    (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ by ring)
  dsimp only; rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sub_zero,
    iteratedDerivWithin_univ, smul_eq_mul, iteratedDeriv_zero, iteratedDeriv_one, Real.sin_zero,
    Real.deriv_sin, Real.cos_zero]
  have hs2 := congrArg (fun f : ℝ → ℝ ↦ f 0) (Real.iteratedDeriv_even_sin 1)
  have hs3 := congrArg (fun f : ℝ → ℝ ↦ f 0) (Real.iteratedDeriv_odd_sin 1)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hs2 hs3; rw [hs2, hs3]; norm_num [Nat.factorial]; ring

private lemma pow_succ_isLittleO_pow (k : ℕ) : (fun t : ℝ ↦ t ^ (k + 1)) =o[𝓝 0] fun t ↦ t ^ k := by
  simpa [pow_succ] using (isBigO_refl (fun t : ℝ ↦ t ^ k) (𝓝 0)).mul_isLittleO
    ((isLittleO_one_iff ℝ).mpr (continuous_id : Continuous fun t : ℝ ↦ t).continuousAt)

/-- Section 4 compiled-source erratum (`high-order-flexibility.tex` line 293): for exact
unit-circle motion `γ(t) = (cos(t²/2 + t³/3), sin(t²/2 + t³/3))` (`a₁ = 1, b₁ = 2`), the
`x`-coordinate of `γ^{(5)}(0)` is `-10 a₁ b₁ = -20`, whereas the compiled formula `-10 a₁ b₁²`
evaluates to `-40`. -/
theorem erratum_watts_fifthOrder_counterexample :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ !₂[Real.cos (t ^ 2 / 2 + t ^ 3 / 3), Real.sin (t ^ 2 / 2 + t ^ 3 / 3)]
    ContDiff ℝ ∞ γ ∧ γ 0 = !₂[1, 0] ∧ (∀ t : ℝ, ‖γ t‖ = 1) ∧
      iteratedDeriv 1 γ 0 = 0 ∧ iteratedDeriv 2 γ 0 = !₂[0, 1] ∧
      iteratedDeriv 3 γ 0 = !₂[0, 2] ∧ iteratedDeriv 5 γ 0 0 = -10 * (1 : ℝ) * 2 ∧
      iteratedDeriv 5 γ 0 0 ≠ -10 * (1 : ℝ) * (2 : ℝ) ^ 2 := by
  let θ : ℝ → ℝ := fun t ↦ t ^ 2 / 2 + t ^ 3 / 3
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[Real.cos (θ t), Real.sin (θ t)]
  change ContDiff ℝ ∞ γ ∧ γ 0 = !₂[1, 0] ∧ (∀ t : ℝ, ‖γ t‖ = 1) ∧
    iteratedDeriv 1 γ 0 = 0 ∧ iteratedDeriv 2 γ 0 = !₂[0, 1] ∧
    iteratedDeriv 3 γ 0 = !₂[0, 2] ∧ iteratedDeriv 5 γ 0 0 = -10 * (1 : ℝ) * 2 ∧
    iteratedDeriv 5 γ 0 0 ≠ -10 * (1 : ℝ) * (2 : ℝ) ^ 2
  have hθ_cd : ContDiff ℝ ∞ θ := by
    change ContDiff ℝ ∞ fun t : ℝ ↦ t ^ 2 / 2 + t ^ 3 / 3; fun_prop
  have hγ_cd : ContDiff ℝ ∞ γ :=
    contDiff_euclid2 fun i ↦ by fin_cases i <;> [exact hθ_cd.cos; exact hθ_cd.sin]
  have hθ_tend : Tendsto θ (𝓝 0) (𝓝 0) := by
    simpa [θ] using hθ_cd.continuous.continuousAt.tendsto (x := (0 : ℝ))
  have hpow3 : (fun t ↦ (θ t) ^ 3) =O[𝓝 0] fun t ↦ t ^ 6 := by
    simpa [← pow_mul] using (isBigO_pow_of_cont θ
      (by fun_prop : Continuous fun t : ℝ ↦ 1 / 2 + t / 3) 2 fun t ↦ by dsimp only [θ]; ring).pow 3
  let ccos : ℕ → ℝ :=
    fun k ↦ if k = 0 then 1 else if k = 4 then -1 / 8 else if k = 5 then -1 / 6 else 0
  let csin : ℕ → ℝ := fun k ↦ if k = 2 then 1 / 2 else if k = 3 then 1 / 3 else 0
  have hcos_d := iteratedDeriv_eq_of_isLittleO hθ_cd.cos (n := 5) (c := ccos) <| by
    have ho5 := ((cos_taylor3_isLittleO.comp_tendsto hθ_tend).trans_isBigO hpow3).trans
      (pow_succ_isLittleO_pow 5)
    have hrem := isLittleO_pow_of_cont (fun t : ℝ ↦ -t ^ 6 / 18)
      (by fun_prop : Continuous fun t : ℝ ↦ -t / 18) (by norm_num) 5 fun t ↦ by ring
    refine (ho5.add hrem).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [Function.comp_def, θ]; simp only [ccos, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]; norm_num; ring
  have hsin_d := iteratedDeriv_eq_of_isLittleO hθ_cd.sin (n := 5) (c := csin) <| by
    have ho5 := ((sin_taylor3_isLittleO.comp_tendsto hθ_tend).trans_isBigO hpow3).trans
      (pow_succ_isLittleO_pow 5)
    have hrem := (hpow3.trans_isLittleO (pow_succ_isLittleO_pow 5)).const_mul_left (-1 / 6)
    refine (ho5.add hrem).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [Function.comp_def, θ]; simp only [csin, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]; norm_num; ring
  have h0 (k : ℕ) : iteratedDeriv k γ 0 0 = iteratedDeriv k (fun t ↦ Real.cos (θ t)) 0 :=
    iteratedDeriv_euclid2_coord hγ_cd k 0 0
  have h1 (k : ℕ) : iteratedDeriv k γ 0 1 = iteratedDeriv k (fun t ↦ Real.sin (θ t)) 0 :=
    iteratedDeriv_euclid2_coord hγ_cd k 0 1
  refine ⟨hγ_cd, by ext i; fin_cases i <;> simp [γ, θ], fun t ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq, γ]
  · ext i; fin_cases i <;> [exact (h0 1).trans (by simp [hcos_d 1 (by omega), ccos]);
      exact (h1 1).trans (by simp [hsin_d 1 (by omega), csin])]
  · ext i; fin_cases i <;> [exact (h0 2).trans (by simp [hcos_d 2 (by omega), ccos]);
      exact (h1 2).trans (by simp [hsin_d 2 (by omega), csin])]
  · ext i; fin_cases i <;> [exact (h0 3).trans (by simp [hcos_d 3 (by omega), ccos]);
      (exact (h1 3).trans (by simp [hsin_d 3 (by omega), csin]; norm_num [Nat.factorial]))]
  · rw [h0 5, hcos_d 5 (by omega)]; simp [ccos]; norm_num [Nat.factorial]
  · rw [h0 5, hcos_d 5 (by omega)]; simp [ccos]; norm_num [Nat.factorial]

end TaylorAndWattsFifthOrder

section CuspSmoothConstruction

private lemma clm_isInvertible_of_ne_zero {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) : L.IsInvertible :=
  ⟨{ toFun := L, invFun := fun y ↦ (L 1)⁻¹ * y
     left_inv := fun x ↦ by
       rw [show L x = x * L 1 by simpa [smul_eq_mul] using L.map_smul x 1]; field_simp [hL]
     right_inv := fun y ↦ by
       rw [show L ((L 1)⁻¹ * y) = ((L 1)⁻¹ * y) * L 1 by
         simpa [smul_eq_mul] using L.map_smul ((L 1)⁻¹ * y) 1]; field_simp [hL]
     map_add' := L.map_add, map_smul' := L.map_smul
     continuous_toFun := L.continuous
     continuous_invFun := continuous_const.mul continuous_id }, rfl⟩

private lemma exists_smooth_implicit_curve {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {u₀ : ℝ}
    (hf0 : f (0, u₀) = 0) (hfderiv : fderiv ℝ f (0, u₀) (0, 1) ≠ 0) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ u 0 = u₀ ∧
      ∃ δ > 0, ∀ t ∈ Metric.ball (0 : ℝ) δ, f (t, u t) = 0 := by
  have cdf : ContDiffAt ℝ ∞ f (0, u₀) := hf.contDiffAt
  have hinv0 : (fderiv ℝ f (0, u₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    clm_isInvertible_of_ne_zero (by simpa using hfderiv)
  let ψ : ℝ → ℝ := cdf.implicitFunction (by simp) hinv0
  have hψ0 : ψ 0 = u₀ := cdf.implicitFunction_apply_self (by simp) hinv0
  have hψ_eq : ∀ᶠ t in 𝓝 (0 : ℝ), f (t, ψ t) = 0 := by
    simpa [hf0] using cdf.eventually_apply_implicitFunction (by simp) hinv0
  have hψ_iff : ∀ᶠ v in 𝓝 (0, u₀), f v = 0 ↔ ψ v.1 = v.2 := by
    simpa [hf0] using cdf.eventually_apply_eq_iff_implicitFunction (by simp) hinv0
  have hψ_cd0 : ContDiffAt ℝ ∞ ψ 0 := cdf.contDiffAt_implicitFunction (by simp) hinv0
  have hne_fd : ∀ᶠ v in 𝓝 (0, u₀), fderiv ℝ f v (0, 1) ≠ 0 :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt.eventually_ne hfderiv
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_nhds_iff.mp hψ_iff
  have hpair : Tendsto (fun t : ℝ ↦ (t, ψ t)) (𝓝 0) (𝓝 (0, u₀)) := by
    simpa [hψ0] using (continuousAt_id.prodMk hψ_cd0.continuousAt).tendsto
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp
    (hψ_eq.and (hpair.eventually (Filter.Eventually.and (hU_open.mem_nhds hU_mem) hne_fd)))
  have hψ_on : ContDiffOn ℝ ∞ ψ (Metric.ball 0 r) := by
    rw [Metric.isOpen_ball.contDiffOn_iff]; intro t₀ ht₀
    obtain ⟨hf_t₀, hU_t₀, hfd_t₀⟩ := hr t₀ ht₀
    have cdf_t₀ : ContDiffAt ℝ ∞ f (t₀, ψ t₀) := hf.contDiffAt
    have hinv_t₀ : (fderiv ℝ f (t₀, ψ t₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
      clm_isInvertible_of_ne_zero (by simpa using hfd_t₀)
    let ψ_loc : ℝ → ℝ := cdf_t₀.implicitFunction (by simp) hinv_t₀
    have hloc_cd : ContDiffAt ℝ ∞ ψ_loc t₀ := cdf_t₀.contDiffAt_implicitFunction (by simp) hinv_t₀
    have hloc_eq : ∀ᶠ t in 𝓝 t₀, f (t, ψ_loc t) = 0 := by
      simpa [hf_t₀] using cdf_t₀.eventually_apply_implicitFunction (by simp) hinv_t₀
    have hloc_tend : Tendsto (fun t : ℝ ↦ (t, ψ_loc t)) (𝓝 t₀) (𝓝 (t₀, ψ t₀)) := by
      have hloc0 : ψ_loc t₀ = ψ t₀ := cdf_t₀.implicitFunction_apply_self (by simp) hinv_t₀
      rw [← hloc0]
      exact (continuousAt_id.prodMk hloc_cd.continuousAt).tendsto
    exact hloc_cd.congr_of_eventuallyEq (by
      filter_upwards [hloc_eq, hloc_tend.eventually (hU_open.mem_nhds hU_t₀)] with t hft htU
      exact (hU_sub htU).mp hft)
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let u : ℝ → ℝ := fun t ↦ χ t * ψ t
  have hu_cd : ContDiff ℝ ∞ u := by
    rw [contDiff_iff_contDiffAt]; intro t
    by_cases ht : t ∈ Metric.ball (0 : ℝ) r
    · exact (χ.contDiffAt (n := (⊤ : ℕ∞))).mul (hψ_on.contDiffAt (Metric.isOpen_ball.mem_nhds ht))
    · have hdist : χ.rOut < dist t 0 := by
        simp only [Metric.mem_ball, not_lt] at ht; simpa [χ] using lt_of_lt_of_le (by linarith) ht
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_const
          (continuous_id.dist continuous_const)).mem_nhds hdist] with s hs
        rw [show u s = χ s * ψ s from rfl, χ.zero_of_le_dist (by simpa using hs.le), zero_mul])
  refine ⟨u, hu_cd, ?_, r / 4, by positivity, fun t ht ↦ ?_⟩
  · simp [u, χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [χ]; positivity)), hψ0]
  · simpa [u, χ.one_of_mem_closedBall (Metric.mem_closedBall.mpr (Metric.mem_ball.mp ht).le)]
      using (hr t (Metric.ball_subset_ball (by linarith) ht)).1

private noncomputable def wattLinkFn (p : ℝ × ℝ) : ℝ :=
  (3 - Real.cos p.2 - Real.cos p.1) ^ 2 + (1 + Real.sin p.2 - Real.sin p.1) ^ 2 - 2

private lemma contDiff_wattLinkFn : ContDiff ℝ ∞ wattLinkFn := by
  change ContDiff ℝ ∞ fun p : ℝ × ℝ ↦
    (3 - Real.cos p.2 - Real.cos p.1) ^ 2 + (1 + Real.sin p.2 - Real.sin p.1) ^ 2 - 2
  fun_prop

private noncomputable def wattPhiData :
    { φ : ℝ → ℝ // ContDiff ℝ ∞ φ ∧ φ 0 = 0 ∧
      ∃ δ > 0, ∀ θ ∈ Metric.ball (0 : ℝ) δ, wattLinkFn (θ, φ θ) = 0 } := by
  have h0 : wattLinkFn (0, 0) = 0 := by norm_num [wattLinkFn]
  have hfd : fderiv ℝ wattLinkFn (0, 0) (0, 1) ≠ 0 := by
    let g : ℝ → ℝ := fun y ↦ wattLinkFn (0, y)
    have hA : HasDerivAt (fun y : ℝ ↦ 3 - Real.cos y - Real.cos 0) (Real.sin 0) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) 3).sub (Real.hasDerivAt_cos 0)).sub_const (Real.cos 0)
    have hB : HasDerivAt (fun y : ℝ ↦ 1 + Real.sin y - Real.sin 0) (Real.cos 0) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) 1).add (Real.hasDerivAt_sin 0)).sub_const (Real.sin 0)
    have hg1 : HasDerivAt g (2 * (3 - Real.cos 0 - Real.cos 0) * Real.sin 0 +
        2 * (1 + Real.sin 0 - Real.sin 0) * Real.cos 0) 0 := by
      rw [show g = fun y ↦ (3 - Real.cos y - Real.cos 0) * (3 - Real.cos y - Real.cos 0) +
        (1 + Real.sin y - Real.sin 0) * (1 + Real.sin y - Real.sin 0) - 2 from
        funext fun y ↦ by simp [g, wattLinkFn, sq]]
      exact (((hA.mul hA).add (hB.mul hB)).sub_const 2).congr_deriv (by simp; ring)
    have hg2 : HasDerivAt g (fderiv ℝ wattLinkFn (0, 0) (0, 1)) 0 :=
      (contDiff_wattLinkFn.differentiable (by simp) (0, 0)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) 0).prodMk (hasDerivAt_id 0))
    rw [hg2.unique hg1]; norm_num
  exact Classical.indefiniteDescription _ (exists_smooth_implicit_curve contDiff_wattLinkFn h0 hfd)

private noncomputable def wattPhi : ℝ → ℝ := wattPhiData.1
private lemma contDiff_wattPhi : ContDiff ℝ ∞ wattPhi := wattPhiData.2.1
private lemma wattPhi_zero : wattPhi 0 = 0 := wattPhiData.2.2.1
private lemma wattPhi_tendsto : Tendsto wattPhi (𝓝 0) (𝓝 0) := by
  simpa [wattPhi_zero] using contDiff_wattPhi.continuous.continuousAt.tendsto (x := (0 : ℝ))
private lemma wattPhi_eq_nhds : ∀ᶠ θ in 𝓝 (0 : ℝ), wattLinkFn (θ, wattPhi θ) = 0 := by
  obtain ⟨δ, hδ, h⟩ := wattPhiData.2.2.2; exact eventually_of_mem (Metric.ball_mem_nhds 0 hδ) h

private lemma deriv_eq_zero_of_eventuallyEq_zero {f g : ℝ → ℝ} (hf : f =ᶠ[𝓝 (0 : ℝ)] 0)
    (hderiv : ∀ θ, HasDerivAt f (g θ) θ) : g =ᶠ[𝓝 (0 : ℝ)] 0 := by
  filter_upwards [hf.eventually_nhds] with θ (hθ : f =ᶠ[𝓝 θ] 0)
  have hd : deriv f θ = 0 := by rw [hθ.deriv_eq]; simp
  rw [← (hderiv θ).deriv, hd]; rfl

private lemma wattPhi_derivs :
    deriv wattPhi 0 = 1 ∧ iteratedDeriv 2 wattPhi 0 = -2 ∧ iteratedDeriv 3 wattPhi 0 = 6 := by
  let φ := wattPhi; have hφ := contDiff_wattPhi
  let d1 := deriv φ; let d2 := deriv d1; let d3 := deriv d2
  have hd1_cd : ContDiff ℝ ∞ d1 := (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hd2_cd : ContDiff ℝ ∞ d2 := (hd1_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hφ_d (θ : ℝ) := (hφ.differentiable (by simp) θ).hasDerivAt
  have hd1_d (θ : ℝ) := (hd1_cd.differentiable (by simp) θ).hasDerivAt
  have hd2_d (θ : ℝ) := (hd2_cd.differentiable (by simp) θ).hasDerivAt
  let A : ℝ → ℝ := fun θ ↦ 3 - Real.cos (φ θ) - Real.cos θ
  let B : ℝ → ℝ := fun θ ↦ 1 + Real.sin (φ θ) - Real.sin θ
  let A1 : ℝ → ℝ := fun θ ↦ d1 θ * Real.sin (φ θ) + Real.sin θ
  let B1 : ℝ → ℝ := fun θ ↦ d1 θ * Real.cos (φ θ) - Real.cos θ
  let A2 : ℝ → ℝ := fun θ ↦ d2 θ * Real.sin (φ θ) + d1 θ * d1 θ * Real.cos (φ θ) + Real.cos θ
  let B2 : ℝ → ℝ := fun θ ↦ d2 θ * Real.cos (φ θ) - d1 θ * d1 θ * Real.sin (φ θ) + Real.sin θ
  let A3 : ℝ → ℝ := fun θ ↦ d3 θ * Real.sin (φ θ) + 3 * d1 θ * d2 θ * Real.cos (φ θ) -
    d1 θ ^ 3 * Real.sin (φ θ) - Real.sin θ
  let B3 : ℝ → ℝ := fun θ ↦ d3 θ * Real.cos (φ θ) - 3 * d1 θ * d2 θ * Real.sin (φ θ) -
    d1 θ ^ 3 * Real.cos (φ θ) + Real.cos θ
  have hA (θ : ℝ) : HasDerivAt A (A1 θ) θ :=
    (((hasDerivAt_const θ 3).sub ((Real.hasDerivAt_cos (φ θ)).comp θ (hφ_d θ))).sub
      (Real.hasDerivAt_cos θ)).congr_deriv (by ring)
  have hB (θ : ℝ) : HasDerivAt B (B1 θ) θ :=
    (((hasDerivAt_const θ 1).add ((Real.hasDerivAt_sin (φ θ)).comp θ (hφ_d θ))).sub
      (Real.hasDerivAt_sin θ)).congr_deriv (by ring)
  have hA1 (θ : ℝ) : HasDerivAt A1 (A2 θ) θ := (((hd1_d θ).mul ((Real.hasDerivAt_sin (φ θ)).comp θ
    (hφ_d θ))).add (Real.hasDerivAt_sin θ)).congr_deriv (by simp only [Function.comp_apply]; ring)
  have hB1 (θ : ℝ) : HasDerivAt B1 (B2 θ) θ := (((hd1_d θ).mul ((Real.hasDerivAt_cos (φ θ)).comp θ
    (hφ_d θ))).sub (Real.hasDerivAt_cos θ)).congr_deriv (by simp only [Function.comp_apply]; ring)
  have hA2 (θ : ℝ) : HasDerivAt A2 (A3 θ) θ :=
    ((((hd2_d θ).mul ((Real.hasDerivAt_sin (φ θ)).comp θ (hφ_d θ))).add
      (((hd1_d θ).mul (hd1_d θ)).mul ((Real.hasDerivAt_cos (φ θ)).comp θ (hφ_d θ)))).add
      (Real.hasDerivAt_cos θ)).congr_deriv (by simp only [Function.comp_apply, Pi.mul_apply]; ring)
  have hB2 (θ : ℝ) : HasDerivAt B2 (B3 θ) θ :=
    ((((hd2_d θ).mul ((Real.hasDerivAt_cos (φ θ)).comp θ (hφ_d θ))).sub
      (((hd1_d θ).mul (hd1_d θ)).mul ((Real.hasDerivAt_sin (φ θ)).comp θ (hφ_d θ)))).add
      (Real.hasDerivAt_sin θ)).congr_deriv (by simp only [Function.comp_apply, Pi.mul_apply]; ring)
  have hF1 : (fun θ ↦ A θ * A1 θ + B θ * B1 θ) =ᶠ[𝓝 0] 0 :=
    (deriv_eq_zero_of_eventuallyEq_zero (g := fun θ ↦ 2 * (A θ * A1 θ + B θ * B1 θ))
      (wattPhi_eq_nhds.mono fun θ hθ ↦ by simpa [wattLinkFn, A, B, sq] using hθ)
      fun θ ↦ ((((hA θ).mul (hA θ)).add ((hB θ).mul (hB θ))).sub_const 2).congr_deriv
        (by ring)).mono fun θ hθ ↦ by dsimp only [Pi.zero_apply] at hθ ⊢; linarith
  have hF2 : (fun θ ↦ A1 θ * A1 θ + A θ * A2 θ + B1 θ * B1 θ + B θ * B2 θ) =ᶠ[𝓝 0] 0 :=
    deriv_eq_zero_of_eventuallyEq_zero hF1 fun θ ↦
      (((hA θ).mul (hA1 θ)).add ((hB θ).mul (hB1 θ))).congr_deriv (by ring)
  have hF3 : (fun θ ↦ 3 * A1 θ * A2 θ + A θ * A3 θ + 3 * B1 θ * B2 θ + B θ * B3 θ) =ᶠ[𝓝 0] 0 :=
    deriv_eq_zero_of_eventuallyEq_zero hF2 fun θ ↦
      ((((((hA1 θ).mul (hA1 θ)).add ((hA θ).mul (hA2 θ))).add
        ((hB1 θ).mul (hB1 θ))).add ((hB θ).mul (hB2 θ)))).congr_deriv (by ring)
  have e1 := hF1.self_of_nhds; have e2 := hF2.self_of_nhds; have e3 := hF3.self_of_nhds
  simp only [Pi.zero_apply, A, B, A1, B1, A2, B2, A3, B3, φ, wattPhi_zero, Real.cos_zero,
    Real.sin_zero] at e1 e2 e3
  have h1 : d1 0 = 1 := (by linarith); have h2 : d2 0 = -2 := (by rw [h1] at e2; linarith)
  have h3 : d3 0 = 6 := (by rw [h1, h2] at e3; linarith)
  exact ⟨h1, by simpa [iteratedDeriv_succ', d1] using h2,
    by simpa [iteratedDeriv_succ', d2, d1] using h3⟩

private noncomputable def cuspP1 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]
private noncomputable def cuspP2 (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[3 - Real.cos φ, 1 + Real.sin φ]
private noncomputable def cuspQ (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (cuspP1 θ + cuspP2 (wattPhi θ))
private noncomputable def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-v 1, v 0]
private noncomputable def cuspR (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  cuspQ θ + rot90 ((1 / 2 : ℝ) • (cuspP2 (wattPhi θ) - cuspP1 θ))
private noncomputable def reflectX3 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[6 - v 0, v 1]

private noncomputable def cuspFrameAt (θ₁ θ₂ : ℝ) : Fin 11 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0] | 1 => !₂[3, 1] | 2 => !₂[6, 0]
  | 3 => cuspP1 θ₁ | 4 => cuspP2 (wattPhi θ₁) | 5 => cuspQ θ₁ | 6 => cuspR θ₁
  | 7 => reflectX3 (cuspP1 θ₂) | 8 => reflectX3 (cuspP2 (wattPhi θ₂))
  | 9 => reflectX3 (cuspQ θ₂) | 10 => reflectX3 (cuspR θ₂)

private lemma contDiff_cuspP1 : ContDiff ℝ ∞ cuspP1 :=
  contDiff_euclid2 fun i ↦ by fin_cases i <;> [exact contDiff_id.cos; exact contDiff_id.sin]
private lemma contDiff_cuspP2 : ContDiff ℝ ∞ cuspP2 := contDiff_euclid2 fun i ↦ by
  fin_cases i <;> [exact contDiff_const.sub contDiff_id.cos;
    exact contDiff_const.add contDiff_id.sin]
private lemma contDiff_cuspQ : ContDiff ℝ ∞ cuspQ := (contDiff_const (c := (1 / 2 : ℝ))).smul
  (contDiff_cuspP1.add (contDiff_cuspP2.comp contDiff_wattPhi))
private lemma contDiff_rot90 : ContDiff ℝ ∞ rot90 := contDiff_euclid2 fun i ↦ by
  fin_cases i <;> [exact (contDiff_euclid2_coord contDiff_id 1).neg;
    exact contDiff_euclid2_coord contDiff_id 0]
private lemma contDiff_cuspR : ContDiff ℝ ∞ cuspR :=
  contDiff_cuspQ.add (contDiff_rot90.comp ((contDiff_const (c := (1 / 2 : ℝ))).smul
    ((contDiff_cuspP2.comp contDiff_wattPhi).sub contDiff_cuspP1)))
private lemma contDiff_reflectX3 : ContDiff ℝ ∞ reflectX3 := contDiff_euclid2 fun i ↦ by
  fin_cases i <;> [exact contDiff_const.sub (contDiff_euclid2_coord contDiff_id 0);
    exact contDiff_euclid2_coord contDiff_id 1]

private lemma wattPhi_taylor3 :
    (fun θ : ℝ ↦ wattPhi θ - (θ - θ ^ 2 + θ ^ 3)) =o[𝓝 0] fun θ ↦ θ ^ 3 := by
  obtain ⟨hd1, hd2, hd3⟩ := wattPhi_derivs
  refine (taylor_isLittleO_univ (f := wattPhi) (x₀ := 0) (n := 3)
    (contDiff_wattPhi.of_le (by simp))).congr' (Eventually.of_forall fun θ ↦ ?_)
    (Eventually.of_forall fun θ ↦ by ring)
  dsimp only; rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sub_zero,
    iteratedDerivWithin_univ, smul_eq_mul, iteratedDeriv_zero, iteratedDeriv_one, wattPhi_zero,
    hd1, hd2, hd3]; norm_num [Nat.factorial]; ring

private lemma wattPhi_isBigO : wattPhi =O[𝓝 0] fun θ ↦ θ :=
  ((wattPhi_taylor3.isBigO.trans (isBigO_id_of_cont (fun θ : ℝ ↦ θ ^ 3)
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2) fun _ ↦ by ring)).add
    (isBigO_id_of_cont (fun θ : ℝ ↦ θ - θ ^ 2 + θ ^ 3)
      (by fun_prop : Continuous fun x : ℝ ↦ 1 - x + x ^ 2) fun _ ↦ by ring)).congr'
    (Eventually.of_forall fun θ ↦ by ring) EventuallyEq.rfl

private lemma cuspQ0_taylor3 : (fun θ ↦ cuspQ θ 0 - (3 / 2 - θ ^ 3 / 2)) =o[𝓝 0] fun θ ↦ θ ^ 3 := by
  have hcos_φ : (fun θ ↦ Real.cos (wattPhi θ) - (1 - θ ^ 2 / 2 + θ ^ 3)) =o[𝓝 0] fun θ ↦ θ ^ 3 := by
    have h1 := ((cos_taylor3_isLittleO.comp_tendsto wattPhi_tendsto).trans_isBigO
      (by simpa only [Function.comp_def] using wattPhi_isBigO.pow 3)).congr'
      (Eventually.of_forall fun _ ↦ rfl) EventuallyEq.rfl
    have hsum_O : (fun θ ↦ wattPhi θ + (θ - θ ^ 2 + θ ^ 3)) =O[𝓝 0] fun θ ↦ θ :=
      wattPhi_isBigO.add (isBigO_id_of_cont (fun θ : ℝ ↦ θ - θ ^ 2 + θ ^ 3)
        (by fun_prop : Continuous fun x : ℝ ↦ 1 - x + x ^ 2) fun _ ↦ by ring)
    have hsq : (fun θ ↦ wattPhi θ ^ 2 - (θ - θ ^ 2 + θ ^ 3) ^ 2) =o[𝓝 0] fun θ ↦ θ ^ 3 :=
      ((wattPhi_taylor3.mul_isBigO hsum_O).trans (pow_succ_isLittleO_pow 3)).congr'
        (Eventually.of_forall fun θ ↦ by ring) (Eventually.of_forall fun θ ↦ by ring)
    have hrem := isLittleO_pow_of_cont (fun θ : ℝ ↦ -(3 * θ ^ 4 - 2 * θ ^ 5 + θ ^ 6) / 2)
      (by fun_prop : Continuous fun θ : ℝ ↦ -(3 * θ - 2 * θ ^ 2 + θ ^ 3) / 2)
      (by norm_num) 3 fun _ ↦ by ring
    exact ((h1.add (hsq.const_mul_left (-1 / 2))).add hrem).congr'
      (Eventually.of_forall fun θ ↦ by dsimp only [Function.comp_def]; ring) EventuallyEq.rfl
  refine ((cos_taylor3_isLittleO.sub hcos_φ).const_mul_left (1 / 2)).congr'
    (Eventually.of_forall fun θ ↦ by dsimp only; simp [cuspQ, cuspP1, cuspP2]; ring)
    (Eventually.of_forall fun θ ↦ by ring)

private lemma cuspQ1_err_isLittleO {u : ℝ → ℝ} (hu : ContinuousAt u 0) :
    (fun t ↦ cuspQ (-t ^ 2 + u t * t ^ 3) 1 - (1 / 2 + (-t ^ 2 + u t * t ^ 3))) =o[𝓝 0]
      fun t ↦ t ^ 3 := by
  have hq1_O : (fun x ↦ cuspQ x 1 - (1 / 2 + x)) =O[𝓝 0] fun x ↦ x ^ 2 := by
    have hsin_x : (fun x : ℝ ↦ Real.sin x - x) =O[𝓝 0] fun x ↦ x ^ 2 :=
      ((sin_taylor3_isLittleO.isBigO.trans (isBigO_pow_of_cont (fun x : ℝ ↦ x ^ 3)
        (by fun_prop : Continuous fun x : ℝ ↦ x) 2 fun _ ↦ by ring)).add
        (isBigO_pow_of_cont (fun x : ℝ ↦ -x ^ 3 / 6)
          (by fun_prop : Continuous fun x : ℝ ↦ -x / 6) 2 fun _ ↦ by ring)).congr'
        (Eventually.of_forall fun x ↦ by ring) EventuallyEq.rfl
    have hφ_O2 : (fun x ↦ wattPhi x - x) =O[𝓝 0] fun x ↦ x ^ 2 :=
      ((wattPhi_taylor3.isBigO.trans (pow_succ_isLittleO_pow 2).isBigO).add
        (isBigO_pow_of_cont (fun x : ℝ ↦ -x ^ 2 + x ^ 3)
          (by fun_prop : Continuous fun x : ℝ ↦ -1 + x) 2 fun _ ↦ by ring)).congr'
        (Eventually.of_forall fun x ↦ by ring) EventuallyEq.rfl
    have hsin_φ : (fun x ↦ Real.sin (wattPhi x) - x) =O[𝓝 0] fun x ↦ x ^ 2 :=
      (((hsin_x.comp_tendsto wattPhi_tendsto).trans
        (by simpa only [Function.comp_def] using wattPhi_isBigO.pow 2)).add hφ_O2).congr'
        (Eventually.of_forall fun x ↦ by dsimp only [Function.comp_def]; ring) EventuallyEq.rfl
    refine ((hsin_x.add hsin_φ).const_mul_left (1 / 2)).congr'
      (Eventually.of_forall fun x ↦ by dsimp only; simp [cuspQ, cuspP1, cuspP2]; ring)
      (Eventually.of_forall fun x ↦ by ring)
  let θ : ℝ → ℝ := fun t ↦ -t ^ 2 + u t * t ^ 3
  have hθ_tend : Tendsto θ (𝓝 0) (𝓝 0) := by
    simpa [θ] using (by fun_prop : ContinuousAt θ 0).tendsto
  have hθ_O : θ =O[𝓝 0] fun t ↦ t ^ 2 := by
    have ht' : Tendsto (fun t ↦ |u t * t|) (𝓝 0) (𝓝 0) :=
      (by simpa using (by fun_prop : ContinuousAt (fun t ↦ |u t * t|) 0).tendsto)
    refine IsBigO.of_bound 2 ((ht'.eventually (Iic_mem_nhds zero_lt_one)).mono fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show θ t = (-1 + u t * t) * t ^ 2 by dsimp [θ]; ring,
      abs_mul]
    rcases abs_le.mp ht with ⟨h1, h2⟩
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  exact (((hq1_O.comp_tendsto hθ_tend).trans (by
    simpa only [← pow_mul, Function.comp_def] using hθ_O.pow 2)).trans_isLittleO
    (pow_succ_isLittleO_pow 3)).congr' (Eventually.of_forall fun _ ↦ rfl) EventuallyEq.rfl

private noncomputable def cuspH (p : ℝ × ℝ) : ℝ :=
  ‖reflectX3 (cuspQ (-p.1 ^ 2 + p.2 * p.1 ^ 3)) - cuspQ (-p.1 ^ 2)‖ ^ 2 - 9

private lemma contDiff_cuspH : ContDiff ℝ ∞ cuspH :=
  (ContDiff.norm_sq ℝ ((contDiff_reflectX3.comp (contDiff_cuspQ.comp (by fun_prop))).sub
    (contDiff_cuspQ.comp (by fun_prop)))).sub contDiff_const

private lemma cuspH_isLittleO (u : ℝ) :
    (fun t : ℝ ↦ cuspH (t, u) - (u ^ 2 - 6) * t ^ 6) =o[𝓝 0] fun t ↦ t ^ 6 := by
  let θ₁ : ℝ → ℝ := fun t ↦ -t ^ 2; let θ₂ : ℝ → ℝ := fun t ↦ -t ^ 2 + u * t ^ 3
  have hθ₁_O : θ₁ =O[𝓝 0] fun t ↦ t ^ 2 :=
    IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by simp [θ₁])
  have hθ₂_O : θ₂ =O[𝓝 0] fun t ↦ t ^ 2 := isBigO_pow_of_cont θ₂
    (by fun_prop : Continuous fun t : ℝ ↦ -1 + u * t) 2 fun t ↦ by dsimp only [θ₂]; ring
  have hq0_1 : (fun t ↦ cuspQ (θ₁ t) 0 - (3 / 2 + t ^ 6 / 2)) =o[𝓝 0] fun t ↦ t ^ 6 :=
    ((cuspQ0_taylor3.comp_tendsto (by simpa [θ₁] using ((by fun_prop : Continuous θ₁).continuousAt
      (x := 0)).tendsto)).trans_isBigO (by
        simpa only [← pow_mul, Function.comp_def] using hθ₁_O.pow 3)).congr'
      (Eventually.of_forall fun t ↦ by dsimp only [Function.comp_def, θ₁]; ring) EventuallyEq.rfl
  have hq0_2 : (fun t ↦ cuspQ (θ₂ t) 0 - (3 / 2 + t ^ 6 / 2)) =o[𝓝 0] fun t ↦ t ^ 6 := by
    have hrem := isLittleO_pow_of_cont
      (fun t : ℝ ↦ -(3 * u * t ^ 7 - 3 * u ^ 2 * t ^ 8 + u ^ 3 * t ^ 9) / 2)
      (by fun_prop : Continuous fun t : ℝ ↦ -(3 * u * t - 3 * u ^ 2 * t ^ 2 + u ^ 3 * t ^ 3) / 2)
      (by norm_num) 6 fun _ ↦ by ring
    exact (((cuspQ0_taylor3.comp_tendsto (by simpa [θ₂] using
      ((by fun_prop : Continuous θ₂).continuousAt (x := 0)).tendsto)).trans_isBigO (by
        simpa only [← pow_mul, Function.comp_def] using hθ₂_O.pow 3)).add hrem).congr'
      (Eventually.of_forall fun t ↦ by dsimp only [Function.comp_def, θ₂]; ring) EventuallyEq.rfl
  have hdx_o : (fun t ↦ (6 - cuspQ (θ₂ t) 0) - cuspQ (θ₁ t) 0 - (3 - t ^ 6)) =o[𝓝 0]
      fun t ↦ t ^ 6 :=
    (hq0_2.neg_left.sub hq0_1).congr' (Eventually.of_forall fun t ↦ by ring) EventuallyEq.rfl
  have hdx_O : (fun t ↦ (6 - cuspQ (θ₂ t) 0) - cuspQ (θ₁ t) 0 + (3 - t ^ 6)) =O[𝓝 0]
      fun _ : ℝ ↦ (1 : ℝ) := by
    have hcont : Continuous fun t : ℝ ↦ (6 - cuspQ (θ₂ t) 0) - cuspQ (θ₁ t) 0 + (3 - t ^ 6) :=
      ((continuous_const.sub ((contDiff_euclid2_coord contDiff_cuspQ 0).continuous.comp
        (by fun_prop))).sub ((contDiff_euclid2_coord contDiff_cuspQ 0).continuous.comp
        (by fun_prop))).add (by fun_prop)
    exact isBigO_norm_left.mp ((hcont.continuousAt (x := 0)).norm.isBigO_one ℝ)
  have hdx2 : (fun t ↦ ((6 - cuspQ (θ₂ t) 0) - cuspQ (θ₁ t) 0) ^ 2 - (9 - 6 * t ^ 6)) =o[𝓝 0]
      fun t ↦ t ^ 6 :=
    (((by simpa only [mul_one] using hdx_o.mul_isBigO hdx_O :
      (fun t ↦ ((6 - cuspQ (θ₂ t) 0) - cuspQ (θ₁ t) 0 - (3 - t ^ 6)) *
        ((6 - cuspQ (θ₂ t) 0) - cuspQ (θ₁ t) 0 + (3 - t ^ 6))) =o[𝓝 0] fun t ↦ t ^ 6)).add
      (isLittleO_pow_of_cont (fun t : ℝ ↦ t ^ 12) (continuous_pow 6) (by norm_num) 6
        fun _ ↦ by ring)).congr' (Eventually.of_forall fun t ↦ by ring) EventuallyEq.rfl
  have hdy_o : (fun t ↦ cuspQ (θ₂ t) 1 - cuspQ (θ₁ t) 1 - u * t ^ 3) =o[𝓝 0] fun t ↦ t ^ 3 :=
    ((cuspQ1_err_isLittleO (u := fun _ ↦ u) continuousAt_const).sub
      (cuspQ1_err_isLittleO (u := fun _ ↦ 0) continuousAt_const)).congr'
      (Eventually.of_forall fun t ↦ by simp only [zero_mul, add_zero, θ₁, θ₂]; ring)
      EventuallyEq.rfl
  have hdy_O : (fun t ↦ cuspQ (θ₂ t) 1 - cuspQ (θ₁ t) 1 + u * t ^ 3) =O[𝓝 0] fun t ↦ t ^ 3 :=
    (hdy_o.isBigO.add ((isBigO_refl (fun t : ℝ ↦ t ^ 3) (𝓝 0)).const_mul_left (2 * u))).congr'
      (Eventually.of_forall fun t ↦ by ring) EventuallyEq.rfl
  have hdy2 : (fun t ↦ (cuspQ (θ₂ t) 1 - cuspQ (θ₁ t) 1) ^ 2 - u ^ 2 * t ^ 6) =o[𝓝 0]
      fun t ↦ t ^ 6 :=
    (by simpa [← pow_add] using hdy_o.mul_isBigO hdy_O :
      (fun t ↦ (cuspQ (θ₂ t) 1 - cuspQ (θ₁ t) 1 - u * t ^ 3) *
        (cuspQ (θ₂ t) 1 - cuspQ (θ₁ t) 1 + u * t ^ 3)) =o[𝓝 0] fun t ↦ t ^ 6).congr'
      (Eventually.of_forall fun t ↦ by ring) EventuallyEq.rfl
  refine (hdx2.add hdy2).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  dsimp only; simp only [cuspH, θ₁, θ₂, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs, reflectX3, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

private noncomputable def hadamardStep (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ g (s * p.1, p.2) (1, 0)

private lemma contDiff_hadamardStep {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (hadamardStep g) :=
  ((hg.fderiv_right (m := ∞) (by simp)).comp ((contDiff_snd.mul
    (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst))).clm_apply
    contDiff_const |>.parametric_intervalIntegral (n := (⊤ : ℕ∞))

private lemma hadamardStep_mul {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ u, g (0, u) = 0) (t u : ℝ) : g (t, u) = t * hadamardStep g (t, u) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ g (τ * t, u)) (t * fderiv ℝ g (s * t, u) (1, 0)) s := fun s _ ↦
    (((hg.differentiable (by simp) (s * t, u)).hasFDerivAt.comp s
      (((hasDerivAt_id' s).mul_const t).hasFDerivAt.prodMk
        (hasDerivAt_const s u).hasFDerivAt)).hasDerivAt).congr_deriv (by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul, one_mul]
      rw [show (t, (0 : ℝ)) = t • (1, 0) by ext <;> simp [smul_eq_mul], map_smul, smul_eq_mul])
  have hcont : Continuous fun s : ℝ ↦ t * fderiv ℝ g (s * t, u) (1, 0) := continuous_const.mul
    (((hg.continuous_fderiv (by simp)).comp
      ((continuous_id.mul continuous_const).prodMk continuous_const)).clm_apply continuous_const)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [one_mul, zero_mul, hg0 u, sub_zero, intervalIntegral.integral_const_mul] at hint
  exact hint.symm

private lemma iteratedDeriv_hadamardStep {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ u, g (0, u) = 0) (u : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * iteratedDeriv k (fun t ↦ hadamardStep g (t, u)) 0 =
      iteratedDeriv (k + 1) (fun t ↦ g (t, u)) 0 := by
  let q : ℝ → ℝ := fun t ↦ hadamardStep g (t, u); let p : ℝ → ℝ := fun t ↦ g (t, u)
  have hq_cd : ContDiff ℝ ∞ q := (contDiff_hadamardStep hg).comp (contDiff_id.prodMk contDiff_const)
  have hp_cd : ContDiff ℝ ∞ p := hg.comp (contDiff_id.prodMk contDiff_const)
  let c : ℕ → ℝ := fun j ↦ (Nat.factorial j : ℝ)⁻¹ * iteratedDeriv j q 0
  let d : ℕ → ℝ := fun m ↦ if m = 0 then 0 else c (m - 1)
  have hq_o : (fun t ↦ q t - ∑ j ∈ Finset.range (k + 1), c j * t ^ j) =o[𝓝 0] fun t ↦ t ^ k := by
    refine (taylor_isLittleO_univ (f := q) (x₀ := 0) (n := k) (hq_cd.of_le (by simp))).congr'
      (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ by ring)
    dsimp only; rw [taylor_within_apply]
    refine congrArg (q t - ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [sub_zero, iteratedDerivWithin_univ, smul_eq_mul, c]; ring
  have hp_o : (fun t ↦ p t - ∑ m ∈ Finset.range (k + 2), d m * t ^ m) =o[𝓝 0]
      fun t ↦ t ^ (k + 1) := by
    refine ((isBigO_refl (fun t : ℝ ↦ t) (𝓝 0)).mul_isLittleO hq_o).congr'
      (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ by ring)
    dsimp only [q, p]; rw [mul_sub, ← hadamardStep_mul hg hg0 t u, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [d, ↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    exact congrArg (g (t, u) - ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
  change ((k + 1 : ℕ) : ℝ) * iteratedDeriv k q 0 = iteratedDeriv (k + 1) p 0
  rw [iteratedDeriv_eq_of_isLittleO hp_cd (n := k + 1) hp_o (k + 1) le_rfl]
  simp only [d, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, c,
    Nat.factorial_succ, Nat.cast_mul]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private lemma hadamard_iter_of_isLittleO {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (N : ℕ)
    (A : ℝ → ℝ) (hfo : ∀ u, (fun t : ℝ ↦ f (t, u) - A u * t ^ N) =o[𝓝 0] fun t ↦ t ^ N) :
    ContDiff ℝ ∞ (hadamardStep^[N] f) ∧
    (∀ t u, f (t, u) = t ^ N * (hadamardStep^[N] f) (t, u)) ∧
    (∀ u, (hadamardStep^[N] f) (0, u) = A u) := by
  have hbase : ∀ u, ∀ k ≤ N, iteratedDeriv k (fun t ↦ f (t, u)) 0 =
      if k = N then (Nat.factorial N : ℝ) * A u else 0 := fun u k hk ↦ by
    let c : ℕ → ℝ := fun j ↦ if j = N then A u else 0
    have hc : (fun t ↦ f (t, u) - ∑ j ∈ Finset.range (N + 1), c j * t ^ j) =o[𝓝 0]
        fun t ↦ t ^ N := (hfo u).congr' (Eventually.of_forall fun t ↦ by
      dsimp only; rw [Finset.sum_eq_single N (fun j _ hj ↦ by simp [c, hj])
        (fun h ↦ by simp at h)]; simp [c]) EventuallyEq.rfl
    have hcomp : (fun t ↦ f (t, u)) = f ∘ fun x ↦ (id x, u) := rfl
    rw [hcomp, iteratedDeriv_eq_of_isLittleO (hf.comp (contDiff_id.prodMk contDiff_const)) hc k hk]
    split_ifs with h <;> simp [c, h]
  suffices h : ∀ m ≤ N, ContDiff ℝ ∞ (hadamardStep^[m] f) ∧
      (∀ t u, f (t, u) = t ^ m * (hadamardStep^[m] f) (t, u)) ∧
      (∀ u k, k ≤ N - m → iteratedDeriv k (fun t ↦ (hadamardStep^[m] f) (t, u)) 0 =
        if k = N - m then (Nat.factorial (N - m) : ℝ) * A u else 0) by
    obtain ⟨hcd, hmul, hval⟩ := h N le_rfl
    exact ⟨hcd, hmul, fun u ↦ by simpa using hval u 0 (Nat.zero_le _)⟩
  intro m hm; induction m with
  | zero => exact ⟨hf, fun t u ↦ by simp, fun u k hk ↦ by simpa using hbase u k hk⟩
  | succ m ih =>
    obtain ⟨hcd_m, hmul_m, hval_m⟩ := ih (Nat.le_of_succ_le hm)
    have h0_m : ∀ u, (hadamardStep^[m] f) (0, u) = 0 := fun u ↦ by
      simpa [show (0 : ℕ) ≠ N - m by omega] using hval_m u 0 (Nat.zero_le _)
    refine ⟨by rw [Function.iterate_succ_apply']; exact contDiff_hadamardStep hcd_m,
      fun t u ↦ by rw [Function.iterate_succ_apply', hmul_m t u, hadamardStep_mul hcd_m h0_m t u,
        pow_succ]; ring, fun u k hk ↦ ?_⟩
    rw [Function.iterate_succ_apply']
    have hit := iteratedDeriv_hadamardStep hcd_m h0_m u k
    rw [hval_m u (k + 1) (by omega)] at hit
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    by_cases hkm : k = N - (m + 1)
    · have hkN : k + 1 = N - m := by omega
      simp only [hkN, ↓reduceIte] at hit; simp only [hkm, ↓reduceIte]
      rw [← hkN, Nat.factorial_succ, Nat.cast_mul, mul_assoc] at hit
      rw [← hkm]; exact mul_left_cancel₀ hk1 hit
    · simp only [show k + 1 ≠ N - m by omega, ↓reduceIte] at hit; simp only [hkm, ↓reduceIte]
      exact (mul_eq_zero.mp hit).resolve_left hk1

private noncomputable def cuspF : ℝ × ℝ → ℝ := hadamardStep^[6] cuspH
private lemma cuspF_props : ContDiff ℝ ∞ cuspF ∧ (∀ t u, cuspH (t, u) = t ^ 6 * cuspF (t, u)) ∧
    (∀ u, cuspF (0, u) = u ^ 2 - 6) :=
  hadamard_iter_of_isLittleO contDiff_cuspH 6 (fun u ↦ u ^ 2 - 6) cuspH_isLittleO

private noncomputable def cuspModeFn (u₀ : ℝ) (hu0 : u₀ ^ 2 = 6) :
    { u : ℝ → ℝ // ContDiff ℝ ∞ u ∧ u 0 = u₀ ∧
      ∃ δ > 0, ∀ t ∈ Metric.ball (0 : ℝ) δ, cuspF (t, u t) = 0 } := by
  obtain ⟨hF_cd, -, hF0⟩ := cuspF_props
  have h0 : cuspF (0, u₀) = 0 := by rw [hF0, hu0, sub_self]
  have hfd : fderiv ℝ cuspF (0, u₀) (0, 1) ≠ 0 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ cuspF (0, y)) (2 * u₀) u₀ := by
      rw [show (fun y : ℝ ↦ cuspF (0, y)) = fun y ↦ y ^ 2 - 6 from funext hF0]
      convert (hasDerivAt_pow 2 u₀).sub_const 6 using 1; simp
    have h2 : HasDerivAt (fun y : ℝ ↦ cuspF (0, y)) (fderiv ℝ cuspF (0, u₀) (0, 1)) u₀ :=
      (hF_cd.differentiable (by simp) (0, u₀)).hasFDerivAt.comp_hasDerivAt u₀
        ((hasDerivAt_const u₀ (0 : ℝ)).prodMk (hasDerivAt_id u₀))
    rw [h2.unique h1]; intro hzero; have hu0' : u₀ = 0 := (by linarith)
    rw [hu0'] at hu0; norm_num at hu0
  exact Classical.indefiniteDescription _ (exists_smooth_implicit_curve hF_cd h0 hfd)

private noncomputable def uMode1 : ℝ → ℝ := (cuspModeFn (Real.sqrt 6) (by norm_num)).1
private noncomputable def uMode2 : ℝ → ℝ := (cuspModeFn (-Real.sqrt 6) (by norm_num)).1

/-- Smooth exact finite flex path Mode 1 (`u₀ = √6`, upward tilt `b̄ > b`) of the connected
Watt's cusp mechanism. -/
noncomputable def cuspPathMode1 (t : ℝ) : Fin 11 → EuclideanSpace ℝ (Fin 2) :=
  cuspFrameAt (-t ^ 2) (-t ^ 2 + uMode1 t * t ^ 3)

/-- Smooth exact finite flex path Mode 2 (`u₀ = -√6`, downward tilt `b̄ < b`) of the connected
Watt's cusp mechanism. -/
noncomputable def cuspPathMode2 (t : ℝ) : Fin 11 → EuclideanSpace ℝ (Fin 2) :=
  cuspFrameAt (-t ^ 2) (-t ^ 2 + uMode2 t * t ^ 3)

end CuspSmoothConstruction

section CuspBranchProperties

private lemma reflectX3_dist_sq (a b : EuclideanSpace ℝ (Fin 2)) :
    ‖reflectX3 a - reflectX3 b‖ ^ 2 = ‖a - b‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs,
    sq_abs, reflectX3, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma ortho_basis_norm_sq {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ ^ 2 = 1 / 2) (hw : ‖w‖ ^ 2 = 1 / 2) (hvw : ⟪v, w⟫_ℝ = 0) (a b : ℝ) :
    ‖a • v + b • w‖ ^ 2 = (a ^ 2 + b ^ 2) / 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, hv, hw, real_inner_smul_left, real_inner_smul_right, hvw]; ring

private lemma cuspFrameAt_coupler_dist_sq {θ : ℝ} (hw : wattLinkFn (θ, wattPhi θ) = 0) :
    let pts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![cuspP1 θ, cuspP2 (wattPhi θ), cuspQ θ, cuspR θ]
    let pts0 : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[1, 0], !₂[2, 1], !₂[3 / 2, 1 / 2], !₂[1, 1]]
    ∀ i j : Fin 4, ‖pts i - pts j‖ ^ 2 = ‖pts0 i - pts0 j‖ ^ 2 := by
  intro pts pts0 i j
  have h12 : ‖cuspP2 (wattPhi θ) - cuspP1 θ‖ ^ 2 = 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs,
      sq_abs, cuspP1, cuspP2, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [show (3 - Real.cos (wattPhi θ) - Real.cos θ) ^ 2 +
      (1 + Real.sin (wattPhi θ) - Real.sin θ) ^ 2 - 2 = 0 from hw]
  let v : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (cuspP2 (wattPhi θ) - cuspP1 θ)
  let w : EuclideanSpace ℝ (Fin 2) := rot90 v
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
  let w₀ : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, 1 / 2]
  have hv : ‖v‖ ^ 2 = 1 / 2 := (by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h12]; norm_num)
  have hw_sq : ‖w‖ ^ 2 = 1 / 2 := by
    rw [← hv, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]; simp [w, rot90]; ring
  have hvw : ⟪v, w⟫_ℝ = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, w, rot90]; ring
  have hv₀ : ‖v₀‖ ^ 2 = 1 / 2 := by
    simp [v₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hw₀ : ‖w₀‖ ^ 2 = 1 / 2 := by
    simp [w₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hvw₀ : ⟪v₀, w₀⟫_ℝ = 0 := by
    simp [v₀, w₀, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  let ca : Fin 4 → ℝ := ![-1, 1, 0, 0]; let cb : Fin 4 → ℝ := ![0, 0, 0, 1]
  have hrep : ∀ k : Fin 4, pts k = cuspQ θ + ca k • v + cb k • w := fun k ↦ by
    fin_cases k <;> ext m <;> fin_cases m <;> simp [pts, ca, cb, cuspQ, cuspR, v, w, rot90] <;> ring
  have hrep₀ : ∀ k : Fin 4, pts0 k = !₂[3 / 2, 1 / 2] + ca k • v₀ + cb k • w₀ := fun k ↦ by
    fin_cases k <;> ext m <;> fin_cases m <;> simp [pts0, ca, cb, v₀, w₀] <;> norm_num
  rw [show pts i - pts j = (ca i - ca j) • v + (cb i - cb j) • w by
      rw [hrep i, hrep j]; simp only [sub_smul]; abel,
    show pts0 i - pts0 j = (ca i - ca j) • v₀ + (cb i - cb j) • w₀ by
      rw [hrep₀ i, hrep₀ j]; simp only [sub_smul]; abel,
    ortho_basis_norm_sq hv hw_sq hvw, ortho_basis_norm_sq hv₀ hw₀ hvw₀]

private lemma cuspBranch_spec (u₀ : ℝ) (hu0 : u₀ ^ 2 = 6) :
    let u := (cuspModeFn u₀ hu0).1
    let X : ℝ → Fin 11 → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ cuspFrameAt (-t ^ 2) (-t ^ 2 + u t * t ^ 3)
    ContDiff ℝ ∞ X ∧
    (∀ k : Fin 11, X 0 k =
      (![!₂[0, 0], !₂[3, 1], !₂[6, 0], !₂[1, 0], !₂[2, 1], !₂[3 / 2, 1 / 2], !₂[1, 1],
        !₂[5, 0], !₂[4, 1], !₂[9 / 2, 1 / 2], !₂[5, 1]] : Fin 11 → EuclideanSpace ℝ (Fin 2)) k) ∧
    (∀ v ∈ ({0, 1, 2} : Set (Fin 11)), ∀ t : ℝ, X t v = X 0 v) ∧
    (∀ᶠ t in 𝓝[>] 0, X t ≠ X 0) ∧
    HasFiniteOrderAt X 2 ∧
    (∀ᶠ t in 𝓝[>] 0,
      ‖X t 0 - X t 3‖ ^ 2 = 1 ∧ ‖X t 1 - X t 4‖ ^ 2 = 1 ∧
      ‖X t 1 - X t 8‖ ^ 2 = 1 ∧ ‖X t 2 - X t 7‖ ^ 2 = 1 ∧
      ‖X t 5 - X t 9‖ ^ 2 = 9 ∧
      (∀ v ∈ ({3, 4, 5, 6} : Finset (Fin 11)), ∀ w ∈ ({3, 4, 5, 6} : Finset (Fin 11)),
        ‖X t v - X t w‖ ^ 2 = ‖X 0 v - X 0 w‖ ^ 2) ∧
      (∀ v ∈ ({7, 8, 9, 10} : Finset (Fin 11)), ∀ w ∈ ({7, 8, 9, 10} : Finset (Fin 11)),
        ‖X t v - X t w‖ ^ 2 = ‖X 0 v - X 0 w‖ ^ 2)) ∧
    iteratedDeriv 2 X 0 5 1 = -2 ∧
    iteratedDeriv 3 X 0 9 1 - iteratedDeriv 3 X 0 5 1 = 6 * u₀ := by
  intro u X
  have hu_cd := (cuspModeFn u₀ hu0).2.1; have hu_0 := (cuspModeFn u₀ hu0).2.2.1
  have hθ1 : ContDiff ℝ ∞ fun t : ℝ ↦ -t ^ 2 := by fun_prop
  have hθ2 : ContDiff ℝ ∞ fun t : ℝ ↦ -t ^ 2 + u t * t ^ 3 :=
    hθ1.add (hu_cd.mul (contDiff_id.pow 3))
  have hX_cd : ContDiff ℝ ∞ X := by
    rw [contDiff_pi]; intro v
    fin_cases v <;> [exact contDiff_const; exact contDiff_const; exact contDiff_const;
      exact contDiff_cuspP1.comp hθ1; exact (contDiff_cuspP2.comp contDiff_wattPhi).comp hθ1;
      exact contDiff_cuspQ.comp hθ1; exact contDiff_cuspR.comp hθ1;
      exact contDiff_reflectX3.comp (contDiff_cuspP1.comp hθ2);
      exact contDiff_reflectX3.comp ((contDiff_cuspP2.comp contDiff_wattPhi).comp hθ2);
      exact contDiff_reflectX3.comp (contDiff_cuspQ.comp hθ2);
      exact contDiff_reflectX3.comp (contDiff_cuspR.comp hθ2)]
  have hX_0 : ∀ k : Fin 11, X 0 k =
      (![!₂[0, 0], !₂[3, 1], !₂[6, 0], !₂[1, 0], !₂[2, 1], !₂[3 / 2, 1 / 2], !₂[1, 1],
        !₂[5, 0], !₂[4, 1], !₂[9 / 2, 1 / 2], !₂[5, 1]] :
        Fin 11 → EuclideanSpace ℝ (Fin 2)) k := by
    intro k; ext i; fin_cases k <;> fin_cases i <;>
      simp [X, cuspFrameAt, cuspP1, cuspP2, cuspQ, cuspR, rot90, reflectX3, wattPhi_zero] <;>
      norm_num
  have hX_P : ∀ v ∈ ({0, 1, 2} : Set (Fin 11)), ∀ t : ℝ, X t v = X 0 v := fun v hv t ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> simp [X, cuspFrameAt]
  have hd1 : iteratedDeriv 1 X 0 = 0 := by
    ext v i; rw [iteratedDeriv_pi_apply hX_cd 1 0 v,
      iteratedDeriv_euclid2_coord (contDiff_pi.mp hX_cd v) 1 0 i, iteratedDeriv_one]
    have hθ1_0 : HasDerivAt (fun t : ℝ ↦ -t ^ 2) 0 0 :=
      (by convert (hasDerivAt_pow 2 (0 : ℝ)).neg using 1; norm_num)
    have hθ2_0 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 + u t * t ^ 3) 0 0 := by
      have ht3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 0 :=
        (by convert hasDerivAt_pow 3 (0 : ℝ) using 1; norm_num)
      convert hθ1_0.add ((hu_cd.differentiable (by simp) 0).hasDerivAt.mul ht3) using 1; simp
    have hcomp0 {g : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
        (hg : ContDiff ℝ ∞ g) (hθ : HasDerivAt θ 0 0) : deriv (fun t ↦ g (θ t) i) 0 = 0 := by
      rw [show (fun t ↦ g (θ t) i) = (fun x ↦ g x i) ∘ θ from rfl]
      simpa using (((contDiff_euclid2_coord hg i).differentiable (by simp)
        (θ 0)).hasDerivAt.comp 0 hθ).deriv
    fin_cases v <;> [simp [X, cuspFrameAt]; simp [X, cuspFrameAt]; simp [X, cuspFrameAt];
      exact hcomp0 contDiff_cuspP1 hθ1_0;
      exact hcomp0 (contDiff_cuspP2.comp contDiff_wattPhi) hθ1_0;
      exact hcomp0 contDiff_cuspQ hθ1_0; exact hcomp0 contDiff_cuspR hθ1_0;
      exact hcomp0 (contDiff_reflectX3.comp contDiff_cuspP1) hθ2_0;
      exact hcomp0 (contDiff_reflectX3.comp (contDiff_cuspP2.comp contDiff_wattPhi)) hθ2_0;
      exact hcomp0 (contDiff_reflectX3.comp contDiff_cuspQ) hθ2_0;
      exact hcomp0 (contDiff_reflectX3.comp contDiff_cuspR) hθ2_0]
  have h51_o : (fun t : ℝ ↦ X t 5 1 - (1 / 2 - t ^ 2)) =o[𝓝 0] fun t ↦ t ^ 2 :=
    ((cuspQ1_err_isLittleO (u := fun _ ↦ 0) continuousAt_const).trans
      (pow_succ_isLittleO_pow 2)).congr'
      (Eventually.of_forall fun t ↦ by dsimp only; simp [X, cuspFrameAt]; ring) EventuallyEq.rfl
  have hd2_51 : iteratedDeriv 2 X 0 5 1 = -2 := by
    rw [iteratedDeriv_pi_apply hX_cd 2 0 5,
      iteratedDeriv_euclid2_coord (contDiff_pi.mp hX_cd 5) 2 0 1]
    let c : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 2 else if k = 2 then -1 else 0
    rw [iteratedDeriv_eq_of_isLittleO (contDiff_euclid2_coord (contDiff_pi.mp hX_cd 5) 1) (n := 2)
      (c := c) (h51_o.congr' (Eventually.of_forall fun t ↦ by
        dsimp only; simp [c, Finset.sum_range_succ]; ring) EventuallyEq.rfl) 2 le_rfl]; simp [c]
  have hd2_ne : iteratedDeriv 2 X 0 ≠ 0 := by intro h; rw [h] at hd2_51; simp at hd2_51
  have hX_ne : ∀ᶠ t in 𝓝[>] 0, X t ≠ X 0 := by
    filter_upwards [(h51_o.bound (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0)), self_mem_nhdsWithin] with t ht ht_pos heq
    have h51 : X t 5 1 = 1 / 2 := by
      have hx0 : X 0 5 1 = 1 / 2 := by simp [hX_0 5]
      simpa [hx0] using congrArg (fun f ↦ f 5 1) heq
    rw [h51, Real.norm_eq_abs, Real.norm_eq_abs] at ht
    have hsq : |t ^ 2| ≤ 1 / 2 * |t ^ 2| := by simpa [abs_neg] using ht
    linarith [abs_pos.mpr (pow_ne_zero 2 ht_pos.ne')]
  have hbars : ∀ᶠ t in 𝓝[>] 0,
      ‖X t 0 - X t 3‖ ^ 2 = 1 ∧ ‖X t 1 - X t 4‖ ^ 2 = 1 ∧
      ‖X t 1 - X t 8‖ ^ 2 = 1 ∧ ‖X t 2 - X t 7‖ ^ 2 = 1 ∧
      ‖X t 5 - X t 9‖ ^ 2 = 9 ∧
      (∀ v ∈ ({3, 4, 5, 6} : Finset (Fin 11)), ∀ w ∈ ({3, 4, 5, 6} : Finset (Fin 11)),
        ‖X t v - X t w‖ ^ 2 = ‖X 0 v - X 0 w‖ ^ 2) ∧
      (∀ v ∈ ({7, 8, 9, 10} : Finset (Fin 11)), ∀ w ∈ ({7, 8, 9, 10} : Finset (Fin 11)),
        ‖X t v - X t w‖ ^ 2 = ‖X 0 v - X 0 w‖ ^ 2) := by
    have ht1 : Tendsto (fun t : ℝ ↦ -t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦ -t ^ 2).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t : ℝ ↦ -t ^ 2 + u t * t ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa [hu_0] using ((by fun_prop :
        Continuous fun t : ℝ ↦ -t ^ 2 + u t * t ^ 3).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    obtain ⟨δ, hδ, hu_eq⟩ := (cuspModeFn u₀ hu0).2.2.2
    have hcrank1 (θ : ℝ) : ‖!₂[(0 : ℝ), 0] - cuspP1 θ‖ ^ 2 = 1 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, cuspP1, Real.cos_sq_add_sin_sq]
    have hcrank2 (φ : ℝ) : ‖!₂[(3 : ℝ), 1] - cuspP2 φ‖ ^ 2 = 1 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, cuspP2]
    let pts0 : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[2, 1], !₂[3 / 2, 1 / 2], !₂[1, 1]]
    have hmatchL (θ₁ θ₂ : ℝ) (v : Fin 11) (hv : v ∈ ({3, 4, 5, 6} : Finset (Fin 11))) : ∃ i : Fin 4,
        cuspFrameAt θ₁ θ₂ v = ![cuspP1 θ₁, cuspP2 (wattPhi θ₁), cuspQ θ₁, cuspR θ₁] i ∧
        X 0 v = pts0 i := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        [refine ⟨0, rfl, ?_⟩; refine ⟨1, rfl, ?_⟩; refine ⟨2, rfl, ?_⟩; refine ⟨3, rfl, ?_⟩] <;>
        ext k <;> fin_cases k <;> simp [pts0, hX_0]
    have hmatchR (θ₁ θ₂ : ℝ) (v : Fin 11) (hv : v ∈ ({7, 8, 9, 10} : Finset (Fin 11))) :
        ∃ i : Fin 4, cuspFrameAt θ₁ θ₂ v =
          reflectX3 (![cuspP1 θ₂, cuspP2 (wattPhi θ₂), cuspQ θ₂, cuspR θ₂] i) ∧
          X 0 v = reflectX3 (pts0 i) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        [refine ⟨0, rfl, ?_⟩; refine ⟨1, rfl, ?_⟩; refine ⟨2, rfl, ?_⟩; refine ⟨3, rfl, ?_⟩] <;>
        ext k <;> fin_cases k <;> simp [pts0, reflectX3, hX_0] <;> norm_num
    filter_upwards [ht1.eventually wattPhi_eq_nhds, ht2.eventually wattPhi_eq_nhds,
      (eventually_of_mem (Metric.ball_mem_nhds 0 hδ) hu_eq).filter_mono nhdsWithin_le_nhds]
      with t hw1 hw2 hFt
    have hbar : ‖reflectX3 (cuspQ (-t ^ 2 + u t * t ^ 3)) - cuspQ (-t ^ 2)‖ ^ 2 = 9 := by
      have hH : cuspH (t, u t) = 0 := by rw [cuspF_props.2.1 t (u t), hFt, mul_zero]
      dsimp only [cuspH] at hH; linarith
    have hc1 := cuspFrameAt_coupler_dist_sq hw1
    have hc2 := cuspFrameAt_coupler_dist_sq hw2
    refine ⟨hcrank1 _, hcrank2 _, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [X, cuspFrameAt]
      rw [show (!₂[(3 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) = reflectX3 !₂[3, 1] by
        ext i; fin_cases i <;> simp [reflectX3]; norm_num, reflectX3_dist_sq, hcrank2]
    · dsimp only [X, cuspFrameAt]
      rw [show (!₂[(6 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = reflectX3 !₂[0, 0] by
        ext i; fin_cases i <;> simp [reflectX3], reflectX3_dist_sq, hcrank1]
    · dsimp only [X, cuspFrameAt]; rwa [norm_sub_rev]
    · intro v hv w hw
      obtain ⟨i, hi1, hi2⟩ := hmatchL (-t ^ 2) (-t ^ 2 + u t * t ^ 3) v hv
      obtain ⟨j, hj1, hj2⟩ := hmatchL (-t ^ 2) (-t ^ 2 + u t * t ^ 3) w hw
      change ‖cuspFrameAt (-t ^ 2) (-t ^ 2 + u t * t ^ 3) v -
        cuspFrameAt (-t ^ 2) (-t ^ 2 + u t * t ^ 3) w‖ ^ 2 = ‖X 0 v - X 0 w‖ ^ 2
      rw [hi1, hj1, hi2, hj2, hc1 i j]
    · intro v hv w hw
      obtain ⟨i, hi1, hi2⟩ := hmatchR (-t ^ 2) (-t ^ 2 + u t * t ^ 3) v hv
      obtain ⟨j, hj1, hj2⟩ := hmatchR (-t ^ 2) (-t ^ 2 + u t * t ^ 3) w hw
      change ‖cuspFrameAt (-t ^ 2) (-t ^ 2 + u t * t ^ 3) v -
        cuspFrameAt (-t ^ 2) (-t ^ 2 + u t * t ^ 3) w‖ ^ 2 = ‖X 0 v - X 0 w‖ ^ 2
      rw [hi1, hj1, hi2, hj2, reflectX3_dist_sq, reflectX3_dist_sq, hc2 i j]
  have hdiff3 : iteratedDeriv 3 X 0 9 1 - iteratedDeriv 3 X 0 5 1 = 6 * u₀ := by
    have hcd9 := contDiff_euclid2_coord (contDiff_pi.mp hX_cd 9) 1
    have hcd5 := contDiff_euclid2_coord (contDiff_pi.mp hX_cd 5) 1
    rw [iteratedDeriv_pi_apply hX_cd 3 0 9, iteratedDeriv_pi_apply hX_cd 3 0 5,
      iteratedDeriv_euclid2_coord (contDiff_pi.mp hX_cd 9) 3 0 1,
      iteratedDeriv_euclid2_coord (contDiff_pi.mp hX_cd 5) 3 0 1,
      ← iteratedDeriv_sub (hcd9.contDiffAt.of_le (by simp)) (hcd5.contDiffAt.of_le (by simp)),
      show ((fun x ↦ X x 9 1) - fun x ↦ X x 5 1) = fun x ↦ X x 9 1 - X x 5 1 from rfl]
    have hdiff_o : (fun t : ℝ ↦ (X t 9 1 - X t 5 1) - u₀ * t ^ 3) =o[𝓝 0] fun t ↦ t ^ 3 :=
      (((cuspQ1_err_isLittleO (u := u) hu_cd.continuous.continuousAt).sub
        (cuspQ1_err_isLittleO (u := fun _ ↦ 0) continuousAt_const)).add
        (isLittleO_pow_of_cont (fun t : ℝ ↦ (u t - u₀) * t ^ 3)
          (hu_cd.continuous.sub continuous_const) (by simp [hu_0]) 3 fun _ ↦ rfl)).congr'
        (Eventually.of_forall fun t ↦ by
          dsimp only [X, cuspFrameAt, reflectX3]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, add_zero]; ring)
        EventuallyEq.rfl
    let c : ℕ → ℝ := fun k ↦ if k = 3 then u₀ else 0
    have hd_eq := iteratedDeriv_eq_of_isLittleO (hcd9.sub hcd5) (n := 3) (c := c) (hdiff_o.congr'
      (Eventually.of_forall fun t ↦ by
        dsimp only; simp only [c, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add]; norm_num) EventuallyEq.rfl) 3 le_rfl
    rw [hd_eq]; simp [c]; norm_num [Nat.factorial]
  refine ⟨hX_cd, hX_0, hX_P, hX_ne, ⟨by omega, fun k hk ↦ ?_, hd2_ne⟩, hbars, hd2_51, hdiff3⟩
  have hk1 : k = 1 := (by have := Finset.mem_Ico.mp hk; omega); subst hk1; exact hd1

/-- Exact kinematic and derivative specification for `cuspPathMode1` (`u₀ = √6`). -/
theorem cuspPathMode1_spec :
    ContDiff ℝ ∞ cuspPathMode1 ∧
    (∀ k : Fin 11, cuspPathMode1 0 k =
      (![!₂[0, 0], !₂[3, 1], !₂[6, 0], !₂[1, 0], !₂[2, 1], !₂[3 / 2, 1 / 2], !₂[1, 1],
        !₂[5, 0], !₂[4, 1], !₂[9 / 2, 1 / 2], !₂[5, 1]] : Fin 11 → EuclideanSpace ℝ (Fin 2)) k) ∧
    (∀ v ∈ ({0, 1, 2} : Set (Fin 11)), ∀ t : ℝ, cuspPathMode1 t v = cuspPathMode1 0 v) ∧
    (∀ᶠ t in 𝓝[>] 0, cuspPathMode1 t ≠ cuspPathMode1 0) ∧
    HasFiniteOrderAt cuspPathMode1 2 ∧
    (∀ᶠ t in 𝓝[>] 0,
      ‖cuspPathMode1 t 0 - cuspPathMode1 t 3‖ ^ 2 = 1 ∧
      ‖cuspPathMode1 t 1 - cuspPathMode1 t 4‖ ^ 2 = 1 ∧
      ‖cuspPathMode1 t 1 - cuspPathMode1 t 8‖ ^ 2 = 1 ∧
      ‖cuspPathMode1 t 2 - cuspPathMode1 t 7‖ ^ 2 = 1 ∧
      ‖cuspPathMode1 t 5 - cuspPathMode1 t 9‖ ^ 2 = 9 ∧
      (∀ v ∈ ({3, 4, 5, 6} : Finset (Fin 11)), ∀ w ∈ ({3, 4, 5, 6} : Finset (Fin 11)),
        ‖cuspPathMode1 t v - cuspPathMode1 t w‖ ^ 2 =
          ‖cuspPathMode1 0 v - cuspPathMode1 0 w‖ ^ 2) ∧
      (∀ v ∈ ({7, 8, 9, 10} : Finset (Fin 11)), ∀ w ∈ ({7, 8, 9, 10} : Finset (Fin 11)),
        ‖cuspPathMode1 t v - cuspPathMode1 t w‖ ^ 2 =
          ‖cuspPathMode1 0 v - cuspPathMode1 0 w‖ ^ 2)) ∧
    iteratedDeriv 2 cuspPathMode1 0 5 1 = -2 ∧
    iteratedDeriv 3 cuspPathMode1 0 9 1 - iteratedDeriv 3 cuspPathMode1 0 5 1 = 6 * Real.sqrt 6 :=
  cuspBranch_spec (Real.sqrt 6) (by norm_num)

/-- Exact kinematic and derivative specification for `cuspPathMode2` (`u₀ = -√6`). -/
theorem cuspPathMode2_spec :
    ContDiff ℝ ∞ cuspPathMode2 ∧
    (∀ k : Fin 11, cuspPathMode2 0 k =
      (![!₂[0, 0], !₂[3, 1], !₂[6, 0], !₂[1, 0], !₂[2, 1], !₂[3 / 2, 1 / 2], !₂[1, 1],
        !₂[5, 0], !₂[4, 1], !₂[9 / 2, 1 / 2], !₂[5, 1]] : Fin 11 → EuclideanSpace ℝ (Fin 2)) k) ∧
    (∀ v ∈ ({0, 1, 2} : Set (Fin 11)), ∀ t : ℝ, cuspPathMode2 t v = cuspPathMode2 0 v) ∧
    (∀ᶠ t in 𝓝[>] 0, cuspPathMode2 t ≠ cuspPathMode2 0) ∧
    HasFiniteOrderAt cuspPathMode2 2 ∧
    (∀ᶠ t in 𝓝[>] 0,
      ‖cuspPathMode2 t 0 - cuspPathMode2 t 3‖ ^ 2 = 1 ∧
      ‖cuspPathMode2 t 1 - cuspPathMode2 t 4‖ ^ 2 = 1 ∧
      ‖cuspPathMode2 t 1 - cuspPathMode2 t 8‖ ^ 2 = 1 ∧
      ‖cuspPathMode2 t 2 - cuspPathMode2 t 7‖ ^ 2 = 1 ∧
      ‖cuspPathMode2 t 5 - cuspPathMode2 t 9‖ ^ 2 = 9 ∧
      (∀ v ∈ ({3, 4, 5, 6} : Finset (Fin 11)), ∀ w ∈ ({3, 4, 5, 6} : Finset (Fin 11)),
        ‖cuspPathMode2 t v - cuspPathMode2 t w‖ ^ 2 =
          ‖cuspPathMode2 0 v - cuspPathMode2 0 w‖ ^ 2) ∧
      (∀ v ∈ ({7, 8, 9, 10} : Finset (Fin 11)), ∀ w ∈ ({7, 8, 9, 10} : Finset (Fin 11)),
        ‖cuspPathMode2 t v - cuspPathMode2 t w‖ ^ 2 =
          ‖cuspPathMode2 0 v - cuspPathMode2 0 w‖ ^ 2)) ∧
    iteratedDeriv 2 cuspPathMode2 0 5 1 = -2 ∧
    iteratedDeriv 3 cuspPathMode2 0 9 1 - iteratedDeriv 3 cuspPathMode2 0 5 1 =
      6 * (-Real.sqrt 6) :=
  cuspBranch_spec (-Real.sqrt 6) (by norm_num)

end CuspBranchProperties

end Papers.arxiv_2410_15541
