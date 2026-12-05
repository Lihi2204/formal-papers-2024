module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08385.Defs
public import Papers.arxiv_2407_08385.DualityAndErrorReduction
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Sqrt
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Boolean functions, promise duality, and Paturi's upper bound

This module develops the symmetric-function and promise-approximation foundation used in
Theorem 2.10 (`DavidBGK18`) under standard Lean axioms:

* Symmetric Boolean functions (`IsSymmetric`, `symProfile`) and basic invariance lemmas.
* Promise-function approximate degree (`IsPromiseApprox`, `promiseApproxDegree`), Bernstein
  error reduction, and LP duality (`exists_promise_dual`).
* Paturi's upper bound (`paturi_upper_bound`): if a symmetric Boolean function `f` on `n` bits is
  constant on weights `k ≤ w ≤ n - k` (`1 ≤ k`, `2 k ≤ n`), then
  `adeg_{1/3}(f) ≤ 48 * (Nat.sqrt (k * n) + 1)`.
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Polynomial Matrix Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal

/-! ### Symmetric Boolean functions -/

/-- A Boolean function `f : {0,1}^n → {0,1}` is symmetric if it is invariant under all coordinate
permutations. -/
@[expose] def IsSymmetric {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : BitString n), f (x ∘ σ) = f x

/-- Canonical profile of a Boolean function evaluated on the prefix string of Hamming weight `w`. -/
def symProfile {n : ℕ} (f : BooleanFunction n) (w : ℕ) : Bool :=
  f fun i : Fin n => decide (i.val < w)

theorem weight_prefix {n w : ℕ} (hw : w ≤ n) :
    weight (fun i : Fin n => decide (i.val < w)) = w := by
  classical
  change #(univ.filter fun i : Fin n => decide (i.val < w) = true) = w
  have heq : (univ.filter fun i : Fin n => decide (i.val < w) = true) =
      (Finset.range w).attach.image
        (fun j => (⟨j.1, lt_of_lt_of_le (mem_range.1 j.2) hw⟩ : Fin n)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_image, mem_attach,
      Subtype.exists, mem_range]
    constructor
    · intro hi; exact ⟨i.val, hi, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact hj
  rw [heq, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
    card_attach, card_range]

theorem IsSymmetric.eq_of_weight_eq {n : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f)
    {x y : BitString n} (hxy : weight x = weight y) : f x = f y := by
  classical
  have hcard1 : Fintype.card {i : Fin n // x i = true} = Fintype.card {i : Fin n // y i =
    true} := by
    simpa only [Fintype.card_subtype, weight] using hxy
  have hcard_sum (z : BitString n) :
      Fintype.card {i : Fin n // z i = true} + Fintype.card {i : Fin n // z i = false} = n := by
    simp only [Fintype.card_subtype]
    have hdisj : Disjoint (univ.filter fun i : Fin n => z i = true)
        (univ.filter fun i : Fin n => z i = false) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have h1' := (mem_filter.1 h1).2; have h2' := (mem_filter.1 h2).2
      rw [h1'] at h2'; cases h2'
    have hunion : (univ.filter fun i : Fin n => z i = true) ∪
        (univ.filter fun i : Fin n => z i = false) = univ := by
      ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; cases z i <;> simp
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hcard0 : Fintype.card {i : Fin n // x i = false} =
      Fintype.card {i : Fin n // y i = false} := by
    have hx := hcard_sum x; have hy := hcard_sum y; omega
  obtain ⟨e1⟩ := Fintype.card_eq.1 hcard1
  obtain ⟨e0⟩ := Fintype.card_eq.1 hcard0
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i =>
        if h : x i = true then (e1 ⟨i, h⟩).1 else (e0 ⟨i, Bool.eq_false_iff.2 h⟩).1
      invFun := fun j =>
        if h : y j = true then (e1.symm ⟨j, h⟩).1 else (e0.symm ⟨j, Bool.eq_false_iff.2 h⟩).1
      left_inv := fun i => by
        by_cases h : x i = true
        · simp only [h, ↓reduceDIte]
          have hy1 : y (e1 ⟨i, h⟩).1 = true := (e1 ⟨i, h⟩).2
          simp only [hy1, ↓reduceDIte]
          exact congrArg Subtype.val (e1.symm_apply_apply ⟨i, h⟩)
        · have hx0 : x i = false := Bool.eq_false_iff.2 h
          have hy0 : y (e0 ⟨i, hx0⟩).1 = false := (e0 ⟨i, hx0⟩).2
          simp only [hx0, Bool.false_eq_true, ↓reduceDIte, hy0]
          exact congrArg Subtype.val (e0.symm_apply_apply ⟨i, hx0⟩)
      right_inv := fun j => by
        by_cases h : y j = true
        · simp only [h, ↓reduceDIte]
          have hx1 : x (e1.symm ⟨j, h⟩).1 = true := (e1.symm ⟨j, h⟩).2
          simp only [hx1, ↓reduceDIte]
          exact congrArg Subtype.val (e1.apply_symm_apply ⟨j, h⟩)
        · have hy0 : y j = false := Bool.eq_false_iff.2 h
          have hx0 : x (e0.symm ⟨j, hy0⟩).1 = false := (e0.symm ⟨j, hy0⟩).2
          simp only [hy0, Bool.false_eq_true, ↓reduceDIte, hx0]
          exact congrArg Subtype.val (e0.apply_symm_apply ⟨j, hy0⟩) }
  have hcomp : y ∘ σ = x := by
    funext i
    change y (if h : x i = true then (e1 ⟨i, h⟩).1 else (e0 ⟨i, Bool.eq_false_iff.2 h⟩).1) = x i
    by_cases h : x i = true
    · simp only [h, ↓reduceDIte]; exact (e1 ⟨i, h⟩).2
    · have hx0 : x i = false := Bool.eq_false_iff.2 h
      simp only [hx0, Bool.false_eq_true, ↓reduceDIte]; exact (e0 ⟨i, hx0⟩).2
  rw [← hcomp]
  exact hf σ y

theorem IsSymmetric.eval_eq_symProfile {n : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f)
    (x : BitString n) : f x = symProfile f (weight x) :=
  hf.eq_of_weight_eq (weight_prefix (weight_le_length x)).symm

theorem isSymmetric_threshold (n k : ℕ) : IsSymmetric (threshold n k) := by
  intro σ x
  classical
  simp only [threshold]
  have hw : weight (x ∘ σ) = weight x := by
    simp only [weight, Function.comp_apply]
    refine card_bij (fun i _ => σ i) (fun i hi => ?_) (fun _ _ _ _ h => σ.injective h)
      (fun j hj => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
    · refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      simpa [σ.apply_symm_apply] using hj
  rw [hw]

theorem isSymmetric_not {n : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f) :
    IsSymmetric (fun x => !f x) := fun σ x => congrArg (!·) (hf σ x)

theorem isSymmetric_comp_not {n : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f) :
    IsSymmetric (fun x => f fun i => !x i) := fun σ x => hf σ (fun i => !x i)

/-! ### Promise-function approximation, error reduction, and LP duality -/

/-- A real polynomial `p` on `{0,1}^n` is an `ε`-approximator for the promise problem `(P0, P1)`
if `p` stays in `[0, 1]` everywhere on the Boolean cube, `p x ≤ ε` on `P0`, and
`1 - ε ≤ p x` on `P1`. -/
@[expose] def IsPromiseApprox {n : ℕ} (P0 P1 : BitString n → Prop) (ε : ℝ)
    (p : BitString n → ℝ) : Prop :=
  (∀ x, p x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, P0 x → p x ≤ ε) ∧ (∀ x, P1 x → 1 - ε ≤ p x)

/-- Promise approximate degree of `(P0, P1)` at error `ε`. -/
noncomputable def promiseApproxDegree {n : ℕ} (P0 P1 : BitString n → Prop) (ε : ℝ) : ℕ :=
  sInf {D : ℕ | ∃ p ∈ lowDegree ℝ (Fin n) D, IsPromiseApprox P0 P1 ε p}

theorem exists_mem_lowDegree_promiseApproxDegree {n : ℕ} {P0 P1 : BitString n → Prop}
    (hdisj : ∀ x, ¬(P0 x ∧ P1 x)) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ p ∈ lowDegree ℝ (Fin n) (promiseApproxDegree P0 P1 ε), IsPromiseApprox P0 P1 ε p := by
  classical
  have hne : {D : ℕ | ∃ p ∈ lowDegree ℝ (Fin n) D, IsPromiseApprox P0 P1 ε p}.Nonempty := by
    refine ⟨n, fun x => if P1 x then 1 else 0, ?_, ?_, ?_, ?_⟩
    · simpa [Fintype.card_fin] using
        mem_lowDegree_self (R := ℝ) (ι := Fin n) (fun x => if P1 x then (1 : ℝ) else 0)
    · intro x; dsimp only; split_ifs <;> simp
    · intro x hx0
      have hx1 : ¬P1 x := fun hx1 => hdisj x ⟨hx0, hx1⟩
      simp [hx1, hε]
    · intro x hx1; simp [hx1, hε]
  exact Nat.sInf_mem hne

theorem promiseApproxDegree_le_of_mem_lowDegree {n D : ℕ} {P0 P1 : BitString n → Prop} {ε : ℝ}
    {p : BitString n → ℝ} (hp : p ∈ lowDegree ℝ (Fin n) D) (hpa : IsPromiseApprox P0 P1 ε p) :
    promiseApproxDegree P0 P1 ε ≤ D :=
  Nat.sInf_le ⟨p, hp, hpa⟩

theorem promiseApproxDegree_antitone {n : ℕ} {P0 P1 : BitString n → Prop}
    (hdisj : ∀ x, ¬(P0 x ∧ P1 x)) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂) :
    promiseApproxDegree P0 P1 ε₂ ≤ promiseApproxDegree P0 P1 ε₁ := by
  obtain ⟨p, hp, hpa⟩ := exists_mem_lowDegree_promiseApproxDegree hdisj hε₁
  exact promiseApproxDegree_le_of_mem_lowDegree hp
    ⟨hpa.1, fun x hx => (hpa.2.1 x hx).trans hle, fun x hx => by linarith [hpa.2.2 x hx]⟩

/-- Rescale any `1/3`-approximator of a total Boolean function `f` into a `[0, 1]`-valued
`2/5`-promise approximator of the same degree. -/
theorem isPromiseApprox_of_approx {n D : ℕ} {f : BooleanFunction n} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) (hpf : ∀ x, |p x - bitVal ℝ (f x)| ≤ 1 / 3) :
    ∃ q ∈ lowDegree ℝ (Fin n) D,
      IsPromiseApprox (fun x => f x = false) (fun x => f x = true) (2 / 5) q := by
  let q : BitString n → ℝ := fun x => (3 * p x + 1) / 5
  refine ⟨q, ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hq : q = (3 / 5 : ℝ) • p + fun _ => (1 / 5 : ℝ) := by
      funext x; simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hp) (const_mem_lowDegree _ _)
  · have hx := abs_le.1 (hpf x)
    cases hfx : f x <;> rw [hfx] at hx <;> simp only [bitVal_false, bitVal_true] at hx <;>
      exact ⟨by dsimp only [q]; linarith, by dsimp only [q]; linarith⟩
  · have hx' := abs_le.1 (hpf x)
    rw [hx, bitVal_false, sub_zero] at hx'
    dsimp only [q]; linarith
  · have hx' := abs_le.1 (hpf x)
    rw [hx, bitVal_true] at hx'
    dsimp only [q]; linarith

/-- Explicit Bernstein error reduction for promise-approximating polynomials. -/
theorem promise_error_reduction_bernstein {n D k : ℕ} {P0 P1 : BitString n → Prop}
    {ε₁ ε₂ : ℝ} (hε₁ : ε₁ < 1 / 2)
    (hk : (1 / 2 : ℝ) * (1 - (1 - 2 * ε₁) ^ 2) ^ k ≤ ε₂)
    {p : BitString n → ℝ} (hp : p ∈ lowDegree ℝ (Fin n) D) (hpa : IsPromiseApprox P0 P1 ε₁ p) :
    ∃ q ∈ lowDegree ℝ (Fin n) ((2 * k + 1) * D), IsPromiseApprox P0 P1 ε₂ q := by
  refine ⟨fun x => (bernsteinMaj k).eval (p x),
    lowDegree_mono (Nat.mul_le_mul_right D (natDegree_bernsteinMaj_le k))
      (eval_comp_mem_lowDegree (bernsteinMaj k) hp), fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine ⟨eval_bernsteinMaj_nonneg k (hpa.1 x).1 (hpa.1 x).2, ?_⟩
    have h1 := eval_bernsteinMaj_nonneg k (sub_nonneg.2 (hpa.1 x).2) (by linarith [(hpa.1 x).1])
    rw [eval_bernsteinMaj_one_sub] at h1
    linarith
  · have hp0 : 0 ≤ p x := (hpa.1 x).1
    have hp_le : p x ≤ ε₁ := hpa.2.1 x hx
    have hp_half : p x ≤ 1 / 2 := by linarith
    have hbase : 1 - (1 - 2 * p x) ^ 2 ≤ 1 - (1 - 2 * ε₁) ^ 2 := by nlinarith
    have hbase0 : 0 ≤ 1 - (1 - 2 * p x) ^ 2 := by nlinarith
    calc (bernsteinMaj k).eval (p x)
        ≤ (1 / 2 : ℝ) * (1 - (1 - 2 * p x) ^ 2) ^ k := eval_bernsteinMaj_le k hp0 hp_half
      _ ≤ (1 / 2 : ℝ) * (1 - (1 - 2 * ε₁) ^ 2) ^ k := by gcongr
      _ ≤ ε₂ := hk
  · set t := 1 - p x
    have ht0 : 0 ≤ t := sub_nonneg.2 (hpa.1 x).2
    have ht_le : t ≤ ε₁ := by linarith [hpa.2.2 x hx]
    have ht_half : t ≤ 1 / 2 := by linarith
    have hbase : 1 - (1 - 2 * t) ^ 2 ≤ 1 - (1 - 2 * ε₁) ^ 2 := by nlinarith
    have hbase0 : 0 ≤ 1 - (1 - 2 * t) ^ 2 := by nlinarith
    have hsym : (bernsteinMaj k).eval (p x) = 1 - (bernsteinMaj k).eval t := by
      have := eval_bernsteinMaj_one_sub k t
      simp only [t, sub_sub_cancel] at this
      linarith
    have hle : (bernsteinMaj k).eval t ≤ ε₂ := by
      calc (bernsteinMaj k).eval t
          ≤ (1 / 2 : ℝ) * (1 - (1 - 2 * t) ^ 2) ^ k := eval_bernsteinMaj_le k ht0 ht_half
        _ ≤ (1 / 2 : ℝ) * (1 - (1 - 2 * ε₁) ^ 2) ^ k := by gcongr
        _ ≤ ε₂ := hk
    linarith

/-- Logarithmic-factor error reduction for promise-approximating polynomials from any fixed
`ε₁ ∈ [0, 1/2)` to arbitrary `ε₂ > 0`. -/
theorem promise_error_reduction_log {ε₁ : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ < 1 / 2) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n D : ℕ} {P0 P1 : BitString n → Prop} {ε₂ : ℝ},
      0 < ε₂ → ∀ {p : BitString n → ℝ}, p ∈ lowDegree ℝ (Fin n) D →
        IsPromiseApprox P0 P1 ε₁ p →
        ∃ q ∈ lowDegree ℝ (Fin n) (C * (Nat.ceil (Real.log (1 / ε₂)) + 1) * D),
          IsPromiseApprox P0 P1 ε₂ q := by
  set ρ : ℝ := 1 - (1 - 2 * ε₁) ^ 2
  have hρ0 : 0 ≤ ρ := by nlinarith
  have hρ1 : ρ < 1 := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 < m ∧ ρ ^ m ≤ Real.exp (-1) := by
    have htend : Filter.Tendsto (fun k : ℕ => ρ ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    have hev := (tendsto_order.1 htend).2 (Real.exp (-1)) (Real.exp_pos _)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    exact ⟨max M 1, by positivity, (hM (max M 1) (le_max_left _ _)).le⟩
  refine ⟨2 * m + 1, by omega, fun {n D P0 P1 ε₂} hε₂ {p} hp hpa => ?_⟩
  set L : ℕ := Nat.ceil (Real.log (1 / ε₂))
  set k : ℕ := m * (L + 1)
  have hk_bound : (1 / 2 : ℝ) * ρ ^ k ≤ ε₂ := by
    have hL : Real.log (1 / ε₂) ≤ (L : ℝ) := Nat.le_ceil _
    have hpow : ρ ^ k ≤ Real.exp (-(L + 1 : ℝ)) := by
      calc ρ ^ k = (ρ ^ m) ^ (L + 1) := by rw [pow_mul]
        _ ≤ (Real.exp (-1)) ^ (L + 1) := pow_le_pow_left₀ (pow_nonneg hρ0 m) hm.2 _
        _ = Real.exp (-(L + 1 : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hexp : Real.exp (-(L + 1 : ℝ)) ≤ ε₂ := by
      have h1 : Real.exp (-Real.log (1 / ε₂)) = ε₂ := by
        rw [Real.exp_neg, Real.exp_log (one_div_pos.2 hε₂), one_div, inv_inv]
      rw [← h1]
      exact Real.exp_le_exp.2 (by linarith)
    linarith [pow_nonneg hρ0 k]
  obtain ⟨q, hq_mem, hq_pa⟩ := promise_error_reduction_bernstein hε₁ hk_bound hp hpa
  refine ⟨q, lowDegree_mono (Nat.mul_le_mul_right D ?_) hq_mem, hq_pa⟩
  dsimp only [k]; nlinarith [hm.1]

/-- Constant-factor error reduction for `promiseApproxDegree` between `ε` and `1/3`. -/
theorem promiseApproxDegree_error_reduction {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n : ℕ} {P0 P1 : BitString n → Prop},
      (∀ x, ¬(P0 x ∧ P1 x)) →
      promiseApproxDegree P0 P1 (1 / 3) ≤ C * promiseApproxDegree P0 P1 ε := by
  obtain ⟨C₀, hC₀, hred⟩ := promise_error_reduction_log hε0.le hε1
  refine ⟨C₀ * (Nat.ceil (Real.log (1 / (1 / 3 : ℝ))) + 1), by positivity,
    fun {n P0 P1} hdisj => ?_⟩
  obtain ⟨p, hp, hpa⟩ := exists_mem_lowDegree_promiseApproxDegree hdisj hε0.le
  obtain ⟨q, hq, hqa⟩ := hred (ε₂ := 1 / 3) (by norm_num) hp hpa
  exact promiseApproxDegree_le_of_mem_lowDegree hq hqa

/-- LP duality for promise-function approximation: if no degree-`D` polynomial is an
`ε`-promise approximator of `(P0, P1)` (`0 < ε < 1/2`, `γ = 1 - 2ε`), then there exists a unit-`L₁`
dual witness `ψ ⊥ lowDegree D` whose bad mass is strictly less than `γ` times its good mass. -/
theorem exists_promise_dual {n D : ℕ} {P0 P1 : BitString n → Prop}
    [DecidablePred P0] [DecidablePred P1]
    (hdisj : ∀ x, ¬(P0 x ∧ P1 x)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hno : ¬∃ p ∈ lowDegree ℝ (Fin n) D, IsPromiseApprox P0 P1 ε p) :
    ∃ ψ : BitString n → ℝ,
      (∑ x, |ψ x| = 1) ∧
      (∀ p ∈ lowDegree ℝ (Fin n) D, ∑ x, ψ x * p x = 0) ∧
      (∑ x, (if P1 x then max (-ψ x) 0 else if P0 x then max (ψ x) 0 else |ψ x|)) <
        (1 - 2 * ε) *
          (∑ x, (if P1 x then max (ψ x) 0 else if P0 x then max (-ψ x) 0 else 0)) := by
  classical
  set γ : ℝ := 1 - 2 * ε
  have hγ0 : 0 < γ := by dsimp only [γ]; linarith
  have hγ1 : γ < 1 := by dsimp only [γ]; linarith
  let κ := {S : Finset (Fin n) // #S ≤ D}
  let A : Matrix (BitString n ⊕ BitString n) κ ℝ := fun r S =>
    match r with
    | Sum.inl x => BitString.monomial ℝ S.1 x
    | Sum.inr x => -BitString.monomial ℝ S.1 x
  let b : BitString n ⊕ BitString n → ℝ := fun r =>
    match r with
    | Sum.inl x => if P0 x then -γ else 1
    | Sum.inr x => if P1 x then -γ else 1
  have hinfeas : ¬∃ c : κ → ℝ, A *ᵥ c ≤ b := by
    rintro ⟨c, hc⟩
    let h : BitString n → ℝ := fun x => ∑ S : κ, c S * BitString.monomial ℝ S.1 x
    have hh_mem : h ∈ lowDegree ℝ (Fin n) D := by
      have : h = ∑ S : κ, c S • BitString.monomial ℝ S.1 := by funext x; simp [h]
      rw [this]
      exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (monomial_mem_lowDegree S.2)
    let p : BitString n → ℝ := fun x => (h x + 1) / 2
    have hp_mem : p ∈ lowDegree ℝ (Fin n) D := by
      have : p = (1 / 2 : ℝ) • h + fun _ => (1 / 2 : ℝ) := by
        funext x; simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hh_mem) (const_mem_lowDegree _ _)
    have hhi (x : BitString n) : h x ≤ if P0 x then -γ else 1 := by
      have h1 := hc (Sum.inl x)
      simp only [mulVec, dotProduct, A, b] at h1
      have heq : h x = ∑ S : κ, BitString.monomial ℝ S.1 x * c S :=
        sum_congr rfl fun S _ => mul_comm _ _
      linarith
    have hlo (x : BitString n) : -h x ≤ if P1 x then -γ else 1 := by
      have h2 := hc (Sum.inr x)
      simp only [mulVec, dotProduct, A, b, neg_mul, sum_neg_distrib] at h2
      have heq : h x = ∑ S : κ, BitString.monomial ℝ S.1 x * c S :=
        sum_congr rfl fun S _ => mul_comm _ _
      linarith
    refine hno ⟨p, hp_mem, fun x => ⟨?_, ?_⟩, fun x hx0 => ?_, fun x hx1 => ?_⟩
    · have h2 := hlo x
      have hle1 : (if P1 x then -γ else 1) ≤ 1 := by split_ifs <;> linarith
      dsimp only [p]; linarith
    · have h1 := hhi x
      have hle1 : (if P0 x then -γ else 1) ≤ 1 := by split_ifs <;> linarith
      dsimp only [p]; linarith
    · have h1 := hhi x
      simp only [hx0, ↓reduceIte] at h1
      dsimp only [p, γ] at h1 ⊢; linarith
    · have h2 := hlo x
      simp only [hx1, ↓reduceIte] at h2
      dsimp only [p, γ] at h2 ⊢; linarith
  obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A b).1 hinfeas
  let ψ₀ : BitString n → ℝ := fun x => y (Sum.inr x) - y (Sum.inl x)
  have horth : ∀ p ∈ lowDegree ℝ (Fin n) D, ∑ x, ψ₀ x * p x = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨S, hS, rfl⟩ := h
      have hrow := congr_fun hyA ⟨S, hS⟩
      simp only [vecMul, dotProduct, Fintype.sum_sum_type, A, Pi.zero_apply, mul_neg,
        sum_neg_distrib] at hrow
      calc ∑ x, ψ₀ x * BitString.monomial ℝ S x
          = (∑ x, y (Sum.inr x) * BitString.monomial ℝ S x) -
              ∑ x, y (Sum.inl x) * BitString.monomial ℝ S x := by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => sub_mul _ _ _
        _ = 0 := by linarith
    | zero => simp
    | add p₁ p₂ _ _ ih₁ ih₂ =>
      simp only [Pi.add_apply, mul_add, sum_add_distrib, ih₁, ih₂, add_zero]
    | smul a p _ ih =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← mul_sum, ih, mul_zero]
  have hpoint (x : BitString n) :
      (if P1 x then max (-ψ₀ x) 0 else if P0 x then max (ψ₀ x) 0 else |ψ₀ x|) -
        γ * (if P1 x then max (ψ₀ x) 0 else if P0 x then max (-ψ₀ x) 0 else 0) ≤
      y (Sum.inl x) * b (Sum.inl x) + y (Sum.inr x) * b (Sum.inr x) := by
    have ha : 0 ≤ y (Sum.inl x) := hy0 (Sum.inl x)
    have hb : 0 ≤ y (Sum.inr x) := hy0 (Sum.inr x)
    by_cases hx1 : P1 x
    · have hx0 : ¬P0 x := fun h => hdisj x ⟨h, hx1⟩
      simp only [hx1, hx0, ↓reduceIte, b]
      rcases le_total (ψ₀ x) 0 with hle | hge
      · rw [max_eq_left (by linarith : 0 ≤ -ψ₀ x), max_eq_right hle]
        dsimp only [ψ₀] at hle ⊢; nlinarith
      · rw [max_eq_right (by linarith : -ψ₀ x ≤ 0), max_eq_left hge]
        dsimp only [ψ₀] at hge ⊢; nlinarith
    · by_cases hx0 : P0 x
      · simp only [hx1, hx0, ↓reduceIte, b]
        rcases le_total (ψ₀ x) 0 with hle | hge
        · rw [max_eq_right hle, max_eq_left (by linarith : 0 ≤ -ψ₀ x)]
          dsimp only [ψ₀] at hle ⊢; nlinarith
        · rw [max_eq_left hge, max_eq_right (by linarith : -ψ₀ x ≤ 0)]
          dsimp only [ψ₀] at hge ⊢; nlinarith
      · simp only [hx1, hx0, ↓reduceIte, b, mul_zero, sub_zero, mul_one]
        rw [abs_le]; constructor <;> dsimp only [ψ₀] <;> linarith
  have hsum_ineq :
      (∑ x, (if P1 x then max (-ψ₀ x) 0 else if P0 x then max (ψ₀ x) 0 else |ψ₀ x|)) -
        γ * (∑ x, (if P1 x then max (ψ₀ x) 0 else if P0 x then max (-ψ₀ x) 0 else 0)) < 0 := by
    have hle := sum_le_sum fun x (_ : x ∈ univ) => hpoint x
    simp only [sum_sub_distrib, ← mul_sum] at hle
    have hdot : ∑ x, (y (Sum.inl x) * b (Sum.inl x) + y (Sum.inr x) * b (Sum.inr x)) < 0 := by
      simpa only [dotProduct, Fintype.sum_sum_type, sum_add_distrib] using hyb
    linarith
  set N : ℝ := ∑ x, |ψ₀ x|
  have hN_pos : 0 < N := by
    have hnn : 0 ≤ N := sum_nonneg fun _ _ => abs_nonneg _
    rcases hnn.eq_or_lt with h0 | hpos
    · exfalso
      have hzero : ∀ x, ψ₀ x = 0 := fun x =>
        abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h0.symm x (mem_univ x))
      simp only [hzero, neg_zero, max_self, abs_zero, ite_self, sum_const_zero, mul_zero,
        sub_zero] at hsum_ineq
      exact lt_irrefl 0 hsum_ineq
    · exact hpos
  have hinv_pos : 0 < N⁻¹ := inv_pos.2 hN_pos
  refine ⟨fun x => N⁻¹ * ψ₀ x, ?_, fun p hp => ?_, ?_⟩
  · simp only [abs_mul, abs_inv, abs_of_pos hN_pos, ← mul_sum]
    exact inv_mul_cancel₀ hN_pos.ne'
  · simp only [mul_assoc, ← mul_sum, horth p hp, mul_zero]
  · have hscale1 :
        ∑ x, (if P1 x then max (-(N⁻¹ * ψ₀ x)) 0
              else if P0 x then max (N⁻¹ * ψ₀ x) 0 else |N⁻¹ * ψ₀ x|) =
        N⁻¹ * ∑ x, (if P1 x then max (-ψ₀ x) 0
              else if P0 x then max (ψ₀ x) 0 else |ψ₀ x|) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [← mul_neg, mul_max_of_nonneg _ _ hinv_pos.le, mul_zero]
      · rw [mul_max_of_nonneg _ _ hinv_pos.le, mul_zero]
      · rw [abs_mul, abs_of_pos hinv_pos]
    have hscale2 :
        ∑ x, (if P1 x then max (N⁻¹ * ψ₀ x) 0
              else if P0 x then max (-(N⁻¹ * ψ₀ x)) 0 else 0) =
        N⁻¹ * ∑ x, (if P1 x then max (ψ₀ x) 0
              else if P0 x then max (-ψ₀ x) 0 else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [mul_max_of_nonneg _ _ hinv_pos.le, mul_zero]
      · rw [← mul_neg, mul_max_of_nonneg _ _ hinv_pos.le, mul_zero]
      · rw [mul_zero]
    rw [hscale1, hscale2, mul_left_comm]
    exact mul_lt_mul_of_pos_left (by linarith) hinv_pos

/-! ### Link 1: Paturi upper bound for symmetric Boolean functions -/

/-- Normalized Dirichlet kernel as a degree-`m` polynomial in `cos φ`:
`D_m(cos φ) = (1 + 2 ∑_{r=1}^m cos(r φ)) / (2 m + 1)`. -/
private noncomputable def dirichletPoly (m : ℕ) : ℝ[X] :=
  C ((2 * (m : ℝ) + 1)⁻¹) * (1 + 2 * ∑ r ∈ Icc 1 m, Polynomial.Chebyshev.T ℝ r)

private theorem natDegree_dirichletPoly_le (m : ℕ) : (dirichletPoly m).natDegree ≤ m := by
  unfold dirichletPoly
  refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le (by simp) ?_))
  rw [show (2 : ℝ[X]) = C 2 from (map_ofNat C 2).symm]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sum_le _ _).trans ?_)
  refine (Finset.fold_max_le m).2 ⟨Nat.zero_le m, fun r hr => ?_⟩
  dsimp only [Function.comp_apply]
  rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  exact (mem_Icc.1 hr).2

private theorem eval_dirichletPoly_cos (m : ℕ) (φ : ℝ) :
    (dirichletPoly m).eval (Real.cos φ) =
      (1 + 2 * ∑ r ∈ Icc 1 m, Real.cos ((r : ℝ) * φ)) / (2 * (m : ℝ) + 1) := by
  simp only [dirichletPoly, eval_mul, eval_C, eval_add, eval_one, eval_ofNat, eval_finsetSum,
    Polynomial.Chebyshev.T_real_cos, Int.cast_natCast, div_eq_inv_mul]

private theorem eval_dirichletPoly_one (m : ℕ) : (dirichletPoly m).eval 1 = 1 := by
  have h := eval_dirichletPoly_cos m 0
  simp only [Real.cos_zero, mul_zero, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at h
  have hcard : m + 1 - 1 = m := by omega
  rw [hcard] at h
  have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  rw [h]; field_simp [hpos.ne']; ring

private theorem eval_dirichletPoly_cos_mul_sin (m : ℕ) (φ : ℝ) :
    (dirichletPoly m).eval (Real.cos φ) * Real.sin (φ / 2) =
      Real.sin (((2 * (m : ℝ) + 1) * φ) / 2) / (2 * (m : ℝ) + 1) := by
  rw [eval_dirichletPoly_cos]
  have htel : 2 * (∑ r ∈ Icc 1 m, Real.cos ((r : ℝ) * φ)) * Real.sin (φ / 2) =
      Real.sin (((m : ℝ) + 1 / 2) * φ) - Real.sin (φ / 2) := by
    have hstep (r : ℕ) :
        2 * Real.cos ((r : ℝ) * φ) * Real.sin (φ / 2) =
          Real.sin (((r : ℝ) + 1 / 2) * φ) - Real.sin (((r : ℝ) - 1 / 2) * φ) := by
      have h1 : ((r : ℝ) + 1 / 2) * φ = (r : ℝ) * φ + φ / 2 := by ring
      have h2 : ((r : ℝ) - 1 / 2) * φ = (r : ℝ) * φ - φ / 2 := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
    have hsum : ∑ r ∈ Icc 1 m, (2 * Real.cos ((r : ℝ) * φ) * Real.sin (φ / 2)) =
        ∑ k ∈ range m, (Real.sin ((((k + 1 : ℕ) : ℝ) + 1 / 2) * φ) -
          Real.sin (((k : ℝ) + 1 / 2) * φ)) := by
      refine sum_bij (fun r _ => r - 1) (fun r hr => ?_) (fun a ha b hb h => ?_)
        (fun k hk => ?_) (fun r hr => ?_)
      · rw [mem_Icc] at hr; rw [mem_range]; omega
      · rw [mem_Icc] at ha hb; omega
      · rw [mem_range] at hk; refine ⟨k + 1, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · rw [mem_Icc] at hr
        have hr1 : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
          have : r - 1 + 1 = r := by omega
          exact_mod_cast this
        rw [hstep r]
        congr 2
        · rw [Nat.cast_add, Nat.cast_one, hr1]
        · rw [← hr1]; ring
    have hrew : 2 * (∑ r ∈ Icc 1 m, Real.cos ((r : ℝ) * φ)) * Real.sin (φ / 2) =
        ∑ r ∈ Icc 1 m, (2 * Real.cos ((r : ℝ) * φ) * Real.sin (φ / 2)) := by
      rw [mul_sum, sum_mul]
    rw [hrew, hsum, sum_range_sub (fun k : ℕ => Real.sin (((k : ℝ) + 1 / 2) * φ)) m]
    simp only [Nat.cast_zero, zero_add]
    congr 2; ring
  rw [div_mul_eq_mul_div]
  congr 1
  have harg : ((2 * (m : ℝ) + 1) * φ) / 2 = ((m : ℝ) + 1 / 2) * φ := by ring
  rw [harg]
  linarith [htel]

private theorem abs_eval_dirichletPoly_cos_le (m : ℕ) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ2 : φ < 2 * Real.pi) :
    |(dirichletPoly m).eval (Real.cos φ)| ≤
      Real.pi / ((2 * (m : ℝ) + 1) * min φ (2 * Real.pi - φ)) := by
  have hsin_ge : min φ (2 * Real.pi - φ) / Real.pi ≤ Real.sin (φ / 2) := by
    rcases le_total φ Real.pi with hle | hge
    · rw [min_eq_left (by linarith)]
      have h := Real.mul_le_sin (by linarith : 0 ≤ φ / 2) (by linarith : φ / 2 ≤ Real.pi / 2)
      have heq : 2 / Real.pi * (φ / 2) = φ / Real.pi := by ring
      linarith
    · rw [min_eq_right (by linarith)]
      have h := Real.mul_le_sin (by linarith : 0 ≤ (2 * Real.pi - φ) / 2)
        (by linarith : (2 * Real.pi - φ) / 2 ≤ Real.pi / 2)
      have hsin : Real.sin ((2 * Real.pi - φ) / 2) = Real.sin (φ / 2) := by
        rw [show (2 * Real.pi - φ) / 2 = Real.pi - φ / 2 by ring, Real.sin_pi_sub]
      have heq : 2 / Real.pi * ((2 * Real.pi - φ) / 2) = (2 * Real.pi - φ) / Real.pi := by ring
      linarith
  have hmin_pos : 0 < min φ (2 * Real.pi - φ) := lt_min hφ0 (by linarith)
  have hsin_pos : 0 < Real.sin (φ / 2) := lt_of_lt_of_le (div_pos hmin_pos Real.pi_pos) hsin_ge
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hid := eval_dirichletPoly_cos_mul_sin m φ
  have habs : |(dirichletPoly m).eval (Real.cos φ)| * Real.sin (φ / 2) ≤ 1 / (2 * (m : ℝ) + 1) := by
    calc |(dirichletPoly m).eval (Real.cos φ)| * Real.sin (φ / 2)
        = |(dirichletPoly m).eval (Real.cos φ) * Real.sin (φ / 2)| := by
          rw [abs_mul, abs_of_pos hsin_pos]
      _ = |Real.sin (((2 * (m : ℝ) + 1) * φ) / 2)| / (2 * (m : ℝ) + 1) := by
          rw [hid, abs_div, abs_of_pos hm_pos]
      _ ≤ 1 / (2 * (m : ℝ) + 1) :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hm_pos.le
  rw [le_div_iff₀ (mul_pos hm_pos hmin_pos)]
  have h1 : |(dirichletPoly m).eval (Real.cos φ)| * (min φ (2 * Real.pi - φ) / Real.pi) ≤
      1 / (2 * (m : ℝ) + 1) :=
    (mul_le_mul_of_nonneg_left hsin_ge (abs_nonneg _)).trans habs
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos hm_pos Real.pi_pos).le
  have hL : |(dirichletPoly m).eval (Real.cos φ)| * (min φ (2 * Real.pi - φ) / Real.pi) *
      ((2 * (m : ℝ) + 1) * Real.pi) =
      |(dirichletPoly m).eval (Real.cos φ)| * ((2 * (m : ℝ) + 1) * min φ (2 * Real.pi - φ)) := by
    field_simp [Real.pi_pos.ne']
  have hR : 1 / (2 * (m : ℝ) + 1) * ((2 * (m : ℝ) + 1) * Real.pi) = Real.pi := by
    field_simp [hm_pos.ne']
  linarith

private theorem exists_chebyshev_T_coeffs (P : ℝ[X]) :
    ∃ c : ℕ → ℝ, P = ∑ r ∈ range (P.natDegree + 1), C (c r) * Polynomial.Chebyshev.T ℝ r := by
  classical
  have hgen : ∀ d : ℕ, ∀ Q : ℝ[X], Q.natDegree ≤ d →
      ∃ c : ℕ → ℝ, Q = ∑ r ∈ range (d + 1), C (c r) * Polynomial.Chebyshev.T ℝ r := by
    intro d
    induction d with
    | zero =>
      intro Q hQ
      refine ⟨fun _ => Q.coeff 0, ?_⟩
      rw [sum_range_one, Nat.cast_zero, Polynomial.Chebyshev.T_zero, mul_one]
      exact Polynomial.eq_C_of_natDegree_le_zero hQ
    | succ d ih =>
      intro Q hQ
      by_cases hlt : Q.natDegree ≤ d
      · obtain ⟨c, hc⟩ := ih Q hlt
        refine ⟨fun r => if r ≤ d then c r else 0, ?_⟩
        rw [sum_range_succ]
        simp only [show ¬(d + 1 ≤ d) by omega, ↓reduceIte, map_zero, zero_mul, add_zero]
        rw [hc]
        refine sum_congr rfl fun r hr => ?_
        have hrle : r ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hr)
        simp [hrle]
      · have hdegQ : Q.natDegree = d + 1 := by omega
        set T := Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)
        have hdegT : T.natDegree = d + 1 := by
          dsimp only [T]
          rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
        have hT_ne : T ≠ 0 := by
          intro h0; rw [h0, natDegree_zero] at hdegT; omega
        have hlcT : T.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hT_ne
        set a : ℝ := Q.leadingCoeff / T.leadingCoeff
        set R : ℝ[X] := Q - C a * T
        have hR_le : R.natDegree ≤ d := by
          by_cases hR0 : R = 0
          · simp [hR0]
          · have hR_lt : R.natDegree < d + 1 := by
              refine lt_of_le_of_ne ?_ ?_
              · refine (natDegree_sub_le Q (C a * T)).trans (max_le (by omega) ?_)
                exact (natDegree_C_mul_le _ _).trans (by omega)
              · intro heq
                have hlc : R.coeff (d + 1) = 0 := by
                  simp only [R, coeff_sub, coeff_C_mul]
                  have h1 : Q.coeff (d + 1) = Q.leadingCoeff := by rw [← hdegQ]; rfl
                  have h2 : T.coeff (d + 1) = T.leadingCoeff := by rw [← hdegT]; rfl
                  rw [h1, h2]; dsimp only [a]; field_simp [hlcT]; ring
                have hlc_ne : R.coeff (d + 1) ≠ 0 := by
                  rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.2 hR0
                exact hlc_ne hlc
            omega
        obtain ⟨c, hc⟩ := ih R hR_le
        refine ⟨fun r => if r = d + 1 then a else c r, ?_⟩
        rw [sum_range_succ]
        simp only [↓reduceIte]
        have hsum : ∑ r ∈ range (d + 1), C (if r = d + 1 then a else c r) *
            Polynomial.Chebyshev.T ℝ r = R := by
          rw [hc]
          refine sum_congr rfl fun r hr => ?_
          have hne : r ≠ d + 1 := by have := mem_range.1 hr; omega
          simp [hne]
        rw [hsum]; dsimp only [R, T]; ring
  exact hgen P.natDegree P le_rfl

private theorem exists_sym_bump_poly (P : ℝ[X]) (θ₀ : ℝ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree ∧
      ∀ θ : ℝ, Q.eval (Real.cos θ) =
        P.eval (Real.cos (θ - θ₀)) + P.eval (Real.cos (θ + θ₀)) := by
  obtain ⟨c, hc⟩ := exists_chebyshev_T_coeffs P
  let Q : ℝ[X] := ∑ r ∈ range (P.natDegree + 1),
    C (2 * c r * Real.cos ((r : ℝ) * θ₀)) * Polynomial.Chebyshev.T ℝ r
  refine ⟨Q, ?_, fun θ => ?_⟩
  · refine (natDegree_sum_le _ _).trans ((Finset.fold_max_le P.natDegree).2 ⟨Nat.zero_le _, ?_⟩)
    intro r hr
    dsimp only [Function.comp_apply]
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact Nat.lt_succ_iff.1 (mem_range.1 hr)
  · conv_rhs => rw [hc]
    simp only [Q, eval_finsetSum, eval_mul, eval_C, Polynomial.Chebyshev.T_real_cos,
      Int.cast_natCast, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    have h1 : (r : ℝ) * (θ - θ₀) = (r : ℝ) * θ - (r : ℝ) * θ₀ := by ring
    have h2 : (r : ℝ) * (θ + θ₀) = (r : ℝ) * θ + (r : ℝ) * θ₀ := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring

private theorem sum_inv_pow_four_le_two (N : ℕ) :
    ∑ r ∈ Icc 1 N, (1 : ℝ) / (r : ℝ) ^ 4 ≤ 2 := by
  rcases N with _ | N
  · simp
  · have hsplit : Icc 1 (N + 1) = insert 1 (Icc 2 (N + 1)) := by
      ext r; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp)]
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 4 = 1 := by norm_num
    rw [h1]
    have htail : ∑ r ∈ Icc 2 (N + 1), (1 : ℝ) / (r : ℝ) ^ 4 ≤ 1 := by
      calc ∑ r ∈ Icc 2 (N + 1), (1 : ℝ) / (r : ℝ) ^ 4
          ≤ ∑ r ∈ Icc 2 (N + 1), (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ)) := by
            refine sum_le_sum fun r hr => ?_
            have hr2 : 2 ≤ r := (mem_Icc.1 hr).1
            have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
              have : 1 ≤ r - 1 := by omega
              exact_mod_cast this
            have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
            have hr_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
            rw [div_sub_div _ _ hr1_pos.ne' hr_pos.ne']
            rw [div_le_div_iff₀ (by positivity) (mul_pos hr1_pos hr_pos)]
            rw [hr_sub]
            have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
            nlinarith [sq_nonneg ((r : ℝ) - 1), sq_nonneg (r : ℝ)]
        _ = ∑ k ∈ range N, (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
            refine sum_bij (fun r _ => r - 2) (fun r hr => ?_) (fun a ha b hb h => ?_)
              (fun k hk => ?_) (fun r hr => ?_)
            · rw [mem_Icc] at hr; rw [mem_range]; omega
            · rw [mem_Icc] at ha hb; omega
            · rw [mem_range] at hk; exact ⟨k + 2, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
            · rw [mem_Icc] at hr
              congr 2 <;> exact_mod_cast (by omega : _ = _)
        _ = 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
            have hneg := sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) N
            have hrew : (∑ k ∈ range N, (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ))) =
                ∑ k ∈ range N, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / (((k + 1) + 1 : ℕ) : ℝ)) :=
              rfl
            rw [hrew, hneg]; simp
        _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) by positivity]
    linarith

/-- **Paturi's Upper Bound**: If a symmetric Boolean function `f` on `n` bits is constant on
weights `k ≤ w ≤ n - k` (with `1 ≤ k` and `2 k ≤ n`), then
`adeg_{1/3}(f) ≤ 48 * (Nat.sqrt (k * n) + 1)`. -/
theorem paturi_upper_bound {n k : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f)
    (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) (c₀ : Bool)
    (hconst : ∀ w, k ≤ w → w ≤ n - k → symProfile f w = c₀) :
    approxDegree (1 / 3) f ≤ 48 * (Nat.sqrt (k * n) + 1) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set S : ℕ := Nat.sqrt (k * n) + 1
  have hS_sq : (k : ℝ) * (n : ℝ) ≤ (S : ℝ) ^ 2 := by
    have hlt : k * n < S * S := Nat.lt_succ_sqrt (k * n)
    have hle : k * n ≤ S ^ 2 := by rw [sq]; omega
    exact_mod_cast hle
  have hS_ge_sqrt : Real.sqrt ((k : ℝ) * (n : ℝ)) ≤ (S : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg S)]
    exact Real.sqrt_le_sqrt hS_sq
  have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
  set m : ℕ := 12 * S
  have hm_ge : 24 * (S : ℝ) ≤ 2 * (m : ℝ) + 1 := by dsimp only [m]; push_cast; linarith
  set P : ℝ[X] := (dirichletPoly m) ^ 4
  have hP_deg : P.natDegree ≤ 4 * m :=
    natDegree_pow_le.trans (by have := natDegree_dirichletPoly_le m; omega)
  have hP_nonneg (t : ℝ) : 0 ≤ P.eval t := by
    simp only [P, eval_pow]; exact even_iff_two_dvd.2 ⟨2, rfl⟩ |>.pow_nonneg _
  let θ (w : ℕ) : ℝ := Real.arccos (1 - 2 * (w : ℝ) / (n : ℝ))
  have hcos_θ (w : ℕ) (hw : w ≤ n) : Real.cos (θ w) = 1 - 2 * (w : ℝ) / (n : ℝ) := by
    apply Real.cos_arccos
    · have hle2 : 2 * (w : ℝ) / (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hn_pos]
        have : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw
        linarith
      linarith
    · have : 0 ≤ 2 * (w : ℝ) / (n : ℝ) := by positivity
      linarith
  have hθ_nonneg (w : ℕ) : 0 ≤ θ w := Real.arccos_nonneg _
  have hθ_le_pi (w : ℕ) : θ w ≤ Real.pi := Real.arccos_le_pi _
  have hθ_zero : θ 0 = 0 := by simp [θ]
  have hθ_n : θ n = Real.pi := by
    dsimp only [θ]
    have h1 : 1 - 2 * (n : ℝ) / (n : ℝ) = -1 := by field_simp [hn_pos.ne']; ring
    rw [h1, Real.arccos_neg_one]
  have hθ_sym (w : ℕ) (hw : w ≤ n) : θ (n - w) = Real.pi - θ w := by
    dsimp only [θ]
    rw [Nat.cast_sub hw]
    have h1 : 1 - 2 * ((n : ℝ) - (w : ℝ)) / (n : ℝ) = -(1 - 2 * (w : ℝ) / (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    rw [h1, Real.arccos_neg]
  have hsin_half_θ (w : ℕ) (hw : w ≤ n) :
      Real.sin (θ w / 2) = Real.sqrt ((w : ℝ) / (n : ℝ)) := by
    have hnn : 0 ≤ Real.sin (θ w / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ_nonneg w])
        (by linarith [hθ_le_pi w, Real.pi_pos])
    have hsq : Real.sin (θ w / 2) ^ 2 = (w : ℝ) / (n : ℝ) := by
      have hcos2 : Real.cos (θ w) = 1 - 2 * Real.sin (θ w / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ w / 2)
        have h2 : 2 * (θ w / 2) = θ w := by ring
        rw [h2] at this
        linarith [Real.sin_sq_add_cos_sq (θ w / 2)]
      rw [hcos_θ w hw] at hcos2
      have hmul : 2 * (w : ℝ) / (n : ℝ) = 2 * ((w : ℝ) / (n : ℝ)) := by ring
      linarith
    rw [← Real.sqrt_sq hnn, hsq]
  have hθ_mono {a b : ℕ} (hab : a ≤ b) : θ a ≤ θ b := by
    dsimp only [θ]
    refine Real.arccos_le_arccos ?_
    have hle : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle zero_le_two) hn_pos.le]
  have hθ_gap {a b : ℕ} (hab : a < b) (hb : b ≤ k) :
      ((b - a : ℕ) : ℝ) / (S : ℝ) ≤ θ b - θ a := by
    have han : a ≤ n := by omega
    have hbn : b ≤ n := by omega
    have hsin : Real.sqrt ((b : ℝ) / (n : ℝ)) - Real.sqrt ((a : ℝ) / (n : ℝ)) ≤
        (θ b - θ a) / 2 := by
      have h1 := Real.abs_sin_sub_sin_le (θ b / 2) (θ a / 2)
      rw [hsin_half_θ b hbn, hsin_half_θ a han] at h1
      have hnonneg : 0 ≤ θ b - θ a := sub_nonneg.2 (hθ_mono hab.le)
      have h2 : |θ b / 2 - θ a / 2| = (θ b - θ a) / 2 := by
        rw [show θ b / 2 - θ a / 2 = (θ b - θ a) / 2 by ring, abs_of_nonneg (by linarith)]
      linarith [le_abs_self (Real.sqrt ((b : ℝ) / (n : ℝ)) - Real.sqrt ((a : ℝ) / (n : ℝ)))]
    have hsum_pos : 0 < Real.sqrt (b : ℝ) + Real.sqrt (a : ℝ) := by
      have hb_pos : 0 < Real.sqrt (b : ℝ) :=
        Real.sqrt_pos.2 (by exact_mod_cast (show 0 < b by omega))
      linarith [Real.sqrt_nonneg (a : ℝ)]
    have hsum_le : Real.sqrt (b : ℝ) + Real.sqrt (a : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      have h1 : Real.sqrt (b : ℝ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hb)
      have h2 : Real.sqrt (a : ℝ) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show a ≤ k by omega))
      linarith
    have hdiff_sqrt : Real.sqrt ((b : ℝ) / (n : ℝ)) - Real.sqrt ((a : ℝ) / (n : ℝ)) =
        ((b - a : ℕ) : ℝ) / (Real.sqrt (n : ℝ) * (Real.sqrt (b : ℝ) + Real.sqrt (a : ℝ))) := by
      rw [Real.sqrt_div (Nat.cast_nonneg b), Real.sqrt_div (Nat.cast_nonneg a), Nat.cast_sub hab.le]
      have hsq : (Real.sqrt (b : ℝ) - Real.sqrt (a : ℝ)) * (Real.sqrt (b : ℝ) + Real.sqrt (a : ℝ)) =
          (b : ℝ) - (a : ℝ) := by
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg b), Real.sq_sqrt (Nat.cast_nonneg a)]
      have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
      field_simp [hsn, hsum_pos.ne']
      linarith
    have hden_le : Real.sqrt (n : ℝ) * (Real.sqrt (b : ℝ) + Real.sqrt (a : ℝ)) ≤ 2 * (S : ℝ) := by
      calc Real.sqrt (n : ℝ) * (Real.sqrt (b : ℝ) + Real.sqrt (a : ℝ))
          ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt ((k : ℝ) * (n : ℝ)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg k)]; ring
        _ ≤ 2 * (S : ℝ) := by linarith
    have hfrac : ((b - a : ℕ) : ℝ) / (2 * (S : ℝ)) ≤
        ((b - a : ℕ) : ℝ) / (Real.sqrt (n : ℝ) * (Real.sqrt (b : ℝ) + Real.sqrt (a : ℝ))) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (mul_pos (Real.sqrt_pos.2 hn_pos) hsum_pos) hden_le
    have hhalf : ((b - a : ℕ) : ℝ) / (2 * (S : ℝ)) = (((b - a : ℕ) : ℝ) / (S : ℝ)) / 2 := by ring
    linarith
  have hθ_half_pi {j : ℕ} (hj : j ≤ k) : θ j ≤ Real.pi / 2 := by
    have hkn : (2 : ℝ) * (j : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have : 2 * j ≤ n := by omega
      exact_mod_cast this
    dsimp only [θ]
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos (by linarith)
  have hP_bound_of_gap {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < 2 * Real.pi) {r : ℝ} (hr : 0 < r)
      (hgap : r / (S : ℝ) ≤ min φ (2 * Real.pi - φ)) :
      P.eval (Real.cos φ) ≤ (1 / 6 : ℝ) ^ 4 / r ^ 4 := by
    have h1 := abs_eval_dirichletPoly_cos_le m hφ0 hφ2
    have hden : 24 * r ≤ (2 * (m : ℝ) + 1) * min φ (2 * Real.pi - φ) := by
      calc 24 * r = (24 * (S : ℝ)) * (r / (S : ℝ)) := by field_simp [hS_pos.ne']
        _ ≤ (2 * (m : ℝ) + 1) * min φ (2 * Real.pi - φ) :=
            mul_le_mul hm_ge hgap (div_nonneg hr.le hS_pos.le) (by positivity)
    have h2 : |(dirichletPoly m).eval (Real.cos φ)| ≤ (1 / 6 : ℝ) / r := by
      calc |(dirichletPoly m).eval (Real.cos φ)|
          ≤ Real.pi / ((2 * (m : ℝ) + 1) * min φ (2 * Real.pi - φ)) := h1
        _ ≤ 4 / (24 * r) := by
            have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
            exact div_le_div₀ (by norm_num) hpi4 (by positivity) hden
        _ = (1 / 6 : ℝ) / r := by ring
    have hpow := pow_le_pow_left₀ (abs_nonneg _) h2 4
    have heven : |(dirichletPoly m).eval (Real.cos φ)| ^ 4 = P.eval (Real.cos φ) := by
      simp only [P, eval_pow]
      rw [← abs_pow, abs_of_nonneg (even_iff_two_dvd.2 ⟨2, rfl⟩ |>.pow_nonneg _)]
    rw [heven, div_pow] at hpow
    exact hpow
  have hdiffSum (i : ℕ) (hi : i ≤ n) :
      ∑ j ∈ (range k).erase i, P.eval (Real.cos (θ i - θ j)) ≤ 4 * (1 / 6 : ℝ) ^ 4 := by
    have hsplit : (range k).erase i =
        ((range k).filter (· < i)) ∪ ((range k).filter (i < ·)) := by
      ext j; simp only [mem_erase, mem_union, mem_filter, mem_range]; omega
    have hdisj : Disjoint ((range k).filter (· < i)) ((range k).filter (i < ·)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [mem_filter] at hj1 hj2; omega
    rw [hsplit, sum_union hdisj]
    have hlo : ∑ j ∈ (range k).filter (· < i), P.eval (Real.cos (θ i - θ j)) ≤
        2 * (1 / 6 : ℝ) ^ 4 := by
      by_cases hik : i ≤ k
      · calc ∑ j ∈ (range k).filter (· < i), P.eval (Real.cos (θ i - θ j))
            ≤ ∑ j ∈ (range k).filter (· < i), (1 / 6 : ℝ) ^ 4 / ((i - j : ℕ) : ℝ) ^ 4 := by
              refine sum_le_sum fun j hj => ?_
              have hji : j < i := (mem_filter.1 hj).2
              have hgap := hθ_gap hji hik
              have hpos : 0 < θ i - θ j := lt_of_lt_of_le (by
                have : (0 : ℝ) < ((i - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < i - j by omega)
                exact div_pos this hS_pos) hgap
              have hltpi : θ i - θ j ≤ Real.pi := by linarith [hθ_le_pi i, hθ_nonneg j]
              refine hP_bound_of_gap hpos (by linarith [Real.pi_pos])
                (by exact_mod_cast (show 0 < i - j by omega)) ?_
              rwa [min_eq_left (by linarith)]
          _ ≤ ∑ r ∈ Icc 1 n, (1 / 6 : ℝ) ^ 4 / (r : ℝ) ^ 4 := by
              have hinj : Set.InjOn (fun j : ℕ => i - j) ((range k).filter (· < i)) := by
                intro a ha b hb h
                dsimp only at h
                have ha' := (mem_filter.1 ha).2; have hb' := (mem_filter.1 hb).2; omega
              rw [← sum_image (f := fun r : ℕ => (1 / 6 : ℝ) ^ 4 / (r : ℝ) ^ 4) hinj]
              refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun _ _ _ => by positivity)
              obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
              have hji := (mem_filter.1 hj).2
              exact mem_Icc.2 ⟨by omega, by omega⟩
          _ = (1 / 6 : ℝ) ^ 4 * ∑ r ∈ Icc 1 n, (1 : ℝ) / (r : ℝ) ^ 4 := by
              rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
          _ ≤ (1 / 6 : ℝ) ^ 4 * 2 :=
              mul_le_mul_of_nonneg_left (sum_inv_pow_four_le_two n) (by positivity)
          _ = 2 * (1 / 6 : ℝ) ^ 4 := by ring
      · calc ∑ j ∈ (range k).filter (· < i), P.eval (Real.cos (θ i - θ j))
            ≤ ∑ j ∈ (range k).filter (· < i), (1 / 6 : ℝ) ^ 4 / ((k - j : ℕ) : ℝ) ^ 4 := by
              refine sum_le_sum fun j hj => ?_
              have hjk : j < k := mem_range.1 (mem_filter.1 hj).1
              have hgap1 := hθ_gap hjk le_rfl
              have hmono := hθ_mono (show k ≤ i by omega)
              have hgap : ((k - j : ℕ) : ℝ) / (S : ℝ) ≤ θ i - θ j := by linarith
              have hpos : 0 < θ i - θ j := lt_of_lt_of_le (by
                have : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - j by omega)
                exact div_pos this hS_pos) hgap
              have hltpi : θ i - θ j ≤ Real.pi := by linarith [hθ_le_pi i, hθ_nonneg j]
              refine hP_bound_of_gap hpos (by linarith [Real.pi_pos])
                (by exact_mod_cast (show 0 < k - j by omega)) ?_
              rwa [min_eq_left (by linarith)]
          _ ≤ ∑ r ∈ Icc 1 n, (1 / 6 : ℝ) ^ 4 / (r : ℝ) ^ 4 := by
              have hinj : Set.InjOn (fun j : ℕ => k - j) ((range k).filter (· < i)) := by
                intro a ha b hb h
                dsimp only at h
                have ha' := mem_range.1 (mem_filter.1 ha).1
                have hb' := mem_range.1 (mem_filter.1 hb).1; omega
              rw [← sum_image (f := fun r : ℕ => (1 / 6 : ℝ) ^ 4 / (r : ℝ) ^ 4) hinj]
              refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun _ _ _ => by positivity)
              obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
              have hjk := mem_range.1 (mem_filter.1 hj).1
              exact mem_Icc.2 ⟨by omega, by omega⟩
          _ = (1 / 6 : ℝ) ^ 4 * ∑ r ∈ Icc 1 n, (1 : ℝ) / (r : ℝ) ^ 4 := by
              rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
          _ ≤ (1 / 6 : ℝ) ^ 4 * 2 :=
              mul_le_mul_of_nonneg_left (sum_inv_pow_four_le_two n) (by positivity)
          _ = 2 * (1 / 6 : ℝ) ^ 4 := by ring
    have hhi : ∑ j ∈ (range k).filter (i < ·), P.eval (Real.cos (θ i - θ j)) ≤
        2 * (1 / 6 : ℝ) ^ 4 := by
      calc ∑ j ∈ (range k).filter (i < ·), P.eval (Real.cos (θ i - θ j))
          = ∑ j ∈ (range k).filter (i < ·), P.eval (Real.cos (θ j - θ i)) :=
            sum_congr rfl fun j _ => by rw [← Real.cos_neg]; congr 2; ring
        _ ≤ ∑ j ∈ (range k).filter (i < ·), (1 / 6 : ℝ) ^ 4 / ((j - i : ℕ) : ℝ) ^ 4 := by
            refine sum_le_sum fun j hj => ?_
            have hjk : j < k := mem_range.1 (mem_filter.1 hj).1
            have hij : i < j := (mem_filter.1 hj).2
            have hgap := hθ_gap hij hjk.le
            have hpos : 0 < θ j - θ i := lt_of_lt_of_le (by
              have : (0 : ℝ) < ((j - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < j - i by omega)
              exact div_pos this hS_pos) hgap
            have hltpi : θ j - θ i ≤ Real.pi := by linarith [hθ_le_pi j, hθ_nonneg i]
            refine hP_bound_of_gap hpos (by linarith [Real.pi_pos])
              (by exact_mod_cast (show 0 < j - i by omega)) ?_
            rwa [min_eq_left (by linarith)]
        _ ≤ ∑ r ∈ Icc 1 n, (1 / 6 : ℝ) ^ 4 / (r : ℝ) ^ 4 := by
            have hinj : Set.InjOn (fun j : ℕ => j - i) ((range k).filter (i < ·)) := by
              intro a ha b hb h
              dsimp only at h
              have ha' := (mem_filter.1 ha).2; have hb' := (mem_filter.1 hb).2; omega
            rw [← sum_image (f := fun r : ℕ => (1 / 6 : ℝ) ^ 4 / (r : ℝ) ^ 4) hinj]
            refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun _ _ _ => by positivity)
            obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
            have hjk := mem_range.1 (mem_filter.1 hj).1
            have hij := (mem_filter.1 hj).2
            exact mem_Icc.2 ⟨by omega, by omega⟩
        _ = (1 / 6 : ℝ) ^ 4 * ∑ r ∈ Icc 1 n, (1 : ℝ) / (r : ℝ) ^ 4 := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ (1 / 6 : ℝ) ^ 4 * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_pow_four_le_two n) (by positivity)
        _ = 2 * (1 / 6 : ℝ) ^ 4 := by ring
    linarith
  have hmirrorSum (i : ℕ) (_hi : i ≤ n) :
      ∑ j ∈ Ioo 0 k, P.eval (Real.cos (θ i + θ j)) ≤ 3 * (1 / 6 : ℝ) ^ 4 := by
    have hsplit : Ioo 0 k =
        ((Ioo 0 k).filter fun j => θ i + θ j ≤ Real.pi) ∪
        ((Ioo 0 k).filter fun j => ¬(θ i + θ j ≤ Real.pi)) := by
      ext j; simp only [mem_union, mem_filter]; tauto
    have hdisj : Disjoint ((Ioo 0 k).filter fun j => θ i + θ j ≤ Real.pi)
        ((Ioo 0 k).filter fun j => ¬(θ i + θ j ≤ Real.pi)) :=
      Finset.disjoint_left.2 fun _ h1 h2 => (mem_filter.1 h2).2 (mem_filter.1 h1).2
    rw [hsplit, sum_union hdisj]
    have hle_pi : ∑ j ∈ (Ioo 0 k).filter (fun j => θ i + θ j ≤ Real.pi),
        P.eval (Real.cos (θ i + θ j)) ≤ 2 * (1 / 6 : ℝ) ^ 4 := by
      calc ∑ j ∈ (Ioo 0 k).filter (fun j => θ i + θ j ≤ Real.pi), P.eval (Real.cos (θ i + θ j))
          ≤ ∑ j ∈ (Ioo 0 k).filter (fun j => θ i + θ j ≤ Real.pi),
              (1 / 6 : ℝ) ^ 4 / (j : ℝ) ^ 4 := by
            refine sum_le_sum fun j hj => ?_
            have hj0 : 0 < j := (mem_Ioo.1 (mem_filter.1 hj).1).1
            have hjk : j < k := (mem_Ioo.1 (mem_filter.1 hj).1).2
            have hsum_le : θ i + θ j ≤ Real.pi := (mem_filter.1 hj).2
            have hgap0 := hθ_gap hj0 hjk.le
            rw [hθ_zero, sub_zero, Nat.sub_zero] at hgap0
            have hgap : (j : ℝ) / (S : ℝ) ≤ θ i + θ j := by linarith [hθ_nonneg i]
            have hpos : 0 < θ i + θ j :=
              lt_of_lt_of_le (div_pos (by exact_mod_cast hj0) hS_pos) hgap
            refine hP_bound_of_gap hpos (by linarith [Real.pi_pos]) (by exact_mod_cast hj0) ?_
            rwa [min_eq_left (by linarith)]
        _ ≤ ∑ r ∈ Icc 1 n, (1 / 6 : ℝ) ^ 4 / (r : ℝ) ^ 4 :=
            sum_le_sum_of_subset_of_nonneg (fun j hj => by
              have h1 := mem_Ioo.1 (mem_filter.1 hj).1
              exact mem_Icc.2 ⟨by omega, by omega⟩) (fun _ _ _ => by positivity)
        _ = (1 / 6 : ℝ) ^ 4 * ∑ r ∈ Icc 1 n, (1 : ℝ) / (r : ℝ) ^ 4 := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ (1 / 6 : ℝ) ^ 4 * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_pow_four_le_two n) (by positivity)
        _ = 2 * (1 / 6 : ℝ) ^ 4 := by ring
    have hgt_pi : ∑ j ∈ (Ioo 0 k).filter (fun j => ¬(θ i + θ j ≤ Real.pi)),
        P.eval (Real.cos (θ i + θ j)) ≤ (1 / 6 : ℝ) ^ 4 := by
      have hterm : ∀ j ∈ (Ioo 0 k).filter (fun j => ¬(θ i + θ j ≤ Real.pi)),
          P.eval (Real.cos (θ i + θ j)) ≤ (1 / 6 : ℝ) ^ 4 / (S : ℝ) ^ 4 := by
        intro j hj
        have hjk : j < k := (mem_Ioo.1 (mem_filter.1 hj).1).2
        have hgt : Real.pi < θ i + θ j := lt_of_not_ge (mem_filter.1 hj).2
        have hupper : θ i + θ j ≤ 3 * Real.pi / 2 := by
          linarith [hθ_le_pi i, hθ_half_pi hjk.le]
        have h2pi_sub : Real.pi / 2 ≤ 2 * Real.pi - (θ i + θ j) := by linarith
        have hmin_ge : 1 ≤ min (θ i + θ j) (2 * Real.pi - (θ i + θ j)) := by
          rw [min_eq_right (by linarith)]
          linarith [Real.pi_gt_three]
        refine hP_bound_of_gap (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hS_pos ?_
        rwa [div_self hS_pos.ne']
      calc ∑ j ∈ (Ioo 0 k).filter (fun j => ¬(θ i + θ j ≤ Real.pi)), P.eval (Real.cos (θ i + θ j))
          ≤ ∑ _j ∈ (Ioo 0 k).filter (fun j => ¬(θ i + θ j ≤ Real.pi)),
              (1 / 6 : ℝ) ^ 4 / (S : ℝ) ^ 4 := sum_le_sum hterm
        _ = (((Ioo 0 k).filter (fun j => ¬(θ i + θ j ≤ Real.pi))).card : ℝ) *
              ((1 / 6 : ℝ) ^ 4 / (S : ℝ) ^ 4) := by simp
        _ ≤ (k : ℝ) * ((1 / 6 : ℝ) ^ 4 / (S : ℝ) ^ 4) := by
            gcongr
            have hsub : ((Ioo 0 k).filter (fun j => ¬(θ i + θ j ≤ Real.pi))).card ≤ k :=
              (card_filter_le _ _).trans (by simp)
            exact_mod_cast hsub
        _ ≤ (S : ℝ) ^ 4 * ((1 / 6 : ℝ) ^ 4 / (S : ℝ) ^ 4) := by
            gcongr
            have hk_le_S2 : (k : ℝ) ≤ (S : ℝ) ^ 2 := by
              have h1 : (k : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
                have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
                have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                nlinarith
              exact h1.trans hS_sq
            have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
            have hS2_le : (S : ℝ) ^ 2 ≤ (S : ℝ) ^ 4 := by
              have : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
              nlinarith [sq_nonneg (S : ℝ)]
            linarith
        _ = (1 / 6 : ℝ) ^ 4 := by field_simp [hS_pos.ne']
    linarith
  have hbump_spec (j : ℕ) : ∃ B : ℝ[X], B.natDegree ≤ 4 * m ∧
      ∀ θ_arg : ℝ, B.eval (Real.cos θ_arg) =
        if j = 0 ∨ j = n then P.eval (Real.cos (θ_arg - θ j))
        else P.eval (Real.cos (θ_arg - θ j)) + P.eval (Real.cos (θ_arg + θ j)) := by
    by_cases h0 : j = 0
    · refine ⟨P, hP_deg, fun θ_arg => ?_⟩
      simp [h0, hθ_zero]
    · by_cases hn : j = n
      · refine ⟨P.comp (-X), ?_, fun θ_arg => ?_⟩
        · refine natDegree_comp_le.trans ?_
          have hneg : (-X : ℝ[X]).natDegree ≤ 1 := by simp
          calc P.natDegree * (-X : ℝ[X]).natDegree ≤ 4 * m * 1 := Nat.mul_le_mul hP_deg hneg
            _ = 4 * m := mul_one _
        · simp only [hn, or_true, ↓reduceIte, eval_comp, eval_neg, eval_X, hθ_n,
            Real.cos_sub_pi]
      · obtain ⟨Q, hQ_deg, hQ_eval⟩ := exists_sym_bump_poly P (θ j)
        refine ⟨Q, hQ_deg.trans hP_deg, fun θ_arg => ?_⟩
        simp [h0, hn, hQ_eval θ_arg]
  choose bump hbump_deg hbump_eval using hbump_spec
  let Δ (j : ℕ) : ℝ := bitVal ℝ (symProfile f j) - bitVal ℝ c₀
  have hΔ_abs (j : ℕ) : |Δ j| ≤ 1 := by
    dsimp only [Δ]
    cases symProfile f j <;> cases c₀ <;> norm_num
  let Q_cos : ℝ[X] :=
    C (bitVal ℝ c₀) +
      ∑ j ∈ range k, C (Δ j) * bump j +
      ∑ j ∈ Ioc (n - k) n, C (Δ j) * bump j
  have hQ_deg : Q_cos.natDegree ≤ 4 * m := by
    refine (natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le (by simp) ?_)) ?_)
    · refine (natDegree_sum_le _ _).trans ((Finset.fold_max_le (4 * m)).2 ⟨Nat.zero_le _, ?_⟩)
      intro j _
      exact (natDegree_C_mul_le _ _).trans (hbump_deg j)
    · refine (natDegree_sum_le _ _).trans ((Finset.fold_max_le (4 * m)).2 ⟨Nat.zero_le _, ?_⟩)
      intro j _
      exact (natDegree_C_mul_le _ _).trans (hbump_deg j)
  let lin : ℝ[X] := 1 - C (2 / (n : ℝ)) * X
  have hlin_deg : lin.natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  let Q_w : ℝ[X] := Q_cos.comp lin
  have hQw_deg : Q_w.natDegree ≤ 4 * m := by
    refine natDegree_comp_le.trans ?_
    calc Q_cos.natDegree * lin.natDegree ≤ 4 * m * 1 := Nat.mul_le_mul hQ_deg hlin_deg
      _ = 4 * m := mul_one _
  have hQw_eval (w : ℕ) (hw : w ≤ n) : Q_w.eval (w : ℝ) = Q_cos.eval (Real.cos (θ w)) := by
    simp only [Q_w, eval_comp, lin, eval_sub, eval_one, eval_mul, eval_C, eval_X, hcos_θ w hw]
    ring_nf
  have hp_mem : (fun x : BitString n => Q_w.eval (weight x : ℝ)) ∈ lowDegree ℝ (Fin n) (4 * m) :=
    lowDegree_mono hQw_deg (eval_weight_mem_lowDegree Q_w)
  refine approxDegree_le_of_mem_lowDegree (show (fun x => Q_w.eval (weight x : ℝ)) ∈
      lowDegree ℝ (Fin n) (48 * S) from by
      simpa only [m, show 4 * (12 * S) = 48 * S by ring] using hp_mem) ?_
  intro x
  set i := weight x
  have hi : i ≤ n := weight_le_length x
  rw [hf.eval_eq_symProfile x, hQw_eval i hi]
  have hdiag (j : ℕ) : (bump j).eval (Real.cos (θ j)) =
      1 + if j = 0 ∨ j = n then 0 else P.eval (Real.cos (θ j + θ j)) := by
    rw [hbump_eval j (θ j), sub_self, Real.cos_zero]
    have hP1 : P.eval 1 = 1 := by simp [P, eval_dirichletPoly_one]
    split_ifs <;> simp [hP1]
  have hoff (j : ℕ) (_hji : j ≠ i) : |(bump j).eval (Real.cos (θ i))| =
      P.eval (Real.cos (θ i - θ j)) +
        if j = 0 ∨ j = n then 0 else P.eval (Real.cos (θ i + θ j)) := by
    rw [hbump_eval j (θ i)]
    split_ifs
    · rw [add_zero, abs_of_nonneg (hP_nonneg _)]
    · rw [abs_of_nonneg (add_nonneg (hP_nonneg _) (hP_nonneg _))]
  have hupper_diff :
      ∑ j ∈ (Ioc (n - k) n).erase i, P.eval (Real.cos (θ i - θ j)) ≤ 4 * (1 / 6 : ℝ) ^ 4 := by
    have hbij : ∑ j ∈ (Ioc (n - k) n).erase i, P.eval (Real.cos (θ i - θ j)) =
        ∑ j' ∈ (range k).erase (n - i), P.eval (Real.cos (θ (n - i) - θ j')) := by
      refine sum_bij (fun j _ => n - j) (fun j hj => ?_) (fun a ha b hb h => ?_)
        (fun j' hj' => ?_) (fun j hj => ?_)
      · rw [mem_erase, mem_Ioc] at hj; rw [mem_erase, mem_range]; omega
      · rw [mem_erase, mem_Ioc] at ha hb; omega
      · rw [mem_erase, mem_range] at hj'
        exact ⟨n - j', mem_erase.2 ⟨by omega, mem_Ioc.2 ⟨by omega, by omega⟩⟩, by omega⟩
      · rw [mem_erase, mem_Ioc] at hj
        have h1 : θ i - θ j = -(θ (n - i) - θ (n - j)) := by
          rw [hθ_sym i hi, hθ_sym j hj.2.2]; ring
        rw [h1, Real.cos_neg]
    rw [hbij]
    exact hdiffSum (n - i) (by omega)
  have hupper_mirror :
      ∑ j ∈ Ioo (n - k) n, P.eval (Real.cos (θ i + θ j)) ≤ 3 * (1 / 6 : ℝ) ^ 4 := by
    have hbij : ∑ j ∈ Ioo (n - k) n, P.eval (Real.cos (θ i + θ j)) =
        ∑ j' ∈ Ioo 0 k, P.eval (Real.cos (θ (n - i) + θ j')) := by
      refine sum_bij (fun j _ => n - j) (fun j hj => ?_) (fun a ha b hb h => ?_)
        (fun j' hj' => ?_) (fun j hj => ?_)
      · rw [mem_Ioo] at hj ⊢; omega
      · rw [mem_Ioo] at ha hb; omega
      · rw [mem_Ioo] at hj'; exact ⟨n - j', mem_Ioo.2 ⟨by omega, by omega⟩, by omega⟩
      · rw [mem_Ioo] at hj
        have h1 : θ i + θ j = 2 * Real.pi - (θ (n - i) + θ (n - j)) := by
          rw [hθ_sym i hi, hθ_sym j hj.2.le]; ring
        rw [h1, Real.cos_two_pi_sub]
    rw [hbij]
    exact hmirrorSum (n - i) (by omega)
  set T_lo := range k
  set T_hi := Ioc (n - k) n
  have hT_disj : Disjoint T_lo T_hi := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [mem_range] at hj1; rw [mem_Ioc] at hj2; omega
  have hQ_val : Q_cos.eval (Real.cos (θ i)) - bitVal ℝ (symProfile f i) =
      (∑ j ∈ T_lo ∪ T_hi, Δ j * (bump j).eval (Real.cos (θ i))) - Δ i := by
    simp only [Q_cos, eval_add, eval_C, eval_finsetSum, eval_mul, sum_union hT_disj, Δ]
    ring
  have herr_le : |Q_cos.eval (Real.cos (θ i)) - bitVal ℝ (symProfile f i)| ≤
      (∑ j ∈ T_lo.erase i, P.eval (Real.cos (θ i - θ j))) +
      (∑ j ∈ Ioo 0 k, P.eval (Real.cos (θ i + θ j))) +
      (∑ j ∈ T_hi.erase i, P.eval (Real.cos (θ i - θ j))) +
      (∑ j ∈ Ioo (n - k) n, P.eval (Real.cos (θ i + θ j))) := by
    rw [hQ_val]
    have hsplit_union : (∑ j ∈ T_lo ∪ T_hi, Δ j * (bump j).eval (Real.cos (θ i))) - Δ i =
        (∑ j ∈ (T_lo ∪ T_hi).erase i, Δ j * (bump j).eval (Real.cos (θ i))) +
          (if i ∈ T_lo ∪ T_hi then
            Δ i * (if i = 0 ∨ i = n then 0 else P.eval (Real.cos (θ i + θ i)))
           else 0) := by
      by_cases hi_mem : i ∈ T_lo ∪ T_hi
      · rw [← add_sum_erase _ _ hi_mem, hdiag i]
        simp only [hi_mem, ↓reduceIte]; ring
      · have hΔ0 : Δ i = 0 := by
          have hni1 : ¬(i < k) := fun h => hi_mem (mem_union_left _ (mem_range.2 h))
          have hni2 : ¬(n - k < i) := fun h => hi_mem (mem_union_right _ (mem_Ioc.2 ⟨h, hi⟩))
          simp only [Δ, hconst i (by omega) (by omega), sub_self]
        rw [erase_eq_of_notMem hi_mem]
        simp only [hi_mem, ↓reduceIte, hΔ0, sub_zero, add_zero]
    rw [hsplit_union]
    have herase_union : (T_lo ∪ T_hi).erase i = T_lo.erase i ∪ T_hi.erase i := by
      ext j; simp only [mem_erase, mem_union]; tauto
    have herase_disj : Disjoint (T_lo.erase i) (T_hi.erase i) :=
      hT_disj.mono (erase_subset _ _) (erase_subset _ _)
    have hbound_erase :
        |∑ j ∈ (T_lo ∪ T_hi).erase i, Δ j * (bump j).eval (Real.cos (θ i))| ≤
          (∑ j ∈ T_lo.erase i,
            (P.eval (Real.cos (θ i - θ j)) +
              if j = 0 ∨ j = n then 0 else P.eval (Real.cos (θ i + θ j)))) +
          (∑ j ∈ T_hi.erase i,
            (P.eval (Real.cos (θ i - θ j)) +
              if j = 0 ∨ j = n then 0 else P.eval (Real.cos (θ i + θ j)))) := by
      calc |∑ j ∈ (T_lo ∪ T_hi).erase i, Δ j * (bump j).eval (Real.cos (θ i))|
          ≤ ∑ j ∈ (T_lo ∪ T_hi).erase i, |Δ j * (bump j).eval (Real.cos (θ i))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ (T_lo ∪ T_hi).erase i, |(bump j).eval (Real.cos (θ i))| := by
            refine sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right (hΔ_abs j) (abs_nonneg _)).trans_eq (one_mul _)
        _ = ∑ j ∈ (T_lo ∪ T_hi).erase i,
              (P.eval (Real.cos (θ i - θ j)) +
                if j = 0 ∨ j = n then 0 else P.eval (Real.cos (θ i + θ j))) :=
            sum_congr rfl fun j hj => hoff j (mem_erase.1 hj).1
        _ = _ := by rw [herase_union, sum_union herase_disj]
    have hbound_diag :
        |if i ∈ T_lo ∪ T_hi then
            Δ i * (if i = 0 ∨ i = n then 0 else P.eval (Real.cos (θ i + θ i)))
         else 0| ≤
        if i ∈ T_lo ∪ T_hi then
          (if i = 0 ∨ i = n then 0 else P.eval (Real.cos (θ i + θ i)))
        else 0 := by
      split_ifs with h1 h2
      · simp
      · rw [abs_mul, abs_of_nonneg (hP_nonneg _)]
        exact (mul_le_mul_of_nonneg_right (hΔ_abs i) (hP_nonneg _)).trans_eq (one_mul _)
      · simp
    have hlo_mirror :
        (∑ j ∈ T_lo.erase i, if j = 0 ∨ j = n then 0 else P.eval (Real.cos (θ i + θ j))) +
          (if i ∈ T_lo then (if i = 0 ∨ i = n then 0 else P.eval (Real.cos (θ i + θ i))) else 0) =
        ∑ j ∈ Ioo 0 k, P.eval (Real.cos (θ i + θ j)) := by
      have hfull :
          (∑ j ∈ T_lo.erase i, if j = 0 ∨ j = n then 0 else P.eval (Real.cos (θ i + θ j))) +
            (if i ∈ T_lo then (if i = 0 ∨ i = n then 0 else P.eval (Real.cos (θ i + θ i))) else 0) =
          ∑ j ∈ T_lo, if j = 0 ∨ j = n then 0 else P.eval (Real.cos (θ i + θ j)) := by
        by_cases hi_lo : i ∈ T_lo
        · rw [← add_sum_erase _ _ hi_lo]; simp [hi_lo, add_comm]
        · rw [erase_eq_of_notMem hi_lo]; simp [hi_lo]
      rw [hfull]
      have hTlo : T_lo = insert 0 (Ioo 0 k) := by
        ext j; simp only [T_lo, mem_range, mem_insert, mem_Ioo]; omega
      rw [hTlo, sum_insert (by simp)]
      simp only [true_or, ↓reduceIte, zero_add]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_Ioo.1 hj
      have hne : ¬(j = 0 ∨ j = n) := by omega
      simp [hne]
    have hhi_mirror :
        (∑ j ∈ T_hi.erase i, if j = 0 ∨ j = n then 0 else P.eval (Real.cos (θ i + θ j))) +
          (if i ∈ T_hi then (if i = 0 ∨ i = n then 0 else P.eval (Real.cos (θ i + θ i))) else 0) =
        ∑ j ∈ Ioo (n - k) n, P.eval (Real.cos (θ i + θ j)) := by
      have hfull :
          (∑ j ∈ T_hi.erase i, if j = 0 ∨ j = n then 0 else P.eval (Real.cos (θ i + θ j))) +
            (if i ∈ T_hi then (if i = 0 ∨ i = n then 0 else P.eval (Real.cos (θ i + θ i))) else 0) =
          ∑ j ∈ T_hi, if j = 0 ∨ j = n then 0 else P.eval (Real.cos (θ i + θ j)) := by
        by_cases hi_hi : i ∈ T_hi
        · rw [← add_sum_erase _ _ hi_hi]; simp [hi_hi, add_comm]
        · rw [erase_eq_of_notMem hi_hi]; simp [hi_hi]
      rw [hfull]
      have hThi : T_hi = insert n (Ioo (n - k) n) := by
        ext j; simp only [T_hi, mem_Ioc, mem_insert, mem_Ioo]; omega
      rw [hThi, sum_insert (by simp)]
      simp only [or_true, ↓reduceIte, zero_add]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_Ioo.1 hj
      have hne : ¬(j = 0 ∨ j = n) := by omega
      simp [hne]
    have hsplit_diag :
        (if i ∈ T_lo ∪ T_hi then
          (if i = 0 ∨ i = n then 0 else P.eval (Real.cos (θ i + θ i))) else 0) =
        (if i ∈ T_lo then (if i = 0 ∨ i = n then 0 else P.eval (Real.cos (θ i + θ i))) else 0) +
        (if i ∈ T_hi then (if i = 0 ∨ i = n then 0 else P.eval (Real.cos (θ i + θ i))) else 0) := by
      by_cases h1 : i ∈ T_lo
      · have h2 : i ∉ T_hi := Finset.disjoint_left.1 hT_disj h1
        simp [h1, h2]
      · by_cases h2 : i ∈ T_hi <;> simp [h1, h2]
    have habs := (abs_add_le _ _).trans (add_le_add hbound_erase hbound_diag)
    simp only [sum_add_distrib] at habs
    linarith [habs, hsplit_diag, hlo_mirror, hhi_mirror]
  have htot := hdiffSum i hi
  have hmir := hmirrorSum i hi
  push_cast
  linarith

end Papers.arxiv_2407_08385
