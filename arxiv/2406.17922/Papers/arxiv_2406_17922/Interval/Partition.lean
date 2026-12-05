/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Dmitrii Sheptunov, Xin Geng,
   "On induced L-infinity action of diffeomorphisms on Cochains", arXiv:2406.17922,
   https://arxiv.org/abs/2406.17922, DOI: https://doi.org/10.1016/j.geomphys.2025.105723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Homology.LinearContraction
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_17922.Interval.Forms

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.IntervalIntegral

/-!
# Simplicial Partitions, Cochain Contraction, and Lagrange Witness on `[0, 1]`

Formalization of the simplicial partitions, cochain spaces, Lagrange interpolation witnesses,
homotopy retraction, and `TauCeti.LinearSpecialContraction` of Section 3 (`Interval`,
Eqs. (26)–(43)) of Andrey Losev, Dmitrii Sheptunov, and Xin Geng, *On induced L-infinity action of
diffeomorphisms on Cochains* (`arXiv:2406.17922`).

## Main declarations

* `Papers.arxiv_2406_17922.Interval.Cochains`,
  `Papers.arxiv_2406_17922.Interval.cochainDiff`,
  `Papers.arxiv_2406_17922.Interval.cochainD`,
  `Papers.arxiv_2406_17922.Interval.cochainD_comp_cochainD`:
  cellular cochains and coboundary operator on an `n`-interval partition.
* `Papers.arxiv_2406_17922.Interval.IntervalPartition`: smooth simplicial partition of `[0, 1]`
  with dual basis forms `alpha` and `beta` (Eqs. (26)–(29)).
* `Papers.arxiv_2406_17922.Interval.IntervalPartition.pairBeta_beta`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.pairAlpha_alpha`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.pairAlpha_beta`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.pairBeta_alpha`:
  duality pairings (Eqs. (28)–(29)).
* `Papers.arxiv_2406_17922.Interval.IntervalPartition.ofGrid`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.lagrange`: general and uniform-grid
  Lagrange interpolation partitions for all `n ≥ 1`.
* `Papers.arxiv_2406_17922.Interval.IntervalPartition.projZ`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.inclZ`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.homotopy`,
  `Papers.arxiv_2406_17922.Interval.IntervalPartition.intervalContraction`: homotopy retraction
  (Eqs. (32)–(42)) and `TauCeti.LinearSpecialContraction`.
* `Papers.arxiv_2406_17922.Interval.IntervalPartition.homotopy_comp_lieDeriv_comp_homotopy`:
  vanishing of terms with two or more `h` factors in the induced action (Eq. (43)).

## Source correspondence

Corresponds to Eqs. (26)–(43) in Section 3 (`Interval`) of `arXiv:2406.17922`:
* Eqs. (26)–(29): `Cochains`, `IntervalPartition`, `alpha`, `beta`, `pairBeta_beta`,
  `pairAlpha_alpha`, `ofGrid`, `lagrange`.
* Eqs. (30)–(34): `inclZ`, `projZ`, `homotopy1`, `homotopy`.
* Eqs. (35)–(42): `homotopy1_d0`, `d0_homotopy1`,
  `intervalD_comp_homotopy_add_homotopy_comp_intervalD`, `intervalContraction`.
* Eq. (43): `homotopy_comp_lieDeriv_comp_homotopy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace Papers.arxiv_2406_17922.Interval

/-! ### 1. Cellular cochains and simplicial partitions of `[0, 1]` -/

/-- Cellular cochains on the `n`-interval partition (Eq. (26)): pairs `(φ, ψ)` with `0`-cochains
`φ : Fin (n + 1) → ℝ` and `1`-cochains `ψ : Fin n → ℝ`. -/
abbrev Cochains (n : ℕ) : Type := (Fin (n + 1) → ℝ) × (Fin n → ℝ)

/-- Coboundary operator `d_Z : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ)`,
`(d_Z φ) j = φ_{j+1} - φ_j`. -/
def cochainDiff (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun φ j := φ j.succ - φ j.castSucc
  map_add' _ _ := by ext j; simp; ring
  map_smul' _ _ := by ext j; simp; ring

/-- Total differential `d_Z : Cochains n →ₗ[ℝ] Cochains n` sending `(φ, ψ) ↦ (0, d_Z φ)`. -/
def cochainD (n : ℕ) : Cochains n →ₗ[ℝ] Cochains n where
  toFun c := (0, cochainDiff n c.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem cochainD_apply {n : ℕ} (c : Cochains n) :
    cochainD n c = (0, fun j : Fin n ↦ c.1 j.succ - c.1 j.castSucc) := rfl

/-- The cochain differential squares to zero (`d_Z ∘ d_Z = 0`). -/
@[simp] theorem cochainD_comp_cochainD (n : ℕ) : cochainD n ∘ₗ cochainD n = 0 :=
  LinearMap.ext fun _ ↦ Prod.ext rfl (funext fun j ↦ by simp)

/-- A smooth simplicial partition of `[0, 1]` with `n + 1` nodes `0 = t₀ < t₁ < ⋯ < tₙ = 1`
and `n` dual `0`-form basis functions `α₁, …, αₙ` (`α k` represents `α_{k+1}`) satisfying
`α_{k+1}(tᵢ) = δ_{k+1}^i` (Eqs. (26)–(29)). -/
@[ext]
structure IntervalPartition (n : ℕ) where
  /-- Partition nodes `t₀ < t₁ < ⋯ < tₙ` in `[0, 1]`. -/
  t : Fin (n + 1) → ℝ
  /-- Strict monotonicity of the partition nodes. -/
  t_strictMono : StrictMono t
  /-- Left endpoint `t₀ = 0`. -/
  t_zero : t 0 = 0
  /-- Right endpoint `tₙ = 1`. -/
  t_last : t (Fin.last n) = 1
  /-- Basis functions `α₁, …, αₙ` indexed by `Fin n`. -/
  α : Fin n → ℝ → ℝ
  /-- Smoothness of each basis function `αₖ`. -/
  α_contDiff : ∀ k : Fin n, ContDiff ℝ ⊤ (α k)
  /-- Nodal Kronecker delta property `α_{k+1}(tᵢ) = δ_{k+1}^i`. -/
  α_eval : ∀ (k : Fin n) (i : Fin (n + 1)), α k (t i) = if k.succ = i then 1 else 0

/-- Antiderivative `t ↦ ∫₀^t f(τ) dτ` of a `C^⊤` function is `C^⊤`. -/
theorem contDiff_primitive_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, f τ) := by
  rw [contDiff_omega_iff_analyticOnNhd]
  intro c _
  let L : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ t • ContinuousLinearMap.id ℝ ℝ
  have hL_norm : ∀ᵐ t, t ∈ Ι (0 : ℝ) 1 → ‖L t‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [show ‖L t‖ = |t| by simp [L, norm_smul, ContinuousLinearMap.norm_id], abs_of_pos ht.1]
    exact ht.2
  have han_prod : AnalyticAt ℝ
      (fun z ↦ (∫ τ in (0 : ℝ)..c, f τ) +
        (z - c) * ∫ t in (0 : ℝ)..1, f (c + L t (z - c))) c :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul
      ((hf.analyticOnNhd c (mem_univ c)).intervalIntegral_comp
        (continuous_id.smul continuous_const).aestronglyMeasurable hL_norm))
  refine han_prod.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hL : (fun t ↦ f (c + L t (z - c))) = fun t ↦ f (c + (z - c) * t) := by
    ext t; simp [L, mul_comm]
  have heq : (z - c) * ∫ t in (0 : ℝ)..1, f (c + L t (z - c)) = ∫ τ in c..z, f τ := by
    rw [hL, ← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul]; simp
  rw [heq]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hf.continuous.intervalIntegrable 0 c) (hf.continuous.intervalIntegrable c z)

private lemma fin_sum_Iic_sub {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin n) :
    (∑ j : Fin n with j ≤ k, (f j.succ - f j.castSucc)) = f k.succ - f 0 := by
  suffices h : ∀ m : ℕ, ∀ (hm : m < n),
      (∑ j : Fin n with j.val ≤ m, (f j.succ - f j.castSucc)) = f ⟨m + 1, by omega⟩ - f 0 by
    have heq : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = k.succ := Fin.ext rfl
    simpa only [Fin.le_def, heq] using h k.val k.isLt
  intro m hm
  induction m with
  | zero =>
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · rfl
    · intro j hj hne
      simp only [Finset.mem_filter, Nat.le_zero] at hj
      exact absurd (Fin.ext hj.2) hne
    · intro hmem
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨0, hm⟩ : Fin n), Nat.le_refl 0⟩) hmem
  | succ m ih =>
    have hsplit : (Finset.univ.filter fun j : Fin n ↦ j.val ≤ m + 1) =
        insert ⟨m + 1, hm⟩ (Finset.univ.filter fun j : Fin n ↦ j.val ≤ m) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : (⟨m + 1, hm⟩ : Fin n) ∉ Finset.univ.filter fun j : Fin n ↦ j.val ≤ m := by simp
    rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
    have hcast : ((⟨m + 1, hm⟩ : Fin n).castSucc : Fin (n + 1)) = ⟨m + 1, by omega⟩ := rfl
    have hsucc : ((⟨m + 1, hm⟩ : Fin n).succ : Fin (n + 1)) = ⟨m + 2, by omega⟩ := rfl
    rw [hcast, hsucc]; ring

private lemma sum_Ici_mul_swap {n : ℕ} (a b : Fin n → ℝ) :
    (∑ j : Fin n, a j * ∑ k ∈ Finset.Ici j, b k) =
      ∑ k : Fin n, b k * ∑ j : Fin n with j ≤ k, a j := by
  have h1 (j : Fin n) : (∑ k ∈ Finset.Ici j, b k) = ∑ k : Fin n, if j ≤ k then b k else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext k; simp
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

namespace IntervalPartition

/-- Every `IntervalPartition n` necessarily has `1 ≤ n` (since `t₀ = 0 ≠ 1 = tₙ`). -/
lemma one_le {n : ℕ} (P : IntervalPartition n) : 1 ≤ n := by
  by_contra h
  have hn : n = 0 := by omega
  subst hn
  have h01 : (0 : ℝ) = 1 := by simpa [P.t_zero, Fin.last] using P.t_last
  norm_num at h01

/-- Node monotonicity on adjacent intervals `t_i ≤ t_{i+1}`. -/
lemma t_le_succ {n : ℕ} (P : IntervalPartition n) (i : Fin n) :
    P.t i.castSucc ≤ P.t i.succ := (P.t_strictMono (i.castSucc_lt_succ)).le

/-- The `0`-th basis scalar function `α₀(t) = 1 - ∑_{k=1}^n α_k(t)`. -/
def alpha0Fun {n : ℕ} (P : IntervalPartition n) : ℝ → ℝ := fun x ↦ 1 - ∑ k : Fin n, P.α k x

/-- All `n + 1` basis scalar functions `α₀, α₁, …, αₙ` on `ℝ`. -/
def alphaFun {n : ℕ} (P : IntervalPartition n) (j : Fin (n + 1)) : ℝ → ℝ :=
  Fin.cases P.alpha0Fun P.α j

theorem contDiff_alpha0Fun {n : ℕ} (P : IntervalPartition n) : ContDiff ℝ ⊤ P.alpha0Fun :=
  contDiff_const.sub (ContDiff.sum fun k _ ↦ P.α_contDiff k)

theorem contDiff_alphaFun {n : ℕ} (P : IntervalPartition n) (j : Fin (n + 1)) :
    ContDiff ℝ ⊤ (P.alphaFun j) := by
  cases j using Fin.cases with | zero => exact P.contDiff_alpha0Fun | succ k => exact P.α_contDiff k

/-- The dual `0`-form basis `α_j` (`0 ≤ j ≤ n`) as an `IntervalForm0` (Eq. (29)). -/
def alpha {n : ℕ} (P : IntervalPartition n) (j : Fin (n + 1)) : IntervalForm0 :=
  ofScalar0 (P.alphaFun j) (P.contDiff_alphaFun j)

@[simp] theorem toScalar0_alpha {n : ℕ} (P : IntervalPartition n) (j : Fin (n + 1)) :
    toScalar0 (P.alpha j) = P.alphaFun j := toScalar0_ofScalar0 _ _
@[simp] theorem alphaFun_zero {n : ℕ} (P : IntervalPartition n) : P.alphaFun 0 = P.alpha0Fun := rfl
@[simp] theorem alphaFun_succ {n : ℕ} (P : IntervalPartition n) (k : Fin n) :
    P.alphaFun k.succ = P.α k := rfl

/-- Partition of unity: `∑_{j=0}^n α_j(t) = 1` for all `t : ℝ`. -/
@[simp] theorem sum_alphaFun {n : ℕ} (P : IntervalPartition n) (x : ℝ) :
    ∑ j : Fin (n + 1), P.alphaFun j x = 1 := by
  rw [Fin.sum_univ_succ]; simp [alphaFun, alpha0Fun]

/-- Nodal Kronecker property `α_j(t_i) = δ_j^i` for all `0 ≤ i, j ≤ n`. -/
@[simp]
theorem alphaFun_eval {n : ℕ} (P : IntervalPartition n) (j i : Fin (n + 1)) :
    P.alphaFun j (P.t i) = if j = i then 1 else 0 := by
  cases j using Fin.cases with
  | zero =>
    rw [alphaFun_zero, alpha0Fun]; simp only [P.α_eval]
    cases i using Fin.cases with
    | zero =>
      rw [Finset.sum_congr rfl fun k _ ↦ ite_eq_right (Fin.succ_ne_zero k)]; simp
    | succ m =>
      have hsum : (∑ k : Fin n, if k.succ = m.succ then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hk; exact ite_eq_right (Fin.succ_inj.ne.mpr hk)
        · intro hm; exact absurd (Finset.mem_univ m) hm
      rw [hsum, sub_self, ite_eq_right (Fin.succ_ne_zero m).symm]
  | succ k => exact P.α_eval k i

/-- Scalar primitive `∑_{k ≥ j+1} α_k(t)` (`j : Fin n`) of Eq. (27). -/
def betaPrimitive {n : ℕ} (P : IntervalPartition n) (j : Fin n) : ℝ → ℝ :=
  fun x ↦ ∑ k ∈ Finset.Ici j, P.α k x

theorem betaPrimitive_def {n : ℕ} (P : IntervalPartition n) (j : Fin n) (x : ℝ) :
    P.betaPrimitive j x = ∑ k ∈ Finset.Ici j, P.α k x := rfl

theorem contDiff_betaPrimitive {n : ℕ} (P : IntervalPartition n) (j : Fin n) :
    ContDiff ℝ ⊤ (P.betaPrimitive j) := ContDiff.sum fun k _ ↦ P.α_contDiff k

/-- Value of `betaPrimitive j` at any partition node `t_i`. -/
theorem betaPrimitive_eval {n : ℕ} (P : IntervalPartition n) (j : Fin n) (i : Fin (n + 1)) :
    P.betaPrimitive j (P.t i) = if (j : ℕ) < (i : ℕ) then 1 else 0 := by
  simp only [betaPrimitive, P.α_eval]
  cases i using Fin.cases with
  | zero =>
    rw [Finset.sum_congr rfl fun k _ ↦ ite_eq_right (Fin.succ_ne_zero k)]; simp
  | succ m =>
    simp only [Fin.val_succ, Nat.lt_succ_iff]
    by_cases hjm : j ≤ m
    · rw [Finset.sum_eq_single m]
      · simp [show (j : ℕ) ≤ (m : ℕ) from hjm]
      · intro k _ hkm; exact ite_eq_right (Fin.succ_inj.ne.mpr hkm)
      · intro hm; exact absurd (Finset.mem_Ici.mpr hjm) hm
    · have h0 : ∀ k ∈ Finset.Ici j, (if k.succ = m.succ then (1 : ℝ) else 0) = 0 :=
        fun k hk ↦ ite_eq_right fun (h : k.succ = m.succ) ↦
          hjm (Fin.succ_inj.mp h ▸ Finset.mem_Ici.mp hk)
      rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
      have hnot : ¬ (j : ℕ) ≤ (m : ℕ) := fun h ↦ hjm h
      simp [hnot]

/-- At `t₀ = 0`, `betaPrimitive j (0) = 0` for every `j : Fin n`. -/
@[simp] theorem betaPrimitive_zero {n : ℕ} (P : IntervalPartition n) (j : Fin n) :
    P.betaPrimitive j 0 = 0 := by
  conv_lhs => rw [← P.t_zero]
  rw [P.betaPrimitive_eval]; simp

/-- Derivative `ϑ_j(t) = ∑_{k=j+1}^n α'_k(t)` of the primitive `betaPrimitive j`. -/
def theta {n : ℕ} (P : IntervalPartition n) (j : Fin n) : ℝ → ℝ := deriv (P.betaPrimitive j)

theorem theta_def {n : ℕ} (P : IntervalPartition n) (j : Fin n) :
    P.theta j = deriv (P.betaPrimitive j) := rfl

theorem contDiff_theta {n : ℕ} (P : IntervalPartition n) (j : Fin n) :
    ContDiff ℝ ⊤ (P.theta j) := ContDiff.deriv' (n := ⊤) (P.contDiff_betaPrimitive j)

theorem theta_eq_sum_deriv {n : ℕ} (P : IntervalPartition n) (j : Fin n) (x : ℝ) :
    P.theta j x = ∑ k ∈ Finset.Ici j, deriv (P.α k) x :=
  (HasDerivAt.fun_sum fun k _ ↦ ((P.α_contDiff k).differentiable (by simp) x).hasDerivAt).deriv

/-- Dual `1`-form basis `β_j = d(∑_{k=j+1}^n α_k)` (`0 ≤ j < n`) of Eq. (27). -/
def beta {n : ℕ} (P : IntervalPartition n) (j : Fin n) : IntervalForm1 :=
  d0 (ofScalar0 (P.betaPrimitive j) (P.contDiff_betaPrimitive j))

@[simp] theorem toScalar1_beta {n : ℕ} (P : IntervalPartition n) (j : Fin n) :
    toScalar1 (P.beta j) = P.theta j := by simp [beta, theta]

theorem beta_eq_ofScalar1 {n : ℕ} (P : IntervalPartition n) (j : Fin n) :
    P.beta j = ofScalar1 (P.theta j) (P.contDiff_theta j) := by
  rw [← ofScalar1_toScalar1 (P.beta j)]; simp only [toScalar1_beta]

/-- Pairing `⟨α^i, ω⟩` of a `0`-chain `α^i = [t_i]` with `IntervalForms` (zero on `1`-forms). -/
def pairAlpha {n : ℕ} (P : IntervalPartition n) (i : Fin (n + 1)) : IntervalForms →ₗ[ℝ] ℝ where
  toFun ω := toScalar0 ω.1 (P.t i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pairing `⟨β^i, ω⟩ = ∫_{t_i}^{t_{i+1}} ω` of a `1`-chain `[t_i, t_{i+1}]` with
`IntervalForms` (zero on `0`-forms). -/
def pairBeta {n : ℕ} (P : IntervalPartition n) (i : Fin n) : IntervalForms →ₗ[ℝ] ℝ where
  toFun ω := ∫ τ in (P.t i.castSucc)..(P.t i.succ), toScalar1 ω.2 τ
  map_add' ω₁ ω₂ := intervalIntegral.integral_add
    ((contDiff_toScalar1 ω₁.2).continuous.intervalIntegrable _ _)
    ((contDiff_toScalar1 ω₂.2).continuous.intervalIntegrable _ _)
  map_smul' _ _ := intervalIntegral.integral_const_mul _ _

@[simp] theorem pairAlpha_apply {n : ℕ} (P : IntervalPartition n) (i : Fin (n + 1))
    (ω : IntervalForms) : P.pairAlpha i ω = toScalar0 ω.1 (P.t i) := rfl
@[simp] theorem pairBeta_apply {n : ℕ} (P : IntervalPartition n) (i : Fin n) (ω : IntervalForms) :
    P.pairBeta i ω = ∫ τ in (P.t i.castSucc)..(P.t i.succ), toScalar1 ω.2 τ := rfl

/-- Fundamental theorem of calculus for `⟨β^i, d0 g⟩ = g(t_{i+1}) - g(t_i)`. -/
theorem pairBeta_d0 {n : ℕ} (P : IntervalPartition n) (i : Fin n) (g : IntervalForm0) :
    P.pairBeta i (0, d0 g) = toScalar0 g (P.t i.succ) - toScalar0 g (P.t i.castSucc) := by
  simp only [pairBeta_apply, toScalar1_d0]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun x _ ↦ (contDiff_toScalar0 g).differentiable (by simp) x)
    (((contDiff_toScalar0 g).continuous_deriv (by simp)).intervalIntegrable _ _)

/-- Duality pairing `⟨β^i, β_j⟩ = δ_j^i` of Eq. (28). -/
theorem pairBeta_beta {n : ℕ} (P : IntervalPartition n) (i j : Fin n) :
    P.pairBeta i (0, P.beta j) = if i = j then 1 else 0 := by
  have hb : P.pairBeta i (0, P.beta j) =
      P.betaPrimitive j (P.t i.succ) - P.betaPrimitive j (P.t i.castSucc) :=
    P.pairBeta_d0 i (ofScalar0 (P.betaPrimitive j) (P.contDiff_betaPrimitive j))
  rw [hb, P.betaPrimitive_eval, P.betaPrimitive_eval]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
  by_cases hij : i = j
  · subst hij; simp
  · rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h.symm)) with hji | hij'
    · simp [hji.le, hji, hij]
    · simp [not_le.mpr hij', not_lt.mpr hij'.le, hij]

/-- Duality pairing `⟨α^i, α_j⟩ = δ_j^i` of Eqs. (28)–(29). -/
theorem pairAlpha_alpha {n : ℕ} (P : IntervalPartition n) (i j : Fin (n + 1)) :
    P.pairAlpha i (P.alpha j, 0) = if j = i then 1 else 0 := by simp

/-- Cross-pairing `⟨α^i, β_j⟩ = 0` of Eqs. (28)–(29). -/
@[simp] theorem pairAlpha_beta {n : ℕ} (P : IntervalPartition n) (i : Fin (n + 1)) (j : Fin n) :
    P.pairAlpha i (0, P.beta j) = 0 := by simp

/-- Cross-pairing `⟨β^i, α_j⟩ = 0` of Eqs. (28)–(29). -/
theorem pairBeta_alpha {n : ℕ} (P : IntervalPartition n) (i : Fin n) (j : Fin (n + 1)) :
    P.pairBeta i (P.alpha j, 0) = 0 := by simp

/-- General Lagrange-basis partition on any strictly monotone grid `0 = t₀ < ⋯ < tₙ = 1`. -/
def ofGrid {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) : IntervalPartition n where
  t := t
  t_strictMono := ht
  t_zero := ht0
  t_last := ht1
  α k x := (Lagrange.basis (Finset.univ : Finset (Fin (n + 1))) t k.succ).eval x
  α_contDiff k := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using
      (Lagrange.basis (Finset.univ : Finset (Fin (n + 1))) t k.succ).contDiff_aeval
        (R := ℝ) (𝕜 := ℝ) ⊤
  α_eval k i := by
    by_cases hki : k.succ = i
    · subst hki; simp [Lagrange.eval_basis_self ht.injective.injOn (Finset.mem_univ _)]
    · simp [hki, Lagrange.eval_basis_of_ne hki (Finset.mem_univ _)]

@[simp] theorem ofGrid_t {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) : (ofGrid t ht ht0 ht1).t = t := rfl

@[simp] theorem ofGrid_α {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) (k : Fin n) (x : ℝ) :
    (ofGrid t ht ht0 ht1).α k x =
      (Lagrange.basis (Finset.univ : Finset (Fin (n + 1))) t k.succ).eval x := rfl

/-- Explicit non-degenerate Lagrange partition on the uniform grid `tᵢ = i / n` for all `n ≥ 1`. -/
def lagrange (n : ℕ) (hn : 1 ≤ n) : IntervalPartition n :=
  ofGrid (fun i : Fin (n + 1) ↦ (i : ℝ) / (n : ℝ))
    (fun _ _ hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hn))
    (by simp)
    (by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
      simp [Fin.val_last, div_self hn0])

@[simp] theorem lagrange_t {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    (lagrange n hn).t i = (i : ℝ) / (n : ℝ) := rfl

@[simp] theorem lagrange_α {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (x : ℝ) :
    (lagrange n hn).α k x =
      (Lagrange.basis (Finset.univ : Finset (Fin (n + 1)))
        (fun i : Fin (n + 1) ↦ (i : ℝ) / (n : ℝ)) k.succ).eval x := rfl

/-! ### 2. Projector `P_Z`, homotopy `h`, and `LinearSpecialContraction` -/

/-- Projection `P_Z : IntervalForms →ₗ[ℝ] Cochains n` (Eqs. (32)–(33)):
`g ↦ (g(t_i))`, `f dt ↦ (∫_{t_j}^{t_{j+1}} f)`. -/
def projZ {n : ℕ} (P : IntervalPartition n) : IntervalForms →ₗ[ℝ] Cochains n where
  toFun ω := (fun i ↦ P.pairAlpha i ω, fun j ↦ P.pairBeta j ω)
  map_add' ω₁ ω₂ := Prod.ext rfl (funext fun j ↦ by
    change (∫ τ in (P.t j.castSucc)..(P.t j.succ), toScalar1 ω₁.2 τ + toScalar1 ω₂.2 τ) = _
    exact intervalIntegral.integral_add
      ((contDiff_toScalar1 ω₁.2).continuous.intervalIntegrable _ _)
      ((contDiff_toScalar1 ω₂.2).continuous.intervalIntegrable _ _))
  map_smul' _ _ := Prod.ext rfl (funext fun _ ↦ intervalIntegral.integral_const_mul _ _)

/-- Inclusion `i_Z : Cochains n →ₗ[ℝ] IntervalForms` (Eq. (30)):
`(φ, ψ) ↦ (∑ i, φ_i α_i, ∑ j, ψ_j β_j)`. -/
def inclZ {n : ℕ} (P : IntervalPartition n) : Cochains n →ₗ[ℝ] IntervalForms where
  toFun c := (∑ i : Fin (n + 1), c.1 i • P.alpha i, ∑ j : Fin n, c.2 j • P.beta j)
  map_add' _ _ := Prod.ext
    (by simp [Finset.sum_add_distrib, add_smul]) (by simp [Finset.sum_add_distrib, add_smul])
  map_smul' _ _ := Prod.ext
    (by simp [Finset.smul_sum, smul_smul]) (by simp [Finset.smul_sum, smul_smul])

@[simp] theorem projZ_apply {n : ℕ} (P : IntervalPartition n) (ω : IntervalForms) :
    P.projZ ω = (fun i ↦ P.pairAlpha i ω, fun j ↦ P.pairBeta j ω) := rfl
@[simp] theorem inclZ_apply {n : ℕ} (P : IntervalPartition n) (c : Cochains n) :
    P.inclZ c = (∑ i : Fin (n + 1), c.1 i • P.alpha i, ∑ j : Fin n, c.2 j • P.beta j) := rfl

/-- The `1`-form-to-`0`-form component of the contracting homotopy `h` (Eq. (34)):
`h(f dt)(t) = ∫₀^t f(τ) dτ - ∑_j (∫_{t_j}^{t_{j+1}} f(τ) dτ) ∫₀^t β_j`. -/
def homotopy1 {n : ℕ} (P : IntervalPartition n) : IntervalForm1 →ₗ[ℝ] IntervalForm0 where
  toFun ω :=
    ofScalar0
      (fun t ↦ (∫ τ in (0 : ℝ)..t, toScalar1 ω τ) -
        ∑ j : Fin n, (P.pairBeta j (0, ω)) * ∫ τ in (0 : ℝ)..t, toScalar1 (P.beta j) τ)
      ((contDiff_primitive_zero (contDiff_toScalar1 ω)).sub
        (ContDiff.sum fun j _ ↦
          contDiff_const.mul (contDiff_primitive_zero (contDiff_toScalar1 (P.beta j)))))
  map_add' ω₁ ω₂ := by
    ext t v
    have hv : v = ![] := Subsingleton.elim v ![]
    rw [hv]
    change toScalar0 (ofScalar0 _ _) t = toScalar0 (ofScalar0 _ _ + ofScalar0 _ _) t
    rw [toScalar0_add, toScalar0_ofScalar0, toScalar0_ofScalar0, toScalar0_ofScalar0]
    have h1 : (∫ τ in (0 : ℝ)..t, toScalar1 ω₁ τ + toScalar1 ω₂ τ) =
        (∫ τ in (0 : ℝ)..t, toScalar1 ω₁ τ) + ∫ τ in (0 : ℝ)..t, toScalar1 ω₂ τ :=
      intervalIntegral.integral_add ((contDiff_toScalar1 ω₁).continuous.intervalIntegrable 0 t)
        ((contDiff_toScalar1 ω₂).continuous.intervalIntegrable 0 t)
    have h2 : ∀ j : Fin n, P.pairBeta j (0, ω₁ + ω₂) =
        P.pairBeta j (0, ω₁) + P.pairBeta j (0, ω₂) :=
      fun j ↦ by simpa using (P.pairBeta j).map_add (0, ω₁) (0, ω₂)
    simp only [toScalar1_add, Pi.add_apply, h1, h2, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c ω := by
    ext t v
    have hv : v = ![] := Subsingleton.elim v ![]
    rw [hv]
    change toScalar0 (ofScalar0 _ _) t = toScalar0 (c • ofScalar0 _ _) t
    rw [toScalar0_smul, toScalar0_ofScalar0, toScalar0_ofScalar0]
    have h1 : (∫ τ in (0 : ℝ)..t, c * toScalar1 ω τ) = c * ∫ τ in (0 : ℝ)..t, toScalar1 ω τ :=
      intervalIntegral.integral_const_mul c (toScalar1 ω) (a := 0) (b := t)
    have h2 : ∀ j : Fin n, P.pairBeta j (0, c • ω) = c * P.pairBeta j (0, ω) :=
      fun j ↦ by simp [smul_eq_mul]
    simp only [toScalar1_smul, Pi.smul_apply, smul_eq_mul, h1, h2, mul_assoc, ← Finset.mul_sum]
    ring

/-- The primitive `∫₀^t β_j` equals `P.betaPrimitive j t = ∑_{k=j+1}^n α_k(t)`. -/
theorem integral_beta_zero_eq {n : ℕ} (P : IntervalPartition n) (j : Fin n) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, toScalar1 (P.beta j) τ) = P.betaPrimitive j t := by
  simp only [toScalar1_beta, theta]
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (fun x _ ↦ (P.contDiff_betaPrimitive j).differentiable (by simp) x)
    (((P.contDiff_betaPrimitive j).continuous_deriv (by simp)).intervalIntegrable 0 t)
  rw [hftc, P.betaPrimitive_zero, sub_zero]

/-- Scalar formula for `homotopy1 P ω`. -/
@[simp] theorem toScalar0_homotopy1 {n : ℕ} (P : IntervalPartition n) (ω : IntervalForm1) (t : ℝ) :
    toScalar0 (P.homotopy1 ω) t =
      (∫ τ in (0 : ℝ)..t, toScalar1 ω τ) -
        ∑ j : Fin n, P.pairBeta j (0, ω) * P.betaPrimitive j t := by
  simp only [homotopy1, LinearMap.coe_mk, AddHom.coe_mk, toScalar0_ofScalar0,
    integral_beta_zero_eq]

/-- Contracting homotopy `h : IntervalForms →ₗ[ℝ] IntervalForms` lowering degree by `1`
(Eq. (34)): `h(g, ω) = (homotopy1 ω, 0)`. -/
def homotopy {n : ℕ} (P : IntervalPartition n) : IntervalForms →ₗ[ℝ] IntervalForms where
  toFun ω := (P.homotopy1 ω.2, 0)
  map_add' _ _ := Prod.ext (map_add _ _ _) (by simp)
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (by simp)

@[simp] theorem homotopy_apply {n : ℕ} (P : IntervalPartition n) (ω : IntervalForms) :
    P.homotopy ω = (P.homotopy1 ω.2, 0) := rfl

/-- Explicit derivative of `P.alphaFun j` in terms of `β_j`:
`d(α₀) = -β₀`, `d(α_{k+1}) = β_k - β_{k+1}` (with `β_n = 0`). -/
theorem d0_alpha {n : ℕ} (P : IntervalPartition n) (i : Fin (n + 1)) :
    d0 (P.alpha i) =
      ∑ j : Fin n, ((if j.succ = i then (1 : ℝ) else 0) -
        (if j.castSucc = i then 1 else 0)) • P.beta j := by
  rw [← ofScalar1_toScalar1 (d0 (P.alpha i)),
    ← ofScalar1_toScalar1 (∑ j : Fin n, ((if j.succ = i then (1 : ℝ) else 0) -
      (if j.castSucc = i then 1 else 0)) • P.beta j)]
  congr 1; ext t
  simp only [toScalar1_d0, toScalar0_alpha, toScalar1_sum, toScalar1_smul, toScalar1_beta,
    theta_eq_sum_deriv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_Ici_mul_swap]
  simp_rw [fin_sum_Iic_sub (fun r ↦ if r = i then (1 : ℝ) else 0)]
  cases i using Fin.cases with
  | zero =>
    rw [alphaFun_zero]; unfold alpha0Fun
    have hd : deriv (fun x ↦ 1 - ∑ k : Fin n, P.α k x) t = -∑ k : Fin n, deriv (P.α k) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (HasDerivAt.fun_sum fun k _ ↦
        ((P.α_contDiff k).differentiable (by simp) t).hasDerivAt)).deriv.trans (by simp)
    rw [hd, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Fin.succ_ne_zero k]
  | succ m =>
    rw [alphaFun_succ, Finset.sum_eq_single m]
    · simp [(Fin.succ_ne_zero m).symm]
    · intro k _ hkm; simp [Fin.succ_inj.ne.mpr hkm, (Fin.succ_ne_zero m).symm]
    · intro hm; exact absurd (Finset.mem_univ m) hm

/-- The inclusion `inclZ` is a chain map: `d ∘ inclZ = inclZ ∘ d_Z`. -/
theorem intervalD_comp_inclZ {n : ℕ} (P : IntervalPartition n) :
    intervalD ∘ₗ P.inclZ = P.inclZ ∘ₗ cochainD n := by
  refine LinearMap.ext fun c ↦ Prod.ext (by simp) ?_
  simp only [LinearMap.comp_apply, intervalD_apply, inclZ_apply, cochainD_apply,
    _root_.map_sum, _root_.map_smul, d0_alpha]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [smul_smul, ← Finset.sum_smul]
  congr 1
  simp_rw [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The projection `projZ` is a chain map: `projZ ∘ d = d_Z ∘ projZ`. -/
theorem projZ_comp_intervalD {n : ℕ} (P : IntervalPartition n) :
    P.projZ ∘ₗ intervalD = cochainD n ∘ₗ P.projZ :=
  LinearMap.ext fun ω ↦ Prod.ext rfl (funext fun j ↦ P.pairBeta_d0 j ω.1)

/-- `projZ ∘ inclZ = id` on `Cochains n` (retraction identity). -/
theorem projZ_comp_inclZ {n : ℕ} (P : IntervalPartition n) :
    P.projZ ∘ₗ P.inclZ = LinearMap.id := by
  refine LinearMap.ext fun c ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp [pairAlpha_apply, mul_ite]
  · simp only [LinearMap.comp_apply, projZ_apply, inclZ_apply, LinearMap.id_apply]
    have h0 : ((0 : IntervalForm0), ∑ j : Fin n, c.2 j • P.beta j) =
        ∑ j : Fin n, c.2 j • ((0 : IntervalForm0), P.beta j) := by
      refine Prod.ext ?_ ?_
      · change 0 = (AddMonoidHom.fst IntervalForm0 IntervalForm1)
          (∑ j, c.2 j • ((0 : IntervalForm0), P.beta j))
        simp [map_sum]
      · change ∑ j, c.2 j • P.beta j = (AddMonoidHom.snd IntervalForm0 IntervalForm1)
          (∑ j, c.2 j • ((0 : IntervalForm0), P.beta j))
        simp [map_sum]
    have hsplit : P.pairBeta i (∑ k : Fin (n + 1), c.1 k • P.alpha k,
        ∑ j : Fin n, c.2 j • P.beta j) =
        P.pairBeta i (∑ j : Fin n, c.2 j • ((0 : IntervalForm0), P.beta j)) := by
      rw [← h0]; rfl
    rw [hsplit, _root_.map_sum]
    simp only [_root_.map_smul, smul_eq_mul, P.pairBeta_beta, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Homotopy relation on `0`-forms (Eqs. (35)–(40)): `h(d g) = g - ∑_j g(t_j) α_j`. -/
theorem homotopy1_d0 {n : ℕ} (P : IntervalPartition n) (g : IntervalForm0) :
    P.homotopy1 (d0 g) = g - ∑ j : Fin (n + 1), toScalar0 g (P.t j) • P.alpha j := by
  rw [← ofScalar0_toScalar0 g]
  set f := toScalar0 g
  have hf : ContDiff ℝ ⊤ f := contDiff_toScalar0 g
  ext t v
  have hv : v = ![] := Subsingleton.elim v ![]
  rw [hv]
  change toScalar0 (P.homotopy1 (d0 (ofScalar0 f hf))) t =
    toScalar0 (ofScalar0 f hf - ∑ j : Fin (n + 1), f (P.t j) • P.alpha j) t
  rw [toScalar0_homotopy1, toScalar0_sub, toScalar0_sum, Pi.sub_apply, Finset.sum_apply,
    toScalar0_ofScalar0]
  simp_rw [toScalar0_smul, toScalar0_alpha, Pi.smul_apply, smul_eq_mul]
  have hint0 : (∫ τ in (0 : ℝ)..t, toScalar1 (d0 (ofScalar0 f hf)) τ) = f t - f (P.t 0) := by
    rw [toScalar1_d0, toScalar0_ofScalar0, P.t_zero]
    exact intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ hf.differentiable (by simp) x)
      ((hf.continuous_deriv (by simp)).intervalIntegrable 0 t)
  have hintj (j : Fin n) :
      P.pairBeta j (0, d0 (ofScalar0 f hf)) = f (P.t j.succ) - f (P.t j.castSucc) := by
    simpa using P.pairBeta_d0 j (ofScalar0 f hf)
  rw [hint0]; simp_rw [hintj]
  have hswap : (∑ j : Fin n, (f (P.t j.succ) - f (P.t j.castSucc)) * P.betaPrimitive j t) =
      ∑ k : Fin n, P.α k t * (f (P.t k.succ) - f (P.t 0)) := by
    change (∑ j : Fin n, (f (P.t j.succ) - f (P.t j.castSucc)) *
        ∑ k ∈ Finset.Ici j, P.α k t) = _
    rw [sum_Ici_mul_swap]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fin_sum_Iic_sub (fun r ↦ f (P.t r)) k]
  rw [hswap, Fin.sum_univ_succ]
  simp only [alphaFun_zero, alpha0Fun, alphaFun_succ, mul_sub, Finset.sum_sub_distrib]
  simp_rw [mul_comm (P.α _ t), ← Finset.mul_sum]
  ring

/-- Homotopy relation on `1`-forms (Eqs. (41)–(42)): `d(h ω) = ω - ∑_j ⟨β^j, ω⟩ β_j`. -/
theorem d0_homotopy1 {n : ℕ} (P : IntervalPartition n) (ω : IntervalForm1) :
    d0 (P.homotopy1 ω) = ω - ∑ j : Fin n, P.pairBeta j (0, ω) • P.beta j := by
  rw [← ofScalar1_toScalar1 (d0 (P.homotopy1 ω)),
    ← ofScalar1_toScalar1 (ω - ∑ j : Fin n, P.pairBeta j (0, ω) • P.beta j)]
  congr 1; ext t
  simp only [toScalar1_d0, toScalar1_sub, toScalar1_sum, toScalar1_smul, toScalar1_beta,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hprim : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, toScalar1 ω τ) (toScalar1 ω t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((contDiff_toScalar1 ω).continuous.intervalIntegrable 0 t)
      ((contDiff_toScalar1 ω).continuous.stronglyMeasurableAtFilter _ _)
      (contDiff_toScalar1 ω).continuous.continuousAt
  have hsum : HasDerivAt
      (fun u ↦ ∑ j : Fin n, P.pairBeta j (0, ω) * P.betaPrimitive j u)
      (∑ j : Fin n, P.pairBeta j (0, ω) * P.theta j t) t :=
    HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_const t (P.pairBeta j (0, ω))).mul
      ((P.contDiff_betaPrimitive j).differentiable (by simp) t).hasDerivAt).congr_deriv
      (by simp [theta])
  exact ((hprim.sub hsum).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (P.toScalar0_homotopy1 ω))).deriv

/-- Full cochain-homotopy identity `d ∘ h + h ∘ d = id - i_Z ∘ P_Z` on `IntervalForms`
(Eqs. (35)–(42)). -/
theorem intervalD_comp_homotopy_add_homotopy_comp_intervalD {n : ℕ} (P : IntervalPartition n) :
    intervalD ∘ₗ P.homotopy + P.homotopy ∘ₗ intervalD = LinearMap.id - P.inclZ ∘ₗ P.projZ := by
  refine LinearMap.ext fun ω ↦ Prod.ext ?_ ?_
  · simp [P.homotopy1_d0 ω.1]
  · simp [P.d0_homotopy1 ω.2]

/-- Side condition `h ∘ i_Z = 0`. -/
theorem homotopy_comp_inclZ {n : ℕ} (P : IntervalPartition n) : P.homotopy ∘ₗ P.inclZ = 0 := by
  refine LinearMap.ext fun c ↦ Prod.ext ?_ (by simp)
  have hbeta (m : Fin n) : P.homotopy1 (P.beta m) = 0 := by
    ext x v
    have hv : v = ![] := Subsingleton.elim v ![]
    rw [hv]
    change toScalar0 (P.homotopy1 (P.beta m)) x = 0
    have h0 := P.integral_beta_zero_eq m x; simp only [toScalar1_beta] at h0
    rw [P.toScalar0_homotopy1, toScalar1_beta, h0]; simp [P.pairBeta_beta]
  simp [hbeta]

/-- Side condition `P_Z ∘ h = 0`. -/
theorem projZ_comp_homotopy {n : ℕ} (P : IntervalPartition n) : P.projZ ∘ₗ P.homotopy = 0 := by
  refine LinearMap.ext fun ω ↦ Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ by simp)
  simp only [LinearMap.comp_apply, projZ_apply, homotopy_apply, LinearMap.zero_apply,
    Prod.fst_zero, Pi.zero_apply, pairAlpha_apply, toScalar0_homotopy1]
  cases i using Fin.cases with
  | zero => simp [P.t_zero]
  | succ m =>
    have hadj (j : Fin n) : P.pairBeta j (0, ω.2) =
        (∫ τ in (0 : ℝ)..P.t j.succ, toScalar1 ω.2 τ) -
          ∫ τ in (0 : ℝ)..P.t j.castSucc, toScalar1 ω.2 τ := by
      have h := intervalIntegral.integral_add_adjacent_intervals
        ((contDiff_toScalar1 ω.2).continuous.intervalIntegrable (μ := volume) 0 (P.t j.castSucc))
        ((contDiff_toScalar1 ω.2).continuous.intervalIntegrable (μ := volume)
          (P.t j.castSucc) (P.t j.succ))
      rw [pairBeta_apply, ← h]; ring
    have hprim (j : Fin n) : P.pairBeta j (0, ω.2) * P.betaPrimitive j (P.t m.succ) =
        if j ≤ m then P.pairBeta j (0, ω.2) else 0 := by
      rw [P.betaPrimitive_eval]
      simp only [Fin.val_succ, Nat.lt_succ_iff, ← Fin.le_def]
      split_ifs <;> simp
    simp_rw [hprim, ← Finset.sum_filter, hadj]
    rw [fin_sum_Iic_sub (fun r ↦ ∫ τ in (0 : ℝ)..P.t r, toScalar1 ω.2 τ) m,
      P.t_zero, intervalIntegral.integral_same, sub_zero, sub_self]

/-- Side condition `h ∘ h = 0`. -/
theorem homotopy_comp_homotopy {n : ℕ} (P : IntervalPartition n) : P.homotopy ∘ₗ P.homotopy = 0 :=
  LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)

/-- Assembled `TauCeti.LinearSpecialContraction` between `(IntervalForms, intervalD)` and
`(Cochains n, cochainD n)` for any simplicial partition `P : IntervalPartition n`. -/
def intervalContraction {n : ℕ} (P : IntervalPartition n) :
    TauCeti.LinearSpecialContraction intervalD (cochainD n) where
  incl := P.inclZ
  proj := P.projZ
  homotopy := P.homotopy
  dM_comp_incl := P.intervalD_comp_inclZ
  proj_comp_dM := P.projZ_comp_intervalD
  proj_comp_incl := P.projZ_comp_inclZ
  dM_comp_homotopy_add_homotopy_comp_dM := P.intervalD_comp_homotopy_add_homotopy_comp_intervalD
  homotopy_comp_incl := P.homotopy_comp_inclZ
  proj_comp_homotopy := P.projZ_comp_homotopy
  homotopy_comp_homotopy := P.homotopy_comp_homotopy

/-- All homotopy-transfer terms containing two or more `h` factors vanish because `h` lowers form
degree by `1` (Eq. (43)). -/
theorem homotopy_comp_lieDeriv_comp_homotopy {n : ℕ} (P : IntervalPartition n)
    (V : IntervalVectorField) : P.homotopy ∘ₗ lieDeriv V ∘ₗ P.homotopy = 0 :=
  LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)

end IntervalPartition

end Papers.arxiv_2406_17922.Interval

end
