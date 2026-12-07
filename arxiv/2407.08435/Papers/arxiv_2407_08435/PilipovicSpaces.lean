module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P.K. Ratnakumar, Joachim Toft, Jasson
   Vindas, "Non-isometric translation and modulation invariant Hilbert spaces",
   arXiv:2407.08435, https://arxiv.org/abs/2407.08435v3, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129530. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import Mathlib.Analysis.Distribution.TemperedDistribution

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

/-!
# Pilipović Spaces and the Ultradistribution Gaussian Pairing Bound

Formalization of the Pilipović test function space $\mathcal{H}_\flat(\mathbf{R}^d)$, its
ultradistribution dual $\mathcal{H}_\flat'(\mathbf{R}^d)$, and Lemma 2.1 from P. K. Ratnakumar,
J. Toft, and J. Vindas,
*Non-isometric translation and modulation invariant Hilbert spaces* (`arXiv:2407.08435v3`,
Section 2), under standard Lean axioms.

## Main declarations

- `multiFactorial`, `multiAbs`: multi-index factorial `α! = ∏ j, (α j)!` and length
  `|α| = ∑ j, α j`, with factorial and stretched-exponential growth estimates.
- `locallyConvexInductiveTopology`: locally convex inductive limit topology from step maps.
- `PilipovicFlatStep`, `pilipovicStepNorm`, `PilipovicFlat`: Pilipović test function space
  $\mathcal{H}_\flat(\mathbf{R}^d)$ (`\eqref{Eq:HermFuncExp}`) as an inductive limit of Banach
  step spaces.
- `PilipovicFlatDual`, `pilipovicDualSeminorm`, `pilipovicDualPairing`: Pilipović
  ultradistribution space $\mathcal{H}_\flat'(\mathbf{R}^d)$ and continuous duality pairing.
- `gaussianPilipovicFlat`, `nonGaussAssump_of_continuous_pilipovicDual`: Gaussian witness
  $\phi(x) = e^{-|x|^2/2} \in \mathcal{H}_\flat(\mathbf{R}^d)$ and Lemma 2.1.

## Source correspondence

- Section 2 (`\eqref{Eq:HermFuncExp}`, `\eqref{Eq:FuncDistHermite}`): `PilipovicFlatStep`,
  `PilipovicFlat`, `PilipovicFlatDual`, `pilipovicDualPairing`.
- Lemma 2.1: `gaussianPilipovicFlat`,
  `nonGaussAssump_of_continuous_pilipovicDual`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2407_08435

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff NNReal SchwartzMap

/-! ### Multi-index helpers and elementary growth inequalities -/

/-- Multi-index factorial `α! = ∏ j, (α j)!`. -/
def multiFactorial {d : ℕ} (α : Fin d → ℕ) : ℕ := ∏ j : Fin d, (α j).factorial

/-- Multi-index length `|α| = ∑ j, α j`. -/
def multiAbs {d : ℕ} (α : Fin d → ℕ) : ℕ := ∑ j : Fin d, α j

theorem multiFactorial_def {d : ℕ} (α : Fin d → ℕ) :
    multiFactorial α = ∏ j : Fin d, (α j).factorial := rfl

theorem multiAbs_def {d : ℕ} (α : Fin d → ℕ) :
    multiAbs α = ∑ j : Fin d, α j := rfl

@[simp] theorem multiFactorial_zero (d : ℕ) : multiFactorial (0 : Fin d → ℕ) = 1 := by
  simp [multiFactorial]
@[simp] theorem multiAbs_zero (d : ℕ) : multiAbs (0 : Fin d → ℕ) = 0 := by simp [multiAbs]
theorem multiFactorial_pos {d : ℕ} (α : Fin d → ℕ) : 0 < multiFactorial α :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
theorem multiFactorial_ne_zero {d : ℕ} (α : Fin d → ℕ) : multiFactorial α ≠ 0 :=
  (multiFactorial_pos α).ne'

/-- Product of component factorials is bounded above by the factorial of the sum: `α! ≤ |α|!`. -/
theorem multiFactorial_le_multiAbs_factorial {d : ℕ} (α : Fin d → ℕ) :
    multiFactorial α ≤ (multiAbs α).factorial := by
  classical
  have h : ∀ s : Finset (Fin d), ∏ j ∈ s, (α j).factorial ≤ (∑ j ∈ s, α j).factorial := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      calc (α a).factorial * ∏ j ∈ s, (α j).factorial
          ≤ (α a).factorial * (∑ j ∈ s, α j).factorial := Nat.mul_le_mul_left _ ih
        _ ≤ (α a + ∑ j ∈ s, α j).choose (∑ j ∈ s, α j) * (α a).factorial *
              (∑ j ∈ s, α j).factorial := by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (Nat.le_add_left _ _))
        _ = (α a + ∑ j ∈ s, α j).factorial := Nat.add_choose_mul_factorial_mul_factorial _ _
  exact h Finset.univ

/-- Multinomial bound `|α|! ≤ d ^ |α| * α!`. -/
theorem multiAbs_factorial_le_pow_mul_multiFactorial {d : ℕ} (α : Fin d → ℕ) :
    (multiAbs α).factorial ≤ d ^ multiAbs α * multiFactorial α := by
  classical
  have h : ∀ s : Finset (Fin d),
      (∑ j ∈ s, α j).factorial ≤ s.card ^ (∑ j ∈ s, α j) * ∏ j ∈ s, (α j).factorial := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.sum_insert hx, Finset.prod_insert hx]
      set a := α x; set b := ∑ j ∈ s, α j
      have hc : (a + b).choose b = (a + b).choose a := by
        rw [← Nat.choose_symm (Nat.le_add_left b a)]; congr 1; omega
      have hbin : (a + b).choose b * s.card ^ b ≤ (s.card + 1) ^ (a + b) := by
        rw [add_comm s.card 1, add_pow, show (a + b).choose b * s.card ^ b =
          1 ^ a * s.card ^ (a + b - a) * (a + b).choose a by
          rw [hc, Nat.add_sub_cancel_left, one_pow, one_mul, mul_comm]]
        exact Finset.single_le_sum (f := fun k ↦ 1 ^ k * s.card ^ (a + b - k) * (a + b).choose k)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_add_right a b)))
      calc (a + b).factorial
          = (a + b).choose b * a.factorial * b.factorial :=
              (Nat.add_choose_mul_factorial_mul_factorial a b).symm
        _ ≤ (a + b).choose b * a.factorial * (s.card ^ b * ∏ j ∈ s, (α j).factorial) :=
              Nat.mul_le_mul_left _ ih
        _ = ((a + b).choose b * s.card ^ b) * (a.factorial * ∏ j ∈ s, (α j).factorial) := by ring
        _ ≤ (s.card + 1) ^ (a + b) * (a.factorial * ∏ j ∈ s, (α j).factorial) :=
              Nat.mul_le_mul_right _ hbin
  simpa [multiAbs, multiFactorial] using h Finset.univ

theorem exists_pow_le_factorial (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ n : ℕ, B ^ n ≤ C * (n.factorial : ℝ) :=
  ⟨Real.exp B, Real.exp_pos B, fun n ↦ (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)).1
    ((Finset.single_le_sum (f := fun i : ℕ ↦ B ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_self n))).trans
      (Real.sum_le_exp_of_nonneg hB (n + 1)))⟩

theorem sqrt_nat_le (n : ℕ) : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
  rcases n with _ | n
  · simp
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith

theorem sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, pow_succ]

/-- Exponential-over-square-root-factorial dominance: for any `h > 0` and `r > 0`,
`h ^ |α| * exp (r * √|α|) ≤ C * √(α!)`. -/
theorem exists_pow_mul_exp_sqrt_le_sqrt_multiFactorial (d : ℕ) (h r : ℝ) (hh : 0 < h)
    (hr : 0 < r) : ∃ C > 0, ∀ α : Fin d → ℕ,
      h ^ multiAbs α * Real.exp (r * Real.sqrt (multiAbs α)) ≤
        C * Real.sqrt (multiFactorial α) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, zero_lt_one, fun α ↦ by simp [multiAbs, multiFactorial]⟩
  obtain ⟨C₀, hC₀, hpow⟩ := exists_pow_le_factorial
    ((h * Real.sqrt (d : ℝ) * Real.exp r) ^ 2) (sq_nonneg _)
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.2 hC₀, fun α ↦ ?_⟩
  set n : ℕ := multiAbs α
  have hexp_le : Real.exp (r * Real.sqrt (n : ℝ)) ≤ (Real.exp r) ^ n := by
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ) r]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sqrt_nat_le n) hr.le)
  have hsqrt_pow :
      (h * Real.sqrt (d : ℝ) * Real.exp r) ^ n ≤ Real.sqrt C₀ * Real.sqrt (n.factorial : ℝ) := by
    have h1 := Real.sqrt_le_sqrt (hpow n)
    rwa [sqrt_pow_nonneg (sq_nonneg _) n, Real.sqrt_sq (by positivity), Real.sqrt_mul hC₀.le] at h1
  have hfact_sqrt :
      Real.sqrt (n.factorial : ℝ) ≤ (Real.sqrt (d : ℝ)) ^ n * Real.sqrt (multiFactorial α) := by
    have h3 := Real.sqrt_le_sqrt (by exact_mod_cast multiAbs_factorial_le_pow_mul_multiFactorial α :
      (n.factorial : ℝ) ≤ ((d : ℝ) ^ n) * (multiFactorial α : ℝ))
    rwa [Real.sqrt_mul (by positivity), sqrt_pow_nonneg (Nat.cast_nonneg d) n] at h3
  have hcomb : (Real.sqrt (d : ℝ)) ^ n * (h ^ n * (Real.exp r) ^ n) ≤
      (Real.sqrt (d : ℝ)) ^ n * (Real.sqrt C₀ * Real.sqrt (multiFactorial α)) := by
    calc (Real.sqrt (d : ℝ)) ^ n * (h ^ n * (Real.exp r) ^ n)
        = (h * Real.sqrt (d : ℝ) * Real.exp r) ^ n := by rw [mul_pow, mul_pow]; ring
      _ ≤ Real.sqrt C₀ * Real.sqrt (n.factorial : ℝ) := hsqrt_pow
      _ ≤ (Real.sqrt (d : ℝ)) ^ n * (Real.sqrt C₀ * Real.sqrt (multiFactorial α)) := by
            nlinarith [Real.sqrt_nonneg C₀]
  exact (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hh.le n)).trans
    (le_of_mul_le_mul_left hcomb (pow_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hd)) n))

/-- Polynomial growth is dominated by stretched exponential `exp (r * √n)`. -/
theorem exists_one_add_pow_le_exp_sqrt (N : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ C > 0, ∀ n : ℕ, (1 + (n : ℝ)) ^ N ≤ C * Real.exp (r * Real.sqrt (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨1, zero_lt_one, fun n ↦ by simpa using Real.one_le_exp (by positivity)⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  let c : ℝ := max 1 ((2 * (N : ℝ)) / r)
  refine ⟨c ^ (2 * N), pow_pos (lt_max_of_lt_left zero_lt_one) _, fun n ↦ ?_⟩
  set s : ℝ := Real.sqrt (n : ℝ)
  have hn_le : 1 + (n : ℝ) ≤ (1 + s) ^ 2 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ)]
  have hlin : 1 + s ≤ c * (1 + (r / (2 * (N : ℝ))) * s) := by
    have h1 : (1 : ℝ) ≤ c := le_max_left _ _
    have h3 : s ≤ c * ((r / (2 * (N : ℝ))) * s) :=
      (by field_simp : s = ((2 * (N : ℝ)) / r) * ((r / (2 * (N : ℝ))) * s)).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    linarith
  have hexp1 : 1 + (r / (2 * (N : ℝ))) * s ≤ Real.exp ((r / (2 * (N : ℝ))) * s) := by
    linarith [Real.add_one_le_exp ((r / (2 * (N : ℝ))) * s)]
  calc (1 + (n : ℝ)) ^ N ≤ ((1 + s) ^ 2) ^ N := pow_le_pow_left₀ (by positivity) hn_le N
    _ = (1 + s) ^ (2 * N) := by rw [← pow_mul, mul_comm]
    _ ≤ (c * Real.exp ((r / (2 * (N : ℝ))) * s)) ^ (2 * N) :=
          pow_le_pow_left₀ (by positivity) (hlin.trans (mul_le_mul_of_nonneg_left hexp1
            (by positivity))) _
    _ = c ^ (2 * N) * Real.exp (r * s) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; field_simp

/-- Stretched-exponential weight `(1 + |α|) ^ N * exp (-r * √|α|)` is summable over `Fin d → ℕ`. -/
theorem summable_one_add_multiAbs_pow_mul_exp_neg_sqrt (d N : ℕ) (r : ℝ) (hr : 0 < r) :
    Summable fun α : Fin d → ℕ ↦
      (1 + (multiAbs α : ℝ)) ^ N * Real.exp (-r * Real.sqrt (multiAbs α)) := by
  obtain ⟨C, _, hbound⟩ := exists_one_add_pow_le_exp_sqrt (N + 2 * d) r hr
  refine ((SchwartzMap.summable_inv_one_add_sum_pow d).mul_left C).of_nonneg_of_le
    (fun _ ↦ by positivity) fun α ↦ ?_
  set W : ℝ := 1 + (multiAbs α : ℝ)
  rw [show 1 + ∑ i : Fin d, (α i : ℝ) = W by simp [W, multiAbs], neg_mul, Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc W ^ N = W ^ (N + 2 * d) * (W ^ (2 * d))⁻¹ := by
        rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_pos (by positivity : 0 < W) _).ne', mul_one]
    _ ≤ C * (W ^ (2 * d))⁻¹ * Real.exp (r * Real.sqrt (multiAbs α)) := by
        nlinarith [hbound (multiAbs α), inv_nonneg.2 (pow_nonneg (by positivity : 0 ≤ W) (2 * d))]

theorem bdd_range_add {ι : Type*} {f g h : ι → ℝ} (hf : BddAbove (Set.range f))
    (hg : BddAbove (Set.range g)) (hle : ∀ i, h i ≤ f i + g i) : BddAbove (Set.range h) :=
  ⟨hf.choose + hg.choose, fun _ ⟨i, hi⟩ ↦ hi ▸ (hle i).trans
    (add_le_add (hf.choose_spec (Set.mem_range_self i)) (hg.choose_spec (Set.mem_range_self i)))⟩

theorem bdd_range_smul {ι : Type*} {f h : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : BddAbove (Set.range f)) (hle : ∀ i, h i ≤ c * f i) : BddAbove (Set.range h) :=
  ⟨c * hf.choose, fun _ ⟨i, hi⟩ ↦ hi ▸ (hle i).trans
    (mul_le_mul_of_nonneg_left (hf.choose_spec (Set.mem_range_self i)) hc)⟩

/-! ### Locally convex inductive limit topology -/

section InductiveLimit
variable {ιIdx E : Type*} {Step : ιIdx → Type*} [AddCommGroup E] [Module ℂ E]
  [∀ i, AddCommGroup (Step i)] [∀ i, Module ℂ (Step i)] [∀ i, TopologicalSpace (Step i)]

/-- The family of all `ℂ`-seminorms on `E` whose composition with every step map `ι i` is
continuous. -/
def inductiveLimitSeminorms (ι : ∀ i : ιIdx, Step i →ₗ[ℂ] E) :
    SeminormFamily ℂ E {p : Seminorm ℂ E // ∀ i, Continuous (p.comp (ι i))} := fun p ↦ p.1

/-- Locally convex inductive limit topology on `E` induced by a family of step maps `ι`. -/
@[instance_reducible]
def locallyConvexInductiveTopology (ι : ∀ i : ιIdx, Step i →ₗ[ℂ] E) : TopologicalSpace E :=
  (SeminormFamily.moduleFilterBasis (inductiveLimitSeminorms ι)).topology

theorem withSeminorms_locallyConvexInductiveTopology [t : TopologicalSpace E]
    (ι : ∀ i : ιIdx, Step i →ₗ[ℂ] E) (ht : t = locallyConvexInductiveTopology ι) :
    WithSeminorms (inductiveLimitSeminorms ι) := ⟨ht⟩
theorem isTopologicalAddGroup_locallyConvexInductiveTopology [t : TopologicalSpace E]
    (ι : ∀ i : ιIdx, Step i →ₗ[ℂ] E) (ht : t = locallyConvexInductiveTopology ι) :
    IsTopologicalAddGroup E :=
  (withSeminorms_locallyConvexInductiveTopology ι ht).isTopologicalAddGroup
theorem continuousSMul_locallyConvexInductiveTopology [t : TopologicalSpace E]
    (ι : ∀ i : ιIdx, Step i →ₗ[ℂ] E) (ht : t = locallyConvexInductiveTopology ι) :
    ContinuousSMul ℂ E := (withSeminorms_locallyConvexInductiveTopology ι ht).continuousSMul
theorem continuous_inductiveLimit_step [∀ i, IsTopologicalAddGroup (Step i)]
    [t : TopologicalSpace E] (ι : ∀ i : ιIdx, Step i →ₗ[ℂ] E)
    (ht : t = locallyConvexInductiveTopology ι) (i : ιIdx) : Continuous (ι i) :=
  (withSeminorms_locallyConvexInductiveTopology ι ht).continuous_of_continuous_comp
    (ι i) fun p ↦ p.2 i

/-- Universal property of `locallyConvexInductiveTopology`: a linear map `T : E →ₗ[ℂ] F` into a
locally convex space `(F, WithSeminorms q)` is continuous iff `T ∘ ι i` is continuous for every
step `i`. -/
theorem continuous_iff_forall_comp_inductiveLimit {F ιF : Type*}
    [∀ i, IsTopologicalAddGroup (Step i)] [t : TopologicalSpace E] [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] {q : SeminormFamily ℂ F ιF} (hq : WithSeminorms q)
    (ι : ∀ i : ιIdx, Step i →ₗ[ℂ] E) (ht : t = locallyConvexInductiveTopology ι)
    (T : E →ₗ[ℂ] F) : Continuous T ↔ ∀ i, Continuous (T.comp (ι i)) := by
  have hE := withSeminorms_locallyConvexInductiveTopology ι ht
  have : IsTopologicalAddGroup E := hE.isTopologicalAddGroup
  refine ⟨fun hT i ↦ hT.comp (continuous_inductiveLimit_step ι ht i), fun hcomp ↦
    hq.continuous_of_continuous_comp T fun j ↦ hE.continuous_seminorm ⟨(q j).comp T, fun i ↦ by
      change Continuous ((q j) ∘ (T.comp (ι i))); exact (hq.continuous_seminorm j).comp (hcomp i)⟩⟩

end InductiveLimit

/-! ### Pilipović space $\mathcal{H}_\flat(\mathbf{R}^d)$ and Banach step spaces -/

/-- Weighted Hermite growth predicate at scale `h > 0` for `f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`. -/
def InPilipovicFlatStep (d : ℕ) (h : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : Prop :=
  BddAbove (Set.range fun α : Fin d → ℕ ↦
    ‖SchwartzMap.hermiteCoeffCLM d α f‖ * Real.sqrt (multiFactorial α) / h ^ multiAbs α)

/-- Membership predicate for the Pilipović space $\mathcal{H}_\flat(\mathbf{R}^d)$. -/
def InPilipovicFlat (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : Prop :=
  ∃ h > 0, InPilipovicFlatStep d h f

/-- Step submodule of $\mathcal{H}_\flat(\mathbf{R}^d)$ at scale `h : {r : ℝ // 0 < r}`. -/
def pilipovicFlatStepSubmodule (d : ℕ) (h : {r : ℝ // 0 < r}) :
    Submodule ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) where
  carrier := {f | InPilipovicFlatStep d h.1 f}
  zero_mem' := ⟨0, by rintro _ ⟨α, rfl⟩; simp⟩
  add_mem' {f g} hf hg := bdd_range_add hf hg fun α ↦ by
    rw [map_add, ← add_div, ← add_mul]; exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)) (pow_nonneg h.2.le _)
  smul_mem' c {f} hf := bdd_range_smul (norm_nonneg c) hf fun α ↦ by
    rw [map_smul, norm_smul, mul_assoc, mul_div_assoc]

/-- The Banach step space $\mathcal{H}_{\flat, h}(\mathbf{R}^d)$ for `h : {r : ℝ // 0 < r}`. -/
def PilipovicFlatStep (d : ℕ) (h : {r : ℝ // 0 < r}) := ↥(pilipovicFlatStepSubmodule d h)
instance (d : ℕ) (h : {r : ℝ // 0 < r}) : AddCommGroup (PilipovicFlatStep d h) :=
  Submodule.addCommGroup _
instance (d : ℕ) (h : {r : ℝ // 0 < r}) : Module ℂ (PilipovicFlatStep d h) := Submodule.module _

@[simp] theorem pilipovicFlatStep_coe_zero (d : ℕ) (h : {r : ℝ // 0 < r}) :
    (0 : PilipovicFlatStep d h).1 = 0 := rfl
@[simp] theorem pilipovicFlatStep_coe_add {d : ℕ} {h : {r : ℝ // 0 < r}}
    (f g : PilipovicFlatStep d h) : (f + g).1 = f.1 + g.1 := rfl
@[simp] theorem pilipovicFlatStep_coe_neg {d : ℕ} {h : {r : ℝ // 0 < r}}
    (f : PilipovicFlatStep d h) : (-f).1 = -f.1 := rfl
@[simp] theorem pilipovicFlatStep_coe_sub {d : ℕ} {h : {r : ℝ // 0 < r}}
    (f g : PilipovicFlatStep d h) : (f - g).1 = f.1 - g.1 := rfl
@[simp] theorem pilipovicFlatStep_coe_smul {d : ℕ} {h : {r : ℝ // 0 < r}} (c : ℂ)
    (f : PilipovicFlatStep d h) : (c • f).1 = c • f.1 := rfl

/-- The step norm on $\mathcal{H}_{\flat, h}(\mathbf{R}^d)$. -/
def pilipovicStepNorm (d : ℕ) (h : {r : ℝ // 0 < r}) (f : PilipovicFlatStep d h) : ℝ :=
  ⨆ α : Fin d → ℕ,
    ‖SchwartzMap.hermiteCoeffCLM d α f.1‖ * Real.sqrt (multiFactorial α) / h.1 ^ multiAbs α

theorem pilipovicStepNorm_nonneg {d : ℕ} {h : {r : ℝ // 0 < r}} (f : PilipovicFlatStep d h) :
    0 ≤ pilipovicStepNorm d h f := Real.iSup_nonneg fun _ ↦
  div_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (pow_nonneg h.2.le _)

theorem term_le_pilipovicStepNorm {d : ℕ} {h : {r : ℝ // 0 < r}} (f : PilipovicFlatStep d h)
    (α : Fin d → ℕ) :
    ‖SchwartzMap.hermiteCoeffCLM d α f.1‖ * Real.sqrt (multiFactorial α) / h.1 ^ multiAbs α ≤
      pilipovicStepNorm d h f := le_ciSup f.2 α

theorem norm_hermiteCoeffCLM_le_pilipovicStepNorm {d : ℕ} {h : {r : ℝ // 0 < r}}
    (f : PilipovicFlatStep d h) (α : Fin d → ℕ) :
    ‖SchwartzMap.hermiteCoeffCLM d α f.1‖ ≤
      pilipovicStepNorm d h f * h.1 ^ multiAbs α / Real.sqrt (multiFactorial α) := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α)))]
  calc ‖SchwartzMap.hermiteCoeffCLM d α f.1‖ * Real.sqrt (multiFactorial α)
      = (‖SchwartzMap.hermiteCoeffCLM d α f.1‖ * Real.sqrt (multiFactorial α) /
          h.1 ^ multiAbs α) * h.1 ^ multiAbs α := by field_simp [h.2.ne']
    _ ≤ pilipovicStepNorm d h f * h.1 ^ multiAbs α :=
          mul_le_mul_of_nonneg_right (term_le_pilipovicStepNorm f α) (pow_nonneg h.2.le _)

instance (d : ℕ) (h : {r : ℝ // 0 < r}) : NormedAddCommGroup (PilipovicFlatStep d h) where
  norm := pilipovicStepNorm d h
  dist f g := pilipovicStepNorm d h (f - g)
  edist_dist _ _ := rfl
  dist_eq f g := by
    simp only [pilipovicStepNorm, pilipovicFlatStep_coe_sub, pilipovicFlatStep_coe_add,
      pilipovicFlatStep_coe_neg]
    refine iSup_congr fun α ↦ ?_; congr 1
    rw [← norm_neg, ← map_neg, neg_sub, sub_eq_add_neg, add_comm]
  dist_self f := by simp [pilipovicStepNorm]
  dist_comm f g := by
    simp only [pilipovicStepNorm, pilipovicFlatStep_coe_sub]
    refine iSup_congr fun α ↦ ?_; congr 1; rw [← norm_neg, ← map_neg, neg_sub]
  dist_triangle f g k := by
    refine ciSup_le fun α ↦ ?_
    have hna := norm_add_le (SchwartzMap.hermiteCoeffCLM d α (f - g).1)
      (SchwartzMap.hermiteCoeffCLM d α (g - k).1)
    simp only [pilipovicFlatStep_coe_sub, ← map_add, sub_add_sub_cancel] at hna
    have htri := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hna (Real.sqrt_nonneg (multiFactorial α)))
      (pow_nonneg h.2.le (multiAbs α))
    rw [add_mul, add_div] at htri
    exact htri.trans (add_le_add (term_le_pilipovicStepNorm (f - g) α)
      (term_le_pilipovicStepNorm (g - k) α))
  eq_of_dist_eq_zero {f g} hfg := by
    apply Subtype.ext; rw [← sub_eq_zero]; ext x
    have hcoeff : ∀ α : Fin d → ℕ, SchwartzMap.hermiteCoeffCLM d α (f.1 - g.1) = 0 := fun α ↦ by
      have hle := norm_hermiteCoeffCLM_le_pilipovicStepNorm (f - g) α
      rw [hfg, zero_mul, zero_div, pilipovicFlatStep_coe_sub] at hle
      exact norm_le_zero_iff.1 hle
    have hsum := SchwartzMap.hasSum_hermite_expansion (f.1 - g.1)
    simp only [hcoeff, zero_smul] at hsum; exact DFunLike.congr_fun (hsum.unique hasSum_zero) x

instance (d : ℕ) (h : {r : ℝ // 0 < r}) : NormedSpace ℂ (PilipovicFlatStep d h) where
  norm_smul_le c f := by
    dsimp only [norm]; simp only [pilipovicStepNorm, pilipovicFlatStep_coe_smul, map_smul,
      norm_smul, mul_assoc, mul_div_assoc]; exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).ge

/-- The Pilipović submodule $\mathcal{H}_\flat(\mathbf{R}^d)$ inside Schwartz space. -/
def pilipovicFlatSubmodule (d : ℕ) : Submodule ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) where
  carrier := {f | InPilipovicFlat d f}
  zero_mem' := ⟨1, zero_lt_one, (pilipovicFlatStepSubmodule d ⟨1, zero_lt_one⟩).zero_mem⟩
  add_mem' {f g} hf hg := by
    obtain ⟨h₁, hh₁, hf₁⟩ := hf; obtain ⟨h₂, hh₂, hg₂⟩ := hg
    let hm : {r : ℝ // 0 < r} := ⟨max h₁ h₂, lt_max_of_lt_left hh₁⟩
    exact ⟨hm.1, hm.2, (pilipovicFlatStepSubmodule d hm).add_mem
      (bdd_range_smul zero_le_one hf₁ fun α ↦ by rw [one_mul]; gcongr; exact le_max_left _ _)
      (bdd_range_smul zero_le_one hg₂ fun α ↦ by rw [one_mul]; gcongr; exact le_max_right _ _)⟩
  smul_mem' c {f} hf := let ⟨h, hh, hf_h⟩ := hf
    ⟨h, hh, (pilipovicFlatStepSubmodule d ⟨h, hh⟩).smul_mem c hf_h⟩

/-- The Pilipović test function space $\mathcal{H}_\flat(\mathbf{R}^d)$. -/
abbrev PilipovicFlat (d : ℕ) := pilipovicFlatSubmodule d

/-- Canonical step inclusion
$\mathcal{H}_{\flat, h}(\mathbf{R}^d) \to \mathcal{H}_\flat(\mathbf{R}^d)$. -/
def pilipovicFlatStepIncl (d : ℕ) (h : {r : ℝ // 0 < r}) :
    PilipovicFlatStep d h →ₗ[ℂ] PilipovicFlat d where
  toFun f := ⟨f.1, h.1, h.2, f.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext (pilipovicFlatStep_coe_smul _ _)

instance (d : ℕ) : TopologicalSpace (PilipovicFlat d) :=
  locallyConvexInductiveTopology (pilipovicFlatStepIncl d)
theorem withSeminorms_pilipovicFlat (d : ℕ) :
    WithSeminorms (inductiveLimitSeminorms (pilipovicFlatStepIncl d)) :=
  withSeminorms_locallyConvexInductiveTopology (pilipovicFlatStepIncl d) rfl
instance (d : ℕ) : IsTopologicalAddGroup (PilipovicFlat d) :=
  isTopologicalAddGroup_locallyConvexInductiveTopology (pilipovicFlatStepIncl d) rfl
instance (d : ℕ) : ContinuousSMul ℂ (PilipovicFlat d) :=
  continuousSMul_locallyConvexInductiveTopology (pilipovicFlatStepIncl d) rfl
theorem continuous_pilipovicFlatStepIncl (d : ℕ) (h : {r : ℝ // 0 < r}) :
    Continuous (pilipovicFlatStepIncl d h) :=
  continuous_inductiveLimit_step (pilipovicFlatStepIncl d) rfl h

/-! ### Pilipović ultradistribution space $\mathcal{H}_\flat'(\mathbf{R}^d)$ and duality pairing -/

/-- The Pilipović ultradistribution space $\mathcal{H}_\flat'(\mathbf{R}^d)$, represented by
formal Hermite coefficient sequences `coeff : (Fin d → ℕ) → ℂ` satisfying
`‖coeff α‖ ≲ h ^ |α| * √(α!)` for every `h > 0`. -/
@[ext]
structure PilipovicFlatDual (d : ℕ) where
  /-- The `α`-th formal Hermite coefficient of a Pilipović ultradistribution. -/
  coeff : (Fin d → ℕ) → ℂ
  bdd' : ∀ h : ℝ, 0 < h → BddAbove (Set.range fun α : Fin d → ℕ ↦
    ‖coeff α‖ / (Real.sqrt (multiFactorial α) * h ^ multiAbs α))

theorem pilipovicDual_bdd_add {d : ℕ} {u v : (Fin d → ℕ) → ℂ} {h : ℝ} (hh : 0 < h)
    (hu : BddAbove (Set.range fun α ↦ ‖u α‖ / (Real.sqrt (multiFactorial α) * h ^ multiAbs α)))
    (hv : BddAbove (Set.range fun α ↦ ‖v α‖ / (Real.sqrt (multiFactorial α) * h ^ multiAbs α))) :
    BddAbove (Set.range fun α ↦ ‖u α + v α‖ / (Real.sqrt (multiFactorial α) * h ^ multiAbs α)) :=
  bdd_range_add hu hv fun α ↦ by
    rw [← add_div]; exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)

instance (d : ℕ) : AddCommGroup (PilipovicFlatDual d) where
  zero := ⟨0, fun _ _ ↦ ⟨0, by rintro _ ⟨α, rfl⟩; simp⟩⟩
  add u v := ⟨u.coeff + v.coeff, fun h hh ↦ pilipovicDual_bdd_add hh (u.bdd' h hh) (v.bdd' h hh)⟩
  neg u := ⟨-u.coeff, fun h hh ↦ bdd_range_smul zero_le_one (u.bdd' h hh) fun α ↦ by simp⟩
  sub u v := ⟨u.coeff - v.coeff, fun h hh ↦ by
    simpa [sub_eq_add_neg] using pilipovicDual_bdd_add hh (u.bdd' h hh)
      (bdd_range_smul zero_le_one (v.bdd' h hh) fun α ↦ by simp)⟩
  nsmul n u := ⟨n • u.coeff, fun h hh ↦ bdd_range_smul (Nat.cast_nonneg n) (u.bdd' h hh) fun α ↦ by
    simp [nsmul_eq_mul, mul_div_assoc]⟩
  zsmul n u := ⟨n • u.coeff, fun h hh ↦ bdd_range_smul (Int.cast_nonneg (abs_nonneg n))
    (u.bdd' h hh) fun α ↦ by simp [zsmul_eq_mul, Int.cast_abs, mul_div_assoc]⟩
  nsmul_zero _ := PilipovicFlatDual.ext (zero_nsmul _)
  nsmul_succ _ _ := PilipovicFlatDual.ext (succ_nsmul _ _)
  zsmul_zero' _ := PilipovicFlatDual.ext (zero_zsmul _)
  zsmul_succ' n u := PilipovicFlatDual.ext (funext fun α ↦ SubNegMonoid.zsmul_succ' n (u.coeff α))
  zsmul_neg' n u := PilipovicFlatDual.ext (funext fun α ↦ SubNegMonoid.zsmul_neg' n (u.coeff α))
  add_assoc _ _ _ := PilipovicFlatDual.ext (add_assoc _ _ _)
  zero_add _ := PilipovicFlatDual.ext (zero_add _)
  add_zero _ := PilipovicFlatDual.ext (add_zero _)
  neg_add_cancel _ := PilipovicFlatDual.ext (neg_add_cancel _)
  add_comm _ _ := PilipovicFlatDual.ext (add_comm _ _)
  sub_eq_add_neg _ _ := PilipovicFlatDual.ext (sub_eq_add_neg _ _)

instance (d : ℕ) : Module ℂ (PilipovicFlatDual d) where
  smul c u := ⟨c • u.coeff, fun h hh ↦
    bdd_range_smul (norm_nonneg c) (u.bdd' h hh) fun α ↦ by simp [mul_div_assoc]⟩
  one_smul _ := PilipovicFlatDual.ext (one_smul _ _)
  mul_smul _ _ _ := PilipovicFlatDual.ext (mul_smul _ _ _)
  smul_zero _ := PilipovicFlatDual.ext (smul_zero _)
  zero_smul _ := PilipovicFlatDual.ext (zero_smul _ _)
  smul_add c u v := PilipovicFlatDual.ext (smul_add c u.coeff v.coeff)
  add_smul _ _ _ := PilipovicFlatDual.ext (add_smul _ _ _)

@[simp] theorem pilipovicFlatDual_zero_coeff {d : ℕ} (α : Fin d → ℕ) :
    (0 : PilipovicFlatDual d).coeff α = 0 := rfl
@[simp] theorem pilipovicFlatDual_add_coeff {d : ℕ} (u v : PilipovicFlatDual d) (α : Fin d → ℕ) :
    (u + v).coeff α = u.coeff α + v.coeff α := rfl
@[simp] theorem pilipovicFlatDual_neg_coeff {d : ℕ} (u : PilipovicFlatDual d) (α : Fin d → ℕ) :
    (-u).coeff α = -u.coeff α := rfl
@[simp] theorem pilipovicFlatDual_smul_coeff {d : ℕ} (c : ℂ) (u : PilipovicFlatDual d)
    (α : Fin d → ℕ) : (c • u).coeff α = c * u.coeff α := rfl

/-- Projective limit seminorms on $\mathcal{H}_\flat'(\mathbf{R}^d)$ indexed by `h > 0`. -/
def pilipovicDualSeminorm (d : ℕ) (h : {r : ℝ // 0 < r}) : Seminorm ℂ (PilipovicFlatDual d) where
  toFun u := ⨆ α : Fin d → ℕ, ‖u.coeff α‖ / (Real.sqrt (multiFactorial α) * h.1 ^ multiAbs α)
  map_zero' := by simp
  add_le' u v := ciSup_le fun α ↦ by
    have h1 := div_le_div_of_nonneg_right (norm_add_le (u.coeff α) (v.coeff α))
      (mul_nonneg (Real.sqrt_nonneg (multiFactorial α)) (pow_nonneg h.2.le (multiAbs α)))
    rw [add_div] at h1
    exact h1.trans (add_le_add (le_ciSup (u.bdd' h.1 h.2) α) (le_ciSup (v.bdd' h.1 h.2) α))
  neg' u := by simp only [pilipovicFlatDual_neg_coeff, norm_neg]
  smul' c u := by
    simp only [pilipovicFlatDual_smul_coeff, norm_mul, mul_div_assoc]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm

theorem term_le_pilipovicDualSeminorm {d : ℕ} (h : {r : ℝ // 0 < r})
    (u : PilipovicFlatDual d) (α : Fin d → ℕ) :
    ‖u.coeff α‖ / (Real.sqrt (multiFactorial α) * h.1 ^ multiAbs α) ≤
      pilipovicDualSeminorm d h u := le_ciSup (u.bdd' h.1 h.2) α

theorem norm_coeff_le_pilipovicDualSeminorm {d : ℕ} (h : {r : ℝ // 0 < r})
    (u : PilipovicFlatDual d) (α : Fin d → ℕ) :
    ‖u.coeff α‖ ≤
      pilipovicDualSeminorm d h u * (Real.sqrt (multiFactorial α) * h.1 ^ multiAbs α) :=
  (div_le_iff₀ (mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α)))
    (pow_pos h.2 _))).1 (term_le_pilipovicDualSeminorm h u α)

instance (d : ℕ) : TopologicalSpace (PilipovicFlatDual d) :=
  (SeminormFamily.moduleFilterBasis (pilipovicDualSeminorm d)).topology
theorem withSeminorms_pilipovicDual (d : ℕ) : WithSeminorms (pilipovicDualSeminorm d) := ⟨rfl⟩
instance (d : ℕ) : IsTopologicalAddGroup (PilipovicFlatDual d) :=
  (withSeminorms_pilipovicDual d).isTopologicalAddGroup
instance (d : ℕ) : ContinuousSMul ℂ (PilipovicFlatDual d) :=
  (withSeminorms_pilipovicDual d).continuousSMul

instance (d : ℕ) : T2Space (PilipovicFlatDual d) :=
  let _ : T1Space (PilipovicFlatDual d) :=
    (withSeminorms_pilipovicDual d).T1_of_separating fun u hu ↦ by
      have ⟨α, hα⟩ : ∃ α, u.coeff α ≠ 0 := by
        by_contra! hall; exact hu (PilipovicFlatDual.ext (funext hall))
      exact ⟨⟨1, zero_lt_one⟩, ne_of_gt ((div_pos (norm_pos_iff.2 hα) (mul_pos
        (Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))) (by positivity))).trans_le
        (term_le_pilipovicDualSeminorm ⟨1, zero_lt_one⟩ u α))⟩
  inferInstance

theorem summable_half_pow_multiAbs (d : ℕ) :
    Summable fun α : Fin d → ℕ ↦ (1 / 2 : ℝ) ^ multiAbs α := by
  have hprod : ∀ n : ℕ, Summable fun α : Fin n → ℕ ↦ ∏ j : Fin n, (1 / 2 : ℝ) ^ (α j) := by
    intro n; induction n with
    | zero => exact (hasSum_fintype _).summable
    | succ n ih =>
      let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
        { toFun := fun α ↦ (α 0, fun j ↦ α j.succ), invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun α ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp
          right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
      have h1 : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact ((h1.mul_of_nonneg ih (fun _ ↦ by positivity)
          (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)).comp_injective e.injective).congr
        fun α ↦ by simp [e, Fin.prod_univ_succ, mul_comm]
  exact (hprod d).congr fun α ↦ by simp only [multiAbs, Finset.prod_pow_eq_pow_sum]

/-- Bilinear duality pairing `\eqref{Eq:FuncDistHermite}` between
$\mathcal{H}_\flat'(\mathbf{R}^d)$ and $\mathcal{H}_\flat(\mathbf{R}^d)$ with respect to the
real-valued orthonormal Hermite basis `SchwartzMap.hermitePiSchwartz`. -/
def pilipovicDualPairing (d : ℕ) (u : PilipovicFlatDual d) (φ : PilipovicFlat d) : ℂ :=
  ∑' α : Fin d → ℕ, u.coeff α * SchwartzMap.hermiteCoeffCLM d α φ.1

theorem pilipovicDualPairing_def (d : ℕ) (u : PilipovicFlatDual d) (φ : PilipovicFlat d) :
    pilipovicDualPairing d u φ =
      ∑' α : Fin d → ℕ, u.coeff α * SchwartzMap.hermiteCoeffCLM d α φ.1 := rfl

theorem norm_pairing_term_le {d : ℕ} {h : {r : ℝ // 0 < r}}
    (u : PilipovicFlatDual d) (ψ : PilipovicFlatStep d h) (α : Fin d → ℕ) :
    ‖u.coeff α * SchwartzMap.hermiteCoeffCLM d α ψ.1‖ ≤
      (pilipovicDualSeminorm d ⟨1 / (2 * h.1), one_div_pos.2 (mul_pos two_pos h.2)⟩ u *
        pilipovicStepNorm d h ψ) * (1 / 2 : ℝ) ^ multiAbs α := by
  let hDual : {r : ℝ // 0 < r} := ⟨1 / (2 * h.1), one_div_pos.2 (mul_pos two_pos h.2)⟩
  have hsqrt_ne : Real.sqrt (multiFactorial α) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))).ne'
  rw [norm_mul]
  have hprod : hDual.1 * h.1 = 1 / 2 := by simp only [hDual]; field_simp [h.2.ne']
  calc ‖u.coeff α‖ * ‖SchwartzMap.hermiteCoeffCLM d α ψ.1‖
      ≤ (pilipovicDualSeminorm d hDual u * (Real.sqrt (multiFactorial α) * hDual.1 ^ multiAbs α)) *
          (pilipovicStepNorm d h ψ * h.1 ^ multiAbs α / Real.sqrt (multiFactorial α)) :=
        mul_le_mul (norm_coeff_le_pilipovicDualSeminorm hDual u α)
          (norm_hermiteCoeffCLM_le_pilipovicStepNorm ψ α) (norm_nonneg _)
          (mul_nonneg (apply_nonneg _ _)
            (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hDual.2.le _)))
    _ = (pilipovicDualSeminorm d hDual u * pilipovicStepNorm d h ψ) * (hDual.1 * h.1) ^ multiAbs α *
          (Real.sqrt (multiFactorial α) / Real.sqrt (multiFactorial α)) := by rw [mul_pow]; ring
    _ = (pilipovicDualSeminorm d hDual u * pilipovicStepNorm d h ψ) * (1 / 2 : ℝ) ^ multiAbs α := by
        rw [hprod, div_self hsqrt_ne, mul_one]

theorem summable_pilipovicDualPairing_step {d : ℕ} {h : {r : ℝ // 0 < r}}
    (u : PilipovicFlatDual d) (ψ : PilipovicFlatStep d h) :
    Summable fun α : Fin d → ℕ ↦ u.coeff α * SchwartzMap.hermiteCoeffCLM d α ψ.1 :=
  Summable.of_norm_bounded ((summable_half_pow_multiAbs d).mul_left _) (norm_pairing_term_le u ψ)

theorem summable_pilipovicDualPairing {d : ℕ} (u : PilipovicFlatDual d) (φ : PilipovicFlat d) :
    Summable fun α : Fin d → ℕ ↦ u.coeff α * SchwartzMap.hermiteCoeffCLM d α φ.1 :=
  let ⟨h, hh, hφ⟩ := φ.2
  summable_pilipovicDualPairing_step u (⟨φ.1, hφ⟩ : PilipovicFlatStep d ⟨h, hh⟩)

theorem norm_pilipovicDualPairing_step_le {d : ℕ} {h : {r : ℝ // 0 < r}}
    (u : PilipovicFlatDual d) (ψ : PilipovicFlatStep d h) :
    ‖pilipovicDualPairing d u (pilipovicFlatStepIncl d h ψ)‖ ≤
      pilipovicDualSeminorm d ⟨1 / (2 * h.1), one_div_pos.2 (mul_pos two_pos h.2)⟩ u *
        pilipovicStepNorm d h ψ * (∑' α : Fin d → ℕ, (1 / 2 : ℝ) ^ multiAbs α) := by
  dsimp only [pilipovicDualPairing, pilipovicFlatStepIncl]
  have hsum := summable_pilipovicDualPairing_step u ψ
  exact (norm_tsum_le_tsum_norm hsum.norm).trans
    ((Summable.tsum_le_tsum (norm_pairing_term_le u ψ) hsum.norm
      ((summable_half_pow_multiAbs d).mul_left _)).trans_eq tsum_mul_left)

/-- For fixed `φ : PilipovicFlat d`, `u ↦ pilipovicDualPairing d u φ` is a continuous `ℂ`-linear
functional on $\mathcal{H}_\flat'(\mathbf{R}^d)$. -/
def pilipovicDualPairingCLMLeft (d : ℕ) (φ : PilipovicFlat d) : PilipovicFlatDual d →L[ℂ] ℂ :=
  let h : {r : ℝ // 0 < r} := ⟨φ.2.choose, φ.2.choose_spec.1⟩
  let ψ : PilipovicFlatStep d h := ⟨φ.1, φ.2.choose_spec.2⟩
  let hDual : {r : ℝ // 0 < r} := ⟨1 / (2 * h.1), one_div_pos.2 (mul_pos two_pos h.2)⟩
  let C : ℝ := pilipovicStepNorm d h ψ * (∑' α : Fin d → ℕ, (1 / 2 : ℝ) ^ multiAbs α)
  let lm : PilipovicFlatDual d →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ pilipovicDualPairing d u φ
      map_add' := fun u v ↦ by
        dsimp only [pilipovicDualPairing]
        rw [← Summable.tsum_add (summable_pilipovicDualPairing u φ)
          (summable_pilipovicDualPairing v φ)]
        exact tsum_congr fun α ↦ by simp only [pilipovicFlatDual_add_coeff]; ring
      map_smul' := fun c u ↦ by
        dsimp only [pilipovicDualPairing, RingHom.id_apply, smul_eq_mul]
        rw [← tsum_mul_left]
        exact tsum_congr fun α ↦ by simp only [pilipovicFlatDual_smul_coeff]; ring }
  { toLinearMap := lm
    cont := by
      refine (withSeminorms_pilipovicDual d).continuous_normedSpace_rng ℂ lm
        ⟨{hDual}, C.toNNReal, fun u ↦ ?_⟩
      simp only [lm, Seminorm.comp_apply, coe_normSeminorm, smul_apply, Finset.sup_singleton,
        NNReal.smul_def, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
      exact ((Subtype.ext rfl : pilipovicFlatStepIncl d h ψ = φ) ▸
        norm_pilipovicDualPairing_step_le u ψ).trans
        ((by simp only [C]; ring : _ = C * pilipovicDualSeminorm d hDual u).trans_le
          (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (apply_nonneg _ _))) }

/-- For fixed `u : PilipovicFlatDual d`, `φ ↦ pilipovicDualPairing d u φ` is a continuous
`ℂ`-linear functional on $\mathcal{H}_\flat(\mathbf{R}^d)$. -/
def pilipovicDualPairingCLMRight (d : ℕ) (u : PilipovicFlatDual d) : PilipovicFlat d →L[ℂ] ℂ :=
  let lm : PilipovicFlat d →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ pilipovicDualPairing d u φ
      map_add' := fun φ ψ ↦ by
        dsimp only [pilipovicDualPairing]
        rw [← Summable.tsum_add (summable_pilipovicDualPairing u φ)
          (summable_pilipovicDualPairing u ψ)]
        exact tsum_congr fun α ↦ by simp only [Submodule.coe_add, map_add]; ring
      map_smul' := fun c φ ↦ by
        dsimp only [pilipovicDualPairing, RingHom.id_apply, smul_eq_mul]
        rw [← tsum_mul_left]
        exact tsum_congr fun α ↦ by simp only [Submodule.coe_smul, map_smul, smul_eq_mul]; ring }
  { toLinearMap := lm
    cont := by
      refine (continuous_iff_forall_comp_inductiveLimit (norm_withSeminorms ℂ ℂ)
        (pilipovicFlatStepIncl d) rfl lm).2 fun h ↦ ?_
      let hDual : {r : ℝ // 0 < r} := ⟨1 / (2 * h.1), one_div_pos.2 (mul_pos two_pos h.2)⟩
      let C : ℝ := pilipovicDualSeminorm d hDual u * (∑' α : Fin d → ℕ, (1 / 2 : ℝ) ^ multiAbs α)
      refine (norm_withSeminorms ℂ (PilipovicFlatStep d h)).continuous_normedSpace_rng ℂ _
        ⟨{()}, C.toNNReal, fun ψ ↦ ?_⟩
      simp only [lm, Seminorm.comp_apply, LinearMap.comp_apply, coe_normSeminorm, smul_apply,
        Finset.sup_singleton, NNReal.smul_def, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_pilipovicDualPairing_step_le u ψ).trans
        ((by change _ = C * pilipovicStepNorm d h ψ; simp only [C]; ring : _ = C * ‖ψ‖).trans_le
          (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg ψ))) }

/-! ### Gaussian test function and Lemma 2.1 -/

theorem inPilipovicFlat_gaussian (d : ℕ) : InPilipovicFlat d
    (((Real.pi ^ ((d : ℝ) / 4) : ℝ) : ℂ) • SchwartzMap.hermitePiSchwartz d 0) := by
  refine ⟨1, zero_lt_one, Real.pi ^ ((d : ℝ) / 4), fun _ ⟨α, hi⟩ ↦ ?_⟩; subst hi; dsimp only
  rw [map_smul, SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
  rcases eq_or_ne α 0 with rfl | hα
  · simp [abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _)]
  · simp [hα, Real.rpow_nonneg Real.pi_pos.le]

/-- The Gaussian test function $\phi(x) = e^{-\frac{1}{2}|x|^2}$ as an element of
$\mathcal{H}_\flat(\mathbf{R}^d)$. -/
def gaussianPilipovicFlat (d : ℕ) : PilipovicFlat d :=
  ⟨((Real.pi ^ ((d : ℝ) / 4) : ℝ) : ℂ) • SchwartzMap.hermitePiSchwartz d 0,
    inPilipovicFlat_gaussian d⟩

/-- Pointwise evaluation of `gaussianPilipovicFlat`: `φ(x) = exp (-(1 / 2) * ‖x‖ ^ 2)`. -/
@[simp, grind =]
theorem gaussianPilipovicFlat_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (gaussianPilipovicFlat d).1 x = Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  change (((Real.pi ^ ((d : ℝ) / 4) : ℝ) : ℂ) • SchwartzMap.hermitePiSchwartz d 0) x = _
  rw [smul_apply, SchwartzMap.hermitePiSchwartz_apply, smul_eq_mul]
  simp only [Pi.zero_apply, TauCeti.hermiteFunction_zero]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : ∏ _i : Fin d, Real.sqrt (Real.sqrt Real.pi) = Real.pi ^ ((d : ℝ) / 4) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hpi.le, ← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
    congr 1; ring
  have hnum : ∏ i : Fin d, Real.exp (-(x i ^ 2 / 2)) = Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    have hnorm : ‖x‖ ^ 2 = ∑ i : Fin d, x i ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
    rw [← Real.exp_sum, hnorm, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← Complex.ofReal_prod, Finset.prod_div_distrib, hnum, hden, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpi _).ne', Complex.ofReal_exp]; congr 1
  push_cast; ring

@[simp]
theorem pilipovicDualPairing_gaussian (d : ℕ) (u : PilipovicFlatDual d) :
    pilipovicDualPairing d u (gaussianPilipovicFlat d) =
      u.coeff 0 * ((Real.pi ^ ((d : ℝ) / 4) : ℝ) : ℂ) := by
  dsimp only [pilipovicDualPairing, gaussianPilipovicFlat]
  refine (tsum_eq_single (0 : Fin d → ℕ) fun α hα ↦ ?_).trans ?_
  · rw [map_smul, SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]; simp [hα]
  · rw [map_smul, SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]; simp

private theorem opNorm_bound_pos {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    (L : H →L[ℂ] ℂ) : ∃ C > 0, ∀ f : H, ‖L f‖ ≤ C * ‖f‖ :=
  ⟨‖L‖ + 1, by positivity, fun f ↦ (L.le_opNorm f).trans (by nlinarith [norm_nonneg f])⟩

/-- **Lemma 2.1**: if a seminormed/normed complex vector space
`H` maps continuously and `ℂ`-linearly into $\mathcal{H}_\flat'(\mathbf{R}^d)$, then the Gaussian
pairing $|\langle \iota f, \phi \rangle|$ is bounded by $C \|f\|_H$ for some $C > 0$. -/
theorem nonGaussAssump_of_continuous_pilipovicDual {d : ℕ} {H : Type*}
    [SeminormedAddCommGroup H] [NormedSpace ℂ H] (ι : H →L[ℂ] PilipovicFlatDual d) :
    ∃ C > 0, ∀ f : H, ‖pilipovicDualPairing d (ι f) (gaussianPilipovicFlat d)‖ ≤ C * ‖f‖ := by
  simpa [pilipovicDualPairingCLMLeft] using
    opNorm_bound_pos ((pilipovicDualPairingCLMLeft d (gaussianPilipovicFlat d)).comp ι)

end Papers.arxiv_2407_08435
