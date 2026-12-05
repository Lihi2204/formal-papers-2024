/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chávez, Lenin Quiñones Huatangari,
   "Vector valued piecewise continuous almost automorphic functions and some consequences",
   arXiv:2406.08088, https://arxiv.org/abs/2406.08088, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.AlmostAutomorphic
public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Discrete Bi-Almost Automorphic Exponential Dichotomy and Complex Linear Propagators

This module develops the discrete exponential dichotomy and continuous-time linear propagator
infrastructure used in Section 4.3 of Chávez and Quiñones Huatangari (`arXiv:2406.08088`), proved
completely under standard Lean axioms:

1. **Discrete Bi-almost automorphic functions**: `IsDiscreteBiAlmostAutomorphic` on `ℤ → ℤ → E`,
   its `_def`/`_iff` API, algebraic closure, diagonal-offset discrete almost automorphy, and
   pointwise vector evaluation.
2. **Discrete exponential dichotomy and Green series theorem**: `discreteGreen`,
   `HasDiscreteBiAAExpDichotomy`, `greenSum`, absolute summability and geometric norm bound
   `‖greenSum Y P h n‖ ≤ K * ((1 + exp (-α)) / (1 - exp (-α))) * ⨆ k, ‖h k‖`, difference equation
   `greenSum Y P h (n + 1) = C n (greenSum Y P h n) + h n`, `IsDiscreteAlmostAutomorphic` of
   `greenSum Y P h`, and uniqueness of bounded solutions.
3. **Complex continuous-time linear propagator**: `propagator A t s : E →L[ℂ] E` lifted from
   `Dynamics.linearODEEvol`, cocycle and differentiability laws, Grönwall bound, uniform almost
   automorphy on compact strips via perturbation integrals and dominated convergence, and variation
   of constants on `[a, b]` and `[n, n + 1]`.

## Main declarations

* `Papers.arxiv_2406_08088.IsDiscreteBiAlmostAutomorphic`
* `Papers.arxiv_2406_08088.discreteGreen`,
  `Papers.arxiv_2406_08088.HasDiscreteBiAAExpDichotomy`,
  `Papers.arxiv_2406_08088.greenSum`
* `Papers.arxiv_2406_08088.HasDiscreteBiAAExpDichotomy.isDiscreteAlmostAutomorphic_greenSum`,
  `Papers.arxiv_2406_08088.HasDiscreteBiAAExpDichotomy.eq_greenSum_of_isBounded`,
  `Papers.arxiv_2406_08088.HasDiscreteBiAAExpDichotomy.existsUnique_sol`
* `Papers.arxiv_2406_08088.propagator`, `Papers.arxiv_2406_08088.propagatorEquiv`,
  `Papers.arxiv_2406_08088.tendstoUniformlyOn_propagator_of_twoSided`,
  `Papers.arxiv_2406_08088.eq_propagator_add_integral_of_hasDerivAt`
-/

public section

namespace Papers.arxiv_2406_08088

open AlmostAutomorphic Filter MeasureTheory Set Topology

/-! ### 1. Discrete Bi-Almost Automorphic Functions -/

section DiscreteBiAA

variable {E : Type*} [NormedAddCommGroup E]

/-- A two-variable sequence `G : ℤ → ℤ → E` is **discrete Bi-almost automorphic** if every
integer shift sequence `s'` admits a subsequence `φ` and a limit `Gbar : ℤ → ℤ → E` with
two-way diagonal shift convergence `G(m + s'(φ k), n + s'(φ k)) → Gbar m n` and
`Gbar(m - s'(φ k), n - s'(φ k)) → G m n` pointwise on `ℤ × ℤ`. -/
def IsDiscreteBiAlmostAutomorphic (G : ℤ → ℤ → E) : Prop :=
  ∀ s' : ℕ → ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Gbar : ℤ → ℤ → E, ∀ m n : ℤ,
    Tendsto (fun k ↦ G (m + s' (φ k)) (n + s' (φ k))) atTop (𝓝 (Gbar m n)) ∧
    Tendsto (fun k ↦ Gbar (m - s' (φ k)) (n - s' (φ k))) atTop (𝓝 (G m n))

/-- Definitional unfolding of `IsDiscreteBiAlmostAutomorphic`. -/
theorem isDiscreteBiAlmostAutomorphic_def (G : ℤ → ℤ → E) :
    IsDiscreteBiAlmostAutomorphic G =
      (∀ s' : ℕ → ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Gbar : ℤ → ℤ → E, ∀ m n : ℤ,
        Tendsto (fun k ↦ G (m + s' (φ k)) (n + s' (φ k))) atTop (𝓝 (Gbar m n)) ∧
        Tendsto (fun k ↦ Gbar (m - s' (φ k)) (n - s' (φ k))) atTop (𝓝 (G m n))) := by rfl

/-- Characterization of `IsDiscreteBiAlmostAutomorphic`. -/
@[simp, grind =]
theorem isDiscreteBiAlmostAutomorphic_iff {G : ℤ → ℤ → E} :
    IsDiscreteBiAlmostAutomorphic G ↔
      ∀ s' : ℕ → ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Gbar : ℤ → ℤ → E, ∀ m n : ℤ,
        Tendsto (fun k ↦ G (m + s' (φ k)) (n + s' (φ k))) atTop (𝓝 (Gbar m n)) ∧
        Tendsto (fun k ↦ Gbar (m - s' (φ k)) (n - s' (φ k))) atTop (𝓝 (G m n)) := by rfl

/-- Every constant two-variable sequence `ℤ → ℤ → E` is discrete Bi-almost automorphic. -/
theorem isDiscreteBiAlmostAutomorphic_const (c : E) :
    IsDiscreteBiAlmostAutomorphic (fun _ _ : ℤ ↦ c) := fun _ ↦
  ⟨id, strictMono_id, fun _ _ ↦ c, fun _ _ ↦ ⟨tendsto_const_nhds, tendsto_const_nhds⟩⟩

/-- Pointwise sum of two discrete Bi-almost automorphic functions is discrete Bi-almost
automorphic. -/
theorem IsDiscreteBiAlmostAutomorphic.add {G₁ G₂ : ℤ → ℤ → E}
    (h₁ : IsDiscreteBiAlmostAutomorphic G₁) (h₂ : IsDiscreteBiAlmostAutomorphic G₂) :
    IsDiscreteBiAlmostAutomorphic (fun m n ↦ G₁ m n + G₂ m n) := by
  intro s'
  obtain ⟨φ₁, hφ₁, Gbar₁, hlim₁⟩ := h₁ s'
  obtain ⟨φ₂, hφ₂, Gbar₂, hlim₂⟩ := h₂ (s' ∘ φ₁)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun m n ↦ Gbar₁ m n + Gbar₂ m n, fun m n ↦ ⟨?_, ?_⟩⟩
  · simpa [Function.comp_def] using ((hlim₁ m n).1.comp hφ₂.tendsto_atTop).add (hlim₂ m n).1
  · simpa [Function.comp_def] using ((hlim₁ m n).2.comp hφ₂.tendsto_atTop).add (hlim₂ m n).2

/-- Negation of a discrete Bi-almost automorphic function is discrete Bi-almost automorphic. -/
theorem IsDiscreteBiAlmostAutomorphic.neg {G : ℤ → ℤ → E}
    (hG : IsDiscreteBiAlmostAutomorphic G) :
    IsDiscreteBiAlmostAutomorphic (fun m n ↦ -G m n) := fun s' ↦ by
  obtain ⟨φ, hφ, Gbar, hlim⟩ := hG s'
  refine ⟨φ, hφ, fun m n ↦ -Gbar m n, fun m n ↦ ⟨?_, ?_⟩⟩
  · simpa using (hlim m n).1.neg
  · simpa using (hlim m n).2.neg

/-- Difference of two discrete Bi-almost automorphic functions is discrete Bi-almost
automorphic. -/
theorem IsDiscreteBiAlmostAutomorphic.sub {G₁ G₂ : ℤ → ℤ → E}
    (h₁ : IsDiscreteBiAlmostAutomorphic G₁) (h₂ : IsDiscreteBiAlmostAutomorphic G₂) :
    IsDiscreteBiAlmostAutomorphic (fun m n ↦ G₁ m n - G₂ m n) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar multiple of a discrete Bi-almost automorphic function is discrete Bi-almost
automorphic. -/
theorem IsDiscreteBiAlmostAutomorphic.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) {G : ℤ → ℤ → E} (hG : IsDiscreteBiAlmostAutomorphic G) :
    IsDiscreteBiAlmostAutomorphic (fun m n ↦ c • G m n) := fun s' ↦ by
  obtain ⟨φ, hφ, Gbar, hlim⟩ := hG s'
  refine ⟨φ, hφ, fun m n ↦ c • Gbar m n, fun m n ↦ ⟨?_, ?_⟩⟩
  · simpa using (hlim m n).1.const_smul c
  · simpa using (hlim m n).2.const_smul c

/-- Evaluating a discrete Bi-almost automorphic operator family at a fixed vector yields a
discrete Bi-almost automorphic vector function. -/
theorem IsDiscreteBiAlmostAutomorphic.apply_right {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : ℤ → ℤ → (E →L[𝕜] F)} (hG : IsDiscreteBiAlmostAutomorphic G) (x : E) :
    IsDiscreteBiAlmostAutomorphic (fun m n ↦ G m n x) := fun s' ↦ by
  obtain ⟨φ, hφ, Gbar, hlim⟩ := hG s'
  refine ⟨φ, hφ, fun m n ↦ Gbar m n x, fun m n ↦ ⟨?_, ?_⟩⟩
  · exact (ContinuousLinearMap.apply 𝕜 F x).continuous.continuousAt.tendsto.comp (hlim m n).1
  · exact (ContinuousLinearMap.apply 𝕜 F x).continuous.continuousAt.tendsto.comp (hlim m n).2

/-- Restricting a discrete Bi-almost automorphic function to any offset diagonal `n ↦ G (n + d) n`
yields a discrete almost automorphic sequence. -/
theorem IsDiscreteBiAlmostAutomorphic.diag_offset {G : ℤ → ℤ → E}
    (hG : IsDiscreteBiAlmostAutomorphic G) (d : ℤ) :
    IsDiscreteAlmostAutomorphic (fun n : ℤ ↦ G (n + d) n) := by
  rw [isDiscreteAlmostAutomorphic_iff]
  intro s'
  obtain ⟨φ, hφ, Gbar, hlim⟩ := hG s'
  refine ⟨φ, hφ, fun n : ℤ ↦ Gbar (n + d) n, fun n ↦ ⟨?_, ?_⟩⟩
  · simpa only [add_right_comm] using (hlim (n + d) n).1
  · simpa only [add_sub_right_comm] using (hlim (n + d) n).2

end DiscreteBiAA

/-! ### 2. Discrete Exponential Dichotomy and the Green Series Theorem -/

section DiscreteDichotomy

section Defs

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Discrete Green operator `G(m, n)` associated to an invertible fundamental family
`Y : ℤ → (E ≃L[𝕜] E)` and an idempotent projection `P : E →L[𝕜] E`. -/
noncomputable def discreteGreen (Y : ℤ → (E ≃L[𝕜] E)) (P : E →L[𝕜] E) (m n : ℤ) :
    E →L[𝕜] E :=
  if n ≤ m then
    (Y m : E →L[𝕜] E).comp (P.comp ((Y n).symm : E →L[𝕜] E))
  else
    -((Y m : E →L[𝕜] E).comp ((1 - P).comp ((Y n).symm : E →L[𝕜] E)))

/-- Definitional unfolding of `discreteGreen`. -/
theorem discreteGreen_def (Y : ℤ → (E ≃L[𝕜] E)) (P : E →L[𝕜] E) (m n : ℤ) :
    discreteGreen Y P m n =
      if n ≤ m then
        (Y m : E →L[𝕜] E).comp (P.comp ((Y n).symm : E →L[𝕜] E))
      else
        -((Y m : E →L[𝕜] E).comp ((1 - P).comp ((Y n).symm : E →L[𝕜] E))) := by rfl

@[simp, grind =]
theorem discreteGreen_of_le (Y : ℤ → (E ≃L[𝕜] E)) (P : E →L[𝕜] E) {m n : ℤ} (h : n ≤ m) :
    discreteGreen Y P m n =
      (Y m : E →L[𝕜] E).comp (P.comp ((Y n).symm : E →L[𝕜] E)) := by
  simp [discreteGreen, h]

@[simp, grind =]
theorem discreteGreen_of_gt (Y : ℤ → (E ≃L[𝕜] E)) (P : E →L[𝕜] E) {m n : ℤ} (h : m < n) :
    discreteGreen Y P m n =
      -((Y m : E →L[𝕜] E).comp ((1 - P).comp ((Y n).symm : E →L[𝕜] E))) := by
  simp [discreteGreen, not_le.mpr h]

/-- Fundamental Green jump identity: `G(n + 1, k + 1) - C(n) ∘ G(n, k + 1) = δ_{k, n} Id`. -/
theorem discreteGreen_succ_sub_comp {C : ℤ → (E →L[𝕜] E)} {Y : ℤ → (E ≃L[𝕜] E)}
    (hYC : ∀ n : ℤ, (Y (n + 1) : E →L[𝕜] E) = (C n).comp (Y n : E →L[𝕜] E))
    (P : E →L[𝕜] E) (n k : ℤ) :
    discreteGreen Y P (n + 1) (k + 1) - (C n).comp (discreteGreen Y P n (k + 1)) =
      if k = n then ContinuousLinearMap.id 𝕜 E else 0 := by
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · rw [discreteGreen_of_le Y P (by omega), discreteGreen_of_le Y P (by omega),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hkn.ne)]
    ext x
    have hYC_x := DFunLike.congr_fun (hYC n) (P ((Y (k + 1)).symm x))
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      zero_apply] at hYC_x ⊢
    rw [hYC_x, sub_self]
  · rw [discreteGreen_of_le Y P le_rfl, discreteGreen_of_gt Y P (lt_add_one k),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    ext x
    have hYC_x := DFunLike.congr_fun (hYC k) ((1 - P) ((Y (k + 1)).symm x))
    simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply, one_apply_eq_self,
      map_neg, sub_neg_eq_add] at hYC_x ⊢
    rw [← hYC_x, ← map_add, add_sub_cancel, ContinuousLinearEquiv.apply_symm_apply]
  · rw [discreteGreen_of_gt Y P (by omega), discreteGreen_of_gt Y P (by omega),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnk.ne')]
    ext x
    have hYC_x := DFunLike.congr_fun (hYC n) ((1 - P) ((Y (k + 1)).symm x))
    simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, zero_apply, map_neg, sub_neg_eq_add] at hYC_x ⊢
    rw [← hYC_x, neg_add_cancel]

/-- The linear difference system `y(n + 1) = C(n) y(n)` has a **discrete Bi-almost automorphic
exponential dichotomy** with parameters `(α, K, P)` and fundamental family `Y` if `α, K > 0`,
`P` is idempotent, `Y(n + 1) = C(n) ∘ Y(n)`, `‖G(m, n)‖ ≤ K exp (-α |m - n|)`, and `G` is
discrete Bi-almost automorphic. -/
def HasDiscreteBiAAExpDichotomy (C : ℤ → (E →L[𝕜] E)) (α K : ℝ) (P : E →L[𝕜] E)
    (Y : ℤ → (E ≃L[𝕜] E)) : Prop :=
  0 < α ∧ 0 < K ∧ IsIdempotentElem P ∧
    (∀ n : ℤ, (Y (n + 1) : E →L[𝕜] E) = (C n).comp (Y n : E →L[𝕜] E)) ∧
    (∀ m n : ℤ, ‖discreteGreen Y P m n‖ ≤ K * Real.exp (-α * |(m : ℝ) - (n : ℝ)|)) ∧
    IsDiscreteBiAlmostAutomorphic (discreteGreen Y P)

/-- Definitional unfolding of `HasDiscreteBiAAExpDichotomy`. -/
theorem hasDiscreteBiAAExpDichotomy_def (C : ℤ → (E →L[𝕜] E)) (α K : ℝ) (P : E →L[𝕜] E)
    (Y : ℤ → (E ≃L[𝕜] E)) :
    HasDiscreteBiAAExpDichotomy C α K P Y =
      (0 < α ∧ 0 < K ∧ IsIdempotentElem P ∧
        (∀ n : ℤ, (Y (n + 1) : E →L[𝕜] E) = (C n).comp (Y n : E →L[𝕜] E)) ∧
        (∀ m n : ℤ, ‖discreteGreen Y P m n‖ ≤ K * Real.exp (-α * |(m : ℝ) - (n : ℝ)|)) ∧
        IsDiscreteBiAlmostAutomorphic (discreteGreen Y P)) := by rfl

/-- Characterization of `HasDiscreteBiAAExpDichotomy`. -/
@[simp, grind =]
theorem hasDiscreteBiAAExpDichotomy_iff {C : ℤ → (E →L[𝕜] E)} {α K : ℝ} {P : E →L[𝕜] E}
    {Y : ℤ → (E ≃L[𝕜] E)} :
    HasDiscreteBiAAExpDichotomy C α K P Y ↔
      0 < α ∧ 0 < K ∧ IsIdempotentElem P ∧
        (∀ n : ℤ, (Y (n + 1) : E →L[𝕜] E) = (C n).comp (Y n : E →L[𝕜] E)) ∧
        (∀ m n : ℤ, ‖discreteGreen Y P m n‖ ≤ K * Real.exp (-α * |(m : ℝ) - (n : ℝ)|)) ∧
        IsDiscreteBiAlmostAutomorphic (discreteGreen Y P) := by rfl

/-- Green series candidate `∑' k : ℤ, G(n, k + 1) (h k)` of `x(n + 1) = C(n) x(n) + h(n)`. -/
noncomputable def greenSum (Y : ℤ → (E ≃L[𝕜] E)) (P : E →L[𝕜] E) (h : ℤ → E) (n : ℤ) : E :=
  ∑' k : ℤ, discreteGreen Y P n (k + 1) (h k)

/-- Definitional unfolding of `greenSum`. -/
theorem greenSum_def (Y : ℤ → (E ≃L[𝕜] E)) (P : E →L[𝕜] E) (h : ℤ → E) (n : ℤ) :
    greenSum Y P h n = ∑' k : ℤ, discreteGreen Y P n (k + 1) (h k) := by rfl

@[simp, grind =]
theorem greenSum_apply (Y : ℤ → (E ≃L[𝕜] E)) (P : E →L[𝕜] E) (h : ℤ → E) (n : ℤ) :
    greenSum Y P h n = ∑' k : ℤ, discreteGreen Y P n (k + 1) (h k) := by rfl

end Defs

section GeometricSum

private def intSplitEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | .inl m => Int.ofNat m
    | .inr m => Int.negSucc m
  invFun
    | .ofNat m => .inl m
    | .negSucc m => .inr m
  left_inv x := by cases x <;> rfl
  right_inv z := by cases z <;> rfl

private lemma hasSum_exp_neg_mul_abs_int_zero {α : ℝ} (hα : 0 < α) :
    HasSum (fun j : ℤ ↦ Real.exp (-α * |(j : ℝ)|))
      ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) := by
  let f : ℕ ⊕ ℕ → ℝ := fun c ↦ Real.exp (-α * |(intSplitEquiv c : ℝ)|)
  rw [← intSplitEquiv.hasSum_iff]
  have hr : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hgeom := hasSum_geometric_of_lt_one hr hlt
  have h1 : HasSum (f ∘ Sum.inl) (1 - Real.exp (-α))⁻¹ := hgeom.congr_fun fun m ↦ by
    dsimp [f, intSplitEquiv]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m), ← Real.exp_nat_mul]
    congr 1; ring
  have h2 : HasSum (f ∘ Sum.inr) (Real.exp (-α) * (1 - Real.exp (-α))⁻¹) :=
    (hgeom.mul_left (Real.exp (-α))).congr_fun fun m ↦ by
      dsimp [f, intSplitEquiv]
      rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity), ← Real.exp_nat_mul,
        ← Real.exp_add]
      congr 1; push_cast; ring
  have hsum := h1.sum h2
  rw [show (1 - Real.exp (-α))⁻¹ + Real.exp (-α) * (1 - Real.exp (-α))⁻¹ =
    (1 + Real.exp (-α)) / (1 - Real.exp (-α)) by ring] at hsum
  exact hsum

private def shiftSubEquiv (n : ℤ) : ℤ ≃ ℤ where
  toFun j := n - 1 - j
  invFun k := n - 1 - k
  left_inv _ := by ring
  right_inv _ := by ring

/-- Summability of the exponential Green kernel `k ↦ exp (-α |n - (k + 1)|)` over `ℤ`. -/
theorem summable_exp_neg_mul_abs_int {α : ℝ} (hα : 0 < α) (n : ℤ) :
    Summable (fun k : ℤ ↦ Real.exp (-α * |(n : ℝ) - ((k + 1 : ℤ) : ℝ)|)) := by
  rw [← (shiftSubEquiv n).summable_iff]
  refine (hasSum_exp_neg_mul_abs_int_zero hα).summable.congr fun j ↦ ?_
  have heq : (n : ℝ) - (((shiftSubEquiv n j + 1 : ℤ) : ℝ)) = (j : ℝ) := by
    change (n : ℝ) - (((n - 1 - j + 1 : ℤ) : ℝ)) = (j : ℝ)
    push_cast; ring
  change Real.exp (-α * |(j : ℝ)|) = Real.exp (-α * |(n : ℝ) - ((shiftSubEquiv n j + 1 : ℤ) : ℝ)|)
  rw [heq]

/-- Closed-form geometric sum `∑' k : ℤ, exp (-α |n - (k + 1)|) = (1 + exp (-α)) / (1 - exp (-α))`
for `α > 0`. -/
theorem tsum_exp_neg_mul_abs_int {α : ℝ} (hα : 0 < α) (n : ℤ) :
    (∑' k : ℤ, Real.exp (-α * |(n : ℝ) - ((k + 1 : ℤ) : ℝ)|)) =
      (1 + Real.exp (-α)) / (1 - Real.exp (-α)) := by
  rw [← (shiftSubEquiv n).tsum_eq]
  have hcongr : (∑' j : ℤ, Real.exp (-α * |(n : ℝ) - ((shiftSubEquiv n j + 1 : ℤ) : ℝ)|)) =
      ∑' j : ℤ, Real.exp (-α * |(j : ℝ)|) := tsum_congr fun j ↦ by
    have heq : (n : ℝ) - (((shiftSubEquiv n j + 1 : ℤ) : ℝ)) = (j : ℝ) := by
      change (n : ℝ) - (((n - 1 - j + 1 : ℤ) : ℝ)) = (j : ℝ)
      push_cast; ring
    rw [heq]
  exact hcongr.trans (hasSum_exp_neg_mul_abs_int_zero hα).tsum_eq

end GeometricSum

section GreenSeries

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Any bounded homogeneous solution `z (n + 1) = C n (z n)` of a discrete exponentially
dichotomic system vanishes identically on `ℤ`. -/
theorem HasDiscreteBiAAExpDichotomy.eq_zero_of_isBounded_homog {C : ℤ → (E →L[𝕜] E)}
    {α K : ℝ} {P : E →L[𝕜] E} {Y : ℤ → (E ≃L[𝕜] E)}
    (hdich : HasDiscreteBiAAExpDichotomy C α K P Y) {z : ℤ → E}
    (hbdd : Bornology.IsBounded (Set.range z)) (hz : ∀ n : ℤ, z (n + 1) = C n (z n)) :
    z = 0 := by
  rcases hdich with ⟨hα, hK, -, hYC, hGnorm, -⟩
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hzB : ∀ n : ℤ, ‖z n‖ ≤ max B 0 := fun n ↦ (hB _ ⟨n, rfl⟩).trans (le_max_left B 0)
  set v : E := (Y 0).symm (z 0)
  have hzn_pos : ∀ m : ℕ, z (m : ℤ) = Y (m : ℤ) v := by
    intro m
    induction m with
    | zero => simp [v]
    | succ m ih =>
      rw [Nat.cast_succ, hz (m : ℤ), ih]
      exact (DFunLike.congr_fun (hYC (m : ℤ)) v).symm
  have hzn_neg : ∀ m : ℕ, z (-(m : ℤ)) = Y (-(m : ℤ)) v := by
    intro m
    induction m with
    | zero => simp [v]
    | succ m ih =>
      have hm_eq : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
      have hstep : Y (-(m : ℤ)) v = C (-((m + 1 : ℕ) : ℤ)) (z (-((m + 1 : ℕ) : ℤ))) := by
        rw [← ih, ← hz (-((m + 1 : ℕ) : ℤ)), hm_eq]
      have hYC_step := DFunLike.congr_fun (hYC (-((m + 1 : ℕ) : ℤ)))
        ((Y (-((m + 1 : ℕ) : ℤ))).symm (z (-((m + 1 : ℕ) : ℤ))))
      simp only [hm_eq, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] at hYC_step
      have hv_eq : v = (Y (-((m + 1 : ℕ) : ℤ))).symm (z (-((m + 1 : ℕ) : ℤ))) :=
        (Y (-(m : ℤ))).injective (hstep.trans hYC_step.symm)
      change z (-((m + 1 : ℕ) : ℤ)) = Y (-((m + 1 : ℕ) : ℤ)) v
      rw [hv_eq, ContinuousLinearEquiv.apply_symm_apply]
  have hz_all : ∀ n : ℤ, z n = Y n v := fun n ↦ by
    cases n with
    | ofNat m => exact hzn_pos m
    | negSucc m =>
      have : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
      rw [this]; exact hzn_neg (m + 1)
  have hw1_le : ∀ m : ℕ, ‖Y 0 (P v)‖ ≤ K * Real.exp (-α * (m : ℝ)) * max B 0 := fun m ↦ by
    have hrep : Y 0 (P v) = discreteGreen Y P 0 (-(m : ℤ)) (z (-(m : ℤ))) := by
      rw [hz_all (-(m : ℤ)), discreteGreen_of_le Y P (by omega)]
      simp [ContinuousLinearMap.comp_apply]
    rw [hrep]
    refine ((discreteGreen Y P 0 (-(m : ℤ))).le_opNorm _).trans ?_
    have hgn : ‖discreteGreen Y P 0 (-(m : ℤ))‖ ≤ K * Real.exp (-α * (m : ℝ)) := by
      refine (hGnorm 0 (-(m : ℤ))).trans_eq ?_
      congr 2; push_cast; rw [sub_neg_eq_add, zero_add, abs_of_nonneg (Nat.cast_nonneg m)]
    exact mul_le_mul hgn (hzB _) (norm_nonneg _) (by positivity)
  have hw2_le : ∀ m : ℕ, ‖Y 0 ((1 - P) v)‖ ≤ K * Real.exp (-α * ((m : ℝ) + 1)) * max B 0 :=
    fun m ↦ by
      have hrep : Y 0 ((1 - P) v) = -(discreteGreen Y P 0 ((m + 1 : ℕ) : ℤ)
          (z ((m + 1 : ℕ) : ℤ))) := by
        rw [hz_all ((m + 1 : ℕ) : ℤ), discreteGreen_of_gt Y P (by omega)]
        simp [ContinuousLinearMap.comp_apply]
      rw [hrep, norm_neg]
      refine ((discreteGreen Y P 0 ((m + 1 : ℕ) : ℤ)).le_opNorm _).trans ?_
      have hgn : ‖discreteGreen Y P 0 ((m + 1 : ℕ) : ℤ)‖ ≤
          K * Real.exp (-α * ((m : ℝ) + 1)) := by
        refine (hGnorm 0 ((m + 1 : ℕ) : ℤ)).trans_eq ?_
        congr 2; push_cast; rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_mul hgn (hzB _) (norm_nonneg _) (by positivity)
  have hpow : Tendsto (fun m : ℕ ↦ (Real.exp (-α)) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
  have htend1 : Tendsto (fun m : ℕ ↦ K * Real.exp (-α * (m : ℝ)) * max B 0) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ K * (Real.exp (-α)) ^ m * max B 0) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := K)).mul hpow).mul (tendsto_const_nhds (x := max B 0))
    refine h1.congr fun m ↦ ?_
    rw [← Real.exp_nat_mul]; congr 3; ring
  have htend2 : Tendsto (fun m : ℕ ↦ K * Real.exp (-α * ((m : ℝ) + 1)) * max B 0)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ K * (Real.exp (-α) * (Real.exp (-α)) ^ m) * max B 0)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := K)).mul
        ((tendsto_const_nhds (x := Real.exp (-α))).mul hpow)).mul
        (tendsto_const_nhds (x := max B 0))
    refine h1.congr fun m ↦ ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 3; ring
  have hv0 : v = 0 := by
    have hp : P v = 0 := (Y 0).injective <| by
      simpa only [map_zero] using
        norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend1 hw1_le)
    have hq : (1 - P) v = 0 := (Y 0).injective <| by
      simpa only [map_zero] using
        norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend2 hw2_le)
    calc v = P v + (1 - P) v := by change v = P v + (v - P v); abel
      _ = 0 := by rw [hp, hq, add_zero]
  funext n
  change z n = 0
  rw [hz_all n, hv0, map_zero]

/-- Norm-summability of the Green series when `‖h k‖ ≤ M` for all `k : ℤ`. -/
theorem HasDiscreteBiAAExpDichotomy.summable_norm_greenSum_of_norm_le {C : ℤ → (E →L[𝕜] E)}
    {α K : ℝ} {P : E →L[𝕜] E} {Y : ℤ → (E ≃L[𝕜] E)}
    (hdich : HasDiscreteBiAAExpDichotomy C α K P Y) {h : ℤ → E} {M : ℝ}
    (hM : ∀ k : ℤ, ‖h k‖ ≤ M) (n : ℤ) :
    Summable (fun k : ℤ ↦ ‖discreteGreen Y P n (k + 1) (h k)‖) := by
  rcases hdich with ⟨hα, hK, -, -, hGnorm, -⟩
  have hM0 : 0 ≤ M := (norm_nonneg (h 0)).trans (hM 0)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_exp_neg_mul_abs_int hα n).mul_left (K * M))
  calc ‖discreteGreen Y P n (k + 1) (h k)‖
      ≤ ‖discreteGreen Y P n (k + 1)‖ * ‖h k‖ := (discreteGreen Y P n (k + 1)).le_opNorm _
    _ ≤ (K * Real.exp (-α * |(n : ℝ) - ((k + 1 : ℤ) : ℝ)|)) * M :=
        mul_le_mul (hGnorm n (k + 1)) (hM k) (norm_nonneg _) (by positivity)
    _ = (K * M) * Real.exp (-α * |(n : ℝ) - ((k + 1 : ℤ) : ℝ)|) := by ring

/-- Explicit geometric bound on the Green series when `‖h k‖ ≤ M` for all `k : ℤ`. -/
theorem HasDiscreteBiAAExpDichotomy.norm_greenSum_le {C : ℤ → (E →L[𝕜] E)}
    {α K : ℝ} {P : E →L[𝕜] E} {Y : ℤ → (E ≃L[𝕜] E)}
    (hdich : HasDiscreteBiAAExpDichotomy C α K P Y) {h : ℤ → E} {M : ℝ}
    (hM : ∀ k : ℤ, ‖h k‖ ≤ M) (n : ℤ) :
    ‖greenSum Y P h n‖ ≤ K * ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) * M := by
  have hsum_n := hdich.summable_norm_greenSum_of_norm_le hM n
  rcases hdich with ⟨hα, hK, -, -, hGnorm, -⟩
  have hM0 : 0 ≤ M := (norm_nonneg (h 0)).trans (hM 0)
  calc ‖greenSum Y P h n‖
      ≤ ∑' k : ℤ, ‖discreteGreen Y P n (k + 1) (h k)‖ := norm_tsum_le_tsum_norm hsum_n
    _ ≤ ∑' k : ℤ, (K * M) * Real.exp (-α * |(n : ℝ) - ((k + 1 : ℤ) : ℝ)|) := by
        refine hsum_n.tsum_le_tsum (fun k ↦ ?_) ((summable_exp_neg_mul_abs_int hα n).mul_left _)
        calc ‖discreteGreen Y P n (k + 1) (h k)‖
            ≤ ‖discreteGreen Y P n (k + 1)‖ * ‖h k‖ :=
              (discreteGreen Y P n (k + 1)).le_opNorm _
          _ ≤ (K * Real.exp (-α * |(n : ℝ) - ((k + 1 : ℤ) : ℝ)|)) * M :=
              mul_le_mul (hGnorm n (k + 1)) (hM k) (norm_nonneg _) (by positivity)
          _ = (K * M) * Real.exp (-α * |(n : ℝ) - ((k + 1 : ℤ) : ℝ)|) := by ring
    _ = K * ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) * M := by
        rw [tsum_mul_left, tsum_exp_neg_mul_abs_int hα n]; ring

/-- Supremum-norm bound on `greenSum Y P h` for discrete almost automorphic forcing `h`. -/
theorem HasDiscreteBiAAExpDichotomy.norm_greenSum_le_iSup {C : ℤ → (E →L[𝕜] E)}
    {α K : ℝ} {P : E →L[𝕜] E} {Y : ℤ → (E ≃L[𝕜] E)}
    (hdich : HasDiscreteBiAAExpDichotomy C α K P Y) {h : ℤ → E}
    (hh : IsDiscreteAlmostAutomorphic h) (n : ℤ) :
    ‖greenSum Y P h n‖ ≤
      K * ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) * (⨆ k : ℤ, ‖h k‖) := by
  obtain ⟨M, -, hM⟩ := hh.exists_norm_le
  exact hdich.norm_greenSum_le (fun k ↦ le_ciSup ⟨M, by rintro _ ⟨j, rfl⟩; exact hM j⟩ k) n

variable [CompleteSpace E]

/-- Absolute summability of the Green series when `h` is uniformly bounded by `M`. -/
theorem HasDiscreteBiAAExpDichotomy.summable_greenSum_of_norm_le {C : ℤ → (E →L[𝕜] E)}
    {α K : ℝ} {P : E →L[𝕜] E} {Y : ℤ → (E ≃L[𝕜] E)}
    (hdich : HasDiscreteBiAAExpDichotomy C α K P Y) {h : ℤ → E} {M : ℝ}
    (hM : ∀ k : ℤ, ‖h k‖ ≤ M) (n : ℤ) :
    Summable (fun k : ℤ ↦ discreteGreen Y P n (k + 1) (h k)) :=
  (hdich.summable_norm_greenSum_of_norm_le hM n).of_norm

/-- Absolute summability of the Green series for any discrete almost automorphic forcing `h`. -/
theorem HasDiscreteBiAAExpDichotomy.summable_greenSum {C : ℤ → (E →L[𝕜] E)}
    {α K : ℝ} {P : E →L[𝕜] E} {Y : ℤ → (E ≃L[𝕜] E)}
    (hdich : HasDiscreteBiAAExpDichotomy C α K P Y) {h : ℤ → E}
    (hh : IsDiscreteAlmostAutomorphic h) (n : ℤ) :
    Summable (fun k : ℤ ↦ discreteGreen Y P n (k + 1) (h k)) := by
  obtain ⟨M, -, hM⟩ := hh.exists_norm_le
  exact hdich.summable_greenSum_of_norm_le hM n

/-- `greenSum Y P h` solves the nonautonomous difference equation `x(n + 1) = C(n) x(n) + h(n)`.
-/
theorem HasDiscreteBiAAExpDichotomy.greenSum_succ {C : ℤ → (E →L[𝕜] E)}
    {α K : ℝ} {P : E →L[𝕜] E} {Y : ℤ → (E ≃L[𝕜] E)}
    (hdich : HasDiscreteBiAAExpDichotomy C α K P Y) {h : ℤ → E} {M : ℝ}
    (hM : ∀ k : ℤ, ‖h k‖ ≤ M) (n : ℤ) :
    greenSum Y P h (n + 1) = C n (greenSum Y P h n) + h n := by
  have hs1 := hdich.summable_greenSum_of_norm_le hM (n + 1)
  have hs0 := hdich.summable_greenSum_of_norm_le hM n
  have hsC : Summable (fun k : ℤ ↦ C n (discreteGreen Y P n (k + 1) (h k))) :=
    hs0.map (C n) (C n).continuous
  have hsub : greenSum Y P h (n + 1) - C n (greenSum Y P h n) = h n := by
    rw [greenSum_apply, greenSum_apply, (C n).map_tsum hs0, ← hs1.tsum_sub hsC]
    have hterm : (fun k : ℤ ↦ discreteGreen Y P (n + 1) (k + 1) (h k) -
        C n (discreteGreen Y P n (k + 1) (h k))) = fun k : ℤ ↦ if k = n then h k else 0 := by
      funext k
      have hid := DFunLike.congr_fun
        (discreteGreen_succ_sub_comp hdich.2.2.2.1 P n k) (h k)
      change (discreteGreen Y P (n + 1) (k + 1) - (C n).comp (discreteGreen Y P n (k + 1))) (h k) =
        if k = n then h k else 0
      rw [hid]; split_ifs <;> simp
    rw [hterm, tsum_ite_eq]
  exact eq_add_of_sub_eq' hsub

private lemma tendsto_clm_apply {𝕜' E' F' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAddCommGroup E'] [NormedSpace 𝕜' E'] [NormedAddCommGroup F'] [NormedSpace 𝕜' F']
    {T : ℕ → E' →L[𝕜'] F'} {v : ℕ → E'} {T₀ : E' →L[𝕜'] F'} {v₀ : E'}
    (hT : Tendsto T atTop (𝓝 T₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n ↦ T n (v n)) atTop (𝓝 (T₀ v₀)) := by
  have hsub : Tendsto (fun n ↦ T n (v n) - T₀ v₀) atTop (𝓝 0) := by
    have hnorm : ∀ n, ‖T n (v n) - T₀ v₀‖ ≤ ‖T n - T₀‖ * ‖v n‖ + ‖T₀‖ * ‖v n - v₀‖ := fun n ↦ by
      calc ‖T n (v n) - T₀ v₀‖
          = ‖(T n - T₀) (v n) + T₀ (v n - v₀)‖ := by
              rw [sub_apply, map_sub, sub_add_sub_cancel]
        _ ≤ ‖(T n - T₀) (v n)‖ + ‖T₀ (v n - v₀)‖ := norm_add_le _ _
        _ ≤ ‖T n - T₀‖ * ‖v n‖ + ‖T₀‖ * ‖v n - v₀‖ :=
              add_le_add ((T n - T₀).le_opNorm _) (T₀.le_opNorm _)
    have hlim : Tendsto (fun n ↦ ‖T n - T₀‖ * ‖v n‖ + ‖T₀‖ * ‖v n - v₀‖) atTop
        (𝓝 (0 * ‖v₀‖ + ‖T₀‖ * 0)) :=
      ((tendsto_iff_norm_sub_tendsto_zero.mp hT).mul hv.norm).add
        (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hv))
    rw [zero_mul, mul_zero, add_zero] at hlim
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa only [sub_zero] using squeeze_zero (fun _ ↦ norm_nonneg _) hnorm hlim)
  simpa using hsub.add_const (T₀ v₀)

/-- If `h : ℤ → E` is discrete almost automorphic and `C(n)` has a discrete Bi-almost automorphic
exponential dichotomy, then `greenSum Y P h` is discrete almost automorphic. -/
theorem HasDiscreteBiAAExpDichotomy.isDiscreteAlmostAutomorphic_greenSum {C : ℤ → (E →L[𝕜] E)}
    {α K : ℝ} {P : E →L[𝕜] E} {Y : ℤ → (E ≃L[𝕜] E)}
    (hdich : HasDiscreteBiAAExpDichotomy C α K P Y) {h : ℤ → E}
    (hh : IsDiscreteAlmostAutomorphic h) :
    IsDiscreteAlmostAutomorphic (greenSum Y P h) := by
  obtain ⟨M, -, hM⟩ := hh.exists_norm_le
  rcases hdich with ⟨hα, hK, -, -, hGnorm, hGaa⟩
  rw [isDiscreteAlmostAutomorphic_iff]
  intro s'
  obtain ⟨φ₁, hφ₁, Gbar, hGlim⟩ := hGaa s'
  rw [isDiscreteAlmostAutomorphic_iff] at hh
  obtain ⟨φ₂, hφ₂, hbar, hhlim⟩ := hh (s' ∘ φ₁)
  set φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hGbar_norm : ∀ m n : ℤ, ‖Gbar m n‖ ≤ K * Real.exp (-α * |(m : ℝ) - (n : ℝ)|) :=
    fun m n ↦ le_of_tendsto (hGlim m n).1.norm <| Filter.Eventually.of_forall fun j ↦ by
      simpa only [Int.cast_add, add_sub_add_right_eq_sub] using
        hGnorm (m + s' (φ₁ j)) (n + s' (φ₁ j))
  have hhbar_norm : ∀ k : ℤ, ‖hbar k‖ ≤ M := fun k ↦
    le_of_tendsto (hhlim k).1.norm <| Filter.Eventually.of_forall fun j ↦ hM _
  refine ⟨φ, hφ₁.comp hφ₂, fun n : ℤ ↦ ∑' k : ℤ, Gbar n (k + 1) (hbar k), fun n ↦ ⟨?_, ?_⟩⟩
  · have hbound := (summable_exp_neg_mul_abs_int hα n).mul_left (K * M)
    have hshift : (fun j : ℕ ↦ greenSum Y P h (n + s' (φ j))) =
        fun j : ℕ ↦ ∑' k : ℤ, discreteGreen Y P (n + s' (φ j)) ((k + 1) + s' (φ j))
          (h (k + s' (φ j))) := by
      funext j
      rw [greenSum_apply, ← (Equiv.addRight (s' (φ j))).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      simp only [Equiv.coe_addRight, add_right_comm]
    rw [hshift]
    refine tendsto_tsum_of_dominated_convergence hbound (fun k ↦
      tendsto_clm_apply ((hGlim n (k + 1)).1.comp hφ₂.tendsto_atTop) (hhlim k).1) ?_
    refine Filter.Eventually.of_forall fun j k ↦
      ((discreteGreen Y P _ _).le_opNorm _).trans ?_
    have hgn : ‖discreteGreen Y P (n + s' (φ j)) ((k + 1) + s' (φ j))‖ ≤
        K * Real.exp (-α * |(n : ℝ) - ((k + 1 : ℤ) : ℝ)|) := by
      simpa only [Int.cast_add, add_sub_add_right_eq_sub] using
        hGnorm (n + s' (φ j)) ((k + 1) + s' (φ j))
    exact (mul_le_mul hgn (hM _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · have hbound := (summable_exp_neg_mul_abs_int hα n).mul_left (K * M)
    have hshift : (fun j : ℕ ↦ ∑' k : ℤ, Gbar (n - s' (φ j)) (k + 1) (hbar k)) =
        fun j : ℕ ↦ ∑' k : ℤ, Gbar (n - s' (φ j)) ((k + 1) - s' (φ j)) (hbar (k - s' (φ j))) := by
      funext j
      rw [← (Equiv.subRight (s' (φ j))).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      simp only [Equiv.subRight_apply, sub_add_eq_add_sub]
    rw [hshift, greenSum_apply]
    refine tendsto_tsum_of_dominated_convergence hbound (fun k ↦
      tendsto_clm_apply ((hGlim n (k + 1)).2.comp hφ₂.tendsto_atTop) (hhlim k).2) ?_
    refine Filter.Eventually.of_forall fun j k ↦ ((Gbar _ _).le_opNorm _).trans ?_
    have hgn : ‖Gbar (n - s' (φ j)) ((k + 1) - s' (φ j))‖ ≤
        K * Real.exp (-α * |(n : ℝ) - ((k + 1 : ℤ) : ℝ)|) := by
      simpa only [Int.cast_sub, sub_sub_sub_cancel_right] using
        hGbar_norm (n - s' (φ j)) ((k + 1) - s' (φ j))
    exact (mul_le_mul hgn (hhbar_norm _) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Uniqueness of bounded solutions to `x(n + 1) = C(n) x(n) + h(n)`: every bounded solution
equals `greenSum Y P h`. -/
theorem HasDiscreteBiAAExpDichotomy.eq_greenSum_of_isBounded {C : ℤ → (E →L[𝕜] E)}
    {α K : ℝ} {P : E →L[𝕜] E} {Y : ℤ → (E ≃L[𝕜] E)}
    (hdich : HasDiscreteBiAAExpDichotomy C α K P Y) {h : ℤ → E}
    (hh : IsDiscreteAlmostAutomorphic h) {x : ℤ → E}
    (hbdd : Bornology.IsBounded (Set.range x)) (hx : ∀ n : ℤ, x (n + 1) = C n (x n) + h n) :
    x = greenSum Y P h := by
  obtain ⟨M, -, hM⟩ := hh.exists_norm_le
  have hgaa := hdich.isDiscreteAlmostAutomorphic_greenSum hh
  have hdiff_bdd : Bornology.IsBounded (Set.range (x - greenSum Y P h)) := by
    obtain ⟨B₁, hB₁⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨B₂, hB₂⟩ := isBounded_iff_forall_norm_le.mp hgaa.isBounded_range
    refine isBounded_iff_forall_norm_le.mpr ⟨B₁ + B₂, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hB₁ _ ⟨n, rfl⟩) (hB₂ _ ⟨n, rfl⟩))
  have hdiff_homog : ∀ n : ℤ, (x - greenSum Y P h) (n + 1) = C n ((x - greenSum Y P h) n) :=
    fun n ↦ by simp only [Pi.sub_apply, hx n, hdich.greenSum_succ hM n, map_sub]; abel
  exact sub_eq_zero.mp (hdich.eq_zero_of_isBounded_homog hdiff_bdd hdiff_homog)

/-- Existence and uniqueness of a discrete almost automorphic solution to
`x(n + 1) = C(n) x(n) + h(n)` under a discrete Bi-almost automorphic exponential dichotomy. -/
theorem HasDiscreteBiAAExpDichotomy.existsUnique_sol {C : ℤ → (E →L[𝕜] E)}
    {α K : ℝ} {P : E →L[𝕜] E} {Y : ℤ → (E ≃L[𝕜] E)}
    (hdich : HasDiscreteBiAAExpDichotomy C α K P Y) {h : ℤ → E}
    (hh : IsDiscreteAlmostAutomorphic h) :
    ∃! x : ℤ → E, IsDiscreteAlmostAutomorphic x ∧
      ∀ n : ℤ, x (n + 1) = C n (x n) + h n := by
  obtain ⟨M, -, hM⟩ := hh.exists_norm_le
  refine ⟨greenSum Y P h, ⟨hdich.isDiscreteAlmostAutomorphic_greenSum hh,
    hdich.greenSum_succ hM⟩, fun x ⟨hxaa, hx⟩ ↦
      hdich.eq_greenSum_of_isBounded hh hxaa.isBounded_range hx⟩

end GreenSeries

section DiscreteWitnesses

/-- Non-vacuity positive witness: on any nontrivial Banach space `E` over `𝕜`, the contracting
system `C(n) = (1 / 2) • Id` admits a discrete Bi-almost automorphic exponential dichotomy with
`α = log 2`, `K = 1`, and `P = Id`. -/
theorem hasDiscreteBiAAExpDichotomy_half_id {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    (hnorm2 : ‖(2 : 𝕜)‖ = 2) :
    ∃ Y : ℤ → (E ≃L[𝕜] E), HasDiscreteBiAAExpDichotomy
      (fun _ : ℤ ↦ ((2 : 𝕜)⁻¹) • ContinuousLinearMap.id 𝕜 E)
      (Real.log 2) 1 (ContinuousLinearMap.id 𝕜 E) Y := by
  have h2ne : (2 : 𝕜) ≠ 0 := by norm_num
  let Y : ℤ → (E ≃L[𝕜] E) := fun n ↦ ContinuousLinearEquiv.equivOfInverse
    (((2 : 𝕜) ^ (-n)) • ContinuousLinearMap.id 𝕜 E)
    (((2 : 𝕜) ^ n) • ContinuousLinearMap.id 𝕜 E)
    (fun x ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← zpow_add₀ h2ne,
        add_neg_cancel, zpow_zero, one_smul])
    (fun x ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← zpow_add₀ h2ne,
        neg_add_cancel, zpow_zero, one_smul])
  have hY_apply : ∀ (n : ℤ) (x : E), Y n x = ((2 : 𝕜) ^ (-n)) • x := fun _ _ ↦ rfl
  have hY_symm : ∀ (n : ℤ) (x : E), (Y n).symm x = ((2 : 𝕜) ^ n) • x := fun _ _ ↦ rfl
  have hgreen : ∀ m n : ℤ,
      discreteGreen Y (ContinuousLinearMap.id 𝕜 E) m n =
        if n ≤ m then ((2 : 𝕜) ^ (n - m)) • ContinuousLinearMap.id 𝕜 E else 0 := by
    intro m n
    by_cases hnm : n ≤ m
    · rw [discreteGreen_of_le _ _ hnm, ite_eq_left_iff.mpr (fun h ↦ absurd hnm h)]
      ext x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        hY_apply, hY_symm, ContinuousLinearMap.id_apply, smul_apply]
      rw [smul_smul, ← zpow_add₀ h2ne, neg_add_eq_sub]
    · rw [discreteGreen_of_gt _ _ (lt_of_not_ge hnm), ite_eq_right_iff.mpr (fun h ↦ absurd h hnm)]
      ext x
      simp [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self]
  refine ⟨Y, Real.log_pos one_lt_two, zero_lt_one, by ext x; simp, fun n ↦ ?_, fun m n ↦ ?_, ?_⟩
  · ext x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hY_apply, ContinuousLinearMap.id_apply, smul_apply]
    rw [smul_smul, ← zpow_neg_one, ← zpow_add₀ h2ne, show (-1 : ℤ) + -n = -(n + 1) by ring]
  · rw [hgreen m n]
    split_ifs with hnm
    · rw [one_mul, norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_zpow, hnorm2,
        ← Real.rpow_intCast (2 : ℝ) (n - m), Real.rpow_def_of_pos (by norm_num),
        abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hnm))]
      exact le_of_eq (congrArg Real.exp (by push_cast; ring))
    · rw [norm_zero, one_mul]; exact (Real.exp_pos _).le
  · intro s'
    refine ⟨id, strictMono_id, discreteGreen Y (ContinuousLinearMap.id 𝕜 E), fun m n ↦ ?_⟩
    have hshift : ∀ k : ℤ, discreteGreen Y (ContinuousLinearMap.id 𝕜 E) (m + k) (n + k) =
        discreteGreen Y (ContinuousLinearMap.id 𝕜 E) m n := fun k ↦ by
      rw [hgreen (m + k) (n + k), hgreen m n]
      have hle : n + k ≤ m + k ↔ n ≤ m := add_le_add_iff_right k
      simp [hle, add_sub_add_right_eq_sub]
    exact ⟨by simp [hshift], by simp [sub_eq_add_neg, hshift]⟩

/-- Negative witness: the identity system `C(n) = Id` on a nontrivial Banach space `E` has no
discrete Bi-almost automorphic exponential dichotomy with `P = Id` and `Y(n) = Id`. -/
theorem not_hasDiscreteBiAAExpDichotomy_id {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] (α K : ℝ) :
    ¬ HasDiscreteBiAAExpDichotomy (fun _ : ℤ ↦ ContinuousLinearMap.id 𝕜 E) α K
        (ContinuousLinearMap.id 𝕜 E) (fun _ : ℤ ↦ ContinuousLinearEquiv.refl 𝕜 E) := by
  rintro ⟨hα, hK, -, -, hGnorm, -⟩
  have h0 : ∀ m : ℕ, (1 : ℝ) ≤ K * Real.exp (-α * (m : ℝ)) := fun m ↦ by
    have hle := hGnorm (m : ℤ) 0
    rw [discreteGreen_of_le _ _ (Int.natCast_nonneg m)] at hle
    simpa [ContinuousLinearMap.norm_id] using hle
  have htend : Tendsto (fun m : ℕ ↦ K * Real.exp (-α * (m : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (Real.exp (-α)) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
    have h1 := (tendsto_const_nhds (x := K)).mul hpow
    rw [mul_zero] at h1
    refine h1.congr fun m ↦ ?_
    rw [← Real.exp_nat_mul]; congr 2; ring
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds htend h0]

end DiscreteWitnesses

end DiscreteDichotomy

/-! ### 3. Continuous-Time Complex Linear Propagator -/

section ComplexPropagator

section BasicPropagator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma continuous_restrictScalars_real {A : ℝ → E →L[ℂ] E} (hA : Continuous A) :
    Continuous (fun t ↦ (A t).restrictScalars ℝ) :=
  (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).continuous.comp hA

private lemma linearODEEvol_smul_complex {A : ℝ → E →L[ℂ] E} (hA : Continuous A)
    (t s : ℝ) (c : ℂ) (x : E) :
    Dynamics.linearODEEvol (fun τ ↦ (A τ).restrictScalars ℝ) t s (c • x) =
      c • Dynamics.linearODEEvol (fun τ ↦ (A τ).restrictScalars ℝ) t s x := by
  let A_R : ℝ → E →L[ℝ] E := fun τ ↦ (A τ).restrictScalars ℝ
  have hA_R : Continuous A_R := continuous_restrictScalars_real hA
  have hT := Dynamics.isLinearODEEvol_linearODEEvol hA_R
  let u : ℝ → E := fun τ ↦ Dynamics.linearODEEvol A_R τ s (c • x)
  let v : ℝ → E := fun τ ↦ c • Dynamics.linearODEEvol A_R τ s x
  have hu : ∀ τ : ℝ, HasDerivAt u (A_R τ (u τ)) τ := fun τ ↦ by
    simpa only [u, ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (hT.hasDerivAt_fst τ s).clm_apply (hasDerivAt_const τ (c • x))
  have hv : ∀ τ : ℝ, HasDerivAt v (A_R τ (v τ)) τ := fun τ ↦ by
    let Mc : E →L[ℝ] E := (c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
    have hderiv := Mc.hasFDerivAt.comp_hasDerivAt τ
      ((hT.hasDerivAt_fst τ s).clm_apply (hasDerivAt_const τ x))
    refine hderiv.congr_deriv ?_
    simp only [Mc, ContinuousLinearMap.coe_restrictScalars', smul_apply,
      ContinuousLinearMap.id_apply, map_zero, add_zero, ContinuousLinearMap.comp_apply, v]
    exact (map_smul (A τ) c _).symm
  have heq_s : u s = v s := by
    dsimp only [u, v]
    rw [hT.diag s]
    rfl
  exact congrFun (hA_R.eq_of_hasDerivAt_clm_apply hu hv heq_s) t

/-- The `ℂ`-linear operator propagator `Φ(t, s) : E →L[ℂ] E` of the linear nonautonomous system
`y' = A(t) y` for continuous `A : ℝ → E →L[ℂ] E`, constructed from `Dynamics.linearODEEvol`. -/
noncomputable def propagator (A : ℝ → E →L[ℂ] E) (t s : ℝ) : E →L[ℂ] E := by
  classical
  exact if hA : Continuous A then
    { toLinearMap :=
        { toFun := fun x ↦ Dynamics.linearODEEvol (fun τ ↦ (A τ).restrictScalars ℝ) t s x
          map_add' := fun x y ↦ map_add _ x y
          map_smul' := fun c x ↦ linearODEEvol_smul_complex hA t s c x }
      cont := (Dynamics.linearODEEvol (fun τ ↦ (A τ).restrictScalars ℝ) t s).continuous }
  else 0

/-- Restricting scalars of `propagator A t s` to `ℝ` recovers `Dynamics.linearODEEvol`. -/
theorem propagator_restrictScalars {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t s : ℝ) :
    (propagator A t s).restrictScalars ℝ =
      Dynamics.linearODEEvol (fun τ ↦ (A τ).restrictScalars ℝ) t s := by
  ext x; simp [propagator, hA]

@[simp, grind =]
theorem propagator_apply {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t s : ℝ) (x : E) :
    propagator A t s x = Dynamics.linearODEEvol (fun τ ↦ (A τ).restrictScalars ℝ) t s x := by
  simp [propagator, hA]

@[simp, grind =]
theorem propagator_self {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t : ℝ) :
    propagator A t t = ContinuousLinearMap.id ℂ E := by
  ext x
  have hT := Dynamics.isLinearODEEvol_linearODEEvol (continuous_restrictScalars_real hA)
  rw [propagator_apply hA, hT.diag t]; rfl

/-- Cocycle identity `Φ(t, s) ∘ Φ(s, r) = Φ(t, r)` for the complex linear propagator. -/
theorem propagator_comp {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t s r : ℝ) :
    (propagator A t s).comp (propagator A s r) = propagator A t r := by
  ext x
  have hA_R := continuous_restrictScalars_real hA
  have hT := Dynamics.isLinearODEEvol_linearODEEvol hA_R
  change propagator A t s (propagator A s r x) = propagator A t r x
  rw [propagator_apply hA, propagator_apply hA, propagator_apply hA, hT.comp_apply hA_R t s r x]

/-- Pointwise cocycle identity `Φ(t, s) (Φ(s, r) x) = Φ(t, r) x`. -/
theorem propagator_comp_apply {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t s r : ℝ) (x : E) :
    propagator A t s (propagator A s r x) = propagator A t r x :=
  DFunLike.congr_fun (propagator_comp hA t s r) x

/-- Invertibility `Φ(t, s) ∘ Φ(s, t) = Id`. -/
theorem propagator_comp_symm {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t s : ℝ) :
    (propagator A t s).comp (propagator A s t) = ContinuousLinearMap.id ℂ E :=
  (propagator_comp hA t s t).trans (propagator_self hA t)

/-- Pointwise invertibility `Φ(t, s) (Φ(s, t) x) = x`. -/
theorem propagator_comp_symm_apply {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t s : ℝ) (x : E) :
    propagator A t s (propagator A s t x) = x :=
  DFunLike.congr_fun (propagator_comp_symm hA t s) x

/-- Continuous `ℂ`-linear equivalence induced by `propagator A t s` with inverse
`propagator A s t`. -/
noncomputable def propagatorEquiv {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t s : ℝ) :
    E ≃L[ℂ] E :=
  ContinuousLinearEquiv.equivOfInverse (propagator A t s) (propagator A s t)
    (propagator_comp_symm_apply hA s t) (propagator_comp_symm_apply hA t s)

@[simp, grind =]
theorem propagatorEquiv_apply {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t s : ℝ) (x : E) :
    propagatorEquiv hA t s x = propagator A t s x := by rfl

@[simp, grind =]
theorem propagatorEquiv_symm_apply {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t s : ℝ) (x : E) :
    (propagatorEquiv hA t s).symm x = propagator A s t x := by rfl

omit [CompleteSpace E] in
private lemma hasDerivAt_of_restrictScalars {f : ℝ → E →L[ℂ] E} {f' : E →L[ℂ] E} {t : ℝ}
    (hf : HasDerivAt (fun τ ↦ (f τ).restrictScalars ℝ) (f'.restrictScalars ℝ) t) :
    HasDerivAt f f' t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hf ⊢
  intro c hc
  filter_upwards [hf hc] with τ hτ
  have hnorm : ‖f τ - f t - (τ - t) • f'‖ =
      ‖(f τ).restrictScalars ℝ - (f t).restrictScalars ℝ -
        (τ - t) • (f'.restrictScalars ℝ)‖ := by
    rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) (f τ - f t - (τ - t) • f')]
    rfl
  rwa [hnorm]

/-- First-variable differentiation `∂_t Φ(t, s) = A(t) ∘ Φ(t, s)`. -/
theorem hasDerivAt_propagator_fst {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t s : ℝ) :
    HasDerivAt (fun τ ↦ propagator A τ s) ((A t).comp (propagator A t s)) t := by
  refine hasDerivAt_of_restrictScalars ?_
  have hT := Dynamics.isLinearODEEvol_linearODEEvol (continuous_restrictScalars_real hA)
  refine (hT.hasDerivAt_fst t s).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ propagator_restrictScalars hA τ s) |>.congr_deriv ?_
  ext x; change (A t) (Dynamics.linearODEEvol _ t s x) = (A t) (propagator A t s x)
  rw [propagator_apply hA]

/-- Second-variable differentiation `∂_s Φ(t, s) = -(Φ(t, s) ∘ A(s))`. -/
theorem hasDerivAt_propagator_snd {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t s : ℝ) :
    HasDerivAt (fun σ ↦ propagator A t σ) (-((propagator A t s).comp (A s))) s := by
  refine hasDerivAt_of_restrictScalars ?_
  have hA_R := continuous_restrictScalars_real hA
  have hT := Dynamics.isLinearODEEvol_linearODEEvol hA_R
  refine (hT.hasDerivAt_snd hA_R t s).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun σ ↦ propagator_restrictScalars hA t σ) |>.congr_deriv ?_
  ext x; change -(Dynamics.linearODEEvol _ t s ((A s) x)) = -(propagator A t s ((A s) x))
  rw [propagator_apply hA]

/-- Joint continuity of `(t, s) ↦ propagator A t s` on `ℝ × ℝ`. -/
theorem continuous_propagator {A : ℝ → E →L[ℂ] E} (hA : Continuous A) :
    Continuous (fun p : ℝ × ℝ ↦ propagator A p.1 p.2) := by
  have hc1 : Continuous (fun t : ℝ ↦ propagator A t 0) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_propagator_fst hA t 0).continuousAt
  have hc2 : Continuous (fun s : ℝ ↦ propagator A 0 s) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_propagator_snd hA 0 s).continuousAt
  have hprod : (fun p : ℝ × ℝ ↦ propagator A p.1 p.2) =
      fun p : ℝ × ℝ ↦ (propagator A p.1 0).comp (propagator A 0 p.2) := by
    funext p; exact (propagator_comp hA p.1 0 p.2).symm
  rw [hprod]
  exact (ContinuousLinearMap.compL ℂ E E E).continuous₂.comp
    ((hc1.comp continuous_fst).prodMk (hc2.comp continuous_snd))

/-- Grönwall norm bound: if `‖A τ‖ ≤ M` for all `τ ∈ ℝ`, then
`‖propagator A t s‖ ≤ exp (M * |t - s|)`. -/
theorem norm_propagator_le_exp {A : ℝ → E →L[ℂ] E} (hA : Continuous A) {M : ℝ}
    (hM : ∀ τ : ℝ, ‖A τ‖ ≤ M) (t s : ℝ) :
    ‖propagator A t s‖ ≤ Real.exp (M * |t - s|) := by
  have hA_R := continuous_restrictScalars_real hA
  have hT := Dynamics.isLinearODEEvol_linearODEEvol hA_R
  have hM_R : ∀ τ : ℝ, ‖(A τ).restrictScalars ℝ‖ ≤ M := fun τ ↦ by
    rw [ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ)]; exact hM τ
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) (propagator A t s),
    propagator_restrictScalars hA t s]
  exact hT.norm_le_exp hM_R t s

/-- Shift covariance: `Φ_A(t + σ, s + σ) = Φ_{A(· + σ)}(t, s)`. -/
theorem propagator_shift {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (σ t s : ℝ) :
    propagator A (t + σ) (s + σ) = propagator (fun τ ↦ A (τ + σ)) t s := by
  have hAσ : Continuous (fun τ ↦ A (τ + σ)) := hA.comp (continuous_id.add continuous_const)
  have hAσ_R := continuous_restrictScalars_real hAσ
  have hT_shift : Dynamics.IsLinearODEEvol (fun τ ↦ (A (τ + σ)).restrictScalars ℝ)
      (fun a b ↦ (propagator A (a + σ) (b + σ)).restrictScalars ℝ) := by
    refine ⟨fun a ↦ ?_, fun a b ↦ ?_⟩
    · dsimp only; rw [propagator_self hA (a + σ)]; ext x; rfl
    · have hd := (hasDerivAt_propagator_fst hA (a + σ) (b + σ)).comp_add_const a σ
      exact ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt a
        hd).congr_deriv (by ext x; rfl)
  have hfun := congrArg (fun F ↦ F t s) (hT_shift.eq_linearODEEvol hAσ_R)
  dsimp only at hfun
  rw [← propagator_restrictScalars hAσ t s] at hfun
  ext x; exact DFunLike.congr_fun hfun x

end BasicPropagator

section VariationAndAlmostAutomorphy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma intervalIntegrable_clm_apply_of_continuousOn {F : ℝ → E →L[ℂ] E} {b : ℝ → E}
    {a c : ℝ} (hF : ContinuousOn F (uIcc a c)) (hb : IntervalIntegrable b volume a c) :
    IntervalIntegrable (fun u ↦ F u (b u)) volume a c := by
  rw [intervalIntegrable_iff] at hb ⊢
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hF
  have hF_meas : AEStronglyMeasurable (fun u ↦ (F u).restrictScalars ℝ)
      (volume.restrict (uIoc a c)) :=
    ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).continuous.comp_continuousOn hF).mono
      uIoc_subset_uIcc |>.aestronglyMeasurable measurableSet_uIoc
  have hmeas : AEStronglyMeasurable (fun u ↦ F u (b u)) (volume.restrict (uIoc a c)) :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
      hF_meas hb.aestronglyMeasurable
  refine (hb.norm.const_mul (max C 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  calc ‖F u (b u)‖ ≤ ‖F u‖ * ‖b u‖ := (F u).le_opNorm _
    _ ≤ max C 0 * ‖b u‖ :=
        mul_le_mul_of_nonneg_right ((hC u (uIoc_subset_uIcc hu)).trans (le_max_left _ _))
          (norm_nonneg _)

/-- **Variation of constants** on `[a, b]`: if `y` is continuous on `[a, b]`,
`HasDerivAt y (A τ (y τ) + bfn τ) τ` on `(a, b)`, and `bfn` is interval integrable on `[a, b]`,
then `y t = propagator A t a (y a) + ∫ u in a..t, propagator A t u (bfn u)` for all `t ∈ [a, b]`.
-/
theorem eq_propagator_add_integral_of_hasDerivAt {A : ℝ → E →L[ℂ] E} (hA : Continuous A)
    {y bfn : ℝ → E} {a b : ℝ} (hy_cont : ContinuousOn y (Icc a b))
    (hy_deriv : ∀ τ ∈ Ioo a b, HasDerivAt y (A τ (y τ) + bfn τ) τ)
    (hb_int : IntervalIntegrable bfn volume a b) {t : ℝ} (ht : t ∈ Icc a b) :
    y t = propagator A t a (y a) + ∫ u in a..t, propagator A t u (bfn u) := by
  set g : ℝ → E := fun u ↦ propagator A t u (y u)
  have hΦ_cont : Continuous (fun u ↦ (propagator A t u).restrictScalars ℝ) :=
    (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).continuous.comp
      ((continuous_propagator hA).comp (continuous_const.prodMk continuous_id))
  have hg_cont : ContinuousOn g (Icc a t) := fun u hu ↦
    ((hΦ_cont.continuousWithinAt).clm_apply
      (hy_cont.mono (Icc_subset_Icc_right ht.2) u hu)).congr_of_eventuallyEq
      Filter.EventuallyEq.rfl rfl
  have hg_deriv : ∀ u ∈ Ioo a t, HasDerivAt g (propagator A t u (bfn u)) u := fun u hu ↦ by
    have hΦ_d : HasDerivAt (fun σ ↦ (propagator A t σ).restrictScalars ℝ)
        (-(((propagator A t u).comp (A u)).restrictScalars ℝ)) u :=
      ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_propagator_snd hA t u)).congr_deriv (by ext z; rfl)
    refine (hΦ_d.clm_apply (hy_deriv u (Ioo_subset_Ioo_right ht.2 hu))).congr_deriv ?_
    change -(propagator A t u (A u (y u))) +
      (propagator A t u (A u (y u) + bfn u)) = propagator A t u (bfn u)
    rw [map_add, neg_add_cancel_left]
  have hg'_int : IntervalIntegrable (fun u ↦ propagator A t u (bfn u)) volume a t :=
    intervalIntegrable_clm_apply_of_continuousOn
      ((continuous_propagator hA).comp (continuous_const.prodMk continuous_id)).continuousOn
      (hb_int.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ht))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hg_cont hg_deriv hg'_int
  have hgt : g t = y t := by simp [g, propagator_self hA t]
  rw [hgt] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- **Variation of constants** on `[n, n + 1]`. -/
theorem eq_propagator_add_integral_unit {A : ℝ → E →L[ℂ] E} (hA : Continuous A)
    {y bfn : ℝ → E} {n : ℤ} (hy_cont : ContinuousOn y (Icc (n : ℝ) ((n : ℝ) + 1)))
    (hy_deriv : ∀ τ ∈ Ioo (n : ℝ) ((n : ℝ) + 1), HasDerivAt y (A τ (y τ) + bfn τ) τ)
    (hb_int : IntervalIntegrable bfn volume (n : ℝ) ((n : ℝ) + 1)) {t : ℝ}
    (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    y t = propagator A t (n : ℝ) (y n) + ∫ u in (n : ℝ)..t, propagator A t u (bfn u) :=
  eq_propagator_add_integral_of_hasDerivAt hA hy_cont hy_deriv hb_int ht

/-- Perturbation identity:
`Φ_A(t, s) - Φ_B(t, s) = ∫ u in s..t, Φ_A(t, u) ∘ (A u - B u) ∘ Φ_B(u, s)`. -/
theorem propagator_sub_propagator_eq_integral {A B : ℝ → E →L[ℂ] E} (hA : Continuous A)
    (hB : Continuous B) (t s : ℝ) :
    propagator A t s - propagator B t s =
      ∫ u in s..t, ((propagator A t u).comp (A u - B u)).comp (propagator B u s) := by
  ext x
  let ev := (ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ
  have hint_fn : Continuous
      (fun u ↦ ((propagator A t u).comp (A u - B u)).comp (propagator B u s)) :=
    (ContinuousLinearMap.compL ℂ E E E).continuous₂.comp
      (((ContinuousLinearMap.compL ℂ E E E).continuous₂.comp
        (((continuous_propagator hA).comp (continuous_const.prodMk continuous_id)).prodMk
          (hA.sub hB))).prodMk
        ((continuous_propagator hB).comp (continuous_id.prodMk continuous_const)))
  have hcomm := (ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) ev
    (hint_fn.intervalIntegrable s t)).symm
  change (propagator A t s - propagator B t s) x =
    ev (∫ u in s..t, ((propagator A t u).comp (A u - B u)).comp (propagator B u s))
  rw [hcomm]
  let g : ℝ → E := fun u ↦ propagator A t u (propagator B u s x)
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g (-(propagator A t u ((A u - B u) (propagator B u s x)))) u := fun u ↦ by
    have h1 : HasDerivAt (fun σ ↦ (propagator A t σ).restrictScalars ℝ)
        (-(((propagator A t u).comp (A u)).restrictScalars ℝ)) u :=
      ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_propagator_snd hA t u)).congr_deriv (by ext z; rfl)
    have h2 : HasDerivAt (fun τ ↦ propagator B τ s x) (B u (propagator B u s x)) u := by
      have hB_R := continuous_restrictScalars_real hB
      have hT := Dynamics.isLinearODEEvol_linearODEEvol hB_R
      have hd := (hT.hasDerivAt_fst u s).clm_apply (hasDerivAt_const u x)
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ propagator_apply hB τ s x)).congr_deriv ?_
      simp [propagator_apply hB]
    refine (h1.clm_apply h2).congr_deriv ?_
    change -(propagator A t u (A u (propagator B u s x))) +
        propagator A t u (B u (propagator B u s x)) =
      -(propagator A t u ((A u - B u) (propagator B u s x)))
    rw [sub_apply, map_sub]; abel
  have hint_neg : IntervalIntegrable
      (fun u ↦ -(propagator A t u ((A u - B u) (propagator B u s x)))) volume s t :=
    (ev.continuous.comp hint_fn).neg.intervalIntegrable s t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg_deriv u) hint_neg
  rw [intervalIntegral.integral_neg] at hftc
  have hneg := congrArg Neg.neg hftc
  simp only [neg_neg, neg_sub, g, propagator_self hA t, propagator_self hB s,
    ContinuousLinearMap.id_apply] at hneg
  exact hneg.symm

private lemma norm_propagator_sub_le_integral {A B : ℝ → E →L[ℂ] E} (hA : Continuous A)
    (hB : Continuous B) {M R : ℝ} (hM : ∀ τ : ℝ, ‖A τ‖ ≤ M) (hMB : ∀ τ : ℝ, ‖B τ‖ ≤ M)
    (hR : 0 ≤ R) {t s : ℝ} (ht : t ∈ Icc (-R) R) (hs : s ∈ Icc (-R) R) :
    ‖propagator A t s - propagator B t s‖ ≤
      Real.exp (4 * M * R) * ∫ u in (-R)..R, ‖A u - B u‖ := by
  rw [propagator_sub_propagator_eq_integral hA hB t s]
  have hint_diff : IntervalIntegrable (fun u ↦ ‖A u - B u‖) volume (-R) R :=
    (hA.sub hB).norm.intervalIntegrable _ _
  have hbound : ∀ u ∈ Icc (-R) R,
      ‖((propagator A t u).comp (A u - B u)).comp (propagator B u s)‖ ≤
        Real.exp (4 * M * R) * ‖A u - B u‖ := fun u hu ↦ by
    have htu : |t - u| ≤ 2 * R := abs_le.mpr ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩
    have hus : |u - s| ≤ 2 * R := abs_le.mpr ⟨by linarith [hu.1, hs.2], by linarith [hu.2, hs.1]⟩
    have hM0 : 0 ≤ M := (norm_nonneg (A 0)).trans (hM 0)
    have h1 : ‖propagator A t u‖ ≤ Real.exp (M * (2 * R)) :=
      (norm_propagator_le_exp hA hM t u).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htu hM0))
    have h2 : ‖propagator B u s‖ ≤ Real.exp (M * (2 * R)) :=
      (norm_propagator_le_exp hB hMB u s).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hus hM0))
    calc ‖((propagator A t u).comp (A u - B u)).comp (propagator B u s)‖
        ≤ ‖propagator A t u‖ * ‖A u - B u‖ * ‖propagator B u s‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (Real.exp (M * (2 * R)) * ‖A u - B u‖) * Real.exp (M * (2 * R)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2
            (norm_nonneg _) (by positivity)
      _ = Real.exp (4 * M * R) * ‖A u - B u‖ := by
          rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
  have hint_ab : ∀ a b : ℝ, a ≤ b → a ∈ Icc (-R) R → b ∈ Icc (-R) R →
      ‖∫ u in a..b, ((propagator A t u).comp (A u - B u)).comp (propagator B u s)‖ ≤
        Real.exp (4 * M * R) * ∫ u in (-R)..R, ‖A u - B u‖ := fun a b hab ha hb ↦ by
    have hint_n : IntervalIntegrable
        (fun u ↦ ‖((propagator A t u).comp (A u - B u)).comp (propagator B u s)‖) volume a b :=
      ((ContinuousLinearMap.compL ℂ E E E).continuous₂.comp
        (((ContinuousLinearMap.compL ℂ E E E).continuous₂.comp
          (((continuous_propagator hA).comp (continuous_const.prodMk continuous_id)).prodMk
            (hA.sub hB))).prodMk
          ((continuous_propagator hB).comp
            (continuous_id.prodMk continuous_const)))).norm.intervalIntegrable _ _
    have hmono1 : (∫ u in a..b,
        ‖((propagator A t u).comp (A u - B u)).comp (propagator B u s)‖) ≤
        ∫ u in a..b, Real.exp (4 * M * R) * ‖A u - B u‖ :=
      intervalIntegral.integral_mono_on hab hint_n ((hint_diff.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc ha.1 hb.2)).const_mul _) fun u hu ↦
        hbound u ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
    have hmono2 : (∫ u in a..b, Real.exp (4 * M * R) * ‖A u - B u‖) ≤
        ∫ u in (-R)..R, Real.exp (4 * M * R) * ‖A u - B u‖ := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set (hint_diff.const_mul _).1
        (ae_of_all _ fun u ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (Eventually.of_forall fun u hu ↦ Ioc_subset_Ioc ha.1 hb.2 hu)
    exact ((intervalIntegral.norm_integral_le_integral_norm hab).trans
      (hmono1.trans hmono2)).trans_eq (intervalIntegral.integral_const_mul _ _)
  rcases le_total s t with hst | hts
  · exact hint_ab s t hst hs ht
  · rw [← norm_neg, ← intervalIntegral.integral_symm]; exact hint_ab t s hts ht hs

omit [CompleteSpace E] in
private lemma stronglyMeasurable_of_pointwise_shift {A Atilde : ℝ → E →L[ℂ] E}
    (hA : Continuous A) (s : ℕ → ℝ)
    (h1 : ∀ t : ℝ, Tendsto (fun n ↦ A (t + s n)) atTop (𝓝 (Atilde t))) :
    StronglyMeasurable Atilde :=
  stronglyMeasurable_of_tendsto atTop
    (fun _ ↦ (hA.comp (continuous_id.add continuous_const)).stronglyMeasurable)
    (tendsto_pi_nhds.mpr h1)

omit [CompleteSpace E] in
private lemma norm_le_of_pointwise_shift {A Atilde : ℝ → E →L[ℂ] E} {M : ℝ}
    (hM : ∀ τ : ℝ, ‖A τ‖ ≤ M) (s : ℕ → ℝ)
    (h1 : ∀ t : ℝ, Tendsto (fun n ↦ A (t + s n)) atTop (𝓝 (Atilde t))) (u : ℝ) :
    ‖Atilde u‖ ≤ M :=
  le_of_tendsto (h1 u).norm (Filter.Eventually.of_forall fun _ ↦ hM _)

omit [CompleteSpace E] in
private lemma integrableOn_norm_sub_bounded (F G : ℝ → E →L[ℂ] E) {M R : ℝ}
    (hF_meas : StronglyMeasurable F) (hG_meas : StronglyMeasurable G)
    (hF : ∀ u : ℝ, ‖F u‖ ≤ M) (hG : ∀ u : ℝ, ‖G u‖ ≤ M) :
    IntervalIntegrable (fun u ↦ ‖F u - G u‖) volume (-R) R := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ 2 * M) (uIoc (-R) R) volume :=
    intervalIntegrable_iff.mp (continuous_const.intervalIntegrable (-R) R)
  rw [intervalIntegrable_iff]
  refine hconst.mono' (hF_meas.sub hG_meas).norm.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le _ _).trans (by linarith [hF u, hG u])

omit [CompleteSpace E] in
private lemma tendsto_integral_norm_shift_sub_zero {A Atilde : ℝ → E →L[ℂ] E}
    (hA : Continuous A) {M : ℝ} (hM : ∀ τ : ℝ, ‖A τ‖ ≤ M) (s : ℕ → ℝ)
    (hAtilde_meas : StronglyMeasurable Atilde) (hM_tilde : ∀ u : ℝ, ‖Atilde u‖ ≤ M)
    (h1 : ∀ t : ℝ, Tendsto (fun n ↦ A (t + s n)) atTop (𝓝 (Atilde t)))
    (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun n ↦ ∫ u in (-R)..R, ‖A (u + s n) - Atilde u‖) atTop (𝓝 0) := by
  simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hzero : (0 : ℝ) = ∫ _ in Ioc (-R) R, (0 : ℝ) := by simp
  rw [hzero]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M)
    (fun n ↦ ((hA.comp (continuous_id.add continuous_const)).stronglyMeasurable.sub
      hAtilde_meas).norm.aestronglyMeasurable)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (fun n ↦ ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [hM (u + s n), hM_tilde u]))
    (ae_of_all _ fun u ↦ by
      simpa only [sub_self, norm_zero] using ((h1 u).sub_const (Atilde u)).norm)

omit [CompleteSpace E] in
private lemma tendsto_integral_norm_sub_shift_zero {A Atilde : ℝ → E →L[ℂ] E}
    (hA : Continuous A) {M : ℝ} (hM : ∀ τ : ℝ, ‖A τ‖ ≤ M) (s : ℕ → ℝ)
    (hAtilde_meas : StronglyMeasurable Atilde) (hM_tilde : ∀ u : ℝ, ‖Atilde u‖ ≤ M)
    (h2 : ∀ t : ℝ, Tendsto (fun n ↦ Atilde (t - s n)) atTop (𝓝 (A t)))
    (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun n ↦ ∫ u in (-R)..R, ‖Atilde (u - s n) - A u‖) atTop (𝓝 0) := by
  simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hzero : (0 : ℝ) = ∫ _ in Ioc (-R) R, (0 : ℝ) := by simp
  rw [hzero]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M)
    (fun n ↦ ((hAtilde_meas.comp_measurable
      (measurable_id.sub (measurable_const (a := s n)))).sub
      hA.stronglyMeasurable).norm.aestronglyMeasurable)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (fun n ↦ ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [hM_tilde (u - s n), hM u]))
    (ae_of_all _ fun u ↦ by
      simpa only [sub_self, norm_zero] using ((h2 u).sub_const (A u)).norm)

private lemma bwd_propagator_step_bound {A Atilde : ℝ → E →L[ℂ] E} (hA : Continuous A)
    {M R : ℝ} (hM : ∀ τ : ℝ, ‖A τ‖ ≤ M) (s : ℕ → ℝ)
    (hAtilde_meas : StronglyMeasurable Atilde) (hM_tilde : ∀ u : ℝ, ‖Atilde u‖ ≤ M)
    (hR : 0 ≤ R) (n k : ℕ) {t q : ℝ} (ht : t ∈ Icc (-R) R) (hq : q ∈ Icc (-R) R) :
    ‖propagator A ((t - s n) + s k) ((q - s n) + s k) - propagator A t q‖ ≤
      Real.exp (4 * M * R) * ((∫ u in (-R)..R, ‖A ((u - s n) + s k) - Atilde (u - s n)‖) +
        ∫ u in (-R)..R, ‖Atilde (u - s n) - A u‖) := by
  have hA_nk : Continuous (fun τ ↦ A ((τ - s n) + s k)) :=
    hA.comp ((continuous_id.sub continuous_const).add continuous_const)
  have harg : propagator A ((t - s n) + s k) ((q - s n) + s k) =
      propagator (fun τ ↦ A ((τ - s n) + s k)) t q := by
    rw [show (t - s n) + s k = t + (s k - s n) by ring,
      show (q - s n) + s k = q + (s k - s n) by ring, propagator_shift hA]
    congr 1; funext τ; ring_nf
  rw [harg]
  have hle := norm_propagator_sub_le_integral hA_nk hA (fun τ ↦ hM _) hM hR ht hq
  have hAtilde_sub_meas : StronglyMeasurable (fun u ↦ Atilde (u - s n)) :=
    hAtilde_meas.comp_measurable (measurable_id.sub (measurable_const (a := s n)))
  have hint1 := integrableOn_norm_sub_bounded (fun τ ↦ A ((τ - s n) + s k))
    (fun u ↦ Atilde (u - s n)) hA_nk.stronglyMeasurable hAtilde_sub_meas
    (fun _ ↦ hM _) (fun _ ↦ hM_tilde _) (R := R)
  have hint2 := integrableOn_norm_sub_bounded (fun u ↦ Atilde (u - s n)) A
    hAtilde_sub_meas hA.stronglyMeasurable (fun _ ↦ hM_tilde _) hM (R := R)
  have himono : (∫ u in (-R)..R, ‖A ((u - s n) + s k) - A u‖) ≤
      (∫ u in (-R)..R, ‖A ((u - s n) + s k) - Atilde (u - s n)‖) +
        ∫ u in (-R)..R, ‖Atilde (u - s n) - A u‖ := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_mono_on (by linarith) ((hA_nk.sub hA).norm.intervalIntegrable
      _ _) (hint1.add hint2) fun u _ ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
  exact hle.trans (mul_le_mul_of_nonneg_left himono (Real.exp_pos _).le)

/-- **Uniform almost automorphy of the complex propagator**: if `A : ℝ → E →L[ℂ] E` is
continuous and bounded with two-sided shift convergence `A(t + s n) → Atilde t` and
`Atilde(t - s n) → A t` pointwise on `ℝ`, then `propagator A (t + s n) (q + s n)` converges
uniformly on every compact subset of `ℝ × ℝ` to a continuous cocycle `Phitilde`, and
`Phitilde (t - s n) (q - s n)` converges uniformly back to `propagator A t q` on compacts. -/
theorem tendstoUniformlyOn_propagator_of_twoSided {A : ℝ → E →L[ℂ] E} (hA : Continuous A)
    {M : ℝ} (hM : ∀ τ : ℝ, ‖A τ‖ ≤ M) (s : ℕ → ℝ) (Atilde : ℝ → E →L[ℂ] E)
    (h1 : ∀ t : ℝ, Tendsto (fun n ↦ A (t + s n)) atTop (𝓝 (Atilde t)))
    (h2 : ∀ t : ℝ, Tendsto (fun n ↦ Atilde (t - s n)) atTop (𝓝 (A t))) :
    ∃ Phitilde : ℝ → ℝ → E →L[ℂ] E,
      Continuous (Function.uncurry Phitilde) ∧
      (∀ t q : ℝ, ‖Phitilde t q‖ ≤ Real.exp (M * |t - q|)) ∧
      (∀ t : ℝ, Phitilde t t = ContinuousLinearMap.id ℂ E) ∧
      (∀ t r q : ℝ, (Phitilde t r).comp (Phitilde r q) = Phitilde t q) ∧
      ∀ K : Set (ℝ × ℝ), IsCompact K →
        TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ propagator A (p.1 + s n) (p.2 + s n))
          (Function.uncurry Phitilde) atTop K ∧
        TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ Phitilde (p.1 - s n) (p.2 - s n))
          (fun p : ℝ × ℝ ↦ propagator A p.1 p.2) atTop K := by
  have hAtilde_meas := stronglyMeasurable_of_pointwise_shift hA s h1
  have hM_tilde := norm_le_of_pointwise_shift hM s h1
  have hA_shift : ∀ σ : ℝ, Continuous (fun τ ↦ A (τ + σ)) := fun σ ↦
    hA.comp (continuous_id.add continuous_const)
  have hInt1 := tendsto_integral_norm_shift_sub_zero hA hM s hAtilde_meas hM_tilde h1
  have hInt2 := tendsto_integral_norm_sub_shift_zero hA hM s hAtilde_meas hM_tilde h2
  have hcauchy_bound : ∀ {R : ℝ} (_ : 0 ≤ R) (n m : ℕ) {t q : ℝ},
      t ∈ Icc (-R) R → q ∈ Icc (-R) R →
      ‖propagator A (t + s n) (q + s n) - propagator A (t + s m) (q + s m)‖ ≤
        Real.exp (4 * M * R) * ((∫ u in (-R)..R, ‖A (u + s n) - Atilde u‖) +
          ∫ u in (-R)..R, ‖A (u + s m) - Atilde u‖) := by
    intro R hR n m t q ht hq
    rw [propagator_shift hA (s n), propagator_shift hA (s m)]
    have hle := norm_propagator_sub_le_integral (hA_shift (s n)) (hA_shift (s m))
      (fun τ ↦ hM _) (fun τ ↦ hM _) hR ht hq
    have hint_n := integrableOn_norm_sub_bounded _ _ (hA_shift (s n)).stronglyMeasurable
      hAtilde_meas (fun _ ↦ hM _) hM_tilde (R := R)
    have hint_m := integrableOn_norm_sub_bounded _ _ (hA_shift (s m)).stronglyMeasurable
      hAtilde_meas (fun _ ↦ hM _) hM_tilde (R := R)
    have himono : (∫ u in (-R)..R, ‖A (u + s n) - A (u + s m)‖) ≤
        (∫ u in (-R)..R, ‖A (u + s n) - Atilde u‖) +
          ∫ u in (-R)..R, ‖A (u + s m) - Atilde u‖ := by
      rw [← intervalIntegral.integral_add hint_n hint_m]
      refine intervalIntegral.integral_mono_on (by linarith)
        (((hA_shift (s n)).sub (hA_shift (s m))).norm.intervalIntegrable _ _) (hint_n.add hint_m)
        fun u _ ↦ ?_
      rw [norm_sub_rev (A (u + s m)) (Atilde u)]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    exact hle.trans (mul_le_mul_of_nonneg_left himono (Real.exp_pos _).le)
  have hex_lim : ∀ t q : ℝ, ∃ L : E →L[ℂ] E,
      Tendsto (fun n ↦ propagator A (t + s n) (q + s n)) atTop (𝓝 L) := fun t q ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    set R : ℝ := max |t| |q|
    have hR : 0 ≤ R := (abs_nonneg t).trans (le_max_left _ _)
    have hCpos : 0 < Real.exp (4 * M * R) := Real.exp_pos _
    obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp (hInt1 R hR) (ε / (2 * Real.exp (4 * M * R)))
      (by positivity)).exists_forall_of_atTop
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hbound : ∀ k, N ≤ k →
        ∫ u in (-R)..R, ‖A (u + s k) - Atilde u‖ < ε / (2 * Real.exp (4 * M * R)) := fun k hk ↦ by
      have hnk := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
        fun _ _ ↦ norm_nonneg _)] at hnk
      exact hnk
    calc ‖propagator A (t + s n) (q + s n) - propagator A (t + s m) (q + s m)‖
        ≤ Real.exp (4 * M * R) * ((∫ u in (-R)..R, ‖A (u + s n) - Atilde u‖) +
            ∫ u in (-R)..R, ‖A (u + s m) - Atilde u‖) :=
          hcauchy_bound hR n m (abs_le.mp (le_max_left _ _)) (abs_le.mp (le_max_right _ _))
      _ < Real.exp (4 * M * R) *
            (ε / (2 * Real.exp (4 * M * R)) + ε / (2 * Real.exp (4 * M * R))) := by
          gcongr <;> [exact hbound n hn; exact hbound m hm]
      _ = ε := by field_simp; ring
  choose Phitilde hPhitilde using hex_lim
  have hunif_rect : ∀ {R : ℝ}, 0 ≤ R →
      TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ propagator A (p.1 + s n) (p.2 + s n))
        (Function.uncurry Phitilde) atTop (Icc (-R) R ×ˢ Icc (-R) R) ∧
      TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ Phitilde (p.1 - s n) (p.2 - s n))
        (fun p : ℝ × ℝ ↦ propagator A p.1 p.2) atTop (Icc (-R) R ×ˢ Icc (-R) R) := by
    intro R hR
    have hfwd_bound : ∀ (n : ℕ) (p : ℝ × ℝ), p ∈ Icc (-R) R ×ˢ Icc (-R) R →
        ‖propagator A (p.1 + s n) (p.2 + s n) - Phitilde p.1 p.2‖ ≤
          Real.exp (4 * M * R) * ∫ u in (-R)..R, ‖A (u + s n) - Atilde u‖ := fun n p hp ↦ by
      simpa only [add_zero] using le_of_tendsto_of_tendsto'
        ((tendsto_const_nhds.sub (hPhitilde p.1 p.2)).norm)
        (tendsto_const_nhds.mul (tendsto_const_nhds.add (hInt1 R hR)))
        fun m ↦ hcauchy_bound hR n m hp.1 hp.2
    have hbwd_bound : ∀ (n : ℕ) (p : ℝ × ℝ), p ∈ Icc (-R) R ×ˢ Icc (-R) R →
        ‖Phitilde (p.1 - s n) (p.2 - s n) - propagator A p.1 p.2‖ ≤
          Real.exp (4 * M * R) * ∫ u in (-R)..R, ‖Atilde (u - s n) - A u‖ := fun n p hp ↦ by
      have hInt_k : Tendsto
          (fun k ↦ ∫ u in (-R)..R, ‖A ((u - s n) + s k) - Atilde (u - s n)‖) atTop (𝓝 0) := by
        have heq_int : ∀ k : ℕ, (∫ u in (-R)..R, ‖A ((u - s n) + s k) - Atilde (u - s n)‖) =
            ∫ v in (-R - s n)..(R - s n), ‖A (v + s k) - Atilde v‖ := fun k ↦
          intervalIntegral.integral_comp_sub_right (fun v ↦ ‖A (v + s k) - Atilde v‖) (s n)
        simp_rw [heq_int]
        let R' : ℝ := R + |s n|
        have hR' : 0 ≤ R' := add_nonneg hR (abs_nonneg _)
        refine squeeze_zero (fun k ↦ intervalIntegral.integral_nonneg (by linarith)
          fun _ _ ↦ norm_nonneg _) (fun k ↦ ?_) (hInt1 R' hR')
        rw [intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith [abs_nonneg (s n)])]
        exact setIntegral_mono_set
          (integrableOn_norm_sub_bounded _ _ (hA_shift (s k)).stronglyMeasurable hAtilde_meas
            (fun _ ↦ hM _) hM_tilde (R := R')).1
          (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun v hv ↦ Ioc_subset_Ioc
            (by dsimp only [R']; linarith [le_abs_self (s n)])
            (by dsimp only [R']; linarith [neg_le_abs (s n)]) hv)
      simpa only [zero_add] using le_of_tendsto_of_tendsto'
        (((hPhitilde (p.1 - s n) (p.2 - s n)).sub_const _).norm)
        (tendsto_const_nhds.mul (hInt_k.add tendsto_const_nhds))
        fun k ↦ bwd_propagator_step_bound hA hM s hAtilde_meas hM_tilde hR n k hp.1 hp.2
    rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformlyOn_iff]
    have hC : 0 < Real.exp (4 * M * R) := Real.exp_pos _
    constructor <;> intro ε hε
    · filter_upwards [Metric.tendsto_nhds.mp (hInt1 R hR) (ε / Real.exp (4 * M * R))
        (div_pos hε hC)] with n hn p hp
      rw [dist_comm, dist_eq_norm]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
        fun _ _ ↦ norm_nonneg _)] at hn
      exact (hfwd_bound n p hp).trans_lt (by rwa [← lt_div_iff₀' hC])
    · filter_upwards [Metric.tendsto_nhds.mp (hInt2 R hR) (ε / Real.exp (4 * M * R))
        (div_pos hε hC)] with n hn p hp
      rw [dist_comm, dist_eq_norm]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
        fun _ _ ↦ norm_nonneg _)] at hn
      exact (hbwd_bound n p hp).trans_lt (by rwa [← lt_div_iff₀' hC])
  refine ⟨Phitilde, ?_, fun t q ↦ ?_, fun t ↦ ?_, fun t r q ↦ ?_, fun K hK ↦ ?_⟩
  · refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
    set R : ℝ := max |p₀.1| |p₀.2| + 1
    have hcont_on : ContinuousOn (Function.uncurry Phitilde) (Icc (-R) R ×ˢ Icc (-R) R) :=
      (hunif_rect (by positivity)).1.continuousOn (Filter.Eventually.frequently
        (Filter.Eventually.of_forall fun n ↦ ((continuous_propagator hA).comp
          ((continuous_fst.add continuous_const).prodMk
            (continuous_snd.add continuous_const))).continuousOn))
    have hmem : Ioo (-R) R ×ˢ Ioo (-R) R ∈ 𝓝 p₀ :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨abs_lt.mp ((le_max_left _ _).trans_lt (lt_add_one _)),
          abs_lt.mp ((le_max_right _ _).trans_lt (lt_add_one _))⟩
    exact (hcont_on p₀ ⟨abs_le.mp ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)),
      abs_le.mp ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))⟩).continuousAt
      (Filter.mem_of_superset hmem (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  · exact le_of_tendsto (hPhitilde t q).norm <| Filter.Eventually.of_forall fun n ↦ by
      simpa only [add_sub_add_right_eq_sub] using norm_propagator_le_exp hA hM (t + s n) (q + s n)
  · exact tendsto_nhds_unique (hPhitilde t t)
      (by simp only [propagator_self hA]; exact tendsto_const_nhds)
  · have hcont_comp : Continuous (fun p : (E →L[ℂ] E) × (E →L[ℂ] E) ↦ p.1.comp p.2) :=
      (ContinuousLinearMap.compL ℂ E E E).continuous₂
    have hcomp : Tendsto
        (fun n ↦ propagator A (t + s n) (q + s n))
        atTop (𝓝 ((Phitilde t r).comp (Phitilde r q))) := by
      have hcomp' := (hcont_comp.tendsto (Phitilde t r, Phitilde r q)).comp
        ((hPhitilde t r).prodMk_nhds (hPhitilde r q))
      simpa only [Function.comp_def, propagator_comp hA] using hcomp'
    exact tendsto_nhds_unique hcomp (hPhitilde t q)
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
    set R' : ℝ := max R 0
    have hK_sub : K ⊆ Icc (-R') R' ×ˢ Icc (-R') R' := fun p hp ↦ by
      have hp' : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hp
      have hp'' : max ‖p.1‖ ‖p.2‖ ≤ R' :=
        (show max ‖p.1‖ ‖p.2‖ = ‖p‖ from (Prod.norm_def p).symm) ▸ hp'.trans (le_max_left _ _)
      exact ⟨abs_le.mp ((le_max_left _ _).trans hp''), abs_le.mp ((le_max_right _ _).trans hp'')⟩
    exact ⟨(hunif_rect (le_max_right R 0)).1.mono hK_sub,
      (hunif_rect (le_max_right R 0)).2.mono hK_sub⟩

/-- Corollary for `IsAlmostAutomorphic A` and an integer shift sequence `s' : ℕ → ℤ`. -/
theorem tendstoUniformlyOn_propagator_of_isAlmostAutomorphic {A : ℝ → E →L[ℂ] E}
    (hAA : IsAlmostAutomorphic A) (s' : ℕ → ℤ) :
    ∃ (φ : ℕ → ℕ) (Phitilde : ℝ → ℝ → E →L[ℂ] E), StrictMono φ ∧
      Continuous (Function.uncurry Phitilde) ∧
      ∀ K : Set (ℝ × ℝ), IsCompact K →
        TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ propagator A (p.1 + s' (φ n)) (p.2 + s' (φ n)))
          (Function.uncurry Phitilde) atTop K ∧
        TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ Phitilde (p.1 - s' (φ n)) (p.2 - s' (φ n)))
          (fun p : ℝ × ℝ ↦ propagator A p.1 p.2) atTop K := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hAA.isBounded_range
  have hM' : ∀ τ : ℝ, ‖A τ‖ ≤ M := fun τ ↦ hM _ ⟨τ, rfl⟩
  have hAA' := (isAlmostAutomorphic_iff.mp hAA)
  obtain ⟨φ, hφ, Atilde, hlim⟩ := hAA'.2 (fun n ↦ (s' n : ℝ))
  obtain ⟨Phitilde, hcont, -, -, -, hunif⟩ := tendstoUniformlyOn_propagator_of_twoSided hAA'.1 hM'
    (fun n ↦ (s' (φ n) : ℝ)) Atilde (fun t ↦ (hlim t).1) (fun t ↦ (hlim t).2)
  exact ⟨φ, Phitilde, hφ, hcont, hunif⟩

end VariationAndAlmostAutomorphy

section PropagatorWitness

/-- Concrete witness on `EuclideanSpace ℂ (Fin p)`: the zero generator has `propagator 0 t s = Id`.
-/
theorem propagator_zero_euclideanSpace (p : ℕ) (t s : ℝ) :
    propagator (0 : ℝ → EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin p)) t s =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin p)) := by
  let A₀ : ℝ → EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin p) := 0
  have hcont : Continuous A₀ := continuous_const
  have hconst : Dynamics.IsLinearODEEvol (fun τ : ℝ ↦ (A₀ τ).restrictScalars ℝ)
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin p))) :=
    ⟨fun _ ↦ rfl, fun τ _ ↦ by
      simpa [A₀] using hasDerivAt_const τ (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin p)))⟩
  have heq := hconst.eq_linearODEEvol (continuous_restrictScalars_real hcont)
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [propagator_apply hcont]
  exact DFunLike.congr_fun (congrFun (congrFun heq.symm t) s) x

end PropagatorWitness

end ComplexPropagator

end Papers.arxiv_2406_08088
