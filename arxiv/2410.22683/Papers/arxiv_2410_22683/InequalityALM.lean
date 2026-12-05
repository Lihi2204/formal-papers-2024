module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Lijun Ding, Yang Zheng,
   "Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear
   Convergence", arXiv:2410.22683v1, https://arxiv.org/abs/2410.22683v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22683.ProximalPoint
public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.Conic.ProperCone

/-!
# Inexact Augmented Lagrangian Methods for Convex Inequality Constraints

This module formalizes the inequality-constrained Augmented Lagrangian Method (ALM) theory from
Appendix A.2–A.3 (`appendix:ALM-inequality`, `appendix:ALM-inequality-formulation`, `main-SDP.tex`)
of Liao–Ding–Zheng (`arXiv:2410.22683v1`):

1. **Definitions (`eq:inequality-optimization`, `eq:dual-function`, `eq:AL-inequality`,
   `eq:ALM-update-inequality`, `eq:stopping-alm-1`, `eq:stopping-alm-2`)**:
   `ineqLagrangian` (`L_0`), `ineqDualFun` (`g_0`), `ineqAugLagrangianSlack` (`L_r(x, v, z)`),
   `ineqAugLagrangian` (`L_r(x, z)`), `ineqExtAugLagrangian` (`barL_r(x, z)`), `ineqDualNegObj`
   (`-g_0 + δ_{ℝ^m_+}`), `ineqDualOptSet` (`S`), `ineqPrimalOptVal` (`p★`),
   `SatisfiesIneqALMUpdates`, `SatisfiesIneqALMStoppingA`, and `SatisfiesIneqALMStoppingB`.
2. **Slack reformulation (`appendix:ALM-inequality-formulation`)**:
   `ineqAugLagrangian_eq_slack_at` and `ineqAugLagrangian_eq_iInf_slack` prove that minimizing
   `ineqAugLagrangianSlack` over `v ≥ 0` recovers `ineqAugLagrangian` at
   `v_i = max 0 (-z_i / r - F_i(x))`.
3. **Moreau envelope and PPM–ALM bridge (`prop:PPM-ALM`, Rockafellar Thm 3.2)**:
   `ineqDualFun_add_div_le_ineqAugLagrangian_add_div`, `iInf_ineqExtAugLagrangian_eq_iSup_dual`,
   `iInf_ineqExtAugLagrangian_eq_neg_moreauEnvelope` (via
   `TauCeti.fenchelPrimalVal_eq_fenchelDualVal`), and `ineqALM_ppm_bridge`.
4. **Asymptotic and local linear convergence (`prop:alm-inequility-convergence`, repaired)**:
   `ineqALM_asymptotic_convergence` (dual convergence, primal feasibility, and the repaired cost
   value gap using `‖z k‖ ^ 2 - ‖z (k + 1)‖ ^ 2`), `ineqALM_linear_convergence_at_limit`, and
   `ineqALM_linear_convergence`.
5. **Counterexample to the printed cost-gap bound (`ineqALM_printed_cost_gap_counterexample`)**:
   a 1D linear program showing that `f(x_1) - p★ = 1 > 1 / 2 = (ε_0^2 + ‖z_0 - z_1‖^2) / (2r_0)`,
   whereas the repaired bound `(ε_0^2 + ‖z_0‖^2 - ‖z_1‖^2) / (2r_0) = 3 / 2 ≥ 1` holds.

## Formalization Notes

In `arXiv:2410.22683v1`, `prop:alm-inequility-convergence`(a) prints the cost value gap bound with
`⟨c, x_{k+1}⟩`, `c_k`, and `‖z_k - z_{k+1}‖ ^ 2` in place of `f(x_{k+1})`, `r_k`, and
`‖z_k‖ ^ 2 - ‖z_{k+1}‖ ^ 2`. `ineqALM_printed_cost_gap_counterexample` refutes the printed bound
on an exact ALM step, and `ineqALM_asymptotic_convergence` proves the repaired bound.
-/

@[expose] public section

namespace Papers.arxiv_2410_22683

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace NNReal

/-! ### Private `EReal` and Euclidean Helpers -/

section Helpers

private lemma inner_euclidean_eq_sum {m : ℕ} (z w : EuclideanSpace ℝ (Fin m)) :
    ⟪z, w⟫_ℝ = ∑ i : Fin m, z.ofLp i * w.ofLp i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_euclidean_eq_sum {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    ‖w‖ ^ 2 = ∑ i : Fin m, w.ofLp i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma coe_add_neg_coe_cancel (a : EReal) (r : ℝ) :
    a + (r : EReal) + ((-r : ℝ) : EReal) = a := by
  induction a with
  | bot => simp
  | coe s => norm_cast; ring
  | top => simp

private lemma neg_iInf_ereal {ι : Sort*} (u : ι → EReal) : -(⨅ i, u i) = ⨆ i, (-u i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.neg_le_neg_iff.2 (iInf_le u i))
  rw [← EReal.neg_le_neg_iff, neg_neg]
  exact le_iInf fun i ↦ EReal.neg_le_neg_iff.1 (by rw [neg_neg]; exact le_iSup (fun j ↦ -u j) i)

private lemma neg_add_coe_ereal (a : EReal) (r : ℝ) :
    -(a + (r : EReal)) = ((-r : ℝ) : EReal) - a := by
  induction a with
  | bot => simp
  | coe s => norm_cast; ring
  | top => simp

private lemma neg_neg_add_coe_ereal (a : EReal) (r : ℝ) :
    -(-a + (r : EReal)) = a - (r : EReal) := by
  induction a with
  | bot => simp
  | coe s => norm_cast; ring
  | top => simp

private lemma eq_coe_of_ne_top_ne_bot {z : EReal} (htop : z ≠ ⊤) (hbot : z ≠ ⊥) :
    ∃ r : ℝ, z = r :=
  ⟨z.toReal, (EReal.coe_toReal htop hbot).symm⟩

private lemma eq_top_of_forall_coe_lt {a : EReal} (h : ∀ M : ℝ, (M : EReal) < a) : a = ⊤ := by
  by_contra hne
  rcases eq_or_ne a ⊥ with rfl | hbot
  · exact absurd (h 0) (not_lt_of_ge bot_le)
  · obtain ⟨r, rfl⟩ := eq_coe_of_ne_top_ne_bot hne hbot
    exact absurd (h r) (lt_irrefl _)

private lemma eq_bot_of_forall_lt_coe {a : EReal} (h : ∀ M : ℝ, a < (M : EReal)) : a = ⊥ := by
  by_contra hne
  rcases eq_or_ne a ⊤ with rfl | htop
  · exact absurd (h 0) (not_lt_of_ge le_top)
  · obtain ⟨r, rfl⟩ := eq_coe_of_ne_top_ne_bot htop hne
    exact absurd (h r) (lt_irrefl _)

end Helpers

/-! ### Definitions (`eq:inequality-optimization`–`eq:stopping-alm-2`) -/

section Definitions

/-- Ordinary Lagrangian `L_0(x, z) = f(x) + ∑ i, z_i * F_i(x)` for inequality-constrained
minimization (`main-SDP.tex:717`). -/
noncomputable def ineqLagrangian {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (x : E) (z : EuclideanSpace ℝ (Fin m)) : EReal :=
  f x + ((∑ i : Fin m, z.ofLp i * (F x).ofLp i : ℝ) : EReal)

/-- Defining formula for `ineqLagrangian`. -/
theorem ineqLagrangian_def {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (x : E) (z : EuclideanSpace ℝ (Fin m)) :
    ineqLagrangian f F x z = f x + ((∑ i : Fin m, z.ofLp i * (F x).ofLp i : ℝ) : EReal) :=
  rfl

/-- Inner-product expression for `ineqLagrangian`. -/
theorem ineqLagrangian_eq_add_inner {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (x : E) (z : EuclideanSpace ℝ (Fin m)) :
    ineqLagrangian f F x z = f x + ((⟪z, F x⟫_ℝ : ℝ) : EReal) := by
  rw [ineqLagrangian_def, inner_euclidean_eq_sum]

/-- Lagrangian dual function `g_0(z) = ⨅ x : X₀, L_0(x, z)` (`eq:dual-function`). -/
noncomputable def ineqDualFun {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E)
    (z : EuclideanSpace ℝ (Fin m)) : EReal :=
  ⨅ x : ↥X₀, ineqLagrangian f F x.1 z

/-- Defining formula for `ineqDualFun`. -/
theorem ineqDualFun_def {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E)
    (z : EuclideanSpace ℝ (Fin m)) :
    ineqDualFun f F X₀ z = ⨅ x : ↥X₀, ineqLagrangian f F x.1 z :=
  rfl

/-- Every `x ∈ X₀` bounds `ineqDualFun` from above. -/
theorem ineqDualFun_le {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) {X₀ : Set E} {x : E} (hx : x ∈ X₀)
    (z : EuclideanSpace ℝ (Fin m)) :
    ineqDualFun f F X₀ z ≤ ineqLagrangian f F x z :=
  iInf_le (fun y : ↥X₀ ↦ ineqLagrangian f F y.1 z) ⟨x, hx⟩

/-- Lower-bound characterization of `ineqDualFun`. -/
theorem le_ineqDualFun_iff {E : Type*} {m : ℕ} {f : E → EReal}
    {F : E → EuclideanSpace ℝ (Fin m)} {X₀ : Set E}
    {z : EuclideanSpace ℝ (Fin m)} {c : EReal} :
    c ≤ ineqDualFun f F X₀ z ↔ ∀ x ∈ X₀, c ≤ ineqLagrangian f F x z := by
  rw [ineqDualFun_def, le_iInf_iff]
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h y ↦ h y.1 y.2⟩

/-- Slack-variable augmented Lagrangian `L_r(x, v, z)` (`appendix:ALM-inequality-formulation`):
`f(x) + ⟪z, F x + v⟫ + (r / 2) * ‖F x + v‖ ^ 2`. -/
noncomputable def ineqAugLagrangianSlack {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (r : ℝ≥0) (x : E)
    (v z : EuclideanSpace ℝ (Fin m)) : EReal :=
  f x + ((⟪z, F x + v⟫_ℝ + (r : ℝ) / 2 * ‖F x + v‖ ^ 2 : ℝ) : EReal)

/-- Defining formula for `ineqAugLagrangianSlack`. -/
theorem ineqAugLagrangianSlack_def {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (r : ℝ≥0) (x : E)
    (v z : EuclideanSpace ℝ (Fin m)) :
    ineqAugLagrangianSlack f F r x v z =
      f x + ((⟪z, F x + v⟫_ℝ + (r : ℝ) / 2 * ‖F x + v‖ ^ 2 : ℝ) : EReal) :=
  rfl

/-- Completed-square formula for `ineqAugLagrangianSlack` when `r > 0`. -/
theorem ineqAugLagrangianSlack_eq_div {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) {r : ℝ≥0} (hr : 0 < r) (x : E)
    (v z : EuclideanSpace ℝ (Fin m)) :
    ineqAugLagrangianSlack f F r x v z =
      f x + (((‖z + (r : ℝ) • (F x + v)‖ ^ 2 - ‖z‖ ^ 2) / (2 * (r : ℝ)) : ℝ) : EReal) := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  have hsq : ‖z + (r : ℝ) • (F x + v)‖ ^ 2 - ‖z‖ ^ 2 =
      2 * (r : ℝ) * ⟪z, F x + v⟫_ℝ + (r : ℝ) ^ 2 * ‖F x + v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_of_nonneg hr_pos.le]
    ring
  rw [ineqAugLagrangianSlack_def, hsq]
  congr 2
  field_simp

/-- Classical augmented Lagrangian `L_r(x, z)` for inequality constraints (`eq:AL-inequality`):
`f(x) + (‖Π_{ℝ^m_+}(z + r • F x)‖ ^ 2 - ‖z‖ ^ 2) / (2 * r)`. -/
noncomputable def ineqAugLagrangian {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (r : ℝ≥0) (x : E)
    (z : EuclideanSpace ℝ (Fin m)) : EReal :=
  f x + (((‖(ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • F x)‖ ^ 2 - ‖z‖ ^ 2) /
    (2 * (r : ℝ)) : ℝ) : EReal)

/-- Defining formula for `ineqAugLagrangian`. -/
theorem ineqAugLagrangian_def {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (r : ℝ≥0) (x : E)
    (z : EuclideanSpace ℝ (Fin m)) :
    ineqAugLagrangian f F r x z =
      f x + (((‖(ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • F x)‖ ^ 2 - ‖z‖ ^ 2) /
        (2 * (r : ℝ)) : ℝ) : EReal) :=
  rfl

/-- Extended augmented Lagrangian `barL_r(x, z)` equal to `L_r(x, z)` on `X₀` and `⊤` outside
(`main-SDP.tex:746`). -/
noncomputable def ineqExtAugLagrangian {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E) (r : ℝ≥0) (x : E)
    (z : EuclideanSpace ℝ (Fin m)) : EReal := by
  classical exact if x ∈ X₀ then ineqAugLagrangian f F r x z else ⊤

/-- Defining formula for `ineqExtAugLagrangian`. -/
theorem ineqExtAugLagrangian_def {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E) (r : ℝ≥0) (x : E)
    (z : EuclideanSpace ℝ (Fin m)) :
    ineqExtAugLagrangian f F X₀ r x z =
      @ite EReal (x ∈ X₀) (Classical.propDecidable _) (ineqAugLagrangian f F r x z) ⊤ :=
  rfl

/-- On `X₀`, `ineqExtAugLagrangian` coincides with `ineqAugLagrangian`. -/
@[simp]
theorem ineqExtAugLagrangian_of_mem {E : Type*} {m : ℕ} {f : E → EReal}
    {F : E → EuclideanSpace ℝ (Fin m)} {X₀ : Set E} {r : ℝ≥0} {x : E} (hx : x ∈ X₀)
    (z : EuclideanSpace ℝ (Fin m)) :
    ineqExtAugLagrangian f F X₀ r x z = ineqAugLagrangian f F r x z := by
  rw [ineqExtAugLagrangian_def, ite_eq_left hx]

/-- Outside `X₀`, `ineqExtAugLagrangian` equals `⊤`. -/
@[simp]
theorem ineqExtAugLagrangian_of_notMem {E : Type*} {m : ℕ} {f : E → EReal}
    {F : E → EuclideanSpace ℝ (Fin m)} {X₀ : Set E} {r : ℝ≥0} {x : E} (hx : x ∉ X₀)
    (z : EuclideanSpace ℝ (Fin m)) :
    ineqExtAugLagrangian f F X₀ r x z = ⊤ := by
  rw [ineqExtAugLagrangian_def, ite_eq_right hx]

/-- Global infimum of `ineqExtAugLagrangian` equals the constrained infimum over `X₀`. -/
theorem iInf_ineqExtAugLagrangian_eq {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E) (r : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin m)) :
    (⨅ x : E, ineqExtAugLagrangian f F X₀ r x z) =
      ⨅ x : ↥X₀, ineqAugLagrangian f F r x.1 z := by
  refine le_antisymm (le_iInf fun x ↦ ?_) (le_iInf fun x ↦ ?_)
  · exact (iInf_le (fun y ↦ ineqExtAugLagrangian f F X₀ r y z) x.1).trans_eq
      (ineqExtAugLagrangian_of_mem x.2 z)
  · by_cases hx : x ∈ X₀
    · rw [ineqExtAugLagrangian_of_mem hx]
      exact iInf_le (fun y : ↥X₀ ↦ ineqAugLagrangian f F r y.1 z) ⟨x, hx⟩
    · rw [ineqExtAugLagrangian_of_notMem hx]
      exact le_top

/-- Extended negative dual objective `-g_0(z) + δ_{ℝ^m_+}(z)` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def ineqDualNegObj {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E)
    (z : EuclideanSpace ℝ (Fin m)) : EReal := by
  classical exact if z ∈ ProperCone.nonnegOrthant (Fin m) then -ineqDualFun f F X₀ z else ⊤

/-- Defining formula for `ineqDualNegObj`. -/
theorem ineqDualNegObj_def {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E)
    (z : EuclideanSpace ℝ (Fin m)) :
    ineqDualNegObj f F X₀ z =
      @ite EReal (z ∈ ProperCone.nonnegOrthant (Fin m)) (Classical.propDecidable _)
        (-ineqDualFun f F X₀ z) ⊤ :=
  rfl

/-- On `ProperCone.nonnegOrthant (Fin m)`, `ineqDualNegObj` equals `-ineqDualFun`. -/
@[simp]
theorem ineqDualNegObj_of_mem {E : Type*} {m : ℕ} {f : E → EReal}
    {F : E → EuclideanSpace ℝ (Fin m)} {X₀ : Set E}
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ ProperCone.nonnegOrthant (Fin m)) :
    ineqDualNegObj f F X₀ z = -ineqDualFun f F X₀ z := by
  rw [ineqDualNegObj_def, ite_eq_left hz]

/-- Outside `ProperCone.nonnegOrthant (Fin m)`, `ineqDualNegObj` equals `⊤`. -/
@[simp]
theorem ineqDualNegObj_of_notMem {E : Type*} {m : ℕ} {f : E → EReal}
    {F : E → EuclideanSpace ℝ (Fin m)} {X₀ : Set E}
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∉ ProperCone.nonnegOrthant (Fin m)) :
    ineqDualNegObj f F X₀ z = ⊤ := by
  rw [ineqDualNegObj_def, ite_eq_right hz]

/-- Properness criterion for `ineqDualNegObj`. -/
theorem isProper_ineqDualNegObj {E : Type*} {m : ℕ} {f : E → EReal}
    {F : E → EuclideanSpace ℝ (Fin m)} {X₀ : Set E}
    (hx₀ : ∃ x₀ ∈ X₀, f x₀ ≠ ⊤)
    (hz₀ : ∃ z₀ ∈ ProperCone.nonnegOrthant (Fin m), ineqDualFun f F X₀ z₀ ≠ ⊥) :
    TauCeti.IsProper (ineqDualNegObj f F X₀) := by
  obtain ⟨x₀, hx₀X, hx₀_top⟩ := hx₀
  obtain ⟨z₀, hz₀K, hz₀_bot⟩ := hz₀
  rw [TauCeti.isProper_iff]
  refine ⟨fun z ↦ ?_, z₀, ?_⟩
  · by_cases hz : z ∈ ProperCone.nonnegOrthant (Fin m)
    · rw [ineqDualNegObj_of_mem hz, ne_eq, EReal.neg_eq_bot_iff]
      have hle : ineqDualFun f F X₀ z ≤ ineqLagrangian f F x₀ z := ineqDualFun_le f F hx₀X z
      rw [ineqLagrangian_def] at hle
      exact ne_top_of_le_ne_top (EReal.add_ne_top hx₀_top (EReal.coe_ne_top _)) hle
    · rw [ineqDualNegObj_of_notMem hz]
      exact (by simp : (⊤ : EReal) ≠ ⊥)
  · rw [ineqDualNegObj_of_mem hz₀K, ne_eq, EReal.neg_eq_top_iff]
    exact hz₀_bot

/-- `ineqDualNegObj` always has a convex real epigraph. -/
theorem convex_epigraph_ineqDualNegObj {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | ineqDualNegObj f F X₀ p.1 ≤ p.2} := by
  have hepi : {p : EuclideanSpace ℝ (Fin m) × ℝ | ineqDualNegObj f F X₀ p.1 ≤ p.2} =
      ((ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ×ˢ Set.univ) ∩
        ⋂ x : ↥X₀, {p : EuclideanSpace ℝ (Fin m) × ℝ | -ineqLagrangian f F x.1 p.1 ≤ p.2} := by
    ext ⟨z, t⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, SetLike.mem_coe,
      Set.mem_univ, and_true, Set.mem_iInter]
    by_cases hz : z ∈ ProperCone.nonnegOrthant (Fin m)
    · simp [hz, ineqDualFun_def, neg_iInf_ereal]
    · simp [hz, top_le_iff, EReal.coe_ne_top]
  rw [hepi]
  refine ((ProperCone.nonnegOrthant (Fin m)).convex.prod convex_univ).inter
    (convex_iInter fun x ↦ ?_)
  induction hfx : f x.1 with
  | bot =>
      have hset : {p : EuclideanSpace ℝ (Fin m) × ℝ | -ineqLagrangian f F x.1 p.1 ≤ p.2} = ∅ := by
        ext ⟨z, t⟩; simp [ineqLagrangian_def, hfx, EReal.coe_ne_top]
      exact hset ▸ convex_empty
  | top =>
      have hset : {p : EuclideanSpace ℝ (Fin m) × ℝ |
          -ineqLagrangian f F x.1 p.1 ≤ p.2} = Set.univ := by
        ext ⟨z, t⟩; simp [ineqLagrangian_def, hfx]
      exact hset ▸ convex_univ
  | coe r =>
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, ineqLagrangian_def, hfx, Prod.smul_fst, Prod.fst_add,
        Prod.smul_snd, Prod.snd_add, smul_eq_mul, ← EReal.coe_add, ← EReal.coe_neg,
        EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
      have hlin : ∑ i : Fin m, (a • p₁.1 + b • p₂.1).ofLp i * (F x.1).ofLp i =
          a * ∑ i : Fin m, p₁.1.ofLp i * (F x.1).ofLp i +
            b * ∑ i : Fin m, p₂.1.ofLp i * (F x.1).ofLp i := by
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hrr : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
      rw [hlin]
      linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

/-- `ineqDualNegObj` is always lower semicontinuous. -/
theorem lowerSemicontinuous_ineqDualNegObj {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E) :
    LowerSemicontinuous (ineqDualNegObj f F X₀) := by
  have hneg_lsc : LowerSemicontinuous (fun z ↦ -ineqDualFun f F X₀ z) := by
    have hfun : (fun z ↦ -ineqDualFun f F X₀ z) =
        fun z ↦ ⨆ x : ↥X₀, -ineqLagrangian f F x.1 z := by
      ext z; rw [ineqDualFun_def, neg_iInf_ereal]
    rw [hfun]
    refine lowerSemicontinuous_iSup fun x ↦ ?_
    induction hfx : f x.1 with
    | bot =>
        have hc : (fun z ↦ -ineqLagrangian f F x.1 z) = fun _ ↦ ⊤ := by
          ext z; simp [ineqLagrangian_def, hfx]
        exact hc ▸ lowerSemicontinuous_const
    | top =>
        have hc : (fun z ↦ -ineqLagrangian f F x.1 z) = fun _ ↦ ⊥ := by
          ext z; simp [ineqLagrangian_def, hfx]
        exact hc ▸ lowerSemicontinuous_const
    | coe r =>
        have hcont : Continuous fun z : EuclideanSpace ℝ (Fin m) ↦ -(r + ⟪z, F x.1⟫_ℝ) :=
          (continuous_const.add (continuous_id.inner continuous_const)).neg
        have heq : (fun z ↦ -ineqLagrangian f F x.1 z) =
            fun z ↦ ((-(r + ⟪z, F x.1⟫_ℝ) : ℝ) : EReal) := by
          ext z; simp [ineqLagrangian_eq_add_inner, hfx, ← EReal.coe_add, ← EReal.coe_neg]
        exact heq ▸ (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · simp [isClosed_univ]
  · have hpre : ineqDualNegObj f F X₀ ⁻¹' Set.Iic a =
        (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ∩
          ((fun z ↦ -ineqDualFun f F X₀ z) ⁻¹' Set.Iic a) := by
      ext z
      by_cases hz : z ∈ ProperCone.nonnegOrthant (Fin m)
      · simp [hz]
      · simp [hz, top_le_iff, ha_top]
    rw [hpre]
    exact (ProperCone.nonnegOrthant (Fin m)).isClosed.inter
      ((lowerSemicontinuous_iff_isClosed_preimage.1 hneg_lsc) a)

/-- Dual optimal solution set `S = argmax_{z ≥ 0} g_0(z)` (`main-SDP.tex:757`). -/
def ineqDualOptSet {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {z | IsMinOn (ineqDualNegObj f F X₀) Set.univ z}

/-- Defining set expression for `ineqDualOptSet`. -/
theorem ineqDualOptSet_def {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E) :
    ineqDualOptSet f F X₀ = {z | IsMinOn (ineqDualNegObj f F X₀) Set.univ z} :=
  rfl

/-- Membership in `ineqDualOptSet`. -/
theorem mem_ineqDualOptSet_iff {E : Type*} {m : ℕ} {f : E → EReal}
    {F : E → EuclideanSpace ℝ (Fin m)} {X₀ : Set E} {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ ineqDualOptSet f F X₀ ↔ IsMinOn (ineqDualNegObj f F X₀) Set.univ z :=
  Iff.rfl

/-- When `ineqDualNegObj` is proper, `ineqDualOptSet` is the set of nonnegative maximizers of
`ineqDualFun`. -/
theorem mem_ineqDualOptSet_iff_isMaxOn {E : Type*} {m : ℕ} {f : E → EReal}
    {F : E → EuclideanSpace ℝ (Fin m)} {X₀ : Set E}
    (hφ : TauCeti.IsProper (ineqDualNegObj f F X₀)) {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ ineqDualOptSet f F X₀ ↔
      z ∈ ProperCone.nonnegOrthant (Fin m) ∧
        ∀ u ∈ ProperCone.nonnegOrthant (Fin m), ineqDualFun f F X₀ u ≤ ineqDualFun f F X₀ z := by
  rw [mem_ineqDualOptSet_iff, isMinOn_univ_iff]
  constructor
  · intro hz
    have hzK : z ∈ ProperCone.nonnegOrthant (Fin m) := by
      by_contra hnot
      obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
      have hle := hz z₀
      rw [ineqDualNegObj_of_notMem hnot, top_le_iff] at hle
      exact hz₀ hle
    refine ⟨hzK, fun u hu ↦ ?_⟩
    have hle := hz u
    rwa [ineqDualNegObj_of_mem hzK, ineqDualNegObj_of_mem hu, EReal.neg_le_neg_iff] at hle
  · rintro ⟨hzK, hmax⟩ u
    by_cases hu : u ∈ ProperCone.nonnegOrthant (Fin m)
    · rw [ineqDualNegObj_of_mem hzK, ineqDualNegObj_of_mem hu, EReal.neg_le_neg_iff]
      exact hmax u hu
    · rw [ineqDualNegObj_of_notMem hu]; exact le_top

/-- Primal optimal value `p★ = ⨅ x : {x ∈ X₀ | ∀ i, F_i(x) ≤ 0}, f(x)`
(`eq:inequality-optimization`). -/
noncomputable def ineqPrimalOptVal {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E) : EReal :=
  ⨅ x : ↥{x ∈ X₀ | ∀ i, (F x).ofLp i ≤ 0}, f x.1

/-- Defining formula for `ineqPrimalOptVal`. -/
theorem ineqPrimalOptVal_def {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E) :
    ineqPrimalOptVal f F X₀ = ⨅ x : ↥{x ∈ X₀ | ∀ i, (F x).ofLp i ≤ 0}, f x.1 :=
  rfl

/-- Every primal feasible point bounds `ineqPrimalOptVal` from above. -/
theorem ineqPrimalOptVal_le {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) {X₀ : Set E} {x : E} (hx : x ∈ X₀)
    (hF : ∀ i, (F x).ofLp i ≤ 0) :
    ineqPrimalOptVal f F X₀ ≤ f x :=
  iInf_le (fun y : ↥{y ∈ X₀ | ∀ i, (F y).ofLp i ≤ 0} ↦ f y.1) ⟨x, hx, hF⟩

/-- Dual multiplier update rule for the inequality-constrained ALM
(`eq:ALM-update-inequality-b`): `z_{k+1} = Π_{ℝ^m_+}(z_k + r_k • F(x_{k+1}))`. -/
def SatisfiesIneqALMUpdates {E : Type*} {m : ℕ} (F : E → EuclideanSpace ℝ (Fin m))
    (r : ℕ → ℝ≥0) (x : ℕ → E) (z : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ k, z (k + 1) = (ProperCone.nonnegOrthant (Fin m)).proj (z k + (r k : ℝ) • F (x (k + 1)))

/-- Defining condition for `SatisfiesIneqALMUpdates`. -/
theorem satisfiesIneqALMUpdates_def {E : Type*} {m : ℕ} (F : E → EuclideanSpace ℝ (Fin m))
    (r : ℕ → ℝ≥0) (x : ℕ → E) (z : ℕ → EuclideanSpace ℝ (Fin m)) :
    SatisfiesIneqALMUpdates F r x z =
      (∀ k, z (k + 1) =
        (ProperCone.nonnegOrthant (Fin m)).proj (z k + (r k : ℝ) • F (x (k + 1)))) :=
  rfl

/-- Unfolding equivalence for `SatisfiesIneqALMUpdates`. -/
@[simp]
theorem satisfiesIneqALMUpdates_iff {E : Type*} {m : ℕ} {F : E → EuclideanSpace ℝ (Fin m)}
    {r : ℕ → ℝ≥0} {x : ℕ → E} {z : ℕ → EuclideanSpace ℝ (Fin m)} :
    SatisfiesIneqALMUpdates F r x z ↔
      ∀ k, z (k + 1) =
        (ProperCone.nonnegOrthant (Fin m)).proj (z k + (r k : ℝ) • F (x (k + 1))) :=
  Iff.rfl

/-- Absolute subproblem stopping criterion (`eq:stopping-alm-1`, criterion A): `ε k ≥ 0`,
`Summable ε`, and `barL_{r_k}(x_{k+1}, z_k) ≤ ⨅ x', barL_{r_k}(x', z_k) + ε_k ^ 2 / (2r_k)`. -/
def SatisfiesIneqALMStoppingA {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E) (r : ℕ → ℝ≥0) (x : ℕ → E)
    (z : ℕ → EuclideanSpace ℝ (Fin m)) (ε : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
    ∀ k, ineqExtAugLagrangian f F X₀ (r k) (x (k + 1)) (z k) ≤
      (⨅ x' : E, ineqExtAugLagrangian f F X₀ (r k) x' (z k)) +
        ((ε k ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)

/-- Defining condition for `SatisfiesIneqALMStoppingA`. -/
theorem satisfiesIneqALMStoppingA_def {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E) (r : ℕ → ℝ≥0) (x : ℕ → E)
    (z : ℕ → EuclideanSpace ℝ (Fin m)) (ε : ℕ → ℝ) :
    SatisfiesIneqALMStoppingA f F X₀ r x z ε =
      ((∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k, ineqExtAugLagrangian f F X₀ (r k) (x (k + 1)) (z k) ≤
          (⨅ x' : E, ineqExtAugLagrangian f F X₀ (r k) x' (z k)) +
            ((ε k ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)) :=
  rfl

/-- Unfolding equivalence for `SatisfiesIneqALMStoppingA`. -/
@[simp]
theorem satisfiesIneqALMStoppingA_iff {E : Type*} {m : ℕ} {f : E → EReal}
    {F : E → EuclideanSpace ℝ (Fin m)} {X₀ : Set E} {r : ℕ → ℝ≥0} {x : ℕ → E}
    {z : ℕ → EuclideanSpace ℝ (Fin m)} {ε : ℕ → ℝ} :
    SatisfiesIneqALMStoppingA f F X₀ r x z ε ↔
      (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k, ineqExtAugLagrangian f F X₀ (r k) (x (k + 1)) (z k) ≤
          (⨅ x' : E, ineqExtAugLagrangian f F X₀ (r k) x' (z k)) +
            ((ε k ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal) :=
  Iff.rfl

/-- Relative subproblem stopping criterion (`eq:stopping-alm-2`, criterion B): `δ k ≥ 0`,
`Summable δ`, and
`barL_{r_k}(x_{k+1}, z_k) ≤ ⨅ x', barL_{r_k}(x', z_k) + δ_k ^ 2 ‖z_{k+1} - z_k‖ ^ 2 / (2r_k)`.
-/
def SatisfiesIneqALMStoppingB {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E) (r : ℕ → ℝ≥0) (x : ℕ → E)
    (z : ℕ → EuclideanSpace ℝ (Fin m)) (δ : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ δ k) ∧ Summable δ ∧
    ∀ k, ineqExtAugLagrangian f F X₀ (r k) (x (k + 1)) (z k) ≤
      (⨅ x' : E, ineqExtAugLagrangian f F X₀ (r k) x' (z k)) +
        ((δ k ^ 2 * ‖z (k + 1) - z k‖ ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)

/-- Defining condition for `SatisfiesIneqALMStoppingB`. -/
theorem satisfiesIneqALMStoppingB_def {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E) (r : ℕ → ℝ≥0) (x : ℕ → E)
    (z : ℕ → EuclideanSpace ℝ (Fin m)) (δ : ℕ → ℝ) :
    SatisfiesIneqALMStoppingB f F X₀ r x z δ =
      ((∀ k, 0 ≤ δ k) ∧ Summable δ ∧
        ∀ k, ineqExtAugLagrangian f F X₀ (r k) (x (k + 1)) (z k) ≤
          (⨅ x' : E, ineqExtAugLagrangian f F X₀ (r k) x' (z k)) +
            ((δ k ^ 2 * ‖z (k + 1) - z k‖ ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)) :=
  rfl

/-- Unfolding equivalence for `SatisfiesIneqALMStoppingB`. -/
@[simp]
theorem satisfiesIneqALMStoppingB_iff {E : Type*} {m : ℕ} {f : E → EReal}
    {F : E → EuclideanSpace ℝ (Fin m)} {X₀ : Set E} {r : ℕ → ℝ≥0} {x : ℕ → E}
    {z : ℕ → EuclideanSpace ℝ (Fin m)} {δ : ℕ → ℝ} :
    SatisfiesIneqALMStoppingB f F X₀ r x z δ ↔
      (∀ k, 0 ≤ δ k) ∧ Summable δ ∧
        ∀ k, ineqExtAugLagrangian f F X₀ (r k) (x (k + 1)) (z k) ≤
          (⨅ x' : E, ineqExtAugLagrangian f F X₀ (r k) x' (z k)) +
            ((δ k ^ 2 * ‖z (k + 1) - z k‖ ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal) :=
  Iff.rfl

end Definitions

/-! ### Slack Reformulation (`appendix:ALM-inequality-formulation`) -/

section SlackReformulation

/-- Explicit attainment of `ineqAugLagrangian` via `ineqAugLagrangianSlack` at
`vStar_i = max 0 (-z_i / r - F_i(x))`. -/
theorem ineqAugLagrangian_eq_slack_at {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) {r : ℝ≥0} (hr : 0 < r) (x : E)
    (z : EuclideanSpace ℝ (Fin m)) :
    let vStar : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 fun i ↦ max 0 (-z.ofLp i / (r : ℝ) - (F x).ofLp i)
    (∀ i, 0 ≤ vStar.ofLp i) ∧
      ineqAugLagrangian f F r x z = ineqAugLagrangianSlack f F r x vStar z := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  let vStar : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i ↦ max 0 (-z.ofLp i / (r : ℝ) - (F x).ofLp i)
  refine ⟨fun i ↦ le_max_left _ _, ?_⟩
  rw [ineqAugLagrangian_def, ineqAugLagrangianSlack_eq_div f F hr x vStar z]
  have hsum :
      ‖(ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • F x)‖ ^ 2 =
        ‖z + (r : ℝ) • (F x + vStar)‖ ^ 2 := by
    rw [norm_sq_euclidean_eq_sum, norm_sq_euclidean_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ProperCone.nonnegOrthant_proj_apply, vStar]
    have hid : -z.ofLp i / (r : ℝ) - (F x).ofLp i =
        -(z.ofLp i + (r : ℝ) * (F x).ofLp i) / (r : ℝ) := by field_simp; ring
    rcases le_total (z.ofLp i + (r : ℝ) * (F x).ofLp i) 0 with hi | hi
    · have hneg : 0 ≤ -z.ofLp i / (r : ℝ) - (F x).ofLp i :=
        hid ▸ div_nonneg (neg_nonneg.2 hi) hr_pos.le
      rw [max_eq_right hi, max_eq_right hneg, show z.ofLp i + (r : ℝ) *
        ((F x).ofLp i + (-z.ofLp i / (r : ℝ) - (F x).ofLp i)) = 0 by field_simp; ring]
    · have hnonpos : -z.ofLp i / (r : ℝ) - (F x).ofLp i ≤ 0 :=
        hid ▸ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hi) hr_pos.le
      rw [max_eq_left hi, max_eq_left hnonpos, add_zero]
  rw [hsum]

/-- Lower bound `ineqAugLagrangian f F r x z ≤ ineqAugLagrangianSlack f F r x v z` for all
nonnegative slack vectors `v ≥ 0`. -/
theorem ineqAugLagrangian_le_slack {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) {r : ℝ≥0} (hr : 0 < r) (x : E)
    {v : EuclideanSpace ℝ (Fin m)} (hv : ∀ i, 0 ≤ v.ofLp i)
    (z : EuclideanSpace ℝ (Fin m)) :
    ineqAugLagrangian f F r x z ≤ ineqAugLagrangianSlack f F r x v z := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  rw [ineqAugLagrangian_def, ineqAugLagrangianSlack_eq_div f F hr x v z]
  refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right
    (sub_le_sub_right ?_ _) (by positivity)))
  rw [norm_sq_euclidean_eq_sum, norm_sq_euclidean_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ProperCone.nonnegOrthant_proj_apply]
  rcases le_total (z.ofLp i + (r : ℝ) * (F x).ofLp i) 0 with hi | hi
  · rw [max_eq_right hi]; simpa using sq_nonneg (z.ofLp i + (r : ℝ) * ((F x).ofLp i + v.ofLp i))
  · rw [max_eq_left hi]
    exact pow_le_pow_left₀ hi (by nlinarith [hv i, hr_pos]) 2

/-- **Slack reformulation** (`appendix:ALM-inequality-formulation`): for `r > 0`,
`ineqAugLagrangian f F r x z` is the infimum of `ineqAugLagrangianSlack f F r x v z` over `v ≥ 0`.
-/
theorem ineqAugLagrangian_eq_iInf_slack {E : Type*} {m : ℕ} (f : E → EReal)
    (F : E → EuclideanSpace ℝ (Fin m)) {r : ℝ≥0} (hr : 0 < r) (x : E)
    (z : EuclideanSpace ℝ (Fin m)) :
    ineqAugLagrangian f F r x z =
      ⨅ v : {v : EuclideanSpace ℝ (Fin m) // ∀ i, 0 ≤ v.ofLp i},
        ineqAugLagrangianSlack f F r x v.1 z := by
  obtain ⟨hvStar, heq⟩ := ineqAugLagrangian_eq_slack_at f F hr x z
  refine le_antisymm (le_iInf fun v ↦ ineqAugLagrangian_le_slack f F hr x v.2 z) ?_
  exact heq.symm ▸ iInf_le (fun v : {v : EuclideanSpace ℝ (Fin m) // ∀ i, 0 ≤ v.ofLp i} ↦
    ineqAugLagrangianSlack f F r x v.1 z) ⟨_, hvStar⟩

end SlackReformulation

/-! ### Moreau Envelope and PPM–ALM Bridge (`prop:PPM-ALM`, Rockafellar Thm 3.2) -/

section MoreauEnvelopeAndPPMBridge

/-- Direct algebraic inequality connecting `ineqDualFun` and `ineqAugLagrangian` for any `x ∈ X₀`,
`r > 0`, `z`, and `u ≥ 0`. -/
theorem ineqDualFun_add_div_le_ineqAugLagrangian_add_div {E : Type*} {m : ℕ}
    (f : E → EReal) (F : E → EuclideanSpace ℝ (Fin m)) {X₀ : Set E} {x : E} (hx : x ∈ X₀)
    {r : ℝ≥0} (hr : 0 < r) (z : EuclideanSpace ℝ (Fin m))
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ ProperCone.nonnegOrthant (Fin m)) :
    ineqDualFun f F X₀ u +
        ((‖u - (ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • F x)‖ ^ 2 /
          (2 * (r : ℝ)) : ℝ) : EReal) ≤
      ineqAugLagrangian f F r x z +
        ((‖u - z‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal) := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  set zPlus := (ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • F x)
  have hg_le : ineqDualFun f F X₀ u + ((‖u - zPlus‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal) ≤
      ineqLagrangian f F x u + ((‖u - zPlus‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal) :=
    add_le_add (ineqDualFun_le f F hx u) le_rfl
  refine hg_le.trans ?_
  rw [ineqLagrangian_eq_add_inner, ineqAugLagrangian_def, add_assoc, add_assoc,
    ← EReal.coe_add, ← EReal.coe_add]
  refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
  have hinner_diff :
      ((‖zPlus‖ ^ 2 - ‖z‖ ^ 2) / (2 * (r : ℝ)) + ‖u - z‖ ^ 2 / (2 * (r : ℝ))) -
        (⟪u, F x⟫_ℝ + ‖u - zPlus‖ ^ 2 / (2 * (r : ℝ))) =
      (r : ℝ)⁻¹ * ⟪u, zPlus - (z + (r : ℝ) • F x)⟫_ℝ := by
    rw [norm_sub_sq_real u z, norm_sub_sq_real u zPlus, inner_sub_right, inner_add_right,
      inner_smul_right]
    field_simp; ring
  have hnonneg : 0 ≤ ⟪u, zPlus - (z + (r : ℝ) • F x)⟫_ℝ := by
    rw [inner_euclidean_eq_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, zPlus, ProperCone.nonnegOrthant_proj_apply]
    exact mul_nonneg (hu i) (sub_nonneg.2 (le_max_left _ _))
  linarith [mul_nonneg (inv_nonneg.2 hr_pos.le) hnonneg]

private lemma convex_epigraph_fenchelPrimal_aug {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} {f : E → EReal} {F : E → EuclideanSpace ℝ (Fin m)} {X₀ : Set E}
    (hX₀ : Convex ℝ X₀) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_conv : ∀ i, ConvexOn ℝ X₀ (fun x ↦ (F x).ofLp i)) :
    let Φ : E × EuclideanSpace ℝ (Fin m) → EReal := fun p ↦
      by classical exact if p.1 ∈ X₀ ∧ ∀ i, (F p.1).ofLp i ≤ p.2.ofLp i then f p.1 else ⊤
    Convex ℝ {q : (E × EuclideanSpace ℝ (Fin m)) × ℝ | Φ q.1 ≤ q.2} := by
  classical
  intro Φ q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at hq₁ hq₂ ⊢
  have extract {q : (E × EuclideanSpace ℝ (Fin m)) × ℝ} (hq : Φ q.1 ≤ q.2) :
      (q.1.1 ∈ X₀ ∧ ∀ i, (F q.1.1).ofLp i ≤ q.1.2.ofLp i) ∧ f q.1.1 ≤ q.2 := by
    by_cases h : q.1.1 ∈ X₀ ∧ ∀ i, (F q.1.1).ofLp i ≤ q.1.2.ofLp i
    · rw [show Φ q.1 = f q.1.1 from ite_eq_left h] at hq; exact ⟨h, hq⟩
    · rw [show Φ q.1 = ⊤ from ite_eq_right h] at hq
      exact absurd (top_le_iff.1 hq) (EReal.coe_ne_top _)
  obtain ⟨⟨hq₁X, hq₁F⟩, hq₁f⟩ := extract hq₁
  obtain ⟨⟨hq₂X, hq₂F⟩, hq₂f⟩ := extract hq₂
  have hX_comb : a • q₁.1.1 + b • q₂.1.1 ∈ X₀ := hX₀ hq₁X hq₂X ha hb hab
  have hF_comb : ∀ i, (F (a • q₁.1.1 + b • q₂.1.1)).ofLp i ≤
      (a • q₁.1.2 + b • q₂.1.2).ofLp i := fun i ↦ by
    have hci := (hF_conv i).2 hq₁X hq₂X ha hb hab
    simp only [smul_eq_mul] at hci
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hq₁F i, hq₂F i]
  have hf_comb := hf_conv (x := (q₁.1.1, q₁.2)) (y := (q₂.1.1, q₂.2)) hq₁f hq₂f ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at hf_comb
  have hcomb : a • q₁.1.1 + b • q₂.1.1 ∈ X₀ ∧
      ∀ i, (F (a • q₁.1.1 + b • q₂.1.1)).ofLp i ≤ (a • q₁.1.2 + b • q₂.1.2).ofLp i :=
    ⟨hX_comb, hF_comb⟩
  rw [show Φ (a • q₁.1 + b • q₂.1) = f (a • q₁.1.1 + b • q₂.1.1) from by
    simp only [Φ, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add]
    exact ite_eq_left hcomb]
  exact hf_comb

private lemma convex_epigraph_augPenalty {m : ℕ} {r : ℝ≥0} (hr : 0 < r)
    (z : EuclideanSpace ℝ (Fin m)) :
    let ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun v ↦
      (‖(ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • v)‖ ^ 2 - ‖z‖ ^ 2) /
        (2 * (r : ℝ))
    Convex ℝ {q : EuclideanSpace ℝ (Fin m) × ℝ | (ψ q.1 : EReal) ≤ q.2} := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  intro ψ q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
  have hsum : ‖(ProperCone.nonnegOrthant (Fin m)).proj
        (z + (r : ℝ) • (a • q₁.1 + b • q₂.1))‖ ^ 2 ≤
      a * ‖(ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • q₁.1)‖ ^ 2 +
        b * ‖(ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • q₂.1)‖ ^ 2 := by
    rw [norm_sq_euclidean_eq_sum, norm_sq_euclidean_eq_sum, norm_sq_euclidean_eq_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [ProperCone.nonnegOrthant_proj_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set s₁ := max (z.ofLp i + (r : ℝ) * q₁.1.ofLp i) 0
    set s₂ := max (z.ofLp i + (r : ℝ) * q₂.1.ofLp i) 0
    have hcomb : z.ofLp i + (r : ℝ) * (a * q₁.1.ofLp i + b * q₂.1.ofLp i) =
        a * (z.ofLp i + (r : ℝ) * q₁.1.ofLp i) + b * (z.ofLp i + (r : ℝ) * q₂.1.ofLp i) := by
      have hz : z.ofLp i = a * z.ofLp i + b * z.ofLp i := by rw [← add_mul, hab, one_mul]
      linarith
    have hmax : max (z.ofLp i + (r : ℝ) * (a * q₁.1.ofLp i + b * q₂.1.ofLp i)) 0 ≤
        a * s₁ + b * s₂ := by
      rw [hcomb]
      exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) (by positivity)
    have hsq1 := pow_le_pow_left₀ (le_max_right _ _) hmax 2
    have hsq2 : (a * s₁ + b * s₂) ^ 2 ≤ a * s₁ ^ 2 + b * s₂ ^ 2 := by
      have hid : a * s₁ ^ 2 + b * s₂ ^ 2 - (a * s₁ + b * s₂) ^ 2 = a * b * (s₁ - s₂) ^ 2 := by
        calc a * s₁ ^ 2 + b * s₂ ^ 2 - (a * s₁ + b * s₂) ^ 2
            = (a + b) * (a * s₁ ^ 2 + b * s₂ ^ 2) - (a * s₁ + b * s₂) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (s₁ - s₂) ^ 2 := by ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (s₁ - s₂)]
    linarith
  have hz_split : ‖z‖ ^ 2 = a * ‖z‖ ^ 2 + b * ‖z‖ ^ 2 := by rw [← add_mul, hab, one_mul]
  have hψ_conv : ψ (a • q₁.1 + b • q₂.1) ≤ a * ψ q₁.1 + b * ψ q₂.1 := by
    simp only [ψ]
    rw [div_le_iff₀ (by positivity)]
    have h1 : (a * ((‖(ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • q₁.1)‖ ^ 2 -
          ‖z‖ ^ 2) / (2 * (r : ℝ))) +
        b * ((‖(ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • q₂.1)‖ ^ 2 -
          ‖z‖ ^ 2) / (2 * (r : ℝ)))) * (2 * (r : ℝ)) =
        a * ‖(ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • q₁.1)‖ ^ 2 +
          b * ‖(ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • q₂.1)‖ ^ 2 - ‖z‖ ^ 2 := by
      field_simp; linarith
    linarith
  linarith [mul_le_mul_of_nonneg_left hq₁ ha, mul_le_mul_of_nonneg_left hq₂ hb]

/-- **Rockafellar Theorem 3.2 (convex inequality dual representation of augmented infimum)**:
`⨅ x, barL_r(x, z) = ⨆ u ≥ 0, (g_0(u) - ‖u - z‖ ^ 2 / (2 * r))`. -/
theorem iInf_ineqExtAugLagrangian_eq_iSup_dual {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {m : ℕ} {f : E → EReal} {F : E → EuclideanSpace ℝ (Fin m)}
    {X₀ : Set E} (hX₀ : Convex ℝ X₀) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_conv : ∀ i, ConvexOn ℝ X₀ (fun x ↦ (F x).ofLp i))
    (hf_bot : ∀ x ∈ X₀, f x ≠ ⊥) (hx₀ : ∃ x₀ ∈ X₀, f x₀ ≠ ⊤)
    {r : ℝ≥0} (hr : 0 < r) (z : EuclideanSpace ℝ (Fin m)) :
    (⨅ x : E, ineqExtAugLagrangian f F X₀ r x z) =
      ⨆ u : ↥(ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))),
        (ineqDualFun f F X₀ u.1 - ((‖u.1 - z‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal)) := by
  classical
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  let Φ : E × EuclideanSpace ℝ (Fin m) → EReal := fun p ↦
    if p.1 ∈ X₀ ∧ ∀ i, (F p.1).ofLp i ≤ p.2.ofLp i then f p.1 else ⊤
  let ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun v ↦
    (‖(ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • v)‖ ^ 2 - ‖z‖ ^ 2) /
      (2 * (r : ℝ))
  let Ψ : EuclideanSpace ℝ (Fin m) → EReal := fun v ↦ (ψ v : EReal)
  let A : E × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearMap.snd ℝ E _
  have hA (p : E × EuclideanSpace ℝ (Fin m)) : A p = p.2 := rfl
  have hΦ_bot : ∀ p : E × EuclideanSpace ℝ (Fin m), Φ p ≠ ⊥ := fun p ↦ by
    by_cases hp : p.1 ∈ X₀ ∧ ∀ i, (F p.1).ofLp i ≤ p.2.ofLp i
    · rw [show Φ p = f p.1 from ite_eq_left hp]; exact hf_bot p.1 hp.1
    · rw [show Φ p = ⊤ from ite_eq_right hp]; exact (by simp : (⊤ : EReal) ≠ ⊥)
  have haff : Continuous fun v : EuclideanSpace ℝ (Fin m) ↦ z + (r : ℝ) • v :=
    continuous_const.add (continuous_id.const_smul (r : ℝ))
  have hψ_cont : Continuous ψ :=
    ((((ProperCone.continuous_proj _).comp haff).norm.pow 2).sub continuous_const).div_const _
  obtain ⟨x₀, hx₀X, hx₀_top⟩ := hx₀
  have hq : TauCeti.HasFenchelQualification Φ Ψ A := by
    rw [TauCeti.hasFenchelQualification_iff]
    refine ⟨hΦ_bot, fun _ ↦ EReal.coe_ne_bot _, (x₀, F x₀),
      ψ ⁻¹' Set.Iio (ψ (F x₀) + 1), ψ (F x₀) + 1,
      hψ_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _)), ?_,
      fun _ hv ↦ EReal.coe_le_coe_iff.2 (le_of_lt hv)⟩
    have h0 : x₀ ∈ X₀ ∧ ∀ i, (F x₀).ofLp i ≤ (F x₀).ofLp i := ⟨hx₀X, fun _ ↦ le_rfl⟩
    simpa only [Φ, ite_eq_left h0] using hx₀_top
  have hstrong := TauCeti.fenchelPrimalVal_eq_fenchelDualVal
    (convex_epigraph_fenchelPrimal_aug hX₀ hf_conv hF_conv) (convex_epigraph_augPenalty hr z) hq
  have hprimal : TauCeti.fenchelPrimalVal Φ Ψ A =
      ⨅ x : E, ineqExtAugLagrangian f F X₀ r x z := by
    rw [TauCeti.fenchelPrimalVal_def]
    refine le_antisymm (le_iInf fun x ↦ ?_) (le_iInf fun p ↦ ?_)
    · by_cases hx : x ∈ X₀
      · rw [ineqExtAugLagrangian_of_mem hx, ineqAugLagrangian_def]
        have hmem : x ∈ X₀ ∧ ∀ i, (F x).ofLp i ≤ (F x).ofLp i := ⟨hx, fun _ ↦ le_rfl⟩
        exact (iInf_le (fun q ↦ Φ q + Ψ (A q)) (x, F x)).trans_eq (by
          simp only [Φ, Ψ, hA, ite_eq_left hmem, ψ])
      · rw [ineqExtAugLagrangian_of_notMem hx]; exact le_top
    · by_cases hp : p.1 ∈ X₀ ∧ ∀ i, (F p.1).ofLp i ≤ p.2.ofLp i
      · refine (iInf_le (fun x ↦ ineqExtAugLagrangian f F X₀ r x z) p.1).trans ?_
        rw [ineqExtAugLagrangian_of_mem hp.1, ineqAugLagrangian_def]
        simp only [Φ, Ψ, hA, ite_eq_left hp]
        refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right
          (sub_le_sub_right ?_ _) (by positivity)))
        rw [norm_sq_euclidean_eq_sum, norm_sq_euclidean_eq_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [ProperCone.nonnegOrthant_proj_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hle : z.ofLp i + (r : ℝ) * (F p.1).ofLp i ≤ z.ofLp i + (r : ℝ) * p.2.ofLp i := by
          nlinarith [hp.2 i, hr_pos]
        exact pow_le_pow_left₀ (le_max_right _ _)
          (max_le ((le_max_left _ _).trans' hle) (le_max_right _ _)) 2
      · simp only [Φ, Ψ, A, ite_eq_right hp, EReal.top_add_coe]; exact le_top
  have hdual : TauCeti.fenchelDualVal Φ Ψ A =
      ⨆ u : ↥(ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))),
        (ineqDualFun f F X₀ u.1 - ((‖u.1 - z‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal)) := by
    rw [TauCeti.fenchelDualVal_def]
    have hterm (u : EuclideanSpace ℝ (Fin m)) (hu : u ∈ ProperCone.nonnegOrthant (Fin m)) :
        let yStar := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u;
        -(TauCeti.fenchelConjugate TauCeti.strongDualPairing Φ (-yStar.comp A) +
            TauCeti.fenchelConjugate TauCeti.strongDualPairing Ψ yStar) =
          ineqDualFun f F X₀ u - ((‖u - z‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal) := by
      intro yStar
      have hy_apply (v : EuclideanSpace ℝ (Fin m)) : yStar v = ⟪u, v⟫_ℝ :=
        InnerProductSpace.toDual_apply_apply
      have hΦ_conj : TauCeti.fenchelConjugate TauCeti.strongDualPairing Φ (-yStar.comp A) =
          -ineqDualFun f F X₀ u := by
        rw [TauCeti.fenchelConjugate_apply, ineqDualFun_def, neg_iInf_ereal]
        refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun x ↦ ?_)
        · by_cases hp : p.1 ∈ X₀ ∧ ∀ i, (F p.1).ofLp i ≤ p.2.ofLp i
          · simp only [Φ, ite_eq_left hp, TauCeti.strongDualPairing_apply, neg_apply,
              ContinuousLinearMap.comp_apply, hA, hy_apply]
            have hle_inner : ⟪u, F p.1⟫_ℝ ≤ ⟪u, p.2⟫_ℝ := by
              rw [inner_euclidean_eq_sum, inner_euclidean_eq_sum]
              exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hp.2 i) (hu i)
            refine (EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (neg_le_neg hle_inner)) le_rfl).trans
              (le_trans ?_ (le_iSup (fun y : ↥X₀ ↦ -ineqLagrangian f F y.1 u) ⟨p.1, hp.1⟩))
            rw [ineqLagrangian_eq_add_inner, neg_add_coe_ereal]
          · simp only [Φ, ite_eq_right hp, EReal.sub_top]; exact bot_le
        · have hmem : x.1 ∈ X₀ ∧ ∀ i, (F x.1).ofLp i ≤ (F x.1).ofLp i := ⟨x.2, fun _ ↦ le_rfl⟩
          refine (le_iSup (fun p : E × EuclideanSpace ℝ (Fin m) ↦
            ((TauCeti.strongDualPairing p (-yStar.comp A) : ℝ) : EReal) - Φ p)
            (x.1, F x.1)).trans_eq' ?_
          simp only [Φ, ite_eq_left hmem, TauCeti.strongDualPairing_apply, neg_apply,
            ContinuousLinearMap.comp_apply, hA, hy_apply, ineqLagrangian_eq_add_inner,
            neg_add_coe_ereal]
      have hΨ_conj : TauCeti.fenchelConjugate TauCeti.strongDualPairing Ψ yStar =
          ((‖u - z‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal) := by
        refine le_antisymm (TauCeti.fenchelConjugate_le _ fun v ↦ ?_) ?_
        · simp only [TauCeti.strongDualPairing_apply, hy_apply, Ψ, ← EReal.coe_sub,
            EReal.coe_le_coe_iff]
          set p := (ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • v)
          have hpol : 0 ≤ ⟪u, p - (z + (r : ℝ) • v)⟫_ℝ := by
            have hmem := (ProperCone.nonnegOrthant (Fin m)).sub_proj_mem_polar (z + (r : ℝ) • v)
            rw [ProperCone.mem_polar_iff] at hmem
            have hle := hmem u hu
            rw [show p - (z + (r : ℝ) • v) = -(z + (r : ℝ) • v - p) by abel, inner_neg_right]
            linarith
          have hid : ‖u - z‖ ^ 2 / (2 * (r : ℝ)) - (⟪u, v⟫_ℝ - ψ v) =
              (‖u - p‖ ^ 2 + 2 * ⟪u, p - (z + (r : ℝ) • v)⟫_ℝ) / (2 * (r : ℝ)) := by
            simp only [ψ, p]
            rw [norm_sub_sq_real u z, norm_sub_sq_real u p, inner_sub_right, inner_add_right,
              inner_smul_right]
            field_simp; ring
          linarith [show 0 ≤ (‖u - p‖ ^ 2 + 2 * ⟪u, p - (z + (r : ℝ) • v)⟫_ℝ) / (2 * (r : ℝ)) by
            positivity]
        · refine (TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing Ψ
            ((r : ℝ)⁻¹ • (u - z)) yStar).trans_eq' ?_
          simp only [TauCeti.strongDualPairing_apply, hy_apply, Ψ, ψ, ← EReal.coe_sub,
            EReal.coe_eq_coe_iff]
          have hproj : (ProperCone.nonnegOrthant (Fin m)).proj
              (z + (r : ℝ) • ((r : ℝ)⁻¹ • (u - z))) = u := by
            rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
            exact ProperCone.proj_of_mem hu
          rw [hproj, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
            norm_sub_sq_real u z]
          field_simp; ring
      rw [hΦ_conj, hΨ_conj, neg_neg_add_coe_ereal]
    refine le_antisymm (iSup_le fun yStar ↦ ?_) (iSup_le fun u ↦ ?_)
    · set u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm yStar
      have hy_eq : yStar = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u :=
        ((InnerProductSpace.toDual ℝ _).apply_symm_apply yStar).symm
      by_cases hu : u ∈ ProperCone.nonnegOrthant (Fin m)
      · rw [hy_eq, hterm u hu]
        exact le_iSup (fun v : ↥(ProperCone.nonnegOrthant (Fin m) : Set _) ↦
          ineqDualFun f F X₀ v.1 - ((‖v.1 - z‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal)) ⟨u, hu⟩
      · simp only [ProperCone.mem_nonnegOrthant_iff, not_forall, not_le] at hu
        obtain ⟨i₀, hi₀⟩ := hu
        have hy_apply (v : EuclideanSpace ℝ (Fin m)) : yStar v = ⟪u, v⟫_ℝ :=
          (InnerProductSpace.toDual_symm_apply).symm
        have hΦ_top : TauCeti.fenchelConjugate TauCeti.strongDualPairing Φ (-yStar.comp A) = ⊤ := by
          refine eq_top_of_forall_coe_lt fun M ↦ ?_
          set fx₀ := (f x₀).toReal
          have hfx₀_coe : (fx₀ : EReal) = f x₀ := EReal.coe_toReal hx₀_top (hf_bot x₀ hx₀X)
          set c₀ := -⟪u, F x₀⟫_ℝ - fx₀
          set t : ℝ := max 0 ((M + 1 - c₀) / (-u.ofLp i₀))
          have ht_nn : 0 ≤ t := le_max_left _ _
          have ht_ge : M + 1 - c₀ ≤ t * (-u.ofLp i₀) :=
            (div_le_iff₀ (neg_pos.2 hi₀)).1 (le_max_right _ _)
          let v : EuclideanSpace ℝ (Fin m) := F x₀ + t • EuclideanSpace.single i₀ (1 : ℝ)
          have hv_ge : ∀ i, (F x₀).ofLp i ≤ v.ofLp i := fun i ↦ by
            simp only [v, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]
            by_cases hii : i = i₀
            · subst hii; simp [ht_nn]
            · simp [hii]
          have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing Φ
            (x₀, v) (-yStar.comp A)
          have hmem : x₀ ∈ X₀ ∧ ∀ i, (F x₀).ofLp i ≤ v.ofLp i := ⟨hx₀X, hv_ge⟩
          simp only [TauCeti.strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply,
            hA, hy_apply, Φ, ite_eq_left hmem, ← hfx₀_coe, ← EReal.coe_sub] at hsub
          have hinner_single : ⟪u, EuclideanSpace.single i₀ (1 : ℝ)⟫_ℝ = u.ofLp i₀ := by
            simp [PiLp.inner_apply]
          have hval : -⟪u, v⟫_ℝ - fx₀ = c₀ + t * (-u.ofLp i₀) := by
            simp only [v, inner_add_right, inner_smul_right, hinner_single, c₀]; ring
          rw [hval] at hsub
          exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) hsub
        have hΨ_ne_bot := TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing (f := Ψ)
          (EReal.coe_ne_top (ψ 0)) yStar
        rw [hΦ_top, EReal.top_add_of_ne_bot hΨ_ne_bot, EReal.neg_top]
        exact bot_le
    · rw [← hterm u.1 u.2]
      exact le_iSup (fun yStar : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) ↦
        -(TauCeti.fenchelConjugate TauCeti.strongDualPairing Φ (-yStar.comp A) +
          TauCeti.fenchelConjugate TauCeti.strongDualPairing Ψ yStar))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u.1)
  rw [← hprimal, ← hdual, hstrong]

/-- **Rockafellar Theorem 3.2 (Moreau-envelope identification)**: when `ineqDualNegObj` is proper,
`⨅ x, barL_r(x, z) = -moreauEnvelope (ineqDualNegObj f F X₀) r z`. -/
theorem iInf_ineqExtAugLagrangian_eq_neg_moreauEnvelope {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {m : ℕ} {f : E → EReal}
    {F : E → EuclideanSpace ℝ (Fin m)} {X₀ : Set E}
    (hX₀ : Convex ℝ X₀) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_conv : ∀ i, ConvexOn ℝ X₀ (fun x ↦ (F x).ofLp i))
    (hφ : TauCeti.IsProper (ineqDualNegObj f F X₀))
    {r : ℝ≥0} (hr : 0 < r) (z : EuclideanSpace ℝ (Fin m)) :
    (⨅ x : E, ineqExtAugLagrangian f F X₀ r x z) =
      -((TauCeti.moreauEnvelope (ineqDualNegObj f F X₀) r z : ℝ) : EReal) := by
  have hx₀ : ∃ x₀ ∈ X₀, f x₀ ≠ ⊤ := by
    have h0_bot : ineqDualNegObj f F X₀ 0 ≠ ⊥ := hφ.ne_bot 0
    have h0K : (0 : EuclideanSpace ℝ (Fin m)) ∈ ProperCone.nonnegOrthant (Fin m) :=
      (ProperCone.nonnegOrthant (Fin m)).zero_mem
    rw [ineqDualNegObj_of_mem h0K, ne_eq, EReal.neg_eq_bot_iff, ineqDualFun_def] at h0_bot
    by_contra hnot
    push Not at hnot
    apply h0_bot
    rw [iInf_eq_top]
    intro x
    simp [ineqLagrangian_def, hnot x.1 x.2]
  have hf_bot : ∀ x ∈ X₀, f x ≠ ⊥ := by
    obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
    have hz₀K : z₀ ∈ ProperCone.nonnegOrthant (Fin m) := by
      by_contra hnot
      exact hz₀ (ineqDualNegObj_of_notMem hnot)
    rw [ineqDualNegObj_of_mem hz₀K, ne_eq, EReal.neg_eq_top_iff] at hz₀
    intro x hx hfx
    apply hz₀
    rw [← le_bot_iff]
    exact (ineqDualFun_le f F hx z₀).trans_eq (by simp [ineqLagrangian_def, hfx])
  rw [iInf_ineqExtAugLagrangian_eq_iSup_dual hX₀ hf_conv hF_conv hf_bot hx₀ hr z,
    TauCeti.coe_moreauEnvelope_eq_moreauYosida hφ (convex_epigraph_ineqDualNegObj f F X₀)
      (lowerSemicontinuous_ineqDualNegObj f F X₀) hr z,
    TauCeti.moreauYosida_eq_iInf]
  simp_rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hr]
  rw [neg_iInf_ereal]
  refine le_antisymm (iSup_le fun u ↦ ?_) (iSup_le fun u ↦ ?_)
  · refine (le_iSup (fun v : EuclideanSpace ℝ (Fin m) ↦
      -(ineqDualNegObj f F X₀ v + ((dist z v ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal))) u.1).trans_eq' ?_
    rw [ineqDualNegObj_of_mem u.2, dist_comm, dist_eq_norm, neg_neg_add_coe_ereal]
  · by_cases hu : u ∈ ProperCone.nonnegOrthant (Fin m)
    · rw [ineqDualNegObj_of_mem hu, dist_comm, dist_eq_norm, neg_neg_add_coe_ereal]
      exact le_iSup (fun v : ↥(ProperCone.nonnegOrthant (Fin m) : Set _) ↦
        ineqDualFun f F X₀ v.1 - ((‖v.1 - z‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal)) ⟨u, hu⟩
    · rw [ineqDualNegObj_of_notMem hu, EReal.top_add_coe, EReal.neg_top]
      exact bot_le

/-- **PPM–ALM bridge (`prop:PPM-ALM`, Rockafellar Prop 6)**: for `r > 0` and
`zPlus = Π_{ℝ^m_+}(z + r • F x)`,
`(⨅ x', barL_r(x', z)) + ‖zPlus - prox_{r, -g_0}(z)‖ ^ 2 / (2r) ≤ barL_r(x, z)`. -/
theorem ineqALM_ppm_bridge {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {m : ℕ} {f : E → EReal} {F : E → EuclideanSpace ℝ (Fin m)} {X₀ : Set E}
    (hX₀ : Convex ℝ X₀) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_conv : ∀ i, ConvexOn ℝ X₀ (fun x ↦ (F x).ofLp i))
    (hφ : TauCeti.IsProper (ineqDualNegObj f F X₀))
    {r : ℝ≥0} (hr : 0 < r) (x : E) (z : EuclideanSpace ℝ (Fin m)) :
    (⨅ x' : E, ineqExtAugLagrangian f F X₀ r x' z) +
        ((‖(ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • F x) -
            TauCeti.proximalMap (ineqDualNegObj f F X₀) r z‖ ^ 2 /
          (2 * (r : ℝ)) : ℝ) : EReal) ≤
      ineqExtAugLagrangian f F X₀ r x z := by
  by_cases hx : x ∈ X₀
  · rw [ineqExtAugLagrangian_of_mem hx]
    set φ := ineqDualNegObj f F X₀
    set p := TauCeti.proximalMap φ r z
    set zPlus := (ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • F x)
    have hconv_φ := convex_epigraph_ineqDualNegObj f F X₀
    have hlsc_φ := lowerSemicontinuous_ineqDualNegObj f F X₀
    have hp_top : φ p ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hφ hconv_φ hlsc_φ hr z
    have hp_mem : p ∈ ProperCone.nonnegOrthant (Fin m) := by
      by_contra hnot
      exact hp_top (ineqDualNegObj_of_notMem hnot)
    have hp_coe : φ p = ((φ p).toReal : EReal) := (EReal.coe_toReal hp_top (hφ.ne_bot p)).symm
    have hg_p : ineqDualFun f F X₀ p = ((-(φ p).toReal : ℝ) : EReal) := by
      have h1 : φ p = -ineqDualFun f F X₀ p := ineqDualNegObj_of_mem hp_mem
      have h2 : -ineqDualFun f F X₀ p = ((φ p).toReal : EReal) := h1.symm.trans hp_coe
      rw [← neg_neg (ineqDualFun f F X₀ p), h2, EReal.coe_neg]
    have henv_eq := TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv_φ hlsc_φ hr z
    have hinf_eq := iInf_ineqExtAugLagrangian_eq_neg_moreauEnvelope hX₀ hf_conv hF_conv hφ hr z
    have halg := ineqDualFun_add_div_le_ineqAugLagrangian_add_div f F hx hr z hp_mem
    rcases eq_or_ne (ineqAugLagrangian f F r x z) ⊤ with htop | htop
    · rw [htop]; exact le_top
    have hx_bot : ineqAugLagrangian f F r x z ≠ ⊥ := fun hbot ↦ by
      have hle := iInf_le (fun x' : E ↦ ineqExtAugLagrangian f F X₀ r x' z) x
      rw [ineqExtAugLagrangian_of_mem hx, hbot, hinf_eq, le_bot_iff] at hle
      exact EReal.coe_ne_bot _ hle
    obtain ⟨Lval, hL⟩ := eq_coe_of_ne_top_ne_bot htop hx_bot
    rw [hg_p, hL, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at halg
    rw [hinf_eq, ← EReal.coe_neg, ← EReal.coe_add, hL, EReal.coe_le_coe_iff]
    rw [norm_sub_rev z p] at henv_eq
    rw [norm_sub_rev zPlus p, henv_eq]
    linarith
  · rw [ineqExtAugLagrangian_of_notMem hx]
    exact le_top

end MoreauEnvelopeAndPPMBridge

/-! ### Convergence (`prop:alm-inequility-convergence`, Repaired) -/

section Convergence

private lemma norm_sub_proximalMap_le_of_ineqALM_gap {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {m : ℕ} {f : E → EReal} {F : E → EuclideanSpace ℝ (Fin m)}
    {X₀ : Set E} (hX₀ : Convex ℝ X₀) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_conv : ∀ i, ConvexOn ℝ X₀ (fun x ↦ (F x).ofLp i))
    (hφ : TauCeti.IsProper (ineqDualNegObj f F X₀)) {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k)
    {x : ℕ → E} {z : ℕ → EuclideanSpace ℝ (Fin m)}
    (hupd : SatisfiesIneqALMUpdates F r x z) {k : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hgap : ineqExtAugLagrangian f F X₀ (r k) (x (k + 1)) (z k) ≤
      (⨅ x' : E, ineqExtAugLagrangian f F X₀ (r k) x' (z k)) +
        ((b ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal)) :
    ‖z (k + 1) - TauCeti.proximalMap (ineqDualNegObj f F X₀) (r k) (z k)‖ ≤ b := by
  have hbridge := ineqALM_ppm_bridge hX₀ hf_conv hF_conv hφ (hr k) (x (k + 1)) (z k)
  rw [← hupd k] at hbridge
  have hinf := iInf_ineqExtAugLagrangian_eq_neg_moreauEnvelope hX₀ hf_conv hF_conv hφ (hr k) (z k)
  have hle :
      ((-TauCeti.moreauEnvelope (ineqDualNegObj f F X₀) (r k) (z k) : ℝ) : EReal) +
          ((‖z (k + 1) - TauCeti.proximalMap (ineqDualNegObj f F X₀) (r k) (z k)‖ ^ 2 /
            (2 * (r k : ℝ)) : ℝ) : EReal) ≤
        ((-TauCeti.moreauEnvelope (ineqDualNegObj f F X₀) (r k) (z k) : ℝ) : EReal) +
          ((b ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal) := by
    rw [EReal.coe_neg, ← hinf]
    exact hbridge.trans hgap
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have h2r : (0 : ℝ) < 2 * (r k : ℝ) := mul_pos two_pos (NNReal.coe_pos.2 (hr k))
  have hsq :
      ‖z (k + 1) - TauCeti.proximalMap (ineqDualNegObj f F X₀) (r k) (z k)‖ ^ 2 ≤ b ^ 2 := by
    rw [← div_le_div_iff_of_pos_right h2r]; linarith
  exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg b]) hb).2

/-- Stopping criterion A for inequality ALM implies `SatisfiesPPMStoppingA` on `ineqDualNegObj`. -/
theorem satisfiesPPMStoppingA_of_ineqALM {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {m : ℕ} {f : E → EReal} {F : E → EuclideanSpace ℝ (Fin m)}
    {X₀ : Set E} (hX₀ : Convex ℝ X₀) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_conv : ∀ i, ConvexOn ℝ X₀ (fun x ↦ (F x).ofLp i))
    (hφ : TauCeti.IsProper (ineqDualNegObj f F X₀)) {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k)
    {x : ℕ → E} {z : ℕ → EuclideanSpace ℝ (Fin m)} {ε : ℕ → ℝ}
    (hupd : SatisfiesIneqALMUpdates F r x z)
    (hA : SatisfiesIneqALMStoppingA f F X₀ r x z ε) :
    SatisfiesPPMStoppingA (ineqDualNegObj f F X₀) r z ε :=
  ⟨hA.1, hA.2.1, fun k ↦ norm_sub_proximalMap_le_of_ineqALM_gap hX₀ hf_conv hF_conv hφ hr hupd
    (hA.1 k) (hA.2.2 k)⟩

/-- Stopping criterion B for inequality ALM implies `SatisfiesPPMStoppingB` on `ineqDualNegObj`. -/
theorem satisfiesPPMStoppingB_of_ineqALM {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {m : ℕ} {f : E → EReal} {F : E → EuclideanSpace ℝ (Fin m)}
    {X₀ : Set E} (hX₀ : Convex ℝ X₀) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_conv : ∀ i, ConvexOn ℝ X₀ (fun x ↦ (F x).ofLp i))
    (hφ : TauCeti.IsProper (ineqDualNegObj f F X₀)) {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k)
    {x : ℕ → E} {z : ℕ → EuclideanSpace ℝ (Fin m)} {δ : ℕ → ℝ}
    (hupd : SatisfiesIneqALMUpdates F r x z)
    (hB : SatisfiesIneqALMStoppingB f F X₀ r x z δ) :
    SatisfiesPPMStoppingB (ineqDualNegObj f F X₀) r z δ :=
  ⟨hB.1, hB.2.1, fun k ↦ norm_sub_proximalMap_le_of_ineqALM_gap hX₀ hf_conv hF_conv hφ hr hupd
    (mul_nonneg (hB.1 k) (norm_nonneg _)) (by simpa only [mul_pow] using hB.2.2 k)⟩

/-- **Primal feasibility bound** (`prop:alm-inequility-convergence`(a)):
`(F (x (k + 1))).ofLp i ≤ ‖z (k + 1) - z k‖ / (r k : ℝ)`. -/
theorem ineqALM_primal_feasibility_bound {E : Type*} {m : ℕ}
    {F : E → EuclideanSpace ℝ (Fin m)} {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k)
    {x : ℕ → E} {z : ℕ → EuclideanSpace ℝ (Fin m)}
    (hupd : SatisfiesIneqALMUpdates F r x z) (k : ℕ) (i : Fin m) :
    (F (x (k + 1))).ofLp i ≤ ‖z (k + 1) - z k‖ / (r k : ℝ) := by
  have hr_pos : (0 : ℝ) < r k := NNReal.coe_pos.2 (hr k)
  have hle_proj : (z k).ofLp i + (r k : ℝ) * (F (x (k + 1))).ofLp i ≤ (z (k + 1)).ofLp i := by
    rw [hupd k, ProperCone.nonnegOrthant_proj_apply]
    simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      using le_max_left ((z k).ofLp i + (r k : ℝ) * (F (x (k + 1))).ofLp i) 0
  have hdiff : (r k : ℝ) * (F (x (k + 1))).ofLp i ≤ (z (k + 1) - z k).ofLp i := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply]; linarith
  have hnorm_coord : (z (k + 1) - z k).ofLp i ≤ ‖z (k + 1) - z k‖ :=
    (le_abs_self _).trans (PiLp.norm_apply_le (z (k + 1) - z k) i)
  exact (le_div_iff₀ hr_pos).2 (by nlinarith)

/-- Every feasible point `x_feas` yields `⨅ x', barL_r(x', z) ≤ f x_feas`, hence
`⨅ x', barL_r(x', z) ≤ ineqPrimalOptVal f F X₀`. -/
theorem iInf_ineqExtAugLagrangian_le_ineqPrimalOptVal {E : Type*} {m : ℕ}
    (f : E → EReal) (F : E → EuclideanSpace ℝ (Fin m)) (X₀ : Set E)
    {r : ℝ≥0} (hr : 0 < r) (z : EuclideanSpace ℝ (Fin m)) :
    (⨅ x' : E, ineqExtAugLagrangian f F X₀ r x' z) ≤ ineqPrimalOptVal f F X₀ := by
  refine le_iInf fun y ↦ (iInf_le (fun x' : E ↦ ineqExtAugLagrangian f F X₀ r x' z) y.1).trans ?_
  rw [ineqExtAugLagrangian_of_mem y.2.1, ineqAugLagrangian_def]
  have hpen_nonpos :
      (‖(ProperCone.nonnegOrthant (Fin m)).proj (z + (r : ℝ) • F y.1)‖ ^ 2 - ‖z‖ ^ 2) /
        (2 * (r : ℝ)) ≤ 0 := by
    have h2r : (0 : ℝ) < 2 * (r : ℝ) := mul_pos two_pos (NNReal.coe_pos.2 hr)
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) h2r.le
    rw [norm_sq_euclidean_eq_sum, norm_sq_euclidean_eq_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [ProperCone.nonnegOrthant_proj_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hle_z : z.ofLp i + (r : ℝ) * (F y.1).ofLp i ≤ z.ofLp i := by
      nlinarith [y.2.2 i, NNReal.coe_pos.2 hr]
    rcases le_total (z.ofLp i + (r : ℝ) * (F y.1).ofLp i) 0 with hi | hi
    · rw [max_eq_right hi]; simpa using sq_nonneg (z.ofLp i)
    · rw [max_eq_left hi]; exact pow_le_pow_left₀ hi hle_z 2
  simpa only [EReal.coe_zero, add_zero] using
    add_le_add (le_rfl : f y.1 ≤ f y.1) (EReal.coe_le_coe_iff.2 hpen_nonpos)

/-- **Repaired cost value gap bound** (`prop:alm-inequility-convergence`(a)):
`f (x (k + 1)) ≤ p★ + (ε_k ^ 2 + ‖z_k‖ ^ 2 - ‖z_{k+1}‖ ^ 2) / (2r_k)`. -/
theorem ineqALM_cost_gap_bound {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {m : ℕ} {f : E → EReal} {F : E → EuclideanSpace ℝ (Fin m)} {X₀ : Set E}
    (hX₀ : Convex ℝ X₀) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_conv : ∀ i, ConvexOn ℝ X₀ (fun x ↦ (F x).ofLp i))
    (hφ : TauCeti.IsProper (ineqDualNegObj f F X₀)) {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k)
    {x : ℕ → E} {z : ℕ → EuclideanSpace ℝ (Fin m)} {ε : ℕ → ℝ}
    (hupd : SatisfiesIneqALMUpdates F r x z)
    (hA : SatisfiesIneqALMStoppingA f F X₀ r x z ε) (k : ℕ) :
    f (x (k + 1)) ≤ ineqPrimalOptVal f F X₀ +
      (((ε k ^ 2 + ‖z k‖ ^ 2 - ‖z (k + 1)‖ ^ 2) / (2 * (r k : ℝ)) : ℝ) : EReal) := by
  have hstop := hA.2.2 k
  have hinf := iInf_ineqExtAugLagrangian_eq_neg_moreauEnvelope hX₀ hf_conv hF_conv hφ (hr k) (z k)
  have hx_mem : x (k + 1) ∈ X₀ := by
    by_contra hnot
    rw [ineqExtAugLagrangian_of_notMem hnot, hinf, ← EReal.coe_neg, ← EReal.coe_add,
      top_le_iff] at hstop
    exact EReal.coe_ne_top _ hstop
  have haug_le : ineqAugLagrangian f F (r k) (x (k + 1)) (z k) ≤
      ineqPrimalOptVal f F X₀ + ((ε k ^ 2 / (2 * (r k : ℝ)) : ℝ) : EReal) := by
    rw [← ineqExtAugLagrangian_of_mem hx_mem (z k)]
    exact hstop.trans (add_le_add (iInf_ineqExtAugLagrangian_le_ineqPrimalOptVal f F X₀
      (hr k) (z k)) le_rfl)
  rw [ineqAugLagrangian_def, ← hupd k] at haug_le
  set pen : ℝ := (‖z (k + 1)‖ ^ 2 - ‖z k‖ ^ 2) / (2 * (r k : ℝ))
  have hadd := add_le_add haug_le (le_rfl : ((-pen : ℝ) : EReal) ≤ ((-pen : ℝ) : EReal))
  rw [coe_add_neg_coe_cancel] at hadd
  refine hadd.trans_eq ?_
  rw [add_assoc, ← EReal.coe_add]
  congr 2
  simp only [pen]
  ring

/-- **Asymptotic convergence of inequality-constrained inexact ALM**
(`prop:alm-inequility-convergence`(a), repaired cost value gap): under `S.Nonempty`, positive
step sizes bounded below (`0 < r_inf ≤ r k`), `SatisfiesIneqALMUpdates`, and
`SatisfiesIneqALMStoppingA`, the dual sequence converges to some `z_inf ∈ S`, primal feasibility
holds as `F_i(x_{k+1}) ≤ ‖z_{k+1} - z_k‖ / r_k`, and the repaired cost value gap holds. -/
theorem ineqALM_asymptotic_convergence {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {m : ℕ} {f : E → EReal} {F : E → EuclideanSpace ℝ (Fin m)}
    {X₀ : Set E} (hX₀ : Convex ℝ X₀) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_conv : ∀ i, ConvexOn ℝ X₀ (fun x ↦ (F x).ofLp i))
    (hφ : TauCeti.IsProper (ineqDualNegObj f F X₀))
    (hS : (ineqDualOptSet f F X₀).Nonempty)
    {r : ℕ → ℝ≥0} {r_inf : ℝ≥0} (hr_pos : 0 < r_inf) (hr_lb : ∀ k, r_inf ≤ r k)
    {x : ℕ → E} {z : ℕ → EuclideanSpace ℝ (Fin m)} {ε : ℕ → ℝ}
    (hupd : SatisfiesIneqALMUpdates F r x z)
    (hA : SatisfiesIneqALMStoppingA f F X₀ r x z ε) :
    (∃ z_inf ∈ ineqDualOptSet f F X₀, Tendsto z atTop (𝓝 z_inf)) ∧
      (∀ k i, (F (x (k + 1))).ofLp i ≤ ‖z (k + 1) - z k‖ / (r k : ℝ)) ∧
      (∀ k, f (x (k + 1)) ≤ ineqPrimalOptVal f F X₀ +
        (((ε k ^ 2 + ‖z k‖ ^ 2 - ‖z (k + 1)‖ ^ 2) / (2 * (r k : ℝ)) : ℝ) : EReal)) := by
  have hr (k : ℕ) : 0 < r k := lt_of_lt_of_le hr_pos (hr_lb k)
  refine ⟨inexactPPM_asymptotic_convergence hφ (convex_epigraph_ineqDualNegObj f F X₀)
      (lowerSemicontinuous_ineqDualNegObj f F X₀) hS hr_pos hr_lb
      (satisfiesPPMStoppingA_of_ineqALM hX₀ hf_conv hF_conv hφ hr hupd hA),
    fun k i ↦ ineqALM_primal_feasibility_bound hr hupd k i,
    fun k ↦ ineqALM_cost_gap_bound hX₀ hf_conv hF_conv hφ hr hupd hA k⟩

/-- **Local linear convergence of inequality-constrained inexact ALM at the dual limit**
(`prop:alm-inequility-convergence`(b)): when `z` converges to `z_inf` and `ineqDualNegObj`
satisfies `HasQuadraticGrowthOn` on a neighborhood `U` of `z_inf`, dual distances to `S` contract
linearly. -/
theorem ineqALM_linear_convergence_at_limit {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {m : ℕ} {f : E → EReal} {F : E → EuclideanSpace ℝ (Fin m)}
    {X₀ : Set E} (hX₀ : Convex ℝ X₀) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_conv : ∀ i, ConvexOn ℝ X₀ (fun x ↦ (F x).ofLp i))
    (hφ : TauCeti.IsProper (ineqDualNegObj f F X₀))
    (hS : (ineqDualOptSet f F X₀).Nonempty)
    {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k) {x : ℕ → E}
    {z : ℕ → EuclideanSpace ℝ (Fin m)} {ε δ : ℕ → ℝ}
    (hupd : SatisfiesIneqALMUpdates F r x z)
    (hA : SatisfiesIneqALMStoppingA f F X₀ r x z ε)
    (hB : SatisfiesIneqALMStoppingB f F X₀ r x z δ)
    {z_inf : EuclideanSpace ℝ (Fin m)} (hz_lim : Tendsto z atTop (𝓝 z_inf))
    {U : Set (EuclideanSpace ℝ (Fin m))} {μq : ℝ} (hU : U ∈ 𝓝 z_inf)
    (hQG : HasQuadraticGrowthOn (ineqDualNegObj f F X₀) U μq) :
    ∃ kHat > 0, ∀ k ≥ kHat, δ k < 1 ∧
      Metric.infDist (z (k + 1)) (ineqDualOptSet f F X₀) ≤
        ((1 / Real.sqrt ((r k : ℝ) * μq + 1) + 2 * δ k) / (1 - δ k)) *
          Metric.infDist (z k) (ineqDualOptSet f F X₀) :=
  inexactPPM_linear_convergence_at_limit hφ (convex_epigraph_ineqDualNegObj f F X₀)
    (lowerSemicontinuous_ineqDualNegObj f F X₀) hS hr
    (satisfiesPPMStoppingA_of_ineqALM hX₀ hf_conv hF_conv hφ hr hupd hA)
    (satisfiesPPMStoppingB_of_ineqALM hX₀ hf_conv hF_conv hφ hr hupd hB)
    hz_lim hU hQG

/-- **Local linear convergence of inequality-constrained inexact ALM on a neighborhood of `S`**
(`prop:alm-inequility-convergence`(b)): when `S ⊆ interior U` and `HasQuadraticGrowthOn` holds on
`U`, both stopping criteria with `0 < r_inf ≤ r k` yield eventual linear convergence of
`dist(z k, S)`. -/
theorem ineqALM_linear_convergence {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {m : ℕ} {f : E → EReal} {F : E → EuclideanSpace ℝ (Fin m)}
    {X₀ : Set E} (hX₀ : Convex ℝ X₀) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hF_conv : ∀ i, ConvexOn ℝ X₀ (fun x ↦ (F x).ofLp i))
    (hφ : TauCeti.IsProper (ineqDualNegObj f F X₀))
    (hS : (ineqDualOptSet f F X₀).Nonempty)
    {r : ℕ → ℝ≥0} {r_inf : ℝ≥0} (hr_pos : 0 < r_inf) (hr_lb : ∀ k, r_inf ≤ r k)
    {x : ℕ → E} {z : ℕ → EuclideanSpace ℝ (Fin m)} {ε δ : ℕ → ℝ}
    (hupd : SatisfiesIneqALMUpdates F r x z)
    (hA : SatisfiesIneqALMStoppingA f F X₀ r x z ε)
    (hB : SatisfiesIneqALMStoppingB f F X₀ r x z δ)
    {U : Set (EuclideanSpace ℝ (Fin m))} {μq : ℝ}
    (hU : ineqDualOptSet f F X₀ ⊆ interior U)
    (hQG : HasQuadraticGrowthOn (ineqDualNegObj f F X₀) U μq) :
    ∃ kHat > 0, ∀ k ≥ kHat, δ k < 1 ∧
      Metric.infDist (z (k + 1)) (ineqDualOptSet f F X₀) ≤
        ((1 / Real.sqrt ((r k : ℝ) * μq + 1) + 2 * δ k) / (1 - δ k)) *
          Metric.infDist (z k) (ineqDualOptSet f F X₀) :=
  inexactPPM_linear_convergence hφ (convex_epigraph_ineqDualNegObj f F X₀)
    (lowerSemicontinuous_ineqDualNegObj f F X₀) hS hr_pos hr_lb
    (satisfiesPPMStoppingA_of_ineqALM hX₀ hf_conv hF_conv hφ
      (fun k ↦ lt_of_lt_of_le hr_pos (hr_lb k)) hupd hA)
    (satisfiesPPMStoppingB_of_ineqALM hX₀ hf_conv hF_conv hφ
      (fun k ↦ lt_of_lt_of_le hr_pos (hr_lb k)) hupd hB)
    hU hQG

end Convergence

/-! ### Counterexample to the Printed Cost Value Gap (`ineqALM_printed_cost_gap_counterexample`) -/

section Counterexample

/-- **Erratum 4 counterexample (`prop:alm-inequility-convergence`(a))**: for the 1D linear program
`min x` subject to `-x ≤ 0` (`X₀ = univ`, `m = 1`, `f(x) = x`, `F(x) = -x`) with `r_k = 1`,
`ε_k = 0`, `z_0 = 2`, `x_1 = 1`, `z_1 = 1` (and `x_{k+1} = 0`, `z_k = 1` for `k ≥ 1`), the dual
optimal set is `S = {1}` (`p★ = 0`) and exact ALM updates hold, yet the printed cost-gap bound
`(ε_0 ^ 2 + ‖z_0 - z_1‖ ^ 2) / (2r_0) = 1 / 2 < 1 = f(x_1) - p★` fails at `k = 0`, while the
repaired bound `(ε_0 ^ 2 + ‖z_0‖ ^ 2 - ‖z_1‖ ^ 2) / (2r_0) = 3 / 2 ≥ 1` holds. -/
theorem ineqALM_printed_cost_gap_counterexample :
    ∃ (X₀ : Set ℝ) (f : ℝ → EReal) (F : ℝ → EuclideanSpace ℝ (Fin 1))
      (r : ℕ → ℝ≥0) (x : ℕ → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin 1)) (ε : ℕ → ℝ),
      X₀ = Set.univ ∧
      Convex ℝ X₀ ∧
      Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2} ∧
      (∀ i, ConvexOn ℝ X₀ (fun t ↦ (F t).ofLp i)) ∧
      TauCeti.IsProper (ineqDualNegObj f F X₀) ∧
      ineqDualOptSet f F X₀ = {!₂[1]} ∧
      (ineqDualOptSet f F X₀).Nonempty ∧
      ineqPrimalOptVal f F X₀ = (0 : EReal) ∧
      (∀ k, 0 < r k) ∧
      SatisfiesIneqALMUpdates F r x z ∧
      SatisfiesIneqALMStoppingA f F X₀ r x z ε ∧
      z 0 = !₂[2] ∧
      x 1 = 1 ∧
      z 1 = !₂[1] ∧
      ineqPrimalOptVal f F X₀ +
          (((ε 0 ^ 2 + ‖z 0 - z 1‖ ^ 2) / (2 * (r 0 : ℝ)) : ℝ) : EReal) <
        f (x 1) ∧
      f (x 1) ≤ ineqPrimalOptVal f F X₀ +
        (((ε 0 ^ 2 + ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2) / (2 * (r 0 : ℝ)) : ℝ) : EReal) := by
  let X₀ : Set ℝ := Set.univ
  let f : ℝ → EReal := fun t ↦ (t : EReal)
  let F : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ !₂[-t]
  let r : ℕ → ℝ≥0 := fun _ ↦ 1
  let x : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
  let z : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k = 0 then !₂[2] else !₂[1]
  let ε : ℕ → ℝ := fun _ ↦ 0
  have hfin1 (w : EuclideanSpace ℝ (Fin 1)) (c : ℝ) : w = !₂[c] ↔ w.ofLp 0 = c :=
    ⟨fun h ↦ by subst h; rfl, fun h ↦ by ext i; fin_cases i; exact h⟩
  have hnorm1 (c : ℝ) : ‖(!₂[c] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = c ^ 2 := by
    rw [norm_sq_euclidean_eq_sum]; simp
  have hf_conv : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      smul_eq_mul, EReal.coe_le_coe_iff, f] at hp₁ hp₂ ⊢
    nlinarith
  have hF_conv : ∀ i, ConvexOn ℝ X₀ (fun t ↦ (F t).ofLp i) := fun i ↦ by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    fin_cases i
    simp [F]
  have hL0 (t : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
      ineqLagrangian f F t w = (((1 - w.ofLp 0) * t : ℝ) : EReal) := by
    simp only [ineqLagrangian_def, Fin.sum_univ_one, f, F, Matrix.cons_val_zero,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring
  have hg_val (w : EuclideanSpace ℝ (Fin 1)) :
      ineqDualFun f F X₀ w = if w.ofLp 0 = 1 then (0 : EReal) else ⊥ := by
    rw [ineqDualFun_def]
    by_cases hw : w.ofLp 0 = 1
    · rw [ite_eq_left hw]
      refine le_antisymm ?_ (le_iInf fun t ↦ ?_)
      · refine (iInf_le (fun y : ↥X₀ ↦ ineqLagrangian f F y.1 w) ⟨0, mem_univ _⟩).trans_eq ?_
        simp [hL0, hw]
      · simp [hL0, hw]
    · rw [ite_eq_right hw]
      refine eq_bot_of_forall_lt_coe fun M ↦ ?_
      have hne : 1 - w.ofLp 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
      let t : ℝ := (M - 1) / (1 - w.ofLp 0)
      have hle := iInf_le (fun y : ↥X₀ ↦ ineqLagrangian f F y.1 w) ⟨t, mem_univ _⟩
      rw [hL0, show (1 - w.ofLp 0) * t = M - 1 by dsimp only [t]; field_simp] at hle
      exact hle.trans_lt (EReal.coe_lt_coe_iff.2 (sub_one_lt M))
  have hneg_val (w : EuclideanSpace ℝ (Fin 1)) :
      ineqDualNegObj f F X₀ w = if w = !₂[1] then (0 : EReal) else ⊤ := by
    by_cases hw : w = !₂[1]
    · subst hw
      have hK : (!₂[1] : EuclideanSpace ℝ (Fin 1)) ∈ ProperCone.nonnegOrthant (Fin 1) :=
        fun i ↦ by fin_cases i; norm_num
      have h10 : (!₂[1] : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 1 := by simp
      rw [ite_eq_left rfl, ineqDualNegObj_of_mem hK, hg_val, ite_eq_left h10, neg_zero]
    · rw [ite_eq_right hw]
      have hw0 : w.ofLp 0 ≠ 1 := fun h ↦ hw ((hfin1 w 1).2 h)
      by_cases hK : w ∈ ProperCone.nonnegOrthant (Fin 1)
      · rw [ineqDualNegObj_of_mem hK, hg_val, ite_eq_right hw0, EReal.neg_bot]
      · exact ineqDualNegObj_of_notMem hK
  have hφ : TauCeti.IsProper (ineqDualNegObj f F X₀) := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun w ↦ ?_, !₂[1], ?_⟩
    · rw [hneg_val]
      by_cases hw : w = !₂[1]
      · rw [ite_eq_left hw]; exact EReal.coe_ne_bot _
      · rw [ite_eq_right hw]; exact (by simp : (⊤ : EReal) ≠ ⊥)
    · rw [hneg_val, ite_eq_left rfl]; exact EReal.coe_ne_top _
  have hS_eq : ineqDualOptSet f F X₀ = {!₂[1]} := by
    ext w
    rw [mem_ineqDualOptSet_iff, isMinOn_univ_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h u ↦ ?_⟩
    · by_contra hne
      have hle := h !₂[1]
      rw [hneg_val, ite_eq_right hne, hneg_val, ite_eq_left rfl, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    · subst h
      rw [hneg_val, ite_eq_left rfl, hneg_val]
      by_cases hu : u = !₂[1]
      · rw [ite_eq_left hu]
      · rw [ite_eq_right hu]; exact le_top
  have hp_val : ineqPrimalOptVal f F X₀ = (0 : EReal) := by
    rw [ineqPrimalOptVal_def]
    refine le_antisymm ?_ (le_iInf fun y ↦ ?_)
    · have hy0 : (0 : ℝ) ∈ X₀ ∧ ∀ i : Fin 1, (F 0).ofLp i ≤ 0 :=
        ⟨mem_univ _, fun i ↦ by fin_cases i; simp [F]⟩
      exact (iInf_le (fun y : ↥{t ∈ X₀ | ∀ i, (F t).ofLp i ≤ 0} ↦ f y.1) ⟨0, hy0⟩).trans_eq rfl
    · have h0y : 0 ≤ y.1 := by
        have h := y.2.2 0
        simp only [F, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h
        linarith
      exact EReal.coe_le_coe_iff.2 h0y
  have hupd : SatisfiesIneqALMUpdates F r x z := fun k ↦ by
    ext i
    fin_cases i
    rw [ProperCone.nonnegOrthant_proj_apply]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      r, F]
    rcases k with _ | k
    · simp [z, x]; norm_num
    · simp only [z, x, Nat.succ_ne_zero, ↓reduceIte, Nat.succ.injEq]
      change (1 : ℝ) = max (1 + (1 : ℝ) * -0) 0
      norm_num
  have haug_min (k : ℕ) (t : ℝ) :
      ineqAugLagrangian f F (r k) (x (k + 1)) (z k) ≤ ineqAugLagrangian f F (r k) t (z k) := by
    rw [ineqAugLagrangian_def, ineqAugLagrangian_def, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, norm_sq_euclidean_eq_sum, norm_sq_euclidean_eq_sum,
      norm_sq_euclidean_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [ProperCone.nonnegOrthant_proj_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, r, NNReal.coe_one, one_mul, mul_one, F,
      Matrix.cons_val_zero]
    rcases k with _ | k
    · simp only [z, x, ↓reduceIte]
      change 1 + (max (2 + -1) 0 ^ 2 - 2 ^ 2) / 2 ≤ t + (max (2 + -t) 0 ^ 2 - 2 ^ 2) / 2
      rcases le_total (2 + -t) 0 with ht | ht
      · rw [max_eq_right ht]; norm_num; linarith
      · rw [max_eq_left ht]; norm_num; nlinarith [sq_nonneg (t - 1)]
    · simp only [z, x, Nat.succ_ne_zero, ↓reduceIte, Nat.succ.injEq]
      change (if k + 2 = 1 then (1 : ℝ) else 0) +
          (max (1 + -(if k + 2 = 1 then (1 : ℝ) else 0)) 0 ^ 2 - 1 ^ 2) / 2 ≤
        t + (max (1 + -t) 0 ^ 2 - 1 ^ 2) / 2
      rw [ite_eq_right (by omega : k + 2 ≠ 1)]
      rcases le_total (1 + -t) 0 with ht | ht
      · rw [max_eq_right ht]; norm_num; linarith
      · rw [max_eq_left ht]; norm_num; nlinarith [sq_nonneg t]
  have hA : SatisfiesIneqALMStoppingA f F X₀ r x z ε := by
    refine ⟨fun _ ↦ le_rfl, summable_zero, fun k ↦ ?_⟩
    rw [show ε k ^ 2 / (2 * (r k : ℝ)) = 0 by norm_num [ε, r], EReal.coe_zero, add_zero,
      ineqExtAugLagrangian_of_mem (mem_univ _)]
    refine le_iInf fun t ↦ ?_
    rw [ineqExtAugLagrangian_of_mem (mem_univ _)]
    exact haug_min k t
  have hdiff1 : z 0 - z 1 = !₂[1] := by
    rw [hfin1]
    simp only [z, ↓reduceIte, one_ne_zero, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero]
    norm_num
  have hgap_fail : ineqPrimalOptVal f F X₀ +
      (((ε 0 ^ 2 + ‖z 0 - z 1‖ ^ 2) / (2 * (r 0 : ℝ)) : ℝ) : EReal) < f (x 1) := by
    rw [hp_val, zero_add, hdiff1, hnorm1]
    simp only [ε, r, x, ↓reduceIte, f, NNReal.coe_one]
    norm_num [← EReal.coe_lt_coe_iff]
    exact EReal.coe_lt_coe_iff.2 (by norm_num)
  have hgap_ok : f (x 1) ≤ ineqPrimalOptVal f F X₀ +
      (((ε 0 ^ 2 + ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2) / (2 * (r 0 : ℝ)) : ℝ) : EReal) := by
    have hz0 : z 0 = !₂[2] := rfl
    have hz1 : z 1 = !₂[1] := rfl
    rw [hp_val, zero_add, hz0, hz1, hnorm1 2, hnorm1 1]
    simp only [ε, r, x, ↓reduceIte, f, NNReal.coe_one]
    exact EReal.coe_le_coe_iff.2 (by norm_num)
  exact ⟨X₀, f, F, r, x, z, ε, rfl, convex_univ, hf_conv, hF_conv, hφ, hS_eq,
    ⟨!₂[1], by simp [hS_eq]⟩, hp_val, fun _ ↦ zero_lt_one, hupd, hA, rfl, rfl, rfl,
    hgap_fail, hgap_ok⟩

end Counterexample

end Papers.arxiv_2410_22683
