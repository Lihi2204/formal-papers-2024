module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Gantert, Timo Vilkas, "The averaging
   process on infinite graphs", arXiv:2408.06859v1, https://arxiv.org/abs/2408.06859. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06859.PathwiseAveraging

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing of Maximal Sender and Recipient SAD Contributions

This module builds on `Papers.arxiv_2408_06859.PathwiseAveraging` to establish almost-sure
vanishing of the maximal outgoing and incoming Sharing-a-Drink (SAD) contributions on infinite
connected bounded-degree graphs:

* `maxSenderKernel`, `senderEnergy`, and `exists_senderEnergy_drop_of_gap`: maximal outgoing SAD
  contribution from a sender vertex, its quadratic energy, pathwise monotonicity in time, and a
  uniform energy drop whenever `maxSenderKernel` remains bounded away from zero.
* `tendsto_maxSenderKernel_zero_of_isPathwiseGood`, `tendsto_maxSenderKernel_zero_ae`: almost-sure
  vanishing of the maximal sender contribution (Lemma 3.2).
* `maxRecipientKernel`, `tendsto_maxRecipientKernel_zero_ae`,
  `tendsto_sup_maxRecipientKernel_zero_ae`: almost-sure vanishing of the maximal incoming SAD
  contribution to a fixed recipient vertex and its tail supremum (Lemma 3.3,
  and Corollary 3.4).

## Source correspondence

* `main.tex` (`arXiv:2408.06859v1`): Section 3 (`\label{avg}`,
  lines 335–371), Lemma 3.2, Lemma 3.3, and
  Corollary 3.4.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_06859

section WeightSymmetryHelpers

theorem sadKernel_nonneg_of_Icc_one {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (u v : V) :
    0 ≤ sadKernel G d r μ M t u v := by
  rcases le_or_gt t 0 with ht | ht
  · rw [sadKernel_of_nonpos G d r μ M ht]
    by_cases huv : v = u
    · subst huv; simp
    · simp [huv]
  · have hgood' := h.isGoodAllSlices_restrict_Ioc hr ht.le
    rw [sadKernel_eq_avgProcess_dirac,
      avgProcess_eq_applyUpdates_of_sealed ht hgood' Finset.Subset.rfl, ← sadProfile_def]
    refine sadProfile_nonneg u (fun p hp ↦ ?_) v
    obtain ⟨e, _, s, _, rfl, _⟩ := mem_chronologicalEdges_imp hp
    exact hμ e.val s

theorem sadKernel_le_one_of_Icc_one {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (u v : V) :
    sadKernel G d r μ M t u v ≤ 1 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [sadKernel_of_nonpos G d r μ M ht]
    by_cases huv : v = u
    · subst huv; simp
    · simp [huv]
  · have hgood' := h.isGoodAllSlices_restrict_Ioc hr ht.le
    rw [sadKernel_eq_avgProcess_dirac,
      avgProcess_eq_applyUpdates_of_sealed ht hgood' Finset.Subset.rfl, ← sadProfile_def]
    refine sadProfile_le_one u (fun p hp ↦ ?_) v
    obtain ⟨e, _, s, _, rfl, _⟩ := mem_chronologicalEdges_imp hp
    exact hμ e.val s

end WeightSymmetryHelpers

section MaxSenderAndEnergy

/-- Maximal outgoing Sharing-a-Drink contribution `sup_{v ∈ V} ξ_t(u, v)` from sender `u` at
time `t`. -/
def maxSenderKernel {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (μ : Sym2 V → ℝ → ℝ) (M : G.edgeSet → Measure ℝ) (t : ℝ) (u : V) : ℝ :=
  sSup (Set.range (fun v : V ↦ sadKernel G d r μ M t u v))

/-- Definitional equation for `maxSenderKernel`. -/
theorem maxSenderKernel_def {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (μ : Sym2 V → ℝ → ℝ) (M : G.edgeSet → Measure ℝ) (t : ℝ) (u : V) :
    maxSenderKernel G d r μ M t u = sSup (Set.range (fun v : V ↦ sadKernel G d r μ M t u v)) :=
  rfl

/-- Quadratic sender energy `∑' v, ξ_t(u, v)^2` of the SAD profile started at `u` at time `t`. -/
def senderEnergy {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (μ : Sym2 V → ℝ → ℝ) (M : G.edgeSet → Measure ℝ) (t : ℝ) (u : V) : ℝ :=
  ∑' v : V, (sadKernel G d r μ M t u v) ^ 2

/-- Definitional equation for `senderEnergy`. -/
theorem senderEnergy_def {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (μ : Sym2 V → ℝ → ℝ) (M : G.edgeSet → Measure ℝ) (t : ℝ) (u : V) :
    senderEnergy G d r μ M t u = ∑' v : V, (sadKernel G d r μ M t u v) ^ 2 :=
  rfl

theorem sadKernel_le_maxSenderKernel_of_Icc_one {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (u v : V) :
    sadKernel G d r μ M t u v ≤ maxSenderKernel G d r μ M t u := by
  refine le_csSup ⟨1, ?_⟩ (Set.mem_range_self v)
  rintro _ ⟨w, rfl⟩
  exact sadKernel_le_one_of_Icc_one h hr hμ t u w

theorem maxSenderKernel_nonneg_of_Icc_one {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (u : V) :
    0 ≤ maxSenderKernel G d r μ M t u :=
  (sadKernel_nonneg_of_Icc_one h hr hμ t u u).trans
    (sadKernel_le_maxSenderKernel_of_Icc_one h hr hμ t u u)

theorem maxSenderKernel_le_one_of_Icc_one {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (u : V) :
    maxSenderKernel G d r μ M t u ≤ 1 := by
  refine csSup_le (@Set.range_nonempty _ _ ⟨u⟩ _) ?_
  rintro _ ⟨v, rfl⟩
  exact sadKernel_le_one_of_Icc_one h hr hμ t u v

theorem maxSenderKernel_anti_of_Icc_one {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (u : V) :
    maxSenderKernel G d r μ M t₂ u ≤ maxSenderKernel G d r μ M t₁ u := by
  let Δ := t₂ - t₁
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr ht₁₂
  let μ' : Sym2 V → ℝ → ℝ := fun e s ↦ μ e (s + t₁)
  let M' : G.edgeSet → Measure ℝ := fun e ↦ (M e).map (fun s ↦ s - t₁)
  have h' : IsPathwiseGood G d r M' := h.shift ht₁
  have hμ' : ∀ e s, μ' e s ∈ Set.Icc (0 : ℝ) 1 := fun e s ↦ hμ e (s + t₁)
  refine csSup_le (@Set.range_nonempty _ _ ⟨u⟩ _) ?_
  rintro _ ⟨v, rfl⟩
  dsimp only
  have hadd : t₁ + Δ = t₂ := add_sub_cancel t₁ t₂
  rw [← hadd, sadKernel_add_of_isPathwiseGood h hr ht₁ hΔ μ u v]
  let S' := (finite_support_sadKernel_left_of_isPathwiseGood h' hr μ' Δ v).toFinset
  have hvanish : ∀ w ∉ S', sadKernel G d r μ M t₁ u w * sadKernel G d r μ' M' Δ w v = 0 := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hw
    have hw0 : sadKernel G d r μ' M' Δ w v = 0 :=
      le_antisymm hw (sadKernel_nonneg_of_Icc_one h' hr hμ' Δ w v)
    rw [hw0, mul_zero]
  have hsupp_w : ∀ w ∉ S', sadKernel G d r μ' M' Δ w v = 0 := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hw
    exact le_antisymm hw (sadKernel_nonneg_of_Icc_one h' hr hμ' Δ w v)
  have hsum_one : ∑ w ∈ S', sadKernel G d r μ' M' Δ w v = 1 := by
    have hts : ∑' w : V, sadKernel G d r μ' M' Δ w v = ∑ w ∈ S', sadKernel G d r μ' M' Δ w v :=
      tsum_eq_sum (s := S') hsupp_w
    rw [← hts]
    exact tsum_sadKernel_left_eq_one_of_isPathwiseGood h' hr μ' Δ v
  rw [tsum_eq_sum (s := S') hvanish]
  calc ∑ w ∈ S', sadKernel G d r μ M t₁ u w * sadKernel G d r μ' M' Δ w v
      ≤ ∑ w ∈ S', maxSenderKernel G d r μ M t₁ u * sadKernel G d r μ' M' Δ w v :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right
          (sadKernel_le_maxSenderKernel_of_Icc_one h hr hμ t₁ u w)
          (sadKernel_nonneg_of_Icc_one h' hr hμ' Δ w v)
    _ = maxSenderKernel G d r μ M t₁ u * ∑ w ∈ S', sadKernel G d r μ' M' Δ w v := by
        rw [← Finset.mul_sum]
    _ = maxSenderKernel G d r μ M t₁ u := by
        rw [hsum_one, mul_one]

/-- Pointwise bound `sadKernel G d r μ M t u v ≤ maxSenderKernel G d r μ M t u`. -/
theorem sadKernel_le_maxSenderKernel_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2)) (t : ℝ) (u v : V) :
    sadKernel G d r μ M t u v ≤ maxSenderKernel G d r μ M t u :=
  sadKernel_le_maxSenderKernel_of_Icc_one h hr
    (fun e s ↦ ⟨(hμ e s).1, (hμ e s).2.trans (by norm_num)⟩) t u v

/-- Nonnegativity of `maxSenderKernel` on pathwise good clock configurations. -/
theorem maxSenderKernel_nonneg_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2)) (t : ℝ) (u : V) :
    0 ≤ maxSenderKernel G d r μ M t u :=
  maxSenderKernel_nonneg_of_Icc_one h hr
    (fun e s ↦ ⟨(hμ e s).1, (hμ e s).2.trans (by norm_num)⟩) t u

/-- Upper bound `maxSenderKernel ≤ 1` on pathwise good clock configurations. -/
theorem maxSenderKernel_le_one_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2)) (t : ℝ) (u : V) :
    maxSenderKernel G d r μ M t u ≤ 1 :=
  maxSenderKernel_le_one_of_Icc_one h hr
    (fun e s ↦ ⟨(hμ e s).1, (hμ e s).2.trans (by norm_num)⟩) t u

/-- At `t = 0`, the maximal sender contribution equals `1`. -/
theorem maxSenderKernel_zero_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2)) (u : V) :
    maxSenderKernel G d r μ M 0 u = 1 := by
  refine le_antisymm (maxSenderKernel_le_one_of_isPathwiseGood h hr hμ 0 u) ?_
  have h0 : sadKernel G d r μ M 0 u u = 1 := by
    rw [sadKernel_of_nonpos G d r μ M le_rfl, diracProfile_self]
  rw [← h0]
  exact sadKernel_le_maxSenderKernel_of_isPathwiseGood h hr hμ 0 u u

/-- Pathwise antitonicity of `maxSenderKernel` in `t ≥ 0`. -/
theorem maxSenderKernel_anti_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (u : V) :
    maxSenderKernel G d r μ M t₂ u ≤ maxSenderKernel G d r μ M t₁ u :=
  maxSenderKernel_anti_of_Icc_one h hr
    (fun e s ↦ ⟨(hμ e s).1, (hμ e s).2.trans (by norm_num)⟩) ht₁ ht₁₂ u

/-- Nonnegativity of `senderEnergy`. -/
theorem senderEnergy_nonneg {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (μ : Sym2 V → ℝ → ℝ) (M : G.edgeSet → Measure ℝ) (t : ℝ) (u : V) :
    0 ≤ senderEnergy G d r μ M t u :=
  tsum_nonneg fun _ ↦ sq_nonneg _

private theorem senderEnergy_eq_sum_of_supp {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} {μ : Sym2 V → ℝ → ℝ} (t : ℝ) (u : V)
    {S : Finset V} (hsupp : ∀ v ∉ S, sadKernel G d r μ M t u v = 0) :
    senderEnergy G d r μ M t u = ∑ v ∈ S, (sadKernel G d r μ M t u v) ^ 2 := by
  rw [senderEnergy_def]
  exact tsum_eq_sum fun v hv ↦ by rw [hsupp v hv, sq, mul_zero]

private theorem senderEnergy_le_one_of_Icc_one {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (u : V) :
    senderEnergy G d r μ M t u ≤ 1 := by
  let S := (finite_support_sadKernel_right_of_isPathwiseGood h hr μ t u).toFinset
  have hsupp : ∀ v ∉ S, sadKernel G d r μ M t u v = 0 := by
    intro v hv
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hv
    exact le_antisymm hv (sadKernel_nonneg_of_Icc_one h hr hμ t u v)
  rw [senderEnergy_eq_sum_of_supp t u hsupp]
  calc ∑ v ∈ S, (sadKernel G d r μ M t u v) ^ 2
      ≤ ∑ v ∈ S, sadKernel G d r μ M t u v := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have h0 := sadKernel_nonneg_of_Icc_one h hr hμ t u v
        have h1 := sadKernel_le_one_of_Icc_one h hr hμ t u v
        nlinarith
    _ = ∑' v : V, sadKernel G d r μ M t u v :=
        (tsum_eq_sum fun v hv ↦ hsupp v hv).symm
    _ = 1 := tsum_sadKernel_right_eq_one_of_isPathwiseGood h hr μ t u

/-- Upper bound `senderEnergy ≤ 1` on pathwise good clock configurations. -/
theorem senderEnergy_le_one_of_isPathwiseGood {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2)) (t : ℝ) (u : V) :
    senderEnergy G d r μ M t u ≤ 1 :=
  senderEnergy_le_one_of_Icc_one h hr
    (fun e s ↦ ⟨(hμ e s).1, (hμ e s).2.trans (by norm_num)⟩) t u

private theorem sum_sq_applyUpdates_le {V : Type*} {S : Finset V} {φ : List (Sym2 V × ℝ)}
    (hφ : ∀ p ∈ φ, p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ z ∈ p.1, z ∈ S) (η : V → ℝ) :
    ∑ v ∈ S, applyUpdates φ η v ^ 2 ≤ ∑ v ∈ S, η v ^ 2 := by
  induction φ generalizing η with
  | nil => exact le_rfl
  | cons p φ ih =>
    obtain ⟨hp_w, hp_mem⟩ := hφ p List.mem_cons_self
    have hrest := ih (fun q hq ↦ hφ q (List.mem_cons_of_mem p hq)) (edgeUpdate p.1 p.2 η)
    have hstep : ∑ v ∈ S, edgeUpdate p.1 p.2 η v ^ 2 ≤ ∑ v ∈ S, η v ^ 2 := by
      rcases p with ⟨e, α⟩
      induction e using Sym2.ind with
      | _ x y =>
        by_cases hxy : x = y
        · subst hxy; simp
        · have hx : x ∈ S := hp_mem x (Sym2.mem_mk_left x y)
          have hy : y ∈ S := hp_mem y (Sym2.mem_mk_right x y)
          have hdrop := sum_sq_sub_edgeUpdate hx hy hxy α η
          have hα0 : 0 ≤ α := hp_w.1
          have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hp_w.2
          have h2 : 0 ≤ (η x - η y) ^ 2 := sq_nonneg _
          have hnonneg : 0 ≤ 2 * α * (1 - α) * (η x - η y) ^ 2 := by positivity
          linarith
    exact hrest.trans hstep

private theorem senderEnergy_anti_of_Icc_one {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (u : V) :
    senderEnergy G d r μ M t₂ u ≤ senderEnergy G d r μ M t₁ u := by
  classical
  let B₁ := (finite_support_sadKernel_right_of_isPathwiseGood h hr μ t₁ u).toFinset
  let B₂ := (finite_support_sadKernel_right_of_isPathwiseGood h hr μ t₂ u).toFinset
  let B₀ := B₁ ∪ B₂
  have hsupp₁ : ∀ v ∉ B₁, sadKernel G d r μ M t₁ u v = 0 := by
    intro v hv
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hv
    exact le_antisymm hv (sadKernel_nonneg_of_Icc_one h hr hμ t₁ u v)
  have hsupp₂ : ∀ v ∉ B₂, sadKernel G d r μ M t₂ u v = 0 := by
    intro v hv
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hv
    exact le_antisymm hv (sadKernel_nonneg_of_Icc_one h hr hμ t₂ u v)
  obtain ⟨S, hB₀_S, hagree⟩ :=
    avgProcess_eq_applyUpdates_interval_of_isPathwiseGood h hr ht₁ ht₁₂ B₀
  let F := incidentEdgeFinset G (isPathwiseGood_iff.mp h).1 S
  let S' := S ∪ S.biUnion fun x ↦ ((isPathwiseGood_iff.mp h).1 x).toFinset
  let φ := chronologicalEdges F M t₁ t₂ (fun e s ↦ μ e.val s)
  let η₁ := fun v ↦ sadKernel G d r μ M t₁ u v
  let η₂ := fun v ↦ sadKernel G d r μ M t₂ u v
  have hS_S' : S ⊆ S' := Finset.subset_union_left
  have hB₀_S' : B₀ ⊆ S' := hB₀_S.trans hS_S'
  have hB₁_S' : B₁ ⊆ S' := Finset.subset_union_left.trans hB₀_S'
  have hB₂_S' : B₂ ⊆ S' := Finset.subset_union_right.trans hB₀_S'
  have hφ_props : ∀ p ∈ φ, p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ z ∈ p.1, z ∈ S' := by
    intro p hp
    obtain ⟨e, heF, s, _, rfl, _⟩ := mem_chronologicalEdges_imp hp
    refine ⟨hμ e.val s, fun z hz ↦ ?_⟩
    rw [mem_incidentEdgeFinset] at heF
    obtain ⟨w, hwS, hwe⟩ := heF
    by_cases hzw : z = w
    · subst hzw; exact hS_S' hwS
    · rcases e with ⟨e_val, he_adj⟩
      induction e_val using Sym2.ind with
      | _ a₁ a₂ =>
        rw [Sym2.mem_iff] at hwe hz
        have hadj_zw : G.Adj w z := by
          rcases hwe with rfl | rfl <;> rcases hz with rfl | rfl
          · exact False.elim (hzw rfl)
          · exact he_adj
          · exact he_adj.symm
          · exact False.elim (hzw rfl)
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hwS, ?_⟩)
        exact ((isPathwiseGood_iff.mp h).1 w).mem_toFinset.mpr hadj_zw
  have hagree_all : ∀ v ∈ S', η₂ v = applyUpdates φ η₁ v := by
    have hnonneg_app : ∀ v, 0 ≤ applyUpdates φ η₁ v :=
      applyUpdates_nonneg (fun p hp ↦ (hφ_props p hp).1) (sadKernel_nonneg_of_Icc_one h hr hμ t₁ u)
    have hsum_app : ∑ v ∈ S', applyUpdates φ η₁ v = 1 := by
      have hts : ∑' v : V, sadKernel G d r μ M t₁ u v = ∑ v ∈ S', sadKernel G d r μ M t₁ u v :=
        tsum_eq_sum (s := S') fun v hv ↦ hsupp₁ v fun hv1 ↦ hv (hB₁_S' hv1)
      rw [sum_applyUpdates_eq (fun p hp z hz ↦ (hφ_props p hp).2 z hz), ← hts]
      exact tsum_sadKernel_right_eq_one_of_isPathwiseGood h hr μ t₁ u
    have hsum_B₀ : ∑ v ∈ B₀, applyUpdates φ η₁ v = 1 := by
      have hcongr : ∑ v ∈ B₀, applyUpdates φ η₁ v = ∑ v ∈ B₀, η₂ v :=
        Finset.sum_congr rfl fun v hv ↦ (hagree v hv (fun e s ↦ μ e s) (diracProfile u)).symm
      have hts : ∑' v : V, sadKernel G d r μ M t₂ u v = ∑ v ∈ B₀, sadKernel G d r μ M t₂ u v :=
        tsum_eq_sum (s := B₀) fun v hv ↦ hsupp₂ v fun hv2 ↦
          hv (Finset.mem_union_right _ hv2)
      rw [hcongr, ← hts]
      exact tsum_sadKernel_right_eq_one_of_isPathwiseGood h hr μ t₂ u
    have hrest_zero : ∑ v ∈ S' \ B₀, applyUpdates φ η₁ v = 0 := by
      have hpart := Finset.sum_sdiff (f := fun v ↦ applyUpdates φ η₁ v) hB₀_S'
      linarith
    have hvanish_sdiff : ∀ v ∈ S' \ B₀, applyUpdates φ η₁ v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hnonneg_app v).mp hrest_zero
    intro v hv
    by_cases hvB : v ∈ B₀
    · exact hagree v hvB (fun e s ↦ μ e s) (diracProfile u)
    · rw [hvanish_sdiff v (Finset.mem_sdiff.mpr ⟨hv, hvB⟩)]
      exact hsupp₂ v fun hv2 ↦ hvB (Finset.mem_union_right _ hv2)
  rw [senderEnergy_eq_sum_of_supp t₂ u (fun v hv ↦ hsupp₂ v fun hv2 ↦ hv (hB₂_S' hv2)),
    senderEnergy_eq_sum_of_supp t₁ u (fun v hv ↦ hsupp₁ v fun hv1 ↦ hv (hB₁_S' hv1))]
  calc ∑ v ∈ S', η₂ v ^ 2
      = ∑ v ∈ S', applyUpdates φ η₁ v ^ 2 :=
        Finset.sum_congr rfl fun v hv ↦ by rw [hagree_all v hv]
    _ ≤ ∑ v ∈ S', η₁ v ^ 2 := sum_sq_applyUpdates_le hφ_props η₁

/-- Pathwise antitonicity of `senderEnergy` in `t ≥ 0`. -/
theorem senderEnergy_anti_of_isPathwiseGood {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (u : V) :
    senderEnergy G d r μ M t₂ u ≤ senderEnergy G d r μ M t₁ u :=
  senderEnergy_anti_of_Icc_one h hr
    (fun e s ↦ ⟨(hμ e s).1, (hμ e s).2.trans (by norm_num)⟩) ht₁ ht₁₂ u

private theorem exists_threshold_gap_of_infinite {V : Type*} [Infinite V] (G : SimpleGraph V)
    (hconn : G.Connected) (η : V → ℝ) (hη : ∀ v, 0 ≤ η v) {S : Finset V}
    (hsupp : ∀ v ∉ S, η v = 0) (hsum : ∑ v ∈ S, η v = 1)
    {v₀ : V} {ε : ℝ} (hε0 : 0 < ε) (hv₀ : ε ≤ η v₀) :
    ∃ (a b : ℝ) (u w : V), G.Adj u w ∧ ε ^ 2 / 6 ≤ b - a ∧
      η u ≤ a ∧ b ≤ η w ∧ ∀ z : V, η z ≤ a ∨ b ≤ η z := by
  classical
  let A : Finset V := S.filter (fun v ↦ ε / 2 ≤ η v)
  have hv₀S : v₀ ∈ S := by
    by_contra hnot
    linarith [hsupp v₀ hnot]
  have hv₀A : v₀ ∈ A := Finset.mem_filter.mpr ⟨hv₀S, by linarith⟩
  have hA_card_bound : (A.card : ℝ) * (ε / 2) ≤ 1 := by
    calc (A.card : ℝ) * (ε / 2) = ∑ _v ∈ A, (ε / 2) := by simp
      _ ≤ ∑ v ∈ A, η v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v ∈ S, η v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun v _ _ ↦ hη v
      _ = 1 := hsum
  let L : List ℝ := (A.image η).sort (· ≤ ·)
  let L' : List ℝ := (ε / 2) :: L
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort (A.image η) (· ≤ ·)
  have hL'_sorted : L'.Pairwise (· ≤ ·) := by
    refine List.pairwise_cons.mpr ⟨?_, hL_sorted⟩
    intro x hx
    rw [Finset.mem_sort, Finset.mem_image] at hx
    rcases hx with ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.mp hv).2
  have hv₀L : η v₀ ∈ L := by
    rw [Finset.mem_sort]
    exact Finset.mem_image_of_mem η hv₀A
  have hL_ne : L ≠ [] := List.ne_nil_of_mem hv₀L
  have hL_len : L.length ≤ A.card := by
    simpa [L] using Finset.card_image_le (s := A) (f := η)
  let δ := ε ^ 2 / 6
  have hδ_pos : 0 < δ := by positivity
  have hpwise : ∀ {i j : ℕ} (hi : i < L'.length) (hj : j < L'.length), i ≤ j → L'[i] ≤ L'[j] := by
    intro i j hi hj hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hL'_sorted i j hi hj hlt
  have hpwiseL : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i] ≤ L[j] := by
    intro i j hi hj hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hL_sorted i j hi hj hlt
  have hex_gap : ¬ L'.IsChain (fun x y ↦ y - x < δ) := by
    intro hchain
    have hlast_ge : η v₀ ≤ L.getLast hL_ne := by
      obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hv₀L
      have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
      have hle_last : L[i] ≤ L[L.length - 1] :=
        hpwiseL hi (Nat.sub_lt hlen_pos Nat.one_pos) (Nat.le_sub_one_of_lt hi)
      rw [hvi, ← List.getLast_eq_getElem] at hle_last
      exact hle_last
    have htele : ∀ (l : List ℝ), 2 ≤ l.length → l.IsChain (fun x y ↦ y - x < δ) →
        ∀ {x y : ℝ}, l.head? = some x → l.getLast? = some y →
          y - x < ((l.length - 1 : ℕ) : ℝ) * δ := by
      intro l
      induction l with
      | nil => intro hlen; simp at hlen
      | cons a t ih =>
        intro hlen hch x y hx hy
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        cases t with
        | nil => simp at hlen
        | cons b t' =>
          rw [List.isChain_cons_cons] at hch
          cases t' with
          | nil =>
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hy
            subst hy
            simpa using hch.1
          | cons c t'' =>
            simp only [List.getLast?_cons_cons] at hy
            have htail := ih (by simp) hch.2 rfl hy
            simp only [List.length_cons, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
              at htail ⊢
            linarith [hch.1]
    have hlast'_eq : L'.getLast? = some (L.getLast hL_ne) := by
      simp [L', List.getLast?_cons_of_ne_nil hL_ne, List.getLast?_eq_some_getLast hL_ne]
    have hL'_len : 2 ≤ L'.length := by
      have : 1 ≤ L.length := List.length_pos_of_ne_nil hL_ne
      simp only [L', List.length_cons]
      omega
    have hdiff := htele L' hL'_len hchain rfl hlast'_eq
    have hlen' : ((L'.length - 1 : ℕ) : ℝ) ≤ (A.card : ℝ) := by
      simp only [L', List.length_cons, Nat.add_sub_cancel]
      exact_mod_cast hL_len
    have h1 : (A.card : ℝ) * δ ≤ ε / 3 := by
      have : (A.card : ℝ) * ε ≤ 2 := by linarith
      dsimp [δ]
      nlinarith
    have h2 : ((L'.length - 1 : ℕ) : ℝ) * δ ≤ (A.card : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hlen' hδ_pos.le
    linarith
  rw [List.isChain_iff_getElem] at hex_gap
  push Not at hex_gap
  obtain ⟨i, hi, hab_diff⟩ := hex_gap
  let a := L'[i]
  let b := L'[i + 1]
  have hab_lt : a < b := by linarith
  have ha_ge : ε / 2 ≤ a := by
    have h0 : L'[0] ≤ L'[i] := hpwise (by omega) (by omega) (Nat.zero_le i)
    simpa [L'] using h0
  have hb_mem_L : b ∈ L := by
    have hb_mem_L' : b ∈ L' := List.getElem_mem (by omega)
    rcases List.mem_cons.mp hb_mem_L' with hbe | hbL
    · linarith
    · exact hbL
  obtain ⟨v_high, _, hv_high⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hb_mem_L)
  obtain ⟨v_out, hv_out⟩ := Infinite.exists_notMem_finset S
  have hv_out_le : η v_out ≤ a := by linarith [hsupp v_out hv_out]
  have hv_high_ge : b ≤ η v_high := by linarith
  have hsplit : ∀ z : V, η z ≤ a ∨ b ≤ η z := by
    intro z
    by_cases hzA : z ∈ A
    · have hzL : η z ∈ L := (Finset.mem_sort _).mpr (Finset.mem_image_of_mem η hzA)
      have hzL' : η z ∈ L' := List.mem_cons_of_mem (ε / 2) hzL
      obtain ⟨j, hj, hzj⟩ := List.getElem_of_mem hzL'
      by_cases hji : j ≤ i
      · left; rw [← hzj]; exact hpwise hj (by omega) hji
      · right; rw [← hzj]; exact hpwise (by omega) hj (by omega)
    · left
      by_cases hzS : z ∈ S
      · have hzlt : η z < ε / 2 := by
          by_contra hge
          exact hzA (Finset.mem_filter.mpr ⟨hzS, not_lt.mp hge⟩)
        linarith
      · linarith [hsupp z hzS]
  have hwalk : ∀ {x y : V} (p : G.Walk x y), η x ≤ a → b ≤ η y →
      ∃ u w : V, G.Adj u w ∧ η u ≤ a ∧ b ≤ η w := by
    intro x y p
    induction p with
    | nil => intro hx hy; exact False.elim (by linarith)
    | @cons u v z huv q ih =>
      intro hx hy
      rcases hsplit v with hv_low | hv_high'
      · exact ih hv_low hy
      · exact ⟨u, v, huv, hx, hv_high'⟩
  obtain ⟨p⟩ := hconn v_out v_high
  obtain ⟨u, w, hadj, hu_le, hw_ge⟩ := hwalk p hv_out_le hv_high_ge
  exact ⟨a, b, u, w, hadj, hab_diff, hu_le, hw_ge, hsplit⟩

private def SameThresholdSide {V : Type*} (a b : ℝ) (η₀ : V → ℝ) (e : Sym2 V) : Prop :=
  (∀ z ∈ e, η₀ z ≤ a) ∨ (∀ z ∈ e, b ≤ η₀ z)

private theorem edgeUpdate_preserves_threshold_sides {V : Type*} {a b α : ℝ} {η₀ η : V → ℝ}
    {e : Sym2 V} (hab : a < b) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hsame : SameThresholdSide a b η₀ e)
    (hlow : ∀ z : V, η₀ z ≤ a → η z ≤ a) (hhigh : ∀ z : V, b ≤ η₀ z → b ≤ η z) :
    (∀ z : V, η₀ z ≤ a → edgeUpdate e α η z ≤ a) ∧
      (∀ z : V, b ≤ η₀ z → b ≤ edgeUpdate e α η z) := by
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hxy : x = y
    · subst hxy
      simp only [edgeUpdate_diag]
      exact ⟨hlow, hhigh⟩
    · have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
      rcases hsame with hL | hH
      · have hx : η x ≤ a := hlow x (hL x (Sym2.mem_mk_left x y))
        have hy : η y ≤ a := hlow y (hL y (Sym2.mem_mk_right x y))
        refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · by_cases hzx : z = x
          · subst hzx; rw [edgeUpdate_sym2_left hxy]; nlinarith
          · by_cases hzy : z = y
            · subst hzy; rw [edgeUpdate_sym2_right hxy]; nlinarith
            · have hze : z ∉ s(x, y) := by
                rw [Sym2.mem_iff]; push Not; exact ⟨hzx, hzy⟩
              rw [edgeUpdate_of_notMem hze]; exact hlow z hz
        · have hzx : z ≠ x := by rintro rfl; linarith [hab, hz, hL z (Sym2.mem_mk_left z y)]
          have hzy : z ≠ y := by rintro rfl; linarith [hab, hz, hL z (Sym2.mem_mk_right x z)]
          have hze : z ∉ s(x, y) := by
            rw [Sym2.mem_iff]; push Not; exact ⟨hzx, hzy⟩
          rw [edgeUpdate_of_notMem hze]; exact hhigh z hz
      · have hx : b ≤ η x := hhigh x (hH x (Sym2.mem_mk_left x y))
        have hy : b ≤ η y := hhigh y (hH y (Sym2.mem_mk_right x y))
        refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · have hzx : z ≠ x := by rintro rfl; linarith [hab, hz, hH z (Sym2.mem_mk_left z y)]
          have hzy : z ≠ y := by rintro rfl; linarith [hab, hz, hH z (Sym2.mem_mk_right x z)]
          have hze : z ∉ s(x, y) := by
            rw [Sym2.mem_iff]; push Not; exact ⟨hzx, hzy⟩
          rw [edgeUpdate_of_notMem hze]; exact hlow z hz
        · by_cases hzx : z = x
          · subst hzx; rw [edgeUpdate_sym2_left hxy]; nlinarith
          · by_cases hzy : z = y
            · subst hzy; rw [edgeUpdate_sym2_right hxy]; nlinarith
            · have hze : z ∉ s(x, y) := by
                rw [Sym2.mem_iff]; push Not; exact ⟨hzx, hzy⟩
              rw [edgeUpdate_of_notMem hze]; exact hhigh z hz

private theorem sum_sq_applyUpdates_drop_of_crossing {V : Type*} {S : Finset V}
    {a b μ₀ : ℝ} (hμ₀_pos : 0 < μ₀) (hμ₀_half : μ₀ ≤ 1 / 2)
    {η₀ : V → ℝ} (hab : a < b) (hsplit : ∀ z : V, η₀ z ≤ a ∨ b ≤ η₀ z)
    {φ : List (Sym2 V × ℝ)}
    (hφ : ∀ p ∈ φ, p.2 ∈ Set.Icc μ₀ (1 - μ₀) ∧ ∀ z ∈ p.1, z ∈ S)
    (hcross : ∃ p ∈ φ, ¬ SameThresholdSide a b η₀ p.1) :
    ∀ {η : V → ℝ}, (∀ z : V, η₀ z ≤ a → η z ≤ a) → (∀ z : V, b ≤ η₀ z → b ≤ η z) →
      ∑ v ∈ S, applyUpdates φ η v ^ 2 ≤ ∑ v ∈ S, η v ^ 2 - μ₀ * (1 - μ₀) * (b - a) ^ 2 := by
  have hsub_one : ∀ {α : ℝ}, α ∈ Set.Icc μ₀ (1 - μ₀) → α ∈ Set.Icc (0 : ℝ) 1 := fun hα ↦
    ⟨le_trans hμ₀_pos.le hα.1, le_trans hα.2 (by linarith)⟩
  induction φ with
  | nil =>
    intro η _ _
    rcases hcross with ⟨p, hp, _⟩
    simp at hp
  | cons p φ ih =>
    intro η hlow hhigh
    obtain ⟨hp_w, hp_mem⟩ := hφ p List.mem_cons_self
    have hφ_tail : ∀ q ∈ φ, q.2 ∈ Set.Icc μ₀ (1 - μ₀) ∧ ∀ z ∈ q.1, z ∈ S := fun q hq ↦
      hφ q (List.mem_cons_of_mem p hq)
    by_cases hsame : SameThresholdSide a b η₀ p.1
    · have hcross_tail : ∃ q ∈ φ, ¬ SameThresholdSide a b η₀ q.1 := by
        rcases hcross with ⟨q, hq, hq_nc⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact False.elim (hq_nc hsame)
        · exact ⟨q, hq', hq_nc⟩
      obtain ⟨hlow', hhigh'⟩ := edgeUpdate_preserves_threshold_sides
        hab (hsub_one hp_w).1 (hsub_one hp_w).2 hsame hlow hhigh
      have hstep : ∑ v ∈ S, edgeUpdate p.1 p.2 η v ^ 2 ≤ ∑ v ∈ S, η v ^ 2 :=
        sum_sq_applyUpdates_le (φ := [p])
          (fun q hq ↦ by
            rw [List.mem_singleton] at hq
            subst hq
            exact ⟨hsub_one hp_w, hp_mem⟩) η
      rw [applyUpdates_cons]
      linarith [ih hφ_tail hcross_tail hlow' hhigh']
    · have htail_le : ∑ v ∈ S, applyUpdates φ (edgeUpdate p.1 p.2 η) v ^ 2 ≤
          ∑ v ∈ S, edgeUpdate p.1 p.2 η v ^ 2 :=
        sum_sq_applyUpdates_le (fun q hq ↦ ⟨hsub_one (hφ_tail q hq).1, (hφ_tail q hq).2⟩) _
      rcases p with ⟨e, α⟩
      induction e using Sym2.ind with
      | _ x y =>
        dsimp [SameThresholdSide] at hsame
        push Not at hsame
        obtain ⟨⟨z₁, hz₁_mem, hz₁_gt⟩, ⟨z₂, hz₂_mem, hz₂_lt⟩⟩ := hsame
        rw [Sym2.mem_iff] at hz₁_mem hz₂_mem
        have hz₁_high : b ≤ η₀ z₁ := (hsplit z₁).resolve_left (not_le.mpr hz₁_gt)
        have hz₂_low : η₀ z₂ ≤ a := (hsplit z₂).resolve_right (not_le.mpr hz₂_lt)
        have hxy : x ≠ y := by
          rintro rfl
          rcases hz₁_mem with rfl | rfl <;> rcases hz₂_mem with rfl | rfl <;> linarith
        have hsq_xy : (b - a) ^ 2 ≤ (η x - η y) ^ 2 := by
          rcases hz₁_mem with h1 | h1 <;> rcases hz₂_mem with h2 | h2
          · exfalso; rw [h1] at hz₁_high; rw [h2] at hz₂_low; linarith
          · have hx_ge : b ≤ η x := hhigh x (h1 ▸ hz₁_high)
            have hy_le : η y ≤ a := hlow y (h2 ▸ hz₂_low)
            have hdiff : b - a ≤ η x - η y := by linarith
            nlinarith [sub_pos.mpr hab]
          · have hx_le : η x ≤ a := hlow x (h2 ▸ hz₂_low)
            have hy_ge : b ≤ η y := hhigh y (h1 ▸ hz₁_high)
            have hdiff : b - a ≤ η y - η x := by linarith
            nlinarith [sub_pos.mpr hab]
          · exfalso; rw [h1] at hz₁_high; rw [h2] at hz₂_low; linarith
        have hxS : x ∈ S := hp_mem x (Sym2.mem_mk_left x y)
        have hyS : y ∈ S := hp_mem y (Sym2.mem_mk_right x y)
        have hdrop := sum_sq_sub_edgeUpdate hxS hyS hxy α η
        have hcoeff : μ₀ * (1 - μ₀) ≤ 2 * α * (1 - α) := by
          have h1 : 0 ≤ μ₀ * (1 - μ₀) := mul_nonneg hμ₀_pos.le (by linarith)
          have h2 : μ₀ * (1 - μ₀) ≤ α * (1 - α) := by nlinarith [hp_w.1, hp_w.2]
          linarith
        have hba_sq_nn : 0 ≤ (b - a) ^ 2 := sq_nonneg _
        have hpos : 0 ≤ 2 * α * (1 - α) := by
          have hα0 : 0 ≤ α := le_trans hμ₀_pos.le hp_w.1
          have h1α0 : 0 ≤ 1 - α := by linarith [hp_w.2, hμ₀_pos]
          positivity
        have hprod : μ₀ * (1 - μ₀) * (b - a) ^ 2 ≤ 2 * α * (1 - α) * (η x - η y) ^ 2 :=
          mul_le_mul hcoeff hsq_xy hba_sq_nn hpos
        rw [applyUpdates_cons]
        linarith

private theorem isSimpleDisjointOn_Ioc_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (F : Finset G.edgeSet) :
    IsSimpleDisjointOn F M (Set.Ioc t T) := by
  let Δ := T - t
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr htT
  let K := sliceCount d r Δ
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast sliceCount_pos d r Δ
  have hd_pos : (0 : ℝ) < 2 * (d + 1 : ℝ) := by positivity
  have hstep : 0 ≤ Δ / (K : ℝ) := div_nonneg hΔ hK_pos.le
  let ak (k : ℕ) : ℝ := t + (k : ℝ) * (Δ / (K : ℝ))
  let bk (k : ℕ) : ℝ := t + ((k : ℝ) + 1) * (Δ / (K : ℝ))
  have hcov : Set.Ioc t T ⊆ ⋃ k ∈ Finset.range K, Set.Ioc (ak k) (bk k) := by
    intro s hs
    have hs0 : s - t ∈ Set.Ioc 0 Δ := ⟨sub_pos.mpr hs.1, sub_le_sub_right hs.2 t⟩
    obtain ⟨k, hk, hsk⟩ := Set.mem_iUnion₂.mp
      (subset_iUnion_sliceIoc (T := Δ) (one_le_sliceCount d r Δ) hs0)
    refine Set.mem_iUnion₂.mpr ⟨k, hk, ?_⟩
    simp only [Set.mem_Ioc] at hsk ⊢
    dsimp [ak, bk]
    exact ⟨by linarith [hsk.1], by linarith [hsk.2]⟩
  have hslice : ∀ k ∈ Finset.range K, IsSimpleDisjointOn F M (Set.Ioc (ak k) (bk k)) := by
    intro k _
    have hak : 0 ≤ ak k := add_nonneg ht (mul_nonneg (Nat.cast_nonneg k) hstep)
    have hdiff : bk k - ak k = Δ / (K : ℝ) := by dsimp [ak, bk]; ring
    have hsub : r * (bk k - ak k) < 1 / (2 * (d + 1 : ℝ)) := by
      have hceil_lt : 2 * (d + 1 : ℝ) * r * Δ < (K : ℝ) := by
        have h1 : 2 * (d + 1 : ℝ) * r * Δ ≤ (Nat.ceil (2 * (d + 1 : ℝ) * r * Δ) : ℝ) :=
          Nat.le_ceil _
        dsimp [K]
        rw [sliceCount_def, Nat.cast_add, Nat.cast_one]
        linarith
      rw [hdiff]
      have hrew : r * (Δ / (K : ℝ)) = (r * Δ) / (K : ℝ) := by ring
      rw [hrew, div_lt_div_iff₀ hK_pos hd_pos]
      nlinarith
    exact ((isPathwiseGood_iff.mp h).2 (ak k) (bk k) hak (by dsimp [ak, bk]; nlinarith) hsub).2 F
  have hk0 : 0 ∈ Finset.range K := Finset.mem_range.mpr (sliceCount_pos d r Δ)
  refine ⟨fun e he ↦ (hslice 0 hk0).1 e he, fun e he ↦ ?_, fun e he u hu ↦ ?_,
    fun e₁ he₁ e₂ he₂ hne u hu ↦ ?_⟩
  · calc M e (Set.Ioc t T)
        ≤ M e (⋃ k ∈ Finset.range K, Set.Ioc (ak k) (bk k)) := measure_mono hcov
      _ ≤ ∑ k ∈ Finset.range K, M e (Set.Ioc (ak k) (bk k)) := measure_biUnion_finset_le _ _
      _ < ∞ := ENNReal.sum_lt_top.mpr fun k hk ↦ (hslice k hk).2.1 e he
  · obtain ⟨k, hk, huk⟩ := Set.mem_iUnion₂.mp (hcov hu)
    exact (hslice k hk).2.2.1 e he u huk
  · obtain ⟨k, hk, huk⟩ := Set.mem_iUnion₂.mp (hcov hu)
    exact (hslice k hk).2.2.2 e₁ he₁ e₂ he₂ hne u huk

private theorem exists_event_time_in_Ioc_of_unbounded {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M)
    (hunb : ∀ (e : G.edgeSet) (q : ℚ), 0 ≤ q → 0 < M e (Set.Ioi (q : ℝ)))
    (e₀ : G.edgeSet) {t : ℝ} (ht : 0 ≤ t) :
    ∃ T > t, ∃ s₀ ∈ Set.Ioc t T, 1 ≤ M e₀ {s₀} := by
  let q : ℕ := ⌈t⌉₊
  have hq_ge : t ≤ (q : ℝ) := Nat.le_ceil t
  have hunb_q : 0 < M e₀ (Set.Ioi (q : ℝ)) := by
    simpa using hunb e₀ q (Nat.cast_nonneg q)
  have hcov_Ioi : Set.Ioi (q : ℝ) = ⋃ n : ℕ, Set.Ioc (q : ℝ) ((q : ℝ) + (n : ℝ) + 1) := by
    ext s
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    refine ⟨fun hs ↦ ?_, fun ⟨n, hn, _⟩ ↦ hn⟩
    obtain ⟨n, hn⟩ := exists_nat_gt s
    refine ⟨n, hs, ?_⟩
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  rw [hcov_Ioi] at hunb_q
  have hex_n : ∃ n : ℕ, 0 < M e₀ (Set.Ioc (q : ℝ) ((q : ℝ) + (n : ℝ) + 1)) := by
    by_contra hno
    push Not at hno
    have hzero_all : ∀ n : ℕ, M e₀ (Set.Ioc (q : ℝ) ((q : ℝ) + (n : ℝ) + 1)) = 0 := fun n ↦
      le_antisymm (hno n) bot_le
    have hzero_union : M e₀ (⋃ n : ℕ, Set.Ioc (q : ℝ) ((q : ℝ) + (n : ℝ) + 1)) = 0 :=
      measure_iUnion_null hzero_all
    rw [hzero_union] at hunb_q
    exact lt_irrefl 0 hunb_q
  obtain ⟨n, hn_pos⟩ := hex_n
  let T : ℝ := (q : ℝ) + (n : ℝ) + 1
  have hT_gt : t < T := by
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp [T]; linarith
  have hpos_tT : 0 < M e₀ (Set.Ioc t T) :=
    lt_of_lt_of_le hn_pos (measure_mono (Set.Ioc_subset_Ioc_left hq_ge))
  have hclean_tT : IsSimpleDisjointOn {e₀} M (Set.Ioc t T) :=
    isSimpleDisjointOn_Ioc_of_isPathwiseGood h ht hT_gt.le {e₀}
  obtain ⟨T_ev, hT_sub, hT_eq⟩ :=
    hclean_tT.exists_finset_eq_sum_dirac (Finset.mem_singleton_self e₀)
  have hT_ne : T_ev.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hT_eq
    have h0 : M e₀ (Set.Ioc t T) = 0 := by
      rw [← Set.inter_self (Set.Ioc t T), ← Measure.restrict_apply measurableSet_Ioc, hT_eq]
      simp
    rw [h0] at hpos_tT
    exact lt_irrefl 0 hpos_tT
  obtain ⟨s₀, hs₀_T⟩ := hT_ne
  have hs₀_tT : s₀ ∈ Set.Ioc t T := hT_sub hs₀_T
  have hsum_dirac : ∀ (U : Finset ℝ),
      (∑ s ∈ U, Measure.dirac s) {s₀} = ∑ s ∈ U, (Measure.dirac s) {s₀} := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
  have hs₀_mass : 1 ≤ M e₀ {s₀} := by
    have h1 : (M e₀).restrict (Set.Ioc t T) {s₀} = 1 := by
      rw [hT_eq, hsum_dirac, Finset.sum_eq_single s₀]
      · simp
      · intro s _ hs_ne; simp [hs_ne.symm]
      · intro hnot; exact False.elim (hnot hs₀_T)
    calc (1 : ℝ≥0∞) = (M e₀).restrict (Set.Ioc t T) {s₀} := h1.symm
      _ ≤ M e₀ {s₀} := Measure.restrict_le_self _
  exact ⟨T, hT_gt, s₀, hs₀_tT, hs₀_mass⟩

/-- Uniform quadratic sender energy drop: if `maxSenderKernel` remains bounded below by `ε > 0`
at all times `s ≥ 0` on an infinite connected bounded-degree graph with unbounded edge arrivals
and weights in `[μ₀, 1 - μ₀]`, then after any time `t ≥ 0` there exists `T > t` where
`senderEnergy` drops by at least `μ₀ * (1 - μ₀) * (ε ^ 2 / 6) ^ 2`. -/
theorem exists_senderEnergy_drop_of_gap {V : Type*} [Infinite V] {G : SimpleGraph V}
    (hconn : G.Connected) {d : ℕ} (hG : G.HasBoundedDegree d) {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} {μ₀ : ℝ} (hμ₀_pos : 0 < μ₀) (hμ₀_half : μ₀ ≤ 1 / 2)
    (hμ : ∀ e s, μ e s ∈ Set.Icc μ₀ (1 - μ₀))
    (hunb : ∀ (e : G.edgeSet) (q : ℚ), 0 ≤ q → 0 < M e (Set.Ioi (q : ℝ)))
    {u : V} {ε : ℝ} (hε : 0 < ε) (hgap : ∀ s ≥ 0, ε ≤ maxSenderKernel G d r μ M s u)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ T > t, senderEnergy G d r μ M T u ≤
      senderEnergy G d r μ M t u - μ₀ * (1 - μ₀) * (ε ^ 2 / 6) ^ 2 := by
  classical
  have hμ_unit : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1 := fun e s ↦
    ⟨le_trans hμ₀_pos.le (hμ e s).1, le_trans (hμ e s).2 (by linarith)⟩
  let η₁ : V → ℝ := fun v ↦ sadKernel G d r μ M t u v
  let B₁ := (finite_support_sadKernel_right_of_isPathwiseGood h hr μ t u).toFinset
  have hsupp₁ : ∀ v ∉ B₁, η₁ v = 0 := by
    intro v hv
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hv
    exact le_antisymm hv (sadKernel_nonneg_of_Icc_one h hr hμ_unit t u v)
  have hsum₁ : ∑ v ∈ B₁, η₁ v = 1 := by
    have hts : ∑' v : V, η₁ v = ∑ v ∈ B₁, η₁ v := tsum_eq_sum (s := B₁) hsupp₁
    rw [← hts]
    exact tsum_sadKernel_right_eq_one_of_isPathwiseGood h hr μ t u
  have hhalf_lt : ε / 2 < maxSenderKernel G d r μ M t u := lt_of_lt_of_le (by linarith) (hgap t ht)
  obtain ⟨_, ⟨v₁, rfl⟩, hv₁⟩ := exists_lt_of_lt_csSup (@Set.range_nonempty _ _ ⟨u⟩ _) hhalf_lt
  have hv₁_B₁ : v₁ ∈ B₁ := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    linarith
  have hB₁_ne : B₁.Nonempty := ⟨v₁, hv₁_B₁⟩
  obtain ⟨v₀, hv₀_B₁, hv₀_max⟩ := Finset.exists_max_image B₁ η₁ hB₁_ne
  have hv₀_ge : ε ≤ η₁ v₀ := by
    refine (hgap t ht).trans (csSup_le (@Set.range_nonempty _ _ ⟨u⟩ _) ?_)
    rintro _ ⟨w, rfl⟩
    by_cases hw : w ∈ B₁
    · exact hv₀_max w hw
    · exact (le_of_eq (hsupp₁ w hw)).trans (sadKernel_nonneg_of_Icc_one h hr hμ_unit t u v₀)
  obtain ⟨a, b, x₀, y₀, hadj₀, hba_ge, hx₀_le, hy₀_ge, hsplit⟩ :=
    exists_threshold_gap_of_infinite G hconn η₁ (sadKernel_nonneg_of_Icc_one h hr hμ_unit t u)
      hsupp₁ hsum₁ hε hv₀_ge
  have hab : a < b := by
    have : 0 < ε ^ 2 / 6 := by positivity
    linarith
  let e₀ : G.edgeSet := ⟨s(x₀, y₀), hadj₀⟩
  obtain ⟨T, hT_gt, s₀, hs₀_tT, hs₀_mass⟩ :=
    exists_event_time_in_Ioc_of_unbounded h hunb e₀ ht
  let B₂ := (finite_support_sadKernel_right_of_isPathwiseGood h hr μ T u).toFinset
  have hsupp₂ : ∀ v ∉ B₂, sadKernel G d r μ M T u v = 0 := by
    intro v hv
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hv
    exact le_antisymm hv (sadKernel_nonneg_of_Icc_one h hr hμ_unit T u v)
  let B₀ := B₁ ∪ B₂ ∪ {x₀, y₀}
  obtain ⟨S, hB₀_S, hagree⟩ :=
    avgProcess_eq_applyUpdates_interval_of_isPathwiseGood h hr ht hT_gt.le B₀
  let F := incidentEdgeFinset G hG.finite_neighborSet S
  let S' := S ∪ S.biUnion fun x ↦ (hG.finite_neighborSet x).toFinset
  let φ := chronologicalEdges F M t T (fun e s ↦ μ e.val s)
  let η₂ : V → ℝ := fun v ↦ sadKernel G d r μ M T u v
  have hS_S' : S ⊆ S' := Finset.subset_union_left
  have hB₀_S' : B₀ ⊆ S' := hB₀_S.trans hS_S'
  have hB₁_S' : B₁ ⊆ S' := Finset.subset_union_left.trans (Finset.subset_union_left.trans hB₀_S')
  have hB₂_S' : B₂ ⊆ S' := Finset.subset_union_right.trans (Finset.subset_union_left.trans hB₀_S')
  have he₀_F : e₀ ∈ F := by
    refine mem_incidentEdgeFinset.mpr ⟨x₀, hB₀_S ?_, Sym2.mem_mk_left x₀ y₀⟩
    exact Finset.mem_union_right _ (Finset.mem_insert_self x₀ _)
  have hF_eq : incidentEdgeFinset G (isPathwiseGood_iff.mp h).1 S = F := by
    ext e; simp only [F, mem_incidentEdgeFinset]
  have hφ_props : ∀ p ∈ φ, p.2 ∈ Set.Icc μ₀ (1 - μ₀) ∧ ∀ z ∈ p.1, z ∈ S' := by
    intro p hp
    obtain ⟨e, heF, s, _, rfl, _⟩ := mem_chronologicalEdges_imp hp
    refine ⟨hμ e.val s, fun z hz ↦ ?_⟩
    rw [mem_incidentEdgeFinset] at heF
    obtain ⟨w, hwS, hwe⟩ := heF
    by_cases hzw : z = w
    · subst hzw; exact hS_S' hwS
    · rcases e with ⟨e_val, he_adj⟩
      induction e_val using Sym2.ind with
      | _ a₁ a₂ =>
        rw [Sym2.mem_iff] at hwe hz
        have hadj_zw : G.Adj w z := by
          rcases hwe with rfl | rfl <;> rcases hz with rfl | rfl
          · exact False.elim (hzw rfl)
          · exact he_adj
          · exact he_adj.symm
          · exact False.elim (hzw rfl)
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hwS, ?_⟩)
        exact (hG.finite_neighborSet w).mem_toFinset.mpr hadj_zw
  have hagree_all : ∀ v ∈ S', η₂ v = applyUpdates φ η₁ v := by
    have hnonneg_app : ∀ v, 0 ≤ applyUpdates φ η₁ v :=
      applyUpdates_nonneg (fun p hp ↦ ⟨le_trans hμ₀_pos.le (hφ_props p hp).1.1,
        le_trans (hφ_props p hp).1.2 (by linarith)⟩)
        (sadKernel_nonneg_of_Icc_one h hr hμ_unit t u)
    have hsum_app : ∑ v ∈ S', applyUpdates φ η₁ v = 1 := by
      have hts : ∑' v : V, sadKernel G d r μ M t u v = ∑ v ∈ S', sadKernel G d r μ M t u v :=
        tsum_eq_sum (s := S') fun v hv ↦ hsupp₁ v fun hv1 ↦ hv (hB₁_S' hv1)
      rw [sum_applyUpdates_eq (fun p hp z hz ↦ (hφ_props p hp).2 z hz), ← hts]
      exact tsum_sadKernel_right_eq_one_of_isPathwiseGood h hr μ t u
    have hsum_B₀ : ∑ v ∈ B₀, applyUpdates φ η₁ v = 1 := by
      have hcongr : ∑ v ∈ B₀, applyUpdates φ η₁ v = ∑ v ∈ B₀, η₂ v := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have h1 := hagree v hv (fun e s ↦ μ e s) (diracProfile u)
        rw [hF_eq] at h1
        exact h1.symm
      have hts : ∑' v : V, sadKernel G d r μ M T u v = ∑ v ∈ B₀, sadKernel G d r μ M T u v :=
        tsum_eq_sum (s := B₀) fun v hv ↦ hsupp₂ v fun hv2 ↦
          hv (Finset.mem_union_left _ (Finset.mem_union_right _ hv2))
      rw [hcongr, ← hts]
      exact tsum_sadKernel_right_eq_one_of_isPathwiseGood h hr μ T u
    have hrest_zero : ∑ v ∈ S' \ B₀, applyUpdates φ η₁ v = 0 := by
      have hpart := Finset.sum_sdiff (f := fun v ↦ applyUpdates φ η₁ v) hB₀_S'
      linarith
    have hvanish_sdiff : ∀ v ∈ S' \ B₀, applyUpdates φ η₁ v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hnonneg_app v).mp hrest_zero
    intro v hv
    by_cases hvB : v ∈ B₀
    · have h1 := hagree v hvB (fun e s ↦ μ e s) (diracProfile u)
      rwa [hF_eq] at h1
    · rw [hvanish_sdiff v (Finset.mem_sdiff.mpr ⟨hv, hvB⟩)]
      exact hsupp₂ v fun hv2 ↦ hvB (Finset.mem_union_left _ (Finset.mem_union_right _ hv2))
  let Δ := T - t
  have hΔ_pos : 0 < Δ := sub_pos.mpr hT_gt
  let M' : G.edgeSet → Measure ℝ := fun e ↦ (M e).map (fun s ↦ s - t)
  have h' : IsPathwiseGood G d r M' := h.shift ht
  have hclean_M' : IsSimpleDisjointOn F M' (Set.Ioc 0 Δ) :=
    isSimpleDisjointOn_Ioc_of_isPathwiseGood h' le_rfl hΔ_pos.le F
  have hfin_F : ∀ e ∈ F, M e (Set.Ioc t T) < ∞ :=
    (isSimpleDisjointOn_Ioc_of_isPathwiseGood h ht hT_gt.le F).2.1
  have hm_sub : Measurable (fun s : ℝ ↦ s - t) := measurable_id.sub measurable_const
  have hM'_single : ∀ (e : G.edgeSet) (u : ℝ), M' e {u} = M e {u + t} := by
    intro e u
    dsimp [M']
    rw [Measure.map_apply hm_sub (measurableSet_singleton u)]
    congr 1
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact sub_eq_iff_eq_add
  obtain ⟨L', hL'_map, _, _, hL'_mem, _, _⟩ :=
    exists_strict_sorted_events_of_isSimpleDisjointOn hclean_M' (fun e s ↦ μ e.val (s + t))
  have hs₀_sub_mem : (s₀ - t, e₀) ∈ L' := by
    rw [hL'_mem]
    refine ⟨he₀_F, ⟨sub_pos.mpr hs₀_tT.1, ?_⟩, ?_⟩
    · dsimp [Δ]
      exact sub_le_sub_right hs₀_tT.2 t
    · rw [hM'_single e₀ (s₀ - t), sub_add_cancel]
      exact hs₀_mass
  have hshift_eq : chronologicalEdges F M' 0 Δ (fun e s ↦ μ e.val (s + t)) =
      chronologicalEdges F M t T (fun e s ↦ μ e.val s) := by
    have hT_eq : t + Δ = T := add_sub_cancel t T
    rw [← hT_eq]
    have hfin_tΔ : ∀ e ∈ F, M e (Set.Ioc t (t + Δ)) < ∞ := by rwa [hT_eq]
    have hcongr_pos :
        chronologicalEdges F M' 0 Δ (fun e s ↦ μ e.val (s + t)) =
          chronologicalEdges F (fun e ↦ (M' e).restrict (Set.Ioi 0)) 0 Δ
            (fun e s ↦ μ e.val (s + t)) := by
      refine chronologicalEdges_congr (fun e _ s hs ↦ ?_) _
      rw [Measure.restrict_apply (measurableSet_singleton s), Set.singleton_inter_of_mem hs.1]
    rw [hcongr_pos]
    exact chronologicalEdges_shift_Ioc F M (t₁ := t) (t₂ := Δ) hfin_tΔ (fun e s ↦ μ e.val s)
  have hmem_φ : (s(x₀, y₀), μ s(x₀, y₀) s₀) ∈ φ := by
    dsimp only [φ]
    rw [← hshift_eq, hL'_map, List.mem_map]
    refine ⟨(s₀ - t, e₀), hs₀_sub_mem, ?_⟩
    simp [e₀, sub_add_cancel]
  refine ⟨T, hT_gt, ?_⟩
  have hcross : ∃ p ∈ φ, ¬ SameThresholdSide a b η₁ p.1 := by
    refine ⟨(s(x₀, y₀), μ s(x₀, y₀) s₀), hmem_φ, ?_⟩
    dsimp [SameThresholdSide]
    push Not
    exact ⟨⟨y₀, Sym2.mem_mk_right x₀ y₀, by linarith⟩,
      ⟨x₀, Sym2.mem_mk_left x₀ y₀, by linarith⟩⟩
  have hdrop_S' := sum_sq_applyUpdates_drop_of_crossing hμ₀_pos hμ₀_half hab hsplit hφ_props hcross
    (fun _ h ↦ h) (fun _ h ↦ h)
  have hsq_mono : (ε ^ 2 / 6) ^ 2 ≤ (b - a) ^ 2 := by
    have : 0 < ε ^ 2 / 6 := by positivity
    nlinarith
  have hcoeff_pos : 0 ≤ μ₀ * (1 - μ₀) := mul_nonneg hμ₀_pos.le (by linarith)
  rw [senderEnergy_eq_sum_of_supp T u (fun v hv ↦ hsupp₂ v fun hv2 ↦ hv (hB₂_S' hv2)),
    senderEnergy_eq_sum_of_supp t u (fun v hv ↦ hsupp₁ v fun hv1 ↦ hv (hB₁_S' hv1))]
  calc ∑ v ∈ S', η₂ v ^ 2
      = ∑ v ∈ S', applyUpdates φ η₁ v ^ 2 :=
        Finset.sum_congr rfl fun v hv ↦ by rw [hagree_all v hv]
    _ ≤ ∑ v ∈ S', η₁ v ^ 2 - μ₀ * (1 - μ₀) * (b - a) ^ 2 := hdrop_S'
    _ ≤ ∑ v ∈ S', η₁ v ^ 2 - μ₀ * (1 - μ₀) * (ε ^ 2 / 6) ^ 2 := by nlinarith

/-- Deterministic vanishing of the maximal sender contribution `X_t(u)` (Lemma 3.2): on any
infinite connected bounded-degree graph with pathwise good clocks, unbounded edge arrivals, and
weights in `[μ₀, 1 - μ₀]`, `maxSenderKernel G d r μ M t u → 0` as `t → ∞`. -/
theorem tendsto_maxSenderKernel_zero_of_isPathwiseGood {V : Type*} [Infinite V]
    {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ} (hG : G.HasBoundedDegree d) {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} {μ₀ : ℝ} (hμ₀_pos : 0 < μ₀) (hμ₀_half : μ₀ ≤ 1 / 2)
    (hμ : ∀ e s, μ e s ∈ Set.Icc μ₀ (1 - μ₀))
    (hunb : ∀ (e : G.edgeSet) (q : ℚ), 0 ≤ q → 0 < M e (Set.Ioi (q : ℝ))) (u : V) :
    Filter.Tendsto (fun t : ℝ ↦ maxSenderKernel G d r μ M t u) Filter.atTop (nhds 0) := by
  have hμ_unit : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1 := fun e s ↦
    ⟨le_trans hμ₀_pos.le (hμ e s).1, le_trans (hμ e s).2 (by linarith)⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hgap : ∀ s ≥ 0, ε ≤ maxSenderKernel G d r μ M s u := by
    intro s hs
    obtain ⟨t, hst, ht⟩ := hfreq s
    have hnn : 0 ≤ maxSenderKernel G d r μ M t u :=
      maxSenderKernel_nonneg_of_Icc_one h hr hμ_unit t u
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at ht
    exact ht.trans (maxSenderKernel_anti_of_Icc_one h hr hμ_unit hs hst u)
  let δ : ℝ := μ₀ * (1 - μ₀) * (ε ^ 2 / 6) ^ 2
  have hδ_pos : 0 < δ := by
    have : 0 < 1 - μ₀ := by linarith
    have : 0 < (ε ^ 2 / 6) ^ 2 := by positivity
    positivity
  have hstep : ∀ t : ℝ, 0 ≤ t →
      ∃ T : ℝ, t < T ∧ senderEnergy G d r μ M T u ≤ senderEnergy G d r μ M t u - δ :=
    fun t ht ↦ exists_senderEnergy_drop_of_gap hconn hG h hr hμ₀_pos hμ₀_half hμ hunb hε hgap ht
  choose nextT hnext_lt hnext_drop using hstep
  let tSeq : ℕ → ℝ := Nat.rec 0 fun _ prev ↦
    if hprev : 0 ≤ prev then nextT prev hprev else prev
  have htSeq_nonneg : ∀ k : ℕ, 0 ≤ tSeq k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      dsimp [tSeq]
      rw [dite_eq_left ih]
      exact ih.trans (hnext_lt (tSeq k) ih).le
  have htSeq_drop : ∀ k : ℕ, senderEnergy G d r μ M (tSeq k) u ≤ 1 - (k : ℝ) * δ := by
    intro k
    induction k with
    | zero =>
      simpa [tSeq] using senderEnergy_le_one_of_Icc_one h hr hμ_unit 0 u
    | succ k ih =>
      have hk := htSeq_nonneg k
      have heq : tSeq (k + 1) = nextT (tSeq k) hk := by
        dsimp [tSeq]
        rw [dite_eq_left hk]
      rw [heq]
      have h1 := hnext_drop (tSeq k) hk
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hlt0 : senderEnergy G d r μ M (tSeq k) u < 0 := by
    have hmul : 1 < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk
    linarith [htSeq_drop k]
  exact not_lt_of_ge (senderEnergy_nonneg G d r μ M (tSeq k) u) hlt0

/-- Almost-sure vanishing of the maximal sender contribution `X_t(u)` (Lemma 3.2). -/
theorem tendsto_maxSenderKernel_zero_ae {V Ω : Type*} [MeasurableSpace Ω] [Infinite V]
    {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ} (hG : G.HasBoundedDegree d)
    {r : ℝ} (hr : 0 < r) {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) {μ : Sym2 V → ℝ → ℝ} {μ₀ : ℝ}
    (hμ₀_pos : 0 < μ₀) (hμ₀_half : μ₀ ≤ 1 / 2)
    (hμ : ∀ e s, μ e s ∈ Set.Icc μ₀ (1 - μ₀)) :
    ∀ᵐ ω ∂P, ∀ u : V,
      Filter.Tendsto (fun t : ℝ ↦ maxSenderKernel G d r μ (fun e ↦ N e ω) t u)
        Filter.atTop (nhds 0) := by
  have := SimpleGraph.Connected.countable_of_hasBoundedDegree hconn hG
  rw [ae_all_iff]
  intro u
  filter_upwards [hN.ae_isPathwiseGood hG hr.le,
    hN.ae_forall_edge_unbounded_arrivals hr] with ω hgood hunb
  exact tendsto_maxSenderKernel_zero_of_isPathwiseGood hconn hG hgood hr.le
    hμ₀_pos hμ₀_half hμ hunb u

end MaxSenderAndEnergy

section MaxRecipientAndL2Convergence

/-- Maximal incoming Sharing-a-Drink contribution `sup_{u ∈ V} ξ_t(u, v)` to recipient `v` at
time `t`. -/
def maxRecipientKernel {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (μ : Sym2 V → ℝ → ℝ) (M : G.edgeSet → Measure ℝ) (t : ℝ) (v : V) : ℝ :=
  sSup (Set.range (fun u : V ↦ sadKernel G d r μ M t u v))

/-- Definitional equation for `maxRecipientKernel`. -/
theorem maxRecipientKernel_def {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (μ : Sym2 V → ℝ → ℝ) (M : G.edgeSet → Measure ℝ) (t : ℝ) (v : V) :
    maxRecipientKernel G d r μ M t v = sSup (Set.range (fun u : V ↦ sadKernel G d r μ M t u v)) :=
  rfl

theorem sadKernel_le_maxRecipientKernel_of_Icc_one {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (u v : V) :
    sadKernel G d r μ M t u v ≤ maxRecipientKernel G d r μ M t v := by
  refine le_csSup ⟨1, ?_⟩ (Set.mem_range_self u)
  rintro _ ⟨w, rfl⟩
  exact sadKernel_le_one_of_Icc_one h hr hμ t w v

theorem maxRecipientKernel_nonneg_of_Icc_one {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (v : V) :
    0 ≤ maxRecipientKernel G d r μ M t v :=
  (sadKernel_nonneg_of_Icc_one h hr hμ t v v).trans
    (sadKernel_le_maxRecipientKernel_of_Icc_one h hr hμ t v v)

theorem maxRecipientKernel_le_one_of_Icc_one {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (v : V) :
    maxRecipientKernel G d r μ M t v ≤ 1 := by
  refine csSup_le (@Set.range_nonempty _ _ ⟨v⟩ _) ?_
  rintro _ ⟨u, rfl⟩
  exact sadKernel_le_one_of_Icc_one h hr hμ t u v

/-- Pointwise bound `sadKernel G d r μ M t u v ≤ maxRecipientKernel G d r μ M t v`. -/
theorem sadKernel_le_maxRecipientKernel_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2)) (t : ℝ) (u v : V) :
    sadKernel G d r μ M t u v ≤ maxRecipientKernel G d r μ M t v :=
  sadKernel_le_maxRecipientKernel_of_Icc_one h hr
    (fun e s ↦ ⟨(hμ e s).1, (hμ e s).2.trans (by norm_num)⟩) t u v

/-- Nonnegativity of `maxRecipientKernel` on pathwise good clock configurations. -/
theorem maxRecipientKernel_nonneg_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2)) (t : ℝ) (v : V) :
    0 ≤ maxRecipientKernel G d r μ M t v :=
  maxRecipientKernel_nonneg_of_Icc_one h hr
    (fun e s ↦ ⟨(hμ e s).1, (hμ e s).2.trans (by norm_num)⟩) t v

/-- Upper bound `maxRecipientKernel ≤ 1` on pathwise good clock configurations. -/
theorem maxRecipientKernel_le_one_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2)) (t : ℝ) (v : V) :
    maxRecipientKernel G d r μ M t v ≤ 1 :=
  maxRecipientKernel_le_one_of_Icc_one h hr
    (fun e s ↦ ⟨(hμ e s).1, (hμ e s).2.trans (by norm_num)⟩) t v

/-- Almost-sure vanishing of the tail supremum `max_{u ∈ V} sup_{s ≥ t} ξ_s(u, v)`
(Corollary 3.4). -/
theorem tendsto_sup_maxRecipientKernel_zero_of_isPathwiseGood {V : Type*}
    {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ} (hG : G.HasBoundedDegree d)
    {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} {μ₀ : ℝ} (hμ₀_pos : 0 < μ₀)
    (hμ : ∀ e s, μ e s ∈ Set.Icc μ₀ (1 / 2))
    (hsend : ∀ u : V, Filter.Tendsto (fun t : ℝ ↦ maxSenderKernel G d r μ M t u)
      Filter.atTop (nhds 0)) (v : V) :
    Filter.Tendsto
      (fun t : ℝ ↦ sSup (Set.range fun u : V ↦
        sSup (Set.range fun s : {s : ℝ // t ≤ s} ↦ sadKernel G d r μ M s.1 u v)))
      Filter.atTop (nhds 0) := by
  classical
  have hμ_half : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2) := fun e s ↦
    ⟨le_trans hμ₀_pos.le (hμ e s).1, (hμ e s).2⟩
  have hμ_unit : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1 := fun e s ↦
    ⟨(hμ_half e s).1, (hμ_half e s).2.trans (by norm_num)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℕ := ⌈2 / ε⌉₊
  let B : Finset V := (SimpleGraph.HasBoundedDegree.finite_ball hG hconn v R).toFinset
  have hT_ex : ∀ u : V, ∃ Tu : ℝ, 0 ≤ Tu ∧ maxSenderKernel G d r μ M Tu u ≤ ε / 2 := by
    intro u
    obtain ⟨Tu, hTu⟩ := Metric.tendsto_atTop.mp (hsend u) (ε / 2) (half_pos hε)
    let Tu' := max 0 Tu
    have h1 := hTu Tu' (le_max_right 0 Tu)
    have hnn := maxSenderKernel_nonneg_of_Icc_one h hr hμ_unit Tu' u
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
    exact ⟨Tu', le_max_left 0 Tu, h1.le⟩
  choose Tu hTu_nn hTu_lt using hT_ex
  let T₀ : ℝ := B.fold max 0 Tu
  have hT₀_nn : 0 ≤ T₀ := by
    rw [Finset.le_fold_max]
    exact Or.inl le_rfl
  have hT₀_ge : ∀ u ∈ B, Tu u ≤ T₀ := by
    intro u hu
    rw [Finset.le_fold_max]
    exact Or.inr ⟨u, hu, le_rfl⟩
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := hT₀_nn.trans ht
  let F := sSup (Set.range fun u : V ↦
    sSup (Set.range fun s : {s : ℝ // t ≤ s} ↦ sadKernel G d r μ M s.1 u v))
  have hF_nn : 0 ≤ F := by
    have hbdd1 : BddAbove (Set.range fun s : {s : ℝ // t ≤ s} ↦ sadKernel G d r μ M s.1 v v) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact sadKernel_le_one_of_Icc_one h hr hμ_unit s.1 v v
    have h1 : sadKernel G d r μ M t v v ≤
        sSup (Set.range fun s : {s : ℝ // t ≤ s} ↦ sadKernel G d r μ M s.1 v v) :=
      le_csSup hbdd1 (Set.mem_range_self (⟨t, le_rfl⟩ : {s : ℝ // t ≤ s}))
    have hbdd2 : BddAbove (Set.range fun u : V ↦
        sSup (Set.range fun s : {s : ℝ // t ≤ s} ↦ sadKernel G d r μ M s.1 u v)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨u, rfl⟩
      refine csSup_le (@Set.range_nonempty _ _ ⟨⟨t, le_rfl⟩⟩ _) ?_
      rintro _ ⟨s, rfl⟩
      exact sadKernel_le_one_of_Icc_one h hr hμ_unit s.1 u v
    have h2 : sSup (Set.range fun s : {s : ℝ // t ≤ s} ↦ sadKernel G d r μ M s.1 v v) ≤ F :=
      le_csSup hbdd2 (Set.mem_range_self v)
    exact (sadKernel_nonneg_of_Icc_one h hr hμ_unit t v v).trans (h1.trans h2)
  have hF_le : F ≤ ε / 2 := by
    refine csSup_le (@Set.range_nonempty _ _ ⟨v⟩ _) ?_
    rintro _ ⟨u, rfl⟩
    refine csSup_le (@Set.range_nonempty _ _ ⟨⟨t, le_rfl⟩⟩ _) ?_
    rintro _ ⟨s, rfl⟩
    by_cases hu : u ∈ B
    · calc sadKernel G d r μ M s.1 u v
          ≤ maxSenderKernel G d r μ M s.1 u :=
            sadKernel_le_maxSenderKernel_of_Icc_one h hr hμ_unit s.1 u v
        _ ≤ maxSenderKernel G d r μ M t u :=
            maxSenderKernel_anti_of_Icc_one h hr hμ_unit ht_nn s.2 u
        _ ≤ maxSenderKernel G d r μ M (Tu u) u :=
            maxSenderKernel_anti_of_Icc_one h hr hμ_unit (hTu_nn u) ((hT₀_ge u hu).trans ht) u
        _ ≤ ε / 2 := hTu_lt u
    · have hdist_gt : R < G.dist v u := by
        by_contra hle
        push Not at hle
        exact hu ((SimpleGraph.HasBoundedDegree.finite_ball hG hconn v R).mem_toFinset.mpr hle)
      have hdist_symm : R < G.dist u v := by rwa [SimpleGraph.dist_comm]
      have hR_ge : 2 / ε ≤ (R : ℝ) := Nat.le_ceil (2 / ε)
      have hdist_le : (R : ℝ) ≤ (G.dist u v : ℝ) := by exact_mod_cast hdist_symm.le
      have hden_pos : (0 : ℝ) < (G.dist u v : ℝ) + 1 := by positivity
      have hden_ge : 2 / ε ≤ (G.dist u v : ℝ) + 1 := by linarith
      calc sadKernel G d r μ M s.1 u v
          ≤ 1 / ((G.dist u v : ℝ) + 1) :=
            sadKernel_le_inv_dist_add_one_of_isPathwiseGood h hr hμ_half s.1 u v
        _ ≤ ε / 2 := by
            rw [div_le_div_iff₀ hden_pos two_pos]
            have hmul_ge : 2 ≤ (↑(G.dist u v) + 1) * ε := (div_le_iff₀ hε).mp hden_ge
            linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hF_nn]
  linarith

/-- Almost-sure vanishing of the tail supremum `max_{u ∈ V} sup_{s ≥ t} ξ_s(u, v)`
(Corollary 3.4). -/
theorem tendsto_sup_maxRecipientKernel_zero_ae {V Ω : Type*} [MeasurableSpace Ω] [Infinite V]
    {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ} (hG : G.HasBoundedDegree d)
    {r : ℝ} (hr : 0 < r) {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) {μ : Sym2 V → ℝ → ℝ} {μ₀ : ℝ}
    (hμ₀_pos : 0 < μ₀) (hμ₀_half : μ₀ ≤ 1 / 2)
    (hμ : ∀ e s, μ e s ∈ Set.Icc μ₀ (1 / 2)) :
    ∀ᵐ ω ∂P, ∀ v : V,
      Filter.Tendsto
        (fun t : ℝ ↦ sSup (Set.range fun u : V ↦
          sSup (Set.range fun s : {s : ℝ // t ≤ s} ↦
            sadKernel G d r μ (fun e ↦ N e ω) s.1 u v)))
        Filter.atTop (nhds 0) := by
  have := SimpleGraph.Connected.countable_of_hasBoundedDegree hconn hG
  have hμ_symm : ∀ e s, μ e s ∈ Set.Icc μ₀ (1 - μ₀) := fun e s ↦
    ⟨(hμ e s).1, (hμ e s).2.trans (by linarith)⟩
  filter_upwards [hN.ae_isPathwiseGood hG hr.le,
    tendsto_maxSenderKernel_zero_ae hconn hG hr hN hμ₀_pos hμ₀_half hμ_symm] with ω hgood hsend v
  exact tendsto_sup_maxRecipientKernel_zero_of_isPathwiseGood
    hconn hG hgood hr.le hμ₀_pos hμ hsend v

/-- Almost-sure vanishing of the maximal incoming contribution `Y_t(v) = max_{u ∈ V} ξ_t(u, v)`
to a fixed recipient `v` (Lemma 3.3). -/
theorem tendsto_maxRecipientKernel_zero_ae {V Ω : Type*} [MeasurableSpace Ω] [Infinite V]
    {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ} (hG : G.HasBoundedDegree d)
    {r : ℝ} (hr : 0 < r) {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) {μ : Sym2 V → ℝ → ℝ} {μ₀ : ℝ}
    (hμ₀_pos : 0 < μ₀) (hμ₀_half : μ₀ ≤ 1 / 2)
    (hμ : ∀ e s, μ e s ∈ Set.Icc μ₀ (1 / 2)) :
    ∀ᵐ ω ∂P, ∀ v : V,
      Filter.Tendsto (fun t : ℝ ↦ maxRecipientKernel G d r μ (fun e ↦ N e ω) t v)
        Filter.atTop (nhds 0) := by
  have := SimpleGraph.Connected.countable_of_hasBoundedDegree hconn hG
  have hμ_unit : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) 1 := fun e s ↦
    ⟨le_trans hμ₀_pos.le (hμ e s).1, (hμ e s).2.trans (by norm_num)⟩
  filter_upwards [hN.ae_isPathwiseGood hG hr.le,
    tendsto_sup_maxRecipientKernel_zero_ae hconn hG hr hN hμ₀_pos hμ₀_half hμ] with ω hgood hsup v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsup v)
    (fun t ↦ maxRecipientKernel_nonneg_of_Icc_one hgood hr.le hμ_unit t v)
    (fun t ↦ ?_)
  refine csSup_le (@Set.range_nonempty _ _ ⟨v⟩ _) ?_
  rintro _ ⟨u, rfl⟩
  have hbdd1 : BddAbove (Set.range fun s : {s : ℝ // t ≤ s} ↦
      sadKernel G d r μ (fun e ↦ N e ω) s.1 u v) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact sadKernel_le_one_of_Icc_one hgood hr.le hμ_unit s.1 u v
  have h1 : sadKernel G d r μ (fun e ↦ N e ω) t u v ≤
      sSup (Set.range fun s : {s : ℝ // t ≤ s} ↦ sadKernel G d r μ (fun e ↦ N e ω) s.1 u v) :=
    le_csSup hbdd1 (Set.mem_range_self (⟨t, le_rfl⟩ : {s : ℝ // t ≤ s}))
  have hbdd2 : BddAbove (Set.range fun u' : V ↦
      sSup (Set.range fun s : {s : ℝ // t ≤ s} ↦
        sadKernel G d r μ (fun e ↦ N e ω) s.1 u' v)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨u', rfl⟩
    refine csSup_le (@Set.range_nonempty _ _ ⟨⟨t, le_rfl⟩⟩ _) ?_
    rintro _ ⟨s, rfl⟩
    exact sadKernel_le_one_of_Icc_one hgood hr.le hμ_unit s.1 u' v
  have h2 : sSup (Set.range fun s : {s : ℝ // t ≤ s} ↦ sadKernel G d r μ (fun e ↦ N e ω) s.1 u v) ≤
      sSup (Set.range fun u' : V ↦
        sSup (Set.range fun s : {s : ℝ // t ≤ s} ↦ sadKernel G d r μ (fun e ↦ N e ω) s.1 u' v)) :=
    le_csSup hbdd2 (Set.mem_range_self u)
  exact h1.trans h2

end MaxRecipientAndL2Convergence

end Papers.arxiv_2408_06859
end
