module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.Defs
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_09033.Bisimulation
import Papers.arxiv_2403_09033.EntropyBase
import Papers.arxiv_2403_09033.EntropyEst
import Papers.arxiv_2403_09033.EntropySplitAux
import Papers.arxiv_2403_09033.SupportSize

/-!
# Noise-Level Estimation for Pauli Channels (Lemma 6 and Corollaries 3 & 5)

This module combines the sublinear support-size and Shannon-entropy estimators with the Bell
bisimulation framework (Theorems 1 and 2) to establish Section 3.3 of Trinh and Yu
(`arXiv:2403.09033`):

- **Universal derandomization** (`derandomize_real_estimator`): any randomized real-valued
  estimator on a finite outcome space can be replaced by its conditional median with at most a
  factor-of-2 increase in failure probability.
- **Combined Lemma 6 (`lemma6_estimate_unseen`, `main.tex:605-613`)**: simultaneous
  `O(k / (ε² log k))` estimation of Shannon entropy and support size with failure probability
  `≤ exp (-k ^ α)`, paired with `Ω(k / log k)` lower bounds and public refutations of literal
  small-`ε` `Ω(k / (ε² log k))` optimality.
- **Corollaries 3 & 5 (`main.tex:241-247, 617-627`)**:
  - `corollary3_5_pauli_noise_level_upper`: a single non-adaptive Bell-measurement algorithm using
    `⌈(γ / ε²) * (4^n / n)⌉` Pauli-channel queries returns both `Ĥ(P)` and `Ŝ(P)` with individual
    failure probability `≤ exp (-4 ^ (n * α))` (and joint failure `≤ exp (-4 ^ (n * α'))`).
  - `corollary3_5_pauli_entropy_lower` & `corollary3_5_pauli_supportSize_lower`: matching adaptive
    quantum `Ω(4^n / n)` query lower bounds via Bell bisimulation + derandomization.
  - `disproof_pauliSupportSize_literal_inv_eps_sq` & `disproof_pauliEntropy_literal_inv_eps_sq`:
    public refutations of literal small-`ε` `Ω(4^n / (n ε²))` Pauli query lower bounds.
-/

open scoped BigOperators
open Cslib.Probability Cslib.Probability.PMF

namespace Papers.arxiv_2403_09033

public section

/-! ### Part 1: Universal derandomization, prefix restriction, and domain transport -/

private lemma half_le_log_two_nl : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))
  rw [one_div, Real.log_inv] at h
  linarith

private lemma log_two_le_one_nl : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma toOuterMeasure_eq_sum_indicator {α : Type*} [Fintype α]
    (μ : PMF α) (A : α → Prop) [DecidablePred A] :
    (μ.toOuterMeasure {a | A a}).toReal =
      ∑ a : α, (μ a).toReal * (if A a then (1 : ℝ) else 0) := by
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun a _ => by
    by_cases ha : A a
    · rw [Set.indicator_of_mem ha]; exact PMF.apply_ne_top _ _
    · rw [Set.indicator_of_notMem ha]; exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : A a
  · simp only [ha, ↓reduceIte, mul_one, Set.indicator_of_mem (Set.mem_ofPred.mpr ha)]
  · simp only [ha, ↓reduceIte, mul_zero,
      Set.indicator_of_notMem (show a ∉ {x | A x} from ha), ENNReal.toReal_zero]

/-- **Universal derandomization of real-valued estimators via conditional median**:
Given any randomized kernel `L : β → PMF Ω` and real decoder `decode : Ω → ℝ` on finite types,
there exists a deterministic estimator `E : β → ℝ` whose failure probability under any prior `μ`
is at most twice that of `(μ.bind L, decode)` for every target `θ` and tolerance `ε`. -/
theorem derandomize_real_estimator {β Ω : Type*} [Finite β] [Finite Ω] [Nonempty Ω]
    (L : β → PMF Ω) (decode : Ω → ℝ) :
    ∃ E : β → ℝ, ∀ (μ : PMF β) (θ ε : ℝ),
      (μ.toOuterMeasure {y | ε ≤ |E y - θ|}).toReal ≤
        2 * ((μ.bind L).toOuterMeasure {ω | ε ≤ |decode ω - θ|}).toReal := by
  classical
  have _ : Fintype β := Fintype.ofFinite β
  have _ : Fintype Ω := Fintype.ofFinite Ω
  let S : Finset ℝ := Finset.univ.image decode
  have hS_ne : S.Nonempty := Finset.univ_nonempty.image decode
  let Good : β → Finset ℝ := fun y =>
    S.filter fun t => (1 / 2 : ℝ) ≤ ((L y).toOuterMeasure {ω | decode ω ≤ t}).toReal
  have hGood_ne : ∀ y : β, (Good y).Nonempty := fun y => by
    let tMax : ℝ := S.max' hS_ne
    refine ⟨tMax, Finset.mem_filter.mpr ⟨Finset.max'_mem S hS_ne, ?_⟩⟩
    rw [toOuterMeasure_eq_sum_indicator]
    have hall : ∀ ω : Ω, decode ω ≤ tMax := fun ω =>
      Finset.le_max' S (decode ω) (Finset.mem_image_of_mem decode (Finset.mem_univ ω))
    have hsum : ∑ ω : Ω, ((L y) ω).toReal * (if decode ω ≤ tMax then (1 : ℝ) else 0) = 1 := by
      simp_rw [show ∀ ω, (if decode ω ≤ tMax then (1 : ℝ) else 0) = 1 from
        fun ω => by simp [hall ω], mul_one]
      exact sum_toReal (L y)
    linarith
  let E : β → ℝ := fun y => (Good y).min' (hGood_ne y)
  have hE_le : ∀ y : β, (1 / 2 : ℝ) ≤ ((L y).toOuterMeasure {ω | decode ω ≤ E y}).toReal :=
    fun y => (Finset.mem_filter.mp (Finset.min'_mem (Good y) (hGood_ne y))).2
  have hE_ge : ∀ y : β, (1 / 2 : ℝ) ≤ ((L y).toOuterMeasure {ω | E y ≤ decode ω}).toReal := by
    intro y
    have hlt : ((L y).toOuterMeasure {ω | decode ω < E y}).toReal < 1 / 2 := by
      let Slt : Finset ℝ := S.filter (· < E y)
      by_cases hne : Slt.Nonempty
      · let tPrev : ℝ := Slt.max' hne
        have htPrev_mem : tPrev ∈ Slt := Finset.max'_mem Slt hne
        have htPrev_S : tPrev ∈ S := (Finset.mem_filter.mp htPrev_mem).1
        have htPrev_lt : tPrev < E y := (Finset.mem_filter.mp htPrev_mem).2
        have hnotGood : tPrev ∉ Good y := fun hg =>
          not_le.mpr htPrev_lt (Finset.min'_le (Good y) tPrev hg)
        have hlt_prev : ((L y).toOuterMeasure {ω | decode ω ≤ tPrev}).toReal < 1 / 2 := by
          by_contra hge
          push Not at hge
          exact hnotGood (Finset.mem_filter.mpr ⟨htPrev_S, hge⟩)
        have hmono : ((L y).toOuterMeasure {ω | decode ω < E y}).toReal ≤
            ((L y).toOuterMeasure {ω | decode ω ≤ tPrev}).toReal := by
          rw [toOuterMeasure_eq_sum_indicator, toOuterMeasure_eq_sum_indicator]
          refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            exact Finset.le_max' Slt (decode ω)
              (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem decode (Finset.mem_univ ω), h1⟩)
          · norm_num
          · exact le_rfl
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [toOuterMeasure_eq_sum_indicator]
        have h0 : ∑ ω : Ω, ((L y) ω).toReal * (if decode ω < E y then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun ω _ => ?_
          have hnot : ¬ (decode ω < E y) := fun h => by
            have hmem : decode ω ∈ Slt :=
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem decode (Finset.mem_univ ω), h⟩
            rw [hne] at hmem; exact Finset.notMem_empty _ hmem
          simp [hnot]
        linarith
    have hsum : ((L y).toOuterMeasure {ω | decode ω < E y}).toReal +
        ((L y).toOuterMeasure {ω | E y ≤ decode ω}).toReal = 1 := by
      rw [toOuterMeasure_eq_sum_indicator, toOuterMeasure_eq_sum_indicator,
        ← Finset.sum_add_distrib]
      have hpt : ∀ ω : Ω,
          ((L y) ω).toReal * (if decode ω < E y then (1 : ℝ) else 0) +
          ((L y) ω).toReal * (if E y ≤ decode ω then (1 : ℝ) else 0) = ((L y) ω).toReal := by
        intro ω
        by_cases h : decode ω < E y
        · simp [h, not_le.mpr h]
        · simp [h, le_of_not_gt h]
      simp_rw [hpt]; exact sum_toReal (L y)
    linarith
  refine ⟨E, fun μ θ ε => ?_⟩
  have hbind : ((μ.bind L).toOuterMeasure {ω | ε ≤ |decode ω - θ|}).toReal =
      ∑ y : β, (μ y).toReal * ((L y).toOuterMeasure {ω | ε ≤ |decode ω - θ|}).toReal := by
    rw [toOuterMeasure_eq_sum_indicator]
    have hval : ∀ ω : Ω, ((μ.bind L) ω).toReal = ∑ y : β, (μ y).toReal * ((L y) ω).toReal := by
      intro ω
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun y _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun y _ => ENNReal.toReal_mul
    simp_rw [hval, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [toOuterMeasure_eq_sum_indicator, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [toOuterMeasure_eq_sum_indicator, hbind, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← mul_assoc, mul_comm (2 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  split_ifs with hfail
  · have hhalf : (1 / 2 : ℝ) ≤ ((L y).toOuterMeasure {ω | ε ≤ |decode ω - θ|}).toReal := by
      rcases le_total θ (E y) with hθ | hθ
      · refine (hE_ge y).trans ?_
        rw [toOuterMeasure_eq_sum_indicator, toOuterMeasure_eq_sum_indicator]
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          rw [abs_of_nonneg (by linarith)] at hfail
          rw [abs_of_nonneg (by linarith)]; linarith
        · norm_num
        · exact le_rfl
      · refine (hE_le y).trans ?_
        rw [toOuterMeasure_eq_sum_indicator, toOuterMeasure_eq_sum_indicator]
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          rw [abs_of_nonpos (by linarith)] at hfail
          rw [abs_of_nonpos (by linarith)]; linarith
        · norm_num
        · exact le_rfl
    linarith
  · exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg

/-- Marginalization over suffix samples of an `N`-sample i.i.d. draw (`M ≤ N`). -/
theorem sum_iid_prefix_eq {α : Type*} [Fintype α] (P : PMF α) {M N : ℕ} (hMN : M ≤ N)
    (G : (Fin M → α) → ℝ) :
    ∑ x : Fin N → α, (iid P N x).toReal * G (fun i => x ⟨i.1, by omega⟩) =
      ∑ x₁ : Fin M → α, (iid P M x₁).toReal * G x₁ := by
  let e : Fin M ⊕ Fin (N - M) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (by omega))
  let φ : (Fin N → α) → (Fin M → α) := fun x i => x ⟨i.1, by omega⟩
  let eqv : ((Fin M → α) × (Fin (N - M) → α)) ≃ (Fin N → α) :=
    { toFun := fun p i => match e.symm i with
        | Sum.inl j => p.1 j
        | Sum.inr r => p.2 r
      invFun := fun x => (φ x, fun r => x (e (Sum.inr r)))
      left_inv := fun ⟨x₁, y⟩ => by
        refine Prod.ext ?_ ?_
        · ext j; simp only [φ]
          have hidx : e.symm ⟨j.1, by omega⟩ = Sum.inl j := by
            apply e.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [e]
          rw [hidx]
        · ext r; simp
      right_inv := fun x => by
        ext i; dsimp only
        cases h : e.symm i with
        | inl j =>
          simp only [φ]; congr 1
          rw [← e.apply_symm_apply i, h]; apply Fin.ext; simp [e]
        | inr r => rw [← e.apply_symm_apply i, h] }
  rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  have hφ : ∀ y : Fin (N - M) → α, φ (eqv (x₁, y)) = x₁ := fun y => by
    simpa [eqv] using congrArg Prod.fst (eqv.left_inv (x₁, y))
  have hwt : ∀ y : Fin (N - M) → α,
      (iid P N (eqv (x₁, y))).toReal = (iid P M x₁).toReal * (iid P (N - M) y).toReal := fun y => by
    rw [iid_apply, iid_apply, iid_apply, ← ENNReal.toReal_mul]
    congr 1
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun j _ => by
        simp only [eqv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    · exact Finset.prod_congr rfl fun r _ => by
        simp only [eqv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  have hterm : ∀ y : Fin (N - M) → α,
      (iid P N (eqv (x₁, y))).toReal * G (φ (eqv (x₁, y))) =
        (iid P (N - M) y).toReal * ((iid P M x₁).toReal * G x₁) := fun y => by
    rw [hφ y, hwt y]; ring
  change ∑ y : Fin (N - M) → α, (iid P N (eqv (x₁, y))).toReal * G (φ (eqv (x₁, y))) = _
  simp_rw [hterm, ← Finset.sum_mul, sum_toReal (iid P (N - M)), one_mul]

/-- Transport of `iid P N` along a domain bijection `e : α ≃ β`. -/
theorem iid_map_equiv_apply {α β : Type*}
    (e : α ≃ β) (P : PMF α) (N : ℕ) (y : Fin N → β) :
    iid (P.map e) N y = iid P N (fun i => e.symm (y i)) := by
  rw [iid_apply, iid_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [PMF.map_apply, tsum_eq_single (e.symm (y i))]
  · simp
  · intro a ha
    have hne : y i ≠ e a := fun h => ha (e.injective (by simp [h]))
    simp [hne]

theorem shannonEntropy_map_equiv {α β : Type*} [Finite α] [Finite β]
    (e : α ≃ β) (P : PMF α) :
    shannonEntropy (P.map e) = shannonEntropy P := by
  have _ : Fintype α := Fintype.ofFinite α
  have _ : Fintype β := Fintype.ofFinite β
  change Cslib.Probability.PMF.entropy (P.map e) = Cslib.Probability.PMF.entropy P
  rw [Cslib.Probability.PMF.entropy_eq_sum, Cslib.Probability.PMF.entropy_eq_sum]
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hval : (P.map e) (e a) = P a := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      have hne : e a ≠ e a' := fun h => ha' (e.injective h).symm
      simp [hne]
    · simp
  rw [hval]

theorem supportSize_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : PMF α) :
    supportSize (P.map e) = supportSize P := by
  classical
  rw [supportSize_eq_card_filter, supportSize_eq_card_filter]
  refine Finset.card_bij (fun b _ => e.symm b)
    (fun b hb => ?_) (fun b₁ _ b₂ _ h => e.symm.injective h) (fun a ha => ?_)
  · rw [Finset.mem_filter] at hb ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hval : (P.map e) b = P (e.symm b) := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
      · simp
      · intro a' _ ha'
        have hne : b ≠ e a' := fun h => ha' (e.injective (by simp [h]))
        simp [hne]
      · simp
    rw [← hval]; exact hb.2
  · rw [Finset.mem_filter] at ha
    refine ⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply a⟩
    have hval : (P.map e) (e a) = P a := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'
        have hne : e a ≠ e a' := fun h => ha' (e.injective h).symm
        simp [hne]
      · simp
    rw [hval]; exact ha.2

theorem sum_iid_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : PMF α) (N : ℕ) (f : (Fin N → β) → ℝ) :
    ∑ y : Fin N → β, (iid (P.map e) N y).toReal * f y =
      ∑ x : Fin N → α, (iid P N x).toReal * f (fun i => e (x i)) := by
  let eN : (Fin N → α) ≃ (Fin N → β) := Equiv.arrowCongr (Equiv.refl (Fin N)) e
  rw [← Equiv.sum_comp eN]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : iid (P.map e) N (eN x) = iid P N x := by
    rw [iid_map_equiv_apply]
    congr 1; funext i; simp [eN]
  rw [h1]; rfl

/-! ### Part 2: Combined Lemma 6 (`lemma Estimate Unseen`, `main.tex:605-613`) -/

/-- **Lemma 6 (`lemma Estimate Unseen`, `main.tex:605-613`)**:
For sufficiently large `k`, there exist positive constants `α, γ` such that for every `ε ∈ (0, 1)`,
using `N = ⌈(γ / ε²) * (k / log k)⌉` i.i.d. samples from `P` on `Fin k`, there exist estimators
`(E_H, E_S)` returning:
1. `E_H` with `|E_H - H(P)| < ε` with failure probability `≤ exp (-k ^ α)`,
2. `E_S` with `|E_S - S(P)| / k < ε` with failure probability `≤ exp (-k ^ α)` whenever
   `P(i) ∉ (0, 1 / k)`, and
3. simultaneously both guarantees with joint failure probability `≤ exp (-k ^ α)`.

Combined with `lemma6_entropy_lower`, `lemma6_supportSize_lower`,
`disproof_entropy_literal_inv_eps_sq`, and `disproof_supportSize_literal_inv_eps_sq`, this
formalizes the complete content of Lemma 6 (`main.tex:605-613`). -/
theorem lemma6_estimate_unseen :
    ∃ (k₀ : ℕ) (α γ : ℝ), 0 < α ∧ 0 < γ ∧
      ∀ k ≥ k₀, ∀ ε : ℝ, 0 < ε → ε < 1 →
        let N : ℕ := Nat.ceil ((γ / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)))
        ∃ (E_H E_S : (Fin N → Fin k) → ℝ),
          IsEntropyEstimator E_H ε (Real.exp (-(k : ℝ) ^ α)) ∧
          IsSupportSizeEstimator E_S ε (Real.exp (-(k : ℝ) ^ α)) ∧
          (∀ P : PMF (Fin k),
            (∀ i : Fin k, P i = 0 ∨ (k : ℝ)⁻¹ ≤ (P i).toReal) →
            ((iid P N).toOuterMeasure
              {x | ε ≤ |E_H x - shannonEntropy P| ∨
                ε ≤ |E_S x - (supportSize P : ℝ)| / (k : ℝ)}).toReal ≤
              Real.exp (-(k : ℝ) ^ α)) := by
  obtain ⟨k₀S, αS, γS, hαS, hγS, hS_up⟩ := lemma6_supportSize_upper
  obtain ⟨k₀H, αH, γH, hαH, hγH, hH_up⟩ := lemma6_entropy_upper
  let α₁ : ℝ := min αS αH
  have hα₁ : 0 < α₁ := lt_min hαS hαH
  let α : ℝ := α₁ / 2
  have hα : 0 < α := by positivity
  let γ : ℝ := max γS γH
  have hγ : 0 < γ := lt_of_lt_of_le hγS (le_max_left _ _)
  let m : ℕ := Nat.ceil (2 / α₁) + 1
  let k₀ : ℕ := max (max k₀S k₀H) (max (2 ^ m) 2)
  refine ⟨k₀, α, γ, hα, hγ, ?_⟩
  intro k hk ε hε0 hε1 N
  classical
  have hkS : k₀S ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkH : k₀H ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk2m : 2 ^ m ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk2 : 2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  let NS : ℕ := Nat.ceil ((γS / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)))
  let NH : ℕ := Nat.ceil ((γH / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)))
  have hNS_le : NS ≤ N := Nat.ceil_mono <| mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_left γS γH) (sq_nonneg ε)) (by positivity)
  have hNH_le : NH ≤ N := Nat.ceil_mono <| mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_right γS γH) (sq_nonneg ε)) (by positivity)
  have hS_est := hS_up k hkS ε hε0 hε1
  have hH_est := hH_up k hkH ε hε0 hε1
  let E_H : (Fin N → Fin k) → ℝ := fun x => entropyEstimator k NH (fun i => x ⟨i.1, by omega⟩)
  let E_S : (Fin N → Fin k) → ℝ := fun x => supportSizeEstimator k NS (fun i => x ⟨i.1, by omega⟩)
  have hkα_ge2 : (2 : ℝ) ≤ (k : ℝ) ^ α := by
    have hm_ge : 1 ≤ (m : ℝ) * α := by
      have hm1 : 2 / α₁ ≤ (m : ℝ) :=
        (Nat.le_ceil (2 / α₁)).trans (by exact_mod_cast Nat.le_succ _)
      have h1 := mul_le_mul_of_nonneg_right hm1 hα.le
      have hcancel : (2 / α₁) * α = 1 := by dsimp only [α]; field_simp [hα₁.ne']
      linarith
    have hk_r : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hk2m
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((m : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_ge
      _ = ((2 : ℝ) ^ (m : ℝ)) ^ α := Real.rpow_mul (by norm_num) (m : ℝ) α
      _ = ((2 : ℝ) ^ m) ^ α := by rw [Real.rpow_natCast]
      _ ≤ (k : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hk_r hα.le
  have htwo_exp : 2 * Real.exp (-(k : ℝ) ^ α₁) ≤ Real.exp (-(k : ℝ) ^ α) := by
    have hsq : (k : ℝ) ^ α₁ = (k : ℝ) ^ α * (k : ℝ) ^ α := by
      rw [← Real.rpow_add hk_pos]; congr 1; dsimp only [α]; ring
    have hdiff : Real.log 2 ≤ (k : ℝ) ^ α₁ - (k : ℝ) ^ α := by
      rw [hsq]; nlinarith [hkα_ge2, log_two_le_one_nl]
    have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm
    rw [h2, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hH_fail : ∀ P : PMF (Fin k),
      ((iid P N).toOuterMeasure {x | ε ≤ |E_H x - shannonEntropy P|}).toReal ≤
        Real.exp (-(k : ℝ) ^ α₁) := fun P => by
    rw [toOuterMeasure_eq_sum_indicator]
    have hpre := sum_iid_prefix_eq P hNH_le
      (fun x₁ => if ε ≤ |entropyEstimator k NH x₁ - shannonEntropy P| then (1 : ℝ) else 0)
    change ∑ x : Fin N → Fin k, (iid P N x).toReal *
        (if ε ≤ |entropyEstimator k NH (fun i => x ⟨i.1, by omega⟩) - shannonEntropy P|
          then (1 : ℝ) else 0) ≤ _
    rw [hpre, ← toOuterMeasure_eq_sum_indicator]
    rw [isEntropyEstimator_iff] at hH_est
    refine (hH_est P).trans (Real.exp_le_exp.mpr ?_)
    exact neg_le_neg (Real.rpow_le_rpow_of_exponent_le hk_ge1 (min_le_right αS αH))
  have hS_fail : ∀ P : PMF (Fin k),
      (∀ i : Fin k, P i = 0 ∨ (k : ℝ)⁻¹ ≤ (P i).toReal) →
      ((iid P N).toOuterMeasure {x | ε ≤ |E_S x - (supportSize P : ℝ)| / (k : ℝ)}).toReal ≤
        Real.exp (-(k : ℝ) ^ α₁) := fun P hmin => by
    rw [toOuterMeasure_eq_sum_indicator]
    have hpre := sum_iid_prefix_eq P hNS_le
      (fun x₁ => if ε ≤ |supportSizeEstimator k NS x₁ - (supportSize P : ℝ)| / (k : ℝ)
        then (1 : ℝ) else 0)
    change ∑ x : Fin N → Fin k, (iid P N x).toReal *
        (if ε ≤ |supportSizeEstimator k NS (fun i => x ⟨i.1, by omega⟩) - (supportSize P : ℝ)| /
            (k : ℝ) then (1 : ℝ) else 0) ≤ _
    rw [hpre, ← toOuterMeasure_eq_sum_indicator]
    rw [isSupportSizeEstimator_iff] at hS_est
    have h1 := hS_est P (by simpa [Fintype.card_fin] using hmin)
    simp only [Fintype.card_fin] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    exact neg_le_neg (Real.rpow_le_rpow_of_exponent_le hk_ge1 (min_le_left αS αH))
  refine ⟨E_H, E_S, ?_, ?_, ?_⟩
  · rw [isEntropyEstimator_iff]
    intro P
    exact (hH_fail P).trans (by linarith [Real.exp_pos (-(k : ℝ) ^ α₁)])
  · rw [isSupportSizeEstimator_iff]
    intro P hmin
    simp only [Fintype.card_fin] at hmin ⊢
    exact (hS_fail P hmin).trans (by linarith [Real.exp_pos (-(k : ℝ) ^ α₁)])
  · intro P hmin
    have hunion :
        ((iid P N).toOuterMeasure
          {x | ε ≤ |E_H x - shannonEntropy P| ∨
            ε ≤ |E_S x - (supportSize P : ℝ)| / (k : ℝ)}).toReal ≤
        ((iid P N).toOuterMeasure {x | ε ≤ |E_H x - shannonEntropy P|}).toReal +
        ((iid P N).toOuterMeasure {x | ε ≤ |E_S x - (supportSize P : ℝ)| / (k : ℝ)}).toReal := by
      rw [toOuterMeasure_eq_sum_indicator, toOuterMeasure_eq_sum_indicator,
        toOuterMeasure_eq_sum_indicator, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases h1 : ε ≤ |E_H x - shannonEntropy P| <;>
        by_cases h2 : ε ≤ |E_S x - (supportSize P : ℝ)| / (k : ℝ) <;>
        simp [h1, h2]
    linarith [hunion, hH_fail P, hS_fail P hmin, htwo_exp]

/-! ### Part 3: Pauli noise-level estimation specifications and Corollaries 3 & 5 -/

/-- An adaptive `M`-query quantum algorithm with finite outcome decoder `decode : Ω → ℝ` estimates
the Shannon entropy of an `n`-qubit Pauli channel to additive error `< ε` with failure probability
at most `δ` (`main.tex:241-247, 617-627`). -/
def IsPauliEntropyEstimator {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (decode : Ω → ℝ) (ε δ : ℝ) : Prop :=
  ∀ P : PMF (Fin n → Fin 4),
    ((alg.outputDist P).toOuterMeasure {ω | ε ≤ |decode ω - shannonEntropy P|}).toReal ≤ δ

theorem isPauliEntropyEstimator_iff {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (decode : Ω → ℝ) (ε δ : ℝ) :
    IsPauliEntropyEstimator alg decode ε δ ↔
      ∀ P : PMF (Fin n → Fin 4),
        ((alg.outputDist P).toOuterMeasure {ω | ε ≤ |decode ω - shannonEntropy P|}).toReal ≤ δ := by
  unfold IsPauliEntropyEstimator; rfl

/-- An adaptive `M`-query quantum algorithm with finite outcome decoder `decode : Ω → ℝ` estimates
the support size of an `n`-qubit Pauli channel to relative error `< ε` with failure probability at
most `δ` on all Pauli distributions satisfying `P(i) ∉ (0, 1 / 4^n)`
(`main.tex:241-247, 622`). -/
def IsPauliSupportSizeEstimator {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (decode : Ω → ℝ) (ε δ : ℝ) : Prop :=
  ∀ P : PMF (Fin n → Fin 4),
    (∀ i : Fin n → Fin 4, P i = 0 ∨ ((4 ^ n : ℕ) : ℝ)⁻¹ ≤ (P i).toReal) →
    ((alg.outputDist P).toOuterMeasure
      {ω | ε ≤ |decode ω - (supportSize P : ℝ)| / ((4 ^ n : ℕ) : ℝ)}).toReal ≤ δ

theorem isPauliSupportSizeEstimator_iff {n M : ℕ} {Ω : Type*} [Fintype Ω]
    (alg : AdaptiveQuantumAlgorithm n M Ω) (decode : Ω → ℝ) (ε δ : ℝ) :
    IsPauliSupportSizeEstimator alg decode ε δ ↔
      ∀ P : PMF (Fin n → Fin 4),
        (∀ i : Fin n → Fin 4, P i = 0 ∨ ((4 ^ n : ℕ) : ℝ)⁻¹ ≤ (P i).toReal) →
        ((alg.outputDist P).toOuterMeasure
          {ω | ε ≤ |decode ω - (supportSize P : ℝ)| / ((4 ^ n : ℕ) : ℝ)}).toReal ≤ δ := by
  unfold IsPauliSupportSizeEstimator; rfl

/-- **Corollaries 3 & 5 (Pauli Noise-Level Estimation Upper Bound, `main.tex:241-247, 617-623`)**:
For sufficiently large `n`, there exist positive constants `α, γ` such that for every `ε ∈ (0, 1)`,
a single non-adaptive Bell-measurement algorithm using `N = ⌈(γ / ε²) * (4^n / n)⌉` queries to an
`n`-qubit Pauli channel `𝒫` returns both `Ĥ(P)` and `Ŝ(P)` satisfying:
- `|Ĥ(P) - H(P)| < ε` with failure probability `≤ exp (-4 ^ (n * α))`,
- `|Ŝ(P) - S(P)| / 4^n < ε` with failure probability `≤ exp (-4 ^ (n * α))` whenever
  `P(i) ∉ (0, 1 / 4^n)`, and
- both simultaneously with joint failure probability `≤ exp (-4 ^ (n * α))`. -/
theorem corollary3_5_pauli_noise_level_upper :
    ∃ (n₀ : ℕ) (α γ : ℝ), 0 < α ∧ 0 < γ ∧
      ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε < 1 →
        let N : ℕ := Nat.ceil ((γ / ε ^ 2) * (((4 ^ n : ℕ) : ℝ) / (n : ℝ)))
        ∃ (Ω : Type) (_ : Fintype Ω) (alg : AdaptiveQuantumAlgorithm n N Ω)
          (decodeH decodeS : Ω → ℝ),
          IsPauliEntropyEstimator alg decodeH ε (Real.exp (-((4 : ℝ) ^ ((n : ℝ) * α)))) ∧
          IsPauliSupportSizeEstimator alg decodeS ε (Real.exp (-((4 : ℝ) ^ ((n : ℝ) * α)))) ∧
          (∀ P : PMF (Fin n → Fin 4),
            (∀ i : Fin n → Fin 4, P i = 0 ∨ ((4 ^ n : ℕ) : ℝ)⁻¹ ≤ (P i).toReal) →
            ((alg.outputDist P).toOuterMeasure
              {ω | ε ≤ |decodeH ω - shannonEntropy P| ∨
                ε ≤ |decodeS ω - (supportSize P : ℝ)| / ((4 ^ n : ℕ) : ℝ)}).toReal ≤
              Real.exp (-((4 : ℝ) ^ ((n : ℝ) * α)))) := by
  obtain ⟨k₀, α, γ, hα, hγ, h6⟩ := lemma6_estimate_unseen
  let n₀ : ℕ := max (Nat.log 4 k₀ + 1) 1
  refine ⟨n₀, α, γ, hα, hγ, ?_⟩
  intro n hn ε hε0 hε1 N
  classical
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hk_ge : k₀ ≤ 4 ^ n := by
    have hlt : k₀ < 4 ^ (Nat.log 4 k₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) k₀
    have hle : 4 ^ (Nat.log 4 k₀ + 1) ≤ 4 ^ n :=
      Nat.pow_le_pow_right (by norm_num) (le_trans (le_max_left _ _) hn)
    omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog4_ge1 : (1 : ℝ) ≤ Real.log 4 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; push_cast; linarith [half_le_log_two_nl]
  have hlog_eq : Real.log ((4 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 4 := by
    push_cast; rw [Real.log_pow]
  have hlog_ge_n : (n : ℝ) ≤ Real.log ((4 ^ n : ℕ) : ℝ) := by
    rw [hlog_eq]; nlinarith
  let N_class : ℕ := Nat.ceil ((γ / ε ^ 2) * (((4 ^ n : ℕ) : ℝ) / Real.log ((4 ^ n : ℕ) : ℝ)))
  have hN_le : N_class ≤ N := Nat.ceil_mono <| mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) hn_pos hlog_ge_n) (by positivity)
  obtain ⟨E_H, E_S, hEH, hES, hJoint⟩ := h6 (4 ^ n) hk_ge ε hε0 hε1
  have hrpow_eq : (((4 ^ n : ℕ) : ℝ)) ^ α = (4 : ℝ) ^ ((n : ℝ) * α) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (4 : ℝ) n,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  let e : (Fin n → Fin 4) ≃ Fin (4 ^ n) :=
    Fintype.equivFinOfCardEq (by simp)
  let Ω : Type := Fin N → Fin n → Fin 4
  let alg : AdaptiveQuantumAlgorithm n N Ω :=
    nonAdaptiveBellAlgorithm n N (fun v => PMF.pure v)
  let decodeH : Ω → ℝ := fun v => E_H (fun i : Fin N_class => e (v ⟨i.1, by omega⟩))
  let decodeS : Ω → ℝ := fun v => E_S (fun i : Fin N_class => e (v ⟨i.1, by omega⟩))
  have hout : ∀ P : PMF (Fin n → Fin 4), alg.outputDist P = iid P N := fun P => by
    dsimp only [alg]
    rw [nonAdaptiveBellAlgorithm_outputDist, PMF.bind_pure]
  have hmin_map : ∀ P : PMF (Fin n → Fin 4),
      (∀ i : Fin n → Fin 4, P i = 0 ∨ ((4 ^ n : ℕ) : ℝ)⁻¹ ≤ (P i).toReal) →
      (∀ j : Fin (4 ^ n), (P.map e) j = 0 ∨ ((4 ^ n : ℕ) : ℝ)⁻¹ ≤ ((P.map e) j).toReal) := by
    intro P hmin j
    have hval : (P.map e) j = P (e.symm j) := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm j)]
      · simp
      · intro a _ ha
        have hne : j ≠ e a := fun h => ha (e.injective (by simp [h]))
        simp [hne]
      · simp
    rw [hval]; exact hmin (e.symm j)
  refine ⟨Ω, inferInstance, alg, decodeH, decodeS, ?_, ?_, ?_⟩
  · rw [isPauliEntropyEstimator_iff]
    intro P
    rw [hout P, toOuterMeasure_eq_sum_indicator, ← hrpow_eq]
    have hpre := sum_iid_prefix_eq P hN_le
      (fun v₁ => if ε ≤ |E_H (fun i => e (v₁ i)) - shannonEntropy P| then (1 : ℝ) else 0)
    change ∑ v : Fin N → Fin n → Fin 4, (iid P N v).toReal *
        (if ε ≤ |E_H (fun i => e (v ⟨i.1, by omega⟩)) - shannonEntropy P| then (1 : ℝ) else 0) ≤ _
    rw [hpre, ← sum_iid_map_equiv e P N_class
      (fun y => if ε ≤ |E_H y - shannonEntropy P| then (1 : ℝ) else 0),
      ← shannonEntropy_map_equiv e P, ← toOuterMeasure_eq_sum_indicator]
    rw [isEntropyEstimator_iff] at hEH
    exact hEH (P.map e)
  · rw [isPauliSupportSizeEstimator_iff]
    intro P hmin
    rw [hout P, toOuterMeasure_eq_sum_indicator, ← hrpow_eq]
    have hpre := sum_iid_prefix_eq P hN_le
      (fun v₁ => if ε ≤ |E_S (fun i => e (v₁ i)) - (supportSize P : ℝ)| / ((4 ^ n : ℕ) : ℝ)
        then (1 : ℝ) else 0)
    change ∑ v : Fin N → Fin n → Fin 4, (iid P N v).toReal *
        (if ε ≤ |E_S (fun i => e (v ⟨i.1, by omega⟩)) - (supportSize P : ℝ)| / ((4 ^ n : ℕ) : ℝ)
          then (1 : ℝ) else 0) ≤ _
    rw [hpre, ← sum_iid_map_equiv e P N_class
      (fun y => if ε ≤ |E_S y - (supportSize P : ℝ)| / ((4 ^ n : ℕ) : ℝ) then (1 : ℝ) else 0),
      ← supportSize_map_equiv e P, ← toOuterMeasure_eq_sum_indicator]
    rw [isSupportSizeEstimator_iff] at hES
    have h1 := hES (P.map e) (by simpa [Fintype.card_fin] using hmin_map P hmin)
    simpa [Fintype.card_fin] using h1
  · intro P hmin
    rw [hout P, toOuterMeasure_eq_sum_indicator, ← hrpow_eq]
    have hpre := sum_iid_prefix_eq P hN_le
      (fun v₁ => if ε ≤ |E_H (fun i => e (v₁ i)) - shannonEntropy P| ∨
          ε ≤ |E_S (fun i => e (v₁ i)) - (supportSize P : ℝ)| / ((4 ^ n : ℕ) : ℝ)
        then (1 : ℝ) else 0)
    change ∑ v : Fin N → Fin n → Fin 4, (iid P N v).toReal *
        (if ε ≤ |E_H (fun i => e (v ⟨i.1, by omega⟩)) - shannonEntropy P| ∨
            ε ≤ |E_S (fun i => e (v ⟨i.1, by omega⟩)) - (supportSize P : ℝ)| / ((4 ^ n : ℕ) : ℝ)
          then (1 : ℝ) else 0) ≤ _
    rw [hpre, ← sum_iid_map_equiv e P N_class
      (fun y => if ε ≤ |E_H y - shannonEntropy P| ∨
          ε ≤ |E_S y - (supportSize P : ℝ)| / ((4 ^ n : ℕ) : ℝ) then (1 : ℝ) else 0),
      ← shannonEntropy_map_equiv e P, ← supportSize_map_equiv e P,
      ← toOuterMeasure_eq_sum_indicator]
    exact hJoint (P.map e) (hmin_map P hmin)

/-- **Corollaries 3 & 5 (Adaptive Quantum Entropy Lower Bound, `main.tex:241-247, 624`)**:
For sufficiently large `n` and all `0 < ε ≤ ε₀`, any adaptive quantum algorithm estimating the
Shannon entropy of an `n`-qubit Pauli channel to additive error `< ε` with failure probability
`≤ 1 / 16` requires at least `c * (4^n / n)` Pauli-channel queries. -/
theorem corollary3_5_pauli_entropy_lower :
    ∃ (n₀ : ℕ) (c ε₀ : ℝ), 0 < c ∧ 0 < ε₀ ∧
      ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ M : ℕ,
        (∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
          (alg : AdaptiveQuantumAlgorithm n M Ω) (decode : Ω → ℝ),
          IsPauliEntropyEstimator alg decode ε (1 / 16)) →
        c * (((4 ^ n : ℕ) : ℝ) / (n : ℝ)) ≤ (M : ℝ) := by
  refine ⟨100, 1 / 192, 1 / 8192, by norm_num, by norm_num, ?_⟩
  intro n hn ε _hε0 hε_hi M ⟨Ω, _, _, alg, decode, hest⟩
  classical
  have hn1 : 1 ≤ n := by omega
  have hk_ge : 2 ^ 200 ≤ 4 ^ n := by
    calc 2 ^ 200 = (2 ^ 2) ^ 100 := by rw [← pow_mul]
      _ = 4 ^ 100 := by norm_num
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨E₀, hE₀⟩ := derandomize_real_estimator (classicalPostProcess alg) decode
  let e : (Fin n → Fin 4) ≃ Fin (4 ^ n) := Fintype.equivFinOfCardEq (by simp)
  let E : (Fin M → Fin (4 ^ n)) → ℝ := fun y => E₀ (fun i => e.symm (y i))
  have hE_class : IsEntropyEstimator E ε (1 / 8) := by
    rw [isEntropyEstimator_iff]
    intro Q
    let P : PMF (Fin n → Fin 4) := Q.map e.symm
    have hPQ : P.map e = Q := by
      dsimp only [P]
      rw [PMF.map_comp]
      convert PMF.map_id Q using 1
      congr 1; funext j; simp
    have h1 := hE₀ (iid P M) (shannonEntropy P) ε
    rw [isPauliEntropyEstimator_iff] at hest
    have h2 := hest P
    rw [outputDist_eq_iid_bind] at h2
    have hP_le : ((iid P M).toOuterMeasure {v | ε ≤ |E₀ v - shannonEntropy P|}).toReal ≤ 1 / 8 := by
      linarith
    rw [← hPQ, shannonEntropy_map_equiv e P, toOuterMeasure_eq_sum_indicator,
      sum_iid_map_equiv e P M (fun y => if ε ≤ |E y - shannonEntropy P| then (1 : ℝ) else 0)]
    have hE_simp : ∀ v : Fin M → Fin n → Fin 4, E (fun i => e (v i)) = E₀ v := fun v => by
      dsimp only [E]; congr 1; funext i; simp
    simp_rw [hE_simp]
    rw [← toOuterMeasure_eq_sum_indicator]
    exact hP_le
  have hM_ge : ((4 ^ n : ℕ) : ℝ) / (96 * Real.log ((4 ^ n : ℕ) : ℝ)) ≤ (M : ℝ) :=
    lemma6_entropy_lower hk_ge hε_hi hE_class
  have hlog_le : Real.log ((4 ^ n : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      show Real.log 4 = 2 * Real.log 2 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl]
    nlinarith [log_two_le_one_nl]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log ((4 ^ n : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) < ((4 ^ n : ℕ) : ℝ) := by
      have : 1 < 4 ^ n := lt_of_lt_of_le (by norm_num : 1 < 4 ^ 1)
        (Nat.pow_le_pow_right (by norm_num) hn1)
      exact_mod_cast this
    exact Real.log_pos h1
  calc (1 / 192 : ℝ) * (((4 ^ n : ℕ) : ℝ) / (n : ℝ))
      = ((4 ^ n : ℕ) : ℝ) / (96 * (2 * (n : ℝ))) := by ring
    _ ≤ ((4 ^ n : ℕ) : ℝ) / (96 * Real.log ((4 ^ n : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ ≤ (M : ℝ) := hM_ge

/-- **Corollaries 3 & 5 (Adaptive Quantum Support-Size Lower Bound, `main.tex:241-247, 624`)**:
For sufficiently large `n` and all `0 < ε ≤ ε₀`, any adaptive quantum algorithm estimating the
support size of an `n`-qubit Pauli channel to relative error `< ε` with failure probability
`≤ 1 / 16` requires at least `c * (4^n / n)` Pauli-channel queries. -/
theorem corollary3_5_pauli_supportSize_lower :
    ∃ (n₀ : ℕ) (c ε₀ : ℝ), 0 < c ∧ 0 < ε₀ ∧
      ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ M : ℕ,
        (∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
          (alg : AdaptiveQuantumAlgorithm n M Ω) (decode : Ω → ℝ),
          IsPauliSupportSizeEstimator alg decode ε (1 / 16)) →
        c * (((4 ^ n : ℕ) : ℝ) / (n : ℝ)) ≤ (M : ℝ) := by
  refine ⟨25, 1 / 576, 1 / 512, by norm_num, by norm_num, ?_⟩
  intro n hn ε _hε0 hε_hi M ⟨Ω, _, _, alg, decode, hest⟩
  classical
  have hn1 : 1 ≤ n := by omega
  have hk_ge : 2 ^ 50 ≤ 4 ^ n := by
    calc 2 ^ 50 = (2 ^ 2) ^ 25 := by rw [← pow_mul]
      _ = 4 ^ 25 := by norm_num
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨E₀, hE₀⟩ := derandomize_real_estimator (classicalPostProcess alg) decode
  let e : (Fin n → Fin 4) ≃ Fin (4 ^ n) := Fintype.equivFinOfCardEq (by simp)
  let E : (Fin M → Fin (4 ^ n)) → ℝ := fun y => E₀ (fun i => e.symm (y i))
  have h4n_pos : (0 : ℝ) < ((4 ^ n : ℕ) : ℝ) := by positivity
  have hE_class : IsSupportSizeEstimator E ε (1 / 8) := by
    rw [isSupportSizeEstimator_iff]
    intro Q hminQ
    simp only [Fintype.card_fin] at hminQ ⊢
    let P : PMF (Fin n → Fin 4) := Q.map e.symm
    have hPQ : P.map e = Q := by
      dsimp only [P]
      rw [PMF.map_comp]
      convert PMF.map_id Q using 1
      congr 1; funext j; simp
    have hminP : ∀ i : Fin n → Fin 4, P i = 0 ∨ ((4 ^ n : ℕ) : ℝ)⁻¹ ≤ (P i).toReal := fun i => by
      have hval : P i = Q (e i) := by
        dsimp only [P]
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e i)]
        · simp
        · intro j _ hj
          have hne : i ≠ e.symm j := fun h => hj (e.symm.injective (by simp [h]))
          simp [hne]
        · simp
      rw [hval]; exact hminQ (e i)
    have h1 := hE₀ (iid P M) (supportSize P : ℝ) (ε * ((4 ^ n : ℕ) : ℝ))
    rw [isPauliSupportSizeEstimator_iff] at hest
    have h2 := hest P hminP
    rw [outputDist_eq_iid_bind] at h2
    have hset_eq : {ω : Ω | ε * ((4 ^ n : ℕ) : ℝ) ≤ |decode ω - (supportSize P : ℝ)|} =
        {ω : Ω | ε ≤ |decode ω - (supportSize P : ℝ)| / ((4 ^ n : ℕ) : ℝ)} := by
      ext ω; simp only [Set.mem_ofPred_eq, le_div_iff₀ h4n_pos]
    rw [hset_eq] at h1
    have hP_le : ((iid P M).toOuterMeasure
        {v | ε * ((4 ^ n : ℕ) : ℝ) ≤ |E₀ v - (supportSize P : ℝ)|}).toReal ≤ 1 / 8 := by
      linarith
    rw [← hPQ, supportSize_map_equiv e P, toOuterMeasure_eq_sum_indicator,
      sum_iid_map_equiv e P M
        (fun y => if ε ≤ |E y - (supportSize P : ℝ)| / ((4 ^ n : ℕ) : ℝ) then (1 : ℝ) else 0)]
    have hE_simp : ∀ v : Fin M → Fin n → Fin 4,
        (if ε ≤ |E (fun i => e (v i)) - (supportSize P : ℝ)| / ((4 ^ n : ℕ) : ℝ)
          then (1 : ℝ) else 0) =
        (if ε * ((4 ^ n : ℕ) : ℝ) ≤ |E₀ v - (supportSize P : ℝ)| then (1 : ℝ) else 0) := fun v => by
      have hEv : E (fun i => e (v i)) = E₀ v := by dsimp only [E]; congr 1; funext i; simp
      rw [hEv]; simp only [le_div_iff₀ h4n_pos]
    simp_rw [hE_simp]
    rw [← toOuterMeasure_eq_sum_indicator]
    exact hP_le
  have hM_ge : ((4 ^ n : ℕ) : ℝ) / (288 * Real.log ((4 ^ n : ℕ) : ℝ)) ≤ (M : ℝ) :=
    lemma6_supportSize_lower hk_ge hε_hi hE_class
  have hlog_le : Real.log ((4 ^ n : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      show Real.log 4 = 2 * Real.log 2 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl]
    nlinarith [log_two_le_one_nl]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log ((4 ^ n : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) < ((4 ^ n : ℕ) : ℝ) := by
      have : 1 < 4 ^ n := lt_of_lt_of_le (by norm_num : 1 < 4 ^ 1)
        (Nat.pow_le_pow_right (by norm_num) hn1)
      exact_mod_cast this
    exact Real.log_pos h1
  calc (1 / 576 : ℝ) * (((4 ^ n : ℕ) : ℝ) / (n : ℝ))
      = ((4 ^ n : ℕ) : ℝ) / (288 * (2 * (n : ℝ))) := by ring
    _ ≤ ((4 ^ n : ℕ) : ℝ) / (288 * Real.log ((4 ^ n : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ ≤ (M : ℝ) := hM_ge

/-- **Public Refutation of Literal `Ω(4^n / (n ε²))` Optimality for Pauli Support-Size Estimation
(`main.tex:245, 624`)**:
In the small-`ε` regime (`ε → 0⁺`), non-adaptive Bell sampling plus `empiricalSupportSize`
achieves zero error with failure probability `≤ exp (-4 ^ (n / 8))` using `O(4^n (n + 4^{n/8}))`
queries, independent of `ε`, refuting a literal `Ω(4^n / (n ε²))` lower bound valid for all
`ε ∈ (0, 1)`. -/
theorem disproof_pauliSupportSize_literal_inv_eps_sq :
    ¬ (∃ (n₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ M : ℕ,
        (∃ (Ω : Type) (_ : Fintype Ω) (alg : AdaptiveQuantumAlgorithm n M Ω) (decode : Ω → ℝ),
          IsPauliSupportSizeEstimator alg decode ε (Real.exp (-((4 ^ n : ℕ) : ℝ) ^ (1 / 8 : ℝ)))) →
        c * (((4 ^ n : ℕ) : ℝ) / ((n : ℝ) * ε ^ 2)) ≤ (M : ℝ)) := by
  rintro ⟨n₀, c, hc, hbound⟩
  let n : ℕ := max n₀ 2
  have hn_n₀ : n₀ ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := le_max_right _ _
  let k : ℕ := 4 ^ n
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let M : ℕ := Nat.ceil ((k : ℝ) * (Real.log (k : ℝ) + (k : ℝ) ^ (1 / 8 : ℝ)))
  have hM_ge : (k : ℝ) * (Real.log (k : ℝ) + (k : ℝ) ^ (1 / 8 : ℝ)) ≤ (M : ℝ) := Nat.le_ceil _
  let ε : ℝ := min (1 / 2) (Real.sqrt (c * (k : ℝ) / (2 * ((M : ℝ) + 1) * (n : ℝ))))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let alg : AdaptiveQuantumAlgorithm n M (Fin M → Fin n → Fin 4) :=
    nonAdaptiveBellAlgorithm n M (fun v => PMF.pure v)
  have hest : IsPauliSupportSizeEstimator alg
      (empiricalSupportSize (α := Fin n → Fin 4) (N := M)) ε
      (Real.exp (-(k : ℝ) ^ (1 / 8 : ℝ))) := by
    rw [isPauliSupportSizeEstimator_iff]
    intro P hmin
    have hout : alg.outputDist P = iid P M := by
      dsimp only [alg]; rw [nonAdaptiveBellAlgorithm_outputDist, PMF.bind_pure]
    rw [hout]
    have hcard : Fintype.card (Fin n → Fin 4) = k := by simp [k]
    have hmono : ((iid P M).toOuterMeasure
          {v | ε ≤ |empiricalSupportSize v - (supportSize P : ℝ)| / (k : ℝ)}).toReal ≤
        ((iid P M).toOuterMeasure
          {v | empiricalSupportSize v ≠ (supportSize P : ℝ)}).toReal := by
      rw [toOuterMeasure_eq_sum_indicator, toOuterMeasure_eq_sum_indicator]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; push Not at h2; rw [h2, sub_self, abs_zero, zero_div] at h1; linarith
      · norm_num
      · exact le_rfl
    have hne := empiricalSupportSize_ne_prob_le (α := Fin n → Fin 4) (N := M) P
      (by simpa [hcard, k] using hmin)
    rw [hcard] at hne
    calc ((iid P M).toOuterMeasure
            {v | ε ≤ |empiricalSupportSize v - (supportSize P : ℝ)| / (k : ℝ)}).toReal
        ≤ ((iid P M).toOuterMeasure
            {v | empiricalSupportSize v ≠ (supportSize P : ℝ)}).toReal := hmono
      _ ≤ (k : ℝ) * Real.exp (-(M : ℝ) / (k : ℝ)) := hne
      _ ≤ (k : ℝ) * Real.exp (-(Real.log (k : ℝ) + (k : ℝ) ^ (1 / 8 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hk_pos.le
          rw [neg_div, neg_le_neg_iff, le_div_iff₀ hk_pos]; linarith
      _ = Real.exp (-(k : ℝ) ^ (1 / 8 : ℝ)) := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hk_pos,
            ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
  have hlb := hbound n hn_n₀ ε hε_pos hε_lt1 M ⟨_, inferInstance, alg, empiricalSupportSize, hest⟩
  have hε_sq : ε ^ 2 ≤ c * (k : ℝ) / (2 * ((M : ℝ) + 1) * (n : ℝ)) := by
    have hle : ε ≤ Real.sqrt (c * (k : ℝ) / (2 * ((M : ℝ) + 1) * (n : ℝ))) := min_le_right _ _
    calc ε ^ 2 ≤ (Real.sqrt (c * (k : ℝ) / (2 * ((M : ℝ) + 1) * (n : ℝ)))) ^ 2 :=
          pow_le_pow_left₀ hε_pos.le hle 2
      _ = c * (k : ℝ) / (2 * ((M : ℝ) + 1) * (n : ℝ)) := Real.sq_sqrt (by positivity)
  have hbig : 2 * ((M : ℝ) + 1) ≤ c * ((k : ℝ) / ((n : ℝ) * ε ^ 2)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hε_sq
      (by positivity : 0 ≤ 2 * ((M : ℝ) + 1) * (n : ℝ))
    have hcancel : 2 * ((M : ℝ) + 1) * (n : ℝ) * (c * (k : ℝ) / (2 * ((M : ℝ) + 1) * (n : ℝ))) =
        c * (k : ℝ) := by
      field_simp [(by positivity : (2 * ((M : ℝ) + 1) * (n : ℝ)) ≠ 0)]
    linarith
  linarith

/-- **Public Refutation of Literal `Ω(4^n / (n ε²))` Optimality for Pauli Shannon-Entropy Estimation
(`main.tex:245, 624`)**:
In the small-`ε` regime (`ε → 0⁺`), non-adaptive Bell sampling plus `medianPluginEntropy`
requires only `O(n² / ε² + 4^n / ε)` queries (which is `o(4^n / (n ε²))` for `ε ≪ 4^{-n}`),
refuting a literal `Ω(4^n / (n ε²))` lower bound valid for all `ε ∈ (0, 1)`. -/
theorem disproof_pauliEntropy_literal_inv_eps_sq :
    ¬ (∃ (n₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ M : ℕ,
        (∃ (Ω : Type) (_ : Fintype Ω) (alg : AdaptiveQuantumAlgorithm n M Ω) (decode : Ω → ℝ),
          IsPauliEntropyEstimator alg decode ε (1 / 8)) →
        c * (((4 ^ n : ℕ) : ℝ) / ((n : ℝ) * ε ^ 2)) ≤ (M : ℝ)) := by
  rintro ⟨n₀, c, hc, hbound⟩
  let n : ℕ := max n₀ (max 20 (Nat.ceil (2 ^ 25 / c) + 1))
  have hn_n₀ : n₀ ≤ n := le_max_left _ _
  have hn20 : 20 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn_c : 2 ^ 25 / c ≤ (n : ℝ) := by
    have h1 : Nat.ceil (2 ^ 25 / c) ≤ n :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let k : ℕ := 4 ^ n
  have hk_pos : (0 : ℝ) < k := by positivity
  -- Show `n ^ 4 ≤ 4 ^ n` for `n ≥ 20` via `n ≤ 2 ^ n` (`n ^ 4 ≤ 2 ^ (2 * n) = 4 ^ n`).
  have hn4_le_k : (n : ℝ) ^ 4 ≤ (k : ℝ) := by
    have hpow2 : ∀ m : ℕ, 20 ≤ m → m ^ 4 ≤ 4 ^ m := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have h1 : m * 20 ≤ m ^ 2 := by nlinarith
        have h2 : m ^ 2 * 20 ≤ m ^ 3 := by nlinarith
        have h3 : m ^ 3 * 20 ≤ m ^ 4 := by nlinarith
        have hstep : (m + 1) ^ 4 ≤ 4 * m ^ 4 := by
          have hexp : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
          nlinarith
        calc (m + 1) ^ 4 ≤ 4 * m ^ 4 := hstep
          _ ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 ih
          _ = 4 ^ (m + 1) := by rw [pow_succ, mul_comm]
    exact_mod_cast hpow2 n hn20
  have hlog_le : Real.log (k : ℝ) ≤ 2 * (n : ℝ) := by
    dsimp only [k]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      show Real.log 4 = 2 * Real.log 2 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl]
    nlinarith [log_two_le_one_nl]
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by
    have : 1 ≤ 4 ^ n := one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 4)
    exact_mod_cast this)
  let B : ℕ := 25
  let C₁ : ℝ := 512 * (Real.log (k : ℝ)) ^ 2 + 2048
  let C₂ : ℝ := 32 * (k : ℝ)
  have hC₁_le : (B : ℝ) * C₁ ≤ (c / 4) * ((k : ℝ) / (n : ℝ)) := by
    have hC₁_n : C₁ ≤ 4096 * (n : ℝ) ^ 2 := by
      have hsq : (Real.log (k : ℝ)) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      dsimp only [C₁]; nlinarith
    have h225 : (2 : ℝ) ^ (25 : ℕ) ≤ c * (n : ℝ) := by
      have := (div_le_iff₀ hc).mp hn_c; linarith
    have h4 : (2 : ℝ) ^ (25 : ℕ) * (n : ℝ) ^ 3 ≤ c * (k : ℝ) := by
      calc (2 : ℝ) ^ (25 : ℕ) * (n : ℝ) ^ 3
          ≤ (c * (n : ℝ)) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h225 (by positivity)
        _ = c * (n : ℝ) ^ 4 := by ring
        _ ≤ c * (k : ℝ) := mul_le_mul_of_nonneg_left hn4_le_k hc.le
    rw [mul_div_assoc', le_div_iff₀ hn_pos]
    have hB25 : (B : ℝ) = 25 := by norm_num [B]
    have hconst : 25 * (4096 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) / 4 := by norm_num
    calc (B : ℝ) * C₁ * (n : ℝ)
        ≤ 25 * (4096 * (n : ℝ) ^ 2) * (n : ℝ) := by
          rw [hB25]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hC₁_n (by norm_num)) hn_pos.le
      _ = (25 * 4096) * (n : ℝ) ^ 3 := by ring
      _ ≤ ((2 : ℝ) ^ (25 : ℕ) / 4) * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = (1 / 4 : ℝ) * ((2 : ℝ) ^ (25 : ℕ) * (n : ℝ) ^ 3) := by ring
      _ ≤ (1 / 4 : ℝ) * (c * (k : ℝ)) := mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ = (c / 4) * (k : ℝ) := by ring
  let ε : ℝ := min (1 / 2) ((c / 4) * ((k : ℝ) / (n : ℝ)) / ((B : ℝ) * (C₂ + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let N₀ : ℕ := Nat.ceil (C₁ / ε ^ 2 + C₂ / ε)
  let M : ℕ := B * N₀
  let alg : AdaptiveQuantumAlgorithm n M (Fin M → Fin n → Fin 4) :=
    nonAdaptiveBellAlgorithm n M (fun v => PMF.pure v)
  have hest : IsPauliEntropyEstimator alg
      (medianPluginEntropy (α := Fin n → Fin 4) N₀ B M le_rfl) ε (1 / 8) := by
    rw [isPauliEntropyEstimator_iff]
    intro P
    have hout : alg.outputDist P = iid P M := by
      dsimp only [alg]; rw [nonAdaptiveBellAlgorithm_outputDist, PMF.bind_pure]
    rw [hout]
    have hcard : Fintype.card (Fin n → Fin 4) = k := by simp [k]
    have hN₀_ge : (512 * (Real.log (Fintype.card (Fin n → Fin 4) : ℝ)) ^ 2 + 2048) / ε ^ 2 +
        32 * (Fintype.card (Fin n → Fin 4) : ℝ) / ε ≤ (N₀ : ℝ) := by
      rw [hcard]; exact Nat.le_ceil _
    have hfail := medianPluginEntropy_failure_le (α := Fin n → Fin 4) (N₀ := N₀) (B := B)
      (N := M) (by omega : 1 ≤ B) le_rfl hε0 hN₀_ge
    rw [isEntropyEstimator_iff] at hfail
    refine (hfail P).trans ?_
    have h25 : (8 : ℝ) ≤ Real.exp ((B : ℝ) / 8) := by
      have h3 : (3 : ℝ) ≤ (B : ℝ) / 8 := by norm_num [B]
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp ((B : ℝ) / 8) := Real.exp_le_exp.mpr h3
    rw [show -(B : ℝ) / 8 = -((B : ℝ) / 8) by ring, Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 8) h25
    linarith [show (8 : ℝ)⁻¹ = 1 / 8 by norm_num]
  have hlb := hbound n hn_n₀ ε hε0 hε1 M ⟨_, inferInstance, alg, _, hest⟩
  have hN₀_lt : (N₀ : ℝ) < C₁ / ε ^ 2 + C₂ / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM_lt : (M : ℝ) < (B : ℝ) * (C₁ / ε ^ 2) + (B : ℝ) * (C₂ + 1) / ε := by
    have hM_eq : (M : ℝ) = (B : ℝ) * (N₀ : ℝ) := by dsimp only [M]; push_cast; rfl
    have h1_le : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1.le
    have hB_pos : (0 : ℝ) < (B : ℝ) := by norm_num [B]
    have h1 : (B : ℝ) * (N₀ : ℝ) < (B : ℝ) * (C₁ / ε ^ 2 + C₂ / ε + 1) :=
      mul_lt_mul_of_pos_left hN₀_lt hB_pos
    have h2 : (B : ℝ) * (C₁ / ε ^ 2 + C₂ / ε + 1) ≤
        (B : ℝ) * (C₁ / ε ^ 2) + (B : ℝ) * (C₂ + 1) / ε := by
      have heq : (B : ℝ) * (C₂ + 1) / ε = (B : ℝ) * (C₂ / ε) + (B : ℝ) * (1 / ε) := by ring
      rw [heq]; nlinarith [h1_le]
    rw [hM_eq]; linarith only [h1, h2]
  have hterm1 : (B : ℝ) * (C₁ / ε ^ 2) ≤ (c / 4) * ((k : ℝ) / ((n : ℝ) * ε ^ 2)) := by
    rw [show (B : ℝ) * (C₁ / ε ^ 2) = ((B : ℝ) * C₁) / ε ^ 2 by ring,
      show (c / 4) * ((k : ℝ) / ((n : ℝ) * ε ^ 2)) = ((c / 4) * ((k : ℝ) / (n : ℝ))) / ε ^ 2 by
        ring]
    exact div_le_div_of_nonneg_right hC₁_le (sq_nonneg ε)
  have hterm2 : (B : ℝ) * (C₂ + 1) / ε ≤ (c / 4) * ((k : ℝ) / ((n : ℝ) * ε ^ 2)) := by
    have hε_le : ε ≤ (c / 4) * ((k : ℝ) / (n : ℝ)) / ((B : ℝ) * (C₂ + 1)) := min_le_right _ _
    have hmul : (B : ℝ) * (C₂ + 1) * ε ≤ (c / 4) * ((k : ℝ) / (n : ℝ)) := by
      have := (le_div_iff₀ (by positivity : 0 < (B : ℝ) * (C₂ + 1))).mp hε_le
      linarith
    rw [show (c / 4) * ((k : ℝ) / ((n : ℝ) * ε ^ 2)) =
      ((c / 4) * ((k : ℝ) / (n : ℝ))) / ε ^ 2 by ring,
      div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]
    have h1 := mul_le_mul_of_nonneg_right hmul hε0.le
    nlinarith
  have hpos_rhs : 0 < c * ((k : ℝ) / ((n : ℝ) * ε ^ 2)) := by positivity
  linarith

end

end Papers.arxiv_2403_09033
