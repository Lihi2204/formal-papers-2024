module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roman Vershynin, "Are most Boolean functions determined by low frequencies?", arXiv:2401.13143,
https://arxiv.org/abs/2401.13143 (2024-01-23). Original paper copyright (c) 2024 Roman
Vershynin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2401_13143.Sampling
public import Papers.arxiv_2401_13143.SignPatterns

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Intended-Domain Non-Vacuity Witnesses and Statement-Discrepancy Counterexamples

Concrete intended-domain non-vacuity witnesses and formal Lean counterexamples for the four
statement discrepancies documented in `README.md#formalization-notes` for Roman Vershynin,
"Are most Boolean functions determined by low frequencies?" (`arXiv:2401.13143`):

1. **Intended-domain non-vacuity witnesses (`Fin 3` and sampling at `k = 2`)**:
   - `BooleanCube.nonUniqueSubset_witness_fin_three`: constructs the $4$-element parity-even subset
     $S \subseteq \{0, 1\}^3$, its $\pm 1$ indicator $f$ agreeing with
     `signPattern (walshVec {0, 1, 2}).ofLp` and `walshVec {0, 1, 2} ∈ lowFreqOrthSubspace 3 1`,
     and the explicit uniform PMF `ν` on `Fin 3 → Bool` satisfying
     `SameMarginalsUpTo 1 (uniformFinsetPMF S hS) ν`,
     `∀ θ, 0 < (ν θ).toReal ∧ (ν θ).toReal < (S.card : ℝ)⁻¹`, `IsNonUniqueSubset 1 S`, and
     `IsNonUniqueBoolFun 1 f`.
   - `BooleanCube.nonUniqueSubset_witness_p3_d1_of_signPatterns`: derives a $4$-element
     non-unique subset witness directly from `BooleanCube.signPatterns_witness_p3_d1`.
   - `BooleanCube.sampling_joint_witness_fin_two` and
     `BooleanCube.sampling_joint_witness_fin_two_concrete`: exhibit genuine joint realizations of
     all hypotheses and conclusions of `BooleanCube.sampling_with_selectors` and
     `BooleanCube.sampling_without_replacement` at `k = 2, K = N` (for arbitrary threshold `C : ℝ`
     and concretely at `K = N = 2 * 10 ^ 8` with `C = 30000000`) by repeating the `±1` Hadamard
     frame on `Fin 2`.

2. **Compiling Lean counterexamples for `README.md#formalization-notes`**:
   - **Erratum 1 (`BooleanCube.erratum_exception_count_gt_two_pow`)**: disproves the Section 1.1
     prose claim (`nonuniqueness-final.tex`, line 145) of at most $2^{c 2^p}$ exceptional subsets
     for an absolute constant $c \in (0, 1)$ at $d = \lfloor 0.49 p \rfloor$, showing that for
     every $c < 1$ and all sufficiently large $p$, every nonempty subset $S$ disjoint from the
     codimension-$d$ subcube $C' = \{\theta \mid \forall j < d,\, \theta_j = \mathrm{true}\}$ fails
     both `IsNonUniqueSubset d` and `IsNonUniqueBoolFun d`, yielding strictly more than
     $2^{c 2^p}$ exceptional subsets and Boolean functions.
   - **Erratum 2 (`BooleanCube.erratum_selectors_false_at_k_one`)**: disproves Theorem
     `\label{thm: sampling with selectors}` (`nonuniqueness-final.tex`, lines 307–320) without
     the hypothesis `2 ≤ k`, constructing an explicit $k = 1, K = 2, N = 1$ realization under
     independent fair Bernoulli selectors whose good-event probability is `1 / 2 < 3 / 4`.
   - **Erratum 3 (`BooleanCube.erratum_resilience_zero_b_trivial`)**: exhibits the zero-vector
     triviality in Lemma `\label{lem: resilience necessary}` (`nonuniqueness-final.tex`,
     lines 535–542) and its Section 3.5 strict-positivity inference (line 626) when $b \ne 0$
     (or $\langle w(\theta_0), b \rangle = 1$) is omitted.
   - **Erratum 4 (`BooleanCube.erratum_not_resilient_hereditary`,
     `BooleanCube.sum_projEval_eq_zero`, `BooleanCube.not_isResilient_univ_erase_projEval`)**:
     disproves the Section 3.5 prose claim that subsets of resilient sets are resilient
     (`nonuniqueness-final.tex`, line 601), both on the paper's actual projected evaluation vectors
     `projEval (p := 2) (d := 0)` (`d < p`, where `Finset.univ` is resilient while its $3$-element
     subset `Finset.univ.erase (fun _ ↦ false)` fails resilience) and on the $3$-vector system
     `HyperplaneArrangement.not_isResilient_subset_fin_two`.

## Main declarations

- `BooleanCube.nonUniqueSubset_witness_fin_three`,
  `BooleanCube.nonUniqueSubset_witness_p3_d1_of_signPatterns`,
  `BooleanCube.sampling_joint_witness_fin_two`,
  `BooleanCube.sampling_joint_witness_fin_two_concrete`.
- `BooleanCube.erratum_exception_count_gt_two_pow`,
  `BooleanCube.erratum_selectors_false_at_k_one`,
  `BooleanCube.erratum_resilience_zero_b_trivial`,
  `BooleanCube.sum_projEval_eq_zero`,
  `BooleanCube.not_isResilient_univ_erase_projEval`,
  `BooleanCube.erratum_not_resilient_hereditary`.

## Source correspondence

All references are to `nonuniqueness-final.tex`:
- Section 1.1 (`Uniqueness of Boolean data`, lines 125–153):
  `BooleanCube.nonUniqueSubset_witness_fin_three`,
  `BooleanCube.nonUniqueSubset_witness_p3_d1_of_signPatterns`,
  `BooleanCube.erratum_exception_count_gt_two_pow`.
- Section 2.2 (`\label{thm: sampling with selectors}` and
  `\label{thm: sampling without replacement}`, lines 307–379):
  `BooleanCube.sampling_joint_witness_fin_two`,
  `BooleanCube.sampling_joint_witness_fin_two_concrete`,
  `BooleanCube.erratum_selectors_false_at_k_one`.
- Section 3.3 and Section 3.5 (`\label{lem: resilience necessary}`, lines 535–542, and
  `\label{s: completion}`, lines 600–632):
  `BooleanCube.erratum_resilience_zero_b_trivial`,
  `BooleanCube.sum_projEval_eq_zero`,
  `BooleanCube.not_isResilient_univ_erase_projEval`,
  `BooleanCube.erratum_not_resilient_hereditary`.

## Formalization Notes

All four statement discrepancies between `nonuniqueness-final.tex`
and the formalized theorems are proved explicitly in this file
(`erratum_exception_count_gt_two_pow`, `erratum_selectors_false_at_k_one`,
`erratum_resilience_zero_b_trivial`, and `erratum_not_resilient_hereditary`).
-/

@[expose] public section

noncomputable section

namespace BooleanCube

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder
  RealInnerProductSpace

private lemma sum_instFintypeBoolCube_eq' {p : ℕ} (g : (Fin p → Bool) → ℝ) :
    @Finset.sum (Fin p → Bool) ℝ _
      (@Finset.univ (Fin p → Bool) BooleanFunction.instFintypeBoolCube) g =
      @Finset.sum (Fin p → Bool) ℝ _ (@Finset.univ (Fin p → Bool) Pi.instFintype) g := by
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp [@Finset.mem_univ _ BooleanFunction.instFintypeBoolCube,
    @Finset.mem_univ _ Pi.instFintype]

/-! ### 1. Intended-Domain Non-Vacuity Witnesses (`Fin 3` and Sampling at `k = 2`) -/

section NonVacuityWitnesses

/-- Non-vacuity witness on `Fin 3 → Bool`: the $4$-element parity-even subset $S$, its $\pm 1$
indicator $f$ agreeing with `walshVec {0, 1, 2} ∈ lowFreqOrthSubspace 3 1` and its sign pattern,
and the explicit uniform PMF `ν` on `Fin 3 → Bool` satisfy `SameMarginalsUpTo 1`, the strict point
bounds `0 < (ν θ).toReal < (S.card : ℝ)⁻¹`, `IsNonUniqueSubset 1 S`, and
`IsNonUniqueBoolFun 1 f`. -/
theorem nonUniqueSubset_witness_fin_three :
    let S : Finset (Fin 3 → Bool) :=
      Finset.univ.filter fun θ ↦ Bool.xor (Bool.xor (θ 0) (θ 1)) (θ 2) = false
    let f : (Fin 3 → Bool) → ℝ := fun θ ↦ if θ ∈ S then 1 else -1
    let ν : PMF (Fin 3 → Bool) := uniformFinsetPMF Finset.univ Finset.univ_nonempty
    let h : EuclideanSpace ℝ (Fin 3 → Bool) := walshVec ({0, 1, 2} : Finset (Fin 3))
    S.card = 4 ∧
    S.Nonempty ∧
    (∀ hS : S.Nonempty, SameMarginalsUpTo 1 (uniformFinsetPMF S hS) ν) ∧
    (∀ θ : Fin 3 → Bool, 0 < (ν θ).toReal ∧ (ν θ).toReal < (S.card : ℝ)⁻¹) ∧
    IsNonUniqueSubset 1 S ∧
    IsNonUniqueBoolFun 1 f ∧
    h ∈ lowFreqOrthSubspace 3 1 ∧
    f = signPattern h.ofLp := by
  intro S f ν h
  have hS_card : S.card = 4 := by decide
  have hS_ne : S.Nonempty := ⟨fun _ ↦ false, by decide⟩
  have huniv_eq : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  have hh_mem : h ∈ lowFreqOrthSubspace 3 1 := by
    rw [mem_lowFreqOrthSubspace_iff]
    intro J hJ
    have hne : ({0, 1, 2} : Finset (Fin 3)) ≠ J := fun hEq ↦ by
      have hcard := congrArg Finset.card hEq
      simp at hcard
      omega
    have h_ofLp : h.ofLp = BooleanFunction.walshChar {0, 1, 2} := by
      ext θ
      exact walshVec_apply {0, 1, 2} θ
    rw [h_ofLp, BooleanFunction.fourierCoeff_walshChar]
    simp [hne]
  have hf_eq_walsh : f = BooleanFunction.walshChar {0, 1, 2} := by
    ext θ
    dsimp only [f, S]
    rw [BooleanFunction.walshChar_def, huniv_eq, Fin.prod_univ_three]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases h0 : θ 0 <;> cases h1 : θ 1 <;> cases h2 : θ 2 <;>
      norm_num [CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]
  have hf_eq_sign : f = signPattern h.ofLp := by
    ext θ
    have hw : h.ofLp θ = BooleanFunction.walshChar {0, 1, 2} θ := walshVec_apply {0, 1, 2} θ
    rw [hf_eq_walsh, signPattern_apply, hw, BooleanFunction.walshChar_def, huniv_eq,
      Fin.prod_univ_three]
    cases h0 : θ 0 <;> cases h1 : θ 1 <;> cases h2 : θ 2 <;>
      norm_num [CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]
  have hf_nonuniq : IsNonUniqueBoolFun 1 f := by
    rw [hf_eq_sign]
    refine isNonUniqueBoolFun_signPattern_of_ne_zero hh_mem fun θ ↦ ?_
    have hw : h.ofLp θ = BooleanFunction.walshChar {0, 1, 2} θ := walshVec_apply {0, 1, 2} θ
    rw [hw]
    intro h0
    have hsq := BooleanFunction.walshChar_sq ({0, 1, 2} : Finset (Fin 3)) θ
    rw [h0] at hsq
    norm_num at hsq
  have hS_nonuniq : IsNonUniqueSubset 1 S :=
    isNonUniqueSubset_of_isNonUniqueBoolFun hS_ne hf_nonuniq
  have hfreq0 : SameFreqUpTo 1 f 0 := by
    rw [sameFreqUpTo_iff]
    intro J hJ
    have hne : ({0, 1, 2} : Finset (Fin 3)) ≠ J := fun hEq ↦ by
      have hcard := congrArg Finset.card hEq
      simp at hcard
      omega
    rw [hf_eq_walsh, BooleanFunction.fourierCoeff_walshChar, BooleanFunction.fourierCoeff_zero]
    simp [hne]
  have hmarg_fun : SameFunMarginalsUpTo 1 f 0 :=
    (sameFunMarginalsUpTo_iff_sameFreqUpTo f 0).mpr hfreq0
  have hcard8 : (Finset.univ : Finset (Fin 3 → Bool)).card = 8 := by decide
  have hmarg : ∀ hS : S.Nonempty, SameMarginalsUpTo 1 (uniformFinsetPMF S hS) ν := fun hS ↦ by
    rw [sameMarginalsUpTo_iff]
    intro J hJ
    ext τ
    rw [marginalPMF_apply, marginalPMF_apply]
    let fib : Finset (Fin 3 → Bool) :=
      Finset.univ.filter fun θ : Fin 3 → Bool ↦ J.restrict θ = τ
    have hfib_sum : ∑ θ ∈ fib, f θ = 0 := by
      simpa [fib] using (sameFunMarginalsUpTo_iff.mp hmarg_fun) J τ hJ
    have hsum_real : ∑ θ ∈ fib, (f θ + 1) / (2 * (S.card : ℝ)) =
        ∑ _ ∈ fib, (1 / 8 : ℝ) := by
      calc
        ∑ θ ∈ fib, (f θ + 1) / (2 * (S.card : ℝ))
            = ((∑ θ ∈ fib, f θ) + ∑ _ ∈ fib, (1 : ℝ)) / (2 * (S.card : ℝ)) := by
              rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ = (0 + ∑ _ ∈ fib, (1 : ℝ)) / (2 * (4 : ℝ)) := by rw [hfib_sum, hS_card]; norm_num
        _ = ∑ _ ∈ fib, (1 / 8 : ℝ) := by
              rw [zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
                Finset.sum_const, nsmul_eq_mul]
              ring
    have hlhs : ∑ θ ∈ fib, uniformFinsetPMF S hS θ =
        ENNReal.ofReal (∑ θ ∈ fib, (f θ + 1) / (2 * (S.card : ℝ))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun θ _ ↦ by
        dsimp only [f]; split_ifs <;> positivity]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [uniformFinsetPMF_apply]
      dsimp only [f]
      by_cases hθ : θ ∈ S
      · have hval : ((1 : ℝ) + 1) / (2 * (S.card : ℝ)) = (S.card : ℝ)⁻¹ := by
          have hc : (S.card : ℝ) ≠ 0 := by rw [hS_card]; norm_num
          field_simp [hc]
          ring
        simp [hθ, hval, ENNReal.ofReal_inv_of_pos (by rw [hS_card]; norm_num : (0 : ℝ) < S.card)]
      · simp [hθ]
    have hrhs : ∑ θ ∈ fib, ν θ = ENNReal.ofReal (∑ _ ∈ fib, (1 / 8 : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      simp [ν, uniformFinsetPMF_apply, hcard8, ENNReal.ofReal_inv_of_pos]
    rw [hlhs, hrhs, hsum_real]
  have hbounds : ∀ θ : Fin 3 → Bool, 0 < (ν θ).toReal ∧ (ν θ).toReal < (S.card : ℝ)⁻¹ :=
    fun θ ↦ by
      have hval : (ν θ).toReal = 1 / 8 := by
        rw [uniformFinsetPMF_toReal_apply]
        simp [hcard8]
      rw [hval, hS_card]
      norm_num
  exact ⟨hS_card, hS_ne, hmarg, hbounds, hS_nonuniq, hf_nonuniq, hh_mem, hf_eq_sign⟩

/-- Connection from `BooleanCube.signPatterns_witness_p3_d1` to subset non-uniqueness on
`Fin 3 → Bool`: the $4$-element subset `{θ | Bool.xor (θ 0) (θ 1) = false}` realizes the
sign pattern of `walshVec {0, 1}` from `signPatterns_witness_p3_d1` and is non-unique for
$1$-dimensional marginals (`IsNonUniqueSubset 1`). -/
theorem nonUniqueSubset_witness_p3_d1_of_signPatterns :
    let S : Finset (Fin 3 → Bool) :=
      Finset.univ.filter fun θ ↦ Bool.xor (θ 0) (θ 1) = false
    let h : EuclideanSpace ℝ (Fin 3 → Bool) := walshVec ({0, 1} : Finset (Fin 3))
    S.card = 4 ∧
    S.Nonempty ∧
    (fun θ ↦ if θ ∈ S then (1 : ℝ) else -1) = signPattern h.ofLp ∧
    IsNonUniqueBoolFun 1 (signPattern h.ofLp) ∧
    IsNonUniqueSubset 1 S := by
  intro S h
  have hw := signPatterns_witness_p3_d1
  have hS_card : S.card = 4 := by decide
  have hS_ne : S.Nonempty := ⟨fun _ ↦ false, by decide⟩
  have hind : (fun θ : Fin 3 → Bool ↦ if θ ∈ S then (1 : ℝ) else -1) = signPattern h.ofLp := by
    ext θ
    have hval : h.ofLp θ = BooleanFunction.walshChar {0, 1} θ := walshVec_apply {0, 1} θ
    rw [signPattern_apply, hval, BooleanFunction.walshChar_def,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    dsimp only [S]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases h0 : θ 0 <;> cases h1 : θ 1 <;>
      norm_num [CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]
  have hf : IsNonUniqueBoolFun 1 (signPattern h.ofLp) := hw.2.2.2.2
  have hS : IsNonUniqueSubset 1 S := by
    refine isNonUniqueSubset_of_isNonUniqueBoolFun hS_ne ?_
    rwa [hind]
  exact ⟨hS_card, hS_ne, hind, hf, hS⟩

private lemma two_mul_nat_pos_ne_zero {m : ℕ} (hm : 0 < m) : ((2 * m : ℕ) : ℝ) ≠ 0 := by
  exact_mod_cast (by omega : 2 * m ≠ 0)

private lemma hadamard_finTwo_frame_props :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    outerProd x₀ + outerProd x₁ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ‖x₀‖ ≤ 10 * Real.sqrt 2 ∧
    ‖x₁‖ ≤ 10 * Real.sqrt 2 := by
  intro x₀ x₁
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [x₀, x₁, outerProd_apply] <;> norm_num
  · have hsq : ‖x₀‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [x₀, Fin.sum_univ_two]
      norm_num
    have hnorm : ‖x₀‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg x₀), hsq]
    linarith [Real.sqrt_nonneg 2]
  · have hsq : ‖x₁‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [x₁, Fin.sum_univ_two]
      norm_num
    have hnorm : ‖x₁‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg x₁), hsq]
    linarith [Real.sqrt_nonneg 2]

private lemma repeated_hadamard_iso {m : ℕ} (hm : 0 < m) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let x : Fin (2 * m) → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i.1 % 2 = 0 then x₀ else x₁
    ((2 * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 * m), outerProd (x i) = 1 ∧
    ∀ i : Fin (2 * m), ‖x i‖ ≤ 10 * Real.sqrt 2 := by
  intro x₀ x₁ x
  obtain ⟨hsum2, hx₀_norm, hx₁_norm⟩ := hadamard_finTwo_frame_props
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
      left_inv := fun p ↦ by ext <;> simp <;> omega
      right_inv := fun i ↦ by ext; simp; omega }
  have hsum_eq : ∑ i : Fin (2 * m), outerProd (x i) =
      ((2 * m : ℕ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← Fintype.sum_equiv e (fun p ↦ outerProd (x (e p))) (fun i ↦ outerProd (x i))
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ q : Fin m,
        ∑ r : Fin 2, outerProd (x (e (q, r))) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro q
      rw [Fin.sum_univ_two]
      have h0 : x (e (q, 0)) = x₀ := by simp [x, e]
      have h1 : x (e (q, 1)) = x₁ := by
        have hmod : (2 * q.1 + 1) % 2 ≠ 0 := by omega
        simp [x, e]
      rw [h0, h1, hsum2]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul, Nat.cast_ofNat, mul_comm (m : ℝ) 2]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [hsum_eq, smul_smul, inv_mul_cancel₀ (two_mul_nat_pos_ne_zero hm), one_smul]
  · dsimp only [x]
    split_ifs
    · exact hx₀_norm
    · exact hx₁_norm

private lemma iIndepFun_const_dirac (K : ℕ) (c : ℝ) :
    ProbabilityTheory.iIndepFun (fun (_ : Fin K) (_ : Unit) ↦ c) (Measure.dirac ()) := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hc : ∀ i ∈ S, c ∈ sets i
  · have hinter : (⋂ i ∈ S, (fun _ : Unit ↦ c) ⁻¹' sets i) = Set.univ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
      exact fun i hi ↦ hc i hi
    have hterm : ∀ i ∈ S, (Measure.dirac () : Measure Unit) ((fun _ : Unit ↦ c) ⁻¹' sets i) = 1 :=
      fun i hi ↦ by
        have hpre : (fun _ : Unit ↦ c) ⁻¹' sets i = Set.univ := by
          ext ω; simp [hc i hi]
        rw [hpre, measure_univ]
    rw [hinter, measure_univ, Finset.prod_eq_one hterm]
  · push Not at hc
    obtain ⟨i₀, hi₀, hnot⟩ := hc
    have hinter : (⋂ i ∈ S, (fun _ : Unit ↦ c) ⁻¹' sets i) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i₀, hi₀, hnot⟩
    have hi₀_zero :
        (Measure.dirac () : Measure Unit) ((fun _ : Unit ↦ c) ⁻¹' sets i₀) = 0 := by
      have hpre : (fun _ : Unit ↦ c) ⁻¹' sets i₀ = ∅ := by
        ext ω; simp [hnot]
      rw [hpre, measure_empty]
    rw [hinter, measure_empty, Finset.prod_eq_zero hi₀ hi₀_zero]

private lemma isUniformFintype_univ_dirac (K : ℕ) :
    let I : Unit → {s : Finset (Fin K) // s.card = K} :=
      fun _ ↦ ⟨Finset.univ, by simp⟩
    ProbabilityTheory.IsUniformFintype I (Measure.dirac ()) := by
  intro I
  have hsub : Subsingleton {s : Finset (Fin K) // s.card = K} := ⟨fun s₁ s₂ ↦ by
    apply Subtype.ext
    rw [Finset.eq_univ_of_card s₁.1 (by simpa using s₁.2),
      Finset.eq_univ_of_card s₂.1 (by simpa using s₂.2)]⟩
  have hcard1 : Fintype.card {s : Finset (Fin K) // s.card = K} = 1 := by
    have : Unique {s : Finset (Fin K) // s.card = K} :=
      { default := ⟨Finset.univ, by simp⟩
        uniq := fun _ ↦ Subsingleton.elim _ _ }
    exact Fintype.card_unique
  rw [ProbabilityTheory.isUniformFintype_iff]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · have hpre : I ⁻¹' {a} = Set.univ := by
      ext ω
      simp [Subsingleton.elim (I ω) a]
    rw [hpre]
    exact MeasurableSet.univ
  · have hpre : I ⁻¹' {a} = Set.univ := by
      ext ω
      simp [Subsingleton.elim (I ω) a]
    rw [hpre, measure_univ, hcard1]
    simp

private lemma loewner_sandwich_one {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε) :
    (1 - ε) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ 1 ∧
    (1 : Matrix (Fin k) (Fin k) ℝ) ≤ (1 + ε) • 1 := by
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  rw [← isSymm_norm_sub_one_le_iff_loewner Matrix.isSymm_one ε, sub_self, norm_zero]
  exact hε

private lemma sampling_joint_realization_of_pos (m : ℕ) (hm : 0 < m) :
    let x : Fin (2 * m) → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i.1 % 2 = 0 then WithLp.toLp 2 ![1, 1] else WithLp.toLp 2 ![1, -1]
    let δ : Fin (2 * m) → Unit → ℝ := fun _ _ ↦ 1
    let I : Unit → {s : Finset (Fin (2 * m)) // s.card = 2 * m} :=
      fun _ ↦ ⟨Finset.univ, by simp⟩
    let μ : Measure Unit := Measure.dirac ()
    ((2 * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 * m), outerProd (x i) = 1 ∧
    (∀ i : Fin (2 * m), ‖x i‖ ≤ 10 * Real.sqrt 2) ∧
    ProbabilityTheory.iIndepFun δ μ ∧
    (∀ i : Fin (2 * m), AEMeasurable (δ i) μ) ∧
    (∀ i : Fin (2 * m), ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1) ∧
    (∀ i : Fin (2 * m), ∫ ω, δ i ω ∂μ = ((2 * m : ℕ) : ℝ) / (2 * m : ℕ)) ∧
    ProbabilityTheory.IsUniformFintype I μ ∧
    μ.real {ω |
      (0.99 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        ((2 * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 * m), δ i ω • outerProd (x i) ∧
      ((2 * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 * m), δ i ω • outerProd (x i) ≤
        (1.01 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)} = 1 ∧
    μ.real {ω |
      (0.9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        ((2 * m : ℕ) : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ∧
      ((2 * m : ℕ) : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ≤
        (1.1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)} = 1 := by
  intro x δ I μ
  obtain ⟨hx_iso, hx_norm⟩ := repeated_hadamard_iso hm
  have hK_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := two_mul_nat_pos_ne_zero hm
  have hδ_ind : ProbabilityTheory.iIndepFun δ μ := iIndepFun_const_dirac (2 * m) 1
  have hδ_meas : ∀ i : Fin (2 * m), AEMeasurable (δ i) μ := fun _ ↦ aemeasurable_const
  have hδ_01 : ∀ i : Fin (2 * m), ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1 :=
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Or.inr rfl
  have hδ_mean : ∀ i : Fin (2 * m), ∫ ω, δ i ω ∂μ = ((2 * m : ℕ) : ℝ) / (2 * m : ℕ) :=
    fun _ ↦ by
      simp only [δ, μ, integral_const, probReal_univ, one_smul]
      exact (div_self hK_ne).symm
  have hI_unif : ProbabilityTheory.IsUniformFintype I μ := isUniformFintype_univ_dirac (2 * m)
  have hs1 : (0.99 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ (1.01 : ℝ) • 1 := by
    have hl := loewner_sandwich_one (k := 2) (by decide) (by norm_num : (0 : ℝ) ≤ 0.01)
    rwa [show (1 : ℝ) - 0.01 = 0.99 by norm_num, show (1 : ℝ) + 0.01 = 1.01 by norm_num] at hl
  have hs2 : (0.9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ (1.1 : ℝ) • 1 := by
    have hl := loewner_sandwich_one (k := 2) (by decide) (by norm_num : (0 : ℝ) ≤ 0.1)
    rwa [show (1 : ℝ) - 0.1 = 0.9 by norm_num, show (1 : ℝ) + 0.1 = 1.1 by norm_num] at hl
  have hG1 : {ω : Unit |
      (0.99 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        ((2 * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 * m), δ i ω • outerProd (x i) ∧
      ((2 * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 * m), δ i ω • outerProd (x i) ≤
        (1.01 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)} = Set.univ := by
    ext ω
    have hmat : ((2 * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 * m), δ i ω • outerProd (x i) = 1 := by
      change ((2 * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 * m), (1 : ℝ) • outerProd (x i) = 1
      simp_rw [one_smul]
      exact hx_iso
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [hmat]
    exact hs1
  have hG2 : {ω : Unit |
      (0.9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        ((2 * m : ℕ) : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ∧
      ((2 * m : ℕ) : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ≤
        (1.1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)} = Set.univ := by
    ext ω
    have hmat : ((2 * m : ℕ) : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) = 1 := by
      change ((2 * m : ℕ) : ℝ)⁻¹ • ∑ i ∈ (Finset.univ : Finset (Fin (2 * m))),
        outerProd (x i) = 1
      exact hx_iso
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [hmat]
    exact hs2
  exact ⟨hx_iso, hx_norm, hδ_ind, hδ_meas, hδ_01, hδ_mean, hI_unif,
    by rw [hG1, probReal_univ], by rw [hG2, probReal_univ]⟩

/-- Intended-domain joint non-vacuity witness at `k = 2` for arbitrary threshold `C : ℝ`:
repeating the `±1` Hadamard frame `K = N = 2 * m` times with `m = ⌈max C 1 * log 2⌉ + 1` on
`Ω = Unit` under `Measure.dirac ()` satisfies every hypothesis and conclusion of both
`BooleanCube.sampling_with_selectors` and `BooleanCube.sampling_without_replacement` at
`k = 2, K = N` (in particular for the existential thresholds of both theorems). -/
theorem sampling_joint_witness_fin_two (C : ℝ) :
    let m : ℕ := Nat.ceil (max C 1 * Real.log 2) + 1
    let K : ℕ := 2 * m
    let N : ℕ := K
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let x : Fin K → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i.1 % 2 = 0 then x₀ else x₁
    let δ : Fin K → Unit → ℝ := fun _ _ ↦ 1
    let μ : Measure Unit := Measure.dirac ()
    let I : Unit → {s : Finset (Fin K) // s.card = N} :=
      fun _ ↦ ⟨Finset.univ, by simp [N, K]⟩
    let G₁ : Set Unit := {ω |
      (0.99 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        (N : ℝ)⁻¹ • ∑ i : Fin K, δ i ω • outerProd (x i) ∧
      (N : ℝ)⁻¹ • ∑ i : Fin K, δ i ω • outerProd (x i) ≤
        (1.01 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)}
    let G₂ : Set Unit := {ω |
      (0.9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        (N : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ∧
      (N : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ≤
        (1.1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)}
    2 ≤ (2 : ℕ) ∧ N ≤ K ∧ C * 2 * Real.log 2 ≤ N ∧
    ((K : ℝ)⁻¹ • ∑ i : Fin K, outerProd (x i) = 1) ∧
    (∀ i : Fin K, ‖x i‖ ≤ 10 * Real.sqrt 2) ∧
    ProbabilityTheory.iIndepFun δ μ ∧
    (∀ i : Fin K, AEMeasurable (δ i) μ) ∧
    (∀ i : Fin K, ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1) ∧
    (∀ i : Fin K, ∫ ω, δ i ω ∂μ = (N : ℝ) / K) ∧
    ProbabilityTheory.IsUniformFintype I μ ∧
    1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-10 : ℤ) ≤ μ.real G₁ ∧
    1 - (2 : ℝ) ^ (-10 : ℤ) ≤ μ.real G₂ := by
  intro m K N x₀ x₁ x δ μ I G₁ G₂
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := sampling_joint_realization_of_pos m hm
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hC_le : C * 2 * Real.log 2 ≤ N := by
    have hceil : max C 1 * Real.log 2 ≤ (m : ℝ) := by
      have hc := Nat.le_ceil (max C 1 * Real.log 2)
      have hm_ge : (Nat.ceil (max C 1 * Real.log 2) : ℝ) ≤ m := by exact_mod_cast Nat.le_succ _
      exact hc.trans hm_ge
    have hle : C * Real.log 2 ≤ max C 1 * Real.log 2 :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) hlog2
    have hN : (N : ℝ) = 2 * (m : ℝ) := by dsimp only [N, K]; push_cast; ring
    rw [hN]
    linarith [hle.trans hceil]
  have hp1 : 1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-10 : ℤ) ≤ μ.real G₁ := by
    rw [show μ.real G₁ = 1 from h8]
    have hpos : 0 ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-10 : ℤ) := by positivity
    linarith
  have hp2 : 1 - (2 : ℝ) ^ (-10 : ℤ) ≤ μ.real G₂ := by
    rw [show μ.real G₂ = 1 from h9]
    have hpos : 0 ≤ (2 : ℝ) ^ (-10 : ℤ) := by positivity
    linarith
  exact ⟨le_rfl, le_rfl, hC_le, h1, h2, h3, h4, h5, h6, h7, hp1, hp2⟩

/-- Concrete intended-domain joint realization at `k = 2`, `K = N = 2 * 10 ^ 8`, and
`C = 30000000` (the explicit constant used in `BooleanCube.sampling_with_selectors`). -/
theorem sampling_joint_witness_fin_two_concrete :
    let x : Fin (2 * 10 ^ 8) → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i.1 % 2 = 0 then WithLp.toLp 2 ![1, 1] else WithLp.toLp 2 ![1, -1]
    let δ : Fin (2 * 10 ^ 8) → Unit → ℝ := fun _ _ ↦ 1
    let μ : Measure Unit := Measure.dirac ()
    let I : Unit → {s : Finset (Fin (2 * 10 ^ 8)) // s.card = 2 * 10 ^ 8} :=
      fun _ ↦ ⟨Finset.univ, by simp⟩
    (30000000 : ℝ) * 2 * Real.log 2 ≤ (2 * 10 ^ 8 : ℕ) ∧
    (((2 * 10 ^ 8 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 * 10 ^ 8), outerProd (x i) = 1) ∧
    (∀ i : Fin (2 * 10 ^ 8), ‖x i‖ ≤ 10 * Real.sqrt 2) ∧
    ProbabilityTheory.iIndepFun δ μ ∧
    (∀ i : Fin (2 * 10 ^ 8), AEMeasurable (δ i) μ) ∧
    (∀ i : Fin (2 * 10 ^ 8), ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1) ∧
    (∀ i : Fin (2 * 10 ^ 8), ∫ ω, δ i ω ∂μ = ((2 * 10 ^ 8 : ℕ) : ℝ) / (2 * 10 ^ 8 : ℕ)) ∧
    ProbabilityTheory.IsUniformFintype I μ ∧
    μ.real {ω |
      (0.99 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        ((2 * 10 ^ 8 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 * 10 ^ 8), δ i ω • outerProd (x i) ∧
      ((2 * 10 ^ 8 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 * 10 ^ 8), δ i ω • outerProd (x i) ≤
        (1.01 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)} = 1 ∧
    μ.real {ω |
      (0.9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        ((2 * 10 ^ 8 : ℕ) : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ∧
      ((2 * 10 ^ 8 : ℕ) : ℝ)⁻¹ • ∑ i ∈ (I ω).1, outerProd (x i) ≤
        (1.1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)} = 1 := by
  intro x δ μ I
  have hm : 0 < (10 ^ 8 : ℕ) := by norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := sampling_joint_realization_of_pos (10 ^ 8) hm
  have hC_le : (30000000 : ℝ) * 2 * Real.log 2 ≤ ((2 * 10 ^ 8 : ℕ) : ℝ) := by
    have hlog := Real.log_two_lt_d9
    norm_num
    linarith
  exact ⟨hC_le, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end NonVacuityWitnesses

/-! ### 2. Compiling Lean Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

private lemma floor_049_le (p : ℕ) : Nat.floor ((0.49 : ℝ) * p) ≤ p := by
  refine Nat.floor_le_of_le ?_
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  linarith

private lemma card_subcube_true_prefix (p d : ℕ) (hd : d ≤ p) :
    (Finset.univ.filter (fun θ : Fin p → Bool ↦ ∀ j : Fin p, j.1 < d → θ j = true)).card =
      2 ^ (p - d) := by
  let e : {θ : Fin p → Bool // ∀ j : Fin p, j.1 < d → θ j = true} ≃ (Fin (p - d) → Bool) :=
    { toFun := fun θ k ↦ θ.1 ⟨d + k.1, by omega⟩
      invFun := fun g ↦
        ⟨fun j ↦ if hj : j.1 < d then true else g ⟨j.1 - d, by omega⟩,
          fun j hj ↦ by simp [hj]⟩
      left_inv := fun θ ↦ by
        refine Subtype.ext (funext fun j ↦ ?_)
        dsimp only
        split_ifs with hj
        · exact (θ.2 j hj).symm
        · exact congrArg θ.1 (Fin.ext (by dsimp only; omega))
      right_inv := fun g ↦ by
        ext k
        dsimp only
        have hnot : ¬ d + k.1 < d := by omega
        simp [hnot] }
  let C' : Finset (Fin p → Bool) :=
    Finset.univ.filter fun θ : Fin p → Bool ↦ ∀ j : Fin p, j.1 < d → θ j = true
  have hC_sub :
      C'.card = Fintype.card {θ : Fin p → Bool // ∀ j : Fin p, j.1 < d → θ j = true} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun θ ↦ ⟨θ.1, (Finset.mem_filter.mp θ.2).2⟩
        invFun := fun θ ↦ ⟨θ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hC_sub, Fintype.card_congr e]
  simp

private lemma not_isNonUnique_of_disjoint_subcube {p d : ℕ} (hd : d ≤ p)
    {S : Finset (Fin p → Bool)}
    (hdisj : Disjoint S
      (Finset.univ.filter (fun θ : Fin p → Bool ↦ ∀ j : Fin p, j.1 < d → θ j = true))) :
    ¬ IsNonUniqueSubset d S ∧
      ¬ IsNonUniqueBoolFun d (fun θ ↦ if θ ∈ S then (1 : ℝ) else -1) := by
  classical
  let C' : Finset (Fin p → Bool) :=
    Finset.univ.filter fun θ : Fin p → Bool ↦ ∀ j : Fin p, j.1 < d → θ j = true
  let J : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ j.1 < d
  have hJ_card : J.card ≤ d := by
    let eJ : {j : Fin p // j ∈ J} ≃ Fin d :=
      { toFun := fun j ↦ ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩
        invFun := fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hd⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
        left_inv := fun j ↦ by ext; rfl
        right_inv := fun k ↦ by ext; rfl }
    rw [← Fintype.card_coe, Fintype.card_congr eJ, Fintype.card_fin]
  let τ : J → Bool := fun _ ↦ true
  have hfib : Finset.univ.filter (fun θ : Fin p → Bool ↦ J.restrict θ = τ) = C' := by
    ext θ
    simp only [C', J, τ, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff,
      Finset.restrict, Subtype.forall]
  let θ₀ : Fin p → Bool := fun _ ↦ true
  have hθ₀_mem : θ₀ ∈ C' := by simp [C', θ₀]
  have hθ₀_notS : θ₀ ∉ S := Finset.disjoint_right.mp hdisj hθ₀_mem
  refine ⟨?_, ?_⟩
  · intro ⟨hS, ν, hmarg, hne⟩
    have hm := congrArg (fun m : PMF (J → Bool) ↦ m τ) (hmarg J hJ_card)
    rw [marginalPMF_apply, marginalPMF_apply, hfib] at hm
    have hlhs : ∑ θ ∈ C', uniformFinsetPMF S hS θ = 0 :=
      Finset.sum_eq_zero fun θ hθ ↦
        uniformFinsetPMF_apply_of_notMem (Finset.disjoint_right.mp hdisj hθ)
    rw [hlhs, eq_comm, Finset.sum_eq_zero_iff] at hm
    have hν0 : ν θ₀ = 0 := hm θ₀ hθ₀_mem
    have hμ0 : uniformFinsetPMF S hS θ₀ = 0 := uniformFinsetPMF_apply_of_notMem hθ₀_notS
    exact hne θ₀ (hν0.trans hμ0.symm)
  · rintro ⟨f', hf'_range, hf'_freq⟩
    let f : (Fin p → Bool) → ℝ := fun θ ↦ if θ ∈ S then 1 else -1
    have hmarg : SameFunMarginalsUpTo d f f' :=
      (sameFunMarginalsUpTo_iff_sameFreqUpTo f f').mpr hf'_freq
    have hfib_eq := (sameFunMarginalsUpTo_iff.mp hmarg) J τ hJ_card
    rw [hfib] at hfib_eq
    have hlhs : ∑ θ ∈ C', f θ = ∑ _ ∈ C', (-1 : ℝ) := by
      refine Finset.sum_congr rfl fun θ hθ ↦ ?_
      simp [f, Finset.disjoint_right.mp hdisj hθ]
    have hrhs : ∑ _ ∈ C', (-1 : ℝ) < ∑ θ ∈ C', f' θ :=
      Finset.sum_lt_sum_of_nonempty ⟨θ₀, hθ₀_mem⟩ fun θ _ ↦ (hf'_range θ).1
    linarith

/-- **Exception-count counterexample for $d = \lfloor 0.49 p \rfloor$**: disproves the claim of
at most $2^{c 2^p}$ non-unique subsets for some constant $c \in (0, 1)$. For every $c < 1$ and
all sufficiently large $p$, every nonempty subset disjoint from the codimension-$d$ subcube
`C' = {θ | ∀ j < d, θ j = true}` fails both `IsNonUniqueSubset d` and `IsNonUniqueBoolFun d`,
yielding strictly more than `2 ^ (c * 2 ^ p)` exceptional subsets and Boolean functions. -/
theorem erratum_exception_count_gt_two_pow (c : ℝ) (hc : c < 1) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      let d : ℕ := Nat.floor ((0.49 : ℝ) * p)
      let C' : Finset (Fin p → Bool) :=
        Finset.univ.filter fun θ ↦ ∀ j : Fin p, j.1 < d → θ j = true
      (∀ S : Finset (Fin p → Bool), S.Nonempty → Disjoint S C' →
        ¬ IsNonUniqueSubset d S ∧
        ¬ IsNonUniqueBoolFun d (fun θ ↦ if θ ∈ S then (1 : ℝ) else -1)) ∧
      (2 : ℝ) ^ (c * (2 : ℝ) ^ p) <
        ((@Finset.filter (Finset (Fin p → Bool)) (fun S ↦ ¬ IsNonUniqueSubset d S)
          (Classical.decPred _) Finset.univ).card : ℝ) ∧
      (2 : ℝ) ^ (c * (2 : ℝ) ^ p) <
        ((@Finset.filter {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f}
          (fun f ↦ ¬ IsNonUniqueBoolFun d f.1)
          (Classical.decPred _) Finset.univ).card : ℝ) := by
  classical
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (1 / (1 - c))
  refine ⟨3 * (D₀ + 1), fun p hp ↦ ?_⟩
  intro d C'
  have hd_le : d ≤ p := floor_049_le p
  have hd_ge : D₀ + 1 ≤ d := by
    refine Nat.le_floor ?_
    have hpR : (3 * (D₀ + 1) : ℝ) ≤ p := by exact_mod_cast hp
    push_cast at hpR ⊢
    linarith
  have hpart1 : ∀ S : Finset (Fin p → Bool), S.Nonempty → Disjoint S C' →
      ¬ IsNonUniqueSubset d S ∧
      ¬ IsNonUniqueBoolFun d (fun θ ↦ if θ ∈ S then (1 : ℝ) else -1) :=
    fun S _ hdisj ↦ not_isNonUnique_of_disjoint_subcube hd_le hdisj
  let P_disj : Finset (Finset (Fin p → Bool)) := (Finset.univ \ C').powerset
  have hP_card : P_disj.card = 2 ^ (2 ^ p - 2 ^ (p - d)) := by
    have hC_sub : C' ⊆ Finset.univ := Finset.subset_univ _
    have hcomp_card : (Finset.univ \ C').card = 2 ^ p - 2 ^ (p - d) := by
      rw [Finset.card_sdiff_of_subset hC_sub, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, card_subcube_true_prefix p d hd_le]
    rw [Finset.card_powerset, hcomp_card]
  have hP_sub_S : P_disj ⊆ @Finset.filter (Finset (Fin p → Bool))
      (fun S ↦ ¬ IsNonUniqueSubset d S) (Classical.decPred _) Finset.univ := by
    intro S hS
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    refine ⟨Finset.mem_univ S, ?_⟩
    have hsub : S ⊆ Finset.univ \ C' := Finset.mem_powerset.mp hS
    have hdisj : Disjoint S C' := Finset.disjoint_left.mpr fun θ hθS hθC ↦
      (Finset.mem_sdiff.mp (hsub hθS)).2 hθC
    exact (not_isNonUnique_of_disjoint_subcube hd_le hdisj).1
  have hP_sub_f :
      P_disj.card ≤ (@Finset.filter {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f}
        (fun f ↦ ¬ IsNonUniqueBoolFun d f.1) (Classical.decPred _) Finset.univ).card := by
    refine Finset.card_le_card_of_injOn (fun S ↦ subsetEquivBoolValuedFun p S) ?_ ?_
    · intro S hS
      rw [Finset.mem_coe, @Finset.mem_filter _ _ (Classical.decPred _)]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsub : S ⊆ Finset.univ \ C' := Finset.mem_powerset.mp hS
      have hdisj : Disjoint S C' := Finset.disjoint_left.mpr fun θ hθS hθC ↦
        (Finset.mem_sdiff.mp (hsub hθS)).2 hθC
      have hnot := (not_isNonUnique_of_disjoint_subcube hd_le hdisj).2
      have heq : (subsetEquivBoolValuedFun p S).1 = fun θ ↦ if θ ∈ S then (1 : ℝ) else -1 :=
        funext fun θ ↦ subsetEquivBoolValuedFun_apply p S θ
      rwa [heq]
    · intro S₁ _ S₂ _ hEq
      exact (subsetEquivBoolValuedFun p).injective hEq
  have hexp_lt : c * (2 : ℝ) ^ p < ((2 ^ p - 2 ^ (p - d) : ℕ) : ℝ) := by
    have h2d_gt : (1 - c)⁻¹ < (2 : ℝ) ^ d := by
      have hnat : D₀ < 2 ^ d :=
        lt_of_lt_of_le (Nat.lt_succ_of_le (le_refl D₀)) (hd_ge.trans Nat.lt_two_pow_self.le)
      have h1 : (1 - c)⁻¹ < (D₀ : ℝ) := by simpa only [one_div] using hD₀
      have h2 : (D₀ : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast hnat
      exact h1.trans h2
    have hinv_lt : ((2 : ℝ) ^ d)⁻¹ < 1 - c := by
      rw [inv_lt_comm₀ (by positivity) h1c_pos]
      exact h2d_gt
    have hc_lt : c < 1 - ((2 : ℝ) ^ d)⁻¹ := by linarith
    have hpow_le : 2 ^ (p - d) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (Nat.sub_le p d)
    have hcast : ((2 ^ p - 2 ^ (p - d) : ℕ) : ℝ) = (2 : ℝ) ^ p - (2 : ℝ) ^ (p - d) := by
      rw [Nat.cast_sub hpow_le]
      push_cast
      rfl
    have hpow_split : (2 : ℝ) ^ (p - d) = ((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ p := by
      have hp_eq : p = (p - d) + d := (Nat.sub_add_cancel hd_le).symm
      have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
      conv_rhs => rw [hp_eq, pow_add]
      field_simp [h2d_ne]
    rw [hcast, hpow_split, show (2 : ℝ) ^ p - ((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ p =
      (1 - ((2 : ℝ) ^ d)⁻¹) * (2 : ℝ) ^ p by ring]
    exact mul_lt_mul_of_pos_right hc_lt (by positivity)
  have hpow_lt : (2 : ℝ) ^ (c * (2 : ℝ) ^ p) < (P_disj.card : ℝ) := by
    rw [hP_card]
    have hnat_cast : ((2 ^ (2 ^ p - 2 ^ (p - d)) : ℕ) : ℝ) =
        (2 : ℝ) ^ ((2 ^ p - 2 ^ (p - d) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      push_cast
      rfl
    rw [hnat_cast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp_lt
  refine ⟨hpart1, hpow_lt.trans_le (by exact_mod_cast Finset.card_le_card hP_sub_S),
    hpow_lt.trans_le (by exact_mod_cast hP_sub_f)⟩

/-- **Independent-selector sampling counterexample at `k = 1`**: disproves the selector
sampling tail bound when `2 ≤ k` is omitted. At `k = 1, K = 2, N = 1` with `x₀ = x₁ = 1`, uniform
probability measure `μ = 4⁻¹ • Measure.count` on `Fin 2 → Bool`, and independent fair Bernoulli
selectors `δ i ω = if ω i then 1 else 0`, every stated hypothesis holds (including
`C * 1 * Real.log 1 ≤ 1` for every `C : ℝ`), yet the good-event probability equals
`1 / 2 < 3 / 4 = 1 - (1 / 4 : ℝ) * (1 : ℝ) ^ (-10 : ℤ)`. -/
theorem erratum_selectors_false_at_k_one :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let μ : Measure (Fin 2 → Bool) := (4 : ℝ≥0∞)⁻¹ • Measure.count
    let δ : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ if ω i then 1 else 0
    let G : Set (Fin 2 → Bool) := {ω |
      (0.99 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
        (1 : ℝ)⁻¹ • ∑ i : Fin 2, δ i ω • outerProd (x i) ∧
      (1 : ℝ)⁻¹ • ∑ i : Fin 2, δ i ω • outerProd (x i) ≤
        (1.01 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)}
    IsProbabilityMeasure μ ∧
    (1 : ℕ) ≤ 2 ∧
    (∀ C : ℝ, C * 1 * Real.log 1 ≤ (1 : ℕ)) ∧
    ((2 : ℝ)⁻¹ • ∑ i : Fin 2, outerProd (x i) = 1) ∧
    (∀ i : Fin 2, ‖x i‖ ≤ 10 * Real.sqrt 1) ∧
    ProbabilityTheory.iIndepFun δ μ ∧
    (∀ i : Fin 2, AEMeasurable (δ i) μ) ∧
    (∀ i : Fin 2, ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1) ∧
    (∀ i : Fin 2, ∫ ω, δ i ω ∂μ = (1 : ℝ) / 2) ∧
    μ.real G = 1 / 2 ∧
    1 - (1 / 4 : ℝ) * (1 : ℝ) ^ (-10 : ℤ) = 3 / 4 ∧
    μ.real G < 1 - (1 / 4 : ℝ) * (1 : ℝ) ^ (-10 : ℤ) := by
  intro x μ δ G
  have hμ_univ : μ Set.univ = 1 := by
    have hcard4 : Fintype.card (Fin 2 → Bool) = 4 := by decide
    rw [smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset,
      Finset.card_univ, hcard4]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hlog : ∀ C : ℝ, C * 1 * Real.log 1 ≤ (1 : ℕ) := fun C ↦ by simp
  have houter_one : ∀ i : Fin 2, outerProd (x i) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun i ↦ by
    ext a b
    fin_cases a
    fin_cases b
    simp [x, outerProd_apply]
  have hx_iso : (2 : ℝ)⁻¹ • ∑ i : Fin 2, outerProd (x i) = 1 := by
    simp_rw [houter_one, Fin.sum_univ_two, ← two_smul ℝ, smul_smul]
    norm_num
  have hx_norm : ∀ i : Fin 2, ‖x i‖ ≤ 10 * Real.sqrt 1 := fun i ↦ by
    have hsq : ‖x i‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [x]
    have h1 : ‖x i‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg (x i)), hsq, Real.sqrt_one]
    rw [h1, Real.sqrt_one]
    norm_num
  let ν₀ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hν₀_univ : ν₀ Set.univ = 1 := by
    have hcard2 : Fintype.card Bool = 2 := by decide
    rw [smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset,
      Finset.card_univ, hcard2]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hν₀_prob : IsProbabilityMeasure ν₀ := ⟨hν₀_univ⟩
  have hμ_eq_pi : μ = Measure.pi (fun _ : Fin 2 ↦ ν₀) := by
    rw [Measure.ext_iff_singleton]
    intro ω
    rw [Measure.pi_singleton]
    simp only [μ, ν₀, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.inv_pow]
    norm_num
  have hδ_ind : ProbabilityTheory.iIndepFun δ μ := by
    rw [hμ_eq_pi]
    exact ProbabilityTheory.iIndepFun_pi
      (X := fun (_ : Fin 2) (b : Bool) ↦ if b then (1 : ℝ) else 0)
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hδ_meas : ∀ i : Fin 2, AEMeasurable (δ i) μ :=
    fun _ ↦ Measurable.of_discrete.aemeasurable
  have hδ_01 : ∀ i : Fin 2, ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1 := fun i ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [δ]
      cases ω i <;> simp
  have hδ_mean : ∀ i : Fin 2, ∫ ω, δ i ω ∂μ = (1 : ℝ) / 2 := fun i ↦ by
    rw [integral_fintype Integrable.of_finite]
    have hsingle : ∀ ω : Fin 2 → Bool, μ.real {ω} = 1 / 4 := fun ω ↦ by
      simp [μ, Measure.real_def]
    rw [Finset.sum_congr rfl (fun ω _ ↦ by rw [smul_eq_mul, hsingle ω]), ← Finset.mul_sum]
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun ω ↦ (ω 0, ω 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun ω ↦ by ext j; fin_cases j <;> rfl
        right_inv := fun p ↦ by cases p; rfl }
    have hsum : ∑ ω : Fin 2 → Bool, δ i ω = 2 := by
      rw [← Fintype.sum_equiv e2.symm (fun p ↦ δ i (e2.symm p)) (fun ω ↦ δ i ω) (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      fin_cases i
      · simp [δ, e2]
        norm_num
      · simp [δ, e2, Matrix.cons_val_one]
    rw [hsum]
    norm_num
  let G_fin : Finset (Fin 2 → Bool) := Finset.univ.filter fun ω ↦ ω 0 ≠ ω 1
  have hG_eq : G = (G_fin : Set (Fin 2 → Bool)) := by
    ext ω
    simp only [G, G_fin, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have hmat : (1 : ℝ)⁻¹ • ∑ i : Fin 2, δ i ω • outerProd (x i) =
        (δ 0 ω + δ 1 ω) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp_rw [inv_one, one_smul, Fin.sum_univ_two, houter_one, add_smul]
    rw [hmat]
    have hlo_iff : ∀ a b : ℝ,
        a • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ b • (1 : Matrix (Fin 1) (Fin 1) ℝ) ↔ a ≤ b := by
      intro a b
      constructor
      · intro hle
        have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg ![1]
        simp only [RCLike.re_to_real, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct, Fin.sum_univ_one, star_trivial, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero] at hq
        linarith
      · intro hab
        rw [Matrix.le_iff, ← sub_smul]
        exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hab)
    rw [hlo_iff, hlo_iff]
    dsimp only [δ]
    cases ω 0 <;> cases ω 1 <;> norm_num
  have hG_prob : μ.real G = 1 / 2 := by
    rw [hG_eq, Measure.real_def]
    have hcard : G_fin.card = 2 := by decide
    simp [μ, Measure.count_apply_finset, hcard]
    norm_num
  have h34 : 1 - (1 / 4 : ℝ) * (1 : ℝ) ^ (-10 : ℤ) = 3 / 4 := by norm_num
  have hlt : μ.real G < 1 - (1 / 4 : ℝ) * (1 : ℝ) ^ (-10 : ℤ) := by
    rw [hG_prob, h34]
    norm_num
  exact ⟨hprob, by decide, hlog, hx_iso, hx_norm, hδ_ind, hδ_meas, hδ_01, hδ_mean,
    hG_prob, h34, hlt⟩

/-- **Zero-vector triviality witness for non-resilience orthogonality**: taking `b = 0` satisfies
the orthogonality condition `∀ θ ∈ Θ, θ ≠ θ₀ → ⟪wVec p d θ, b⟫_ℝ = 0` for every `p, d : ℕ`,
`Θ`, and `θ₀ ∈ Θ`, yet makes the sum of squares over `Θ.erase θ₀` and the quadratic lower bound
`(0.1 * 2 ^ p * 0.9 - binom(p, ≤ d)) * ‖b‖ ^ 2` equal to `0` (negating strict positivity unless
`b ≠ 0` is retained via `⟪wVec p d θ₀, b⟫_ℝ = 1`). -/
theorem erratum_resilience_zero_b_trivial (p d : ℕ) (Θ : Finset (Fin p → Bool))
    {θ₀ : Fin p → Bool} (hθ₀ : θ₀ ∈ Θ) :
    let b : EuclideanSpace ℝ {J : Finset (Fin p) // J.card ≤ d} := 0
    θ₀ ∈ Θ ∧
    (∀ θ ∈ Θ, θ ≠ θ₀ → ⟪wVec p d θ, b⟫_ℝ = 0) ∧
    (∑ θ ∈ Θ.erase θ₀, ⟪wVec p d θ, b⟫_ℝ ^ 2 = 0) ∧
    ¬ (0 < ∑ θ ∈ Θ.erase θ₀, ⟪wVec p d θ, b⟫_ℝ ^ 2) ∧
    ((0.1 * (2 : ℝ) ^ p * 0.9 -
        (Fintype.card {J : Finset (Fin p) // J.card ≤ d} : ℝ)) * ‖b‖ ^ 2 = 0) ∧
    ¬ (⟪wVec p d θ₀, b⟫_ℝ = 1 ∧ b ≠ 0) := by
  intro b
  refine ⟨hθ₀, fun θ _ _ ↦ inner_zero_right _, ?_, ?_, ?_, ?_⟩
  · simp [b]
  · simp [b]
  · simp [b]
  · simp [b]

/-- The sum of all projected evaluation vectors `BooleanCube.projEval (p := p) (d := d) θ` over
the Boolean cube vanishes for every `p, d : ℕ`. -/
theorem sum_projEval_eq_zero (p d : ℕ) :
    ∑ θ : Fin p → Bool, projEval (p := p) (d := d) θ = 0 := by
  let v : ↥(lowFreqOrthSubspace p d) := ∑ θ : Fin p → Bool, projEval (p := p) (d := d) θ
  change v = 0
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  rw [inner_sum]
  simp_rw [inner_projEval_right]
  have hfc : BooleanFunction.fourierCoeff v.1.ofLp ∅ = 0 :=
    (mem_lowFreqOrthSubspace_iff.mp v.2) ∅ (Nat.zero_le d)
  rw [BooleanFunction.fourierCoeff_empty, BooleanFunction.cubeExpect_def, Fintype.card_fin,
    sum_instFintypeBoolCube_eq', div_eq_zero_iff] at hfc
  exact hfc.resolve_right (by positivity)

/-- For every `p, d : ℕ` and `θ₀ : Fin p → Bool`, the co-singleton `Finset.univ.erase θ₀` is not
resilient for `BooleanCube.projEval (p := p) (d := d)`. -/
theorem not_isResilient_univ_erase_projEval (p d : ℕ) (θ₀ : Fin p → Bool) :
    ¬ HyperplaneArrangement.IsResilient ℝ (projEval (p := p) (d := d))
      ((Finset.univ.erase θ₀ : Finset (Fin p → Bool)) : Set (Fin p → Bool)) := by
  rw [HyperplaneArrangement.isResilient_iff]
  push Not
  refine ⟨θ₀, by simp, ?_⟩
  have hsum := sum_projEval_eq_zero p d
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ θ₀)] at hsum
  have hθ₀_eq : projEval (p := p) (d := d) θ₀ =
      - ∑ θ ∈ Finset.univ.erase θ₀, projEval (p := p) (d := d) θ := eq_neg_of_add_eq_zero_left hsum
  rw [hθ₀_eq]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun θ hθ ↦ ?_)
  exact Submodule.subset_span ⟨θ, Finset.mem_coe.mpr hθ, rfl⟩

/-- **Non-heredity counterexample for resilience**: disproves that a subset of a resilient set
is resilient, exhibited both on the projected evaluation vectors `projEval (p := 2) (d := 0)`
(`d < p`, where `I := Finset.univ` is resilient while `J := Finset.univ.erase (fun _ ↦ false) ⊆ I`
has cardinality `3 ≤ 0.9 * 2 ^ 2` yet is not resilient) and on the $3$-vector system
`HyperplaneArrangement.not_isResilient_subset_fin_two` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem erratum_not_resilient_hereditary :
    let I : Finset (Fin 2 → Bool) := Finset.univ
    let J : Finset (Fin 2 → Bool) := Finset.univ.erase (fun _ ↦ false)
    let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := Fin.cases e₀ (Fin.cases e₁ (fun _ ↦ e₀ + e₁))
    (0 : ℕ) < 2 ∧
    J ⊆ I ∧
    I.card = 4 ∧
    J.card = 3 ∧
    (J.card : ℝ) ≤ 0.9 * (2 : ℝ) ^ 2 ∧
    (∑ θ : Fin 2 → Bool, projEval (p := 2) (d := 0) θ = 0) ∧
    HyperplaneArrangement.IsResilient ℝ (projEval (p := 2) (d := 0)) (I : Set (Fin 2 → Bool)) ∧
    ¬ HyperplaneArrangement.IsResilient ℝ (projEval (p := 2) (d := 0)) (J : Set (Fin 2 → Bool)) ∧
    ({0, 1} : Set (Fin 3)) ⊆ ({0, 1, 2} : Set (Fin 3)) ∧
    HyperplaneArrangement.IsResilient ℝ x ({0, 1, 2} : Set (Fin 3)) ∧
    ¬ HyperplaneArrangement.IsResilient ℝ x ({0, 1} : Set (Fin 3)) := by
  intro I J e₀ e₁ x
  have hI_res : HyperplaneArrangement.IsResilient ℝ (projEval (p := 2) (d := 0))
      (I : Set (Fin 2 → Bool)) := by
    rw [HyperplaneArrangement.isResilient_iff]
    intro θ hθ
    exact absurd (Finset.mem_coe.mpr (Finset.mem_univ θ)) hθ
  have hJ_card : J.card = 3 := by decide
  have hI_card : I.card = 4 := by decide
  have hz := HyperplaneArrangement.not_isResilient_subset_fin_two
  refine ⟨by decide, Finset.erase_subset _ _, hI_card, hJ_card, by rw [hJ_card]; norm_num,
    sum_projEval_eq_zero 2 0, hI_res, not_isResilient_univ_erase_projEval 2 0 _,
    ?_, hz.1, hz.2.1⟩
  intro i hi
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
  rcases hi with rfl | rfl <;> simp

end ErrataCounterexamples

end BooleanCube

end
