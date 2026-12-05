module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12094.Defs
public import Papers.arxiv_2410_12094.Normality
public import Papers.arxiv_2410_12094.AngelescoNormality
public import Papers.arxiv_2410_12094.ATSystems
public import Papers.arxiv_2410_12094.CaratheodoryKernel
public import Papers.arxiv_2410_12094.LaurentAsymptotics
public import Papers.arxiv_2410_12094.HermitePadeOdd

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Odd-Index Even-Weight and General Hybrid Type II Hermite–Padé Problems

Under standard Lean axioms, this module formalizes the odd-difference single-measure equivalence
(`oddDiff_hermitePade_iff`) together with Sections 6.3 and 6.4 of `arXiv:2410.12094`:
* Odd-difference second-kind function `hybridSecondKindOddDiff`, half-integer span membership,
  off-circle `halfCaratheodoryFun` integral formula, and `oddDiff_hermitePade_iff`.
* Section 6.3 (`IsTypeIIHermitePadeOddEven`, all `n_j` odd and `|n|` even): `MemLaurentSpan`
  bridge, Theorem 6.7 (`hermitePade_oddEven_orthog_and_secondKind`,
  `isTypeIIHermitePadeOddEven_of_orthog`, `isTypeIIHermitePadeOddEven_evalLaurent_of_orthog`),
  and Remark 6.8 (`existsUnique_monic_hermitePadeOddEven_iff_isPhiNormal`,
  `eq_heinePhi_of_monic_hermitePadeOddEven`).
* Section 6.4 (`IsHybridTypeIIHermitePade`, arbitrary `n ∈ ℕ^r`): compatibility with Sections
  6.1–6.3, general characterization `isHybridTypeIIHermitePade_iff`, Corollary 6.9
  (`existsUnique_monic_hybridTypeIIHermitePade_iff_isPhiNormal`,
  `eq_heinePhi_of_monic_hybridTypeIIHermitePade`,
  `isHybridTypeIIHermitePade_iff_existsUnique_smul_heinePhi`, `isHybridTypeIIHermitePade_heinePhi`),
  Remark 6.10 for Angelesco and AT systems, and a concrete mixed-parity non-degenerate witness
  (`exists_nondegenerate_hybridHermitePade_witness`).

## Formalization Notes

None (Remark 6.10 inherits the odd-block AT weight hypothesis documented in `ATSystems.lean`).
-/

@[expose] public section
noncomputable section

open Asymptotics Bornology Complex Filter Finset LaurentPolynomial MeasureTheory Metric Set
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_2410_12094

/-! ### Section 1: Odd-Difference Second-Kind Function and Single-Measure Equivalence -/

/-- Odd-difference second-kind function associated with `φ` in `halfSpanEval t₀ (-(N : ℤ))`,
dispatching on the parity of `N`. -/
def hybridSecondKindOddDiff (t₀ : ℝ) (μ : Measure Circle) (N : ℕ) (φ : ℂ → ℂ) : ℂ → ℂ :=
  if hN : Even N then
    secondKindEvenOdd t₀ μ (ofHalfSpanCoeff (-((N / 2 : ℕ) : ℤ)) (halfSpanCoeffOf t₀ N φ))
  else
    evalLaurent (secondKindOddEven t₀ μ (M := N / 2) (halfSpanCoeffOf t₀ N φ ∘
      Fin.cast (by rw [Nat.not_even_iff_odd] at hN; obtain ⟨k, rfl⟩ := hN; omega)))

theorem hybridSecondKindOddDiff_def (t₀ : ℝ) (μ : Measure Circle) (N : ℕ) (φ : ℂ → ℂ) :
    hybridSecondKindOddDiff t₀ μ N φ =
      if hN : Even N then
        secondKindEvenOdd t₀ μ (ofHalfSpanCoeff (-((N / 2 : ℕ) : ℤ)) (halfSpanCoeffOf t₀ N φ))
      else
        evalLaurent (secondKindOddEven t₀ μ (M := N / 2) (halfSpanCoeffOf t₀ N φ ∘
          Fin.cast (by rw [Nat.not_even_iff_odd] at hN; obtain ⟨k, rfl⟩ := hN; omega))) := rfl

/-- `hybridSecondKindOddDiff t₀ μ N φ` always belongs to `halfSpanEval t₀ (-(N : ℤ) + 1)`. -/
theorem exists_halfSpanEval_hybridSecondKindOddDiff (t₀ : ℝ) (μ : Measure Circle) (N : ℕ)
    (φ : ℂ → ℂ) :
    ∃ d : Fin N → ℂ,
      hybridSecondKindOddDiff t₀ μ N φ = halfSpanEval t₀ (-(N : ℤ) + 1) d := by
  rw [hybridSecondKindOddDiff]; split_ifs with hN
  · set M := N / 2; have hN2 : N = 2 * M := by obtain ⟨k, rfl⟩ := hN; omega
    have hp : MemLaurentSpan (-(M : ℤ)) (M : ℤ)
        (ofHalfSpanCoeff (-(M : ℤ)) (halfSpanCoeffOf t₀ N φ)) :=
      memLaurentSpan_mono le_rfl (by omega) (memLaurentSpan_ofHalfSpanCoeff (-(M : ℤ)) _)
    obtain ⟨d, hd⟩ := exists_halfSpanEval_secondKindEvenOdd t₀ μ hp
    exact ⟨d ∘ Fin.cast hN2,
      by rw [hd, show -2 * (M : ℤ) + 1 = -(N : ℤ) + 1 by omega, halfSpanEval_comp_cast]⟩
  · set M := N / 2
    have hN2 : N = 2 * M + 1 := by rw [Nat.not_even_iff_odd] at hN; obtain ⟨k, rfl⟩ := hN; omega
    have hmem : MemLaurentSpan (-(M : ℤ)) (-(M : ℤ) + (N : ℤ) - 1)
        (secondKindOddEven t₀ μ (M := M)
          (halfSpanCoeffOf t₀ N φ ∘ Fin.cast (by omega : 2 * M + 2 = N + 1))) :=
      memLaurentSpan_mono le_rfl (by omega) (memLaurentSpan_secondKindOddEven t₀ μ _)
    obtain ⟨d, hd⟩ := (exists_evalLaurent_memLaurentSpan_iff t₀ (-(M : ℤ)) N _).1 ⟨_, hmem, rfl⟩
    exact ⟨d, by rwa [show 2 * -(M : ℤ) = -(N : ℤ) + 1 by omega] at hd⟩

/-- Off-circle integral representation of `secondKindEvenOdd`. -/
theorem secondKindEvenOdd_apply_off_circle (t₀ : ℝ) (μ : Measure Circle) [IsFiniteMeasure μ]
    (p : LaurentPolynomial ℂ) {z : ℂ} (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) :
    secondKindEvenOdd t₀ μ p z =
      ∫ w : Circle, branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) *
        (evalLaurent p (w : ℂ) - evalLaurent p z) ∂μ := by
  have hk {g : Circle → ℂ} (hg : Integrable g μ) :
      Integrable (fun w : Circle ↦ branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) * g w)
        μ := by
    have hf : (fun w : Circle ↦ branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) * g w) =
        fun w : Circle ↦ branchSqrt t₀ z * ((branchSqrt t₀ (w : ℂ) * g w) / ((w : ℂ) - z)) :=
      funext fun _ ↦ by ring
    rw [hf]
    exact (integrable_div_circle_sub_of_norm_ne_one
      (integrable_branchSqrt_mul_circle (t₀ := t₀) hg) hzw).const_mul _
  have hk1 : Integrable (fun w : Circle ↦ branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z))
      μ := by simpa only [mul_one] using hk (integrable_const (1 : ℂ))
  rw [secondKindEvenOdd_eq_sub t₀ μ p hz0 hzw, weightedHalfCaratheodory_def,
    halfCaratheodoryFun_def, ← integral_const_mul,
    ← integral_sub (hk (integrable_evalLaurent_circle p μ)) (hk1.const_mul _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Off-circle integral representation of `hybridSecondKindOddDiff` when `Even N`. -/
theorem hybridSecondKindOddDiff_apply_of_even {t₀ : ℝ} {μ : Measure Circle} [IsFiniteMeasure μ]
    {N : ℕ} (hN : Even N) {φ : ℂ → ℂ}
    (hφ : ∃ c : Fin (N + 1) → ℂ, φ = halfSpanEval t₀ (-(N : ℤ)) c) {z : ℂ}
    (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) :
    hybridSecondKindOddDiff t₀ μ N φ z =
      ∫ w : Circle,
        branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) * (φ (w : ℂ) - φ z) ∂μ := by
  rw [hybridSecondKindOddDiff]; simp only [hN, ↓reduceDIte,
    secondKindEvenOdd_apply_off_circle t₀ μ _ hz0 hzw, evalLaurent_ofHalfSpanCoeff_even hN hφ]

private lemma weightedHalfCaratheodory_isBigO_iff_orthog (t₀ : ℝ) {μ : Measure Circle}
    {φ : ℂ → ℂ} (hφ : Integrable (fun w : Circle ↦ φ (w : ℂ)) μ) (ℓ : ℕ) :
    (weightedHalfCaratheodory t₀ μ (fun w ↦ φ (w : ℂ))
        =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z ((2 * ℓ + 1 : ℕ) : ℤ)) ∧
      weightedHalfCaratheodory t₀ μ (fun w ↦ φ (w : ℂ))
        =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-((2 * ℓ + 1 : ℕ) : ℤ) - 2))) ↔
      ∀ s : Fin (2 * ℓ + 1),
        ∫ w : Circle,
          φ (w : ℂ) * halfPow t₀ (w : ℂ) (((2 * ℓ + 1 : ℕ) : ℤ) - 2 * (s : ℤ)) ∂μ = 0 := by
  let c₀ : Fin ℓ → ℂ := fun k ↦
    ∫ w : Circle, φ (w : ℂ) * halfPow t₀ (w : ℂ) (-(2 * (k : ℤ) + 1)) ∂μ
  let c_inf : Fin (ℓ + 1) → ℂ := fun r ↦
    -∫ w : Circle, φ (w : ℂ) * halfPow t₀ (w : ℂ) (2 * ((ℓ : ℤ) - (r : ℤ)) + 1) ∂μ
  have hdiff0 : (fun z ↦ weightedHalfCaratheodory t₀ μ (fun w ↦ φ (w : ℂ)) z -
      halfSpanEval t₀ 1 c₀ z)
      =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z ((2 * ℓ + 1 : ℕ) : ℤ)) :=
    (weightedHalfCaratheodory_sub_sum_isBigO_nhdsNE_zero t₀ hφ ℓ).congr'
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [halfSpanEval_def, ← Fin.sum_univ_eq_sum_range]
        congr 1; refine sum_congr rfl fun k _ ↦ ?_; congr 2; ring)
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; push_cast; rfl)
  have hdiff_inf : (fun z ↦ weightedHalfCaratheodory t₀ μ (fun w ↦ φ (w : ℂ)) z -
      halfSpanEval t₀ (-(2 * (ℓ : ℤ)) - 1) c_inf z)
      =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-((2 * ℓ + 1 : ℕ) : ℤ) - 2)) := by
    refine (weightedHalfCaratheodory_sub_sum_isBigO_cobounded t₀ hφ (ℓ + 1)).congr'
      (Filter.Eventually.of_forall fun z ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; congr 1)
    dsimp only
    rw [halfSpanEval_def, ← Equiv.sum_comp Fin.revPerm, ← Fin.sum_univ_eq_sum_range, sub_neg_eq_add]
    simp only [Fin.revPerm_apply]
    have hsum : (∑ k : Fin (ℓ + 1), c_inf (Fin.rev k) *
          halfPow t₀ z (-(2 * (ℓ : ℤ)) - 1 + 2 * ((Fin.rev k : Fin (ℓ + 1)) : ℤ))) =
        -∑ k : Fin (ℓ + 1),
          (∫ w : Circle, φ (w : ℂ) * halfPow t₀ (w : ℂ) (2 * (k : ℤ) + 1) ∂μ) *
            halfPow t₀ z (-(2 * (k : ℤ) + 1)) := by
      rw [← Finset.sum_neg_distrib]; refine sum_congr rfl fun k _ ↦ ?_
      have hrev : ((Fin.rev k : Fin (ℓ + 1)) : ℤ) = (ℓ : ℤ) - (k : ℤ) := by
        rw [Fin.val_rev, Nat.cast_sub k.isLt]; omega
      change (-∫ w : Circle, φ (w : ℂ) *
          halfPow t₀ (w : ℂ) (2 * ((ℓ : ℤ) - ((Fin.rev k : Fin (ℓ + 1)) : ℤ)) + 1) ∂μ) * _ = _
      rw [show 2 * ((ℓ : ℤ) - ((Fin.rev k : Fin (ℓ + 1)) : ℤ)) + 1 = 2 * (k : ℤ) + 1 by
          rw [hrev]; ring,
        show -(2 * (ℓ : ℤ)) - 1 + 2 * ((Fin.rev k : Fin (ℓ + 1)) : ℤ) = -(2 * (k : ℤ) + 1) by
          rw [hrev]; ring]; ring
    rw [hsum]; ring
  refine (twoPoint_isBigO_iff_coeff_eq_zero hdiff0 hdiff_inf
    (fun k ↦ by have := k.isLt; omega) (fun _ ↦ by omega)).trans ⟨fun ⟨hc0, hcinf⟩ s ↦ ?_,
      fun horth ↦ ⟨funext fun k ↦ ?_, funext fun r ↦ ?_⟩⟩
  · by_cases hs : (s : ℕ) ≤ ℓ
    · have hr : c_inf ⟨s, by omega⟩ = 0 := congrFun hcinf _
      rw [show ((2 * ℓ + 1 : ℕ) : ℤ) - 2 * (s : ℤ) = 2 * ((ℓ : ℤ) - (s : ℤ)) + 1 by omega]
      exact neg_eq_zero.mp hr
    · let k : Fin ℓ := ⟨(s : ℕ) - (ℓ + 1), by have := s.isLt; omega⟩
      have hk : c₀ k = 0 := congrFun hc0 k
      rw [show ((2 * ℓ + 1 : ℕ) : ℤ) - 2 * (s : ℤ) = -(2 * (k : ℤ) + 1) by
        change _ = -(2 * (((s : ℕ) - (ℓ + 1) : ℕ) : ℤ) + 1); omega]
      exact hk
  · change ∫ w : Circle, _ ∂μ = 0
    rw [show -(2 * (k : ℤ) + 1) =
      ((2 * ℓ + 1 : ℕ) : ℤ) - 2 * ((ℓ + 1 + (k : ℕ) : ℕ) : ℤ) by omega,
      horth ⟨ℓ + 1 + k, by have := k.isLt; omega⟩]
  · change -∫ w : Circle, _ ∂μ = 0
    rw [show 2 * ((ℓ : ℤ) - (r : ℤ)) + 1 = ((2 * ℓ + 1 : ℕ) : ℤ) - 2 * (r : ℤ) by omega,
      horth ⟨r, by have := r.isLt; omega⟩, neg_zero]

/-- Single-measure odd-difference (`Odd (N - m)`) Hermite–Padé equivalence: two-point
approximation of `halfCaratheodoryFun t₀ μ` holds if and only if `φ` satisfies the `m` half-integer
orthogonality conditions and `ψ` equals `hybridSecondKindOddDiff t₀ μ N φ`. -/
theorem oddDiff_hermitePade_iff (t₀ : ℝ) (μ : Measure Circle) [IsFiniteMeasure μ]
    {N m : ℕ} (hmN : m ≤ N) (hodd : Odd (N - m)) {φ ψ : ℂ → ℂ}
    (hφ : ∃ c : Fin (N + 1) → ℂ, φ = halfSpanEval t₀ (-(N : ℤ)) c) :
    ((∃ d : Fin N → ℂ, ψ = halfSpanEval t₀ (-(N : ℤ) + 1) d) ∧
        (fun z ↦ φ z * halfCaratheodoryFun t₀ μ z + ψ z)
          =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (m : ℤ)) ∧
        (fun z ↦ φ z * halfCaratheodoryFun t₀ μ z + ψ z)
          =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(m : ℤ) - 2))) ↔
      (∀ s : Fin m,
        ∫ w : Circle, φ (w : ℂ) * halfPow t₀ (w : ℂ) ((m : ℤ) - 2 * (s : ℤ)) ∂μ = 0) ∧
      ψ = hybridSecondKindOddDiff t₀ μ N φ := by
  obtain ⟨cφ, hcφ⟩ := hφ
  have hφ_int : Integrable (fun w : Circle ↦ φ (w : ℂ)) μ := by
    rw [hcφ]; exact integrable_halfSpanEval_circle t₀ _ cφ μ
  set ψ₀ := hybridSecondKindOddDiff t₀ μ N φ
  have hd₀ := exists_halfSpanEval_hybridSecondKindOddDiff t₀ μ N φ
  by_cases hN : Even N
  · have hm_odd : Odd m := by rcases hN, hodd with ⟨⟨a, _⟩, ⟨b, _⟩⟩; exact ⟨a - b - 1, by omega⟩
    have hm_eq : m = 2 * (m / 2) + 1 := by obtain ⟨k, rfl⟩ := hm_odd; omega
    have hrem {z : ℂ} (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) : φ z * halfCaratheodoryFun t₀ μ z + ψ₀ z =
        weightedHalfCaratheodory t₀ μ (fun w ↦ φ (w : ℂ)) z := by
      change _ + hybridSecondKindOddDiff t₀ μ N φ _ = _
      rw [hybridSecondKindOddDiff]; simp only [hN, ↓reduceDIte]
      rw [secondKindEvenOdd_eq_sub t₀ μ _ hz0 hzw, evalLaurent_ofHalfSpanCoeff_even hN ⟨cφ, hcφ⟩]
      ring
    exact component_iff_of_rem_isBigO hd₀ (b₀ := 1) (b_inf := -1) (by omega) (by omega) (by omega)
      hrem (by simpa using weightedHalfCaratheodory_sub_sum_isBigO_nhdsNE_zero t₀ hφ_int 0)
      (by simpa using weightedHalfCaratheodory_sub_sum_isBigO_cobounded t₀ hφ_int 0)
      (by conv_lhs => rw [hm_eq]
          conv_rhs => rw [hm_eq]
          exact weightedHalfCaratheodory_isBigO_iff_orthog t₀ hφ_int (m / 2))
  · have hN_odd : Odd N := Nat.not_even_iff_odd.mp hN
    have hm_even : Even m := by rcases hN_odd, hodd with ⟨⟨a, _⟩, ⟨b, _⟩⟩; exact ⟨a - b, by omega⟩
    have hm_eq : m = 2 * (m / 2) := by obtain ⟨k, rfl⟩ := hm_even; omega
    have hrem {z : ℂ} (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) : φ z * halfCaratheodoryFun t₀ μ z + ψ₀ z =
        (2 : ℂ)⁻¹ * (weightedHerglotz μ (fun w ↦ φ (w : ℂ)) z + ∫ w : Circle, φ (w : ℂ) ∂μ) := by
      change _ + hybridSecondKindOddDiff t₀ μ N φ _ = _
      rw [hybridSecondKindOddDiff]; simp only [hN, ↓reduceDIte]
      have heval := evalLaurent_secondKindOddEven_add_mul_halfCaratheodoryFun t₀ μ (M := N / 2)
        (halfSpanCoeffOf t₀ N φ ∘
          Fin.cast (by rw [Nat.not_even_iff_odd] at hN; obtain ⟨k, rfl⟩ := hN; omega)) hz0 hzw
      rwa [halfSpanEval_odd_cast_eq hN _ ⟨cφ, hcφ⟩] at heval
    obtain ⟨hb0, hbinf⟩ := weightedHerglotz_add_integral_base_isBigO t₀ hφ_int
    refine component_iff_of_rem_isBigO hd₀ (b₀ := 0) (b_inf := -2) (by omega) (by omega)
      (by omega) hrem (hb0.const_mul_left (2 : ℂ)⁻¹) (hbinf.const_mul_left (2 : ℂ)⁻¹) ?_
    have h2 (f : ℂ → ℂ) : (fun z ↦ (2 : ℂ) * ((2 : ℂ)⁻¹ * f z)) = f :=
      funext fun _ ↦ by rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    conv_lhs => rw [hm_eq]
    conv_rhs => rw [hm_eq]
    exact Iff.trans ⟨fun ⟨h0, hinf⟩ ↦ ⟨by simpa only [h2] using h0.const_mul_left (2 : ℂ),
        by simpa only [h2] using hinf.const_mul_left (2 : ℂ)⟩,
      fun ⟨h0, hinf⟩ ↦ ⟨h0.const_mul_left (2 : ℂ)⁻¹, hinf.const_mul_left (2 : ℂ)⁻¹⟩⟩
      (weightedHerglotz_add_integral_isBigO_iff_orthog t₀ hφ_int (m / 2))

/-! ### Section 2: All Odd `n_j` and Even `|n|` (Section 6.3) -/

/-- Two-point Type II Hermite–Padé approximation problem for half-integer Carathéodory functions
`halfCaratheodoryFun t₀ (μ j)` when `φ` lies in `halfSpanEval t₀ (-|n|)` and each `ψ j` lies in
`halfSpanEval t₀ (-|n| + 1)`. -/
def IsTypeIIHermitePadeOddEven (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) : Prop :=
  (∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
    (∀ j, ∃ d : Fin (multiIndexNorm n) → ℂ, ψ j = halfSpanEval t₀ (-(multiIndexNorm n : ℤ) + 1) d) ∧
    (∀ j, (fun z ↦ φ z * halfCaratheodoryFun t₀ (μ j) z + ψ j z)
      =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (n j : ℤ))) ∧
    ∀ j, (fun z ↦ φ z * halfCaratheodoryFun t₀ (μ j) z + ψ j z)
      =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(n j : ℤ) - 2))

theorem isTypeIIHermitePadeOddEven_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) :
    IsTypeIIHermitePadeOddEven t₀ μ n φ ψ ↔
      (∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
        (∀ j, ∃ d : Fin (multiIndexNorm n) → ℂ,
          ψ j = halfSpanEval t₀ (-(multiIndexNorm n : ℤ) + 1) d) ∧
        (∀ j, (fun z ↦ φ z * halfCaratheodoryFun t₀ (μ j) z + ψ j z)
          =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (n j : ℤ))) ∧
        ∀ j, (fun z ↦ φ z * halfCaratheodoryFun t₀ (μ j) z + ψ j z)
          =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(n j : ℤ) - 2)) := Iff.rfl

/-- When `|n|` is even, membership of `φ` in `halfSpanEval t₀ (-|n|)` is equivalent to `φ` being
`evalLaurent p` for a complex Laurent polynomial `p` supported in `[-(|n| / 2), |n| / 2]`. -/
theorem exists_evalLaurent_oddEven_iff (t₀ : ℝ) {r : ℕ} {n : Fin r → ℕ}
    (hN_even : Even (multiIndexNorm n)) (φ : ℂ → ℂ) :
    (∃ p : LaurentPolynomial ℂ,
        MemLaurentSpan (-((multiIndexNorm n / 2 : ℕ) : ℤ)) ((multiIndexNorm n / 2 : ℕ) : ℤ) p ∧
          evalLaurent p = φ) ↔
      ∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c := by
  have h1 : -((multiIndexNorm n / 2 : ℕ) : ℤ) + ((multiIndexNorm n + 1 : ℕ) : ℤ) - 1 =
      ((multiIndexNorm n / 2 : ℕ) : ℤ) := by obtain ⟨k, hk⟩ := hN_even; omega
  have h2 : 2 * -((multiIndexNorm n / 2 : ℕ) : ℤ) = -(multiIndexNorm n : ℤ) := by
    obtain ⟨k, hk⟩ := hN_even; omega
  simpa only [h1, h2] using
    exists_evalLaurent_memLaurentSpan_iff t₀ (-((multiIndexNorm n / 2 : ℕ) : ℤ))
      (multiIndexNorm n + 1) φ

/-- Subtracting an odd `m ≤ N` from an even `N` yields an odd natural number. -/
theorem odd_sub_of_even_odd {N m : ℕ} (hN : Even N) (hm : Odd m) (hmN : m ≤ N) :
    Odd (N - m) := by obtain ⟨a, ha⟩ := hN; obtain ⟨b, hb⟩ := hm; refine ⟨a - b - 1, ?_⟩; omega

/-- Full characterization of `IsTypeIIHermitePadeOddEven` when all `n j` are odd and `|n|` is
even. -/
theorem isTypeIIHermitePadeOddEven_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hn_odd : ∀ j, Odd (n j))
    (hN_even : Even (multiIndexNorm n)) (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) :
    IsTypeIIHermitePadeOddEven t₀ μ n φ ψ ↔
      (∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
        (∀ (j : Fin r) (s : Fin (n j)),
          ∫ z : Circle, φ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0) ∧
        ∀ j : Fin r, ψ j = hybridSecondKindOddDiff t₀ (μ j) (multiIndexNorm n) φ := by
  rw [isTypeIIHermitePadeOddEven_def]; refine and_congr_right fun hφ ↦ ?_
  have hcomp (j : Fin r) := oddDiff_hermitePade_iff t₀ (μ j) (le_multiIndexNorm n j)
    (odd_sub_of_even_odd hN_even (hn_odd j) (le_multiIndexNorm n j)) (ψ := ψ j) hφ
  simp only [← forall_and, hcomp]

/-- When all `n j` are odd and `|n|` is even, any solution `(φ, ψ)` of
`IsTypeIIHermitePadeOddEven` comes from a Laurent polynomial in `[-|n|/2, |n|/2]`, satisfies the
Type II orthogonality relations, and uniquely determines `ψ j` with off-circle half-Carathéodory
divided-difference integral representation. -/
theorem hermitePade_oddEven_orthog_and_secondKind (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hn_odd : ∀ j, Odd (n j))
    (hN_even : Even (multiIndexNorm n)) {φ : ℂ → ℂ} {ψ : Fin r → ℂ → ℂ}
    (hsol : IsTypeIIHermitePadeOddEven t₀ μ n φ ψ) :
    (∃ p : LaurentPolynomial ℂ,
        MemLaurentSpan (-((multiIndexNorm n / 2 : ℕ) : ℤ)) ((multiIndexNorm n / 2 : ℕ) : ℤ) p ∧
          evalLaurent p = φ) ∧
      (∀ (j : Fin r) (s : Fin (n j)),
        ∫ z : Circle, φ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0) ∧
      (∀ j : Fin r, ψ j = hybridSecondKindOddDiff t₀ (μ j) (multiIndexNorm n) φ) ∧
      ∀ (j : Fin r) {z : ℂ}, z ≠ 0 → ‖z‖ ≠ 1 →
        ψ j z = ∫ w : Circle,
          branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) *
            (φ (w : ℂ) - φ z) ∂(μ j) := by
  obtain ⟨hφ, horth, hψ⟩ := (isTypeIIHermitePadeOddEven_iff t₀ μ hn_odd hN_even φ ψ).mp hsol
  exact ⟨(exists_evalLaurent_oddEven_iff t₀ hN_even φ).mpr hφ, horth, hψ,
    fun j _ hz0 hzw ↦
      (congrFun (hψ j) _).trans (hybridSecondKindOddDiff_apply_of_even hN_even hφ hz0 hzw)⟩

/-- Converse for odd `n j` and even `|n|`: any `φ` in `halfSpanEval t₀ (-|n|)` satisfying the
Type II orthogonality relations solves `IsTypeIIHermitePadeOddEven` together with the second-kind
functions given off `Circle ∪ {0}` by the half-Carathéodory integral. -/
theorem isTypeIIHermitePadeOddEven_of_orthog (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hn_odd : ∀ j, Odd (n j))
    (hN_even : Even (multiIndexNorm n)) {φ : ℂ → ℂ}
    (hφ : ∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c)
    (horth : ∀ (j : Fin r) (s : Fin (n j)),
      ∫ z : Circle, φ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0) :
    IsTypeIIHermitePadeOddEven t₀ μ n φ
        (fun j ↦ hybridSecondKindOddDiff t₀ (μ j) (multiIndexNorm n) φ) ∧
      ∀ (j : Fin r) {z : ℂ}, z ≠ 0 → ‖z‖ ≠ 1 →
        hybridSecondKindOddDiff t₀ (μ j) (multiIndexNorm n) φ z =
          ∫ w : Circle,
            branchSqrt t₀ (w : ℂ) * branchSqrt t₀ z / ((w : ℂ) - z) *
              (φ (w : ℂ) - φ z) ∂(μ j) :=
  ⟨(isTypeIIHermitePadeOddEven_iff t₀ μ hn_odd hN_even φ _).mpr ⟨hφ, horth, fun _ ↦ rfl⟩,
    fun _ _ hz0 hzw ↦ hybridSecondKindOddDiff_apply_of_even hN_even hφ hz0 hzw⟩

/-- Laurent-polynomial converse for odd `n j` and even `|n|`: any `p : LaurentPolynomial ℂ` in
`MemLaurentSpan (-(|n|/2)) (|n|/2)` whose evaluation satisfies the Type II orthogonality relations
solves `IsTypeIIHermitePadeOddEven` with `secondKindEvenOdd`. -/
theorem isTypeIIHermitePadeOddEven_evalLaurent_of_orthog (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hn_odd : ∀ j, Odd (n j)) (hN_even : Even (multiIndexNorm n)) {p : LaurentPolynomial ℂ}
    (hp : MemLaurentSpan (-((multiIndexNorm n / 2 : ℕ) : ℤ)) ((multiIndexNorm n / 2 : ℕ) : ℤ) p)
    (horth : ∀ (j : Fin r) (s : Fin (n j)),
      ∫ z : Circle,
        evalLaurent p (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0) :
    IsTypeIIHermitePadeOddEven t₀ μ n (evalLaurent p)
      (fun j ↦ secondKindEvenOdd t₀ (μ j) p) := by
  have hφ := (exists_evalLaurent_oddEven_iff t₀ hN_even (evalLaurent p)).mp ⟨p, hp, rfl⟩
  have hsol := (isTypeIIHermitePadeOddEven_of_orthog t₀ μ hn_odd hN_even hφ horth).1
  suffices hψ : (fun j ↦ hybridSecondKindOddDiff t₀ (μ j) (multiIndexNorm n) (evalLaurent p)) =
      fun j ↦ secondKindEvenOdd t₀ (μ j) p by rwa [← hψ]
  funext j
  have h2 : 2 * ((multiIndexNorm n / 2 : ℕ) : ℤ) = (multiIndexNorm n : ℤ) := by
    obtain ⟨k, hk⟩ := hN_even; omega
  obtain ⟨d, hd⟩ := exists_halfSpanEval_secondKindEvenOdd t₀ (μ j) hp
  refine halfSpanEval_eq_of_off_circle
    (exists_halfSpanEval_hybridSecondKindOddDiff t₀ (μ j) _ _)
    ⟨d ∘ Fin.cast (by obtain ⟨k, hk⟩ := hN_even; omega),
      by rw [hd, show -2 * ((multiIndexNorm n / 2 : ℕ) : ℤ) + 1 =
        -(multiIndexNorm n : ℤ) + 1 by omega, halfSpanEval_comp_cast]⟩
    fun hz0 hzw ↦ ?_
  rw [hybridSecondKindOddDiff_apply_of_even hN_even hφ hz0 hzw,
    secondKindEvenOdd_apply_off_circle t₀ (μ j) p hz0 hzw]

/-- When all `n j` are odd and `|n|` is even, there exists a unique monic solution `φ` of
`IsTypeIIHermitePadeOddEven` if and only if `n` is `φ`-normal. -/
theorem existsUnique_monic_hermitePadeOddEven_iff_isPhiNormal (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hn_odd : ∀ j, Odd (n j)) (hN_even : Even (multiIndexNorm n)) :
    (∃! φ : ℂ → ℂ, (∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
      ∃ ψ, IsTypeIIHermitePadeOddEven t₀ μ n φ ψ) ↔ IsPhiNormal t₀ μ n := by
  simp_rw [monic_exists_iff_isMonicPhi_of_char t₀ μ n
    (fun φ j ↦ hybridSecondKindOddDiff t₀ (μ j) (multiIndexNorm n) φ)
    (isTypeIIHermitePadeOddEven_iff t₀ μ hn_odd hN_even), isPhiNormal_def]

/-- When `n` is `φ`-normal, all `n j` are odd, and `|n|` is even, the unique monic solution of
`IsTypeIIHermitePadeOddEven` is `heinePhi t₀ μ n`. -/
theorem eq_heinePhi_of_monic_hermitePadeOddEven (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hn_odd : ∀ j, Odd (n j))
    (hN_even : Even (multiIndexNorm n)) (hnorm : IsPhiNormal t₀ μ n) {φ : ℂ → ℂ} :
    ((∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
      ∃ ψ, IsTypeIIHermitePadeOddEven t₀ μ n φ ψ) ↔ φ = heinePhi t₀ μ n := by
  rw [monic_exists_iff_isMonicPhi_of_char t₀ μ n
    (fun φ j ↦ hybridSecondKindOddDiff t₀ (μ j) (multiIndexNorm n) φ)
    (isTypeIIHermitePadeOddEven_iff t₀ μ hn_odd hN_even)]
  have hdet := det_momentMatrix_ne_zero_of_isPhiNormal t₀ μ hnorm
  exact ⟨eq_heinePhi_of_isMonicPhi t₀ μ hdet, fun h ↦ h ▸ heinePhi_isMonicPhi t₀ μ n hdet⟩

/-! ### Section 3: Hybrid Type II Hermite–Padé Problem for Arbitrary `n ∈ ℕ^r` (Section 6.4) -/

/-- Hybrid two-point Type II Hermite–Padé approximation problem for an arbitrary multi-index
`n : Fin r → ℕ`: `φ` lies in `halfSpanEval t₀ (-|n|)`, components with `Even (|n| - n j)`
approximate `(μ j).herglotzTransform` in `halfSpanEval t₀ (-|n|)`, and components with
`¬ Even (|n| - n j)` approximate `halfCaratheodoryFun t₀ (μ j)` in `halfSpanEval t₀ (-|n| + 1)`. -/
def IsHybridTypeIIHermitePade (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) : Prop :=
  (∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
    ∀ j : Fin r,
      if Even (multiIndexNorm n - n j) then
        (∃ d : Fin (multiIndexNorm n + 1) → ℂ,
            ψ j = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) d) ∧
          (fun z ↦ φ z * (μ j).herglotzTransform z + ψ j z)
            =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (n j : ℤ)) ∧
          (fun z ↦ φ z * (μ j).herglotzTransform z + ψ j z)
            =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(n j : ℤ) - 2))
      else
        (∃ d : Fin (multiIndexNorm n) → ℂ,
            ψ j = halfSpanEval t₀ (-(multiIndexNorm n : ℤ) + 1) d) ∧
          (fun z ↦ φ z * halfCaratheodoryFun t₀ (μ j) z + ψ j z)
            =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (n j : ℤ)) ∧
          (fun z ↦ φ z * halfCaratheodoryFun t₀ (μ j) z + ψ j z)
            =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(n j : ℤ) - 2))

theorem isHybridTypeIIHermitePade_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) :
    IsHybridTypeIIHermitePade t₀ μ n φ ψ ↔
      (∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
        ∀ j : Fin r,
          if Even (multiIndexNorm n - n j) then
            (∃ d : Fin (multiIndexNorm n + 1) → ℂ,
                ψ j = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) d) ∧
              (fun z ↦ φ z * (μ j).herglotzTransform z + ψ j z)
                =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (n j : ℤ)) ∧
              (fun z ↦ φ z * (μ j).herglotzTransform z + ψ j z)
                =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(n j : ℤ) - 2))
          else
            (∃ d : Fin (multiIndexNorm n) → ℂ,
                ψ j = halfSpanEval t₀ (-(multiIndexNorm n : ℤ) + 1) d) ∧
              (fun z ↦ φ z * halfCaratheodoryFun t₀ (μ j) z + ψ j z)
                =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (n j : ℤ)) ∧
              (fun z ↦ φ z * halfCaratheodoryFun t₀ (μ j) z + ψ j z)
                =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(n j : ℤ) - 2)) := Iff.rfl

/-- Canonical vector of hybrid second-kind functions associated with `φ` for arbitrary `n`. -/
def hybridSecondKindVec (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (φ : ℂ → ℂ) (j : Fin r) : ℂ → ℂ :=
  if Even (multiIndexNorm n - n j) then
    hybridSecondKindEvenDiff t₀ (μ j) (multiIndexNorm n) φ
  else
    hybridSecondKindOddDiff t₀ (μ j) (multiIndexNorm n) φ

theorem hybridSecondKindVec_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (φ : ℂ → ℂ) :
    hybridSecondKindVec t₀ μ n φ = fun j ↦
      if Even (multiIndexNorm n - n j) then
        hybridSecondKindEvenDiff t₀ (μ j) (multiIndexNorm n) φ
      else
        hybridSecondKindOddDiff t₀ (μ j) (multiIndexNorm n) φ := rfl

@[simp, grind =]
theorem hybridSecondKindVec_apply (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (φ : ℂ → ℂ) (j : Fin r) (z : ℂ) :
    hybridSecondKindVec t₀ μ n φ j z =
      if Even (multiIndexNorm n - n j) then
        hybridSecondKindEvenDiff t₀ (μ j) (multiIndexNorm n) φ z
      else
        hybridSecondKindOddDiff t₀ (μ j) (multiIndexNorm n) φ z := by
  rw [hybridSecondKindVec]; split_ifs <;> rfl

/-- When every component `|n| - n j` is even, `IsHybridTypeIIHermitePade` reduces to the pure
Carathéodory two-point formulation. -/
theorem isHybridTypeIIHermitePade_iff_of_even_diff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    {n : Fin r → ℕ} (heven : ∀ j, Even (multiIndexNorm n - n j)) (φ : ℂ → ℂ)
    (ψ : Fin r → ℂ → ℂ) :
    IsHybridTypeIIHermitePade t₀ μ n φ ψ ↔ IsTypeIIHermitePadeOddOdd t₀ μ n φ ψ := by
  simp only [isHybridTypeIIHermitePade_def, isTypeIIHermitePadeOddOdd_def, heven, ↓reduceIte,
    forall_and]

/-- When all components `n j` are even, `multiIndexNorm n` is even and `IsHybridTypeIIHermitePade`
reduces to the pure Carathéodory Laurent-polynomial Hermite–Padé problem. -/
theorem isHybridTypeIIHermitePade_iff_of_forall_even (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    {n : Fin r → ℕ} (hn_even : ∀ j, Even (n j)) (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) :
    IsHybridTypeIIHermitePade t₀ μ n φ ψ ↔ IsTypeIIHermitePadeOddOdd t₀ μ n φ ψ := by
  have hN_even : Even (multiIndexNorm n) := by
    rw [multiIndexNorm_def]
    exact even_iff_two_dvd.2 (Finset.dvd_sum fun j _ ↦ even_iff_two_dvd.1 (hn_even j))
  refine isHybridTypeIIHermitePade_iff_of_even_diff t₀ μ (fun j ↦ ?_) φ ψ
  have hle := le_multiIndexNorm n j
  obtain ⟨a, ha⟩ := hN_even; obtain ⟨b, hb⟩ := hn_even j; refine ⟨a - b, ?_⟩; omega

/-- When all `n j` are odd and `|n|` is odd, `IsHybridTypeIIHermitePade` agrees with
`IsTypeIIHermitePadeOddOdd`. -/
theorem isHybridTypeIIHermitePade_iff_oddOdd (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    {n : Fin r → ℕ} (hn_odd : ∀ j, Odd (n j)) (hN_odd : Odd (multiIndexNorm n))
    (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) :
    IsHybridTypeIIHermitePade t₀ μ n φ ψ ↔ IsTypeIIHermitePadeOddOdd t₀ μ n φ ψ :=
  isHybridTypeIIHermitePade_iff_of_even_diff t₀ μ
    (fun j ↦ even_sub_of_odd_odd hN_odd (hn_odd j) (le_multiIndexNorm n j)) φ ψ

/-- When all `n j` are odd and `|n|` is even, `IsHybridTypeIIHermitePade` agrees with
`IsTypeIIHermitePadeOddEven`. -/
theorem isHybridTypeIIHermitePade_iff_oddEven (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    {n : Fin r → ℕ} (hn_odd : ∀ j, Odd (n j)) (hN_even : Even (multiIndexNorm n))
    (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) :
    IsHybridTypeIIHermitePade t₀ μ n φ ψ ↔ IsTypeIIHermitePadeOddEven t₀ μ n φ ψ := by
  have hnot (j : Fin r) : ¬ Even (multiIndexNorm n - n j) :=
    Nat.not_even_iff_odd.mpr (odd_sub_of_even_odd hN_even (hn_odd j) (le_multiIndexNorm n j))
  simp only [isHybridTypeIIHermitePade_def, isTypeIIHermitePadeOddEven_def, hnot, ↓reduceIte,
    forall_and]

/-- General characterization of `IsHybridTypeIIHermitePade` for arbitrary `n : Fin r → ℕ` via
Type II Laurent orthogonality and `hybridSecondKindVec`. -/
theorem isHybridTypeIIHermitePade_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ) (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) :
    IsHybridTypeIIHermitePade t₀ μ n φ ψ ↔
      (∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
        (∀ (j : Fin r) (s : Fin (n j)),
          ∫ z : Circle, φ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0) ∧
        ∀ j : Fin r, ψ j = hybridSecondKindVec t₀ μ n φ j := by
  rw [isHybridTypeIIHermitePade_def]; refine and_congr_right fun hφ ↦ ?_
  rw [← forall_and]; refine forall_congr' fun j ↦ ?_
  rw [hybridSecondKindVec]; split_ifs with hev
  · exact evenDiff_hermitePade_iff t₀ (μ j) (le_multiIndexNorm n j) hev hφ
  · exact oddDiff_hermitePade_iff t₀ (μ j) (le_multiIndexNorm n j)
      (Nat.not_even_iff_odd.mp hev) hφ

private lemma smul_halfSpanEval (t₀ : ℝ) (s : ℤ) {m : ℕ} (a : ℂ) (c : Fin m → ℂ) :
    a • halfSpanEval t₀ s c = halfSpanEval t₀ s (a • c) :=
  funext fun z ↦ (halfSpanEval_smul t₀ s a c z).symm

/-- Scalar-multiplication closure of `IsHybridTypeIIHermitePade`. -/
theorem IsHybridTypeIIHermitePade.smul {t₀ : ℝ} {r : ℕ} {μ : Fin r → Measure Circle}
    {n : Fin r → ℕ} {φ : ℂ → ℂ} {ψ : Fin r → ℂ → ℂ}
    (hsol : IsHybridTypeIIHermitePade t₀ μ n φ ψ) (a : ℂ) :
    IsHybridTypeIIHermitePade t₀ μ n (a • φ) (a • ψ) := by
  obtain ⟨⟨c, rfl⟩, hcomp⟩ := hsol
  have hmul (F g : ℂ → ℂ) {l : Filter ℂ} {b : ℂ → ℂ}
      (h : (fun z ↦ halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c z * F z + g z) =O[l] b) :
      (fun z ↦ (a • halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) z * F z + (a • g) z) =O[l] b :=
    (h.const_mul_left a).congr'
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      Filter.EventuallyEq.rfl
  refine ⟨⟨a • c, smul_halfSpanEval t₀ _ a c⟩, fun j ↦ ?_⟩
  have hj := hcomp j; split_ifs at hj ⊢ with hev
  · obtain ⟨⟨d, hd⟩, h0, hinf⟩ := hj
    exact ⟨⟨a • d, by change a • ψ j = _; rw [hd, smul_halfSpanEval]⟩, hmul _ _ h0, hmul _ _ hinf⟩
  · obtain ⟨⟨d, hd⟩, h0, hinf⟩ := hj
    exact ⟨⟨a • d, by change a • ψ j = _; rw [hd, smul_halfSpanEval]⟩, hmul _ _ h0, hmul _ _ hinf⟩

/-- For arbitrary `n : Fin r → ℕ`, `IsHybridTypeIIHermitePade` admits a unique monic solution `φ`
if and only if `n` is `φ`-normal. -/
theorem existsUnique_monic_hybridTypeIIHermitePade_iff_isPhiNormal (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ) :
    (∃! φ : ℂ → ℂ, (∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
      ∃ ψ, IsHybridTypeIIHermitePade t₀ μ n φ ψ) ↔ IsPhiNormal t₀ μ n := by
  simp_rw [monic_exists_iff_isMonicPhi_of_char t₀ μ n (hybridSecondKindVec t₀ μ n)
    (isHybridTypeIIHermitePade_iff t₀ μ n), isPhiNormal_def]

/-- When `n` is `φ`-normal, the unique monic solution of `IsHybridTypeIIHermitePade` is
`heinePhi t₀ μ n`. -/
theorem eq_heinePhi_of_monic_hybridTypeIIHermitePade (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hnorm : IsPhiNormal t₀ μ n) {φ : ℂ → ℂ} :
    ((∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
      ∃ ψ, IsHybridTypeIIHermitePade t₀ μ n φ ψ) ↔ φ = heinePhi t₀ μ n := by
  rw [monic_exists_iff_isMonicPhi_of_char t₀ μ n (hybridSecondKindVec t₀ μ n)
    (isHybridTypeIIHermitePade_iff t₀ μ n)]
  have hdet := det_momentMatrix_ne_zero_of_isPhiNormal t₀ μ hnorm
  exact ⟨eq_heinePhi_of_isMonicPhi t₀ μ hdet, fun h ↦ h ▸ heinePhi_isMonicPhi t₀ μ n hdet⟩

/-- Under `IsPhiNormal t₀ μ n`, `(heinePhi t₀ μ n, hybridSecondKindVec t₀ μ n (heinePhi t₀ μ n))`
solves `IsHybridTypeIIHermitePade`, and every unnormalized solution `(φ, ψ)` is a unique scalar
multiple `(a • heinePhi t₀ μ n, a • hybridSecondKindVec t₀ μ n (heinePhi t₀ μ n))`. -/
theorem isHybridTypeIIHermitePade_iff_existsUnique_smul_heinePhi (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hnorm : IsPhiNormal t₀ μ n) (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) :
    IsHybridTypeIIHermitePade t₀ μ n φ ψ ↔
      ∃! a : ℂ, φ = a • heinePhi t₀ μ n ∧
        ψ = a • hybridSecondKindVec t₀ μ n (heinePhi t₀ μ n) := by
  set φ₀ := heinePhi t₀ μ n
  set ψ₀ := hybridSecondKindVec t₀ μ n φ₀
  have hmonic₀ := heinePhi_isMonicPhi t₀ μ n (det_momentMatrix_ne_zero_of_isPhiNormal t₀ μ hnorm)
  obtain ⟨c₀, hc₀⟩ := hmonic₀.1
  have hφ₀_span : φ₀ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) (Fin.snoc c₀ (1 : ℂ)) :=
    hc₀.trans (monicPhiAnsatz_eq_halfSpanEval_snoc t₀ (multiIndexNorm n) c₀)
  have hsol₀ : IsHybridTypeIIHermitePade t₀ μ n φ₀ ψ₀ :=
    (isHybridTypeIIHermitePade_iff t₀ μ n φ₀ ψ₀).mpr ⟨⟨Fin.snoc c₀ (1 : ℂ), hφ₀_span⟩,
      hmonic₀.2, fun _ ↦ rfl⟩
  have hsmul_inj {a b : ℂ} (hab : a • φ₀ = b • φ₀) : a = b := by
    have heq : a • Fin.snoc c₀ (1 : ℂ) = b • Fin.snoc c₀ (1 : ℂ) :=
      halfSpanEval_injective t₀ (-(multiIndexNorm n : ℤ)) (multiIndexNorm n + 1) (by
        rw [← smul_halfSpanEval, ← smul_halfSpanEval, ← hφ₀_span, hab])
    simpa only [Pi.smul_apply, Fin.snoc_last, smul_eq_mul, mul_one] using
      congrFun heq (Fin.last (multiIndexNorm n))
  refine ⟨fun hsol ↦ ?_, fun ⟨a, ⟨hφa, hψa⟩, _⟩ ↦ hφa ▸ hψa ▸ hsol₀.smul a⟩
  obtain ⟨⟨c, hc⟩, horth, hψ⟩ := (isHybridTypeIIHermitePade_iff t₀ μ n φ ψ).mp hsol
  let a : ℂ := c (Fin.last (multiIndexNorm n))
  let e : Fin (multiIndexNorm n + 1) → ℂ := c - a • Fin.snoc c₀ (1 : ℂ)
  have he_last : e (Fin.last (multiIndexNorm n)) = 0 := by
    simp only [e, a, Pi.sub_apply, Pi.smul_apply, Fin.snoc_last, smul_eq_mul, mul_one, sub_self]
  have he_eval (z : ℂ) :
      halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) (e ∘ Fin.castSucc) z = φ z - a * φ₀ z := by
    have htrunc : halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) (e ∘ Fin.castSucc) z =
        halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) e z := by
      rw [halfSpanEval_def, halfSpanEval_def, Fin.sum_univ_castSucc, he_last, zero_mul, add_zero]
      rfl
    rw [htrunc, halfSpanEval_sub, halfSpanEval_smul, ← hc, ← hφ₀_span]
  have he_orth (j : Fin r) (s : Fin (n j)) :
      ∫ z : Circle, halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) (e ∘ Fin.castSucc) (z : ℂ) *
        halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0 := by
    have hsub : (fun z : Circle ↦
          halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) (e ∘ Fin.castSucc) (z : ℂ) *
            halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ))) =
        fun z : Circle ↦ φ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) -
          a * (φ₀ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ))) :=
      funext fun z ↦ by rw [he_eval]; ring
    have hi1 : Integrable (fun z : Circle ↦
        φ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ))) (μ j) := by
      rw [hc]; exact integrable_halfSpanEval_mul_halfPow_circle t₀ _ c (μ j) _
    have hi0 : Integrable (fun z : Circle ↦
        φ₀ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ))) (μ j) := by
      rw [hφ₀_span]; exact integrable_halfSpanEval_mul_halfPow_circle t₀ _ _ (μ j) _
    rw [hsub, integral_sub hi1 (hi0.const_mul a), integral_const_mul, horth j s, hmonic₀.2 j s]
    ring
  have hcast0 : e ∘ Fin.castSucc = 0 :=
    coeff_eq_zero_of_orthog_halfSpanEval_of_isPhiNormal t₀ μ hnorm he_orth
  have he0 : e = 0 := funext fun i ↦ Fin.lastCases he_last (fun k ↦ congrFun hcast0 k) i
  have hφ_eq : φ = a • φ₀ := by rw [hc, sub_eq_zero.mp he0, ← smul_halfSpanEval, ← hφ₀_span]
  have hψ_smul :=
    ((isHybridTypeIIHermitePade_iff t₀ μ n (a • φ₀) (a • ψ₀)).mp (hsol₀.smul a)).2.2
  have hψ_eq : ψ = a • ψ₀ := funext fun j ↦ by rw [hψ j, hφ_eq, ← hψ_smul j]
  exact ⟨a, ⟨hφ_eq, hψ_eq⟩, fun b ⟨hφb, _⟩ ↦ hsmul_inj (hφb.symm.trans hφ_eq)⟩

/-- Under `IsPhiNormal t₀ μ n`, `(heinePhi t₀ μ n, hybridSecondKindVec t₀ μ n (heinePhi t₀ μ n))`
solves `IsHybridTypeIIHermitePade`. -/
theorem isHybridTypeIIHermitePade_heinePhi (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hnorm : IsPhiNormal t₀ μ n) :
    IsHybridTypeIIHermitePade t₀ μ n (heinePhi t₀ μ n)
      (hybridSecondKindVec t₀ μ n (heinePhi t₀ μ n)) := by
  have hmonic := heinePhi_isMonicPhi t₀ μ n (det_momentMatrix_ne_zero_of_isPhiNormal t₀ μ hnorm)
  obtain ⟨c, hc⟩ := hmonic.1
  exact (isHybridTypeIIHermitePade_iff t₀ μ n _ _).mpr
    ⟨⟨Fin.snoc c 1, hc.trans (monicPhiAnsatz_eq_halfSpanEval_snoc t₀ _ c)⟩, hmonic.2, fun _ ↦ rfl⟩

private lemma hybrid_consequences_of_isPhiNormal {t₀ : ℝ} {r : ℕ} {μ : Fin r → Measure Circle}
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hnorm : IsPhiNormal t₀ μ n) :
    (∃! φ : ℂ → ℂ, (∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
      ∃ ψ, IsHybridTypeIIHermitePade t₀ μ n φ ψ) ∧
    IsHybridTypeIIHermitePade t₀ μ n (heinePhi t₀ μ n)
      (hybridSecondKindVec t₀ μ n (heinePhi t₀ μ n)) ∧
    ∀ (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ), IsHybridTypeIIHermitePade t₀ μ n φ ψ ↔
      ∃! a : ℂ, φ = a • heinePhi t₀ μ n ∧ ψ = a • hybridSecondKindVec t₀ μ n (heinePhi t₀ μ n) :=
  ⟨(existsUnique_monic_hybridTypeIIHermitePade_iff_isPhiNormal t₀ μ n).mpr hnorm,
    isHybridTypeIIHermitePade_heinePhi t₀ μ hnorm,
    isHybridTypeIIHermitePade_iff_existsUnique_smul_heinePhi t₀ μ hnorm⟩

/-! ### Section 4: Consequences for Angelesco and AT Systems (Remark 6.10) -/

/-- For any ordered Angelesco system `μ` without an atom at `Circle.exp t₀` on the last measure and
any multi-index `n : Fin r → ℕ`, the hybrid Hermite–Padé problem has a unique monic solution
(`heinePhi t₀ μ n`) and every solution is a unique scalar multiple of it. -/
theorem hybridHermitePade_of_isOrderedAngelescoSystem {t₀ : ℝ} {r : ℕ}
    {μ : Fin r → Measure Circle} (hμ : IsOrderedAngelescoSystem t₀ μ)
    (hno_atom : ∀ h : 0 < r, μ ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ {Circle.exp t₀} = 0)
    (n : Fin r → ℕ) :
    (∃! φ : ℂ → ℂ, (∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
      ∃ ψ, IsHybridTypeIIHermitePade t₀ μ n φ ψ) ∧
    IsHybridTypeIIHermitePade t₀ μ n (heinePhi t₀ μ n)
      (hybridSecondKindVec t₀ μ n (heinePhi t₀ μ n)) ∧
    ∀ (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ), IsHybridTypeIIHermitePade t₀ μ n φ ψ ↔
      ∃! a : ℂ, φ = a • heinePhi t₀ μ n ∧ ψ = a • hybridSecondKindVec t₀ μ n (heinePhi t₀ μ n) := by
  let _ : ∀ j, IsProbabilityMeasure (μ j) := hμ.1
  exact hybrid_consequences_of_isPhiNormal (isPhiNormal_of_isOrderedAngelescoSystem hμ hno_atom n)

/-- For any Angelesco system `μ` without point masses at shared support points, there exists a
universal branch cut angle `t₀ : ℝ` such that for every `n : Fin r → ℕ`, the hybrid Hermite–Padé
problem has a unique monic solution and every solution is unique up to scalar multiplication. -/
theorem exists_branch_hybridHermitePade_of_isAngelescoSystem {r : ℕ}
    {μ : Fin r → Measure Circle} (hμ : IsAngelescoSystem μ)
    (hno_shared_atom : ∀ j k : Fin r, j ≠ k →
      ∀ z ∈ (μ j).support ∩ (μ k).support, μ k {z} = 0) :
    ∃ t₀ : ℝ, ∀ n : Fin r → ℕ,
      (∃! φ : ℂ → ℂ,
        (∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
          ∃ ψ, IsHybridTypeIIHermitePade t₀ μ n φ ψ) ∧
      IsHybridTypeIIHermitePade t₀ μ n (heinePhi t₀ μ n)
        (hybridSecondKindVec t₀ μ n (heinePhi t₀ μ n)) ∧
      ∀ (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ), IsHybridTypeIIHermitePade t₀ μ n φ ψ ↔
        ∃! a : ℂ, φ = a • heinePhi t₀ μ n ∧
          ψ = a • hybridSecondKindVec t₀ μ n (heinePhi t₀ μ n) := by
  let _ : ∀ j, IsProbabilityMeasure (μ j) := hμ.1
  obtain ⟨t₀, ht₀⟩ := exists_branch_isPhiNormal_of_isAngelescoSystem hμ hno_shared_atom
  exact ⟨t₀, fun n ↦ hybrid_consequences_of_isPhiNormal (ht₀ n)⟩

/-- Every Angelesco system `μ` with pairwise disjoint topological supports admits a universal
branch cut `t₀ : ℝ` at which the hybrid Hermite–Padé problem has a unique solution up to scalar
multiplication for every `n : Fin r → ℕ`. -/
theorem exists_branch_hybridHermitePade_of_pairwiseDisjoint_support {r : ℕ}
    {μ : Fin r → Measure Circle} (hμ : IsAngelescoSystem μ)
    (hdisj : Pairwise (fun j k ↦ Disjoint (μ j).support (μ k).support)) :
    ∃ t₀ : ℝ, ∀ n : Fin r → ℕ,
      (∃! φ : ℂ → ℂ,
        (∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
          ∃ ψ, IsHybridTypeIIHermitePade t₀ μ n φ ψ) ∧
      IsHybridTypeIIHermitePade t₀ μ n (heinePhi t₀ μ n)
        (hybridSecondKindVec t₀ μ n (heinePhi t₀ μ n)) ∧
      ∀ (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ), IsHybridTypeIIHermitePade t₀ μ n φ ψ ↔
        ∃! a : ℂ, φ = a • heinePhi t₀ μ n ∧
          ψ = a • hybridSecondKindVec t₀ μ n (heinePhi t₀ μ n) :=
  exists_branch_hybridHermitePade_of_isAngelescoSystem hμ fun _ _ hjk _ hz ↦
    (Set.disjoint_left.1 (hdisj hjk) hz.1 hz.2).elim

/-- For any repaired AT system `IsRepairedATSystem α β μ n w μs` of finite measures, the hybrid
Hermite–Padé problem at branch cut `α` has a unique monic solution (`heinePhi α μs n`) and every
solution is a unique scalar multiple of it. -/
theorem hybridHermitePade_of_isRepairedATSystem {α β : ℝ} {r : ℕ} {μ : Measure Circle}
    {n : Fin r → ℕ} {w : Fin r → ℝ → ℝ} {μs : Fin r → Measure Circle}
    [∀ j, IsFiniteMeasure (μs j)] (h : IsRepairedATSystem α β μ n w μs) :
    (∃! φ : ℂ → ℂ, (∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz α (multiIndexNorm n) c) ∧
      ∃ ψ, IsHybridTypeIIHermitePade α μs n φ ψ) ∧
    IsHybridTypeIIHermitePade α μs n (heinePhi α μs n)
      (hybridSecondKindVec α μs n (heinePhi α μs n)) ∧
    ∀ (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ), IsHybridTypeIIHermitePade α μs n φ ψ ↔
      ∃! a : ℂ, φ = a • heinePhi α μs n ∧ ψ = a • hybridSecondKindVec α μs n (heinePhi α μs n) :=
  hybrid_consequences_of_isPhiNormal (isPhiNormal_of_isRepairedATSystem h)

/-- When every component index is strictly positive (`∀ j, 0 < n j`), `IsRepairedATSystem`
automatically implies `IsFiniteMeasure (μs j)` and yields unique solvability of
`IsHybridTypeIIHermitePade` up to scalar multiplication. -/
theorem hybridHermitePade_of_isRepairedATSystem_pos {α β : ℝ} {r : ℕ} {μ : Measure Circle}
    {n : Fin r → ℕ} {w : Fin r → ℝ → ℝ} {μs : Fin r → Measure Circle}
    (h : IsRepairedATSystem α β μ n w μs) (hn : ∀ j : Fin r, 0 < n j) :
    (∃! φ : ℂ → ℂ, (∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz α (multiIndexNorm n) c) ∧
      ∃ ψ, IsHybridTypeIIHermitePade α μs n φ ψ) ∧
    IsHybridTypeIIHermitePade α μs n (heinePhi α μs n)
      (hybridSecondKindVec α μs n (heinePhi α μs n)) ∧
    ∀ (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ), IsHybridTypeIIHermitePade α μs n φ ψ ↔
      ∃! a : ℂ, φ = a • heinePhi α μs n ∧
        ψ = a • hybridSecondKindVec α μs n (heinePhi α μs n) := by
  let _ : ∀ j, IsFiniteMeasure (μs j) := fun j ↦ h.isFiniteMeasure_of_pos (hn j)
  exact hybridHermitePade_of_isRepairedATSystem h

/-- Consequence of `IsLiteralATSystem` when every odd block has constant unit weight on `[α, β]`
(in particular whenever all `n j` are even). -/
theorem hybridHermitePade_of_isLiteralATSystem {α β : ℝ} {r : ℕ} {μ : Measure Circle}
    {n : Fin r → ℕ} {w : Fin r → ℝ → ℝ} {μs : Fin r → Measure Circle}
    [∀ j, IsFiniteMeasure (μs j)] (h : IsLiteralATSystem α β μ n w μs)
    (hodd : ∀ j : Fin r, ¬ Even (n j) → ∀ θ ∈ Set.Icc α β, w j θ = 1) :
    (∃! φ : ℂ → ℂ, (∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz α (multiIndexNorm n) c) ∧
      ∃ ψ, IsHybridTypeIIHermitePade α μs n φ ψ) ∧
    IsHybridTypeIIHermitePade α μs n (heinePhi α μs n)
      (hybridSecondKindVec α μs n (heinePhi α μs n)) ∧
    ∀ (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ), IsHybridTypeIIHermitePade α μs n φ ψ ↔
      ∃! a : ℂ, φ = a • heinePhi α μs n ∧ ψ = a • hybridSecondKindVec α μs n (heinePhi α μs n) :=
  hybridHermitePade_of_isRepairedATSystem (h.to_isRepairedATSystem hodd)

/-- Concrete non-degenerate mixed-parity witness (`r = 2`, `n = ![1, 2]`, `|n| = 3`, exercising
both the even-difference branch `|n| - n 0 = 2` and the odd-difference branch `|n| - n 1 = 1`
simultaneously) on atomless continuous arc-length probability measures. -/
theorem exists_nondegenerate_hybridHermitePade_witness :
    ∃ μ : Fin 2 → Measure Circle, IsOrderedAngelescoSystem 0 μ ∧
      Even (multiIndexNorm (![1, 2] : Fin 2 → ℕ) - (![1, 2] : Fin 2 → ℕ) 0) ∧
      Odd (multiIndexNorm (![1, 2] : Fin 2 → ℕ) - (![1, 2] : Fin 2 → ℕ) 1) ∧
      IsHybridTypeIIHermitePade 0 μ ![1, 2] (heinePhi 0 μ ![1, 2])
        (hybridSecondKindVec 0 μ ![1, 2] (heinePhi 0 μ ![1, 2])) ∧
      ∀ (φ : ℂ → ℂ) (ψ : Fin 2 → ℂ → ℂ), IsHybridTypeIIHermitePade 0 μ ![1, 2] φ ψ ↔
        ∃! a : ℂ, φ = a • heinePhi 0 μ ![1, 2] ∧
          ψ = a • hybridSecondKindVec 0 μ ![1, 2] (heinePhi 0 μ ![1, 2]) := by
  obtain ⟨μ, hord, _, hno_atom, _, _⟩ := exists_nondegenerate_angelescoSystem
  obtain ⟨_, hsol, hiff⟩ := hybridHermitePade_of_isOrderedAngelescoSystem hord hno_atom ![1, 2]
  have hnorm3 : multiIndexNorm (![1, 2] : Fin 2 → ℕ) = 3 := by decide
  exact ⟨μ, hord, ⟨1, by rw [hnorm3]; rfl⟩, ⟨0, by rw [hnorm3]; rfl⟩, hsol, hiff⟩

end Papers.arxiv_2410_12094
