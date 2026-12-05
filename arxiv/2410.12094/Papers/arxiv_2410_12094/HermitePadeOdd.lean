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
public import Papers.arxiv_2410_12094.CaratheodoryKernel
public import Papers.arxiv_2410_12094.LaurentAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Even-Difference Component Equivalence and Odd-Index Odd-Weight Hermite–Padé Problem

Under standard Lean axioms, this module formalizes the two-point asymptotic remainder machinery and
even-difference single-measure equivalence (`evenDiff_hermitePade_iff`) underlying Sections 6.2–6.4
of `arXiv:2410.12094`, together with Section 6.2 (`IsTypeIIHermitePadeOddOdd`, all `n_j` odd and
total weight `|n|` odd): parity-dispatched `hybridSecondKindEvenDiff`, its half-integer span
membership and off-circle Carathéodory integral formulas, `weightedHerglotz` remainder asymptotics,
and Theorem 6.5 / Remark 6.6 (`heinePhi` equivalence under `IsPhiNormal`).

## Main declarations

* Component infrastructure: `halfSpanCoeffOf`, `hybridSecondKindEvenDiff`,
  `exists_halfSpanEval_hybridSecondKindEvenDiff`, `hybridSecondKindEvenDiff_apply_of_even`,
  `hybridSecondKindEvenDiff_apply_of_odd`, `halfSpanEval_eq_of_off_circle`,
  `evenDiff_hermitePade_iff`, `monicPhiAnsatz_eq_halfSpanEval_snoc`,
  `monic_exists_iff_isMonicPhi_of_char`.
* Section 6.2 (`\label{ss:HPphiOdd1}`, Remark 6.6):
  `IsTypeIIHermitePadeOddOdd`, `isTypeIIHermitePadeOddOdd_iff`,
  `hermitePade_oddOdd_orthog_and_secondKind`, `isTypeIIHermitePadeOddOdd_of_orthog`,
  `existsUnique_monic_hermitePadeOddOdd_iff_isPhiNormal`, `eq_heinePhi_of_monic_hermitePadeOddOdd`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Asymptotics Bornology Complex Filter Finset LaurentPolynomial MeasureTheory Metric Set
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_2410_12094

/-! ### Section 1: Even-Difference Second-Kind Function and Single-Measure Equivalence -/

/-- Extracts the unique coefficient vector `c : Fin (N + 1) → ℂ` representing `φ` as
`halfSpanEval t₀ (-(N : ℤ)) c` when `φ` belongs to that span (via `Function.invFun`). -/
def halfSpanCoeffOf (t₀ : ℝ) (N : ℕ) (φ : ℂ → ℂ) : Fin (N + 1) → ℂ :=
  Function.invFun (halfSpanEval t₀ (-(N : ℤ))) φ

theorem halfSpanCoeffOf_def (t₀ : ℝ) (N : ℕ) (φ : ℂ → ℂ) :
    halfSpanCoeffOf t₀ N φ = Function.invFun (halfSpanEval t₀ (-(N : ℤ))) φ := rfl

/-- Evaluates `halfSpanCoeffOf t₀ N φ` back to `φ` whenever `φ` lies in `halfSpanEval t₀ (-N)`. -/
theorem halfSpanEval_halfSpanCoeffOf {t₀ : ℝ} {N : ℕ} {φ : ℂ → ℂ}
    (hφ : ∃ c : Fin (N + 1) → ℂ, φ = halfSpanEval t₀ (-(N : ℤ)) c) :
    halfSpanEval t₀ (-(N : ℤ)) (halfSpanCoeffOf t₀ N φ) = φ := by
  obtain ⟨c, rfl⟩ := hφ
  exact Function.invFun_eq ⟨c, rfl⟩

@[simp, grind =]
theorem halfSpanCoeffOf_halfSpanEval (t₀ : ℝ) (N : ℕ) (c : Fin (N + 1) → ℂ) :
    halfSpanCoeffOf t₀ N (halfSpanEval t₀ (-(N : ℤ)) c) = c :=
  halfSpanEval_injective t₀ (-(N : ℤ)) (N + 1) (halfSpanEval_halfSpanCoeffOf ⟨c, rfl⟩)

/-- Even-difference second-kind function associated with `φ` in `halfSpanEval t₀ (-(N : ℤ))`,
dispatching on the parity of `N`. -/
def hybridSecondKindEvenDiff (t₀ : ℝ) (μ : Measure Circle) (N : ℕ) (φ : ℂ → ℂ) : ℂ → ℂ :=
  if hN : Even N then
    let p := ofHalfSpanCoeff (-((N / 2 : ℕ) : ℤ)) (halfSpanCoeffOf t₀ N φ)
    evalLaurent (caratheodoryDivDiffPoly μ (fun _ ↦ 1) p +
      C (∫ w : Circle, evalLaurent p (w : ℂ) ∂μ))
  else
    secondKindOddOdd t₀ μ (M := N / 2) (halfSpanCoeffOf t₀ N φ ∘
      Fin.cast (by rw [Nat.not_even_iff_odd] at hN; obtain ⟨k, rfl⟩ := hN; omega))

theorem hybridSecondKindEvenDiff_def (t₀ : ℝ) (μ : Measure Circle) (N : ℕ) (φ : ℂ → ℂ) :
    hybridSecondKindEvenDiff t₀ μ N φ =
      if hN : Even N then
        let p := ofHalfSpanCoeff (-((N / 2 : ℕ) : ℤ)) (halfSpanCoeffOf t₀ N φ)
        evalLaurent (caratheodoryDivDiffPoly μ (fun _ ↦ 1) p +
          C (∫ w : Circle, evalLaurent p (w : ℂ) ∂μ))
      else
        secondKindOddOdd t₀ μ (M := N / 2) (halfSpanCoeffOf t₀ N φ ∘
          Fin.cast (by rw [Nat.not_even_iff_odd] at hN; obtain ⟨k, rfl⟩ := hN; omega)) := rfl

/-- Reindexing `halfSpanEval` along `Fin.cast` is a no-op. -/
theorem halfSpanEval_comp_cast (t₀ : ℝ) (start : ℤ) {d₁ d₂ : ℕ} (h : d₁ = d₂) (c : Fin d₂ → ℂ) :
    halfSpanEval t₀ start (c ∘ Fin.cast h) = halfSpanEval t₀ start c := by subst h; rfl

/-- When `Even N`, `ofHalfSpanCoeff (-(N / 2)) (halfSpanCoeffOf t₀ N φ)` evaluates to `φ`. -/
theorem evalLaurent_ofHalfSpanCoeff_even {t₀ : ℝ} {N : ℕ} (hN : Even N) {φ : ℂ → ℂ}
    (hφ : ∃ c : Fin (N + 1) → ℂ, φ = halfSpanEval t₀ (-(N : ℤ)) c) :
    evalLaurent (ofHalfSpanCoeff (-((N / 2 : ℕ) : ℤ)) (halfSpanCoeffOf t₀ N φ)) = φ := by
  have h2 : 2 * -((N / 2 : ℕ) : ℤ) = -(N : ℤ) := by obtain ⟨k, rfl⟩ := hN; omega
  rw [evalLaurent_ofHalfSpanCoeff t₀, h2, halfSpanEval_halfSpanCoeffOf hφ]

/-- When `¬ Even N`, the cast coefficient vector of `halfSpanCoeffOf t₀ N φ` evaluates to `φ`. -/
theorem halfSpanEval_odd_cast_eq {t₀ : ℝ} {N : ℕ} (hN : ¬ Even N)
    (heq : 2 * (N / 2) + 2 = N + 1) {φ : ℂ → ℂ}
    (hφ : ∃ c : Fin (N + 1) → ℂ, φ = halfSpanEval t₀ (-(N : ℤ)) c) :
    halfSpanEval t₀ (-(2 * ((N / 2 : ℕ) : ℤ) + 1))
      (halfSpanCoeffOf t₀ N φ ∘ Fin.cast heq) = φ := by
  have h2 : -(2 * ((N / 2 : ℕ) : ℤ) + 1) = -(N : ℤ) := by
    rw [Nat.not_even_iff_odd] at hN; obtain ⟨k, rfl⟩ := hN; omega
  rw [h2, halfSpanEval_comp_cast, halfSpanEval_halfSpanCoeffOf hφ]

/-- `hybridSecondKindEvenDiff t₀ μ N φ` always belongs to `halfSpanEval t₀ (-(N : ℤ))`. -/
theorem exists_halfSpanEval_hybridSecondKindEvenDiff (t₀ : ℝ) (μ : Measure Circle) (N : ℕ)
    (φ : ℂ → ℂ) :
    ∃ d : Fin (N + 1) → ℂ,
      hybridSecondKindEvenDiff t₀ μ N φ = halfSpanEval t₀ (-(N : ℤ)) d := by
  rw [hybridSecondKindEvenDiff]; split_ifs with hN
  · set M := N / 2; have hN2 : N = 2 * M := by obtain ⟨k, rfl⟩ := hN; omega
    set p := ofHalfSpanCoeff (-(M : ℤ)) (halfSpanCoeffOf t₀ N φ)
    have hp : MemLaurentSpan (-(M : ℤ)) (M : ℤ) p :=
      memLaurentSpan_mono le_rfl (by omega) (memLaurentSpan_ofHalfSpanCoeff (-(M : ℤ)) _)
    have hq : MemLaurentSpan (-(M : ℤ)) (-(M : ℤ) + ((N + 1 : ℕ) : ℤ) - 1)
        (caratheodoryDivDiffPoly μ (fun _ ↦ 1) p + C (∫ w : Circle, evalLaurent p (w : ℂ) ∂μ)) :=
      memLaurentSpan_mono le_rfl (by omega) (memLaurentSpan_add
        (memLaurentSpan_caratheodoryDivDiffPoly μ (fun _ ↦ 1) (by omega) (by omega) hp)
        (memLaurentSpan_C (by omega) (by omega) _))
    obtain ⟨d, hd⟩ := (exists_evalLaurent_memLaurentSpan_iff t₀ (-(M : ℤ)) (N + 1) _).1 ⟨_, hq, rfl⟩
    exact ⟨d, by rwa [show 2 * -(M : ℤ) = -(N : ℤ) by omega] at hd⟩
  · have hN2 : N + 1 = 2 * (N / 2) + 2 := by
      rw [Nat.not_even_iff_odd] at hN; obtain ⟨k, rfl⟩ := hN; omega
    obtain ⟨d, hd⟩ := exists_halfSpanEval_secondKindOddOdd t₀ μ (M := N / 2)
      (halfSpanCoeffOf t₀ N φ ∘ Fin.cast hN2.symm)
    exact ⟨d ∘ Fin.cast hN2,
      by rw [hd, show -(2 * ((N / 2 : ℕ) : ℤ) + 1) = -(N : ℤ) by omega, halfSpanEval_comp_cast]⟩

private lemma continuous_circle_coe : Continuous (fun w : Circle ↦ (w : ℂ)) :=
  continuous_subtype_val

/-- Division by `(w : ℂ) - z` preserves `μ`-integrability on `Circle` whenever `‖z‖ ≠ 1`. -/
theorem integrable_div_circle_sub_of_norm_ne_one {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) {z : ℂ} (hzw : ‖z‖ ≠ 1) :
    Integrable (fun w : Circle ↦ g w / ((w : ℂ) - z)) μ := by
  have hpos : 0 < |1 - ‖z‖| := abs_pos.2 (sub_ne_zero.2 hzw.symm)
  have hcont : Continuous (fun w : Circle ↦ ((w : ℂ) - z)⁻¹) :=
    Continuous.inv₀ (continuous_circle_coe.sub continuous_const) fun w h ↦
      hzw (by rw [← sub_eq_zero.1 h, Circle.norm_coe])
  refine Integrable.mono' (hg.norm.mul_const |1 - ‖z‖|⁻¹)
    (hg.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun w ↦ ?_)
  have hge : |1 - ‖z‖| ≤ ‖(w : ℂ) - z‖ := by
    simpa [Circle.norm_coe] using abs_norm_sub_norm_le (w : ℂ) z
  rw [div_eq_mul_inv, norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos hge) (norm_nonneg _)

/-- Multiplication by `branchSqrt t₀` preserves `μ`-integrability on `Circle`. -/
theorem integrable_branchSqrt_mul_circle {t₀ : ℝ} {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) : Integrable (fun w : Circle ↦ branchSqrt t₀ (w : ℂ) * g w) μ :=
  Integrable.mono' hg.norm
    ((((measurable_branchSqrt t₀).comp continuous_circle_coe.measurable).aestronglyMeasurable).mul
      hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Off-circle integral representation of `hybridSecondKindEvenDiff` when `Even N`. -/
theorem hybridSecondKindEvenDiff_apply_of_even {t₀ : ℝ} {μ : Measure Circle} [IsFiniteMeasure μ]
    {N : ℕ} (hN : Even N) {φ : ℂ → ℂ}
    (hφ : ∃ c : Fin (N + 1) → ℂ, φ = halfSpanEval t₀ (-(N : ℤ)) c) {z : ℂ}
    (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) :
    hybridSecondKindEvenDiff t₀ μ N φ z =
      (∫ w : Circle, ((w : ℂ) + z) / ((w : ℂ) - z) * (φ (w : ℂ) - φ z) ∂μ) +
        ∫ w : Circle, φ (w : ℂ) ∂μ := by
  rw [hybridSecondKindEvenDiff]; simp only [hN, ↓reduceDIte, evalLaurent_add, evalLaurent_C,
    evalLaurent_caratheodoryDivDiffPoly (integrable_const (1 : ℂ)) _ hz0 hzw,
    evalLaurent_ofHalfSpanCoeff_even hN hφ]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Off-circle integral representation of `hybridSecondKindEvenDiff` when `Odd N`. -/
theorem hybridSecondKindEvenDiff_apply_of_odd {t₀ : ℝ} {μ : Measure Circle} [IsFiniteMeasure μ]
    {N : ℕ} (hN : Odd N) {φ : ℂ → ℂ}
    (hφ : ∃ c : Fin (N + 1) → ℂ, φ = halfSpanEval t₀ (-(N : ℤ)) c) {z : ℂ}
    (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) :
    hybridSecondKindEvenDiff t₀ μ N φ z =
      halfPow t₀ z (-1) * ∫ w : Circle, ((w : ℂ) + z) / ((w : ℂ) - z) *
        (branchSqrt t₀ (w : ℂ) * φ (w : ℂ) - branchSqrt t₀ z * φ z) ∂μ := by
  have hnot : ¬ Even N := Nat.not_even_iff_odd.2 hN
  obtain ⟨cφ, hcφ⟩ := hφ
  have hφ_int : Integrable (fun w : Circle ↦ φ (w : ℂ)) μ := by
    rw [hcφ]; exact integrable_halfSpanEval_circle t₀ _ cφ μ
  have hcar {u : Circle → ℂ} (hu : Integrable u μ) :
      Integrable (fun w : Circle ↦ ((w : ℂ) + z) / ((w : ℂ) - z) * u w) μ := by
    have hf : (fun w : Circle ↦ ((w : ℂ) + z) / ((w : ℂ) - z) * u w) =
        (fun w : Circle ↦ (u w * (w : ℂ)) / ((w : ℂ) - z)) +
          fun w : Circle ↦ (u w * z) / ((w : ℂ) - z) := funext fun _ ↦ by rw [Pi.add_apply]; ring
    have huw : Integrable (fun w : Circle ↦ u w * (w : ℂ)) μ := Integrable.mono' hu.norm
      (hu.aestronglyMeasurable.mul continuous_circle_coe.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ by simp [Circle.norm_coe])
    rw [hf]; exact (integrable_div_circle_sub_of_norm_ne_one huw hzw).add
      (integrable_div_circle_sub_of_norm_ne_one (hu.mul_const z) hzw)
  rw [hybridSecondKindEvenDiff]; simp only [hnot, ↓reduceDIte]
  rw [secondKindOddOdd_eq_sub t₀ μ _ hz0 hzw, halfSpanEval_odd_cast_eq hnot _ ⟨cφ, hcφ⟩,
    weightedHerglotz_def, Measure.herglotzTransform_def]
  have hmul : φ z * (∫ w : Circle, ((w : ℂ) + z) / ((w : ℂ) - z) ∂μ) =
      halfPow t₀ z (-1) *
        ((branchSqrt t₀ z * φ z) * ∫ w : Circle, ((w : ℂ) + z) / ((w : ℂ) - z) * 1 ∂μ) := by
    have hz1 : halfPow t₀ z (-1) * branchSqrt t₀ z = 1 := by
      rw [← halfPow_one t₀ z, ← halfPow_add hz0]; norm_num
    simp only [mul_one]; rw [← mul_assoc, ← mul_assoc, hz1, one_mul]
  rw [hmul, ← mul_sub, ← integral_const_mul,
    ← integral_sub (hcar (integrable_branchSqrt_mul_circle hφ_int))
      ((hcar (integrable_const (1 : ℂ))).const_mul _)]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma eventually_off_circle_nhdsNE_zero :
    ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ ‖z‖ ≠ 1 := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
    with z hz0 hzball
  have hlt : ‖z‖ < 1 / 2 := by simpa using hzball
  exact ⟨hz0, by linarith⟩

private lemma eventually_off_circle_cobounded :
    ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 ∧ ‖z‖ ≠ 1 := by
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 2] with z hz2
  exact ⟨norm_pos_iff.mp (by linarith), by linarith⟩

/-- Two `halfSpanEval` functions agreeing on `ℂ \ ({0} ∪ Circle)` agree everywhere on `ℂ`. -/
theorem halfSpanEval_eq_of_off_circle {t₀ : ℝ} {start : ℤ} {d : ℕ} {f g : ℂ → ℂ}
    (hf : ∃ c : Fin d → ℂ, f = halfSpanEval t₀ start c)
    (hg : ∃ c : Fin d → ℂ, g = halfSpanEval t₀ start c)
    (heq : ∀ {z : ℂ}, z ≠ 0 → ‖z‖ ≠ 1 → f z = g z) : f = g := by
  obtain ⟨c₁, rfl⟩ := hf; obtain ⟨c₂, rfl⟩ := hg
  have hinf : ({z : ℂ | z ≠ 0 ∧ ‖z‖ ≠ 1}).Infinite := by
    have hinj : Function.Injective (fun n : ℕ ↦ ((n : ℂ) + 2)) := fun a b h ↦
      @Nat.cast_injective ℂ _ _ a b (add_right_cancel h)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    have hnorm : ‖((n : ℂ) + 2)‖ = (n : ℝ) + 2 := by exact_mod_cast Complex.norm_natCast (n + 2)
    exact ⟨norm_pos_iff.mp (by linarith), by linarith⟩
  have hc : c₁ - c₂ = 0 := halfSpanEval_eq_zero_of_infinite (t₀ := t₀) (start := start)
    hinf (by simp) fun z hz ↦ by rw [halfSpanEval_sub, heq hz.1 hz.2, sub_self]
  rw [sub_eq_zero.mp hc]

private lemma halfSpanEval_cons (t₀ : ℝ) (start : ℤ) {m : ℕ} (a : ℂ) (c : Fin m → ℂ) (z : ℂ) :
    halfSpanEval t₀ start (Fin.cons a c) z =
      a * halfPow t₀ z start + halfSpanEval t₀ (start + 2) c z := by
  rw [halfSpanEval_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, Int.ofNat_zero, mul_zero,
    add_zero, halfSpanEval_def]
  congr 1; refine sum_congr rfl fun i _ ↦ ?_
  rw [Fin.cons_succ]; congr 2; simp [Fin.val_succ]; ring

private lemma halfPow_mul_halfSpanEval (t₀ : ℝ) (m start : ℤ) {d : ℕ} (c : Fin d → ℂ) {z : ℂ}
    (hz0 : z ≠ 0) :
    halfPow t₀ z m * halfSpanEval t₀ start c z = halfSpanEval t₀ (start + m) c z := by
  rw [halfSpanEval_def, halfSpanEval_def, Finset.mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_; rw [mul_left_comm, ← halfPow_add hz0]; congr 2; ring

/-- Two-sided asymptotic characterization of `F =O` at `0` and `∞` via vanishing of its truncated
`halfSpanEval` expansions `c₀` and `c_inf`. -/
theorem twoPoint_isBigO_iff_coeff_eq_zero {t₀ : ℝ} {start₀ start_inf M₀ M_inf : ℤ}
    {d₀ d_inf : ℕ} {F : ℂ → ℂ} {c₀ : Fin d₀ → ℂ} {c_inf : Fin d_inf → ℂ}
    (h0 : (fun z ↦ F z - halfSpanEval t₀ start₀ c₀ z) =O[𝓝[≠] (0 : ℂ)] fun z ↦ halfPow t₀ z M₀)
    (hinf : (fun z ↦ F z - halfSpanEval t₀ start_inf c_inf z)
      =O[Bornology.cobounded ℂ] fun z ↦ halfPow t₀ z M_inf)
    (hlow : ∀ u : Fin d₀, start₀ + 2 * (u : ℤ) < M₀)
    (hhigh : ∀ r : Fin d_inf, M_inf < start_inf + 2 * (r : ℤ)) :
    (F =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z M₀) ∧
      F =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z M_inf)) ↔ c₀ = 0 ∧ c_inf = 0 := by
  refine ⟨fun ⟨hO0, hOinf⟩ ↦ ⟨funext fun u ↦
      coeff_eq_zero_of_halfSpanEval_isBigO_zero
        ((hO0.sub h0).congr' (Filter.Eventually.of_forall fun _ ↦ sub_sub_cancel _ _)
          Filter.EventuallyEq.rfl) u (hlow u),
    funext fun r ↦
      coeff_eq_zero_of_halfSpanEval_isBigO_cobounded
        ((hOinf.sub hinf).congr' (Filter.Eventually.of_forall fun _ ↦ sub_sub_cancel _ _)
          Filter.EventuallyEq.rfl) r (hhigh r)⟩, fun ⟨hc0, hcinf⟩ ↦ ?_⟩
  exact ⟨h0.congr' (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [hc0, halfSpanEval_zero_coeff, sub_zero]) Filter.EventuallyEq.rfl,
    hinf.congr' (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [hcinf, halfSpanEval_zero_coeff, sub_zero]) Filter.EventuallyEq.rfl⟩

private lemma weightedHerglotz_series_approx (t₀ : ℝ) {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) (ℓ : ℕ) :
    (fun z ↦ weightedHerglotz μ g z - ∫ w, g w ∂μ -
        halfSpanEval t₀ 2 (fun k : Fin ℓ ↦ 2 * ∫ w, g w * (w : ℂ) ^ (-((k : ℤ) + 1)) ∂μ) z)
        =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (2 * ((ℓ + 1 : ℕ) : ℤ))) ∧
      (fun z ↦ weightedHerglotz μ g z + ∫ w, g w ∂μ -
        halfSpanEval t₀ (-(2 * (ℓ : ℤ)))
          (fun r : Fin ℓ ↦ -2 * ∫ w, g w * (w : ℂ) ^ ((ℓ : ℤ) - (r : ℤ)) ∂μ) z)
        =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(2 * (ℓ : ℤ)) - 2)) := by
  refine ⟨(weightedHerglotz_sub_sum_isBigO_nhdsNE_zero hg ℓ).congr'
      (Filter.Eventually.of_forall fun z ↦ ?_)
      (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [halfPow_two_mul_natCast]),
    (weightedHerglotz_sub_sum_isBigO_cobounded hg ℓ).congr'
      (Filter.Eventually.of_forall fun z ↦ ?_)
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [show -(2 * (ℓ : ℤ)) - 2 = 2 * -((ℓ : ℤ) + 1) by ring, halfPow_two_mul])⟩
  · dsimp only; rw [halfSpanEval_def, ← Fin.sum_univ_eq_sum_range, sub_sub]
    congr 2; rw [Finset.mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
    rw [show (2 : ℤ) + 2 * (k : ℤ) = 2 * (((k : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
      halfPow_two_mul_natCast]; ring
  · dsimp only; rw [halfSpanEval_def, ← Equiv.sum_comp Fin.revPerm, ← Fin.sum_univ_eq_sum_range]
    simp only [Fin.revPerm_apply]
    have hsum : (∑ k : Fin ℓ,
          (-2 * ∫ w, g w * (w : ℂ) ^ ((ℓ : ℤ) - ((Fin.rev k : Fin ℓ) : ℤ)) ∂μ) *
            halfPow t₀ z (-(2 * (ℓ : ℤ)) + 2 * ((Fin.rev k : Fin ℓ) : ℤ))) =
        -(2 * ∑ k : Fin ℓ, (∫ w, g w * (w : ℂ) ^ ((k : ℤ) + 1) ∂μ) * z ^ (-((k : ℤ) + 1))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine sum_congr rfl fun k _ ↦ ?_
      have hrev : ((Fin.rev k : Fin ℓ) : ℤ) = (ℓ : ℤ) - ((k : ℤ) + 1) := by
        rw [Fin.val_rev, Nat.cast_sub k.isLt]; push_cast; ring
      rw [hrev, show (ℓ : ℤ) - ((ℓ : ℤ) - ((k : ℤ) + 1)) = (k : ℤ) + 1 by ring,
        show -(2 * (ℓ : ℤ)) + 2 * ((ℓ : ℤ) - ((k : ℤ) + 1)) = 2 * (-((k : ℤ) + 1)) by ring,
        halfPow_two_mul]; ring
    rw [hsum]; ring

/-- Base-level (`m = 0`) two-point asymptotic bounds for `weightedHerglotz μ g z + ∫ g ∂μ`. -/
theorem weightedHerglotz_add_integral_base_isBigO (t₀ : ℝ) {μ : Measure Circle}
    {g : Circle → ℂ} (hg : Integrable g μ) :
    (fun z ↦ weightedHerglotz μ g z + ∫ w, g w ∂μ)
        =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z 0) ∧
      (fun z ↦ weightedHerglotz μ g z + ∫ w, g w ∂μ)
        =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-2)) := by
  obtain ⟨h0, hinf⟩ := weightedHerglotz_series_approx t₀ hg 0
  have h0' : (fun z ↦ weightedHerglotz μ g z - ∫ w, g w ∂μ)
      =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z 0) :=
    (h0.congr' (Filter.Eventually.of_forall fun _ ↦ by dsimp only; simp)
      Filter.EventuallyEq.rfl).trans (isBigO_halfPow_nhdsNE_zero (by omega))
  have hconst : (fun _ : ℂ ↦ 2 * ∫ w, g w ∂μ) =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z 0) := by
    simpa only [halfPow_zero, mul_one] using
      (isBigO_refl (fun z : ℂ ↦ halfPow t₀ z 0) (𝓝[≠] (0 : ℂ))).const_mul_left (2 * ∫ w, g w ∂μ)
  exact ⟨(h0'.add hconst).congr' (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
      Filter.EventuallyEq.rfl,
    hinf.congr' (Filter.Eventually.of_forall fun _ ↦ by dsimp only; simp)
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; norm_num)⟩

/-- Equivalence between two-point `IsBigO` order `(2 * ℓ, -2 * ℓ - 2)` of
`weightedHerglotz μ φ + ∫ φ ∂μ` and the `2 * ℓ` Laurent orthogonality relations. -/
theorem weightedHerglotz_add_integral_isBigO_iff_orthog (t₀ : ℝ) {μ : Measure Circle}
    {φ : ℂ → ℂ} (hφ : Integrable (fun w : Circle ↦ φ (w : ℂ)) μ) (ℓ : ℕ) :
    ((fun z ↦ weightedHerglotz μ (fun w ↦ φ (w : ℂ)) z + ∫ w : Circle, φ (w : ℂ) ∂μ)
        =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z ((2 * ℓ : ℕ) : ℤ)) ∧
      (fun z ↦ weightedHerglotz μ (fun w ↦ φ (w : ℂ)) z + ∫ w : Circle, φ (w : ℂ) ∂μ)
        =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-((2 * ℓ : ℕ) : ℤ) - 2))) ↔
      ∀ s : Fin (2 * ℓ),
        ∫ w : Circle, φ (w : ℂ) * halfPow t₀ (w : ℂ) (((2 * ℓ : ℕ) : ℤ) - 2 * (s : ℤ)) ∂μ = 0 := by
  cases ℓ with
  | zero =>
    exact ⟨fun _ s ↦ s.elim0,
      fun _ ↦ by simpa using weightedHerglotz_add_integral_base_isBigO t₀ hφ⟩
  | succ m =>
    set ℓ := m + 1
    obtain ⟨hs0, _⟩ := weightedHerglotz_series_approx t₀ hφ m
    obtain ⟨_, hsinf'⟩ := weightedHerglotz_series_approx t₀ hφ ℓ
    let d₀ : Fin m → ℂ := fun k ↦ 2 * ∫ w : Circle, φ (w : ℂ) * (w : ℂ) ^ (-((k : ℤ) + 1)) ∂μ
    let c₀ : Fin ℓ → ℂ := Fin.cons (2 * ∫ w : Circle, φ (w : ℂ) ∂μ) d₀
    let c_inf : Fin ℓ → ℂ :=
      fun r ↦ -2 * ∫ w : Circle, φ (w : ℂ) * (w : ℂ) ^ ((ℓ : ℤ) - (r : ℤ)) ∂μ
    have hdiff0 : (fun z ↦ (weightedHerglotz μ (fun w ↦ φ (w : ℂ)) z + ∫ w : Circle, φ (w : ℂ) ∂μ) -
        halfSpanEval t₀ 0 c₀ z) =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z ((2 * ℓ : ℕ) : ℤ)) :=
      hs0.congr' (Filter.Eventually.of_forall fun z ↦ by
          dsimp only [c₀]; rw [halfSpanEval_cons, halfPow_zero, mul_one, zero_add]; ring)
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only; congr 1)
    have hdiff_inf : (fun z ↦
        (weightedHerglotz μ (fun w ↦ φ (w : ℂ)) z + ∫ w : Circle, φ (w : ℂ) ∂μ) -
          halfSpanEval t₀ (-(2 * (ℓ : ℤ))) c_inf z)
        =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-((2 * ℓ : ℕ) : ℤ) - 2)) :=
      hsinf'.congr' Filter.EventuallyEq.rfl
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only; congr 1)
    have hzpow_orth (k : ℤ) : (∫ w : Circle, φ (w : ℂ) * (w : ℂ) ^ k ∂μ) =
        ∫ w : Circle, φ (w : ℂ) * halfPow t₀ (w : ℂ) (2 * k) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [halfPow_two_mul])
    refine (twoPoint_isBigO_iff_coeff_eq_zero hdiff0 hdiff_inf
      (fun u ↦ by have := u.isLt; omega) (fun _ ↦ by omega)).trans ⟨fun ⟨hc0, hcinf⟩ s ↦ ?_,
        fun horth ↦ ⟨funext fun u ↦ ?_, funext fun r ↦ ?_⟩⟩
    · by_cases hs : (s : ℕ) < ℓ
      · have hr : c_inf ⟨s, hs⟩ = 0 := congrFun hcinf ⟨s, hs⟩
        dsimp only [c_inf] at hr; rw [hzpow_orth] at hr
        rw [show ((2 * ℓ : ℕ) : ℤ) - 2 * (s : ℤ) = 2 * ((ℓ : ℤ) - (s : ℤ)) by omega]
        exact (mul_eq_zero.mp hr).resolve_left (by norm_num)
      · by_cases hseq : (s : ℕ) = ℓ
        · have h0 := congrFun hc0 0; simp only [c₀, Fin.cons_zero, Pi.zero_apply] at h0
          rw [show ((2 * ℓ : ℕ) : ℤ) - 2 * (s : ℤ) = 0 by omega]
          simpa using (mul_eq_zero.mp h0).resolve_left two_ne_zero
        · let k : Fin m := ⟨(s : ℕ) - (ℓ + 1), by have := s.isLt; omega⟩
          have hk := congrFun hc0 k.succ; simp only [c₀, d₀, Fin.cons_succ, Pi.zero_apply] at hk
          rw [hzpow_orth] at hk
          rw [show ((2 * ℓ : ℕ) : ℤ) - 2 * (s : ℤ) = 2 * -((k : ℤ) + 1) by
            change _ = 2 * -((((s : ℕ) - (ℓ + 1) : ℕ) : ℤ) + 1); omega]
          exact (mul_eq_zero.mp hk).resolve_left two_ne_zero
    · refine Fin.cases ?_ (fun k ↦ ?_) u
      · rw [show c₀ 0 = 2 * ∫ w : Circle, φ (w : ℂ) ∂μ from rfl, Pi.zero_apply]
        have hs := horth ⟨ℓ, by omega⟩
        rw [show ((2 * ℓ : ℕ) : ℤ) - 2 * (ℓ : ℤ) = 0 by omega] at hs
        have hs' : ∫ w : Circle, φ (w : ℂ) ∂μ = 0 := by simpa using hs
        rw [hs', mul_zero]
      · rw [show c₀ k.succ = d₀ k from Fin.cons_succ _ _ k, Pi.zero_apply]
        dsimp only [d₀]; rw [hzpow_orth]
        rw [show 2 * -((k : ℤ) + 1) =
          ((2 * ℓ : ℕ) : ℤ) - 2 * ((ℓ + 1 + (k : ℕ) : ℕ) : ℤ) by omega,
          horth ⟨ℓ + 1 + k, by have := k.isLt; omega⟩, mul_zero]
    · dsimp only [c_inf, Pi.zero_apply]; rw [hzpow_orth]
      rw [show 2 * ((ℓ : ℤ) - (r : ℤ)) = ((2 * ℓ : ℕ) : ℤ) - 2 * (r : ℤ) by omega,
        horth ⟨r, by have := r.isLt; omega⟩, mul_zero]

private lemma halfPow_neg_one_mul_weightedHerglotz_base_isBigO (t₀ : ℝ) {μ : Measure Circle}
    {g : Circle → ℂ} (hg : Integrable g μ) :
    (fun z ↦ halfPow t₀ z (-1) * weightedHerglotz μ g z - (∫ w, g w ∂μ) * halfPow t₀ z (-1))
        =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z 1) ∧
      (fun z ↦ halfPow t₀ z (-1) * weightedHerglotz μ g z + (∫ w, g w ∂μ) * halfPow t₀ z (-1))
        =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-3)) := by
  obtain ⟨h0, hinf⟩ := weightedHerglotz_series_approx t₀ hg 0
  refine ⟨((isBigO_refl (fun z ↦ halfPow t₀ z (-1)) (𝓝[≠] (0 : ℂ))).mul h0).congr'
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; simp; ring) ?_,
    ((isBigO_refl (fun z ↦ halfPow t₀ z (-1)) (Bornology.cobounded ℂ)).mul hinf).congr'
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; simp; ring) ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz0
    rw [← halfPow_add hz0]; norm_num
  · filter_upwards [eventually_off_circle_cobounded] with z ⟨hz0, _⟩
    rw [← halfPow_add hz0]; norm_num

private lemma halfPow_neg_one_mul_weightedHerglotz_isBigO_iff_orthog (t₀ : ℝ) {μ : Measure Circle}
    {φ : ℂ → ℂ} (hφ : Integrable (fun w : Circle ↦ φ (w : ℂ)) μ) (ℓ : ℕ) :
    ((fun z ↦ halfPow t₀ z (-1) *
        weightedHerglotz μ (fun w ↦ branchSqrt t₀ (w : ℂ) * φ (w : ℂ)) z)
        =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z ((2 * ℓ + 1 : ℕ) : ℤ)) ∧
      (fun z ↦ halfPow t₀ z (-1) *
        weightedHerglotz μ (fun w ↦ branchSqrt t₀ (w : ℂ) * φ (w : ℂ)) z)
        =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-((2 * ℓ + 1 : ℕ) : ℤ) - 2))) ↔
      ∀ s : Fin (2 * ℓ + 1),
        ∫ w : Circle,
          φ (w : ℂ) * halfPow t₀ (w : ℂ) (((2 * ℓ + 1 : ℕ) : ℤ) - 2 * (s : ℤ)) ∂μ = 0 := by
  set g : Circle → ℂ := fun w ↦ branchSqrt t₀ (w : ℂ) * φ (w : ℂ)
  obtain ⟨hs0, hsinf⟩ := weightedHerglotz_series_approx t₀ (integrable_branchSqrt_mul_circle hφ) ℓ
  set H₁ : ℂ → ℂ := fun z ↦ halfPow t₀ z (-1) * weightedHerglotz μ g z
  let d₀ : Fin ℓ → ℂ := fun k ↦ 2 * ∫ w, g w * (w : ℂ) ^ (-((k : ℤ) + 1)) ∂μ
  let c₀ : Fin (ℓ + 1) → ℂ := Fin.cons (∫ w, g w ∂μ) d₀
  let c_inf : Fin ℓ → ℂ := fun r ↦ -2 * ∫ w, g w * (w : ℂ) ^ ((ℓ : ℤ) - (r : ℤ)) ∂μ
  have hg_orth (k : ℤ) : (∫ w, g w * (w : ℂ) ^ k ∂μ) =
      ∫ w : Circle, φ (w : ℂ) * halfPow t₀ (w : ℂ) (1 + 2 * k) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
      change (branchSqrt t₀ (w : ℂ) * φ (w : ℂ)) * _ = _
      rw [← halfPow_one t₀ (w : ℂ), ← halfPow_two_mul t₀ (w : ℂ) k,
        mul_comm (halfPow t₀ (w : ℂ) 1), mul_assoc, ← halfPow_add_circle])
  have hg_int : ∫ w, g w ∂μ = ∫ w : Circle, φ (w : ℂ) * halfPow t₀ (w : ℂ) 1 ∂μ := by
    simpa using hg_orth 0
  have hdiff0 : (fun z ↦ H₁ z - halfSpanEval t₀ (-1) c₀ z)
      =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z ((2 * ℓ + 1 : ℕ) : ℤ)) :=
    ((isBigO_refl (fun z ↦ halfPow t₀ z (-1)) (𝓝[≠] (0 : ℂ))).mul hs0).congr'
      (by filter_upwards [self_mem_nhdsWithin] with z hz0
          change halfPow t₀ z (-1) * _ = H₁ z - halfSpanEval t₀ (-1) (Fin.cons _ d₀) z
          rw [halfSpanEval_cons, show (-1 : ℤ) + 2 = 2 + (-1) by ring,
            ← halfPow_mul_halfSpanEval t₀ (-1) 2 d₀ hz0]; ring)
      (by filter_upwards [self_mem_nhdsWithin] with z hz0
          rw [← halfPow_add hz0]; congr 1; omega)
  have hdiff_inf : (fun z ↦ H₁ z + (∫ w, g w ∂μ) * halfPow t₀ z (-1) -
      halfSpanEval t₀ (-(2 * (ℓ : ℤ)) - 1) c_inf z)
      =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-((2 * ℓ + 1 : ℕ) : ℤ) - 2)) :=
    ((isBigO_refl (fun z ↦ halfPow t₀ z (-1)) (Bornology.cobounded ℂ)).mul hsinf).congr'
      (by filter_upwards [eventually_off_circle_cobounded] with z ⟨hz0, _⟩
          rw [show -(2 * (ℓ : ℤ)) - 1 = -(2 * (ℓ : ℤ)) + (-1) by ring,
            ← halfPow_mul_halfSpanEval t₀ (-1) (-(2 * (ℓ : ℤ))) c_inf hz0]
          change halfPow t₀ z (-1) * _ = halfPow t₀ z (-1) * weightedHerglotz μ g z + _ - _; ring)
      (by filter_upwards [eventually_off_circle_cobounded] with z ⟨hz0, _⟩
          rw [← halfPow_add hz0]; congr 1; omega)
  constructor
  · rintro ⟨hO0, hOinf⟩ s
    have hc0 : ∀ u : Fin (ℓ + 1), c₀ u = 0 := fun u ↦
      coeff_eq_zero_of_halfSpanEval_isBigO_zero
        ((hO0.sub hdiff0).congr' (Filter.Eventually.of_forall fun _ ↦ sub_sub_cancel _ _)
          Filter.EventuallyEq.rfl) u (by have := u.isLt; omega)
    have hg0 : ∫ w, g w ∂μ = 0 := by simpa [c₀] using hc0 0
    have hdiff_inf' : (fun z ↦ H₁ z - halfSpanEval t₀ (-(2 * (ℓ : ℤ)) - 1) c_inf z)
        =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-((2 * ℓ + 1 : ℕ) : ℤ) - 2)) :=
      hdiff_inf.congr' (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; rw [hg0, zero_mul, add_zero]) Filter.EventuallyEq.rfl
    have hcinf : ∀ r : Fin ℓ, c_inf r = 0 := fun r ↦
      coeff_eq_zero_of_halfSpanEval_isBigO_cobounded
        ((hOinf.sub hdiff_inf').congr' (Filter.Eventually.of_forall fun _ ↦ sub_sub_cancel _ _)
          Filter.EventuallyEq.rfl) r (by omega)
    by_cases hs : (s : ℕ) < ℓ
    · have hr := hcinf ⟨s, hs⟩; dsimp only [c_inf] at hr; rw [hg_orth] at hr
      rw [show ((2 * ℓ + 1 : ℕ) : ℤ) - 2 * (s : ℤ) = 1 + 2 * ((ℓ : ℤ) - (s : ℤ)) by omega]
      exact (mul_eq_zero.mp hr).resolve_left (by norm_num)
    · by_cases hseq : (s : ℕ) = ℓ
      · rw [show ((2 * ℓ + 1 : ℕ) : ℤ) - 2 * (s : ℤ) = 1 by omega, ← hg_int]; exact hg0
      · let k : Fin ℓ := ⟨(s : ℕ) - (ℓ + 1), by have := s.isLt; omega⟩
        have hk := hc0 k.succ; simp only [c₀, d₀, Fin.cons_succ] at hk; rw [hg_orth] at hk
        rw [show ((2 * ℓ + 1 : ℕ) : ℤ) - 2 * (s : ℤ) = 1 + 2 * -((k : ℤ) + 1) by
          change _ = 1 + 2 * -((((s : ℕ) - (ℓ + 1) : ℕ) : ℤ) + 1); omega]
        exact (mul_eq_zero.mp hk).resolve_left two_ne_zero
  · intro horth
    have hg0 : ∫ w, g w ∂μ = 0 := by
      rw [hg_int]
      simpa [show ((2 * ℓ + 1 : ℕ) : ℤ) - 2 * (ℓ : ℤ) = 1 by omega] using horth ⟨ℓ, by omega⟩
    have hc0_eq : c₀ = 0 := funext fun u ↦ Fin.cases
      (by simp [c₀, hg0])
      (fun k ↦ by
        simp only [c₀, d₀, Fin.cons_succ, Pi.zero_apply]; rw [hg_orth]
        rw [show 1 + 2 * -((k : ℤ) + 1) =
          ((2 * ℓ + 1 : ℕ) : ℤ) - 2 * ((ℓ + 1 + (k : ℕ) : ℕ) : ℤ) by omega,
          horth ⟨ℓ + 1 + k, by have := k.isLt; omega⟩, mul_zero]) u
    have hcinf_eq : c_inf = 0 := funext fun r ↦ by
      dsimp only [c_inf, Pi.zero_apply]; rw [hg_orth]
      rw [show 1 + 2 * ((ℓ : ℤ) - (r : ℤ)) = ((2 * ℓ + 1 : ℕ) : ℤ) - 2 * (r : ℤ) by omega,
        horth ⟨r, by have := r.isLt; omega⟩, mul_zero]
    exact ⟨hdiff0.congr' (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; rw [hc0_eq, halfSpanEval_zero_coeff, sub_zero]) Filter.EventuallyEq.rfl,
      hdiff_inf.congr' (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; rw [hcinf_eq, halfSpanEval_zero_coeff, hg0, zero_mul, add_zero, sub_zero])
        Filter.EventuallyEq.rfl⟩

/-- Liouville uniqueness reduction for single-measure Hermite–Padé components whose candidate
second-kind function `ψ₀` produces a remainder `R` of base asymptotic order `(b₀, b_inf)` with
`b_inf < b₀`. -/
theorem component_iff_of_rem_isBigO {t₀ : ℝ} {start b₀ b_inf : ℤ} {D m : ℕ}
    {φ K ψ ψ₀ R : ℂ → ℂ} {P : Prop} (hd₀ : ∃ d₀ : Fin D → ℂ, ψ₀ = halfSpanEval t₀ start d₀)
    (hb : b_inf < b₀) (hb0_le : b₀ ≤ (m : ℤ)) (hbinf_ge : -(m : ℤ) - 2 ≤ b_inf)
    (hrem : ∀ {z : ℂ}, z ≠ 0 → ‖z‖ ≠ 1 → φ z * K z + ψ₀ z = R z)
    (hbase0 : R =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z b₀))
    (hbase_inf : R =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z b_inf))
    (hR_iff : (R =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (m : ℤ)) ∧
      R =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(m : ℤ) - 2))) ↔ P) :
    ((∃ d : Fin D → ℂ, ψ = halfSpanEval t₀ start d) ∧
        (fun z ↦ φ z * K z + ψ z) =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (m : ℤ)) ∧
        (fun z ↦ φ z * K z + ψ z) =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(m : ℤ) - 2))) ↔
      P ∧ ψ = ψ₀ := by
  obtain ⟨d₀, rfl⟩ := hd₀; constructor
  · rintro ⟨⟨d, hd⟩, hO0, hOinf⟩
    have h1 : halfSpanEval t₀ start (d - d₀) =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z b₀) :=
      ((hO0.trans (isBigO_halfPow_nhdsNE_zero hb0_le)).sub hbase0).congr'
        (by filter_upwards [eventually_off_circle_nhdsNE_zero] with z ⟨hz0, hzw⟩
            rw [← hrem hz0 hzw, hd, halfSpanEval_sub]; ring) Filter.EventuallyEq.rfl
    have h2 : halfSpanEval t₀ start (d - d₀) =O[Bornology.cobounded ℂ]
        (fun z ↦ halfPow t₀ z b_inf) :=
      ((hOinf.trans (isBigO_halfPow_cobounded hbinf_ge)).sub hbase_inf).congr'
        (by filter_upwards [eventually_off_circle_cobounded] with z ⟨hz0, hzw⟩
            rw [← hrem hz0 hzw, hd, halfSpanEval_sub]; ring) Filter.EventuallyEq.rfl
    have hψ : ψ = halfSpanEval t₀ start d₀ := by
      rw [hd, sub_eq_zero.mp (eq_zero_of_halfSpanEval_isBigO_zero_and_cobounded h1 h2 hb)]
    exact ⟨hR_iff.mp
      ⟨hO0.congr' (by filter_upwards [eventually_off_circle_nhdsNE_zero] with z ⟨hz0, hzw⟩
                      rw [hψ]; exact hrem hz0 hzw) Filter.EventuallyEq.rfl,
       hOinf.congr' (by filter_upwards [eventually_off_circle_cobounded] with z ⟨hz0, hzw⟩
                        rw [hψ]; exact hrem hz0 hzw) Filter.EventuallyEq.rfl⟩, hψ⟩
  · rintro ⟨hP, rfl⟩; obtain ⟨hO0, hOinf⟩ := hR_iff.mpr hP
    exact ⟨⟨d₀, rfl⟩,
      hO0.congr' (by filter_upwards [eventually_off_circle_nhdsNE_zero] with z ⟨hz0, hzw⟩
                     exact (hrem hz0 hzw).symm) Filter.EventuallyEq.rfl,
      hOinf.congr' (by filter_upwards [eventually_off_circle_cobounded] with z ⟨hz0, hzw⟩
                       exact (hrem hz0 hzw).symm) Filter.EventuallyEq.rfl⟩

/-- Single-measure even-difference (`Even (N - m)`) Hermite–Padé equivalence: two-point
approximation of `μ.herglotzTransform` holds if and only if `φ` satisfies the `m` half-integer
orthogonality conditions and `ψ` equals `hybridSecondKindEvenDiff t₀ μ N φ`. -/
theorem evenDiff_hermitePade_iff (t₀ : ℝ) (μ : Measure Circle) [IsFiniteMeasure μ]
    {N m : ℕ} (hmN : m ≤ N) (heven : Even (N - m)) {φ ψ : ℂ → ℂ}
    (hφ : ∃ c : Fin (N + 1) → ℂ, φ = halfSpanEval t₀ (-(N : ℤ)) c) :
    ((∃ d : Fin (N + 1) → ℂ, ψ = halfSpanEval t₀ (-(N : ℤ)) d) ∧
        (fun z ↦ φ z * μ.herglotzTransform z + ψ z)
          =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (m : ℤ)) ∧
        (fun z ↦ φ z * μ.herglotzTransform z + ψ z)
          =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(m : ℤ) - 2))) ↔
      (∀ s : Fin m,
        ∫ w : Circle, φ (w : ℂ) * halfPow t₀ (w : ℂ) ((m : ℤ) - 2 * (s : ℤ)) ∂μ = 0) ∧
      ψ = hybridSecondKindEvenDiff t₀ μ N φ := by
  obtain ⟨cφ, hcφ⟩ := hφ
  have hφ_int : Integrable (fun w : Circle ↦ φ (w : ℂ)) μ := by
    rw [hcφ]; exact integrable_halfSpanEval_circle t₀ _ cφ μ
  set ψ₀ := hybridSecondKindEvenDiff t₀ μ N φ
  obtain ⟨d₀, hd₀⟩ := exists_halfSpanEval_hybridSecondKindEvenDiff t₀ μ N φ
  by_cases hN : Even N
  · have hm : Even m := by obtain ⟨a, ha⟩ := hN; obtain ⟨b, hb⟩ := heven; refine ⟨a - b, ?_⟩; omega
    have hm_eq : m = 2 * (m / 2) := by obtain ⟨k, rfl⟩ := hm; omega
    have hrem : ∀ {z : ℂ}, z ≠ 0 → ‖z‖ ≠ 1 →
        φ z * μ.herglotzTransform z + ψ₀ z =
          weightedHerglotz μ (fun w ↦ φ (w : ℂ)) z + ∫ w : Circle, φ (w : ℂ) ∂μ := fun hz0 hzw ↦ by
      change _ + hybridSecondKindEvenDiff t₀ μ N φ _ = _
      rw [hybridSecondKindEvenDiff]; simp only [hN, ↓reduceDIte, evalLaurent_add, evalLaurent_C,
        evalLaurent_caratheodoryDivDiffPoly_eq_sub (integrable_const (1 : ℂ)) _ hz0 hzw,
        evalLaurent_ofHalfSpanCoeff_even hN ⟨cφ, hcφ⟩, weightedHerglotz_one]
      rw [show (fun w : Circle ↦ φ (w : ℂ) * (1 : ℂ)) = fun w : Circle ↦ φ (w : ℂ) from
        funext fun _ ↦ mul_one _]; ring
    obtain ⟨hb0, hbinf⟩ := weightedHerglotz_add_integral_base_isBigO t₀ hφ_int
    exact component_iff_of_rem_isBigO ⟨d₀, hd₀⟩ (by omega) (by omega) (by omega) hrem hb0 hbinf
      (by conv_lhs => rw [hm_eq]
          conv_rhs => rw [hm_eq]
          exact weightedHerglotz_add_integral_isBigO_iff_orthog t₀ hφ_int (m / 2))
  · have hN_odd : Odd N := Nat.not_even_iff_odd.mp hN
    have hm_odd : Odd m := by
      obtain ⟨a, ha⟩ := hN_odd; obtain ⟨b, hb⟩ := heven; refine ⟨a - b, ?_⟩; omega
    obtain ⟨ℓ, rfl⟩ := hm_odd
    set M := N / 2; have hN_eq : N = 2 * M + 1 := by obtain ⟨k, rfl⟩ := hN_odd; omega
    set g : Circle → ℂ := fun w ↦ branchSqrt t₀ (w : ℂ) * φ (w : ℂ)
    have hrem : ∀ {z : ℂ}, z ≠ 0 → ‖z‖ ≠ 1 →
        φ z * μ.herglotzTransform z + ψ₀ z = halfPow t₀ z (-1) * weightedHerglotz μ g z :=
      fun hz0 hzw ↦ by
        change _ + hybridSecondKindEvenDiff t₀ μ N φ _ = _
        rw [hybridSecondKindEvenDiff]; simp only [hN, ↓reduceDIte]
        rw [secondKindOddOdd_eq_sub t₀ μ _ hz0 hzw, halfSpanEval_odd_cast_eq hN _ ⟨cφ, hcφ⟩]; ring
    have hbase := halfPow_neg_one_mul_weightedHerglotz_base_isBigO t₀
      (integrable_branchSqrt_mul_circle (t₀ := t₀) hφ_int)
    constructor
    · rintro ⟨⟨d, hd⟩, hO0, hOinf⟩
      have hψ_eq : ψ = ψ₀ := by
        let e : Fin (2 * M + 2) → ℂ := (d - d₀) ∘ Fin.cast (by omega : 2 * M + 2 = N + 1)
        let mIdx : Fin (2 * M + 2) := ⟨M, by omega⟩
        let a₀ : ℂ := ∫ w, g w ∂μ
        let sVec : Fin (2 * M + 2) → ℂ := Pi.single mIdx a₀
        have hsingle : ∀ z : ℂ, halfSpanEval t₀ (-(2 * (M : ℤ) + 1)) sVec z =
            a₀ * halfPow t₀ z (-1) := fun z ↦ by
          rw [halfSpanEval_def, Finset.sum_eq_single mIdx]
          · simp [sVec, mIdx]
          · intro u _ hum; simp [sVec, Pi.single_eq_of_ne hum]
          · exact fun hm ↦ (hm (mem_univ mIdx)).elim
        have he_eval : ∀ z : ℂ, halfSpanEval t₀ (-(2 * (M : ℤ) + 1)) e z = ψ z - ψ₀ z := fun z ↦ by
          change halfSpanEval t₀ _ _ z = ψ z - hybridSecondKindEvenDiff t₀ μ N φ z
          rw [show -(2 * (M : ℤ) + 1) = -(N : ℤ) by omega, halfSpanEval_comp_cast, halfSpanEval_sub,
            hd, hd₀]
        have h1 : halfSpanEval t₀ (-(2 * (M : ℤ) + 1)) (e + sVec)
            =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z 1) :=
          ((hO0.trans (isBigO_halfPow_nhdsNE_zero (by omega))).sub hbase.1).congr'
            (by filter_upwards [eventually_off_circle_nhdsNE_zero] with z ⟨hz0, hzw⟩
                rw [← hrem hz0 hzw, halfSpanEval_add, he_eval, hsingle]; ring)
            Filter.EventuallyEq.rfl
        have h2 : halfSpanEval t₀ (-(2 * (M : ℤ) + 1)) (e - sVec)
            =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-3)) :=
          ((hOinf.trans (isBigO_halfPow_cobounded (by omega))).sub hbase.2).congr'
            (by filter_upwards [eventually_off_circle_cobounded] with z ⟨hz0, hzw⟩
                rw [← hrem hz0 hzw, halfSpanEval_sub, he_eval, hsingle]; ring)
            Filter.EventuallyEq.rfl
        have hlow (s : Fin (2 * M + 2)) (hs : (s : ℕ) ≤ M) : (e + sVec) s = 0 :=
          coeff_eq_zero_of_halfSpanEval_isBigO_zero h1 s (by omega)
        have hhigh (s : Fin (2 * M + 2)) (hs : M ≤ (s : ℕ)) : (e - sVec) s = 0 :=
          coeff_eq_zero_of_halfSpanEval_isBigO_cobounded h2 s (by omega)
        have hm1 := hlow mIdx le_rfl; have hm2 := hhigh mIdx le_rfl
        simp only [sVec, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hm1 hm2
        have ha0 : a₀ = 0 := (mul_eq_zero.mp
          (by linear_combination hm1 - hm2 : (2 : ℂ) * a₀ = 0)).resolve_left two_ne_zero
        have he0 : e = 0 := funext fun s ↦ by
          by_cases hs : (s : ℕ) ≤ M
          · simpa [sVec, ha0] using hlow s hs
          · simpa [sVec, ha0] using hhigh s (by omega)
        exact funext fun z ↦ sub_eq_zero.mp (by rw [← he_eval z, he0, halfSpanEval_zero_coeff])
      refine ⟨?_, hψ_eq⟩
      exact (halfPow_neg_one_mul_weightedHerglotz_isBigO_iff_orthog t₀ hφ_int ℓ).mp
        ⟨hO0.congr' (by filter_upwards [eventually_off_circle_nhdsNE_zero] with z ⟨hz0, hzw⟩
                        rw [hψ_eq]; exact hrem hz0 hzw) Filter.EventuallyEq.rfl,
         hOinf.congr' (by filter_upwards [eventually_off_circle_cobounded] with z ⟨hz0, hzw⟩
                          rw [hψ_eq]; exact hrem hz0 hzw) Filter.EventuallyEq.rfl⟩
    · rintro ⟨horth, rfl⟩
      obtain ⟨hO0, hOinf⟩ :=
        (halfPow_neg_one_mul_weightedHerglotz_isBigO_iff_orthog t₀ hφ_int ℓ).mpr horth
      exact ⟨⟨d₀, hd₀⟩,
        hO0.congr' (by filter_upwards [eventually_off_circle_nhdsNE_zero] with z ⟨hz0, hzw⟩
                       exact (hrem hz0 hzw).symm) Filter.EventuallyEq.rfl,
        hOinf.congr' (by filter_upwards [eventually_off_circle_cobounded] with z ⟨hz0, hzw⟩
                         exact (hrem hz0 hzw).symm) Filter.EventuallyEq.rfl⟩

/-- Every `monicPhiAnsatz` function lies in `halfSpanEval t₀ (-N)` via `Fin.snoc c 1`. -/
theorem monicPhiAnsatz_eq_halfSpanEval_snoc (t₀ : ℝ) (N : ℕ) (c : Fin N → ℂ) :
    monicPhiAnsatz t₀ N c = halfSpanEval t₀ (-(N : ℤ)) (Fin.snoc c 1) := by
  funext z
  rw [halfSpanEval_def, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.val_last, one_mul,
    monicPhiAnsatz_def, halfSpanEval_def, add_comm, show -(N : ℤ) + 2 * (N : ℤ) = (N : ℤ) by ring]
  congr 1; exact sum_congr rfl fun s _ ↦ by simp [Fin.snoc_castSucc, Fin.val_castSucc]

/-- Shared characterization bridge reducing monic Hermite–Padé solvability to `IsMonicPhi`. -/
theorem monic_exists_iff_isMonicPhi_of_char (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) {S : (ℂ → ℂ) → (Fin r → ℂ → ℂ) → Prop} (ψ_of : (ℂ → ℂ) → Fin r → ℂ → ℂ)
    (hchar : ∀ φ ψ, S φ ψ ↔
      (∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
        (∀ (j : Fin r) (s : Fin (n j)),
          ∫ z : Circle, φ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0) ∧
        ∀ j : Fin r, ψ j = ψ_of φ j)
    (φ : ℂ → ℂ) :
    ((∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
      ∃ ψ, S φ ψ) ↔ IsMonicPhi t₀ μ n φ := by
  rw [isMonicPhi_def]; refine and_congr_right fun ⟨c, hc⟩ ↦ ?_
  have hφ : ∃ c' : Fin (multiIndexNorm n + 1) → ℂ,
      φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c' :=
    ⟨Fin.snoc c 1, hc.trans (monicPhiAnsatz_eq_halfSpanEval_snoc t₀ _ c)⟩
  exact ⟨fun ⟨ψ, hsol⟩ ↦ ((hchar φ ψ).mp hsol).2.1,
    fun horth ↦ ⟨ψ_of φ, (hchar φ _).mpr ⟨hφ, horth, fun _ ↦ rfl⟩⟩⟩

/-! ### Section 2: All Odd `n_j` and Odd `|n|` (Section 6.2) -/

/-- Two-point Type II Hermite–Padé approximation problem for Carathéodory functions
`(μ j).herglotzTransform` when `φ` and all `ψ j` lie in `halfSpanEval t₀ (-|n|)`. -/
def IsTypeIIHermitePadeOddOdd (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) : Prop :=
  (∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
    (∀ j, ∃ d : Fin (multiIndexNorm n + 1) → ℂ, ψ j = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) d) ∧
    (∀ j, (fun z ↦ φ z * (μ j).herglotzTransform z + ψ j z)
      =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (n j : ℤ))) ∧
    ∀ j, (fun z ↦ φ z * (μ j).herglotzTransform z + ψ j z)
      =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(n j : ℤ) - 2))

theorem isTypeIIHermitePadeOddOdd_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) :
    IsTypeIIHermitePadeOddOdd t₀ μ n φ ψ ↔
      (∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
        (∀ j, ∃ d : Fin (multiIndexNorm n + 1) → ℂ,
          ψ j = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) d) ∧
        (∀ j, (fun z ↦ φ z * (μ j).herglotzTransform z + ψ j z)
          =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (n j : ℤ))) ∧
        ∀ j, (fun z ↦ φ z * (μ j).herglotzTransform z + ψ j z)
          =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(n j : ℤ) - 2)) := Iff.rfl

/-- Difference of two odd natural numbers `m ≤ N` is even. -/
theorem even_sub_of_odd_odd {N m : ℕ} (hN : Odd N) (hm : Odd m) (hmN : m ≤ N) :
    Even (N - m) := by obtain ⟨a, rfl⟩ := hN; obtain ⟨b, rfl⟩ := hm; refine ⟨a - b, ?_⟩; omega

/-- Full characterization of `IsTypeIIHermitePadeOddOdd` when all `n j` and `|n|` are odd. -/
theorem isTypeIIHermitePadeOddOdd_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hn_odd : ∀ j, Odd (n j))
    (hN_odd : Odd (multiIndexNorm n)) (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) :
    IsTypeIIHermitePadeOddOdd t₀ μ n φ ψ ↔
      (∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
        (∀ (j : Fin r) (s : Fin (n j)),
          ∫ z : Circle, φ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0) ∧
        ∀ j : Fin r, ψ j = hybridSecondKindEvenDiff t₀ (μ j) (multiIndexNorm n) φ := by
  rw [isTypeIIHermitePadeOddOdd_def]; refine and_congr_right fun hφ ↦ ?_
  have hcomp (j : Fin r) := evenDiff_hermitePade_iff t₀ (μ j) (le_multiIndexNorm n j)
    (even_sub_of_odd_odd hN_odd (hn_odd j) (le_multiIndexNorm n j)) (ψ := ψ j) hφ
  simp only [← forall_and, hcomp]

/-- When all `n j` and `|n|` are odd, any solution `(φ, ψ)` of `IsTypeIIHermitePadeOddOdd`
satisfies the Type II orthogonality relations and uniquely determines `ψ j`, with off-circle
integral representation via `branchSqrt t₀`. -/
theorem hermitePade_oddOdd_orthog_and_secondKind (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hn_odd : ∀ j, Odd (n j))
    (hN_odd : Odd (multiIndexNorm n)) {φ : ℂ → ℂ} {ψ : Fin r → ℂ → ℂ}
    (hsol : IsTypeIIHermitePadeOddOdd t₀ μ n φ ψ) :
    (∀ (j : Fin r) (s : Fin (n j)),
      ∫ z : Circle, φ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0) ∧
    (∀ j : Fin r, ψ j = hybridSecondKindEvenDiff t₀ (μ j) (multiIndexNorm n) φ) ∧
    ∀ (j : Fin r) {z : ℂ}, z ≠ 0 → ‖z‖ ≠ 1 →
      ψ j z = halfPow t₀ z (-1) * ∫ w : Circle, ((w : ℂ) + z) / ((w : ℂ) - z) *
        (branchSqrt t₀ (w : ℂ) * φ (w : ℂ) - branchSqrt t₀ z * φ z) ∂(μ j) := by
  obtain ⟨hφ, horth, hψ⟩ := (isTypeIIHermitePadeOddOdd_iff t₀ μ hn_odd hN_odd φ ψ).mp hsol
  exact ⟨horth, hψ, fun j _ hz0 hzw ↦
    (congrFun (hψ j) _).trans (hybridSecondKindEvenDiff_apply_of_odd hN_odd hφ hz0 hzw)⟩

/-- Converse for odd `n j` and odd `|n|`: any `φ` in `halfSpanEval t₀ (-|n|)` satisfying the
Type II orthogonality relations solves `IsTypeIIHermitePadeOddOdd` with `branchSqrt` second-kind
functions. -/
theorem isTypeIIHermitePadeOddOdd_of_orthog (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hn_odd : ∀ j, Odd (n j))
    (hN_odd : Odd (multiIndexNorm n)) {φ : ℂ → ℂ}
    (hφ : ∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c)
    (horth : ∀ (j : Fin r) (s : Fin (n j)),
      ∫ z : Circle, φ (z : ℂ) * halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0) :
    IsTypeIIHermitePadeOddOdd t₀ μ n φ
        (fun j ↦ hybridSecondKindEvenDiff t₀ (μ j) (multiIndexNorm n) φ) ∧
      ∀ (j : Fin r) {z : ℂ}, z ≠ 0 → ‖z‖ ≠ 1 →
        hybridSecondKindEvenDiff t₀ (μ j) (multiIndexNorm n) φ z =
          halfPow t₀ z (-1) * ∫ w : Circle, ((w : ℂ) + z) / ((w : ℂ) - z) *
            (branchSqrt t₀ (w : ℂ) * φ (w : ℂ) - branchSqrt t₀ z * φ z) ∂(μ j) :=
  ⟨(isTypeIIHermitePadeOddOdd_iff t₀ μ hn_odd hN_odd φ _).mpr ⟨hφ, horth, fun _ ↦ rfl⟩,
    fun _ _ hz0 hzw ↦ hybridSecondKindEvenDiff_apply_of_odd hN_odd hφ hz0 hzw⟩

/-- When all `n j` and `|n|` are odd, there exists a unique monic solution `φ` of
`IsTypeIIHermitePadeOddOdd` if and only if `n` is `φ`-normal. -/
theorem existsUnique_monic_hermitePadeOddOdd_iff_isPhiNormal (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hn_odd : ∀ j, Odd (n j)) (hN_odd : Odd (multiIndexNorm n)) :
    (∃! φ : ℂ → ℂ, (∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
      ∃ ψ, IsTypeIIHermitePadeOddOdd t₀ μ n φ ψ) ↔ IsPhiNormal t₀ μ n := by
  simp_rw [monic_exists_iff_isMonicPhi_of_char t₀ μ n
    (fun φ j ↦ hybridSecondKindEvenDiff t₀ (μ j) (multiIndexNorm n) φ)
    (isTypeIIHermitePadeOddOdd_iff t₀ μ hn_odd hN_odd), isPhiNormal_def]

/-- When `n` is `φ`-normal and all `n j` and `|n|` are odd, the unique monic solution of
`IsTypeIIHermitePadeOddOdd` is `heinePhi t₀ μ n`. -/
theorem eq_heinePhi_of_monic_hermitePadeOddOdd (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hn_odd : ∀ j, Odd (n j))
    (hN_odd : Odd (multiIndexNorm n)) (hnorm : IsPhiNormal t₀ μ n) {φ : ℂ → ℂ} :
    ((∃ c : Fin (multiIndexNorm n) → ℂ, φ = monicPhiAnsatz t₀ (multiIndexNorm n) c) ∧
      ∃ ψ, IsTypeIIHermitePadeOddOdd t₀ μ n φ ψ) ↔ φ = heinePhi t₀ μ n := by
  rw [monic_exists_iff_isMonicPhi_of_char t₀ μ n
    (fun φ j ↦ hybridSecondKindEvenDiff t₀ (μ j) (multiIndexNorm n) φ)
    (isTypeIIHermitePadeOddOdd_iff t₀ μ hn_odd hN_odd)]
  have hdet := det_momentMatrix_ne_zero_of_isPhiNormal t₀ μ hnorm
  exact ⟨eq_heinePhi_of_isMonicPhi t₀ μ hdet, fun h ↦ h ▸ heinePhi_isMonicPhi t₀ μ n hdet⟩

end Papers.arxiv_2410_12094
