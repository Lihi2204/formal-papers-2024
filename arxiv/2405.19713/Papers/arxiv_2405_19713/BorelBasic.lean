module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19713.Defs

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Section 4.3 (Part I): Regularity of Weak Borel, Mittag-Leffler, and Strong Borel Summation

Formalization of Theorems 4.11 and 4.14 of Section 4.3 of Rongbiao Wang, JungHo Lee, and
Lek-Heng Lim, *Summing divergent matrix series* (`arXiv:2405.19713v2`, Numerische Mathematik, 2025),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_19713.weakBorelSummable_of_convSummable`: regularity of weak Borel
  summation (Theorem 4.11).
* `Papers.arxiv_2405_19713.mittagLefflerSummable_of_convSummable` and
  `Papers.arxiv_2405_19713.strongBorelSummable_of_convSummable`: regularity of Mittag-Leffler
  and strong Borel summation, including conditionally convergent matrix series (Theorem 4.14).
* `Papers.arxiv_2405_19713.mittagLefflerSummable_one_iff`: equivalence between `α = 1`
  Mittag-Leffler summation and strong Borel summation.
* `Papers.arxiv_2405_19713.StrongBorelSummable.continuousOn_transform` and
  `Papers.arxiv_2405_19713.StrongBorelSummable.intervalIntegrable`: continuity of the strong
  Borel transform on compact intervals and interval integrability of the Borel Laplace integrand.

## Source correspondence

Corresponds to Section 4.3 (Theorems 4.11 and 4.14, lines 859–935) of
`arXiv.tex`.
-/

public section

namespace Papers.arxiv_2405_19713

open Filter Topology Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private theorem exists_pos_norm_le_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {B : ℕ → E} {L : E} (hB : Tendsto B atTop (𝓝 L)) : ∃ β > 0, ∀ k, ‖B k‖ ≤ β := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB 1 one_pos
  refine ⟨1 + ‖L‖ + ∑ k ∈ Finset.range N, ‖B k‖, by positivity, fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · have hdist : ‖B k - L‖ < 1 := by simpa [dist_eq_norm] using hN k hk
    calc ‖B k‖ = ‖(B k - L) + L‖ := by simp
      _ ≤ ‖B k - L‖ + ‖L‖ := norm_add_le _ _
      _ ≤ 1 + ‖L‖ := by linarith
      _ ≤ 1 + ‖L‖ + ∑ j ∈ Finset.range N, ‖B j‖ :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  · have hklt : k ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hk)
    calc ‖B k‖ ≤ ∑ j ∈ Finset.range N, ‖B j‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hklt
      _ ≤ 1 + ‖L‖ + ∑ j ∈ Finset.range N, ‖B j‖ := le_add_of_nonneg_left (by positivity)

private theorem real_exp_eq_tsum (x : ℝ) :
    Real.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem norm_coeff_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (v : E) : ‖((r : ℝ) : ℂ) • v‖ = |r| * ‖v‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

private theorem summable_ofReal_smul_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℕ → ℝ} (hf : Summable f) (v : E) :
    Summable (fun k ↦ ((f k : ℝ) : ℂ) • v) :=
  (Complex.ofRealCLM.summable hf).smul_const v

private theorem tsum_ofReal_smul_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℕ → ℝ} (hf : Summable f) (v : E) :
    (∑' k : ℕ, ((f k : ℝ) : ℂ) • v) = ((∑' k : ℕ, f k : ℝ) : ℂ) • v := by
  have hf' : Summable (fun k ↦ ((f k : ℝ) : ℂ)) := Complex.ofRealCLM.summable hf
  rw [hf'.tsum_smul_const]
  congr 1
  exact (Complex.ofRealCLM.map_tsum hf).symm

/-! ### Theorem 4.11: Regularity of weak Borel summation -/

/-- **Theorem 4.11 (Regularity of weak Borel summation)**: if `∑ A_k = S` conventionally, then
`∑ A_k` is weakly Borel summable to `S`. -/
theorem weakBorelSummable_of_convSummable {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : ConvSummable A S) : WeakBorelSummable A S := by
  have hS : Tendsto (partialSum A) atTop (𝓝 S) := convSummable_iff.mp hA
  obtain ⟨β, _, hβ⟩ := exists_pos_norm_le_of_tendsto hS
  have hsumm_S : ∀ x : ℝ, Summable (fun k : ℕ ↦
      ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum A k) := fun x ↦ by
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial |x|).mul_left β) fun k ↦ ?_
    rw [norm_coeff_smul_eq, abs_div, abs_pow, Nat.abs_cast,
      mul_comm (|x| ^ k / (k.factorial : ℝ))]
    exact mul_le_mul_of_nonneg_right (hβ k) (by positivity)
  rw [weakBorelSummable_iff]
  refine ⟨fun x _ ↦ ⟨_, ConvSummable.of_hasSum (hsumm_S x).hasSum⟩, ?_⟩
  have hwb_eq : ∀ x : ℝ, weakBorelTransform A x =
      ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum A k := fun x ↦ by
    rw [weakBorelTransform_def]
    exact ConvSummable.hasSum_eq_convSum (hsumm_S x).hasSum
  have hsumm_const : ∀ x : ℝ, Summable (fun k : ℕ ↦
      ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • S) := fun x ↦
    summable_ofReal_smul_const (Real.summable_pow_div_factorial x) S
  have hsplit : ∀ x : ℝ, ((Real.exp (-x) : ℝ) : ℂ) • weakBorelTransform A x - S =
      ((Real.exp (-x) : ℝ) : ℂ) • ∑' k : ℕ,
        ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (partialSum A k - S) := fun x ↦ by
    have hconst_sum : ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • S =
        ((Real.exp x : ℝ) : ℂ) • S := by
      rw [tsum_ofReal_smul_const (Real.summable_pow_div_factorial x) S, ← real_exp_eq_tsum]
    rw [hwb_eq x]
    have hdiff : ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (partialSum A k - S) =
        (∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum A k) -
          ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • S := by
      have heq : (fun k : ℕ ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (partialSum A k - S)) =
          fun k ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum A k -
            ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • S := by
        funext k; exact smul_sub _ _ _
      rw [heq]
      exact (hsumm_S x).tsum_sub (hsumm_const x)
    rw [hdiff, hconst_sum, smul_sub, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hS (ε / 2) (half_pos hε)
  have hhead_lim : Tendsto (fun x : ℝ ↦
      Real.exp (-x) * ∑ k ∈ Finset.range m,
        (x ^ k / (k.factorial : ℝ)) * ‖partialSum A k - S‖) atTop (𝓝 0) := by
    have heq : (fun x : ℝ ↦ Real.exp (-x) * ∑ k ∈ Finset.range m,
        (x ^ k / (k.factorial : ℝ)) * ‖partialSum A k - S‖) =
        fun x : ℝ ↦ ∑ k ∈ Finset.range m,
          (x ^ k * Real.exp (-x)) * (‖partialSum A k - S‖ / (k.factorial : ℝ)) := by
      ext x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [heq]
    simpa using tendsto_finsetSum (Finset.range m) fun k _ ↦
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).mul_const
        (‖partialSum A k - S‖ / (k.factorial : ℝ))
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hhead_lim (ε / 2) (half_pos hε)
  refine ⟨max X₀ 0, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  have hxX : X₀ ≤ x := le_trans (le_max_left _ _) hx
  rw [dist_eq_norm, hsplit x]
  have hnorm_summ : Summable (fun k : ℕ ↦
      ‖((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (partialSum A k - S)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial x).mul_left (β + ‖S‖))
    rw [norm_coeff_smul_eq, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg hx0, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (norm_sub_le _ _).trans (add_le_add (hβ k) le_rfl)
  have hterm_le : ∀ k : ℕ,
      ‖((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (partialSum A k - S)‖ =
        (x ^ k / (k.factorial : ℝ)) * ‖partialSum A k - S‖ := fun k ↦ by
    rw [norm_coeff_smul_eq, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg hx0]
  have htsum_split : ∑' k : ℕ, ‖((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (partialSum A k - S)‖ =
      (∑ k ∈ Finset.range m, (x ^ k / (k.factorial : ℝ)) * ‖partialSum A k - S‖) +
        ∑' k : ℕ, (x ^ (k + m) / ((k + m).factorial : ℝ)) * ‖partialSum A (k + m) - S‖ := by
    rw [← hnorm_summ.sum_add_tsum_nat_add m]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ hterm_le k
    · exact tsum_congr fun k ↦ hterm_le (k + m)
  have hhead_lt :
      Real.exp (-x) * ∑ k ∈ Finset.range m,
        (x ^ k / (k.factorial : ℝ)) * ‖partialSum A k - S‖ < ε / 2 := by
    have hnn : 0 ≤ Real.exp (-x) * ∑ k ∈ Finset.range m,
        (x ^ k / (k.factorial : ℝ)) * ‖partialSum A k - S‖ :=
      mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ ↦ by positivity)
    have hd := hX₀ x hxX
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
  have htail_summ : Summable (fun k : ℕ ↦
      (x ^ (k + m) / ((k + m).factorial : ℝ)) * ‖partialSum A (k + m) - S‖) := by
    simpa only [Function.comp_def, ← hterm_le] using
      hnorm_summ.comp_injective (add_left_injective m)
  have hpow_shift : Summable (fun k : ℕ ↦ x ^ (k + m) / ((k + m).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial x).comp_injective (add_left_injective m)
  have htail_sum_le : ∑' k : ℕ, x ^ (k + m) / ((k + m).factorial : ℝ) ≤ Real.exp x := by
    rw [real_exp_eq_tsum, ← (Real.summable_pow_div_factorial x).sum_add_tsum_nat_add m]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ by positivity)
  have htail_le :
      Real.exp (-x) * ∑' k : ℕ,
        (x ^ (k + m) / ((k + m).factorial : ℝ)) * ‖partialSum A (k + m) - S‖ ≤ ε / 2 := by
    have h1 : ∑' k : ℕ,
          (x ^ (k + m) / ((k + m).factorial : ℝ)) * ‖partialSum A (k + m) - S‖ ≤
        ∑' k : ℕ, (x ^ (k + m) / ((k + m).factorial : ℝ)) * (ε / 2) := by
      refine htail_summ.tsum_le_tsum (fun k ↦ ?_) (hpow_shift.mul_right _)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hdist := hm (k + m) (Nat.le_add_left m k)
      rw [dist_eq_norm] at hdist
      exact le_of_lt hdist
    rw [tsum_mul_right] at h1
    calc Real.exp (-x) *
          ∑' k : ℕ, (x ^ (k + m) / ((k + m).factorial : ℝ)) * ‖partialSum A (k + m) - S‖
        ≤ Real.exp (-x) * ((∑' k : ℕ, x ^ (k + m) / ((k + m).factorial : ℝ)) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ Real.exp (-x) * (Real.exp x * (ε / 2)) := by gcongr
      _ = ε / 2 := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc ‖((Real.exp (-x) : ℝ) : ℂ) • ∑' k : ℕ,
        ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (partialSum A k - S)‖
      = Real.exp (-x) * ‖∑' k : ℕ,
          ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (partialSum A k - S)‖ := by
        rw [norm_coeff_smul_eq, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-x) *
          ∑' k : ℕ, ‖((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (partialSum A k - S)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm_summ) (Real.exp_pos _).le
    _ = Real.exp (-x) * ∑ k ∈ Finset.range m,
          (x ^ k / (k.factorial : ℝ)) * ‖partialSum A k - S‖ +
        Real.exp (-x) * ∑' k : ℕ,
          (x ^ (k + m) / ((k + m).factorial : ℝ)) * ‖partialSum A (k + m) - S‖ := by
        rw [htsum_split, mul_add]
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead_lt htail_le
    _ = ε := add_halves ε

/-! ### Theorem 4.14: Regularity of Mittag-Leffler and strong Borel summation -/

private theorem regularizedGamma_add_le {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    TauCeti.regularizedGamma (a + b) x ≤ TauCeti.regularizedGamma a x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  let fa : ℝ → ℝ := fun u ↦ Real.exp (-u) * u ^ (a - 1)
  let fb : ℝ → ℝ := fun v ↦ Real.exp (-v) * v ^ (b - 1)
  let fab : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ (a + b - 1)
  let F : ℝ → ℝ → ℝ := fun u v ↦ fa u * fb v
  have hint_ab : IntegrableOn fab (Set.Ioo 0 x) := by
    have hI := TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < a + b - 1) 0 x
    have hI' : IntegrableOn (fun t : ℝ ↦ t ^ (a + b - 1) * Real.exp (-t)) (Set.Ioo 0 x) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx).mp hI
    exact hI'.congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioo
  have hlow_ab : ENNReal.ofReal (TauCeti.lowerIncompleteGamma (a + b) x) =
      ∫⁻ t in Set.Ioo 0 x, ENNReal.ofReal (fab t) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hx, intervalIntegral.integral_of_le hx,
      integral_Ioc_eq_integral_Ioo]
    have heq : ∫ t in Set.Ioo 0 x, t ^ (a + b - 1) * Real.exp (-t) =
        ∫ t in Set.Ioo 0 x, fab t :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ mul_comm _ _
    rw [heq, ofReal_integral_eq_lintegral_ofReal hint_ab]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.1.le _)
  have hint_a : IntegrableOn fa (Set.Ioo 0 x) := by
    have hI := TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < a - 1) 0 x
    have hI' : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) (Set.Ioo 0 x) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx).mp hI
    exact hI'.congr_fun (fun u _ ↦ mul_comm _ _) measurableSet_Ioo
  have hlow_a : ENNReal.ofReal (TauCeti.lowerIncompleteGamma a x) =
      ∫⁻ u in Set.Ioo 0 x, ENNReal.ofReal (fa u) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hx, intervalIntegral.integral_of_le hx,
      integral_Ioc_eq_integral_Ioo]
    have heq : ∫ u in Set.Ioo 0 x, u ^ (a - 1) * Real.exp (-u) = ∫ u in Set.Ioo 0 x, fa u :=
      setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ mul_comm _ _
    rw [heq, ofReal_integral_eq_lintegral_ofReal hint_a]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _)
  have hgamma_b : ENNReal.ofReal (Real.Gamma b) =
      ∫⁻ v in Set.Ioi 0, ENNReal.ofReal (fb v) := by
    rw [Real.Gamma_eq_integral hb, ofReal_integral_eq_lintegral_ofReal
      (Real.GammaIntegral_convergent hb)]
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv.le _)
  have hconv_t : ∀ t ∈ Set.Ioo 0 x,
      ENNReal.ofReal (fab t * ProbabilityTheory.beta a b) =
        ∫⁻ u in Set.Ioo 0 t, ENNReal.ofReal (F u (t - u)) := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have hint_F : IntervalIntegrable (fun u : ℝ ↦ F u (t - u)) volume 0 t := by
      have hsing := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
        (p := (0 : ℝ)) (q := t) (α := a - 1) (β := b - 1) (by linarith) (by linarith)
      have hIoo : IntegrableOn (fun u : ℝ ↦ Real.exp (-t) * (|u - 0| ^ (a - 1) * |u - t| ^ (b - 1)))
          (Set.Ioo 0 t) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp hsing).const_mul (Real.exp (-t))
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mpr ?_
      refine hIoo.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
      have h1 : |u - 0| = u := by rw [sub_zero, abs_of_pos hu.1]
      have h2 : |u - t| = t - u := by rw [abs_of_neg (sub_neg.mpr hu.2), neg_sub]
      dsimp only [F, fa, fb]
      have hexp : Real.exp (-t) = Real.exp (-u) * Real.exp (-(t - u)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, h2, hexp]
      ring
    have hbeta_eq : fab t * ProbabilityTheory.beta a b =
        ∫ u in (0 : ℝ)..t, F u (t - u) := by
      have hscaled : t * ∫ s in (0 : ℝ)..1, F (s * t) (t - s * t) =
          ∫ u in (0 : ℝ)..t, F u (t - u) := by
        have h := intervalIntegral.mul_integral_comp_mul_right (c := t) (a := 0) (b := 1)
          (f := fun u ↦ F u (t - u))
        simpa [zero_mul, one_mul] using h
      rw [← hscaled, ← TauCeti.integral_rpow_mul_one_sub_rpow ha hb,
        ← intervalIntegral.integral_const_mul (fab t), ← intervalIntegral.integral_const_mul t]
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs0 : 0 < s := hs.1
      have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
      have hts : t - s * t = (1 - s) * t := by ring
      have hexp : Real.exp (-(s * t)) * Real.exp (-((1 - s) * t)) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hr1 : (s * t) ^ (a - 1) = s ^ (a - 1) * t ^ (a - 1) :=
        Real.mul_rpow hs0.le ht0.le
      have hr2 : ((1 - s) * t) ^ (b - 1) = (1 - s) ^ (b - 1) * t ^ (b - 1) :=
        Real.mul_rpow hs1.le ht0.le
      have hrpow_t : t * (t ^ (a - 1) * t ^ (b - 1)) = t ^ (a + b - 1) := by
        calc t * (t ^ (a - 1) * t ^ (b - 1))
            = t ^ (1 : ℝ) * t ^ ((a - 1) + (b - 1)) := by
              rw [Real.rpow_one, Real.rpow_add ht0]
          _ = t ^ (a + b - 1) := by
              rw [← Real.rpow_add ht0]; congr 1; ring
      dsimp only [F, fa, fb, fab]
      rw [hts, hr1, hr2]
      calc Real.exp (-t) * t ^ (a + b - 1) * (s ^ (a - 1) * (1 - s) ^ (b - 1))
          = Real.exp (-t) * (t * (t ^ (a - 1) * t ^ (b - 1))) *
              (s ^ (a - 1) * (1 - s) ^ (b - 1)) := by rw [hrpow_t]
        _ = t * (Real.exp (-(s * t)) * (s ^ (a - 1) * t ^ (a - 1)) *
              (Real.exp (-((1 - s) * t)) * ((1 - s) ^ (b - 1) * t ^ (b - 1)))) := by
            rw [← hexp]; ring
    rw [hbeta_eq, intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp hint_F)]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _))
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (sub_pos.mpr hu.2).le _))
  let G : ℝ → ℝ → ℝ≥0∞ := fun t u ↦ if u < t then ENNReal.ofReal (F u (t - u)) else 0
  have hG_meas : Measurable (Function.uncurry G) := by
    change Measurable (fun p : ℝ × ℝ ↦
      if p.2 < p.1 then ENNReal.ofReal (F p.2 (p.1 - p.2)) else 0)
    have hlt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    exact Measurable.ite hlt (by fun_prop) measurable_const
  have hinner_t : ∀ t ∈ Set.Ioo 0 x,
      (∫⁻ u in Set.Ioo 0 t, ENNReal.ofReal (F u (t - u))) =
        ∫⁻ u in Set.Ioo 0 x, G t u := fun t ht ↦ by
    have hsub : Set.Ioo 0 t = Set.Iio t ∩ Set.Ioo 0 x := by
      ext u; simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Iio]
      exact ⟨fun h ↦ ⟨h.2, h.1, h.2.trans ht.2⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩
    rw [hsub, ← Measure.restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun u ↦ ?_
    simp [Set.indicator_apply, G]
  have hinner_u : ∀ u ∈ Set.Ioo 0 x,
      (∫⁻ t in Set.Ioo 0 x, G t u) ≤ ENNReal.ofReal (fa u * Real.Gamma b) := fun u hu ↦ by
    have hsub : Set.Ioo u x = Set.Ioi u ∩ Set.Ioo 0 x := by
      ext t; simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi]
      exact ⟨fun h ↦ ⟨h.1, hu.1.trans h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    have hind : (∫⁻ t in Set.Ioo 0 x, G t u) =
        ∫⁻ t in Set.Ioo u x, ENNReal.ofReal (F u (t - u)) := by
      rw [hsub, ← Measure.restrict_restrict measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t ↦ ?_
      simp [Set.indicator_apply, G]
    rw [hind]
    have hint_v : IntervalIntegrable (fun v : ℝ ↦ F u v) volume 0 (x - u) := by
      have hI := TauCeti.intervalIntegrable_rpow_mul_exp_neg
        (by linarith : (-1 : ℝ) < b - 1) 0 (x - u)
      refine (hI.const_mul (fa u)).congr_ae ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun v _ ↦ ?_
      dsimp only [F, fb]; ring
    have hint_t : IntervalIntegrable (fun t : ℝ ↦ F u (t - u)) volume u x := by
      simpa using hint_v.comp_sub_right u
    have hshift : (∫⁻ t in Set.Ioo u x, ENNReal.ofReal (F u (t - u))) =
        ENNReal.ofReal (∫ v in (0 : ℝ)..(x - u), F u v) := by
      have hIoo : IntegrableOn (fun t : ℝ ↦ F u (t - u)) (Set.Ioo u x) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mp hint_t
      rw [← ofReal_integral_eq_lintegral_ofReal hIoo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hu.2.le, intervalIntegral.integral_comp_sub_right,
        sub_self]
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _))
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (sub_pos.mpr ht.1).le _))
    have hIoo_v : (∫⁻ t in Set.Ioo u x, ENNReal.ofReal (F u (t - u))) =
        ∫⁻ v in Set.Ioo 0 (x - u), ENNReal.ofReal (F u v) := by
      rw [hshift]
      have hsub_pos : 0 ≤ x - u := sub_nonneg.mpr hu.2.le
      have hIoo : IntegrableOn (fun v : ℝ ↦ F u v) (Set.Ioo 0 (x - u)) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hsub_pos).mp hint_v
      rw [intervalIntegral.integral_of_le hsub_pos, integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hIoo]
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _))
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv.1.le _))
    rw [hIoo_v]
    calc ∫⁻ v in Set.Ioo 0 (x - u), ENNReal.ofReal (F u v)
        ≤ ∫⁻ v in Set.Ioi 0, ENNReal.ofReal (F u v) :=
          lintegral_mono_set Set.Ioo_subset_Ioi_self
      _ = ∫⁻ v in Set.Ioi 0, ENNReal.ofReal (fa u) * ENNReal.ofReal (fb v) := by
          refine lintegral_congr fun v ↦ ?_
          exact ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _))
      _ = ENNReal.ofReal (fa u) * ∫⁻ v in Set.Ioi 0, ENNReal.ofReal (fb v) :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal (fa u * Real.Gamma b) := by
          rw [← hgamma_b, ENNReal.ofReal_mul
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _))]
  have hmain_enn :
      ENNReal.ofReal (TauCeti.lowerIncompleteGamma (a + b) x * ProbabilityTheory.beta a b) ≤
        ENNReal.ofReal (TauCeti.lowerIncompleteGamma a x * Real.Gamma b) := by
    calc ENNReal.ofReal (TauCeti.lowerIncompleteGamma (a + b) x * ProbabilityTheory.beta a b)
        = ENNReal.ofReal (TauCeti.lowerIncompleteGamma (a + b) x) *
            ENNReal.ofReal (ProbabilityTheory.beta a b) :=
          ENNReal.ofReal_mul (TauCeti.lowerIncompleteGamma_nonneg _ _)
      _ = ∫⁻ t in Set.Ioo 0 x,
            ENNReal.ofReal (fab t) * ENNReal.ofReal (ProbabilityTheory.beta a b) := by
          rw [hlow_ab, ← lintegral_mul_const _ (by fun_prop)]
      _ = ∫⁻ t in Set.Ioo 0 x, ∫⁻ u in Set.Ioo 0 x, G t u := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.1.le _)),
            hconv_t t ht, hinner_t t ht]
      _ = ∫⁻ u in Set.Ioo 0 x, ∫⁻ t in Set.Ioo 0 x, G t u :=
          lintegral_lintegral_swap hG_meas.aemeasurable
      _ ≤ ∫⁻ u in Set.Ioo 0 x, ENNReal.ofReal (fa u * Real.Gamma b) :=
          setLIntegral_mono' measurableSet_Ioo fun u hu ↦ hinner_u u hu
      _ = ∫⁻ u in Set.Ioo 0 x, ENNReal.ofReal (fa u) * ENNReal.ofReal (Real.Gamma b) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          exact ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _))
      _ = ENNReal.ofReal (TauCeti.lowerIncompleteGamma a x) * ENNReal.ofReal (Real.Gamma b) := by
          rw [hlow_a, ← lintegral_mul_const _ (by fun_prop)]
      _ = ENNReal.ofReal (TauCeti.lowerIncompleteGamma a x * Real.Gamma b) :=
          (ENNReal.ofReal_mul (TauCeti.lowerIncompleteGamma_nonneg _ _)).symm
  have hmain_real :
      TauCeti.lowerIncompleteGamma (a + b) x * ProbabilityTheory.beta a b ≤
        TauCeti.lowerIncompleteGamma a x * Real.Gamma b :=
    ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (TauCeti.lowerIncompleteGamma_nonneg _ _)
        (Real.Gamma_pos_of_pos hb).le) |>.mp hmain_enn
  have hGa := Real.Gamma_pos_of_pos ha
  have hGb := Real.Gamma_pos_of_pos hb
  have hGab := Real.Gamma_pos_of_pos (add_pos ha hb)
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.regularizedGamma_eq_div]
  rw [ProbabilityTheory.beta] at hmain_real
  have hdiv := div_le_div_of_nonneg_right hmain_real (mul_pos hGa hGb).le
  convert hdiv using 1
  · field_simp [hGa.ne', hGb.ne', hGab.ne']
  · field_simp [hGa.ne', hGb.ne']

private theorem factorial_le_prod_range_add {r : ℝ} (hr : 1 ≤ r) (q : ℕ) :
    (q.factorial : ℝ) ≤ ∏ j ∈ Finset.range q, (r + (j : ℝ)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, mul_comm]
    refine mul_le_mul ih (by linarith) (by positivity) (by positivity)

private theorem sum_range_le_sum_fin_mul (m N : ℕ) (hm : 0 < m) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ Finset.range N, f k ≤
      ∑ rem : Fin m, ∑ q ∈ Finset.range N, f (m * q + rem.1) := by
  have hsub : Finset.range N ⊆
      (Finset.univ ×ˢ Finset.range N).image (fun p : Fin m × ℕ ↦ m * p.2 + p.1.1) := by
    intro k hk
    rw [Finset.mem_range] at hk
    refine Finset.mem_image.mpr ⟨(⟨k % m, Nat.mod_lt k hm⟩, k / m), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self k m) hk)⟩
    · dsimp only
      exact Nat.div_add_mod k m
  calc ∑ k ∈ Finset.range N, f k
      ≤ ∑ k ∈ ((Finset.univ : Finset (Fin m)) ×ˢ Finset.range N).image
          (fun p : Fin m × ℕ ↦ m * p.2 + p.1.1), f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin m)) ×ˢ Finset.range N, f (m * p.2 + p.1.1) :=
        Finset.sum_image_le_of_nonneg (f := f) (fun _ _ ↦ hf _)
    _ = ∑ rem : Fin m, ∑ q ∈ Finset.range N, f (m * q + rem.1) := Finset.sum_product _ _ _

private theorem summable_rpow_div_gamma_add_one {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R) :
    Summable (fun k : ℕ ↦ R ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))) := by
  let R₁ : ℝ := max R 1
  have hR₁ : 1 ≤ R₁ := le_max_right R 1
  have hR₁_pos : 0 < R₁ := by linarith
  let m : ℕ := Nat.ceil α⁻¹ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge : 1 ≤ α * (m : ℝ) := by
    have hceil : α⁻¹ ≤ (Nat.ceil α⁻¹ : ℝ) := Nat.le_ceil _
    have hm1 : (Nat.ceil α⁻¹ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ _
    calc (1 : ℝ) = α * α⁻¹ := (mul_inv_cancel₀ hα.ne').symm
      _ ≤ α * (m : ℝ) := mul_le_mul_of_nonneg_left (hceil.trans hm1) hα.le
  obtain ⟨C, hC⟩ := Real.exists_abs_inv_Gamma_le 1
  have hC_pos : 0 ≤ C := (abs_nonneg _).trans (hC 1 le_rfl)
  let M : ℝ := C * (R₁ ^ (α * (m : ℝ)) * Real.exp (R₁ ^ (α * (m : ℝ))))
  have hrem_bound : ∀ (q : ℕ) (rem : Fin m),
      R ^ (α * ((m * q + rem.1 : ℕ) : ℝ)) / Real.Gamma (1 + α * ((m * q + rem.1 : ℕ) : ℝ)) ≤
        C * R₁ ^ (α * (rem.1 : ℝ)) * ((R₁ ^ (α * (m : ℝ))) ^ q / (q.factorial : ℝ)) := by
    intro q rem
    let k : ℕ := m * q + rem.1
    have hq_le : (q : ℝ) ≤ α * (k : ℝ) := by
      have hk_cast : (k : ℝ) = (m : ℝ) * (q : ℝ) + (rem.1 : ℝ) := by push_cast [k]; rfl
      calc (q : ℝ) = 1 * (q : ℝ) := (one_mul _).symm
        _ ≤ (α * (m : ℝ)) * (q : ℝ) := mul_le_mul_of_nonneg_right hm_ge (Nat.cast_nonneg _)
        _ = α * ((m : ℝ) * (q : ℝ)) := by ring
        _ ≤ α * ((m : ℝ) * (q : ℝ) + (rem.1 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hα.le
            exact le_add_of_nonneg_right (Nat.cast_nonneg _)
        _ = α * (k : ℝ) := by rw [hk_cast]
    let r : ℝ := 1 + α * (k : ℝ) - (q : ℝ)
    have hr1 : 1 ≤ r := by dsimp [r]; linarith
    have hr0 : 0 < r := by linarith
    have hGamma_eq : Real.Gamma (1 + α * (k : ℝ)) =
        (∏ j ∈ Finset.range q, (r + (j : ℝ))) * Real.Gamma r := by
      rw [show (1 + α * (k : ℝ)) = r + (q : ℝ) by dsimp [r]; ring]
      exact (Real.prod_range_add_mul_Gamma hr0 q).symm
    have hprod_ge : (q.factorial : ℝ) ≤ ∏ j ∈ Finset.range q, (r + (j : ℝ)) :=
      factorial_le_prod_range_add hr1 q
    have hinv_Gamma : (Real.Gamma (1 + α * (k : ℝ)))⁻¹ ≤ C / (q.factorial : ℝ) := by
      have hGam_r_pos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr0
      have hC_r : (Real.Gamma r)⁻¹ ≤ C := by
        have habs := hC r hr1
        rwa [abs_of_pos (inv_pos.mpr hGam_r_pos)] at habs
      have hinv_prod : (∏ j ∈ Finset.range q, (r + (j : ℝ)))⁻¹ ≤ (q.factorial : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) hprod_ge
      rw [hGamma_eq, mul_inv, div_eq_mul_inv, mul_comm C]
      exact mul_le_mul hinv_prod hC_r (inv_pos.mpr hGam_r_pos).le (by positivity)
    have hpow_le : R ^ (α * (k : ℝ)) ≤ R₁ ^ (α * (rem.1 : ℝ)) * (R₁ ^ (α * (m : ℝ))) ^ q := by
      have hk_cast : α * (k : ℝ) = α * (rem.1 : ℝ) + (α * (m : ℝ)) * (q : ℝ) := by
        push_cast [k]; ring
      calc R ^ (α * (k : ℝ)) ≤ R₁ ^ (α * (k : ℝ)) :=
            Real.rpow_le_rpow hR (le_max_left R 1) (by positivity)
        _ = R₁ ^ (α * (rem.1 : ℝ) + (α * (m : ℝ)) * (q : ℝ)) := by rw [hk_cast]
        _ = R₁ ^ (α * (rem.1 : ℝ)) * (R₁ ^ (α * (m : ℝ))) ^ q := by
            rw [Real.rpow_add hR₁_pos, Real.rpow_mul hR₁_pos.le (α * (m : ℝ)) (q : ℝ),
              Real.rpow_natCast]
    rw [div_eq_mul_inv]
    calc R ^ (α * (k : ℝ)) * (Real.Gamma (1 + α * (k : ℝ)))⁻¹
        ≤ (R₁ ^ (α * (rem.1 : ℝ)) * (R₁ ^ (α * (m : ℝ))) ^ q) * (C / (q.factorial : ℝ)) :=
          mul_le_mul hpow_le hinv_Gamma (inv_nonneg.mpr
            (Real.Gamma_pos_of_pos (by positivity)).le) (by positivity)
      _ = C * R₁ ^ (α * (rem.1 : ℝ)) * ((R₁ ^ (α * (m : ℝ))) ^ q / (q.factorial : ℝ)) := by
          ring
  let f : ℕ → ℝ := fun k ↦ R ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))
  have hsum_bd : ∀ N : ℕ, ∑ k ∈ Finset.range N, f k ≤ (m : ℝ) * M := fun N ↦ by
    have hsum_le : ∑ k ∈ Finset.range N, f k ≤
        ∑ rem : Fin m, ∑ q ∈ Finset.range N, f (m * q + rem.1) :=
      sum_range_le_sum_fin_mul m N hm_pos f fun _ ↦ by positivity
    have hrem_sum : ∀ rem : Fin m,
        ∑ q ∈ Finset.range N, f (m * q + rem.1) ≤ M := fun rem ↦ by
      have hrem_le : R₁ ^ (α * (rem.1 : ℝ)) ≤ R₁ ^ (α * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hR₁
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rem.2.le) hα.le)
      calc ∑ q ∈ Finset.range N, f (m * q + rem.1)
          ≤ ∑ q ∈ Finset.range N,
              C * R₁ ^ (α * (rem.1 : ℝ)) * ((R₁ ^ (α * (m : ℝ))) ^ q / (q.factorial : ℝ)) :=
            Finset.sum_le_sum fun q _ ↦ hrem_bound q rem
        _ = C * R₁ ^ (α * (rem.1 : ℝ)) *
              ∑ q ∈ Finset.range N, (R₁ ^ (α * (m : ℝ))) ^ q / (q.factorial : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ C * R₁ ^ (α * (rem.1 : ℝ)) * Real.exp (R₁ ^ (α * (m : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [real_exp_eq_tsum]
            exact (Real.summable_pow_div_factorial _).sum_le_tsum _ fun _ _ ↦ by positivity
        _ ≤ M := by
            dsimp only [M]
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrem_le hC_pos) (Real.exp_pos _).le
    calc ∑ k ∈ Finset.range N, f k
        ≤ ∑ rem : Fin m, ∑ q ∈ Finset.range N, f (m * q + rem.1) := hsum_le
      _ ≤ ∑ _rem : Fin m, M := Finset.sum_le_sum fun rem _ ↦ hrem_sum rem
      _ = (m : ℝ) * M := by simp
  exact summable_of_sum_range_le (fun _ ↦ by positivity) hsum_bd

private theorem partialSum_abp_weight {d : ℕ}
    (w : ℕ → ℝ) (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (S : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ((w k : ℝ) : ℂ) • A k) - S =
      ((w 0 - 1 : ℝ) : ℂ) • S +
        (∑ k ∈ Finset.range n, ((w k - w (k + 1) : ℝ) : ℂ) • (partialSum A k - S)) +
        ((w n : ℝ) : ℂ) • (partialSum A n - S) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, add_zero, partialSum_zero]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, add_sub_right_comm, ih, Finset.sum_range_succ,
      show A (n + 1) = partialSum A (n + 1) - partialSum A n from
        eq_sub_of_add_eq' (partialSum_succ A n).symm]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub]
    ring

/-- **Theorem 4.14 (Regularity of Mittag-Leffler summation)**: for any `α > 0`, every
conventionally summable matrix series `∑ A_k = S` (even conditionally convergent) is
Mittag-Leffler summable to `S` with parameter `α`. -/
theorem mittagLefflerSummable_of_convSummable {d : ℕ} {α : ℝ} (hα : 0 < α)
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : ConvSummable A S) : MittagLefflerSummable α A S := by
  have hS : Tendsto (partialSum A) atTop (𝓝 S) := convSummable_iff.mp hA
  obtain ⟨M, _, hM⟩ := exists_pos_norm_le_of_tendsto hA.tendsto_zero
  have hsumm_ml : ∀ t : ℝ, 0 ≤ t → Summable (fun k : ℕ ↦
      (((t ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))) : ℝ) : ℂ) • A k) :=
    fun t ht ↦ by
      refine Summable.of_norm_bounded
        ((summable_rpow_div_gamma_add_one hα ht).mul_left M) fun k ↦ ?_
      have hgam : 0 < Real.Gamma (1 + α * (k : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
      rw [norm_coeff_smul_eq, abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht _) hgam.le),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hM k) (by positivity)
  rw [mittagLefflerSummable_iff]
  refine ⟨hα, fun t ht ↦ ⟨_, ConvSummable.of_hasSum (hsumm_ml t ht.le).hasSum⟩, ?_⟩
  have hml_eq : ∀ t : ℝ, 0 ≤ t → mittagLefflerTransform α A t =
      ∑' k : ℕ, (((t ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))) : ℝ) : ℂ) • A k :=
    fun t ht ↦ by
      rw [mittagLefflerTransform_def]
      exact ConvSummable.hasSum_eq_convSum (hsumm_ml t ht).hasSum
  let weight : ℕ → ℝ → ℝ := fun k x ↦ TauCeti.regularizedGamma (1 + α * (k : ℝ)) x
  have hint_eq : ∀ x : ℝ, 0 ≤ x →
      HasSum (fun k : ℕ ↦ ((weight k x : ℝ) : ℂ) • A k)
        (∫ t in (0 : ℝ)..x, ((Real.exp (-t) : ℝ) : ℂ) • mittagLefflerTransform α A t) := by
    intro x hx
    let F : ℕ → ℝ → Matrix (Fin d) (Fin d) ℂ := fun k t ↦
      (((Real.exp (-t) * t ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))) : ℝ) : ℂ) • A k
    have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Set.Ioc 0 x) := fun k ↦ by
      have hcont_c : ContinuousOn (fun t : ℝ ↦
          (((Real.exp (-t) * t ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))) : ℝ) : ℂ))
          (Set.Icc 0 x) := by
        refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
        refine ContinuousOn.div_const ?_ _
        refine (Continuous.continuousOn (Real.continuous_exp.comp continuous_neg)).mul ?_
        exact ContinuousOn.rpow_const continuousOn_id fun t _ ↦ Or.inr (by positivity)
      have hcont : ContinuousOn (fun t : ℝ ↦ F k t) (Set.Icc 0 x) :=
        hcont_c.smul continuousOn_const
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hF_norm : Summable (fun k : ℕ ↦ ∫ t in Set.Ioc 0 x, ‖F k t‖) := by
      have hbase : Summable (fun k : ℕ ↦
          (M * x) * (x ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ)))) :=
        (summable_rpow_div_gamma_add_one hα hx).mul_left (M * x)
      refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) hbase
      have hgam : 0 < Real.Gamma (1 + α * (k : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
      have hbd : ∀ t ∈ Set.Ioc 0 x,
          ‖F k t‖ ≤ M * (x ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))) := fun t ht ↦ by
        have ht0 : 0 ≤ t := ht.1.le
        rw [norm_coeff_smul_eq, abs_of_nonneg (div_nonneg
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0 _)) hgam.le)]
        have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
        have hrpow : t ^ (α * (k : ℝ)) ≤ x ^ (α * (k : ℝ)) :=
          Real.rpow_le_rpow ht0 ht.2 (by positivity)
        have h1 : Real.exp (-t) * t ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ)) ≤
            x ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ hgam.le
          calc Real.exp (-t) * t ^ (α * (k : ℝ)) ≤ 1 * x ^ (α * (k : ℝ)) :=
                mul_le_mul hexp hrpow (Real.rpow_nonneg ht0 _) zero_le_one
            _ = x ^ (α * (k : ℝ)) := one_mul _
        rw [mul_comm]
        exact mul_le_mul (hM k) h1
          (div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0 _)) hgam.le)
          (by positivity)
      have hmeas : volume.real (Set.Ioc 0 x) = x := by
        rw [Real.volume_real_Ioc, sub_zero, max_eq_left hx]
      calc ∫ t in Set.Ioc 0 x, ‖F k t‖
          ≤ ∫ _t in Set.Ioc 0 x, M * (x ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))) :=
            setIntegral_mono_on (hF_int k).norm (integrableOn_const (by simp))
              measurableSet_Ioc hbd
        _ = x * (M * (x ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ)))) := by
            rw [setIntegral_const, smul_eq_mul, hmeas]
        _ = (M * x) * (x ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))) := by ring
    have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm
      (μ := volume.restrict (Set.Ioc 0 x)) hF_int hF_norm
    have htsum_eq : ∫ t in Set.Ioc 0 x, (∑' k : ℕ, F k t) =
        ∫ t in (0 : ℝ)..x, ((Real.exp (-t) : ℝ) : ℂ) • mittagLefflerTransform α A t := by
      rw [intervalIntegral.integral_of_le hx]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [hml_eq t ht.1.le, ← (hsumm_ml t ht.1.le).tsum_const_smul ((Real.exp (-t) : ℝ) : ℂ)]
      refine tsum_congr fun k ↦ ?_
      dsimp only [F]
      rw [smul_smul, ← Complex.ofReal_mul]
      congr 2
      ring
    rw [htsum_eq] at hswap
    refine hswap.congr_fun fun k ↦ ?_
    have hcoeff_int :
        ∫ t in Set.Ioc 0 x,
          (((Real.exp (-t) * t ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))) : ℝ) : ℂ) =
        ((weight k x : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_ofReal]
      congr 1
      dsimp only [weight]
      rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hx,
        intervalIntegral.integral_div]
      congr 1
      rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      have hpow : t ^ ((1 + α * (k : ℝ)) - 1) = t ^ (α * (k : ℝ)) := by ring_nf
      rw [hpow, mul_comm]
    have hsmul_int : (∫ t in Set.Ioc 0 x, F k t) =
        (∫ t in Set.Ioc 0 x,
          (((Real.exp (-t) * t ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))) : ℝ) : ℂ)) •
          A k :=
      integral_smul_const _ (A k)
    rw [hsmul_int, hcoeff_int]
  have hw_nonneg : ∀ k x, 0 ≤ weight k x := fun k x ↦ TauCeti.regularizedGamma_nonneg _ _
  have hw_le_one : ∀ k x, weight k x ≤ 1 := fun k x ↦ TauCeti.regularizedGamma_le_one _ _
  have hw_anti : ∀ k x, 0 ≤ x → weight (k + 1) x ≤ weight k x := fun k x hx ↦ by
    dsimp only [weight]
    rw [Nat.cast_add_one, mul_add, mul_one, ← add_assoc]
    exact regularizedGamma_add_le (by positivity) hα hx
  have hw_tendsto : ∀ k : ℕ, Tendsto (weight k) atTop (𝓝 1) := fun k ↦
    TauCeti.tendsto_regularizedGamma_atTop (by positivity)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hS (ε / 4) (by positivity)
  let Φ : ℝ → ℝ := fun x ↦
    |weight 0 x - 1| * ‖S‖ +
      ∑ k ∈ Finset.range m, (weight k x - weight (k + 1) x) * ‖partialSum A k - S‖
  have hΦ_lim : Tendsto Φ atTop (𝓝 0) := by
    have h0 : Tendsto (fun x ↦ |weight 0 x - 1| * ‖S‖) atTop (𝓝 0) := by
      have ht := ((hw_tendsto 0).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.mul_const ‖S‖
      simpa using ht
    have hsum : Tendsto (fun x ↦ ∑ k ∈ Finset.range m,
        (weight k x - weight (k + 1) x) * ‖partialSum A k - S‖) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range m) fun k _ ↦
        (((hw_tendsto k).sub (hw_tendsto (k + 1))).mul_const ‖partialSum A k - S‖)
    simpa [Φ] using h0.add hsum
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hΦ_lim (ε / 2) (half_pos hε)
  refine ⟨max X₀ 0, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  have hxX : X₀ ≤ x := le_trans (le_max_left _ _) hx
  let I : Matrix (Fin d) (Fin d) ℂ :=
    ∫ t in (0 : ℝ)..x, ((Real.exp (-t) : ℝ) : ℂ) • mittagLefflerTransform α A t
  have hI_lim : Tendsto (fun n : ℕ ↦
      ‖(∑ k ∈ Finset.range (n + 1), ((weight k x : ℝ) : ℂ) • A k) - S‖)
      atTop (𝓝 ‖I - S‖) :=
    ((hint_eq x hx0).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const S |>.norm
  have htail_lim : Tendsto (fun n : ℕ ↦ ‖((weight n x : ℝ) : ℂ) • (partialSum A n - S)‖)
      atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ ↦ ‖partialSum A n - S‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hS.sub_const S)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ ?_)
    rw [norm_coeff_smul_eq, abs_of_nonneg (hw_nonneg n x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw_le_one n x)
  have h_abp_bound : ∀ n : ℕ, m ≤ n →
      ‖(∑ k ∈ Finset.range (n + 1), ((weight k x : ℝ) : ℂ) • A k) - S‖ ≤
        Φ x + ε / 4 + ‖((weight n x : ℝ) : ℂ) • (partialSum A n - S)‖ := fun n hmn ↦ by
    rw [partialSum_abp_weight (fun k ↦ weight k x) A S n]
    have hsplit_sum :
        (∑ k ∈ Finset.range n,
          ((weight k x - weight (k + 1) x : ℝ) : ℂ) • (partialSum A k - S)) =
          (∑ k ∈ Finset.range m,
            ((weight k x - weight (k + 1) x : ℝ) : ℂ) • (partialSum A k - S)) +
          (∑ k ∈ Finset.Ico m n,
            ((weight k x - weight (k + 1) x : ℝ) : ℂ) • (partialSum A k - S)) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) hmn]
    have hterm1 : ‖((weight 0 x - 1 : ℝ) : ℂ) • S‖ = |weight 0 x - 1| * ‖S‖ :=
      norm_coeff_smul_eq _ _
    have hterm2 :
        ‖∑ k ∈ Finset.range m,
            ((weight k x - weight (k + 1) x : ℝ) : ℂ) • (partialSum A k - S)‖ ≤
          ∑ k ∈ Finset.range m, (weight k x - weight (k + 1) x) * ‖partialSum A k - S‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_coeff_smul_eq, abs_of_nonneg (sub_nonneg.mpr (hw_anti k x hx0))]
    have hterm3 :
        ‖∑ k ∈ Finset.Ico m n,
            ((weight k x - weight (k + 1) x : ℝ) : ℂ) • (partialSum A k - S)‖ ≤ ε / 4 := by
      have htel : ∑ k ∈ Finset.Ico m n, (weight k x - weight (k + 1) x) =
          weight m x - weight n x := by
        have h := Finset.sum_Ico_sub (fun k ↦ weight k x) hmn
        have hneg : ∑ k ∈ Finset.Ico m n, (weight k x - weight (k + 1) x) =
            -∑ k ∈ Finset.Ico m n, (weight (k + 1) x - weight k x) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hneg, h]; ring
      calc ‖∑ k ∈ Finset.Ico m n,
            ((weight k x - weight (k + 1) x : ℝ) : ℂ) • (partialSum A k - S)‖
          ≤ ∑ k ∈ Finset.Ico m n,
              ‖((weight k x - weight (k + 1) x : ℝ) : ℂ) • (partialSum A k - S)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico m n, (weight k x - weight (k + 1) x) * (ε / 4) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [norm_coeff_smul_eq, abs_of_nonneg (sub_nonneg.mpr (hw_anti k x hx0))]
            have hk_ge : m ≤ k := (Finset.mem_Ico.mp hk).1
            have hdist := hm k hk_ge
            rw [dist_eq_norm] at hdist
            exact mul_le_mul_of_nonneg_left hdist.le (sub_nonneg.mpr (hw_anti k x hx0))
        _ = (∑ k ∈ Finset.Ico m n, (weight k x - weight (k + 1) x)) * (ε / 4) :=
            (Finset.sum_mul _ _ _).symm
        _ = (weight m x - weight n x) * (ε / 4) := by rw [htel]
        _ ≤ 1 * (ε / 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith [hw_le_one m x, hw_nonneg n x]
        _ = ε / 4 := one_mul _
    calc ‖((weight 0 x - 1 : ℝ) : ℂ) • S +
          ∑ k ∈ Finset.range n,
            ((weight k x - weight (k + 1) x : ℝ) : ℂ) • (partialSum A k - S) +
          ((weight n x : ℝ) : ℂ) • (partialSum A n - S)‖
        ≤ ‖((weight 0 x - 1 : ℝ) : ℂ) • S +
            ∑ k ∈ Finset.range n,
              ((weight k x - weight (k + 1) x : ℝ) : ℂ) • (partialSum A k - S)‖ +
            ‖((weight n x : ℝ) : ℂ) • (partialSum A n - S)‖ := norm_add_le _ _
      _ ≤ (‖((weight 0 x - 1 : ℝ) : ℂ) • S‖ +
            ‖∑ k ∈ Finset.range n,
              ((weight k x - weight (k + 1) x : ℝ) : ℂ) • (partialSum A k - S)‖) +
            ‖((weight n x : ℝ) : ℂ) • (partialSum A n - S)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ Φ x + ε / 4 + ‖((weight n x : ℝ) : ℂ) • (partialSum A n - S)‖ := by
          rw [hsplit_sum, hterm1]
          have hnorm_split :
              ‖∑ k ∈ Finset.range m,
                  ((weight k x - weight (k + 1) x : ℝ) : ℂ) • (partialSum A k - S) +
                ∑ k ∈ Finset.Ico m n,
                  ((weight k x - weight (k + 1) x : ℝ) : ℂ) • (partialSum A k - S)‖ ≤
                (∑ k ∈ Finset.range m, (weight k x - weight (k + 1) x) * ‖partialSum A k - S‖) +
                  ε / 4 :=
            (norm_add_le _ _).trans (add_le_add hterm2 hterm3)
          dsimp only [Φ]
          linarith
  have hI_le : ‖I - S‖ ≤ Φ x + ε / 4 := by
    have hrhs : Tendsto (fun n : ℕ ↦
        Φ x + ε / 4 + ‖((weight n x : ℝ) : ℂ) • (partialSum A n - S)‖)
        atTop (𝓝 (Φ x + ε / 4)) := by
      simpa using tendsto_const_nhds.add htail_lim
    exact le_of_tendsto_of_tendsto hI_lim hrhs (eventually_atTop.mpr ⟨m, h_abp_bound⟩)
  have hΦ_lt : Φ x < ε / 2 := by
    have hΦ_nn : 0 ≤ Φ x := add_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_nonneg.mpr (hw_anti k x hx0)) (norm_nonneg _))
    have hd := hX₀ x hxX
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hΦ_nn] at hd
  rw [dist_eq_norm]
  change ‖I - S‖ < ε
  linarith

/-- **Theorem 4.14 (Regularity of strong Borel summation)**: if `∑ A_k = S` conventionally, then
`∑ A_k` is strongly Borel summable to `S` (the `α = 1` specialization of Mittag-Leffler
summation). -/
theorem strongBorelSummable_of_convSummable {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : ConvSummable A S) : StrongBorelSummable A S := by
  have hml := mittagLefflerSummable_of_convSummable (α := 1) one_pos hA
  rw [mittagLefflerSummable_iff] at hml
  have hterm : ∀ t : ℝ, (fun k : ℕ ↦
      (((t ^ ((1 : ℝ) * (k : ℝ)) / Real.Gamma (1 + (1 : ℝ) * (k : ℝ))) : ℝ) : ℂ) • A k) =
      fun k : ℕ ↦ ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k := fun t ↦ by
    funext k
    congr 2
    rw [one_mul, Real.rpow_natCast, add_comm 1 (k : ℝ), Real.Gamma_nat_eq_factorial]
  have htrans : ∀ t : ℝ, mittagLefflerTransform 1 A t = strongBorelTransform A t := fun t ↦ by
    rw [mittagLefflerTransform_def, strongBorelTransform_def, hterm t]
  rw [strongBorelSummable_iff]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · simpa only [hterm t] using hml.2.1 t ht
  · simpa only [htrans] using hml.2.2

/-- **Strong Borel summation as the `α = 1` case of Mittag-Leffler summation** (`arXiv.tex:912–935`,
`fig:tree`): `MittagLefflerSummable 1 A S ↔ StrongBorelSummable A S`. -/
theorem mittagLefflerSummable_one_iff {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (S : Matrix (Fin d) (Fin d) ℂ) :
    MittagLefflerSummable 1 A S ↔ StrongBorelSummable A S := by
  have hpos : (0 : ℝ) < 1 := one_pos
  have hterm : ∀ t : ℝ, (fun k : ℕ ↦
      (((t ^ ((1 : ℝ) * (k : ℝ)) / Real.Gamma (1 + (1 : ℝ) * (k : ℝ))) : ℝ) : ℂ) • A k) =
      fun k : ℕ ↦ ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k := fun t ↦ by
    funext k
    congr 2
    rw [one_mul, Real.rpow_natCast, add_comm 1 (k : ℝ), Real.Gamma_nat_eq_factorial]
  have htrans : ∀ t : ℝ, mittagLefflerTransform 1 A t = strongBorelTransform A t := fun t ↦ by
    rw [mittagLefflerTransform_def, strongBorelTransform_def, hterm t]
  rw [mittagLefflerSummable_iff, strongBorelSummable_iff]
  simp only [hpos, true_and, hterm, htrans]

/-- The strong Borel transform `SB(A)(t)` of a strongly Borel summable series is continuous on
every compact interval `[a, b]`. -/
theorem StrongBorelSummable.continuousOn_transform {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : StrongBorelSummable A S) (a b : ℝ) :
    ContinuousOn (strongBorelTransform A) (Set.uIcc a b) := by
  let R₀ : ℝ := max |a| |b| + 1
  let R : ℝ := R₀ + 1
  have hR₀_pos : 0 < R₀ := by positivity
  have hR_pos : 0 < R := by positivity
  obtain ⟨_, hL⟩ := (strongBorelSummable_iff.mp hA).1 R hR_pos
  obtain ⟨M, _, hM⟩ := exists_pos_norm_le_of_tendsto hL.tendsto_zero
  let f : ℕ → ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun k t ↦ ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k
  let u : ℕ → ℝ := fun k ↦ M * (R₀ / R) ^ k
  have hf : ∀ k : ℕ, ContinuousOn (f k) (Set.uIcc a b) := fun k ↦
    ((Complex.continuous_ofReal.comp ((continuous_pow k).div_const _)).smul
      continuous_const).continuousOn
  have hu : Summable u := by
    have hlt : R₀ / R < 1 := (div_lt_one hR_pos).mpr (by dsimp [R]; linarith)
    exact (summable_geometric_of_lt_one (by positivity) hlt).mul_left M
  have hfu : ∀ (k : ℕ) (t : ℝ), t ∈ Set.uIcc a b → ‖f k t‖ ≤ u k := by
    intro k t ht
    have habs_t : |t| ≤ R₀ := by
      have ha_le : max |a| |b| ≤ R₀ := by dsimp [R₀]; linarith
      rcases Set.mem_uIcc.mp ht with ⟨hat, htb⟩ | ⟨hbt, hta⟩
      · refine abs_le.mpr ⟨?_, ?_⟩
        · linarith [neg_abs_le a, le_max_left |a| |b|]
        · linarith [le_abs_self b, le_max_right |a| |b|]
      · refine abs_le.mpr ⟨?_, ?_⟩
        · linarith [neg_abs_le b, le_max_right |a| |b|]
        · linarith [le_abs_self a, le_max_left |a| |b|]
    have hR_pow_pos : 0 < R ^ k := pow_pos hR_pos k
    have hfac_pos : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hMk : (R ^ k / (k.factorial : ℝ)) * ‖A k‖ ≤ M := by
      have h1 := hM k
      rwa [norm_coeff_smul_eq,
        abs_of_nonneg (div_nonneg hR_pow_pos.le hfac_pos.le)] at h1
    dsimp only [f, u]
    rw [norm_coeff_smul_eq, abs_div, abs_pow, Nat.abs_cast]
    calc (|t| ^ k / (k.factorial : ℝ)) * ‖A k‖
        = (|t| / R) ^ k * ((R ^ k / (k.factorial : ℝ)) * ‖A k‖) := by
          rw [div_pow, ← mul_assoc, div_mul_div_cancel₀ hR_pow_pos.ne']
      _ ≤ (R₀ / R) ^ k * M := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right habs_t hR_pos.le) k) hMk
            (by positivity) (by positivity)
      _ = M * (R₀ / R) ^ k := mul_comm _ _
  have hcont_tsum : ContinuousOn (fun t : ℝ ↦ ∑' k : ℕ, f k t) (Set.uIcc a b) :=
    continuousOn_tsum hf hu hfu
  refine hcont_tsum.congr fun t ht ↦ ?_
  have hsumm_t : Summable (fun k : ℕ ↦ f k t) :=
    Summable.of_norm_bounded hu fun k ↦ hfu k t ht
  rw [strongBorelTransform_def]
  exact ConvSummable.hasSum_eq_convSum hsumm_t.hasSum

/-- For any `x : ℝ`, the strong Borel integrand `t ↦ e^{-t} • SB(A)(t)` is interval integrable
on `[0, x]`. -/
theorem StrongBorelSummable.intervalIntegrable {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : StrongBorelSummable A S) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ) • strongBorelTransform A t)
      MeasureTheory.volume 0 x := by
  have hexp : ContinuousOn (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ)) (Set.uIcc 0 x) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn
  exact (hexp.smul (hA.continuousOn_transform 0 x)).intervalIntegrable

end Papers.arxiv_2405_19713
