module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim (arXiv
   metadata: Taekyunj Kim, Dae San Kim), "Probabilistic degenerate r-Stirling numbers of the
   second and probabilistic degenerate r-Bell polynomials", arXiv:2405.13323v1,
   https://arxiv.org/abs/2405.13323. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13323.ProbDegStirling

/-!
# Main Identities for Probabilistic Degenerate $r$-Stirling Numbers and $r$-Bell Polynomials

Formalization of all main theorems of Kim and Kim (`arXiv:2405.13323v1`, Section 2):

1. Explicit alternating-difference expectation formula for $S_{2, \lambda}^{(r, Y)}(n + r, k + r)$
   in terms of $\mathbb{E}[(S_{j + r})_{n, \lambda}]$.
2. Explicit convolution formula expressing $S_{2, \lambda}^{(r, Y)}(n + r, k + r)$ via
   $S_1(n - l, m)$, $S_{2, \lambda}^Y(l, k)$, and $\mathbb{E}[S_r^m]$.
3. Explicit expansion expressing $S_{2, \lambda}^{(r, Y)}(n + r, k + r)$ as a linear combination of
   $S_{2, \lambda}^Y(n, m + k)$.
4. Falling-Pochhammer basis transformation between $S_{2, \lambda}^{(r, Y)}(n + r, k + r)$ and
   $S_{2, \lambda}^Y(n, k)$.
5. Coefficient representation $\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x) =
   \sum_{k=0}^{n} S_{2, \lambda}^{(r, Y)}(n + r, k + r)\, x^k$.
6. Binomial convolution formula expressing $\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$ in terms of
   $\mathbb{E}[(S_r)_{m, \lambda}]$ and $\mathrm{Bel}_{n - m, \lambda}^Y(x)$.
7. Dobinski-like infinite-series formula for $\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$ in terms of
   $\mathbb{E}[(S_{k + r})_{n, \lambda}]$.
8. Multiplicative convolution identity relating $\binom{m + k}{m} S_{2, \lambda}^{(r, Y)}(n + r,
   m + k + r)$ to $S_{2, \lambda}^{(r, Y)}(l + r, m + r)$ and $S_{2, \lambda}^Y(n - l, k)$.
9. Polynomial basis identity (repaired index $S_{2, \lambda}^Y(n, j)$ replacing the misprinted
   $S_{2, \lambda}^Y(n, i)$ in the source preprint) expanding
   $\sum_{k=0}^{n} S_{2, \lambda}^{(r, Y)}(n + r, k + r)\, (x)_k$ in powers of $(x + r)^i$.

## Main declarations

- `Papers.arxiv_2405_13323.probDegRStirlingSecond_eq_sum_expectation`
- `Papers.arxiv_2405_13323.probDegRStirlingSecond_eq_sum_signedStirlingFirst`
- `Papers.arxiv_2405_13323.probDegRStirlingSecond_eq_sum_probDegStirlingSecond`
- `Papers.arxiv_2405_13323.sum_probDegRStirlingSecond_mul_descPochhammer`
- `Papers.arxiv_2405_13323.probDegRBellPoly_eq_sum`
- `Papers.arxiv_2405_13323.probDegRBellPoly_eq_sum_choose_expectation`
- `Papers.arxiv_2405_13323.hasSum_probDegRBellPoly_dobinski`
- `Papers.arxiv_2405_13323.probDegRBellPoly_eq_exp_neg_mul_tsum`
- `Papers.arxiv_2405_13323.choose_mul_probDegRStirlingSecond_eq_sum`
- `Papers.arxiv_2405_13323.sum_probDegRStirlingSecond_mul_descPochhammer_eq_double_sum`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Polynomial
open scoped Topology PowerSeries

namespace Papers.arxiv_2405_13323

/-! ### Private algebraic and factorial helper lemmas -/

private lemma constantCoeff_taylorSeries_degMGF_sub_one' {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (lam : ℝ) :
    PowerSeries.constantCoeff (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) = 0 := by
  rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    TauCeti.coeff_taylorSeries]
  simp

private lemma coeff_pow_eq_zero_of_constantCoeff_zero' {q : PowerSeries ℝ}
    (hq : PowerSeries.constantCoeff q = 0) :
    ∀ d e : ℕ, e < d → PowerSeries.coeff e (q ^ d) = 0 := by
  intro d
  induction d with
  | zero =>
    intro e he
    exact absurd he (Nat.not_lt_zero e)
  | succ d ih =>
    intro e he
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne (e - i) 0 with h0 | hne
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hq, mul_zero]
    · have hid : i < d := by omega
      rw [ih i hid, zero_mul]

private lemma coeff_pow_mul_eq_zero_of_constantCoeff_zero' {q r : PowerSeries ℝ}
    (hq : PowerSeries.constantCoeff q = 0) {d e : ℕ} (hed : e < d) :
    PowerSeries.coeff e (q ^ d * r) = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hie : i < e + 1 := Finset.mem_range.mp hi
  rw [coeff_pow_eq_zero_of_constantCoeff_zero' hq d i (by omega), zero_mul]

private lemma smul_eq_C_mul_powerSeries' (c : ℝ) (f : ℝ⟦X⟧) :
    c • f = PowerSeries.C c * f := by
  ext n
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, smul_eq_mul]

private lemma icc_subset_range (a n : ℕ) : Finset.Icc a n ⊆ Finset.range (n + 1) :=
  fun x hx ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hx).2; omega)

private lemma sum_Icc_eq_sum_range {k n : ℕ} (hkn : k ≤ n) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc k n, g j = ∑ m ∈ Finset.range (n - k + 1), g (k + m) := by
  symm
  refine Finset.sum_bij (fun m _ ↦ k + m)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right k m, by rw [Finset.mem_range] at hm; omega⟩)
    (fun a _ b _ h ↦ Nat.add_left_cancel h)
    (fun j hj ↦ ⟨j - k, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
      Nat.add_sub_cancel' (Finset.mem_Icc.mp hj).1⟩)
    (fun _ _ ↦ rfl)

private lemma factorial_mul_inv_mul_inv_eq_choose {n l : ℕ} (hln : l ≤ n) :
    (n.factorial : ℝ) * (l.factorial : ℝ)⁻¹ * ((n - l).factorial : ℝ)⁻¹ = (n.choose l : ℝ) := by
  have hch : (n.choose l : ℝ) * (l.factorial : ℝ) * ((n - l).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
  have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hnl0 : ((n - l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
  field_simp [hl0, hnl0]
  linarith

private lemma inv_factorial_mul_inv_factorial_eq_choose (m k : ℕ) :
    (m.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ =
      ((m + k).choose m : ℝ) * ((m + k).factorial : ℝ)⁻¹ := by
  have hch : ((m + k).choose m : ℝ) * (m.factorial : ℝ) * (k.factorial : ℝ) =
      ((m + k).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m k)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk0 : ((m + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
  field_simp [hm0, hk0, hmk0]
  linarith

private lemma choose_mul_factorial_eq_degenerateDescFactorial_one (r m : ℕ) :
    (r.choose m : ℝ) * (m.factorial : ℝ) = degenerateDescFactorial (1 : ℝ) (r : ℝ) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, degenerateDescFactorial_succ, mul_one, ← ih]
    have hnat : r.choose (m + 1) * (m + 1) = r.choose m * (r - m) :=
      Nat.choose_succ_right_eq r m
    have hcast : (r.choose (m + 1) : ℝ) * ((m : ℝ) + 1) =
        (r.choose m : ℝ) * ((r : ℝ) - (m : ℝ)) := by
      rcases le_or_gt m r with hmr | hrm
      · have hq : (r.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
            (r.choose m : ℝ) * ((r - m : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub hmr, Nat.cast_add, Nat.cast_one] at hq
        exact hq
      · simp [Nat.choose_eq_zero_of_lt hrm, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hrm)]
    push_cast
    linear_combination (m.factorial : ℝ) * hcast

private lemma factorial_mul_coeff_pow_degMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Yseq : ℕ → Ω' → ℝ} (hindep : ProbabilityTheory.iIndepFun Yseq P')
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P)
    (lam : ℝ) (s n : ℕ) :
    (n.factorial : ℝ) * PowerSeries.coeff n (TauCeti.taylorSeries (degMGF P Y lam) 0 ^ s) =
      ∫ ω', degenerateDescFactorial lam (partialSum Yseq s ω') n ∂P' := by
  have hpow : TauCeti.taylorSeries (degMGF P Y lam) 0 ^ s =
      TauCeti.taylorSeries (degMGF P' (partialSum Yseq s) lam) 0 := by
    have hfn : degMGF P Y lam ^ s = degMGF P' (partialSum Yseq s) lam := by
      ext t
      exact (degMGF_partialSum P Y P' hindep hident s lam t).symm
    rw [← TauCeti.taylorSeries_pow (analyticAt_degMGF_zero hY lam) s]
    exact congrArg (fun f ↦ TauCeti.taylorSeries f 0) hfn
  rw [hpow, taylorSeries_degMGF_zero (mem_interior_integrableExpSet_partialSum hY hindep hident s),
    PowerSeries.coeff_mk]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_div_cancel₀ _ hn0

/-! ### Explicit formulas for $S_{2, \lambda}^{(r, Y)}(n + r, k + r)$ -/

/-- Alternating-difference expectation formula for $S_{2, \lambda}^{(r, Y)}(n + r, k + r)$:
$S_{2, \lambda}^{(r, Y)}(n + r, k + r) =
\frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j}\,
\mathbb{E}\big[(S_{j + r})_{n, \lambda}\big]$
for any sequence $(Y_j)$ of mutually independent copies of $Y$. -/
theorem probDegRStirlingSecond_eq_sum_expectation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Yseq : ℕ → Ω' → ℝ} (hindep : ProbabilityTheory.iIndepFun Yseq P')
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P)
    (lam : ℝ) (r n k : ℕ) :
    probDegRStirlingSecond P Y lam r (n + r) (k + r) =
      (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
          ∫ ω', degenerateDescFactorial lam (partialSum Yseq (j + r) ω') n ∂P' := by
  let M : ℝ⟦X⟧ := TauCeti.taylorSeries (degMGF P Y lam) 0
  have hbin : (M - 1) ^ k * M ^ r = ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) • M ^ (j + r) := by
    rw [sub_eq_add_neg, (Commute.all M (-1)).add_pow k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← neg_one_smul ℝ (1 : ℝ⟦X⟧), _root_.smul_pow, one_pow,
      smul_eq_C_mul_powerSeries', smul_eq_C_mul_powerSeries',
      ← map_natCast (PowerSeries.C (R := ℝ)), map_mul, map_pow, pow_add]
    ring
  rw [probDegRStirlingSecond_add_add, probDegRStirlingSecondAux_def, smul_mul_assoc,
    PowerSeries.coeff_smul, smul_eq_mul, hbin, map_sum]
  simp_rw [Finset.mul_sum, PowerSeries.coeff_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstep :
      (n.factorial : ℝ) * ((k.factorial : ℝ)⁻¹ *
          ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * PowerSeries.coeff n (M ^ (j + r)))) =
        (k.factorial : ℝ)⁻¹ * ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
          ((n.factorial : ℝ) * PowerSeries.coeff n (M ^ (j + r)))) := by
    ring
  rw [hstep, factorial_mul_coeff_pow_degMGF hY hindep hident lam (j + r) n]

/-- Canonical product-measure alternating-difference expectation formula for
$S_{2, \lambda}^{(r, Y)}(n + r, k + r)$ over `Measure.infinitePi`. -/
theorem probDegRStirlingSecond_eq_sum_expectation_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    (lam : ℝ) (r n k : ℕ) :
    probDegRStirlingSecond P Y lam r (n + r) (k + r) =
      (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
          ∫ ω', degenerateDescFactorial lam (partialSum iidCoord (j + r) ω') n
            ∂iidProductMeasure P
              (ProbabilityTheory.aemeasurable_of_mem_interior_integrableExpSet hY) := by
  have hmeas := ProbabilityTheory.aemeasurable_of_mem_interior_integrableExpSet hY
  have : IsProbabilityMeasure (iidProductMeasure P hmeas) :=
    isProbabilityMeasure_iidProductMeasure P hmeas
  exact probDegRStirlingSecond_eq_sum_expectation hY
    (iIndepFun_iidCoord P hmeas) (identDistrib_iidCoord P hmeas) lam r n k

/-- Stirling-first convolution formula for $S_{2, \lambda}^{(r, Y)}(n + r, k + r)$:
$S_{2, \lambda}^{(r, Y)}(n + r, k + r) =
\sum_{l=k}^{n} \sum_{m=0}^{n - l}
\binom{n}{l} \lambda^{n - m - l} S_1(n - l, m) S_{2, \lambda}^Y(l, k)\, \mathbb{E}[S_r^m]$
for any sequence $(Y_j)$ of mutually independent copies of $Y$. -/
theorem probDegRStirlingSecond_eq_sum_signedStirlingFirst
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Yseq : ℕ → Ω' → ℝ} (hindep : ProbabilityTheory.iIndepFun Yseq P')
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P)
    (lam : ℝ) (r n k : ℕ) :
    probDegRStirlingSecond P Y lam r (n + r) (k + r) =
      ∑ l ∈ Finset.Icc k n, ∑ m ∈ Finset.range (n - l + 1),
        (n.choose l : ℝ) * lam ^ (n - m - l) *
          (Nat.signedStirlingFirst (n - l) m : ℝ) *
          probDegStirlingSecond P Y lam l k *
          ∫ ω', partialSum Yseq r ω' ^ m ∂P' := by
  let M : ℝ⟦X⟧ := TauCeti.taylorSeries (degMGF P Y lam) 0
  have hr_int := mem_interior_integrableExpSet_partialSum hY hindep hident r
  have hMr_subst : M ^ r =
      (TauCeti.taylorSeries (ProbabilityTheory.mgf (partialSum Yseq r) P') 0).subst
        (PowerSeries.degLog lam) := by
    have hfn : degMGF P Y lam ^ r = degMGF P' (partialSum Yseq r) lam := by
      ext t
      exact (degMGF_partialSum P Y P' hindep hident r lam t).symm
    have hcomp : degMGF P' (partialSum Yseq r) lam =
        ProbabilityTheory.mgf (partialSum Yseq r) P' ∘ degExpExponent lam := rfl
    rw [← TauCeti.taylorSeries_pow (analyticAt_degMGF_zero hY lam) r, hfn, hcomp,
      taylorSeries_comp_of_eq_zero (ProbabilityTheory.analyticAt_mgf hr_int)
        (analyticAt_degExpExponent_zero lam) (degExpExponent_zero_right lam),
      taylorSeries_degExpExponent_zero]
  have hcoeff_Mr : ∀ s : ℕ, PowerSeries.coeff s (M ^ r) =
      (s.factorial : ℝ)⁻¹ * ∑ m ∈ Finset.range (s + 1),
        lam ^ (s - m) * (Nat.signedStirlingFirst s m : ℝ) *
          ∫ ω', partialSum Yseq r ω' ^ m ∂P' := fun s ↦ by
    have hconst : PowerSeries.constantCoeff (PowerSeries.degLog lam) = 0 :=
      PowerSeries.constantCoeff_degLog lam
    rw [hMr_subst, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hconst),
      finsum_eq_sum_of_support_subset _ (s := Finset.range (s + 1)), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hmgf_coeff :
          PowerSeries.coeff m
              (TauCeti.taylorSeries (ProbabilityTheory.mgf (partialSum Yseq r) P') 0) =
            (m.factorial : ℝ)⁻¹ * ∫ ω', partialSum Yseq r ω' ^ m ∂P' := by
        rw [(ProbabilityTheory.hasFPowerSeriesAt_mgf hr_int).coeff_taylorSeries,
          FormalMultilinearSeries.coeff_ofScalars]
        simp [div_eq_inv_mul]
      rw [smul_eq_mul, hmgf_coeff, coeff_pow_degLog, degenerateStirlingFirst_def]
      have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm0]
    · intro m hm
      rw [Function.mem_support, ne_eq] at hm
      by_contra hmem
      simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hmem
      have hpow0 := coeff_pow_eq_zero_of_constantCoeff_zero' hconst m s
        (Nat.lt_of_succ_le hmem)
      exact hm (by simp [hpow0])
  rw [probDegRStirlingSecond_add_add, probDegRStirlingSecondAux_def,
    powerSeries_probDegStirlingSecond, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  have hrange :
      (∑ l ∈ Finset.range (n + 1), (n.factorial : ℝ) *
          (PowerSeries.coeff l
            (PowerSeries.mk fun j : ℕ ↦ (j.factorial : ℝ)⁻¹ * probDegStirlingSecond P Y lam j k) *
            PowerSeries.coeff (n - l) (M ^ r))) =
        ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - l + 1),
          (n.choose l : ℝ) * lam ^ (n - m - l) *
            (Nat.signedStirlingFirst (n - l) m : ℝ) *
            probDegStirlingSecond P Y lam l k *
            ∫ ω', partialSum Yseq r ω' ^ m ∂P' := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [PowerSeries.coeff_mk, hcoeff_Mr (n - l)]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hch := factorial_mul_inv_mul_inv_eq_choose hln
    have hsub : n - l - m = n - m - l := Nat.sub_right_comm n l m
    have hstep :
        (n.factorial : ℝ) * ((l.factorial : ℝ)⁻¹ * probDegStirlingSecond P Y lam l k *
            (((n - l).factorial : ℝ)⁻¹ *
              (lam ^ (n - l - m) * (Nat.signedStirlingFirst (n - l) m : ℝ) *
                ∫ ω', partialSum Yseq r ω' ^ m ∂P'))) =
          ((n.factorial : ℝ) * (l.factorial : ℝ)⁻¹ * ((n - l).factorial : ℝ)⁻¹) *
            lam ^ (n - m - l) * (Nat.signedStirlingFirst (n - l) m : ℝ) *
            probDegStirlingSecond P Y lam l k * ∫ ω', partialSum Yseq r ω' ^ m ∂P' := by
      rw [hsub]
      ring
    rw [hstep, hch]
  rw [hrange]
  symm
  refine Finset.sum_subset (icc_subset_range k n) fun l hl hmem ↦ ?_
  have hlk : l < k := by
    by_contra hkl
    exact hmem (Finset.mem_Icc.mpr ⟨not_lt.mp hkl, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)⟩)
  rw [probDegStirlingSecond_eq_zero_of_lt P Y lam hlk]
  simp

/-- Canonical product-measure Stirling-first convolution formula for
$S_{2, \lambda}^{(r, Y)}(n + r, k + r)$ over `Measure.infinitePi`. -/
theorem probDegRStirlingSecond_eq_sum_signedStirlingFirst_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    (lam : ℝ) (r n k : ℕ) :
    probDegRStirlingSecond P Y lam r (n + r) (k + r) =
      ∑ l ∈ Finset.Icc k n, ∑ m ∈ Finset.range (n - l + 1),
        (n.choose l : ℝ) * lam ^ (n - m - l) *
          (Nat.signedStirlingFirst (n - l) m : ℝ) *
          probDegStirlingSecond P Y lam l k *
          ∫ ω', partialSum iidCoord r ω' ^ m
            ∂iidProductMeasure P
              (ProbabilityTheory.aemeasurable_of_mem_interior_integrableExpSet hY) := by
  have hmeas := ProbabilityTheory.aemeasurable_of_mem_interior_integrableExpSet hY
  have : IsProbabilityMeasure (iidProductMeasure P hmeas) :=
    isProbabilityMeasure_iidProductMeasure P hmeas
  exact probDegRStirlingSecond_eq_sum_signedStirlingFirst hY
    (iIndepFun_iidCoord P hmeas) (identDistrib_iidCoord P hmeas) lam r n k

/-- Expansion of $S_{2, \lambda}^{(r, Y)}(n + r, k + r)$ in terms of $S_{2, \lambda}^Y(n, m + k)$:
$S_{2, \lambda}^{(r, Y)}(n + r, k + r) =
\sum_{m=0}^{n - k} \binom{m + k}{m} \binom{r}{m} m!\, S_{2, \lambda}^Y(n, m + k)$. -/
theorem probDegRStirlingSecond_eq_sum_probDegStirlingSecond
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (lam : ℝ) (r n k : ℕ) :
    probDegRStirlingSecond P Y lam r (n + r) (k + r) =
      ∑ m ∈ Finset.range (n - k + 1),
        ((m + k).choose m : ℝ) * (r.choose m : ℝ) * (m.factorial : ℝ) *
          probDegStirlingSecond P Y lam n (m + k) := by
  let U : ℝ⟦X⟧ := TauCeti.taylorSeries (degMGF P Y lam) 0 - 1
  have hMr : TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r =
      ∑ m ∈ Finset.range (r + 1), (r.choose m : ℝ) • U ^ m := by
    have h1 : TauCeti.taylorSeries (degMGF P Y lam) 0 = U + 1 := by simp [U]
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, mul_one, smul_eq_C_mul_powerSeries',
      map_natCast (PowerSeries.C (R := ℝ)), mul_comm]
  have hprod :
      (((k.factorial : ℝ)⁻¹ : ℝ) • U ^ k) * TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r =
        ∑ m ∈ Finset.range (r + 1),
          (((m + k).choose m : ℝ) * (r.choose m : ℝ) * (m.factorial : ℝ)) •
            ((((m + k).factorial : ℝ)⁻¹ : ℝ) • U ^ (m + k)) := by
    rw [hMr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, ← pow_add U k m, add_comm k m]
    congr 1
    have hch : ((m + k).choose m : ℝ) * (m.factorial : ℝ) * (k.factorial : ℝ) =
        ((m + k).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m k)
      rw [Nat.add_sub_cancel_left] at h
      exact_mod_cast h
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmk0 : ((m + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
    field_simp [hm0, hk0, hmk0]
    linear_combination -(r.choose m : ℝ) * hch
  have hsum_r :
      probDegRStirlingSecond P Y lam r (n + r) (k + r) =
        ∑ m ∈ Finset.range (r + 1),
          ((m + k).choose m : ℝ) * (r.choose m : ℝ) * (m.factorial : ℝ) *
            probDegStirlingSecond P Y lam n (m + k) := by
    rw [probDegRStirlingSecond_add_add, probDegRStirlingSecondAux_def]
    have hU_eq :
        (((k.factorial : ℝ)⁻¹ : ℝ) •
            (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) ^ k) *
          TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r =
          (((k.factorial : ℝ)⁻¹ : ℝ) • U ^ k) *
            TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r :=
      rfl
    rw [hU_eq, hprod, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul,
      mul_left_comm (n.factorial : ℝ) _ (PowerSeries.coeff n _)]
    change ((m + k).choose m : ℝ) * (r.choose m : ℝ) * (m.factorial : ℝ) *
        ((n.factorial : ℝ) * PowerSeries.coeff n
          ((((m + k).factorial : ℝ)⁻¹ : ℝ) •
            (TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) ^ (m + k))) =
      ((m + k).choose m : ℝ) * (r.choose m : ℝ) * (m.factorial : ℝ) *
        probDegStirlingSecond P Y lam n (m + k)
    rw [← probDegStirlingSecond_def]
  rw [hsum_r]
  let f : ℕ → ℝ := fun m ↦
    ((m + k).choose m : ℝ) * (r.choose m : ℝ) * (m.factorial : ℝ) *
      probDegStirlingSecond P Y lam n (m + k)
  let N : ℕ := max r (n - k) + 1
  have h1 : ∑ m ∈ Finset.range (r + 1), f m = ∑ m ∈ Finset.range N, f m := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) ?_
    intro m _ hmem
    rw [Finset.mem_range, not_lt] at hmem
    simp [f, Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hmem)]
  have h2 : ∑ m ∈ Finset.range (n - k + 1), f m = ∑ m ∈ Finset.range N, f m := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ _))) ?_
    intro m _ hmem
    rw [Finset.mem_range, not_lt] at hmem
    have hnmk : n < m + k := by omega
    simp [f, probDegStirlingSecond_eq_zero_of_lt P Y lam hnmk]
  exact h1.trans h2.symm

/-- Falling-Pochhammer basis transformation between $S_{2, \lambda}^{(r, Y)}(n + r, k + r)$ and
$S_{2, \lambda}^Y(n, k)$:
$\sum_{k=0}^{n} S_{2, \lambda}^{(r, Y)}(n + r, k + r)\, (x)_k =
\sum_{k=0}^{n} S_{2, \lambda}^Y(n, k)\, (x + r)_k$. -/
theorem sum_probDegRStirlingSecond_mul_descPochhammer
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (lam x : ℝ) (r n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        probDegRStirlingSecond P Y lam r (n + r) (k + r) * (descPochhammer ℝ k).eval x =
      ∑ k ∈ Finset.range (n + 1),
        probDegStirlingSecond P Y lam n k * (descPochhammer ℝ k).eval (x + (r : ℝ)) := by
  symm
  calc ∑ j ∈ Finset.range (n + 1),
        probDegStirlingSecond P Y lam n j * (descPochhammer ℝ j).eval (x + (r : ℝ))
      = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          probDegStirlingSecond P Y lam n j *
            ((j.choose k : ℝ) * (descPochhammer ℝ k).eval x *
              ((r.choose (j - k) : ℝ) * ((j - k).factorial : ℝ))) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← Finset.mul_sum]
        congr 1
        rw [← degenerateDescFactorial_one_left, degenerateDescFactorial_add 1 x (r : ℝ) j]
        simp_rw [← choose_mul_factorial_eq_degenerateDescFactorial_one,
          degenerateDescFactorial_one_left]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjn)) fun k _ hk ↦ ?_
        rw [Finset.mem_range, not_lt] at hk
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hk), Nat.cast_zero, zero_mul, zero_mul]
    _ = ∑ k ∈ Finset.range (n + 1), (descPochhammer ℝ k).eval x *
          ∑ j ∈ Finset.range (n + 1),
            (j.choose k : ℝ) * (r.choose (j - k) : ℝ) * ((j - k).factorial : ℝ) *
              probDegStirlingSecond P Y lam n j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ k ∈ Finset.range (n + 1),
          probDegRStirlingSecond P Y lam r (n + r) (k + r) * (descPochhammer ℝ k).eval x := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hinner :
            (∑ j ∈ Finset.range (n + 1),
                (j.choose k : ℝ) * (r.choose (j - k) : ℝ) * ((j - k).factorial : ℝ) *
                  probDegStirlingSecond P Y lam n j) =
              probDegRStirlingSecond P Y lam r (n + r) (k + r) := by
          have hicc :
              (∑ j ∈ Finset.range (n + 1),
                  (j.choose k : ℝ) * (r.choose (j - k) : ℝ) * ((j - k).factorial : ℝ) *
                    probDegStirlingSecond P Y lam n j) =
                ∑ j ∈ Finset.Icc k n,
                  (j.choose k : ℝ) * (r.choose (j - k) : ℝ) * ((j - k).factorial : ℝ) *
                    probDegStirlingSecond P Y lam n j := by
            symm
            refine Finset.sum_subset (icc_subset_range k n) fun j hj hmem ↦ ?_
            have hjk : j < k := by
              by_contra hkj
              exact hmem
                (Finset.mem_Icc.mpr ⟨not_lt.mp hkj, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩)
            simp [Nat.choose_eq_zero_of_lt hjk]
          rw [hicc, sum_Icc_eq_sum_range hkn,
            probDegRStirlingSecond_eq_sum_probDegStirlingSecond]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Nat.add_sub_cancel_left, add_comm k m]
          have hcs : (m + k).choose k = (m + k).choose m := by
            simpa [Nat.add_sub_cancel_left] using Nat.choose_symm (Nat.le_add_right m k)
          rw [hcs]
        rw [hinner, mul_comm]

/-! ### Identities for $\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$, recurrence, and basis expansion -/

/-- Coefficient expansion of $\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$ in terms of
$S_{2, \lambda}^{(r, Y)}(n + r, k + r)$:
$\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x) =
\sum_{k=0}^{n} S_{2, \lambda}^{(r, Y)}(n + r, k + r)\, x^k$. -/
theorem probDegRBellPoly_eq_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (lam : ℝ) (r : ℕ) (x : ℝ) (n : ℕ) :
    probDegRBellPoly P Y lam r x n =
      ∑ k ∈ Finset.range (n + 1),
        probDegRStirlingSecond P Y lam r (n + r) (k + r) * x ^ k := by
  let M : ℝ⟦X⟧ := TauCeti.taylorSeries (degMGF P Y lam) 0
  let U : ℝ⟦X⟧ := M - 1
  have hU0 : PowerSeries.constantCoeff U = 0 := constantCoeff_taylorSeries_degMGF_sub_one' P Y lam
  have hq0 : PowerSeries.constantCoeff (PowerSeries.C x * U) = 0 := by simp [hU0]
  rw [probDegRBellPoly_def, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  calc ∑ l ∈ Finset.range (n + 1),
        (n.factorial : ℝ) * (PowerSeries.coeff l (M ^ r) *
          PowerSeries.coeff (n - l) ((PowerSeries.exp ℝ).subst (PowerSeries.C x * U)))
      = ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (n.factorial : ℝ) * (PowerSeries.coeff l (M ^ r) *
            (((k.factorial : ℝ)⁻¹ * PowerSeries.coeff (n - l) (U ^ k)) * x ^ k)) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hq0),
          finsum_eq_sum_of_support_subset (M := ℝ) (s := Finset.range (n + 1))]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hqk : (PowerSeries.C x * U) ^ k = PowerSeries.C (x ^ k) * U ^ k := by
            simp only [mul_pow, ← map_pow]
          rw [smul_eq_mul, PowerSeries.coeff_exp, eq_ratCast, hqk, PowerSeries.coeff_C_mul]
          push_cast
          ring
        · intro k hk
          rw [Function.mem_support, ne_eq] at hk
          by_contra hmem
          simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hmem
          have hqk := coeff_pow_eq_zero_of_constantCoeff_zero' hq0 k (n - l) (by omega)
          exact hk (by simp [hqk])
    _ = ∑ k ∈ Finset.range (n + 1),
          ((n.factorial : ℝ) *
            ∑ l ∈ Finset.range (n + 1),
              PowerSeries.coeff l (M ^ r) *
                ((k.factorial : ℝ)⁻¹ * PowerSeries.coeff (n - l) (U ^ k))) *
            x ^ k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ k ∈ Finset.range (n + 1),
          probDegRStirlingSecond P Y lam r (n + r) (k + r) * x ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * x ^ k) ?_
        rw [probDegRStirlingSecond_add_add, probDegRStirlingSecondAux_def, smul_mul_assoc,
          mul_comm (U ^ k) (M ^ r), PowerSeries.coeff_smul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_eq_mul,
          ← mul_assoc (n.factorial : ℝ) (k.factorial : ℝ)⁻¹, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only
        ring

/-- Binomial convolution formula for $\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$:
$\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x) =
\sum_{m=0}^{n} \binom{n}{m} \mathbb{E}\big[(S_r)_{m, \lambda}\big]\,
\mathrm{Bel}_{n - m, \lambda}^Y(x)$
for any sequence $(Y_j)$ of mutually independent copies of $Y$. -/
theorem probDegRBellPoly_eq_sum_choose_expectation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Yseq : ℕ → Ω' → ℝ} (hindep : ProbabilityTheory.iIndepFun Yseq P')
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P)
    (lam : ℝ) (r : ℕ) (x : ℝ) (n : ℕ) :
    probDegRBellPoly P Y lam r x n =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) *
          (∫ ω', degenerateDescFactorial lam (partialSum Yseq r ω') m ∂P') *
          probDegBellPoly P Y lam x (n - m) := by
  rw [probDegRBellPoly_def, powerSeries_probDegBellPoly, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [PowerSeries.coeff_mk]
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hstep :
      (n.factorial : ℝ) *
          (PowerSeries.coeff m (TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r) *
            (((n - m).factorial : ℝ)⁻¹ * probDegBellPoly P Y lam x (n - m))) =
        ((n.factorial : ℝ) * (m.factorial : ℝ)⁻¹ * ((n - m).factorial : ℝ)⁻¹) *
          ((m.factorial : ℝ) *
            PowerSeries.coeff m (TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r)) *
          probDegBellPoly P Y lam x (n - m) := by
    field_simp [hm0]
  rw [hstep, factorial_mul_inv_mul_inv_eq_choose hmn,
    factorial_mul_coeff_pow_degMGF hY hindep hident lam r m]

/-- Canonical product-measure binomial convolution formula for
$\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$ over `Measure.infinitePi`. -/
theorem probDegRBellPoly_eq_sum_choose_expectation_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    (lam : ℝ) (r : ℕ) (x : ℝ) (n : ℕ) :
    probDegRBellPoly P Y lam r x n =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) *
          (∫ ω', degenerateDescFactorial lam (partialSum iidCoord r ω') m
            ∂iidProductMeasure P
              (ProbabilityTheory.aemeasurable_of_mem_interior_integrableExpSet hY)) *
          probDegBellPoly P Y lam x (n - m) := by
  have hmeas := ProbabilityTheory.aemeasurable_of_mem_interior_integrableExpSet hY
  have : IsProbabilityMeasure (iidProductMeasure P hmeas) :=
    isProbabilityMeasure_iidProductMeasure P hmeas
  exact probDegRBellPoly_eq_sum_choose_expectation hY
    (iIndepFun_iidCoord P hmeas) (identDistrib_iidCoord P hmeas) lam r x n

private lemma integral_degenerateDescFactorial_add_eq_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Yseq : ℕ → Ω' → ℝ} (hindep : ProbabilityTheory.iIndepFun Yseq P')
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P)
    (lam : ℝ) (r n k : ℕ) :
    ∫ ω', degenerateDescFactorial lam (partialSum Yseq (k + r) ω') n ∂P' =
      ∑ m ∈ Finset.range (n + 1),
        (k.choose m : ℝ) * (m.factorial : ℝ) *
          probDegRStirlingSecond P Y lam r (n + r) (m + r) := by
  let M : ℝ⟦X⟧ := TauCeti.taylorSeries (degMGF P Y lam) 0
  let U : ℝ⟦X⟧ := M - 1
  have hU0 : PowerSeries.constantCoeff U = 0 := constantCoeff_taylorSeries_degMGF_sub_one' P Y lam
  have hMkr : M ^ (k + r) = ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) • (U ^ m * M ^ r) := by
    have h1 : M = U + 1 := by simp [U]
    rw [pow_add, h1, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, mul_one, mul_comm (U ^ m), smul_eq_C_mul_powerSeries',
      map_natCast (PowerSeries.C (R := ℝ))]
    ring
  rw [← factorial_mul_coeff_pow_degMGF hY hindep hident lam (k + r) n]
  change (n.factorial : ℝ) * PowerSeries.coeff n (M ^ (k + r)) = _
  rw [hMkr, map_sum]
  let N : ℕ := max k n + 1
  have hk_sub :
      (∑ m ∈ Finset.range (k + 1), PowerSeries.coeff n ((k.choose m : ℝ) • (U ^ m * M ^ r))) =
        ∑ m ∈ Finset.range N, PowerSeries.coeff n ((k.choose m : ℝ) • (U ^ m * M ^ r)) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) ?_
    intro m _ hmem
    rw [Finset.mem_range, not_lt] at hmem
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hmem)]
  have hn_sub :
      (∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n ((k.choose m : ℝ) • (U ^ m * M ^ r))) =
        ∑ m ∈ Finset.range N, PowerSeries.coeff n ((k.choose m : ℝ) • (U ^ m * M ^ r)) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ _))) ?_
    intro m _ hmem
    rw [Finset.mem_range, not_lt] at hmem
    rw [PowerSeries.coeff_smul,
      coeff_pow_mul_eq_zero_of_constantCoeff_zero' hU0 (Nat.lt_of_succ_le hmem), smul_zero]
  rw [hk_sub, ← hn_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hUM : PowerSeries.coeff n (U ^ m * M ^ r) =
      PowerSeries.coeff n
        ((TauCeti.taylorSeries (degMGF P Y lam) 0 - 1) ^ m *
          TauCeti.taylorSeries (degMGF P Y lam) 0 ^ r) :=
    rfl
  rw [PowerSeries.coeff_smul, smul_eq_mul, hUM, probDegRStirlingSecond_add_add,
    probDegRStirlingSecondAux_def, smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul]
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm0]

/-- Convergent Dobinski-like series for $\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$:
$\sum_{k=0}^{\infty} x^k \frac{\mathbb{E}[(S_{k + r})_{n, \lambda}]}{k!} =
e^x\, \mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$
for any sequence $(Y_j)$ of mutually independent copies of $Y$. -/
theorem hasSum_probDegRBellPoly_dobinski
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Yseq : ℕ → Ω' → ℝ} (hindep : ProbabilityTheory.iIndepFun Yseq P')
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P)
    (lam : ℝ) (r : ℕ) (x : ℝ) (n : ℕ) :
    HasSum
      (fun k : ℕ ↦
        x ^ k * ((∫ ω', degenerateDescFactorial lam (partialSum Yseq (k + r) ω') n ∂P') /
          (k.factorial : ℝ)))
      (Real.exp x * probDegRBellPoly P Y lam r x n) := by
  let S : ℕ → ℝ := fun m ↦ probDegRStirlingSecond P Y lam r (n + r) (m + r)
  let g : ℕ → ℕ → ℝ := fun m k ↦
    x ^ k * (((k.choose m : ℝ) * (m.factorial : ℝ) * S m) / (k.factorial : ℝ))
  have hg_col : ∀ m : ℕ, HasSum (g m) (Real.exp x * (S m * x ^ m)) := fun m ↦ by
    have hshift : HasSum (fun j : ℕ ↦ g m (j + m)) (Real.exp x * (S m * x ^ m)) := by
      have hexp := (NormedSpace.expSeries_div_hasSum_exp x).mul_left (S m * x ^ m)
      rw [← Real.exp_eq_exp_ℝ, mul_comm (S m * x ^ m) (Real.exp x)] at hexp
      refine hexp.congr_fun fun j ↦ ?_
      dsimp only [g]
      have hch_nat : ((j + m).choose m : ℝ) * (m.factorial : ℝ) * (j.factorial : ℝ) =
          ((j + m).factorial : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m j)
        rw [Nat.add_sub_cancel_right] at h
        exact_mod_cast h
      have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hjm0 : ((j + m).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + m))
      rw [pow_add]
      field_simp [hj0, hjm0]
      linear_combination (S m * x ^ j * x ^ m) * hch_nat
    have hzero : ∀ k ∈ Finset.range m, g m k = 0 := fun k hk ↦ by
      simp [g, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
    exact (hasSum_nat_add_iff' m).mp (by simpa [Finset.sum_eq_zero hzero] using hshift)
  have hsum_m :
      HasSum (fun k : ℕ ↦ ∑ m ∈ Finset.range (n + 1), g m k)
        (∑ m ∈ Finset.range (n + 1), Real.exp x * (S m * x ^ m)) :=
    hasSum_sum fun m _ ↦ hg_col m
  have htarget : ∑ m ∈ Finset.range (n + 1), Real.exp x * (S m * x ^ m) =
      Real.exp x * probDegRBellPoly P Y lam r x n := by
    rw [← Finset.mul_sum, probDegRBellPoly_eq_sum]
  rw [htarget] at hsum_m
  refine hsum_m.congr_fun fun k ↦ ?_
  rw [integral_degenerateDescFactorial_add_eq_sum hY hindep hident lam r n k, Finset.sum_div,
    Finset.mul_sum]

/-- Dobinski-like formula for $\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$:
$\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x) =
e^{-x} \sum_{k=0}^{\infty} x^k \frac{\mathbb{E}[(S_{k + r})_{n, \lambda}]}{k!}$
for any sequence $(Y_j)$ of mutually independent copies of $Y$. -/
theorem probDegRBellPoly_eq_exp_neg_mul_tsum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Yseq : ℕ → Ω' → ℝ} (hindep : ProbabilityTheory.iIndepFun Yseq P')
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (Yseq j) Y P' P)
    (lam : ℝ) (r : ℕ) (x : ℝ) (n : ℕ) :
    probDegRBellPoly P Y lam r x n =
      Real.exp (-x) * ∑' k : ℕ,
        x ^ k * ((∫ ω', degenerateDescFactorial lam (partialSum Yseq (k + r) ω') n ∂P') /
          (k.factorial : ℝ)) := by
  rw [(hasSum_probDegRBellPoly_dobinski hY hindep hident lam r x n).tsum_eq,
    ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Canonical product-measure Dobinski-like formula for $\mathrm{Bel}_{n, \lambda}^{(r, Y)}(x)$
over `Measure.infinitePi`. -/
theorem probDegRBellPoly_eq_exp_neg_mul_tsum_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    (lam : ℝ) (r : ℕ) (x : ℝ) (n : ℕ) :
    probDegRBellPoly P Y lam r x n =
      Real.exp (-x) * ∑' k : ℕ,
        x ^ k *
          ((∫ ω', degenerateDescFactorial lam (partialSum iidCoord (k + r) ω') n
            ∂iidProductMeasure P
              (ProbabilityTheory.aemeasurable_of_mem_interior_integrableExpSet hY)) /
          (k.factorial : ℝ)) := by
  have hmeas := ProbabilityTheory.aemeasurable_of_mem_interior_integrableExpSet hY
  have : IsProbabilityMeasure (iidProductMeasure P hmeas) :=
    isProbabilityMeasure_iidProductMeasure P hmeas
  exact probDegRBellPoly_eq_exp_neg_mul_tsum hY
    (iIndepFun_iidCoord P hmeas) (identDistrib_iidCoord P hmeas) lam r x n

/-- Multiplicative convolution identity for $S_{2, \lambda}^{(r, Y)}(n + r, m + k + r)$:
$\binom{m + k}{m} S_{2, \lambda}^{(r, Y)}(n + r, m + k + r) =
\sum_{l=m}^{n - k} \binom{n}{l} S_{2, \lambda}^{(r, Y)}(l + r, m + r)\,
S_{2, \lambda}^Y(n - l, k)$. -/
theorem choose_mul_probDegRStirlingSecond_eq_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (lam : ℝ) (r m k n : ℕ) :
    ((m + k).choose m : ℝ) * probDegRStirlingSecond P Y lam r (n + r) (m + k + r) =
      ∑ l ∈ Finset.Icc m (n - k),
        (n.choose l : ℝ) *
          probDegRStirlingSecond P Y lam r (l + r) (m + r) *
          probDegStirlingSecond P Y lam (n - l) k := by
  let M : ℝ⟦X⟧ := TauCeti.taylorSeries (degMGF P Y lam) 0
  let U : ℝ⟦X⟧ := M - 1
  have hprod :
      (((m.factorial : ℝ)⁻¹ : ℝ) • U ^ m * M ^ r) * (((k.factorial : ℝ)⁻¹ : ℝ) • U ^ k) =
        ((m + k).choose m : ℝ) •
          ((((m + k).factorial : ℝ)⁻¹ : ℝ) • U ^ (m + k) * M ^ r) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, smul_mul_assoc, smul_smul,
      mul_comm (k.factorial : ℝ)⁻¹, inv_factorial_mul_inv_factorial_eq_choose m k]
    congr 1
    rw [pow_add]
    ring
  have hrange :
      ((m + k).choose m : ℝ) * probDegRStirlingSecond P Y lam r (n + r) (m + k + r) =
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) *
            probDegRStirlingSecond P Y lam r (l + r) (m + r) *
            probDegStirlingSecond P Y lam (n - l) k := by
    have hcoeff := congrArg (fun f : ℝ⟦X⟧ ↦ (n.factorial : ℝ) * PowerSeries.coeff n f) hprod
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_smul, smul_eq_mul, Finset.mul_sum] at hcoeff
    have hR : ((m + k).choose m : ℝ) * probDegRStirlingSecond P Y lam r (n + r) (m + k + r) =
        (n.factorial : ℝ) * (((m + k).choose m : ℝ) * PowerSeries.coeff n
          ((((m + k).factorial : ℝ)⁻¹ : ℝ) • U ^ (m + k) * M ^ r)) := by
      rw [probDegRStirlingSecond_add_add, probDegRStirlingSecondAux_def]
      ring
    rw [hR, ← hcoeff]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hL : probDegRStirlingSecond P Y lam r (l + r) (m + r) =
        (l.factorial : ℝ) * PowerSeries.coeff l (((m.factorial : ℝ)⁻¹ : ℝ) • U ^ m * M ^ r) :=
      probDegRStirlingSecond_add_add P Y lam r l m
    have hS : probDegStirlingSecond P Y lam (n - l) k =
        ((n - l).factorial : ℝ) * PowerSeries.coeff (n - l) (((k.factorial : ℝ)⁻¹ : ℝ) • U ^ k) :=
      rfl
    have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hnl0 : ((n - l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
    rw [hL, hS, ← factorial_mul_inv_mul_inv_eq_choose hln]
    field_simp [hl0, hnl0]
  rw [hrange]
  symm
  refine Finset.sum_subset ?_ fun l hl hmem ↦ ?_
  · intro l hl
    rw [Finset.mem_Icc] at hl
    rw [Finset.mem_range]
    omega
  · have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rcases lt_or_ge l m with hlm | hml
    · rw [probDegRStirlingSecond_add_add,
        probDegRStirlingSecondAux_eq_zero_of_lt P Y lam r hlm, mul_zero, zero_mul]
    · have hnlk : n - l < k := by
        by_contra hknl
        exact hmem (Finset.mem_Icc.mpr ⟨hml, by omega⟩)
      rw [probDegStirlingSecond_eq_zero_of_lt P Y lam hnlk, mul_zero]

private lemma eval_descPochhammer_eq_sum_signedStirlingFirst' (x : ℝ) (n : ℕ) :
    (descPochhammer ℝ n).eval x =
      ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : ℝ) * x ^ k := by
  rw [← degenerateDescFactorial_one_left, ← eval_degenerateDescPochhammer,
    degenerateDescPochhammer_eq_sum_degenerateStirlingFirst (1 : ℝ) n, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Repaired polynomial basis identity expanding
$\sum_{k=0}^{n} S_{2, \lambda}^{(r, Y)}(n + r, k + r)\, (x)_k$ in powers of $(x + r)^i$:
$\sum_{k=0}^{n} S_{2, \lambda}^{(r, Y)}(n + r, k + r)\, (x)_k =
\sum_{i=0}^{n} \sum_{j=i}^{n} S_1(j, i)\, S_{2, \lambda}^Y(n, j)\, (x + r)^i$
(with the corrected index $S_{2, \lambda}^Y(n, j)$ replacing the misprinted
$S_{2, \lambda}^Y(n, i)$ in the source preprint). -/
theorem sum_probDegRStirlingSecond_mul_descPochhammer_eq_double_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (lam x : ℝ) (r n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        probDegRStirlingSecond P Y lam r (n + r) (k + r) * (descPochhammer ℝ k).eval x =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc i n,
        (Nat.signedStirlingFirst j i : ℝ) *
          probDegStirlingSecond P Y lam n j * (x + (r : ℝ)) ^ i := by
  rw [sum_probDegRStirlingSecond_mul_descPochhammer]
  calc ∑ j ∈ Finset.range (n + 1),
        probDegStirlingSecond P Y lam n j * (descPochhammer ℝ j).eval (x + (r : ℝ))
      = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
          probDegStirlingSecond P Y lam n j *
            ((Nat.signedStirlingFirst j i : ℝ) * (x + (r : ℝ)) ^ i) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← Finset.mul_sum]
        congr 1
        rw [eval_descPochhammer_eq_sum_signedStirlingFirst']
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjn)) fun i _ hi ↦ ?_
        rw [Finset.mem_range, not_lt] at hi
        simp [Nat.signedStirlingFirst_eq_zero_of_lt (Nat.lt_of_succ_le hi)]
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst j i : ℝ) *
            probDegStirlingSecond P Y lam n j * (x + (r : ℝ)) ^ i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc i n,
          (Nat.signedStirlingFirst j i : ℝ) *
            probDegStirlingSecond P Y lam n j * (x + (r : ℝ)) ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        symm
        refine Finset.sum_subset (icc_subset_range i n) fun j hj hmem ↦ ?_
        have hji : j < i := by
          by_contra hij
          exact hmem
            (Finset.mem_Icc.mpr ⟨not_lt.mp hij, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩)
        simp [Nat.signedStirlingFirst_eq_zero_of_lt hji]

end Papers.arxiv_2405_13323
