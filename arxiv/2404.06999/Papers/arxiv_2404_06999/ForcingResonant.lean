module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "On quantum Floquet
   theorem", arXiv:2404.06999, https://arxiv.org/abs/2404.06999. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2404_06999.FirstApproximation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Shared Forcing Helpers and Anti-Diagonal Resonant Bound

This module decomposes the forcing integral $\Phi_k(t)$ into its modewise series, establishes
integration-by-parts and small-divisor bounds for individual mode interactions, and proves Case (c)
($k = -k_0$, $k_0 \neq 0$) of Lemma 3.2 (`\label{lem:Phi}`, Section 5.3) of Treschev's
*On quantum Floquet theorem*.

## Main declarations

* `Papers.arxiv_2404_06999.phiTerm` and `Papers.arxiv_2404_06999.phiForcing_eq_tsum_phiTerm`:
  modewise term $\Phi_{k,j}(t)$ and dominated-convergence series expansion
  $\Phi_k(t) = \sum_{j \in \mathbb{Z}} \Phi_{k,j}(t)$.
* `Papers.arxiv_2404_06999.norm_phi_b1_term_le`, `Papers.arxiv_2404_06999.norm_phi_b2_term_le`,
  `Papers.arxiv_2404_06999.norm_phi_rem_ibp_term_le`, and
  `Papers.arxiv_2404_06999.norm_phi_b4_term_le`: shared termwise integration-by-parts bounds.
* `Papers.arxiv_2404_06999.norm_phiForcing_neg_self_le`: anti-diagonal resonant bound
  (`Lemma 3.2`, case `(c)`, `\label{I}`--`\label{J}`) for $k = -k_0$ with $k_0 \neq 0$.

## Source correspondence

* Forcing series decomposition: `phiTerm`, `phiForcing_eq_tsum_phiTerm`.
* Anti-diagonal resonant forcing bound (`\label{lem:Phi}`, case `(c)`, `\label{I}`--`\label{J}`):
  `norm_phiForcing_neg_self_le`.

## Formalization Notes

None.
-/
public section
open Filter MeasureTheory Topology
open scoped Interval Real
open scoped Papers.arxiv_2404_06999
namespace Papers.arxiv_2404_06999

/-! ### 1. Series decomposition of the forcing integral -/

/-- The $j$-th mode contribution $\Phi_{k,j}(t)$ to the forcing integral $\Phi_k(t)$. -/
noncomputable def phiTerm
    (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ k : ℤ) (t : ℝ) (j : ℤ) : ℂ :=
  ∫ τ in (0 : ℝ)..t,
    if j = k₀ then 0
    else star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ * firstApproxMode V h k₀ j τ

@[simp] lemma phiTerm_self (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) (k₀ k : ℤ) (t : ℝ) :
    phiTerm V h k₀ k t k₀ = 0 := by simp [phiTerm]

lemma phiTerm_of_ne (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) {k₀ k j : ℤ} (hj : j ≠ k₀)
    (t : ℝ) :
    phiTerm V h k₀ k t j = ∫ τ in (0 : ℝ)..t,
      star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ * firstApproxMode V h k₀ j τ := by
  simp [phiTerm, hj]

theorem phiForcing_eq_tsum_phiTerm {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ}
    {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) {h : ℝ} (hh : 0 < h)
    (k₀ k : ℤ) (t : ℝ) :
    phiForcing V h k₀ k t = ∑' j : ℤ, phiTerm V h k₀ k t j := by
  have hcv := hV.cv_nonneg
  have hh0 := hh.le
  let F : ℤ → ℝ → ℂ := fun j τ ↦
    if j = k₀ then 0
    else star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ * firstApproxMode V h k₀ j τ
  have hF_cont : ∀ j : ℤ, Continuous (F j) := fun j ↦ by
    by_cases hj : j = k₀
    · simp [F, hj, continuous_const]
    · simp only [F, hj, ↓reduceIte]
      have hstar : Continuous (fun τ : ℝ ↦ star (freePhase h τ k)) := by
        simp_rw [star_freePhase]
        exact (continuous_freePhase h k).comp continuous_neg
      exact (hstar.mul (hV.contDiff_fourier (k - j)).continuous).mul
        (continuous_firstApproxMode hV h k₀ j)
  let bound : ℤ → ℝ → ℝ := fun j _ ↦ (|t| / h) * c_v ^ 2 * (1 / (japaneseBracket (k - j)) ^ α)
  have hF_bound : ∀ j : ℤ, ∀ᵐ τ ∂volume, τ ∈ Ι 0 t → ‖F j τ‖ ≤ bound j τ := fun j ↦
    Eventually.of_forall fun τ hτ ↦ by
      have hτ_le : |τ| ≤ |t| := by
        have hmem : τ ∈ [[0, t]] := Set.uIoc_subset_uIcc hτ
        rw [abs_le]
        rcases le_total 0 t with ht | ht
        · rw [Set.uIcc_of_le ht] at hmem
          rw [abs_of_nonneg ht]
          exact ⟨by linarith [hmem.1], hmem.2⟩
        · rw [Set.uIcc_of_ge ht] at hmem
          rw [abs_of_nonpos ht]
          exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      by_cases hj : j = k₀
      · simp only [F, hj, ↓reduceIte, norm_zero, bound]
        exact mul_nonneg (mul_nonneg (div_nonneg (abs_nonneg t) hh0) (sq_nonneg c_v))
          (div_nonneg zero_le_one (japaneseBracket_pow_pos (k - k₀) α).le)
      · simp only [F, hj, ↓reduceIte, mul_assoc, norm_mul, norm_star, norm_freePhase hh, one_mul]
        have h1 := norm_spatialFourierCoeff_le hV (k - j) τ
        have h2 := norm_firstApproxMode_of_ne_le hV hh hj τ
        have hexp1 : Real.exp (-β * |(k - j : ℝ)|) ≤ 1 := by
          simpa only [Int.cast_sub] using Real.exp_le_one_iff.mpr
            (by nlinarith [hV.beta_nonneg, abs_nonneg (k - j : ℝ)])
        have hexp2 : Real.exp (-β * |(j - k₀ : ℝ)|) ≤ 1 := by
          simpa only [Int.cast_sub] using Real.exp_le_one_iff.mpr
            (by nlinarith [hV.beta_nonneg, abs_nonneg (j - k₀ : ℝ)])
        have h1' : ‖spatialFourierCoeff V (k - j) τ‖ ≤ c_v / (japaneseBracket (k - j)) ^ α :=
          h1.trans (div_le_div_of_nonneg_right
            (mul_le_of_le_one_right hcv (by simpa [Int.cast_sub] using hexp1))
            (japaneseBracket_pow_pos _ α).le)
        have h2' : ‖firstApproxMode V h k₀ j τ‖ ≤ (|t| / h) * c_v := by
          refine h2.trans ?_
          have hnn : 0 ≤ (|τ| / h) * c_v * Real.exp (-β * |(j - k₀ : ℝ)|) :=
            mul_nonneg (mul_nonneg (div_nonneg (abs_nonneg τ) hh0) hcv) (Real.exp_pos _).le
          refine (div_le_self hnn (one_le_japaneseBracket_pow (j - k₀) α)).trans ?_
          have hmul : (|τ| / h) * c_v ≤ (|t| / h) * c_v :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hτ_le hh0) hcv
          exact (mul_le_of_le_one_right
            (mul_nonneg (div_nonneg (abs_nonneg τ) hh0) hcv)
            (by simpa [Int.cast_sub] using hexp2)).trans hmul
        calc
          ‖spatialFourierCoeff V (k - j) τ‖ * ‖firstApproxMode V h k₀ j τ‖
            ≤ (c_v / (japaneseBracket (k - j)) ^ α) * ((|t| / h) * c_v) :=
              mul_le_mul h1' h2' (norm_nonneg _) (div_nonneg hcv (japaneseBracket_pow_pos _ α).le)
          _ = bound j τ := by simp only [bound]; ring
  have hsum_bound : ∀ᵐ τ ∂volume, τ ∈ Ι 0 t → Summable (fun j : ℤ ↦ bound j τ) :=
    Eventually.of_forall fun _ _ ↦
      ((Equiv.subLeft k).summable_iff.mpr (summable_inv_japaneseBracket_pow hα)).mul_left _
  have hbound_int : IntervalIntegrable (fun τ ↦ ∑' j : ℤ, bound j τ) volume 0 t := by
    let C : ℝ := ∑' j : ℤ, (|t| / h) * c_v ^ 2 * (1 / (japaneseBracket (k - j)) ^ α)
    have hconst : (fun τ : ℝ ↦ ∑' j : ℤ, bound j τ) = fun _ ↦ C := rfl
    rw [hconst]
    exact intervalIntegrable_const
  have hlim : ∀ᵐ τ ∂volume, τ ∈ Ι 0 t →
      HasSum (fun j : ℤ ↦ F j τ) (phiForcingIntegrand V h k₀ k τ) :=
    Eventually.of_forall fun τ _ ↦ by
      rw [phiForcingIntegrand_def]
      have hs := summable_phiForcingTerm hV hα hh k₀ k τ
      have hhas := hs.hasSum.mul_left (star (freePhase h τ k))
      refine hhas.congr_fun fun j ↦ ?_
      by_cases hj : j = k₀ <;> simp [F, hj, mul_assoc]
  have hhasSum := intervalIntegral.hasSum_integral_of_dominated_convergence (a := (0 : ℝ))
    (b := t) bound (fun j ↦ (hF_cont j).aestronglyMeasurable) hF_bound hsum_bound
    hbound_int hlim
  rw [phiForcing_def]
  exact hhasSum.tsum_eq.symm

/-! ### 2. Analytic, exponential, and integration-by-parts helpers -/

lemma norm_tsum_le_of_nonneg_bound {ι : Type*} {f : ι → ℂ} {g : ι → ℝ}
    (hg : Summable g) (hbound : ∀ i : ι, ‖f i‖ ≤ g i) :
    ‖∑' i : ι, f i‖ ≤ ∑' i : ι, g i := by
  have hfn : Summable (fun i : ι ↦ ‖f i‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hg
  exact (norm_tsum_le_tsum_norm hfn).trans (hfn.tsum_le_tsum hbound hg)

lemma exp_neg_sub_mul_le {β : ℝ} (hβ : 0 ≤ β) (a b c : ℤ) :
    Real.exp (-β * |((a - b : ℤ) : ℝ)|) * Real.exp (-β * |((b - c : ℤ) : ℝ)|) ≤
      Real.exp (-β * |((a - c : ℤ) : ℝ)|) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have htri : |((a - c : ℤ) : ℝ)| ≤ |((a - b : ℤ) : ℝ)| + |((b - c : ℤ) : ℝ)| := by
    push_cast
    simpa [sub_add_sub_cancel] using abs_add_le ((a : ℝ) - b) (b - c)
  nlinarith

lemma exp_sub_mul_exp_sub_eq (β a b : ℝ) :
    Real.exp (-β * a) * Real.exp (-β * b) = Real.exp (-β * a - β * b) := by
  rw [← Real.exp_add]
  congr 1
  ring

lemma abs_le_abs_of_mem_uIcc {t τ : ℝ} (hτ : τ ∈ [[0, t]]) : |τ| ≤ |t| := by
  rw [abs_le]
  rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le ht] at hτ
    rw [abs_of_nonneg ht]
    exact ⟨by linarith [hτ.1], hτ.2⟩
  · rw [Set.uIcc_of_ge ht] at hτ
    rw [abs_of_nonpos ht]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

lemma norm_sq_sub_sq_cast (a b : ℤ) :
    ‖(a : ℂ) ^ 2 - (b : ℂ) ^ 2‖ = |(a : ℝ) ^ 2 - (b : ℝ) ^ 2| := by
  have : (a : ℂ) ^ 2 - (b : ℂ) ^ 2 = (((a : ℝ) ^ 2 - (b : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs]

lemma sq_sub_sq_ne_zero_real {a b : ℤ} (hsq : b ^ 2 ≠ a ^ 2) :
    (a : ℝ) ^ 2 - (b : ℝ) ^ 2 ≠ 0 := by
  intro hzero
  have hz : a ^ 2 - b ^ 2 = 0 := by exact_mod_cast hzero
  exact hsq (sub_eq_zero.mp hz).symm

private lemma div_I_mul_ofReal_eq {h : ℝ} (hh : 0 < h) (r : ℝ) :
    (r : ℂ) / (Complex.I * (h : ℂ)) = ((-(r / h) : ℝ) : ℂ) * Complex.I := by
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero hh0)]
  push_cast
  calc
    (r : ℂ) = (-((r : ℂ) / (h : ℂ)) * Complex.I) * (Complex.I * (h : ℂ)) := by
      field_simp [hh0]
      rw [Complex.I_sq]
      ring

private lemma norm_exp_div_I_mul {h : ℝ} (hh : 0 < h) (r : ℝ) :
    ‖Complex.exp ((r : ℂ) / (Complex.I * (h : ℂ)))‖ = 1 := by
  rw [div_I_mul_ofReal_eq hh r]
  exact Complex.norm_exp_ofReal_mul_I (-(r / h))

lemma norm_exp_diff_div_I_mul {h : ℝ} (hh : 0 < h) (τ : ℝ) (a b : ℤ) :
    ‖Complex.exp (((τ : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))‖ = 1 := by
  have hcast : ((τ : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)) =
      ((τ * ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast]
  exact norm_exp_div_I_mul hh _

private lemma hasDerivAt_cexp_real_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * c)) (Complex.exp ((t : ℂ) * c) * c) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) * c) ((1 : ℂ) * c) t :=
    ((hasDerivAt_id t).ofReal_comp).mul_const c
  simpa using h1.cexp

lemma continuous_cexp_real_mul (c : ℂ) :
    Continuous (fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * c)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_cexp_real_mul c t).continuousAt

private lemma continuous_integral_zero_right {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, f τ) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).continuousAt

private lemma hasDerivAt_inv_diff_cexp {h : ℝ} (hh : 0 < h) {d : ℝ} (hd : d ≠ 0) (τ : ℝ) :
    HasDerivAt
      (fun σ : ℝ ↦
        ((Complex.I * (h : ℂ)) / (d : ℂ)) *
          Complex.exp (((σ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ))))
      (Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))) τ := by
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hih : Complex.I * (h : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hh0
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hfn : ∀ σ : ℝ, ((σ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)) =
      (σ : ℂ) * ((d : ℂ) / (Complex.I * (h : ℂ))) := fun σ ↦ mul_div_assoc _ _ _
  simp_rw [hfn]
  have hbase := (hasDerivAt_cexp_real_mul ((d : ℂ) / (Complex.I * (h : ℂ))) τ).const_mul
    ((Complex.I * (h : ℂ)) / (d : ℂ))
  convert hbase using 1
  field_simp [hih, hd0]

private lemma norm_integral_mul_cexp_ibp_le {h : ℝ} (hh : 0 < h) {d : ℝ} (hd : d ≠ 0)
    {u u' : ℝ → ℂ} {t M : ℝ}
    (hu : ∀ τ ∈ [[0, t]], HasDerivAt u (u' τ) τ)
    (hu'_cont : Continuous u')
    (hbound : ∀ τ ∈ [[0, t]], ‖u' τ‖ ≤ M) :
    ‖∫ τ in (0 : ℝ)..t, u τ * Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))‖ ≤
      (‖u t‖ + ‖u 0‖ + |t| * M) * (h / |d|) := by
  let v : ℝ → ℂ := fun τ ↦ ((Complex.I * (h : ℂ)) / (d : ℂ)) *
    Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))
  let v' : ℝ → ℂ := fun τ ↦ Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))
  have hv : ∀ τ ∈ [[0, t]], HasDerivAt v (v' τ) τ := fun τ _ ↦ hasDerivAt_inv_diff_cexp hh hd τ
  have hv'_cont : Continuous v' := by
    have heq : v' = fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * ((d : ℂ) / (Complex.I * (h : ℂ)))) := by
      ext τ; simp [v']; ring_nf
    rw [heq]
    exact continuous_cexp_real_mul _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable 0 t) (hv'_cont.intervalIntegrable 0 t)
  change ‖∫ τ in (0 : ℝ)..t, u τ * v' τ‖ ≤ _
  rw [hibp]
  have hv_norm : ∀ τ : ℝ, ‖v τ‖ = h / |d| := fun τ ↦ by
    simp only [v]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hh.le, Complex.norm_real, Real.norm_eq_abs, one_mul]
    have hexp : ‖Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))‖ = 1 := by
      have hcast : ((τ : ℂ) * (d : ℂ)) = ((τ * d : ℝ) : ℂ) := by push_cast; ring
      rw [hcast]
      exact norm_exp_div_I_mul hh (τ * d)
    rw [hexp, mul_one]
  have hint_norm : ‖∫ τ in (0 : ℝ)..t, u' τ * v τ‖ ≤ |t| * M * (h / |d|) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := M * (h / |d|)) fun τ hτ ↦ by
        rw [norm_mul (u' τ) (v τ), hv_norm τ]
        exact mul_le_mul_of_nonneg_right (hbound τ (Set.uIoc_subset_uIcc hτ)) (by positivity)
    simpa [sub_zero, mul_comm, mul_left_comm, mul_assoc] using hle
  calc
    ‖u t * v t - u 0 * v 0 - ∫ τ in (0 : ℝ)..t, u' τ * v τ‖
      ≤ ‖u t * v t - u 0 * v 0‖ + ‖∫ τ in (0 : ℝ)..t, u' τ * v τ‖ := norm_sub_le _ _
    _ ≤ (‖u t * v t‖ + ‖u 0 * v 0‖) + |t| * M * (h / |d|) :=
      add_le_add (norm_sub_le _ _) hint_norm
    _ = (‖u t‖ * (h / |d|) + ‖u 0‖ * (h / |d|)) + |t| * M * (h / |d|) := by
      rw [norm_mul (u t) (v t), norm_mul (u 0) (v 0), hv_norm t, hv_norm 0]
    _ = (‖u t‖ + ‖u 0‖ + |t| * M) * (h / |d|) := by ring

private lemma norm_integral_mul_prod_cexp_ibp_le {h : ℝ} (hh : 0 < h) {d : ℝ} (hd : d ≠ 0)
    {f₁ f₁' f₂ f₂' : ℝ → ℂ} (t : ℝ) {M₁ M₂ c₂ : ℝ} (hM₁ : 0 ≤ M₁)
    (hf₁ : ∀ τ ∈ [[0, t]], HasDerivAt f₁ (f₁' τ) τ)
    (hf₁_cont : Continuous f₁) (hf₁'_cont : Continuous f₁')
    (hf₂ : ∀ τ ∈ [[0, t]], HasDerivAt f₂ (f₂' τ) τ)
    (hf₂_cont : Continuous f₂) (hf₂'_cont : Continuous f₂')
    (h1 : ∀ τ : ℝ, ‖f₁ τ‖ ≤ M₁) (h1' : ∀ τ ∈ [[0, t]], ‖f₁' τ‖ ≤ M₁)
    (h2 : ∀ τ : ℝ, ‖f₂ τ‖ ≤ M₂) (h2' : ∀ τ ∈ [[0, t]], ‖f₂' τ‖ ≤ c₂ * M₂) :
    ‖∫ τ in (0 : ℝ)..t,
        (f₁ τ * f₂ τ) * Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))‖ ≤
      (2 + (1 + c₂) * |t|) * (M₁ * M₂) * (h / |d|) := by
  let u : ℝ → ℂ := fun τ ↦ f₁ τ * f₂ τ
  let u' : ℝ → ℂ := fun τ ↦ f₁' τ * f₂ τ + f₁ τ * f₂' τ
  have hu : ∀ τ ∈ [[0, t]], HasDerivAt u (u' τ) τ := fun τ hτ ↦ (hf₁ τ hτ).mul (hf₂ τ hτ)
  have hu'_cont : Continuous u' := (hf₁'_cont.mul hf₂_cont).add (hf₁_cont.mul hf₂'_cont)
  have hu_le : ∀ τ : ℝ, ‖u τ‖ ≤ M₁ * M₂ := fun τ ↦ by
    simpa [u, norm_mul] using mul_le_mul (h1 τ) (h2 τ) (norm_nonneg _) hM₁
  have hu'_le : ∀ τ ∈ [[0, t]], ‖u' τ‖ ≤ (1 + c₂) * (M₁ * M₂) := fun τ hτ ↦ by
    have ha := mul_le_mul (h1' τ hτ) (h2 τ) (norm_nonneg _) hM₁
    have hb := mul_le_mul (h1 τ) (h2' τ hτ) (norm_nonneg _) hM₁
    exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul]; linarith)
  refine (norm_integral_mul_cexp_ibp_le hh hd hu hu'_cont hu'_le).trans ?_
  have hbound : ‖u t‖ + ‖u 0‖ + |t| * ((1 + c₂) * (M₁ * M₂)) ≤
      (2 + (1 + c₂) * |t|) * (M₁ * M₂) := by linarith [hu_le t, hu_le 0]
  exact mul_le_mul_of_nonneg_right hbound (by positivity)

private lemma norm_integral_mul_primitive_cexp_ibp_le {h : ℝ} (hh : 0 < h) {d : ℝ} (hd : d ≠ 0)
    {f f' g : ℝ → ℂ} (t : ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf : ∀ τ ∈ [[0, t]], HasDerivAt f (f' τ) τ)
    (hf_cont : Continuous f) (hf'_cont : Continuous f') (hg_cont : Continuous g)
    (h1 : ∀ τ : ℝ, ‖f τ‖ ≤ M₁) (h1' : ∀ τ ∈ [[0, t]], ‖f' τ‖ ≤ M₁)
    (hg : ∀ σ : ℝ, ‖g σ‖ ≤ M₂) :
    ‖∫ τ in (0 : ℝ)..t,
        (f τ * ∫ σ in (0 : ℝ)..τ, g σ) *
          Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))‖ ≤
      (2 * |t| + t ^ 2) * (M₁ * M₂) * (h / |d|) := by
  let I : ℝ → ℂ := fun τ ↦ ∫ σ in (0 : ℝ)..τ, g σ
  let u : ℝ → ℂ := fun τ ↦ f τ * I τ
  let u' : ℝ → ℂ := fun τ ↦ f' τ * I τ + f τ * g τ
  have hI_deriv : ∀ τ : ℝ, HasDerivAt I (g τ) τ := fun τ ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 τ)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hu : ∀ τ ∈ [[0, t]], HasDerivAt u (u' τ) τ := fun τ hτ ↦ (hf τ hτ).mul (hI_deriv τ)
  have hu'_cont : Continuous u' :=
    (hf'_cont.mul (continuous_integral_zero_right hg_cont)).add (hf_cont.mul hg_cont)
  have hI_le : ∀ τ : ℝ, ‖I τ‖ ≤ |τ| * M₂ := fun τ ↦ by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
      (f := g) (C := M₂) fun σ _ ↦ hg σ
    simpa [I, sub_zero, mul_comm] using this
  have hu0 : ‖u 0‖ = 0 := by simp [u, I]
  have hut : ‖u t‖ ≤ |t| * (M₁ * M₂) := by
    simpa [u, norm_mul, mul_assoc, mul_left_comm] using
      mul_le_mul (h1 t) (hI_le t) (norm_nonneg _) hM₁
  have hu'_le : ∀ τ ∈ [[0, t]], ‖u' τ‖ ≤ (|t| + 1) * (M₁ * M₂) := fun τ hτ ↦ by
    have hIτ : ‖I τ‖ ≤ |t| * M₂ :=
      (hI_le τ).trans (mul_le_mul_of_nonneg_right (abs_le_abs_of_mem_uIcc hτ) hM₂)
    have ha := mul_le_mul (h1' τ hτ) hIτ (norm_nonneg _) hM₁
    have hb := mul_le_mul (h1 τ) (hg τ) (norm_nonneg _) hM₁
    exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul]; linarith)
  refine (norm_integral_mul_cexp_ibp_le hh hd hu hu'_cont hu'_le).trans ?_
  have hsqt : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
  have hbound : ‖u t‖ + ‖u 0‖ + |t| * ((|t| + 1) * (M₁ * M₂)) ≤
      (2 * |t| + t ^ 2) * (M₁ * M₂) := by
    rw [hu0, add_zero]
    nlinarith [abs_nonneg t, hsqt, mul_nonneg hM₁ hM₂]
  exact mul_le_mul_of_nonneg_right hbound (by positivity)

lemma norm_fourier_mul_primitive_cexp_ibp_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ}
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hγ : 1 ≤ γ)
    {h : ℝ} (hh : 0 < h) {d : ℝ} (hd : d ≠ 0) (m : ℤ) {g : ℝ → ℂ} (t : ℝ) {M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hg_cont : Continuous g) (hg : ∀ σ : ℝ, ‖g σ‖ ≤ M₂) :
    ‖∫ τ in (0 : ℝ)..t,
        (spatialFourierCoeff V m τ * ∫ σ in (0 : ℝ)..τ, g σ) *
          Complex.exp (((τ : ℂ) * (d : ℂ)) / (Complex.I * (h : ℂ)))‖ ≤
      (2 * |t| + t ^ 2) *
        ((c_v * Real.exp (-β * |((m : ℤ) : ℝ)|) / (japaneseBracket m) ^ α) * M₂) *
        (h / |d|) := by
  have hcv := hV.cv_nonneg
  have hM₁ : 0 ≤ c_v * Real.exp (-β * |((m : ℤ) : ℝ)|) / (japaneseBracket m) ^ α :=
    div_nonneg (mul_nonneg hcv (Real.exp_pos _).le) (japaneseBracket_pow_pos m α).le
  have hdiff : Differentiable ℝ (spatialFourierCoeff V m) :=
    (hV.contDiff_fourier m).differentiable (Nat.cast_ne_zero.mpr (by omega))
  exact norm_integral_mul_primitive_cexp_ibp_le hh hd t hM₁ hM₂
    (fun τ _ ↦ (hdiff τ).hasDerivAt) (hV.contDiff_fourier m).continuous
    ((hV.contDiff_fourier m).continuous_deriv (by exact_mod_cast hγ)) hg_cont
    (fun τ ↦ norm_spatialFourierCoeff_le hV m τ)
    (fun τ _ ↦ norm_deriv_spatialFourierCoeff_le hV hγ m τ) hg

lemma norm_integral_le_half_sq_mul {f : ℝ → ℂ} {t M : ℝ}
    (_hf_cont : Continuous f) (hbound : ∀ τ ∈ [[0, t]], ‖f τ‖ ≤ |τ| * M) :
    ‖∫ τ in (0 : ℝ)..t, f τ‖ ≤ (1 / 2 : ℝ) * t ^ 2 * M := by
  have h_id_int :
      ∀ a b : ℝ, (∫ τ in a..b, τ) = (1 / 2 : ℝ) * b ^ 2 - (1 / 2 : ℝ) * a ^ 2 := fun a b ↦ by
    have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y * y)) x x := fun x ↦ by
      convert (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul (1 / 2 : ℝ)) using 1
      ring
    simpa [sq] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (continuous_id.intervalIntegrable a b (μ := volume))
  rcases le_total 0 t with ht | ht
  · have hle := intervalIntegral.norm_integral_le_of_norm_le ht
      (Eventually.of_forall fun τ hτ ↦ by
        have hmem : τ ∈ [[0, t]] := by rw [Set.uIcc_of_le ht]; exact Set.Ioc_subset_Icc_self hτ
        simpa [abs_of_nonneg hτ.1.le] using hbound τ hmem)
      (Continuous.intervalIntegrable (continuous_id.mul continuous_const) 0 t (μ := volume))
    refine hle.trans_eq ?_
    simp only [Pi.mul_apply, id_eq]
    rw [intervalIntegral.integral_mul_const, h_id_int]; ring
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hle := intervalIntegral.norm_integral_le_of_norm_le ht
      (Eventually.of_forall fun τ hτ ↦ by
        have hmem : τ ∈ [[0, t]] := by rw [Set.uIcc_of_ge ht]; exact Set.Ioc_subset_Icc_self hτ
        simpa [abs_of_nonpos hτ.2] using hbound τ hmem)
      (Continuous.intervalIntegrable (continuous_id.mul continuous_const).neg t 0 (μ := volume))
    refine hle.trans_eq ?_
    simp only [Pi.neg_apply, Pi.mul_apply, id_eq]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, h_id_int]; ring

/-! ### 3. Small-divisor and Japanese-bracket pairing bounds -/

private lemma jb_half_le_abs_of_ne_zero {m : ℤ} (hm : m ≠ 0) :
    (1 / 2 : ℝ) * japaneseBracket m ≤ |(m : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  rw [japaneseBracket_def]
  linarith

private lemma abs_sq_sub_sq_ge_quarter_jb {k₀ k : ℤ} (hsq : k ^ 2 ≠ k₀ ^ 2) :
    (1 / 4 : ℝ) * japaneseBracket (k - k₀) * japaneseBracket (k + k₀) ≤
      |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| := by
  have h1 : k - k₀ ≠ 0 := fun h ↦ hsq (by rw [sub_eq_zero.mp h])
  have h2 : k + k₀ ≠ 0 := fun h ↦ hsq (by
    have hk : k = -k₀ := eq_neg_of_add_eq_zero_left h
    rw [hk, neg_sq])
  have hm1 := jb_half_le_abs_of_ne_zero h1
  have hm2 := jb_half_le_abs_of_ne_zero h2
  have heq : |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| = |((k - k₀ : ℤ) : ℝ)| * |((k + k₀ : ℤ) : ℝ)| := by
    rw [← abs_neg ((k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2), neg_sub,
      show (k : ℝ) ^ 2 - (k₀ : ℝ) ^ 2 = ((k : ℝ) - (k₀ : ℝ)) * ((k : ℝ) + (k₀ : ℝ)) by ring,
      abs_mul, Int.cast_sub, Int.cast_add]
  rw [heq]
  have hmul := mul_le_mul hm1 hm2
    (mul_nonneg (by norm_num) (japaneseBracket_pos (k + k₀)).le) (abs_nonneg _)
  linarith

private lemma inv_abs_sq_sub_sq_jb_pair_le {a k₀ k : ℤ} {α : ℕ} (hα : 1 ≤ α)
    (hsq : k ^ 2 ≠ k₀ ^ 2)
    (hpeetre : japaneseBracket (k - k₀) ≤ japaneseBracket a * japaneseBracket (k + k₀))
    (hpair : (japaneseBracket k₀) ^ 2 ≤
      4 * (japaneseBracket (k - k₀) * japaneseBracket a * (japaneseBracket (k + k₀)) ^ 2)) :
    1 / (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * (japaneseBracket a) ^ α *
        (japaneseBracket (k + k₀)) ^ α) ≤
      16 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
  have ha_pos := japaneseBracket_pos a
  have hb_pos := japaneseBracket_pos (k + k₀)
  have hkm_pos := japaneseBracket_pos (k - k₀)
  have hk₀_pos := japaneseBracket_pos k₀
  have h1 := abs_sq_sub_sq_ge_quarter_jb hsq
  have hsplit : (japaneseBracket (k - k₀)) ^ (α - 1) *
      (japaneseBracket a * japaneseBracket (k + k₀)) ≤
      (japaneseBracket a) ^ α * (japaneseBracket (k + k₀)) ^ α := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hα
    simp only [Nat.add_sub_cancel]
    have hpow := pow_le_pow_left₀ hkm_pos.le hpeetre m
    rw [mul_pow] at hpow
    calc
      (japaneseBracket (k - k₀)) ^ m * (japaneseBracket a * japaneseBracket (k + k₀))
        ≤ ((japaneseBracket a) ^ m * (japaneseBracket (k + k₀)) ^ m) *
            (japaneseBracket a * japaneseBracket (k + k₀)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (japaneseBracket a) ^ (m + 1) * (japaneseBracket (k + k₀)) ^ (m + 1) := by
          rw [pow_succ, pow_succ]; ring
  have hprod_ge :
      (1 / 16 : ℝ) * (japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1) ≤
        |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * (japaneseBracket a) ^ α *
          (japaneseBracket (k + k₀)) ^ α := by
    have hstep1 :
        (1 / 4 : ℝ) * japaneseBracket (k - k₀) * japaneseBracket (k + k₀) *
            ((japaneseBracket (k - k₀)) ^ (α - 1) *
              (japaneseBracket a * japaneseBracket (k + k₀))) ≤
          |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| *
            ((japaneseBracket a) ^ α * (japaneseBracket (k + k₀)) ^ α) :=
      mul_le_mul h1 hsplit (by positivity) (abs_nonneg _)
    have hstep2 :
        (1 / 16 : ℝ) * (japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1) ≤
          (1 / 4 : ℝ) * japaneseBracket (k - k₀) * japaneseBracket (k + k₀) *
            ((japaneseBracket (k - k₀)) ^ (α - 1) *
              (japaneseBracket a * japaneseBracket (k + k₀))) := by
      have hmul := mul_le_mul_of_nonneg_right hpair
        (mul_nonneg (japaneseBracket_pow_pos (k - k₀) (α - 1)).le (by norm_num : (0 : ℝ) ≤ 1 / 16))
      linarith
    exact hstep2.trans (hstep1.trans_eq (by ring))
  have hk₀_sq_pos : 0 < (japaneseBracket k₀) ^ 2 := japaneseBracket_pow_pos k₀ 2
  have hkm_pow_pos : 0 < (japaneseBracket (k - k₀)) ^ (α - 1) :=
    japaneseBracket_pow_pos (k - k₀) (α - 1)
  have hden_lhs : 0 < |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * (japaneseBracket a) ^ α *
      (japaneseBracket (k + k₀)) ^ α :=
    lt_of_lt_of_le (by positivity) hprod_ge
  have hden_rhs : 0 < (japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1) :=
    mul_pos hk₀_sq_pos hkm_pow_pos
  rw [div_le_div_iff₀ hden_lhs hden_rhs]
  linarith

private lemma jb_le_jb_sub_of_abs_add_lt {k₀ k : ℤ}
    (hhalf : |(k + k₀ : ℝ)| < |(k₀ : ℝ)| / 2) :
    japaneseBracket k₀ ≤ japaneseBracket (k - k₀) := by
  have htri : 2 * |(k₀ : ℝ)| ≤ |(k + k₀ : ℝ)| + |(k - k₀ : ℝ)| := by
    have : (2 : ℝ) * (k₀ : ℝ) = ((k : ℝ) + (k₀ : ℝ)) - ((k : ℝ) - (k₀ : ℝ)) := by ring
    calc
      2 * |(k₀ : ℝ)| = |2 * (k₀ : ℝ)| := by rw [abs_mul, abs_two]
      _ = |((k : ℝ) + (k₀ : ℝ)) - ((k : ℝ) - (k₀ : ℝ))| := by rw [this]
      _ ≤ |(k : ℝ) + (k₀ : ℝ)| + |(k : ℝ) - (k₀ : ℝ)| := abs_sub _ _
  simp only [japaneseBracket_def, Int.cast_sub]
  linarith [abs_nonneg (k₀ : ℝ)]

private lemma jb_sq_le_four_mul_pair {k₀ k a : ℤ}
    (ha_ge : |(k + k₀ : ℝ)| < |(k₀ : ℝ)| / 2 → japaneseBracket k₀ ≤ japaneseBracket a) :
    (japaneseBracket k₀) ^ 2 ≤
      4 * (japaneseBracket (k - k₀) * japaneseBracket a * (japaneseBracket (k + k₀)) ^ 2) := by
  by_cases hhalf : |(k₀ : ℝ)| / 2 ≤ |(k + k₀ : ℝ)|
  · have hjb : japaneseBracket k₀ ≤ 2 * japaneseBracket (k + k₀) := by
      simp only [japaneseBracket_def, Int.cast_add] at hhalf ⊢
      linarith
    have hjb2 := pow_le_pow_left₀ (japaneseBracket_pos k₀).le hjb 2
    rw [mul_pow] at hjb2
    have h1 : 1 ≤ japaneseBracket (k - k₀) * japaneseBracket a := by
      nlinarith [one_le_japaneseBracket (k - k₀), one_le_japaneseBracket a]
    calc
      (japaneseBracket k₀) ^ 2 ≤ 4 * (japaneseBracket (k + k₀)) ^ 2 := by linarith
      _ ≤ 4 * (japaneseBracket (k - k₀) * japaneseBracket a * (japaneseBracket (k + k₀)) ^ 2) := by
          nlinarith [sq_nonneg (japaneseBracket (k + k₀))]
  · push Not at hhalf
    have hsq_le := mul_le_mul (jb_le_jb_sub_of_abs_add_lt hhalf) (ha_ge hhalf)
      (japaneseBracket_pos k₀).le (japaneseBracket_pos (k - k₀)).le
    have hjb_b2 : 1 ≤ (japaneseBracket (k + k₀)) ^ 2 := by
      nlinarith [one_le_japaneseBracket (k + k₀)]
    have hmul_pos : 0 ≤ japaneseBracket (k - k₀) * japaneseBracket a :=
      mul_nonneg (japaneseBracket_pos (k - k₀)).le (japaneseBracket_pos a).le
    calc
      (japaneseBracket k₀) ^ 2 = japaneseBracket k₀ * japaneseBracket k₀ := sq _
      _ ≤ japaneseBracket (k - k₀) * japaneseBracket a := hsq_le
      _ ≤ (japaneseBracket (k - k₀) * japaneseBracket a) * (japaneseBracket (k + k₀)) ^ 2 :=
          le_mul_of_one_le_right hmul_pos hjb_b2
      _ ≤ 4 * (japaneseBracket (k - k₀) * japaneseBracket a * (japaneseBracket (k + k₀)) ^ 2) := by
          linarith [mul_nonneg hmul_pos (sq_nonneg (japaneseBracket (k + k₀)))]

lemma inv_abs_sq_sub_sq_mul_two_left_le {k₀ k : ℤ} {α : ℕ} (hα : 1 ≤ α)
    (hsq : k ^ 2 ≠ k₀ ^ 2) :
    1 / (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * (japaneseBracket (2 * k)) ^ α *
        (japaneseBracket (k + k₀)) ^ α) ≤
      16 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
  refine inv_abs_sq_sub_sq_jb_pair_le hα hsq
    (by rw [show k - k₀ = 2 * k - (k + k₀) by ring]; exact japaneseBracket_sub_le_mul _ _)
    (jb_sq_le_four_mul_pair fun hhalf ↦ ?_)
  have hk_abs : |(k₀ : ℝ)| / 2 ≤ |(k : ℝ)| := by
    have htri : |(k₀ : ℝ)| ≤ |(k : ℝ) + (k₀ : ℝ)| + |(k : ℝ)| := by
      calc |(k₀ : ℝ)| = |((k : ℝ) + (k₀ : ℝ)) - (k : ℝ)| := by ring_nf
      _ ≤ |(k : ℝ) + (k₀ : ℝ)| + |(k : ℝ)| := abs_sub _ _
    linarith
  simp only [japaneseBracket_def, Int.cast_mul, Int.cast_ofNat, abs_mul, abs_two]
  linarith

lemma inv_abs_sq_sub_sq_mul_two_right_le {k₀ k : ℤ} {α : ℕ} (hα : 1 ≤ α)
    (hsq : k ^ 2 ≠ k₀ ^ 2) :
    1 / (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * (japaneseBracket (k + k₀)) ^ α *
        (japaneseBracket (2 * k₀)) ^ α) ≤
      16 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
  rw [mul_assoc, mul_comm ((japaneseBracket (k + k₀)) ^ α) ((japaneseBracket (2 * k₀)) ^ α),
    ← mul_assoc]
  refine inv_abs_sq_sub_sq_jb_pair_le hα hsq
    (by rw [show k - k₀ = (k + k₀) - 2 * k₀ by ring, mul_comm (japaneseBracket (2 * k₀))]
        exact japaneseBracket_sub_le_mul _ _)
    (jb_sq_le_four_mul_pair fun _ ↦ ?_)
  simp only [japaneseBracket_def, Int.cast_mul, Int.cast_ofNat, abs_mul, abs_two]
  linarith [abs_nonneg (k₀ : ℝ)]

lemma inv_jb_sq_sub_sq_cancel_le {k₀ : ℤ} {α : ℕ} (hα : 2 ≤ α)
    {l : ℕ} (hl_pos : 1 ≤ l) (hl_ne : (l : ℤ) ≠ 2 * |k₀|) :
    2 / ((japaneseBracket l) ^ (2 * α) * |(4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2|) ≤
      3 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket l) ^ 2) := by
  have hden_ne : (4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2 ≠ 0 := by
    intro hz
    have hzi : (2 * k₀) ^ 2 - (l : ℤ) ^ 2 = 0 := by
      have : ((2 * k₀ : ℤ) : ℝ) ^ 2 - (l : ℝ) ^ 2 = 0 := by push_cast; linarith
      exact_mod_cast this
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hzi) with heq | heq <;>
      rcases le_total 0 k₀ with hk | hk <;>
      simp_all [abs_of_nonneg, abs_of_nonpos] <;>
      omega
  have h1_abs : (1 : ℝ) ≤ |(4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2| := by
    have hzi : (4 : ℤ) * k₀ ^ 2 - (l : ℤ) ^ 2 ≠ 0 := by
      intro hzero
      apply hden_ne
      exact_mod_cast hzero
    exact_mod_cast Int.one_le_abs hzi
  have hl_jb : 1 ≤ japaneseBracket l := one_le_japaneseBracket l
  have hl_pow_mono : (japaneseBracket l) ^ 2 ≤ (japaneseBracket l) ^ (2 * α) :=
    pow_le_pow_right₀ hl_jb (by omega)
  have hl2_pos : 0 < (japaneseBracket l) ^ 2 := japaneseBracket_pow_pos (l : ℤ) 2
  have hl2a_pos : 0 < (japaneseBracket l) ^ (2 * α) := japaneseBracket_pow_pos (l : ℤ) (2 * α)
  have hk02_pos : 0 < (japaneseBracket k₀) ^ 2 := japaneseBracket_pow_pos k₀ 2
  have hden1_pos : 0 < (japaneseBracket l) ^ (2 * α) * |(4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2| :=
    mul_pos hl2a_pos (lt_of_lt_of_le zero_lt_one h1_abs)
  have hden2_pos : 0 < (japaneseBracket k₀) ^ 2 * (japaneseBracket l) ^ 2 :=
    mul_pos hk02_pos hl2_pos
  by_cases hle : (l : ℤ) ≤ |k₀|
  · have hk₀ : k₀ ≠ 0 := by intro hk0; subst hk0; simp at hle; omega
    have hk₀_abs : (1 : ℝ) ≤ |(k₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hk₀
    have hjb_k₀ : (japaneseBracket k₀) ^ 2 ≤ 4 * (k₀ : ℝ) ^ 2 := by
      have h1 : japaneseBracket k₀ ≤ 2 * |(k₀ : ℝ)| := by rw [japaneseBracket_def]; linarith
      have hpow := pow_le_pow_left₀ (japaneseBracket_pos k₀).le h1 2
      simpa [mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hpow
    have hler : (l : ℝ) ≤ |(k₀ : ℝ)| := by exact_mod_cast hle
    have hl_sq : (l : ℝ) ^ 2 ≤ (k₀ : ℝ) ^ 2 := by
      rw [← sq_abs (k₀ : ℝ)]
      nlinarith [abs_nonneg (k₀ : ℝ), Nat.cast_nonneg (α := ℝ) l]
    have hpos : 0 ≤ (4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (k₀ : ℝ)]
    have h4_ge :
        (3 : ℝ) / 4 * (japaneseBracket k₀) ^ 2 ≤ |(4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2| := by
      rw [abs_of_nonneg hpos]
      linarith
    have hmul := mul_le_mul hl_pow_mono h4_ge (by positivity) (by positivity)
    have hmul_eq : (japaneseBracket l) ^ 2 * ((3 : ℝ) / 4 * (japaneseBracket k₀) ^ 2) =
        (3 / 4 : ℝ) * ((japaneseBracket k₀) ^ 2 * (japaneseBracket l) ^ 2) := by ring
    rw [hmul_eq] at hmul
    rw [div_le_div_iff₀ hden1_pos hden2_pos]
    nlinarith [hden2_pos.le]
  · push Not at hle
    have hlt_r : |(k₀ : ℝ)| < (l : ℝ) := by exact_mod_cast hle
    have hjb_lt : japaneseBracket k₀ ≤ japaneseBracket l := by
      rw [japaneseBracket_def, japaneseBracket_natCast]
      linarith
    have hjb_sq : (japaneseBracket k₀) ^ 2 ≤ (japaneseBracket l) ^ 2 :=
      pow_le_pow_left₀ (japaneseBracket_pos k₀).le hjb_lt 2
    have hl4 : (japaneseBracket l) ^ 4 ≤ (japaneseBracket l) ^ (2 * α) :=
      pow_le_pow_right₀ hl_jb (by omega)
    have hprod_ge : (japaneseBracket k₀) ^ 2 * (japaneseBracket l) ^ 2 ≤
        (japaneseBracket l) ^ (2 * α) * |(4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2| := by
      calc
        (japaneseBracket k₀) ^ 2 * (japaneseBracket l) ^ 2
          ≤ (japaneseBracket l) ^ 2 * (japaneseBracket l) ^ 2 :=
            mul_le_mul_of_nonneg_right hjb_sq hl2_pos.le
        _ = (japaneseBracket l) ^ 4 := by ring
        _ ≤ (japaneseBracket l) ^ (2 * α) := hl4
        _ = (japaneseBracket l) ^ (2 * α) * 1 := (mul_one _).symm
        _ ≤ (japaneseBracket l) ^ (2 * α) * |(4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2| :=
            mul_le_mul_of_nonneg_left h1_abs hl2a_pos.le
    rw [div_le_div_iff₀ hden1_pos hden2_pos]
    linarith

lemma inv_sq_sub_sq_jb_sq_le {k₀ j : ℤ} {α : ℕ} (hα : 2 ≤ α) (hsq : j ^ 2 ≠ k₀ ^ 2) :
    1 / (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| ^ 2 * (japaneseBracket (j - k₀)) ^ (2 * α)) ≤
      9 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ 2) := by
  have h1 := inv_abs_sq_sub_sq_le_of_sq_ne (k := k₀) (l := j) (Ne.symm hsq)
  have h1_sq : 1 / |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| ^ 2 ≤
      9 / (japaneseBracket k₀ + japaneseBracket j) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) h1 2
    simpa [div_pow, one_pow, show (3 : ℝ) ^ 2 = 9 by norm_num] using hpow
  have hsum_pos : 0 < japaneseBracket k₀ + japaneseBracket j :=
    add_pos (japaneseBracket_pos k₀) (japaneseBracket_pos j)
  have hk₀_le : (japaneseBracket k₀) ^ 2 ≤ (japaneseBracket k₀ + japaneseBracket j) ^ 2 :=
    pow_le_pow_left₀ (japaneseBracket_pos k₀).le
      (by linarith [japaneseBracket_pos j]) 2
  have hpow_le : (japaneseBracket (j - k₀)) ^ 2 ≤ (japaneseBracket (j - k₀)) ^ (2 * α) :=
    pow_le_pow_right₀ (one_le_japaneseBracket _) (by omega)
  have hden_le : (japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ 2 ≤
      (japaneseBracket k₀ + japaneseBracket j) ^ 2 * (japaneseBracket (j - k₀)) ^ (2 * α) :=
    mul_le_mul hk₀_le hpow_le (japaneseBracket_pow_pos _ 2).le (sq_nonneg _)
  have h2 : 9 / (japaneseBracket k₀ + japaneseBracket j) ^ 2 *
      (1 / (japaneseBracket (j - k₀)) ^ (2 * α)) ≤
      9 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ 2) := by
    rw [div_mul_div_comm, mul_one,
      div_le_div_iff₀ (mul_pos (sq_pos_of_pos hsum_pos) (japaneseBracket_pow_pos _ (2 * α)))
        (mul_pos (japaneseBracket_pow_pos k₀ 2) (japaneseBracket_pow_pos _ 2))]
    nlinarith
  calc
    1 / (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| ^ 2 * (japaneseBracket (j - k₀)) ^ (2 * α))
      = (1 / |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| ^ 2) * (1 / (japaneseBracket (j - k₀)) ^ (2 * α)) := by
          ring
    _ ≤ (9 / (japaneseBracket k₀ + japaneseBracket j) ^ 2) *
          (1 / (japaneseBracket (j - k₀)) ^ (2 * α)) :=
        mul_le_mul_of_nonneg_right h1_sq
          (one_div_nonneg.mpr (japaneseBracket_pow_pos _ (2 * α)).le)
    _ ≤ 9 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ 2) := h2

/-! ### 4. Shared termwise IBP bounds -/

lemma norm_phi_b1_term_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hγ : 1 ≤ γ) {h : ℝ} (hh : 0 < h)
    {k₀ k j : ℤ} (hk : k ^ 2 ≠ k₀ ^ 2) (_hj : j ^ 2 ≠ k₀ ^ 2) (t : ℝ) :
    ‖∫ τ in (0 : ℝ)..t,
        star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ *
          (spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))‖ ≤
      (2 + 2 * |t|) * h * c_v ^ 2 *
        Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
        (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| *
          (japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α) := by
  have hcv := hV.cv_nonneg
  let M₁ : ℝ := c_v * Real.exp (-β * |(k - j : ℝ)|) / (japaneseBracket (k - j)) ^ α
  let M₂ : ℝ := c_v * Real.exp (-β * |(j - k₀ : ℝ)|) / (japaneseBracket (j - k₀)) ^ α
  let D : ℝ := |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|
  have hM₁ : 0 ≤ M₁ := div_nonneg (mul_nonneg hcv (Real.exp_pos _).le)
    (japaneseBracket_pow_pos (k - j) α).le
  have hD : 0 ≤ D := abs_nonneg _
  have hdiff1 : Differentiable ℝ (spatialFourierCoeff V (k - j)) :=
    (hV.contDiff_fourier (k - j)).differentiable (Nat.cast_ne_zero.mpr (by omega))
  have hdiff2 : Differentiable ℝ (spatialFourierCoeff V (j - k₀)) :=
    (hV.contDiff_fourier (j - k₀)).differentiable (Nat.cast_ne_zero.mpr (by omega))
  have hibp := norm_integral_mul_prod_cexp_ibp_le (d := (k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2) hh
    (sq_sub_sq_ne_zero_real hk) t hM₁ (M₂ := M₂ / D) (c₂ := 1)
    (fun τ _ ↦ (hdiff1 τ).hasDerivAt) (hV.contDiff_fourier (k - j)).continuous
    ((hV.contDiff_fourier (k - j)).continuous_deriv (by exact_mod_cast hγ))
    (fun τ _ ↦ (hdiff2 τ).hasDerivAt.div_const _)
    ((hV.contDiff_fourier (j - k₀)).continuous.div_const _)
    (((hV.contDiff_fourier (j - k₀)).continuous_deriv (by exact_mod_cast hγ)).div_const _)
    (fun τ ↦ by simpa only [M₁, Int.cast_sub] using norm_spatialFourierCoeff_le hV (k - j) τ)
    (fun τ _ ↦ by
      simpa only [M₁, Int.cast_sub] using norm_deriv_spatialFourierCoeff_le hV hγ (k - j) τ)
    (fun τ ↦ by
      rw [norm_div, norm_sq_sub_sq_cast]
      exact div_le_div_of_nonneg_right
        (by simpa only [M₂, Int.cast_sub] using norm_spatialFourierCoeff_le hV (j - k₀) τ) hD)
    (fun τ _ ↦ by
      rw [one_mul, norm_div, norm_sq_sub_sq_cast]
      exact div_le_div_of_nonneg_right
        (by simpa only [M₂, Int.cast_sub] using norm_deriv_spatialFourierCoeff_le hV hγ (j - k₀) τ)
        hD)
  have hint_eq :
      (∫ τ in (0 : ℝ)..t, star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ *
        (spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))) =
      ∫ τ in (0 : ℝ)..t,
        (spatialFourierCoeff V (k - j) τ *
          (spatialFourierCoeff V (j - k₀) τ / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))) *
          Complex.exp (((τ : ℂ) * (((k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2 : ℝ) : ℂ)) /
            (Complex.I * (h : ℂ))) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    push_cast
    rw [← star_freePhase_mul_freePhase h τ k k₀]
    ring
  rw [hint_eq]
  refine hibp.trans_eq ?_
  simp only [M₁, M₂, D]
  rw [show (1 + (1 : ℝ)) * |t| = 2 * |t| by ring,
    ← exp_sub_mul_exp_sub_eq β |(k - j : ℝ)| |(j - k₀ : ℝ)|]
  ring

lemma norm_phi_b2_term_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hγ : 1 ≤ γ) {h : ℝ} (hh : 0 < h)
    {k₀ k j : ℤ} (hjk : j ^ 2 ≠ k ^ 2) (_hj : j ^ 2 ≠ k₀ ^ 2) (t : ℝ) :
    ‖∫ τ in (0 : ℝ)..t,
        star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ *
          (spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))‖ ≤
      (2 + |t|) * h * c_v ^ 2 *
        Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
        (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| * |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| *
          (japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α) := by
  have hcv := hV.cv_nonneg
  let M₁ : ℝ := c_v * Real.exp (-β * |(k - j : ℝ)|) / (japaneseBracket (k - j)) ^ α
  let M₂ : ℝ := c_v * Real.exp (-β * |(j - k₀ : ℝ)|) / (japaneseBracket (j - k₀)) ^ α
  let D : ℝ := |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|
  have hM₁ : 0 ≤ M₁ := div_nonneg (mul_nonneg hcv (Real.exp_pos _).le)
    (japaneseBracket_pow_pos (k - j) α).le
  have hD : 0 ≤ D := abs_nonneg _
  have hdiff1 : Differentiable ℝ (spatialFourierCoeff V (k - j)) :=
    (hV.contDiff_fourier (k - j)).differentiable (Nat.cast_ne_zero.mpr (by omega))
  have h20 : ‖spatialFourierCoeff V (j - k₀) 0 / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2)‖ ≤ M₂ / D := by
    rw [norm_div, norm_sq_sub_sq_cast]
    exact div_le_div_of_nonneg_right
      (by simpa only [M₂, Int.cast_sub] using norm_spatialFourierCoeff_le hV (j - k₀) 0) hD
  have hibp := norm_integral_mul_prod_cexp_ibp_le (d := (j : ℝ) ^ 2 - (k : ℝ) ^ 2) hh
    (sq_sub_sq_ne_zero_real (Ne.symm hjk)) t hM₁ (M₂ := M₂ / D) (c₂ := 0)
    (fun τ _ ↦ (hdiff1 τ).hasDerivAt) (hV.contDiff_fourier (k - j)).continuous
    ((hV.contDiff_fourier (k - j)).continuous_deriv (by exact_mod_cast hγ))
    (fun τ _ ↦ hasDerivAt_const τ _) continuous_const continuous_const
    (fun τ ↦ by simpa only [M₁, Int.cast_sub] using norm_spatialFourierCoeff_le hV (k - j) τ)
    (fun τ _ ↦ by
      simpa only [M₁, Int.cast_sub] using norm_deriv_spatialFourierCoeff_le hV hγ (k - j) τ)
    (fun _ ↦ h20) (fun _ _ ↦ by simp)
  have hint_eq :
      (∫ τ in (0 : ℝ)..t, star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ *
        (spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))) =
      ∫ τ in (0 : ℝ)..t,
        (spatialFourierCoeff V (k - j) τ *
          (spatialFourierCoeff V (j - k₀) 0 / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))) *
          Complex.exp (((τ : ℂ) * (((j : ℝ) ^ 2 - (k : ℝ) ^ 2 : ℝ) : ℂ)) /
            (Complex.I * (h : ℂ))) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    push_cast
    rw [← star_freePhase_mul_freePhase h τ k j]
    ring
  rw [hint_eq]
  refine hibp.trans_eq ?_
  rw [abs_sub_comm ((j : ℝ) ^ 2)]
  simp only [M₁, M₂, D, add_zero, one_mul]
  rw [← exp_sub_mul_exp_sub_eq β |(k - j : ℝ)| |(j - k₀ : ℝ)|]
  ring

lemma norm_phi_rem_ibp_term_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hγ : 1 ≤ γ) {h : ℝ} (hh : 0 < h)
    {k₀ k j : ℤ} (hjk : j ^ 2 ≠ k ^ 2) (hj : j ^ 2 ≠ k₀ ^ 2) (t : ℝ) :
    ‖∫ τ in (0 : ℝ)..t,
        star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ * firstApproxRem V h k₀ j τ‖ ≤
      (2 * |t| + t ^ 2) * h * c_v ^ 2 *
        Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
        (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| * |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| *
          (japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α) := by
  have hcv := hV.cv_nonneg
  let M₂ : ℝ := c_v * Real.exp (-β * |((j - k₀ : ℤ) : ℝ)|) / (japaneseBracket (j - k₀)) ^ α
  let D : ℝ := |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|
  have hM₂ : 0 ≤ M₂ := div_nonneg (mul_nonneg hcv (Real.exp_pos _).le)
    (japaneseBracket_pow_pos (j - k₀) α).le
  have hD : 0 ≤ D := abs_nonneg _
  let g : ℝ → ℂ := fun σ ↦
    (deriv (spatialFourierCoeff V (j - k₀)) σ / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2)) *
      Complex.exp (((σ : ℂ) * ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2)) / (Complex.I * (h : ℂ)))
  have hg_cont : Continuous g := by
    refine (((hV.contDiff_fourier (j - k₀)).continuous_deriv
      (by exact_mod_cast hγ)).div_const _).mul ?_
    have hfn : ∀ σ : ℝ, ((σ : ℂ) * ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2)) / (Complex.I * (h : ℂ)) =
        (σ : ℂ) * (((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2) / (Complex.I * (h : ℂ))) := fun σ ↦
      mul_div_assoc _ _ _
    simp_rw [hfn]
    exact continuous_cexp_real_mul _
  have hibp := norm_fourier_mul_primitive_cexp_ibp_le hV hγ hh
    (sq_sub_sq_ne_zero_real (Ne.symm hjk)) (k - j) t (div_nonneg hM₂ hD) hg_cont fun σ ↦ by
      simp only [g]
      rw [norm_mul _ (Complex.exp _), norm_div, norm_sq_sub_sq_cast, norm_exp_diff_div_I_mul hh,
        mul_one]
      exact div_le_div_of_nonneg_right (norm_deriv_spatialFourierCoeff_le hV hγ (j - k₀) σ) hD
  have hint_eq :
      (∫ τ in (0 : ℝ)..t,
          star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ * firstApproxRem V h k₀ j τ) =
      -(∫ τ in (0 : ℝ)..t, (spatialFourierCoeff V (k - j) τ * ∫ σ in (0 : ℝ)..τ, g σ) *
        Complex.exp (((τ : ℂ) * (((j : ℝ) ^ 2 - (k : ℝ) ^ 2 : ℝ) : ℂ)) /
          (Complex.I * (h : ℂ)))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [g]
    push_cast
    rw [firstApproxRem_of_sq_ne V h hj τ, ← star_freePhase_mul_freePhase h τ k j]
    ring
  rw [hint_eq, norm_neg]
  refine hibp.trans_eq ?_
  rw [abs_sub_comm ((j : ℝ) ^ 2)]
  simp only [M₂, D, Int.cast_sub, ← exp_sub_mul_exp_sub_eq]
  ring

lemma norm_phi_b4_term_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (hγ : 1 ≤ γ) {h : ℝ} (hh : 0 < h)
    {k₀ k : ℤ} (hk : k ^ 2 ≠ k₀ ^ 2) (hk₀ : k₀ ≠ 0) (t : ℝ) :
    ‖phiTerm V h k₀ k t (-k₀)‖ ≤
      16 * (2 * |t| + t ^ 2) * c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) /
        ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
  have hcv := hV.cv_nonneg
  have hne : -k₀ ≠ k₀ := by omega
  let M₁ : ℝ := c_v * Real.exp (-β * |((k + k₀ : ℤ) : ℝ)|) / (japaneseBracket (k + k₀)) ^ α
  let M₂ : ℝ := c_v * Real.exp (-β * |((-2 * k₀ : ℤ) : ℝ)|) / (japaneseBracket (-2 * k₀)) ^ α
  have hM₂ : 0 ≤ M₂ := div_nonneg (mul_nonneg hcv (Real.exp_pos _).le)
    (japaneseBracket_pow_pos (-2 * k₀) α).le
  have hibp := norm_fourier_mul_primitive_cexp_ibp_le hV hγ hh (sq_sub_sq_ne_zero_real hk)
    (k + k₀) t hM₂ (hV.contDiff_fourier (-2 * k₀)).continuous
    (fun σ ↦ norm_spatialFourierCoeff_le hV (-2 * k₀) σ)
  have hterm_eq : phiTerm V h k₀ k t (-k₀) =
      (1 / (Complex.I * (h : ℂ))) * ∫ τ in (0 : ℝ)..t,
        (spatialFourierCoeff V (k + k₀) τ *
          ∫ σ in (0 : ℝ)..τ, spatialFourierCoeff V (-2 * k₀) σ) *
          Complex.exp (((τ : ℂ) * (((k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2 : ℝ) : ℂ)) /
            (Complex.I * (h : ℂ))) := by
    simp only [phiTerm, hne, ↓reduceIte]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    push_cast
    rw [firstApproxMode_neg_self V h hk₀ τ, ← star_freePhase_mul_freePhase h τ k k₀,
      show k - (-k₀) = k + k₀ by ring]
    ring
  have hih_norm : ‖1 / (Complex.I * (h : ℂ))‖ = 1 / h := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hh.le, one_mul]
  have hibp' : ‖phiTerm V h k₀ k t (-k₀)‖ ≤
      (2 * |t| + t ^ 2) * (M₁ * M₂ / |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2|) := by
    rw [hterm_eq, norm_mul, hih_norm]
    refine (mul_le_mul_of_nonneg_left hibp (by positivity)).trans_eq ?_
    simp only [M₁, M₂]
    field_simp [hh.ne']
  refine hibp'.trans ?_
  have hexp_mul : Real.exp (-β * |((k + k₀ : ℤ) : ℝ)|) * Real.exp (-β * |((-2 * k₀ : ℤ) : ℝ)|) ≤
      Real.exp (-β * |(k - k₀ : ℝ)|) := by
    simpa [show k - (-k₀) = k + k₀ by ring, show (-k₀ : ℤ) - k₀ = -2 * k₀ by ring, Int.cast_sub]
      using exp_neg_sub_mul_le hV.beta_nonneg k (-k₀) k₀
  have hden_le := inv_abs_sq_sub_sq_mul_two_right_le (k₀ := k₀) (k := k)
    (le_trans (by norm_num) hα) hk
  have hjb_neg : japaneseBracket (-2 * k₀) = japaneseBracket (2 * k₀) := by
    rw [show (-2 * k₀ : ℤ) = -(2 * k₀) by ring, japaneseBracket_neg]
  have hden_pos : 0 ≤ 1 / (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * (japaneseBracket (k + k₀)) ^ α *
      (japaneseBracket (2 * k₀)) ^ α) :=
    div_nonneg zero_le_one (mul_nonneg (mul_nonneg (abs_nonneg _)
      (japaneseBracket_pow_pos (k + k₀) α).le) (japaneseBracket_pow_pos (2 * k₀) α).le)
  calc
    (2 * |t| + t ^ 2) * (M₁ * M₂ / |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2|)
      = (2 * |t| + t ^ 2) * c_v ^ 2 *
          (Real.exp (-β * |((k + k₀ : ℤ) : ℝ)|) * Real.exp (-β * |((-2 * k₀ : ℤ) : ℝ)|)) *
          (1 / (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * (japaneseBracket (k + k₀)) ^ α *
            (japaneseBracket (2 * k₀)) ^ α)) := by
          simp only [M₁, M₂, hjb_neg]; ring
    _ ≤ (2 * |t| + t ^ 2) * c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) *
          (16 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1))) := by
          gcongr
    _ = 16 * (2 * |t| + t ^ 2) * c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by ring

/-! ### 5. Case (c): Anti-diagonal resonant forcing bound (`k = -k₀`, `k₀ ≠ 0`) -/

/-- Case (c) of Lemma 3.2: anti-diagonal resonant forcing estimate ($k = -k_0$, $k_0 \neq 0$). -/
theorem norm_phiForcing_neg_self_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V)
    (hα : 2 ≤ α) (hγ : 1 ≤ γ) {h : ℝ} (hh : 0 < h)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : |t| ≤ t₀) :
    ‖phiForcing V h k₀ (-k₀) t‖ ≤
      c_v ^ 2 * ((6 * t₀ + 2 * t₀ ^ 2) * convConst α) *
        Real.exp (-β * |((-k₀ - k₀ : ℤ) : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (-k₀ - k₀)) ^ (α - 1)) := by
  have hcv := hV.cv_nonneg
  have hα_real : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hα)
  have hconv_pos : 0 ≤ convConst α := convConst_nonneg α
  have htsq : t ^ 2 ≤ t₀ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  let c₁Term : ℤ → ℂ := fun j ↦
    if j ^ 2 = k₀ ^ 2 then 0
    else ∫ τ in (0 : ℝ)..t,
      star (freePhase h τ (-k₀)) * spatialFourierCoeff V (-k₀ - j) τ *
        ((spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ -
          spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j) /
          ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))
  let c₂Term : ℤ → ℂ := fun j ↦
    if j ^ 2 = k₀ ^ 2 then 0
    else ∫ τ in (0 : ℝ)..t,
      star (freePhase h τ (-k₀)) * spatialFourierCoeff V (-k₀ - j) τ * firstApproxRem V h k₀ j τ
  have hc₁_bound : ∀ j : ℤ,
      ‖c₁Term j‖ ≤ (6 * t₀ * c_v ^ 2 / japaneseBracket k₀) *
        (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
          ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := fun j ↦ by
    dsimp only [c₁Term]
    split_ifs with hsq
    · rw [norm_zero]
      exact mul_nonneg (div_nonneg (by positivity) (japaneseBracket_pos k₀).le)
        (div_nonneg (Real.exp_pos _).le
          (mul_nonneg (japaneseBracket_pow_pos _ α).le (japaneseBracket_pow_pos _ α).le))
    · have hdiv : 1 / |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 3 / japaneseBracket k₀ :=
        (inv_abs_sq_sub_sq_le_of_sq_ne (Ne.symm hsq)).trans
          (div_le_div_of_nonneg_left (by norm_num) (japaneseBracket_pos k₀)
            (by linarith [japaneseBracket_pos j]))
      let C : ℝ := 2 * c_v ^ 2 *
        Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
        (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| *
          (japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)
      have hC0 : 0 ≤ C := div_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (abs_nonneg _) (japaneseBracket_pow_pos _ α).le)
          (japaneseBracket_pow_pos _ α).le)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (C := C)
        (f := fun τ ↦ star (freePhase h τ (-k₀)) * spatialFourierCoeff V (-k₀ - j) τ *
          ((spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ -
            spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j) /
            ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2)))
        fun τ _ ↦ by
          rw [norm_mul, norm_mul, norm_star, norm_freePhase hh, one_mul, norm_div,
            norm_sq_sub_sq_cast]
          have hv1 := norm_spatialFourierCoeff_le hV (-k₀ - j) τ
          have hv2τ := norm_spatialFourierCoeff_le hV (j - k₀) τ
          have hv20 := norm_spatialFourierCoeff_le hV (j - k₀) 0
          have hdiff_le :
              ‖spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ -
                spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j‖ ≤
              2 * (c_v * Real.exp (-β * |((j - k₀ : ℤ) : ℝ)|) /
                (japaneseBracket (j - k₀)) ^ α) := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_freePhase hh, norm_freePhase hh, mul_one, mul_one]
            linarith
          calc
            ‖spatialFourierCoeff V (-k₀ - j) τ‖ *
                (‖spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ -
                  spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j‖ /
                  |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|)
              ≤ (c_v * Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)|) / (japaneseBracket (-k₀ - j)) ^ α) *
                  ((2 * (c_v * Real.exp (-β * |((j - k₀ : ℤ) : ℝ)|) /
                    (japaneseBracket (j - k₀)) ^ α)) / |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|) :=
                mul_le_mul hv1 (div_le_div_of_nonneg_right hdiff_le (abs_nonneg _))
                  (div_nonneg (norm_nonneg _) (abs_nonneg _))
                  (div_nonneg (mul_nonneg hcv (Real.exp_pos _).le)
                    (japaneseBracket_pow_pos _ α).le)
            _ = C := by simp only [C, ← exp_sub_mul_exp_sub_eq]; ring
      have hle' : ‖∫ τ in (0 : ℝ)..t,
          star (freePhase h τ (-k₀)) * spatialFourierCoeff V (-k₀ - j) τ *
            ((spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ -
              spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j) /
              ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))‖ ≤ C * t₀ :=
        (by simpa [sub_zero] using hle : _ ≤ C * |t|).trans (mul_le_mul_of_nonneg_left ht hC0)
      have hpref1 : 0 ≤ 2 * t₀ * c_v ^ 2 *
          (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
            ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) :=
        mul_nonneg (by positivity) (div_nonneg (Real.exp_pos _).le
          (mul_nonneg (japaneseBracket_pow_pos _ α).le (japaneseBracket_pow_pos _ α).le))
      calc
        ‖∫ τ in (0 : ℝ)..t,
            star (freePhase h τ (-k₀)) * spatialFourierCoeff V (-k₀ - j) τ *
              ((spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ -
                spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j) /
                ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))‖
          ≤ C * t₀ := hle'
        _ = (2 * t₀ * c_v ^ 2 *
              (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α))) *
              (1 / |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|) := by simp only [C]; ring
        _ ≤ (2 * t₀ * c_v ^ 2 *
              (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α))) *
              (3 / japaneseBracket k₀) := mul_le_mul_of_nonneg_left hdiv hpref1
        _ = (6 * t₀ * c_v ^ 2 / japaneseBracket k₀) *
              (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := by ring
  have hc₂_bound : ∀ j : ℤ,
      ‖c₂Term j‖ ≤ (2 * t₀ ^ 2 * c_v ^ 2 / japaneseBracket k₀) *
        (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
          ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := fun j ↦ by
    dsimp only [c₂Term]
    split_ifs with hsq
    · rw [norm_zero]
      exact mul_nonneg (div_nonneg (by positivity) (japaneseBracket_pos k₀).le)
        (div_nonneg (Real.exp_pos _).le
          (mul_nonneg (japaneseBracket_pow_pos _ α).le (japaneseBracket_pow_pos _ α).le))
    · have hdiv : 1 / |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 3 / japaneseBracket k₀ :=
        (inv_abs_sq_sub_sq_le_of_sq_ne (Ne.symm hsq)).trans
          (div_le_div_of_nonneg_left (by norm_num) (japaneseBracket_pos k₀)
            (by linarith [japaneseBracket_pos j]))
      have hrem_direct : ∀ τ ∈ [[0, t]],
          ‖star (freePhase h τ (-k₀)) * spatialFourierCoeff V (-k₀ - j) τ *
            firstApproxRem V h k₀ j τ‖ ≤
          |τ| * (c_v ^ 2 * Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
            (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| *
              (japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := fun τ _ ↦ by
        rw [norm_mul, norm_mul, norm_star, norm_freePhase hh, one_mul,
          firstApproxRem_of_sq_ne V h hsq τ, norm_mul, norm_neg, norm_freePhase hh, one_mul]
        let C₀ : ℝ := c_v * Real.exp (-β * |((j - k₀ : ℤ) : ℝ)|) /
          (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| * (japaneseBracket (j - k₀)) ^ α)
        have hinner := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
          (C := C₀) fun σ _ ↦ by
            calc
              ‖(deriv (spatialFourierCoeff V (j - k₀)) σ / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2)) *
                  Complex.exp (((σ : ℂ) * ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2)) /
                    (Complex.I * (h : ℂ)))‖
                = (‖deriv (spatialFourierCoeff V (j - k₀)) σ‖ / |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|) *
                    1 := by
                  rw [norm_mul, norm_div, norm_sq_sub_sq_cast, norm_exp_diff_div_I_mul hh]
              _ ≤ C₀ := by
                  rw [mul_one]
                  refine (div_le_div_of_nonneg_right
                    (norm_deriv_spatialFourierCoeff_le hV hγ (j - k₀) σ)
                    (abs_nonneg ((k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2))).trans_eq ?_
                  dsimp only [C₀]; ring
        have hv1 := norm_spatialFourierCoeff_le hV (-k₀ - j) τ
        calc
          ‖spatialFourierCoeff V (-k₀ - j) τ‖ *
              ‖∫ σ in (0 : ℝ)..τ, (deriv (spatialFourierCoeff V (j - k₀)) σ /
                ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2)) *
                Complex.exp (((σ : ℂ) * ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2)) /
                  (Complex.I * (h : ℂ)))‖
            ≤ (c_v * Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)|) / (japaneseBracket (-k₀ - j)) ^ α) *
                (C₀ * |τ|) :=
              mul_le_mul hv1 (by simpa [sub_zero] using hinner) (norm_nonneg _)
                (div_nonneg (mul_nonneg hcv (Real.exp_pos _).le)
                  (japaneseBracket_pow_pos _ α).le)
          _ = |τ| * (c_v ^ 2 * Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| *
                  (japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := by
              simp only [C₀, ← exp_sub_mul_exp_sub_eq]
              ring
      have hc_cont : Continuous (fun τ : ℝ ↦
          star (freePhase h τ (-k₀)) * spatialFourierCoeff V (-k₀ - j) τ *
            firstApproxRem V h k₀ j τ) := by
        have hstar : Continuous (fun τ : ℝ ↦ star (freePhase h τ (-k₀))) := by
          simp_rw [star_freePhase]
          exact (continuous_freePhase h (-k₀)).comp continuous_neg
        have hrem : Continuous (firstApproxRem V h k₀ j) := by
          have heq : firstApproxRem V h k₀ j = fun τ ↦
              firstApproxMode V h k₀ j τ -
                (spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ -
                  spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j) /
                  ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2) := by
            ext τ
            rw [firstApproxMode_eq_ibp hV hγ hh hsq τ]
            ring
          rw [heq]
          exact (continuous_firstApproxMode hV h k₀ j).sub
            ((((hV.contDiff_fourier _).continuous.mul (continuous_freePhase h k₀)).sub
              (continuous_const.mul (continuous_freePhase h j))).div_const _)
        exact (hstar.mul (hV.contDiff_fourier _).continuous).mul hrem
      have hhalf := norm_integral_le_half_sq_mul hc_cont hrem_direct
      have hpref2 : 0 ≤ (1 / 2 : ℝ) * t₀ ^ 2 * c_v ^ 2 *
          (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
            ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) :=
        mul_nonneg (by positivity) (div_nonneg (Real.exp_pos _).le
          (mul_nonneg (japaneseBracket_pow_pos _ α).le (japaneseBracket_pow_pos _ α).le))
      have hcoeff2 : 0 ≤ (1 / 2 : ℝ) *
          (c_v ^ 2 * Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
            (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| *
              (japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) :=
        mul_nonneg (by norm_num) (div_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (abs_nonneg _) (japaneseBracket_pow_pos _ α).le)
            (japaneseBracket_pow_pos _ α).le))
      have hstep_t0 :
          (1 / 2 : ℝ) * t ^ 2 *
              (c_v ^ 2 * Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| *
                  (japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) ≤
          ((1 / 2 : ℝ) * t₀ ^ 2 * c_v ^ 2 *
              (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α))) *
              (1 / |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|) := by
        calc
          (1 / 2 : ℝ) * t ^ 2 *
              (c_v ^ 2 * Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| *
                  (japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α))
            = ((1 / 2 : ℝ) *
                (c_v ^ 2 * Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                  (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| *
                    (japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α))) *
                t ^ 2 := by ring
          _ ≤ ((1 / 2 : ℝ) *
                (c_v ^ 2 * Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                  (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| *
                    (japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α))) *
                t₀ ^ 2 := mul_le_mul_of_nonneg_left htsq hcoeff2
          _ = ((1 / 2 : ℝ) * t₀ ^ 2 * c_v ^ 2 *
                (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                  ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α))) *
                (1 / |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|) := by ring
      calc
        ‖∫ τ in (0 : ℝ)..t, star (freePhase h τ (-k₀)) * spatialFourierCoeff V (-k₀ - j) τ *
            firstApproxRem V h k₀ j τ‖
          ≤ (1 / 2 : ℝ) * t ^ 2 *
              (c_v ^ 2 * Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| *
                  (japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := hhalf
        _ ≤ ((1 / 2 : ℝ) * t₀ ^ 2 * c_v ^ 2 *
              (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α))) *
              (1 / |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|) := hstep_t0
        _ ≤ ((1 / 2 : ℝ) * t₀ ^ 2 * c_v ^ 2 *
              (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α))) *
              (3 / japaneseBracket k₀) :=
            mul_le_mul_of_nonneg_left hdiv hpref2
        _ ≤ (2 * t₀ ^ 2 * c_v ^ 2 / japaneseBracket k₀) *
              (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := by
            have hnn : 0 ≤ t₀ ^ 2 * c_v ^ 2 * (1 / japaneseBracket k₀) *
                (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
                  ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) :=
              mul_nonneg
                (mul_nonneg (by positivity) (one_div_nonneg.mpr (japaneseBracket_pos k₀).le))
                (div_nonneg (Real.exp_pos _).le
                  (mul_nonneg (japaneseBracket_pow_pos _ α).le (japaneseBracket_pow_pos _ α).le))
            simp only [div_eq_mul_inv] at hnn ⊢
            linarith
  have hconv_sum : Summable (fun j : ℤ ↦
      Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
        ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := by
    simpa only [Int.cast_sub] using
      summable_exp_japaneseBracket_pow hα hV.beta_nonneg (-k₀) k₀
  have hconv_le : (∑' j : ℤ,
      Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
        ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) ≤
      convConst α * Real.exp (-β * |((-k₀ - k₀ : ℤ) : ℝ)|) /
        (japaneseBracket (-k₀ - k₀)) ^ α := by
    simpa only [Int.cast_sub] using
      tsum_exp_japaneseBracket_pow_le hα hV.beta_nonneg (-k₀) k₀
  have hc₁_sum : Summable c₁Term :=
    Summable.of_norm_bounded (hconv_sum.mul_left _) hc₁_bound
  have hc₂_sum : Summable c₂Term :=
    Summable.of_norm_bounded (hconv_sum.mul_left _) hc₂_bound
  have hsplit_j : ∀ j : ℤ, phiTerm V h k₀ (-k₀) t j = c₁Term j + c₂Term j := fun j ↦ by
    by_cases hj : j = k₀
    · subst hj
      simp [phiTerm, c₁Term, c₂Term]
    · by_cases hneg : j = -k₀
      · subst hneg
        have hzero : spatialFourierCoeff V 0 = fun _ ↦ 0 :=
          funext ((hasZeroSpatialMean_iff V).mp hmean)
        simp [phiTerm, c₁Term, c₂Term, hj, hzero]
      · have hsq : j ^ 2 ≠ k₀ ^ 2 := fun h ↦
          (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim hj hneg
        simp only [phiTerm, hj, hsq, ↓reduceIte, c₁Term, c₂Term]
        have hc1 : Continuous (fun τ : ℝ ↦
            star (freePhase h τ (-k₀)) * spatialFourierCoeff V (-k₀ - j) τ *
              ((spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ -
                spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j) /
                ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))) := by
          have hstar : Continuous (fun τ : ℝ ↦ star (freePhase h τ (-k₀))) := by
            simp_rw [star_freePhase]
            exact (continuous_freePhase h (-k₀)).comp continuous_neg
          exact (hstar.mul (hV.contDiff_fourier _).continuous).mul
            ((((hV.contDiff_fourier _).continuous.mul (continuous_freePhase h k₀)).sub
              (continuous_const.mul (continuous_freePhase h j))).div_const _)
        have hc2 : Continuous (fun τ : ℝ ↦
            star (freePhase h τ (-k₀)) * spatialFourierCoeff V (-k₀ - j) τ *
              firstApproxRem V h k₀ j τ) := by
          have hstar : Continuous (fun τ : ℝ ↦ star (freePhase h τ (-k₀))) := by
            simp_rw [star_freePhase]
            exact (continuous_freePhase h (-k₀)).comp continuous_neg
          have hrem : Continuous (firstApproxRem V h k₀ j) := by
            have heq : firstApproxRem V h k₀ j = fun τ ↦
                firstApproxMode V h k₀ j τ -
                  (spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ -
                    spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j) /
                    ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2) := by
              ext τ
              rw [firstApproxMode_eq_ibp hV hγ hh hsq τ]
              ring
            rw [heq]
            exact (continuous_firstApproxMode hV h k₀ j).sub
              ((((hV.contDiff_fourier _).continuous.mul (continuous_freePhase h k₀)).sub
                (continuous_const.mul (continuous_freePhase h j))).div_const _)
          exact (hstar.mul (hV.contDiff_fourier _).continuous).mul hrem
        rw [← intervalIntegral.integral_add
          (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [firstApproxMode_eq_ibp hV hγ hh hsq τ]
        ring
  have hjb_le : japaneseBracket k₀ ≤ japaneseBracket (-k₀ - k₀) := by
    refine japaneseBracket_mono_abs ?_
    have h2 : -k₀ - k₀ = -(2 * k₀) := by ring
    rw [h2, abs_neg, abs_mul, abs_two]
    linarith [abs_nonneg k₀]
  have hden_le : (japaneseBracket k₀) ^ 2 * (japaneseBracket (-k₀ - k₀)) ^ (α - 1) ≤
      japaneseBracket k₀ * (japaneseBracket (-k₀ - k₀)) ^ α := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans one_le_two hα)
    simp only [Nat.add_sub_cancel]
    calc
      (japaneseBracket k₀) ^ 2 * (japaneseBracket (-k₀ - k₀)) ^ m
        = japaneseBracket k₀ * (japaneseBracket k₀ * (japaneseBracket (-k₀ - k₀)) ^ m) := by ring
      _ ≤ japaneseBracket k₀ *
            (japaneseBracket (-k₀ - k₀) * (japaneseBracket (-k₀ - k₀)) ^ m) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hjb_le (japaneseBracket_pow_pos _ m).le)
            (japaneseBracket_pos k₀).le
      _ = japaneseBracket k₀ * (japaneseBracket (-k₀ - k₀)) ^ (m + 1) := by
          rw [pow_succ]; ring
  rw [phiForcing_eq_tsum_phiTerm hV hα hh k₀ (-k₀) t, funext hsplit_j, hc₁_sum.tsum_add hc₂_sum]
  calc
    ‖(∑' j : ℤ, c₁Term j) + ∑' j : ℤ, c₂Term j‖
      ≤ ‖∑' j : ℤ, c₁Term j‖ + ‖∑' j : ℤ, c₂Term j‖ := norm_add_le _ _
    _ ≤ (∑' j : ℤ, (6 * t₀ * c_v ^ 2 / japaneseBracket k₀) *
          (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
            ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α))) +
        (∑' j : ℤ, (2 * t₀ ^ 2 * c_v ^ 2 / japaneseBracket k₀) *
          (Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
            ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α))) :=
        add_le_add (norm_tsum_le_of_nonneg_bound (hconv_sum.mul_left _) hc₁_bound)
          (norm_tsum_le_of_nonneg_bound (hconv_sum.mul_left _) hc₂_bound)
    _ = ((6 * t₀ + 2 * t₀ ^ 2) * c_v ^ 2 / japaneseBracket k₀) *
          ∑' j : ℤ,
            Real.exp (-β * |((-k₀ - j : ℤ) : ℝ)| - β * |((j - k₀ : ℤ) : ℝ)|) /
              ((japaneseBracket (-k₀ - j)) ^ α * (japaneseBracket (j - k₀)) ^ α) := by
        rw [tsum_mul_left, tsum_mul_left]
        ring
    _ ≤ ((6 * t₀ + 2 * t₀ ^ 2) * c_v ^ 2 / japaneseBracket k₀) *
          (convConst α * Real.exp (-β * |((-k₀ - k₀ : ℤ) : ℝ)|) /
            (japaneseBracket (-k₀ - k₀)) ^ α) :=
        mul_le_mul_of_nonneg_left hconv_le (div_nonneg (by positivity) (japaneseBracket_pos k₀).le)
    _ = c_v ^ 2 * ((6 * t₀ + 2 * t₀ ^ 2) * convConst α) *
          Real.exp (-β * |((-k₀ - k₀ : ℤ) : ℝ)|) /
          (japaneseBracket k₀ * (japaneseBracket (-k₀ - k₀)) ^ α) := by ring
    _ ≤ c_v ^ 2 * ((6 * t₀ + 2 * t₀ ^ 2) * convConst α) *
          Real.exp (-β * |((-k₀ - k₀ : ℤ) : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (-k₀ - k₀)) ^ (α - 1)) :=
        div_le_div_of_nonneg_left (by positivity)
          (mul_pos (japaneseBracket_pow_pos k₀ 2) (japaneseBracket_pow_pos _ (α - 1))) hden_le

/-! ### 6. Auxiliary $j = -k$ non-resonant boundary bounds -/

lemma norm_phi_b2_prime_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) {h : ℝ} (_hh : 0 < h)
    {k₀ k : ℤ} (hk : k ^ 2 ≠ k₀ ^ 2) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : |t| ≤ t₀) :
    ‖if k = 0 then (0 : ℂ) else -∫ τ in (0 : ℝ)..t,
        star (freePhase h τ k) * spatialFourierCoeff V (k - (-k)) τ *
          (spatialFourierCoeff V (-k - k₀) 0 * freePhase h τ (-k) /
            ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2))‖ ≤
      16 * t₀ * c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) /
        ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
  have hcv := hV.cv_nonneg
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, norm_zero]
    exact div_nonneg (by positivity)
      (mul_nonneg (japaneseBracket_pow_pos k₀ 2).le (japaneseBracket_pow_pos _ (α - 1)).le)
  simp only [hk0, ↓reduceIte, norm_neg]
  let C : ℝ := c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) /
    (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * (japaneseBracket (2 * k)) ^ α *
      (japaneseBracket (k + k₀)) ^ α)
  have hC0 : 0 ≤ C := div_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (abs_nonneg _) (japaneseBracket_pow_pos _ α).le)
      (japaneseBracket_pow_pos _ α).le)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (C := C)
    (f := fun τ ↦ star (freePhase h τ k) * spatialFourierCoeff V (k - (-k)) τ *
      (spatialFourierCoeff V (-k - k₀) 0 * freePhase h τ (-k) /
        ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2)))
    fun τ _ ↦ by
      have hphase : star (freePhase h τ k) * freePhase h τ (-k) = 1 := by
        rw [freePhase_neg_k, star_freePhase_mul_self]
      have hsub1 : k - (-k) = 2 * k := by ring
      have hsub2 : -k - k₀ = -(k + k₀) := by ring
      have hden : ‖(k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2‖ = |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| := by
        have hcast : (k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2 =
            (((k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have hprod : star (freePhase h τ k) * spatialFourierCoeff V (k - (-k)) τ *
          (spatialFourierCoeff V (-k - k₀) 0 * freePhase h τ (-k) /
            ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2)) =
          (spatialFourierCoeff V (2 * k) τ * spatialFourierCoeff V (-(k + k₀)) 0) /
            ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2) := by
        rw [hsub1, hsub2]
        calc
          star (freePhase h τ k) * spatialFourierCoeff V (2 * k) τ *
              (spatialFourierCoeff V (-(k + k₀)) 0 * freePhase h τ (-k) /
                ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2))
            = (star (freePhase h τ k) * freePhase h τ (-k)) *
                ((spatialFourierCoeff V (2 * k) τ * spatialFourierCoeff V (-(k + k₀)) 0) /
                  ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2)) := by ring
          _ = (spatialFourierCoeff V (2 * k) τ * spatialFourierCoeff V (-(k + k₀)) 0) /
                ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2) := by rw [hphase, one_mul]
      rw [hprod, norm_div, norm_mul, hden]
      have hv1 := norm_spatialFourierCoeff_le hV (2 * k) τ
      have hv2 := norm_spatialFourierCoeff_le hV (-(k + k₀)) 0
      have hexp' : Real.exp (-β * |((2 * k : ℤ) : ℝ)|) *
          Real.exp (-β * |((-(k + k₀) : ℤ) : ℝ)|) ≤ Real.exp (-β * |(k - k₀ : ℝ)|) := by
        simpa [hsub1, hsub2, Int.cast_sub] using exp_neg_sub_mul_le hV.beta_nonneg k (-k) k₀
      have hjb2 : japaneseBracket (-(k + k₀)) = japaneseBracket (k + k₀) := japaneseBracket_neg _
      calc
        ‖spatialFourierCoeff V (2 * k) τ‖ * ‖spatialFourierCoeff V (-(k + k₀)) 0‖ /
            |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2|
          ≤ ((c_v * Real.exp (-β * |((2 * k : ℤ) : ℝ)|) / (japaneseBracket (2 * k)) ^ α) *
              (c_v * Real.exp (-β * |((-(k + k₀) : ℤ) : ℝ)|) /
                (japaneseBracket (-(k + k₀))) ^ α)) / |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| :=
            div_le_div_of_nonneg_right
              (mul_le_mul hv1 hv2 (norm_nonneg _)
                (div_nonneg (mul_nonneg hcv (Real.exp_pos _).le)
                  (japaneseBracket_pow_pos _ α).le)) (abs_nonneg _)
        _ = c_v ^ 2 *
              (Real.exp (-β * |((2 * k : ℤ) : ℝ)|) *
                Real.exp (-β * |((-(k + k₀) : ℤ) : ℝ)|)) /
              (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * (japaneseBracket (2 * k)) ^ α *
                (japaneseBracket (k + k₀)) ^ α) := by rw [hjb2]; ring
        _ ≤ C :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp' (sq_nonneg c_v))
              (mul_nonneg (mul_nonneg (abs_nonneg _) (japaneseBracket_pow_pos _ α).le)
                (japaneseBracket_pow_pos _ α).le)
  have hle' : ‖∫ τ in (0 : ℝ)..t,
      star (freePhase h τ k) * spatialFourierCoeff V (k - (-k)) τ *
        (spatialFourierCoeff V (-k - k₀) 0 * freePhase h τ (-k) /
          ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2))‖ ≤ C * t₀ :=
    (by simpa [sub_zero] using hle : _ ≤ C * |t|).trans (mul_le_mul_of_nonneg_left ht hC0)
  have hpair := inv_abs_sq_sub_sq_mul_two_left_le (k₀ := k₀) (k := k)
    (le_trans (by norm_num) hα) hk
  calc
    ‖∫ τ in (0 : ℝ)..t,
        star (freePhase h τ k) * spatialFourierCoeff V (k - (-k)) τ *
          (spatialFourierCoeff V (-k - k₀) 0 * freePhase h τ (-k) /
            ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2))‖
      ≤ C * t₀ := hle'
    _ = t₀ * c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) *
          (1 / (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * (japaneseBracket (2 * k)) ^ α *
            (japaneseBracket (k + k₀)) ^ α)) := by simp only [C]; ring
    _ ≤ t₀ * c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) *
          (16 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1))) :=
        mul_le_mul_of_nonneg_left hpair (by positivity)
    _ = 16 * t₀ * c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by ring

lemma norm_phi_b3_prime_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (hγ : 1 ≤ γ) {h : ℝ} (hh : 0 < h)
    {k₀ k : ℤ} (hk : k ^ 2 ≠ k₀ ^ 2) {t₀ t : ℝ} (ht : |t| ≤ t₀) :
    ‖if k = 0 then (0 : ℂ) else ∫ τ in (0 : ℝ)..t,
        star (freePhase h τ k) * spatialFourierCoeff V (k - (-k)) τ *
          firstApproxRem V h k₀ (-k) τ‖ ≤
      8 * t₀ ^ 2 * c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) /
        ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
  have hcv := hV.cv_nonneg
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, norm_zero]
    exact div_nonneg (by positivity)
      (mul_nonneg (japaneseBracket_pow_pos k₀ 2).le (japaneseBracket_pow_pos _ (α - 1)).le)
  simp only [hk0, ↓reduceIte]
  have hsq : (-k) ^ 2 ≠ k₀ ^ 2 := by simpa [neg_sq] using hk
  have htsq : t ^ 2 ≤ t₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hrem_direct : ∀ τ ∈ [[0, t]],
      ‖star (freePhase h τ k) * spatialFourierCoeff V (k - (-k)) τ *
        firstApproxRem V h k₀ (-k) τ‖ ≤
      |τ| * (c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) /
        (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| *
          (japaneseBracket (2 * k)) ^ α * (japaneseBracket (k + k₀)) ^ α)) := fun τ _ ↦ by
    rw [norm_mul, norm_mul, norm_star, norm_freePhase hh, one_mul,
      firstApproxRem_of_sq_ne V h hsq τ, norm_mul, norm_neg, norm_freePhase hh, one_mul]
    let C₀ : ℝ := c_v * Real.exp (-β * |((-k - k₀ : ℤ) : ℝ)|) /
      (|(k₀ : ℝ) ^ 2 - ((-k : ℤ) : ℝ) ^ 2| * (japaneseBracket (-k - k₀)) ^ α)
    have hinner := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
      (C := C₀) fun σ _ ↦ by
        calc
          ‖(deriv (spatialFourierCoeff V (-k - k₀)) σ /
              ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2)) *
              Complex.exp (((σ : ℂ) * ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2)) /
                (Complex.I * (h : ℂ)))‖
            = (‖deriv (spatialFourierCoeff V (-k - k₀)) σ‖ /
                |(k₀ : ℝ) ^ 2 - ((-k : ℤ) : ℝ) ^ 2|) * 1 := by
              rw [norm_mul, norm_div, norm_sq_sub_sq_cast, norm_exp_diff_div_I_mul hh]
          _ ≤ C₀ := by
              rw [mul_one]
              refine (div_le_div_of_nonneg_right
                (norm_deriv_spatialFourierCoeff_le hV hγ (-k - k₀) σ)
                (abs_nonneg ((k₀ : ℝ) ^ 2 - ((-k : ℤ) : ℝ) ^ 2))).trans_eq ?_
              dsimp only [C₀]; ring
    have hv1 := norm_spatialFourierCoeff_le hV (k - (-k)) τ
    have hexp' : Real.exp (-β * |((k - (-k) : ℤ) : ℝ)|) *
        Real.exp (-β * |((-k - k₀ : ℤ) : ℝ)|) ≤ Real.exp (-β * |(k - k₀ : ℝ)|) := by
      simpa [Int.cast_sub] using exp_neg_sub_mul_le hV.beta_nonneg k (-k) k₀
    have hsub1 : k - (-k) = 2 * k := by ring
    have hsub2 : -k - k₀ = -(k + k₀) := by ring
    have hjb2 : japaneseBracket (-k - k₀) = japaneseBracket (k + k₀) := by
      rw [hsub2, japaneseBracket_neg]
    have hden : |(k₀ : ℝ) ^ 2 - ((-k : ℤ) : ℝ) ^ 2| = |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| := by
      push_cast; ring_nf
    calc
      ‖spatialFourierCoeff V (k - (-k)) τ‖ *
          ‖∫ σ in (0 : ℝ)..τ, (deriv (spatialFourierCoeff V (-k - k₀)) σ /
            ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2)) *
            Complex.exp (((σ : ℂ) * ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2)) /
              (Complex.I * (h : ℂ)))‖
        ≤ (c_v * Real.exp (-β * |((k - (-k) : ℤ) : ℝ)|) / (japaneseBracket (k - (-k))) ^ α) *
            (C₀ * |τ|) :=
          mul_le_mul hv1 (by simpa [sub_zero] using hinner) (norm_nonneg _)
            (div_nonneg (mul_nonneg hcv (Real.exp_pos _).le) (japaneseBracket_pow_pos _ α).le)
      _ = |τ| * (c_v ^ 2 *
            (Real.exp (-β * |((k - (-k) : ℤ) : ℝ)|) * Real.exp (-β * |((-k - k₀ : ℤ) : ℝ)|)) /
            (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| *
              (japaneseBracket (2 * k)) ^ α * (japaneseBracket (k + k₀)) ^ α)) := by
          simp only [C₀, hsub1, hjb2, hden]; ring
      _ ≤ |τ| * (c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) /
            (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| *
              (japaneseBracket (2 * k)) ^ α * (japaneseBracket (k + k₀)) ^ α)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp' (by positivity))
              (mul_nonneg (mul_nonneg (abs_nonneg _) (japaneseBracket_pow_pos _ α).le)
                (japaneseBracket_pow_pos _ α).le))
            (abs_nonneg τ)
  have hhalf := norm_integral_le_half_sq_mul
    (by
      have hrem : Continuous (firstApproxRem V h k₀ (-k)) := by
        have heq : firstApproxRem V h k₀ (-k) = fun τ ↦ firstApproxMode V h k₀ (-k) τ -
            (spatialFourierCoeff V (-k - k₀) τ * freePhase h τ k₀ -
              spatialFourierCoeff V (-k - k₀) 0 * freePhase h τ (-k)) /
              ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2) := by
          ext τ; rw [firstApproxMode_eq_ibp hV hγ hh hsq τ]; ring
        rw [heq]
        exact (continuous_firstApproxMode hV h k₀ (-k)).sub
          ((((hV.contDiff_fourier (-k - k₀)).continuous.mul (continuous_freePhase h k₀)).sub
            (continuous_const.mul (continuous_freePhase h (-k)))).div_const _)
      exact ((continuous_freePhase h k).star.mul
        (hV.contDiff_fourier (k - -k)).continuous).mul hrem)
    hrem_direct
  have hpair := inv_abs_sq_sub_sq_mul_two_left_le (k₀ := k₀) (k := k) (le_trans (by norm_num) hα) hk
  let K : ℝ := c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) /
    (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * (japaneseBracket (2 * k)) ^ α * (japaneseBracket (k + k₀)) ^ α)
  have hK0 : 0 ≤ K := div_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (abs_nonneg _) (japaneseBracket_pow_pos _ α).le)
      (japaneseBracket_pow_pos _ α).le)
  have h1 : ‖∫ τ in (0 : ℝ)..t, star (freePhase h τ k) * spatialFourierCoeff V (k - (-k)) τ *
      firstApproxRem V h k₀ (-k) τ‖ ≤ ((1 / 2 : ℝ) * K) * t₀ ^ 2 :=
    hhalf.trans <| (by ring : (1 / 2 : ℝ) * t ^ 2 * K = ((1 / 2 : ℝ) * K) * t ^ 2).trans_le
      (mul_le_mul_of_nonneg_left htsq (mul_nonneg (by norm_num) hK0))
  refine h1.trans <| (by dsimp only [K]; ring :
    ((1 / 2 : ℝ) * K) * t₀ ^ 2 = (1 / 2 : ℝ) * t₀ ^ 2 * c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) *
      (1 / (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * (japaneseBracket (2 * k)) ^ α *
        (japaneseBracket (k + k₀)) ^ α))).trans_le ?_
  exact (mul_le_mul_of_nonneg_left hpair (by positivity)).trans_eq (by ring)
end Papers.arxiv_2404_06999
