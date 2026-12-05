module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Tarable, Laura Dossi, Giuseppe
   Virone, Alessandro Nordio, "IRS Configuration Techniques for Ultra Wideband Signals and THz
   Communications", arXiv:2401.05164 (v1), https://arxiv.org/abs/2401.05164v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05164.ConfigurationTechniques
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Topology.Order.Compact

/-!
# Discrete-Spectrum Asymptotic Optimality and Optimal Narrowband Frequency Search

This module formalizes Sections IV-C2, IV-C3, and Appendix D of Alberto Tarable, Laura Dossi,
Giuseppe Virone, and Alessandro Nordio, *IRS Configuration Techniques for Ultra Wideband Signals
and THz Communications* (`arXiv:2401.05164v1`), in Lean with standard Lean axioms, together with
a concrete intended-domain joint non-vacuity witness for Propositions 1–5.

## Main declarations

* `Papers.arxiv_2401_05164.discreteSpectrumCorrelationMatrix`,
  `Papers.arxiv_2401_05164.normalized_ucqp_discreteSpectrum`,
  `Papers.arxiv_2401_05164.nonAliasing_geomSum_norm_le`,
  `Papers.arxiv_2401_05164.tendsto_normalized_ucqp_narrowband_subcarrier`, and
  `Papers.arxiv_2401_05164.proposition_5_asymptotic_subcarrier_nb_optimal`: multi-subcarrier
  correlation matrix (`eq:case2`), finite-$L$ normalized power decomposition, non-aliasing geometric
  sum bound, and asymptotic optimality of $\boldsymbol{\gamma}^{\mathrm{NB}}(f_{s^*})$ (`eq:smart`)
  as $L \to \infty$ (`prop:4`, Appendix D).
* `Papers.arxiv_2401_05164.IsOptimalNarrowbandFreq` and
  `Papers.arxiv_2401_05164.exists_isOptimalNarrowbandFreq_of_isCompact`: optimal narrowband
  frequency search $f^* = \arg\max_{f \in \mathcal{B}}
  P^{\mathrm{rx}}(\boldsymbol{\gamma}^{\mathrm{NB}}(f))$ (`eq:NB_opt`) and existence over compact
  bands.
* `Papers.arxiv_2401_05164.exists_joint_nonvacuous_system_instance`: concrete non-degenerate
  $M_1 = 2, M_2 = 2, L = 2$ wireless system witness satisfying all hypotheses of Propositions 1–5.

## Source correspondence

* Section IV-C2, Equation `eq:case2`, Proposition `prop:4`, Equation `eq:smart`, & Appendix D
  (lines 959–989, 1828–1850): `discreteSpectrumCorrelationMatrix`,
  `normalized_ucqp_discreteSpectrum`, `nonAliasing_geomSum_norm_le`,
  `tendsto_normalized_ucqp_narrowband_subcarrier`,
  `proposition_5_asymptotic_subcarrier_nb_optimal`.
* Section IV-C3, Equation `eq:NB_opt` (lines 990–1001): `IsOptimalNarrowbandFreq`,
  `exists_isOptimalNarrowbandFreq_of_isCompact`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_05164

open MeasureTheory Matrix Complex Filter Topology
open scoped Matrix ComplexOrder

private theorem norm_exp_neg_I_mul_real_ds (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  have hEq : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hEq, Complex.norm_exp_ofReal_mul_I]

private theorem star_inv_sqrt_mul_self_ds {L : ℕ} (hL : 0 < (L : ℝ)) :
    star ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) =
      ((1 / (L : ℝ) : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, one_div_mul_one_div,
    Real.mul_self_sqrt hL.le]

private theorem star_exp_I_mul_real_ds (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]

private theorem tendsto_finset_sum_ds {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a' s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a' (Finset.mem_insert_self a' s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section IV-C2 & Appendix D: Proposition 5 (Discrete Spectrum Asymptotic Optimality) -/

/-- Discrete multi-subcarrier IRS correlation matrix (`eq:case2`)
$[\mathbf{T}]_{\ell,\ell'} = K^2 \sum_{s=1}^S M_s e^{j 2\pi (\ell' - \ell) \tau f_s}$ for an
$L$-element linear IRS with inter-element delay $\tau$ and $S$ subcarriers at frequencies $f_s$. -/
@[expose] noncomputable def discreteSpectrumCorrelationMatrix (L : ℕ) {S : ℕ}
    (K τ : ℝ) (M : Fin S → ℝ) (f : Fin S → ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun ℓ ℓ' ↦
    ((K ^ 2 : ℝ) : ℂ) * ∑ s : Fin S, (M s : ℂ) *
      Complex.exp (Complex.I * (2 * Real.pi * ((ℓ'.val : ℝ) - (ℓ.val : ℝ)) * τ * f s))

theorem discreteSpectrumCorrelationMatrix_def (L : ℕ) {S : ℕ}
    (K τ : ℝ) (M : Fin S → ℝ) (f : Fin S → ℝ) :
    discreteSpectrumCorrelationMatrix L K τ M f =
      Matrix.of fun ℓ ℓ' ↦
        ((K ^ 2 : ℝ) : ℂ) * ∑ s : Fin S, (M s : ℂ) *
          Complex.exp (Complex.I * (2 * Real.pi * ((ℓ'.val : ℝ) - (ℓ.val : ℝ)) * τ * f s)) := rfl

@[simp, grind =]
theorem discreteSpectrumCorrelationMatrix_apply (L : ℕ) {S : ℕ}
    (K τ : ℝ) (M : Fin S → ℝ) (f : Fin S → ℝ) (ℓ ℓ' : Fin L) :
    discreteSpectrumCorrelationMatrix L K τ M f ℓ ℓ' =
      ((K ^ 2 : ℝ) : ℂ) * ∑ s : Fin S, (M s : ℂ) *
        Complex.exp (Complex.I * (2 * Real.pi * ((ℓ'.val : ℝ) - (ℓ.val : ℝ)) * τ * f s)) := rfl

/-- Exact finite-$L$ normalized received power decomposition:
$\frac{1}{L^2}
\mathrm{Re}\{\boldsymbol{\gamma}^{\mathsf{H}}\mathbf{T}^{\mathsf{T}}\boldsymbol{\gamma}\}
= K^2 \sum_{s=1}^S M_s \left\|\frac{1}{L}\sum_{\ell=0}^{L-1} \gamma_\ell
e^{-j 2\pi \ell \tau f_s}\right\|^2$. -/
theorem normalized_ucqp_discreteSpectrum {L S : ℕ}
    (K τ : ℝ) (M : Fin S → ℝ) (f : Fin S → ℝ) (γ : Fin L → ℂ) :
    ((1 : ℝ) / (L : ℝ) ^ 2) *
        ucqpObjective (discreteSpectrumCorrelationMatrix L K τ M f)ᵀ 0 0 γ =
      K ^ 2 * ∑ s : Fin S, M s *
        ‖((1 : ℂ) / (L : ℂ)) * ∑ ℓ : Fin L,
          γ ℓ * Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s))‖ ^ 2 := by
  rw [ucqpObjective_zero_multipath]
  let a : Fin S → Fin L → ℂ := fun s ℓ ↦
    γ ℓ * Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s))
  have hQuad :
      star γ ⬝ᵥ ((discreteSpectrumCorrelationMatrix L K τ M f)ᵀ *ᵥ γ) =
        ((K ^ 2 : ℝ) : ℂ) * ∑ s : Fin S, (M s : ℂ) * ((∑ ℓ : Fin L, a s ℓ) *
          star (∑ ℓ' : Fin L, a s ℓ')) := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.transpose_apply,
      discreteSpectrumCorrelationMatrix_apply, Finset.mul_sum, star_sum, Finset.sum_mul]
    conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext _; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦
      Finset.sum_congr rfl fun ℓ _ ↦ ?_
    dsimp only [a]
    simp only [star_mul', Complex.star_def, ← Complex.exp_conj]
    calc
      (starRingEnd ℂ) (γ ℓ) * (((K ^ 2 : ℝ) : ℂ) * ((M s : ℂ) *
          Complex.exp (Complex.I * (2 * Real.pi * ((ℓ.val : ℝ) - (ℓ'.val : ℝ)) * τ * f s))) * γ ℓ')
        = ((K ^ 2 : ℝ) : ℂ) * (M s : ℂ) * (γ ℓ' * (starRingEnd ℂ) (γ ℓ)) *
            Complex.exp (Complex.I * (2 * Real.pi * ((ℓ.val : ℝ) - (ℓ'.val : ℝ)) * τ * f s)) := by
          ring
      _ = ((K ^ 2 : ℝ) : ℂ) * (M s : ℂ) * (γ ℓ' * (starRingEnd ℂ) (γ ℓ)) *
            (Complex.exp (-Complex.I * (2 * Real.pi * (ℓ'.val : ℝ) * τ * f s)) *
              Complex.exp
                ((starRingEnd ℂ) (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)))) := by
          rw [← Complex.exp_add]; congr 2
          simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
          push_cast; ring
      _ = _ := by ring
  rw [hQuad, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hNormSq :
      ((∑ ℓ : Fin L, a s ℓ) * star (∑ ℓ' : Fin L, a s ℓ')).re = ‖∑ ℓ : Fin L, a s ℓ‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hScaled :
      ‖((1 : ℂ) / (L : ℂ)) * ∑ ℓ : Fin L, a s ℓ‖ ^ 2 =
        ((1 : ℝ) / (L : ℝ) ^ 2) * ‖∑ ℓ : Fin L, a s ℓ‖ ^ 2 := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, mul_pow, div_pow, one_pow]
  rw [Complex.re_ofReal_mul, hNormSq, hScaled]; ring

/-- Non-aliasing geometric sum bound: whenever $r = e^{j 2\pi \tau (f_{s'} - f_s)} \ne 1$, the
normalized discrete Fourier sum satisfies
$\left\|\frac{1}{L}\sum_{\ell=0}^{L-1} e^{j 2\pi \ell \tau (f_{s'} - f_s)}\right\| \le
\frac{2}{L \|1 - e^{j 2\pi \tau (f_{s'} - f_s)}\|}$. -/
theorem nonAliasing_geomSum_norm_le {L : ℕ} [NeZero L] (τ df : ℝ)
    (hNonAlias : Complex.exp (Complex.I * (2 * Real.pi * τ * df)) ≠ 1) :
    ‖((1 : ℂ) / (L : ℂ)) *
        ∑ ℓ : Fin L, Complex.exp (Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * df))‖ ≤
      2 / ((L : ℝ) * ‖1 - Complex.exp (Complex.I * (2 * Real.pi * τ * df))‖) := by
  let r : ℂ := Complex.exp (Complex.I * (2 * Real.pi * τ * df))
  have hrNorm : ‖r‖ = 1 := by
    have hEq : Complex.I * (2 * ↑Real.pi * ↑τ * ↑df) =
        ((2 * Real.pi * τ * df : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [r, hEq, Complex.norm_exp_ofReal_mul_I]
  have hFinRange :
      (∑ ℓ : Fin L, Complex.exp (Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * df))) =
        ∑ k ∈ Finset.range L, r ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [r, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hFinRange, geom_sum_eq hNonAlias, norm_mul, norm_div, norm_one, Complex.norm_natCast,
    norm_div, norm_sub_rev r 1]
  have hNum : ‖r ^ L - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_pow, norm_one, hrNorm, one_pow]; norm_num)
  have hDenomPos : 0 < (L : ℝ) * ‖1 - r‖ :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos L)) (norm_pos_iff.mpr (sub_ne_zero.mpr hNonAlias.symm))
  calc
    1 / (L : ℝ) * (‖r ^ L - 1‖ / ‖1 - r‖) = ‖r ^ L - 1‖ / ((L : ℝ) * ‖1 - r‖) := by ring
    _ ≤ 2 / ((L : ℝ) * ‖1 - r‖) := div_le_div_of_nonneg_right hNum hDenomPos.le

/-- Asymptotic normalized power achieved by $\boldsymbol{\gamma}^{\mathrm{NB}}(f_{s^*})$
(`eq:smart`): under non-aliasing across distinct subcarriers,
$\frac{1}{L^2}\mathrm{Re}\{(\boldsymbol{\gamma}^{\mathrm{NB}}(f_{s^*}))^{\mathsf{H}}
\mathbf{T}_L^{\mathsf{T}}\boldsymbol{\gamma}^{\mathrm{NB}}(f_{s^*})\} \to K^2 M_{s^*}$ as
$L \to \infty$. -/
theorem tendsto_normalized_ucqp_narrowband_subcarrier {S : ℕ}
    (K τ : ℝ) (M : Fin S → ℝ) (f : Fin S → ℝ) (sStar : Fin S)
    (hNonAlias : ∀ s s' : Fin S, s ≠ s' →
      Complex.exp (Complex.I * (2 * Real.pi * τ * (f s' - f s))) ≠ 1) :
    Tendsto
      (fun L : ℕ ↦
        ((1 : ℝ) / (L : ℝ) ^ 2) *
          ucqpObjective (discreteSpectrumCorrelationMatrix L K τ M f)ᵀ 0 0
            (narrowbandConfig (fun ℓ : Fin L ↦ (ℓ.val : ℝ) * τ) (f sStar)))
      atTop (nhds (K ^ 2 * M sStar)) := by
  let coeff : Fin S → ℕ → ℂ := fun s L ↦
    ((1 : ℂ) / (L : ℂ)) * ∑ ℓ : Fin L,
      narrowbandConfig (fun ℓ : Fin L ↦ (ℓ.val : ℝ) * τ) (f sStar) ℓ *
        Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s))
  have hTerm : ∀ s : Fin S,
      Tendsto (fun L : ℕ ↦ M s * ‖coeff s L‖ ^ 2) atTop
        (nhds (if s = sStar then M sStar else 0)) := by
    intro s
    by_cases hs : s = sStar
    · subst hs; simp only [↓reduceIte]
      have hEv : ∀ᶠ L : ℕ in atTop, M s * ‖coeff s L‖ ^ 2 = M s := by
        filter_upwards [eventually_ge_atTop 1] with L hL
        have hLNe : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hTermOne : ∀ ℓ : Fin L,
            narrowbandConfig (fun ℓ : Fin L ↦ (ℓ.val : ℝ) * τ) (f s) ℓ *
              Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)) = 1 := by
          intro ℓ; rw [narrowbandConfig_apply, ← Complex.exp_add]
          convert Complex.exp_zero using 2; push_cast; ring
        simp only [coeff, hTermOne, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, one_div_mul_cancel hLNe, norm_one, one_pow]
      exact tendsto_const_nhds.congr' (hEv.mono fun _ h ↦ h.symm)
    · simp only [hs, ↓reduceIte]
      let c : ℝ := 2 / ‖1 - Complex.exp (Complex.I * (2 * Real.pi * τ * (f sStar - f s)))‖
      have hSqZero : Tendsto (fun L : ℕ ↦ (c / (L : ℝ)) ^ 2) atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop).pow 2
      have hNormSq : Tendsto (fun L : ℕ ↦ ‖coeff s L‖ ^ 2) atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSqZero
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
        filter_upwards [eventually_ge_atTop 1] with L hL
        have : NeZero L := ⟨by omega⟩
        have hSumEq :
            (∑ ℓ : Fin L,
              narrowbandConfig (fun ℓ : Fin L ↦ (ℓ.val : ℝ) * τ) (f sStar) ℓ *
                Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s))) =
              ∑ ℓ : Fin L,
                Complex.exp (Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * (f sStar - f s))) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [narrowbandConfig_apply, ← Complex.exp_add]; congr 1; push_cast; ring
        have hNA : Complex.exp (Complex.I * (2 * Real.pi * τ * ((f sStar - f s : ℝ) : ℂ))) ≠ 1 := by
          simpa [Complex.ofReal_sub] using hNonAlias s sStar hs
        have hBd' : ‖coeff s L‖ ≤ c / (L : ℝ) := by
          dsimp only [coeff]; rw [hSumEq]
          simpa [c, div_div, mul_comm, Complex.ofReal_sub] using
            nonAliasing_geomSum_norm_le (L := L) τ (f sStar - f s) hNA
        exact pow_le_pow_left₀ (norm_nonneg _) hBd' 2
      simpa using hNormSq.const_mul (M s)
  have hSumTendsto :
      Tendsto (fun L : ℕ ↦ K ^ 2 * ∑ s : Fin S, M s * ‖coeff s L‖ ^ 2) atTop
        (nhds (K ^ 2 * M sStar)) := by
    have h1 := tendsto_finset_sum_ds Finset.univ fun s _ ↦ hTerm s
    rw [Finset.sum_ite_eq' Finset.univ sStar (fun _ ↦ M sStar)] at h1
    simp only [Finset.mem_univ, ↓reduceIte] at h1
    exact h1.const_mul (K ^ 2)
  refine hSumTendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have : NeZero L := ⟨by omega⟩
  exact (normalized_ucqp_discreteSpectrum K τ M f
    (narrowbandConfig (fun ℓ : Fin L ↦ (ℓ.val : ℝ) * τ) (f sStar))).symm

/-- Bessel-type near-orthonormality bound for discrete-spectrum steering vectors: for any
unit-norm vector $\mathbf{x} \in \mathbb{C}^L$ and unit-norm vectors $\{\mathbf{u}_s\}_{s=1}^S$
with pairwise off-diagonal inner products bounded by $\varepsilon \ge 0$,
$\sum_{s=1}^S |\mathbf{u}_s^{\mathsf{H}}\mathbf{x}|^2 \le 1 + S^2 \varepsilon$. -/
private theorem sum_norm_dotProduct_sq_le {L S : ℕ} (u : Fin S → Fin L → ℂ)
    (hu : ∀ s : Fin S, star (u s) ⬝ᵥ u s = 1) (x : Fin L → ℂ) (hx : star x ⬝ᵥ x = 1)
    {eps : ℝ} (heps : 0 ≤ eps)
    (hOff : ∀ s s' : Fin S, s ≠ s' → ‖star (u s) ⬝ᵥ u s'‖ ≤ eps) :
    (∑ s : Fin S, ‖star (u s) ⬝ᵥ x‖ ^ 2) ≤ 1 + (S : ℝ) ^ 2 * eps := by
  let c : Fin S → ℂ := fun s ↦ star (u s) ⬝ᵥ x
  let y : Fin L → ℂ := fun ℓ ↦ x ℓ - ∑ s : Fin S, c s * u s ℓ
  have hSelfRe : ∀ z : Fin L → ℂ, (star z ⬝ᵥ z).re = ∑ ℓ : Fin L, ‖z ℓ‖ ^ 2 := by
    intro z; rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hyNonneg : 0 ≤ (star y ⬝ᵥ y).re := by
    rw [hSelfRe]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hStarDot : ∀ s : Fin S, star x ⬝ᵥ u s = star (c s) := by
    intro s; simp only [c, dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcLeOne : ∀ s : Fin S, ‖c s‖ ≤ 1 := by
    intro s
    have hDiffNonneg : 0 ≤ (star (fun ℓ ↦ x ℓ - c s * u s ℓ) ⬝ᵥ
        (fun ℓ ↦ x ℓ - c s * u s ℓ)).re := by
      rw [hSelfRe]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hExpand :
        star (fun ℓ ↦ x ℓ - c s * u s ℓ) ⬝ᵥ (fun ℓ ↦ x ℓ - c s * u s ℓ) =
          star x ⬝ᵥ x - c s * (star x ⬝ᵥ u s) - star (c s) * (star (u s) ⬝ᵥ x) +
            (star (c s) * c s) * (star (u s) ⬝ᵥ u s) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [star_sub, star_mul']
      ring
    have hId :
        star (fun ℓ ↦ x ℓ - c s * u s ℓ) ⬝ᵥ (fun ℓ ↦ x ℓ - c s * u s ℓ) =
          1 - ((‖c s‖ ^ 2 : ℝ) : ℂ) := by
      rw [hExpand, hx, hu s, hStarDot s]
      change 1 - c s * star (c s) - star (c s) * c s + star (c s) * c s * 1 =
        1 - ((‖c s‖ ^ 2 : ℝ) : ℂ)
      rw [mul_comm (c s) (star (c s)), Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      ring
    rw [hId, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hDiffNonneg
    nlinarith [norm_nonneg (c s)]
  have h1 :
      star y ⬝ᵥ y =
        star x ⬝ᵥ x - ∑ s : Fin S, c s * (star x ⬝ᵥ u s) -
          ∑ s : Fin S, star (c s) * (star (u s) ⬝ᵥ x) +
          ∑ s : Fin S, ∑ s' : Fin S, star (c s) * c s' * (star (u s) ⬝ᵥ u s') := by
    have hPoint : ∀ ℓ : Fin L,
        star (y ℓ) * y ℓ =
          star (x ℓ) * x ℓ - ∑ s : Fin S, c s * (star (x ℓ) * u s ℓ) -
            ∑ s : Fin S, star (c s) * (star (u s ℓ) * x ℓ) +
            ∑ s : Fin S, ∑ s' : Fin S, star (c s) * c s' * (star (u s ℓ) * u s' ℓ) := by
      intro ℓ
      simp only [y, star_sub, star_sum, star_mul', sub_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.sum_mul, Finset.mul_sum]
      have hT1 :
          (∑ x_1 : Fin S, star (x ℓ) * (c x_1 * u x_1 ℓ)) =
            ∑ s : Fin S, c s * (star (x ℓ) * u s ℓ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      have hT2 :
          (∑ i : Fin S, star (c i) * star (u i ℓ) * x ℓ) =
            ∑ s : Fin S, star (c s) * (star (u s ℓ) * x ℓ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      have hT3 :
          (∑ x : Fin S, ∑ i : Fin S, star (c i) * star (u i ℓ) * (c x * u x ℓ)) =
            ∑ s : Fin S, ∑ s' : Fin S, star (c s) * c s' * (star (u s ℓ) * u s' ℓ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hT1, hT2, hT3]
      abel
    simp only [dotProduct, Pi.star_apply, hPoint, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    · congr 1 <;> rw [Finset.sum_comm]
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hDiagSplit :
      (∑ s : Fin S, ∑ s' : Fin S, star (c s) * c s' * (star (u s) ⬝ᵥ u s')) =
        (∑ s : Fin S, ((‖c s‖ ^ 2 : ℝ) : ℂ)) +
          ∑ s : Fin S, ∑ s' ∈ Finset.univ.erase s,
            star (c s) * c s' * (star (u s) ⬝ᵥ u s') := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), hu s, mul_one,
      Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hCross :
      (∑ s : Fin S, c s * (star x ⬝ᵥ u s)) +
        (∑ s : Fin S, star (c s) * (star (u s) ⬝ᵥ x)) =
        2 * ∑ s : Fin S, ((‖c s‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hStarDot s]
    change c s * star (c s) + star (c s) * c s = 2 * ((‖c s‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.star_def, Complex.mul_conj, Complex.conj_mul', Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]; ring
  have hyExpand :
      star y ⬝ᵥ y =
        1 - ∑ s : Fin S, ((‖c s‖ ^ 2 : ℝ) : ℂ) +
          ∑ s : Fin S, ∑ s' ∈ Finset.univ.erase s,
            star (c s) * c s' * (star (u s) ⬝ᵥ u s') := by
    rw [h1, hx, hDiagSplit]
    have hRearrange :
        1 - ∑ s : Fin S, c s * (star x ⬝ᵥ u s) -
            ∑ s : Fin S, star (c s) * (star (u s) ⬝ᵥ x) +
            ((∑ s : Fin S, ((‖c s‖ ^ 2 : ℝ) : ℂ)) +
              ∑ s : Fin S, ∑ s' ∈ Finset.univ.erase s,
                star (c s) * c s' * (star (u s) ⬝ᵥ u s')) =
          1 - ((∑ s : Fin S, c s * (star x ⬝ᵥ u s)) +
              (∑ s : Fin S, star (c s) * (star (u s) ⬝ᵥ x))) +
              (∑ s : Fin S, ((‖c s‖ ^ 2 : ℝ) : ℂ)) +
              ∑ s : Fin S, ∑ s' ∈ Finset.univ.erase s,
                star (c s) * c s' * (star (u s) ⬝ᵥ u s') := by ring
    rw [hRearrange, hCross]; ring
  rw [hyExpand, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.re_sum] at hyNonneg
  have hSumRe : (∑ s : Fin S, ((‖c s‖ ^ 2 : ℝ) : ℂ).re) = ∑ s : Fin S, ‖c s‖ ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
  rw [hSumRe] at hyNonneg
  have hOffBound :
      (∑ s : Fin S, ∑ s' ∈ Finset.univ.erase s,
        star (c s) * c s' * (star (u s) ⬝ᵥ u s')).re ≤ (S : ℝ) ^ 2 * eps := by
    rw [Complex.re_sum]
    calc
      ∑ s : Fin S, (∑ s' ∈ Finset.univ.erase s,
          star (c s) * c s' * (star (u s) ⬝ᵥ u s')).re
        ≤ ∑ _s : Fin S, ∑ _s' ∈ Finset.univ.erase _s, eps := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [Complex.re_sum]
          refine Finset.sum_le_sum fun s' hs' ↦ ?_
          have hne : s ≠ s' := (Finset.ne_of_mem_erase hs').symm
          calc
            (star (c s) * c s' * (star (u s) ⬝ᵥ u s')).re
              ≤ ‖star (c s) * c s' * (star (u s) ⬝ᵥ u s')‖ := Complex.re_le_norm _
            _ = ‖c s‖ * ‖c s'‖ * ‖star (u s) ⬝ᵥ u s'‖ := by simp only [norm_mul, norm_star]
            _ ≤ 1 * 1 * eps :=
                mul_le_mul (mul_le_mul (hcLeOne s) (hcLeOne s') (norm_nonneg _) zero_le_one)
                  (hOff s s' hne) (norm_nonneg _) (by positivity)
            _ = eps := by ring
      _ ≤ ∑ _s : Fin S, ∑ _s' : Fin S, eps :=
          Finset.sum_le_sum fun _ _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ heps
      _ = (S : ℝ) ^ 2 * eps := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

/-- **Proposition 5** (`prop:4`, `eq:smart`, Appendix D): In the multi-subcarrier discrete-spectrum
regime ($S \ge 1$) with non-aliasing subcarrier spacings $e^{j 2\pi \tau (f_{s'} - f_s)} \ne 1$
($s \ne s'$) and $0 \le M_s \le M_{s^*}$, the normalized supremum of the UCQP objective over all
unimodular IRS configurations converges to $K^2 M_{s^*}$ as $L \to \infty$, matching the asymptotic
normalized power achieved by $\boldsymbol{\gamma}^{\mathrm{NB}}(f_{s^*})$. -/
theorem proposition_5_asymptotic_subcarrier_nb_optimal {S : ℕ} [NeZero S]
    (K τ : ℝ) (M : Fin S → ℝ) (f : Fin S → ℝ) (sStar : Fin S)
    (hMNonneg : ∀ s : Fin S, 0 ≤ M s) (hMMax : ∀ s : Fin S, M s ≤ M sStar)
    (hNonAlias : ∀ s s' : Fin S, s ≠ s' →
      Complex.exp (Complex.I * (2 * Real.pi * τ * (f s' - f s))) ≠ 1) :
    Tendsto
      (fun L : ℕ ↦
        ((1 : ℝ) / (L : ℝ) ^ 2) *
          ⨆ γ : {γ : Fin L → ℂ // IsUnimodular γ},
            ucqpObjective (discreteSpectrumCorrelationMatrix L K τ M f)ᵀ 0 0 γ.1)
      atTop (nhds (K ^ 2 * M sStar)) := by
  let C : ℝ :=
    (Finset.univ : Finset (Fin S × Fin S)).sup' Finset.univ_nonempty fun p ↦
      if p.1 = p.2 then 0 else
        2 / ‖1 - Complex.exp (Complex.I * (2 * Real.pi * τ * (f p.2 - f p.1)))‖
  have hCNonneg : 0 ≤ C := by
    have hMem := Finset.le_sup'
      (f := fun p : Fin S × Fin S ↦
        if p.1 = p.2 then 0 else
          2 / ‖1 - Complex.exp (Complex.I * (2 * Real.pi * τ * (f p.2 - f p.1)))‖)
      (Finset.mem_univ (sStar, sStar))
    simpa using hMem
  have hUpperTendsto :
      Tendsto (fun L : ℕ ↦ K ^ 2 * M sStar * (1 + (S : ℝ) ^ 2 * (C / (L : ℝ))))
        atTop (nhds (K ^ 2 * M sStar)) := by
    have hDiv := (tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun L : ℕ ↦ 1 + (S : ℝ) ^ 2 * (C / (L : ℝ))) atTop (nhds 1) := by
      simpa using (hDiv.const_mul ((S : ℝ) ^ 2)).const_add 1
    simpa using h1.const_mul (K ^ 2 * M sStar)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_normalized_ucqp_narrowband_subcarrier K τ M f sStar hNonAlias)
    hUpperTendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have : NeZero L := ⟨by omega⟩
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let γNB : {γ : Fin L → ℂ // IsUnimodular γ} :=
      ⟨narrowbandConfig (fun ℓ : Fin L ↦ (ℓ.val : ℝ) * τ) (f sStar),
        isUnimodular_narrowbandConfig _ _⟩
    have hBdd : BddAbove (Set.range fun γ : {γ : Fin L → ℂ // IsUnimodular γ} ↦
        ucqpObjective (discreteSpectrumCorrelationMatrix L K τ M f)ᵀ 0 0 γ.1) := by
      refine ⟨K ^ 2 * (L : ℝ) ^ 2 * ∑ s : Fin S, M s, ?_⟩
      rintro _ ⟨γ, rfl⟩
      have hLPos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
      let coeff : Fin S → ℂ := fun s ↦ ((1 : ℂ) / (L : ℂ)) * ∑ ℓ : Fin L,
        γ.1 ℓ * Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s))
      have hSumBound : (∑ s : Fin S, M s * ‖coeff s‖ ^ 2) ≤ ∑ s : Fin S, M s := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hTri :
            ‖∑ ℓ : Fin L, γ.1 ℓ *
              Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s))‖ ≤ (L : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          have hOne : ∀ ℓ : Fin L,
              ‖γ.1 ℓ * Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s))‖ = 1 := by
            intro ℓ; rw [norm_mul, γ.2 ℓ, one_mul]
            simpa using norm_exp_neg_I_mul_real_ds (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)
          simp_rw [hOne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one]; exact le_rfl
        have hNorm1 : ‖coeff s‖ ≤ 1 := by
          dsimp only [coeff]; rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
          exact (mul_le_mul_of_nonneg_left hTri (by positivity)).trans_eq
            (one_div_mul_cancel hLPos.ne')
        have hSq1 : ‖coeff s‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (coeff s)]
        exact (mul_le_mul_of_nonneg_left hSq1 (hMNonneg s)).trans_eq (mul_one _)
      have hNormBound :
          ((1 : ℝ) / (L : ℝ) ^ 2) *
            ucqpObjective (discreteSpectrumCorrelationMatrix L K τ M f)ᵀ 0 0 γ.1 ≤
            K ^ 2 * ∑ s : Fin S, M s := by
        rw [normalized_ucqp_discreteSpectrum K τ M f γ.1]
        exact mul_le_mul_of_nonneg_left hSumBound (sq_nonneg K)
      calc
        ucqpObjective (discreteSpectrumCorrelationMatrix L K τ M f)ᵀ 0 0 γ.1
          = (L : ℝ) ^ 2 * (((1 : ℝ) / (L : ℝ) ^ 2) *
              ucqpObjective (discreteSpectrumCorrelationMatrix L K τ M f)ᵀ 0 0 γ.1) := by field_simp
        _ ≤ (L : ℝ) ^ 2 * (K ^ 2 * ∑ s : Fin S, M s) :=
            mul_le_mul_of_nonneg_left hNormBound (sq_nonneg _)
        _ = K ^ 2 * (L : ℝ) ^ 2 * ∑ s : Fin S, M s := by ring
    exact le_ciSup hBdd γNB
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have : NeZero L := ⟨by omega⟩
    have hLPos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
    let invSqrtL : ℂ := ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ)
    let φ : Fin S → Fin L → ℂ := fun s ℓ ↦
      Complex.exp (Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s))
    have hSq : star invSqrtL * invSqrtL = ((1 / (L : ℝ) : ℝ) : ℂ) :=
      star_inv_sqrt_mul_self_ds hLPos
    have hSqDiv : invSqrtL * invSqrtL = ((1 : ℂ) / (L : ℂ)) := by
      have hTmp := hSq
      rw [Complex.star_def, Complex.conj_ofReal] at hTmp
      rw [hTmp]
      push_cast
      rfl
    let u : Fin S → Fin L → ℂ := fun s ℓ ↦ invSqrtL * φ s ℓ
    have huStar : ∀ (s : Fin S) (ℓ : Fin L),
        star (u s ℓ) =
          invSqrtL * Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)) := by
      intro s ℓ; simp only [u, φ, invSqrtL, star_mul', Complex.star_def, Complex.conj_ofReal]
      congr 1
      have hConj := star_exp_I_mul_real_ds (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)
      rw [Complex.star_def] at hConj; simpa [mul_assoc] using hConj
    have huNorm : ∀ s : Fin S, star (u s) ⬝ᵥ u s = 1 := by
      intro s
      have hTermOne : ∀ ℓ : Fin L, star (u s ℓ) * u s ℓ = ((1 / (L : ℝ) : ℝ) : ℂ) := by
        intro ℓ; rw [huStar]; dsimp only [u, φ]
        have hExp :
            Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)) *
              Complex.exp (Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)) = 1 := by
          rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
        have hRe : invSqrtL * invSqrtL = ((1 / (L : ℝ) : ℝ) : ℂ) := by
          have hTmp := hSq; rw [Complex.star_def, Complex.conj_ofReal] at hTmp; exact hTmp
        calc
          invSqrtL * Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)) *
              (invSqrtL * Complex.exp (Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)))
            = (invSqrtL * invSqrtL) *
                (Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)) *
                  Complex.exp (Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s))) := by ring
          _ = ((1 / (L : ℝ) : ℝ) : ℂ) := by rw [hRe, hExp, mul_one]
      simp only [dotProduct, Pi.star_apply]
      simp_rw [hTermOne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne L))
    have hOff : ∀ s s' : Fin S, s ≠ s' → ‖star (u s) ⬝ᵥ u s'‖ ≤ C / (L : ℝ) := by
      intro s s' hne
      have hDot :
          star (u s) ⬝ᵥ u s' =
            ((1 : ℂ) / (L : ℂ)) * ∑ ℓ : Fin L,
              Complex.exp (Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * (f s' - f s))) := by
        simp only [dotProduct, Pi.star_apply, huStar, u, φ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hExp :
            Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)) *
              Complex.exp (Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s')) =
              Complex.exp (Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * (f s' - f s))) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc
          invSqrtL * Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)) *
              (invSqrtL * Complex.exp (Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s')))
            = (invSqrtL * invSqrtL) *
                (Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)) *
                  Complex.exp (Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s'))) := by ring
          _ = _ := by rw [hSqDiv, hExp]
      rw [hDot]
      have hNA : Complex.exp (Complex.I * (2 * Real.pi * τ * ((f s' - f s : ℝ) : ℂ))) ≠ 1 := by
        simpa [Complex.ofReal_sub] using hNonAlias s s' hne
      have hCBd : 2 / ‖1 - Complex.exp (Complex.I * (2 * Real.pi * τ * (f s' - f s)))‖ ≤ C := by
        have hMem := Finset.le_sup'
          (f := fun p : Fin S × Fin S ↦
            if p.1 = p.2 then 0 else
              2 / ‖1 - Complex.exp (Complex.I * (2 * Real.pi * τ * (f p.2 - f p.1)))‖)
          (Finset.mem_univ (s, s'))
        simpa [hne, Complex.ofReal_sub] using hMem
      calc
        ‖((1 : ℂ) / (L : ℂ)) * ∑ ℓ : Fin L,
            Complex.exp (Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * (f s' - f s)))‖
          ≤ 2 / ((L : ℝ) * ‖1 - Complex.exp (Complex.I * (2 * Real.pi * τ * (f s' - f s)))‖) := by
            simpa [Complex.ofReal_sub] using
              nonAliasing_geomSum_norm_le (L := L) τ (f s' - f s) hNA
        _ = (2 / ‖1 - Complex.exp (Complex.I * (2 * Real.pi * τ * (f s' - f s)))‖) / (L : ℝ) := by
            ring
        _ ≤ C / (L : ℝ) := div_le_div_of_nonneg_right hCBd hLPos.le
    have hNonempty : Nonempty {γ : Fin L → ℂ // IsUnimodular γ} :=
      ⟨⟨narrowbandConfig (fun ℓ : Fin L ↦ (ℓ.val : ℝ) * τ) (f sStar),
        isUnimodular_narrowbandConfig _ _⟩⟩
    have hSupLe :
        (⨆ γ : {γ : Fin L → ℂ // IsUnimodular γ},
          ucqpObjective (discreteSpectrumCorrelationMatrix L K τ M f)ᵀ 0 0 γ.1) ≤
          (L : ℝ) ^ 2 * (K ^ 2 * M sStar * (1 + (S : ℝ) ^ 2 * (C / (L : ℝ)))) := by
      refine ciSup_le fun γ ↦ ?_
      let x : Fin L → ℂ := fun ℓ ↦ invSqrtL * γ.1 ℓ
      have hxNorm : star x ⬝ᵥ x = 1 := by
        simp only [x, dotProduct, Pi.star_apply, star_mul']
        have hTermOne : ∀ ℓ : Fin L,
            star invSqrtL * star (γ.1 ℓ) * (invSqrtL * γ.1 ℓ) = ((1 / (L : ℝ) : ℝ) : ℂ) := by
          intro ℓ
          calc
            star invSqrtL * star (γ.1 ℓ) * (invSqrtL * γ.1 ℓ)
              = (star invSqrtL * invSqrtL) * (star (γ.1 ℓ) * γ.1 ℓ) := by ring
            _ = ((1 / (L : ℝ) : ℝ) : ℂ) := by rw [hSq, γ.2.star_mul_self ℓ, mul_one]
        simp_rw [hTermOne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_one_div_cancel hLPos.ne',
          Complex.ofReal_one]
      have hBessel := sum_norm_dotProduct_sq_le u huNorm x hxNorm
        (div_nonneg hCNonneg hLPos.le) hOff
      have hDotMatch : ∀ s : Fin S,
          star (u s) ⬝ᵥ x =
            ((1 : ℂ) / (L : ℂ)) * ∑ ℓ : Fin L,
              γ.1 ℓ * Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)) := by
        intro s; simp only [x, dotProduct, Pi.star_apply, huStar, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        calc
          invSqrtL * Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s)) *
              (invSqrtL * γ.1 ℓ)
            = (invSqrtL * invSqrtL) *
                (γ.1 ℓ * Complex.exp (-Complex.I * (2 * Real.pi * (ℓ.val : ℝ) * τ * f s))) := by
              ring
          _ = _ := by rw [hSqDiv]
      have hNormLe :
          ((1 : ℝ) / (L : ℝ) ^ 2) *
            ucqpObjective (discreteSpectrumCorrelationMatrix L K τ M f)ᵀ 0 0 γ.1 ≤
            K ^ 2 * M sStar * (1 + (S : ℝ) ^ 2 * (C / (L : ℝ))) := by
        rw [normalized_ucqp_discreteSpectrum K τ M f γ.1]
        simp_rw [← hDotMatch]
        calc
          K ^ 2 * ∑ s : Fin S, M s * ‖star (u s) ⬝ᵥ x‖ ^ 2
            ≤ K ^ 2 * ∑ s : Fin S, M sStar * ‖star (u s) ⬝ᵥ x‖ ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hMMax s) (sq_nonneg _))
                (sq_nonneg K)
          _ = K ^ 2 * M sStar * ∑ s : Fin S, ‖star (u s) ⬝ᵥ x‖ ^ 2 := by rw [← Finset.mul_sum]; ring
          _ ≤ K ^ 2 * M sStar * (1 + (S : ℝ) ^ 2 * (C / (L : ℝ))) :=
              mul_le_mul_of_nonneg_left hBessel
                (mul_nonneg (sq_nonneg K) ((hMNonneg sStar).trans (hMMax sStar)))
      calc
        ucqpObjective (discreteSpectrumCorrelationMatrix L K τ M f)ᵀ 0 0 γ.1
          = (L : ℝ) ^ 2 * (((1 : ℝ) / (L : ℝ) ^ 2) *
              ucqpObjective (discreteSpectrumCorrelationMatrix L K τ M f)ᵀ 0 0 γ.1) := by field_simp
        _ ≤ (L : ℝ) ^ 2 * (K ^ 2 * M sStar * (1 + (S : ℝ) ^ 2 * (C / (L : ℝ)))) :=
            mul_le_mul_of_nonneg_left hNormLe (sq_nonneg _)
    calc
      ((1 : ℝ) / (L : ℝ) ^ 2) *
          ⨆ γ : {γ : Fin L → ℂ // IsUnimodular γ},
            ucqpObjective (discreteSpectrumCorrelationMatrix L K τ M f)ᵀ 0 0 γ.1
        ≤ ((1 : ℝ) / (L : ℝ) ^ 2) *
            ((L : ℝ) ^ 2 * (K ^ 2 * M sStar * (1 + (S : ℝ) ^ 2 * (C / (L : ℝ))))) :=
          mul_le_mul_of_nonneg_left hSupLe (by positivity)
      _ = K ^ 2 * M sStar * (1 + (S : ℝ) ^ 2 * (C / (L : ℝ))) := by field_simp

/-! ### Section IV-C3: Optimal Narrowband Frequency Search (`eq:NB_opt`) -/

/-- Optimal narrowband frequency predicate (`eq:NB_opt`): $f^* \in \mathcal{B}$ maximizes the
received power $P^{\mathrm{rx}}(\boldsymbol{\gamma}^{\mathrm{NB}}(f))$ over all narrowband
configurations parameterized by $f \in \mathcal{B}$. -/
@[expose] def IsOptimalNarrowbandFreq {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (τ : Fin L → ℝ) (fStar : ℝ) : Prop :=
  fStar ∈ B ∧ ∀ f ∈ B,
    receivedPowerFromGamma B H HBar G (narrowbandConfig τ f) ≤
      receivedPowerFromGamma B H HBar G (narrowbandConfig τ fStar)

theorem isOptimalNarrowbandFreq_def {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (τ : Fin L → ℝ) (fStar : ℝ) :
    IsOptimalNarrowbandFreq B H HBar G τ fStar =
      (fStar ∈ B ∧ ∀ f ∈ B,
        receivedPowerFromGamma B H HBar G (narrowbandConfig τ f) ≤
          receivedPowerFromGamma B H HBar G (narrowbandConfig τ fStar)) := rfl

@[simp, grind =]
theorem isOptimalNarrowbandFreq_iff {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (τ : Fin L → ℝ) (fStar : ℝ) :
    IsOptimalNarrowbandFreq B H HBar G τ fStar ↔
      (fStar ∈ B ∧ ∀ f ∈ B,
        receivedPowerFromGamma B H HBar G (narrowbandConfig τ f) ≤
          receivedPowerFromGamma B H HBar G (narrowbandConfig τ fStar)) := Iff.rfl

/-- Existence of an optimal narrowband frequency $f^* \in \mathcal{B}$ (`eq:NB_opt`) whenever
$\mathcal{B} \subseteq \mathbb{R}$ is nonempty and compact and $f \mapsto
P^{\mathrm{rx}}(\boldsymbol{\gamma}^{\mathrm{NB}}(f))$ is continuous on $\mathcal{B}$. -/
theorem exists_isOptimalNarrowbandFreq_of_isCompact {M₁ M₂ L : ℕ} {B : Set ℝ}
    (hBne : B.Nonempty) (hBcomp : IsCompact B)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (τ : Fin L → ℝ)
    (hCont : ContinuousOn
      (fun f ↦ receivedPowerFromGamma B H HBar G (narrowbandConfig τ f)) B) :
    ∃ fStar : ℝ, IsOptimalNarrowbandFreq B H HBar G τ fStar := by
  obtain ⟨fStar, hfStarMem, hfStarMax⟩ := hBcomp.exists_isMaxOn hBne hCont
  exact ⟨fStar, hfStarMem, fun f hf ↦ hfStarMax hf⟩

/-! ### Concrete Intended-Domain Joint Non-Vacuity Verification -/

/-- Concrete non-degenerate $M_1 = 2, M_2 = 2, L = 2$ wireless system witness
($\mathcal{B} = [295, 305]$, $f_0 = 300$, $B_w = 10$, $N_0 = 1$, $\mathbf{G}(f) = \mathbf{I}_2$,
$\mathbf{A}(f) = \mathbf{I}_2$, $\mathbf{K} = [1, 2]$, $\boldsymbol{\tau} = [0, 1/40]$)
jointly satisfying all hypotheses of Propositions 1–5 and optimal narrowband frequency search. -/
theorem exists_joint_nonvacuous_system_instance :
    ∃ (B : Set ℝ) (f0 Bw N₀ : ℝ)
      (G : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
      (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
      (K : Fin 2 → ℝ) (τ : Fin 2 → ℝ),
      B = Set.Icc (f0 - Bw / 2) (f0 + Bw / 2) ∧
      0 < Bw ∧ 0 < N₀ ∧
      (∀ f ∈ B, (G f).PosSemidef ∧ (G f).rank = 2) ∧
      (∀ ℓ : Fin 2, 0 < K ℓ) ∧
      Bw * delaySpread τ ≤ 1 / 2 ∧
      (∀ f ∈ B, ∀ θ : Fin 2 → ℝ,
        (receivedCovariance (channelMatrix (smallArrayPathMatrix K A τ) 0 f θ) (G f)).rank ≤ 2) ∧
      (0 < (A f0 * G f0 * (A f0)ᴴ).trace.re) ∧
      (∀ u ∈ Set.Icc (-Bw / 2) (Bw / 2),
        (A (f0 + (-u)) * G (f0 + (-u)) * (A (f0 + (-u)))ᴴ).trace.re =
          (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re) ∧
      IntervalIntegrable
        (fun u ↦ (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re)
        volume (-Bw / 2) (Bw / 2) ∧
      (∃ fStar : ℝ, IsOptimalNarrowbandFreq B (smallArrayPathMatrix K A τ) 0 G τ fStar) ∧
      (∃ (fDisc : Fin 2 → ℝ) (M : Fin 2 → ℝ) (sStar : Fin 2),
        (∀ s : Fin 2, 0 ≤ M s) ∧ (∀ s : Fin 2, M s ≤ M sStar) ∧
        (∀ s s' : Fin 2, s ≠ s' →
          Complex.exp (Complex.I * (2 * Real.pi * (1 / 40 : ℝ) * (fDisc s' - fDisc s))) ≠ 1)) := by
  let f0 : ℝ := 300
  let Bw : ℝ := 10
  let B : Set ℝ := Set.Icc (f0 - Bw / 2) (f0 + Bw / 2)
  let N₀ : ℝ := 1
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let K : Fin 2 → ℝ := ![1, 2]
  let τ : Fin 2 → ℝ := ![0, 1 / 40]
  have hBw : 0 < Bw := by norm_num [Bw]
  have hG : ∀ f ∈ B, (G f).PosSemidef := fun _ _ ↦ Matrix.PosSemidef.one
  have hTrace : ∀ u : ℝ, (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re = 2 := fun _ ↦ by
    simp [A, G]
  have hInt :
      IntervalIntegrable
        (fun u ↦ (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re)
        volume (-Bw / 2) (Bw / 2) := by
    simp_rw [hTrace]; exact intervalIntegrable_const
  refine ⟨B, f0, Bw, N₀, G, A, K, τ,
    rfl, hBw, by norm_num [N₀], ?_, ?_, ?_, ?_, ?_, ?_, hInt, ?_, ?_⟩
  · intro f _; exact ⟨Matrix.PosSemidef.one, by simp [G]⟩
  · intro ℓ; fin_cases ℓ <;> norm_num [K]
  · have hTauEq : τ = fun ℓ : Fin 2 ↦ (0 : ℝ) + (ℓ.val : ℝ) * (1 / 40 : ℝ) := by
      ext ℓ; fin_cases ℓ <;> norm_num [τ]
    rw [hTauEq, delaySpread_linearArray]; norm_num [Bw]
  · intro f _ θ; exact (rank_receivedCovariance_le _ _).trans (min_le_left 2 _)
  · simp [A, G]
  · intro u _; simp [hTrace]
  · refine exists_isOptimalNarrowbandFreq_of_isCompact (B := B)
      ⟨f0, by simp [B, f0, Bw]; norm_num⟩ isCompact_Icc _ _ _ _ ?_
    have hEq :
        (fun f ↦ receivedPowerFromGamma B (smallArrayPathMatrix K A τ) 0 G
          (narrowbandConfig τ f)) =
          fun f ↦ ucqpObjective
            (irsCorrelationMatrix B (smallArrayPathMatrix K A τ) G)ᵀ 0 0
            (narrowbandConfig τ f) := by
      ext f
      exact receivedPowerFromGamma_smallArray_eq_ucqp K A G τ f0 Bw hBw hG hInt _
    rw [hEq]
    have hCont :
        Continuous fun f : ℝ ↦
          ucqpObjective (irsCorrelationMatrix B (smallArrayPathMatrix K A τ) G)ᵀ 0 0
            (narrowbandConfig τ f) := by
      simp only [ucqpObjective_zero_multipath, dotProduct, Pi.star_apply, Matrix.mulVec,
        Matrix.transpose_apply, narrowbandConfig_apply]
      fun_prop
    exact hCont.continuousOn
  · refine ⟨![296, 304], ![2, 2], 0,
      fun s ↦ by fin_cases s <;> norm_num, fun s ↦ by fin_cases s <;> norm_num, ?_⟩
    intro s s' hne
    fin_cases s <;> fin_cases s' <;>
      first
      | exact (hne rfl).elim
      | (intro hExp
         rw [Complex.exp_eq_one_iff] at hExp
         obtain ⟨n, hn⟩ := hExp
         have hIm := congrArg Complex.im hn
         norm_num [Complex.mul_im, Complex.mul_re] at hIm
         have hVal : (n : ℝ) * 2 = 2 / 5 ∨ (n : ℝ) * 2 = -(2 / 5) := by
           first
           | exact Or.inl (mul_right_cancel₀ Real.pi_ne_zero (by linarith))
           | exact Or.inr (mul_right_cancel₀ Real.pi_ne_zero (by linarith))
         rcases hVal with h | h
         · have : n * 5 = 1 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
           omega
         · have : n * 5 = -1 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
           omega)

end Papers.arxiv_2401_05164
