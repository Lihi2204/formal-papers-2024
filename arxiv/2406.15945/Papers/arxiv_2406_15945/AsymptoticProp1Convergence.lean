module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v1), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15945.AsymptoticCrossTerms

/-!
# Transmit-Steering Asymptotics and End-to-End Proposition 1 CRB Convergence

This module establishes the large-$M$ cubic limit of the transmit-steering derivative norm, the
convergence of the exact transmit nuisance-projection factor $\Gamma_{\mathrm{I}}(\theta)$ to
`gammaAsympDerived`, and the end-to-end $M^4$-scaled asymptotic equivalence between the general
vectorized Cramér-Rao bound (`cramerRaoBoundGeneral` on `vecSignalMeanVec`) and the simplified
symmetric bound (`cramerRaoBoundProp1`) of Proposition 1 for all multi-sector configurations
$L \ge 2$.

## Main declarations

* `Papers.arxiv_2406_15945.tendsto_tx_deriv_norm_sq_div_cube`:
  Large-$M$ limit of the cubic-normalized transmit-steering derivative norm squared for $L \ge 2$.
* `Papers.arxiv_2406_15945.tendsto_gammaFactorExact_tx`:
  Large-$M$ convergence of `gammaFactorExact` on the periodic DFT transmit vector
  `txCodebookVec` to `gammaAsympDerived` for $L \ge 2$.
* `Papers.arxiv_2406_15945.tendsto_cramerRaoBound_symmetric_prop1`:
  End-to-end large-$M$ convergence of both $M^4 \cdot \mathrm{CRB}_{\mathrm{general}}(\theta)$
  and $M^4 \cdot \mathrm{CRB}_{\mathrm{Prop1}}(\theta)$ to the same positive limit `crbLim` and
  convergence of their ratio to $1$ for all $L \ge 2$.

## Source correspondence

* Section III.A (Proposition 1 `\label{prop1}`).
* Section III.B.
* Appendix A.1.
* Appendix A.2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open scoped Matrix ComplexConjugate

/-! ### Transmit-Steering Derivative Cubic Limit and $\Gamma_{\mathrm{I}}$ Convergence -/

/-- Large-$M$ cubic-normalized limit of the squared angular derivative norm of the periodic DFT
transmit vector `txCodebookVec` under half-space antenna support for $L \ge 2$. -/
theorem tendsto_tx_deriv_norm_sq_div_cube (P_tr : ℝ) (L : ℕ) (hL : 2 ≤ L) (hP : 0 < P_tr)
    (F dF : ℝ → ℕ → ℝ) (θ : ℝ)
    (hdF : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F t l) (dF θ l) θ)
    (h_supp : ∀ l ∈ Finset.Icc 1 L,
      (F θ l ≠ 0 ∨ dF θ l ≠ 0) → 0 < Real.cos (θ - sectorAngle L l)) :
    Filter.Tendsto
      (fun M : ℕ ↦ (∑ q : Fin (L * M),
        ‖deriv (fun t ↦ txCodebookVec L M (L * M) F
          (fun _ q' m ↦ periodicDftSignal P_tr L M q' m) t q) θ‖ ^ 2) / (M : ℝ) ^ 3)
      Filter.atTop
      (nhds (P_tr * ∑ l ∈ Finset.Icc 1 L, Real.pi ^ 2 * (F θ l) ^ 2 *
        (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
          sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2))) := by
  have h_pair : ∀ l₁ ∈ Finset.Icc 1 L, ∀ l₂ ∈ Finset.Icc 1 L,
      Filter.Tendsto (fun M : ℕ ↦ (∑ m : Fin M,
          star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
            deriv (fun t ↦ patternWeightedRxSector L M l₂ F t m) θ).re / (M : ℝ) ^ 3)
        Filter.atTop
        (nhds (if l₁ = l₂ then Real.pi ^ 2 * (F θ l₁) ^ 2 *
          (Real.cos (θ - sectorAngle L l₁) ^ 2 / 12 +
            sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l₁) ^ 2) else 0)) := by
    intro l₁ hl₁ l₂ hl₂
    by_cases heq : l₁ = l₂
    · subst heq; simp only [ite_true]
      set c_lead : ℝ := Real.pi ^ 2 * (F θ l₁) ^ 2 *
        (Real.cos (θ - sectorAngle L l₁) ^ 2 / 12 +
          sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l₁) ^ 2)
      set c_rem : ℝ := (dF θ l₁) ^ 2 -
        Real.pi ^ 2 / 12 * ((F θ l₁) ^ 2 * Real.cos (θ - sectorAngle L l₁) ^ 2)
      have hl : Filter.Tendsto (fun M : ℕ ↦ c_lead + c_rem * ((M : ℝ) ^ 2)⁻¹)
          Filter.atTop (nhds c_lead) := by
        simpa only [mul_zero, add_zero] using
          tendsto_const_nhds.add (tendsto_inv_natCast_sq_zero.const_mul c_rem)
      refine hl.congr' (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
      dsimp only
      simp_rw [star_mul_self_eq_norm_sq, ← Complex.ofReal_sum, Complex.ofReal_re,
        norm_deriv_patternWeightedRxSector_sq_eq L M l₁ F dF θ (hdF l₁ hl₁),
        Finset.sum_add_distrib, ← Finset.mul_sum, sum_norm_deriv_rxSteeringSector_sq,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [c_lead, c_rem]; field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]; ring
    · simp only [heq, ite_false]
      have hc := Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_cross_deriv_rx_mul_deriv_rx_div_cube L hL hl₁ hl₂ heq F dF θ hdF h_supp)
      rw [Complex.zero_re] at hc
      refine hc.congr' (Filter.eventually_atTop.mpr ⟨1, fun M _ ↦ ?_⟩)
      dsimp only [Function.comp_apply]
      rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
  have h_dbl := (tendsto_finset_sum_nat (Finset.Icc 1 L) fun l₁ hl₁ ↦
    tendsto_finset_sum_nat (Finset.Icc 1 L) fun l₂ hl₂ ↦ h_pair l₁ hl₁ l₂ hl₂).const_mul P_tr
  have h_diag : (∑ l₁ ∈ Finset.Icc 1 L, ∑ l₂ ∈ Finset.Icc 1 L, if l₁ = l₂ then
      Real.pi ^ 2 * (F θ l₁) ^ 2 * (Real.cos (θ - sectorAngle L l₁) ^ 2 / 12 +
        sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l₁) ^ 2) else 0) =
      ∑ l ∈ Finset.Icc 1 L, Real.pi ^ 2 * (F θ l) ^ 2 * (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
        sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2) :=
    Finset.sum_congr rfl fun l₁ hl₁ ↦ by simp [Finset.sum_ite_eq, hl₁]
  rw [h_diag] at h_dbl
  refine h_dbl.congr' (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
  dsimp only
  have h_q : ∀ q : Fin (L * M),
      deriv (fun t ↦ txCodebookVec L M (L * M) F
        (fun _ q' m ↦ periodicDftSignal P_tr L M q' m) t q) θ =
      ∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
        star (deriv (fun t ↦ patternWeightedTxSector L M l F t m) θ) *
          periodicDftSignal P_tr L M q m := fun q ↦ by
    rw [deriv_txCodebookVec L M (L * M) F dF _ θ hdF q]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp_rw [h_q]
  rw [periodicDftSignal_deriv_correl_eq_double_sum_re P_tr hP.le L M (by omega) (by omega) F θ,
    mul_div_assoc]; congr 1
  simp_rw [deriv_patternWeightedTxSector_eq_star, star_star, Complex.re_sum, div_eq_mul_inv,
    ← Finset.sum_mul]

/-- Large-$M$ asymptotic limit of the exact transmit nuisance-projection factor
`gammaFactorExact` on the periodic DFT transmit vector `txCodebookVec` toward
`gammaAsympDerived` for $L \ge 2$. -/
theorem tendsto_gammaFactorExact_tx (P_tr : ℝ) (L : ℕ) (hL : 2 ≤ L) (hP : 0 < P_tr)
    (F dF : ℝ → ℕ → ℝ) (θ : ℝ)
    (hdF : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F t l) (dF θ l) θ)
    (h_supp : ∀ l ∈ Finset.Icc 1 L,
      (F θ l ≠ 0 ∨ dF θ l ≠ 0) → 0 < Real.cos (θ - sectorAngle L l))
    (hF_pos : 0 < ∑ l ∈ Finset.Icc 1 L, (F θ l) ^ 2)
    (hD₀_pos : 0 < ∑ l ∈ Finset.Icc 1 L, (F θ l) ^ 2 *
      (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
        sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2)) :
    Filter.Tendsto
      (fun M : ℕ ↦ gammaFactorExact
        (txCodebookVec L M (L * M) F (fun _ q m ↦ periodicDftSignal P_tr L M q m) θ)
        (fun q ↦ deriv (fun t ↦ txCodebookVec L M (L * M) F
          (fun _ q' m ↦ periodicDftSignal P_tr L M q' m) t q) θ))
      Filter.atTop (nhds (gammaAsympDerived L F θ)) := by
  set S₀ : ℝ := ∑ l ∈ Finset.Icc 1 L, (F θ l) ^ 2
  set D₀ : ℝ := ∑ l ∈ Finset.Icc 1 L, (F θ l) ^ 2 *
    (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
      sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2)
  set R₀ : ℝ := ∑ l ∈ Finset.Icc 1 L, Real.pi ^ 2 * (F θ l) ^ 2 *
    (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
      sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2)
  set A₀ : ℝ := ∑ l ∈ Finset.Icc 1 L, dF θ l * F θ l
  set B₀ : ℝ := ∑ l ∈ Finset.Icc 1 L,
    (F θ l) ^ 2 * (sectorInradiusFactor L * Real.sin (θ - sectorAngle L l))
  have hR₀_eq : R₀ = Real.pi ^ 2 * D₀ := by
    dsimp [R₀, D₀]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  set tx := fun M : ℕ ↦ txCodebookVec L M (L * M) F (fun _ q m ↦ periodicDftSignal P_tr L M q m) θ
  set dtx := fun (M : ℕ) (q : Fin (L * M)) ↦ deriv (fun t ↦ txCodebookVec L M (L * M) F
    (fun _ q' m ↦ periodicDftSignal P_tr L M q' m) t q) θ
  have h_inner_tx :
      Filter.Tendsto (fun M : ℕ ↦ (∑ q : Fin (L * M), star (dtx M q) * tx M q) / ((M : ℝ) ^ 2 : ℂ))
        Filter.atTop (nhds ((P_tr : ℂ) * (Complex.I * ((Real.pi * B₀ : ℝ) : ℂ)))) := by
    have h_off :
        Filter.Tendsto (fun M : ℕ ↦ ∑ l₁ ∈ Finset.Icc 1 L, ∑ l₂ ∈ Finset.Icc 1 L,
            if l₁ = l₂ then (0 : ℂ)
            else (∑ m : Fin M, star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
              patternWeightedRxSector L M l₂ F θ m) / ((M : ℝ) ^ 2 : ℂ))
          Filter.atTop (nhds 0) := by
      have h_inner_sum : ∀ l₁ ∈ Finset.Icc 1 L, ∀ l₂ ∈ Finset.Icc 1 L,
          Filter.Tendsto (fun M : ℕ ↦ if l₁ = l₂ then (0 : ℂ)
            else (∑ m : Fin M, star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
              patternWeightedRxSector L M l₂ F θ m) / ((M : ℝ) ^ 2 : ℂ))
            Filter.atTop (nhds (0 : ℂ)) := fun l₁ hl₁ l₂ hl₂ ↦ by
        by_cases heq : l₁ = l₂
        · subst heq; simp only [ite_true]; exact tendsto_const_nhds
        · simp only [heq, ite_false]
          exact tendsto_cross_deriv_rx_mul_rx_div_sq L hL hl₁ hl₂ heq F dF θ hdF h_supp
      simpa using tendsto_finset_sum_nat (Finset.Icc 1 L) fun l₁ hl₁ ↦
        tendsto_finset_sum_nat (Finset.Icc 1 L) fun l₂ hl₂ ↦ h_inner_sum l₁ hl₁ l₂ hl₂
    have h_diag : Filter.Tendsto
        (fun M : ℕ ↦ ((A₀ * ((M : ℝ))⁻¹ : ℝ) : ℂ) + Complex.I * ((Real.pi * B₀ : ℝ) : ℂ))
        Filter.atTop (nhds (Complex.I * ((Real.pi * B₀ : ℝ) : ℂ))) := by
      have hi : Filter.Tendsto (fun M : ℕ ↦ A₀ * ((M : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_zero_of_norm_le_div_natCast |A₀| fun M hM ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ)),
            div_eq_mul_inv]
      have hi_c :
          Filter.Tendsto (fun M : ℕ ↦ ((A₀ * ((M : ℝ))⁻¹ : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hi
        rw [Complex.ofReal_zero] at hc
        exact hc
      simpa only [zero_add] using hi_c.add tendsto_const_nhds
    have h_tot := (h_diag.add h_off).const_mul (P_tr : ℂ)
    rw [add_zero] at h_tot
    refine h_tot.congr' (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
    dsimp only
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h_tx_q : ∀ q : Fin (L * M), tx M q = ∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
        star (patternWeightedTxSector L M l F θ m) * periodicDftSignal P_tr L M q m := fun q ↦ by
      dsimp [tx]; rw [txCodebookVec_def]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h_dtx_q : ∀ q : Fin (L * M), dtx M q = ∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
        star (deriv (fun t ↦ patternWeightedTxSector L M l F t m) θ) *
          periodicDftSignal P_tr L M q m := fun q ↦ by
      dsimp [dtx]; rw [deriv_txCodebookVec L M (L * M) F dF _ θ hdF q]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [h_tx_q, h_dtx_q]
    rw [sum_star_periodicDftSignal_correl_mul P_tr hP.le L M (by omega) (by omega), mul_div_assoc]
    congr 1
    have h_split :
        (∑ m : Fin M,
          (∑ l₁ ∈ Finset.Icc 1 L, deriv (fun t ↦ patternWeightedTxSector L M l₁ F t m) θ) *
            star (∑ l₂ ∈ Finset.Icc 1 L, patternWeightedTxSector L M l₂ F θ m)) =
        (∑ r : Fin L × Fin M,
          star (deriv (fun t ↦ patternWeightedRxSector L M (r.1.1 + 1) F t r.2) θ) *
            rxPatternVec L M F θ r) +
        ∑ l₁ ∈ Finset.Icc 1 L, ∑ l₂ ∈ Finset.Icc 1 L, if l₁ = l₂ then (0 : ℂ) else
          ∑ m : Fin M, star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
            patternWeightedRxSector L M l₂ F θ m := by
      simp_rw [deriv_patternWeightedTxSector_eq_star,
        patternWeightedTxSector_eq_star_patternWeightedRxSector, star_sum, star_star,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Fintype.sum_prod_type]
      simp_rw [rxPatternVec_def]
      rw [sum_fin_succ_eq_sum_Icc L (fun l ↦ ∑ m : Fin M,
        star (deriv (fun t ↦ patternWeightedRxSector L M l F t m) θ) *
          patternWeightedRxSector L M l F θ m), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
      have hi : ∀ l₂ ∈ Finset.Icc 1 L,
          (∑ m : Fin M, star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
              patternWeightedRxSector L M l₂ F θ m) =
          (if l₁ = l₂ then ∑ m : Fin M,
            star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
              patternWeightedRxSector L M l₁ F θ m else 0) +
          (if l₁ = l₂ then 0 else ∑ m : Fin M,
            star (deriv (fun t ↦ patternWeightedRxSector L M l₁ F t m) θ) *
              patternWeightedRxSector L M l₂ F θ m) := fun l₂ _ ↦ by
        by_cases h12 : l₁ = l₂ <;> simp [h12]
      rw [Finset.sum_congr rfl hi, Finset.sum_add_distrib, Finset.sum_ite_eq,
        ite_eq_left_iff.mpr (fun h ↦ absurd hl₁ h)]
    rw [h_split, sum_star_deriv_rxPatternVec_mul L M F dF θ hdF, add_div]
    congr 1
    · dsimp only [A₀, B₀]
      have hM_c : ((M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM_ne
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_sum, Complex.ofReal_sum]
      field_simp [hM_c]
      push_cast
      have h_b : (∑ x ∈ Finset.Icc 1 L, ((F θ x : ℂ) ^ 2 * (sectorInradiusFactor L : ℂ) *
          Complex.sin (θ - sectorAngle L x))) =
          ∑ x ∈ Finset.Icc 1 L, ((sectorInradiusFactor L : ℂ) * (F θ x : ℂ) ^ 2 *
          Complex.sin (θ - sectorAngle L x)) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h_b]; ring
    · simp_rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
      by_cases h12 : l₁ = l₂
      · simp [h12]
      · simp only [h12, ite_false]; exact (Finset.sum_div _ _ _).symm
  have h_nsq := h_inner_tx.norm.pow 2
  rw [show ‖(P_tr : ℂ) * (Complex.I * ((Real.pi * B₀ : ℝ) : ℂ))‖ ^ 2 =
    P_tr ^ 2 * Real.pi ^ 2 * B₀ ^ 2 by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hP.le, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring] at h_nsq
  have h_dtx := tendsto_tx_deriv_norm_sq_div_cube P_tr L hL hP F dF θ hdF h_supp
  have h_e := tendsto_probingPowerExact_div_M P_tr L hL F θ fun l hl h ↦ h_supp l hl (Or.inl h)
  have hR₀_pos : 0 < R₀ := by rw [hR₀_eq]; positivity
  have h_comb := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (h_nsq.div (h_dtx.mul h_e) (mul_pos (mul_pos hP hR₀_pos) (mul_pos hP hF_pos)).ne')
  have h_lim_eq : 1 - (P_tr ^ 2 * Real.pi ^ 2 * B₀ ^ 2) / ((P_tr * R₀) * (P_tr * S₀)) =
      gammaAsympDerived L F θ := by
    rw [gammaAsympDerived_def, hR₀_eq]; dsimp only [S₀, D₀, B₀]
    field_simp [hP.ne', pow_ne_zero 2 Real.pi_ne_zero, hF_pos.ne', hD₀_pos.ne']
    congr 1; simp only [mul_assoc, mul_left_comm]
  rw [← h_lim_eq]
  refine h_comb.congr' (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
  simp only [Pi.div_apply]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have h_tx_norm : (∑ q : Fin (L * M), ‖tx M q‖ ^ 2) = probingPowerExact P_tr L M F θ := by
    have hq : ∀ q : Fin (L * M), tx M q = ∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
        star (patternWeightedTxSector L M l F θ m) * periodicDftSignal P_tr L M q m := fun q ↦ by
      dsimp [tx]; rw [txCodebookVec_def]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [hq]; exact periodicDftSignal_probingPower_eq P_tr hP.le L M (by omega) (by omega) F θ
  rw [gammaFactorExact_def, h_tx_norm]; congr 1
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, div_pow]
  set Z_sq : ℝ := ‖∑ q : Fin (L * M), star (dtx M q) * tx M q‖ ^ 2
  set dT_sq : ℝ := ∑ q : Fin (L * M), ‖dtx M q‖ ^ 2
  set T_sq : ℝ := probingPowerExact P_tr L M F θ
  calc (Z_sq / ((M : ℝ) ^ 2) ^ 2) / ((dT_sq / (M : ℝ) ^ 3) * (T_sq / (M : ℝ)))
      = ((Z_sq / ((M : ℝ) ^ 2) ^ 2) * (M : ℝ) ^ 4) /
          (((dT_sq / (M : ℝ) ^ 3) * (T_sq / (M : ℝ))) * (M : ℝ) ^ 4) := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 4 hM_ne)]
    _ = Z_sq / (dT_sq * T_sq) := by congr 1 <;> field_simp [hM_ne]

/-! ### End-to-End Proposition 1 CRB Convergence -/

/-- Large-$M$ asymptotic equivalence and common $M^4$-scaled limit of the general vectorized CRB on
`vecSignalMeanVec` and the simplified symmetric CRB `cramerRaoBoundProp1` under the periodic DFT
codebook and half-space antenna radiation pattern for all $L \ge 2$. -/
theorem tendsto_cramerRaoBound_symmetric_prop1 (σ_sq P_tr : ℝ) (α : ℂ) (L : ℕ)
    (hL : 2 ≤ L) (hP : 0 < P_tr) (hσ : 0 < σ_sq) (hα : α ≠ 0)
    (F dF : ℝ → ℕ → ℝ) (θ : ℝ)
    (hdF : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F t l) (dF θ l) θ)
    (h_supp : ∀ l ∈ Finset.Icc 1 L,
      (F θ l ≠ 0 ∨ dF θ l ≠ 0) → 0 < Real.cos (θ - sectorAngle L l))
    (hF_pos : 0 < ∑ l ∈ Finset.Icc 1 L, (F θ l) ^ 2)
    (hΓ_pos : 0 < gammaAsympDerived L F θ) :
    let crbLim :=
      (σ_sq / (4 * ‖α‖ ^ 2 * gammaAsympDerived L F θ)) *
        ((P_tr * ∑ l ∈ Finset.Icc 1 L, (F θ l) ^ 2) *
          (∑ l ∈ Finset.Icc 1 L,
            Real.pi ^ 2 * (F θ l) ^ 2 *
              (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
                sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2)))⁻¹
    0 < crbLim ∧
      Filter.Tendsto
        (fun M : ℕ ↦ (M : ℝ) ^ 4 * cramerRaoBoundGeneral σ_sq α
          (vecSignalMeanVec L M M (L * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr L M q m) θ)
          (fun p ↦ deriv (fun t ↦ vecSignalMeanVec L M M (L * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr L M q m) t p) θ))
        Filter.atTop (nhds crbLim) ∧
      Filter.Tendsto
        (fun M : ℕ ↦ (M : ℝ) ^ 4 * cramerRaoBoundProp1 σ_sq α
          (gammaAsympDerived L F θ) (probingPowerExact P_tr L M F θ)
          (angleRateSqExact L M F θ))
        Filter.atTop (nhds crbLim) ∧
      Filter.Tendsto
        (fun M : ℕ ↦
          cramerRaoBoundGeneral σ_sq α
            (vecSignalMeanVec L M M (L * M) F F
              (fun _ q m ↦ periodicDftSignal P_tr L M q m) θ)
            (fun p ↦ deriv (fun t ↦ vecSignalMeanVec L M M (L * M) F F
              (fun _ q m ↦ periodicDftSignal P_tr L M q m) t p) θ) /
          cramerRaoBoundProp1 σ_sq α (gammaAsympDerived L F θ)
            (probingPowerExact P_tr L M F θ) (angleRateSqExact L M F θ))
        Filter.atTop (nhds 1) := by
  intro crbLim
  set S₀ : ℝ := ∑ l ∈ Finset.Icc 1 L, (F θ l) ^ 2
  set D₀ : ℝ := ∑ l ∈ Finset.Icc 1 L, (F θ l) ^ 2 *
    (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
      sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2)
  set R₀ : ℝ := ∑ l ∈ Finset.Icc 1 L, Real.pi ^ 2 * (F θ l) ^ 2 *
    (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
      sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2)
  have hD₀_pos : 0 < D₀ := by
    obtain ⟨l₀, hl₀, hFl₀_sq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hF_pos.ne'
    have hFl₀ : F θ l₀ ≠ 0 := fun h ↦ hFl₀_sq (by rw [h, zero_pow (by decide)])
    have hc₀ : 0 < Real.cos (θ - sectorAngle L l₀) := h_supp l₀ hl₀ (Or.inl hFl₀)
    have h_term_pos : 0 < (F θ l₀) ^ 2 *
        (Real.cos (θ - sectorAngle L l₀) ^ 2 / 12 +
          sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l₀) ^ 2) :=
      mul_pos (sq_pos_of_ne_zero hFl₀) (add_pos_of_pos_of_nonneg (by positivity) (by positivity))
    have h_le : (F θ l₀) ^ 2 *
        (Real.cos (θ - sectorAngle L l₀) ^ 2 / 12 +
          sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l₀) ^ 2) ≤ D₀ :=
      Finset.single_le_sum (f := fun l ↦ (F θ l) ^ 2 *
        (Real.cos (θ - sectorAngle L l) ^ 2 / 12 +
          sectorInradiusFactor L ^ 2 * Real.sin (θ - sectorAngle L l) ^ 2))
        (fun l _ ↦ mul_nonneg (sq_nonneg _) (by positivity)) hl₀
    exact lt_of_lt_of_le h_term_pos h_le
  have hR₀_pos : 0 < R₀ := by
    have : R₀ = Real.pi ^ 2 * D₀ := by
      dsimp [R₀, D₀]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this]; positivity
  have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
  have hcrb_pos : 0 < crbLim := by dsimp [crbLim, S₀, R₀]; positivity
  have h_e := tendsto_probingPowerExact_div_M P_tr L hL F θ fun l hl h ↦ h_supp l hl (Or.inl h)
  have h_r := tendsto_angleRateSqExact_div_cube L F dF θ hdF
  have h_dtx := tendsto_tx_deriv_norm_sq_div_cube P_tr L hL hP F dF θ hdF h_supp
  have h_grx : Filter.Tendsto (fun M : ℕ ↦ gammaFactorExact (rxPatternVec L M F θ)
      (fun r ↦ deriv (fun t ↦ rxPatternVec L M F t r) θ))
      Filter.atTop (nhds (gammaAsympDerived L F θ)) :=
    tendsto_gammaFactorExact_rx L hL F dF θ hdF (mul_pos hF_pos hD₀_pos)
  have h_gtx := tendsto_gammaFactorExact_tx P_tr L hL hP F dF θ hdF h_supp hF_pos hD₀_pos
  have h_prop1 :
      Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) ^ 4 * cramerRaoBoundProp1 σ_sq α
          (gammaAsympDerived L F θ) (probingPowerExact P_tr L M F θ) (angleRateSqExact L M F θ))
        Filter.atTop (nhds crbLim) := by
    refine (((h_e.mul h_r).inv₀ (mul_pos (mul_pos hP hF_pos) hR₀_pos).ne').const_mul
      (σ_sq / (4 * ‖α‖ ^ 2 * gammaAsympDerived L F θ))).congr'
      (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
    dsimp only; rw [cramerRaoBoundProp1_def]
    field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]
  have h_gen :
      Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) ^ 4 * cramerRaoBoundGeneral σ_sq α
          (vecSignalMeanVec L M M (L * M) F F (fun _ q m ↦ periodicDftSignal P_tr L M q m) θ)
          (fun p ↦ deriv (fun t ↦ vecSignalMeanVec L M M (L * M) F F
            (fun _ q m ↦ periodicDftSignal P_tr L M q m) t p) θ))
        Filter.atTop (nhds crbLim) := by
    set tx := fun M : ℕ ↦ txCodebookVec L M (L * M) F (fun _ q m ↦ periodicDftSignal P_tr L M q m) θ
    set dtx := fun (M : ℕ) (q : Fin (L * M)) ↦ deriv (fun t ↦ txCodebookVec L M (L * M) F
      (fun _ q' m ↦ periodicDftSignal P_tr L M q' m) t q) θ
    have h_rx_n : ∀ M : ℕ, (∑ r : Fin L × Fin M, ‖rxPatternVec L M F θ r‖ ^ 2) =
        S₀ * (M : ℝ) := fun M ↦ by
      rw [Fintype.sum_prod_type]; simp_rw [rxPatternVec_def]
      rw [sum_fin_succ_eq_sum_Icc L (fun l ↦ ∑ m : Fin M,
        ‖patternWeightedRxSector L M l F θ m‖ ^ 2),
        sum_norm_patternWeightedRxSector_sq, ← Finset.sum_mul]
    have h_drx_n : ∀ M : ℕ, (∑ r : Fin L × Fin M, ‖deriv (fun t ↦ rxPatternVec L M F t r) θ‖ ^ 2) =
        angleRateSqExact L M F θ := fun M ↦ by
      rw [Fintype.sum_prod_type, angleRateSqExact_def]; simp_rw [rxPatternVec_def]
      exact sum_fin_succ_eq_sum_Icc L
        (fun l ↦ ∑ m : Fin M, ‖deriv (fun t ↦ patternWeightedRxSector L M l F t m) θ‖ ^ 2)
    have h_rx_lim : Filter.Tendsto
        (fun M : ℕ ↦ (∑ r : Fin L × Fin M, ‖rxPatternVec L M F θ r‖ ^ 2) / (M : ℝ))
        Filter.atTop (nhds S₀) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ by
        dsimp only; rw [h_rx_n M]; field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]⟩)
    set I_lim : ℝ := P_tr * R₀ * S₀ * gammaAsympDerived L F θ +
      P_tr * S₀ * R₀ * gammaAsympDerived L F θ
    have h_inv := (((((h_dtx.mul h_rx_lim).mul h_gtx).add ((h_e.mul h_r).mul h_grx)).inv₀
      (by dsimp [I_lim]; positivity : I_lim ≠ 0))).const_mul (σ_sq / (2 * ‖α‖ ^ 2))
    have h_veq : (σ_sq / (2 * ‖α‖ ^ 2)) * I_lim⁻¹ = crbLim := by
      have h_c : crbLim = (σ_sq / (4 * ‖α‖ ^ 2 * gammaAsympDerived L F θ)) *
          ((P_tr * S₀) * R₀)⁻¹ := rfl
      rw [h_c, show I_lim = (2 * gammaAsympDerived L F θ) * ((P_tr * S₀) * R₀) by
        dsimp [I_lim]; ring, mul_inv]
      field_simp [hα_pos.ne', hΓ_pos.ne']; ring
    rw [h_veq] at h_inv
    refine h_inv.congr' ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩,
      h_e.eventually (lt_mem_nhds (mul_pos hP hF_pos)),
      h_dtx.eventually (lt_mem_nhds (mul_pos hP hR₀_pos)),
      h_r.eventually (lt_mem_nhds hR₀_pos)] with M hM he_p hdtx_p hdrx_p
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    have h_txn : (∑ q : Fin (L * M), ‖tx M q‖ ^ 2) = probingPowerExact P_tr L M F θ := by
      have hq : ∀ q : Fin (L * M), tx M q = ∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
          star (patternWeightedTxSector L M l F θ m) * periodicDftSignal P_tr L M q m := fun q ↦ by
        dsimp [tx]; rw [txCodebookVec_def]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simp_rw [hq]; exact periodicDftSignal_probingPower_eq P_tr hP.le L M (by omega) (by omega) F θ
    have htx_pos : 0 < ∑ q : Fin (L * M), ‖tx M q‖ ^ 2 := by
      rw [h_txn]; exact (div_pos_iff_of_pos_right hM_pos).mp he_p
    have hrx_pos : 0 < ∑ r : Fin L × Fin M, ‖rxPatternVec L M F θ r‖ ^ 2 := by
      rw [h_rx_n M]; exact mul_pos hF_pos hM_pos
    have hdtx_pos : 0 < ∑ q : Fin (L * M), ‖dtx M q‖ ^ 2 :=
      (div_pos_iff_of_pos_right (pow_pos hM_pos 3)).mp hdtx_p
    have hdrx_pos : 0 < ∑ r : Fin L × Fin M, ‖deriv (fun t ↦ rxPatternVec L M F t r) θ‖ ^ 2 := by
      rw [h_drx_n M]; exact (div_pos_iff_of_pos_right (pow_pos hM_pos 3)).mp hdrx_p
    rw [cramerRaoBoundGeneral_vecSignalMeanVec_eq σ_sq α L M M (L * M) F dF F dF
      (fun _ q m ↦ periodicDftSignal P_tr L M q m) θ hdF hdF
      htx_pos hrx_pos hdtx_pos.ne' hdrx_pos.ne']
    change _ = (M : ℝ) ^ 4 * ((σ_sq / (2 * ‖α‖ ^ 2)) *
      ((∑ q : Fin (L * M), ‖dtx M q‖ ^ 2) * (∑ r : Fin L × Fin M, ‖rxPatternVec L M F θ r‖ ^ 2) *
          gammaFactorExact (tx M) (dtx M) +
        (∑ q : Fin (L * M), ‖tx M q‖ ^ 2) *
          (∑ r : Fin L × Fin M, ‖deriv (fun t ↦ rxPatternVec L M F t r) θ‖ ^ 2) *
          gammaFactorExact (rxPatternVec L M F θ)
            (fun r ↦ deriv (fun t ↦ rxPatternVec L M F t r) θ))⁻¹)
    rw [h_txn, h_drx_n M]
    set g_tx := gammaFactorExact (tx M) (dtx M)
    set g_rx := gammaFactorExact (rxPatternVec L M F θ)
      (fun r ↦ deriv (fun t ↦ rxPatternVec L M F t r) θ)
    set dT := ∑ q : Fin (L * M), ‖dtx M q‖ ^ 2
    set RX := ∑ r : Fin L × Fin M, ‖rxPatternVec L M F θ r‖ ^ 2
    set eM := probingPowerExact P_tr L M F θ
    set rM := angleRateSqExact L M F θ
    rw [show dT / (M : ℝ) ^ 3 * (RX / (M : ℝ)) * g_tx + eM / (M : ℝ) * (rM / (M : ℝ) ^ 3) * g_rx =
      (dT * RX * g_tx + eM * rM * g_rx) / (M : ℝ) ^ 4 by field_simp [hM_ne], inv_div]
    field_simp [hM_ne]
  have h_ratio := h_gen.div h_prop1 hcrb_pos.ne'
  rw [div_self hcrb_pos.ne'] at h_ratio
  refine ⟨hcrb_pos, h_gen, h_prop1, h_ratio.congr' (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)⟩
  dsimp only
  exact mul_div_mul_left _ _ (pow_ne_zero 4 (Nat.cast_ne_zero.mpr (by omega)))

end Papers.arxiv_2406_15945
