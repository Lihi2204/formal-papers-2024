module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Narendra Kumar, Lok Nath Kannaujiya, and Amit K. Verma, "Uniform Haar Wavelet Solutions for
Fractional Regular beta-Singular BVPs Modeling Human Head Heat Conduction under Febrifuge Effects",
arXiv:2408.10212 (v1), https://arxiv.org/abs/2408.10212. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2408_10212.Defs

/-!
# Higher-Order Caputo Derivative of Haar Ansätze and Volterra–Haar Equivalence

Formalizes the $\alpha$-order Caputo derivative evaluation (`\eqref{P3_3_2}`) and Volterra–Haar
representation theorem (`\eqref{P3_3_3}`–`\eqref{P3_3_5}`) from Section 3 of
Kumar, Kannaujiya, and Verma (`arXiv:2408.10212v1`):

- Exact evaluation of $D^\alpha y_M(x)$ away from dyadic jump points
  (`caputoDerivCeil_alpha_haarApproxSol`) and at every collocation point $\eta_{cl}$
  (`caputoDerivCeil_alpha_haarApproxSol_collocation`).
- **Volterra–Haar representation theorem** (`eq_haarApproxSol_of_caputoDerivCeil_eq`): any $AC^2$
  solution $y$ satisfying `P.HasBoundaryCond y` and
  $D^\alpha y(t) = \sum_{\varrho = 1}^{2 M} a_\varrho h_\varrho(t)$ a.e. on $(0, 1)$ coincides with
  `haarApproxSol P J a` everywhere on $[0, 1]$.

## Main declarations

- `Papers.arxiv_2408_10212.caputoDerivCeil_alpha_haarApproxSol`,
  `Papers.arxiv_2408_10212.caputoDerivCeil_alpha_haarApproxSol_collocation`
- `Papers.arxiv_2408_10212.eq_haarApproxSol_of_caputoDerivCeil_eq`

## Source correspondence

- `LN3.tex`: Section 3 (`\eqref{P3_3_2}`, `\eqref{P3_3_3}`,
  `\eqref{P3_3_3_1}`, `\eqref{P3_3_4}`, `\eqref{P3_3_5}`)

## Formalization Notes

None for this derivation (we make the standard implicit assumption $\mathbf{d} \neq 0$ in
`\eqref{P3_3_5}` explicit).
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2408_10212

private lemma uniformHaar_fun_eq_haar1D (J ϱ : ℕ) (hϱ : 1 ≤ ϱ) :
    uniformHaar J ϱ = haar1D (toHaar1DPair ϱ).1 (toHaar1DPair ϱ).2 :=
  funext (uniformHaar_eq_haar1D_toPair hϱ)

private lemma contDiffAt_posRpow_of_ne {ν c t : ℝ} (hν : 0 < ν) (ht : t ≠ c) :
    ContDiffAt ℝ 2 (posRpow ν c) t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    exact posRpow_of_le hν.ne' (mem_Iio.mp hs).le
  · have hd : ContDiffAt ℝ 2 (fun s : ℝ ↦ (s - c) ^ ν) t :=
      (Real.contDiffAt_rpow_const_of_ne (p := ν) (sub_pos.mpr hgt).ne').comp t
        (contDiffAt_id.sub contDiffAt_const)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    exact posRpow_of_ge ν (mem_Ioi.mp hs).le

private lemma riemannLiouvilleIntegral_haar1D_zero_fun (α : ℝ) (hα : 0 < α) (p : ℕ) :
    riemannLiouvilleIntegral α 0 (haar1D 0 p) =
      fun x ↦ (posRpow α 0 x - posRpow α 1 x) / Real.Gamma (α + 1) :=
  funext (riemannLiouvilleIntegral_haar1D_zero hα p)

private lemma riemannLiouvilleIntegral_haar1D_succ_fun (α : ℝ) (hα : 0 < α) (j p : ℕ) :
    riemannLiouvilleIntegral α 0 (haar1D (j + 1) p) = fun x ↦
      (posRpow α ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) x -
        2 * posRpow α ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))) x +
        posRpow α ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))) x) /
      Real.Gamma (α + 1) :=
  funext (riemannLiouvilleIntegral_haar1D_succ hα j p)

private lemma contDiffAt_riemannLiouvilleIntegral_haar1D {α : ℝ} (hα : 1 < α)
    (s p : ℕ) {t : ℝ} (ht : t ∉ haar1DJumps s p) :
    ContDiffAt ℝ 2 (riemannLiouvilleIntegral α 0 (haar1D s p)) t := by
  have hα0 : 0 < α := by linarith
  cases s with
  | zero =>
    rw [haar1DJumps_zero, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    rw [riemannLiouvilleIntegral_haar1D_zero_fun α hα0 p]
    exact ((contDiffAt_posRpow_of_ne hα0 ht.1).sub
      (contDiffAt_posRpow_of_ne hα0 ht.2)).div_const _
  | succ j =>
    rw [haar1DJumps_succ, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or, not_or] at ht
    rw [riemannLiouvilleIntegral_haar1D_succ_fun α hα0 j p]
    exact (((contDiffAt_posRpow_of_ne hα0 ht.1).sub
      (contDiffAt_const.mul (contDiffAt_posRpow_of_ne hα0 ht.2.1))).add
      (contDiffAt_posRpow_of_ne hα0 ht.2.2)).div_const _

private lemma integrableOn_mul_of_continuousOn_Icc_local {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : IntegrableOn g (Set.Ioo a b))
    (hg_nn : ∀ s ∈ Set.Ioo a b, 0 ≤ g s) :
    IntegrableOn (fun s ↦ f s * g s) (Set.Ioo a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hg.const_mul M).mono'
    (((hf.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn s hs), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM s (Set.Ioo_subset_Icc_self hs)) (hg_nn s hs)

private lemma riemannLiouvilleIntegrable_singPow {μ ν c t : ℝ} (hμ : 0 < μ) (hν : -1 < ν)
    (hc : 0 ≤ c) :
    RiemannLiouvilleIntegrable μ 0 (fun s : ℝ ↦ if c < s then (s - c) ^ ν else 0) t := by
  rcases le_or_gt t c with hle | hlt
  · rw [riemannLiouvilleIntegrable_iff]
    refine (integrableOn_zero (μ := volume) (s := Set.Ioo 0 t)).congr_fun ?_ measurableSet_Ioo
    intro s hs
    simp [not_lt.mpr (hs.2.le.trans hle)]
  · rw [riemannLiouvilleIntegrable_iff, ← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← Set.Ioc_union_Ioc_eq_Ioc hc hlt.le]
    let m : ℝ := (c + t) / 2
    have hcm : c < m := by dsimp only [m]; linarith
    have hmt : m < t := by dsimp only [m]; linarith
    have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
    have h0c : IntegrableOn (fun s ↦ ((t - s) ^ (μ - 1) / Real.Gamma μ) •
        (if c < s then (s - c) ^ ν else 0)) (Set.Ioc 0 c) :=
      (integrableOn_zero (μ := volume) (s := Set.Ioc 0 c)).congr_fun
        (fun s hs ↦ by simp [not_lt.mpr hs.2]) measurableSet_Ioc
    have hleft : IntegrableOn (fun s ↦ ((t - s) ^ (μ - 1) / Real.Gamma μ) •
        (if c < s then (s - c) ^ ν else 0)) (Set.Ioc c m) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      have hpow : IntegrableOn (fun s : ℝ ↦ (s - c) ^ ν) (Set.Ioo c m) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hcm.le).mp (by
          simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow' hν
            (a := (0 : ℝ)) (b := m - c)).comp_sub_right c)
      have hcontL : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (μ - 1) / Real.Gamma μ)
          (Set.Icc c m) :=
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun s hs ↦ Or.inl (by dsimp only [Pi.sub_apply, id]; linarith [hs.2])).div_const _
      refine (integrableOn_mul_of_continuousOn_Icc_local hcontL hpow
        fun s hs ↦ Real.rpow_nonneg (sub_pos.mpr hs.1).le _).congr_fun
        (fun s hs ↦ by simp only [smul_eq_mul, hs.1, ↓reduceIte]) measurableSet_Ioo
    have hright : IntegrableOn (fun s ↦ ((t - s) ^ (μ - 1) / Real.Gamma μ) •
        (if c < s then (s - c) ^ ν else 0)) (Set.Ioc m t) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      have hcontR : ContinuousOn (fun s : ℝ ↦ (s - c) ^ ν) (Set.Icc m t) :=
        ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
          fun s hs ↦ Or.inl (by linarith [hs.1])
      have hint_sub : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (μ - 1)) volume m t := by
        simpa [sub_self] using
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < μ - 1)
            (a := (0 : ℝ)) (b := t - m)).comp_sub_left t).symm
      have hrhs : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (μ - 1) / Real.Gamma μ) (Set.Ioo m t) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hmt.le).mp hint_sub).div_const _
      refine (integrableOn_mul_of_continuousOn_Icc_local hcontR hrhs
        fun s hs ↦ div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le).congr_fun
        (fun s hs ↦ by simp only [smul_eq_mul, hcm.trans hs.1, ↓reduceIte]; ring) measurableSet_Ioo
    exact h0c.union ((Set.Ioc_union_Ioc_eq_Ioc hcm.le hmt.le) ▸ hleft.union hright)

private lemma iteratedDeriv_two_posRpow_of_ne {α c t : ℝ} (hα : 1 < α) (ht : t ≠ c) :
    iteratedDeriv 2 (posRpow α c) t =
      if c < t then α * (α - 1) * (t - c) ^ (α - 2) else 0 := by
  have hα0 : 0 < α := by linarith
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · simp only [not_lt.mpr hlt.le, ↓reduceIte]
    have hev : posRpow α c =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact posRpow_of_le hα0.ne' (mem_Iio.mp hs).le
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_const, ite_eq_right (by decide)]
  · simp only [hgt, ↓reduceIte]
    have hev : posRpow α c =ᶠ[𝓝 t] fun s ↦ (s - c) ^ α := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact posRpow_of_ge α (mem_Ioi.mp hs).le
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_sub_rpow 2 α hgt, Finset.prod_range_succ,
      Finset.prod_range_one, Nat.cast_zero, Nat.cast_one, sub_zero, Nat.cast_ofNat]

private lemma riemannLiouvilleIntegrable_iteratedDeriv_two_haar1D {α : ℝ} (hα1 : 1 < α)
    (hα2 : α < 2) (s p : ℕ) (x : ℝ) :
    RiemannLiouvilleIntegrable (2 - α) 0
      (iteratedDeriv 2 (riemannLiouvilleIntegral α 0 (haar1D s p))) x := by
  have h2α : 0 < 2 - α := sub_pos.mpr hα2
  have hα2' : -1 < α - 2 := by linarith
  have hterm (c : ℝ) (hc : 0 ≤ c) :
      RiemannLiouvilleIntegrable (2 - α) 0
        (fun t ↦ if c < t then α * (α - 1) * (t - c) ^ (α - 2) else 0) x :=
    ((riemannLiouvilleIntegrable_singPow h2α hα2' hc).smul (α * (α - 1))).congr_fun
      (fun t _ ↦ by
        dsimp only [Pi.smul_apply, smul_eq_mul]
        by_cases hct : c < t <;> simp [hct]) measurableSet_Ioo
  have hα0 : 0 < α := by linarith
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 x)), t ∉ haar1DJumps s p := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]; simp only [not_not]
    cases s with
    | zero =>
      rw [haar1DJumps_zero]
      exact ((Set.finite_singleton _).insert _).measure_zero volume
    | succ j =>
      rw [haar1DJumps_succ]
      exact (((Set.finite_singleton _).insert _).insert _).measure_zero volume
  let singTerm (c t : ℝ) : ℝ := if c < t then α * (α - 1) * (t - c) ^ (α - 2) else 0
  cases s with
  | zero =>
    have hint : RiemannLiouvilleIntegrable (2 - α) 0
        ((Real.Gamma (α + 1))⁻¹ • (singTerm 0 - singTerm 1)) x :=
      ((hterm 0 le_rfl).sub (hterm 1 zero_le_one)).smul _
    rw [riemannLiouvilleIntegrable_iff] at hint ⊢
    refine hint.congr ?_
    filter_upwards [hae] with t ht
    rw [haar1DJumps_zero, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    congr 1
    rw [riemannLiouvilleIntegral_haar1D_zero_fun α hα0 p]
    have hd0 := contDiffAt_posRpow_of_ne hα0 ht.1
    have hd1 := contDiffAt_posRpow_of_ne hα0 ht.2
    rw [show (fun y ↦ (posRpow α 0 y - posRpow α 1 y) / Real.Gamma (α + 1)) =
        (Real.Gamma (α + 1))⁻¹ • (posRpow α 0 - posRpow α 1) from
      funext fun y ↦ by simp [div_eq_inv_mul],
      iteratedDeriv_const_smul_field, iteratedDeriv_sub hd0 hd1,
      iteratedDeriv_two_posRpow_of_ne hα1 ht.1,
      iteratedDeriv_two_posRpow_of_ne hα1 ht.2]
    rfl
  | succ j =>
    have hδ : (0 : ℝ) ≤ (2 : ℝ) ^ (-((j : ℤ) + 1)) := zpow_nonneg zero_le_two _
    let u₁ : ℝ := (2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))
    let u₂ : ℝ := (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))
    let u₃ : ℝ := (2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))
    have hint : RiemannLiouvilleIntegrable (2 - α) 0
        ((Real.Gamma (α + 1))⁻¹ •
          ((singTerm u₁ - (2 : ℝ) • singTerm u₂) + singTerm u₃)) x :=
      (((hterm u₁ (mul_nonneg (by positivity) hδ)).sub
        ((hterm u₂ (mul_nonneg (by positivity) hδ)).smul 2)).add
        (hterm u₃ (mul_nonneg (by positivity) hδ))).smul _
    rw [riemannLiouvilleIntegrable_iff] at hint ⊢
    refine hint.congr ?_
    filter_upwards [hae] with t ht
    rw [haar1DJumps_succ, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or, not_or] at ht
    congr 1
    rw [riemannLiouvilleIntegral_haar1D_succ_fun α hα0 j p]
    have hd1 : ContDiffAt ℝ 2 (posRpow α u₁) t := contDiffAt_posRpow_of_ne hα0 ht.1
    have hd2 : ContDiffAt ℝ 2 (posRpow α u₂) t := contDiffAt_posRpow_of_ne hα0 ht.2.1
    have hd3 : ContDiffAt ℝ 2 (posRpow α u₃) t := contDiffAt_posRpow_of_ne hα0 ht.2.2
    have h2 : ContDiffAt ℝ 2 ((2 : ℝ) • posRpow α u₂) t := hd2.const_smul (2 : ℝ)
    have h12 : ContDiffAt ℝ 2 (posRpow α u₁ - (2 : ℝ) • posRpow α u₂) t := hd1.sub h2
    rw [show (fun y ↦ (posRpow α u₁ y - 2 * posRpow α u₂ y + posRpow α u₃ y) /
          Real.Gamma (α + 1)) =
        (Real.Gamma (α + 1))⁻¹ • ((posRpow α u₁ - (2 : ℝ) • posRpow α u₂) + posRpow α u₃) from
      funext fun y ↦ by simp [div_eq_inv_mul],
      iteratedDeriv_const_smul_field,
      iteratedDeriv_add h12 hd3,
      iteratedDeriv_sub hd1 h2,
      iteratedDeriv_const_smul_field,
      iteratedDeriv_two_posRpow_of_ne hα1 ht.1,
      iteratedDeriv_two_posRpow_of_ne hα1 ht.2.1,
      iteratedDeriv_two_posRpow_of_ne hα1 ht.2.2]
    rfl

private lemma caputoDerivCeil_affine_eq_zero {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (m c x : ℝ) :
    caputoDerivCeil α 0 (fun t : ℝ ↦ m * t + c) x = 0 := by
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ m * t + c) = 0 := by
    ext t
    have hd1 : deriv (fun y : ℝ ↦ m * y + c) = fun _ ↦ m := by
      ext y
      exact (((hasDerivAt_id' y).const_mul m).add_const c).deriv.trans (by ring)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const']
    rfl
  rcases eq_or_lt_of_le hα2 with rfl | hα_lt
  · rw [caputoDerivCeil_two, hd2, Pi.zero_apply]
  · rw [caputoDerivCeil_eq_caputoDerivOrder (n := 2) (by norm_num; linarith)
        (by norm_num; linarith), caputoDerivOrder_def, Nat.cast_ofNat, hd2,
      riemannLiouvilleIntegral_zero]

/-- Exact Caputo fractional derivative of order $\alpha \in (1, 2]$ of `haarApproxSol` away from
dyadic jump points:
$D^\alpha y_M(x) = \sum_{\varrho = 1}^{2 M} a_\varrho h_\varrho(x)$. -/
theorem caputoDerivCeil_alpha_haarApproxSol {P : BetaSingularBVP} (hα1 : 1 < P.alpha)
    (hα2 : P.alpha ≤ 2) (J : ℕ) (a : Fin (2 * haarM J) → ℝ) {x : ℝ}
    (hx : ∀ i : Fin (2 * haarM J),
      x ∉ haar1DJumps (toHaar1DPair (i.1 + 1)).1 (toHaar1DPair (i.1 + 1)).2) :
    caputoDerivCeil P.alpha 0 (haarApproxSol P J a) x =
      ∑ i : Fin (2 * haarM J), a i * uniformHaar J (i.1 + 1) x := by
  obtain ⟨C, hC⟩ := haarApproxSol_constPart_split P J a
  have hfun : haarApproxSol P J a =
      (fun t ↦ ∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) t) +
      (fun t ↦ P.bcA * t + C) := funext fun t ↦ by rw [Pi.add_apply, hC t]; ring
  let term (i : Fin (2 * haarM J)) (t : ℝ) : ℝ :=
    a i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) t
  have hcd_term_at : ∀ i : Fin (2 * haarM J), ∀ {t : ℝ},
      t ∉ haar1DJumps (toHaar1DPair (i.1 + 1)).1 (toHaar1DPair (i.1 + 1)).2 →
      ContDiffAt ℝ 2 (term i) t := fun i t ht ↦ by
    dsimp only [term]
    rw [uniformHaar_fun_eq_haar1D J (i.1 + 1) (by omega)]
    exact contDiffAt_const.mul (contDiffAt_riemannLiouvilleIntegral_haar1D hα1 _ _ ht)
  have hcd_sum_x : ContDiffAt ℝ 2 (fun t ↦ ∑ i : Fin (2 * haarM J), term i t) x :=
    ContDiffAt.sum fun i _ ↦ hcd_term_at i (hx i)
  have hcd_lin_x : ContDiffAt ℝ 2 (fun t : ℝ ↦ P.bcA * t + C) x :=
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
  rw [hfun]
  rcases eq_or_lt_of_le hα2 with hαeq | hα_lt
  · have hlin2 : iteratedDeriv 2 (fun t : ℝ ↦ P.bcA * t + C) x = 0 := by
      have h0 := caputoDerivCeil_affine_eq_zero (α := 2) one_lt_two le_rfl P.bcA C x
      rwa [caputoDerivCeil_two] at h0
    have hce : caputoDerivCeil P.alpha 0
          ((fun t ↦ ∑ i : Fin (2 * haarM J), term i t) + fun t ↦ P.bcA * t + C) x =
        iteratedDeriv 2
          ((fun t ↦ ∑ i : Fin (2 * haarM J), term i t) + fun t ↦ P.bcA * t + C) x := by
      rw [hαeq, caputoDerivCeil_two]
    rw [hce, iteratedDeriv_add hcd_sum_x hcd_lin_x, hlin2, add_zero,
      iteratedDeriv_fun_sum fun i _ ↦ hcd_term_at i (hx i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [term]
    rw [hαeq, show (fun t ↦ a i * riemannLiouvilleIntegral 2 0 (uniformHaar J (i.1 + 1)) t) =
        a i • riemannLiouvilleIntegral 2 0 (uniformHaar J (i.1 + 1)) from rfl,
      iteratedDeriv_const_smul_field, smul_eq_mul,
      uniformHaar_fun_eq_haar1D J (i.1 + 1) (by omega),
      iteratedDeriv_two_riemannLiouvilleIntegral_haar1D _ _ (hx i)]
  · rw [caputoDerivCeil_eq_caputoDerivOrder (n := 2) (by norm_num; linarith)
        (by norm_num; linarith), caputoDerivOrder_def, Nat.cast_ofNat]
    have hae : ∀ᵐ t ∂volume,
        ∀ i : Fin (2 * haarM J),
          t ∉ haar1DJumps (toHaar1DPair (i.1 + 1)).1 (toHaar1DPair (i.1 + 1)).2 := by
      rw [ae_all_iff]
      intro i
      rw [ae_iff]; simp only [not_not]
      cases (toHaar1DPair (i.1 + 1)).1 with
      | zero =>
        rw [haar1DJumps_zero]
        exact ((Set.finite_singleton _).insert _).measure_zero volume
      | succ j =>
        rw [haar1DJumps_succ]
        exact (((Set.finite_singleton _).insert _).insert _).measure_zero volume
    have hcongr : riemannLiouvilleIntegral (2 - P.alpha) 0
          (iteratedDeriv 2 ((fun t ↦ ∑ i : Fin (2 * haarM J), term i t) +
            fun t ↦ P.bcA * t + C)) x =
        riemannLiouvilleIntegral (2 - P.alpha) 0
          (fun t ↦ ∑ i : Fin (2 * haarM J), iteratedDeriv 2 (term i) t) x := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [hae] with t ht _
      have hcd_sum_t : ContDiffAt ℝ 2 (fun u ↦ ∑ i : Fin (2 * haarM J), term i u) t :=
        ContDiffAt.sum fun i _ ↦ hcd_term_at i (ht i)
      have hcd_lin_t : ContDiffAt ℝ 2 (fun u : ℝ ↦ P.bcA * u + C) t :=
        (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
      have hlin2 : iteratedDeriv 2 (fun u : ℝ ↦ P.bcA * u + C) t = 0 := by
        have h0 := caputoDerivCeil_affine_eq_zero (α := 2) one_lt_two le_rfl P.bcA C t
        rwa [caputoDerivCeil_two] at h0
      rw [iteratedDeriv_add hcd_sum_t hcd_lin_t, hlin2, add_zero,
        iteratedDeriv_fun_sum fun i _ ↦ hcd_term_at i (ht i)]
    have h2α : 0 < 2 - P.alpha := sub_pos.mpr hα_lt
    have hint_term : ∀ i : Fin (2 * haarM J),
        RiemannLiouvilleIntegrable (2 - P.alpha) 0 (iteratedDeriv 2 (term i)) x := fun i ↦ by
      have hfn : iteratedDeriv 2 (term i) =
          a i • iteratedDeriv 2 (riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1))) :=
        funext fun t ↦ by
          dsimp only [term, Pi.smul_apply, smul_eq_mul]
          exact iteratedDeriv_const_smul_field (a i) _
      rw [hfn, uniformHaar_fun_eq_haar1D J (i.1 + 1) (by omega)]
      exact (riemannLiouvilleIntegrable_iteratedDeriv_two_haar1D hα1 hα_lt _ _ x).smul (a i)
    have hsum_int : ∀ s : Finset (Fin (2 * haarM J)),
        RiemannLiouvilleIntegrable (2 - P.alpha) 0
          (fun t ↦ ∑ i ∈ s, iteratedDeriv 2 (term i) t) x ∧
        riemannLiouvilleIntegral (2 - P.alpha) 0
          (fun t ↦ ∑ i ∈ s, iteratedDeriv 2 (term i) t) x =
          ∑ i ∈ s, riemannLiouvilleIntegral (2 - P.alpha) 0 (iteratedDeriv 2 (term i)) x := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨riemannLiouvilleIntegrable_zero _ _ _, riemannLiouvilleIntegral_zero _ _ _⟩
      | @insert i s hi ih =>
        have hfn : (fun t ↦ ∑ j ∈ insert i s, iteratedDeriv 2 (term j) t) =
            iteratedDeriv 2 (term i) + fun t ↦ ∑ j ∈ s, iteratedDeriv 2 (term j) t :=
          funext fun t ↦ by rw [Finset.sum_insert hi, Pi.add_apply]
        rw [hfn, Finset.sum_insert hi]
        exact ⟨(hint_term i).add ih.1,
          by rw [riemannLiouvilleIntegral_add (hint_term i) ih.1, ih.2]⟩
    rw [hcongr, (hsum_int Finset.univ).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfn : iteratedDeriv 2 (term i) =
        a i • iteratedDeriv 2 (riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1))) :=
      funext fun t ↦ by
        dsimp only [term, Pi.smul_apply, smul_eq_mul]
        exact iteratedDeriv_const_smul_field (a i) _
    rw [hfn, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      uniformHaar_fun_eq_haar1D J (i.1 + 1) (by omega),
      riemannLiouvilleIntegral_haar1D_second_deriv_recovery hα1 hα_lt _ _ (hx i)]

/-- Corollary of `caputoDerivCeil_alpha_haarApproxSol` at every collocation point $\eta_{cl}$
(`collocationPoint J (j.1 + 1)`): $D^\alpha y_M(\eta_{cl}) = \sum_{\varrho = 1}^{2 M} a_\varrho
H(\varrho, cl)$. -/
theorem caputoDerivCeil_alpha_haarApproxSol_collocation {P : BetaSingularBVP} (hα1 : 1 < P.alpha)
    (hα2 : P.alpha ≤ 2) (J : ℕ) (a : Fin (2 * haarM J) → ℝ) (j : Fin (2 * haarM J)) :
    caputoDerivCeil P.alpha 0 (haarApproxSol P J a) (collocationPoint J (j.1 + 1)) =
      ∑ i : Fin (2 * haarM J), a i * haarMatrix J i j := by
  rw [caputoDerivCeil_alpha_haarApproxSol hα1 hα2 J a]
  · simp [haarMatrix_apply]
  · intro i
    have hpair := toHaar1DPair_mem_haar1DFinset (J := J) (ϱ := i.1 + 1) (by omega)
    rw [mem_haar1DFinset_iff] at hpair
    exact collocationPoint_notMem_haar1DJumps (by omega) (by omega) hpair.1

/-- **Volterra–Haar representation theorem**: if $y$ satisfies `P.HasBoundaryCond y` (with
$1 < \alpha \le 2$, $\mathbf{d} \neq 0$), admits an integrable second-order Taylor remainder $g$ on
$(0, 1)$ matching $y''$ a.e. on $(0, 1)$ (i.e. $y \in AC^2([0, 1])$), and satisfies
$D^\alpha y(t) = \sum_{\varrho = 1}^{2 M} a_\varrho h_\varrho(t)$ almost everywhere on $(0, 1)$,
then $y(x) = \mathrm{haarApproxSol}\, P\, J\, a\, x$ for every $x \in [0, 1]$. -/
theorem eq_haarApproxSol_of_caputoDerivCeil_eq {P : BetaSingularBVP} (hα1 : 1 < P.alpha)
    (hα2 : P.alpha ≤ 2) (hd : P.bcD ≠ 0) (J : ℕ) {y g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Ioo 0 1))
    (hyg : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 1)), iteratedDeriv 2 y t = g t)
    (htaylor : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      y z = y 0 + z * derivWithin y (Set.Icc 0 1) 0 + riemannLiouvilleIntegral 2 0 g z)
    (htaylor1 : derivWithin y (Set.Icc 0 1) 1 =
      derivWithin y (Set.Icc 0 1) 0 + riemannLiouvilleIntegral 1 0 g 1)
    (hbc : P.HasBoundaryCond y) {a : Fin (2 * haarM J) → ℝ}
    (heq : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 1)),
      caputoDerivCeil P.alpha 0 y t = ∑ i : Fin (2 * haarM J), a i * uniformHaar J (i.1 + 1) t)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    y x = haarApproxSol P J a x := by
  have hα0 : 0 < P.alpha := by linarith
  have hα1' : 0 < P.alpha - 1 := by linarith
  have hceil : Nat.ceil P.alpha = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    exact ⟨by norm_num; exact hα1, by norm_num; exact hα2⟩
  rw [BetaSingularBVP.hasBoundaryCond_iff] at hbc
  have hlin_int (υ : ℝ) (hυ : 0 < υ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
      riemannLiouvilleIntegral υ 0 (caputoDerivCeil P.alpha 0 y) z =
        ∑ i : Fin (2 * haarM J),
          a i * riemannLiouvilleIntegral υ 0 (uniformHaar J (i.1 + 1)) z := by
    have hsub : Set.Ioo (0 : ℝ) z ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right hz.2
    have heq_z : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) z →
        caputoDerivCeil P.alpha 0 y t =
          ∑ i : Fin (2 * haarM J), a i * uniformHaar J (i.1 + 1) t :=
      (ae_restrict_iff' measurableSet_Ioo).mp (ae_restrict_of_ae_restrict_of_subset hsub heq)
    have hcongr : riemannLiouvilleIntegral υ 0 (caputoDerivCeil P.alpha 0 y) z =
        riemannLiouvilleIntegral υ 0
          (fun t ↦ ∑ i : Fin (2 * haarM J), a i * uniformHaar J (i.1 + 1) t) z := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [heq_z] with t ht htz
      rw [ht htz]
    have hint : ∀ i : Fin (2 * haarM J),
        RiemannLiouvilleIntegrable υ 0 (a i • uniformHaar J (i.1 + 1)) z := fun i ↦ by
      rw [uniformHaar_fun_eq_haar1D J (i.1 + 1) (by omega)]
      refine (riemannLiouvilleIntegrable_iff.mpr ?_).smul (a i)
      have hG : 0 < Real.Gamma υ := Real.Gamma_pos_of_pos hυ
      have hdom : IntegrableOn (fun t : ℝ ↦ (z - t) ^ (υ - 1) / Real.Gamma υ) (Set.Ioo 0 z) := by
        have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (υ - 1)) volume 0 (z - 0) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have h1 : IntervalIntegrable (fun t : ℝ ↦ (z - t) ^ (υ - 1)) volume 0 z := by
          simpa [sub_self] using (h0.comp_sub_left z).symm
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hz.1).mp h1).div_const _
      refine hdom.mono' ((((measurable_const.sub measurable_id).pow_const _).div_const _).smul
        (measurable_haar1D _ _)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _) hG.le)]
      exact mul_le_of_le_one_right
        (div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _) hG.le)
        (abs_haar1D_le_one _ _ t)
    have hsum : ∀ s : Finset (Fin (2 * haarM J)),
        RiemannLiouvilleIntegrable υ 0
          (fun t ↦ ∑ i ∈ s, a i * uniformHaar J (i.1 + 1) t) z ∧
        riemannLiouvilleIntegral υ 0
          (fun t ↦ ∑ i ∈ s, a i * uniformHaar J (i.1 + 1) t) z =
          ∑ i ∈ s, a i * riemannLiouvilleIntegral υ 0 (uniformHaar J (i.1 + 1)) z := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨riemannLiouvilleIntegrable_zero _ _ _, riemannLiouvilleIntegral_zero _ _ _⟩
      | @insert i s hi ih =>
        have hfn : (fun t ↦ ∑ j ∈ insert i s, a j * uniformHaar J (j.1 + 1) t) =
            (a i • uniformHaar J (i.1 + 1)) +
              (fun t ↦ ∑ j ∈ s, a j * uniformHaar J (j.1 + 1) t) :=
          funext fun t ↦ by rw [Finset.sum_insert hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hfn, Finset.sum_insert hi]
        exact ⟨(hint i).add ih.1,
          by rw [riemannLiouvilleIntegral_add (hint i) ih.1,
            riemannLiouvilleIntegral_const_smul, smul_eq_mul, ih.2]⟩
    rw [hcongr, (hsum Finset.univ).2]
  have hy_rep : ∀ {z : ℝ}, z ∈ Set.Icc (0 : ℝ) 1 →
      y z = (∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) z) +
        P.bcA * z + y 0 := fun {z} hz ↦ by
    let c : ℕ → ℝ := fun k ↦ match k with
      | 0 => y 0
      | 1 => derivWithin y (Set.Icc 0 1) 0
      | _ => 0
    have hsub : Set.Ioo (0 : ℝ) z ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right hz.2
    have hg_z : IntegrableOn g (Set.Ioo 0 z) := hg_int.mono_set hsub
    have hyg_z : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 z)),
        iteratedDeriv (Nat.ceil P.alpha) y t = g t := by
      rw [hceil]
      exact ae_restrict_of_ae_restrict_of_subset hsub hyg
    have htay_z : y z =
        (∑ k ∈ Finset.range (Nat.ceil P.alpha), (z ^ k / (k.factorial : ℝ)) * c k) +
          riemannLiouvilleIntegral (Nat.ceil P.alpha : ℝ) 0 g z := by
      rw [hceil, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [c, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
        div_one, one_mul, Nat.cast_ofNat]
      rw [htaylor z hz]
    have hinv := rlIntegral_caputoDeriv_of_taylor_remainder hα0 hz.1 hg_z hyg_z htay_z
    rw [hceil, Finset.sum_range_succ, Finset.sum_range_one] at hinv
    simp only [c, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      div_one, one_mul, hbc.1] at hinv
    rw [hlin_int P.alpha hα0 hz] at hinv
    linarith
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hy1 := hy_rep h1
  have hy'1 : derivWithin y (Set.Icc 0 1) 1 =
      (∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) 1) + P.bcA := by
    have hsub1 : riemannLiouvilleIntegral (P.alpha - 1) 0 (caputoDerivCeil P.alpha 0 y) 1 =
        riemannLiouvilleIntegral 1 0 g 1 := by
      rcases eq_or_lt_of_le hα2 with hαeq | hα_lt
      · rw [hαeq, show (2 : ℝ) - 1 = 1 by norm_num,
          riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hyg] with t ht hto
        rw [caputoDerivCeil_two, ht hto]
      · have hcongr : riemannLiouvilleIntegral (P.alpha - 1) 0 (caputoDerivCeil P.alpha 0 y) 1 =
            riemannLiouvilleIntegral (P.alpha - 1) 0
              (riemannLiouvilleIntegral (2 - P.alpha) 0 g) 1 := by
          refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
          rw [caputoDerivCeil_eq_caputoDerivOrder (n := 2) (by norm_num; linarith)
              (by norm_num; linarith), caputoDerivOrder_def, Nat.cast_ofNat,
            riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
          have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right ht.2.le
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
            (ae_restrict_of_ae_restrict_of_subset hsub hyg)] with s hs hso
          rw [hs hso]
        rw [hcongr,
          riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn hα1'
            (sub_pos.mpr hα_lt) (by linarith) zero_le_one hg_int,
          show (P.alpha - 1) + (2 - P.alpha) = 1 by ring]
    rw [hlin_int (P.alpha - 1) hα1' h1] at hsub1
    rw [htaylor1, hbc.1, ← hsub1]
    ring
  have hy0 : y 0 =
      -(P.bcC / P.bcD) * (∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) 1) -
      (∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1) +
      bcOffset P := by
    have hbc2 := hbc.2
    rw [hy1, hy'1, mul_one] at hbc2
    rw [bcOffset_def]
    field_simp [hd] at hbc2 ⊢
    linarith
  rw [hy_rep hx, hy0, haarApproxSol_def]
  have hsplit : ∀ i : Fin (2 * haarM J),
      a i * (riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) x -
        (P.bcC / P.bcD) * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) 1 -
        riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1) =
      a i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) x -
      (P.bcC / P.bcD) * (a i * riemannLiouvilleIntegral (P.alpha - 1) 0
        (uniformHaar J (i.1 + 1)) 1) -
      a i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1 := fun i ↦ by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end Papers.arxiv_2408_10212
