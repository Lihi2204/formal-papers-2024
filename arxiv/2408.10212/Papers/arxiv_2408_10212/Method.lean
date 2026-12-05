module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Narendra Kumar, Lok Nath Kannaujiya, and Amit K. Verma, "Uniform Haar Wavelet Solutions for
Fractional Regular beta-Singular BVPs Modeling Human Head Heat Conduction under Febrifuge Effects",
arXiv:2408.10212 (v1), https://arxiv.org/abs/2408.10212. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2408_10212.Volterra
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Volterra Witness, Collocation Linear System $T V = B$, and UFHWCM Algorithm

Formalizes the Volterra non-vacuity witness for `eq_haarApproxSol_of_caputoDerivCeil_eq` and the
matrix collocation system and iterative solver (Steps 1–6) from Section 3 of
Kumar, Kannaujiya, and Verma (`arXiv:2408.10212v1`):

- **Joint non-vacuity witness** (`haarApproxSol_eq_taylor`): every Haar ansatz `haarApproxSol P J a`
  satisfies all $AC^2$ Taylor-remainder, integrability, boundary-condition, and a.e.
  Caputo-derivative hypotheses of `eq_haarApproxSol_of_caputoDerivCeil_eq`.
- **Collocation system $T V = B$** (`collocationMatrix`, `collocationRHS`) and exact equivalence
  with quasilinearized collocation (`mulVec_collocationMatrix_eq_collocationRHS_iff`).
- **UFHWCM algorithm** (`ufhwcmStep`, `ufhwcmIter`, `ufhwcmStep_isQuasilinearizedAt`).

## Main declarations

- `Papers.arxiv_2408_10212.haarApproxSol_eq_taylor`
- `Papers.arxiv_2408_10212.collocationMatrix`, `Papers.arxiv_2408_10212.collocationRHS`,
  `Papers.arxiv_2408_10212.mulVec_collocationMatrix_eq_collocationRHS_iff`
- `Papers.arxiv_2408_10212.ufhwcmStep`, `Papers.arxiv_2408_10212.ufhwcmIter`,
  `Papers.arxiv_2408_10212.ufhwcmStep_isQuasilinearizedAt`

## Source correspondence

- `LN3.tex`: Section 3 (`\label{P3_Method}`, Steps 1–6)

## Formalization Notes

None for these constructions (we make the standard implicit assumption $\mathbf{d} \neq 0$ in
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

private lemma integrableOn_singPow_Ioo {α c : ℝ} (hα1 : 1 < α) (hc : 0 ≤ c) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ if c < t then α * (α - 1) * (t - c) ^ (α - 2) else 0)
      (Set.Ioo 0 x) := by
  rcases le_or_gt x c with hle | hlt
  · exact (integrableOn_zero (μ := volume) (s := Set.Ioo 0 x)).congr_fun
      (fun t ht ↦ by simp [not_lt.mpr (ht.2.le.trans hle)]) measurableSet_Ioo
  · rw [← integrableOn_Ioc_iff_integrableOn_Ioo, ← Set.Ioc_union_Ioc_eq_Ioc hc hlt.le]
    have h0c : IntegrableOn (fun t : ℝ ↦ if c < t then α * (α - 1) * (t - c) ^ (α - 2) else 0)
        (Set.Ioc 0 c) :=
      (integrableOn_zero (μ := volume) (s := Set.Ioc 0 c)).congr_fun
        (fun t ht ↦ by simp [not_lt.mpr ht.2]) measurableSet_Ioc
    have hcx : IntegrableOn (fun t : ℝ ↦ if c < t then α * (α - 1) * (t - c) ^ (α - 2) else 0)
        (Set.Ioc c x) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      have hpow : IntegrableOn (fun t : ℝ ↦ (t - c) ^ (α - 2)) (Set.Ioo c x) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp (by
          simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
            (by linarith : -1 < α - 2) (a := (0 : ℝ)) (b := x - c)).comp_sub_right c)
      have hmul : IntegrableOn (fun t : ℝ ↦ (α * (α - 1)) * (t - c) ^ (α - 2)) (Set.Ioo c x) :=
        Integrable.const_mul hpow (α * (α - 1))
      refine hmul.congr_fun (fun t ht ↦ by simp [ht.1, mul_assoc]) measurableSet_Ioo
    exact h0c.union hcx

private lemma riemannLiouvilleIntegral_one_posRpow_sing {α c t : ℝ} (hα1 : 1 < α) (hc : 0 ≤ c) :
    riemannLiouvilleIntegral 1 0
        (fun s : ℝ ↦ if c < s then α * (α - 1) * (s - c) ^ (α - 2) else 0) t =
      α * posRpow (α - 1) c t := by
  have hα0 : 0 < α := by linarith
  have hα1' : 0 < α - 1 := by linarith
  have hfun : (fun s : ℝ ↦ if c < s then α * (α - 1) * (s - c) ^ (α - 2) else 0) =
      (α * (α - 1)) • (fun s : ℝ ↦ if c < s then (s - c) ^ (α - 2) else 0) :=
    funext fun s ↦ by by_cases h : c < s <;> simp [h, mul_assoc]
  have hGα : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.Gamma_add_one hα1'.ne']
  rw [hfun, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_posRpow one_pos (by linarith : -1 < α - 2) hc
      (by linarith : 0 < 1 + (α - 2)) t,
    show α - 2 + 1 = α - 1 by ring, show (1 : ℝ) + (α - 2) + 1 = α by ring,
    show (1 : ℝ) + (α - 2) = α - 1 by ring, hGα]
  have hG : 0 < Real.Gamma (α - 1) := Real.Gamma_pos_of_pos hα1'
  field_simp [hG.ne', hα1'.ne']

private lemma riemannLiouvilleIntegral_two_posRpow_sing {α c t : ℝ} (hα1 : 1 < α) (hc : 0 ≤ c) :
    riemannLiouvilleIntegral 2 0
        (fun s : ℝ ↦ if c < s then α * (α - 1) * (s - c) ^ (α - 2) else 0) t =
      posRpow α c t := by
  have hα0 : 0 < α := by linarith
  have hα1' : 0 < α - 1 := by linarith
  have hfun : (fun s : ℝ ↦ if c < s then α * (α - 1) * (s - c) ^ (α - 2) else 0) =
      (α * (α - 1)) • (fun s : ℝ ↦ if c < s then (s - c) ^ (α - 2) else 0) :=
    funext fun s ↦ by by_cases h : c < s <;> simp [h, mul_assoc]
  rw [hfun, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_posRpow (by norm_num) (by linarith : -1 < α - 2) hc
      (by linarith : 0 < 2 + (α - 2)) t,
    show α - 2 + 1 = α - 1 by ring, show (2 : ℝ) + (α - 2) + 1 = α + 1 by ring,
    show (2 : ℝ) + (α - 2) = α by ring]
  have hG1 : 0 < Real.Gamma (α - 1) := Real.Gamma_pos_of_pos hα1'
  have hGα : Real.Gamma (α + 1) = α * (α - 1) * Real.Gamma (α - 1) := by
    rw [Real.Gamma_add_one hα0.ne', show α = (α - 1) + 1 by ring,
      Real.Gamma_add_one hα1'.ne', show α - 1 + 1 = α by ring]
    ring
  rw [hGα]
  field_simp [hG1.ne', hα0.ne', hα1'.ne']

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

/-- Joint non-vacuity witness for `eq_haarApproxSol_of_caputoDerivCeil_eq`: for every `P` with
$1 < \alpha \le 2$ and $\mathbf{d} \neq 0$, every level `J : ℕ`, and every coefficient vector
`a : Fin (2 * haarM J) → ℝ`, `y := haarApproxSol P J a` and `g := iteratedDeriv 2 y` satisfy
all $AC^2$ Taylor-remainder, integrability, boundary-condition, and a.e. Caputo-derivative
hypotheses of `eq_haarApproxSol_of_caputoDerivCeil_eq`. -/
theorem haarApproxSol_eq_taylor {P : BetaSingularBVP} (hα1 : 1 < P.alpha) (hα2 : P.alpha ≤ 2)
    (hd : P.bcD ≠ 0) (J : ℕ) (a : Fin (2 * haarM J) → ℝ) :
    let y := haarApproxSol P J a
    let g := iteratedDeriv 2 y
    IntegrableOn g (Set.Ioo 0 1) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 1)), iteratedDeriv 2 y t = g t) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1,
        y z = y 0 + z * derivWithin y (Set.Icc 0 1) 0 + riemannLiouvilleIntegral 2 0 g z) ∧
      (derivWithin y (Set.Icc 0 1) 1 =
        derivWithin y (Set.Icc 0 1) 0 + riemannLiouvilleIntegral 1 0 g 1) ∧
      P.HasBoundaryCond y ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 1)),
        caputoDerivCeil P.alpha 0 y t =
          ∑ i : Fin (2 * haarM J), a i * uniformHaar J (i.1 + 1) t) := by
  intro y g
  have hα0 : 0 < P.alpha := by linarith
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
  obtain ⟨C, hC⟩ := haarApproxSol_constPart_split P J a
  let term (i : Fin (2 * haarM J)) (t : ℝ) : ℝ :=
    a i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) t
  have hfun : y = (fun t ↦ ∑ i : Fin (2 * haarM J), term i t) + (fun t ↦ P.bcA * t + C) :=
    funext fun t ↦ by dsimp only [y, term, Pi.add_apply]; rw [hC t]; ring
  have hcd_term_at : ∀ i : Fin (2 * haarM J), ∀ {t : ℝ},
      t ∉ haar1DJumps (toHaar1DPair (i.1 + 1)).1 (toHaar1DPair (i.1 + 1)).2 →
      ContDiffAt ℝ 2 (term i) t := fun i t ht ↦ by
    dsimp only [term]
    rw [uniformHaar_fun_eq_haar1D J (i.1 + 1) (by omega)]
    exact contDiffAt_const.mul (contDiffAt_riemannLiouvilleIntegral_haar1D hα1 _ _ ht)
  let singTerm (c t : ℝ) : ℝ :=
    if c < t then P.alpha * (P.alpha - 1) * (t - c) ^ (P.alpha - 2) else 0
  let sfun (q : ℕ × ℕ) (t : ℝ) : ℝ :=
    (Real.Gamma (P.alpha + 1))⁻¹ * match q with
    | (0, _) => singTerm 0 t - singTerm 1 t
    | (j + 1, p) =>
        singTerm ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t -
          2 * singTerm ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t +
          singTerm ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t
  have hterm_id2 : ∀ i : Fin (2 * haarM J), ∀ {t : ℝ},
      t ∉ haar1DJumps (toHaar1DPair (i.1 + 1)).1 (toHaar1DPair (i.1 + 1)).2 →
      iteratedDeriv 2 (term i) t = a i * sfun (toHaar1DPair (i.1 + 1)) t := by
    intro i t ht
    have ht_eq : term i = a i • riemannLiouvilleIntegral P.alpha 0
        (haar1D (toHaar1DPair (i.1 + 1)).1 (toHaar1DPair (i.1 + 1)).2) := funext fun u ↦ by
      dsimp only [term, Pi.smul_apply, smul_eq_mul]
      rw [uniformHaar_fun_eq_haar1D J (i.1 + 1) (by omega)]
    rw [ht_eq, iteratedDeriv_const_smul_field, smul_eq_mul]
    congr 1
    dsimp only [sfun]
    cases hpair : toHaar1DPair (i.1 + 1) with
    | mk s p =>
      cases s with
      | zero =>
        rw [hpair, haar1DJumps_zero, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
        rw [riemannLiouvilleIntegral_haar1D_zero_fun P.alpha hα0 p,
          show (fun u ↦ (posRpow P.alpha 0 u - posRpow P.alpha 1 u) / Real.Gamma (P.alpha + 1)) =
            (Real.Gamma (P.alpha + 1))⁻¹ • (posRpow P.alpha 0 - posRpow P.alpha 1) from
            funext fun u ↦ by simp [div_eq_inv_mul],
          iteratedDeriv_const_smul_field, smul_eq_mul,
          iteratedDeriv_sub (contDiffAt_posRpow_of_ne hα0 ht.1) (contDiffAt_posRpow_of_ne hα0 ht.2),
          iteratedDeriv_two_posRpow_of_ne hα1 ht.1, iteratedDeriv_two_posRpow_of_ne hα1 ht.2]
      | succ j =>
        rw [hpair, haar1DJumps_succ, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          not_or, not_or] at ht
        dsimp only at ht ⊢
        have h1 : ContDiffAt ℝ 2
            (posRpow P.alpha ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1)))) t :=
          contDiffAt_posRpow_of_ne hα0 ht.1
        have h2 : ContDiffAt ℝ 2
            ((2 : ℝ) • posRpow P.alpha ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)))) t :=
          (contDiffAt_posRpow_of_ne hα0 ht.2.1).const_smul (2 : ℝ)
        have h3 : ContDiffAt ℝ 2
            (posRpow P.alpha ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1)))) t :=
          contDiffAt_posRpow_of_ne hα0 ht.2.2
        have hp_rw : (fun u ↦ (posRpow P.alpha ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) u -
              2 * posRpow P.alpha ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))) u +
              posRpow P.alpha ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))) u) /
              Real.Gamma (P.alpha + 1)) =
            (Real.Gamma (P.alpha + 1))⁻¹ •
              ((posRpow P.alpha ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) -
                (2 : ℝ) • posRpow P.alpha ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)))) +
                posRpow P.alpha ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1)))) :=
          funext fun u ↦ by simp [div_eq_inv_mul]
        have hsub_at : iteratedDeriv 2
            ((posRpow P.alpha ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) -
              (2 : ℝ) • posRpow P.alpha ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)))) +
              posRpow P.alpha ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1)))) t =
            singTerm ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t -
              2 * singTerm ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t +
              singTerm ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t := by
          change iteratedDeriv 2 (fun u ↦
            (posRpow P.alpha ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) u -
              ((2 : ℝ) • posRpow P.alpha ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)))) u) +
              posRpow P.alpha ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))) u) t = _
          rw [iteratedDeriv_fun_add (h1.sub h2) h3, iteratedDeriv_fun_sub h1 h2,
            iteratedDeriv_const_smul_field, smul_eq_mul,
            iteratedDeriv_two_posRpow_of_ne hα1 ht.1,
            iteratedDeriv_two_posRpow_of_ne hα1 ht.2.1,
            iteratedDeriv_two_posRpow_of_ne hα1 ht.2.2]
        rw [riemannLiouvilleIntegral_haar1D_succ_fun P.alpha hα0 j p, hp_rw,
          iteratedDeriv_const_smul_field, smul_eq_mul, hsub_at]
  let sTotal (t : ℝ) : ℝ := ∑ i : Fin (2 * haarM J), a i * sfun (toHaar1DPair (i.1 + 1)) t
  have hsTotal_ae : ∀ᵐ t ∂volume, g t = sTotal t := by
    filter_upwards [hae] with t ht
    have hcd_sum : ContDiffAt ℝ 2 (fun u ↦ ∑ i : Fin (2 * haarM J), term i u) t :=
      ContDiffAt.sum fun i _ ↦ hcd_term_at i (ht i)
    have hcd_lin : ContDiffAt ℝ 2 (fun u : ℝ ↦ P.bcA * u + C) t :=
      (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
    have hlin2 : iteratedDeriv 2 (fun u : ℝ ↦ P.bcA * u + C) t = 0 := by
      have h0 := caputoDerivCeil_affine_eq_zero (α := 2) one_lt_two le_rfl P.bcA C t
      rwa [caputoDerivCeil_two] at h0
    dsimp only [g, sTotal]
    rw [hfun, iteratedDeriv_add hcd_sum hcd_lin, hlin2, add_zero,
      iteratedDeriv_fun_sum fun i _ ↦ hcd_term_at i (ht i)]
    exact Finset.sum_congr rfl fun i _ ↦ hterm_id2 i (ht i)
  have hs_int : ∀ i : Fin (2 * haarM J),
      IntegrableOn (fun t ↦ a i * sfun (toHaar1DPair (i.1 + 1)) t) (Set.Ioo 0 1) := fun i ↦ by
    dsimp only [sfun]
    cases toHaar1DPair (i.1 + 1) with
    | mk s p =>
      cases s with
      | zero =>
        exact (((integrableOn_singPow_Ioo hα1 le_rfl 1).sub
          (integrableOn_singPow_Ioo hα1 zero_le_one 1)).const_mul _).const_mul (a i)
      | succ j =>
        have hδ : 0 ≤ (2 : ℝ) ^ (-((j : ℤ) + 1)) := zpow_nonneg zero_le_two _
        have hsing (m : ℕ) := integrableOn_singPow_Ioo hα1
          (mul_nonneg (by positivity) hδ) 1
          (c := (2 * (p : ℝ) + (m : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1)))
        have hcomb : IntegrableOn
            (fun t ↦ a i * ((Real.Gamma (P.alpha + 1))⁻¹ *
              ((if (2 * (p : ℝ) + (0 : ℕ)) * (2 : ℝ) ^ (-((j : ℤ) + 1)) < t then
                  P.alpha * (P.alpha - 1) *
                    (t - (2 * (p : ℝ) + (0 : ℕ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) ^ (P.alpha - 2)
                else 0) -
                2 * (if (2 * (p : ℝ) + (1 : ℕ)) * (2 : ℝ) ^ (-((j : ℤ) + 1)) < t then
                  P.alpha * (P.alpha - 1) *
                    (t - (2 * (p : ℝ) + (1 : ℕ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) ^ (P.alpha - 2)
                else 0) +
                (if (2 * (p : ℝ) + (2 : ℕ)) * (2 : ℝ) ^ (-((j : ℤ) + 1)) < t then
                  P.alpha * (P.alpha - 1) *
                    (t - (2 * (p : ℝ) + (2 : ℕ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) ^ (P.alpha - 2)
                else 0)))) (Set.Ioo 0 1) :=
          ((((hsing 0).sub ((hsing 1).const_mul (2 : ℝ))).add (hsing 2)).const_mul
            (Real.Gamma (P.alpha + 1))⁻¹).const_mul (a i)
        refine hcomb.congr_fun (fun t _ ↦ by
          dsimp only [singTerm]
          simp [mul_assoc, add_zero, Nat.cast_one, Nat.cast_ofNat]) measurableSet_Ioo
  have hsTotal_int : IntegrableOn sTotal (Set.Ioo 0 1) := by
    have hsum : ∀ s : Finset (Fin (2 * haarM J)),
        IntegrableOn (fun t ↦ ∑ i ∈ s, a i * sfun (toHaar1DPair (i.1 + 1)) t) (Set.Ioo 0 1) :=
      fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
        | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (hs_int i).add ih
    exact hsum Finset.univ
  have hg_int : IntegrableOn g (Set.Ioo 0 1) :=
    hsTotal_int.congr_fun_ae (ae_restrict_of_ae (hsTotal_ae.mono fun _ h ↦ h.symm))
  have hsing_int : ∀ {ν c : ℝ} (hν : ν = 1 ∨ ν = 2) (hc : 0 ≤ c) (z : ℝ),
      RiemannLiouvilleIntegrable ν 0 (singTerm c) z := by
    intro ν c hν hc z
    rcases hν with rfl | rfl
    · rw [riemannLiouvilleIntegrable_iff]
      refine IntegrableOn.congr_fun
        (Integrable.const_mul (integrableOn_singPow_Ioo hα1 hc z) (Real.Gamma (1 : ℝ))⁻¹)
        (fun t _ ↦ by
          dsimp only [singTerm]
          rw [smul_eq_mul, sub_self, Real.rpow_zero, Real.Gamma_one, inv_one, one_div]
          ring) measurableSet_Ioo
    · rcases le_or_gt z 0 with hz0 | hz_pos
      · rw [riemannLiouvilleIntegrable_iff, Set.Ioo_eq_empty_of_le hz0]
        exact integrableOn_empty
      · have hcont : ContinuousOn (fun t : ℝ ↦ (z - t) ^ ((2 : ℝ) - 1) / Real.Gamma 2)
            (Set.Icc 0 z) :=
          ((continuousOn_const.sub continuousOn_id).rpow_const
            fun _ _ ↦ Or.inr (by norm_num)).div_const _
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
        rw [riemannLiouvilleIntegrable_iff]
        refine ((integrableOn_singPow_Ioo hα1 hc z).const_mul M).mono' ?_ ?_
        · exact (((((continuousOn_const.sub continuousOn_id).rpow_const
              fun _ _ ↦ Or.inr (by norm_num)).div_const _).mono
              Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).smul
            (integrableOn_singPow_Ioo hα1 hc z).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hnn : 0 ≤ singTerm c t := by
            dsimp only [singTerm]
            split_ifs with hct
            · exact mul_nonneg (mul_nonneg hα0.le (by linarith))
                (Real.rpow_nonneg (sub_pos.mpr hct).le _)
            · exact le_rfl
          rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hM t (Set.Ioo_subset_Icc_self ht)) hnn
  have hrl_sfun : ∀ (ν : ℝ) (hν : ν = 1 ∨ ν = 2) (q : ℕ × ℕ) (z : ℝ),
      riemannLiouvilleIntegral ν 0 (sfun q) z =
        if ν = 1 then riemannLiouvilleIntegral (P.alpha - 1) 0 (haar1D q.1 q.2) z
        else riemannLiouvilleIntegral P.alpha 0 (haar1D q.1 q.2) z := fun ν hν q z ↦ by
    have hα1' : 0 < P.alpha - 1 := by linarith
    have hGα : Real.Gamma (P.alpha + 1) = P.alpha * Real.Gamma P.alpha :=
      Real.Gamma_add_one hα0.ne'
    have hGα0 : 0 < Real.Gamma P.alpha := Real.Gamma_pos_of_pos hα0
    cases q with
    | mk s p =>
      rcases hν with rfl | rfl
      · simp only [↓reduceIte]
        cases s with
        | zero =>
          change riemannLiouvilleIntegral 1 0
              ((Real.Gamma (P.alpha + 1))⁻¹ • (singTerm 0 - singTerm 1)) z = _
          rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
            riemannLiouvilleIntegral_sub (hsing_int (Or.inl rfl) le_rfl z)
              (hsing_int (Or.inl rfl) zero_le_one z),
            riemannLiouvilleIntegral_one_posRpow_sing hα1 le_rfl,
            riemannLiouvilleIntegral_one_posRpow_sing hα1 zero_le_one,
            riemannLiouvilleIntegral_haar1D_zero hα1' p z, sub_add_cancel, hGα]
          field_simp [hα0.ne', hGα0.ne']
        | succ j =>
          have hδ : 0 ≤ (2 : ℝ) ^ (-((j : ℤ) + 1)) := zpow_nonneg zero_le_two _
          have hu {m : ℝ} (hm : 0 ≤ m) : RiemannLiouvilleIntegrable 1 0
              (singTerm ((2 * (p : ℝ) + m) * (2 : ℝ) ^ (-((j : ℤ) + 1)))) z :=
            hsing_int (Or.inl rfl) (mul_nonneg (by positivity) hδ) z
          have hu0 : RiemannLiouvilleIntegrable 1 0
              (singTerm ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1)))) z := by
            simpa using hu le_rfl
          change riemannLiouvilleIntegral 1 0 ((Real.Gamma (P.alpha + 1))⁻¹ •
            ((singTerm ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) -
              (2 : ℝ) • singTerm ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)))) +
              singTerm ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))))) z = _
          rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
            riemannLiouvilleIntegral_add (hu0.sub ((hu zero_le_one).smul 2)) (hu zero_le_two),
            riemannLiouvilleIntegral_sub hu0 ((hu zero_le_one).smul 2),
            riemannLiouvilleIntegral_const_smul, smul_eq_mul,
            riemannLiouvilleIntegral_one_posRpow_sing hα1 (mul_nonneg (by positivity) hδ),
            riemannLiouvilleIntegral_one_posRpow_sing hα1 (mul_nonneg (by positivity) hδ),
            riemannLiouvilleIntegral_one_posRpow_sing hα1 (mul_nonneg (by positivity) hδ),
            riemannLiouvilleIntegral_haar1D_succ hα1' j p z, sub_add_cancel, hGα]
          field_simp [hα0.ne', hGα0.ne']
      · have hne : (2 : ℝ) ≠ 1 := by norm_num
        simp only [hne, ↓reduceIte]
        cases s with
        | zero =>
          change riemannLiouvilleIntegral 2 0
              ((Real.Gamma (P.alpha + 1))⁻¹ • (singTerm 0 - singTerm 1)) z = _
          rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
            riemannLiouvilleIntegral_sub (hsing_int (Or.inr rfl) le_rfl z)
              (hsing_int (Or.inr rfl) zero_le_one z),
            riemannLiouvilleIntegral_two_posRpow_sing hα1 le_rfl,
            riemannLiouvilleIntegral_two_posRpow_sing hα1 zero_le_one,
            riemannLiouvilleIntegral_haar1D_zero hα0 p z]
          ring
        | succ j =>
          have hδ : 0 ≤ (2 : ℝ) ^ (-((j : ℤ) + 1)) := zpow_nonneg zero_le_two _
          have hu {m : ℝ} (hm : 0 ≤ m) : RiemannLiouvilleIntegrable 2 0
              (singTerm ((2 * (p : ℝ) + m) * (2 : ℝ) ^ (-((j : ℤ) + 1)))) z :=
            hsing_int (Or.inr rfl) (mul_nonneg (by positivity) hδ) z
          have hu0 : RiemannLiouvilleIntegrable 2 0
              (singTerm ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1)))) z := by
            simpa using hu le_rfl
          change riemannLiouvilleIntegral 2 0 ((Real.Gamma (P.alpha + 1))⁻¹ •
            ((singTerm ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) -
              (2 : ℝ) • singTerm ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)))) +
              singTerm ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))))) z = _
          rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
            riemannLiouvilleIntegral_add (hu0.sub ((hu zero_le_one).smul 2)) (hu zero_le_two),
            riemannLiouvilleIntegral_sub hu0 ((hu zero_le_one).smul 2),
            riemannLiouvilleIntegral_const_smul, smul_eq_mul,
            riemannLiouvilleIntegral_two_posRpow_sing hα1 (mul_nonneg (by positivity) hδ),
            riemannLiouvilleIntegral_two_posRpow_sing hα1 (mul_nonneg (by positivity) hδ),
            riemannLiouvilleIntegral_two_posRpow_sing hα1 (mul_nonneg (by positivity) hδ),
            riemannLiouvilleIntegral_haar1D_succ hα0 j p z]
          ring
  have hint_sfun : ∀ (ν : ℝ) (hν : ν = 1 ∨ ν = 2) (i : Fin (2 * haarM J)) (z : ℝ),
      RiemannLiouvilleIntegrable ν 0 (fun t ↦ a i * sfun (toHaar1DPair (i.1 + 1)) t) z := by
    intro ν hν i z
    refine RiemannLiouvilleIntegrable.smul (a i) ?_
    dsimp only [sfun]
    cases hpair : toHaar1DPair (i.1 + 1) with
    | mk s p =>
      cases s with
      | zero => exact ((hsing_int hν le_rfl z).sub (hsing_int hν zero_le_one z)).smul _
      | succ j =>
        have hδ : 0 ≤ (2 : ℝ) ^ (-((j : ℤ) + 1)) := zpow_nonneg zero_le_two _
        exact (((hsing_int hν (mul_nonneg (by positivity) hδ) z).sub
          ((hsing_int hν (mul_nonneg (by positivity) hδ) z).smul 2)).add
          (hsing_int hν (mul_nonneg (by positivity) hδ) z)).smul _
  have hrl_g (ν : ℝ) (hν : ν = 1 ∨ ν = 2) (z : ℝ) :
      riemannLiouvilleIntegral ν 0 g z =
        ∑ i : Fin (2 * haarM J), a i *
          (if ν = 1 then riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) z
           else riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) z) := by
    have hcongr : riemannLiouvilleIntegral ν 0 g z = riemannLiouvilleIntegral ν 0 sTotal z := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [hsTotal_ae] with t ht _
      rw [ht]
    have hsum : ∀ s : Finset (Fin (2 * haarM J)),
        RiemannLiouvilleIntegrable ν 0
          (fun t ↦ ∑ i ∈ s, a i * sfun (toHaar1DPair (i.1 + 1)) t) z ∧
        riemannLiouvilleIntegral ν 0
          (fun t ↦ ∑ i ∈ s, a i * sfun (toHaar1DPair (i.1 + 1)) t) z =
          ∑ i ∈ s, riemannLiouvilleIntegral ν 0
            (fun t ↦ a i * sfun (toHaar1DPair (i.1 + 1)) t) z := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨riemannLiouvilleIntegrable_zero _ _ _, riemannLiouvilleIntegral_zero _ _ _⟩
      | @insert i s hi ih =>
        have hfn : (fun t ↦ ∑ j ∈ insert i s, a j * sfun (toHaar1DPair (j.1 + 1)) t) =
            (fun t ↦ a i * sfun (toHaar1DPair (i.1 + 1)) t) +
              (fun t ↦ ∑ j ∈ s, a j * sfun (toHaar1DPair (j.1 + 1)) t) :=
          funext fun t ↦ by rw [Finset.sum_insert hi, Pi.add_apply]
        rw [hfn, Finset.sum_insert hi]
        exact ⟨(hint_sfun ν hν i z).add ih.1,
          by rw [riemannLiouvilleIntegral_add (hint_sfun ν hν i z) ih.1, ih.2]⟩
    rw [hcongr]
    dsimp only [sTotal]
    rw [(hsum Finset.univ).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change riemannLiouvilleIntegral ν 0 (a i • sfun (toHaar1DPair (i.1 + 1))) z = _
    rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul, hrl_sfun ν hν (toHaar1DPair (i.1 + 1)) z,
      uniformHaar_fun_eq_haar1D J (i.1 + 1) (by omega)]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hy0_eq : y 0 = C := by
    have h := hC 0
    simp only [riemannLiouvilleIntegral_same, mul_zero, Finset.sum_const_zero, zero_add] at h
    exact h
  have hy'0_eq : derivWithin y (Set.Icc 0 1) 0 = P.bcA := by
    rw [derivWithin_haarApproxSol hα1 J a h0]
    simp only [riemannLiouvilleIntegral_same, mul_zero, Finset.sum_const_zero, zero_add]
  refine ⟨hg_int, ae_of_all _ fun _ ↦ rfl, ?_, ?_, haarApproxSol_hasBoundaryCond hα1 hd J a, ?_⟩
  · intro z _
    have hrl2 := hrl_g 2 (Or.inr rfl) z
    simp only [show ¬ (2 : ℝ) = 1 by norm_num, ↓reduceIte] at hrl2
    rw [hy0_eq, hy'0_eq, hrl2, mul_comm z P.bcA]
    dsimp only [y]
    rw [hC z]
    ring
  · have hrl1 := hrl_g 1 (Or.inl rfl) 1
    simp only [↓reduceIte] at hrl1
    rw [derivWithin_haarApproxSol hα1 J a h1, hy'0_eq, hrl1]
    ring
  · filter_upwards [ae_restrict_of_ae hae] with t ht
    exact caputoDerivCeil_alpha_haarApproxSol hα1 hα2 J a ht

/-! ### Section 3.1: Collocation System $T V = B$ and UFHWCM Algorithm -/

/-- Entry $(j, i)$ of the $2M \times 2M$ collocation matrix $T$ for the quasilinearized system
around `yPrev` at collocation point $\eta_{j+1}$ and wavelet index $\varrho = i + 1$. -/
noncomputable def collocationMatrix (P : BetaSingularBVP) (J : ℕ) (yPrev : ℝ → ℝ) :
    Matrix (Fin (2 * haarM J)) (Fin (2 * haarM J)) ℝ :=
  Matrix.of fun j i ↦
    let x := collocationPoint J (j.1 + 1)
    let df := deriv P.forcing (yPrev x)
    haarMatrix J i j +
      (P.lam / x ^ P.beta) * fracIntMatrix J (P.alpha - P.beta) i j +
      df * (fracIntMatrix J P.alpha i j -
        (P.bcC / P.bcD) * fracIntHaar J (P.alpha - 1) (i.1 + 1) 1 -
        fracIntHaar J P.alpha (i.1 + 1) 1)

theorem collocationMatrix_apply (P : BetaSingularBVP) (J : ℕ) (yPrev : ℝ → ℝ)
    (j i : Fin (2 * haarM J)) :
    collocationMatrix P J yPrev j i =
      haarMatrix J i j +
        (P.lam / (collocationPoint J (j.1 + 1)) ^ P.beta) *
          fracIntMatrix J (P.alpha - P.beta) i j +
        deriv P.forcing (yPrev (collocationPoint J (j.1 + 1))) *
          (fracIntMatrix J P.alpha i j -
            (P.bcC / P.bcD) * fracIntHaar J (P.alpha - 1) (i.1 + 1) 1 -
            fracIntHaar J P.alpha (i.1 + 1) 1) := by
  rw [collocationMatrix, Matrix.of_apply]

/-- Entry $j$ of the right-hand side vector $B \in \mathbb{R}^{2M}$ in $T V = B$. -/
noncomputable def collocationRHS (P : BetaSingularBVP) (J : ℕ) (yPrev : ℝ → ℝ)
    (j : Fin (2 * haarM J)) : ℝ :=
  let x := collocationPoint J (j.1 + 1)
  let df := deriv P.forcing (yPrev x)
  yPrev x * df - P.forcing (yPrev x) -
    (P.lam / x ^ P.beta) * (P.bcA * (Real.Gamma 2 / Real.Gamma (2 - P.beta)) * x ^ (1 - P.beta)) -
    df * (P.bcA * x + bcOffset P)

theorem collocationRHS_apply (P : BetaSingularBVP) (J : ℕ) (yPrev : ℝ → ℝ)
    (j : Fin (2 * haarM J)) :
    collocationRHS P J yPrev j =
      yPrev (collocationPoint J (j.1 + 1)) *
          deriv P.forcing (yPrev (collocationPoint J (j.1 + 1))) -
        P.forcing (yPrev (collocationPoint J (j.1 + 1))) -
        (P.lam / (collocationPoint J (j.1 + 1)) ^ P.beta) *
          (P.bcA * (Real.Gamma 2 / Real.Gamma (2 - P.beta)) *
            (collocationPoint J (j.1 + 1)) ^ (1 - P.beta)) -
        deriv P.forcing (yPrev (collocationPoint J (j.1 + 1))) *
          (P.bcA * collocationPoint J (j.1 + 1) + bcOffset P) := by
  rw [collocationRHS]

/-- Collocation equivalence: under `P.ValidOrders`, $T V = B$ holds if and only if
`haarApproxSol P J a` satisfies `IsQuasilinearizedAt P yPrev (haarApproxSol P J a)` at every
collocation point $\eta_{cl}$. -/
theorem mulVec_collocationMatrix_eq_collocationRHS_iff {P : BetaSingularBVP} (hP : P.ValidOrders)
    (J : ℕ) (yPrev : ℝ → ℝ) (a : Fin (2 * haarM J) → ℝ) :
    Matrix.mulVec (collocationMatrix P J yPrev) a = collocationRHS P J yPrev ↔
      ∀ j : Fin (2 * haarM J),
        IsQuasilinearizedAt P yPrev (haarApproxSol P J a) (collocationPoint J (j.1 + 1)) := by
  obtain ⟨hα1, hα2, hβ0, hβ1⟩ := BetaSingularBVP.validOrders_iff.mp hP
  have hαβ : 0 < P.alpha - P.beta := by linarith
  have hmul_exp (j : Fin (2 * haarM J)) :
      Matrix.mulVec (collocationMatrix P J yPrev) a j =
        (∑ i : Fin (2 * haarM J), a i * haarMatrix J i j) +
        (P.lam / (collocationPoint J (j.1 + 1)) ^ P.beta) *
          (∑ i : Fin (2 * haarM J),
            a i * fracIntHaar J (P.alpha - P.beta) (i.1 + 1) (collocationPoint J (j.1 + 1))) +
        deriv P.forcing (yPrev (collocationPoint J (j.1 + 1))) *
          ((∑ i : Fin (2 * haarM J),
              a i * fracIntHaar J P.alpha (i.1 + 1) (collocationPoint J (j.1 + 1))) -
            (P.bcC / P.bcD) *
              (∑ i : Fin (2 * haarM J), a i * fracIntHaar J (P.alpha - 1) (i.1 + 1) 1) -
            (∑ i : Fin (2 * haarM J), a i * fracIntHaar J P.alpha (i.1 + 1) 1)) := by
    change ∑ i : Fin (2 * haarM J), collocationMatrix P J yPrev j i * a i = _
    have hterm (i : Fin (2 * haarM J)) :
        collocationMatrix P J yPrev j i * a i =
          a i * haarMatrix J i j +
          (P.lam / (collocationPoint J (j.1 + 1)) ^ P.beta) *
            (a i * fracIntHaar J (P.alpha - P.beta) (i.1 + 1) (collocationPoint J (j.1 + 1))) +
          deriv P.forcing (yPrev (collocationPoint J (j.1 + 1))) *
            (a i * fracIntHaar J P.alpha (i.1 + 1) (collocationPoint J (j.1 + 1))) -
          deriv P.forcing (yPrev (collocationPoint J (j.1 + 1))) * (P.bcC / P.bcD) *
            (a i * fracIntHaar J (P.alpha - 1) (i.1 + 1) 1) -
          deriv P.forcing (yPrev (collocationPoint J (j.1 + 1))) *
            (a i * fracIntHaar J P.alpha (i.1 + 1) 1) := by
      rw [collocationMatrix_apply, fracIntMatrix_apply, fracIntMatrix_apply]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  refine ⟨fun h j ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
  · have hj := congrFun h j
    rw [hmul_exp j, collocationRHS_apply] at hj
    have hmem := Set.Ioo_subset_Icc_self
      (collocationPoint_mem_Ioo (J := J) (cl := j.1 + 1) (by omega) (by omega))
    have hpos : 0 < collocationPoint J (j.1 + 1) :=
      (collocationPoint_mem_Ioo (J := J) (cl := j.1 + 1) (by omega) (by omega)).1
    rw [isQuasilinearizedAt_iff,
      caputoDerivCeil_alpha_haarApproxSol_collocation hα1 hα2 J a j,
      caputoDerivCeil_beta_haarApproxSol hα1 hβ0 hβ1 J a hpos,
      haarApproxSol_eq_fracIntHaar hα1 J a hmem]
    have hfi : ∀ i : Fin (2 * haarM J),
        riemannLiouvilleIntegral (P.alpha - P.beta) 0 (uniformHaar J (i.1 + 1))
          (collocationPoint J (j.1 + 1)) =
        fracIntHaar J (P.alpha - P.beta) (i.1 + 1) (collocationPoint J (j.1 + 1)) := fun i ↦
      (fracIntHaar_eq_riemannLiouvilleIntegral hαβ (by omega) hmem).symm
    simp_rw [hfi]
    linarith
  · have hj := h j
    have hmem := Set.Ioo_subset_Icc_self
      (collocationPoint_mem_Ioo (J := J) (cl := j.1 + 1) (by omega) (by omega))
    have hpos : 0 < collocationPoint J (j.1 + 1) :=
      (collocationPoint_mem_Ioo (J := J) (cl := j.1 + 1) (by omega) (by omega)).1
    rw [isQuasilinearizedAt_iff,
      caputoDerivCeil_alpha_haarApproxSol_collocation hα1 hα2 J a j,
      caputoDerivCeil_beta_haarApproxSol hα1 hβ0 hβ1 J a hpos,
      haarApproxSol_eq_fracIntHaar hα1 J a hmem] at hj
    have hfi : ∀ i : Fin (2 * haarM J),
        riemannLiouvilleIntegral (P.alpha - P.beta) 0 (uniformHaar J (i.1 + 1))
          (collocationPoint J (j.1 + 1)) =
        fracIntHaar J (P.alpha - P.beta) (i.1 + 1) (collocationPoint J (j.1 + 1)) := fun i ↦
      (fracIntHaar_eq_riemannLiouvilleIntegral hαβ (by omega) hmem).symm
    simp_rw [hfi] at hj
    rw [hmul_exp j, collocationRHS_apply]
    linarith

/-- One step of the Uniform Fractional Haar Wavelet Collocation Method (UFHWCM): solves
$T V = B$ for $V = T^{-1} B$ and substitutes $V$ into `haarApproxSol`. -/
noncomputable def ufhwcmStep (P : BetaSingularBVP) (J : ℕ) (yPrev : ℝ → ℝ) : ℝ → ℝ :=
  haarApproxSol P J (Matrix.mulVec (collocationMatrix P J yPrev)⁻¹ (collocationRHS P J yPrev))

theorem ufhwcmStep_def (P : BetaSingularBVP) (J : ℕ) (yPrev : ℝ → ℝ) :
    ufhwcmStep P J yPrev =
      haarApproxSol P J
        (Matrix.mulVec (collocationMatrix P J yPrev)⁻¹ (collocationRHS P J yPrev)) := by
  rw [ufhwcmStep]

/-- $r$-fold UFHWCM quasilinearization iteration starting from initial guess `y0`. -/
noncomputable def ufhwcmIter (P : BetaSingularBVP) (J : ℕ) (y0 : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => y0
  | r + 1 => ufhwcmStep P J (ufhwcmIter P J y0 r)

@[simp] theorem ufhwcmIter_zero (P : BetaSingularBVP) (J : ℕ) (y0 : ℝ → ℝ) :
    ufhwcmIter P J y0 0 = y0 := by
  rw [ufhwcmIter]

@[simp] theorem ufhwcmIter_succ (P : BetaSingularBVP) (J : ℕ) (y0 : ℝ → ℝ) (r : ℕ) :
    ufhwcmIter P J y0 (r + 1) = ufhwcmStep P J (ufhwcmIter P J y0 r) := by
  rw [ufhwcmIter]

/-- When the collocation matrix $T$ is invertible, `ufhwcmStep P J yPrev` satisfies the
boundary conditions and solves the quasilinearized equation at every collocation point
$\eta_{cl}$. -/
theorem ufhwcmStep_isQuasilinearizedAt {P : BetaSingularBVP} (hP : P.ValidOrders) (hd : P.bcD ≠ 0)
    (J : ℕ) (yPrev : ℝ → ℝ) (hinv : IsUnit (collocationMatrix P J yPrev).det) :
    P.HasBoundaryCond (ufhwcmStep P J yPrev) ∧
      ∀ j : Fin (2 * haarM J),
        IsQuasilinearizedAt P yPrev (ufhwcmStep P J yPrev) (collocationPoint J (j.1 + 1)) := by
  have hα1 := (BetaSingularBVP.validOrders_iff.mp hP).1
  rw [ufhwcmStep_def]
  refine ⟨haarApproxSol_hasBoundaryCond hα1 hd J _, ?_⟩
  refine (mulVec_collocationMatrix_eq_collocationRHS_iff hP J yPrev _).mp ?_
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hinv, Matrix.one_mulVec]

end Papers.arxiv_2408_10212
