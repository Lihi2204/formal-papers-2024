module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.TwoSidedDist

import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Section 6 (Part 3b): Distance to Convexity of $\mathcal{D}_{\mathrm{no}}$ (`lem:nofarfromconvex`)

This module proves Section 6.2.2 (`sections/two-sided-nonadaptive.tex:177-250`) of
`arXiv:2410.17958`:

* **Lemma 37 (`lem:nofarfromconvex`, `two-sided-nonadaptive.tex:177-180`)**:
  `exists_measurable_goodNo_twoSided` and `lem_nofarfromconvex` — for any finitely-supported
  probability measure $\nu_{\mathrm{no}}$ with $\nu_{\mathrm{no}}((-\infty, 0)) > 0$ and mean $\mu$,
  there exist constants $\kappa > 0$ and $C > 0$ such that for all sufficiently large $n$, a random
  set $\boldsymbol{K} \sim \mathcal{D}_{\mathrm{no}}$ is $\kappa$-far from convex with probability
  at least $1 / 2$.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

private theorem goodZ_prob_ge_half {k : ℕ} {M_S n_tot : ℝ} (hMS_pos : 0 < M_S)
    (hn_pos : 0 < n_tot) (hk_le : (k : ℝ) ≤ n_tot) (w_pos : Fin k → ℝ)
    (hw_bd : ∀ r : Fin k, |w_pos r| ≤ M_S) :
    (1 / 2 : ℝ) ≤ (gaussianMeasure k).real
      {z : Euc k | |∑ r : Fin k, w_pos r * ((z.ofLp r) ^ 2 - 1)| ≤ 4 * M_S * √n_tot} := by
  let GoodZ : Set (Euc k) :=
    {z | |∑ r : Fin k, w_pos r * ((z.ofLp r) ^ 2 - 1)| ≤ 4 * M_S * √n_tot}
  have hGoodZm : MeasurableSet GoodZ :=
    measurableSet_le
      (continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun r _ ↦
          measurable_const.mul
            ((((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).measurable.pow_const 2).sub
              measurable_const)))
      measurable_const
  let P_zpi := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
  have hmp_z := measurePreserving_toLp_pi_gaussianReal (Fin k)
  let W : Fin k → (Fin k → ℝ) → ℝ := fun r u ↦ w_pos r * ((u r) ^ 2 - 1)
  have hWm (r : Fin k) : Measurable (W r) :=
    measurable_const.mul (((measurable_pi_apply r).pow_const 2).sub measurable_const)
  have h1d_m1 := integral_pow_even_gaussianReal_zero_one 1
  simp only [Nat.reduceMul] at h1d_m1
  have h1d_var : Integrable (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) (gaussianReal 0 1) ∧
      ∫ t : ℝ, (t ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
    have h1d_m2 := integral_pow_even_gaussianReal_zero_one 2
    simp only [Nat.reduceMul] at h1d_m2
    have heq : (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) = fun t ↦ (t ^ 4 - 2 * t ^ 2) + 1 :=
      funext fun t ↦ by ring
    refine ⟨heq ▸ (h1d_m2.1.sub (h1d_m1.1.const_mul 2)).add (integrable_const 1), ?_⟩
    simp_rw [show ∀ t : ℝ, (t ^ 2 - 1) ^ 2 = (t ^ 4 - 2 * t ^ 2) + 1 from fun t ↦ by ring]
    rw [integral_add (f := fun t : ℝ ↦ t ^ 4 - 2 * t ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
        (h1d_m2.1.sub (h1d_m1.1.const_mul 2)) (integrable_const 1),
      integral_sub (f := fun t : ℝ ↦ t ^ 4) (g := fun t : ℝ ↦ 2 * t ^ 2)
        h1d_m2.1 (h1d_m1.1.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have v1 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using h1d_m1.2
    have v2 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
      have h := h1d_m2.2
      simp only [Finset.prod_range_succ] at h
      norm_num at h
      exact h
    linarith
  have hW_mean (r : Fin k) : ∫ u, W r u ∂P_zpi = 0 := by
    have hmp_r := measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) r
    have hbase : Integrable (fun t : ℝ ↦ w_pos r * (t ^ 2 - 1)) (gaussianReal 0 1) :=
      (h1d_m1.1.sub (integrable_const 1)).const_mul (w_pos r)
    have hb_map : Integrable (fun t : ℝ ↦ w_pos r * (t ^ 2 - 1))
        (P_zpi.map (Function.eval r)) := hmp_r.map_eq.symm ▸ hbase
    have him := integral_map hmp_r.measurable.aemeasurable hb_map.aestronglyMeasurable
    rw [hmp_r.map_eq] at him
    refine him.symm.trans ?_
    rw [integral_const_mul,
      integral_sub (f := fun t : ℝ ↦ t ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
        h1d_m1.1 (integrable_const 1),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have v1 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using h1d_m1.2
    rw [v1, sub_self, mul_zero]
  have hW2_int (r : Fin k) : Integrable (fun u ↦ (W r u) ^ 2) P_zpi := by
    have hmp_r := measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) r
    have hbase : Integrable (fun t : ℝ ↦ (w_pos r) ^ 2 * (t ^ 2 - 1) ^ 2) (gaussianReal 0 1) :=
      h1d_var.1.const_mul ((w_pos r) ^ 2)
    have hb_map : Integrable (fun t : ℝ ↦ (w_pos r) ^ 2 * (t ^ 2 - 1) ^ 2)
        (P_zpi.map (Function.eval r)) := hmp_r.map_eq.symm ▸ hbase
    have heq : (fun u : Fin k → ℝ ↦ (W r u) ^ 2) =
        (fun t : ℝ ↦ (w_pos r) ^ 2 * (t ^ 2 - 1) ^ 2) ∘ Function.eval r :=
      funext fun u ↦ by dsimp [W]; ring
    rw [heq]
    exact (integrable_map_measure hb_map.aestronglyMeasurable
      hmp_r.measurable.aemeasurable).1 hb_map
  have hW2_le (r : Fin k) : ∫ u, (W r u) ^ 2 ∂P_zpi ≤ 2 * M_S ^ 2 := by
    have hmp_r := measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) r
    have hbase : Integrable (fun t : ℝ ↦ (w_pos r) ^ 2 * (t ^ 2 - 1) ^ 2) (gaussianReal 0 1) :=
      h1d_var.1.const_mul ((w_pos r) ^ 2)
    have hb_map : Integrable (fun t : ℝ ↦ (w_pos r) ^ 2 * (t ^ 2 - 1) ^ 2)
        (P_zpi.map (Function.eval r)) := hmp_r.map_eq.symm ▸ hbase
    have heq : (fun u : Fin k → ℝ ↦ (W r u) ^ 2) =
        (fun t : ℝ ↦ (w_pos r) ^ 2 * (t ^ 2 - 1) ^ 2) ∘ Function.eval r :=
      funext fun u ↦ by dsimp [W]; ring
    have him := integral_map hmp_r.measurable.aemeasurable hb_map.aestronglyMeasurable
    rw [hmp_r.map_eq] at him
    rw [heq, show ∫ u, ((fun t ↦ w_pos r ^ 2 * (t ^ 2 - 1) ^ 2) ∘ Function.eval r) u ∂P_zpi =
        ∫ t, w_pos r ^ 2 * (t ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 from him.symm,
      integral_const_mul, h1d_var.2, ← sq_abs (w_pos r)]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) (hw_bd r) 2]
  have hWij_int (r₁ r₂ : Fin k) : Integrable (fun u ↦ W r₁ u * W r₂ u) P_zpi := by
    have hpt : ∀ u, |W r₁ u * W r₂ u| ≤ ((W r₁ u) ^ 2 + (W r₂ u) ^ 2) / 2 := fun u ↦ by
      rw [abs_mul]; nlinarith [sq_nonneg (|W r₁ u| - |W r₂ u|), sq_abs (W r₁ u), sq_abs (W r₂ u)]
    exact Integrable.mono' (((hW2_int r₁).add (hW2_int r₂)).div_const 2)
      ((hWm r₁).mul (hWm r₂)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hpt u)
  have horthW (r₁ r₂ : Fin k) (hne : r₁ ≠ r₂) : ∫ u, W r₁ u * W r₂ u ∂P_zpi = 0 := by
    have hind : IndepFun (W r₁) (W r₂) P_zpi :=
      ((iIndepFun_pi (μ := fun _ : Fin k ↦ gaussianReal 0 1) fun _ ↦ aemeasurable_id).comp
        (fun r t ↦ w_pos r * (t ^ 2 - 1))
        (fun r ↦ (((continuous_pow 2).sub continuous_const).const_mul (w_pos r)).measurable)
        ).indepFun hne
    rw [hind.integral_fun_mul_eq_mul_integral (hWm r₁).aestronglyMeasurable
      (hWm r₂).aestronglyMeasurable, hW_mean r₁, zero_mul]
  let SW : (Fin k → ℝ) → ℝ := fun u ↦ ∑ r : Fin k, W r u
  have hSW2_int : Integrable (fun u ↦ (SW u) ^ 2) P_zpi := by
    have hexp : (fun u ↦ (SW u) ^ 2) = fun u ↦ ∑ r₁, ∑ r₂, W r₁ u * W r₂ u :=
      funext fun u ↦ by
        dsimp [SW]
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [hexp]
    exact integrable_finsetSum _ fun r₁ _ ↦ integrable_finsetSum _ fun r₂ _ ↦ hWij_int r₁ r₂
  have hSW2_le : ∫ u, (SW u) ^ 2 ∂P_zpi ≤ 2 * M_S ^ 2 * n_tot := by
    have hexp (u : Fin k → ℝ) : (SW u) ^ 2 = ∑ r₁, ∑ r₂, W r₁ u * W r₂ u := by
      dsimp [SW]
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [integral_finsetSum _ fun r₁ _ ↦ integrable_finsetSum _ fun r₂ _ ↦ hWij_int r₁ r₂]
    calc ∑ r₁ : Fin k, ∫ u, ∑ r₂ : Fin k, W r₁ u * W r₂ u ∂P_zpi
        = ∑ r₁ : Fin k, ∑ r₂ : Fin k, ∫ u, W r₁ u * W r₂ u ∂P_zpi :=
          Finset.sum_congr rfl fun r₁ _ ↦ integral_finsetSum _ fun r₂ _ ↦ hWij_int r₁ r₂
      _ = ∑ r₁ : Fin k, ∫ u, (W r₁ u) ^ 2 ∂P_zpi := by
          refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
          rw [Finset.sum_eq_single r₁ (fun r₂ _ hr ↦ horthW r₁ r₂ hr.symm) (by simp)]
          simp [sq]
      _ ≤ ∑ _r₁ : Fin k, (2 * M_S ^ 2) := Finset.sum_le_sum fun r₁ _ ↦ hW2_le r₁
      _ = (k : ℝ) * (2 * M_S ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 2 * M_S ^ 2 * n_tot := by nlinarith
  let BadZ_pi : Set (Fin k → ℝ) := {u | 4 * M_S * √n_tot < |SW u|}
  have hBadZ_m : MeasurableSet BadZ_pi :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun r _ ↦ hWm r))
  have hcheb : (16 * M_S ^ 2 * n_tot) * P_zpi.real BadZ_pi ≤ ∫ u, (SW u) ^ 2 ∂P_zpi := by
    rw [← integral_indicator_one hBadZ_m, ← integral_const_mul]
    refine integral_mono (((integrable_const _).indicator hBadZ_m).const_mul _) hSW2_int
      fun u ↦ ?_
    by_cases hu : u ∈ BadZ_pi
    · rw [indicator_of_mem hu, Pi.one_apply, mul_one]
      have hsq := pow_le_pow_left₀ (by positivity) (show 4 * M_S * √n_tot ≤ |SW u| from hu.le) 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hn_pos.le] at hsq
      linarith
    · rw [indicator_of_notMem hu, mul_zero]; exact sq_nonneg _
  have hBadZ_le : P_zpi.real BadZ_pi ≤ 1 / 8 := by
    have hcomb := hcheb.trans hSW2_le
    have hpos : 0 < M_S ^ 2 * n_tot := by positivity
    nlinarith
  have hpre_eq : WithLp.toLp 2 ⁻¹' GoodZᶜ = BadZ_pi := by
    ext u
    dsimp only [GoodZ, BadZ_pi, SW, W]
    simp only [Set.mem_preimage, Set.mem_compl_iff, mem_ofPred_eq, not_le]
  have hcompl_eq : (gaussianMeasure k).real GoodZᶜ = P_zpi.real BadZ_pi := by
    rw [gaussianMeasure_eq_stdGaussian, ← hmp_z.map_eq,
      map_measureReal_apply hmp_z.measurable hGoodZm.compl, hpre_eq]
  have h1sub : (gaussianMeasure k).real GoodZ = 1 - (gaussianMeasure k).real GoodZᶜ := by
    have h := probReal_compl_eq_one_sub (μ := gaussianMeasure k) hGoodZm
    linarith
  change (1 / 2 : ℝ) ≤ (gaussianMeasure k).real GoodZ
  linarith

private theorem prob_lb_of_slice_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : Set Ω} (hGm : MeasurableSet G) {g : Ω → ℝ}
    (hgi : Integrable g μ) (hg_nn : ∀ z, 0 ≤ g z) {c p : ℝ} (hc : 0 ≤ c) (hp : p ≤ μ.real G)
    (hslice : ∀ z ∈ G, c ≤ g z) :
    c * p ≤ ∫ z, g z ∂μ := by
  have hGZ_i : Integrable (fun z ↦ c * G.indicator (1 : Ω → ℝ) z) μ :=
    ((integrable_const (1 : ℝ)).indicator hGm).const_mul c
  have hmono : ∫ z, c * G.indicator (1 : Ω → ℝ) z ∂μ ≤ ∫ z, g z ∂μ :=
    integral_mono hGZ_i hgi fun z ↦ by
      by_cases hz : z ∈ G
      · rw [indicator_of_mem hz, Pi.one_apply, mul_one]; exact hslice z hz
      · rw [indicator_of_notMem hz, mul_zero]; exact hg_nn z
  rw [integral_const_mul, integral_indicator_one hGm] at hmono
  exact (mul_le_mul_of_nonneg_left hp hc).trans hmono

private theorem distToConvex_twoSided_unclipped_ge {n m_io : ℕ}
    {μ d₀ a₀ M_S p₀ B_rad p_io κ : ℝ} {S : Finset ℝ} {v : Fin n → ℝ}
    (hn_pos : (0 : ℝ) < n) (hd₀ : a₀ = -d₀) (ha₀_pos : 0 < a₀) (hMS_pos : 0 < M_S)
    (hp₀_pos : 0 < p₀) (hB_eq : B_rad = (8 * M_S / a₀) * √(2 / p₀))
    (hp_io : 0 < p_io) (hκ_eq : κ = (1 / 12 : ℝ) * p_io ^ 2) (hm_io1 : 1 ≤ m_io)
    (hS_bound : ∀ s ∈ S, |s| ≤ M_S)
    (h_io : ∀ m ≥ m_io, ∀ R : ℝ, 0 < R → |R ^ 2 - (m : ℝ)| ≤ B_rad * √(m : ℝ) →
      p_io ≤ (gaussianMeasure m).real {y : Euc m | 0 < ‖y‖ ∧ ‖y‖ < R} ∧
      p_io ≤ (gaussianMeasure m).real {y : Euc m | R < ‖y‖})
    (hv_S : ∀ j : Fin n, v j ∈ S)
    (hm_lb : p₀ * (n : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = d₀).card : ℝ))
    (hm_ge_io : m_io ≤ (Finset.univ.filter fun j : Fin n ↦ v j = d₀).card)
    (hm_ge_B : ⌈(2 * B_rad) ^ 2⌉₊ + 4 ≤ (Finset.univ.filter fun j : Fin n ↦ v j = d₀).card)
    (hv_sum : |(∑ j : Fin n, v j) - (n : ℝ) * μ| ≤ 4 * M_S * √(n : ℝ)) :
    2 * κ ≤ distToConvex {x : Euc n | ∑ j : Fin n, v j * (x.ofLp j) ^ 2 ≤ (n : ℝ) * μ} := by
  classical
  have hB_nn : 0 ≤ B_rad := by rw [hB_eq]; positivity
  have hκ_pos : 0 < κ := by rw [hκ_eq]; positivity
  let K_unc : Set (Euc n) := {x | ∑ j : Fin n, v j * (x.ofLp j) ^ 2 ≤ (n : ℝ) * μ}
  let S₀ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ v j = d₀
  set m : ℕ := S₀.card
  have hm1 : 1 ≤ m := hm_io1.trans hm_ge_io
  let e₁ : Fin m ≃ S₀ := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let e₂ : Fin (n - m) ≃ (S₀ᶜ : Finset (Fin n)) :=
    (Fintype.equivFinOfCardEq (by simp [m])).symm
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    { toFun := Sum.elim (fun i ↦ (e₁ i).1) (fun r ↦ (e₂ r).1)
      invFun := fun k ↦ if hk : k ∈ S₀ then Sum.inl (e₁.symm ⟨k, hk⟩)
        else Sum.inr (e₂.symm ⟨k, Finset.mem_compl.2 hk⟩)
      left_inv := fun s ↦ by
        cases s with
        | inl i => simp [(e₁ i).2]
        | inr r => simp [Finset.mem_compl.1 (e₂ r).2]
      right_inv := fun k ↦ by by_cases hk : k ∈ S₀ <;> simp [hk] }
  let emb : Euc m → Euc (n - m) → Euc n :=
    fun y z ↦ WithLp.toLp 2 (fun k : Fin n ↦ Sum.elim y.ofLp z.ofLp (e.symm k))
  have hemb_mp : MeasurePreserving (fun p : Euc m × Euc (n - m) ↦ emb p.1 p.2)
      ((gaussianMeasure m).prod (gaussianMeasure (n - m))) (gaussianMeasure n) := by
    have hm_emb : Measurable (fun p : Euc m × Euc (n - m) ↦ emb p.1 p.2) := by
      let L : Euc m × Euc (n - m) →ₗ[ℝ] Euc n :=
        { toFun := fun p ↦ emb p.1 p.2
          map_add' := fun p q ↦ by ext k; dsimp only [emb]; cases hs : e.symm k <;> simp [hs]
          map_smul' := fun c p ↦ by ext k; dsimp only [emb]; cases hs : e.symm k <;> simp [hs] }
      exact L.continuous_of_finiteDimensional.measurable
    refine ⟨hm_emb, ?_⟩
    have hmp_pi1 := measurePreserving_piCongrLeft (fun _ : Fin n ↦ gaussianReal 0 1) e
    have hmp_sum := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin m ⊕ Fin (n - m) ↦ gaussianReal 0 1)
    have hmp_lpn := measurePreserving_toLp_pi_gaussianReal (Fin n)
    have hmp_prod := (measurePreserving_toLp_pi_gaussianReal (Fin m)).prod
      (measurePreserving_toLp_pi_gaussianReal (Fin (n - m)))
    have hcomm : (fun p : Euc m × Euc (n - m) ↦ emb p.1 p.2) ∘
        Prod.map (WithLp.toLp 2) (WithLp.toLp 2) =
        (WithLp.toLp 2) ∘ (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e) ∘
          (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin m ⊕ Fin (n - m) ↦ ℝ).symm := by
      funext pq
      ext k
      simp only [Function.comp_apply, emb, WithLp.ofLp_toLp]
      conv_rhs =>
        rw [← e.apply_symm_apply k, MeasurableEquiv.piCongrLeft_apply_apply]
      cases e.symm k <;> rfl
    have hmap1 := (hmp_lpn.comp (hmp_pi1.comp hmp_sum)).map_eq
    rw [gaussianMeasure_eq_stdGaussian, gaussianMeasure_eq_stdGaussian,
      gaussianMeasure_eq_stdGaussian, ← hmp_prod.map_eq,
      Measure.map_map hm_emb hmp_prod.measurable, hcomm, ← hmap1]
  let w_pos : Fin (n - m) → ℝ := fun r ↦ v (e (Sum.inr r))
  let RHS : Euc (n - m) → ℝ :=
    fun z ↦ ((∑ r : Fin (n - m), w_pos r * (z.ofLp r) ^ 2) - (n : ℝ) * μ) / a₀
  have hK_slice : ∀ (y : Euc m) (z : Euc (n - m)),
      emb y z ∈ K_unc ↔ RHS z ≤ ‖y‖ ^ 2 := fun y z ↦ by
    have hsum_split : ∑ k : Fin n, v k * ((emb y z).ofLp k) ^ 2 =
        -a₀ * ‖y‖ ^ 2 + ∑ r : Fin (n - m), w_pos r * (z.ofLp r) ^ 2 := by
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      congr 1
      · have hneg_each : ∀ i : Fin m, v (e (Sum.inl i)) = -a₀ := fun i ↦ by
          have hiS : (e₁ i).1 ∈ S₀ := (e₁ i).2
          have hv_eq : v (e₁ i).1 = d₀ := (Finset.mem_filter.1 hiS).2
          rw [hd₀, neg_neg]
          simpa [e] using hv_eq
        calc ∑ i : Fin m, v (e (Sum.inl i)) * ((emb y z).ofLp (e (Sum.inl i))) ^ 2
            = ∑ i : Fin m, (-a₀) * (y.ofLp i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hneg_each i]
              simp [emb]
          _ = -a₀ * ∑ i : Fin m, (y.ofLp i) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = -a₀ * ‖y‖ ^ 2 := by
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
              simp [Real.norm_eq_abs, sq_abs]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [emb, w_pos]
    change ∑ k : Fin n, v k * ((emb y z).ofLp k) ^ 2 ≤ (n : ℝ) * μ ↔ RHS z ≤ ‖y‖ ^ 2
    rw [hsum_split, div_le_iff₀ ha₀_pos]
    exact ⟨fun h ↦ by linarith [mul_comm (‖y‖ ^ 2) a₀],
      fun h ↦ by linarith [mul_comm (‖y‖ ^ 2) a₀]⟩
  have hw_sum_id : (m : ℝ) * d₀ + ∑ r : Fin (n - m), w_pos r = ∑ k : Fin n, v k := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
    have h1 : ∀ i : Fin m, v (e (Sum.inl i)) = d₀ := fun i ↦
      (Finset.mem_filter.1 (e₁ i).2).2
    simp_rw [h1]
    simp
  let GoodZ : Set (Euc (n - m)) :=
    {z | |∑ r : Fin (n - m), w_pos r * ((z.ofLp r) ^ 2 - 1)| ≤ 4 * M_S * √(n : ℝ)}
  have hGoodZm : MeasurableSet GoodZ :=
    measurableSet_le
      (continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun r _ ↦
          measurable_const.mul
            ((((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).measurable.pow_const 2).sub
              measurable_const)))
      measurable_const
  have hGoodZ_prob : (1 / 2 : ℝ) ≤ (gaussianMeasure (n - m)).real GoodZ :=
    goodZ_prob_ge_half hMS_pos hn_pos (Nat.cast_le.2 (Nat.sub_le n m)) w_pos
      (fun r ↦ hS_bound _ (hv_S _))
  refine le_distToConvex_iff.2 fun L' hL' ↦ ?_
  obtain ⟨M', hM'm, hsub', hvol'⟩ := exists_measurable_superset_symmDiff K_unc L'
  rw [← hvol']
  let g_slice : Euc (n - m) → ℝ := fun z ↦ (gaussianMeasure m).real {y : Euc m | emb y z ∈ M'}
  have hmeasE : MeasurableSet {p : Euc m × Euc (n - m) | emb p.1 p.2 ∈ M'} :=
    hM'm.preimage hemb_mp.measurable
  have hg_m : Measurable g_slice :=
    ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hmeasE)
  have hg_i : Integrable g_slice (gaussianMeasure (n - m)) :=
    Integrable.of_bound hg_m.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hint_eq : ∫ z, g_slice z ∂gaussianMeasure (n - m) = gaussianVol M' := by
    have hlint : ∫⁻ z, gaussianMeasure m {y | emb y z ∈ M'} ∂gaussianMeasure (n - m) =
        gaussianMeasure n M' :=
      (Measure.prod_apply_symm hmeasE).symm.trans (hemb_mp.measure_preimage hM'm.nullMeasurableSet)
    exact (integral_toReal (measurable_measure_prodMk_right hmeasE).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)).trans (congrArg ENNReal.toReal hlint)
  have hslice_ge : ∀ z ∈ GoodZ, 4 * κ ≤ g_slice z := fun z hz ↦ by
    have hRHS_dev : |RHS z - (m : ℝ)| ≤ B_rad * √(m : ℝ) := by
      have hdecomp : RHS z - (m : ℝ) =
          ((∑ r : Fin (n - m), w_pos r * ((z.ofLp r) ^ 2 - 1)) +
            ((∑ k : Fin n, v k) - (n : ℝ) * μ)) / a₀ := by
        dsimp [RHS]
        have h1 : ∑ r : Fin (n - m), w_pos r * (z.ofLp r) ^ 2 =
            (∑ r : Fin (n - m), w_pos r * ((z.ofLp r) ^ 2 - 1)) + ∑ r : Fin (n - m), w_pos r := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : ∑ r : Fin (n - m), w_pos r = (∑ k : Fin n, v k) + (m : ℝ) * a₀ := by
          rw [hd₀]; linarith [hw_sum_id]
        rw [h1, h2]
        field_simp
        ring
      have hsn_le_sm : √(n : ℝ) ≤ √(2 / p₀) * √(m : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have := mul_le_mul_of_nonneg_left hm_lb (show 0 ≤ 2 / p₀ by positivity)
        have hc : (2 / p₀) * (p₀ * (n : ℝ) / 2) = (n : ℝ) := by field_simp
        linarith
      rw [hdecomp, abs_div, abs_of_pos ha₀_pos]
      calc |(∑ r : Fin (n - m), w_pos r * ((z.ofLp r) ^ 2 - 1)) +
              ((∑ k : Fin n, v k) - (n : ℝ) * μ)| / a₀
          ≤ (4 * M_S * √(n : ℝ) + 4 * M_S * √(n : ℝ)) / a₀ := by
            gcongr
            exact (abs_add_le _ _).trans (add_le_add hz hv_sum)
        _ = (8 * M_S / a₀) * √(n : ℝ) := by ring
        _ ≤ B_rad * √(m : ℝ) := by
            rw [hB_eq, mul_assoc]
            exact mul_le_mul_of_nonneg_left hsn_le_sm (by positivity)
    have hRHS_pos : 0 < RHS z := by
      have hm_sm : 2 * B_rad ≤ √(m : ℝ) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg m)]
        have h1 : ((⌈(2 * B_rad) ^ 2⌉₊ + 4 : ℕ) : ℝ) ≤ m := Nat.cast_le.2 hm_ge_B
        have h2 := Nat.le_ceil ((2 * B_rad) ^ 2)
        push_cast at h1
        linarith
      have hsm1 : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hm1)
      have hm_eq_sq : (m : ℝ) = √(m : ℝ) * √(m : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg m)).symm
      have hl := (abs_le.1 hRHS_dev).1
      nlinarith
    set Rz : ℝ := √(RHS z)
    have hRz_pos : 0 < Rz := Real.sqrt_pos.2 hRHS_pos
    have hRz_sq : Rz ^ 2 = RHS z := Real.sq_sqrt hRHS_pos.le
    obtain ⟨h_in, h_out⟩ := h_io m hm_ge_io Rz hRz_pos (hRz_sq.symm ▸ hRHS_dev)
    have hball_ge : 4 * κ ≤ distToConvex {y : Euc m | Rz ≤ ‖y‖} := by
      have h1 := distToConvex_compl_ball_ge hm1 hRz_pos
      have h2 : p_io * p_io ≤ (gaussianMeasure m).real {y : Euc m | 0 < ‖y‖ ∧ ‖y‖ < Rz} *
          (gaussianMeasure m).real {y : Euc m | Rz < ‖y‖} :=
        mul_le_mul h_in h_out hp_io.le measureReal_nonneg
      rw [hκ_eq]
      linarith
    let Lz : Set (Euc m) := {y | emb y z ∈ L'}
    have hLz_conv : Convex ℝ Lz := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
      have hlin : emb (a • y₁ + b • y₂) z = a • emb y₁ z + b • emb y₂ z := by
        ext k
        simp only [emb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        cases hs : e.symm k with
        | inl i => simp
        | inr r => simp; linear_combination -(z.ofLp r) * hab
      change emb (a • y₁ + b • y₂) z ∈ L'
      rw [hlin]
      exact hL' hy₁ hy₂ ha hb hab
    have hK_eq_ball : {y : Euc m | emb y z ∈ K_unc} = {y : Euc m | Rz ≤ ‖y‖} := by
      ext y
      simp only [mem_ofPred_eq, hK_slice, ← hRz_sq]
      exact ⟨fun h ↦ (sq_le_sq₀ hRz_pos.le (norm_nonneg y)).1 h,
        fun h ↦ pow_le_pow_left₀ hRz_pos.le h 2⟩
    have hsub_z : symmDiff {y : Euc m | Rz ≤ ‖y‖} Lz ⊆ {y : Euc m | emb y z ∈ M'} := by
      rw [← hK_eq_ball]
      exact fun y hy ↦ hsub' (by simpa [Lz, symmDiff] using hy)
    exact (hball_ge.trans (distToConvex_le_of_convex _ hLz_conv)).trans (gaussianVol_mono hsub_z)
  have hlb := prob_lb_of_slice_ge hGoodZm hg_i (fun _ ↦ measureReal_nonneg) (by positivity)
    hGoodZ_prob hslice_ge
  rw [hint_eq] at hlb
  linarith

/-- Measurable high-probability no-event version of **Lemma 37 (`lem:nofarfromconvex`)** (proved
for arbitrary real mean $\mu \in \mathbb{R}$, generalizing $\mu > 0$ in Lemma 37). -/
theorem exists_measurable_goodNo_twoSided {μ : ℝ} {S : Finset ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hsupp : ν (S : Set ℝ)ᶜ = 0) (hneg : 0 < ν.real (Iio 0))
    (hmean : ∫ v, v ∂ν = μ) :
    ∃ (κ C : ℝ) (n₀ : ℕ), 0 < κ ∧ 0 < C ∧
      ∀ n ≥ n₀, ∃ Gno : Set (TwoSidedSample n), MeasurableSet Gno ∧
        (1 / 2 : ℝ) ≤ (twoSidedMeasure n ν).real Gno ∧
        ∀ ω ∈ Gno, κ ≤ distToConvex (twoSidedSet C μ ω) := by
  classical
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 : ν Set.univ = 0 := by
      have hs := hsupp
      simp only [hemp, Finset.coe_empty, Set.compl_empty] at hs
      exact hs
    rw [measure_univ] at h1
    exact one_ne_zero h1
  have hex_neg : ∃ d₀ ∈ S, d₀ < 0 ∧ 0 < ν.real {d₀} := by
    by_contra! hall
    let Sneg := S.filter fun s : ℝ ↦ s < 0
    have hsub : Iio (0 : ℝ) ⊆ (↑Sneg : Set ℝ) ∪ (S : Set ℝ)ᶜ := fun x hx ↦ by
      by_cases hxS : x ∈ S
      · exact Or.inl (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hxS, hx⟩))
      · exact Or.inr hxS
    have hSneg0 : ν.real (↑Sneg : Set ℝ) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      have hbi : (↑Sneg : Set ℝ) = ⋃ s ∈ Sneg, ({s} : Set ℝ) := by ext x; simp
      rw [hbi]
      refine (measureReal_biUnion_finset_le Sneg (fun s ↦ ({s} : Set ℝ))).trans ?_
      refine (Finset.sum_le_sum fun s hs ↦ ?_).trans_eq Finset.sum_const_zero
      obtain ⟨hsS, hslt⟩ := Finset.mem_filter.1 hs
      exact hall s hsS hslt
    have hcompl0 : ν.real (S : Set ℝ)ᶜ = 0 := by rw [measureReal_def, hsupp, ENNReal.toReal_zero]
    have hle := (measureReal_mono hsub).trans (measureReal_union_le (μ := ν) _ _)
    linarith
  obtain ⟨d₀, hd₀_S, hd₀_neg, hp₀_pos⟩ := hex_neg
  set p₀ : ℝ := ν.real {d₀}
  set a₀ : ℝ := -d₀
  have ha₀_pos : 0 < a₀ := neg_pos.2 hd₀_neg
  set M_S : ℝ := 1 + S.sup' hS_ne (fun s ↦ |s|)
  have hMS_ge1 : 1 ≤ M_S :=
    le_add_of_nonneg_right (le_trans (abs_nonneg _)
      (Finset.le_sup' (fun s : ℝ ↦ |s|) hS_ne.choose_spec))
  have hMS_pos : 0 < M_S := lt_of_lt_of_le zero_lt_one hMS_ge1
  have hS_bound : ∀ s ∈ S, |s| ≤ M_S := fun s hs ↦ by
    dsimp [M_S]; linarith [Finset.le_sup' (fun t : ℝ ↦ |t|) hs]
  have hae_S : ∀ᵐ w ∂ν, w ∈ (S : Set ℝ) := ae_iff.2 hsupp
  set B_rad : ℝ := (8 * M_S / a₀) * √(2 / p₀)
  have hB_rad_nn : 0 ≤ B_rad := by dsimp [B_rad]; positivity
  obtain ⟨p_io, m_io, hp_io, hm_io1, h_io⟩ := chiSquared_ball_inner_outer_prob B_rad hB_rad_nn
  set κ : ℝ := (1 / 12 : ℝ) * p_io ^ 2
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  set C : ℝ := √(2 * max (Real.log (1 / κ)) 1)
  have hC_pos : 0 < C :=
    Real.sqrt_pos.2 (mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_right _ _)))
  set m_req : ℕ := max m_io (⌈(2 * B_rad) ^ 2⌉₊ + 4)
  set n₀ : ℕ := max 4 (max ⌈(2 * (m_req : ℝ)) / p₀⌉₊ ⌈16 / p₀ ^ 2⌉₊)
  refine ⟨κ, C, n₀, hκ_pos, hC_pos, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (by norm_num : 1 ≤ 4) (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  let P_v := Measure.pi fun _ : Fin n ↦ ν
  let GoodV : Set (Fin n → ℝ) :=
    {v | (∀ j : Fin n, v j ∈ S) ∧
      p₀ * (n : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = d₀).card : ℝ) ∧
      |(∑ j : Fin n, v j) - (n : ℝ) * μ| ≤ 4 * M_S * √(n : ℝ)}
  have hcnt_eq : ∀ v : Fin n → ℝ,
      ((Finset.univ.filter fun j : Fin n ↦ v j = d₀).card : ℝ) =
        ∑ j : Fin n, ({d₀} : Set ℝ).indicator (1 : ℝ → ℝ) (v j) := fun v ↦ by
    calc ((Finset.univ.filter fun j : Fin n ↦ v j = d₀).card : ℝ)
        = ∑ j : Fin n, if v j = d₀ then (1 : ℝ) else 0 := by simp
      _ = ∑ j : Fin n, ({d₀} : Set ℝ).indicator (1 : ℝ → ℝ) (v j) :=
          Finset.sum_congr rfl fun j _ ↦ by by_cases h : v j = d₀ <;> simp [h]
  have hGoodVm : MeasurableSet GoodV := by
    have hm1 : MeasurableSet {v : Fin n → ℝ | ∀ j : Fin n, v j ∈ S} := by
      rw [show {v : Fin n →
        ℝ | ∀ j : Fin n, v j ∈ S} = ⋂ j : Fin n, (Function.eval j) ⁻¹' (S : Set ℝ)
        by ext v; simp]
      exact MeasurableSet.iInter fun j ↦ (Finset.measurableSet S).preimage (measurable_pi_apply j)
    have hm2 : MeasurableSet {v : Fin n → ℝ |
        p₀ * (n : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = d₀).card : ℝ)} := by
      simp_rw [hcnt_eq]
      exact measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ ↦
        (measurable_const.indicator (measurableSet_singleton d₀)).comp (measurable_pi_apply j))
    have hm3 : MeasurableSet {v : Fin n → ℝ |
        |(∑ j : Fin n, v j) - (n : ℝ) * μ| ≤ 4 * M_S * √(n : ℝ)} :=
      measurableSet_le
        (continuous_abs.measurable.comp
          ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).sub measurable_const))
        measurable_const
    exact hm1.inter (hm2.inter hm3)
  have hGoodV_prob : (1 / 2 : ℝ) ≤ P_v.real GoodV := by
    let B0 : Set (Fin n → ℝ) := {v | ¬ ∀ j : Fin n, v j ∈ S}
    have hB0m : MeasurableSet B0 := by
      have hall_eq : {v : Fin n → ℝ | ∀ j : Fin n, v j ∈ S} =
          ⋂ j : Fin n, (Function.eval j) ⁻¹' (S : Set ℝ) := by ext v; simp
      change MeasurableSet ({v : Fin n → ℝ | ∀ j : Fin n, v j ∈ S})ᶜ
      rw [hall_eq]
      exact (MeasurableSet.iInter fun j ↦
        (Finset.measurableSet S).preimage (measurable_pi_apply j)).compl
    have hB0_null : P_v B0 = 0 := by
      have hsub0 : B0 ⊆ ⋃ j : Fin n, (Function.eval j) ⁻¹' (S : Set ℝ)ᶜ := fun v hv ↦ by
        obtain ⟨j, hj⟩ := not_forall.1 hv
        exact Set.mem_iUnion.2 ⟨j, hj⟩
      refine measure_mono_null hsub0 (measure_iUnion_null fun j ↦ ?_)
      rw [(measurePreserving_eval (fun _ : Fin n ↦ ν) j).measure_preimage
        (Finset.measurableSet S).compl.nullMeasurableSet]
      exact hsupp
    let B1 : Set (Fin n → ℝ) :=
      {v | ((Finset.univ.filter fun j : Fin n ↦ v j = d₀).card : ℝ) < p₀ * (n : ℝ) / 2}
    have hB1m : MeasurableSet B1 := by
      dsimp only [B1]
      simp_rw [hcnt_eq]
      exact measurableSet_lt (Finset.measurable_sum _ fun j _ ↦
        (measurable_const.indicator (measurableSet_singleton d₀)).comp (measurable_pi_apply j))
        measurable_const
    have hB1_le : P_v.real B1 ≤ 1 / 4 := by
      let Y : Fin n → (Fin n → ℝ) → ℝ :=
        fun j v ↦ ({d₀} : Set ℝ).indicator (1 : ℝ → ℝ) (v j) - p₀
      have hYm (j : Fin n) : Measurable (Y j) :=
        ((measurable_const.indicator (measurableSet_singleton d₀)).comp
          (measurable_pi_apply j)).sub measurable_const
      have hp0_le1 : p₀ ≤ 1 := measureReal_le_one
      have hY_bd (j : Fin n) (v : Fin n → ℝ) : |Y j v| ≤ 1 := by
        by_cases h : v j = d₀
        · simp only [Y, mem_singleton_iff, h, indicator_of_mem, Pi.one_apply, abs_le]
          exact ⟨by linarith [hp₀_pos], by linarith [hp₀_pos]⟩
        · simp only [Y, mem_singleton_iff, h, not_false_eq_true, indicator_of_notMem, zero_sub,
            abs_neg, abs_of_pos hp₀_pos, hp0_le1]
      have hY_mean (j : Fin n) : ∫ v, Y j v ∂P_v = 0 := by
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) j
        have hy1 : Integrable (fun w : ℝ ↦ ({d₀} : Set ℝ).indicator (1 : ℝ → ℝ) w - p₀) ν :=
          ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton d₀)).sub
            (integrable_const p₀)
        have hy_map : Integrable (fun w : ℝ ↦ ({d₀} : Set ℝ).indicator (1 : ℝ → ℝ) w - p₀)
            (P_v.map (Function.eval j)) := hmp.map_eq.symm ▸ hy1
        have him := integral_map hmp.measurable.aemeasurable hy_map.aestronglyMeasurable
        rw [hmp.map_eq] at him
        refine him.symm.trans ?_
        rw [integral_sub (f := ({d₀} : Set ℝ).indicator (1 : ℝ → ℝ)) (g := fun _ : ℝ ↦ p₀)
            ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton d₀))
            (integrable_const p₀),
          integral_indicator_one (measurableSet_singleton d₀), integral_const, probReal_univ,
          smul_eq_mul, one_mul]
        simp [p₀]
      have horthY (i j : Fin n) (hij : i ≠ j) : ∫ v, Y i v * Y j v ∂P_v = 0 := by
        have hind : IndepFun (Y i) (Y j) P_v :=
          ((iIndepFun_pi fun _ ↦ aemeasurable_id).comp
            (fun _ w ↦ ({d₀} : Set ℝ).indicator (1 : ℝ → ℝ) w - p₀)
            (fun _ ↦ (measurable_const.indicator (measurableSet_singleton d₀)).sub
              measurable_const)).indepFun hij
        rw [hind.integral_fun_mul_eq_mul_integral (hYm i).aestronglyMeasurable
          (hYm j).aestronglyMeasurable, hY_mean i, zero_mul]
      let SY : (Fin n → ℝ) → ℝ := fun v ↦ ∑ j : Fin n, Y j v
      have hSY2_int : Integrable (fun v ↦ (SY v) ^ 2) P_v :=
        Integrable.of_bound ((Finset.measurable_sum _ fun j _ ↦ hYm j).pow_const 2
          |>.aestronglyMeasurable) ((n : ℝ) ^ 2) (ae_of_all _ fun v ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have hb : |SY v| ≤ n := by
              calc |∑ j : Fin n, Y j v| ≤ ∑ j : Fin n, |Y j v| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hY_bd j v
                _ = n := by simp
            exact pow_le_pow_left₀ (abs_nonneg _) hb 2)
      have hSY2_le : ∫ v, (SY v) ^ 2 ∂P_v ≤ n := by
        have hexp (v : Fin n → ℝ) : (SY v) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, Y i v * Y j v := by
          dsimp [SY]; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦
            Finset.mul_sum _ _ _
        have hij_int (i j : Fin n) : Integrable (fun v ↦ Y i v * Y j v) P_v :=
          Integrable.of_bound ((hYm i).mul (hYm j)).aestronglyMeasurable 1 (ae_of_all _ fun v ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            nlinarith [hY_bd i v, hY_bd j v, abs_nonneg (Y i v), abs_nonneg (Y j v)])
        simp_rw [hexp]
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij_int i j]
        calc ∑ i : Fin n, ∫ v, ∑ j : Fin n, Y i v * Y j v ∂P_v
            = ∑ i : Fin n, ∑ j : Fin n, ∫ v, Y i v * Y j v ∂P_v :=
              Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hij_int i j
          _ = ∑ i : Fin n, ∫ v, (Y i v) ^ 2 ∂P_v := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single i (fun j _ hji ↦ horthY i j hji.symm) (by simp)]
              simp [sq]
          _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              refine (integral_mono (by simpa [sq] using hij_int i i) (integrable_const 1)
                fun v ↦ ?_).trans_eq (by simp)
              rw [← sq_abs]
              nlinarith [hY_bd i v, abs_nonneg (Y i v)]
          _ = n := by simp
      have hcheb : (p₀ * (n : ℝ) / 2) ^ 2 * P_v.real B1 ≤ ∫ v, (SY v) ^ 2 ∂P_v := by
        rw [← integral_indicator_one hB1m, ← integral_const_mul]
        refine integral_mono (((integrable_const _).indicator hB1m).const_mul _) hSY2_int fun v ↦ ?_
        by_cases hv : v ∈ B1
        · rw [indicator_of_mem hv, Pi.one_apply, mul_one]
          have hv' : ((Finset.univ.filter fun j : Fin n ↦ v j = d₀).card : ℝ) <
              p₀ * (n : ℝ) / 2 := hv
          have hlt : ∑ j : Fin n, ({d₀} : Set ℝ).indicator (1 : ℝ → ℝ) (v j) < p₀ * (n : ℝ) / 2 :=
            (hcnt_eq v) ▸ hv'
          have hSY_val : SY v =
              (∑ j : Fin n, ({d₀} : Set ℝ).indicator (1 : ℝ → ℝ) (v j)) - (n : ℝ) * p₀ := by
            simp [SY, Y, Finset.sum_sub_distrib]
          have hprod : 0 ≤ (SY v - p₀ * (n : ℝ) / 2) * (SY v + p₀ * (n : ℝ) / 2) :=
            mul_nonneg_of_nonpos_of_nonpos (by linarith [hp₀_pos, hn_pos]) (by linarith)
          nlinarith
        · rw [indicator_of_notMem hv, mul_zero]; exact sq_nonneg _
      have hn_p0 : 16 / p₀ ^ 2 ≤ (n : ℝ) := by
        have h1 : ⌈16 / p₀ ^ 2⌉₊ ≤ n :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
        exact (Nat.le_ceil _).trans (Nat.cast_le.2 h1)
      have h16 : 16 ≤ (n : ℝ) * p₀ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hp₀_pos)).1 hn_p0
      have hcomb := hcheb.trans hSY2_le
      have hden : 4 * (n : ℝ) ≤ (p₀ * (n : ℝ) / 2) ^ 2 := by
        calc 4 * (n : ℝ) = (16 * (n : ℝ)) / 4 := by ring
          _ ≤ (((n : ℝ) * p₀ ^ 2) * (n : ℝ)) / 4 := by gcongr
          _ = (p₀ * (n : ℝ) / 2) ^ 2 := by ring
      have hmul := mul_le_mul_of_nonneg_right hden (measureReal_nonneg (μ := P_v) (s := B1))
      nlinarith [hn_pos, hcomb]
    let B2 : Set (Fin n → ℝ) := {v | 4 * M_S * √(n : ℝ) < |(∑ j : Fin n, v j) - (n : ℝ) * μ|}
    have hB2m : MeasurableSet B2 :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp
          ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).sub measurable_const))
    have hB2_le : P_v.real (B2 \ B0) ≤ 1 / 4 := by
      let clipS : ℝ → ℝ := (S : Set ℝ).indicator id
      have hclip_m : Measurable clipS := measurable_id.indicator (Finset.measurableSet S)
      have hclip_ae : clipS =ᵐ[ν] id := hae_S.mono fun w hw ↦ Set.indicator_of_mem hw id
      have hclip_bd : ∀ w : ℝ, |clipS w| ≤ M_S := fun w ↦ by
        by_cases hw : w ∈ S
        · simp [clipS, hw, hS_bound w hw]
        · simp [clipS, hw, hMS_pos.le]
      have hμ_le : |μ| ≤ M_S := by
        rw [← hmean]
        calc |∫ w, w ∂ν| ≤ ∫ w, |w| ∂ν := abs_integral_le_integral_abs
          _ = ∫ w, |clipS w| ∂ν := integral_congr_ae (hclip_ae.symm.mono fun _ h ↦ congrArg abs h)
          _ ≤ ∫ _w, M_S ∂ν := integral_mono
              (Integrable.of_bound (continuous_abs.measurable.comp hclip_m).aestronglyMeasurable
                M_S (ae_of_all _ fun w ↦ by
                  rw [Real.norm_eq_abs, abs_abs]; exact hclip_bd w))
              (integrable_const M_S) hclip_bd
          _ = M_S := by simp
      let Z : Fin n → (Fin n → ℝ) → ℝ := fun j v ↦ clipS (v j) - μ
      have hZm (j : Fin n) : Measurable (Z j) :=
        (hclip_m.comp (measurable_pi_apply j)).sub measurable_const
      have hZ_bd (j : Fin n) (v : Fin n → ℝ) : |Z j v| ≤ 2 * M_S :=
        (abs_sub _ _).trans (by linarith [hclip_bd (v j)])
      have hZ_mean (j : Fin n) : ∫ v, Z j v ∂P_v = 0 := by
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) j
        have hci1 : Integrable clipS ν :=
          Integrable.of_bound hclip_m.aestronglyMeasurable M_S (ae_of_all _ fun w ↦ by
            rw [Real.norm_eq_abs]; exact hclip_bd w)
        have hci : Integrable (fun w : ℝ ↦ clipS w - μ) ν := hci1.sub (integrable_const μ)
        have hz_map : Integrable (fun w : ℝ ↦ clipS w - μ) (P_v.map (Function.eval j)) :=
          hmp.map_eq.symm ▸ hci
        have him := integral_map hmp.measurable.aemeasurable hz_map.aestronglyMeasurable
        rw [hmp.map_eq] at him
        refine him.symm.trans ?_
        rw [integral_sub (f := clipS) (g := fun _ : ℝ ↦ μ) hci1 (integrable_const μ),
          integral_congr_ae hclip_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
        dsimp
        rw [hmean, sub_self]
      have horthZ (i j : Fin n) (hij : i ≠ j) : ∫ v, Z i v * Z j v ∂P_v = 0 := by
        have hind : IndepFun (Z i) (Z j) P_v :=
          ((iIndepFun_pi fun _ ↦ aemeasurable_id).comp
            (fun _ w ↦ clipS w - μ) (fun _ ↦ hclip_m.sub measurable_const)).indepFun hij
        rw [hind.integral_fun_mul_eq_mul_integral (hZm i).aestronglyMeasurable
          (hZm j).aestronglyMeasurable, hZ_mean i, zero_mul]
      let SZ : (Fin n → ℝ) → ℝ := fun v ↦ ∑ j : Fin n, Z j v
      have hSZ2_int : Integrable (fun v ↦ (SZ v) ^ 2) P_v :=
        Integrable.of_bound ((Finset.measurable_sum _ fun j _ ↦ hZm j).pow_const 2
          |>.aestronglyMeasurable) ((2 * M_S * n) ^ 2) (ae_of_all _ fun v ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have hb : |SZ v| ≤ 2 * M_S * n := by
              calc |∑ j : Fin n, Z j v| ≤ ∑ j : Fin n, |Z j v| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _j : Fin n, (2 * M_S) := Finset.sum_le_sum fun j _ ↦ hZ_bd j v
                _ = 2 * M_S * n := by simp [mul_comm]
            exact pow_le_pow_left₀ (abs_nonneg _) hb 2)
      have hSZ2_le : ∫ v, (SZ v) ^ 2 ∂P_v ≤ 4 * M_S ^ 2 * (n : ℝ) := by
        have hexp (v : Fin n → ℝ) : (SZ v) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, Z i v * Z j v := by
          dsimp [SZ]; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦
            Finset.mul_sum _ _ _
        have hij_int (i j : Fin n) : Integrable (fun v ↦ Z i v * Z j v) P_v :=
          Integrable.of_bound ((hZm i).mul (hZm j)).aestronglyMeasurable (4 * M_S ^ 2)
            (ae_of_all _ fun v ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              nlinarith [hZ_bd i v, hZ_bd j v, abs_nonneg (Z i v), abs_nonneg (Z j v)])
        simp_rw [hexp]
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij_int i j]
        calc ∑ i : Fin n, ∫ v, ∑ j : Fin n, Z i v * Z j v ∂P_v
            = ∑ i : Fin n, ∑ j : Fin n, ∫ v, Z i v * Z j v ∂P_v :=
              Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hij_int i j
          _ = ∑ i : Fin n, ∫ v, (Z i v) ^ 2 ∂P_v := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single i (fun j _ hji ↦ horthZ i j hji.symm) (by simp)]
              simp [sq]
          _ ≤ ∑ _i : Fin n, (4 * M_S ^ 2) := Finset.sum_le_sum fun i _ ↦ by
              refine (integral_mono (by simpa [sq] using hij_int i i)
                (integrable_const (4 * M_S ^ 2)) fun v ↦ ?_).trans_eq (by simp)
              rw [← sq_abs]
              calc |Z i v| ^ 2 ≤ (2 * M_S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hZ_bd i v) 2
                _ = 4 * M_S ^ 2 := by ring
          _ = 4 * M_S ^ 2 * (n : ℝ) := by simp [mul_comm]
      have hB2_diff_m : MeasurableSet (B2 \ B0) := hB2m.diff hB0m
      have hcheb : (16 * M_S ^ 2 * (n : ℝ)) * P_v.real (B2 \ B0) ≤ ∫ v, (SZ v) ^ 2 ∂P_v := by
        rw [← integral_indicator_one hB2_diff_m, ← integral_const_mul]
        refine integral_mono (((integrable_const _).indicator hB2_diff_m).const_mul _) hSZ2_int
          fun v ↦ ?_
        by_cases hv : v ∈ B2 \ B0
        · rw [indicator_of_mem hv, Pi.one_apply, mul_one]
          have hvS : ∀ j : Fin n, v j ∈ S := not_not.1 hv.2
          have hSZ_eq : SZ v = (∑ j : Fin n, v j) - (n : ℝ) * μ := by
            dsimp [SZ, Z, clipS]
            rw [Finset.sum_sub_distrib]
            congr 1
            · exact Finset.sum_congr rfl fun j _ ↦ Set.indicator_of_mem (hvS j) id
            · simp
          have hgt : 4 * M_S * √(n : ℝ) < |SZ v| := hSZ_eq.symm ▸ hv.1
          have hsq := pow_le_pow_left₀ (by positivity) hgt.le 2
          rw [sq_abs, mul_pow, Real.sq_sqrt hn_pos.le] at hsq
          linarith
        · rw [indicator_of_notMem hv, mul_zero]; exact sq_nonneg _
      have hcomb := hcheb.trans hSZ2_le
      have hpos16 : 0 < 16 * M_S ^ 2 * (n : ℝ) := by positivity
      nlinarith
    have hcompl_sub : GoodVᶜ ⊆ B0 ∪ (B1 ∪ (B2 \ B0)) := fun v hv ↦ by
      by_cases hv0 : v ∈ B0
      · exact Or.inl hv0
      · right
        have hvS : ∀ j : Fin n, v j ∈ S := not_not.1 hv0
        by_cases hv1 : v ∈ B1
        · exact Or.inl hv1
        · right
          refine ⟨?_, hv0⟩
          by_contra hv2
          exact hv ⟨hvS, not_lt.1 hv1, not_lt.1 hv2⟩
    have hB0_r : P_v.real B0 = 0 := by rw [measureReal_def, hB0_null, ENNReal.toReal_zero]
    have hcompl_le : P_v.real GoodVᶜ ≤ 1 / 2 := by
      have hu1 := (measureReal_mono hcompl_sub).trans (measureReal_union_le (μ := P_v) _ _)
      have hu2 := measureReal_union_le (μ := P_v) B1 (B2 \ B0)
      linarith
    rw [← compl_compl GoodV, probReal_compl_eq_one_sub hGoodVm.compl]
    linarith
  refine ⟨Set.univ ×ˢ GoodV, MeasurableSet.univ.prod hGoodVm, ?_, fun ⟨U, v⟩ ⟨_, hv⟩ ↦ ?_⟩
  · rw [twoSidedMeasure_eq_prod, measureReal_prod_prod, probReal_univ, one_mul]
    exact hGoodV_prob
  let K_std : Set (Euc n) :=
    {x | (∑ j : Fin n, v j * (x.ofLp j) ^ 2 ≤ (n : ℝ) * μ) ∧ ‖x‖ ≤ √(n : ℝ) + C}
  have hset_eq : twoSidedSet C μ (U, v) = (orthAct U).symm ⁻¹' K_std := by
    ext x
    simp only [mem_twoSidedSet_iff, K_std, mem_ofPred_eq, Set.mem_preimage,
      inner_twoSidedVec_sq hn1, clipBall_eq_true_iff]
    refine and_congr ?_ (by rw [(orthAct U).symm.norm_map])
    have hdiv : (∑ j : Fin n, v j * ((((orthAct U).symm x).ofLp j) ^ 2 / (n : ℝ))) =
        (∑ j : Fin n, v j * (((orthAct U).symm x).ofLp j) ^ 2) / (n : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_div_assoc _ _ _).symm
    rw [hdiv, div_le_iff₀ hn_pos, mul_comm]
  rw [hset_eq, distToConvex_orthAct_symm_preimage]
  let K_unc : Set (Euc n) := {x | ∑ j : Fin n, v j * (x.ofLp j) ^ 2 ≤ (n : ℝ) * μ}
  have hclip_tail : gaussianVol {x : Euc n | √(n : ℝ) + C < ‖x‖} ≤ κ := by
    set t_c : ℝ := C ^ 2 / 2
    have ht_c_pos : 0 < t_c := by dsimp [t_c]; positivity
    have hsub_t : {x : Euc n | √(n : ℝ) + C < ‖x‖} ⊆
        {x : Euc n | 2 * √((n : ℝ) * t_c) + 2 * t_c ≤ ‖x‖ ^ 2 - (n : ℝ)} := fun x hx ↦ by
      have hx' : √(n : ℝ) + C < ‖x‖ := hx
      have hsq : (√(n : ℝ) + C) ^ 2 ≤ ‖x‖ ^ 2 :=
        (sq_le_sq₀ (by positivity) (norm_nonneg x)).2 hx'.le
      have hexp : (√(n : ℝ) + C) ^ 2 = (n : ℝ) + 2 * C * √(n : ℝ) + C ^ 2 := by
        rw [add_sq, Real.sq_sqrt hn_pos.le]; ring
      have hst : √t_c ≤ C := by
        dsimp [t_c]
        rw [Real.sqrt_le_iff]
        exact ⟨hC_pos.le, by nlinarith⟩
      have hnt : 2 * √((n : ℝ) * t_c) ≤ 2 * C * √(n : ℝ) := by
        calc 2 * √((n : ℝ) * t_c) = (2 * √(n : ℝ)) * √t_c := by
              rw [Real.sqrt_mul hn_pos.le]; ring
          _ ≤ (2 * √(n : ℝ)) * C := mul_le_mul_of_nonneg_left hst (by positivity)
          _ = 2 * C * √(n : ℝ) := by ring
      have h2tc : 2 * t_c = C ^ 2 := by dsimp [t_c]; ring
      change 2 * √((n : ℝ) * t_c) + 2 * t_c ≤ ‖x‖ ^ 2 - (n : ℝ)
      linarith
    have hlaw : (gaussianMeasure n).map (fun x : Euc n ↦ ‖x‖ ^ 2) =
        TauCeti.Probability.chiSquaredMeasure n := by
      rw [gaussianMeasure_eq_stdGaussian, TauCeti.Probability.stdGaussian_map_norm_sq,
        finrank_euclideanSpace_fin]
    calc gaussianVol {x : Euc n | √(n : ℝ) + C < ‖x‖}
        ≤ (gaussianMeasure n).real
            {x : Euc n | 2 * √((n : ℝ) * t_c) + 2 * t_c ≤ ‖x‖ ^ 2 - (n : ℝ)} :=
          measureReal_mono hsub_t
      _ = (TauCeti.Probability.chiSquaredMeasure n).real
            {y : ℝ | 2 * √((n : ℝ) * t_c) + 2 * t_c ≤ y - (n : ℝ)} := by
          rw [← hlaw, map_measureReal_apply (by fun_prop)
            (measurableSet_le measurable_const (by fun_prop))]
          rfl
      _ ≤ Real.exp (-t_c) := chiSquared_upper_tail hn1 ht_c_pos
      _ ≤ κ := by
          have ht_ge : Real.log (1 / κ) ≤ t_c := by
            dsimp [t_c, C]
            rw [Real.sq_sqrt (by positivity)]
            linarith [le_max_left (Real.log (1 / κ)) 1]
          calc Real.exp (-t_c) ≤ Real.exp (-Real.log (1 / κ)) := Real.exp_le_exp.2 (by linarith)
            _ = κ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  suffices hunc_ge : 2 * κ ≤ distToConvex K_unc by
    refine le_distToConvex_iff.2 fun L hL ↦ ?_
    obtain ⟨M_c, hMc_m, hsub_c, hvol_c⟩ := exists_measurable_superset_symmDiff K_std L
    have hdiff_sub : symmDiff K_unc L ⊆ M_c ∪ {x : Euc n | √(n : ℝ) + C < ‖x‖} := fun x hx ↦ by
      by_cases hball : ‖x‖ ≤ √(n : ℝ) + C
      · left
        apply hsub_c
        rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · exact Or.inl ⟨⟨hx1, hball⟩, hx2⟩
        · exact Or.inr ⟨hx1, fun h ↦ hx2 h.1⟩
      · exact Or.inr (not_le.1 hball)
    have h1 := (hunc_ge.trans (distToConvex_le_of_convex K_unc hL)).trans
      ((gaussianVol_mono hdiff_sub).trans
        (measureReal_union_le (μ := gaussianMeasure n) M_c _))
    simp only [gaussianVol_eq_measureReal] at h1 hvol_c hclip_tail ⊢
    linarith
  obtain ⟨hv_S, hm_lb, hv_sum⟩ := hv
  have hm_ge_req : m_req ≤ (Finset.univ.filter fun j : Fin n ↦ v j = d₀).card := by
    have h1 : (m_req : ℝ) ≤ p₀ * (n : ℝ) / 2 := by
      have hn_req : ⌈(2 * (m_req : ℝ)) / p₀⌉₊ ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      have hr := (Nat.le_ceil _).trans (Nat.cast_le.2 hn_req)
      rw [div_le_iff₀ hp₀_pos] at hr
      linarith
    exact Nat.cast_le.1 (h1.trans hm_lb)
  exact distToConvex_twoSided_unclipped_ge hn_pos rfl ha₀_pos hMS_pos hp₀_pos rfl hp_io rfl
    hm_io1 hS_bound h_io hv_S hm_lb (le_trans (le_max_left _ _) hm_ge_req)
    (le_trans (le_max_right _ _) hm_ge_req) hv_sum

/-- **Lemma 37 (`lem:nofarfromconvex`, `two-sided-nonadaptive.tex:177-180`)**:
for any finitely-supported probability distribution $\nu_{\mathrm{no}}$ with
$\nu_{\mathrm{no}}((-\infty, 0)) > 0$ and mean $\mu$ (in particular $\mu > 0$), there exist
constants $\kappa > 0$ and $C > 0$ such that for all sufficiently large $n$, a random set
$\boldsymbol{K} \sim \mathcal{D}_{\mathrm{no}}$ is $\kappa$-far from convex with probability at
least $1 / 2$. -/
theorem lem_nofarfromconvex {μ : ℝ} {S : Finset ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hsupp : ν (S : Set ℝ)ᶜ = 0) (hneg : 0 < ν.real (Iio 0))
    (hmean : ∫ v, v ∂ν = μ) :
    ∃ (κ C : ℝ) (n₀ : ℕ), 0 < κ ∧ 0 < C ∧
      ∀ n ≥ n₀,
        (1 / 2 : ℝ) ≤ (twoSidedMeasure n ν).real {ω | κ ≤ distToConvex (twoSidedSet C μ ω)} := by
  obtain ⟨κ, C, n₀, hκ, hC, hG⟩ := exists_measurable_goodNo_twoSided hsupp hneg hmean
  refine ⟨κ, C, n₀, hκ, hC, fun n hn ↦ ?_⟩
  obtain ⟨Gno, _, hp, hfar⟩ := hG n hn
  exact hp.trans (measureReal_mono hfar)

end Papers.arxiv_2410_17958
