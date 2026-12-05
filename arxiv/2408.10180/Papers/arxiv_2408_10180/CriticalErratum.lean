module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho-Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces III",
   arXiv:2408.10180, https://arxiv.org/abs/2408.10180, DOI:
   https://doi.org/10.1016/j.jmaa.2024.129023. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10180.CriticalEstimates
public import Papers.arxiv_2408_10180.IntervalBMO

import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Critical-Case Domain-Mismatch Counterexample for the Swapped-Subscript Display

Constructs the singular power witness $f_p(s) = \mathbf{1}_{(1/2, 1)}(s)(s - 1/2)^{-1/(2p)}$ on
$(0, 1)$ for $p > 1$, proving that $f_p \in L^p(0, 1; \mathbb{R})$ while both its interval BMO
seminorm and its $K_\gamma(0, 1; \mathbb{R})$ norm diverge (`= ⊤`) for all $\gamma \in \mathbb{R}$,
whereas $\|J_{0, t}^{1/p} f_p\|_{K_\gamma(0, 1; \mathbb{R})} > 0$ for every $\gamma \ge (p - 1)/p$.
Rescaling to $(t_0, t_1)$ ($t_0 < t_1$) along a nonzero vector $x \in X$ establishes
$L^p(t_0, t_1; X) \not\subseteq BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ on every nontrivial
normed space.

## Main declarations

- `Papers.«arxiv-2408.10180».criticalErratumWitness`,
  `Papers.«arxiv-2408.10180».memLp_criticalErratumWitness`: singular power witness $f_p \in
  L^p(0, 1; \mathbb{R})$ for $p > 1$.
- `Papers.«arxiv-2408.10180».eLpNorm_two_mul_criticalErratumWitness_eq_top`,
  `Papers.«arxiv-2408.10180».krENorm_criticalErratumWitness_eq_top`,
  `Papers.«arxiv-2408.10180».not_memKR_criticalErratumWitness`: divergence of the $L^{2p}$ and
  $K_\gamma$ norms of $f_p$ for all $\gamma \in \mathbb{R}$.
- `Papers.«arxiv-2408.10180».intervalBMOENorm_criticalErratumWitness_eq_top`,
  `Papers.«arxiv-2408.10180».not_memIntervalBMO_criticalErratumWitness`: divergence of the interval
  BMO seminorm of $f_p$ on $(0, 1)$.
- `Papers.«arxiv-2408.10180».krNorm_riemannLiouvilleIntegral_criticalErratumWitness_pos`,
  `Papers.«arxiv-2408.10180».exists_memLp_bmoENorm_and_krENorm_eq_top`: strict positivity
  $\|J_{0, t}^{1/p} f_p\|_{K_\gamma(0, 1; \mathbb{R})} > 0$ alongside simultaneous BMO and
  $K_\gamma$ divergence on $L^p(0, 1; \mathbb{R})$ for $\gamma \ge (p - 1)/p$.
- `Papers.«arxiv-2408.10180».not_lpSubmodule_le_krSubmodule`,
  `Papers.«arxiv-2408.10180».not_lpSubmodule_le_intervalBMOSubmodule`,
  `Papers.«arxiv-2408.10180».not_lpSubmodule_le_intervalBMOSubmodule_inf_krSubmodule`: vector-valued
  domain non-inclusions $L^p(t_0, t_1; X) \not\subseteq BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$
  when `[Nontrivial X]`, $p > 1$, and $t_0 < t_1$.

## Source correspondence

* `main.tex` (Section 5, final theorem, lines 635–640, swapped-norm
  display on line 637): `Papers.«arxiv-2408.10180».criticalErratumWitness`,
  `Papers.«arxiv-2408.10180».exists_memLp_bmoENorm_and_krENorm_eq_top`,
  `Papers.«arxiv-2408.10180».not_lpSubmodule_le_intervalBMOSubmodule_inf_krSubmodule`.

## Formalization notes

1. **Swapped domain and codomain norms in the final theorem (`main.tex` line 637)**: In the final
   theorem, the display $\|J_{t_0, t}^{1/p} f\|_{K_\gamma(t_0, t_1; X)} \le K \|f\|_\gamma$
   swaps the domain norm $\|\cdot\|_{L^p(t_0, t_1; X)}$ and codomain norm
   $\|\cdot\|_\gamma = [\cdot]_{BMO} + \|\cdot\|_{K_\gamma}$, leaving the right-hand side codomain
   norm undefined/divergent ($= \infty$) on functions
   $f \in L^p(t_0, t_1; X) \setminus (BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X))$ while
   $\|J_{0, t}^{1/p} f\|_{K_\gamma} > 0$
   (`Papers.«arxiv-2408.10180».exists_memLp_bmoENorm_and_krENorm_eq_top`,
   `Papers.«arxiv-2408.10180».not_lpSubmodule_le_intervalBMOSubmodule_inf_krSubmodule`). The
   repaired operator bound $\|J_{t_0, t}^{1/p} f\|_\gamma \le K \|f\|_{L^p(t_0, t_1; X)}$ is proved
   in `CriticalCase.lean`.
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Scalar witness on $(0, 1)$ -/

/-- Singular power witness $f_p(s) = \mathbf{1}_{(1/2, 1)}(s) (s - 1/2)^{-1/(2p)}$ on $(0, 1)$
demonstrating that $L^p(0, 1; \mathbb{R})$ is outside $BMO(0, 1; \mathbb{R}) \cap
K_\gamma(0, 1; \mathbb{R})$ while $J_{0, t}^{1/p} f_p$ has positive $K_\gamma$ norm ($p > 1$). -/
noncomputable def criticalErratumWitness (p : ℝ) (s : ℝ) : ℝ :=
  (Ioo (1 / 2 : ℝ) 1).indicator (fun u ↦ (u - 1 / 2) ^ (-1 / (2 * p))) s

lemma criticalErratumWitness_def (p s : ℝ) :
    criticalErratumWitness p s =
      (Ioo (1 / 2 : ℝ) 1).indicator (fun u ↦ (u - 1 / 2) ^ (-1 / (2 * p))) s := by
  rfl

@[simp, grind =]
theorem criticalErratumWitness_apply (p s : ℝ) :
    criticalErratumWitness p s =
      (Ioo (1 / 2 : ℝ) 1).indicator (fun u ↦ (u - 1 / 2) ^ (-1 / (2 * p))) s := by
  rfl

private lemma measurable_criticalErratumWitness (p : ℝ) :
    Measurable (criticalErratumWitness p) :=
  (((measurable_id.sub_const (1 / 2 : ℝ)).pow_const (-1 / (2 * p)))).indicator measurableSet_Ioo

private lemma stronglyMeasurable_criticalErratumWitness (p : ℝ) :
    StronglyMeasurable (criticalErratumWitness p) :=
  (measurable_criticalErratumWitness p).stronglyMeasurable

private lemma lintegral_rpow_criticalErratumWitness {p r : ℝ} (hr : 0 < r) :
    ∫⁻ s in Ioo (0 : ℝ) 1, ‖criticalErratumWitness p s‖ₑ ^ r =
      ∫⁻ w in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (w ^ (-r / (2 * p))) := by
  have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by norm_num) le_rfl
  have hind : (fun s : ℝ ↦ ‖criticalErratumWitness p s‖ₑ ^ r) =
      (Ioo (1 / 2 : ℝ) 1).indicator fun s ↦ ENNReal.ofReal ((s - 1 / 2) ^ (-r / (2 * p))) := by
    ext s
    by_cases hs : s ∈ Ioo (1 / 2 : ℝ) 1
    · have hs0 : 0 < s - 1 / 2 := sub_pos.mpr hs.1
      rw [criticalErratumWitness_apply, indicator_of_mem hs, indicator_of_mem hs, ← ofReal_norm,
        Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs0 _), ← Real.rpow_mul hs0.le,
        show -1 / (2 * p) * r = -r / (2 * p) by ring]
    · rw [criticalErratumWitness_apply, indicator_of_notMem hs, indicator_of_notMem hs,
        eNorm_zero, ENNReal.zero_rpow_of_pos hr]
  rw [hind, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left hsub, ← lintegral_indicator measurableSet_Ioo]
  let g : ℝ → ℝ≥0∞ :=
    (Ioo (0 : ℝ) (1 / 2)).indicator fun w ↦ ENNReal.ofReal (w ^ (-r / (2 * p)))
  have hshift : (Ioo (1 / 2 : ℝ) 1).indicator
      (fun s ↦ ENNReal.ofReal ((s - 1 / 2) ^ (-r / (2 * p)))) = fun s ↦ g (s - 1 / 2) := by
    ext s
    have hmem : s ∈ Ioo (1 / 2 : ℝ) 1 ↔ s - 1 / 2 ∈ Ioo (0 : ℝ) (1 / 2) := by
      simp only [mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases hs : s ∈ Ioo (1 / 2 : ℝ) 1
    · dsimp only [g]; rw [indicator_of_mem hs, indicator_of_mem (hmem.mp hs)]
    · dsimp only [g]; rw [indicator_of_notMem hs, indicator_of_notMem (mt hmem.mpr hs)]
  rw [hshift, lintegral_sub_right_eq_self g (1 / 2), lintegral_indicator measurableSet_Ioo]

/-- For every $p > 1$, `criticalErratumWitness p` belongs to $L^p(0, 1; \mathbb{R})$. -/
theorem memLp_criticalErratumWitness {p : ℝ} (hp : 1 < p) :
    MemLp (criticalErratumWitness p) (ENNReal.ofReal p) (volume.restrict (Ioo 0 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmeas := (stronglyMeasurable_criticalErratumWitness p).aestronglyMeasurable
    (μ := volume.restrict (Ioo 0 1))
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp0.le]
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) ?_
  rw [lintegral_rpow_criticalErratumWitness hp0,
    show -p / (2 * p) = (-1 / 2 : ℝ) by field_simp [hp0.ne'],
    TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num : (-1 : ℝ) < -1 / 2) (by norm_num)]
  exact ENNReal.ofReal_ne_top

/-- At exponent $r = 2p$, the $L^{2p}(0, 1; \mathbb{R})$ seminorm of `criticalErratumWitness p`
is infinite ($p > 1$). -/
theorem eLpNorm_two_mul_criticalErratumWitness_eq_top {p : ℝ} (hp : 1 < p) :
    eLpNorm (criticalErratumWitness p) (ENNReal.ofReal (2 * p))
      (volume.restrict (Ioo 0 1)) = ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hr0 : 0 < 2 * p := by positivity
  have hmeas := (stronglyMeasurable_criticalErratumWitness p).aestronglyMeasurable
    (μ := volume.restrict (Ioo 0 1))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hr0.le,
    ENNReal.rpow_eq_top_iff_of_pos (one_div_pos.mpr hr0),
    lintegral_rpow_criticalErratumWitness hr0,
    show -(2 * p) / (2 * p) = (-1 : ℝ) by field_simp [hp0.ne']]
  by_contra hne
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] fun w : ℝ ↦ w ^ (-1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact Real.rpow_nonneg hw.1.le (-1)
  have hint : IntegrableOn (fun w : ℝ ↦ w ^ (-1 : ℝ)) (Ioo 0 (1 / 2)) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn).mp hne
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hint
  linarith

/-- For all $p > 1$ and $\gamma \in \mathbb{R}$, `krENorm γ 0 1 (criticalErratumWitness p) = ⊤`. -/
theorem krENorm_criticalErratumWitness_eq_top {p : ℝ} (hp : 1 < p) (γ : ℝ) :
    krENorm γ 0 1 (criticalErratumWitness p) = ⊤ := by
  have hr1 : 1 ≤ 2 * p := by linarith
  have hr0 : 0 < 2 * p := by linarith
  have hle := le_krENorm_of_one_le (γ := γ) (t₀ := 0) (t₁ := 1) hr1 (criticalErratumWitness p)
  rw [eLpNorm_two_mul_criticalErratumWitness_eq_top hp,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr0 (-γ))).ne'] at hle
  exact top_le_iff.mp hle

/-- For every $p > 1$ and $\gamma \in \mathbb{R}$, `criticalErratumWitness p` does not belong to
$K_\gamma(0, 1; \mathbb{R})$. -/
theorem not_memKR_criticalErratumWitness {p : ℝ} (hp : 1 < p) (γ : ℝ) :
    ¬ MemKR γ 0 1 (criticalErratumWitness p) :=
  fun h ↦ h.krENorm_ne_top (krENorm_criticalErratumWitness_eq_top hp γ)

/-- For every $p > 1$, `intervalBMOENorm 0 1 (criticalErratumWitness p) = ⊤`. -/
theorem intervalBMOENorm_criticalErratumWitness_eq_top {p : ℝ} (hp : 1 < p) :
    intervalBMOENorm 0 1 (criticalErratumWitness p) = ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hint_01 : IntegrableOn (criticalErratumWitness p) (Ioo 0 1) := by
    have : Fact (volume (Ioo (0 : ℝ) 1) < ∞) := ⟨measure_Ioo_lt_top⟩
    exact memLp_one_iff_integrable.mp
      ((memLp_criticalErratumWitness hp).mono_exponent (ENNReal.one_le_ofReal.mpr hp.le))
  have hsub_osc : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ENNReal.ofReal ((1 / 4) * δ ^ (-1 / (2 * p))) ≤
        intervalBMOENorm 0 1 (criticalErratumWitness p) := by
    intro δ hδ0 hδ4
    let a := (1 / 2 : ℝ) - δ; let b := (1 / 2 : ℝ) + δ
    have ha : 0 < a := by dsimp [a]; linarith
    have hab : a < b := by dsimp [a, b]; linarith
    have hb : b < 1 := by dsimp [b]; linarith
    have hba : b - a = 2 * δ := by dsimp [a, b]; ring
    let avg := ⨍ u in Icc a b, criticalErratumWitness p u
    have havg_ge : (1 / 2) * δ ^ (-1 / (2 * p)) ≤ avg := by
      have hint_ab : IntegrableOn (criticalErratumWitness p) (Icc a b) := by
        rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact hint_01.mono_set (Ioo_subset_Ioo ha.le hb.le)
      have hsub_r : Ioo (1 / 2 : ℝ) b ⊆ Icc a b :=
        fun u hu ↦ ⟨by dsimp [a]; linarith [hu.1], hu.2.le⟩
      have hnn (u : ℝ) : 0 ≤ criticalErratumWitness p u := by
        by_cases hu : u ∈ Ioo (1 / 2 : ℝ) 1
        · rw [criticalErratumWitness_apply, indicator_of_mem hu]
          exact Real.rpow_nonneg (sub_pos.mpr hu.1).le _
        · rw [criticalErratumWitness_apply, indicator_of_notMem hu]
      have hint_r : ∫ _ in Ioo (1 / 2 : ℝ) b, δ ^ (-1 / (2 * p)) ≤
          ∫ u in Icc a b, criticalErratumWitness p u := by
        refine (setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
          (hint_ab.mono_set hsub_r) measurableSet_Ioo fun u hu ↦ ?_).trans
          (setIntegral_mono_set hint_ab (Eventually.of_forall hnn) (Eventually.of_forall hsub_r))
        have hu_mem : u ∈ Ioo (1 / 2 : ℝ) 1 := ⟨hu.1, hu.2.trans hb⟩
        rw [criticalErratumWitness_apply, indicator_of_mem hu_mem]
        exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu.1) (by dsimp [b] at hu; linarith [hu.2])
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      have hconst_r : ∫ _ in Ioo (1 / 2 : ℝ) b, δ ^ (-1 / (2 * p)) =
          δ * δ ^ (-1 / (2 * p)) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          show b - 1 / 2 = δ by dsimp [b]; ring, ENNReal.toReal_ofReal hδ0.le, smul_eq_mul]
      dsimp [avg]; rw [setAverage_eq, Real.volume_real_Icc_of_le hab.le, hba, smul_eq_mul]
      calc (1 / 2) * δ ^ (-1 / (2 * p))
          = (2 * δ)⁻¹ * (δ * δ ^ (-1 / (2 * p))) := by field_simp [hδ0.ne']
        _ ≤ (2 * δ)⁻¹ * ∫ u in Icc a b, criticalErratumWitness p u :=
            mul_le_mul_of_nonneg_left (hconst_r ▸ hint_r) (by positivity)
    have hl_le : ENNReal.ofReal ((1 / 2) * δ ^ (-1 / (2 * p))) * ENNReal.ofReal δ ≤
        ∫⁻ s in Icc a b, ‖criticalErratumWitness p s - avg‖ₑ := by
      calc ENNReal.ofReal ((1 / 2) * δ ^ (-1 / (2 * p))) * ENNReal.ofReal δ
          = ∫⁻ _ in Icc a (1 / 2), ENNReal.ofReal ((1 / 2) * δ ^ (-1 / (2 * p))) := by
              rw [setLIntegral_const, Real.volume_Icc,
                show (1 / 2 : ℝ) - a = δ by dsimp [a]; ring]
        _ ≤ ∫⁻ s in Icc a (1 / 2), ‖criticalErratumWitness p s - avg‖ₑ := by
              refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
              have hnot : s ∉ Ioo (1 / 2 : ℝ) 1 := fun h ↦ h.1.not_ge hs.2
              have havg_nn : 0 ≤ avg :=
                ((by positivity : 0 ≤ (1 / 2) * δ ^ (-1 / (2 * p)))).trans havg_ge
              rw [criticalErratumWitness_apply, indicator_of_notMem hnot, zero_sub, eNorm_neg,
                ← ofReal_norm, Real.norm_of_nonneg havg_nn]
              exact ENNReal.ofReal_le_ofReal havg_ge
        _ ≤ ∫⁻ s in Icc a b, ‖criticalErratumWitness p s - avg‖ₑ :=
              lintegral_mono_set (Icc_subset_Icc_right (by dsimp [b]; linarith))
    refine le_trans ?_ (setLAverage_Icc_le_intervalBMOENorm ha hab hb (criticalErratumWitness p))
    rw [setLAverage_eq, Real.volume_Icc, hba]
    refine (ENNReal.div_le_div_right hl_le _).trans_eq' ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1; field_simp [hδ0.ne']; ring
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  have htend : Tendsto (fun δ : ℝ ↦ (1 / 4 : ℝ) * δ ^ (-1 / (2 * p))) (𝓝[>] 0) atTop := by
    have hpow : Tendsto (fun δ : ℝ ↦ δ ^ (-1 / (2 * p))) (𝓝[>] 0) atTop := by
      refine ((tendsto_rpow_atTop (by positivity : 0 < 1 / (2 * p))).comp
        tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      dsimp only [Function.comp_apply]
      rw [Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le, neg_div]
    exact hpow.const_mul_atTop (by norm_num)
  obtain ⟨δ, hδM, hδ_mem⟩ := ((htend.eventually_ge_atTop (M : ℝ)).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  exact (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal hδM).trans
    (hsub_osc δ hδ_mem.1 hδ_mem.2)

/-- For every $p > 1$, `criticalErratumWitness p` does not belong to $BMO(0, 1; \mathbb{R})$. -/
theorem not_memIntervalBMO_criticalErratumWitness {p : ℝ} (hp : 1 < p) :
    ¬ MemIntervalBMO 0 1 (criticalErratumWitness p) :=
  fun h ↦ h.intervalBMOENorm_ne_top (intervalBMOENorm_criticalErratumWitness_eq_top hp)

private lemma riemannLiouvilleIntegral_criticalErratumWitness_eq_of_gt {p x : ℝ}
    (hp : 1 < p) (hx1 : 1 / 2 < x) (hx2 : x < 1) :
    riemannLiouvilleIntegral (1 / p) 0 (criticalErratumWitness p) x =
      Real.Gamma (-1 / (2 * p) + 1) / Real.Gamma (1 / (2 * p) + 1) *
        (x - 1 / 2) ^ (1 / (2 * p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα : 0 < 1 / p := one_div_pos.mpr hp0
  have hβ : -1 < -1 / (2 * p) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hind : EqOn (fun s ↦ ((x - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) •
        criticalErratumWitness p s)
      ((Ioo (1 / 2 : ℝ) x).indicator fun s ↦
        ((x - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) • (s - 1 / 2) ^ (-1 / (2 * p)))
      (Ioo 0 x) := by
    intro s hs; dsimp only
    by_cases hs1 : 1 / 2 < s
    · have hmem1 : s ∈ Ioo (1 / 2 : ℝ) 1 := ⟨hs1, hs.2.trans hx2⟩
      have hmem2 : s ∈ Ioo (1 / 2 : ℝ) x := ⟨hs1, hs.2⟩
      rw [criticalErratumWitness_apply, indicator_of_mem hmem1, indicator_of_mem hmem2]
    · have hnot1 : s ∉ Ioo (1 / 2 : ℝ) 1 := fun h ↦ hs1 h.1
      have hnot2 : s ∉ Ioo (1 / 2 : ℝ) x := fun h ↦ hs1 h.1
      rw [criticalErratumWitness_apply, indicator_of_notMem hnot1, indicator_of_notMem hnot2,
        smul_zero]
  have hsub : Ioo (1 / 2 : ℝ) x ⊆ Ioo 0 x := Ioo_subset_Ioo_left (by norm_num)
  have heq : riemannLiouvilleIntegral (1 / p) 0 (criticalErratumWitness p) x =
      riemannLiouvilleIntegral (1 / p) (1 / 2) (fun s ↦ (s - 1 / 2) ^ (-1 / (2 * p))) x := by
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
      setIntegral_congr_fun measurableSet_Ioo hind, setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right hsub]
  rw [heq, riemannLiouvilleIntegral_sub_rpow hα hβ hx1,
    show 1 / p + -1 / (2 * p) = 1 / (2 * p) by field_simp [hp0.ne']; ring]

/-- For $p > 1$ and $\gamma \ge (p - 1) / p$, the critical fractional integral of
`criticalErratumWitness p` has strictly positive $K_\gamma(0, 1; \mathbb{R})$ norm. -/
theorem krNorm_riemannLiouvilleIntegral_criticalErratumWitness_pos {p γ : ℝ}
    (hp : 1 < p) (hγ : (p - 1) / p ≤ γ) :
    0 < krNorm γ 0 1 (riemannLiouvilleIntegral (1 / p) 0 (criticalErratumWitness p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hkr : MemKR γ 0 1 (riemannLiouvilleIntegral (1 / p) 0 (criticalErratumWitness p)) :=
    memKR_riemannLiouvilleIntegral_inv hp hγ (memLp_criticalErratumWitness hp)
  refine lt_of_lt_of_le ?_ (integral_norm_le_krNorm hkr)
  have harg1 : 0 < -1 / (2 * p) + 1 := by
    have : 1 / (2 * p) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [neg_div]; linarith
  have hG_num : 0 < Real.Gamma (-1 / (2 * p) + 1) := Real.Gamma_pos_of_pos harg1
  have hG_den : 0 < Real.Gamma (1 / (2 * p) + 1) := Real.Gamma_pos_of_pos (by positivity)
  let c := Real.Gamma (-1 / (2 * p) + 1) / Real.Gamma (1 / (2 * p) + 1) *
    (1 / 4 : ℝ) ^ (1 / (2 * p))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hsub : Ioo (3 / 4 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by norm_num) le_rfl
  have hlow : ∫ _ in Ioo (3 / 4 : ℝ) 1, c ≤
      ∫ x in Ioo (0 : ℝ) 1,
        ‖riemannLiouvilleIntegral (1 / p) 0 (criticalErratumWitness p) x‖ := by
    refine (setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
      ((hkr.integrableOn.mono_set hsub).norm) measurableSet_Ioo fun x hx ↦ ?_).trans
      (setIntegral_mono_set hkr.integrableOn.norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub))
    rw [riemannLiouvilleIntegral_criticalErratumWitness_eq_of_gt hp (by linarith [hx.1]) hx.2]
    have hx_sub : 0 ≤ x - 1 / 2 := by linarith [hx.1]
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) (by linarith [hx.1]) (by positivity)) (by positivity)
  have hint_c : 0 < ∫ _ in Ioo (3 / 4 : ℝ) 1, c := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num),
      smul_eq_mul]
    linarith
  exact hint_c.trans_le hlow

/-- **Domain-mismatch witness on $(0, 1)$ (`main.tex` line 637)**: for $p > 1$ and
$\gamma \ge (p - 1) / p$, there exists $f \in L^p(0, 1; \mathbb{R})$ whose interval BMO seminorm
and $K_\gamma(0, 1; \mathbb{R})$ norm both diverge to $\infty$ (`= ⊤`, so $f \notin BMO$ and
$f \notin K_\gamma$), while $\|J_{0, t}^{1/p} f\|_{K_\gamma(0, 1; \mathbb{R})} > 0$. -/
theorem exists_memLp_bmoENorm_and_krENorm_eq_top {p γ : ℝ} (hp : 1 < p) (hγ : (p - 1) / p ≤ γ) :
    ∃ f : ℝ → ℝ,
      MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo 0 1)) ∧
      intervalBMOENorm 0 1 f = ⊤ ∧
      krENorm γ 0 1 f = ⊤ ∧
      ¬ MemIntervalBMO 0 1 f ∧
      ¬ MemKR γ 0 1 f ∧
      0 < krNorm γ 0 1 (riemannLiouvilleIntegral (1 / p) 0 f) :=
  ⟨criticalErratumWitness p, memLp_criticalErratumWitness hp,
    intervalBMOENorm_criticalErratumWitness_eq_top hp,
    krENorm_criticalErratumWitness_eq_top hp γ,
    not_memIntervalBMO_criticalErratumWitness hp,
    not_memKR_criticalErratumWitness hp γ,
    krNorm_riemannLiouvilleIntegral_criticalErratumWitness_pos hp hγ⟩

/-! ### Vector-valued domain non-inclusions on $(t_0, t_1)$ -/

section VectorValuedNonInclusion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma eLpNorm_criticalErratumWitness_comp_affine_smul {p r t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hr : 0 < r) (x : X) :
    eLpNorm (fun s ↦ criticalErratumWitness p ((s - t₀) / (t₁ - t₀)) • x)
      (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) =
        ENNReal.ofReal ((t₁ - t₀) ^ (1 / r) * ‖x‖) *
          eLpNorm (criticalErratumWitness p) (ENNReal.ofReal r) (volume.restrict (Ioo 0 1)) := by
  have hd : 0 < t₁ - t₀ := sub_pos.mpr ht
  let d := t₁ - t₀
  let T : ℝ → ℝ := fun s ↦ d⁻¹ * (s - t₀)
  have hT_eq (s : ℝ) : (s - t₀) / (t₁ - t₀) = T s := div_eq_inv_mul (s - t₀) d
  have hT_meas : Measurable T := by fun_prop
  have hmap : (volume : Measure ℝ).map T = ENNReal.ofReal d • volume := by
    rw [show T = (d⁻¹ * ·) ∘ (· - t₀) from rfl,
      ← Measure.map_map (measurable_const_mul _) (measurable_sub_const _),
      map_sub_right_eq_self, Real.map_volume_mul_left (inv_ne_zero hd.ne'), inv_inv, abs_of_pos hd]
  have hpre : T ⁻¹' Ioo 0 1 = Ioo t₀ t₁ := by
    ext s; simp only [mem_preimage, mem_Ioo, T, ← hT_eq, lt_div_iff₀ hd, div_lt_iff₀ hd,
      zero_mul, one_mul]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hφ_meas := measurable_criticalErratumWitness p
  have hg_sm : StronglyMeasurable
      (fun s ↦ criticalErratumWitness p ((s - t₀) / (t₁ - t₀)) • x) := by
    simp_rw [hT_eq]
    exact ((hφ_meas.comp hT_meas).stronglyMeasurable.smul stronglyMeasurable_const)
  let F : ℝ → ℝ≥0∞ := fun u ↦ (‖criticalErratumWitness p u‖ₑ * ‖x‖ₑ) ^ r
  have hF_meas : Measurable F := (hφ_meas.eNorm.mul measurable_const).pow_const r
  have hlint : ∫⁻ s in Ioo t₀ t₁,
      ‖criticalErratumWitness p ((s - t₀) / (t₁ - t₀)) • x‖ₑ ^ r =
        ENNReal.ofReal (d * ‖x‖ ^ r) *
          ∫⁻ u in Ioo 0 1, ‖criticalErratumWitness p u‖ₑ ^ r := by
    have hcomp : ∫⁻ s in Ioo t₀ t₁,
        ‖criticalErratumWitness p ((s - t₀) / (t₁ - t₀)) • x‖ₑ ^ r =
          ∫⁻ u in Ioo 0 1, F u ∂(volume.map T) := by
      rw [setLIntegral_map measurableSet_Ioo hF_meas hT_meas, hpre]
      exact lintegral_congr fun s ↦ by dsimp [F]; rw [hT_eq, eNorm_smul]
    rw [hcomp, hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    have hpull : ∫⁻ u in Ioo 0 1, F u =
        ENNReal.ofReal (‖x‖ ^ r) * ∫⁻ u in Ioo 0 1, ‖criticalErratumWitness p u‖ₑ ^ r := by
      have hpt (u : ℝ) : F u = ENNReal.ofReal (‖x‖ ^ r) * ‖criticalErratumWitness p u‖ₑ ^ r := by
        dsimp [F]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, mul_comm, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hr.le]
      simp_rw [hpt]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hpull, ← mul_assoc, ← ENNReal.ofReal_mul hd.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
      hg_sm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
      hφ_meas.stronglyMeasurable.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le, hlint,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hr.le),
    Real.mul_rpow hd.le (by positivity), ← Real.rpow_mul (norm_nonneg x),
    mul_one_div_cancel hr.ne', Real.rpow_one]

/-- On any nontrivial normed space $X$ with $p > 1$ and $t_0 < t_1$, $L^p(t_0, t_1; X)$ is not
contained in $K_\gamma(t_0, t_1; X)$ for any $\gamma \in \mathbb{R}$. -/
theorem not_lpSubmodule_le_krSubmodule [Nontrivial X] {p : ℝ} (hp : 1 < p) (γ : ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ¬ Lp.LpSubmodule ℝ X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) ≤
      krSubmodule X γ t₀ t₁ := by
  intro hle
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd : 0 < t₁ - t₀ := sub_pos.mpr ht
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let g : ℝ → X := fun s ↦ criticalErratumWitness p ((s - t₀) / (t₁ - t₀)) • x
  have hg_sm : StronglyMeasurable g :=
    (((measurable_criticalErratumWitness p).comp (by fun_prop)).stronglyMeasurable.smul
      stronglyMeasurable_const)
  have hg_lp : MemLp g (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) := by
    rw [memLp_iff, eLpNorm_criticalErratumWitness_comp_affine_smul ht hp0 x]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_criticalErratumWitness hp).eLpNorm_lt_top
  let g_ae : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X := AEEqFun.mk g hg_sm.aestronglyMeasurable
  have hg_mem_lp : g_ae ∈ Lp.LpSubmodule ℝ X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) :=
    Lp.mem_Lp_iff_memLp.mpr (hg_lp.ae_eq (AEEqFun.coeFn_mk _ _).symm)
  have hg_kr : MemKR γ t₀ t₁ g :=
    (mem_krSubmodule_iff.mp (hle hg_mem_lp)).congr_ae (AEEqFun.coeFn_mk _ _)
  have hr1 : 1 ≤ 2 * p := by linarith
  have hr0 : 0 < 2 * p := by positivity
  have htop : krENorm γ t₀ t₁ g = ⊤ := by
    have hbound := le_krENorm_of_one_le (γ := γ) (t₀ := t₀) (t₁ := t₁) hr1 g
    have hc_pos : 0 < (t₁ - t₀) ^ (1 / (2 * p)) * ‖x‖ := by positivity
    rw [eLpNorm_criticalErratumWitness_comp_affine_smul ht hr0 x,
      eLpNorm_two_mul_criticalErratumWitness_eq_top hp,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr0 (-γ))).ne'] at hbound
    exact top_le_iff.mp hbound
  exact hg_kr.krENorm_ne_top htop

/-- On any nontrivial Banach space $X$ with $p > 1$ and $t_0 < t_1$, $L^p(t_0, t_1; X)$ is not
contained in $BMO(t_0, t_1; X)$ (rescaling `criticalErratumWitness p` via
`intervalBMOENorm_comp_affine` and scalar homogeneity). -/
theorem not_lpSubmodule_le_intervalBMOSubmodule [CompleteSpace X] [Nontrivial X]
    {p : ℝ} (hp : 1 < p) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ¬ Lp.LpSubmodule ℝ X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) ≤
      intervalBMOSubmodule X t₀ t₁ := by
  intro hle
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hp0 : 0 < p := zero_lt_one.trans hp
  let g : ℝ → X := fun s ↦ criticalErratumWitness p ((s - t₀) / (t₁ - t₀)) • x
  have hg_sm : StronglyMeasurable g :=
    (((measurable_criticalErratumWitness p).comp (by fun_prop)).stronglyMeasurable.smul
      stronglyMeasurable_const)
  have hg_lp : MemLp g (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) := by
    rw [memLp_iff, eLpNorm_criticalErratumWitness_comp_affine_smul ht hp0 x]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_criticalErratumWitness hp).eLpNorm_lt_top
  let g_ae : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X := AEEqFun.mk g hg_sm.aestronglyMeasurable
  have hg_mem_lp : g_ae ∈ Lp.LpSubmodule ℝ X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) :=
    Lp.mem_Lp_iff_memLp.mpr (hg_lp.ae_eq (AEEqFun.coeFn_mk _ _).symm)
  have hg_bmo : MemIntervalBMO t₀ t₁ g :=
    (mem_intervalBMOSubmodule_iff.mp (hle hg_mem_lp)).congr_ae (AEEqFun.coeFn_mk _ _)
  have hsmul_top : intervalBMOENorm t₀ t₁ g = ⊤ := by
    rw [intervalBMOENorm_comp_affine ht (fun u ↦ criticalErratumWitness p u • x)]
    have heq : intervalBMOENorm 0 1 (fun u ↦ criticalErratumWitness p u • x) =
        ‖x‖ₑ * intervalBMOENorm 0 1 (criticalErratumWitness p) := by
      rw [intervalBMOENorm_def, intervalBMOENorm_def, ENNReal.mul_iSup]
      refine iSup_congr fun a ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_congr fun b ↦ ?_
      rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
      rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
      rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
      have havg : (⨍ u in Icc a b, criticalErratumWitness p u • x) =
          (⨍ u in Icc a b, criticalErratumWitness p u) • x := by
        rw [setAverage_eq, setAverage_eq, integral_smul_const, smul_assoc]
      have hpt (s : ℝ) : ‖criticalErratumWitness p s • x -
          ⨍ u in Icc a b, criticalErratumWitness p u • x‖ₑ =
            ‖x‖ₑ * ‖criticalErratumWitness p s - ⨍ u in Icc a b, criticalErratumWitness p u‖ₑ := by
        rw [havg, ← sub_smul, eNorm_smul, mul_comm]
      simp_rw [hpt]
      rw [setLAverage_eq, setLAverage_eq, lintegral_const_mul' _ _ eNorm_ne_top, mul_div_assoc]
    rw [heq, intervalBMOENorm_criticalErratumWitness_eq_top hp,
      ENNReal.mul_top (eNorm_ne_zero.mpr hx)]
  exact hg_bmo.intervalBMOENorm_ne_top hsmul_top

/-- **Domain non-inclusion for the line-637 swapped-subscript display**: on any nontrivial normed
space $X$ with $p > 1$, $\gamma \in \mathbb{R}$, and $t_0 < t_1$, the domain $L^p(t_0, t_1; X)$ is
not contained in the codomain $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ whose norm appears on
the right-hand side of `main.tex` line 637. -/
theorem not_lpSubmodule_le_intervalBMOSubmodule_inf_krSubmodule [Nontrivial X]
    {p : ℝ} (hp : 1 < p) (γ : ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ¬ Lp.LpSubmodule ℝ X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) ≤
      intervalBMOSubmodule X t₀ t₁ ⊓ krSubmodule X γ t₀ t₁ :=
  fun hle ↦ not_lpSubmodule_le_krSubmodule hp γ ht (hle.trans inf_le_right)

end VectorValuedNonInclusion

end Papers.arxiv_2408_10180
