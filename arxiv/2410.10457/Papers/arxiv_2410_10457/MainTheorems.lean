module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi,
   "Strong solution and approximation of time-dependent radial Dunkl processes with
   multiplicative noise", arXiv:2410.10457 (v1), https://arxiv.org/abs/2410.10457. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10457.ThetaSchemeTheorem
public import Papers.arxiv_2410_10457.TruncatedSchemeError

import PaperLib.Probability.StochasticCalculus.MultiIto
import Papers.arxiv_2410_10457.ChamberPerturbation

/-!
# Main Convergence Theorems for Radial Dunkl Numerical Schemes (`arXiv:2410.10457`)

This module assembles the three headline numerical-analysis theorems of Section 4 (`Sec_4`,
lines 1937–2817) of Do, Ngo, and Taguchi, *Strong solution and approximation of time-dependent
radial Dunkl processes with multiplicative noise* (`arXiv:2410.10457`):

- `theorem_main_1`: **Theorem `main_1`** (lines 1999–2016) — strong $L^2$-supremum convergence
  rate $O(n^{-1/2})$ for the $\theta$-Euler–Maruyama scheme on the open Weyl chamber $\mathbb{W}$
  when $p_* > 6$, uniform over $\theta \in [0, \theta_0]$ for any $\theta_0 \in [0, 1/2)$.
- `theorem_main_2`: **Theorem `main_2`** (lines 2170–2191) — strong $L^2$-supremum convergence
  rate $O(n^{-1/2})$ for the truncated $\theta$-Euler–Maruyama scheme with
  $\varepsilon_n = c \sqrt{L_k \Delta t}$ ($c > 1$) when $p_* > 8$, uniform over
  $\theta \in [0, \theta_0]$ and
  $n > T L_k (\min_{\alpha \in R_+} \langle \alpha, \xi \rangle)^{-2}$.
- `theorem_main_5`: **Theorem `main_5`** (lines 2646–2660) — probability convergence rate
  $\mathbb{P}(X^{(n,\theta)}_{\varepsilon_n}(t_\ell) \in \mathbb{W}\ \forall \ell = 1,\ldots,n)
  \ge 1 - C_{\gamma,\theta_0} n^{-\gamma}$ for every $\gamma \in [3/4, 1 - 2/p_*)$ when
  $p_* > 8$.
-/

namespace Papers.arxiv_2410_10457

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set Finset EuclideanRootSystem

public section

variable {d r : ℕ}

section
variable {Ω : Type*} [MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
  {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)

/-- **Theorem 4.1** (`main_1`, lines 1999–2016 of `arXiv:2410.10457`):
under `Assump1`, `HolderHalf`, and $p_* > 6$, for any $\theta_0 \in [0, 1/2)$ there exists
$C_{\theta_0} > 0$ such that for all $n \ge 1$ and all $\theta \in [0, \theta_0]$,
$$\Big(\mathbb{E}\Big[\max_{1 \le \ell \le n}
  |X(t_\ell) - X^{(n,\theta)}(t_\ell)|^2\Big]\Big)^{1/2} \le \frac{C_{\theta_0}}{\sqrt{n}}.$$ -/
theorem theorem_main_1
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {R Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) (hne : Rpos.Nonempty)
    (hA : Assump1 Rpos T b σ k) (hH : HolderHalf Rpos T b σ k)
    (hξ : ξ ∈ openWeylChamber Rpos) (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    (hp6 : (6 : ℝ≥0∞) < pStar Rpos T σ k)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ico 0 (1 / 2)) :
    ∃ Cθ₀ > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n, ∀ θ ∈ Set.Icc 0 θ₀,
      Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
          thetaScheme B T (openWeylChamber Rpos) b σ (fK Rpos k) ξ n θ ℓ ω‖ ^ 2) ∂P) ≤
        Cθ₀ / Real.sqrt n := by
  let b' := bProj Rpos ξ b
  let σ' := sigmaProj Rpos ξ σ
  have hA' : Assump1 Rpos T b' σ' k := assump1_proj hA hξ
  have hb_all := bProj_holder_all hA hH hξ
  have hσ_all := sigmaProj_holder_all hA hH hξ
  have hH' : HolderHalf Rpos T b' σ' k :=
    { k_holder := hH.k_holder
      b_holder := by
        rcases hb_all with ⟨Cb, hCb_nn, hCb⟩
        exact ⟨Cb, hCb_nn, fun s hs t ht x _ ↦ hCb s hs t ht x⟩
      sigma_holder := by
        rcases hσ_all with ⟨Cσ, hCσ_nn, hCσ⟩
        exact ⟨Cσ, hCσ_nn, fun s hs t ht x _ ↦ hCσ s hs t ht x⟩ }
  have hX' : IsRadialDunklSolution hB Rpos T b' σ' k ξ X :=
    isRadialDunklSolution_proj hB hc hne hA hξ hX
  have hp6' : (6 : ℝ≥0∞) < pStar Rpos T σ' k :=
    hp6.trans_le (pStar_le_pStar_sigmaProj hne hA ξ)
  obtain ⟨Lbs, _, hA2⟩ := assump2_radialDunkl hB hne hA' hb_all hσ_all hξ hX'
  have hp2_lt : ENNReal.ofReal (2 : ℝ) < pStar Rpos T σ' k := by
    refine lt_trans ?_ hp6'; norm_num
  have hp6_lt : ENNReal.ofReal (6 : ℝ) < pStar Rpos T σ' k := by
    simpa [ENNReal.ofReal_ofNat] using hp6'
  have hneg2 := theorem_Thm_negative_pointwise hB hc hR hpos hne hA' hξ hX'
    (by norm_num : (0 : ℝ) < 2) hp2_lt
  have hneg6 := theorem_Thm_negative_pointwise hB hc hR hpos hne hA' hξ hX'
    (by norm_num : (0 : ℝ) < 6) hp6_lt
  have hkol2 := lemma_Lem_Kol_0 hB hc hR hpos hne hA' hξ hX'
    (by norm_num : (1 : ℝ) ≤ 2) hp2_lt
  have hkol6 := lemma_Lem_Kol_0 hB hc hR hpos hne hA' hξ hX'
    (by norm_num : (1 : ℝ) ≤ 6) hp6_lt
  obtain ⟨C_rg, hCrg_pos, hrg⟩ :=
    integral_norm_rg_fK_sq_le_of_bounds hB hA' hH' hX' hneg2 hneg6 hkol6 hθ₀.2
  obtain ⟨C_k2, hCk2_pos, hk2⟩ := hkol2
  let C : ℝ := max C_rg (C_k2 * (T : ℝ))
  have hC_pos : 0 < C := lt_max_of_lt_left hCrg_pos
  have hMain : ∃ C' > 0, ∀ n : ℕ, 1 ≤ n → gridStep T n < (T : ℝ) + 1 → ∀ θ ∈ Set.Icc 0 θ₀,
      (∀ ℓ < n, Integrable (fun ω ↦ ‖rg T (fK Rpos k) X n θ ℓ ω‖ ^ 2) P ∧
        ∫ ω, ‖rg T (fK Rpos k) X n θ ℓ ω‖ ^ 2 ∂P ≤ C' * (gridStep T n) ^ 3) ∧
      (∀ ℓ < n, ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
        ∫ ω, ‖X s ω - X (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ C' / n) := by
    refine ⟨C, hC_pos, fun n hn _ θ hθ ↦ ⟨fun ℓ hℓ ↦ ?_, fun ℓ hℓ s hs ↦ ?_⟩⟩
    · obtain ⟨hint, hbd⟩ := hrg n hn θ hθ ℓ hℓ
      exact ⟨hint, hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg (gridStep_nonneg T n) 3))⟩
    · have htℓ1_T : gridTime T n (ℓ + 1) ≤ T := gridTime_le_T hℓ
      have hsT : s ≤ T := hs.2.trans htℓ1_T
      have htℓ_T : gridTime T n ℓ ≤ T := (gridTime_mono T n (Nat.le_succ ℓ)).trans htℓ1_T
      have hbd := (hk2 (gridTime T n ℓ) htℓ_T s hsT).2
      have hpow : (fun ω ↦ ‖X s ω - X (gridTime T n ℓ) ω‖ ^ (2 : ℝ)) =
          fun ω ↦ ‖X s ω - X (gridTime T n ℓ) ω‖ ^ (2 : ℕ) := by
        ext ω; exact Real.rpow_two _
      rw [hpow, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at hbd
      have hdiff_le : |(s : ℝ) - (gridTime T n ℓ : ℝ)| ≤ gridStep T n := by
        rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1))]
        have hle : (s : ℝ) ≤ (gridTime T n (ℓ + 1) : ℝ) := hs.2
        linarith [gridTime_succ_sub T n ℓ]
      calc ∫ ω, ‖X s ω - X (gridTime T n ℓ) ω‖ ^ 2 ∂P
          ≤ C_k2 * |(s : ℝ) - (gridTime T n ℓ : ℝ)| := hbd
        _ ≤ C_k2 * gridStep T n := mul_le_mul_of_nonneg_left hdiff_le hCk2_pos.le
        _ = (C_k2 * (T : ℝ)) / (n : ℝ) := by rw [gridStep_def, mul_div_assoc]
        _ ≤ C / (n : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n)
  obtain ⟨Cθ₀, hCθ₀_pos, hbd⟩ := theorem_main_3 hc hA2 hθ₀ hMain
  refine ⟨Cθ₀, hCθ₀_pos, fun n hn θ hθ ↦ ?_⟩
  have hh : gridStep T n < (T : ℝ) + 1 := (gridStep_le hn).trans_lt (lt_add_one _)
  have hbd_n := hbd n hn hh θ hθ
  have hsch_eq : ∀ ℓ ≤ n, ∀ ω,
      thetaScheme B T (openWeylChamber Rpos) b σ (fK Rpos k) ξ n θ ℓ ω =
      thetaScheme B T (openWeylChamber Rpos) b' σ' (fK Rpos k) ξ n θ ℓ ω := by
    intro ℓ
    induction ℓ with
    | zero => intro _ ω; rw [thetaScheme_zero, thetaScheme_zero]
    | succ m ih =>
      intro hm ω
      have hm_le : m ≤ n := Nat.le_of_succ_le hm
      have hprev_eq := ih hm_le ω
      have hprev_mem : thetaScheme B T (openWeylChamber Rpos) b' σ' (fK Rpos k) ξ n θ m ω ∈
          openWeylChamber Rpos :=
        thetaScheme_mem_D hA2 hn hh hθ.1 (hθ.2.trans_lt hθ₀.2) m hm_le ω
      rw [thetaScheme_succ, thetaScheme_succ, hprev_eq]
      dsimp only [b', σ']
      rw [bProj_eq_of_mem hξ b (gridTime T n m) hprev_mem,
        sigmaProj_eq_of_mem hξ σ (gridTime T n m) hprev_mem]
  have hsup_eq : ∀ ω, (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
          thetaScheme B T (openWeylChamber Rpos) b σ (fK Rpos k) ξ n θ ℓ ω‖ ^ 2) =
      (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
          thetaScheme B T (openWeylChamber Rpos) b' σ' (fK Rpos k) ξ n θ ℓ ω‖ ^ 2) := by
    intro ω
    refine le_antisymm (Finset.sup'_le _ _ fun ℓ hℓ ↦ ?_) (Finset.sup'_le _ _ fun ℓ hℓ ↦ ?_)
    · rw [hsch_eq ℓ (Finset.mem_Icc.mp hℓ).2 ω]
      exact Finset.le_sup' (fun m ↦ ‖X (gridTime T n m) ω -
        thetaScheme B T (openWeylChamber Rpos) b' σ' (fK Rpos k) ξ n θ m ω‖ ^ 2) hℓ
    · rw [← hsch_eq ℓ (Finset.mem_Icc.mp hℓ).2 ω]
      exact Finset.le_sup' (fun m ↦ ‖X (gridTime T n m) ω -
        thetaScheme B T (openWeylChamber Rpos) b σ (fK Rpos k) ξ n θ m ω‖ ^ 2) hℓ
  simp_rw [hsup_eq]
  exact hbd_n

private lemma sqrt_two_mul_add_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.sqrt (2 * A + 2 * B) ≤ Real.sqrt 2 * (Real.sqrt A + Real.sqrt B) := by
  rw [← mul_add, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
    nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B]⟩

private lemma LK_pos_of_mem_chamber {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : Rpos.Nonempty) (hA : Assump1 Rpos T b σ k)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos) :
    0 < LK Rpos T k := by
  rcases hne with ⟨α₀, hα₀⟩
  have hα₀_ne : α₀ ≠ 0 := fun h ↦ by
    have hpos_in := (mem_openWeylChamber_iff.mp hξ) α₀ hα₀
    simp [h] at hpos_in
  exact hA.LK_pos ⟨α₀, hα₀, hα₀_ne⟩

private lemma gridStep_lt_eps_sq_div_LK {T : ℝ≥0} {n : ℕ} {LKv c : ℝ}
    (hLK_pos : 0 < LKv) (hΔt_pos : 0 < gridStep T n) (hc1 : 1 < c) :
    gridStep T n < (c * Real.sqrt (LKv * gridStep T n)) ^ 2 / LKv := by
  have hεn_sq : (c * Real.sqrt (LKv * gridStep T n)) ^ 2 = c ^ 2 * (LKv * gridStep T n) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hLK_pos.le hΔt_pos.le)]
  rw [hεn_sq, lt_div_iff₀ hLK_pos]
  have hc2 : 1 < c ^ 2 := by nlinarith
  nlinarith [mul_pos hLK_pos hΔt_pos]

private theorem theorem_main_2_of_global_holder
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {R Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) (hne : Rpos.Nonempty)
    (hA : Assump1 Rpos T b σ k)
    (hb_all : ∃ Cb ≥ 0, ∀ s ≤ T, ∀ t ≤ T, ∀ x,
      ‖b t x - b s x‖ ≤ Cb * Real.sqrt |(t : ℝ) - (s : ℝ)|)
    (hσ_all : ∃ Cσ ≥ 0, ∀ s ≤ T, ∀ t ≤ T, ∀ x,
      frobNorm (σ t x - σ s x) ≤ Cσ * Real.sqrt |(t : ℝ) - (s : ℝ)|)
    (hH : HolderHalf Rpos T b σ k)
    (hξ : ξ ∈ openWeylChamber Rpos) (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    (hp8 : (8 : ℝ≥0∞) < pStar Rpos T σ k)
    {c : ℝ} (hc1 : 1 < c) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ico 0 (1 / 2)) :
    ∃ Cθ₀ > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n, ∀ θ ∈ Set.Icc 0 θ₀,
      let εn := c * Real.sqrt (LK Rpos T k * gridStep T n)
      let Y := thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ
      Integrable (fun ω ↦ (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2)) P ∧
      Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2) ∂P) ≤ Cθ₀ / Real.sqrt n ∧
      (∀ ℓ ≤ n, ∫ ω, ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2 ∂P ≤ Cθ₀ ^ 2 / (n : ℝ)) := by
  classical
  have := hB.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hTpos
  · subst hT0
    refine ⟨1, one_pos, fun n hn θ _ ↦ ?_⟩
    dsimp only
    have hgt0 (m : ℕ) : gridTime 0 n m = 0 := by ext; simp [gridTime_coe, gridStep_def]
    have hX0 : X 0 =ᵐ[P] fun _ ↦ ξ :=
      ((isRadialDunklSolution_iff hB Rpos 0 b σ k ξ X).mp hX).2.zero_ae_eq hc
    have hzero : (fun ω ↦ (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖X (gridTime 0 n ℓ) ω -
          thetaScheme B 0 Set.univ b σ (fKEps Rpos k (c * Real.sqrt (LK Rpos 0 k * gridStep 0 n)))
            ξ n θ ℓ ω‖ ^ 2)) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hX0] with ω hω
      have hsch (ℓ : ℕ) :
          thetaScheme B 0 Set.univ b σ (fKEps Rpos k (c * Real.sqrt (LK Rpos 0 k * gridStep 0 n)))
            ξ n θ ℓ ω = ξ :=
        thetaScheme_of_T_eq_zero B b σ _ (Set.mem_univ ξ) n θ ℓ ω
      simp only [hgt0, hsch, hω, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun _ ↦ (0 : ℝ)) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
    have hint : Integrable (fun ω ↦ (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖X (gridTime 0 n ℓ) ω -
          thetaScheme B 0 Set.univ b σ (fKEps Rpos k (c * Real.sqrt (LK Rpos 0 k * gridStep 0 n)))
            ξ n θ ℓ ω‖ ^ 2)) P :=
      (integrable_zero _ _ P).congr hzero.symm
    have hsqrt : Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖X (gridTime 0 n ℓ) ω -
          thetaScheme B 0 Set.univ b σ (fKEps Rpos k (c * Real.sqrt (LK Rpos 0 k * gridStep 0 n)))
            ξ n θ ℓ ω‖ ^ 2) ∂P) ≤ 1 / Real.sqrt n := by
      rw [integral_congr_ae hzero, integral_zero, Real.sqrt_zero]; positivity
    refine ⟨hint, hsqrt, fun ℓ _ ↦ ?_⟩
    have hpt0 : (fun ω ↦ ‖X (gridTime 0 n ℓ) ω -
        thetaScheme B 0 Set.univ b σ (fKEps Rpos k (c * Real.sqrt (LK Rpos 0 k * gridStep 0 n)))
          ξ n θ ℓ ω‖ ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hX0] with ω hω
      rw [hgt0 ℓ, thetaScheme_of_T_eq_zero B b σ _ (Set.mem_univ ξ) n θ ℓ ω, hω, sub_self,
        norm_zero, zero_pow two_ne_zero]
    rw [integral_congr_ae hpt0, integral_zero]; positivity
  · have hLK_pos : 0 < LK Rpos T k := LK_pos_of_mem_chamber hne hA hξ
    obtain ⟨Lbs, _, hA2_all⟩ := assump2_truncatedRadialDunkl hB hne hA hb_all hσ_all hξ
    obtain ⟨C_tr, hCtr_pos, htr_all⟩ :=
      truncatedRadialDunkl_rg_and_incr_bounds hB hc hR hpos hne hA hH hξ hX hp8 hc1 hθ₀.1 hθ₀.2
    have hp4 : (4 : ℝ≥0∞) < pStar Rpos T σ k := lt_trans (by norm_num) hp8
    have hp2_lt : ENNReal.ofReal (2 * (2 : ℝ)) < pStar Rpos T σ k := by
      refine lt_trans ?_ hp8; norm_num
    obtain ⟨C_app, _, happ⟩ :=
      lemma_Lem_app_X hB hc hR hpos hne hA hξ hX hp4 (le_rfl : (2 : ℝ) ≤ 2) hp2_lt
    let C_sup : ℝ := thetaSchemeSupConst T Lbs C_tr θ₀
    have hCsup_pos : 0 < C_sup := thetaSchemeSupConst_pos T Lbs C_tr θ₀
    let Cθ₀ : ℝ := Real.sqrt 2 * (C_app * (c * Real.sqrt (LK Rpos T k * (T : ℝ))) + C_sup)
    have hCθ₀_pos : 0 < Cθ₀ := by
      have hc0 : 0 < c := by linarith
      have h1 : 0 ≤ C_app * (c * Real.sqrt (LK Rpos T k * (T : ℝ))) := by positivity
      have h2 : 0 < C_app * (c * Real.sqrt (LK Rpos T k * (T : ℝ))) + C_sup := by linarith
      positivity
    refine ⟨Cθ₀, hCθ₀_pos, fun n hn θ hθ ↦ ?_⟩
    set εn : ℝ := c * Real.sqrt (LK Rpos T k * gridStep T n)
    have hΔt_pos : 0 < gridStep T n := gridStep_pos hTpos hn
    have hεn_pos : 0 < εn := by
      have hc0 : 0 < c := by linarith
      exact mul_pos hc0 (Real.sqrt_pos.mpr (mul_pos hLK_pos hΔt_pos))
    obtain ⟨Xε, hXε⟩ := exists_truncatedRadialDunklSolution hB hc hA hne hεn_pos ξ
    have hA2 := hA2_all hεn_pos hXε
    have hh : gridStep T n < εn ^ 2 / LK Rpos T k := gridStep_lt_eps_sq_div_LK hLK_pos hΔt_pos hc1
    obtain ⟨hrg_n, hVdiff_n⟩ := htr_all hn hXε
    have hsch_bd := thetaScheme_sup_Icc_L2_error_uniform_div hc hA2 hn hh hθ.1 hθ.2 hθ₀.2
      hCtr_pos.le (hrg_n θ hθ) hVdiff_n
    obtain ⟨happ_int, happ_bd⟩ := happ hεn_pos hXε
    have hsch_int := integrable_finsetSup'_Icc_sq_approxErr hc hA2 hn hh hθ.1 (hθ.2.trans_lt hθ₀.2)
    have hIcc_ne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    have hX_sde := ((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).2
    have hcell (ℓ : ℕ) (_hℓ : ℓ ∈ Finset.Icc 1 n) : StronglyMeasurable
        (fun ω ↦ ‖X (gridTime T n ℓ) ω -
          thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2) :=
      (((hX_sde.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
          (measurable_const.prodMk measurable_id)).sub
        ((thetaScheme_stronglyMeasurable hA2 hn hh hθ.1 (hθ.2.trans_lt hθ₀.2) ℓ
          (Finset.mem_Icc.mp _hℓ).2).mono (ℱ.le _))).norm.pow 2
    have hmeas_lhs : StronglyMeasurable (fun ω ↦ (Finset.Icc 1 n).sup' hIcc_ne
        (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
          thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2)) := by
      classical
      have hsup : ∀ (S : Finset ℕ) (hS : S.Nonempty),
          (∀ ℓ ∈ S, StronglyMeasurable (fun ω ↦ ‖X (gridTime T n ℓ) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2)) →
          StronglyMeasurable (fun ω ↦ S.sup' hS (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2)) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => intro hS; exact False.elim (Finset.not_nonempty_empty hS)
        | cons a s ha ih =>
          intro hS hf
          by_cases hs : s.Nonempty
          · have heq : (fun ω ↦ (Finset.cons a s ha).sup' hS (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
                thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2)) =
                fun ω ↦ max (‖X (gridTime T n a) ω -
                  thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ a ω‖ ^ 2)
                  (s.sup' hs (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
                    thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2)) := by
              ext ω; exact Finset.sup'_cons hs _
            rw [heq]
            exact (hf a (Finset.mem_cons_self a s)).sup
              (ih hs fun ℓ hℓ ↦ hf ℓ (Finset.mem_cons_of_mem hℓ))
          · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
            simpa using hf a (Finset.mem_cons_self a _)
      exact hsup (Finset.Icc 1 n) hIcc_ne hcell
    have htri_ae : (fun ω ↦ (Finset.Icc 1 n).sup' hIcc_ne
        (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
          thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2)) ≤ᵐ[P]
        fun ω ↦ 2 * sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) ^ (2 : ℝ) +
          2 * (Finset.Icc 1 n).sup' hIcc_ne
            (fun ℓ ↦ ‖approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω‖ ^ 2) := by
      filter_upwards [hX_sde.ae_continuous,
        ((isTruncatedRadialDunklSolution_iff hB Rpos T b σ k εn ξ Xε).mp hXε).ae_continuous]
        with ω hcX hcXε
      have hbdd : BddAbove ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) :=
        (isCompact_Icc.image (hcX.sub hcXε).norm).bddAbove
      refine Finset.sup'_le hIcc_ne _ fun ℓ hℓ ↦ ?_
      have htℓ_mem : gridTime T n ℓ ∈ Set.Icc (0 : ℝ≥0) T :=
        ⟨zero_le, gridTime_le_T (Finset.mem_Icc.mp hℓ).2⟩
      have h1 : ‖X (gridTime T n ℓ) ω - Xε (gridTime T n ℓ) ω‖ ≤
          sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) :=
        le_csSup hbdd ⟨gridTime T n ℓ, htℓ_mem, rfl⟩
      have h2 : ‖approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω‖ ^ 2 ≤
          (Finset.Icc 1 n).sup' hIcc_ne
            (fun ℓ ↦ ‖approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω‖ ^ 2) :=
        Finset.le_sup' (fun ℓ ↦ ‖approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω‖ ^ 2) hℓ
      have hsplit : X (gridTime T n ℓ) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω =
          (X (gridTime T n ℓ) ω - Xε (gridTime T n ℓ) ω) +
            approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω := by
        rw [approxErr_def]; abel
      have hsq : ‖X (gridTime T n ℓ) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2 ≤
          2 * ‖X (gridTime T n ℓ) ω - Xε (gridTime T n ℓ) ω‖ ^ 2 +
            2 * ‖approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω‖ ^ 2 := by
        rw [hsplit]
        have hle := norm_add_le (X (gridTime T n ℓ) ω - Xε (gridTime T n ℓ) ω)
          (approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω)
        nlinarith [norm_nonneg (X (gridTime T n ℓ) ω - Xε (gridTime T n ℓ) ω +
            approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω),
          norm_nonneg (X (gridTime T n ℓ) ω - Xε (gridTime T n ℓ) ω),
          norm_nonneg (approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω),
          sq_nonneg (‖X (gridTime T n ℓ) ω - Xε (gridTime T n ℓ) ω‖ -
            ‖approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω‖)]
      have h1sq : ‖X (gridTime T n ℓ) ω - Xε (gridTime T n ℓ) ω‖ ^ 2 ≤
          sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith
    have hlhs_int : Integrable (fun ω ↦ (Finset.Icc 1 n).sup' hIcc_ne
        (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
          thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2)) P :=
      ((happ_int.const_mul 2).add (hsch_int.const_mul 2)).mono' hmeas_lhs.aestronglyMeasurable
        (htri_ae.mono fun ω hω ↦ by
          have hnn : 0 ≤ (Finset.Icc 1 n).sup' hIcc_ne (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
              thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2) :=
            (sq_nonneg _).trans (Finset.le_sup' (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
              thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2)
              (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
          rw [Real.norm_of_nonneg hnn]; exact hω)
    have hint_le : ∫ ω, (Finset.Icc 1 n).sup' hIcc_ne
        (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
          thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2) ∂P ≤
        2 * ∫ ω, sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) ^ (2 : ℝ) ∂P +
          2 * ∫ ω, (Finset.Icc 1 n).sup' hIcc_ne
            (fun ℓ ↦ ‖approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω‖ ^ 2) ∂P := by
      have h1 := integral_mono_ae hlhs_int ((happ_int.const_mul 2).add (hsch_int.const_mul 2))
        htri_ae
      dsimp only [Pi.add_apply] at h1
      rw [integral_add (happ_int.const_mul 2) (hsch_int.const_mul 2),
        integral_const_mul, integral_const_mul] at h1
      exact h1
    have happ_sqrt : Real.sqrt (∫ ω, sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) ^
        (2 : ℝ) ∂P) ≤ C_app * εn := by
      rwa [← Real.sqrt_eq_rpow] at happ_bd
    have hεn_div : εn = c * Real.sqrt (LK Rpos T k * (T : ℝ)) / Real.sqrt n := by
      dsimp only [εn]
      rw [gridStep_def, ← mul_div_assoc, Real.sqrt_div (mul_nonneg hLK_pos.le T.coe_nonneg),
        ← mul_div_assoc]
    have hA_nn : 0 ≤ ∫ ω, sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) ^ (2 : ℝ) ∂P :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg
        (Real.sSup_nonneg fun y hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _) _
    have hB_nn : 0 ≤ ∫ ω, (Finset.Icc 1 n).sup' hIcc_ne
        (fun ℓ ↦ ‖approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω‖ ^ 2) ∂P :=
      integral_nonneg fun ω ↦ (sq_nonneg _).trans
        (Finset.le_sup' (fun ℓ ↦ ‖approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω‖ ^ 2)
          (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
    have hsqrt_le : Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' hIcc_ne
          (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2) ∂P) ≤
        Cθ₀ / Real.sqrt n := by
      calc Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' hIcc_ne
            (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
              thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2) ∂P)
          ≤ Real.sqrt (2 * ∫ ω, sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) ^
              (2 : ℝ) ∂P + 2 * ∫ ω, (Finset.Icc 1 n).sup' hIcc_ne
              (fun ℓ ↦ ‖approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω‖ ^ 2) ∂P) :=
            Real.sqrt_le_sqrt hint_le
        _ ≤ Real.sqrt 2 * (Real.sqrt (∫ ω, sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) ^
              (2 : ℝ) ∂P) + Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' hIcc_ne
              (fun ℓ ↦ ‖approxErr B T Set.univ b σ (fKEps Rpos k εn) ξ Xε n θ ℓ ω‖ ^ 2) ∂P)) :=
            sqrt_two_mul_add_le hA_nn hB_nn
        _ ≤ Real.sqrt 2 * (C_app * εn + C_sup / Real.sqrt n) :=
            mul_le_mul_of_nonneg_left (add_le_add happ_sqrt hsch_bd) (Real.sqrt_nonneg _)
        _ = Cθ₀ / Real.sqrt n := by
            rw [hεn_div]; dsimp only [Cθ₀]; ring
    refine ⟨hlhs_int, hsqrt_le, fun ℓ hℓ ↦ ?_⟩
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0
      have hgt0 : gridTime T n 0 = 0 := by ext; simp
      have hpt0 : (fun ω ↦ ‖X (gridTime T n 0) ω -
          thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ 0 ω‖ ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hX_sde.zero_ae_eq hc] with ω hω
        rw [hgt0, thetaScheme_zero, hω, sub_self, norm_zero, zero_pow two_ne_zero]
      rw [integral_congr_ae hpt0, integral_zero]; positivity
    · have hℓ_mem : ℓ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hℓ0, hℓ⟩
      have hcell_int : Integrable (fun ω ↦ ‖X (gridTime T n ℓ) ω -
          thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2) P :=
        hlhs_int.mono' (hcell ℓ hℓ_mem).aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact Finset.le_sup' (fun m ↦ ‖X (gridTime T n m) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ m ω‖ ^ 2) hℓ_mem)
      have hpt_le : ∫ ω, ‖X (gridTime T n ℓ) ω -
          thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2 ∂P ≤
          ∫ ω, (Finset.Icc 1 n).sup' hIcc_ne
            (fun m ↦ ‖X (gridTime T n m) ω -
              thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ m ω‖ ^ 2) ∂P :=
        integral_mono hcell_int hlhs_int fun ω ↦ Finset.le_sup'
          (fun m ↦ ‖X (gridTime T n m) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ m ω‖ ^ 2) hℓ_mem
      have hsup_nn : 0 ≤ ∫ ω, (Finset.Icc 1 n).sup' hIcc_ne
          (fun m ↦ ‖X (gridTime T n m) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ m ω‖ ^ 2) ∂P :=
        integral_nonneg fun ω ↦ (sq_nonneg _).trans (Finset.le_sup'
          (fun m ↦ ‖X (gridTime T n m) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ m ω‖ ^ 2) hℓ_mem)
      have hsq_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rw [Real.sq_sqrt hsup_nn, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq_le
      exact hpt_le.trans hsq_le

/-- **Theorem 4.2** (`main_2`, lines 2170–2191 of `arXiv:2410.10457`):
under `Assump1`, `HolderHalf`, $p_* > 8$, $c > 1$, and $\varepsilon_n = c \sqrt{L_k \Delta t}$,
for any $\theta_0 \in [0, 1/2)$ there exists $C_{\theta_0} > 0$ such that for all
$n > T L_k (\min_{\alpha \in R_+} \langle \alpha, \xi \rangle)^{-2}$ (with $n \ge 1$) and all
$\theta \in [0, \theta_0]$,
$$\Big(\mathbb{E}\Big[\max_{1 \le \ell \le n}
  |X(t_\ell) - X^{(n,\theta)}_{\varepsilon_n}(t_\ell)|^2\Big]\Big)^{1/2}
  \le \frac{C_{\theta_0}}{\sqrt{n}}.$$ -/
private theorem theorem_main_2_aux
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {R Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) (hne : Rpos.Nonempty)
    (hA : Assump1 Rpos T b σ k) (hH : HolderHalf Rpos T b σ k)
    (hξ : ξ ∈ openWeylChamber Rpos) (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    (hp8 : (8 : ℝ≥0∞) < pStar Rpos T σ k)
    {c : ℝ} (hc1 : 1 < c) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ico 0 (1 / 2)) :
    ∃ Cθ₀ > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n,
      (T : ℝ) * LK Rpos T k * (Rpos.inf' hne (fun α ↦ ⟪α, ξ⟫_ℝ)) ^ (-2 : ℤ) < (n : ℝ) →
      ∀ θ ∈ Set.Icc 0 θ₀,
        let εn := c * Real.sqrt (LK Rpos T k * gridStep T n)
        Integrable (fun ω ↦ (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
          (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2)) P ∧
        Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
          (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2) ∂P) ≤
          Cθ₀ / Real.sqrt n := by
  classical
  have := hB.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hTpos
  · subst hT0
    refine ⟨1, one_pos, fun n hn _ θ _ ↦ ?_⟩
    dsimp only
    have hgt0 (m : ℕ) : gridTime 0 n m = 0 := by ext; simp [gridTime_coe, gridStep_def]
    have hX0 : X 0 =ᵐ[P] fun _ ↦ ξ :=
      ((isRadialDunklSolution_iff hB Rpos 0 b σ k ξ X).mp hX).2.zero_ae_eq hc
    have hzero : (fun ω ↦ (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖X (gridTime 0 n ℓ) ω -
          thetaScheme B 0 Set.univ b σ (fKEps Rpos k (c * Real.sqrt (LK Rpos 0 k * gridStep 0 n)))
            ξ n θ ℓ ω‖ ^ 2)) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hX0] with ω hω
      have hsch (ℓ : ℕ) :
          thetaScheme B 0 Set.univ b σ (fKEps Rpos k (c * Real.sqrt (LK Rpos 0 k * gridStep 0 n)))
            ξ n θ ℓ ω = ξ :=
        thetaScheme_of_T_eq_zero B b σ _ (Set.mem_univ ξ) n θ ℓ ω
      simp only [hgt0, hsch, hω, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun _ ↦ (0 : ℝ)) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
    refine ⟨(integrable_zero _ _ P).congr hzero.symm, ?_⟩
    rw [integral_congr_ae hzero, integral_zero, Real.sqrt_zero]
    positivity
  · let b' := bProj Rpos ξ b
    let σ' := sigmaProj Rpos ξ σ
    have hA' : Assump1 Rpos T b' σ' k := assump1_proj hA hξ
    have hb_all := bProj_holder_all hA hH hξ
    have hσ_all := sigmaProj_holder_all hA hH hξ
    have hH' : HolderHalf Rpos T b' σ' k :=
      { k_holder := hH.k_holder
        b_holder := by
          rcases hb_all with ⟨Cb, hCb_nn, hCb⟩
          exact ⟨Cb, hCb_nn, fun s hs t ht x _ ↦ hCb s hs t ht x⟩
        sigma_holder := by
          rcases hσ_all with ⟨Cσ, hCσ_nn, hCσ⟩
          exact ⟨Cσ, hCσ_nn, fun s hs t ht x _ ↦ hCσ s hs t ht x⟩ }
    have hX' : IsRadialDunklSolution hB Rpos T b' σ' k ξ X :=
      isRadialDunklSolution_proj hB hc hne hA hξ hX
    have hp8' : (8 : ℝ≥0∞) < pStar Rpos T σ' k :=
      hp8.trans_le (pStar_le_pStar_sigmaProj hne hA ξ)
    obtain ⟨C₁, hC₁_pos, hbd₁⟩ := theorem_main_2_of_global_holder hB hc hR hpos hne hA'
      hb_all hσ_all hH' hξ hX' hp8' hc1 hθ₀
    obtain ⟨C₂, hC₂_pos, hbd₂⟩ := truncatedScheme_proj_diff_sup_L2_le hB hc hTpos hne hA hξ hX
      hc1 hθ₀ (sq_nonneg C₁) fun n hn θ hθ ℓ hℓ ↦ (hbd₁ n hn θ hθ).2.2 ℓ hℓ
    let Cθ₀ : ℝ := Real.sqrt 2 * (C₁ + C₂)
    have hCθ₀_pos : 0 < Cθ₀ := by positivity
    refine ⟨Cθ₀, hCθ₀_pos, fun n hn _ θ hθ ↦ ?_⟩
    set εn : ℝ := c * Real.sqrt (LK Rpos T k * gridStep T n)
    let Y' := thetaScheme B T Set.univ b' σ' (fKEps Rpos k εn) ξ n θ
    let Y := thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ
    have hIcc_ne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    obtain ⟨h1_int, h1_sqrt, _⟩ := hbd₁ n hn θ hθ
    obtain ⟨h2_int, h2_sqrt⟩ := hbd₂ n hn θ hθ
    have hLK_pos : 0 < LK Rpos T k := LK_pos_of_mem_chamber hne hA hξ
    have hΔt_pos : 0 < gridStep T n := gridStep_pos hTpos hn
    have hεn_pos : 0 < εn := by
      have hc0 : 0 < c := by linarith
      exact mul_pos hc0 (Real.sqrt_pos.mpr (mul_pos hLK_pos hΔt_pos))
    have hh : gridStep T n < εn ^ 2 / LK Rpos T k := gridStep_lt_eps_sq_div_LK hLK_pos hΔt_pos hc1
    have hX_sde := ((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).2
    have hY_sm := thetaScheme_truncated_stronglyMeasurable hB hTpos hA hεn_pos ξ hn hh hθ.1
      (hθ.2.trans_lt hθ₀.2)
    have hmeas_lhs : StronglyMeasurable (fun ω ↦ (Finset.Icc 1 n).sup' hIcc_ne
        (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2)) := by
      classical
      have hcell (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 n) : StronglyMeasurable
          (fun ω ↦ ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2) :=
        (((hX_sde.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
            (measurable_const.prodMk measurable_id)).sub
          ((hY_sm ℓ (Finset.mem_Icc.mp hℓ).2).mono (ℱ.le _))).norm.pow 2
      have hsup : ∀ (S : Finset ℕ) (hS : S.Nonempty),
          (∀ ℓ ∈ S, StronglyMeasurable (fun ω ↦ ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2)) →
          StronglyMeasurable (fun ω ↦ S.sup' hS (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2)) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => intro hS; exact False.elim (Finset.not_nonempty_empty hS)
        | cons a s ha ih =>
          intro hS hf
          by_cases hs : s.Nonempty
          · have heq : (fun ω ↦ (Finset.cons a s ha).sup' hS
                (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2)) =
                fun ω ↦ max (‖X (gridTime T n a) ω - Y a ω‖ ^ 2)
                  (s.sup' hs (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2)) := by
              ext ω; exact Finset.sup'_cons hs _
            rw [heq]
            exact (hf a (Finset.mem_cons_self a s)).sup
              (ih hs fun ℓ hℓ ↦ hf ℓ (Finset.mem_cons_of_mem hℓ))
          · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
            simpa using hf a (Finset.mem_cons_self a _)
      exact hsup (Finset.Icc 1 n) hIcc_ne hcell
    have htri_pw (ω : Ω) : (Finset.Icc 1 n).sup' hIcc_ne
        (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2) ≤
        2 * (Finset.Icc 1 n).sup' hIcc_ne (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y' ℓ ω‖ ^ 2) +
          2 * (Finset.Icc 1 n).sup' hIcc_ne (fun ℓ ↦ ‖Y' ℓ ω - Y ℓ ω‖ ^ 2) := by
      refine Finset.sup'_le hIcc_ne _ fun ℓ hℓ ↦ ?_
      have h1 : ‖X (gridTime T n ℓ) ω - Y' ℓ ω‖ ^ 2 ≤
          (Finset.Icc 1 n).sup' hIcc_ne (fun m ↦ ‖X (gridTime T n m) ω - Y' m ω‖ ^ 2) :=
        Finset.le_sup' (fun m ↦ ‖X (gridTime T n m) ω - Y' m ω‖ ^ 2) hℓ
      have h2 : ‖Y' ℓ ω - Y ℓ ω‖ ^ 2 ≤
          (Finset.Icc 1 n).sup' hIcc_ne (fun m ↦ ‖Y' m ω - Y m ω‖ ^ 2) :=
        Finset.le_sup' (fun m ↦ ‖Y' m ω - Y m ω‖ ^ 2) hℓ
      have hsplit : X (gridTime T n ℓ) ω - Y ℓ ω =
          (X (gridTime T n ℓ) ω - Y' ℓ ω) + (Y' ℓ ω - Y ℓ ω) := by abel
      have hsq : ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2 ≤
          2 * ‖X (gridTime T n ℓ) ω - Y' ℓ ω‖ ^ 2 + 2 * ‖Y' ℓ ω - Y ℓ ω‖ ^ 2 := by
        rw [hsplit]
        have hle := norm_add_le (X (gridTime T n ℓ) ω - Y' ℓ ω) (Y' ℓ ω - Y ℓ ω)
        nlinarith [norm_nonneg (X (gridTime T n ℓ) ω - Y' ℓ ω + (Y' ℓ ω - Y ℓ ω)),
          norm_nonneg (X (gridTime T n ℓ) ω - Y' ℓ ω), norm_nonneg (Y' ℓ ω - Y ℓ ω),
          sq_nonneg (‖X (gridTime T n ℓ) ω - Y' ℓ ω‖ - ‖Y' ℓ ω - Y ℓ ω‖)]
      linarith
    have hlhs_int : Integrable (fun ω ↦ (Finset.Icc 1 n).sup' hIcc_ne
        (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2)) P :=
      ((h1_int.const_mul 2).add (h2_int.const_mul 2)).mono' hmeas_lhs.aestronglyMeasurable
        (.of_forall fun ω ↦ by
          have hnn : 0 ≤ (Finset.Icc 1 n).sup' hIcc_ne
              (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2) :=
            (sq_nonneg _).trans (Finset.le_sup'
              (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
          rw [Real.norm_of_nonneg hnn]
          exact htri_pw ω)
    have hint_le : ∫ ω, (Finset.Icc 1 n).sup' hIcc_ne
        (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2) ∂P ≤
        2 * ∫ ω, (Finset.Icc 1 n).sup' hIcc_ne (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y' ℓ ω‖ ^ 2) ∂P +
          2 * ∫ ω, (Finset.Icc 1 n).sup' hIcc_ne (fun ℓ ↦ ‖Y' ℓ ω - Y ℓ ω‖ ^ 2) ∂P := by
      have h1 := integral_mono hlhs_int ((h1_int.const_mul 2).add (h2_int.const_mul 2)) htri_pw
      dsimp only [Pi.add_apply] at h1
      rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2),
        integral_const_mul, integral_const_mul] at h1
      exact h1
    have hA_nn : 0 ≤ ∫ ω, (Finset.Icc 1 n).sup' hIcc_ne
        (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y' ℓ ω‖ ^ 2) ∂P :=
      integral_nonneg fun ω ↦ (sq_nonneg _).trans
        (Finset.le_sup' (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y' ℓ ω‖ ^ 2)
          (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
    have hB_nn : 0 ≤ ∫ ω, (Finset.Icc 1 n).sup' hIcc_ne (fun ℓ ↦ ‖Y' ℓ ω - Y ℓ ω‖ ^ 2) ∂P :=
      integral_nonneg fun ω ↦ (sq_nonneg _).trans
        (Finset.le_sup' (fun ℓ ↦ ‖Y' ℓ ω - Y ℓ ω‖ ^ 2) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
    refine ⟨hlhs_int, ?_⟩
    calc Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' hIcc_ne
          (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y ℓ ω‖ ^ 2) ∂P)
        ≤ Real.sqrt (2 * ∫ ω, (Finset.Icc 1 n).sup' hIcc_ne
            (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y' ℓ ω‖ ^ 2) ∂P +
            2 * ∫ ω, (Finset.Icc 1 n).sup' hIcc_ne (fun ℓ ↦ ‖Y' ℓ ω - Y ℓ ω‖ ^ 2) ∂P) :=
          Real.sqrt_le_sqrt hint_le
      _ ≤ Real.sqrt 2 * (Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' hIcc_ne
            (fun ℓ ↦ ‖X (gridTime T n ℓ) ω - Y' ℓ ω‖ ^ 2) ∂P) +
            Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' hIcc_ne (fun ℓ ↦ ‖Y' ℓ ω - Y ℓ ω‖ ^ 2) ∂P)) :=
          sqrt_two_mul_add_le hA_nn hB_nn
      _ ≤ Real.sqrt 2 * (C₁ / Real.sqrt n + C₂ / Real.sqrt n) :=
          mul_le_mul_of_nonneg_left (add_le_add h1_sqrt h2_sqrt) (Real.sqrt_nonneg _)
      _ = Cθ₀ / Real.sqrt n := by dsimp only [Cθ₀]; ring

/-- **Theorem 4.2** (`main_2`, lines 2170–2191 of `arXiv:2410.10457`):
under `Assump1`, `HolderHalf`, $p_* > 8$, $c > 1$, and $\varepsilon_n = c \sqrt{L_k \Delta t}$,
for any $\theta_0 \in [0, 1/2)$ there exists $C_{\theta_0} > 0$ such that for all
$n > T L_k (\min_{\alpha \in R_+} \langle \alpha, \xi \rangle)^{-2}$ (with $n \ge 1$) and all
$\theta \in [0, \theta_0]$,
$$\Big(\mathbb{E}\Big[\max_{1 \le \ell \le n}
  |X(t_\ell) - X^{(n,\theta)}_{\varepsilon_n}(t_\ell)|^2\Big]\Big)^{1/2}
  \le \frac{C_{\theta_0}}{\sqrt{n}}.$$ -/
theorem theorem_main_2
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {R Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) (hne : Rpos.Nonempty)
    (hA : Assump1 Rpos T b σ k) (hH : HolderHalf Rpos T b σ k)
    (hξ : ξ ∈ openWeylChamber Rpos) (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    (hp8 : (8 : ℝ≥0∞) < pStar Rpos T σ k)
    {c : ℝ} (hc1 : 1 < c) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ico 0 (1 / 2)) :
    ∃ Cθ₀ > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n,
      (T : ℝ) * LK Rpos T k * (Rpos.inf' hne (fun α ↦ ⟪α, ξ⟫_ℝ)) ^ (-2 : ℤ) < (n : ℝ) →
      ∀ θ ∈ Set.Icc 0 θ₀,
        let εn := c * Real.sqrt (LK Rpos T k * gridStep T n)
        Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
          (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2) ∂P) ≤
          Cθ₀ / Real.sqrt n := by
  obtain ⟨Cθ₀, hCθ₀_pos, hbd⟩ :=
    theorem_main_2_aux hB hc hR hpos hne hA hH hξ hX hp8 hc1 hθ₀
  exact ⟨Cθ₀, hCθ₀_pos, fun n hn hn_gt θ hθ ↦ (hbd n hn hn_gt θ hθ).2⟩

/-- **Theorem 4.5** (`main_5`, lines 2646–2660 of `arXiv:2410.10457`):
under `Assump1`, `HolderHalf`, $p_* > 8$, $c > 1$, $\varepsilon_n = c \sqrt{L_k \Delta t}$, and
$\theta_0 \in [0, 1/2)$, for any $\gamma \in [3/4, 1 - 2/p_*)$ there exists
$C_{\gamma, \theta_0} > 0$ such that for all
$n > T L_k (\min_{\alpha \in R_+} \langle \alpha, \xi \rangle)^{-2}$ (with $n \ge 1$) and all
$\theta \in [0, \theta_0]$,
$$\mathbb{P}\big(X^{(n,\theta)}_{\varepsilon_n}(t_\ell) \in \mathbb{W}\
  \text{for all}\ \ell = 1, \ldots, n\big) \ge 1 - \frac{C_{\gamma,\theta_0}}{n^\gamma}.$$ -/
theorem theorem_main_5
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {R Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) (hne : Rpos.Nonempty)
    (hA : Assump1 Rpos T b σ k) (hH : HolderHalf Rpos T b σ k)
    (hξ : ξ ∈ openWeylChamber Rpos) (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    (hp8 : (8 : ℝ≥0∞) < pStar Rpos T σ k)
    {c : ℝ} (hc1 : 1 < c) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ico 0 (1 / 2))
    {γ : ℝ} (hγ0 : 3 / 4 ≤ γ) (hγ1 : γ < 1)
    (hγ_p : ENNReal.ofReal (2 * γ / (1 - γ) + 2) < pStar Rpos T σ k) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (T : ℝ) * LK Rpos T k * (Rpos.inf' hne (fun α ↦ ⟪α, ξ⟫_ℝ)) ^ (-2 : ℤ) < (n : ℝ) →
      ∀ θ ∈ Set.Icc 0 θ₀,
        let εn := c * Real.sqrt (LK Rpos T k * gridStep T n)
        1 - C / (n : ℝ) ^ γ ≤
          P.real {ω | ∀ ℓ ∈ Finset.Icc 1 n,
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω ∈ openWeylChamber Rpos} := by
  classical
  have := hB.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hTpos
  · subst hT0
    refine ⟨1, one_pos, fun n hn _ θ _ ↦ ?_⟩
    dsimp only
    have hset : {ω | ∀ ℓ ∈ Finset.Icc 1 n,
        thetaScheme B 0 Set.univ b σ (fKEps Rpos k (c * Real.sqrt (LK Rpos 0 k * gridStep 0 n)))
          ξ n θ ℓ ω ∈ openWeylChamber Rpos} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro ℓ _
      rw [thetaScheme_of_T_eq_zero B b σ _ (Set.mem_univ ξ) n θ ℓ ω]
      exact hξ
    rw [hset, probReal_univ]
    have hnn : 0 ≤ (1 : ℝ) / (n : ℝ) ^ γ := by positivity
    linarith
  · have h1mγ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
    have hγ_pos : 0 < γ := by linarith
    set p : ℝ := 2 * γ / (1 - γ)
    have hp_pos : 0 < p := by positivity
    have hp2 : (2 : ℝ≥0∞) < pStar Rpos T σ k := lt_trans (by norm_num) hp8
    obtain ⟨Cθ₀, hCθ₀_pos, hmain2⟩ :=
      theorem_main_2_aux hB hc hR hpos hne hA hH hξ hX hp8 hc1 hθ₀
    obtain ⟨C_th, hCth_pos, hth⟩ :=
      lemma_Lem_theta_0 hB hc hR hpos hne hA hξ hX hp2 hp_pos hγ_p
    let M_α : ℝ := Rpos.sup' hne (fun α ↦ ‖α‖)
    have hMα_nn : 0 ≤ M_α := (norm_nonneg _).trans
      (Finset.le_sup' (fun α ↦ ‖α‖) hne.choose_spec)
    let K_ε : ℝ := c * Real.sqrt (LK Rpos T k * (T : ℝ))
    have hKε_nn : 0 ≤ K_ε := by
      have hc0 : 0 ≤ c := by linarith
      exact mul_nonneg hc0 (Real.sqrt_nonneg _)
    let C : ℝ := Cθ₀ ^ 2 + C_th * (K_ε + M_α) ^ p
    have hC_pos : 0 < C := by
      have h2 : 0 ≤ C_th * (K_ε + M_α) ^ p :=
        mul_nonneg hCth_pos.le (Real.rpow_nonneg (add_nonneg hKε_nn hMα_nn) p)
      linarith [sq_pos_of_pos hCθ₀_pos]
    refine ⟨C, hC_pos, fun n hn hn_gt θ hθ ↦ ?_⟩
    set εn : ℝ := c * Real.sqrt (LK Rpos T k * gridStep T n)
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hΔt_pos : 0 < gridStep T n := gridStep_pos hTpos hn
    have hLK_pos : 0 < LK Rpos T k := LK_pos_of_mem_chamber hne hA hξ
    have hεn_pos : 0 < εn := by
      have hc0 : 0 < c := by linarith
      exact mul_pos hc0 (Real.sqrt_pos.mpr (mul_pos hLK_pos hΔt_pos))
    have hh : gridStep T n < εn ^ 2 / LK Rpos T k := gridStep_lt_eps_sq_div_LK hLK_pos hΔt_pos hc1
    set δ : ℝ := (n : ℝ) ^ (-(1 - γ) / 2)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hn_pos_r _
    let E_good : Set Ω := {ω | ∀ ℓ ∈ Finset.Icc 1 n,
      thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω ∈ openWeylChamber Rpos}
    let E_hit : Set Ω := {ω | ∃ α ∈ Rpos, ∃ ℓ ∈ Finset.Icc 1 n,
      ⟪α, thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω⟫_ℝ ≤ εn}
    have hIcc_ne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    let S_err : Ω → ℝ := fun ω ↦ (Finset.Icc 1 n).sup' hIcc_ne
      (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
        thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2)
    let E_err : Set Ω := {ω | δ ^ 2 ≤ S_err ω}
    let E_X : Set Ω := {ω | ∃ α ∈ Rpos, ∃ s ≤ gridTime T n n, ⟪α, X s ω⟫_ℝ ≤ εn + M_α * δ}
    have hY_sm := thetaScheme_truncated_stronglyMeasurable hB hTpos hA hεn_pos ξ hn hh hθ.1
      (hθ.2.trans_lt hθ₀.2)
    have hgood_meas : MeasurableSet E_good := by
      have hmem_m (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 n) :
          MeasurableSet {ω | thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω ∈
            openWeylChamber Rpos} :=
        (isOpen_openWeylChamber Rpos).measurableSet.preimage
          ((hY_sm ℓ (Finset.mem_Icc.mp hℓ).2).mono (ℱ.le _)).measurable
      have heq : E_good = ⋂ ℓ ∈ Finset.Icc 1 n,
          {ω | thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω ∈
            openWeylChamber Rpos} := by
        ext ω; simp [E_good]
      rw [heq]; exact Finset.measurableSet_biInter _ hmem_m
    have hcompl_sub : E_goodᶜ ⊆ E_err ∪ E_X := by
      intro ω hω
      by_cases herr : ω ∈ E_err
      · exact Or.inl herr
      · right
        have hnot_good : ∃ ℓ ∈ Finset.Icc 1 n,
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω ∉ openWeylChamber Rpos := by
          by_contra hall; push Not at hall; exact hω hall
        obtain ⟨ℓ, hℓ, hnotW⟩ := hnot_good
        have hex_α : ∃ α ∈ Rpos,
            ⟪α, thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω⟫_ℝ ≤ 0 := by
          by_contra hall; push Not at hall
          exact hnotW (mem_openWeylChamber_iff.mpr hall)
        obtain ⟨α, hα, hα_le⟩ := hex_α
        refine ⟨α, hα, gridTime T n ℓ, gridTime_mono T n (Finset.mem_Icc.mp hℓ).2, ?_⟩
        have hsq_lt : ‖X (gridTime T n ℓ) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2 < δ ^ 2 :=
          lt_of_le_of_lt (Finset.le_sup' (fun j ↦ ‖X (gridTime T n j) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ j ω‖ ^ 2) hℓ)
            (lt_of_not_ge herr)
        have hnorm_le : ‖X (gridTime T n ℓ) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ≤ δ := by
          nlinarith [norm_nonneg (X (gridTime T n ℓ) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω)]
        have hα_norm : ‖α‖ ≤ M_α := Finset.le_sup' (fun β ↦ ‖β‖) hα
        have hin : ⟪α, X (gridTime T n ℓ) ω -
            thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω⟫_ℝ ≤ M_α * δ :=
          (real_inner_le_norm _ _).trans
            (mul_le_mul hα_norm hnorm_le (norm_nonneg _) hMα_nn)
        rw [inner_sub_right] at hin
        linarith
    have hP_err : P E_err ≤ ENNReal.ofReal (Cθ₀ ^ 2 / (n : ℝ) ^ γ) := by
      obtain ⟨hS_int, hmain2_n⟩ := hmain2 n hn hn_gt θ hθ
      have hS_nn : ∀ ω, 0 ≤ S_err ω := fun ω ↦
        (sq_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖X (gridTime T n j) ω -
          thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ j ω‖ ^ 2)
          (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
      have hS_int_le : ∫ ω, S_err ω ∂P ≤ Cθ₀ ^ 2 / (n : ℝ) := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmain2_n 2
        rw [Real.sq_sqrt (integral_nonneg hS_nn), div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
        exact hsq
      have hS_meas : AEMeasurable S_err P := by
        have hX_sde := ((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).2
        have hsup : ∀ (S : Finset ℕ) (hS : S.Nonempty),
            (∀ ℓ ∈ S, Measurable (fun ω ↦ ‖X (gridTime T n ℓ) ω -
              thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2)) →
            Measurable (fun ω ↦ S.sup' hS (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
              thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2)) := by
          intro S
          induction S using Finset.cons_induction with
          | empty => intro hS; exact False.elim (Finset.not_nonempty_empty hS)
          | cons a s ha ih =>
            intro hS hf
            by_cases hs : s.Nonempty
            · have heq : (fun ω ↦ (Finset.cons a s ha).sup' hS (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
                  thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2)) =
                  fun ω ↦ max (‖X (gridTime T n a) ω -
                    thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ a ω‖ ^ 2)
                    (s.sup' hs (fun ℓ ↦ ‖X (gridTime T n ℓ) ω -
                      thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2)) := by
                ext ω; exact Finset.sup'_cons hs _
              rw [heq]
              exact (hf a (Finset.mem_cons_self a s)).max
                (ih hs fun ℓ hℓ ↦ hf ℓ (Finset.mem_cons_of_mem hℓ))
            · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
              simpa using hf a (Finset.mem_cons_self a _)
        exact (hsup (Finset.Icc 1 n) hIcc_ne fun ℓ hℓ ↦
          ((((hX_sde.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
              (measurable_const.prodMk measurable_id)).sub
            ((hY_sm ℓ (Finset.mem_Icc.mp hℓ).2).mono (ℱ.le _))).norm.pow 2).measurable).aemeasurable
      have hmarkov := mul_meas_ge_le_lintegral₀ (hS_meas.ennreal_ofReal) (ENNReal.ofReal (δ ^ 2))
      have hset_eq : E_err = {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (S_err ω)} := by
        ext ω; simp [E_err, ENNReal.ofReal_le_ofReal_iff (hS_nn ω)]
      have hlint_le : ∫⁻ ω, ENNReal.ofReal (S_err ω) ∂P ≤ ENNReal.ofReal (Cθ₀ ^ 2 / (n : ℝ)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hS_int (.of_forall hS_nn)]
        exact ENNReal.ofReal_le_ofReal hS_int_le
      have hδ2_eq : δ ^ 2 = (n : ℝ) ^ (-(1 - γ)) := by
        dsimp only [δ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos_r.le]
        congr 1; ring
      have hdiv_eq : (δ ^ 2)⁻¹ * (Cθ₀ ^ 2 / (n : ℝ)) = Cθ₀ ^ 2 / (n : ℝ) ^ γ := by
        rw [hδ2_eq, ← Real.rpow_neg hn_pos_r.le, neg_neg]
        calc (n : ℝ) ^ (1 - γ) * (Cθ₀ ^ 2 / (n : ℝ))
            = Cθ₀ ^ 2 * ((n : ℝ) ^ (1 - γ) * (n : ℝ) ^ (-1 : ℝ)) := by
              rw [Real.rpow_neg_one]; ring
          _ = Cθ₀ ^ 2 * (n : ℝ) ^ ((1 - γ) + (-1 : ℝ)) := by rw [← Real.rpow_add hn_pos_r]
          _ = Cθ₀ ^ 2 / (n : ℝ) ^ γ := by
              rw [show (1 - γ) + (-1 : ℝ) = -γ by ring, Real.rpow_neg hn_pos_r.le, div_eq_mul_inv]
      calc P E_err
          = ENNReal.ofReal (δ ^ 2)⁻¹ * (ENNReal.ofReal (δ ^ 2) * P E_err) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (δ ^ 2)⁻¹ * ENNReal.ofReal (Cθ₀ ^ 2 / (n : ℝ)) := by
            rw [hset_eq]
            exact mul_le_mul_of_nonneg_left (hmarkov.trans hlint_le) zero_le
        _ = ENNReal.ofReal (Cθ₀ ^ 2 / (n : ℝ) ^ γ) := by
            rw [← ENNReal.ofReal_mul (by positivity), hdiv_eq]
    have hP_X : P E_X ≤ ENNReal.ofReal (C_th * (K_ε + M_α) ^ p / (n : ℝ) ^ γ) := by
      have harg_pos : 0 < εn + M_α * δ := by positivity
      have hth_n := hth harg_pos hn n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
      refine hth_n.trans (ENNReal.ofReal_le_ofReal ?_)
      have hεn_le : εn ≤ K_ε * δ := by
        have hεn_eq : εn = K_ε * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          dsimp only [εn, K_ε]
          rw [gridStep_def, ← mul_div_assoc, Real.sqrt_div (mul_nonneg hLK_pos.le T.coe_nonneg),
            ← mul_div_assoc, Real.sqrt_eq_rpow (n : ℝ), div_eq_mul_inv,
            ← Real.rpow_neg hn_pos_r.le]
        rw [hεn_eq]
        refine mul_le_mul_of_nonneg_left ?_ hKε_nn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hsum_le : εn + M_α * δ ≤ (K_ε + M_α) * δ := by linarith
      have hδp : δ ^ p = ((n : ℝ) ^ γ)⁻¹ := by
        dsimp only [δ, p]
        rw [← Real.rpow_mul hn_pos_r.le,
          show (-(1 - γ) / 2) * (2 * γ / (1 - γ)) = -γ by field_simp [h1mγ_pos.ne'],
          Real.rpow_neg hn_pos_r.le]
      calc C_th * (εn + M_α * δ) ^ p
          ≤ C_th * ((K_ε + M_α) * δ) ^ p :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow harg_pos.le hsum_le hp_pos.le) hCth_pos.le
        _ = C_th * ((K_ε + M_α) ^ p * δ ^ p) := by
            rw [Real.mul_rpow (add_nonneg hKε_nn hMα_nn) hδ_pos.le]
        _ = C_th * (K_ε + M_α) ^ p / (n : ℝ) ^ γ := by rw [hδp, div_eq_mul_inv]; ring
    have hP_compl : P E_goodᶜ ≤ ENNReal.ofReal (C / (n : ℝ) ^ γ) := by
      calc P E_goodᶜ
          ≤ P (E_err ∪ E_X) := measure_mono hcompl_sub
        _ ≤ P E_err + P E_X := measure_union_le _ _
        _ ≤ ENNReal.ofReal (Cθ₀ ^ 2 / (n : ℝ) ^ γ) +
              ENNReal.ofReal (C_th * (K_ε + M_α) ^ p / (n : ℝ) ^ γ) := add_le_add hP_err hP_X
        _ = ENNReal.ofReal (C / (n : ℝ) ^ γ) := by
            rw [← ENNReal.ofReal_add (by positivity)
              (div_nonneg (mul_nonneg hCth_pos.le (Real.rpow_nonneg (add_nonneg hKε_nn hMα_nn) p))
                (Real.rpow_nonneg hn_pos_r.le γ))]
            congr 1; dsimp only [C]; ring
    have hPreal_compl : P.real E_goodᶜ ≤ C / (n : ℝ) ^ γ := by
      rw [Measure.real_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_compl).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg hC_pos.le (Real.rpow_nonneg hn_pos_r.le γ)))
    have hcompl_eq : P.real E_goodᶜ = 1 - P.real E_good := probReal_compl_eq_one_sub hgood_meas
    linarith

end

end

end Papers.arxiv_2410_10457
