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

public import Papers.arxiv_2410_10457.NegativeMomentsSup
public import Papers.arxiv_2410_10457.NumericalSchemes

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Truncated $\theta$-Scheme Error Analysis and `Assump2` Prerequisites (`arXiv:2410.10457`)

This module formalizes the standalone Section 4 lemmas (`lemma_Lem_app_X`, `lemma_Lem_theta_0`),
uniform-in-$\varepsilon$ `Assump2` instantiation (`assump2_truncatedRadialDunkl`), pathwise
chamber localization (`truncatedRadialDunkl_eq_radialDunkl_of_chamber_gt`), and the local
truncation error and $L^2$-increment bounds (`truncatedRadialDunkl_rg_and_incr_bounds`) for the
truncated radial Dunkl $\theta$-scheme of Do, Ngo, and Taguchi (`arXiv:2410.10457`, lines
2124–2597).
-/

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set Finset EuclideanRootSystem
  TauCeti TauCeti.Probability

namespace Papers.arxiv_2410_10457

public section

variable {d r : ℕ}

/-! ### Section 1: Private Helpers -/

section PrivateHelpers

private lemma minRoot_continuous (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (hne : Rpos.Nonempty) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Rpos.inf' hne (fun β ↦ ⟪β, x⟫_ℝ)) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a =>
    have h : (fun x : EuclideanSpace ℝ (Fin d) ↦ ({a} : Finset _).inf' _ (fun β ↦ ⟪β, x⟫_ℝ)) =
        fun x ↦ ⟪a, x⟫_ℝ := funext fun x ↦ Finset.inf'_singleton (f := fun β ↦ ⟪β, x⟫_ℝ)
    rw [h]; exact continuous_const.inner continuous_id
  | cons a s ha hs ih =>
    have h : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (Finset.cons a s ha).inf' _ (fun β ↦ ⟪β, x⟫_ℝ)) =
        fun x ↦ min ⟪a, x⟫_ℝ (s.inf' hs (fun β ↦ ⟪β, x⟫_ℝ)) :=
      funext fun x ↦ Finset.inf'_cons hs (f := fun β ↦ ⟪β, x⟫_ℝ)
    rw [h]; exact (continuous_const.inner continuous_id).min ih

private lemma minRoot_measurable (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (hne : Rpos.Nonempty) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Rpos.inf' hne (fun β ↦ ⟪β, x⟫_ℝ)) :=
  (minRoot_continuous Rpos hne).measurable

private lemma exists_everywhere_continuous_aug {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_pred : IsStronglyPredictable ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) :
    ∃ Xc : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      StronglyAdapted (ℱ.ambientNullAugmentation P) Xc ∧
      (∀ ω, Continuous (fun t ↦ Xc t ω)) ∧ Xc ≡ᵐ[P] X := by
  classical
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hX_cont
  have hN_ae : ∀ᵐ ω ∂P, ω ∈ Nᶜ := by
    rw [ae_iff]; simpa only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using hN_null
  refine ⟨fun t ω ↦ if ω ∈ Nᶜ then X t ω else 0, fun t ↦
      ((hX_pred.stronglyAdapted t).mono (ℱ.le_ambientNullAugmentation P t)).ite
        (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null).compl
        stronglyMeasurable_const,
    fun ω ↦ by
      by_cases hω : ω ∈ Nᶜ
      · have hcω : Continuous (fun t ↦ X t ω) := not_not.mp fun hc' ↦ hω (hN_sub hc')
        simpa only [hω, ↓reduceIte] using hcω
      · simpa only [hω, ↓reduceIte] using continuous_const,
    hN_ae.mono fun _ hω _ ↦ ite_eq_left hω⟩

private lemma isMultiBrownianSDESolution_ambientNullAugmentation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsMultiBrownianSDESolution hB T b σ ξ X) :
    IsMultiBrownianSDESolution hB.ambientNullAugmentation T b σ ξ X := by
  have hle := ℱ.le_ambientNullAugmentation P
  refine isMultiBrownianSDESolution_iff.mpr
    ⟨hX.isStronglyPredictable.mono (ProbabilityTheory.predictable_mono hle),
      hX.ae_continuous, hX.ae_integrableOn_drift,
      fun i j ↦ locallyBrownianIntegrable_mono hle (hX.locallyBrownianIntegrable_diff i j),
      fun i ↦ ?_⟩
  have haug (j : Fin r) := (hB.coord_isFilteredPreBrownianReal j)
    |>.localItoIntegral_ambientNullAugmentation_indist (hc j)
    (hX.locallyBrownianIntegrable_diff i j)
  filter_upwards [hX.ae_eq_coord i, ae_all_iff.mpr haug] with ω hcoord hloc t ht
  rw [hcoord t ht]; congr 1
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (hloc j t).symm

private lemma LK_pos_of_mem_chamber {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : Rpos.Nonempty) (hA : Assump1 Rpos T b σ k)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos) :
    0 < LK Rpos T k := by
  obtain ⟨α₀, hα₀⟩ := hne
  have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by
    have hp := (mem_openWeylChamber_iff.mp hξ) α₀ hα₀
    rw [h0, inner_zero_left] at hp; exact lt_irrefl 0 hp
  exact hA.LK_pos ⟨α₀, hα₀, hα₀_ne⟩

private lemma oneSidedLipschitz_b_add_fKEps {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ L ≥ 0, ∀ s ≤ T, ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        ⟪x - y, (b s x + fKEps Rpos k ε s x) - (b s y + fKEps Rpos k ε s y)⟫_ℝ ≤
          L * ‖x - y‖ ^ 2 ∧
        frobNorm (clipTime T σ s x - clipTime T σ s y) ≤ L * ‖x - y‖ := by
  rcases hA.b_lip with ⟨Lb, hLb_nn, hLb⟩
  rcases hA.sigma_lip with ⟨Lσ, _, hLσ⟩
  refine ⟨max Lb Lσ, le_max_of_le_left hLb_nn, fun s hs x _ y _ ↦ ⟨?_, ?_⟩⟩
  · rw [show (b s x + fKEps Rpos k ε s x) - (b s y + fKEps Rpos k ε s y) =
      (b s x - b s y) + (fKEps Rpos k ε s x - fKEps Rpos k ε s y) by abel, inner_add_right]
    have h1 : ⟪x - y, b s x - b s y⟫_ℝ ≤ Lb * ‖x - y‖ ^ 2 :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hLb s hs x y) (norm_nonneg _)).trans_eq (by ring))
    have h2 := inner_sub_fKEps_nonpos hA hε hs x y
    have h3 := mul_le_mul_of_nonneg_right (le_max_left Lb Lσ) (sq_nonneg ‖x - y‖)
    linarith
  · rw [clipTime_of_le hs, clipTime_of_le hs]
    exact (hLσ s hs x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end PrivateHelpers

/-! ### Section 2: Standalone Section 4 Lemmas (`Lem_app_X` and `Lem_theta_0`) -/

/-- **Lemma 4.3** (`Lem_app_X`, lines 2195–2212 of `main.tex`):
under `Assump1`, if $p_* > 4$, then for any $p \in [2, p_*/2)$ there exists $C_p > 0$ such that
for all $\varepsilon > 0$ and every strong solution $X_\varepsilon$ of the $\varepsilon$-truncated
radial Dunkl SDE Eq. (16),
$\mathbb{E}[\sup_{0 \le t \le T} |X(t) - X_\varepsilon(t)|^p]^{1/p} \le C_p \varepsilon$. -/
theorem lemma_Lem_app_X
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {R Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) (hne : Rpos.Nonempty)
    (hA : Assump1 Rpos T b σ k) (hξ : ξ ∈ openWeylChamber Rpos)
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    (_hp4 : (4 : ℝ≥0∞) < pStar Rpos T σ k)
    {p : ℝ} (hp2 : 2 ≤ p) (hp_lt : ENNReal.ofReal (2 * p) < pStar Rpos T σ k) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)},
      IsTruncatedRadialDunklSolution hB Rpos T b σ k ε ξ Xε →
        Integrable (fun ω ↦ sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) ^ p) P ∧
          (∫ ω, sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) ^ p ∂P) ^ (1 / p) ≤ C * ε :=
  lemma_Lem_app_X_of_bounds hB hc hA hX hp2
    (theorem_Thm_negative_pointwise hB hc hR hpos hne hA hξ hX (by linarith : 0 < 2 * p) hp_lt)

/-- **Lemma 4.4** (`Lem_theta_0`, lines 2308–2324 of `main.tex`):
under `Assump1`, if $p_* > 2$, then for any $p \in (0, p_* - 2)$ there exists $C_p > 0$ such that
for all $\varepsilon > 0$, $n \ge 1$, and $\ell \in \{1, \ldots, n\}$,
$\mathbb{P}(\exists \alpha \in R_+,\, \exists s \le t_\ell,\, \langle \alpha, X(s) \rangle \le
\varepsilon) \le C_p \varepsilon^p$. -/
theorem lemma_Lem_theta_0
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {R Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) (hne : Rpos.Nonempty)
    (hA : Assump1 Rpos T b σ k) (hξ : ξ ∈ openWeylChamber Rpos)
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    (_hp2 : (2 : ℝ≥0∞) < pStar Rpos T σ k)
    {p : ℝ} (hp0 : 0 < p) (hp_lt : ENNReal.ofReal (p + 2) < pStar Rpos T σ k) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {n : ℕ}, 1 ≤ n → ∀ ℓ ∈ Finset.Icc 1 n,
      P {ω | ∃ α ∈ Rpos, ∃ s ≤ gridTime T n ℓ, ⟪α, X s ω⟫_ℝ ≤ ε} ≤
        ENNReal.ofReal (C * ε ^ p) :=
  lemma_Lem_theta_0_of_bounds hB hX hp0
    (theorem_Thm_negative_sup hB hc hR hpos hne hA hξ hX hp0 hp_lt)

/-! ### Section 3: Uniform `Assump2` Instantiation and Pathwise Localization -/

/-- Instantiation of `Assump2` on `D = Set.univ` with `g = fKEps Rpos k ε` and
`h₀ = ε ^ 2 / LK Rpos T k`, with Lipschitz/Hölder constant `Lbs > 0` independent of `ε` and
`Xε`, under global $1/2$-Hölder time-regularity of `(b, σ)`. -/
theorem assump2_truncatedRadialDunkl
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hne : Rpos.Nonempty) (hA : Assump1 Rpos T b σ k)
    (hb_all : ∃ Cb ≥ 0, ∀ s ≤ T, ∀ t ≤ T, ∀ x,
      ‖b t x - b s x‖ ≤ Cb * Real.sqrt |(t : ℝ) - (s : ℝ)|)
    (hσ_all : ∃ Cσ ≥ 0, ∀ s ≤ T, ∀ t ≤ T, ∀ x,
      frobNorm (σ t x - σ s x) ≤ Cσ * Real.sqrt |(t : ℝ) - (s : ℝ)|)
    (hξ : ξ ∈ openWeylChamber Rpos) :
    ∃ Lbs > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)},
      IsTruncatedRadialDunklSolution hB Rpos T b σ k ε ξ Xε →
        Assump2 hB T Set.univ b σ (fKEps Rpos k ε) ξ Xε Lbs (ε ^ 2 / LK Rpos T k) := by
  rcases hA.b_lip with ⟨Lb, _, hLb⟩
  rcases hA.sigma_lip with ⟨Lσ, _, hLσ⟩
  rcases hA.frobNorm_sigma_bdd hne with ⟨Mσ, _, hMσ⟩
  rcases hb_all with ⟨Cb, _, hCb⟩
  rcases hσ_all with ⟨Cσ, hCσ_nn, hCσ⟩
  let Lbs : ℝ := max (max (max Lb Lσ) (max Mσ Cb)) Cσ + 1
  have hLbs_pos : 0 < Lbs := by
    have : 0 ≤ Cσ := hCσ_nn
    linarith [le_max_right (max (max Lb Lσ) (max Mσ Cb)) Cσ]
  have hLK_pos : 0 < LK Rpos T k := LK_pos_of_mem_chamber hne hA hξ
  refine ⟨Lbs, hLbs_pos, fun {ε} hε {Xε} hXε ↦ {
    isOpen_D := isOpen_univ
    xi_mem := Set.mem_univ ξ
    b_meas := hA.b_meas
    sigma_meas := hA.sigma_meas
    g_meas := measurable_fKEps hA.k_meas ε
    isSol := (isTruncatedRadialDunklSolution_iff hB Rpos T b σ k ε ξ Xε).mp hXε
    ae_mem_D := .of_forall fun _ _ _ ↦ Set.mem_univ _
    g_growth := ⟨(∑ α ∈ Rpos, kSup T k α) + 1, by
      linarith [Finset.sum_nonneg (s := Rpos) fun α _ ↦ kSup_nonneg T k α],
      fun t ht x _ ↦ by linarith [inner_self_fKEps_le hA hε ht x]⟩
    g_dissipative := fun t ht x _ y _ ↦ inner_sub_fKEps_nonpos hA hε ht x y
    hLbs_pos := hLbs_pos
    coeff_reg := fun s hs t ht x y ↦ by
      have hL : Cb ≤ Lbs ∧ Lb ≤ Lbs ∧ Cσ ≤ Lbs ∧ Lσ ≤ Lbs ∧ Mσ ≤ Lbs := by
        dsimp only [Lbs]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [le_max_left Lb Lσ, le_max_right Lb Lσ,
          le_max_left Mσ Cb, le_max_right Mσ Cb, le_max_left (max Lb Lσ) (max Mσ Cb),
          le_max_right (max Lb Lσ) (max Mσ Cb), le_max_left (max (max Lb Lσ) (max Mσ Cb)) Cσ,
          le_max_right (max (max Lb Lσ) (max Mσ Cb)) Cσ]
      exact ⟨(hCb s hs t ht x).trans (mul_le_mul_of_nonneg_right hL.1 (Real.sqrt_nonneg _)),
        (hLb t ht x y).trans (mul_le_mul_of_nonneg_right hL.2.1 (norm_nonneg _)),
        (hCσ s hs t ht x).trans (mul_le_mul_of_nonneg_right hL.2.2.1 (Real.sqrt_nonneg _)),
        (hLσ t ht x y).trans (mul_le_mul_of_nonneg_right hL.2.2.2.1 (norm_nonneg _)),
        (hMσ t ht x).trans hL.2.2.2.2⟩
    hh₀_pos := div_pos (sq_pos_of_pos hε) hLK_pos
    implicit_unique := fun t ht x h hh0 hh1 ↦ by
      obtain ⟨y, hy, hyu⟩ := existsUnique_truncatedImplicit_eq hA hε ht hh0 hh1 x
      exact ⟨y, ⟨Set.mem_univ y, hy⟩, fun z hz ↦ hyu z hz.2⟩
  }⟩

/-- **Stopped coincidence / pathwise localization** for the truncated radial Dunkl SDE
Eq. (16): up to any deterministic time $t_1 \le T$, on the event where $\langle \alpha,
X(s) \rangle > \varepsilon$ for all $\alpha \in R_+$ and $s \in [0, t_1]$ (i.e.
$\tau_\varepsilon > t_1$), $X$ and $X_\varepsilon$ agree pathwise on $[0, t_1]$ $P$-a.s. -/
theorem truncatedRadialDunkl_eq_radialDunkl_of_chamber_gt
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hA : Assump1 Rpos T b σ k)
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    {ε : ℝ} (hε : 0 < ε)
    {Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXε : IsTruncatedRadialDunklSolution hB Rpos T b σ k ε ξ Xε)
    {t₁ : ℝ≥0} (ht₁ : t₁ ≤ T) :
    ∀ᵐ ω ∂P, (∀ α ∈ Rpos, ∀ s ≤ t₁, ε < ⟪α, X s ω⟫_ℝ) → ∀ t ≤ t₁, X t ω = Xε t ω := by
  have := hB.isProbabilityMeasure
  obtain ⟨_, hX_sde⟩ := (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX
  have hXε_sde := (isTruncatedRadialDunklSolution_iff hB Rpos T b σ k ε ξ Xε).mp hXε
  by_cases hne : Rpos.Nonempty
  · by_cases hξ_gt : ∀ α ∈ Rpos, ε < ⟪α, ξ⟫_ℝ
    · obtain ⟨Xc, hXc_sa, hXc_cont, hXc_ind⟩ :=
        exists_everywhere_continuous_aug hX_sde.isStronglyPredictable hX_sde.ae_continuous
      let mMin (t : ℝ≥0) (ω : Ω) : ℝ := Rpos.inf' hne fun α ↦ ⟪α, Xc t ω⟫_ℝ
      have hmMin_cont (ω : Ω) : Continuous (fun t ↦ mMin t ω) :=
        (minRoot_continuous Rpos hne).comp (hXc_cont ω)
      have hmMin_ad : Adapted (ℱ.ambientNullAugmentation P) mMin := fun t ↦
        (minRoot_measurable Rpos hne).comp (hXc_sa t).measurable
      let τRaw : Ω → WithTop ℝ≥0 := hittingAfter mMin (Set.Iic ε) 0
      let τ (ω : Ω) : WithTop ℝ≥0 := min (T : WithTop ℝ≥0) (τRaw ω)
      have hτ_stop : IsStoppingTime (ℱ.ambientNullAugmentation P) τ :=
        (isStoppingTime_const _ T).min
          (hmMin_ad.isStoppingTime_hittingAfter_of_isClosed hmMin_cont isClosed_Iic 0)
      have hcoinc : ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ τ ω → X t ω = Xε t ω := by
        refine eq_ae_of_isMultiBrownianSDESolution_of_eq_on_stopped hB.ambientNullAugmentation hc
          (isMultiBrownianSDESolution_ambientNullAugmentation hc hX_sde)
          (isMultiBrownianSDESolution_ambientNullAugmentation hc hXε_sde)
          EventuallyEq.rfl hτ_stop (U := Set.univ) ?_ (oneSidedLipschitz_b_add_fKEps hA hε)
        filter_upwards [hXc_ind] with ω hω s _ hsτ
        have hlt_raw : (s : WithTop ℝ≥0) < τRaw ω := lt_of_lt_of_le hsτ (min_le_right _ _)
        have hm_gt : ε < mMin s ω := by
          by_contra hle
          exact hlt_raw.not_ge ((isClosed_Iic.hittingAfter_le_iff (hmMin_cont ω)).mpr
            ⟨s, ⟨zero_le, le_rfl⟩, not_lt.mp hle⟩)
        have hge : ∀ α ∈ Rpos, ε ≤ ⟪α, X s ω⟫_ℝ := fun α hα ↦ by
          rw [← hω s]
          exact (hm_gt.trans_le (Finset.inf'_le _ hα)).le
        exact ⟨trivial, trivial, by rw [fKEps_eq_fK_of_le hge], rfl⟩
      filter_upwards [hcoinc, hXc_ind] with ω hω hXc hgt t ht
      have hnot_le : ¬ τRaw ω ≤ (t₁ : WithTop ℝ≥0) := by
        intro hle
        obtain ⟨s, hs, hms⟩ := (isClosed_Iic.hittingAfter_le_iff (hmMin_cont ω)).mp hle
        obtain ⟨α, hα, hα_le⟩ := (Finset.inf'_le_iff hne).mp (Set.mem_Iic.mp hms)
        rw [hXc s] at hα_le
        exact not_le.mpr (hgt α hα s hs.2) hα_le
      have ht₁_le_τ : (t₁ : WithTop ℝ≥0) ≤ τ ω :=
        le_min (WithTop.coe_le_coe.mpr ht₁) (lt_of_not_ge hnot_le).le
      exact hω t (ht.trans ht₁) ((WithTop.coe_le_coe.mpr ht).trans ht₁_le_τ)
    · push Not at hξ_gt
      obtain ⟨α, hα, hα_le⟩ := hξ_gt
      filter_upwards [hX_sde.zero_ae_eq hc] with ω h0 hgt
      exfalso
      have hlt := hgt α hα 0 zero_le
      rw [h0] at hlt
      exact not_le.mpr hlt hα_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hcoinc : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = Xε t ω := by
      have hf_eq : (fun t x ↦ b t x + fK Rpos k t x) = fun t x ↦ b t x + fKEps Rpos k ε t x := by
        ext t x i; simp [fK_def, fKEps_def, hne]
      refine eq_ae_of_isMultiBrownianSDESolution_of_oneSidedLipschitz hB hc
        (hf_eq ▸ hX_sde) hXε_sde (U := Set.univ) (.of_forall fun _ _ _ ↦ ⟨trivial, trivial⟩)
        (oneSidedLipschitz_b_add_fKEps hA hε)
    exact hcoinc.mono fun _ hω _ t ht ↦ hω t (ht.trans ht₁)

/-! ### Section 4: Deterministic Error Estimates and $L^6$ Increment Bound -/

section IncrementAndTruncationHelpers

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma norm_fKEps_sub_le_two_inv {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖fKEps Rpos k ε s x - fKEps Rpos k ε t y‖ ≤
      2 * (ε⁻¹ * ∑ α ∈ Rpos, kSup T k α * ‖α‖) :=
  (norm_sub_le _ _).trans (by linarith [norm_fKEps_le hA hε hs x, norm_fKEps_le hA hε ht y])

private lemma norm_setIntegral_Ioc_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ≥0} (hab : a ≤ b) {F : ℝ≥0 → E}
    (hF : IntegrableOn F (Set.Ioc a b) nnvolume)
    (hF2 : IntegrableOn (fun s ↦ ‖F s‖ ^ 2) (Set.Ioc a b) nnvolume) :
    ‖∫ s in Set.Ioc a b, F s ∂nnvolume‖ ^ 2 ≤
      ((b : ℝ) - (a : ℝ)) * ∫ s in Set.Ioc a b, ‖F s‖ ^ 2 ∂nnvolume := by
  have hlen : nnvolume.real (Set.Ioc a b) = (b : ℝ) - (a : ℝ) := by
    rw [Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hab]
  set I1 : ℝ := ∫ s in Set.Ioc a b, ‖F s‖ ∂nnvolume
  set I2 : ℝ := ∫ s in Set.Ioc a b, ‖F s‖ ^ 2 ∂nnvolume
  set L : ℝ := (b : ℝ) - (a : ℝ)
  have hL_nn : 0 ≤ L := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hnorm_le : ‖∫ s in Set.Ioc a b, F s ∂nnvolume‖ ≤ I1 := norm_integral_le_integral_norm _
  have hcs : I1 ^ 2 ≤ L * I2 := by
    rcases eq_or_lt_of_le hL_nn with hL0 | hLpos
    · have hab_eq : b - a = 0 := by ext; rw [NNReal.coe_sub hab]; exact hL0.symm
      have hlen0 : nnvolume (Set.Ioc a b) = 0 := by rw [nnvolume_Ioc, hab_eq]; simp
      have hI1_0 : I1 = 0 := setIntegral_measure_zero (fun s ↦ ‖F s‖) hlen0
      rw [hI1_0, ← hL0]; norm_num
    · set c : ℝ := I1 / L
      have h0 : 0 ≤ ∫ s in Set.Ioc a b, (‖F s‖ - c) ^ 2 ∂nnvolume :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
      have hexp : ∫ s in Set.Ioc a b, (‖F s‖ - c) ^ 2 ∂nnvolume =
          I2 - 2 * c * I1 + c ^ 2 * L := by
        have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ c ^ 2) (Set.Ioc a b) nnvolume :=
          integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
        have heq : (fun s ↦ (‖F s‖ - c) ^ 2) = fun s ↦ (‖F s‖ ^ 2 - 2 * c * ‖F s‖) + c ^ 2 :=
          funext fun _ ↦ by ring
        have hadd := integral_add (hF2.sub (hF.norm.const_mul (2 * c))) hconst
        have hsub := integral_sub hF2 (hF.norm.const_mul (2 * c))
        simp only [Pi.sub_apply, integral_const_mul, setIntegral_const,
          smul_eq_mul, hlen, mul_comm L (c ^ 2)] at hadd hsub
        rw [heq, hadd, hsub]
      have hc_eq : 2 * c * I1 - c ^ 2 * L = I1 ^ 2 / L := by
        dsimp only [c]; field_simp [hLpos.ne']; ring
      have hquad : 0 ≤ I2 - I1 ^ 2 / L := by linarith
      rwa [sub_nonneg, div_le_iff₀ hLpos, mul_comm] at hquad
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

private lemma mul3_le_amgm_rescaled {Δ u v w : ℝ} (hΔ : 0 < Δ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    u * v * w ≤ (1 / 3) * (u ^ 3 / Δ ^ 2 + Δ * v ^ 3 + Δ * w ^ 3) := by
  have hnn : 0 ≤ (1 / 2) * (u / Δ + v + w) * ((u / Δ - v) ^ 2 + (v - w) ^ 2 + (w - u / Δ) ^ 2) :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg (add_nonneg (div_nonneg hu hΔ.le) hv) hw))
      (by positivity)
  have h : 3 * (u / Δ * v * w) ≤ u ^ 3 / Δ ^ 3 + v ^ 3 + w ^ 3 := by
    linarith [show (u / Δ) ^ 3 + v ^ 3 + w ^ 3 - 3 * (u / Δ * v * w) =
      (1 / 2) * (u / Δ + v + w) * ((u / Δ - v) ^ 2 + (v - w) ^ 2 + (w - u / Δ) ^ 2) by ring,
      show (u / Δ) ^ 3 = u ^ 3 / Δ ^ 3 by ring]
  have hmul := (mul_le_mul_of_nonneg_left h hΔ.le).trans_eq
    (by field_simp [hΔ.ne'] : Δ * (u ^ 3 / Δ ^ 3 + v ^ 3 + w ^ 3) = u ^ 3 / Δ ^ 2 + Δ * v ^ 3 +
      Δ * w ^ 3)
  linarith [show Δ * (3 * (u / Δ * v * w)) = 3 * (u * v * w) by field_simp [hΔ.ne']]

private lemma mul_sq_le_amgm_rescaled {Δ u v : ℝ} (hΔ : 0 < Δ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * v ^ 2 ≤ (1 / 3) * (u ^ 3 / Δ ^ 2 + 2 * Δ * v ^ 3) := by
  have h := mul3_le_amgm_rescaled hΔ hu hv hv
  linarith [show u * v * v = u * v ^ 2 by ring, show Δ * v ^ 3 + Δ * v ^ 3 = 2 * Δ * v ^ 3 by ring]

private lemma pow6_sum_le_card_pow6_sum {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∑ a ∈ s, f a) ^ 6 ≤ (s.card : ℝ) ^ 6 * ∑ a ∈ s, f a ^ 6 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image s f hne
    have hsum : ∑ a ∈ s, f a ≤ (s.card : ℝ) * f a₀ :=
      (Finset.sum_le_sum fun a ha ↦ hmax a ha).trans_eq (by simp [nsmul_eq_mul])
    exact ((pow_le_pow_left₀ (Finset.sum_nonneg hf) hsum 6).trans_eq (mul_pow _ _ 6)).trans
      (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun a ha ↦ pow_nonneg (hf a ha) 6) ha₀) (by positivity))

private lemma pow6_add3_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ 6 ≤ 3 ^ 6 * (a ^ 6 + b ^ 6 + c ^ 6) := by
  let m : ℝ := max a (max b c)
  have hsum : a + b + c ≤ 3 * m := by
    linarith [le_max_left a (max b c), (le_max_left b c).trans (le_max_right a (max b c)),
      (le_max_right b c).trans (le_max_right a (max b c))]
  have hm_le : m ^ 6 ≤ a ^ 6 + b ^ 6 + c ^ 6 := by
    rcases max_choice a (max b c) with h1 | h1 <;> rcases max_choice b c with h2 | h2 <;>
      simp only [m, h1, h2] <;> linarith [pow_nonneg ha 6, pow_nonneg hb 6, pow_nonneg hc 6]
  exact ((pow_le_pow_left₀ (by linarith) hsum 6).trans_eq (mul_pow 3 m 6)).trans
    (mul_le_mul_of_nonneg_left hm_le (by positivity))

private lemma norm_euclidean_le_sum_abs (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, |v.ofLp i| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin d, |v.ofLp i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v.ofLp j)) (Finset.mem_univ i)) (abs_nonneg _)
  exact (Real.sqrt_sq (norm_nonneg v)).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg fun (i : Fin d) _ ↦ abs_nonneg (v.ofLp i))))

private lemma norm_fKEps_sub_sq_le
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε Ck : ℝ} (hε : 0 < ε)
    (hCk : ∀ s ≤ T, ∀ t ≤ T, ∀ α ∈ Rpos, |k t α - k s α| ≤ Ck * Real.sqrt |(t : ℝ) - (s : ℝ)|)
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖fKEps Rpos k ε s x - fKEps Rpos k ε t y‖ ^ 2 ≤
      2 * (Rpos.card : ℝ) * Ck ^ 2 * |(t : ℝ) - (s : ℝ)| *
        ∑ α ∈ Rpos, ‖α‖ ^ 2 * gEps ε ⟪α, x⟫_ℝ ^ 2 +
      2 * (Rpos.card : ℝ) *
        ∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 2 * |gEps ε ⟪α, x⟫_ℝ - gEps ε ⟪α, y⟫_ℝ| ^ 2 := by
  have htri : ‖fKEps Rpos k ε s x - fKEps Rpos k ε t y‖ ^ 2 ≤
      2 * ‖fKEps Rpos k ε s x - fKEps Rpos k ε t x‖ ^ 2 +
        2 * ‖fKEps Rpos k ε t x - fKEps Rpos k ε t y‖ ^ 2 := by
    rw [show fKEps Rpos k ε s x - fKEps Rpos k ε t y =
      (fKEps Rpos k ε s x - fKEps Rpos k ε t x) + (fKEps Rpos k ε t x - fKEps Rpos k ε t y) by abel]
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (fKEps Rpos k ε s x - fKEps Rpos k ε t x)
        (fKEps Rpos k ε t x - fKEps Rpos k ε t y)) 2
    nlinarith [sq_nonneg
      (‖fKEps Rpos k ε s x - fKEps Rpos k ε t x‖ - ‖fKEps Rpos k ε t x - fKEps Rpos k ε t y‖)]
  have htime : ‖fKEps Rpos k ε s x - fKEps Rpos k ε t x‖ ^ 2 ≤
      (Rpos.card : ℝ) * Ck ^ 2 * |(t : ℝ) - (s : ℝ)| *
        ∑ α ∈ Rpos, ‖α‖ ^ 2 * gEps ε ⟪α, x⟫_ℝ ^ 2 := by
    rw [fKEps_def, fKEps_def, ← Finset.sum_sub_distrib]
    have h1 : ‖∑ α ∈ Rpos, ((k s α * gEps ε ⟪α, x⟫_ℝ) • α - (k t α * gEps ε ⟪α, x⟫_ℝ) • α)‖ ≤
        ∑ α ∈ Rpos, |k s α - k t α| * ‖α‖ * gEps ε ⟪α, x⟫_ℝ :=
      (norm_sum_le Rpos _).trans (Finset.sum_le_sum fun α _ ↦ by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_mul, abs_mul,
          abs_of_pos (gEps_pos hε _)]; ring_nf; exact le_rfl)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Rpos
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      (fun α ↦ |k s α - k t α| * ‖α‖ * gEps ε ⟪α, x⟫_ℝ)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
    refine ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    have hk_st : |k s α - k t α| ^ 2 ≤ Ck ^ 2 * |(t : ℝ) - (s : ℝ)| := by
      rw [abs_sub_comm]
      have h_le := pow_le_pow_left₀ (abs_nonneg _) (hCk s hs t ht α hα) 2
      rwa [mul_pow, Real.sq_sqrt (abs_nonneg _)] at h_le
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hk_st
      (mul_nonneg (sq_nonneg ‖α‖) (sq_nonneg (gEps ε ⟪α, x⟫_ℝ)))).trans_eq (by ring))
  have hspace : ‖fKEps Rpos k ε t x - fKEps Rpos k ε t y‖ ^ 2 ≤
      (Rpos.card : ℝ) *
        ∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 2 * |gEps ε ⟪α, x⟫_ℝ - gEps ε ⟪α, y⟫_ℝ| ^ 2 := by
    rw [fKEps_def, fKEps_def, ← Finset.sum_sub_distrib]
    have h1 : ‖∑ α ∈ Rpos, ((k t α * gEps ε ⟪α, x⟫_ℝ) • α - (k t α * gEps ε ⟪α, y⟫_ℝ) • α)‖ ≤
        ∑ α ∈ Rpos, kSup T k α * ‖α‖ * |gEps ε ⟪α, x⟫_ℝ - gEps ε ⟪α, y⟫_ℝ| :=
      (norm_sum_le Rpos _).trans (Finset.sum_le_sum fun α hα ↦ by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← mul_sub, abs_mul,
          abs_of_pos (hA.k_pos t ht α hα)]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hA.k_le_kSup ht hα)
          (abs_nonneg _)) (norm_nonneg α)).trans_eq (by ring))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Rpos
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      (fun α ↦ kSup T k α * ‖α‖ * |gEps ε ⟪α, x⟫_ℝ - gEps ε ⟪α, y⟫_ℝ|)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
    exact ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ le_of_eq (by ring))
        (Nat.cast_nonneg _))
  exact (htri.trans (add_le_add (mul_le_mul_of_nonneg_left htime (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hspace (by norm_num : (0 : ℝ) ≤ 2)))).trans_eq (by ring)

private lemma truncatedRadialDunkl_incr_rpow_six_le
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0} (hT : 0 < T)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : Rpos.Nonempty) (hA : Assump1 Rpos T b σ k)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos)
    {c : ℝ} (hc1 : 1 < c) :
    ∃ C₅ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)},
      let εn := c * Real.sqrt (LK Rpos T k * gridStep T n)
      IsTruncatedRadialDunklSolution hB Rpos T b σ k εn ξ Xε →
        ∀ {s t : ℝ≥0}, s ≤ T → t ≤ T → |(t : ℝ) - (s : ℝ)| ≤ gridStep T n →
          Integrable (fun ω ↦ ‖Xε t ω - Xε s ω‖ ^ 6) P ∧
            ∫ ω, ‖Xε t ω - Xε s ω‖ ^ 6 ∂P ≤ C₅ * (gridStep T n) ^ 3 := by
  classical
  have := hB.isProbabilityMeasure
  rcases hA.b_linear_growth with ⟨Cb, hCb_nn, hCb⟩
  rcases hA.frobNorm_sigma_bdd hne with ⟨Mσ, hMσ_nn, hMσ⟩
  obtain ⟨C_mom6, hCmom6_nn, hmom6⟩ :=
    truncatedRadialDunkl_moment_uniform hB hc hA hne ξ (by norm_num : (0 : ℝ) < 6)
  have hLK_pos : 0 < LK Rpos T k := LK_pos_of_mem_chamber hne hA hξ
  let K₁ : ℝ := ∑ α ∈ Rpos, kSup T k α * ‖α‖
  have hK₁_nn : 0 ≤ K₁ :=
    Finset.sum_nonneg fun α _ ↦ mul_nonneg (kSup_nonneg T k α) (norm_nonneg α)
  have hc0 : 0 < c := by linarith
  let C_term : ℝ := bdgConst 6 * Mσ ^ 6 +
    (T : ℝ) ^ 3 * Cb ^ 6 * 2 ^ 6 * (1 + C_mom6) + K₁ ^ 6 / (c ^ 6 * LK Rpos T k ^ 3)
  let C₅ : ℝ := 1 + (d : ℝ) ^ 6 * (d : ℝ) * 3 ^ 6 * C_term
  have hC₅_pos : 0 < C₅ := by have := bdgConst_nonneg 6; positivity
  refine ⟨C₅, hC₅_pos, fun {n} hn {Xε} hXε ↦ ?_⟩
  set εn : ℝ := c * Real.sqrt (LK Rpos T k * gridStep T n)
  have hΔt_pos : 0 < gridStep T n := gridStep_pos hT hn
  have hΔt_leT : gridStep T n ≤ (T : ℝ) := gridStep_le hn
  have hεn_pos : 0 < εn := mul_pos hc0 (Real.sqrt_pos.mpr (mul_pos hLK_pos hΔt_pos))
  have hεn_sq : εn ^ 2 = c ^ 2 * (LK Rpos T k * gridStep T n) := by
    dsimp only [εn]; rw [mul_pow, Real.sq_sqrt (mul_pos hLK_pos hΔt_pos).le]
  have hdt6_div : (gridStep T n) ^ 6 * εn⁻¹ ^ 6 =
      (1 / (c ^ 6 * LK Rpos T k ^ 3)) * (gridStep T n) ^ 3 := by
    have hε6 : εn ^ 6 = c ^ 6 * LK Rpos T k ^ 3 * (gridStep T n) ^ 3 :=
      ((show εn ^ 6 = (εn ^ 2) ^ 3 by ring).trans (by rw [hεn_sq])).trans (by ring)
    rw [inv_pow, ← div_eq_mul_inv, hε6]; field_simp [hc0.ne', hLK_pos.ne', hΔt_pos.ne']
  have hXε_sde := (isTruncatedRadialDunklSolution_iff hB Rpos T b σ k εn ξ Xε).mp hXε
  obtain ⟨hSε_int, hSε_bd⟩ := hmom6 εn hεn_pos Xε hXε
  let Sε (ω : Ω) : ℝ := sSup ((fun u ↦ ‖Xε u ω‖) '' Set.Icc 0 T)
  have hSε_nn (ω : Ω) : 0 ≤ Sε ω := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  have hSε6_int : Integrable (fun ω ↦ Sε ω ^ 6) P := by simpa only [← Real.rpow_ofNat] using hSε_int
  have hSε6_bd : ∫ ω, Sε ω ^ 6 ∂P ≤ C_mom6 := by simpa only [← Real.rpow_ofNat] using hSε_bd
  have hfrob_clip (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : frobNorm (clipTime T σ u x) ≤ Mσ := by
    by_cases hu : u ≤ T
    · rw [clipTime_of_le hu]; exact hMσ u hu x
    · rw [clipTime_of_gt (not_le.mp hu)]
      have h0 : frobNorm (0 : Matrix (Fin d) (Fin r) ℝ) ^ 2 = 0 := by rw [frobNorm_sq]; simp
      nlinarith
  let H_diff (i : Fin d) (j : Fin r) (u : ℝ≥0) (ω : Ω) : ℝ := clipTime T σ u (Xε u ω) i j
  have hH_bi (i : Fin d) (j : Fin r) : BrownianIntegrable ℱ P (H_diff i j) := by
    have hF := (hXε_sde.locallyBrownianIntegrable_diff i j).isStronglyPredictable
    refine ⟨hF, fun S ↦ MemLp.of_bound (hF.mono ℱ.predictable_le_prod).aestronglyMeasurable Mσ
      (.of_forall fun p ↦ ?_)⟩
    simpa [Real.norm_eq_abs, Function.uncurry] using
      (abs_entry_le_frobNorm (clipTime T σ p.1 (Xε p.1 p.2)) i j).trans (hfrob_clip p.1 _)
  have hle_case : ∀ {s t : ℝ≥0}, s ≤ t → t ≤ T → (t : ℝ) - (s : ℝ) ≤ gridStep T n →
      Integrable (fun ω ↦ ‖Xε t ω - Xε s ω‖ ^ 6) P ∧
        ∫ ω, ‖Xε t ω - Xε s ω‖ ^ 6 ∂P ≤ C₅ * (gridStep T n) ^ 3 := by
    intro s t hst ht hts_dt
    have hM_bd (i : Fin d) :
        Integrable (fun ω ↦ |indepMultiIto hB (H_diff i) t ω -
          indepMultiIto hB (H_diff i) s ω| ^ 6) P ∧
        ∫ ω, |indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ 6 ∂P ≤
          bdgConst 6 * Mσ ^ 6 * (gridStep T n) ^ 3 := by
      have hQ_le (ω : Ω) : (∫ u in Set.Ioc s t, ∑ j : Fin r,
          (H_diff i j u ω) ^ 2 ∂nnvolume) ^ (6 / 2 : ℝ) ≤ Mσ ^ 6 * (gridStep T n) ^ 3 := by
        have hsum_le (u : ℝ≥0) : ∑ j : Fin r, (H_diff i j u ω) ^ 2 ≤ Mσ ^ 2 := by
          refine (Finset.single_le_sum (f := fun i' : Fin d ↦ ∑ j : Fin r,
              (clipTime T σ u (Xε u ω) i' j) ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans ?_
          rw [← frobNorm_sq]; exact pow_le_pow_left₀ (frobNorm_nonneg _) (hfrob_clip u _) 2
        have hint_sq : IntegrableOn (fun u ↦ ∑ j : Fin r, (H_diff i j u ω) ^ 2)
            (Set.Ioc s t) nnvolume :=
          IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
            (Finset.measurable_sum Finset.univ fun j _ ↦
              (((hH_bi i j).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
                (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
            (Mσ ^ 2) (.of_forall fun u ↦ by
              rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hsum_le u)
        have hI_le := (setIntegral_mono_on hint_sq
          (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          measurableSet_Ioc fun u _ ↦ hsum_le u).trans_eq (by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
              ENNReal.coe_toReal, NNReal.coe_sub hst, mul_comm])
        rw [show (6 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Ioc
          fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (hI_le.trans (mul_le_mul_of_nonneg_left hts_dt (sq_nonneg Mσ))) 3).trans_eq (by ring)
      have hQ_int : Integrable (fun ω ↦
          (∫ u in Set.Ioc s t, ∑ j : Fin r, (H_diff i j u ω) ^ 2 ∂nnvolume) ^ (6 / 2 : ℝ)) P :=
        (integrable_const _).mono'
          ((((Finset.measurable_sum Finset.univ fun j _ ↦
            (((hH_bi i j).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable).pow_const
              2).stronglyMeasurable.integral_prod_left (μ := nnvolume.restrict (Set.Ioc s t))
            ).measurable.pow_const (6 / 2)).aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioc
              fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)]; exact hQ_le ω)
      have hbdg_int := hB.integrable_abs_rpow_indepMultiIto_sub hc (hH_bi i) hst
        (by norm_num : (0 : ℝ) < 6) hQ_int
      have hbdg_le := (hB.integral_abs_rpow_indepMultiIto_sub_le_bdg hc (hH_bi i) hst
        (by norm_num : (0 : ℝ) < 6) hQ_int).trans
        (mul_le_mul_of_nonneg_left ((integral_mono_ae hQ_int (integrable_const _)
          (.of_forall hQ_le)).trans_eq (by rw [integral_const, probReal_univ, smul_eq_mul,
            one_mul])) (bdgConst_nonneg 6))
      rw [show (fun ω ↦ |indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ 6) =
        fun ω ↦ |indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ (6 : ℝ) from
          funext fun _ ↦ (Real.rpow_ofNat _ 6).symm]
      exact ⟨hbdg_int, hbdg_le.trans_eq (by ring)⟩
    let Dom (ω : Ω) : ℝ := (d : ℝ) ^ 6 * ∑ i : Fin d, 3 ^ 6 *
      (|indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ 6 +
        (gridStep T n) ^ 6 * Cb ^ 6 * 2 ^ 6 * (1 + Sε ω ^ 6) +
        (gridStep T n) ^ 6 * εn⁻¹ ^ 6 * K₁ ^ 6)
    have hterm_int (i : Fin d) : Integrable (fun ω ↦ 3 ^ 6 *
        (|indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ 6 +
          (gridStep T n) ^ 6 * Cb ^ 6 * 2 ^ 6 * (1 + Sε ω ^ 6) +
          (gridStep T n) ^ 6 * εn⁻¹ ^ 6 * K₁ ^ 6)) P :=
      (((hM_bd i).1.add (((integrable_const 1).add hSε6_int).const_mul _)).add
        (integrable_const _)).const_mul _
    have hDom_int : Integrable Dom P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).const_mul _
    have hpw : ∀ᵐ ω ∂P, ‖Xε t ω - Xε s ω‖ ^ 6 ≤ Dom ω := by
      filter_upwards [hXε_sde.ae_continuous, ae_all_iff.mpr fun i : Fin d ↦ hXε_sde.ae_eq_coord i,
        ae_all_iff.mpr fun i : Fin d ↦ hXε_sde.ae_integrableOn_drift i,
        ae_all_iff.mpr fun i : Fin d ↦
          hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc (hH_bi i)]
        with ω hcX hcoord hdr hMeq
      have h1 : ‖Xε t ω - Xε s ω‖ ^ 6 ≤
          (d : ℝ) ^ 6 * ∑ i : Fin d, |(Xε t ω - Xε s ω).ofLp i| ^ 6 :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_euclidean_le_sum_abs _) 6).trans
          (by simpa only [Finset.card_univ, Fintype.card_fin] using
            (pow6_sum_le_card_pow6_sum (Finset.univ : Finset (Fin d))
              (f := fun i : Fin d ↦ |(Xε t ω - Xε s ω).ofLp i|) fun _ _ ↦ abs_nonneg _))
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity))
      have hI_st : IntegrableOn (fun u ↦ (b u (Xε u ω) + fKEps Rpos k εn u (Xε u ω)).ofLp i)
          (Set.Ioc s t) nnvolume :=
        (by rw [IntegrableOn, ← nnvolume_restrict_Iic_eq_Ioc]
            exact (hdr i).mono_set (Set.Iic_subset_Iic.mpr ht) :
          IntegrableOn _ (Set.Ioc 0 t) nnvolume).mono_set (Set.Ioc_subset_Ioc_left zero_le)
      have hsub : (Xε t ω - Xε s ω).ofLp i =
          (indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω) +
            ∫ u in Set.Ioc s t,
              (b u (Xε u ω) + fKEps Rpos k εn u (Xε u ω)).ofLp i ∂nnvolume := by
        have hI_s : IntegrableOn (fun u ↦ (b u (Xε u ω) + fKEps Rpos k εn u (Xε u ω)).ofLp i)
            (Set.Ioc 0 s) nnvolume := by
          rw [IntegrableOn, ← nnvolume_restrict_Iic_eq_Ioc]
          exact (hdr i).mono_set (Set.Iic_subset_Iic.mpr (hst.trans ht))
        have hdiff_dr :
            (∫ u in Set.Iic t, (b u (Xε u ω) + fKEps Rpos k εn u (Xε u ω)).ofLp i ∂nnvolume) -
            (∫ u in Set.Iic s, (b u (Xε u ω) + fKEps Rpos k εn u (Xε u ω)).ofLp i ∂nnvolume) =
            ∫ u in Set.Ioc s t,
              (b u (Xε u ω) + fKEps Rpos k εn u (Xε u ω)).ofLp i ∂nnvolume := by
          rw [nnvolume_restrict_Iic_eq_Ioc t, nnvolume_restrict_Iic_eq_Ioc s,
            ← Set.Ioc_union_Ioc_eq_Ioc zero_le hst,
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hI_s hI_st]
          ring
        have hst_i := hcoord i s (hst.trans ht); have htt_i := hcoord i t ht
        have hM1 := hMeq i t; have hM2 := hMeq i s
        change (Xε t ω).ofLp i - (Xε s ω).ofLp i = _; linarith
      have hpt_dr : ∀ u ∈ Set.Ioc s t,
          |(b u (Xε u ω) + fKEps Rpos k εn u (Xε u ω)).ofLp i| ≤
            Cb * (1 + Sε ω) + εn⁻¹ * K₁ := fun u hu ↦ by
        have huT : u ≤ T := hu.2.trans ht
        have h1' := (PiLp.norm_apply_le (b u (Xε u ω) + fKEps Rpos k εn u (Xε u ω)) i).trans
          (norm_add_le _ _)
        have hXu_le : ‖Xε u ω‖ ≤ Sε ω :=
          le_csSup (isCompact_Icc.image hcX.norm).bddAbove ⟨u, ⟨zero_le, huT⟩, rfl⟩
        have hb_le := (hCb u huT (Xε u ω)).trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hXu_le) hCb_nn)
        rw [Real.norm_eq_abs] at h1'; linarith [norm_fKEps_le hA hεn_pos huT (Xε u ω)]
      have hint_abs : ∫ u in Set.Ioc s t,
          |(b u (Xε u ω) + fKEps Rpos k εn u (Xε u ω)).ofLp i| ∂nnvolume ≤
            gridStep T n * Cb * (1 + Sε ω) + gridStep T n * εn⁻¹ * K₁ := by
        have hnn_rhs : 0 ≤ Cb * (1 + Sε ω) + εn⁻¹ * K₁ :=
          add_nonneg (mul_nonneg hCb_nn (by linarith [hSε_nn ω]))
            (mul_nonneg (inv_nonneg.mpr hεn_pos.le) hK₁_nn)
        have h1' := (setIntegral_mono_on hI_st.norm
          (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          measurableSet_Ioc hpt_dr).trans_eq (by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
              ENNReal.coe_toReal, NNReal.coe_sub hst])
        exact h1'.trans ((mul_le_mul_of_nonneg_right hts_dt hnn_rhs).trans_eq (by ring))
      have habs_le : |(Xε t ω - Xε s ω).ofLp i| ≤
          |indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| +
            gridStep T n * Cb * (1 + Sε ω) + gridStep T n * εn⁻¹ * K₁ := by
        rw [hsub]
        have h1' := abs_add_le
          (indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω)
          (∫ u in Set.Ioc s t, (b u (Xε u ω) + fKEps Rpos k εn u (Xε u ω)).ofLp i ∂nnvolume)
        have h2' := abs_integral_le_integral_abs
          (f := fun u ↦ (b u (Xε u ω) + fKEps Rpos k εn u (Xε u ω)).ofLp i)
          (μ := nnvolume.restrict (Set.Ioc s t))
        linarith [hint_abs]
      have h1S6 : (1 + Sε ω) ^ 6 ≤ 2 ^ 6 * (1 + Sε ω ^ 6) := by
        have hm6 : max 1 (Sε ω) ^ 6 ≤ 1 + Sε ω ^ 6 := by
          rcases le_total 1 (Sε ω) with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (hSε_nn ω) 6]
        exact ((pow_le_pow_left₀ (by linarith [hSε_nn ω])
          (by linarith [le_max_left 1 (Sε ω), le_max_right 1 (Sε ω)]) 6).trans_eq
            (mul_pow 2 _ 6)).trans (mul_le_mul_of_nonneg_left hm6 (by positivity))
      have hcb_pow : (gridStep T n * Cb * (1 + Sε ω)) ^ 6 ≤
          (gridStep T n) ^ 6 * Cb ^ 6 * 2 ^ 6 * (1 + Sε ω ^ 6) :=
        calc (gridStep T n * Cb * (1 + Sε ω)) ^ 6
            = (gridStep T n * Cb) ^ 6 * (1 + Sε ω) ^ 6 := mul_pow _ _ 6
          _ ≤ (gridStep T n * Cb) ^ 6 * (2 ^ 6 * (1 + Sε ω ^ 6)) :=
              mul_le_mul_of_nonneg_left h1S6 (pow_nonneg (mul_nonneg hΔt_pos.le hCb_nn) 6)
          _ = (gridStep T n) ^ 6 * Cb ^ 6 * 2 ^ 6 * (1 + Sε ω ^ 6) := by ring
      have hpow6 := pow6_add3_le
        (abs_nonneg (indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω))
        (mul_nonneg (mul_nonneg hΔt_pos.le hCb_nn) (show 0 ≤ 1 + Sε ω by linarith [hSε_nn ω]))
        (mul_nonneg (mul_nonneg hΔt_pos.le (inv_nonneg.mpr hεn_pos.le)) hK₁_nn)
      have hf_pow : (gridStep T n * εn⁻¹ * K₁) ^ 6 =
          (gridStep T n) ^ 6 * εn⁻¹ ^ 6 * K₁ ^ 6 := by ring
      exact (pow_le_pow_left₀ (abs_nonneg _) habs_le 6).trans
        (hpow6.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    have hX_int : Integrable (fun ω ↦ ‖Xε t ω - Xε s ω‖ ^ 6) P := hDom_int.mono'
      ((((((hXε_sde.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).measurable.sub
        ((hXε_sde.isStronglyPredictable.stronglyAdapted s).mono (ℱ.le s)).measurable).norm
        ).pow_const 6).aestronglyMeasurable)
      (hpw.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hω)
    refine ⟨hX_int, (integral_mono_ae hX_int hDom_int hpw).trans ?_⟩
    dsimp only [Dom]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    have hdt6_le : (gridStep T n) ^ 6 ≤ (T : ℝ) ^ 3 * (gridStep T n) ^ 3 :=
      (show (gridStep T n) ^ 6 = (gridStep T n) ^ 3 * (gridStep T n) ^ 3 by ring).trans_le
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΔt_pos.le hΔt_leT 3) (by positivity))
    have hterm_bd (i : Fin d) : ∫ ω, 3 ^ 6 *
        (|indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ 6 +
          (gridStep T n) ^ 6 * Cb ^ 6 * 2 ^ 6 * (1 + Sε ω ^ 6) +
          (gridStep T n) ^ 6 * εn⁻¹ ^ 6 * K₁ ^ 6) ∂P ≤
        3 ^ 6 * C_term * (gridStep T n) ^ 3 := by
      rw [integral_const_mul]
      have h1S_int : Integrable (fun ω ↦
          (gridStep T n) ^ 6 * Cb ^ 6 * 2 ^ 6 * (1 + Sε ω ^ 6)) P :=
        ((integrable_const (1 : ℝ)).add hSε6_int).const_mul _
      have h1S_val : ∫ ω, (1 + Sε ω ^ 6) ∂P = 1 + ∫ ω, Sε ω ^ 6 ∂P := by
        simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
          integral_add (integrable_const (1 : ℝ)) hSε6_int
      have hadd1 : ∫ ω, (|indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ 6 +
            (gridStep T n) ^ 6 * Cb ^ 6 * 2 ^ 6 * (1 + Sε ω ^ 6) +
            (gridStep T n) ^ 6 * εn⁻¹ ^ 6 * K₁ ^ 6) ∂P =
          ∫ ω, (|indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ 6 +
            (gridStep T n) ^ 6 * Cb ^ 6 * 2 ^ 6 * (1 + Sε ω ^ 6)) ∂P +
            ∫ _, (gridStep T n) ^ 6 * εn⁻¹ ^ 6 * K₁ ^ 6 ∂P := by
        simpa only [Pi.add_apply] using integral_add ((hM_bd i).1.add h1S_int)
          (integrable_const ((gridStep T n) ^ 6 * εn⁻¹ ^ 6 * K₁ ^ 6))
      have hadd2 : ∫ ω, (|indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ 6 +
            (gridStep T n) ^ 6 * Cb ^ 6 * 2 ^ 6 * (1 + Sε ω ^ 6)) ∂P =
          ∫ ω, |indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ 6 ∂P +
            (gridStep T n) ^ 6 * Cb ^ 6 * 2 ^ 6 * (1 + ∫ ω, Sε ω ^ 6 ∂P) := by
        simpa only [integral_const_mul, h1S_val] using integral_add (hM_bd i).1 h1S_int
      rw [hadd1, hadd2, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hb2 : (gridStep T n) ^ 6 * Cb ^ 6 * 2 ^ 6 * (1 + ∫ ω, Sε ω ^ 6 ∂P) ≤
          (T : ℝ) ^ 3 * Cb ^ 6 * 2 ^ 6 * (1 + C_mom6) * (gridStep T n) ^ 3 := by
        have h2 := mul_le_mul_of_nonneg_left (show 1 + ∫ ω, Sε ω ^ 6 ∂P ≤ 1 + C_mom6 by linarith)
          (show 0 ≤ (gridStep T n) ^ 6 * Cb ^ 6 * 2 ^ 6 by positivity)
        have h3 := mul_le_mul_of_nonneg_right hdt6_le
          (show 0 ≤ Cb ^ 6 * 2 ^ 6 * (1 + C_mom6) by positivity)
        linarith
      rw [show (gridStep T n) ^ 6 * εn⁻¹ ^ 6 * K₁ ^ 6 =
        (K₁ ^ 6 / (c ^ 6 * LK Rpos T k ^ 3)) * (gridStep T n) ^ 3 by rw [hdt6_div]; ring]
      have hsum_bd : ∫ ω, |indepMultiIto hB (H_diff i) t ω -
          indepMultiIto hB (H_diff i) s ω| ^ 6 ∂P +
            (gridStep T n) ^ 6 * Cb ^ 6 * 2 ^ 6 * (1 + ∫ ω, Sε ω ^ 6 ∂P) +
            (K₁ ^ 6 / (c ^ 6 * LK Rpos T k ^ 3)) * (gridStep T n) ^ 3 ≤
          C_term * (gridStep T n) ^ 3 := by
        have hb1 := (hM_bd i).2; dsimp only [C_term]; linarith
      exact (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_eq (by ring)
    have hs1 : ∑ i : Fin d, ∫ ω, 3 ^ 6 *
        (|indepMultiIto hB (H_diff i) t ω - indepMultiIto hB (H_diff i) s ω| ^ 6 +
          (gridStep T n) ^ 6 * Cb ^ 6 * 2 ^ 6 * (1 + Sε ω ^ 6) +
          (gridStep T n) ^ 6 * εn⁻¹ ^ 6 * K₁ ^ 6) ∂P ≤
        (d : ℝ) * (3 ^ 6 * C_term * (gridStep T n) ^ 3) :=
      (Finset.sum_le_sum fun i _ ↦ hterm_bd i).trans_eq (by simp [nsmul_eq_mul])
    have hC₅_ge : (d : ℝ) ^ 6 * (d : ℝ) * 3 ^ 6 * C_term ≤ C₅ := by dsimp only [C₅]; linarith
    exact (mul_le_mul_of_nonneg_left hs1 (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hC₅_ge (pow_nonneg hΔt_pos.le 3)).trans_eq' (by ring))
  intro s t hs ht hst_dt
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at hst_dt
    exact hle_case hst ht hst_dt
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))] at hst_dt
    have heq : (fun ω ↦ ‖Xε t ω - Xε s ω‖ ^ 6) = fun ω ↦ ‖Xε s ω - Xε t ω‖ ^ 6 :=
      funext fun ω ↦ by rw [norm_sub_rev]
    rw [heq]; exact hle_case hts hs hst_dt

private lemma truncatedRadialDunkl_fKEps_sub_sq_integral_le
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {R Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0} (hT : 0 < T)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : IsEuclideanRootSystem R) (hpos : IsPositiveSystem R Rpos) (hne : Rpos.Nonempty)
    (hA : Assump1 Rpos T b σ k) (hH : HolderHalf Rpos T b σ k)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    (hp8 : (8 : ℝ≥0∞) < pStar Rpos T σ k)
    {c : ℝ} (hc1 : 1 < c) :
    ∃ C_slice > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)},
      let εn := c * Real.sqrt (LK Rpos T k * gridStep T n)
      IsTruncatedRadialDunklSolution hB Rpos T b σ k εn ξ Xε →
        ∀ {ℓ : ℕ}, ℓ < n →
          ∀ {s u : ℝ≥0},
            s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)) →
            u ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)) →
              Integrable
                (fun ω ↦ ‖fKEps Rpos k εn s (Xε s ω) - fKEps Rpos k εn u (Xε u ω)‖ ^ 2) P ∧
              ∫ ω, ‖fKEps Rpos k εn s (Xε s ω) - fKEps Rpos k εn u (Xε u ω)‖ ^ 2 ∂P ≤
                C_slice * gridStep T n := by
  classical
  have := hB.isProbabilityMeasure
  have hc0 : 0 < c := by linarith
  have hLK_pos : 0 < LK Rpos T k := LK_pos_of_mem_chamber hne hA hξ
  rcases hH.k_holder with ⟨Ck, _, hCk⟩
  obtain ⟨C_neg2, hCneg2_nn, hneg2⟩ := theorem_Thm_negative_pointwise hB hc hR hpos hne hA hξ hX
    (by norm_num : (0 : ℝ) < 2) (lt_of_le_of_lt (by norm_num) hp8)
  obtain ⟨C_neg6, hCneg6_nn, hneg6⟩ := theorem_Thm_negative_pointwise hB hc hR hpos hne hA hξ hX
    (by norm_num : (0 : ℝ) < 6) (lt_of_le_of_lt (by norm_num) hp8)
  obtain ⟨C_kol6, hCkol6_pos, hkol6⟩ := lemma_Lem_Kol_0 hB hc hR hpos hne hA hξ hX
    (by norm_num : (1 : ℝ) ≤ 6) (lt_of_le_of_lt (by norm_num) hp8)
  obtain ⟨C_th, hCth_pos, hth⟩ := lemma_Lem_theta_0 hB hc hR hpos hne hA hξ hX
    (lt_of_le_of_lt (by norm_num) hp8) (by norm_num : (0 : ℝ) < 6)
    (by simpa [show (6 : ℝ) + 2 = 8 by norm_num] using hp8)
  obtain ⟨C₅, hC₅_pos, hincr6⟩ :=
    truncatedRadialDunkl_incr_rpow_six_le hB hc hT hne hA hξ hc1
  obtain ⟨hX_ch, hX_sde⟩ := (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX
  obtain ⟨Xc, hXc_sa, hXc_cont, hXc_ind⟩ :=
    exists_everywhere_continuous_aug hX_sde.isStronglyPredictable hX_sde.ae_continuous
  let mMin (t : ℝ≥0) (ω : Ω) : ℝ := Rpos.inf' hne fun α ↦ ⟪α, Xc t ω⟫_ℝ
  have hmMin_cont (ω : Ω) : Continuous (fun t ↦ mMin t ω) :=
    (minRoot_continuous Rpos hne).comp (hXc_cont ω)
  have hmMin_ad : Adapted (ℱ.ambientNullAugmentation P) mMin := fun t ↦
    (minRoot_measurable Rpos hne).comp (hXc_sa t).measurable
  let B_time : ℝ := C_neg2 + C_th * (c ^ 2 * LK Rpos T k * (T : ℝ)) ^ 2
  let B_space : ℝ := (1 / 3) * (C_kol6 + 2 * C_neg6 + C₅ + 2 * C_th)
  let C_slice : ℝ := 1 +
    2 * (Rpos.card : ℝ) * Ck ^ 2 * (∑ α ∈ Rpos, ‖α‖ ^ 2) * B_time +
    2 * (Rpos.card : ℝ) * (∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 4) * B_space
  have hBtime_nn : 0 ≤ B_time := by positivity
  have hBspace_nn : 0 ≤ B_space := by positivity
  have hC_slice_pos : 0 < C_slice := by
    have hsum1 : 0 ≤ ∑ α ∈ Rpos, ‖α‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum2 : 0 ≤ ∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 4 :=
      Finset.sum_nonneg fun α _ ↦ by have := kSup_nonneg T k α; positivity
    positivity
  refine ⟨C_slice, hC_slice_pos, fun {n} hn {Xε} hXε {ℓ} hℓ {s u} hs hu ↦ ?_⟩
  set εn : ℝ := c * Real.sqrt (LK Rpos T k * gridStep T n)
  set Δt : ℝ := gridStep T n; set tℓ : ℝ≥0 := gridTime T n ℓ; set tℓ1 : ℝ≥0 := gridTime T n (ℓ + 1)
  have hΔt_pos : 0 < Δt := gridStep_pos hT hn; have hΔt_leT : Δt ≤ (T : ℝ) := gridStep_le hn
  have hεn_pos : 0 < εn := mul_pos hc0 (Real.sqrt_pos.mpr (mul_pos hLK_pos hΔt_pos))
  have htℓ1_T : tℓ1 ≤ T := gridTime_le_T hℓ
  have hsT : s ≤ T := hs.2.trans htℓ1_T; have huT : u ≤ T := hu.2.trans htℓ1_T
  have hsu_dt : |(u : ℝ) - (s : ℝ)| ≤ Δt := by
    have hlen : (tℓ1 : ℝ) - (tℓ : ℝ) = Δt := gridTime_succ_sub T n ℓ
    exact abs_le.mpr ⟨by linarith [NNReal.coe_le_coe.mpr hs.2, NNReal.coe_le_coe.mpr hu.1],
      by linarith [NNReal.coe_le_coe.mpr hs.1, NNReal.coe_le_coe.mpr hu.2]⟩
  have hXε_sde := (isTruncatedRadialDunklSolution_iff hB Rpos T b σ k εn ξ Xε).mp hXε
  have hXε_m (v : ℝ≥0) : Measurable (Xε v) :=
    ((hXε_sde.isStronglyPredictable.stronglyAdapted v).mono (ℱ.le v)).measurable
  have hg_m (v : ℝ≥0) (α : EuclideanSpace ℝ (Fin d)) :
      Measurable (fun ω ↦ gEps εn ⟪α, Xε v ω⟫_ℝ) := by
    simp only [gEps_def]
    exact ((measurable_const.max
      (continuous_const.inner continuous_id : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪α, x⟫_ℝ
        ).measurable).inv).comp (hXε_m v)
  let E_bad : Set Ω := {ω | hittingAfter mMin (Set.Iic εn) 0 ω ≤ (tℓ1 : WithTop ℝ≥0)}
  let E_good : Set Ω := E_badᶜ
  have hE_bad_meas : MeasurableSet E_bad := (ℱ.ambientNullAugmentation P).le tℓ1 _
    (hmMin_ad.isStoppingTime_hittingAfter_of_isClosed hmMin_cont isClosed_Iic 0 tℓ1)
  have hE_good_meas : MeasurableSet E_good := hE_bad_meas.compl
  have hE_ae_iff : ∀ᵐ ω ∂P,
      (ω ∈ E_bad ↔ ∃ α ∈ Rpos, ∃ v ≤ tℓ1, ⟪α, X v ω⟫_ℝ ≤ εn) ∧
      (ω ∈ E_good ↔ ∀ α ∈ Rpos, ∀ v ≤ tℓ1, εn < ⟪α, X v ω⟫_ℝ) := by
    filter_upwards [hXc_ind] with ω hXc
    have hbad : ω ∈ E_bad ↔ ∃ α ∈ Rpos, ∃ v ≤ tℓ1, ⟪α, X v ω⟫_ℝ ≤ εn := by
      simp only [E_bad, Set.mem_ofPred_eq, isClosed_Iic.hittingAfter_le_iff (hmMin_cont ω)]
      exact ⟨fun ⟨v, hv, hmv⟩ ↦ let ⟨α, hα, hle⟩ := (Finset.inf'_le_iff hne).mp hmv
          ⟨α, hα, v, hv.2, hXc v ▸ hle⟩,
        fun ⟨α, hα, v, hv, hle⟩ ↦ ⟨v, ⟨zero_le, hv⟩,
          (Finset.inf'_le_iff hne).mpr ⟨α, hα, by rwa [hXc v]⟩⟩⟩
    exact ⟨hbad, by simp only [E_good, Set.mem_compl_iff, hbad]; push Not; rfl⟩
  have hP_bad_le : P E_bad ≤ ENNReal.ofReal (C_th * εn ^ 6) := by
    have heq : P E_bad = P {ω | ∃ α ∈ Rpos, ∃ v ≤ gridTime T n (ℓ + 1), ⟪α, X v ω⟫_ℝ ≤ εn} :=
      measure_congr (hE_ae_iff.mono fun _ hω ↦ hω.1)
    have hth6 := hth hεn_pos hn (ℓ + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos ℓ, hℓ⟩)
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hth6; rwa [heq]
  have hPreal_bad_le : P.real E_bad ≤ C_th * εn ^ 6 := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_bad_le).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hCth_pos.le (pow_nonneg hεn_pos.le 6)))
  have hcoinc_tℓ1 :=
    truncatedRadialDunkl_eq_radialDunkl_of_chamber_gt hB hc hA hX hεn_pos hXε htℓ1_T
  have hεn_sq : εn ^ 2 = c ^ 2 * (LK Rpos T k * Δt) := by
    dsimp only [εn]; rw [mul_pow, Real.sq_sqrt (mul_pos hLK_pos hΔt_pos).le]
  have htime_term (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) :
      Integrable (fun ω ↦ gEps εn ⟪α, Xε s ω⟫_ℝ ^ 2) P ∧
        ∫ ω, gEps εn ⟪α, Xε s ω⟫_ℝ ^ 2 ∂P ≤ B_time := by
    have hint : Integrable (fun ω ↦ gEps εn ⟪α, Xε s ω⟫_ℝ ^ 2) P :=
      (integrable_const (εn⁻¹ ^ 2)).mono' (((hg_m s α).pow_const 2).aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (gEps_pos hεn_pos _).le (gEps_le_inv hεn_pos _) 2)
    refine ⟨hint, ?_⟩
    have hsplit : ∀ ω, gEps εn ⟪α, Xε s ω⟫_ℝ ^ 2 =
        E_good.indicator (fun ω ↦ gEps εn ⟪α, Xε s ω⟫_ℝ ^ 2) ω +
        E_bad.indicator (fun ω ↦ gEps εn ⟪α, Xε s ω⟫_ℝ ^ 2) ω := fun ω ↦ by
      by_cases hω : ω ∈ E_bad <;> simp [E_good, hω]
    have h1_int := hint.indicator hE_good_meas; have h2_int := hint.indicator hE_bad_meas
    have hgood_ae : E_good.indicator (fun ω ↦ gEps εn ⟪α, Xε s ω⟫_ℝ ^ 2) ≤ᵐ[P]
        fun ω ↦ ⟪α, X s ω⟫_ℝ ^ (-2 : ℝ) := by
      filter_upwards [hE_ae_iff, hcoinc_tℓ1, hX_ch] with ω ⟨_, hgood⟩ hco hch
      by_cases hω : ω ∈ E_good
      · have hgt := hgood.mp hω; have hαs := hgt α hα s hs.2
        rw [Set.indicator_of_mem hω, ← hco hgt s hs.2, gEps_eq_inv_of_le hαs.le,
          ← Real.rpow_neg_one, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (lt_trans hεn_pos hαs).le]; norm_num
      · rw [Set.indicator_of_notMem hω]
        exact Real.rpow_nonneg ((mem_openWeylChamber_iff.mp (hch s hsT)) α hα).le _
    have hgood_bd := (integral_mono_ae h1_int (hneg2 α hα s hsT).1 hgood_ae).trans
      (hneg2 α hα s hsT).2
    have hbad_le : ∀ ω, E_bad.indicator (fun ω ↦ gEps εn ⟪α, Xε s ω⟫_ℝ ^ 2) ω ≤
        E_bad.indicator (fun _ ↦ εn⁻¹ ^ 2) ω := fun ω ↦ by
      by_cases hω : ω ∈ E_bad
      · simp only [Set.indicator_of_mem hω]
        exact pow_le_pow_left₀ (gEps_pos hεn_pos _).le (gEps_le_inv hεn_pos _) 2
      · simp [hω]
    have hbad_bd : ∫ ω, E_bad.indicator (fun ω ↦ gEps εn ⟪α, Xε s ω⟫_ℝ ^ 2) ω ∂P ≤
        C_th * (c ^ 2 * LK Rpos T k * (T : ℝ)) ^ 2 := by
      have hm1 : ∫ ω, E_bad.indicator (fun ω ↦ gEps εn ⟪α, Xε s ω⟫_ℝ ^ 2) ω ∂P ≤
          εn⁻¹ ^ 2 * P.real E_bad :=
        (integral_mono h2_int ((integrable_const _).indicator hE_bad_meas) hbad_le).trans_eq (by
          rw [integral_indicator hE_bad_meas, setIntegral_const, smul_eq_mul, mul_comm])
      have hm2 : εn⁻¹ ^ 2 * P.real E_bad ≤ C_th * εn ^ 4 :=
        (mul_le_mul_of_nonneg_left hPreal_bad_le (by positivity)).trans_eq
          (by rw [inv_pow]; field_simp [hεn_pos.ne'])
      have hε2_le : εn ^ 2 ≤ c ^ 2 * LK Rpos T k * (T : ℝ) := by
        rw [hεn_sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔt_leT hLK_pos.le) (sq_nonneg c)
      have hε4_le : εn ^ 4 ≤ (c ^ 2 * LK Rpos T k * (T : ℝ)) ^ 2 :=
        (show εn ^ 4 = (εn ^ 2) ^ 2 by ring).trans_le (pow_le_pow_left₀ (sq_nonneg _) hε2_le 2)
      exact hm1.trans (hm2.trans (mul_le_mul_of_nonneg_left hε4_le hCth_pos.le))
    rw [integral_congr_ae (.of_forall hsplit), integral_add h1_int h2_int]
    dsimp only [B_time]; linarith
  have hspace_term (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) :
      Integrable (fun ω ↦ |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2) P ∧
        ∫ ω, |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2 ∂P ≤
          ‖α‖ ^ 2 * B_space * Δt := by
    have hint : Integrable (fun ω ↦ |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2) P :=
      (integrable_const ((2 * εn⁻¹) ^ 2)).mono'
        ((continuous_abs.measurable.comp ((hg_m s α).sub (hg_m u α))).pow_const 2
          ).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          refine pow_le_pow_left₀ (abs_nonneg _) (by
            rw [abs_le]; constructor <;>
              linarith [gEps_le_inv hεn_pos ⟪α, Xε s ω⟫_ℝ, gEps_le_inv hεn_pos ⟪α, Xε u ω⟫_ℝ,
                (gEps_pos hεn_pos ⟪α, Xε s ω⟫_ℝ).le, (gEps_pos hεn_pos ⟪α, Xε u ω⟫_ℝ).le]) 2)
    refine ⟨hint, ?_⟩
    have hsplit : ∀ ω, |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2 =
        E_good.indicator (fun ω ↦ |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2) ω +
        E_bad.indicator (fun ω ↦ |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2) ω :=
      fun ω ↦ by by_cases hω : ω ∈ E_bad <;> simp [E_good, hω]
    have h1_int := hint.indicator hE_good_meas; have h2_int := hint.indicator hE_bad_meas
    have hkol_6_su : Integrable (fun ω ↦ ‖X s ω - X u ω‖ ^ 6) P ∧
        ∫ ω, ‖X s ω - X u ω‖ ^ 6 ∂P ≤ C_kol6 * Δt ^ 3 := by
      obtain ⟨hi, hb⟩ := hkol6 u huT s hsT
      rw [show (fun ω ↦ ‖X s ω - X u ω‖ ^ 6) = fun ω ↦ ‖X s ω - X u ω‖ ^ (6 : ℝ) from
        funext fun _ ↦ (Real.rpow_natCast _ 6).symm]
      refine ⟨hi, hb.trans ?_⟩
      rw [show (6 : ℝ) / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hsu_dt 3) hCkol6_pos.le
    have hneg6_s := hneg6 α hα s hsT
    have hneg6_u := hneg6 α hα u huT
    let D_good (ω : Ω) : ℝ := ‖α‖ ^ 2 * ((1 / 3) * (‖X s ω - X u ω‖ ^ 6 / Δt ^ 2 +
      Δt * ⟪α, X s ω⟫_ℝ ^ (-6 : ℝ) + Δt * ⟪α, X u ω⟫_ℝ ^ (-6 : ℝ)))
    have hDgood_int : Integrable D_good P :=
      (((hkol_6_su.1.div_const (Δt ^ 2)).add (hneg6_s.1.const_mul Δt)).add
        (hneg6_u.1.const_mul Δt)).const_mul (1 / 3) |>.const_mul (‖α‖ ^ 2)
    have hgood_ae : E_good.indicator
        (fun ω ↦ |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2) ≤ᵐ[P] D_good := by
      filter_upwards [hE_ae_iff, hcoinc_tℓ1, hX_ch] with ω ⟨_, hgood⟩ hco hch
      have hpos_s : 0 < ⟪α, X s ω⟫_ℝ := (mem_openWeylChamber_iff.mp (hch s hsT)) α hα
      have hpos_u : 0 < ⟪α, X u ω⟫_ℝ := (mem_openWeylChamber_iff.mp (hch u huT)) α hα
      by_cases hω : ω ∈ E_good
      · have hgt := hgood.mp hω
        rw [Set.indicator_of_mem hω, ← hco hgt s hs.2, ← hco hgt u hu.2,
          gEps_eq_inv_of_le (hgt α hα s hs.2).le, gEps_eq_inv_of_le (hgt α hα u hu.2).le]
        have hdiff : (⟪α, X s ω⟫_ℝ)⁻¹ - (⟪α, X u ω⟫_ℝ)⁻¹ =
            ⟪α, X u ω - X s ω⟫_ℝ / (⟪α, X s ω⟫_ℝ * ⟪α, X u ω⟫_ℝ) := by
          rw [inner_sub_right]; field_simp [hpos_s.ne', hpos_u.ne']
        have hfrac : |(⟪α, X s ω⟫_ℝ)⁻¹ - (⟪α, X u ω⟫_ℝ)⁻¹| ≤
            ‖α‖ * ‖X s ω - X u ω‖ * ⟪α, X s ω⟫_ℝ ^ (-1 : ℝ) * ⟪α, X u ω⟫_ℝ ^ (-1 : ℝ) := by
          rw [hdiff, abs_div, abs_of_pos (mul_pos hpos_s hpos_u), Real.rpow_neg_one,
            Real.rpow_neg_one, div_eq_mul_inv, mul_inv]
          have hin : |⟪α, X u ω - X s ω⟫_ℝ| ≤ ‖α‖ * ‖X s ω - X u ω‖ := by
            rw [norm_sub_rev]; exact abs_real_inner_le_norm α (X u ω - X s ω)
          exact (mul_le_mul_of_nonneg_right hin (by positivity)).trans_eq (by ring)
        have hs2 : (⟪α, X s ω⟫_ℝ ^ (-1 : ℝ)) ^ 2 = ⟪α, X s ω⟫_ℝ ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos_s.le]; norm_num
        have hu2 : (⟪α, X u ω⟫_ℝ ^ (-1 : ℝ)) ^ 2 = ⟪α, X u ω⟫_ℝ ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos_u.le]; norm_num
        have hsq : |(⟪α, X s ω⟫_ℝ)⁻¹ - (⟪α, X u ω⟫_ℝ)⁻¹| ^ 2 ≤ ‖α‖ ^ 2 *
            (‖X s ω - X u ω‖ ^ 2 * ⟪α, X s ω⟫_ℝ ^ (-2 : ℝ) * ⟪α, X u ω⟫_ℝ ^ (-2 : ℝ)) :=
          (pow_le_pow_left₀ (abs_nonneg _) hfrac 2).trans_eq (by rw [← hs2, ← hu2]; ring)
        have ham := mul3_le_amgm_rescaled hΔt_pos (sq_nonneg ‖X s ω - X u ω‖)
          (Real.rpow_nonneg hpos_s.le (-2)) (Real.rpow_nonneg hpos_u.le (-2))
        have hp2 : (⟪α, X s ω⟫_ℝ ^ (-2 : ℝ)) ^ 3 = ⟪α, X s ω⟫_ℝ ^ (-6 : ℝ) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos_s.le]; norm_num
        have hp3 : (⟪α, X u ω⟫_ℝ ^ (-2 : ℝ)) ^ 3 = ⟪α, X u ω⟫_ℝ ^ (-6 : ℝ) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos_u.le]; norm_num
        rw [show (‖X s ω - X u ω‖ ^ 2) ^ 3 = ‖X s ω - X u ω‖ ^ 6 by ring, hp2, hp3] at ham
        exact hsq.trans (mul_le_mul_of_nonneg_left ham (sq_nonneg _))
      · rw [Set.indicator_of_notMem hω]
        have h1 := Real.rpow_nonneg hpos_s.le (-6 : ℝ)
        have h2 := Real.rpow_nonneg hpos_u.le (-6 : ℝ)
        dsimp only [D_good]; positivity
    have hgood_bd : ∫ ω, E_good.indicator
        (fun ω ↦ |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2) ω ∂P ≤
        ‖α‖ ^ 2 * ((1 / 3) * (C_kol6 + 2 * C_neg6)) * Δt := by
      have hsum12 : ∫ ω, (‖X s ω - X u ω‖ ^ 6 / Δt ^ 2 + Δt * ⟪α, X s ω⟫_ℝ ^ (-6 : ℝ)) ∂P =
          (∫ ω, ‖X s ω - X u ω‖ ^ 6 ∂P) / Δt ^ 2 + Δt * ∫ ω, ⟪α, X s ω⟫_ℝ ^ (-6 : ℝ) ∂P := by
        simpa only [integral_div, integral_const_mul] using
          integral_add (hkol_6_su.1.div_const (Δt ^ 2)) (hneg6_s.1.const_mul Δt)
      have hsum123 : ∫ ω, (‖X s ω - X u ω‖ ^ 6 / Δt ^ 2 + Δt * ⟪α, X s ω⟫_ℝ ^ (-6 : ℝ) +
            Δt * ⟪α, X u ω⟫_ℝ ^ (-6 : ℝ)) ∂P =
          (∫ ω, ‖X s ω - X u ω‖ ^ 6 ∂P) / Δt ^ 2 + Δt * ∫ ω, ⟪α, X s ω⟫_ℝ ^ (-6 : ℝ) ∂P +
            Δt * ∫ ω, ⟪α, X u ω⟫_ℝ ^ (-6 : ℝ) ∂P := by
        have hadd := integral_add ((hkol_6_su.1.div_const (Δt ^ 2)).add (hneg6_s.1.const_mul Δt))
          (hneg6_u.1.const_mul Δt)
        change ∫ ω, (‖X s ω - X u ω‖ ^ 6 / Δt ^ 2 + Δt * ⟪α, X s ω⟫_ℝ ^ (-6 : ℝ) +
            Δt * ⟪α, X u ω⟫_ℝ ^ (-6 : ℝ)) ∂P =
          ∫ ω, (‖X s ω - X u ω‖ ^ 6 / Δt ^ 2 + Δt * ⟪α, X s ω⟫_ℝ ^ (-6 : ℝ)) ∂P +
            ∫ ω, Δt * ⟪α, X u ω⟫_ℝ ^ (-6 : ℝ) ∂P at hadd
        rw [hadd, hsum12, integral_const_mul]
      have hdiv_le : (∫ ω, ‖X s ω - X u ω‖ ^ 6 ∂P) / Δt ^ 2 ≤ C_kol6 * Δt :=
        (div_le_div_of_nonneg_right hkol_6_su.2 (sq_nonneg Δt)).trans_eq
          (by field_simp [hΔt_pos.ne'])
      have hsum := (add_le_add (add_le_add hdiv_le (mul_le_mul_of_nonneg_left hneg6_s.2 hΔt_pos.le))
        (mul_le_mul_of_nonneg_left hneg6_u.2 hΔt_pos.le)).trans_eq
          (by ring : C_kol6 * Δt + Δt * C_neg6 + Δt * C_neg6 = (C_kol6 + 2 * C_neg6) * Δt)
      refine (integral_mono_ae h1_int hDgood_int hgood_ae).trans ?_
      dsimp only [D_good]
      rw [integral_const_mul, integral_const_mul, hsum123]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity))
        (sq_nonneg _)).trans_eq (by ring)
    obtain ⟨hincr6_int, hincr6_bd⟩ := hincr6 hn hXε hsT huT hsu_dt
    let D_bad (ω : Ω) : ℝ := ‖α‖ ^ 2 * ((1 / 3) * (‖Xε u ω - Xε s ω‖ ^ 6 / Δt ^ 2 +
      2 * Δt * (E_bad.indicator (fun _ ↦ εn⁻¹ ^ 6) ω)))
    have hDbad_int : Integrable D_bad P :=
      ((hincr6_int.div_const (Δt ^ 2)).add
        (((integrable_const (εn⁻¹ ^ 6)).indicator hE_bad_meas).const_mul (2 * Δt))
        ).const_mul (1 / 3) |>.const_mul (‖α‖ ^ 2)
    have hbad_le : ∀ ω, E_bad.indicator
        (fun ω ↦ |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2) ω ≤ D_bad ω := fun ω ↦ by
      by_cases hω : ω ∈ E_bad
      · rw [Set.indicator_of_mem hω]
        have hg_lip : |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ≤
            εn⁻¹ ^ 2 * (‖α‖ * ‖Xε u ω - Xε s ω‖) := by
          have h1 := abs_gEps_sub_le hεn_pos ⟪α, Xε s ω⟫_ℝ ⟪α, Xε u ω⟫_ℝ
          rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← inv_pow] at h1
          have hin : |⟪α, Xε s ω⟫_ℝ - ⟪α, Xε u ω⟫_ℝ| ≤ ‖α‖ * ‖Xε u ω - Xε s ω‖ := by
            rw [← inner_sub_right, norm_sub_rev]; exact abs_real_inner_le_norm α _
          exact h1.trans (mul_le_mul_of_nonneg_left hin (by positivity))
        have hsq : |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2 ≤
            ‖α‖ ^ 2 * (‖Xε u ω - Xε s ω‖ ^ 2 * (εn⁻¹ ^ 2) ^ 2) :=
          (pow_le_pow_left₀ (abs_nonneg _) hg_lip 2).trans_eq (by ring)
        have ham := mul_sq_le_amgm_rescaled hΔt_pos (sq_nonneg ‖Xε u ω - Xε s ω‖)
          (by positivity : 0 ≤ εn⁻¹ ^ 2)
        have h2 : (εn⁻¹ ^ 2) ^ 3 = E_bad.indicator (fun _ ↦ εn⁻¹ ^ 6) ω := by
          rw [Set.indicator_of_mem hω]; ring
        rw [show (‖Xε u ω - Xε s ω‖ ^ 2) ^ 3 = ‖Xε u ω - Xε s ω‖ ^ 6 by ring, h2] at ham
        exact hsq.trans (mul_le_mul_of_nonneg_left ham (sq_nonneg _))
      · rw [Set.indicator_of_notMem hω]
        have h0 : 0 ≤ E_bad.indicator (fun _ ↦ εn⁻¹ ^ 6) ω :=
          Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
        dsimp only [D_bad]; positivity
    have hbad_bd : ∫ ω, E_bad.indicator
        (fun ω ↦ |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2) ω ∂P ≤
        ‖α‖ ^ 2 * ((1 / 3) * (C₅ + 2 * C_th)) * Δt := by
      have hbad_val : ∫ ω, (‖Xε u ω - Xε s ω‖ ^ 6 / Δt ^ 2 +
            2 * Δt * (E_bad.indicator (fun _ ↦ εn⁻¹ ^ 6) ω)) ∂P =
          (∫ ω, ‖Xε u ω - Xε s ω‖ ^ 6 ∂P) / Δt ^ 2 + 2 * Δt * (εn⁻¹ ^ 6 * P.real E_bad) := by
        simpa only [integral_div, integral_const_mul, integral_indicator hE_bad_meas,
          setIntegral_const, smul_eq_mul, mul_comm (P.real E_bad)] using
          integral_add (hincr6_int.div_const (Δt ^ 2))
            (((integrable_const (εn⁻¹ ^ 6)).indicator hE_bad_meas).const_mul (2 * Δt))
      have hdiv_le : (∫ ω, ‖Xε u ω - Xε s ω‖ ^ 6 ∂P) / Δt ^ 2 ≤ C₅ * Δt :=
        (div_le_div_of_nonneg_right hincr6_bd (sq_nonneg Δt)).trans_eq
          (by change (C₅ * Δt ^ 3) / Δt ^ 2 = C₅ * Δt; field_simp [hΔt_pos.ne'])
      have hprob_bd : εn⁻¹ ^ 6 * P.real E_bad ≤ C_th :=
        (mul_le_mul_of_nonneg_left hPreal_bad_le (by positivity)).trans_eq
          (by rw [inv_pow]; field_simp [hεn_pos.ne'])
      have hsum := (add_le_add hdiv_le
          (mul_le_mul_of_nonneg_left hprob_bd (by positivity))).trans_eq
        (by ring : C₅ * Δt + 2 * Δt * C_th = (C₅ + 2 * C_th) * Δt)
      refine (integral_mono h2_int hDbad_int hbad_le).trans ?_
      dsimp only [D_bad]
      rw [integral_const_mul, integral_const_mul, hbad_val]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity))
        (sq_nonneg _)).trans_eq (by ring)
    rw [integral_congr_ae (.of_forall hsplit), integral_add h1_int h2_int]
    dsimp only [B_space] at *; linarith
  let D_slice (ω : Ω) : ℝ :=
    2 * (Rpos.card : ℝ) * Ck ^ 2 * Δt * ∑ α ∈ Rpos, ‖α‖ ^ 2 * gEps εn ⟪α, Xε s ω⟫_ℝ ^ 2 +
    2 * (Rpos.card : ℝ) *
      ∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 2 * |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2
  have hD1 : Integrable (fun ω ↦ 2 * (Rpos.card : ℝ) * Ck ^ 2 * Δt *
      ∑ α ∈ Rpos, ‖α‖ ^ 2 * gEps εn ⟪α, Xε s ω⟫_ℝ ^ 2) P :=
    (integrable_finsetSum Rpos fun α hα ↦ (htime_term α hα).1.const_mul (‖α‖ ^ 2)).const_mul _
  have hD2 : Integrable (fun ω ↦ 2 * (Rpos.card : ℝ) *
      ∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 2 *
        |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2) P :=
    (integrable_finsetSum Rpos fun α hα ↦
      (hspace_term α hα).1.const_mul (kSup T k α ^ 2 * ‖α‖ ^ 2)).const_mul _
  have hD_int : Integrable D_slice P := hD1.add hD2
  have hpw_slice (ω : Ω) :
      ‖fKEps Rpos k εn s (Xε s ω) - fKEps Rpos k εn u (Xε u ω)‖ ^ 2 ≤ D_slice ω :=
    (norm_fKEps_sub_sq_le hA hεn_pos hCk hsT huT (Xε s ω) (Xε u ω)).trans
      (add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsu_dt (by positivity))
        (Finset.sum_nonneg fun _ _ ↦ by positivity)) le_rfl)
  have hfg_m : Measurable (fun ω ↦ ‖fKEps Rpos k εn s (Xε s ω) - fKEps Rpos k εn u (Xε u ω)‖ ^ 2) :=
    ((((measurable_fKEps hA.k_meas εn).comp (measurable_const.prodMk (hXε_m s))).sub
      ((measurable_fKEps hA.k_meas εn).comp (measurable_const.prodMk (hXε_m u)))).norm
      ).pow_const 2
  have hfg_int : Integrable
      (fun ω ↦ ‖fKEps Rpos k εn s (Xε s ω) - fKEps Rpos k εn u (Xε u ω)‖ ^ 2) P :=
    hD_int.mono' hfg_m.aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw_slice ω)
  have hadd_D : ∫ ω, D_slice ω ∂P =
      2 * (Rpos.card : ℝ) * Ck ^ 2 * Δt *
        ∑ α ∈ Rpos, ∫ ω, ‖α‖ ^ 2 * gEps εn ⟪α, Xε s ω⟫_ℝ ^ 2 ∂P +
      2 * (Rpos.card : ℝ) *
        ∑ α ∈ Rpos, ∫ ω, kSup T k α ^ 2 * ‖α‖ ^ 2 *
          |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2 ∂P := by
    simpa only [D_slice, integral_const_mul,
      integral_finsetSum Rpos fun α hα ↦ (htime_term α hα).1.const_mul _,
      integral_finsetSum Rpos fun α hα ↦ (hspace_term α hα).1.const_mul _] using
      integral_add hD1 hD2
  have h1_sum : ∑ α ∈ Rpos, ∫ ω, ‖α‖ ^ 2 * gEps εn ⟪α, Xε s ω⟫_ℝ ^ 2 ∂P ≤
      (∑ α ∈ Rpos, ‖α‖ ^ 2) * B_time := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun α hα ↦ by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (htime_term α hα).2 (sq_nonneg _)
  have h2_sum : ∑ α ∈ Rpos, ∫ ω, kSup T k α ^ 2 * ‖α‖ ^ 2 *
        |gEps εn ⟪α, Xε s ω⟫_ℝ - gEps εn ⟪α, Xε u ω⟫_ℝ| ^ 2 ∂P ≤
      (∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 4) * B_space * Δt := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun α hα ↦ by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hspace_term α hα).2 (by positivity)).trans_eq (by ring)
  have hA1 := mul_le_mul_of_nonneg_left h1_sum
    (show 0 ≤ 2 * (Rpos.card : ℝ) * Ck ^ 2 * Δt by positivity)
  have hA2 := mul_le_mul_of_nonneg_left h2_sum (show 0 ≤ 2 * (Rpos.card : ℝ) by positivity)
  have hC_ge : 2 * (Rpos.card : ℝ) * Ck ^ 2 * (∑ α ∈ Rpos, ‖α‖ ^ 2) * B_time +
      2 * (Rpos.card : ℝ) * (∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 4) * B_space ≤ C_slice := by
    dsimp only [C_slice]; linarith
  have halg : ∫ ω, D_slice ω ∂P ≤ C_slice * Δt :=
    (hadd_D.le.trans (add_le_add hA1 hA2)).trans
      ((show 2 * (Rpos.card : ℝ) * Ck ^ 2 * Δt * ((∑ α ∈ Rpos, ‖α‖ ^ 2) * B_time) +
          2 * (Rpos.card : ℝ) * ((∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 4) * B_space * Δt) =
        (2 * (Rpos.card : ℝ) * Ck ^ 2 * (∑ α ∈ Rpos, ‖α‖ ^ 2) * B_time +
          2 * (Rpos.card : ℝ) * (∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 4) * B_space) * Δt
        by ring).trans_le (mul_le_mul_of_nonneg_right hC_ge hΔt_pos.le))
  exact ⟨hfg_int, (integral_mono hfg_int hD_int hpw_slice).trans halg⟩

end IncrementAndTruncationHelpers

/-! ### Section 5: Core Truncated-Scheme Truncation-Error and Increment Bounds (`main_2`) -/

/-- Combined local truncation error bound Eq. (43) and the $L^2$
increment bound (`main.tex` lines 2365–2596) for the
$\varepsilon_n$-truncated radial Dunkl SDE with $\varepsilon_n = c \sqrt{L_k \Delta t}$ ($c > 1$),
under $p_* > 8$ and `HolderHalf`. -/
theorem truncatedRadialDunkl_rg_and_incr_bounds
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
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
    {c : ℝ} (hc1 : 1 < c) {θ₀ : ℝ} (_hθ₀0 : 0 ≤ θ₀) (hθ₀1 : θ₀ < 1 / 2) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)},
      let εn := c * Real.sqrt (LK Rpos T k * gridStep T n)
      IsTruncatedRadialDunklSolution hB Rpos T b σ k εn ξ Xε →
        (∀ θ ∈ Set.Icc 0 θ₀, ∀ ℓ < n,
          Integrable (fun ω ↦ ‖rg T (fKEps Rpos k εn) Xε n θ ℓ ω‖ ^ 2) P ∧
            ∫ ω, ‖rg T (fKEps Rpos k εn) Xε n θ ℓ ω‖ ^ 2 ∂P ≤ C * (gridStep T n) ^ 3) ∧
        (∀ ℓ < n, ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
          ∫ ω, ‖Xε s ω - Xε (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ C * gridStep T n) := by
  classical
  have := hB.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hTpos
  · subst hT0
    refine ⟨1, one_pos, fun {n} _ {Xε} _ ↦ ?_⟩
    have hgt0 (m : ℕ) : gridTime 0 n m = 0 := by ext; simp [gridTime_coe, gridStep_def]
    have hεn0 : c * Real.sqrt (LK Rpos 0 k * gridStep 0 n) = 0 := by simp [gridStep_def]
    refine ⟨fun θ _ ℓ _ ↦ ?_, fun ℓ _ s hs ↦ ?_⟩
    · have hrg0 : ∀ ω, rg 0 (fKEps Rpos k 0) Xε n θ ℓ ω = 0 := fun ω ↦ by
        rw [rg_def, hgt0 ℓ, hgt0 (ℓ + 1), Set.Ioc_self, setIntegral_empty]
      rw [hεn0]
      refine ⟨(integrable_const (0 : ℝ)).congr (.of_forall fun ω ↦ by
        dsimp only; rw [hrg0 ω, norm_zero, zero_pow two_ne_zero]), ?_⟩
      simp only [hrg0, norm_zero, zero_pow two_ne_zero, integral_zero, gridStep_def,
        NNReal.coe_zero, zero_div, zero_pow (by norm_num : 3 ≠ 0), mul_zero, le_rfl]
    · rw [hgt0 ℓ, hgt0 (ℓ + 1), Set.Icc_self, Set.mem_singleton_iff] at hs
      simp [hs, hgt0 ℓ, gridStep_def]
  · have hc0 : 0 < c := by linarith
    have hLK_pos : 0 < LK Rpos T k := LK_pos_of_mem_chamber hne hA hξ
    obtain ⟨C_slice, hCslice_pos, hslice⟩ :=
      truncatedRadialDunkl_fKEps_sub_sq_integral_le hB hc hTpos hR hpos hne hA hH hξ hX hp8 hc1
    obtain ⟨C_kol2, hCkol2_pos, hkol2⟩ := lemma_Lem_Kol_0 hB hc hR hpos hne hA hξ hX
      (by norm_num : (1 : ℝ) ≤ 2) (lt_of_le_of_lt (by norm_num) hp8)
    obtain ⟨C_app, _, happ⟩ := lemma_Lem_app_X hB hc hR hpos hne hA hξ hX
      (lt_of_le_of_lt (by norm_num) hp8) (le_refl 2) (lt_of_le_of_lt (by norm_num) hp8)
    let C_incr : ℝ := 6 * C_app ^ 2 * c ^ 2 * LK Rpos T k + 3 * C_kol2
    let C : ℝ := 1 + 4 * C_slice + C_incr
    have hCincr_nn : 0 ≤ C_incr := by positivity
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun {n} hn {Xε} hXε ↦ ?_⟩
    set εn : ℝ := c * Real.sqrt (LK Rpos T k * gridStep T n)
    set Δt : ℝ := gridStep T n; set tℓ_fn : ℕ → ℝ≥0 := gridTime T n
    have hΔt_pos : 0 < Δt := gridStep_pos hTpos hn
    have hεn_pos : 0 < εn := mul_pos hc0 (Real.sqrt_pos.mpr (mul_pos hLK_pos hΔt_pos))
    have hXε_sde := (isTruncatedRadialDunklSolution_iff hB Rpos T b σ k εn ξ Xε).mp hXε
    refine ⟨fun θ hθ ℓ hℓ ↦ ?_, fun ℓ hℓ s hs ↦ ?_⟩
    · set tℓ : ℝ≥0 := tℓ_fn ℓ; set tℓ1 : ℝ≥0 := tℓ_fn (ℓ + 1)
      have htℓ_le : tℓ ≤ tℓ1 := gridTime_mono T n (Nat.le_succ ℓ)
      have htℓ1_T : tℓ1 ≤ T := gridTime_le_T hℓ; have htℓ_T : tℓ ≤ T := htℓ_le.trans htℓ1_T
      have hlen : (tℓ1 : ℝ) - (tℓ : ℝ) = Δt := gridTime_succ_sub T n ℓ
      have hθ0 : 0 ≤ θ := hθ.1; have hθ_le1 : θ ≤ 1 := by linarith [hθ.2]
      have hθ1 : 0 ≤ 1 - θ := by linarith [hθ.2]
      have hXε_m : Measurable (Function.uncurry Xε) := by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact hXε_sde.isStronglyPredictable.measurable.mono ℱ.predictable_le_prod le_rfl
      have hXε_slice_m (v : ℝ≥0) : Measurable (Xε v) :=
        ((hXε_sde.isStronglyPredictable.stronglyAdapted v).mono (ℱ.le v)).measurable
      have hg_all : Measurable (fun p : ℝ≥0 × Ω ↦ fKEps Rpos k εn p.1 (Xε p.1 p.2)) :=
        (measurable_fKEps hA.k_meas εn).comp (measurable_fst.prodMk hXε_m)
      have hg_sl (v : ℝ≥0) : Measurable (fun p : ℝ≥0 × Ω ↦ fKEps Rpos k εn v (Xε v p.2)) :=
        (measurable_fKEps hA.k_meas εn).comp
          (measurable_const.prodMk ((hXε_slice_m v).comp measurable_snd))
      let K₁ : ℝ := ∑ α ∈ Rpos, kSup T k α * ‖α‖
      let F_rg (p : ℝ≥0 × Ω) : EuclideanSpace ℝ (Fin d) :=
        fKEps Rpos k εn p.1 (Xε p.1 p.2) - θ • fKEps Rpos k εn tℓ (Xε tℓ p.2) -
          (1 - θ) • fKEps Rpos k εn tℓ1 (Xε tℓ1 p.2)
      let D_prod (p : ℝ≥0 × Ω) : ℝ :=
        2 * ‖fKEps Rpos k εn p.1 (Xε p.1 p.2) - fKEps Rpos k εn tℓ (Xε tℓ p.2)‖ ^ 2 +
        2 * ‖fKEps Rpos k εn p.1 (Xε p.1 p.2) - fKEps Rpos k εn tℓ1 (Xε tℓ1 p.2)‖ ^ 2
      have hF_rg_m : Measurable F_rg :=
        (hg_all.sub ((hg_sl tℓ).const_smul θ)).sub ((hg_sl tℓ1).const_smul (1 - θ))
      have hD_prod_m : Measurable D_prod :=
        (((hg_all.sub (hg_sl tℓ)).norm.pow_const 2).const_mul 2).add
          (((hg_all.sub (hg_sl tℓ1)).norm.pow_const 2).const_mul 2)
      have hrg_sm : StronglyMeasurable (fun ω ↦ ‖rg T (fKEps Rpos k εn) Xε n θ ℓ ω‖ ^ 2) := by
        rw [show rg T (fKEps Rpos k εn) Xε n θ ℓ =
          fun ω ↦ ∫ s in Set.Ioc tℓ tℓ1, F_rg (s, ω) ∂nnvolume from funext fun _ ↦ rg_def ..]
        exact (hF_rg_m.stronglyMeasurable.integral_prod_left').norm.pow 2
      have hF_eq : ∀ s ω, F_rg (s, ω) =
          θ • (fKEps Rpos k εn s (Xε s ω) - fKEps Rpos k εn tℓ (Xε tℓ ω)) +
            (1 - θ) • (fKEps Rpos k εn s (Xε s ω) - fKEps Rpos k εn tℓ1 (Xε tℓ1 ω)) :=
        fun s ω ↦ by dsimp only [F_rg]; rw [smul_sub, smul_sub, sub_smul, one_smul]; module
      have hF_bd : ∀ s ≤ T, ∀ ω, ‖F_rg (s, ω)‖ ≤ 2 * (εn⁻¹ * K₁) := fun s hsT ω ↦ by
        have hb1 := norm_fKEps_sub_le_two_inv hA hεn_pos hsT htℓ_T (Xε s ω) (Xε tℓ ω)
        have hb2 := norm_fKEps_sub_le_two_inv hA hεn_pos hsT htℓ1_T (Xε s ω) (Xε tℓ1 ω)
        rw [hF_eq]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ0, Real.norm_of_nonneg hθ1]; nlinarith
      have hD_prod_bd : ∀ s ∈ Set.Ioc tℓ tℓ1, ∀ ω,
          0 ≤ D_prod (s, ω) ∧ D_prod (s, ω) ≤ 4 * (2 * (εn⁻¹ * K₁)) ^ 2 := fun s hs ω ↦ by
        have hsT : s ≤ T := hs.2.trans htℓ1_T
        have hp1 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_fKEps_sub_le_two_inv hA hεn_pos hsT htℓ_T (Xε s ω) (Xε tℓ ω)) 2
        have hp2 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_fKEps_sub_le_two_inv hA hεn_pos hsT htℓ1_T (Xε s ω) (Xε tℓ1 ω)) 2
        dsimp only [D_prod]; exact ⟨by positivity, by linarith⟩
      have hfin_Ioc : nnvolume (Set.Ioc tℓ tℓ1) < ⊤ := by
        rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top
      have hrg_pw (ω : Ω) : ‖rg T (fKEps Rpos k εn) Xε n θ ℓ ω‖ ^ 2 ≤
          Δt * ∫ s in Set.Ioc tℓ tℓ1, D_prod (s, ω) ∂nnvolume := by
        have hF_m : Measurable (fun s ↦ F_rg (s, ω)) :=
          hF_rg_m.comp (measurable_id.prodMk measurable_const)
        have hF_on := IntegrableOn.of_bound hfin_Ioc hF_m.aestronglyMeasurable (2 * (εn⁻¹ * K₁))
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hF_bd s (hs.2.trans htℓ1_T) ω)
        have hF2_on := IntegrableOn.of_bound hfin_Ioc
          (hF_m.norm.pow_const 2).aestronglyMeasurable ((2 * (εn⁻¹ * K₁)) ^ 2)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hF_bd s (hs.2.trans htℓ1_T) ω) 2)
        have hG_m : Measurable (fun s ↦ D_prod (s, ω)) :=
          hD_prod_m.comp (measurable_id.prodMk measurable_const)
        have hG_on := IntegrableOn.of_bound hfin_Ioc hG_m.aestronglyMeasurable
          (4 * (2 * (εn⁻¹ * K₁)) ^ 2) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            obtain ⟨h0, _⟩ := hD_prod_bd s hs ω; rwa [Real.norm_of_nonneg h0])
        have hF_le_G : ∀ s ∈ Set.Ioc tℓ tℓ1, ‖F_rg (s, ω)‖ ^ 2 ≤ D_prod (s, ω) := fun s _ ↦ by
          have hnorm : ‖F_rg (s, ω)‖ ≤
              ‖fKEps Rpos k εn s (Xε s ω) - fKEps Rpos k εn tℓ (Xε tℓ ω)‖ +
                ‖fKEps Rpos k εn s (Xε s ω) - fKEps Rpos k εn tℓ1 (Xε tℓ1 ω)‖ := by
            rw [hF_eq]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_of_nonneg hθ0]
              exact mul_le_of_le_one_left (norm_nonneg _) hθ_le1
            · rw [norm_smul, Real.norm_of_nonneg hθ1]
              exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2; dsimp only [D_prod]
          nlinarith [sq_nonneg
            (‖fKEps Rpos k εn s (Xε s ω) - fKEps Rpos k εn tℓ (Xε tℓ ω)‖ -
              ‖fKEps Rpos k εn s (Xε s ω) - fKEps Rpos k εn tℓ1 (Xε tℓ1 ω)‖)]
        have hcs := norm_setIntegral_Ioc_sq_le htℓ_le hF_on hF2_on
        rw [hlen] at hcs; rw [rg_def]
        exact hcs.trans (mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hF2_on hG_on measurableSet_Ioc hF_le_G) hΔt_pos.le)
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc tℓ tℓ1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin_Ioc⟩
      have hD_prod_int : Integrable D_prod ((nnvolume.restrict (Set.Ioc tℓ tℓ1)).prod P) :=
        Integrable.of_bound hD_prod_m.aestronglyMeasurable (4 * (2 * (εn⁻¹ * K₁)) ^ 2)
          ((Measure.ae_prod_iff_ae_ae (measurableSet_le hD_prod_m.norm measurable_const)).mpr <|
            (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ .of_forall fun ω ↦ by
              obtain ⟨h0, _⟩ := hD_prod_bd s hs ω; rwa [Real.norm_of_nonneg h0])
      have hID_int := hD_prod_int.integral_prod_right
      have hrg_int : Integrable (fun ω ↦ ‖rg T (fKEps Rpos k εn) Xε n θ ℓ ω‖ ^ 2) P :=
        (hID_int.const_mul Δt).mono' hrg_sm.aestronglyMeasurable
          (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hrg_pw ω)
      refine ⟨hrg_int, ?_⟩
      have hmono1 := integral_mono hrg_int (hID_int.const_mul Δt) hrg_pw
      rw [integral_const_mul, (integral_integral_swap hD_prod_int).symm] at hmono1
      have hslice_bd : ∀ s ∈ Set.Ioc tℓ tℓ1, ∫ ω, D_prod (s, ω) ∂P ≤ 4 * C_slice * Δt := by
        intro s hs
        obtain ⟨hi1, hb1⟩ := hslice hn hXε hℓ ⟨hs.1.le, hs.2⟩ ⟨le_rfl, htℓ_le⟩
        obtain ⟨hi2, hb2⟩ := hslice hn hXε hℓ ⟨hs.1.le, hs.2⟩ ⟨htℓ_le, le_rfl⟩
        have hadd : ∫ ω, D_prod (s, ω) ∂P =
            2 * ∫ ω, ‖fKEps Rpos k εn s (Xε s ω) - fKEps Rpos k εn tℓ (Xε tℓ ω)‖ ^ 2 ∂P +
            2 * ∫ ω, ‖fKEps Rpos k εn s (Xε s ω) - fKEps Rpos k εn tℓ1 (Xε tℓ1 ω)‖ ^ 2 ∂P := by
          simpa only [D_prod,
            integral_const_mul] using integral_add (hi1.const_mul 2) (hi2.const_mul 2)
        linarith
      have hint_s : ∫ s in Set.Ioc tℓ tℓ1, (∫ ω, D_prod (s, ω) ∂P) ∂nnvolume ≤
          4 * C_slice * Δt ^ 2 := by
        refine (setIntegral_mono_on hD_prod_int.integral_prod_left
          (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          measurableSet_Ioc hslice_bd).trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
          NNReal.coe_sub htℓ_le, hlen]; ring
      have hC_ge : 4 * C_slice ≤ C := by dsimp only [C]; linarith [hCincr_nn]
      exact (hmono1.trans (mul_le_mul_of_nonneg_left hint_s hΔt_pos.le)).trans
        ((show Δt * (4 * C_slice * Δt ^ 2) = (4 * C_slice) * Δt ^ 3 by ring).trans_le
          (mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hΔt_pos.le 3)))
    · set tℓ : ℝ≥0 := tℓ_fn ℓ; set tℓ1 : ℝ≥0 := tℓ_fn (ℓ + 1)
      have htℓ1_T : tℓ1 ≤ T := gridTime_le_T hℓ; have hsT : s ≤ T := hs.2.trans htℓ1_T
      have htℓ_T : tℓ ≤ T := (gridTime_mono T n (Nat.le_succ ℓ)).trans htℓ1_T
      have hst_dt : |(s : ℝ) - (tℓ : ℝ)| ≤ Δt := by
        rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1))]
        linarith [NNReal.coe_le_coe.mpr hs.2, gridTime_succ_sub T n ℓ]
      obtain ⟨hS_int, hS_bd⟩ := happ hεn_pos hXε
      obtain ⟨hK_int, hK_bd⟩ := hkol2 tℓ htℓ_T s hsT
      let S_app (ω : Ω) : ℝ := sSup ((fun u ↦ ‖X u ω - Xε u ω‖) '' Set.Icc 0 T)
      have hS2_int : Integrable (fun ω ↦ S_app ω ^ 2) P := by
        simpa only [Real.rpow_two] using hS_int
      have hS2_bd : ∫ ω, S_app ω ^ 2 ∂P ≤ C_app ^ 2 * εn ^ 2 := by
        have hI_nn : 0 ≤ ∫ ω, S_app ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
        have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hI_nn _)
          (by simpa only [Real.rpow_two] using hS_bd :
            (∫ ω, S_app ω ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ C_app * εn) 2
        rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hI_nn,
          show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, mul_pow] at hsq
      have hεn_sq : εn ^ 2 = c ^ 2 * (LK Rpos T k * Δt) := by
        dsimp only [εn]; rw [mul_pow, Real.sq_sqrt (mul_pos hLK_pos hΔt_pos).le]
      have hK2_int : Integrable (fun ω ↦ ‖X s ω - X tℓ ω‖ ^ 2) P := by
        simpa only [Real.rpow_two] using hK_int
      have hK2_bd : ∫ ω, ‖X s ω - X tℓ ω‖ ^ 2 ∂P ≤ C_kol2 * Δt := by
        have hK_bd' : ∫ ω, ‖X s ω - X tℓ ω‖ ^ 2 ∂P ≤ C_kol2 * |(s : ℝ) - (tℓ : ℝ)| := by
          simpa only [Real.rpow_two, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] using hK_bd
        exact hK_bd'.trans (mul_le_mul_of_nonneg_left hst_dt hCkol2_pos.le)
      obtain ⟨_, hX_sde⟩ := (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX
      have hpw : ∀ᵐ ω ∂P, ‖Xε s ω - Xε tℓ ω‖ ^ 2 ≤
          6 * S_app ω ^ 2 + 3 * ‖X s ω - X tℓ ω‖ ^ 2 := by
        filter_upwards [hX_sde.ae_continuous, hXε_sde.ae_continuous] with ω hcX hcXε
        have hbdd : BddAbove ((fun u ↦ ‖X u ω - Xε u ω‖) '' Set.Icc 0 T) :=
          (isCompact_Icc.image (hcX.sub hcXε).norm).bddAbove
        have hs_le : ‖Xε s ω - X s ω‖ ≤ S_app ω := by
          rw [norm_sub_rev]; exact le_csSup hbdd ⟨s, ⟨zero_le, hsT⟩, rfl⟩
        have ht_le : ‖X tℓ ω - Xε tℓ ω‖ ≤ S_app ω := le_csSup hbdd ⟨tℓ, ⟨zero_le, htℓ_T⟩, rfl⟩
        have htri : ‖Xε s ω - Xε tℓ ω‖ ≤
            ‖Xε s ω - X s ω‖ + ‖X s ω - X tℓ ω‖ + ‖X tℓ ω - Xε tℓ ω‖ := by
          rw [show Xε s ω - Xε tℓ ω = (Xε s ω - X s ω) + (X s ω - X tℓ ω) +
            (X tℓ ω - Xε tℓ ω) by abel]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
          pow_le_pow_left₀ (norm_nonneg _) hs_le 2, pow_le_pow_left₀ (norm_nonneg _) ht_le 2,
          sq_nonneg (‖Xε s ω - X s ω‖ - ‖X s ω - X tℓ ω‖),
          sq_nonneg (‖X s ω - X tℓ ω‖ - ‖X tℓ ω - Xε tℓ ω‖),
          sq_nonneg (‖Xε s ω - X s ω‖ - ‖X tℓ ω - Xε tℓ ω‖)]
      have hdom_int := (hS2_int.const_mul 6).add (hK2_int.const_mul 3)
      have hint : Integrable (fun ω ↦ ‖Xε s ω - Xε tℓ ω‖ ^ 2) P := hdom_int.mono'
        ((((((hXε_sde.isStronglyPredictable.stronglyAdapted s).mono (ℱ.le s)).measurable.sub
          ((hXε_sde.isStronglyPredictable.stronglyAdapted tℓ).mono (ℱ.le tℓ)).measurable).norm
          ).pow_const 2).aestronglyMeasurable)
        (hpw.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
      have hdom_val : ∫ ω, (6 * S_app ω ^ 2 + 3 * ‖X s ω - X tℓ ω‖ ^ 2) ∂P =
          6 * ∫ ω, S_app ω ^ 2 ∂P + 3 * ∫ ω, ‖X s ω - X tℓ ω‖ ^ 2 ∂P := by
        simpa only [integral_const_mul] using integral_add (hS2_int.const_mul 6)
          (hK2_int.const_mul 3)
      have h1 : 6 * ∫ ω, S_app ω ^ 2 ∂P ≤ 6 * C_app ^ 2 * c ^ 2 * LK Rpos T k * Δt :=
        (mul_le_mul_of_nonneg_left hS2_bd (by norm_num : (0 : ℝ) ≤ 6)).trans_eq
          (by rw [hεn_sq]; ring)
      have htot : 6 * ∫ ω, S_app ω ^ 2 ∂P + 3 * ∫ ω, ‖X s ω - X tℓ ω‖ ^ 2 ∂P ≤ C_incr * Δt :=
        (add_le_add h1 (mul_le_mul_of_nonneg_left hK2_bd (by norm_num : (0 : ℝ) ≤ 3))).trans_eq
          (by dsimp only [C_incr]; ring)
      have hC_ge : C_incr ≤ C := by dsimp only [C]; linarith [hCslice_pos]
      exact ((integral_mono_ae hint hdom_int hpw).trans_eq hdom_val).trans
        (htot.trans (mul_le_mul_of_nonneg_right hC_ge hΔt_pos.le))

end

end Papers.arxiv_2410_10457
