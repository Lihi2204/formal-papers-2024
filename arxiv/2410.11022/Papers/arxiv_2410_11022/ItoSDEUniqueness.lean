module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harley Wiltzer, Marc G. Bellemare, David
   Meger, Patrick Shafto, Yash Jhaveri, "Action Gaps and Advantages in Continuous-Time
   Distributional Reinforcement Learning", arXiv:2410.11022 (v1),
   https://arxiv.org/abs/2410.11022. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11022.ItoSDEMomentBounds
public import Papers.arxiv_2410_11022.ItoSDESolution
public import Papers.arxiv_2410_11022.Setting

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeMeasure

/-!
# Two-SDE `2q`-Moment Difference Grönwall Bound and Pathwise Uniqueness

This module establishes tail-localized Itô integral calculus, the general two-SDE `2q`-moment
Grönwall estimate, pathwise uniqueness on compact and half-line horizons, and short-horizon
coincidence of `(h, a)`-persistent policy-averaged and fixed-action SDE solutions for Appendix B.1
of Wiltzer, Bellemare, Meger, Shafto, and Jhaveri, *Action Gaps and Advantages in Continuous-Time
Distributional Reinforcement Learning* (`arXiv:2410.11022v1`), under standard Lean axioms:

1. **Tail Itô integrand and localization over `[t₀, ∞)`**: `tailItoIntegrand`,
   `locallyBrownianIntegrable_tailItoIntegrand`, and `multiLocalItoIntegral_tail_sub_indist`.
2. **Two-SDE `2q`-moment difference Grönwall theorem**: `diffGronwallConst`,
   `diffGronwallConst_pos`, and `lintegral_enorm_sde_diff_rpow_le`.
3. **Pathwise uniqueness and short-horizon `PosSemidef` coincidence**:
   `ae_eq_on_Icc_of_coeff_eq_on_Ioo`, `ae_forall_ge_eq_of_isStrongItoSDESolution`,
   `cfc_sqrt_actionDiffCov_of_posSemidef`, and `ae_eq_on_Icc_persistentMod_of_posSemidef`.

## Main declarations

* `Papers.«arxiv-2410.11022».tailItoIntegrand`,
  `Papers.«arxiv-2410.11022».locallyBrownianIntegrable_tailItoIntegrand`,
  `Papers.«arxiv-2410.11022».multiLocalItoIntegral_tail_sub_indist`.
* `Papers.«arxiv-2410.11022».diffGronwallConst`,
  `Papers.«arxiv-2410.11022».diffGronwallConst_pos`,
  `Papers.«arxiv-2410.11022».lintegral_enorm_sde_diff_rpow_le`.
* `Papers.«arxiv-2410.11022».ae_eq_on_Icc_of_coeff_eq_on_Ioo`,
  `Papers.«arxiv-2410.11022».ae_forall_ge_eq_of_isStrongItoSDESolution`,
  `Papers.«arxiv-2410.11022».cfc_sqrt_actionDiffCov_of_posSemidef`,
  `Papers.«arxiv-2410.11022».ae_eq_on_Icc_persistentMod_of_posSemidef`.

## Source correspondence

* `sections/background.tex`: `\label{eq:ito:action}`,
  `\label{eq:ito:policy:averaged}`, `\label{def:persistent-policy}`.
* `sections/appendix/proofs.tex`: `\label{lem:shorttimeGronwall}`,
  `\label{lem:longtimeGronwall}`.

-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_11022

/-! ### 1. Tail Itô Integrand and Localization over `[t₀, ∞)` -/

section TailItoIntegrand

/-- Tail diffusion integrand `(u, ω) ↦ 1_{(t₀, ∞)}(u) itoDiffIntegrand t σ X i j u ω` on
`ℝ≥0 × Ω` for decomposing an Itô SDE starting at `t ≤ t₀` over `[t₀, ∞)`. -/
noncomputable def tailItoIntegrand {n : ℕ} {Ω : Type*} (t t₀ : ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (i j : Fin n) (u : ℝ≥0) (ω : Ω) : ℝ :=
  if t₀ < (u : ℝ) then itoDiffIntegrand t σ X i j u ω else 0

/-- Function-level unfolding of `tailItoIntegrand`. -/
theorem tailItoIntegrand_def {n : ℕ} {Ω : Type*} (t t₀ : ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    tailItoIntegrand t t₀ σ X i j =
      fun (u : ℝ≥0) ω ↦ if t₀ < (u : ℝ) then itoDiffIntegrand t σ X i j u ω else 0 := by rfl

/-- Pointwise evaluation of `tailItoIntegrand`. -/
@[simp, grind =] theorem tailItoIntegrand_apply {n : ℕ} {Ω : Type*} (t t₀ : ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (i j : Fin n) (u : ℝ≥0) (ω : Ω) :
    tailItoIntegrand t t₀ σ X i j u ω =
      if t₀ < (u : ℝ) then itoDiffIntegrand t σ X i j u ω else 0 := by rfl

private lemma tailItoIntegrand_eq_sub {n : ℕ} {Ω : Type*} {t t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    tailItoIntegrand t t₀ σ X i j =
      itoDiffIntegrand t σ X i j -
        fun (u : ℝ≥0) ω ↦ if (u : WithTop ℝ≥0) ≤ (t₀.toNNReal : WithTop ℝ≥0)
          then itoDiffIntegrand t σ X i j u ω else 0 := by
  ext u ω
  dsimp only [Pi.sub_apply]
  rw [tailItoIntegrand_apply]
  have hle : u ≤ t₀.toNNReal ↔ (u : ℝ) ≤ t₀ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal t₀ ht₀]
  by_cases hu : t₀ < (u : ℝ)
  · have hnot : ¬ u ≤ t₀.toNNReal := hle.not.mpr (not_le.mpr hu)
    simp only [hu, ↓reduceIte, WithTop.coe_le_coe, hnot, sub_zero]
  · have hle' : u ≤ t₀.toNNReal := hle.mpr (not_lt.mp hu)
    simp only [hu, ↓reduceIte, WithTop.coe_le_coe, hle', sub_self]

/-- For any strong Itô SDE solution starting at `t ≤ t₀`, the tail diffusion integrand
`tailItoIntegrand t t₀ σ X i j` is `LocallyBrownianIntegrable`. -/
theorem locallyBrownianIntegrable_tailItoIntegrand
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    {t t₀ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b σ X) (htt₀ : t ≤ t₀) (i j : Fin n) :
    LocallyBrownianIntegrable ℱ P (tailItoIntegrand t t₀ σ X i j) := by
  rw [tailItoIntegrand_eq_sub (hX.nonneg_init.trans htt₀)]
  exact (hX.locallyBrownianIntegrable i j).sub
    ((hX.locallyBrownianIntegrable i j).ite_le (isStoppingTime_const ℱ t₀.toNNReal))

private lemma stoppedProcess_const_withTop {Ω E : Type*} (I : ℝ≥0 → Ω → E) (c : ℝ≥0)
    (u : ℝ≥0) (ω : Ω) :
    stoppedProcess I (fun _ ↦ (c : WithTop ℝ≥0)) u ω = I (min u c) ω := by
  rcases le_total u c with huc | hcu
  · rw [min_eq_left huc, stoppedProcess_eq_of_le (τ := fun _ ↦ (c : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr huc)]
  · rw [min_eq_right hcu, stoppedProcess_eq_of_ge (τ := fun _ ↦ (c : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr hcu)]
    rfl

private lemma multiLocalItoIntegral_tail_indist
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {t t₀ : ℝ} (htt₀ : t ≤ t₀) {x : EuclideanSpace ℝ (Fin n)}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b σ X) (i : Fin n) :
    multiLocalItoIntegral hB (tailItoIntegrand t t₀ σ X i) ≡ᵐ[P]
      fun u ω ↦ multiLocalItoIntegral hB (itoDiffIntegrand t σ X i) u ω -
        multiLocalItoIntegral hB (itoDiffIntegrand t σ X i) (min u t₀.toNNReal) ω := by
  have ht₀ : 0 ≤ t₀ := hX.nonneg_init.trans htt₀
  have hcoord : ∀ j : Fin n,
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral (tailItoIntegrand t t₀ σ X i j) ≡ᵐ[P]
        fun u ω ↦ (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
          (itoDiffIntegrand t σ X i j) u ω -
          (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
            (itoDiffIntegrand t σ X i j) (min u t₀.toNNReal) ω := fun j ↦ by
    let hWj := hB.coord_isFilteredPreBrownianReal j
    have hH := hX.locallyBrownianIntegrable i j
    have hτ := isStoppingTime_const ℱ t₀.toNNReal
    have h1 := hWj.localItoIntegral_sub_indist (hc j) hH (hH.ite_le hτ)
    have h2 := hWj.localItoIntegral_ite_le_indist (hc j) hH hτ
    rw [tailItoIntegrand_eq_sub ht₀]
    filter_upwards [h1, h2] with ω hω1 hω2 u
    have hsub := hω1 u
    dsimp only [Pi.sub_apply] at hsub
    rw [hsub, hω2 u, stoppedProcess_const_withTop]
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω u
  simp only [multiLocalItoIntegral_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ hω j u

/-- **Localization and difference representation over `[t₀, ∞)`**: for two strong Itô SDE
solutions `X, Y` starting at `t ≤ t₀`, the coordinate difference of their tail diffusion
integrands `H_diff i j := tailItoIntegrand t t₀ σ₁ X i j - tailItoIntegrand t t₀ σ₂ Y i j` is
`LocallyBrownianIntegrable` and its `multiLocalItoIntegral` is indistinguishable from the
difference of `[t₀, u]`-localized stochastic integrals of `X` and `Y`. -/
theorem multiLocalItoIntegral_tail_sub_indist
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {t t₀ : ℝ} (htt₀ : t ≤ t₀) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₁ σ₂ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X Y : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x₁ b₁ σ₁ X)
    (hY : IsStrongItoSDESolution hB t x₂ b₂ σ₂ Y) :
    (∀ i j : Fin n,
      LocallyBrownianIntegrable ℱ P
        (tailItoIntegrand t t₀ σ₁ X i j - tailItoIntegrand t t₀ σ₂ Y i j)) ∧
      ∀ i : Fin n,
        multiLocalItoIntegral hB
            (fun j ↦ tailItoIntegrand t t₀ σ₁ X i j - tailItoIntegrand t t₀ σ₂ Y i j) ≡ᵐ[P]
          fun u ω ↦
            (multiLocalItoIntegral hB (itoDiffIntegrand t σ₁ X i) u ω -
              multiLocalItoIntegral hB (itoDiffIntegrand t σ₁ X i) (min u t₀.toNNReal) ω) -
            (multiLocalItoIntegral hB (itoDiffIntegrand t σ₂ Y i) u ω -
              multiLocalItoIntegral hB (itoDiffIntegrand t σ₂ Y i) (min u t₀.toNNReal) ω) := by
  have hloc : ∀ i j : Fin n, LocallyBrownianIntegrable ℱ P
      (tailItoIntegrand t t₀ σ₁ X i j - tailItoIntegrand t t₀ σ₂ Y i j) := fun i j ↦
    (locallyBrownianIntegrable_tailItoIntegrand hX htt₀ i j).sub
      (locallyBrownianIntegrable_tailItoIntegrand hY htt₀ i j)
  refine ⟨hloc, fun i ↦ ?_⟩
  have hsub_j : ∀ j : Fin n,
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
          (tailItoIntegrand t t₀ σ₁ X i j - tailItoIntegrand t t₀ σ₂ Y i j) ≡ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal j).localItoIntegral (tailItoIntegrand t t₀ σ₁ X i j) -
        (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
          (tailItoIntegrand t t₀ σ₂ Y i j) := fun j ↦
    (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_sub_indist (hc j)
      (locallyBrownianIntegrable_tailItoIntegrand hX htt₀ i j)
      (locallyBrownianIntegrable_tailItoIntegrand hY htt₀ i j)
  have hX_tail := multiLocalItoIntegral_tail_indist hB hc htt₀ hX i
  have hY_tail := multiLocalItoIntegral_tail_indist hB hc htt₀ hY i
  filter_upwards [ae_all_iff.mpr hsub_j, hX_tail, hY_tail] with ω hω hXt hYt u
  have hsum : multiLocalItoIntegral hB
        (fun j ↦ tailItoIntegrand t t₀ σ₁ X i j - tailItoIntegrand t t₀ σ₂ Y i j) u ω =
      multiLocalItoIntegral hB (tailItoIntegrand t t₀ σ₁ X i) u ω -
        multiLocalItoIntegral hB (tailItoIntegrand t t₀ σ₂ Y i) u ω := by
    simp only [multiLocalItoIntegral_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hω j u
  rw [hsum, hXt u, hYt u]

end TailItoIntegrand

/-! ### 2. Two-SDE `2q`-Moment Difference Grönwall Theorem -/

section TwoSDEDiffGronwall

/-- Dimension- and moment-order-dependent Grönwall constant for `2q`-moments of the difference
between two `n`-dimensional strong Itô SDE solutions. -/
noncomputable def diffGronwallConst (n : ℕ) (q : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * q - 1) * actionGronwallConst n q

/-- Definitional expansion of `diffGronwallConst`. -/
theorem diffGronwallConst_def (n : ℕ) (q : ℝ) :
    diffGronwallConst n q = (2 : ℝ) ^ (2 * q - 1) * actionGronwallConst n q := by rfl

/-- `diffGronwallConst n q` is strictly positive for all `q ≥ 1`. -/
theorem diffGronwallConst_pos {n : ℕ} {q : ℝ} (hq : 1 ≤ q) :
    0 < diffGronwallConst n q := by
  rw [diffGronwallConst_def]
  exact mul_pos (by positivity) (actionGronwallConst_pos hq)

private lemma exists_isLocalizingSequence_brownianIntegrable_fin
    {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (S : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i ∈ S, LocallyBrownianIntegrable ℱ P (H i)) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0,
      IsLocalizingSequence ℱ τ P ∧ Monotone τ ∧ (∀ m ω, (0 : WithTop ℝ≥0) < τ m ω) ∧
        ∀ m, ∀ i ∈ S, BrownianIntegrable ℱ P
          (fun (u : ℝ≥0) ω ↦ if (u : WithTop ℝ≥0) ≤ τ m ω then H i u ω else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top ℱ P, monotone_const,
      fun _ _ ↦ WithTop.coe_lt_top 0, fun _ _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    obtain ⟨τ₁, hτ₁_loc, hτ₁_mono, hτ₁_pos, hτ₁_bi⟩ :=
      (hH a (Finset.mem_insert_self a s)).exists_isLocalizingSequence_brownianIntegrable
    obtain ⟨τ₂, hτ₂_loc, hτ₂_mono, hτ₂_pos, hτ₂_bi⟩ :=
      ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    let τ : ℕ → Ω → WithTop ℝ≥0 := fun m ω ↦ min (τ₁ m ω) (τ₂ m ω)
    refine ⟨τ, hτ₁_loc.min hτ₂_loc, fun _ _ hmn ω ↦ min_le_min (hτ₁_mono hmn ω) (hτ₂_mono hmn ω),
      fun m ω ↦ lt_min (hτ₁_pos m ω) (hτ₂_pos m ω), fun m i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · have heq : (fun (u : ℝ≥0) ω ↦ if (u : WithTop ℝ≥0) ≤ τ m ω then H i u ω else 0) =
          fun (u : ℝ≥0) ω ↦ if (u : WithTop ℝ≥0) ≤ τ₂ m ω then
            (if (u : WithTop ℝ≥0) ≤ τ₁ m ω then H i u ω else 0) else 0 := by
        ext u ω
        split_ifs with h0 h1 h2 <;> simp only [τ, le_min_iff] at h0 <;> tauto
      rw [heq]
      exact (hτ₁_bi m).ite_le (hτ₂_loc.isStoppingTime m)
    · have heq : (fun (u : ℝ≥0) ω ↦ if (u : WithTop ℝ≥0) ≤ τ m ω then H i u ω else 0) =
          fun (u : ℝ≥0) ω ↦ if (u : WithTop ℝ≥0) ≤ τ₁ m ω then
            (if (u : WithTop ℝ≥0) ≤ τ₂ m ω then H i u ω else 0) else 0 := by
        ext u ω
        split_ifs with h0 h1 h2 <;> simp only [τ, le_min_iff] at h0 <;> tauto
      rw [heq]
      exact (hτ₂_bi m i his).ite_le (hτ₁_loc.isStoppingTime m)

private lemma norm_le_of_le_hittingAfter_Ici {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {a : ℝ≥0} {R : ℝ}
    (hc : ∀ ω, Continuous (fun u ↦ Z u ω)) (ha0 : ∀ u ≤ a, ∀ ω, Z u ω = 0) (hR : 0 < R)
    {u : ℝ≥0} {ω : Ω} (hu : (u : WithTop ℝ≥0) ≤ hittingAfter Z (Set.Ici R) a ω) :
    Z u ω ≤ R := by
  rcases hu.eq_or_lt with heq | hlt
  · obtain ⟨v, hv_eq, hav, _⟩ := isClosed_Ici.exists_hittingAfter_eq (hc ω)
      (by rw [← heq]; exact WithTop.coe_ne_top)
    have huv : u = v := WithTop.coe_injective (heq.trans hv_eq)
    subst huv
    by_contra hgt; push Not at hgt
    have hau_lt : (a : ℝ) < (u : ℝ) := NNReal.coe_lt_coe.mpr
      (hav.lt_of_ne fun h ↦ by linarith [h ▸ ha0 a le_rfl ω])
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt continuous_const (hc ω)) u hgt
    let w : ℝ≥0 := max a ((u : ℝ) - δ / 2).toNNReal
    have hw_coe : (w : ℝ) = max (a : ℝ) (max ((u : ℝ) - δ / 2) 0) := by
      simp [w, Real.coe_toNNReal']
    have hwu : w < u := NNReal.coe_lt_coe.mp (by
      rw [hw_coe]
      simp [hau_lt, hδ, show (0 : ℝ) < (u : ℝ) from (NNReal.coe_nonneg a).trans_lt hau_lt])
    have hdist : dist w u < δ := by
      rw [NNReal.dist_eq, abs_lt, hw_coe]
      have h1 : (u : ℝ) - δ / 2 ≤ max (a : ℝ) (max ((u : ℝ) - δ / 2) 0) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h2 : max (a : ℝ) (max ((u : ℝ) - δ / 2) 0) < (u : ℝ) :=
        max_lt hau_lt (max_lt (by linarith) ((NNReal.coe_nonneg a).trans_lt hau_lt))
      constructor <;> linarith
    exact not_lt_of_ge (hv_eq ▸ hittingAfter_le_of_mem (le_max_left _ _)
      (Set.mem_Ici.mpr (le_of_lt (hball hdist)))) (WithTop.coe_lt_coe.mpr hwu)
  · by_cases hau : a ≤ u
    · by_contra hgt; push Not at hgt
      exact not_le_of_gt hlt (hittingAfter_le_of_mem hau (Set.mem_Ici.mpr hgt.le))
    · push Not at hau
      rw [ha0 u hau.le ω]
      exact hR.le

private lemma rpow_two_mul_sub_one_add_mul {Δ q : ℝ} (hΔ : 0 ≤ Δ) (hq : 1 ≤ q) :
    (Δ ^ (2 * q - 1) + Δ ^ (q - 1)) * Δ = (Δ ^ q + 1) * Δ ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · rw [mul_zero, Real.zero_rpow hq0.ne', mul_zero]
  · have h1 : Δ ^ (2 * q - 1) * Δ = Δ ^ (2 * q) := by
      rw [← Real.rpow_add_one hΔ_pos.ne', sub_add_cancel]
    have h2 : Δ ^ (q - 1) * Δ = Δ ^ q := by
      rw [← Real.rpow_add_one hΔ_pos.ne', sub_add_cancel]
    have h3 : Δ ^ (2 * q) = Δ ^ q * Δ ^ q := by
      rw [← Real.rpow_add hΔ_pos]; ring_nf
    rw [add_mul, h1, h2, h3]; ring

private lemma l2Row_norm_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ M i j)‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg M)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hsq : ∑ j : Fin n, ‖((EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ M i j)) j‖ ^ 2 =
      ∑ j : Fin n, (M i j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl
  exact hsq ▸ sum_sq_row_le_norm_sq M i

private lemma stopped_diff_ite_eq {Ω E : Type*} [NormedAddCommGroup E]
    {a : ℝ≥0} {W₀ : Ω → E} {Δ : ℝ≥0 → Ω → E} {τ : Ω → WithTop ℝ≥0} {R : ℝ}
    (hτ_off : ∀ ω, ¬ ‖W₀ ω‖ ≤ R → τ ω = (a : WithTop ℝ≥0))
    (hΔ_init : ∀ u ≤ a, ∀ ω, Δ u ω = W₀ ω) :
    (fun u ω ↦ (if ‖W₀ ω‖ ≤ R then stoppedProcess Δ τ u ω else 0) -
        (if ‖W₀ ω‖ ≤ R then W₀ ω else 0)) =
      stoppedProcess (fun u ω ↦ Δ u ω - W₀ ω) τ := by
  ext u ω
  by_cases hW : ‖W₀ ω‖ ≤ R
  · simp [hW, stoppedProcess]
  · have hτ_eq : τ ω = (a : WithTop ℝ≥0) := hτ_off ω hW
    have hmin_le : (min (u : WithTop ℝ≥0) (τ ω)).untopA ≤ a := by
      rw [hτ_eq]
      exact (WithTop.untopA_le_iff
        (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))).mpr (min_le_right _ _)
    simp only [hW, ↓reduceIte, stoppedProcess, sub_self]
    rw [hΔ_init _ hmin_le ω, sub_self]

/-- **Two-SDE `2q`-moment difference Grönwall inequality**: for `t ≤ t₀ ≤ s`, `q ≥ 1`, and two
strong Itô SDE solutions `X` (with coefficients `b₁, σ₁`) and `Y` (with `C`-Lipschitz
coefficients `b₂, σ₂`), bounds `∫⁻ ω, ‖X s ω - Y s ω‖ₑ ^ (2 * q) ∂P` in terms of the initial
difference bound `M₀` at `t₀` and the coefficient mismatch bound `M_F` on `(t₀, s]`. -/
theorem lintegral_enorm_sde_diff_rpow_le
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {t t₀ s : ℝ} (htt₀ : t ≤ t₀) (ht₀s : t₀ ≤ s)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₁ σ₂ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X Y : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x₁ b₁ σ₁ X)
    (hY : IsStrongItoSDESolution hB t x₂ b₂ σ₂ Y)
    {C : ℝ} (hC : 0 < C)
    (hLip : ∀ u ∈ Set.Ioc t₀ s, ∀ y₁ y₂,
      ‖b₂ u y₁ - b₂ u y₂‖ + ‖σ₂ u y₁ - σ₂ u y₂‖ ≤ C * ‖y₁ - y₂‖)
    {q M₀ M_F : ℝ} (hq : 1 ≤ q) (hM₀_nn : 0 ≤ M₀) (hMF_nn : 0 ≤ M_F)
    (hM₀ : ∫⁻ ω, ‖X t₀ ω - Y t₀ ω‖ₑ ^ (2 * q) ∂P ≤ ENNReal.ofReal M₀)
    {F : ℝ → Ω → ℝ≥0∞} (hF_meas : Measurable (Function.uncurry F))
    (hF_bdd : ∀ u ∈ Set.Ioc t₀ s, ∀ ω,
      ‖b₁ u (X u ω) - b₂ u (X u ω)‖ₑ ≤ F u ω ∧
        ‖σ₁ u (X u ω) - σ₂ u (X u ω)‖ₑ ≤ F u ω)
    (hM_F : ∫⁻ u in Set.Ioc t₀ s, (∫⁻ ω, F u ω ^ (2 * q) ∂P) ∂volume ≤ ENNReal.ofReal M_F) :
    ∫⁻ ω, ‖X s ω - Y s ω‖ₑ ^ (2 * q) ∂P ≤
      ENNReal.ofReal
        ((2 ^ (2 * q - 1) * M₀ +
            diffGronwallConst n q * ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1)) * M_F) *
          Real.exp (diffGronwallConst n q * C ^ (2 * q) * ((s - t₀) ^ q + 1) * (s - t₀) ^ q)) := by
  classical
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have h2q0 : 0 < 2 * q := by positivity
  by_cases hn : n = 0
  · subst hn
    have h0 : ∀ ω, X s ω - Y s ω = 0 := fun ω ↦ Subsingleton.elim _ _
    simp [h0, ENNReal.zero_rpow_of_pos h2q0]
  have ht0 : 0 ≤ t := hX.nonneg_init
  have ht₀ : 0 ≤ t₀ := ht0.trans htt₀
  have hs0 : 0 ≤ s := ht₀.trans ht₀s
  have h2q1 : 1 ≤ 2 * q := by linarith
  let H_diff : Fin n → Fin n → ℝ≥0 → Ω → ℝ := fun i j ↦
    tailItoIntegrand t t₀ σ₁ X i j - tailItoIntegrand t t₀ σ₂ Y i j
  have htail := multiLocalItoIntegral_tail_sub_indist hB hc htt₀ hX hY
  obtain ⟨τ_loc, hτ_loc, _, _, hτ_loc_bi⟩ :=
    exists_isLocalizingSequence_brownianIntegrable_fin (Finset.univ : Finset (Fin n × Fin n))
      (H := fun p : Fin n × Fin n ↦ H_diff p.1 p.2) fun p _ ↦ htail.1 p.1 p.2
  let Δ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun u ω ↦
    X (max t₀ (u : ℝ)) ω - Y (max t₀ (u : ℝ)) ω
  let W_full₀ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ X t₀ ω - Y t₀ ω
  let Δ_shift : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun u ω ↦ Δ u ω - W_full₀ ω
  have hW_full₀_meas_t₀ : Measurable[ℱ t₀.toNNReal] W_full₀ := by
    have h1 := hX.measurable_eval t₀.toNNReal (by simpa [Real.coe_toNNReal t₀ ht₀] using htt₀)
    have h2 := hY.measurable_eval t₀.toNNReal (by simpa [Real.coe_toNNReal t₀ ht₀] using htt₀)
    rw [Real.coe_toNNReal t₀ ht₀] at h1 h2
    exact h1.sub h2
  have hΔ_init : ∀ u ≤ t₀.toNNReal, ∀ ω, Δ u ω = W_full₀ ω := fun u hu ω ↦ by
    have hu' : (u : ℝ) ≤ t₀ := by simpa [Real.coe_toNNReal t₀ ht₀] using NNReal.coe_le_coe.mpr hu
    simp [Δ, W_full₀, max_eq_left hu']
  have hΔ_shift_adap : Adapted ℱ Δ_shift := fun u ↦ by
    by_cases hu : t₀ ≤ (u : ℝ)
    · have htu_nn : t₀.toNNReal ≤ u := by simpa [Real.toNNReal_coe] using Real.toNNReal_mono hu
      have hm1 : Measurable[ℱ u] (X (max t₀ (u : ℝ))) := by
        simpa [max_eq_right hu] using hX.measurable_eval u (htt₀.trans hu)
      have hm2 : Measurable[ℱ u] (Y (max t₀ (u : ℝ))) := by
        simpa [max_eq_right hu] using hY.measurable_eval u (htt₀.trans hu)
      exact (hm1.sub hm2).sub (hW_full₀_meas_t₀.mono (ℱ.mono htu_nn) le_rfl)
    · push Not at hu
      have hzero : Δ_shift u = fun _ ↦ 0 := by ext ω; simp [Δ_shift, Δ, W_full₀, max_eq_left hu.le]
      rw [hzero]; exact measurable_const
  have hΔ_cont : ∀ ω, Continuous (fun u ↦ Δ u ω) := fun ω ↦
    ((hX.continuousOn ω).comp_continuous (continuous_const.max NNReal.continuous_coe)
      fun _ ↦ htt₀.trans (le_max_left _ _)).sub
      ((hY.continuousOn ω).comp_continuous (continuous_const.max NNReal.continuous_coe)
        fun _ ↦ htt₀.trans (le_max_left _ _))
  have hΔ_shift_cont : ∀ ω, Continuous (fun u ↦ Δ_shift u ω) := fun ω ↦
    (hΔ_cont ω).sub continuous_const
  let Z_shift : ℝ≥0 → Ω → ℝ := fun u ω ↦ ‖Δ_shift u ω‖
  have hZ_adap : Adapted ℱ Z_shift := fun u ↦ continuous_norm.measurable.comp (hΔ_shift_adap u)
  have hZ_cont : ∀ ω, Continuous (fun u ↦ Z_shift u ω) :=
    fun ω ↦ continuous_norm.comp (hΔ_shift_cont ω)
  have hZ_zero : ∀ u ≤ t₀.toNNReal, ∀ ω, Z_shift u ω = 0 := fun u hu ω ↦ by
    simp [Z_shift, Δ_shift, hΔ_init u hu ω]
  let τ_hit : ℕ → Ω → WithTop ℝ≥0 := fun m ↦
    hittingAfter Z_shift (Set.Ici ((m : ℝ) + 1)) t₀.toNNReal
  have hτ_hit_stop : ∀ m, IsStoppingTime ℱ (τ_hit m) := fun m ↦
    hZ_adap.isStoppingTime_hittingAfter_of_isClosed hZ_cont isClosed_Ici t₀.toNNReal
  let σ_E : ℕ → Ω → WithTop ℝ≥0 := fun m ω ↦
    if ‖W_full₀ ω‖ ≤ (m : ℝ) + 1 then ⊤ else t₀.toNNReal
  have hσ_E_stop : ∀ m, IsStoppingTime ℱ (σ_E m) := fun m u ↦ by
    by_cases hu : t₀.toNNReal ≤ u
    · have hset : {ω | σ_E m ω ≤ (u : WithTop ℝ≥0)} =
          {ω | ¬ (‖W_full₀ ω‖ ≤ (m : ℝ) + 1)} := by
        ext ω; dsimp only [σ_E, mem_ofPred_eq]
        split_ifs with h
        · simp only [h, not_true_eq_false, iff_false]
          exact not_le_of_gt (WithTop.coe_lt_top u)
        · simp only [h, not_false_eq_true, iff_true, WithTop.coe_le_coe]
          exact hu
      rw [hset]
      exact (measurableSet_le (continuous_norm.measurable.comp
        (hW_full₀_meas_t₀.mono (ℱ.mono hu) le_rfl)) measurable_const).compl
    · have hset : {ω | σ_E m ω ≤ (u : WithTop ℝ≥0)} = ∅ := by
        ext ω; dsimp only [σ_E, mem_ofPred_eq]
        split_ifs
        · simpa only [Set.mem_empty_iff_false, iff_false] using not_le_of_gt (WithTop.coe_lt_top u)
        · simpa only [WithTop.coe_le_coe, Set.mem_empty_iff_false, iff_false] using hu
      rw [hset]; exact @MeasurableSet.empty _ (ℱ u)
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun m ω ↦
    min (max (t₀.toNNReal : WithTop ℝ≥0) (min (τ_loc m ω) (τ_hit m ω))) (σ_E m ω)
  have hτ_stop : ∀ m, IsStoppingTime ℱ (τ m) := fun m ↦
    ((isStoppingTime_const ℱ t₀.toNNReal).max
      ((hτ_loc.isStoppingTime m).min (hτ_hit_stop m))).min (hσ_E_stop m)
  have hτ_ge : ∀ m ω, (t₀.toNNReal : WithTop ℝ≥0) ≤ τ m ω := fun m ω ↦ by
    refine le_min (le_max_left _ _) ?_
    dsimp only [σ_E]; split_ifs
    · exact le_top
    · exact le_rfl
  have hτ_off :
      ∀ (m : ℕ) ω, ¬ ‖W_full₀ ω‖ ≤ (m : ℝ) + 1 → τ m ω = (t₀.toNNReal : WithTop ℝ≥0) :=
    fun m ω hW ↦ le_antisymm
      ((min_le_right _ _).trans
        (by dsimp only [σ_E]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hW]))
      (hτ_ge m ω)
  have hτ_le_hit : ∀ m ω, τ m ω ≤ τ_hit m ω := fun m ω ↦
    (min_le_left _ _).trans (max_le (le_hittingAfter ω) (min_le_right _ _))
  let RHS : ℝ :=
    (2 ^ (2 * q - 1) * M₀ +
        diffGronwallConst n q * ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1)) * M_F) *
      Real.exp (diffGronwallConst n q * C ^ (2 * q) * ((s - t₀) ^ q + 1) * (s - t₀) ^ q)
  have hm_bound : ∀ m : ℕ,
      ∫⁻ ω, ‖if ‖W_full₀ ω‖ ≤ (m : ℝ) + 1
          then stoppedProcess Δ (τ m) s.toNNReal ω else 0‖ₑ ^ (2 * q) ∂P ≤
        ENNReal.ofReal RHS := fun m ↦ by
    let R : ℝ := (m : ℝ) + 1
    have hR : 0 < R := by positivity
    let W₀ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ if ‖W_full₀ ω‖ ≤ R then W_full₀ ω else 0
    let Y_m : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun u ω ↦
      if ‖W_full₀ ω‖ ≤ R then stoppedProcess Δ (τ m) u ω else 0
    let U_m : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun u ω ↦ Y_m u ω - W₀ ω
    have hU_eq : U_m = stoppedProcess Δ_shift (τ m) :=
      stopped_diff_ite_eq (hτ_off m) hΔ_init
    have hU_adap : Adapted ℱ U_m := by
      rw [hU_eq]
      exact ((hΔ_shift_adap.stronglyAdapted.isStronglyProgressive_of_continuous
        hΔ_shift_cont).stoppedProcess (hτ_stop m)).stronglyAdapted.adapted
    have hU_cont : ∀ ω, Continuous (fun u ↦ U_m u ω) := fun ω ↦ by
      rw [hU_eq]; exact continuous_stoppedProcess (hΔ_shift_cont ω) (τ m)
    have hU_joint : Measurable (Function.uncurry U_m) :=
      ((hU_adap.stronglyAdapted.isStronglyPredictable_of_continuous hU_cont).measurable.mono
        ℱ.predictable_le_prod le_rfl)
    have hW₀_meas : Measurable W₀ := Measurable.ite
      (measurableSet_le (continuous_norm.measurable.comp (hW_full₀_meas_t₀.mono (ℱ.le _) le_rfl))
        measurable_const)
      (hW_full₀_meas_t₀.mono (ℱ.le _) le_rfl) measurable_const
    have hYm_joint : Measurable (Function.uncurry Y_m) := by
      have heq : Function.uncurry Y_m = fun p : ℝ≥0 × Ω ↦ U_m p.1 p.2 + W₀ p.2 := by
        ext ⟨u, ω⟩; simp [U_m]
      rw [heq]; exact hU_joint.add (hW₀_meas.comp measurable_snd)
    have hU_bdd : ∀ u ω, ‖U_m u ω‖ ≤ R := fun u ω ↦ by
      rw [hU_eq]; dsimp only [stoppedProcess]
      have hfin : min (u : WithTop ℝ≥0) (τ m ω) ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
      exact norm_le_of_le_hittingAfter_Ici hZ_cont hZ_zero hR
        (((WithTop.le_untopA_iff hfin).mp le_rfl).trans ((min_le_right _ _).trans (hτ_le_hit m ω)))
    have hYm_bdd : ∀ u ω, ‖Y_m u ω‖ ≤ 2 * R := fun u ω ↦ by
      have hW₀_le : ‖W₀ ω‖ ≤ R := by
        dsimp only [W₀]; split_ifs with hW <;> [exact hW; (rw [norm_zero]; exact hR.le)]
      calc
        ‖Y_m u ω‖ = ‖U_m u ω + W₀ ω‖ := by simp [U_m]
        _ ≤ ‖U_m u ω‖ + ‖W₀ ω‖ := norm_add_le _ _
        _ ≤ R + R := add_le_add (hU_bdd u ω) hW₀_le
        _ = 2 * R := by ring
    let H_m : Fin n → Fin n → ℝ≥0 → Ω → ℝ := fun i j u ω ↦
      if (u : WithTop ℝ≥0) ≤ τ m ω then H_diff i j u ω else 0
    have hHm_bi : ∀ i j : Fin n, BrownianIntegrable ℱ P (H_m i j) := fun i j ↦ by
      have heq : H_m i j = fun (u : ℝ≥0) ω ↦
          if (u : WithTop ℝ≥0) ≤ min (τ_hit m ω) (σ_E m ω) then
            (if (u : WithTop ℝ≥0) ≤ τ_loc m ω then H_diff i j u ω else 0) else 0 := by
        ext u ω; dsimp only [H_m]
        by_cases htu : t₀ < (u : ℝ)
        · have ht₀_lt : (t₀.toNNReal : WithTop ℝ≥0) < (u : WithTop ℝ≥0) := by
            rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal t₀ ht₀]; exact htu
          have hnot_le : ¬ ((u : WithTop ℝ≥0) ≤ (t₀.toNNReal : WithTop ℝ≥0)) := not_le.mpr ht₀_lt
          have hiff : (u : WithTop ℝ≥0) ≤ τ m ω ↔
              ((u : WithTop ℝ≥0) ≤ min (τ_hit m ω) (σ_E m ω) ∧
                (u : WithTop ℝ≥0) ≤ τ_loc m ω) := by
            simp only [τ, le_min_iff, le_max_iff, hnot_le, false_or]
            tauto
          by_cases h1 : (u : WithTop ℝ≥0) ≤ min (τ_hit m ω) (σ_E m ω)
          · by_cases h2 : (u : WithTop ℝ≥0) ≤ τ_loc m ω
            · have htau : (u : WithTop ℝ≥0) ≤ τ m ω := hiff.mpr ⟨h1, h2⟩
              rw [ite_eq_left htau, ite_eq_left h1, ite_eq_left h2]
            · have htau : ¬ (u : WithTop ℝ≥0) ≤ τ m ω := fun h ↦ h2 (hiff.mp h).2
              rw [ite_eq_right htau, ite_eq_left h1, ite_eq_right h2]
          · have htau : ¬ (u : WithTop ℝ≥0) ≤ τ m ω := fun h ↦ h1 (hiff.mp h).1
            rw [ite_eq_right htau, ite_eq_right h1]
        · have h0 : H_diff i j u ω = 0 := by simp [H_diff, tailItoIntegrand_apply, htu]
          simp [h0]
      rw [heq]
      exact (hτ_loc_bi m (i, j) (Finset.mem_univ _)).ite_le ((hτ_hit_stop m).min (hσ_E_stop m))
    let φ : ℝ → ℝ := fun r ↦ ∫ ω, ‖Y_m r.toNNReal ω‖ ^ (2 * q) ∂P
    have hφ_meas : Measurable φ :=
      ((Measurable.pow_const (Measurable.norm
        (hYm_joint.comp (measurable_real_toNNReal.prodMap measurable_id)))
        (2 * q)).stronglyMeasurable.integral_prod_right').measurable
    have hφ_bdd : ∀ r, ‖φ r‖ ≤ (2 * R) ^ (2 * q) := fun r ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
      calc
        ∫ ω, ‖Y_m r.toNNReal ω‖ ^ (2 * q) ∂P ≤ ∫ _ω, (2 * R) ^ (2 * q) ∂P :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) (integrable_const _)
            (.of_forall fun ω ↦ Real.rpow_le_rpow (norm_nonneg _) (hYm_bdd _ ω) h2q0.le)
        _ = (2 * R) ^ (2 * q) := by simp
    have hφ_int : IntervalIntegrable φ volume t₀ s :=
      ⟨Integrable.of_bound hφ_meas.aestronglyMeasurable ((2 * R) ^ (2 * q)) (.of_forall hφ_bdd),
        Integrable.of_bound hφ_meas.aestronglyMeasurable ((2 * R) ^ (2 * q)) (.of_forall hφ_bdd)⟩
    have hφ_eq : ∀ u : ℝ, ∫⁻ ω, ‖Y_m u.toNNReal ω‖ₑ ^ (2 * q) ∂P = ENNReal.ofReal (φ u) :=
      fun u ↦ by
        have hint_u : Integrable (fun ω ↦ ‖Y_m u.toNNReal ω‖ ^ (2 * q)) P :=
          Integrable.of_bound
            ((Measurable.pow_const (Measurable.norm
              (hYm_joint.comp (measurable_const.prodMk measurable_id)))
              (2 * q)).aestronglyMeasurable) ((2 * R) ^ (2 * q))
            (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (by positivity)]
              exact Real.rpow_le_rpow (norm_nonneg _) (hYm_bdd _ ω) h2q0.le)
        dsimp only [φ]
        rw [ofReal_integral_eq_lintegral_ofReal hint_u (.of_forall fun _ ↦ by positivity)]
        exact lintegral_congr fun ω ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h2q0.le]
    let g : ℝ → Ω → ℝ≥0∞ := fun u ω ↦ F u ω + ENNReal.ofReal (C * ‖Y_m u.toNNReal ω‖)
    have hg_meas : Measurable (Function.uncurry g) := hF_meas.add
      ((((hYm_joint.comp (measurable_real_toNNReal.prodMap measurable_id)).norm).const_mul
        C).ennreal_ofReal)
    have hindist : ∀ i : Fin n,
        stoppedProcess (multiLocalItoIntegral hB (H_diff i)) (τ m) ≡ᵐ[P]
          indepMultiIto hB (H_m i) := fun i ↦ by
      have h1 := hB.stoppedProcess_multiLocalItoIntegral_indist hc (fun j ↦ htail.1 i j) (hτ_stop m)
      have h2 := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc (hHm_bi i)
      filter_upwards [h1, h2] with ω hω1 hω2 u
      exact (hω1 u).trans (hω2 u)
    let C₀ : ℝ := 2 ^ (2 * q - 1) * M₀ +
      diffGronwallConst n q * ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1)) * M_F
    let K₀ : ℝ := diffGronwallConst n q * C ^ (2 * q) *
      ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1))
    have hφ_step : ∀ r ∈ Set.Icc t₀ s, φ r ≤ C₀ + K₀ * ∫ u in t₀..r, φ u := fun r hr ↦ by
      have hr0 : 0 ≤ r := ht₀.trans hr.1
      have hsde_r : ∀ᵐ ω ∂P, ∀ i : Fin n, ‖U_m r.toNNReal ω i‖ₑ ≤
          (∫⁻ u in Set.Ioc t₀ r, g u ω ∂volume) + ‖indepMultiIto hB (H_m i) r.toNNReal ω‖ₑ := by
        filter_upwards [hX.ae_forall_ge_sde hc, hY.ae_forall_ge_sde hc,
          hX.ae_intervalIntegrable (htt₀.trans ht₀s),
          hY.ae_intervalIntegrable (htt₀.trans ht₀s),
          ae_all_iff.mpr htail.2, ae_all_iff.mpr hindist]
          with ω hsdeX hsdeY hintX hintY htail_ω hind_ω i
        by_cases hW : ‖W_full₀ ω‖ ≤ R
        · have hfin : min (r.toNNReal : WithTop ℝ≥0) (τ m ω) ≠ ⊤ :=
            ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
          let v : ℝ≥0 := (min (r.toNNReal : WithTop ℝ≥0) (τ m ω)).untopA
          have htv_nn : t₀.toNNReal ≤ v := (WithTop.le_untopA_iff hfin).mpr
            (le_min (WithTop.coe_le_coe.mpr (Real.toNNReal_mono hr.1)) (hτ_ge m ω))
          have hvr_nn : v ≤ r.toNNReal := (WithTop.untopA_le_iff hfin).mpr (min_le_left _ _)
          have htv : t₀ ≤ (v : ℝ) := by
            simpa [Real.coe_toNNReal t₀ ht₀] using NNReal.coe_le_coe.mpr htv_nn
          have hvr : (v : ℝ) ≤ r := by
            simpa [Real.coe_toNNReal r hr0] using NNReal.coe_le_coe.mpr hvr_nn
          have hUm_eq : U_m r.toNNReal ω i =
              (X (v : ℝ) ω i - X t₀ ω i) - (Y (v : ℝ) ω i - Y t₀ ω i) := by
            rw [hU_eq]
            change (Δ v ω - W_full₀ ω) i = _
            dsimp only [Δ, W_full₀]
            rw [max_eq_right htv]
            simp only [PiLp.sub_apply]; ring
          have hintX_i := intervalIntegrable_coord_of_euclidean hintX i
          have hintY_i := intervalIntegrable_coord_of_euclidean hintY i
          have hintX_t₀v : IntervalIntegrable (fun u ↦ b₁ u (X u ω) i) volume t₀ (v : ℝ) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le htv).mpr
              (hintX_i.1.mono_set (Set.Ioc_subset_Ioc htt₀ (hvr.trans hr.2)))
          have hintX_tt₀ : IntervalIntegrable (fun u ↦ b₁ u (X u ω) i) volume t t₀ :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le htt₀).mpr
              (hintX_i.1.mono_set (Set.Ioc_subset_Ioc_right (htv.trans (hvr.trans hr.2))))
          have hintY_t₀v : IntervalIntegrable (fun u ↦ b₂ u (Y u ω) i) volume t₀ (v : ℝ) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le htv).mpr
              (hintY_i.1.mono_set (Set.Ioc_subset_Ioc htt₀ (hvr.trans hr.2)))
          have hintY_tt₀ : IntervalIntegrable (fun u ↦ b₂ u (Y u ω) i) volume t t₀ :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le htt₀).mpr
              (hintY_i.1.mono_set (Set.Ioc_subset_Ioc_right (htv.trans (hvr.trans hr.2))))
          have hsX_v := hsdeX (v : ℝ) (htt₀.trans htv) i
          have hsX_t₀ := hsdeX t₀ htt₀ i
          have hsY_v := hsdeY (v : ℝ) (htt₀.trans htv) i
          have hsY_t₀ := hsdeY t₀ htt₀ i
          rw [Real.toNNReal_coe] at hsX_v hsY_v
          have hm_eq :
              (multiLocalItoIntegral hB (itoDiffIntegrand t σ₁ X i) v ω -
                multiLocalItoIntegral hB (itoDiffIntegrand t σ₁ X i) t₀.toNNReal ω) -
              (multiLocalItoIntegral hB (itoDiffIntegrand t σ₂ Y i) v ω -
                multiLocalItoIntegral hB (itoDiffIntegrand t σ₂ Y i) t₀.toNNReal ω) =
                indepMultiIto hB (H_m i) r.toNNReal ω := by
            have hmin : min v t₀.toNNReal = t₀.toNNReal := min_eq_right htv_nn
            have hstop_v : stoppedProcess (multiLocalItoIntegral hB (H_diff i)) (τ m)
                r.toNNReal ω = multiLocalItoIntegral hB (H_diff i) v ω := by
              dsimp only [stoppedProcess, v]
            rw [← hmin, ← htail_ω i v, ← hstop_v, hind_ω i r.toNNReal]
          have hU_id : U_m r.toNNReal ω i =
              (∫ u in t₀..(v : ℝ), (b₁ u (X u ω) i - b₂ u (Y u ω) i)) +
                indepMultiIto hB (H_m i) r.toNNReal ω := by
            rw [intervalIntegral.integral_sub hintX_t₀v hintY_t₀v, hUm_eq, hsX_v, hsX_t₀,
              hsY_v, hsY_t₀, ← intervalIntegral.integral_add_adjacent_intervals hintX_tt₀ hintX_t₀v,
              ← intervalIntegral.integral_add_adjacent_intervals hintY_tt₀ hintY_t₀v, ← hm_eq]
            ring
          rw [hU_id]
          refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [intervalIntegral.integral_of_le htv]
          refine (eNorm_integral_le_lintegral_eNorm _).trans
            ((lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
              (.of_forall fun u hu ↦ ?_))).trans
              (lintegral_mono_set (Set.Ioc_subset_Ioc_right hvr)))
          have hu0 : 0 ≤ u := ht₀.trans hu.1.le
          have hus : u ∈ Set.Ioc t₀ s := ⟨hu.1, hu.2.trans (hvr.trans hr.2)⟩
          have huv : u.toNNReal ≤ v := by
            simpa [Real.toNNReal_coe] using Real.toNNReal_mono hu.2
          have hu_tau : (u.toNNReal : WithTop ℝ≥0) ≤ τ m ω :=
            (WithTop.coe_le_coe.mpr huv).trans
              (((WithTop.le_untopA_iff hfin).mp le_rfl).trans (min_le_right _ _))
          have hYm_u : Y_m u.toNNReal ω = X u ω - Y u ω := by
            dsimp only [Y_m]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hW h, stoppedProcess_eq_of_le hu_tau]
            simp [Δ, Real.coe_toNNReal u hu0, max_eq_right hu.1.le]
          have h1 : ‖(b₁ u (X u ω) - b₂ u (X u ω)) i‖ₑ ≤ F u ω :=
            (eNorm_le_iff_norm_le.mpr (PiLp.norm_apply_le _ i)).trans (hF_bdd u hus ω).1
          have h2 : ‖(b₂ u (X u ω) - b₂ u (Y u ω)) i‖ₑ ≤
              ENNReal.ofReal (C * ‖Y_m u.toNNReal ω‖) := by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal ((PiLp.norm_apply_le _ i).trans
              (((le_add_of_nonneg_right (norm_nonneg _)).trans
                (hLip u hus (X u ω) (Y u ω))).trans_eq (by rw [hYm_u])))
          have hsplit_b : b₁ u (X u ω) i - b₂ u (Y u ω) i =
              (b₁ u (X u ω) - b₂ u (X u ω)) i + (b₂ u (X u ω) - b₂ u (Y u ω)) i := by
            simp only [PiLp.sub_apply]; ring
          rw [hsplit_b]
          exact (eNorm_add_le _ _).trans (add_le_add h1 h2)
        · have hU0 : U_m r.toNNReal ω = 0 := by simp [U_m, Y_m, W₀, hW]
          simp [hU0]
      have hH0 : ∀ᵐ ω ∂P, ∀ i j : Fin n, ∀ u ∈ Set.Ioo 0 r.toNNReal,
          (u : ℝ) ≤ t₀ → H_m i j u ω = 0 :=
        .of_forall fun ω i j u _ htu ↦ by
          simp only [H_m, H_diff, Pi.sub_apply, tailItoIntegrand_apply, not_lt.mpr htu,
            ↓reduceIte, sub_self]
          split_ifs <;> rfl
      have hH_le : ∀ᵐ ω ∂P, ∀ i : Fin n, ∀ u ∈ Set.Ioo 0 r.toNNReal, t₀ < (u : ℝ) →
          ENNReal.ofReal (∑ j : Fin n, (H_m i j u ω) ^ 2) ≤ g (u : ℝ) ω ^ 2 :=
        .of_forall fun ω i u hu htu ↦ by
          by_cases hW : ‖W_full₀ ω‖ ≤ R
          · by_cases htau : (u : WithTop ℝ≥0) ≤ τ m ω
            · have hur : (u : ℝ) < r := by
                simpa [Real.coe_toNNReal r hr0] using NNReal.coe_lt_coe.mpr hu.2
              have hus : (u : ℝ) ∈ Set.Ioc t₀ s := ⟨htu, hur.le.trans hr.2⟩
              have htu_t : t < (u : ℝ) := htt₀.trans_lt htu
              have hYm_u : Y_m (u : ℝ).toNNReal ω = X (u : ℝ) ω - Y (u : ℝ) ω := by
                dsimp only [Y_m]
                rw [Real.toNNReal_coe, ite_eq_left_iff.mpr fun h ↦ absurd hW h,
                  stoppedProcess_eq_of_le htau]
                simp [Δ, max_eq_right htu.le]
              let M₁ := σ₁ (u : ℝ) (X (u : ℝ) ω) - σ₂ (u : ℝ) (X (u : ℝ) ω)
              let M₂ := σ₂ (u : ℝ) (X (u : ℝ) ω) - σ₂ (u : ℝ) (Y (u : ℝ) ω)
              let v₁ := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ M₁ i j)
              let v₂ := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ M₂ i j)
              have hsum_eq : ∑ j : Fin n, (H_m i j u ω) ^ 2 = ‖v₁ + v₂‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hj : H_m i j u ω = M₁ i j + M₂ i j := by
                  simp only [H_m, htau, ↓reduceIte, H_diff, Pi.sub_apply, tailItoIntegrand_apply,
                    htu, itoDiffIntegrand_apply, htu_t, M₁, M₂, Matrix.sub_apply]
                  ring
                rw [hj, PiLp.add_apply, Real.norm_eq_abs, sq_abs]; rfl
              have hv₁_en : ‖v₁‖ₑ ≤ F (u : ℝ) ω :=
                (eNorm_le_iff_norm_le.mpr (l2Row_norm_le M₁ i)).trans (hF_bdd (u : ℝ) hus ω).2
              have hv₂_en : ‖v₂‖ₑ ≤ ENNReal.ofReal (C * ‖Y_m (u : ℝ).toNNReal ω‖) := by
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal ((l2Row_norm_le M₂ i).trans
                  (((le_add_of_nonneg_left (norm_nonneg _)).trans
                    (hLip (u : ℝ) hus (X (u : ℝ) ω) (Y (u : ℝ) ω))).trans_eq (by rw [hYm_u])))
              rw [hsum_eq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
              exact pow_le_pow_left' ((eNorm_add_le v₁ v₂).trans (add_le_add hv₁_en hv₂_en)) 2
            · have hzero : ∀ j : Fin n, H_m i j u ω = 0 := fun j ↦ by
                dsimp only [H_m]; exact ite_eq_right_iff.mpr fun h ↦ absurd h htau
              simp [hzero]
          · have hnot : ¬ ((u : WithTop ℝ≥0) ≤ τ m ω) := by
              rw [hτ_off m ω hW, WithTop.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal t₀ ht₀]
              exact not_le.mpr htu
            have hzero : ∀ j : Fin n, H_m i j u ω = 0 := fun j ↦ by
              dsimp only [H_m]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
            simp [hzero]
      have hU_rpow := lintegral_enorm_zero_init_sde_rpow_le hB hc ht₀ hr.1 hq
        ((hU_adap r.toNNReal).mono (ℱ.le r.toNNReal) le_rfl) hHm_bi hg_meas hsde_r hH0 hH_le
      have hg_bound : ∀ u, ∫⁻ ω, g u ω ^ (2 * q) ∂P ≤
          ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
            ((∫⁻ ω, F u ω ^ (2 * q) ∂P) + ENNReal.ofReal (C ^ (2 * q) * φ u)) := fun u ↦ by
        have hgu_le : ∀ ω, g u ω ^ (2 * q) ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
            (F u ω ^ (2 * q) +
              ENNReal.ofReal (C ^ (2 * q)) * ‖Y_m u.toNNReal ω‖ₑ ^ (2 * q)) := fun ω ↦ by
          refine (ennreal_add_rpow_le _ _ h2q1).trans ?_
          gcongr
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le (norm_nonneg _)) h2q0.le,
            Real.mul_rpow hC.le (norm_nonneg _), ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h2q0.le, ofReal_norm]
        have hFu_meas : Measurable (fun ω ↦ F u ω ^ (2 * q)) :=
          (hF_meas.comp (measurable_const.prodMk measurable_id)).pow_const (2 * q)
        calc
          ∫⁻ ω, g u ω ^ (2 * q) ∂P
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
                ((∫⁻ ω, F u ω ^ (2 * q) ∂P) +
                  ENNReal.ofReal (C ^ (2 * q)) * ∫⁻ ω, ‖Y_m u.toNNReal ω‖ₑ ^ (2 * q) ∂P) := by
              refine (lintegral_mono hgu_le).trans ?_
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_add_left hFu_meas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
                ((∫⁻ ω, F u ω ^ (2 * q) ∂P) + ENNReal.ofReal (C ^ (2 * q) * φ u)) := by
              rw [hφ_eq u, ← ENNReal.ofReal_mul (by positivity)]
      have hJ_le : (∫⁻ u in Set.Ioc t₀ r, (∫⁻ ω, g u ω ^ (2 * q) ∂P) ∂volume) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1) *
            (M_F + C ^ (2 * q) * ∫ u in t₀..r, φ u)) := by
        have hF_int_meas : Measurable (fun u ↦ ∫⁻ ω, F u ω ^ (2 * q) ∂P) :=
          (hF_meas.pow_const (2 * q)).lintegral_prod_right'
        have hF_tr_le : ∫⁻ u in Set.Ioc t₀ r, (∫⁻ ω, F u ω ^ (2 * q) ∂P) ∂volume ≤
            ENNReal.ofReal M_F := (lintegral_mono_set (Set.Ioc_subset_Ioc_right hr.2)).trans hM_F
        have hφ_tr : IntegrableOn φ (Set.Ioc t₀ r) volume :=
          hφ_int.1.mono_set (Set.Ioc_subset_Ioc_right hr.2)
        have hφ_int_eq :
            ∫⁻ u in Set.Ioc t₀ r, ENNReal.ofReal (C ^ (2 * q) * φ u) ∂volume =
              ENNReal.ofReal (C ^ (2 * q) * ∫ u in t₀..r, φ u) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hφ_tr.const_mul _)
            (.of_forall fun _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)),
            integral_const_mul, intervalIntegral.integral_of_le hr.1]
        have hint_nn : 0 ≤ C ^ (2 * q) * ∫ u in t₀..r, φ u :=
          mul_nonneg (by positivity)
            (intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
        calc
          ∫⁻ u in Set.Ioc t₀ r, (∫⁻ ω, g u ω ^ (2 * q) ∂P) ∂volume
            ≤ ∫⁻ u in Set.Ioc t₀ r, ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
                ((∫⁻ ω, F u ω ^ (2 * q) ∂P) + ENNReal.ofReal (C ^ (2 * q) * φ u)) ∂volume :=
              lintegral_mono hg_bound
          _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
                ((∫⁻ u in Set.Ioc t₀ r, (∫⁻ ω, F u ω ^ (2 * q) ∂P) ∂volume) +
                  ENNReal.ofReal (C ^ (2 * q) * ∫ u in t₀..r, φ u)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hF_int_meas,
                hφ_int_eq]
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
                (ENNReal.ofReal M_F + ENNReal.ofReal (C ^ (2 * q) * ∫ u in t₀..r, φ u)) := by
              gcongr
          _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1) *
                (M_F + C ^ (2 * q) * ∫ u in t₀..r, φ u)) := by
              rw [← ENNReal.ofReal_add hMF_nn hint_nn, ← ENNReal.ofReal_mul (by positivity)]
      have hW₀_bound : ∫⁻ ω, ‖W₀ ω‖ₑ ^ (2 * q) ∂P ≤ ENNReal.ofReal M₀ := by
        refine (lintegral_mono fun ω ↦ ?_).trans hM₀
        have hle : ‖W₀ ω‖ₑ ≤ ‖X t₀ ω - Y t₀ ω‖ₑ := by dsimp only [W₀]; split_ifs <;> simp [W_full₀]
        exact ENNReal.rpow_le_rpow hle h2q0.le
      have hYm_r_le : ∫⁻ ω, ‖Y_m r.toNNReal ω‖ₑ ^ (2 * q) ∂P ≤
          ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
            (ENNReal.ofReal M₀ + ∫⁻ ω, ‖U_m r.toNNReal ω‖ₑ ^ (2 * q) ∂P) := by
        have hpt : ∀ ω, ‖Y_m r.toNNReal ω‖ₑ ^ (2 * q) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
              (‖W₀ ω‖ₑ ^ (2 * q) + ‖U_m r.toNNReal ω‖ₑ ^ (2 * q)) := fun ω ↦ by
          have htri : ‖Y_m r.toNNReal ω‖ₑ ≤ ‖W₀ ω‖ₑ + ‖U_m r.toNNReal ω‖ₑ := by
            rw [show Y_m r.toNNReal ω = W₀ ω + U_m r.toNNReal ω by simp [U_m]]
            exact eNorm_add_le _ _
          exact (ENNReal.rpow_le_rpow htri h2q0.le).trans (ennreal_add_rpow_le _ _ h2q1)
        calc
          ∫⁻ ω, ‖Y_m r.toNNReal ω‖ₑ ^ (2 * q) ∂P
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
                ((∫⁻ ω, ‖W₀ ω‖ₑ ^ (2 * q) ∂P) + ∫⁻ ω, ‖U_m r.toNNReal ω‖ₑ ^ (2 * q) ∂P) := by
              refine (lintegral_mono hpt).trans ?_
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_add_left ((hW₀_meas.eNorm).pow_const _)]
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
                (ENNReal.ofReal M₀ + ∫⁻ ω, ‖U_m r.toNNReal ω‖ₑ ^ (2 * q) ∂P) := by gcongr
      have hdt_r_nn : 0 ≤ (r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1) :=
        add_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.1) _)
          (Real.rpow_nonneg (sub_nonneg.mpr hr.1) _)
      have hint_phi_nn : 0 ≤ ∫ u in t₀..r, φ u :=
        intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
      have h1_nn : 0 ≤ (max (n : ℝ) 1) ^ q * (2 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) *
          ((r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (by linarith [bdgConst_nonneg (2 * q)])) hdt_r_nn
      have h2_nn : 0 ≤ (2 : ℝ) ^ (2 * q - 1) * (M_F + C ^ (2 * q) * ∫ u in t₀..r, φ u) :=
        mul_nonneg (by positivity) (add_nonneg hMF_nn (mul_nonneg (by positivity) hint_phi_nn))
      have hU_mul : ∫⁻ ω, ‖U_m r.toNNReal ω‖ₑ ^ (2 * q) ∂P ≤
          ENNReal.ofReal ((max (n : ℝ) 1) ^ q * (2 : ℝ) ^ (2 * q - 1) *
            (1 + bdgConst (2 * q)) * ((r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1)) *
            ((2 : ℝ) ^ (2 * q - 1) * (M_F + C ^ (2 * q) * ∫ u in t₀..r, φ u))) :=
        (hU_rpow.trans (mul_le_mul_of_nonneg_left hJ_le zero_le)).trans_eq
          (ENNReal.ofReal_mul h1_nn).symm
      have hrhs_eq :
          (2 : ℝ) ^ (2 * q - 1) * (M₀ + (max (n : ℝ) 1) ^ q * (2 : ℝ) ^ (2 * q - 1) *
              (1 + bdgConst (2 * q)) * ((r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1)) *
              ((2 : ℝ) ^ (2 * q - 1) * (M_F + C ^ (2 * q) * ∫ u in t₀..r, φ u))) =
            2 ^ (2 * q - 1) * M₀ +
              diffGronwallConst n q * ((r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1)) *
                (M_F + C ^ (2 * q) * ∫ u in t₀..r, φ u) := by
        have hpow4 : (2 : ℝ) ^ (2 * q - 1) * (2 : ℝ) ^ (2 * q - 1) = (4 : ℝ) ^ (2 * q - 1) := by
          rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
        rw [diffGronwallConst_def, actionGronwallConst_def]
        calc
          (2 : ℝ) ^ (2 * q - 1) * (M₀ + (max (n : ℝ) 1) ^ q * (2 : ℝ) ^ (2 * q - 1) *
              (1 + bdgConst (2 * q)) * ((r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1)) *
              ((2 : ℝ) ^ (2 * q - 1) * (M_F + C ^ (2 * q) * ∫ u in t₀..r, φ u)))
            = (2 : ℝ) ^ (2 * q - 1) * M₀ + (2 : ℝ) ^ (2 * q - 1) *
                ((max (n : ℝ) 1) ^ q * ((2 : ℝ) ^ (2 * q - 1) * (2 : ℝ) ^ (2 * q - 1)) *
                  (1 + bdgConst (2 * q))) * ((r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1)) *
                (M_F + C ^ (2 * q) * ∫ u in t₀..r, φ u) := by ring
          _ = _ := by rw [hpow4]
      have hφ_r_enn : ENNReal.ofReal (φ r) ≤
          ENNReal.ofReal (2 ^ (2 * q - 1) * M₀ +
            diffGronwallConst n q * ((r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1)) *
              (M_F + C ^ (2 * q) * ∫ u in t₀..r, φ u)) := by
        rw [← hφ_eq r]
        calc
          ∫⁻ ω, ‖Y_m r.toNNReal ω‖ₑ ^ (2 * q) ∂P
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
                (ENNReal.ofReal M₀ + ∫⁻ ω, ‖U_m r.toNNReal ω‖ₑ ^ (2 * q) ∂P) := hYm_r_le
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
                (ENNReal.ofReal M₀ + ENNReal.ofReal ((max (n : ℝ) 1) ^ q *
                  (2 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) *
                  ((r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1)) *
                  ((2 : ℝ) ^ (2 * q - 1) * (M_F + C ^ (2 * q) * ∫ u in t₀..r, φ u)))) := by
              gcongr
          _ = ENNReal.ofReal (2 ^ (2 * q - 1) * M₀ +
                diffGronwallConst n q * ((r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1)) *
                  (M_F + C ^ (2 * q) * ∫ u in t₀..r, φ u)) := by
              rw [← ENNReal.ofReal_add hM₀_nn (mul_nonneg h1_nn h2_nn),
                ← ENNReal.ofReal_mul (by positivity), hrhs_eq]
      have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (by positivity) hM₀_nn)
        (mul_nonneg (mul_nonneg (diffGronwallConst_pos hq).le hdt_r_nn)
          (add_nonneg hMF_nn (mul_nonneg (by positivity) hint_phi_nn))))).mp hφ_r_enn
      have hker_le : (r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1) ≤
          (s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1) :=
        add_le_add
          (Real.rpow_le_rpow (sub_nonneg.mpr hr.1) (sub_le_sub_right hr.2 t₀) (by linarith))
          (Real.rpow_le_rpow (sub_nonneg.mpr hr.1) (sub_le_sub_right hr.2 t₀) (by linarith))
      have h1_le : diffGronwallConst n q * ((r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1)) * M_F ≤
          diffGronwallConst n q * ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1)) * M_F :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hker_le
          (diffGronwallConst_pos hq).le) hMF_nn
      have h2_le : diffGronwallConst n q * ((r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1)) *
            (C ^ (2 * q) * ∫ u in t₀..r, φ u) ≤ K₀ * ∫ u in t₀..r, φ u := by
        dsimp only [K₀]
        rw [show diffGronwallConst n q * ((r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1)) *
            (C ^ (2 * q) * ∫ u in t₀..r, φ u) = (diffGronwallConst n q * C ^ (2 * q) *
              ((r - t₀) ^ (2 * q - 1) + (r - t₀) ^ (q - 1))) * ∫ u in t₀..r, φ u by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hker_le (mul_nonneg (diffGronwallConst_pos hq).le
            (by positivity))) hint_phi_nn
      dsimp only [C₀]; linarith
    have hK₀_nn : 0 ≤ K₀ := mul_nonneg (mul_nonneg (diffGronwallConst_pos hq).le (by positivity))
      (add_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht₀s) _)
        (Real.rpow_nonneg (sub_nonneg.mpr ht₀s) _))
    have hgron := le_mul_exp_of_le_add_mul_integral_of_intervalIntegrable ht₀s hφ_int hK₀_nn
      hφ_step s ⟨ht₀s, le_rfl⟩
    have hexp_eq : K₀ * (s - t₀) =
        diffGronwallConst n q * C ^ (2 * q) * ((s - t₀) ^ q + 1) * (s - t₀) ^ q := by
      dsimp only [K₀]; rw [mul_assoc, rpow_two_mul_sub_one_add_mul (sub_nonneg.mpr ht₀s) hq,
        ← mul_assoc]
    have hφ_s : φ s ≤ RHS := by rw [hexp_eq] at hgron; exact hgron
    change ∫⁻ ω, ‖Y_m s.toNNReal ω‖ₑ ^ (2 * q) ∂P ≤ ENNReal.ofReal RHS
    rw [hφ_eq s]
    exact ENNReal.ofReal_le_ofReal hφ_s
  let f_seq : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
    ‖if ‖W_full₀ ω‖ ≤ (m : ℝ) + 1 then stoppedProcess Δ (τ m) s.toNNReal ω else 0‖ₑ ^ (2 * q)
  have hf_meas : ∀ m : ℕ, AEMeasurable (f_seq m) P := fun m ↦ by
    have hU_s : Measurable (stoppedProcess Δ_shift (τ m) s.toNNReal) :=
      (((hΔ_shift_adap.stronglyAdapted.isStronglyProgressive_of_continuous
        hΔ_shift_cont).stoppedProcess (hτ_stop m)).stronglyAdapted.adapted s.toNNReal).mono
          (ℱ.le _) le_rfl
    have hW_m : Measurable (fun ω ↦ if ‖W_full₀ ω‖ ≤ (m : ℝ) + 1 then W_full₀ ω else 0) :=
      Measurable.ite (measurableSet_le (continuous_norm.measurable.comp
        (hW_full₀_meas_t₀.mono (ℱ.le _) le_rfl)) measurable_const)
        (hW_full₀_meas_t₀.mono (ℱ.le _) le_rfl) measurable_const
    have heq : (fun ω ↦ if ‖W_full₀ ω‖ ≤ (m : ℝ) + 1
          then stoppedProcess Δ (τ m) s.toNNReal ω else 0) =
        fun ω ↦ stoppedProcess Δ_shift (τ m) s.toNNReal ω +
          (if ‖W_full₀ ω‖ ≤ (m : ℝ) + 1 then W_full₀ ω else 0) := by
      have hfull := congrFun (stopped_diff_ite_eq (hτ_off m) hΔ_init) s.toNNReal
      funext ω
      have hω := congrFun hfull ω
      exact eq_add_of_sub_eq hω
    have hf_eq : f_seq m = fun ω ↦ ‖stoppedProcess Δ_shift (τ m) s.toNNReal ω +
        (if ‖W_full₀ ω‖ ≤ (m : ℝ) + 1 then W_full₀ ω else 0)‖ₑ ^ (2 * q) :=
      funext fun ω ↦ by dsimp only [f_seq]; rw [congrFun heq ω]
    rw [hf_eq]
    exact ((hU_s.add hW_m).eNorm.pow_const (2 * q)).aemeasurable
  have hae_lim : ∀ᵐ ω ∂P, ‖X s ω - Y s ω‖ₑ ^ (2 * q) ≤ liminf (fun m ↦ f_seq m ω) atTop := by
    filter_upwards [hτ_loc.tendsto_top] with ω hloc_top
    obtain ⟨m₀, hm₀⟩ := (hloc_top.eventually
      (eventually_gt_nhds (WithTop.coe_lt_top s.toNNReal))).exists_forall_of_atTop
    obtain ⟨m₁, hm₁⟩ := exists_nat_ge ‖W_full₀ ω‖
    obtain ⟨M, hM⟩ := (isCompact_Icc.image (hZ_cont ω)).bddAbove
    obtain ⟨m₂, hm₂⟩ := exists_nat_gt M
    have hev : ∀ᶠ m in atTop, f_seq m ω = ‖X s ω - Y s ω‖ₑ ^ (2 * q) := by
      refine eventually_atTop.mpr ⟨max m₀ (max m₁ m₂), fun m hm ↦ ?_⟩
      have hm_m₀ : m₀ ≤ m := (le_max_left _ _).trans hm
      have hm_m₁ : m₁ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
      have hm_m₂ : m₂ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
      have hW_le : ‖W_full₀ ω‖ ≤ (m : ℝ) + 1 := by
        have : (m₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_m₁
        linarith
      have hnot_hit : ¬ (τ_hit m ω ≤ s.toNNReal) := by
        rw [isClosed_Ici.hittingAfter_le_iff (hZ_cont ω)]
        rintro ⟨u, hu_mem, hu_ge⟩
        have hu_le_M : Z_shift u ω ≤ M := hM ⟨u, ⟨zero_le, hu_mem.2⟩, rfl⟩
        have : (m₂ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_m₂
        linarith [Set.mem_Ici.mp hu_ge]
      push Not at hnot_hit
      have hτ_gt : (s.toNNReal : WithTop ℝ≥0) ≤ τ m ω := by
        refine le_min (le_max_of_le_right (le_min (hm₀ m hm_m₀).le hnot_hit.le)) ?_
        dsimp only [σ_E]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hW_le h]; exact le_top
      dsimp only [f_seq]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hW_le h, stoppedProcess_eq_of_le hτ_gt]
      simp [Δ, Real.coe_toNNReal s hs0, max_eq_right ht₀s]
    rw [liminf_congr hev, liminf_const]
  calc
    ∫⁻ ω, ‖X s ω - Y s ω‖ₑ ^ (2 * q) ∂P
      ≤ ∫⁻ ω, liminf (fun m ↦ f_seq m ω) atTop ∂P := lintegral_mono_ae hae_lim
    _ ≤ liminf (fun m ↦ ∫⁻ ω, f_seq m ω ∂P) atTop := lintegral_liminf_le' hf_meas
    _ ≤ ENNReal.ofReal RHS := liminf_le_of_frequently_le' (Frequently.of_forall hm_bound)

end TwoSDEDiffGronwall

/-! ### 3. Pathwise Uniqueness & Short-Horizon `PosSemidef` Coincidence -/

section PathwiseUniqueness

private lemma eq_on_Icc_of_continuousOn_of_rat {E : Type*} [TopologicalSpace E] [T2Space E]
    {t T : ℝ} {f g : ℝ → E} (hf : ContinuousOn f (Set.Icc t T)) (hg : ContinuousOn g (Set.Icc t T))
    (ht : f t = g t) (hq : ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo t T → f q = g q) :
    ∀ s ∈ Set.Icc t T, f s = g s := by
  intro s hs
  rcases hs.1.eq_or_lt with rfl | hts
  · exact ht
  · have hseq : ∀ k : ℕ, ∃ q : ℚ, max t (s - 1 / ((k : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < s :=
      fun k ↦ exists_rat_btwn (max_lt hts (sub_lt_self s (by positivity)))
    choose q hq_bounds using hseq
    have hq_Ioo : ∀ k, (q k : ℝ) ∈ Set.Ioo t T := fun k ↦
      ⟨(le_max_left _ _).trans_lt (hq_bounds k).1, (hq_bounds k).2.trans_le hs.2⟩
    have hq_tendsto : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 s) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun k ↦ le_of_lt ((le_max_right _ _).trans_lt (hq_bounds k).1))
        (fun k ↦ le_of_lt (hq_bounds k).2)
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hq_nhds : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝[Set.Icc t T] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tendsto
        (Filter.Eventually.of_forall fun k ↦ Set.Ioo_subset_Icc_self (hq_Ioo k))
    have hfeq : f ∘ (fun k ↦ (q k : ℝ)) = g ∘ (fun k ↦ (q k : ℝ)) :=
      funext fun k ↦ hq (q k) (hq_Ioo k)
    have h1 := (hf s hs).tendsto.comp hq_nhds
    have h2 := (hg s hs).tendsto.comp hq_nhds
    rw [← hfeq] at h2
    exact tendsto_nhds_unique h1 h2

/-- **Local-in-time pathwise uniqueness**: if two strong Itô SDE solutions `X` and `Y` agree
almost surely at time `t`, their drift and diffusion coefficients coincide on `(t, T) × ℝⁿ`,
and `(b₂, σ₂)` is state-`C`-Lipschitz on `(t, T]`, then `X` and `Y` are pathwise equal on
`[t, T]` almost surely. -/
theorem ae_eq_on_Icc_of_coeff_eq_on_Ioo
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {t T : ℝ} (htT : t ≤ T)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₁ σ₂ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X Y : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x₁ b₁ σ₁ X)
    (hY : IsStrongItoSDESolution hB t x₂ b₂ σ₂ Y)
    (hb_eq : ∀ u ∈ Set.Ioo t T, ∀ y, b₁ u y = b₂ u y)
    (hσ_eq : ∀ u ∈ Set.Ioo t T, ∀ y, σ₁ u y = σ₂ u y)
    {C : ℝ} (hC : 0 < C)
    (hLip : ∀ u ∈ Set.Ioc t T, ∀ y₁ y₂,
      ‖b₂ u y₁ - b₂ u y₂‖ + ‖σ₂ u y₁ - σ₂ u y₂‖ ≤ C * ‖y₁ - y₂‖)
    (hinit : X t =ᵐ[P] Y t) :
    ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t T, X s ω = Y s ω := by
  rcases htT.eq_or_lt with rfl | hlt
  · filter_upwards [hinit] with ω hω s hs
    rw [Set.Icc_self, Set.mem_singleton_iff] at hs
    subst hs; exact hω
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo t T → X q ω = Y q ω := by
    refine ae_all_iff.mpr fun q ↦ ?_
    by_cases hq : (q : ℝ) ∈ Set.Ioo t T
    · have hM₀ : ∫⁻ ω, ‖X t ω - Y t ω‖ₑ ^ (2 * (1 : ℝ)) ∂P ≤ ENNReal.ofReal 0 := by
        have hzero : (fun ω ↦ ‖X t ω - Y t ω‖ₑ ^ (2 * (1 : ℝ))) =ᵐ[P] 0 := by
          filter_upwards [hinit] with ω hω; simp [hω]
        rw [lintegral_congr_ae hzero]; simp
      have hbd := lintegral_enorm_sde_diff_rpow_le hB hc le_rfl hq.1.le hX hY hC
        (fun u hu y₁ y₂ ↦ hLip u ⟨hu.1, hu.2.trans hq.2.le⟩ y₁ y₂)
        (q := 1) (M₀ := 0) (M_F := 0) le_rfl le_rfl le_rfl hM₀ (F := 0) measurable_const
        (fun u hu ω ↦ by
          have hu_oo : u ∈ Set.Ioo t T := ⟨hu.1, hu.2.trans_lt hq.2⟩
          simp [hb_eq u hu_oo (X u ω), hσ_eq u hu_oo (X u ω)])
        (by simp)
      simp only [mul_zero, add_zero, zero_mul, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hbd
      have hm : Measurable (fun ω ↦ ‖X q ω - Y q ω‖ₑ ^ (2 * (1 : ℝ))) :=
        ((hX.measurable_of_ge hq.1.le).sub (hY.measurable_of_ge hq.1.le)).eNorm.pow_const _
      filter_upwards [(lintegral_eq_zero_iff hm).mp hbd] with ω hω _
      have hsq : ‖X (q : ℝ) ω - Y (q : ℝ) ω‖ₑ = 0 := by simpa [ENNReal.rpow_eq_zero_iff] using hω
      exact sub_eq_zero.mp (eNorm_eq_zero.mp hsq)
    · exact .of_forall fun ω hmem ↦ (hq hmem).elim
  filter_upwards [hinit, hrat] with ω hω_init hω_rat
  exact eq_on_Icc_of_continuousOn_of_rat
    ((hX.continuousOn ω).mono Set.Icc_subset_Ici_self)
    ((hY.continuousOn ω).mono Set.Icc_subset_Ici_self) hω_init hω_rat

/-- **Global pathwise uniqueness on `[t, ∞)`**: two strong Itô SDE solutions with the same
globally state-`C`-Lipschitz coefficients `(b, σ)` and a.s. equal initial values at `t` agree
simultaneously at all `s ≥ t` almost surely. -/
theorem ae_forall_ge_eq_of_isStrongItoSDESolution
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {t : ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X Y : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x₁ b σ X)
    (hY : IsStrongItoSDESolution hB t x₂ b σ Y)
    {C : ℝ} (hC : 0 < C)
    (hLip : ∀ u y₁ y₂, ‖b u y₁ - b u y₂‖ + ‖σ u y₁ - σ u y₂‖ ≤ C * ‖y₁ - y₂‖)
    (hinit : X t =ᵐ[P] Y t) :
    ∀ᵐ ω ∂P, ∀ s ≥ t, X s ω = Y s ω := by
  have hN : ∀ N : ℕ, ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t (t + (N : ℝ)), X s ω = Y s ω := fun N ↦
    ae_eq_on_Icc_of_coeff_eq_on_Ioo hB hc (by linarith [Nat.cast_nonneg (α := ℝ) N]) hX hY
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hC (fun u _ y₁ y₂ ↦ hLip u y₁ y₂) hinit
  filter_upwards [ae_all_iff.mpr hN] with ω hω s hs
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (s - t)
  exact hω N s ⟨hs, by linarith⟩

/-- For any positive semidefinite diffusion matrix `σ u y a`, the CFC square root of
`actionDiffCov σ u y a = σ u y a * (σ u y a)ᵀ` recovers `σ u y a`. -/
theorem cfc_sqrt_actionDiffCov_of_posSemidef {n : ℕ} {A : Type*}
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    {u : ℝ} {y : EuclideanSpace ℝ (Fin n)} {a : A}
    (hpsd : (σ u y a).PosSemidef) :
    CFC.sqrt (actionDiffCov σ u y a) = σ u y a := by
  have hsymm : (σ u y a)ᵀ = σ u y a := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hpsd.isHermitian.eq
  rw [actionDiffCov_def, hsymm]
  exact CFC.sqrt_mul_self (σ u y a) hpsd.nonneg

/-- **Short-horizon pathwise coincidence under `PosSemidef` diffusion**: on `[t, t + h]`
(`h ≥ 0`), any strong solution `X_mod` to the `(h, a)`-persistent policy-averaged SDE coincides
almost surely with any strong solution `X_a` to the fixed-action SDE `(b · · a, σ · · a)`
whenever `σ u y a` is positive semidefinite on `[t, t + h)`, `(b · · a, σ · · a)` is
state-`C`-Lipschitz on `(t, t + h]`, and `X_mod t =ᵐ[P] X_a t`. -/
theorem ae_eq_on_Icc_persistentMod_of_posSemidef
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    {t h : ℝ} (hh : 0 ≤ h) (a : A)
    (hpsd : ∀ u ∈ Set.Ico t (t + h), ∀ y, (σ u y a).PosSemidef)
    {C : ℝ} (hC : 0 < C)
    (hLip : ∀ u ∈ Set.Ioc t (t + h), ∀ y₁ y₂,
      ‖b u y₁ a - b u y₂ a‖ + ‖σ u y₁ a - σ u y₂ a‖ ≤ C * ‖y₁ - y₂‖)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {X_mod X_a : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_mod : IsStrongItoSDESolution hB t x₁
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) X_mod)
    (hX_a : IsStrongItoSDESolution hB t x₂ (fun u y ↦ b u y a) (fun u y ↦ σ u y a) X_a)
    (hinit : X_mod t =ᵐ[P] X_a t) :
    ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t (t + h), X_mod s ω = X_a s ω := by
  refine ae_eq_on_Icc_of_coeff_eq_on_Ioo hB hc (le_add_of_nonneg_right hh) hX_mod hX_a
    (fun u hu y ↦ avgDrift_persistentMod_of_mem_Ico b π a (Set.Ioo_subset_Ico_self hu) y)
    (fun u hu y ↦ ?_) hC hLip hinit
  have hu_co : u ∈ Set.Ico t (t + h) := Set.Ioo_subset_Ico_self hu
  rw [avgDiffusion_persistentMod_of_mem_Ico σ π a hu_co y]
  exact cfc_sqrt_actionDiffCov_of_posSemidef σ (hpsd u hu_co y)

end PathwiseUniqueness

end Papers.arxiv_2410_11022
