module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olena Melnikov, Johannes Milz, "Convergence
   Rates for Ensemble-Based Solutions to Optimal Control of Uncertain Dynamical Systems",
   arXiv:2407.18182 (v2), https://arxiv.org/abs/2407.18182v2, DOI:
   https://doi.org/10.1137/24m1693076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalCovering
public import PaperLib.Optimization.VariationalAnalysis.CompositeProximal
public import Papers.arxiv_2407_18182.StateAdjoint

import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Vector-Valued Sobolev Carriers $W_1^2$ and $W_1^\infty$ on $(0, 1)$

Canonical vector-valued Sobolev carriers $W_1^2(0, 1; \mathbb{R}^d)$ and
$W_1^\infty(0, 1; \mathbb{R}^d)$, continuous embedding $W_1^\infty \hookrightarrow W_1^2$ and
inclusion of the closed $W_1^\infty$-ball into `MeasureTheory.w12BallInL2`, canonical lift
of absolutely continuous curves with essentially bounded weak derivatives, and explicit gradient
stability radius constants for Melnikov and Milz (`arXiv:2407.18182v2`, Section 4), formalized
under standard Lean axioms. State, adjoint, and gradient $W_1^\infty$ estimates and relative
Gâteaux calculus are built in `Papers.arxiv_2407_18182.GradientRegularity`.

## Main declarations

- Vector Sobolev carriers & embeddings: `ControlSobolev2`, `VectorLpInfty`, `VectorSobolevInfty`,
  `w1InftyNorm`, `sobolevInftyToSobolev2`, `sobolevInftyToControl`, `w1InftyClosedBall`,
  `convex_w1InftyClosedBall`, `w1InftyClosedBall_subset_w12BallInL2`, `sobolevInftyOfAC`,
  `sobolevInftyOfCurve`, `exists_sobolevInfty_of_absolutelyContinuousOnInterval`.
- Explicit radius constants: `gradRadiusBase`, `gradDerivRadius`, `gradSobolevRadius`,
  `gradRadiusBase_pos`, `gradDerivRadius_pos`, `gradSobolevRadius_pos`.

## Source correspondence

Anchored to `EnsembleControl-arXiv-v2.tex` (`arXiv:2407.18182v2`),
Sections 2 & 4.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_18182

/-! ### 1. Vector-Valued Sobolev Spaces $W_1^2$ and $W_1^\infty$ -/

section VectorSobolevSpaces

private lemma volume_restrict_Ioo_univ : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num

private instance instIsProbabilityMeasureRestrictIoo :
    IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨volume_restrict_Ioo_univ⟩

private lemma ae_restrict_Ioo_neBot : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot :=
  ae_neBot.mpr (by intro h; have h1 := volume_restrict_Ioo_univ; simp [h] at h1)

/-- Canonical Hilbert–Sobolev control space $W_1^2(0, 1; \mathbb{R}^m)$ realized as a first-order
weak-derivative graph step over `ControlSpace m`. -/
noncomputable abbrev ControlSobolev2 (m : ℕ) :=
  TauCeti.WeakDerivStep MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2
    (ContinuousLinearMap.id ℝ (ControlSpace m))

/-- Essential-supremum Bochner space $L^\infty(0, 1; \mathbb{R}^d)$. -/
noncomputable abbrev VectorLpInfty (d : ℕ) :=
  MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- First-order $L^\infty$-Sobolev space $W_1^\infty(0, 1; \mathbb{R}^d)$ realized as a weak
Fréchet derivative graph step over `VectorLpInfty d`. -/
noncomputable abbrev VectorSobolevInfty (d : ℕ) :=
  TauCeti.WeakDerivStep MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤
    (ContinuousLinearMap.id ℝ (VectorLpInfty d))

/-- Sum-of-essential-suprema $W_1^\infty(0, 1; \mathbb{R}^d)$ norm
$\|w\|_{W_1^\infty} := \|w\|_{L^\infty} + \|\dot{w}\|_{L^\infty}$. -/
noncomputable def w1InftyNorm {d : ℕ} (w : VectorSobolevInfty d) : ℝ :=
  ‖TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (ContinuousLinearMap.id ℝ (VectorLpInfty d)) w‖ +
    ‖TauCeti.WeakDerivStep.weakFDeriv (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
      (p := ⊤) (ContinuousLinearMap.id ℝ (VectorLpInfty d)) w‖

theorem w1InftyNorm_def {d : ℕ} :
    w1InftyNorm (d := d) = fun w ↦
      ‖TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
          (p := ⊤) (ContinuousLinearMap.id ℝ (VectorLpInfty d)) w‖ +
        ‖TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
          (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
          (ContinuousLinearMap.id ℝ (VectorLpInfty d)) w‖ := by
  rfl

@[grind =]
theorem w1InftyNorm_apply {d : ℕ} (w : VectorSobolevInfty d) :
    w1InftyNorm w =
      ‖TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
          (p := ⊤) (ContinuousLinearMap.id ℝ (VectorLpInfty d)) w‖ +
        ‖TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
          (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
          (ContinuousLinearMap.id ℝ (VectorLpInfty d)) w‖ := by
  rfl

@[simp]
theorem w1InftyNorm_zero (d : ℕ) : w1InftyNorm (0 : VectorSobolevInfty d) = 0 := by
  rw [w1InftyNorm_apply,
    ← TauCeti.WeakDerivStep.prevL_apply (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤),
    ← TauCeti.WeakDerivStep.weakFDerivL_apply (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤),
    map_zero, map_zero, norm_zero, norm_zero, add_zero]

theorem w1InftyNorm_nonneg {d : ℕ} (w : VectorSobolevInfty d) : 0 ≤ w1InftyNorm w :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The graph norm on `VectorSobolevInfty d` is bounded by `w1InftyNorm`. -/
theorem norm_le_w1InftyNorm {d : ℕ} (w : VectorSobolevInfty d) : ‖w‖ ≤ w1InftyNorm w :=
  TauCeti.WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv
    (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
    (ContinuousLinearMap.id ℝ (VectorLpInfty d)) w

private noncomputable def lpTopToLp2CLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Lp F ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] Lp F 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent le_top).toLp f
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (f + g)).mono_exponent le_top).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent le_top).toLp f)
            (((Lp.memLp g).mono_exponent le_top).toLp g),
          ((Lp.memLp f).mono_exponent le_top).coeFn_toLp,
          ((Lp.memLp g).mono_exponent le_top).coeFn_toLp] with t hfg hadd hadd2 hf hg
        rw [hfg, hadd, hadd2, Pi.add_apply, Pi.add_apply, hf, hg]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (c • f)).mono_exponent le_top).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent le_top).toLp f),
          ((Lp.memLp f).mono_exponent le_top).coeFn_toLp] with t hcf hsmul hsmul2 hf
        rw [RingHom.id_apply, hcf, hsmul, hsmul2, Pi.smul_apply, Pi.smul_apply, hf] }
    1
    (fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_le_eLpNorm_of_exponent_le (f := f) le_top))

private lemma coeFn_lpTopToLp2CLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Lp F ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) :
    lpTopToLp2CLM F f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f :=
  ((Lp.memLp f).mono_exponent le_top).coeFn_toLp

private lemma norm_lpTopToLp2CLM_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Lp F ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖lpTopToLp2CLM F f‖ ≤ ‖f‖ := by
  have hop : ‖lpTopToLp2CLM F‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact ((lpTopToLp2CLM F).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg f) hop)

private noncomputable def sobolevInftyToSobolev2Fun (m : ℕ) (w : VectorSobolevInfty m) :
    ControlSobolev2 m :=
  TauCeti.WeakDerivStep.mk (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
    (ContinuousLinearMap.id ℝ (ControlSpace m))
    (lpTopToLp2CLM _ (TauCeti.WeakDerivStep.prev (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w))
    (lpTopToLp2CLM _ (TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
      (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
      (p := ⊤) (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w))
    (by
      have h0 : TauCeti.HasWeakFDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
          ((ContinuousLinearMap.id ℝ (VectorLpInfty m)) (TauCeti.WeakDerivStep.prev (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w) : ℝ → EuclideanSpace ℝ (Fin m))
          (TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w) :=
        TauCeti.WeakDerivStep.hasWeakFDerivOn_base_prev (mu := volume)
          (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
          (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w
      change TauCeti.HasWeakFDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
          (lpTopToLp2CLM _ (TauCeti.WeakDerivStep.prev (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w) : ℝ → EuclideanSpace ℝ (Fin m)) _
      exact (h0.congr_ae (coeFn_lpTopToLp2CLM _).symm).congr_ae_deriv
        (coeFn_lpTopToLp2CLM _).symm)

private lemma prev_sobolevInftyToSobolev2Fun (m : ℕ) (w : VectorSobolevInfty m) :
    TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
        (ContinuousLinearMap.id ℝ (ControlSpace m)) (sobolevInftyToSobolev2Fun m w) =
      lpTopToLp2CLM _ (TauCeti.WeakDerivStep.prev (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w) :=
  TauCeti.WeakDerivStep.prev_mk (mu := volume)
    (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) _ _ _ _

private lemma weakFDeriv_sobolevInftyToSobolev2Fun (m : ℕ) (w : VectorSobolevInfty m) :
    TauCeti.WeakDerivStep.weakFDeriv (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
        (p := 2) (ContinuousLinearMap.id ℝ (ControlSpace m)) (sobolevInftyToSobolev2Fun m w) =
      lpTopToLp2CLM _ (TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w) :=
  TauCeti.WeakDerivStep.weakFDeriv_mk (mu := volume)
    (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) _ _ _ _

private lemma prev_top_add (m : ℕ) (w₁ w₂ : VectorSobolevInfty m) :
    TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty m)) (w₁ + w₂) =
      TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
          (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w₁ +
        TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
          (p := ⊤) (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w₂ := by
  simp only [TauCeti.WeakDerivStep.prev_coe]; rfl

private lemma prev_top_smul (m : ℕ) (c : ℝ) (w : VectorSobolevInfty m) :
    TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty m)) (c • w) =
      c • TauCeti.WeakDerivStep.prev (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w := by
  simp only [TauCeti.WeakDerivStep.prev_coe]; rfl

private lemma weakFDeriv_top_add (m : ℕ) (w₁ w₂ : VectorSobolevInfty m) :
    TauCeti.WeakDerivStep.weakFDeriv (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
        (p := ⊤) (ContinuousLinearMap.id ℝ (VectorLpInfty m)) (w₁ + w₂) =
      TauCeti.WeakDerivStep.weakFDeriv (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
          (p := ⊤) (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w₁ +
        TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
          (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
          (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w₂ := by
  simp only [TauCeti.WeakDerivStep.weakFDeriv_coe]; rfl

private lemma weakFDeriv_top_smul (m : ℕ) (c : ℝ) (w : VectorSobolevInfty m) :
    TauCeti.WeakDerivStep.weakFDeriv (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
        (p := ⊤) (ContinuousLinearMap.id ℝ (VectorLpInfty m)) (c • w) =
      c • TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w := by
  simp only [TauCeti.WeakDerivStep.weakFDeriv_coe]; rfl

private lemma prev_two_add (m : ℕ) (w₁ w₂ : ControlSobolev2 m) :
    TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
        (ContinuousLinearMap.id ℝ (ControlSpace m)) (w₁ + w₂) =
      TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
          (ContinuousLinearMap.id ℝ (ControlSpace m)) w₁ +
        TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
          (p := 2) (ContinuousLinearMap.id ℝ (ControlSpace m)) w₂ := by
  simp only [TauCeti.WeakDerivStep.prev_coe]; rfl

private lemma prev_two_smul (m : ℕ) (c : ℝ) (w : ControlSobolev2 m) :
    TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
        (ContinuousLinearMap.id ℝ (ControlSpace m)) (c • w) =
      c • TauCeti.WeakDerivStep.prev (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
        (ContinuousLinearMap.id ℝ (ControlSpace m)) w := by
  simp only [TauCeti.WeakDerivStep.prev_coe]; rfl

private lemma sobolevInftyToSobolev2Fun_add (m : ℕ) (w₁ w₂ : VectorSobolevInfty m) :
    sobolevInftyToSobolev2Fun m (w₁ + w₂) =
      sobolevInftyToSobolev2Fun m w₁ + sobolevInftyToSobolev2Fun m w₂ := by
  refine TauCeti.WeakDerivStep.ext (mu := volume)
    (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
    (base := ContinuousLinearMap.id ℝ (ControlSpace m)) ?_
  rw [prev_sobolevInftyToSobolev2Fun, prev_two_add, prev_sobolevInftyToSobolev2Fun,
    prev_sobolevInftyToSobolev2Fun, prev_top_add, map_add]

private lemma sobolevInftyToSobolev2Fun_smul (m : ℕ) (c : ℝ) (w : VectorSobolevInfty m) :
    sobolevInftyToSobolev2Fun m (c • w) = c • sobolevInftyToSobolev2Fun m w := by
  refine TauCeti.WeakDerivStep.ext (mu := volume)
    (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
    (base := ContinuousLinearMap.id ℝ (ControlSpace m)) ?_
  rw [prev_sobolevInftyToSobolev2Fun, prev_two_smul, prev_sobolevInftyToSobolev2Fun,
    prev_top_smul, map_smul]

private lemma norm_sobolevInftyToSobolev2Fun_le (m : ℕ) (w : VectorSobolevInfty m) :
    ‖sobolevInftyToSobolev2Fun m w‖ ≤ 1 * ‖w‖ := by
  rw [one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg w) ?_
  rw [TauCeti.WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq
      (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
      (ContinuousLinearMap.id ℝ (ControlSpace m)),
    TauCeti.WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq
      (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
      (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w,
    prev_sobolevInftyToSobolev2Fun, weakFDeriv_sobolevInftyToSobolev2Fun]
  exact add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (norm_lpTopToLp2CLM_le _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_lpTopToLp2CLM_le _) 2)

/-- Canonical continuous linear embedding $W_1^\infty(0, 1; \mathbb{R}^m) \hookrightarrow
W_1^2(0, 1; \mathbb{R}^m)$ induced by $L^\infty(0, 1) \hookrightarrow L^2(0, 1)$ on both value and
weak derivative. -/
noncomputable def sobolevInftyToSobolev2 (m : ℕ) :
    VectorSobolevInfty m →L[ℝ] ControlSobolev2 m :=
  LinearMap.mkContinuous
    { toFun := sobolevInftyToSobolev2Fun m
      map_add' := sobolevInftyToSobolev2Fun_add m
      map_smul' := fun c w ↦ by
        rw [RingHom.id_apply]
        exact sobolevInftyToSobolev2Fun_smul m c w }
    1
    (norm_sobolevInftyToSobolev2Fun_le m)

private lemma sobolevInftyToSobolev2_apply_def {m : ℕ} (w : VectorSobolevInfty m) :
    TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
        (ContinuousLinearMap.id ℝ (ControlSpace m)) (sobolevInftyToSobolev2 m w) =
      lpTopToLp2CLM _ (TauCeti.WeakDerivStep.prev (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w) :=
  prev_sobolevInftyToSobolev2Fun m w

/-- Almost-everywhere agreement of the value component under `sobolevInftyToSobolev2`. -/
theorem prev_sobolevInftyToSobolev2_coeFn_ae {m : ℕ} (w : VectorSobolevInfty m) :
    ⇑(TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
        (ContinuousLinearMap.id ℝ (ControlSpace m)) (sobolevInftyToSobolev2 m w)) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      ⇑(TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
        (p := ⊤) (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w) := by
  rw [sobolevInftyToSobolev2_apply_def]
  exact coeFn_lpTopToLp2CLM _

/-- Contractive graph-norm bound `‖sobolevInftyToSobolev2 m w‖ ≤ ‖w‖`. -/
theorem norm_sobolevInftyToSobolev2_le {m : ℕ} (w : VectorSobolevInfty m) :
    ‖sobolevInftyToSobolev2 m w‖ ≤ ‖w‖ := by
  have hop : ‖sobolevInftyToSobolev2 m‖ ≤ 1 := by
    unfold sobolevInftyToSobolev2
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact ((sobolevInftyToSobolev2 m).le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg w) hop)

/-- Key embedding norm bound `‖sobolevInftyToSobolev2 m w‖ ≤ w1InftyNorm w`. -/
theorem norm_sobolevInftyToSobolev2_le_w1InftyNorm {m : ℕ} (w : VectorSobolevInfty m) :
    ‖sobolevInftyToSobolev2 m w‖ ≤ w1InftyNorm w :=
  (norm_sobolevInftyToSobolev2_le w).trans (norm_le_w1InftyNorm w)

/-- Canonical continuous linear embedding $W_1^\infty(0, 1; \mathbb{R}^m) \hookrightarrow
L^2(0, 1; \mathbb{R}^m)$. -/
noncomputable def sobolevInftyToControl (m : ℕ) : VectorSobolevInfty m →L[ℝ] ControlSpace m :=
  (TauCeti.WeakDerivStep.prevL (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
    (ContinuousLinearMap.id ℝ (ControlSpace m))).comp (sobolevInftyToSobolev2 m)

theorem sobolevInftyToControl_def (m : ℕ) :
    sobolevInftyToControl m =
      (TauCeti.WeakDerivStep.prevL (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
        (ContinuousLinearMap.id ℝ (ControlSpace m))).comp (sobolevInftyToSobolev2 m) := by
  rfl

@[simp, grind =]
theorem sobolevInftyToControl_apply {m : ℕ} (w : VectorSobolevInfty m) :
    sobolevInftyToControl m w =
      TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
        (ContinuousLinearMap.id ℝ (ControlSpace m)) (sobolevInftyToSobolev2 m w) := by
  unfold sobolevInftyToControl
  rw [ContinuousLinearMap.comp_apply, TauCeti.WeakDerivStep.prevL_apply]

/-- Almost-everywhere agreement of `sobolevInftyToControl m w` with `prev _ w`. -/
theorem sobolevInftyToControl_coeFn_ae {m : ℕ} (w : VectorSobolevInfty m) :
    ⇑(sobolevInftyToControl m w) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      ⇑(TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
        (p := ⊤) (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w) := by
  rw [sobolevInftyToControl_apply]
  exact prev_sobolevInftyToSobolev2_coeFn_ae w

/-- Closed $W_1^\infty(0, 1; \mathbb{R}^m)$-ball of radius `R` (with respect to `w1InftyNorm`,
guarded by `0 ≤ R`) embedded into `ControlSpace m`. -/
noncomputable def w1InftyClosedBall (m : ℕ) (R : ℝ) : Set (ControlSpace m) :=
  sobolevInftyToControl m '' {w : VectorSobolevInfty m | 0 ≤ R ∧ w1InftyNorm w ≤ R}

theorem w1InftyClosedBall_def (m : ℕ) (R : ℝ) :
    w1InftyClosedBall m R =
      sobolevInftyToControl m '' {w : VectorSobolevInfty m | 0 ≤ R ∧ w1InftyNorm w ≤ R} := by
  rfl

@[simp, grind =]
theorem mem_w1InftyClosedBall_iff {m : ℕ} {R : ℝ} {u : ControlSpace m} :
    u ∈ w1InftyClosedBall m R ↔
      ∃ w : VectorSobolevInfty m, (0 ≤ R ∧ w1InftyNorm w ≤ R) ∧ sobolevInftyToControl m w = u := by
  rw [w1InftyClosedBall_def]; rfl

/-- Zero belongs to `w1InftyClosedBall m R` whenever `0 ≤ R`. -/
theorem zero_mem_w1InftyClosedBall {m : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : ControlSpace m) ∈ w1InftyClosedBall m R :=
  ⟨0, ⟨hR, by simpa only [w1InftyNorm_zero] using hR⟩, (sobolevInftyToControl m).map_zero⟩

/-- Convexity of `w1InftyClosedBall m R` in `ControlSpace m`. -/
theorem convex_w1InftyClosedBall (m : ℕ) (R : ℝ) : Convex ℝ (w1InftyClosedBall m R) := by
  have hconv : Convex ℝ {w : VectorSobolevInfty m | 0 ≤ R ∧ w1InftyNorm w ≤ R} := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨hw₁.1, ?_⟩
    rw [w1InftyNorm_apply, prev_top_add, prev_top_smul, prev_top_smul,
      weakFDeriv_top_add, weakFDeriv_top_smul, weakFDeriv_top_smul]
    have h1 := norm_add_le
      (a • TauCeti.WeakDerivStep.prev (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w₁)
      (b • TauCeti.WeakDerivStep.prev (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w₂)
    have h2 := norm_add_le
      (a • TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w₁)
      (b • TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w₂)
    rw [norm_smul, Real.norm_of_nonneg ha, norm_smul, Real.norm_of_nonneg hb] at h1 h2
    have hw1 : w1InftyNorm w₁ ≤ R := hw₁.2
    have hw2 : w1InftyNorm w₂ ≤ R := hw₂.2
    rw [w1InftyNorm_apply] at hw1 hw2
    have hrhs : a * (‖TauCeti.WeakDerivStep.prev (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w₁‖ +
          ‖TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w₁‖) +
        b * (‖TauCeti.WeakDerivStep.prev (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w₂‖ +
          ‖TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
            (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
            (ContinuousLinearMap.id ℝ (VectorLpInfty m)) w₂‖) ≤ R := by
      calc _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hw1 ha)
            (mul_le_mul_of_nonneg_left hw2 hb)
        _ = R := by rw [← add_mul, hab, one_mul]
    linarith [add_le_add h1 h2]
  rw [w1InftyClosedBall_def]
  exact hconv.linear_image (sobolevInftyToControl m).toLinearMap

/-- **Continuous Sobolev Ball Inclusion**:
$\overline{\mathbb{B}}_{W_1^\infty(0, 1; \mathbb{R}^m)}(0; R) \subseteq
\overline{\mathbb{B}}_{W_1^2(0, 1; \mathbb{R}^m)}(0; R)$ in `ControlSpace m`. -/
theorem w1InftyClosedBall_subset_w12BallInL2 (m : ℕ) (R : ℝ) :
    w1InftyClosedBall m R ⊆ MeasureTheory.w12BallInL2 m R := by
  rintro u ⟨w, ⟨-, hwR⟩, rfl⟩
  exact MeasureTheory.mem_w12BallInL2_iff.mpr ⟨sobolevInftyToSobolev2 m w,
    (norm_sobolevInftyToSobolev2_le_w1InftyNorm w).trans hwR,
    (sobolevInftyToControl_apply w).symm⟩

private lemma memLp_top_of_ac {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : AbsolutelyContinuousOnInterval f 0 1) :
    MemLp f ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using hf.continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  exact memLp_top_of_bound
    ((hf_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M₀
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hM₀ t (Ioo_subset_Icc_self ht))

private lemma memLp_top_toSpanSingleton_deriv_of_ac {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hderiv : ∃ M₁ : ℝ, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖deriv f t‖ ≤ M₁) :
    MemLp (fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (deriv f t)) ⊤
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  let μ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hderiv_asm : AEStronglyMeasurable (deriv f) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      hf.intervalIntegrable_deriv_of_finiteDimensional).aestronglyMeasurable
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      ContinuousLinearMap.toSpanSingleton ℝ y) :=
    (ContinuousLinearMap.toSpanSingletonLE (R := ℝ) (S := ℝ)
      (M := EuclideanSpace ℝ (Fin d))).toContinuousLinearEquiv.continuous
  obtain ⟨M₁, hM₁⟩ := hderiv
  refine memLp_top_of_bound (hcont.comp_aestronglyMeasurable hderiv_asm) M₁ (hM₁.mono fun t ht ↦ ?_)
  simpa only [ContinuousLinearMap.norm_toSpanSingleton] using ht

private lemma hasWeakFDerivOn_toLp_of_ac {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hderiv : ∃ M₁ : ℝ, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖deriv f t‖ ≤ M₁) :
    TauCeti.HasWeakFDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      ((ContinuousLinearMap.id ℝ (VectorLpInfty d)) ((memLp_top_of_ac hf).toLp f) :
        ℝ → EuclideanSpace ℝ (Fin d))
      ((memLp_top_toSpanSingleton_deriv_of_ac hf hderiv).toLp
        fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (deriv f t)) := by
  have hw_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ f
      (fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (deriv f t)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hsmul : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ f
        (v • deriv f) (v • (1 : ℝ)) :=
      hf.hasWeakLineDerivOn.smul_direction v
    have hsmul' : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ f
        (v • deriv f) v := by
      simpa only [smul_eq_mul, mul_one] using hsmul
    refine hsmul'.congr_ae_deriv (Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.smul_apply, ContinuousLinearMap.toSpanSingleton_apply]
  change TauCeti.HasWeakFDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      ((memLp_top_of_ac hf).toLp f : ℝ → EuclideanSpace ℝ (Fin d)) _
  exact (hw_fderiv.congr_ae (memLp_top_of_ac hf).coeFn_toLp.symm).congr_ae_deriv
    (memLp_top_toSpanSingleton_deriv_of_ac hf hderiv).coeFn_toLp.symm

/-- Canonical lift of an absolutely continuous curve `f : ℝ → EuclideanSpace ℝ (Fin d)` on `[0, 1]`
with essentially bounded derivative on `(0, 1)` into `VectorSobolevInfty d`. -/
noncomputable def sobolevInftyOfAC {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d))
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hderiv : ∃ M₁ : ℝ, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖deriv f t‖ ≤ M₁) : VectorSobolevInfty d :=
  TauCeti.WeakDerivStep.mk (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
    (ContinuousLinearMap.id ℝ (VectorLpInfty d))
    ((memLp_top_of_ac hf).toLp f)
    ((memLp_top_toSpanSingleton_deriv_of_ac hf hderiv).toLp
      fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (deriv f t))
    (hasWeakFDerivOn_toLp_of_ac hf hderiv)

/-- Almost-everywhere agreement of `prev _ (sobolevInftyOfAC f hf hderiv)` with `f` on `(0, 1)`. -/
theorem prev_sobolevInftyOfAC_coeFn_ae {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hderiv : ∃ M₁ : ℝ, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖deriv f t‖ ≤ M₁) :
    ⇑(TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
        (p := ⊤) (ContinuousLinearMap.id ℝ (VectorLpInfty d)) (sobolevInftyOfAC f hf hderiv)) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] f := by
  unfold sobolevInftyOfAC
  rw [TauCeti.WeakDerivStep.prev_mk (mu := volume)
    (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
    (ContinuousLinearMap.id ℝ (VectorLpInfty d))]
  exact (memLp_top_of_ac hf).coeFn_toLp

/-- Almost-everywhere formula for `weakFDeriv _ (sobolevInftyOfAC f hf hderiv)` on `(0, 1)`. -/
theorem weakFDeriv_sobolevInftyOfAC_coeFn_ae {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hderiv : ∃ M₁ : ℝ, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖deriv f t‖ ≤ M₁) :
    ⇑(TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty d)) (sobolevInftyOfAC f hf hderiv)) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (deriv f t) := by
  unfold sobolevInftyOfAC
  rw [TauCeti.WeakDerivStep.weakFDeriv_mk (mu := volume)
    (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
    (ContinuousLinearMap.id ℝ (VectorLpInfty d))]
  exact (memLp_top_toSpanSingleton_deriv_of_ac hf hderiv).coeFn_toLp

/-- $L^\infty$-norm bound on the value component of `sobolevInftyOfAC`. -/
theorem norm_prev_sobolevInftyOfAC_le {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hderiv : ∃ M₁ : ℝ, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖deriv f t‖ ≤ M₁)
    {M₀ : ℝ} (hM₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M₀) :
    ‖TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty d)) (sobolevInftyOfAC f hf hderiv)‖ ≤ M₀ := by
  refine Lp.norm_top_le_of_ae_bound
    ((norm_nonneg (f 0)).trans (hM₀ 0 (left_mem_Icc.mpr zero_le_one))) ?_
  filter_upwards [prev_sobolevInftyOfAC_coeFn_ae hf hderiv,
    ae_restrict_mem measurableSet_Ioo] with t ht htIoo
  rw [ht]; exact hM₀ t (Ioo_subset_Icc_self htIoo)

/-- $L^\infty$-norm bound on the weak derivative component of `sobolevInftyOfAC`. -/
theorem norm_weakFDeriv_sobolevInftyOfAC_le {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    {M₁ : ℝ} (hM₁ : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ‖deriv f t‖ ≤ M₁) :
    ‖TauCeti.WeakDerivStep.weakFDeriv (mu := volume)
        (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := ⊤)
        (ContinuousLinearMap.id ℝ (VectorLpInfty d)) (sobolevInftyOfAC f hf ⟨M₁, hM₁⟩)‖ ≤ M₁ := by
  have hM₁_nn : 0 ≤ M₁ := by
    have := ae_restrict_Ioo_neBot
    obtain ⟨t, ht⟩ := hM₁.exists
    exact (norm_nonneg _).trans ht
  refine Lp.norm_top_le_of_ae_bound hM₁_nn ?_
  filter_upwards [weakFDeriv_sobolevInftyOfAC_coeFn_ae hf ⟨M₁, hM₁⟩, hM₁] with t ht htM
  rwa [ht, ContinuousLinearMap.norm_toSpanSingleton]

/-- Sum-norm bound `w1InftyNorm (sobolevInftyOfAC ...) ≤ M₀ + M₁`. -/
theorem w1InftyNorm_sobolevInftyOfAC_le {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    {M₀ M₁ : ℝ} (hM₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M₀)
    (hM₁ : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ‖deriv f t‖ ≤ M₁) :
    w1InftyNorm (sobolevInftyOfAC f hf ⟨M₁, hM₁⟩) ≤ M₀ + M₁ :=
  add_le_add (norm_prev_sobolevInftyOfAC_le hf ⟨M₁, hM₁⟩ hM₀)
    (norm_weakFDeriv_sobolevInftyOfAC_le hf hM₁)

/-- Existential constructor lifting an absolutely continuous curve on `[0, 1]` with uniform value
bound `M₀` and a.e. derivative bound `M₁` to `VectorSobolevInfty d`. -/
theorem exists_sobolevInfty_of_absolutelyContinuousOnInterval {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : AbsolutelyContinuousOnInterval f 0 1)
    {M₀ M₁ : ℝ} (hM₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M₀)
    (hM₁ : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ‖deriv f t‖ ≤ M₁) :
    ∃ w : VectorSobolevInfty d,
      ⇑(TauCeti.WeakDerivStep.prev (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
          (p := ⊤) (ContinuousLinearMap.id ℝ (VectorLpInfty d)) w) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] f ∧
      w1InftyNorm w ≤ M₀ + M₁ :=
  ⟨sobolevInftyOfAC f hf ⟨M₁, hM₁⟩, prev_sobolevInftyOfAC_coeFn_ae hf ⟨M₁, hM₁⟩,
    w1InftyNorm_sobolevInftyOfAC_le hf hM₀ hM₁⟩

/-- Totalized $W_1^\infty(0, 1; \mathbb{R}^d)$ lift of a curve `f : ℝ → EuclideanSpace ℝ (Fin d)`,
agreeing with `sobolevInftyOfAC` when `f` is absolutely continuous on `[0, 1]` with essentially
bounded derivative on `(0, 1)` and defaulting to `0` otherwise. -/
noncomputable def sobolevInftyOfCurve {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d)) : VectorSobolevInfty d :=
  @dite _ (AbsolutelyContinuousOnInterval f 0 1 ∧
      ∃ M₁ : ℝ, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ‖deriv f t‖ ≤ M₁)
    (Classical.propDecidable _) (fun h ↦ sobolevInftyOfAC f h.1 h.2) (fun _ ↦ 0)

/-- Characterization of `sobolevInftyOfCurve` when `f` is absolutely continuous on `[0, 1]` with
essentially bounded derivative on `(0, 1)`. -/
theorem sobolevInftyOfCurve_eq {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    {M₁ : ℝ} (hM₁ : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ‖deriv f t‖ ≤ M₁) :
    sobolevInftyOfCurve f = sobolevInftyOfAC f hf ⟨M₁, hM₁⟩ := by
  have hc : AbsolutelyContinuousOnInterval f 0 1 ∧
      ∃ M₁ : ℝ, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ‖deriv f t‖ ≤ M₁ :=
    ⟨hf, M₁, hM₁⟩
  dsimp only [sobolevInftyOfCurve]
  split_ifs with h'
  · rfl
  · exact absurd hc h'

end VectorSobolevSpaces

/-! ### 2. Explicit Sobolev Stability Radius Constants -/

section RadiusConstants

/-- Zeroth-order $L^\infty$ gradient stability radius
$R_0 := L_f' (1 + L_F') \exp(L_f')$. -/
noncomputable def gradRadiusBase (Lf LF' rψ : ℝ) : ℝ :=
  rhsLipschitzConst Lf rψ * (1 + LF') * Real.exp (rhsLipschitzConst Lf rψ)

theorem gradRadiusBase_def :
    gradRadiusBase = fun Lf LF' rψ ↦
      rhsLipschitzConst Lf rψ * (1 + LF') * Real.exp (rhsLipschitzConst Lf rψ) := by
  rfl

@[simp, grind =]
theorem gradRadiusBase_apply (Lf LF' rψ : ℝ) :
    gradRadiusBase Lf LF' rψ =
      rhsLipschitzConst Lf rψ * (1 + LF') * Real.exp (rhsLipschitzConst Lf rψ) := by
  rfl

/-- First-order time-derivative $L^\infty$ gradient stability radius
$L_f' [(1 + 2 r_\psi + V_0) \exp(L_f') + 2 r_\psi + 2] R_0$. -/
noncomputable def gradDerivRadius (Lf LF' rψ V₀ : ℝ) : ℝ :=
  rhsLipschitzConst Lf rψ *
    ((1 + 2 * rψ + V₀) * Real.exp (rhsLipschitzConst Lf rψ) + 2 * rψ + 2) *
    gradRadiusBase Lf LF' rψ

theorem gradDerivRadius_def :
    gradDerivRadius = fun Lf LF' rψ V₀ ↦
      rhsLipschitzConst Lf rψ *
        ((1 + 2 * rψ + V₀) * Real.exp (rhsLipschitzConst Lf rψ) + 2 * rψ + 2) *
        gradRadiusBase Lf LF' rψ := by
  rfl

@[simp, grind =]
theorem gradDerivRadius_apply (Lf LF' rψ V₀ : ℝ) :
    gradDerivRadius Lf LF' rψ V₀ =
      rhsLipschitzConst Lf rψ *
        ((1 + 2 * rψ + V₀) * Real.exp (rhsLipschitzConst Lf rψ) + 2 * rψ + 2) *
        gradRadiusBase Lf LF' rψ := by
  rfl

/-- Total $W_1^\infty(0, 1; \mathbb{R}^m)$ gradient stability radius
$R := R_0 + L_f' [(1 + 2 r_\psi + V_0) \exp(L_f') + 2 r_\psi + 2] R_0$. -/
noncomputable def gradSobolevRadius (Lf LF' rψ V₀ : ℝ) : ℝ :=
  gradRadiusBase Lf LF' rψ + gradDerivRadius Lf LF' rψ V₀

theorem gradSobolevRadius_def :
    gradSobolevRadius = fun Lf LF' rψ V₀ ↦
      gradRadiusBase Lf LF' rψ + gradDerivRadius Lf LF' rψ V₀ := by
  rfl

@[simp, grind =]
theorem gradSobolevRadius_apply (Lf LF' rψ V₀ : ℝ) :
    gradSobolevRadius Lf LF' rψ V₀ =
      gradRadiusBase Lf LF' rψ + gradDerivRadius Lf LF' rψ V₀ := by
  rfl

/-- Strict positivity of `gradRadiusBase` whenever `0 < Lf` and `0 < LF'`. -/
theorem gradRadiusBase_pos {Lf LF' : ℝ} (hLf : 0 < Lf) (hLF' : 0 < LF') (rψ : ℝ) :
    0 < gradRadiusBase Lf LF' rψ := by
  have hLf' : 0 < rhsLipschitzConst Lf rψ := rhsLipschitzConst_pos hLf rψ
  rw [gradRadiusBase_apply]
  positivity

/-- Strict positivity of `gradDerivRadius` whenever `0 < Lf`, `0 < LF'`, `0 ≤ rψ`, and `0 ≤ V₀`. -/
theorem gradDerivRadius_pos {Lf LF' rψ V₀ : ℝ}
    (hLf : 0 < Lf) (hLF' : 0 < LF') (hrψ : 0 ≤ rψ) (hV₀ : 0 ≤ V₀) :
    0 < gradDerivRadius Lf LF' rψ V₀ := by
  have hLf' : 0 < rhsLipschitzConst Lf rψ := rhsLipschitzConst_pos hLf rψ
  have hR₀ : 0 < gradRadiusBase Lf LF' rψ := gradRadiusBase_pos hLf hLF' rψ
  rw [gradDerivRadius_apply]
  positivity

/-- Strict positivity of `gradSobolevRadius` whenever `0 < Lf`, `0 < LF'`, `0 ≤ rψ`, and
`0 ≤ V₀`. -/
theorem gradSobolevRadius_pos {Lf LF' rψ V₀ : ℝ}
    (hLf : 0 < Lf) (hLF' : 0 < LF') (hrψ : 0 ≤ rψ) (hV₀ : 0 ≤ V₀) :
    0 < gradSobolevRadius Lf LF' rψ V₀ :=
  add_pos (gradRadiusBase_pos hLf hLF' rψ) (gradDerivRadius_pos hLf hLF' hrψ hV₀)

end RadiusConstants

end Papers.arxiv_2407_18182
