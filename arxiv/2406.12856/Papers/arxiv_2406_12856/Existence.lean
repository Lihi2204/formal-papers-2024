module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanzeela Kanwal, Azhar Hussain, İbrahim
   Avcı, Sina Etemad, Shahram Rezapour, Delfim F. M. Torres, "Dynamics of a Model of Polluted
   Lakes via Fractal-Fractional Operators with Two Different Numerical Algorithms",
   arXiv:2406.12856, https://arxiv.org/abs/2406.12856, DOI:
   https://doi.org/10.1016/j.chaos.2024.114653. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12856.Operators

import PaperLib.Analysis.FixedPoint.NonlinearAlternative
import PaperLib.Analysis.FixedPoint.RadiiPolynomial
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Existence Theory for the Fractal-Fractional Polluted Lake Model

Formalizes Section 3 (Existence) of Kanwal, Hussain, Avcı, Etemad, Rezapour, and Torres
(*Dynamics of a Model of Polluted Lakes via Fractal-Fractional Operators with Two Different
Numerical Algorithms*, `arXiv:2406.12856`).

## Main declarations

- **General nonlinear integral operator** (Section 3, `\eqref{eq47}`):
  - `Papers.arxiv_2406_12856.generalFfmlRaw`, `Papers.arxiv_2406_12856.continuousOn_generalFfmlRaw`,
    `Papers.arxiv_2406_12856.generalFfmlMap`, `Papers.arxiv_2406_12856.generalFfmlMap_apply`,
    `norm_generalFfmlMap_le`, `continuous_generalFfmlMap`,
    `Papers.arxiv_2406_12856.generalFfmlMap_rhs_eq_ffmlMap`.
- **Leray–Schauder nonlinear alternative on path space** (`\label{Schauder}`):
  - `leraySchauder_lakePath`, `leraySchauder_open_lakePath`.
- **Counterexample for literal `\label{th33}` at $0 < \theta < 1$, $\sigma = 1$**:
  - `Papers.arxiv_2406_12856.exists_counterexample_thm33_literal`.
- **Repaired `\label{th33}` — Regime A ($\theta = 1$, $\sigma > 0$, general continuous
  kernel)**:
  - `Papers.arxiv_2406_12856.isCompact_closure_generalFfmlMap_image_one_left`,
    `Papers.arxiv_2406_12856.exists_fixedPoint_generalFfmlMap_one_left`,
    `Papers.arxiv_2406_12856.exists_fixedPoint_ffmlMap_one_left_of_small`,
    `Papers.arxiv_2406_12856.exists_fixedPoint_ffmlMap_one_left`,
    `Papers.arxiv_2406_12856.exists_fixedPoint_biazar_one_left`.
- **Repaired `\label{th33}` — Regime B ($\sigma = 1$, $\theta \in (0, 1]$, compartmental affine
  system)**:
  - `Papers.arxiv_2406_12856.rhsLinear`, `Papers.arxiv_2406_12856.rhsLinear_apply`,
    `Papers.arxiv_2406_12856.rhs_eq_rhsLinear_add`, `Papers.arxiv_2406_12856.norm_rhsLinear_le`,
    `Papers.arxiv_2406_12856.isUnit_sub_smul_rhsLinear`, `Papers.arxiv_2406_12856.ffmlResolventRaw`,
    `ffmlResolventRaw_def`, `continuousOn_ffmlResolventRaw`,
    `Papers.arxiv_2406_12856.ffmlResolventMap`, `Papers.arxiv_2406_12856.ffmlResolventMap_apply`,
    `Papers.arxiv_2406_12856.continuous_ffmlResolventMap`,
    `Papers.arxiv_2406_12856.isCompact_closure_ffmlResolventMap_image`,
    `Papers.arxiv_2406_12856.ffmlResolventMap_eq_self_iff_ffmlMap_eq_self`,
    `Papers.arxiv_2406_12856.exists_fixedPoint_ffmlMap_one_right`,
    `Papers.arxiv_2406_12856.exists_fixedPoint_biazar_one_right`.

## Source correspondence

* `Kanwal_Hussain_Avci_Etemad_Rezapour_Torres-rv.tex`,
  Section 3 (`\label{sec:3}`):
  - `\label{Schauder}` (lines 448–458): `Papers.arxiv_2406_12856.leraySchauder_lakePath`,
    `Papers.arxiv_2406_12856.leraySchauder_open_lakePath`.
  - `\label{th33}` (`\eqref{eq47}`, `\eqref{eqK}`, lines 469–603):
    `exists_counterexample_thm33_literal` (refuting the literal statement for
    arbitrary continuous $\mathbb{Q}$ when $0 < \theta < 1$, $\sigma = 1$),
    `exists_fixedPoint_generalFfmlMap_one_left` (Regime A, general continuous
    $\mathbb{Q}$ at $\theta = 1$), and `Papers.arxiv_2406_12856.exists_fixedPoint_ffmlMap_one_right`
    (Regime B, compartmental affine $\mathbb{Q}$ at $\sigma = 1$).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2406_12856

/-! ### Shared Analytical Helpers -/

private lemma exists_bound_abs_continuousOn {c : ℝ → ℝ} {S : ℝ}
    (hc : ContinuousOn c (Set.Icc 0 S)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc 0 S, |c s| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max C₀ 0, le_max_right _ _, fun s hs ↦ by
    simpa only [Real.norm_eq_abs] using (hC₀ s hs).trans (le_max_left _ _)⟩

private lemma norm_frontier_ball_eq {S ω : ℝ} {K : LakePath S}
    (hK : K ∈ frontier (Metric.ball (0 : LakePath S) ω)) : ‖K‖ = ω := by
  simpa [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere hK

private lemma intervalIntegrable_rpow_sub_one {σ s : ℝ} (hσ0 : 0 < σ) (hs0 : 0 ≤ s) :
    IntervalIntegrable (fun w : ℝ ↦ w ^ (σ - 1)) volume 0 s := by
  simpa only [sub_self, Real.rpow_zero, mul_one] using
    intervalIntegrable_rpow_mul_sub_rpow zero_lt_one hσ0 hs0

private lemma intervalIntegrable_sub_rpow_sub_one {θ s : ℝ} (hθ0 : 0 < θ) (hs0 : 0 ≤ s) :
    IntervalIntegrable (fun w : ℝ ↦ (s - w) ^ (θ - 1)) volume 0 s := by
  simpa only [sub_self, Real.rpow_zero, one_mul] using
    intervalIntegrable_rpow_mul_sub_rpow hθ0 zero_lt_one hs0

private lemma integral_rpow_sub_one {σ s : ℝ} (hσ0 : 0 < σ) :
    ∫ w in (0 : ℝ)..s, w ^ (σ - 1) = s ^ σ / σ := by
  rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hσ0.ne', sub_zero]

private lemma integral_sub_rpow_sub_one {θ a b : ℝ} (hθ0 : 0 < θ) :
    ∫ w in a..b, (b - w) ^ (θ - 1) = (b - a) ^ θ / θ := by
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (θ - 1)) b, sub_self,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hθ0.ne', sub_zero]

private lemma norm_integral_ker_affine_le {r C L : ℝ} {k u : ℝ → ℝ} {g : ℝ → LakeState}
    (hr0 : 0 ≤ r) (hk_int : IntervalIntegrable k volume 0 r)
    (hk_nn : ∀ w ∈ Set.Ioc 0 r, 0 ≤ k w) (hu : ContinuousOn u (Set.Icc 0 r))
    (hg : ∀ w ∈ Set.Icc 0 r, ‖g w‖ ≤ C + L * u w) :
    ‖∫ w in (0 : ℝ)..r, k w • g w‖ ≤
      C * (∫ w in (0 : ℝ)..r, k w) + L * ∫ w in (0 : ℝ)..r, k w * u w := by
  have hku : IntervalIntegrable (fun w ↦ k w * (L * u w)) volume 0 r :=
    hk_int.mul_continuousOn (by rw [Set.uIcc_of_le hr0]; exact continuousOn_const.mul hu)
  have hdom : IntervalIntegrable (fun w ↦ k w * (C + L * u w)) volume 0 r :=
    hk_int.mul_continuousOn
      (by rw [Set.uIcc_of_le hr0]; exact continuousOn_const.add (continuousOn_const.mul hu))
  have hnorm : ‖∫ w in (0 : ℝ)..r, k w • g w‖ ≤
      ∫ w in (0 : ℝ)..r, k w * (C + L * u w) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hr0 ?_ hdom
    filter_upwards with w hw
    have hkw : 0 ≤ k w := hk_nn w hw
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hkw]
    exact mul_le_mul_of_nonneg_left (hg w ⟨hw.1.le, hw.2⟩) hkw
  have hsplit : ∫ w in (0 : ℝ)..r, k w * (C + L * u w) =
      C * (∫ w in (0 : ℝ)..r, k w) + L * ∫ w in (0 : ℝ)..r, k w * u w := by
    have hadd : (fun w ↦ k w * (C + L * u w)) = fun w ↦ k w * C + k w * (L * u w) := by
      ext w; ring
    have hmul : (fun w ↦ k w * (L * u w)) = fun w ↦ L * (k w * u w) := by ext w; ring
    rw [hadd, intervalIntegral.integral_add (hk_int.mul_const C) hku,
      intervalIntegral.integral_mul_const, hmul, intervalIntegral.integral_const_mul]
    ring
  exact hnorm.trans_eq hsplit

private lemma norm_integral_sub_rpow_smul_le {θ s M : ℝ} {g : ℝ → LakeState}
    (hθ0 : 0 < θ) (hs0 : 0 ≤ s) (hg : ∀ w ∈ Set.Icc 0 s, ‖g w‖ ≤ M) :
    ‖∫ w in (0 : ℝ)..s, ((s - w) ^ (θ - 1)) • g w‖ ≤ (s ^ θ / θ) * M := by
  have hdom := (intervalIntegrable_sub_rpow_sub_one hθ0 hs0).mul_const M
  have hnorm : ‖∫ w in (0 : ℝ)..s, ((s - w) ^ (θ - 1)) • g w‖ ≤
      ∫ w in (0 : ℝ)..s, (s - w) ^ (θ - 1) * M := by
    refine intervalIntegral.norm_integral_le_of_norm_le hs0 ?_ hdom
    filter_upwards with w hw
    have hker : 0 ≤ (s - w) ^ (θ - 1) := Real.rpow_nonneg (sub_nonneg.mpr hw.2) _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker]
    exact mul_le_mul_of_nonneg_left (hg w ⟨hw.1.le, hw.2⟩) hker
  rw [intervalIntegral.integral_mul_const, integral_sub_rpow_sub_one hθ0, sub_zero] at hnorm
  exact hnorm

private lemma isCompact_closure_lakePath_of_uniform {S : ℝ} {A : Set (LakePath S)}
    (hbd : ∃ M : ℝ, ∀ K ∈ A, ∀ s : Set.Icc (0 : ℝ) S, ‖K s‖ ≤ M)
    (heq : ∀ x₀ : Set.Icc (0 : ℝ) S, ∃ b : Set.Icc (0 : ℝ) S → ℝ,
      Tendsto b (𝓝 x₀) (𝓝 0) ∧ ∀ x : Set.Icc (0 : ℝ) S, ∀ K ∈ A, dist (K x₀) (K x) ≤ b x) :
    IsCompact (closure A) := by
  obtain ⟨M, hM⟩ := hbd
  let Φ := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (0 : ℝ) S) LakeState
  let B : Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) S) LakeState) := Φ '' A
  have hcomp_B : IsCompact (closure B) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : LakeState) M)
      (isCompact_closedBall 0 M) B ?_ ?_
    · rintro f x ⟨K, hKA, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hM K hKA x
    · intro x₀
      obtain ⟨b, hb_lim, hb_dist⟩ := heq x₀
      refine Metric.equicontinuousAt_of_continuity_modulus b hb_lim _ (Eventually.of_forall ?_)
      rintro x ⟨f, K, hKA, rfl⟩
      exact hb_dist x K hKA
  exact (Φ.toHomeomorph.isCompact_image (s := closure A)).mp
    (by rw [Φ.toHomeomorph.image_closure]; exact hcomp_B)

/-! ### General Nonlinear Integral Operator -/

section GeneralOperator

/-- Unbundled pointwise formula for the general nonlinear fractal-fractional integral operator
`\eqref{eq47}` with kernel `Q : ℝ → LakeState → LakeState`, extending `K : LakePath S` outside
$[0, S]$ via `Set.projIcc`. -/
noncomputable def generalFfmlRaw (Q : ℝ → LakeState → LakeState) (θ σ S : ℝ) (hS : 0 ≤ S)
    (K₀ : LakeState) (K : LakePath S) (s : ℝ) : LakeState :=
  K₀ + ffmlIntegral θ σ 0 (fun w ↦ Q w (K (Set.projIcc 0 S hS w))) s

/-- Definitional unfolding of `PollutedLake.generalFfmlRaw`. -/
lemma generalFfmlRaw_def (Q : ℝ → LakeState → LakeState) (θ σ S : ℝ) (hS : 0 ≤ S)
    (K₀ : LakeState) (K : LakePath S) (s : ℝ) :
    generalFfmlRaw Q θ σ S hS K₀ K s =
      K₀ + ffmlIntegral θ σ 0 (fun w ↦ Q w (K (Set.projIcc 0 S hS w))) s := rfl

private lemma continuousOn_kernel_comp (Q : ℝ → LakeState → LakeState) {S : ℝ} (hS : 0 ≤ S)
    (hQ : ContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) (Set.Icc 0 S ×ˢ Set.univ))
    (K : LakePath S) :
    ContinuousOn (fun w : ℝ ↦ Q w (K (Set.projIcc 0 S hS w))) (Set.Icc 0 S) :=
  hQ.comp (continuous_id.prodMk (K.continuous.comp continuous_projIcc)).continuousOn
    fun _ hw ↦ ⟨hw, Set.mem_univ _⟩

/-- Continuity on $[0, S]$ of `generalFfmlRaw` whenever $\theta > 0$, $\sigma > 0$,
$\theta = 1 \lor \sigma = 1$, and `Q` is jointly continuous on $[0, S] \times \mathrm{LakeState}$.
-/
theorem continuousOn_generalFfmlRaw (Q : ℝ → LakeState → LakeState) {θ σ S : ℝ} (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hQ : ContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) (Set.Icc 0 S ×ˢ Set.univ))
    (K₀ : LakeState) (K : LakePath S) :
    ContinuousOn (generalFfmlRaw Q θ σ S hS K₀ K) (Set.Icc 0 S) :=
  continuousOn_const.add
    (continuousOn_ffmlIntegral hθ0 hσ0 hreg hS (continuousOn_kernel_comp Q hS hQ K))

/-- Bundled fixed-point operator $F : \mathrm{LakePath}\ S \to \mathrm{LakePath}\ S$ for an
arbitrary continuous kernel `Q` under the non-singular boundary condition
$\theta = 1 \lor \sigma = 1$. -/
noncomputable def generalFfmlMap (Q : ℝ → LakeState → LakeState) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hQ : ContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) (Set.Icc 0 S ×ˢ Set.univ))
    (K₀ : LakeState) (K : LakePath S) : LakePath S :=
  ⟨fun s ↦ generalFfmlRaw Q θ σ S hS K₀ K s.1,
    (continuousOn_generalFfmlRaw Q hS hθ0 hσ0 hreg hQ K₀ K).domRestrict⟩

@[simp, grind =] theorem generalFfmlMap_apply (Q : ℝ → LakeState → LakeState) (θ σ S : ℝ)
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hQ : ContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) (Set.Icc 0 S ×ˢ Set.univ))
    (K₀ : LakeState) (K : LakePath S) (s : Set.Icc (0 : ℝ) S) :
    generalFfmlMap Q θ σ S hS hθ0 hσ0 hreg hQ K₀ K s =
      generalFfmlRaw Q θ σ S hS K₀ K s.1 := rfl

/-- Quantitative growth bound for `generalFfmlMap`: if $\|Q(s, K(s))\|_1 \le M$ on $[0, S]$, then
$\|F(K)\|_{\mathbb{X}} \le \|K_0\|_1 + \Lambda(\theta, \sigma, S) M$. -/
theorem norm_generalFfmlMap_le (Q : ℝ → LakeState → LakeState) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hQ : ContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) (Set.Icc 0 S ×ˢ Set.univ))
    (K₀ : LakeState) (K : LakePath S) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s : Set.Icc (0 : ℝ) S, ‖Q s.1 (K s)‖ ≤ M) :
    ‖generalFfmlMap Q θ σ S hS hθ0 hσ0 hreg hQ K₀ K‖ ≤ ‖K₀‖ + ffmlCoeff θ σ S * M := by
  have hnn : 0 ≤ ‖K₀‖ + ffmlCoeff θ σ S * M :=
    add_nonneg (norm_nonneg K₀) (mul_nonneg (ffmlCoeff_nonneg hθ0.le hθ1 hσ0.le hS) hM0)
  rw [ContinuousMap.norm_le _ hnn]
  intro s
  rw [generalFfmlMap_apply, generalFfmlRaw_def]
  refine (norm_add_le _ _).trans ?_
  gcongr
  refine norm_ffmlIntegral_le_ffmlCoeff hθ0 hθ1 hσ0 hreg s.2.1 s.2.2 hM0 fun w hw ↦ ?_
  have hwS : w ∈ Set.Icc 0 S := ⟨hw.1, hw.2.trans s.2.2⟩
  simpa [Set.projIcc_of_mem hS hwS] using hM ⟨w, hwS⟩

private lemma norm_ffmlIntegral_le_of_reg {θ σ S s M : ℝ} {f : ℝ → LakeState}
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hs0 : 0 ≤ s) (hsS : s ≤ S) (hM0 : 0 ≤ M) (hf : ∀ w ∈ Set.Icc 0 s, ‖f w‖ ≤ M) :
    ‖ffmlIntegral θ σ 0 f s‖ ≤
      (if θ = 1 then S ^ σ else |θ / (abConst θ * Real.Gamma θ)| * (S ^ θ / θ) +
        |(1 - θ) / abConst θ|) * M := by
  rcases hreg with rfl | rfl
  · simp only [↓reduceIte]
    simpa [ffmlCoeff_one_left hσ0] using norm_ffmlIntegral_le_ffmlCoeff zero_lt_one le_rfl hσ0
      (Or.inl rfl) hs0 hsS hM0 hf
  · by_cases hθ1 : θ = 1
    · subst hθ1
      simp only [↓reduceIte, Real.rpow_one]
      simpa [ffmlCoeff_one_one] using norm_ffmlIntegral_le_ffmlCoeff zero_lt_one le_rfl
        zero_lt_one (Or.inl rfl) hs0 hsS hM0 hf
    · simp only [hθ1, ↓reduceIte]
      have hint_norm : ‖∫ w in (0 : ℝ)..s, (w ^ (1 - 1 : ℝ) * (s - w) ^ (θ - 1)) • f w‖ ≤
          (s ^ θ / θ) * M := by
        simpa using norm_integral_sub_rpow_smul_le hθ0 hs0 hf
      have hsθ : s ^ θ ≤ S ^ θ := Real.rpow_le_rpow hs0 hsS hθ0.le
      have hterm1 : ‖(θ * 1 / (abConst θ * Real.Gamma θ)) •
          ∫ w in (0 : ℝ)..s, (w ^ (1 - 1 : ℝ) * (s - w) ^ (θ - 1)) • f w‖ ≤
          |θ / (abConst θ * Real.Gamma θ)| * (S ^ θ / θ) * M := by
        rw [norm_smul, Real.norm_eq_abs, mul_one]
        calc |θ / (abConst θ * Real.Gamma θ)| *
              ‖∫ w in (0 : ℝ)..s, (w ^ (1 - 1 : ℝ) * (s - w) ^ (θ - 1)) • f w‖
            ≤ |θ / (abConst θ * Real.Gamma θ)| * ((s ^ θ / θ) * M) :=
              mul_le_mul_of_nonneg_left hint_norm (abs_nonneg _)
          _ ≤ |θ / (abConst θ * Real.Gamma θ)| * ((S ^ θ / θ) * M) := by gcongr
          _ = |θ / (abConst θ * Real.Gamma θ)| * (S ^ θ / θ) * M := by ring
      have hterm2 : ‖((1 - θ) * 1 * s ^ (1 - 1 : ℝ) / abConst θ) • f s‖ ≤
          |(1 - θ) / abConst θ| * M := by
        simp only [sub_self, Real.rpow_zero, mul_one, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hf s ⟨hs0, le_rfl⟩) (abs_nonneg _)
      rw [ffmlIntegral_def, add_mul]
      exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Continuity of `PollutedLake.generalFfmlMap` on `LakePath S` for any continuous kernel `Q`
whenever $\theta > 0$, $\sigma > 0$, and $\theta = 1 \lor \sigma = 1$. -/
theorem continuous_generalFfmlMap (Q : ℝ → LakeState → LakeState) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hQ : ContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) (Set.Icc 0 S ×ˢ Set.univ))
    (K₀ : LakeState) :
    Continuous (generalFfmlMap Q θ σ S hS hθ0 hσ0 hreg hQ K₀) := by
  let F := generalFfmlMap Q θ σ S hS hθ0 hσ0 hreg hQ K₀
  rw [continuous_iff_continuousAt]; intro K; rw [Metric.continuousAt_iff]; intro ε hε
  let R : ℝ := ‖K‖ + 1
  let C : Set (ℝ × LakeState) := Set.Icc (0 : ℝ) S ×ˢ Metric.closedBall (0 : LakeState) R
  have huc : UniformContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) C :=
    (isCompact_Icc.prod (isCompact_closedBall 0 R)).uniformContinuousOn_of_continuous
      (hQ.mono fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩)
  let Mop : ℝ := if θ = 1 then S ^ σ
    else |θ / (abConst θ * Real.Gamma θ)| * (S ^ θ / θ) + |(1 - θ) / abConst θ|
  have hMop_nn : 0 ≤ Mop := by
    dsimp only [Mop]; split_ifs
    · exact Real.rpow_nonneg hS _
    · exact add_nonneg (mul_nonneg (abs_nonneg _) (div_nonneg (Real.rpow_nonneg hS _) hθ0.le))
        (abs_nonneg _)
  let η : ℝ := ε / (Mop + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ₀, hδ₀, huc_bd⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀, fun {K'} hK' ↦ ?_⟩
  have hK'_norm : ‖K'‖ ≤ R := by
    calc ‖K'‖ = ‖(K' - K) + K‖ := by rw [sub_add_cancel]
      _ ≤ ‖K' - K‖ + ‖K‖ := norm_add_le _ _
      _ ≤ 1 + ‖K‖ := by rw [← dist_eq_norm]; linarith [hK'.trans_le (min_le_left 1 δ₀)]
      _ = R := add_comm 1 ‖K‖
  have hdiff_pt : ∀ w ∈ Set.Icc (0 : ℝ) S,
      ‖Q w (K' (Set.projIcc 0 S hS w)) - Q w (K (Set.projIcc 0 S hS w))‖ ≤ η := by
    intro w hw
    have hw_mem : (w, K (Set.projIcc 0 S hS w)) ∈ C := ⟨hw, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_lakePath_apply_le K _).trans (by linarith [norm_nonneg K])⟩
    have hw'_mem : (w, K' (Set.projIcc 0 S hS w)) ∈ C := ⟨hw, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_lakePath_apply_le K' _).trans hK'_norm⟩
    have hdist_pair : dist (w, K' (Set.projIcc 0 S hS w)) (w, K (Set.projIcc 0 S hS w)) < δ₀ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hδ₀,
        (ContinuousMap.dist_apply_le_dist _).trans_lt (hK'.trans_le (min_le_right 1 δ₀))⟩
    rw [← dist_eq_norm]
    exact (huc_bd _ hw'_mem _ hw_mem hdist_pair).le
  have hnorm_le : ‖F K' - F K‖ ≤ Mop * η := by
    rw [ContinuousMap.norm_le _ (mul_nonneg hMop_nn hη.le)]
    intro s
    have hf1 := (continuousOn_kernel_comp Q hS hQ K').mono (Set.Icc_subset_Icc_right s.2.2)
    have hf2 := (continuousOn_kernel_comp Q hS hQ K).mono (Set.Icc_subset_Icc_right s.2.2)
    rw [ContinuousMap.sub_apply]
    change ‖generalFfmlRaw Q θ σ S hS K₀ K' s.1 - generalFfmlRaw Q θ σ S hS K₀ K s.1‖ ≤ Mop * η
    rw [generalFfmlRaw_def, generalFfmlRaw_def, add_sub_add_left_eq_sub,
      ← ffmlIntegral_sub (intervalIntegrable_ffml hθ0 hσ0 s.2.1 hf1)
        (intervalIntegrable_ffml hθ0 hσ0 s.2.1 hf2)]
    exact norm_ffmlIntegral_le_of_reg hθ0 hσ0 hreg s.2.1 s.2.2 hη.le
      fun w hw ↦ hdiff_pt w ⟨hw.1, hw.2.trans s.2.2⟩
  calc dist (F K') (F K) = ‖F K' - F K‖ := dist_eq_norm _ _
    _ ≤ Mop * η := hnorm_le
    _ = ε * (Mop / (Mop + 1)) := by dsimp only [η]; ring
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith)) hε
    _ = ε := mul_one ε

/-- Identification of `generalFfmlMap` on the compartmental right-hand side `N.rhs c` with
`PollutedLake.ffmlMap`. -/
theorem generalFfmlMap_rhs_eq_ffmlMap (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    generalFfmlMap (N.rhs c) θ σ S hS hθ0 hσ0 hreg (N.continuousOn_rhs hc) K₀ =
      ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ := by
  ext K s i; rfl

end GeneralOperator

/-! ### Leray–Schauder Nonlinear Alternative on Path Space -/

section LeraySchauder

/-- Leray–Schauder fixed-point alternative on bounded closed convex subsets of `LakePath S`
(`\label{Schauder}`), specializing `TauCeti.granasDugundji_nonlinearAlternative_bounded`. -/
theorem leraySchauder_lakePath {S : ℝ} {E : Set (LakePath S)}
    (hE_closed : IsClosed E) (hE_conv : Convex ℝ E) (hE_bdd : Bornology.IsBounded E)
    (h0E : (0 : LakePath S) ∈ E) {O : Set E} (hO : IsOpen O) (h0O : (⟨0, h0E⟩ : E) ∈ O)
    {F : LakePath S → LakePath S} (hF_cont : ContinuousOn F ((↑) '' closure O))
    (hF_maps : Set.MapsTo F ((↑) '' closure O) E)
    (hF_comp : ∀ s ⊆ E, Bornology.IsBounded s → IsCompact (closure (F '' s))) :
    (∃ y ∈ (↑) '' closure O, F y = y) ∨
      (∃ y ∈ (↑) '' frontier O, ∃ μ ∈ Set.Ioo (0 : ℝ) 1, y = μ • F y) :=
  TauCeti.granasDugundji_nonlinearAlternative_bounded hE_closed hE_conv hE_bdd h0E hO h0O
    hF_cont hF_maps hF_comp

/-- Leray–Schauder fixed-point alternative on an open neighborhood $U$ of $0$ in `LakePath S`
mapping $\overline{U}$ into a closed convex set $E \ni 0$, specializing
`TauCeti.granasDugundji_nonlinearAlternative_open`. -/
theorem leraySchauder_open_lakePath {S : ℝ} {E : Set (LakePath S)}
    (hE_closed : IsClosed E) (hE_conv : Convex ℝ E) (h0E : (0 : LakePath S) ∈ E)
    {U : Set (LakePath S)} (hU : IsOpen U) (h0U : (0 : LakePath S) ∈ U)
    {F : LakePath S → LakePath S} (hF_cont : ContinuousOn F (closure U))
    (hF_maps : Set.MapsTo F (closure U) E)
    (hF_comp : IsCompact (closure (F '' closure U))) :
    (∃ y ∈ closure U, F y = y) ∨
      (∃ y ∈ frontier U, ∃ μ ∈ Set.Ioo (0 : ℝ) 1, y = μ • F y) :=
  TauCeti.granasDugundji_nonlinearAlternative_open hE_closed hE_conv h0E hU h0U hF_cont hF_maps
    hF_comp

end LeraySchauder

/-! ### Counterexample to Literal Theorem 2 (`\label{th33}`) for `0 < θ < 1`, `σ = 1` -/

section Counterexample

private lemma clamp_h_bounds (u : ℝ) :
    let h := fun t : ℝ ↦ t - (3 / 10 : ℝ) * max (-1 : ℝ) (min 1 (5 * t))
    (h u < -1 / 10 → u < -1 / 5) ∧ (1 / 10 < h u → 1 / 5 < u) := by
  intro h
  constructor <;> intro hhu <;> by_contra! hu
  · by_cases h1 : 1 ≤ 5 * u
    · have hh : h u = u - 3 / 10 := by
        simp only [h, min_eq_left h1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]; ring
      linarith
    · have hh : h u = -(1 / 2) * u := by
        simp only [h, min_eq_right (le_of_not_ge h1), max_eq_right (by linarith : (-1 : ℝ) ≤ 5 * u)]
        ring
      linarith
  · by_cases h1 : 5 * u ≤ -1
    · have hh : h u = u + 3 / 10 := by
        simp only [h, min_eq_right (by linarith : 5 * u ≤ 1), max_eq_left h1]; ring
      linarith
    · have hh : h u = -(1 / 2) * u := by
        simp only [h, min_eq_right (by linarith : 5 * u ≤ 1), max_eq_right (le_of_not_ge h1)]
        ring
      linarith

private lemma abConst_one_half_bounds :
    (3 / 4 : ℝ) < abConst (1 / 2) ∧ abConst (1 / 2) < 1 := by
  have hsqrt_lo : (3 / 2 : ℝ) < √Real.pi := Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hsqrt_hi : √Real.pi < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have hab_val : abConst (1 / 2) = 1 / 2 + 1 / (2 * √Real.pi) := by
    rw [abConst_def, Real.Gamma_one_half_eq]; ring
  rw [hab_val]
  have hlo : (1 / 4 : ℝ) < 1 / (2 * √Real.pi) := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
  have hhi : 1 / (2 * √Real.pi) < 1 / 3 := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
  exact ⟨by linarith, by linarith⟩

/-- Counterexample showing that the literal statement of `\label{th33}` fails for arbitrary
continuous $\mathbb{Q}$ when $0 < \theta < 1$ and $\sigma = 1$: with $S = 10^{-4}$,
$\theta = 1/2$, $\sigma = 1$, $K_0 = 0$, $\varphi \equiv 1$, $A \equiv 1$, and $\omega = 10$,
there exists a jointly continuous kernel $\mathbb{Q} : \mathbb{R} \times \mathbb{R}^3 \to
\mathbb{R}^3$ satisfying (P1) and (P2) (`\eqref{eqK}`) for which `generalFfmlMap` has no fixed
point in `LakePath S`. -/
theorem exists_counterexample_thm33_literal :
    ∃ (S θ : ℝ) (hS : 0 < S) (hθ0 : 0 < θ) (K₀ : LakeState)
      (Q : ℝ → LakeState → LakeState)
      (hQ : Continuous (fun p : ℝ × LakeState ↦ Q p.1 p.2))
      (φ A : ℝ → ℝ) (ω : ℝ),
      θ < 1 ∧ 0 < ω ∧
      ContinuousOn φ (Set.Icc 0 S) ∧
      (∀ s ∈ Set.Icc 0 S, 0 ≤ φ s) ∧
      BddAbove ((fun s ↦ |φ s|) '' Set.Icc 0 S) ∧
      ContinuousOn A (Set.Ici 0) ∧
      Monotone A ∧
      (∀ r, 0 ≤ r → 0 < A r) ∧
      (∀ s ∈ Set.Icc 0 S, ∀ x : LakeState, ‖Q s x‖ ≤ φ s * A ‖x‖) ∧
      ‖K₀‖ + ffmlCoeff θ 1 S * sSup ((fun s ↦ |φ s|) '' Set.Icc 0 S) * A ω < ω ∧
      1 < ω / (‖K₀‖ + ffmlCoeff θ 1 S * sSup ((fun s ↦ |φ s|) '' Set.Icc 0 S) * A ω) ∧
      ¬ ∃ K : LakePath S,
        generalFfmlMap Q θ 1 S hS.le hθ0 zero_lt_one (Or.inr rfl)
          (hQ.continuousOn.mono (Set.subset_univ _)) K₀ K = K := by
  let S : ℝ := 1 / 10000
  let θ : ℝ := 1 / 2
  have hS : 0 < S := by norm_num [S]
  have hθ0 : 0 < θ := by norm_num [θ]
  let κ : ℝ := (1 / 2 : ℝ) / abConst (1 / 2)
  obtain ⟨hab_lo, hab_hi⟩ := abConst_one_half_bounds
  have hκ_lo : (1 / 2 : ℝ) < κ := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have hκ_hi : κ < 2 / 3 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  let h : ℝ → ℝ := fun u ↦ u - (3 / 10 : ℝ) * max (-1 : ℝ) (min 1 (5 * u))
  let b : ℝ → ℝ := fun s ↦ -(3 / 20 : ℝ) + (3 / 10 : ℝ) * max (0 : ℝ) (min 1 (s / S))
  let Q : ℝ → LakeState → LakeState := fun s x ↦ lakeVec ((x 0 - h (x 0) + b s) / κ) 0 0
  have hQ_cont : Continuous (fun p : ℝ × LakeState ↦ Q p.1 p.2) := by
    have hx0 : Continuous fun p : ℝ × LakeState ↦ p.2 0 :=
      (continuous_apply (0 : Fin 3)).comp ((PiLp.continuous_ofLp 1 _).comp continuous_snd)
    have hh : Continuous h := continuous_id.sub (continuous_const.mul
      (continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))))
    have hb : Continuous b := continuous_const.add (continuous_const.mul
      (continuous_const.max (continuous_const.min (continuous_id.div_const S))))
    exact Continuous.lakeVec (((hx0.sub (hh.comp hx0)).add (hb.comp continuous_fst)).div_const κ)
      continuous_const continuous_const
  have hQ_norm : ∀ s x, ‖Q s x‖ ≤ 1 := by
    intro s x
    have hxh : |x 0 - h (x 0)| ≤ 3 / 10 := by
      have heq : x 0 - h (x 0) = (3 / 10 : ℝ) * max (-1 : ℝ) (min 1 (5 * x 0)) := by
        dsimp only [h]; ring
      rw [heq, abs_mul, abs_of_nonneg (by norm_num)]
      have habs : |max (-1 : ℝ) (min 1 (5 * x 0))| ≤ 1 :=
        abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      linarith
    have hb_bd : |b s| ≤ 3 / 20 := by
      have hm1 : (0 : ℝ) ≤ max (0 : ℝ) (min 1 (s / S)) := le_max_left _ _
      have hm2 : max (0 : ℝ) (min 1 (s / S)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      dsimp only [b]; rw [abs_le]; constructor <;> linarith
    have hnum : |x 0 - h (x 0) + b s| ≤ 9 / 20 := (abs_add_le _ _).trans (by linarith)
    rw [show Q s x = lakeVec ((x 0 - h (x 0) + b s) / κ) 0 0 from rfl, norm_lakeVec]
    simp only [abs_zero, add_zero, abs_div, abs_of_pos (by linarith : 0 < κ)]
    rw [div_le_one (by linarith)]
    linarith
  have hsSup_one : sSup ((fun _ : ℝ ↦ |(1 : ℝ)|) '' Set.Icc 0 S) = 1 := by
    have himg : (fun _ : ℝ ↦ |(1 : ℝ)|) '' Set.Icc 0 S = {1} := by
      ext y
      simp only [abs_one, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ⟨le_rfl, hS.le⟩, hy.symm⟩⟩
    rw [himg, csSup_singleton]
  have hS_sqrt : S ^ (1 / 2 : ℝ) = 1 / 100 := by
    rw [show S = (1 / 100 : ℝ) ^ 2 by norm_num [S], ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num)]
  have hsqrt_lo : (3 / 2 : ℝ) < √Real.pi := Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hcoeff_lt : ffmlCoeff θ 1 S < 1 := by
    have hκ_eq : (1 - θ) / abConst θ = κ := by simp only [θ, κ]; norm_num
    rw [ffmlCoeff_one_right hθ0 S, hκ_eq, show θ = 1 / 2 from rfl, hS_sqrt,
      Real.Gamma_one_half_eq]
    have hprod : (9 / 8 : ℝ) < abConst (1 / 2) * √Real.pi := by nlinarith
    have h2 : (1 / 100 : ℝ) / (abConst (1 / 2) * √Real.pi) < 1 / 100 :=
      div_lt_self (by norm_num) (by linarith)
    linarith
  have hcoeff_pos : 0 < ffmlCoeff θ 1 S :=
    ffmlCoeff_pos hθ0 (by norm_num [θ]) zero_lt_one hS
  refine ⟨S, θ, hS, hθ0, 0, Q, hQ_cont, (fun _ ↦ 1), (fun _ ↦ 1), 10, by norm_num [θ],
    by norm_num, continuousOn_const, fun _ _ ↦ zero_le_one,
    ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num⟩, continuousOn_const, monotone_const,
    fun _ _ ↦ zero_lt_one, fun s _ x ↦ by simpa using hQ_norm s x, ?_, ?_, ?_⟩
  · rw [hsSup_one, norm_zero, zero_add, mul_one, mul_one]; linarith
  · rw [hsSup_one, norm_zero, zero_add, mul_one, mul_one, one_lt_div hcoeff_pos]; linarith
  · rintro ⟨K, hK⟩
    let u : ℝ → ℝ := fun s ↦ K (Set.projIcc 0 S hS.le s) 0
    have hu_cont : Continuous u :=
      ((continuous_apply (0 : Fin 3)).comp (PiLp.continuous_ofLp 1 _)).comp
        (K.continuous.comp continuous_projIcc)
    let I : ℝ → ℝ := fun s ↦ ((θ / (abConst θ * Real.Gamma θ)) •
      ∫ w in (0 : ℝ)..s, (w ^ ((1 : ℝ) - 1) * (s - w) ^ (θ - 1)) •
        Q w (K (Set.projIcc 0 S hS.le w))) 0
    have hfixed : ∀ s ∈ Set.Icc 0 S, h (u s) = b s + I s := by
      intro s hs
      have hKs := congrArg (fun M : LakePath S ↦ M ⟨s, hs⟩ 0) hK
      simp only [generalFfmlMap_apply, generalFfmlRaw_def, zero_add, ffmlIntegral_def] at hKs
      have hproj : Set.projIcc 0 S hS.le s = ⟨s, hs⟩ := Set.projIcc_of_mem hS.le hs
      have hκ_mul : ((1 - θ) * 1 * s ^ ((1 : ℝ) - 1) / abConst θ) *
          (Q s (K (Set.projIcc 0 S hS.le s)) 0) = u s - h (u s) + b s := by
        simp only [sub_self, Real.rpow_zero, mul_one]
        have hq0 : Q s (K (Set.projIcc 0 S hS.le s)) 0 = (u s - h (u s) + b s) / κ := by
          simp only [Q, lakeVec_zero, u]
        have hκ_eq : (1 - θ) / abConst θ = κ := by simp only [θ, κ]; norm_num
        rw [hq0, hκ_eq, mul_div_cancel₀ _ (by linarith : κ ≠ 0)]
      have hKs' : u s = I s + ((1 - θ) * 1 * s ^ ((1 : ℝ) - 1) / abConst θ) *
          (Q s (K (Set.projIcc 0 S hS.le s)) 0) := by
        have := hKs.symm
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one] at this
        simpa [u, hproj, I] using this
      linarith
    have hI0 : I 0 = 0 := by simp [I]
    have hI_bd : ∀ s ∈ Set.Icc 0 S, |I s| ≤ 1 / 50 := by
      intro s hs
      have hint_norm : ‖∫ w in (0 : ℝ)..s, (w ^ ((1 : ℝ) - 1) * (s - w) ^ (θ - 1)) •
          Q w (K (Set.projIcc 0 S hS.le w))‖ ≤ 2 * s ^ (1 / 2 : ℝ) := by
        have h1 := norm_integral_sub_rpow_smul_le hθ0 hs.1
          fun w _ ↦ hQ_norm w (K (Set.projIcc 0 S hS.le w))
        rw [show θ = 1 / 2 from rfl] at h1
        simpa only [sub_self, Real.rpow_zero, one_mul] using h1.trans_eq (by ring)
      have hsc_nn : 0 ≤ θ / (abConst θ * Real.Gamma θ) := by
        have hG : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
        positivity
      have hs_pow : s ^ (1 / 2 : ℝ) ≤ S ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hs.1 hs.2 (by norm_num)
      calc |I s|
          ≤ ‖(θ / (abConst θ * Real.Gamma θ)) •
              ∫ w in (0 : ℝ)..s, (w ^ ((1 : ℝ) - 1) * (s - w) ^ (θ - 1)) •
                Q w (K (Set.projIcc 0 S hS.le w))‖ := abs_apply_le_norm_lakeState _ 0
        _ = (θ / (abConst θ * Real.Gamma θ)) *
              ‖∫ w in (0 : ℝ)..s, (w ^ ((1 : ℝ) - 1) * (s - w) ^ (θ - 1)) •
                Q w (K (Set.projIcc 0 S hS.le w))‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc_nn]
        _ ≤ (θ / (abConst θ * Real.Gamma θ)) * (2 * s ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hint_norm hsc_nn
        _ = s ^ (1 / 2 : ℝ) / (abConst (1 / 2) * √Real.pi) := by
            rw [show θ = 1 / 2 from rfl, Real.Gamma_one_half_eq]; ring
        _ ≤ (1 / 100 : ℝ) / 1 :=
            div_le_div₀ (by norm_num) (hs_pow.trans_eq hS_sqrt) (by norm_num) (by nlinarith)
        _ ≤ 1 / 50 := by norm_num
    have hb0 : b 0 = -3 / 20 := by simp [b, zero_div]; norm_num
    have hbS : b S = 3 / 20 := by simp only [b, div_self hS.ne']; norm_num
    have hu0 : u 0 < -1 / 5 := (clamp_h_bounds (u 0)).1 <| by
      change h (u 0) < -1 / 10; rw [hfixed 0 ⟨le_rfl, hS.le⟩, hb0, hI0]; norm_num
    have huS : 1 / 5 < u S := (clamp_h_bounds (u S)).2 <| by
      change 1 / 10 < h (u S); rw [hfixed S ⟨hS.le, le_rfl⟩, hbS]
      linarith [(abs_le.mp (hI_bd S ⟨hS.le, le_rfl⟩)).1]
    obtain ⟨s₂, hs₂, hus₂⟩ := intermediate_value_Icc hS.le hu_cont.continuousOn
      ⟨(by linarith : u 0 ≤ 1 / 5), (by linarith : (1 / 5 : ℝ) ≤ u S)⟩
    obtain ⟨s₁, hs₁, hus₁⟩ := intermediate_value_Icc hs₂.1
      (hu_cont.continuousOn.mono (Set.Icc_subset_Icc_right hs₂.2))
      ⟨(by linarith : u 0 ≤ -1 / 5), (by linarith [hus₂] : (-1 / 5 : ℝ) ≤ u s₂)⟩
    have hb_mono : b s₁ ≤ b s₂ := by
      dsimp only [b]; have hle := div_le_div_of_nonneg_right hs₁.2 hS.le; gcongr
    have hh_neg : h (-1 / 5) = 1 / 10 := by norm_num [h]
    have hh_pos : h (1 / 5) = -1 / 10 := by norm_num [h]
    have hs₁_mem : s₁ ∈ Set.Icc 0 S := ⟨hs₁.1, hs₁.2.trans hs₂.2⟩
    have h1 : 1 / 10 = b s₁ + I s₁ := by rw [← hh_neg, ← hus₁]; exact hfixed s₁ hs₁_mem
    have h2 : -1 / 10 = b s₂ + I s₂ := by rw [← hh_pos, ← hus₂]; exact hfixed s₂ hs₂
    have hI1 := (abs_le.mp (hI_bd s₁ hs₁_mem)).2
    have hI2 := (abs_le.mp (hI_bd s₂ hs₂)).1
    linarith

end Counterexample

/-! ### Repaired Regime A (`θ = 1`, `σ > 0`, General `Q`) -/

section RegimeA

private lemma exists_bound_norm_continuousOn_kernel {Q : ℝ → LakeState → LakeState} {S : ℝ}
    (hQ : ContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) (Set.Icc 0 S ×ˢ Set.univ))
    (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc 0 S, ∀ x ∈ Metric.closedBall (0 : LakeState) (max R 0),
      ‖Q s x‖ ≤ M := by
  have hC : IsCompact (Set.Icc (0 : ℝ) S ×ˢ Metric.closedBall (0 : LakeState) (max R 0)) :=
    isCompact_Icc.prod (isCompact_closedBall 0 (max R 0))
  obtain ⟨M₀, hM₀⟩ := hC.exists_bound_of_continuousOn
    (hQ.mono fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩)
  exact ⟨max M₀ 0, le_max_right _ _, fun s hs x hx ↦
    (hM₀ (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)⟩

/-- Arzelà–Ascoli compactness of the closure of the image of any closed ball under
`generalFfmlMap` at $\theta = 1$, $\sigma > 0$. -/
theorem isCompact_closure_generalFfmlMap_image_one_left (Q : ℝ → LakeState → LakeState)
    {σ S : ℝ} (hS : 0 ≤ S) (hσ0 : 0 < σ)
    (hQ : ContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) (Set.Icc 0 S ×ˢ Set.univ))
    (K₀ : LakeState) (R : ℝ) :
    IsCompact (closure (generalFfmlMap Q 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hQ K₀ ''
      Metric.closedBall 0 R)) := by
  let F := generalFfmlMap Q 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hQ K₀
  obtain ⟨M, hM0, hM⟩ := exists_bound_norm_continuousOn_kernel hQ R
  have hbd_img : ∀ K ∈ Metric.closedBall (0 : LakePath S) R,
      ∀ s : Set.Icc (0 : ℝ) S, ‖Q s.1 (K s)‖ ≤ M := by
    intro K hK s
    refine hM s.1 s.2 (K s) ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hK ⊢
    exact (norm_lakePath_apply_le K s).trans (hK.trans (le_max_left R 0))
  refine isCompact_closure_lakePath_of_uniform ?_ ?_
  · refine ⟨‖K₀‖ + ffmlCoeff 1 σ S * M, ?_⟩
    rintro _ ⟨K, hK, rfl⟩ s
    exact (norm_lakePath_apply_le _ s).trans
      (norm_generalFfmlMap_le Q 1 σ S hS zero_lt_one le_rfl hσ0 (Or.inl rfl) hQ K₀ K hM0
        (hbd_img K hK))
  · intro x₀
    refine ⟨fun x ↦ |x.1 ^ σ - x₀.1 ^ σ| * M, ?_, ?_⟩
    · have hrpow : Continuous fun x : Set.Icc (0 : ℝ) S ↦ x.1 ^ σ :=
        continuous_subtype_val.rpow_const fun _ ↦ Or.inr hσ0.le
      have hcont : Continuous fun x : Set.Icc (0 : ℝ) S ↦ |x.1 ^ σ - x₀.1 ^ σ| * M :=
        ((hrpow.sub continuous_const).abs).mul continuous_const
      simpa using (hcont.continuousAt (x := x₀)).tendsto
    · rintro x _ ⟨K, hK, rfl⟩
      have hdiff_le : ∀ {a b : Set.Icc (0 : ℝ) S}, a.1 ≤ b.1 →
          ‖F K a - F K b‖ ≤ (b.1 ^ σ - a.1 ^ σ) * M := by
        intro a b hab
        let g : ℝ → LakeState := fun w ↦ Q w (K (Set.projIcc 0 S hS w))
        have hg_cont : ContinuousOn g (Set.Icc 0 S) := continuousOn_kernel_comp Q hS hQ K
        have hi_a : IntervalIntegrable (fun w ↦ (w ^ (σ - 1)) • g w) volume 0 a.1 := by
          simpa using intervalIntegrable_ffml zero_lt_one hσ0 a.2.1
            (hg_cont.mono (Set.Icc_subset_Icc_right a.2.2))
        have hi_b : IntervalIntegrable (fun w ↦ (w ^ (σ - 1)) • g w) volume 0 b.1 := by
          simpa using intervalIntegrable_ffml zero_lt_one hσ0 b.2.1
            (hg_cont.mono (Set.Icc_subset_Icc_right b.2.2))
        have hdom : IntervalIntegrable (fun w : ℝ ↦ w ^ (σ - 1) * M) volume a.1 b.1 :=
          ((intervalIntegrable_rpow_sub_one hσ0 b.2.1).mono_set
            (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le b.2.1]
                exact Set.Icc_subset_Icc_left a.2.1)).mul_const M
        have hnorm_int : ‖∫ w in a.1..b.1, (w ^ (σ - 1)) • g w‖ ≤
            ((b.1 ^ σ - a.1 ^ σ) / σ) * M := by
          have h1 : ‖∫ w in a.1..b.1, (w ^ (σ - 1)) • g w‖ ≤
              ∫ w in a.1..b.1, w ^ (σ - 1) * M := by
            refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ hdom
            filter_upwards with w hw
            have hw0 : 0 ≤ w := a.2.1.trans hw.1.le
            have hwS : w ∈ Set.Icc 0 S := ⟨hw0, hw.2.trans b.2.2⟩
            have hker : 0 ≤ w ^ (σ - 1) := Real.rpow_nonneg hw0 _
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker]
            refine mul_le_mul_of_nonneg_left ?_ hker
            simpa [g, Set.projIcc_of_mem hS hwS] using hbd_img K hK ⟨w, hwS⟩
          have h2 : ∫ w in a.1..b.1, w ^ (σ - 1) * M = ((b.1 ^ σ - a.1 ^ σ) / σ) * M := by
            rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith)),
              sub_add_cancel]
          exact h1.trans_eq h2
        have hFa : F K a = K₀ + σ • ∫ w in (0 : ℝ)..a.1, (w ^ (σ - 1)) • g w := by
          simp [F, generalFfmlMap_apply, generalFfmlRaw_def, g]
        have hFb : F K b = K₀ + σ • ∫ w in (0 : ℝ)..b.1, (w ^ (σ - 1)) • g w := by
          simp [F, generalFfmlMap_apply, generalFfmlRaw_def, g]
        rw [hFa, hFb, add_sub_add_left_eq_sub, norm_sub_rev, ← smul_sub,
          intervalIntegral.integral_interval_sub_left hi_b hi_a,
          norm_smul, Real.norm_eq_abs, abs_of_pos hσ0]
        calc σ * ‖∫ w in a.1..b.1, (w ^ (σ - 1)) • g w‖
            ≤ σ * (((b.1 ^ σ - a.1 ^ σ) / σ) * M) := mul_le_mul_of_nonneg_left hnorm_int hσ0.le
          _ = (b.1 ^ σ - a.1 ^ σ) * M := by field_simp [hσ0.ne']
      rcases le_total x₀.1 x.1 with hle | hle
      · rw [dist_eq_norm]
        exact (hdiff_le hle).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hM0)
      · rw [dist_comm, dist_eq_norm]
        refine (hdiff_le hle).trans ?_
        dsimp only
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hM0

/-- Repaired `\label{th33}` in Regime A ($\theta = 1$, $\sigma > 0$, arbitrary continuous kernel
`Q`): under (P1) and (P2) (`\eqref{eqK}`), `generalFfmlMap` has a fixed point in the closed ball
$\overline{B}(0, \omega) \subset \mathrm{LakePath}\ S$. -/
theorem exists_fixedPoint_generalFfmlMap_one_left (Q : ℝ → LakeState → LakeState)
    {σ S : ℝ} (hS : 0 ≤ S) (hσ0 : 0 < σ)
    (hQ : ContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) (Set.Icc 0 S ×ˢ Set.univ))
    (K₀ : LakeState) {φ A : ℝ → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hφ_bdd : BddAbove ((fun s ↦ |φ s|) '' Set.Icc 0 S))
    (hA_mono : MonotoneOn A (Set.Ici 0)) (hA_pos : ∀ r, 0 ≤ r → 0 < A r)
    (hP1 : ∀ s ∈ Set.Icc 0 S, ∀ x : LakeState, ‖Q s x‖ ≤ φ s * A ‖x‖)
    (hP2 : ‖K₀‖ + S ^ σ * sSup ((fun s ↦ |φ s|) '' Set.Icc 0 S) * A ω < ω) :
    ∃ K ∈ Metric.closedBall (0 : LakePath S) ω,
      generalFfmlMap Q 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hQ K₀ K = K := by
  let F := generalFfmlMap Q 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hQ K₀
  have hcomp : IsCompact (closure (F '' closure (Metric.ball (0 : LakePath S) ω))) :=
    (isCompact_closure_generalFfmlMap_image_one_left Q hS hσ0 hQ K₀ ω).of_isClosed_subset
      isClosed_closure (closure_mono (Set.image_mono Metric.closure_ball_subset_closedBall))
  rcases leraySchauder_open_lakePath isClosed_univ convex_univ (Set.mem_univ 0)
      Metric.isOpen_ball (Metric.mem_ball_self hω)
      (continuous_generalFfmlMap Q 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hQ K₀).continuousOn
      (Set.mapsTo_univ _ _) hcomp with
    ⟨K, hK_mem, hK_fix⟩ | ⟨K, hK_bd, μ, hμ, hK_ray⟩
  · exact ⟨K, Metric.closure_ball_subset_closedBall hK_mem, hK_fix⟩
  · exfalso
    have hK_norm : ‖K‖ = ω := norm_frontier_ball_eq hK_bd
    let φstar : ℝ := sSup ((fun s ↦ |φ s|) '' Set.Icc 0 S)
    have hφ_nonneg : 0 ≤ φstar := (abs_nonneg _).trans (le_csSup hφ_bdd ⟨0, ⟨le_rfl, hS⟩, rfl⟩)
    have hA_nn : 0 ≤ A ω := (hA_pos ω hω.le).le
    have hbd_Q : ∀ s : Set.Icc (0 : ℝ) S, ‖Q s.1 (K s)‖ ≤ φstar * A ω := fun s ↦ by
      have hφ_le : φ s.1 ≤ φstar :=
        (le_abs_self (φ s.1)).trans (le_csSup hφ_bdd ⟨s.1, s.2, rfl⟩)
      have hAs_le : A ‖K s‖ ≤ A ω :=
        hA_mono (Set.mem_Ici.mpr (norm_nonneg _)) (Set.mem_Ici.mpr hω.le)
          ((norm_lakePath_apply_le K s).trans_eq hK_norm)
      calc ‖Q s.1 (K s)‖ ≤ φ s.1 * A ‖K s‖ := hP1 s.1 s.2 (K s)
        _ ≤ φstar * A ‖K s‖ := mul_le_mul_of_nonneg_right hφ_le (hA_pos _ (norm_nonneg _)).le
        _ ≤ φstar * A ω := mul_le_mul_of_nonneg_left hAs_le hφ_nonneg
    have hFK_norm : ‖F K‖ ≤ ‖K₀‖ + S ^ σ * φstar * A ω := by
      have h1 := norm_generalFfmlMap_le Q 1 σ S hS zero_lt_one le_rfl hσ0 (Or.inl rfl) hQ K₀ K
        (mul_nonneg hφ_nonneg hA_nn) hbd_Q
      rwa [ffmlCoeff_one_left hσ0, ← mul_assoc] at h1
    have hK_le : ‖K‖ ≤ ‖F K‖ := by
      calc ‖K‖ = ‖μ • F K‖ := congrArg norm hK_ray
        _ = μ * ‖F K‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ.1]
        _ ≤ ‖F K‖ := mul_le_of_le_one_left (norm_nonneg _) hμ.2.le
    linarith

/-- Specialization of `exists_fixedPoint_generalFfmlMap_one_left` to the compartmental system
`ffmlMap N c 1 σ S` under the small-interval condition
$S^\sigma \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) < 1$. -/
theorem exists_fixedPoint_ffmlMap_one_left_of_small (N : LakeNetwork) (c : ℝ → ℝ)
    {σ S : ℝ} (hS : 0 ≤ S) (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState)
    (hsmall : S ^ σ * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1) :
    ∃ K : LakePath S, ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ K = K := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_abs_continuousOn hc
  let L : ℝ := 2 * max (max N.lip₁ N.lip₂) N.lip₃
  have hL_nn : 0 ≤ L := mul_nonneg (by norm_num)
    (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  let A : ℝ → ℝ := fun r ↦ C + 1 + L * r
  let ω : ℝ := (‖K₀‖ + S ^ σ * (C + 1) + 1) / (1 - S ^ σ * L)
  have hden : 0 < 1 - S ^ σ * L := sub_pos.mpr hsmall
  have hω : 0 < ω := div_pos (by positivity) hden
  have hsSup1 : sSup ((fun _ : ℝ ↦ |(1 : ℝ)|) '' Set.Icc 0 S) = 1 := by
    have himg : (fun _ : ℝ ↦ |(1 : ℝ)|) '' Set.Icc 0 S = {1} := by
      ext y
      simp only [abs_one, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ⟨le_rfl, hS⟩, hy.symm⟩⟩
    rw [himg, csSup_singleton]
  have hP2 : ‖K₀‖ + S ^ σ * sSup ((fun _ : ℝ ↦ |(1 : ℝ)|) '' Set.Icc 0 S) * A ω < ω := by
    rw [hsSup1, mul_one]
    have hmul : (1 - S ^ σ * L) * ω = ‖K₀‖ + S ^ σ * (C + 1) + 1 := by
      dsimp only [ω]; field_simp [hden.ne']
    have hrew : ‖K₀‖ + S ^ σ * (C + 1 + L * ω) =
        ‖K₀‖ + S ^ σ * (C + 1) + (S ^ σ * L) * ω := by ring
    dsimp only [A]; linarith
  obtain ⟨K, _, hK⟩ := exists_fixedPoint_generalFfmlMap_one_left (N.rhs c) hS hσ0
    (N.continuousOn_rhs hc) K₀ hω ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num⟩
    (fun _ _ _ _ hxy ↦ by dsimp only [A]; gcongr) (fun r hr ↦ by dsimp only [A]; positivity)
    (fun s hs x ↦ by
      have h1 := N.norm_rhs_le c s x
      have hcs := hC s hs
      dsimp only [A, L]; linarith)
    hP2
  rw [generalFfmlMap_rhs_eq_ffmlMap (hc := hc)] at hK
  exact ⟨K, hK⟩

/-- Global existence for the compartmental polluted lake system `ffmlMap N c 1 σ S` at
$\theta = 1$ for ALL $S \ge 0$, $\sigma > 0$, continuous $c$, and $K_0$, via Leray–Schauder and
an a priori exponential bound from the substitution $\tau = w^\sigma$ and fractional Gronwall
(`MeasureTheory.fractional_gronwall_rpow_mittagLeffler`). -/
theorem exists_fixedPoint_ffmlMap_one_left (N : LakeNetwork) (c : ℝ → ℝ)
    {σ S : ℝ} (hS : 0 ≤ S) (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) :
    ∃ K : LakePath S, ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ K = K := by
  let F := ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_abs_continuousOn hc
  let L : ℝ := 2 * max (max N.lip₁ N.lip₂) N.lip₃
  have hL_nn : 0 ≤ L := mul_nonneg (by norm_num)
    (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  let c₀ : ℝ := ‖K₀‖ + C * S ^ σ
  have hc₀_nn : 0 ≤ c₀ := by positivity
  let ω : ℝ := c₀ * Real.exp (L * S ^ σ) + 1
  have hω : 0 < ω := by positivity
  have hF_eq : F = generalFfmlMap (N.rhs c) 1 σ S hS zero_lt_one hσ0 (Or.inl rfl)
      (N.continuousOn_rhs hc) K₀ := (generalFfmlMap_rhs_eq_ffmlMap N c 1 σ S hS zero_lt_one hσ0
    (Or.inl rfl) hc K₀).symm
  have hcomp : IsCompact (closure (F '' closure (Metric.ball (0 : LakePath S) ω))) := by
    rw [hF_eq]
    exact (isCompact_closure_generalFfmlMap_image_one_left (N.rhs c) hS hσ0
      (N.continuousOn_rhs hc) K₀ ω).of_isClosed_subset isClosed_closure
      (closure_mono (Set.image_mono Metric.closure_ball_subset_closedBall))
  rcases leraySchauder_open_lakePath isClosed_univ convex_univ (Set.mem_univ 0)
      Metric.isOpen_ball (Metric.mem_ball_self hω)
      (continuous_ffmlMap N c 1 σ S hS zero_lt_one le_rfl hσ0 (Or.inl rfl) hc K₀).continuousOn
      (Set.mapsTo_univ _ _) hcomp with
    ⟨K, _, hK_fix⟩ | ⟨K, hK_bd, μ, hμ, hK_ray⟩
  · exact ⟨K, hK_fix⟩
  · exfalso
    have hK_norm : ‖K‖ = ω := norm_frontier_ball_eq hK_bd
    let B : ℝ := S ^ σ
    have hB : 0 ≤ B := Real.rpow_nonneg hS σ
    let u : ℝ → ℝ := fun τ ↦ ‖K (Set.projIcc 0 S hS (τ ^ σ⁻¹))‖
    have hu_cont : ContinuousOn u (Set.Icc 0 B) :=
      (K.continuous.comp continuous_projIcc).norm.comp_continuousOn
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (inv_pos.mpr hσ0).le)
    have hstep_s : ∀ s ∈ Set.Icc (0 : ℝ) S,
        ‖K (Set.projIcc 0 S hS s)‖ ≤
          c₀ + L * (σ * ∫ w in (0 : ℝ)..s, w ^ (σ - 1) * ‖K (Set.projIcc 0 S hS w)‖) := by
      intro s hs
      have hKs := congrArg (fun M : LakePath S ↦ M ⟨s, hs⟩) hK_ray
      rw [ContinuousMap.smul_apply, ffmlMap_apply, ffmlRaw_def, ffmlIntegral_one_left] at hKs
      have hproj : Set.projIcc 0 S hS s = ⟨s, hs⟩ := Set.projIcc_of_mem hS hs
      have hint_ker := norm_integral_ker_affine_le (C := C) (L := L)
        (u := fun w ↦ ‖K (Set.projIcc 0 S hS w)‖)
        (g := fun w ↦ N.rhs c w (K (Set.projIcc 0 S hS w)))
        hs.1 (intervalIntegrable_rpow_sub_one hσ0 hs.1)
        (fun w hw ↦ Real.rpow_nonneg hw.1.le _)
        (K.continuous.comp continuous_projIcc).norm.continuousOn
        (fun w hw ↦ by
          have hwS : w ∈ Set.Icc 0 S := ⟨hw.1, hw.2.trans hs.2⟩
          have h1 := N.norm_rhs_le c w (K (Set.projIcc 0 S hS w))
          have hcw := hC w hwS
          dsimp only [L]; linarith)
      rw [integral_rpow_sub_one hσ0] at hint_ker
      have hs_pow : s ^ σ ≤ S ^ σ := Real.rpow_le_rpow hs.1 hs.2 hσ0.le
      calc ‖K (Set.projIcc 0 S hS s)‖ = ‖K ⟨s, hs⟩‖ := by rw [hproj]
        _ = μ * ‖K₀ + σ • ∫ w in (0 : ℝ)..s,
              (w ^ (σ - 1)) • N.rhs c w (K (Set.projIcc 0 S hS w))‖ := by
            rw [hKs, norm_smul, Real.norm_eq_abs, abs_of_pos hμ.1]
        _ ≤ ‖K₀‖ + σ * ‖∫ w in (0 : ℝ)..s,
              (w ^ (σ - 1)) • N.rhs c w (K (Set.projIcc 0 S hS w))‖ := by
            refine (mul_le_of_le_one_left (norm_nonneg _) hμ.2.le).trans
              ((norm_add_le _ _).trans ?_)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ0]
        _ ≤ ‖K₀‖ + σ * (C * (s ^ σ / σ) + L * ∫ w in (0 : ℝ)..s,
              w ^ (σ - 1) * ‖K (Set.projIcc 0 S hS w)‖) := by gcongr
        _ = ‖K₀‖ + C * s ^ σ + L * (σ * ∫ w in (0 : ℝ)..s,
              w ^ (σ - 1) * ‖K (Set.projIcc 0 S hS w)‖) := by
            field_simp [hσ0.ne']; ring
        _ ≤ c₀ + L * (σ * ∫ w in (0 : ℝ)..s,
              w ^ (σ - 1) * ‖K (Set.projIcc 0 S hS w)‖) := by dsimp only [c₀]; gcongr
    have hchg : ∀ s ∈ Set.Icc (0 : ℝ) S,
        σ * ∫ w in (0 : ℝ)..s, w ^ (σ - 1) * ‖K (Set.projIcc 0 S hS w)‖ =
          ∫ τ in (0 : ℝ)..(s ^ σ), u τ := by
      intro s hs
      have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        (a := (0 : ℝ)) (b := s) (f := fun w ↦ w ^ σ) (f' := fun w ↦ σ * w ^ (σ - 1)) (g := u)
        (by rw [Set.uIcc_of_le hs.1]; exact continuousOn_id.rpow_const fun _ _ ↦ Or.inr hσ0.le)
        (fun w hw ↦ by
          rw [min_eq_left hs.1, max_eq_right hs.1] at hw
          exact Real.hasDerivAt_rpow_const (Or.inl hw.1.ne'))
        (fun w hw ↦ by
          rw [min_eq_left hs.1, max_eq_right hs.1] at hw
          exact mul_nonneg hσ0.le (Real.rpow_nonneg hw.1.le _))
      rw [Real.zero_rpow hσ0.ne'] at hsub
      rw [← hsub, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [Set.uIcc_of_le hs.1] at hw
      simp only [Function.comp_apply, u, Real.rpow_rpow_inv hw.1 hσ0.ne']; ring
    have hstep_u : ∀ r ∈ Set.Ioc 0 B,
        u r ≤ c₀ * r ^ ((1 : ℝ) - 1) + L * ∫ τ in (0 : ℝ)..r, (r - τ) ^ ((1 : ℝ) - 1) * u τ := by
      intro r hr
      let s : ℝ := r ^ σ⁻¹
      have hs0 : 0 ≤ s := Real.rpow_nonneg hr.1.le _
      have hsS : s ≤ S := (Real.rpow_le_rpow hr.1.le hr.2 (inv_pos.mpr hσ0).le).trans_eq
        (Real.rpow_rpow_inv hS hσ0.ne')
      have hu_eq := hstep_s s ⟨hs0, hsS⟩
      rw [hchg s ⟨hs0, hsS⟩, Real.rpow_inv_rpow hr.1.le hσ0.ne'] at hu_eq
      simpa using hu_eq
    have hu_gron : ∀ τ ∈ Set.Icc 0 B, u τ ≤ c₀ * Real.exp (L * B) := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
      · have hexp : 1 ≤ Real.exp (L * B) := Real.one_le_exp (mul_nonneg hL_nn hB)
        have h0 := hstep_s 0 ⟨le_rfl, hS⟩
        simp only [intervalIntegral.integral_same, mul_zero, add_zero] at h0
        calc u 0 ≤ c₀ := by simpa [u, Real.zero_rpow (inv_pos.mpr hσ0).ne'] using h0
          _ ≤ c₀ * Real.exp (L * B) := le_mul_of_one_le_right hc₀_nn hexp
      · have hgr := MeasureTheory.fractional_gronwall_rpow_mittagLeffler
          zero_lt_one zero_lt_one hc₀_nn (fun _ _ ↦ norm_nonneg _)
          (hu_cont.intervalIntegrable_of_Icc hB) (fun _ _ ↦ hL_nn) monotoneOn_const hstep_u
          ⟨hτ_pos, hτ.2⟩ le_rfl
        simp only [Real.Gamma_one, mul_one, sub_self, Real.rpow_zero, Real.rpow_one,
          Real.mittagLeffler_one_one] at hgr
        exact hgr.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hL_nn)) hc₀_nn)
    have hK_le : ‖K‖ ≤ c₀ * Real.exp (L * B) := by
      rw [ContinuousMap.norm_le _ (mul_nonneg hc₀_nn (Real.exp_pos _).le)]
      intro s
      have hs_pow : s.1 ^ σ ∈ Set.Icc 0 B :=
        ⟨Real.rpow_nonneg s.2.1 σ, Real.rpow_le_rpow s.2.1 s.2.2 hσ0.le⟩
      simpa [u, Real.rpow_rpow_inv s.2.1 hσ0.ne', Set.projIcc_of_mem hS s.2] using
        hu_gron (s.1 ^ σ) hs_pow
    linarith

/-- Global existence for the Biazar polluted lake system `biazarLakeNetwork` at $\theta = 1$ for
all $S \ge 0$, $\sigma > 0$, continuous $c$, and $K_0$. -/
theorem exists_fixedPoint_biazar_one_left (c : ℝ → ℝ) {σ S : ℝ} (hS : 0 ≤ S) (hσ0 : 0 < σ)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    ∃ K : LakePath S,
      ffmlMap biazarLakeNetwork c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ K = K :=
  exists_fixedPoint_ffmlMap_one_left biazarLakeNetwork c hS hσ0 hc K₀

end RegimeA

/-! ### Repaired Regime B (`σ = 1`, `θ ∈ (0, 1]`, Compartmental Affine System) -/

section RegimeB

/-- Linear compartmental operator $L_{\mathrm{net}} : \mathrm{LakeState} \to_L \mathrm{LakeState}$
such that $\mathbb{Q}(s, x) = L_{\mathrm{net}}(x) + (c(s), 0, 0)^T$. -/
noncomputable def rhsLinear (N : LakeNetwork) : LakeState →L[ℝ] LakeState :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ N.rhs 0 0 x
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;>
          simp [LakeNetwork.rhs_def, LakeNetwork.rhs₁_def, LakeNetwork.rhs₂_def,
            LakeNetwork.rhs₃_def] <;> ring
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;>
          simp [LakeNetwork.rhs_def, LakeNetwork.rhs₁_def, LakeNetwork.rhs₂_def,
            LakeNetwork.rhs₃_def] <;> ring }
    (2 * max (max N.lip₁ N.lip₂) N.lip₃)
    (fun x ↦ by
      have h := N.norm_rhs_le 0 0 x
      simpa [Pi.zero_apply, abs_zero, zero_add] using h)

/-- Pointwise evaluation of `PollutedLake.rhsLinear`. -/
@[simp, grind =] lemma rhsLinear_apply (N : LakeNetwork) (x : LakeState) :
    rhsLinear N x = N.rhs 0 0 x := rfl

/-- Decomposition of the compartmental right-hand side into its linear part `rhsLinear N` and
the external forcing vector `lakeVec (c s) 0 0`. -/
theorem rhs_eq_rhsLinear_add (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ) (x : LakeState) :
    N.rhs c s x = rhsLinear N x + lakeVec (c s) 0 0 := by
  ext i; fin_cases i <;>
    simp [rhsLinear_apply, LakeNetwork.rhs_def, LakeNetwork.rhs₁_def, LakeNetwork.rhs₂_def,
      LakeNetwork.rhs₃_def]; ring

/-- Operator norm bound for `rhsLinear N`: $\|L_{\mathrm{net}}\| \le
2 \max(\alpha_1, \alpha_2, \alpha_3)$. -/
theorem norm_rhsLinear_le (N : LakeNetwork) :
    ‖rhsLinear N‖ ≤ 2 * max (max N.lip₁ N.lip₂) N.lip₃ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (by norm_num)
      (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))) _

/-- Invertibility of $I - \frac{1 - \theta}{\mathcal{AB}(\theta)} L_{\mathrm{net}}$ in
$\mathrm{LakeState} \to_L \mathrm{LakeState}$ via Neumann series whenever
$\frac{1 - \theta}{\mathcal{AB}(\theta)} \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) < 1$. -/
theorem isUnit_sub_smul_rhsLinear (N : LakeNetwork) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hsmall : ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1) :
    IsUnit (ContinuousLinearMap.id ℝ LakeState - ((1 - θ) / abConst θ) • rhsLinear N) := by
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1
  have hκ_nn : 0 ≤ (1 - θ) / abConst θ := div_nonneg (sub_nonneg.mpr hθ1) hab.le
  have hnorm : ‖ContinuousLinearMap.id ℝ LakeState -
      (ContinuousLinearMap.id ℝ LakeState - ((1 - θ) / abConst θ) • rhsLinear N).comp
        (ContinuousLinearMap.id ℝ LakeState)‖ < 1 := by
    rw [ContinuousLinearMap.comp_id, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hκ_nn]
    calc ((1 - θ) / abConst θ) * ‖rhsLinear N‖
        ≤ ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃) :=
          mul_le_mul_of_nonneg_left (norm_rhsLinear_le N) hκ_nn
      _ < 1 := hsmall
  simpa using isUnit_comp_of_norm_id_sub_lt_one hnorm

private lemma norm_sub_integral_rpow_smul_le {θ S M s v : ℝ} {g : ℝ → LakeState}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hs0 : 0 ≤ s) (hsv : s ≤ v) (hvS : v ≤ S)
    (hg : ContinuousOn g (Set.Icc 0 S)) (hg_bd : ∀ w ∈ Set.Icc 0 S, ‖g w‖ ≤ M) :
    ‖(∫ w in (0 : ℝ)..v, ((v - w) ^ (θ - 1)) • g w) -
        (∫ w in (0 : ℝ)..s, ((s - w) ^ (θ - 1)) • g w)‖ ≤ (2 * M / θ) * (v - s) ^ θ := by
  have hv0 : 0 ≤ v := hs0.trans hsv
  have hfv_v : IntervalIntegrable (fun w ↦ ((v - w) ^ (θ - 1)) • g w) volume 0 v := by
    simpa using intervalIntegrable_ffml hθ0 zero_lt_one hv0
      (hg.mono (Set.Icc_subset_Icc_right hvS))
  have hfs_s : IntervalIntegrable (fun w ↦ ((s - w) ^ (θ - 1)) • g w) volume 0 s := by
    simpa using intervalIntegrable_ffml hθ0 zero_lt_one hs0
      (hg.mono (Set.Icc_subset_Icc_right (hsv.trans hvS)))
  have hfv_s : IntervalIntegrable (fun w ↦ ((v - w) ^ (θ - 1)) • g w) volume 0 s :=
    hfv_v.mono_set
      (by rw [Set.uIcc_of_le hs0, Set.uIcc_of_le hv0]; exact Set.Icc_subset_Icc_right hsv)
  have hfv_sv : IntervalIntegrable (fun w ↦ ((v - w) ^ (θ - 1)) • g w) volume s v :=
    hfv_v.mono_set
      (by rw [Set.uIcc_of_le hsv, Set.uIcc_of_le hv0]; exact Set.Icc_subset_Icc_left hs0)
  have hsplit : (∫ w in (0 : ℝ)..v, ((v - w) ^ (θ - 1)) • g w) -
      (∫ w in (0 : ℝ)..s, ((s - w) ^ (θ - 1)) • g w) =
      (∫ w in (0 : ℝ)..s, ((v - w) ^ (θ - 1) - (s - w) ^ (θ - 1)) • g w) +
      (∫ w in s..v, ((v - w) ^ (θ - 1)) • g w) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hfv_s hfv_sv, add_sub_right_comm,
      ← intervalIntegral.integral_sub hfv_s hfs_s]
    congr 1; refine intervalIntegral.integral_congr fun w _ ↦ ?_; rw [sub_smul]
  have hker_vs : IntervalIntegrable (fun w : ℝ ↦ (v - w) ^ (θ - 1)) volume 0 s :=
    (intervalIntegrable_sub_rpow_sub_one hθ0 hv0).mono_set
      (by rw [Set.uIcc_of_le hs0, Set.uIcc_of_le hv0]; exact Set.Icc_subset_Icc_right hsv)
  have hker_sv : IntervalIntegrable (fun w : ℝ ↦ (v - w) ^ (θ - 1)) volume s v :=
    (intervalIntegrable_sub_rpow_sub_one hθ0 hv0).mono_set
      (by rw [Set.uIcc_of_le hsv, Set.uIcc_of_le hv0]; exact Set.Icc_subset_Icc_left hs0)
  have hterm2 : ‖∫ w in s..v, ((v - w) ^ (θ - 1)) • g w‖ ≤ (M / θ) * (v - s) ^ θ := by
    have hnorm : ‖∫ w in s..v, ((v - w) ^ (θ - 1)) • g w‖ ≤
        ∫ w in s..v, (v - w) ^ (θ - 1) * M := by
      refine intervalIntegral.norm_integral_le_of_norm_le hsv ?_ (hker_sv.mul_const M)
      filter_upwards with w hw
      have hw_ker : 0 ≤ (v - w) ^ (θ - 1) := Real.rpow_nonneg (sub_nonneg.mpr hw.2) _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_ker]
      exact mul_le_mul_of_nonneg_left (hg_bd w ⟨hs0.trans hw.1.le, hw.2.trans hvS⟩) hw_ker
    rw [intervalIntegral.integral_mul_const, integral_sub_rpow_sub_one hθ0] at hnorm
    exact hnorm.trans_eq (by ring)
  have hterm1 : ‖∫ w in (0 : ℝ)..s, ((v - w) ^ (θ - 1) - (s - w) ^ (θ - 1)) • g w‖ ≤
      (M / θ) * (v - s) ^ θ := by
    have hne : ∀ᵐ w ∂volume, w ≠ s := by rw [ae_iff]; simp
    have hnorm : ‖∫ w in (0 : ℝ)..s, ((v - w) ^ (θ - 1) - (s - w) ^ (θ - 1)) • g w‖ ≤
        ∫ w in (0 : ℝ)..s, ((s - w) ^ (θ - 1) - (v - w) ^ (θ - 1)) * M := by
      refine intervalIntegral.norm_integral_le_of_norm_le hs0 ?_
        (((intervalIntegrable_sub_rpow_sub_one hθ0 hs0).sub hker_vs).mul_const M)
      filter_upwards [hne] with w hws hw
      have hle : (v - w) ^ (θ - 1) ≤ (s - w) ^ (θ - 1) :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (lt_of_le_of_ne hw.2 hws))
          (by linarith) (by linarith [hθ1])
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact mul_le_mul_of_nonneg_left (hg_bd w ⟨hw.1.le, hw.2.trans (hsv.trans hvS)⟩)
        (sub_nonneg.mpr hle)
    have hvs_val : ∫ w in (0 : ℝ)..s, (v - w) ^ (θ - 1) = v ^ θ / θ - (v - s) ^ θ / θ := by
      have h_adj := intervalIntegral.integral_add_adjacent_intervals hker_vs hker_sv
      rw [integral_sub_rpow_sub_one hθ0, integral_sub_rpow_sub_one hθ0, sub_zero] at h_adj
      linarith
    have heval : ∫ w in (0 : ℝ)..s, ((s - w) ^ (θ - 1) - (v - w) ^ (θ - 1)) * M =
        (((v - s) ^ θ + s ^ θ - v ^ θ) / θ) * M := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub (intervalIntegrable_sub_rpow_sub_one hθ0 hs0) hker_vs,
        integral_sub_rpow_sub_one hθ0, sub_zero, hvs_val]
      ring
    have hsθ : s ^ θ ≤ v ^ θ := Real.rpow_le_rpow hs0 hsv hθ0.le
    have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hg_bd 0 ⟨le_rfl, hs0.trans (hsv.trans hvS)⟩)
    calc ‖∫ w in (0 : ℝ)..s, ((v - w) ^ (θ - 1) - (s - w) ^ (θ - 1)) • g w‖
        ≤ (((v - s) ^ θ + s ^ θ - v ^ θ) / θ) * M := hnorm.trans_eq heval
      _ ≤ ((v - s) ^ θ / θ) * M := by gcongr; linarith
      _ = (M / θ) * (v - s) ^ θ := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Unbundled pointwise formula for the compact Volterra resolvent operator on `LakePath S`
associated to `ffmlMap N c θ 1 S` when $\sigma = 1$ and
$I - \frac{1 - \theta}{\mathcal{AB}(\theta)} L_{\mathrm{net}}$ is invertible. -/
noncomputable def ffmlResolventRaw (N : LakeNetwork) (c : ℝ → ℝ) (θ S : ℝ) (hS : 0 ≤ S)
    (K₀ : LakeState) (K : LakePath S) (s : ℝ) : LakeState :=
  let R := Ring.inverse
    (ContinuousLinearMap.id ℝ LakeState - ((1 - θ) / abConst θ) • rhsLinear N)
  R (K₀ + ((1 - θ) / abConst θ) • lakeVec (c s) 0 0 +
    (θ / (abConst θ * Real.Gamma θ)) •
      ∫ w in (0 : ℝ)..s, ((s - w) ^ (θ - 1)) • N.rhs c w (K (Set.projIcc 0 S hS w)))

/-- Definitional unfolding of `PollutedLake.ffmlResolventRaw`. -/
lemma ffmlResolventRaw_def (N : LakeNetwork) (c : ℝ → ℝ) (θ S : ℝ) (hS : 0 ≤ S)
    (K₀ : LakeState) (K : LakePath S) (s : ℝ) :
    ffmlResolventRaw N c θ S hS K₀ K s =
      (Ring.inverse
        (ContinuousLinearMap.id ℝ LakeState - ((1 - θ) / abConst θ) • rhsLinear N))
        (K₀ + ((1 - θ) / abConst θ) • lakeVec (c s) 0 0 +
          (θ / (abConst θ * Real.Gamma θ)) •
            ∫ w in (0 : ℝ)..s, ((s - w) ^ (θ - 1)) • N.rhs c w (K (Set.projIcc 0 S hS w))) :=
  rfl

/-- Continuity on $[0, S]$ of `ffmlResolventRaw` for $\theta > 0$ and continuous $c$. -/
theorem continuousOn_ffmlResolventRaw (N : LakeNetwork) {c : ℝ → ℝ} {θ S : ℝ} (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) (K : LakePath S) :
    ContinuousOn (ffmlResolventRaw N c θ S hS K₀ K) (Set.Icc 0 S) := by
  let R := Ring.inverse
    (ContinuousLinearMap.id ℝ LakeState - ((1 - θ) / abConst θ) • rhsLinear N)
  let g : ℝ → LakeState := fun w ↦ N.rhs c w (K (Set.projIcc 0 S hS w))
  have hg_cont : ContinuousOn g (Set.Icc 0 S) := N.continuousOn_rhs_comp hS hc K
  have hI_cont : ContinuousOn (ffmlIntegral θ 1 0 g) (Set.Icc 0 S) :=
    continuousOn_ffmlIntegral hθ0 zero_lt_one (Or.inr rfl) hS hg_cont
  have hL_cont : ContinuousOn (fun s ↦ ((1 - θ) / abConst θ) •
      rhsLinear N (K (Set.projIcc 0 S hS s))) (Set.Icc 0 S) :=
    (((rhsLinear N).continuous.comp (K.continuous.comp continuous_projIcc)).const_smul
      ((1 - θ) / abConst θ)).continuousOn
  have h_eq : Set.EqOn (ffmlResolventRaw N c θ S hS K₀ K)
      (fun s ↦ R (K₀ + ffmlIntegral θ 1 0 g s -
        ((1 - θ) / abConst θ) • rhsLinear N (K (Set.projIcc 0 S hS s)))) (Set.Icc 0 S) := by
    intro s _
    dsimp only
    rw [ffmlResolventRaw_def, ffmlIntegral_def]
    have hsplit : g s = rhsLinear N (K (Set.projIcc 0 S hS s)) + lakeVec (c s) 0 0 :=
      rhs_eq_rhsLinear_add N c s (K (Set.projIcc 0 S hS s))
    congr 1
    simp only [sub_self, Real.rpow_zero, mul_one, one_mul, hsplit, smul_add]
    abel
  refine (R.continuous.comp_continuousOn
    ((continuousOn_const.add hI_cont).sub hL_cont)).congr h_eq

/-- Bundled compact Volterra resolvent operator `ffmlResolventMap : LakePath S → LakePath S`
at $\sigma = 1$, $\theta > 0$. -/
noncomputable def ffmlResolventMap (N : LakeNetwork) (c : ℝ → ℝ) (θ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) (K : LakePath S) : LakePath S :=
  ⟨fun s ↦ ffmlResolventRaw N c θ S hS K₀ K s.1,
    (continuousOn_ffmlResolventRaw N hS hθ0 hc K₀ K).domRestrict⟩

@[simp, grind =] theorem ffmlResolventMap_apply (N : LakeNetwork) (c : ℝ → ℝ) (θ S : ℝ)
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) (K : LakePath S) (s : Set.Icc (0 : ℝ) S) :
    ffmlResolventMap N c θ S hS hθ0 hc K₀ K s =
      ffmlResolventRaw N c θ S hS K₀ K s.1 := rfl

/-- Global Lipschitz continuity of `ffmlResolventMap` on `LakePath S`. -/
theorem continuous_ffmlResolventMap (N : LakeNetwork) (c : ℝ → ℝ) (θ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    Continuous (ffmlResolventMap N c θ S hS hθ0 hc K₀) := by
  let R := Ring.inverse
    (ContinuousLinearMap.id ℝ LakeState - ((1 - θ) / abConst θ) • rhsLinear N)
  let L : ℝ := 2 * max (max N.lip₁ N.lip₂) N.lip₃
  have hL_nn : 0 ≤ L := mul_nonneg (by norm_num)
    (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  let C_lip : ℝ := ‖R‖ * |θ / (abConst θ * Real.Gamma θ)| * (S ^ θ / θ) * L
  have hC_nn : 0 ≤ C_lip := mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg R) (abs_nonneg _))
    (div_nonneg (Real.rpow_nonneg hS _) hθ0.le)) hL_nn
  let K_lip : NNReal := ⟨C_lip, hC_nn⟩
  refine LipschitzWith.continuous (K := K_lip) fun K₁ K₂ ↦ ?_
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg K_lip)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [dist_eq_norm, dist_eq_norm, show (K_lip : ℝ) = C_lip from rfl,
    ContinuousMap.norm_le _ (mul_nonneg hC_nn (norm_nonneg _))]
  intro s
  have hdiff_s : (ffmlResolventMap N c θ S hS hθ0 hc K₀ K₁ -
      ffmlResolventMap N c θ S hS hθ0 hc K₀ K₂) s =
      R ((θ / (abConst θ * Real.Gamma θ)) •
        ∫ w in (0 : ℝ)..s.1, ((s.1 - w) ^ (θ - 1)) •
          (N.rhs c w (K₁ (Set.projIcc 0 S hS w)) -
            N.rhs c w (K₂ (Set.projIcc 0 S hS w)))) := by
    rw [ContinuousMap.sub_apply, ffmlResolventMap_apply, ffmlResolventMap_apply,
      ffmlResolventRaw_def, ffmlResolventRaw_def, ← R.map_sub]
    congr 1
    have h1 := intervalIntegrable_ffml hθ0 zero_lt_one s.2.1
      ((N.continuousOn_rhs_comp hS hc K₁).mono (Set.Icc_subset_Icc_right s.2.2))
    have h2 := intervalIntegrable_ffml hθ0 zero_lt_one s.2.1
      ((N.continuousOn_rhs_comp hS hc K₂).mono (Set.Icc_subset_Icc_right s.2.2))
    simp only [sub_self, Real.rpow_zero, one_mul] at h1 h2
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← intervalIntegral.integral_sub h1 h2]
    congr 2; ext w; rw [smul_sub]
  have hint_norm : ‖∫ w in (0 : ℝ)..s.1, ((s.1 - w) ^ (θ - 1)) •
      (N.rhs c w (K₁ (Set.projIcc 0 S hS w)) - N.rhs c w (K₂ (Set.projIcc 0 S hS w)))‖ ≤
      (s.1 ^ θ / θ) * (L * ‖K₁ - K₂‖) := by
    refine norm_integral_sub_rpow_smul_le hθ0 s.2.1 fun w hw ↦ ?_
    have hwS : w ∈ Set.Icc 0 S := ⟨hw.1, hw.2.trans s.2.2⟩
    rw [Set.projIcc_of_mem hS hwS]
    refine (N.norm_rhs_sub_le c w _ _).trans (mul_le_mul_of_nonneg_left ?_ hL_nn)
    simpa [ContinuousMap.sub_apply] using norm_lakePath_apply_le (K₁ - K₂) ⟨w, hwS⟩
  have hsθ : s.1 ^ θ ≤ S ^ θ := Real.rpow_le_rpow s.2.1 s.2.2 hθ0.le
  rw [hdiff_s]
  calc ‖R _‖ ≤ ‖R‖ * ‖(θ / (abConst θ * Real.Gamma θ)) • _‖ := R.le_opNorm _
    _ = ‖R‖ * |θ / (abConst θ * Real.Gamma θ)| * ‖∫ w in (0 : ℝ)..s.1, _‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    _ ≤ ‖R‖ * |θ / (abConst θ * Real.Gamma θ)| * ((s.1 ^ θ / θ) * (L * ‖K₁ - K₂‖)) :=
        mul_le_mul_of_nonneg_left hint_norm (mul_nonneg (norm_nonneg R) (abs_nonneg _))
    _ ≤ ‖R‖ * |θ / (abConst θ * Real.Gamma θ)| * ((S ^ θ / θ) * (L * ‖K₁ - K₂‖)) := by gcongr
    _ = C_lip * ‖K₁ - K₂‖ := by dsimp only [C_lip]; ring

/-- Arzelà–Ascoli compactness of the closure of the image of any closed ball under
`ffmlResolventMap` at $\sigma = 1$, $\theta \in (0, 1]$. -/
theorem isCompact_closure_ffmlResolventMap_image (N : LakeNetwork) (c : ℝ → ℝ) {θ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) (Rrad : ℝ) :
    IsCompact (closure (ffmlResolventMap N c θ S hS hθ0 hc K₀ ''
      Metric.closedBall 0 Rrad)) := by
  let R := Ring.inverse
    (ContinuousLinearMap.id ℝ LakeState - ((1 - θ) / abConst θ) • rhsLinear N)
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_abs_continuousOn hc
  let L : ℝ := 2 * max (max N.lip₁ N.lip₂) N.lip₃
  have hL_nn : 0 ≤ L := mul_nonneg (by norm_num)
    (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  let M : ℝ := C + L * max Rrad 0
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  have hκ_nn : 0 ≤ (1 - θ) / abConst θ := div_nonneg (sub_nonneg.mpr hθ1) hab.le
  have hsc_nn : 0 ≤ θ / (abConst θ * Real.Gamma θ) := by positivity
  have hbd_rhs : ∀ K ∈ Metric.closedBall (0 : LakePath S) Rrad,
      ∀ w ∈ Set.Icc (0 : ℝ) S, ‖N.rhs c w (K (Set.projIcc 0 S hS w))‖ ≤ M := by
    intro K hK w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hK
    have h1 := N.norm_rhs_le c w (K (Set.projIcc 0 S hS w))
    have hcw := hC w hw
    have hKw : ‖K (Set.projIcc 0 S hS w)‖ ≤ max Rrad 0 :=
      (norm_lakePath_apply_le K _).trans (hK.trans (le_max_left _ _))
    have hLKw := mul_le_mul_of_nonneg_left hKw hL_nn
    dsimp only [M, L]; linarith
  refine isCompact_closure_lakePath_of_uniform ?_ ?_
  · refine ⟨‖R‖ * (‖K₀‖ + ((1 - θ) / abConst θ) * C +
        (θ / (abConst θ * Real.Gamma θ)) * (S ^ θ / θ) * M), ?_⟩
    rintro _ ⟨K, hK, rfl⟩ s
    rw [ffmlResolventMap_apply, ffmlResolventRaw_def]
    refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg R))
    have hint_norm : ‖∫ w in (0 : ℝ)..s.1, ((s.1 - w) ^ (θ - 1)) •
        N.rhs c w (K (Set.projIcc 0 S hS w))‖ ≤ (S ^ θ / θ) * M := by
      have h1 := norm_integral_sub_rpow_smul_le hθ0 s.2.1
        fun w hw ↦ hbd_rhs K hK w ⟨hw.1, hw.2.trans s.2.2⟩
      have hsθ : s.1 ^ θ ≤ S ^ θ := Real.rpow_le_rpow s.2.1 s.2.2 hθ0.le
      exact h1.trans (by gcongr)
    have hcs_norm : ‖((1 - θ) / abConst θ) • lakeVec (c s.1) 0 0‖ ≤
        ((1 - θ) / abConst θ) * C := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ_nn, norm_lakeVec]
      simp only [abs_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hC s.1 s.2) hκ_nn
    calc ‖K₀ + ((1 - θ) / abConst θ) • lakeVec (c s.1) 0 0 +
            (θ / (abConst θ * Real.Gamma θ)) • _‖
        ≤ (‖K₀‖ + ((1 - θ) / abConst θ) * C) +
            (θ / (abConst θ * Real.Gamma θ)) * ((S ^ θ / θ) * M) := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add le_rfl hcs_norm)) ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc_nn]
          exact mul_le_mul_of_nonneg_left hint_norm hsc_nn
      _ = ‖K₀‖ + ((1 - θ) / abConst θ) * C +
            (θ / (abConst θ * Real.Gamma θ)) * (S ^ θ / θ) * M := by ring
  · intro x₀
    let mod : Set.Icc (0 : ℝ) S → ℝ := fun x ↦
      ‖R‖ * (((1 - θ) / abConst θ) * |c x.1 - c x₀.1| +
        (θ / (abConst θ * Real.Gamma θ)) * (2 * M / θ) * |x.1 - x₀.1| ^ θ)
    refine ⟨mod, ?_, ?_⟩
    · have hc_sub : Continuous fun x : Set.Icc (0 : ℝ) S ↦ c x.1 :=
        hc.comp_continuous continuous_subtype_val fun x ↦ x.2
      have hcont : Continuous mod := continuous_const.mul
        ((continuous_const.mul (hc_sub.sub continuous_const).abs).add
          (continuous_const.mul (((continuous_subtype_val.sub continuous_const).abs).rpow_const
            fun _ ↦ Or.inr hθ0.le)))
      simpa [mod, Real.zero_rpow hθ0.ne'] using (hcont.continuousAt (x := x₀)).tendsto
    · rintro x _ ⟨K, hK, rfl⟩
      rw [dist_eq_norm, ffmlResolventMap_apply, ffmlResolventMap_apply, ffmlResolventRaw_def,
        ffmlResolventRaw_def, ← R.map_sub]
      refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg R))
      have hsub_in : (K₀ + ((1 - θ) / abConst θ) • lakeVec (c x₀.1) 0 0 +
          (θ / (abConst θ * Real.Gamma θ)) •
            ∫ w in (0 : ℝ)..x₀.1, ((x₀.1 - w) ^ (θ - 1)) •
              N.rhs c w (K (Set.projIcc 0 S hS w))) -
          (K₀ + ((1 - θ) / abConst θ) • lakeVec (c x.1) 0 0 +
          (θ / (abConst θ * Real.Gamma θ)) •
            ∫ w in (0 : ℝ)..x.1, ((x.1 - w) ^ (θ - 1)) •
              N.rhs c w (K (Set.projIcc 0 S hS w))) =
          ((1 - θ) / abConst θ) • lakeVec (c x₀.1 - c x.1) 0 0 +
          (θ / (abConst θ * Real.Gamma θ)) •
            ((∫ w in (0 : ℝ)..x₀.1, ((x₀.1 - w) ^ (θ - 1)) •
              N.rhs c w (K (Set.projIcc 0 S hS w))) -
            (∫ w in (0 : ℝ)..x.1, ((x.1 - w) ^ (θ - 1)) •
              N.rhs c w (K (Set.projIcc 0 S hS w)))) := by
        have hvec : lakeVec (c x₀.1) 0 0 - lakeVec (c x.1) 0 0 =
            lakeVec (c x₀.1 - c x.1) 0 0 := by ext i; fin_cases i <;> simp
        rw [add_sub_add_comm, add_sub_add_left_eq_sub, ← smul_sub, hvec, ← smul_sub]
      rw [hsub_in]
      have hc_bd : ‖((1 - θ) / abConst θ) • lakeVec (c x₀.1 - c x.1) 0 0‖ =
          ((1 - θ) / abConst θ) * |c x.1 - c x₀.1| := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ_nn, norm_lakeVec]
        simp only [abs_zero, add_zero, abs_sub_comm]
      have hint_diff : ‖(∫ w in (0 : ℝ)..x₀.1, ((x₀.1 - w) ^ (θ - 1)) •
              N.rhs c w (K (Set.projIcc 0 S hS w))) -
            (∫ w in (0 : ℝ)..x.1, ((x.1 - w) ^ (θ - 1)) •
              N.rhs c w (K (Set.projIcc 0 S hS w)))‖ ≤
          (2 * M / θ) * |x.1 - x₀.1| ^ θ := by
        rcases le_total x.1 x₀.1 with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          exact norm_sub_integral_rpow_smul_le hθ0 hθ1 x.2.1 hle x₀.2.2
            (N.continuousOn_rhs_comp hS hc K) (hbd_rhs K hK)
        · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact norm_sub_integral_rpow_smul_le hθ0 hθ1 x₀.2.1 hle x.2.2
            (N.continuousOn_rhs_comp hS hc K) (hbd_rhs K hK)
      calc ‖((1 - θ) / abConst θ) • lakeVec (c x₀.1 - c x.1) 0 0 +
              (θ / (abConst θ * Real.Gamma θ)) • _‖
          ≤ ((1 - θ) / abConst θ) * |c x.1 - c x₀.1| +
              (θ / (abConst θ * Real.Gamma θ)) * ((2 * M / θ) * |x.1 - x₀.1| ^ θ) := by
            refine (norm_add_le _ _).trans (add_le_add hc_bd.le ?_)
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc_nn]
            exact mul_le_mul_of_nonneg_left hint_diff hsc_nn
        _ = ((1 - θ) / abConst θ) * |c x.1 - c x₀.1| +
              (θ / (abConst θ * Real.Gamma θ)) * (2 * M / θ) * |x.1 - x₀.1| ^ θ := by ring

/-- Equivalence between fixed points of the compact Volterra resolvent `ffmlResolventMap` and
fixed points of `ffmlMap` at $\sigma = 1$, $\theta \in (0, 1]$ whenever
$\frac{1 - \theta}{\mathcal{AB}(\theta)} \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) < 1$. -/
theorem ffmlResolventMap_eq_self_iff_ffmlMap_eq_self (N : LakeNetwork) (c : ℝ → ℝ) {θ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState)
    (hsmall : ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1)
    (K : LakePath S) :
    ffmlResolventMap N c θ S hS hθ0 hc K₀ K = K ↔
      ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ K = K := by
  let A : LakeState →L[ℝ] LakeState :=
    ContinuousLinearMap.id ℝ LakeState - ((1 - θ) / abConst θ) • rhsLinear N
  let R : LakeState →L[ℝ] LakeState := Ring.inverse A
  have hu : IsUnit A := isUnit_sub_smul_rhsLinear N hθ0 hθ1 hsmall
  have hAR : ∀ x : LakeState, A (R x) = x := fun x ↦ by
    change (A * R) x = x; rw [Ring.mul_inverse_cancel A hu, one_apply_eq_self]
  have hRA : ∀ x : LakeState, R (A x) = x := fun x ↦ by
    change (R * A) x = x; rw [Ring.inverse_mul_cancel A hu, one_apply_eq_self]
  have hpt : ∀ s : Set.Icc (0 : ℝ) S,
      ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ K s -
        ((1 - θ) / abConst θ) • rhsLinear N (K s) =
      K₀ + ((1 - θ) / abConst θ) • lakeVec (c s.1) 0 0 +
        (θ / (abConst θ * Real.Gamma θ)) •
          ∫ w in (0 : ℝ)..s.1, ((s.1 - w) ^ (θ - 1)) •
            N.rhs c w (K (Set.projIcc 0 S hS w)) := by
    intro s
    rw [ffmlMap_apply, ffmlRaw_def, ffmlIntegral_def]
    simp only [sub_self, Real.rpow_zero, one_mul, mul_one, Set.projIcc_of_mem hS s.2,
      rhs_eq_rhsLinear_add, smul_add]
    abel
  constructor <;> intro hfix
  · apply ContinuousMap.ext; intro s
    have hs := congrArg (fun M : LakePath S ↦ M s) hfix
    rw [ffmlResolventMap_apply, ffmlResolventRaw_def] at hs
    have hAs := (congrArg A hs).symm
    rw [hAR] at hAs
    change K s - ((1 - θ) / abConst θ) • rhsLinear N (K s) = _ at hAs
    rw [← hpt s] at hAs
    exact (sub_left_inj.mp hAs).symm
  · apply ContinuousMap.ext; intro s
    have hs := congrArg (fun M : LakePath S ↦ M s) hfix
    have hAs : A (K s) =
        K₀ + ((1 - θ) / abConst θ) • lakeVec (c s.1) 0 0 +
          (θ / (abConst θ * Real.Gamma θ)) •
            ∫ w in (0 : ℝ)..s.1, ((s.1 - w) ^ (θ - 1)) •
              N.rhs c w (K (Set.projIcc 0 S hS w)) := by
      change K s - ((1 - θ) / abConst θ) • rhsLinear N (K s) = _
      rw [← hpt s, hs]
    rw [ffmlResolventMap_apply, ffmlResolventRaw_def, ← hAs, hRA]

/-- Repaired `\label{th33}` in Regime B ($\sigma = 1$, $\theta \in (0, 1]$, compartmental affine
system `\eqref{eq41}`): global existence for ALL $S \ge 0$, continuous $c$, and $K_0$ whenever
$\frac{1 - \theta}{\mathcal{AB}(\theta)} \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) < 1$, via
the compact resolvent operator, fractional Gronwall (`fractional_gronwall_rpow_mittagLeffler`),
and Leray–Schauder (`leraySchauder_open_lakePath`). -/
theorem exists_fixedPoint_ffmlMap_one_right (N : LakeNetwork) (c : ℝ → ℝ)
    {θ S : ℝ} (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hsmall : ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1) :
    ∃ K : LakePath S, ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ K = K := by
  let T := ffmlResolventMap N c θ S hS hθ0 hc K₀
  let R := Ring.inverse
    (ContinuousLinearMap.id ℝ LakeState - ((1 - θ) / abConst θ) • rhsLinear N)
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_abs_continuousOn hc
  let L : ℝ := 2 * max (max N.lip₁ N.lip₂) N.lip₃
  have hL_nn : 0 ≤ L := mul_nonneg (by norm_num)
    (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  let c₀ : ℝ := ‖R‖ * (‖K₀‖ + ((1 - θ) / abConst θ) * C +
    (θ / (abConst θ * Real.Gamma θ)) * (C * (S ^ θ / θ)))
  let g₀ : ℝ := ‖R‖ * (θ / (abConst θ * Real.Gamma θ)) * L
  have hc₀_nn : 0 ≤ c₀ := by positivity
  have hg₀_nn : 0 ≤ g₀ := by positivity
  let ω : ℝ := c₀ * Real.mittagLeffler θ 1 (g₀ * Real.Gamma θ * S ^ θ) + 1
  have hml_ge_one : 1 ≤ Real.mittagLeffler θ 1 (g₀ * Real.Gamma θ * S ^ θ) := by
    simpa using MeasureTheory.mittagLeffler_mono_of_nonneg hθ0 zero_lt_one le_rfl (by positivity)
  have hω : 0 < ω := by positivity
  have hcomp : IsCompact (closure (T '' closure (Metric.ball (0 : LakePath S) ω))) :=
    (isCompact_closure_ffmlResolventMap_image N c hS hθ0 hθ1 hc K₀ ω).of_isClosed_subset
      isClosed_closure (closure_mono (Set.image_mono Metric.closure_ball_subset_closedBall))
  rcases leraySchauder_open_lakePath isClosed_univ convex_univ (Set.mem_univ 0)
      Metric.isOpen_ball (Metric.mem_ball_self hω)
      (continuous_ffmlResolventMap N c θ S hS hθ0 hc K₀).continuousOn
      (Set.mapsTo_univ _ _) hcomp with
    ⟨K, _, hK_fix⟩ | ⟨K, hK_bd, μ, hμ, hK_ray⟩
  · exact ⟨K, (ffmlResolventMap_eq_self_iff_ffmlMap_eq_self N c hS hθ0 hθ1 hc K₀ hsmall K).mp
      hK_fix⟩
  · exfalso
    have hK_norm : ‖K‖ = ω := norm_frontier_ball_eq hK_bd
    let u : ℝ → ℝ := fun r ↦ ‖K (Set.projIcc 0 S hS r)‖
    have hu_cont : ContinuousOn u (Set.Icc 0 S) :=
      (K.continuous.comp continuous_projIcc).norm.continuousOn
    have hstep : ∀ r ∈ Set.Icc (0 : ℝ) S,
        u r ≤ c₀ + g₀ * ∫ w in (0 : ℝ)..r, (r - w) ^ (θ - 1) * u w := by
      intro r hr
      have hKr := congrArg (fun M : LakePath S ↦ M ⟨r, hr⟩) hK_ray
      rw [ContinuousMap.smul_apply, ffmlResolventMap_apply, ffmlResolventRaw_def] at hKr
      have hproj : Set.projIcc 0 S hS r = ⟨r, hr⟩ := Set.projIcc_of_mem hS hr
      have hint_ker := norm_integral_ker_affine_le (C := C) (L := L) (u := u)
        (g := fun w ↦ N.rhs c w (K (Set.projIcc 0 S hS w)))
        hr.1 (intervalIntegrable_sub_rpow_sub_one hθ0 hr.1)
        (fun w hw ↦ Real.rpow_nonneg (sub_nonneg.mpr hw.2) _)
        (hu_cont.mono (Set.Icc_subset_Icc_right hr.2))
        (fun w hw ↦ by
          have hwS : w ∈ Set.Icc 0 S := ⟨hw.1, hw.2.trans hr.2⟩
          have h1 := N.norm_rhs_le c w (K (Set.projIcc 0 S hS w))
          have hcw := hC w hwS
          dsimp only [L, u]; linarith)
      rw [integral_sub_rpow_sub_one hθ0, sub_zero] at hint_ker
      have hcr_norm : ‖((1 - θ) / abConst θ) • lakeVec (c r) 0 0‖ ≤
          ((1 - θ) / abConst θ) * C := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hθ1) hab.le),
          norm_lakeVec]
        simp only [abs_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (hC r hr) (div_nonneg (sub_nonneg.mpr hθ1) hab.le)
      have hsc_nn : 0 ≤ θ / (abConst θ * Real.Gamma θ) := by positivity
      have hrθ : r ^ θ ≤ S ^ θ := Real.rpow_le_rpow hr.1 hr.2 hθ0.le
      have hR_arg : ‖K₀ + ((1 - θ) / abConst θ) • lakeVec (c r) 0 0 +
            (θ / (abConst θ * Real.Gamma θ)) •
              ∫ w in (0 : ℝ)..r, ((r - w) ^ (θ - 1)) •
                N.rhs c w (K (Set.projIcc 0 S hS w))‖ ≤
          ‖K₀‖ + ((1 - θ) / abConst θ) * C + (θ / (abConst θ * Real.Gamma θ)) *
            (C * (S ^ θ / θ) + L * ∫ w in (0 : ℝ)..r, (r - w) ^ (θ - 1) * u w) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add le_rfl hcr_norm)) ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc_nn]
        exact mul_le_mul_of_nonneg_left (hint_ker.trans (by gcongr)) hsc_nn
      calc u r = ‖K ⟨r, hr⟩‖ := by dsimp only [u]; rw [hproj]
        _ = μ * ‖R _‖ := by rw [hKr, norm_smul, Real.norm_eq_abs, abs_of_pos hμ.1]
        _ ≤ ‖R‖ * (‖K₀‖ + ((1 - θ) / abConst θ) * C + (θ / (abConst θ * Real.Gamma θ)) *
              (C * (S ^ θ / θ) + L * ∫ w in (0 : ℝ)..r, (r - w) ^ (θ - 1) * u w)) :=
            (mul_le_of_le_one_left (norm_nonneg _) hμ.2.le).trans
              ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hR_arg (norm_nonneg R)))
        _ = c₀ + g₀ * ∫ w in (0 : ℝ)..r, (r - w) ^ (θ - 1) * u w := by
            dsimp only [c₀, g₀]; ring
    have hu_gron : ∀ t ∈ Set.Icc (0 : ℝ) S,
        u t ≤ c₀ * Real.mittagLeffler θ 1 (g₀ * Real.Gamma θ * S ^ θ) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · have h0 := hstep 0 ⟨le_rfl, hS⟩
        simp only [intervalIntegral.integral_same, mul_zero, add_zero] at h0
        exact h0.trans (le_mul_of_one_le_right hc₀_nn hml_ge_one)
      · have hgr := MeasureTheory.fractional_gronwall_rpow_mittagLeffler hθ0 zero_lt_one hc₀_nn
          (fun _ _ ↦ norm_nonneg _) (hu_cont.intervalIntegrable_of_Icc hS)
          (fun _ _ ↦ hg₀_nn) monotoneOn_const
          (fun r hr ↦ by simpa using hstep r (Set.Ioc_subset_Icc_self hr))
          ⟨ht_pos, ht.2⟩ le_rfl
        simp only [Real.Gamma_one, mul_one, sub_self, Real.rpow_zero] at hgr
        have hmono := MeasureTheory.mittagLeffler_mono_of_nonneg hθ0 zero_lt_one
          (x := g₀ * Real.Gamma θ * t ^ θ) (y := g₀ * Real.Gamma θ * S ^ θ)
          (by positivity) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hθ0.le)
            (by positivity))
        exact hgr.trans (mul_le_mul_of_nonneg_left hmono hc₀_nn)
    have hK_le : ‖K‖ ≤ c₀ * Real.mittagLeffler θ 1 (g₀ * Real.Gamma θ * S ^ θ) := by
      rw [ContinuousMap.norm_le _ (mul_nonneg hc₀_nn (by linarith))]
      intro s
      simpa [u, Set.projIcc_of_mem hS s.2] using hu_gron s.1 s.2
    linarith

/-- Global existence for the Biazar polluted lake system `biazarLakeNetwork` at $\sigma = 1$ for
EVERY $\theta \in (0, 1]$, $S \ge 0$, continuous $c$, and $K_0$, since
$\frac{1 - \theta}{\mathcal{AB}(\theta)} \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) <
1 \cdot \frac{19}{295} < 1$ holds unconditionally for all $\theta \in (0, 1]$. -/
theorem exists_fixedPoint_biazar_one_right (c : ℝ → ℝ) {θ S : ℝ} (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    ∃ K : LakePath S,
      ffmlMap biazarLakeNetwork c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ K = K := by
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  have hκ_lt : (1 - θ) / abConst θ < 1 := by
    rw [div_lt_one hab, abConst_def]
    linarith [div_pos hθ0 hGθ]
  have hsmall : ((1 - θ) / abConst θ) *
      (2 * max (max biazarLakeNetwork.lip₁ biazarLakeNetwork.lip₂) biazarLakeNetwork.lip₃) < 1 := by
    rw [biazarLakeNetwork_max_lip]
    calc ((1 - θ) / abConst θ) * (2 * (38 / 1180 : ℝ))
        ≤ 1 * (2 * (38 / 1180 : ℝ)) := mul_le_mul_of_nonneg_right hκ_lt.le (by norm_num)
      _ < 1 := by norm_num
  exact exists_fixedPoint_ffmlMap_one_right biazarLakeNetwork c hS hθ0 hθ1 hc K₀ hsmall

end RegimeB

end Papers.arxiv_2406_12856
