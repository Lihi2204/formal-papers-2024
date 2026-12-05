module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v1), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08362.NitscheAndEllipticTraining
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Stability Framework and Neural Network Sobolev Approximation Setting

Formalization of Section 2.1 (`\label{SSe:2.1}` / `\subsection{Setting}`) from
`DeepRitz_FE.tex` (`arXiv:2409.08362v1`):

- Stability properties `[S1]` (`IsStabilityS1`, `IsUniformCoerciveS1`), `[S2]` (`IsStabilityS2`),
  and combined method stability `IsMethodStable`.
- Higher-order Sobolev truncation `wkpTruncL` (`W^{m,p}(\Omega) \to W^{s,p}(\Omega)`) and
  seminorm `wkpSeminorm`, continuous Sobolev representatives `HasSobolevRep`, `L^2` and gradient
  norm bounds for Lipschitz representatives (`norm_lp_two_restrict_le_of_ae_bound`,
  `norm_gradient_w1pOfLipschitzOn_le`), neural network `H^1(\Omega)` approximation `\eqref{w_ell_7}`
  (`HasNNH1Approximation`), higher-order Sobolev approximation `\eqref{w_ell_7_hSm}`
  (`HasNNHigherSobolevApproximation`), diagonalization from `W^{2,2}` approximation on
  `C_c^\infty(\Omega)` to `HasNNH1Approximation`, and boundary trace control from `W^{2,\infty}`
  (`\tilde{\beta}_\ell^{[2,0,\infty]}`) approximation on `C_c^\infty`.

## Main declarations

- Stability (`[S1]`, `[S2]`): `IsStabilityS1`, `IsUniformCoerciveS1`,
  `IsUniformCoerciveS1.isStabilityS1`, `IsStabilityS2`, `IsMethodStable`.
- Higher-order Sobolev spaces & NN approximation (`\eqref{w_ell_7}`, `\eqref{w_ell_7_hSm}`):
  `wkpTruncL`, `wkpTruncL_refl`, `value_wkpTruncL`, `norm_wkpTruncL_le`,
  `wkpTruncL_ofTestFunctionₗ`, `wkpSeminorm`, `HasSobolevRep`, `hasSobolevRep_w1pOfContDiff`,
  `hasSobolevRep_w1pOfLipschitzOn`, `norm_lp_two_restrict_le_of_ae_bound`,
  `norm_gradient_w1pOfLipschitzOn_le`, `HasNNH1Approximation`, `HasNNHigherSobolevApproximation`,
  `hasNNH1Approximation_of_higherSobolev`, `abs_le_norm_of_mem_closure_of_continuousOn`,
  `frontier_eq_zero_of_testFunction`, `exists_frontier_bound_of_higherSobolev_top`.

## Source correspondence

- Section 2.1 (`[S1]`, `[S2]`, `\eqref{coer:dg_seminorm}`, `\eqref{w_ell_7}`,
  `\eqref{w_ell_7_hSm}`): `IsStabilityS1`, `IsStabilityS2`, `IsMethodStable`,
  `HasNNH1Approximation`, `HasNNHigherSobolevApproximation`,
  `hasNNH1Approximation_of_higherSobolev`.
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Stability Properties [S1] and [S2] (Section 2.1) -/

section StabilityProperties

/-- Stability property `[S1]`: any sequence `(u_\ell)` with uniformly bounded discrete energies
`E_\ell(u_\ell) \le C` is uniformly bounded in the `\ell`-dependent seminorms `seminorm \ell`. -/
def IsStabilityS1 {V : Type*} (E : ℕ → V → ℝ) (seminorm : ℕ → V → ℝ) : Prop :=
  ∀ (C : ℝ) (u : ℕ → V), (∀ ℓ, E ℓ (u ℓ) ≤ C) → ∃ C₁ > 0, ∀ ℓ, seminorm ℓ (u ℓ) ≤ C₁

/-- Characterization of `IsStabilityS1`. -/
lemma isStabilityS1_iff {V : Type*} (E : ℕ → V → ℝ) (seminorm : ℕ → V → ℝ) :
    IsStabilityS1 E seminorm ↔
      ∀ (C : ℝ) (u : ℕ → V), (∀ ℓ, E ℓ (u ℓ) ≤ C) → ∃ C₁ > 0, ∀ ℓ, seminorm ℓ (u ℓ) ≤ C₁ :=
  Iff.rfl

/-- Stronger pointwise energy coercivity uniformly over `ℓ` and `v \in V`. -/
def IsUniformCoerciveS1 {V : Type*} (E : ℕ → V → ℝ) (seminorm : ℕ → V → ℝ) : Prop :=
  ∀ C : ℝ, ∃ C₁ > 0, ∀ (ℓ : ℕ) (v : V), E ℓ v ≤ C → seminorm ℓ v ≤ C₁

/-- Characterization of `IsUniformCoerciveS1`. -/
lemma isUniformCoerciveS1_iff {V : Type*} (E : ℕ → V → ℝ) (seminorm : ℕ → V → ℝ) :
    IsUniformCoerciveS1 E seminorm ↔
      ∀ C : ℝ, ∃ C₁ > 0, ∀ (ℓ : ℕ) (v : V), E ℓ v ≤ C → seminorm ℓ v ≤ C₁ := Iff.rfl

/-- Uniform pointwise coercivity implies `[S1]`. -/
theorem IsUniformCoerciveS1.isStabilityS1 {V : Type*} {E : ℕ → V → ℝ} {seminorm : ℕ → V → ℝ}
    (hU : IsUniformCoerciveS1 E seminorm) : IsStabilityS1 E seminorm := fun C u hu ↦ by
  obtain ⟨C₁, hC₁, hbound⟩ := hU C
  exact ⟨C₁, hC₁, fun ℓ ↦ hbound ℓ (u ℓ) (hu ℓ)⟩

/-- Stability property `[S2]`: sequences uniformly bounded in `seminorm \ell` have subsequences
converging in `H` under the embedding `embed \ell`. -/
def IsStabilityS2 {V H : Type*} [TopologicalSpace H]
    (seminorm : ℕ → V → ℝ) (embed : ℕ → V → H) : Prop :=
  ∀ (u : ℕ → V) (C₁ : ℝ), (∀ ℓ, seminorm ℓ (u ℓ) ≤ C₁) →
    ∃ (h : H) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (fun k ↦ embed (φ k) (u (φ k))) Filter.atTop (𝓝 h)

/-- Characterization of `IsStabilityS2`. -/
lemma isStabilityS2_iff {V H : Type*} [TopologicalSpace H]
    (seminorm : ℕ → V → ℝ) (embed : ℕ → V → H) :
    IsStabilityS2 seminorm embed ↔
      ∀ (u : ℕ → V) (C₁ : ℝ), (∀ ℓ, seminorm ℓ (u ℓ) ≤ C₁) →
        ∃ (h : H) (φ : ℕ → ℕ), StrictMono φ ∧
          Filter.Tendsto (fun k ↦ embed (φ k) (u (φ k))) Filter.atTop (𝓝 h) := Iff.rfl

/-- Combined stability property `[S1]` and `[S2]` into a normed/topological space `H`. -/
def IsMethodStable {V H : Type*} [TopologicalSpace H]
    (E : ℕ → V → ℝ) (seminorm : ℕ → V → ℝ) (embed : ℕ → V → H) : Prop :=
  IsStabilityS1 E seminorm ∧ IsStabilityS2 seminorm embed

/-- Characterization of `IsMethodStable`. -/
lemma isMethodStable_iff {V H : Type*} [TopologicalSpace H]
    (E : ℕ → V → ℝ) (seminorm : ℕ → V → ℝ) (embed : ℕ → V → H) :
    IsMethodStable E seminorm embed ↔
      IsStabilityS1 E seminorm ∧ IsStabilityS2 seminorm embed := Iff.rfl

end StabilityProperties

/-! ### 2. Higher-Order Sobolev Spaces and Neural Network Approximation (Section 2.1) -/

section NNApproximation

/-- Continuous linear truncation `W^{m,p}(\Omega) →L W^{s,p}(\Omega)` for `s \le m`. -/
noncomputable def wkpTruncL {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ {s m : ℕ}, s ≤ m → TauCeti.Wkp volume Omega p m →L[ℝ] TauCeti.Wkp volume Omega p s
  | 0, 0, _ => ContinuousLinearMap.id ℝ _
  | s + 1, 0, h => absurd h (by omega)
  | s, m + 1, h =>
    if hsm : s = m + 1 then
      hsm ▸ ContinuousLinearMap.id ℝ _
    else
      (wkpTruncL (show s ≤ m by omega)).comp (TauCeti.Wkp.lowerOrderL m)

/-- Reflexivity of `wkpTruncL`: at `s = m`, `wkpTruncL` is the identity. -/
@[simp]
theorem wkpTruncL_refl {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ) (u : TauCeti.Wkp volume Omega p m) :
    wkpTruncL (le_refl m) u = u := by
  cases m with
  | zero => rfl
  | succ k => simp [wkpTruncL]

/-- `wkpTruncL` preserves the underlying `L^p` value component. -/
@[simp]
theorem value_wkpTruncL {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ {s m : ℕ} (hsm : s ≤ m) (u : TauCeti.Wkp volume Omega p m),
      TauCeti.Wkp.value s (wkpTruncL hsm u) = TauCeti.Wkp.value m u
  | 0, 0, _, _ => rfl
  | s + 1, 0, h, _ => absurd h (by omega)
  | s, m + 1, h, u => by
    by_cases hsm : s = m + 1
    · subst hsm; simp [wkpTruncL]
    · simp only [wkpTruncL, hsm, ↓reduceDIte, ContinuousLinearMap.comp_apply]
      rw [TauCeti.Wkp.lowerOrderL_apply]
      exact (value_wkpTruncL (show s ≤ m by omega) (TauCeti.Wkp.lowerOrder m u)).trans
        (TauCeti.Wkp.value_succ m u).symm

/-- `wkpTruncL` is non-expansive in the Sobolev graph norm. -/
theorem norm_wkpTruncL_le {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ {s m : ℕ} (hsm : s ≤ m) (u : TauCeti.Wkp volume Omega p m),
      ‖wkpTruncL hsm u‖ ≤ ‖u‖
  | 0, 0, _, _ => le_rfl
  | s + 1, 0, h, _ => absurd h (by omega)
  | s, m + 1, h, u => by
    by_cases hsm : s = m + 1
    · subst hsm; simp [wkpTruncL]
    · simp only [wkpTruncL, hsm, ↓reduceDIte, ContinuousLinearMap.comp_apply]
      rw [TauCeti.Wkp.lowerOrderL_apply]
      exact (norm_wkpTruncL_le (show s ≤ m by omega) (TauCeti.Wkp.lowerOrder m u)).trans
        (TauCeti.Wkp.norm_lowerOrder_le m u)

/-- Truncation of a test function jet in `W^{m,p}` equals its `W^{s,p}` test function jet. -/
theorem wkpTruncL_ofTestFunctionₗ {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ {s m : ℕ} (hsm : s ≤ m) (φ : 𝓓(Omega, ℝ)),
      wkpTruncL hsm (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := p) m φ) =
        TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := p) s φ
  | 0, 0, _, _ => rfl
  | s + 1, 0, h, _ => absurd h (by omega)
  | s, m + 1, h, φ => by
    by_cases hsm : s = m + 1
    · subst hsm; simp [wkpTruncL]
    · simp only [wkpTruncL, hsm, ↓reduceDIte, ContinuousLinearMap.comp_apply]
      rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrder_ofTestFunctionₗ]
      exact wkpTruncL_ofTestFunctionₗ (p := p) (show s ≤ m by omega) φ

/-- Sobolev seminorm `|u|_{W^{k+1,p}(\Omega)} = \|D^{k+1} u\|_{L^p(\Omega)}`. -/
noncomputable def wkpSeminorm {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) (u : TauCeti.Wkp volume Omega p (k + 1)) : ℝ :=
  ‖TauCeti.Wkp.iteratedGradient k u‖

/-- Definitional expansion of `wkpSeminorm`. -/
lemma wkpSeminorm_def {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) (u : TauCeti.Wkp volume Omega p (k + 1)) :
    wkpSeminorm k u = ‖TauCeti.Wkp.iteratedGradient k u‖ := by rfl

/-- Predicate linking a pointwise continuous function `g : \R^d → \R` on `closure \Omega` with its
Sobolev representative `u : W^{k,p}(\Omega)`. -/
def HasSobolevRep {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (u : TauCeti.Wkp volume Omega p k) : Prop :=
  ContinuousOn g (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] g

/-- Characterization of `HasSobolevRep`. -/
lemma hasSobolevRep_iff {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (u : TauCeti.Wkp volume Omega p k) :
    HasSobolevRep Omega k p g u ↔
      ContinuousOn g (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] g := Iff.rfl

/-- Every `C^1` function `g` paired with `w1pOfContDiff hOmega hg` satisfies `HasSobolevRep`. -/
theorem hasSobolevRep_w1pOfContDiff {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) :
    HasSobolevRep Omega 1 2 g (w1pOfContDiff hOmega hg) :=
  ⟨hg.continuous.continuousOn, by
    rw [show TauCeti.Wkp.value 1 (w1pOfContDiff hOmega hg) =
        TauCeti.W1p.value (w1pOfContDiff hOmega hg) from TauCeti.Wkp.value_one _]
    exact value_w1pOfContDiff_ae hOmega hg⟩

/-- Every function `g` Lipschitz on `closure \Omega` paired with `w1pOfLipschitzOn` satisfies
`HasSobolevRep`. -/
theorem hasSobolevRep_w1pOfLipschitzOn {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzOnWith K g (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    HasSobolevRep Omega 1 2 g (w1pOfLipschitzOn hOmega hg) :=
  ⟨hg.continuousOn, by
    rw [show TauCeti.Wkp.value 1 (w1pOfLipschitzOn hOmega hg) =
        TauCeti.W1p.value (w1pOfLipschitzOn hOmega hg) from TauCeti.Wkp.value_one _]
    exact value_w1pOfLipschitzOn_ae hOmega hg⟩

/-- Any `L^2(\Omega)` class on a bounded open set `\Omega` bounded a.e. in norm by `M \ge 0` has
`L^2` norm at most `M * |\Omega|^{1/2}`. -/
theorem norm_lp_two_restrict_le_of_ae_bound {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp F 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖f x‖ ≤ M) :
    ‖f‖ ≤ M * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) := by
  have hfin : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (MeasureTheory.measure_mono subset_closure).trans_lt
        hOmega.isCompact_closure.measure_lt_top⟩
  have hsq : ‖f‖ ^ 2 ≤
      (M * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq f, mul_pow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt ENNReal.toReal_nonneg]
    have hle : (∫ x, ‖f x‖ ^ 2 ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) ≤
        ∫ _, M ^ 2 ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))) := by
      refine integral_mono_ae (Lp.memLp f).integrable_norm_pow' (integrable_const _) ?_
      filter_upwards [hf] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    simpa [integral_const, Measure.real_def, Measure.restrict_apply_univ, mul_comm] using hle
  have hsq_rt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsq_rt

/-- The `L^2(\Omega)` gradient norm of `w1pOfLipschitzOn hOmega hu` for a `K`-Lipschitz function
on `closure \Omega` is bounded by `K * |\Omega|^{1/2}`. -/
theorem norm_gradient_w1pOfLipschitzOn_le {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LipschitzOnWith K u (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖TauCeti.W1p.gradient (w1pOfLipschitzOn hOmega hu)‖ ≤
      (K : ℝ) * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) := by
  let uExt := hu.extend_real.choose
  have huLip : LipschitzWith K uExt := hu.extend_real.choose_spec.1
  have huEq : Set.EqOn u uExt (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    hu.extend_real.choose_spec.2
  have hfin : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (MeasureTheory.measure_mono subset_closure).trans_lt
        hOmega.isCompact_closure.measure_lt_top⟩
  have hmemU : MemLp uExt 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    _root_.ContinuousOn.memLp_restrict_of_subset_isCompact
      (huLip.continuous.continuousOn (s := closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
      hOmega.isCompact_closure Omega.isOpen.measurableSet subset_closure 2
  let gFun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ uExt x)
  have hbound : ∀ x, ‖gFun x‖ ≤ (K : ℝ) := fun x ↦ by
    dsimp only [gFun]
    rw [LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ huLip
  have hdual : MemLp gFun 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    MemLp.of_bound
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp
        (measurable_fderiv ℝ uExt)).aestronglyMeasurable (K : ℝ)
      (Filter.Eventually.of_forall hbound)
  have hweak : TauCeti.HasWeakFDerivOn volume Omega uExt (fderiv ℝ uExt) :=
    _root_.LocallyLipschitzOn.hasWeakFDerivOn_fderiv
      (huLip.locallyLipschitz.locallyLipschitzOn (s := (Omega : Set (EuclideanSpace ℝ (Fin d)))))
  let wModel : TauCeti.W1p volume Omega 2 :=
    TauCeti.W1p.mk (hmemU.toLp uExt) (hdual.toLp gFun) <|
      ((hweak.congr_ae hmemU.coeFn_toLp.symm).congr_ae_deriv
        (hdual.coeFn_toLp.mono fun x hx ↦ by ext w; simp [gFun, hx]))
  have hwEq : w1pOfLipschitzOn hOmega hu = wModel := by
    apply TauCeti.W1p.ext_value
    apply Lp.ext
    filter_upwards [value_w1pOfLipschitzOn_ae hOmega hu,
      show (TauCeti.W1p.value wModel : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] uExt by
        dsimp only [wModel]; rw [TauCeti.W1p.value_mk]; exact hmemU.coeFn_toLp,
      ae_restrict_mem Omega.isOpen.measurableSet] with x hx1 hx2 hxO
    exact hx1.trans ((huEq (subset_closure hxO)).trans hx2.symm)
  rw [hwEq]
  dsimp only [wModel]
  rw [TauCeti.W1p.gradient_mk]
  refine norm_lp_two_restrict_le_of_ae_bound hOmega (hdual.toLp gFun) K.coe_nonneg ?_
  filter_upwards [hdual.coeFn_toLp] with x hx
  rw [hx]
  exact hbound x

/-- Neural network `H^1_0(\Omega)` approximation property: every `w \in H^1_0(\Omega)` admits a
sequence `w_\ell \in V_\ell` converging to `w` in `H^1(\Omega)`. -/
def HasNNH1Approximation {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (V_NN : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ)) : Prop :=
  ∀ w : TauCeti.W1p0 volume Omega 2, ∃ (β : ℕ → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℕ → TauCeti.W1p volume Omega 2),
    Filter.Tendsto β Filter.atTop (nhds 0) ∧
    ∀ ℓ, g ℓ ∈ V_NN ℓ ∧ HasSobolevRep Omega 1 2 (g ℓ) (u ℓ) ∧
      ‖u ℓ - (w : TauCeti.W1p volume Omega 2)‖ ≤ β ℓ

/-- Characterization of `HasNNH1Approximation`. -/
lemma hasNNH1Approximation_iff {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (V_NN : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ)) :
    HasNNH1Approximation Omega V_NN ↔
      ∀ w : TauCeti.W1p0 volume Omega 2, ∃ (β : ℕ → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
        (u : ℕ → TauCeti.W1p volume Omega 2),
        Filter.Tendsto β Filter.atTop (nhds 0) ∧
        ∀ ℓ, g ℓ ∈ V_NN ℓ ∧ HasSobolevRep Omega 1 2 (g ℓ) (u ℓ) ∧
          ‖u ℓ - (w : TauCeti.W1p volume Omega 2)‖ ≤ β ℓ := Iff.rfl

/-- Higher-order neural network Sobolev approximation property (`m = m' + 1 \ge s + 1`): every
`w \in W^{m'+1,p}(\Omega)` has approximations `w_\ell \in V_\ell` with
`\|w_\ell - w\|_{W^{s,p}} \le \tilde{\beta}_\ell |w|_{W^{m'+1,p}}` and
`\tilde{\beta}_\ell \to 0`. -/
def HasNNHigherSobolevApproximation {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (V_NN : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (m' s : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hsm : s ≤ m') (βTilde : ℕ → ℝ) : Prop :=
  Filter.Tendsto βTilde Filter.atTop (nhds 0) ∧
  ∀ w : TauCeti.Wkp volume Omega p (m' + 1),
    ∃ (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (u : ℕ → TauCeti.Wkp volume Omega p s),
      ∀ ℓ, g ℓ ∈ V_NN ℓ ∧ HasSobolevRep Omega s p (g ℓ) (u ℓ) ∧
        ‖u ℓ - wkpTruncL (hsm.trans (Nat.le_succ m')) w‖ ≤ βTilde ℓ * wkpSeminorm m' w

/-- Characterization of `HasNNHigherSobolevApproximation`. -/
lemma hasNNHigherSobolevApproximation_iff {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (V_NN : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (m' s : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hsm : s ≤ m') (βTilde : ℕ → ℝ) :
    HasNNHigherSobolevApproximation Omega V_NN m' s p hsm βTilde ↔
      Filter.Tendsto βTilde Filter.atTop (nhds 0) ∧
      ∀ w : TauCeti.Wkp volume Omega p (m' + 1),
        ∃ (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (u : ℕ → TauCeti.Wkp volume Omega p s),
          ∀ ℓ, g ℓ ∈ V_NN ℓ ∧ HasSobolevRep Omega s p (g ℓ) (u ℓ) ∧
            ‖u ℓ - wkpTruncL (hsm.trans (Nat.le_succ m')) w‖ ≤ βTilde ℓ * wkpSeminorm m' w :=
  Iff.rfl

private lemma norm_firstOrder_zero {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (v : TauCeti.Wkp volume Omega 2 1) :
    ‖TauCeti.Wkp.firstOrder 0 v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 v,
    TauCeti.Wkp.value_firstOrder 0 v, TauCeti.Wkp.value_one, TauCeti.Wkp.lowerOrder_zero,
    TauCeti.Wkp.iteratedGradient_zero,
    congrArg TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder_zero v)]

private lemma firstOrder_zero_ofTestFunctionₗ {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Omega, ℝ)) :
    TauCeti.Wkp.firstOrder 0 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ) =
      TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ := by
  apply TauCeti.W1p.ext_value
  rw [TauCeti.Wkp.value_firstOrder 0, TauCeti.Wkp.value_ofTestFunctionₗ,
    TauCeti.W1p.value_ofTestFunctionₗ]

/-- Diagonalizing higher-order `H^2 \to H^1` Sobolev approximation over dense `C_c^\infty(\Omega)`
test functions yields `HasNNH1Approximation`. -/
theorem hasNNH1Approximation_of_higherSobolev {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {V_NN : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ)} {βTilde : ℕ → ℝ}
    (hApprox : HasNNHigherSobolevApproximation Omega V_NN 1 1 2 le_rfl βTilde) :
    HasNNH1Approximation Omega V_NN := by
  intro w
  have hmem : (w : TauCeti.W1p volume Omega 2) ∈
      closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Omega 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]
    exact w.2
  have hφ : ∀ k : ℕ, ∃ φ : 𝓓(Omega, ℝ),
      ‖TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ - (w : TauCeti.W1p volume Omega 2)‖ <
        1 / ((k : ℝ) + 1) := fun k ↦ by
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := hmem (1 / ((k : ℝ) + 1)) (by positivity)
    rw [dist_comm, dist_eq_norm] at hdist
    exact ⟨φ, hdist⟩
  choose φ hφBound using hφ
  let wJet (k : ℕ) : TauCeti.Wkp volume Omega 2 2 :=
    TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 (φ k)
  choose gFam uFam huSpec using fun k ↦ hApprox.2 (wJet k)
  have hβ0 : Filter.Tendsto βTilde Filter.atTop (nhds 0) := hApprox.1
  have hM : ∀ k : ℕ, ∃ M : ℕ, ∀ ℓ ≥ M,
      |βTilde ℓ| * wkpSeminorm 1 (wJet k) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    let C := wkpSeminorm 1 (wJet k)
    have hmul : Filter.Tendsto (fun ℓ ↦ |βTilde ℓ| * C) Filter.atTop (nhds (|0| * C)) :=
      (hβ0.abs).mul_const C
    rw [abs_zero, zero_mul, Metric.tendsto_atTop] at hmul
    obtain ⟨M, hM⟩ := hmul (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨M, fun ℓ hℓ ↦ ?_⟩
    have hdist := hM ℓ hℓ
    have hCnn : 0 ≤ C := norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) hCnn)] at hdist
    exact hdist
  choose M_of hM_bound using hM
  let N : ℕ → ℕ := Nat.rec (M_of 0) (fun k prev ↦ max (prev + 1) (M_of (k + 1)))
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left _ _)
  have hN_ge : ∀ k, M_of k ≤ N k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let S (ℓ : ℕ) : Finset ℕ :=
    @Finset.filter ℕ (fun k ↦ N k ≤ ℓ) (fun k ↦ Nat.decLe (N k) ℓ) (Finset.range (ℓ + 1))
  let kSel (ℓ : ℕ) : ℕ := if h : (S ℓ).Nonempty then (S ℓ).max' h else 0
  let gSel (ℓ : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ := gFam (kSel ℓ) ℓ
  let uSel (ℓ : ℕ) : TauCeti.W1p volume Omega 2 := TauCeti.Wkp.firstOrder 0 (uFam (kSel ℓ) ℓ)
  let β (ℓ : ℕ) : ℝ := ‖uSel ℓ - (w : TauCeti.W1p volume Omega 2)‖
  have hRepSel : ∀ ℓ, HasSobolevRep Omega 1 2 (gSel ℓ) (uSel ℓ) := fun ℓ ↦ by
    refine ⟨(huSpec (kSel ℓ) ℓ).2.1.1, ?_⟩
    rw [show TauCeti.Wkp.value 1 (uSel ℓ) = TauCeti.Wkp.value 1 (uFam (kSel ℓ) ℓ) from
      (TauCeti.Wkp.value_one (uSel ℓ)).trans (TauCeti.Wkp.value_firstOrder 0 _)]
    exact (huSpec (kSel ℓ) ℓ).2.1.2
  refine ⟨β, gSel, uSel, ?_, fun ℓ ↦ ⟨(huSpec (kSel ℓ) ℓ).1, hRepSel ℓ, le_rfl⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / ε)
  let K := max K₀ 1
  refine ⟨N K, fun ℓ hℓ ↦ ?_⟩
  have hK_le : K ≤ ℓ := (hN_mono.id_le K).trans hℓ
  have hK_mem : K ∈ S ℓ :=
    @Finset.mem_filter ℕ _ (fun k ↦ Nat.decLe (N k) ℓ) (Finset.range (ℓ + 1)) K |>.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hK_le), hℓ⟩
  have hEx : (S ℓ).Nonempty := ⟨K, hK_mem⟩
  have hk_eq : kSel ℓ = (S ℓ).max' hEx := dite_eq_left_of_eq_true (eq_true hEx)
  have hk_mem : kSel ℓ ∈ S ℓ := by
    rw [hk_eq]
    exact Finset.max'_mem _ _
  have hNk : N (kSel ℓ) ≤ ℓ :=
    (@Finset.mem_filter ℕ _ (fun k ↦ Nat.decLe (N k) ℓ) (Finset.range (ℓ + 1)) (kSel ℓ) |>.mp
      hk_mem).2
  have hk_ge_K : K ≤ kSel ℓ := by
    rw [hk_eq]
    exact Finset.le_max' _ K hK_mem
  have hSpec := (huSpec (kSel ℓ) ℓ).2.2
  have hTrunc : wkpTruncL (show 1 ≤ 2 by decide) (wJet (kSel ℓ)) =
      TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 (φ (kSel ℓ)) :=
    wkpTruncL_ofTestFunctionₗ (p := 2) (show 1 ≤ 2 by decide) (φ (kSel ℓ))
  rw [hTrunc] at hSpec
  have hSubNorm :
      ‖uSel ℓ - TauCeti.W1p.ofTestFunctionₗ volume Omega 2 (φ (kSel ℓ))‖ =
        ‖uFam (kSel ℓ) ℓ -
          TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 (φ (kSel ℓ))‖ := by
    rw [← norm_firstOrder_zero, ← TauCeti.Wkp.firstOrderL_apply, map_sub,
      TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrderL_apply, firstOrder_zero_ofTestFunctionₗ]
  have hMℓ := hM_bound (kSel ℓ) ℓ ((hN_ge (kSel ℓ)).trans hNk)
  have hTerm1 : ‖uSel ℓ - TauCeti.W1p.ofTestFunctionₗ volume Omega 2 (φ (kSel ℓ))‖ ≤
      1 / ((kSel ℓ : ℝ) + 1) := by
    rw [hSubNorm]
    have hle1 : βTilde ℓ * wkpSeminorm 1 (wJet (kSel ℓ)) ≤
        |βTilde ℓ| * wkpSeminorm 1 (wJet (kSel ℓ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    exact hSpec.trans (hle1.trans hMℓ.le)
  have hTerm2 : ‖TauCeti.W1p.ofTestFunctionₗ volume Omega 2 (φ (kSel ℓ)) -
      (w : TauCeti.W1p volume Omega 2)‖ ≤ 1 / ((kSel ℓ : ℝ) + 1) := (hφBound (kSel ℓ)).le
  have hTri : β ℓ ≤ 2 / ((kSel ℓ : ℝ) + 1) := by
    have hsplit : uSel ℓ - (w : TauCeti.W1p volume Omega 2) =
        (uSel ℓ - TauCeti.W1p.ofTestFunctionₗ volume Omega 2 (φ (kSel ℓ))) +
          (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 (φ (kSel ℓ)) -
            (w : TauCeti.W1p volume Omega 2)) := by abel_nf
    have hnorm := norm_add_le
      (uSel ℓ - TauCeti.W1p.ofTestFunctionₗ volume Omega 2 (φ (kSel ℓ)))
      (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 (φ (kSel ℓ)) -
        (w : TauCeti.W1p volume Omega 2))
    rw [← hsplit] at hnorm
    have htwo : 1 / ((kSel ℓ : ℝ) + 1) + 1 / ((kSel ℓ : ℝ) + 1) = 2 / ((kSel ℓ : ℝ) + 1) := by
      ring
    exact hnorm.trans ((add_le_add hTerm1 hTerm2).trans_eq htwo)
  have hK₀_pos : (2 / ((K : ℝ) + 1)) < ε := by
    have hK₀_le : (K₀ : ℝ) < (K : ℝ) + 1 := by
      have h1 : K₀ ≤ K := le_max_left _ _
      have h2 : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr h1
      linarith
    rw [div_lt_iff₀ (by positivity)]
    have : 2 < (K₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hK₀
    nlinarith
  have hk_cast : (K : ℝ) + 1 ≤ (kSel ℓ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk_ge_K
  have h2le : 2 / ((kSel ℓ : ℝ) + 1) ≤ 2 / ((K : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hk_cast
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact (hTri.trans h2le).trans_lt hK₀_pos

/-- Any function continuous on `closure Omega` and agreeing a.e. on open `Omega` with an
`L^\infty(\Omega)` class `u` is bounded pointwise on `closure Omega` by `‖u‖`. -/
theorem abs_le_norm_of_mem_closure_of_continuousOn {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContinuousOn h (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {u : Lp ℝ ⊤ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] h)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    |h x| ≤ ‖u‖ := by
  have hopen : ∀ y ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), |h y| ≤ ‖u‖ := fun y hyO ↦ by
    by_contra! hgt
    have hcontY : ContinuousAt (fun z ↦ |h z|) y :=
      continuous_abs.continuousAt.comp
        (hc.continuousAt (Filter.mem_of_superset (Omega.isOpen.mem_nhds hyO) subset_closure))
    have hnhds : {z | ‖u‖ < |h z|} ∩ (Omega : Set (EuclideanSpace ℝ (Fin d))) ∈ 𝓝 y :=
      Filter.inter_mem (hcontY.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt))
        (Omega.isOpen.mem_nhds hyO)
    obtain ⟨W, hWsub, hWopen, hyW⟩ := mem_nhds_iff.mp hnhds
    have hWpos : 0 < volume W := hWopen.measure_pos volume ⟨y, hyW⟩
    have hae : ∀ᵐ z ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), |h z| ≤ ‖u‖ := by
      filter_upwards [Lp.ae_norm_le_norm_top u, hu] with z hzu hzh
      simpa only [Real.norm_eq_abs, hzh] using hzu
    have hnull :
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) {z | ‖u‖ < |h z|} = 0 := by
      simpa only [not_not] using ae_iff.mp (hae.mono fun z hz ↦ not_lt.mpr hz)
    have hWres : (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) W = 0 :=
      measure_mono_null (fun z hz ↦ (hWsub hz).1) hnull
    rw [Measure.restrict_apply' Omega.isOpen.measurableSet,
      inter_eq_left.mpr fun z hz ↦ (hWsub hz).2] at hWres
    exact hWpos.ne' hWres
  obtain ⟨y, hyO, hyLim⟩ := mem_closure_iff_seq_limit.mp hx
  have hWithin : Filter.Tendsto y Filter.atTop
      (𝓝[closure (Omega : Set (EuclideanSpace ℝ (Fin d)))] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hyLim
      (Filter.Eventually.of_forall fun k ↦ subset_closure (hyO k))
  have hAbsLim : Filter.Tendsto (fun k ↦ |h (y k)|) Filter.atTop (𝓝 |h x|) :=
    (continuous_abs.continuousWithinAt.comp (hc x hx) (mapsTo_univ _ _)).tendsto.comp hWithin
  exact le_of_tendsto hAbsLim (Filter.Eventually.of_forall fun k ↦ hopen (y k) (hyO k))

/-- Every compactly supported test function `φ ∈ C_c^\infty(\Omega)` vanishes on `\partial\Omega`.
-/
theorem frontier_eq_zero_of_testFunction {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} (φ : 𝓓(Omega, ℝ))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  have hxnotO : x ∉ (Omega : Set (EuclideanSpace ℝ (Fin d))) := by
    intro hxO
    exact hx.2 (Omega.isOpen.interior_eq.symm ▸ hxO)
  exact image_eq_zero_of_notMem_tsupport (fun hxt ↦ hxnotO (φ.tsupport_subset hxt))

/-- For a test function `φ ∈ C_c^\infty(\Omega)`, higher-order `W^{2,\infty} \to L^\infty`
approximation controls the boundary supremum
`|g_\ell(x)| \le \beta_\infty(\ell) |φ|_{W^{2,\infty}}` on `\partial\Omega`. -/
theorem exists_frontier_bound_of_higherSobolev_top {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {V_NN : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ)} {βInf : ℕ → ℝ}
    (hApprox : HasNNHigherSobolevApproximation Omega V_NN 1 0 ⊤ (Nat.zero_le 1) βInf)
    (φ : 𝓓(Omega, ℝ)) :
    ∃ (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (u : ℕ → TauCeti.Wkp volume Omega ⊤ 0),
      ∀ ℓ, g ℓ ∈ V_NN ℓ ∧ HasSobolevRep Omega 0 ⊤ (g ℓ) (u ℓ) ∧
        (∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))),
          |g ℓ x| ≤ βInf ℓ *
            wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ)) := by
  let wJet : TauCeti.Wkp volume Omega ⊤ 2 :=
    TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 2 φ
  obtain ⟨g, u, hSpec⟩ := hApprox.2 wJet
  refine ⟨g, u, fun ℓ ↦ ⟨(hSpec ℓ).1, (hSpec ℓ).2.1, fun x hx ↦ ?_⟩⟩
  have hDiffCont : ContinuousOn (fun y ↦ g ℓ y - (φ : EuclideanSpace ℝ (Fin d) → ℝ) y)
      (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hSpec ℓ).2.1.1.sub φ.contDiff.continuous.continuousOn
  let uDiff : Lp ℝ ⊤ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    TauCeti.Wkp.value 0 (u ℓ - wkpTruncL (show 0 ≤ 2 by decide) wJet)
  have huDiff_eq : uDiff = TauCeti.Wkp.value 0 (u ℓ) -
      TauCeti.Wkp.value 0 (wkpTruncL (show 0 ≤ 2 by decide) wJet) := by
    dsimp only [uDiff]
    rw [← TauCeti.Wkp.valueL_apply, map_sub, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
  have hae : (uDiff : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
      fun y ↦ g ℓ y - (φ : EuclideanSpace ℝ (Fin d) → ℝ) y := by
    have hTrunc : wkpTruncL (show 0 ≤ 2 by decide) wJet =
        TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := ⊤) 0 φ :=
      wkpTruncL_ofTestFunctionₗ (p := ⊤) (show 0 ≤ 2 by decide) φ
    have hφae : (TauCeti.Wkp.value 0 (wkpTruncL (show 0 ≤ 2 by decide) wJet) :
          EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
      rw [hTrunc, TauCeti.Wkp.value_ofTestFunctionₗ]
      exact TauCeti.testFunctionLp_apply_ae (mu := volume) ⊤ φ
    filter_upwards [huDiff_eq ▸ Lp.coeFn_sub (TauCeti.Wkp.value 0 (u ℓ))
      (TauCeti.Wkp.value 0 (wkpTruncL (show 0 ≤ 2 by decide) wJet)),
      (hSpec ℓ).2.1.2, hφae] with y hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hpt := abs_le_norm_of_mem_closure_of_continuousOn hDiffCont hae
    (frontier_subset_closure hx)
  rw [frontier_eq_zero_of_testFunction φ hx, sub_zero] at hpt
  exact hpt.trans ((TauCeti.Wkp.norm_value_le 0 _).trans (hSpec ℓ).2.2)

end NNApproximation

end Papers.arxiv_2409_08362
