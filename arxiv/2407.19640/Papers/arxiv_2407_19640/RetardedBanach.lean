module

public import PaperLib.Analysis.ODE.RetardedEquation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Delay Differential Equations on the Banach Space of Continuous Histories

Formalization of Section 2 (`\label{sec:dde}`) of Alessandro Pecile, Nicola Demo, Marco Tezzele,
Gianluigi Rozza, and Dimitri Breda, *Data-driven Discovery of Delay Differential Equations with
Discrete Delays* (`arXiv:2407.19640`), staged in `main_with_bib.tex`.

We bridge the finite-delay retarded functional differential equation theory on `ℝ → E` in
`PaperLib.Analysis.ODE.RetardedEquation` to the Banach space $C([-\tau, 0], \mathbb{R}^n)$
endowed with the supremum norm:
- continuous clamping extension `banachHistoryLift`, history restriction `historyRestriction`
  modeling $x_t(s) = x(t + s)$, and infinite-dimensionality of $C([-\tau, 0], \mathbb{R}^n)$
  for $n > 0$ and $\tau > 0$;
- global well-posedness and the Lipschitz dynamical semigroup `banachRetardedSemigroup` on
  $C([-\tau, 0], \mathbb{R}^n)$ for Lipschitz vector fields;
- discrete-delay vector fields `discreteDelayField` with delays $0 < \tau_1 < \cdots < \tau_k$,
  well-posedness, and Grönwall continuous dependence;
- concrete positive and negative sanity witnesses.

## Main declarations

* Banach history space & shift: `Papers.arxiv_2407_19640.banachHistoryLift`,
  `Papers.arxiv_2407_19640.banachHistoryLift_def`,
  `Papers.arxiv_2407_19640.banachHistoryLift_apply_mem`,
  `Papers.arxiv_2407_19640.continuous_banachHistoryLift`,
  `Papers.arxiv_2407_19640.eqOn_banachHistoryLift`,
  `Papers.arxiv_2407_19640.historySupNorm_banachHistoryLift`,
  `Papers.arxiv_2407_19640.historyRestriction`,
  `Papers.arxiv_2407_19640.historyRestriction_def`,
  `Papers.arxiv_2407_19640.historyRestriction_apply`,
  `Papers.arxiv_2407_19640.historyRestriction_zero_banachHistoryLift`,
  `Papers.arxiv_2407_19640.norm_historyRestriction_eq_historySupNorm`,
  `Papers.arxiv_2407_19640.historyRestriction_add`,
  `Papers.arxiv_2407_19640.infinite_dimensional_banachHistorySpace`.
* Banach-space RFDE & dynamical semigroup: `Papers.arxiv_2407_19640.liftBanachVectorField`,
  `Papers.arxiv_2407_19640.liftBanachVectorField_def`,
  `Papers.arxiv_2407_19640.liftBanachVectorField_apply_of_continuousOn`,
  `Papers.arxiv_2407_19640.isRetardedLipschitz_liftBanachVectorField`,
  `Papers.arxiv_2407_19640.IsBanachRetardedSol`,
  `Papers.arxiv_2407_19640.isBanachRetardedSol_def`,
  `Papers.arxiv_2407_19640.isBanachRetardedSol_iff`,
  `Papers.arxiv_2407_19640.existsUnique_isBanachRetardedSol`,
  `Papers.arxiv_2407_19640.banachRetardedSol`,
  `Papers.arxiv_2407_19640.banachRetardedSol_spec`,
  `Papers.arxiv_2407_19640.banachRetardedSol_eqOn_unique`,
  `Papers.arxiv_2407_19640.banachRetardedSemigroup`,
  `Papers.arxiv_2407_19640.banachRetardedSemigroup_def`,
  `Papers.arxiv_2407_19640.banachRetardedSemigroup_zero`,
  `Papers.arxiv_2407_19640.banachRetardedSemigroup_add`,
  `Papers.arxiv_2407_19640.banachRetardedSemigroup_lipschitz`.
* Discrete-delay RFDEs: `Papers.arxiv_2407_19640.discreteDelayArg`,
  `Papers.arxiv_2407_19640.discreteDelayArg_def`,
  `Papers.arxiv_2407_19640.discreteDelayField`,
  `Papers.arxiv_2407_19640.discreteDelayField_def`,
  `Papers.arxiv_2407_19640.discreteDelayField_historySegment`,
  `Papers.arxiv_2407_19640.isRetardedLipschitz_discreteDelayField`,
  `Papers.arxiv_2407_19640.isRetardedLipschitz_discreteDelayField_strictMono`,
  `Papers.arxiv_2407_19640.existsUnique_isGlobalRetardedSol_discreteDelay`,
  `Papers.arxiv_2407_19640.norm_sub_le_discreteDelay`.
* Sanity witnesses: `Papers.arxiv_2407_19640.negEvalZero_banach_and_discreteDelay_witness`,
  `Papers.arxiv_2407_19640.not_isRetardedLipschitz_discreteDelayField_sq`,
  `Papers.arxiv_2407_19640.not_isRetardedLipschitz_liftBanachVectorField_sq`.

## Source correspondence

- `main_with_bib.tex`, Section 2 (`\label{sec:dde}`, lines 97–125):
  - Banach history space $C([-\tau, 0], \mathbb{R}^n)$ & state shift `\label{eq:state}`:
    `banachHistoryLift`, `historyRestriction`, `infinite_dimensional_banachHistorySpace`.
  - Autonomous Banach-space RFDE `\label{eq:ddeDB}`, well-posedness & dynamical semigroup:
    `liftBanachVectorField`, `IsBanachRetardedSol`, `existsUnique_isBanachRetardedSol`,
    `banachRetardedSol`, `banachRetardedSemigroup`, `banachRetardedSemigroup_zero`,
    `banachRetardedSemigroup_add`, `banachRetardedSemigroup_lipschitz`.
  - Discrete-delay RFDE `\label{eq:ddediscrete}` ($0 < \tau_1 < \cdots < \tau_k$):
    `discreteDelayArg`, `discreteDelayField`, `isRetardedLipschitz_discreteDelayField`,
    `isRetardedLipschitz_discreteDelayField_strictMono`,
    `existsUnique_isGlobalRetardedSol_discreteDelay`, `norm_sub_le_discreteDelay`.
-/

@[expose] public section

open Filter Set
open scoped NNReal

namespace Papers.arxiv_2407_19640

section HistorySpace

/-- Extension of $\varphi \in C([-\tau, 0], \mathbb{R}^n)$ to all of $\mathbb{R}$ by clamping
arguments onto $[-\tau, 0]$ via `Set.projIcc`. -/
noncomputable def banachHistoryLift {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) : ℝ → EuclideanSpace ℝ (Fin n) :=
  fun s ↦ φ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s)

/-- Definitional unfolding of `banachHistoryLift`. -/
lemma banachHistoryLift_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    banachHistoryLift hτ φ = fun s ↦ φ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s) := rfl

/-- On $[-\tau, 0]$, `banachHistoryLift` evaluates $\varphi$ directly. -/
@[simp, grind =] lemma banachHistoryLift_apply_mem {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) {s : ℝ} (hs : s ∈ Icc (-τ) 0) :
    banachHistoryLift hτ φ s = φ ⟨s, hs⟩ := by
  simp only [banachHistoryLift_def, projIcc_of_mem (neg_nonpos.mpr hτ) hs]

/-- Global continuity of the clamped history extension `banachHistoryLift`. -/
theorem continuous_banachHistoryLift {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    Continuous (banachHistoryLift hτ φ) :=
  φ.continuous.comp continuous_projIcc

/-- Agreement of `banachHistoryLift hτ φ` on $[-\tau, 0]$ with any function matching $\varphi$
on $[-\tau, 0]$. -/
theorem eqOn_banachHistoryLift {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)))
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hψ : ∀ s (hs : s ∈ Icc (-τ) 0), ψ s = φ ⟨s, hs⟩) :
    EqOn (banachHistoryLift hτ φ) ψ (Icc (-τ) 0) :=
  fun s hs ↦ (banachHistoryLift_apply_mem hτ φ hs).trans (hψ s hs).symm

/-- Agreement of two lifted histories on $[-\tau, 0]$ is equivalent to equality in
$C([-\tau, 0], \mathbb{R}^n)$. -/
theorem eqOn_banachHistoryLift_iff {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {φ₁ φ₂ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))} :
    EqOn (banachHistoryLift hτ φ₁) (banachHistoryLift hτ φ₂) (Icc (-τ) 0) ↔ φ₁ = φ₂ := by
  refine ⟨fun h ↦ ContinuousMap.ext fun s ↦ ?_, fun h ↦ h ▸ eqOn_refl _ _⟩
  simpa only [banachHistoryLift_apply_mem hτ _ s.2] using h s.2

/-- The history supremum norm of `banachHistoryLift hτ φ` equals the uniform norm of $\varphi$. -/
theorem historySupNorm_banachHistoryLift {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    ODE.historySupNorm τ (banachHistoryLift hτ φ) = ‖φ‖ :=
  ODE.historySupNorm_projIcc_eq_norm hτ φ

/-- History restriction $x_t \in C([-\tau, 0], \mathbb{R}^n)$ defined by $x_t(s) = x(t + s)$ for a
curve $x$ continuous on $[-\tau, \infty)$ and $t \ge 0$. -/
noncomputable def historyRestriction {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ContinuousOn x (Ici (-τ)))
    (t : ℝ) (ht : 0 ≤ t) : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) :=
  ⟨fun s ↦ x (t + (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s.1 : ℝ)),
    hx.comp_continuous (continuous_const.add
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_subtype_val)))
      fun s ↦ by
        simp only [mem_Ici]
        linarith [ht, (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s.1).2.1]⟩

/-- Definitional unfolding of `historyRestriction`. -/
lemma historyRestriction_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ContinuousOn x (Ici (-τ)))
    (t : ℝ) (ht : 0 ≤ t) :
    historyRestriction hτ hx t ht =
      ⟨fun s ↦ x (t + (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s.1 : ℝ)),
        hx.comp_continuous (continuous_const.add
          (continuous_subtype_val.comp (continuous_projIcc.comp continuous_subtype_val)))
          fun s ↦ by
            simp only [mem_Ici]
            linarith [ht, (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s.1).2.1]⟩ := rfl

/-- Pointwise evaluation of the history restriction: $x_t(s) = x(t + s)$. -/
@[simp, grind =] lemma historyRestriction_apply {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ContinuousOn x (Ici (-τ)))
    (t : ℝ) (ht : 0 ≤ t) (s : Icc (-τ) (0 : ℝ)) :
    historyRestriction hτ hx t ht s = x (t + s.1) := by
  simp only [historyRestriction_def, ContinuousMap.coe_mk,
    projIcc_of_mem (neg_nonpos.mpr hτ) s.2]

/-- Congruence of `historyRestriction` for curves agreeing on $[-\tau, \infty)$. -/
theorem historyRestriction_congr {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {x y : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ContinuousOn x (Ici (-τ)))
    (hy : ContinuousOn y (Ici (-τ))) (heq : EqOn x y (Ici (-τ)))
    (t : ℝ) (ht : 0 ≤ t) :
    historyRestriction hτ hx t ht = historyRestriction hτ hy t ht := by
  ext s i
  simp only [historyRestriction_apply]
  have hmem : t + s.1 ∈ Ici (-τ) := by simp only [mem_Ici]; linarith [ht, s.2.1]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (heq hmem)

/-- At $t = 0$, restricting a curve agreeing with `banachHistoryLift hτ φ` on $[-\tau, 0]$ recovers
$\varphi$. -/
theorem historyRestriction_zero_of_eqOn {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ContinuousOn x (Ici (-τ)))
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)))
    (hinit : EqOn x (banachHistoryLift hτ φ) (Icc (-τ) 0)) :
    historyRestriction hτ hx 0 le_rfl = φ := by
  ext s i
  simp only [historyRestriction_apply, zero_add]
  have hs := (hinit s.2).trans (banachHistoryLift_apply_mem hτ φ s.2)
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hs

/-- Restricting the clamped extension `banachHistoryLift hτ φ` at $t = 0$ recovers $\varphi$. -/
@[simp, grind =] lemma historyRestriction_zero_banachHistoryLift {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    historyRestriction hτ (continuous_banachHistoryLift hτ φ).continuousOn 0 le_rfl = φ :=
  historyRestriction_zero_of_eqOn hτ _ φ (eqOn_refl _ _)

/-- The uniform norm of $x_t$ in $C([-\tau, 0], \mathbb{R}^n)$ equals the history supremum norm of
the history segment of $x$ at time $t$. -/
theorem norm_historyRestriction_eq_historySupNorm {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ContinuousOn x (Ici (-τ)))
    (t : ℝ) (ht : 0 ≤ t) :
    ‖historyRestriction hτ hx t ht‖ = ODE.historySupNorm τ (ODE.historySegment x t) := by
  rw [← ODE.historySupNorm_projIcc_eq_norm hτ (historyRestriction hτ hx t ht)]
  refine ODE.historySupNorm_congr fun θ hθ ↦ ?_
  rw [projIcc_of_mem (neg_nonpos.mpr hτ) hθ, historyRestriction_apply, ODE.historySegment_apply]

/-- Difference norm between two history restrictions equals the history supremum norm of the
difference curve segment. -/
theorem norm_historyRestriction_sub_eq_historySupNorm {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} (hx₁ : ContinuousOn x₁ (Ici (-τ)))
    (hx₂ : ContinuousOn x₂ (Ici (-τ))) (t : ℝ) (ht : 0 ≤ t) :
    ‖historyRestriction hτ hx₁ t ht - historyRestriction hτ hx₂ t ht‖ =
      ODE.historySupNorm τ (ODE.historySegment (x₁ - x₂) t) := by
  rw [← ODE.historySupNorm_projIcc_eq_norm hτ
    (historyRestriction hτ hx₁ t ht - historyRestriction hτ hx₂ t ht)]
  refine ODE.historySupNorm_congr fun θ hθ ↦ ?_
  simp only [ContinuousMap.sub_apply, projIcc_of_mem (neg_nonpos.mpr hτ) hθ,
    historyRestriction_apply, ODE.historySegment_apply, Pi.sub_apply]

/-- Semigroup shift composition for history restrictions: $x_{t+s} = (x_t)_s$ for $t, s \ge 0$. -/
theorem historyRestriction_add {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ContinuousOn x (Ici (-τ)))
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hxt : ContinuousOn (ODE.historySegment x t) (Ici (-τ)) :=
      ODE.continuousOn_historySegment_of_continuousOn hx fun _ hθ ↦ by
        simp only [mem_Ici] at hθ ⊢; linarith) :
    historyRestriction hτ hx (t + s) (add_nonneg ht hs) =
      historyRestriction hτ hxt s hs := by
  ext θ i
  simp only [historyRestriction_apply, ODE.historySegment_apply, add_assoc]

private lemma false_of_finiteDimensional_banachHistorySpace {n : ℕ} {τ : ℝ} (hn : 0 < n)
    (hτ : 0 < τ) [FiniteDimensional ℝ C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))] : False := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  let f : ℕ → C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) := fun k ↦
    ⟨fun s ↦ (s.1 ^ k) • e₀, ((continuous_subtype_val.pow k).smul continuous_const)⟩
  have hli : LinearIndependent ℝ f := by
    refine linearIndependent_iff'.mpr fun s c hc k hk ↦ ?_
    let p : Polynomial ℝ := ∑ j ∈ s, Polynomial.monomial j (c j)
    have hroots : Set.Infinite { t : ℝ | p.IsRoot t } := by
      refine (Set.Icc_infinite (by linarith : -τ < 0)).mono fun t ht ↦ ?_
      have hval : (∑ j ∈ s, c j • f j) ⟨t, ht⟩ ⟨0, hn⟩ = 0 := by
        simp only [hc, ContinuousMap.zero_apply, PiLp.zero_apply]
      have hsum : (∑ j ∈ s, c j • f j) ⟨t, ht⟩ ⟨0, hn⟩ = ∑ j ∈ s, c j * t ^ j := by
        simp [f, e₀]
      rw [hsum] at hval
      change p.eval t = 0
      simpa only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using hval
    have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hroots
    have hcoeff : p.coeff k = c k := by
      simp [p, Finsupp.single_apply, hk]
    rw [hp0, Polynomial.coeff_zero] at hcoeff
    exact hcoeff.symm
  have hlt := hli.lt_aleph0_of_finiteDimensional
  simp only [Cardinal.mk_nat, lt_self_iff_false] at hlt

/-- For positive physical dimension $n > 0$ and delay $\tau > 0$, the history space
$C([-\tau, 0], \mathbb{R}^n)$ is infinite-dimensional over $\mathbb{R}$. -/
theorem infinite_dimensional_banachHistorySpace {n : ℕ} {τ : ℝ} (hn : 0 < n) (hτ : 0 < τ) :
    ¬ FiniteDimensional ℝ C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) := by
  intro hfd
  exact @false_of_finiteDimensional_banachHistorySpace n τ hn hτ hfd

end HistorySpace

section BanachRFDE

/-- Lift of a Banach-space vector field $F \colon C([-\tau, 0], \mathbb{R}^n) \to \mathbb{R}^n$
to $(\mathbb{R} \to \mathbb{R}^n) \to \mathbb{R}^n$ by clamping histories continuous on $[-\tau, 0]$
via `Set.projIcc` (and defaulting to `0` off continuous histories). -/
noncomputable def liftBanachVectorField {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (ContinuousOn φ (Icc (-τ) 0)) (Classical.propDecidable _)
    (fun hφ ↦ F ⟨fun s ↦ φ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s.1),
      hφ.comp_continuous (continuous_subtype_val.comp (continuous_projIcc.comp
        continuous_subtype_val)) fun s ↦ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s.1).2⟩)
    (fun _ ↦ 0)

/-- Definitional unfolding of `liftBanachVectorField`. -/
lemma liftBanachVectorField_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    liftBanachVectorField hτ F φ =
      @dite _ (ContinuousOn φ (Icc (-τ) 0)) (Classical.propDecidable _)
        (fun hφ ↦ F ⟨fun s ↦ φ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s.1),
          hφ.comp_continuous (continuous_subtype_val.comp (continuous_projIcc.comp
            continuous_subtype_val)) fun s ↦ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s.1).2⟩)
        (fun _ ↦ 0) := rfl

/-- Evaluation of `liftBanachVectorField` on any history continuous on $[-\tau, 0]$. -/
theorem liftBanachVectorField_apply_of_continuousOn {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    liftBanachVectorField hτ F φ =
      F ⟨fun s ↦ φ s.1, hφ.comp_continuous continuous_subtype_val fun s ↦ s.2⟩ := by
  rw [liftBanachVectorField_def, dite_eq_left hφ]
  congr 1; ext s i
  simp only [ContinuousMap.coe_mk, projIcc_of_mem (neg_nonpos.mpr hτ) s.2]

/-- Evaluating `liftBanachVectorField` on `ODE.historySegment x t` recovers `F (x_t)`. -/
theorem liftBanachVectorField_historyRestriction {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ContinuousOn x (Ici (-τ)))
    {t : ℝ} (ht : 0 ≤ t) :
    liftBanachVectorField hτ F (ODE.historySegment x t) = F (historyRestriction hτ hx t ht) := by
  have hseg : ContinuousOn (ODE.historySegment x t) (Icc (-τ) 0) :=
    ODE.continuousOn_historySegment_of_continuousOn hx fun _ hθ ↦ by
      simp only [mem_Ici]; linarith [hθ.1]
  rw [liftBanachVectorField_apply_of_continuousOn hτ F hseg]
  congr 1; ext s i
  simp only [ContinuousMap.coe_mk, ODE.historySegment_apply, historyRestriction_apply]

/-- Evaluating `liftBanachVectorField` on `banachHistoryLift hτ φ` returns `F φ`. -/
theorem liftBanachVectorField_banachHistoryLift {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    liftBanachVectorField hτ F (banachHistoryLift hτ φ) = F φ := by
  rw [liftBanachVectorField_apply_of_continuousOn hτ F
    (continuous_banachHistoryLift hτ φ).continuousOn]
  congr 1; ext s i
  simp only [ContinuousMap.coe_mk, banachHistoryLift_apply_mem hτ φ s.2]

/-- A Lipschitz vector field on $C([-\tau, 0], \mathbb{R}^n)$ lifts to a history-Lipschitz
vector field with delay $\tau$ and constant $L$. -/
theorem isRetardedLipschitz_liftBanachVectorField {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {L : ℝ≥0}
    {F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hF : LipschitzWith L F) :
    ODE.IsRetardedLipschitz (liftBanachVectorField hτ F) τ (L : ℝ) := by
  rw [ODE.isRetardedLipschitz_iff]
  refine ⟨L.coe_nonneg, fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩
  let ψ₁ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) :=
    ⟨fun s ↦ φ₁ s.1, h₁.comp_continuous continuous_subtype_val fun s ↦ s.2⟩
  let ψ₂ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) :=
    ⟨fun s ↦ φ₂ s.1, h₂.comp_continuous continuous_subtype_val fun s ↦ s.2⟩
  rw [liftBanachVectorField_apply_of_continuousOn hτ F h₁,
    liftBanachVectorField_apply_of_continuousOn hτ F h₂, ← dist_eq_norm]
  have hlip : dist (F ψ₁) (F ψ₂) ≤ (L : ℝ) * ‖ψ₁ - ψ₂‖ := by
    simpa only [dist_eq_norm] using hF.dist_le_mul ψ₁ ψ₂
  have hnorm : ‖ψ₁ - ψ₂‖ = ODE.historySupNorm τ (φ₁ - φ₂) := by
    rw [← ODE.historySupNorm_projIcc_eq_norm hτ (ψ₁ - ψ₂)]
    refine ODE.historySupNorm_congr fun θ hθ ↦ ?_
    simp only [ψ₁, ψ₂, ContinuousMap.sub_apply, ContinuousMap.coe_mk,
      projIcc_of_mem (neg_nonpos.mpr hτ) hθ, Pi.sub_apply]
  exact hlip.trans_eq (by rw [hnorm])

/-- Global solution predicate for the Banach-space retarded differential equation
$x'(t) = F(x_t)$ ($t \ge 0$) with initial history $\varphi \in C([-\tau, 0], \mathbb{R}^n)$. -/
def IsBanachRetardedSol {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ODE.IsGlobalRetardedSol τ (liftBanachVectorField hτ F) (banachHistoryLift hτ φ) x

/-- Definitional unfolding of `IsBanachRetardedSol`. -/
lemma isBanachRetardedSol_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsBanachRetardedSol hτ F φ x =
      ODE.IsGlobalRetardedSol τ (liftBanachVectorField hτ F) (banachHistoryLift hτ φ) x := rfl

/-- Equivalent characterization of `IsBanachRetardedSol`. -/
@[simp, grind =] lemma isBanachRetardedSol_iff {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsBanachRetardedSol hτ F φ x ↔
      ODE.IsGlobalRetardedSol τ (liftBanachVectorField hτ F) (banachHistoryLift hτ φ) x :=
  Iff.rfl

/-- Intrinsic characterization of `IsBanachRetardedSol` directly in terms of `historyRestriction`
$x_t \in C([-\tau, 0], \mathbb{R}^n)$. -/
theorem isBanachRetardedSol_iff_historyRestriction {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ContinuousOn x (Ici (-τ))) :
    IsBanachRetardedSol hτ F φ x ↔
      (∀ s (hs : s ∈ Icc (-τ) 0), x s = φ ⟨s, hs⟩) ∧
        ∀ t (ht : 0 ≤ t), HasDerivWithinAt x (F (historyRestriction hτ hx t ht)) (Ici 0) t := by
  rw [isBanachRetardedSol_iff, ODE.isGlobalRetardedSol_iff]
  refine ⟨fun ⟨heq, _, hd⟩ ↦ ⟨fun s hs ↦ (heq hs).trans (banachHistoryLift_apply_mem hτ φ hs),
      fun t ht ↦ ?_⟩,
    fun ⟨heq, hd⟩ ↦ ⟨fun s hs ↦ (heq s hs).trans (banachHistoryLift_apply_mem hτ φ hs).symm,
      hx, fun t ht ↦ ?_⟩⟩
  · simpa only [liftBanachVectorField_historyRestriction hτ F hx ht] using hd t ht
  · simpa only [liftBanachVectorField_historyRestriction hτ F hx ht] using hd t ht

/-- **Global existence and uniqueness on $[-\tau, \infty)$** for the Banach-space RFDE
$x'(t) = F(x_t)$ with $\tau \ge 0$ and Lipschitz $F$. -/
theorem existsUnique_isBanachRetardedSol {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {L : ℝ≥0}
    {F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hF : LipschitzWith L F) (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n), IsBanachRetardedSol hτ F φ x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin n), IsBanachRetardedSol hτ F φ y →
        EqOn y x (Ici (-τ)) := by
  have hlip := isRetardedLipschitz_liftBanachVectorField hτ hF
  obtain ⟨x, hx⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz hτ hlip
    (continuous_banachHistoryLift hτ φ).continuousOn
  refine ⟨x, (isBanachRetardedSol_iff hτ F φ x).mpr hx, fun y hy ↦ ?_⟩
  exact ODE.eqOn_of_isGlobalRetardedSol hτ hlip ((isBanachRetardedSol_iff hτ F φ y).mp hy) hx
    (eqOn_refl _ _)

/-- Canonical global solution curve on $[-\tau, \infty)$ for the Banach-space RFDE
$x'(t) = F(x_t)$ starting from $\varphi \in C([-\tau, 0], \mathbb{R}^n)$. -/
noncomputable def banachRetardedSol {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {L : ℝ≥0}
    {F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hF : LipschitzWith L F) (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    ℝ → EuclideanSpace ℝ (Fin n) :=
  Classical.choose (existsUnique_isBanachRetardedSol hτ hF φ)

/-- Definitional unfolding of `banachRetardedSol`. -/
lemma banachRetardedSol_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {L : ℝ≥0}
    {F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hF : LipschitzWith L F) (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    banachRetardedSol hτ hF φ =
      Classical.choose (existsUnique_isBanachRetardedSol hτ hF φ) := rfl

/-- `banachRetardedSol hτ hF φ` satisfies `IsBanachRetardedSol hτ F φ`. -/
theorem banachRetardedSol_spec {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {L : ℝ≥0}
    {F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hF : LipschitzWith L F) (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    IsBanachRetardedSol hτ F φ (banachRetardedSol hτ hF φ) :=
  (Classical.choose_spec (existsUnique_isBanachRetardedSol hτ hF φ)).1

/-- Any global solution starting from $\varphi$ coincides with `banachRetardedSol hτ hF φ` on
$[-\tau, \infty)$. -/
theorem banachRetardedSol_eqOn_unique {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {L : ℝ≥0}
    {F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hF : LipschitzWith L F) (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : IsBanachRetardedSol hτ F φ y) :
    EqOn y (banachRetardedSol hτ hF φ) (Ici (-τ)) :=
  (Classical.choose_spec (existsUnique_isBanachRetardedSol hτ hF φ)).2 y hy

/-- Dynamical solution semigroup $S(t, \varphi) = x_{\max(t, 0)} \in C([-\tau, 0], \mathbb{R}^n)$
generated by a Lipschitz vector field $F$ on $C([-\tau, 0], \mathbb{R}^n)$. -/
noncomputable def banachRetardedSemigroup {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {L : ℝ≥0}
    {F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hF : LipschitzWith L F) (t : ℝ)
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) :=
  historyRestriction hτ ((isBanachRetardedSol_iff hτ F φ _).mp
    (banachRetardedSol_spec hτ hF φ)).continuousOn (max t 0) (le_max_right t 0)

/-- Definitional unfolding of `banachRetardedSemigroup`. -/
lemma banachRetardedSemigroup_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {L : ℝ≥0}
    {F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hF : LipschitzWith L F) (t : ℝ)
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    banachRetardedSemigroup hτ hF t φ =
      historyRestriction hτ ((isBanachRetardedSol_iff hτ F φ _).mp
        (banachRetardedSol_spec hτ hF φ)).continuousOn (max t 0) (le_max_right t 0) := rfl

/-- Pointwise evaluation of `banachRetardedSemigroup` for $t \ge 0$. -/
theorem banachRetardedSemigroup_apply {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {L : ℝ≥0}
    {F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hF : LipschitzWith L F) {t : ℝ} (ht : 0 ≤ t)
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) (s : Icc (-τ) (0 : ℝ)) :
    banachRetardedSemigroup hτ hF t φ s = banachRetardedSol hτ hF φ (t + s.1) := by
  simp only [banachRetardedSemigroup_def, historyRestriction_apply, max_eq_left ht]

/-- Identity property of the dynamical semigroup: $S(0, \varphi) = \varphi$. -/
@[simp, grind =] theorem banachRetardedSemigroup_zero {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {L : ℝ≥0}
    {F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hF : LipschitzWith L F) (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    banachRetardedSemigroup hτ hF 0 φ = φ := by
  have hx := (isBanachRetardedSol_iff hτ F φ _).mp (banachRetardedSol_spec hτ hF φ)
  simpa only [banachRetardedSemigroup_def, max_self] using
    historyRestriction_zero_of_eqOn hτ hx.continuousOn φ hx.eqOn

/-- Semigroup property: $S(s + t, \varphi) = S(s, S(t, \varphi))$ for $s, t \ge 0$. -/
theorem banachRetardedSemigroup_add {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {L : ℝ≥0}
    {F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hF : LipschitzWith L F) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    banachRetardedSemigroup hτ hF (s + t) φ =
      banachRetardedSemigroup hτ hF s (banachRetardedSemigroup hτ hF t φ) := by
  have hx := (isBanachRetardedSol_iff hτ F φ _).mp (banachRetardedSol_spec hτ hF φ)
  have hshift := hx.shift ht
  have heq_init : EqOn (ODE.historySegment (banachRetardedSol hτ hF φ) t)
      (banachHistoryLift hτ (banachRetardedSemigroup hτ hF t φ)) (Icc (-τ) 0) :=
    (eqOn_banachHistoryLift hτ (banachRetardedSemigroup hτ hF t φ) fun θ hθ ↦ by
      rw [ODE.historySegment_apply, banachRetardedSemigroup_apply hτ hF ht φ ⟨θ, hθ⟩]).symm
  have hsol_shift : IsBanachRetardedSol hτ F (banachRetardedSemigroup hτ hF t φ)
      (ODE.historySegment (banachRetardedSol hτ hF φ) t) :=
    (isBanachRetardedSol_iff hτ F _ _).mpr (hshift.of_eqOn_init heq_init)
  have heq_Ici := banachRetardedSol_eqOn_unique hτ hF (banachRetardedSemigroup hτ hF t φ) hsol_shift
  ext θ i
  rw [banachRetardedSemigroup_apply hτ hF (add_nonneg hs ht) φ θ,
    banachRetardedSemigroup_apply hτ hF hs (banachRetardedSemigroup hτ hF t φ) θ]
  have hmem : s + θ.1 ∈ Ici (-τ) := by simp only [mem_Ici]; linarith [hs, θ.2.1]
  have hpt := heq_Ici hmem
  rw [ODE.historySegment_apply, show t + (s + θ.1) = s + t + θ.1 by ring] at hpt
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hpt

/-- Exponential Lipschitz stability of the dynamical semigroup:
$\|S(t, \varphi_1) - S(t, \varphi_2)\| \le \|\varphi_1 - \varphi_2\|\,e^{L t}$ for $t \ge 0$. -/
theorem banachRetardedSemigroup_lipschitz {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {L : ℝ≥0}
    {F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hF : LipschitzWith L F) {t : ℝ} (ht : 0 ≤ t)
    (φ₁ φ₂ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin n))) :
    ‖banachRetardedSemigroup hτ hF t φ₁ - banachRetardedSemigroup hτ hF t φ₂‖ ≤
      ‖φ₁ - φ₂‖ * Real.exp ((L : ℝ) * t) := by
  have hx₁ := (isBanachRetardedSol_iff hτ F φ₁ _).mp (banachRetardedSol_spec hτ hF φ₁)
  have hx₂ := (isBanachRetardedSol_iff hτ F φ₂ _).mp (banachRetardedSol_spec hτ hF φ₂)
  have hlip := isRetardedLipschitz_liftBanachVectorField hτ hF
  have hgron := ODE.historySupNorm_historySegment_sub_le_of_isGlobalRetardedSol
    hτ hlip hx₁ hx₂ ht
  have hnorm : ‖banachRetardedSemigroup hτ hF t φ₁ - banachRetardedSemigroup hτ hF t φ₂‖ =
      ODE.historySupNorm τ (ODE.historySegment
        (banachRetardedSol hτ hF φ₁ - banachRetardedSol hτ hF φ₂) t) := by
    have h1 := norm_historyRestriction_sub_eq_historySupNorm hτ hx₁.continuousOn hx₂.continuousOn
      t ht
    simpa only [banachRetardedSemigroup_def, max_eq_left ht] using h1
  have hinit : ODE.historySupNorm τ (banachHistoryLift hτ φ₁ - banachHistoryLift hτ φ₂) =
      ‖φ₁ - φ₂‖ :=
    historySupNorm_banachHistoryLift hτ (φ₁ - φ₂)
  rw [hnorm, ← hinit]
  exact hgron

end BanachRFDE

section DiscreteDelay

/-- Evaluation tuple $(x(0), x(-\tau_1), \dots, x(-\tau_k)) \in (\mathbb{R}^n)^{k+1}$ extracted
from a history $\varphi \colon \mathbb{R} \to \mathbb{R}^n$ at discrete delays $\tau_1, \dots,
\tau_k$. -/
def discreteDelayArg {n k : ℕ} (τvec : Fin k → ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    Fin (k + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.cases (φ 0) fun j ↦ φ (-(τvec j))

/-- Definitional unfolding of `discreteDelayArg`. -/
lemma discreteDelayArg_def {n k : ℕ} (τvec : Fin k → ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    discreteDelayArg τvec φ = Fin.cases (φ 0) fun j ↦ φ (-(τvec j)) := rfl

/-- Head evaluation of `discreteDelayArg` at index `0`. -/
@[simp, grind =] lemma discreteDelayArg_zero {n k : ℕ} (τvec : Fin k → ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    discreteDelayArg τvec φ 0 = φ 0 := rfl

/-- Delayed evaluation of `discreteDelayArg` at successor index `j.succ`. -/
@[simp, grind =] lemma discreteDelayArg_succ {n k : ℕ} (τvec : Fin k → ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    discreteDelayArg τvec φ j.succ = φ (-(τvec j)) := rfl

/-- Discrete-delay vector field $\varphi \mapsto g(\varphi(0), \varphi(-\tau_1), \dots,
\varphi(-\tau_k))$ induced by $g \colon (\mathbb{R}^n)^{k+1} \to \mathbb{R}^n$. -/
def discreteDelayField {n k : ℕ} (τvec : Fin k → ℝ)
    (g : (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  g (discreteDelayArg τvec φ)

/-- Definitional unfolding of `discreteDelayField`. -/
lemma discreteDelayField_def {n k : ℕ} (τvec : Fin k → ℝ)
    (g : (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    discreteDelayField τvec g φ = g (discreteDelayArg τvec φ) := rfl

/-- Evaluating a discrete-delay vector field on a history segment $x_t$ yields
$g(x(t), x(t - \tau_1), \dots, x(t - \tau_k))$. -/
@[simp, grind =] lemma discreteDelayField_historySegment {n k : ℕ} (τvec : Fin k → ℝ)
    (g : (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    discreteDelayField τvec g (ODE.historySegment x t) =
      g (Fin.cases (x t) fun j ↦ x (t - τvec j)) := by
  rw [discreteDelayField_def]
  congr 1; ext i
  cases i using Fin.cases with
  | zero => simp [ODE.historySegment_apply]
  | succ j => simp [ODE.historySegment_apply, sub_eq_add_neg]

/-- If all discrete delays lie in $[0, \tau]$ ($\tau \ge 0$) and $g$ is $L$-Lipschitz, then
`discreteDelayField τvec g` is history-Lipschitz with delay $\tau$ and constant $L$. -/
theorem isRetardedLipschitz_discreteDelayField {n k : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {τvec : Fin k → ℝ} (hτvec : ∀ j, τvec j ∈ Icc 0 τ) {L : ℝ≥0}
    {g : (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hg : LipschitzWith L g) :
    ODE.IsRetardedLipschitz (discreteDelayField τvec g) τ (L : ℝ) := by
  rw [ODE.isRetardedLipschitz_iff]
  refine ⟨L.coe_nonneg, fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩
  rw [discreteDelayField_def, discreteDelayField_def, ← dist_eq_norm]
  have hlip : dist (g (discreteDelayArg τvec φ₁)) (g (discreteDelayArg τvec φ₂)) ≤
      (L : ℝ) * ‖discreteDelayArg τvec (φ₁ - φ₂)‖ := by
    have hdiff : discreteDelayArg τvec φ₁ - discreteDelayArg τvec φ₂ =
        discreteDelayArg τvec (φ₁ - φ₂) := by
      ext i m; cases i using Fin.cases <;> rfl
    simpa only [dist_eq_norm, hdiff] using
      hg.dist_le_mul (discreteDelayArg τvec φ₁) (discreteDelayArg τvec φ₂)
  have harg : ‖discreteDelayArg τvec (φ₁ - φ₂)‖ ≤ ODE.historySupNorm τ (φ₁ - φ₂) := by
    rw [pi_norm_le_iff_of_nonneg (ODE.historySupNorm_nonneg τ (φ₁ - φ₂))]
    intro i
    cases i using Fin.cases with
    | zero =>
      simpa only [discreteDelayArg_zero] using
        ODE.norm_apply_le_historySupNorm (h₁.sub h₂) ⟨neg_nonpos.mpr hτ, le_rfl⟩
    | succ j =>
      simpa only [discreteDelayArg_succ] using ODE.norm_apply_le_historySupNorm (h₁.sub h₂)
        ⟨neg_le_neg (hτvec j).2, neg_nonpos.mpr (hτvec j).1⟩
  exact hlip.trans (mul_le_mul_of_nonneg_left harg L.coe_nonneg)

/-- Specialization of `isRetardedLipschitz_discreteDelayField` to strictly increasing positive
delays $0 < \tau_1 < \cdots < \tau_k$ with maximum delay $\tau = \tau_k$. -/
theorem isRetardedLipschitz_discreteDelayField_strictMono {n k : ℕ} [NeZero k]
    {τvec : Fin k → ℝ} (hτ0 : 0 < τvec 0) (hmono : StrictMono τvec) {L : ℝ≥0}
    {g : (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hg : LipschitzWith L g) :
    ODE.IsRetardedLipschitz (discreteDelayField τvec g)
      (τvec ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩) (L : ℝ) := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
  have hτ : 0 ≤ τvec last := (hτ0.trans_le (hmono.monotone (Fin.zero_le last))).le
  refine isRetardedLipschitz_discreteDelayField hτ (fun j ↦ ?_) hg
  exact ⟨(hτ0.trans_le (hmono.monotone (Fin.zero_le j))).le,
    hmono.monotone (Nat.le_sub_one_of_lt j.2)⟩

/-- **Global existence and uniqueness** for the discrete-delay RFDE
$x'(t) = g(x(t), x(t - \tau_1), \dots, x(t - \tau_k))$ with $\tau_j \in [0, \tau]$ and
Lipschitz $g$. -/
theorem existsUnique_isGlobalRetardedSol_discreteDelay {n k : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {τvec : Fin k → ℝ} (hτvec : ∀ j, τvec j ∈ Icc 0 τ) {L : ℝ≥0}
    {g : (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hg : LipschitzWith L g) {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      ODE.IsGlobalRetardedSol τ (discreteDelayField τvec g) φ x ∧
        ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
          ODE.IsGlobalRetardedSol τ (discreteDelayField τvec g) φ y →
          EqOn y x (Ici (-τ)) := by
  have hlip := isRetardedLipschitz_discreteDelayField hτ hτvec hg
  obtain ⟨x, hx⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz hτ hlip hφ
  exact ⟨x, hx, fun y hy ↦ ODE.eqOn_of_isGlobalRetardedSol hτ hlip hy hx (eqOn_refl _ _)⟩

/-- **Grönwall continuous dependence** for global solutions of the discrete-delay RFDE
$x'(t) = g(x(t), x(t - \tau_1), \dots, x(t - \tau_k))$. -/
theorem norm_sub_le_discreteDelay {n k : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {τvec : Fin k → ℝ} (hτvec : ∀ j, τvec j ∈ Icc 0 τ) {L : ℝ≥0}
    {g : (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    (hg : LipschitzWith L g) {φ₁ φ₂ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx₁ : ODE.IsGlobalRetardedSol τ (discreteDelayField τvec g) φ₁ x₁)
    (hx₂ : ODE.IsGlobalRetardedSol τ (discreteDelayField τvec g) φ₂ x₂)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x₁ t - x₂ t‖ ≤ ODE.historySupNorm τ (φ₁ - φ₂) * Real.exp ((L : ℝ) * t) :=
  ODE.norm_sub_le_of_isGlobalRetardedSol hτ
    (isRetardedLipschitz_discreteDelayField hτ hτvec hg) hx₁ hx₂ ht

end DiscreteDelay

section Witnesses

/-- Positive witness for $x'(t) = -x(t)$ with $n = 1, k = 1, \tau = 1$: nonzero initial state,
compatibility between `IsBanachRetardedSol` and `discreteDelayField`, and nontrivial semigroup
evolution $S(1, \varphi_0) \ne \varphi_0$. -/
theorem negEvalZero_banach_and_discreteDelay_witness :
    let hτ : (0 : ℝ) ≤ 1 := zero_le_one
    let F : C(Icc (-1 : ℝ) 0, EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
      fun φ ↦ -(φ ⟨0, by norm_num, le_rfl⟩)
    let g : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
      fun v ↦ -(v 0)
    let τvec : Fin 1 → ℝ := fun _ ↦ 1
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (-t) • EuclideanSpace.single 0 1
    LipschitzWith 1 g ∧
      ∃ (hF : LipschitzWith 1 F) (φ₀ : C(Icc (-1 : ℝ) 0, EuclideanSpace ℝ (Fin 1))),
        φ₀ ⟨0, by norm_num, le_rfl⟩ ≠ 0 ∧
        IsBanachRetardedSol hτ F φ₀ x ∧
        ODE.IsGlobalRetardedSol 1 (discreteDelayField τvec g) (banachHistoryLift hτ φ₀) x ∧
        (∀ t ≥ 0,
          liftBanachVectorField hτ F (ODE.historySegment x t) =
            discreteDelayField τvec g (ODE.historySegment x t)) ∧
        banachRetardedSemigroup hτ hF 1 φ₀ ≠ φ₀ := by
  intro hτ F g τvec x
  have hF : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ by
    simpa only [F, dist_neg_neg, NNReal.coe_one, one_mul] using
      ContinuousMap.dist_apply_le_dist (f := φ₁) (g := φ₂) ⟨0, by norm_num, le_rfl⟩
  have hg : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
    simpa only [g, dist_neg_neg, NNReal.coe_one, one_mul] using dist_le_pi_dist v₁ v₂ 0
  have hx_cont : ContinuousOn x (Ici (-1)) :=
    (Continuous.smul (Real.continuous_exp.comp continuous_neg) continuous_const).continuousOn
  let φ₀ : C(Icc (-1 : ℝ) 0, EuclideanSpace ℝ (Fin 1)) := historyRestriction hτ hx_cont 0 le_rfl
  have hφ0_ne : φ₀ ⟨0, by norm_num, le_rfl⟩ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [φ₀, x] at hcoord
  have hinit : EqOn x (banachHistoryLift hτ φ₀) (Icc (-1) 0) :=
    (eqOn_banachHistoryLift hτ φ₀ fun s hs ↦ by
      simp [φ₀, historyRestriction_apply]).symm
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (-(x t)) (Ici 0) t := fun t _ ↦ by
    have hd : HasDerivAt x (-(Real.exp (-t) • EuclideanSpace.single 0 (1 : ℝ))) t :=
      ((hasDerivAt_neg t).exp.smul_const (EuclideanSpace.single 0 (1 : ℝ))).congr_deriv
        (by simp only [mul_neg, mul_one, neg_smul])
    exact hd.hasDerivWithinAt
  have hx_banach : IsBanachRetardedSol hτ F φ₀ x := by
    rw [isBanachRetardedSol_iff, ODE.isGlobalRetardedSol_iff]
    refine ⟨hinit, hx_cont, fun t (ht : 0 ≤ t) ↦ ?_⟩
    rw [liftBanachVectorField_historyRestriction hτ F hx_cont ht]
    dsimp only [F]
    rw [historyRestriction_apply, add_zero]
    exact hderiv t ht
  have hx_disc :
      ODE.IsGlobalRetardedSol 1 (discreteDelayField τvec g) (banachHistoryLift hτ φ₀) x := by
    rw [ODE.isGlobalRetardedSol_iff]
    refine ⟨hinit, hx_cont, fun t ht ↦ ?_⟩
    simpa only [discreteDelayField_historySegment, g, Fin.cases_zero] using hderiv t ht
  have hcompat : ∀ t ≥ 0,
      liftBanachVectorField hτ F (ODE.historySegment x t) =
        discreteDelayField τvec g (ODE.historySegment x t) := fun t ht ↦ by
    rw [liftBanachVectorField_historyRestriction hτ F hx_cont ht]
    dsimp only [F]
    rw [historyRestriction_apply, add_zero, discreteDelayField_historySegment]
    rfl
  have hS_ne : banachRetardedSemigroup hτ hF 1 φ₀ ≠ φ₀ := by
    intro hS
    have heq : banachRetardedSol hτ hF φ₀ 1 = x 1 :=
      (banachRetardedSol_eqOn_unique hτ hF φ₀ hx_banach (by simp : (1 : ℝ) ∈ Ici (-1))).symm
    have hpt := congrArg (fun ψ : C(Icc (-1 : ℝ) 0, EuclideanSpace ℝ (Fin 1)) ↦
      ψ ⟨0, by norm_num, le_rfl⟩ 0) hS
    rw [banachRetardedSemigroup_apply hτ hF zero_le_one φ₀ ⟨0, by norm_num, le_rfl⟩,
      add_zero, heq] at hpt
    simp only [φ₀, historyRestriction_apply, zero_add, x, neg_zero, Real.exp_zero, one_smul,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one] at hpt
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  exact ⟨hg, hF, φ₀, hφ0_ne, hx_banach, hx_disc, hcompat, hS_ne⟩

/-- Negative witness: the quadratic discrete-delay vector field $x \mapsto x(0)^2 e_0$ fails
`ODE.IsRetardedLipschitz` for every delay $\tau \in \mathbb{R}$ and constant $L \in \mathbb{R}$. -/
theorem not_isRetardedLipschitz_discreteDelayField_sq (τ : ℝ) (τvec : Fin 1 → ℝ) (L : ℝ) :
    ¬ ODE.IsRetardedLipschitz
      (discreteDelayField τvec
        (fun v : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
          ((v 0) 0 ^ 2) • EuclideanSpace.single (0 : Fin 1) 1))
      τ L := by
  intro hf
  have hL : 0 ≤ L := hf.nonneg
  let c : ℝ := L + 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let g : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
    fun v ↦ ((v 0) 0 ^ 2) • e₀
  change ODE.IsRetardedLipschitz (discreteDelayField τvec g) τ L at hf
  have hlip := hf.norm_sub_le (φ₁ := fun _ ↦ c • e₀) (φ₂ := 0)
    continuousOn_const continuousOn_const
  have hsup : ODE.historySupNorm τ ((fun _ : ℝ ↦ c • e₀) - 0) ≤ L + 1 := by
    rcases lt_or_ge τ 0 with hτ_neg | hτ_nonneg
    · rw [sub_zero, ODE.historySupNorm_of_neg hτ_neg]; linarith
    · refine ODE.historySupNorm_le_of_forall_le hτ_nonneg fun _ _ ↦ ?_
      simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, norm_smul, Real.norm_eq_abs,
        e₀, EuclideanSpace.single, PiLp.norm_single, abs_one, mul_one]
      exact (abs_of_nonneg (by linarith : 0 ≤ c)).le
  have hlhs :
      ‖discreteDelayField τvec g (fun _ ↦ c • e₀) - discreteDelayField τvec g 0‖ =
        (L + 1) ^ 2 := by
    simp only [discreteDelayField_def, discreteDelayArg_zero, g, e₀, Pi.zero_apply,
      PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul,
      sub_zero, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one, norm_smul,
      Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, abs_one]
    exact abs_of_nonneg (sq_nonneg c)
  rw [hlhs] at hlip
  nlinarith

/-- Negative witness: the quadratic Banach-space vector field $\varphi \mapsto \varphi(0)^2 e_0$
fails `ODE.IsRetardedLipschitz` after lifting via `liftBanachVectorField`. -/
theorem not_isRetardedLipschitz_liftBanachVectorField_sq {τ : ℝ} (hτ : 0 ≤ τ) (L : ℝ) :
    ¬ ODE.IsRetardedLipschitz
      (liftBanachVectorField hτ
        (fun φ : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin 1)) ↦
          ((φ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩) 0 ^ 2) • EuclideanSpace.single (0 : Fin 1) 1))
      τ L := by
  intro hf
  have hL : 0 ≤ L := hf.nonneg
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let F : C(Icc (-τ) (0 : ℝ), EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
    fun φ ↦ ((φ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩) 0 ^ 2) • e₀
  change ODE.IsRetardedLipschitz (liftBanachVectorField hτ F) τ L at hf
  let c : ℝ := L + 1
  have hlip := hf.norm_sub_le (φ₁ := fun _ ↦ c • e₀) (φ₂ := 0)
    continuousOn_const continuousOn_const
  have h0 : ContinuousOn (0 : ℝ → EuclideanSpace ℝ (Fin 1)) (Icc (-τ) 0) :=
    continuous_zero.continuousOn
  rw [liftBanachVectorField_apply_of_continuousOn hτ F continuousOn_const,
    liftBanachVectorField_apply_of_continuousOn hτ F h0] at hlip
  have hsup : ODE.historySupNorm τ ((fun _ : ℝ ↦ c • e₀) - 0) ≤ L + 1 := by
    refine ODE.historySupNorm_le_of_forall_le hτ fun _ _ ↦ ?_
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, norm_smul, Real.norm_eq_abs,
      e₀, EuclideanSpace.single, PiLp.norm_single, abs_one, mul_one]
    exact (abs_of_nonneg (by linarith : 0 ≤ c)).le
  have hlhs : ‖F ⟨fun _ ↦ c • e₀, continuousOn_const.comp_continuous continuous_subtype_val
      fun s ↦ s.2⟩ - F ⟨fun s ↦ (0 : ℝ → EuclideanSpace ℝ (Fin 1)) s.1,
      h0.comp_continuous continuous_subtype_val fun s ↦ s.2⟩‖ = (L + 1) ^ 2 := by
    simp only [F, e₀, ContinuousMap.coe_mk, Pi.zero_apply, PiLp.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one, norm_smul, Real.norm_eq_abs,
      EuclideanSpace.single, PiLp.norm_single, abs_one]
    exact abs_of_nonneg (sq_nonneg c)
  rw [hlhs] at hlip
  nlinarith

end Witnesses

end Papers.arxiv_2407_19640
