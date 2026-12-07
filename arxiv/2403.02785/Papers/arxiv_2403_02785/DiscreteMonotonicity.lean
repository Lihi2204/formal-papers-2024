module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v2),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2403_02785.Existence
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Discrete Multivalued Operator and Monotonicity for the Semi-Lagrangian MFG Scheme

This module formalizes the discrete multivalued operator $A_{\rho, h}$ and its monotonicity in
Section 7.1 (`\label{monotonicity}`, subsection *Multivalued map*, lines 1134–1315) of
`arXiv:2403.02785v2`, proved in Lean under standard Lean axioms:

1. **Relaxed optimal controls and discrete multivalued operator $A_{\rho, h}$
   (`IsCompactGridDensity`, `IsRelaxedControlSelection`, `diracControlSelection`, `discreteHJRes`,
   `discreteFPRes`, `discreteBalRes`, `discreteMFGPairing`)**: models relaxed controls in
   $\mathcal{M}[u]$ on `MeasureTheory.ProbabilityMeasure ℝ`, proves independence of the integrated
   HJB objective from the relaxed control selection (`integral_slObjective_eq_slStepOp`), the
   Lagrangian price-cancellation identity `\eqref{eq:L_identity}` (`slObjective_sub_price_eq`), and
   the relaxed transport-interpolation adjoint identity `\eqref{eq:beta_I_identity}`
   (`relaxedTransport_duality`).
2. **Discrete summation-by-parts and monotonicity (`discreteMFGPairing_sub_eq`,
   `discreteMFGPairing_sub_nonneg`, `discreteMFGPairing_not_monotone_without_bc`)**: proves the
   exact summation-by-parts decomposition keeping temporal boundary terms explicit at $k = 0$ and
   $k = N$, establishes monotonicity on triples sharing boundary data $m_0 = \tilde{m}_0$ and
   $u_N = \tilde{u}_N$, and provides a genuine-carrier counterexample
   when $m_0 \neq \tilde{m}_0$.

## Main declarations

* `Papers.arxiv_2403_02785.IsCompactGridDensity`: compactly supported nonnegative grid density.
* `Papers.arxiv_2403_02785.IsRelaxedControlSelection`,
  `Papers.arxiv_2403_02785.diracControlSelection`: relaxed optimal-control family
  $\mu \in \mathcal{M}[u]$ and deterministic Dirac embedding.
* `Papers.arxiv_2403_02785.discreteHJRes`, `Papers.arxiv_2403_02785.discreteFPRes`,
  `Papers.arxiv_2403_02785.discreteBalRes`, `Papers.arxiv_2403_02785.discreteMFGPairing`:
  components and spacetime inner-product pairing of $A_{\rho, h}$.
* `Papers.arxiv_2403_02785.integral_slObjective_eq_slStepOp`,
  `Papers.arxiv_2403_02785.slObjective_sub_price_eq`,
  `Papers.arxiv_2403_02785.relaxedTransport_duality`: relaxed HJB evaluation, Lagrangian price
  cancellation, and transport-interpolation duality.
* `Papers.arxiv_2403_02785.discreteMFGPairing_sub_eq`,
  `Papers.arxiv_2403_02785.discreteMFGPairing_sub_nonneg`,
  `Papers.arxiv_2403_02785.discreteMFGPairing_not_monotone_without_bc`: discrete monotonicity and
  boundary-condition counterexample.

## Source correspondence

* Section `\label{monotonicity}`, `\eqref{eq:multivalued}`,
  `\eqref{eq:alpha*_balance_discretization}`, `\eqref{eq:L_identity}`, `\eqref{eq:beta_I_identity}`,
  and Lemma `\label{lem:monotonicity}` (lines 1134–1275): `IsCompactGridDensity`,
  `IsRelaxedControlSelection`, `diracControlSelection`, `discreteHJRes`, `discreteFPRes`,
  `discreteBalRes`, `discreteMFGPairing`, `integral_slObjective_eq_slStepOp`,
  `slObjective_sub_price_eq`, `relaxedTransport_duality`, `discreteMFGPairing_sub_eq`,
  `discreteMFGPairing_sub_nonneg`.

## Formalization Notes

* In `arXiv:2403.02785v2`, Lemma 7.2 (`\label{lem:monotonicity}`, lines 1171–1175) states
  monotonicity of $A_{\rho, h}$ for arbitrary nonnegative triples $w, \tilde{w}$ without writing
  the boundary conditions $m_{i,0} = \tilde{m}_{i,0}$ and $u_{i,N} = \tilde{u}_{i,N}$ (which are
  imposed on $D_+^b$ in line 1050 and on test triples in line 1338). Summation by parts produces
  the boundary term $h \rho \sum_i ((m_{i,N} - \tilde{m}_{i,N})(u_{i,N} - \tilde{u}_{i,N}) -
  (m_{i,0} - \tilde{m}_{i,0})(u_{i,0} - \tilde{u}_{i,0}))$, which can be strictly negative when
  $m_0 \neq \tilde{m}_0$ (`discreteMFGPairing_not_monotone_without_bc`) and vanishes whenever
  $m_0 = \tilde{m}_0$ and $u_N = \tilde{u}_N$ (`discreteMFGPairing_sub_nonneg`).
-/

@[expose] public section

namespace Papers.arxiv_2403_02785

open MeasureTheory

/-! ### Section 1: Relaxed Controls and the Discrete Multivalued Operator `A_{ρ, h}` -/

/-- Compactly supported nonnegative spatial grid density on `0, ..., N`. -/
def IsCompactGridDensity (M_x N : ℕ) (m : ℕ → ℤ → ℝ) : Prop :=
  (∀ k ≤ N, ∀ i : ℤ, 0 ≤ m k i) ∧ ∀ k ≤ N, ∀ i : ℤ, (M_x : ℤ) < |i| → m k i = 0

theorem isCompactGridDensity_def (M_x N : ℕ) (m : ℕ → ℤ → ℝ) :
    IsCompactGridDensity M_x N m =
      ((∀ k ≤ N, ∀ i : ℤ, 0 ≤ m k i) ∧ ∀ k ≤ N, ∀ i : ℤ, (M_x : ℤ) < |i| → m k i = 0) := rfl

@[simp, grind =] theorem isCompactGridDensity_iff (M_x N : ℕ) (m : ℕ → ℤ → ℝ) :
    IsCompactGridDensity M_x N m ↔
      (∀ k ≤ N, ∀ i : ℤ, 0 ≤ m k i) ∧ ∀ k ≤ N, ∀ i : ℤ, (M_x : ℤ) < |i| → m k i = 0 := Iff.rfl

/-- Relaxed optimal-control selection `μ ∈ ℳ[u]`: at each `k < N` and `i : ℤ`, `μ k i` is a Borel
probability measure concentrated on `slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i` and uniformly
supported in `[-R_α, R_α]`. -/
def IsRelaxedControlSelection (l₀ V : ℝ → ℝ) (ρ h : ℝ) (N : ℕ) (u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ)
    (μ : ℕ → ℤ → ProbabilityMeasure ℝ) : Prop :=
  (∀ k < N, ∀ i : ℤ,
    ((μ k i : Measure ℝ) (slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i)ᶜ) = 0) ∧
    ∃ R_α : ℝ, 0 ≤ R_α ∧ ∀ k < N, ∀ i : ℤ, ((μ k i : Measure ℝ) (Set.Icc (-R_α) R_α)ᶜ) = 0

theorem isRelaxedControlSelection_def (l₀ V : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) (μ : ℕ → ℤ → ProbabilityMeasure ℝ) :
    IsRelaxedControlSelection l₀ V ρ h N u ϖ μ ↔
      (∀ k < N, ∀ i : ℤ,
        ((μ k i : Measure ℝ) (slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i)ᶜ) = 0) ∧
        ∃ R_α : ℝ, 0 ≤ R_α ∧
          ∀ k < N, ∀ i : ℤ, ((μ k i : Measure ℝ) (Set.Icc (-R_α) R_α)ᶜ) = 0 := Iff.rfl

@[simp, grind =] theorem isRelaxedControlSelection_iff (l₀ V : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) (μ : ℕ → ℤ → ProbabilityMeasure ℝ) :
    IsRelaxedControlSelection l₀ V ρ h N u ϖ μ ↔
      (∀ k < N, ∀ i : ℤ,
        ((μ k i : Measure ℝ) (slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i)ᶜ) = 0) ∧
        ∃ R_α : ℝ, 0 ≤ R_α ∧
          ∀ k < N, ∀ i : ℤ, ((μ k i : Measure ℝ) (Set.Icc (-R_α) R_α)ᶜ) = 0 := Iff.rfl

/-- Canonical Dirac probability-measure family `δ_{α(k, i)}` associated with a deterministic
control grid `α : ℕ → ℤ → ℝ`. -/
noncomputable def diracControlSelection (α : ℕ → ℤ → ℝ) (k : ℕ) (i : ℤ) :
    ProbabilityMeasure ℝ :=
  ⟨Measure.dirac (α k i), Measure.dirac.isProbabilityMeasure⟩

@[simp, grind =] theorem coe_diracControlSelection (α : ℕ → ℤ → ℝ) (k : ℕ) (i : ℤ) :
    ((diracControlSelection α k i : ProbabilityMeasure ℝ) : Measure ℝ) =
      Measure.dirac (α k i) := rfl

/-- Integration against `diracControlSelection α k i` evaluates at `α k i`. -/
theorem integral_diracControlSelection (α : ℕ → ℤ → ℝ) (k : ℕ) (i : ℤ)
    (f : ℝ → ℝ) :
    (∫ a, f a ∂(diracControlSelection α k i : Measure ℝ)) = f (α k i) :=
  integral_dirac f (α k i)

/-- Closedness of `slMinimizerSet` when `uNext` is spatially Lipschitz on `gridX ρ`. -/
theorem isClosed_slMinimizerSet_of_gridLipschitz {l₀ V : ℝ → ℝ} {κ ρ h ϖk L : ℝ} {uNext : ℤ → ℝ}
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ)
    (hu_lip : ∀ i₁ i₂ : ℤ, |uNext i₁ - uNext i₂| ≤ L * |gridX ρ i₁ - gridX ρ i₂|) (i : ℤ) :
    IsClosed (slMinimizerSet l₀ V ρ h ϖk uNext i) := by
  let L₀ : NNReal := Real.toNNReal (max L 0)
  have hu_nn : ∀ i₁ i₂ : ℤ, |uNext i₁ - uNext i₂| ≤ (L₀ : ℝ) * |gridX ρ i₁ - gridX ρ i₂| :=
    fun i₁ i₂ ↦ by
      rw [Real.coe_toNNReal _ (le_max_right L 0)]
      exact (hu_lip i₁ i₂).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (abs_nonneg _))
  have hcont : Continuous (slObjective l₀ V ρ h ϖk uNext i) := by
    rw [slObjective_def]
    have hI_cont : Continuous (p1Interp ρ uNext) :=
      (lipschitzWith_p1Interp_of_gridLipschitz hρ hu_nn).continuous
    have hf_cont : Continuous (charFoot ρ h i) := by rw [charFoot_def]; fun_prop
    exact (hI_cont.comp hf_cont).add (continuous_const.mul
      ((hl₀.1.continuous.add continuous_const).add (continuous_const.mul continuous_id)))
  rw [show slMinimizerSet l₀ V ρ h ϖk uNext i =
      ⋂ β : ℝ, {α : ℝ | slObjective l₀ V ρ h ϖk uNext i α ≤ slObjective l₀ V ρ h ϖk uNext i β} by
    ext α; simp [slMinimizerSet_def]]
  exact isClosed_iInter fun β ↦ isClosed_le hcont continuous_const

/-- Any uniformly bounded deterministic minimizer selector `α` induces a relaxed control selection
`diracControlSelection α ∈ ℳ[u]`. -/
theorem isRelaxedControlSelection_dirac {l₀ V : ℝ → ℝ} {ρ h R_α : ℝ} {N : ℕ}
    {u : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ} {α : ℕ → ℤ → ℝ} (hR : 0 ≤ R_α)
    (hmin : ∀ k < N, ∀ i : ℤ, α k i ∈ slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i)
    (hbd : ∀ k < N, ∀ i : ℤ, |α k i| ≤ R_α)
    (hclosed : ∀ k < N, ∀ i : ℤ, IsClosed (slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i)) :
    IsRelaxedControlSelection l₀ V ρ h N u ϖ (diracControlSelection α) := by
  refine ⟨fun k hk i ↦ ?_, R_α, hR, fun k hk i ↦ ?_⟩
  · rw [coe_diracControlSelection, Measure.dirac_apply' _ (hclosed k hk i).measurableSet.compl]
    simp [hmin k hk i]
  · rw [coe_diracControlSelection, Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl]
    have hmem : α k i ∈ Set.Icc (-R_α) R_α := abs_le.mp (hbd k hk i)
    simp [hmem]

private theorem integrable_of_compact_prob {μ : ProbabilityMeasure ℝ} {R_α : ℝ}
    (hsupp : ((μ : Measure ℝ) (Set.Icc (-R_α) R_α)ᶜ) = 0) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (μ : Measure ℝ) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R_α) R_α)
    hf.continuousOn
  refine Integrable.mono' (integrable_const M) hf.aestronglyMeasurable ?_
  rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
  refine measure_mono_null (fun a (ha : ¬ ‖f a‖ ≤ M) ↦ ?_) hsupp
  by_contra hmem; exact ha (hM a (not_not.mp hmem))

/-- First (HJ) component of $A_{\rho, h}[m, u, \varpi; \mu]$ at `(k, i)`. -/
noncomputable def discreteHJRes (l₀ V : ℝ → ℝ) (ρ h : ℝ) (u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ)
    (μ : ℕ → ℤ → ProbabilityMeasure ℝ) (k : ℕ) (i : ℤ) : ℝ :=
  -u k i + ∫ α, slObjective l₀ V ρ h (ϖ k) (u (k + 1)) i α ∂(μ k i : Measure ℝ)

theorem discreteHJRes_def (l₀ V : ℝ → ℝ) (ρ h : ℝ) (u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ)
    (μ : ℕ → ℤ → ProbabilityMeasure ℝ) (k : ℕ) (i : ℤ) :
    discreteHJRes l₀ V ρ h u ϖ μ k i =
      -u k i + ∫ α, slObjective l₀ V ρ h (ϖ k) (u (k + 1)) i α ∂(μ k i : Measure ℝ) := rfl

@[simp, grind =] theorem discreteHJRes_apply (l₀ V : ℝ → ℝ) (ρ h : ℝ) (u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ)
    (μ : ℕ → ℤ → ProbabilityMeasure ℝ) (k : ℕ) (i : ℤ) :
    discreteHJRes l₀ V ρ h u ϖ μ k i =
      -u k i + ∫ α, slObjective l₀ V ρ h (ϖ k) (u (k + 1)) i α ∂(μ k i : Measure ℝ) := rfl

/-- Second (FP transport) component of $A_{\rho, h}[m, u, \varpi; \mu]$ at `(k, i)`. -/
noncomputable def discreteFPRes (ρ h : ℝ) (m : ℕ → ℤ → ℝ)
    (μ : ℕ → ℤ → ProbabilityMeasure ℝ) (k : ℕ) (i : ℤ) : ℝ :=
  m (k + 1) i - ∑' n : ℤ, (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μ k n : Measure ℝ)) * m k n

theorem discreteFPRes_def (ρ h : ℝ) (m : ℕ → ℤ → ℝ)
    (μ : ℕ → ℤ → ProbabilityMeasure ℝ) (k : ℕ) (i : ℤ) :
    discreteFPRes ρ h m μ k i =
      m (k + 1) i -
        ∑' n : ℤ, (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μ k n : Measure ℝ)) * m k n := rfl

@[simp, grind =] theorem discreteFPRes_apply (ρ h : ℝ) (m : ℕ → ℤ → ℝ)
    (μ : ℕ → ℤ → ProbabilityMeasure ℝ) (k : ℕ) (i : ℤ) :
    discreteFPRes ρ h m μ k i =
      m (k + 1) i -
        ∑' n : ℤ, (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μ k n : Measure ℝ)) * m k n := rfl

/-- Third (market-clearing balance) component of $A_{\rho, h}[m, u, \varpi; \mu]$ at step `k`. -/
noncomputable def discreteBalRes (Q : ℝ → ℝ) (ρ h : ℝ) (m : ℕ → ℤ → ℝ)
    (μ : ℕ → ℤ → ProbabilityMeasure ℝ) (k : ℕ) : ℝ :=
  -h * ((∑' i : ℤ, (∫ α, α ∂(μ k i : Measure ℝ)) * m k i * ρ) - Q (gridT h k))

theorem discreteBalRes_def (Q : ℝ → ℝ) (ρ h : ℝ) (m : ℕ → ℤ → ℝ)
    (μ : ℕ → ℤ → ProbabilityMeasure ℝ) (k : ℕ) :
    discreteBalRes Q ρ h m μ k =
      -h * ((∑' i : ℤ, (∫ α, α ∂(μ k i : Measure ℝ)) * m k i * ρ) - Q (gridT h k)) := rfl

@[simp, grind =] theorem discreteBalRes_apply (Q : ℝ → ℝ) (ρ h : ℝ) (m : ℕ → ℤ → ℝ)
    (μ : ℕ → ℤ → ProbabilityMeasure ℝ) (k : ℕ) :
    discreteBalRes Q ρ h m μ k =
      -h * ((∑' i : ℤ, (∫ α, α ∂(μ k i : Measure ℝ)) * m k i * ρ) - Q (gridT h k)) := rfl

/-- Discrete spacetime pairing $\langle A_{\rho, h}[m, u, \varpi; \mu], (dm, du, d\varpi) \rangle$.
-/
noncomputable def discreteMFGPairing (l₀ V Q : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (m u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) (μ : ℕ → ℤ → ProbabilityMeasure ℝ)
    (dm du : ℕ → ℤ → ℝ) (dϖ : ℕ → ℝ) : ℝ :=
  h * ∑ k ∈ Finset.range N,
    (ρ * (∑' i : ℤ, discreteHJRes l₀ V ρ h u ϖ μ k i * dm k i) +
      ρ * (∑' i : ℤ, discreteFPRes ρ h m μ k i * du (k + 1) i) +
      discreteBalRes Q ρ h m μ k * dϖ k)

theorem discreteMFGPairing_def (l₀ V Q : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (m u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) (μ : ℕ → ℤ → ProbabilityMeasure ℝ)
    (dm du : ℕ → ℤ → ℝ) (dϖ : ℕ → ℝ) :
    discreteMFGPairing l₀ V Q ρ h N m u ϖ μ dm du dϖ =
      h * ∑ k ∈ Finset.range N,
        (ρ * (∑' i : ℤ, discreteHJRes l₀ V ρ h u ϖ μ k i * dm k i) +
          ρ * (∑' i : ℤ, discreteFPRes ρ h m μ k i * du (k + 1) i) +
          discreteBalRes Q ρ h m μ k * dϖ k) := rfl

/-- On any `μ ∈ IsRelaxedControlSelection`, `∫ α, slObjective ... α ∂(μ k i)` equals the minimal
value `slStepOp l₀ V ρ h (ϖ k) (u (k + 1)) i` (independent of the relaxed selection `μ`). -/
theorem integral_slObjective_eq_slStepOp {l₀ V : ℝ → ℝ} {ρ h : ℝ} {N : ℕ}
    {u : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ} {μ : ℕ → ℤ → ProbabilityMeasure ℝ}
    (hμ : IsRelaxedControlSelection l₀ V ρ h N u ϖ μ) {k : ℕ} (hk : k < N) (i : ℤ) :
    (∫ α, slObjective l₀ V ρ h (ϖ k) (u (k + 1)) i α ∂(μ k i : Measure ℝ)) =
      slStepOp l₀ V ρ h (ϖ k) (u (k + 1)) i := by
  have hae : ∀ᵐ α ∂(μ k i : Measure ℝ),
      slObjective l₀ V ρ h (ϖ k) (u (k + 1)) i α = slStepOp l₀ V ρ h (ϖ k) (u (k + 1)) i := by
    rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
    refine measure_mono_null (fun α (hα : ¬ slObjective l₀ V ρ h (ϖ k) (u (k + 1)) i α =
        slStepOp l₀ V ρ h (ϖ k) (u (k + 1)) i) ↦ ?_) (hμ.1 k hk i)
    by_contra hmem; exact hα (mem_slMinimizerSet_iff_eq_slStepOp.mp (not_not.mp hmem)).2
  rw [integral_congr_ae hae, integral_const]
  simp [Measure.real]

/-- Lagrangian price-cancellation identity `\eqref{eq:L_identity}`. -/
theorem slObjective_sub_price_eq (l₀ V : ℝ → ℝ) (ρ h ϖ₁ ϖ₂ : ℝ) (uNext : ℤ → ℝ) (i : ℤ)
    (α : ℝ) :
    slObjective l₀ V ρ h ϖ₁ uNext i α - h * ϖ₁ * α =
      slObjective l₀ V ρ h ϖ₂ uNext i α - h * ϖ₂ * α := by
  rw [slObjective_apply, slObjective_apply]; ring

/-- Relaxed transport-interpolation adjoint identity `\eqref{eq:beta_I_identity}`: for any
compactly supported slice `mk : ℤ → ℝ` and any `v : ℤ → ℝ`, summing the relaxed transport
pushforward against `v` equals integrating `p1Interp ρ v` against `mk` and `μk`. -/
theorem relaxedTransport_duality {ρ h R_α : ℝ} (hρ : 0 < ρ) {M_x : ℕ}
    {mk v : ℤ → ℝ} {μk : ℤ → ProbabilityMeasure ℝ}
    (hmk_supp : ∀ n : ℤ, (M_x : ℤ) < |n| → mk n = 0)
    (hμ_supp : ∀ n : ℤ, ((μk n : Measure ℝ) (Set.Icc (-R_α) R_α)ᶜ) = 0)
    (_hR : 0 ≤ R_α) :
    let M_out : ℕ := M_x + Nat.ceil (|h| * R_α / ρ) + 2
    (∀ i : ℤ, (M_out : ℤ) < |i| →
      (∑' n : ℤ, (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μk n : Measure ℝ)) * mk n) = 0) ∧
    (∑' i : ℤ,
      (∑' n : ℤ, (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μk n : Measure ℝ)) * mk n) * v i) =
      ∑' n : ℤ, mk n * ∫ α, p1Interp ρ v (charFoot ρ h n α) ∂(μk n : Measure ℝ) := by
  intro M_out
  let S_n : Finset ℤ := Finset.Icc (-(M_x : ℤ)) (M_x : ℤ)
  let S_i : Finset ℤ := Finset.Icc (-(M_out : ℤ)) (M_out : ℤ)
  have hvanish_basis : ∀ n ∈ S_n, ∀ i ∉ S_i, ∀ α ∈ Set.Icc (-R_α) R_α,
      p1Basis ρ i (charFoot ρ h n α) = 0 := by
    intro n hn i hi α hα
    simp only [S_n, Finset.mem_Icc] at hn
    simp only [S_i, Finset.mem_Icc, not_and_or, not_le] at hi
    have hn_abs : |(n : ℝ)| ≤ (M_x : ℝ) := abs_le.mpr ⟨by exact_mod_cast hn.1,
      by exact_mod_cast hn.2⟩
    have hshift : |h * α| ≤ (Nat.ceil (|h| * R_α / ρ) : ℝ) * ρ := by
      rw [abs_mul]
      calc |h| * |α| ≤ |h| * R_α := mul_le_mul_of_nonneg_left (abs_le.mpr hα) (abs_nonneg h)
        _ = (|h| * R_α / ρ) * ρ := by field_simp [hρ.ne']
        _ ≤ (Nat.ceil (|h| * R_α / ρ) : ℝ) * ρ :=
            mul_le_mul_of_nonneg_right (Nat.le_ceil _) hρ.le
    have hfoot_abs : |charFoot ρ h n α| ≤ ((M_x : ℝ) + (Nat.ceil (|h| * R_α / ρ) : ℝ)) * ρ := by
      rw [charFoot_apply, gridX_apply]
      calc |(n : ℝ) * ρ + h * α| ≤ |(n : ℝ) * ρ| + |h * α| := abs_add_le _ _
        _ = |(n : ℝ)| * ρ + |h * α| := by rw [abs_mul, abs_of_pos hρ]
        _ ≤ (M_x : ℝ) * ρ + (Nat.ceil (|h| * R_α / ρ) : ℝ) * ρ :=
            add_le_add (mul_le_mul_of_nonneg_right hn_abs hρ.le) hshift
        _ = ((M_x : ℝ) + (Nat.ceil (|h| * R_α / ρ) : ℝ)) * ρ := by ring
    have hi_abs : ((M_out : ℝ) + 1) * ρ ≤ |gridX ρ i| := by
      rw [gridX_apply, abs_mul, abs_of_pos hρ]
      refine mul_le_mul_of_nonneg_right ?_ hρ.le
      rcases hi with hlt | hgt
      · have h2 : (i : ℝ) ≤ -(M_out : ℝ) - 1 := by exact_mod_cast (by omega : i ≤ -(M_out : ℤ) - 1)
        have hM0 : (0 : ℝ) ≤ (M_out : ℝ) := Nat.cast_nonneg M_out
        rw [abs_of_nonpos (by linarith)]; linarith
      · have h2 : (M_out : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : (M_out : ℤ) + 1 ≤ i)
        exact h2.trans (le_abs_self _)
    have hdist : ρ ≤ |charFoot ρ h n α - gridX ρ i| := by
      have htri := abs_sub_abs_le_abs_sub (gridX ρ i) (charFoot ρ h n α)
      rw [abs_sub_comm] at htri
      have hmout : ((M_out : ℝ) + 1) * ρ =
          ((M_x : ℝ) + (Nat.ceil (|h| * R_α / ρ) : ℝ) + 3) * ρ := by
        dsimp only [M_out]; push_cast; ring
      nlinarith
    exact p1Basis_eq_zero_of_abs_ge hρ hdist
  have hint_zero : ∀ n ∈ S_n, ∀ i ∉ S_i,
      (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μk n : Measure ℝ)) = 0 := by
    intro n hn i hi
    have hae : ∀ᵐ α ∂(μk n : Measure ℝ), p1Basis ρ i (charFoot ρ h n α) = 0 := by
      rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
      refine measure_mono_null (fun α (hα : ¬ p1Basis ρ i (charFoot ρ h n α) = 0) ↦ ?_)
        (hμ_supp n)
      by_contra hmem
      exact hα (hvanish_basis n hn i hi α (not_not.mp hmem))
    rw [integral_congr_ae hae, integral_zero]
  have hmk_out : ∀ n ∉ S_n, mk n = 0 := fun n hn ↦ by
    apply hmk_supp
    simp only [S_n, Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with hlt | hgt
    · rw [abs_of_neg (by omega)]; omega
    · exact hgt.trans_le (le_abs_self n)
  have hout_zero : ∀ i ∉ S_i,
      (∑' n : ℤ, (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μk n : Measure ℝ)) * mk n) = 0 := by
    intro i hi
    rw [tsum_eq_sum (s := S_n) fun n hn ↦ by rw [hmk_out n hn, mul_zero]]
    exact Finset.sum_eq_zero fun n hn ↦ by rw [hint_zero n hn i hi, zero_mul]
  refine ⟨fun i hi ↦ hout_zero i fun hmem ↦ ?_, ?_⟩
  · simp only [S_i, Finset.mem_Icc] at hmem; have := abs_le.mpr hmem; omega
  · rw [tsum_eq_sum (s := S_i) fun i hi ↦ by rw [hout_zero i hi, zero_mul]]
    have hinner : ∀ i ∈ S_i,
        (∑' n : ℤ, (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μk n : Measure ℝ)) * mk n) =
          ∑ n ∈ S_n, (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μk n : Measure ℝ)) * mk n :=
      fun i _ ↦ tsum_eq_sum fun n hn ↦ by rw [hmk_out n hn, mul_zero]
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hinner i hi, Finset.sum_mul], Finset.sum_comm,
      tsum_eq_sum (s := S_n) fun n hn ↦ by rw [hmk_out n hn, zero_mul]]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hp1_ae : ∀ᵐ α ∂(μk n : Measure ℝ),
        p1Interp ρ v (charFoot ρ h n α) = ∑ i ∈ S_i, v i * p1Basis ρ i (charFoot ρ h n α) := by
      rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
      refine measure_mono_null
        (fun α (hα : ¬ p1Interp ρ v (charFoot ρ h n α) =
          ∑ i ∈ S_i, v i * p1Basis ρ i (charFoot ρ h n α)) ↦ ?_) (hμ_supp n)
      by_contra hmem
      apply hα; rw [p1Interp_apply]
      exact tsum_eq_sum fun i hi ↦ by rw [hvanish_basis n hn i hi α (not_not.mp hmem), mul_zero]
    have hint_i : ∀ i ∈ S_i, Integrable (fun α ↦ v i * p1Basis ρ i (charFoot ρ h n α))
        (μk n : Measure ℝ) := fun i _ ↦ by
      refine integrable_of_compact_prob (hμ_supp n) ?_
      have hc : Continuous (charFoot ρ h n) := by rw [charFoot_def]; fun_prop
      exact continuous_const.mul ((continuous_p1Basis ρ i).comp hc)
    rw [integral_congr_ae hp1_ae, integral_finsetSum S_i hint_i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]; ring

/-! ### Section 2: Summation-by-Parts Identity and Discrete Monotonicity -/

/-- Summation-by-parts decomposition of
$\langle A_{\rho,h}[\tilde{w}, \tilde{\mu}], \tilde{w} - w \rangle -
 \langle A_{\rho,h}[w, \mu], \tilde{w} - w \rangle$, keeping explicit the temporal boundary terms
at $k = 0$ and $k = N$. -/
theorem discreteMFGPairing_sub_eq {l₀ V Q : ℝ → ℝ} {κ ρ h L₁ L₂ : ℝ} {M_x N : ℕ}
    {m₁ u₁ m₂ u₂ : ℕ → ℤ → ℝ} {ϖ₁ ϖ₂ : ℕ → ℝ}
    {μ₁ μ₂ : ℕ → ℤ → ProbabilityMeasure ℝ}
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ)
    (hm₁ : IsCompactGridDensity M_x N m₁) (hm₂ : IsCompactGridDensity M_x N m₂)
    (hu₁_lip : ∀ k ≤ N, ∀ i j : ℤ, |u₁ k i - u₁ k j| ≤ L₁ * |gridX ρ i - gridX ρ j|)
    (hu₂_lip : ∀ k ≤ N, ∀ i j : ℤ, |u₂ k i - u₂ k j| ≤ L₂ * |gridX ρ i - gridX ρ j|)
    (hμ₁ : IsRelaxedControlSelection l₀ V ρ h N u₁ ϖ₁ μ₁)
    (hμ₂ : IsRelaxedControlSelection l₀ V ρ h N u₂ ϖ₂ μ₂) :
    let S_x : Finset ℤ := Finset.Icc (-(M_x : ℤ)) (M_x : ℤ)
    discreteMFGPairing l₀ V Q ρ h N m₂ u₂ ϖ₂ μ₂
        (fun k i ↦ m₂ k i - m₁ k i) (fun k i ↦ u₂ k i - u₁ k i) (fun k ↦ ϖ₂ k - ϖ₁ k) -
      discreteMFGPairing l₀ V Q ρ h N m₁ u₁ ϖ₁ μ₁
        (fun k i ↦ m₂ k i - m₁ k i) (fun k i ↦ u₂ k i - u₁ k i) (fun k ↦ ϖ₂ k - ϖ₁ k) =
      h * ρ * (∑ i ∈ S_x, ((m₁ N i - m₂ N i) * (u₁ N i - u₂ N i) -
        (m₁ 0 i - m₂ 0 i) * (u₁ 0 i - u₂ 0 i))) +
      h * ∑ k ∈ Finset.range N, ρ * ∑ i ∈ S_x,
        (m₁ k i * ((∫ α, slObjective l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i α ∂(μ₁ k i : Measure ℝ)) -
            (∫ α, slObjective l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i α ∂(μ₂ k i : Measure ℝ))) +
          m₂ k i * ((∫ α, slObjective l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i α ∂(μ₂ k i : Measure ℝ)) -
            (∫ α, slObjective l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i α ∂(μ₁ k i : Measure ℝ)))) := by
  intro S_x
  rcases hμ₁.2 with ⟨R₁, hR₁, hsupp₁⟩
  rcases hμ₂.2 with ⟨R₂, hR₂, hsupp₂⟩
  have hm₁_out : ∀ k ≤ N, ∀ i ∉ S_x, m₁ k i = 0 := fun k hk i hi ↦ by
    apply hm₁.2 k hk i
    simp only [S_x, Finset.mem_Icc, not_and_or, not_le] at hi
    rcases hi with hlt | hgt
    · rw [abs_of_neg (by omega)]; omega
    · exact hgt.trans_le (le_abs_self i)
  have hm₂_out : ∀ k ≤ N, ∀ i ∉ S_x, m₂ k i = 0 := fun k hk i hi ↦ by
    apply hm₂.2 k hk i
    simp only [S_x, Finset.mem_Icc, not_and_or, not_le] at hi
    rcases hi with hlt | hgt
    · rw [abs_of_neg (by omega)]; omega
    · exact hgt.trans_le (le_abs_self i)
  have hstep_id : ∀ k ∈ Finset.range N,
      ((ρ * ∑' i : ℤ, discreteHJRes l₀ V ρ h u₂ ϖ₂ μ₂ k i * (m₂ k i - m₁ k i)) +
        (ρ * ∑' i : ℤ, discreteFPRes ρ h m₂ μ₂ k i * (u₂ (k + 1) i - u₁ (k + 1) i)) +
        discreteBalRes Q ρ h m₂ μ₂ k * (ϖ₂ k - ϖ₁ k)) -
      ((ρ * ∑' i : ℤ, discreteHJRes l₀ V ρ h u₁ ϖ₁ μ₁ k i * (m₂ k i - m₁ k i)) +
        (ρ * ∑' i : ℤ, discreteFPRes ρ h m₁ μ₁ k i * (u₂ (k + 1) i - u₁ (k + 1) i)) +
        discreteBalRes Q ρ h m₁ μ₁ k * (ϖ₂ k - ϖ₁ k)) =
      ρ * (∑ i ∈ S_x, ((m₁ (k + 1) i - m₂ (k + 1) i) * (u₁ (k + 1) i - u₂ (k + 1) i) -
        (m₁ k i - m₂ k i) * (u₁ k i - u₂ k i))) +
      ρ * ∑ i ∈ S_x,
        (m₁ k i * ((∫ α, slObjective l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i α ∂(μ₁ k i : Measure ℝ)) -
            (∫ α, slObjective l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i α ∂(μ₂ k i : Measure ℝ))) +
          m₂ k i * ((∫ α, slObjective l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i α ∂(μ₂ k i : Measure ℝ)) -
            (∫ α, slObjective l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i α ∂(μ₁ k i : Measure ℝ)))) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    let duNext : ℤ → ℝ := fun i ↦ u₂ (k + 1) i - u₁ (k + 1) i
    have hdu_lip : ∀ i j : ℤ, |duNext i - duNext j| ≤ (L₂ + L₁) * |gridX ρ i - gridX ρ j| := by
      intro i j; dsimp only [duNext]
      calc |(u₂ (k + 1) i - u₁ (k + 1) i) - (u₂ (k + 1) j - u₁ (k + 1) j)|
          = |(u₂ (k + 1) i - u₂ (k + 1) j) - (u₁ (k + 1) i - u₁ (k + 1) j)| := by ring_nf
        _ ≤ |u₂ (k + 1) i - u₂ (k + 1) j| + |u₁ (k + 1) i - u₁ (k + 1) j| := abs_sub _ _
        _ ≤ L₂ * |gridX ρ i - gridX ρ j| + L₁ * |gridX ρ i - gridX ρ j| :=
            add_le_add (hu₂_lip (k + 1) (Nat.succ_le_of_lt hkN) i j)
              (hu₁_lip (k + 1) (Nat.succ_le_of_lt hkN) i j)
        _ = (L₂ + L₁) * |gridX ρ i - gridX ρ j| := by ring
    have hhj₁ : (∑' i : ℤ, discreteHJRes l₀ V ρ h u₁ ϖ₁ μ₁ k i * (m₂ k i - m₁ k i)) =
        ∑ i ∈ S_x, discreteHJRes l₀ V ρ h u₁ ϖ₁ μ₁ k i * (m₂ k i - m₁ k i) :=
      tsum_eq_sum fun i hi ↦ by rw [hm₁_out k hkN.le i hi, hm₂_out k hkN.le i hi, sub_self,
        mul_zero]
    have hhj₂ : (∑' i : ℤ, discreteHJRes l₀ V ρ h u₂ ϖ₂ μ₂ k i * (m₂ k i - m₁ k i)) =
        ∑ i ∈ S_x, discreteHJRes l₀ V ρ h u₂ ϖ₂ μ₂ k i * (m₂ k i - m₁ k i) :=
      tsum_eq_sum fun i hi ↦ by rw [hm₁_out k hkN.le i hi, hm₂_out k hkN.le i hi, sub_self,
        mul_zero]
    have hfp_sum : ∀ (m : ℕ → ℤ → ℝ) (μ : ℕ → ℤ → ProbabilityMeasure ℝ) (R : ℝ),
        (∀ k' ≤ N, ∀ i : ℤ, (M_x : ℤ) < |i| → m k' i = 0) →
        (∀ k' ≤ N, ∀ i ∉ S_x, m k' i = 0) →
        (∀ i : ℤ, ((μ k i : Measure ℝ) (Set.Icc (-R) R)ᶜ) = 0) → 0 ≤ R →
        (∑' i : ℤ, discreteFPRes ρ h m μ k i * duNext i) =
          (∑ i ∈ S_x, m (k + 1) i * duNext i) -
            ∑ i ∈ S_x, m k i * ∫ α, p1Interp ρ duNext (charFoot ρ h i α) ∂(μ k i : Measure ℝ) := by
      intro m μ R hm_b hm_o hμ_s hR0
      have hd := relaxedTransport_duality (h := h) hρ (v := duNext) (hm_b k hkN.le) hμ_s hR0
      let M_all : ℕ := M_x + Nat.ceil (|h| * R / ρ) + 2
      let S_all : Finset ℤ := Finset.Icc (-(M_all : ℤ)) (M_all : ℤ)
      have hsub_S : S_x ⊆ S_all := fun i hi ↦ by
        simp only [S_x, S_all, Finset.mem_Icc] at hi ⊢
        have hmle : (M_x : ℤ) ≤ (M_all : ℤ) := by dsimp [M_all]; omega
        exact ⟨by linarith, by linarith⟩
      have hm_all : ∀ i ∉ S_all, m (k + 1) i = 0 := fun i hi ↦
        hm_o (k + 1) (Nat.succ_le_of_lt hkN) i fun hx ↦ hi (hsub_S hx)
      have htr_all : ∀ i ∉ S_all,
          (∑' n : ℤ, (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μ k n : Measure ℝ)) * m k n) = 0 := by
        intro i hi; apply hd.1 i
        simp only [S_all, Finset.mem_Icc, not_and_or, not_le] at hi
        rcases hi with hlt | hgt
        · have hneg : (M_all : ℤ) < -i := by omega
          have hi0 : i < 0 := by omega
          rw [abs_of_neg hi0]
          exact_mod_cast hneg
        · exact hgt.trans_le (le_abs_self i)
      have ht1 : (∑' i : ℤ, discreteFPRes ρ h m μ k i * duNext i) =
          ∑ i ∈ S_all, discreteFPRes ρ h m μ k i * duNext i :=
        tsum_eq_sum fun i hi ↦ by
          rw [discreteFPRes_apply, hm_all i hi, htr_all i hi, sub_self, zero_mul]
      have ht2 : (∑ i ∈ S_all,
          (∑' n : ℤ, (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μ k n : Measure ℝ)) * m k n) *
            duNext i) =
          ∑' i : ℤ,
            (∑' n : ℤ, (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μ k n : Measure ℝ)) * m k n) *
              duNext i :=
        (tsum_eq_sum fun i hi ↦ by rw [htr_all i hi, zero_mul]).symm
      have ht3 : (∑ i ∈ S_all, m (k + 1) i * duNext i) = ∑ i ∈ S_x, m (k + 1) i * duNext i :=
        (Finset.sum_subset hsub_S fun i _ hi ↦ by
          rw [hm_o (k + 1) (Nat.succ_le_of_lt hkN) i hi, zero_mul]).symm
      rw [ht1]; simp_rw [discreteFPRes_apply, sub_mul]
      rw [Finset.sum_sub_distrib, ht3, ht2, hd.2,
        tsum_eq_sum fun i hi ↦ by rw [hm_o k hkN.le i hi, zero_mul]]
    have hfp₁ := hfp_sum m₁ μ₁ R₁ hm₁.2 hm₁_out (hsupp₁ k hkN) hR₁
    have hfp₂ := hfp_sum m₂ μ₂ R₂ hm₂.2 hm₂_out (hsupp₂ k hkN) hR₂
    have hbal₁ : discreteBalRes Q ρ h m₁ μ₁ k =
        -h * ((∑ i ∈ S_x, (∫ α, α ∂(μ₁ k i : Measure ℝ)) * m₁ k i * ρ) - Q (gridT h k)) := by
      rw [discreteBalRes_apply, tsum_eq_sum (s := S_x) fun i hi ↦ by
        rw [hm₁_out k hkN.le i hi, mul_zero, zero_mul]]
    have hbal₂ : discreteBalRes Q ρ h m₂ μ₂ k =
        -h * ((∑ i ∈ S_x, (∫ α, α ∂(μ₂ k i : Measure ℝ)) * m₂ k i * ρ) - Q (gridT h k)) := by
      rw [discreteBalRes_apply, tsum_eq_sum (s := S_x) fun i hi ↦ by
        rw [hm₂_out k hkN.le i hi, mul_zero, zero_mul]]
    rw [hhj₁, hhj₂, hfp₁, hfp₂, hbal₁, hbal₂]
    have hint_comb : ∀ (μ : ℕ → ℤ → ProbabilityMeasure ℝ) (R : ℝ),
        (∀ i : ℤ, ((μ k i : Measure ℝ) (Set.Icc (-R) R)ᶜ) = 0) →
        ∀ i ∈ S_x,
        (∫ α, slObjective l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i α ∂(μ k i : Measure ℝ)) +
          (∫ α, p1Interp ρ duNext (charFoot ρ h i α) ∂(μ k i : Measure ℝ)) +
          h * (ϖ₂ k - ϖ₁ k) * (∫ α, α ∂(μ k i : Measure ℝ)) =
        ∫ α, slObjective l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i α ∂(μ k i : Measure ℝ) := by
      intro μ R hμ_s i _
      have hc_foot : Continuous (charFoot ρ h i) := by rw [charFoot_def]; fun_prop
      let N₁ : NNReal := Real.toNNReal (max L₁ 0)
      have hu₁_nn : ∀ i₁ i₂ : ℤ,
          |u₁ (k + 1) i₁ - u₁ (k + 1) i₂| ≤ (N₁ : ℝ) * |gridX ρ i₁ - gridX ρ i₂| := fun i₁ i₂ ↦ by
        rw [Real.coe_toNNReal _ (le_max_right L₁ 0)]
        exact (hu₁_lip (k + 1) (Nat.succ_le_of_lt hkN) i₁ i₂).trans
          (mul_le_mul_of_nonneg_right (le_max_left L₁ 0) (abs_nonneg _))
      let Ndu : NNReal := Real.toNNReal (max (L₂ + L₁) 0)
      have hdu_nn : ∀ i₁ i₂ : ℤ,
          |duNext i₁ - duNext i₂| ≤ (Ndu : ℝ) * |gridX ρ i₁ - gridX ρ i₂| := fun i₁ i₂ ↦ by
        rw [Real.coe_toNNReal _ (le_max_right (L₂ + L₁) 0)]
        exact (hdu_lip i₁ i₂).trans
          (mul_le_mul_of_nonneg_right (le_max_left (L₂ + L₁) 0) (abs_nonneg _))
      have hc_obj₁ : Continuous (slObjective l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i) := by
        rw [slObjective_def]
        exact ((lipschitzWith_p1Interp_of_gridLipschitz hρ hu₁_nn).continuous.comp hc_foot).add
          (continuous_const.mul ((hl₀.1.continuous.add continuous_const).add
            (continuous_const.mul continuous_id)))
      have hc_du : Continuous (fun α ↦ p1Interp ρ duNext (charFoot ρ h i α)) :=
        (lipschitzWith_p1Interp_of_gridLipschitz hρ hdu_nn).continuous.comp hc_foot
      have hi₁ := integrable_of_compact_prob (hμ_s i) hc_obj₁
      have hi₂ := integrable_of_compact_prob (hμ_s i) hc_du
      have hi₃ := integrable_of_compact_prob (hμ_s i) (continuous_id : Continuous fun α : ℝ ↦ α)
      have hi₁₂ : Integrable (fun α ↦ slObjective l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i α +
          p1Interp ρ duNext (charFoot ρ h i α)) (μ k i : Measure ℝ) := hi₁.add hi₂
      have hi₃' : Integrable (fun α ↦ h * (ϖ₂ k - ϖ₁ k) * α) (μ k i : Measure ℝ) :=
        hi₃.const_mul (h * (ϖ₂ k - ϖ₁ k))
      rw [← integral_const_mul, ← integral_add hi₁ hi₂, ← integral_add hi₁₂ hi₃']
      refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
      dsimp only [duNext]
      rw [slObjective_apply, slObjective_apply, p1Interp_apply, p1Interp_apply, p1Interp_apply]
      have hs₁ := summable_mul_p1Basis hρ (u₂ (k + 1)) (charFoot ρ h i α)
      have hs₂ := summable_mul_p1Basis hρ (u₁ (k + 1)) (charFoot ρ h i α)
      have hsub_p1 : (∑' j : ℤ, (u₂ (k + 1) j - u₁ (k + 1) j) *
          p1Basis ρ j (charFoot ρ h i α)) =
          (∑' j : ℤ, u₂ (k + 1) j * p1Basis ρ j (charFoot ρ h i α)) -
            ∑' j : ℤ, u₁ (k + 1) j * p1Basis ρ j (charFoot ρ h i α) := by
        simp_rw [sub_mul]; exact hs₁.tsum_sub hs₂
      rw [hsub_p1]; ring
    have hc₁ : ∀ i ∈ S_x,
        (∫ α, slObjective l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i α ∂(μ₁ k i : Measure ℝ)) =
        (∫ α, slObjective l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i α ∂(μ₁ k i : Measure ℝ)) +
          (∫ α, p1Interp ρ duNext (charFoot ρ h i α) ∂(μ₁ k i : Measure ℝ)) +
          h * (ϖ₂ k - ϖ₁ k) * (∫ α, α ∂(μ₁ k i : Measure ℝ)) :=
      fun i hi ↦ (hint_comb μ₁ R₁ (hsupp₁ k hkN) i hi).symm
    have hc₂ : ∀ i ∈ S_x,
        (∫ α, slObjective l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i α ∂(μ₂ k i : Measure ℝ)) =
        (∫ α, slObjective l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i α ∂(μ₂ k i : Measure ℝ)) +
          (∫ α, p1Interp ρ duNext (charFoot ρ h i α) ∂(μ₂ k i : Measure ℝ)) +
          h * (ϖ₂ k - ϖ₁ k) * (∫ α, α ∂(μ₂ k i : Measure ℝ)) :=
      fun i hi ↦ (hint_comb μ₂ R₂ (hsupp₂ k hkN) i hi).symm
    simp_rw [discreteHJRes_apply]
    have hbal_alg :
        (-h * ((∑ i ∈ S_x, (∫ α, α ∂(μ₂ k i : Measure ℝ)) * m₂ k i * ρ) - Q (gridT h k))) *
            (ϖ₂ k - ϖ₁ k) -
          (-h * ((∑ i ∈ S_x, (∫ α, α ∂(μ₁ k i : Measure ℝ)) * m₁ k i * ρ) - Q (gridT h k))) *
            (ϖ₂ k - ϖ₁ k) =
          -(ρ * ∑ i ∈ S_x, h * (ϖ₂ k - ϖ₁ k) *
            ((∫ α, α ∂(μ₂ k i : Measure ℝ)) * m₂ k i -
              (∫ α, α ∂(μ₁ k i : Measure ℝ)) * m₁ k i)) := by
      have heq1 : (∑ i ∈ S_x, (∫ α, α ∂(μ₂ k i : Measure ℝ)) * m₂ k i * ρ) =
          ρ * ∑ i ∈ S_x, (∫ α, α ∂(μ₂ k i : Measure ℝ)) * m₂ k i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      have heq2 : (∑ i ∈ S_x, (∫ α, α ∂(μ₁ k i : Measure ℝ)) * m₁ k i * ρ) =
          ρ * ∑ i ∈ S_x, (∫ α, α ∂(μ₁ k i : Measure ℝ)) * m₁ k i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      have hpull : ρ * ∑ i ∈ S_x, h * (ϖ₂ k - ϖ₁ k) *
          ((∫ α, α ∂(μ₂ k i : Measure ℝ)) * m₂ k i - (∫ α, α ∂(μ₁ k i : Measure ℝ)) * m₁ k i) =
        ρ * (h * (ϖ₂ k - ϖ₁ k) * ((∑ i ∈ S_x, (∫ α, α ∂(μ₂ k i : Measure ℝ)) * m₂ k i) -
          ∑ i ∈ S_x, (∫ α, α ∂(μ₁ k i : Measure ℝ)) * m₁ k i)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [heq1, heq2, hpull]; ring
    have hsum_eq :
        ((ρ * ∑ i ∈ S_x, (-u₂ k i +
            ∫ α, slObjective l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i α ∂(μ₂ k i : Measure ℝ)) *
              (m₂ k i - m₁ k i)) +
          (ρ * ((∑ i ∈ S_x, m₂ (k + 1) i * duNext i) -
            ∑ i ∈ S_x, m₂ k i *
              ∫ α, p1Interp ρ duNext (charFoot ρ h i α) ∂(μ₂ k i : Measure ℝ))) +
          (-h * ((∑ i ∈ S_x, (∫ α, α ∂(μ₂ k i : Measure ℝ)) * m₂ k i * ρ) - Q (gridT h k))) *
            (ϖ₂ k - ϖ₁ k)) -
        ((ρ * ∑ i ∈ S_x, (-u₁ k i +
            ∫ α, slObjective l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i α ∂(μ₁ k i : Measure ℝ)) *
              (m₂ k i - m₁ k i)) +
          (ρ * ((∑ i ∈ S_x, m₁ (k + 1) i * duNext i) -
            ∑ i ∈ S_x, m₁ k i *
              ∫ α, p1Interp ρ duNext (charFoot ρ h i α) ∂(μ₁ k i : Measure ℝ))) +
          (-h * ((∑ i ∈ S_x, (∫ α, α ∂(μ₁ k i : Measure ℝ)) * m₁ k i * ρ) - Q (gridT h k))) *
            (ϖ₂ k - ϖ₁ k)) =
        ρ * ∑ i ∈ S_x,
          (((-u₂ k i +
              ∫ α, slObjective l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i α ∂(μ₂ k i : Measure ℝ)) -
            (-u₁ k i +
              ∫ α, slObjective l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i α ∂(μ₁ k i : Measure ℝ))) *
            (m₂ k i - m₁ k i) +
          (m₂ (k + 1) i - m₁ (k + 1) i) * duNext i -
          (m₂ k i * (∫ α, p1Interp ρ duNext (charFoot ρ h i α) ∂(μ₂ k i : Measure ℝ)) -
            m₁ k i * (∫ α, p1Interp ρ duNext (charFoot ρ h i α) ∂(μ₁ k i : Measure ℝ))) -
          h * (ϖ₂ k - ϖ₁ k) *
            ((∫ α, α ∂(μ₂ k i : Measure ℝ)) * m₂ k i -
              (∫ α, α ∂(μ₁ k i : Measure ℝ)) * m₁ k i)) := by
      rw [show ∀ a1 a2 b1 b2 c1 c2 : ℝ,
          (a2 + b2 + c2) - (a1 + b1 + c1) = (a2 - a1) + (b2 - b1) + (c2 - c1) from
        fun _ _ _ _ _ _ ↦ by ring, hbal_alg, ← mul_sub, ← mul_sub, ← sub_eq_add_neg,
        ← mul_add, ← mul_sub]
      congr 1
      have hsub1 : ∀ f g : ℤ → ℝ, (∑ i ∈ S_x, f i) - ∑ i ∈ S_x, g i = ∑ i ∈ S_x, (f i - g i) :=
        fun f g ↦ (Finset.sum_sub_distrib f g).symm
      have hadd1 : ∀ f g : ℤ → ℝ, (∑ i ∈ S_x, f i) + ∑ i ∈ S_x, g i = ∑ i ∈ S_x, (f i + g i) :=
        fun f g ↦ (Finset.sum_add_distrib (f := f) (g := g)).symm
      have hr2 :
          ((∑ i ∈ S_x, m₂ (k + 1) i * duNext i) -
              ∑ i ∈ S_x, m₂ k i *
                ∫ α, p1Interp ρ duNext (charFoot ρ h i α) ∂(μ₂ k i : Measure ℝ)) -
            ((∑ i ∈ S_x, m₁ (k + 1) i * duNext i) -
              ∑ i ∈ S_x, m₁ k i *
                ∫ α, p1Interp ρ duNext (charFoot ρ h i α) ∂(μ₁ k i : Measure ℝ)) =
          ∑ i ∈ S_x, ((m₂ (k + 1) i - m₁ (k + 1) i) * duNext i -
            (m₂ k i * ∫ α, p1Interp ρ duNext (charFoot ρ h i α) ∂(μ₂ k i : Measure ℝ) -
              m₁ k i * ∫ α, p1Interp ρ duNext (charFoot ρ h i α) ∂(μ₁ k i : Measure ℝ))) := by
        rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) from fun _ _ _ _ ↦ by ring,
          hsub1, hsub1, hsub1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      rw [hsub1, hr2, hadd1, hsub1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hsum_eq, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hc₁ i hi, hc₂ i hi]; dsimp only [duNext]; ring
  rw [discreteMFGPairing_def, discreteMFGPairing_def, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl hstep_id, Finset.sum_add_distrib, mul_add]
  congr 1; rw [← Finset.mul_sum, ← mul_assoc, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_range_sub (fun k ↦ (m₁ k i - m₂ k i) * (u₁ k i - u₂ k i)) N

/-- **Discrete Monotonicity** (`discreteMFGPairing_sub_nonneg`): for any two compactly supported
nonnegative triples `(m₁, u₁, ϖ₁)` and `(m₂, u₂, ϖ₂)` sharing boundary data `m₁ 0 = m₂ 0` and
`u₁ N = u₂ N`, and any relaxed optimal-control selections `μ₁ ∈ ℳ[u₁]`, `μ₂ ∈ ℳ[u₂]`, the
multivalued operator $A_{\rho, h}$ satisfies $\langle A_{\rho,h}[w_2] - A_{\rho,h}[w_1], w_2 - w_1
\rangle \ge 0$. -/
theorem discreteMFGPairing_sub_nonneg {l₀ V Q : ℝ → ℝ} {κ ρ h L₁ L₂ : ℝ} {M_x N : ℕ}
    {m₁ u₁ m₂ u₂ : ℕ → ℤ → ℝ} {ϖ₁ ϖ₂ : ℕ → ℝ}
    {μ₁ μ₂ : ℕ → ℤ → ProbabilityMeasure ℝ}
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hm₁ : IsCompactGridDensity M_x N m₁) (hm₂ : IsCompactGridDensity M_x N m₂)
    (hm_init : ∀ i : ℤ, m₁ 0 i = m₂ 0 i) (hu_term : ∀ i : ℤ, u₁ N i = u₂ N i)
    (hu₁_lip : ∀ k ≤ N, ∀ i j : ℤ, |u₁ k i - u₁ k j| ≤ L₁ * |gridX ρ i - gridX ρ j|)
    (hu₂_lip : ∀ k ≤ N, ∀ i j : ℤ, |u₂ k i - u₂ k j| ≤ L₂ * |gridX ρ i - gridX ρ j|)
    (hμ₁ : IsRelaxedControlSelection l₀ V ρ h N u₁ ϖ₁ μ₁)
    (hμ₂ : IsRelaxedControlSelection l₀ V ρ h N u₂ ϖ₂ μ₂) :
    0 ≤ discreteMFGPairing l₀ V Q ρ h N m₂ u₂ ϖ₂ μ₂
          (fun k i ↦ m₂ k i - m₁ k i) (fun k i ↦ u₂ k i - u₁ k i) (fun k ↦ ϖ₂ k - ϖ₁ k) -
        discreteMFGPairing l₀ V Q ρ h N m₁ u₁ ϖ₁ μ₁
          (fun k i ↦ m₂ k i - m₁ k i) (fun k i ↦ u₂ k i - u₁ k i) (fun k ↦ ϖ₂ k - ϖ₁ k) := by
  rw [discreteMFGPairing_sub_eq hl₀ hρ hm₁ hm₂ hu₁_lip hu₂_lip hμ₁ hμ₂]
  have hbc : (∑ i ∈ Finset.Icc (-(M_x : ℤ)) (M_x : ℤ),
      ((m₁ N i - m₂ N i) * (u₁ N i - u₂ N i) - (m₁ 0 i - m₂ 0 i) * (u₁ 0 i - u₂ 0 i))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hm_init i, hu_term i]; ring
  rw [hbc, mul_zero, zero_add]
  refine mul_nonneg hh.le (Finset.sum_nonneg fun k hk ↦ mul_nonneg hρ.le
    (Finset.sum_nonneg fun i _ ↦ ?_))
  have hkN : k < N := Finset.mem_range.mp hk
  rcases hμ₁.2 with ⟨R₁, _, hsupp₁⟩
  rcases hμ₂.2 with ⟨R₂, _, hsupp₂⟩
  have hmin₂_eq := integral_slObjective_eq_slStepOp hμ₂ hkN i
  have hmin₁_eq := integral_slObjective_eq_slStepOp hμ₁ hkN i
  have hbdd₂ := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖ₂ k)
    hl₀ hρ hh (hu₂_lip (k + 1) (Nat.succ_le_of_lt hkN)) i).1
  have hbdd₁ := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖ₁ k)
    hl₀ hρ hh (hu₁_lip (k + 1) (Nat.succ_le_of_lt hkN)) i).1
  have hc_obj : ∀ (u : ℤ → ℝ) (L ϖk : ℝ),
      (∀ i₁ i₂ : ℤ, |u i₁ - u i₂| ≤ L * |gridX ρ i₁ - gridX ρ i₂|) →
      Continuous (slObjective l₀ V ρ h ϖk u i) := fun u L ϖk hul ↦ by
    let NL : NNReal := Real.toNNReal (max L 0)
    have hunn : ∀ i₁ i₂ : ℤ, |u i₁ - u i₂| ≤ (NL : ℝ) * |gridX ρ i₁ - gridX ρ i₂| :=
      fun i₁ i₂ ↦ by
        rw [Real.coe_toNNReal _ (le_max_right L 0)]
        exact (hul i₁ i₂).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (abs_nonneg _))
    rw [slObjective_def]
    exact ((lipschitzWith_p1Interp_of_gridLipschitz hρ hunn).continuous.comp
      (by rw [charFoot_def]; fun_prop)).add (continuous_const.mul
        ((hl₀.1.continuous.add continuous_const).add (continuous_const.mul continuous_id)))
  have hle₁ : slStepOp l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i ≤
      ∫ α, slObjective l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i α ∂(μ₁ k i : Measure ℝ) := by
    have hconst : slStepOp l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i =
        ∫ _α, slStepOp l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i ∂(μ₁ k i : Measure ℝ) := by
      rw [integral_const]; simp [Measure.real]
    rw [hconst]
    exact integral_mono (integrable_const _) (integrable_of_compact_prob (hsupp₁ k hkN i)
      (hc_obj _ _ _ (hu₂_lip (k + 1) (Nat.succ_le_of_lt hkN))))
      fun α ↦ slStepOp_le_slObjective hbdd₂ α
  have hle₂ : slStepOp l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i ≤
      ∫ α, slObjective l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i α ∂(μ₂ k i : Measure ℝ) := by
    have hconst : slStepOp l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i =
        ∫ _α, slStepOp l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i ∂(μ₂ k i : Measure ℝ) := by
      rw [integral_const]; simp [Measure.real]
    rw [hconst]
    exact integral_mono (integrable_const _) (integrable_of_compact_prob (hsupp₂ k hkN i)
      (hc_obj _ _ _ (hu₁_lip (k + 1) (Nat.succ_le_of_lt hkN))))
      fun α ↦ slStepOp_le_slObjective hbdd₁ α
  rw [hmin₂_eq, hmin₁_eq]
  exact add_nonneg (mul_nonneg (hm₁.1 k hkN.le i) (sub_nonneg.mpr hle₁))
    (mul_nonneg (hm₂.1 k hkN.le i) (sub_nonneg.mpr hle₂))

/-- Counterexample showing that without shared boundary conditions `m₁ 0 = m₂ 0` and
`u₁ N = u₂ N`, the monotonicity pairing of $A_{\rho, h}$ can be strictly negative on genuine
standing-assumption carriers (`l₀ = quadCost`, `V = hypPotential`, `N = 1`, `ρ = 1`, `h = 1`). -/
theorem discreteMFGPairing_not_monotone_without_bc :
    let l₀ : ℝ → ℝ := quadCost
    let V : ℝ → ℝ := hypPotential
    let Q : ℝ → ℝ := fun _ ↦ 0
    let m₁ : ℕ → ℤ → ℝ := fun k i ↦ if k = 0 ∧ i = 0 then 1 else 0
    let m₂ : ℕ → ℤ → ℝ := fun _ _ ↦ 0
    let u₁ : ℕ → ℤ → ℝ := fun k _ ↦ if k = 0 then 2 else 0
    let u₂ : ℕ → ℤ → ℝ := fun _ _ ↦ 0
    let ϖ₁ : ℕ → ℝ := fun _ ↦ 0
    let ϖ₂ : ℕ → ℝ := fun _ ↦ 0
    let α₁ : ℕ → ℤ → ℝ := fun k i ↦ slMinSelector l₀ V 1 1 0 (u₁ (k + 1)) i
    let α₂ : ℕ → ℤ → ℝ := fun k i ↦ slMinSelector l₀ V 1 1 0 (u₂ (k + 1)) i
    let μ₁ := diracControlSelection α₁
    let μ₂ := diracControlSelection α₂
    IsUniformlyConvexCost l₀ 1 ∧
      IsCompactGridDensity 0 1 m₁ ∧ IsCompactGridDensity 0 1 m₂ ∧
      IsRelaxedControlSelection l₀ V 1 1 1 u₁ ϖ₁ μ₁ ∧
      IsRelaxedControlSelection l₀ V 1 1 1 u₂ ϖ₂ μ₂ ∧
      discreteMFGPairing l₀ V Q 1 1 1 m₂ u₂ ϖ₂ μ₂
          (fun k i ↦ m₂ k i - m₁ k i) (fun k i ↦ u₂ k i - u₁ k i) (fun k ↦ ϖ₂ k - ϖ₁ k) -
        discreteMFGPairing l₀ V Q 1 1 1 m₁ u₁ ϖ₁ μ₁
          (fun k i ↦ m₂ k i - m₁ k i) (fun k i ↦ u₂ k i - u₁ k i) (fun k ↦ ϖ₂ k - ϖ₁ k) < 0 := by
  intro l₀ V Q m₁ m₂ u₁ u₂ ϖ₁ ϖ₂ α₁ α₂ μ₁ μ₂
  have hl₀ : IsUniformlyConvexCost l₀ 1 := isUniformlyConvexCost_quadCost
  have hm₁ : IsCompactGridDensity 0 1 m₁ := by
    refine ⟨fun k _ i ↦ by dsimp [m₁]; split_ifs <;> norm_num, fun k _ i hi ↦ ?_⟩
    have hi0 : i ≠ 0 := fun h ↦ by simp [h] at hi
    simp [m₁, hi0]
  have hm₂ : IsCompactGridDensity 0 1 m₂ := ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl⟩
  have hu₁_lip : ∀ k ≤ 1, ∀ i j : ℤ, |u₁ k i - u₁ k j| ≤ 0 * |gridX 1 i - gridX 1 j| := by
    intro k _ i j; dsimp [u₁]; simp
  have hu₂_lip : ∀ k ≤ 1, ∀ i j : ℤ, |u₂ k i - u₂ k j| ≤ 0 * |gridX 1 i - gridX 1 j| := by
    intro k _ i j; dsimp [u₂]; simp
  have hα₁_zero : ∀ i : ℤ, α₁ 0 i = 0 := fun i ↦ by
    have hmem0 : (0 : ℝ) ∈ slMinimizerSet l₀ V 1 1 0 (u₁ 1) i := fun β ↦ by
      rw [slObjective_apply, slObjective_apply]
      have hp0 : p1Interp 1 (u₁ 1) (charFoot 1 1 i 0) = 0 := by rw [p1Interp_apply]; simp [u₁]
      have hpβ : p1Interp 1 (u₁ 1) (charFoot 1 1 i β) = 0 := by rw [p1Interp_apply]; simp [u₁]
      rw [hp0, hpβ]; simp only [l₀, quadCost_apply]; linarith [sq_nonneg β]
    have hsing := slMinimizerSet_eq_singleton_slMinSelector (V := V) (ϖk := 0) hl₀ zero_lt_one
      zero_lt_one (hu₁_lip 1 le_rfl) (fun j ↦ by simp [u₁]) i
    have hmem_sing : (0 : ℝ) ∈ {slMinSelector l₀ V 1 1 0 (u₁ 1) i} := hsing ▸ hmem0
    exact (Set.mem_singleton_iff.mp hmem_sing).symm
  have hμ₁ : IsRelaxedControlSelection l₀ V 1 1 1 u₁ ϖ₁ μ₁ :=
    isRelaxedControlSelection_dirac (R_α := 0) le_rfl
      (fun k hk i ↦ by
        have hk0 : k = 0 := by omega
        subst hk0
        exact (isLeast_slMinSelector_of_gridLipschitz (V := V) (ϖk := 0) hl₀ zero_lt_one
          zero_lt_one (hu₁_lip 1 le_rfl) i).1)
      (fun k hk i ↦ by
        have hk0 : k = 0 := by omega
        subst hk0; change |α₁ 0 i| ≤ 0; rw [hα₁_zero i, abs_zero])
      (fun k hk i ↦ isClosed_slMinimizerSet_of_gridLipschitz hl₀ zero_lt_one
        (hu₁_lip (k + 1) (Nat.succ_le_of_lt hk)) i)
  have hμ₂ : IsRelaxedControlSelection l₀ V 1 1 1 u₂ ϖ₂ μ₂ :=
    isRelaxedControlSelection_dirac (R_α := 0) le_rfl
      (fun k hk i ↦ by
        have hk0 : k = 0 := by omega
        subst hk0
        exact (isLeast_slMinSelector_of_gridLipschitz (V := V) (ϖk := 0) hl₀ zero_lt_one
          zero_lt_one (hu₂_lip 1 le_rfl) i).1)
      (fun k hk i ↦ by
        have hk0 : k = 0 := by omega
        subst hk0; change |α₁ 0 i| ≤ 0; rw [hα₁_zero i, abs_zero])
      (fun k hk i ↦ isClosed_slMinimizerSet_of_gridLipschitz hl₀ zero_lt_one
        (hu₂_lip (k + 1) (Nat.succ_le_of_lt hk)) i)
  refine ⟨hl₀, hm₁, hm₂, hμ₁, hμ₂, ?_⟩
  rw [discreteMFGPairing_sub_eq hl₀ zero_lt_one hm₁ hm₂ hu₁_lip hu₂_lip hμ₁ hμ₂]
  have hS : Finset.Icc (-(0 : ℤ)) (0 : ℤ) = {0} := by decide
  rw [show Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} from hS,
    Finset.sum_singleton, Finset.sum_range_one, Finset.sum_singleton]
  simp only [Nat.zero_add]
  have hu12 : u₁ 1 = u₂ 1 := rfl
  have hμ12 : μ₁ 0 0 = μ₂ 0 0 := rfl
  rw [hu12, hμ12]
  simp_rw [sub_self]
  dsimp [m₁, m₂, u₁, u₂, ϖ₁, ϖ₂]; norm_num

end Papers.arxiv_2403_02785
