module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, "One-to-one
   correspondences between discrete multivariate stationary, self-similar and stationary
   increment fields", arXiv:2401.09909 (v1), https://arxiv.org/abs/2401.09909v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09909.ClassG
import Mathlib.Analysis.PSeries

/-!
# Logarithmic and First-Moment Conditions for Class $\mathcal{G}_\Theta$

This module formalizes the positive-part logarithmic norm and its indicator-function
representation, $N$-fold iterated and coordinate-permuted almost-sure convergence of finite-box
weighted unit-cube increment sums, and the $(N + \delta)$-logarithmic moment and first-moment
sufficient conditions for almost-sure absolute convergence and membership in $\mathcal{G}_\Theta$
and $\mathcal{G}_{\Theta, 0}$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_09909.posLogNorm`,
  `Papers.arxiv_2401_09909.posLogNorm_eq_indicator`,
  `Papers.arxiv_2401_09909.indicator_log_norm_eq_posLogNorm`:
  positive-part logarithmic norm $\log^+ \lVert v \rVert = \log(\max(1, \lVert v \rVert))$ and
  its identity with $\ln \lVert v \rVert \mathbf{1}_{\{\lVert v \rVert > 1\}}$.
* `Papers.arxiv_2401_09909.HasIteratedLimitPt`,
  `Papers.arxiv_2401_09909.HasIteratedLimitAE`,
  `Papers.arxiv_2401_09909.HasPermutedIteratedLimitAE`:
  deterministic and almost-sure $N$-fold iterated and coordinate-permuted iterated convergence,
  together with `HasIteratedLimitAE.hasIteratedLimitInProb`.
* `Papers.arxiv_2401_09909.summable_ae_and_tendsto_ae_of_integrable_posLogNorm`,
  `Papers.arxiv_2401_09909.memClassG_of_integrable_posLogNorm`,
  `Papers.arxiv_2401_09909.hasIteratedLimitAE_weightedIncrementLimit_of_integrable_posLogNorm`,
  `Papers.arxiv_2401_09909.memClassG_of_integrable_indicator_log_norm`:
  almost-sure absolute summability, joint and permuted iterated almost-sure convergence, and
  membership in $\mathcal{G}_\Theta$ under the $(N + \delta)$-logarithmic moment condition.
* `Papers.arxiv_2401_09909.memClassGZero_of_integrable_posLogNorm_one_ae`,
  `Papers.arxiv_2401_09909.memClassGZero_of_integrable_posLogNorm_one`,
  `Papers.arxiv_2401_09909.memClassGZero_of_integrable_indicator_log_norm_one_ae`,
  `Papers.arxiv_2401_09909.memClassGZero_of_integrable_indicator_log_norm_one`:
  coordinate-hyperplane-vanishing sufficient conditions for membership in
  $\mathcal{G}_{\Theta, 0}$ replacing $\lVert \Delta_{\mathbf{1}} G \rVert$ by
  $\lVert G_{\mathbf{1}} \rVert$.
* `Papers.arxiv_2401_09909.memClassG_of_integrable_norm_unitCubeIncrement`,
  `Papers.arxiv_2401_09909.memClassG_of_integrable_norm`,
  `Papers.arxiv_2401_09909.memClassG_of_integrable`:
  first-moment sufficient conditions for membership in $\mathcal{G}_\Theta$.

## Source correspondence

* Subsection 2.2 (`\label{sec:results}`, lines 296–313): Lemma `\label{lemma:logarithm}` and
  Equation `\label{logarithmic}` (`posLogNorm`, `posLogNorm_eq_indicator`,
  `HasIteratedLimitAE`, `summable_ae_and_tendsto_ae_of_integrable_posLogNorm`,
  `memClassG_of_integrable_posLogNorm`, `memClassG_of_integrable_indicator_log_norm`,
  `memClassGZero_of_integrable_posLogNorm_one`,
  `memClassGZero_of_integrable_indicator_log_norm_one`) and Corollary `\label{kor:moment}`
  (`memClassG_of_integrable_norm_unitCubeIncrement`, `memClassG_of_integrable_norm`,
  `memClassG_of_integrable`).
* Section 3 (`\label{sec:proofs}`, lines 527–624): Borel–Cantelli and geometric-series proof of
  Lemma `\label{lemma:logarithm}` and proof of Corollary `\label{kor:moment}`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator ENNReal Topology

namespace Papers.arxiv_2401_09909

/-! ### Measure-theoretic helper for integer-indexed sequences -/

private theorem tendstoInMeasure_int_of_tendsto_ae {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    {f : ℤ → Ω → E} {g : Ω → E}
    (hf : ∀ m : ℤ, AEStronglyMeasurable (f m) P)
    (hfg : ∀ᵐ ω ∂P, Tendsto (fun m : ℤ ↦ f m ω) atTop (𝓝 (g ω))) :
    TendstoInMeasure P f atTop g := by
  have hnat_tendsto : Tendsto ((↑) : ℕ → ℤ) atTop atTop :=
    tendsto_atTop.mpr fun M₀ ↦ eventually_atTop.mpr ⟨M₀.toNat, fun k hk ↦ by omega⟩
  have htonat_tendsto : Tendsto Int.toNat atTop atTop :=
    tendsto_atTop.mpr fun K₀ ↦ eventually_atTop.mpr ⟨(K₀ : ℤ), fun m hm ↦ by omega⟩
  have hae_nat : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ f (k : ℤ) ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hfg] with ω hω
    exact hω.comp hnat_tendsto
  have hm_nat : TendstoInMeasure P (fun k : ℕ ↦ f (k : ℤ)) atTop g :=
    tendstoInMeasure_of_tendsto_ae (fun k ↦ hf (k : ℤ)) hae_nat
  refine (hm_nat.comp htonat_tendsto).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with m hm
  change (fun ω ↦ f ((m.toNat : ℕ) : ℤ) ω) =ᵐ[P] f m
  rw [Int.toNat_of_nonneg hm]

/-! ### Positive-part logarithmic norm and indicator identities -/

/-- Positive-part logarithm of the norm,
$\log^+ \lVert v \rVert = \log(\max(1, \lVert v \rVert)) = \max(0, \log \lVert v \rVert)$,
matching $\ln \lVert v \rVert \mathbf{1}_{\{\lVert v \rVert > 1\}}$. -/
noncomputable def posLogNorm {E : Type*} [SeminormedAddCommGroup E] (v : E) : ℝ :=
  Real.log (max 1 ‖v‖)

theorem posLogNorm_def {E : Type*} [SeminormedAddCommGroup E] (v : E) :
    posLogNorm v = Real.log (max 1 ‖v‖) := by rfl

@[simp, grind =]
theorem posLogNorm_apply {E : Type*} [SeminormedAddCommGroup E] (v : E) :
    posLogNorm v = Real.log (max 1 ‖v‖) := by rfl

theorem posLogNorm_nonneg {E : Type*} [SeminormedAddCommGroup E] (v : E) :
    0 ≤ posLogNorm v :=
  Real.log_nonneg (le_max_left 1 ‖v‖)

theorem posLogNorm_eq_max_zero_log {E : Type*} [SeminormedAddCommGroup E] (v : E) :
    posLogNorm v = max 0 (Real.log ‖v‖) := by
  rw [posLogNorm_def]
  rcases le_or_gt ‖v‖ 1 with hv | hv
  · rw [max_eq_left hv, Real.log_one]
    rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
    · rw [← h0, Real.log_zero, max_self]
    · exact (max_eq_left (Real.log_nonpos hpos.le hv)).symm
  · rw [max_eq_right hv.le, max_eq_right (Real.log_nonneg hv.le)]

theorem posLogNorm_eq_ite {E : Type*} [SeminormedAddCommGroup E] (v : E) :
    posLogNorm v = if 1 < ‖v‖ then Real.log ‖v‖ else 0 := by
  rw [posLogNorm_def]
  split_ifs with hv
  · rw [max_eq_right hv.le]
  · rw [max_eq_left (not_lt.mp hv), Real.log_one]

/-- Identity between `posLogNorm` and the indicator expression
$\ln \lVert v \rVert \mathbf{1}_{\{\lVert v \rVert > 1\}}$. -/
theorem posLogNorm_eq_indicator {E : Type*} [SeminormedAddCommGroup E] (v : E) :
    posLogNorm v = Set.indicator {w : E | 1 < ‖w‖} (fun w ↦ Real.log ‖w‖) v := by
  rw [posLogNorm_eq_ite]
  by_cases hv : 1 < ‖v‖ <;> simp [hv]

/-- Simplification of the indicator expression
$\ln \lVert v \rVert \mathbf{1}_{\{\lVert v \rVert > 1\}}$ to `posLogNorm v`. -/
@[simp]
theorem indicator_log_norm_eq_posLogNorm {E : Type*} [SeminormedAddCommGroup E] (v : E) :
    Set.indicator {w : E | 1 < ‖w‖} (fun w ↦ Real.log ‖w‖) v = posLogNorm v :=
  (posLogNorm_eq_indicator v).symm

/-- Sample-space indicator form
$(\ln \lVert X(\omega) \rVert) \mathbf{1}_{\{\lVert X \rVert > 1\}}(\omega) =
\log^+ \lVert X(\omega) \rVert$. -/
theorem indicator_log_norm_comp_eq_posLogNorm {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : Ω → E) (ω : Ω) :
    Set.indicator {ω' : Ω | 1 < ‖X ω'‖} (fun ω' ↦ Real.log ‖X ω'‖) ω = posLogNorm (X ω) := by
  rw [posLogNorm_eq_ite]
  by_cases hX : 1 < ‖X ω‖ <;> simp [hX]

theorem continuous_posLogNorm {E : Type*} [SeminormedAddCommGroup E] :
    Continuous (posLogNorm : E → ℝ) :=
  Real.continuousOn_log.comp_continuous (continuous_const.max continuous_norm) fun v ↦
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖v‖)).ne'

/-! ### Pointwise and almost-sure $N$-fold iterated convergence -/

/-- Deterministic $N$-fold iterated convergence
$\lim_{M_1 \to \infty} \cdots \lim_{M_N \to \infty} F(M) = L$, defined by recursion on $N$ so that
`M 0` is the outermost limit and `M (N - 1)` is the innermost limit. -/
def HasIteratedLimitPt {E : Type*} [TopologicalSpace E] :
    {N : ℕ} → ((Fin N → ℤ) → E) → E → Prop
  | 0, F, L => F ![] = L
  | _ + 1, F, L =>
      ∃ L₁ : ℤ → E,
        (∀ m : ℤ, HasIteratedLimitPt (fun tail ↦ F (Fin.cons m tail)) (L₁ m)) ∧
        Tendsto L₁ atTop (𝓝 L)

@[simp, grind =]
theorem hasIteratedLimitPt_zero_iff {E : Type*} [TopologicalSpace E]
    {F : (Fin 0 → ℤ) → E} {L : E} :
    HasIteratedLimitPt F L ↔ F ![] = L := Iff.rfl

@[simp, grind =]
theorem hasIteratedLimitPt_succ_iff {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : (Fin (N + 1) → ℤ) → E} {L : E} :
    HasIteratedLimitPt F L ↔
      ∃ L₁ : ℤ → E,
        (∀ m : ℤ, HasIteratedLimitPt (fun tail ↦ F (Fin.cons m tail)) (L₁ m)) ∧
        Tendsto L₁ atTop (𝓝 L) := Iff.rfl

/-- In dimension $N = 1$, `HasIteratedLimitPt` reduces to `Tendsto` along `atTop`. -/
theorem hasIteratedLimitPt_one_iff {E : Type*} [TopologicalSpace E]
    {F : (Fin 1 → ℤ) → E} {L : E} :
    HasIteratedLimitPt F L ↔ Tendsto (fun m : ℤ ↦ F (fun _ ↦ m)) atTop (𝓝 L) := by
  rw [hasIteratedLimitPt_succ_iff]
  have hcons (m : ℤ) : (Fin.cons m ![] : Fin 1 → ℤ) = fun _ ↦ m := by
    funext i; fin_cases i; rfl
  constructor
  · rintro ⟨L₁, hL₁, hlim⟩
    have hL₁_eq : (fun m : ℤ ↦ F (fun _ ↦ m)) = L₁ := funext fun m ↦ by
      simpa [hcons m] using hL₁ m
    rwa [hL₁_eq]
  · intro hlim
    exact ⟨fun m ↦ F (fun _ ↦ m), fun m ↦ by simp [hcons m], hlim⟩

theorem HasIteratedLimitPt.const {N : ℕ} {E : Type*} [TopologicalSpace E] (c : E) :
    HasIteratedLimitPt (N := N) (fun _ ↦ c) c := by
  induction N with
  | zero => rfl
  | succ _ ih => exact ⟨fun _ ↦ c, fun _ ↦ ih, tendsto_const_nhds⟩

/-- Uniqueness of deterministic $N$-fold iterated limits in a Hausdorff space. -/
theorem HasIteratedLimitPt.unique {N : ℕ} {E : Type*} [TopologicalSpace E] [T2Space E]
    {F : (Fin N → ℤ) → E} {L L' : E}
    (h : HasIteratedLimitPt F L) (h' : HasIteratedLimitPt F L') : L = L' := by
  induction N generalizing L L' with
  | zero => exact h.symm.trans h'
  | succ _ ih =>
    rcases h with ⟨L₁, hstep, hlim⟩
    rcases h' with ⟨L₁', hstep', hlim'⟩
    have hL₁_eq : L₁ = L₁' := funext fun m ↦ ih (hstep m) (hstep' m)
    rw [hL₁_eq] at hlim
    exact tendsto_nhds_unique hlim hlim'

theorem HasIteratedLimitPt.add {N : ℕ} {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] {F F' : (Fin N → ℤ) → E} {L L' : E}
    (h : HasIteratedLimitPt F L) (h' : HasIteratedLimitPt F' L') :
    HasIteratedLimitPt (fun M ↦ F M + F' M) (L + L') := by
  induction N generalizing L L' with
  | zero => exact congrArg₂ (· + ·) h h'
  | succ _ ih =>
    rcases h with ⟨L₁, hstep, hlim⟩
    rcases h' with ⟨L₁', hstep', hlim'⟩
    exact ⟨fun m ↦ L₁ m + L₁' m,
      fun m ↦ ih (F := fun tail ↦ F (Fin.cons m tail)) (F' := fun tail ↦ F' (Fin.cons m tail))
        (hstep m) (hstep' m),
      hlim.add hlim'⟩

theorem HasIteratedLimitPt.finset_sum {N : ℕ} {α E : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset α)
    {F : α → (Fin N → ℤ) → E} {L : α → E}
    (h : ∀ a ∈ s, HasIteratedLimitPt (F a) (L a)) :
    HasIteratedLimitPt (fun M ↦ ∑ a ∈ s, F a M) (∑ a ∈ s, L a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using HasIteratedLimitPt.const (N := N) (0 : E)
  | @insert a s ha ih =>
    have hsum := (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert ha] using hsum

/-- Almost-sure $N$-fold iterated convergence
$\lim_{M_1 \to \infty} \cdots \lim_{M_N \to \infty} F(M, \omega) = L(\omega)$ with respect to
$P$. -/
def HasIteratedLimitAE {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (P : Measure Ω) (F : (Fin N → ℤ) → Ω → E) (L : Ω → E) : Prop :=
  ∀ᵐ ω ∂P, HasIteratedLimitPt (fun M ↦ F M ω) (L ω)

theorem hasIteratedLimitAE_def {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (P : Measure Ω) (F : (Fin N → ℤ) → Ω → E) (L : Ω → E) :
    HasIteratedLimitAE P F L = ∀ᵐ ω ∂P, HasIteratedLimitPt (fun M ↦ F M ω) (L ω) := by rfl

@[simp, grind =]
theorem hasIteratedLimitAE_iff {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    {P : Measure Ω} {F : (Fin N → ℤ) → Ω → E} {L : Ω → E} :
    HasIteratedLimitAE P F L ↔ ∀ᵐ ω ∂P, HasIteratedLimitPt (fun M ↦ F M ω) (L ω) := Iff.rfl

/-- Almost-sure $N$-fold iterated convergence of $F(M)$ along the coordinate permutation
$\sigma \in S_N$: for $P$-almost every $\omega$, the $r$-th outermost limit sends
$M_{\sigma(r)} \to \infty$. -/
def HasPermutedIteratedLimitAE {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (P : Measure Ω) (σ : Equiv.Perm (Fin N)) (F : (Fin N → ℤ) → Ω → E) (L : Ω → E) : Prop :=
  ∀ᵐ ω ∂P, HasIteratedLimitPt (fun M ↦ F (M ∘ σ.symm) ω) (L ω)

theorem hasPermutedIteratedLimitAE_def {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] (P : Measure Ω) (σ : Equiv.Perm (Fin N))
    (F : (Fin N → ℤ) → Ω → E) (L : Ω → E) :
    HasPermutedIteratedLimitAE P σ F L =
      ∀ᵐ ω ∂P, HasIteratedLimitPt (fun M ↦ F (M ∘ σ.symm) ω) (L ω) := by rfl

@[simp, grind =]
theorem hasPermutedIteratedLimitAE_iff {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] {P : Measure Ω} {σ : Equiv.Perm (Fin N)}
    {F : (Fin N → ℤ) → Ω → E} {L : Ω → E} :
    HasPermutedIteratedLimitAE P σ F L ↔
      ∀ᵐ ω ∂P, HasIteratedLimitPt (fun M ↦ F (M ∘ σ.symm) ω) (L ω) := Iff.rfl

theorem hasPermutedIteratedLimitAE_iff_hasIteratedLimitAE {N : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] [TopologicalSpace E] {P : Measure Ω} {σ : Equiv.Perm (Fin N)}
    {F : (Fin N → ℤ) → Ω → E} {L : Ω → E} :
    HasPermutedIteratedLimitAE P σ F L ↔ HasIteratedLimitAE P (fun M ↦ F (M ∘ σ.symm)) L :=
  Iff.rfl

theorem hasPermutedIteratedLimitAE_refl {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] {P : Measure Ω} {F : (Fin N → ℤ) → Ω → E} {L : Ω → E} :
    HasPermutedIteratedLimitAE P (Equiv.refl (Fin N)) F L ↔ HasIteratedLimitAE P F L := Iff.rfl

theorem HasIteratedLimitAE.congr {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    {P : Measure Ω} {F F' : (Fin N → ℤ) → Ω → E} {L L' : Ω → E}
    (hF : ∀ M, F M =ᵐ[P] F' M) (hL : L =ᵐ[P] L') (h : HasIteratedLimitAE P F L) :
    HasIteratedLimitAE P F' L' := by
  rw [hasIteratedLimitAE_iff] at h ⊢
  filter_upwards [ae_all_iff.mpr hF, hL, h] with ω hFω hLω hω
  have heq : (fun M ↦ F' M ω) = fun M ↦ F M ω := funext fun M ↦ (hFω M).symm
  rwa [heq, ← hLω]

theorem HasIteratedLimitAE.congr_left {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] {P : Measure Ω} {F F' : (Fin N → ℤ) → Ω → E} {L : Ω → E}
    (hF : ∀ M, F M =ᵐ[P] F' M) (h : HasIteratedLimitAE P F L) :
    HasIteratedLimitAE P F' L :=
  h.congr hF EventuallyEq.rfl

theorem HasIteratedLimitAE.congr_right {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] {P : Measure Ω} {F : (Fin N → ℤ) → Ω → E} {L L' : Ω → E}
    (hL : L =ᵐ[P] L') (h : HasIteratedLimitAE P F L) :
    HasIteratedLimitAE P F L' :=
  h.congr (fun _ ↦ EventuallyEq.rfl) hL

/-- Almost-sure $N$-fold iterated convergence on a finite measure space implies $N$-fold iterated
convergence in probability. -/
theorem HasIteratedLimitAE.hasIteratedLimitInProb {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P] {F : (Fin N → ℤ) → Ω → E} {L : Ω → E}
    (hF : ∀ M : Fin N → ℤ, AEMeasurable (F M) P) (h : HasIteratedLimitAE P F L) :
    HasIteratedLimitInProb P F L := by
  induction N generalizing L with
  | zero => exact hasIteratedLimitInProb_zero_iff.mpr h
  | succ d ih =>
    classical
    rw [hasIteratedLimitInProb_succ_iff]
    rw [hasIteratedLimitAE_iff] at h
    let P_ω : Ω → Prop := fun ω ↦
      ∃ l : ℤ → E,
        (∀ m : ℤ, HasIteratedLimitPt (fun tail ↦ F (Fin.cons m tail) ω) (l m)) ∧
        Tendsto l atTop (𝓝 (L ω))
    let L₁ : ℤ → Ω → E := fun m ω ↦
      if hω : P_ω ω then hω.choose m else F (Fin.cons m 0) ω
    have hL₁_eq (ω : Ω) (hω : P_ω ω) (m : ℤ) : L₁ m ω = hω.choose m := by
      dsimp only [L₁]
      split_ifs
      rfl
    have hstep_ae : ∀ m : ℤ,
        HasIteratedLimitAE P (fun tail ↦ F (Fin.cons m tail)) (L₁ m) := fun m ↦ by
      rw [hasIteratedLimitAE_iff]
      filter_upwards [h] with ω (hω : P_ω ω)
      rw [hL₁_eq ω hω m]
      exact hω.choose_spec.1 m
    have hstep : ∀ m : ℤ,
        HasIteratedLimitInProb P (fun tail ↦ F (Fin.cons m tail)) (L₁ m) :=
      fun m ↦ ih (fun tail ↦ hF (Fin.cons m tail)) (hstep_ae m)
    have hL₁_meas : ∀ m : ℤ, AEStronglyMeasurable (L₁ m) P := fun m ↦
      ((hstep m).aemeasurable fun tail ↦ hF (Fin.cons m tail)).aestronglyMeasurable
    refine ⟨L₁, hstep, tendstoInMeasure_int_of_tendsto_ae hL₁_meas ?_⟩
    filter_upwards [h] with ω (hω : P_ω ω)
    have heq : (fun m : ℤ ↦ L₁ m ω) = hω.choose := funext fun m ↦ hL₁_eq ω hω m
    rw [heq]
    exact hω.choose_spec.2

/-- Coordinate-permuted almost-sure $N$-fold iterated convergence on a finite measure space implies
permuted iterated convergence in probability. -/
theorem HasPermutedIteratedLimitAE.hasPermutedIteratedLimitInProb {N : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} [IsFiniteMeasure P]
    {σ : Equiv.Perm (Fin N)} {F : (Fin N → ℤ) → Ω → E} {L : Ω → E}
    (hF : ∀ M : Fin N → ℤ, AEMeasurable (F M) P)
    (h : HasPermutedIteratedLimitAE P σ F L) :
    HasPermutedIteratedLimitInProb P σ F L :=
  hasPermutedIteratedLimitInProb_iff.mpr
    (HasIteratedLimitAE.hasIteratedLimitInProb (fun M ↦ hF (M ∘ σ.symm)) h)

/-! ### Finite-box summation and fiberwise iterated limits -/

private theorem summable_prod_pow_of_lt_one {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : Fin N → ℕ ↦ ∏ l : Fin N, r ^ m l) := by
  induction N with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e : (ℕ × (Fin d → ℕ)) ≃ (Fin (d + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun m ↦ (m 0, Fin.tail m)
        left_inv := fun p ↦ by ext <;> simp [Fin.tail]
        right_inv := fun m ↦ Fin.cons_self_tail m }
    rw [← e.summable_iff]
    have hprod : ((fun m : Fin (d + 1) → ℕ ↦ ∏ l : Fin (d + 1), r ^ m l) ∘ e) =
        fun p ↦ r ^ p.1 * ∏ j : Fin d, r ^ p.2 j := by
      funext p
      change (∏ l : Fin (d + 1), r ^ e p l) = r ^ p.1 * ∏ j : Fin d, r ^ p.2 j
      rw [Fin.prod_univ_succ]
      rfl
    rw [hprod]
    exact Summable.mul_of_nonneg (summable_geometric_of_lt_one hr0 hr1) ih
      (fun k ↦ pow_nonneg hr0 k) (fun tail ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg hr0 (tail j))

private def boxNatSum {N : ℕ} {Ω E : Type*} [AddCommMonoid E]
    (g : (Fin N → ℕ) → Ω → E) (t M : Fin N → ℤ) (ω : Ω) : E :=
  if ∀ l : Fin N, -M l ≤ t l then
    ∑ m ∈ Finset.Iic (fun l : Fin N ↦ (t l + M l).toNat), g m ω
  else 0

private theorem weightedIncrementSum_eq_boxNatSum {N n : ℕ} {Ω : Type*}
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (M t : Fin N → ℤ) (ω : Ω) :
    weightedIncrementSum Θ G M t ω =
      boxNatSum (fun m ω' ↦
        (NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ)).toEuclideanLin
          (unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω')) t M ω := by
  rw [weightedIncrementSum_def]; dsimp only [boxNatSum]
  split_ifs with hle
  · symm
    refine Finset.sum_bij (fun m _ ↦ t - fun l ↦ (m l : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro m hm; rw [Finset.mem_Iic] at hm; rw [Finset.mem_Icc]
      refine ⟨fun l ↦ ?_, fun l ↦ sub_le_self _ (Nat.cast_nonneg _)⟩
      have hml : m l ≤ (t l + M l).toNat := hm l
      have hnn : 0 ≤ t l + M l := by have := hle l; omega
      have hml' : (m l : ℤ) ≤ t l + M l := by
        have := Int.ofNat_le.mpr hml; rwa [Int.toNat_of_nonneg hnn] at this
      change -M l ≤ t l - (m l : ℤ); omega
    · intro m₁ _ m₂ _ heq; funext l
      have hl : t l - (m₁ l : ℤ) = t l - (m₂ l : ℤ) := congrFun heq l; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      refine ⟨fun l ↦ (t l - j l).toNat, Finset.mem_Iic.mpr fun l ↦ ?_, funext fun l ↦ ?_⟩
      · have h1 : -M l ≤ j l := hj.1 l; exact Int.toNat_le_toNat (by omega)
      · have h2 : j l ≤ t l := hj.2 l
        change t l - ((t l - j l).toNat : ℤ) = j l
        rw [Int.toNat_of_nonneg (by omega)]; omega
  · push Not at hle; obtain ⟨l₀, hl₀⟩ := hle
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have h1 : -M l₀ ≤ j l₀ := hj.1 l₀; have h2 : j l₀ ≤ t l₀ := hj.2 l₀; omega

private theorem tendsto_boxNatSum_of_summable {N : ℕ} {Ω E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E]
    {g : (Fin N → ℕ) → Ω → E} {ω : Ω}
    (hg : Summable (fun m : Fin N → ℕ ↦ ‖g m ω‖)) (t : Fin N → ℤ) :
    Tendsto (fun M : Fin N → ℤ ↦ boxNatSum g t M ω) atTop
      (𝓝 (∑' m : Fin N → ℕ, g m ω)) := by
  have hIic : Tendsto (fun M : Fin N → ℤ ↦ Finset.Iic (fun l ↦ (t l + M l).toNat)) atTop atTop :=
    tendsto_atTop.mpr fun s ↦ eventually_atTop.mpr
      ⟨fun l ↦ ((∑ m ∈ s, ∑ r : Fin N, m r : ℕ) : ℤ) - t l, fun M hM m hm ↦
        Finset.mem_Iic.mpr fun l ↦ by
          have hm_le : m l ≤ ∑ m' ∈ s, ∑ r : Fin N, m' r :=
            (Finset.single_le_sum (fun r _ ↦ Nat.zero_le (m r)) (Finset.mem_univ l)).trans
              (Finset.single_le_sum (fun m' _ ↦ Nat.zero_le _) hm)
          have hMl : ((∑ m' ∈ s, ∑ r : Fin N, m' r : ℕ) : ℤ) - t l ≤ M l := hM l
          have hle_int : (m l : ℤ) ≤ t l + M l := by omega
          have htoNat : ((m l : ℤ)).toNat ≤ (t l + M l).toNat := Int.toNat_le_toNat hle_int
          simpa only [Int.toNat_natCast] using htoNat⟩
  refine (hg.of_norm.hasSum.comp hIic).congr' ?_
  filter_upwards [eventually_ge_atTop (-t)] with M hM
  dsimp only [Function.comp_def, boxNatSum]
  have hle : ∀ l : Fin N, -M l ≤ t l := fun l ↦ by have hl : -t l ≤ M l := hM l; omega
  exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot).symm

private theorem hasIteratedLimitPt_boxNatSum_of_summable {N : ℕ} {Ω E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E]
    {g : (Fin N → ℕ) → Ω → E} {ω : Ω}
    (hg : Summable (fun m : Fin N → ℕ ↦ ‖g m ω‖)) (t : Fin N → ℤ) :
    HasIteratedLimitPt (fun M ↦ boxNatSum g t M ω) (∑' m : Fin N → ℕ, g m ω) := by
  induction N with
  | zero =>
    rw [hasIteratedLimitPt_zero_iff]
    dsimp only [boxNatSum]
    have hle : ∀ l : Fin 0, -(![] : Fin 0 → ℤ) l ≤ t l := fun l ↦ l.elim0
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot, tsum_fintype]
    have huniv : Finset.Iic (fun l : Fin 0 ↦ (t l + ![] l).toNat) = Finset.univ := by
      ext m
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      exact fun l ↦ l.elim0
    rw [huniv]
  | succ d ih =>
    rw [hasIteratedLimitPt_succ_iff]
    let S : ℕ → E := fun k ↦ ∑' tail : Fin d → ℕ, g (Fin.cons k tail) ω
    have hS_iter : ∀ k : ℕ,
        HasIteratedLimitPt
          (fun tail ↦ boxNatSum (fun tail' ↦ g (Fin.cons k tail')) (Fin.tail t) tail ω)
          (S k) :=
      fun k ↦ ih (hg.comp_injective (Fin.cons_right_injective (α := fun _ ↦ ℕ) k)) (Fin.tail t)
    let L₁ : ℤ → E := fun m₀ ↦
      if -m₀ ≤ t 0 then ∑ k ∈ Finset.Iic (t 0 + m₀).toNat, S k else 0
    refine ⟨L₁, fun m₀ ↦ ?_, ?_⟩
    · by_cases hm₀ : -m₀ ≤ t 0
      · have hsum := HasIteratedLimitPt.finset_sum (Finset.Iic (t 0 + m₀).toNat)
          fun k _ ↦ hS_iter k
        have hbox_eq : (fun tail : Fin d → ℤ ↦ boxNatSum g t (Fin.cons m₀ tail) ω) =
            fun tail ↦ ∑ k ∈ Finset.Iic (t 0 + m₀).toNat,
              boxNatSum (fun tail' ↦ g (Fin.cons k tail')) (Fin.tail t) tail ω := by
          funext tail
          dsimp only [boxNatSum]
          by_cases htail : ∀ j : Fin d, -tail j ≤ Fin.tail t j
          · have hall : ∀ l : Fin (d + 1), -(Fin.cons (α := fun _ ↦ ℤ) m₀ tail l) ≤ t l :=
              fun l ↦ Fin.cases hm₀ (fun j ↦ htail j) l
            rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hall hnot]
            have hinner (k : ℕ) : (if ∀ j : Fin d, -tail j ≤ Fin.tail t j then
                ∑ m ∈ Finset.Iic (fun j : Fin d ↦ (Fin.tail t j + tail j).toNat),
                  g (Fin.cons k m) ω else 0) =
                ∑ m ∈ Finset.Iic (fun j : Fin d ↦ (Fin.tail t j + tail j).toNat),
                  g (Fin.cons k m) ω :=
              ite_eq_left_iff.mpr fun hnot ↦ absurd htail hnot
            simp_rw [hinner]; rw [← Finset.sum_product']
            symm
            refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro p hp
              rw [Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic] at hp
              exact Finset.mem_Iic.mpr fun l ↦ Fin.cases hp.1 (fun j ↦ hp.2 j) l
            · intro p₁ _ p₂ _ heq
              refine Prod.ext (by simpa using congrFun heq 0) (funext fun j ↦ ?_)
              simpa using congrFun heq j.succ
            · intro m hm; rw [Finset.mem_Iic] at hm
              refine ⟨(m 0, Fin.tail m), ?_, Fin.cons_self_tail m⟩
              rw [Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic]
              exact ⟨hm 0, fun j ↦ hm j.succ⟩
          · have hnall : ¬ ∀ l : Fin (d + 1), -(Fin.cons (α := fun _ ↦ ℤ) m₀ tail l) ≤ t l :=
              fun hall ↦ htail fun j ↦ hall j.succ
            rw [ite_eq_right_iff.mpr fun hall ↦ absurd hall hnall]
            exact (Finset.sum_eq_zero fun k _ ↦
              ite_eq_right_iff.mpr fun ht' ↦ absurd ht' htail).symm
        have hL₁_eq : L₁ m₀ = ∑ k ∈ Finset.Iic (t 0 + m₀).toNat, S k := by simp [L₁, hm₀]
        rwa [hbox_eq, hL₁_eq]
      · have hbox_zero : (fun tail : Fin d → ℤ ↦ boxNatSum g t (Fin.cons m₀ tail) ω) =
            fun _ ↦ 0 := by
          funext tail
          dsimp only [boxNatSum]
          have hnall : ¬ ∀ l : Fin (d + 1), -(Fin.cons (α := fun _ ↦ ℤ) m₀ tail l) ≤ t l :=
            fun hall ↦ hm₀ (hall 0)
          exact ite_eq_right_iff.mpr fun hall ↦ absurd hall hnall
        have hL₁_zero : L₁ m₀ = 0 := by simp [L₁, hm₀]
        rw [hbox_zero, hL₁_zero]
        exact HasIteratedLimitPt.const 0
    · let e : (ℕ × (Fin d → ℕ)) ≃ (Fin (d + 1) → ℕ) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun m ↦ (m 0, Fin.tail m)
          left_inv := fun p ↦ by ext <;> simp [Fin.tail]
          right_inv := fun m ↦ Fin.cons_self_tail m }
      have hprod : HasSum (fun p : ℕ × (Fin d → ℕ) ↦ g (e p) ω)
          (∑' m : Fin (d + 1) → ℕ, g m ω) := e.hasSum_iff.mpr hg.of_norm.hasSum
      have hfib : ∀ k : ℕ, HasSum (fun tail : Fin d → ℕ ↦ g (e (k, tail)) ω) (S k) :=
        fun k ↦ (hg.comp_injective (Fin.cons_right_injective (α := fun _ ↦ ℕ) k)).of_norm.hasSum
      have hnat := (HasSum.prod_fiberwise hprod hfib).tendsto_sum_nat
      have hstep : Tendsto (fun m₀ : ℤ ↦ (t 0 + m₀).toNat + 1) atTop atTop :=
        tendsto_atTop.mpr fun K₀ ↦ eventually_atTop.mpr ⟨(K₀ : ℤ) - t 0, fun m₀ hm₀ ↦ by omega⟩
      refine (hnat.comp hstep).congr' ?_
      filter_upwards [eventually_ge_atTop (-t 0)] with m₀ hm₀
      have hle : -m₀ ≤ t 0 := by omega
      dsimp only [Function.comp_def, L₁]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot, Nat.range_succ_eq_Iic]

private theorem hasIteratedLimitPt_boxNatSum_comp_perm_of_summable {N : ℕ} {Ω E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E]
    {g : (Fin N → ℕ) → Ω → E} {ω : Ω}
    (hg : Summable (fun m : Fin N → ℕ ↦ ‖g m ω‖))
    (σ : Equiv.Perm (Fin N)) (t : Fin N → ℤ) :
    HasIteratedLimitPt (fun M ↦ boxNatSum g t (M ∘ σ.symm) ω) (∑' m : Fin N → ℕ, g m ω) := by
  let e : (Fin N → ℕ) ≃ (Fin N → ℕ) :=
    { toFun := (· ∘ σ.symm)
      invFun := (· ∘ σ)
      left_inv := fun m ↦ by funext r; simp
      right_inv := fun m ↦ by funext l; simp }
  have hg_perm : Summable (fun m : Fin N → ℕ ↦ ‖g (e m) ω‖) :=
    e.summable_iff.mpr hg
  have hiter := hasIteratedLimitPt_boxNatSum_of_summable hg_perm (t ∘ σ)
  have htsum : (∑' m : Fin N → ℕ, g (e m) ω) = ∑' m : Fin N → ℕ, g m ω :=
    e.tsum_eq fun m ↦ g m ω
  have hbox : (fun M : Fin N → ℤ ↦ boxNatSum (fun m ↦ g (e m)) (t ∘ σ) M ω) =
      fun M ↦ boxNatSum g t (M ∘ σ.symm) ω := by
    funext M
    dsimp only [boxNatSum]
    have hcond : (∀ r : Fin N, -M r ≤ (t ∘ σ) r) ↔ ∀ l : Fin N, -(M ∘ σ.symm) l ≤ t l :=
      ⟨fun h l ↦ by simpa using h (σ.symm l), fun h r ↦ by simpa using h (σ r)⟩
    split_ifs
    · refine Finset.sum_bij (fun m _ ↦ e m) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro m hm; rw [Finset.mem_Iic] at hm ⊢
        exact fun l ↦ by simpa [e] using hm (σ.symm l)
      · intro m₁ _ m₂ _ heq; exact e.injective heq
      · intro m' hm'; refine ⟨e.symm m', ?_, e.apply_symm_apply m'⟩
        rw [Finset.mem_Iic] at hm' ⊢
        exact fun r ↦ by simpa [e] using hm' (σ r)
    · exfalso; rename_i h1 h2; exact h2 (hcond.mp h1)
    · exfalso; rename_i h1 h2; exact h1 (hcond.mpr h2)
    · rfl
  rwa [htsum, hbox] at hiter

/-! ### Logarithmic moment condition and Borel–Cantelli bound -/

private theorem card_nat_slice_le {d : ℕ} (k : ℕ) :
    ((Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.Iic k).filter
      fun m ↦ ∑ l : Fin (d + 1), m l = k).card ≤ (k + 1) ^ d := by
  let T := Fintype.piFinset fun _ : Fin d ↦ Finset.Iic k
  have hcardT : T.card = (k + 1) ^ d := by simp [T, Fintype.card_piFinset, Nat.card_Iic]
  rw [← hcardT]
  refine Finset.card_le_card_of_injOn Fin.tail (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ htail ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hm
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun j ↦ hm.1 j.succ
  · rw [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
    have hs₁ : m₁ 0 + ∑ j : Fin d, Fin.tail m₁ j = k := by rw [← hm₁.2, Fin.sum_univ_succ]; rfl
    have hs₂ : m₂ 0 + ∑ j : Fin d, Fin.tail m₂ j = k := by rw [← hm₂.2, Fin.sum_univ_succ]; rfl
    have hm0 : m₁ 0 = m₂ 0 := by rw [htail] at hs₁; omega
    rw [← Fin.cons_self_tail m₁, ← Fin.cons_self_tail m₂, hm0, htail]

private theorem norm_exp_neg_nat_apply_le {N n : ℕ}
    {Θ' : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ' : IsCommPosDefTuple Θ')
    {t : Fin N → ℤ} {C₀ lam : ℝ} (hC₀ : ‖NormedSpace.exp (intTupleMatrixOp t Θ')‖ ≤ C₀)
    (hlam_eq : lam = tupleMinEigenvalue hΘ'.isPosDefTuple)
    (m : Fin N → ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖(NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ')).toEuclideanLin v‖ ≤
      C₀ * Real.exp (-(lam * ∑ l : Fin N, (m l : ℝ))) * ‖v‖ := by
  have h1 := (toEuclideanCLM (𝕜 := ℝ)
    (NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ'))).le_opNorm v
  rw [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] at h1
  have h2 := norm_exp_neg_nat_intTupleMatrixOp_le hΘ' t m
  rw [← hlam_eq] at h2
  refine h1.trans (mul_le_mul_of_nonneg_right (h2.trans ?_) (norm_nonneg v))
  exact mul_le_mul_of_nonneg_right hC₀ (Real.exp_pos _).le

private theorem ae_bdd_weighted_unitCubeIncrement_of_integrable_posLogNorm {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {Θ' : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ' : IsCommPosDefTuple Θ')
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : HasStationaryIncrements G P)
    {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω ↦ posLogNorm (unitCubeIncrement G 1 ω) ^ ((N : ℝ) + δ)) P)
    (t : Fin N → ℤ) :
    ∀ᵐ ω ∂P, ∃ B : ℝ, 0 ≤ B ∧ ∀ m : Fin N → ℕ,
      ‖(NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ')).toEuclideanLin
        (unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω)‖ ≤ B := by
  cases N with
  | zero =>
    let m₀ : Fin 0 → ℕ := ![]
    refine Eventually.of_forall fun ω ↦
      ⟨‖(NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m₀ l : ℤ)) Θ')).toEuclideanLin
        (unitCubeIncrement G (t - fun l ↦ (m₀ l : ℤ)) ω)‖, norm_nonneg _, fun m ↦ ?_⟩
    rw [Subsingleton.elim m m₀]
  | succ d =>
    let p : ℝ := ((d + 1 : ℕ) : ℝ) + δ
    have hp_pos : 0 < p := by positivity
    obtain ⟨lam, hlam, hlam_eq⟩ :
        ∃ lam : ℝ, 0 < lam ∧ lam = tupleMinEigenvalue hΘ'.isPosDefTuple :=
      ⟨tupleMinEigenvalue hΘ'.isPosDefTuple, tupleMinEigenvalue_pos hΘ'.isPosDefTuple, rfl⟩
    obtain ⟨C₀, hC₀, hC₀_ge⟩ :
        ∃ C₀ : ℝ, 0 < C₀ ∧ ‖NormedSpace.exp (intTupleMatrixOp t Θ')‖ ≤ C₀ :=
      ⟨‖NormedSpace.exp (intTupleMatrixOp t Θ')‖ + 1, by positivity,
        le_add_of_nonneg_right zero_le_one⟩
    let slice : ℕ → Finset (Fin (d + 1) → ℕ) := fun k ↦
      (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.Iic k).filter
        fun m ↦ ∑ l : Fin (d + 1), m l = k
    let a : ℕ → ℝ := fun k ↦ lam * (k : ℝ) - Real.log C₀
    let bad : ℕ → Set Ω := fun k ↦
      ⋃ m ∈ slice k, {ω | Real.exp (a k) ≤
        ‖unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω‖}
    obtain ⟨K₀, ha_ge⟩ :
        ∃ K₀ : ℕ, ∀ k : ℕ, lam / 2 * ((k + K₀ + 1 : ℕ) : ℝ) ≤ a (k + K₀) := by
      refine ⟨⌈(lam / 2 + Real.log C₀) / (lam / 2)⌉₊ + 1, fun k ↦ ?_⟩
      have hceil : (lam / 2 + Real.log C₀) / (lam / 2) ≤
          ((k + (⌈(lam / 2 + Real.log C₀) / (lam / 2)⌉₊ + 1) : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈_⌉₊ ≤ k + (⌈_⌉₊ + 1)))
      have hmul := (div_le_iff₀ (half_pos hlam)).mp hceil
      dsimp only [a]; push_cast at hmul ⊢; linarith
    obtain ⟨I, hI_lt_top, hI_eq⟩ :
        ∃ I : ℝ≥0∞, I < ⊤ ∧
          I = ∫⁻ ω, ENNReal.ofReal (posLogNorm (unitCubeIncrement G 1 ω) ^ p) ∂P :=
      ⟨_, (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (posLogNorm_nonneg _) p)).mp hint.2, rfl⟩
    have hmeas_single (k : ℕ) (m : Fin (d + 1) → ℕ) :
        P {ω | Real.exp (a (k + K₀)) ≤
          ‖unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω‖} ≤
          I * ENNReal.ofReal (((lam / 2 * ((k + K₀ + 1 : ℕ) : ℝ)) ^ p)⁻¹) := by
      let u : Fin (d + 1) → ℤ := t - fun l ↦ (m l : ℤ)
      let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (posLogNorm (unitCubeIncrement G u ω) ^ p)
      have hφ_meas : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (posLogNorm v ^ p)) :=
        ENNReal.measurable_ofReal.comp
          (continuous_posLogNorm.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable
      have hf_meas : AEMeasurable f P :=
        hφ_meas.comp_aemeasurable (hG.aemeasurable_unitCubeIncrement u)
      have hlint : ∫⁻ ω, f ω ∂P = I := by
        rw [hI_eq]
        exact ((hG.identDistrib_unitCubeIncrement u 1).comp hφ_meas).lintegral_eq
      let b : ℝ := (lam / 2 * ((k + K₀ + 1 : ℕ) : ℝ)) ^ p
      have hb_base_pos : 0 < lam / 2 * ((k + K₀ + 1 : ℕ) : ℝ) := by positivity
      have hb_pos : 0 < b := Real.rpow_pos_of_pos hb_base_pos p
      have hsub : {ω | Real.exp (a (k + K₀)) ≤ ‖unitCubeIncrement G u ω‖} ⊆
          {ω | ENNReal.ofReal b ≤ f ω} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, f, b] at hω ⊢
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hb_base_pos.le ?_ hp_pos.le)
        have ha_pos : 0 < a (k + K₀) := lt_of_lt_of_le hb_base_pos (ha_ge k)
        have h1_lt : 1 < ‖unitCubeIncrement G u ω‖ :=
          lt_of_lt_of_le (Real.one_lt_exp_iff.mpr ha_pos) hω
        rw [posLogNorm_def, max_eq_right h1_lt.le]
        exact (ha_ge k).trans
          (by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hω)
      have hmarkov : ENNReal.ofReal b * P {ω | ENNReal.ofReal b ≤ f ω} ≤ I := by
        rw [← hlint]; exact mul_meas_ge_le_lintegral₀ hf_meas (ENNReal.ofReal b)
      have hb_ne0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.mpr hb_pos).ne'
      calc P {ω | Real.exp (a (k + K₀)) ≤ ‖unitCubeIncrement G u ω‖}
          ≤ P {ω | ENNReal.ofReal b ≤ f ω} := measure_mono hsub
        _ ≤ I / ENNReal.ofReal b := by
            rw [ENNReal.le_div_iff_mul_le (Or.inl hb_ne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
            exact hmarkov
        _ = I * ENNReal.ofReal b⁻¹ := by rw [div_eq_mul_inv, ENNReal.ofReal_inv_of_pos hb_pos]
    have hsum_bad : (∑' k : ℕ, P (bad (k + K₀))) ≠ ⊤ := by
      let term : ℕ → ℝ := fun k ↦ ((lam / 2) ^ p)⁻¹ * (((k + K₀ + 1 : ℕ) : ℝ) ^ (1 + δ))⁻¹
      have hterm_nonneg : ∀ k : ℕ, 0 ≤ term k := fun k ↦ by positivity
      have hterm_sum : Summable term := by
        have hpseries : Summable (fun n : ℕ ↦ (((n : ℝ) ^ (1 + δ))⁻¹)) :=
          Real.summable_nat_rpow_inv.mpr (by linarith)
        exact (((summable_nat_add_iff (K₀ + 1)).mpr hpseries).mul_left
          ((lam / 2) ^ p)⁻¹).congr fun k ↦ by dsimp only [term]; push_cast; ring_nf
      have hle_term : ∀ k : ℕ, P (bad (k + K₀)) ≤ I * ENNReal.ofReal (term k) := fun k ↦ by
        refine (measure_biUnion_finset_le (slice (k + K₀)) _).trans ?_
        have hsum_le : (∑ m ∈ slice (k + K₀),
            P {ω | Real.exp (a (k + K₀)) ≤
              ‖unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω‖}) ≤
            ((slice (k + K₀)).card : ℝ≥0∞) *
              (I * ENNReal.ofReal (((lam / 2 * ((k + K₀ + 1 : ℕ) : ℝ)) ^ p)⁻¹)) := by
          simpa only [Finset.sum_const, nsmul_eq_mul] using
            Finset.sum_le_sum fun m _ ↦ hmeas_single k m
        refine hsum_le.trans ?_
        have hcard : ((slice (k + K₀)).card : ℝ≥0∞) ≤
            ENNReal.ofReal (((k + K₀ + 1 : ℕ) : ℝ) ^ d) := by
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (by exact_mod_cast card_nat_slice_le (d := d) (k + K₀))
        calc ((slice (k + K₀)).card : ℝ≥0∞) *
              (I * ENNReal.ofReal (((lam / 2 * ((k + K₀ + 1 : ℕ) : ℝ)) ^ p)⁻¹))
            ≤ ENNReal.ofReal (((k + K₀ + 1 : ℕ) : ℝ) ^ d) *
              (I * ENNReal.ofReal (((lam / 2 * ((k + K₀ + 1 : ℕ) : ℝ)) ^ p)⁻¹)) := by gcongr
          _ = I * (ENNReal.ofReal (((k + K₀ + 1 : ℕ) : ℝ) ^ d) *
              ENNReal.ofReal (((lam / 2 * ((k + K₀ + 1 : ℕ) : ℝ)) ^ p)⁻¹)) := by ac_rfl
          _ = I * ENNReal.ofReal (term k) := by
              congr 1; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
              let x : ℝ := ((k + K₀ + 1 : ℕ) : ℝ)
              have hx : 0 < x := by positivity
              rw [Real.mul_rpow (half_pos hlam).le hx.le, mul_inv]
              have hexp : x ^ d * (x ^ p)⁻¹ = (x ^ (1 + δ))⁻¹ := by
                rw [← Real.rpow_natCast x d, ← Real.rpow_neg hx.le, ← Real.rpow_add hx,
                  ← Real.rpow_neg hx.le]
                congr 1; dsimp only [p]; push_cast; ring
              change x ^ d * (((lam / 2) ^ p)⁻¹ * (x ^ p)⁻¹) = ((lam / 2) ^ p)⁻¹ * (x ^ (1 + δ))⁻¹
              rw [← mul_assoc, mul_comm (x ^ d), mul_assoc, hexp]
      have htsum_le : (∑' k : ℕ, P (bad (k + K₀))) ≤
          I * ENNReal.ofReal (∑' k : ℕ, term k) := calc
        (∑' k : ℕ, P (bad (k + K₀)))
          ≤ ∑' k : ℕ, I * ENNReal.ofReal (term k) := tsum_le_tsum hle_term
        _ = I * ∑' k : ℕ, ENNReal.ofReal (term k) := ENNReal.tsum_mul_left
        _ = I * ENNReal.ofReal (∑' k : ℕ, term k) := by
            rw [ENNReal.ofReal_tsum_of_nonneg hterm_nonneg hterm_sum]
      exact (lt_of_le_of_lt htsum_le (ENNReal.mul_lt_top hI_lt_top ENNReal.ofReal_lt_top)).ne
    filter_upwards [ae_finite_setOfPred_mem hsum_bad] with ω hfin
    obtain ⟨K₁, hK₁⟩ := hfin.bddAbove
    let K_ω : ℕ := K₀ + K₁
    obtain ⟨f_ω, hf_nonneg, hf_bound, hf_eq⟩ :
        ∃ f_ω : (Fin (d + 1) → ℕ) → ℝ,
          (∀ m, 0 ≤ f_ω m) ∧
          (∀ m, f_ω m ≤ C₀ * Real.exp (-(lam * ∑ l : Fin (d + 1), (m l : ℝ))) *
            ‖unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω‖) ∧
          ∀ m, ‖(NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ')).toEuclideanLin
            (unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω)‖ = f_ω m :=
      ⟨_, fun _ ↦ norm_nonneg _,
        fun m ↦ norm_exp_neg_nat_apply_le hΘ' hC₀_ge hlam_eq m _, fun _ ↦ rfl⟩
    let S_box : Finset (Fin (d + 1) → ℕ) := Finset.Iic (fun _ : Fin (d + 1) ↦ K_ω)
    let S_sum : ℝ := ∑ m ∈ S_box, f_ω m
    have hS_nonneg : 0 ≤ S_sum := Finset.sum_nonneg fun m _ ↦ hf_nonneg m
    refine ⟨1 + S_sum, by linarith, fun m ↦ ?_⟩
    rw [hf_eq m]
    by_cases hm_box : m ∈ S_box
    · have hle : f_ω m ≤ S_sum := Finset.single_le_sum (f := f_ω) (fun x _ ↦ hf_nonneg x) hm_box
      linarith
    · have hsum_gt : K_ω < ∑ l : Fin (d + 1), m l := by
        rw [Finset.mem_Iic] at hm_box
        change ¬ ∀ l : Fin (d + 1), m l ≤ K_ω at hm_box
        push Not at hm_box
        obtain ⟨l₀, hl₀⟩ := hm_box
        exact lt_of_lt_of_le hl₀ (Finset.single_le_sum (fun l _ ↦ Nat.zero_le (m l))
          (Finset.mem_univ l₀))
      let k : ℕ := (∑ l : Fin (d + 1), m l) - K₀
      have hk_eq : k + K₀ = ∑ l : Fin (d + 1), m l := by omega
      have hk_not_mem : ω ∉ bad (k + K₀) := fun hmem ↦ by
        have hk_le : k ≤ K₁ := hK₁ hmem
        omega
      have hm_slice : m ∈ slice (k + K₀) := by
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun l ↦ Finset.mem_Iic.mpr ?_, hk_eq.symm⟩
        rw [hk_eq]
        exact Finset.single_le_sum (fun r _ ↦ Nat.zero_le (m r)) (Finset.mem_univ l)
      have hnorm_lt : ‖unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω‖ <
          Real.exp (a (k + K₀)) := by
        by_contra! hge; exact hk_not_mem (Set.mem_biUnion hm_slice hge)
      have hop : f_ω m ≤ C₀ * Real.exp (-(lam * ((k + K₀ : ℕ) : ℝ))) *
          ‖unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω‖ := by
        have hsum_cast : (∑ l : Fin (d + 1), (m l : ℝ)) = ((k + K₀ : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, hk_eq]
        simpa only [hsum_cast] using hf_bound m
      have hprod_eq_one :
          C₀ * Real.exp (-(lam * ((k + K₀ : ℕ) : ℝ))) * Real.exp (a (k + K₀)) = 1 := by
        dsimp only [a]; rw [mul_assoc, ← Real.exp_add]
        have hexp : -(lam * ((k + K₀ : ℕ) : ℝ)) + (lam * ((k + K₀ : ℕ) : ℝ) - Real.log C₀) =
            -Real.log C₀ := by ring
        rw [hexp, Real.exp_neg, Real.exp_log hC₀, mul_inv_cancel₀ hC₀.ne']
      have hf_lt_one : f_ω m < 1 := calc
        f_ω m ≤ C₀ * Real.exp (-(lam * ((k + K₀ : ℕ) : ℝ))) *
              ‖unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω‖ := hop
        _ < C₀ * Real.exp (-(lam * ((k + K₀ : ℕ) : ℝ))) * Real.exp (a (k + K₀)) :=
              mul_lt_mul_of_pos_left hnorm_lt (by positivity)
        _ = 1 := hprod_eq_one
      linarith

/-- Almost-sure absolute summability, joint almost-sure convergence, and standard and permuted
$N$-fold iterated almost-sure convergence under the $(N + \delta)$-logarithmic moment condition
$\mathbb{E}\left((\log^+ \lVert \Delta_{\mathbf{1}} G \rVert)^{N + \delta}\right) < \infty$. -/
theorem summable_ae_and_tendsto_ae_of_integrable_posLogNorm {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : HasStationaryIncrements G P)
    {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω ↦ posLogNorm (unitCubeIncrement G 1 ω) ^ ((N : ℝ) + δ)) P)
    (t : Fin N → ℤ) :
    (∀ᵐ ω ∂P, Summable (fun m : Fin N → ℕ ↦
      ‖(NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ)).toEuclideanLin
        (unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω)‖)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun M : Fin N → ℤ ↦ weightedIncrementSum Θ G M t ω) atTop
      (𝓝 (∑' m : Fin N → ℕ,
        (NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ)).toEuclideanLin
          (unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω)))) ∧
    HasIteratedLimitAE P (fun M ↦ weightedIncrementSum Θ G M t)
      (fun ω ↦ ∑' m : Fin N → ℕ,
        (NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ)).toEuclideanLin
          (unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω)) ∧
    (∀ σ : Equiv.Perm (Fin N),
      HasPermutedIteratedLimitAE P σ (fun M ↦ weightedIncrementSum Θ G M t)
        (fun ω ↦ ∑' m : Fin N → ℕ,
          (NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ)).toEuclideanLin
            (unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω))) := by
  let Θ_half : Fin N → Matrix (Fin n) (Fin n) ℝ := fun l ↦ (1 / 2 : ℝ) • Θ l
  have hΘ_half : IsCommPosDefTuple Θ_half :=
    ⟨fun l ↦ (hΘ.isPosDefTuple.posDef l).smul (by positivity),
     fun i j _ ↦ ((hΘ.commute i j).smul_left (1 / 2 : ℝ)).smul_right (1 / 2 : ℝ)⟩
  have hbdd := ae_bdd_weighted_unitCubeIncrement_of_integrable_posLogNorm hΘ_half hG hδ hint t
  have hsum_ae : ∀ᵐ ω ∂P, Summable (fun m : Fin N → ℕ ↦
      ‖(NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ)).toEuclideanLin
        (unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω)‖) := by
    obtain ⟨lam_half, hlam_half, hlam_half_eq⟩ :
        ∃ lam_half : ℝ, 0 < lam_half ∧ lam_half = tupleMinEigenvalue hΘ_half.isPosDefTuple :=
      ⟨tupleMinEigenvalue hΘ_half.isPosDefTuple, tupleMinEigenvalue_pos hΘ_half.isPosDefTuple, rfl⟩
    let r : ℝ := Real.exp (-lam_half)
    have hgeom : Summable (fun m : Fin N → ℕ ↦ ∏ l : Fin N, r ^ m l) :=
      summable_prod_pow_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_half))
    obtain ⟨K_t, hK_t_eq⟩ :
        ∃ K_t : ℝ, K_t = ‖NormedSpace.exp (intTupleMatrixOp t Θ_half)‖ := ⟨_, rfl⟩
    filter_upwards [hbdd] with ω ⟨B, hB0, hB⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (hgeom.mul_left (K_t * B))
    let u : Fin N → ℤ := t - fun l ↦ (m l : ℤ)
    have hsplit : intTupleMatrixOp u Θ = intTupleMatrixOp u Θ_half + intTupleMatrixOp u Θ_half := by
      rw [intTupleMatrixOp_def, intTupleMatrixOp_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [Θ_half]; rw [← smul_add, ← add_smul]; norm_num
    rw [hsplit, exp_add_of_commute _ _ (Commute.refl _), toEuclideanLin, toLpLin_mul_same,
      LinearMap.comp_apply]
    have h1 := (toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (intTupleMatrixOp u Θ_half))).le_opNorm
      ((NormedSpace.exp (intTupleMatrixOp u Θ_half)).toEuclideanLin (unitCubeIncrement G u ω))
    rw [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] at h1
    have h2 := norm_exp_neg_nat_intTupleMatrixOp_le hΘ_half t m
    rw [← hlam_half_eq, ← hK_t_eq] at h2
    have hprod_eq : Real.exp (-(lam_half * ∑ l : Fin N, (m l : ℝ))) = ∏ l : Fin N, r ^ m l := by
      have hexp_arg : -(lam_half * ∑ l : Fin N, (m l : ℝ)) =
          ∑ l : Fin N, (m l : ℝ) * (-lam_half) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hexp_arg, Real.exp_sum]
      exact Finset.prod_congr rfl fun l _ ↦ Real.exp_nat_mul (-lam_half) (m l)
    rw [hprod_eq] at h2
    calc ‖(NormedSpace.exp (intTupleMatrixOp u Θ_half)).toEuclideanLin
          ((NormedSpace.exp (intTupleMatrixOp u Θ_half)).toEuclideanLin
            (unitCubeIncrement G u ω))‖
        ≤ ‖NormedSpace.exp (intTupleMatrixOp u Θ_half)‖ * B :=
            h1.trans (mul_le_mul_of_nonneg_left (hB m) (norm_nonneg _))
      _ ≤ (K_t * ∏ l : Fin N, r ^ m l) * B :=
            mul_le_mul_of_nonneg_right h2 hB0
      _ = (K_t * B) * ∏ l : Fin N, r ^ m l := by ring
  let g : (Fin N → ℕ) → Ω → EuclideanSpace ℝ (Fin n) := fun m ω' ↦
    (NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ)).toEuclideanLin
      (unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω')
  refine ⟨hsum_ae, ?_, ?_, fun σ ↦ ?_⟩
  · filter_upwards [hsum_ae] with ω hω
    have heq : (fun M : Fin N → ℤ ↦ weightedIncrementSum Θ G M t ω) =
        fun M ↦ boxNatSum g t M ω :=
      funext fun M ↦ weightedIncrementSum_eq_boxNatSum Θ G M t ω
    rw [heq]
    exact tendsto_boxNatSum_of_summable (g := g) (ω := ω) hω t
  · rw [hasIteratedLimitAE_iff]
    filter_upwards [hsum_ae] with ω hω
    have heq : (fun M : Fin N → ℤ ↦ weightedIncrementSum Θ G M t ω) =
        fun M ↦ boxNatSum g t M ω :=
      funext fun M ↦ weightedIncrementSum_eq_boxNatSum Θ G M t ω
    rw [heq]
    exact hasIteratedLimitPt_boxNatSum_of_summable (g := g) (ω := ω) hω t
  · rw [hasPermutedIteratedLimitAE_iff]
    filter_upwards [hsum_ae] with ω hω
    have heq : (fun M : Fin N → ℤ ↦ weightedIncrementSum Θ G (M ∘ σ.symm) t ω) =
        fun M ↦ boxNatSum g t (M ∘ σ.symm) ω :=
      funext fun M ↦ weightedIncrementSum_eq_boxNatSum Θ G (M ∘ σ.symm) t ω
    rw [heq]
    exact hasIteratedLimitPt_boxNatSum_comp_perm_of_summable (g := g) (ω := ω) hω σ t

/-- Membership in $\mathcal{G}_\Theta$ and almost-sure series representation of
`weightedIncrementLimit` under the $(N + \delta)$-logarithmic moment condition. -/
theorem memClassG_of_integrable_posLogNorm {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : HasStationaryIncrements G P)
    {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω ↦ posLogNorm (unitCubeIncrement G 1 ω) ^ ((N : ℝ) + δ)) P) :
    MemClassG P Θ G ∧ ∀ t : Fin N → ℤ, weightedIncrementLimit P Θ G t =ᵐ[P]
      fun ω ↦ ∑' m : Fin N → ℕ,
        (NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ)).toEuclideanLin
          (unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω) := by
  have hiter : ∀ t : Fin N → ℤ, HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G M t)
      (fun ω ↦ ∑' m : Fin N → ℕ,
        (NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ)).toEuclideanLin
          (unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω)) := fun t ↦ by
    have hae := (summable_ae_and_tendsto_ae_of_integrable_posLogNorm hΘ hG hδ hint t).2.2.1
    exact hae.hasIteratedLimitInProb fun M ↦
      aemeasurable_weightedIncrementSum Θ hG.aemeasurable_unitCubeIncrement M t
  have hmem : MemClassG P Θ G := memClassG_iff.mpr ⟨hΘ, hG, fun t ↦ ⟨_, hiter t⟩⟩
  exact ⟨hmem, fun t ↦ hmem.weightedIncrementLimit_ae_eq_of_hasIteratedLimitInProb (hiter t)⟩

/-- Almost-sure $N$-fold iterated convergence of `weightedIncrementSum` to `weightedIncrementLimit`
under the $(N + \delta)$-logarithmic moment condition. -/
theorem hasIteratedLimitAE_weightedIncrementLimit_of_integrable_posLogNorm {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : HasStationaryIncrements G P)
    {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω ↦ posLogNorm (unitCubeIncrement G 1 ω) ^ ((N : ℝ) + δ)) P)
    (t : Fin N → ℤ) :
    HasIteratedLimitAE P (fun M ↦ weightedIncrementSum Θ G M t)
      (weightedIncrementLimit P Θ G t) :=
  (summable_ae_and_tendsto_ae_of_integrable_posLogNorm hΘ hG hδ hint t).2.2.1.congr_right
    ((memClassG_of_integrable_posLogNorm hΘ hG hδ hint).2 t).symm

/-- Permuted $N$-fold iterated almost-sure convergence of `weightedIncrementSum` to
`weightedIncrementLimit` under the $(N + \delta)$-logarithmic moment condition. -/
theorem hasPermutedIteratedLimitAE_weightedIncrementLimit_of_integrable_posLogNorm
    {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : HasStationaryIncrements G P)
    {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω ↦ posLogNorm (unitCubeIncrement G 1 ω) ^ ((N : ℝ) + δ)) P)
    (σ : Equiv.Perm (Fin N)) (t : Fin N → ℤ) :
    HasPermutedIteratedLimitAE P σ (fun M ↦ weightedIncrementSum Θ G M t)
      (weightedIncrementLimit P Θ G t) :=
  HasIteratedLimitAE.congr_right
    ((memClassG_of_integrable_posLogNorm hΘ hG hδ hint).2 t).symm
    ((summable_ae_and_tendsto_ae_of_integrable_posLogNorm hΘ hG hδ hint t).2.2.2 σ)

/-- Indicator-form $(N + \delta)$-logarithmic moment sufficient condition
$\mathbb{E}\left(\ln \lVert \Delta_{\mathbf{1}} G \rVert
\mathbf{1}_{\{\lVert \Delta_{\mathbf{1}} G \rVert > 1\}}\right)^{N + \delta} < \infty$ for
membership in $\mathcal{G}_\Theta$, almost-sure iterated convergence, and series representation. -/
theorem memClassG_of_integrable_indicator_log_norm {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : HasStationaryIncrements G P)
    {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω ↦
      (Set.indicator {ω' | 1 < ‖unitCubeIncrement G 1 ω'‖}
        (fun ω' ↦ Real.log ‖unitCubeIncrement G 1 ω'‖) ω) ^ ((N : ℝ) + δ)) P) :
    MemClassG P Θ G ∧
      (∀ t : Fin N → ℤ, HasIteratedLimitAE P (fun M ↦ weightedIncrementSum Θ G M t)
        (weightedIncrementLimit P Θ G t)) ∧
      (∀ t : Fin N → ℤ, weightedIncrementLimit P Θ G t =ᵐ[P]
        fun ω ↦ ∑' m : Fin N → ℕ,
          (NormedSpace.exp (intTupleMatrixOp (t - fun l ↦ (m l : ℤ)) Θ)).toEuclideanLin
            (unitCubeIncrement G (t - fun l ↦ (m l : ℤ)) ω)) := by
  have hint' : Integrable (fun ω ↦ posLogNorm (unitCubeIncrement G 1 ω) ^ ((N : ℝ) + δ)) P := by
    simpa only [indicator_log_norm_comp_eq_posLogNorm] using hint
  have hmem := memClassG_of_integrable_posLogNorm hΘ hG hδ hint'
  exact ⟨hmem.1,
    hasIteratedLimitAE_weightedIncrementLimit_of_integrable_posLogNorm hΘ hG hδ hint',
    hmem.2⟩

/-- Coordinate-hyperplane-vanishing version ($P$-a.e.) of the logarithmic moment condition:
when $G$ vanishes $P$-a.e. on the coordinate hyperplanes and
$\mathbb{E}\left((\log^+ \lVert G_{\mathbf{1}} \rVert)^{N + \delta}\right) < \infty$, we have
$G \in \mathcal{G}_{\Theta, 0}$. -/
theorem memClassGZero_of_integrable_posLogNorm_one_ae {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : HasStationaryIncrements G P)
    (hG0 : VanishesOnCoordHyperplanesAE P G) {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω ↦ posLogNorm (G 1 ω) ^ ((N : ℝ) + δ)) P) :
    MemClassGZero P Θ G := by
  have hint_inc : Integrable (fun ω ↦ posLogNorm (unitCubeIncrement G 1 ω) ^ ((N : ℝ) + δ)) P := by
    refine hint.congr ?_
    filter_upwards [hG0.unitCubeIncrement_one_ae_eq] with ω hω; rw [hω]
  exact memClassGZero_iff.mpr ⟨(memClassG_of_integrable_posLogNorm hΘ hG hδ hint_inc).1, hG0⟩

/-- Pointwise coordinate-hyperplane-vanishing specialization: if $G_t = 0$ whenever $t_l = 0$ for
some $l$ and $\mathbb{E}\left((\log^+ \lVert G_{\mathbf{1}} \rVert)^{N + \delta}\right) < \infty$,
then $G \in \mathcal{G}_{\Theta, 0}$. -/
theorem memClassGZero_of_integrable_posLogNorm_one {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : HasStationaryIncrements G P)
    (hG0 : VanishesOnCoordHyperplanes G) {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω ↦ posLogNorm (G 1 ω) ^ ((N : ℝ) + δ)) P) :
    MemClassGZero P Θ G :=
  memClassGZero_of_integrable_posLogNorm_one_ae hΘ hG (hG0.ae P) hδ hint

/-- Indicator-form coordinate-hyperplane-vanishing version ($P$-a.e.): if $G$ vanishes $P$-a.e.
on coordinate hyperplanes and
$\mathbb{E}\left(\ln \lVert G_{\mathbf{1}} \rVert
\mathbf{1}_{\{\lVert G_{\mathbf{1}} \rVert > 1\}}\right)^{N + \delta} < \infty$, then
$G \in \mathcal{G}_{\Theta, 0}$. -/
theorem memClassGZero_of_integrable_indicator_log_norm_one_ae {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : HasStationaryIncrements G P)
    (hG0 : VanishesOnCoordHyperplanesAE P G) {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω ↦
      (Set.indicator {ω' | 1 < ‖G 1 ω'‖}
        (fun ω' ↦ Real.log ‖G 1 ω'‖) ω) ^ ((N : ℝ) + δ)) P) :
    MemClassGZero P Θ G := by
  refine memClassGZero_of_integrable_posLogNorm_one_ae hΘ hG hG0 hδ ?_
  simpa only [indicator_log_norm_comp_eq_posLogNorm] using hint

/-- Pointwise coordinate-hyperplane-vanishing indicator specialization: if $G_t = 0$ whenever
$t_l = 0$ for some $l$ and
$\mathbb{E}\left(\ln \lVert G_{\mathbf{1}} \rVert
\mathbf{1}_{\{\lVert G_{\mathbf{1}} \rVert > 1\}}\right)^{N + \delta} < \infty$, then
$G \in \mathcal{G}_{\Theta, 0}$. -/
theorem memClassGZero_of_integrable_indicator_log_norm_one {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : HasStationaryIncrements G P)
    (hG0 : VanishesOnCoordHyperplanes G) {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω ↦
      (Set.indicator {ω' | 1 < ‖G 1 ω'‖}
        (fun ω' ↦ Real.log ‖G 1 ω'‖) ω) ^ ((N : ℝ) + δ)) P) :
    MemClassGZero P Θ G :=
  memClassGZero_of_integrable_indicator_log_norm_one_ae hΘ hG (hG0.ae P) hδ hint

/-! ### First-moment sufficient conditions -/

private theorem integrable_posLogNorm_succ_of_integrable_norm {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (Fin n)} (hZ : AEMeasurable Z P)
    (hint : Integrable (fun ω ↦ ‖Z ω‖) P) :
    Integrable (fun ω ↦ posLogNorm (Z ω) ^ ((N : ℝ) + 1)) P := by
  let k : ℕ := N + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hdom : Integrable (fun ω ↦ (k : ℝ) ^ k * (1 + ‖Z ω‖)) P :=
    ((integrable_const (1 : ℝ)).add hint).const_mul ((k : ℝ) ^ k)
  have hmeas : AEStronglyMeasurable (fun ω ↦ posLogNorm (Z ω) ^ ((N : ℝ) + 1)) P :=
    ((continuous_posLogNorm.rpow_const fun _ ↦ Or.inr (by positivity)).measurable.comp_aemeasurable
      hZ).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (posLogNorm_nonneg _) _)]
  have hexp_cast : ((N : ℝ) + 1) = (k : ℝ) := by dsimp [k]; push_cast; ring
  rw [hexp_cast, Real.rpow_natCast]
  let x : ℝ := max 1 ‖Z ω‖
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖Z ω‖)
  let y : ℝ := posLogNorm (Z ω) / (k : ℝ)
  have hy0 : 0 ≤ y := div_nonneg (posLogNorm_nonneg _) hk_pos.le
  have hy_exp : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hpow : y ^ k ≤ x := calc
    y ^ k ≤ (Real.exp y) ^ k := pow_le_pow_left₀ hy0 hy_exp k
    _ = Real.exp ((k : ℝ) * y) := (Real.exp_nat_mul y k).symm
    _ = Real.exp (Real.log x) := by
        congr 1; dsimp [y, x]; rw [posLogNorm_def, mul_div_cancel₀ _ hk_pos.ne']
    _ = x := Real.exp_log hx0
  have heq : posLogNorm (Z ω) ^ k = (k : ℝ) ^ k * y ^ k := by
    dsimp [y]; rw [div_pow, mul_div_cancel₀ _ (pow_pos hk_pos k).ne']
  have hx_le : x ≤ 1 + ‖Z ω‖ := max_le (by linarith [norm_nonneg (Z ω)]) (by linarith)
  rw [heq]
  exact mul_le_mul_of_nonneg_left (hpow.trans hx_le) (by positivity)

/-- First-moment sufficient condition: if $G$ has stationary increments and
$\mathbb{E}\lVert \Delta_{\mathbf{1}} G \rVert < \infty$, then $G \in \mathcal{G}_\Theta$ for all
$\Theta \in (S_+^n)^N_c$. -/
theorem memClassG_of_integrable_norm_unitCubeIncrement {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : HasStationaryIncrements G P)
    (hint : Integrable (fun ω ↦ ‖unitCubeIncrement G 1 ω‖) P) :
    MemClassG P Θ G :=
  (memClassG_of_integrable_posLogNorm hΘ hG zero_lt_one
    (integrable_posLogNorm_succ_of_integrable_norm (hG.aemeasurable_unitCubeIncrement 1) hint)).1

/-- Pointwise norm-integrability specialization: if $G$ has stationary increments and
$\mathbb{E}\lVert G_t \rVert < \infty$ for all $t \in \mathbb{Z}^N$, then
$G \in \mathcal{G}_\Theta$ for all $\Theta \in (S_+^n)^N_c$. -/
theorem memClassG_of_integrable_norm {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : HasStationaryIncrements G P)
    (hint : ∀ t : Fin N → ℤ, Integrable (fun ω ↦ ‖G t ω‖) P) :
    MemClassG P Θ G := by
  refine memClassG_of_integrable_norm_unitCubeIncrement hΘ hG ?_
  have hsum_int : ∀ s : Finset (Fin N → Fin 2), Integrable
      (fun ω ↦ ∑ i ∈ s, ‖G (fun l ↦ (1 : Fin N → ℤ) l - (i l : ℤ)) ω‖) P := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hadd := (hint (fun l ↦ (1 : Fin N → ℤ) l - (a l : ℤ))).add ih
      rw [Pi.add_def] at hadd
      simpa only [Finset.sum_insert ha] using hadd
  refine (hsum_int Finset.univ).mono'
    (continuous_norm.measurable.comp_aemeasurable
      (hG.aemeasurable_unitCubeIncrement 1)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), unitCubeIncrement_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_zsmul_le _ _).trans ?_
  have hsign : (‖((-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)))‖ : ℝ) = 1 := by
    rcases neg_one_pow_eq_or ℤ (∑ l : Fin N, (i l : ℕ)) with h1 | hm1
    · simp [h1]
    · simp [hm1]
  rw [hsign, one_mul]

/-- Bochner-integrability specialization: if $G$ has stationary increments and $G_t$ is integrable
for all $t \in \mathbb{Z}^N$, then $G \in \mathcal{G}_\Theta$ for all $\Theta \in (S_+^n)^N_c$. -/
theorem memClassG_of_integrable {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : HasStationaryIncrements G P)
    (hint : ∀ t : Fin N → ℤ, Integrable (G t) P) :
    MemClassG P Θ G :=
  memClassG_of_integrable_norm hΘ hG fun t ↦ (hint t).norm

end Papers.arxiv_2401_09909
