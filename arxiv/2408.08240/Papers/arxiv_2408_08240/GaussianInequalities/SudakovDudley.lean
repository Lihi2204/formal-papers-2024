module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Cabanillas B, "A note about an upper
   bound for a hitting time of the fractional Ornstein-Uhlenbeck process", arXiv:2408.08240,
   https://arxiv.org/abs/2408.08240. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Covering Numbers, `L²` Pseudometric, and Sudakov–Dudley Inequality

This module formalizes diameter covering numbers, the canonical `L²` pseudometric `processL2Dist`,
automatic `L²`-continuity and total boundedness of a.s. continuous Gaussian processes on `[0, T]`,
the dyadic grid chaining engine, and Theorem `\label{D_S_D}` (Sudakov–Dudley inequality) from the
Appendix of `arXiv:2408.08240`.

## Main declarations

- `IsDiamCover`, `HasFiniteDiamCover`, `diamCoveringNumber`, `processL2Dist`,
  `processL2Dist_triangle`, `tendsto_processL2Dist_zero_of_ae_continuousOn`,
  `hasFiniteDiamCover_Icc_of_ae_continuousOn`, `continuousOn_integral_sq_Icc_of_ae_continuousOn`.
- `sudakov_dudley_finset_of_hasSubgaussianMGF`, `sudakov_dudley_finset`,
  `sudakov_dudley_of_continuousOn`, `sudakov_dudley_Icc`, `sudakov_dudley_Icc_sSup`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_08240

/-! ### 1. Diameter Covering Numbers and Canonical `L²` Pseudometric -/

section CoveringAndL2

/-- A finite family `C : Fin n → Set α` is an `ε`-diameter cover of `S` with respect to `d` if
`S ⊆ ⋃ i, C i` and every intersection cell `C i ∩ S` has `d`-diameter at most `ε`. -/
@[expose] def IsDiamCover {α : Type*} (S : Set α) (d : α → α → ℝ) (ε : ℝ) {n : ℕ}
    (C : Fin n → Set α) : Prop :=
  (S ⊆ ⋃ i : Fin n, C i) ∧ ∀ i : Fin n, ∀ x ∈ C i ∩ S, ∀ y ∈ C i ∩ S, d x y ≤ ε

/-- Definitional unfolding of `IsDiamCover`. -/
theorem isDiamCover_def {α : Type*} (S : Set α) (d : α → α → ℝ) (ε : ℝ) {n : ℕ}
    (C : Fin n → Set α) :
    IsDiamCover S d ε C =
      ((S ⊆ ⋃ i : Fin n, C i) ∧ ∀ i : Fin n, ∀ x ∈ C i ∩ S, ∀ y ∈ C i ∩ S, d x y ≤ ε) :=
  rfl

/-- Logical equivalence characterizing `IsDiamCover`. -/
@[simp, grind =]
theorem isDiamCover_iff {α : Type*} {S : Set α} {d : α → α → ℝ} {ε : ℝ} {n : ℕ}
    {C : Fin n → Set α} :
    IsDiamCover S d ε C ↔
      (S ⊆ ⋃ i : Fin n, C i) ∧ ∀ i : Fin n, ∀ x ∈ C i ∩ S, ∀ y ∈ C i ∩ S, d x y ≤ ε :=
  Iff.rfl

/-- Equivalence between `IsDiamCover` and covering by `n` subsets of `S` of diameter at most `ε`. -/
theorem isDiamCover_iff_exists_subset {α : Type*} {S : Set α} {d : α → α → ℝ} {ε : ℝ}
    {n : ℕ} :
    (∃ C : Fin n → Set α, IsDiamCover S d ε C) ↔
      ∃ C : Fin n → Set α, (∀ i, C i ⊆ S) ∧ (S ⊆ ⋃ i : Fin n, C i) ∧
        ∀ i : Fin n, ∀ x ∈ C i, ∀ y ∈ C i, d x y ≤ ε := by
  constructor
  · rintro ⟨C, hcov, hdiam⟩
    refine ⟨fun i ↦ C i ∩ S, fun _ ↦ inter_subset_right, fun x hx ↦ ?_, fun i x hx y hy ↦ ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
      exact mem_iUnion.mpr ⟨i, hi, hx⟩
    · exact hdiam i x hx y hy
  · rintro ⟨C, _, hcov, hdiam⟩
    exact ⟨C, hcov, fun i x hx y hy ↦ hdiam i x hx.1 y hy.1⟩

/-- Monotonicity of `IsDiamCover` in the diameter threshold `ε`. -/
theorem IsDiamCover.mono_radius {α : Type*} {S : Set α} {d : α → α → ℝ} {ε₁ ε₂ : ℝ}
    {n : ℕ} {C : Fin n → Set α} (h : IsDiamCover S d ε₁ C) (hε : ε₁ ≤ ε₂) :
    IsDiamCover S d ε₂ C :=
  ⟨h.1, fun i x hx y hy ↦ (h.2 i x hx y hy).trans hε⟩

/-- Predicate asserting that `S` admits a finite `ε`-diameter cover with respect to `d`. -/
@[expose] def HasFiniteDiamCover {α : Type*} (S : Set α) (d : α → α → ℝ) (ε : ℝ) : Prop :=
  ∃ n : ℕ, ∃ C : Fin n → Set α, IsDiamCover S d ε C

/-- Definitional unfolding of `HasFiniteDiamCover`. -/
theorem hasFiniteDiamCover_def {α : Type*} (S : Set α) (d : α → α → ℝ) (ε : ℝ) :
    HasFiniteDiamCover S d ε = ∃ n : ℕ, ∃ C : Fin n → Set α, IsDiamCover S d ε C := rfl

/-- Logical equivalence characterizing `HasFiniteDiamCover`. -/
@[simp, grind =]
theorem hasFiniteDiamCover_iff {α : Type*} {S : Set α} {d : α → α → ℝ} {ε : ℝ} :
    HasFiniteDiamCover S d ε ↔ ∃ n : ℕ, ∃ C : Fin n → Set α, IsDiamCover S d ε C := Iff.rfl

/-- Monotonicity of `HasFiniteDiamCover` in the diameter threshold `ε`. -/
theorem HasFiniteDiamCover.mono_radius {α : Type*} {S : Set α} {d : α → α → ℝ}
    {ε₁ ε₂ : ℝ} (h : HasFiniteDiamCover S d ε₁) (hε : ε₁ ≤ ε₂) :
    HasFiniteDiamCover S d ε₂ :=
  let ⟨n, C, hC⟩ := h; ⟨n, C, hC.mono_radius hε⟩

/-- Minimal cardinality of a finite `ε`-diameter cover of `S` with respect to `d`, totalized to `0`
when no finite cover exists. -/
@[expose] noncomputable def diamCoveringNumber {α : Type*} (S : Set α) (d : α → α → ℝ)
    (ε : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ C : Fin n → Set α, IsDiamCover S d ε C}

/-- Definitional unfolding of `diamCoveringNumber`. -/
theorem diamCoveringNumber_def {α : Type*} (S : Set α) (d : α → α → ℝ) (ε : ℝ) :
    diamCoveringNumber S d ε = sInf {n : ℕ | ∃ C : Fin n → Set α, IsDiamCover S d ε C} := rfl

/-- When `HasFiniteDiamCover S d ε` holds, `diamCoveringNumber S d ε` is attained by an explicit
`ε`-diameter cover of `S`. -/
theorem diamCoveringNumber_spec {α : Type*} {S : Set α} {d : α → α → ℝ} {ε : ℝ}
    (h : HasFiniteDiamCover S d ε) :
    ∃ C : Fin (diamCoveringNumber S d ε) → Set α, IsDiamCover S d ε C :=
  Nat.sInf_mem (s := {n : ℕ | ∃ C : Fin n → Set α, IsDiamCover S d ε C}) h

/-- Upper bound on `diamCoveringNumber` from any explicit finite `ε`-diameter cover. -/
theorem diamCoveringNumber_le_of_isDiamCover {α : Type*} {S : Set α} {d : α → α → ℝ} {ε : ℝ}
    {n : ℕ} {C : Fin n → Set α} (h : IsDiamCover S d ε C) :
    diamCoveringNumber S d ε ≤ n :=
  Nat.sInf_le ⟨C, h⟩

/-- Any nonempty set with a finite `ε`-diameter cover has covering number at least `1`. -/
theorem one_le_diamCoveringNumber {α : Type*} {S : Set α} {d : α → α → ℝ} {ε : ℝ}
    (hS : S.Nonempty) (hcov : HasFiniteDiamCover S d ε) :
    1 ≤ diamCoveringNumber S d ε := by
  obtain ⟨C, hC, _⟩ := diamCoveringNumber_spec hcov
  by_contra! hlt
  have hz : diamCoveringNumber S d ε = 0 := Nat.lt_one_iff.mp hlt
  obtain ⟨x, hx⟩ := hS
  obtain ⟨⟨i, hi⟩, _⟩ := mem_iUnion.mp (hC hx)
  exact Nat.not_lt_zero i (hz ▸ hi)

/-- Antitonicity of `diamCoveringNumber` in `ε` whenever a finite `ε₁`-cover exists. -/
theorem diamCoveringNumber_anti {α : Type*} {S : Set α} {d : α → α → ℝ} {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (hcov : HasFiniteDiamCover S d ε₁) :
    diamCoveringNumber S d ε₂ ≤ diamCoveringNumber S d ε₁ := by
  obtain ⟨C, hC⟩ := diamCoveringNumber_spec hcov
  exact diamCoveringNumber_le_of_isDiamCover (hC.mono_radius hε)

/-- Monotonicity of `diamCoveringNumber` with respect to set inclusion. -/
theorem diamCoveringNumber_subset_le {α : Type*} {S₁ S₂ : Set α} {d : α → α → ℝ} {ε : ℝ}
    (hsub : S₁ ⊆ S₂) (hcov : HasFiniteDiamCover S₂ d ε) :
    diamCoveringNumber S₁ d ε ≤ diamCoveringNumber S₂ d ε := by
  obtain ⟨C, hC1, hC2⟩ := diamCoveringNumber_spec hcov
  exact diamCoveringNumber_le_of_isDiamCover
    ⟨hsub.trans hC1, fun i x hx y hy ↦ hC2 i x ⟨hx.1, hsub hx.2⟩ y ⟨hy.1, hsub hy.2⟩⟩

/-- Covering a subset of a finite set `F` by singletons bounds `diamCoveringNumber` by `F.card`. -/
theorem diamCoveringNumber_le_card_finset {α : Type*} {S : Set α} {d : α → α → ℝ} {ε : ℝ}
    (F : Finset α) (hSF : S ⊆ F) (hd : ∀ x ∈ S, d x x ≤ ε) :
    diamCoveringNumber S d ε ≤ F.card := by
  let e : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  refine diamCoveringNumber_le_of_isDiamCover (C := fun i ↦ {(e i : α)}) ⟨fun x hx ↦ ?_, ?_⟩
  · exact mem_iUnion.mpr ⟨e.symm ⟨x, hSF hx⟩, by simp [mem_singleton_iff]⟩
  · intro i x hx y hy
    have hxi : x = e i := mem_singleton_iff.mp hx.1
    have hyi : y = e i := mem_singleton_iff.mp hy.1
    rw [hxi, hyi]
    exact hd (e i) (hxi ▸ hx.2)

/-- Congruence of `diamCoveringNumber` when two distances agree on `S`. -/
theorem diamCoveringNumber_congr_on {α : Type*} {S : Set α} {d₁ d₂ : α → α → ℝ} {ε : ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, d₁ x y = d₂ x y) :
    diamCoveringNumber S d₁ ε = diamCoveringNumber S d₂ ε := by
  simp only [diamCoveringNumber_def]
  congr 1; ext n
  constructor <;> rintro ⟨C, h1, h2⟩ <;> refine ⟨C, h1, fun i x hx y hy ↦ ?_⟩
  · rw [← h x hx.2 y hy.2]; exact h2 i x hx y hy
  · rw [h x hx.2 y hy.2]; exact h2 i x hx y hy

/-- Antitonicity of `ε ↦ √(Real.log (diamCoveringNumber S d ε))` on any set where finite
diameter covers exist. -/
theorem antitoneOn_sqrt_log_diamCoveringNumber {α : Type*} {S : Set α} {d : α → α → ℝ}
    {A : Set ℝ} (hcov : ∀ ε ∈ A, HasFiniteDiamCover S d ε) :
    AntitoneOn (fun ε ↦ √(Real.log (diamCoveringNumber S d ε : ℝ))) A := by
  intro ε₁ h₁ ε₂ h₂ hle
  refine Real.sqrt_le_sqrt ?_
  have hleN := diamCoveringNumber_anti hle (hcov ε₁ h₁)
  rcases Nat.eq_zero_or_pos (diamCoveringNumber S d ε₂) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos (diamCoveringNumber S d ε₁) with h0' | hpos'
    · simp [h0']
    · exact Real.log_nonneg (by exact_mod_cast hpos')
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hleN)

/-- Antitonicity of `ε ↦ √(diamCoveringNumber S d ε)` on any set where finite covers exist. -/
theorem antitoneOn_sqrt_diamCoveringNumber {α : Type*} {S : Set α} {d : α → α → ℝ}
    {A : Set ℝ} (hcov : ∀ ε ∈ A, HasFiniteDiamCover S d ε) :
    AntitoneOn (fun ε ↦ √(diamCoveringNumber S d ε : ℝ)) A := fun ε₁ h₁ ε₂ h₂ hle ↦
  Real.sqrt_le_sqrt (by exact_mod_cast diamCoveringNumber_anti hle (hcov ε₁ h₁))

/-- Canonical `L²` increment pseudometric `d(s, t) = √(∫ (X_t - X_s)² dP)` of a real stochastic
process. -/
@[expose] noncomputable def processL2Dist {T Ω : Type*} [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (P : Measure Ω) (s t : T) : ℝ :=
  √(∫ ω, (X t ω - X s ω) ^ 2 ∂P)

/-- Definitional unfolding of `processL2Dist`. -/
theorem processL2Dist_def {T Ω : Type*} [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (P : Measure Ω) (s t : T) :
    processL2Dist X P s t = √(∫ ω, (X t ω - X s ω) ^ 2 ∂P) := rfl

/-- Nonnegativity of `processL2Dist`. -/
theorem processL2Dist_nonneg {T Ω : Type*} [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (P : Measure Ω) (s t : T) :
    0 ≤ processL2Dist X P s t :=
  Real.sqrt_nonneg _

/-- Zero diagonal `processL2Dist X P t t = 0`. -/
@[simp, grind =]
theorem processL2Dist_self {T Ω : Type*} [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (P : Measure Ω) (t : T) :
    processL2Dist X P t t = 0 := by
  simp [processL2Dist_def]

/-- Symmetry `processL2Dist X P s t = processL2Dist X P t s`. -/
theorem processL2Dist_symm {T Ω : Type*} [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (P : Measure Ω) (s t : T) :
    processL2Dist X P s t = processL2Dist X P t s := by
  simp only [processL2Dist_def]
  congr 1
  exact integral_congr_ae (.of_forall fun ω ↦ by ring)

private lemma norm_toLp_eq_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ = √(∫ ω, f ω ^ 2 ∂P) := by
  rw [← Real.sqrt_sq (norm_nonneg _), hf.norm_toLp_sq]
  simp [Real.norm_eq_abs]

private lemma integral_add_sq_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    √(∫ ω, (f ω + g ω) ^ 2 ∂P) ≤ √(∫ ω, f ω ^ 2 ∂P) + √(∫ ω, g ω ^ 2 ∂P) := by
  have h := norm_add_le (hf.toLp f) (hg.toLp g)
  rw [← MemLp.toLp_add hf hg] at h
  have h1 : ‖(hf.add hg).toLp (f + g)‖ = √(∫ ω, (f ω + g ω) ^ 2 ∂P) :=
    norm_toLp_eq_sqrt_integral_sq (hf.add hg)
  rwa [h1, norm_toLp_eq_sqrt_integral_sq hf, norm_toLp_eq_sqrt_integral_sq hg] at h

/-- Triangle inequality for `processL2Dist` when the marginals belong to `L²(P)`. -/
theorem processL2Dist_triangle {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : T → Ω → ℝ} {s t u : T}
    (hs : MemLp (X s) 2 P) (ht : MemLp (X t) 2 P) (hu : MemLp (X u) 2 P) :
    processL2Dist X P s u ≤ processL2Dist X P s t + processL2Dist X P t u := by
  have h := integral_add_sq_sqrt_le (ht.sub hs) (hu.sub ht)
  have h1 : ∫ ω, (X u ω - X s ω) ^ 2 ∂P =
      ∫ ω, ((X t - X s) ω + (X u - X t) ω) ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring_nf)
  have h2 : ∫ ω, (X t ω - X s ω) ^ 2 ∂P = ∫ ω, (X t - X s) ω ^ 2 ∂P := rfl
  have h3 : ∫ ω, (X u ω - X t ω) ^ 2 ∂P = ∫ ω, (X u - X t) ω ^ 2 ∂P := rfl
  simp only [processL2Dist_def, h1, h2, h3]
  exact h

/-- Any measure under which a random variable has a Gaussian law is a probability measure. -/
theorem isProbabilityMeasure_of_hasGaussianLaw {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    {X : Ω → E} (hX : HasGaussianLaw X P) : IsProbabilityMeasure P := by
  have := hX.isGaussian_map
  refine ⟨?_⟩
  rw [← Set.preimage_univ (f := X),
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ, measure_univ]

/-- Any centered scalar Gaussian random variable is `E[Z^2]`-sub-Gaussian. -/
theorem hasSubgaussianMGF_of_centered_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (hmean : ∫ ω, Z ω ∂P = 0) :
    HasSubgaussianMGF Z (∫ ω, Z ω ^ 2 ∂P).toNNReal P := by
  have := isProbabilityMeasure_of_hasGaussianLaw hZ
  have hvar : Var[Z; P] = ∫ ω, Z ω ^ 2 ∂P := by
    rw [variance_eq_integral hZ.aemeasurable]; simp [hmean]
  have hlaw : HasLaw Z (gaussianReal 0 (∫ ω, Z ω ^ 2 ∂P).toNNReal) P :=
    ⟨hZ.aemeasurable, by rw [hZ.map_eq_gaussianReal, hmean, hvar]⟩
  have hX : HasSubgaussianMGF (fun x : ℝ ↦ x) (∫ ω, Z ω ^ 2 ∂P).toNNReal
      (gaussianReal 0 (∫ ω, Z ω ^ 2 ∂P).toNNReal) :=
    ⟨integrable_exp_mul_gaussianReal, fun t ↦ by simp [mgf_fun_id_gaussianReal]⟩
  rw [← hlaw.map_eq] at hX
  exact (HasSubgaussianMGF.id_map_iff hZ.aemeasurable).mp hX

private lemma hasSubgaussianMGF_sub_of_centered_isGaussianProcess {T Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    {s t : T} (hs : ∫ ω, X s ω ∂P = 0) (ht : ∫ ω, X t ω ∂P = 0) :
    HasSubgaussianMGF (fun ω ↦ X t ω - X s ω) ((processL2Dist X P s t) ^ 2).toNNReal P := by
  have hsub_mean : ∫ ω, (X t ω - X s ω) ∂P = 0 := by
    rw [integral_sub (hX.hasGaussianLaw_eval t).integrable (hX.hasGaussianLaw_eval s).integrable,
      ht, hs, sub_zero]
  rw [show (processL2Dist X P s t) ^ 2 = ∫ ω, (X t ω - X s ω) ^ 2 ∂P from
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact hasSubgaussianMGF_of_centered_hasGaussianLaw hX.hasGaussianLaw_fun_sub hsub_mean

private lemma ae_eq_of_integral_sub_sq_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hfg : Integrable (fun ω ↦ (f ω - g ω) ^ 2) P)
    (hzero : ∫ ω, (f ω - g ω) ^ 2 ∂P = 0) :
    f =ᵐ[P] g := by
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hfg).mp
    hzero] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- Two `L²(P)` marginals at canonical `L²` distance `0` are `P`-a.e. equal. -/
theorem ae_eq_of_processL2Dist_eq_zero {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : T → Ω → ℝ} {s t : T}
    (hs : MemLp (X s) 2 P) (ht : MemLp (X t) 2 P) (hd : processL2Dist X P s t = 0) :
    X s =ᵐ[P] X t := by
  have hzero : ∫ ω, (X t ω - X s ω) ^ 2 ∂P = 0 := by
    have := congrArg (· ^ 2) hd
    rwa [processL2Dist_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      zero_pow two_ne_zero] at this
  exact (ae_eq_of_integral_sub_sq_eq_zero (ht.sub hs).integrable_sq hzero).symm

/-- For an almost-surely continuous centered Gaussian process on `[0, T]`, the canonical `L²`
distance `processL2Dist X P s t` tends to `0` as `t → s` within `[0, T]`. -/
theorem tendsto_processL2Dist_zero_of_ae_continuousOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX : IsGaussianProcess X P) (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    {s : ℝ≥0} (hs : s ∈ Icc (0 : ℝ≥0) T) :
    Tendsto (fun t ↦ processL2Dist X P s t) (𝓝[Icc (0 : ℝ≥0) T] s) (𝓝 0) := by
  have := hX.isProbabilityMeasure
  have hv_tend : Tendsto (fun t ↦ ∫ ω, (X t ω - X s ω) ^ 2 ∂P)
      (𝓝[Icc (0 : ℝ≥0) T] s) (𝓝 0) := by
    refine tendsto_iff_seq_tendsto.mpr fun seq hseq ↦ ?_
    obtain ⟨_, hseq_mem⟩ := tendsto_nhdsWithin_iff.mp hseq
    have hcf_ev : ∀ᶠ n in atTop,
        ∫ ω, Complex.exp ((X (seq n) ω - X s ω : ℝ) * Complex.I) ∂P =
          Complex.exp (-((∫ ω, (X (seq n) ω - X s ω) ^ 2 ∂P : ℝ) : ℂ) / 2) := by
      filter_upwards [hseq_mem] with n hn
      have hg := hX.hasGaussianLaw_fun_sub (s := seq n) (t := s)
      have hm : ∫ ω, (X (seq n) ω - X s ω) ∂P = 0 := by
        rw [integral_sub (hX.hasGaussianLaw_eval _).integrable
          (hX.hasGaussianLaw_eval _).integrable, hmean _ hn, hmean _ hs, sub_zero]
      have hv : Var[fun ω ↦ X (seq n) ω - X s ω; P] = ∫ ω, (X (seq n) ω - X s ω) ^ 2 ∂P := by
        rw [variance_eq_integral hg.aemeasurable]; simp [hm]
      have hlaw : HasLaw (fun ω ↦ X (seq n) ω - X s ω)
          (gaussianReal 0 (∫ ω, (X (seq n) ω - X s ω) ^ 2 ∂P).toNNReal) P :=
        ⟨hg.aemeasurable, by rw [hg.map_eq_gaussianReal, hm, hv]⟩
      have h1 := charFun_gaussianReal (μ := 0)
        (v := (∫ ω, (X (seq n) ω - X s ω) ^ 2 ∂P).toNNReal) 1
      rw [← hlaw.map_eq, charFun_apply_real,
        integral_map hlaw.aemeasurable (by fun_prop)] at h1
      simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_sub,
        Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
      simpa [mul_comm Complex.I, neg_div] using h1
    have hpt_ae : ∀ᵐ ω ∂P, Tendsto
        (fun n ↦ Complex.exp ((X (seq n) ω - X s ω : ℝ) * Complex.I)) atTop (𝓝 1) := by
      filter_upwards [hcont] with ω hω
      have hsub : Tendsto (fun n ↦ X (seq n) ω - X s ω) atTop (𝓝 0) := by
        simpa [sub_self] using ((hω s hs).tendsto.comp hseq).sub_const (X s ω)
      have h2 := (Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hsub).mul_const Complex.I))
      simpa [Function.comp_def] using h2
    have hcf_tend : Tendsto
        (fun n ↦ Complex.exp (-((∫ ω, (X (seq n) ω - X s ω) ^ 2 ∂P : ℝ) : ℂ) / 2))
        atTop (𝓝 1) := by
      refine Tendsto.congr' hcf_ev ?_
      have ht := tendsto_integral_of_dominated_convergence
        (F := fun n ω ↦ Complex.exp ((X (seq n) ω - X s ω : ℝ) * Complex.I))
        (fun _ ↦ (1 : ℝ))
        (fun n ↦ (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable.comp_aemeasurable
            ((hX.hasGaussianLaw_eval _).aemeasurable.sub
              (hX.hasGaussianLaw_eval _).aemeasurable))
        (integrable_const 1) (fun n ↦ .of_forall fun ω ↦ ?_) hpt_ae
      · simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
          one_smul] using ht
      · rw [Complex.norm_exp_ofReal_mul_I]
    have hexp_tend : Tendsto (fun n ↦ Real.exp (-(∫ ω, (X (seq n) ω - X s ω) ^ 2 ∂P) / 2))
        atTop (𝓝 1) := by
      have h2 := (continuous_norm.tendsto 1).comp hcf_tend
      simpa only [Function.comp_def, Complex.norm_exp, norm_one, Complex.div_ofNat_re,
        Complex.neg_re, Complex.ofReal_re] using h2
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hexp_tend
    simp only [Function.comp_def, Real.log_exp, Real.log_one] at hlog
    have hmul := hlog.const_mul (-2)
    simpa [Function.comp_def] using hmul.congr fun n ↦ by ring
  exact (Real.continuous_sqrt.tendsto 0).comp hv_tend |>.trans (by simp [Real.sqrt_zero])

/-- Automatic total boundedness (`∀ ε > 0, HasFiniteDiamCover (Icc 0 T) (processL2Dist X P) ε`)
for any almost-surely continuous centered Gaussian process on `[0, T]`. -/
theorem hasFiniteDiamCover_Icc_of_ae_continuousOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX : IsGaussianProcess X P) (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    {ε : ℝ} (hε : 0 < ε) :
    HasFiniteDiamCover (Icc (0 : ℝ≥0) T) (processL2Dist X P) ε := by
  have hball (s : ℝ≥0) (hs : s ∈ Icc (0 : ℝ≥0) T) :
      ∃ U : Set ℝ≥0, IsOpen U ∧ s ∈ U ∧
        ∀ t ∈ U ∩ Icc (0 : ℝ≥0) T, processL2Dist X P s t ≤ ε / 2 := by
    have htd := tendsto_processL2Dist_zero_of_ae_continuousOn hX hmean hcont hs
    obtain ⟨U, hU_open, hsU, hU_sub⟩ := mem_nhdsWithin.mp (htd (Iio_mem_nhds (half_pos hε)))
    exact ⟨U, hU_open, hsU, fun t ht ↦ (hU_sub ht).le⟩
  choose U hU_open hsU hU_bd using fun s : Icc (0 : ℝ≥0) T ↦ hball s.1 s.2
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U hU_open
    fun s hs ↦ mem_iUnion.mpr ⟨⟨s, hs⟩, hsU ⟨s, hs⟩⟩
  let e : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  refine ⟨F.card, fun i ↦ U (e i), fun t ht ↦ ?_, fun i x hx y hy ↦ ?_⟩
  · obtain ⟨s, hsF, hts⟩ := mem_iUnion₂.mp (hF ht)
    exact mem_iUnion.mpr ⟨e.symm ⟨s, hsF⟩, by simpa using hts⟩
  · have h1 : processL2Dist X P x (e i).1 ≤ ε / 2 := by
      rw [processL2Dist_symm]; exact hU_bd (e i) x hx
    calc processL2Dist X P x y
        ≤ processL2Dist X P x (e i).1 + processL2Dist X P (e i).1 y :=
          processL2Dist_triangle (hX.hasGaussianLaw_eval x).memLp_two
            (hX.hasGaussianLaw_eval _).memLp_two (hX.hasGaussianLaw_eval y).memLp_two
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 (hU_bd (e i) y hy)
      _ = ε := add_halves ε

/-- Continuity and boundedness of `t ↦ ∫ (X_t)^2 dP` on `[0, T]` for any a.s. continuous
centered Gaussian process. -/
theorem continuousOn_integral_sq_Icc_of_ae_continuousOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX : IsGaussianProcess X P) (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T)) :
    ContinuousOn (fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) (Icc (0 : ℝ≥0) T) := by
  have hsqrt_cont : ContinuousOn (fun t ↦ √(∫ ω, (X t ω) ^ 2 ∂P)) (Icc (0 : ℝ≥0) T) := by
    intro s hs
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_processL2Dist_zero_of_ae_continuousOn hX hmean hcont hs)
      (Iio_mem_nhds hε)] with t ht
    rw [Real.dist_eq, abs_lt]
    have hm_t := (hX.hasGaussianLaw_eval t).memLp_two
    have hm_s := (hX.hasGaussianLaw_eval s).memLp_two
    have h1 : √(∫ ω, (X t ω) ^ 2 ∂P) ≤ √(∫ ω, (X s ω) ^ 2 ∂P) + processL2Dist X P s t := by
      have h := integral_add_sq_sqrt_le hm_s (hm_t.sub hm_s)
      have heq1 : ∫ ω, X t ω ^ 2 ∂P = ∫ ω, (X s ω + (X t - X s) ω) ^ 2 ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring_nf)
      have heq2 : ∫ ω, (X t ω - X s ω) ^ 2 ∂P = ∫ ω, (X t - X s) ω ^ 2 ∂P := rfl
      simpa only [processL2Dist_def, heq1, heq2] using h
    have h2 : √(∫ ω, (X s ω) ^ 2 ∂P) ≤ √(∫ ω, (X t ω) ^ 2 ∂P) + processL2Dist X P t s := by
      have h := integral_add_sq_sqrt_le hm_t (hm_s.sub hm_t)
      have heq1 : ∫ ω, X s ω ^ 2 ∂P = ∫ ω, (X t ω + (X s - X t) ω) ^ 2 ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring_nf)
      have heq2 : ∫ ω, (X s ω - X t ω) ^ 2 ∂P = ∫ ω, (X s - X t) ω ^ 2 ∂P := rfl
      simpa only [processL2Dist_def, heq1, heq2] using h
    rw [processL2Dist_symm] at h2
    change processL2Dist X P s t < ε at ht
    constructor <;> linarith
  exact (hsqrt_cont.pow 2).congr fun t _ ↦ (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm

end CoveringAndL2

/-! ### 2. Dyadic Grid Approximation and Sudakov–Dudley Inequality -/

section ChainingAndSudakovDudley

/-- The `n`-th dyadic grid `{ (k / 2^n) * T : 0 ≤ k ≤ 2^n }` on `[0, T]`. -/
@[expose] noncomputable def dyadicGrid (T : ℝ≥0) (n : ℕ) : Finset ℝ≥0 :=
  (Finset.range (2 ^ n + 1)).image fun k : ℕ ↦ ((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T

/-- Nonemptiness of `dyadicGrid T n`. -/
theorem dyadicGrid_nonempty (T : ℝ≥0) (n : ℕ) : (dyadicGrid T n).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩

/-- `0` belongs to `dyadicGrid T n` for every `T` and `n`. -/
theorem zero_mem_dyadicGrid (T : ℝ≥0) (n : ℕ) : (0 : ℝ≥0) ∈ dyadicGrid T n :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩

/-- Every element of `dyadicGrid T n` lies in `Icc 0 T`. -/
theorem dyadicGrid_subset_Icc {T : ℝ≥0} (n : ℕ) :
    (dyadicGrid T n : Set ℝ≥0) ⊆ Icc 0 T := by
  intro t ht
  rw [Finset.mem_coe, dyadicGrid, Finset.mem_image] at ht
  obtain ⟨k, hk, rfl⟩ := ht
  refine ⟨zero_le, mul_le_of_le_one_left T.coe_nonneg ?_⟩
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    (by positivity)

/-- Monotonicity of `dyadicGrid T` in the dyadic refinement level `n`. -/
theorem dyadicGrid_mono {T : ℝ≥0} : Monotone (dyadicGrid T) := by
  intro m n hmn t ht
  rw [dyadicGrid, Finset.mem_image] at ht ⊢
  obtain ⟨k, hk, rfl⟩ := ht
  refine ⟨k * 2 ^ (n - m), Finset.mem_range.mpr ?_, ?_⟩
  · calc k * 2 ^ (n - m) ≤ 2 ^ m * 2 ^ (n - m) :=
          Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hmn]
      _ < 2 ^ n + 1 := Nat.lt_succ_self _
  · push_cast
    rw [show (2 : ℝ≥0) ^ n = (2 : ℝ≥0) ^ m * (2 : ℝ≥0) ^ (n - m) by
      rw [← pow_add, Nat.add_sub_cancel' hmn], mul_div_mul_right _ _ (by positivity)]

private lemma exists_mem_dyadicGrid_dist_lt {T t : ℝ≥0} (ht : t ∈ Icc 0 T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ q ∈ dyadicGrid T n, dist t q < δ := by
  rcases eq_zero_or_pos T with rfl | hT
  · exact ⟨0, 0, zero_mem_dyadicGrid 0 0, by simpa [le_antisymm ht.2 zero_le]⟩
  · have hTpos : (0 : ℝ) < T := NNReal.coe_pos.mpr hT
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hTpos) (by norm_num : (1 / 2 : ℝ) < 1)
    let k : ℕ := ⌊(t : ℝ) / (T : ℝ) * (2 : ℝ) ^ n⌋₊
    have hnonneg : 0 ≤ (t : ℝ) / (T : ℝ) * (2 : ℝ) ^ n := by positivity
    have hle_one : (t : ℝ) / (T : ℝ) ≤ 1 := (div_le_one hTpos).mpr (NNReal.coe_le_coe.mpr ht.2)
    have hk_le : k ≤ 2 ^ n := Nat.cast_le.mp ((Nat.floor_le hnonneg).trans (by
      simpa using mul_le_mul_of_nonneg_right hle_one (by positivity : (0 : ℝ) ≤ 2 ^ n)))
    let q : ℝ≥0 := ((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T
    refine ⟨n, q, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), rfl⟩, ?_⟩
    rw [NNReal.dist_eq]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hq_coe : (q : ℝ) = (k : ℝ) / (2 : ℝ) ^ n * (T : ℝ) := by simp [q]
    have hlo : 0 ≤ (t : ℝ) - (q : ℝ) := by
      rw [hq_coe, sub_nonneg]
      exact (le_div_iff₀ hTpos).mp ((div_le_iff₀ h2pos).mpr (Nat.floor_le hnonneg))
    have hhi : (t : ℝ) - (q : ℝ) < (T : ℝ) * (1 / 2 : ℝ) ^ n := by
      rw [hq_coe, one_div, inv_pow, sub_lt_iff_lt_add']
      have h1 : (t : ℝ) / (T : ℝ) < ((k : ℝ) + 1) / (2 : ℝ) ^ n :=
        (lt_div_iff₀ h2pos).mpr (Nat.lt_floor_add_one _)
      have hmul : (t : ℝ) < ((k : ℝ) + 1) / (2 : ℝ) ^ n * (T : ℝ) := (div_lt_iff₀ hTpos).mp h1
      linarith [show ((k : ℝ) + 1) / (2 : ℝ) ^ n * (T : ℝ) =
        (T : ℝ) * ((2 : ℝ) ^ n)⁻¹ + (k : ℝ) / (2 : ℝ) ^ n * (T : ℝ) by ring]
    rw [abs_of_nonneg hlo]
    exact hhi.trans (by
      have := mul_lt_mul_of_pos_left hn hTpos
      rwa [mul_div_cancel₀ _ hTpos.ne'] at this)

/-- Dyadic-grid maxima converge to `processRunningMax` for any function continuous on `[0, T]`. -/
theorem tendsto_sup'_dyadicGrid_processRunningMax {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : ContinuousOn f (Icc 0 T)) :
    Tendsto (fun n ↦ (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) f)
      atTop (𝓝 (processRunningMax (fun t _ ↦ f t) T ())) := by
  have hK : IsCompact (f '' Icc (0 : ℝ≥0) T) := isCompact_Icc.image_of_continuousOn hf
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hK.sSup_mem ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hmono : Monotone (fun n ↦ (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) f) :=
    fun m n hmn ↦ Finset.sup'_mono _ (dyadicGrid_mono hmn) _
  have hle_sup (n : ℕ) : (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) f ≤
      processRunningMax (fun t _ ↦ f t) T () :=
    Finset.sup'_le _ _ fun q hq ↦ le_csSup hK.bddAbove ⟨q, dyadicGrid_subset_Icc n hq, rfl⟩
  change Tendsto _ atTop (𝓝 (sSup (f '' Icc (0 : ℝ≥0) T)))
  rw [← ht₀_eq]
  refine tendsto_atTop_isLUB hmono ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ (ht₀_eq.symm ▸ hle_sup n), fun b hb ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp (hf t₀ ht₀_mem) ε hε
  obtain ⟨n, q, hq_mem, hq_dist⟩ := exists_mem_dyadicGrid_dist_lt ht₀_mem hδ
  have hfq := hδ_ball (dyadicGrid_subset_Icc n hq_mem) (by simpa [dist_comm] using hq_dist)
  have hle_n : f q ≤ (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) f := Finset.le_sup' f hq_mem
  have hnb : (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) f ≤ b := hb ⟨n, rfl⟩
  linarith [(abs_lt.mp hfq).1]

/-- Almost-everywhere measurability of a finite pointwise maximum of a.e. measurable functions. -/
theorem aemeasurable_sup' {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Finset ι} (hF : F.Nonempty) {X : ι → Ω → ℝ} (hX : ∀ i ∈ F, AEMeasurable (X i) P) :
    AEMeasurable (fun ω ↦ F.sup' hF (fun i ↦ X i ω)) P := by
  induction hF using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hX i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    have heq : (fun ω ↦ (Finset.cons i s hi).sup' (Finset.cons_nonempty _) (fun j ↦ X j ω)) =
        fun ω ↦ max (X i ω) (s.sup' hs (fun j ↦ X j ω)) := by
      ext ω; exact Finset.sup'_cons _ _
    rw [heq]
    exact (hX i (Finset.mem_cons_self _ _)).sup
      (ih fun j hj ↦ hX j (Finset.mem_cons_of_mem hj))

/-- Integrability of a finite pointwise maximum of integrable real functions. -/
theorem integrable_sup'_of_integrable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Finset ι} (hF : F.Nonempty) {X : ι → Ω → ℝ} (hX : ∀ i ∈ F, Integrable (X i) P) :
    Integrable (fun ω ↦ F.sup' hF (fun i ↦ X i ω)) P := by
  induction hF using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hX i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    have heq : (fun ω ↦ (Finset.cons i s hi).sup' (Finset.cons_nonempty _) (fun j ↦ X j ω)) =
        fun ω ↦ max (X i ω) (s.sup' hs (fun j ↦ X j ω)) := by
      ext ω; exact Finset.sup'_cons _ _
    rw [heq]
    exact (hX i (Finset.mem_cons_self _ _)).sup
      (ih fun j hj ↦ hX j (Finset.mem_cons_of_mem hj))

/-- Passing uniform dyadic-grid expectation upper bounds to `processRunningMax X T`. -/
theorem tendsto_integral_processRunningMax_of_bdd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX_meas : ∀ t ∈ Icc (0 : ℝ≥0) T, AEMeasurable (X t) P)
    (hX0_int : Integrable (X 0) P) (hX0_mean : ∫ ω, X 0 ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    {B : ℝ} (_ : 0 ≤ B)
    (hbdd : ∀ n : ℕ, ∫ ω, (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ X t ω) ∂P ≤ B)
    (hint_n : ∀ n : ℕ,
      Integrable (fun ω ↦ (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ X t ω)) P) :
    Integrable (processRunningMax X T) P ∧
      Tendsto (fun n ↦ ∫ ω, (dyadicGrid T n).sup' (dyadicGrid_nonempty T n)
        (fun t ↦ X t ω) ∂P) atTop (𝓝 (∫ ω, processRunningMax X T ω ∂P)) ∧
      ∫ ω, processRunningMax X T ω ∂P ≤ B := by
  let M_n : ℕ → Ω → ℝ := fun n ω ↦
    (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ X t ω)
  have hM_ae_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M_n n ω) atTop (𝓝 (processRunningMax X T ω)) := by
    filter_upwards [hcont] with ω hω
    exact tendsto_sup'_dyadicGrid_processRunningMax hω
  have hM_meas : AEMeasurable (processRunningMax X T) P :=
    aemeasurable_of_tendsto_metrizable_ae'
      (fun n ↦ aemeasurable_sup' (dyadicGrid_nonempty T n) fun t ht ↦
        hX_meas t (dyadicGrid_subset_Icc n ht)) hM_ae_tend
  have hsub_nn (n : ℕ) (ω : Ω) : 0 ≤ M_n n ω - X 0 ω :=
    sub_nonneg.mpr (Finset.le_sup' (fun t ↦ X t ω) (zero_mem_dyadicGrid T n))
  have hM_sub_nn : ∀ᵐ ω ∂P, 0 ≤ processRunningMax X T ω - X 0 ω := by
    filter_upwards [hcont] with ω hω
    have hK : IsCompact ((fun t ↦ X t ω) '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hω
    exact sub_nonneg.mpr (le_csSup hK.bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have hlin_tend : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (M_n n ω - X 0 ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (processRunningMax X T ω - X 0 ω) ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
    · exact fun n ↦ ((hint_n n).aemeasurable.sub hX0_int.aemeasurable).ennreal_ofReal
    · exact .of_forall fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal
        (sub_le_sub_right (Finset.sup'_mono _ (dyadicGrid_mono hmn) _) _)
    · filter_upwards [hM_ae_tend] with ω hω
      exact (ENNReal.continuous_ofReal.tendsto _).comp (hω.sub_const _)
  have hlin_n (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (M_n n ω - X 0 ω) ∂P =
      ENNReal.ofReal (∫ ω, M_n n ω ∂P) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ M_n n ω - X 0 ω)
        ((hint_n n).sub hX0_int) (.of_forall fun ω ↦ hsub_nn n ω),
      integral_sub (hint_n n) hX0_int, hX0_mean, sub_zero]
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (processRunningMax X T ω - X 0 ω) ∂P ≤ ENNReal.ofReal B :=
    le_of_tendsto hlin_tend (.of_forall fun n ↦ by
      rw [hlin_n n]; exact ENNReal.ofReal_le_ofReal (hbdd n))
  have hsub_int : Integrable (fun ω ↦ processRunningMax X T ω - X 0 ω) P := by
    refine ⟨(hM_meas.sub hX0_int.aemeasurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (fun ω ↦ (‖processRunningMax X T ω - X 0 ω‖ₑ : ℝ≥0∞)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (processRunningMax X T ω - X 0 ω) := by
      filter_upwards [hM_sub_nn] with ω hω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω]
    rw [lintegral_congr_ae heq]
    exact hlin_le.trans_lt ENNReal.ofReal_lt_top
  have hM_int : Integrable (processRunningMax X T) P :=
    (hsub_int.add hX0_int).congr (.of_forall fun ω ↦ sub_add_cancel _ _)
  have htend : Tendsto (fun n ↦ ∫ ω, M_n n ω ∂P) atTop (𝓝 (∫ ω, processRunningMax X T ω ∂P)) :=
    integral_tendsto_of_tendsto_of_monotone hint_n hM_int
      (.of_forall fun ω m n hmn ↦ Finset.sup'_mono _ (dyadicGrid_mono hmn) _) hM_ae_tend
  exact ⟨hM_int, htend, le_of_tendsto htend (.of_forall hbdd)⟩

private lemma exists_net_of_diamCover {T : Type*} {S A : Set T} {d : T → T → ℝ} {r : ℝ}
    (hAne : A.Nonempty) (hAS : A ⊆ S) (hcov : HasFiniteDiamCover S d r) :
    ∃ (R : Finset T) (_ : R.Nonempty) (proj : T → T),
      (R : Set T) ⊆ A ∧ R.card ≤ diamCoveringNumber S d r ∧
      ∀ a ∈ A, proj a ∈ R ∧ d a (proj a) ≤ r := by
  classical
  obtain ⟨C, hC1, hC2⟩ := diamCoveringNumber_spec hcov
  let I : Finset (Fin (diamCoveringNumber S d r)) := Finset.univ.filter fun i ↦ (C i ∩ A).Nonempty
  have hI : I.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAne
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hC1 (hAS ha₀))
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₀, hi, ha₀⟩⟩
  choose rep hrep using fun i : I ↦ (Finset.mem_filter.mp i.2).2
  let R : Finset T := I.attach.image rep
  have hR : R.Nonempty := by
    obtain ⟨i, hi⟩ := hI
    exact ⟨rep ⟨i, hi⟩, Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hRA : (R : Set T) ⊆ A := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact (hrep i).2
  have hcard : R.card ≤ diamCoveringNumber S d r := calc
    R.card ≤ I.attach.card := Finset.card_image_le
    _ = I.card := Finset.card_attach
    _ ≤ (Finset.univ : Finset (Fin (diamCoveringNumber S d r))).card := Finset.card_filter_le _ _
    _ = diamCoveringNumber S d r := Fintype.card_fin _
  let proj : T → T := fun a ↦
    if ha : a ∈ A then
      let i := Classical.choose (mem_iUnion.mp (hC1 (hAS ha)))
      rep ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a,
        Classical.choose_spec (mem_iUnion.mp (hC1 (hAS ha))), ha⟩⟩
    else hR.choose
  refine ⟨R, hR, proj, hRA, hcard, fun a ha ↦ ?_⟩
  dsimp only [proj]
  rw [dite_eq_left ha]
  set i := Classical.choose (mem_iUnion.mp (hC1 (hAS ha)))
  have hi_mem : a ∈ C i := Classical.choose_spec (mem_iUnion.mp (hC1 (hAS ha)))
  let i' : I := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hi_mem, ha⟩⟩
  exact ⟨Finset.mem_image.mpr ⟨i', Finset.mem_attach _ _, rfl⟩,
    hC2 i a ⟨hi_mem, hAS ha⟩ (rep i') ⟨(hrep i').1, hAS (hrep i').2⟩⟩

private def chainAt {T : Type*} (K : ℕ) (proj : ℕ → T → T) (uK : T) (k : ℕ) : T :=
  if _ : k < K then proj k (chainAt K proj uK (k + 1)) else uK
termination_by K - k

private lemma chainAt_self {T : Type*} (K : ℕ) (proj : ℕ → T → T) (uK : T) :
    chainAt K proj uK K = uK := by
  rw [chainAt]; simp

private lemma chainAt_of_lt {T : Type*} {K k : ℕ} (hk : k < K) (proj : ℕ → T → T) (uK : T) :
    chainAt K proj uK k = proj k (chainAt K proj uK (k + 1)) := by
  conv_lhs => rw [chainAt]
  exact dite_eq_left hk

private lemma chainAt_mem {T : Type*} {K : ℕ} {proj : ℕ → T → T} {uK : T}
    {R : ℕ → Finset T} (huK : uK ∈ R K) (hstep : ∀ k < K, ∀ x ∈ R (k + 1), proj k x ∈ R k) :
    ∀ k ≤ K, chainAt K proj uK k ∈ R k := by
  intro k hk
  induction hd : K - k generalizing k with
  | zero =>
    have hkeq : k = K := le_antisymm hk (Nat.sub_eq_zero_iff_le.mp hd)
    subst hkeq; rwa [chainAt_self]
  | succ m ih =>
    have hklt : k < K := lt_of_le_of_ne hk fun h ↦ by simp [h] at hd
    rw [chainAt_of_lt hklt]
    exact hstep k hklt _ (ih (k + 1) hklt (by omega))

/-- Generic backward dyadic chaining engine bounding `E[sup_{t ∈ F} X_t]` by
`4 * ∫_0^{σ/2} Φ(N(ε)) dε`. -/
theorem integral_sup'_le_of_chaining {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set T} {d : T → T → ℝ}
    (hd_nonneg : ∀ s ∈ S, ∀ t ∈ S, 0 ≤ d s t)
    {X : T → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX_int : ∀ t ∈ S, Integrable (X t) P) (hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hX_ae_eq : ∀ s ∈ S, ∀ t ∈ S, d s t = 0 → X s =ᵐ[P] X t)
    (Φ : ℕ → ℝ) (hΦ_nonneg : ∀ n, 0 ≤ Φ n) (hΦ_mono : Monotone Φ)
    (hmax_base : ∀ (R : Finset T) (hR : R.Nonempty), (R : Set T) ⊆ S →
      ∫ ω, R.sup' hR (fun t ↦ X t ω) ∂P ≤ σ * Φ R.card)
    (hmax_step : ∀ (r : ℝ), 0 ≤ r → ∀ (R : Finset T) (hR : R.Nonempty) (proj : T → T),
      (R : Set T) ⊆ S → (∀ x ∈ R, proj x ∈ S ∧ d x (proj x) ≤ r) →
      ∫ ω, R.sup' hR (fun x ↦ X x ω - X (proj x) ω) ∂P ≤ r * Φ R.card)
    (hcov : ∀ ε > 0, HasFiniteDiamCover S d ε)
    (hint : IntervalIntegrable (fun ε ↦ Φ (diamCoveringNumber S d ε)) volume 0 (σ / 2))
    {F : Finset T} (hF : F.Nonempty) (hFS : (F : Set T) ⊆ S) :
    ∫ ω, F.sup' hF (fun t ↦ X t ω) ∂P ≤
      4 * ∫ ε in (0 : ℝ)..(σ / 2), Φ (diamCoveringNumber S d ε) := by
  classical
  have hΦ_cov_nn : ∀ ε, 0 ≤ Φ (diamCoveringNumber S d ε) := fun ε ↦ hΦ_nonneg _
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hsup_le := hmax_base F hF hFS
    rw [zero_mul] at hsup_le
    simpa [intervalIntegral.integral_same] using hsup_le
  · have hS_ne : S.Nonempty := ⟨hF.choose, hFS hF.choose_spec⟩
    by_cases hzero : ∀ x ∈ F, ∀ y ∈ F, d x y = 0
    · have ⟨x₀, hx₀⟩ := hF
      have hae : ∀ᵐ ω ∂P, ∀ x ∈ F, X x ω = X x₀ ω :=
        (ae_ball_iff F.countable_toSet).mpr fun x hx ↦
          hX_ae_eq x (hFS hx) x₀ (hFS hx₀) (hzero x hx x₀ hx₀)
      have hsup_ae : (fun ω ↦ F.sup' hF (fun t ↦ X t ω)) =ᵐ[P] X x₀ := by
        filter_upwards [hae] with ω hω
        obtain ⟨x₁, hx₁, heq⟩ := Finset.exists_mem_eq_sup' hF (fun t ↦ X t ω)
        rw [heq, hω x₁ hx₁]
      rw [integral_congr_ae hsup_ae, hX_mean x₀ (hFS hx₀)]
      exact mul_nonneg zero_le_four (intervalIntegral.integral_nonneg (by positivity)
        fun ε _ ↦ hΦ_cov_nn ε)
    · push Not at hzero
      let Ppos : Finset (T × T) := (F ×ˢ F).filter fun p ↦ 0 < d p.1 p.2
      have hPpos : Ppos.Nonempty := by
        obtain ⟨x, hx, y, hy, hxy⟩ := hzero
        exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩,
          lt_of_le_of_ne (hd_nonneg x (hFS hx) y (hFS hy)) (Ne.symm hxy)⟩⟩
      let δ : ℝ := Ppos.inf' hPpos fun p ↦ d p.1 p.2
      have hδ : 0 < δ := (Finset.lt_inf'_iff hPpos).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
      let r : ℕ → ℝ := fun k ↦ (σ / 2) * (1 / 2 : ℝ) ^ k
      have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp [r]; positivity
      have hr_le_half : ∀ k, r k ≤ σ / 2 := fun k ↦
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      have hr_succ : ∀ k, r (k + 1) ≤ r k := fun k ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.le_succ k)) (by positivity)
      have hr_tend : Tendsto r atTop (𝓝 0) := by
        simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (σ / 2)
      obtain ⟨K, hK_lt⟩ := (hr_tend.eventually (Iio_mem_nhds hδ)).exists
      choose R_S hR_S proj_S hRS_S hcard_S hproj_S using fun k : ℕ ↦
        exists_net_of_diamCover hS_ne Subset.rfl (hcov (r k) (hr_pos k))
      obtain ⟨R_K, hR_K, proj_K, hRK_F, hcard_K, hproj_K⟩ :=
        exists_net_of_diamCover (Finset.coe_nonempty.mpr hF) hFS (hcov (r K) (hr_pos K))
      let R : ℕ → Finset T := fun k ↦ if k = K then R_K else R_S k
      have hR_ne (k : ℕ) : (R k).Nonempty := by
        dsimp only [R]; split_ifs <;> [exact hR_K; exact hR_S k]
      have hR_sub (k : ℕ) : (R k : Set T) ⊆ S := by
        dsimp only [R]; split_ifs; exacts [hRK_F.trans hFS, hRS_S k]
      have hR_card (k : ℕ) : (R k).card ≤ diamCoveringNumber S d (r k) := by
        dsimp only [R]; split_ifs with hk
        · subst hk; exact hcard_K
        · exact hcard_S k
      have hπ_prop (k : ℕ) (hk : k < K) (x : T) (hx : x ∈ R (k + 1)) :
          proj_S k x ∈ R k ∧ d x (proj_S k x) ≤ r k := by
        have hxk := hproj_S k x (hR_sub (k + 1) (Finset.mem_coe.mpr hx))
        dsimp only [R]; rw [ite_eq_right hk.ne]; exact hxk
      have ht_eq : ∀ᵐ ω ∂P, ∀ t ∈ F, X t ω = X (proj_K t) ω :=
        (ae_ball_iff F.countable_toSet).mpr fun t ht ↦ by
          have hmem := hproj_K t ht
          have hmemF : proj_K t ∈ F := Finset.mem_coe.mp (hRK_F hmem.1)
          have hdist0 : d t (proj_K t) = 0 := by
            by_contra hne
            have hpos := lt_of_le_of_ne (hd_nonneg t (hFS ht) _ (hFS hmemF)) (Ne.symm hne)
            have hmem_Ppos : (t, proj_K t) ∈ Ppos :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, hmemF⟩, hpos⟩
            have hδ_le := Finset.inf'_le (fun p ↦ d p.1 p.2) hmem_Ppos
            linarith [hmem.2, hK_lt]
          exact hX_ae_eq t (hFS ht) (proj_K t) (hFS hmemF) hdist0
      have hpt_ae : ∀ᵐ ω ∂P, F.sup' hF (fun t ↦ X t ω) ≤
          (R 0).sup' (hR_ne 0) (fun v ↦ X v ω) + ∑ k ∈ Finset.range K,
            (R (k + 1)).sup' (hR_ne (k + 1)) (fun x ↦ X x ω - X (proj_S k x) ω) := by
        filter_upwards [ht_eq] with ω hω
        refine Finset.sup'_le hF _ fun t ht ↦ ?_
        rw [hω t ht]
        let uK := proj_K t
        have huK : uK ∈ R K := by simpa [R] using (hproj_K t ht).1
        have hchain := chainAt_mem huK fun k hk x hx ↦ (hπ_prop k hk x hx).1
        have htele : X uK ω = X (chainAt K proj_S uK 0) ω + ∑ k ∈ Finset.range K,
            (X (chainAt K proj_S uK (k + 1)) ω - X (proj_S k (chainAt K proj_S uK (k + 1))) ω) := by
          have hsum := Finset.sum_range_sub (fun k ↦ X (chainAt K proj_S uK k) ω) K
          rw [chainAt_self] at hsum
          have hcongr : ∑ k ∈ Finset.range K, (X (chainAt K proj_S uK (k + 1)) ω -
              X (proj_S k (chainAt K proj_S uK (k + 1))) ω) =
              ∑ k ∈ Finset.range K,
                (X (chainAt K proj_S uK (k + 1)) ω - X (chainAt K proj_S uK k) ω) :=
            Finset.sum_congr rfl fun k hk ↦ by rw [chainAt_of_lt (Finset.mem_range.mp hk)]
          linarith
        rw [htele]
        exact add_le_add (Finset.le_sup' (fun v ↦ X v ω) (hchain 0 (Nat.zero_le K)))
          (Finset.sum_le_sum fun k hk ↦ Finset.le_sup' (fun x ↦ X x ω - X (proj_S k x) ω)
            (hchain (k + 1) (Finset.mem_range.mp hk)))
      have hint_F := integrable_sup'_of_integrable hF fun t ht ↦ hX_int t (hFS ht)
      have hint_0 := integrable_sup'_of_integrable (hR_ne 0) fun v hv ↦ hX_int v (hR_sub 0 hv)
      have hint_k (k : ℕ) (hk : k ∈ Finset.range K) :=
        integrable_sup'_of_integrable (hR_ne (k + 1)) fun x hx ↦
          (hX_int x (hR_sub (k + 1) hx)).sub
            (hX_int _ (hR_sub k (hπ_prop k (Finset.mem_range.mp hk) x hx).1))
      have hmono_int : ∫ ω, F.sup' hF (fun t ↦ X t ω) ∂P ≤
          (∫ ω, (R 0).sup' (hR_ne 0) (fun v ↦ X v ω) ∂P) + ∑ k ∈ Finset.range K,
            ∫ ω, (R (k + 1)).sup' (hR_ne (k + 1)) (fun x ↦ X x ω - X (proj_S k x) ω) ∂P := by
        have h1 := integral_mono_ae hint_F
          (hint_0.add (integrable_finsetSum (Finset.range K) hint_k)) hpt_ae
        have hint_k' (k : ℕ) (hk : k ∈ Finset.range K) :
            Integrable (fun ω ↦ (R (k + 1)).sup' (hR_ne (k + 1))
              (fun x ↦ X x ω - X (proj_S k x) ω)) P := hint_k k hk
        have h2 : ∫ ω, ((R 0).sup' (hR_ne 0) (fun v ↦ X v ω) + ∑ k ∈ Finset.range K,
            (R (k + 1)).sup' (hR_ne (k + 1)) (fun x ↦ X x ω - X (proj_S k x) ω)) ∂P =
            (∫ ω, (R 0).sup' (hR_ne 0) (fun v ↦ X v ω) ∂P) + ∑ k ∈ Finset.range K,
              ∫ ω, (R (k + 1)).sup' (hR_ne (k + 1)) (fun x ↦ X x ω - X (proj_S k x) ω) ∂P := by
          rw [integral_add hint_0 (integrable_finsetSum (Finset.range K) hint_k'),
            integral_finsetSum (Finset.range K) hint_k']
        exact h1.trans_eq h2
      have hsub_int (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ σ / 2) :
          IntervalIntegrable (fun ε ↦ Φ (diamCoveringNumber S d ε)) volume a b :=
        hint.mono_set (by
          rw [uIcc_of_le hab, uIcc_of_le (by positivity)]
          exact Icc_subset_Icc ha hb)
      have hconst_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ σ / 2) :
          (b - a) * Φ (diamCoveringNumber S d b) ≤
            ∫ ε in a..b, Φ (diamCoveringNumber S d ε) := by
        have hanti : AntitoneOn (fun ε ↦ Φ (diamCoveringNumber S d ε)) (Icc a b) :=
          fun ε₁ h₁ ε₂ h₂ hle ↦ hΦ_mono (diamCoveringNumber_anti hle (hcov ε₁ (ha.trans_le h₁.1)))
        calc (b - a) * Φ (diamCoveringNumber S d b)
            = ∫ _ε in a..b, Φ (diamCoveringNumber S d b) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ∫ ε in a..b, Φ (diamCoveringNumber S d ε) :=
              intervalIntegral.integral_mono_on hab intervalIntegrable_const
                (hsub_int a b ha.le hab hb) fun ε hε ↦ hanti hε ⟨hab, le_rfl⟩ hε.2
      have hbase_bound : ∫ ω, (R 0).sup' (hR_ne 0) (fun v ↦ X v ω) ∂P ≤
          4 * ∫ ε in r 1..r 0, Φ (diamCoveringNumber S d ε) := by
        have h1 := (hmax_base (R 0) (hR_ne 0) (hR_sub 0)).trans
          (mul_le_mul_of_nonneg_left (hΦ_mono (hR_card 0)) hσ)
        have hc := hconst_le (r 1) (r 0) (hr_pos 1) (hr_succ 0) (hr_le_half 0)
        have hlen : r 0 - r 1 = σ / 4 := by dsimp [r]; ring
        rw [hlen] at hc
        linarith
      have hstep_bound (k : ℕ) (hk : k ∈ Finset.range K) :
          ∫ ω, (R (k + 1)).sup' (hR_ne (k + 1)) (fun x ↦ X x ω - X (proj_S k x) ω) ∂P ≤
            4 * ∫ ε in r (k + 2)..r (k + 1), Φ (diamCoveringNumber S d ε) := by
        have h1 := (hmax_step (r k) (hr_pos k).le (R (k + 1)) (hR_ne (k + 1)) (proj_S k)
          (hR_sub (k + 1)) fun x hx ↦ ⟨hR_sub k (hπ_prop k (Finset.mem_range.mp hk) x hx).1,
            (hπ_prop k (Finset.mem_range.mp hk) x hx).2⟩).trans
          (mul_le_mul_of_nonneg_left (hΦ_mono (hR_card (k + 1))) (hr_pos k).le)
        have hc := hconst_le (r (k + 2)) (r (k + 1)) (hr_pos _) (hr_succ _) (hr_le_half _)
        have hlen : r (k + 1) - r (k + 2) = r k / 4 := by dsimp [r]; ring
        rw [hlen] at hc
        linarith
      have hr_anti : Antitone r := antitone_nat_of_succ_le hr_succ
      have hsum_int_gen (M : ℕ) : ∑ k ∈ Finset.range M,
          ∫ ε in r (k + 2)..r (k + 1), Φ (diamCoveringNumber S d ε) =
            ∫ ε in r (M + 1)..r 1, Φ (diamCoveringNumber S d ε) := by
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, add_comm]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hsub_int _ _ (hr_pos _).le (hr_succ _) (hr_le_half _))
            (hsub_int _ _ (hr_pos _).le (hr_anti (by omega)) (hr_le_half _))
      have hsum_int := hsum_int_gen K
      have htot_int : (∫ ε in r 1..r 0, Φ (diamCoveringNumber S d ε)) +
          ∫ ε in r (K + 1)..r 1, Φ (diamCoveringNumber S d ε) ≤
            ∫ ε in (0 : ℝ)..(σ / 2), Φ (diamCoveringNumber S d ε) := by
        rw [add_comm, intervalIntegral.integral_add_adjacent_intervals
          (hsub_int _ _ (hr_pos _).le (hr_anti (by omega)) (hr_le_half _))
          (hsub_int _ _ (hr_pos _).le (hr_succ 0) (hr_le_half 0))]
        rw [show r 0 = σ / 2 by simp [r]]
        exact intervalIntegral.integral_mono_interval (hr_pos _).le (hr_le_half _) le_rfl
          (.of_forall fun _ ↦ hΦ_cov_nn _) hint
      calc ∫ ω, F.sup' hF (fun t ↦ X t ω) ∂P
          ≤ (∫ ω, (R 0).sup' (hR_ne 0) (fun v ↦ X v ω) ∂P) + ∑ k ∈ Finset.range K,
              ∫ ω, (R (k + 1)).sup' (hR_ne (k + 1)) (fun x ↦ X x ω - X (proj_S k x) ω) ∂P :=
            hmono_int
        _ ≤ 4 * (∫ ε in r 1..r 0, Φ (diamCoveringNumber S d ε)) + 4 * ∑ k ∈ Finset.range K,
              ∫ ε in r (k + 2)..r (k + 1), Φ (diamCoveringNumber S d ε) := by
            rw [Finset.mul_sum]; exact add_le_add hbase_bound (Finset.sum_le_sum hstep_bound)
        _ = 4 * ((∫ ε in r 1..r 0, Φ (diamCoveringNumber S d ε)) +
              ∫ ε in r (K + 1)..r 1, Φ (diamCoveringNumber S d ε)) := by rw [hsum_int]; ring
        _ ≤ 4 * ∫ ε in (0 : ℝ)..(σ / 2), Φ (diamCoveringNumber S d ε) :=
            mul_le_mul_of_nonneg_left htot_int zero_le_four

/-- **Theorem 3 (Sudakov–Dudley inequality on finite index sets, sub-Gaussian form)**:
for any centered `σ²`-sub-Gaussian family `(X_t)_{t ∈ S}` with `((d s t)^2)`-sub-Gaussian
increments, every nonempty finite `F ⊆ S` satisfies
`E[sup_{t ∈ F} X_t] ≤ 4 * √2 * ∫_0^{σ/2} √(log N(ε)) dε`. -/
theorem sudakov_dudley_finset_of_hasSubgaussianMGF {T Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Set T} {d : T → T → ℝ}
    (hd_nonneg : ∀ s ∈ S, ∀ t ∈ S, 0 ≤ d s t) (hd_symm : ∀ s ∈ S, ∀ t ∈ S, d s t = d t s)
    {X : T → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX_sub : ∀ t ∈ S, HasSubgaussianMGF (X t) (σ ^ 2).toNNReal P)
    (hX_inc : ∀ s ∈ S, ∀ t ∈ S,
      HasSubgaussianMGF (fun ω ↦ X t ω - X s ω) ((d s t) ^ 2).toNNReal P)
    (hcov : ∀ ε > 0, HasFiniteDiamCover S d ε)
    (hint : IntervalIntegrable (fun ε ↦ √(Real.log (diamCoveringNumber S d ε : ℝ)))
      volume 0 (σ / 2))
    {F : Finset T} (hF : F.Nonempty) (hFS : (F : Set T) ⊆ S) :
    ∫ ω, F.sup' hF (fun t ↦ X t ω) ∂P ≤
      4 * √2 * ∫ ε in (0 : ℝ)..(σ / 2), √(Real.log (diamCoveringNumber S d ε : ℝ)) := by
  let Φ : ℕ → ℝ := fun n ↦ √(2 * Real.log n)
  have hΦ_mono : Monotone Φ := fun m n hmn ↦ by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.cast_zero, Real.log_zero]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hn)
    · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)
  have hPhi_eq (ε : ℝ) : Φ (diamCoveringNumber S d ε) =
      √2 * √(Real.log (diamCoveringNumber S d ε : ℝ)) :=
    Real.sqrt_mul zero_le_two _
  have hchain := integral_sup'_le_of_chaining hd_nonneg hσ
    (fun t ht ↦ (hX_sub t ht).integrable) (fun t ht ↦ (hX_sub t ht).integral_eq_zero)
    (fun s hs t ht hd0 ↦ by
      have h0 : ((d s t) ^ 2).toNNReal = 0 := by simp [hd0]
      filter_upwards [(h0 ▸ hX_inc s hs t ht).ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
      exact (sub_eq_zero.mp hω).symm)
    Φ (fun _ ↦ Real.sqrt_nonneg _) hΦ_mono
    (fun R hR hRS ↦ by
      have h1 := integral_sup'_le_sqrt_of_hasSubgaussianMGF hR fun t ht ↦ hX_sub t (hRS ht)
      rw [Real.coe_toNNReal _ (sq_nonneg σ),
        show 2 * σ ^ 2 * Real.log R.card = σ ^ 2 * (2 * Real.log R.card) by ring,
        Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ] at h1
      exact h1)
    (fun r hr R hR proj hRS hπ ↦ by
      have h1 := integral_sup'_le_sqrt_of_hasSubgaussianMGF hR fun x hx ↦
        (hX_inc (proj x) (hπ x hx).1 x (hRS hx)).mono (Real.toNNReal_le_toNNReal (by
          rw [hd_symm (proj x) (hπ x hx).1 x (hRS hx)]
          exact pow_le_pow_left₀ (hd_nonneg x (hRS hx) (proj x) (hπ x hx).1) (hπ x hx).2 2))
      rw [Real.coe_toNNReal _ (sq_nonneg r),
        show 2 * r ^ 2 * Real.log R.card = r ^ 2 * (2 * Real.log R.card) by ring,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr] at h1
      exact h1)
    hcov (by simp_rw [hPhi_eq]; exact hint.const_mul √2) hF hFS
  simp_rw [hPhi_eq, intervalIntegral.integral_const_mul] at hchain
  linarith

/-- **Sudakov–Dudley inequality on finite subsets** of a centered Gaussian process. -/
theorem sudakov_dudley_finset {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set T} {X : T → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : IsGaussianProcess X P) (hmean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hvar : ∀ t ∈ S, ∫ ω, (X t ω) ^ 2 ∂P ≤ σ ^ 2)
    (hcov : ∀ ε > 0, HasFiniteDiamCover S (processL2Dist X P) ε)
    (hint : IntervalIntegrable
      (fun ε ↦ √(Real.log (diamCoveringNumber S (processL2Dist X P) ε : ℝ))) volume 0 (σ / 2))
    {F : Finset T} (hF : F.Nonempty) (hFS : (F : Set T) ⊆ S) :
    ∫ ω, F.sup' hF (fun t ↦ X t ω) ∂P ≤
      4 * √2 * ∫ ε in (0 : ℝ)..(σ / 2),
        √(Real.log (diamCoveringNumber S (processL2Dist X P) ε : ℝ)) := by
  have := hX.isProbabilityMeasure
  exact sudakov_dudley_finset_of_hasSubgaussianMGF
    (fun s _ t _ ↦ processL2Dist_nonneg X P s t) (fun s _ t _ ↦ processL2Dist_symm X P s t) hσ
    (fun t ht ↦ (hasSubgaussianMGF_of_centered_hasGaussianLaw
      (hX.hasGaussianLaw_eval t) (hmean t ht)).mono (Real.toNNReal_le_toNNReal (hvar t ht)))
    (fun s hs t ht ↦ hasSubgaussianMGF_sub_of_centered_isGaussianProcess hX
      (hmean s hs) (hmean t ht))
    hcov hint hF hFS

/-- **Sudakov–Dudley inequality on separable continuous Gaussian processes**: for a centered
Gaussian process with a.s. continuous sample paths on `S` and a countable dense subset `D ⊆ S`,
`sup_{t ∈ S} X_t` is integrable and bounded by `4 * √2 * ∫_0^{σ/2} √(log N(ε)) dε`. -/
theorem sudakov_dudley_of_continuousOn {T Ω : Type*} [TopologicalSpace T] [MeasurableSpace Ω]
    {P : Measure Ω} {S D : Set T} (hD_sub : D ⊆ S) (hD_ne : D.Nonempty) (hD_cnt : D.Countable)
    (hD_dense : S ⊆ closure D) {X : T → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : IsGaussianProcess X P) (hmean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hvar : ∀ t ∈ S, ∫ ω, (X t ω) ^ 2 ∂P ≤ σ ^ 2)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) S)
    (hcov : ∀ ε > 0, HasFiniteDiamCover S (processL2Dist X P) ε)
    (hint : IntervalIntegrable
      (fun ε ↦ √(Real.log (diamCoveringNumber S (processL2Dist X P) ε : ℝ))) volume 0 (σ / 2)) :
    Integrable (fun ω ↦ sSup ((fun t ↦ X t ω) '' S)) P ∧
      ∫ ω, sSup ((fun t ↦ X t ω) '' S) ∂P ≤
        4 * √2 * ∫ ε in (0 : ℝ)..(σ / 2),
          √(Real.log (diamCoveringNumber S (processL2Dist X P) ε : ℝ)) := by
  classical
  have := hX.isProbabilityMeasure
  have : Nonempty D := hD_ne.to_subtype
  have : Countable D := hD_cnt.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat D
  let seq : ℕ → T := fun n ↦ (e n).1
  let F : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image seq
  have hF_ne (n : ℕ) : (F n).Nonempty :=
    ⟨seq 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩⟩
  have hF_sub (n : ℕ) : (F n : Set T) ⊆ S := fun t ht ↦ by
    rw [Finset.mem_coe, Finset.mem_image] at ht
    obtain ⟨k, _, rfl⟩ := ht
    exact hD_sub (e k).2
  have hF_mono : Monotone F :=
    fun _ _ hmn ↦ Finset.image_subset_image (Finset.range_mono (by omega))
  let M_n : ℕ → Ω → ℝ := fun n ω ↦ (F n).sup' (hF_ne n) (fun t ↦ X t ω)
  let B : ℝ := 4 * √2 * ∫ ε in (0 : ℝ)..(σ / 2),
    √(Real.log (diamCoveringNumber S (processL2Dist X P) ε : ℝ))
  have hint_n (n : ℕ) : Integrable (M_n n) P := integrable_sup'_of_integrable (hF_ne n)
    fun t _ ↦ (hX.hasGaussianLaw_eval t).integrable
  have hbdd (n : ℕ) : ∫ ω, M_n n ω ∂P ≤ B :=
    sudakov_dudley_finset hσ hX hmean hvar hcov hint (hF_ne n) (hF_sub n)
  let t₀ := seq 0
  have ht₀_S : t₀ ∈ S := hD_sub (e 0).2
  have hX0_int := (hX.hasGaussianLaw_eval t₀).integrable
  have hsub_nn (n : ℕ) (ω : Ω) : 0 ≤ M_n n ω - X t₀ ω := by
    have ht₀_mem : t₀ ∈ F n := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩
    exact sub_nonneg.mpr (Finset.le_sup' (fun t ↦ X t ω) ht₀_mem)
  have hsup_lin : ∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal (M_n n ω - X t₀ ω) ∂P ≤ ENNReal.ofReal B := by
    rw [lintegral_iSup' (f := fun n ω ↦ ENNReal.ofReal (M_n n ω - X t₀ ω))
      (fun n ↦ ((hint_n n).aemeasurable.sub hX0_int.aemeasurable).ennreal_ofReal)
      (.of_forall fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal
        (sub_le_sub_right (Finset.sup'_mono _ (hF_mono hmn) _) _))]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ M_n n ω - X t₀ ω)
        ((hint_n n).sub hX0_int) (.of_forall (hsub_nn n)),
      integral_sub (hint_n n) hX0_int, hmean t₀ ht₀_S, sub_zero]
    exact ENNReal.ofReal_le_ofReal (hbdd n)
  have hae_fin : ∀ᵐ ω ∂P, ⨆ n : ℕ, ENNReal.ofReal (M_n n ω - X t₀ ω) < ∞ :=
    ae_lt_top' (AEMeasurable.iSup fun n ↦
      ((hint_n n).aemeasurable.sub hX0_int.aemeasurable).ennreal_ofReal)
      (hsup_lin.trans_lt ENNReal.ofReal_lt_top).ne
  have hM_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M_n n ω) atTop
      (𝓝 (sSup ((fun t ↦ X t ω) '' S))) := by
    filter_upwards [hae_fin, hcont] with ω hω_fin hω_cont
    have hD_bdd : BddAbove ((fun t ↦ X t ω) '' D) := by
      let C : ℝ := (⨆ n : ℕ, ENNReal.ofReal (M_n n ω - X t₀ ω)).toReal
      refine ⟨C + X t₀ ω, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨n, hn⟩ := he ⟨q, hq⟩
      have hqn : X q ω ≤ M_n n ω := Finset.le_sup' (fun t ↦ X t ω)
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _),
          congrArg Subtype.val hn⟩)
      have hC : M_n n ω - X t₀ ω ≤ C :=
        ENNReal.ofReal_le_iff_le_toReal hω_fin.ne |>.mp
          (le_iSup (fun n ↦ ENNReal.ofReal (M_n n ω - X t₀ ω)) n)
      linarith
    have hS_le (t : T) (ht : t ∈ S) : X t ω ≤ sSup ((fun q ↦ X q ω) '' D) := by
      have : (𝓝[D] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hD_dense ht)
      exact le_of_tendsto ((hω_cont t ht).tendsto.mono_left (nhdsWithin_mono t hD_sub))
        (eventually_nhdsWithin_of_forall fun q hq ↦ le_csSup hD_bdd ⟨q, hq, rfl⟩)
    have hS_bdd : BddAbove ((fun t ↦ X t ω) '' S) :=
      ⟨sSup ((fun q ↦ X q ω) '' D), fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hS_le t ht⟩
    have hs_eq : sSup ((fun t ↦ X t ω) '' S) = sSup ((fun q ↦ X q ω) '' D) :=
      le_antisymm (csSup_le ((hD_ne.mono hD_sub).image _) fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hS_le t ht)
        (csSup_le_csSup hS_bdd (hD_ne.image _) (image_mono hD_sub))
    rw [hs_eq]
    refine tendsto_atTop_isLUB (fun m n hmn ↦ Finset.sup'_mono _ (hF_mono hmn) _) ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      refine Finset.sup'_le (hF_ne n) _ fun t ht ↦ ?_
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
      exact le_csSup hD_bdd ⟨_, (e k).2, rfl⟩
    · intro b hb
      refine csSup_le (hD_ne.image _) ?_
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨n, hn⟩ := he ⟨q, hq⟩
      exact (Finset.le_sup' (fun t ↦ X t ω) (Finset.mem_image.mpr
        ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _), congrArg Subtype.val hn⟩)).trans
        (hb ⟨n, rfl⟩)
  have hM_meas : AEMeasurable (fun ω ↦ sSup ((fun t ↦ X t ω) '' S)) P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (hint_n n).aemeasurable) hM_tend
  have hM_sub_nn : ∀ᵐ ω ∂P, 0 ≤ sSup ((fun t ↦ X t ω) '' S) - X t₀ ω := by
    filter_upwards [hae_fin, hcont] with ω hω_fin hω_cont
    have hD_bdd : BddAbove ((fun t ↦ X t ω) '' D) := by
      let C : ℝ := (⨆ n : ℕ, ENNReal.ofReal (M_n n ω - X t₀ ω)).toReal
      refine ⟨C + X t₀ ω, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨n, hn⟩ := he ⟨q, hq⟩
      have hqn : X q ω ≤ M_n n ω := Finset.le_sup' (fun t ↦ X t ω)
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _),
          congrArg Subtype.val hn⟩)
      linarith [ENNReal.ofReal_le_iff_le_toReal hω_fin.ne |>.mp
        (le_iSup (fun n ↦ ENNReal.ofReal (M_n n ω - X t₀ ω)) n)]
    have hS_bdd : BddAbove ((fun t ↦ X t ω) '' S) := by
      refine ⟨sSup ((fun q ↦ X q ω) '' D), fun _ ⟨t, ht, htx⟩ ↦ ?_⟩
      have : (𝓝[D] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hD_dense ht)
      exact htx ▸ le_of_tendsto ((hω_cont t ht).tendsto.mono_left (nhdsWithin_mono t hD_sub))
        (eventually_nhdsWithin_of_forall fun q hq ↦ le_csSup hD_bdd ⟨q, hq, rfl⟩)
    exact sub_nonneg.mpr (le_csSup hS_bdd ⟨t₀, ht₀_S, rfl⟩)
  have hlin_tend : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (M_n n ω - X t₀ ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (sSup ((fun t ↦ X t ω) '' S) - X t₀ ω) ∂P)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ ((hint_n n).aemeasurable.sub hX0_int.aemeasurable).ennreal_ofReal)
      (.of_forall fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal
        (sub_le_sub_right (Finset.sup'_mono _ (hF_mono hmn) _) _))
      (by filter_upwards [hM_tend] with ω hω
          exact (ENNReal.continuous_ofReal.tendsto _).comp (hω.sub_const _))
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (sSup ((fun t ↦ X t ω) '' S) - X t₀ ω) ∂P ≤
      ENNReal.ofReal B := by
    refine le_of_tendsto hlin_tend (.of_forall fun n ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ M_n n ω - X t₀ ω)
        ((hint_n n).sub hX0_int) (.of_forall (hsub_nn n)),
      integral_sub (hint_n n) hX0_int, hmean t₀ ht₀_S, sub_zero]
    exact ENNReal.ofReal_le_ofReal (hbdd n)
  have hsub_int : Integrable (fun ω ↦ sSup ((fun t ↦ X t ω) '' S) - X t₀ ω) P := by
    refine ⟨(hM_meas.sub hX0_int.aemeasurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (fun ω ↦ (‖sSup ((fun t ↦ X t ω) '' S) - X t₀ ω‖ₑ : ℝ≥0∞)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (sSup ((fun t ↦ X t ω) '' S) - X t₀ ω) := by
      filter_upwards [hM_sub_nn] with ω hω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω]
    rw [lintegral_congr_ae heq]
    exact hlin_le.trans_lt ENNReal.ofReal_lt_top
  have hM_int : Integrable (fun ω ↦ sSup ((fun t ↦ X t ω) '' S)) P :=
    (hsub_int.add hX0_int).congr (.of_forall fun ω ↦ sub_add_cancel _ _)
  have htend_int : Tendsto (fun n ↦ ∫ ω, M_n n ω ∂P) atTop
      (𝓝 (∫ ω, sSup ((fun t ↦ X t ω) '' S) ∂P)) :=
    integral_tendsto_of_tendsto_of_monotone hint_n hM_int
      (.of_forall fun ω m n hmn ↦ Finset.sup'_mono _ (hF_mono hmn) _) hM_tend
  exact ⟨hM_int, le_of_tendsto htend_int (.of_forall hbdd)⟩

/-- **Sudakov–Dudley inequality on `[0, T]`**: for a centered Gaussian process `X` with
almost-surely continuous paths on `[0, T]` and `∀ t ∈ [0, T], E[X_t^2] ≤ σ^2`,
`processRunningMax X T` is integrable and satisfies
`E[sup_{t ∈ [0, T]} X_t] ≤ 4 * √2 * ∫_0^{σ/2} √(log N(ε)) dε`. -/
theorem sudakov_dudley_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    {σ : ℝ} (hσ : 0 ≤ σ) (hvar : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P ≤ σ ^ 2)
    (hint : IntervalIntegrable
      (fun ε ↦ √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist X P) ε : ℝ)))
      volume 0 (σ / 2)) :
    Integrable (processRunningMax X T) P ∧
      ∫ ω, processRunningMax X T ω ∂P ≤
        4 * √2 * ∫ ε in (0 : ℝ)..(σ / 2),
          √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist X P) ε : ℝ)) := by
  have := hX.isProbabilityMeasure
  have hcov : ∀ ε > 0, HasFiniteDiamCover (Icc (0 : ℝ≥0) T) (processL2Dist X P) ε :=
    fun ε hε ↦ hasFiniteDiamCover_Icc_of_ae_continuousOn hX hmean hcont hε
  let B : ℝ := 4 * √2 * ∫ ε in (0 : ℝ)..(σ / 2),
    √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist X P) ε : ℝ))
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (intervalIntegral.integral_nonneg
    (by positivity) fun _ _ ↦ Real.sqrt_nonneg _)
  have h := tendsto_integral_processRunningMax_of_bdd
    (fun t _ ↦ (hX.hasGaussianLaw_eval t).aemeasurable)
    (hX.hasGaussianLaw_eval 0).integrable (hmean 0 ⟨le_rfl, zero_le⟩) hcont hB_nn
    (fun n ↦ sudakov_dudley_finset hσ hX hmean hvar hcov hint (dyadicGrid_nonempty T n)
      (dyadicGrid_subset_Icc n))
    (fun n ↦ integrable_sup'_of_integrable (dyadicGrid_nonempty T n)
      fun t _ ↦ (hX.hasGaussianLaw_eval t).integrable)
  exact ⟨h.1, h.2.2⟩

/-- **Sudakov–Dudley inequality on `[0, T]` with exact `σ_T = √(sup_{t ∈ [0, T]} E[X_t^2])`**. -/
theorem sudakov_dudley_Icc_sSup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    (hint : IntervalIntegrable
      (fun ε ↦ √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist X P) ε : ℝ)))
      volume 0 (√(⨆ t : Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P) / 2)) :
    Integrable (processRunningMax X T) P ∧
      ∫ ω, processRunningMax X T ω ∂P ≤
        4 * √2 * ∫ ε in (0 : ℝ)..(√(⨆ t : Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P) / 2),
          √(Real.log (diamCoveringNumber (Icc (0 : ℝ≥0) T) (processL2Dist X P) ε : ℝ)) := by
  let σSq : ℝ := ⨆ t : Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P
  have hK : IsCompact ((fun t : ℝ≥0 ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' Icc (0 : ℝ≥0) T) :=
    isCompact_Icc.image_of_continuousOn
      (continuousOn_integral_sq_Icc_of_ae_continuousOn hX hmean hcont)
  have hbdd : BddAbove (range fun t : Icc (0 : ℝ≥0) T ↦ ∫ ω, (X t ω) ^ 2 ∂P) := by
    obtain ⟨M, hM⟩ := hK.bddAbove
    exact ⟨M, fun _ ⟨t, ht⟩ ↦ ht ▸ hM ⟨t.1, t.2, rfl⟩⟩
  have hσ_nn : 0 ≤ σSq := le_trans (integral_nonneg fun _ ↦ sq_nonneg _)
    (le_ciSup hbdd ⟨0, ⟨le_rfl, zero_le⟩⟩)
  exact sudakov_dudley_Icc hX hmean hcont (Real.sqrt_nonneg _)
    (fun t ht ↦ by rw [Real.sq_sqrt hσ_nn]; exact le_ciSup hbdd ⟨t, ht⟩) hint

end ChainingAndSudakovDudley

end Papers.arxiv_2408_08240
