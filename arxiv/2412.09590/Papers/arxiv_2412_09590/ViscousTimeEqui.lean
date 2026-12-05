module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590 (v1), https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.TightYoungMeasure
public import Papers.arxiv_2412_09590.FractionalAlignment
public import Papers.arxiv_2412_09590.NonlocalLimit
public import Papers.arxiv_2412_09590.TorusCompactness

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Piecewise-Good Time Sampling and Time-Increment Bounds for Viscous Solutions

This module develops piecewise-good time sampling on $[0, T]$ and establishes
uniform-in-$\varepsilon$ time-increment bounds for smooth spatial pairings of viscous density and
momentum (`arXiv:2412.09590v1`, Section 3):
- almost-everywhere tightness congruence (`isTightMapSeq_congr_ae`) and measurable finite-partition
  good-time sampling (`exists_goodTimeSample_fin`, `aestronglyMeasurable_piecewise_fin`),
- Lipschitz time-increment bound `viscous_density_time_diff_le` for viscous density pairings,
- Hölder-$1/2$ time-increment bound `viscous_momentum_time_diff_le` for viscous momentum pairings
  uniformly in $\varepsilon \in (0, 1]$, all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».isTightMapSeq_congr_ae`: invariance of `IsTightMapSeq` under a.e.
  modification.
- `Papers.«arxiv-2412.09590».exists_goodTimeSample_fin`,
  `Papers.«arxiv-2412.09590».aestronglyMeasurable_piecewise_fin`: measurable good-time step
  approximants on $[0, T]$.
- `Papers.«arxiv-2412.09590».integral_prod_sq_mul_kernel_le`: product $L^2$-density bound against
  $\|\varphi(x) - \varphi(y)\|^2 \kappa_\lambda(x - y)$.
- `Papers.«arxiv-2412.09590».viscous_density_time_diff_le`,
  `Papers.«arxiv-2412.09590».viscous_momentum_time_diff_le`: time-equicontinuity estimates for
  viscous dissipative weak solutions.

## Source correspondence

- `arXiv:2412.09590` (`main.tex`), Section 2
  (`\label{dissipative weak solution}`) and Section 3 (`\eqref{energy bounds}`–
  `\eqref{weak-convergence}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Measurable good-time sampling and interval integral increments -/

lemma int_add_fn {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := hf.add hg

lemma int_sub_fn {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ := hf.sub hg

lemma integral_add_fn' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) := integral_add hf hg

lemma volume_restrict_Ioo_prod_univ {α : Type*} [MeasureSpace α]
    [SFinite (volume : Measure α)] (T : ℝ) :
    (volume : Measure (ℝ × α)).restrict (Ioo 0 T ×ˢ (univ : Set α)) =
      (volume.restrict (Ioo 0 T)).prod volume := by
  change (volume.prod volume).restrict (Ioo 0 T ×ˢ univ) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]

/-- Invariance of `IsTightMapSeq` under almost-everywhere modification of each map. -/
theorem isTightMapSeq_congr_ae {α E : Type*} [MeasurableSpace α] [TopologicalSpace E]
    {μ : Measure α} {u₁ u₂ : ℕ → α → E}
    (hae : ∀ n, u₁ n =ᵐ[μ] u₂ n) (htight : IsTightMapSeq μ u₁) :
    IsTightMapSeq μ u₂ := by
  rw [isTightMapSeq_iff] at htight ⊢
  intro ε hε
  obtain ⟨K, hK, hbound⟩ := htight ε hε
  refine ⟨K, hK, fun n ↦ ?_⟩
  have hdiff : {x | u₂ n x ∉ K} ⊆ {x | u₁ n x ∉ K} ∪ {x | u₁ n x ≠ u₂ n x} := fun x hx ↦ by
    by_cases h12 : u₁ n x = u₂ n x
    · exact Or.inl (show u₁ n x ∉ K by rwa [h12])
    · exact Or.inr h12
  have hnull : μ {x | u₁ n x ≠ u₂ n x} = 0 := ae_iff.mp (hae n)
  calc μ {x | u₂ n x ∉ K}
      ≤ μ ({x | u₁ n x ∉ K} ∪ {x | u₁ n x ≠ u₂ n x}) := measure_mono hdiff
    _ ≤ μ {x | u₁ n x ∉ K} + μ {x | u₁ n x ≠ u₂ n x} := measure_union_le _ _
    _ = μ {x | u₁ n x ∉ K} := by rw [hnull, add_zero]
    _ ≤ ENNReal.ofReal ε := hbound n

lemma ae_mem_of_diff_null {T : ℝ} {G : Set ℝ} (hGnull : volume (Ioo 0 T \ G) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ G := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
  convert hGnull using 2
  ext t; simp [and_comm]

private lemma exists_mem_good_Ioo {G : Set ℝ} {a b T : ℝ}
    (hGnull : volume (Ioo 0 T \ G) = 0) (ha0 : 0 ≤ a) (hab : a < b) (hbT : b ≤ T) :
    ∃ τ ∈ G, a < τ ∧ τ < b := by
  by_contra hall
  push Not at hall
  have hsub : Ioo a b ⊆ Ioo 0 T \ G := fun x hx ↦
    ⟨⟨lt_of_le_of_lt ha0 hx.1, lt_of_lt_of_le hx.2 hbT⟩,
      fun hxG ↦ (hall x hxG hx.1).not_gt hx.2⟩
  have hvol0 : volume (Ioo a b) = 0 := measure_mono_null hsub hGnull
  rw [Real.volume_Ioo] at hvol0
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol0

private noncomputable def goodIdx : (n : ℕ) → ℝ → ℝ → Fin (n + 1)
  | 0, _, _ => 0
  | k + 1, Δ, t => if t ≤ Δ then 0 else (goodIdx k Δ (t - Δ)).succ

private lemma measurable_goodIdx : ∀ (n : ℕ) (Δ : ℝ), Measurable (goodIdx n Δ)
  | 0, _ => measurable_const
  | k + 1, Δ =>
    Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      ((measurable_of_countable Fin.succ).comp
        ((measurable_goodIdx k Δ).comp (measurable_id.sub_const Δ)))

private lemma abs_goodSample_sub_le :
    ∀ (n : ℕ) {Δ : ℝ} (_hΔ : 0 < Δ) {τ : Fin (n + 1) → ℝ}
      (_hlo : ∀ j : Fin (n + 1), (j : ℝ) * Δ < τ j)
      (_hhi : ∀ j : Fin (n + 1), τ j < ((j : ℝ) + 1) * Δ)
      {t : ℝ} (_ht0 : 0 ≤ t) (_ht1 : t ≤ ((n : ℝ) + 1) * Δ),
      |τ (goodIdx n Δ t) - t| ≤ Δ
  | 0, Δ, _, τ, hlo, hhi, t, ht0, ht1 => by
    simp only [goodIdx]
    have h0 := hlo 0
    have h1 := hhi 0
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, one_mul] at h0 h1 ht1
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  | k + 1, Δ, hΔ, τ, hlo, hhi, t, ht0, ht1 => by
    simp only [goodIdx]
    split_ifs with htΔ
    · have h0 := hlo 0
      have h1 := hhi 0
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, one_mul] at h0 h1
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · push Not at htΔ
      let τ' : Fin (k + 1) → ℝ := fun j ↦ τ j.succ - Δ
      have hlo' : ∀ j : Fin (k + 1), (j : ℝ) * Δ < τ' j := fun j ↦ by
        have h := hlo j.succ
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at h
        dsimp only [τ']; linarith
      have hhi' : ∀ j : Fin (k + 1), τ' j < ((j : ℝ) + 1) * Δ := fun j ↦ by
        have h := hhi j.succ
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at h
        dsimp only [τ']; linarith
      have ht1' : t - Δ ≤ ((k : ℝ) + 1) * Δ := by
        push_cast at ht1; linarith
      have hih := abs_goodSample_sub_le k hΔ hlo' hhi' (sub_nonneg.mpr htΔ.le) ht1'
      have heq : τ' (goodIdx k Δ (t - Δ)) - (t - Δ) = τ (goodIdx k Δ (t - Δ)).succ - t := by
        dsimp only [τ']; ring
      rwa [heq] at hih

/-- Finite-partition good-time step sampling on $[0, T]$ with mesh $T / (n + 1)$. -/
theorem exists_goodTimeSample_fin {T : ℝ} (hT : 0 < T) {G : Set ℝ}
    (hGnull : volume (Ioo 0 T \ G) = 0) (n : ℕ) :
    ∃ (idx : ℝ → Fin (n + 1)) (τ : Fin (n + 1) → ℝ),
      Measurable idx ∧ (∀ j, τ j ∈ G) ∧
      ∀ t ∈ Icc 0 T, |τ (idx t) - t| ≤ T / ((n : ℝ) + 1) := by
  set N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  set Δ : ℝ := T / N
  have hΔ_pos : 0 < Δ := div_pos hT hN_pos
  have hex : ∀ j : Fin (n + 1), ∃ τ ∈ G, (j : ℝ) * Δ < τ ∧ τ < ((j : ℝ) + 1) * Δ := fun j ↦ by
    have hj_nat : (j : ℕ) + 1 ≤ n + 1 := Nat.succ_le_of_lt j.isLt
    have hj_lt : (j : ℝ) + 1 ≤ N := by dsimp only [N]; exact_mod_cast hj_nat
    exact exists_mem_good_Ioo hGnull (by positivity) (by linarith)
      ((mul_le_mul_of_nonneg_right hj_lt hΔ_pos.le).trans_eq (mul_div_cancel₀ T hN_pos.ne'))
  choose τ hτG hτ_lo hτ_hi using hex
  refine ⟨goodIdx n Δ, τ, measurable_goodIdx n Δ, hτG, fun t ht ↦ ?_⟩
  have ht1 : t ≤ ((n : ℝ) + 1) * Δ := by
    have hNΔ : ((n : ℝ) + 1) * Δ = T := mul_div_cancel₀ T hN_pos.ne'
    linarith [ht.2]
  exact abs_goodSample_sub_le n hΔ_pos hτ_lo hτ_hi ht.1 ht1

/-- Space-time measurability of a finite piecewise-in-time family `f (idx t) x`. -/
theorem aestronglyMeasurable_piecewise_fin {d M : ℕ} {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {idx : ℝ → Fin M} (hidx : Measurable idx)
    {f : Fin M → PeriodicTorus d → E} (hf : ∀ j, AEStronglyMeasurable (f j) volume) :
    AEStronglyMeasurable (uncurry fun t x ↦ f (idx t) x)
      (volume.restrict (Ioo 0 T ×ˢ univ)) := by
  rw [volume_restrict_Ioo_prod_univ]
  let μ_Q : Measure (ℝ × PeriodicTorus d) := (volume.restrict (Ioo 0 T)).prod volume
  have hsum : ∀ s : Finset (Fin M), AEStronglyMeasurable
      (fun p : ℝ × PeriodicTorus d ↦ ∑ j ∈ s,
        {q : ℝ × PeriodicTorus d | idx q.1 = j}.indicator (fun q ↦ f j q.2) p) μ_Q := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using aestronglyMeasurable_const
    | cons j s hj ih =>
      simp_rw [Finset.sum_cons]
      have hms : MeasurableSet {q : ℝ × PeriodicTorus d | idx q.1 = j} :=
        (hidx (MeasurableSet.singleton j)).preimage measurable_fst
      have hj_m : AEStronglyMeasurable
          ({q : ℝ × PeriodicTorus d | idx q.1 = j}.indicator fun q ↦ f j q.2) μ_Q :=
        (hf j).comp_snd.indicator hms
      exact (hj_m.add ih).congr (Eventually.of_forall fun _ ↦ rfl)
  refine (hsum Finset.univ).congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only [uncurry]
  rw [Finset.sum_eq_single (idx p.1)]
  · simp
  · intro j _ hj; exact indicator_of_notMem (Ne.symm hj) _
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma setIntegral_Ioo_sub_of_le {T : ℝ} {F : ℝ → ℝ}
    (hF_int : IntegrableOn F (Ioo 0 T) volume) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    (∫ t in Ioo 0 b, F t) - (∫ t in Ioo 0 a, F t) = ∫ t in Ioo a b, F t := by
  have hii_0a : IntervalIntegrable F volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha0).mpr
      (hF_int.mono_set (Ioo_subset_Ioo_right (hab.trans hbT)))
  have hii_ab : IntervalIntegrable F volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hF_int.mono_set (Ioo_subset_Ioo ha0 hbT))
  have hadj := intervalIntegral.integral_add_adjacent_intervals hii_0a hii_ab
  rw [intervalIntegral.integral_of_le ha0, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le (ha0.trans hab),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hadj
  linarith

private lemma abs_setIntegral_Ioo_sub_le {T M : ℝ} {F : ℝ → ℝ}
    (hF_int : IntegrableOn F (Ioo 0 T) volume)
    (hF_le : ∀ᵐ t ∂volume.restrict (Ioo 0 T), |F t| ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    |(∫ t in Ioo 0 t₁, F t) - (∫ t in Ioo 0 t₂, F t)| ≤ M * |t₁ - t₂| := by
  have hord : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      |(∫ t in Ioo 0 b, F t) - (∫ t in Ioo 0 a, F t)| ≤ M * (b - a) := by
    intro a b ha hb hab
    rw [setIntegral_Ioo_sub_of_le hF_int ha.1 hab hb.2]
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hab_int : Integrable F (volume.restrict (Ioo a b)) :=
      hF_int.mono_set (Ioo_subset_Ioo ha.1 hb.2)
    have hae_ab : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖F t‖ ≤ M := by
      simpa only [Real.norm_eq_abs] using
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha.1 hb.2) hF_le
    calc |∫ t in Ioo a b, F t|
        ≤ ∫ t in Ioo a b, ‖F t‖ := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ _t in Ioo a b, M :=
          integral_mono_ae hab_int.norm (integrable_const M) hae_ab
      _ = M * (b - a) := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul, mul_comm]
  rcases le_total t₂ t₁ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hord ht₂ ht₁ hle
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hord ht₁ ht₂ hle

/-! ### 2. Time-increment bounds for viscous density and momentum pairings -/

private lemma continuous_torusGrad_of_isC1Torus {d : ℕ} {ψ : PeriodicTorus d → ℝ}
    (hψ : IsC1Torus ψ) : Continuous (torusGrad ψ) := by
  have heq : torusGrad ψ =
      fun x ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j ↦ torusPartDeriv j ψ x) :=
    funext fun x ↦ torusGrad_def ψ x
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_pi fun j ↦ hψ.continuous_torusPartDeriv j)

private lemma continuous_torusDiv_of_isC1Torus {d : ℕ}
    {φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hφ : IsC1Torus φ) :
    Continuous (torusDiv φ) := by
  have heq : torusDiv φ = fun x ↦ ∑ i : Fin d, torusPartDeriv i φ x i :=
    funext fun x ↦ torusDiv_def φ x
  rw [heq]
  refine Finset.induction_on Finset.univ (by simpa using continuous_const) fun i s hi ih ↦ ?_
  simp_rw [Finset.sum_insert hi]
  exact ((EuclideanSpace.proj i).continuous.comp (hφ.continuous_torusPartDeriv i)).add ih

private lemma spaceTimeDt_const_time {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (ψ : PeriodicTorus d → E) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : PeriodicTorus d) :
    spaceTimeDt T (fun _ ↦ ψ) t x = 0 := by
  rw [spaceTimeDt_of_mem_Ioo _ ht, deriv_const]

private lemma isC1SpaceTime_of_isSmoothTorus {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ℝ) {ψ : PeriodicTorus d → E} (hψ : IsSmoothTorus ψ) :
    IsC1SpaceTime T (fun _ ↦ ψ) :=
  isC1SpaceTime_iff.mpr ⟨fun _ y ↦ torusLift ψ y,
    ((isSmoothTorus_iff.mp hψ).of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
      contDiff_snd,
    fun _ m y ↦ torusLift_add_latticePoint ψ y m,
    fun _ _ y ↦ (torusLift_apply ψ y).symm⟩

private lemma hasSmoothSpatialLift_of_isSmoothTorus {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ℝ) {φ : PeriodicTorus d → E} (hφ : IsSmoothTorus φ) :
    HasSmoothSpatialLift T (fun _ ↦ φ) := by
  have hl : ContDiff ℝ (⊤ : ℕ∞) (torusLift φ) := isSmoothTorus_iff.mp hφ
  rw [hasSmoothSpatialLift_iff]
  refine ⟨fun _ y ↦ torusLift φ y,
    (hl.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp contDiff_snd,
    fun _ ↦ hl, fun n ↦ ?_,
    fun _ m y ↦ torusLift_add_latticePoint φ y m,
    fun _ _ y ↦ (torusLift_apply φ y).symm⟩
  exact (hl.continuous_iteratedFDeriv (m := n) (by norm_cast; exact le_top)).comp continuous_snd

/-- Time-Lipschitz bound on smooth spatial pairings of viscous density: for every
$\psi \in C^\infty(\mathbb{T}^d)$ and $t_1, t_2 \in [0, T]$,
$|\int_{\mathbb{T}^d} \varrho(t_1)\psi - \int_{\mathbb{T}^d} \varrho(t_2)\psi|
  \le L_\psi |t_1 - t_2|$. -/
theorem viscous_density_time_diff_le {d : ℕ} {T lam γ ε E₀ : ℝ} {m : ℕ}
    {ρ₀ε : PeriodicTorus d → ℝ} {u₀ε : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {ρ : ℝ → PeriodicTorus d → ℝ} {u : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hT : 0 < T) (hγ : 2 ≤ γ) (hε : 0 < ε) (hE₀ : 0 ≤ E₀)
    (hinit : ∫ x : PeriodicTorus d,
      ((1 / 2 : ℝ) * ρ₀ε x * ‖u₀ε x‖ ^ 2 + pressurePotential γ (ρ₀ε x)) ≤ E₀)
    (hsol : IsViscousDissipativeWeakSol T lam γ ε m ρ₀ε u₀ε ρ u)
    {ψ : PeriodicTorus d → ℝ} (hψ : IsSmoothTorus ψ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    |(∫ x : PeriodicTorus d, ρ t₁ x * ψ x) - (∫ x : PeriodicTorus d, ρ t₂ x * ψ x)| ≤
      (torusC1Norm ψ * ((2 * Real.pi) ^ d + max (γ - 1) 2 * E₀)) * |t₁ - t₂| := by
  obtain ⟨G, _, _, hGnull, hslice, _, _, _, _⟩ :=
    viscous_apriori_bounds hT hγ hε hE₀ hinit hsol
  have hψ_c1 : IsC1Torus ψ := hψ.isC2Torus.isC1Torus
  have hψ_st : IsC1SpaceTime T (fun _ ↦ ψ) := isC1SpaceTime_of_isSmoothTorus T hψ
  let F : ℝ → ℝ := fun t ↦ ∫ x : PeriodicTorus d,
    (ρ t x * spaceTimeDt T (fun _ ↦ ψ) t x + ρ t x * ⟪u t x, torusGrad ψ x⟫)
  have heq1 := hsol.continuity_eq (fun _ ↦ ψ) hψ_st t₁ ht₁
  have heq2 := hsol.continuity_eq (fun _ ↦ ψ) hψ_st t₂ ht₂
  have hdiff : (∫ x : PeriodicTorus d, ρ t₁ x * ψ x) - (∫ x : PeriodicTorus d, ρ t₂ x * ψ x) =
      (∫ t in Ioo 0 t₁, F t) - (∫ t in Ioo 0 t₂, F t) := by
    dsimp only [F] at *; linarith
  set M_m : ℝ := (2 * Real.pi) ^ d + max (γ - 1) 2 * E₀
  have hG_ae := ae_mem_of_diff_null hGnull
  have hF_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      F t = (∫ x : PeriodicTorus d, ⟪ρ t x • u t x, torusGrad ψ x⟫) ∧
        |F t| ≤ torusC1Norm ψ * M_m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hG_ae] with t ht htG
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hmom_int, hmom_le⟩ := hslice t htG
    have hdt : ∀ x, spaceTimeDt T (fun _ ↦ ψ) t x = 0 := spaceTimeDt_const_time ψ ht
    have hFeq : F t = ∫ x : PeriodicTorus d, ⟪ρ t x • u t x, torusGrad ψ x⟫ := by
      dsimp only [F]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hdt x, mul_zero, zero_add, real_inner_smul_left]
    refine ⟨hFeq, ?_⟩
    rw [hFeq]
    calc |∫ x : PeriodicTorus d, ⟪ρ t x • u t x, torusGrad ψ x⟫|
        ≤ ∫ x : PeriodicTorus d, ‖⟪ρ t x • u t x, torusGrad ψ x⟫‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ x : PeriodicTorus d, ‖ρ t x • u t x‖ * torusC1Norm ψ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hmom_int.norm.mul_const _) (Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (norm_torusGrad_le_torusC1Norm hψ_c1 x) (norm_nonneg _))
      _ = (∫ x : PeriodicTorus d, ‖ρ t x • u t x‖) * torusC1Norm ψ := integral_mul_const _ _
      _ ≤ M_m * torusC1Norm ψ := mul_le_mul_of_nonneg_right hmom_le (torusC1Norm_nonneg hψ_c1)
      _ = torusC1Norm ψ * M_m := mul_comm _ _
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Ioo 0 T)) := by
    let μ_Q : Measure (ℝ × PeriodicTorus d) := (volume.restrict (Ioo 0 T)).prod volume
    have hρm : AEStronglyMeasurable (uncurry ρ) μ_Q := by
      dsimp only [μ_Q]; rw [← volume_restrict_Ioo_prod_univ]; exact hsol.ρ_meas
    have hum : AEStronglyMeasurable (uncurry u) μ_Q := by
      dsimp only [μ_Q]; rw [← volume_restrict_Ioo_prod_univ]; exact hsol.u_meas
    have hgm : AEStronglyMeasurable (fun p : ℝ × PeriodicTorus d ↦ torusGrad ψ p.2) μ_Q :=
      ((continuous_torusGrad_of_isC1Torus hψ_c1).comp continuous_snd).aestronglyMeasurable
    have hin := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
      ((continuous_smul.comp_aestronglyMeasurable (hρm.prodMk hum)).prodMk hgm)
    exact hin.integral_prod_right'.congr (hF_ae.mono fun _ h ↦ h.1.symm)
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hF_int : IntegrableOn F (Ioo 0 T) volume :=
    Integrable.of_bound hF_meas (torusC1Norm ψ * M_m)
      (hF_ae.mono fun _ h ↦ by rw [Real.norm_eq_abs]; exact h.2)
  rw [hdiff]
  exact abs_setIntegral_Ioo_sub_le hF_int (hF_ae.mono fun _ h ↦ h.2) ht₁ ht₂

/-- Product $L^2$ density bound against $\|\varphi(x) - \varphi(y)\|^2 \kappa_\lambda(x - y)$ on
$\mathbb{T}^d \times \mathbb{T}^d$. -/
theorem integral_prod_sq_mul_kernel_le {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {ρ_t : PeriodicTorus d → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ_t x) (hρ2_int : Integrable (fun x ↦ ρ_t x ^ 2) volume)
    {M₂ : ℝ} (hρ2_le : ∫ x, ρ_t x ^ 2 ≤ M₂)
    {φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hφ : IsC1Torus φ) :
    Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      ρ_t p.1 * ρ_t p.2 * ‖φ p.1 - φ p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) volume ∧
    (∫ p : PeriodicTorus d × PeriodicTorus d,
      ρ_t p.1 * ρ_t p.2 * ‖φ p.1 - φ p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) ≤
      torusC1Norm φ ^ 2 * M₂ *
        ∫ z : PeriodicTorus d, ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z := by
  set I_k : ℝ := ∫ z : PeriodicTorus d, ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z
  have hIk_nn : 0 ≤ I_k :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (periodicFracKernel_nonneg _ _)
  have hk_int := integrable_norm_sq_mul_periodicFracKernel (d := d) hlam0 hlam1
  let K : PeriodicTorus d × PeriodicTorus d → ℝ :=
    fun p ↦ ‖torusCenteredRep (p.1 - p.2)‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)
  have hK_meas : AEStronglyMeasurable K (volume.prod volume) :=
    (((measurable_torusCenteredRep.norm.pow_const 2).mul
      (measurable_periodicFracKernel lam)).comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hρ_meas : AEStronglyMeasurable ρ_t volume := by
    have heq : ρ_t = fun x ↦ Real.sqrt (ρ_t x ^ 2) :=
      funext fun x ↦ (Real.sqrt_sq (hρ_nn x)).symm
    rw [heq]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hρ2_int.aestronglyMeasurable
  have h1_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ ρ_t p.1 ^ 2 * K p)
      (volume.prod volume) := by
    have hm1 : AEStronglyMeasurable
        (fun p : PeriodicTorus d × PeriodicTorus d ↦ ρ_t p.1 ^ 2 * K p) (volume.prod volume) :=
      continuous_mul.comp_aestronglyMeasurable
        (hρ2_int.aestronglyMeasurable.comp_fst.prodMk hK_meas)
    rw [integrable_prod_iff hm1]
    have hsymm : ∀ x y : PeriodicTorus d, K (x, y) =
        ‖torusCenteredRep (y + -x)‖ ^ 2 * periodicFracKernel lam (y + -x) := fun x y ↦ by
      dsimp only [K]
      rw [← sub_eq_add_neg, ← neg_sub y x, norm_torusCenteredRep_neg, periodicFracKernel_neg]
    refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · simp_rw [hsymm x]; exact (hk_int.comp_add_right (-x)).const_mul (ρ_t x ^ 2)
    · refine (hρ2_int.mul_const I_k).mono' hm1.norm.integral_prod_right'
        (Eventually.of_forall fun x ↦ ?_)
      have hnn : ∀ y, 0 ≤ ρ_t x ^ 2 * K (x, y) := fun y ↦
        mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (periodicFracKernel_nonneg _ _))
      dsimp only; simp_rw [Real.norm_of_nonneg (hnn _)]
      rw [Real.norm_of_nonneg (integral_nonneg hnn), integral_const_mul]
      have hsub : ∫ y, K (x, y) = I_k := by
        simp_rw [hsymm x]
        exact integral_add_right_eq_self
          (fun z : PeriodicTorus d ↦ ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z) (-x)
      rw [hsub]
  have h2_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ ρ_t p.2 ^ 2 * K p)
      (volume.prod volume) := by
    have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure (PeriodicTorus d)))
      (ν := volume)).integrable_comp_of_integrable h1_int
    refine hswap.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply, Prod.fst_swap, K, Prod.snd_swap]
    rw [← neg_sub p.1 p.2, norm_torusCenteredRep_neg, periodicFracKernel_neg]
  have hdom : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      ((1 / 2 : ℝ) * torusC1Norm φ ^ 2) * (ρ_t p.1 ^ 2 * K p + ρ_t p.2 ^ 2 * K p)) volume := by
    rw [Measure.volume_eq_prod]
    exact (int_add_fn h1_int h2_int).const_mul _
  have hm_f : AEStronglyMeasurable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      ρ_t p.1 * ρ_t p.2 * ‖φ p.1 - φ p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) volume := by
    rw [Measure.volume_eq_prod]
    have hm_ρρ := continuous_mul.comp_aestronglyMeasurable
      (hρ_meas.comp_fst.prodMk hρ_meas.comp_snd)
    have hm_φk : AEStronglyMeasurable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        ‖φ p.1 - φ p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) (volume.prod volume) :=
      ((((hφ.continuous.comp continuous_fst).sub
        (hφ.continuous.comp continuous_snd)).norm.pow 2).measurable.mul
        ((measurable_periodicFracKernel lam).comp
          (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    exact (continuous_mul.comp_aestronglyMeasurable (hm_ρρ.prodMk hm_φk)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hpt : ∀ p : PeriodicTorus d × PeriodicTorus d,
      ρ_t p.1 * ρ_t p.2 * ‖φ p.1 - φ p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2) ≤
        ((1 / 2 : ℝ) * torusC1Norm φ ^ 2) * (ρ_t p.1 ^ 2 * K p + ρ_t p.2 ^ 2 * K p) := fun p ↦ by
    have h2ab : ρ_t p.1 * ρ_t p.2 ≤ (1 / 2 : ℝ) * (ρ_t p.1 ^ 2 + ρ_t p.2 ^ 2) := by
      linarith [sq_nonneg (ρ_t p.1 - ρ_t p.2)]
    have hlip := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_isC1Torus hφ p.1 p.2) 2
    have hprod := mul_le_mul h2ab hlip (sq_nonneg _) (by positivity)
    have hm := mul_le_mul_of_nonneg_right hprod (periodicFracKernel_nonneg lam (p.1 - p.2))
    dsimp only [K]; linarith [show (1 / 2 : ℝ) * (ρ_t p.1 ^ 2 + ρ_t p.2 ^ 2) *
        (torusC1Norm φ * ‖torusCenteredRep (p.1 - p.2)‖) ^ 2 *
          periodicFracKernel lam (p.1 - p.2) =
        ((1 / 2 : ℝ) * torusC1Norm φ ^ 2) *
          (ρ_t p.1 ^ 2 * (‖torusCenteredRep (p.1 - p.2)‖ ^ 2 *
              periodicFracKernel lam (p.1 - p.2)) +
            ρ_t p.2 ^ 2 * (‖torusCenteredRep (p.1 - p.2)‖ ^ 2 *
              periodicFracKernel lam (p.1 - p.2))) by ring]
  have hf_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      ρ_t p.1 * ρ_t p.2 * ‖φ p.1 - φ p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)) volume :=
    hdom.mono' hm_f (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hρ_nn _) (hρ_nn _))
        (sq_nonneg _)) (periodicFracKernel_nonneg _ _))]
      exact hpt p)
  refine ⟨hf_int, (integral_mono hf_int hdom hpt).trans ?_⟩
  have hint1 : ∫ p : PeriodicTorus d × PeriodicTorus d, ρ_t p.1 ^ 2 * K p ≤ M₂ * I_k := by
    rw [Measure.volume_eq_prod, integral_prod _ h1_int]
    have hsymm : ∀ x y : PeriodicTorus d, K (x, y) =
        ‖torusCenteredRep (y + -x)‖ ^ 2 * periodicFracKernel lam (y + -x) := fun x y ↦ by
      dsimp only [K]
      rw [← sub_eq_add_neg, ← neg_sub y x, norm_torusCenteredRep_neg, periodicFracKernel_neg]
    have hinner : ∀ x : PeriodicTorus d, ∫ y, ρ_t x ^ 2 * K (x, y) = ρ_t x ^ 2 * I_k := fun x ↦ by
      rw [integral_const_mul]; congr 1; simp_rw [hsymm x]
      exact integral_add_right_eq_self
        (fun z : PeriodicTorus d ↦ ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z) (-x)
    simp_rw [hinner]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hρ2_le hIk_nn
  have hint2 : ∫ p : PeriodicTorus d × PeriodicTorus d, ρ_t p.2 ^ 2 * K p =
      ∫ p : PeriodicTorus d × PeriodicTorus d, ρ_t p.1 ^ 2 * K p := by
    have heq_s : (fun p : PeriodicTorus d × PeriodicTorus d ↦ ρ_t p.2 ^ 2 * K p) =
        (fun p ↦ ρ_t p.1 ^ 2 * K p) ∘ Prod.swap := by
      ext p; dsimp only [Function.comp_apply, Prod.fst_swap, K, Prod.snd_swap]
      rw [← neg_sub p.1 p.2, norm_torusCenteredRep_neg, periodicFracKernel_neg]
    rw [heq_s, Measure.volume_eq_prod, integral_prod _ (by rwa [← heq_s]),
      integral_prod_symm _ h1_int]
    rfl
  rw [integral_const_mul]
  have h1_vol : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ ρ_t p.1 ^ 2 * K p)
      volume := by rwa [Measure.volume_eq_prod]
  have h2_vol : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ ρ_t p.2 ^ 2 * K p)
      volume := by rwa [Measure.volume_eq_prod]
  rw [integral_add_fn' h1_vol h2_vol, hint2]
  have hm := mul_le_mul_of_nonneg_left (add_le_add hint1 hint1)
    (show 0 ≤ (1 / 2 : ℝ) * torusC1Norm φ ^ 2 by positivity)
  linarith [show ((1 / 2 : ℝ) * torusC1Norm φ ^ 2) * (M₂ * I_k + M₂ * I_k) =
    torusC1Norm φ ^ 2 * M₂ * I_k by ring]

lemma abs_torusDiv_le {d : ℕ} {φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hφ : IsC1Torus φ) (x : PeriodicTorus d) :
    |torusDiv φ x| ≤ (d : ℝ) * torusC1Norm φ := by
  rw [torusDiv_def]
  calc |∑ i : Fin d, torusPartDeriv i φ x i|
      ≤ ∑ i : Fin d, |torusPartDeriv i φ x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, torusC1Norm φ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusPartDeriv i φ x) i).trans
          (norm_torusPartDeriv_le_torusC1Norm hφ i x)
    _ = (d : ℝ) * torusC1Norm φ := by simp [nsmul_eq_mul]

private lemma hyperviscous_increment_le {d : ℕ} {T ε E₀ B_lap : ℝ} {m : ℕ}
    {u : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (_hT : 0 < T) (hε : 0 < ε) (hε_le : ε ≤ 1) (hB_lap0 : 0 ≤ B_lap)
    (hφ : IsSmoothTorus φ)
    (hB_φ : ∫ x : PeriodicTorus d, ‖weakIteratedLaplacian m φ x‖ ^ 2 ≤ B_lap)
    (hlap_meas : AEStronglyMeasurable (uncurry fun t x ↦ weakIteratedLaplacian m (u t) x)
      (volume.restrict (Ioo 0 T ×ˢ univ)))
    (hlap_L2 : IntegrableOn (uncurry fun t x ↦ ‖weakIteratedLaplacian m (u t) x‖ ^ 2)
      (Ioo 0 T ×ˢ univ) volume)
    (hlap_T : ε * ∫ p in Ioo 0 T ×ˢ univ, ‖weakIteratedLaplacian m (u p.1) p.2‖ ^ 2 ≤ E₀)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hlt : a < b) :
    ε * |(∫ t in Ioo 0 b, ∫ x : PeriodicTorus d,
            ⟪weakIteratedLaplacian m (u t) x, weakIteratedLaplacian m φ x⟫) -
          (∫ t in Ioo 0 a, ∫ x : PeriodicTorus d,
            ⟪weakIteratedLaplacian m (u t) x, weakIteratedLaplacian m φ x⟫)| ≤
      ((1 / 2 : ℝ) * (E₀ + B_lap)) * Real.sqrt (b - a) := by
  set δ_t : ℝ := b - a
  have hδ_pos : 0 < δ_t := sub_pos.mpr hlt
  set α : ℝ := Real.sqrt δ_t
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hδ_pos
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hlap_prod : Integrable (fun p : ℝ × PeriodicTorus d ↦
      ‖weakIteratedLaplacian m (u p.1) p.2‖ ^ 2)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    rw [← volume_restrict_Ioo_prod_univ]; exact hlap_L2
  have hc_lap_φ : Continuous (weakIteratedLaplacian m φ) := by
    rw [hφ.weakIteratedLaplacian_eq m]
    exact (hφ.iteratedTorusLaplacian m).isC2Torus.isC1Torus.continuous
  have hφ_lap_int : Integrable (fun x : PeriodicTorus d ↦
      ‖weakIteratedLaplacian m φ x‖ ^ 2) volume :=
    (hc_lap_φ.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hin_visc_prod : Integrable (fun p : ℝ × PeriodicTorus d ↦
      ⟪weakIteratedLaplacian m (u p.1) p.2, weakIteratedLaplacian m φ p.2⟫)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    have hm1 : AEStronglyMeasurable (uncurry fun t x ↦ weakIteratedLaplacian m (u t) x)
        ((volume.restrict (Ioo 0 T)).prod volume) := by
      rw [← volume_restrict_Ioo_prod_univ]; exact hlap_meas
    have hm2 : AEStronglyMeasurable (fun p : ℝ × PeriodicTorus d ↦
        weakIteratedLaplacian m φ p.2) ((volume.restrict (Ioo 0 T)).prod volume) :=
      (hc_lap_φ.comp continuous_snd).aestronglyMeasurable
    refine (int_add_fn hlap_prod (hφ_lap_int.comp_snd _)).mono'
      ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable (hm1.prodMk hm2))
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have := abs_real_inner_le_norm (weakIteratedLaplacian m (u p.1) p.2)
      (weakIteratedLaplacian m φ p.2)
    nlinarith [sq_nonneg (‖weakIteratedLaplacian m (u p.1) p.2‖ -
      ‖weakIteratedLaplacian m φ p.2‖)]
  rw [setIntegral_Ioo_sub_of_le hin_visc_prod.integral_prod_left ha.1 hlt.le hb.2]
  have hsub_meas : (volume.restrict (Ioo a b)).prod (volume : Measure (PeriodicTorus d)) ≤
      (volume.restrict (Ioo 0 T)).prod volume :=
    Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo ha.1 hb.2) le_rfl) le_rfl
  have hin_ab := hin_visc_prod.mono_measure hsub_meas
  have hlap_ab := hlap_prod.mono_measure hsub_meas
  have hφ_ab : Integrable (fun p : ℝ × PeriodicTorus d ↦
      ‖weakIteratedLaplacian m φ p.2‖ ^ 2) ((volume.restrict (Ioo a b)).prod volume) :=
    hφ_lap_int.comp_snd _
  rw [← integral_prod _ hin_ab]
  have hdom_v := int_add_fn (hlap_ab.const_mul (α / 2)) (hφ_ab.const_mul (1 / (2 * α)))
  have hab_le : |∫ p, ⟪weakIteratedLaplacian m (u p.1) p.2, weakIteratedLaplacian m φ p.2⟫
      ∂((volume.restrict (Ioo a b)).prod volume)| ≤
      (α / 2) * (∫ p in Ioo 0 T ×ˢ univ, ‖weakIteratedLaplacian m (u p.1) p.2‖ ^ 2) +
        (1 / (2 * α)) * (δ_t * B_lap) := by
    calc |∫ p, ⟪weakIteratedLaplacian m (u p.1) p.2, weakIteratedLaplacian m φ p.2⟫
          ∂((volume.restrict (Ioo a b)).prod volume)|
        ≤ ∫ p, ‖⟪weakIteratedLaplacian m (u p.1) p.2, weakIteratedLaplacian m φ p.2⟫‖
            ∂((volume.restrict (Ioo a b)).prod volume) :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ p, ((α / 2) * ‖weakIteratedLaplacian m (u p.1) p.2‖ ^ 2 +
            (1 / (2 * α)) * ‖weakIteratedLaplacian m φ p.2‖ ^ 2)
            ∂((volume.restrict (Ioo a b)).prod volume) := by
          refine integral_mono hin_ab.norm hdom_v fun p ↦ ?_
          rw [Real.norm_eq_abs, ← sub_nonneg]
          set A := ‖weakIteratedLaplacian m (u p.1) p.2‖
          set B := ‖weakIteratedLaplacian m φ p.2‖
          have hcs := abs_real_inner_le_norm (weakIteratedLaplacian m (u p.1) p.2)
            (weakIteratedLaplacian m φ p.2)
          have hsq : 0 ≤ (α * A - B) ^ 2 / (2 * α) := div_nonneg (sq_nonneg _) (by positivity)
          have hid : (α / 2) * A ^ 2 + (1 / (2 * α)) * B ^ 2 - A * B =
              (α * A - B) ^ 2 / (2 * α) := by field_simp [hα_pos.ne']; ring
          linarith
      _ = (α / 2) * (∫ p, ‖weakIteratedLaplacian m (u p.1) p.2‖ ^ 2
            ∂((volume.restrict (Ioo a b)).prod volume)) +
          (1 / (2 * α)) * (∫ p, ‖weakIteratedLaplacian m φ p.2‖ ^ 2
            ∂((volume.restrict (Ioo a b)).prod volume)) := by
          rw [integral_add_fn' (hlap_ab.const_mul _) (hφ_ab.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (α / 2) * (∫ p in Ioo 0 T ×ˢ univ, ‖weakIteratedLaplacian m (u p.1) p.2‖ ^ 2) +
            (1 / (2 * α)) * (δ_t * B_lap) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (mul_le_mul_of_nonneg_left ?_ (by positivity))
          · rw [volume_restrict_Ioo_prod_univ]
            exact integral_mono_measure hsub_meas (Eventually.of_forall fun _ ↦ sq_nonneg _)
              hlap_prod
          · rw [integral_prod _ hφ_ab]
            calc ∫ _t in Ioo a b, ∫ x, ‖weakIteratedLaplacian m φ x‖ ^ 2
                ≤ ∫ _t in Ioo a b, B_lap :=
                  integral_mono (integrable_const _) (integrable_const _) fun _ ↦ hB_φ
              _ = δ_t * B_lap := by
                  rw [setIntegral_const, Real.volume_real_Ioo_of_le hlt.le, smul_eq_mul]
  have hm_ε := mul_le_mul_of_nonneg_left hab_le hε.le
  have hδ_div : δ_t / α = α := by
    dsimp only [α]; rw [div_eq_iff hα_pos.ne', Real.mul_self_sqrt hδ_pos.le]
  have halg : ε * ((α / 2) *
      (∫ p in Ioo 0 T ×ˢ univ, ‖weakIteratedLaplacian m (u p.1) p.2‖ ^ 2) +
      (1 / (2 * α)) * (δ_t * B_lap)) =
      (α / 2) * (ε * ∫ p in Ioo 0 T ×ˢ univ, ‖weakIteratedLaplacian m (u p.1) p.2‖ ^ 2) +
      (1 / 2 : ℝ) * (ε * B_lap) * (δ_t / α) := by field_simp [hα_pos.ne']
  rw [halg, hδ_div] at hm_ε
  have hεB : ε * B_lap ≤ B_lap := mul_le_of_le_one_left hB_lap0 hε_le
  have h1 := mul_le_mul_of_nonneg_left hlap_T (show 0 ≤ α / 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hεB (show 0 ≤ (1 / 2 : ℝ) by positivity)) hα_pos.le
  dsimp only [α, δ_t] at hm_ε h1 h2 ⊢; linarith

private lemma nonlocal_increment_le {d : ℕ} [NeZero d] {T lam E₀ M₂ : ℝ}
    {ρ : ℝ → PeriodicTorus d → ℝ} {u : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (_hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (_hM₂0 : 0 ≤ M₂)
    (hφ_c1 : IsC1Torus φ)
    (hρ_meas : AEStronglyMeasurable (uncurry ρ) (volume.restrict (Ioo 0 T ×ˢ univ)))
    (hu_meas : AEStronglyMeasurable (uncurry u) (volume.restrict (Ioo 0 T ×ˢ univ)))
    (hρ_nn : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ ρ t x)
    (hnl_diss : IntegrableOn (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      ρ t p.1 * ρ t p.2 * ‖u t p.1 - u t p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2))
      (Ioo 0 T ×ˢ univ) volume)
    (hnl_T : (1 / 2 : ℝ) * ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
      ρ q.1 q.2.1 * ρ q.1 q.2.2 * ‖u q.1 q.2.1 - u q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2) ≤ E₀)
    {G : Set ℝ} (hGsub : G ⊆ Ioo 0 T) (hGnull : volume (Ioo 0 T \ G) = 0)
    (hρ2_G : ∀ t ∈ G, Integrable (fun x ↦ ρ t x ^ 2) volume ∧ ∫ x, ρ t x ^ 2 ≤ M₂)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hlt : a < b) :
    (1 / 2 : ℝ) * |(∫ t in Ioo 0 b, ∫ p : PeriodicTorus d × PeriodicTorus d,
            ρ t p.1 * ρ t p.2 * ⟪u t p.1 - u t p.2, φ p.1 - φ p.2⟫ *
              periodicFracKernel lam (p.1 - p.2)) -
          (∫ t in Ioo 0 a, ∫ p : PeriodicTorus d × PeriodicTorus d,
            ρ t p.1 * ρ t p.2 * ⟪u t p.1 - u t p.2, φ p.1 - φ p.2⟫ *
              periodicFracKernel lam (p.1 - p.2))| ≤
      ((1 / 2 : ℝ) * E₀ + (1 / 4 : ℝ) *
        (torusC1Norm φ ^ 2 * M₂ *
          ∫ z : PeriodicTorus d, ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z)) *
        Real.sqrt (b - a) := by
  set δ_t : ℝ := b - a
  have hδ_pos : 0 < δ_t := sub_pos.mpr hlt
  set α : ℝ := Real.sqrt δ_t
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hδ_pos
  set C_nl : ℝ := torusC1Norm φ ^ 2 * M₂ *
    ∫ z : PeriodicTorus d, ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hG_ae := ae_mem_of_diff_null hGnull
  let μ_P0 : Measure (ℝ × PeriodicTorus d × PeriodicTorus d) :=
    (volume.restrict (Ioo 0 T)).prod volume
  let μ_Pab : Measure (ℝ × PeriodicTorus d × PeriodicTorus d) :=
    (volume.restrict (Ioo a b)).prod volume
  have hsub_P : μ_Pab ≤ μ_P0 :=
    Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo ha.1 hb.2) le_rfl) le_rfl
  have hnl_diss_prod : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ q.1 q.2.1 * ρ q.1 q.2.2 * ‖u q.1 q.2.1 - u q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) μ_P0 := by
    dsimp only [μ_P0]; rw [← volume_restrict_Ioo_prod_univ]; exact hnl_diss
  have hρm : AEStronglyMeasurable (uncurry ρ) ((volume.restrict (Ioo 0 T)).prod volume) := by
    rw [← volume_restrict_Ioo_prod_univ]; exact hρ_meas
  have hum : AEStronglyMeasurable (uncurry u) ((volume.restrict (Ioo 0 T)).prod volume) := by
    rw [← volume_restrict_Ioo_prod_univ]; exact hu_meas
  have qmp1 : QuasiMeasurePreserving
      (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ (q.1, q.2.1)) μ_P0
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    dsimp only [μ_P0]; rw [Measure.volume_eq_prod]
    exact (QuasiMeasurePreserving.id _).prodMap Measure.quasiMeasurePreserving_fst
  have qmp2 : QuasiMeasurePreserving
      (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ (q.1, q.2.2)) μ_P0
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    dsimp only [μ_P0]; rw [Measure.volume_eq_prod]
    exact (QuasiMeasurePreserving.id _).prodMap Measure.quasiMeasurePreserving_snd
  have hm_ρρ := continuous_mul.comp_aestronglyMeasurable
    ((hρm.comp_quasiMeasurePreserving qmp1).prodMk (hρm.comp_quasiMeasurePreserving qmp2))
  have hnl_φ_prod : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ q.1 q.2.1 * ρ q.1 q.2.2 * ‖φ q.2.1 - φ q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) μ_P0 := by
    have hm_φk : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        ‖φ q.2.1 - φ q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2)) μ_P0 :=
      ((((hφ_c1.continuous.comp continuous_snd.fst).sub
        (hφ_c1.continuous.comp continuous_snd.snd)).norm.pow 2).measurable.mul
        ((measurable_periodicFracKernel lam).comp
          (measurable_snd.fst.sub measurable_snd.snd))).aestronglyMeasurable
    have hm_all : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        ρ q.1 q.2.1 * ρ q.1 q.2.2 * ‖φ q.2.1 - φ q.2.2‖ ^ 2 *
          periodicFracKernel lam (q.2.1 - q.2.2)) μ_P0 :=
      (continuous_mul.comp_aestronglyMeasurable (hm_ρρ.prodMk hm_φk)).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Function.comp_apply, uncurry]; ring)
    rw [integrable_prod_iff hm_all]
    refine ⟨hG_ae.mono fun t htG ↦ (integral_prod_sq_mul_kernel_le hlam0 hlam1
      (fun x ↦ hρ_nn t (Ioo_subset_Icc_self (hGsub htG)) x)
      (hρ2_G t htG).1 (hρ2_G t htG).2 hφ_c1).1, ?_⟩
    refine (integrable_const C_nl).mono'
      hm_all.norm.integral_prod_right' (hG_ae.mono fun t htG ↦ ?_)
    have hnn : ∀ p : PeriodicTorus d × PeriodicTorus d,
        0 ≤ ρ t p.1 * ρ t p.2 * ‖φ p.1 - φ p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2) :=
      fun p ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (hρ_nn t (Ioo_subset_Icc_self (hGsub htG)) p.1)
        (hρ_nn t (Ioo_subset_Icc_self (hGsub htG)) p.2)) (sq_nonneg _))
        (periodicFracKernel_nonneg _ _)
    dsimp only; simp_rw [Real.norm_of_nonneg (hnn _)]
    rw [Real.norm_of_nonneg (integral_nonneg hnn)]
    exact (integral_prod_sq_mul_kernel_le hlam0 hlam1
      (fun x ↦ hρ_nn t (Ioo_subset_Icc_self (hGsub htG)) x)
      (hρ2_G t htG).1 (hρ2_G t htG).2 hφ_c1).2
  have hin_nl_prod : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ q.1 q.2.1 * ρ q.1 q.2.2 * ⟪u q.1 q.2.1 - u q.1 q.2.2, φ q.2.1 - φ q.2.2⟫ *
        periodicFracKernel lam (q.2.1 - q.2.2)) μ_P0 := by
    have hm_in := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
      ((continuous_sub.comp_aestronglyMeasurable
        ((hum.comp_quasiMeasurePreserving qmp1).prodMk
          (hum.comp_quasiMeasurePreserving qmp2))).prodMk
        (((hφ_c1.continuous.comp continuous_snd.fst).sub
          (hφ_c1.continuous.comp continuous_snd.snd)).aestronglyMeasurable))
    have hm_k : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        periodicFracKernel lam (q.2.1 - q.2.2)) μ_P0 :=
      ((measurable_periodicFracKernel lam).comp
        (measurable_snd.fst.sub measurable_snd.snd)).aestronglyMeasurable
    have hm_all := continuous_mul.comp_aestronglyMeasurable
      ((continuous_mul.comp_aestronglyMeasurable (hm_ρρ.prodMk hm_in)).prodMk hm_k)
    have hmem_P0 : ∀ᵐ q ∂μ_P0, q.1 ∈ Ioo 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    refine (int_add_fn hnl_diss_prod hnl_φ_prod).mono' hm_all (hmem_P0.mono fun q hq ↦ ?_)
    have hρ_q := mul_nonneg (hρ_nn q.1 (Ioo_subset_Icc_self hq) q.2.1)
      (hρ_nn q.1 (Ioo_subset_Icc_self hq) q.2.2)
    have hk_nn := periodicFracKernel_nonneg lam (q.2.1 - q.2.2)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hρ_q, abs_of_nonneg hk_nn]
    have hcs := abs_real_inner_le_norm (u q.1 q.2.1 - u q.1 q.2.2) (φ q.2.1 - φ q.2.2)
    have h2 : |⟪u q.1 q.2.1 - u q.1 q.2.2, φ q.2.1 - φ q.2.2⟫| ≤
        ‖u q.1 q.2.1 - u q.1 q.2.2‖ ^ 2 + ‖φ q.2.1 - φ q.2.2‖ ^ 2 := by
      nlinarith [sq_nonneg (‖u q.1 q.2.1 - u q.1 q.2.2‖ - ‖φ q.2.1 - φ q.2.2‖)]
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hρ_q) hk_nn
    linarith
  rw [setIntegral_Ioo_sub_of_le hin_nl_prod.integral_prod_left ha.1 hlt.le hb.2]
  have hin_ab := hin_nl_prod.mono_measure hsub_P
  have hdiss_ab := hnl_diss_prod.mono_measure hsub_P
  have hφ_ab := hnl_φ_prod.mono_measure hsub_P
  rw [← integral_prod _ hin_ab]
  have hdom_nl := int_add_fn (hdiss_ab.const_mul (α / 2)) (hφ_ab.const_mul (1 / (2 * α)))
  have hmem_ab : ∀ᵐ q ∂μ_Pab, q.1 ∈ Ioo a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hab_le : |∫ q, ρ q.1 q.2.1 * ρ q.1 q.2.2 *
      ⟪u q.1 q.2.1 - u q.1 q.2.2, φ q.2.1 - φ q.2.2⟫ *
        periodicFracKernel lam (q.2.1 - q.2.2) ∂μ_Pab| ≤
      (α / 2) * (2 * E₀) + (1 / (2 * α)) * (δ_t * C_nl) := by
    calc |∫ q, ρ q.1 q.2.1 * ρ q.1 q.2.2 *
          ⟪u q.1 q.2.1 - u q.1 q.2.2, φ q.2.1 - φ q.2.2⟫ *
            periodicFracKernel lam (q.2.1 - q.2.2) ∂μ_Pab|
        ≤ ∫ q, ‖ρ q.1 q.2.1 * ρ q.1 q.2.2 *
            ⟪u q.1 q.2.1 - u q.1 q.2.2, φ q.2.1 - φ q.2.2⟫ *
              periodicFracKernel lam (q.2.1 - q.2.2)‖ ∂μ_Pab :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ q, ((α / 2) * (ρ q.1 q.2.1 * ρ q.1 q.2.2 *
              ‖u q.1 q.2.1 - u q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2)) +
            (1 / (2 * α)) * (ρ q.1 q.2.1 * ρ q.1 q.2.2 *
              ‖φ q.2.1 - φ q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2))) ∂μ_Pab := by
          refine integral_mono_ae hin_ab.norm hdom_nl (hmem_ab.mono fun q hq ↦ ?_)
          have hqT : q.1 ∈ Icc 0 T := ⟨ha.1.trans hq.1.le, hq.2.le.trans hb.2⟩
          have hρ_q := mul_nonneg (hρ_nn q.1 hqT q.2.1) (hρ_nn q.1 hqT q.2.2)
          have hk_nn := periodicFracKernel_nonneg lam (q.2.1 - q.2.2)
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hρ_q,
            abs_of_nonneg hk_nn]
          set A := ‖u q.1 q.2.1 - u q.1 q.2.2‖
          set B := ‖φ q.2.1 - φ q.2.2‖
          have hcs := abs_real_inner_le_norm (u q.1 q.2.1 - u q.1 q.2.2) (φ q.2.1 - φ q.2.2)
          have hy : A * B ≤ (α / 2) * A ^ 2 + (1 / (2 * α)) * B ^ 2 := by
            rw [← sub_nonneg]
            have hid : (α / 2) * A ^ 2 + (1 / (2 * α)) * B ^ 2 - A * B =
                (α * A - B) ^ 2 / (2 * α) := by field_simp [hα_pos.ne']; ring
            rw [hid]; exact div_nonneg (sq_nonneg _) (by positivity)
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hcs.trans hy) hρ_q) hk_nn
          linarith
      _ = (α / 2) * (∫ q, ρ q.1 q.2.1 * ρ q.1 q.2.2 * ‖u q.1 q.2.1 - u q.1 q.2.2‖ ^ 2 *
            periodicFracKernel lam (q.2.1 - q.2.2) ∂μ_Pab) +
          (1 / (2 * α)) * (∫ q, ρ q.1 q.2.1 * ρ q.1 q.2.2 * ‖φ q.2.1 - φ q.2.2‖ ^ 2 *
            periodicFracKernel lam (q.2.1 - q.2.2) ∂μ_Pab) := by
          rw [integral_add_fn' (hdiss_ab.const_mul _) (hφ_ab.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (α / 2) * (2 * E₀) + (1 / (2 * α)) * (δ_t * C_nl) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (mul_le_mul_of_nonneg_left ?_ (by positivity))
          · have hle_P0 : (∫ q, ρ q.1 q.2.1 * ρ q.1 q.2.2 *
                ‖u q.1 q.2.1 - u q.1 q.2.2‖ ^ 2 *
                  periodicFracKernel lam (q.2.1 - q.2.2) ∂μ_Pab) ≤
                ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
                  ρ q.1 q.2.1 * ρ q.1 q.2.2 * ‖u q.1 q.2.1 - u q.1 q.2.2‖ ^ 2 *
                    periodicFracKernel lam (q.2.1 - q.2.2) := by
              rw [volume_restrict_Ioo_prod_univ]
              exact integral_mono_measure hsub_P (by
                filter_upwards [Measure.quasiMeasurePreserving_fst.ae
                  (ae_restrict_mem measurableSet_Ioo)] with q hq
                exact mul_nonneg (mul_nonneg (mul_nonneg
                  (hρ_nn q.1 (Ioo_subset_Icc_self hq) q.2.1)
                  (hρ_nn q.1 (Ioo_subset_Icc_self hq) q.2.2)) (sq_nonneg _))
                  (periodicFracKernel_nonneg _ _)) hnl_diss_prod
            linarith
          · rw [integral_prod _ hφ_ab]
            have hG_ab := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha.1 hb.2) hG_ae
            calc ∫ t in Ioo a b, ∫ p : PeriodicTorus d × PeriodicTorus d,
                  ρ t p.1 * ρ t p.2 * ‖φ p.1 - φ p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)
                ≤ ∫ _t in Ioo a b, C_nl := by
                  refine integral_mono_ae hφ_ab.integral_prod_left (integrable_const C_nl)
                    (hG_ab.mono fun t htG ↦
                      (integral_prod_sq_mul_kernel_le hlam0 hlam1
                        (fun x ↦ hρ_nn t (Ioo_subset_Icc_self (hGsub htG)) x)
                        (hρ2_G t htG).1 (hρ2_G t htG).2 hφ_c1).2)
              _ = δ_t * C_nl := by
                  rw [setIntegral_const, Real.volume_real_Ioo_of_le hlt.le, smul_eq_mul]
  have hm2 := mul_le_mul_of_nonneg_left hab_le (show 0 ≤ (1 / 2 : ℝ) by positivity)
  have hδ_div : δ_t / α = α := by
    dsimp only [α]; rw [div_eq_iff hα_pos.ne', Real.mul_self_sqrt hδ_pos.le]
  have halg : (1 / 2 : ℝ) * ((α / 2) * (2 * E₀) + (1 / (2 * α)) * (δ_t * C_nl)) =
      (1 / 2 : ℝ) * E₀ * α + (1 / 4 : ℝ) * C_nl * (δ_t / α) := by field_simp [hα_pos.ne']; ring
  rw [halg, hδ_div] at hm2
  dsimp only [α, δ_t, C_nl] at hm2 ⊢; linarith

/-- Hölder-$1/2$ time-increment bound on smooth spatial pairings of viscous momentum uniformly in
$\varepsilon \in (0, 1]$: for every $\varphi \in C^\infty(\mathbb{T}^d; \mathbb{R}^d)$, there exists
$L_\varphi \ge 0$ depending only on $(d, \lambda, \gamma, m, E_0, \varphi)$ such that
$|\int_{\mathbb{T}^d} \varrho(t_1)\langle \mathbf{u}(t_1), \varphi\rangle
  - \int_{\mathbb{T}^d} \varrho(t_2)\langle \mathbf{u}(t_2), \varphi\rangle|
  \le L_\varphi (|t_1 - t_2| + \sqrt{|t_1 - t_2|})$. -/
theorem viscous_momentum_time_diff_le {d : ℕ} [NeZero d] {T lam γ E₀ : ℝ} {m : ℕ}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    {φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hφ : IsSmoothTorus φ) :
    ∃ L ≥ 0, ∀ {ε : ℝ} {ρ₀ε : PeriodicTorus d → ℝ}
      {u₀ε : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
      {ρ : ℝ → PeriodicTorus d → ℝ} {u : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)},
      0 < ε → ε ≤ 1 →
      (∫ x : PeriodicTorus d,
        ((1 / 2 : ℝ) * ρ₀ε x * ‖u₀ε x‖ ^ 2 + pressurePotential γ (ρ₀ε x)) ≤ E₀) →
      IsViscousDissipativeWeakSol T lam γ ε m ρ₀ε u₀ε ρ u →
      ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
        |(∫ x : PeriodicTorus d, ⟪ρ t₁ x • u t₁ x, φ x⟫) -
          (∫ x : PeriodicTorus d, ⟪ρ t₂ x • u t₂ x, φ x⟫)| ≤
          L * (|t₁ - t₂| + Real.sqrt |t₁ - t₂|) := by
  have hγ1 : 0 ≤ γ - 1 := by linarith
  have hφ_c1 : IsC1Torus φ := hφ.isC2Torus.isC1Torus
  have hφ_h2m : IsC1TimeH2mSpace T m (fun _ ↦ φ) :=
    (hasSmoothSpatialLift_of_isSmoothTorus T hφ).isC1TimeH2mSpace hT.le m
  set B_lap : ℝ := ∫ x : PeriodicTorus d, ‖weakIteratedLaplacian m φ x‖ ^ 2
  have hB_lap0 : 0 ≤ B_lap := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_φ : ∫ x : PeriodicTorus d, ‖weakIteratedLaplacian m φ x‖ ^ 2 ≤ B_lap := le_rfl
  set M₂ : ℝ := (2 * Real.pi) ^ d + (γ - 1) * E₀
  have hM₂0 : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  set I_k : ℝ := ∫ z : PeriodicTorus d, ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z
  have hIk0 : 0 ≤ I_k :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (periodicFracKernel_nonneg _ _)
  set C_loc : ℝ := (2 * E₀ + (d : ℝ) * ((γ - 1) * E₀)) * torusC1Norm φ
  set C_nl : ℝ := torusC1Norm φ ^ 2 * M₂ * I_k
  set L : ℝ := C_loc + (1 / 2 : ℝ) * (E₀ + B_lap) + ((1 / 2 : ℝ) * E₀ + (1 / 4 : ℝ) * C_nl)
  have hC_loc0 : 0 ≤ C_loc := mul_nonneg (by positivity) (torusC1Norm_nonneg hφ_c1)
  have hC_nl0 : 0 ≤ C_nl := by dsimp only [C_nl]; positivity
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨L, hL0, fun {ε ρ₀ε u₀ε ρ u} hε hε_le hinit hsol ↦ ?_⟩
  obtain ⟨G, hGsub, _, hGnull, hslice, hlap_T, hnl_T, _, _⟩ :=
    viscous_apriori_bounds hT hγ hε hE₀ hinit hsol
  have hG_ae := ae_mem_of_diff_null hGnull
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let F_loc : ℝ → ℝ := fun t ↦ ∫ x : PeriodicTorus d,
    (ρ t x * ⟪u t x, spaceTimeDt T (fun _ ↦ φ) t x⟫ +
      ρ t x * ⟪torusConvDeriv φ x (u t x), u t x⟫ +
      pressure γ (ρ t x) * torusDiv φ x)
  have hF_loc_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      F_loc t = (∫ x : PeriodicTorus d,
        (ρ t x * ⟪torusConvDeriv φ x (u t x), u t x⟫ + pressure γ (ρ t x) * torusDiv φ x)) ∧
      |F_loc t| ≤ C_loc := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hG_ae] with t ht htG
    obtain ⟨_, _, _, _, hγ_int, hγ_le, _, _, _, _, hk_int, hk_le, _, _, _, _⟩ := hslice t htG
    have hρnn : ∀ x, 0 ≤ ρ t x := fun x ↦ hsol.ρ_nonneg t (Ioo_subset_Icc_self ht) x
    have hdt : ∀ x, spaceTimeDt T (fun _ ↦ φ) t x = 0 := spaceTimeDt_const_time φ ht
    have heq_l : F_loc t = ∫ x : PeriodicTorus d,
        (ρ t x * ⟪torusConvDeriv φ x (u t x), u t x⟫ + pressure γ (ρ t x) * torusDiv φ x) := by
      dsimp only [F_loc]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hdt x, inner_zero_right, mul_zero, zero_add]
    refine ⟨heq_l, ?_⟩
    rw [heq_l]
    have hdom_l := int_add_fn (hk_int.const_mul (torusC1Norm φ))
      (hγ_int.const_mul ((d : ℝ) * torusC1Norm φ))
    calc |∫ x, (ρ t x * ⟪torusConvDeriv φ x (u t x), u t x⟫ +
          pressure γ (ρ t x) * torusDiv φ x)|
        ≤ ∫ x, ‖ρ t x * ⟪torusConvDeriv φ x (u t x), u t x⟫ +
            pressure γ (ρ t x) * torusDiv φ x‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ x, (torusC1Norm φ * (ρ t x * ‖u t x‖ ^ 2) +
            ((d : ℝ) * torusC1Norm φ) * ρ t x ^ γ) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            hdom_l (Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs]
          have hc1 : |ρ t x * ⟪torusConvDeriv φ x (u t x), u t x⟫| ≤
              torusC1Norm φ * (ρ t x * ‖u t x‖ ^ 2) := by
            rw [abs_mul, abs_of_nonneg (hρnn x)]
            have hcs := (abs_real_inner_le_norm (torusConvDeriv φ x (u t x)) (u t x)).trans
              (mul_le_mul_of_nonneg_right (norm_torusConvDeriv_le hφ_c1 x (u t x))
                (norm_nonneg (u t x)))
            exact (mul_le_mul_of_nonneg_left hcs (hρnn x)).trans_eq (by ring)
          have hp1 : |pressure γ (ρ t x) * torusDiv φ x| ≤
              ((d : ℝ) * torusC1Norm φ) * ρ t x ^ γ := by
            rw [abs_mul, pressure_of_nonneg (hρnn x),
              abs_of_nonneg (Real.rpow_nonneg (hρnn x) γ)]
            exact (mul_le_mul_of_nonneg_left (abs_torusDiv_le hφ_c1 x)
              (Real.rpow_nonneg (hρnn x) γ)).trans_eq (mul_comm _ _)
          exact (abs_add_le _ _).trans (add_le_add hc1 hp1)
      _ = torusC1Norm φ * (∫ x, ρ t x * ‖u t x‖ ^ 2) +
            ((d : ℝ) * torusC1Norm φ) * (∫ x, ρ t x ^ γ) := by
          rw [integral_add_fn' (hk_int.const_mul _) (hγ_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ C_loc := by
          have h1 := mul_le_mul_of_nonneg_left hk_le (torusC1Norm_nonneg hφ_c1)
          have h2 := mul_le_mul_of_nonneg_left hγ_le
            (mul_nonneg (Nat.cast_nonneg d) (torusC1Norm_nonneg hφ_c1))
          dsimp only [C_loc]; linarith
  have hF_loc_int : IntegrableOn F_loc (Ioo 0 T) volume := by
    let μ_Q : Measure (ℝ × PeriodicTorus d) := (volume.restrict (Ioo 0 T)).prod volume
    have hρm : AEStronglyMeasurable (uncurry ρ) μ_Q := by
      dsimp only [μ_Q]; rw [← volume_restrict_Ioo_prod_univ]; exact hsol.ρ_meas
    have hum : AEStronglyMeasurable (uncurry u) μ_Q := by
      dsimp only [μ_Q]; rw [← volume_restrict_Ioo_prod_univ]; exact hsol.u_meas
    have hconv_c : Continuous (fun q : PeriodicTorus d × EuclideanSpace ℝ (Fin d) ↦
        torusConvDeriv φ q.1 q.2) := by
      have heq : (fun q : PeriodicTorus d × EuclideanSpace ℝ (Fin d) ↦
          torusConvDeriv φ q.1 q.2) = fun q ↦
          ∑ j : Fin d, q.2 j • torusPartDeriv j φ q.1 :=
        funext fun q ↦ torusConvDeriv_def φ q.1 q.2
      rw [heq]
      refine Finset.induction_on Finset.univ (by simpa using continuous_const) fun j s hj ih ↦ ?_
      simp_rw [Finset.sum_insert hj]
      exact (((EuclideanSpace.proj j).continuous.comp continuous_snd).smul
        ((hφ_c1.continuous_torusPartDeriv j).comp continuous_fst)).add ih
    have hm_c := continuous_mul.comp_aestronglyMeasurable (hρm.prodMk <|
      (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
        ((hconv_c.comp_aestronglyMeasurable
          (measurable_snd.aestronglyMeasurable.prodMk hum)).prodMk hum))
    have hm_p := continuous_mul.comp_aestronglyMeasurable
      (((continuous_pressure (by linarith : 0 ≤ γ)).comp_aestronglyMeasurable hρm).prodMk
        (((continuous_torusDiv_of_isC1Torus hφ_c1).comp continuous_snd).aestronglyMeasurable))
    have hm_sum := continuous_add.comp_aestronglyMeasurable (hm_c.prodMk hm_p)
    exact Integrable.of_bound
      (hm_sum.integral_prod_right'.congr (hF_loc_ae.mono fun _ h ↦ h.1.symm)) C_loc
      (hF_loc_ae.mono fun _ h ↦ by rw [Real.norm_eq_abs]; exact h.2)
  have hord : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      |(∫ x : PeriodicTorus d, ⟪ρ b x • u b x, φ x⟫) -
        (∫ x : PeriodicTorus d, ⟪ρ a x • u a x, φ x⟫)| ≤
        L * ((b - a) + Real.sqrt (b - a)) := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hm_b := hsol.momentum_eq (fun _ ↦ φ) hφ_h2m b hb
      have hm_a := hsol.momentum_eq (fun _ ↦ φ) hφ_h2m a ha
      have hsmul_in : ∀ τ : ℝ, (∫ x : PeriodicTorus d, ⟪ρ τ x • u τ x, φ x⟫) =
          ∫ x : PeriodicTorus d, ρ τ x * ⟪u τ x, φ x⟫ := fun τ ↦
        integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_smul_left _ _ _)
      rw [hsmul_in b, hsmul_in a]
      have hvisc_diff := hyperviscous_increment_le hT hε hε_le hB_lap0 hφ hB_φ hsol.lap_meas
        hsol.lap_L2 hlap_T ha hb hlt
      have hloc_diff : |(∫ t in Ioo 0 b, F_loc t) - (∫ t in Ioo 0 a, F_loc t)| ≤
          C_loc * (b - a) := by
        simpa [abs_of_pos (sub_pos.mpr hlt)] using
          abs_setIntegral_Ioo_sub_le hF_loc_int (hF_loc_ae.mono fun _ h ↦ h.2) hb ha
      have hnl_diff := nonlocal_increment_le hT hlam0 hlam1 hM₂0 hφ_c1 hsol.ρ_meas hsol.u_meas
        hsol.ρ_nonneg hsol.nonlocal_diss_integrable hnl_T hGsub hGnull
        (fun t htG ↦ ⟨(hslice t htG).2.2.2.2.2.2.2.2.1, (hslice t htG).2.2.2.2.2.2.2.2.2.1⟩)
        ha hb hlt
      let I_v := (∫ t in Ioo 0 b, ∫ x, ⟪weakIteratedLaplacian m (u t) x,
          weakIteratedLaplacian m φ x⟫) -
        (∫ t in Ioo 0 a, ∫ x, ⟪weakIteratedLaplacian m (u t) x,
          weakIteratedLaplacian m φ x⟫)
      let I_l := (∫ t in Ioo 0 b, F_loc t) - (∫ t in Ioo 0 a, F_loc t)
      let I_n := (∫ t in Ioo 0 b, ∫ p : PeriodicTorus d × PeriodicTorus d,
          ρ t p.1 * ρ t p.2 * ⟪u t p.1 - u t p.2, φ p.1 - φ p.2⟫ *
            periodicFracKernel lam (p.1 - p.2)) -
        (∫ t in Ioo 0 a, ∫ p : PeriodicTorus d × PeriodicTorus d,
          ρ t p.1 * ρ t p.2 * ⟪u t p.1 - u t p.2, φ p.1 - φ p.2⟫ *
            periodicFracKernel lam (p.1 - p.2))
      have hcomb : (∫ x : PeriodicTorus d, ρ b x * ⟪u b x, φ x⟫) -
          (∫ x : PeriodicTorus d, ρ a x * ⟪u a x, φ x⟫) =
          I_l - (ε * I_v + (1 / 2 : ℝ) * I_n) := by
        dsimp only [I_l, I_v, I_n, F_loc] at *; linarith
      rw [hcomb]
      have htri : |I_l - (ε * I_v + (1 / 2 : ℝ) * I_n)| ≤
          |I_l| + ε * |I_v| + (1 / 2 : ℝ) * |I_n| := by
        have h1 := abs_sub I_l (ε * I_v + (1 / 2 : ℝ) * I_n)
        have h2 := abs_add_le (ε * I_v) ((1 / 2 : ℝ) * I_n)
        rw [abs_mul, abs_of_pos hε, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)] at h2
        linarith
      have hδ_nn : 0 ≤ b - a := (sub_pos.mpr hlt).le
      have hextra1 : 0 ≤ ((1 / 2 : ℝ) * (E₀ + B_lap) +
          ((1 / 2 : ℝ) * E₀ + (1 / 4 : ℝ) * C_nl)) * (b - a) := by positivity
      have hextra2 : 0 ≤ C_loc * Real.sqrt (b - a) := by positivity
      dsimp only [L, C_nl, I_k, M₂, I_l, I_v, I_n] at *
      linarith
  intro t₁ ht₁ t₂ ht₂
  rcases le_total t₂ t₁ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hord ht₂ ht₁ hle
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hord ht₁ ht₂ hle

end Papers.arxiv_2412_09590
