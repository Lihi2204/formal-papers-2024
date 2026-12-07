module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottmar Cronie, "New density/likelihood
   representations for Gibbs models based on generating functionals of point processes",
   arXiv:2406.07075, https://arxiv.org/abs/2406.07075. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07075.GeneratingFunctionals
public import PaperLib.Probability.PointProcess.ContinuumGibbs.GNZ
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperLib.Probability.PointProcess.SpecificEntropy
import Papers.arxiv_2406_07075.PolishPointConfig

/-!
# Papangelou Conditional Intensities, Local Janossy Densities, and Likelihoods

Formalization of Sections 2.1.2, 2.1.3, and 2.2 of Ottmar Cronie,
*New density/likelihood representations for Gibbs models based on generating functionals of point
processes*, arXiv:2406.07075v1, under standard Lean axioms.

## Main declarations

- General Papangelou conditional intensities and GNZ (§2.1.2):
  `Papers.arxiv_2406_07075.SatisfiesGeneralGNZ`,
  `Papers.arxiv_2406_07075.satisfiesGNZ_iff_satisfiesGeneralGNZ`,
  `Papers.arxiv_2406_07075.higherPapangelou`,
  `Papers.arxiv_2406_07075.higherPapangelou_perm_eq`,
  `Papers.arxiv_2406_07075.insertionBoltzmannFactor_cocycle`,
  `Papers.arxiv_2406_07075.productDensity`,
  `Papers.arxiv_2406_07075.intensityFun`,
  `Papers.arxiv_2406_07075.productDensity_one_eq_intensityFun`,
  `satisfiesGeneralGNZ_poissonConfigMeasure_withDensity_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.satisfiesGeneralGNZ_poissonConfigMeasure_withDensity`,
  `Papers.arxiv_2406_07075.satisfiesGeneralGNZ_poissonConfigMeasure_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.satisfiesGeneralGNZ_poissonConfigMeasure`,
  `Papers.arxiv_2406_07075.satisfiesGeneralGNZ_windowPoissonConfigMeasure_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.satisfiesGeneralGNZ_windowPoissonConfigMeasure`,
  `Papers.arxiv_2406_07075.higherPapangelou_const_config`,
  `Papers.arxiv_2406_07075.productDensity_const_config`,
  `Papers.arxiv_2406_07075.IsLocallyStable`,
  `Papers.arxiv_2406_07075.IsAttractive`,
  `Papers.arxiv_2406_07075.IsRepulsive`.
- Local Janossy densities, Poisson-reference densities, and log-(pseudo)likelihood (§2.1.3 & §2.2):
  `Papers.arxiv_2406_07075.configOfTuple`,
  `Papers.arxiv_2406_07075.HasLocalJanossyDensity`,
  `Papers.arxiv_2406_07075.map_window_eq_withDensity_windowPoisson_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.map_window_eq_withDensity_windowPoisson`,
  `Papers.arxiv_2406_07075.map_window_eq_withDensity_windowPoisson_withDensity_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.map_window_eq_withDensity_windowPoisson_withDensity`,
  `Papers.arxiv_2406_07075.hasLocalJanossyDensity_poisson_withDensity_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.hasLocalJanossyDensity_poisson_withDensity`,
  `Papers.arxiv_2406_07075.energyJanossy`,
  `Papers.arxiv_2406_07075.papangelouRatio_energy`,
  `Papers.arxiv_2406_07075.papangelouRatio_energy_real`,
  `Papers.arxiv_2406_07075.logLikelihood`,
  `Papers.arxiv_2406_07075.logPseudolikelihood`,
  `Papers.arxiv_2406_07075.logPseudolikelihood_eq_logLikelihood_poisson`,
  `Papers.arxiv_2406_07075.poissonDensity_unweighted_counterexample_real`,
  `Papers.arxiv_2406_07075.papangelouFinite_unweighted_pi_counterexample_real`,
  `Papers.arxiv_2406_07075.papangelouFinite_without_erase_counterexample_real`, and
  `Papers.arxiv_2406_07075.exists_satisfiesGeneralGNZ_nonempty_real`.

## Source correspondence

- `main.tex` §2.1.2–§2.2 (lines 309–460):
  - §2.1.2: `SatisfiesGeneralGNZ`, `satisfiesGNZ_iff_satisfiesGeneralGNZ`,
    `higherPapangelou`, `higherPapangelou_perm_eq`, `productDensity`, `intensityFun`,
    `IsLocallyStable`, `IsAttractive`, `IsRepulsive`, and the Poisson formulas.
  - §2.1.3: `HasLocalJanossyDensity`,
    `map_window_eq_withDensity_windowPoisson`,
    `map_window_eq_withDensity_windowPoisson_withDensity`, `energyJanossy`,
    `papangelouRatio_energy`.
  - §2.2: `logLikelihood`, `logPseudolikelihood`,
    `logPseudolikelihood_eq_logLikelihood_poisson`.

## Formalization Notes

- In `main.tex` (arXiv:2406.07075v1, §2.1.3, Eq. (2.2), lines 375–378), the density
  $f(\mathbf{x} \mid B)$ with respect to a Poisson process $\Pi$ on $B$ with integrable
  intensity $\pi(u)$ is stated as
  $f(\mathbf{x} \mid B) = j(\mathbf{x} \mid B)\exp\{\int_B \pi(u)\,\mathrm{d}u\}$, omitting the
  Radon–Nikodym product factor $\prod_{x \in \mathbf{x}} \pi(x)^{-1}$ when $\pi \not\equiv 1$
  (and similarly in the first equality of Eq. (2.3), lines 392–399). When $\pi \equiv 1$,
  the formula holds verbatim; we prove the unit-intensity identity, the general $\pi$-intensity
  identity with $\prod_{x \in \mathbf{x}} \pi(x)^{-1}$, and counterexamples on $[0, 1]$ at
  $\pi \equiv 2$.
- In Eq. (2.3) (line 403), the energy-difference expression is written
  $\exp\{-E_\theta(\mathbf{x} \cup \{u\} \mid B) + E_\theta(\mathbf{x} \mid B)\}$ without
  removing $u$ from $\mathbf{x}$ in the second term; when $u \in \mathbf{x}$, that expression
  evaluates identically to $1$. We prove the repaired identity with $\mathbf{x} \setminus \{u\}$
  and supply a counterexample on $[0, 1]$ for a rate-$1/2$ Poisson process.
-/

public section

noncomputable section

open Bornology Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_07075

/-! ### Tuple configurations and private measure helpers -/

section TupleHelpers

/-- Configuration `{t 0, ..., t (m - 1)}` built from a finite tuple `t : Fin m → S`. -/
def configOfTuple {S : Type*} [Bornology S] {m : ℕ} (t : Fin m → S) : PointConfig S :=
  ⟨Set.range t, IsLocallyFiniteSet.of_finite (Set.finite_range t)⟩

/-- Defining equation for `configOfTuple`. -/
theorem configOfTuple_def {S : Type*} [Bornology S] {m : ℕ} (t : Fin m → S) :
    configOfTuple t = ⟨Set.range t, IsLocallyFiniteSet.of_finite (Set.finite_range t)⟩ := (rfl)

/-- Underlying point set of `configOfTuple t`. -/
@[simp, grind =]
theorem pts_configOfTuple {S : Type*} [Bornology S] {m : ℕ} (t : Fin m → S) :
    (configOfTuple t).pts = Set.range t := (rfl)

/-- `configOfTuple` on a `0`-tuple gives `PointConfig.empty`. -/
@[simp, grind =]
theorem configOfTuple_zero {S : Type*} [Bornology S] (t : Fin 0 → S) :
    configOfTuple t = PointConfig.empty := by ext x; simp [Set.range_eq_empty]

/-- If `t ∈ distinctTuples m B`, restricting `configOfTuple t` to `B` leaves it unchanged. -/
theorem configOfTuple_window_of_subset {S : Type*} [Bornology S] {B : Set S} {m : ℕ}
    {t : Fin m → S} (ht : t ∈ distinctTuples m B) :
    (configOfTuple t).window B = configOfTuple t := by
  ext x; simp only [PointConfig.pts_window, pts_configOfTuple, mem_inter_iff,
    and_iff_left_iff_imp]
  exact fun hx ↦ (mem_distinctTuples_iff.mp ht).2 hx

/-- Measurability of `configOfTuple : (Fin m → S) → PointConfig S`. -/
theorem measurable_configOfTuple {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] :
    ∀ m : ℕ, Measurable (configOfTuple : (Fin m → S) → PointConfig S)
  | 0 => by
    convert (measurable_const (a := (PointConfig.empty : PointConfig S))) using 1
    exact funext configOfTuple_zero
  | m + 1 => by
    have hinit : Measurable (Fin.init : (Fin (m + 1) → S) → Fin m → S) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
    convert measurable_insertPt_pair_of_secondCountable.comp
      ((measurable_pi_apply (Fin.last m)).prodMk
        ((measurable_configOfTuple m).comp hinit)) using 1
    ext u y; have hrange : range u = insert (u (Fin.last m)) (range (Fin.init u)) := by
      conv_lhs => rw [← Fin.snoc_init_self u]; exact Fin.range_snoc _ _
    simp [pts_configOfTuple, hrange]

/-- Measurability of `distinctTuples m B` for any measurable set `B ⊆ S`. -/
theorem measurableSet_distinctTuples {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] (m : ℕ) {B : Set S} (hB : MeasurableSet B) :
    MeasurableSet (distinctTuples m B) := by
  have heq : distinctTuples m B =
      (⋂ i : Fin m, ⋂ j : Fin m, {t : Fin m → S | i ≠ j → t i ≠ t j}) ∩
        (⋂ i : Fin m, {t : Fin m → S | t i ∈ B}) := by
    ext t
    simp only [mem_distinctTuples_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      range_subset_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j hij h ↦ hij (h1 h), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i j h ↦ by_contra fun hij ↦ h1 i j hij h, h2⟩⟩
  rw [heq]; exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.imp
    (.const (i ≠ j)) (measurableSet_eq_fun (measurable_pi_apply i)
      (measurable_pi_apply j)).compl).inter (MeasurableSet.iInter fun i ↦ measurable_pi_apply i hB)

/-- Measurability of `{η : PointConfig S | η.pts ⊆ B}` for measurable `B ⊆ S`. -/
theorem measurableSet_pts_subset {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {B : Set S} (hBm : MeasurableSet B) :
    MeasurableSet {η : PointConfig S | η.pts ⊆ B} := by
  rw [show {η : PointConfig S | η.pts ⊆ B} = {η : PointConfig S | η.pts ∩ Bᶜ = ∅} by
    ext η; simp [subset_def, eq_empty_iff_forall_notMem]]
  exact measurableSet_pts_inter_eq_empty hBm.compl

private noncomputable def equivRange {S : Type*} {m : ℕ} {t : Fin m → S}
    (ht : Function.Injective t) : Fin m ≃ Set.range t where
  toFun i := ⟨t i, ⟨i, rfl⟩⟩
  invFun x := x.2.choose
  left_inv i := ht (Exists.choose_spec (⟨i, rfl⟩ : t i ∈ Set.range t))
  right_inv x := Subtype.ext x.2.choose_spec

private lemma measurable_snoc_pair {α S : Type*} [MeasurableSpace α] [MeasurableSpace S]
    {m : ℕ} {u : α → Fin m → S} {v : α → S} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a : α ↦ Fin.snoc (α := fun _ ↦ S) (u a) (v a) := by
  refine Measurable.of_eval fun j ↦ ?_; rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · convert (measurable_pi_apply i).comp hu using 1; ext a; simp
  · convert hv using 1; ext a; simp

private lemma measurable_init_fst {S α : Type*} [MeasurableSpace S] [MeasurableSpace α] (m : ℕ) :
    Measurable fun p : (Fin (m + 1) → S) × α ↦ Fin.init p.1 :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst

/-- Joint measurability of `(t, ω) ↦ ω.union (configOfTuple t)`. -/
theorem measurable_union_configOfTuple {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] (m : ℕ) :
    Measurable fun p : (Fin m → S) × PointConfig S ↦ p.2.union (configOfTuple p.1) := by
  induction m with
  | zero =>
    convert (measurable_snd : Measurable (Prod.snd : (Fin 0 → S) × PointConfig S → _)) using 1
    ext ⟨u, ω⟩ y; simp
  | succ m ih =>
    convert measurable_insertPt_pair_of_secondCountable.comp
      (((measurable_pi_apply (Fin.last m)).comp measurable_fst).prodMk
        (ih.comp ((measurable_init_fst m).prodMk measurable_snd))) using 1
    ext ⟨u, ω⟩ y; have hrange : range u = insert (u (Fin.last m)) (range (Fin.init u)) := by
      conv_lhs => rw [← Fin.snoc_init_self u]; exact Fin.range_snoc _ _
    simp [pts_configOfTuple, hrange]

private lemma nullSingletonClass_withDensity {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (ν : Measure S) [NullSingletonClass ν] (ρ : S → ℝ≥0∞) :
    NullSingletonClass (ν.withDensity ρ) :=
  ⟨fun x ↦ by rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
    measure_singleton, zero_smul, lintegral_zero_measure]⟩

private lemma nullSingletonClass_restrict {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [NullSingletonClass ν] (B : Set S) : NullSingletonClass (ν.restrict B) :=
  ⟨fun x ↦ le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton x).le) bot_le⟩

private lemma windowPoissonConfigMeasure_congr {S : Type*} [TopologicalSpace S] [Bornology S]
    [MeasurableSpace S] (z : ℝ≥0) {ν₁ ν₂ : Measure S} [SigmaFinite ν₁] [SigmaFinite ν₂]
    (h : ν₁ = ν₂) (B : Set S) :
    windowPoissonConfigMeasure z ν₁ B = windowPoissonConfigMeasure z ν₂ B := by subst h; rfl

private lemma windowPoissonConfigMeasure_one_smul {S : Type*} [TopologicalSpace S] [Bornology S]
    [MeasurableSpace S] {ν₁ ν₂ : Measure S} [SigmaFinite ν₁] [SigmaFinite ν₂] (z : ℝ≥0)
    (h : ν₁ = z • ν₂) {B : Set S} (hB : MeasurableSet B) :
    windowPoissonConfigMeasure 1 ν₁ B = windowPoissonConfigMeasure z ν₂ B := by
  have h1 : (1 : ℝ≥0) • ν₁ = z • ν₂ := by rw [one_smul, h]
  rw [windowPoissonConfigMeasure_of_measurableSet 1 ν₁ hB,
    windowPoissonConfigMeasure_of_measurableSet z ν₂ hB,
    poissonConfigMeasure_def, poissonConfigMeasure_def, Measure.poissonLaw_congr h1]

private lemma tsum_inter_eq_indicator {S : Type*} (A B : Set S) (f : S → ℝ≥0∞) :
    (∑' x : ↑(A ∩ B), f x.1) = ∑' x : A, B.indicator f x.1 := by
  rw [tsum_subtype (A ∩ B) f, tsum_subtype A (B.indicator f)]
  exact tsum_congr fun x ↦ by by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

private lemma tsum_one_distinctTuples_of_ncard {S : Type*} [Bornology S] :
    ∀ (m : ℕ) {A : Set S}, A.Finite → A.ncard = m →
      (∑' _ : distinctTuples m A, (1 : ℝ≥0∞)) = (m.factorial : ℝ≥0∞)
  | 0, _, _, _ => by
    rw [tsum_eq_single ⟨Fin.elim0, by simp [distinctTuples_zero]⟩ fun _ hu ↦
      False.elim (hu (Subtype.ext (funext fun i ↦ Fin.elim0 i)))]; simp
  | m + 1, A, hfin, hcard => by
    let ω : PointConfig S := ⟨A, IsLocallyFiniteSet.of_finite hfin⟩
    have hinner (y : ω.pts) :
        (∑' _ : distinctTuples m (ω.erasePt y.1).pts, (1 : ℝ≥0∞)) = (m.factorial : ℝ≥0∞) := by
      rw [show (ω.erasePt y.1).pts = A \ {y.1} from PointConfig.pts_erasePt y.1 ω]
      exact tsum_one_distinctTuples_of_ncard m hfin.sdiff
        (by rw [Set.ncard_sdiff_singleton_of_mem y.2, hcard]; simp)
    rw [show (∑' _ : distinctTuples (m + 1) A, (1 : ℝ≥0∞)) =
        ∑' _ : distinctTuples (m + 1) ω.pts, (1 : ℝ≥0∞) from rfl,
      tsum_distinctTuples_succ_eq (m := m) ω (fun _ _ ↦ (1 : ℝ≥0∞))]
    simp_rw [hinner]
    rw [show (∑' _ : ω.pts, (m.factorial : ℝ≥0∞)) = ∑' _ : A, (m.factorial : ℝ≥0∞) * 1 from
        tsum_congr fun _ ↦ (mul_one _).symm, ENNReal.tsum_mul_left, ENNReal.tsum_set_one,
      ← hfin.cast_ncard_eq, hcard, ENat.toENNReal_coe, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma range_eq_of_mem_distinctTuples_of_ncard {S : Type*} {m : ℕ} {A : Set S}
    (hfin : A.Finite) (hcard : A.ncard = m) {t : Fin m → S} (ht : t ∈ distinctTuples m A) :
    Set.range t = A :=
  Set.eq_of_subset_of_ncard_le (mem_distinctTuples_iff.mp ht).2 (by
    rw [hcard, ← image_univ, Set.ncard_image_of_injective univ (mem_distinctTuples_iff.mp ht).1,
      Set.ncard_univ, Nat.card_fin]) hfin

/-- Decomposition of `{η | (η.pts ∩ B).ncard = m}.indicator G ω` as an `m!`-normalized sum over
distinct `m`-tuples in `ω.pts`. -/
theorem tsum_distinctTuples_ncard_indicator_window {S : Type*} [Bornology S] {B : Set S}
    (hBb : IsBounded B) (m : ℕ) {G : PointConfig S → ℝ≥0∞}
    (hG_win : ∀ ω, G (ω.window B) = G ω) (ω : PointConfig S) :
    (∑' t : distinctTuples m ω.pts,
        ((m.factorial : ℝ≥0∞)⁻¹ * (distinctTuples m B).indicator 1 t.1 *
          {η : PointConfig S | η.pts ∩ B = ∅}.indicator 1 (ω.eraseSet (range t.1)) *
          G (configOfTuple t.1))) =
      {η : PointConfig S | (η.pts ∩ B).ncard = m}.indicator G ω := by
  let E : Set (PointConfig S) := {γ : PointConfig S | γ.pts ∩ B = ∅}
  have hfin : (ω.pts ∩ B).Finite := ω.finite_inter hBb
  by_cases hcard : (ω.pts ∩ B).ncard = m
  · rw [indicator_of_mem (show ω ∈ {η : PointConfig S | (η.pts ∩ B).ncard = m} from hcard)]
    let D_B : Set (Fin m → S) := distinctTuples m (ω.pts ∩ B)
    rw [tsum_subtype (distinctTuples m ω.pts) (fun t ↦ (m.factorial : ℝ≥0∞)⁻¹ *
      (distinctTuples m B).indicator 1 t * E.indicator 1 (ω.eraseSet (range t)) *
        G (configOfTuple t))]
    have hterm (t : Fin m → S) : (distinctTuples m ω.pts).indicator (fun t ↦
        (m.factorial : ℝ≥0∞)⁻¹ * (distinctTuples m B).indicator 1 t *
          E.indicator 1 (ω.eraseSet (range t)) * G (configOfTuple t)) t =
        D_B.indicator (fun _ ↦ (m.factorial : ℝ≥0∞)⁻¹ * G ω) t := by
      by_cases ht : t ∈ D_B
      · have hreq : range t = ω.pts ∩ B := range_eq_of_mem_distinctTuples_of_ncard hfin hcard ht
        have her_mem : ω.eraseSet (range t) ∈ E := by
          change (ω.eraseSet (range t)).pts ∩ B = ∅; rw [PointConfig.pts_eraseSet, hreq]; ext; simp
        have hwin_eq : (configOfTuple t).window B = ω.window B := by
          ext x; simp only [PointConfig.pts_window, pts_configOfTuple, hreq, mem_inter_iff]; tauto
        rw [indicator_of_mem (distinctTuples_mono m inter_subset_left ht), indicator_of_mem ht,
          indicator_of_mem (mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp ht).1,
            (mem_distinctTuples_iff.mp ht).2.trans inter_subset_right⟩),
          indicator_of_mem her_mem, ← hG_win (configOfTuple t), hwin_eq, hG_win ω]; simp
      · rw [indicator_of_notMem ht]; by_cases htw : t ∈ distinctTuples m ω.pts
        · have htl : t ∉ distinctTuples m B := fun h ↦ ht <| mem_distinctTuples_iff.mpr
            ⟨(mem_distinctTuples_iff.mp htw).1,
              subset_inter (mem_distinctTuples_iff.mp htw).2 (mem_distinctTuples_iff.mp h).2⟩
          simp [indicator_of_mem htw, indicator_of_notMem htl]
        · rw [indicator_of_notMem htw]
    simp_rw [hterm]
    rw [← tsum_subtype D_B (fun _ ↦ (m.factorial : ℝ≥0∞)⁻¹ * G ω),
      ← mul_one ((m.factorial : ℝ≥0∞)⁻¹ * G ω), ENNReal.tsum_mul_left,
      show (∑' _ : D_B, (1 : ℝ≥0∞)) = (m.factorial : ℝ≥0∞) from
        tsum_one_distinctTuples_of_ncard m hfin hcard,
      mul_comm ((m.factorial : ℝ≥0∞)⁻¹ * G ω), ← mul_assoc, ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (ENNReal.natCast_ne_top _), one_mul]
  · rw [indicator_of_notMem (show ω ∉ {η : PointConfig S | (η.pts ∩ B).ncard = m} from hcard)]
    refine tsum_eq_zero_iff.mpr fun t ↦ ?_; by_cases htl : t.1 ∈ distinctTuples m B
    · by_cases her : ω.eraseSet (range t.1) ∈ E
      · exfalso; apply hcard
        have ht' := mem_distinctTuples_iff.mp t.2; have htl' := mem_distinctTuples_iff.mp htl
        have her' : (ω.pts \ range t.1) ∩ B = ∅ := by simpa [E, PointConfig.pts_eraseSet] using her
        have hsub2 : ω.pts ∩ B ⊆ range t.1 := fun x ⟨hxω, hxB⟩ ↦ by_contra fun hxr ↦
          (eq_empty_iff_forall_notMem.mp her' x) ⟨⟨hxω, hxr⟩, hxB⟩
        rw [← Subset.antisymm (subset_inter ht'.2 htl'.2) hsub2, ← image_univ,
          Set.ncard_image_of_injective univ ht'.1, Set.ncard_univ, Nat.card_fin]
      · simp [E, her]
    · simp [htl]

private lemma pi_zero_eq_dirac {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Measure.pi (fun _ : Fin 0 ↦ μ) = Measure.dirac Fin.elim0 := by
  simpa [MeasurableEquiv.map_map_symm,
    Measure.map_dirac' (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → X) Unit).symm.measurable,
    Subsingleton.elim ((MeasurableEquiv.ofUniqueOfUnique (Fin 0 → X) Unit).symm ()) Fin.elim0]
    using congrArg (fun M ↦ M.map (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → X) Unit).symm)
      (measurePreserving_pi_empty (fun _ : Fin 0 ↦ μ)).map_eq

private lemma lintegral_pi_fin_snoc {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (m : ℕ) {h : (Fin (m + 1) → X) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ w : Fin (m + 1) → X, h w ∂Measure.pi (fun _ ↦ μ) =
      ∫⁻ y : X, ∫⁻ x : Fin m → X, h (Fin.snoc x y) ∂Measure.pi (fun _ ↦ μ) ∂μ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).symm
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) (Fin.last m)).symm
  rw [← hmp.lintegral_comp hh, lintegral_prod (fun p ↦ h (e p)) (hh.comp e.measurable).aemeasurable]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_; congr 1; ext j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl <;>
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

private lemma lintegral_windowPoisson_eq_tsum_pi {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : Measure S) [SigmaFinite μ]
    (hμ_bdd : ∀ Λ, IsBounded Λ → μ Λ < ⊤) [NullSingletonClass μ] {B : Set S}
    (hBb : IsBounded B) (hBm : MeasurableSet B) {H : PointConfig S → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, H (ω.window B) ∂windowPoissonConfigMeasure 1 μ B =
      ∑' m : ℕ, (m.factorial : ℝ≥0∞)⁻¹ * expNegENNReal (μ B) *
        ∫⁻ t : Fin m → S in distinctTuples m B, H (configOfTuple t) ∂Measure.pi (fun _ ↦ μ) := by
  have : NullSingletonClass (μ.restrict B) := nullSingletonClass_restrict μ B
  have hμ_res_bdd : ∀ Λ, IsBounded Λ → (μ.restrict B) Λ < ⊤ := fun Λ hΛb ↦
    (Measure.restrict_apply_le B Λ).trans_lt (hμ_bdd Λ hΛb)
  let π_win := windowPoissonConfigMeasure 1 μ B
  let E : Set (PointConfig S) := {η : PointConfig S | η.pts ∩ B = ∅}
  have hEm : MeasurableSet E := measurableSet_pts_inter_eq_empty hBm
  let N (m : ℕ) : Set (PointConfig S) := {η : PointConfig S | (η.pts ∩ B).ncard = m}
  have hπ_eq : π_win = poissonConfigMeasure 1 (μ.restrict B) :=
    windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict_of_isBounded_lt_top 1 μ hμ_bdd hBm
  have hπE : π_win E = expNegENNReal (μ B) := by
    rw [hπ_eq, poissonConfigMeasure_inter_eq_empty_of_isBounded_lt_top 1 (μ.restrict B)
        hμ_res_bdd hBm, ENNReal.coe_one, one_mul, Measure.restrict_apply_self, expNegENNReal_def]
  have hH_win : Measurable fun ω : PointConfig S ↦ H (ω.window B) :=
    hH.comp (measurable_window_of_measurableSet hBm)
  rw [show ∫⁻ ω, H (ω.window B) ∂π_win =
      ∑' m : ℕ, ∫⁻ ω, (N m).indicator (fun η ↦ H (η.window B)) ω ∂π_win by
    rw [← lintegral_tsum fun m ↦ (hH_win.indicator (measurableSet_eq_fun
      (measurable_ncard_inter_of_isBounded hBb hBm) measurable_const)).aemeasurable]
    exact lintegral_congr fun ω ↦ by
      rw [tsum_eq_single (ω.pts ∩ B).ncard (fun m hm ↦ indicator_of_notMem (Ne.symm hm) _),
        indicator_of_mem (show ω ∈ N (ω.pts ∩ B).ncard from rfl)]]
  refine tsum_congr fun m ↦ ?_
  let K_m : (Fin m → S) × PointConfig S → ℝ≥0∞ := fun p ↦ (m.factorial : ℝ≥0∞)⁻¹ *
    (distinctTuples m B).indicator 1 p.1 * E.indicator 1 p.2 * H ((configOfTuple p.1).window B)
  have hKm : Measurable K_m := (((measurable_const.mul ((measurable_one.indicator
    (measurableSet_distinctTuples m hBm)).comp measurable_fst)).mul
      ((measurable_one.indicator hEm).comp measurable_snd)).mul
      (hH_win.comp ((measurable_configOfTuple m).comp measurable_fst)))
  have hpois := lintegral_tsum_distinctTuples_poissonConfigMeasure_of_isBounded_lt_top 1
    (μ.restrict B) hμ_res_bdd m hKm
  rw [← hπ_eq, ENNReal.coe_one, one_pow, one_mul] at hpois
  rw [show ∫⁻ ω, (N m).indicator (fun η ↦ H (η.window B)) ω ∂π_win =
      ∫⁻ ω, (∑' t : distinctTuples m ω.pts, K_m (t.1, ω.eraseSet (range t.1))) ∂π_win from
    lintegral_congr fun ω ↦ (tsum_distinctTuples_ncard_indicator_window hBb m
      (fun (η : PointConfig S) ↦ by simp [PointConfig.window_window]) ω).symm, hpois]
  have hinner (t : Fin m → S) : ∫⁻ η, K_m (t, η) ∂π_win = (m.factorial : ℝ≥0∞)⁻¹ *
      expNegENNReal (μ B) * (distinctTuples m B).indicator (fun u ↦ H (configOfTuple u)) t := by
    rw [show (fun η ↦ K_m (t, η)) = fun η ↦ ((m.factorial : ℝ≥0∞)⁻¹ *
        (distinctTuples m B).indicator 1 t * H ((configOfTuple t).window B)) *
          E.indicator 1 η from funext fun η ↦ by dsimp only [K_m]; ring,
      lintegral_const_mul _ (measurable_one.indicator hEm), lintegral_indicator_one hEm, hπE]
    by_cases ht : t ∈ distinctTuples m B
    · rw [indicator_of_mem ht, indicator_of_mem ht, Pi.one_apply, mul_one,
        configOfTuple_window_of_subset ht]; ring
    · simp [indicator_of_notMem ht]
  simp_rw [hinner]
  let g_m : (Fin m → S) → ℝ≥0∞ := (distinctTuples m B).indicator (fun u ↦ H (configOfTuple u))
  have hgm : Measurable g_m :=
    (hH.comp (measurable_configOfTuple m)).indicator (measurableSet_distinctTuples m hBm)
  rw [lintegral_const_mul _ hgm, ← Measure.restrict_pi_pi,
    ← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ hBm)]
  congr 1; rw [← lintegral_indicator (measurableSet_distinctTuples m hBm)]
  refine lintegral_congr fun t ↦ ?_; by_cases ht : t ∈ distinctTuples m B
  · have ht_pi : t ∈ Set.univ.pi fun _ : Fin m ↦ B := fun i _ ↦
      (mem_distinctTuples_iff.mp ht).2 ⟨i, rfl⟩
    rw [indicator_of_mem ht_pi, indicator_of_mem ht]; dsimp only [g_m]; rw [indicator_of_mem ht]
  · rw [indicator_of_notMem ht]; by_cases ht_pi : t ∈ Set.univ.pi fun _ : Fin m ↦ B
    · simp [g_m, ht_pi, indicator_of_notMem ht]
    · simp [ht_pi]
end TupleHelpers

/-! ### Section 2.1.2: General Papangelou conditional intensities and Gibbs processes -/
section PapangelouAndGNZ

/-- General Georgii–Nguyen–Zessin (GNZ) equation for a probability measure `P` on `PointConfig S`,
reference measure `ν`, and general Papangelou conditional intensity `lam : S → PointConfig S →
ℝ≥0∞`. -/
def SatisfiesGeneralGNZ {S : Type*} [Bornology S] [MeasurableSpace S]
    (ν : Measure S) (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) : Prop :=
  IsProbabilityMeasure P ∧ ∀ ⦃h : S × PointConfig S → ℝ≥0∞⦄, Measurable h →
    ∫⁻ ω, (∑' x : ω.pts, h (x.1, ω.erasePt x.1)) ∂P = ∫⁻ u, ∫⁻ ω, h (u, ω) * lam u ω ∂P ∂ν

/-- Defining equation for `SatisfiesGeneralGNZ`. -/
theorem satisfiesGeneralGNZ_def {S : Type*} [Bornology S] [MeasurableSpace S]
    (ν : Measure S) (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) :
    SatisfiesGeneralGNZ ν lam P ↔ IsProbabilityMeasure P ∧
      ∀ ⦃h : S × PointConfig S → ℝ≥0∞⦄, Measurable h →
        ∫⁻ ω, (∑' x : ω.pts, h (x.1, ω.erasePt x.1)) ∂P =
          ∫⁻ u, ∫⁻ ω, h (u, ω) * lam u ω ∂P ∂ν := Iff.rfl

/-- Equivalence characterization for `SatisfiesGeneralGNZ`. -/
@[grind =] theorem satisfiesGeneralGNZ_iff {S : Type*} [Bornology S] [MeasurableSpace S]
    {ν : Measure S} {lam : S → PointConfig S → ℝ≥0∞} {P : Measure (PointConfig S)} :
    SatisfiesGeneralGNZ ν lam P ↔ IsProbabilityMeasure P ∧
      ∀ ⦃h : S × PointConfig S → ℝ≥0∞⦄, Measurable h →
        ∫⁻ ω, (∑' x : ω.pts, h (x.1, ω.erasePt x.1)) ∂P =
          ∫⁻ u, ∫⁻ ω, h (u, ω) * lam u ω ∂P ∂ν := Iff.rfl

/-- Probability-measure projection of `SatisfiesGeneralGNZ`. -/
theorem SatisfiesGeneralGNZ.isProbabilityMeasure {S : Type*} [Bornology S] [MeasurableSpace S]
    {ν : Measure S} {lam : S → PointConfig S → ℝ≥0∞} {P : Measure (PointConfig S)}
    (hP : SatisfiesGeneralGNZ ν lam P) : IsProbabilityMeasure P := hP.1

/-- GNZ integral identity projection of `SatisfiesGeneralGNZ`. -/
theorem SatisfiesGeneralGNZ.lintegral_tsum_eq {S : Type*} [Bornology S] [MeasurableSpace S]
    {ν : Measure S} {lam : S → PointConfig S → ℝ≥0∞} {P : Measure (PointConfig S)}
    (hP : SatisfiesGeneralGNZ ν lam P) {h : S × PointConfig S → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, (∑' x : ω.pts, h (x.1, ω.erasePt x.1)) ∂P =
      ∫⁻ u, ∫⁻ ω, h (u, ω) * lam u ω ∂P ∂ν := hP.2 hh

/-- Window-restricted general GNZ identity on any measurable set `B`. -/
theorem SatisfiesGeneralGNZ.lintegral_tsum_window_eq {S : Type*} [Bornology S]
    [MeasurableSpace S] {ν : Measure S} {lam : S → PointConfig S → ℝ≥0∞}
    {P : Measure (PointConfig S)} (hP : SatisfiesGeneralGNZ ν lam P) {B : Set S}
    (hB : MeasurableSet B) {h : S × PointConfig S → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, (∑' x : ↑(ω.pts ∩ B), h (x.1, ω.erasePt x.1)) ∂P =
      ∫⁻ u in B, ∫⁻ ω, h (u, ω) * lam u ω ∂P ∂ν := by
  let g : S × PointConfig S → ℝ≥0∞ := (B ×ˢ univ).indicator h
  have hlhs (ω : PointConfig S) :
      (∑' x : ↑(ω.pts ∩ B), h (x.1, ω.erasePt x.1)) = ∑' x : ω.pts, g (x.1, ω.erasePt x.1) := by
    rw [tsum_inter_eq_indicator ω.pts B (fun x ↦ h (x, ω.erasePt x))]
    exact tsum_congr fun x ↦ by by_cases hxB : x.1 ∈ B <;> simp [g, hxB]
  simp_rw [hlhs]; rw [hP.lintegral_tsum_eq (hh.indicator (hB.prod .univ)), ← lintegral_indicator hB]
  refine lintegral_congr fun u ↦ ?_; by_cases huB : u ∈ B
  · rw [indicator_of_mem huB]
    exact lintegral_congr fun ω ↦ by rw [indicator_of_mem (mk_mem_prod huB (mem_univ ω))]
  · rw [indicator_of_notMem huB]
    exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [g]; rw [indicator_of_notMem (fun hmem ↦ huB (mem_prod.mp hmem).1), zero_mul]; rfl)

/-- Bridge between pair-potential `SatisfiesGNZ` and `SatisfiesGeneralGNZ` with
`lam u ω = z * insertionBoltzmannFactor φ β u ω`. -/
theorem satisfiesGNZ_iff_satisfiesGeneralGNZ {S : Type*} [Bornology S] [MeasurableSpace S]
    {ν : Measure S} {φ : S → S → ℝ≥0∞} {z β : ℝ≥0} {P : Measure (PointConfig S)} :
    SatisfiesGNZ ν φ z β P ↔
      SatisfiesGeneralGNZ ν (fun u ω ↦ (z : ℝ≥0∞) * insertionBoltzmannFactor φ β u ω) P := by
  rw [satisfiesGNZ_iff, satisfiesGeneralGNZ_iff]
  constructor <;> rintro ⟨hprob, hgnz⟩ <;> refine ⟨hprob, fun h hh ↦ ?_⟩ <;>
    rw [hgnz hh, ← lintegral_const_mul' (z : ℝ≥0∞) _ ENNReal.coe_ne_top] <;>
    refine lintegral_congr fun u ↦ ?_ <;>
    rw [← lintegral_const_mul' (z : ℝ≥0∞) _ ENNReal.coe_ne_top] <;>
    exact lintegral_congr fun ω ↦ by ring

/-- Higher-order Papangelou conditional intensity
`λⁿ(x₁, …, xₙ; ω) = λ(x₁; ω) λ(x₂; ω ∪ {x₁}) ⋯ λ(xₙ; ω ∪ {x₁, …, xₙ₋₁})`. -/
def higherPapangelou {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞) :
    ∀ n : ℕ, (Fin n → S) → PointConfig S → ℝ≥0∞
  | 0, _, _ => 1
  | n + 1, x, ω => higherPapangelou lam n (Fin.init x) ω * lam (x (Fin.last n))
      (ω.union (configOfTuple (Fin.init x)))

/-- Zeroth-order Papangelou conditional intensity equals `1`. -/
@[simp, grind =]
theorem higherPapangelou_zero {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞)
    (x : Fin 0 → S) (ω : PointConfig S) : higherPapangelou lam 0 x ω = 1 := (rfl)

/-- First-order Papangelou conditional intensity equals `lam (x 0) ω`. -/
@[simp, grind =]
theorem higherPapangelou_one {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞)
    (x : Fin 1 → S) (ω : PointConfig S) : higherPapangelou lam 1 x ω = lam (x 0) ω := by
  change 1 * lam (x (Fin.last 0)) (ω.union (configOfTuple (Fin.init x))) = lam (x 0) ω
  rw [one_mul, show ω.union (configOfTuple (Fin.init x)) = ω from by ext y; simp, Fin.last_zero]

/-- Right-peeling identity under `Fin.snoc` for `higherPapangelou`. -/
@[simp, grind =]
theorem higherPapangelou_snoc {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞)
    {n : ℕ} (x : Fin n → S) (y : S) (ω : PointConfig S) :
    higherPapangelou lam (n + 1) (Fin.snoc (α := fun _ ↦ S) x y) ω =
      higherPapangelou lam n x ω * lam y (ω.union (configOfTuple x)) := by
  have h1 : Fin.init (Fin.snoc (α := fun _ ↦ S) x y) = x := by simp
  have h2 : (Fin.snoc (α := fun _ ↦ S) x y) (Fin.last n) = y := by simp
  change higherPapangelou lam n (Fin.init (Fin.snoc (α := fun _ ↦ S) x y)) ω *
      lam ((Fin.snoc (α := fun _ ↦ S) x y) (Fin.last n))
        (ω.union (configOfTuple (Fin.init (Fin.snoc (α := fun _ ↦ S) x y)))) = _
  congr 1; · exact congrArg (higherPapangelou lam n · ω) h1
  · rw [h2]; congr 1; ext z; simp [h1]

/-- Left-peeling identity at index `0` and `Fin.succ` for `higherPapangelou`. -/
theorem higherPapangelou_succ_left {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞) :
    ∀ (n : ℕ) (x : Fin (n + 1) → S) (ω : PointConfig S),
      higherPapangelou lam (n + 1) x ω =
        lam (x 0) ω * higherPapangelou lam n (fun i ↦ x i.succ) (ω.insertPt (x 0))
  | 0, x, ω => by simp
  | n + 1, x, ω => by
    have ih := higherPapangelou_succ_left lam n (Fin.init x) ω
    have hinit_succ : (fun i : Fin n ↦ Fin.init x i.succ) = Fin.init (fun j ↦ x j.succ) := by
      ext i; simp [Fin.init, Fin.castSucc_succ]
    have hunion :
        (ω.insertPt (x 0)).union (configOfTuple (Fin.init fun j : Fin (n + 1) ↦ x j.succ)) =
          ω.union (configOfTuple (Fin.init x)) := by
      ext y; simp only [PointConfig.pts_union, PointConfig.pts_insertPt, pts_configOfTuple,
        mem_union, mem_insert_iff, mem_range, Fin.init]
      constructor
      · rintro ((rfl | hy) | ⟨i, rfl⟩)
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl hy
        · exact Or.inr ⟨i.succ, by simp [Fin.castSucc_succ]⟩
      · rintro (hy | ⟨i, rfl⟩)
        · exact Or.inl (Or.inr hy)
        · refine Fin.cases (Or.inl (Or.inl rfl))
            (fun j ↦ Or.inr ⟨j, by simp [Fin.castSucc_succ]⟩) i
    change higherPapangelou lam (n + 1) (Fin.init x) ω *
        lam (x (Fin.last (n + 1))) (ω.union (configOfTuple (Fin.init x))) = _
    rw [ih, show Fin.init x 0 = x 0 from rfl, hinit_succ, mul_assoc]; congr 1
    change higherPapangelou lam n (Fin.init fun j ↦ x j.succ) (ω.insertPt (x 0)) *
        lam (x (Fin.last (n + 1))) (ω.union (configOfTuple (Fin.init x))) =
      higherPapangelou lam n (Fin.init fun j ↦ x j.succ) (ω.insertPt (x 0)) *
        lam (x (Fin.last n).succ)
          ((ω.insertPt (x 0)).union (configOfTuple (Fin.init fun j ↦ x j.succ)))
    rw [Fin.succ_last, hunion]

/-- Joint measurability of `higherPapangelou` when `lam` is jointly measurable. -/
theorem measurable_higherPapangelou {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {lam : S → PointConfig S → ℝ≥0∞}
    (hlam : Measurable (Function.uncurry lam)) :
    ∀ n : ℕ, Measurable fun p : (Fin n → S) × PointConfig S ↦ higherPapangelou lam n p.1 p.2
  | 0 => measurable_const
  | n + 1 => ((measurable_higherPapangelou hlam n).comp ((measurable_init_fst n).prodMk
      measurable_snd)).mul (hlam.comp (((measurable_pi_apply (Fin.last n)).comp
        measurable_fst).prodMk ((measurable_union_configOfTuple n).comp
          ((measurable_init_fst n).prodMk measurable_snd))))

/-- Two-step fresh-point cocycle identity for the insertion Boltzmann factor of a symmetric pair
potential `φ`. -/
theorem insertionBoltzmannFactor_cocycle {S : Type*} [Bornology S] {φ : S → S → ℝ≥0∞}
    (hφ : IsSymmetricPairPotential φ) (β : ℝ≥0) {u v : S} {η : PointConfig S}
    (hu : u ∉ η.pts) (hv : v ∉ η.pts) :
    insertionBoltzmannFactor φ β u η * insertionBoltzmannFactor φ β v (η.insertPt u) =
      insertionBoltzmannFactor φ β v η * insertionBoltzmannFactor φ β u (η.insertPt v) := by
  rw [insertionBoltzmannFactor_insertPt φ β v hu, insertionBoltzmannFactor_insertPt φ β u hv,
    hφ.symm v u]; ac_rfl

private lemma higherPapangelou_swap_zero_one {S : Type*} [Bornology S]
    (lam : S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ u v η, u ≠ v → u ∉ η.pts → v ∉ η.pts →
      lam u η * lam v (η.insertPt u) = lam v η * lam u (η.insertPt v))
    {n : ℕ} {x : Fin (n + 2) → S} (hx : x ∈ distinctTuples (n + 2) (Set.univ : Set S))
    {ω : PointConfig S} (hdisj : Disjoint (Set.range x) ω.pts) :
    higherPapangelou lam (n + 2) (x ∘ Equiv.swap 0 1) ω = higherPapangelou lam (n + 2) x ω := by
  have h01 : x 0 ≠ x 1 := fun h ↦ absurd ((mem_distinctTuples_iff.mp hx).1 h) Fin.zero_ne_one
  have htail : (fun i : Fin n ↦ x ((Equiv.swap (0 : Fin (n + 2)) 1) i.succ.succ)) =
      fun i ↦ x i.succ.succ := by
    ext i; rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])]
  have hins : (ω.insertPt (x 1)).insertPt (x 0) = (ω.insertPt (x 0)).insertPt (x 1) := by
    ext y; simp [or_left_comm]
  rw [higherPapangelou_succ_left, higherPapangelou_succ_left,
    higherPapangelou_succ_left, higherPapangelou_succ_left]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Fin.succ_zero_eq_one]
  rw [htail, hins, ← mul_assoc, ← mul_assoc, hcoc (x 1) (x 0) ω h01.symm
    (disjoint_left.mp hdisj ⟨1, rfl⟩) (disjoint_left.mp hdisj ⟨0, rfl⟩)]

/-- Permutation invariance of `higherPapangelou` on distinct points disjoint from `ω` under the
two-step fresh-point cocycle condition. -/
theorem higherPapangelou_perm_eq {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ u v η, u ≠ v → u ∉ η.pts → v ∉ η.pts →
      lam u η * lam v (η.insertPt u) = lam v η * lam u (η.insertPt v)) :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → S) (ω : PointConfig S),
      x ∈ distinctTuples n (Set.univ : Set S) → Disjoint (Set.range x) ω.pts →
      higherPapangelou lam n (x ∘ σ) ω = higherPapangelou lam n x ω
  | 0, _, _, _, _, _ => rfl
  | 1, σ, x, ω, _, _ => by rw [Subsingleton.elim σ 1]; rfl
  | n + 2, σ, x, ω, hx, hdisj => by
    have hfix0 (τ : Equiv.Perm (Fin (n + 2))) (hτ0 : τ 0 = 0) (y : Fin (n + 2) → S)
        (η : PointConfig S) (hy : y ∈ distinctTuples (n + 2) (Set.univ : Set S))
        (hdy : Disjoint (Set.range y) η.pts) :
        higherPapangelou lam (n + 2) (y ∘ τ) η = higherPapangelou lam (n + 2) y η := by
      let τ' : Equiv.Perm (Fin (n + 1)) :=
        { toFun := fun i ↦ (τ i.succ).pred (fun h ↦
            Fin.succ_ne_zero i (τ.injective (h.trans hτ0.symm)))
          invFun := fun k ↦ (τ.symm k.succ).pred (fun h ↦
            Fin.succ_ne_zero k (by simpa [hτ0] using congrArg τ h))
          left_inv := fun i ↦ Fin.succ_inj.mp (by simp)
          right_inv := fun k ↦ Fin.succ_inj.mp (by simp) }
      have htail_eq : (fun i : Fin (n + 1) ↦ (y ∘ τ) i.succ) =
          (fun i : Fin (n + 1) ↦ y i.succ) ∘ τ' := by
        ext i; dsimp only [Function.comp_apply, τ', Equiv.coe_fn_mk]; rw [Fin.succ_pred]
      have hy_tail : (fun i : Fin (n + 1) ↦ y i.succ) ∈
          distinctTuples (n + 1) (Set.univ : Set S) :=
        mem_distinctTuples_iff.mpr ⟨fun i j hij ↦ Fin.succ_inj.mp
          ((mem_distinctTuples_iff.mp hy).1 hij), subset_univ _⟩
      have hdy_tail : Disjoint (Set.range fun i : Fin (n + 1) ↦ y i.succ)
          (η.insertPt (y 0)).pts := by
        rw [disjoint_left]; rintro _ ⟨i, rfl⟩ hmem
        simp only [PointConfig.pts_insertPt, mem_insert_iff] at hmem
        rcases hmem with heq | hω
        · exact Fin.succ_ne_zero i ((mem_distinctTuples_iff.mp hy).1 heq)
        · exact disjoint_left.mp hdy ⟨i.succ, rfl⟩ hω
      conv_lhs => rw [higherPapangelou_succ_left]
      conv_rhs => rw [higherPapangelou_succ_left]
      rw [Function.comp_apply, hτ0, htail_eq,
        higherPapangelou_perm_eq lam hcoc (n + 1) τ' _ (η.insertPt (y 0)) hy_tail hdy_tail]
    have hmem (τ : Equiv.Perm (Fin (n + 2))) {z : Fin (n + 2) → S}
        (hz : z ∈ distinctTuples (n + 2) (Set.univ : Set S)) :
        z ∘ τ ∈ distinctTuples (n + 2) (Set.univ : Set S) :=
      mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp hz).1.comp τ.injective, subset_univ _⟩
    have hswap0 (k : Fin (n + 2)) (y : Fin (n + 2) → S) (η : PointConfig S)
        (hy : y ∈ distinctTuples (n + 2) (Set.univ : Set S)) (hdy : Disjoint (Set.range y) η.pts) :
        higherPapangelou lam (n + 2) (y ∘ Equiv.swap 0 k) η =
          higherPapangelou lam (n + 2) y η := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rcases eq_or_ne k 1 with rfl | hk1
        · exact higherPapangelou_swap_zero_one lam hcoc hy hdy
        · have h1k0 : Equiv.swap (1 : Fin (n + 2)) k 0 = 0 :=
            Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hk0.symm
          have hdec : Equiv.swap (0 : Fin (n + 2)) k =
              Equiv.swap 1 k * Equiv.swap 0 1 * Equiv.swap 1 k := by
            ext j; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
          rw [hdec, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc,
            ← Function.comp_assoc, hfix0 (Equiv.swap 1 k) h1k0 _ η (hmem _ (hmem _ hy))
              (hdy.mono_left ((Set.range_comp_subset_range _ _).trans
                (Set.range_comp_subset_range _ _))),
            higherPapangelou_swap_zero_one lam hcoc (hmem _ hy)
              (hdy.mono_left (Set.range_comp_subset_range _ _)),
            hfix0 (Equiv.swap 1 k) h1k0 y η hy hdy]
    let τ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 (σ 0) * σ
    rw [show σ = Equiv.swap 0 (σ 0) * τ from by simp [τ, ← mul_assoc], Equiv.Perm.coe_mul,
      ← Function.comp_assoc, hfix0 τ (by simp [τ]) _ ω (hmem _ hx)
        (hdisj.mono_left (Set.range_comp_subset_range _ _)), hswap0 (σ 0) x ω hx hdisj]

/-- `n`-th order product density `ρⁿ(u₁, …, uₙ) = E[λⁿ(u₁, …, uₙ; X)]`. -/
def productDensity {S : Type*} [Bornology S] [MeasurableSpace S]
    (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) (n : ℕ) (x : Fin n → S) :
    ℝ≥0∞ := ∫⁻ ω, higherPapangelou lam n x ω ∂P

/-- Defining equation for `productDensity`. -/
theorem productDensity_def {S : Type*} [Bornology S] [MeasurableSpace S]
    (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) (n : ℕ) (x : Fin n → S) :
    productDensity lam P n x = ∫⁻ ω, higherPapangelou lam n x ω ∂P := (rfl)

/-- First-order intensity function `ρ(u) = E[λ(u; X)]`. -/
def intensityFun {S : Type*} [Bornology S] [MeasurableSpace S]
    (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) (u : S) : ℝ≥0∞ :=
  ∫⁻ ω, lam u ω ∂P

/-- Defining equation for `intensityFun`. -/
theorem intensityFun_def {S : Type*} [Bornology S] [MeasurableSpace S]
    (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) (u : S) :
    intensityFun lam P u = ∫⁻ ω, lam u ω ∂P := (rfl)

/-- Zeroth-order product density equals `1` for any probability measure. -/
@[simp, grind =]
theorem productDensity_zero {S : Type*} [Bornology S] [MeasurableSpace S]
    (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) [IsProbabilityMeasure P]
    (x : Fin 0 → S) : productDensity lam P 0 x = 1 := by simp [productDensity_def]

/-- First-order product density coincides with the intensity function: `ρ¹(u) = ρ(u)`. -/
theorem productDensity_one_eq_intensityFun {S : Type*} [Bornology S] [MeasurableSpace S]
    (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) (u : S) :
    productDensity lam P 1 (fun _ ↦ u) = intensityFun lam P u := by
  simp [productDensity_def, intensityFun_def]

/-- Component evaluation of the first-order product density. -/
theorem productDensity_one_apply {S : Type*} [Bornology S] [MeasurableSpace S]
    (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) (x : Fin 1 → S) :
    productDensity lam P 1 x = intensityFun lam P (x 0) := by
  simp [productDensity_def, intensityFun_def]

/-- A Poisson process with measurable intensity density `ρ` on a Polish metric Borel space with
boundedly finite `ν.withDensity ρ` satisfies `SatisfiesGeneralGNZ` with configuration-independent
Papangelou conditional intensity `lam u ω = ρ u`. -/
theorem satisfiesGeneralGNZ_poissonConfigMeasure_withDensity_of_isBounded_lt_top {S : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (ν : Measure S)
    [NullSingletonClass ν] {ρ : S → ℝ≥0∞} (hρ : Measurable ρ) [SigmaFinite (ν.withDensity ρ)]
    (hνρ_bdd : ∀ Λ, IsBounded Λ → (ν.withDensity ρ) Λ < ⊤) :
    SatisfiesGeneralGNZ ν (fun u _ ↦ ρ u) (poissonConfigMeasure 1 (ν.withDensity ρ)) := by
  have : NullSingletonClass (ν.withDensity ρ) := nullSingletonClass_withDensity ν ρ
  have : IsProbabilityMeasure (poissonConfigMeasure 1 (ν.withDensity ρ)) :=
    isProbabilityMeasure_poissonConfigMeasure_of_isBounded_lt_top 1 (ν.withDensity ρ)
  refine ⟨this, fun h hh ↦ ?_⟩
  rw [lintegral_tsum_erasePt_poissonConfigMeasure_of_isBounded_lt_top 1 (ν.withDensity ρ)
      hνρ_bdd hh, ENNReal.coe_one, one_mul,
    lintegral_withDensity_eq_lintegral_mul ν hρ hh.lintegral_prod_right']
  refine lintegral_congr fun u ↦ ?_
  have hm : Measurable fun ω ↦ h (u, ω) := hh.comp (measurable_const.prodMk measurable_id)
  rw [Pi.mul_apply, ← lintegral_const_mul (ρ u) hm]
  exact lintegral_congr fun ω ↦ mul_comm _ _

/-- A Poisson process with measurable intensity density `ρ` satisfies `SatisfiesGeneralGNZ` with
configuration-independent Papangelou conditional intensity `lam u ω = ρ u`. -/
theorem satisfiesGeneralGNZ_poissonConfigMeasure_withDensity {S : Type*} [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (ν : Measure S) [NullSingletonClass ν]
    {ρ : S → ℝ≥0∞} (hρ : Measurable ρ) [IsLocallyFiniteMeasure (ν.withDensity ρ)] :
    SatisfiesGeneralGNZ ν (fun u _ ↦ ρ u) (poissonConfigMeasure 1 (ν.withDensity ρ)) :=
  satisfiesGeneralGNZ_poissonConfigMeasure_withDensity_of_isBounded_lt_top ν hρ
    (isBounded_lt_top_of_isLocallyFinite (ν.withDensity ρ))

/-- A homogeneous Poisson process `poissonConfigMeasure z ν` on a Polish metric Borel space with
boundedly finite `ν` satisfies `SatisfiesGeneralGNZ` with constant conditional intensity `z`. -/
theorem satisfiesGeneralGNZ_poissonConfigMeasure_of_isBounded_lt_top {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (ν : Measure S) [SigmaFinite ν]
    (hν_bdd : ∀ Λ, IsBounded Λ → ν Λ < ⊤) [NullSingletonClass ν] (z : ℝ≥0) :
    SatisfiesGeneralGNZ ν (fun _ _ ↦ (z : ℝ≥0∞)) (poissonConfigMeasure z ν) := by
  have : IsProbabilityMeasure (poissonConfigMeasure z ν) :=
    isProbabilityMeasure_poissonConfigMeasure_of_isBounded_lt_top z ν
  refine ⟨this, fun h hh ↦ ?_⟩
  rw [lintegral_tsum_erasePt_poissonConfigMeasure_of_isBounded_lt_top z ν hν_bdd hh,
    ← lintegral_const_mul' (z : ℝ≥0∞) _ ENNReal.coe_ne_top]
  refine lintegral_congr fun u ↦ ?_
  rw [← lintegral_const_mul' (z : ℝ≥0∞) _ ENNReal.coe_ne_top]
  exact lintegral_congr fun ω ↦ mul_comm _ _

/-- A homogeneous Poisson process `poissonConfigMeasure z ν` satisfies `SatisfiesGeneralGNZ` with
constant conditional intensity `z`. -/
theorem satisfiesGeneralGNZ_poissonConfigMeasure {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (ν : Measure S) [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] (z : ℝ≥0) :
    SatisfiesGeneralGNZ ν (fun _ _ ↦ (z : ℝ≥0∞)) (poissonConfigMeasure z ν) :=
  satisfiesGeneralGNZ_poissonConfigMeasure_of_isBounded_lt_top ν
    (isBounded_lt_top_of_isLocallyFinite ν) z

/-- A window Poisson process `windowPoissonConfigMeasure z ν B` on a Polish metric Borel space
with boundedly finite `ν` satisfies `SatisfiesGeneralGNZ` with conditional intensity
`u ↦ B.indicator (fun _ ↦ z) u`. -/
theorem satisfiesGeneralGNZ_windowPoissonConfigMeasure_of_isBounded_lt_top {S : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (ν : Measure S)
    [SigmaFinite ν] (hν_bdd : ∀ Λ, IsBounded Λ → ν Λ < ⊤) [NullSingletonClass ν] (z : ℝ≥0)
    {B : Set S} (hB : MeasurableSet B) :
    SatisfiesGeneralGNZ ν (fun u _ ↦ B.indicator (fun _ ↦ (z : ℝ≥0∞)) u)
      (windowPoissonConfigMeasure z ν B) := by
  have : NullSingletonClass (ν.restrict B) := nullSingletonClass_restrict ν B
  have hνB_bdd : ∀ Λ, IsBounded Λ → (ν.restrict B) Λ < ⊤ := fun Λ hΛb ↦
    (Measure.restrict_apply_le B Λ).trans_lt (hν_bdd Λ hΛb)
  rw [windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict_of_isBounded_lt_top z ν hν_bdd hB]
  have : IsProbabilityMeasure (poissonConfigMeasure z (ν.restrict B)) :=
    isProbabilityMeasure_poissonConfigMeasure_of_isBounded_lt_top z (ν.restrict B)
  refine ⟨this, fun h hh ↦ ?_⟩
  rw [lintegral_tsum_erasePt_poissonConfigMeasure_of_isBounded_lt_top z (ν.restrict B) hνB_bdd hh,
    ← lintegral_indicator hB, ← lintegral_const_mul' (z : ℝ≥0∞) _ ENNReal.coe_ne_top]
  refine lintegral_congr fun u ↦ ?_; by_cases huB : u ∈ B
  · rw [indicator_of_mem huB, ← lintegral_const_mul' (z : ℝ≥0∞) _ ENNReal.coe_ne_top]
    exact lintegral_congr fun ω ↦ by simp [huB, mul_comm]
  · rw [indicator_of_notMem huB, mul_zero]
    exact (lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ω ↦ by
      simp [huB])).symm

/-- A window Poisson process `windowPoissonConfigMeasure z ν B` satisfies `SatisfiesGeneralGNZ`
with conditional intensity `u ↦ B.indicator (fun _ ↦ z) u`. -/
theorem satisfiesGeneralGNZ_windowPoissonConfigMeasure {S : Type*} [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (ν : Measure S) [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] (z : ℝ≥0) {B : Set S} (hB : MeasurableSet B) :
    SatisfiesGeneralGNZ ν (fun u _ ↦ B.indicator (fun _ ↦ (z : ℝ≥0∞)) u)
      (windowPoissonConfigMeasure z ν B) :=
  satisfiesGeneralGNZ_windowPoissonConfigMeasure_of_isBounded_lt_top ν
    (isBounded_lt_top_of_isLocallyFinite ν) z hB

/-- For configuration-independent conditional intensity `lam u _ = ρ u`, the higher-order
Papangelou intensity factors as `∏ i, ρ (x i)`. -/
@[simp] theorem higherPapangelou_const_config {S : Type*} [Bornology S] (ρ : S → ℝ≥0∞) :
    ∀ (n : ℕ) (x : Fin n → S) (ω : PointConfig S),
      higherPapangelou (fun u _ ↦ ρ u) n x ω = ∏ i : Fin n, ρ (x i)
  | 0, _, _ => by simp
  | n + 1, x, ω => by
    have ih := higherPapangelou_const_config ρ n (Fin.init x) ω
    change higherPapangelou (fun u _ ↦ ρ u) n (Fin.init x) ω * ρ (x (Fin.last n)) = _
    rw [ih, Fin.prod_univ_castSucc]; rfl

/-- For configuration-independent conditional intensity `lam u _ = ρ u`, the `n`-th order
product density factors as `∏ i, ρ (x i)`. -/
theorem productDensity_const_config {S : Type*} [Bornology S] [MeasurableSpace S]
    (ρ : S → ℝ≥0∞) (P : Measure (PointConfig S)) [IsProbabilityMeasure P]
    (n : ℕ) (x : Fin n → S) : productDensity (fun u _ ↦ ρ u) P n x = ∏ i : Fin n, ρ (x i) := by
  simp [productDensity_def]

/-- Local stability of a Papangelou conditional intensity with constant upper bound `α : ℝ≥0`. -/
def IsLocallyStable {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞) (α : ℝ≥0) : Prop :=
  ∀ u ω, lam u ω ≤ (α : ℝ≥0∞)
/-- Defining equation for `IsLocallyStable`. -/
theorem isLocallyStable_def {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞)
    (α : ℝ≥0) : IsLocallyStable lam α ↔ ∀ u ω, lam u ω ≤ (α : ℝ≥0∞) := Iff.rfl
/-- Equivalence characterization for `IsLocallyStable`. -/
@[grind =] theorem isLocallyStable_iff {S : Type*} [Bornology S] {lam : S → PointConfig S → ℝ≥0∞}
    {α : ℝ≥0} : IsLocallyStable lam α ↔ ∀ u ω, lam u ω ≤ (α : ℝ≥0∞) := Iff.rfl

/-- A Papangelou conditional intensity is attractive if `ω₁ ⊆ ω₂ → lam u ω₁ ≤ lam u ω₂`. -/
def IsAttractive {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞) : Prop :=
  ∀ u ⦃ω₁ ω₂ : PointConfig S⦄, ω₁.pts ⊆ ω₂.pts → lam u ω₁ ≤ lam u ω₂
/-- Defining equation for `IsAttractive`. -/
theorem isAttractive_def {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞) :
    IsAttractive lam ↔ ∀ u ⦃ω₁ ω₂ : PointConfig S⦄, ω₁.pts ⊆ ω₂.pts → lam u ω₁ ≤ lam u ω₂ :=
  Iff.rfl
/-- Equivalence characterization for `IsAttractive`. -/
@[grind =] theorem isAttractive_iff {S : Type*} [Bornology S] {lam : S → PointConfig S → ℝ≥0∞} :
    IsAttractive lam ↔ ∀ u ⦃ω₁ ω₂ : PointConfig S⦄, ω₁.pts ⊆ ω₂.pts → lam u ω₁ ≤ lam u ω₂ :=
  Iff.rfl

/-- A Papangelou conditional intensity is repulsive if `ω₁ ⊆ ω₂ → lam u ω₂ ≤ lam u ω₁`. -/
def IsRepulsive {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞) : Prop :=
  ∀ u ⦃ω₁ ω₂ : PointConfig S⦄, ω₁.pts ⊆ ω₂.pts → lam u ω₂ ≤ lam u ω₁
/-- Defining equation for `IsRepulsive`. -/
theorem isRepulsive_def {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞) :
    IsRepulsive lam ↔ ∀ u ⦃ω₁ ω₂ : PointConfig S⦄, ω₁.pts ⊆ ω₂.pts → lam u ω₂ ≤ lam u ω₁ :=
  Iff.rfl
/-- Equivalence characterization for `IsRepulsive`. -/
@[grind =] theorem isRepulsive_iff {S : Type*} [Bornology S] {lam : S → PointConfig S → ℝ≥0∞} :
    IsRepulsive lam ↔ ∀ u ⦃ω₁ ω₂ : PointConfig S⦄, ω₁.pts ⊆ ω₂.pts → lam u ω₂ ≤ lam u ω₁ :=
  Iff.rfl

/-- Any configuration-independent Poisson intensity `u ↦ ρ u` is attractive. -/
theorem isAttractive_const_config {S : Type*} [Bornology S] (ρ : S → ℝ≥0∞) :
    IsAttractive (fun u _ ↦ ρ u) := fun _ _ _ _ ↦ le_rfl
/-- Any configuration-independent Poisson intensity `u ↦ ρ u` is repulsive. -/
theorem isRepulsive_const_config {S : Type*} [Bornology S] (ρ : S → ℝ≥0∞) :
    IsRepulsive (fun u _ ↦ ρ u) := fun _ _ _ _ ↦ le_rfl
/-- A bounded Poisson intensity `ρ u ≤ α` is locally stable with bound `α`. -/
theorem isLocallyStable_const_config {S : Type*} [Bornology S] {ρ : S → ℝ≥0∞} {α : ℝ≥0}
    (hρ : ∀ u, ρ u ≤ (α : ℝ≥0∞)) : IsLocallyStable (fun u _ ↦ ρ u) α := fun u _ ↦ hρ u

/-- Any nonnegative pair potential `φ : S → S → ℝ≥0∞` defines a locally stable (with bound `z`)
Papangelou conditional intensity `z * insertionBoltzmannFactor φ β u ω`. -/
theorem isLocallyStable_insertionBoltzmannFactor {S : Type*} [Bornology S] (φ : S → S → ℝ≥0∞)
    (z β : ℝ≥0) : IsLocallyStable (fun u ω ↦ (z : ℝ≥0∞) * insertionBoltzmannFactor φ β u ω) z :=
  fun u ω ↦ mul_le_of_le_one_right' (insertionBoltzmannFactor_le_one φ β u ω)

/-- Any nonnegative pair potential `φ : S → S → ℝ≥0∞` defines a repulsive Papangelou
intensity. -/
theorem isRepulsive_insertionBoltzmannFactor {S : Type*} [Bornology S] (φ : S → S → ℝ≥0∞)
    (z β : ℝ≥0) : IsRepulsive (fun u ω ↦ (z : ℝ≥0∞) * insertionBoltzmannFactor φ β u ω) := by
  intro u ω₁ ω₂ hsub
  change (z : ℝ≥0∞) * insertionBoltzmannFactor φ β u ω₂ ≤
    (z : ℝ≥0∞) * insertionBoltzmannFactor φ β u ω₁
  gcongr; rw [insertionBoltzmannFactor_def, insertionBoltzmannFactor_def]
  apply expNegENNReal_antitone; gcongr
  rw [insertionPairEnergy_def, insertionPairEnergy_def,
    tsum_subtype ω₁.pts (φ u), tsum_subtype ω₂.pts (φ u)]
  exact tsum_le_tsum fun y ↦ indicator_le_indicator_of_subset hsub bot_le y

end PapangelouAndGNZ

/-! ### Section 2.1.3 & 2.2: Local Janossy densities, Poisson-reference densities, and
likelihoods -/

section JanossyAndLikelihood

/-- `j : PointConfig S → ℝ≥0∞` is a local Janossy density of `P` on `B` with respect to `ν` if
`j` is measurable, vanishes outside `{ω | ω.pts ⊆ B}`, and integrates against `m`-tuple factorial
Lebesgue integrals to `∫⁻ ω, G (ω.window B) ∂P`. -/
def HasLocalJanossyDensity {S : Type*} [Bornology S] [MeasurableSpace S]
    (ν : Measure S) (P : Measure (PointConfig S)) (B : Set S) (j : PointConfig S → ℝ≥0∞) : Prop :=
  Measurable j ∧ (∀ ω, ¬ ω.pts ⊆ B → j ω = 0) ∧
    ∀ ⦃G : PointConfig S → ℝ≥0∞⦄, Measurable G →
      ∫⁻ ω, G (ω.window B) ∂P = ∑' m : ℕ, (m.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ t : Fin m → S in distinctTuples m B,
          j (configOfTuple t) * G (configOfTuple t) ∂Measure.pi (fun _ ↦ ν)

/-- Defining equation for `HasLocalJanossyDensity`. -/
theorem hasLocalJanossyDensity_def {S : Type*} [Bornology S] [MeasurableSpace S]
    (ν : Measure S) (P : Measure (PointConfig S)) (B : Set S) (j : PointConfig S → ℝ≥0∞) :
    HasLocalJanossyDensity ν P B j ↔ Measurable j ∧ (∀ ω, ¬ ω.pts ⊆ B → j ω = 0) ∧
      ∀ ⦃G : PointConfig S → ℝ≥0∞⦄, Measurable G →
        ∫⁻ ω, G (ω.window B) ∂P = ∑' m : ℕ, (m.factorial : ℝ≥0∞)⁻¹ *
          ∫⁻ t : Fin m → S in distinctTuples m B,
            j (configOfTuple t) * G (configOfTuple t) ∂Measure.pi (fun _ ↦ ν) := Iff.rfl

/-- Equivalence characterization for `HasLocalJanossyDensity`. -/
@[grind =]
theorem hasLocalJanossyDensity_iff {S : Type*} [Bornology S] [MeasurableSpace S]
    {ν : Measure S} {P : Measure (PointConfig S)} {B : Set S} {j : PointConfig S → ℝ≥0∞} :
    HasLocalJanossyDensity ν P B j ↔ Measurable j ∧ (∀ ω, ¬ ω.pts ⊆ B → j ω = 0) ∧
      ∀ ⦃G : PointConfig S → ℝ≥0∞⦄, Measurable G →
        ∫⁻ ω, G (ω.window B) ∂P = ∑' m : ℕ, (m.factorial : ℝ≥0∞)⁻¹ *
          ∫⁻ t : Fin m → S in distinctTuples m B,
            j (configOfTuple t) * G (configOfTuple t) ∂Measure.pi (fun _ ↦ ν) := Iff.rfl

private lemma lintegral_pi_withDensity_eq {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [SigmaFinite ν] {π : S → ℝ≥0∞} (hπ_meas : Measurable π) [SigmaFinite (ν.withDensity π)] :
    ∀ (m : ℕ) {F : (Fin m → S) → ℝ≥0∞}, Measurable F →
      ∫⁻ t : Fin m → S, F t ∂Measure.pi (fun _ ↦ ν.withDensity π) =
        ∫⁻ t : Fin m → S, (∏ i : Fin m, π (t i)) * F t ∂Measure.pi (fun _ ↦ ν)
  | 0, F, hF => by
    have h0 : Measurable fun t : Fin 0 → S ↦ (∏ i : Fin 0, π (t i)) * F t :=
      (Finset.measurable_prod _ fun i _ ↦ hπ_meas.comp (measurable_pi_apply i)).mul hF
    rw [pi_zero_eq_dirac (ν.withDensity π), pi_zero_eq_dirac ν,
      lintegral_dirac' Fin.elim0 hF, lintegral_dirac' Fin.elim0 h0]; simp
  | m + 1, F, hF => by
    have hprod_m : Measurable fun t : Fin (m + 1) → S ↦ (∏ i : Fin (m + 1), π (t i)) * F t :=
      (Finset.measurable_prod _ fun i _ ↦ hπ_meas.comp (measurable_pi_apply i)).mul hF
    rw [lintegral_pi_fin_snoc (ν.withDensity π) m hF, lintegral_pi_fin_snoc ν m hprod_m]
    have hinner (y : S) :
        ∫⁻ x : Fin m → S, F (Fin.snoc (α := fun _ ↦ S) x y)
            ∂Measure.pi (fun _ ↦ ν.withDensity π) =
          ∫⁻ x : Fin m → S, (∏ i : Fin m, π (x i)) * F (Fin.snoc (α := fun _ ↦ S) x y)
            ∂Measure.pi (fun _ ↦ ν) :=
      lintegral_pi_withDensity_eq ν hπ_meas m
        (hF.comp (measurable_snoc_pair measurable_id measurable_const))
    simp_rw [hinner]
    let g_y : S → ℝ≥0∞ := fun y ↦ ∫⁻ x : Fin m → S,
      (∏ i : Fin m, π (x i)) * F (Fin.snoc (α := fun _ ↦ S) x y) ∂Measure.pi (fun _ ↦ ν)
    have hg_y : Measurable g_y :=
      (((Finset.measurable_prod _ fun i _ ↦ hπ_meas.comp (measurable_pi_apply i)).comp
        measurable_snd).mul (hF.comp (measurable_snoc_pair measurable_snd
          measurable_fst))).lintegral_prod_right'
    change ∫⁻ y, g_y y ∂ν.withDensity π = _
    rw [lintegral_withDensity_eq_lintegral_mul ν hπ_meas hg_y]
    refine lintegral_congr fun y ↦ ?_
    rw [Pi.mul_apply, ← lintegral_const_mul (π y)
      ((Finset.measurable_prod _ fun i _ ↦ hπ_meas.comp (measurable_pi_apply i)).mul
        (hF.comp (measurable_snoc_pair measurable_id measurable_const)))
      (f := fun x ↦ (∏ i : Fin m, π (x i)) * F (Fin.snoc x y))]
    exact lintegral_congr fun x ↦ by
      rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring

private lemma lintegral_pi_withDensity_cancel {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [SigmaFinite ν] {π : S → ℝ≥0∞} (hπ_meas : Measurable π) [SigmaFinite (ν.withDensity π)]
    {B : Set S} (hπ_pos : ∀ x ∈ B, π x ≠ 0) (hπ_top : ∀ x ∈ B, π x ≠ ⊤) :
    ∀ (m : ℕ) {F : (Fin m → S) → ℝ≥0∞}, Measurable F → (∀ t, (∃ i, t i ∉ B) → F t = 0) →
      ∫⁻ t : Fin m → S, (∏ i : Fin m, (π (t i))⁻¹) * F t ∂Measure.pi (fun _ ↦ ν.withDensity π) =
        ∫⁻ t : Fin m → S, F t ∂Measure.pi (fun _ ↦ ν)
  | 0, F, hF, _ => by
    have h0 : Measurable fun t : Fin 0 → S ↦ (∏ i : Fin 0, (π (t i))⁻¹) * F t :=
      (Finset.measurable_prod _ fun i _ ↦ (hπ_meas.comp (measurable_pi_apply i)).inv).mul hF
    rw [pi_zero_eq_dirac (ν.withDensity π), pi_zero_eq_dirac ν,
      lintegral_dirac' Fin.elim0 h0, lintegral_dirac' Fin.elim0 hF]; simp
  | m + 1, F, hF, hF_supp => by
    have hprodF : Measurable fun t : Fin (m + 1) → S ↦
        (∏ i : Fin (m + 1), (π (t i))⁻¹) * F t :=
      (Finset.measurable_prod _ fun i _ ↦ (hπ_meas.comp (measurable_pi_apply i)).inv).mul hF
    rw [lintegral_pi_withDensity_eq ν hπ_meas (m + 1) hprodF]
    refine lintegral_congr fun t ↦ ?_; by_cases ht : ∀ i, t i ∈ B
    · rw [← mul_assoc, ← Finset.prod_mul_distrib,
        Finset.prod_eq_one fun i _ ↦ ENNReal.mul_inv_cancel (hπ_pos _ (ht i)) (hπ_top _ (ht i)),
        one_mul]
    · push Not at ht; rw [hF_supp t ht, mul_zero, mul_zero]

/-- General `π`-intensity Poisson-reference density representation on a Polish metric Borel space
with boundedly finite `ν.withDensity π`: if `P` has local Janossy density `j` on bounded
measurable `B` with respect to `ν`, then `P.map (PointConfig.window B)` has density
`ω ↦ j ω * (∏' x : ω.pts, (π x.1)⁻¹) * (expNegENNReal (∫⁻ u in B, π u ∂ν))⁻¹`
with respect to `windowPoissonConfigMeasure 1 (ν.withDensity π) B`. -/
theorem map_window_eq_withDensity_windowPoisson_withDensity_of_isBounded_lt_top {S : Type*}
    [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (ν : Measure S)
    [SigmaFinite ν] [NullSingletonClass ν] {B : Set S} (hBb : Bornology.IsBounded B)
    (hBm : MeasurableSet B) {π : S → ℝ≥0∞} (hπ_meas : Measurable π)
    [SigmaFinite (ν.withDensity π)] (hνπ_bdd : ∀ Λ, IsBounded Λ → (ν.withDensity π) Λ < ⊤)
    (hπ_pos : ∀ x ∈ B, π x ≠ 0) (hπ_top : ∀ x ∈ B, π x ≠ ⊤)
    {P : Measure (PointConfig S)} {j : PointConfig S → ℝ≥0∞} (hj : HasLocalJanossyDensity ν P B j) :
    P.map (PointConfig.window B) =
      (windowPoissonConfigMeasure 1 (ν.withDensity π) B).withDensity
        (fun ω ↦ j ω * (∏' x : ω.pts, (π x.1)⁻¹) *
          (expNegENNReal (∫⁻ u in B, π u ∂ν))⁻¹) := by
  have hj' := (hasLocalJanossyDensity_def ν P B j).mp hj
  have : NullSingletonClass (ν.withDensity π) := nullSingletonClass_withDensity ν π
  let ν' : Measure S := ν.withDensity π
  let c : ℝ≥0∞ := expNegENNReal (∫⁻ u in B, π u ∂ν)
  have hB_int_ne_top : ∫⁻ u in B, π u ∂ν ≠ ⊤ := by
    rw [← withDensity_apply π hBm]; exact (hνπ_bdd B hBb).ne
  have hc0 : c ≠ 0 := (expNegENNReal_pos_iff.mpr hB_int_ne_top).ne'
  have hc_top : c ≠ ⊤ := expNegENNReal_ne_top _
  let dens : PointConfig S → ℝ≥0∞ := fun ω ↦ j ω * (∏' x : ω.pts, (π x.1)⁻¹) * c⁻¹
  have hdens_meas : Measurable dens := by
    rw [show dens = fun ω ↦ j ω * ({η : PointConfig S | η.pts ⊆ B}.indicator
        (fun η ↦ ∏' x : η.pts, (π x.1)⁻¹) ω) * c⁻¹ from funext fun ω ↦ by
      by_cases hω : ω.pts ⊆ B <;> simp [dens, hω, hj'.2.1]]
    exact (hj'.1.mul (measurable_tprod_subset hBb hBm hπ_meas.inv)).mul measurable_const
  refine Measure.ext_of_lintegral _ fun G hG ↦ ?_
  rw [lintegral_map hG (measurable_window_of_measurableSet hBm), hj'.2.2 hG,
    lintegral_withDensity_eq_lintegral_mul _ hdens_meas hG]
  let H : PointConfig S → ℝ≥0∞ := fun ω ↦ dens ω * G ω
  have hH_meas : Measurable H := hdens_meas.mul hG
  have hwin_ae : ∀ᵐ ω ∂windowPoissonConfigMeasure 1 ν' B, ω.window B = ω :=
    ae_window_eq_self_windowPoissonConfigMeasure_of_isBounded_lt_top 1 ν' hBm
  rw [show (dens * G : PointConfig S → ℝ≥0∞) = H from rfl,
    lintegral_congr_ae (hwin_ae.mono fun ω hω ↦ show H ω = H (ω.window B) by rw [hω]),
    lintegral_windowPoisson_eq_tsum_pi ν' hνπ_bdd hBb hBm hH_meas]
  refine tsum_congr fun m ↦ ?_
  let F_m : (Fin m → S) → ℝ≥0∞ :=
    (distinctTuples m B).indicator (fun t ↦ j (configOfTuple t) * G (configOfTuple t))
  have hFm_meas : Measurable F_m := ((hj'.1.comp (measurable_configOfTuple m)).mul
    (hG.comp (measurable_configOfTuple m))).indicator (measurableSet_distinctTuples m hBm)
  have hFm_supp : ∀ t, (∃ i, t i ∉ B) → F_m t = 0 := fun t ⟨i, hi⟩ ↦
    indicator_of_notMem (fun ht ↦ hi ((mem_distinctTuples_iff.mp ht).2 ⟨i, rfl⟩)) _
  rw [show ν' B = ∫⁻ u in B, π u ∂ν from withDensity_apply π hBm, mul_assoc]; congr 1
  calc (∫⁻ t : Fin m → S in distinctTuples m B,
        j (configOfTuple t) * G (configOfTuple t) ∂Measure.pi (fun _ ↦ ν))
      = ∫⁻ t : Fin m → S, F_m t ∂Measure.pi (fun _ ↦ ν) :=
          (lintegral_indicator (measurableSet_distinctTuples m hBm) _).symm
    _ = ∫⁻ t : Fin m → S, (∏ i : Fin m, (π (t i))⁻¹) * F_m t ∂Measure.pi (fun _ ↦ ν') :=
          (lintegral_pi_withDensity_cancel ν hπ_meas hπ_pos hπ_top m hFm_meas hFm_supp).symm
    _ = ∫⁻ t : Fin m → S, c * (distinctTuples m B).indicator (fun t ↦ H (configOfTuple t)) t
          ∂Measure.pi (fun _ ↦ ν') := by
          refine lintegral_congr fun t ↦ ?_; by_cases ht : t ∈ distinctTuples m B
          · have htprod :
                (∏' x : (configOfTuple t).pts, (π x.1)⁻¹) = ∏ i : Fin m, (π (t i))⁻¹ := by
              change (∏' x : range t, (π x.1)⁻¹) = ∏ i : Fin m, (π (t i))⁻¹
              rw [← (equivRange (mem_distinctTuples_iff.mp ht).1).tprod_eq, tprod_fintype]; rfl
            dsimp only [F_m, H, dens]; rw [indicator_of_mem ht, indicator_of_mem ht, htprod]
            calc (∏ i, (π (t i))⁻¹) * (j (configOfTuple t) * G (configOfTuple t))
                = (c * c⁻¹) *
                    ((∏ i, (π (t i))⁻¹) * (j (configOfTuple t) * G (configOfTuple t))) := by
                    rw [ENNReal.mul_inv_cancel hc0 hc_top, one_mul]
              _ = c * (j (configOfTuple t) * (∏ i, (π (t i))⁻¹) * c⁻¹ *
                    G (configOfTuple t)) := by ring
          · simp [F_m, indicator_of_notMem ht]
    _ = c * ∫⁻ t : Fin m → S in distinctTuples m B,
          H (configOfTuple t) ∂Measure.pi (fun _ ↦ ν') := by
          have hm1 : Measurable fun t : Fin m → S ↦
              (distinctTuples m B).indicator (fun t ↦ H (configOfTuple t)) t :=
            (hH_meas.comp (measurable_configOfTuple m)).indicator
              (measurableSet_distinctTuples m hBm)
          rw [lintegral_const_mul c hm1,
            lintegral_indicator (measurableSet_distinctTuples m hBm)
              (fun t ↦ H (configOfTuple t))]

/-- General `π`-intensity Poisson-reference density representation: if `P` has local Janossy
density `j` on bounded measurable `B` with respect to `ν`, then `P.map (PointConfig.window B)`
has density `ω ↦ j ω * (∏' x : ω.pts, (π x.1)⁻¹) * (expNegENNReal (∫⁻ u in B, π u ∂ν))⁻¹`
with respect to `windowPoissonConfigMeasure 1 (ν.withDensity π) B`. -/
theorem map_window_eq_withDensity_windowPoisson_withDensity {S : Type*} [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (ν : Measure S)
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] {B : Set S} (hBb : Bornology.IsBounded B)
    (hBm : MeasurableSet B) {π : S → ℝ≥0∞} (hπ_meas : Measurable π)
    [IsLocallyFiniteMeasure (ν.withDensity π)] (hπ_pos : ∀ x ∈ B, π x ≠ 0)
    (hπ_top : ∀ x ∈ B, π x ≠ ⊤) {P : Measure (PointConfig S)} {j : PointConfig S → ℝ≥0∞}
    (hj : HasLocalJanossyDensity ν P B j) :
    P.map (PointConfig.window B) =
      (windowPoissonConfigMeasure 1 (ν.withDensity π) B).withDensity
        (fun ω ↦ j ω * (∏' x : ω.pts, (π x.1)⁻¹) *
          (expNegENNReal (∫⁻ u in B, π u ∂ν))⁻¹) :=
  map_window_eq_withDensity_windowPoisson_withDensity_of_isBounded_lt_top ν hBb hBm hπ_meas
    (isBounded_lt_top_of_isLocallyFinite (ν.withDensity π)) hπ_pos hπ_top hj

/-- Unit-rate Poisson-reference density representation on a Polish metric Borel space with
boundedly finite `ν`. -/
theorem map_window_eq_withDensity_windowPoisson_of_isBounded_lt_top {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (ν : Measure S) [SigmaFinite ν]
    (hν_bdd : ∀ Λ, IsBounded Λ → ν Λ < ⊤) [NullSingletonClass ν] {B : Set S}
    (hBb : Bornology.IsBounded B) (hBm : MeasurableSet B) {P : Measure (PointConfig S)}
    {j : PointConfig S → ℝ≥0∞} (hj : HasLocalJanossyDensity ν P B j) :
    P.map (PointConfig.window B) =
      (windowPoissonConfigMeasure 1 ν B).withDensity
        (fun ω ↦ j ω * (expNegENNReal (ν B))⁻¹) := by
  have h1 : ν.withDensity (fun _ : S ↦ (1 : ℝ≥0∞)) = ν := withDensity_one
  have : SigmaFinite (ν.withDensity (fun _ : S ↦ (1 : ℝ≥0∞))) := by rw [h1]; infer_instance
  have hν1_bdd : ∀ Λ, IsBounded Λ → (ν.withDensity (fun _ : S ↦ (1 : ℝ≥0∞))) Λ < ⊤ := by
    simpa [h1] using hν_bdd
  have hgen := map_window_eq_withDensity_windowPoisson_withDensity_of_isBounded_lt_top ν hBb hBm
    (π := fun _ ↦ (1 : ℝ≥0∞)) measurable_const hν1_bdd (fun _ _ ↦ one_ne_zero)
    (fun _ _ ↦ ENNReal.one_ne_top) hj
  rw [hgen, windowPoissonConfigMeasure_congr 1 h1 B]; congr 1; ext ω; simp

/-- Unit-rate Poisson-reference density representation: if `P` has local Janossy density `j` on
bounded measurable `B` with respect to `ν`, then `P.map (PointConfig.window B)` has density
`ω ↦ j ω * (expNegENNReal (ν B))⁻¹` with respect to `windowPoissonConfigMeasure 1 ν B`. -/
theorem map_window_eq_withDensity_windowPoisson {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (ν : Measure S) [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] {B : Set S} (hBb : Bornology.IsBounded B) (hBm : MeasurableSet B)
    {P : Measure (PointConfig S)} {j : PointConfig S → ℝ≥0∞}
    (hj : HasLocalJanossyDensity ν P B j) :
    P.map (PointConfig.window B) =
      (windowPoissonConfigMeasure 1 ν B).withDensity
        (fun ω ↦ j ω * (expNegENNReal (ν B))⁻¹) :=
  map_window_eq_withDensity_windowPoisson_of_isBounded_lt_top ν
    (isBounded_lt_top_of_isLocallyFinite ν) hBb hBm hj

/-- Local Janossy density of a Poisson process with intensity `ν.withDensity ρ` on bounded
measurable `B` in a Polish metric Borel space with boundedly finite `ν.withDensity ρ`. -/
theorem hasLocalJanossyDensity_poisson_withDensity_of_isBounded_lt_top {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (ν : Measure S) [SigmaFinite ν]
    [NullSingletonClass ν] {B : Set S} (hBb : Bornology.IsBounded B) (hBm : MeasurableSet B)
    {ρ : S → ℝ≥0∞} (hρ_meas : Measurable ρ) [SigmaFinite (ν.withDensity ρ)]
    (hνρ_bdd : ∀ Λ, IsBounded Λ → (ν.withDensity ρ) Λ < ⊤) :
    HasLocalJanossyDensity ν (windowPoissonConfigMeasure 1 (ν.withDensity ρ) B) B
      (fun η ↦ {η' : PointConfig S | η'.pts ⊆ B}.indicator
        (fun η' ↦ expNegENNReal (∫⁻ u in B, ρ u ∂ν) * ∏' x : η'.pts, ρ x.1) η) := by
  have : NullSingletonClass (ν.withDensity ρ) := nullSingletonClass_withDensity ν ρ
  let ν' := ν.withDensity ρ
  let c : ℝ≥0∞ := expNegENNReal (∫⁻ u in B, ρ u ∂ν)
  let S_sub : Set (PointConfig S) := {η' : PointConfig S | η'.pts ⊆ B}
  let j : PointConfig S → ℝ≥0∞ := S_sub.indicator (fun η' ↦ c * ∏' x : η'.pts, ρ x.1)
  have hj_meas : Measurable j := by
    rw [show j = fun η ↦ c * S_sub.indicator (fun η' ↦ ∏' x : η'.pts, ρ x.1) η from
      funext fun η ↦ by by_cases hη : η ∈ S_sub <;> simp [j, hη]]
    exact measurable_const.mul (measurable_tprod_subset hBb hBm hρ_meas)
  refine ⟨hj_meas, fun ω hω ↦ indicator_of_notMem hω _, fun G hG ↦ ?_⟩
  rw [lintegral_windowPoisson_eq_tsum_pi ν' hνρ_bdd hBb hBm hG,
    show ν' B = ∫⁻ u in B, ρ u ∂ν from withDensity_apply ρ hBm]
  refine tsum_congr fun m ↦ ?_; rw [mul_assoc]; congr 1
  let g_m : (Fin m → S) → ℝ≥0∞ :=
    (distinctTuples m B).indicator (fun t ↦ c * G (configOfTuple t))
  have hm1 : Measurable fun t : Fin m → S ↦
      (distinctTuples m B).indicator (fun t ↦ G (configOfTuple t)) t :=
    (hG.comp (measurable_configOfTuple m)).indicator (measurableSet_distinctTuples m hBm)
  calc c * ∫⁻ t : Fin m → S in distinctTuples m B,
          G (configOfTuple t) ∂Measure.pi (fun _ ↦ ν')
      = ∫⁻ t : Fin m → S, g_m t ∂Measure.pi (fun _ ↦ ν') := by
        rw [← lintegral_indicator (measurableSet_distinctTuples m hBm)
            (fun t ↦ G (configOfTuple t)), ← lintegral_const_mul c hm1]
        exact lintegral_congr fun t ↦ by by_cases ht : t ∈ distinctTuples m B <;> simp [g_m, ht]
    _ = ∫⁻ t : Fin m → S, (∏ i : Fin m, ρ (t i)) * g_m t ∂Measure.pi (fun _ ↦ ν) :=
        lintegral_pi_withDensity_eq ν hρ_meas m ((measurable_const.mul
          (hG.comp (measurable_configOfTuple m))).indicator (measurableSet_distinctTuples m hBm))
    _ = ∫⁻ t : Fin m → S in distinctTuples m B, j (configOfTuple t) * G (configOfTuple t)
          ∂Measure.pi (fun _ ↦ ν) := by
        rw [← lintegral_indicator (measurableSet_distinctTuples m hBm)
          (fun t ↦ j (configOfTuple t) * G (configOfTuple t))]
        refine lintegral_congr fun t ↦ ?_; by_cases ht : t ∈ distinctTuples m B
        · have htprod : (∏' x : (configOfTuple t).pts, ρ x.1) = ∏ i : Fin m, ρ (t i) := by
            change (∏' x : range t, ρ x.1) = ∏ i : Fin m, ρ (t i)
            rw [← (equivRange (mem_distinctTuples_iff.mp ht).1).tprod_eq, tprod_fintype]; rfl
          dsimp only [g_m, j]; rw [indicator_of_mem ht, indicator_of_mem ht,
            indicator_of_mem (show configOfTuple t ∈ S_sub from (mem_distinctTuples_iff.mp ht).2),
            htprod]; ring
        · simp [g_m, indicator_of_notMem ht]

/-- Local Janossy density of a Poisson process with intensity `ν.withDensity ρ` on bounded
measurable `B`. -/
theorem hasLocalJanossyDensity_poisson_withDensity {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (ν : Measure S) [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] {B : Set S} (hBb : Bornology.IsBounded B) (hBm : MeasurableSet B)
    {ρ : S → ℝ≥0∞} (hρ_meas : Measurable ρ) [IsLocallyFiniteMeasure (ν.withDensity ρ)] :
    HasLocalJanossyDensity ν (windowPoissonConfigMeasure 1 (ν.withDensity ρ) B) B
      (fun η ↦ {η' : PointConfig S | η'.pts ⊆ B}.indicator
        (fun η' ↦ expNegENNReal (∫⁻ u in B, ρ u ∂ν) * ∏' x : η'.pts, ρ x.1) η) :=
  hasLocalJanossyDensity_poisson_withDensity_of_isBounded_lt_top ν hBb hBm hρ_meas
    (isBounded_lt_top_of_isLocallyFinite (ν.withDensity ρ))

/-- Counterexample showing that the unweighted Poisson-reference density formula requires the
Radon–Nikodym product factor `∏' x : ω.pts, (π x.1)⁻¹` whenever `π ≢ 1`: for unit-rate Poisson
`P` on `B = [0, 1] ⊆ ℝ` and constant intensity `π ≡ 2` (represented by
`windowPoissonConfigMeasure 2 volume B`), the unweighted density
`j ω * (expNegENNReal (∫⁻ _ in B, (2 : ℝ≥0∞) ∂volume))⁻¹` integrates to `exp 1 ≠ 1`, hence
cannot equal `P.map (PointConfig.window B)`. -/
theorem poissonDensity_unweighted_counterexample_real :
    let B : Set ℝ := Icc 0 1
    let P : Measure (PointConfig ℝ) := windowPoissonConfigMeasure 1 (volume : Measure ℝ) B
    let j : PointConfig ℝ → ℝ≥0∞ := fun ω ↦
      {η : PointConfig ℝ | η.pts ⊆ B}.indicator (fun _ ↦ expNegENNReal (volume B)) ω
    HasLocalJanossyDensity volume P B j ∧
      ((windowPoissonConfigMeasure 2 (volume : Measure ℝ) B).withDensity
        (fun ω ↦ j ω * (expNegENNReal (∫⁻ _ in B, (2 : ℝ≥0∞) ∂volume))⁻¹)) Set.univ ≠
        (P.map (PointConfig.window B)) Set.univ := by
  intro B P j
  have hBm : MeasurableSet B := measurableSet_Icc
  have h1 : volume.withDensity (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = volume := withDensity_one
  have : IsLocallyFiniteMeasure (volume.withDensity (fun _ : ℝ ↦ (1 : ℝ≥0∞))) := by
    rw [h1]; infer_instance
  have hj1 := hasLocalJanossyDensity_poisson_withDensity (volume : Measure ℝ)
    (Metric.isBounded_Icc 0 1) hBm (ρ := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  rw [windowPoissonConfigMeasure_congr 1 h1 B] at hj1
  refine ⟨by simpa [B, P, j] using hj1, ?_⟩
  let P_pi : Measure (PointConfig ℝ) := windowPoissonConfigMeasure 2 (volume : Measure ℝ) B
  have hP_pi_sub : P_pi {ω : PointConfig ℝ | ω.pts ⊆ B} = 1 :=
    le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ)
      ((windowPoissonConfigMeasure_window_eq_self 2 (volume : Measure ℝ) hBm).symm.trans_le
        (measure_mono fun ω hω x hx ↦ by rw [← hω, PointConfig.pts_window] at hx; exact hx.2))
  have hvol : volume B = 1 := by simp [B, Real.volume_Icc]
  have hae_val : (fun ω ↦ j ω * (expNegENNReal (∫⁻ _ in B, (2 : ℝ≥0∞) ∂volume))⁻¹) =ᵐ[P_pi]
      fun _ ↦ ENNReal.ofReal (Real.exp 1) := by
    filter_upwards [(ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_pts_subset hBm)).mpr
      hP_pi_sub))] with ω hω
    dsimp only [j]
    rw [show ∫⁻ _ in B, (2 : ℝ≥0∞) ∂volume = 2 by simp [hvol], indicator_of_mem hω, hvol,
      expNegENNReal_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h ENNReal.one_ne_top),
      ENNReal.toReal_one, inv_expNegENNReal (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
      ENNReal.toReal_ofNat, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; norm_num
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_congr_ae hae_val,
    lintegral_const, measure_univ, mul_one,
    Measure.map_apply (measurable_window_of_measurableSet hBm) MeasurableSet.univ,
    preimage_univ, measure_univ]
  intro h_eq; have h_real := congrArg ENNReal.toReal h_eq
  rw [ENNReal.toReal_ofReal (Real.exp_pos 1).le, ENNReal.toReal_one] at h_real
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

/-- Counterexample showing that the Poisson-density Papangelou ratio requires dividing by `π(u)`
when `π ≢ 1`: for unit-rate Poisson `P` on `B = [0, 1]` and reference intensity `π ≡ 2`, the
density `f` of `P.map (window B)` wrt `Π_π` has ratio `f({0} | B) / f(∅ | B) = 1/2 ≠ 1`. -/
theorem papangelouFinite_unweighted_pi_counterexample_real :
    let B : Set ℝ := Icc 0 1
    let P : Measure (PointConfig ℝ) := windowPoissonConfigMeasure 1 (volume : Measure ℝ) B
    let j : PointConfig ℝ → ℝ≥0∞ := fun ω ↦
      {η : PointConfig ℝ | η.pts ⊆ B}.indicator (fun _ ↦ expNegENNReal (volume B)) ω
    let f : PointConfig ℝ → ℝ≥0∞ := fun ω ↦
      j ω * (∏' _ : ω.pts, (2 : ℝ≥0∞)⁻¹) * (expNegENNReal (∫⁻ _ in B, (2 : ℝ≥0∞) ∂volume))⁻¹
    P.map (PointConfig.window B) =
        (windowPoissonConfigMeasure 2 (volume : Measure ℝ) B).withDensity f ∧
      f ((PointConfig.empty.erasePt 0).insertPt 0) / f (PointConfig.empty.erasePt 0) ≠ 1 := by
  intro B P j f
  have hBm : MeasurableSet B := measurableSet_Icc
  have h1 : volume.withDensity (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = volume := withDensity_one
  have : IsLocallyFiniteMeasure (volume.withDensity (fun _ : ℝ ↦ (1 : ℝ≥0∞))) := by
    rw [h1]; infer_instance
  have h2_eq : volume.withDensity (fun _ : ℝ ↦ (2 : ℝ≥0∞)) = (2 : ℝ≥0) • volume := by
    rw [withDensity_const]; ext s _; simp
  have : IsLocallyFiniteMeasure (volume.withDensity (fun _ : ℝ ↦ (2 : ℝ≥0∞))) := by
    rw [h2_eq]; exact Measure.isLocallyFiniteMeasure_smul volume ENNReal.coe_ne_top
  have hj1 := hasLocalJanossyDensity_poisson_withDensity (volume : Measure ℝ)
    (Metric.isBounded_Icc 0 1) hBm (ρ := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  rw [windowPoissonConfigMeasure_congr 1 h1 B] at hj1
  have hj : HasLocalJanossyDensity volume P B j := by simpa [B, P, j] using hj1
  have hdens :=
    map_window_eq_withDensity_windowPoisson_withDensity volume (Metric.isBounded_Icc 0 1)
      hBm (π := fun _ ↦ (2 : ℝ≥0∞)) measurable_const (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) hj
  rw [windowPoissonConfigMeasure_one_smul 2 h2_eq hBm] at hdens
  refine ⟨hdens, ?_⟩
  have h0B : (0 : ℝ) ∈ B := ⟨le_rfl, zero_le_one⟩
  have hvol : volume B = 1 := by simp [B, Real.volume_Icc]
  have hce : expNegENNReal (∫⁻ _ in B, (2 : ℝ≥0∞) ∂volume) ≠ 0 := by simp [hvol]
  have hcet : expNegENNReal (∫⁻ _ in B, (2 : ℝ≥0∞) ∂volume) ≠ ⊤ := expNegENNReal_ne_top _
  have hts1 : (∏' _ : (PointConfig.singleton (0 : ℝ)).pts, (2 : ℝ≥0∞)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
    let e : (PointConfig.singleton (0 : ℝ)).pts ≃ Fin 1 :=
      ⟨fun _ ↦ 0, fun _ ↦ ⟨0, by simp⟩, fun y ↦ Subtype.ext (Eq.symm (by simpa using y.2)),
        fun i ↦ (Fin.eq_zero i).symm⟩
    rw [← e.symm.tprod_eq (fun _ : (PointConfig.singleton (0 : ℝ)).pts ↦ (2 : ℝ≥0∞)⁻¹),
      tprod_fintype]; simp
  simp only [f, PointConfig.erasePt_empty, PointConfig.insertPt_empty]
  rw [show j (PointConfig.singleton 0) = expNegENNReal 1 by simp [j, hvol, h0B],
    show j PointConfig.empty = expNegENNReal 1 by simp [j, hvol], hts1,
    show (∏' _ : (PointConfig.empty : PointConfig ℝ).pts, (2 : ℝ≥0∞)⁻¹) = 1 by simp, mul_one]
  intro heq
  have hc0 : expNegENNReal 1 * (expNegENNReal (∫⁻ _ in B, (2 : ℝ≥0∞) ∂volume))⁻¹ ≠ 0 :=
    mul_ne_zero (by simp) (ENNReal.inv_ne_zero.mpr hcet)
  have hct : expNegENNReal 1 * (expNegENNReal (∫⁻ _ in B, (2 : ℝ≥0∞) ∂volume))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (expNegENNReal_ne_top _) (ENNReal.inv_ne_top.mpr hce)
  rw [mul_right_comm _ (2 : ℝ≥0∞)⁻¹, div_eq_mul_inv, mul_assoc _ (2 : ℝ≥0∞)⁻¹,
    mul_comm (2 : ℝ≥0∞)⁻¹ _, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul] at heq
  norm_num at heq

/-- Energy-form local Janossy density `j_θ(ω | B) = 1{ω ⊆ B} * exp(-E(ω)) / Z` for extended-real
energies `E : PointConfig S → EReal` (covering real-valued negative energies and hard-core `⊤`). -/
def energyJanossy {S : Type*} [Bornology S] (E : PointConfig S → EReal) (Z : ℝ≥0∞)
    (B : Set S) (ω : PointConfig S) : ℝ≥0∞ := by
  classical exact if ω.pts ⊆ B then Z⁻¹ * EReal.exp (-E ω) else 0

/-- Defining equation for `energyJanossy`. -/
theorem energyJanossy_def {S : Type*} [Bornology S] (E : PointConfig S → EReal) (Z : ℝ≥0∞)
    (B : Set S) (ω : PointConfig S) :
    energyJanossy E Z B ω = by
      classical exact if ω.pts ⊆ B then Z⁻¹ * EReal.exp (-E ω) else 0 := (rfl)

/-- Finite-volume Papangelou conditional intensity ratio representation: for `u ∈ B`,
`ω \ {u} ⊆ B`, and `0 < Z < ∞`, the partition function `Z` cancels in
`j((ω \ {u}) ∪ {u} | B) / j(ω \ {u} | B)`, yielding `exp(-E(ω ∪ {u})) / exp(-E(ω \ {u}))`. -/
theorem papangelouRatio_energy {S : Type*} [Bornology S] (E : PointConfig S → EReal) {Z : ℝ≥0∞}
    (hZ0 : Z ≠ 0) (hZtop : Z ≠ ⊤) {B : Set S} {u : S} (huB : u ∈ B) {ω : PointConfig S}
    (hωB : (ω.erasePt u).pts ⊆ B) :
    energyJanossy E Z B ((ω.erasePt u).insertPt u) / energyJanossy E Z B (ω.erasePt u) =
      EReal.exp (-E (ω.insertPt u)) / EReal.exp (-E (ω.erasePt u)) := by
  classical
  have hins_sub : (ω.insertPt u).pts ⊆ B := fun y hy ↦ by
    rcases mem_insert_iff.mp (PointConfig.pts_insertPt u ω ▸ hy) with rfl | hyω
    · exact huB
    · by_cases hyu : y = u
      · exact hyu ▸ huB
      · exact hωB (by rw [PointConfig.pts_erasePt]; exact ⟨hyω, hyu⟩)
  rw [show (ω.erasePt u).insertPt u = ω.insertPt u from by
      ext y; simp [PointConfig.pts_insertPt, PointConfig.pts_erasePt],
    energyJanossy_def, energyJanossy_def, ite_eq_left_iff.mpr (fun h ↦ absurd hins_sub h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hωB h), div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hZtop))
      (Or.inl (ENNReal.inv_ne_top.mpr hZ0)), inv_inv]
  calc Z⁻¹ * EReal.exp (-E (ω.insertPt u)) * (Z * (EReal.exp (-E (ω.erasePt u)))⁻¹)
      = (Z⁻¹ * Z) * (EReal.exp (-E (ω.insertPt u)) *
          (EReal.exp (-E (ω.erasePt u)))⁻¹) := by ring
    _ = EReal.exp (-E (ω.insertPt u)) * (EReal.exp (-E (ω.erasePt u)))⁻¹ := by
        rw [ENNReal.inv_mul_cancel hZ0 hZtop, one_mul]

/-- Real-exponential form of `papangelouRatio_energy` for real-valued energies `E : PointConfig S →
ℝ`. -/
theorem papangelouRatio_energy_real {S : Type*} [Bornology S] (E : PointConfig S → ℝ)
    {Z : ℝ≥0∞} (hZ0 : Z ≠ 0) (hZtop : Z ≠ ⊤) {B : Set S} {u : S} (huB : u ∈ B)
    {ω : PointConfig S} (hωB : (ω.erasePt u).pts ⊆ B) :
    energyJanossy (fun η ↦ (E η : EReal)) Z B ((ω.erasePt u).insertPt u) /
        energyJanossy (fun η ↦ (E η : EReal)) Z B (ω.erasePt u) =
      ENNReal.ofReal (Real.exp (-E (ω.insertPt u) + E (ω.erasePt u))) := by
  rw [papangelouRatio_energy (fun η ↦ (E η : EReal)) hZ0 hZtop huB hωB,
    ← EReal.coe_neg, ← EReal.coe_neg, EReal.exp_coe, EReal.exp_coe,
    div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]

/-- Counterexample showing why the energy-difference Papangelou formula requires `ω.erasePt u` in
the second term when `u ∈ ω.pts`: for the Poisson process `P` of rate `1/2` on `B = [0, 1]`
(with `E ω = (ω.pts ∩ B).ncard * log 2` and `Z = exp(1/2)`), at `ω = {0}` and `u = 0`,
`exp(-E(ω ∪ {u})) / exp(-E(ω)) = 1` whereas the true Papangelou intensity is `1/2`. -/
theorem papangelouFinite_without_erase_counterexample_real :
    let B : Set ℝ := Icc 0 1
    let P : Measure (PointConfig ℝ) := windowPoissonConfigMeasure (1 / 2) (volume : Measure ℝ) B
    let E : PointConfig ℝ → EReal :=
      fun ω ↦ (((ω.pts ∩ B).ncard : ℝ) * Real.log 2 : ℝ)
    let Z : ℝ≥0∞ := (expNegENNReal (1 / 2))⁻¹
    let ω : PointConfig ℝ := PointConfig.singleton 0
    HasLocalJanossyDensity volume P B (energyJanossy E Z B) ∧
      energyJanossy E Z B ((ω.erasePt 0).insertPt 0) / energyJanossy E Z B (ω.erasePt 0) =
        (1 / 2 : ℝ≥0∞) ∧
      EReal.exp (-E (ω.insertPt 0)) / EReal.exp (-E ω) ≠ (1 / 2 : ℝ≥0∞) := by
  intro B P E Z ω
  have hBm : MeasurableSet B := measurableSet_Icc
  have hvol : volume B = 1 := by simp [B, Real.volume_Icc]
  have hsmul : (volume.withDensity (fun _ : ℝ ↦ (1 / 2 : ℝ≥0∞))) = (1 / 2 : ℝ≥0) • volume := by
    rw [withDensity_const]; ext s _; simp
  have : IsLocallyFiniteMeasure (volume.withDensity (fun _ : ℝ ↦ (1 / 2 : ℝ≥0∞))) := by
    rw [hsmul]; exact Measure.isLocallyFiniteMeasure_smul volume ENNReal.coe_ne_top
  have hj := hasLocalJanossyDensity_poisson_withDensity (volume : Measure ℝ)
    (Metric.isBounded_Icc 0 1) hBm (ρ := fun _ ↦ (1 / 2 : ℝ≥0∞)) measurable_const
  rw [windowPoissonConfigMeasure_one_smul (1 / 2) hsmul hBm] at hj
  have hjeq : (fun η ↦ {η' : PointConfig ℝ | η'.pts ⊆ B}.indicator
      (fun η' ↦ expNegENNReal (∫⁻ _ in B, (1 / 2 : ℝ≥0∞) ∂volume) *
        ∏' _ : η'.pts, (1 / 2 : ℝ≥0∞)) η) = energyJanossy E Z B := by
    ext η; classical
    rw [energyJanossy_def]; by_cases hη : η.pts ⊆ B
    · have : Finite η.pts := (η.finite_inter (Metric.isBounded_Icc 0 1)).subset
        (subset_inter Subset.rfl hη)
      let : Fintype η.pts := Fintype.ofFinite η.pts
      have hcard : (η.pts ∩ B).ncard = Fintype.card η.pts := by
        rw [inter_eq_left.mpr hη, Set.fintypeCard_eq_ncard]
      have hprod : (∏' _ : η.pts, (1 / 2 : ℝ≥0∞)) = EReal.exp (-E η) := by
        rw [tprod_fintype, Finset.prod_const, Finset.card_univ, ← hcard]; dsimp only [E]
        rw [← EReal.coe_neg, EReal.exp_coe, neg_mul_eq_mul_neg, Real.exp_nat_mul, Real.exp_neg,
          Real.exp_log (by norm_num), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
      rw [indicator_of_mem hη, ite_eq_left_iff.mpr (fun h ↦ absurd hη h), setLIntegral_const,
        hvol, mul_one, hprod, inv_inv, mul_comm]
    · simp [hη]
  rw [hjeq] at hj
  have hZ0 : Z ≠ 0 := ENNReal.inv_ne_zero.mpr (expNegENNReal_ne_top _)
  have hZtop : Z ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
  have h0B : (0 : ℝ) ∈ B := ⟨le_rfl, zero_le_one⟩
  have hins0 : ω.insertPt 0 = ω := PointConfig.insertPt_of_mem (by simp [ω])
  have hω_er : ω.erasePt 0 = PointConfig.empty := by ext x; simp [ω]
  refine ⟨hj, ?_, ?_⟩
  · rw [papangelouRatio_energy E hZ0 hZtop h0B (by simp [ω]), hins0, hω_er]
    simp only [E, ω, PointConfig.pts_empty, empty_inter, ncard_empty, Nat.cast_zero, zero_mul,
      EReal.coe_zero, neg_zero, EReal.exp_zero, div_one, PointConfig.pts_singleton,
      inter_eq_left.mpr (singleton_subset_iff.mpr h0B), ncard_singleton, Nat.cast_one, one_mul]
    rw [← EReal.coe_neg, EReal.exp_coe, Real.exp_neg, Real.exp_log (by norm_num),
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
  · have hE_ne0 : EReal.exp (-E ω) ≠ 0 := by
      dsimp only [E]; rw [← EReal.coe_neg, EReal.exp_coe]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hE_neTop : EReal.exp (-E ω) ≠ ⊤ := by
      dsimp only [E]; rw [← EReal.coe_neg, EReal.exp_coe]; exact ENNReal.ofReal_ne_top
    rw [hins0, ENNReal.div_self hE_ne0 hE_neTop]
    intro h; have := congrArg ENNReal.toReal h; norm_num at this

/-- Parametric log-likelihood function `l(θ; ω) = log j_θ(ω)`. -/
def logLikelihood {S Θ : Type*} [Bornology S] (j : Θ → PointConfig S → ℝ≥0∞)
    (θ : Θ) (ω : PointConfig S) : ℝ := Real.log (j θ ω).toReal

/-- Defining equation for `logLikelihood`. -/
theorem logLikelihood_def {S Θ : Type*} [Bornology S] (j : Θ → PointConfig S → ℝ≥0∞)
    (θ : Θ) (ω : PointConfig S) : logLikelihood j θ ω = Real.log (j θ ω).toReal := (rfl)

/-- Energy-form evaluation of the log-likelihood: `l(θ; ω) = -E_θ(ω) - log Z_θ`. -/
theorem logLikelihood_energyJanossy {S Θ : Type*} [Bornology S]
    (E : Θ → PointConfig S → ℝ) (Z : Θ → ℝ≥0∞) (B : Set S) (θ : Θ) {ω : PointConfig S}
    (hω : ω.pts ⊆ B) (hZ0 : Z θ ≠ 0) (hZtop : Z θ ≠ ⊤) :
    logLikelihood (fun θ' η ↦ energyJanossy (fun x ↦ (E θ' x : EReal)) (Z θ') B η) θ ω =
      -E θ ω - Real.log (Z θ).toReal := by
  classical
  rw [logLikelihood_def, energyJanossy_def, ite_eq_left_iff.mpr (fun h ↦ absurd hω h),
    ← EReal.coe_neg, EReal.exp_coe, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_mul (inv_ne_zero (ENNReal.toReal_ne_zero.mpr ⟨hZ0, hZtop⟩)) (Real.exp_pos _).ne',
    Real.log_inv, Real.log_exp]; ring

/-- Parametric log-pseudolikelihood function
`pl(θ; ω) = ∑_{x ∈ ω} log λ_θ(x; ω \ {x}) - ∫ λ_θ(u; ω) dν(u)`. -/
def logPseudolikelihood {S Θ : Type*} [Bornology S] [MeasurableSpace S] (ν : Measure S)
    (lam : Θ → S → PointConfig S → ℝ≥0∞) (θ : Θ) (ω : PointConfig S) : ℝ :=
  (∑' x : ω.pts, Real.log (lam θ x.1 (ω.erasePt x.1)).toReal) - ∫ u, (lam θ u ω).toReal ∂ν

/-- Defining equation for `logPseudolikelihood`. -/
theorem logPseudolikelihood_def {S Θ : Type*} [Bornology S] [MeasurableSpace S] (ν : Measure S)
    (lam : Θ → S → PointConfig S → ℝ≥0∞) (θ : Θ) (ω : PointConfig S) :
    logPseudolikelihood ν lam θ ω =
      (∑' x : ω.pts, Real.log (lam θ x.1 (ω.erasePt x.1)).toReal) - ∫ u, (lam θ u ω).toReal ∂ν :=
  (rfl)

/-- Coincidence of log-pseudolikelihood and log-likelihood for a Poisson process. -/
theorem logPseudolikelihood_eq_logLikelihood_poisson {S Θ : Type*} [Bornology S]
    [MeasurableSpace S] (ν : Measure S) (ρ : Θ → S → ℝ≥0∞) {B : Set S} (hBm : MeasurableSet B)
    (θ : Θ) (hρ_meas : Measurable (ρ θ)) {ω : PointConfig S} (hω_fin : ω.pts.Finite)
    (hω_sub : ω.pts ⊆ B) (hρ_pos : ∀ x ∈ ω.pts, ρ θ x ≠ 0)
    (hρ_top : ∀ x ∈ ω.pts, ρ θ x ≠ ⊤) (hρ_int : ∫⁻ u in B, ρ θ u ∂ν ≠ ⊤) :
    let lam : Θ → S → PointConfig S → ℝ≥0∞ := fun θ' u _ ↦ B.indicator (ρ θ') u
    let j : Θ → PointConfig S → ℝ≥0∞ := fun θ' η ↦
      {η' : PointConfig S | η'.pts ⊆ B}.indicator
        (fun η' ↦ expNegENNReal (∫⁻ u in B, ρ θ' u ∂ν) * ∏' x : η'.pts, ρ θ' x.1) η
    logPseudolikelihood ν lam θ ω = logLikelihood j θ ω := by
  intro lam j
  have : Finite ω.pts := hω_fin; let : Fintype ω.pts := Fintype.ofFinite ω.pts
  have htsum_eq : (∑' x : ω.pts, Real.log (lam θ x.1 (ω.erasePt x.1)).toReal) =
      ∑ x : ω.pts, Real.log (ρ θ x.1).toReal := by
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [lam, indicator_of_mem (hω_sub x.2)]
  have hint_eq : (∫ u, (lam θ u ω).toReal ∂ν) = (∫⁻ u in B, ρ θ u ∂ν).toReal := by
    rw [show (fun u ↦ (lam θ u ω).toReal) = B.indicator (fun u ↦ (ρ θ u).toReal) from
        funext fun u ↦ by by_cases hu : u ∈ B <;> simp [lam, hu],
      integral_indicator hBm, integral_toReal hρ_meas.aemeasurable (ae_lt_top hρ_meas hρ_int)]
  have hprod_ne : ∀ x ∈ (Finset.univ : Finset ω.pts), (ρ θ x.1).toReal ≠ 0 := fun x _ ↦
    ENNReal.toReal_ne_zero.mpr ⟨hρ_pos x.1 x.2, hρ_top x.1 x.2⟩
  rw [logPseudolikelihood_def, htsum_eq, hint_eq, logLikelihood_def]; dsimp only [j]
  rw [indicator_of_mem hω_sub, tprod_fintype, ENNReal.toReal_mul, toReal_expNegENNReal hρ_int,
    ENNReal.toReal_prod, Real.log_mul (Real.exp_pos _).ne'
      (Finset.prod_ne_zero_iff.mpr hprod_ne), Real.log_exp, Real.log_prod hprod_ne]; ring

end JanossyAndLikelihood

/-! ### Non-vacuity witness on `ℝ` -/

section RealWitness

/-- Non-vacuity witness on `ℝ`: the unit-rate Poisson point process on `[0, 1] ⊆ ℝ` satisfies
`SatisfiesGeneralGNZ`, is locally stable, attractive, and repulsive, has void probability strictly
between `0` and `1`, and has explicit generating functional value `exp(-1/2)` at
`1 - (1/2) * 1_[0,1]`. -/
theorem exists_satisfiesGeneralGNZ_nonempty_real :
    ∃ (S : Type) (_ : Nontrivial S) (_ : MetricSpace S) (_ : ProperSpace S)
      (_ : MeasurableSpace S) (_ : BorelSpace S) (ν : Measure S)
      (_ : IsLocallyFiniteMeasure ν) (_ : NullSingletonClass ν)
      (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) (B : Set S),
      MeasurableSet B ∧ SatisfiesGeneralGNZ ν lam P ∧ IsLocallyStable lam 1 ∧
        IsAttractive lam ∧ IsRepulsive lam ∧ 0 < voidProbConfig P B ∧ voidProbConfig P B < 1 ∧
        generatingFunctional P (fun x ↦ 1 - B.indicator (fun _ ↦ (1 / 2 : ℝ)) x) =
          expNegENNReal (1 / 2) := by
  let B : Set ℝ := Icc 0 1
  let P : Measure (PointConfig ℝ) := windowPoissonConfigMeasure 1 (volume : Measure ℝ) B
  let lam : ℝ → PointConfig ℝ → ℝ≥0∞ := fun u _ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) u
  have hprm := isPoissonRandomMeasure_toMeasure_windowPoissonConfigMeasure 1
    (volume : Measure ℝ) (W := B) measurableSet_Icc
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    volume, inferInstance, inferInstance, lam, P, B, measurableSet_Icc,
    satisfiesGeneralGNZ_windowPoissonConfigMeasure volume 1 measurableSet_Icc,
    fun u _ ↦ by by_cases hu : u ∈ B <;> simp [lam, hu],
    isAttractive_const_config _, isRepulsive_const_config _, ?_, ?_, ?_⟩
  · rw [voidProbConfig_poisson hprm measurableSet_Icc, Measure.restrict_apply_self, one_smul]
    simp [B, Real.volume_Icc]
  · rw [voidProbConfig_poisson hprm measurableSet_Icc, Measure.restrict_apply_self, one_smul,
      expNegENNReal_def]
    simpa [B, Real.volume_Icc] using ENNReal.expNeg_lt_one (x := (1 : ℝ≥0∞)) one_ne_zero
  · have hf_meas : Measurable fun x : ℝ ↦ 1 - B.indicator (fun _ ↦ (1 / 2 : ℝ)) x :=
      measurable_const.sub (measurable_const.indicator measurableSet_Icc)
    have hf01 : ∀ x : ℝ, 0 ≤ 1 - B.indicator (fun _ ↦ (1 / 2 : ℝ)) x ∧
        1 - B.indicator (fun _ ↦ (1 / 2 : ℝ)) x ≤ 1 := fun x ↦ by
      by_cases hx : x ∈ B <;> simp [hx]; norm_num
    rw [generatingFunctional_poisson hprm hf_meas hf01, one_smul]
    congr 1
    rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (1 / 2 : ℝ≥0∞)) fun x hx ↦ by
      rw [sub_sub_cancel, indicator_of_mem hx, ENNReal.ofReal_div_of_pos zero_lt_two,
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div],
      setLIntegral_const, Real.volume_Icc]; norm_num

end RealWitness

end Papers.arxiv_2406_07075
