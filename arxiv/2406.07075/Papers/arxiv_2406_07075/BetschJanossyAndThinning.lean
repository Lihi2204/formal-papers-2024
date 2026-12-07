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

public import Papers.arxiv_2406_07075.PapangelouAndJanossy
public import PaperLib.Probability.StochasticGeometry.MarkedThinning

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalProbability
import Papers.arxiv_2406_07075.PolishPointConfig
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Betsch Local Janossy Representation and Generating Functional Thinnings

Formalization of the opening of Section 3 (Eq. (3.1), Betsch's conditional-intensity
representation of local Janossy densities) and Theorem 1 (generating-functional
thinning representation, its Poisson characterization converse, and a hard-core Gibbs
counterexample) from Ottmar Cronie, *New density/likelihood representations for Gibbs models based
on generating functionals of point processes*, arXiv:2406.07075v1, under standard Lean axioms.

## Main declarations

- Multivariate general GNZ equation and Betsch (2023) local Janossy representation:
  `Papers.arxiv_2406_07075.SatisfiesGeneralGNZ.lintegral_tsum_distinctTuples_eq`,
  `Papers.arxiv_2406_07075.configHigherPapangelou`,
  `Papers.arxiv_2406_07075.configHigherPapangelou_configOfTuple_of_cocycle`,
  `Papers.arxiv_2406_07075.betschJanossy`,
  `Papers.arxiv_2406_07075.hasLocalJanossyDensity_betsch`,
  `Papers.arxiv_2406_07075.betschJanossy_eq_of_cocycle`,
  `Papers.arxiv_2406_07075.betschJanossy_cond_void`,
  `Papers.arxiv_2406_07075.betschJanossy_univ_eq`,
  `Papers.arxiv_2406_07075.higherPapangelou_eq_fin_prod`,
  `Papers.arxiv_2406_07075.logLikelihood_betschJanossy_univ`,
  `Papers.arxiv_2406_07075.betschJanossy_univ_energy_form`,
  `Papers.arxiv_2406_07075.partitionFun_betschJanossy_univ`.
- Generating-functional thinning representation, Poisson characterization, and
  hard-core Gibbs counterexample:
  `Papers.arxiv_2406_07075.generatingFunctional_independentThinning_poisson_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.generatingFunctional_independentThinning_poisson`,
  `Papers.arxiv_2406_07075.voidProbConfig_independentThinning_poisson_of_isBounded_lt_top`,
  `Papers.arxiv_2406_07075.voidProbConfig_independentThinning_poisson`,
  `Papers.arxiv_2406_07075.betschJanossy_univ_of_voidExp`,
  `Papers.arxiv_2406_07075.partitionFun_betschJanossy_univ_of_voidExp`,
  `Papers.arxiv_2406_07075.isPoissonRandomMeasure_of_generatingFunctional`,
  `Papers.arxiv_2406_07075.hardCorePairPotential`,
  `Papers.arxiv_2406_07075.hardCoreGibbsMeasureIcc`,
  `Papers.arxiv_2406_07075.hardCoreGibbsMeasure_Icc_generatingFunctional`,
  `Papers.arxiv_2406_07075.hardCoreGibbsMeasure_Icc_counterexample_thmGF`.

## Source correspondence

- `main.tex` §3 (lines 496–650 and 1003–1221):
  - Lines 507–643: `hasLocalJanossyDensity_betsch`,
    `betschJanossy_cond_void`, `betschJanossy_univ_eq`, `logLikelihood_betschJanossy_univ`,
    `betschJanossy_univ_energy_form`, `partitionFun_betschJanossy_univ`.
  - Theorem 1 (lines 1038–1221): positive independent-thinning case
    (`generatingFunctional_independentThinning_poisson`,
    `voidProbConfig_independentThinning_poisson`), Poisson-converse characterization
    (`isPoissonRandomMeasure_of_generatingFunctional`), and hard-core dependent-thinning
    counterexample (`hardCoreGibbsMeasure_Icc_counterexample_thmGF`).

## Formalization Notes

- In `main.tex` (arXiv:2406.07075v1, §3, Theorem 1), the thinning formula `G(1 - g) = exp(-∫
  g(u) α p_{λ,α}(u) du)` holds for
  independent `p`-thinnings (which remain Poisson processes) and in fact characterizes Poisson
  random measures (`isPoissonRandomMeasure_of_generatingFunctional`), so it fails for dependent
  thinnings of locally stable non-Poisson Gibbs models: the proof pulls `E[· | Y]` inside
  `∏_{x ∈ Y}` and replaces `P(M(x) = 1 | Y)` by marginal `p_{λ,α}(x)`. On `[0, 1] ⊆ ℝ`, the
  locally stable (`α = 1`) hard-core Gibbs measure has `V([0, 1]) = 1/2` and
  `G(1 - 1/2 · 1_[0,1]) = 3/4`, refuting `G(1 - g) = exp(-∫ g q dvolume)` for every
  `q : ℝ → ℝ≥0∞` (`(3/4)^2 ≠ 1/2`).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2406_07075

/-! ### Private measure, measurability, and tuple helpers -/

section PrivateHelpers

private lemma pi_zero_eq_dirac {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Measure.pi (fun _ : Fin 0 ↦ μ) = Measure.dirac Fin.elim0 := by
  simpa [MeasurableEquiv.map_map_symm,
    Measure.map_dirac' (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → X) Unit).symm.measurable,
    Subsingleton.elim ((MeasurableEquiv.ofUniqueOfUnique (Fin 0 → X) Unit).symm ()) Fin.elim0]
    using congrArg (fun M ↦ M.map (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → X) Unit).symm)
      (measurePreserving_pi_empty (fun _ : Fin 0 ↦ μ)).map_eq

private lemma measurable_snoc_pair {α S : Type*} [MeasurableSpace α] [MeasurableSpace S]
    {m : ℕ} {u : α → Fin m → S} {v : α → S} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a : α ↦ Fin.snoc (α := fun _ ↦ S) (u a) (v a) :=
  Measurable.of_eval fun j ↦ by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · convert (measurable_pi_apply i).comp hu using 1; ext a; simp
    · convert hv using 1; ext a; simp

private lemma lintegral_pi_fin_snoc {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (m : ℕ) {h : (Fin (m + 1) → X) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ w : Fin (m + 1) → X, h w ∂Measure.pi (fun _ ↦ μ) =
      ∫⁻ y : X, ∫⁻ x : Fin m → X, h (Fin.snoc x y) ∂Measure.pi (fun _ ↦ μ) ∂μ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).symm
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) (Fin.last m)).symm
  rw [← hmp.lintegral_comp hh, lintegral_prod (fun p ↦ h (e p)) (hh.comp e.measurable).aemeasurable]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_; congr 1; ext j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl <;>
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

private lemma tsum_distinctTuples_zero {S : Type*} (A : Set S) (f : distinctTuples 0 A → ℝ≥0∞) :
    (∑' u : distinctTuples 0 A, f u) = f ⟨Fin.elim0, by simp [distinctTuples_zero]⟩ :=
  tsum_eq_single _ fun _ hu ↦ False.elim (hu (Subtype.ext (funext fun i ↦ Fin.elim0 i)))

private lemma tsum_pts_eq_tsum_disjointed {S : Type*} [MetricSpace S] (x₀ : S) (f : S → ℝ≥0∞)
    (ω : PointConfig S) : (∑' y : ω.pts, f y.1) = ∑' k : ℕ,
      ∑' y : ↑(ω.pts ∩ disjointed (fun k : ℕ ↦ Metric.closedBall x₀ (k : ℝ)) k), f y.1 := by
  let B : ℕ → Set S := fun k ↦ Metric.closedBall x₀ (k : ℝ)
  change _ = ∑' k : ℕ, ∑' y : ↑(ω.pts ∩ disjointed B k), f y.1
  rw [tsum_subtype ω.pts f]; simp_rw [tsum_subtype (ω.pts ∩ disjointed B _) f]; rw [tsum_comm]
  refine tsum_congr fun y ↦ ?_
  have ⟨k, hyk⟩ : ∃ k : ℕ, y ∈ disjointed B k := mem_iUnion.mp <| by
    rw [iUnion_disjointed]; exact mem_iUnion.mpr (exists_nat_ge (dist y x₀))
  rw [tsum_eq_single k fun n hn ↦ indicator_of_notMem
    (fun (h : y ∈ ω.pts ∩ disjointed B n) ↦ (disjoint_disjointed B hn).le_bot ⟨h.2, hyk⟩) _]
  by_cases hyω : y ∈ ω.pts <;> simp [hyω, hyk]

private lemma measurable_tsum_pts_prod (X : Type*) [MeasurableSpace X] {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {g : X × S → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.1) := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    simp_rw [fun p : X × PointConfig S ↦ tsum_pts_eq_tsum_disjointed x₀ (fun y ↦ g (p.1, y)) p.2]
    exact Measurable.tsum fun k ↦ measurable_tsum_window_prod
      (Metric.isBounded_closedBall.subset (disjointed_subset _ k))
      (MeasurableSet.disjointed (fun _ ↦ measurableSet_closedBall) k) hg
  · have : IsEmpty S := not_nonempty_iff.mp hne
    convert (measurable_const : Measurable fun _ : X × PointConfig S ↦ (0 : ℝ≥0∞)) using 1
    ext ⟨_, _⟩; exact tsum_empty

private lemma measurable_tsum_distinctTuples_config {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] (m : ℕ) :
    ∀ {k : ℕ} {F : (Fin k → S) × PointConfig S × (Fin m → S) × PointConfig S → ℝ≥0∞},
      Measurable F → Measurable fun p : (Fin k → S) × PointConfig S × PointConfig S ↦
        ∑' x : distinctTuples m p.2.2.pts, F (p.1, p.2.1, x.1, p.2.2.eraseSet (range x.1)) := by
  induction m with
  | zero =>
    intro k F hF
    convert hF.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_const (a := Fin.elim0)).prodMk (measurable_snd.comp measurable_snd)))) using 1
    ext ⟨a, ω, η⟩; rw [tsum_distinctTuples_zero η.pts]; simp [range_eq_empty]
  | succ m ih =>
    intro k F hF
    let F' : (Fin (k + 1) → S) × PointConfig S × (Fin m → S) × PointConfig S → ℝ≥0∞ :=
      fun q ↦ F (Fin.init q.1, q.2.1, Fin.snoc (α := fun _ ↦ S) q.2.2.1 (q.1 (Fin.last k)),
        q.2.2.2)
    have hF' : Measurable F' := hF.comp
      ((Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).prodMk ((measurable_snoc_pair
          (measurable_fst.comp (measurable_snd.comp measurable_snd))
          ((measurable_pi_apply (Fin.last k)).comp measurable_fst)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    let mapG : ((Fin k → S) × PointConfig S × PointConfig S) × S →
        (Fin (k + 1) → S) × PointConfig S × PointConfig S :=
      fun q ↦ (Fin.snoc (α := fun _ ↦ S) q.1.1 q.2, q.1.2.1, q.1.2.2.erasePt q.2)
    have hmapG : Measurable mapG :=
      (measurable_snoc_pair (u := fun q : ((Fin k → S) × PointConfig S × PointConfig S) × S ↦ q.1.1)
        (v := Prod.snd) (measurable_fst.comp measurable_fst) measurable_snd).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_erasePt_pair_of_secondCountable.comp
            (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
    have hG_eq : (fun q : ((Fin k → S) × PointConfig S × PointConfig S) × S ↦
        ∑' x : distinctTuples m (q.1.2.2.erasePt q.2).pts,
          F (q.1.1, q.1.2.1, Fin.snoc (α := fun _ ↦ S) x.1 q.2,
            (q.1.2.2.erasePt q.2).eraseSet (range x.1))) =
        (fun r : (Fin (k + 1) → S) × PointConfig S × PointConfig S ↦
          ∑' x : distinctTuples m r.2.2.pts, F' (r.1, r.2.1, x.1, r.2.2.eraseSet (range x.1))) ∘
          mapG := by
      ext ⟨⟨a, ω, η⟩, y⟩; refine tsum_congr fun x ↦ ?_
      have h1 : Fin.init (Fin.snoc (α := fun _ ↦ S) a y) = a := by ext i; simp [Fin.init]
      dsimp only [F', mapG, Function.comp_apply]; rw [h1, Fin.snoc_last]
    have hprod : Measurable fun p : ((Fin k → S) × PointConfig S × PointConfig S) × S ↦
        ∑' x : distinctTuples m (p.1.2.2.erasePt p.2).pts,
          F (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ S) x.1 p.2,
            (p.1.2.2.erasePt p.2).eraseSet (range x.1)) :=
      hG_eq ▸ (ih hF').comp hmapG
    convert (measurable_tsum_pts_prod ((Fin k → S) × PointConfig S × PointConfig S) hprod).comp
      (measurable_id.prodMk (measurable_snd.comp measurable_snd)) using 1
    ext ⟨a, ω, η⟩; exact tsum_distinctTuples_succ_eq η (fun z ζ ↦ F (a, ω, z, ζ))

private noncomputable def equivRange {S : Type*} {m : ℕ} {t : Fin m → S}
    (ht : Function.Injective t) : Fin m ≃ Set.range t where
  toFun i := ⟨t i, ⟨i, rfl⟩⟩
  invFun x := x.2.choose
  left_inv i := ht (Exists.choose_spec (⟨i, rfl⟩ : t i ∈ Set.range t))
  right_inv x := Subtype.ext x.2.choose_spec

private noncomputable def permEquivDistinctTuples {S : Type*} {m : ℕ} {t : Fin m → S}
    (ht : Function.Injective t) : Equiv.Perm (Fin m) ≃ distinctTuples m (range t) where
  toFun σ := ⟨t ∘ σ, mem_distinctTuples_iff.mpr
    ⟨ht.comp σ.injective, range_comp_subset_range _ _⟩⟩
  invFun s :=
    let hs := mem_distinctTuples_iff.mp s.2
    let f : Fin m → Fin m := fun i ↦ (equivRange ht).symm ⟨s.1 i, hs.2 ⟨i, rfl⟩⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ hs.1 <| by
      have hval := congrArg (fun k ↦ (equivRange ht k).1) hij
      simpa [f, Equiv.apply_symm_apply] using hval
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  left_inv σ := Equiv.ext fun i ↦ by
    change (equivRange ht).symm ((equivRange ht) (σ i)) = σ i
    exact (equivRange ht).symm_apply_apply (σ i)
  right_inv s := Subtype.ext <| funext fun i ↦ by
    have hs := mem_distinctTuples_iff.mp s.2
    change ((equivRange ht) ((equivRange ht).symm ⟨s.1 i, hs.2 ⟨i, rfl⟩⟩)).1 = s.1 i
    exact congrArg Subtype.val ((equivRange ht).apply_symm_apply ⟨s.1 i, hs.2 ⟨i, rfl⟩⟩)

private lemma lintegral_pi_comp_perm {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [SigmaFinite ν] {m : ℕ} (σ : Equiv.Perm (Fin m)) {F : (Fin m → S) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ t : Fin m → S, F (t ∘ σ) ∂Measure.pi (fun _ ↦ ν) =
      ∫⁻ t : Fin m → S, F t ∂Measure.pi (fun _ ↦ ν) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ S) σ.symm
  have hmp : MeasurePreserving e (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) :=
    measurePreserving_piCongrLeft (fun _ ↦ ν) σ.symm
  have he_eq : (e : (Fin m → S) → Fin m → S) = fun t ↦ t ∘ σ := by
    ext t i; simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
  rw [← hmp.lintegral_comp hF, he_eq]

private lemma union_configOfTuple_eraseSet {S : Type*} [Bornology S] {m : ℕ} {ω : PointConfig S}
    {t : Fin m → S} (ht : t ∈ distinctTuples m ω.pts) :
    (ω.eraseSet (range t)).union (configOfTuple t) = ω := by
  ext y; simp only [PointConfig.pts_union, PointConfig.pts_eraseSet, pts_configOfTuple, mem_union,
    Set.mem_sdiff]
  exact ⟨fun h ↦ h.elim And.left fun hy ↦ (mem_distinctTuples_iff.mp ht).2 hy,
    fun hy ↦ (Classical.em (y ∈ range t)).elim Or.inr fun hnt ↦ Or.inl ⟨hy, hnt⟩⟩

private lemma range_fin_prefix_eq {S : Type*} {n : ℕ} (x : Fin (n + 1) → S) :
    range (fun j : Fin (Fin.last n) ↦ x ⟨j.1, j.2.trans (Fin.last n).isLt⟩) =
      range (Fin.init x) := by
  ext y; simp only [mem_range, Fin.last, Fin.init]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.1, j.2⟩, hj⟩, fun ⟨j, hj⟩ ↦ ⟨⟨j.1, j.2⟩, hj⟩⟩

private lemma range_fin_prefix_castSucc {S : Type*} {n : ℕ} (x : Fin (n + 1) → S) (i : Fin n) :
    range (fun j : Fin i.castSucc ↦ x ⟨j.1, j.2.trans i.castSucc.isLt⟩) =
      range (fun j : Fin i ↦ Fin.init x ⟨j.1, j.2.trans i.isLt⟩) := by
  ext y; simp only [mem_range, Fin.val_castSucc, Fin.init]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.1, j.2⟩, hj⟩, fun ⟨j, hj⟩ ↦ ⟨⟨j.1, j.2⟩, hj⟩⟩

private lemma nullSingletonClass_withDensity_local {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (ν : Measure S) [NullSingletonClass ν] (ρ : S → ℝ≥0∞) :
    NullSingletonClass (ν.withDensity ρ) :=
  ⟨fun x ↦ by rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
    measure_singleton, zero_smul, lintegral_zero_measure]⟩

private lemma windowPoissonConfigMeasure_congr {S : Type*} [TopologicalSpace S] [Bornology S]
    [MeasurableSpace S] (z : ℝ≥0) {ν₁ ν₂ : Measure S} [SigmaFinite ν₁] [SigmaFinite ν₂]
    (h : ν₁ = ν₂) (B : Set S) :
    windowPoissonConfigMeasure z ν₁ B = windowPoissonConfigMeasure z ν₂ B := by subst h; rfl

private lemma genFunLogNeg_expNeg {S : Type*} (φ : S → ℝ≥0∞) (u : S) :
    genFunLogNeg (fun x ↦ (ENNReal.expNeg (φ x) : ℝ)) u = φ u := by
  by_cases htop : φ u = ⊤
  · simp [genFunLogNeg_def, htop]
  · set r : ℝ≥0 := (φ u).toNNReal
    have hr : φ u = (r : ℝ≥0∞) := (ENNReal.coe_toNNReal htop).symm
    have hval : (ENNReal.expNeg (φ u) : ℝ) = Real.exp (-(r : ℝ)) := by
      rw [hr, ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_nonneg _)]
    have hexp_pos : 0 < (ENNReal.expNeg (φ u) : ℝ) := hval ▸ Real.exp_pos _
    rw [genFunLogNeg_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hexp_pos.not_ge), hval,
      Real.log_exp, neg_neg, ENNReal.ofReal_coe_nnreal, ← hr]

private lemma one_sub_expNeg_eq_ofReal {S : Type*} (φ : S → ℝ≥0∞) (u : S) :
    1 - (ENNReal.expNeg (φ u) : ℝ≥0∞) = ENNReal.ofReal (1 - (ENNReal.expNeg (φ u) : ℝ)) := by
  have h1 := one_sub_expNeg_genFunLogNeg (f := fun x ↦ (ENNReal.expNeg (φ x) : ℝ)) (x := u)
    NNReal.zero_le_coe (by exact_mod_cast ENNReal.expNeg_le_one (φ u))
  rwa [genFunLogNeg_expNeg] at h1

end PrivateHelpers

/-! ### Multivariate general GNZ and Betsch (2023) local Janossy representation -/

section BetschJanossy

/-- Multivariate general GNZ equation iterating univariate `SatisfiesGeneralGNZ` over
`distinctTuples m ω.pts`. -/
theorem SatisfiesGeneralGNZ.lintegral_tsum_distinctTuples_eq {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [SigmaFinite ν]
    {lam : S → PointConfig S → ℝ≥0∞} (hlam : Measurable (Function.uncurry lam))
    {P : Measure (PointConfig S)} (hP : SatisfiesGeneralGNZ ν lam P) (m : ℕ) :
    ∀ {F : (Fin m → S) × PointConfig S → ℝ≥0∞}, Measurable F →
      ∫⁻ ω, (∑' t : distinctTuples m ω.pts, F (t.1, ω.eraseSet (range t.1))) ∂P =
        ∫⁻ t : Fin m → S, ∫⁻ ω, F (t, ω) * higherPapangelou lam m t ω
          ∂P ∂Measure.pi (fun _ : Fin m ↦ ν) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  induction m with
  | zero =>
    intro F hF
    simp_rw [fun ω : PointConfig S ↦
      tsum_distinctTuples_zero ω.pts (fun t ↦ F (t.1, ω.eraseSet (range t.1))),
      range_eq_empty, PointConfig.eraseSet_empty_set, higherPapangelou_zero, mul_one]
    rw [pi_zero_eq_dirac ν, lintegral_dirac' Fin.elim0 hF.lintegral_prod_right']
  | succ m ih =>
    intro F hF
    let G : S × PointConfig S → ℝ≥0∞ := fun p ↦ ∑' x : distinctTuples m p.2.pts,
      F (Fin.snoc (α := fun _ ↦ S) x.1 p.1, p.2.eraseSet (range x.1))
    have hG_m : Measurable G := (measurable_tsum_distinctTuples_config m (k := 1)
      (hF.comp ((measurable_snoc_pair (measurable_fst.comp (measurable_snd.comp measurable_snd))
        ((measurable_pi_apply 0).comp measurable_fst)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp
      ((Measurable.of_eval fun _ ↦ measurable_fst).prodMk
        ((measurable_const (a := (PointConfig.empty : PointConfig S))).prodMk measurable_snd))
    simp_rw [fun ω ↦ tsum_distinctTuples_succ_eq ω (fun w η ↦ F (w, η))]
    change ∫⁻ ω, (∑' y : ω.pts, G (y.1, ω.erasePt y.1)) ∂P = _
    rw [hP.lintegral_tsum_eq hG_m]
    have hinner (y : S) : ∫⁻ η, G (y, η) * lam y η ∂P =
        ∫⁻ x : Fin m → S, ∫⁻ ω, F (Fin.snoc (α := fun _ ↦ S) x y, ω) *
          higherPapangelou lam (m + 1) (Fin.snoc (α := fun _ ↦ S) x y) ω
          ∂P ∂Measure.pi (fun _ : Fin m ↦ ν) := by
      let H_y : (Fin m → S) × PointConfig S → ℝ≥0∞ := fun q ↦
        F (Fin.snoc (α := fun _ ↦ S) q.1 y, q.2) * lam y (q.2.union (configOfTuple q.1))
      have hH_m : Measurable H_y :=
        (hF.comp ((measurable_snoc_pair measurable_fst measurable_const).prodMk
          measurable_snd)).mul (hlam.comp (measurable_const.prodMk
          ((measurable_union_configOfTuple m).comp (measurable_fst.prodMk measurable_snd))))
      have hsplit : ∫⁻ η, G (y, η) * lam y η ∂P =
          ∫⁻ η, (∑' x : distinctTuples m η.pts, H_y (x.1, η.eraseSet (range x.1))) ∂P := by
        refine lintegral_congr fun η ↦ ?_; dsimp only [G]; rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun x ↦ ?_; dsimp only [H_y]
        rw [union_configOfTuple_eraseSet x.2]
      rw [hsplit, ih hH_m]
      refine lintegral_congr fun x ↦ lintegral_congr fun ω ↦ ?_
      dsimp only [H_y]; rw [higherPapangelou_snoc]; ring
    simp_rw [hinner]
    have hI_m : Measurable fun t : Fin (m + 1) → S ↦
        ∫⁻ ω, F (t, ω) * higherPapangelou lam (m + 1) t ω ∂P :=
      (hF.mul (measurable_higherPapangelou hlam (m + 1))).lintegral_prod_right'
    rw [lintegral_pi_fin_snoc ν m hI_m]

/-- Permutation-averaged configuration-level higher-order Papangelou conditional intensity
`λ^{#ω}(ω; η)` on finite configurations `ω` (returning `0` if `ω.pts` is infinite). -/
def configHigherPapangelou {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞)
    (ω η : PointConfig S) : ℝ≥0∞ := by
  classical
  exact if ω.pts.Finite then ((ω.pts.ncard.factorial : ℝ≥0∞)⁻¹) *
    ∑' t : distinctTuples ω.pts.ncard ω.pts, higherPapangelou lam ω.pts.ncard t.1 η else 0

/-- Defining equation for `configHigherPapangelou`. -/
theorem configHigherPapangelou_def {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞)
    (ω η : PointConfig S) : configHigherPapangelou lam ω η = by
      classical
      exact if ω.pts.Finite then ((ω.pts.ncard.factorial : ℝ≥0∞)⁻¹) *
        ∑' t : distinctTuples ω.pts.ncard ω.pts, higherPapangelou lam ω.pts.ncard t.1 η else 0 :=
  (rfl)

/-- On the empty configuration `PointConfig.empty`, `configHigherPapangelou` evaluates to `1`. -/
@[simp, grind =]
theorem configHigherPapangelou_empty {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞)
    (η : PointConfig S) : configHigherPapangelou lam PointConfig.empty η = 1 := by
  classical
  have hts0 : ∀ n, n = 0 → (n.factorial : ℝ≥0∞)⁻¹ *
      ∑' t : distinctTuples n (∅ : Set S), higherPapangelou lam n t.1 η = 1 := by
    rintro _ rfl; rw [tsum_distinctTuples_zero]; simp
  rw [configHigherPapangelou_def, PointConfig.pts_empty,
    ite_eq_left_iff.mpr (fun h ↦ absurd finite_empty h)]
  exact hts0 _ (Set.ncard_empty S)

/-- Under the two-step fresh-point cocycle condition, `configHigherPapangelou` evaluated at
`configOfTuple t` (for `Function.Injective t` disjoint from `η.pts`) agrees with
`higherPapangelou lam m t η`. -/
theorem configHigherPapangelou_configOfTuple_of_cocycle {S : Type*} [Bornology S]
    (lam : S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam u γ * lam v (γ.insertPt u) = lam v γ * lam u (γ.insertPt v))
    {m : ℕ} {t : Fin m → S} (ht : Function.Injective t) {η : PointConfig S}
    (hdisj : Disjoint (range t) η.pts) :
    configHigherPapangelou lam (configOfTuple t) η = higherPapangelou lam m t η := by
  classical
  have hfin : (configOfTuple t).pts.Finite := (pts_configOfTuple t).symm ▸ Set.finite_range t
  have hcard : (configOfTuple t).pts.ncard = m := by
    rw [pts_configOfTuple, ← image_univ, Set.ncard_image_of_injective univ ht, Set.ncard_univ,
      Nat.card_fin]
  have htsum_cast : ∀ (n : ℕ) (A : Set S), n = m → A = range t →
      (∑' u : distinctTuples n A, higherPapangelou lam n u.1 η) =
        ∑' u : distinctTuples m (range t), higherPapangelou lam m u.1 η := by
    rintro _ _ rfl rfl; rfl
  have htsum : (∑' u : distinctTuples (configOfTuple t).pts.ncard (configOfTuple t).pts,
      higherPapangelou lam (configOfTuple t).pts.ncard u.1 η) =
      (m.factorial : ℝ≥0∞) * higherPapangelou lam m t η := by
    rw [htsum_cast _ _ hcard (pts_configOfTuple t), ← (permEquivDistinctTuples ht).tsum_eq]
    have hperm (σ : Equiv.Perm (Fin m)) :
        higherPapangelou lam m (permEquivDistinctTuples ht σ).1 η =
          higherPapangelou lam m t η :=
      higherPapangelou_perm_eq lam hcoc m σ t η
        (mem_distinctTuples_iff.mpr ⟨ht, subset_univ _⟩) hdisj
    simp_rw [hperm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  rw [configHigherPapangelou_def, ite_eq_left_iff.mpr (fun h ↦ absurd hfin h), htsum, hcard,
    ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      (ENNReal.natCast_ne_top _), one_mul]

/-- Betsch (2023) local Janossy density representation on `B`:
`j(ω | B) = 1{ω ⊆ B} * ∫⁻ γ in {γ | γ ∩ B = ∅}, configHigherPapangelou lam ω γ ∂P`. -/
def betschJanossy {S : Type*} [Bornology S] [MeasurableSpace S] (lam : S → PointConfig S → ℝ≥0∞)
    (P : Measure (PointConfig S)) (B : Set S) (ω : PointConfig S) : ℝ≥0∞ := by
  classical
  exact {η : PointConfig S | η.pts ⊆ B}.indicator
    (fun η ↦ ∫⁻ γ in {γ : PointConfig S | γ.pts ∩ B = ∅}, configHigherPapangelou lam η γ ∂P) ω

/-- Defining equation for `betschJanossy`. -/
theorem betschJanossy_def {S : Type*} [Bornology S] [MeasurableSpace S]
    (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) (B : Set S)
    (ω : PointConfig S) : betschJanossy lam P B ω = by
      classical
      exact {η : PointConfig S | η.pts ⊆ B}.indicator (fun η ↦
        ∫⁻ γ in {γ : PointConfig S | γ.pts ∩ B = ∅}, configHigherPapangelou lam η γ ∂P) ω :=
  (rfl)

/-- Measurability of `betschJanossy lam P B` for jointly measurable `lam` and bounded Borel `B`.
-/
theorem measurable_betschJanossy {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {lam : S → PointConfig S → ℝ≥0∞}
    (hlam : Measurable (Function.uncurry lam))
    (P : Measure (PointConfig S)) [SFinite P] {B : Set S} (hBb : IsBounded B)
    (hBm : MeasurableSet B) : Measurable (betschJanossy lam P B) := by
  classical
  let E : Set (PointConfig S) := {γ : PointConfig S | γ.pts ∩ B = ∅}
  let S_sub : Set (PointConfig S) := {η : PointConfig S | η.pts ⊆ B}
  let N (m : ℕ) : Set (PointConfig S) := S_sub ∩ {η : PointConfig S | (η.pts ∩ B).ncard = m}
  have hNm (m : ℕ) : MeasurableSet (N m) := (measurableSet_pts_subset hBm).inter
    (measurableSet_eq_fun (measurable_ncard_inter_of_isBounded hBb hBm) measurable_const)
  let Φ (m : ℕ) (η : PointConfig S) : ℝ≥0∞ := (m.factorial : ℝ≥0∞)⁻¹ *
    ∑' t : distinctTuples m η.pts, ∫⁻ γ in E, higherPapangelou lam m t.1 γ ∂P
  have hΦm (m : ℕ) : Measurable (Φ m) := by
    let F : (Fin 0 → S) × PointConfig S × (Fin m → S) × PointConfig S → ℝ≥0∞ :=
      fun q ↦ ∫⁻ γ in E, higherPapangelou lam m q.2.2.1 γ ∂P
    have hF : Measurable F :=
      ((measurable_higherPapangelou hlam m).comp (measurable_fst.prodMk measurable_snd)).comp
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
          measurable_snd) |>.lintegral_prod_right'
    have hts := (measurable_tsum_distinctTuples_config m (k := 0) hF).comp
      ((measurable_const (a := (Fin.elim0 : Fin 0 → S))).prodMk
        ((measurable_const (a := (PointConfig.empty : PointConfig S))).prodMk measurable_id))
    exact measurable_const.mul hts
  have heq : betschJanossy lam P B = fun ω ↦ ∑' m : ℕ, (N m).indicator (Φ m) ω := by
    ext ω; rw [betschJanossy_def]; by_cases hω : ω ∈ S_sub
    · have hsub : ω.pts ⊆ B := hω
      have hfin : ω.pts.Finite := (ω.finite_inter hBb).subset (subset_inter Subset.rfl hsub)
      have hcard : ω.pts.ncard = (ω.pts ∩ B).ncard := by rw [inter_eq_left.mpr hsub]
      let m := (ω.pts ∩ B).ncard
      have hωN : ω ∈ N m := ⟨hω, rfl⟩
      rw [tsum_eq_single m (fun k hk ↦ indicator_of_notMem (fun (h : ω ∈ N k) ↦ hk h.2.symm) _),
        indicator_of_mem hωN, indicator_of_mem hω]
      dsimp only [Φ]
      have hcast : ∀ (k : ℕ) (γ : PointConfig S), k = m →
          (k.factorial : ℝ≥0∞)⁻¹ * ∑' t : distinctTuples k ω.pts, higherPapangelou lam k t.1 γ =
            (m.factorial : ℝ≥0∞)⁻¹ *
              ∑' t : distinctTuples m ω.pts, higherPapangelou lam m t.1 γ := by
        rintro _ _ rfl; rfl
      have hconfig (γ : PointConfig S) : configHigherPapangelou lam ω γ = (m.factorial : ℝ≥0∞)⁻¹ *
          ∑' t : distinctTuples m ω.pts, higherPapangelou lam m t.1 γ := by
        rw [configHigherPapangelou_def, ite_eq_left_iff.mpr (fun h ↦ absurd hfin h)]
        exact hcast _ γ hcard
      have hfin_dt : Finite (distinctTuples m ω.pts) := finite_distinctTuples m hfin
      have hcnt_dt : Countable (distinctTuples m ω.pts) := @Finite.to_countable _ hfin_dt
      rw [lintegral_congr fun γ ↦ hconfig γ,
        lintegral_const_mul (m.factorial : ℝ≥0∞)⁻¹
          (f := fun γ ↦ ∑' t : distinctTuples m ω.pts, higherPapangelou lam m t.1 γ)
          (Measurable.tsum fun t ↦
            (measurable_higherPapangelou hlam m).comp (measurable_const.prodMk measurable_id))]
      congr 1
      exact lintegral_tsum fun t ↦
        ((measurable_higherPapangelou hlam m).comp
          (measurable_const.prodMk measurable_id)).aemeasurable
    · rw [indicator_of_notMem hω]
      exact (tsum_eq_zero_iff.mpr fun m ↦
        indicator_of_notMem (fun (h : ω ∈ N m) ↦ hω h.1) _).symm
  rw [heq]; exact Measurable.tsum fun m ↦ (hΦm m).indicator (hNm m)

/-- **Betsch (2023) local Janossy characterization**: any probability measure `P` satisfying the
general GNZ equation with jointly measurable conditional intensity `lam` admits `betschJanossy lam
P B` as a local Janossy density on every bounded Borel set `B`. -/
theorem hasLocalJanossyDensity_betsch {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [SigmaFinite ν]
    {lam : S → PointConfig S → ℝ≥0∞} (hlam : Measurable (Function.uncurry lam))
    {P : Measure (PointConfig S)} (hP : SatisfiesGeneralGNZ ν lam P) {B : Set S}
    (hBb : IsBounded B) (hBm : MeasurableSet B) :
    HasLocalJanossyDensity ν P B (betschJanossy lam P B) := by
  classical
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  refine hasLocalJanossyDensity_iff.mpr
    ⟨measurable_betschJanossy hlam P hBb hBm, fun ω hω ↦ indicator_of_notMem hω _, ?_⟩
  intro G hG
  let E : Set (PointConfig S) := {γ : PointConfig S | γ.pts ∩ B = ∅}
  have hEm : MeasurableSet E := measurableSet_pts_inter_eq_empty hBm
  let N (m : ℕ) : Set (PointConfig S) := {η : PointConfig S | (η.pts ∩ B).ncard = m}
  have hG_win : Measurable fun ω : PointConfig S ↦ G (ω.window B) :=
    hG.comp (measurable_window_of_measurableSet hBm)
  rw [show ∫⁻ ω, G (ω.window B) ∂P =
      ∑' m : ℕ, ∫⁻ ω, (N m).indicator (fun η ↦ G (η.window B)) ω ∂P by
    rw [← lintegral_tsum fun m ↦ (hG_win.indicator (measurableSet_eq_fun
      (measurable_ncard_inter_of_isBounded hBb hBm) measurable_const)).aemeasurable]
    exact lintegral_congr fun ω ↦ by
      rw [tsum_eq_single (ω.pts ∩ B).ncard (fun m hm ↦ indicator_of_notMem (Ne.symm hm) _),
        indicator_of_mem (show ω ∈ N (ω.pts ∩ B).ncard from rfl)]]
  refine tsum_congr fun m ↦ ?_
  let K_m : (Fin m → S) × PointConfig S → ℝ≥0∞ := fun p ↦ (m.factorial : ℝ≥0∞)⁻¹ *
    (distinctTuples m B).indicator 1 p.1 * E.indicator 1 p.2 * G ((configOfTuple p.1).window B)
  have hKm : Measurable K_m := (((measurable_const.mul ((measurable_one.indicator
    (measurableSet_distinctTuples m hBm)).comp measurable_fst)).mul
      ((measurable_one.indicator hEm).comp measurable_snd)).mul
      (hG_win.comp ((measurable_configOfTuple m).comp measurable_fst)))
  have hgnz := hP.lintegral_tsum_distinctTuples_eq hlam m hKm
  rw [show ∫⁻ ω, (N m).indicator (fun η ↦ G (η.window B)) ω ∂P =
      ∫⁻ ω, (∑' t : distinctTuples m ω.pts, K_m (t.1, ω.eraseSet (range t.1))) ∂P from
    lintegral_congr fun ω ↦ (tsum_distinctTuples_ncard_indicator_window hBb m
      (fun (η : PointConfig S) ↦ by simp [PointConfig.window_window]) ω).symm, hgnz]
  have hlhs_t (t : Fin m → S) :
      ∫⁻ γ, K_m (t, γ) * higherPapangelou lam m t γ ∂P = (m.factorial : ℝ≥0∞)⁻¹ *
        (distinctTuples m B).indicator
          (fun u ↦ (∫⁻ γ in E, higherPapangelou lam m u γ ∂P) * G (configOfTuple u)) t := by
    by_cases ht : t ∈ distinctTuples m B
    · have hw : (configOfTuple t).window B = configOfTuple t := configOfTuple_window_of_subset ht
      rw [indicator_of_mem ht]
      have heq : (fun γ ↦ K_m (t, γ) * higherPapangelou lam m t γ) = fun γ ↦
          ((m.factorial : ℝ≥0∞)⁻¹ * G (configOfTuple t)) *
            E.indicator (fun γ' ↦ higherPapangelou lam m t γ') γ := funext fun γ ↦ by
        dsimp only [K_m]; rw [indicator_of_mem ht, hw, Pi.one_apply, mul_one]
        by_cases hγ : γ ∈ E
        · simp [hγ]
        · simp [hγ]
      rw [heq, lintegral_const_mul ((m.factorial : ℝ≥0∞)⁻¹ * G (configOfTuple t))
          (f := fun γ ↦ E.indicator (fun γ' ↦ higherPapangelou lam m t γ') γ)
          (((measurable_higherPapangelou hlam m).comp
            (measurable_const.prodMk measurable_id)).indicator hEm),
        lintegral_indicator hEm]; ring
    · rw [indicator_of_notMem ht, mul_zero]
      exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun γ ↦ by
        dsimp only [K_m]; rw [indicator_of_notMem ht, mul_zero, zero_mul, zero_mul, zero_mul]; rfl)
  simp_rw [hlhs_t]
  have hI_m : Measurable fun u : Fin m → S ↦
      (distinctTuples m B).indicator
        (fun w ↦ (∫⁻ γ in E, higherPapangelou lam m w γ ∂P) * G (configOfTuple w)) u :=
    ((((measurable_higherPapangelou hlam m).lintegral_prod_right' (ν := P.restrict E)).mul
      (hG.comp (measurable_configOfTuple m))).indicator (measurableSet_distinctTuples m hBm))
  rw [lintegral_const_mul _ hI_m, lintegral_indicator (measurableSet_distinctTuples m hBm)]
  congr 1
  have hrhs_t : ∫⁻ t : Fin m → S in distinctTuples m B,
      betschJanossy lam P B (configOfTuple t) * G (configOfTuple t) ∂Measure.pi (fun _ ↦ ν) =
      (m.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin m), ∫⁻ t : Fin m → S in distinctTuples m B,
        (∫⁻ γ in E, higherPapangelou lam m (t ∘ σ) γ ∂P) * G (configOfTuple t)
          ∂Measure.pi (fun _ ↦ ν) := by
    have hperm_fun (σ : Equiv.Perm (Fin m)) : Measurable fun t : Fin m → S ↦
        (∫⁻ γ in E, higherPapangelou lam m (t ∘ σ) γ ∂P) * G (configOfTuple t) := by
      have hm1 : Measurable fun p : (Fin m → S) × PointConfig S ↦ p.1 ∘ σ :=
        Measurable.of_eval fun i ↦ (measurable_pi_apply (σ i)).comp measurable_fst
      have hm_pair : Measurable fun p : (Fin m → S) × PointConfig S ↦
          higherPapangelou lam m (p.1 ∘ σ) p.2 :=
        (measurable_higherPapangelou hlam m).comp (hm1.prodMk measurable_snd)
      exact (hm_pair.lintegral_prod_right' (ν := P.restrict E)).mul
        (hG.comp (measurable_configOfTuple m))
    have heq_t : ∫⁻ t : Fin m → S in distinctTuples m B,
        betschJanossy lam P B (configOfTuple t) * G (configOfTuple t) ∂Measure.pi (fun _ ↦ ν) =
        ∫⁻ t : Fin m → S in distinctTuples m B,
          (m.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin m),
            (∫⁻ γ in E, higherPapangelou lam m (t ∘ σ) γ ∂P) * G (configOfTuple t)
            ∂Measure.pi (fun _ ↦ ν) := by
      refine setLIntegral_congr_fun (measurableSet_distinctTuples m hBm) fun t ht ↦ ?_
      have ht' := mem_distinctTuples_iff.mp ht
      have hfin : (configOfTuple t).pts.Finite := (pts_configOfTuple t).symm ▸ Set.finite_range t
      have hcard : (configOfTuple t).pts.ncard = m := by
        rw [pts_configOfTuple, ← image_univ, Set.ncard_image_of_injective univ ht'.1,
          Set.ncard_univ, Nat.card_fin]
      have hcfg (γ : PointConfig S) : configHigherPapangelou lam (configOfTuple t) γ =
          (m.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin m),
            higherPapangelou lam m (t ∘ σ) γ := by
        rw [configHigherPapangelou_def, ite_eq_left_iff.mpr (fun h ↦ absurd hfin h)]
        have hts0 : ∀ (n : ℕ) (A : Set S), n = m → A = range t →
            (n.factorial : ℝ≥0∞)⁻¹ * ∑' u : distinctTuples n A, higherPapangelou lam n u.1 γ =
              (m.factorial : ℝ≥0∞)⁻¹ *
                ∑' u : distinctTuples m (range t), higherPapangelou lam m u.1 γ := by
          rintro _ _ rfl rfl; rfl
        rw [hts0 _ _ hcard (pts_configOfTuple t), ← (permEquivDistinctTuples ht'.1).tsum_eq,
          tsum_fintype]
        rfl
      rw [betschJanossy_def, indicator_of_mem (show (configOfTuple t).pts ⊆ B from
          pts_configOfTuple t ▸ ht'.2), lintegral_congr fun γ ↦ hcfg γ,
        lintegral_const_mul (m.factorial : ℝ≥0∞)⁻¹
          (f := fun γ ↦ ∑ σ : Equiv.Perm (Fin m), higherPapangelou lam m (t ∘ σ) γ)
          (Finset.measurable_sum _ fun σ _ ↦ (measurable_higherPapangelou hlam m).comp
            ((measurable_const (a := t ∘ σ)).prodMk measurable_id)),
        lintegral_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin m)))
          (f := fun (σ : Equiv.Perm (Fin m)) (γ : PointConfig S) ↦
            higherPapangelou lam m (t ∘ σ) γ)
          (fun σ _ ↦ (measurable_higherPapangelou hlam m).comp
            ((measurable_const (a := t ∘ σ)).prodMk measurable_id)),
        mul_assoc, Finset.sum_mul]
    rw [heq_t, lintegral_const_mul (m.factorial : ℝ≥0∞)⁻¹
        (f := fun t ↦ ∑ σ : Equiv.Perm (Fin m),
          (∫⁻ γ in E, higherPapangelou lam m (t ∘ σ) γ ∂P) * G (configOfTuple t))
        (Finset.measurable_sum _ fun σ _ ↦ hperm_fun σ)]
    congr 1
    exact lintegral_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin m)))
      (f := fun (σ : Equiv.Perm (Fin m)) (t : Fin m → S) ↦
        (∫⁻ γ in E, higherPapangelou lam m (t ∘ σ) γ ∂P) * G (configOfTuple t))
      (fun σ _ ↦ hperm_fun σ)
  rw [hrhs_t]
  have hperm_eq (σ : Equiv.Perm (Fin m)) :
      ∫⁻ t : Fin m → S in distinctTuples m B,
          (∫⁻ γ in E, higherPapangelou lam m (t ∘ σ) γ ∂P) * G (configOfTuple t)
          ∂Measure.pi (fun _ ↦ ν) =
        ∫⁻ t : Fin m → S in distinctTuples m B,
          (∫⁻ γ in E, higherPapangelou lam m t γ ∂P) * G (configOfTuple t)
          ∂Measure.pi (fun _ ↦ ν) := by
    let Φ_base : (Fin m → S) → ℝ≥0∞ := (distinctTuples m B).indicator
      (fun u ↦ (∫⁻ γ in E, higherPapangelou lam m u γ ∂P) * G (configOfTuple u))
    have hΦ_base : Measurable Φ_base :=
      (((measurable_higherPapangelou hlam m).lintegral_prod_right' (ν := P.restrict E)).mul
        (hG.comp (measurable_configOfTuple m))).indicator (measurableSet_distinctTuples m hBm)
    rw [← lintegral_indicator (measurableSet_distinctTuples m hBm),
      ← lintegral_indicator (measurableSet_distinctTuples m hBm)]
    calc ∫⁻ t : Fin m → S, (distinctTuples m B).indicator (fun t ↦
            (∫⁻ γ in E, higherPapangelou lam m (t ∘ σ) γ ∂P) * G (configOfTuple t)) t
            ∂Measure.pi (fun _ ↦ ν)
        = ∫⁻ t : Fin m → S, Φ_base (t ∘ σ) ∂Measure.pi (fun _ ↦ ν) := lintegral_congr fun t ↦ by
            have hinj_eq : Function.Injective (t ∘ σ) ↔ Function.Injective t :=
              ⟨fun h a b hab ↦ σ.symm.injective (h (by simp [Function.comp_apply, hab])),
               fun h ↦ h.comp σ.injective⟩
            have hr_eq : Set.range (t ∘ σ) = Set.range t := by
              rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]
            have hmem : t ∘ σ ∈ distinctTuples m B ↔ t ∈ distinctTuples m B := by
              rw [mem_distinctTuples_iff, mem_distinctTuples_iff, hinj_eq, hr_eq]
            have hcfg : configOfTuple (t ∘ σ) = configOfTuple t := by
              ext y; rw [pts_configOfTuple, pts_configOfTuple, hr_eq]
            by_cases ht : t ∈ distinctTuples m B
            · dsimp only [Φ_base]; rw [indicator_of_mem ht, indicator_of_mem (hmem.mpr ht), hcfg]
            · dsimp only [Φ_base]; rw [indicator_of_notMem ht, indicator_of_notMem (mt hmem.mp ht)]
      _ = ∫⁻ t : Fin m → S, Φ_base t ∂Measure.pi (fun _ ↦ ν) :=
          lintegral_pi_comp_perm ν σ hΦ_base
  simp_rw [hperm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero
    m)) (ENNReal.natCast_ne_top _), one_mul]

/-- Under the two-step fresh-point cocycle condition, `betschJanossy` evaluated on a distinct
tuple `configOfTuple t` inside `B` reduces to `∫⁻ γ in {γ | γ ∩ B = ∅}, higherPapangelou lam m t
γ ∂P`. -/
theorem betschJanossy_eq_of_cocycle {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (lam : S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam u γ * lam v (γ.insertPt u) = lam v γ * lam u (γ.insertPt v))
    (P : Measure (PointConfig S)) {B : Set S} (hBm : MeasurableSet B) {m : ℕ} {t : Fin m → S}
    (ht : t ∈ distinctTuples m B) :
    betschJanossy lam P B (configOfTuple t) =
      ∫⁻ γ in {γ : PointConfig S | γ.pts ∩ B = ∅}, higherPapangelou lam m t γ ∂P := by
  classical
  have ht' := mem_distinctTuples_iff.mp ht
  rw [betschJanossy_def, indicator_of_mem (show (configOfTuple t).pts ⊆ B from
    pts_configOfTuple t ▸ ht'.2)]
  refine setLIntegral_congr_fun (measurableSet_pts_inter_eq_empty hBm) (fun γ hγ ↦ ?_)
  have hdisj : Disjoint (range t) γ.pts := disjoint_left.mpr fun x hx hγx ↦
    (eq_empty_iff_forall_notMem.mp hγ x) ⟨hγx, ht'.2 hx⟩
  exact configHigherPapangelou_configOfTuple_of_cocycle lam hcoc ht'.1 hdisj

/-- Void-conditioned form of Betsch's local Janossy representation:
`betschJanossy lam P B ω = E[configHigherPapangelou lam ω · | X ∩ B = ∅] * V(B)` whenever
`ω.pts ⊆ B` and `V(B) ≠ 0`. -/
theorem betschJanossy_cond_void {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S))
    [IsFiniteMeasure P] {B : Set S} (hBm : MeasurableSet B) (hV : voidProbConfig P B ≠ 0)
    {ω : PointConfig S} (hω : ω.pts ⊆ B) :
    betschJanossy lam P B ω =
      (∫⁻ γ, configHigherPapangelou lam ω γ ∂P[|{γ : PointConfig S | γ.pts ∩ B = ∅}]) *
        voidProbConfig P B := by
  classical
  let E : Set (PointConfig S) := {γ : PointConfig S | γ.pts ∩ B = ∅}
  have _ : MeasurableSet E := measurableSet_pts_inter_eq_empty hBm
  have hPE : P E = voidProbConfig P B := (voidProbConfig_def P B).symm
  have hVtop : voidProbConfig P B ≠ ⊤ := by rw [voidProbConfig_def]; exact measure_ne_top P _
  rw [betschJanossy_def, indicator_of_mem hω, ProbabilityTheory.cond, lintegral_smul_measure,
    smul_eq_mul, hPE, mul_right_comm, ENNReal.inv_mul_cancel hV hVtop, one_mul]

/-- Whole-space local Janossy representation:
`betschJanossy lam P univ ω = configHigherPapangelou lam ω PointConfig.empty * voidProbConfig P
univ`. -/
theorem betschJanossy_univ_eq {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S))
    (ω : PointConfig S) :
    betschJanossy lam P Set.univ ω =
      configHigherPapangelou lam ω PointConfig.empty * voidProbConfig P Set.univ := by
  classical
  have hEm : MeasurableSet {γ : PointConfig S | γ.pts ∩ Set.univ = ∅} :=
    measurableSet_pts_inter_eq_empty MeasurableSet.univ
  have hE : {γ : PointConfig S | γ.pts ∩ Set.univ = ∅} = {PointConfig.empty} := by
    ext γ; simp [PointConfig.ext_iff]
  rw [betschJanossy_def, indicator_of_mem (subset_univ ω.pts), voidProbConfig_def,
    setLIntegral_congr_fun hEm (g := fun _ ↦ configHigherPapangelou lam ω PointConfig.empty)
      (fun γ hγ ↦ by rw [show γ = PointConfig.empty from mem_singleton_iff.mp (hE ▸ hγ)]),
    setLIntegral_const, mul_comm]

/-- Whole-space Betsch Janossy density on a distinct tuple `configOfTuple t` under the cocycle
condition: `j(x) = λ^{#x}(x; ∅) V(S)`. -/
theorem betschJanossy_univ_configOfTuple_of_cocycle {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (lam : S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam u γ * lam v (γ.insertPt u) = lam v γ * lam u (γ.insertPt v))
    (P : Measure (PointConfig S)) {m : ℕ} {t : Fin m → S} (ht : Function.Injective t) :
    betschJanossy lam P Set.univ (configOfTuple t) =
      higherPapangelou lam m t PointConfig.empty * voidProbConfig P Set.univ := by
  rw [betschJanossy_univ_eq,
    configHigherPapangelou_configOfTuple_of_cocycle lam hcoc ht (by simp)]

/-- Sequential product expansion of `higherPapangelou`:
`λⁿ(x₁,…,xₙ; ω) = ∏ i, λ(xᵢ; ω ∪ {x₀,…,xᵢ₋₁})`. -/
theorem higherPapangelou_eq_fin_prod {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ≥0∞) :
    ∀ (m : ℕ) (x : Fin m → S) (ω : PointConfig S), higherPapangelou lam m x ω =
      ∏ i : Fin m, lam (x i) (ω.union (configOfTuple
        (fun j : Fin i ↦ x ⟨j.1, j.2.trans i.isLt⟩)))
  | 0, _, _ => by simp
  | m + 1, x, ω => by
    have ih := higherPapangelou_eq_fin_prod lam m (Fin.init x) ω
    have hprod : (∏ i : Fin m, lam (Fin.init x i) (ω.union (configOfTuple
          (fun j : Fin i ↦ Fin.init x ⟨j.1, j.2.trans i.isLt⟩)))) =
        ∏ i : Fin m, lam (x i.castSucc) (ω.union (configOfTuple
          (fun j : Fin i.castSucc ↦ x ⟨j.1, j.2.trans i.castSucc.isLt⟩))) := rfl
    have hlast : lam (x (Fin.last m)) (ω.union (configOfTuple (Fin.init x))) =
        lam (x (Fin.last m)) (ω.union (configOfTuple
          (fun j : Fin (Fin.last m) ↦ x ⟨j.1, j.2.trans (Fin.last m).isLt⟩))) := rfl
    rw [Fin.prod_univ_castSucc, ← hprod, ← hlast, ← ih]
    conv_lhs => rw [← Fin.snoc_init_self x, higherPapangelou_snoc]

/-- Log-likelihood representation via sequential conditional intensities and void probability:
`ℓ(θ; x) = ∑ i, log λ_θ(xᵢ; {x₀,…,xᵢ₋₁}) + log V_θ(S)`. -/
theorem logLikelihood_betschJanossy_univ {S Θ : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (lam : Θ → S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ θ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam θ u γ * lam θ v (γ.insertPt u) = lam θ v γ * lam θ u (γ.insertPt v))
    (P : Θ → Measure (PointConfig S)) [∀ θ, IsProbabilityMeasure (P θ)] (θ : Θ)
    {m : ℕ} {t : Fin m → S} (ht : Function.Injective t)
    (hpos : ∀ i : Fin m, lam θ (t i)
      (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩)) ≠ 0)
    (htop : ∀ i : Fin m, lam θ (t i)
      (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩)) ≠ ⊤)
    (hVpos : voidProbConfig (P θ) Set.univ ≠ 0) :
    logLikelihood (fun θ' ω ↦ betschJanossy (lam θ') (P θ') Set.univ ω) θ (configOfTuple t) =
      (∑ i : Fin m, Real.log (lam θ (t i)
        (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal) +
        Real.log (voidProbConfig (P θ) Set.univ).toReal := by
  let a : Fin m → ℝ≥0∞ := fun i ↦ lam θ (t i)
    (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))
  have ha_real_ne : ∀ i ∈ (Finset.univ : Finset (Fin m)), (a i).toReal ≠ 0 := fun i _ ↦
    ENNReal.toReal_ne_zero.mpr ⟨hpos i, htop i⟩
  have hVtop : voidProbConfig (P θ) Set.univ ≠ ⊤ := by
    rw [voidProbConfig_def]; exact measure_ne_top (P θ) _
  have hprod_pos : (∏ i : Fin m, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hpos i
  have hprod_top : (∏ i : Fin m, a i) ≠ ⊤ := ENNReal.prod_ne_top fun i _ ↦ htop i
  have hlam_eq : higherPapangelou (lam θ) m t PointConfig.empty = ∏ i : Fin m, a i := by
    rw [higherPapangelou_eq_fin_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [a]
  rw [logLikelihood_def, betschJanossy_univ_configOfTuple_of_cocycle (lam θ) (hcoc θ) (P θ) ht,
    hlam_eq, ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_ne_zero.mpr ⟨hprod_pos, hprod_top⟩)
      (ENNReal.toReal_ne_zero.mpr ⟨hVpos, hVtop⟩), ENNReal.toReal_prod, Real.log_prod ha_real_ne]

/-- Energy form of the whole-space Betsch local Janossy density for real-valued energies
`E : PointConfig S → ℝ`: if `λ^{#x}(x; ∅) = exp(-E(x)) / exp(-E(∅))`, then
`j(x) = exp(-E(x) + E(∅)) V(S)`. -/
theorem betschJanossy_univ_energy_form {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (lam : S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam u γ * lam v (γ.insertPt u) = lam v γ * lam u (γ.insertPt v))
    (P : Measure (PointConfig S)) (E : PointConfig S → ℝ) {m : ℕ} {t : Fin m → S}
    (ht : Function.Injective t)
    (hE_ratio : higherPapangelou lam m t PointConfig.empty =
      ENNReal.ofReal (Real.exp (-E (configOfTuple t))) /
        ENNReal.ofReal (Real.exp (-E PointConfig.empty))) :
    betschJanossy lam P Set.univ (configOfTuple t) =
      ENNReal.ofReal (Real.exp (-E (configOfTuple t) + E PointConfig.empty)) *
        voidProbConfig P Set.univ := by
  rw [betschJanossy_univ_configOfTuple_of_cocycle lam hcoc P ht, hE_ratio, div_eq_mul_inv,
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]

/-- Log-likelihood identity in energy-difference form for real-valued energies. -/
theorem logLikelihood_betschJanossy_univ_energy {S Θ : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (lam : Θ → S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ θ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam θ u γ * lam θ v (γ.insertPt u) = lam θ v γ * lam θ u (γ.insertPt v))
    (P : Θ → Measure (PointConfig S)) [∀ θ, IsProbabilityMeasure (P θ)]
    (E : Θ → PointConfig S → ℝ) (θ : Θ) {m : ℕ} {t : Fin m → S} (ht : Function.Injective t)
    (hE_ratio : higherPapangelou (lam θ) m t PointConfig.empty =
      ENNReal.ofReal (Real.exp (-E θ (configOfTuple t))) /
        ENNReal.ofReal (Real.exp (-E θ PointConfig.empty)))
    (hVpos : voidProbConfig (P θ) Set.univ ≠ 0) :
    logLikelihood (fun θ' ω ↦ betschJanossy (lam θ') (P θ') Set.univ ω) θ (configOfTuple t) =
      -E θ (configOfTuple t) + E θ PointConfig.empty +
        Real.log (voidProbConfig (P θ) Set.univ).toReal := by
  have hVtop : voidProbConfig (P θ) Set.univ ≠ ⊤ := by
    rw [voidProbConfig_def]; exact measure_ne_top (P θ) _
  rw [logLikelihood_def, betschJanossy_univ_energy_form (lam θ) (hcoc θ) (P θ) (E θ) ht hE_ratio,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' (ENNReal.toReal_ne_zero.mpr ⟨hVpos, hVtop⟩), Real.log_exp]

/-- Partition function identity from Betsch's whole-space representation for extended-real energies:
`Z = exp(-E(∅)) / V(S)`. -/
theorem partitionFun_betschJanossy_univ {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S))
    [IsFiniteMeasure P] (E : PointConfig S → EReal) {Z : ℝ≥0∞} (hZ0 : Z ≠ 0) (hZtop : Z ≠ ⊤)
    (hV0 : voidProbConfig P Set.univ ≠ 0)
    (hmatch : betschJanossy lam P Set.univ PointConfig.empty =
      energyJanossy E Z Set.univ PointConfig.empty) :
    Z = EReal.exp (-E PointConfig.empty) / voidProbConfig P Set.univ := by
  classical
  rw [betschJanossy_univ_eq, configHigherPapangelou_empty, one_mul, energyJanossy_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd (subset_univ _) h)] at hmatch
  have hZV : Z * voidProbConfig P Set.univ = EReal.exp (-E PointConfig.empty) := by
    rw [hmatch, ← mul_assoc, ENNReal.mul_inv_cancel hZ0 hZtop, one_mul]
  have hVtop : voidProbConfig P Set.univ ≠ ⊤ := by
    rw [voidProbConfig_def]; exact measure_ne_top P _
  rw [← hZV, mul_div_assoc, ENNReal.div_self hV0 hVtop, mul_one]

end BetschJanossy

/-! ### Generating-functional thinning representation, Poisson converse, and
hard-core Gibbs counterexample -/

section ThinningAndTheoremGF

/-- Independent `p`-thinning of a homogeneous Poisson random measure of rate `α` on a Polish
metric Borel space with boundedly finite `ν` produces a Poisson configuration law whose generating
functional and void probabilities satisfy `G(f) = exp(-∫ (1 - f(u)) α p(u) dν(u))` and
`V(B) = exp(-∫_B α p(u) dν(u))`. -/
theorem generatingFunctional_independentThinning_poisson_of_isBounded_lt_top {Ω S : Type*}
    [MeasurableSpace Ω] [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} {ν : Measure S} (hν_bdd : ∀ B, IsBounded B → ν B < ⊤)
    [NullSingletonClass ν] (α : ℝ≥0) {M : Ω → Measure (S × ℝ)}
    (hM : IsPoissonRandomMeasure P M ((α • ν).prod ((volume : Measure ℝ).restrict (Icc 0 1))))
    {p : S → ℝ} (hp : Measurable p) (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∀ u, p u ≤ 1) :
    let Nacc : Ω → Measure S := fun ω ↦ ((M ω).restrict {q : S × ℝ | q.2 ≤ p q.1}).map Prod.fst
    let P_X : Measure (PointConfig S) := P.map (PointConfig.ofMeasure ∘ Nacc)
    let Λ_p : Measure S := ν.withDensity (fun u ↦ (α : ℝ≥0∞) * ENNReal.ofReal (p u))
    IsPoissonRandomMeasure P_X PointConfig.toMeasure Λ_p ∧
      (∀ f : S → ℝ, Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
        generatingFunctional P_X f =
          expNegENNReal (∫⁻ u, ENNReal.ofReal (1 - f u) * ((α : ℝ≥0∞) * ENNReal.ofReal (p u))
            ∂ν)) ∧
      (∀ B : Set S, MeasurableSet B →
        voidProbConfig P_X B =
          expNegENNReal (∫⁻ u in B, (α : ℝ≥0∞) * ENNReal.ofReal (p u) ∂ν)) := by
  intro Nacc P_X Λ_p
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have hthin := hM.thinning_of_prod_restrict_Icc hp hp0 hp1
  have hNacc_prm0 : IsPoissonRandomMeasure P Nacc
      ((α • ν).withDensity fun u ↦ ENNReal.ofReal (p u)) := hthin.2.1
  have hΛeq : ((α • ν).withDensity fun u ↦ ENNReal.ofReal (p u)) = Λ_p := by
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_smul,
      lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
      ← lintegral_const_mul (μ := ν.restrict s) (f := fun a ↦ ENNReal.ofReal (p a))
        (α : ℝ≥0∞) (ENNReal.measurable_ofReal.comp hp)]
  have hNacc_prm : IsPoissonRandomMeasure P Nacc Λ_p := hΛeq ▸ hNacc_prm0
  have hNacc_meas : Measurable Nacc := hNacc_prm.measurable
  have hΛ_bdd : ∀ B, IsBounded B → Λ_p B < ⊤ := fun B hBb ↦ by
    have hle : Λ_p B ≤ (α • ν) B := by
      rw [← hΛeq]
      exact (withDensity_mono (ae_of_all _ fun u ↦ ENNReal.ofReal_le_one.mpr (hp1 u)) B).trans_eq
        (by rw [show (fun _ : S ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one])
    exact hle.trans_lt (by
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hν_bdd B hBb))
  have hΛ_sf : SigmaFinite Λ_p := sigmaFinite_of_isBounded_lt_top hΛ_bdd
  have hΛ_null : NullSingletonClass Λ_p := nullSingletonClass_withDensity_local ν _
  have hmeas_of : Measurable (PointConfig.ofMeasure : Measure S → PointConfig S) :=
    measurable_ofMeasure_of_polish
  have hae_map : ∀ᵐ μ ∂(P.map Nacc), PointConfig.toMeasure (PointConfig.ofMeasure μ) = μ := by
    rw [hNacc_prm.map_eq_poissonLaw]
    filter_upwards [ae_isSimpleBoundedFiniteIntegerValued_poissonLaw Λ_p hΛ_bdd] with μ
      ⟨hbdd, hint, hs⟩
    exact toMeasure_ofMeasure_of_isBounded_lt_top hbdd hint hs
  have hae_ω : ∀ᵐ ω ∂P, PointConfig.toMeasure (PointConfig.ofMeasure (Nacc ω)) = Nacc ω :=
    ae_of_ae_map hNacc_meas.aemeasurable hae_map
  have hP_X : IsPoissonRandomMeasure P_X PointConfig.toMeasure Λ_p :=
    (hNacc_prm.congr (PointConfig.measurable_toMeasure.comp
      (hmeas_of.comp hNacc_meas))
      (hae_ω.mono fun _ h ↦ h.symm)).of_identDistrib
      PointConfig.measurable_toMeasure
      ⟨(PointConfig.measurable_toMeasure.comp (hmeas_of.comp hNacc_meas)).aemeasurable,
        PointConfig.measurable_toMeasure.aemeasurable, by
          dsimp only [P_X]
          rw [Measure.map_map PointConfig.measurable_toMeasure
            (hmeas_of.comp hNacc_meas)]⟩
  have hdens_meas : Measurable fun u ↦ (α : ℝ≥0∞) * ENNReal.ofReal (p u) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp hp)
  exact ⟨hP_X, fun f hf hf01 ↦ generatingFunctional_poisson_withDensity hdens_meas hP_X hf hf01,
    fun B hB ↦ voidProbConfig_poisson_withDensity hP_X hB⟩

/-- Independent `p`-thinning of a homogeneous Poisson random measure of rate `α` produces a
Poisson configuration law whose generating functional and void probabilities satisfy
`G(f) = exp(-∫ (1 - f(u)) α p(u) dν(u))` and `V(B) = exp(-∫_B α p(u) dν(u))`. -/
theorem generatingFunctional_independentThinning_poisson {Ω S : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S] {P : Measure Ω}
    {ν : Measure S} [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    (α : ℝ≥0) {M : Ω → Measure (S × ℝ)}
    (hM : IsPoissonRandomMeasure P M ((α • ν).prod ((volume : Measure ℝ).restrict (Icc 0 1))))
    {p : S → ℝ} (hp : Measurable p) (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∀ u, p u ≤ 1) :
    let Nacc : Ω → Measure S := fun ω ↦ ((M ω).restrict {q : S × ℝ | q.2 ≤ p q.1}).map Prod.fst
    let P_X : Measure (PointConfig S) := P.map (PointConfig.ofMeasure ∘ Nacc)
    let Λ_p : Measure S := ν.withDensity (fun u ↦ (α : ℝ≥0∞) * ENNReal.ofReal (p u))
    IsPoissonRandomMeasure P_X PointConfig.toMeasure Λ_p ∧
      (∀ f : S → ℝ, Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
        generatingFunctional P_X f =
          expNegENNReal (∫⁻ u, ENNReal.ofReal (1 - f u) * ((α : ℝ≥0∞) * ENNReal.ofReal (p u))
            ∂ν)) ∧
      (∀ B : Set S, MeasurableSet B →
        voidProbConfig P_X B =
          expNegENNReal (∫⁻ u in B, (α : ℝ≥0∞) * ENNReal.ofReal (p u) ∂ν)) :=
  generatingFunctional_independentThinning_poisson_of_isBounded_lt_top
    (isBounded_lt_top_of_isLocallyFinite ν) α hM hp hp0 hp1

/-- Void probability evaluation for independent `p`-thinning of a homogeneous Poisson random
measure of rate `α` on a Polish metric Borel space with boundedly finite `ν`. -/
theorem voidProbConfig_independentThinning_poisson_of_isBounded_lt_top {Ω S : Type*}
    [MeasurableSpace Ω] [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} {ν : Measure S} (hν_bdd : ∀ B, IsBounded B → ν B < ⊤)
    [NullSingletonClass ν] (α : ℝ≥0) {M : Ω → Measure (S × ℝ)}
    (hM : IsPoissonRandomMeasure P M ((α • ν).prod ((volume : Measure ℝ).restrict (Icc 0 1))))
    {p : S → ℝ} (hp : Measurable p) (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∀ u, p u ≤ 1)
    {B : Set S} (hB : MeasurableSet B) :
    voidProbConfig (P.map (PointConfig.ofMeasure ∘ fun ω ↦
        ((M ω).restrict {q : S × ℝ | q.2 ≤ p q.1}).map Prod.fst)) B =
      expNegENNReal (∫⁻ u in B, (α : ℝ≥0∞) * ENNReal.ofReal (p u) ∂ν) :=
  (generatingFunctional_independentThinning_poisson_of_isBounded_lt_top hν_bdd α hM hp hp0
    hp1).2.2 B hB

/-- Void probability evaluation for independent `p`-thinning of a homogeneous Poisson random
measure of rate `α`. -/
theorem voidProbConfig_independentThinning_poisson {Ω S : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S] {P : Measure Ω}
    {ν : Measure S} [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    (α : ℝ≥0) {M : Ω → Measure (S × ℝ)}
    (hM : IsPoissonRandomMeasure P M ((α • ν).prod ((volume : Measure ℝ).restrict (Icc 0 1))))
    {p : S → ℝ} (hp : Measurable p) (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∀ u, p u ≤ 1)
    {B : Set S} (hB : MeasurableSet B) :
    voidProbConfig (P.map (PointConfig.ofMeasure ∘ fun ω ↦
        ((M ω).restrict {q : S × ℝ | q.2 ≤ p q.1}).map Prod.fst)) B =
      expNegENNReal (∫⁻ u in B, (α : ℝ≥0∞) * ENNReal.ofReal (p u) ∂ν) :=
  (generatingFunctional_independentThinning_poisson α hM hp hp0 hp1).2.2 B hB

/-- Whole-space Betsch Janossy density combined with an exponential void-probability representation
`V(S) = exp(-∫ q dν)`. -/
theorem betschJanossy_univ_of_voidExp {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (ν : Measure S) (lam : S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam u γ * lam v (γ.insertPt u) = lam v γ * lam u (γ.insertPt v))
    (P : Measure (PointConfig S)) (q : S → ℝ≥0∞)
    (hV : voidProbConfig P Set.univ = expNegENNReal (∫⁻ u, q u ∂ν))
    {m : ℕ} {t : Fin m → S} (ht : Function.Injective t) :
    betschJanossy lam P Set.univ (configOfTuple t) =
      (∏ i : Fin m, lam (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))) *
        expNegENNReal (∫⁻ u, q u ∂ν) := by
  rw [betschJanossy_univ_configOfTuple_of_cocycle lam hcoc P ht, higherPapangelou_eq_fin_prod, hV]
  exact congrArg (· * expNegENNReal (∫⁻ u, q u ∂ν))
    (Finset.prod_congr rfl fun i _ ↦ by simp)

/-- Partition function identity for real-valued energies under an exponential void-probability
representation `V(S) = exp(-∫ q dν)`: `Z = exp(-E(∅) + ∫ q dν)`. -/
theorem partitionFun_betschJanossy_univ_of_voidExp {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (ν : Measure S)
    (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) [IsFiniteMeasure P]
    (E : PointConfig S → ℝ) (q : S → ℝ≥0∞) {Z : ℝ≥0∞} (hZ0 : Z ≠ 0) (hZtop : Z ≠ ⊤)
    (hV : voidProbConfig P Set.univ = expNegENNReal (∫⁻ u, q u ∂ν))
    (hq_int : ∫⁻ u, q u ∂ν ≠ ⊤)
    (hmatch : betschJanossy lam P Set.univ PointConfig.empty =
      energyJanossy (fun η ↦ (E η : EReal)) Z Set.univ PointConfig.empty) :
    Z = ENNReal.ofReal (Real.exp (-E PointConfig.empty + (∫⁻ u, q u ∂ν).toReal)) := by
  have hV0 : voidProbConfig P Set.univ ≠ 0 := by
    rw [hV]; exact (expNegENNReal_pos_iff.mpr hq_int).ne'
  rw [partitionFun_betschJanossy_univ lam P (fun η ↦ (E η : EReal)) hZ0 hZtop hV0 hmatch, hV,
    ← EReal.coe_neg, EReal.exp_coe, div_eq_mul_inv, inv_expNegENNReal hq_int,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]

/-- **Poisson characterization converse for exponential generating functionals**: any measure `P` on
`PointConfig S` whose generating functional on `V(S)` has the exponential form
`G(f) = exp(-∫ (1 - f) dΛ)` for all `f ∈ V(S)` is necessarily a Poisson point process with
intensity `Λ`. -/
theorem isPoissonRandomMeasure_of_generatingFunctional {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {P : Measure (PointConfig S)} {Λ : Measure S}
    (hGF : ∀ f : S → ℝ, IsGenFunTest f →
      generatingFunctional P f = expNegENNReal (∫⁻ u, ENNReal.ofReal (1 - f u) ∂Λ)) :
    IsPoissonRandomMeasure P PointConfig.toMeasure Λ := by
  have h1 : P Set.univ = 1 := by
    have h := hGF (fun _ ↦ 1) isGenFunTest_const_one
    have hgen0 : genFunLogNeg (fun _ : S ↦ (1 : ℝ)) = 0 := funext fun x ↦ by simp
    rw [generatingFunctional_def, hgen0, Measure.laplaceFunctional_zero_test] at h
    simpa using h
  have : IsProbabilityMeasure P := ⟨h1⟩
  refine isPoissonRandomMeasure_of_laplaceFunctional PointConfig.measurable_toMeasure fun φ hφ ↦ ?_
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    let φ_k : ℕ → S → ℝ≥0∞ := fun k ↦ (Metric.closedBall x₀ (k : ℝ)).indicator φ
    let f_k : ℕ → S → ℝ := fun k u ↦ (ENNReal.expNeg (φ_k k u) : ℝ)
    have hφk_meas (k : ℕ) : Measurable (φ_k k) := hφ.indicator measurableSet_closedBall
    have hfk_test (k : ℕ) : IsGenFunTest (f_k k) := by
      refine isGenFunTest_iff.mpr
        ⟨measurable_coe_nnreal_real.comp (ENNReal.measurable_expNeg.comp (hφk_meas k)),
        fun x ↦ ⟨NNReal.zero_le_coe, by exact_mod_cast ENNReal.expNeg_le_one (φ_k k x)⟩,
        (Metric.isBounded_closedBall (x := x₀) (r := (k : ℝ))).subset fun x hx ↦ ?_⟩
      by_contra hnx
      simp only [Function.mem_support, ne_eq, sub_eq_zero] at hx
      apply hx; simp [f_k, φ_k, indicator_of_notMem hnx]
    have hmono : Monotone φ_k := fun m n hmn u ↦ by
      dsimp only [φ_k]
      by_cases hu : u ∈ Metric.closedBall x₀ (m : ℝ)
      · rw [indicator_of_mem hu,
          indicator_of_mem (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn) hu)]
      · rw [indicator_of_notMem hu]; exact bot_le
    have hsup : (fun u ↦ ⨆ k, φ_k k u) = φ := funext fun u ↦ by
      obtain ⟨k₀, hk₀⟩ := exists_nat_ge (dist u x₀)
      have hu : φ_k k₀ u = φ u := indicator_of_mem (Metric.mem_closedBall.mpr hk₀) _
      exact le_antisymm (iSup_le fun k ↦ indicator_le_self _ _ _)
        (hu ▸ le_iSup (fun k ↦ φ_k k u) k₀)
    have hformula (k : ℕ) : P.laplaceFunctional PointConfig.toMeasure (φ_k k) =
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (φ_k k x) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) := by
      have hgf := hGF (f_k k) (hfk_test k)
      rw [generatingFunctional_def, show genFunLogNeg (f_k k) = φ_k k from
        funext fun u ↦ genFunLogNeg_expNeg (φ_k k) u] at hgf
      rw [hgf, expNegENNReal_def, lintegral_congr fun u ↦ (one_sub_expNeg_eq_ofReal (φ_k k) u).symm]
    have hl := Measure.tendsto_laplaceFunctional_iSup (P := P) PointConfig.measurable_toMeasure
      hφk_meas hmono
    rw [hsup] at hl; simp_rw [hformula] at hl
    refine tendsto_nhds_unique hl ?_
    refine ENNReal.continuous_coe.continuousAt.tendsto.comp
      (ENNReal.continuous_expNeg.continuousAt.tendsto.comp ?_)
    refine lintegral_tendsto_of_tendsto_of_monotone (fun k ↦ (measurable_const.sub
      (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (hφk_meas k)))).aemeasurable)
      (ae_of_all _ fun u _ _ hmn ↦ ENNReal.monotone_one_sub_expNeg (hmono hmn u))
      (ae_of_all _ fun u ↦ ?_)
    exact (ENNReal.continuous_sub_left ENNReal.coe_ne_top).continuousAt.tendsto.comp
      ((ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
        (hsup ▸ tendsto_atTop_iSup fun m n hmn ↦ hmono hmn u))
  · have : IsEmpty S := not_nonempty_iff.mp hne
    let f : S → ℝ := fun u ↦ (ENNReal.expNeg (φ u) : ℝ)
    have hf_test : IsGenFunTest f := isGenFunTest_iff.mpr
      ⟨fun s _ ↦ by rw [Set.eq_empty_of_isEmpty (f ⁻¹' s)]; exact MeasurableSet.empty,
        fun u ↦ IsEmpty.elim ‹_› u,
        by rw [Set.eq_empty_of_isEmpty (Function.support fun x ↦ 1 - f x)]
           exact Bornology.isBounded_empty⟩
    have hgf := hGF f hf_test
    rw [generatingFunctional_def, show genFunLogNeg f = φ from funext fun u ↦ IsEmpty.elim ‹_› u]
      at hgf
    rw [hgf, expNegENNReal_def, lintegral_congr fun u ↦ IsEmpty.elim ‹_› u]

/-- Symmetric hard-core pair potential `φ(x, y) = ∞` if `dist x y ≤ R` and `0` otherwise. -/
def hardCorePairPotential {S : Type*} [PseudoMetricSpace S] (R : ℝ) (x y : S) : ℝ≥0∞ := by
  classical exact if dist x y ≤ R then ⊤ else 0

/-- Defining equation for `hardCorePairPotential`. -/
theorem hardCorePairPotential_def {S : Type*} [PseudoMetricSpace S] (R : ℝ) (x y : S) :
    hardCorePairPotential R x y = by
      classical exact if dist x y ≤ R then ⊤ else 0 := (rfl)

/-- Symmetry of `hardCorePairPotential`. -/
theorem isSymmetricPairPotential_hardCorePairPotential {S : Type*} [PseudoMetricSpace S]
    (R : ℝ) : IsSymmetricPairPotential (hardCorePairPotential (S := S) R) := by
  rw [isSymmetricPairPotential_iff]
  intro x y; classical simp [hardCorePairPotential_def, dist_comm]

/-- Joint measurability of `hardCorePairPotential`. -/
theorem measurable_hardCorePairPotential {S : Type*} [PseudoMetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] (R : ℝ) :
    Measurable (Function.uncurry (hardCorePairPotential (S := S) R)) := by
  classical
  change Measurable fun p : S × S ↦ if dist p.1 p.2 ≤ R then (⊤ : ℝ≥0∞) else 0
  exact Measurable.ite (measurableSet_le continuous_dist.measurable measurable_const)
    measurable_const measurable_const

/-- Finite-volume hard-core Gibbs measure on `[0, 1] ⊆ ℝ` with activity `1`, inverse
temperature `1`, hard-core radius `R = 2`, and empty boundary condition. -/
def hardCoreGibbsMeasureIcc : Measure (PointConfig ℝ) :=
  gibbsSpecMeasure (volume : Measure ℝ) (hardCorePairPotential (S := ℝ) 2) 1 1 (Icc 0 1)
    PointConfig.empty

/-- Defining equation for `hardCoreGibbsMeasureIcc`. -/
theorem hardCoreGibbsMeasureIcc_def : hardCoreGibbsMeasureIcc =
    gibbsSpecMeasure (volume : Measure ℝ) (hardCorePairPotential (S := ℝ) 2) 1 1 (Icc 0 1)
      PointConfig.empty := (rfl)

/-- Alias for `hardCoreGibbsMeasureIcc_def`. -/
theorem hardCoreGibbsMeasure_Icc_def : hardCoreGibbsMeasureIcc =
    gibbsSpecMeasure (volume : Measure ℝ) (hardCorePairPotential (S := ℝ) 2) 1 1 (Icc 0 1)
      PointConfig.empty := (rfl)

/-- `hardCoreGibbsMeasureIcc` is a probability measure. -/
scoped instance instIsProbabilityMeasureHardCoreGibbsMeasureIcc :
    IsProbabilityMeasure hardCoreGibbsMeasureIcc := by
  rw [hardCoreGibbsMeasure_Icc_def]
  exact isProbabilityMeasure_gibbsSpecMeasure (volume : Measure ℝ)
    (measurable_hardCorePairPotential (S := ℝ) 2) 1 1 measurableSet_Icc
    (by simp [Real.volume_Icc]) PointConfig.empty

/-- `hardCoreGibbsMeasureIcc` satisfies `SatisfiesGeneralGNZ` with locally stable (`α = 1`)
and repulsive hard-core conditional intensity. -/
theorem satisfiesGeneralGNZ_hardCoreGibbsMeasure_Icc :
    let B : Set ℝ := Icc 0 1
    let lam_hc : ℝ → PointConfig ℝ → ℝ≥0∞ := fun u ω ↦
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) u *
        insertionBoltzmannFactor (hardCorePairPotential 2) 1 u ω
    SatisfiesGeneralGNZ (volume : Measure ℝ) lam_hc hardCoreGibbsMeasureIcc ∧
      IsLocallyStable lam_hc 1 ∧ IsRepulsive lam_hc := by
  intro B lam_hc
  have hgnz0 := satisfiesGNZ_gibbsSpecMeasure (volume : Measure ℝ)
    (isSymmetricPairPotential_hardCorePairPotential (S := ℝ) 2)
    (measurable_hardCorePairPotential (S := ℝ) 2)
    1 1 (Λ := B) measurableSet_Icc (by simp [B, Real.volume_Icc]) PointConfig.empty
  simp only [PointConfig.empty_window, insertionBoltzmannFactor_empty] at hgnz0
  have hgnz1 := satisfiesGNZ_iff_satisfiesGeneralGNZ.mp hgnz0
  have hgnz : SatisfiesGeneralGNZ (volume : Measure ℝ) lam_hc hardCoreGibbsMeasureIcc := by
    refine satisfiesGeneralGNZ_iff.mpr ⟨inferInstance, fun h hh ↦ ?_⟩
    rw [hardCoreGibbsMeasure_Icc_def, hgnz1.lintegral_tsum_eq hh,
      show ((volume.restrict B).withDensity fun _ : ℝ ↦ (1 : ℝ≥0∞)) = volume.restrict B from
        withDensity_one, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun u ↦ ?_; by_cases hu : u ∈ B
    · rw [indicator_of_mem hu]
      exact lintegral_congr fun ω ↦ by simp [lam_hc, indicator_of_mem hu]
    · rw [indicator_of_notMem hu]
      exact (lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ω ↦ by
        simp [lam_hc, indicator_of_notMem hu])).symm
  have hls : IsLocallyStable lam_hc 1 := isLocallyStable_iff.mpr fun u ω ↦ by
    dsimp only [lam_hc]; by_cases hu : u ∈ B
    · simp only [indicator_of_mem hu, one_mul, ENNReal.coe_one]
      exact insertionBoltzmannFactor_le_one _ _ _ _
    · rw [indicator_of_notMem hu, zero_mul]; exact bot_le
  have hrep : IsRepulsive lam_hc := isRepulsive_iff.mpr fun u ω₁ ω₂ hsub ↦ by
    dsimp only [lam_hc]; by_cases hu : u ∈ B
    · simp only [indicator_of_mem hu, one_mul]
      simpa using (isRepulsive_iff.mp (isRepulsive_insertionBoltzmannFactor
        (hardCorePairPotential 2) 1 1)) u hsub
    · simp [indicator_of_notMem hu]
  exact ⟨hgnz, hls, hrep⟩

private lemma windowBoltzmannWeight_hardCore_Icc_tuple {m : ℕ} {t : Fin m → ℝ}
    (ht : t ∈ distinctTuples m (Icc (0 : ℝ) 1)) :
    windowBoltzmannWeight (hardCorePairPotential 2) 1 (Icc 0 1) (configOfTuple t)
      PointConfig.empty = if m ≤ 1 then 1 else 0 := by
  classical
  have ht' := mem_distinctTuples_iff.mp ht
  cases m with
  | zero =>
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le 1) h), configOfTuple_zero,
      windowBoltzmannWeight_empty_left]
  | succ m =>
    cases m with
    | zero =>
      have heq : configOfTuple t = PointConfig.singleton (t 0) := by
        ext x; simp [pts_configOfTuple, Set.range_unique]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), heq, windowBoltzmannWeight_def,
        windowPairHamiltonian_def, internalPairEnergy_singleton, boundaryPairEnergy_empty_right,
        add_zero, mul_zero, expNegENNReal_zero]
    | succ m =>
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), windowBoltzmannWeight_def, ENNReal.coe_one,
        one_mul, expNegENNReal_eq_zero_iff]
      refine top_unique ?_
      rw [windowPairHamiltonian_def]
      refine le_add_of_le_of_nonneg ?_ bot_le
      rw [internalPairEnergy_def, pts_configOfTuple, inter_eq_left.mpr ht'.2]
      let p0 : Fin 2 → ℝ := ![t 0, t 1]
      have hp0 : p0 ∈ distinctTuples 2 (range t) := mem_distinctTuples_iff.mpr
        ⟨fun i j hij ↦ by
          fin_cases i <;> fin_cases j
          · rfl
          · exact False.elim ((Fin.zero_ne_one : (0 : Fin (m + 2)) ≠ 1) (ht'.1 hij))
          · exact False.elim ((Fin.zero_ne_one.symm : (1 : Fin (m + 2)) ≠ 0) (ht'.1 hij))
          · rfl,
         by rintro _ ⟨i, rfl⟩; fin_cases i <;> exact ⟨_, rfl⟩⟩
      have hle : (⊤ : ℝ≥0∞) ≤ ∑' p : distinctTuples 2 (range t),
          hardCorePairPotential 2 (p.1 0) (p.1 1) := by
        have ht0 : t 0 ∈ Icc (0 : ℝ) 1 := ht'.2 ⟨0, rfl⟩
        have ht1 : t 1 ∈ Icc (0 : ℝ) 1 := ht'.2 ⟨1, rfl⟩
        have hdist : dist (p0 0) (p0 1) ≤ 2 := by
          change dist (t 0) (t 1) ≤ 2
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith [ht0.1, ht0.2, ht1.1, ht1.2]
        have htop : hardCorePairPotential 2 (p0 0) (p0 1) = ⊤ := by
          rw [hardCorePairPotential_def, ite_eq_left_iff.mpr (fun h ↦ absurd hdist h)]
        exact htop.symm.trans_le (le_tsum (fun p : distinctTuples 2 (range t) ↦
          hardCorePairPotential 2 (p.1 0) (p.1 1)) ⟨p0, hp0⟩)
      exact (show (⊤ : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ * ⊤ by simp) ▸
        mul_le_mul_right hle (2 : ℝ≥0∞)⁻¹

/-- Exact generating-functional evaluation for `hardCoreGibbsMeasureIcc` on indicator tests
`f(x) = 1 - c · 1_{[0,1]}(x)` (`0 ≤ c ≤ 1`): `G(f) = 1 - c / 2` (so `V([0, 1]) = 1/2` and
`G(1 - (1/2) 1_{[0,1]}) = 3/4`). -/
theorem hardCoreGibbsMeasure_Icc_generatingFunctional {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    generatingFunctional hardCoreGibbsMeasureIcc
        (fun x : ℝ ↦ 1 - (Icc (0 : ℝ) 1).indicator (fun _ ↦ c) x) =
      ENNReal.ofReal (1 - c / 2) := by
  let B : Set ℝ := Icc 0 1
  let f : ℝ → ℝ := fun x ↦ 1 - B.indicator (fun _ ↦ c) x
  have hBm : MeasurableSet B := measurableSet_Icc
  have hBb : IsBounded B := Metric.isBounded_Icc 0 1
  have hf_meas : Measurable f := measurable_const.sub (measurable_const.indicator hBm)
  have hf01 : ∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ B <;> simp [f, hx]; constructor <;> linarith
  have hf_test : IsGenFunTest f := isGenFunTest_iff.mpr ⟨hf_meas, hf01, hBb.subset fun x hx ↦ by
    by_contra hnx; simp only [Function.mem_support, f, indicator_of_notMem hnx, sub_zero, sub_self,
      ne_eq, not_true_eq_false] at hx⟩
  have hf_supp : Bornology.IsBounded (Function.support fun x ↦ 1 - f x) :=
    (isGenFunTest_iff.mp hf_test).2.2
  let G : PointConfig ℝ → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (∏ x ∈ (ω.finite_inter hf_supp).toFinset, f x)
  have hG_meas : Measurable G := by
    have heq : G = fun ω ↦ (ENNReal.expNeg (∫⁻ x, genFunLogNeg f x ∂ω.toMeasure) : ℝ≥0∞) :=
      funext fun ω ↦ (expNeg_lintegral_genFunLogNeg_eq_prod_of_measurable ω hf_meas hf01
        hf_supp).symm
    rw [heq]; exact Measure.measurable_expNeg_lintegral PointConfig.measurable_toMeasure
      (measurable_genFunLogNeg hf_meas)
  have hlhs_eq : generatingFunctional hardCoreGibbsMeasureIcc f =
      ∫⁻ ω, G ω ∂hardCoreGibbsMeasureIcc :=
    generatingFunctional_eq_lintegral_prod hardCoreGibbsMeasureIcc hf_test
  have h1 : (volume : Measure ℝ).withDensity (fun _ ↦ (1 : ℝ≥0∞)) = volume := withDensity_one
  have : IsLocallyFiniteMeasure ((volume : Measure ℝ).withDensity (fun _ ↦ (1 : ℝ≥0∞))) := by
    rw [h1]; infer_instance
  have hj_pois0 := hasLocalJanossyDensity_poisson_withDensity (volume : Measure ℝ) hBb hBm
    (ρ := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  have hwp : windowPoissonConfigMeasure 1
      ((volume : Measure ℝ).withDensity (fun _ ↦ (1 : ℝ≥0∞))) B =
      windowPoissonConfigMeasure 1 (volume : Measure ℝ) B :=
    windowPoissonConfigMeasure_congr 1 h1 B
  have hj_pois : HasLocalJanossyDensity (volume : Measure ℝ)
      (windowPoissonConfigMeasure 1 (volume : Measure ℝ) B) B
      (fun η ↦ {η' : PointConfig ℝ | η'.pts ⊆ B}.indicator
        (fun η' ↦ expNegENNReal (∫⁻ _ in B, (1 : ℝ≥0∞) ∂volume) * ∏' _ : η'.pts, (1 : ℝ≥0∞))
        η) := hwp ▸ hj_pois0
  let j_pois := fun η : PointConfig ℝ ↦ {η' : PointConfig ℝ | η'.pts ⊆ B}.indicator
    (fun η' ↦ expNegENNReal (∫⁻ _ in B, (1 : ℝ≥0∞) ∂volume) * ∏' _ : η'.pts, (1 : ℝ≥0∞)) η
  have hj_eq (H : PointConfig ℝ → ℝ≥0∞) (hH : Measurable H) :
      ∫⁻ ω, H (ω.window B) ∂windowPoissonConfigMeasure 1 (volume : Measure ℝ) B =
        ∑' m : ℕ, (m.factorial : ℝ≥0∞)⁻¹ * expNegENNReal 1 *
          ∫⁻ t : Fin m → ℝ in distinctTuples m B,
            H (configOfTuple t) ∂Measure.pi (fun _ ↦ volume) := by
    rw [(hasLocalJanossyDensity_def volume _ B j_pois).mp hj_pois |>.2.2 hH]
    refine tsum_congr fun m ↦ ?_; rw [mul_assoc]; congr 1
    have hsmul : ∫⁻ t : Fin m → ℝ in distinctTuples m B,
          j_pois (configOfTuple t) * H (configOfTuple t) ∂Measure.pi (fun _ ↦ volume) =
        ∫⁻ t : Fin m → ℝ in distinctTuples m B,
          expNegENNReal 1 * H (configOfTuple t) ∂Measure.pi (fun _ ↦ volume) := by
      refine setLIntegral_congr_fun (measurableSet_distinctTuples m hBm) fun t ht ↦ ?_
      have hvol : volume B = 1 := by simp [B, Real.volume_Icc]
      have hmemB : configOfTuple t ∈ {η' : PointConfig ℝ | η'.pts ⊆ B} := by
        rw [mem_ofPred_eq, pts_configOfTuple]; exact (mem_distinctTuples_iff.mp ht).2
      dsimp only [j_pois]
      rw [indicator_of_mem hmemB, setLIntegral_const, hvol,
        mul_one, show (∏' _ : (configOfTuple t).pts, (1 : ℝ≥0∞)) = 1 by simp, mul_one]
    rw [hsmul, ← lintegral_indicator (measurableSet_distinctTuples m hBm),
      show (distinctTuples m B).indicator (fun t ↦ expNegENNReal 1 * H (configOfTuple t)) =
          fun t ↦ expNegENNReal 1 *
            (distinctTuples m B).indicator (fun u ↦ H (configOfTuple u)) t from
        funext fun t ↦ by by_cases ht : t ∈ distinctTuples m B <;> simp [ht],
      lintegral_const_mul (expNegENNReal 1)
        (f := fun t ↦ (distinctTuples m B).indicator (fun u ↦ H (configOfTuple u)) t)
        ((hH.comp (measurable_configOfTuple m)).indicator (measurableSet_distinctTuples m hBm)),
      lintegral_indicator (measurableSet_distinctTuples m hBm)]
  let w : PointConfig ℝ → ℝ≥0∞ := fun ω ↦
    windowBoltzmannWeight (hardCorePairPotential 2) 1 B ω PointConfig.empty
  have hw_meas : Measurable w :=
    (measurable_windowBoltzmannWeight (measurable_hardCorePairPotential (S := ℝ) 2) 1
      hBm).of_uncurry_right
  have hpi_ae : ∀ᵐ ω ∂windowPoissonConfigMeasure 1 (volume : Measure ℝ) B, ω.window B = ω := by
    rw [ae_iff, ← compl_ofPred]
    exact (prob_compl_eq_zero_iff (measurableSet_eq_fun (measurable_window_of_measurableSet hBm)
      measurable_id)).mpr (windowPoissonConfigMeasure_window_eq_self 1 volume hBm)
  have hG_win (ω : PointConfig ℝ) : G (ω.window B) = G ω := by
    dsimp only [G]
    have hs_eq : ((ω.window B).finite_inter hf_supp).toFinset =
        (ω.finite_inter hf_supp).toFinset := by
      ext x; simp only [Finite.mem_toFinset, mem_inter_iff, PointConfig.pts_window,
        Function.mem_support, ne_eq, sub_eq_zero]
      constructor
      · rintro ⟨⟨hxω, _⟩, hxsupp⟩; exact ⟨hxω, hxsupp⟩
      · rintro ⟨hxω, hxsupp⟩
        have hxB : x ∈ B := by
          by_contra hnx; apply hxsupp; simp [f, indicator_of_notMem hnx]
        exact ⟨⟨hxω, hxB⟩, hxsupp⟩
    rw [hs_eq]
  have heval_w (H : PointConfig ℝ → ℝ≥0∞) (hH : Measurable H) (hH_win : ∀ ω, H (ω.window B) = H ω) :
      ∫⁻ ω, w ω * H ω ∂windowPoissonConfigMeasure 1 (volume : Measure ℝ) B =
        expNegENNReal 1 * H PointConfig.empty +
          expNegENNReal 1 * ∫⁻ x in B, H (PointConfig.singleton x) ∂volume := by
    have hwin_eq : ∫⁻ ω, w ω * H ω ∂windowPoissonConfigMeasure 1 (volume : Measure ℝ) B =
        ∫⁻ ω, w (ω.window B) * H (ω.window B)
          ∂windowPoissonConfigMeasure 1 (volume : Measure ℝ) B :=
      lintegral_congr_ae (hpi_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
    rw [hwin_eq, hj_eq (fun ω ↦ w ω * H ω) (hw_meas.mul hH)]
    have hterm (m : ℕ) : (m.factorial : ℝ≥0∞)⁻¹ * expNegENNReal 1 *
        ∫⁻ t : Fin m → ℝ in distinctTuples m B,
          w (configOfTuple t) * H (configOfTuple t) ∂Measure.pi (fun _ ↦ volume) =
        if m = 0 then expNegENNReal 1 * H PointConfig.empty else if m = 1 then
          expNegENNReal 1 * ∫⁻ x in B, H (PointConfig.singleton x) ∂volume else 0 := by
      have hind_eq : ∫⁻ t : Fin m → ℝ in distinctTuples m B,
            w (configOfTuple t) * H (configOfTuple t) ∂Measure.pi (fun _ ↦ volume) =
          ∫⁻ t : Fin m → ℝ, (distinctTuples m B).indicator
            (fun u ↦ w (configOfTuple u) * H (configOfTuple u)) t ∂Measure.pi (fun _ ↦ volume) :=
        (lintegral_indicator (measurableSet_distinctTuples m hBm) _).symm
      rw [hind_eq]
      cases m with
      | zero =>
        have hF0 : Measurable ((distinctTuples 0 B).indicator
            (fun u ↦ w (configOfTuple u) * H (configOfTuple u))) :=
          ((hw_meas.comp (measurable_configOfTuple 0)).mul
            (hH.comp (measurable_configOfTuple 0))).indicator (measurableSet_distinctTuples 0 hBm)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), pi_zero_eq_dirac volume,
          lintegral_dirac' Fin.elim0 hF0]
        have ht0 : (Fin.elim0 : Fin 0 → ℝ) ∈ distinctTuples 0 B := by simp [distinctTuples_zero]
        dsimp only [w]
        rw [indicator_of_mem ht0, windowBoltzmannWeight_hardCore_Icc_tuple ht0]
        simp [configOfTuple_zero]
      | succ m =>
        cases m with
        | zero =>
          have hF1 : Measurable ((distinctTuples 1 B).indicator
              (fun u ↦ w (configOfTuple u) * H (configOfTuple u))) :=
            ((hw_meas.comp (measurable_configOfTuple 1)).mul
              (hH.comp (measurable_configOfTuple 1))).indicator (measurableSet_distinctTuples 1 hBm)
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
          congr 1
          rw [lintegral_pi_fin_snoc volume 0 hF1, ← lintegral_indicator hBm]
          refine lintegral_congr fun y ↦ ?_
          rw [pi_zero_eq_dirac volume, show (∫⁻ x : Fin 0 → ℝ, (distinctTuples 1 B).indicator
              (fun u ↦ w (configOfTuple u) * H (configOfTuple u)) (Fin.snoc x y)
              ∂Measure.dirac Fin.elim0) = (distinctTuples 1 B).indicator
              (fun u ↦ w (configOfTuple u) * H (configOfTuple u)) (Fin.snoc Fin.elim0 y) from
            lintegral_dirac' Fin.elim0 (hF1.comp (measurable_snoc_pair measurable_id
              measurable_const))]
          have hsnoc : Fin.snoc (Fin.elim0 : Fin 0 → ℝ) y = fun _ : Fin 1 ↦ y := by
            ext i; rw [Fin.eq_zero i]; rfl
          rw [hsnoc]
          by_cases hy : y ∈ B
          · have hmem : (fun _ : Fin 1 ↦ y) ∈ distinctTuples 1 B := mem_distinctTuples_iff.mpr
              ⟨fun i j _ ↦ Subsingleton.elim i j, by rintro _ ⟨_, rfl⟩; exact hy⟩
            have hsing : configOfTuple (fun _ : Fin 1 ↦ y) = PointConfig.singleton y := by
              ext z; simp [pts_configOfTuple]
            dsimp only [w]
            rw [indicator_of_mem hy, indicator_of_mem hmem,
              windowBoltzmannWeight_hardCore_Icc_tuple hmem,
              ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), one_mul, hsing]
          · have hnmem : (fun _ : Fin 1 ↦ y) ∉ distinctTuples 1 B := fun h ↦
              hy ((mem_distinctTuples_iff.mp h).2 ⟨0, rfl⟩)
            rw [indicator_of_notMem hy, indicator_of_notMem hnmem]
        | succ m =>
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
          have h0 : ∫⁻ t : Fin (m + 2) → ℝ, (distinctTuples (m + 2) B).indicator
              (fun u ↦ w (configOfTuple u) * H (configOfTuple u)) t ∂Measure.pi (fun _ ↦ volume) =
              0 := by
            refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun t ↦ ?_)
            by_cases ht : t ∈ distinctTuples (m + 2) B
            · dsimp only [w]
              rw [indicator_of_mem ht, windowBoltzmannWeight_hardCore_Icc_tuple ht,
                ite_eq_right_iff.mpr (fun h ↦ by omega), zero_mul]; rfl
            · simp [indicator_of_notMem ht]
          rw [h0, mul_zero]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm.1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm.2)]]
    simp
  have hZ : windowPartitionFun (volume : Measure ℝ) (hardCorePairPotential 2) 1 1 B
      PointConfig.empty = 2 * expNegENNReal 1 := by
    rw [windowPartitionFun_def,
      show (∫⁻ ω, w ω ∂windowPoissonConfigMeasure 1 (volume : Measure ℝ) B) =
        ∫⁻ ω, w ω * 1 ∂windowPoissonConfigMeasure 1 (volume : Measure ℝ) B from
        lintegral_congr fun _ ↦ (mul_one _).symm, heval_w _ measurable_const (fun _ ↦ rfl)]
    simp only [mul_one, setLIntegral_const, show volume B = 1 by simp [B, Real.volume_Icc]]
    rw [← two_mul]
  have hnum : ∫⁻ ω, w ω * G ω ∂windowPoissonConfigMeasure 1 (volume : Measure ℝ) B =
      expNegENNReal 1 * (1 + ENNReal.ofReal (1 - c)) := by
    rw [heval_w G hG_meas hG_win]
    have hG0 : G PointConfig.empty = 1 := by simp [G, PointConfig.pts_empty]
    have hGx : ∀ x ∈ B, G (PointConfig.singleton x) = ENNReal.ofReal (1 - c) := by
      intro x hxB; dsimp only [G]
      by_cases hc : c = 0
      · have hempty : ((PointConfig.singleton x).finite_inter hf_supp).toFinset = ∅ := by
          ext y; simp [f, hc]
        rw [hempty, Finset.prod_empty, hc, sub_zero, ENNReal.ofReal_one]
      · have hsing : ((PointConfig.singleton x).finite_inter hf_supp).toFinset = {x} := by
          ext y; simp only [Finite.mem_toFinset, mem_inter_iff, PointConfig.pts_singleton,
            mem_singleton_iff, Function.mem_support, ne_eq, sub_eq_zero, Finset.mem_singleton]
          refine ⟨fun h ↦ h.1, ?_⟩
          rintro rfl; refine ⟨rfl, fun h ↦ hc ?_⟩
          simp only [f, indicator_of_mem hxB] at h; linarith
        rw [hsing, Finset.prod_singleton, show f x = 1 - c by simp [f, indicator_of_mem hxB]]
    rw [hG0, setLIntegral_congr_fun hBm hGx, setLIntegral_const,
      show volume B = 1 by simp [B, Real.volume_Icc]]; ring
  rw [hlhs_eq, hardCoreGibbsMeasure_Icc_def, lintegral_gibbsSpecMeasure volume
    (measurable_hardCorePairPotential (S := ℝ) 2) 1 1 hBm PointConfig.empty hG_meas,
    hZ, hnum]
  calc (2 * expNegENNReal 1)⁻¹ * (expNegENNReal 1 * (1 + ENNReal.ofReal (1 - c)))
      = (2 : ℝ≥0∞)⁻¹ * ((expNegENNReal 1)⁻¹ * expNegENNReal 1) *
          (1 + ENNReal.ofReal (1 - c)) := by
          rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))]; ring
    _ = (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 - c)) := by
          rw [ENNReal.inv_mul_cancel (by simp) (expNegENNReal_ne_top 1), mul_one,
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hc1)]
          congr 2; ring
    _ = ENNReal.ofReal (1 - c / 2) := by
          rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) by
            rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
              one_div], ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring

/-- Void probability `V([0, 1]) = 1 / 2` for `hardCoreGibbsMeasureIcc`. -/
theorem hardCoreGibbsMeasure_Icc_voidProb :
    voidProbConfig hardCoreGibbsMeasureIcc (Icc 0 1) = (1 / 2 : ℝ≥0∞) := by
  rw [voidProbConfig_eq_generatingFunctional hardCoreGibbsMeasureIcc measurableSet_Icc]
  have h1 := hardCoreGibbsMeasure_Icc_generatingFunctional (c := 1) zero_le_one le_rfl
  rw [show (fun x : ℝ ↦ 1 - (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) =
      (fun x : ℝ ↦ 1 - (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x) from rfl] at h1
  rw [h1, show (1 - (1 : ℝ) / 2) = 1 / 2 by norm_num, ENNReal.ofReal_div_of_pos zero_lt_two,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- **Counterexample for locally stable non-Poisson Gibbs generating functionals**:
`hardCoreGibbsMeasureIcc` satisfies `SatisfiesGeneralGNZ` with locally stable (`α = 1`) and
repulsive conditional intensity, yet there is no function `q : ℝ → ℝ≥0∞` satisfying
`G(f) = exp(-∫ (1 - f(u)) q(u) du)` for all `f ∈ V(ℝ)` (at `f = 1 - 1_{[0,1]}` vs
`f = 1 - (1/2) 1_{[0,1]}`, `(3/4)^2 ≠ 1/2`). -/
theorem hardCoreGibbsMeasure_Icc_counterexample_thmGF :
    let B : Set ℝ := Icc 0 1
    let lam_hc : ℝ → PointConfig ℝ → ℝ≥0∞ := fun u ω ↦
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) u *
        insertionBoltzmannFactor (hardCorePairPotential 2) 1 u ω
    SatisfiesGeneralGNZ (volume : Measure ℝ) lam_hc hardCoreGibbsMeasureIcc ∧
      IsLocallyStable lam_hc 1 ∧ IsRepulsive lam_hc ∧
      ¬ ∃ q : ℝ → ℝ≥0∞, ∀ f : ℝ → ℝ, IsGenFunTest f →
        generatingFunctional hardCoreGibbsMeasureIcc f =
          expNegENNReal (∫⁻ u, ENNReal.ofReal (1 - f u) * q u ∂volume) := by
  intro B lam_hc
  refine ⟨satisfiesGeneralGNZ_hardCoreGibbsMeasure_Icc.1,
    satisfiesGeneralGNZ_hardCoreGibbsMeasure_Icc.2.1,
    satisfiesGeneralGNZ_hardCoreGibbsMeasure_Icc.2.2, ?_⟩
  rintro ⟨q, hq⟩
  have hBm : MeasurableSet B := measurableSet_Icc
  have hBb : IsBounded B := Metric.isBounded_Icc 0 1
  have h1 := hq (fun x ↦ 1 - B.indicator (1 : ℝ → ℝ) x) (isGenFunTest_one_sub_indicator hBb hBm)
  have hhalf_test : IsGenFunTest (fun x ↦ 1 - B.indicator (fun _ ↦ (1 / 2 : ℝ)) x) := by
    refine isGenFunTest_iff.mpr ⟨measurable_const.sub (measurable_const.indicator hBm), fun x ↦ ?_,
      hBb.subset fun x hx ↦ ?_⟩
    · by_cases hx : x ∈ B <;> simp [hx]; norm_num
    · by_contra hnx; simp only [Function.mem_support, ne_eq, sub_sub_cancel] at hx
      exact hx (indicator_of_notMem hnx _)
  have hhalf := hq (fun x ↦ 1 - B.indicator (fun _ ↦ (1 / 2 : ℝ)) x) hhalf_test
  rw [← voidProbConfig_eq_generatingFunctional hardCoreGibbsMeasureIcc hBm,
    hardCoreGibbsMeasure_Icc_voidProb] at h1
  have hval_half : generatingFunctional hardCoreGibbsMeasureIcc
      (fun x ↦ 1 - B.indicator (fun _ ↦ (1 / 2 : ℝ)) x) = (3 / 4 : ℝ≥0∞) := by
    rw [hardCoreGibbsMeasure_Icc_generatingFunctional (c := 1 / 2) (by norm_num) (by norm_num),
      show (1 - (1 / 2 : ℝ) / 2) = 3 / 4 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_ofNat]
  rw [hval_half] at hhalf
  set I : ℝ≥0∞ := ∫⁻ u, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) u * q u ∂volume
  have hI1 : expNegENNReal I = (1 / 2 : ℝ≥0∞) := by
    rw [h1]; congr 1; refine lintegral_congr fun u ↦ ?_; by_cases hu : u ∈ B <;> simp [hu]
  have hI2 : expNegENNReal ((1 / 2 : ℝ≥0∞) * I) = (3 / 4 : ℝ≥0∞) := by
    have hmul : (∫⁻ u, ENNReal.ofReal (1 - (1 - B.indicator (fun _ ↦ (1 / 2 : ℝ)) u)) *
        q u ∂volume) = (1 / 2 : ℝ≥0∞) * I := by
      rw [← lintegral_const_mul' (1 / 2 : ℝ≥0∞) _ (by norm_num)]
      refine lintegral_congr fun u ↦ ?_; by_cases hu : u ∈ B <;> simp [hu, one_div]
    exact hmul ▸ hhalf.symm
  have hsq : (3 / 4 : ℝ≥0∞) ^ 2 = (1 / 2 : ℝ≥0∞) := by
    calc (3 / 4 : ℝ≥0∞) ^ 2
        = expNegENNReal ((1 / 2 : ℝ≥0∞) * I) * expNegENNReal ((1 / 2 : ℝ≥0∞) * I) := by
            rw [hI2, sq]
      _ = expNegENNReal ((1 / 2 : ℝ≥0∞) * I + (1 / 2 : ℝ≥0∞) * I) := (expNegENNReal_add _ _).symm
      _ = expNegENNReal I := by rw [← add_mul, ENNReal.add_halves 1, one_mul]
      _ = (1 / 2 : ℝ≥0∞) := hI1
  have hsq_real := congrArg ENNReal.toReal hsq; norm_num at hsq_real

end ThinningAndTheoremGF
end Papers.arxiv_2406_07075
