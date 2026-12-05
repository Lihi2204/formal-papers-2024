module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov,
"Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals",
arXiv:2411.13486 (v1), https://arxiv.org/abs/2411.13486.
Original paper copyright (c) 2024 Valery V. Ryzhikov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2411_13486.SymbolicMultipleMixing

import PaperLib.Probability.Combinatorics.LittlewoodOfford
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Lifting Mixing of Multiplicity $k$ to Integer-Cocycle Skew Products

This module formalizes the multiple-mixing inheritance part of Section 3,
Theorem (\cite{97},\cite{23}) of Valery V. Ryzhikov, *Around Krygin-Atkinson, Shneiberg theorems,
the recurrence with zero integrals* (`arXiv:2411.13486v1`): if $R(x, y) = (S(x), T^{n(x)}(y))$ is
a strongly mixing integer-cocycle skew product with $\int n(x)\,d\mu = 0$, $T$ is strongly mixing,
and $S$ mixes with multiplicity $k$, then $R$ inherits mixing of multiplicity $k$. It also
instantiates the theorem on a concrete two-sided Bernoulli skew product over the fair coin-toss
shift with $\pm 1$ jump cocycle (`bernoulliSkewProduct_isMultipleMixing`).

## Main declarations

- `IsMultipleMixing.intCocycleSkewProduct`, `IsMultipleMixing.intCocycleSkewProduct'`: lifting
  mixing of multiplicity `k` from `S` to `intCocycleSkewProduct S T.toEquiv n` over a zero-mean
  integrable cocycle `n : X → ℤ`.
- `bernoulliSkewProduct_isMultipleMixing`: concrete non-vacuity witness showing that the
  two-sided Bernoulli skew product `(ω₁, ω₂) ↦ (S₀ ω₁, S₀^(±1) ω₂)` is mixing of every
  multiplicity `k : ℕ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13486v1`), Section 3:
- Inheritance of mixing of multiplicity $k$ for the skew product
  $R(x, y) = (S(x), T^{n(x)}(y))$ with $\int n(x)\,d\mu = 0$ (`main.tex` lines 175–179;
  Russian lines 392–396):
  `IsMultipleMixing.intCocycleSkewProduct`,
  `IsMultipleMixing.intCocycleSkewProduct'`,
  `bernoulliSkewProduct_isMultipleMixing`.

-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace Papers.arxiv_2411_13486

open MeasureTheory ProbabilityTheory

section MultipleMixingLifting

private lemma tendsto_measureReal_of_probabilityMeasure {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [TopologicalSpace.PseudoMetrizableSpace Ω]
    {μs : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (htend : Tendsto μs atTop (𝓝 μ)) {E : Set Ω} (hE : IsClopen E) :
    Tendsto (fun r : ℕ ↦ ((μs r : Measure Ω)).real E) atTop (𝓝 ((μ : Measure Ω).real E)) := by
  have hnn := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto htend hE
  have hreal : Tendsto (fun r : ℕ ↦ ((μs r E : NNReal) : ℝ)) atTop (𝓝 ((μ E : NNReal) : ℝ)) :=
    (NNReal.continuous_coe.tendsto (μ E)).comp hnn
  have hcast (P : ProbabilityMeasure Ω) : ((P E : NNReal) : ℝ) = (P : Measure Ω).real E := by
    have he := congrArg ENNReal.toReal (ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure P E)
    simpa only [ENNReal.coe_toReal, measureReal_def] using he
  simpa only [hcast] using hreal

private lemma tendsto_prob_diag_rect_of_isMultipleMixing {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : X ≃ᵐ X) (T : Y ≃ᵐ Y) {n : X → ℤ} (hn_meas : Measurable n)
    (hn_int : Integrable (fun x ↦ (n x : ℝ)) μ) (hn_mean : ∫ x, (n x : ℝ) ∂μ = 0)
    (hR_mix : IsStronglyMixing (intCocycleSkewProduct S T.toEquiv n) (μ.prod ν))
    {k : ℕ} (hS_kmix : IsMultipleMixing k S μ)
    (A : Fin (k + 1) → Set X) (hA : ∀ j, MeasurableSet (A j))
    (B : Fin (k + 1) → Set Y) (hB : ∀ j, MeasurableSet (B j))
    (m : ℕ → Fin (k + 1) → ℕ) (hm0 : ∀ N, m N 0 = 0)
    (hm_diff : ∀ j : Fin k, Tendsto (fun N ↦ m N j.succ - m N j.castSucc) atTop atTop) :
    Tendsto (fun N : ℕ ↦
      (μ.prod ν).real (⋂ j : Fin (k + 1),
        (intCocycleSkewProduct S T.toEquiv n)^[m N j] ⁻¹' (A j ×ˢ B j)))
      atTop (𝓝 (∏ j : Fin (k + 1), (μ.prod ν).real (A j ×ˢ B j))) := by
  have : SecondCountableTopology (Fin (k + 1) → CantorBase k × CantorFiber k) :=
    (jointCubeToBoolPi k).secondCountableTopology
  have : TopologicalSpace.PseudoMetrizableSpace (Fin (k + 1) → CantorBase k × CantorFiber k) :=
    (jointCubeToBoolPi k).isInducing.pseudoMetrizableSpace
  have : OpensMeasurableSpace (Fin (k + 1) → CantorBase k × CantorFiber k) :=
    opensMeasurableSpace_jointCube k
  have : BorelSpace (Fin (k + 1) → CantorBase k × CantorFiber k) :=
    borelSpace_jointCube k
  have : BorelSpace (Fin (k + 1) → CantorBase k) :=
    borelSpace_baseCube k
  have : BorelSpace (CantorBase k × CantorFiber k) := by
    let e0 : (CantorBase k × CantorFiber k) ≃ₜ
        ((ℤ × (Fin (k + 1) ⊕ ℕ)) ⊕ (ℤ × Fin (k + 1)) → Bool) :=
      { toFun := fun q ↦ Sum.elim (fun p ↦ q.1 p.1 p.2) (fun r ↦ q.2 r.1 r.2)
        invFun := fun v ↦ (fun r s ↦ v (Sum.inl (r, s)), fun r l ↦ v (Sum.inr (r, l)))
        left_inv := fun q ↦ Prod.ext rfl rfl
        right_inv := fun v ↦ by funext s; cases s <;> rfl
        continuous_toFun := by
          refine continuous_pi fun s ↦ ?_
          cases s with
          | inl p =>
            have h1 : Continuous (fun q : CantorBase k × CantorFiber k ↦ q.1 p.1) :=
              (continuous_apply p.1).comp continuous_fst
            exact (continuous_apply p.2).comp h1
          | inr r =>
            have h1 : Continuous (fun q : CantorBase k × CantorFiber k ↦ q.2 r.1) :=
              (continuous_apply r.1).comp continuous_snd
            exact (continuous_apply r.2).comp h1
        continuous_invFun := Continuous.prodMk
          (continuous_pi fun r ↦ continuous_pi fun s ↦ continuous_apply (Sum.inl (r, s)))
          (continuous_pi fun r ↦ continuous_pi fun l ↦ continuous_apply (Sum.inr (r, l))) }
    refine borelSpace_of_homeomorph_boolPi e0 ?_ ?_
    · refine Measurable.of_eval fun s ↦ ?_
      cases s with
      | inl p =>
        have h1 : Measurable (fun q : CantorBase k × CantorFiber k ↦ q.1 p.1) :=
          (measurable_pi_apply p.1).comp measurable_fst
        exact (measurable_pi_apply p.2).comp h1
      | inr r =>
        have h1 : Measurable (fun q : CantorBase k × CantorFiber k ↦ q.2 r.1) :=
          (measurable_pi_apply r.1).comp measurable_snd
        exact (measurable_pi_apply r.2).comp h1
    · refine Measurable.prodMk
        (Measurable.of_eval fun r ↦ Measurable.of_eval fun s ↦ measurable_pi_apply (Sum.inl (r, s)))
        (Measurable.of_eval fun r ↦ Measurable.of_eval fun l ↦ measurable_pi_apply (Sum.inr (r, l)))
  let πX : X → CantorBase k := baseFactorMap S A n
  let πY : Y → CantorFiber k := fiberFactorMap T B
  have hπX_meas : Measurable πX := measurable_baseFactorMap S hA hn_meas
  have hπY_meas : Measurable πY := measurable_fiberFactorMap T hB
  let μbar : Measure (CantorBase k) := μ.map πX
  let νbar : Measure (CantorFiber k) := ν.map πY
  have hπX_mp : MeasurePreserving πX μ μbar := ⟨hπX_meas, rfl⟩
  have hπY_mp : MeasurePreserving πY ν νbar := ⟨hπY_meas, rfl⟩
  have hμbar_prob : IsProbabilityMeasure μbar :=
    ⟨by rw [Measure.map_apply hπX_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hνbar_prob : IsProbabilityMeasure νbar :=
    ⟨by rw [Measure.map_apply hπY_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let Sbar : CantorBase k ≃ᵐ CantorBase k := cantorShiftEquiv (BaseAlphabet k)
  let Tbar : CantorFiber k ≃ᵐ CantorFiber k := cantorShiftEquiv (FiberAlphabet k)
  have hSbar_semi : Semiconj πX S Sbar := fun x ↦ by
    have hx := semiconj_baseFactorMap S A n x
    funext r s
    change πX (S x) r s = cantorShiftEquiv (BaseAlphabet k) (πX x) r s
    rw [cantorShiftEquiv_apply]
    exact (congrFun (congrFun hx r) s).trans
      (congrFun (coordShift_apply (· + (1 : ℤ)) (πX x) r) s)
  have hTbar_semi : Semiconj πY T Tbar := fun y ↦ by
    have hy := semiconj_fiberFactorMap T B y
    funext r j
    change πY (T y) r j = cantorShiftEquiv (FiberAlphabet k) (πY y) r j
    rw [cantorShiftEquiv_apply]
    exact (congrFun (congrFun hy r) j).trans
      (congrFun (coordShift_apply (· + (1 : ℤ)) (πY y) r) j)
  let nbar : CantorBase k → ℤ := baseFactorCocycle k
  have hnbar_meas : Measurable nbar := measurable_baseFactorCocycle k
  have hnbar_real_meas : Measurable (fun ω : CantorBase k ↦ (nbar ω : ℝ)) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp hnbar_meas
  have hnbar_comp : (fun ω : CantorBase k ↦ (nbar ω : ℝ)) ∘ πX = fun x : X ↦ (n x : ℝ) :=
    funext fun x ↦ congrArg Int.cast (baseFactorCocycle_comp S A n x)
  have hnbar_int : Integrable (fun ω ↦ (nbar ω : ℝ)) μbar := by
    rw [integrable_map_measure hnbar_real_meas.aestronglyMeasurable hπX_meas.aemeasurable,
      hnbar_comp]
    exact hn_int
  have hnbar_mean : ∫ ω, (nbar ω : ℝ) ∂μbar = 0 := by
    rw [integral_map hπX_meas.aemeasurable hnbar_real_meas.aestronglyMeasurable]
    have heq : (fun x : X ↦ (nbar (πX x) : ℝ)) = fun x : X ↦ (n x : ℝ) :=
      funext fun x ↦ congrArg Int.cast (baseFactorCocycle_comp S A n x)
    rw [heq]
    exact hn_mean
  have hSbar_kmix : IsMultipleMixing k Sbar μbar :=
    MeasurePreserving.isMultipleMixing_of_semiconj hπX_mp hS_kmix Sbar.measurable hSbar_semi
  let R := intCocycleSkewProduct S T.toEquiv n
  let Rbar := intCocycleSkewProduct Sbar Tbar.toEquiv nbar
  have hπXY_mp : MeasurePreserving (Prod.map πX πY) (μ.prod ν) (μbar.prod νbar) :=
    hπX_mp.prod hπY_mp
  have hR_semi : Semiconj (Prod.map πX πY) R Rbar := by
    rintro ⟨x, y⟩
    simp only [Prod.map_apply, R, Rbar, intCocycleSkewProduct_apply]
    have h1 : πX (S x) = Sbar (πX x) := hSbar_semi x
    have h2 : πY ((T.toEquiv ^ n x) y) = (Tbar.toEquiv ^ nbar (πX x)) (πY y) := by
      have hnx : nbar (πX x) = n x := baseFactorCocycle_comp S A n x
      rw [hnx]
      rcases Int.eq_nat_or_neg (n x) with ⟨r, hr | hr⟩
      · rw [hr, zpow_natCast, Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv,
          zpow_natCast, Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv]
        exact hTbar_semi.iterate_right r y
      · rw [hr, zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.inv_def, Equiv.Perm.coe_pow,
          zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.inv_def, Equiv.Perm.coe_pow]
        have hsymm : Semiconj πY T.symm Tbar.symm := fun w ↦ by
          have hw := hTbar_semi (T.symm w)
          rw [MeasurableEquiv.apply_symm_apply] at hw
          exact ((congrArg Tbar.symm hw).trans (Tbar.symm_apply_apply _)).symm
        exact hsymm.iterate_right r y
    exact Prod.ext h1 h2
  have hRbar_mix : IsStronglyMixing Rbar (μbar.prod νbar) :=
    hπXY_mp.isStronglyMixing_of_semiconj hR_mix
      (measurable_intCocycleSkewProduct Sbar.measurable Tbar hnbar_meas) hR_semi
  have hRbar_mp : MeasurePreserving Rbar (μbar.prod νbar) (μbar.prod νbar) :=
    hRbar_mix.measurePreserving
  let diag (N : ℕ) : CantorBase k × CantorFiber k →
      (Fin (k + 1) → CantorBase k × CantorFiber k) := fun q j ↦ Rbar^[m N j] q
  have hdiag_meas (N : ℕ) : Measurable (diag N) :=
    Measurable.of_eval fun j ↦ hRbar_mp.measurable.iterate (m N j)
  let η : ℕ → ProbabilityMeasure (Fin (k + 1) → CantorBase k × CantorFiber k) := fun N ↦
    ⟨(μbar.prod νbar).map (diag N),
      ⟨by rw [Measure.map_apply (hdiag_meas N) MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  let W_target : Set (Fin (k + 1) → CantorBase k × CantorFiber k) :=
    Set.univ.pi fun j ↦ baseCylSet k j ×ˢ fiberCylSet k j
  have hW_clopen : IsClopen W_target := by
    have heqW : W_target = ⋂ j ∈ (Finset.univ : Finset (Fin (k + 1))),
        (fun ω : Fin (k + 1) → CantorBase k × CantorFiber k ↦ ω j) ⁻¹'
          (baseCylSet k j ×ˢ fiberCylSet k j) := by
      ext ω; simp [W_target]
    rw [heqW]
    exact isClopen_biInter_finset Finset.univ fun j _ ↦
      ((isClopen_baseCylSet k j).prod (isClopen_fiberCylSet k j)).preimage
        (continuous_apply j)
  have hterm_eq (N : ℕ) :
      (μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' (A j ×ˢ B j)) =
        ((η N : Measure (Fin (k + 1) → CantorBase k × CantorFiber k))).real W_target := by
    have hpre_W : diag N ⁻¹' W_target =
        ⋂ j : Fin (k + 1), Rbar^[m N j] ⁻¹' (baseCylSet k j ×ˢ fiberCylSet k j) := by
      ext q; simp [diag, W_target]
    have hpre_XY : Prod.map πX πY ⁻¹' (diag N ⁻¹' W_target) =
        ⋂ j : Fin (k + 1), R^[m N j] ⁻¹' (A j ×ˢ B j) := by
      rw [hpre_W]
      ext ⟨x, y⟩
      simp only [mem_preimage, mem_iInter, mem_prod]
      refine forall_congr' fun j ↦ ?_
      have hcomm_j :
          Prod.map πX πY (R^[m N j] (x, y)) = Rbar^[m N j] (Prod.map πX πY (x, y)) :=
        (hR_semi.iterate_right (m N j)) (x, y)
      change (Rbar^[m N j] (Prod.map πX πY (x, y))).1 ∈ baseCylSet k j ∧
        (Rbar^[m N j] (Prod.map πX πY (x, y))).2 ∈ fiberCylSet k j ↔ _
      rw [← hcomm_j, Prod.map_apply, ← preimage_baseCylSet S A n j,
        ← preimage_fiberCylSet T B j]
      rfl
    have hW_meas : MeasurableSet W_target := hW_clopen.1.measurableSet
    have hdiag_pre_meas : MeasurableSet (diag N ⁻¹' W_target) := hdiag_meas N hW_meas
    change (μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' (A j ×ˢ B j)) =
      ((μbar.prod νbar).map (diag N)).real W_target
    rw [← hpre_XY, hπXY_mp.measureReal_preimage hdiag_pre_meas.nullMeasurableSet,
      measureReal_def, measureReal_def, Measure.map_apply (hdiag_meas N) hW_meas]
  have hprod_eq :
      (∏ j : Fin (k + 1), (μ.prod ν).real (A j ×ˢ B j)) =
        (Measure.pi fun _ : Fin (k + 1) ↦ μbar.prod νbar).real W_target := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcyl_meas : MeasurableSet (baseCylSet k j ×ˢ fiberCylSet k j) :=
      (isClopen_baseCylSet k j).1.measurableSet.prod (isClopen_fiberCylSet k j).1.measurableSet
    have hpre_j : Prod.map πX πY ⁻¹' (baseCylSet k j ×ˢ fiberCylSet k j) = A j ×ˢ B j := by
      ext ⟨x, y⟩
      simp only [mem_preimage, Prod.map_apply, mem_prod]
      rw [← preimage_baseCylSet S A n j, ← preimage_fiberCylSet T B j]
      rfl
    rw [← hpre_j, hπXY_mp.measureReal_preimage hcyl_meas.nullMeasurableSet, measureReal_def]
  have hterm_fun :
      (fun N : ℕ ↦ (μ.prod ν).real
        (⋂ j : Fin (k + 1), (intCocycleSkewProduct S T.toEquiv n)^[m N j] ⁻¹' (A j ×ˢ B j))) =
      (fun N : ℕ ↦
        ((η N : Measure (Fin (k + 1) → CantorBase k × CantorFiber k))).real W_target) :=
    funext hterm_eq
  rw [hterm_fun, hprod_eq]
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have huniv_compact :
      IsCompact
        (Set.univ : Set (ProbabilityMeasure (Fin (k + 1) → CantorBase k × CantorFiber k))) :=
    isCompact_univ
  obtain ⟨η_lim, _, ms, hms_mono, hms_tend⟩ :=
    huniv_compact.tendsto_subseq (fun i : ℕ ↦ mem_univ (η (ns i)))
  let φ : ℕ → ℕ := ns ∘ ms
  have hφ_tend : Tendsto φ atTop atTop := hns.comp hms_mono.tendsto_atTop
  have hη_lim_prob :
      IsProbabilityMeasure (η_lim : Measure (Fin (k + 1) → CantorBase k × CantorFiber k)) :=
    η_lim.prop
  have hη_lim_1d (i : Fin (k + 1)) :
      (η_lim : Measure (Fin (k + 1) → CantorBase k × CantorFiber k)).map (Function.eval i) =
        μbar.prod νbar := by
    have hmap_cont :
        Continuous (fun P : ProbabilityMeasure (Fin (k + 1) → CantorBase k × CantorFiber k) ↦
          P.map (Function.eval i)) :=
      ProbabilityMeasure.continuous_map (continuous_apply i)
    have hlim_i : Tendsto (fun r : ℕ ↦ (η (φ r)).map (Function.eval i)) atTop
        (𝓝 (η_lim.map (Function.eval i))) :=
      (hmap_cont.tendsto η_lim).comp hms_tend
    have hconst_i (r : ℕ) : (η (φ r)).map (Function.eval i) =
        ⟨μbar.prod νbar, inferInstance⟩ := by
      ext E hE
      change ((μbar.prod νbar).map (diag (φ r))).map (Function.eval i) E = (μbar.prod νbar) E
      rw [Measure.map_map (measurable_pi_apply i) (hdiag_meas (φ r))]
      change ((μbar.prod νbar).map (Rbar^[m (φ r) i])) E = (μbar.prod νbar) E
      rw [(hRbar_mp.iterate (m (φ r) i)).map_eq]
    have heq_prob : η_lim.map (Function.eval i) = ⟨μbar.prod νbar, inferInstance⟩ :=
      tendsto_nhds_unique hlim_i (tendsto_const_nhds.congr fun r ↦ (hconst_i r).symm)
    exact congrArg ProbabilityMeasure.toMeasure heq_prob
  have hη_lim_base :
      (η_lim : Measure (Fin (k + 1) → CantorBase k × CantorFiber k)).map (fun ω i ↦ (ω i).1) =
        Measure.pi fun _ : Fin (k + 1) ↦ μbar := by
    let π_base : (Fin (k + 1) → CantorBase k × CantorFiber k) → (Fin (k + 1) → CantorBase k) :=
      fun ω i ↦ (ω i).1
    have hπ_base_cont : Continuous π_base :=
      continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)
    have hπ_base_meas : Measurable π_base := hπ_base_cont.measurable
    have hmap_prob : IsProbabilityMeasure ((η_lim : Measure _).map π_base) :=
      ⟨by rw [Measure.map_apply hπ_base_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    let diagX (N : ℕ) : CantorBase k → (Fin (k + 1) → CantorBase k) := fun ω i ↦ Sbar^[m N i] ω
    have hdiagX_meas (N : ℕ) : Measurable (diagX N) :=
      Measurable.of_eval fun i ↦ Sbar.measurable.iterate (m N i)
    let ζ : ℕ → ProbabilityMeasure (Fin (k + 1) → CantorBase k) := fun r ↦
      ⟨μbar.map (diagX (φ r)),
        ⟨by rw [Measure.map_apply (hdiagX_meas (φ r)) MeasurableSet.univ, preimage_univ,
          measure_univ]⟩⟩
    have hζ_eq (r : ℕ) : ζ r = (η (φ r)).map π_base := by
      ext E hE
      change μbar.map (diagX (φ r)) E = ((μbar.prod νbar).map (diag (φ r))).map π_base E
      rw [Measure.map_map hπ_base_meas (hdiag_meas (φ r)),
        Measure.map_apply (hdiagX_meas (φ r)) hE,
        Measure.map_apply (hπ_base_meas.comp (hdiag_meas (φ r))) hE]
      have hpre : (π_base ∘ diag (φ r)) ⁻¹' E = (diagX (φ r) ⁻¹' E) ×ˢ univ := by
        ext ⟨ω, ξ⟩
        simp only [mem_preimage, Function.comp_apply, π_base, diag, diagX, mem_prod, mem_univ,
          and_true]
        have hfst : (fun i ↦ (Rbar^[m (φ r) i] (ω, ξ)).1) = fun i ↦ Sbar^[m (φ r) i] ω := by
          funext i
          dsimp only [Rbar]
          rw [intCocycleSkewProduct_iterate]
        rw [hfst]
      rw [hpre, Measure.prod_prod, measure_univ, mul_one]
    have hmap_cont :
        Continuous (fun P : ProbabilityMeasure (Fin (k + 1) → CantorBase k × CantorFiber k) ↦
          P.map π_base) :=
      ProbabilityMeasure.continuous_map hπ_base_cont
    have hζ_tend : Tendsto ζ atTop (𝓝 (η_lim.map π_base)) :=
      ((hmap_cont.tendsto η_lim).comp hms_tend).congr fun r ↦ (hζ_eq r).symm
    let e := baseCubeToBoolPi k
    have he_meas : Measurable e := e.continuous.measurable
    have he_symm_meas : Measurable e.symm := e.symm.continuous.measurable
    have hprob1 : IsProbabilityMeasure (((η_lim : Measure _).map π_base).map e) :=
      ⟨by rw [Measure.map_apply he_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hprob2 : IsProbabilityMeasure ((Measure.pi fun _ : Fin (k + 1) ↦ μbar).map e) :=
      ⟨by rw [Measure.map_apply he_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have : SecondCountableTopology (Fin (k + 1) → CantorBase k) :=
      e.secondCountableTopology
    have : TopologicalSpace.PseudoMetrizableSpace (Fin (k + 1) → CantorBase k) :=
      e.isInducing.pseudoMetrizableSpace
    have : OpensMeasurableSpace (Fin (k + 1) → CantorBase k) :=
      @BorelSpace.opensMeasurable _ _ _ (borelSpace_baseCube k)
    have he_eq : ((η_lim : Measure _).map π_base).map e =
        (Measure.pi fun _ : Fin (k + 1) ↦ μbar).map e := by
      refine MeasureTheory.ext_of_generate_finite (boolCylinderSet (BaseBoolIndex k))
        (generateFrom_boolCylinderSet_eq_pi (BaseBoolIndex k)).symm
        (isPiSystem_boolCylinderSet (BaseBoolIndex k)) (fun S hS ↦ ?_) (by simp)
      have hcyl_cl : IsClopen S := isClopen_of_mem_boolCylinderSet hS
      rw [mem_boolCylinderSet_iff] at hS
      rcases hS with rfl | ⟨s, c, rfl⟩
      · simp
      · let cyl : Set (BaseBoolIndex k → Bool) :=
          Set.pi (s : Set (BaseBoolIndex k)) fun i ↦ {c i}
        have hpre_cl : IsClopen (e ⁻¹' cyl) :=
          ⟨hcyl_cl.1.preimage e.continuous, hcyl_cl.2.preimage e.continuous⟩
        have hlim1 : Tendsto (fun r : ℕ ↦ ((ζ r : Measure _)).real (e ⁻¹' cyl)) atTop
            (𝓝 (((η_lim : Measure _).map π_base).real (e ⁻¹' cyl))) :=
          tendsto_measureReal_of_probabilityMeasure hζ_tend hpre_cl
        let C_j (j : Fin (k + 1)) : Set (CantorBase k) :=
          {ω | ∀ p : ℤ × (Fin (k + 1) ⊕ ℕ), (j, p) ∈ s → ω p.1 p.2 = c (j, p)}
        have hC_meas (j : Fin (k + 1)) : MeasurableSet (C_j j) := by
          have heqC : C_j j =
              ⋂ (p ∈ s.filter (fun idx : BaseBoolIndex k ↦ idx.1 = j)),
                (fun ω : CantorBase k ↦ ω p.2.1 p.2.2) ⁻¹' {c p} := by
            ext ω
            simp only [C_j, mem_ofPred_eq, mem_iInter, Finset.mem_filter, mem_preimage,
              mem_singleton_iff]
            exact ⟨fun h ⟨j', q⟩ ⟨hmem, hj⟩ ↦ by subst hj; exact h q hmem,
              fun h p hp ↦ h (j, p) ⟨hp, rfl⟩⟩
          rw [heqC]
          exact Finset.measurableSet_biInter _ fun p _ ↦
            ((measurable_pi_apply p.2.2).comp (measurable_pi_apply p.2.1))
              (measurableSet_singleton _)
        have hpre_eq : e ⁻¹' cyl = Set.univ.pi C_j := by
          ext u
          simp only [cyl, C_j, mem_preimage, Set.mem_pi, Finset.mem_coe, mem_singleton_iff,
            mem_univ, forall_true_left, mem_ofPred_eq]
          refine ⟨fun h j p hp ↦ ?_, fun h ⟨j, p⟩ hp ↦ ?_⟩
          · rw [← baseCubeToBoolPi_apply k u (j, (p.1, p.2))]
            exact h (j, p) hp
          · change baseCubeToBoolPi k u (j, (p.1, p.2)) = c (j, p)
            rw [baseCubeToBoolPi_apply]
            exact h j p hp
        have hlim2 : Tendsto (fun r : ℕ ↦ ((ζ r : Measure _)).real (e ⁻¹' cyl)) atTop
            (𝓝 ((Measure.pi fun _ : Fin (k + 1) ↦ μbar).real (e ⁻¹' cyl))) := by
          have hmix := (isMultipleMixing_prob_iff.mp hSbar_kmix).2 C_j hC_meas
            (fun r ↦ m (φ r)) (fun r ↦ hm0 (φ r)) fun j ↦ (hm_diff j).comp hφ_tend
          have hterm_r (r : ℕ) :
              ((ζ r : Measure _)).real (e ⁻¹' cyl) =
                μbar.real (⋂ j : Fin (k + 1), Sbar^[m (φ r) j] ⁻¹' C_j j) := by
            have hinter_r : diagX (φ r) ⁻¹' (e ⁻¹' cyl) =
                ⋂ j : Fin (k + 1), Sbar^[m (φ r) j] ⁻¹' C_j j := by
              rw [hpre_eq]
              ext ω; simp [diagX]
            change (μbar.map (diagX (φ r))).real (e ⁻¹' cyl) = _
            rw [measureReal_def, Measure.map_apply (hdiagX_meas (φ r)) hpre_cl.1.measurableSet,
              hinter_r, measureReal_def]
          have hlim_val :
              (∏ j : Fin (k + 1), μbar.real (C_j j)) =
                (Measure.pi fun _ : Fin (k + 1) ↦ μbar).real (e ⁻¹' cyl) := by
            rw [hpre_eq, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
            rfl
          simp_rw [hterm_r]
          rwa [← hlim_val]
        have hreal_eq := tendsto_nhds_unique hlim1 hlim2
        rw [Measure.map_apply he_meas hcyl_cl.1.measurableSet,
          Measure.map_apply he_meas hcyl_cl.1.measurableSet]
        rw [measureReal_def, measureReal_def] at hreal_eq
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_eq
    calc
      (η_lim : Measure _).map π_base =
          ((η_lim : Measure _).map π_base).map id := Measure.map_id.symm
      _ = ((η_lim : Measure _).map π_base).map (e.symm ∘ e) := by
            have hid : (e.symm : _ → _) ∘ (e : _ → _) = id := funext e.left_inv
            rw [hid]
      _ = (((η_lim : Measure _).map π_base).map e).map e.symm :=
            (Measure.map_map he_symm_meas he_meas).symm
      _ = ((Measure.pi fun _ : Fin (k + 1) ↦ μbar).map e).map e.symm := by rw [he_eq]
      _ = (Measure.pi fun _ : Fin (k + 1) ↦ μbar).map (e.symm ∘ e) :=
            Measure.map_map he_symm_meas he_meas
      _ = Measure.pi fun _ : Fin (k + 1) ↦ μbar := by
            have hid : (e.symm : _ → _) ∘ (e : _ → _) = id := funext e.left_inv
            rw [hid, Measure.map_id]
  have hη_lim_mp :
      MeasurePreserving (fun ω i ↦ Rbar (ω i))
        (η_lim : Measure (Fin (k + 1) → CantorBase k × CantorFiber k))
        (η_lim : Measure (Fin (k + 1) → CantorBase k × CantorFiber k)) := by
    let Rbar_pi : (Fin (k + 1) → CantorBase k × CantorFiber k) →
        (Fin (k + 1) → CantorBase k × CantorFiber k) := fun ω i ↦ Rbar (ω i)
    have hRbar_pi_meas : Measurable Rbar_pi :=
      Measurable.of_eval fun i ↦ hRbar_mp.measurable.comp (measurable_pi_apply i)
    have hmap_prob : IsProbabilityMeasure ((η_lim : Measure _).map Rbar_pi) :=
      ⟨by rw [Measure.map_apply hRbar_pi_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    refine ⟨hRbar_pi_meas, measure_eq_of_forall_isClopen_jointCube fun W hW ↦ ?_⟩
    rw [Measure.map_apply hRbar_pi_meas hW.1.measurableSet]
    have htail : Tendsto (fun M : ℕ ↦ μ.real {x : X | (M : ℤ) < |n x|}) atTop (𝓝 0) := by
      have h_int : Integrable (fun x : X ↦ |(n x : ℝ)|) μ := hn_int.norm
      have h_ae : ∀ᵐ x ∂μ, Tendsto (fun M : ℕ ↦ ({x : X | (M : ℤ) < |n x|}).indicator
          (fun _ : X ↦ (1 : ℝ)) x) atTop (𝓝 0) := by
        filter_upwards with x
        refine tendsto_atTop_of_eventually_const (i₀ := (|n x|).toNat + 1) fun M hM ↦ ?_
        have hnot : x ∉ {x : X | (M : ℤ) < |n x|} := by
          simp only [mem_ofPred_eq, not_lt]
          omega
        exact indicator_of_notMem hnot _
      have htail_meas (M : ℕ) : MeasurableSet {x : X | (M : ℤ) < |n x|} := by
        have hpre : {x : X | (M : ℤ) < |n x|} =
            ((fun z : ℤ ↦ decide ((M : ℤ) < |z|)) ∘ n) ⁻¹' {true} := by
          ext x; simp
        rw [hpre]
        exact ((measurable_of_countable (fun z : ℤ ↦ decide ((M : ℤ) < |z|))).comp hn_meas)
          (measurableSet_singleton true)
      have hdom := tendsto_integral_of_dominated_convergence (fun _ : X ↦ (1 : ℝ))
        (fun M ↦ (measurable_const.indicator (htail_meas M)).aestronglyMeasurable)
        (integrable_const 1)
        (fun M ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
          exact indicator_le_self' (fun _ _ ↦ zero_le_one) x)
        h_ae
      simp only [integral_const, probReal_univ, one_smul] at hdom
      refine hdom.congr fun M ↦ ?_
      rw [integral_indicator (htail_meas M), setIntegral_const, smul_eq_mul, mul_one]
    have hclose (M : ℕ) :
        |(η_lim : Measure _).real (Rbar_pi ⁻¹' W) - (η_lim : Measure _).real W| ≤
          2 * ((k + 1 : ℕ) : ℝ) * μ.real {x : X | (M : ℤ) < |n x|} := by
      let RbarM := intCocycleSkewProduct Sbar Tbar.toEquiv (approxFactorCocycle k M)
      let RbarM_pi : (Fin (k + 1) → CantorBase k × CantorFiber k) →
          (Fin (k + 1) → CantorBase k × CantorFiber k) := fun ω i ↦ RbarM (ω i)
      have hRbarM_cont : Continuous RbarM := by
        have hRbarM_eq : RbarM = fun p : CantorBase k × CantorFiber k ↦
            (cantorShiftEquiv (BaseAlphabet k) p.1,
              (Tbar.toEquiv ^ approxFactorCocycle k M p.1) p.2) :=
          funext fun p ↦ intCocycleSkewProduct_apply Sbar Tbar.toEquiv
            (approxFactorCocycle k M) p.1 p.2
        rw [hRbarM_eq]
        refine Continuous.prodMk
          ((continuous_cantorShiftEquiv (BaseAlphabet k)).comp continuous_fst) ?_
        have h_zpow_cont (z : ℤ) : Continuous (fun q : CantorFiber k ↦ (Tbar.toEquiv ^ z) q) := by
          rcases Int.eq_nat_or_neg z with ⟨d, rfl | rfl⟩
          · have h : (⇑(Tbar.toEquiv ^ (d : ℤ)) : CantorFiber k → CantorFiber k) =
                (cantorShiftEquiv (FiberAlphabet k))^[d] := by
              ext q x1 x2
              rw [zpow_natCast, Equiv.Perm.coe_pow]
              rfl
            rw [h]; exact (continuous_cantorShiftEquiv _).iterate d
          · have h : (⇑(Tbar.toEquiv ^ (-(d : ℤ))) : CantorFiber k → CantorFiber k) =
                (cantorShiftEquiv (FiberAlphabet k)).symm^[d] := by
              ext q
              rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.inv_def, Equiv.Perm.coe_pow]
              rfl
            rw [h]
            have hsymm_cont : Continuous (cantorShiftEquiv (FiberAlphabet k)).symm :=
              continuous_pi fun r ↦ by
                simpa only [cantorShiftEquiv_symm_apply] using continuous_apply (r + (-1 : ℤ))
            exact hsymm_cont.iterate d
        have h_eq_rec : ∀ (L : List ℤ),
            Continuous (fun p : CantorBase k × CantorFiber k ↦
              L.foldr
                (fun z acc ↦
                  if approxFactorCocycle k M p.1 = z then (Tbar.toEquiv ^ z) p.2 else acc)
                p.2) := by
          intro L
          induction L with
          | nil => exact continuous_snd
          | cons z zs ih =>
            have hcl_z :
                IsClopen {p : CantorBase k × CantorFiber k | approxFactorCocycle k M p.1 = z} :=
              (isClopen_discrete ({z} : Set ℤ)).preimage
                ((continuous_approxFactorCocycle k M).comp continuous_fst)
            exact Continuous.if
              (fun p hfr ↦ by rw [hcl_z.frontier_eq] at hfr; exact False.elim hfr)
              ((h_zpow_cont z).comp continuous_snd) ih
        have h_fold : (fun p : CantorBase k × CantorFiber k ↦
            (Tbar.toEquiv ^ approxFactorCocycle k M p.1) p.2) =
            fun p ↦ (Finset.Icc (-(M : ℤ)) (M : ℤ)).toList.foldr
              (fun z acc ↦ if approxFactorCocycle k M p.1 = z then (Tbar.toEquiv ^ z) p.2 else acc)
              p.2 := by
          ext p
          have hmem : approxFactorCocycle k M p.1 ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).toList :=
            Finset.mem_toList.mpr (approxFactorCocycle_mem_Icc k M p.1)
          revert hmem
          induction (Finset.Icc (-(M : ℤ)) (M : ℤ)).toList with
          | nil => intro hmem; simp at hmem
          | cons z zs ih =>
            intro hmem
            simp only [List.foldr_cons]
            by_cases hcz : approxFactorCocycle k M p.1 = z
            · simp only [hcz, ↓reduceIte]
            · simp only [hcz, ↓reduceIte]
              exact ih ((List.mem_cons.mp hmem).resolve_left hcz)
        rw [h_fold]
        exact h_eq_rec _
      have hRbarM_pi_cont : Continuous RbarM_pi :=
        continuous_pi fun i ↦ hRbarM_cont.comp (continuous_apply i)
      have hWM_clopen : IsClopen (RbarM_pi ⁻¹' W) :=
        ⟨hW.1.preimage hRbarM_pi_cont, hW.2.preimage hRbarM_pi_cont⟩
      let badBase : Set (CantorBase k) := {u | approxFactorCocycle k M u ≠ nbar u}
      have hbadBase_meas : MeasurableSet badBase :=
        (measurableSet_eq_fun ((continuous_approxFactorCocycle k M).measurable) hnbar_meas).compl
      have hbadBase_le : μbar.real badBase ≤ μ.real {x : X | (M : ℤ) < |n x|} := by
        rw [measureReal_def, Measure.map_apply hπX_meas hbadBase_meas, ← measureReal_def]
        refine measureReal_mono fun x hx ↦ ?_
        simp only [badBase, mem_preimage, mem_ofPred_eq, ne_eq] at hx
        simp only [mem_ofPred_eq]
        by_contra hle
        push Not at hle
        exact hx ((approxFactorCocycle_eq_of_abs_le S A n hle).trans
          (baseFactorCocycle_comp S A n x).symm)
      let badCube : Set (Fin (k + 1) → CantorBase k × CantorFiber k) :=
        ⋃ i : Fin (k + 1), {ω | (ω i).1 ∈ badBase}
      have hbadCube_meas : MeasurableSet badCube :=
        MeasurableSet.iUnion fun i ↦
          (measurable_fst.comp (measurable_pi_apply i)) hbadBase_meas
      have hbadCube_le (P : Measure (Fin (k + 1) → CantorBase k × CantorFiber k))
          [IsProbabilityMeasure P]
          (hP_1d : ∀ i : Fin (k + 1), P.map (Function.eval i) = μbar.prod νbar) :
          P.real badCube ≤ ((k + 1 : ℕ) : ℝ) * μ.real {x : X | (M : ℤ) < |n x|} := by
        have hsub_le : P.real badCube ≤ ∑ i : Fin (k + 1), P.real {ω | (ω i).1 ∈ badBase} :=
          measureReal_iUnion_fintype_le _
        have hterm_le (i : Fin (k + 1)) :
            P.real {ω | (ω i).1 ∈ badBase} ≤ μ.real {x : X | (M : ℤ) < |n x|} := by
          have hpre_i : {ω : Fin (k + 1) → CantorBase k × CantorFiber k | (ω i).1 ∈ badBase} =
              Function.eval i ⁻¹' (badBase ×ˢ univ) := by ext ω; simp
          rw [hpre_i, measureReal_def,
            ← Measure.map_apply (measurable_pi_apply i) (hbadBase_meas.prod MeasurableSet.univ),
            hP_1d i, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
          exact hbadBase_le
        calc
          P.real badCube ≤ ∑ i : Fin (k + 1), P.real {ω | (ω i).1 ∈ badBase} := hsub_le
          _ ≤ ∑ _ : Fin (k + 1), μ.real {x : X | (M : ℤ) < |n x|} :=
                Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = ((k + 1 : ℕ) : ℝ) * μ.real {x : X | (M : ℤ) < |n x|} := by simp
      have hdiff_set : symmDiff (Rbar_pi ⁻¹' W) (RbarM_pi ⁻¹' W) ⊆ badCube := by
        intro ω hω
        by_contra hnot
        have hagree : Rbar_pi ω = RbarM_pi ω := by
          funext i
          have hi : (ω i).1 ∉ badBase := fun hbad ↦
            hnot (mem_iUnion.mpr ⟨i, hbad⟩)
          simp only [badBase, mem_ofPred_eq, not_not] at hi
          dsimp only [Rbar_pi, RbarM_pi, Rbar, RbarM]
          rw [intCocycleSkewProduct_apply, intCocycleSkewProduct_apply, hi]
        rw [mem_symmDiff, mem_preimage, mem_preimage, hagree] at hω
        tauto
      have happrox_bound (P : Measure (Fin (k + 1) → CantorBase k × CantorFiber k))
          [IsProbabilityMeasure P]
          (hP_1d : ∀ i : Fin (k + 1), P.map (Function.eval i) = μbar.prod νbar) :
          |P.real (Rbar_pi ⁻¹' W) - P.real (RbarM_pi ⁻¹' W)| ≤
            ((k + 1 : ℕ) : ℝ) * μ.real {x : X | (M : ℤ) < |n x|} := by
        have hsd : |P.real (Rbar_pi ⁻¹' W) - P.real (RbarM_pi ⁻¹' W)| ≤
            P.real (symmDiff (Rbar_pi ⁻¹' W) (RbarM_pi ⁻¹' W)) :=
          abs_measureReal_sub_le_measureReal_symmDiff
            (hRbar_pi_meas hW.1.measurableSet).nullMeasurableSet
            hWM_clopen.1.measurableSet.nullMeasurableSet
        exact hsd.trans ((measureReal_mono hdiff_set).trans (hbadCube_le P hP_1d))
      have hηr_1d (r : ℕ) (i : Fin (k + 1)) :
          ((η (φ r) : Measure (Fin (k + 1) → CantorBase k × CantorFiber k))).map
            (Function.eval i) = μbar.prod νbar := by
        ext E hE
        change ((μbar.prod νbar).map (diag (φ r))).map (Function.eval i) E = (μbar.prod νbar) E
        rw [Measure.map_map (measurable_pi_apply i) (hdiag_meas (φ r))]
        change ((μbar.prod νbar).map (Rbar^[m (φ r) i])) E = (μbar.prod νbar) E
        rw [(hRbar_mp.iterate (m (φ r) i)).map_eq]
      have hηr_inv (r : ℕ) :
          ((η (φ r) : Measure _)).real (Rbar_pi ⁻¹' W) = ((η (φ r) : Measure _)).real W := by
        have hmp_r : MeasurePreserving Rbar_pi (η (φ r) : Measure _) (η (φ r) : Measure _) := by
          refine ⟨hRbar_pi_meas, ?_⟩
          change ((μbar.prod νbar).map (diag (φ r))).map Rbar_pi = (μbar.prod νbar).map (diag (φ r))
          rw [Measure.map_map hRbar_pi_meas (hdiag_meas (φ r))]
          have hcomm_r : Rbar_pi ∘ diag (φ r) = diag (φ r) ∘ Rbar := by
            funext q i
            change Rbar (Rbar^[m (φ r) i] q) = Rbar^[m (φ r) i] (Rbar q)
            exact (Function.iterate_succ_apply' Rbar (m (φ r) i) q).symm.trans
              (Function.iterate_succ_apply Rbar (m (φ r) i) q)
          rw [hcomm_r, ← Measure.map_map (hdiag_meas (φ r)) hRbar_mp.measurable, hRbar_mp.map_eq]
        exact hmp_r.measureReal_preimage hW.1.measurableSet.nullMeasurableSet
      have hWM_tend1 :
          Tendsto (fun r : ℕ ↦ ((η (φ r) : Measure _)).real (RbarM_pi ⁻¹' W)) atTop
            (𝓝 ((η_lim : Measure _).real (RbarM_pi ⁻¹' W))) :=
        tendsto_measureReal_of_probabilityMeasure hms_tend hWM_clopen
      have hW_tend2 :
          Tendsto (fun r : ℕ ↦ ((η (φ r) : Measure _)).real W) atTop
            (𝓝 ((η_lim : Measure _).real W)) :=
        tendsto_measureReal_of_probabilityMeasure hms_tend hW
      have hdiff_tend :
          Tendsto (fun r : ℕ ↦
            |((η (φ r) : Measure _)).real (RbarM_pi ⁻¹' W) - ((η (φ r) : Measure _)).real W|)
            atTop
            (𝓝 |(η_lim : Measure _).real (RbarM_pi ⁻¹' W) - (η_lim : Measure _).real W|) :=
        (hWM_tend1.sub hW_tend2).abs
      have hlim_le :
          |(η_lim : Measure _).real (RbarM_pi ⁻¹' W) - (η_lim : Measure _).real W| ≤
            ((k + 1 : ℕ) : ℝ) * μ.real {x : X | (M : ℤ) < |n x|} := by
        refine le_of_tendsto hdiff_tend (Eventually.of_forall fun r ↦ ?_)
        rw [← hηr_inv r, abs_sub_comm]
        exact happrox_bound (η (φ r) : Measure _) (hηr_1d r)
      have htri := abs_sub_le ((η_lim : Measure _).real (Rbar_pi ⁻¹' W))
        ((η_lim : Measure _).real (RbarM_pi ⁻¹' W)) ((η_lim : Measure _).real W)
      linarith [happrox_bound (η_lim : Measure _) hη_lim_1d]
    have hzero : |(η_lim : Measure _).real (Rbar_pi ⁻¹' W) - (η_lim : Measure _).real W| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      have hlim0 :
          Tendsto (fun M : ℕ ↦ 2 * ((k + 1 : ℕ) : ℝ) * μ.real {x : X | (M : ℤ) < |n x|})
            atTop (𝓝 0) := by
        simpa only [mul_zero] using htail.const_mul (2 * ((k + 1 : ℕ) : ℝ))
      exact ge_of_tendsto' hlim0 hclose
    have hreal_eq := sub_eq_zero.mp (abs_eq_zero.mp hzero)
    rw [measureReal_def, measureReal_def] at hreal_eq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_eq
  have hη_lim_eq :
      (η_lim : Measure _) = Measure.pi fun _ : Fin (k + 1) ↦ μbar.prod νbar :=
    eq_pi_of_selfJoining_intCocycleSkewProduct Sbar Tbar hnbar_meas hnbar_int hnbar_mean
      hRbar_mix hη_lim_mp hη_lim_1d hη_lim_base
  refine ⟨ms, ?_⟩
  have hlim_W := tendsto_measureReal_of_probabilityMeasure hms_tend hW_clopen
  rwa [hη_lim_eq] at hlim_W

private lemma tendsto_prob_diag_of_isMultipleMixing {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : X ≃ᵐ X) (T : Y ≃ᵐ Y) {n : X → ℤ} (hn_meas : Measurable n)
    (hn_int : Integrable (fun x ↦ (n x : ℝ)) μ) (hn_mean : ∫ x, (n x : ℝ) ∂μ = 0)
    (hR_mix : IsStronglyMixing (intCocycleSkewProduct S T.toEquiv n) (μ.prod ν))
    {k : ℕ} (hS_kmix : IsMultipleMixing k S μ)
    (m : ℕ → Fin (k + 1) → ℕ) (hm0 : ∀ N, m N 0 = 0)
    (hm_diff : ∀ j : Fin k, Tendsto (fun N ↦ m N j.succ - m N j.castSucc) atTop atTop) :
    ∀ (r : ℕ), r ≤ k + 1 →
      ∀ (E : Fin (k + 1) → Set (X × Y)), (∀ j, MeasurableSet (E j)) →
        (∀ j : Fin (k + 1), r ≤ j.1 → ∃ (A : Set X) (B : Set Y),
          MeasurableSet A ∧ MeasurableSet B ∧ E j = A ×ˢ B) →
        Tendsto (fun N : ℕ ↦
          (μ.prod ν).real (⋂ j : Fin (k + 1),
            (intCocycleSkewProduct S T.toEquiv n)^[m N j] ⁻¹' E j))
          atTop (𝓝 (∏ j : Fin (k + 1), (μ.prod ν).real (E j))) := by
  let R := intCocycleSkewProduct S T.toEquiv n
  have hR_mp : MeasurePreserving R (μ.prod ν) (μ.prod ν) := hR_mix.measurePreserving
  intro r
  induction r with
  | zero =>
    intro _ E _ hrect
    choose A B hA hB hE using fun j : Fin (k + 1) ↦ hrect j (Nat.zero_le j.1)
    have hE_eq : E = fun j ↦ A j ×ˢ B j := funext hE
    rw [hE_eq]
    exact tendsto_prob_diag_rect_of_isMultipleMixing S T hn_meas hn_int hn_mean hR_mix hS_kmix
      A hA B hB m hm0 hm_diff
  | succ r ih =>
    intro hr E hE hrect
    let j₀ : Fin (k + 1) := ⟨r, hr⟩
    obtain ⟨S_set, hS_eq⟩ : ∃ S_set, E j₀ = S_set := ⟨E j₀, rfl⟩
    have hS_meas : MeasurableSet S_set := hS_eq ▸ hE j₀
    induction S_set, hS_meas using MeasurableSpace.induction_on_inter
        generateFrom_prod.symm isPiSystem_prod generalizing E with
    | empty =>
      have hEj₀_empty : E j₀ = ∅ := hS_eq
      have hterm0 (N : ℕ) :
          (μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E j) = 0 := by
        have hempty : (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E j) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro p hp
          have hp0 := mem_iInter.mp hp j₀
          rw [mem_preimage, hEj₀_empty] at hp0
          exact hp0
        rw [hempty, measureReal_empty]
      have hprod0 : (∏ j : Fin (k + 1), (μ.prod ν).real (E j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hEj₀_empty, measureReal_empty])
      have hterm0_fun :
          (fun N : ℕ ↦ (μ.prod ν).real
            (⋂ j : Fin (k + 1), (intCocycleSkewProduct S T.toEquiv n)^[m N j] ⁻¹' E j)) =
          (fun _ : ℕ ↦ (0 : ℝ)) :=
        funext hterm0
      rw [hterm0_fun, hprod0]
      exact tendsto_const_nhds
    | basic s hs =>
      rcases hs with ⟨A₀, hA₀, B₀, hB₀, hEq⟩
      refine ih (Nat.le_of_succ_le hr) E hE fun j hj ↦ ?_
      rcases Nat.eq_or_lt_of_le hj with hjeq | hjgt
      · have hj_eq : j = j₀ := Fin.ext hjeq.symm
        exact ⟨A₀, B₀, hA₀, hB₀, hj_eq ▸ hS_eq.trans hEq.symm⟩
      · exact hrect j hjgt
    | compl C hC ihC =>
      have hEj₀_compl : E j₀ = Cᶜ := hS_eq
      let E_univ : Fin (k + 1) → Set (X × Y) := Function.update E j₀ univ
      let E_C : Fin (k + 1) → Set (X × Y) := Function.update E j₀ C
      have hE_univ_meas : ∀ j, MeasurableSet (E_univ j) := fun j ↦ by
        by_cases hj : j = j₀ <;> simp [E_univ, hj, hE j]
      have hE_C_meas : ∀ j, MeasurableSet (E_C j) := fun j ↦ by
        by_cases hj : j = j₀ <;> simp [E_C, hj, hE j, hC]
      have hlim_univ : Tendsto (fun N : ℕ ↦
          (μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E_univ j))
          atTop (𝓝 (∏ j : Fin (k + 1), (μ.prod ν).real (E_univ j))) := by
        refine ih (Nat.le_of_succ_le hr) E_univ hE_univ_meas fun j hj ↦ ?_
        rcases Nat.eq_or_lt_of_le hj with hjeq | hjgt
        · have hj_eq : j = j₀ := Fin.ext hjeq.symm
          exact ⟨univ, univ, MeasurableSet.univ, MeasurableSet.univ,
            by simp [E_univ, hj_eq]⟩
        · have hjne : j ≠ j₀ := fun h ↦ Nat.ne_of_gt hjgt (congrArg Fin.val h)
          simpa [E_univ, hjne] using hrect j hjgt
      have hlim_C : Tendsto (fun N : ℕ ↦
          (μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E_C j))
          atTop (𝓝 (∏ j : Fin (k + 1), (μ.prod ν).real (E_C j))) :=
        ihC E_C hE_C_meas (fun j hj ↦ by
          have hjne : j ≠ j₀ := fun h ↦ Nat.ne_of_gt hj (congrArg Fin.val h)
          simpa [E_C, hjne] using hrect j hj) (by simp [E_C])
      have hterm_sub (N : ℕ) :
          (μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E j) =
            (μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E_univ j) -
              (μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E_C j) := by
        let S_u := ⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E_univ j
        let S_c := ⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E_C j
        have hsub : S_c ⊆ S_u := by
          intro p hp
          refine mem_iInter.mpr fun j ↦ ?_
          have hpj := mem_iInter.mp hp j
          by_cases hj : j = j₀
          · simp [E_univ, hj]
          · simpa [E_univ, E_C, hj] using hpj
        have hsdiff : S_u \ S_c = ⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E j := by
          ext p
          simp only [S_u, S_c, Set.mem_sdiff, mem_iInter, mem_preimage, E_univ, E_C,
            Function.update_apply]
          constructor
          · rintro ⟨hu, hnc⟩ j
            by_cases hj : j = j₀
            · subst hj
              rw [hEj₀_compl, mem_compl_iff]
              intro hpC
              apply hnc
              intro i
              by_cases hi : i = j₀
              · subst hi; simpa using hpC
              · simpa [hi] using hu i
            · simpa [hj] using hu j
          · intro hp
            refine ⟨fun j ↦ ?_, fun hc ↦ ?_⟩
            · by_cases hj : j = j₀
              · simp [hj]
              · simpa [hj] using hp j
            · have hp0 := hp j₀
              rw [hEj₀_compl, mem_compl_iff] at hp0
              have hc0 := hc j₀
              simp only [↓reduceIte] at hc0
              exact hp0 hc0
        have hSc_meas : MeasurableSet S_c :=
          MeasurableSet.iInter fun j ↦ (hR_mp.measurable.iterate (m N j)) (hE_C_meas j)
        rw [← hsdiff]
        exact measureReal_sdiff hsub hSc_meas (measure_ne_top _ S_u)
      have hprod_sub :
          (∏ j : Fin (k + 1), (μ.prod ν).real (E j)) =
            (∏ j : Fin (k + 1), (μ.prod ν).real (E_univ j)) -
              (∏ j : Fin (k + 1), (μ.prod ν).real (E_C j)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        have herase_u :
            (∏ j ∈ Finset.univ.erase j₀, (μ.prod ν).real (E_univ j)) =
              ∏ j ∈ Finset.univ.erase j₀, (μ.prod ν).real (E j) :=
          Finset.prod_congr rfl fun j hj ↦ by
            simp [E_univ, Finset.ne_of_mem_erase hj]
        have herase_c :
            (∏ j ∈ Finset.univ.erase j₀, (μ.prod ν).real (E_C j)) =
              ∏ j ∈ Finset.univ.erase j₀, (μ.prod ν).real (E j) :=
          Finset.prod_congr rfl fun j hj ↦ by
            simp [E_C, Finset.ne_of_mem_erase hj]
        rw [herase_u, herase_c]
        have hu0 : (μ.prod ν).real (E_univ j₀) = 1 := by simp [E_univ]
        have hc0 : (μ.prod ν).real (E_C j₀) = (μ.prod ν).real C := by simp [E_C]
        have he0 : (μ.prod ν).real (E j₀) = 1 - (μ.prod ν).real C := by
          have hcompl_eq : Cᶜ = univ \ C := by ext x; simp
          rw [hEj₀_compl, hcompl_eq,
            measureReal_sdiff (subset_univ C) hC (measure_ne_top _ univ)]
          simp
        rw [hu0, hc0, he0]; ring
      have hterm_sub_fun :
          (fun N : ℕ ↦ (μ.prod ν).real
            (⋂ j : Fin (k + 1), (intCocycleSkewProduct S T.toEquiv n)^[m N j] ⁻¹' E j)) =
          (fun N : ℕ ↦
            (μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E_univ j) -
              (μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E_C j)) :=
        funext hterm_sub
      rw [hterm_sub_fun, hprod_sub]
      exact hlim_univ.sub hlim_C
    | iUnion f hdisj hf ihf =>
      have hEj₀_union : E j₀ = ⋃ i : ℕ, f i := hS_eq
      let E_i (i : ℕ) : Fin (k + 1) → Set (X × Y) := Function.update E j₀ (f i)
      have hE_i_meas (i : ℕ) : ∀ j, MeasurableSet (E_i i j) := fun j ↦ by
        by_cases hj : j = j₀ <;> simp [E_i, hj, hE j, hf i]
      have hlim_i (i : ℕ) : Tendsto (fun N : ℕ ↦
          (μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E_i i j))
          atTop (𝓝 (∏ j : Fin (k + 1), (μ.prod ν).real (E_i i j))) :=
        ihf i (E_i i) (hE_i_meas i) (fun j hj ↦ by
          have hjne : j ≠ j₀ := fun h ↦ Nat.ne_of_gt hj (congrArg Fin.val h)
          simpa [E_i, hjne] using hrect j hj) (by simp [E_i])
      have hhasSum_real :
          ∀ (g : ℕ → Set (X × Y)), (∀ i, MeasurableSet (g i)) → Pairwise (Disjoint on g) →
            HasSum (fun i : ℕ ↦ (μ.prod ν).real (g i)) ((μ.prod ν).real (⋃ i : ℕ, g i)) := by
        intro g hg hg_disj
        let G : ℕ → Set (X × Y) := fun M ↦ ⋃ i ∈ Finset.range M, g i
        have hG_mono : Monotone G := fun a b hab ↦
          biUnion_subset_biUnion_left (Finset.range_mono hab)
        have hG_union : (⋃ M : ℕ, G M) = ⋃ i : ℕ, g i := by
          ext x
          simp only [G, mem_iUnion, Finset.mem_range, exists_prop]
          exact ⟨fun ⟨_, i, _, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hx⟩⟩
        have hG_tend :
            Tendsto (fun M : ℕ ↦ (μ.prod ν).real (G M)) atTop
              (𝓝 ((μ.prod ν).real (⋃ i : ℕ, g i))) := by
          rw [← hG_union]
          exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
            (tendsto_measure_iUnion_atTop hG_mono)
        have hG_sum (M : ℕ) : (μ.prod ν).real (G M) = ∑ i ∈ Finset.range M, (μ.prod ν).real (g i) :=
          measureReal_biUnion_finset
            (fun i _ j _ hij ↦ hg_disj hij) (fun i _ ↦ hg i)
        simp_rw [hG_sum] at hG_tend
        exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ measureReal_nonneg) _).mpr hG_tend
      let restProd : ℝ := ∏ j ∈ Finset.univ.erase j₀, (μ.prod ν).real (E j)
      have hsum_f :
          HasSum (fun i : ℕ ↦ (μ.prod ν).real (f i)) ((μ.prod ν).real (⋃ i : ℕ, f i)) :=
        hhasSum_real f hf hdisj
      have hsum_prod : HasSum (fun i : ℕ ↦ ∏ j : Fin (k + 1), (μ.prod ν).real (E_i i j))
          (∏ j : Fin (k + 1), (μ.prod ν).real (E j)) := by
        have hterm_i (i : ℕ) :
            (∏ j : Fin (k + 1), (μ.prod ν).real (E_i i j)) =
              (μ.prod ν).real (f i) * restProd := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
          have herase :
              (∏ j ∈ Finset.univ.erase j₀, (μ.prod ν).real (E_i i j)) = restProd :=
            Finset.prod_congr rfl fun j hj ↦ by
              simp [E_i, Finset.ne_of_mem_erase hj]
          rw [herase]; simp [E_i]
        have htot :
            (∏ j : Fin (k + 1), (μ.prod ν).real (E j)) =
              (μ.prod ν).real (⋃ i : ℕ, f i) * restProd := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), hEj₀_union]
        simp_rw [hterm_i, htot]
        exact hsum_f.mul_right restProd
      have hterm_tsum (N : ℕ) :
          HasSum (fun i : ℕ ↦ (μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E_i i j))
            ((μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E j)) := by
        have hunion_eq :
            (⋃ i : ℕ, ⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E_i i j) =
              ⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E j := by
          ext p
          simp only [mem_iUnion, mem_iInter, mem_preimage, E_i, Function.update_apply]
          constructor
          · rintro ⟨i, hi⟩ j
            by_cases hj : j = j₀
            · subst hj
              rw [hEj₀_union, mem_iUnion]
              exact ⟨i, by simpa using hi j₀⟩
            · simpa [hj] using hi j
          · intro hp
            have hp0 := hp j₀
            rw [hEj₀_union, mem_iUnion] at hp0
            rcases hp0 with ⟨i, hpi⟩
            refine ⟨i, fun j ↦ ?_⟩
            by_cases hj : j = j₀
            · subst hj; simpa using hpi
            · simpa [hj] using hp j
        rw [← hunion_eq]
        refine hhasSum_real
          (fun i ↦ ⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E_i i j)
          (fun i ↦ MeasurableSet.iInter fun j ↦
            (hR_mp.measurable.iterate (m N j)) (hE_i_meas i j))
          fun a b hab ↦ disjoint_left.mpr fun p hpa hpb ↦ ?_
        have ha0 := mem_iInter.mp hpa j₀
        have hb0 := mem_iInter.mp hpb j₀
        simp only [E_i, Function.update_self, mem_preimage] at ha0 hb0
        exact disjoint_left.mp (hdisj hab) ha0 hb0
      let a (N i : ℕ) : ℝ := (μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E_i i j)
      let L (i : ℕ) : ℝ := ∏ j : Fin (k + 1), (μ.prod ν).real (E_i i j)
      let g (i : ℕ) : ℝ := (μ.prod ν).real (f i)
      have ha_nonneg (N i : ℕ) : 0 ≤ a N i := measureReal_nonneg
      have ha_le (N i : ℕ) : a N i ≤ g i := by
        have hpre_eq : (μ.prod ν).real (R^[m N j₀] ⁻¹' f i) = g i :=
          (hR_mp.iterate (m N j₀)).measureReal_preimage (hf i).nullMeasurableSet
        rw [← hpre_eq]
        refine measureReal_mono fun p hp ↦ ?_
        have hp0 := mem_iInter.mp hp j₀
        simpa [E_i] using hp0
      have hL_nonneg (i : ℕ) : 0 ≤ L i :=
        ge_of_tendsto' (hlim_i i) fun N ↦ ha_nonneg N i
      have hL_le (i : ℕ) : L i ≤ g i :=
        le_of_tendsto' (hlim_i i) fun N ↦ ha_le N i
      have h_dom_conv :
          Tendsto (fun N : ℕ ↦ ∑' i : ℕ, a N i) atTop (𝓝 (∑' i : ℕ, L i)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hg_summable : Summable g := hsum_f.summable
        have hg_tend := hg_summable.hasSum.tendsto_sum_nat
        rw [Metric.tendsto_atTop] at hg_tend
        obtain ⟨M, hM⟩ := hg_tend (ε / 3) (by linarith)
        have htail_g : (∑' i : ℕ, g i) - (∑ i ∈ Finset.range M, g i) < ε / 3 := by
          have hle : (∑ i ∈ Finset.range M, g i) ≤ ∑' i : ℕ, g i :=
            hg_summable.sum_le_tsum (Finset.range M) (fun _ _ ↦ measureReal_nonneg)
          have hd := hM M le_rfl
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hd
          exact hd
        have htail_g_shift : (∑' i : ℕ, g (i + M)) < ε / 3 := by
          have hsplit := hg_summable.sum_add_tsum_nat_add M
          linarith
        have hfin_tend :
            Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range M, a N i) atTop
              (𝓝 (∑ i ∈ Finset.range M, L i)) := by
          clear hM htail_g htail_g_shift
          induction M with
          | zero => simp
          | succ M ihM =>
            simp_rw [Finset.sum_range_succ]
            exact ihM.add (hlim_i M)
        rw [Metric.tendsto_atTop] at hfin_tend
        obtain ⟨N₀, hN₀⟩ := hfin_tend (ε / 3) (by linarith)
        refine ⟨N₀, fun N hN ↦ ?_⟩
        have ha_summable : Summable (a N) := (hterm_tsum N).summable
        have hL_summable : Summable L := hsum_prod.summable
        have htail_a : (∑' i : ℕ, a N i) - (∑ i ∈ Finset.range M, a N i) < ε / 3 := by
          rw [← ha_summable.sum_add_tsum_nat_add M, add_sub_cancel_left]
          exact lt_of_le_of_lt ((ha_summable.comp_injective (add_left_injective M)).tsum_le_tsum
            (fun i ↦ ha_le N (i + M)) (hg_summable.comp_injective (add_left_injective M)))
            htail_g_shift
        have htail_L : (∑' i : ℕ, L i) - (∑ i ∈ Finset.range M, L i) < ε / 3 := by
          rw [← hL_summable.sum_add_tsum_nat_add M, add_sub_cancel_left]
          exact lt_of_le_of_lt ((hL_summable.comp_injective (add_left_injective M)).tsum_le_tsum
            (fun i ↦ hL_le (i + M)) (hg_summable.comp_injective (add_left_injective M)))
            htail_g_shift
        have ha_ge : (∑ i ∈ Finset.range M, a N i) ≤ ∑' i : ℕ, a N i :=
          ha_summable.sum_le_tsum (Finset.range M) (fun i _ ↦ ha_nonneg N i)
        have hL_ge : (∑ i ∈ Finset.range M, L i) ≤ ∑' i : ℕ, L i :=
          hL_summable.sum_le_tsum (Finset.range M) (fun i _ ↦ hL_nonneg i)
        have hd_fin := hN₀ N hN
        rw [Real.dist_eq] at hd_fin ⊢
        have habs_a : |(∑' i : ℕ, a N i) - (∑ i ∈ Finset.range M, a N i)| < ε / 3 := by
          rwa [abs_of_nonneg (sub_nonneg.mpr ha_ge)]
        have habs_L : |(∑' i : ℕ, L i) - (∑ i ∈ Finset.range M, L i)| < ε / 3 := by
          rwa [abs_of_nonneg (sub_nonneg.mpr hL_ge)]
        calc
          |(∑' i : ℕ, a N i) - (∑' i : ℕ, L i)| =
              |((∑' i : ℕ, a N i) - (∑ i ∈ Finset.range M, a N i)) +
                ((∑ i ∈ Finset.range M, a N i) - (∑ i ∈ Finset.range M, L i)) -
                ((∑' i : ℕ, L i) - (∑ i ∈ Finset.range M, L i))| := by ring_nf
          _ ≤ |((∑' i : ℕ, a N i) - (∑ i ∈ Finset.range M, a N i)) +
                ((∑ i ∈ Finset.range M, a N i) - (∑ i ∈ Finset.range M, L i))| +
                |(∑' i : ℕ, L i) - (∑ i ∈ Finset.range M, L i)| := abs_sub _ _
          _ ≤ |(∑' i : ℕ, a N i) - (∑ i ∈ Finset.range M, a N i)| +
                |(∑ i ∈ Finset.range M, a N i) - (∑ i ∈ Finset.range M, L i)| +
                |(∑' i : ℕ, L i) - (∑ i ∈ Finset.range M, L i)| := by
              gcongr; exact abs_add_le _ _
          _ < ε / 3 + ε / 3 + ε / 3 := by linarith
          _ = ε := by ring
      have h_rw :
          (fun N : ℕ ↦ (μ.prod ν).real (⋂ j : Fin (k + 1), R^[m N j] ⁻¹' E j)) =
            (fun N : ℕ ↦ ∑' i : ℕ, a N i) :=
        funext fun N ↦ (hterm_tsum N).tsum_eq.symm
      rw [h_rw, ← hsum_prod.tsum_eq]
      exact h_dom_conv

end MultipleMixingLifting

/-- Sharp formulation of `IsMultipleMixing.intCocycleSkewProduct` omitting the redundant
`IsStronglyMixing T ν` hypothesis (since strong mixing of `R` together with zero mean of `n`
already suffices). -/
theorem IsMultipleMixing.intCocycleSkewProduct' {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : X ≃ᵐ X) (T : Y ≃ᵐ Y) {n : X → ℤ} (hn_meas : Measurable n)
    (hn_int : Integrable (fun x ↦ (n x : ℝ)) μ) (hn_mean : ∫ x, (n x : ℝ) ∂μ = 0)
    (hR_mix : IsStronglyMixing
      (Papers.arxiv_2411_13486.intCocycleSkewProduct S T.toEquiv n) (μ.prod ν))
    {k : ℕ} (hS_kmix : IsMultipleMixing k S μ) :
    IsMultipleMixing k
      (Papers.arxiv_2411_13486.intCocycleSkewProduct S T.toEquiv n) (μ.prod ν) := by
  rw [isMultipleMixing_prob_iff]
  refine ⟨hR_mix.measurePreserving, fun E hE m hm0 hm_diff ↦ ?_⟩
  exact tendsto_prob_diag_of_isMultipleMixing S T hn_meas hn_int hn_mean hR_mix hS_kmix
    m hm0 hm_diff (k + 1) le_rfl E hE fun j hj ↦ (Nat.not_lt.mpr hj j.2).elim

/-- **Lifting Multiple Mixing to Integer-Cocycle Skew Products.** Let `S : X ≃ᵐ X` and
`T : Y ≃ᵐ Y` be measurable automorphisms of probability spaces `(X, μ)` and `(Y, ν)`, and let
`n : X → ℤ` be a measurable, integrable cocycle with zero mean `∫ x, (n x : ℝ) ∂μ = 0`. If the skew
product `R = intCocycleSkewProduct S T.toEquiv n` and `T` are strongly mixing and `S` is mixing of
multiplicity `k`, then `R` inherits mixing of multiplicity `k` on `μ.prod ν`. -/
theorem IsMultipleMixing.intCocycleSkewProduct {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : X ≃ᵐ X) (T : Y ≃ᵐ Y) {n : X → ℤ} (hn_meas : Measurable n)
    (hn_int : Integrable (fun x ↦ (n x : ℝ)) μ) (hn_mean : ∫ x, (n x : ℝ) ∂μ = 0)
    (hR_mix : IsStronglyMixing
      (Papers.arxiv_2411_13486.intCocycleSkewProduct S T.toEquiv n) (μ.prod ν))
    (_hT_mix : IsStronglyMixing T ν) {k : ℕ} (hS_kmix : IsMultipleMixing k S μ) :
    IsMultipleMixing k
      (Papers.arxiv_2411_13486.intCocycleSkewProduct S T.toEquiv n) (μ.prod ν) :=
  IsMultipleMixing.intCocycleSkewProduct' S T hn_meas hn_int hn_mean hR_mix hS_kmix

/-! ### Concrete Non-Vacuity Witness: Bernoulli Skew Product with `±1` Cocycle -/

section BernoulliSkewWitness

private lemma uniformBoolMeasure_eq_uniformOfFinset :
    uniformBoolMeasure = Measure.uniformOfFinset (Finset.univ : Finset Bool) := by
  ext s _
  simp only [uniformBoolMeasure_def, Measure.uniformOfFinset, Fintype.sum_bool,
    Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat, smul_add, add_apply,
    smul_apply, smul_eq_mul, Measure.dirac_apply]
  ring

private lemma cantorShiftEquiv_zpow_apply (α : Type*) [MeasurableSpace α]
    (z : ℤ) (ω : ℤ → α) (r : ℤ) :
    ((cantorShiftEquiv α).toEquiv ^ z) ω r = ω (r + z) := by
  induction z using Int.induction_on generalizing r with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) (1 : ℤ), zpow_add, zpow_one, Equiv.Perm.mul_apply]
    simp only [MeasurableEquiv.coe_toEquiv, cantorShiftEquiv_apply] at ih ⊢
    rw [ih (r + 1)]
    ring_nf
  | pred n ih =>
    have hz : (- (n : ℤ) - 1) = - (n : ℤ) + (-1 : ℤ) := by ring
    rw [hz, add_comm (- (n : ℤ)) (-1 : ℤ), zpow_add, Equiv.Perm.mul_apply]
    have hinv : ((cantorShiftEquiv α).toEquiv ^ (-1 : ℤ)) = (cantorShiftEquiv α).toEquiv.symm :=
      zpow_neg_one _
    rw [hinv]
    change (cantorShiftEquiv α).symm (((cantorShiftEquiv α).toEquiv ^ (- (n : ℤ))) ω) r = _
    rw [cantorShiftEquiv_symm_apply, ih (r + -1)]
    ring_nf

private lemma skewCocycle_cantorShift_eq_fin_sum (N : ℕ) (ω : ℤ → Bool) :
    ((skewCocycle (⇑(cantorShiftEquiv Bool))
        (fun ω' : ℤ → Bool ↦ if ω' 0 then (1 : ℤ) else -1) N ω : ℤ) : ℝ) =
      (∑ j : Fin N, if ω (j : ℤ) then (2 : ℝ) else 0) - (N : ℝ) := by
  rw [skewCocycle_eq_sum]
  have hterm (j : ℕ) :
      ((if (⇑(cantorShiftEquiv Bool))^[j] ω 0 = true then (1 : ℤ) else -1 : ℤ) : ℝ) =
        (if ω (j : ℤ) = true then (2 : ℝ) else 0) - 1 := by
    have hiter : (⇑(cantorShiftEquiv Bool))^[j] ω 0 = ω (j : ℤ) := by
      have hcoe :
          (⇑(cantorShiftEquiv Bool) : (ℤ → Bool) → (ℤ → Bool)) = coordShift (· + (1 : ℤ)) :=
        funext fun ω' ↦ funext fun r ↦
          (cantorShiftEquiv_apply Bool ω' r).trans (coordShift_apply (· + (1 : ℤ)) ω' r).symm
      rw [hcoe, coordShift_iterate, coordShift_apply]
      congr 1
      induction j with
      | zero => simp
      | succ j ihj => rw [iterate_succ_apply', ihj]; omega
    rw [hiter]
    cases ω (j : ℤ) <;> norm_num
  have hsum :
      ((∑ k ∈ Finset.range N,
        if (⇑(cantorShiftEquiv Bool))^[k] ω 0 = true then (1 : ℤ) else -1 : ℤ) : ℝ) =
      ∑ k ∈ Finset.range N, ((if ω (k : ℤ) = true then (2 : ℝ) else 0) - 1) := by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ if ω (j : ℤ) = true then (2 : ℝ) else 0)]

private lemma map_evalFin_infinitePi_uniformBool (N : ℕ) :
    (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure).map
        (fun (ω : ℤ → Bool) (j : Fin N) ↦ ω (j : ℤ)) =
      uniformBoolCubeMeasure (Fin N) := by
  let Φ : (ℤ → Bool) → (Fin N → Bool) := fun ω j ↦ ω (j : ℤ)
  have hΦ : Measurable Φ := Measurable.of_eval fun j ↦ measurable_pi_apply (j : ℤ)
  rw [uniformBoolCubeMeasure_def, ← uniformBoolMeasure_eq_uniformOfFinset]
  refine (Measure.pi_eq (μ := fun _ : Fin N ↦ uniformBoolMeasure) fun s _ ↦ ?_).symm
  rw [Measure.map_apply hΦ (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete)]
  let S : Finset ℤ := Finset.univ.image (fun j : Fin N ↦ (j : ℤ))
  let t : ℤ → Set Bool := fun z ↦ if h : 0 ≤ z ∧ z.toNat < N then s ⟨z.toNat, h.2⟩ else univ
  have hpre : Φ ⁻¹' Set.pi univ s = Set.pi (S : Set ℤ) t := by
    ext ω
    simp only [Φ, mem_preimage, Set.mem_pi, mem_univ, forall_const, Finset.mem_coe, S,
      Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    refine forall_congr' fun j ↦ ?_
    have hj : 0 ≤ (j : ℤ) ∧ (j : ℤ).toNat < N := ⟨by omega, by simp⟩
    simp [t, hj]
  rw [hpre, Measure.infinitePi_pi (μ := fun _ : ℤ ↦ uniformBoolMeasure)
    (fun _ _ ↦ MeasurableSet.of_discrete)]
  dsimp only [S]
  rw [Finset.prod_image (fun i _ j _ hij ↦ Fin.ext (Int.natCast_inj.mp hij))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : 0 ≤ (j : ℤ) ∧ (j : ℤ).toNat < N := ⟨by omega, by simp⟩
  simp [t, hj]

/-- **Concrete Non-Vacuity Witness for Multiple-Mixing Lifting.** On `(ℤ → Bool) × (ℤ → Bool)`
equipped with the product `β.prod β` of two-sided fair coin-toss Bernoulli measures, let `S₀` be
the two-sided shift `cantorShiftEquiv Bool` and let `n₀ ω = if ω 0 then 1 else -1`. By the
Littlewood–Offord anti-concentration bound, the skew product `(ω₁, ω₂) ↦ (S₀ ω₁, S₀^(n₀ ω₁) ω₂)`
is strongly mixing, so `IsMultipleMixing.intCocycleSkewProduct` implies it is mixing of every
multiplicity `k : ℕ`. -/
theorem bernoulliSkewProduct_isMultipleMixing (k : ℕ) :
    let β : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
    let S₀ : (ℤ → Bool) ≃ᵐ (ℤ → Bool) := cantorShiftEquiv Bool
    let n₀ : (ℤ → Bool) → ℤ := fun ω ↦ if ω 0 then 1 else -1
    IsMultipleMixing k
      (Papers.arxiv_2411_13486.intCocycleSkewProduct (⇑S₀) S₀.toEquiv n₀) (β.prod β) := by
  intro β S₀ n₀
  have hn_meas : Measurable n₀ := by
    have hev : Measurable (fun ω : ℤ → Bool ↦ ω 0) := measurable_pi_apply (0 : ℤ)
    exact Measurable.ite (hev (measurableSet_singleton (true : Bool)))
      measurable_const measurable_const
  have hn_int : Integrable (fun ω ↦ (n₀ ω : ℝ)) β := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact (measurable_from_top.comp hn_meas).aestronglyMeasurable
    · dsimp [n₀]; split_ifs <;> norm_num
  have hn_mean : ∫ ω, (n₀ ω : ℝ) ∂β = 0 := by
    let f : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hcomp : (fun ω ↦ (n₀ ω : ℝ)) = fun ω ↦ f (ω 0) := by
      ext ω; dsimp [n₀, f]; cases ω 0 <;> norm_num
    rw [hcomp]
    have hmap : Measure.map (fun ω : ℤ → Bool ↦ ω 0) β = uniformBoolMeasure :=
      Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ uniformBoolMeasure) 0
    have hint_eq := integral_map (measurable_pi_apply (0 : ℤ)).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable (μ := β)
    rw [hmap] at hint_eq
    rw [← hint_eq, integral_fintype Integrable.of_finite]
    simp [f, measureReal_uniformBoolMeasure_singleton]
  have hS₀_eq : (⇑S₀ : (ℤ → Bool) → (ℤ → Bool)) = coordShift (· + (1 : ℤ)) :=
    funext fun ω ↦ funext fun r ↦
      (cantorShiftEquiv_apply Bool ω r).trans (coordShift_apply (· + (1 : ℤ)) ω r).symm
  have hS₀_mix : IsStronglyMixing (⇑S₀) β := by
    rw [hS₀_eq]
    refine isStronglyMixing_coordShift_add_infinitePi (G := ℤ) uniformBoolMeasure fun m hm ↦ ?_
    simpa [nsmul_eq_mul] using hm
  have hS₀_kmix : IsMultipleMixing k (⇑S₀) β :=
    hS₀_eq ▸ isMultipleMixing_coordShift_infinitePi uniformBoolMeasure k
  let R₀ := Papers.arxiv_2411_13486.intCocycleSkewProduct (⇑S₀) S₀.toEquiv n₀
  have hswap_semi : Semiconj (⇑(MeasurableEquiv.prodComm : (ℤ → Bool) × (ℤ → Bool) ≃ᵐ _))
      (skewShift (⇑S₀) n₀) R₀ := by
    rintro ⟨ω₂, ω₁⟩
    dsimp only [R₀]
    rw [skewShift_apply]
    change (S₀ ω₁, fun x ↦ ω₂ (x + n₀ ω₁)) =
      intCocycleSkewProduct (⇑S₀) S₀.toEquiv n₀ (ω₁, ω₂)
    rw [intCocycleSkewProduct_apply]
    refine Prod.ext rfl (funext fun r ↦ ?_)
    exact (cantorShiftEquiv_zpow_apply Bool (n₀ ω₁) ω₂ r).symm
  have hswap_mp :
      MeasurePreserving (⇑(MeasurableEquiv.prodComm : (ℤ → Bool) × (ℤ → Bool) ≃ᵐ _))
        (β.prod β) (β.prod β) :=
    Measure.measurePreserving_swap
  have hR₀_mix : IsStronglyMixing R₀ (β.prod β) := by
    refine hswap_mp.isStronglyMixing_of_semiconj ?_
      (measurable_intCocycleSkewProduct S₀.measurable S₀ hn_meas) hswap_semi
    refine isStronglyMixing_skewShift_infinitePi uniformBoolMeasure hS₀_mix hn_meas
      fun F₁ F₂ ↦ ?_
    have hlo_bound (N : ℕ) (hN : 1 ≤ N) :
        β.real {ω | ¬ Disjoint (F₁.image (· + skewCocycle (⇑S₀) n₀ N ω)) F₂} ≤
          ((F₁ ×ˢ F₂).card : ℝ) / Real.sqrt N := by
      let Bad : Set (ℤ → Bool) :=
        {ω | ¬ Disjoint (F₁.image (· + skewCocycle (⇑S₀) n₀ N ω)) F₂}
      have hsub :
          Bad ⊆ ⋃ p ∈ F₁ ×ˢ F₂, {ω : ℤ → Bool | skewCocycle (⇑S₀) n₀ N ω = p.2 - p.1} := by
        intro ω hω
        rw [mem_ofPred_eq, Finset.not_disjoint_iff] at hω
        rcases hω with ⟨y, hy1, hy2⟩
        rw [Finset.mem_image] at hy1
        rcases hy1 with ⟨x, hx1, hxy⟩
        rw [mem_iUnion₂]
        refine ⟨(x, y), Finset.mem_product.mpr ⟨hx1, hy2⟩, ?_⟩
        dsimp only [mem_ofPred_eq]
        exact eq_sub_of_add_eq' hxy
      have hmono : β.real Bad ≤
          β.real (⋃ p ∈ F₁ ×ˢ F₂, {ω : ℤ → Bool | skewCocycle (⇑S₀) n₀ N ω = p.2 - p.1}) :=
        measureReal_mono hsub (measure_ne_top β _)
      have hunion :
          β.real (⋃ p ∈ F₁ ×ˢ F₂, {ω : ℤ → Bool | skewCocycle (⇑S₀) n₀ N ω = p.2 - p.1}) ≤
            ∑ p ∈ F₁ ×ˢ F₂, β.real {ω : ℤ → Bool | skewCocycle (⇑S₀) n₀ N ω = p.2 - p.1} :=
        MeasureTheory.measureReal_biUnion_finset_le (F₁ ×ˢ F₂) _
      have heach (p : ℤ × ℤ) :
          β.real {ω : ℤ → Bool | skewCocycle (⇑S₀) n₀ N ω = p.2 - p.1} ≤ 1 / Real.sqrt N := by
        let Φ : (ℤ → Bool) → (Fin N → Bool) := fun ω j ↦ ω (j : ℤ)
        have hΦ : Measurable Φ := Measurable.of_eval fun j ↦ measurable_pi_apply (j : ℤ)
        let E : Set (Fin N → Bool) :=
          {x : Fin N → Bool |
            (∑ j : Fin N, if x j then (2 : ℝ) else 0) = ((p.2 - p.1 : ℤ) : ℝ) + N}
        have hpre_eq : {ω : ℤ → Bool | skewCocycle (⇑S₀) n₀ N ω = p.2 - p.1} = Φ ⁻¹' E := by
          ext ω
          simp only [mem_ofPred_eq, mem_preimage, E, Φ]
          constructor
          · intro h
            have hcast :
                ((skewCocycle (⇑S₀) n₀ N ω : ℤ) : ℝ) = ((p.2 - p.1 : ℤ) : ℝ) := by
              exact_mod_cast h
            rw [skewCocycle_cantorShift_eq_fin_sum] at hcast
            linarith
          · intro h
            have hcast :
                ((skewCocycle (⇑S₀) n₀ N ω : ℤ) : ℝ) = ((p.2 - p.1 : ℤ) : ℝ) := by
              rw [skewCocycle_cantorShift_eq_fin_sum]; linarith
            exact Int.cast_injective hcast
        rw [hpre_eq, measureReal_def, ← Measure.map_apply hΦ MeasurableSet.of_discrete,
          map_evalFin_infinitePi_uniformBool N, ← measureReal_def]
        let v : Fin N → ℝ := fun _ ↦ 2
        have hv : v ≠ 0 := by
          intro h
          have h0 := congrFun h ⟨0, hN⟩
          norm_num [v] at h0
        have hsupp : Function.support v = univ := by
          ext j; simp [v]
        have hcard : (Function.support v).ncard = N := by
          rw [hsupp, Set.ncard_univ, Nat.card_fin]
        simpa only [v, hcard] using littlewood_offord_real_le hv (((p.2 - p.1 : ℤ) : ℝ) + N)
      have hsum : (∑ p ∈ F₁ ×ˢ F₂, β.real {ω : ℤ → Bool | skewCocycle (⇑S₀) n₀ N ω = p.2 - p.1}) ≤
          ((F₁ ×ˢ F₂).card : ℝ) / Real.sqrt N := by
        calc
          (∑ p ∈ F₁ ×ˢ F₂, β.real {ω : ℤ → Bool | skewCocycle (⇑S₀) n₀ N ω = p.2 - p.1})
              ≤ ∑ _ ∈ F₁ ×ˢ F₂, (1 / Real.sqrt N) := Finset.sum_le_sum fun p _ ↦ heach p
          _ = ((F₁ ×ˢ F₂).card : ℝ) / Real.sqrt N := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact hmono.trans (hunion.trans hsum)
    have hzero : Tendsto (fun N : ℕ ↦ ((F₁ ×ˢ F₂).card : ℝ) / Real.sqrt N) atTop (𝓝 0) := by
      have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hsqrt_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact hlo_bound N hN
  exact IsMultipleMixing.intCocycleSkewProduct S₀ S₀ hn_meas hn_int hn_mean
    hR₀_mix hS₀_mix hS₀_kmix

end BernoulliSkewWitness

end Papers.arxiv_2411_13486
