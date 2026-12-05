module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Eslava, Sergio I. López, Marco L.
   Ortiz, "A degree-biased cutting process for random recursive trees", arXiv:2408.05168,
   https://arxiv.org/abs/2408.05168. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.BarrierWalk.CauchyLimit
public import PaperLib.Probability.RandomWalk.BarrierWalk.SlowlyVaryingMean
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2408_05168.Defs
public import Papers.arxiv_2408_05168.UniformCutsAndBarrierWalk

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Distributional Equivalence and Asymptotics for Uniform Random Cuts

Completes Section 2.1 (`\label{sec: Xn}`) of Laura Eslava, Sergio I. López, and Marco L. Ortiz,
*A degree-biased cutting process for random recursive trees*, `arXiv:2408.05168v2`
(`arXiv:2408.05168`, `Arxive2.tex:333-354`), under standard Lean axioms:

1. **First-step Markov factorization and exact distributional equality $X_n \stackrel{d}{=} M_n$**:
   - First-step probability recursion for `uniformDeletionCuts n` ($X_n$,
     `measureReal_uniformDeletionCuts_eq_rec`) matching `barrierJumpCount` ($M_n$) under
     `cauchyTailIIDMeasure` via `\eqref{eq: z}` (`cauchyTailPMF_cond_Iio_eq_uniformSize`).
   - Exact equality of pushforward laws on `ℕ` (`map_uniformDeletionCuts_eq_map_cauchyTailIID`)
     for all `1 ≤ n`.
2. **Expectation, WLLN, and stable limit theorem (`\eqref{eq: esp Xn}`, `\eqref{eq: conv Xn}`)**:
   - Both for the Cauchy barrier jump count $M_n$ on `cauchyTailIIDMeasure` and for the sequential
     uniform edge-cut count $X_n = \mathrm{uniformDeletionCuts}\ n$ on `cutProcessMeasure n`:
     $\mathbf{E}[X_n] \sim n / \ln n$, $X_n / \mathbf{E}[X_n] \stackrel{p}{\longrightarrow} 1$,
     and $\frac{(\ln n)^2}{n} X_n - \ln n - \ln\ln n \stackrel{d}{\longrightarrow} X$ with
     characteristic function $\exp(it\ln|t| - \frac{\pi}{2}|t|)$.

## Main declarations

- First-step recursion & law identity: `measureReal_uniformDeletionCuts_eq_rec`,
  `map_uniformDeletionCuts_eq_map_cauchyTailIID`.
- Equations `\eqref{eq: esp Xn}` and `\eqref{eq: conv Xn}`: `eq_esp_Mn_expectation`,
  `eq_esp_Mn_wlln`, `eq_esp_Xn_expectation`, `eq_esp_Xn_wlln`, `eq_conv_Xn`, `eq_conv_Xn_charFun`.

## Source correspondence

- `\label{sec: Xn}`, `\label{eq: esp Xn}`, `\label{eq: conv Xn}` in
  `Arxive2.tex`: `measureReal_uniformDeletionCuts_eq_rec`,
  `map_uniformDeletionCuts_eq_map_cauchyTailIID`, `eq_esp_Xn_expectation`, `eq_esp_Xn_wlln`,
  `eq_conv_Xn`, `eq_conv_Xn_charFun`.
-/

public section

namespace Papers.arxiv_2408_05168

open Asymptotics Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Nat Topology

/-! ### 1. First-Step Factorization and Exact Equality $X_n \stackrel{d}{=} M_n$ -/

private lemma measurable_firstUniformCutFromPair {n : ℕ} (hn : 2 ≤ n) :
    Measurable (firstUniformCutFromPair hn) :=
  .of_discrete

private lemma measurable_firstUniformCutOfProcess {n : ℕ} (hn : 2 ≤ n) :
    Measurable (firstUniformCutOfProcess hn) := by
  rw [show firstUniformCutOfProcess hn =
      firstUniformCutFromPair hn ∘ Prod.map id (fun ξ : ℕ → StepChoice n ↦ ξ 0) from
    funext fun ω ↦ firstUniformCutOfProcess_apply hn ω]
  exact (measurable_firstUniformCutFromPair hn).comp
    (measurable_id.prodMap (measurable_pi_apply 0))

private lemma prod_uniformOn_univ {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Finite α] [Nonempty α] [MeasurableSpace β] [DiscreteMeasurableSpace β] [Finite β] :
    (uniformOn (Set.univ : Set α)).prod (uniformOn (Set.univ : Set β)) =
      uniformOn (Set.univ : Set (α × β)) := by
  cases nonempty_fintype α; cases nonempty_fintype β
  refine Measure.ext_of_singleton fun p ↦ ?_
  have hp : ({p} : Set (α × β)) = {p.1} ×ˢ {p.2} := by ext q; simp [Prod.ext_iff]
  rw [hp, Measure.prod_prod, ← hp]
  simp only [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton, Finset.mem_univ,
    ↓reduceIte, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]

private lemma map_fst_equiv_uniformOn_univ {α β γ : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Finite α] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] [Finite β] [Nonempty β] [MeasurableSpace γ]
    [DiscreteMeasurableSpace γ] [Finite γ] [Nonempty γ] (e : α ≃ β × γ) :
    (uniformOn (Set.univ : Set α)).map (fun a ↦ (e a).1) = uniformOn (Set.univ : Set β) := by
  have hcomp : (fun a ↦ (e a).1) = Prod.fst ∘ e := rfl
  rw [hcomp, ← Measure.map_map measurable_fst .of_discrete, Equiv.map_uniformOn_univ e,
    ← prod_uniformOn_univ, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_firstUniformCutChoice {n : ℕ} (hn : 2 ≤ n) :
    (uniformOn (Set.univ : Set (StepChoice n))).map
      (fun c : StepChoice n ↦ Fin.cast (Nat.max_eq_left (show 1 ≤ n - 1 by omega))
        (c ⟨n, Nat.lt_succ_self n⟩)) =
      uniformOn (Set.univ : Set (Fin (n - 1))) := by
  let _inst : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let e : StepChoice n ≃ Fin (n - 1) ×
      (∀ m : {m : Fin (n + 1) // m ≠ ⟨n, Nat.lt_succ_self n⟩}, Fin (max (m.1.1 - 1) 1)) :=
    (Equiv.piSplitAt ⟨n, Nat.lt_succ_self n⟩ (fun m : Fin (n + 1) ↦ Fin (max (m.1 - 1) 1))).trans
      (Equiv.prodCongr (finCongr (Nat.max_eq_left (show 1 ≤ n - 1 by omega))) (Equiv.refl _))
  let _instG : Nonempty (∀ m : {m : Fin (n + 1) // m ≠ ⟨n, Nat.lt_succ_self n⟩},
      Fin (max (m.1.1 - 1) 1)) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  exact map_fst_equiv_uniformOn_univ e

private lemma map_restrictStepChoice_eq {n ℓ : ℕ} (hℓn : ℓ ≤ n) :
    (uniformOn (Set.univ : Set (StepChoice n))).map (restrictStepChoice hℓn) =
      uniformOn (Set.univ : Set (StepChoice ℓ)) := by
  let eqSub : {m : Fin (n + 1) // m.1 < ℓ + 1} ≃ Fin (ℓ + 1) :=
    { toFun := fun m ↦ ⟨m.1.1, m.2⟩
      invFun := fun m ↦ ⟨⟨m.1, by omega⟩, m.2⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  let e : StepChoice n ≃ StepChoice ℓ ×
      (∀ m : {m : Fin (n + 1) // ¬ m.1 < ℓ + 1}, Fin (max (m.1.1 - 1) 1)) :=
    (Equiv.piEquivPiSubtypeProd (fun m : Fin (n + 1) ↦ m.1 < ℓ + 1)
      (fun m ↦ Fin (max (m.1 - 1) 1))).trans
      (Equiv.prodCongr (Equiv.piCongrLeft' _ eqSub) (Equiv.refl _))
  let _instG : Nonempty (∀ m : {m : Fin (n + 1) // ¬ m.1 < ℓ + 1}, Fin (max (m.1.1 - 1) 1)) :=
    ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hfun : restrictStepChoice hℓn = fun c ↦ (e c).1 := by
    funext c m
    simp [e, eqSub, restrictStepChoice_apply, Equiv.piEquivPiSubtypeProd, Equiv.piCongrLeft'_apply]
  rw [hfun]; exact map_fst_equiv_uniformOn_univ e

private lemma map_shiftSplit_infinitePi {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun ξ : ℕ → α ↦ (ξ 0, fun t ↦ ξ (t + 1))) =
      ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  let sh : (ℕ → α) → α × (ℕ → α) := fun ξ ↦ (ξ 0, fun t ↦ ξ (t + 1))
  let unsh : α × (ℕ → α) → (ℕ → α) := fun p t ↦ Nat.casesOn t p.1 p.2
  have hsh : Measurable sh :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (t + 1))
  have hunsh : Measurable unsh :=
    measurable_pi_iff.mpr fun t ↦ Nat.casesOn t measurable_fst
      (fun k ↦ (measurable_pi_apply k).comp measurable_snd)
  have hmap_unsh : (ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map unsh =
      Measure.infinitePi fun _ : ℕ ↦ ν := by
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ ν) fun s t ht ↦ ?_
    let A₀ : Set α := if 0 ∈ s then t 0 else Set.univ
    let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
    have hpre : unsh ⁻¹' Set.pi (s : Set ℕ) t = A₀ ×ˢ Set.pi (s' : Set ℕ) (fun j ↦ t (j + 1)) := by
      ext ⟨x₀, ξ⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, A₀, s',
        Finset.mem_preimage]
      constructor
      · intro h
        refine ⟨?_, fun j hj ↦ h (j + 1) hj⟩
        split_ifs with h0
        · exact h 0 h0
        · exact Set.mem_univ _
      · rintro ⟨hx₀, hξ⟩ k hk
        cases k with
        | zero => simp only [hk, ↓reduceIte] at hx₀; exact hx₀
        | succ j => exact hξ j hk
    rw [Measure.map_apply hunsh (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i), hpre,
      Measure.prod_prod, Measure.infinitePi_pi (fun _ : ℕ ↦ ν) (fun j _ ↦ ht (j + 1))]
    by_cases h0 : 0 ∈ s
    · have hs_eq : s = insert 0 (s'.map ⟨Nat.succ, Nat.succ_injective⟩) := by
        ext k; cases k <;> simp [s', h0]
      have h0_not : 0 ∉ s'.map ⟨Nat.succ, Nat.succ_injective⟩ := by simp
      dsimp only [A₀]; rw [ite_eq_left h0]
      conv_rhs => rw [hs_eq, Finset.prod_insert h0_not, Finset.prod_map]
      rfl
    · have hs_eq : s = s'.map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext k; cases k <;> simp [s', h0]
      dsimp only [A₀]; rw [ite_eq_right h0, measure_univ, one_mul]
      conv_rhs => rw [hs_eq, Finset.prod_map]
      rfl
  calc
    (Measure.infinitePi fun _ : ℕ ↦ ν).map sh
      = ((ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map unsh).map sh := by rw [hmap_unsh]
    _ = (ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map (sh ∘ unsh) := Measure.map_map hsh hunsh
    _ = ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν) := by
        have hid : sh ∘ unsh = id := funext fun ⟨_, _⟩ ↦ rfl
        rw [hid, Measure.map_id]

private lemma map_prod_stepChoice_eq_oneCutMeasure {n : ℕ} (hn : 2 ≤ n) :
    ((rrtMeasure n).prod (uniformOn (Set.univ : Set (StepChoice n)))).map
        (firstUniformCutFromPair hn) =
      oneCutMeasure n := by
  let _instR : Nonempty (RecursiveTree n) := nonempty_recursiveTree (by omega)
  let _instF : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let _instD : DiscreteMeasurableSpace (OneCutSpace n) := ⟨measurableSet_oneCutSpace⟩
  let _instP1 : IsProbabilityMeasure (rrtMeasure n) := isProbabilityMeasure_rrtMeasure (by omega)
  let g₁ : StepChoice n → Fin (n - 1) := fun c ↦
    Fin.cast (Nat.max_eq_left (show 1 ≤ n - 1 by omega)) (c ⟨n, Nat.lt_succ_self n⟩)
  have hcomp : firstUniformCutFromPair hn = (oneCutEquivProdFin (by omega)).symm ∘ Prod.map id g₁ :=
    funext fun q ↦ firstUniformCutFromPair_eq_symm hn q
  rw [hcomp, ← Measure.map_map .of_discrete (measurable_id.prodMap .of_discrete),
    ← Measure.map_prod_map _ _ measurable_id .of_discrete,
    Measure.map_id, map_firstUniformCutChoice hn, rrtMeasure_def, prod_uniformOn_univ,
    Equiv.map_uniformOn_univ, oneCutMeasure_def]

private lemma map_firstUniformCut_and_tail {n ℓ : ℕ} (hn : 2 ≤ n) (hℓn : ℓ ≤ n) :
    (cutProcessMeasure n).map
      (fun ω : CutProcessSpace n ↦
        (firstUniformCutOfProcess hn ω, fun t ↦ restrictStepChoice hℓn (ω.2 (t + 1)))) =
      (oneCutMeasure n).prod
        (Measure.infinitePi fun _ : ℕ ↦ (uniformOn Set.univ : Measure (StepChoice ℓ))) := by
  let _instPr : IsProbabilityMeasure (rrtMeasure n) := isProbabilityMeasure_rrtMeasure (by omega)
  let νn : Measure (StepChoice n) := uniformOn Set.univ
  let sh : (ℕ → StepChoice n) → StepChoice n × (ℕ → StepChoice n) :=
    fun ξ ↦ (ξ 0, fun t ↦ ξ (t + 1))
  have hsh : Measurable sh :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (t + 1))
  let f2 : (ℕ → StepChoice n) → (ℕ → StepChoice ℓ) := fun ξ t ↦ restrictStepChoice hℓn (ξ t)
  have hf1 : Measurable (firstUniformCutFromPair hn) := measurable_firstUniformCutFromPair hn
  have hf2 : Measurable f2 :=
    measurable_pi_iff.mpr fun t ↦
      (Measurable.of_discrete (f := restrictStepChoice hℓn)).comp (measurable_pi_apply t)
  have hassoc : ((rrtMeasure n).prod (νn.prod (Measure.infinitePi fun _ : ℕ ↦ νn))).map
      (MeasurableEquiv.prodAssoc).symm =
      ((rrtMeasure n).prod νn).prod (Measure.infinitePi fun _ : ℕ ↦ νn) := by
    rw [← Measure.prodAssoc_prod, Measure.map_map (MeasurableEquiv.prodAssoc).symm.measurable
      (MeasurableEquiv.prodAssoc).measurable]
    have hid : (MeasurableEquiv.prodAssoc (α := RecursiveTree n) (β := StepChoice n)
        (γ := ℕ → StepChoice n)).symm ∘ MeasurableEquiv.prodAssoc = id := funext fun _ ↦ rfl
    rw [hid, Measure.map_id]
  have htot : (fun ω : CutProcessSpace n ↦
      (firstUniformCutOfProcess hn ω, fun t ↦ restrictStepChoice hℓn (ω.2 (t + 1)))) =
      (Prod.map (firstUniformCutFromPair hn) f2 ∘ (MeasurableEquiv.prodAssoc).symm) ∘
        Prod.map id sh :=
    funext fun ω ↦ Prod.ext (firstUniformCutOfProcess_apply hn ω) rfl
  rw [cutProcessMeasure_def, htot,
    ← Measure.map_map ((hf1.prodMap hf2).comp (MeasurableEquiv.prodAssoc).symm.measurable)
      (measurable_id.prodMap hsh),
    ← Measure.map_prod_map _ _ measurable_id hsh,
    Measure.map_id, map_shiftSplit_infinitePi νn,
    ← Measure.map_map (hf1.prodMap hf2) (MeasurableEquiv.prodAssoc).symm.measurable,
    hassoc, ← Measure.map_prod_map _ _ hf1 hf2, map_prod_stepChoice_eq_oneCutMeasure hn]
  dsimp only [f2, νn]
  rw [Measure.infinitePi_map_pi (fun _ : ℕ ↦ uniformOn Set.univ) (fun _ ↦ Measurable.of_discrete)]
  simp_rw [map_restrictStepChoice_eq hℓn]

/-- First-step probability recursion for `uniformDeletionCuts n` ($X_n$, `2 ≤ n`, `1 ≤ j`):
$\mathbf{P}(X_n = j) = \sum_{k=1}^{n-1} \mathbf{P}(\xi^{(n)} = k) \mathbf{P}(X_{n-k} = j - 1)$. -/
theorem measureReal_uniformDeletionCuts_eq_rec {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) :
    (cutProcessMeasure n).real {ω : CutProcessSpace n | uniformDeletionCuts n ω = j} =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (oneCutMeasure n).real {x : OneCutSpace n | oneCutUniformSize x = k} *
          (cutProcessMeasure (n - k)).real
            {ω' : CutProcessSpace (n - k) | uniformDeletionCuts (n - k) ω' = j - 1} := by
  classical
  let _instPn : IsProbabilityMeasure (cutProcessMeasure n) :=
    isProbabilityMeasure_cutProcessMeasure (by omega)
  have hm_fc := measurable_firstUniformCutOfProcess hn
  have hpart : {ω : CutProcessSpace n | uniformDeletionCuts n ω = j} =
      ⋃ k ∈ Finset.Icc 1 (n - 1),
        {ω : CutProcessSpace n |
          oneCutUniformSize (firstUniformCutOfProcess hn ω) = k ∧
            uniformDeletionCuts n ω = j} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    refine ⟨fun hdj ↦ ⟨oneCutUniformSize (firstUniformCutOfProcess hn ω), ⟨?_, ?_⟩, rfl, hdj⟩,
      fun ⟨_, _, _, hdj⟩ ↦ hdj⟩
    · exact one_le_oneCutUniformSize _
    · have hlt := oneCutUniformSize_lt (firstUniformCutOfProcess hn ω); omega
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (n - 1) : Set ℕ)
      (fun k ↦ {ω : CutProcessSpace n |
        oneCutUniformSize (firstUniformCutOfProcess hn ω) = k ∧
          uniformDeletionCuts n ω = j}) := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hmeas_piece : ∀ k ∈ Finset.Icc 1 (n - 1), MeasurableSet {ω : CutProcessSpace n |
      oneCutUniformSize (firstUniformCutOfProcess hn ω) = k ∧
        uniformDeletionCuts n ω = j} := fun k _ ↦
    (hm_fc (measurableSet_oneCutSpace {x : OneCutSpace n | oneCutUniformSize x = k})).inter
      (measurable_uniformDeletionCuts n (measurableSet_singleton j))
  rw [hpart, measureReal_biUnion_finset hdisj hmeas_piece]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn1⟩
  set ℓ := n - k
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓn : ℓ ≤ n := by omega
  let Φ : CutProcessSpace n → OneCutSpace n × (ℕ → StepChoice ℓ) := fun ω ↦
    (firstUniformCutOfProcess hn ω, fun t ↦ restrictStepChoice hℓn (ω.2 (t + 1)))
  have hΦ : Measurable Φ :=
    hm_fc.prodMk (measurable_pi_iff.mpr fun t ↦
      (Measurable.of_discrete (f := restrictStepChoice hℓn)).comp
        ((measurable_pi_apply (t + 1)).comp measurable_snd))
  let A : RecursiveTree ℓ → Set (OneCutSpace n) :=
    fun t'' ↦ {x : OneCutSpace n | oneCutUniformRootRelabeledOpt ℓ x = some t''}
  let B : RecursiveTree ℓ → Set (ℕ → StepChoice ℓ) :=
    fun t'' ↦ {ξ : ℕ → StepChoice ℓ | uniformDeletionCuts ℓ (t'', ξ) = j - 1}
  have hB : ∀ t'', MeasurableSet (B t'') := fun t'' ↦
    ((measurable_uniformDeletionCuts ℓ).comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton (j - 1))
  have hE_meas : MeasurableSet (⋃ t'' ∈ (Finset.univ : Finset (RecursiveTree ℓ)),
      A t'' ×ˢ B t'') :=
    Finset.measurableSet_biUnion _ fun t'' _ ↦ (measurableSet_oneCutSpace _).prod (hB t'')
  have hpre : {ω : CutProcessSpace n |
      oneCutUniformSize (firstUniformCutOfProcess hn ω) = k ∧
        uniformDeletionCuts n ω = j} =
      Φ ⁻¹' (⋃ t'' ∈ (Finset.univ : Finset (RecursiveTree ℓ)), A t'' ×ˢ B t'') := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, Finset.mem_univ, exists_prop,
      true_and, Set.mem_prod, Φ, A, B]
    constructor
    · rintro ⟨hsz_k, hdj⟩
      have hroot : oneCutUniformRootSize (firstUniformCutOfProcess hn ω) = ℓ := by
        rw [oneCutUniformRootSize_apply, hsz_k]
      let t'' := oneCutUniformRootRelabeledMap hℓ1 (firstUniformCutOfProcess hn ω)
      refine ⟨t'', oneCutUniformRootRelabeledOpt_eq_some_map hℓ1 hroot, ?_⟩
      have hsucc := uniformDeletionCuts_eq_succ_of_iso hn hℓ1 ω hroot
      change uniformDeletionCuts n ω = uniformDeletionCuts ℓ (t'', _) + 1 at hsucc
      change uniformDeletionCuts ℓ (t'', _) = j - 1
      omega
    · rintro ⟨t'', hopt, hdel⟩
      rcases oneCutUniformRootSize_and_map_of_opt hℓ1 hopt with ⟨hroot, hmap_eq⟩
      have hsz_k : oneCutUniformSize (firstUniformCutOfProcess hn ω) = k := by
        have hlt := oneCutUniformSize_lt (firstUniformCutOfProcess hn ω)
        rw [oneCutUniformRootSize_apply] at hroot; omega
      have hsucc := uniformDeletionCuts_eq_succ_of_iso hn hℓ1 ω hroot
      dsimp only at hsucc; rw [hmap_eq] at hsucc
      exact ⟨hsz_k, by omega⟩
  let μtail : Measure (ℕ → StepChoice ℓ) :=
    Measure.infinitePi fun _ : ℕ ↦ (uniformOn Set.univ : Measure (StepChoice ℓ))
  let _instP1 : IsProbabilityMeasure (oneCutMeasure n) := isProbabilityMeasure_oneCutMeasure hn
  let _instPr : IsProbabilityMeasure (rrtMeasure ℓ) := isProbabilityMeasure_rrtMeasure hℓ1
  let _instPℓ : IsProbabilityMeasure (cutProcessMeasure ℓ) :=
    isProbabilityMeasure_cutProcessMeasure hℓ1
  have hdisjE : Set.PairwiseDisjoint (Finset.univ : Finset (RecursiveTree ℓ))
      (fun t'' ↦ A t'' ×ˢ B t'') := by
    intro t₁ _ t₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun _ h1 h2 ↦ hne (Option.some.inj (h1.1.symm.trans h2.1))
  rw [hpre, ← map_measureReal_apply hΦ hE_meas, map_firstUniformCut_and_tail hn hℓn,
    measureReal_biUnion_finset hdisjE (fun t'' _ ↦ (measurableSet_oneCutSpace _).prod (hB t''))]
  have hterm : ∀ t'' : RecursiveTree ℓ,
      ((oneCutMeasure n).prod μtail).real (A t'' ×ˢ B t'') =
        (oneCutMeasure n).real {x : OneCutSpace n | oneCutUniformSize x = k} *
          (cutProcessMeasure ℓ).real ({t''} ×ˢ B t'') := fun t'' ↦ by
    have hp1 : ((oneCutMeasure n).prod μtail).real (A t'' ×ˢ B t'') =
        (oneCutMeasure n).real (A t'') * μtail.real (B t'') := by
      simp only [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
    have hp2 : (cutProcessMeasure ℓ).real ({t''} ×ˢ B t'') =
        (rrtMeasure ℓ).real {t''} * μtail.real (B t'') := by
      simp only [cutProcessMeasure_def, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
      rfl
    rw [hp1, hp2, oneCutMeasure_uniformSize_relabeled_root_eq hk1 (by omega : k < n) t'',
      oneCutMeasure_uniformSize_eq hn k, ite_eq_left ⟨hk1, by omega⟩, rrtMeasure_singleton hℓ1 t'']
    have hfac : ((n - k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1' : (k : ℝ) + 1 ≠ 0 := by positivity
    have hfac_eq : ((ℓ - 1)! : ℝ) = ((n - k - 1)! : ℝ) := rfl
    rw [hfac_eq]; field_simp
  rw [Finset.sum_congr rfl fun t'' _ ↦ hterm t'', ← Finset.mul_sum]; congr 1
  have hdisjC : Set.PairwiseDisjoint (Finset.univ : Finset (RecursiveTree ℓ))
      (fun t'' : RecursiveTree ℓ ↦ ({t''} : Set (RecursiveTree ℓ)) ×ˢ B t'') := by
    intro t₁ _ t₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  rw [← measureReal_biUnion_finset hdisjC
    (fun t'' _ ↦ (measurableSet_singleton t'').prod (hB t''))]
  congr 1; ext ⟨t'', ξ⟩; simp [B]

private lemma cauchyTailIID_map_eval (i : ℕ) :
    cauchyTailIIDMeasure.map (fun ω : ℕ → ℕ ↦ ω i) = cauchyTailPMF.toMeasure := by
  rw [cauchyTailIIDMeasure_def, Measure.infinitePi_map_eval]

private lemma cauchyTailIID_iIndepFun :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℕ) ↦ ω i) cauchyTailIIDMeasure := by
  rw [cauchyTailIIDMeasure_def]; exact iIndepFun_infinitePi (X := fun _ ω ↦ ω) fun _ ↦ measurable_id

private lemma cauchyTailIID_identDistrib (i : ℕ) :
    IdentDistrib (fun ω : ℕ → ℕ ↦ ω i) (fun ω : ℕ → ℕ ↦ ω 0)
      cauchyTailIIDMeasure cauchyTailIIDMeasure :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
    simp_rw [cauchyTailIID_map_eval]⟩

private lemma cauchyTailIID_ae_one_le : ∀ᵐ ω ∂cauchyTailIIDMeasure, 1 ≤ ω 0 := by
  rw [ae_iff, show {ω : ℕ → ℕ | ¬ 1 ≤ ω 0} = (fun ω ↦ ω 0) ⁻¹' {0} by ext ω; simp,
    ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0), cauchyTailIID_map_eval,
    cauchyTailPMF.toMeasure_apply_singleton 0 (measurableSet_singleton 0)]
  exact cauchyTailPMF_apply_zero

private lemma cauchyTailIID_real_Iio {n : ℕ} (hn : 2 ≤ n) :
    cauchyTailIIDMeasure.real {ω : ℕ → ℕ | ω 0 < n} = ((n : ℝ) - 1) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show {ω : ℕ → ℕ | ω 0 < n} = (fun ω ↦ ω 0) ⁻¹' {k : ℕ | n ≤ k}ᶜ by ext ω; simp,
    ← map_measureReal_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
    cauchyTailIID_map_eval 0, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    cauchyTailPMF_toMeasure_real_Ici (by omega : 1 ≤ n)]
  field_simp

private lemma cauchyTailIID_real_Iio_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < cauchyTailIIDMeasure.real {ω : ℕ → ℕ | ω 0 < n} := by
  rw [cauchyTailIID_real_Iio hn]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  positivity

private lemma measureReal_one_le_cauchyTailIID_barrierJumpCount {n : ℕ} (hn : 2 ≤ n) :
    cauchyTailIIDMeasure.real
      {ω : ℕ → ℕ | 1 ≤ barrierJumpCount (fun i ω ↦ ω i) n ω} = 1 := by
  have hrec := ProbabilityTheory.measureReal_le_barrierJumpCount_eq_succ
    measurable_pi_apply cauchyTailIID_iIndepFun cauchyTailIID_identDistrib
    cauchyTailIID_ae_one_le (n := n) (by omega) 0
  simp only [Nat.zero_add] at hrec
  have hrhs : ∀ k ∈ Finset.Ico 1 n,
      cauchyTailIIDMeasure.real {ω : ℕ → ℕ | ω 0 = k} *
        cauchyTailIIDMeasure.real {ω : ℕ → ℕ | 0 ≤ barrierJumpCount (fun i ω ↦ ω i) (n - k) ω} =
        cauchyTailIIDMeasure.real {ω : ℕ → ℕ | ω 0 = k} := fun k _ ↦ by
    rw [show {ω : ℕ → ℕ | 0 ≤ barrierJumpCount (fun i ω ↦ ω i) (n - k) ω} = Set.univ by
      ext; simp, probReal_univ, mul_one]
  have hae : {ω : ℕ → ℕ | ω 0 < n} =ᵐ[cauchyTailIIDMeasure]
      ⋃ k ∈ Finset.Ico 1 n, {ω : ℕ → ℕ | ω 0 = k} := by
    filter_upwards [cauchyTailIID_ae_one_le] with ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico]
    exact ⟨fun hlt ↦ ⟨ω 0, ⟨hω, hlt⟩, rfl⟩, fun ⟨_, hk, heq⟩ ↦ by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 n : Set ℕ)
      (fun k ↦ {ω : ℕ → ℕ | ω 0 = k}) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hsum : ∑ k ∈ Finset.Ico 1 n, cauchyTailIIDMeasure.real {ω : ℕ → ℕ | ω 0 = k} =
      cauchyTailIIDMeasure.real {ω : ℕ → ℕ | ω 0 < n} := by
    rw [measureReal_congr hae, measureReal_biUnion_finset hdisj
      (fun _ _ ↦ measurable_pi_apply 0 (measurableSet_singleton _))
      (fun _ _ ↦ measure_ne_top _ _)]
  rw [Finset.sum_congr rfl hrhs, hsum] at hrec
  exact mul_left_cancel₀ (cauchyTailIID_real_Iio_pos hn).ne' (hrec.trans (mul_one _).symm)

private lemma cauchyTailIID_barrierJumpCount_eq_rec {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) :
    cauchyTailIIDMeasure.real {ω : ℕ → ℕ | barrierJumpCount (fun i ω ↦ ω i) n ω = j} =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (oneCutMeasure n).real {x : OneCutSpace n | oneCutUniformSize x = k} *
          cauchyTailIIDMeasure.real
            {ω' : ℕ → ℕ | barrierJumpCount (fun i ω ↦ ω i) (n - k) ω' = j - 1} := by
  have hrec := ProbabilityTheory.measureReal_barrierJumpCount_eq_succ
    measurable_pi_apply cauchyTailIID_iIndepFun cauchyTailIID_identDistrib
    cauchyTailIID_ae_one_le n (j - 1)
  rw [Nat.sub_add_cancel hj] at hrec
  have hp_pos := cauchyTailIID_real_Iio_pos hn
  have hIco : Finset.Ico 1 n = Finset.Icc 1 (n - 1) := by ext k; simp; omega
  have hdiv : cauchyTailIIDMeasure.real {ω : ℕ → ℕ | barrierJumpCount (fun i ω ↦ ω i) n ω = j} =
      ∑ k ∈ Finset.Ico 1 n,
        (cauchyTailIIDMeasure.real {ω : ℕ → ℕ | ω 0 = k} /
          cauchyTailIIDMeasure.real {ω : ℕ → ℕ | ω 0 < n}) *
          cauchyTailIIDMeasure.real
            {ω' : ℕ → ℕ | barrierJumpCount (fun i ω ↦ ω i) (n - k) ω' = j - 1} := by
    rw [eq_inv_mul_iff_mul_eq₀ hp_pos.ne' |>.mpr hrec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_inv_mul]; ring
  rw [hdiv, ← hIco]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := (Finset.mem_Ico.mp hk).2
  have h0_eq : cauchyTailIIDMeasure.real {ω : ℕ → ℕ | ω 0 = k} =
      cauchyTailPMF.toMeasure.real {k} := by
    rw [show {ω : ℕ → ℕ | ω 0 = k} = (fun ω ↦ ω 0) ⁻¹' {k} from rfl,
      ← map_measureReal_apply (measurable_pi_apply 0) (measurableSet_singleton k),
      cauchyTailIID_map_eval 0]
  have hIio_eq : cauchyTailIIDMeasure.real {ω : ℕ → ℕ | ω 0 < n} =
      cauchyTailPMF.toMeasure.real (Set.Iio n) := by
    rw [show {ω : ℕ → ℕ | ω 0 < n} = (fun ω ↦ ω 0) ⁻¹' Set.Iio n from rfl,
      ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Iio,
      cauchyTailIID_map_eval 0]
  rw [h0_eq, hIio_eq, ← ProbabilityTheory.cond_real_of_subset (measurableSet_singleton k)
    (Set.singleton_subset_iff.mpr hkn), cauchyTailPMF_cond_Iio_eq_uniformSize hn k]

private lemma measureReal_uniformDeletionCuts_eq_cauchyTailIID (n j : ℕ) (hn : 1 ≤ n) :
    (cutProcessMeasure n).real {ω : CutProcessSpace n | uniformDeletionCuts n ω = j} =
      cauchyTailIIDMeasure.real {ω : ℕ → ℕ | barrierJumpCount (fun i ω ↦ ω i) n ω = j} := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · let _instP1 : IsProbabilityMeasure (cutProcessMeasure 1) :=
        isProbabilityMeasure_cutProcessMeasure le_rfl
      have hae : {ω : ℕ → ℕ | barrierJumpCount (fun i ω ↦ ω i) 1 ω = 0} =ᵐ[cauchyTailIIDMeasure]
          Set.univ := by
        filter_upwards [ae_forall_one_le cauchyTailIID_identDistrib cauchyTailIID_ae_one_le] with
          ω hω
        exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ barrierJumpCount_eq_zero_of_forall_le hω⟩
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [show {ω : CutProcessSpace 1 | uniformDeletionCuts 1 ω = 0} = Set.univ by
          ext ω; simp [uniformDeletionCuts_of_le_one le_rfl], probReal_univ,
          measureReal_congr hae, probReal_univ]
      · have hemp : {ω : CutProcessSpace 1 | uniformDeletionCuts 1 ω = j} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [uniformDeletionCuts_of_le_one le_rfl]; exact fun h ↦ hj0 h.symm
        have hae0 : {ω : ℕ → ℕ | barrierJumpCount (fun i ω ↦ ω i) 1 ω = j} =ᵐ[
            cauchyTailIIDMeasure] (∅ : Set (ℕ → ℕ)) := by
          filter_upwards [ae_forall_one_le cauchyTailIID_identDistrib cauchyTailIID_ae_one_le] with
            ω hω
          exact ⟨fun h ↦ hj0 (by rw [← h, barrierJumpCount_eq_zero_of_forall_le hω]),
            False.elim⟩
        rw [hemp, measureReal_empty, measureReal_congr hae0, measureReal_empty]
    · rcases eq_or_ne j 0 with rfl | hj0
      · have hemp : {ω : CutProcessSpace n | uniformDeletionCuts n ω = 0} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          have := one_le_uniformDeletionCuts hn2 ω; omega
        have h1 := measureReal_one_le_cauchyTailIID_barrierJumpCount hn2
        have hle : cauchyTailIIDMeasure.real
            {ω : ℕ → ℕ | barrierJumpCount (fun i ω ↦ ω i) n ω = 0} ≤ 0 := by
          have hdisj : Disjoint
              {ω : ℕ → ℕ | barrierJumpCount (fun i ω ↦ ω i) n ω = 0}
              {ω : ℕ → ℕ | 1 ≤ barrierJumpCount (fun i ω ↦ ω i) n ω} := by
            rw [Set.disjoint_left]; intro ω h0 h1'; change _ = 0 at h0; change 1 ≤ _ at h1'; omega
          have hm1 : MeasurableSet {ω : ℕ → ℕ | barrierJumpCount (fun i ω ↦ ω i) n ω = 0} :=
            (measurable_barrierJumpCount measurable_pi_apply n) (measurableSet_singleton 0)
          have hm2 : MeasurableSet {ω : ℕ → ℕ | 1 ≤ barrierJumpCount (fun i ω ↦ ω i) n ω} :=
            (measurable_barrierJumpCount measurable_pi_apply n) measurableSet_Ici
          have hu := measureReal_union (μ := cauchyTailIIDMeasure) hdisj hm2
          have hle1 : cauchyTailIIDMeasure.real
              ({ω : ℕ → ℕ | barrierJumpCount (fun i ω ↦ ω i) n ω = 0} ∪
                {ω : ℕ → ℕ | 1 ≤ barrierJumpCount (fun i ω ↦ ω i) n ω}) ≤ 1 := by
            rw [Measure.real_def]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
          linarith
        rw [hemp, measureReal_empty]
        exact (le_antisymm hle measureReal_nonneg).symm
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        rw [measureReal_uniformDeletionCuts_eq_rec hn2 hj1,
          cauchyTailIID_barrierJumpCount_eq_rec hn2 hj1]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn1⟩
        rw [ih (n - k) (by omega) (j - 1) (by omega)]

/-- **Exact distributional equivalence $X_n \stackrel{d}{=} M_n$** (`\label{sec: Xn}`):
for all `1 ≤ n`, the uniform edge-deletion time `uniformDeletionCuts n` on `CutProcessSpace n`
has the exact same pushforward probability measure on `ℕ` as the barrier jump count
`barrierJumpCount (fun i ω ↦ ω i) n` under `cauchyTailIIDMeasure`. -/
theorem map_uniformDeletionCuts_eq_map_cauchyTailIID {n : ℕ} (hn : 1 ≤ n) :
    (cutProcessMeasure n).map (uniformDeletionCuts n) =
      cauchyTailIIDMeasure.map (barrierJumpCount (fun i ω ↦ ω i) n) := by
  let _instPn : IsProbabilityMeasure (cutProcessMeasure n) :=
    isProbabilityMeasure_cutProcessMeasure hn
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← Measure.real_def, ← Measure.real_def,
    map_measureReal_apply (measurable_uniformDeletionCuts n) (measurableSet_singleton j),
    map_measureReal_apply (measurable_barrierJumpCount measurable_pi_apply n)
      (measurableSet_singleton j)]
  exact measureReal_uniformDeletionCuts_eq_cauchyTailIID n j hn

/-! ### 2. Equations `\eqref{eq: esp Xn}` and `\eqref{eq: conv Xn}` for $M_n$ and $X_n$ -/

private lemma cauchyTailIID_tail_sum_eq (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, cauchyTailIIDMeasure.real {ω : ℕ → ℕ | j ≤ ω 0} = (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih,
      show {ω : ℕ → ℕ | n + 1 ≤ ω 0} = (fun ω ↦ ω 0) ⁻¹' {k : ℕ | n + 1 ≤ k} from rfl,
      ← map_measureReal_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
      cauchyTailIID_map_eval 0, cauchyTailPMF_toMeasure_real_Ici (Nat.succ_pos n),
      harmonic_succ]
    push_cast; simp [one_div]

private lemma cauchyTailIID_tail_sum_equiv :
    (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, cauchyTailIIDMeasure.real {ω : ℕ → ℕ | j ≤ ω 0})
      ~[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hv : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≠ 0 :=
    (hlog.eventually_gt_atTop 0).mono fun _ h ↦ h.ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hv]
  have hsub : Tendsto (fun n : ℕ ↦ ((harmonic n : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0) := Real.tendsto_harmonic_sub_log.div_atTop hlog
  have h1 := hsub.add_const (1 : ℝ)
  rw [zero_add] at h1
  refine h1.congr' ((hlog.eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  dsimp only [Pi.div_apply]; rw [cauchyTailIID_tail_sum_eq n]
  field_simp [hn.ne']; ring

/-- **Equation `\eqref{eq: esp Xn}` (for $M_n$, expectation)**:
$\mathbf{E}[M_n] \sim n / \ln n$ under `cauchyTailIIDMeasure`. -/
theorem eq_esp_Mn_expectation :
    (fun n : ℕ ↦ ∫ ω, (barrierJumpCount (fun i ω ↦ ω i) n ω : ℝ) ∂cauchyTailIIDMeasure)
      ~[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) :=
  ProbabilityTheory.integral_barrierJumpCount_isEquivalent measurable_pi_apply
    cauchyTailIID_iIndepFun cauchyTailIID_identDistrib cauchyTailIID_ae_one_le
    Asymptotics.isSlowlyVarying_log cauchyTailIID_tail_sum_equiv

/-- **Equation `\eqref{eq: esp Xn}` (for $M_n$, WLLN)**:
$M_n / \mathbf{E}[M_n] \stackrel{p}{\longrightarrow} 1$ under `cauchyTailIIDMeasure`. -/
theorem eq_esp_Mn_wlln :
    TendstoInMeasure cauchyTailIIDMeasure
      (fun (n : ℕ) (ω : ℕ → ℕ) ↦ (barrierJumpCount (fun i ω ↦ ω i) n ω : ℝ) /
        ∫ ω', (barrierJumpCount (fun i ω ↦ ω i) n ω' : ℝ) ∂cauchyTailIIDMeasure)
      atTop (fun _ ↦ (1 : ℝ)) :=
  ProbabilityTheory.tendstoInMeasure_barrierJumpCount_div_integral measurable_pi_apply
    cauchyTailIID_iIndepFun cauchyTailIID_identDistrib cauchyTailIID_ae_one_le
    Asymptotics.isSlowlyVarying_log cauchyTailIID_tail_sum_equiv

/-- Integrability of `(uniformDeletionCuts n ω : ℝ)` under `cutProcessMeasure n` (`1 ≤ n`). -/
theorem integrable_uniformDeletionCuts {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω : CutProcessSpace n ↦ (uniformDeletionCuts n ω : ℝ))
      (cutProcessMeasure n) := by
  let _instPn : IsProbabilityMeasure (cutProcessMeasure n) :=
    isProbabilityMeasure_cutProcessMeasure hn
  refine Integrable.of_mem_Icc (0 : ℝ) (n : ℝ)
    ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_uniformDeletionCuts n)).aemeasurable
    (Eventually.of_forall fun ω ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ?_⟩)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [uniformDeletionCuts_of_le_one le_rfl]
  · exact (uniformDeletionCuts_le_sub_one hn2 ω).trans (Nat.sub_le n 1)

/-- Equality of expectations $\mathbf{E}[X_n] = \mathbf{E}[M_n]$ for `1 ≤ n`. -/
theorem integral_uniformDeletionCuts_eq {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω : CutProcessSpace n, (uniformDeletionCuts n ω : ℝ) ∂cutProcessMeasure n =
      ∫ ω : ℕ → ℕ, (barrierJumpCount (fun i ω ↦ ω i) n ω : ℝ) ∂cauchyTailIIDMeasure := by
  have hm_nat : AEStronglyMeasurable (Nat.cast : ℕ → ℝ)
      ((cutProcessMeasure n).map (uniformDeletionCuts n)) :=
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable
  have hm_nat' : AEStronglyMeasurable (Nat.cast : ℕ → ℝ)
      (cauchyTailIIDMeasure.map (barrierJumpCount (fun i ω ↦ ω i) n)) :=
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable
  rw [← integral_map (measurable_uniformDeletionCuts n).aemeasurable hm_nat,
    ← integral_map (measurable_barrierJumpCount measurable_pi_apply n).aemeasurable hm_nat',
    map_uniformDeletionCuts_eq_map_cauchyTailIID hn]

/-- **Equation `\eqref{eq: esp Xn}` (expectation of uniform cuts $X_n$)**:
$\mathbf{E}[X_n] \sim n / \ln n$ as $n \to \infty$. -/
theorem eq_esp_Xn_expectation :
    (fun n : ℕ ↦ ∫ ω : CutProcessSpace n, (uniformDeletionCuts n ω : ℝ) ∂cutProcessMeasure n)
      ~[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) :=
  eq_esp_Mn_expectation.congr_left
    ((eventually_ge_atTop 1).mono fun _ hn ↦ (integral_uniformDeletionCuts_eq hn).symm)

/-- **Equation `\eqref{eq: esp Xn}` (weak law of large numbers for uniform cuts $X_n$)**:
for every `ε > 0`, $\mathbf{P}(|X_n / \mathbf{E}[X_n] - 1| \ge \varepsilon) \to 0$ as
$n \to \infty$. -/
theorem eq_esp_Xn_wlln {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (cutProcessMeasure n).real {ω : CutProcessSpace n | ε ≤
      |(uniformDeletionCuts n ω : ℝ) /
        (∫ ω', (uniformDeletionCuts n ω' : ℝ) ∂cutProcessMeasure n) - 1|})
      atTop (𝓝 0) := by
  have hMn := ProbabilityTheory.tendsto_measureReal_abs_barrierJumpCount_div_integral_sub_one
    measurable_pi_apply cauchyTailIID_iIndepFun cauchyTailIID_identDistrib
    cauchyTailIID_ae_one_le Asymptotics.isSlowlyVarying_log cauchyTailIID_tail_sum_equiv hε
  refine hMn.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only
  let μ_n : ℝ := ∫ ω', (barrierJumpCount (fun i ω ↦ ω i) n ω' : ℝ) ∂cauchyTailIIDMeasure
  let S : Set ℕ := {k : ℕ | ε ≤ |(k : ℝ) / μ_n - 1|}
  have hpre₁ : {ω : ℕ → ℕ | ε ≤
      |(barrierJumpCount (fun i ω ↦ ω i) n ω : ℝ) / μ_n - 1|} =
      barrierJumpCount (fun i ω ↦ ω i) n ⁻¹' S := rfl
  have hpre₂ : {ω : CutProcessSpace n | ε ≤ |(uniformDeletionCuts n ω : ℝ) /
      (∫ ω', (uniformDeletionCuts n ω' : ℝ) ∂cutProcessMeasure n) - 1|} =
      uniformDeletionCuts n ⁻¹' S := by
    ext ω; simp [S, μ_n, integral_uniformDeletionCuts_eq hn]
  rw [hpre₁, hpre₂, ← map_measureReal_apply (measurable_barrierJumpCount measurable_pi_apply n)
      MeasurableSet.of_discrete,
    ← map_measureReal_apply (measurable_uniformDeletionCuts n) MeasurableSet.of_discrete,
    map_uniformDeletionCuts_eq_map_cauchyTailIID hn]

scoped instance instIsProbabilityMeasureCutProcessMeasureSucc (n : ℕ) :
    IsProbabilityMeasure (cutProcessMeasure (n + 1)) :=
  isProbabilityMeasure_cutProcessMeasure (Nat.succ_pos n)

/-- **Equation `\eqref{eq: conv Xn}` (distributional limit for uniform cuts $X_n$)**:
$\frac{(\ln n)^2}{n} X_n - \ln n - \ln\ln n \stackrel{d}{\longrightarrow} X$, where $X$ has
law `spectrallyNegOneStableMeasure`. -/
theorem eq_conv_Xn :
    TendstoInDistribution
      (fun (n : ℕ) (ω : CutProcessSpace (n + 1)) ↦
        ((Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 / ((n + 1 : ℕ) : ℝ)) *
            (uniformDeletionCuts (n + 1) ω : ℝ) -
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (Real.log ((n + 1 : ℕ) : ℝ)))
      atTop id (fun n ↦ cutProcessMeasure (n + 1)) spectrallyNegOneStableMeasure := by
  have hM := ProbabilityTheory.tendstoInDistribution_cauchyTailIID_barrierJumpCount.2
  have hmeas_n : ∀ n : ℕ, Measurable (fun ω : CutProcessSpace (n + 1) ↦
      ((Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 / ((n + 1 : ℕ) : ℝ)) *
          (uniformDeletionCuts (n + 1) ω : ℝ) -
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log (Real.log ((n + 1 : ℕ) : ℝ))) := fun n ↦
    (((((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_uniformDeletionCuts (n + 1))).const_mul _).sub_const _).sub_const _)
  refine
    { forall_aemeasurable := fun n ↦ (hmeas_n n).aemeasurable
      aemeasurable_limit := measurable_id.aemeasurable
      tendsto := ((hM.tendsto.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_) }
  let g : ℕ → ℝ := fun k ↦
    ((Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 / ((n + 1 : ℕ) : ℝ)) * (k : ℝ) -
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (Real.log ((n + 1 : ℕ) : ℝ))
  have hg : Measurable g :=
    ((((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).const_mul _).sub_const _).sub_const _)
  have hmap₁ : (cauchyTailIIDMeasure.map
      (fun ω ↦ g (barrierJumpCount (fun i ω ↦ ω i) (n + 1) ω))) =
      (cauchyTailIIDMeasure.map (barrierJumpCount (fun i ω ↦ ω i) (n + 1))).map g :=
    (Measure.map_map hg (measurable_barrierJumpCount measurable_pi_apply (n + 1))).symm
  have hmap₂ : (cutProcessMeasure (n + 1)).map (fun ω ↦ g (uniformDeletionCuts (n + 1) ω)) =
      ((cutProcessMeasure (n + 1)).map (uniformDeletionCuts (n + 1))).map g :=
    (Measure.map_map hg (measurable_uniformDeletionCuts (n + 1))).symm
  exact Subtype.ext (by
    change cauchyTailIIDMeasure.map (fun ω ↦ g (barrierJumpCount (fun i ω ↦ ω i) (n + 1) ω)) =
      (cutProcessMeasure (n + 1)).map (fun ω ↦ g (uniformDeletionCuts (n + 1) ω))
    rw [hmap₁, hmap₂, map_uniformDeletionCuts_eq_map_cauchyTailIID (Nat.succ_pos n)])

/-- **Equation `\eqref{eq: conv Xn}` (characteristic-function limit for $X_n$)**:
for all $t \in \mathbb{R}$,
$\mathbf{E}[\exp(it(\frac{(\ln n)^2}{n} X_n - \ln n - \ln\ln n))] \to
\exp(it\ln|t| - \frac{\pi}{2}|t|)$. -/
theorem eq_conv_Xn_charFun (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun ((cutProcessMeasure n).map (fun ω : CutProcessSpace n ↦
        ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (uniformDeletionCuts n ω : ℝ) -
          Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)))) t)
      atTop (𝓝 (Complex.exp (Complex.I * t * Real.log |t| - (Real.pi / 2 : ℝ) * |t|))) := by
  have h := eq_conv_Xn.tendsto_charFun t
  simp only [Measure.map_id, ProbabilityTheory.charFun_spectrallyNegOneStableMeasure] at h
  exact (tendsto_add_atTop_iff_nat 1).mp h

end Papers.arxiv_2408_05168
