module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Estevan, Juan-José Minãna, Oscar
   Valero, "On fixed point theory in partially ordered sets and an application to asymptotic
   complexity of algorithms", arXiv:2401.13400 (v1), https://arxiv.org/abs/2401.13400, DOI:
   https://doi.org/10.1007/s13398-019-00691-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13400.FixedPoint
public import PaperLib.Topology.MetricSpace.QuasiMetric.SmythCompleteness

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Quasi-Metric Fixed-Point Theorems (Section 2)

Formalization of the quasi-metric fixed-point theorems, completeness bridges, and non-vacuity
benchmarks from Section 2 (`\label{Results}`, lines 485–678) of Estevan, Miñana, and Valero,
*"On fixed point theory in partially ordered sets and an application to asymptotic complexity of
algorithms"*, `arXiv:2401.13400v1`, under standard Lean axioms.

## Main declarations

- **Orbital fixed-point theorems on chain-complete $T_0$-quasi-metric spaces**:
  `Papers.arxiv_2401_13400.orbdcopCC_iff`,
  `Papers.arxiv_2401_13400.orbdcopCC_witness`,
  `Papers.arxiv_2401_13400.monotdcpoCC_iff`,
  `Papers.arxiv_2401_13400.monotdcpoCC_witness`.
- **Limit-as-supremum and completeness bridges**:
  `Papers.arxiv_2401_13400.lemma_least`,
  `Papers.arxiv_2401_13400.prop_completeness_leftSmyth`,
  `Papers.arxiv_2401_13400.prop_completeness_rightSmyth_dual`,
  `Papers.arxiv_2401_13400.prop_completeness_weightable_bicomplete`,
  `Papers.arxiv_2401_13400.prop_completeness`,
  `Papers.arxiv_2401_13400.prop_usefullemma`.
- **Orbital fixed-point theorems on specialization chain-complete and Smyth-complete spaces**:
  `Papers.arxiv_2401_13400.cor_apply1_iff`,
  `Papers.arxiv_2401_13400.cor_apply1_witness`,
  `Papers.arxiv_2401_13400.cor_completeness1_iff`,
  `Papers.arxiv_2401_13400.cor_completeness1_witness`,
  `Papers.arxiv_2401_13400.cor_apply2_iff`,
  `Papers.arxiv_2401_13400.cor_apply2_witness`,
  `Papers.arxiv_2401_13400.cor_completeness2_iff`,
  `Papers.arxiv_2401_13400.cor_completeness2_witness`.
- **Non-vacuity benchmark on $[0, \infty)$ with the restricted upper quasi-metric**:
  `Papers.arxiv_2401_13400.iciHalfMap`,
  `Papers.arxiv_2401_13400.iciHalfMap_coe`,
  `Papers.arxiv_2401_13400.iciUpperQuasiMetric_nontrivial`,
  `Papers.arxiv_2401_13400.iciUpperQuasiMetric_not_isSymmetricPremetric`,
  `Papers.arxiv_2401_13400.iciUpperQuasiMetric_not_isWeakMetric`,
  `Papers.arxiv_2401_13400.iciHalfMap_monotone_forwardZeroDist`,
  `Papers.arxiv_2401_13400.iciHalfMap_two_le_apply`,
  `Papers.arxiv_2401_13400.iciHalfMap_isOrbitallyOrderContinuousAt_two`,
  `Papers.arxiv_2401_13400.iciHalfMap_cor_completeness2_benchmark`,
  `Papers.arxiv_2401_13400.iciHalfMap_fixedPoint_eq_one`.

## Source correspondence

- `main.tex` (`\label{Results}`, lines 485–678):
  - `\label{orbdcopCC}`: `orbdcopCC_iff`, `orbdcopCC_witness`
  - `\label{monotdcpoCC}`: `monotdcpoCC_iff`, `monotdcpoCC_witness`
  - `\label{least}`: `lemma_least`
  - `\label{completeness}`: `prop_completeness_leftSmyth`, `prop_completeness_rightSmyth_dual`,
    `prop_completeness_weightable_bicomplete`, `prop_completeness`
  - `\label{usefullemma}`: `prop_usefullemma`
  - `\label{apply1}`: `cor_apply1_iff`, `cor_apply1_witness`
  - `\label{completeness1}`: `cor_completeness1_iff`, `cor_completeness1_witness`
  - `\label{apply2}`: `cor_apply2_iff`, `cor_apply2_witness`
  - `\label{completeness2}`: `cor_completeness2_iff`, `cor_completeness2_witness`

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2401_13400

/-! ### Helper Bridges for the Specialization Partial Order -/

section Helpers

private abbrev fwdMap {X : Type*} (d : X → X → ℝ) (f : X → X) :
    Metric.ForwardZeroDist d → Metric.ForwardZeroDist d :=
  fun p ↦ Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p))

private lemma fwdMap_iterate {X : Type*} (d : X → X → ℝ) (f : X → X) (n : ℕ) (x : X) :
    (fwdMap d f)^[n] (Metric.toForwardZeroDist d x) = Metric.toForwardZeroDist d (f^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, fwdMap, Metric.ofForwardZeroDist_toForwardZeroDist, ih]

private lemma mem_fixedPoints_fwdMap_iff {X : Type*} (d : X → X → ℝ) (f : X → X) (x : X) :
    Metric.toForwardZeroDist d x ∈ Function.fixedPoints (fwdMap d f) ↔
      x ∈ Function.fixedPoints f := by
  simp only [Function.mem_fixedPoints_iff, fwdMap, Metric.ofForwardZeroDist_toForwardZeroDist]
  exact (Metric.toForwardZeroDist d).injective.eq_iff

private lemma nonempty_fixedPoints_fwdMap_iff {X : Type*} (d : X → X → ℝ) (f : X → X) :
    (Function.fixedPoints (fwdMap d f)).Nonempty ↔ (Function.fixedPoints f).Nonempty := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨Metric.ofForwardZeroDist d p, (mem_fixedPoints_fwdMap_iff d f _).mp ?_⟩
    simpa only [Metric.toForwardZeroDist_ofForwardZeroDist] using hp
  · rintro ⟨x, hx⟩
    exact ⟨Metric.toForwardZeroDist d x, (mem_fixedPoints_fwdMap_iff d f x).mpr hx⟩

end Helpers

/-! ### Chain-Complete Quasi-Metric Fixed-Point Corollaries -/

section ChainCompleteQuasiMetric

/-- Orbital fixed-point existence characterization on a chain-complete $T_0$-quasi-metric space
with respect to the specialization partial order. -/
theorem orbdcopCC_iff {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    [Order.IsSeqChainComplete (Metric.ForwardZeroDist d)] (f : X → X) :
    (Function.fixedPoints f).Nonempty ↔
      ∃ x₀ : X,
        Monotone (fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀)) ∧
          IsOrbitallyOrderContinuousAt
            (fun p : Metric.ForwardZeroDist d ↦
              Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
            (Metric.toForwardZeroDist d x₀) := by
  rw [← nonempty_fixedPoints_fwdMap_iff d f, orbdcop_iff (fwdMap d f)]
  constructor
  · rintro ⟨p₀, hmono, horb⟩
    set x₀ := Metric.ofForwardZeroDist d p₀
    have hp₀ : Metric.toForwardZeroDist d x₀ = p₀ := Metric.toForwardZeroDist_ofForwardZeroDist d p₀
    rw [← hp₀] at hmono horb
    refine ⟨x₀, ?_, horb⟩
    simpa only [fwdMap_iterate] using hmono
  · rintro ⟨x₀, hmono, horb⟩
    refine ⟨Metric.toForwardZeroDist d x₀, ?_, horb⟩
    simpa only [fwdMap_iterate] using hmono

/-- Witness form of orbital fixed-point existence on a chain-complete $T_0$-quasi-metric space:
a monotone orbitally order-continuous orbit admits a fixed-point supremum above `x₀`. -/
theorem orbdcopCC_witness {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    [Order.IsSeqChainComplete (Metric.ForwardZeroDist d)] {f : X → X} {x₀ : X}
    (hmono : Monotone fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀))
    (horb : IsOrbitallyOrderContinuousAt
      (fun p : Metric.ForwardZeroDist d ↦
        Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
      (Metric.toForwardZeroDist d x₀)) :
    ∃ xStar ∈ Function.fixedPoints f,
      IsLUB (Set.range fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀))
        (Metric.toForwardZeroDist d xStar) ∧
      Metric.toForwardZeroDist d xStar ∈ Set.Ici (Metric.toForwardZeroDist d x₀) := by
  have hiter :
      (fun n : ℕ ↦ (fwdMap d f)^[n] (Metric.toForwardZeroDist d x₀)) =
        fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀) :=
    funext fun n ↦ fwdMap_iterate d f n x₀
  have hmono' : Monotone fun n : ℕ ↦ (fwdMap d f)^[n] (Metric.toForwardZeroDist d x₀) :=
    hiter ▸ hmono
  obtain ⟨pStar, hpStar, hlub, hici⟩ := orbdcop_witness hmono' horb
  refine ⟨Metric.ofForwardZeroDist d pStar, (mem_fixedPoints_fwdMap_iff d f _).mp ?_, ?_, ?_⟩
  · simpa only [Metric.toForwardZeroDist_ofForwardZeroDist] using hpStar
  · simpa only [Metric.toForwardZeroDist_ofForwardZeroDist, hiter] using hlub
  · simpa only [Metric.toForwardZeroDist_ofForwardZeroDist, Set.mem_Ici] using hici

/-- Monotone orbital fixed-point existence characterization on a chain-complete $T_0$-quasi-metric
space with respect to the specialization partial order. -/
theorem monotdcpoCC_iff {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    [Order.IsSeqChainComplete (Metric.ForwardZeroDist d)] {f : X → X}
    (hf : Monotone fun p : Metric.ForwardZeroDist d ↦
      Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p))) :
    (Function.fixedPoints f).Nonempty ↔
      ∃ x₀ : X,
        Metric.toForwardZeroDist d x₀ ≤ Metric.toForwardZeroDist d (f x₀) ∧
          IsOrbitallyOrderContinuousAt
            (fun p : Metric.ForwardZeroDist d ↦
              Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
            (Metric.toForwardZeroDist d x₀) := by
  rw [← nonempty_fixedPoints_fwdMap_iff d f, monotdcpo_iff hf]
  constructor
  · rintro ⟨p₀, hp₀, horb⟩
    set x₀ := Metric.ofForwardZeroDist d p₀
    have hp₀_eq : Metric.toForwardZeroDist d x₀ = p₀ :=
      Metric.toForwardZeroDist_ofForwardZeroDist d p₀
    rw [← hp₀_eq] at hp₀ horb
    refine ⟨x₀, ?_, horb⟩
    simpa only [fwdMap, Metric.ofForwardZeroDist_toForwardZeroDist] using hp₀
  · rintro ⟨x₀, hx₀, horb⟩
    refine ⟨Metric.toForwardZeroDist d x₀, ?_, horb⟩
    simpa only [fwdMap, Metric.ofForwardZeroDist_toForwardZeroDist] using hx₀

/-- Monotone orbital Kleene fixed-point theorem on a chain-complete $T_0$-quasi-metric space:
starting from a specialization pre-fixed point `x₀`, the orbit supremum `xStar` is a fixed
point above `x₀`, lies below every pre-fixed point above `x₀`, and is the least fixed point in
`Set.Ici (Metric.toForwardZeroDist d x₀)`. -/
theorem monotdcpoCC_witness {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    [Order.IsSeqChainComplete (Metric.ForwardZeroDist d)] {f : X → X}
    (hf : Monotone fun p : Metric.ForwardZeroDist d ↦
      Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
    {x₀ : X} (hx₀ : Metric.toForwardZeroDist d x₀ ≤ Metric.toForwardZeroDist d (f x₀))
    (horb : IsOrbitallyOrderContinuousAt
      (fun p : Metric.ForwardZeroDist d ↦
        Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
      (Metric.toForwardZeroDist d x₀)) :
    ∃ xStar ∈ Function.fixedPoints f,
      IsLUB (Set.range fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀))
        (Metric.toForwardZeroDist d xStar) ∧
      Metric.toForwardZeroDist d xStar ∈ Set.Ici (Metric.toForwardZeroDist d x₀) ∧
      (∀ y₀ : X,
        Metric.toForwardZeroDist d x₀ ≤ Metric.toForwardZeroDist d y₀ →
        Metric.toForwardZeroDist d (f y₀) ≤ Metric.toForwardZeroDist d y₀ →
        Metric.toForwardZeroDist d xStar ∈ Set.Iic (Metric.toForwardZeroDist d y₀)) ∧
      IsLeast
        (Function.fixedPoints
          (fun p : Metric.ForwardZeroDist d ↦
            Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p))) ∩
          Set.Ici (Metric.toForwardZeroDist d x₀))
        (Metric.toForwardZeroDist d xStar) := by
  have hx₀' : Metric.toForwardZeroDist d x₀ ≤ fwdMap d f (Metric.toForwardZeroDist d x₀) := by
    simpa only [fwdMap, Metric.ofForwardZeroDist_toForwardZeroDist] using hx₀
  obtain ⟨pStar, hpStar, hlub, hici, hpref, hleast⟩ := monotdcpo_witness hf hx₀' horb
  have hiter :
      (fun n : ℕ ↦ (fwdMap d f)^[n] (Metric.toForwardZeroDist d x₀)) =
        fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀) :=
    funext fun n ↦ fwdMap_iterate d f n x₀
  refine ⟨Metric.ofForwardZeroDist d pStar, (mem_fixedPoints_fwdMap_iff d f _).mp ?_,
    ?_, ?_, fun y₀ hxy hy ↦ ?_, ?_⟩
  · simpa only [Metric.toForwardZeroDist_ofForwardZeroDist] using hpStar
  · simpa only [Metric.toForwardZeroDist_ofForwardZeroDist, hiter] using hlub
  · simpa only [Metric.toForwardZeroDist_ofForwardZeroDist, Set.mem_Ici] using hici
  · have hy' : fwdMap d f (Metric.toForwardZeroDist d y₀) ≤ Metric.toForwardZeroDist d y₀ := by
      simpa only [fwdMap, Metric.ofForwardZeroDist_toForwardZeroDist] using hy
    simpa only [Metric.toForwardZeroDist_ofForwardZeroDist, Set.mem_Iic] using
      hpref (Metric.toForwardZeroDist d y₀) hxy hy'
  · simpa only [Metric.toForwardZeroDist_ofForwardZeroDist] using hleast

end ChainCompleteQuasiMetric

/-! ### Limit-as-Supremum and Completeness Bridges -/

section CompletenessBridges

/-- In a $T_0$-quasi-metric space, the $\tau(d^s)$-limit of a specialization-increasing sequence
is its least upper bound in `Metric.ForwardZeroDist d`. -/
theorem lemma_least {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d] {x : X} {u : ℕ → X}
    (hmono : Monotone fun n ↦ Metric.toForwardZeroDist d (u n))
    (htend : Filter.Tendsto u Filter.atTop
      (@nhds X (Metric.weakMetricTopology (Metric.symmetrizeDist d)) x)) :
    IsLUB (Set.range fun n ↦ Metric.toForwardZeroDist d (u n)) (Metric.toForwardZeroDist d x) :=
  Metric.isLUB_of_tendsto_symmetrizeDist_of_monotone hmono htend

/-- Every left Smyth complete $T_0$-quasi-metric space is specialization chain-complete. -/
theorem prop_completeness_leftSmyth {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    (h : Metric.IsLeftSmythComplete d) : Metric.IsSpecChainComplete d :=
  h.isSpecChainComplete

/-- If `QuasiUniformity.dualPremetric d` is right Smyth complete, then $d$ is specialization
chain-complete. -/
theorem prop_completeness_rightSmyth_dual {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    (h : Metric.IsRightSmythComplete (QuasiUniformity.dualPremetric d)) :
    Metric.IsSpecChainComplete d :=
  h.dual_isSpecChainComplete

/-- Every weightable, bicomplete $T_0$-quasi-metric space is specialization chain-complete. -/
theorem prop_completeness_weightable_bicomplete {X : Type*} {d : X → X → ℝ}
    [Metric.IsT0QuasiMetric d] (hw : Metric.IsWeightable d) (hbi : Metric.IsBicomplete d) :
    Metric.IsSpecChainComplete d :=
  hw.isSpecChainComplete_of_isBicomplete hbi

/-- Every $T_0$-quasi-metric space that is left Smyth complete, has right Smyth complete dual, or
is weightable and bicomplete is specialization chain-complete. -/
theorem prop_completeness {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    (h : Metric.IsLeftSmythComplete d ∨
      Metric.IsRightSmythComplete (QuasiUniformity.dualPremetric d) ∨
      (Metric.IsWeightable d ∧ Metric.IsBicomplete d)) :
    Metric.IsSpecChainComplete d := by
  rcases h with hleft | hright | ⟨hw, hbi⟩
  · exact prop_completeness_leftSmyth hleft
  · exact prop_completeness_rightSmyth_dual hright
  · exact prop_completeness_weightable_bicomplete hw hbi

/-- Every specialization chain-complete $T_0$-quasi-metric space has a sequentially chain-complete
specialization partial order `Metric.ForwardZeroDist d`. -/
theorem prop_usefullemma {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    [Metric.IsSpecChainComplete d] : Order.IsSeqChainComplete (Metric.ForwardZeroDist d) :=
  ⟨fun _ hu ↦ Metric.IsSpecChainComplete.exists_isLUB_of_monotone hu⟩

end CompletenessBridges

/-! ### Orbital Fixed-Point Corollaries for $\preceq_d$-Complete and Smyth-Complete Spaces -/

section SpecAndSmythCorollaries

/-- Orbital fixed-point existence characterization on a specialization chain-complete
$T_0$-quasi-metric space. -/
theorem cor_apply1_iff {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    [Metric.IsSpecChainComplete d] (f : X → X) :
    (Function.fixedPoints f).Nonempty ↔
      ∃ x₀ : X,
        Monotone (fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀)) ∧
          IsOrbitallyOrderContinuousAt
            (fun p : Metric.ForwardZeroDist d ↦
              Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
            (Metric.toForwardZeroDist d x₀) := by
  have : Order.IsSeqChainComplete (Metric.ForwardZeroDist d) := prop_usefullemma
  exact orbdcopCC_iff f

/-- Witness form of orbital fixed-point existence on a specialization chain-complete
$T_0$-quasi-metric space. -/
theorem cor_apply1_witness {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    [Metric.IsSpecChainComplete d] {f : X → X} {x₀ : X}
    (hmono : Monotone fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀))
    (horb : IsOrbitallyOrderContinuousAt
      (fun p : Metric.ForwardZeroDist d ↦
        Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
      (Metric.toForwardZeroDist d x₀)) :
    ∃ xStar ∈ Function.fixedPoints f,
      IsLUB (Set.range fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀))
        (Metric.toForwardZeroDist d xStar) ∧
      Metric.toForwardZeroDist d xStar ∈ Set.Ici (Metric.toForwardZeroDist d x₀) := by
  have : Order.IsSeqChainComplete (Metric.ForwardZeroDist d) := prop_usefullemma
  exact orbdcopCC_witness hmono horb

/-- Orbital fixed-point existence characterization under left Smyth completeness, right Smyth
completeness of the dual, or weightable bicompleteness. -/
theorem cor_completeness1_iff {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    (h : Metric.IsLeftSmythComplete d ∨
      Metric.IsRightSmythComplete (QuasiUniformity.dualPremetric d) ∨
      (Metric.IsWeightable d ∧ Metric.IsBicomplete d))
    (f : X → X) :
    (Function.fixedPoints f).Nonempty ↔
      ∃ x₀ : X,
        Monotone (fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀)) ∧
          IsOrbitallyOrderContinuousAt
            (fun p : Metric.ForwardZeroDist d ↦
              Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
            (Metric.toForwardZeroDist d x₀) := by
  have : Metric.IsSpecChainComplete d := prop_completeness h
  exact cor_apply1_iff f

/-- Witness form of orbital fixed-point existence under left Smyth completeness, right Smyth
completeness of the dual, or weightable bicompleteness. -/
theorem cor_completeness1_witness {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    (h : Metric.IsLeftSmythComplete d ∨
      Metric.IsRightSmythComplete (QuasiUniformity.dualPremetric d) ∨
      (Metric.IsWeightable d ∧ Metric.IsBicomplete d))
    {f : X → X} {x₀ : X}
    (hmono : Monotone fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀))
    (horb : IsOrbitallyOrderContinuousAt
      (fun p : Metric.ForwardZeroDist d ↦
        Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
      (Metric.toForwardZeroDist d x₀)) :
    ∃ xStar ∈ Function.fixedPoints f,
      IsLUB (Set.range fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀))
        (Metric.toForwardZeroDist d xStar) ∧
      Metric.toForwardZeroDist d xStar ∈ Set.Ici (Metric.toForwardZeroDist d x₀) := by
  have : Metric.IsSpecChainComplete d := prop_completeness h
  exact cor_apply1_witness hmono horb

/-- Monotone orbital fixed-point existence characterization on a specialization chain-complete
$T_0$-quasi-metric space. -/
theorem cor_apply2_iff {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    [Metric.IsSpecChainComplete d] {f : X → X}
    (hf : Monotone fun p : Metric.ForwardZeroDist d ↦
      Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p))) :
    (Function.fixedPoints f).Nonempty ↔
      ∃ x₀ : X,
        Metric.toForwardZeroDist d x₀ ≤ Metric.toForwardZeroDist d (f x₀) ∧
          IsOrbitallyOrderContinuousAt
            (fun p : Metric.ForwardZeroDist d ↦
              Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
            (Metric.toForwardZeroDist d x₀) := by
  have : Order.IsSeqChainComplete (Metric.ForwardZeroDist d) := prop_usefullemma
  exact monotdcpoCC_iff hf

/-- Monotone orbital Kleene fixed-point theorem on a specialization chain-complete
$T_0$-quasi-metric space. -/
theorem cor_apply2_witness {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    [Metric.IsSpecChainComplete d] {f : X → X}
    (hf : Monotone fun p : Metric.ForwardZeroDist d ↦
      Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
    {x₀ : X} (hx₀ : Metric.toForwardZeroDist d x₀ ≤ Metric.toForwardZeroDist d (f x₀))
    (horb : IsOrbitallyOrderContinuousAt
      (fun p : Metric.ForwardZeroDist d ↦
        Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
      (Metric.toForwardZeroDist d x₀)) :
    ∃ xStar ∈ Function.fixedPoints f,
      IsLUB (Set.range fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀))
        (Metric.toForwardZeroDist d xStar) ∧
      Metric.toForwardZeroDist d xStar ∈ Set.Ici (Metric.toForwardZeroDist d x₀) ∧
      (∀ y₀ : X,
        Metric.toForwardZeroDist d x₀ ≤ Metric.toForwardZeroDist d y₀ →
        Metric.toForwardZeroDist d (f y₀) ≤ Metric.toForwardZeroDist d y₀ →
        Metric.toForwardZeroDist d xStar ∈ Set.Iic (Metric.toForwardZeroDist d y₀)) ∧
      IsLeast
        (Function.fixedPoints
          (fun p : Metric.ForwardZeroDist d ↦
            Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p))) ∩
          Set.Ici (Metric.toForwardZeroDist d x₀))
        (Metric.toForwardZeroDist d xStar) := by
  have : Order.IsSeqChainComplete (Metric.ForwardZeroDist d) := prop_usefullemma
  exact monotdcpoCC_witness hf hx₀ horb

/-- Monotone orbital fixed-point existence characterization under left Smyth completeness, right
Smyth completeness of the dual, or weightable bicompleteness. -/
theorem cor_completeness2_iff {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    (h : Metric.IsLeftSmythComplete d ∨
      Metric.IsRightSmythComplete (QuasiUniformity.dualPremetric d) ∨
      (Metric.IsWeightable d ∧ Metric.IsBicomplete d))
    {f : X → X}
    (hf : Monotone fun p : Metric.ForwardZeroDist d ↦
      Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p))) :
    (Function.fixedPoints f).Nonempty ↔
      ∃ x₀ : X,
        Metric.toForwardZeroDist d x₀ ≤ Metric.toForwardZeroDist d (f x₀) ∧
          IsOrbitallyOrderContinuousAt
            (fun p : Metric.ForwardZeroDist d ↦
              Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
            (Metric.toForwardZeroDist d x₀) := by
  have : Metric.IsSpecChainComplete d := prop_completeness h
  exact cor_apply2_iff hf

/-- Monotone orbital Kleene fixed-point theorem under left Smyth completeness, right Smyth
completeness of the dual, or weightable bicompleteness. -/
theorem cor_completeness2_witness {X : Type*} {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    (h : Metric.IsLeftSmythComplete d ∨
      Metric.IsRightSmythComplete (QuasiUniformity.dualPremetric d) ∨
      (Metric.IsWeightable d ∧ Metric.IsBicomplete d))
    {f : X → X}
    (hf : Monotone fun p : Metric.ForwardZeroDist d ↦
      Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
    {x₀ : X} (hx₀ : Metric.toForwardZeroDist d x₀ ≤ Metric.toForwardZeroDist d (f x₀))
    (horb : IsOrbitallyOrderContinuousAt
      (fun p : Metric.ForwardZeroDist d ↦
        Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p)))
      (Metric.toForwardZeroDist d x₀)) :
    ∃ xStar ∈ Function.fixedPoints f,
      IsLUB (Set.range fun n : ℕ ↦ Metric.toForwardZeroDist d (f^[n] x₀))
        (Metric.toForwardZeroDist d xStar) ∧
      Metric.toForwardZeroDist d xStar ∈ Set.Ici (Metric.toForwardZeroDist d x₀) ∧
      (∀ y₀ : X,
        Metric.toForwardZeroDist d x₀ ≤ Metric.toForwardZeroDist d y₀ →
        Metric.toForwardZeroDist d (f y₀) ≤ Metric.toForwardZeroDist d y₀ →
        Metric.toForwardZeroDist d xStar ∈ Set.Iic (Metric.toForwardZeroDist d y₀)) ∧
      IsLeast
        (Function.fixedPoints
          (fun p : Metric.ForwardZeroDist d ↦
            Metric.toForwardZeroDist d (f (Metric.ofForwardZeroDist d p))) ∩
          Set.Ici (Metric.toForwardZeroDist d x₀))
        (Metric.toForwardZeroDist d xStar) := by
  have : Metric.IsSpecChainComplete d := prop_completeness h
  exact cor_apply2_witness hf hx₀ horb

end SpecAndSmythCorollaries

/-! ### Non-Vacuity Benchmark on $[0, \infty)$ -/

section NonVacuityBenchmark

/-- Self-map $x \mapsto (x + 1) / 2$ on $[0, \infty)$. -/
noncomputable def iciHalfMap (x : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨((x : ℝ) + 1) / 2, div_nonneg (add_nonneg x.2 zero_le_one) zero_le_two⟩

/-- Coercion of `iciHalfMap x` to `ℝ`. -/
@[simp]
theorem iciHalfMap_coe (x : Set.Ici (0 : ℝ)) :
    (iciHalfMap x : ℝ) = ((x : ℝ) + 1) / 2 := rfl

private lemma iciForwardZeroDist_le_iff (x y : Set.Ici (0 : ℝ)) :
    Metric.toForwardZeroDist
        (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) x ≤
      Metric.toForwardZeroDist
        (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) y ↔
      (y : ℝ) ≤ (x : ℝ) := by
  rw [Metric.toForwardZeroDist_le_iff, Metric.restrictQuasiMetric_apply,
    Metric.upperQuasiMetric_apply]
  exact ⟨fun h ↦ sub_nonpos.mp ((le_max_left ((y : ℝ) - (x : ℝ)) 0).trans_eq h),
    fun h ↦ max_eq_right (sub_nonpos.mpr h)⟩

private lemma coe_iterate_iciHalfMap_two (n : ℕ) :
    (iciHalfMap^[n] ⟨2, by norm_num⟩ : ℝ) = 1 + 1 / (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply', iciHalfMap_coe, ih]
    ring

private lemma nat_add_one_le_two_pow_qm (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  exact_mod_cast Nat.succ_le_of_lt hlt

private lemma isLUB_shift_iterate_iciHalfMap_two (k : ℕ) :
    IsLUB
      (Set.range fun n : ℕ ↦
        Metric.toForwardZeroDist
          (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
          (iciHalfMap^[n + k] ⟨2, by norm_num⟩))
      (Metric.toForwardZeroDist
        (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
        ⟨1, by norm_num⟩) := by
  let d := Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))
  change IsLUB
    (Set.range fun n : ℕ ↦ Metric.toForwardZeroDist d (iciHalfMap^[n + k] ⟨2, by norm_num⟩))
    (Metric.toForwardZeroDist d ⟨1, by norm_num⟩)
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [iciForwardZeroDist_le_iff, coe_iterate_iciHalfMap_two]
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + k) := by positivity
    have hle : (1 : ℝ) ≤ 1 + 1 / (2 : ℝ) ^ (n + k) := by linarith
    exact hle
  · rw [← Metric.toForwardZeroDist_ofForwardZeroDist d b, iciForwardZeroDist_le_iff]
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hpow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + k) :=
      (nat_add_one_le_two_pow_qm n).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n k))
    have hdiv : 1 / (2 : ℝ) ^ (n + k) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hpow
    have hmem :
        Metric.toForwardZeroDist d (iciHalfMap^[n + k] ⟨2, by norm_num⟩) ≤
          Metric.toForwardZeroDist d (Metric.ofForwardZeroDist d b) := by
      simpa only [Metric.toForwardZeroDist_ofForwardZeroDist] using hb ⟨n, rfl⟩
    rw [iciForwardZeroDist_le_iff, coe_iterate_iciHalfMap_two] at hmem
    linarith

/-- The carrier $[0, \infty)$ of the restricted upper quasi-metric is nontrivial. -/
theorem iciUpperQuasiMetric_nontrivial : Nontrivial (Set.Ici (0 : ℝ)) :=
  ⟨⟨⟨0, le_rfl⟩, ⟨1, zero_le_one⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩

/-- The restricted upper quasi-metric on $[0, \infty)$ is genuinely asymmetric. -/
theorem iciUpperQuasiMetric_not_isSymmetricPremetric :
    ¬ QuasiUniformity.IsSymmetricPremetric
        (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) := by
  intro h
  have hsymm := h.symm ⟨0, le_rfl⟩ ⟨1, zero_le_one⟩
  simp only [Metric.restrictQuasiMetric_apply, Metric.upperQuasiMetric_apply] at hsymm
  norm_num at hsymm

/-- The restricted upper quasi-metric on $[0, \infty)$ is not a weak ($T_1$) metric. -/
theorem iciUpperQuasiMetric_not_isWeakMetric :
    ¬ Metric.IsWeakMetric
        (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) := by
  intro h
  have hzero :
      Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))
        ⟨1, zero_le_one⟩ ⟨0, le_rfl⟩ = 0 := by
    simp only [Metric.restrictQuasiMetric_apply, Metric.upperQuasiMetric_apply]
    norm_num
  exact one_ne_zero (congrArg Subtype.val (h.eq_of_eq_zero hzero))

/-- `iciHalfMap` is monotone with respect to the specialization partial order of the restricted
upper quasi-metric on $[0, \infty)$. -/
theorem iciHalfMap_monotone_forwardZeroDist :
    Monotone fun p : Metric.ForwardZeroDist
        (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) ↦
      Metric.toForwardZeroDist
        (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
        (iciHalfMap (Metric.ofForwardZeroDist
          (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) p)) := by
  let d := Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))
  intro p q hpq
  rw [← Metric.toForwardZeroDist_ofForwardZeroDist d p,
    ← Metric.toForwardZeroDist_ofForwardZeroDist d q, iciForwardZeroDist_le_iff] at hpq
  rw [iciForwardZeroDist_le_iff, iciHalfMap_coe, iciHalfMap_coe]
  linarith

/-- At $x_0 = 2 \in [0, \infty)$, `2 ≤ iciHalfMap 2` in the specialization partial order. -/
theorem iciHalfMap_two_le_apply :
    Metric.toForwardZeroDist
        (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
        ⟨2, by norm_num⟩ ≤
      Metric.toForwardZeroDist
        (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
        (iciHalfMap ⟨2, by norm_num⟩) := by
  rw [iciForwardZeroDist_le_iff, iciHalfMap_coe]
  norm_num

/-- `iciHalfMap` is orbitally order continuous at $x_0 = 2 \in [0, \infty)$ in the specialization
partial order. -/
theorem iciHalfMap_isOrbitallyOrderContinuousAt_two :
    IsOrbitallyOrderContinuousAt
      (fun p : Metric.ForwardZeroDist
          (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) ↦
        Metric.toForwardZeroDist
          (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
          (iciHalfMap (Metric.ofForwardZeroDist
            (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) p)))
      (Metric.toForwardZeroDist
        (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
        ⟨2, by norm_num⟩) := by
  let d := Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))
  intro u hu
  have hiter0 :
      (fun n : ℕ ↦ (fwdMap d iciHalfMap)^[n] (Metric.toForwardZeroDist d ⟨2, by norm_num⟩)) =
        fun n : ℕ ↦ Metric.toForwardZeroDist d (iciHalfMap^[n] ⟨2, by norm_num⟩) :=
    funext fun n ↦ fwdMap_iterate d iciHalfMap n ⟨2, by norm_num⟩
  have hiter1 :
      (fun n : ℕ ↦
        (fwdMap d iciHalfMap)^[n + 1] (Metric.toForwardZeroDist d ⟨2, by norm_num⟩)) =
        fun n : ℕ ↦ Metric.toForwardZeroDist d (iciHalfMap^[n + 1] ⟨2, by norm_num⟩) :=
    funext fun n ↦ fwdMap_iterate d iciHalfMap (n + 1) ⟨2, by norm_num⟩
  change IsLUB
    (Set.range fun n : ℕ ↦ (fwdMap d iciHalfMap)^[n] (Metric.toForwardZeroDist d ⟨2, by norm_num⟩))
    u at hu
  rw [hiter0] at hu
  have hu_eq : u = Metric.toForwardZeroDist d ⟨1, by norm_num⟩ :=
    hu.unique (isLUB_shift_iterate_iciHalfMap_two 0)
  change IsLUB
    (Set.range fun n : ℕ ↦
      (fwdMap d iciHalfMap)^[n + 1] (Metric.toForwardZeroDist d ⟨2, by norm_num⟩))
    (fwdMap d iciHalfMap u)
  rw [hiter1]
  have hmap_eq : fwdMap d iciHalfMap u = Metric.toForwardZeroDist d ⟨1, by norm_num⟩ := by
    rw [hu_eq, fwdMap, Metric.ofForwardZeroDist_toForwardZeroDist]
    congr 1
    ext
    rw [iciHalfMap_coe]
    norm_num
  rw [hmap_eq]
  exact isLUB_shift_iterate_iciHalfMap_two 1

/-- Non-vacuity benchmark: all hypotheses of `cor_completeness2_witness` hold jointly on the
nontrivial, genuinely asymmetric $T_0$-quasi-metric space
`([0, ∞), restrictQuasiMetric upperQuasiMetric [0, ∞))` for `iciHalfMap` at $x_0 = 2$, yielding
the orbit-supremum fixed point $x^\star = 1$. -/
theorem iciHalfMap_cor_completeness2_benchmark :
    ∃ xStar ∈ Function.fixedPoints iciHalfMap,
      IsLUB
        (Set.range fun n : ℕ ↦
          Metric.toForwardZeroDist
            (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
            (iciHalfMap^[n] ⟨2, by norm_num⟩))
        (Metric.toForwardZeroDist
          (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) xStar) ∧
      Metric.toForwardZeroDist
          (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) xStar ∈
        Set.Ici (Metric.toForwardZeroDist
          (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
          ⟨2, by norm_num⟩) ∧
      (∀ y₀ : Set.Ici (0 : ℝ),
        Metric.toForwardZeroDist
            (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
            ⟨2, by norm_num⟩ ≤
          Metric.toForwardZeroDist
            (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) y₀ →
        Metric.toForwardZeroDist
            (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
            (iciHalfMap y₀) ≤
          Metric.toForwardZeroDist
            (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) y₀ →
        Metric.toForwardZeroDist
            (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) xStar ∈
          Set.Iic (Metric.toForwardZeroDist
            (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) y₀)) ∧
      IsLeast
        (Function.fixedPoints
          (fun p : Metric.ForwardZeroDist
              (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) ↦
            Metric.toForwardZeroDist
              (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
              (iciHalfMap (Metric.ofForwardZeroDist
                (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) p))) ∩
          Set.Ici (Metric.toForwardZeroDist
            (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
            ⟨2, by norm_num⟩))
        (Metric.toForwardZeroDist
          (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))) xStar) :=
  cor_completeness2_witness
    (Or.inl Metric.isLeftSmythComplete_restrict_upperQuasiMetric_Ici)
    iciHalfMap_monotone_forwardZeroDist
    iciHalfMap_two_le_apply
    iciHalfMap_isOrbitallyOrderContinuousAt_two

/-- The fixed point produced by `iciHalfMap_cor_completeness2_benchmark` is $x^\star = 1$. -/
theorem iciHalfMap_fixedPoint_eq_one :
    (⟨1, by norm_num⟩ : Set.Ici (0 : ℝ)) ∈ Function.fixedPoints iciHalfMap ∧
      IsLUB
        (Set.range fun n : ℕ ↦
          Metric.toForwardZeroDist
            (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
            (iciHalfMap^[n] ⟨2, by norm_num⟩))
        (Metric.toForwardZeroDist
          (Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ)))
          ⟨1, by norm_num⟩) := by
  let d := Metric.restrictQuasiMetric Metric.upperQuasiMetric (Set.Ici (0 : ℝ))
  obtain ⟨xStar, hxStar, hlub, _, _, _⟩ := iciHalfMap_cor_completeness2_benchmark
  have hx_eq : xStar = ⟨1, by norm_num⟩ :=
    (Metric.toForwardZeroDist d).injective
      (hlub.unique (isLUB_shift_iterate_iciHalfMap_two 0))
  exact ⟨hx_eq ▸ hxStar, hx_eq ▸ hlub⟩

end NonVacuityBenchmark

end Papers.arxiv_2401_13400
