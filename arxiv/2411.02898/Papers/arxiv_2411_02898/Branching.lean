module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import PaperLib.Probability.GeneratingFunction.Multivariate
public import PaperLib.Probability.ProbabilityMassFunction.GeneratingFunction.OffspringFixedPoint
public import PaperLib.Probability.ProbabilityMassFunction.Subdistribution
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Combinatorics.SimpleGraph.Paths
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Multi-Type Galton–Watson Branching Processes and Extinction Thresholds

Formalization of multi-type Galton–Watson branching processes, probability generating functions,
Harris's supercritical extinction theorem, Poisson specialization, and critical continuity of the
Poisson survival probability as the scaling parameter approaches the inverse Perron root from above.

## Main declarations

* `piPMF`, `sumIidPMF`, `stepPMF`, `genPMF`, `extinctionProbBy`: product PMF, i.i.d. sums,
  branching transitions, $t$-step laws, and finite-horizon extinction probabilities.
* `branchingKernel`, `branchingProcessLaw`: canonical Markov chain witness on path space.
* `pmfPGF`, `pgf`, `pgfIter`, `extinctionProb`: multivariate PGF, iteration identity, and least
  fixed-point characterization.
* `hasFiniteMeans`, `IsPositivelyRegular`, `IsNonSingular`, `thm_mbp`: mean matrix, positive
  regularity, non-singularity, sublinearization, and supercritical extinction theorem.
* `poissonOffspring`, `cor_mbp`, `poissonExtinctionProb`,
  `tendsto_poissonExtinctionProb_nhdsGT_of_vecMul`,
  `tendsto_poissonExtinctionProb_nhdsGT_of_isIrreducible`: Poisson branching specialization,
  critical continuity from above at $1 / \mu$, and `Fin 2` witnesses.

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898`):
* `\label{sec: mbp}`: `stepPMF`, `stepPMF_eq_sum_iid`, `genPMF`, `branchingProcessLaw`, `pgf`,
  `pgfIter`, `extinctionProbBy`, `extinctionProb`.
* `\label{thm: mbp}`: `hasFiniteMeans`, `IsPositivelyRegular`, `IsNonSingular`,
  `perronRoot_pos_of_isPositivelyRegular`, `thm_mbp`.
* `\label{def: associated bp}` and `\label{cor: mbp}`: `poissonOffspring`,
  `pgf_poissonOffspring`, `hasFiniteMeans_poissonOffspring`, `cor_mbp`.
* `\label{bollobas thm}`: `tendsto_poissonExtinctionProb_nhdsGT_of_vecMul`,
  `tendsto_poissonExtinctionProb_nhdsGT_of_isIrreducible`.

## Formalization Notes

None for the branching-process results formalized in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2411_02898

private lemma tendsto_finset_prod' {ι α : Type*} {L : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (l : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) L (𝓝 (l i))) :
    Tendsto (fun x : α ↦ ∏ i ∈ s, f i x) L (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum' {ι α : Type*} {L : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (l : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) L (𝓝 (l i))) :
    Tendsto (fun x : α ↦ ∑ i ∈ s, f i x) L (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Product PMFs, i.i.d. sums, and multi-type branching transitions -/

section Transitions

/-- Dependent finite-product PMF on `∀ k : Fin m, β k` from independent coordinate laws `p`
(reusing `PMF.pi`). -/
noncomputable abbrev piPMF {m : ℕ} {β : Fin m → Type*} (p : ∀ k : Fin m, PMF (β k)) :
    PMF (∀ k : Fin m, β k) :=
  PMF.pi p

/-- Pointwise evaluation formula for `piPMF`. -/
@[simp, grind =] theorem piPMF_apply {m : ℕ} {β : Fin m → Type*} (p : ∀ k : Fin m, PMF (β k))
    (f : ∀ k : Fin m, β k) : piPMF p f = ∏ i : Fin m, p i (f i) :=
  PMF.pi_apply p f

/-- Zero-dimensional product PMF is the point mass at `isEmptyElim`. -/
theorem piPMF_zero {β : Fin 0 → Type*} (p : ∀ k : Fin 0, PMF (β k)) :
    piPMF p = PMF.pure isEmptyElim := by
  ext f; have hf : f = isEmptyElim := Subsingleton.elim _ _; subst hf; simp

/-- Successor recurrence for `piPMF`. -/
theorem piPMF_succ {m : ℕ} {β : Fin (m + 1) → Type*} (p : ∀ k : Fin (m + 1), PMF (β k)) :
    piPMF p = (p 0).bind fun hd ↦ (piPMF (fun k ↦ p k.succ)).map (Fin.cons hd) := by
  classical
  ext f
  rw [piPMF_apply, PMF.bind_apply]
  have hsplit : ∀ hd, ((piPMF (fun k ↦ p k.succ)).map (Fin.cons hd)) f =
      if hd = f 0 then piPMF (fun k ↦ p k.succ) (Fin.tail f) else 0 := fun hd ↦ by
    rw [PMF.map_apply]
    by_cases hhd : hd = f 0
    · subst hhd; simp only [↓reduceIte]; rw [tsum_eq_single (Fin.tail f)]
      · split_ifs with heq
        · rfl
        · exact absurd (Fin.cons_self_tail f).symm heq
      · intro tl htl; split_ifs with heq
        · exact False.elim (htl (by
            simpa only [Fin.tail_cons] using (congrArg Fin.tail heq).symm))
        · rfl
    · simp only [hhd, ↓reduceIte]; refine tsum_eq_zero_iff.mpr fun tl ↦ ?_; split_ifs with heq
      · exact False.elim (hhd (by
          simpa only [Fin.cons_zero] using (congrArg (fun g ↦ g 0) heq).symm))
      · rfl
  simp_rw [hsplit]; rw [tsum_eq_single (f 0)]
  · simp only [↓reduceIte, piPMF_apply (fun k ↦ p k.succ) (Fin.tail f), Fin.prod_univ_succ]; rfl
  · intro hd hhd; simp [hhd]

/-- Naturality of `piPMF` under coordinatewise `PMF.map`. -/
theorem piPMF_map :
    ∀ {m : ℕ} {α β : Fin m → Type*} (p : ∀ k : Fin m, PMF (α k)) (g : ∀ k : Fin m, α k → β k),
      piPMF (fun k ↦ (p k).map (g k)) = (piPMF p).map (fun x k ↦ g k (x k))
  | 0, _, _, p, g => by
    rw [piPMF_zero, piPMF_zero, PMF.pure_map]; exact congrArg PMF.pure (Subsingleton.elim _ _)
  | m + 1, _, _, p, g => by
    rw [piPMF_succ, piPMF_succ, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind (p 0)) (funext fun a ↦ ?_); dsimp only [Function.comp_apply]
    rw [piPMF_map (fun k ↦ p k.succ) (fun k ↦ g k.succ), PMF.map_comp, PMF.map_comp]
    congr 1; funext x; ext k; exact Fin.cases rfl (fun _ ↦ rfl) k

/-- Projecting `piPMF p` onto coordinate `i` recovers `p i`. -/
@[simp] theorem map_eval_piPMF {α : Type*} :
    ∀ {m : ℕ} (p : Fin m → PMF α) (i : Fin m), (piPMF p).map (fun f ↦ f i) = p i
  | 0, _, i => Fin.elim0 i
  | m + 1, p, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [piPMF_succ, PMF.map_bind]
      have hconst : (fun hd ↦ ((piPMF (fun k ↦ p k.succ)).map (Fin.cons hd)).map
          (fun f : Fin (m + 1) → α ↦ f 0)) = PMF.pure := funext fun hd ↦ by
        rw [PMF.map_comp]; exact PMF.map_const _ hd
      rw [hconst, PMF.bind_pure]
    · rw [piPMF_succ, PMF.map_bind]
      have htail : ∀ hd, ((piPMF (fun k ↦ p k.succ)).map (Fin.cons hd)).map
          (fun f : Fin (m + 1) → α ↦ f j.succ) = p j.succ := fun hd ↦ by
        rw [PMF.map_comp]; exact map_eval_piPMF (fun k ↦ p k.succ) j
      simp_rw [htail, PMF.bind_const]

/-- Product of pure point masses is a pure point mass. -/
@[simp] theorem piPMF_pure {m : ℕ} {β : Fin m → Type*} (x : ∀ k : Fin m, β k) :
    piPMF (fun k ↦ PMF.pure (x k)) = PMF.pure x := by
  classical
  ext y; rw [piPMF_apply, PMF.pure_apply]
  by_cases hy : y = x
  · subst hy; simp
  · rw [ite_eq_right hy]; obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Distribution of the sum of `n` independent draws from `p : PMF α`. -/
noncomputable def sumIidPMF {α : Type*} [AddCommMonoid α] (n : ℕ) (p : PMF α) : PMF α :=
  (PMF.iidPMF n p).map (fun η ↦ ∑ i : Fin n, η i)

/-- Unfolding formula for `sumIidPMF`. -/
theorem sumIidPMF_def {α : Type*} [AddCommMonoid α] (n : ℕ) (p : PMF α) :
    sumIidPMF n p = (PMF.iidPMF n p).map (fun η ↦ ∑ i : Fin n, η i) := rfl

/-- Zero i.i.d. draws sum to `0` almost surely. -/
@[simp] theorem sumIidPMF_zero {α : Type*} [AddCommMonoid α] (p : PMF α) :
    sumIidPMF 0 p = PMF.pure 0 := by
  rw [sumIidPMF_def, PMF.iidPMF_zero, PMF.pure_map, Finset.univ_eq_empty, Finset.sum_empty]

/-- Successor convolution recurrence for `sumIidPMF`. -/
theorem sumIidPMF_succ {α : Type*} [AddCommMonoid α] (n : ℕ) (p : PMF α) :
    sumIidPMF (n + 1) p = p.bind fun hd ↦ (sumIidPMF n p).map (hd + ·) := by
  rw [sumIidPMF_def, PMF.iidPMF_succ, PMF.map_bind]
  refine congrArg (PMF.bind p) (funext fun hd ↦ ?_)
  rw [PMF.map_comp, sumIidPMF_def, PMF.map_comp]; congr 1; funext tl
  exact Fin.sum_univ_succ (Fin.cons hd tl)

/-- A single i.i.d. draw recovers `p`. -/
@[simp] theorem sumIidPMF_one {α : Type*} [AddCommMonoid α] (p : PMF α) :
    sumIidPMF 1 p = p := by
  rw [sumIidPMF_succ, sumIidPMF_zero]; simp_rw [PMF.pure_map, add_zero]; exact PMF.bind_pure p

/-- One-step transition PMF of a multi-type branching process with offspring laws `F`. -/
noncomputable def stepPMF {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (z : Fin m → ℕ) :
    PMF (Fin m → ℕ) :=
  (piPMF fun k ↦ sumIidPMF (z k) (F k)).map (fun y ↦ ∑ k : Fin m, y k)

/-- Unfolding formula for `stepPMF`. -/
theorem stepPMF_def {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (z : Fin m → ℕ) :
    stepPMF F z = (piPMF fun k ↦ sumIidPMF (z k) (F k)).map (fun y ↦ ∑ k : Fin m, y k) := rfl

/-- Representation of `stepPMF F z` as the double sum `∑_k ∑_i η_i^{(k)}` of independent
offspring vectors `η_i^{(k)} ~ F k`. -/
theorem stepPMF_eq_sum_iid {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (z : Fin m → ℕ) :
    stepPMF F z = (piPMF fun k ↦ PMF.iidPMF (z k) (F k)).map
      (fun η ↦ ∑ k : Fin m, ∑ i : Fin (z k), η k i) := by
  rw [stepPMF_def]; simp_rw [sumIidPMF_def]; rw [piPMF_map, PMF.map_comp]; rfl

/-- From the zero population state `0`, the next generation is `0` with probability `1`. -/
@[simp] theorem stepPMF_zero {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) :
    stepPMF F 0 = PMF.pure 0 := by
  rw [stepPMF_def]
  simp only [Pi.zero_apply, sumIidPMF_zero, piPMF_pure, PMF.pure_map, Finset.sum_const_zero]

/-- From a single individual of type `k`, one generation produces offspring with law `F k`. -/
@[simp] theorem stepPMF_single {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m) :
    stepPMF F (Pi.single k 1) = F k := by
  classical
  have hpi : (piPMF fun l ↦ sumIidPMF ((Pi.single k 1 : Fin m → ℕ) l) (F l)) =
      (F k).map (Pi.single k) := by
    ext y; rw [piPMF_apply, PMF.map_apply]
    by_cases hy : ∀ l, l ≠ k → y l = 0
    · have hy_eq : Pi.single k (y k) = y := by ext l; by_cases hlk : l = k <;> simp [hlk, hy l]
      rw [tsum_eq_single (y k), ite_eq_left hy_eq.symm,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      · simp only [Pi.single_eq_same, sumIidPMF_one]
        have hrest : ∏ l ∈ Finset.univ.erase k,
            sumIidPMF ((Pi.single k 1 : Fin m → ℕ) l) (F l) (y l) = 1 :=
          Finset.prod_eq_one fun l hl ↦ by
            have hne := (Finset.mem_erase.mp hl).1; simp [Pi.single_eq_of_ne hne, hy l hne]
        rw [hrest, mul_one]
      · intro a ha; rw [ite_eq_right]; intro h; exact ha (by simpa using (congrFun h k).symm)
    · push Not at hy; obtain ⟨l, hlk, hyl⟩ := hy
      have hzero : ∏ j : Fin m, sumIidPMF ((Pi.single k 1 : Fin m → ℕ) j) (F j) (y j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l) (by simp [Pi.single_eq_of_ne hlk, hyl])
      rw [hzero, eq_comm, tsum_eq_zero_iff]; intro a; rw [ite_eq_right]; intro heq
      exact hyl (by simpa [Pi.single_eq_of_ne hlk] using congrFun heq l)
  rw [stepPMF_def, hpi, PMF.map_comp]; convert PMF.map_id (F k) using 2
  ext y x; dsimp only [Function.comp_apply, id_eq]; rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro c _ hck; simp [hck]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- State distribution of the multi-type branching process at generation `t` starting from `z₀`. -/
noncomputable def genPMF {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (z₀ : Fin m → ℕ) :
    ℕ → PMF (Fin m → ℕ)
  | 0 => PMF.pure z₀
  | t + 1 => (genPMF F z₀ t).bind (stepPMF F)

/-- At generation `0`, `genPMF` is the Dirac mass at `z₀`. -/
@[simp, grind =] theorem genPMF_zero {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (z₀ : Fin m → ℕ) :
    genPMF F z₀ 0 = PMF.pure z₀ := rfl

/-- One-step recursion for `genPMF`. -/
@[simp, grind =] theorem genPMF_succ {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (z₀ : Fin m → ℕ)
    (t : ℕ) : genPMF F z₀ (t + 1) = (genPMF F z₀ t).bind (stepPMF F) := rfl

/-- Chapman–Kolmogorov composition identity for `genPMF`. -/
theorem genPMF_add_time {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (z₀ : Fin m → ℕ) (t s : ℕ) :
    genPMF F z₀ (t + s) = (genPMF F z₀ t).bind (fun z ↦ genPMF F z s) := by
  induction s with
  | zero => simp
  | succ s ih => rw [← add_assoc, genPMF_succ, ih, PMF.bind_bind]; rfl

/-- Backward one-step decomposition for `genPMF`. -/
theorem genPMF_succ_left {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (z₀ : Fin m → ℕ) (t : ℕ) :
    genPMF F z₀ (t + 1) = (stepPMF F z₀).bind (fun z ↦ genPMF F z t) := by
  rw [Nat.add_comm, genPMF_add_time, genPMF_succ, genPMF_zero, PMF.pure_bind]

/-- Starting from `0`, the branching process stays at `0` at every generation. -/
@[simp] theorem genPMF_zero_init {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (t : ℕ) :
    genPMF F 0 t = PMF.pure 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [genPMF_succ, ih, PMF.pure_bind, stepPMF_zero]

/-- Probability of extinction by generation `t` from a single individual of type `k`. -/
noncomputable def extinctionProbBy {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m)
    (t : ℕ) : ℝ := ((genPMF F (Pi.single k 1) t) 0).toReal

/-- Unfolding formula for `extinctionProbBy`. -/
theorem extinctionProbBy_def {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m) (t : ℕ) :
    extinctionProbBy F k t = ((genPMF F (Pi.single k 1) t) 0).toReal := rfl

/-- At generation `0`, the extinction probability from a single individual is `0`. -/
@[simp] theorem extinctionProbBy_zero {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m) :
    extinctionProbBy F k 0 = 0 := by
  have hne : (0 : Fin m → ℕ) ≠ Pi.single k 1 := fun h ↦ by have := congrFun h k; simp at this
  simp [extinctionProbBy_def, hne]

end Transitions

/-! ### 2. Canonical Markov-chain process on path space -/

section Process

/-- Measurable singleton witness on the discrete product space `Fin m → ℕ`. -/
theorem measurableSingletonClass_pi_nat (m : ℕ) : MeasurableSingletonClass (Fin m → ℕ) := by
  refine ⟨fun z ↦ ?_⟩
  rw [show ({z} : Set (Fin m → ℕ)) = Set.pi Set.univ fun i ↦ {z i} by ext; simp [funext_iff]]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (z i)

/-- The Markov transition kernel on `Fin m → ℕ` induced by `stepPMF F`. -/
noncomputable def branchingKernel {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) :
    Kernel (Fin m → ℕ) (Fin m → ℕ) :=
  let _ : MeasurableSingletonClass (Fin m → ℕ) := measurableSingletonClass_pi_nat m
  Kernel.ofPMF (stepPMF F)

/-- Markov-kernel instance for `branchingKernel F`. -/
instance instIsMarkovKernelBranchingKernel {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) :
    IsMarkovKernel (branchingKernel F) := by
  let _ : MeasurableSingletonClass (Fin m → ℕ) := measurableSingletonClass_pi_nat m
  rw [branchingKernel]; infer_instance

/-- Canonical Ionescu–Tulcea path law on `ℕ → (Fin m → ℕ)` started from `z₀`. -/
noncomputable def branchingProcessLaw {m : ℕ} (F : Fin m → PMF (Fin m → ℕ))
    (z₀ : Fin m → ℕ) : Measure (ℕ → (Fin m → ℕ)) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac z₀) (branchingKernel F)

/-- The canonical branching process law is a probability measure. -/
instance instIsProbabilityMeasureBranchingProcessLaw {m : ℕ}
    (F : Fin m → PMF (Fin m → ℕ)) (z₀ : Fin m → ℕ) :
    IsProbabilityMeasure (branchingProcessLaw F z₀) := by
  rw [branchingProcessLaw]; infer_instance

private lemma branchingKernel_pow_dirac {m : ℕ} (F : Fin m → PMF (Fin m → ℕ))
    (z₀ : Fin m → ℕ) (t : ℕ) :
    ((branchingKernel F ^ t) ∘ₘ Measure.dirac z₀) = (genPMF F z₀ t).toMeasure := by
  let _ : MeasurableSingletonClass (Fin m → ℕ) := measurableSingletonClass_pi_nat m
  induction t with
  | zero => rw [pow_zero, Kernel.one_def, Measure.id_comp, genPMF_zero, PMF.toMeasure_pure]
  | succ t ih =>
    conv_lhs => rw [Nat.add_comm t 1]
    rw [Kernel.pow_add, pow_one, ← Measure.comp_assoc, ih, genPMF_succ]
    exact (PMF.toMeasure_bind (genPMF F z₀ t) (stepPMF F)).symm

/-- The generation-`t` marginal of `branchingProcessLaw F z₀` equals `(genPMF F z₀ t).toMeasure`. -/
theorem branchingProcessLaw_map_eval {m : ℕ} (F : Fin m → PMF (Fin m → ℕ))
    (z₀ : Fin m → ℕ) (t : ℕ) :
    (branchingProcessLaw F z₀).map (fun ω ↦ ω t) = (genPMF F z₀ t).toMeasure := by
  rw [branchingProcessLaw, Measure.markovChainLaw_map_eval, branchingKernel_pow_dirac]

/-- At time `t`, extinction probability under `branchingProcessLaw` equals `extinctionProbBy`. -/
theorem branchingProcessLaw_real_eval_zero_eq_extinctionProbBy {m : ℕ}
    (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m) (t : ℕ) :
    (branchingProcessLaw F (Pi.single k 1)).real {ω | ω t = 0} = extinctionProbBy F k t := by
  let _ : MeasurableSingletonClass (Fin m → ℕ) := measurableSingletonClass_pi_nat m
  rw [show ({ω : ℕ → (Fin m → ℕ) | ω t = 0}) = (fun ω ↦ ω t) ⁻¹' {0} from rfl,
    Measure.real, ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton 0),
    branchingProcessLaw_map_eval,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0), extinctionProbBy_def]

/-- Almost surely under `branchingProcessLaw F z₀`, the zero state `0` is absorbing. -/
theorem ae_absorbing_zero_branchingProcessLaw {m : ℕ} (F : Fin m → PMF (Fin m → ℕ))
    (z₀ : Fin m → ℕ) :
    ∀ᵐ ω ∂(branchingProcessLaw F z₀), ∀ t, ω t = 0 → ∀ s, t ≤ s → ω s = 0 := by
  let _ : MeasurableSingletonClass (Fin m → ℕ) := measurableSingletonClass_pi_nat m
  have hstep : ∀ t, ∀ᵐ ω ∂(branchingProcessLaw F z₀), ω t = 0 → ω (t + 1) = 0 := fun t ↦ by
    have hpair : Measurable (fun ω : ℕ → (Fin m → ℕ) ↦ (ω t, ω (t + 1))) := by fun_prop
    have hs : MeasurableSet {p : (Fin m → ℕ) × (Fin m → ℕ) | p.1 = 0 → p.2 = 0} := by
      rw [show {p : (Fin m → ℕ) × (Fin m → ℕ) | p.1 = 0 → p.2 = 0} =
          (({(0 : Fin m → ℕ)}ᶜ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(0 : Fin m → ℕ)}) by
        ext ⟨a, b⟩; simp [imp_iff_not_or]]
      exact ((measurableSet_singleton _).compl.prod MeasurableSet.univ).union
        (MeasurableSet.univ.prod (measurableSet_singleton _))
    rw [← ae_map_iff hpair.aemeasurable
      (p := fun p : (Fin m → ℕ) × (Fin m → ℕ) ↦ p.1 = 0 → p.2 = 0) hs,
      branchingProcessLaw, TauCeti.Probability.markovChainLaw_map_pair_succ]
    refine (Measure.ae_compProd_iff hs).2 (ae_of_all _ fun a ↦ ?_)
    by_cases ha : a = 0
    · subst ha
      rw [show branchingKernel F 0 = Measure.dirac 0 by
        rw [branchingKernel, Kernel.ofPMF_apply, stepPMF_zero, PMF.toMeasure_pure]]
      filter_upwards [(ae_dirac_iff (measurableSet_singleton 0)).2 rfl] with b hb _; exact hb
    · exact ae_of_all _ fun b h0 ↦ absurd h0 ha
  filter_upwards [ae_all_iff.2 hstep] with ω hω t ht s hts
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts; clear hts
  induction k with
  | zero => exact ht
  | succ k ih => exact hω (t + k) ih

end Process

/-! ### 3. Multivariate PGF, iteration identity, fixed point, and minimality -/

section MultivariatePGF

/-- Multivariate probability generating function of a PMF `p` on `Fin m → ℕ`
(reusing `ProbabilityTheory.multivariatePGF`). -/
noncomputable abbrev pmfPGF {m : ℕ} (p : PMF (Fin m → ℕ)) (s : Fin m → ℝ) : ℝ :=
  ProbabilityTheory.multivariatePGF p s

/-- Unfolding formula for `pmfPGF`. -/
theorem pmfPGF_def {m : ℕ} (p : PMF (Fin m → ℕ)) (s : Fin m → ℝ) :
    pmfPGF p s = ∑' z : Fin m → ℕ, (p z).toReal * ∏ l : Fin m, (s l) ^ (z l) :=
  ProbabilityTheory.multivariatePGF_apply p s

/-- Multivariate PGF vector `G(s) = (G_1(s), ..., G_m(s))` of the offspring distributions `F`
(reusing `PaperLib.ProbabilityTheory.offspringPGFMap`). -/
noncomputable abbrev pgf {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (s : Fin m → ℝ) : Fin m → ℝ :=
  PaperLib.ProbabilityTheory.offspringPGFMap F s

/-- Unfolding formula for `pgf`. -/
theorem pgf_def {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (s : Fin m → ℝ) :
    pgf F s = fun k ↦ pmfPGF (F k) s :=
  funext fun k ↦ PaperLib.ProbabilityTheory.offspringPGFMap_apply F s k

/-- Pointwise evaluation formula for `pgf`. -/
theorem pgf_apply {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (s : Fin m → ℝ)
    (k : Fin m) : pgf F s k = pmfPGF (F k) s :=
  PaperLib.ProbabilityTheory.offspringPGFMap_apply F s k

/-- The `t`-fold functional iterate of `pgf F`. -/
noncomputable def pgfIter {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (t : ℕ) (s : Fin m → ℝ) :
    Fin m → ℝ := (pgf F)^[t] s

/-- Unfolding formula for `pgfIter`. -/
theorem pgfIter_def {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (t : ℕ) (s : Fin m → ℝ) :
    pgfIter F t s = (pgf F)^[t] s := rfl

/-- At `t = 0`, `pgfIter` is the identity. -/
@[simp, grind =] theorem pgfIter_zero {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (s : Fin m → ℝ) :
    pgfIter F 0 s = s := rfl

/-- Left-step iteration identity `pgfIter F (t + 1) s = pgfIter F t (pgf F s)`. -/
theorem pgfIter_succ {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (t : ℕ) (s : Fin m → ℝ) :
    pgfIter F (t + 1) s = pgfIter F t (pgf F s) := Function.iterate_succ_apply (pgf F) t s

/-- Right-step iteration identity `pgfIter F (t + 1) s = pgf F (pgfIter F t s)`. -/
theorem pgfIter_succ' {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (t : ℕ) (s : Fin m → ℝ) :
    pgfIter F (t + 1) s = pgf F (pgfIter F t s) := Function.iterate_succ_apply' (pgf F) t s

private lemma hasSum_toReal_pmf {α : Type*} (p : PMF α) : HasSum (fun a ↦ (p a).toReal) 1 := by
  simpa using p.hasSum_coe_one.toReal ENNReal.one_ne_top

private lemma summable_toReal_pmf {α : Type*} (p : PMF α) : Summable (fun a ↦ (p a).toReal) :=
  (hasSum_toReal_pmf p).summable

private lemma abs_prod_pow_le_one {m : ℕ} {s : Fin m → ℝ} (hs : ∀ l, |s l| ≤ 1)
    (z : Fin m → ℕ) : |∏ l : Fin m, (s l) ^ (z l)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg (s l)) (hs l)

/-- On `[-1, 1]^m`, the series defining `pmfPGF p s` is summable. -/
theorem summable_pmfPGF {m : ℕ} (p : PMF (Fin m → ℕ)) {s : Fin m → ℝ} (hs : ∀ l, |s l| ≤ 1) :
    Summable (fun z : Fin m → ℕ ↦ (p z).toReal * ∏ l : Fin m, (s l) ^ (z l)) :=
  ProbabilityTheory.summable_pmf_mul_prod_pow p hs

/-- Evaluating `pmfPGF p` at `0` yields `(p 0).toReal`. -/
theorem pmfPGF_zero {m : ℕ} (p : PMF (Fin m → ℕ)) : pmfPGF p 0 = (p 0).toReal :=
  ProbabilityTheory.multivariatePGF_zero p

/-- Evaluating `pmfPGF p` at `1` yields `1`. -/
theorem pmfPGF_one {m : ℕ} (p : PMF (Fin m → ℕ)) : pmfPGF p 1 = 1 :=
  ProbabilityTheory.multivariatePGF_one p

/-- For `s ∈ [0, 1]^m`, `pmfPGF p s ∈ [0, 1]`. -/
theorem pmfPGF_mem_Icc {m : ℕ} (p : PMF (Fin m → ℕ)) {s : Fin m → ℝ}
    (hs : ∀ l, s l ∈ Set.Icc (0 : ℝ) 1) : pmfPGF p s ∈ Set.Icc (0 : ℝ) 1 :=
  ProbabilityTheory.multivariatePGF_mem_Icc p ⟨fun l ↦ (hs l).1, fun l ↦ (hs l).2⟩

/-- For `s ∈ [0, 1]^m`, every coordinate `pgf F s k` lies in `[0, 1]`. -/
theorem pgf_mem_Icc {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) {s : Fin m → ℝ}
    (hs : ∀ l, s l ∈ Set.Icc (0 : ℝ) 1) (k : Fin m) : pgf F s k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [pgf_apply]; exact pmfPGF_mem_Icc (F k) hs

/-- For `s ∈ [0, 1]^m`, every iterate `pgfIter F t s k` lies in `[0, 1]`. -/
theorem pgfIter_mem_Icc {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (t : ℕ) {s : Fin m → ℝ}
    (hs : ∀ l, s l ∈ Set.Icc (0 : ℝ) 1) (k : Fin m) : pgfIter F t s k ∈ Set.Icc (0 : ℝ) 1 := by
  induction t generalizing k with
  | zero => exact hs k
  | succ t ih => rw [pgfIter_succ']; exact pgf_mem_Icc F ih k

/-- Coordinatewise monotonicity of `pmfPGF p` on `[0, 1]^m`. -/
theorem pmfPGF_mono {m : ℕ} (p : PMF (Fin m → ℕ)) {s₁ s₂ : Fin m → ℝ}
    (hs₁ : ∀ l, s₁ l ∈ Set.Icc (0 : ℝ) 1) (hs₂ : ∀ l, s₂ l ∈ Set.Icc (0 : ℝ) 1)
    (hle : s₁ ≤ s₂) : pmfPGF p s₁ ≤ pmfPGF p s₂ :=
  ProbabilityTheory.multivariatePGF_mono p (fun l ↦ (hs₁ l).1) hle (fun l ↦ (hs₂ l).2)

/-- Coordinatewise monotonicity of `pgf F` on `[0, 1]^m`. -/
theorem pgf_mono {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) {s₁ s₂ : Fin m → ℝ}
    (hs₁ : ∀ l, s₁ l ∈ Set.Icc (0 : ℝ) 1) (hs₂ : ∀ l, s₂ l ∈ Set.Icc (0 : ℝ) 1)
    (hle : s₁ ≤ s₂) : pgf F s₁ ≤ pgf F s₂ := fun k ↦ by
  rw [pgf_apply, pgf_apply]; exact pmfPGF_mono (F k) hs₁ hs₂ hle

/-- Coordinatewise monotonicity of `pgfIter F t` on `[0, 1]^m`. -/
theorem pgfIter_mono {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (t : ℕ) {s₁ s₂ : Fin m → ℝ}
    (hs₁ : ∀ l, s₁ l ∈ Set.Icc (0 : ℝ) 1) (hs₂ : ∀ l, s₂ l ∈ Set.Icc (0 : ℝ) 1)
    (hle : s₁ ≤ s₂) : pgfIter F t s₁ ≤ pgfIter F t s₂ := by
  induction t with
  | zero => exact hle
  | succ t ih =>
    rw [pgfIter_succ', pgfIter_succ']
    exact pgf_mono F (pgfIter_mem_Icc F t hs₁) (pgfIter_mem_Icc F t hs₂) ih

private theorem pmfPGF_bind {m : ℕ} {α : Type*} (p : PMF α) (q : α → PMF (Fin m → ℕ))
    {s : Fin m → ℝ} (hs : ∀ l, |s l| ≤ 1) :
    pmfPGF (p.bind q) s = ∑' a : α, (p a).toReal * pmfPGF (q a) s := by
  have hpair : Summable (fun b : α × (Fin m → ℕ) ↦ (p b.1).toReal * (q b.1 b.2).toReal) := by
    refine (summable_prod_of_nonneg (fun _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).mpr ⟨?_, ?_⟩
    · intro a
      exact (summable_toReal_pmf (q a)).mul_left ((p a).toReal)
    · have hinner : (fun a ↦ ∑' z : Fin m → ℕ, (p a).toReal * (q a z).toReal) =
          fun a ↦ (p a).toReal := funext fun a ↦ by
        rw [tsum_mul_left, (hasSum_toReal_pmf (q a)).tsum_eq, mul_one]
      rw [hinner]; exact summable_toReal_pmf p
  have hle : ∀ b : α × (Fin m → ℕ),
      ‖(p b.1).toReal * (q b.1 b.2).toReal * (∏ l : Fin m, (s l) ^ (b.2 l))‖ ≤
        (p b.1).toReal * (q b.1 b.2).toReal := fun b ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)]
    exact mul_le_of_le_one_right (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (abs_prod_pow_le_one hs b.2)
  have hsum : Summable (fun b : α × (Fin m → ℕ) ↦
      (p b.1).toReal * (q b.1 b.2).toReal * (∏ l : Fin m, (s l) ^ (b.2 l))) :=
    hpair.of_norm_bounded hle
  have hLHS : pmfPGF (p.bind q) s =
      ∑' z : Fin m → ℕ, ∑' a : α, (p a).toReal * (q a z).toReal * ∏ l : Fin m, (s l) ^ (z l) := by
    rw [pmfPGF_def]; refine tsum_congr fun z ↦ ?_
    have hcoeff : ((p.bind q) z).toReal = ∑' a : α, (p a).toReal * (q a z).toReal := by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun a ↦
        ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top z)]
      exact tsum_congr fun a ↦ ENNReal.toReal_mul
    rw [hcoeff, ← tsum_mul_right]
  have hrow : ∀ a : α, Summable (fun z : Fin m → ℕ ↦
      (p a).toReal * (q a z).toReal * ∏ l : Fin m, (s l) ^ (z l)) := fun a ↦ by
    simpa only [mul_assoc] using (summable_pmfPGF (q a) hs).mul_left ((p a).toReal)
  have hcol : ∀ z : Fin m → ℕ, Summable (fun a : α ↦
      (p a).toReal * (q a z).toReal * ∏ l : Fin m, (s l) ^ (z l)) := fun z ↦ by
    refine Summable.of_norm_bounded (summable_toReal_pmf p) fun a ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg]
    have hq1 : (q a z).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (q a) z)
    exact (mul_le_of_le_one_right (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (abs_prod_pow_le_one hs z)).trans (mul_le_of_le_one_right ENNReal.toReal_nonneg hq1)
  have hsum_comm : Summable (fun b : (Fin m → ℕ) × α ↦
      (p b.2).toReal * (q b.2 b.1).toReal * ∏ l : Fin m, (s l) ^ (b.1 l)) :=
    (Equiv.prodComm (Fin m → ℕ) α).summable_iff.mpr hsum
  rw [hLHS, ← hsum_comm.tsum_prod' hcol]
  rw [show (∑' p_1 : (Fin m → ℕ) × α,
      (p p_1.2).toReal * (q p_1.2 p_1.1).toReal * ∏ l : Fin m, (s l) ^ (p_1.1 l)) =
      ∑' b : α × (Fin m → ℕ),
        (p b.1).toReal * (q b.1 b.2).toReal * ∏ l : Fin m, (s l) ^ (b.2 l) from
    (Equiv.prodComm (Fin m → ℕ) α).tsum_eq (fun b : α × (Fin m → ℕ) ↦
      (p b.1).toReal * (q b.1 b.2).toReal * ∏ l : Fin m, (s l) ^ (b.2 l))]
  rw [hsum.tsum_prod' hrow]
  refine tsum_congr fun a ↦ ?_
  rw [pmfPGF_def, ← tsum_mul_left]; exact tsum_congr fun z ↦ by ring

private theorem pmfPGF_map {m : ℕ} {α : Type*} (p : PMF α) (g : α → Fin m → ℕ)
    {s : Fin m → ℝ} (hs : ∀ l, |s l| ≤ 1) :
    pmfPGF (p.map g) s = ∑' a : α, (p a).toReal * ∏ l : Fin m, (s l) ^ (g a l) := by
  rw [PMF.map, pmfPGF_bind p _ hs]
  refine tsum_congr fun a ↦ congrArg ((p a).toReal * ·) ?_
  rw [pmfPGF_def, tsum_eq_single (g a)]; · simp
  · intro z hz; simp [PMF.pure_apply_of_ne (g a) z hz]

private theorem pmfPGF_add_conv {m : ℕ} (q₁ q₂ : PMF (Fin m → ℕ)) {s : Fin m → ℝ}
    (hs : ∀ l, |s l| ≤ 1) :
    pmfPGF (q₁.bind fun x ↦ q₂.map (x + ·)) s = pmfPGF q₁ s * pmfPGF q₂ s := by
  rw [pmfPGF_bind q₁ _ hs]
  have hinner : ∀ x, pmfPGF (q₂.map (x + ·)) s = (∏ l, (s l) ^ (x l)) * pmfPGF q₂ s := fun x ↦ by
    rw [pmfPGF_map q₂ _ hs, pmfPGF_def, ← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    rw [show ∏ l : Fin m, (s l) ^ ((x + y) l) = (∏ l, (s l) ^ (x l)) * (∏ l, (s l) ^ (y l)) by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]]
    ring
  simp_rw [hinner, ← mul_assoc, tsum_mul_right, pmfPGF_def]

/-- PGF of `sumIidPMF n p` equals `(pmfPGF p s) ^ n`. -/
theorem pmfPGF_sumIidPMF {m : ℕ} (n : ℕ) (p : PMF (Fin m → ℕ)) {s : Fin m → ℝ}
    (hs : ∀ l, |s l| ≤ 1) : pmfPGF (sumIidPMF n p) s = (pmfPGF p s) ^ n := by
  induction n with
  | zero =>
    rw [sumIidPMF_zero, pow_zero, pmfPGF_def, tsum_eq_single 0]; · simp
    · intro z hz; simp [PMF.pure_apply_of_ne (0 : Fin m → ℕ) z hz]
  | succ n ih => rw [sumIidPMF_succ, pmfPGF_add_conv p (sumIidPMF n p) hs, ih, pow_succ']

private theorem pmfPGF_piPMF_sum :
    ∀ {m k : ℕ} (q : Fin k → PMF (Fin m → ℕ)) {s : Fin m → ℝ}, (∀ l, |s l| ≤ 1) →
      pmfPGF ((piPMF q).map (fun y ↦ ∑ i : Fin k, y i)) s = ∏ i : Fin k, pmfPGF (q i) s
  | m, 0, q, s, _ => by
    rw [piPMF_zero, PMF.pure_map, Finset.univ_eq_empty, Finset.sum_empty,
      Finset.prod_empty, pmfPGF_def, tsum_eq_single 0]; · simp
    · intro z hz; simp [PMF.pure_apply_of_ne (0 : Fin m → ℕ) z hz]
  | m, k + 1, q, s, hs => by
    rw [piPMF_succ, PMF.map_bind]
    have hbind : (q 0).bind (fun hd ↦ ((piPMF (fun j ↦ q j.succ)).map (Fin.cons hd)).map
        (fun y ↦ ∑ i : Fin (k + 1), y i)) =
        (q 0).bind fun hd ↦ ((piPMF (fun j ↦ q j.succ)).map (fun y ↦ ∑ i : Fin k, y i)).map
          (hd + ·) := by
      refine congrArg (PMF.bind (q 0)) (funext fun hd ↦ ?_)
      rw [PMF.map_comp, PMF.map_comp]; congr 1; funext tl; exact Fin.sum_univ_succ (Fin.cons hd tl)
    rw [hbind, pmfPGF_add_conv (q 0) _ hs, pmfPGF_piPMF_sum (fun j ↦ q j.succ) hs,
      Fin.prod_univ_succ]

/-- PGF of `stepPMF F z` equals `∏ k, (pgf F s k) ^ (z k)`. -/
theorem pmfPGF_stepPMF {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (z : Fin m → ℕ)
    {s : Fin m → ℝ} (hs : ∀ l, |s l| ≤ 1) :
    pmfPGF (stepPMF F z) s = ∏ k : Fin m, (pgf F s k) ^ (z k) := by
  rw [stepPMF_def, pmfPGF_piPMF_sum (fun k ↦ sumIidPMF (z k) (F k)) hs]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [pmfPGF_sumIidPMF (z k) (F k) hs, pgf_apply]

/-- PGF of `genPMF F z₀ t` equals `∏ k, (pgfIter F t s k) ^ (z₀ k)` for `s ∈ [0, 1]^m`. -/
theorem pmfPGF_genPMF {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (z₀ : Fin m → ℕ) (t : ℕ)
    {s : Fin m → ℝ} (hs : ∀ l, s l ∈ Set.Icc (0 : ℝ) 1) :
    pmfPGF (genPMF F z₀ t) s = ∏ k : Fin m, (pgfIter F t s k) ^ (z₀ k) := by
  induction t generalizing s with
  | zero =>
    rw [genPMF_zero, pgfIter_zero, pmfPGF_def, tsum_eq_single z₀]; · simp
    · intro z hz; simp [PMF.pure_apply_of_ne z₀ z hz]
  | succ t ih =>
    have hsabs : ∀ l, |s l| ≤ 1 := fun l ↦ abs_le.mpr ⟨by linarith [(hs l).1], (hs l).2⟩
    rw [genPMF_succ, pmfPGF_bind (genPMF F z₀ t) (stepPMF F) hsabs]
    have hstep : (∑' z : Fin m → ℕ, ((genPMF F z₀ t) z).toReal * pmfPGF (stepPMF F z) s) =
        pmfPGF (genPMF F z₀ t) (pgf F s) := by
      rw [pmfPGF_def]; exact tsum_congr fun z ↦ by rw [pmfPGF_stepPMF F z hsabs]
    rw [hstep, ih (pgf_mem_Icc F hs), pgfIter_succ]

/-- Fundamental iteration identity: `extinctionProbBy F k t = (pgf F)^[t] 0 k`. -/
theorem extinctionProbBy_eq_pgfIter_zero {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m)
    (t : ℕ) : extinctionProbBy F k t = pgfIter F t 0 k := by
  classical
  calc extinctionProbBy F k t = ((genPMF F (Pi.single k 1) t) 0).toReal := rfl
    _ = pmfPGF (genPMF F (Pi.single k 1) t) 0 := (pmfPGF_zero _).symm
    _ = ∏ l : Fin m, (pgfIter F t 0 l) ^ ((Pi.single k 1 : Fin m → ℕ) l) :=
        pmfPGF_genPMF F (Pi.single k 1) t fun _ ↦ ⟨le_rfl, zero_le_one⟩
    _ = pgfIter F t 0 k := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [Pi.single_eq_same, pow_one]
        have hrest : ∏ l ∈ Finset.univ.erase k,
            (pgfIter F t 0 l) ^ ((Pi.single k 1 : Fin m → ℕ) l) = 1 :=
          Finset.prod_eq_one fun l hl ↦ by
            rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hl).1, pow_zero]
        rw [hrest, mul_one]

/-- Every finite-horizon extinction probability lies in `[0, 1]`. -/
theorem extinctionProbBy_mem_Icc {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m)
    (t : ℕ) : extinctionProbBy F k t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [extinctionProbBy_eq_pgfIter_zero]; exact pgfIter_mem_Icc F t (fun _ ↦ ⟨le_rfl, zero_le_one⟩) k

/-- Finite-horizon extinction probabilities are monotone nondecreasing in `t`. -/
theorem monotone_extinctionProbBy {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m) :
    Monotone (extinctionProbBy F k) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [extinctionProbBy_eq_pgfIter_zero, extinctionProbBy_eq_pgfIter_zero, pgfIter_succ]
  exact pgfIter_mono F t (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (pgf_mem_Icc F (fun _ ↦ ⟨le_rfl, zero_le_one⟩))
    (fun l ↦ (pgf_mem_Icc F (fun _ ↦ ⟨le_rfl, zero_le_one⟩) l).1) k

/-- Asymptotic extinction probability starting from one type-`k` individual
(reusing `PaperLib.ProbabilityTheory.extinctionFixedPt`). -/
noncomputable abbrev extinctionProb {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m) : ℝ :=
  PaperLib.ProbabilityTheory.extinctionFixedPt F k

/-- Unfolding formula for `extinctionProb`. -/
theorem extinctionProb_def {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m) :
    extinctionProb F k = ⨆ t : ℕ, extinctionProbBy F k t := by
  change PaperLib.ProbabilityTheory.extinctionFixedPt F k = ⨆ t : ℕ, extinctionProbBy F k t
  rw [PaperLib.ProbabilityTheory.extinctionFixedPt_apply]
  simp only [iSup, extinctionProbBy_eq_pgfIter_zero, pgfIter]

private lemma bddAbove_extinctionProbBy {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m) :
    BddAbove (Set.range (extinctionProbBy F k)) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; exact (extinctionProbBy_mem_Icc F k t).2⟩

/-- Finite-horizon extinction probabilities converge to `extinctionProb F k` as `t → ∞`. -/
theorem tendsto_extinctionProbBy {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m) :
    Tendsto (extinctionProbBy F k) atTop (𝓝 (extinctionProb F k)) := by
  rw [extinctionProb_def]
  exact tendsto_atTop_ciSup (monotone_extinctionProbBy F k) (bddAbove_extinctionProbBy F k)

/-- Every asymptotic extinction probability lies in `[0, 1]`. -/
theorem extinctionProb_mem_Icc {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m) :
    extinctionProb F k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(PaperLib.ProbabilityTheory.extinctionFixedPt_mem_Icc F).1 k,
    (PaperLib.ProbabilityTheory.extinctionFixedPt_mem_Icc F).2 k⟩

/-- Dominated convergence for `pgf F` on `[-1, 1]^m`. -/
theorem tendsto_pgf_of_tendsto {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) {α : Type*}
    {L : Filter α} {sₙ : α → Fin m → ℝ} {s : Fin m → ℝ}
    (hlim : ∀ l, Tendsto (fun a ↦ sₙ a l) L (𝓝 (s l)))
    (hbdd : ∀ᶠ a in L, ∀ l, |sₙ a l| ≤ 1) (k : Fin m) :
    Tendsto (fun a ↦ pgf F (sₙ a) k) L (𝓝 (pgf F s k)) := by
  simp_rw [pgf_apply, pmfPGF_def]
  refine tendsto_tsum_of_dominated_convergence (summable_toReal_pmf (F k)) (fun z ↦ ?_) ?_
  · exact tendsto_const_nhds.mul <| tendsto_finset_prod' Finset.univ
      (fun l a ↦ sₙ a l ^ z l) (fun l ↦ s l ^ z l) fun l _ ↦ (hlim l).pow (z l)
  · filter_upwards [hbdd] with a ha z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (abs_prod_pow_le_one ha z)

/-- The extinction probability vector solves `pgf F (extinctionProb F) = extinctionProb F`. -/
@[simp, grind =] theorem pgf_extinctionProb {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) :
    pgf F (extinctionProb F) = extinctionProb F :=
  PaperLib.ProbabilityTheory.extinctionFixedPt_fixed F

/-- Any pre-fixed point `s ∈ [0, 1]^m` (`pgf F s ≤ s`) dominates `extinctionProb F`. -/
theorem extinctionProb_le_of_pgf_le {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) {s : Fin m → ℝ}
    (hs : ∀ l, s l ∈ Set.Icc (0 : ℝ) 1) (hpre : pgf F s ≤ s) : extinctionProb F ≤ s :=
  PaperLib.ProbabilityTheory.extinctionFixedPt_le_of_map_le
    ⟨fun l ↦ (hs l).1, fun l ↦ (hs l).2⟩ hpre

/-- Minimality of the extinction fixed point on `[0, 1]^m`. -/
theorem extinctionProb_le_of_pgf_eq {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) {s : Fin m → ℝ}
    (hs : ∀ l, s l ∈ Set.Icc (0 : ℝ) 1) (hfix : pgf F s = s) : extinctionProb F ≤ s :=
  extinctionProb_le_of_pgf_le F hs hfix.le

/-- Eventual extinction probability on path space equals `extinctionProb F k`. -/
theorem branchingProcessLaw_real_exists_zero_eq_extinctionProb {m : ℕ}
    (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m) :
    (branchingProcessLaw F (Pi.single k 1)).real {ω | ∃ t, ω t = 0} = extinctionProb F k := by
  set P := branchingProcessLaw F (Pi.single k 1)
  have hdiff : ∀ t : ℕ, P {ω | ω t = 0} = P (⋃ s ≤ t, {ω | ω s = 0}) := fun t ↦ by
    refine measure_congr ?_
    filter_upwards [ae_absorbing_zero_branchingProcessLaw F (Pi.single k 1)] with ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ht ↦ ⟨t, le_rfl, ht⟩, fun ⟨s, hst, hs⟩ ↦ hω s hs t hst⟩
  have hlim' := tendsto_measure_iUnion_atTop (μ := P)
    (s := fun t : ℕ ↦ ⋃ s ≤ t, {ω : ℕ → (Fin m → ℕ) | ω s = 0})
    (fun _ _ hab ↦ Set.iUnion_mono fun _ ↦ Set.iUnion_subset_iUnion_const fun h ↦ h.trans hab)
  rw [show (⋃ t : ℕ, ⋃ s ≤ t, {ω : ℕ → (Fin m → ℕ) | ω s = 0}) = {ω | ∃ t, ω t = 0} by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, s, _, hs⟩ ↦ ⟨s, hs⟩, fun ⟨t, ht⟩ ↦ ⟨t, t, le_rfl, ht⟩⟩] at hlim'
  have hlim_real : Tendsto (extinctionProbBy F k) atTop (𝓝 (P.real {ω | ∃ t, ω t = 0})) :=
    ((ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
      (hlim'.congr fun t ↦ (hdiff t).symm)).congr fun t ↦
      branchingProcessLaw_real_eval_zero_eq_extinctionProbBy F k t
  exact tendsto_nhds_unique hlim_real (tendsto_extinctionProbBy F k)

end MultivariatePGF

/-! ### 4. Mean matrix, positive regularity, non-singularity, and supercritical extinction -/

section Supercritical

/-- `hasFiniteMeans F M` asserts `M k l` is the mean type-`l` offspring from type `k`. -/
def hasFiniteMeans {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ k l, HasSum (fun z : Fin m → ℕ ↦ (F k z).toReal * (z l : ℝ)) (M k l)

/-- Unfolding formula for `hasFiniteMeans`. -/
theorem hasFiniteMeans_def {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (M : Matrix (Fin m) (Fin m) ℝ) :
    hasFiniteMeans F M ↔
      ∀ k l, HasSum (fun z : Fin m → ℕ ↦ (F k z).toReal * (z l : ℝ)) (M k l) := Iff.rfl

/-- Characterization of `hasFiniteMeans`. -/
@[simp, grind =] theorem hasFiniteMeans_iff {m : ℕ} (F : Fin m → PMF (Fin m → ℕ))
    (M : Matrix (Fin m) (Fin m) ℝ) : hasFiniteMeans F M ↔
      ∀ k l, HasSum (fun z : Fin m → ℕ ↦ (F k z).toReal * (z l : ℝ)) (M k l) := Iff.rfl

/-- Every entry of the mean matrix `M` is nonnegative. -/
theorem hasFiniteMeans.nonneg {m : ℕ} {F : Fin m → PMF (Fin m → ℕ)}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : hasFiniteMeans F M) (k l : Fin m) : 0 ≤ M k l :=
  (hM k l).nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-- Summability of the first-moment series under `hasFiniteMeans`. -/
theorem hasFiniteMeans.summable {m : ℕ} {F : Fin m → PMF (Fin m → ℕ)}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : hasFiniteMeans F M) (k l : Fin m) :
    Summable (fun z : Fin m → ℕ ↦ (F k z).toReal * (z l : ℝ)) := (hM k l).summable

/-- `M` is positively regular if entrywise nonnegative and `M ^ N > 0` for some `N > 0`. -/
def IsPositivelyRegular {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ k l, 0 ≤ M k l) ∧ ∃ N : ℕ, 0 < N ∧ ∀ k l, 0 < (M ^ N) k l

/-- Unfolding formula for `IsPositivelyRegular`. -/
theorem isPositivelyRegular_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : IsPositivelyRegular M ↔
    (∀ k l, 0 ≤ M k l) ∧ ∃ N : ℕ, 0 < N ∧ ∀ k l, 0 < (M ^ N) k l := Iff.rfl

/-- Characterization of `IsPositivelyRegular` as `Matrix.IsPrimitive`. -/
theorem isPositivelyRegular_iff_isPrimitive {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    IsPositivelyRegular M ↔ M.IsPrimitive := ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Positive regularity implies primitivity. -/
theorem IsPositivelyRegular.isPrimitive {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsPositivelyRegular M) : M.IsPrimitive := (isPositivelyRegular_iff_isPrimitive M).mp hM

/-- Positive regularity implies irreducibility. -/
theorem IsPositivelyRegular.isIrreducible {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsPositivelyRegular M) : M.IsIrreducible := hM.isPrimitive.isIrreducible

/-- `F` is non-singular if not every type produces total offspring count `1` almost surely. -/
def IsNonSingular {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) : Prop :=
  ¬ (∀ k, ∀ z ∈ (F k).support, (∑ l, z l) = 1)

/-- Unfolding formula for `IsNonSingular`. -/
theorem isNonSingular_def {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) :
    IsNonSingular F ↔ ¬ (∀ k, ∀ z ∈ (F k).support, (∑ l, z l) = 1) := Iff.rfl

/-- Any positively regular matrix on `Fin m` (`m ≥ 1`) has strictly positive Perron root. -/
theorem perronRoot_pos_of_isPositivelyRegular {m : ℕ} [NeZero m]
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsPositivelyRegular M) : 0 < Matrix.perronRoot M :=
  Matrix.perronRoot_pos_of_isIrreducible hM.isIrreducible

private lemma one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, a i ∈ Set.Icc (0 : ℝ) 1) : 1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hxs ih =>
    have hx := ha x (Finset.mem_insert_self x s)
    have hs : ∀ i ∈ s, a i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hP0 : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg fun i hi ↦ (hs i hi).1
    have hP1 : ∏ i ∈ s, a i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi ↦ (hs i hi).1) fun i hi ↦ (hs i hi).2
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs]; nlinarith [hx.1, hx.2, hP0, hP1, ih hs]

private lemma hasDerivAt_finset_prod_one_sub_mul_pow {m : ℕ} (s : Finset (Fin m))
    (v : Fin m → ℝ) (z : Fin m → ℕ) :
    HasDerivAt (fun ε : ℝ ↦ ∏ l ∈ s, (1 - ε * v l) ^ (z l)) (- ∑ l ∈ s, (z l : ℝ) * v l) 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp [hasDerivAt_const]
  | @insert l s hls ih =>
    have hlin : HasDerivAt (fun ε : ℝ ↦ 1 - ε * v l) (- v l) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v l)).const_sub 1
    have hfac : HasDerivAt (fun ε : ℝ ↦ (1 - ε * v l) ^ (z l)) (- ((z l : ℝ) * v l)) 0 := by
      have hpow := hlin.fun_pow' (z l)
      simp only [sub_zero, zero_mul, one_pow, one_mul, mul_one, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at hpow
      convert hpow using 1; ring
    have hmul := hfac.mul ih
    simp only [Finset.prod_insert hls, Finset.sum_insert hls]
    have hs0 : (∏ j ∈ s, (1 - (0 : ℝ) * v j) ^ (z j)) = 1 := by simp
    have hl0 : (1 - (0 : ℝ) * v l) ^ (z l) = 1 := by simp
    rw [hs0, hl0, mul_one, one_mul] at hmul; convert hmul using 1; ring

/-- Sublinearization derivative at `1` along a positive direction `v`:
`(1 - pgf F (1 - ε • v) k) / ε → (M *ᵥ v) k` as `ε → 0⁺`. -/
theorem tendsto_one_sub_pgf_div_nhdsGT {m : ℕ} {F : Fin m → PMF (Fin m → ℕ)}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : hasFiniteMeans F M)
    {v : Fin m → ℝ} (hv : ∀ l, 0 < v l) (k : Fin m) :
    Tendsto (fun ε : ℝ ↦ (1 - pgf F (fun l ↦ 1 - ε * v l) k) / ε) (𝓝[>] 0) (𝓝 ((M *ᵥ v) k)) := by
  set vmax : ℝ := ∑ l : Fin m, v l
  let δ : ℝ := if vmax = 0 then 1 else vmax⁻¹
  have hδ : 0 < δ := by
    by_cases h0 : vmax = 0
    · simp [δ, h0]
    · have hv_pos : 0 < vmax := lt_of_le_of_ne (Finset.sum_nonneg fun l _ ↦ (hv l).le) (Ne.symm h0)
      simp [δ, h0, hv_pos]
  have hicc_of : ∀ {ε : ℝ}, ε ∈ Set.Ioo 0 δ → ∀ l, 1 - ε * v l ∈ Set.Icc (0 : ℝ) 1 :=
    fun {ε} hε l ↦ by
      have hv_pos : 0 < vmax := Finset.sum_pos (fun j _ ↦ hv j) ⟨l, Finset.mem_univ l⟩
      have hvl : v l ≤ vmax := Finset.single_le_sum (fun j _ ↦ (hv j).le) (Finset.mem_univ l)
      have h1 : ε ≤ vmax⁻¹ := by simpa [δ, hv_pos.ne'] using hε.2.le
      have hεvmax : ε * v l ≤ 1 :=
        (mul_le_mul h1 hvl (hv l).le (by positivity)).trans_eq (inv_mul_cancel₀ hv_pos.ne')
      exact ⟨by linarith, by linarith [mul_pos hε.1 (hv l)]⟩
  have hrepr : ∀ᶠ ε in 𝓝[>] 0,
      (1 - pgf F (fun l ↦ 1 - ε * v l) k) / ε =
        ∑' z : Fin m → ℕ, (F k z).toReal * ((1 - ∏ l, (1 - ε * v l) ^ (z l)) / ε) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hsabs : ∀ l, |1 - ε * v l| ≤ 1 := fun l ↦
      abs_le.mpr ⟨by linarith [(hicc_of hε l).1], (hicc_of hε l).2⟩
    rw [pgf_apply, pmfPGF_def]
    nth_rw 1 [← (hasSum_toReal_pmf (F k)).tsum_eq]
    rw [← (summable_toReal_pmf (F k)).tsum_sub (summable_pmfPGF (F k) hsabs), ← tsum_div_const]
    exact tsum_congr fun z ↦ by ring
  have hbound_sum : Summable (fun z : Fin m → ℕ ↦ (F k z).toReal * ∑ l, (z l : ℝ) * v l) := by
    have heq : (fun z : Fin m → ℕ ↦ (F k z).toReal * ∑ l, (z l : ℝ) * v l) =
        fun z ↦ ∑ l : Fin m, v l * ((F k z).toReal * (z l : ℝ)) := funext fun z ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [heq]; exact summable_sum fun l _ ↦ (hM.summable k l).mul_left (v l)
  have hbound : ∀ᶠ ε in 𝓝[>] 0, ∀ z : Fin m → ℕ,
      ‖(F k z).toReal * ((1 - ∏ l, (1 - ε * v l) ^ (z l)) / ε)‖ ≤
        (F k z).toReal * ∑ l, (z l : ℝ) * v l := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε z
    have hpow_icc : ∀ l ∈ (Finset.univ : Finset (Fin m)),
        (1 - ε * v l) ^ (z l) ∈ Set.Icc (0 : ℝ) 1 := fun l _ ↦
      ⟨pow_nonneg (hicc_of hε l).1 _, pow_le_one₀ (hicc_of hε l).1 (hicc_of hε l).2⟩
    have hprod_le : ∏ l, (1 - ε * v l) ^ (z l) ≤ 1 :=
      Finset.prod_le_one₀ (fun l hl ↦ (hpow_icc l hl).1) fun l hl ↦ (hpow_icc l hl).2
    have hnum_le : 1 - ∏ l, (1 - ε * v l) ^ (z l) ≤ ε * ∑ l, (z l : ℝ) * v l := by
      calc 1 - ∏ l, (1 - ε * v l) ^ (z l)
          ≤ ∑ l, (1 - (1 - ε * v l) ^ (z l)) := one_sub_prod_le_sum_one_sub Finset.univ _ hpow_icc
        _ ≤ ∑ l, (z l : ℝ) * (ε * v l) := Finset.sum_le_sum fun l _ ↦ by
            have hpow := one_add_mul_le_pow (by linarith [(hicc_of hε l).1] : -2 ≤ -(ε * v l)) (z l)
            rw [show 1 + -(ε * v l) = 1 - ε * v l by ring] at hpow; linarith
        _ = ε * ∑ l, (z l : ℝ) * v l := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hquot_le : (1 - ∏ l, (1 - ε * v l) ^ (z l)) / ε ≤ ∑ l, (z l : ℝ) * v l :=
      (div_le_iff₀ hε.1).mpr (by rw [mul_comm]; exact hnum_le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hprod_le) hε.1.le)]
    exact mul_le_mul_of_nonneg_left hquot_le ENNReal.toReal_nonneg
  have hpt : ∀ z : Fin m → ℕ,
      Tendsto (fun ε : ℝ ↦ (F k z).toReal * ((1 - ∏ l, (1 - ε * v l) ^ (z l)) / ε))
        (𝓝[>] 0) (𝓝 ((F k z).toReal * ∑ l, (z l : ℝ) * v l)) := fun z ↦ by
    refine tendsto_const_nhds.mul ?_
    have hslope :=
      (hasDerivAt_finset_prod_one_sub_mul_pow Finset.univ v z).tendsto_slope_zero.mono_left
        (nhdsGT_le_nhdsNE 0)
    have hneg : Tendsto (fun ε : ℝ ↦ -(ε⁻¹ * (∏ l, (1 - ε * v l) ^ (z l) - 1)))
        (𝓝[>] 0) (𝓝 (∑ l, (z l : ℝ) * v l)) := by
      simpa [slope, vsub_eq_sub, zero_add] using hslope.neg
    exact hneg.congr fun ε ↦ by ring
  have htarget : (∑' z : Fin m → ℕ, (F k z).toReal * ∑ l, (z l : ℝ) * v l) = (M *ᵥ v) k := by
    have heq : (fun z : Fin m → ℕ ↦ (F k z).toReal * ∑ l, (z l : ℝ) * v l) =
        fun z ↦ ∑ l : Fin m, (v l * ((F k z).toReal * (z l : ℝ))) := funext fun z ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [heq, Summable.tsum_finsetSum (fun l _ ↦ (hM.summable k l).mul_left (v l))]
    simp_rw [tsum_mul_left, (hM k _).tsum_eq, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  refine Tendsto.congr' (EventuallyEq.symm hrepr) ?_
  rw [← htarget]; exact tendsto_tsum_of_dominated_convergence hbound_sum hpt hbound

/-- Supercritical strict sub-unity of extinction probabilities under any positive right
eigenvector `v` of `M` for an eigenvalue `μ > 1`. -/
theorem extinctionProb_lt_one_of_pos_eigenvector {m : ℕ} [NeZero m]
    {F : Fin m → PMF (Fin m → ℕ)} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : hasFiniteMeans F M) {v : Fin m → ℝ} (hv : ∀ k, 0 < v k)
    {μ : ℝ} (hμ : 1 < μ) (heig : M *ᵥ v = μ • v) : ∀ k, extinctionProb F k < 1 := by
  have hgt : ∀ k, v k < (M *ᵥ v) k := fun k ↦ by
    rw [heig, Pi.smul_apply, smul_eq_mul]; exact lt_mul_of_one_lt_left (hv k) hμ
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ l, 1 - ε * v l ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ k, pgf F (fun l ↦ 1 - ε * v l) k ≤ 1 - ε * v k := by
    have hev_all : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ∀ k : Fin m, v k < (1 - pgf F (fun l ↦ 1 - ε * v l) k) / ε := by
      simpa using (Finset.finite_toSet Finset.univ).eventually_all.mpr fun k _ ↦
        (tendsto_one_sub_pgf_div_nhdsGT hM hv k).eventually (lt_mem_nhds (hgt k))
    have hV_pos : 0 < ∑ l : Fin m, v l := Finset.sum_pos (fun l _ ↦ hv l) Finset.univ_nonempty
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hV_pos), hev_all] with ε hε hquot
    refine ⟨fun l ↦ ?_, fun k ↦ ?_⟩
    · have hvl : v l ≤ ∑ j : Fin m, v j :=
        Finset.single_le_sum (fun j _ ↦ (hv j).le) (Finset.mem_univ l)
      have h1 : ε * v l ≤ 1 :=
        (mul_le_mul hε.2.le hvl (hv l).le (inv_nonneg.mpr hV_pos.le)).trans_eq
          (inv_mul_cancel₀ hV_pos.ne')
      exact ⟨by linarith, by linarith [mul_pos hε.1 (hv l)]⟩
    · have hk := (lt_div_iff₀ hε.1).mp (hquot k); linarith
  obtain ⟨ε, ⟨hεicc, hεpre⟩, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hle := extinctionProb_le_of_pgf_le F hεicc hεpre
  intro k; exact (hle k).trans_lt (by linarith [mul_pos hεpos (hv k)])

/-- **Harris's supercritical extinction theorem**: if `F` is non-singular with finite means and
positively regular mean matrix `M`, then `0 < Matrix.perronRoot M` and `1 < Matrix.perronRoot M`
implies `extinctionProb F k < 1` for all `k`. -/
theorem thm_mbp {m : ℕ} [NeZero m] {F : Fin m → PMF (Fin m → ℕ)}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : hasFiniteMeans F M)
    (_hNS : IsNonSingular F) (hPR : IsPositivelyRegular M) :
    0 < Matrix.perronRoot M ∧ (1 < Matrix.perronRoot M → ∀ k, extinctionProb F k < 1) :=
  ⟨perronRoot_pos_of_isPositivelyRegular hPR, fun hμ ↦
    extinctionProb_lt_one_of_pos_eigenvector hM (Matrix.perronVec_pos hPR.isIrreducible) hμ
      (Matrix.mulVec_perronVec hPR.isIrreducible)⟩

end Supercritical

/-! ### 5. Poisson multi-type specialization and critical continuity -/

section PoissonBranching

/-- Independent multivariate Poisson offspring distribution for type `k` with mean row `M k`. -/
noncomputable def poissonOffspring {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l, 0 ≤ M k l) (k : Fin m) : PMF (Fin m → ℕ) :=
  piPMF fun l ↦ (poissonMeasure (NNReal.mk (M k l) (hM k l))).toPMF

/-- Unfolding formula for `poissonOffspring`. -/
theorem poissonOffspring_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l, 0 ≤ M k l) (k : Fin m) :
    poissonOffspring M hM k =
      piPMF fun l ↦ (poissonMeasure (NNReal.mk (M k l) (hM k l))).toPMF := rfl

/-- Pointwise evaluation formula for `poissonOffspring`. -/
@[simp, grind =] theorem poissonOffspring_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l, 0 ≤ M k l) (k : Fin m) (z : Fin m → ℕ) :
    poissonOffspring M hM k z =
      ∏ l : Fin m, poissonMeasure (NNReal.mk (M k l) (hM k l)) {z l} := by
  rw [poissonOffspring_def, piPMF_apply]; rfl

/-- Every Poisson multi-type offspring process on `m ≥ 1` types is non-singular. -/
theorem isNonSingular_poissonOffspring {m : ℕ} [NeZero m]
    (M : Matrix (Fin m) (Fin m) ℝ) (hM : ∀ k l, 0 ≤ M k l) :
    IsNonSingular (poissonOffspring M hM) := by
  rw [isNonSingular_def]; intro h
  have hmem0 : (0 : Fin m → ℕ) ∈ (poissonOffspring M hM 0).support := by
    rw [PMF.mem_support_iff, poissonOffspring_apply]
    refine Finset.prod_ne_zero_iff.mpr fun l _ ↦ ?_
    rw [poissonMeasure_singleton]
    simp only [Pi.zero_apply, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have hsum := h 0 0 hmem0
  simp at hsum

private lemma hasFiniteMeans_poissonOffspring_aux {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l, 0 ≤ M k l) (k l : Fin m) :
    HasSum (fun z : Fin m → ℕ ↦ (poissonOffspring M hM k z).toReal * (z l : ℝ)) (M k l) := by
  let _ : MeasurableSingletonClass (Fin m → ℕ) := measurableSingletonClass_pi_nat m
  set μ : Measure (Fin m → ℕ) := (poissonOffspring M hM k).toMeasure
  have hmap : μ.map (fun z : Fin m → ℕ ↦ z l) = poissonMeasure (NNReal.mk (M k l) (hM k l)) := by
    rw [show μ = (poissonOffspring M hM k).toMeasure from rfl,
      PMF.toMeasure_map _ _ (measurable_pi_apply l), poissonOffspring_def, map_eval_piPMF,
      Measure.toPMF_toMeasure]
  have hint_map : Integrable (Nat.cast : ℕ → ℝ) (μ.map (fun z : Fin m → ℕ ↦ z l)) := by
    rw [hmap]; simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
      (NNReal.mk (M k l) (hM k l)) zero_le_one
  have hint : Integrable (fun z : Fin m → ℕ ↦ (z l : ℝ)) μ :=
    (integrable_map_measure (by fun_prop) (measurable_pi_apply l).aemeasurable).1 hint_map
  have hint_eq : ∫ z : Fin m → ℕ, (z l : ℝ) ∂μ = M k l := by
    rw [← integral_map (measurable_pi_apply l).aemeasurable (by fun_prop), hmap]
    exact TauCeti.Probability.integral_natCast_poissonMeasure (NNReal.mk (M k l) (hM k l))
  have hint_dirac : Integrable (fun z : Fin m → ℕ ↦ (z l : ℝ))
      (Measure.sum fun z : Fin m → ℕ ↦ μ {z} • Measure.dirac z) := by
    rwa [Measure.sum_smul_dirac μ]
  have hs := hasSum_integral_measure hint_dirac
  rw [Measure.sum_smul_dirac μ, hint_eq] at hs
  refine hs.congr_fun fun z ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul]
  simp only [μ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z)]

/-- The mean matrix of `poissonOffspring M hM` is `M`. -/
theorem hasFiniteMeans_poissonOffspring {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l, 0 ≤ M k l) : hasFiniteMeans (poissonOffspring M hM) M :=
  hasFiniteMeans_poissonOffspring_aux M hM

private theorem pmfPGF_piPMF_nat :
    ∀ {m : ℕ} (p : Fin m → PMF ℕ) {s : Fin m → ℝ}, (∀ l, |s l| ≤ 1) →
      pmfPGF (piPMF p) s = ∏ l : Fin m, ∑' n : ℕ, (p l n).toReal * (s l) ^ n
  | 0, p, s, _ => by
    simp only [piPMF_zero, pmfPGF_def, Fin.prod_univ_zero]
    rw [tsum_eq_single isEmptyElim]; · simp
    · intro z hz; exact absurd (Subsingleton.elim z isEmptyElim) hz
  | m + 1, p, s, hs => by
    have hsucc := pmfPGF_piPMF_nat (fun l ↦ p l.succ) (fun l ↦ hs l.succ)
    let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun ⟨hd, tl⟩ ↦ Fin.cons hd tl, invFun := fun z ↦ (z 0, Fin.tail z),
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun z ↦ Fin.cons_self_tail z }
    have h1 : Summable (fun n : ℕ ↦ ‖(p 0 n).toReal * (s 0) ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_pow]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ (abs_nonneg _) (hs 0)))
        (summable_toReal_pmf (p 0))
    have h2 : Summable (fun tl : Fin m → ℕ ↦
        ‖(piPMF (fun l ↦ p l.succ) tl).toReal * ∏ l : Fin m, (s l.succ) ^ (tl l)‖) := by
      simpa using (summable_pmfPGF (piPMF (fun l ↦ p l.succ)) (fun l ↦ hs l.succ)).norm
    have hprod_sum : Summable (fun q : ℕ × (Fin m → ℕ) ↦ ((p 0 q.1).toReal * (s 0) ^ q.1) *
        ((piPMF (fun l ↦ p l.succ) q.2).toReal * ∏ l : Fin m, (s l.succ) ^ (q.2 l))) :=
      (Summable.mul_of_nonneg h1 h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_norm_bounded
        fun q ↦ by rw [norm_mul]
    rw [pmfPGF_def, ← e.tsum_eq]
    have hcongr : (fun q : ℕ × (Fin m → ℕ) ↦
        (piPMF p (e q)).toReal * ∏ l : Fin (m + 1), (s l) ^ (e q l)) =
        fun q ↦ ((p 0 q.1).toReal * (s 0) ^ q.1) *
          ((piPMF (fun l ↦ p l.succ) q.2).toReal * ∏ l : Fin m, (s l.succ) ^ (q.2 l)) := by
      ext ⟨hd, tl⟩
      rw [show (piPMF p (e (hd, tl))).toReal =
          (p 0 hd).toReal * (piPMF (fun l ↦ p l.succ) tl).toReal by
        rw [piPMF_apply, Fin.prod_univ_succ, piPMF_apply, ENNReal.toReal_mul]; rfl,
        show (∏ l : Fin (m + 1), (s l) ^ (e (hd, tl) l)) =
          (s 0) ^ hd * ∏ l : Fin m, (s l.succ) ^ (tl l) by rw [Fin.prod_univ_succ]; rfl]; ring
    rw [hcongr, hprod_sum.tsum_prod]
    rw [show (∑' hd : ℕ, ∑' tl : Fin m → ℕ, ((p 0 hd).toReal * (s 0) ^ hd) *
        ((piPMF (fun l ↦ p l.succ) tl).toReal * ∏ l : Fin m, (s l.succ) ^ (tl l))) =
        (∑' hd : ℕ, (p 0 hd).toReal * (s 0) ^ hd) *
          pmfPGF (piPMF (fun l ↦ p l.succ)) (fun l ↦ s l.succ) by
      simp_rw [tsum_mul_left, tsum_mul_right]; rfl, hsucc, Fin.prod_univ_succ]

/-- Exact exponential PGF formula for the multivariate Poisson offspring distribution:
`pgf (poissonOffspring M hM) s k = Real.exp (∑ l, M k l * (s l - 1))` for `s ∈ [-1, 1]^m`. -/
theorem pgf_poissonOffspring {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l, 0 ≤ M k l) {s : Fin m → ℝ} (hs : ∀ l, |s l| ≤ 1) (k : Fin m) :
    pgf (poissonOffspring M hM) s k = Real.exp (∑ l : Fin m, M k l * (s l - 1)) := by
  rw [pgf_apply, poissonOffspring_def, pmfPGF_piPMF_nat _ hs, Real.exp_sum]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  set r : ℝ≥0 := NNReal.mk (M k l) (hM k l)
  have hterm : ∀ n : ℕ, ((poissonMeasure r).toPMF n).toReal * (s l) ^ n =
      Real.exp (- (r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) * (s l) ^ n := fun n ↦ by
    rw [Measure.toPMF_apply, ← Measure.real_def, poissonMeasure_real_singleton]
  simp_rw [hterm]
  rw [(TauCeti.Probability.hasSum_pow_poissonMeasure r (s l)).tsum_eq, mul_comm]; rfl

/-- Poisson supercritical extinction `< 1` given a positive eigenvector `v` for `μ > 1`. -/
theorem extinctionProb_poissonOffspring_lt_one_of_pos_eigenvector {m : ℕ} [NeZero m]
    (M : Matrix (Fin m) (Fin m) ℝ) (hM : ∀ k l, 0 ≤ M k l)
    {v : Fin m → ℝ} (hv : ∀ k, 0 < v k) {μ : ℝ} (hμ : 1 < μ) (heig : M *ᵥ v = μ • v) :
    ∀ k, extinctionProb (poissonOffspring M hM) k < 1 :=
  extinctionProb_lt_one_of_pos_eigenvector (hasFiniteMeans_poissonOffspring M hM) hv hμ heig

/-- Poisson supercritical extinction `< 1` for irreducible `M` with `1 < Matrix.perronRoot M`. -/
theorem extinctionProb_poissonOffspring_lt_one_of_isIrreducible {m : ℕ} [NeZero m]
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsIrreducible) (hμ : 1 < Matrix.perronRoot M) :
    ∀ k, extinctionProb (poissonOffspring M hM.nonneg) k < 1 :=
  extinctionProb_poissonOffspring_lt_one_of_pos_eigenvector M hM.nonneg
    (Matrix.perronVec_pos hM) hμ (Matrix.mulVec_perronVec hM)

/-- Deterministic collapsed graph `G'` on `Fin m` with edges `u ≠ v ∧ 0 < c u v`. -/
def collapsedAdjGraph {m : ℕ} (c : Matrix (Fin m) (Fin m) ℝ) (hc : c.IsSymm) :
    SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ 0 < c u v
  symm := ⟨fun u v h ↦ ⟨h.1.symm, by simpa only [hc.apply u v] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma pow_pos_of_walk_collapsedAdjGraph {m : ℕ} {a : Fin m → ℝ}
    (ha : ∀ k, 0 < a k) {c : Matrix (Fin m) (Fin m) ℝ} (hc_nn : ∀ k l, 0 ≤ c k l)
    (hc_sym : c.IsSymm) {lam : ℝ} (hlam : 0 < lam) {u v : Fin m}
    (w : (collapsedAdjGraph c hc_sym).Walk u v) :
    0 < ((lam • Matrix.of fun k l ↦ a l * c k l) ^ w.length) u v := by
  set M : Matrix (Fin m) (Fin m) ℝ := lam • Matrix.of fun k l ↦ a l * c k l
  have hM_nn : ∀ k l, 0 ≤ M k l := fun k l ↦ mul_nonneg hlam.le (mul_nonneg (ha l).le (hc_nn k l))
  induction w with
  | nil => simp
  | @cons u v w hadj _ ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hM_nn u l) (Matrix.pow_apply_nonneg hM_nn _ l w))
      ⟨v, Finset.mem_univ v, mul_pos (mul_pos hlam (mul_pos (ha v) hadj.2)) ih⟩

/-- Supercritical Poisson extinction under connected `G'`, `c k₀ k₀ > 0`, and `1 < lam * μ`. -/
theorem cor_mbp {m : ℕ} [NeZero m] {a : Fin m → ℝ} (ha : ∀ k, 0 < a k)
    {c : Matrix (Fin m) (Fin m) ℝ} (hc_nn : ∀ k l, 0 ≤ c k l) (hc_sym : c.IsSymm)
    (hconn : (collapsedAdjGraph c hc_sym).Connected) (hdiag : ∃ k₀, 0 < c k₀ k₀)
    {lam : ℝ} (hlam : 0 < lam)
    (hsup : 1 < lam * Matrix.perronRoot (Matrix.of fun k l ↦ a l * c k l)) :
    let Λ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k l ↦ a l * c k l
    let M : Matrix (Fin m) (Fin m) ℝ := lam • Λ
    let hM : ∀ k l, 0 ≤ M k l := fun k l ↦ mul_nonneg hlam.le (mul_nonneg (ha l).le (hc_nn k l))
    ∀ k, extinctionProb (poissonOffspring M hM) k < 1 := by
  intro Λ M hM; obtain ⟨k₀, hk₀⟩ := hdiag
  have hloop : ∀ t : ℕ, 0 < (M ^ t) k₀ k₀ := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hM k₀ l) (Matrix.pow_apply_nonneg hM t l k₀))
        ⟨k₀, Finset.mem_univ k₀, mul_pos (mul_pos hlam (mul_pos (ha k₀) hk₀)) ih⟩
  have hPR : IsPositivelyRegular M := by
    refine ⟨hM, 2 * m, Nat.mul_pos (by norm_num) (NeZero.pos m), fun i j ↦ ?_⟩
    obtain ⟨w₁, hw₁⟩ := hconn.preconnected.exists_isPath i k₀
    obtain ⟨w₂, hw₂⟩ := hconn.preconnected.exists_isPath k₀ j
    have hlen₁ : w₁.length < m := by simpa using hw₁.length_lt
    have hlen₂ : w₂.length < m := by simpa using hw₂.length_lt
    rw [show 2 * m = w₁.length + ((2 * m - w₁.length - w₂.length) + w₂.length) by omega,
      pow_add, pow_add]
    have hmid : 0 < (M ^ (2 * m - w₁.length - w₂.length) * M ^ w₂.length) k₀ j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_pos' (fun l _ ↦ mul_nonneg
        (Matrix.pow_apply_nonneg hM _ k₀ l) (Matrix.pow_apply_nonneg hM _ l j))
        ⟨k₀, Finset.mem_univ k₀, mul_pos (hloop _)
          (pow_pos_of_walk_collapsedAdjGraph ha hc_nn hc_sym hlam w₂)⟩
    rw [← pow_add, Matrix.mul_apply]
    exact Finset.sum_pos' (fun l _ ↦ mul_nonneg
      (Matrix.pow_apply_nonneg hM _ i l) (Matrix.pow_apply_nonneg hM _ l j))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (pow_pos_of_walk_collapsedAdjGraph ha hc_nn hc_sym hlam w₁)
        (by rwa [← pow_add] at hmid)⟩
  have hΛ_nn : ∀ k l, 0 ≤ Λ k l := fun k l ↦ mul_nonneg (ha l).le (hc_nn k l)
  have hΛ_irr : Λ.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hΛ_nn]
    obtain ⟨_, N, hN, hposN⟩ := hPR; refine fun i j ↦ ⟨N, hN, ?_⟩
    have hpow : M ^ N = (lam ^ N) • Λ ^ N := by change (lam • Λ) ^ N = _; rw [smul_pow]
    have h := hposN i j; rw [hpow, Matrix.smul_apply, smul_eq_mul] at h
    exact (mul_pos_iff_of_pos_left (pow_pos hlam N)).mp h
  have hroot : Matrix.perronRoot M = lam * Matrix.perronRoot Λ := by
    refine Matrix.perronRoot_eq_of_isIrreducible_mulVec hPR.isIrreducible
      (mul_nonneg hlam.le (Matrix.perronRoot_nonneg Λ)) (Matrix.perronVec_pos hΛ_irr) ?_
    change (lam • Λ) *ᵥ Matrix.perronVec Λ = (lam * Matrix.perronRoot Λ) • Matrix.perronVec Λ
    rw [Matrix.smul_mulVec, Matrix.mulVec_perronVec hΛ_irr, smul_smul]
  exact (thm_mbp (hasFiniteMeans_poissonOffspring M hM)
    (isNonSingular_poissonOffspring M hM) hPR).2 (hroot ▸ hsup)

/-- Totalized Poisson extinction probability in `lam : ℝ` (clamped at `0` for `lam < 0`). -/
noncomputable def poissonExtinctionProb {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l, 0 ≤ M k l) (lam : ℝ) (k : Fin m) : ℝ :=
  extinctionProb
    (poissonOffspring (max 0 lam • M) fun i j ↦ mul_nonneg (le_max_left 0 lam) (hM i j)) k

/-- Unfolding formula for `poissonExtinctionProb`. -/
theorem poissonExtinctionProb_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l, 0 ≤ M k l) (lam : ℝ) (k : Fin m) :
    poissonExtinctionProb M hM lam k = extinctionProb
      (poissonOffspring (max 0 lam • M) fun i j ↦ mul_nonneg (le_max_left 0 lam) (hM i j))
      k := rfl

/-- For `0 ≤ lam`, `poissonExtinctionProb M hM lam k` agrees with `poissonOffspring (lam • M)`. -/
@[simp] theorem poissonExtinctionProb_of_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l, 0 ≤ M k l) {lam : ℝ} (hlam : 0 ≤ lam) (k : Fin m) :
    poissonExtinctionProb M hM lam k = extinctionProb
      (poissonOffspring (lam • M) fun i j ↦ mul_nonneg hlam (hM i j)) k := by
  rw [poissonExtinctionProb_def]; congr 2; simp [max_eq_right hlam]

private theorem pgf_poissonOffspring_smul_antitone {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l, 0 ≤ M k l) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂)
    {s : Fin m → ℝ} (hs : ∀ l, s l ∈ Set.Icc (0 : ℝ) 1) (k : Fin m) :
    pgf (poissonOffspring (r₂ • M) fun i j ↦ mul_nonneg (hr₁.trans hr₁₂) (hM i j)) s k ≤
      pgf (poissonOffspring (r₁ • M) fun i j ↦ mul_nonneg hr₁ (hM i j)) s k := by
  have hsabs : ∀ l, |s l| ≤ 1 := fun l ↦ abs_le.mpr ⟨by linarith [(hs l).1], (hs l).2⟩
  rw [pgf_poissonOffspring _ _ hsabs, pgf_poissonOffspring _ _ hsabs, Real.exp_le_exp]
  refine Finset.sum_le_sum fun l _ ↦ ?_; simp only [Matrix.smul_apply, smul_eq_mul]
  have hneg : s l - 1 ≤ 0 := sub_nonpos.mpr (hs l).2
  have hle : r₁ * M k l ≤ r₂ * M k l := mul_le_mul_of_nonneg_right hr₁₂ (hM k l)
  nlinarith

/-- Monotonicity: `poissonExtinctionProb M hM lam k` is antitone (nonincreasing) in `lam`. -/
theorem antitone_poissonExtinctionProb {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l, 0 ≤ M k l) (k : Fin m) :
    Antitone (fun lam ↦ poissonExtinctionProb M hM lam k) := by
  intro lam₁ lam₂ hlam; dsimp only; rw [poissonExtinctionProb_def, poissonExtinctionProb_def]
  have hmax₁ : 0 ≤ max 0 lam₁ := le_max_left 0 lam₁
  have hmax₁₂ : max 0 lam₁ ≤ max 0 lam₂ := max_le_max le_rfl hlam
  set F₁ := poissonOffspring (max 0 lam₁ • M) fun i j ↦ mul_nonneg hmax₁ (hM i j)
  set F₂ := poissonOffspring (max 0 lam₂ • M) fun i j ↦ mul_nonneg (hmax₁.trans hmax₁₂) (hM i j)
  have hiter : ∀ t : ℕ, pgfIter F₂ t 0 ≤ pgfIter F₁ t 0 := fun t ↦ by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [pgfIter_succ', pgfIter_succ']; intro i
      exact (pgf_mono F₂ (pgfIter_mem_Icc F₂ t (fun _ ↦ ⟨le_rfl, zero_le_one⟩))
        (pgfIter_mem_Icc F₁ t (fun _ ↦ ⟨le_rfl, zero_le_one⟩)) ih i).trans
        (pgf_poissonOffspring_smul_antitone M hM hmax₁ hmax₁₂
          (pgfIter_mem_Icc F₁ t (fun _ ↦ ⟨le_rfl, zero_le_one⟩)) i)
  rw [extinctionProb_def, extinctionProb_def]; refine ciSup_le fun t ↦ ?_
  rw [extinctionProbBy_eq_pgfIter_zero]
  exact (hiter t k).trans (by
    rw [← extinctionProbBy_eq_pgfIter_zero]; exact le_ciSup (bddAbove_extinctionProbBy F₁ k) t)

/-- **Poisson critical continuity** (right-hand limit along a positive left eigenvector):
if `M` is nonnegative and `w` is a positive left eigenvector `w ᵥ* M = μ • w` with `μ > 0`,
then `poissonExtinctionProb M hM lam k → 1` as `lam → (1 / μ)⁺` for every `k`. -/
theorem tendsto_poissonExtinctionProb_nhdsGT_of_vecMul {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (hM : ∀ k l, 0 ≤ M k l)
    {w : Fin m → ℝ} (hw : ∀ k, 0 < w k) {μ : ℝ} (hμ : 0 < μ) (hwM : w ᵥ* M = μ • w) :
    ∀ k, Tendsto (fun lam : ℝ ↦ poissonExtinctionProb M hM lam k) (𝓝[>] (1 / μ)) (𝓝 1) := by
  let s : ℝ → Fin m → ℝ := fun lam k ↦ 1 - poissonExtinctionProb M hM lam k
  have hs_mono : ∀ k, Monotone (fun lam ↦ s lam k) := fun k _ _ hlam ↦
    sub_le_sub_left (antitone_poissonExtinctionProb M hM k hlam) 1
  have hs_icc : ∀ lam k, s lam k ∈ Set.Icc (0 : ℝ) 1 := fun lam k ↦ by
    have hq := extinctionProb_mem_Icc
      (poissonOffspring (max 0 lam • M) fun i j ↦ mul_nonneg (le_max_left 0 lam) (hM i j)) k
    exact ⟨sub_nonneg.mpr hq.2, sub_le_self 1 hq.1⟩
  let sStar : Fin m → ℝ := fun k ↦ sInf ((fun lam ↦ s lam k) '' Set.Ioi (1 / μ))
  have hs_lim : ∀ k, Tendsto (fun lam ↦ s lam k) (𝓝[>] (1 / μ)) (𝓝 (sStar k)) := fun k ↦
    (hs_mono k).tendsto_nhdsGT (1 / μ)
  have hsStar_icc : ∀ k, sStar k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    have hne : ((fun lam ↦ s lam k) '' Set.Ioi (1 / μ)).Nonempty :=
      ⟨s (1 / μ + 1) k, 1 / μ + 1, by simp, rfl⟩
    have hbdd : BddBelow ((fun lam ↦ s lam k) '' Set.Ioi (1 / μ)) :=
      ⟨0, by rintro _ ⟨lam, _, rfl⟩; exact (hs_icc lam k).1⟩
    exact ⟨le_csInf hne (by rintro _ ⟨lam, _, rfl⟩; exact (hs_icc lam k).1),
      (csInf_le hbdd ⟨1 / μ + 1, by simp, rfl⟩).trans (hs_icc _ _).2⟩
  have hfix : ∀ k, 1 - sStar k = Real.exp (- (M *ᵥ sStar) k / μ) := fun k ↦ by
    have hLHS : Tendsto (fun lam ↦ 1 - s lam k) (𝓝[>] (1 / μ)) (𝓝 (1 - sStar k)) :=
      tendsto_const_nhds.sub (hs_lim k)
    have hRHS_arg : Tendsto (fun lam ↦ - lam * ∑ l : Fin m, M k l * s lam l)
        (𝓝[>] (1 / μ)) (𝓝 (- (M *ᵥ sStar) k / μ)) := by
      have hid : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] (1 / μ)) (𝓝 (1 / μ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hsum := tendsto_finset_sum' Finset.univ (fun l lam ↦ M k l * s lam l)
        (fun l ↦ M k l * sStar l) fun l _ ↦ tendsto_const_nhds.mul (hs_lim l)
      have hmul := hid.neg.mul hsum
      have hinv : -(1 / μ) * ∑ l : Fin m, M k l * sStar l = -(M *ᵥ sStar) k / μ := by
        simp only [Matrix.mulVec, dotProduct]; ring
      rwa [hinv] at hmul
    have hRHS := Real.continuous_exp.continuousAt.tendsto.comp hRHS_arg
    have hev_eq : ∀ᶠ lam : ℝ in 𝓝[>] (1 / μ),
        1 - s lam k = Real.exp (- lam * ∑ l : Fin m, M k l * s lam l) := by
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      have hlam_pos : 0 < lam := (one_div_pos.mpr hμ).trans hlam
      let hlamM : ∀ i j, 0 ≤ (lam • M) i j := fun i j ↦ mul_nonneg hlam_pos.le (hM i j)
      have hq : ∀ l, extinctionProb (poissonOffspring (lam • M) hlamM) l = 1 - s lam l := fun l ↦ by
        simp [s, poissonExtinctionProb_of_nonneg M hM hlam_pos.le l]
      have hqabs : ∀ l, |extinctionProb (poissonOffspring (lam • M) hlamM) l| ≤ 1 := fun l ↦ by
        have hm := extinctionProb_mem_Icc (poissonOffspring (lam • M) hlamM) l
        exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
      have hfp := congrFun (pgf_extinctionProb (poissonOffspring (lam • M) hlamM)) k
      rw [pgf_poissonOffspring (lam • M) hlamM hqabs k] at hfp
      rw [← hq k, ← hfp]; congr 1
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hq l]; ring
    exact tendsto_nhds_unique (hLHS.congr' hev_eq) hRHS
  let y : Fin m → ℝ := fun k ↦ (M *ᵥ sStar) k / μ
  have hy_nn : ∀ k, 0 ≤ y k := fun k ↦ div_nonneg
    (Matrix.mulVec_nonneg hM (fun l ↦ (hsStar_icc l).1) k) hμ.le
  have hfix' : ∀ k, 1 - sStar k = Real.exp (- y k) := fun k ↦ by
    simpa only [y, neg_div] using hfix k
  have hle_y : ∀ k, sStar k ≤ y k := fun k ↦ by
    have h1 := Real.add_one_le_exp (- y k); have h2 := hfix' k; linarith
  have hdot_eq : w ⬝ᵥ y = w ⬝ᵥ sStar := by
    calc w ⬝ᵥ y = (w ⬝ᵥ (M *ᵥ sStar)) / μ := by
          simp only [y, dotProduct, Finset.sum_div]
          exact Finset.sum_congr rfl fun k _ ↦ (mul_div_assoc _ _ _).symm
      _ = ((w ᵥ* M) ⬝ᵥ sStar) / μ := by rw [Matrix.dotProduct_mulVec]
      _ = (μ * (w ⬝ᵥ sStar)) / μ := by rw [hwM, smul_dotProduct, smul_eq_mul]
      _ = w ⬝ᵥ sStar := mul_div_cancel_left₀ _ hμ.ne'
  have hdiff_zero : ∑ k : Fin m, w k * (y k - sStar k) = 0 := by
    have : ∑ k : Fin m, w k * (y k - sStar k) = w ⬝ᵥ y - w ⬝ᵥ sStar := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [this, hdot_eq, sub_self]
  have hsStar_zero : ∀ k, sStar k = 0 := fun k ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hw j).le (sub_nonneg.mpr (hle_y j))).mp hdiff_zero k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hterm with hw0 | hys
    · exact absurd hw0 (hw k).ne'
    · have hyk : y k = sStar k := by linarith
      have hexp : Real.exp (- y k) = 1 - y k := by rw [← hfix' k, hyk]
      by_contra hne
      have hy_pos : 0 < y k := by
        by_contra hle0; exact hne (by linarith [hyk, le_antisymm (not_lt.mp hle0) (hy_nn k)])
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hy_pos.ne')]
  intro k
  have hlim_q : Tendsto (fun lam : ℝ ↦ 1 - s lam k) (𝓝[>] (1 / μ)) (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ((hsStar_zero k) ▸ hs_lim k)
  simpa [s, one_div] using hlim_q

/-- **Poisson critical continuity** for any irreducible nonnegative matrix `M`:
`poissonExtinctionProb M hM.nonneg lam k → 1` as `lam → (1 / Matrix.perronRoot M)⁺`. -/
theorem tendsto_poissonExtinctionProb_nhdsGT_of_isIrreducible {m : ℕ} [NeZero m]
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsIrreducible) :
    ∀ k, Tendsto (fun lam : ℝ ↦ poissonExtinctionProb M hM.nonneg lam k)
      (𝓝[>] (1 / Matrix.perronRoot M)) (𝓝 1) := by
  obtain ⟨r, _, v, _, _, hv, _, hvM, _⟩ := Matrix.exists_left_right_perron_eigenvectors hM
  have hr_pos := Matrix.perronRoot_pos_of_isIrreducible hM
  have hr_eq : Matrix.perronRoot M = r := by
    have hdot := Matrix.dotProduct_mulVec v M (Matrix.perronVec M)
    rw [hvM, Matrix.mulVec_perronVec hM, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at hdot
    have hvp : 0 < v ⬝ᵥ Matrix.perronVec M :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (Matrix.perronVec_pos hM i)) Finset.univ_nonempty
    exact mul_right_cancel₀ hvp.ne' hdot
  rw [hr_eq]
  exact tendsto_poissonExtinctionProb_nhdsGT_of_vecMul M hM.nonneg hv (hr_eq ▸ hr_pos) hvM

/-- Effective supercritical-threshold continuity: for `ε > 0`, some `lam > 1 / perronRoot M`
satisfies `1 - ε < poissonExtinctionProb M hM.nonneg lam k` for all `k`. -/
theorem exists_gt_inv_perronRoot_one_sub_lt {m : ℕ} [NeZero m]
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsIrreducible) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam > 1 / Matrix.perronRoot M, ∀ k, 1 - ε < poissonExtinctionProb M hM.nonneg lam k := by
  have hev : ∀ᶠ lam : ℝ in 𝓝[>] (1 / Matrix.perronRoot M),
      ∀ k : Fin m, 1 - ε < poissonExtinctionProb M hM.nonneg lam k := by
    simpa using (Finset.finite_toSet Finset.univ).eventually_all.mpr fun k _ ↦
      (tendsto_poissonExtinctionProb_nhdsGT_of_isIrreducible hM k).eventually
        (lt_mem_nhds (by linarith))
  obtain ⟨lam, hmem, hgt⟩ := (hev.and self_mem_nhdsWithin).exists; exact ⟨lam, hgt, hmem⟩

end PoissonBranching

/-! ### 6. Concrete `Fin 2` Poisson branching witnesses -/

section Witnesses

/-- Non-symmetric primitive `2 × 2` mean matrix `[[1, 2], [1, 0]]` with Perron root `2`. -/
def witnessPrimitiveMeanMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![1, 0]]

/-- Every entry of `witnessPrimitiveMeanMatrix` is nonnegative. -/
theorem witnessPrimitiveMeanMatrix_nonneg (k l : Fin 2) : 0 ≤ witnessPrimitiveMeanMatrix k l := by
  fin_cases k <;> fin_cases l <;> norm_num [witnessPrimitiveMeanMatrix]

/-- `witnessPrimitiveMeanMatrix` is positively regular with exponent `N = 2`. -/
theorem isPositivelyRegular_witnessPrimitiveMeanMatrix :
    IsPositivelyRegular witnessPrimitiveMeanMatrix := by
  refine ⟨witnessPrimitiveMeanMatrix_nonneg, 2, by norm_num, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, witnessPrimitiveMeanMatrix, Fin.sum_univ_two]

/-- `Matrix.perronRoot witnessPrimitiveMeanMatrix = 2`. -/
theorem perronRoot_witnessPrimitiveMeanMatrix :
    Matrix.perronRoot witnessPrimitiveMeanMatrix = 2 := by
  refine Matrix.perronRoot_eq_of_isIrreducible_mulVec
    isPositivelyRegular_witnessPrimitiveMeanMatrix.isIrreducible (by norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) (u := ![2, 1]) ?_
  ext i; fin_cases i <;>
    norm_num [witnessPrimitiveMeanMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Positive `Fin 2` Poisson witness for supercritical extinction: `extinctionProb ∈ (0, 1)`. -/
theorem witnessPrimitivePoisson_extinction_mem_Ioo (k : Fin 2) :
    0 < extinctionProb (poissonOffspring witnessPrimitiveMeanMatrix
        witnessPrimitiveMeanMatrix_nonneg) k ∧
      extinctionProb (poissonOffspring witnessPrimitiveMeanMatrix
        witnessPrimitiveMeanMatrix_nonneg) k < 1 := by
  set F := poissonOffspring witnessPrimitiveMeanMatrix witnessPrimitiveMeanMatrix_nonneg
  refine ⟨lt_of_lt_of_le ?_
      ((extinctionProb_def F k).symm ▸ le_ciSup (bddAbove_extinctionProbBy F k) 1),
    (thm_mbp (hasFiniteMeans_poissonOffspring _ witnessPrimitiveMeanMatrix_nonneg)
      (isNonSingular_poissonOffspring _ witnessPrimitiveMeanMatrix_nonneg)
      isPositivelyRegular_witnessPrimitiveMeanMatrix).2
      (by rw [perronRoot_witnessPrimitiveMeanMatrix]; norm_num) k⟩
  rw [extinctionProbBy_eq_pgfIter_zero, pgfIter_succ', pgfIter_zero,
    pgf_poissonOffspring _ _ (fun _ ↦ by norm_num)]
  exact Real.exp_pos _

/-- Bipartite (periodic, non-positively-regular) `2 × 2` mean matrix `[[0, 2], [2, 0]]`. -/
def witnessBipartiteMeanMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![2, 0]]

/-- Every entry of `witnessBipartiteMeanMatrix` is nonnegative. -/
theorem witnessBipartiteMeanMatrix_nonneg (k l : Fin 2) : 0 ≤ witnessBipartiteMeanMatrix k l := by
  fin_cases k <;> fin_cases l <;> norm_num [witnessBipartiteMeanMatrix]

/-- `witnessBipartiteMeanMatrix` is not positively regular. -/
theorem not_isPositivelyRegular_witnessBipartiteMeanMatrix :
    ¬ IsPositivelyRegular witnessBipartiteMeanMatrix := by
  intro ⟨_, N, _, hpos⟩
  have hpow : ∀ n : ℕ, (witnessBipartiteMeanMatrix ^ (2 * n)) 0 1 = 0 ∧
      (witnessBipartiteMeanMatrix ^ (2 * n + 1)) 0 0 = 0 := fun n ↦ by
    have hdiag : witnessBipartiteMeanMatrix ^ (2 * n) =
        ((4 : ℝ) ^ n) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hsq : witnessBipartiteMeanMatrix ^ 2 = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            norm_num [pow_two, Matrix.mul_apply, witnessBipartiteMeanMatrix, Fin.sum_univ_two]
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, ih, hsq, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, smul_smul, pow_succ]
    refine ⟨by rw [hdiag]; simp, ?_⟩
    rw [pow_succ, hdiag, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    simp [witnessBipartiteMeanMatrix]
  rcases Nat.even_or_odd' N with ⟨n, rfl | rfl⟩
  · exact lt_irrefl 0 ((hpow n).1 ▸ hpos 0 1)
  · exact lt_irrefl 0 ((hpow n).2 ▸ hpos 0 0)

/-- `witnessBipartiteMeanMatrix` is irreducible with Perron root `2`, so its Poisson branching
process satisfies `extinctionProb < 1` and critical continuity at `lam = 1 / 2`. -/
theorem witnessBipartitePoisson_properties :
    witnessBipartiteMeanMatrix.IsIrreducible ∧ Matrix.perronRoot witnessBipartiteMeanMatrix = 2 ∧
      (∀ k : Fin 2, extinctionProb (poissonOffspring witnessBipartiteMeanMatrix
        witnessBipartiteMeanMatrix_nonneg) k < 1) ∧
      (∀ k : Fin 2, Tendsto (fun lam ↦ poissonExtinctionProb witnessBipartiteMeanMatrix
        witnessBipartiteMeanMatrix_nonneg lam k) (𝓝[>] (1 / 2)) (𝓝 1)) := by
  have hirr : witnessBipartiteMeanMatrix.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos witnessBipartiteMeanMatrix_nonneg]
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨2, by norm_num, by
        simp [pow_two, Matrix.mul_apply, witnessBipartiteMeanMatrix, Fin.sum_univ_two]⟩
    · exact ⟨1, by norm_num, by simp [witnessBipartiteMeanMatrix]⟩
    · exact ⟨1, by norm_num, by simp [witnessBipartiteMeanMatrix]⟩
    · exact ⟨2, by norm_num, by
        simp [pow_two, Matrix.mul_apply, witnessBipartiteMeanMatrix, Fin.sum_univ_two]⟩
  have hroot : Matrix.perronRoot witnessBipartiteMeanMatrix = 2 := by
    refine Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) (u := ![1, 1]) ?_
    ext i; fin_cases i <;>
      simp [witnessBipartiteMeanMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcont := tendsto_poissonExtinctionProb_nhdsGT_of_isIrreducible hirr; rw [hroot] at hcont
  exact ⟨hirr, hroot,
    extinctionProb_poissonOffspring_lt_one_of_isIrreducible hirr (by rw [hroot]; norm_num), hcont⟩

/-- Joint-hypothesis non-vacuity witness for `cor_mbp` on an asymmetric 2-type model
(`a = ![1, 2]`, `c = ![![0, 1], ![1, 1 / 2]]`, `lam = 1`, `perronRoot Λ = 2`). -/
theorem witness_cor_mbp :
    let a : Fin 2 → ℝ := ![1, 2]
    let c : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 1 / 2]]
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k l ↦ a l * c k l
    let hM : ∀ k l, 0 ≤ ((1 : ℝ) • Λ) k l := fun k l ↦ by
      fin_cases k <;> fin_cases l <;> norm_num [Λ, a, c]
    ∀ k : Fin 2, extinctionProb (poissonOffspring ((1 : ℝ) • Λ) hM) k < 1 := by
  let a : Fin 2 → ℝ := ![1, 2]
  let c : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 1 / 2]]
  have ha : ∀ k, 0 < a k := fun k ↦ by fin_cases k <;> norm_num [a]
  have hc_nn : ∀ k l, 0 ≤ c k l := fun k l ↦ by fin_cases k <;> fin_cases l <;> norm_num [c]
  have hc_sym : c.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [c]
  have hconn : (collapsedAdjGraph c hc_sym).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable ⟨by decide, by norm_num [c]⟩
  have hdiag : ∃ k₀, 0 < c k₀ k₀ := ⟨1, by norm_num [c]⟩
  let Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k l ↦ a l * c k l
  have hΛ_nn : ∀ k l, 0 ≤ Λ k l := fun k l ↦ mul_nonneg (ha l).le (hc_nn k l)
  have hΛ_irr : Λ.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hΛ_nn]
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨2, by norm_num, by norm_num [pow_two, Matrix.mul_apply, Λ, a, c, Fin.sum_univ_two]⟩
    · exact ⟨1, by norm_num, by norm_num [Λ, a, c]⟩
    · exact ⟨1, by norm_num, by norm_num [Λ, a, c]⟩
    · exact ⟨1, by norm_num, by norm_num [Λ, a, c]⟩
  have hroot : Matrix.perronRoot Λ = 2 := by
    refine Matrix.perronRoot_eq_of_isIrreducible_mulVec hΛ_irr (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) (u := ![1, 1]) ?_
    ext i; fin_cases i <;> norm_num [Λ, a, c, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsup : 1 < (1 : ℝ) * Matrix.perronRoot Λ := by rw [hroot]; norm_num
  simpa only using cor_mbp ha hc_nn hc_sym hconn hdiag one_pos hsup

end Witnesses

end Papers.arxiv_2411_02898
