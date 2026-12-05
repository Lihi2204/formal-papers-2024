module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar, "Local to Global:
   Learning Dynamics and Effect of Initialization for Transformers", arXiv:2406.03072 (v1),
   https://arxiv.org/abs/2406.03072v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2406_03072.PotentialPhi
public import TauCeti.Probability.MarkovChain.Stationary

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Loss Landscape of Weight-Tied Single-Layer Transformers on Binary Markov Chains

This module formalizes under standard Lean axioms the stationary binary Markov chain data
process, the weight-tied single-layer single-head causal transformer architecture with ReLU
feed-forward network, and the global and bad local minimum theorems for the population
cross-entropy next-token prediction loss.

## Main declarations

- `stationaryPMF`, `stationaryMeasure`, `binaryMarkovKernel`, `binaryMarkovKernel_invariant`,
  `markovPathLaw`, `markovPathLaw_measurePreserving_shift`, `markovPathLaw_map_pair_succ`:
  stationary binary Markov chain `(π(p, q), P(p, q))` on `Fin 2`.
- `TransformerParams`, `ParamIdx`, `toParamEuclidean`, `embedVec`, `attnWeight`, `attnOut`,
  `ffnOut`, `logit`, `predProb`, `populationLoss`, `entropyRate_le_populationLoss`:
  Euclidean/Hilbert parameter space, weight-tied single-layer transformer forward pass, and
  population cross-entropy loss bounded below by `entropyRate`.
- `globalMinParams`, `exists_globalMin_weightTied`: explicit rank-1 global minimum matching the
  Markov transition kernel with loss equal to the entropy rate and zero gradient.
- `localMinParams`, `exists_localMin_weightTied`: explicit bad local minimum when `p + q > 1`
  predicting the stationary marginal with strictly higher loss and zero gradient.
- `nontrivial_sanity_benchmark`: concrete non-vacuity benchmark on `(d = 2, N = 3, r = 8)` with
  `p = 3 / 4`, `q = 3 / 4`.

## Source correspondence

- `arXiv:2406.03072v1`, `background.tex`: stationary binary Markov chain
  `(π(p, q), P(p, q))`, entropy rate `H(x_{n+1} | x_n)`, and marginal entropy `H(π)`.
- `arXiv:2406.03072v1`, `till_canonical.tex` (`\label{thm:globalmin_tie}`, Eqs. 8-12):
  single-layer weight-tied transformer forward pass,
  population cross-entropy loss, global minimum theorem, and bad local minimum theorem for
  `p + q > 1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_03072

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### Stationary binary Markov chain on `Fin 2` -/

section BinaryMarkovChain
/-- Stationary PMF on `Fin 2` with `0 ↦ q / (p + q)` and `1 ↦ p / (p + q)`. -/
noncomputable def stationaryPMF (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : PMF (Fin 2) :=
  PMF.ofFinset
    (fun i : Fin 2 ↦ if i = 0 then ENNReal.ofReal (q / (p + q)) else ENNReal.ofReal (p / (p + q)))
    Finset.univ
    (by
      have hpq := add_pos hp.1 hq.1; rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      rw [← ENNReal.ofReal_add (div_nonneg hq.1.le hpq.le) (div_nonneg hp.1.le hpq.le),
        ← add_div, add_comm q p, div_self hpq.ne', ENNReal.ofReal_one])
    (fun i hi ↦ absurd (Finset.mem_univ i) hi)
/-- Stationary probability measure `π(p, q)` on `Fin 2`. -/
noncomputable def stationaryMeasure (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : Measure (Fin 2) := (stationaryPMF p q hp hq).toMeasure
instance (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (stationaryMeasure p q hp hq) := by
  unfold stationaryMeasure; infer_instance
@[simp] lemma stationaryMeasure_singleton_zero (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    stationaryMeasure p q hp hq {0} = ENNReal.ofReal (q / (p + q)) := by
  rw [stationaryMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [stationaryPMF]
@[simp] lemma stationaryMeasure_singleton_one (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    stationaryMeasure p q hp hq {1} = ENNReal.ofReal (p / (p + q)) := by
  rw [stationaryMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [stationaryPMF]
@[simp] lemma stationaryMeasure_real_zero (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : (stationaryMeasure p q hp hq).real {0} = q / (p + q) := by
  rw [Measure.real, stationaryMeasure_singleton_zero,
    ENNReal.toReal_ofReal (div_nonneg hq.1.le (add_pos hp.1 hq.1).le)]
@[simp] lemma stationaryMeasure_real_one (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : (stationaryMeasure p q hp hq).real {1} = p / (p + q) := by
  rw [Measure.real, stationaryMeasure_singleton_one,
    ENNReal.toReal_ofReal (div_nonneg hp.1.le (add_pos hp.1 hq.1).le)]
/-- Transition PMF at state `i : Fin 2` with `p = P(0, 1)` and `q = P(1, 0)`. -/
noncomputable def transitionPMF (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 2) : PMF (Fin 2) :=
  PMF.ofFinset (fun j : Fin 2 ↦
      if i = 0 then (if j = 0 then ENNReal.ofReal (1 - p) else ENNReal.ofReal p)
      else (if j = 0 then ENNReal.ofReal q else ENNReal.ofReal (1 - q)))
    Finset.univ
    (by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
        Fin.sum_univ_two, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      · rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp.2.le) hp.1.le, sub_add_cancel,
          ENNReal.ofReal_one]
      · rw [← ENNReal.ofReal_add hq.1.le (sub_nonneg.mpr hq.2.le), add_sub_cancel,
          ENNReal.ofReal_one])
    (fun j hj ↦ absurd (Finset.mem_univ j) hj)
/-- Transition kernel `P(p, q)` on `Fin 2` with `0 ↦ (1 - p, p)` and `1 ↦ (q, 1 - q)`. -/
noncomputable def binaryMarkovKernel (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : Kernel (Fin 2) (Fin 2) where
  toFun i := (transitionPMF p q hp hq i).toMeasure
  measurable' := measurable_of_countable _
instance (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMarkovKernel (binaryMarkovKernel p q hp hq) :=
  ⟨fun i ↦ by change IsProbabilityMeasure (transitionPMF p q hp hq i).toMeasure; infer_instance⟩
@[simp] lemma binaryMarkovKernel_singleton (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (i j : Fin 2) :
    binaryMarkovKernel p q hp hq i {j} =
      if i = 0 then (if j = 0 then ENNReal.ofReal (1 - p) else ENNReal.ofReal p)
      else (if j = 0 then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) := by
  change (transitionPMF p q hp hq i).toMeasure {j} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; simp [transitionPMF]
@[simp] lemma binaryMarkovKernel_real_zero_zero (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : (binaryMarkovKernel p q hp hq 0).real {0} = 1 - p := by
  rw [Measure.real, binaryMarkovKernel_singleton]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le)]
@[simp] lemma binaryMarkovKernel_real_zero_one (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : (binaryMarkovKernel p q hp hq 0).real {1} = p := by
  rw [Measure.real, binaryMarkovKernel_singleton]; simp [ENNReal.toReal_ofReal hp.1.le]
@[simp] lemma binaryMarkovKernel_real_one_zero (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : (binaryMarkovKernel p q hp hq 1).real {0} = q := by
  rw [Measure.real, binaryMarkovKernel_singleton]; simp [ENNReal.toReal_ofReal hq.1.le]
@[simp] lemma binaryMarkovKernel_real_one_one (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : (binaryMarkovKernel p q hp hq 1).real {1} = 1 - q := by
  rw [Measure.real, binaryMarkovKernel_singleton]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2.le)]
/-- `stationaryMeasure p q hp hq` is invariant for `binaryMarkovKernel p q hp hq`. -/
theorem binaryMarkovKernel_invariant (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Kernel.Invariant (binaryMarkovKernel p q hp hq) (stationaryMeasure p q hp hq) := by
  rw [Kernel.Invariant]; refine Measure.ext_of_singleton fun j ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton j) (Kernel.aemeasurable _),
    lintegral_fintype, Fin.sum_univ_two]
  have hpq := add_pos hp.1 hq.1
  have h1p := sub_nonneg.mpr hp.2.le; have h1q := sub_nonneg.mpr hq.2.le
  have hπ0 := div_nonneg hq.1.le hpq.le; have hπ1 := div_nonneg hp.1.le hpq.le
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    stationaryMeasure_singleton_zero, stationaryMeasure_singleton_one,
    binaryMarkovKernel_singleton, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  · rw [← ENNReal.ofReal_mul h1p, ← ENNReal.ofReal_mul hq.1.le,
      ← ENNReal.ofReal_add (mul_nonneg h1p hπ0) (mul_nonneg hq.1.le hπ1)]
    congr 1; field_simp; ring
  · rw [← ENNReal.ofReal_mul hp.1.le, ← ENNReal.ofReal_mul h1q,
      ← ENNReal.ofReal_add (mul_nonneg hp.1.le hπ0) (mul_nonneg h1q hπ1)]
    congr 1; field_simp; ring
/-- Path law on `ℕ → Fin 2` of the stationary binary Markov chain `(π(p, q), P(p, q))`. -/
noncomputable def markovPathLaw (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : Measure (ℕ → Fin 2) :=
  TauCeti.Probability.markovChainLaw (stationaryMeasure p q hp hq) (binaryMarkovKernel p q hp hq)
instance (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (markovPathLaw p q hp hq) := by unfold markovPathLaw; infer_instance
/-- The stationary binary Markov path law is invariant under the one-sided shift. -/
theorem markovPathLaw_measurePreserving_shift (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    MeasurePreserving (TauCeti.Probability.shift (Fin 2))
      (markovPathLaw p q hp hq) (markovPathLaw p q hp hq) :=
  (binaryMarkovKernel_invariant p q hp hq).measurePreserving_shift_markovChainLaw
/-- Every one-dimensional marginal of `markovPathLaw p q hp hq` equals `stationaryMeasure`. -/
theorem markovPathLaw_map_eval (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (markovPathLaw p q hp hq).map (fun x ↦ x n) = stationaryMeasure p q hp hq := by
  have hcomp : (fun x : ℕ → Fin 2 ↦ x n) =
      (fun x : ℕ → Fin 2 ↦ x 0) ∘ (TauCeti.Probability.shift (Fin 2))^[n] := by ext x; simp
  rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) (measurable_shift_iterate n),
    ((markovPathLaw_measurePreserving_shift p q hp hq).iterate n).map_eq,
    markovPathLaw, markovChainLaw_map_eval_zero]
/-- For every `n : ℕ`, `(x n, x (n + 1))` has law `stationaryMeasure ⊗ₘ binaryMarkovKernel`. -/
theorem markovPathLaw_map_pair_succ (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (markovPathLaw p q hp hq).map (fun x ↦ (x n, x (n + 1))) =
      (stationaryMeasure p q hp hq) ⊗ₘ (binaryMarkovKernel p q hp hq) := by
  rw [markovPathLaw, TauCeti.Probability.markovChainLaw_map_pair_succ,
    ← markovPathLaw, markovPathLaw_map_eval]

end BinaryMarkovChain

/-! ### Weight-tied single-layer transformer parameter space -/

section TransformerSpace
/-- Parameter bundle of a weight-tied single-layer single-head transformer with embedding
dimension `d`, context length `N`, and feed-forward hidden width `r`. -/
@[ext] structure TransformerParams (d N r : ℕ) where
  /-- Token embedding (also tied as the output linear projection weight). -/
  e : EuclideanSpace ℝ (Fin d)
  /-- Positional embeddings at sequence positions `0, ..., N - 1`. -/
  pos : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Attention query projection matrix. -/ wQ : Matrix (Fin d) (Fin d) ℝ
  /-- Attention key projection matrix. -/ wK : Matrix (Fin d) (Fin d) ℝ
  /-- Attention value projection matrix. -/ wV : Matrix (Fin d) (Fin d) ℝ
  /-- First feed-forward weight matrix. -/ w1 : Matrix (Fin r) (Fin d) ℝ
  /-- Second feed-forward weight matrix. -/ w2 : Matrix (Fin d) (Fin r) ℝ
  /-- Output linear layer scalar bias. -/ b : ℝ
namespace TransformerParams
instance (d N r : ℕ) : Zero (TransformerParams d N r) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance (d N r : ℕ) : Add (TransformerParams d N r) := ⟨fun x y ↦ ⟨x.e + y.e, x.pos + y.pos,
  x.wQ + y.wQ, x.wK + y.wK, x.wV + y.wV, x.w1 + y.w1, x.w2 + y.w2, x.b + y.b⟩⟩
instance (d N r : ℕ) : Neg (TransformerParams d N r) :=
  ⟨fun x ↦ ⟨-x.e, -x.pos, -x.wQ, -x.wK, -x.wV, -x.w1, -x.w2, -x.b⟩⟩
instance (d N r : ℕ) : Sub (TransformerParams d N r) := ⟨fun x y ↦ ⟨x.e - y.e, x.pos - y.pos,
  x.wQ - y.wQ, x.wK - y.wK, x.wV - y.wV, x.w1 - y.w1, x.w2 - y.w2, x.b - y.b⟩⟩
instance (d N r : ℕ) : SMul ℝ (TransformerParams d N r) := ⟨fun c x ↦ ⟨c • x.e, c • x.pos,
  c • x.wQ, c • x.wK, c • x.wV, c • x.w1, c • x.w2, c • x.b⟩⟩
@[simp] lemma add_e {d N r} (x y : TransformerParams d N r) : (x + y).e = x.e + y.e := rfl
@[simp] lemma add_pos {d N r} (x y : TransformerParams d N r) : (x + y).pos = x.pos + y.pos := rfl
@[simp] lemma add_wQ {d N r} (x y : TransformerParams d N r) : (x + y).wQ = x.wQ + y.wQ := rfl
@[simp] lemma add_wK {d N r} (x y : TransformerParams d N r) : (x + y).wK = x.wK + y.wK := rfl
@[simp] lemma add_wV {d N r} (x y : TransformerParams d N r) : (x + y).wV = x.wV + y.wV := rfl
@[simp] lemma add_w1 {d N r} (x y : TransformerParams d N r) : (x + y).w1 = x.w1 + y.w1 := rfl
@[simp] lemma add_w2 {d N r} (x y : TransformerParams d N r) : (x + y).w2 = x.w2 + y.w2 := rfl
@[simp] lemma add_b {d N r} (x y : TransformerParams d N r) : (x + y).b = x.b + y.b := rfl
end TransformerParams
instance (d N r : ℕ) : AddCommGroup (TransformerParams d N r) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
instance (d N r : ℕ) : Module ℝ (TransformerParams d N r) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _
instance (d N r : ℕ) : Nontrivial (TransformerParams d N r) :=
  ⟨⟨0, ⟨0, 0, 0, 0, 0, 0, 0, 1⟩, fun h ↦ by
    have hb := congrArg TransformerParams.b h; change (0 : ℝ) = 1 at hb; norm_num at hb⟩⟩
/-- Disjoint sum indexing all real scalar coordinates of `TransformerParams d N r`. -/
abbrev ParamIdx (d N r : ℕ) : Type := Fin d ⊕ (Fin N × Fin d) ⊕ (Fin d × Fin d) ⊕
  (Fin d × Fin d) ⊕ (Fin d × Fin d) ⊕ (Fin r × Fin d) ⊕ (Fin d × Fin r) ⊕ Unit
/-- Canonical linear equivalence identifying `TransformerParams d N r` with
`EuclideanSpace ℝ (ParamIdx d N r)`. -/
def toParamEuclidean (d N r : ℕ) :
    TransformerParams d N r ≃ₗ[ℝ] EuclideanSpace ℝ (ParamIdx d N r) where
  toFun θ := WithLp.toLp 2 fun
    | .inl i => θ.e i | .inr (.inl (n, i)) => θ.pos n i
    | .inr (.inr (.inl (i, j))) => θ.wQ i j | .inr (.inr (.inr (.inl (i, j)))) => θ.wK i j
    | .inr (.inr (.inr (.inr (.inl (i, j))))) => θ.wV i j
    | .inr (.inr (.inr (.inr (.inr (.inl (i, j)))))) => θ.w1 i j
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j))))))) => θ.w2 i j
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))) => θ.b
  invFun v :=
    { e := WithLp.toLp 2 fun i ↦ v (.inl i)
      pos := fun n ↦ WithLp.toLp 2 fun i ↦ v (.inr (.inl (n, i)))
      wQ := Matrix.of fun i j ↦ v (.inr (.inr (.inl (i, j))))
      wK := Matrix.of fun i j ↦ v (.inr (.inr (.inr (.inl (i, j)))))
      wV := Matrix.of fun i j ↦ v (.inr (.inr (.inr (.inr (.inl (i, j))))))
      w1 := Matrix.of fun i j ↦ v (.inr (.inr (.inr (.inr (.inr (.inl (i, j)))))))
      w2 := Matrix.of fun i j ↦ v (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j))))))))
      b := v (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))) }
  left_inv _ := by ext i <;> rfl
  right_inv _ := by
    ext idx; rcases idx with i | ⟨n, i⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨⟩ <;> rfl
  map_add' _ _ := by
    ext idx; rcases idx with i | ⟨n, i⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨⟩ <;> rfl
  map_smul' _ _ := by
    ext idx; rcases idx with i | ⟨n, i⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨⟩ <;> rfl
noncomputable instance (d N r : ℕ) : NormedAddCommGroup (TransformerParams d N r) :=
  fast_instance% NormedAddCommGroup.induced (TransformerParams d N r)
    (EuclideanSpace ℝ (ParamIdx d N r)) (toParamEuclidean d N r).toLinearMap
    (toParamEuclidean d N r).injective
noncomputable instance (d N r : ℕ) : InnerProductSpace ℝ (TransformerParams d N r) where
  norm_smul_le c x := by
    change ‖toParamEuclidean d N r (c • x)‖ ≤ ‖c‖ * ‖toParamEuclidean d N r x‖
    rw [map_smul]; exact norm_smul_le c (toParamEuclidean d N r x)
  inner x y := ⟪toParamEuclidean d N r x, toParamEuclidean d N r y⟫_ℝ
  norm_sq_eq_re_inner x := by
    change ‖toParamEuclidean d N r x‖ ^ 2 =
      RCLike.re ⟪toParamEuclidean d N r x, toParamEuclidean d N r x⟫_ℝ
    exact norm_sq_eq_re_inner (𝕜 := ℝ) (toParamEuclidean d N r x)
  conj_inner_symm x y := inner_conj_symm (toParamEuclidean d N r x) (toParamEuclidean d N r y)
  add_left x y z := by
    change ⟪toParamEuclidean d N r (x + y), toParamEuclidean d N r z⟫_ℝ = _
    rw [map_add, inner_add_left]
  smul_left x y c := by
    change ⟪toParamEuclidean d N r (c • x), toParamEuclidean d N r y⟫_ℝ = _
    rw [map_smul, inner_smul_left]
/-- Canonical linear isometric equivalence between `TransformerParams d N r` and
`EuclideanSpace ℝ (ParamIdx d N r)`. -/
noncomputable def toParamEuclideanIsometry (d N r : ℕ) :
    TransformerParams d N r ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ParamIdx d N r) :=
  { toParamEuclidean d N r with norm_map' _ := rfl }
instance (d N r : ℕ) : FiniteDimensional ℝ (TransformerParams d N r) :=
  (toParamEuclidean d N r).symm.finiteDimensional
instance (d N r : ℕ) : CompleteSpace (TransformerParams d N r) :=
  FiniteDimensional.completeSpace ℝ (TransformerParams d N r)

end TransformerSpace

/-! ### Forward pass and population cross-entropy loss -/

section ForwardPass
/-- Matrix-vector product acting on `EuclideanSpace ℝ (Fin n)`. -/
def matVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, A i j * v j)
@[simp] lemma matVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) : matVec A v i = ∑ j : Fin n, A i j * v j := rfl
@[simp] lemma matVec_zero_left {m n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    matVec (0 : Matrix (Fin m) (Fin n) ℝ) v = 0 := by ext i; simp
@[simp] lemma matVec_zero_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matVec A 0 = 0 := by ext i; simp
lemma matVec_sub_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : matVec A (u - v) = matVec A u - matVec A v := by
  ext i; simp [mul_sub, Finset.sum_sub_distrib]
/-- Coordinatewise ReLU nonlinearity `x ↦ max x 0` on `EuclideanSpace ℝ (Fin m)`. -/
def reluVec {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ max (v i) 0)
@[simp] lemma reluVec_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    reluVec v i = max (v i) 0 := rfl
@[simp] lemma reluVec_zero {m : ℕ} : reluVec (0 : EuclideanSpace ℝ (Fin m)) = 0 := by ext i; simp
/-- Token plus positional embedding at position `n : Fin N` and binary token `bit : Fin 2`. -/
def embedVec {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (bit : Fin 2) : EuclideanSpace ℝ (Fin d) := (bit.val : ℝ) • θ.e + θ.pos n
/-- Causal prefix index inclusion `Fin (n + 1) → Fin N`. -/
def prefixIdx {N : ℕ} (n : Fin N) (i : Fin (n.1 + 1)) : Fin N :=
  ⟨i.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp i.2) n.2⟩
/-- Causal single-head self-attention weights `att_{n, i}` over prefix `seq`. -/
noncomputable def attnWeight {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) (i : Fin (n.1 + 1)) : ℝ :=
  let qn := matVec θ.wQ (embedVec θ n (seq (Fin.last n.1)))
  Finset.softmax Finset.univ (fun j : Fin (n.1 + 1) ↦
    ⟪qn, matVec θ.wK (embedVec θ (prefixIdx n j) (seq j))⟫_ℝ / Real.sqrt d) i
private lemma attnWeight_nonneg {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) (i : Fin (n.1 + 1)) : 0 ≤ attnWeight θ n seq i := by
  dsimp only [attnWeight]; exact Finset.softmax_nonneg _ _ _
private lemma sum_attnWeight {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) : ∑ i : Fin (n.1 + 1), attnWeight θ n seq i = 1 :=
  Finset.sum_softmax Finset.univ_nonempty _
/-- Residual single-head causal self-attention output `y_n`. -/
noncomputable def attnOut {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) : EuclideanSpace ℝ (Fin d) :=
  embedVec θ n (seq (Fin.last n.1)) +
    ∑ i : Fin (n.1 + 1), attnWeight θ n seq i • matVec θ.wV (embedVec θ (prefixIdx n i) (seq i))
/-- Residual ReLU feed-forward block output `z_n`. -/
noncomputable def ffnOut {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) : EuclideanSpace ℝ (Fin d) :=
  let y := attnOut θ n seq; y + matVec θ.w2 (reluVec (matVec θ.w1 y))
/-- Next-token logit `⟨θ.e, ffnOut θ n seq⟩ + θ.b` under weight-tying `a = e`. -/
noncomputable def logit {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) : ℝ := ⟪θ.e, ffnOut θ n seq⟫_ℝ + θ.b
/-- Predicted next-token probability `f_θ(x_0^n) = σ(logit θ n seq)`. -/
noncomputable def predProb {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) : ℝ := Real.sigmoid (logit θ n seq)
/-- Population cross-entropy loss `L(θ)` averaged over context positions `n : Fin N`. -/
noncomputable def populationLoss {d N r : ℕ} (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (θ : TransformerParams d N r) : ℝ :=
  -(1 / (N : ℝ)) * ∑ n : Fin N, ∫ ω : ℕ → Fin 2,
    (((ω (n.1 + 1)).val : ℝ) * Real.log (predProb θ n (fun i ↦ ω i.1)) +
      (1 - ((ω (n.1 + 1)).val : ℝ)) * Real.log (1 - predProb θ n (fun i ↦ ω i.1)))
    ∂(markovPathLaw p q hp hq)
private noncomputable def bitCrossEntropy (y z : ℝ) : ℝ :=
  -(y * Real.log (Real.sigmoid z) + (1 - y) * Real.log (1 - Real.sigmoid z))
private lemma bitCrossEntropy_sub_binEntropy_eq_klFun {κ₁ z : ℝ} (hκ₀ : 0 < κ₁) (hκ₁ : κ₁ < 1) :
    bitCrossEntropy κ₁ z - Real.binEntropy κ₁ =
      Real.sigmoid z * InformationTheory.klFun (κ₁ / Real.sigmoid z) +
        (1 - Real.sigmoid z) * InformationTheory.klFun ((1 - κ₁) / (1 - Real.sigmoid z)) := by
  have ht0 := Real.sigmoid_pos z; have ht1 := Real.sigmoid_lt_one z
  rw [InformationTheory.klFun_apply, InformationTheory.klFun_apply,
    Real.log_div hκ₀.ne' ht0.ne', Real.log_div (sub_pos.mpr hκ₁).ne' (sub_pos.mpr ht1).ne',
    bitCrossEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    Real.negMulLog]
  field_simp [ht0.ne', (sub_pos.mpr ht1).ne']; ring
private lemma binEntropy_le_bitCrossEntropy {κ₁ z : ℝ} (hκ₀ : 0 < κ₁) (hκ₁ : κ₁ < 1) :
    Real.binEntropy κ₁ ≤ bitCrossEntropy κ₁ z := by
  have hsub : 0 ≤ bitCrossEntropy κ₁ z - Real.binEntropy κ₁ := by
    rw [bitCrossEntropy_sub_binEntropy_eq_klFun hκ₀ hκ₁]
    exact add_nonneg (mul_nonneg (Real.sigmoid_nonneg z) (InformationTheory.klFun_nonneg
      (div_nonneg hκ₀.le (Real.sigmoid_nonneg z)))) (mul_nonneg (sub_nonneg.mpr
        (Real.sigmoid_le_one z)) (InformationTheory.klFun_nonneg (div_nonneg
          (sub_nonneg.mpr hκ₁.le) (sub_nonneg.mpr (Real.sigmoid_le_one z)))))
  linarith
private noncomputable def prefixPathLaw (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) : Measure (Fin m → Fin 2) :=
  (markovPathLaw p q hp hq).map (fun ω (i : Fin m) ↦ ω i.1)
private instance (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (m : ℕ) : IsProbabilityMeasure (prefixPathLaw p q hp hq m) := by
  unfold prefixPathLaw; infer_instance
private lemma measurable_prefixEval (m : ℕ) :
    Measurable (fun (ω : ℕ → Fin 2) (i : Fin m) ↦ ω i.1) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
private lemma populationLoss_eq_sum_prefix {d N r : ℕ} (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (θ : TransformerParams d N r) :
    populationLoss p q hp hq θ = (1 / (N : ℝ)) * ∑ n : Fin N, ∑ w : Fin (n.1 + 2) → Fin 2,
      (prefixPathLaw p q hp hq (n.1 + 2)).real {w} *
        bitCrossEntropy ((w (Fin.last (n.1 + 1))).val : ℝ) (logit θ n (Fin.init w)) := by
  rw [populationLoss, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  let F : (Fin (n.1 + 2) → Fin 2) → ℝ :=
    fun w ↦ bitCrossEntropy ((w (Fin.last (n.1 + 1))).val : ℝ) (logit θ n (Fin.init w))
  rw [← integral_neg]; change ∫ ω : ℕ → Fin 2, F (fun i ↦ ω i.1) ∂(markovPathLaw p q hp hq) = _
  rw [← integral_map (measurable_prefixEval (n.1 + 2)).aemeasurable
      (Measurable.aestronglyMeasurable (measurable_of_countable _)),
    integral_fintype Integrable.of_finite]
  simp only [prefixPathLaw, smul_eq_mul]; rfl
private lemma kernelRealOne_pos {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : Fin 2) : 0 < (binaryMarkovKernel p q hp hq x).real {1} := by
  fin_cases x <;> simp [hp.1, sub_pos.mpr hq.2]
private lemma kernelRealOne_lt_one {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : Fin 2) : (binaryMarkovKernel p q hp hq x).real {1} < 1 := by
  fin_cases x <;> simp [hp.2, sub_lt_self _ hq.1]
private lemma populationLoss_eq_sum_cond {d N r : ℕ} (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (θ : TransformerParams d N r) :
    populationLoss p q hp hq θ = (1 / (N : ℝ)) * ∑ n : Fin N, ∑ seq : Fin (n.1 + 1) → Fin 2,
      (prefixPathLaw p q hp hq (n.1 + 1)).real {seq} *
        bitCrossEntropy ((binaryMarkovKernel p q hp hq (seq (Fin.last n.1))).real {1})
          (logit θ n seq) := by
  rw [populationLoss, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  let G : (Fin (n.1 + 1) → Fin 2) × Fin 2 → ℝ :=
    fun p ↦ bitCrossEntropy (p.2.val : ℝ) (logit θ n p.1)
  have hm : Measurable (fun ω : ℕ → Fin 2 ↦ ((fun i : Fin (n.1 + 1) ↦ ω i.1), ω (n.1 + 1))) :=
    (measurable_prefixEval (n.1 + 1)).prodMk (measurable_pi_apply (n.1 + 1))
  rw [← integral_neg]
  change ∫ ω : ℕ → Fin 2, G ((fun i : Fin (n.1 + 1) ↦ ω i.1), ω (n.1 + 1))
      ∂(markovPathLaw p q hp hq) = _
  rw [← integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (measurable_of_countable _)),
    markovPathLaw, TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd,
    Measure.integral_compProd Integrable.of_finite, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun seq _ ↦ ?_; simp only [prefixPathLaw, markovPathLaw, smul_eq_mul]
  congr 1; rw [Kernel.comap_apply, integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  have hprob : (binaryMarkovKernel p q hp hq (seq (Fin.last n.1))).real {0} +
      (binaryMarkovKernel p q hp hq (seq (Fin.last n.1))).real {1} = 1 := by
    rcases (by omega : seq (Fin.last n.1) = 0 ∨ seq (Fin.last n.1) = 1) with h | h <;> simp [h]
  simp only [Fin.isValue, Fin.val_zero, CharP.cast_eq_zero, Fin.val_one, Nat.cast_one,
    G, bitCrossEntropy, smul_eq_mul, zero_mul, sub_zero, one_mul, sub_self, add_zero, zero_add]
  rw [show (binaryMarkovKernel p q hp hq (seq (Fin.last n.1))).real {0} =
      1 - (binaryMarkovKernel p q hp hq (seq (Fin.last n.1))).real {1} by linarith]; ring
private lemma sum_prefix_binEntropy_eq_entropyRate (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ∑ seq : Fin (n + 1) → Fin 2, (prefixPathLaw p q hp hq (n + 1)).real {seq} *
      Real.binEntropy ((binaryMarkovKernel p q hp hq (seq (Fin.last n))).real {1}) =
      entropyRate p q := by
  let f : Fin 2 → ℝ := fun b ↦ Real.binEntropy ((binaryMarkovKernel p q hp hq b).real {1})
  have hmap :
      (prefixPathLaw p q hp hq (n + 1)).map (fun seq : Fin (n + 1) → Fin 2 ↦ seq (Fin.last n)) =
        stationaryMeasure p q hp hq := by
    rw [prefixPathLaw, Measure.map_map (measurable_pi_apply _) (measurable_prefixEval (n + 1))]
    exact markovPathLaw_map_eval p q hp hq n
  rw [show ∑ seq : Fin (n + 1) → Fin 2,
        (prefixPathLaw p q hp hq (n + 1)).real {seq} * f (seq (Fin.last n)) =
      ∫ seq, f (seq (Fin.last n)) ∂(prefixPathLaw p q hp hq (n + 1)) from by
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun seq _ ↦ ?_; simp [smul_eq_mul],
    ← integral_map (measurable_pi_apply _).aemeasurable
      (Measurable.aestronglyMeasurable (measurable_of_countable _)),
    hmap, integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp only [Fin.isValue, smul_eq_mul, stationaryMeasure_real_zero, stationaryMeasure_real_one,
    f, binaryMarkovKernel_real_zero_one, binaryMarkovKernel_real_one_one,
    Real.binEntropy_one_sub, entropyRate_def, piZero_def, piOne_def]
/-- Every parameter point has population cross-entropy loss at least the Markov entropy rate. -/
theorem entropyRate_le_populationLoss {d N r : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (θ : TransformerParams d N r) : entropyRate p q ≤ populationLoss p q hp hq θ := by
  rw [populationLoss_eq_sum_cond]; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ n : Fin N, entropyRate p q ≤ ∑ seq : Fin (n.1 + 1) → Fin 2,
      (prefixPathLaw p q hp hq (n.1 + 1)).real {seq} *
        bitCrossEntropy ((binaryMarkovKernel p q hp hq (seq (Fin.last n.1))).real {1})
          (logit θ n seq) := fun n ↦ by
    rw [← sum_prefix_binEntropy_eq_entropyRate p q hp hq n.1]
    exact Finset.sum_le_sum fun seq _ ↦ mul_le_mul_of_nonneg_left
      (binEntropy_le_bitCrossEntropy (kernelRealOne_pos hp hq _) (kernelRealOne_lt_one hp hq _))
      MeasureTheory.measureReal_nonneg
  calc entropyRate p q = (1 / (N : ℝ)) * ∑ _n : Fin N, entropyRate p q := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hN0]
    _ ≤ (1 / (N : ℝ)) * ∑ n : Fin N, _ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hterm n) (by positivity)

end ForwardPass

/-! ### Global minimum construction and optimality (`thm:globalmin_tie`) -/

section GlobalMinimum
/-- Feed-forward rank-1 sign/magnitude scalar used in `globalMinParams`. -/
noncomputable def globalMinFFCoeff (p q : ℝ) : ℝ :=
  if p + q < 1 then 0 else if p + q = 1 then -1 else -2
/-- Embedding magnitude scalar used in `globalMinParams`. -/
noncomputable def globalMinEmbedScale (p q : ℝ) : ℝ :=
  let Δ := Real.log (((1 - p) * (1 - q)) / (p * q))
  if p + q < 1 then Real.sqrt Δ else if p + q = 1 then 1 else Real.sqrt (-Δ)
private lemma globalMinEmbedScale_pos {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < globalMinEmbedScale p q := by
  have h1p0 := sub_pos.mpr hp.2; have h1q0 := sub_pos.mpr hq.2
  have hratio_pos := div_pos (mul_pos h1p0 h1q0) (mul_pos hp.1 hq.1)
  rw [globalMinEmbedScale]; split_ifs with hlt heq
  · exact Real.sqrt_pos.mpr (Real.log_pos ((one_lt_div (mul_pos hp.1 hq.1)).mpr (by nlinarith)))
  · exact zero_lt_one
  · have hgt : 1 < p + q := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    exact Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg hratio_pos
      ((div_lt_one (mul_pos hp.1 hq.1)).mpr (by nlinarith))))
private lemma globalMinEmbedScale_sq_mul {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : (1 + globalMinFFCoeff p q) * (globalMinEmbedScale p q) ^ 2 =
      Real.log (((1 - p) * (1 - q)) / (p * q)) := by
  have h1p0 := sub_pos.mpr hp.2; have h1q0 := sub_pos.mpr hq.2
  have hratio_pos := div_pos (mul_pos h1p0 h1q0) (mul_pos hp.1 hq.1)
  rw [globalMinFFCoeff, globalMinEmbedScale]; split_ifs with hlt heq
  · rw [add_zero, one_mul, Real.sq_sqrt (Real.log_nonneg ((one_le_div (mul_pos hp.1 hq.1)).mpr
      (by nlinarith)))]
  · rw [show ((1 - p) * (1 - q)) / (p * q) = 1 by
      rw [show (1 - p) * (1 - q) = p * q by nlinarith, div_self (mul_pos hp.1 hq.1).ne'],
      Real.log_one]; ring
  · have hgt : 1 < p + q := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    rw [Real.sq_sqrt (neg_nonneg.mpr (Real.log_nonpos hratio_pos.le
      ((div_le_one (mul_pos hp.1 hq.1)).mpr (by nlinarith))))]; ring
/-- Explicit rank-1 weight-tied global minimum parameter configuration `θ_*`. -/
noncomputable def globalMinParams (d N r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) (p q : ℝ) :
    TransformerParams d N r :=
  let α : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  let eVal := globalMinEmbedScale p q; let cFF := globalMinFFCoeff p q; let _ := hr
  { e := eVal • α, pos := fun _ ↦ (-eVal / 2) • α, wQ := 0, wK := 0, wV := 0
    w1 := Matrix.of fun (_ : Fin r) (k : Fin d) ↦ (1 / Real.sqrt r) * α k
    w2 := Matrix.of fun (k : Fin d) (_ : Fin r) ↦ (2 * cFF / Real.sqrt r) * α k
    b := Real.log (p / (1 - p)) + eVal ^ 2 / 2 }
private lemma inner_single_zero_self (d : ℕ) (hd : 1 ≤ d) :
    ⟪EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ),
      EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)⟫_ℝ = 1 := by
  rw [EuclideanSpace.inner_single_left]; simp
lemma attnOut_globalMinParams {d N r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (p q : ℝ)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    attnOut (globalMinParams d N r hd hr p q) n seq =
      ((((seq (Fin.last n.1)).val : ℝ) - 1 / 2) * globalMinEmbedScale p q) •
        EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) := by
  simp only [attnOut, globalMinParams, matVec_zero_left, smul_zero, Finset.sum_const_zero,
    add_zero, embedVec]; rw [smul_smul, ← add_smul]; congr 1; ring
lemma matVec_w1_globalMinParams {d N r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (p q : ℝ)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) (j : Fin r) :
    matVec (globalMinParams d N r hd hr p q).w1 (attnOut (globalMinParams d N r hd hr p q) n seq) j
      = (((seq (Fin.last n.1)).val : ℝ) - 1 / 2) * globalMinEmbedScale p q / Real.sqrt r := by
  rw [attnOut_globalMinParams hd hr p q n seq, matVec_apply]
  set α : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
  have hsum : ∑ k : Fin d, α k * α k = 1 := by
    rw [show ∑ k : Fin d, α k * α k = ⟪α, α⟫_ℝ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial], inner_single_zero_self d hd]
  rw [show ∑ k : Fin d, (globalMinParams d N r hd hr p q).w1 j k *
        (((((seq (Fin.last n.1)).val : ℝ) - 1 / 2) * globalMinEmbedScale p q) • α) k =
      ((1 / Real.sqrt r) * (((seq (Fin.last n.1)).val : ℝ) - 1 / 2) *
        globalMinEmbedScale p q) * ∑ k : Fin d, α k * α k by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [globalMinParams, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]; ring,
    hsum, mul_one]; ring
lemma logit_globalMinParams {d N r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    logit (globalMinParams d N r hd hr p q) n seq =
      if seq (Fin.last n.1) = 0 then Real.log (p / (1 - p)) else Real.log ((1 - q) / q) := by
  set θ := globalMinParams d N r hd hr p q
  set α : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
  set eVal := globalMinEmbedScale p q; set cFF := globalMinFFCoeff p q
  have heVal_pos := globalMinEmbedScale_pos hp hq
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hαα := inner_single_zero_self d hd
  rcases (by omega : seq (Fin.last n.1) = 0 ∨ seq (Fin.last n.1) = 1) with hlast | hlast
  · have hy : attnOut θ n seq = (-eVal / 2) • α := by
      rw [attnOut_globalMinParams hd hr p q n seq, hlast]; congr 1; simp [eVal]; ring
    have hrelu : reluVec (matVec θ.w1 (attnOut θ n seq)) = 0 := by
      ext j; rw [reluVec_apply, matVec_w1_globalMinParams hd hr p q n seq j, hlast]
      refine max_eq_right ?_; simp only [Fin.val_zero, CharP.cast_eq_zero, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hsqrt_pos.le
    have hffn : ffnOut θ n seq = (-eVal / 2) • α := by
      change attnOut θ n seq + matVec θ.w2 (reluVec (matVec θ.w1 (attnOut θ n seq))) = _
      rw [hrelu, hy, matVec_zero_right, add_zero]
    simp only [logit, hffn, hlast, ↓reduceIte]
    change ⟪eVal • α, (-eVal / 2) • α⟫_ℝ + (Real.log (p / (1 - p)) + eVal ^ 2 / 2) = _
    rw [inner_smul_left, inner_smul_right, hαα]; simp only [conj_trivial, mul_one]; ring
  · have hy : attnOut θ n seq = (eVal / 2) • α := by
      rw [attnOut_globalMinParams hd hr p q n seq, hlast]; congr 1; simp [eVal]; ring
    have hmw1 : ∀ j : Fin r, matVec θ.w1 (attnOut θ n seq) j = eVal / (2 * Real.sqrt r) :=
      fun j ↦ by rw [matVec_w1_globalMinParams hd hr p q n seq j, hlast]; simp [eVal]; ring
    have hmw2 : matVec θ.w2 (reluVec (matVec θ.w1 (attnOut θ n seq))) = (cFF * eVal) • α := by
      ext k; rw [matVec_apply]
      have hsq := Real.mul_self_sqrt (Nat.cast_nonneg r)
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hterm : ∀ j : Fin r, θ.w2 k j * reluVec (matVec θ.w1 (attnOut θ n seq)) j =
          (cFF * eVal / (r : ℝ)) * α k := fun j ↦ by
        rw [reluVec_apply, hmw1 j, max_eq_left (by positivity)]
        simp only [θ, globalMinParams, Matrix.of_apply, cFF, eVal]
        rw [show 2 * globalMinFFCoeff p q / √↑r * α k * (globalMinEmbedScale p q / (2 * √↑r)) =
            globalMinFFCoeff p q * globalMinEmbedScale p q / (√↑r * √↑r) * α k by
          field_simp [hsqrt_pos.ne'], hsq]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hr0]
    have hffn : ffnOut θ n seq = ((1 / 2 + cFF) * eVal) • α := by
      change attnOut θ n seq + matVec θ.w2 (reluVec (matVec θ.w1 (attnOut θ n seq))) = _
      rw [hmw2, hy, ← add_smul]; congr 1; ring
    simp only [logit, hffn, hlast, Fin.isValue, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
    change ⟪eVal • α, ((1 / 2 + cFF) * eVal) • α⟫_ℝ +
        (Real.log (p / (1 - p)) + eVal ^ 2 / 2) = Real.log ((1 - q) / q)
    rw [inner_smul_left, inner_smul_right, hαα]; simp only [conj_trivial, mul_one]
    rw [show eVal * ((1 / 2 + cFF) * eVal) + (Real.log (p / (1 - p)) + eVal ^ 2 / 2) =
        (1 + globalMinFFCoeff p q) * (globalMinEmbedScale p q) ^ 2 + Real.log (p / (1 - p)) by ring,
      globalMinEmbedScale_sq_mul hp hq,
      show ((1 - p) * (1 - q)) / (p * q) = ((1 - q) / q) / (p / (1 - p)) by field_simp,
      Real.log_div (div_pos (sub_pos.mpr hq.2) hq.1).ne'
        (div_pos hp.1 (sub_pos.mpr hp.2)).ne']; ring
private lemma sigmoid_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sigmoid (Real.log (a / b)) = a / (a + b) := by
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos ha hb)]; field_simp
/-- At `globalMinParams`, the predicted next-token probability matches the Markov transition
kernel `P(x_{n+1} = 1 | x_n)`. -/
theorem predProb_globalMinParams {d N r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    predProb (globalMinParams d N r hd hr p q) n seq =
      (binaryMarkovKernel p q hp hq (seq (Fin.last n.1))).real {1} := by
  rw [predProb, logit_globalMinParams hd hr hp hq n seq]
  rcases (by omega : seq (Fin.last n.1) = 0 ∨ seq (Fin.last n.1) = 1) with hlast | hlast
  · simp only [hlast, ↓reduceIte, binaryMarkovKernel_real_zero_one]
    rw [sigmoid_log_div hp.1 (sub_pos.mpr hp.2), add_sub_cancel, div_one]
  · simp only [hlast, Fin.isValue, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
      binaryMarkovKernel_real_one_one]
    rw [sigmoid_log_div (sub_pos.mpr hq.2) hq.1, sub_add_cancel, div_one]
/-- The population loss at `globalMinParams` equals `entropyRate p q`. -/
theorem populationLoss_globalMinParams {d N r : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hr : 1 ≤ r)
    {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    populationLoss p q hp hq (globalMinParams d N r hd hr p q) = entropyRate p q := by
  rw [populationLoss_eq_sum_cond]
  have hterm : ∀ n : Fin N, ∑ seq : Fin (n.1 + 1) → Fin 2,
      (prefixPathLaw p q hp hq (n.1 + 1)).real {seq} *
        bitCrossEntropy ((binaryMarkovKernel p q hp hq (seq (Fin.last n.1))).real {1})
          (logit (globalMinParams d N r hd hr p q) n seq) = entropyRate p q := fun n ↦ by
    rw [← sum_prefix_binEntropy_eq_entropyRate p q hp hq n.1]
    refine Finset.sum_congr rfl fun seq _ ↦ ?_; congr 1
    have hsig := predProb_globalMinParams hd hr hp hq n seq
    have hsub := bitCrossEntropy_sub_binEntropy_eq_klFun
      (z := logit (globalMinParams d N r hd hr p q) n seq)
      (kernelRealOne_pos hp hq (seq (Fin.last n.1)))
      (kernelRealOne_lt_one hp hq (seq (Fin.last n.1)))
    have h1 : 1 - (binaryMarkovKernel p q hp hq (seq (Fin.last n.1))).real {1} ≠ 0 := by
      linarith [kernelRealOne_lt_one hp hq (seq (Fin.last n.1))]
    rw [predProb] at hsig
    rw [hsig, div_self (kernelRealOne_pos hp hq _).ne', div_self h1,
      InformationTheory.klFun_one, mul_zero, zero_add] at hsub; linarith
  simp_rw [hterm]; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hN0]
/-- `globalMinParams` minimizes `populationLoss` globally over `TransformerParams d N r`. -/
theorem isMinOn_globalMinParams {d N r : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hr : 1 ≤ r)
    {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (θ : TransformerParams d N r) :
    populationLoss p q hp hq (globalMinParams d N r hd hr p q) ≤ populationLoss p q hp hq θ := by
  rw [populationLoss_globalMinParams hd hN hr hp hq]
  exact entropyRate_le_populationLoss hN p q hp hq θ
private noncomputable def paramCoordCLM {d N r : ℕ} (idx : ParamIdx d N r) :
    TransformerParams d N r →L[ℝ] ℝ :=
  (EuclideanSpace.proj idx).comp (toParamEuclideanIsometry d N r).toContinuousLinearMap
private lemma differentiable_embedVec {d N r : ℕ} (n : Fin N) (bit : Fin 2) :
    Differentiable ℝ (fun θ : TransformerParams d N r ↦ embedVec θ n bit) := by
  refine differentiable_euclidean.mpr fun i ↦ ?_
  rw [show (fun θ : TransformerParams d N r ↦ embedVec θ n bit i) =
      fun θ ↦ (bit.val : ℝ) * paramCoordCLM (.inl i) θ + paramCoordCLM (.inr (.inl (n, i))) θ by
    ext θ; simp [embedVec, paramCoordCLM, toParamEuclideanIsometry, toParamEuclidean]]
  exact ((differentiable_const _).mul (paramCoordCLM _).differentiable).add
    (paramCoordCLM _).differentiable
private lemma differentiableAt_matVec_param {d N r m k : ℕ} {θ₀ : TransformerParams d N r}
    (M : TransformerParams d N r → Matrix (Fin m) (Fin k) ℝ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun θ ↦ M θ i j) θ₀)
    (v : TransformerParams d N r → EuclideanSpace ℝ (Fin k)) (hv : DifferentiableAt ℝ v θ₀) :
    DifferentiableAt ℝ (fun θ ↦ matVec (M θ) (v θ)) θ₀ := by
  refine differentiableAt_euclidean.mpr fun i ↦ ?_
  rw [show (fun θ ↦ matVec (M θ) (v θ) i) = fun θ ↦ ∑ j : Fin k, M θ i j * v θ j by ext; simp]
  exact DifferentiableAt.fun_sum fun j _ ↦
    (hM i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp θ₀ hv)
private lemma differentiable_attnOut {d N r : ℕ} (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    Differentiable ℝ (fun θ : TransformerParams d N r ↦ attnOut θ n seq) := by
  let score : TransformerParams d N r → Fin (n.1 + 1) → ℝ := fun θ j ↦
    ⟪matVec θ.wQ (embedVec θ n (seq (Fin.last n.1))),
      matVec θ.wK (embedVec θ (prefixIdx n j) (seq j))⟫_ℝ / Real.sqrt d
  have hq : Differentiable ℝ (fun θ : TransformerParams d N r ↦
      matVec θ.wQ (embedVec θ n (seq (Fin.last n.1)))) := fun θ ↦
    differentiableAt_matVec_param (fun θ ↦ θ.wQ)
      (fun a b ↦ (paramCoordCLM (.inr (.inr (.inl (a, b))))).differentiableAt)
      _ (differentiable_embedVec n (seq (Fin.last n.1)) θ)
  have hscore : ∀ j, Differentiable ℝ (fun θ : TransformerParams d N r ↦ score θ j) := fun j ↦ by
    have hk : Differentiable ℝ (fun θ : TransformerParams d N r ↦
        matVec θ.wK (embedVec θ (prefixIdx n j) (seq j))) := fun θ ↦
      differentiableAt_matVec_param (fun θ ↦ θ.wK)
        (fun a b ↦ (paramCoordCLM (.inr (.inr (.inr (.inl (a, b)))))).differentiableAt)
        _ (differentiable_embedVec _ (seq j) θ)
    simpa only [score, div_eq_mul_inv] using (hq.inner ℝ hk).fun_mul (differentiable_const _)
  have hexp : ∀ j, Differentiable ℝ (fun θ ↦ Real.exp (score θ j)) := fun j ↦ (hscore j).exp
  have hden := Differentiable.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hexp j
  have hw : ∀ i, Differentiable ℝ (fun θ ↦ attnWeight θ n seq i) := fun i ↦ by
    rw [show (fun θ ↦ attnWeight θ n seq i) = fun θ ↦
        Real.exp (score θ i) * (∑ j, Real.exp (score θ j))⁻¹ by
      ext θ; simp [attnWeight, score, Finset.softmax_apply, div_eq_mul_inv]]
    exact fun θ ↦ (hexp i θ).fun_mul ((hden θ).fun_inv
      (Finset.sum_exp_pos Finset.univ_nonempty _).ne')
  exact (differentiable_embedVec n (seq (Fin.last n.1))).add
    (Differentiable.fun_sum fun i _ ↦ (hw i).smul fun θ ↦ differentiableAt_matVec_param
      (fun θ ↦ θ.wV) (fun a b ↦ (paramCoordCLM
        (.inr (.inr (.inr (.inr (.inl (a, b))))))).differentiableAt)
      _ (differentiable_embedVec _ (seq i) θ))
private lemma differentiableAt_logit_globalMinParams {d N r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    DifferentiableAt ℝ (fun θ ↦ logit θ n seq) (globalMinParams d N r hd hr p q) := by
  set θ₀ := globalMinParams d N r hd hr p q
  have hy := differentiable_attnOut (d := d) (N := N) (r := r) n seq
  have hw1y : Differentiable ℝ (fun θ : TransformerParams d N r ↦ matVec θ.w1 (attnOut θ n seq)) :=
    fun θ ↦ differentiableAt_matVec_param (fun θ ↦ θ.w1)
      (fun a b ↦ (paramCoordCLM (.inr (.inr (.inr (.inr (.inr (.inl (a, b)))))))).differentiableAt)
      _ (hy θ)
  have hrelu : DifferentiableAt ℝ
      (fun θ : TransformerParams d N r ↦ reluVec (matVec θ.w1 (attnOut θ n seq))) θ₀ := by
    refine differentiableAt_euclidean.mpr fun j ↦ ?_
    have hcoord : Differentiable ℝ (fun θ ↦ matVec θ.w1 (attnOut θ n seq) j) :=
      fun θ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp θ (hw1y θ)
    have hcont := hcoord.continuous.continuousAt (x := θ₀)
    have hval := matVec_w1_globalMinParams hd hr p q n seq j
    have heVal_pos := globalMinEmbedScale_pos hp hq
    have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rcases (by omega : seq (Fin.last n.1) = 0 ∨ seq (Fin.last n.1) = 1) with hlast | hlast
    · have hlt : matVec θ₀.w1 (attnOut θ₀ n seq) j < 0 := by
        rw [hval, hlast]; simp only [Fin.val_zero, CharP.cast_eq_zero, zero_sub]
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) heVal_pos) hsqrt_pos
      exact (differentiableAt_const _).congr_of_eventuallyEq
        ((hcont.eventually_lt continuousAt_const hlt).mono fun θ hθ ↦ by
          change max (matVec θ.w1 (attnOut θ n seq) j) 0 = 0; exact max_eq_right hθ.le)
    · have hgt : 0 < matVec θ₀.w1 (attnOut θ₀ n seq) j := by
        rw [hval, hlast]; simp only [Fin.val_one, Nat.cast_one]; positivity
      exact (hcoord θ₀).congr_of_eventuallyEq
        ((continuousAt_const.eventually_lt hcont hgt).mono fun θ hθ ↦ by
          change max (matVec θ.w1 (attnOut θ n seq) j) 0 = matVec θ.w1 (attnOut θ n seq) j
          exact max_eq_left hθ.le)
  have hw2 : DifferentiableAt ℝ
      (fun θ : TransformerParams d N r ↦ matVec θ.w2 (reluVec (matVec θ.w1 (attnOut θ n seq))))
      θ₀ := differentiableAt_matVec_param (fun θ ↦ θ.w2) (fun a b ↦ (paramCoordCLM
      (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b))))))))).differentiableAt) _ hrelu
  have he : DifferentiableAt ℝ (fun θ : TransformerParams d N r ↦ θ.e) θ₀ :=
    differentiableAt_euclidean.mpr fun i ↦ (paramCoordCLM (.inl i)).differentiableAt
  exact (he.inner ℝ ((hy θ₀).add hw2)).add
    (paramCoordCLM (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))).differentiableAt
/-- `populationLoss` is differentiable at `globalMinParams` and has gradient `0` there. -/
theorem hasGradientAt_globalMinParams {d N r : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hr : 1 ≤ r)
    {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasGradientAt (populationLoss p q hp hq) 0 (globalMinParams d N r hd hr p q) := by
  set θ₀ := globalMinParams d N r hd hr p q
  have hdiff : DifferentiableAt ℝ (populationLoss p q hp hq) θ₀ := by
    rw [show populationLoss (d := d) (N := N) (r := r) p q hp hq = fun θ ↦
        (1 / (N : ℝ)) * ∑ n : Fin N, ∑ w : Fin (n.1 + 2) → Fin 2,
          (prefixPathLaw p q hp hq (n.1 + 2)).real {w} *
            bitCrossEntropy ((w (Fin.last (n.1 + 1))).val : ℝ)
              (logit (d := d) (N := N) (r := r) θ n (Fin.init w)) from
      funext (populationLoss_eq_sum_prefix p q hp hq)]
    refine (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun n _ ↦
      DifferentiableAt.fun_sum fun w _ ↦ (differentiableAt_const _).mul ?_)
    have hsig : DifferentiableAt ℝ
        (fun θ : TransformerParams d N r ↦ Real.sigmoid (logit θ n (Fin.init w))) θ₀ :=
      differentiableAt_sigmoid.comp θ₀ (differentiableAt_logit_globalMinParams hd hr hp hq n _)
    have h1sig_pos := sub_pos.mpr (Real.sigmoid_lt_one (logit θ₀ n (Fin.init w)))
    exact (((differentiableAt_const _).mul (hsig.log (Real.sigmoid_pos _).ne')).add
      ((differentiableAt_const _).mul
        (((differentiableAt_const _).sub hsig).log h1sig_pos.ne'))).neg
  have hmin : IsLocalMin (populationLoss p q hp hq) θ₀ :=
    Filter.Eventually.of_forall (isMinOn_globalMinParams hd hN hr hp hq)
  have hgrad := hdiff.hasGradientAt
  have hgrad0 : gradient (populationLoss p q hp hq) θ₀ = 0 := by
    rw [gradient, hmin.hasFDerivAt_eq_zero hdiff.hasFDerivAt, map_zero]
  rwa [hgrad0] at hgrad

/-- **Global minimum theorem for weight-tied single-layer transformers**: for every
`(p, q) ∈ (0, 1)²` and dimensions `d, N, r ≥ 1`, there exists an explicit parameter
configuration `θ_*` minimizing `populationLoss`, matching the Markov kernel
`P(x_{n+1} = 1 | x_n)`, achieving `populationLoss = entropyRate p q`, and having
gradient `0`. -/
theorem exists_globalMin_weightTied (d N r : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) (hr : 1 ≤ r)
    (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ θStar : TransformerParams d N r,
      (∀ θ : TransformerParams d N r,
        populationLoss p q hp hq θStar ≤ populationLoss p q hp hq θ) ∧
      (∀ (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2),
        predProb θStar n seq = (binaryMarkovKernel p q hp hq (seq (Fin.last n.1))).real {1}) ∧
      populationLoss p q hp hq θStar = entropyRate p q ∧
      HasGradientAt (populationLoss p q hp hq) 0 θStar :=
  ⟨globalMinParams d N r hd hr p q, isMinOn_globalMinParams hd hN hr hp hq,
    predProb_globalMinParams hd hr hp hq, populationLoss_globalMinParams hd hN hr hp hq,
    hasGradientAt_globalMinParams hd hN hr hp hq⟩

end GlobalMinimum

/-! ### Bad local minimum when `p + q > 1` (`thm:localmin_tie`) -/

section LocalMinimum
/-- Explicit bad local minimum `θ_π`: all weights zero except `b = log(p / q)`. -/
noncomputable def localMinParams (d N r : ℕ) (p q : ℝ) : TransformerParams d N r :=
  ⟨0, 0, 0, 0, 0, 0, 0, Real.log (p / q)⟩
lemma logit_localMinParams {d N r : ℕ} (p q : ℝ) (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    logit (localMinParams d N r p q) n seq = Real.log (p / q) := by
  simp [logit, localMinParams, ffnOut, attnOut, embedVec]
/-- At `localMinParams`, the predicted next-token probability equals the stationary marginal
`p / (p + q)`. -/
theorem predProb_localMinParams {d N r : ℕ} (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    predProb (localMinParams d N r p q) n seq = p / (p + q) := by
  rw [predProb, logit_localMinParams, sigmoid_log_div hp.1 hq.1]
/-- The population loss at `localMinParams` equals `marginalEntropy p q`. -/
theorem populationLoss_localMinParams {d N r : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    populationLoss p q hp hq (localMinParams d N r p q) = marginalEntropy p q := by
  rw [populationLoss]; have hsum_pos := add_pos hp.1 hq.1
  have h1sub : 1 - p / (p + q) = q / (p + q) := by field_simp; ring
  have hterm : ∀ n : Fin N, ∫ ω : ℕ → Fin 2,
      (((ω (n.1 + 1)).val : ℝ) * Real.log (predProb (localMinParams d N r p q) n (fun i ↦ ω i.1)) +
        (1 - ((ω (n.1 + 1)).val : ℝ)) *
          Real.log (1 - predProb (localMinParams d N r p q) n (fun i ↦ ω i.1)))
        ∂(markovPathLaw p q hp hq) = -marginalEntropy p q := fun n ↦ by
    simp_rw [predProb_localMinParams p q hp hq n]
    let g : Fin 2 → ℝ := fun y ↦
      (y.val : ℝ) * Real.log (p / (p + q)) + (1 - (y.val : ℝ)) * Real.log (1 - p / (p + q))
    change ∫ ω : ℕ → Fin 2, g (ω (n.1 + 1)) ∂(markovPathLaw p q hp hq) = _
    rw [← integral_map (measurable_pi_apply (n.1 + 1)).aemeasurable
        (Measurable.aestronglyMeasurable (measurable_of_countable _)),
      markovPathLaw_map_eval, integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp only [Fin.isValue, smul_eq_mul, stationaryMeasure_real_zero, stationaryMeasure_real_one,
      g, Fin.val_zero, CharP.cast_eq_zero, zero_mul, sub_zero, one_mul, zero_add, Fin.val_one,
      Nat.cast_one, sub_self, add_zero, marginalEntropy_def, piOne_def,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1sub, Real.negMulLog]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hN0]
private noncomputable def matFrobNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2)
private lemma norm_matVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖matVec A v‖ ≤ matFrobNorm A * ‖v‖ := by
  have hsq : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).mp ?_
  change ‖matVec A v‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) * ‖v‖) ^ 2
  rw [mul_pow, hsq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [matVec_apply]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun j ↦ v j)
private lemma sum_sq_map_le_norm_sq {d N r : ℕ} {ι : Type*} [Fintype ι]
    (f : ι ↪ ParamIdx d N r) (θ : TransformerParams d N r) :
    ∑ x : ι, (toParamEuclidean d N r θ (f x)) ^ 2 ≤ ‖θ‖ ^ 2 := by
  classical
  change ∑ x : ι, (toParamEuclidean d N r θ (f x)) ^ 2 ≤ ‖toParamEuclidean d N r θ‖ ^ 2
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_image
    (f := fun idx ↦ (toParamEuclidean d N r θ idx) ^ 2) (fun a _ b _ h ↦ f.injective h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
private lemma norm_e_le {d N r : ℕ} (θ : TransformerParams d N r) : ‖θ.e‖ ≤ ‖θ‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.real_norm_sq_eq]; exact sum_sq_map_le_norm_sq ⟨Sum.inl, Sum.inl_injective⟩ θ)
private lemma norm_pos_le {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N) :
    ‖θ.pos n‖ ≤ ‖θ‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact sum_sq_map_le_norm_sq ⟨fun i ↦ .inr (.inl (n, i)), fun _ _ h ↦ by simpa using h⟩ θ)
private lemma abs_b_le {d N r : ℕ} (θ : TransformerParams d N r) : |θ.b| ≤ ‖θ‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_; rw [sq_abs]
  let f : Unit ↪ ParamIdx d N r :=
    ⟨fun _ ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))), fun _ _ _ ↦ rfl⟩
  have h := sum_sq_map_le_norm_sq f θ
  rwa [Fintype.sum_unique (fun x : Unit ↦ (toParamEuclidean d N r θ (f x)) ^ 2)] at h
private lemma matFrobNorm_le_of_embed {d N r m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (θ : TransformerParams d N r) (f : Fin m × Fin k ↪ ParamIdx d N r)
    (hf : ∀ i j, toParamEuclidean d N r θ (f (i, j)) = A i j) : matFrobNorm A ≤ ‖θ‖ := by
  have hsq : Real.sqrt (∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp ?_
  change Real.sqrt (∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2) ^ 2 ≤ ‖θ‖ ^ 2
  rw [hsq, ← Fintype.sum_prod_type', show ∑ p : Fin m × Fin k, (A p.1 p.2) ^ 2 =
      ∑ p : Fin m × Fin k, (toParamEuclidean d N r θ (f p)) ^ 2 from
      Finset.sum_congr rfl fun p _ ↦ by rw [hf p.1 p.2]]
  exact sum_sq_map_le_norm_sq f θ
private lemma matFrobNorm_wQ_le {d N r} (θ : TransformerParams d N r) : matFrobNorm θ.wQ ≤ ‖θ‖ :=
  matFrobNorm_le_of_embed θ.wQ θ ⟨fun p ↦ .inr (.inr (.inl p)), fun _ _ h ↦ by simpa using h⟩
    fun _ _ ↦ rfl
private lemma matFrobNorm_wK_le {d N r} (θ : TransformerParams d N r) : matFrobNorm θ.wK ≤ ‖θ‖ :=
  matFrobNorm_le_of_embed θ.wK θ ⟨fun p ↦ .inr (.inr (.inr (.inl p))),
    fun _ _ h ↦ by simpa using h⟩ fun _ _ ↦ rfl
private lemma matFrobNorm_wV_le {d N r} (θ : TransformerParams d N r) : matFrobNorm θ.wV ≤ ‖θ‖ :=
  matFrobNorm_le_of_embed θ.wV θ ⟨fun p ↦ .inr (.inr (.inr (.inr (.inl p)))),
    fun _ _ h ↦ by simpa using h⟩ fun _ _ ↦ rfl
private lemma matFrobNorm_w1_le {d N r} (θ : TransformerParams d N r) : matFrobNorm θ.w1 ≤ ‖θ‖ :=
  matFrobNorm_le_of_embed θ.w1 θ ⟨fun p ↦ .inr (.inr (.inr (.inr (.inr (.inl p))))),
    fun _ _ h ↦ by simpa using h⟩ fun _ _ ↦ rfl
private lemma matFrobNorm_w2_le {d N r} (θ : TransformerParams d N r) : matFrobNorm θ.w2 ≤ ‖θ‖ :=
  matFrobNorm_le_of_embed θ.w2 θ ⟨fun p ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))),
    fun _ _ h ↦ by simpa using h⟩ fun _ _ ↦ rfl
private lemma sum_abs_softmax_sub_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (f g : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hfg : ∀ j, |f j - g j| ≤ ε) :
    ∑ i, |Finset.softmax Finset.univ f i - Finset.softmax Finset.univ g i| ≤ 4 * ε := by
  let p := Finset.softmax Finset.univ f; let q := Finset.softmax Finset.univ g
  have hZf_pos := Finset.sum_exp_pos Finset.univ_nonempty f
  have hZ_upper : ∑ j : ι, Real.exp (f j) ≤ Real.exp ε * ∑ j : ι, Real.exp (g j) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hfg j)).2])
  have hp_lower : ∀ i, Real.exp (-2 * ε) * q i ≤ p i := fun i ↦ by
    have hnum : Real.exp (-ε) * Real.exp (g i) ≤ Real.exp (f i) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hfg i)).1])
    have hdiv := div_le_div₀ (by positivity) hnum hZf_pos hZ_upper
    dsimp [p, q]; rw [Finset.softmax_apply, Finset.softmax_apply]
    exact (by rw [show (-2 * ε : ℝ) = -ε + (-ε) by ring, Real.exp_add, Real.exp_neg]; field_simp :
      Real.exp (-2 * ε) * (Real.exp (g i) / ∑ j : ι, Real.exp (g j)) =
        (Real.exp (-ε) * Real.exp (g i)) / (Real.exp ε * ∑ j : ι, Real.exp (g j))) ▸ hdiv
  have hpos_part : ∀ i, max (q i - p i) 0 ≤ 2 * ε * q i := fun i ↦ by
    have hq_nn := Finset.softmax_nonneg Finset.univ g i
    exact max_le ((by linarith [hp_lower i] : q i - p i ≤ (1 - Real.exp (-2 * ε)) * q i).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-2 * ε)]) hq_nn))
      (mul_nonneg (by positivity) hq_nn)
  have habs_eq : ∀ i, |p i - q i| = (p i - q i) + 2 * max (q i - p i) 0 := fun i ↦ by
    rcases le_total (p i) (q i) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  change ∑ i, |p i - q i| ≤ 4 * ε; simp_rw [habs_eq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_softmax Finset.univ_nonempty f,
    Finset.sum_softmax Finset.univ_nonempty g, sub_self, zero_add, ← Finset.mul_sum]
  calc 2 * ∑ i : ι, max (q i - p i) 0 ≤ 2 * ∑ i : ι, 2 * ε * q i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpos_part i) (by norm_num)
    _ = 4 * ε := by rw [← Finset.mul_sum, Finset.sum_softmax Finset.univ_nonempty g]; ring
private lemma norm_reluVec_sub_le {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    ‖reluVec u - reluVec v‖ ≤ ‖u - v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change (max (u i) 0 - max (v i) 0) ^ 2 ≤ (u i - v i) ^ 2
  rcases le_total (u i) 0 with hu | hu <;> rcases le_total (v i) 0 with hv | hv
  · rw [max_eq_right hu, max_eq_right hv, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
  · rw [max_eq_right hu, max_eq_left hv]; nlinarith
  · rw [max_eq_left hu, max_eq_right hv]; nlinarith
  · rw [max_eq_left hu, max_eq_left hv]
private lemma norm_reluVec_le {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) : ‖reluVec u‖ ≤ ‖u‖ := by
  simpa only [reluVec_zero, sub_zero] using norm_reluVec_sub_le u 0
private lemma hasDerivAt_bitCrossEntropy (y z : ℝ) :
    HasDerivAt (bitCrossEntropy y) (Real.sigmoid z - y) z := by
  have hsig := Real.hasDerivAt_sigmoid z
  have h1 : HasDerivAt (fun u ↦ Real.log (Real.sigmoid u)) (1 - Real.sigmoid z) z := by
    convert hsig.log (Real.sigmoid_pos z).ne' using 1; field_simp [(Real.sigmoid_pos z).ne']
  have h0 : HasDerivAt (fun u ↦ Real.log (1 - Real.sigmoid u)) (-Real.sigmoid z) z := by
    have h1s : HasDerivAt (fun u ↦ 1 - Real.sigmoid u)
        (-(Real.sigmoid z * (1 - Real.sigmoid z))) z := by
      convert (hasDerivAt_const z 1).sub hsig using 1; ring
    have h1p := sub_pos.mpr (Real.sigmoid_lt_one z)
    convert h1s.log h1p.ne' using 1; field_simp [h1p.ne']
  change HasDerivAt (fun u ↦ -(y * Real.log (Real.sigmoid u) +
    (1 - y) * Real.log (1 - Real.sigmoid u))) _ z
  convert ((h1.const_mul y).add (h0.const_mul (1 - y))).neg using 1; ring
private lemma sigmoid_mvt_slope {a c : ℝ} (hac : a ≠ c) : ∃ ξ : ℝ,
    Real.sigmoid c - Real.sigmoid a = (Real.sigmoid ξ * (1 - Real.sigmoid ξ)) * (c - a) := by
  have hcont : Continuous Real.sigmoid :=
    continuous_iff_continuousAt.mpr fun x ↦ (Real.hasDerivAt_sigmoid x).continuousAt
  rcases lt_or_gt_of_ne hac with hlt | hgt
  · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Real.sigmoid _ hlt
      hcont.continuousOn fun x _ ↦ Real.hasDerivAt_sigmoid x
    exact ⟨ξ, by rw [hξ]; field_simp [sub_ne_zero.mpr hlt.ne']⟩
  · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Real.sigmoid _ hgt
      hcont.continuousOn fun x _ ↦ Real.hasDerivAt_sigmoid x
    refine ⟨ξ, ?_⟩; rw [hξ]; have h1 := sub_ne_zero.mpr hgt.ne'; field_simp [h1]; ring
private lemma bitCrossEntropy_taylor_bounds (y a δ : ℝ) :
    0 ≤ bitCrossEntropy y (a + δ) - bitCrossEntropy y a - (Real.sigmoid a - y) * δ ∧
      |bitCrossEntropy y (a + δ) - bitCrossEntropy y a - (Real.sigmoid a - y) * δ| ≤
        (1 / 8) * δ ^ 2 := by
  let φ : ℝ → ℝ :=
    fun t ↦ bitCrossEntropy y t - bitCrossEntropy y a - (Real.sigmoid a - y) * (t - a)
  let φ' : ℝ → ℝ := fun t ↦ Real.sigmoid t - Real.sigmoid a
  let ψ : ℝ → ℝ := fun t ↦ (t - a) ^ 2; let ψ' : ℝ → ℝ := fun t ↦ 2 * (t - a)
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h2 : HasDerivAt (fun x : ℝ ↦ (Real.sigmoid a - y) * (x - a)) (Real.sigmoid a - y) t := by
      convert ((hasDerivAt_id' t).sub_const a).const_mul (Real.sigmoid a - y) using 1; ring
    convert ((hasDerivAt_bitCrossEntropy y t).sub_const (bitCrossEntropy y a)).sub h2 using 1
    dsimp [φ']; ring
  have hψ : ∀ t, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    convert ((hasDerivAt_id' t).sub_const a).fun_pow 2 using 1; dsimp [ψ']; ring
  have hφ_c := continuous_iff_continuousAt.mpr fun t ↦ (hφ t).continuousAt
  have hψ_c := continuous_iff_continuousAt.mpr fun t ↦ (hψ t).continuousAt
  have hslope : ∀ {c : ℝ}, c ≠ a → (ψ (a + δ) - ψ a) * φ' c = (φ (a + δ) - φ a) * ψ' c →
      ∃ ξ : ℝ, φ (a + δ) = (Real.sigmoid ξ * (1 - Real.sigmoid ξ) / 2) * δ ^ 2 := by
    intro c hca hcmvt; obtain ⟨ξ, hsig⟩ := sigmoid_mvt_slope hca.symm; refine ⟨ξ, ?_⟩
    rw [show φ a = 0 by simp [φ], show ψ a = 0 by simp [ψ], show ψ (a + δ) = δ ^ 2 by simp [ψ],
      sub_zero, sub_zero] at hcmvt; dsimp [φ', ψ'] at hcmvt; rw [hsig] at hcmvt
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      (Real.sigmoid ξ * (1 - Real.sigmoid ξ) / 2 * δ ^ 2 - φ (a + δ)) * (c - a) = 0)).resolve_right
      (sub_ne_zero.mpr hca))).symm
  have hex : ∃ ξ : ℝ, φ (a + δ) = (Real.sigmoid ξ * (1 - Real.sigmoid ξ) / 2) * δ ^ 2 := by
    rcases lt_trichotomy δ 0 with hlt | rfl | hgt
    · obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' (by linarith : a + δ < a)
        hφ_c.continuousOn (fun x _ ↦ hφ x) ψ ψ' hψ_c.continuousOn (fun x _ ↦ hψ x)
      exact hslope hc.2.ne (by linarith)
    · exact ⟨a, by simp [φ]⟩
    · obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' (by linarith : a < a + δ)
        hφ_c.continuousOn (fun x _ ↦ hφ x) ψ ψ' hψ_c.continuousOn (fun x _ ↦ hψ x)
      exact hslope hc.1.ne' hcmvt
  obtain ⟨ξ, hξ⟩ := hex
  have hnn : 0 ≤ (Real.sigmoid ξ * (1 - Real.sigmoid ξ) / 2) * δ ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (Real.sigmoid_nonneg ξ)
      (sub_nonneg.mpr (Real.sigmoid_le_one ξ))) (by norm_num)) (sq_nonneg δ)
  rw [show bitCrossEntropy y (a + δ) - bitCrossEntropy y a - (Real.sigmoid a - y) * δ =
      (Real.sigmoid ξ * (1 - Real.sigmoid ξ) / 2) * δ ^ 2 by simpa [φ] using hξ]
  have hup : Real.sigmoid ξ * (1 - Real.sigmoid ξ) / 2 ≤ 1 / 8 := by
    nlinarith [sq_nonneg (2 * Real.sigmoid ξ - 1)]
  exact ⟨hnn, by rw [abs_of_nonneg hnn]; exact mul_le_mul_of_nonneg_right hup (sq_nonneg δ)⟩
private lemma norm_embedVec_pert_le {d N r : ℕ} (θ δθ : TransformerParams d N r)
    (he : θ.e = δθ.e) (hpos : θ.pos = δθ.pos) (m : Fin N) (bit : Fin 2) :
    ‖embedVec θ m bit‖ ≤ 2 * ‖δθ‖ := by
  rw [embedVec, he, hpos]; have hb1 : |(bit.val : ℝ)| ≤ 1 := by fin_cases bit <;> simp
  calc ‖(bit.val : ℝ) • δθ.e + δθ.pos m‖ ≤ |(bit.val : ℝ)| * ‖δθ.e‖ + ‖δθ.pos m‖ :=
        (norm_add_le _ _).trans (add_le_add_left (by rw [norm_smul, Real.norm_eq_abs]) _)
    _ ≤ 1 * ‖δθ‖ + ‖δθ‖ :=
        add_le_add (mul_le_mul hb1 (norm_e_le δθ) (norm_nonneg _) zero_le_one) (norm_pos_le δθ m)
    _ = 2 * ‖δθ‖ := by ring
private lemma localMinParams_add_fields {d N r : ℕ} (p q : ℝ) {θ δθ : TransformerParams d N r}
    (hθ : θ = localMinParams d N r p q + δθ) :
    θ.e = δθ.e ∧ θ.pos = δθ.pos ∧ θ.wQ = δθ.wQ ∧ θ.wK = δθ.wK ∧ θ.wV = δθ.wV ∧
      θ.w1 = δθ.w1 ∧ θ.w2 = δθ.w2 ∧ θ.b = Real.log (p / q) + δθ.b := by
  subst hθ; simp [localMinParams]
private lemma abs_deltaLogit_sub_main_aux {d N r : ℕ} (hd : 1 ≤ d) (p q : ℝ)
    (δθ : TransformerParams d N r) (hδθ : ‖δθ‖ ≤ 1)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    let θ := localMinParams d N r p q + δθ
    |(logit θ n seq - logit θ n (fun _ ↦ 0)) - ((seq (Fin.last n.1)).val : ℝ) * ‖δθ.e‖ ^ 2| ≤
      27 * ‖δθ‖ * ‖δθ.e‖ ^ 2 := by
  intro θ
  obtain ⟨he, hpos, hwQ, hwK, hwV, hw1, hw2, _⟩ := localMinParams_add_fields p q (rfl : θ = _)
  set seq₀ : Fin (n.1 + 1) → Fin 2 := fun _ ↦ 0
  have hxdiff : ∀ m bit, embedVec θ m bit - embedVec θ m 0 = (bit.val : ℝ) • δθ.e := fun m bit ↦ by
    simp [embedVec, he, hpos]
  have hxdiff_norm : ∀ m bit, ‖embedVec θ m bit - embedVec θ m 0‖ ≤ ‖δθ.e‖ := fun m bit ↦ by
    rw [hxdiff, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (by fin_cases bit <;> simp)
  have hx0_norm : ∀ m, ‖embedVec θ m 0‖ ≤ ‖δθ‖ := fun m ↦ by simp [embedVec, hpos, norm_pos_le]
  let score : (Fin (n.1 + 1) → Fin 2) → Fin (n.1 + 1) → ℝ := fun s j ↦
    ⟪matVec θ.wQ (embedVec θ n (s (Fin.last n.1))),
      matVec θ.wK (embedVec θ (prefixIdx n j) (s j))⟫_ℝ / Real.sqrt d
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simpa using Real.sqrt_le_sqrt this
  have hscore_diff : ∀ j, |score seq j - score seq₀ j| ≤ 3 * ‖δθ‖ ^ 3 * ‖δθ.e‖ := fun j ↦ by
    let q1 := matVec δθ.wQ (embedVec θ n (seq (Fin.last n.1)))
    let q0 := matVec δθ.wQ (embedVec θ n (seq₀ (Fin.last n.1)))
    let k1 := matVec δθ.wK (embedVec θ (prefixIdx n j) (seq j))
    let k0 := matVec δθ.wK (embedVec θ (prefixIdx n j) (seq₀ j))
    have hq_diff : ‖q1 - q0‖ ≤ ‖δθ‖ * ‖δθ.e‖ := by
      dsimp [q1, q0]; rw [← matVec_sub_right]; exact (norm_matVec_le _ _).trans
        (mul_le_mul (matFrobNorm_wQ_le δθ) (hxdiff_norm _ _) (norm_nonneg _) (norm_nonneg _))
    have hk1_norm : ‖k1‖ ≤ 2 * ‖δθ‖ ^ 2 := by
      dsimp [k1]; exact (norm_matVec_le _ _).trans ((mul_le_mul (matFrobNorm_wK_le δθ)
        (norm_embedVec_pert_le θ δθ he hpos _ _) (norm_nonneg _) (norm_nonneg _)).trans
        (by linarith [sq ‖δθ‖]))
    have hq0_norm : ‖q0‖ ≤ ‖δθ‖ ^ 2 := by
      dsimp [q0]; exact (norm_matVec_le _ _).trans ((mul_le_mul (matFrobNorm_wQ_le δθ)
        (hx0_norm _) (norm_nonneg _) (norm_nonneg _)).trans (by rw [sq]))
    have hk_diff : ‖k1 - k0‖ ≤ ‖δθ‖ * ‖δθ.e‖ := by
      dsimp [k1, k0]; rw [← matVec_sub_right]; exact (norm_matVec_le _ _).trans
        (mul_le_mul (matFrobNorm_wK_le δθ) (hxdiff_norm _ _) (norm_nonneg _) (norm_nonneg _))
    rw [show score seq j - score seq₀ j = (⟪q1 - q0, k1⟫_ℝ + ⟪q0, k1 - k0⟫_ℝ) / Real.sqrt d by
      dsimp [score, q1, q0, k1, k0]; rw [hwQ, hwK, inner_sub_left, inner_sub_right]; ring,
      abs_div, abs_of_pos (by linarith : 0 < Real.sqrt d)]
    refine (div_le_self (abs_nonneg _) hsqrt1).trans ((abs_add_le _ _).trans ?_)
    have h1 := (abs_real_inner_le_norm (q1 - q0) k1).trans ((mul_le_mul hq_diff hk1_norm
      (norm_nonneg _) (by positivity)).trans
      (by rw [show ‖δθ‖ * ‖δθ.e‖ * (2 * ‖δθ‖ ^ 2) = 2 * ‖δθ‖ ^ 3 * ‖δθ.e‖ by ring]))
    have h2 := (abs_real_inner_le_norm q0 (k1 - k0)).trans ((mul_le_mul hq0_norm hk_diff
      (norm_nonneg _) (by positivity)).trans
      (by rw [show ‖δθ‖ ^ 2 * (‖δθ‖ * ‖δθ.e‖) = ‖δθ‖ ^ 3 * ‖δθ.e‖ by ring]))
    linarith
  have hw_diff : ∑ i : Fin (n.1 + 1), |attnWeight θ n seq i - attnWeight θ n seq₀ i| ≤
      12 * ‖δθ‖ ^ 3 * ‖δθ.e‖ := by
    have h := sum_abs_softmax_sub_le (score seq) (score seq₀) (by positivity) hscore_diff
    dsimp only [attnWeight]; linarith
  let yn := attnOut θ n seq; let yn0 := attnOut θ n seq₀
  let attnSumDiff := (yn - embedVec θ n (seq (Fin.last n.1))) -
      (yn0 - embedVec θ n (seq₀ (Fin.last n.1)))
  have hattnSum_norm : ‖attnSumDiff‖ ≤ 13 * ‖δθ‖ * ‖δθ.e‖ := by
    rw [show attnSumDiff = ∑ i : Fin (n.1 + 1),
        (attnWeight θ n seq i • matVec δθ.wV (embedVec θ (prefixIdx n i) (seq i) -
          embedVec θ (prefixIdx n i) 0) + (attnWeight θ n seq i - attnWeight θ n seq₀ i) •
            matVec δθ.wV (embedVec θ (prefixIdx n i) 0)) by
      dsimp [attnSumDiff, yn, yn0, attnOut, seq₀]
      simp only [add_sub_cancel_left, ← Finset.sum_sub_distrib, hwV]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [matVec_sub_right, smul_sub, sub_smul]; abel]
    calc ‖∑ i : Fin (n.1 + 1), _‖ ≤ ∑ i : Fin (n.1 + 1), (attnWeight θ n seq i * (‖δθ‖ * ‖δθ.e‖) +
            |attnWeight θ n seq i - attnWeight θ n seq₀ i| * ‖δθ‖ ^ 2) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            (norm_add_le _ _).trans (add_le_add ?_ ?_))
          · rw [norm_smul, Real.norm_of_nonneg (attnWeight_nonneg θ n seq i)]
            exact mul_le_mul_of_nonneg_left ((norm_matVec_le _ _).trans (mul_le_mul
              (matFrobNorm_wV_le δθ) (hxdiff_norm _ _) (norm_nonneg _) (norm_nonneg _)))
              (attnWeight_nonneg θ n seq i)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((norm_matVec_le _ _).trans ((mul_le_mul
              (matFrobNorm_wV_le δθ) (hx0_norm _) (norm_nonneg _) (norm_nonneg _)).trans
              (by rw [sq]))) (abs_nonneg _)
      _ = (∑ i, attnWeight θ n seq i) * (‖δθ‖ * ‖δθ.e‖) +
            (∑ i, |attnWeight θ n seq i - attnWeight θ n seq₀ i|) * ‖δθ‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ 1 * (‖δθ‖ * ‖δθ.e‖) + (12 * ‖δθ‖ ^ 3 * ‖δθ.e‖) * ‖δθ‖ ^ 2 := by
          rw [sum_attnWeight]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hw_diff (sq_nonneg _))
      _ ≤ 13 * ‖δθ‖ * ‖δθ.e‖ := by
          have h2 : ‖δθ‖ ^ 2 ≤ 1 := by nlinarith [hδθ, norm_nonneg δθ]
          have h4 : ‖δθ‖ ^ 4 ≤ 1 := by nlinarith [h2, sq_nonneg ‖δθ‖]
          calc 1 * (‖δθ‖ * ‖δθ.e‖) + 12 * ‖δθ‖ ^ 3 * ‖δθ.e‖ * ‖δθ‖ ^ 2
              = ‖δθ‖ * ‖δθ.e‖ + 12 * (‖δθ‖ ^ 4) * (‖δθ‖ * ‖δθ.e‖) := by ring
            _ ≤ ‖δθ‖ * ‖δθ.e‖ + 12 * 1 * (‖δθ‖ * ‖δθ.e‖) := add_le_add le_rfl
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num))
                  (by positivity))
            _ = 13 * ‖δθ‖ * ‖δθ.e‖ := by ring
  have hy_diff : ‖yn - yn0‖ ≤ 14 * ‖δθ.e‖ := by
    rw [show yn - yn0 = (embedVec θ n (seq (Fin.last n.1)) - embedVec θ n 0) + attnSumDiff by
      dsimp [attnSumDiff, seq₀]; abel]
    exact (norm_add_le _ _).trans
      (by nlinarith [hxdiff_norm n (seq (Fin.last n.1)), norm_nonneg δθ.e])
  let ffnResDiff := matVec θ.w2 (reluVec (matVec θ.w1 yn)) -
      matVec θ.w2 (reluVec (matVec θ.w1 yn0))
  have hffn_diff : ‖ffnResDiff‖ ≤ 14 * ‖δθ‖ * ‖δθ.e‖ := by
    dsimp [ffnResDiff]; rw [hw1, hw2, ← matVec_sub_right]
    have h1 : ‖matVec δθ.w1 (yn - yn0)‖ ≤ ‖δθ‖ * (14 * ‖δθ.e‖) := (norm_matVec_le _ _).trans
      (mul_le_mul (matFrobNorm_w1_le δθ) hy_diff (norm_nonneg _) (norm_nonneg _))
    have h2 : ‖reluVec (matVec δθ.w1 yn) - reluVec (matVec δθ.w1 yn0)‖ ≤ ‖δθ‖ * (14 * ‖δθ.e‖) :=
      (norm_reluVec_sub_le _ _).trans (by rw [← matVec_sub_right]; exact h1)
    calc ‖matVec δθ.w2 (reluVec (matVec δθ.w1 yn) - reluVec (matVec δθ.w1 yn0))‖
        ≤ matFrobNorm δθ.w2 * ‖reluVec (matVec δθ.w1 yn) - reluVec (matVec δθ.w1 yn0)‖ :=
          norm_matVec_le _ _
      _ ≤ ‖δθ‖ * (‖δθ‖ * (14 * ‖δθ.e‖)) :=
          mul_le_mul (matFrobNorm_w2_le δθ) h2 (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖δθ‖ * (1 * (14 * ‖δθ.e‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδθ (by positivity)) (norm_nonneg _)
      _ = 14 * ‖δθ‖ * ‖δθ.e‖ := by ring
  let R := attnSumDiff + ffnResDiff
  have hR_norm : ‖R‖ ≤ 27 * ‖δθ‖ * ‖δθ.e‖ := (norm_add_le _ _).trans (by linarith)
  have hffn_split :
      ffnOut θ n seq - ffnOut θ n seq₀ = ((seq (Fin.last n.1)).val : ℝ) • δθ.e + R := by
    dsimp [ffnOut, R, attnSumDiff, ffnResDiff]; rw [← hxdiff n (seq (Fin.last n.1))]
    change yn + _ - (yn0 + _) = _; simp only [seq₀]; abel
  rw [show (logit θ n seq - logit θ n seq₀) - ((seq (Fin.last n.1)).val : ℝ) * ‖δθ.e‖ ^ 2 =
      ⟪δθ.e, R⟫_ℝ by
    simp only [logit, he]
    rw [show (⟪δθ.e, ffnOut θ n seq⟫_ℝ + θ.b) - (⟪δθ.e, ffnOut θ n seq₀⟫_ℝ + θ.b) =
        ⟪δθ.e, ffnOut θ n seq - ffnOut θ n seq₀⟫_ℝ by rw [inner_sub_right]; ring,
      hffn_split, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hR_norm (norm_nonneg _)).trans
      (by rw [show ‖δθ.e‖ * (27 * ‖δθ‖ * ‖δθ.e‖) = 27 * ‖δθ‖ * ‖δθ.e‖ ^ 2 by ring]))
private lemma abs_logit_pert_sub_b_aux {d N r : ℕ} (p q : ℝ) (δθ : TransformerParams d N r)
    (hδθ : ‖δθ‖ ≤ 1) (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    |logit (localMinParams d N r p q + δθ) n seq - Real.log (p / q)| ≤ 9 * ‖δθ‖ := by
  set θ := localMinParams d N r p q + δθ
  obtain ⟨he, hpos, _, _, hwV, hw1, hw2, hb⟩ := localMinParams_add_fields p q (rfl : θ = _)
  have hy : ‖attnOut θ n seq‖ ≤ 4 * ‖δθ‖ := by
    rw [attnOut]
    have hsum : ‖∑ i : Fin (n.1 + 1), attnWeight θ n seq i •
        matVec θ.wV (embedVec θ (prefixIdx n i) (seq i))‖ ≤ 2 * ‖δθ‖ := by
      calc ‖∑ i : Fin (n.1 + 1), _‖
          ≤ ∑ i : Fin (n.1 + 1), attnWeight θ n seq i * (‖δθ‖ * (2 * ‖δθ‖)) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [norm_smul, Real.norm_of_nonneg (attnWeight_nonneg θ n seq i), hwV]
              exact mul_le_mul_of_nonneg_left ((norm_matVec_le _ _).trans
                (mul_le_mul (matFrobNorm_wV_le δθ) (norm_embedVec_pert_le θ δθ he hpos _ _)
                  (norm_nonneg _) (norm_nonneg _))) (attnWeight_nonneg θ n seq i)
        _ = (∑ i : Fin (n.1 + 1), attnWeight θ n seq i) * (‖δθ‖ * (2 * ‖δθ‖)) := by
              rw [← Finset.sum_mul]
        _ ≤ 1 * (2 * ‖δθ‖) := by
              rw [sum_attnWeight, one_mul]; exact mul_le_mul_of_nonneg_right hδθ (by positivity)
        _ = 2 * ‖δθ‖ := one_mul _
    exact (norm_add_le _ _).trans
      (by linarith [norm_embedVec_pert_le θ δθ he hpos n (seq (Fin.last n.1))])
  have hz : ‖ffnOut θ n seq‖ ≤ 8 * ‖δθ‖ := by
    rw [ffnOut]; have h2 : ‖δθ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg δθ]
    have h1 : ‖reluVec (matVec δθ.w1 (attnOut θ n seq))‖ ≤ ‖δθ‖ * (4 * ‖δθ‖) :=
      (norm_reluVec_le _).trans ((norm_matVec_le _ _).trans
        (mul_le_mul (matFrobNorm_w1_le δθ) hy (norm_nonneg _) (norm_nonneg _)))
    have hff : ‖matVec θ.w2 (reluVec (matVec θ.w1 (attnOut θ n seq)))‖ ≤ 4 * ‖δθ‖ := by
      rw [hw1, hw2]
      calc ‖matVec δθ.w2 (reluVec (matVec δθ.w1 (attnOut θ n seq)))‖
          ≤ matFrobNorm δθ.w2 * ‖reluVec (matVec δθ.w1 (attnOut θ n seq))‖ := norm_matVec_le _ _
        _ ≤ ‖δθ‖ * (‖δθ‖ * (4 * ‖δθ‖)) :=
            mul_le_mul (matFrobNorm_w2_le δθ) h1 (norm_nonneg _) (norm_nonneg _)
        _ ≤ 4 * ‖δθ‖ := by nlinarith [norm_nonneg δθ]
    exact (norm_add_le _ _).trans (by linarith)
  rw [logit, he, hb]
  have hinner : |⟪δθ.e, ffnOut θ n seq⟫_ℝ| ≤ 8 * ‖δθ‖ ^ 2 := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (norm_e_le δθ) hz (norm_nonneg _) (norm_nonneg _)).trans (by nlinarith))
  calc |⟪δθ.e, ffnOut θ n seq⟫_ℝ + (Real.log (p / q) + δθ.b) - Real.log (p / q)|
      = |⟪δθ.e, ffnOut θ n seq⟫_ℝ + δθ.b| := by ring_nf
    _ ≤ |⟪δθ.e, ffnOut θ n seq⟫_ℝ| + |δθ.b| := abs_add_le _ _
    _ ≤ 8 * ‖δθ‖ + ‖δθ‖ := add_le_add (hinner.trans (by nlinarith [norm_nonneg δθ])) (abs_b_le δθ)
    _ = 9 * ‖δθ‖ := by ring
private lemma integral_pi_sub_next_eq_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ∫ ω : ℕ → Fin 2, (p / (p + q) - ((ω (n + 1)).val : ℝ)) ∂(markovPathLaw p q hp hq) = 0 := by
  let f : Fin 2 → ℝ := fun y ↦ p / (p + q) - (y.val : ℝ)
  change ∫ ω : ℕ → Fin 2, f (ω (n + 1)) ∂(markovPathLaw p q hp hq) = 0
  rw [← integral_map (measurable_pi_apply (n + 1)).aemeasurable
      (Measurable.aestronglyMeasurable (measurable_of_countable _)),
    markovPathLaw_map_eval, integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp only [Fin.isValue, smul_eq_mul, stationaryMeasure_real_zero, stationaryMeasure_real_one,
    f, Fin.val_zero, CharP.cast_eq_zero, sub_zero, Fin.val_one, Nat.cast_one]
  have hpq : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'; field_simp [hpq]; ring
private lemma integral_pi_sub_next_mul_curr {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ∫ ω : ℕ → Fin 2, (p / (p + q) - ((ω (n + 1)).val : ℝ)) * ((ω n).val : ℝ)
        ∂(markovPathLaw p q hp hq) = (q / (p + q)) * (p / (p + q)) * (p + q - 1) := by
  let f : Fin 2 × Fin 2 → ℝ := fun z ↦ (p / (p + q) - (z.2.val : ℝ)) * (z.1.val : ℝ)
  change ∫ ω : ℕ → Fin 2, f (ω n, ω (n + 1)) ∂(markovPathLaw p q hp hq) = _
  rw [← integral_map ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))).aemeasurable
      (Measurable.aestronglyMeasurable (measurable_of_countable _)),
    markovPathLaw_map_pair_succ, Measure.integral_compProd Integrable.of_finite,
    integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp only [Fin.isValue, smul_eq_mul, stationaryMeasure_real_zero, stationaryMeasure_real_one]
  have h0 : ∫ b : Fin 2, f (0, b) ∂(binaryMarkovKernel p q hp hq 0) = 0 := by simp [f]
  have h1 : ∫ b : Fin 2, f (1, b) ∂(binaryMarkovKernel p q hp hq 1) = p / (p + q) - (1 - q) := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp only [Fin.isValue, smul_eq_mul, binaryMarkovKernel_real_one_zero,
      binaryMarkovKernel_real_one_one, f, Fin.val_zero, CharP.cast_eq_zero,
      sub_zero, Fin.val_one, Nat.cast_one, mul_one]; ring
  rw [h0, mul_zero, zero_add, h1]
  have hpq : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'; field_simp [hpq]; ring
private lemma abs_pi_sub_bit_le_one {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (y : Fin 2) : |p / (p + q) - (y.val : ℝ)| ≤ 1 := by
  have hpq := add_pos hp.1 hq.1; have hπ_nn := div_nonneg hp.1.le hpq.le
  have hπ_le : p / (p + q) ≤ 1 := (div_le_one hpq).mpr (by linarith [hq.1])
  fin_cases y
  · simp only [CharP.cast_eq_zero, sub_zero]; rw [abs_le]; constructor <;> linarith
  · simp only [Nat.cast_one]; rw [abs_le]; constructor <;> linarith
private lemma localMin_term_bounds {d N r : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (δθ : TransformerParams d N r) (hδθ : ‖δθ‖ ≤ 1) (n : Fin N) :
    let θπ := localMinParams d N r p q; let c₁ := (q / (p + q)) * (p / (p + q)) * (p + q - 1)
    let diff := ∑ w : Fin (n.1 + 2) → Fin 2, (prefixPathLaw p q hp hq (n.1 + 2)).real {w} *
        bitCrossEntropy ((w (Fin.last (n.1 + 1))).val : ℝ) (logit (θπ + δθ) n (Fin.init w)) -
      ∑ w : Fin (n.1 + 2) → Fin 2, (prefixPathLaw p q hp hq (n.1 + 2)).real {w} *
        bitCrossEntropy ((w (Fin.last (n.1 + 1))).val : ℝ) (Real.log (p / q))
    (c₁ - 27 * ‖δθ‖) * ‖δθ.e‖ ^ 2 ≤ diff ∧ |diff| ≤ 39 * ‖δθ‖ ^ 2 := by
  intro θπ c₁ diff
  set pw := fun w : Fin (n.1 + 2) → Fin 2 ↦ (prefixPathLaw p q hp hq (n.1 + 2)).real {w}
  let π₁ : ℝ := p / (p + q); set a : ℝ := Real.log (p / q); have hsig_a := sigmoid_log_div hp.1 hq.1
  let y : (Fin (n.1 + 2) → Fin 2) → ℝ := fun w ↦ (w (Fin.last (n.1 + 1))).val
  let x : (Fin (n.1 + 2) → Fin 2) → ℝ := fun w ↦ (Fin.init w (Fin.last n.1)).val
  let z : (Fin (n.1 + 2) → Fin 2) → ℝ := fun w ↦ logit (θπ + δθ) n (Fin.init w)
  let cn : ℝ := logit (θπ + δθ) n (fun _ ↦ 0) - a
  let Δ : (Fin (n.1 + 2) → Fin 2) → ℝ := fun w ↦ z w - logit (θπ + δθ) n (fun _ ↦ 0)
  let rem : (Fin (n.1 + 2) → Fin 2) → ℝ := fun w ↦ Δ w - x w * ‖δθ.e‖ ^ 2
  let qrem : (Fin (n.1 + 2) → Fin 2) → ℝ := fun w ↦
    bitCrossEntropy (y w) (z w) - bitCrossEntropy (y w) a - (π₁ - y w) * (cn + Δ w)
  have hpw_nn : ∀ w, 0 ≤ pw w := fun _ ↦ MeasureTheory.measureReal_nonneg
  have hpw_sum : ∑ w : Fin (n.1 + 2) → Fin 2, pw w = 1 := by
    have hint := integral_const (1 : ℝ) (μ := prefixPathLaw p q hp hq (n.1 + 2))
    rw [Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      integral_fintype Integrable.of_finite] at hint
    simpa only [pw, smul_eq_mul, mul_one] using hint
  have hsum_c : ∑ w, pw w * ((π₁ - y w) * cn) = 0 := by
    have hsum0 : ∑ w, pw w * (π₁ - y w) = 0 := by
      rw [show ∑ w, pw w * (π₁ - y w) = ∫ w, (π₁ - y w) ∂(prefixPathLaw p q hp hq (n.1 + 2)) from
          by rw [integral_fintype Integrable.of_finite]; rfl, prefixPathLaw,
        integral_map (measurable_prefixEval (n.1 + 2)).aemeasurable
          (Measurable.aestronglyMeasurable (measurable_of_countable _))]
      exact integral_pi_sub_next_eq_zero hp hq n.1
    rw [show ∑ w, pw w * ((π₁ - y w) * cn) = (∑ w, pw w * (π₁ - y w)) * cn by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring, hsum0, zero_mul]
  have hsum_main : ∑ w, pw w * ((π₁ - y w) * (x w * ‖δθ.e‖ ^ 2)) = c₁ * ‖δθ.e‖ ^ 2 := by
    rw [show ∑ w, pw w * ((π₁ - y w) * (x w * ‖δθ.e‖ ^ 2)) =
        (∫ w, (π₁ - y w) * x w ∂(prefixPathLaw p q hp hq (n.1 + 2))) * ‖δθ.e‖ ^ 2 by
      rw [integral_fintype Integrable.of_finite, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [pw, smul_eq_mul]; ring,
      prefixPathLaw, integral_map (measurable_prefixEval (n.1 + 2)).aemeasurable
        (Measurable.aestronglyMeasurable (measurable_of_countable _))]
    dsimp [π₁, y, x]; simp only [Fin.init, Fin.castSucc, Fin.last, Fin.val_castAdd]
    rw [integral_pi_sub_next_mul_curr hp hq n.1]
  have hrem_b : ∀ w, |rem w| ≤ 27 * ‖δθ‖ * ‖δθ.e‖ ^ 2 := fun w ↦
    abs_deltaLogit_sub_main_aux hd p q δθ hδθ n (Fin.init w)
  have hsplit : diff = ∑ w, pw w * ((π₁ - y w) * Δ w) + ∑ w, pw w * qrem w := by
    change (∑ w, pw w * bitCrossEntropy (y w) (z w)) - (∑ w, pw w * bitCrossEntropy (y w) a) = _
    rw [← Finset.sum_sub_distrib, ← sub_zero (∑ w, _), ← hsum_c]
    simp_rw [show ∀ w, pw w * bitCrossEntropy (y w) (z w) - pw w * bitCrossEntropy (y w) a =
        (pw w * ((π₁ - y w) * cn) + pw w * ((π₁ - y w) * Δ w)) + pw w * qrem w from
      fun w ↦ by dsimp [qrem]; ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  have hΔ_split : ∑ w, pw w * ((π₁ - y w) * Δ w) =
      c₁ * ‖δθ.e‖ ^ 2 + ∑ w, pw w * ((π₁ - y w) * rem w) := by
    rw [← hsum_main, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_; dsimp [rem]; ring
  have hqrem_b : ∀ w, 0 ≤ qrem w ∧ |qrem w| ≤ (81 / 8 : ℝ) * ‖δθ‖ ^ 2 := fun w ↦ by
    have htb := bitCrossEntropy_taylor_bounds (y w) a (z w - a)
    rw [show a + (z w - a) = z w by ring, hsig_a] at htb
    rw [show qrem w = bitCrossEntropy (y w) (z w) - bitCrossEntropy (y w) a -
        (π₁ - y w) * (z w - a) by dsimp [qrem, cn, Δ]; ring]
    have hsq : (z w - a) ^ 2 ≤ (9 * ‖δθ‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_logit_pert_sub_b_aux p q δθ hδθ n (Fin.init w)) 2
    exact ⟨htb.1, htb.2.trans ((mul_le_mul_of_nonneg_left hsq (by norm_num)).trans
      (by ring_nf; rfl))⟩
  have hqrem_nn : 0 ≤ ∑ w, pw w * qrem w :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (hpw_nn w) (hqrem_b w).1
  have hrem_abs : |∑ w, pw w * ((π₁ - y w) * rem w)| ≤ 27 * ‖δθ‖ * ‖δθ.e‖ ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| by
    calc ∑ w, |pw w * ((π₁ - y w) * rem w)| ≤ ∑ w, pw w * (27 * ‖δθ‖ * ‖δθ.e‖ ^ 2) :=
          Finset.sum_le_sum fun w _ ↦ by
            rw [abs_mul, abs_of_nonneg (hpw_nn w), abs_mul]
            exact mul_le_mul_of_nonneg_left ((mul_le_mul (abs_pi_sub_bit_le_one hp hq _)
              (hrem_b w) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) (hpw_nn w)
      _ = 27 * ‖δθ‖ * ‖δθ.e‖ ^ 2 := by rw [← Finset.sum_mul, hpw_sum, one_mul]
  constructor
  · have h1 := (abs_le.mp hrem_abs).1; rw [hsplit, hΔ_split]; linarith
  · have he2 := pow_le_pow_left₀ (norm_nonneg _) (norm_e_le δθ) 2
    have h1 : |∑ w, pw w * ((π₁ - y w) * Δ w)| ≤ 28 * ‖δθ‖ ^ 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| by
      calc ∑ w, |pw w * ((π₁ - y w) * Δ w)| ≤ ∑ w, pw w * (28 * ‖δθ‖ ^ 2) :=
            Finset.sum_le_sum fun w _ ↦ by
              rw [abs_mul, abs_of_nonneg (hpw_nn w), abs_mul]
              have hb1 : |x w| ≤ 1 := by
                dsimp [x]; generalize Fin.init w (Fin.last n.1) = b; fin_cases b <;> simp
              have hΔ_b : |Δ w| ≤ 28 * ‖δθ‖ ^ 2 := by
                calc |Δ w| = |rem w + x w * ‖δθ.e‖ ^ 2| := by dsimp [rem]; ring_nf
                  _ ≤ |rem w| + |x w * ‖δθ.e‖ ^ 2| := abs_add_le _ _
                  _ ≤ 27 * ‖δθ‖ ^ 2 + ‖δθ‖ ^ 2 := by
                      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖δθ.e‖)]
                      exact add_le_add ((hrem_b w).trans (by
                        nlinarith [norm_nonneg δθ, sq_nonneg ‖δθ.e‖]))
                        ((mul_le_of_le_one_left (sq_nonneg _) hb1).trans he2)
                  _ = 28 * ‖δθ‖ ^ 2 := by ring
              exact mul_le_mul_of_nonneg_left ((mul_le_mul (abs_pi_sub_bit_le_one hp hq _) hΔ_b
                (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) (hpw_nn w)
        _ = 28 * ‖δθ‖ ^ 2 := by rw [← Finset.sum_mul, hpw_sum, one_mul]
    have h2 : |∑ w, pw w * qrem w| ≤ (81 / 8 : ℝ) * ‖δθ‖ ^ 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| by
      calc ∑ w, |pw w * qrem w| ≤ ∑ w, pw w * ((81 / 8 : ℝ) * ‖δθ‖ ^ 2) :=
            Finset.sum_le_sum fun w _ ↦ by
              rw [abs_mul, abs_of_nonneg (hpw_nn w)]
              exact mul_le_mul_of_nonneg_left (hqrem_b w).2 (hpw_nn w)
        _ = (81 / 8 : ℝ) * ‖δθ‖ ^ 2 := by rw [← Finset.sum_mul, hpw_sum, one_mul]
    rw [hsplit]; exact (abs_add_le _ _).trans (by nlinarith [sq_nonneg ‖δθ‖])
/-- When `p + q > 1`, `localMinParams` is a local minimum of `populationLoss`. -/
theorem isLocalMin_localMinParams {d N r : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) :
    IsLocalMin (populationLoss p q hp hq) (localMinParams d N r p q) := by
  set θπ := localMinParams d N r p q; set c₁ : ℝ := (q / (p + q)) * (p / (p + q)) * (p + q - 1)
  have hc₁_pos : 0 < c₁ := by
    have hpq_pos := add_pos hp.1 hq.1; have h1 := div_pos hq.1 hpq_pos
    have h2 := div_pos hp.1 hpq_pos; have h3 := sub_pos.mpr hpq; positivity
  set ρ : ℝ := min 1 (c₁ / 54); rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
  refine ⟨Metric.ball θπ ρ, Metric.ball_mem_nhds θπ (lt_min one_pos (by positivity)), fun θ hθ ↦ ?_⟩
  set δθ := θ - θπ; have hδ_lt : ‖δθ‖ < ρ := by simpa [δθ, dist_eq_norm] using hθ
  have hδ_le : ‖δθ‖ ≤ 1 := hδ_lt.le.trans (min_le_left _ _)
  have hδ_c : 27 * ‖δθ‖ ≤ c₁ / 2 := by have := hδ_lt.le.trans (min_le_right _ _); linarith
  rw [show θ = θπ + δθ by simp [δθ], populationLoss_eq_sum_prefix, populationLoss_eq_sum_prefix]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
  have hnn : 0 ≤ (c₁ - 27 * ‖δθ‖) * ‖δθ.e‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  simpa only [θπ, logit_localMinParams] using
    sub_nonneg.mp (hnn.trans (localMin_term_bounds hd hp hq δθ hδ_le n).1)
/-- `populationLoss` has gradient `0` at `localMinParams` (even though ReLU sits at `0`),
because `|L(θ_π + δθ) - L(θ_π)| = O(‖δθ‖²)`. -/
theorem hasGradientAt_localMinParams {d N r : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasGradientAt (populationLoss p q hp hq) 0 (localMinParams d N r p q) := by
  set θπ := localMinParams d N r p q
  rw [hasGradientAt_iff_isLittleO_nhds_zero]; simp only [inner_zero_left, sub_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun δθ : TransformerParams d N r ↦ ‖δθ‖ ^ 2)
    ?_ (Asymptotics.isLittleO_norm_pow_id (by norm_num))
  refine Asymptotics.isBigO_iff.mpr ⟨39, Filter.eventually_iff_exists_mem.mpr
    ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 one_pos, fun δθ hδθ ↦ ?_⟩⟩
  have hδ_le : ‖δθ‖ ≤ 1 := (by simpa [mem_ball_zero_iff] using hδθ : ‖δθ‖ < 1).le
  rw [populationLoss_eq_sum_prefix, populationLoss_eq_sum_prefix, ← mul_sub,
    ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ)),
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖δθ‖)]
  have hsum_bound : |∑ n : Fin N, (∑ w : Fin (n.1 + 2) → Fin 2,
        (prefixPathLaw p q hp hq (n.1 + 2)).real {w} *
          bitCrossEntropy ((w (Fin.last (n.1 + 1))).val : ℝ) (logit (θπ + δθ) n (Fin.init w)) -
      ∑ w : Fin (n.1 + 2) → Fin 2, (prefixPathLaw p q hp hq (n.1 + 2)).real {w} *
        bitCrossEntropy ((w (Fin.last (n.1 + 1))).val : ℝ) (logit θπ n (Fin.init w)))| ≤
      (N : ℝ) * (39 * ‖δθ‖ ^ 2) := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun n _ ↦ by
      simpa [θπ, logit_localMinParams] using (localMin_term_bounds hd hp hq δθ hδ_le n).2).trans
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_le_mul_of_nonneg_left hsum_bound (by positivity)).trans (by field_simp [hN0]; rfl)

/-- **Bad local minimum theorem for weight-tied single-layer transformers**: when `p + q > 1`
and `d, N, r ≥ 1`, there exists an explicit parameter configuration `θ_π` which is a strict-loss
local minimum (`IsLocalMin` with `L(θ_*) < L(θ_π)`), predicts the stationary marginal
`p / (p + q)` at every prefix, achieves `populationLoss = marginalEntropy p q`, and has
gradient `0`. -/
theorem exists_localMin_weightTied (d N r : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) (hr : 1 ≤ r)
    (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) :
    ∃ θPi : TransformerParams d N r,
      IsLocalMin (populationLoss p q hp hq) θPi ∧
      populationLoss p q hp hq (globalMinParams d N r hd hr p q) < populationLoss p q hp hq θPi ∧
      (∀ (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2), predProb θPi n seq = p / (p + q)) ∧
      populationLoss p q hp hq θPi = marginalEntropy p q ∧
      HasGradientAt (populationLoss p q hp hq) 0 θPi := by
  refine ⟨localMinParams d N r p q, isLocalMin_localMinParams hd hN hp hq hpq, ?_,
    predProb_localMinParams p q hp hq, populationLoss_localMinParams hN hp hq,
    hasGradientAt_localMinParams hd hN hp hq⟩
  rw [populationLoss_globalMinParams hd hN hr hp hq, populationLoss_localMinParams hN hp hq]
  exact entropyRate_lt_marginalEntropy hp hq (by linarith)
end LocalMinimum

/-! ### Non-vacuity benchmark on `(d = 2, N = 3, r = 8, p = 3/4, q = 3/4)` -/

section Benchmark

/-- Concrete `[Nontrivial]` non-vacuity sanity benchmark on `TransformerParams 2 3 8` with
`p = 3 / 4`, `q = 3 / 4` (`p + q = 3 / 2 > 1`). -/
theorem nontrivial_sanity_benchmark :
    let p : ℝ := 3 / 4; let q : ℝ := 3 / 4
    let hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let hq : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let θStar := globalMinParams 2 3 8 (by decide) (by decide) p q
    let θPi := localMinParams 2 3 8 p q
    Nontrivial (TransformerParams 2 3 8) ∧ θStar ≠ θPi ∧
      (∀ θ : TransformerParams 2 3 8, populationLoss p q hp hq θStar ≤ populationLoss p q hp hq θ) ∧
      IsLocalMin (populationLoss p q hp hq) θPi ∧
      populationLoss p q hp hq θStar < populationLoss p q hp hq θPi ∧
      predProb θStar 0 (fun _ ↦ 0) = 3 / 4 ∧ predProb θStar 0 (fun _ ↦ 1) = 1 / 4 ∧
      predProb θPi 0 (fun _ ↦ 0) = 1 / 2 ∧
      HasGradientAt (populationLoss p q hp hq) 0 θStar ∧
      HasGradientAt (populationLoss p q hp hq) 0 θPi := by
  intro p q hp hq θStar θPi; have hpq : 1 < p + q := by norm_num [p, q]
  have hpred0 : predProb θStar 0 (fun _ ↦ 0) = 3 / 4 := by
    rw [predProb_globalMinParams (by decide) (by decide) hp hq 0 (fun _ ↦ 0)]; simp [p]
  have hpred1 : predProb θStar 0 (fun _ ↦ 1) = 1 / 4 := by
    rw [predProb_globalMinParams (by decide) (by decide) hp hq 0 (fun _ ↦ 1)]; simp [q]; norm_num
  have hpredPi : predProb θPi 0 (fun _ ↦ 0) = 1 / 2 := by
    rw [predProb_localMinParams p q hp hq 0 (fun _ ↦ 0)]; norm_num [p, q]
  refine ⟨inferInstance, fun h ↦ by
    have heq := congrArg (fun θ ↦ predProb θ 0 (fun _ ↦ 0)) h
    rw [hpred0, hpredPi] at heq; norm_num at heq,
    isMinOn_globalMinParams (by decide) (by decide) (by decide) hp hq,
    isLocalMin_localMinParams (by decide) (by decide) hp hq hpq, ?_, hpred0, hpred1, hpredPi,
    hasGradientAt_globalMinParams (by decide) (by decide) (by decide) hp hq,
    hasGradientAt_localMinParams (by decide) (by decide) hp hq⟩
  rw [populationLoss_globalMinParams (by decide) (by decide) (by decide) hp hq,
    populationLoss_localMinParams (by decide) hp hq]
  exact entropyRate_lt_marginalEntropy hp hq (by linarith)
end Benchmark

end Papers.arxiv_2406_03072
