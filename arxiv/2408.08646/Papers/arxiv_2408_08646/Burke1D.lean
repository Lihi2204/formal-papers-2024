module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Piccioni, Jacek Wesołowski,
   "Reversible Markov kernels and involutions on product spaces", arXiv:2408.08646,
   https://arxiv.org/abs/2408.08646v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2408_08646.Basic
public import Papers.arxiv_2408_08646.Reversibility
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Kernel.Randomization
import TauCeti.Probability.MarkovChain.Stationary
import TauCeti.Probability.ProductMeasure

/-!
# Stationary Markov Recursions and Burke's Property

This module formalizes the 1D stationary Markov chain recursion and Burke's theorem from Section 3,
Remark 2 of Mauro Piccioni and Jacek Wesołowski, *Reversible Markov kernels and involutions on
product spaces* (`arXiv:2408.08646`):

1. **1D stationary Markov chain recursion**: given a measurable random function `f : 𝒳 × 𝒰 → 𝒳`,
   driving measure `ν`, and initial/stationary distribution `μ`, the recursion
   `X^{t+1} = f (X^t, U^t)` driven by independent `X^0 ~ μ` and i.i.d. `U ~ ν^ℕ` has path law
   `markovChainLaw μ (randFunKernel f hf ν)` and is stationary (`hasLaw_burkeStepSeq_shift`).
2. **1D Burke theorem**: under `hSymm`, `hDiag`, and `μ`-reversibility `hrev` (or more generally
   any measurable measure-preserving pair `(f, g)` on `μ ⊗ ν`), at every horizon `N`, `X^N`, the
   output prefix `(V^0, ..., V^{N-1})` with `V^t = augmentationFun f (X^t, U^t)`, and the driving
   tail `(U^{N+k})_k` are mutually independent with joint law `(μ ⊗ ν^N) ⊗ ν^ℕ`
   (`hasLaw_burkeState_indep`). Consequently, the output sequence `V = (V^t)_{t ∈ ℕ}` is i.i.d. `ν`
   (`hasLaw_burkeOutputSeq`, `iIndepFun_burkeOutputSeq`) and substituting `V` into the recursion
   yields a distributional copy of `X` (`identDistrib_burkeStepSeq_of_burkeOutputSeq`).

## Main declarations

* `Papers.arxiv_2408_08646.burkeStepSeq`, `Papers.arxiv_2408_08646.burkeOutputSeqOf`, and
  `Papers.arxiv_2408_08646.burkeOutputSeq`: 1D state and Burke output recursions.
* `Papers.arxiv_2408_08646.hasLaw_burkeStepSeq` and
  `Papers.arxiv_2408_08646.hasLaw_burkeStepSeq_succ`: Markov path law and stationarity.
* `Papers.arxiv_2408_08646.hasLaw_burkeState_indep`,
  `Papers.arxiv_2408_08646.hasLaw_burkeOutputSeq_eval`,
  `Papers.arxiv_2408_08646.indepFun_burkeStepSeq_succ_burkeOutputSeq`,
  `Papers.arxiv_2408_08646.iIndepFun_burkeOutputSeq`,
  `Papers.arxiv_2408_08646.hasLaw_burkeOutputSeq`, and
  `Papers.arxiv_2408_08646.identDistrib_burkeStepSeq_of_burkeOutputSeq`: 1D Burke theorem.

## Source correspondence

* Section 3, Remark 2 of `arXiv:2408.08646`: all declarations in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2408_08646

/-! ### Section 1: Deterministic 1D recursion and measurability -/

section Deterministic1D

variable {𝒳 𝒰 : Type*}

/-- State trajectory `t ↦ X^t` defined by `X^0 = x₀` and `X^{t+1} = f (X^t, u t)`. -/
def burkeStepSeq (f : 𝒳 × 𝒰 → 𝒳) (x₀ : 𝒳) (u : ℕ → 𝒰) : ℕ → 𝒳
  | 0 => x₀
  | t + 1 => f (burkeStepSeq f x₀ u t, u t)

/-- Definitional expansion of `burkeStepSeq`. -/
theorem burkeStepSeq_def (f : 𝒳 × 𝒰 → 𝒳) (x₀ : 𝒳) (u : ℕ → 𝒰) :
    burkeStepSeq f x₀ u = fun t ↦ @Nat.rec (fun _ ↦ 𝒳) x₀ (fun k xk ↦ f (xk, u k)) t := by
  funext t; induction t with | zero => rfl | succ t ih => simp [burkeStepSeq, ih]

/-- Initial value of `burkeStepSeq`. -/
@[simp, grind =]
theorem burkeStepSeq_zero (f : 𝒳 × 𝒰 → 𝒳) (x₀ : 𝒳) (u : ℕ → 𝒰) :
    burkeStepSeq f x₀ u 0 = x₀ := rfl

/-- Recursive step of `burkeStepSeq`. -/
@[simp, grind =]
theorem burkeStepSeq_succ (f : 𝒳 × 𝒰 → 𝒳) (x₀ : 𝒳) (u : ℕ → 𝒰) (t : ℕ) :
    burkeStepSeq f x₀ u (t + 1) = f (burkeStepSeq f x₀ u t, u t) := rfl

/-- `burkeStepSeq f x₀ u t` depends only on `u 0, ..., u (t - 1)`. -/
theorem burkeStepSeq_congr {f : 𝒳 × 𝒰 → 𝒳} {x₀ : 𝒳} {u v : ℕ → 𝒰} {t : ℕ}
    (h : ∀ i < t, u i = v i) : burkeStepSeq f x₀ u t = burkeStepSeq f x₀ v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [burkeStepSeq_succ, burkeStepSeq_succ,
      ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)), h t (Nat.lt_succ_self t)]

/-- Shifting time by `m` in `burkeStepSeq` restarts from `burkeStepSeq f x₀ u m`. -/
theorem burkeStepSeq_shift (f : 𝒳 × 𝒰 → 𝒳) (x₀ : 𝒳) (u : ℕ → 𝒰) (m k : ℕ) :
    burkeStepSeq f x₀ u (m + k) =
      burkeStepSeq f (burkeStepSeq f x₀ u m) (fun j ↦ u (m + j)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, burkeStepSeq_succ, burkeStepSeq_succ, ih]

/-- General output sequence `t ↦ g (X^t, u t)` associated with `g : 𝒳 × 𝒰 → 𝒰`. -/
def burkeOutputSeqOf (g : 𝒳 × 𝒰 → 𝒰) (f : 𝒳 × 𝒰 → 𝒳) (x₀ : 𝒳) (u : ℕ → 𝒰) (t : ℕ) : 𝒰 :=
  g (burkeStepSeq f x₀ u t, u t)

/-- Definitional expansion of `burkeOutputSeqOf`. -/
theorem burkeOutputSeqOf_def (g : 𝒳 × 𝒰 → 𝒰) (f : 𝒳 × 𝒰 → 𝒳) (x₀ : 𝒳) (u : ℕ → 𝒰) (t : ℕ) :
    burkeOutputSeqOf g f x₀ u t = g (burkeStepSeq f x₀ u t, u t) := rfl

/-- Application lemma for `burkeOutputSeqOf`. -/
@[simp, grind =]
theorem burkeOutputSeqOf_apply (g : 𝒳 × 𝒰 → 𝒰) (f : 𝒳 × 𝒰 → 𝒳) (x₀ : 𝒳) (u : ℕ → 𝒰) (t : ℕ) :
    burkeOutputSeqOf g f x₀ u t = g (burkeStepSeq f x₀ u t, u t) := rfl

/-- Shifting time by `m` in `burkeOutputSeqOf`. -/
theorem burkeOutputSeqOf_shift (g : 𝒳 × 𝒰 → 𝒰) (f : 𝒳 × 𝒰 → 𝒳) (x₀ : 𝒳) (u : ℕ → 𝒰)
    (m k : ℕ) :
    burkeOutputSeqOf g f x₀ u (m + k) =
      burkeOutputSeqOf g f (burkeStepSeq f x₀ u m) (fun j ↦ u (m + j)) k := by
  simp only [burkeOutputSeqOf_apply, burkeStepSeq_shift]

/-- Canonical Burke output sequence `V^t = augmentationFun f (X^t, u^t)`. -/
noncomputable def burkeOutputSeq (f : 𝒳 × 𝒰 → 𝒳) (x₀ : 𝒳) (u : ℕ → 𝒰) (t : ℕ) : 𝒰 :=
  augmentationFun f (burkeStepSeq f x₀ u t, u t)

/-- Definitional expansion of `burkeOutputSeq`. -/
theorem burkeOutputSeq_def (f : 𝒳 × 𝒰 → 𝒳) (x₀ : 𝒳) (u : ℕ → 𝒰) (t : ℕ) :
    burkeOutputSeq f x₀ u t = augmentationFun f (burkeStepSeq f x₀ u t, u t) := rfl

/-- Application lemma for `burkeOutputSeq`. -/
@[simp, grind =]
theorem burkeOutputSeq_apply (f : 𝒳 × 𝒰 → 𝒳) (x₀ : 𝒳) (u : ℕ → 𝒰) (t : ℕ) :
    burkeOutputSeq f x₀ u t = augmentationFun f (burkeStepSeq f x₀ u t, u t) := rfl

/-- `burkeOutputSeq f` is `burkeOutputSeqOf (augmentationFun f) f`. -/
theorem burkeOutputSeq_eq_of (f : 𝒳 × 𝒰 → 𝒳) (x₀ : 𝒳) (u : ℕ → 𝒰) (t : ℕ) :
    burkeOutputSeq f x₀ u t = burkeOutputSeqOf (augmentationFun f) f x₀ u t := rfl

/-- Shifting time by `m` in `burkeOutputSeq`. -/
theorem burkeOutputSeq_shift (f : 𝒳 × 𝒰 → 𝒳) (x₀ : 𝒳) (u : ℕ → 𝒰) (m k : ℕ) :
    burkeOutputSeq f x₀ u (m + k) =
      burkeOutputSeq f (burkeStepSeq f x₀ u m) (fun j ↦ u (m + j)) k := by
  simp only [burkeOutputSeq_apply, burkeStepSeq_shift]

private def burkePrefixAux (f : 𝒳 × 𝒰 → 𝒳) (n : ℕ) (x₀ : 𝒳) (v : Fin n → 𝒰) :
    ∀ k : ℕ, k ≤ n → 𝒳
  | 0, _ => x₀
  | k + 1, hk => f (burkePrefixAux f n x₀ v k (Nat.le_of_lt hk), v ⟨k, hk⟩)

private theorem burkePrefixAux_eq {f : 𝒳 × 𝒰 → 𝒳} {n : ℕ} (x₀ : 𝒳) (u : ℕ → 𝒰)
    (k : ℕ) (hk : k ≤ n) :
    burkePrefixAux f n x₀ (fun j : Fin n ↦ u j.1) k hk = burkeStepSeq f x₀ u k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [burkePrefixAux, burkeStepSeq_succ, ih (Nat.le_of_lt hk)]

section Measurability

variable [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]

/-- For each time `t`, `(x₀, u) ↦ burkeStepSeq f x₀ u t` is measurable. -/
@[fun_prop]
theorem measurable_burkeStepSeq_eval {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f) (t : ℕ) :
    Measurable (fun p : 𝒳 × (ℕ → 𝒰) ↦ burkeStepSeq f p.1 p.2 t) := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih => exact hf.comp (ih.prodMk ((measurable_pi_apply t).comp measurable_snd))

/-- The path map `(x₀, u) ↦ burkeStepSeq f x₀ u` is measurable. -/
@[fun_prop]
theorem measurable_burkeStepSeq {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f) :
    Measurable (fun p : 𝒳 × (ℕ → 𝒰) ↦ burkeStepSeq f p.1 p.2) :=
  measurable_pi_iff.2 (measurable_burkeStepSeq_eval hf)

/-- For each time `t`, `(x₀, u) ↦ burkeOutputSeqOf g f x₀ u t` is measurable. -/
@[fun_prop]
theorem measurable_burkeOutputSeqOf_eval {f : 𝒳 × 𝒰 → 𝒳} {g : 𝒳 × 𝒰 → 𝒰}
    (hf : Measurable f) (hg : Measurable g) (t : ℕ) :
    Measurable (fun p : 𝒳 × (ℕ → 𝒰) ↦ burkeOutputSeqOf g f p.1 p.2 t) :=
  hg.comp ((measurable_burkeStepSeq_eval hf t).prodMk ((measurable_pi_apply t).comp measurable_snd))

/-- The output path map `(x₀, u) ↦ burkeOutputSeqOf g f x₀ u` is measurable. -/
@[fun_prop]
theorem measurable_burkeOutputSeqOf {f : 𝒳 × 𝒰 → 𝒳} {g : 𝒳 × 𝒰 → 𝒰}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p : 𝒳 × (ℕ → 𝒰) ↦ burkeOutputSeqOf g f p.1 p.2) :=
  measurable_pi_iff.2 (measurable_burkeOutputSeqOf_eval hf hg)

/-- For each time `t`, `(x₀, u) ↦ burkeOutputSeq f x₀ u t` is measurable on standard Borel
spaces. -/
@[fun_prop]
theorem measurable_burkeOutputSeq_eval [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2}) (t : ℕ) :
    Measurable (fun p : 𝒳 × (ℕ → 𝒰) ↦ burkeOutputSeq f p.1 p.2 t) :=
  measurable_burkeOutputSeqOf_eval hf (measurable_augmentationFun_of_standardBorel hf hSymm hDiag) t

/-- The canonical output path map `(x₀, u) ↦ burkeOutputSeq f x₀ u` is measurable on standard
Borel spaces. -/
@[fun_prop]
theorem measurable_burkeOutputSeq [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2}) :
    Measurable (fun p : 𝒳 × (ℕ → 𝒰) ↦ burkeOutputSeq f p.1 p.2) :=
  measurable_pi_iff.2 (measurable_burkeOutputSeq_eval hf hSymm hDiag)

private theorem measurable_burkePrefixAux {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f) (n k : ℕ)
    (hk : k ≤ n) :
    Measurable (fun q : 𝒳 × (Fin n → 𝒰) ↦ burkePrefixAux f n q.1 q.2 k hk) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    exact hf.comp ((ih (Nat.le_of_lt hk)).prodMk
      ((measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp measurable_snd))

end Measurability

end Deterministic1D

/-! ### Section 2: 1D Stationary Markov Chain Recursion and Burke's Theorem -/

section Burke1D

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]

/-- Product projections `Prod.fst` and `Prod.snd` are independent under `μ.prod ν`. -/
theorem indepFun_prod_fst_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Prod.fst : α × β → α) ⟂ᵢ[μ.prod ν] Prod.snd := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  change (μ.prod ν).map id = ((μ.prod ν).fst).prod ((μ.prod ν).snd)
  rw [Measure.map_id, Measure.fst_prod, Measure.snd_prod]

/-- Under `hSymm`, `hDiag`, and `hrev`, the augmentation pair `(f, augmentationFun f)` preserves
`μ.prod ν`. -/
theorem prop_twobasic_prod [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    (μ.prod ν).map (fun p ↦ (f p, augmentationFun f p)) = μ.prod ν :=
  (funext fun p ↦ (augmentationMap_apply f p).symm :
    (fun p ↦ (f p, augmentationFun f p)) = augmentationMap f) ▸ prop_twobasic hf hSymm hDiag hrev

private theorem indepFun_burkePrefix_next (μ : Measure 𝒳) (ν : Measure 𝒰)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    IndepFun (fun p : 𝒳 × (ℕ → 𝒰) ↦ (p.1, fun j : Fin n ↦ p.2 j.1))
      (fun p : 𝒳 × (ℕ → 𝒰) ↦ p.2 n) (μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
  let Q : Measure (ℕ → 𝒰) := Measure.infinitePi fun _ : ℕ ↦ ν
  let A : (ℕ → 𝒰) → (Fin n → 𝒰) := fun u j ↦ u j.1
  let B : (ℕ → 𝒰) → 𝒰 := fun u ↦ u n
  have hA : Measurable A := measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1
  have hB : Measurable B := measurable_pi_apply n
  have hAB : IndepFun A B Q :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ (u : 𝒰) ↦ u)
      (fun _ ↦ measurable_id)).indepFun_prefix (fun _ ↦ measurable_pi_apply _) n
  have hQ_pair : Q.map (fun u ↦ (A u, B u)) = (Q.map A).prod (Q.map B) :=
    hAB.map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable
  have hP₀_pair : (μ.prod Q).map (fun p : 𝒳 × (ℕ → 𝒰) ↦ ((p.1, A p.2), B p.2)) =
      (μ.prod (Q.map A)).prod (Q.map B) := by
    have h1 : (μ.prod Q).map (Prod.map id (fun u ↦ (A u, B u))) =
        μ.prod (Q.map (fun u ↦ (A u, B u))) := by
      rw [← Measure.map_prod_map μ Q measurable_id (hA.prodMk hB), Measure.map_id]
    rw [hQ_pair] at h1
    have h2 := congrArg (Measure.map (MeasurableEquiv.prodAssoc).symm) h1
    rw [Measure.map_map (MeasurableEquiv.prodAssoc).symm.measurable
      (measurable_id.prodMap (hA.prodMk hB))] at h2
    exact h2.trans (measurePreserving_prodAssoc μ (Q.map A) (Q.map B)).symm.map_eq
  have hP₀_fst : (μ.prod Q).map (fun p : 𝒳 × (ℕ → 𝒰) ↦ (p.1, A p.2)) = μ.prod (Q.map A) := by
    rw [show (fun p : 𝒳 × (ℕ → 𝒰) ↦ (p.1, A p.2)) = Prod.map id A from rfl,
      ← Measure.map_prod_map μ Q measurable_id hA, Measure.map_id]
  have hP₀_snd : (μ.prod Q).map (fun p : 𝒳 × (ℕ → 𝒰) ↦ B p.2) = Q.map B := by
    change (μ.prod Q).map (B ∘ Prod.snd) = Q.map B
    rw [← Measure.map_map hB measurable_snd]
    change (μ.prod Q).snd.map B = Q.map B
    rw [Measure.snd_prod]
  have hX : AEMeasurable (fun p : 𝒳 × (ℕ → 𝒰) ↦ (p.1, A p.2)) (μ.prod Q) :=
    (measurable_fst.prodMk (hA.comp measurable_snd)).aemeasurable
  have hY : AEMeasurable (fun p : 𝒳 × (ℕ → 𝒰) ↦ B p.2) (μ.prod Q) :=
    (hB.comp measurable_snd).aemeasurable
  change (fun p : 𝒳 × (ℕ → 𝒰) ↦ (p.1, A p.2)) ⟂ᵢ[μ.prod Q] (fun p : 𝒳 × (ℕ → 𝒰) ↦ B p.2)
  rw [indepFun_iff_map_prod_eq_prod_map_map hX hY, hP₀_fst, hP₀_snd]
  exact hP₀_pair

private theorem hasLaw_burkeStepSeq_canon {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (μ : Measure 𝒳) (ν : Measure 𝒰) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    HasLaw (fun p : 𝒳 × (ℕ → 𝒰) ↦ burkeStepSeq f p.1 p.2)
      (markovChainLaw μ (randFunKernel f hf ν)) (μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
  let P₀ : Measure (𝒳 × (ℕ → 𝒰)) := μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)
  let K := randFunKernel f hf ν
  refine ⟨(measurable_burkeStepSeq hf).aemeasurable, Measure.eq_markovChainLaw μ K ?_ fun n ↦ ?_⟩
  · rw [Measure.map_map (measurable_pi_apply 0) (measurable_burkeStepSeq hf)]
    exact Measure.fst_prod
  · let W : (𝒳 × (ℕ → 𝒰)) → Fin (n + 1) → 𝒳 := fun p i ↦ burkeStepSeq f p.1 p.2 i.1
    let gW : 𝒳 × (Fin n → 𝒰) → Fin (n + 1) → 𝒳 :=
      fun q i ↦ burkePrefixAux f n q.1 q.2 i.1 (Nat.le_of_lt_succ i.2)
    have hgW : Measurable gW :=
      measurable_pi_iff.2 fun i ↦ measurable_burkePrefixAux hf n i.1 (Nat.le_of_lt_succ i.2)
    have hW_eq : W = gW ∘ (fun p : 𝒳 × (ℕ → 𝒰) ↦ (p.1, fun j : Fin n ↦ p.2 j.1)) := by
      funext p i; exact (burkePrefixAux_eq p.1 p.2 i.1 (Nat.le_of_lt_succ i.2)).symm
    have hW_meas : Measurable W := hW_eq ▸ hgW.comp (measurable_fst.prodMk
      ((measurable_pi_iff.2 fun (j : Fin n) ↦ measurable_pi_apply j.1).comp measurable_snd))
    have hWU_ind : IndepFun W (fun p : 𝒳 × (ℕ → 𝒰) ↦ p.2 n) P₀ :=
      hW_eq ▸ (indepFun_burkePrefix_next μ ν n).comp hgW measurable_id
    have hU_law : HasLaw (fun p : 𝒳 × (ℕ → 𝒰) ↦ p.2 n) ν P₀ := by
      refine ⟨((measurable_pi_apply n).comp measurable_snd).aemeasurable, ?_⟩
      change P₀.map ((fun u : ℕ → 𝒰 ↦ u n) ∘ Prod.snd) = ν
      rw [← Measure.map_map (measurable_pi_apply n) measurable_snd]
      change P₀.snd.map (fun u : ℕ → 𝒰 ↦ u n) = ν
      simp only [P₀, Measure.snd_prod, Measure.infinitePi_map_eval]
    let η := K.comap (fun w : Fin (n + 1) → 𝒳 ↦ w (Fin.last n)) (measurable_pi_apply (Fin.last n))
    let F : (Fin (n + 1) → 𝒳) → 𝒰 → 𝒳 := fun w u ↦ f (w (Fin.last n), u)
    have hF : Measurable (Function.uncurry F) :=
      hf.comp (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd)
    have hstep := hWU_ind.map_prodMk_eq_compProd_of_map hW_meas.aemeasurable hU_law η F hF
      fun w ↦ by simp only [η, K, Kernel.comap_apply, randFunKernel_apply, F]
    rw [Measure.map_map (by fun_prop) (measurable_burkeStepSeq hf)]
    change P₀.map (fun p ↦ (W p, F (W p) (p.2 n))) =
      ((P₀.map fun p ↦ burkeStepSeq f p.1 p.2).map (fun x (i : Fin (n + 1)) ↦ x i.1)) ⊗ₘ η
    rw [Measure.map_map (by fun_prop) (measurable_burkeStepSeq hf)]
    exact hstep

/-- **Markov chain path law of the 1D recursion**: if `X₀ ~ μ` and `U ~ ν^ℕ` are independent,
then `t ↦ burkeStepSeq f (X₀ ω) (U ω) t` has law `markovChainLaw μ (randFunKernel f hf ν)`. -/
theorem hasLaw_burkeStepSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f) {μ : Measure 𝒳} {ν : Measure 𝒰}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰}
    (hX₀ : HasLaw X₀ μ P) (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : X₀ ⟂ᵢ[P] U) :
    HasLaw (fun ω t ↦ burkeStepSeq f (X₀ ω) (U ω) t)
      (markovChainLaw μ (randFunKernel f hf ν)) P := by
  have := hX₀.isProbabilityMeasure
  exact (hasLaw_burkeStepSeq_canon hf μ ν).fun_comp (hIndep.hasLaw_prod hX₀ hU)

/-- **Stationarity of the 1D Markov recursion**: shifting `burkeStepSeq` by any `m : ℕ` steps
preserves its path law `markovChainLaw μ K`. -/
theorem hasLaw_burkeStepSeq_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f) {μ : Measure 𝒳} {ν : Measure 𝒰}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hinv : (randFunKernel f hf ν).Invariant μ)
    {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰} (hX₀ : HasLaw X₀ μ P)
    (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P) (hIndep : X₀ ⟂ᵢ[P] U) (m : ℕ) :
    HasLaw (fun ω t ↦ burkeStepSeq f (X₀ ω) (U ω) (t + m))
      (markovChainLaw μ (randFunKernel f hf ν)) P := by
  have hshift := (hasLaw_burkeStepSeq hf hX₀ hU hIndep).processShift_markovChainLaw hinv m
  have hcongr : processShift (fun t ω ↦ burkeStepSeq f (X₀ ω) (U ω) t) m =
      fun ω t ↦ burkeStepSeq f (X₀ ω) (U ω) (t + m) := by
    funext ω t; rw [processShift_apply, Nat.add_comm]
  exact hcongr ▸ hshift

/-- **One-step stationarity of the 1D Markov recursion**: `t ↦ X^{t+1}` has law
`markovChainLaw μ K`. -/
theorem hasLaw_burkeStepSeq_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f) {μ : Measure 𝒳} {ν : Measure 𝒰}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hinv : (randFunKernel f hf ν).Invariant μ)
    {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰} (hX₀ : HasLaw X₀ μ P)
    (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P) (hIndep : X₀ ⟂ᵢ[P] U) :
    HasLaw (fun ω t ↦ burkeStepSeq f (X₀ ω) (U ω) (t + 1))
      (markovChainLaw μ (randFunKernel f hf ν)) P :=
  hasLaw_burkeStepSeq_shift hf hinv hX₀ hU hIndep 1

/-- Distributional stationarity: `(X^{t + m})_t` and `(X^t)_t` are identically distributed. -/
theorem identDistrib_burkeStepSeq_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f) {μ : Measure 𝒳} {ν : Measure 𝒰}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hinv : (randFunKernel f hf ν).Invariant μ)
    {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰} (hX₀ : HasLaw X₀ μ P)
    (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P) (hIndep : X₀ ⟂ᵢ[P] U) (m : ℕ) :
    IdentDistrib (fun ω t ↦ burkeStepSeq f (X₀ ω) (U ω) (t + m))
      (fun ω t ↦ burkeStepSeq f (X₀ ω) (U ω) t) P P :=
  (hasLaw_burkeStepSeq_shift hf hinv hX₀ hU hIndep m).identDistrib
    (hasLaw_burkeStepSeq hf hX₀ hU hIndep)

/-- Splitting off coordinate `0` from an infinite sequence `ℕ → 𝒰`. -/
def splitTail (u : ℕ → 𝒰) : 𝒰 × (ℕ → 𝒰) := (u 0, fun k ↦ u (k + 1))

/-- Measurability of `splitTail`. -/
@[fun_prop]
theorem measurable_splitTail : Measurable (splitTail (𝒰 := 𝒰)) :=
  (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1))

/-- `splitTail` is measure-preserving from `ν^ℕ` to `ν ⊗ ν^ℕ`. -/
theorem measurePreserving_splitTail (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    MeasurePreserving (splitTail (𝒰 := 𝒰))
      (Measure.infinitePi fun _ : ℕ ↦ ν) (ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
  refine ⟨measurable_splitTail, ?_⟩
  let e : Option ℕ ≃ ℕ :=
    { toFun := fun o ↦ Option.elim o 0 Nat.succ
      invFun := fun k ↦ match k with | 0 => none | k + 1 => some k
      left_inv := by rintro (_ | k) <;> rfl
      right_inv := by rintro (_ | k) <;> rfl }
  have he := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ ν) e
  have hcomp : splitTail ∘ ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ 𝒰) e) =
      fun x : Option ℕ → 𝒰 ↦ (x none, fun i ↦ x (some i)) := by
    funext x; refine Prod.ext ?_ (funext fun k ↦ ?_)
    · change x (e.symm 0) = x none; rfl
    · change x (e.symm (k + 1)) = x (some k); rfl
  nth_rw 1 [← he]
  rw [Measure.map_map measurable_splitTail (MeasurableEquiv.measurable _), hcomp]
  exact TauCeti.MeasureTheory.Measure.infinitePi_map_none_some (fun _ : Option ℕ ↦ ν)

private theorem measurePreserving_snoc (ν : Measure 𝒰) [IsProbabilityMeasure ν] (N : ℕ) :
    MeasurePreserving (fun p : (Fin N → 𝒰) × 𝒰 ↦ Fin.snoc (α := fun _ ↦ 𝒰) p.1 p.2)
      ((Measure.pi fun _ : Fin N ↦ ν).prod ν) (Measure.pi fun _ : Fin (N + 1) ↦ ν) := by
  have hm : Measurable (fun p : (Fin N → 𝒰) × 𝒰 ↦ Fin.snoc (α := fun _ ↦ 𝒰) p.1 p.2) := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using measurable_snd
    | cast j =>
      change Measurable fun p : (Fin N → 𝒰) × 𝒰 ↦ Fin.snoc (α := fun _ ↦ 𝒰) p.1 p.2 j.castSucc
      simp_rw [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : (fun p : (Fin N → 𝒰) × 𝒰 ↦ Fin.snoc (α := fun _ ↦ 𝒰) p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun j : Fin N ↦ s j.castSucc) ×ˢ s (Fin.last N) := by
    ext ⟨v, w⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    exact ⟨fun h ↦ ⟨fun j ↦ by simpa using h j.castSucc, by simpa using h (Fin.last N)⟩,
      fun ⟨hv, hw⟩ i ↦ Fin.lastCases (by simpa using hw) (fun j ↦ by simpa using hv j) i⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
    Fin.prod_univ_castSucc]

private theorem measurePreserving_shuffle1 {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μX : Measure 𝒳) (μU : Measure 𝒰) (μA : Measure A) (μB : Measure B)
    [SFinite μX] [SFinite μU] [SFinite μA] [SFinite μB] :
    MeasurePreserving (fun p : (𝒳 × A) × (𝒰 × B) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μX.prod μA).prod (μU.prod μB)) ((μX.prod μU).prod (μA.prod μB)) :=
  ((((measurePreserving_prodAssoc μX μU (μA.prod μB)).symm.comp
    ((MeasurePreserving.id μX).prod (measurePreserving_prodAssoc μU μA μB))).comp
    ((MeasurePreserving.id μX).prod
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id μB)))).comp
    ((MeasurePreserving.id μX).prod (measurePreserving_prodAssoc μA μU μB).symm)).comp
    (measurePreserving_prodAssoc μX μA (μU.prod μB))

private theorem measurePreserving_shuffle2 {A B A' : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace A']
    (μX : Measure 𝒳) (μU : Measure 𝒰) (μA : Measure A) (μB : Measure B) (μA' : Measure A')
    [SFinite μX] [SFinite μU] [SFinite μA] [SFinite μB] [SFinite μA']
    {φ : A × 𝒰 → A'} (hφ : MeasurePreserving φ (μA.prod μU) μA') :
    MeasurePreserving (fun p : (𝒳 × 𝒰) × (A × B) ↦ ((p.1.1, φ (p.2.1, p.1.2)), p.2.2))
      ((μX.prod μU).prod (μA.prod μB)) ((μX.prod μA').prod μB) :=
  ((((measurePreserving_prodAssoc μX μA' μB).symm.comp
    ((MeasurePreserving.id μX).prod (hφ.prod (MeasurePreserving.id μB)))).comp
    ((MeasurePreserving.id μX).prod
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id μB)))).comp
    ((MeasurePreserving.id μX).prod (measurePreserving_prodAssoc μU μA μB).symm)).comp
    (measurePreserving_prodAssoc μX μU (μA.prod μB))

private theorem hasLaw_burkeState_indep_canon {f : 𝒳 × 𝒰 → 𝒳} {g : 𝒳 × 𝒰 → 𝒰}
    (hf : Measurable f) (hg : Measurable g)
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmp : (μ.prod ν).map (fun p ↦ (f p, g p)) = μ.prod ν) (N : ℕ) :
    HasLaw
      (fun p : 𝒳 × (ℕ → 𝒰) ↦
        ((burkeStepSeq f p.1 p.2 N, fun k : Fin N ↦ burkeOutputSeqOf g f p.1 p.2 k.1),
          fun k : ℕ ↦ p.2 (N + k)))
      ((μ.prod (Measure.pi fun _ : Fin N ↦ ν)).prod (Measure.infinitePi fun _ : ℕ ↦ ν))
      (μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
  induction N with
  | zero =>
    have hprod_dirac : μ.prod (Measure.pi fun _ : Fin 0 ↦ ν) =
        Measure.map (fun x ↦ (x, Fin.elim0)) μ := by
      rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ ν) Fin.elim0, Measure.prod_dirac]
    have hmp1 : MeasurePreserving (fun x : 𝒳 ↦ (x, Fin.elim0)) μ
        (μ.prod (Measure.pi fun _ : Fin 0 ↦ ν)) :=
      ⟨measurable_id.prodMk (measurable_pi_iff.2 fun i ↦ Fin.elim0 i), hprod_dirac.symm⟩
    have hmp2 := hmp1.prod (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ ↦ ν))
    have hprod_eq : (fun p : 𝒳 × (ℕ → 𝒰) ↦
          ((burkeStepSeq f p.1 p.2 0, fun k : Fin 0 ↦ burkeOutputSeqOf g f p.1 p.2 k.1),
            fun k : ℕ ↦ p.2 (0 + k))) = Prod.map (fun x ↦ (x, Fin.elim0)) id := by
      funext p; exact Prod.ext (Prod.ext rfl (funext fun k ↦ Fin.elim0 k)) (funext fun k ↦ by simp)
    exact hprod_eq ▸ hmp2.hasLaw
  | succ N ih =>
    let stepMap : (𝒳 × (Fin N → 𝒰)) × (ℕ → 𝒰) → (𝒳 × (Fin (N + 1) → 𝒰)) × (ℕ → 𝒰) :=
      fun q ↦ ((f (q.1.1, q.2 0), Fin.snoc q.1.2 (g (q.1.1, q.2 0))), fun k ↦ q.2 (k + 1))
    have hstep_mp : MeasurePreserving stepMap
        ((μ.prod (Measure.pi fun _ : Fin N ↦ ν)).prod (Measure.infinitePi fun _ : ℕ ↦ ν))
        ((μ.prod (Measure.pi fun _ : Fin (N + 1) ↦ ν)).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) :=
      (((measurePreserving_shuffle2 μ ν (Measure.pi fun _ : Fin N ↦ ν)
        (Measure.infinitePi fun _ : ℕ ↦ ν) (Measure.pi fun _ : Fin (N + 1) ↦ ν)
        (measurePreserving_snoc ν N)).comp
        ((⟨hf.prodMk hg, hmp⟩ : MeasurePreserving (fun p : 𝒳 × 𝒰 ↦ (f p, g p)) _ _).prod
          (MeasurePreserving.id _))).comp
        (measurePreserving_shuffle1 μ ν _ _)).comp
        ((MeasurePreserving.id _).prod (measurePreserving_splitTail ν))
    have hcomp : stepMap ∘ (fun p : 𝒳 × (ℕ → 𝒰) ↦
          ((burkeStepSeq f p.1 p.2 N, fun k : Fin N ↦ burkeOutputSeqOf g f p.1 p.2 k.1),
            fun k : ℕ ↦ p.2 (N + k))) =
        (fun p : 𝒳 × (ℕ → 𝒰) ↦
          ((burkeStepSeq f p.1 p.2 (N + 1),
            fun k : Fin (N + 1) ↦ burkeOutputSeqOf g f p.1 p.2 k.1),
            fun k : ℕ ↦ p.2 (N + 1 + k))) := by
      funext p
      simp only [Function.comp_apply, stepMap, Nat.add_zero, burkeStepSeq_succ]
      refine Prod.ext (Prod.ext rfl (funext fun i ↦ Fin.lastCases
        (by simp [burkeOutputSeqOf_apply]) (fun j ↦ by simp [Fin.snoc_castSucc]) i))
        (funext fun k ↦ by simp [Nat.add_assoc, Nat.add_comm 1 k])
    exact hcomp ▸ hstep_mp.fun_comp_hasLaw ih

/-- **General Burke state–output–tail independence at time `N`**: if `(f, g)` preserves `μ ⊗ ν`,
`X₀ ~ μ`, and `U ~ ν^ℕ` are independent, then `X^N`, `(V^0, ..., V^{N-1})`, and `(U^{N+k})_k`
are mutually independent with joint law `(μ ⊗ ν^N) ⊗ ν^ℕ`. -/
theorem hasLaw_burkeState_indep_of_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} {g : 𝒳 × 𝒰 → 𝒰} (hf : Measurable f) (hg : Measurable g)
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmp : (μ.prod ν).map (fun p ↦ (f p, g p)) = μ.prod ν) {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰}
    (hX₀ : HasLaw X₀ μ P) (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : X₀ ⟂ᵢ[P] U) (N : ℕ) :
    HasLaw (fun ω ↦ ((burkeStepSeq f (X₀ ω) (U ω) N,
        fun k : Fin N ↦ burkeOutputSeqOf g f (X₀ ω) (U ω) k.1), fun k : ℕ ↦ U ω (N + k)))
      ((μ.prod (Measure.pi fun _ : Fin N ↦ ν)).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) P := by
  have := hX₀.isProbabilityMeasure
  exact (hasLaw_burkeState_indep_canon hf hg hmp N).fun_comp (hIndep.hasLaw_prod hX₀ hU)

/-- **Burke state–output–tail independence at time `N` (canonical augmentation)**: under `hSymm`,
`hDiag`, and `μ`-reversibility `hrev` on standard Borel spaces, `X^N`, `(V^0, ..., V^{N-1})`, and
`(U^{N+k})_k` are mutually independent with joint law `(μ ⊗ ν^N) ⊗ ν^ℕ`. -/
theorem hasLaw_burkeState_indep [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰}
    (hX₀ : HasLaw X₀ μ P) (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : X₀ ⟂ᵢ[P] U) (N : ℕ) :
    HasLaw (fun ω ↦ ((burkeStepSeq f (X₀ ω) (U ω) N,
        fun k : Fin N ↦ burkeOutputSeq f (X₀ ω) (U ω) k.1), fun k : ℕ ↦ U ω (N + k)))
      ((μ.prod (Measure.pi fun _ : Fin N ↦ ν)).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) P :=
  hasLaw_burkeState_indep_of_measurePreserving hf
    (measurable_augmentationFun_of_standardBorel hf hSymm hDiag)
    (prop_twobasic_prod hf hSymm hDiag hrev) hX₀ hU hIndep N

/-- **Marginal law of `V^t` (general `g`)**: each output coordinate has law `ν`. -/
theorem hasLaw_burkeOutputSeqOf_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} {g : 𝒳 × 𝒰 → 𝒰} (hf : Measurable f) (hg : Measurable g)
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmp : (μ.prod ν).map (fun p ↦ (f p, g p)) = μ.prod ν) {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰}
    (hX₀ : HasLaw X₀ μ P) (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : X₀ ⟂ᵢ[P] U) (t : ℕ) :
    HasLaw (fun ω ↦ burkeOutputSeqOf g f (X₀ ω) (U ω) t) ν P := by
  have hj := hasLaw_burkeState_indep_of_measurePreserving hf hg hmp hX₀ hU hIndep (t + 1)
  have hp : MeasurePreserving (fun q : (𝒳 × (Fin (t + 1) → 𝒰)) × (ℕ → 𝒰) ↦ q.1.2 (Fin.last t))
      ((μ.prod (Measure.pi fun _ : Fin (t + 1) ↦ ν)).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) ν :=
    (measurePreserving_eval (fun _ : Fin (t + 1) ↦ ν) (Fin.last t)).comp
      (measurePreserving_snd.comp measurePreserving_fst)
  simpa only [Fin.val_last] using hp.fun_comp_hasLaw hj

/-- **Marginal law of `V^t`**: `burkeOutputSeq f (X₀ ω) (U ω) t` has law `ν`. -/
theorem hasLaw_burkeOutputSeq_eval [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰}
    (hX₀ : HasLaw X₀ μ P) (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : X₀ ⟂ᵢ[P] U) (t : ℕ) :
    HasLaw (fun ω ↦ burkeOutputSeq f (X₀ ω) (U ω) t) ν P :=
  hasLaw_burkeOutputSeqOf_eval hf (measurable_augmentationFun_of_standardBorel hf hSymm hDiag)
    (prop_twobasic_prod hf hSymm hDiag hrev) hX₀ hU hIndep t

/-- **One-step independence `(X^{t+1}, V^t) ~ μ ⊗ ν`**: `X^{t+1}` and `V^t` are independent with
joint law `μ.prod ν`. -/
theorem indepFun_burkeStepSeq_succ_burkeOutputSeq [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰}
    (hX₀ : HasLaw X₀ μ P) (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : X₀ ⟂ᵢ[P] U) (t : ℕ) :
    (fun ω ↦ burkeStepSeq f (X₀ ω) (U ω) (t + 1)) ⟂ᵢ[P]
      (fun ω ↦ burkeOutputSeq f (X₀ ω) (U ω) t) ∧
      HasLaw (fun ω ↦ (burkeStepSeq f (X₀ ω) (U ω) (t + 1),
          burkeOutputSeq f (X₀ ω) (U ω) t)) (μ.prod ν) P := by
  have := hX₀.isProbabilityMeasure
  have hj := hasLaw_burkeState_indep hf hSymm hDiag hrev hX₀ hU hIndep (t + 1)
  have hproj : MeasurePreserving
      (fun q : (𝒳 × (Fin (t + 1) → 𝒰)) × (ℕ → 𝒰) ↦ (q.1.1, q.1.2 (Fin.last t)))
      ((μ.prod (Measure.pi fun _ : Fin (t + 1) ↦ ν)).prod (Measure.infinitePi fun _ : ℕ ↦ ν))
      (μ.prod ν) :=
    (MeasurePreserving.id μ |>.prod
      (measurePreserving_eval (fun _ : Fin (t + 1) ↦ ν) (Fin.last t))).comp measurePreserving_fst
  have hpair : HasLaw (fun ω ↦ (burkeStepSeq f (X₀ ω) (U ω) (t + 1),
      burkeOutputSeq f (X₀ ω) (U ω) t)) (μ.prod ν) P := by
    simpa only [Fin.val_last] using hproj.fun_comp_hasLaw hj
  exact ⟨(indepFun_iff_hasLaw_prodMk_prod (measurePreserving_fst.fun_comp_hasLaw hpair)
    (measurePreserving_snd.fun_comp_hasLaw hpair)).2 hpair, hpair⟩

/-- **Finite-prefix output law (general `g`)**: for every `N : ℕ`, `(V^0, ..., V^{N-1})` has
law `Measure.pi (fun _ : Fin N ↦ ν)`. -/
theorem hasLaw_burkeOutputSeqOf_prefix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} {g : 𝒳 × 𝒰 → 𝒰} (hf : Measurable f) (hg : Measurable g)
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmp : (μ.prod ν).map (fun p ↦ (f p, g p)) = μ.prod ν) {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰}
    (hX₀ : HasLaw X₀ μ P) (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : X₀ ⟂ᵢ[P] U) (N : ℕ) :
    HasLaw (fun ω (k : Fin N) ↦ burkeOutputSeqOf g f (X₀ ω) (U ω) k.1)
      (Measure.pi fun _ : Fin N ↦ ν) P :=
  (measurePreserving_snd.comp measurePreserving_fst).fun_comp_hasLaw
    (hasLaw_burkeState_indep_of_measurePreserving hf hg hmp hX₀ hU hIndep N)

/-- **Full output path law (general `g`)**: `ω ↦ (t ↦ burkeOutputSeqOf g f (X₀ ω) (U ω) t)`
has law `Measure.infinitePi (fun _ : ℕ ↦ ν)`. -/
theorem hasLaw_burkeOutputSeqOf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} {g : 𝒳 × 𝒰 → 𝒰} (hf : Measurable f) (hg : Measurable g)
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmp : (μ.prod ν).map (fun p ↦ (f p, g p)) = μ.prod ν) {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰}
    (hX₀ : HasLaw X₀ μ P) (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : X₀ ⟂ᵢ[P] U) :
    HasLaw (fun ω t ↦ burkeOutputSeqOf g f (X₀ ω) (U ω) t)
      (Measure.infinitePi fun _ : ℕ ↦ ν) P := by
  have := hX₀.isProbabilityMeasure
  let V : Ω → ℕ → 𝒰 := fun ω t ↦ burkeOutputSeqOf g f (X₀ ω) (U ω) t
  have hV_aem : AEMeasurable V P :=
    (measurable_burkeOutputSeqOf hf hg).aemeasurable.comp_aemeasurable
      (hIndep.hasLaw_prod hX₀ hU).aemeasurable
  refine ⟨hV_aem, (Measure.eq_infinitePi (fun _ : ℕ ↦ ν) fun s S hS ↦ ?_)⟩
  let N : ℕ := s.sup id + 1
  have hlt : ∀ i ∈ s, i < N := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let t' : Fin N → Set 𝒰 := fun i ↦ if hi : i.1 ∈ s then S i.1 else Set.univ
  have ht' : ∀ i : Fin N, MeasurableSet (t' i) := fun i ↦ by
    by_cases hi : i.1 ∈ s <;> simp [t', hi, hS]
  have hpre : V ⁻¹' (Set.pi s S) =
      (fun ω (k : Fin N) ↦ burkeOutputSeqOf g f (X₀ ω) (U ω) k.1) ⁻¹' (Set.univ.pi t') := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe, t']
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    · by_cases hi : i.1 ∈ s
      · simp only [dite_eq_left hi]; exact h i.1 hi
      · simp [hi]
    · have hi' := h ⟨i, hlt i hi⟩
      rw [dite_eq_left hi] at hi'
      exact hi'
  have hpref := hasLaw_burkeOutputSeqOf_prefix hf hg hmp hX₀ hU hIndep N
  have hV_meas : P.map V (Set.pi s S) = ∏ i ∈ s, ν (S i) := by
    rw [Measure.map_apply_of_aemeasurable hV_aem
        (MeasurableSet.pi s.countable_toSet fun i _ ↦ hS i),
      hpre, ← Measure.map_apply_of_aemeasurable hpref.aemeasurable (MeasurableSet.univ_pi ht'),
      hpref.map_eq, Measure.pi_pi,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N ↦ i.1 ∈ s)
        (fun i ↦ ν (t' i))]
    have hones : (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 ∉ s), ν (t' i)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [t', hi]
    rw [hones, mul_one]
    refine Finset.prod_bij (fun (i : Fin N) _ ↦ (i.1 : ℕ))
      (fun _ hi ↦ (Finset.mem_filter.1 hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, hlt j hj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩)
      (fun i hi ↦ by simp [t', (Finset.mem_filter.1 hi).2])
  exact hV_meas

/-- **Full output path law (canonical Burke theorem)**: `burkeOutputSeq f X₀ U` has law
`Measure.infinitePi (fun _ ↦ ν)`. -/
theorem hasLaw_burkeOutputSeq [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰}
    (hX₀ : HasLaw X₀ μ P) (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : X₀ ⟂ᵢ[P] U) :
    HasLaw (fun ω t ↦ burkeOutputSeq f (X₀ ω) (U ω) t) (Measure.infinitePi fun _ : ℕ ↦ ν) P :=
  hasLaw_burkeOutputSeqOf hf (measurable_augmentationFun_of_standardBorel hf hSymm hDiag)
    (prop_twobasic_prod hf hSymm hDiag hrev) hX₀ hU hIndep

/-- **Independence of the Burke output sequence**: the random variables `V^t` (`t : ℕ`) are
mutually independent with common marginal law `ν`. -/
theorem iIndepFun_burkeOutputSeq [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰}
    (hX₀ : HasLaw X₀ μ P) (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : X₀ ⟂ᵢ[P] U) :
    iIndepFun (fun t ω ↦ burkeOutputSeq f (X₀ ω) (U ω) t) P := by
  have := hX₀.isProbabilityMeasure
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi
    (hasLaw_burkeOutputSeq_eval hf hSymm hDiag hrev hX₀ hU hIndep)
    (hasLaw_burkeOutputSeq hf hSymm hDiag hrev hX₀ hU hIndep).aemeasurable).2
    (hasLaw_burkeOutputSeq hf hSymm hDiag hrev hX₀ hU hIndep)

/-- **Distributional equality `(V^t)_{t ∈ ℕ} ≃_d (U^t)_{t ∈ ℕ}`**: `burkeOutputSeq` is a
distributional copy of `U`. -/
theorem identDistrib_burkeOutputSeq [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰}
    (hX₀ : HasLaw X₀ μ P) (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : X₀ ⟂ᵢ[P] U) :
    IdentDistrib (fun ω t ↦ burkeOutputSeq f (X₀ ω) (U ω) t) U P P :=
  (hasLaw_burkeOutputSeq hf hSymm hDiag hrev hX₀ hU hIndep).identDistrib hU

/-- **Substituting the Burke output sequence into the recursion**: if `X'₀ ~ μ` is independent of
a distributional copy `V` of `burkeOutputSeq f X₀ U`, then the recursion driven by `(X'₀, V)`
produces a distributional copy of `(X^t)_{t ∈ ℕ}`. -/
theorem identDistrib_burkeStepSeq_of_burkeOutputSeq [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) {X₀ : Ω → 𝒳} {U : Ω → ℕ → 𝒰}
    (hX₀ : HasLaw X₀ μ P) (hU : HasLaw U (Measure.infinitePi fun _ : ℕ ↦ ν) P)
    (hIndep : X₀ ⟂ᵢ[P] U) {X'₀ : Ω' → 𝒳} {V : Ω' → ℕ → 𝒰} (hX'₀ : HasLaw X'₀ μ P')
    (hV : IdentDistrib V (fun ω t ↦ burkeOutputSeq f (X₀ ω) (U ω) t) P' P)
    (hIndep' : X'₀ ⟂ᵢ[P'] V) :
    IdentDistrib (fun ω' t ↦ burkeStepSeq f (X'₀ ω') (V ω') t)
      (fun ω t ↦ burkeStepSeq f (X₀ ω) (U ω) t) P' P :=
  (hasLaw_burkeStepSeq hf hX'₀
    (hV.symm.hasLaw (hasLaw_burkeOutputSeq hf hSymm hDiag hrev hX₀ hU hIndep)) hIndep').identDistrib
    (hasLaw_burkeStepSeq hf hX₀ hU hIndep)

end Burke1D

end Papers.arxiv_2408_08646
