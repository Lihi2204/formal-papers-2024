module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarif Ahsan, Xiran Liu, Noah A. Rosenberg,
   "Combinatorics of a dissimilarity measure for pairs of draws from discrete probability
   vectors on finite sets of objects", arXiv:2410.00221, https://arxiv.org/abs/2410.00221.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Entropy
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2410_00221.StateProbabilities

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

/-!
# Expected Dissimilarity Value

This module formalizes Section 4 ("Expected dissimilarity value") of Zarif Ahsan, Xiran Liu, and
Noah A. Rosenberg, *Combinatorics of a dissimilarity measure for pairs of draws from discrete
probability vectors on finite sets of objects* (`arXiv:2410.00221`).

## Main declarations

* `Papers.arxiv_2410_00221.dissimilarity_perm_smul`,
  `Papers.arxiv_2410_00221.identityStateDissimilarity`,
  `Papers.arxiv_2410_00221.identityStateDissimilarity_toIdentityState`: invariance of
  $\mathcal{D}$ under $S_2 \times S_I$ and descent to `IdentityState I K`.
* `Papers.arxiv_2410_00221.expectedDissimilarity`,
  `Papers.arxiv_2410_00221.expectedDissimilarity_def`,
  `Papers.arxiv_2410_00221.expectedDissimilarity_eq_sum_identityState`,
  `Papers.arxiv_2410_00221.expectedDissimilarity_eq_sum_orderedDraw`,
  `Papers.arxiv_2410_00221.expectedDissimilarity_eq_pmf_tsum`: expected dissimilarity
  $\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})]$ and its equivalent representations via
  identity states (eq. (11)), ordered draws, and product `PMF` expectations.
* `Papers.arxiv_2410_00221.expectedDissimilarity_eq_of_pos`,
  `Papers.arxiv_2410_00221.expectedDissimilarity_eq`,
  `expectedDissimilarity_self_eq`: Theorem 4.1, proving $\mathbb{E}[\mathcal{D}(\mathbf{p},
  \mathbf{q})] =
  1 - \langle \mathbf{p}, \mathbf{q} \rangle$ independently of $K$.
* `Papers.arxiv_2410_00221.expectedDissimilarity_self_le_iff`,
  `Papers.arxiv_2410_00221.expectedDissimilarity_lt_self_iff`,
  `Papers.arxiv_2410_00221.exampleDistP`,
  `Papers.arxiv_2410_00221.exampleDistQ`,
  `example_self_dissimilarity_gt_cross`: Corollary 4.2 and the worked example $\mathbf{p} =
  (0.8, 0.2, 0, \dots)$,
  $\mathbf{q} = (0.9, 0.1, 0, \dots)$.
* `Papers.arxiv_2410_00221.half_add_expectedDissimilarity_le`,
  `Papers.arxiv_2410_00221.half_add_expectedDissimilarity_eq_iff`,
  `expectedDissimilarity_self_le_or_le`: Theorem 4.3 and its $\min$-bound consequence.
* `Papers.arxiv_2410_00221.polyploid_joint_witness`: joint intended-domain non-vacuity
  witness on $K = 3, I = 4$.

## Source correspondence

* `main-arxivVersion.tex`:
  * Section 4 ("Expected dissimilarity value", lines 433–519):
    * Identity-state expectation eq. (11) (lines 436–438)
    * Theorem `\label{thm:dissimilarity}` (lines 441–485)
    * Corollary `\label{coro:pppq}` and worked example (lines 488–500)
    * Theorem `\label{thm:avg}` and $\min$-bound consequence (lines 502–519)

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2410_00221

open scoped IdentityStateActions

/-! ### 1. Descent of $\mathcal{D}$ to Identity States -/

section IdentityStateDissimilarity

private lemma dissimilarityVec_apply_eq {I K : ℕ} (g₁ g₂ : CountVector I K) :
    dissimilarityVec g₁ g₂ =
      1 - (∑ a : Fin I, (g₁.count a : ℝ) * (g₂.count a : ℝ)) / (K : ℝ) ^ 2 :=
  rfl

private lemma dissimilarityVec_perm_smul {I K : ℕ} (σ : Equiv.Perm (Fin I))
    (g₁ g₂ : CountVector I K) :
    dissimilarityVec (σ • g₁) (σ • g₂) = dissimilarityVec g₁ g₂ := by
  simp only [dissimilarityVec_apply_eq, perm_smul_countVector_apply]
  congr 2
  exact Fintype.sum_equiv σ⁻¹ _ _ fun _ => rfl

/-- Invariance of the dissimilarity measure $\mathcal{D}$ under the left group action of
$S_2 \times S_I$ on pairs of unordered draws. -/
theorem dissimilarity_perm_smul {I K : ℕ}
    (γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
    (P : UnorderedDraw I K × UnorderedDraw I K) :
    dissimilarity (γ • P).1 (γ • P).2 = dissimilarity P.1 P.2 := by
  rcases γ with ⟨τ, σ⟩
  rcases perm_fin2_cases τ with rfl | rfl
  · have hone : ((1 : Equiv.Perm (Fin 2)), σ) • P = (σ • P.1, σ • P.2) := rfl
    rw [hone, dissimilarity_eq_vec, dissimilarity_eq_vec, countVec_smul, countVec_smul]
    exact dissimilarityVec_perm_smul σ (countVec P.1) (countVec P.2)
  · have hswap : ((Equiv.swap (0 : Fin 2) 1, σ) • P) = (σ • P.2, σ • P.1) := by
      simp [IdentityStateActions.prodPerm_smul_unorderedDraw_def, swapPair_swap]
    rw [hswap, dissimilarity_symm, dissimilarity_eq_vec, dissimilarity_eq_vec,
      countVec_smul, countVec_smul]
    exact dissimilarityVec_perm_smul σ (countVec P.1) (countVec P.2)

/-- Dissimilarity $\mathcal{D}(s)$ of an identity state $s \in \mathcal{C}_I^K$, descending
from `fun P => dissimilarity P.1 P.2` along the $S_2 \times S_I$-orbit quotient. -/
noncomputable def identityStateDissimilarity {I K : ℕ} : IdentityState I K → ℝ :=
  Quotient.lift (fun P : UnorderedDraw I K × UnorderedDraw I K => dissimilarity P.1 P.2)
    fun _ _ ⟨γ, hγ⟩ => by
      rw [← hγ, dissimilarity_perm_smul]

/-- Evaluation of `identityStateDissimilarity` on a representative pair
`toIdentityState P`. -/
@[simp]
theorem identityStateDissimilarity_toIdentityState {I K : ℕ}
    (P : UnorderedDraw I K × UnorderedDraw I K) :
    identityStateDissimilarity (toIdentityState P) = dissimilarity P.1 P.2 :=
  rfl

/-- Nonnegativity of `identityStateDissimilarity` for $K > 0$. -/
theorem identityStateDissimilarity_nonneg {I K : ℕ} (hK : 0 < K) (s : IdentityState I K) :
    0 ≤ identityStateDissimilarity s := by
  induction s using identityState_ind with
  | h P =>
    rw [identityStateDissimilarity_toIdentityState]
    exact dissimilarity_nonneg hK P.1 P.2

/-- Unit upper bound on `identityStateDissimilarity` for $K > 0$. -/
theorem identityStateDissimilarity_le_one {I K : ℕ} (hK : 0 < K) (s : IdentityState I K) :
    identityStateDissimilarity s ≤ 1 := by
  induction s using identityState_ind with
  | h P =>
    rw [identityStateDissimilarity_toIdentityState]
    exact dissimilarity_le_one hK P.1 P.2

end IdentityStateDissimilarity

/-! ### 2. Expected Dissimilarity and Equivalent Sum Representations -/

section ExpectedDissimilarityDef

/-- Expected dissimilarity $\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})]$ between two
independent random unordered size-$K$ draws with replacement from weight vectors
$\mathbf{p}, \mathbf{q} : \mathrm{Fin}\,I \to \mathbb{R}$. -/
noncomputable def expectedDissimilarity (I K : ℕ) (p q : Fin I → ℝ) : ℝ :=
  ∑ G₁ : UnorderedDraw I K, ∑ G₂ : UnorderedDraw I K,
    unorderedDrawProb p G₁ * unorderedDrawProb q G₂ * dissimilarity G₁ G₂

/-- Unfolding formula for `expectedDissimilarity`. -/
theorem expectedDissimilarity_def (I K : ℕ) (p q : Fin I → ℝ) :
    expectedDissimilarity I K p q =
      ∑ G₁ : UnorderedDraw I K, ∑ G₂ : UnorderedDraw I K,
        unorderedDrawProb p G₁ * unorderedDrawProb q G₂ * dissimilarity G₁ G₂ :=
  rfl

/-- Symmetry of expected dissimilarity in the two distributions:
$\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})] =
\mathbb{E}[\mathcal{D}(\mathbf{q}, \mathbf{p})]$. -/
theorem expectedDissimilarity_symm (I K : ℕ) (p q : Fin I → ℝ) :
    expectedDissimilarity I K p q = expectedDissimilarity I K q p := by
  rw [expectedDissimilarity_def, expectedDissimilarity_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun G₂ _ => Finset.sum_congr rfl fun G₁ _ => ?_
  rw [dissimilarity_symm G₁ G₂]
  ring

/-- Expression for `expectedDissimilarity` as a sum over all identity states
$s \in \mathcal{C}_I^K$:
$\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})] =
\sum_{s \in \mathcal{C}_I^K} \mathcal{D}(s) \, \mathbb{P}[s]$. -/
theorem expectedDissimilarity_eq_sum_identityState (I K : ℕ) (p q : Fin I → ℝ) :
    expectedDissimilarity I K p q =
      ∑ s : IdentityState I K, identityStateDissimilarity s * identityStateProb p q s := by
  rw [expectedDissimilarity_def]
  have hsum :
      (∑ P : UnorderedDraw I K × UnorderedDraw I K,
        unorderedDrawProb p P.1 * unorderedDrawProb q P.2 * dissimilarity P.1 P.2) =
        ∑ G₁ : UnorderedDraw I K, ∑ G₂ : UnorderedDraw I K,
          unorderedDrawProb p G₁ * unorderedDrawProb q G₂ * dissimilarity G₁ G₂ :=
    Fintype.sum_prod_type _
  rw [← hsum]
  have hprod :
      (∑ P : UnorderedDraw I K × UnorderedDraw I K,
        unorderedDrawProb p P.1 * unorderedDrawProb q P.2 * dissimilarity P.1 P.2) =
        ∑ P : UnorderedDraw I K × UnorderedDraw I K,
          orderedPairProb p q P * dissimilarity P.1 P.2 := by
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [orderedPairProb_def]
  rw [hprod]
  symm
  have hfib :
      (∑ s : IdentityState I K, identityStateDissimilarity s * identityStateProb p q s) =
        ∑ s : IdentityState I K,
          ∑ P ∈ Finset.univ.filter (fun P : UnorderedDraw I K × UnorderedDraw I K =>
            toIdentityState P = s),
            orderedPairProb p q P * dissimilarity P.1 P.2 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [identityStateProb_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [← (Finset.mem_filter.mp hP).2, identityStateDissimilarity_toIdentityState, mul_comm]
  rw [hfib]
  exact Finset.sum_fiberwise (Finset.univ : Finset (UnorderedDraw I K × UnorderedDraw I K))
    toIdentityState (fun P => orderedPairProb p q P * dissimilarity P.1 P.2)

/-- Fiberwise bridge lifting `expectedDissimilarity` from unordered draws $\mathcal{G}_I^K$ to
ordered draws $\mathcal{A}_I^K$:
$\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})] =
\sum_{X_1, X_2 \in \mathcal{A}_I^K} \mathbb{P}[X_1] \, \mathbb{P}[X_2] \,
\mathcal{D}_{\mathrm{ord}}(X_1, X_2)$. -/
theorem expectedDissimilarity_eq_sum_orderedDraw (I K : ℕ) (p q : Fin I → ℝ) :
    expectedDissimilarity I K p q =
      ∑ X₁ : OrderedDraw I K, ∑ X₂ : OrderedDraw I K,
        orderedDrawProb p X₁ * orderedDrawProb q X₂ * dissimilarityOrd X₁ X₂ := by
  rw [expectedDissimilarity_def]
  have hG₁ : ∀ G₁ : UnorderedDraw I K,
      (∑ G₂ : UnorderedDraw I K,
        unorderedDrawProb p G₁ * unorderedDrawProb q G₂ * dissimilarity G₁ G₂) =
        ∑ X₁ ∈ Finset.univ.filter (fun X₁ : OrderedDraw I K => toUnorderedDraw X₁ = G₁),
          ∑ X₂ : OrderedDraw I K,
            orderedDrawProb p X₁ * orderedDrawProb q X₂ * dissimilarityOrd X₁ X₂ := by
    intro G₁
    have hG₂ : ∀ G₂ : UnorderedDraw I K,
        unorderedDrawProb p G₁ * unorderedDrawProb q G₂ * dissimilarity G₁ G₂ =
          ∑ X₂ ∈ Finset.univ.filter (fun X₂ : OrderedDraw I K => toUnorderedDraw X₂ = G₂),
            unorderedDrawProb p G₁ * orderedDrawProb q X₂ *
              dissimilarity G₁ (toUnorderedDraw X₂) := by
      intro G₂
      rw [unorderedDrawProb_eq_sum_fiber q G₂, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun X₂ hX₂ => ?_
      rw [(Finset.mem_filter.mp hX₂).2]
    simp_rw [hG₂]
    rw [Finset.sum_fiberwise (Finset.univ : Finset (OrderedDraw I K)) toUnorderedDraw
      (fun X₂ => unorderedDrawProb p G₁ * orderedDrawProb q X₂ *
        dissimilarity G₁ (toUnorderedDraw X₂))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X₂ _ => ?_
    rw [unorderedDrawProb_eq_sum_fiber p G₁, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun X₁ hX₁ => ?_
    rw [← (Finset.mem_filter.mp hX₁).2, dissimilarity_toUnorderedDraw]
  simp_rw [hG₁]
  exact Finset.sum_fiberwise (Finset.univ : Finset (OrderedDraw I K)) toUnorderedDraw
    (fun X₁ => ∑ X₂ : OrderedDraw I K,
      orderedDrawProb p X₁ * orderedDrawProb q X₂ * dissimilarityOrd X₁ X₂)

/-- Product `PMF` expectation bridge: when $\mathbf{p}$ and $\mathbf{q}$ are finite probability
distributions, `expectedDissimilarity I K p q` equals the `tsum` expectation of $\mathcal{D}$
under the product probability mass function `(unorderedDrawPMF hp).prod (unorderedDrawPMF hq)`. -/
theorem expectedDissimilarity_eq_pmf_tsum {I K : ℕ} {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    ∑' P : UnorderedDraw I K × UnorderedDraw I K,
      ((unorderedDrawPMF hp).prod (unorderedDrawPMF hq) P).toReal * dissimilarity P.1 P.2 =
      expectedDissimilarity I K p q := by
  rw [tsum_fintype, expectedDissimilarity_def]
  have hsum :
      (∑ P : UnorderedDraw I K × UnorderedDraw I K,
        unorderedDrawProb p P.1 * unorderedDrawProb q P.2 * dissimilarity P.1 P.2) =
        ∑ G₁ : UnorderedDraw I K, ∑ G₂ : UnorderedDraw I K,
          unorderedDrawProb p G₁ * unorderedDrawProb q G₂ * dissimilarity G₁ G₂ :=
    Fintype.sum_prod_type _
  rw [← hsum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [PMF.prod_apply, ENNReal.toReal_mul, toReal_unorderedDrawPMF_apply hp P.1,
    toReal_unorderedDrawPMF_apply hq P.2]

end ExpectedDissimilarityDef

/-! ### 3. Closed-Form Expected Dissimilarity -/

section ClosedFormExpectedDissimilarity

private lemma sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  have h : ∀ a : α, (∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ b : β, f a b c :=
    fun _ => Finset.sum_comm
  simp_rw [h]
  exact Finset.sum_comm

private lemma sum_comm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  rw [sum_comm3 (fun a b c => ∑ d : δ, f a b c d)]
  exact Finset.sum_congr rfl fun c _ => sum_comm3 (fun a b d => f a b c d)

private lemma sum_orderedDrawProb_mul_ite {I n : ℕ} {p : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (s : Fin (n + 1)) (i : Fin I) :
    (∑ X : OrderedDraw I (n + 1),
      orderedDrawProb p X * (if X s = i then (1 : ℝ) else 0)) = p i := by
  let e : Fin I × OrderedDraw I n ≃ OrderedDraw I (n + 1) :=
    (Equiv.prodCongr (Equiv.refl (Fin I)) (orderedDrawEquivFun I n)).trans
      ((Fin.insertNthEquiv (fun _ : Fin (n + 1) => Fin I) s).trans
        (orderedDrawEquivFun I (n + 1)).symm)
  rw [← Fintype.sum_equiv e (fun z : Fin I × OrderedDraw I n =>
    (p z.1 * orderedDrawProb p z.2) * (if z.1 = i then (1 : ℝ) else 0))
    (fun X : OrderedDraw I (n + 1) =>
      orderedDrawProb p X * (if X s = i then (1 : ℝ) else 0))
    fun z => by
      have h0 : e z s = z.1 :=
        Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => Fin I) s z.1 z.2
      have hk : ∀ k : Fin n, e z (s.succAbove k) = z.2 k :=
        Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) => Fin I) s z.1 z.2
      rw [h0]
      simp_rw [orderedDrawProb_def]
      have hprod :
          (∏ k : Fin (n + 1), p (e z k)) = p z.1 * ∏ k : Fin n, p (z.2 k) := by
        rw [Fin.prod_univ_succAbove (fun k : Fin (n + 1) => p (e z k)) s, h0]
        simp_rw [hk]
      rw [hprod]]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ Y : OrderedDraw I n,
      (∑ a : Fin I, (p a * orderedDrawProb p Y) * (if a = i then (1 : ℝ) else 0)) =
        orderedDrawProb p Y * p i := by
    intro Y
    rw [Finset.sum_eq_single (M := ℝ) i
      (fun a _ ha => by simp [ha])
      (fun hmem => (hmem (Finset.mem_univ i)).elim)]
    simp only [↓reduceIte, mul_one]
    ring
  simp_rw [hinner, ← Finset.sum_mul, sum_orderedDrawProb_eq_one hp, one_mul]

private lemma sum_orderedPairProb_ite_eq {I n : ℕ} {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (s t : Fin (n + 1)) :
    (∑ X₁ : OrderedDraw I (n + 1), ∑ X₂ : OrderedDraw I (n + 1),
      orderedDrawProb p X₁ * orderedDrawProb q X₂ *
        (if X₁ s = X₂ t then (1 : ℝ) else 0)) =
      ∑ i : Fin I, p i * q i := by
  have hind : ∀ X₁ X₂ : OrderedDraw I (n + 1),
      (if X₁ s = X₂ t then (1 : ℝ) else 0) =
        ∑ i : Fin I, (if X₁ s = i then (1 : ℝ) else 0) * (if X₂ t = i then (1 : ℝ) else 0) := by
    intro X₁ X₂
    symm
    refine Finset.sum_eq_single (M := ℝ) (X₁ s)
      (fun i _ hi => by rw [ite_eq_right hi.symm, zero_mul])
      (fun hmem => (hmem (Finset.mem_univ (X₁ s))).elim) |>.trans ?_
    simp only [↓reduceIte, one_mul, eq_comm]
  simp_rw [hind, Finset.mul_sum]
  rw [sum_comm3]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : ∀ X₁ X₂ : OrderedDraw I (n + 1),
      orderedDrawProb p X₁ * orderedDrawProb q X₂ *
        ((if X₁ s = i then (1 : ℝ) else 0) * (if X₂ t = i then (1 : ℝ) else 0)) =
        (orderedDrawProb p X₁ * (if X₁ s = i then (1 : ℝ) else 0)) *
          (orderedDrawProb q X₂ * (if X₂ t = i then (1 : ℝ) else 0)) := by
    intro X₁ X₂
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_orderedDrawProb_mul_ite hp s i, sum_orderedDrawProb_mul_ite hq t i]

private lemma dissimilarityOrd_apply_eq {I K : ℕ} (X₁ X₂ : OrderedDraw I K) :
    dissimilarityOrd X₁ X₂ =
      1 - (∑ i : Fin K, ∑ j : Fin K, if X₁ i = X₂ j then (1 : ℝ) else 0) / (K : ℝ) ^ 2 :=
  rfl

/-- Closed-form identity for expected dissimilarity when $K > 0$:
$\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})] = 1 - \sum_{i=1}^I p_i q_i$. -/
theorem expectedDissimilarity_eq_of_pos {I K : ℕ} (hK : 0 < K) {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    expectedDissimilarity I K p q = 1 - ∑ i : Fin I, p i * q i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [expectedDissimilarity_eq_sum_orderedDraw]
  have hsplit : ∀ X₁ X₂ : OrderedDraw I (n + 1),
      orderedDrawProb p X₁ * orderedDrawProb q X₂ * dissimilarityOrd X₁ X₂ =
        orderedDrawProb p X₁ * orderedDrawProb q X₂ -
          (∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
            orderedDrawProb p X₁ * orderedDrawProb q X₂ *
              (if X₁ s = X₂ t then (1 : ℝ) else 0)) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    intro X₁ X₂
    rw [dissimilarityOrd_apply_eq, mul_sub, mul_one, mul_div_assoc', Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hone :
      (∑ X₁ : OrderedDraw I (n + 1), ∑ X₂ : OrderedDraw I (n + 1),
        orderedDrawProb p X₁ * orderedDrawProb q X₂) = 1 := by
    simp_rw [← Finset.mul_sum, sum_orderedDrawProb_eq_one hq, mul_one,
      sum_orderedDrawProb_eq_one hp]
  have hmatch :
      (∑ X₁ : OrderedDraw I (n + 1), ∑ X₂ : OrderedDraw I (n + 1),
        ∑ s : Fin (n + 1), ∑ t : Fin (n + 1),
          orderedDrawProb p X₁ * orderedDrawProb q X₂ *
            (if X₁ s = X₂ t then (1 : ℝ) else 0)) =
        ((n + 1 : ℕ) : ℝ) ^ 2 * ∑ i : Fin I, p i * q i := by
    rw [sum_comm4]
    simp_rw [sum_orderedPairProb_ite_eq hp hq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hden : ((n + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
  rw [hone, hmatch, mul_div_cancel_left₀ _ hden]

/-- Closed-form identity for expected dissimilarity for $K \ge 2$ and $I \ge 2$:
$\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})] = 1 - \sum_{i=1}^I p_i q_i$. -/
theorem expectedDissimilarity_eq {I K : ℕ} (hK : 2 ≤ K) (hI : 2 ≤ I) {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    expectedDissimilarity I K p q = 1 - ∑ i : Fin I, p i * q i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hI
  exact expectedDissimilarity_eq_of_pos (by omega) hp hq

/-- Within-distribution expected dissimilarity for $K \ge 2$ and $I \ge 2$:
$\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{p})] = 1 - \sum_{i=1}^I p_i^2$. -/
theorem expectedDissimilarity_self_eq {I K : ℕ} (hK : 2 ≤ K) (hI : 2 ≤ I) {p : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    expectedDissimilarity I K p p = 1 - ∑ i : Fin I, p i ^ 2 := by
  rw [expectedDissimilarity_eq hK hI hp hp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => (sq (p i)).symm

end ClosedFormExpectedDissimilarity

/-! ### 4. Comparison of Within- and Between-Distribution Expected Dissimilarity -/

section ComparisonAndExamples

/-- Equivalence $\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{p})] \le
\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})] \iff
\langle \mathbf{p}, \mathbf{q} \rangle \le \langle \mathbf{p}, \mathbf{p} \rangle$. -/
theorem expectedDissimilarity_self_le_iff {I K : ℕ} (hK : 2 ≤ K) (hI : 2 ≤ I)
    {p q : Fin I → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) :
    expectedDissimilarity I K p p ≤ expectedDissimilarity I K p q ↔
      ∑ i : Fin I, p i * q i ≤ ∑ i : Fin I, p i ^ 2 := by
  rw [expectedDissimilarity_self_eq hK hI hp, expectedDissimilarity_eq hK hI hp hq,
    sub_le_sub_iff_left]

/-- Strict comparison $\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})] <
\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{p})] \iff
\langle \mathbf{p}, \mathbf{p} \rangle < \langle \mathbf{p}, \mathbf{q} \rangle$. -/
theorem expectedDissimilarity_lt_self_iff {I K : ℕ} (hK : 2 ≤ K) (hI : 2 ≤ I)
    {p q : Fin I → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) :
    expectedDissimilarity I K p q < expectedDissimilarity I K p p ↔
      ∑ i : Fin I, p i ^ 2 < ∑ i : Fin I, p i * q i := by
  rw [expectedDissimilarity_self_eq hK hI hp, expectedDissimilarity_eq hK hI hp hq,
    sub_lt_sub_iff_left]

/-- First worked-example probability vector $\mathbf{p} = (4/5, 1/5, 0, \dots, 0)$ on
$\mathrm{Fin}\,I$. -/
noncomputable def exampleDistP (I : ℕ) : Fin I → ℝ :=
  fun i => if i.val = 0 then 4 / 5 else if i.val = 1 then 1 / 5 else 0

/-- Second worked-example probability vector $\mathbf{q} = (9/10, 1/10, 0, \dots, 0)$ on
$\mathrm{Fin}\,I$. -/
noncomputable def exampleDistQ (I : ℕ) : Fin I → ℝ :=
  fun i => if i.val = 0 then 9 / 10 else if i.val = 1 then 1 / 10 else 0

private lemma sum_fin_add_two {m : ℕ} (f : Fin (m + 2) → ℝ) :
    (∑ i : Fin (m + 2), f i) = f 0 + f 1 + ∑ j : Fin m, f j.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  change f 0 + (f 1 + ∑ j : Fin m, f j.succ.succ) = f 0 + f 1 + ∑ j : Fin m, f j.succ.succ
  rw [add_assoc]

private lemma exampleDistP_isProbDist {I : ℕ} (hI : 2 ≤ I) :
    ProbabilityTheory.IsProbDist (exampleDistP I) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hI
  refine ⟨fun i => by dsimp [exampleDistP]; split_ifs <;> norm_num, ?_⟩
  rw [sum_fin_add_two]
  have htail : (∑ j : Fin m, exampleDistP (m + 2) j.succ.succ) = 0 :=
    Finset.sum_eq_zero fun j _ => by dsimp [exampleDistP]
  rw [htail]
  dsimp [exampleDistP]
  norm_num

private lemma exampleDistQ_isProbDist {I : ℕ} (hI : 2 ≤ I) :
    ProbabilityTheory.IsProbDist (exampleDistQ I) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hI
  refine ⟨fun i => by dsimp [exampleDistQ]; split_ifs <;> norm_num, ?_⟩
  rw [sum_fin_add_two]
  have htail : (∑ j : Fin m, exampleDistQ (m + 2) j.succ.succ) = 0 :=
    Finset.sum_eq_zero fun j _ => by dsimp [exampleDistQ]
  rw [htail]
  dsimp [exampleDistQ]
  norm_num

/-- Worked example for $K \ge 2$ and $I \ge 2$ with $\mathbf{p} = (4/5, 1/5, 0, \dots)$ and
$\mathbf{q} = (9/10, 1/10, 0, \dots)$: both are valid probability distributions,
$\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{p})] = 8/25 = 0.32$,
$\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})] = 13/50 = 0.26$, and
$\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})] <
\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{p})]$. -/
theorem example_self_dissimilarity_gt_cross {I K : ℕ} (hK : 2 ≤ K) (hI : 2 ≤ I) :
    ProbabilityTheory.IsProbDist (exampleDistP I) ∧
      ProbabilityTheory.IsProbDist (exampleDistQ I) ∧
      expectedDissimilarity I K (exampleDistP I) (exampleDistP I) = 8 / 25 ∧
      expectedDissimilarity I K (exampleDistP I) (exampleDistQ I) = 13 / 50 ∧
      expectedDissimilarity I K (exampleDistP I) (exampleDistQ I) <
        expectedDissimilarity I K (exampleDistP I) (exampleDistP I) := by
  have hp : ProbabilityTheory.IsProbDist (exampleDistP I) := exampleDistP_isProbDist hI
  have hq : ProbabilityTheory.IsProbDist (exampleDistQ I) := exampleDistQ_isProbDist hI
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hI
  have hself : expectedDissimilarity (m + 2) K (exampleDistP (m + 2)) (exampleDistP (m + 2)) =
      8 / 25 := by
    rw [expectedDissimilarity_self_eq hK hI hp, sum_fin_add_two]
    have htail : (∑ j : Fin m, exampleDistP (m + 2) j.succ.succ ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        dsimp [exampleDistP]
        norm_num
    rw [htail]
    dsimp [exampleDistP]
    norm_num
  have hcross : expectedDissimilarity (m + 2) K (exampleDistP (m + 2)) (exampleDistQ (m + 2)) =
      13 / 50 := by
    rw [expectedDissimilarity_eq hK hI hp hq, sum_fin_add_two]
    have htail :
        (∑ j : Fin m, exampleDistP (m + 2) j.succ.succ * exampleDistQ (m + 2) j.succ.succ) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        dsimp [exampleDistP]
        norm_num
    rw [htail]
    dsimp [exampleDistP, exampleDistQ]
    norm_num
  refine ⟨hp, hq, hself, hcross, ?_⟩
  rw [hself, hcross]
  norm_num

end ComparisonAndExamples

/-! ### 5. Average Inequality and Lower Bound by Self-Dissimilarities -/

section AverageLowerBound

private lemma expectedDissimilarity_sub_half_add {I K : ℕ} (hK : 2 ≤ K) (hI : 2 ≤ I)
    {p q : Fin I → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) :
    expectedDissimilarity I K p q -
        (1 / 2 : ℝ) * (expectedDissimilarity I K p p + expectedDissimilarity I K q q) =
      (1 / 2 : ℝ) * ∑ i : Fin I, (p i - q i) ^ 2 := by
  rw [expectedDissimilarity_eq hK hI hp hq, expectedDissimilarity_self_eq hK hI hp,
    expectedDissimilarity_self_eq hK hI hq]
  have hsq :
      (∑ i : Fin I, (p i - q i) ^ 2) =
        ∑ i : Fin I, p i ^ 2 + ∑ i : Fin I, q i ^ 2 - 2 * ∑ i : Fin I, p i * q i := by
    have hterm : ∀ i : Fin I, (p i - q i) ^ 2 = p i ^ 2 + q i ^ 2 - 2 * (p i * q i) := by
      intro i
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsq]
  ring

/-- Average lower bound on expected dissimilarity: for $K \ge 2$ and $I \ge 2$ and finite
probability distributions $\mathbf{p}, \mathbf{q}$,
$\frac{1}{2}(\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{p})] +
\mathbb{E}[\mathcal{D}(\mathbf{q}, \mathbf{q})]) \le
\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})]$. -/
theorem half_add_expectedDissimilarity_le {I K : ℕ} (hK : 2 ≤ K) (hI : 2 ≤ I)
    {p q : Fin I → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) :
    (1 / 2 : ℝ) * (expectedDissimilarity I K p p + expectedDissimilarity I K q q) ≤
      expectedDissimilarity I K p q := by
  have hdiff := expectedDissimilarity_sub_half_add hK hI hp hq
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin I, (p i - q i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  linarith

/-- Equality characterization in the average lower bound:
$\frac{1}{2}(\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{p})] +
\mathbb{E}[\mathcal{D}(\mathbf{q}, \mathbf{q})]) =
\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})] \iff \mathbf{p} = \mathbf{q}$. -/
theorem half_add_expectedDissimilarity_eq_iff {I K : ℕ} (hK : 2 ≤ K) (hI : 2 ≤ I)
    {p q : Fin I → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) :
    (1 / 2 : ℝ) * (expectedDissimilarity I K p p + expectedDissimilarity I K q q) =
      expectedDissimilarity I K p q ↔ p = q := by
  have hdiff := expectedDissimilarity_sub_half_add hK hI hp hq
  have hhalf_ne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [eq_comm, ← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hhalf_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (p i - q i)]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero, funext_iff]

/-- Consequence of the average lower bound: $\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})]$
is bounded below by at least one of $\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{p})]$ or
$\mathbb{E}[\mathcal{D}(\mathbf{q}, \mathbf{q})]$. -/
theorem expectedDissimilarity_self_le_or_le {I K : ℕ} (hK : 2 ≤ K) (hI : 2 ≤ I)
    {p q : Fin I → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) :
    expectedDissimilarity I K p p ≤ expectedDissimilarity I K p q ∨
      expectedDissimilarity I K q q ≤ expectedDissimilarity I K p q := by
  have havg := half_add_expectedDissimilarity_le hK hI hp hq
  rcases le_total (expectedDissimilarity I K p p) (expectedDissimilarity I K q q) with hpq | hqp
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end AverageLowerBound

/-! ### 6. Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

/-- Joint intended-domain non-vacuity witness on $K = 3, I = 4$: exhibits two distinct
four-allele probability distributions $\mathbf{p} \ne \mathbf{q}$ and two triploid unordered
draws $G_1, G_2 \in \mathcal{G}_4^3$ simultaneously satisfying all hypotheses of the state
probability and expected dissimilarity theorems. -/
theorem polyploid_joint_witness :
    ∃ (p q : Fin 4 → ℝ) (G₁ G₂ : UnorderedDraw 4 3),
      p ≠ q ∧
      ProbabilityTheory.IsProbDist p ∧
      ProbabilityTheory.IsProbDist q ∧
      (2 ≤ (3 : ℕ) ∧ 2 ≤ (4 : ℕ)) ∧
      (∀ i : Fin 4,
        (countVec G₁).count i ≠ 0 ∨ (countVec G₂).count i ≠ 0 ↔
          i.val < nonzeroColCount (countVec G₁, countVec G₂)) ∧
      (rowEquiv (countVec G₁) (countVec G₂) ↔
        rowSwapEquiv (countVec G₁, countVec G₂)) ∧
      (1 / 2 : ℝ) * (expectedDissimilarity 4 3 p p + expectedDissimilarity 4 3 q q) <
        expectedDissimilarity 4 3 p q := by
  let p : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 8, 1 / 8]
  let q : Fin 4 → ℝ := ![1 / 8, 1 / 8, 1 / 4, 1 / 2]
  let G₁ : UnorderedDraw 4 3 := toUnorderedDraw ⟨![0, 0, 1]⟩
  let G₂ : UnorderedDraw 4 3 := toUnorderedDraw ⟨![1, 2, 2]⟩
  have hpq : p ≠ q := by
    intro h
    have h0 : p 0 = q 0 := congrFun h 0
    norm_num [p, q] at h0
  have hp : ProbabilityTheory.IsProbDist p :=
    ⟨fun i => by fin_cases i <;> norm_num [p], by simp [p, Fin.sum_univ_four]; norm_num⟩
  have hq : ProbabilityTheory.IsProbDist q :=
    ⟨fun i => by fin_cases i <;> norm_num [q], by simp [q, Fin.sum_univ_four]; norm_num⟩
  have hg₁ : countVec G₁ = ⟨![2, 1, 0, 0], by decide⟩ := by
    ext i
    fin_cases i <;> decide
  have hg₂ : countVec G₂ = ⟨![0, 1, 2, 0], by decide⟩ := by
    ext i
    fin_cases i <;> decide
  have hfirst : ∀ i : Fin 4,
      (countVec G₁).count i ≠ 0 ∨ (countVec G₂).count i ≠ 0 ↔
        i.val < nonzeroColCount (countVec G₁, countVec G₂) := by
    rw [hg₁, hg₂]
    decide
  have hsymm :
      rowEquiv (countVec G₁) (countVec G₂) ↔
        rowSwapEquiv (countVec G₁, countVec G₂) := by
    rw [hg₁, hg₂]
    decide
  have hle :
      (1 / 2 : ℝ) * (expectedDissimilarity 4 3 p p + expectedDissimilarity 4 3 q q) ≤
        expectedDissimilarity 4 3 p q :=
    half_add_expectedDissimilarity_le (by omega) (by omega) hp hq
  have hne :
      (1 / 2 : ℝ) * (expectedDissimilarity 4 3 p p + expectedDissimilarity 4 3 q q) ≠
        expectedDissimilarity 4 3 p q :=
    (half_add_expectedDissimilarity_eq_iff (by omega) (by omega) hp hq).not.mpr hpq
  exact ⟨p, q, G₁, G₂, hpq, hp, hq, ⟨by omega, by omega⟩, hfirst, hsymm, lt_of_le_of_ne hle hne⟩

end JointWitness

end Papers.arxiv_2410_00221
