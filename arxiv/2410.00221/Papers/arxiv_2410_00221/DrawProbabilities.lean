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

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2410_00221.Draws

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Probabilities of Ordered and Unordered Draws and Pairs of Draws

This module formalizes Section 3.1 ("Probability of an unordered pair of unordered draws") of
Zarif Ahsan, Xiran Liu, and Noah A. Rosenberg, *Combinatorics of a dissimilarity measure for
pairs of draws from discrete probability vectors on finite sets of objects* (`arXiv:2410.00221`).

## Main declarations

* `Papers.arxiv_2410_00221.orderedDrawProb`: probability $\prod_{k=1}^K p_{X_k}$ of an
  ordered draw $X \in \mathcal{A}_I^K$, together with $S_K$-invariance, count-vector product
  factorization $\prod_{i=1}^I p_i^{g^{(i)}}$, and unit-sum normalization.
* `Papers.arxiv_2410_00221.card_orderedDraw_fiber_eq_multinomial`,
  `Papers.arxiv_2410_00221.card_unorderedDraw_fiber_eq_multinomial`: multinomial fiber count
  $\binom{K}{g^{(1)}, \dots, g^{(I)}}$ for ordered draws sharing a count vector or unordered draw.
* `Papers.arxiv_2410_00221.unorderedDrawProb`,
  `Papers.arxiv_2410_00221.unorderedDrawPMF`: probability $\binom{K}{g^{(1)}, \dots, g^{(I)}}
  \prod_{i=1}^I p_i^{g^{(i)}}$ of an unordered draw $G \in \mathcal{G}_I^K$, fiberwise
  derivation, unit-sum normalization, and induced `PMF`.
* `Papers.arxiv_2410_00221.orderedPairProb`: probability of an ordered pair $(G_1, G_2) \in
  \mathcal{G}_I^K \times \mathcal{G}_I^K$ drawn independently from $p$ and $q$.
* `Papers.arxiv_2410_00221.DrawPairActions.instMulActionUnorderedDrawPair`,
  `Papers.arxiv_2410_00221.UnorderedDrawPair`,
  `Papers.arxiv_2410_00221.toUnorderedDrawPair`: left action of
  $S_2 = \mathrm{Perm}(\mathrm{Fin}\,2)$ on $\mathcal{G}_I^K \times \mathcal{G}_I^K$ and the
  quotient space of unordered pairs of unordered draws.
* `Papers.arxiv_2410_00221.unorderedPairProb`,
  `Papers.arxiv_2410_00221.unorderedPairProb_eq`,
  `Papers.arxiv_2410_00221.sum_unorderedPairProb_eq_one`: exact probability formula for an
  unordered pair $[G_1, G_2]_\sim$ and unit-sum normalization.

## Source correspondence

* `main-arxivVersion.tex`:
  * Section 3.1 ("Probability of an unordered pair of unordered draws", lines 285–365):
    * Ordered draw probability $\mathbb{P}[X_1] = \prod_{i=1}^I p_i^{g_1^{(i)}}$ (lines 288–291)
    * Multinomial fiber count $\binom{K}{g_1^{(1)}, \dots, g_1^{(I)}}$ and unordered draw
      probability $\mathbb{P}[\mathbf{g}_1]$ (lines 292–296)
    * Ordered pair probability $\mathbb{P}[\hat{\mathbf{g}}]$ (eq. (4), lines 352–355)
    * Unordered pair probability $\mathbb{P}[[\hat{\mathbf{g}}]_\sim]$ (eq. `\eqref{eq:row}`,
      lines 357–364)

## Formalization Notes

None.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2410_00221

/-! ### 1. Ordered Draw Probabilities -/

section OrderedDrawProb

/-- Probability of an ordered draw $X \in \mathcal{A}_I^K$ under independent sampling with
replacement from a weight vector $p : \mathrm{Fin}\,I \to \mathbb{R}$, given by
$\prod_{k=1}^K p_{X_k}$. -/
noncomputable def orderedDrawProb {I K : ℕ} (p : Fin I → ℝ) (X : OrderedDraw I K) : ℝ :=
  ∏ k : Fin K, p (X k)

/-- Unfolding formula for `orderedDrawProb`. -/
theorem orderedDrawProb_def {I K : ℕ} (p : Fin I → ℝ) (X : OrderedDraw I K) :
    orderedDrawProb p X = ∏ k : Fin K, p (X k) :=
  rfl

/-- Nonnegativity of `orderedDrawProb` when all coordinates of $p$ are nonnegative. -/
theorem orderedDrawProb_nonneg {I K : ℕ} {p : Fin I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (X : OrderedDraw I K) : 0 ≤ orderedDrawProb p X :=
  Finset.prod_nonneg fun k _ => hp (X k)

/-- Invariance of `orderedDrawProb` under the left action of $S_K$ on ordered draws. -/
theorem orderedDrawProb_smul {I K : ℕ} (p : Fin I → ℝ) (σ : Equiv.Perm (Fin K))
    (X : OrderedDraw I K) : orderedDrawProb p (σ • X) = orderedDrawProb p X := by
  simp only [orderedDrawProb, perm_smul_orderedDraw_apply]
  exact Fintype.prod_equiv σ⁻¹ _ _ fun _ => rfl

/-- Product-of-powers representation of an ordered draw probability in terms of its count vector:
$\prod_{k=1}^K p_{X_k} = \prod_{i=1}^I p_i^{g^{(i)}}$. -/
theorem orderedDrawProb_eq_prod_pow {I K : ℕ} (p : Fin I → ℝ) (X : OrderedDraw I K) :
    orderedDrawProb p X = ∏ i : Fin I, p i ^ (orderedDrawCount X).count i := by
  rw [orderedDrawProb, ← Finset.prod_fiberwise (Finset.univ : Finset (Fin K)) X fun k => p (X k)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hconst :
      (∏ k ∈ Finset.univ.filter fun k : Fin K => X k = i, p (X k)) =
        ∏ _k ∈ Finset.univ.filter fun k : Fin K => X k = i, p i :=
    Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
  rw [hconst, Finset.prod_const, orderedDrawCount_apply]

/-- Normalization of `orderedDrawProb`: when $p$ is a finite probability distribution, the sum of
`orderedDrawProb p X` over all $X \in \mathcal{A}_I^K$ equals $1$. -/
theorem sum_orderedDrawProb_eq_one {I K : ℕ} {p : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    ∑ X : OrderedDraw I K, orderedDrawProb p X = 1 := by
  rw [Fintype.sum_equiv (orderedDrawEquivFun I K) (orderedDrawProb p)
    (fun f : Fin K → Fin I => ∏ k : Fin K, p (f k)) (fun _ => rfl),
    ← Fintype.piFinset_univ, ← Finset.sum_pow', hp.sum_eq_one, one_pow]

/-- When $p$ is a finite probability distribution, `orderedDrawProb p` is a probability
distribution on $\mathcal{A}_I^K$. -/
theorem isProbDist_orderedDrawProb {I K : ℕ} {p : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    ProbabilityTheory.IsProbDist (orderedDrawProb (K := K) p) :=
  ⟨orderedDrawProb_nonneg hp.nonneg, sum_orderedDrawProb_eq_one hp⟩

end OrderedDrawProb

/-! ### 2. Multinomial Fiber Counts -/

section MultinomialFibers

private def orderedDrawFiberEquivOrbit {I K : ℕ} (g : CountVector I K) :
    { X : OrderedDraw I K // orderedDrawCount X = g } ≃
      MulAction.orbit (Equiv.Perm (Fin K)) (orderedDrawOfCountVector g) := by
  refine Equiv.subtypeEquivRight fun X => ?_
  have hrep : orderedDrawCount (orderedDrawOfCountVector g) = g :=
    orderedDrawCount_orderedDrawOfCountVector g
  constructor
  · intro hX
    have hunord : toUnorderedDraw X = toUnorderedDraw (orderedDrawOfCountVector g) := by
      apply countVec_injective
      rw [countVec_toUnorderedDraw, countVec_toUnorderedDraw, hX, hrep]
    obtain ⟨σ, hσ⟩ := toUnorderedDraw_eq_iff.mp hunord.symm
    exact MulAction.mem_orbit_iff.mpr ⟨σ, hσ⟩
  · intro hmem
    obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp hmem
    rw [← hσ, orderedDrawCount_smul, hrep]

private def stabilizerOrderedDrawEquivPiPerm {I K : ℕ} (X₀ : OrderedDraw I K) :
    MulAction.stabilizer (Equiv.Perm (Fin K)) X₀ ≃
      ∀ i : Fin I, Equiv.Perm { k : Fin K // X₀ k = i } where
  toFun σ i :=
    have hinv : ∀ k : Fin K, X₀ (σ.1⁻¹ k) = X₀ k := fun k =>
      DFunLike.congr_fun (MulAction.mem_stabilizer_iff.mp σ.2) k
    have hfwd : ∀ k : Fin K, X₀ (σ.1 k) = X₀ k := fun k => by
      have hk := hinv (σ.1 k)
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hk
      exact hk.symm
    { toFun := fun ⟨k, hk⟩ => ⟨σ.1 k, (hfwd k).trans hk⟩
      invFun := fun ⟨k, hk⟩ => ⟨σ.1⁻¹ k, (hinv k).trans hk⟩
      left_inv := fun ⟨k, _⟩ => Subtype.ext (by simp)
      right_inv := fun ⟨k, _⟩ => Subtype.ext (by simp) }
  invFun τ :=
    let σ : Equiv.Perm (Fin K) :=
      (Equiv.sigmaFiberEquiv X₀).symm.trans
        ((Equiv.sigmaCongrRight τ).trans (Equiv.sigmaFiberEquiv X₀))
    have hstab : σ ∈ MulAction.stabilizer (Equiv.Perm (Fin K)) X₀ := by
      rw [MulAction.mem_stabilizer_iff]
      refine OrderedDraw.ext (funext fun k => ?_)
      change (σ • X₀) k = X₀ k
      rw [perm_smul_orderedDraw_apply]
      have hk : X₀ (σ (σ⁻¹ k)) = X₀ (σ⁻¹ k) := (τ (X₀ (σ⁻¹ k)) ⟨σ⁻¹ k, rfl⟩).2
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hk
      exact hk.symm
    ⟨σ, hstab⟩
  left_inv σ := by
    ext k
    rfl
  right_inv τ := by
    ext i ⟨k, hk⟩
    cases hk
    rfl

/-- Number of ordered draws $X \in \mathcal{A}_I^K$ with a given count vector $\mathbf{g}$:
$|\{X \in \mathcal{A}_I^K \mid \mathrm{count}(X) = \mathbf{g}\}| =
\binom{K}{g^{(1)}, g^{(2)}, \dots, g^{(I)}}$. -/
theorem card_orderedDraw_fiber_eq_multinomial (I K : ℕ) (g : CountVector I K) :
    Fintype.card { X : OrderedDraw I K // orderedDrawCount X = g } =
      Nat.multinomial Finset.univ g.count := by
  classical
  let X₀ : OrderedDraw I K := orderedDrawOfCountVector g
  have horbit :
      Fintype.card { X : OrderedDraw I K // orderedDrawCount X = g } =
        Fintype.card (MulAction.orbit (Equiv.Perm (Fin K)) X₀) :=
    Fintype.card_congr (orderedDrawFiberEquivOrbit g)
  have hstab :
      Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin K)) X₀) =
        ∏ i : Fin I, (g.count i)! := by
    rw [Fintype.card_congr (stabilizerOrderedDrawEquivPiPerm X₀), Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.card_perm, Fintype.card_subtype]
    have hi : (Finset.univ.filter fun k : Fin K => X₀ k = i).card = g.count i := by
      rw [← orderedDrawCount_apply, orderedDrawCount_orderedDrawOfCountVector]
    rw [hi]
  have hmul :
      Fintype.card { X : OrderedDraw I K // orderedDrawCount X = g } *
          (∏ i : Fin I, (g.count i)!) =
        (∑ i : Fin I, g.count i)! := by
    rw [horbit, ← hstab, MulAction.card_orbit_mul_card_stabilizer_eq_card_group,
      Fintype.card_perm, Fintype.card_fin, g.sum_eq]
  have hspec :
      (∏ i : Fin I, (g.count i)!) * Nat.multinomial Finset.univ g.count =
        (∑ i : Fin I, g.count i)! :=
    Nat.multinomial_spec Finset.univ g.count
  have hpos : 0 < ∏ i : Fin I, (g.count i)! :=
    Finset.prod_pos fun i _ => Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans (by rw [mul_comm, hspec]))

/-- Number of ordered draws $X \in \mathcal{A}_I^K$ projecting to a given unordered draw
$G \in \mathcal{G}_I^K$:
$|\{X \in \mathcal{A}_I^K \mid [X] = G\}| = \binom{K}{g^{(1)}, g^{(2)}, \dots, g^{(I)}}$. -/
theorem card_unorderedDraw_fiber_eq_multinomial (I K : ℕ) (G : UnorderedDraw I K) :
    Fintype.card { X : OrderedDraw I K // toUnorderedDraw X = G } =
      Nat.multinomial Finset.univ (countVec G).count := by
  have hequiv :
      { X : OrderedDraw I K // toUnorderedDraw X = G } ≃
        { X : OrderedDraw I K // orderedDrawCount X = countVec G } :=
    Equiv.subtypeEquivRight fun X => by
      rw [← countVec_injective.eq_iff, countVec_toUnorderedDraw]
  rw [Fintype.card_congr hequiv, card_orderedDraw_fiber_eq_multinomial]

/-- Finset-cardinality form of the multinomial fiber count for an unordered draw
$G \in \mathcal{G}_I^K$. -/
theorem card_filter_toUnorderedDraw_eq_multinomial (I K : ℕ) (G : UnorderedDraw I K) :
    (Finset.univ.filter fun X : OrderedDraw I K => toUnorderedDraw X = G).card =
      Nat.multinomial Finset.univ (countVec G).count := by
  rw [← Fintype.card_subtype]
  exact card_unorderedDraw_fiber_eq_multinomial I K G

end MultinomialFibers

/-! ### 3. Unordered Draw Probabilities -/

section UnorderedDrawProb

/-- Probability of obtaining an unordered draw $G \in \mathcal{G}_I^K$ with count vector
$\mathbf{g} = \mathrm{countVec}(G)$ under independent sampling from $p : \mathrm{Fin}\,I \to
\mathbb{R}$:
$\mathbb{P}[G] = \binom{K}{g^{(1)}, g^{(2)}, \dots, g^{(I)}} \prod_{i=1}^I p_i^{g^{(i)}}$. -/
noncomputable def unorderedDrawProb {I K : ℕ} (p : Fin I → ℝ) (G : UnorderedDraw I K) : ℝ :=
  (Nat.multinomial Finset.univ (countVec G).count : ℝ) *
    ∏ i : Fin I, p i ^ (countVec G).count i

/-- Unfolding formula for `unorderedDrawProb`. -/
theorem unorderedDrawProb_def {I K : ℕ} (p : Fin I → ℝ) (G : UnorderedDraw I K) :
    unorderedDrawProb p G =
      (Nat.multinomial Finset.univ (countVec G).count : ℝ) *
        ∏ i : Fin I, p i ^ (countVec G).count i :=
  rfl

/-- Nonnegativity of `unorderedDrawProb` when all coordinates of $p$ are nonnegative. -/
theorem unorderedDrawProb_nonneg {I K : ℕ} {p : Fin I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (G : UnorderedDraw I K) : 0 ≤ unorderedDrawProb p G :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hp i) _)

/-- Fiberwise characterization of `unorderedDrawProb`: the probability of an unordered draw $G$
equals the sum of `orderedDrawProb p X` over all ordered draws $X \in \mathcal{A}_I^K$ with
$[X] = G$. -/
theorem unorderedDrawProb_eq_sum_fiber {I K : ℕ} (p : Fin I → ℝ) (G : UnorderedDraw I K) :
    unorderedDrawProb p G =
      ∑ X ∈ Finset.univ.filter (fun X => toUnorderedDraw X = G), orderedDrawProb p X := by
  have hconst :
      (∑ X ∈ Finset.univ.filter (fun X => toUnorderedDraw X = G), orderedDrawProb p X) =
        ∑ _X ∈ Finset.univ.filter (fun X => toUnorderedDraw X = G),
          ∏ i : Fin I, p i ^ (countVec G).count i := by
    refine Finset.sum_congr rfl fun X hX => ?_
    rw [orderedDrawProb_eq_prod_pow, ← countVec_toUnorderedDraw X, (Finset.mem_filter.mp hX).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, card_filter_toUnorderedDraw_eq_multinomial,
    unorderedDrawProb]

/-- Normalization of `unorderedDrawProb`: when $p$ is a finite probability distribution, the sum
of `unorderedDrawProb p G` over all $G \in \mathcal{G}_I^K$ equals $1$. -/
theorem sum_unorderedDrawProb_eq_one {I K : ℕ} {p : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    ∑ G : UnorderedDraw I K, unorderedDrawProb p G = 1 := by
  simp_rw [unorderedDrawProb_eq_sum_fiber]
  rw [Finset.sum_fiberwise (Finset.univ : Finset (OrderedDraw I K)) toUnorderedDraw
    (orderedDrawProb p)]
  exact sum_orderedDrawProb_eq_one hp

/-- When $p$ is a finite probability distribution, `unorderedDrawProb p` is a probability
distribution on $\mathcal{G}_I^K$. -/
theorem isProbDist_unorderedDrawProb {I K : ℕ} {p : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    ProbabilityTheory.IsProbDist (unorderedDrawProb (K := K) p) :=
  ⟨unorderedDrawProb_nonneg hp.nonneg, sum_unorderedDrawProb_eq_one hp⟩

/-- Probability mass function on `UnorderedDraw I K` induced by a finite probability distribution
$p : \mathrm{Fin}\,I \to \mathbb{R}$. -/
noncomputable def unorderedDrawPMF {I K : ℕ} {p : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) : PMF (UnorderedDraw I K) :=
  (isProbDist_unorderedDrawProb hp).toPMF

/-- Evaluating `unorderedDrawPMF hp` at $G \in \mathcal{G}_I^K$ and taking `.toReal` recovers
`unorderedDrawProb p G`. -/
@[simp]
theorem toReal_unorderedDrawPMF_apply {I K : ℕ} {p : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (G : UnorderedDraw I K) :
    (unorderedDrawPMF hp G).toReal = unorderedDrawProb p G :=
  (isProbDist_unorderedDrawProb hp).toReal_toPMF_apply G

end UnorderedDrawProb

/-! ### 4. Ordered Pair Probabilities -/

section OrderedPairProb

/-- Probability of an ordered pair $(G_1, G_2) \in \mathcal{G}_I^K \times \mathcal{G}_I^K$ of
independent unordered draws sampled from $p$ and $q$, respectively:
$\mathbb{P}[(G_1, G_2)] = \mathbb{P}_p[G_1] \, \mathbb{P}_q[G_2]$. -/
noncomputable def orderedPairProb {I K : ℕ} (p q : Fin I → ℝ)
    (P : UnorderedDraw I K × UnorderedDraw I K) : ℝ :=
  unorderedDrawProb p P.1 * unorderedDrawProb q P.2

/-- Unfolding formula for `orderedPairProb`. -/
theorem orderedPairProb_def {I K : ℕ} (p q : Fin I → ℝ)
    (P : UnorderedDraw I K × UnorderedDraw I K) :
    orderedPairProb p q P = unorderedDrawProb p P.1 * unorderedDrawProb q P.2 :=
  rfl

/-- Nonnegativity of `orderedPairProb` when all coordinates of $p$ and $q$ are nonnegative. -/
theorem orderedPairProb_nonneg {I K : ℕ} {p q : Fin I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (P : UnorderedDraw I K × UnorderedDraw I K) :
    0 ≤ orderedPairProb p q P :=
  mul_nonneg (unorderedDrawProb_nonneg hp P.1) (unorderedDrawProb_nonneg hq P.2)

/-- Expanded multinomial-product formula for the probability of an ordered pair $(G_1, G_2)$ of
unordered draws:
$\mathbb{P}[(G_1, G_2)] = \binom{K}{g_1^{(1)}, \dots, g_1^{(I)}}
\binom{K}{g_2^{(1)}, \dots, g_2^{(I)}} \prod_{i=1}^I p_i^{g_1^{(i)}} q_i^{g_2^{(i)}}$. -/
theorem orderedPairProb_eq {I K : ℕ} (p q : Fin I → ℝ)
    (P : UnorderedDraw I K × UnorderedDraw I K) :
    orderedPairProb p q P =
      (Nat.multinomial Finset.univ (countVec P.1).count : ℝ) *
        (Nat.multinomial Finset.univ (countVec P.2).count : ℝ) *
        ∏ i : Fin I, p i ^ (countVec P.1).count i * q i ^ (countVec P.2).count i := by
  simp only [orderedPairProb, unorderedDrawProb, Finset.prod_mul_distrib]
  ring

/-- Normalization of `orderedPairProb`: when $p$ and $q$ are finite probability distributions,
the sum of `orderedPairProb p q P` over all $P \in \mathcal{G}_I^K \times \mathcal{G}_I^K$ equals
$1$. -/
theorem sum_orderedPairProb_eq_one {I K : ℕ} {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    ∑ P : UnorderedDraw I K × UnorderedDraw I K, orderedPairProb p q P = 1 := by
  simp only [orderedPairProb, Fintype.sum_prod_type, ← Finset.mul_sum,
    sum_unorderedDrawProb_eq_one hp, sum_unorderedDrawProb_eq_one hq, mul_one]

/-- When $p$ and $q$ are finite probability distributions, `orderedPairProb p q` is a probability
distribution on $\mathcal{G}_I^K \times \mathcal{G}_I^K$. -/
theorem isProbDist_orderedPairProb {I K : ℕ} {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    ProbabilityTheory.IsProbDist (orderedPairProb (K := K) p q) :=
  ⟨orderedPairProb_nonneg hp.nonneg hq.nonneg, sum_orderedPairProb_eq_one hp hq⟩

/-- Product probability mass function on `UnorderedDraw I K × UnorderedDraw I K` induced by
finite probability distributions $p$ and $q$. -/
noncomputable def orderedPairPMF {I K : ℕ} {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    PMF (UnorderedDraw I K × UnorderedDraw I K) :=
  (isProbDist_orderedPairProb hp hq).toPMF

/-- Evaluating `orderedPairPMF hp hq` at $P$ and taking `.toReal` recovers `orderedPairProb p q P`.
-/
@[simp]
theorem toReal_orderedPairPMF_apply {I K : ℕ} {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (P : UnorderedDraw I K × UnorderedDraw I K) :
    (orderedPairPMF hp hq P).toReal = orderedPairProb p q P :=
  (isProbDist_orderedPairProb hp hq).toReal_toPMF_apply P

end OrderedPairProb

/-! ### 5. Unordered Pairs of Unordered Draws and Their Probabilities -/

section UnorderedPairProb

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

namespace DrawPairActions

/-- Left group action of $S_2 = \mathrm{Perm}(\mathrm{Fin}\,2)$ on ordered pairs
$(G_1, G_2) \in \mathcal{G}_I^K \times \mathcal{G}_I^K$, swapping the two draws when
$\tau(0) = 1$ and fixing the pair when $\tau(0) = 0$. -/
scoped instance instMulActionUnorderedDrawPair (I K : ℕ) :
    MulAction (Equiv.Perm (Fin 2)) (UnorderedDraw I K × UnorderedDraw I K) where
  smul τ P := if τ 0 = 1 then (P.2, P.1) else P
  one_smul P := by
    change (if (1 : Equiv.Perm (Fin 2)) 0 = 1 then (P.2, P.1) else P) = P
    simp
  mul_smul τ₁ τ₂ P := by
    change (if (τ₁ * τ₂) 0 = 1 then (P.2, P.1) else P) =
      (if τ₁ 0 = 1 then
        ((if τ₂ 0 = 1 then (P.2, P.1) else P).2,
          (if τ₂ 0 = 1 then (P.2, P.1) else P).1)
      else (if τ₂ 0 = 1 then (P.2, P.1) else P))
    rw [Equiv.Perm.mul_apply]
    rcases fin_two_eq_zero_or_one (τ₂ 0) with h2 | h2 <;>
      rcases fin_two_eq_zero_or_one (τ₁ 0) with h1 | h1
    · simp [h1, h2]
    · rcases fin_two_eq_zero_or_one (τ₁ 1) with h11 | h11
      · simp [h1, h2]
      · exact absurd (τ₁.injective (h11.trans h1.symm)) (by decide)
    · rcases fin_two_eq_zero_or_one (τ₁ 1) with h11 | h11
      · exact absurd (τ₁.injective (h11.trans h1.symm)) (by decide)
      · simp [h1, h2, h11]
    · rcases fin_two_eq_zero_or_one (τ₁ 1) with h11 | h11
      · simp [h1, h2, h11]
      · exact absurd (τ₁.injective (h11.trans h1.symm)) (by decide)

/-- Unfolding formula for the $S_2$-action on `UnorderedDraw I K × UnorderedDraw I K`. -/
theorem perm_smul_unorderedDrawPair_def {I K : ℕ} (τ : Equiv.Perm (Fin 2))
    (P : UnorderedDraw I K × UnorderedDraw I K) :
    τ • P = if τ 0 = 1 then (P.2, P.1) else P :=
  rfl

/-- An element $\tau \in \mathrm{Perm}(\mathrm{Fin}\,2)$ with $\tau(0) = 0$ acts trivially on
ordered pairs of unordered draws. -/
@[scoped simp]
theorem perm_smul_unorderedDrawPair_of_zero {I K : ℕ} {τ : Equiv.Perm (Fin 2)} (h : τ 0 = 0)
    (P : UnorderedDraw I K × UnorderedDraw I K) : τ • P = P := by
  rw [perm_smul_unorderedDrawPair_def]
  simp [h]

/-- An element $\tau \in \mathrm{Perm}(\mathrm{Fin}\,2)$ with $\tau(0) = 1$ swaps the components
of an ordered pair of unordered draws. -/
@[scoped simp]
theorem perm_smul_unorderedDrawPair_of_one {I K : ℕ} {τ : Equiv.Perm (Fin 2)} (h : τ 0 = 1)
    (P : UnorderedDraw I K × UnorderedDraw I K) : τ • P = (P.2, P.1) := by
  rw [perm_smul_unorderedDrawPair_def]
  simp [h]

/-- The transposition `Equiv.swap 0 1` swaps the two components of an ordered pair of unordered
draws. -/
theorem swap_smul_unorderedDrawPair {I K : ℕ} (P : UnorderedDraw I K × UnorderedDraw I K) :
    (Equiv.swap (0 : Fin 2) 1) • P = (P.2, P.1) :=
  perm_smul_unorderedDrawPair_of_one (Equiv.swap_apply_left 0 1) P

end DrawPairActions

section UseUnorderedDrawPairAction

open scoped DrawPairActions

/-- The space of unordered pairs of unordered draws of size $K$ from $\mathrm{Fin}\,I$, defined
as the orbit quotient $(\mathcal{G}_I^K \times \mathcal{G}_I^K) / S_2$. -/
def UnorderedDrawPair (I K : ℕ) : Type :=
  Quotient (@MulAction.orbitRel (Equiv.Perm (Fin 2))
    (UnorderedDraw I K × UnorderedDraw I K) _
    (DrawPairActions.instMulActionUnorderedDrawPair I K))

/-- Canonical quotient map sending an ordered pair $(G_1, G_2) \in \mathcal{G}_I^K \times
\mathcal{G}_I^K$ to its unordered pair $[G_1, G_2]_\sim$. -/
def toUnorderedDrawPair {I K : ℕ} (P : UnorderedDraw I K × UnorderedDraw I K) :
    UnorderedDrawPair I K :=
  @Quotient.mk' (UnorderedDraw I K × UnorderedDraw I K)
    (@MulAction.orbitRel (Equiv.Perm (Fin 2))
      (UnorderedDraw I K × UnorderedDraw I K) _
      (DrawPairActions.instMulActionUnorderedDrawPair I K)) P

/-- Invariance of `toUnorderedDrawPair` under the $S_2$-action. -/
@[scoped simp]
theorem toUnorderedDrawPair_smul {I K : ℕ} (τ : Equiv.Perm (Fin 2))
    (P : UnorderedDraw I K × UnorderedDraw I K) :
    toUnorderedDrawPair (τ • P) = toUnorderedDrawPair P :=
  Quotient.sound ⟨τ, rfl⟩

/-- Symmetry of `toUnorderedDrawPair` under swapping the two draws. -/
theorem toUnorderedDrawPair_swap {I K : ℕ} (G₁ G₂ : UnorderedDraw I K) :
    toUnorderedDrawPair (G₂, G₁) = toUnorderedDrawPair (G₁, G₂) := by
  simpa using toUnorderedDrawPair_smul (Equiv.swap (0 : Fin 2) 1) (G₁, G₂)

/-- Equality characterization in `UnorderedDrawPair I K`: two ordered pairs project to the same
unordered pair if and only if they agree directly or after swapping coordinates. -/
theorem toUnorderedDrawPair_eq_iff {I K : ℕ}
    {P₁ P₂ : UnorderedDraw I K × UnorderedDraw I K} :
    toUnorderedDrawPair P₁ = toUnorderedDrawPair P₂ ↔
      (P₁.1 = P₂.1 ∧ P₁.2 = P₂.2) ∨ (P₁.1 = P₂.2 ∧ P₁.2 = P₂.1) := by
  constructor
  · intro h
    rcases Quotient.exact h with ⟨τ, hτ⟩
    rcases fin_two_eq_zero_or_one (τ 0) with h0 | h0
    · left
      have hp : P₂ = P₁ := by simpa [h0] using hτ
      exact ⟨congrArg Prod.fst hp.symm, congrArg Prod.snd hp.symm⟩
    · right
      have hp : (P₂.2, P₂.1) = P₁ := by simpa [h0] using hτ
      exact ⟨congrArg Prod.fst hp.symm, congrArg Prod.snd hp.symm⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hp : P₁ = P₂ := Prod.ext h1 h2
      rw [hp]
    · have hp : P₁ = (P₂.2, P₂.1) := Prod.ext h1 h2
      rw [hp, toUnorderedDrawPair_swap]

/-- Induction principle for `UnorderedDrawPair I K` along `toUnorderedDrawPair`. -/
theorem unorderedDrawPair_ind {I K : ℕ} {motive : UnorderedDrawPair I K → Prop}
    (h : ∀ P : UnorderedDraw I K × UnorderedDraw I K, motive (toUnorderedDrawPair P))
    (U : UnorderedDrawPair I K) : motive U :=
  Quotient.ind h U

instance instDecidableEqUnorderedDrawPair (I K : ℕ) :
    DecidableEq (UnorderedDrawPair I K) :=
  let _ : DecidableRel
      (@MulAction.orbitRel (Equiv.Perm (Fin 2))
        (UnorderedDraw I K × UnorderedDraw I K) _
        (DrawPairActions.instMulActionUnorderedDrawPair I K)).r :=
    fun P₁ P₂ =>
      decidable_of_iff (P₂ = P₁ ∨ (P₂.2, P₂.1) = P₁)
        ⟨fun h => by
          rcases h with rfl | rfl
          · exact ⟨1, by simp⟩
          · exact ⟨Equiv.swap 0 1, by simp⟩,
         fun ⟨τ, hτ⟩ => by
          rcases fin_two_eq_zero_or_one (τ 0) with h0 | h0
          · left; simpa [h0] using hτ
          · right; simpa [h0] using hτ⟩
  Quotient.decidableEq

instance instFintypeUnorderedDrawPair (I K : ℕ) :
    Fintype (UnorderedDrawPair I K) :=
  let _ : DecidableRel
      (@MulAction.orbitRel (Equiv.Perm (Fin 2))
        (UnorderedDraw I K × UnorderedDraw I K) _
        (DrawPairActions.instMulActionUnorderedDrawPair I K)).r :=
    fun P₁ P₂ =>
      decidable_of_iff (P₂ = P₁ ∨ (P₂.2, P₂.1) = P₁)
        ⟨fun h => by
          rcases h with rfl | rfl
          · exact ⟨1, by simp⟩
          · exact ⟨Equiv.swap 0 1, by simp⟩,
         fun ⟨τ, hτ⟩ => by
          rcases fin_two_eq_zero_or_one (τ 0) with h0 | h0
          · left; simpa [h0] using hτ
          · right; simpa [h0] using hτ⟩
  Quotient.fintype _

instance instInhabitedUnorderedDrawPair (I K : ℕ) [NeZero I] :
    Inhabited (UnorderedDrawPair I K) :=
  ⟨toUnorderedDrawPair (default, default)⟩

end UseUnorderedDrawPairAction

/-- Probability of an unordered pair $U \in (\mathcal{G}_I^K \times \mathcal{G}_I^K) / S_2$ of
unordered draws, obtained by summing `orderedPairProb p q P` over all ordered pairs $P$ in the
orbit $U$. -/
noncomputable def unorderedPairProb {I K : ℕ} (p q : Fin I → ℝ) (U : UnorderedDrawPair I K) :
    ℝ :=
  ∑ P ∈ Finset.univ.filter (fun P => toUnorderedDrawPair P = U), orderedPairProb p q P

/-- Unfolding formula for `unorderedPairProb`. -/
theorem unorderedPairProb_def {I K : ℕ} (p q : Fin I → ℝ) (U : UnorderedDrawPair I K) :
    unorderedPairProb p q U =
      ∑ P ∈ Finset.univ.filter (fun P => toUnorderedDrawPair P = U), orderedPairProb p q P :=
  rfl

/-- Nonnegativity of `unorderedPairProb` when all coordinates of $p$ and $q$ are nonnegative. -/
theorem unorderedPairProb_nonneg {I K : ℕ} {p q : Fin I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (U : UnorderedDrawPair I K) : 0 ≤ unorderedPairProb p q U :=
  Finset.sum_nonneg fun P _ => orderedPairProb_nonneg hp hq P

/-- Normalization of `unorderedPairProb`: when $p$ and $q$ are finite probability distributions,
the sum of `unorderedPairProb p q U` over all unordered pairs $U$ equals $1$. -/
theorem sum_unorderedPairProb_eq_one {I K : ℕ} {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    ∑ U : UnorderedDrawPair I K, unorderedPairProb p q U = 1 := by
  simp_rw [unorderedPairProb_def]
  rw [Finset.sum_fiberwise (Finset.univ : Finset (UnorderedDraw I K × UnorderedDraw I K))
    toUnorderedDrawPair (orderedPairProb p q)]
  exact sum_orderedPairProb_eq_one hp hq

/-- When $p$ and $q$ are finite probability distributions, `unorderedPairProb p q` is a
probability distribution on `UnorderedDrawPair I K`. -/
theorem isProbDist_unorderedPairProb {I K : ℕ} {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    ProbabilityTheory.IsProbDist (unorderedPairProb (K := K) p q) :=
  ⟨unorderedPairProb_nonneg hp.nonneg hq.nonneg, sum_unorderedPairProb_eq_one hp hq⟩

/-- Probability mass function on `UnorderedDrawPair I K` induced by finite probability
distributions $p$ and $q$. -/
noncomputable def unorderedPairPMF {I K : ℕ} {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    PMF (UnorderedDrawPair I K) :=
  (isProbDist_unorderedPairProb hp hq).toPMF

/-- Evaluating `unorderedPairPMF hp hq` at $U$ and taking `.toReal` recovers
`unorderedPairProb p q U`. -/
@[simp]
theorem toReal_unorderedPairPMF_apply {I K : ℕ} {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (U : UnorderedDrawPair I K) :
    (unorderedPairPMF hp hq U).toReal = unorderedPairProb p q U :=
  (isProbDist_unorderedPairProb hp hq).toReal_toPMF_apply U

private lemma filter_toUnorderedDrawPair_eq_self {I K : ℕ} (G : UnorderedDraw I K) :
    (Finset.univ.filter fun P : UnorderedDraw I K × UnorderedDraw I K =>
      toUnorderedDrawPair P = toUnorderedDrawPair (G, G)) = {(G, G)} := by
  ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    toUnorderedDrawPair_eq_iff, or_self]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 h2
  · rintro rfl
    exact ⟨rfl, rfl⟩

private lemma filter_toUnorderedDrawPair_eq_pair {I K : ℕ} (G₁ G₂ : UnorderedDraw I K) :
    (Finset.univ.filter fun P : UnorderedDraw I K × UnorderedDraw I K =>
      toUnorderedDrawPair P = toUnorderedDrawPair (G₁, G₂)) = {(G₁, G₂), (G₂, G₁)} := by
  ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, toUnorderedDrawPair_eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact Prod.ext h1 h2
    · right; exact Prod.ext h1 h2
  · rintro (rfl | rfl)
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, rfl⟩

/-- Closed-form probability of an unordered pair $[G_1, G_2]_\sim$ of unordered draws sampled
from $p$ and $q$:
$\mathbb{P}[[G_1, G_2]_\sim] = \frac{1}{1 + \mathbf{1}_{G_1 = G_2}}
\binom{K}{g_1^{(1)}, \dots, g_1^{(I)}} \binom{K}{g_2^{(1)}, \dots, g_2^{(I)}}
\bigl(\prod_{i=1}^I p_i^{g_1^{(i)}} q_i^{g_2^{(i)}} +
\prod_{i=1}^I p_i^{g_2^{(i)}} q_i^{g_1^{(i)}}\bigr)$. -/
theorem unorderedPairProb_eq {I K : ℕ} (p q : Fin I → ℝ) (G₁ G₂ : UnorderedDraw I K) :
    unorderedPairProb p q (toUnorderedDrawPair (G₁, G₂)) =
      (1 / (1 + if G₁ = G₂ then (1 : ℝ) else 0)) *
        (Nat.multinomial Finset.univ (countVec G₁).count : ℝ) *
        (Nat.multinomial Finset.univ (countVec G₂).count : ℝ) *
        (∏ i : Fin I, p i ^ (countVec G₁).count i * q i ^ (countVec G₂).count i +
          ∏ i : Fin I, p i ^ (countVec G₂).count i * q i ^ (countVec G₁).count i) := by
  by_cases h : G₁ = G₂
  · subst h
    rw [unorderedPairProb_def, filter_toUnorderedDrawPair_eq_self, Finset.sum_singleton,
      orderedPairProb_eq]
    simp only [↓reduceIte]
    ring
  · have hpair_ne : (G₁, G₂) ∉ ({(G₂, G₁)} : Finset (UnorderedDraw I K × UnorderedDraw I K)) := by
      rw [Finset.mem_singleton, Prod.mk.injEq]
      exact fun ⟨h1, _⟩ => h h1
    rw [unorderedPairProb_def, filter_toUnorderedDrawPair_eq_pair G₁ G₂,
      Finset.sum_insert hpair_ne, Finset.sum_singleton,
      orderedPairProb_eq p q (G₁, G₂), orderedPairProb_eq p q (G₂, G₁)]
    simp only [h, ↓reduceIte]
    ring

/-- Specialization of `unorderedPairProb_eq` when both unordered draws are sampled from the same
weight vector $p : \mathrm{Fin}\,I \to \mathbb{R}$. -/
theorem unorderedPairProb_eq_self {I K : ℕ} (p : Fin I → ℝ) (G₁ G₂ : UnorderedDraw I K) :
    unorderedPairProb p p (toUnorderedDrawPair (G₁, G₂)) =
      (2 / (1 + if G₁ = G₂ then (1 : ℝ) else 0)) *
        (Nat.multinomial Finset.univ (countVec G₁).count : ℝ) *
        (Nat.multinomial Finset.univ (countVec G₂).count : ℝ) *
        ∏ i : Fin I, p i ^ ((countVec G₁).count i + (countVec G₂).count i) := by
  rw [unorderedPairProb_eq]
  have hprod :
      (∏ i : Fin I, p i ^ (countVec G₁).count i * p i ^ (countVec G₂).count i) =
        ∏ i : Fin I, p i ^ ((countVec G₁).count i + (countVec G₂).count i) :=
    Finset.prod_congr rfl fun i _ => (pow_add (p i) _ _).symm
  have hprod_comm :
      (∏ i : Fin I, p i ^ (countVec G₂).count i * p i ^ (countVec G₁).count i) =
        ∏ i : Fin I, p i ^ ((countVec G₁).count i + (countVec G₂).count i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [add_comm, pow_add]
  rw [hprod, hprod_comm]
  ring

end UnorderedPairProb

/-! ### 6. Benchmark Verification on Diploid Four-Object Draws -/

section BenchmarkExamples

private lemma exampleVec4_0 (a b c d : ℕ) : exampleVec4 a b c d 0 = a := rfl
private lemma exampleVec4_1 (a b c d : ℕ) : exampleVec4 a b c d 1 = b := rfl
private lemma exampleVec4_2 (a b c d : ℕ) : exampleVec4 a b c d 2 = c := rfl
private lemma exampleVec4_3 (a b c d : ℕ) : exampleVec4 a b c d 3 = d := rfl

private lemma multinomial_exampleVec4_2000 :
    Nat.multinomial Finset.univ (exampleVec4 2 0 0 0) = 1 := by
  decide

private lemma multinomial_exampleVec4_1100 :
    Nat.multinomial Finset.univ (exampleVec4 1 1 0 0) = 2 := by
  decide

/-- Benchmark check for $K = 2, I = 4$: the unordered draw probability of the homozygous draw
$A_0 A_0$ is $p_0^2$. -/
theorem benchmark_unorderedDrawProb_diag (p : Fin 4 → ℝ) :
    unorderedDrawProb p (toUnorderedDraw (examplePairDraw 0 0)) = p 0 ^ 2 := by
  rw [unorderedDrawProb, table1_countVectors.1, multinomial_exampleVec4_2000, Nat.cast_one,
    one_mul, Fin.prod_univ_four, exampleVec4_0, exampleVec4_1, exampleVec4_2, exampleVec4_3]
  simp only [pow_zero, mul_one]

/-- Benchmark check for $K = 2, I = 4$: the unordered pair probability of $[A_0 A_0, A_0 A_0]_\sim$
is $p_0^2 q_0^2$. -/
theorem benchmark_unorderedPairProb_case1 (p q : Fin 4 → ℝ) :
    unorderedPairProb p q
      (toUnorderedDrawPair
        (toUnorderedDraw (examplePairDraw 0 0), toUnorderedDraw (examplePairDraw 0 0))) =
      p 0 ^ 2 * q 0 ^ 2 := by
  rw [unorderedPairProb_eq, table1_countVectors.1, multinomial_exampleVec4_2000, Nat.cast_one]
  simp only [↓reduceIte, Fin.prod_univ_four, exampleVec4_0, exampleVec4_1, exampleVec4_2,
    exampleVec4_3, pow_zero, mul_one]
  ring

/-- Benchmark check for $K = 2, I = 4$: the unordered pair probability of $[A_0 A_0, A_0 A_1]_\sim$
is $2 (p_0^2 q_0 q_1 + p_0 p_1 q_0^2)$. -/
theorem benchmark_unorderedPairProb_case2 (p q : Fin 4 → ℝ) :
    unorderedPairProb p q
      (toUnorderedDrawPair
        (toUnorderedDraw (examplePairDraw 0 0), toUnorderedDraw (examplePairDraw 0 1))) =
      2 * (p 0 ^ 2 * q 0 * q 1 + p 0 * p 1 * q 0 ^ 2) := by
  have hne : toUnorderedDraw (examplePairDraw 0 0) ≠ toUnorderedDraw (examplePairDraw 0 1) := by
    intro h
    have hc : (countVec (toUnorderedDraw (examplePairDraw 0 0))).count 0 =
        (countVec (toUnorderedDraw (examplePairDraw 0 1))).count 0 := by
      rw [h]
    rw [table1_countVectors.1, table1_countVectors.2.1, exampleVec4_0, exampleVec4_0] at hc
    omega
  rw [unorderedPairProb_eq, table1_countVectors.1, table1_countVectors.2.1,
    multinomial_exampleVec4_2000, multinomial_exampleVec4_1100]
  simp only [hne, ↓reduceIte, Fin.prod_univ_four, exampleVec4_0, exampleVec4_1, exampleVec4_2,
    exampleVec4_3, pow_zero, pow_one, mul_one]
  norm_num
  ring

end BenchmarkExamples

end Papers.arxiv_2410_00221
