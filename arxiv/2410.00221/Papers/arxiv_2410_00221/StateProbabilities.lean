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
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2410_00221.IdentityStates
public import Papers.arxiv_2410_00221.DrawProbabilities

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Probabilities of Identity States

This module formalizes Sections 3.2 ("Relabeling the objects"), 3.3 ("Computing the stabilizer"),
and 3.4 ("Final probability expression") of Zarif Ahsan, Xiran Liu, and Noah A. Rosenberg,
*Combinatorics of a dissimilarity measure for pairs of draws from discrete probability vectors on
finite sets of objects* (`arXiv:2410.00221`).

## Main declarations

* `Papers.arxiv_2410_00221.rowEquiv`, `Papers.arxiv_2410_00221.entryCountVec`,
  `Papers.arxiv_2410_00221.rowEquiv_iff_entryCountVec_eq`,
  `Papers.arxiv_2410_00221.rowEquiv_iff_perm_initial`: row equivalence $\mathbf{g}_1 \sim
  \mathbf{g}_2$, entry-multiplicity vector $r(\mathbf{g})$, and initial-segment characterization.
* `Papers.arxiv_2410_00221.initialCols`, `Papers.arxiv_2410_00221.nonzeroColStab`,
  `Papers.arxiv_2410_00221.card_nonzeroColStab_eq_prod_image`,
  `Papers.arxiv_2410_00221.card_nonzeroColStab_eq_prod_matrix`: nonzero-column stabilizer
  $\mathrm{Stab}_{S_{N(\hat{\mathbf{g}})}}(\hat{\mathbf{g}})$ and its factorial product formula.
* `Papers.arxiv_2410_00221.rowSwapEquiv`,
  `Papers.arxiv_2410_00221.rowSwapEquiv_iff_transpose_eq`,
  `Papers.arxiv_2410_00221.rowEquiv_iff_rowSwapEquiv_of_le_two`: row-swap symmetry
  $M(\hat{\mathbf{g}})^T = M(\hat{\mathbf{g}})$ vs. $\mathbf{g}_1 \sim \mathbf{g}_2$ ($K \le 2$).
* `Papers.arxiv_2410_00221.identityStateProb`, `Papers.arxiv_2410_00221.identityStatePMF`,
  `Papers.arxiv_2410_00221.identityStateProb_eq`,
  `Papers.arxiv_2410_00221.identityStateProb_eq_of_any_rep`,
  `Papers.arxiv_2410_00221.identityStateProb_eq_of_le_two`,
  `Papers.arxiv_2410_00221.identityStateProb_self_eq`: probability distribution
  $\mathbb{P}[[\hat{\mathbf{g}}]]$ on $\mathcal{C}_I^K$, repaired/conditional Theorem 3.1, and
  repaired Corollary 3.2.
* `Papers.arxiv_2410_00221.paperThmProb`, `Papers.arxiv_2410_00221.paperCoroSelfProb`,
  `Papers.arxiv_2410_00221.erratum_rowEquiv_not_rowSwapEquiv`,
  `Papers.arxiv_2410_00221.erratum_thm_prob_counterexample`,
  `Papers.arxiv_2410_00221.erratum_paper_prob_sum_ne_one`: formal counterexamples for the
  $1 + \mathbf{1}_{\mathbf{g}_1 \sim \mathbf{g}_2}$ vs. $1 + \mathbf{1}_{M^T = M}$ denominator
  discrepancy when $K \ge 3$.

## Source correspondence

* `main-arxivVersion.tex`: Section 3.2 ("Relabeling the objects"),
  Section 3.3 ("Computing the stabilizer"), and Section 3.4 ("Final probability expression",
  Theorem 3.1, Corollary 3.2).

## Formalization Notes

* In Section 3.2, Theorem 3.1, and Corollary 3.2, the denominator uses
  $1 + \mathbf{1}_{\mathbf{g}_1 \sim \mathbf{g}_2}$ instead of
  $1 + \mathbf{1}_{M(\hat{\mathbf{g}})^T = M(\hat{\mathbf{g}})}$. While equivalent for $K \le 2$,
  for $K = 3, I = 3$ and $\mathbf{g}_1 = (2, 1, 0)$, $\mathbf{g}_2 = (1, 0, 2)$ (Table 4,
  Case 12), $\mathbf{g}_1 \sim \mathbf{g}_2$ yet $M(\hat{\mathbf{g}})^T \ne M(\hat{\mathbf{g}})$,
  undercounting $\mathbb{P}[[\hat{\mathbf{g}}]]$ ($2/27$ vs. $4/27$) and giving total literal
  probability $25/27 \ne 1$ on $\mathcal{C}_3^3$.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2410_00221

open scoped IdentityStateActions

/-! ### 1. Row Equivalence $\mathbf{g}_1 \sim \mathbf{g}_2$ (Section 3.2) -/

section RowEquivalence

/-- Row equivalence $\mathbf{g}_1 \sim \mathbf{g}_2$ on `CountVector I K`: there exists a column
permutation $\sigma \in S_I$ such that $\sigma \cdot \mathbf{g}_1 = \mathbf{g}_2$. -/
def rowEquiv {I K : ℕ} (g₁ g₂ : CountVector I K) : Prop :=
  ∃ σ : Equiv.Perm (Fin I), σ • g₁ = g₂

/-- Entry-multiplicity vector $r(\mathbf{g}) : \mathrm{Fin}\,(K + 1) \to \mathbb{N}$, where
$r_k(\mathbf{g})$ counts the number of coordinates $i \in \mathrm{Fin}\,I$ with $g^{(i)} = k$. -/
def entryCountVec {I K : ℕ} (g : CountVector I K) : Fin (K + 1) → ℕ :=
  fun k => (Finset.univ.filter fun i : Fin I => g.count i = k.val).card

/-- Reflexivity of row equivalence: $\mathbf{g} \sim \mathbf{g}$. -/
theorem rowEquiv_refl {I K : ℕ} (g : CountVector I K) : rowEquiv g g :=
  ⟨1, one_smul _ g⟩

/-- Symmetry of row equivalence: $\mathbf{g}_1 \sim \mathbf{g}_2 \implies \mathbf{g}_2 \sim
\mathbf{g}_1$. -/
theorem rowEquiv_symm {I K : ℕ} {g₁ g₂ : CountVector I K} (h : rowEquiv g₁ g₂) :
    rowEquiv g₂ g₁ := by
  rcases h with ⟨σ, rfl⟩
  exact ⟨σ⁻¹, inv_smul_smul σ g₁⟩

/-- Transitivity of row equivalence: $\mathbf{g}_1 \sim \mathbf{g}_2$ and
$\mathbf{g}_2 \sim \mathbf{g}_3$ imply $\mathbf{g}_1 \sim \mathbf{g}_3$. -/
theorem rowEquiv_trans {I K : ℕ} {g₁ g₂ g₃ : CountVector I K}
    (h₁₂ : rowEquiv g₁ g₂) (h₂₃ : rowEquiv g₂ g₃) : rowEquiv g₁ g₃ := by
  rcases h₁₂ with ⟨σ₁, rfl⟩
  rcases h₂₃ with ⟨σ₂, rfl⟩
  exact ⟨σ₂ * σ₁, mul_smul σ₂ σ₁ g₁⟩

private lemma entryCountVec_smul {I K : ℕ} (σ : Equiv.Perm (Fin I)) (g : CountVector I K) :
    entryCountVec (σ • g) = entryCountVec g := by
  ext k; rw [entryCountVec, entryCountVec, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ⟨fun ⟨i, hi⟩ => ⟨σ⁻¹ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ j, by simpa using hj⟩,
    fun ⟨i, _⟩ => Subtype.ext (σ.apply_symm_apply i),
    fun ⟨j, _⟩ => Subtype.ext (σ.symm_apply_apply j)⟩

private lemma perm_fin_of_fiber_card_eq {N M : ℕ} (φ₁ φ₂ : Fin N → Fin M)
    (hcard : ∀ k : Fin M,
      (Finset.univ.filter fun j : Fin N => φ₁ j = k).card =
        (Finset.univ.filter fun j : Fin N => φ₂ j = k).card) :
    ∃ π : Equiv.Perm (Fin N), ∀ j : Fin N, φ₁ (π⁻¹ j) = φ₂ j := by
  let e : ∀ k : Fin M, { j : Fin N // φ₁ j = k } ≃ { j : Fin N // φ₂ j = k } := fun k =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact hcard k)
  let π : Equiv.Perm (Fin N) :=
    (Equiv.sigmaFiberEquiv φ₁).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv φ₂))
  refine ⟨π, fun j => ?_⟩
  have hj : φ₂ (π (π⁻¹ j)) = φ₁ (π⁻¹ j) := (e (φ₁ (π⁻¹ j)) ⟨π⁻¹ j, rfl⟩).2
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hj; exact hj.symm

/-- Row equivalence $\mathbf{g}_1 \sim \mathbf{g}_2$ holds if and only if $r(\mathbf{g}_1) =
r(\mathbf{g}_2)$. -/
theorem rowEquiv_iff_entryCountVec_eq {I K : ℕ} (g₁ g₂ : CountVector I K) :
    rowEquiv g₁ g₂ ↔ entryCountVec g₁ = entryCountVec g₂ := by
  constructor
  · rintro ⟨σ, rfl⟩; exact (entryCountVec_smul σ g₁).symm
  · intro h
    let φ₁ : Fin I → Fin (K + 1) :=
      fun i => ⟨g₁.count i, Nat.lt_succ_of_le (countVector_count_le g₁ i)⟩
    let φ₂ : Fin I → Fin (K + 1) :=
      fun i => ⟨g₂.count i, Nat.lt_succ_of_le (countVector_count_le g₂ i)⟩
    have hcard : ∀ k : Fin (K + 1),
        (Finset.univ.filter fun i : Fin I => φ₁ i = k).card =
          (Finset.univ.filter fun i : Fin I => φ₂ i = k).card := fun k => by
      have hk := congr_fun h k; rw [entryCountVec, entryCountVec] at hk
      convert hk using 2 <;> ext i <;> simp [φ₁, φ₂, Fin.ext_iff]
    obtain ⟨σ, hσ⟩ := perm_fin_of_fiber_card_eq φ₁ φ₂ hcard
    exact ⟨σ, by ext i; exact congrArg Fin.val (hσ i)⟩

instance instDecidableRelRowEquiv (I K : ℕ) :
    DecidableRel (rowEquiv (I := I) (K := K)) :=
  fun g₁ g₂ =>
    decidable_of_iff (entryCountVec g₁ = entryCountVec g₂)
      (rowEquiv_iff_entryCountVec_eq g₁ g₂).symm

/-- When all nonzero entries of $\mathbf{g}_1$ and $\mathbf{g}_2$ lie in indices $< N$ ($N \le I$),
$\mathbf{g}_1 \sim \mathbf{g}_2$ holds if and only if there is an initial-segment permutation
$\pi \in S_N$ mapping the first $N$ coordinates of $\mathbf{g}_1$ to those of $\mathbf{g}_2$. -/
theorem rowEquiv_iff_perm_initial {I K N : ℕ} (hN : N ≤ I) (g₁ g₂ : CountVector I K)
    (hg₁ : ∀ i : Fin I, g₁.count i ≠ 0 → i.val < N)
    (hg₂ : ∀ i : Fin I, g₂.count i ≠ 0 → i.val < N) :
    rowEquiv g₁ g₂ ↔
      ∃ π : Equiv.Perm (Fin N), ∀ j : Fin N,
        g₁.count ⟨(π⁻¹ j).val, Nat.lt_of_lt_of_le (π⁻¹ j).isLt hN⟩ =
          g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩ := by
  let φ₁ : Fin N → Fin (K + 1) := fun j =>
    ⟨g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩, Nat.lt_succ_of_le (countVector_count_le g₁ _)⟩
  let φ₂ : Fin N → Fin (K + 1) := fun j =>
    ⟨g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩, Nat.lt_succ_of_le (countVector_count_le g₂ _)⟩
  have hfib : ∀ (g : CountVector I K) (hg : ∀ i : Fin I, g.count i ≠ 0 → i.val < N)
      (k : Fin (K + 1)), k.val ≠ 0 →
      (Finset.univ.filter fun j : Fin N =>
        g.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩ = k.val).card =
        entryCountVec g k := fun g hg k hk => by
    rw [entryCountVec, ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨j, hj⟩ => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩, hj⟩
        invFun := fun ⟨i, hi⟩ => ⟨⟨i.val, hg i (by rw [hi]; exact hk)⟩, hi⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext (Fin.ext rfl)
        right_inv := fun ⟨_, _⟩ => Subtype.ext (Fin.ext rfl) }
  constructor
  · intro hrow
    rw [rowEquiv_iff_entryCountVec_eq] at hrow
    have hpos : ∀ k : Fin (K + 1), k.val ≠ 0 →
        (Finset.univ.filter fun j : Fin N => φ₁ j = k).card =
          (Finset.univ.filter fun j : Fin N => φ₂ j = k).card := fun k hk => by
      have h1 : (Finset.univ.filter fun j : Fin N => φ₁ j = k).card = entryCountVec g₁ k := by
        convert hfib g₁ hg₁ k hk using 2; ext j; simp [φ₁, Fin.ext_iff]
      have h2 : (Finset.univ.filter fun j : Fin N => φ₂ j = k).card = entryCountVec g₂ k := by
        convert hfib g₂ hg₂ k hk using 2; ext j; simp [φ₂, Fin.ext_iff]
      rw [h1, h2, hrow]
    have hs1 : (∑ k : Fin (K + 1), (Finset.univ.filter fun j : Fin N => φ₁ j = k).card) = N := by
      rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    have hs2 : (∑ k : Fin (K + 1), (Finset.univ.filter fun j : Fin N => φ₂ j = k).card) = N := by
      rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_succ] at hs1 hs2
    have hrest : (∑ k : Fin K, (Finset.univ.filter fun j : Fin N => φ₁ j = k.succ).card) =
        ∑ k : Fin K, (Finset.univ.filter fun j : Fin N => φ₂ j = k.succ).card :=
      Finset.sum_congr rfl fun k _ => hpos k.succ (Nat.succ_ne_zero k.val)
    obtain ⟨π, hπ⟩ := perm_fin_of_fiber_card_eq φ₁ φ₂ fun k => by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m, rfl⟩
      · omega
      · exact hpos m.succ (Nat.succ_ne_zero m.val)
    exact ⟨π, fun j => congrArg Fin.val (hπ j)⟩
  · rintro ⟨π, hπ⟩
    let e : Fin N ⊕ Fin (I - N) ≃ Fin I := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN))
    let σ : Equiv.Perm (Fin I) := e.symm.trans ((Equiv.sumCongr π (Equiv.refl _)).trans e)
    refine ⟨σ, ?_⟩
    ext i; obtain ⟨x, rfl⟩ := e.surjective i
    rcases x with j | j
    · rw [perm_smul_countVector_apply,
        show σ⁻¹ (e (Sum.inl j)) = e (Sum.inl (π⁻¹ j)) by simp [σ, e],
        show e (Sum.inl (π⁻¹ j)) = ⟨(π⁻¹ j).val, Nat.lt_of_lt_of_le (π⁻¹ j).isLt hN⟩ from
          Fin.ext (by simp [e]),
        show e (Sum.inl j) = ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩ from Fin.ext (by simp [e])]
      exact hπ j
    · have hge : ¬ (e (Sum.inr j)).val < N := by
        simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
          Fin.val_natAdd]; omega
      rw [perm_smul_countVector_apply, show σ⁻¹ (e (Sum.inr j)) = e (Sum.inr j) by simp [σ, e],
        show g₁.count (e (Sum.inr j)) = 0 by by_contra hne; exact hge (hg₁ _ hne),
        show g₂.count (e (Sum.inr j)) = 0 by by_contra hne; exact hge (hg₂ _ hne)]

end RowEquivalence

/-! ### 2. Stabilizer of Nonzero Columns and Row-Swap Symmetry (Section 3.3) -/

section NonzeroColStabilizer

/-- Restricting a pair of count vectors $(\mathbf{g}_1, \mathbf{g}_2)$ to its initial $N$ columns
($N \le I$), producing a function `Fin N → ℕ × ℕ`. -/
def initialCols {I K : ℕ} (p : CountVector I K × CountVector I K) (N : ℕ) (hN : N ≤ I) :
    Fin N → ℕ × ℕ :=
  fun j =>
    (p.1.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩,
     p.2.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩)

/-- Left group action of $S_N$ on column functions `Fin N → ℕ × ℕ` by permuting coordinates:
$(\pi \cdot f)(j) = f(\pi^{-1}(j))$. -/
local instance instMulActionPermColFun (N : ℕ) :
    MulAction (Equiv.Perm (Fin N)) (Fin N → ℕ × ℕ) where
  smul π f j := f (π⁻¹ j)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private lemma perm_smul_colFun_apply {N : ℕ} (π : Equiv.Perm (Fin N)) (f : Fin N → ℕ × ℕ)
    (j : Fin N) : (π • f) j = f (π⁻¹ j) :=
  rfl

/-- Stabilizer subgroup $\mathrm{Stab}_{S_{N(\hat{\mathbf{g}})}}(\hat{\mathbf{g}}) \le
S_{N(\hat{\mathbf{g}})}$ of the initial $N(\hat{\mathbf{g}})$ columns of $\hat{\mathbf{g}}$. -/
def nonzeroColStab {I K : ℕ} (p : CountVector I K × CountVector I K)
    (hN : nonzeroColCount p ≤ I) : Subgroup (Equiv.Perm (Fin (nonzeroColCount p))) :=
  MulAction.stabilizer (Equiv.Perm (Fin (nonzeroColCount p)))
    (initialCols p (nonzeroColCount p) hN)

instance instFintypeNonzeroColStab {I K : ℕ} (p : CountVector I K × CountVector I K)
    (hN : nonzeroColCount p ≤ I) : Fintype (nonzeroColStab p hN) :=
  let _ : DecidablePred (· ∈ nonzeroColStab p hN) := fun π =>
    decidable_of_iff
      (∀ j : Fin (nonzeroColCount p),
        initialCols p (nonzeroColCount p) hN (π⁻¹ j) = initialCols p (nonzeroColCount p) hN j)
      (by dsimp; rw [nonzeroColStab, MulAction.mem_stabilizer_iff, funext_iff]; rfl)
  Subtype.fintype _

private def stabilizerPermFunEquivPi {β α : Type} [Fintype β] [DecidableEq α]
    (f : β → α) :
    { π : Equiv.Perm β // ∀ j : β, f (π⁻¹ j) = f j } ≃
      ∀ c : (Finset.univ.image f : Finset α),
        Equiv.Perm { j : β // (⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩ :
          (Finset.univ.image f : Finset α)) = c } where
  toFun π c :=
    have hinv : ∀ j : β, f (π.1⁻¹ j) = f j := π.2
    have hfwd : ∀ j : β, f (π.1 j) = f j := fun j => by
      have hj := hinv (π.1 j); rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hj; exact hj.symm
    { toFun := fun ⟨j, hj⟩ => ⟨π.1 j, Subtype.ext ((hfwd j).trans (congrArg Subtype.val hj))⟩
      invFun := fun ⟨j, hj⟩ => ⟨π.1⁻¹ j, Subtype.ext ((hinv j).trans (congrArg Subtype.val hj))⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext (by simp)
      right_inv := fun ⟨_, _⟩ => Subtype.ext (by simp) }
  invFun τ :=
    let ψ : β → (Finset.univ.image f : Finset α) :=
      fun j => ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩
    let π : Equiv.Perm β :=
      (Equiv.sigmaFiberEquiv ψ).symm.trans
        ((Equiv.sigmaCongrRight τ).trans (Equiv.sigmaFiberEquiv ψ))
    have hstab : ∀ j : β, f (π⁻¹ j) = f j := fun j => by
      have hj : ψ (π (π⁻¹ j)) = ψ (π⁻¹ j) := (τ (ψ (π⁻¹ j)) ⟨π⁻¹ j, rfl⟩).2
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hj; exact (congrArg Subtype.val hj).symm
    ⟨π, hstab⟩
  left_inv _ := by ext _; rfl
  right_inv τ := by funext ⟨c, hc⟩; ext ⟨j, hj⟩; cases hj; rfl

private lemma card_stabilizer_perm_fun_eq_prod_image {β α : Type} [Fintype β] [DecidableEq β]
    [DecidableEq α] (f : β → α) :
    Fintype.card { π : Equiv.Perm β // ∀ j : β, f (π⁻¹ j) = f j } =
      ∏ c ∈ Finset.univ.image f, ((Finset.univ.filter fun j : β => f j = c).card)! := by
  classical
  rw [Fintype.card_congr (stabilizerPermFunEquivPi f), Fintype.card_pi]
  have hprod :
      (∏ c : (Finset.univ.image f : Finset α),
        Fintype.card (Equiv.Perm { j : β //
          (⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩ :
            (Finset.univ.image f : Finset α)) = c })) =
        ∏ c : (Finset.univ.image f : Finset α),
          ((Finset.univ.filter fun j : β => f j = c.1).card)! := by
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Fintype.card_perm, Fintype.card_subtype]
    congr 2; ext j; simp [Subtype.ext_iff]
  rw [hprod]
  exact Finset.prod_coe_sort (Finset.univ.image f)
    (fun c => ((Finset.univ.filter fun j : β => f j = c).card)!)

/-- Formula (8) of Section 3.3 for the cardinality of the nonzero-column stabilizer
$\mathrm{Stab}_{S_{N(\hat{\mathbf{g}})}}(\hat{\mathbf{g}})$:
$|\mathrm{Stab}_{S_{N(\hat{\mathbf{g}})}}(\hat{\mathbf{g}})| =
\prod_{\ell=1}^L |\{c_\ell\}|!$. -/
theorem card_nonzeroColStab_eq_prod_image {I K : ℕ} (p : CountVector I K × CountVector I K)
    (hN : nonzeroColCount p ≤ I) :
    Fintype.card (nonzeroColStab p hN) =
      ∏ c ∈ Finset.univ.image (initialCols p (nonzeroColCount p) hN),
        ((Finset.univ.filter fun j =>
          initialCols p (nonzeroColCount p) hN j = c).card)! := by
  have heq :
      Fintype.card (nonzeroColStab p hN) =
        Fintype.card { π : Equiv.Perm (Fin (nonzeroColCount p)) //
          ∀ j, initialCols p (nonzeroColCount p) hN (π⁻¹ j) =
            initialCols p (nonzeroColCount p) hN j } :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun π => by
      change π ∈ MulAction.stabilizer (Equiv.Perm (Fin (nonzeroColCount p)))
        (initialCols p (nonzeroColCount p) hN) ↔ _
      rw [MulAction.mem_stabilizer_iff, funext_iff]; rfl)
  rw [heq]; convert card_stabilizer_perm_fun_eq_prod_image (initialCols p (nonzeroColCount p) hN)

/-- Combinatorial product
$\prod_c |\{ j < N(\hat{\mathbf{g}}) \mid \hat{\mathbf{g}}_{\cdot,j} = c \}|!$
giving $|\mathrm{Stab}_{S_{N(\hat{\mathbf{g}})}}(\hat{\mathbf{g}})|$ for a pair of count vectors
$(\mathbf{g}_1, \mathbf{g}_2)$. -/
def nonzeroColStabCard {I K : ℕ} (g₁ g₂ : CountVector I K) : ℕ :=
  let N := nonzeroColCount (g₁, g₂)
  ∏ c ∈ Finset.univ.image (initialCols (g₁, g₂) N (nonzeroColCount_le _)),
    ((Finset.univ.filter fun j =>
      initialCols (g₁, g₂) N (nonzeroColCount_le _) j = c).card)!

/-- Unfolding formula for `nonzeroColStabCard`. -/
@[simp]
theorem nonzeroColStabCard_def {I K : ℕ} (g₁ g₂ : CountVector I K) :
    nonzeroColStabCard g₁ g₂ =
      let N := nonzeroColCount (g₁, g₂)
      ∏ c ∈ Finset.univ.image (initialCols (g₁, g₂) N (nonzeroColCount_le _)),
        ((Finset.univ.filter fun j =>
          initialCols (g₁, g₂) N (nonzeroColCount_le _) j = c).card)! :=
  rfl

/-- Matrix-entry product formula for $|\mathrm{Stab}_{S_{N(\hat{\mathbf{g}})}}(\hat{\mathbf{g}})|$
when the nonzero columns of $\hat{\mathbf{g}}$ occupy the initial $N(\hat{\mathbf{g}})$
coordinates:
$|\mathrm{Stab}_{S_{N(\hat{\mathbf{g}})}}(\hat{\mathbf{g}})| =
\prod_{(a,b) \ne (0,0)} M(\hat{\mathbf{g}})_{a,b}!$. -/
theorem card_nonzeroColStab_eq_prod_matrix {I K : ℕ} (p : CountVector I K × CountVector I K)
    (hN : nonzeroColCount p ≤ I)
    (hfirst : ∀ i : Fin I, p.1.count i ≠ 0 ∨ p.2.count i ≠ 0 ↔ i.val < nonzeroColCount p) :
    Fintype.card (nonzeroColStab p hN) =
      ∏ a : Fin (K + 1), ∏ b : Fin (K + 1),
        if a.val = 0 ∧ b.val = 0 then 1 else ((toMultiplicityMatrix p).entry a b)! := by
  classical
  rw [card_nonzeroColStab_eq_prod_image]
  let N := nonzeroColCount p
  let f := initialCols p N hN
  let S := Finset.univ.image f
  have hzero_not_mem : (0, 0) ∉ S := by
    rw [Finset.mem_image]; rintro ⟨j, _, hj⟩
    rcases (hfirst ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩).mpr j.isLt with h1 | h2
    · exact h1 (congrArg Prod.fst hj)
    · exact h2 (congrArg Prod.snd hj)
  have hentry_eq : ∀ a b : Fin (K + 1), ¬ (a.val = 0 ∧ b.val = 0) →
      (toMultiplicityMatrix p).entry a b =
        (Finset.univ.filter fun j : Fin N => f j = (a.val, b.val)).card := fun a b hab => by
    rw [toMultiplicityMatrix_entry, ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ => ⟨⟨i.val, (hfirst i).mp (by
          by_cases ha : a.val = 0
          · right; rw [hi.2]; exact fun hb => hab ⟨ha, hb⟩
          · left; rw [hi.1]; exact ha)⟩, Prod.ext hi.1 hi.2⟩
        invFun := fun ⟨j, hj⟩ =>
          ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩, ⟨congrArg Prod.fst hj, congrArg Prod.snd hj⟩⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext (Fin.ext rfl)
        right_inv := fun ⟨_, _⟩ => Subtype.ext (Fin.ext rfl) }
  let g : Fin (K + 1) × Fin (K + 1) → ℕ := fun ab =>
    if ab.1.val = 0 ∧ ab.2.val = 0 then 1 else ((toMultiplicityMatrix p).entry ab.1 ab.2)!
  rw [(Fintype.prod_prod_type g).symm]
  let P : Fin (K + 1) × Fin (K + 1) → Prop := fun ab => (ab.1.val, ab.2.val) ∈ S
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P g]
  have hone : (∏ ab ∈ Finset.univ.filter (fun ab => ¬ P ab), g ab) = 1 :=
    Finset.prod_eq_one fun ab hab => by
      have hnot : (ab.1.val, ab.2.val) ∉ S := (Finset.mem_filter.mp hab).2
      dsimp only [g]; split_ifs with h0
      · rfl
      · rw [hentry_eq ab.1 ab.2 h0, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun j _ hj => hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)),
          Nat.factorial_zero]
  rw [hone, mul_one]; symm
  refine Finset.prod_bij (M := ℕ) (s := Finset.univ.filter P) (t := S)
    (fun ab _ => (ab.1.val, ab.2.val)) (fun _ hab => (Finset.mem_filter.mp hab).2)
    (fun _ _ _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
    (fun c hc => by
      rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
      exact ⟨(⟨(f j).1, Nat.lt_succ_of_le (countVector_count_le p.1 _)⟩,
          ⟨(f j).2, Nat.lt_succ_of_le (countVector_count_le p.2 _)⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, by ext <;> rfl⟩)
    (fun ab hab => by
      have hne0 : ¬ (ab.1.val = 0 ∧ ab.2.val = 0) := fun h0 =>
        hzero_not_mem ((Prod.ext h0.1 h0.2 : (ab.1.val, ab.2.val) = (0, 0)) ▸
          (Finset.mem_filter.mp hab).2)
      dsimp only [g]; rw [ite_eq_right hne0, hentry_eq ab.1 ab.2 hne0])

/-- Row-swap symmetry on pairs of count vectors $(\mathbf{g}_1, \mathbf{g}_2)$: there exists a
column permutation $\sigma \in S_I$ such that $\sigma \cdot \mathbf{g}_1 = \mathbf{g}_2$ and
$\sigma \cdot \mathbf{g}_2 = \mathbf{g}_1$. -/
def rowSwapEquiv {I K : ℕ} (p : CountVector I K × CountVector I K) : Prop :=
  ∃ σ : Equiv.Perm (Fin I), σ • p.1 = p.2 ∧ σ • p.2 = p.1

/-- Row-swap symmetry holds for $\hat{\mathbf{g}} = (\mathbf{g}_1, \mathbf{g}_2)$ if and only if
its multiplicity matrix $M(\hat{\mathbf{g}})$ is symmetric: $M(\hat{\mathbf{g}})^T =
M(\hat{\mathbf{g}})$. -/
theorem rowSwapEquiv_iff_transpose_eq {I K : ℕ} (p : CountVector I K × CountVector I K) :
    rowSwapEquiv p ↔ (toMultiplicityMatrix p).transpose = toMultiplicityMatrix p := by
  rw [← toMultiplicityMatrix_swap, toMultiplicityMatrix_eq_iff]
  constructor
  · rintro ⟨σ, h1, h2⟩
    exact ⟨σ, Prod.ext h2 h1⟩
  · rintro ⟨σ, h⟩
    exact ⟨σ, congrArg Prod.snd h, congrArg Prod.fst h⟩

instance instDecidablePredRowSwapEquiv (I K : ℕ) :
    DecidablePred (rowSwapEquiv (I := I) (K := K)) :=
  fun p =>
    decidable_of_iff ((toMultiplicityMatrix p).transpose = toMultiplicityMatrix p)
      (rowSwapEquiv_iff_transpose_eq p).symm

/-- Row-swap symmetry implies row equivalence: if $\sigma \cdot \mathbf{g}_1 = \mathbf{g}_2$ and
$\sigma \cdot \mathbf{g}_2 = \mathbf{g}_1$, then in particular $\mathbf{g}_1 \sim \mathbf{g}_2$. -/
theorem rowSwapEquiv.rowEquiv {I K : ℕ} {p : CountVector I K × CountVector I K}
    (h : rowSwapEquiv p) : rowEquiv p.1 p.2 :=
  ⟨h.choose, h.choose_spec.1⟩

private lemma countVector_le_two_cases {I K : ℕ} (hK : K ≤ 2) (g : CountVector I K) :
    (∀ i : Fin I, g.count i ≤ 1) ∨ (∃ i : Fin I, g.count i = 2) := by
  by_cases h : ∃ i : Fin I, g.count i = 2
  · exact Or.inr h
  · left
    intro i
    have hle := countVector_count_le g i
    have hne : g.count i ≠ 2 := fun hi => h ⟨i, hi⟩
    omega

private lemma countVector_eq_two_unique {I K : ℕ} (hK : K ≤ 2) (g : CountVector I K)
    {i₀ : Fin I} (hi₀ : g.count i₀ = 2) :
    ∀ i : Fin I, g.count i = if i = i₀ then 2 else 0 := by
  intro i
  split_ifs with hi
  · subst hi; exact hi₀
  · have hle : g.count i₀ + g.count i ≤ ∑ j : Fin I, g.count j :=
      Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
        (Finset.mem_univ i) (Ne.symm hi)
    rw [g.sum_eq, hi₀] at hle
    omega

private lemma filter_count_pair_eq_zero_of_le_one {I K : ℕ}
    (g₁ g₂ : CountVector I K) (h2 : ∀ i : Fin I, g₂.count i ≤ 1) {a b : ℕ} (hb : 2 ≤ b) :
    (Finset.univ.filter fun i : Fin I => g₁.count i = a ∧ g₂.count i = b).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi; have := h2 i; omega

private lemma filter_count_pair_eq_zero_of_le_one_left {I K : ℕ}
    (g₁ g₂ : CountVector I K) (h1 : ∀ i : Fin I, g₁.count i ≤ 1) {a b : ℕ} (ha : 2 ≤ a) :
    (Finset.univ.filter fun i : Fin I => g₁.count i = a ∧ g₂.count i = b).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi; have := h1 i; omega

private lemma card_count_eq_one_split {I K : ℕ} (g₁ g₂ : CountVector I K)
    (h2 : ∀ i : Fin I, g₂.count i ≤ 1) :
    (Finset.univ.filter fun i : Fin I => g₁.count i = 1).card =
      (Finset.univ.filter fun i : Fin I => g₁.count i = 1 ∧ g₂.count i = 0).card +
        (Finset.univ.filter fun i : Fin I => g₁.count i = 1 ∧ g₂.count i = 1).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  have := h2 i; omega

private lemma swap_ite_eq_two {I : ℕ} (i₀ i₁ i : Fin I) :
    (if Equiv.swap i₀ i₁ i = i₀ then (2 : ℕ) else 0) = if i = i₁ then 2 else 0 := by
  by_cases h1 : i = i₁
  · simp [h1]
  · by_cases h2 : i = i₀
    · simp [h2, eq_comm]
    · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]; simp [h1, h2]

/-- For $K \le 2$, row equivalence $\mathbf{g}_1 \sim \mathbf{g}_2$ and row-swap symmetry
$M(\hat{\mathbf{g}})^T = M(\hat{\mathbf{g}})$ are equivalent. -/
theorem rowEquiv_iff_rowSwapEquiv_of_le_two {I K : ℕ} (hK : K ≤ 2)
    (p : CountVector I K × CountVector I K) :
    rowEquiv p.1 p.2 ↔ rowSwapEquiv p := by
  refine ⟨fun hrow => ?_, rowSwapEquiv.rowEquiv⟩
  rcases hrow with ⟨σ, hσ⟩
  rcases countVector_le_two_cases hK p.1 with hle1 | ⟨i₀, hi₀⟩
  · have hle2 : ∀ i : Fin I, p.2.count i ≤ 1 := fun i => by
      rw [← hσ, perm_smul_countVector_apply]; exact hle1 (σ⁻¹ i)
    have h10_eq_01 :
        (Finset.univ.filter fun i : Fin I => p.1.count i = 1 ∧ p.2.count i = 0).card =
          (Finset.univ.filter fun i : Fin I => p.1.count i = 0 ∧ p.2.count i = 1).card := by
      have hs1 := card_count_eq_one_split p.1 p.2 hle2
      have hs2 := card_count_eq_one_split p.2 p.1 hle1
      have hcnt :
          (Finset.univ.filter fun i : Fin I => p.1.count i = 1).card =
            (Finset.univ.filter fun i : Fin I => p.2.count i = 1).card := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact Fintype.card_congr
          { toFun := fun ⟨i, hi⟩ => ⟨σ i, by simpa [← hσ] using hi⟩
            invFun := fun ⟨j, hj⟩ => ⟨σ⁻¹ j, by simpa [← hσ] using hj⟩
            left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
            right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) }
      simp_rw [and_comm (a := p.2.count _ = 1)] at hs2
      omega
    rw [rowSwapEquiv_iff_transpose_eq]
    ext a b
    rw [MultiplicityMatrix.transpose_entry, toMultiplicityMatrix_entry, toMultiplicityMatrix_entry]
    by_cases ha2 : 2 ≤ a.val
    · rw [filter_count_pair_eq_zero_of_le_one p.1 p.2 hle2 ha2,
        filter_count_pair_eq_zero_of_le_one_left p.1 p.2 hle1 ha2]
    · by_cases hb2 : 2 ≤ b.val
      · rw [filter_count_pair_eq_zero_of_le_one_left p.1 p.2 hle1 hb2,
          filter_count_pair_eq_zero_of_le_one p.1 p.2 hle2 hb2]
      · have ha1 : a.val = 0 ∨ a.val = 1 := by omega
        have hb1 : b.val = 0 ∨ b.val = 1 := by omega
        rcases ha1 with ha0 | ha1 <;> rcases hb1 with hb0 | hb1
        · simp only [ha0, hb0]
        · simp only [ha0, hb1]; exact h10_eq_01
        · simp only [ha1, hb0]; exact h10_eq_01.symm
        · simp only [ha1, hb1]
  · have hp1 := countVector_eq_two_unique hK p.1 hi₀
    have hp2 : ∀ i : Fin I, p.2.count i = if i = σ i₀ then 2 else 0 := fun i => by
      rw [← hσ, perm_smul_countVector_apply, hp1 (σ⁻¹ i)]
      by_cases h1 : σ⁻¹ i = i₀ <;> by_cases h2 : i = σ i₀
      · rw [ite_eq_left h1, ite_eq_left h2]
      · exfalso; apply h2; rw [← h1, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      · exfalso; apply h1; rw [h2, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      · rw [ite_eq_right h1, ite_eq_right h2]
    refine ⟨Equiv.swap i₀ (σ i₀), ?_, ?_⟩
    · ext i; rw [perm_smul_countVector_apply, Equiv.swap_inv, hp1, hp2]; exact swap_ite_eq_two _ _ _
    · ext i; rw [perm_smul_countVector_apply, Equiv.swap_inv, hp2, hp1, Equiv.swap_comm]
      exact swap_ite_eq_two _ _ _

end NonzeroColStabilizer

/-! ### 3. Identity-State Probabilities, Theorem 3.1, and Corollary 3.2 (Section 3.4) -/

section IdentityStateProbabilities

/-- Probability $\mathbb{P}[s]$ of an identity state $s \in \mathcal{C}_I^K$ under independent
sampling of two size-$K$ unordered draws from weight vectors
$p, q : \mathrm{Fin}\,I \to \mathbb{R}$, summing `orderedPairProb p q P` over all pairs $P$
projecting to $s$. -/
noncomputable def identityStateProb {I K : ℕ} (p q : Fin I → ℝ) (s : IdentityState I K) : ℝ :=
  ∑ P ∈ Finset.univ.filter (fun P : UnorderedDraw I K × UnorderedDraw I K =>
    toIdentityState P = s), orderedPairProb p q P

/-- Unfolding formula for `identityStateProb`. -/
theorem identityStateProb_def {I K : ℕ} (p q : Fin I → ℝ) (s : IdentityState I K) :
    identityStateProb p q s =
      ∑ P ∈ Finset.univ.filter (fun P : UnorderedDraw I K × UnorderedDraw I K =>
        toIdentityState P = s), orderedPairProb p q P :=
  rfl

/-- Nonnegativity of `identityStateProb` when all coordinates of $p$ and $q$ are nonnegative. -/
theorem identityStateProb_nonneg {I K : ℕ} {p q : Fin I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (s : IdentityState I K) : 0 ≤ identityStateProb p q s :=
  Finset.sum_nonneg fun P _ => orderedPairProb_nonneg hp hq P

/-- Unit-sum normalization of `identityStateProb`: when $p$ and $q$ are finite probability
distributions, $\sum_{s \in \mathcal{C}_I^K} \mathbb{P}[s] = 1$. -/
theorem sum_identityStateProb_eq_one {I K : ℕ} {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    ∑ s : IdentityState I K, identityStateProb p q s = 1 := by
  simp_rw [identityStateProb_def]
  rw [Finset.sum_fiberwise (Finset.univ : Finset (UnorderedDraw I K × UnorderedDraw I K))
    toIdentityState (orderedPairProb p q)]
  exact sum_orderedPairProb_eq_one hp hq

/-- When $p$ and $q$ are finite probability distributions, `identityStateProb p q` is a
probability distribution on $\mathcal{C}_I^K$. -/
theorem isProbDist_identityStateProb {I K : ℕ} {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    ProbabilityTheory.IsProbDist (identityStateProb (K := K) p q) :=
  ⟨identityStateProb_nonneg hp.nonneg hq.nonneg, sum_identityStateProb_eq_one hp hq⟩

/-- Probability mass function on `IdentityState I K` induced by finite probability distributions
$p$ and $q$. -/
noncomputable def identityStatePMF {I K : ℕ} {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    PMF (IdentityState I K) :=
  (isProbDist_identityStateProb hp hq).toPMF

/-- Evaluating `identityStatePMF hp hq` at $s \in \mathcal{C}_I^K$ and taking `.toReal` recovers
`identityStateProb p q s`. -/
@[simp]
theorem toReal_identityStatePMF_apply {I K : ℕ} {p q : Fin I → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (s : IdentityState I K) :
    (identityStatePMF hp hq s).toReal = identityStateProb p q s :=
  (isProbDist_identityStateProb hp hq).toReal_toPMF_apply s

private noncomputable def countPairProb {I K : ℕ} (p q : Fin I → ℝ)
    (h : CountVector I K × CountVector I K) : ℝ :=
  (Nat.multinomial Finset.univ h.1.count : ℝ) *
    (Nat.multinomial Finset.univ h.2.count : ℝ) *
    ∏ i : Fin I, p i ^ h.1.count i * q i ^ h.2.count i

private lemma multinomial_smul {I K : ℕ} (σ : Equiv.Perm (Fin I)) (g : CountVector I K) :
    Nat.multinomial Finset.univ (σ • g).count = Nat.multinomial Finset.univ g.count := by
  have h1 := Nat.multinomial_spec Finset.univ (σ • g).count
  have h2 := Nat.multinomial_spec Finset.univ g.count
  have hprod : (∏ i : Fin I, ((σ • g).count i)!) = ∏ i : Fin I, (g.count i)! :=
    Fintype.prod_equiv σ⁻¹ _ _ fun _ => rfl
  have hsum : (∑ i : Fin I, (σ • g).count i) = ∑ i : Fin I, g.count i :=
    (σ • g).sum_eq.trans g.sum_eq.symm
  rw [hprod, hsum, ← h2] at h1
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun _ _ => Nat.factorial_pos _) h1

private lemma countPairProb_perm_smul {I K : ℕ} (p q : Fin I → ℝ)
    (σ : Equiv.Perm (Fin I)) (h : CountVector I K × CountVector I K) :
    countPairProb p q (σ • h) =
      (Nat.multinomial Finset.univ h.1.count : ℝ) *
        (Nat.multinomial Finset.univ h.2.count : ℝ) *
        ∏ i : Fin I, p (σ i) ^ h.1.count i * q (σ i) ^ h.2.count i := by
  change countPairProb p q (σ • h.1, σ • h.2) = _
  rw [countPairProb, multinomial_smul σ h.1, multinomial_smul σ h.2]
  congr 1; refine Fintype.prod_equiv σ⁻¹ _ _ fun _ => ?_
  simp only [perm_smul_countVector_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

private lemma countPairProb_swap {I K : ℕ} (p q : Fin I → ℝ)
    (h : CountVector I K × CountVector I K) :
    countPairProb p q (h.2, h.1) = countPairProb q p h := by
  simp only [countPairProb]; simp_rw [mul_comm (p _ ^ _)]; ring

private lemma identityStateProb_eq_sum_countPairProb {I K : ℕ} (p q : Fin I → ℝ)
    (G₁ G₂ : UnorderedDraw I K) :
    identityStateProb p q (toIdentityState (G₁, G₂)) =
      ∑ h ∈ Finset.univ.filter (fun h : CountVector I K × CountVector I K =>
        toCountPairQuot h = toCountPairQuot (countVec G₁, countVec G₂)),
        countPairProb p q h := by
  rw [identityStateProb_def]
  refine Finset.sum_bij (fun P _ => (countVec P.1, countVec P.2))
    (fun P hP => by
      rw [Finset.mem_filter] at hP ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [identityStateEquivCountPairQuot_toIdentityState] using
        congrArg (identityStateEquivCountPairQuot I K) hP.2)
    (fun _ _ _ _ h => Prod.ext (countVec_injective (congrArg Prod.fst h))
      (countVec_injective (congrArg Prod.snd h)))
    (fun h hh => by
      rw [Finset.mem_filter] at hh
      let P : UnorderedDraw I K × UnorderedDraw I K :=
        ((unorderedDrawEquivCountVector I K).symm h.1,
         (unorderedDrawEquivCountVector I K).symm h.2)
      refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (identityStateEquivCountPairQuot I K).injective (by
          simp only [P, identityStateEquivCountPairQuot_toIdentityState,
            countVec_unorderedDrawEquivCountVector_symm]; exact hh.2)⟩, by ext <;> simp [P]⟩)
    (fun P _ => by rw [orderedPairProb_eq, countPairProb])

private lemma sum_smul_eq_card_stabilizer_mul_sum_orbit
    {G X : Type} [Group G] [Fintype G] [Fintype X] [DecidableEq X] [MulAction G X]
    (x₀ : X) (w : X → ℝ) :
    (∑ γ : G, w (γ • x₀)) =
      (Fintype.card (MulAction.stabilizer G x₀) : ℝ) *
        ∑ y ∈ Finset.univ.filter (fun y : X => ∃ γ : G, γ • x₀ = y), w y := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G))
    (t := Finset.univ.filter (fun y : X => ∃ γ : G, γ • x₀ = y))
    (g := fun γ : G => γ • x₀) (f := fun γ : G => w (γ • x₀))
    (fun γ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, γ, rfl⟩), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rcases (Finset.mem_filter.mp hy).2 with ⟨γ₀, rfl⟩
  rw [Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2],
    Finset.sum_const, nsmul_eq_mul]
  congr 1; norm_cast; rw [← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun ⟨γ, hγ⟩ => ⟨γ₀⁻¹ * γ, by
        rw [MulAction.mem_stabilizer_iff, mul_smul, hγ, inv_smul_smul]⟩
      invFun := fun ⟨τ, hτ⟩ => ⟨γ₀ * τ, by rw [mul_smul, MulAction.mem_stabilizer_iff.mp hτ]⟩
      left_inv := fun ⟨γ, _⟩ => Subtype.ext (mul_inv_cancel_left γ₀ γ)
      right_inv := fun ⟨τ, _⟩ => Subtype.ext (inv_mul_cancel_left γ₀ τ) }

private lemma card_stabilizer_prodPerm_countVector {I K : ℕ}
    (h : CountVector I K × CountVector I K) :
    Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin 2) × Equiv.Perm (Fin I)) h) =
      (1 + if (toMultiplicityMatrix h).transpose = toMultiplicityMatrix h then 1 else 0) *
        Fintype.card { σ : Equiv.Perm (Fin I) // σ • h.1 = h.1 ∧ σ • h.2 = h.2 } := by
  classical
  let Stab₁ := { σ : Equiv.Perm (Fin I) // σ • h.1 = h.1 ∧ σ • h.2 = h.2 }
  let SwapSet := { σ : Equiv.Perm (Fin I) // σ • h.1 = h.2 ∧ σ • h.2 = h.1 }
  have heq_sum :
      Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin 2) × Equiv.Perm (Fin I)) h) =
        Fintype.card (Stab₁ ⊕ SwapSet) :=
    Fintype.card_congr
      { toFun := fun ⟨⟨τ, σ⟩, hτ⟩ =>
          if h0 : τ 0 = 0 then
            Sum.inl ⟨σ, by
              have heq := (MulAction.mem_stabilizer_iff.mp hτ).symm.trans
                (show (τ, σ) • h = (σ • h.1, σ • h.2) by
                  rw [IdentityStateActions.prodPerm_smul_countVector_def,
                    swapPair_def, ite_eq_left h0])
              exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩⟩
          else
            Sum.inr ⟨σ, by
              have heq := (MulAction.mem_stabilizer_iff.mp hτ).symm.trans
                (show (τ, σ) • h = (σ • h.2, σ • h.1) by
                  rw [IdentityStateActions.prodPerm_smul_countVector_def,
                    swapPair_def, ite_eq_right h0])
              exact ⟨(congrArg Prod.snd heq).symm, (congrArg Prod.fst heq).symm⟩⟩
        invFun := fun
          | Sum.inl ⟨σ, h1, h2⟩ => ⟨(1, σ), by
              rw [MulAction.mem_stabilizer_iff, IdentityStateActions.one_perm_smul_countVector]
              exact Prod.ext h1 h2⟩
          | Sum.inr ⟨σ, h1, h2⟩ => ⟨(Equiv.swap 0 1, σ), by
              rw [MulAction.mem_stabilizer_iff,
                IdentityStateActions.prodPerm_smul_countVector_def, swapPair_swap]
              exact Prod.ext h2 h1⟩
        left_inv := fun ⟨⟨τ, _⟩, _⟩ => by rcases perm_fin2_cases τ with rfl | rfl <;> simp
        right_inv := fun x => by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> simp }
  rw [heq_sum, Fintype.card_sum]
  have hswap : Fintype.card SwapSet =
      if (toMultiplicityMatrix h).transpose = toMultiplicityMatrix h then
        Fintype.card Stab₁
      else 0 := by
    split_ifs with hT
    · obtain ⟨σ₀, h01, h02⟩ := (rowSwapEquiv_iff_transpose_eq h).mpr hT
      have hi1 : σ₀⁻¹ • h.1 = h.2 := by rw [← h02, inv_smul_smul]
      have hi2 : σ₀⁻¹ • h.2 = h.1 := by rw [← h01, inv_smul_smul]
      exact Fintype.card_congr
        { toFun := fun ⟨σ, h1, h2⟩ => ⟨σ₀⁻¹ * σ, by
            rw [mul_smul, mul_smul, h1, h2, hi2, hi1]; exact ⟨rfl, rfl⟩⟩
          invFun := fun ⟨π, h1, h2⟩ => ⟨σ₀ * π, by
            rw [mul_smul, mul_smul, h1, h2, h01, h02]; exact ⟨rfl, rfl⟩⟩
          left_inv := fun ⟨σ, _⟩ => Subtype.ext (mul_inv_cancel_left σ₀ σ)
          right_inv := fun ⟨π, _⟩ => Subtype.ext (inv_mul_cancel_left σ₀ π) }
    · have hemp : IsEmpty SwapSet := ⟨fun ⟨σ, h1, h2⟩ =>
        hT ((rowSwapEquiv_iff_transpose_eq h).mp ⟨σ, h1, h2⟩)⟩
      exact Fintype.card_eq_zero
  rw [hswap]; split_ifs <;> ring

private def sumComplEquiv {α : Type} (P : α → Prop) [DecidablePred P] :
    { a : α // P a } ⊕ { a : α // ¬ P a } ≃ α where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun a := if ha : P a then Sum.inl ⟨a, ha⟩ else Sum.inr ⟨a, ha⟩
  left_inv x := by rcases x with ⟨a, ha⟩ | ⟨a, ha⟩ <;> simp [ha]
  right_inv a := by by_cases ha : P a <;> simp [ha]

private def extendSubtypePerm {α : Type} (P : α → Prop) [DecidablePred P]
    (π : Equiv.Perm { a : α // P a }) (ρ : Equiv.Perm { a : α // ¬ P a }) : Equiv.Perm α :=
  (sumComplEquiv P).symm.trans ((Equiv.sumCongr π ρ).trans (sumComplEquiv P))

private lemma extendSubtypePerm_apply_pos {α : Type} (P : α → Prop) [DecidablePred P]
    (π : Equiv.Perm { a : α // P a }) (ρ : Equiv.Perm { a : α // ¬ P a })
    {a : α} (ha : P a) : extendSubtypePerm P π ρ a = (π ⟨a, ha⟩).1 := by
  dsimp [extendSubtypePerm, sumComplEquiv]; rw [dite_eq_left ha]; rfl

private lemma extendSubtypePerm_apply_neg {α : Type} (P : α → Prop) [DecidablePred P]
    (π : Equiv.Perm { a : α // P a }) (ρ : Equiv.Perm { a : α // ¬ P a })
    {a : α} (ha : ¬ P a) : extendSubtypePerm P π ρ a = (ρ ⟨a, ha⟩).1 := by
  dsimp [extendSubtypePerm, sumComplEquiv]; rw [dite_eq_right ha]; rfl

private lemma extendSubtypePerm_smul_eq {I K : ℕ} (P : Fin I → Prop) [DecidablePred P]
    (π : Equiv.Perm { i : Fin I // P i }) (ρ : Equiv.Perm { i : Fin I // ¬ P i })
    (g : CountVector I K) (hπ : ∀ x : { i : Fin I // P i }, g.count (π⁻¹ x).1 = g.count x.1)
    (hzero : ∀ i : Fin I, ¬ P i → g.count i = 0) :
    extendSubtypePerm P π ρ • g = g := by
  ext i; rw [perm_smul_countVector_apply]
  change g.count (extendSubtypePerm P π⁻¹ ρ⁻¹ i) = g.count i
  by_cases hi : P i
  · rw [extendSubtypePerm_apply_pos P π⁻¹ ρ⁻¹ hi]; exact hπ ⟨i, hi⟩
  · rw [extendSubtypePerm_apply_neg P π⁻¹ ρ⁻¹ hi, hzero _ (ρ⁻¹ ⟨i, hi⟩).2, hzero _ hi]

private def restrictNonzeroEmbedding {I K : ℕ} (h : CountVector I K × CountVector I K)
    (σ : Equiv.Perm (Fin I)) :
    { i : Fin I // h.1.count i ≠ 0 ∨ h.2.count i ≠ 0 } ↪ Fin I where
  toFun x := σ x.1
  inj' _ _ hxy := Subtype.ext (σ.injective hxy)

private def restrictPermOfInv {α : Type} (Q : α → Prop) (σ : Equiv.Perm α)
    (hfwd : ∀ a, Q a → Q (σ a)) (hinv : ∀ a, Q a → Q (σ⁻¹ a)) :
    Equiv.Perm { a // Q a } where
  toFun x := ⟨σ x.1, hfwd x.1 x.2⟩
  invFun x := ⟨σ⁻¹ x.1, hinv x.1 x.2⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

private lemma card_stabilizer_perm_countPair {I K : ℕ}
    (h : CountVector I K × CountVector I K) :
    Fintype.card { σ : Equiv.Perm (Fin I) // σ • h.1 = h.1 ∧ σ • h.2 = h.2 } =
      (∏ c ∈ Finset.univ.image
          (fun x : { i : Fin I // h.1.count i ≠ 0 ∨ h.2.count i ≠ 0 } =>
            (h.1.count x.1, h.2.count x.1)),
        ((Finset.univ.filter fun x : { i : Fin I // h.1.count i ≠ 0 ∨ h.2.count i ≠ 0 } =>
          (h.1.count x.1, h.2.count x.1) = c).card)!) *
      (I - nonzeroColCount h)! := by
  classical
  let P : Fin I → Prop := fun i => h.1.count i ≠ 0 ∨ h.2.count i ≠ 0
  let NZ := { i : Fin I // P i }; let Z := { i : Fin I // ¬ P i }
  let colPair : NZ → ℕ × ℕ := fun x => (h.1.count x.1, h.2.count x.1)
  have heq :
      { σ : Equiv.Perm (Fin I) // σ • h.1 = h.1 ∧ σ • h.2 = h.2 } ≃
        { π : Equiv.Perm NZ // ∀ x : NZ, colPair (π⁻¹ x) = colPair x } × Equiv.Perm Z :=
    { toFun := fun ⟨σ, h1, h2⟩ =>
        have hi1 : ∀ i, h.1.count (σ⁻¹ i) = h.1.count i := fun i => congrArg (·.count i) h1
        have hi2 : ∀ i, h.2.count (σ⁻¹ i) = h.2.count i := fun i => congrArg (·.count i) h2
        have hf1 : ∀ i, h.1.count (σ i) = h.1.count i := fun i => by
          have hi := hi1 (σ i); rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hi; exact hi.symm
        have hf2 : ∀ i, h.2.count (σ i) = h.2.count i := fun i => by
          have hi := hi2 (σ i); rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hi; exact hi.symm
        have hP : ∀ i, P i ↔ P (σ i) := fun i => by dsimp [P]; rw [hf1 i, hf2 i]
        have hPi : ∀ i, P i ↔ P (σ⁻¹ i) := fun i => by
          dsimp [P]; rw [← Equiv.Perm.inv_def, hi1 i, hi2 i]
        ⟨⟨restrictPermOfInv P σ (fun i => (hP i).mp) (fun i => (hPi i).mp),
          fun x => Prod.ext (hi1 x.1) (hi2 x.1)⟩,
          restrictPermOfInv (fun i => ¬ P i) σ
            (fun i hi h => hi ((hP i).mpr h)) (fun i hi h => hi ((hPi i).mpr h))⟩
      invFun := fun ⟨⟨π, hπ⟩, ρ⟩ =>
        ⟨extendSubtypePerm P π ρ,
          extendSubtypePerm_smul_eq P π ρ h.1 (fun x => congrArg Prod.fst (hπ x))
            (fun _ hi => by by_contra hne; exact hi (Or.inl hne)),
          extendSubtypePerm_smul_eq P π ρ h.2 (fun x => congrArg Prod.snd (hπ x))
            (fun _ hi => by by_contra hne; exact hi (Or.inr hne))⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext (Equiv.ext fun i => by
        by_cases hi : P i
        · exact extendSubtypePerm_apply_pos P _ _ hi
        · exact extendSubtypePerm_apply_neg P _ _ hi)
      right_inv := fun ⟨⟨π, _⟩, ρ⟩ => Prod.ext
        (Subtype.ext (Equiv.ext fun x => Subtype.ext (extendSubtypePerm_apply_pos P π ρ x.2)))
        (Equiv.ext fun x => Subtype.ext (extendSubtypePerm_apply_neg P π ρ x.2)) }
  rw [Fintype.card_congr heq, Fintype.card_prod, card_stabilizer_perm_fun_eq_prod_image colPair,
    Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]; rfl

private lemma sum_perm_restrictNonzeroEmbedding {I K : ℕ}
    (h : CountVector I K × CountVector I K)
    (F : ({ i : Fin I // h.1.count i ≠ 0 ∨ h.2.count i ≠ 0 } ↪ Fin I) → ℝ) :
    (∑ σ : Equiv.Perm (Fin I), F (restrictNonzeroEmbedding h σ)) =
      ((I - nonzeroColCount h)! : ℝ) *
        ∑ ι : { i : Fin I // h.1.count i ≠ 0 ∨ h.2.count i ≠ 0 } ↪ Fin I, F ι := by
  classical
  let P : Fin I → Prop := fun i => h.1.count i ≠ 0 ∨ h.2.count i ≠ 0
  let NZ := { i : Fin I // P i }; let Z := { i : Fin I // ¬ P i }
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := restrictNonzeroEmbedding h) (f := fun σ => F (restrictNonzeroEmbedding h σ))
    (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  have hsurj : Function.Surjective (restrictNonzeroEmbedding h) := fun ι => by
    let Q : Fin I → Prop := fun i => i ∈ Finset.univ.map ι
    have hQ : Finset.univ.filter Q = Finset.univ.map ι := by ext i; simp [Q]
    have hcard : Fintype.card Z = Fintype.card { i : Fin I // ¬ Q i } := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_subtype Q, hQ,
        Finset.card_map, Finset.card_univ]
    let eNZ : NZ ≃ { i : Fin I // Q i } :=
      { toFun := fun x => ⟨ι x, Finset.mem_map_of_mem ι (Finset.mem_univ x)⟩
        invFun := fun y => ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose.2⟩
        left_inv := fun x => ι.injective
          (Finset.mem_map.mp (Finset.mem_map_of_mem ι (Finset.mem_univ x))).choose_spec.2
        right_inv := fun y => Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2 }
    refine ⟨(sumComplEquiv P).symm.trans
      ((Equiv.sumCongr eNZ (Fintype.equivOfCardEq hcard)).trans (sumComplEquiv Q)),
      DFunLike.ext _ _ fun x => ?_⟩
    change (sumComplEquiv Q) ((Equiv.sumCongr eNZ _) ((sumComplEquiv P).symm x.1)) = ι x
    rw [show (sumComplEquiv P).symm x.1 = Sum.inl x from dite_eq_left x.2]; rfl
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2],
    Finset.sum_const, nsmul_eq_mul]
  congr 1; norm_cast; obtain ⟨σ₀, rfl⟩ := hsurj ι; rw [← Fintype.card_subtype]
  have heq :
      { σ : Equiv.Perm (Fin I) //
        restrictNonzeroEmbedding h σ = restrictNonzeroEmbedding h σ₀ } ≃ Equiv.Perm Z :=
    { toFun := fun ⟨σ, hσ⟩ =>
        let τ := σ₀⁻¹ * σ
        have hfix : ∀ x : NZ, τ x.1 = x.1 := fun x => by
          have hx : σ x.1 = σ₀ x.1 := DFunLike.congr_fun hσ x
          dsimp [τ]; rw [hx, Equiv.symm_apply_apply]
        restrictPermOfInv (fun i => ¬ P i) τ
          (fun _ hi hpi => hi (τ.injective (hfix ⟨τ _, hpi⟩) ▸ hpi))
          (fun i hi hpi => hi (by
            have hfx : τ (τ⁻¹ i) = τ⁻¹ i := hfix ⟨τ⁻¹ i, hpi⟩
            rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hfx; exact hfx ▸ hpi))
      invFun := fun ρ => ⟨σ₀ * extendSubtypePerm P (Equiv.refl NZ) ρ, DFunLike.ext _ _ fun x => by
        change σ₀ (extendSubtypePerm P (Equiv.refl NZ) ρ x.1) = σ₀ x.1
        rw [extendSubtypePerm_apply_pos P (Equiv.refl NZ) ρ x.2]; rfl⟩
      left_inv := fun ⟨σ, hσ⟩ => Subtype.ext (Equiv.ext fun i => by
        change σ₀ (extendSubtypePerm P (Equiv.refl NZ) _ i) = σ i
        by_cases hi : P i
        · rw [extendSubtypePerm_apply_pos P (Equiv.refl NZ) _ hi]
          exact (DFunLike.congr_fun hσ ⟨i, hi⟩).symm
        · rw [extendSubtypePerm_apply_neg P (Equiv.refl NZ) _ hi]
          change σ₀ ((σ₀⁻¹ * σ) i) = σ i
          rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
      right_inv := fun ρ => Equiv.ext fun ⟨i, hi⟩ => Subtype.ext (by
        change ((σ₀⁻¹ * (σ₀ * extendSubtypePerm P (Equiv.refl NZ) ρ)) i) = (ρ ⟨i, hi⟩).1
        rw [inv_mul_cancel_left, extendSubtypePerm_apply_neg P (Equiv.refl NZ) ρ hi]) }
  rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_subtype]; rfl

private lemma prod_fin_eq_prod_nonzeroCol {I K : ℕ} (p q : Fin I → ℝ)
    (h : CountVector I K × CountVector I K) (σ : Equiv.Perm (Fin I)) :
    (∏ i : Fin I, p (σ i) ^ h.1.count i * q (σ i) ^ h.2.count i) =
      ∏ x : { i : Fin I // h.1.count i ≠ 0 ∨ h.2.count i ≠ 0 },
        p (restrictNonzeroEmbedding h σ x) ^ h.1.count x.1 *
          q (restrictNonzeroEmbedding h σ x) ^ h.2.count x.1 := by
  classical
  let P : Fin I → Prop := fun i => h.1.count i ≠ 0 ∨ h.2.count i ≠ 0
  rw [← Fintype.prod_equiv (sumComplEquiv P)
    (fun s => match s with
      | Sum.inl x => p (σ x.1) ^ h.1.count x.1 * q (σ x.1) ^ h.2.count x.1
      | Sum.inr y => p (σ y.1) ^ h.1.count y.1 * q (σ y.1) ^ h.2.count y.1)
    (fun i => p (σ i) ^ h.1.count i * q (σ i) ^ h.2.count i)
    (fun s => by rcases s with x | y <;> rfl), Fintype.prod_sum_type]
  have hone :
      (∏ y : { i : Fin I // ¬ P i },
        p (σ y.1) ^ h.1.count y.1 * q (σ y.1) ^ h.2.count y.1) = 1 :=
    Finset.prod_eq_one fun y _ => by
      have hz1 : h.1.count y.1 = 0 := by by_contra hne; exact y.2 (Or.inl hne)
      have hz2 : h.2.count y.1 = 0 := by by_contra hne; exact y.2 (Or.inr hne)
      rw [hz1, hz2, pow_zero, pow_zero, mul_one]
  rw [hone, mul_one]; rfl

private lemma sum_perm_fin2_countPairProb {I K : ℕ} (p q : Fin I → ℝ)
    (h : CountVector I K × CountVector I K) :
    (∑ γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I), countPairProb p q (γ • h)) =
      ((I - nonzeroColCount h)! : ℝ) *
        (Nat.multinomial Finset.univ h.1.count : ℝ) *
        (Nat.multinomial Finset.univ h.2.count : ℝ) *
        ∑ ι : { i : Fin I // h.1.count i ≠ 0 ∨ h.2.count i ≠ 0 } ↪ Fin I,
          (∏ x : { i : Fin I // h.1.count i ≠ 0 ∨ h.2.count i ≠ 0 },
            p (ι x) ^ h.1.count x.1 * q (ι x) ^ h.2.count x.1 +
          ∏ x : { i : Fin I // h.1.count i ≠ 0 ∨ h.2.count i ≠ 0 },
            p (ι x) ^ h.2.count x.1 * q (ι x) ^ h.1.count x.1) := by
  let NZ := { i : Fin I // h.1.count i ≠ 0 ∨ h.2.count i ≠ 0 }
  have hperm2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} :=
    Finset.ext fun τ => by simpa using perm_fin2_cases τ
  have hne : (1 : Equiv.Perm (Fin 2)) ∉ ({Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) := by
    rw [Finset.mem_singleton]; intro h1
    simpa using DFunLike.congr_fun h1 0
  rw [Fintype.sum_prod_type, hperm2, Finset.sum_insert hne, Finset.sum_singleton,
    ← Finset.sum_add_distrib]
  have hterm1 : ∀ σ : Equiv.Perm (Fin I),
      countPairProb p q (((1 : Equiv.Perm (Fin 2)), σ) • h) =
        (Nat.multinomial Finset.univ h.1.count : ℝ) *
          (Nat.multinomial Finset.univ h.2.count : ℝ) *
          ∏ x : NZ, p (restrictNonzeroEmbedding h σ x) ^ h.1.count x.1 *
            q (restrictNonzeroEmbedding h σ x) ^ h.2.count x.1 := fun σ => by
    rw [IdentityStateActions.one_perm_smul_countVector, countPairProb_perm_smul,
      prod_fin_eq_prod_nonzeroCol]
  have hterm2 : ∀ σ : Equiv.Perm (Fin I),
      countPairProb p q ((Equiv.swap (0 : Fin 2) 1, σ) • h) =
        (Nat.multinomial Finset.univ h.1.count : ℝ) *
          (Nat.multinomial Finset.univ h.2.count : ℝ) *
          ∏ x : NZ, p (restrictNonzeroEmbedding h σ x) ^ h.2.count x.1 *
            q (restrictNonzeroEmbedding h σ x) ^ h.1.count x.1 := fun σ => by
    rw [show ((Equiv.swap (0 : Fin 2) 1, σ) • h) = ((σ • h).2, (σ • h).1) by
        simp [IdentityStateActions.prodPerm_smul_countVector_def, swapPair_swap],
      countPairProb_swap, countPairProb_perm_smul, prod_fin_eq_prod_nonzeroCol]
    simp_rw [mul_comm (q _ ^ _)]; rfl
  simp_rw [hterm1, hterm2, ← mul_add, ← Finset.mul_sum]
  rw [sum_perm_restrictNonzeroEmbedding h (fun ι =>
    ∏ x : NZ, p (ι x) ^ h.1.count x.1 * q (ι x) ^ h.2.count x.1 +
    ∏ x : NZ, p (ι x) ^ h.2.count x.1 * q (ι x) ^ h.1.count x.1)]
  ring

/-- Representative-free form of Theorem 3.1 for any pair of unordered draws
$(G_1, G_2) \in \mathcal{G}_I^K \times \mathcal{G}_I^K$, summing over all injective maps from the
nonzero-column subtype $\{ i : \mathrm{Fin}\,I \mid g_1^{(i)} \ne 0 \lor g_2^{(i)} \ne 0 \}$ into
$\mathrm{Fin}\,I$ without requiring nonzero columns to occupy an initial segment. -/
theorem identityStateProb_eq_of_any_rep {I K : ℕ} (p q : Fin I → ℝ)
    (G₁ G₂ : UnorderedDraw I K) :
    let g₁ := countVec G₁
    let g₂ := countVec G₂
    let stabCard :=
      ∏ c ∈ Finset.univ.image
          (fun x : { i : Fin I // g₁.count i ≠ 0 ∨ g₂.count i ≠ 0 } =>
            (g₁.count x.1, g₂.count x.1)),
        ((Finset.univ.filter fun x : { i : Fin I // g₁.count i ≠ 0 ∨ g₂.count i ≠ 0 } =>
          (g₁.count x.1, g₂.count x.1) = c).card)!
    identityStateProb p q (toIdentityState (G₁, G₂)) =
      (1 / ((1 + if (toMultiplicityMatrix (g₁, g₂)).transpose = toMultiplicityMatrix (g₁, g₂)
          then (1 : ℝ) else 0) * (stabCard : ℝ))) *
        (Nat.multinomial Finset.univ g₁.count : ℝ) *
        (Nat.multinomial Finset.univ g₂.count : ℝ) *
        ∑ ι : { i : Fin I // g₁.count i ≠ 0 ∨ g₂.count i ≠ 0 } ↪ Fin I,
          (∏ x : { i : Fin I // g₁.count i ≠ 0 ∨ g₂.count i ≠ 0 },
            p (ι x) ^ g₁.count x.1 * q (ι x) ^ g₂.count x.1 +
          ∏ x : { i : Fin I // g₁.count i ≠ 0 ∨ g₂.count i ≠ 0 },
            p (ι x) ^ g₂.count x.1 * q (ι x) ^ g₁.count x.1) := by
  classical
  intro g₁ g₂ stabCard
  let h : CountVector I K × CountVector I K := (g₁, g₂)
  let D : ℝ :=
    (1 + if (toMultiplicityMatrix h).transpose = toMultiplicityMatrix h then (1 : ℝ) else 0) *
      (stabCard : ℝ)
  let Z : ℝ := ((I - nonzeroColCount h)! : ℝ)
  have hD_pos : 0 < D :=
    mul_pos (by split_ifs <;> norm_num)
      (Nat.cast_pos.mpr (Finset.prod_pos fun _ _ => Nat.factorial_pos _))
  have hZ_pos : 0 < Z := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply mul_left_cancel₀ (mul_ne_zero hD_pos.ne' hZ_pos.ne')
  have horb := sum_smul_eq_card_stabilizer_mul_sum_orbit
    (G := Equiv.Perm (Fin 2) × Equiv.Perm (Fin I)) h (countPairProb p q)
  have hfilt :
      (Finset.univ.filter fun y : CountVector I K × CountVector I K =>
        ∃ γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I), γ • h = y) =
        Finset.univ.filter (fun y : CountVector I K × CountVector I K =>
          toCountPairQuot y = toCountPairQuot h) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨γ, hγ⟩ => by rw [← hγ, toCountPairQuot_smul],
      fun hy => toCountPairQuot_eq_iff.mp hy.symm⟩
  rw [hfilt, ← identityStateProb_eq_sum_countPairProb p q G₁ G₂] at horb
  have hcard_stab :
      (Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin 2) × Equiv.Perm (Fin I)) h) : ℝ) =
        D * Z := by
    have hnat :
        Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin 2) × Equiv.Perm (Fin I)) h) =
          (1 + if (toMultiplicityMatrix h).transpose = toMultiplicityMatrix h then 1 else 0) *
            stabCard * (I - nonzeroColCount h)! := by
      rw [card_stabilizer_prodPerm_countVector h, card_stabilizer_perm_countPair h]
      dsimp only [stabCard, h]; ring
    rw [hnat]; push_cast; rfl
  rw [hcard_stab] at horb
  rw [horb.symm, sum_perm_fin2_countPairProb p q h]
  have hstab_ne : (stabCard : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun _ _ => Nat.factorial_pos _).ne'
  dsimp only [D, Z, h]; field_simp [hstab_ne]

private def nonzeroColSubtypeEquivFin {I K : ℕ} (p : CountVector I K × CountVector I K)
    (hfirst : ∀ i : Fin I, p.1.count i ≠ 0 ∨ p.2.count i ≠ 0 ↔ i.val < nonzeroColCount p) :
    { i : Fin I // p.1.count i ≠ 0 ∨ p.2.count i ≠ 0 } ≃ Fin (nonzeroColCount p) where
  toFun x := ⟨x.1.val, (hfirst x.1).mp x.2⟩
  invFun j := ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le p)⟩, (hfirst _).mpr j.isLt⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

/-- Repaired Theorem 3.1: when the $N = N(\hat{\mathbf{g}})$ nonzero
columns of $\hat{\mathbf{g}} = (\mathbf{g}_1, \mathbf{g}_2)$ occupy the initial $N$ coordinates,
the probability of $[\hat{\mathbf{g}}]$ is given by eq. (9) with the row-swap symmetry indicator
$\mathbf{1}_{M(\hat{\mathbf{g}})^T = M(\hat{\mathbf{g}})}$ in the denominator. -/
theorem identityStateProb_eq {I K : ℕ} (p q : Fin I → ℝ) (G₁ G₂ : UnorderedDraw I K)
    (hfirst : ∀ i : Fin I,
      (countVec G₁).count i ≠ 0 ∨ (countVec G₂).count i ≠ 0 ↔
        i.val < nonzeroColCount (countVec G₁, countVec G₂)) :
    let g₁ := countVec G₁
    let g₂ := countVec G₂
    let N := nonzeroColCount (g₁, g₂)
    identityStateProb p q (toIdentityState (G₁, G₂)) =
      (1 / ((1 + if (toMultiplicityMatrix (g₁, g₂)).transpose = toMultiplicityMatrix (g₁, g₂)
          then (1 : ℝ) else 0) * (nonzeroColStabCard g₁ g₂ : ℝ))) *
        (Nat.multinomial Finset.univ g₁.count : ℝ) *
        (Nat.multinomial Finset.univ g₂.count : ℝ) *
        ∑ ι : Fin N ↪ Fin I,
          (∏ j : Fin N,
            p (ι j) ^ g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ *
            q (ι j) ^ g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ +
          ∏ j : Fin N,
            p (ι j) ^ g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ *
            q (ι j) ^ g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩) := by
  intro g₁ g₂ N; rw [identityStateProb_eq_of_any_rep]
  let e : { i : Fin I // g₁.count i ≠ 0 ∨ g₂.count i ≠ 0 } ≃ Fin N :=
    nonzeroColSubtypeEquivFin (g₁, g₂) hfirst
  have hstab_eq :
      (∏ c ∈ Finset.univ.image
          (fun x : { i : Fin I // g₁.count i ≠ 0 ∨ g₂.count i ≠ 0 } =>
            (g₁.count x.1, g₂.count x.1)),
        ((Finset.univ.filter fun x : { i : Fin I // g₁.count i ≠ 0 ∨ g₂.count i ≠ 0 } =>
          (g₁.count x.1, g₂.count x.1) = c).card)!) = nonzeroColStabCard g₁ g₂ := by
    rw [nonzeroColStabCard_def]
    exact Finset.prod_bij (fun c _ => c)
      (fun _ hc => by rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
                      exact Finset.mem_image_of_mem _ (Finset.mem_univ (e x)))
      (fun _ _ _ _ h => h)
      (fun _ hc => by rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
                      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (e.symm j)), rfl⟩)
      (fun _ _ => by
        congr 1; rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact Fintype.card_congr ⟨fun ⟨x, hx⟩ => ⟨e x, hx⟩, fun ⟨j, hj⟩ => ⟨e.symm j, hj⟩,
          fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x),
          fun ⟨j, _⟩ => Subtype.ext (e.apply_symm_apply j)⟩)
  let eEmb : ({ i : Fin I // g₁.count i ≠ 0 ∨ g₂.count i ≠ 0 } ↪ Fin I) ≃ (Fin N ↪ Fin I) :=
    { toFun := fun ι => ⟨fun j => ι (e.symm j), fun _ _ h => e.symm.injective (ι.injective h)⟩
      invFun := fun ι => ⟨fun x => ι (e x), fun _ _ h => e.injective (ι.injective h)⟩
      left_inv := fun ι => by ext x; exact congrArg Fin.val (congrArg ι (e.symm_apply_apply x))
      right_inv := fun ι => by ext j; exact congrArg Fin.val (congrArg ι (e.apply_symm_apply j)) }
  rw [hstab_eq]; congr 1
  refine Fintype.sum_equiv eEmb _ _ fun ι => ?_
  congr 1 <;> refine Fintype.prod_equiv e _ _ fun x => ?_ <;>
    (simp [eEmb, e, nonzeroColSubtypeEquivFin]; rfl)

/-- Ordered-row embedding sum
$\sum_{\iota : \mathrm{Fin}\,N \hookrightarrow \mathrm{Fin}\,I}
(\prod_{j} p(\iota(j))^{g_1^{(j)}} q(\iota(j))^{g_2^{(j)}} +
\prod_{j} p(\iota(j))^{g_2^{(j)}} q(\iota(j))^{g_1^{(j)}})$
for the initial $N = N(\hat{\mathbf{g}})$ columns of $(\mathbf{g}_1, \mathbf{g}_2)$. -/
noncomputable def initialEmbeddingSum {I K : ℕ} (p q : Fin I → ℝ) (g₁ g₂ : CountVector I K) : ℝ :=
  let N := nonzeroColCount (g₁, g₂)
  ∑ ι : Fin N ↪ Fin I,
    (∏ j : Fin N,
      p (ι j) ^ g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ *
      q (ι j) ^ g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ +
    ∏ j : Fin N,
      p (ι j) ^ g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ *
      q (ι j) ^ g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩)

/-- Unfolding formula for `initialEmbeddingSum`. -/
@[simp, grind =]
theorem initialEmbeddingSum_def {I K : ℕ} (p q : Fin I → ℝ) (g₁ g₂ : CountVector I K) :
    initialEmbeddingSum p q g₁ g₂ =
      let N := nonzeroColCount (g₁, g₂)
      ∑ ι : Fin N ↪ Fin I,
        (∏ j : Fin N,
          p (ι j) ^ g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ *
          q (ι j) ^ g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ +
        ∏ j : Fin N,
          p (ι j) ^ g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ *
          q (ι j) ^ g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩) :=
  rfl

/-- Conditional form of the source Theorem 3.1: when $\mathbf{g}_1 \sim
\mathbf{g}_2 \iff \mathrm{rowSwapEquiv}(\mathbf{g}_1, \mathbf{g}_2)$, the denominator factor
equals $1 + \mathbf{1}_{\mathbf{g}_1 \sim \mathbf{g}_2}$. -/
theorem identityStateProb_eq_of_rowEquiv_iff {I K : ℕ} (p q : Fin I → ℝ)
    (G₁ G₂ : UnorderedDraw I K)
    (hfirst : ∀ i : Fin I,
      (countVec G₁).count i ≠ 0 ∨ (countVec G₂).count i ≠ 0 ↔
        i.val < nonzeroColCount (countVec G₁, countVec G₂))
    (hsymm : rowEquiv (countVec G₁) (countVec G₂) ↔
      rowSwapEquiv (countVec G₁, countVec G₂)) :
    let g₁ := countVec G₁
    let g₂ := countVec G₂
    identityStateProb p q (toIdentityState (G₁, G₂)) =
      (1 / ((1 + if rowEquiv g₁ g₂ then (1 : ℝ) else 0) * (nonzeroColStabCard g₁ g₂ : ℝ))) *
        (Nat.multinomial Finset.univ g₁.count : ℝ) *
        (Nat.multinomial Finset.univ g₂.count : ℝ) *
        initialEmbeddingSum p q g₁ g₂ := by
  intro g₁ g₂; dsimp only [g₁, g₂]
  rw [identityStateProb_eq p q G₁ G₂ hfirst, initialEmbeddingSum_def]
  simp_rw [hsymm.trans (rowSwapEquiv_iff_transpose_eq (countVec G₁, countVec G₂))]

/-- Unconditional validity of the literal source Theorem 3.1 for all
$K \le 2$. -/
theorem identityStateProb_eq_of_le_two {I K : ℕ} (hK : K ≤ 2) (p q : Fin I → ℝ)
    (G₁ G₂ : UnorderedDraw I K)
    (hfirst : ∀ i : Fin I,
      (countVec G₁).count i ≠ 0 ∨ (countVec G₂).count i ≠ 0 ↔
        i.val < nonzeroColCount (countVec G₁, countVec G₂)) :
    let g₁ := countVec G₁
    let g₂ := countVec G₂
    identityStateProb p q (toIdentityState (G₁, G₂)) =
      (1 / ((1 + if rowEquiv g₁ g₂ then (1 : ℝ) else 0) * (nonzeroColStabCard g₁ g₂ : ℝ))) *
        (Nat.multinomial Finset.univ g₁.count : ℝ) *
        (Nat.multinomial Finset.univ g₂.count : ℝ) *
        initialEmbeddingSum p q g₁ g₂ :=
  identityStateProb_eq_of_rowEquiv_iff p q G₁ G₂ hfirst
    (rowEquiv_iff_rowSwapEquiv_of_le_two hK (countVec G₁, countVec G₂))

/-- Repaired Corollary 3.2: specialization of `identityStateProb_eq` when both unordered draws
are sampled from the same weight vector $p : \mathrm{Fin}\,I \to \mathbb{R}$. -/
theorem identityStateProb_self_eq {I K : ℕ} (p : Fin I → ℝ) (G₁ G₂ : UnorderedDraw I K)
    (hfirst : ∀ i : Fin I,
      (countVec G₁).count i ≠ 0 ∨ (countVec G₂).count i ≠ 0 ↔
        i.val < nonzeroColCount (countVec G₁, countVec G₂)) :
    let g₁ := countVec G₁
    let g₂ := countVec G₂
    let N := nonzeroColCount (g₁, g₂)
    identityStateProb p p (toIdentityState (G₁, G₂)) =
      (2 / ((1 + if (toMultiplicityMatrix (g₁, g₂)).transpose = toMultiplicityMatrix (g₁, g₂)
          then (1 : ℝ) else 0) * (nonzeroColStabCard g₁ g₂ : ℝ))) *
        (Nat.multinomial Finset.univ g₁.count : ℝ) *
        (Nat.multinomial Finset.univ g₂.count : ℝ) *
        ∑ ι : Fin N ↪ Fin I,
          ∏ j : Fin N,
            p (ι j) ^ (g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ +
              g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩) := by
  intro g₁ g₂ N
  rw [identityStateProb_eq p p G₁ G₂ hfirst,
    show (∑ ι : Fin N ↪ Fin I,
      (∏ j : Fin N,
        p (ι j) ^ g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ *
        p (ι j) ^ g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ +
      ∏ j : Fin N,
        p (ι j) ^ g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ *
        p (ι j) ^ g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩)) =
      2 * ∑ ι : Fin N ↪ Fin I,
        ∏ j : Fin N,
          p (ι j) ^ (g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ +
            g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
      simp_rw [← pow_add, add_comm (g₂.count _), two_mul]]
  ring

/-- Unconditional validity of the literal source Corollary 3.2 for all $K \le 2$. -/
theorem identityStateProb_self_eq_of_le_two {I K : ℕ} (hK : K ≤ 2) (p : Fin I → ℝ)
    (G₁ G₂ : UnorderedDraw I K)
    (hfirst : ∀ i : Fin I,
      (countVec G₁).count i ≠ 0 ∨ (countVec G₂).count i ≠ 0 ↔
        i.val < nonzeroColCount (countVec G₁, countVec G₂)) :
    let g₁ := countVec G₁
    let g₂ := countVec G₂
    let N := nonzeroColCount (g₁, g₂)
    identityStateProb p p (toIdentityState (G₁, G₂)) =
      (2 / ((1 + if rowEquiv g₁ g₂ then (1 : ℝ) else 0) * (nonzeroColStabCard g₁ g₂ : ℝ))) *
        (Nat.multinomial Finset.univ g₁.count : ℝ) *
        (Nat.multinomial Finset.univ g₂.count : ℝ) *
        ∑ ι : Fin N ↪ Fin I,
          ∏ j : Fin N,
            p (ι j) ^ (g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ +
              g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩) := by
  intro g₁ g₂ N; dsimp only [g₁, g₂, N]
  rw [identityStateProb_self_eq p G₁ G₂ hfirst]
  simp_rw [(rowEquiv_iff_rowSwapEquiv_of_le_two hK (countVec G₁, countVec G₂)).trans
    (rowSwapEquiv_iff_transpose_eq (countVec G₁, countVec G₂))]

end IdentityStateProbabilities

/-! ### 4. Counterexamples to Literal Theorem 3.1 and Corollary 3.2 for $K \ge 3$ (Errata) -/

section ErrataCounterexamples

/-- Literal state probability formula from Theorem 3.1 (`\label{thm:prob}`, eq. (9)) of the
source paper, placing `if rowEquiv g₁ g₂ then 1 else 0` in the denominator. -/
noncomputable def paperThmProb {I K : ℕ} (p q : Fin I → ℝ) (G₁ G₂ : UnorderedDraw I K) : ℝ :=
  let g₁ := countVec G₁; let g₂ := countVec G₂
  (1 / ((1 + if rowEquiv g₁ g₂ then (1 : ℝ) else 0) * (nonzeroColStabCard g₁ g₂ : ℝ))) *
    (Nat.multinomial Finset.univ g₁.count : ℝ) * (Nat.multinomial Finset.univ g₂.count : ℝ) *
    initialEmbeddingSum p q g₁ g₂

/-- Count-vector expression for the literal Corollary 3.2 formula. -/
noncomputable def paperCoroSelfProbOfCounts {I K : ℕ} (p : Fin I → ℝ)
    (g₁ g₂ : CountVector I K) : ℝ :=
  let N := nonzeroColCount (g₁, g₂)
  (2 / ((1 + if rowEquiv g₁ g₂ then (1 : ℝ) else 0) * (nonzeroColStabCard g₁ g₂ : ℝ))) *
    (Nat.multinomial Finset.univ g₁.count : ℝ) * (Nat.multinomial Finset.univ g₂.count : ℝ) *
    ∑ ι : Fin N ↪ Fin I,
      ∏ j : Fin N,
        p (ι j) ^ (g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ +
          g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩)

/-- Literal state probability formula from Corollary 3.2 (`\label{coro:self_prob}`, eq. (10))
of the source paper for two draws from the same distribution $p$. -/
noncomputable def paperCoroSelfProb {I K : ℕ} (p : Fin I → ℝ) (G₁ G₂ : UnorderedDraw I K) : ℝ :=
  paperCoroSelfProbOfCounts p (countVec G₁) (countVec G₂)

private lemma paperThmProb_self {I K : ℕ} (p : Fin I → ℝ) (G₁ G₂ : UnorderedDraw I K) :
    paperThmProb p p G₁ G₂ = paperCoroSelfProb p G₁ G₂ := by
  dsimp only [paperThmProb, paperCoroSelfProb, paperCoroSelfProbOfCounts, initialEmbeddingSum]
  set g₁ := countVec G₁; set g₂ := countVec G₂; set N := nonzeroColCount (g₁, g₂)
  rw [show (∑ ι : Fin N ↪ Fin I,
      (∏ j : Fin N, p (ι j) ^ g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ *
        p (ι j) ^ g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ +
      ∏ j : Fin N, p (ι j) ^ g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ *
        p (ι j) ^ g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩)) =
      2 * ∑ ι : Fin N ↪ Fin I, ∏ j : Fin N,
        p (ι j) ^ (g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩ +
          g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le _)⟩) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
      simp_rw [← pow_add, add_comm (g₂.count _), two_mul]]
  ring

/-- Column-compressed representative pair $(G_1, G_2) \in \mathcal{G}_I^K \times \mathcal{G}_I^K$
of an identity state $s \in \mathcal{C}_I^K$. -/
noncomputable def compressedRep {I K : ℕ} (s : IdentityState I K) :
    UnorderedDraw I K × UnorderedDraw I K :=
  let P₀ := Quotient.out s
  let σ := Classical.choose (exists_perm_nonzeroCols_lt (countVec P₀.1, countVec P₀.2))
  (σ • P₀.1, σ • P₀.2)

private lemma toIdentityState_compressedRep {I K : ℕ} (s : IdentityState I K) :
    toIdentityState (compressedRep s) = s := by
  let P₀ := Quotient.out s
  let σ := Classical.choose (exists_perm_nonzeroCols_lt (countVec P₀.1, countVec P₀.2))
  change toIdentityState (((1 : Equiv.Perm (Fin 2)), σ) • P₀) = s
  rw [toIdentityState_smul]; exact Quotient.out_eq s

private lemma hfirst_compressedRep {I K : ℕ} (s : IdentityState I K) :
    ∀ i : Fin I,
      (countVec (compressedRep s).1).count i ≠ 0 ∨ (countVec (compressedRep s).2).count i ≠ 0 ↔
        i.val < nonzeroColCount (countVec (compressedRep s).1, countVec (compressedRep s).2) := by
  dsimp only [compressedRep]; set P₀ := Quotient.out s
  set σ := Classical.choose (exists_perm_nonzeroCols_lt (countVec P₀.1, countVec P₀.2))
  rw [countVec_smul, countVec_smul,
    show (σ • countVec P₀.1, σ • countVec P₀.2) =
      ((1 : Equiv.Perm (Fin 2)), σ) • (countVec P₀.1, countVec P₀.2) from rfl,
    nonzeroColCount_smul]
  exact Classical.choose_spec (exists_perm_nonzeroCols_lt (countVec P₀.1, countVec P₀.2))

/-- State probability assigned to $s \in \mathcal{C}_I^K$ by the literal Corollary 3.2 formula
evaluated on a column-compressed representative of $s$. -/
noncomputable def paperStateProb {I K : ℕ} (p : Fin I → ℝ) (s : IdentityState I K) : ℝ :=
  paperCoroSelfProb p (compressedRep s).1 (compressedRep s).2

/-- First count-vector witness $(2, 1, 0) \in \mathrm{CountVector}\,3\,3$ for the $K = 3$
row-equivalence vs. row-swap symmetry counterexample. -/
def errataCountVec₁ : CountVector 3 3 := ⟨![2, 1, 0], by decide⟩

/-- Second count-vector witness $(1, 0, 2) \in \mathrm{CountVector}\,3\,3$ for the $K = 3$
row-equivalence vs. row-swap symmetry counterexample. -/
def errataCountVec₂ : CountVector 3 3 := ⟨![1, 0, 2], by decide⟩

private def inCase12Orbit (q : CountVector 3 3 × CountVector 3 3) : Prop :=
  toMultiplicityMatrix q = toMultiplicityMatrix (errataCountVec₁, errataCountVec₂) ∨
    toMultiplicityMatrix q = (toMultiplicityMatrix (errataCountVec₁, errataCountVec₂)).transpose

private instance : DecidablePred inCase12Orbit :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

private lemma inCase12Orbit_iff_toCountPairQuot_eq (q : CountVector 3 3 × CountVector 3 3) :
    inCase12Orbit q ↔ toCountPairQuot q = toCountPairQuot (errataCountVec₁, errataCountVec₂) := by
  rw [inCase12Orbit, toCountPairQuot_eq_iff, toMultiplicityMatrix_eq_iff,
    ← toMultiplicityMatrix_swap, toMultiplicityMatrix_eq_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨σ, hσ⟩ | ⟨σ, hσ⟩)
    · exact ⟨(1, σ), hσ⟩
    · exact ⟨(Equiv.swap 0 1, σ), by
        simpa [IdentityStateActions.prodPerm_smul_countVector_def, swapPair_swap,
          Prod.ext_iff, and_comm] using hσ⟩
  · rintro ⟨⟨τ, σ⟩, hτ⟩
    rcases perm_fin2_cases τ with rfl | rfl
    · exact Or.inl ⟨σ, hτ⟩
    · exact Or.inr ⟨σ, by
        simpa [IdentityStateActions.prodPerm_smul_countVector_def, swapPair_swap,
          Prod.ext_iff, and_comm] using hτ⟩

private lemma case12_orbit_props (g₁ g₂ : CountVector 3 3) (hq : inCase12Orbit (g₁, g₂)) :
    nonzeroColCount (g₁, g₂) = 3 ∧
      nonzeroColStabCard g₁ g₂ = 1 ∧
      Nat.multinomial Finset.univ g₁.count = 3 ∧ Nat.multinomial Finset.univ g₂.count = 3 ∧
      rowEquiv g₁ g₂ ∧
      (∑ j : Fin (nonzeroColCount (g₁, g₂)),
        (g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le (g₁, g₂))⟩ +
         g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le (g₁, g₂))⟩)) = 6 := by
  revert g₁ g₂ hq; decide

private lemma case12_unique_asymmetric (q : CountVector 3 3 × CountVector 3 3) :
    rowEquiv q.1 q.2 ∧ ¬ rowSwapEquiv q → inCase12Orbit q := by
  revert q; decide

private lemma mul4_assoc_right (a b c d : ℝ) : a * b * c * d = a * (b * c * d) := by ring

private lemma uniformProb3_case12_eval (g₁ g₂ : CountVector 3 3) (hq : inCase12Orbit (g₁, g₂)) :
    (Nat.multinomial Finset.univ g₁.count : ℝ) * (Nat.multinomial Finset.univ g₂.count : ℝ) *
      ∑ _ : Fin (nonzeroColCount (g₁, g₂)) ↪ Fin 3,
        ∏ j : Fin (nonzeroColCount (g₁, g₂)),
          (1 / 3 : ℝ) ^
            (g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le (g₁, g₂))⟩ +
             g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le (g₁, g₂))⟩) =
      2 / 27 := by
  obtain ⟨hN, _, hm1, hm2, _, hsum⟩ := case12_orbit_props g₁ g₂ hq
  have hprod : (∏ j : Fin (nonzeroColCount (g₁, g₂)),
      (1 / 3 : ℝ) ^
        (g₁.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le (g₁, g₂))⟩ +
         g₂.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt (nonzeroColCount_le (g₁, g₂))⟩)) =
      (1 / 3 : ℝ) ^ 6 := by rw [Finset.prod_pow_eq_pow_sum, hsum]
  rw [Finset.sum_congr rfl fun _ _ => hprod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, hN, hm1, hm2]
  norm_num [Nat.descFactorial_self]

private lemma paperCoroSelfProbOfCounts_uniform3 (g₁ g₂ : CountVector 3 3)
    (hq : inCase12Orbit (g₁, g₂)) :
    paperCoroSelfProbOfCounts (fun _ => 1 / 3) g₁ g₂ = 2 / 27 := by
  obtain ⟨_, hstab, _, _, hrow, _⟩ := case12_orbit_props g₁ g₂ hq
  have heval := uniformProb3_case12_eval g₁ g₂ hq
  dsimp only [paperCoroSelfProbOfCounts]
  rw [ite_eq_left hrow, hstab, Nat.cast_one, mul4_assoc_right, heval]; norm_num

/-- Source erratum witness for Section 3.3: for $I = 3, K = 3$, the pair
$(\mathbf{g}_1, \mathbf{g}_2) = ((2,1,0), (1,0,2))$ satisfies $\mathbf{g}_1 \sim \mathbf{g}_2$
(via the 3-cycle $(0\;1\;2)$) while $M(\hat{\mathbf{g}})^T \ne M(\hat{\mathbf{g}})$, i.e.,
`¬ rowSwapEquiv (g₁, g₂)`. -/
theorem erratum_rowEquiv_not_rowSwapEquiv :
    rowEquiv errataCountVec₁ errataCountVec₂ ∧
      ¬ rowSwapEquiv (errataCountVec₁, errataCountVec₂) := by
  decide

/-- Source erratum counterexample for Theorem 3.1 (`\label{thm:prob}`, eq. (9)) and Corollary 3.2
(`\label{coro:self_prob}`, eq. (10)) on $I = 3, K = 3$: for uniform $p = (1/3, 1/3, 1/3)$ and draws
$G_1 = \{0, 0, 1\}$, $G_2 = \{0, 2, 2\}$ (Case 12 of Table 4), the true probability is $4/27$
whereas the literal Theorem 3.1 / Corollary 3.2 formula yields $2/27$. -/
theorem erratum_thm_prob_counterexample :
    let p : Fin 3 → ℝ := fun _ => 1 / 3
    let G₁ : UnorderedDraw 3 3 := toUnorderedDraw ⟨![0, 0, 1]⟩
    let G₂ : UnorderedDraw 3 3 := toUnorderedDraw ⟨![0, 2, 2]⟩
    ProbabilityTheory.IsProbDist p ∧
      identityStateProb p p (toIdentityState (G₁, G₂)) = 4 / 27 ∧
      paperThmProb p p G₁ G₂ = 2 / 27 ∧
      paperCoroSelfProb p G₁ G₂ = 2 / 27 ∧
      paperThmProb p p G₁ G₂ ≠ identityStateProb p p (toIdentityState (G₁, G₂)) ∧
      paperCoroSelfProb p G₁ G₂ ≠ identityStateProb p p (toIdentityState (G₁, G₂)) := by
  intro p G₁ G₂
  have hp : ProbabilityTheory.IsProbDist p := ⟨fun _ => by norm_num, by norm_num⟩
  have hg₁ : countVec G₁ = errataCountVec₁ := by ext i; fin_cases i <;> decide
  have hg₂ : countVec G₂ = errataCountVec₂ := by ext i; fin_cases i <;> decide
  have hfirst : ∀ i : Fin 3,
      (countVec G₁).count i ≠ 0 ∨ (countVec G₂).count i ≠ 0 ↔
        i.val < nonzeroColCount (countVec G₁, countVec G₂) := by rw [hg₁, hg₂]; decide
  have horb : inCase12Orbit (errataCountVec₁, errataCountVec₂) := by decide
  obtain ⟨_, hstab, _, _, _, _⟩ := case12_orbit_props errataCountVec₁ errataCountVec₂ horb
  have hT : (toMultiplicityMatrix (errataCountVec₁, errataCountVec₂)).transpose ≠
      toMultiplicityMatrix (errataCountVec₁, errataCountVec₂) := by decide
  have heval := uniformProb3_case12_eval errataCountVec₁ errataCountVec₂ horb
  have htrue : identityStateProb p p (toIdentityState (G₁, G₂)) = 4 / 27 := by
    rw [identityStateProb_self_eq p G₁ G₂ hfirst, hg₁, hg₂, ite_eq_right hT, hstab,
      Nat.cast_one, mul4_assoc_right, heval]; norm_num
  have hcoro : paperCoroSelfProb p G₁ G₂ = 2 / 27 := by
    rw [paperCoroSelfProb, hg₁, hg₂]
    exact paperCoroSelfProbOfCounts_uniform3 errataCountVec₁ errataCountVec₂ horb
  have hthm : paperThmProb p p G₁ G₂ = 2 / 27 := (paperThmProb_self p G₁ G₂).trans hcoro
  exact ⟨hp, htrue, hthm, hcoro, by rw [hthm, htrue]; norm_num, by rw [hcoro, htrue]; norm_num⟩

/-- Source erratum counterexample showing that the literal Corollary 3.2 probabilities fail to
sum to $1$ on $I = 3, K = 3$ with uniform weights $p = (1/3, 1/3, 1/3)$: their sum over
$\mathcal{C}_3^3$ equals $25/27 \ne 1$. -/
theorem erratum_paper_prob_sum_ne_one :
    let p : Fin 3 → ℝ := fun _ => 1 / 3
    ProbabilityTheory.IsProbDist p ∧
      (∑ s : IdentityState 3 3, paperStateProb p s) = 25 / 27 ∧
      (∑ s : IdentityState 3 3, paperStateProb p s) ≠ 1 := by
  intro p
  obtain ⟨hp, htrue0, _, _, _, _⟩ := erratum_thm_prob_counterexample
  let G₁₀ : UnorderedDraw 3 3 := toUnorderedDraw ⟨![0, 0, 1]⟩
  let G₂₀ : UnorderedDraw 3 3 := toUnorderedDraw ⟨![0, 2, 2]⟩
  let s₀ : IdentityState 3 3 := toIdentityState (G₁₀, G₂₀)
  have hg₁₀ : countVec G₁₀ = errataCountVec₁ := by ext i; fin_cases i <;> decide
  have hg₂₀ : countVec G₂₀ = errataCountVec₂ := by ext i; fin_cases i <;> decide
  have hquot_iff : ∀ s : IdentityState 3 3,
      inCase12Orbit (countVec (compressedRep s).1, countVec (compressedRep s).2) ↔ s = s₀ :=
    fun s => by
      rw [inCase12Orbit_iff_toCountPairQuot_eq, ← hg₁₀, ← hg₂₀,
        ← identityStateEquivCountPairQuot_toIdentityState (compressedRep s),
        ← identityStateEquivCountPairQuot_toIdentityState (G₁₀, G₂₀),
        (identityStateEquivCountPairQuot 3 3).injective.eq_iff, toIdentityState_compressedRep]
  have hs0_val : paperStateProb p s₀ = 2 / 27 :=
    paperCoroSelfProbOfCounts_uniform3
      (countVec (compressedRep s₀).1) (countVec (compressedRep s₀).2) ((hquot_iff s₀).mpr rfl)
  have hne_val : ∀ s : IdentityState 3 3, s ≠ s₀ →
      paperStateProb p s = identityStateProb p p s := fun s hs => by
    have hnot : ¬ inCase12Orbit (countVec (compressedRep s).1, countVec (compressedRep s).2) :=
      fun h => hs ((hquot_iff s).mp h)
    have hiff : rowEquiv (countVec (compressedRep s).1) (countVec (compressedRep s).2) ↔
        (toMultiplicityMatrix (countVec (compressedRep s).1,
          countVec (compressedRep s).2)).transpose =
          toMultiplicityMatrix (countVec (compressedRep s).1,
            countVec (compressedRep s).2) := by
      rw [← rowSwapEquiv_iff_transpose_eq]
      exact ⟨fun hr => by_contra fun hn => hnot (case12_unique_asymmetric _ ⟨hr, hn⟩),
        rowSwapEquiv.rowEquiv⟩
    nth_rw 2 [← toIdentityState_compressedRep s]
    rw [identityStateProb_self_eq p (compressedRep s).1 (compressedRep s).2
      (hfirst_compressedRep s)]
    dsimp only [paperStateProb, paperCoroSelfProb, paperCoroSelfProbOfCounts]
    simp_rw [hiff]
  have hsum : (∑ s : IdentityState 3 3, paperStateProb p s) = 25 / 27 := by
    rw [← Finset.add_sum_erase Finset.univ (paperStateProb p) (Finset.mem_univ s₀),
      Finset.sum_congr rfl fun s hs => hne_val s (Finset.ne_of_mem_erase hs),
      Finset.sum_erase_eq_sub (Finset.mem_univ s₀), sum_identityStateProb_eq_one hp hp, hs0_val]
    change 2 / 27 + (1 - identityStateProb p p (toIdentityState (G₁₀, G₂₀))) = 25 / 27
    rw [htrue0]; norm_num
  exact ⟨hp, hsum, by rw [hsum]; norm_num⟩

end ErrataCounterexamples

end Papers.arxiv_2410_00221
